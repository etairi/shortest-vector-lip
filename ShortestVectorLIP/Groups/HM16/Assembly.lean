import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# [HM16] for solvable groups: assembly from the interfaces (M5, workstream WS0)

The skeleton of milestone M5 (`docs/notes/M5-plan.md`, §§3.5, 4): `HalasiMaroti` and its
narrowings, derived from the workstream interfaces of `Groups/HM16/Interfaces.lean`.

* `exists_isBaseLin_of_seressIrreducible` ([HM16, §4]): from [Ser96, Theorem 1.1] for
  irreducible groups (`SeressIrreducible P`), a completely reducible solvable group over `𝔽_p`
  with `P p` has a base of size `3`. Proved here by induction on the dimension (split off an
  invariant subspace with an invariant complement; on an irreducible summand use the restricted
  group, `restrictGroup`).
* `exists_isStrongBaseGL_two` (`p = 2`: a base is a strong base) and
  `exists_isStrongBaseGL_three` (`p = 3`: pass to `GZ`, which is solvable and completely
  reducible, and use [HM16, Corollary 3.3] for `q = 3`, `HM16StrongBaseQ3`).
* The statements, each from the interfaces it needs:
  * `halasiMaroti_of`: `SeressIrreducible (· ≤ 3) → HM16StrongBaseQ3 → HM16LargeP → HalasiMaroti`
    (the approved statement);
  * `halasiMarotiSmallP_of`: `HalasiMarotiSmallP` (strong bases of size `3` for `p ∈ {2, 3}`,
    option (O2)) from `SeressIrreducible (· ≤ 3)` and `HM16StrongBaseQ3`;
  * `baseThreeAllP_of`: `BaseThreeAllP` (a base of size `3` for every prime, option (O3)) from
    `SeressIrreducible fun _ => True`;
  * `baseThreeSmallP_of`: `BaseThreeSmallP` (a base of size `3` for `p ∈ {2, 3}`) from
    `SeressIrreducible (· ≤ 3)` alone. The repository applies `HalasiMaroti` only at `p = 3`
    and `p = 2` (`Groups/RadicalBase.lean`, through `HalasiMaroti.exists_stabilizer_eq_ker`), and
    only through bases, so this is the weakest statement that covers the paper's use.
* `baseThreeAllP_of_halasiMaroti`, `HalasiMarotiSmallP.baseThreeSmallP`,
  `BaseThreeAllP.baseThreeSmallP`: the comparisons between them.

## References

* [HM16] Z. Halasi and A. Maróti, arXiv:1310.5454v3 (§4: "By induction, there exist vectors
  `x_{i,1}, …, x_{i,t(q)}` in `V_i` … Now put `x_j = Σ_i x_{i,j}`"; Corollary 3.3).
* [Ser96] Á. Seress, J. London Math. Soc. (2) 53 (1996), 243–255 (Theorem 1.1).
-/

namespace ShortestVectorLIP.HM16

/-! ## The target statements -/

/-- **Option (O2)**: [HM16, Theorem 1.1] for `p ∈ {2, 3}`, strong bases of size `3`. -/
def HalasiMarotiSmallP : Prop :=
  ∀ (p : ℕ), p.Prime → p ≤ 3 → ∀ (n : ℕ) (G : Subgroup (GL (Fin n) (ZMod p))),
    Group.IsSolvable G → IsCompletelyReducibleGL G →
      ∃ v : Fin 3 → Fin n → ZMod p, IsStrongBaseGL G v

/-- **Option (O3)**: a solvable completely reducible subgroup of `GL(n, 𝔽_p)` has a base of size
`3`, for every prime `p` (the form `HalasiMaroti.exists_isBaseGL_three` in which the paper uses
[HM16]). -/
def BaseThreeAllP : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (n : ℕ) (G : Subgroup (GL (Fin n) (ZMod p))),
    Group.IsSolvable G → IsCompletelyReducibleGL G → ∃ v : Fin 3 → Fin n → ZMod p, IsBaseGL G v

/-- A solvable completely reducible subgroup of `GL(n, 𝔽_p)` has a base of size `3`, for
`p ∈ {2, 3}`: the primes at which the paper (Lemma 9) applies [HM16]. -/
def BaseThreeSmallP : Prop :=
  ∀ (p : ℕ), p.Prime → p ≤ 3 → ∀ (n : ℕ) (G : Subgroup (GL (Fin n) (ZMod p))),
    Group.IsSolvable G → IsCompletelyReducibleGL G → ∃ v : Fin 3 → Fin n → ZMod p, IsBaseGL G v

/-! ## [HM16, §4]: from irreducible to completely reducible groups -/

section DirectSum

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

/-- **[HM16, §4], summand by summand.** For every invariant subspace `W` of a solvable completely
reducible `G`, some `x ∈ W³` is fixed only by elements acting trivially on `W`. -/
theorem exists_fix_of_seressIrreducible {P : ℕ → Prop} (hSI : SeressIrreducible P) (hP : P p)
    {G : Subgroup (V ≃ₗ[ZMod p] V)} (hG : Group.IsSolvable G) (hcr : IsCompletelyReducibleLin G)
    {W : Submodule (ZMod p) V} (hW : IsInvariantLin G W) :
    ∃ x : Fin 3 → V, (∀ j, x j ∈ W) ∧ ∀ g ∈ G, (∀ j, g (x j) = x j) → ∀ w ∈ W, g w = w := by
  induction hd : Module.finrank (ZMod p) W using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hirr : IsIrreducibleSubspace G W
  · -- An irreducible summand: a base of the restricted group.
    obtain ⟨y, hy⟩ := hSI p hP W (restrictGroup G W hW) (isSolvable_restrictGroup hW)
      hirr.isIrreducibleLin_restrictGroup
    refine ⟨fun j => y j, fun j => (y j).2, fun g hg hfix => ?_⟩
    refine (restrictHom_eq_one_iff hW ⟨g, hg⟩).mp (hy _ ⟨⟨g, hg⟩, rfl⟩ fun j => ?_)
    exact Subtype.ext (by rw [restrictHom_apply]; exact hfix j)
  by_cases hbot : W = ⊥
  · refine ⟨0, fun _ => W.zero_mem, fun g _ _ w hw => ?_⟩
    rw [hbot, Submodule.mem_bot] at hw
    rw [hw, map_zero]
  -- A reducible summand: split it as `U ⊕ U'` with both parts invariant.
  obtain ⟨U, hU, hUW, hU0, hUW'⟩ : ∃ U, IsInvariantLin G U ∧ U ≤ W ∧ U ≠ ⊥ ∧ U ≠ W := by
    by_contra hcon
    refine hirr ⟨hW, hbot, fun U hU hUW => ?_⟩
    by_contra h
    exact hcon ⟨U, hU, hUW, (not_or.mp h).1, (not_or.mp h).2⟩
  obtain ⟨U', hU', hU'W, hinf, hsup⟩ := hcr.exists_compl_of_le hU hW hUW
  have hlt' : U' < W := by
    refine lt_of_le_of_ne hU'W fun h => hU0 ?_
    rw [← inf_eq_left.mpr hUW, ← h, hinf]
  obtain ⟨x, hxU, hx⟩ :=
    ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUW hUW')) hU rfl
  obtain ⟨y, hyU', hy⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt') hU' rfl
  refine ⟨x + y, fun j => W.add_mem (hUW (hxU j)) (hU'W (hyU' j)), fun g hg hfix => ?_⟩
  have hxy : ∀ j, g (x j) = x j ∧ g (y j) = y j := by
    intro j
    have hj : g (x j) + g (y j) = x j + y j := by
      rw [← map_add]
      exact hfix j
    have h1 : g (x j) - x j ∈ U := U.sub_mem (hU g hg _ (hxU j)) (hxU j)
    have h2 : g (x j) - x j ∈ U' := by
      rw [sub_eq_sub_iff_add_eq_add.mpr (by rw [hj, add_comm] : g (x j) + g (y j) = y j + x j)]
      exact U'.sub_mem (hyU' j) (hU' g hg _ (hyU' j))
    have h0 : g (x j) - x j = 0 := by
      have := Submodule.mem_inf.mpr ⟨h1, h2⟩
      rwa [hinf, Submodule.mem_bot] at this
    have hgx : g (x j) = x j := sub_eq_zero.mp h0
    refine ⟨hgx, ?_⟩
    rw [hgx] at hj
    exact add_left_cancel hj
  intro w hw
  rw [← hsup] at hw
  obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add, hx g hg (fun j => (hxy j).1) u hu, hy g hg (fun j => (hxy j).2) u' hu']

/-- **[HM16, §4]**: from `SeressIrreducible P`, a solvable completely reducible group over `𝔽_p`
with `P p` has a base of size `3`. -/
theorem exists_isBaseLin_of_seressIrreducible {P : ℕ → Prop} (hSI : SeressIrreducible P)
    (hP : P p) {G : Subgroup (V ≃ₗ[ZMod p] V)} (hG : Group.IsSolvable G)
    (hcr : IsCompletelyReducibleLin G) : ∃ v : Fin 3 → V, IsBaseLin G v := by
  obtain ⟨x, -, hx⟩ := exists_fix_of_seressIrreducible hSI hP hG hcr (isInvariantLin_top G)
  exact ⟨x, fun g hg hfix => LinearEquiv.ext fun w => hx g hg hfix w Submodule.mem_top⟩

end DirectSum

/-! ## The primes `2` and `3` -/

section SmallPrimes

variable {P : ℕ → Prop}

/-- A base of size `3` for `p` with `P p`, in the matrix form of `Cited/Structural.lean`. -/
theorem exists_isBaseGL_of_seressIrreducible (hSI : SeressIrreducible P) {p : ℕ} (hp : p.Prime)
    (hP : P p) (n : ℕ) (G : Subgroup (GL (Fin n) (ZMod p))) (hG : Group.IsSolvable G)
    (hcr : IsCompletelyReducibleGL G) : ∃ v : Fin 3 → Fin n → ZMod p, IsBaseGL G v := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isSolvable_mapGL_iff] at hG
  rw [isCompletelyReducibleGL_iff] at hcr
  obtain ⟨v, hv⟩ := exists_isBaseLin_of_seressIrreducible hSI hP hG hcr
  exact ⟨v, (isBaseGL_iff_isBaseLin G v).mpr hv⟩

/-- **`p = 2`**: over `𝔽₂` a base is a strong base. -/
theorem exists_isStrongBaseGL_two (hSI : SeressIrreducible (· ≤ 3)) (n : ℕ)
    (G : Subgroup (GL (Fin n) (ZMod 2))) (hG : Group.IsSolvable G)
    (hcr : IsCompletelyReducibleGL G) : ∃ v : Fin 3 → Fin n → ZMod 2, IsStrongBaseGL G v := by
  rw [isSolvable_mapGL_iff] at hG
  rw [isCompletelyReducibleGL_iff] at hcr
  obtain ⟨v, hv⟩ := exists_isBaseLin_of_seressIrreducible (p := 2) hSI (by norm_num) hG hcr
  exact ⟨v, (isStrongBaseGL_iff_isStrongBaseLin G v).mpr (isStrongBaseLin_of_isBaseLin_zmod_two hv)⟩

/-- **`p = 3`** ([HM16, §2]: "we can (and we will) always assume … that `G` contains `Z`"):
`GZ` is solvable and completely reducible, so it has a base of size `3`, hence a strong base of
size `3` by [HM16, Corollary 3.3]; a strong base of `GZ` is one of `G`. -/
theorem exists_isStrongBaseGL_three (hSI : SeressIrreducible (· ≤ 3))
    (hQ3 : HM16StrongBaseQ3) (n : ℕ) (G : Subgroup (GL (Fin n) (ZMod 3)))
    (hG : Group.IsSolvable G) (hcr : IsCompletelyReducibleGL G) :
    ∃ v : Fin 3 → Fin n → ZMod 3, IsStrongBaseGL G v := by
  rw [isSolvable_mapGL_iff] at hG
  rw [isCompletelyReducibleGL_iff] at hcr
  have hHs : Group.IsSolvable (mapGL G ⊔ scalarSubgroup (ZMod 3) (Fin n → ZMod 3) :
      Subgroup _) := isSolvable_sup_scalarSubgroup
  have hHcr := isCompletelyReducibleLin_sup_scalarSubgroup_iff.mpr hcr
  obtain ⟨v, hv⟩ := exists_isBaseLin_of_seressIrreducible (p := 3) hSI (by norm_num) hHs hHcr
  obtain ⟨w, hw⟩ := hQ3 _ _ hHs le_sup_right ⟨v, hv⟩
  exact ⟨w, (isStrongBaseGL_iff_isStrongBaseLin G w).mpr (hw.mono le_sup_left)⟩

end SmallPrimes

/-! ## The statements -/

theorem prime_le_three {p : ℕ} (hp : p.Prime) (hp3 : p ≤ 3) : p = 2 ∨ p = 3 := by
  have := hp.two_le
  omega

/-- **Option (O2)** from the interfaces: strong bases of size `3` for `p ∈ {2, 3}`. -/
theorem halasiMarotiSmallP_of (hSI : SeressIrreducible (· ≤ 3)) (hQ3 : HM16StrongBaseQ3) :
    HalasiMarotiSmallP := by
  intro p hp hp3 n G hG hcr
  rcases prime_le_three hp hp3 with rfl | rfl
  · exact exists_isStrongBaseGL_two hSI n G hG hcr
  · exact exists_isStrongBaseGL_three hSI hQ3 n G hG hcr

/-- **`HalasiMaroti` from its two clauses**: `p ∈ {2, 3}` and `p ≥ 5` (`4` is not prime). -/
theorem halasiMaroti_of_smallP (hS : HalasiMarotiSmallP) (hL : HM16LargeP) : HalasiMaroti := by
  intro p hp n G hG hcr
  by_cases hp3 : p ≤ 3
  · have hif : (if p ≤ 4 then 3 else 2) = 3 := by split_ifs <;> omega
    rw [hif]
    exact hS p hp hp3 n G hG hcr
  · have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by decide)
    have hif : (if p ≤ 4 then 3 else 2) = 2 := by split_ifs <;> omega
    rw [hif]
    exact hL p hp (by omega) n G hG hcr

/-- **The approved statement from the interfaces**: [Ser96, Theorem 1.1] for `p ∈ {2, 3}`
(WS1–WS4), [HM16, Corollary 3.3] for `q = 3` (WS4), and the clause `p ≥ 5` (WS5, pending). -/
theorem halasiMaroti_of (hSI : SeressIrreducible (· ≤ 3)) (hQ3 : HM16StrongBaseQ3)
    (hL : HM16LargeP) : HalasiMaroti :=
  halasiMaroti_of_smallP (halasiMarotiSmallP_of hSI hQ3) hL

/-- **Option (O3) from the interfaces**: [Ser96, Theorem 1.1] for every prime. -/
theorem baseThreeAllP_of (hSI : SeressIrreducible fun _ => True) : BaseThreeAllP :=
  fun _ hp n G hG hcr => exists_isBaseGL_of_seressIrreducible hSI hp trivial n G hG hcr

/-- **Bases for `p ∈ {2, 3}` from the interfaces**: [Ser96, Theorem 1.1] for `p ∈ {2, 3}`
alone. -/
theorem baseThreeSmallP_of (hSI : SeressIrreducible (· ≤ 3)) : BaseThreeSmallP :=
  fun _ hp hp3 n G hG hcr => exists_isBaseGL_of_seressIrreducible hSI hp hp3 n G hG hcr

/-- The approved statement implies option (O3) (`HalasiMaroti.exists_isBaseGL_three`). -/
theorem baseThreeAllP_of_halasiMaroti (h : HalasiMaroti) : BaseThreeAllP := by
  intro p hp n G hG hcr
  have := hG
  exact h.exists_isBaseGL_three hp G hcr

/-- Option (O2) gives bases for `p ∈ {2, 3}`. -/
theorem HalasiMarotiSmallP.baseThreeSmallP (h : HalasiMarotiSmallP) : BaseThreeSmallP := by
  intro p hp hp3 n G hG hcr
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := h p hp hp3 n G hG hcr
  obtain ⟨w, hw⟩ := hv.exists_isBaseGL (by norm_num)
  exact ⟨w, hw⟩

/-- Option (O3) gives bases for `p ∈ {2, 3}`. -/
theorem BaseThreeAllP.baseThreeSmallP (h : BaseThreeAllP) : BaseThreeSmallP :=
  fun p hp _ n G hG hcr => h p hp n G hG hcr

end ShortestVectorLIP.HM16
