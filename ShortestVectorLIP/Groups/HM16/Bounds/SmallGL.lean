import ShortestVectorLIP.Groups.HM16.Bounds.Sp42

/-!
# [HM16] for solvable groups: small linear groups (M5, workstream WS2)

Order bounds for irreducible solvable subgroups of small `GL(d, p)` (plan `M5-plan.md`, §3.2,
"small linear facts"), from the block bound and WS1's structure:

* `card_le_of_imprimitive_zmod`: an irreducible group with a system of imprimitivity of `k`
  blocks has `k d' = d` and `|G| ≤ |GL(d', p)|^k · k!` (`|GL(d', p)|` bounded by
  `(p^{d'} - 1)(p^{d'} - 2) ⋯`, `card_linearEquiv_le_zmod`).
* `card_le_ninetysix_of_finrank_two_zmod_five`: irreducible solvable `G ≤ GL(2, 5)` has
  `|G| ≤ 96` (used by WS4 for primitive solvable permutation groups of degree `25`).
* `card_le_seventyeight_of_finrank_three_zmod_three`: irreducible solvable `G ≤ GL(3, 3)` has
  `|G| ≤ 78 = |ΓL(1, 27)|` (degree `27`).

Also `smallSpBounds_of_sp43_sp82`: `SmallSpBounds` from `sp43` and `sp82` (the fields `sp2`,
`sp42` are proved).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.2, proof of Theorem 1.2).
-/

namespace ShortestVectorLIP.HM16

open MulAction

/-- `|GL(d, p)|` is at most the number of injections of a basis into the nonzero vectors. -/
theorem card_linearEquiv_le_zmod {p : ℕ} [Fact p.Prime] {U : Type*} [AddCommGroup U]
    [Module (ZMod p) U] [FiniteDimensional (ZMod p) U] {d : ℕ}
    (hd : Module.finrank (ZMod p) U = d) :
    Nat.card (U ≃ₗ[ZMod p] U) ≤ (p ^ d - 1).descFactorial d := by
  classical
  have : Finite U := Module.finite_of_finite (ZMod p)
  let _ : Fintype U := Fintype.ofFinite U
  let b := Module.finBasisOfFinrankEq (ZMod p) U hd
  let φ : (U ≃ₗ[ZMod p] U) → (Fin d ↪ {x : U // x ≠ 0}) := fun g =>
    ⟨fun i => ⟨g (b i), fun h => b.ne_zero i (g.injective (h.trans (map_zero g).symm))⟩,
      fun i j h => b.injective (g.injective (congrArg Subtype.val h))⟩
  have hφ : Function.Injective φ := fun g h hgh =>
    b.ext' fun i => congrArg Subtype.val (DFunLike.congr_fun hgh i)
  have hcard : Fintype.card {x : U // x ≠ 0} = p ^ d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
      natCard_eq_pow_finrank_zmod_ws2 (q := p), hd]
  refine (Nat.card_le_card_of_injective φ hφ).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, hcard, Fintype.card_fin]

section Imprimitive

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

/-- **The imprimitive bound**: if `G` is irreducible with a system of imprimitivity of `k`
blocks, then the blocks have a common dimension `d'` with `k d' = dim V`, and
`|G| ≤ |GL(d', p)|^k · k!`. -/
theorem card_le_of_imprimitive_zmod {G : Subgroup (V ≃ₗ[ZMod p] V)} (hirr : IsIrreducibleLin G)
    {k : ℕ} {W : Fin k → Submodule (ZMod p) V} (hW : IsImprimitivitySystem G W) :
    ∃ d' : ℕ, k * d' = Module.finrank (ZMod p) V ∧
      Nat.card G ≤ ((p ^ d' - 1).descFactorial d') ^ k * k.factorial := by
  classical
  have hfin : Finite V := Module.finite_of_finite (ZMod p)
  have hB : IsBlockFamily G W := hW.isBlockFamily
  have hk2 : 2 ≤ k := hW.two_le
  refine ⟨Module.finrank (ZMod p) (W ⟨0, by omega⟩), ?_, ?_⟩
  · have hdi : ∀ i, Module.finrank (ZMod p) (W i) = Module.finrank (ZMod p) (W ⟨0, by omega⟩) :=
      fun i => hW.finrank_eq_ws2 hirr i _
    have h := hB.card_eq_prod
    simp_rw [natCard_eq_pow_finrank_zmod_ws2 (q := p), hdi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
    have h' := Nat.pow_right_injective (Fact.out : p.Prime).two_le h
    linarith [mul_comm k (Module.finrank (ZMod p) (W ⟨0, by omega⟩))]
  · have hHi : ∀ i, Nat.card (IsBlockFamily.blockGroup G W i) ≤
        (p ^ Module.finrank (ZMod p) (W ⟨0, by omega⟩) - 1).descFactorial
          (Module.finrank (ZMod p) (W ⟨0, by omega⟩)) :=
      fun i => (Subgroup.card_le_card_group _).trans
        (card_linearEquiv_le_zmod (hW.finrank_eq_ws2 hirr i _))
    have hR : Nat.card hB.blockPerm.range ≤ k.factorial := by
      have := Subgroup.card_le_card_group hB.blockPerm.range
      rwa [Nat.card_perm, Nat.card_fin] at this
    have hprod := Finset.prod_le_pow_card Finset.univ
      (fun i => Nat.card (IsBlockFamily.blockGroup G W i)) _ (fun i _ => hHi i)
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    exact hB.card_le.trans (Nat.mul_le_mul hprod hR)

end Imprimitive

/-- An irreducible group that is not primitive has a system of imprimitivity. -/
theorem exists_imprimitivitySystem_ws2 {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    {G : Subgroup (U ≃ₗ[F] U)} (hirr : IsIrreducibleLin G) (hprim : ¬ IsPrimitiveLin G) :
    ∃ k, ∃ W : Fin k → Submodule F U, IsImprimitivitySystem G W := by
  by_contra h
  push Not at h
  exact hprim ⟨hirr, fun k W => h k W⟩

/-- `5` is prime (an instance, so that `ZMod 5` is a field). -/
instance fact_prime_five_ws2 : Fact (Nat.Prime 5) :=
  ⟨by norm_num⟩

/-- **Irreducible solvable subgroups of `GL(2, 5)` have order at most `96`.** -/
theorem card_le_ninetysix_of_finrank_two_zmod_five (hS : MaxPrimitiveStructure)
    {V : Type} [AddCommGroup V] [Module (ZMod 5) V] [FiniteDimensional (ZMod 5) V]
    (hdim : Module.finrank (ZMod 5) V = 2) (G : Subgroup (V ≃ₗ[ZMod 5] V))
    (hsolv : Group.IsSolvable G) (hirr : IsIrreducibleLin G) : Nat.card G ≤ 96 := by
  have : Nontrivial V := hirr.1
  by_cases hprim : IsPrimitiveLin G
  · obtain ⟨H, hGH, hH⟩ := exists_isMaxSolvablePrimitive_le G hsolv hprim
    obtain ⟨D, hC, -⟩ := hS 5 V H hH
    have hfr := D.finrank_eq
    rw [hdim] at hfr
    refine (Subgroup.card_le_of_le hGH).trans ?_
    have he2 : D.e ≤ 2 := Nat.le_of_dvd (by norm_num) (Dvd.intro_left _ hfr.symm)
    rcases (by omega : D.e = 0 ∨ D.e = 1 ∨ D.e = 2) with he | he | he
    · rw [he, mul_zero] at hfr; omega
    · have ha : D.a = 2 := by rw [he, mul_one] at hfr; exact hfr.symm
      have := D.card_le_of_e_eq_one hC he
      rw [ha] at this
      exact this.trans (by norm_num)
    · -- `e = 2`, `a = 1`: `|H| ≤ |C| ≤ |Sp(2, 2)| · 4 · 4`
      have ha : D.a = 1 := by rw [he] at hfr; omega
      have hsp : SolvableSpBound 2 2 6 := solvableSpBound_two 2
      have hCB := hC (fun _ => 6) (by
        intro q hq
        rw [he, Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hq
        subst hq
        rw [he, Nat.Prime.factorization_self Nat.prime_two]
        exact hsp)
      rw [he, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton] at hCB
      have hA := D.card_A_le
      rw [ha] at hA
      have hHC : Nat.card H ≤ D.a * Nat.card D.C :=
        Nat.le_of_dvd (Nat.mul_pos (by omega) Nat.card_pos) D.index_dvd
      calc Nat.card H ≤ D.a * Nat.card D.C := hHC
        _ ≤ 1 * (6 * Nat.card D.B) := by rw [ha]; exact Nat.mul_le_mul_left _ hCB
        _ = 24 * Nat.card D.A := by rw [D.card_B, he]; ring
        _ ≤ 24 * 4 := Nat.mul_le_mul_left _ hA
        _ = 96 := by norm_num
  · obtain ⟨k, W, hW⟩ := exists_imprimitivitySystem_ws2 hirr hprim
    obtain ⟨d', hkd, hbound⟩ := card_le_of_imprimitive_zmod hirr hW
    rw [hdim] at hkd
    have hk2 := hW.two_le
    have hd1 : 1 ≤ d' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hkd; omega
    have hk : k = 2 := by
      rcases (by omega : k = 2 ∨ 3 ≤ k) with h | h
      · exact h
      · nlinarith
    have hd : d' = 1 := by rw [hk] at hkd; omega
    rw [hk, hd] at hbound
    exact hbound.trans (by decide)

/-- **Irreducible solvable subgroups of `GL(3, 3)` have order at most `78 = |ΓL(1, 27)|`.** -/
theorem card_le_seventyeight_of_finrank_three_zmod_three (hS : MaxPrimitiveStructure)
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (hdim : Module.finrank (ZMod 3) V = 3) (G : Subgroup (V ≃ₗ[ZMod 3] V))
    (hsolv : Group.IsSolvable G) (hirr : IsIrreducibleLin G) : Nat.card G ≤ 78 := by
  have : Nontrivial V := hirr.1
  by_cases hprim : IsPrimitiveLin G
  · obtain ⟨H, hGH, hH⟩ := exists_isMaxSolvablePrimitive_le G hsolv hprim
    obtain ⟨D, hC, -⟩ := hS 3 V H hH
    have hfr := D.finrank_eq
    rw [hdim] at hfr
    refine (Subgroup.card_le_of_le hGH).trans ?_
    have he3 : D.e ≤ 3 := Nat.le_of_dvd (by norm_num) (Dvd.intro_left _ hfr.symm)
    have he : D.e = 1 := by
      rcases (by omega : D.e = 0 ∨ D.e = 1 ∨ D.e = 2 ∨ D.e = 3) with he | he | he | he
      · rw [he, mul_zero] at hfr; omega
      · exact he
      · rw [he] at hfr; omega
      · -- `3 ∣ e` would force `3 ∣ 3^a - 1`
        have ha : D.a = 1 := by rw [he] at hfr; omega
        have := D.prime_dvd 3 Nat.prime_three (by rw [he])
        rw [ha] at this
        norm_num at this
    have ha : D.a = 3 := by rw [he, mul_one] at hfr; exact hfr.symm
    have := D.card_le_of_e_eq_one hC he
    rw [ha] at this
    exact this.trans (by norm_num)
  · obtain ⟨k, W, hW⟩ := exists_imprimitivitySystem_ws2 hirr hprim
    obtain ⟨d', hkd, hbound⟩ := card_le_of_imprimitive_zmod hirr hW
    rw [hdim] at hkd
    have hk2 := hW.two_le
    have hd1 : 1 ≤ d' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hkd; omega
    have hk : k = 3 := by
      rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with h | h | h
      · rw [h] at hkd; omega
      · exact h
      · nlinarith
    have hd : d' = 1 := by rw [hk] at hkd; omega
    rw [hk, hd] at hbound
    exact hbound.trans (by decide)

/-- **`SmallSpBounds` from its two open fields** (`sp2` and `sp42` are proved:
`solvableSpBound_two`, `solvableSpBound_four_two_of`). -/
theorem smallSpBounds_of_sp43_sp82 (hS : MaxPrimitiveStructure) (hPW : PalfyWolf)
    (h43 : SolvableSpBound 3 4 2304) (h82 : Sp82Dichotomy) : SmallSpBounds :=
  ⟨solvableSpBound_two, solvableSpBound_four_two_of hS hPW, h43, h82⟩

end ShortestVectorLIP.HM16
