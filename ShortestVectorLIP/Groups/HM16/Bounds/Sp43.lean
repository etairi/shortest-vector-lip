import ShortestVectorLIP.Groups.HM16.Bounds.SmallGL

/-!
# [HM16] for solvable groups: the bound `2304` in `Sp(4, 3)` (M5, workstream WS2)

The field `sp43` of `SmallSpBounds`: a solvable completely reducible group of isometries of a
nondegenerate alternating form on `𝔽₃⁴` has order at most `2304`
(`solvableSpBound_four_three_of`). This is weaker than the `1152` of [Ser96, Lemma 2.10]; the
use of `sp43` (the case `(p^a, e) = (4, 9)` of [Ser96, §2]) needs only `2304` (decision of
2026-12-03). The proof follows [Ser96, Lemma 2.10], except in the primitive case:

* `G` reducible: `G` embeds into `G|_U × G|_{U'}` for invariant complements `U`, `U'`
  (`exists_card_le_mul_restrictGroup_ws2b`), and Pálfy–Wolf on each summand gives at most `4`,
  `48`, `576` in dimension `1`, `2`, `3`, so `|G| ≤ 4 · 576 = 48 · 48 = 2304`;
* `G` irreducible, imprimitive with one-dimensional blocks: `|G| ≤ 2⁴ · 4! = 384`;
* `G` irreducible, imprimitive with two `2`-dimensional blocks `W₀`, `W₁`: the form on a block
  is zero or nondegenerate (`bilinForm_eq_zero_or_nondegenerate_ws2b`). If both blocks are
  nondegenerate, the induced groups are isometry groups of symplectic planes, so
  `|G| ≤ 24² · 2 = 1152`. If a block `W_j` is totally isotropic, an isometry preserving `W_j`
  and fixing the other block pointwise is the identity (`eq_one_of_isotropic_compl_ws2b`), so
  the kernel of the block action embeds into `GL(W_i)` and `|G| ≤ 2 · 56`;
* `G` primitive: in a maximal solvable primitive overgroup `H` with `SeressData`, `ae = 4`:
  `e = 1` gives `|H| ≤ 4 · 80`; `e = 2` gives `|H| ≤ 2 · 6 · 4 · 8 = 384` (`sp2`); `e = 4`,
  `a = 1` gives `|H| ≤ |C| ≤ 72 · |B| = 72 · 16 · 2 = 2304` (`sp42`). Seress improves the last
  case to `1152` using the type of `B`; that step is not needed here (and its stated reason,
  "`D∘D` contains elements of determinant `-1`", is false; see `M5-WS2-handoff.md`).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.2, Lemma 2.10).
-/

namespace ShortestVectorLIP.HM16

open Module MulAction

/-! ## Reducible groups embed into the product of their restrictions -/

section Reducible

variable {q : ℕ} [Fact q.Prime] {V : Type} [AddCommGroup V] [Module (ZMod q) V]
  [FiniteDimensional (ZMod q) V]

/-- **The reducible split**: a reducible completely reducible group `G` has invariant
complementary nonzero subspaces `U`, `U'` with `|G| ≤ |G|_U| · |G|_{U'}|`. -/
theorem exists_card_le_mul_restrictGroup_ws2b [Nontrivial V] (G : Subgroup (V ≃ₗ[ZMod q] V))
    (hcr : IsCompletelyReducibleLin G) (hnirr : ¬ IsIrreducibleLin G) :
    ∃ (U U' : Submodule (ZMod q) V) (hU : IsInvariantLin G U) (hU' : IsInvariantLin G U'),
      U ≠ ⊥ ∧ U' ≠ ⊥ ∧ finrank (ZMod q) U + finrank (ZMod q) U' = finrank (ZMod q) V ∧
      Nat.card G ≤ Nat.card (restrictGroup G U hU) * Nat.card (restrictGroup G U' hU') := by
  obtain ⟨U, hU, hUne⟩ : ∃ U : Submodule (ZMod q) V, IsInvariantLin G U ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra h
    push Not at h
    exact hnirr ⟨inferInstance, fun U hU => by
      by_cases h0 : U = ⊥
      · exact Or.inl h0
      · exact Or.inr (h U hU h0)⟩
  obtain ⟨U', hU', hc⟩ := hcr U hU
  have hU'ne : U' ≠ ⊥ := fun h => hUne.2 (by rw [h] at hc; exact eq_top_of_isCompl_bot hc)
  refine ⟨U, U', hU, hU', hUne.1, hU'ne, Submodule.finrank_add_eq_of_isCompl hc, ?_⟩
  let φ : G → restrictGroup G U hU × restrictGroup G U' hU' := fun g =>
    (⟨restrictHom G U hU g, g, rfl⟩, ⟨restrictHom G U' hU' g, g, rfl⟩)
  have hφ : Function.Injective φ := by
    intro g g' hgg'
    have e1 : ∀ u ∈ U, (g : V ≃ₗ[ZMod q] V) u = (g' : V ≃ₗ[ZMod q] V) u := fun u hu => by
      have := congrArg (fun x => (((x.1 : U ≃ₗ[ZMod q] U) ⟨u, hu⟩ : U) : V)) hgg'
      simpa [φ] using this
    have e2 : ∀ u ∈ U', (g : V ≃ₗ[ZMod q] V) u = (g' : V ≃ₗ[ZMod q] V) u := fun u hu => by
      have := congrArg (fun x => (((x.2 : U' ≃ₗ[ZMod q] U') ⟨u, hu⟩ : U') : V)) hgg'
      simpa [φ] using this
    have htop : (⊤ : Submodule (ZMod q) V) ≤ LinearMap.eqLocus
        ((g : V ≃ₗ[ZMod q] V) : V →ₗ[ZMod q] V) ((g' : V ≃ₗ[ZMod q] V) : V →ₗ[ZMod q] V) := by
      rw [← hc.sup_eq_top]
      exact sup_le (fun u hu => LinearMap.mem_eqLocus.mpr (e1 u hu))
        (fun u hu => LinearMap.mem_eqLocus.mpr (e2 u hu))
    exact Subtype.ext (LinearEquiv.ext fun v => LinearMap.mem_eqLocus.mp (htop Submodule.mem_top))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective φ hφ

end Reducible

/-- An upper bound read off from a Pálfy–Wolf inequality over `𝔽₃`. -/
theorem le_of_pw_zmod_three_ws2b {n d m : ℕ} (h : 24 ^ 4 * n ^ 12 ≤ 3 ^ (d * 27))
    (hm : 3 ^ (d * 27) < 24 ^ 4 * (m + 1) ^ 12) : n ≤ m := by
  by_contra hlt
  push Not at hlt
  have : 24 ^ 4 * (m + 1) ^ 12 ≤ 24 ^ 4 * n ^ 12 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt 12)
  omega

/-- **Reducible solvable completely reducible subgroups of `GL(4, 3)` have order at most
`2304`** (Pálfy–Wolf on the two summands: at most `4`, `48`, `576` in dimension `1`, `2`, `3`). -/
theorem card_le_of_reducible_finrank_four_zmod_three (hPW : PalfyWolf) {V : Type}
    [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (hdim : finrank (ZMod 3) V = 4) (G : Subgroup (V ≃ₗ[ZMod 3] V))
    (hsolv : Group.IsSolvable G) (hcr : IsCompletelyReducibleLin G)
    (hnirr : ¬ IsIrreducibleLin G) : Nat.card G ≤ 2304 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by omega)
  obtain ⟨U, U', hU, hU', hUb, hU'b, hsum, hcard⟩ :=
    exists_card_le_mul_restrictGroup_ws2b G hcr hnirr
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUb
  have : Nontrivial U' := Submodule.nontrivial_iff_ne_bot.mpr hU'b
  have h1 := hPW 3 U (restrictGroup G U hU) (isSolvable_restrictGroup hU) (hcr.restrict hU)
  have h2 := hPW 3 U' (restrictGroup G U' hU') (isSolvable_restrictGroup hU') (hcr.restrict hU')
  rw [natCard_eq_pow_finrank_zmod_ws2 (q := 3) (W := U), ← pow_mul] at h1
  rw [natCard_eq_pow_finrank_zmod_ws2 (q := 3) (W := U'), ← pow_mul] at h2
  have hd1 : 0 < finrank (ZMod 3) U :=
    Nat.pos_of_ne_zero fun h => hUb (Submodule.finrank_eq_zero.mp h)
  have hd2 : 0 < finrank (ZMod 3) U' :=
    Nat.pos_of_ne_zero fun h => hU'b (Submodule.finrank_eq_zero.mp h)
  rw [hdim] at hsum
  refine hcard.trans ?_
  rcases (by omega : finrank (ZMod 3) U = 1 ∨ finrank (ZMod 3) U = 2 ∨
      finrank (ZMod 3) U = 3) with h | h | h
  · have h' : finrank (ZMod 3) U' = 3 := by omega
    rw [h] at h1
    rw [h'] at h2
    have b1 := le_of_pw_zmod_three_ws2b (m := 4) h1 (by norm_num)
    have b2 := le_of_pw_zmod_three_ws2b (m := 576) h2 (by norm_num)
    exact (Nat.mul_le_mul b1 b2).trans (by norm_num)
  · have h' : finrank (ZMod 3) U' = 2 := by omega
    rw [h] at h1
    rw [h'] at h2
    have b1 := le_of_pw_zmod_three_ws2b (m := 48) h1 (by norm_num)
    have b2 := le_of_pw_zmod_three_ws2b (m := 48) h2 (by norm_num)
    exact (Nat.mul_le_mul b1 b2).trans (by norm_num)
  · have h' : finrank (ZMod 3) U' = 1 := by omega
    rw [h] at h1
    rw [h'] at h2
    have b1 := le_of_pw_zmod_three_ws2b (m := 576) h1 (by norm_num)
    have b2 := le_of_pw_zmod_three_ws2b (m := 4) h2 (by norm_num)
    exact (Nat.mul_le_mul b1 b2).trans (by norm_num)

/-! ## Alternating forms on planes; isotropic complements -/

/-- An alternating form on a plane is zero or nondegenerate. -/
theorem bilinForm_eq_zero_or_nondegenerate_ws2b {F U : Type*} [Field F] [AddCommGroup U]
    [Module F U] [FiniteDimensional F U] (hdim : finrank F U = 2)
    (β : LinearMap.BilinForm F U) (hβ : β.IsAlt) : (∀ x y, β x y = 0) ∨ β.Nondegenerate := by
  by_cases h : ∀ x y, β x y = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨x, y, hxy⟩ := h
  have hyx : β y x = -β x y := by rw [← hβ.neg_eq]
  have hli : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (β x) hst
    have h2 := congrArg (fun z => β z y) hst
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hβ.self_eq_zero, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero,
      LinearMap.zero_apply] at h1 h2
    exact ⟨(mul_eq_zero.mp h2).resolve_right hxy, (mul_eq_zero.mp h1).resolve_right hxy⟩
  have hspan : Submodule.span F {x, y} = ⊤ := by
    have := hli.span_eq_top_of_card_eq_finrank (by simp [hdim])
    rwa [Matrix.range_cons_cons_empty] at this
  have key : ∀ z, β z x = 0 → β z y = 0 → z = 0 := by
    intro z hzx hzy
    have hz : z ∈ Submodule.span F {x, y} := hspan ▸ Submodule.mem_top
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hβ.self_eq_zero, smul_eq_mul, mul_zero, add_zero, zero_add, hyx] at hzx hzy
    have ha : a = 0 := (mul_eq_zero.mp hzy).resolve_right hxy
    have hb : b = 0 := by
      rcases mul_eq_zero.mp hzx with hb | hb
      · exact hb
      · exact absurd (neg_eq_zero.mp hb) hxy
    rw [ha, hb, zero_smul, zero_smul, add_zero]
  refine ⟨fun z hz => key z (hz x) (hz y), fun z hz => key z ?_ ?_⟩
  · rw [← hβ.neg_eq, hz x, neg_zero]
  · rw [← hβ.neg_eq, hz y, neg_zero]

/-- **The Lagrangian-pair argument** ([Ser96, proof of Lemma 2.10]): if `V = U ⊕ U'` (only
`U ⊔ U' = ⊤` is used) with `U'` totally isotropic for a nondegenerate form `ω`, then an
isometry preserving `U'` and fixing `U` pointwise is the identity. -/
theorem eq_one_of_isotropic_compl_ws2b {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ω : LinearMap.BilinForm F V) (hnd : ω.Nondegenerate) {U U' : Submodule F V}
    (hsup : U ⊔ U' = ⊤) (hU' : ∀ x ∈ U', ∀ y ∈ U', ω x y = 0) (g : V ≃ₗ[F] V)
    (hiso : ∀ x y, ω (g x) (g y) = ω x y) (hgU' : ∀ v ∈ U', g v ∈ U')
    (hfix : ∀ u ∈ U, g u = u) : g = 1 := by
  have hU'fix : ∀ y ∈ U', g y = y := by
    intro y hy
    have hd : g y - y ∈ U' := U'.sub_mem (hgU' y hy) hy
    refine sub_eq_zero.mp (hnd.2 _ fun z => ?_)
    have hz : z ∈ U ⊔ U' := hsup ▸ Submodule.mem_top
    obtain ⟨z0, hz0, z1, hz1, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, LinearMap.add_apply, hU' z1 hz1 _ hd, add_zero, map_sub, ← hiso z0 y,
      hfix z0 hz0, sub_self]
  refine LinearEquiv.ext fun v => ?_
  have hv : v ∈ U ⊔ U' := hsup ▸ Submodule.mem_top
  obtain ⟨v0, hv0, v1, hv1, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, hfix v0 hv0, hU'fix v1 hv1]
  rfl

/-! ## Two `2`-dimensional blocks in `Sp(4, 3)` -/

section TwoBlocks

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

omit [FiniteDimensional (ZMod 3) V] in
/-- `|G| = |block action| · |kernel of the block action|`. -/
theorem IsBlockFamily.card_eq_range_mul_ker_ws2b {G : Subgroup (V ≃ₗ[ZMod 3] V)} {k : ℕ}
    {W : Fin k → Submodule (ZMod 3) V} (hB : IsBlockFamily G W) :
    Nat.card G = Nat.card hB.blockPerm.range * Nat.card hB.blockPerm.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup hB.blockPerm.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange hB.blockPerm).toEquiv]

/-- **[Ser96, proof of Lemma 2.10], `2`-dimensional blocks**: a group of isometries of a
nondegenerate alternating form on `𝔽₃⁴` permuting two `2`-dimensional blocks has order at most
`1152`. -/
theorem card_le_of_two_blocks_zmod_three (ω : LinearMap.BilinForm (ZMod 3) V) (halt : ω.IsAlt)
    (hnd : ω.Nondegenerate) (G : Subgroup (V ≃ₗ[ZMod 3] V))
    (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) {W : Fin 2 → Submodule (ZMod 3) V}
    (hB : IsBlockFamily G W) (hd : ∀ i, finrank (ZMod 3) (W i) = 2) : Nat.card G ≤ 1152 := by
  classical
  have hfin : Finite V := Module.finite_of_finite (ZMod 3)
  have hsup : ∀ i j : Fin 2, i ≠ j → W i ⊔ W j = ⊤ := by
    intro i j hij
    refine eq_top_iff.mpr ?_
    rw [← hB.sup_eq]
    refine iSup_le fun l => ?_
    rcases (by omega : l = i ∨ l = j) with h | h
    · rw [h]; exact le_sup_left
    · rw [h]; exact le_sup_right
  have hR : Nat.card hB.blockPerm.range ≤ 2 := by
    have := Subgroup.card_le_card_group hB.blockPerm.range
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hdich : ∀ i, (∀ x ∈ W i, ∀ y ∈ W i, ω x y = 0) ∨ (ω.restrict (W i)).Nondegenerate := by
    intro i
    rcases bilinForm_eq_zero_or_nondegenerate_ws2b (hd i) (ω.restrict (W i))
      (fun x => halt.self_eq_zero (x : V)) with h | h
    · exact Or.inl fun x hx y hy => h ⟨x, hx⟩ ⟨y, hy⟩
    · exact Or.inr h
  -- the isotropic case: the kernel of the block action embeds into `GL(W i)`
  have hiso_case : ∀ i j : Fin 2, i ≠ j → (∀ x ∈ W j, ∀ y ∈ W j, ω x y = 0) →
      Nat.card G ≤ 1152 := by
    intro i j hij hj
    have hmem : ∀ g : hB.blockPerm.ker, ∀ l,
        ((g : G) : V ≃ₗ[ZMod 3] V) ∈ IsBlockFamily.blockStab G W l :=
      fun g l => hB.mem_blockStab_of_blockPerm (by
        have := g.2
        rw [MonoidHom.mem_ker] at this
        rw [this, Equiv.Perm.one_apply])
    let ι : hB.blockPerm.ker →* IsBlockFamily.blockStab G W i :=
      { toFun := fun g => ⟨_, hmem g i⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let φ := (restrictHom (IsBlockFamily.blockStab G W i) (W i)
      (IsBlockFamily.isInvariantLin_blockStab i)).comp ι
    have hφ : Function.Injective φ := by
      refine (injective_iff_map_eq_one φ).mpr fun g hg => ?_
      rw [MonoidHom.comp_apply, restrictHom_eq_one_iff] at hg
      have hg1 : ((g : G) : V ≃ₗ[ZMod 3] V) = 1 :=
        eq_one_of_isotropic_compl_ws2b ω hnd (hsup i j hij) hj _ (hiso _ (g : G).2)
          (fun v hv => ((hmem g j).2 v).mpr hv) hg
      exact Subtype.ext (Subtype.ext hg1)
    have hK : Nat.card hB.blockPerm.ker ≤ 56 :=
      (Nat.card_le_card_of_injective φ hφ).trans
        ((card_linearEquiv_le_zmod (hd i)).trans (by decide))
    rw [hB.card_eq_range_mul_ker_ws2b]
    calc Nat.card hB.blockPerm.range * Nat.card hB.blockPerm.ker ≤ 2 * 56 :=
          Nat.mul_le_mul hR hK
      _ ≤ 1152 := by norm_num
  rcases hdich 1 with h1 | h1
  · exact hiso_case 0 1 (by decide) h1
  rcases hdich 0 with h0 | h0
  · exact hiso_case 1 0 (by decide) h0
  -- both blocks nondegenerate: the induced groups lie in `Sp(2, 3)`
  have hH : ∀ i, (ω.restrict (W i)).Nondegenerate →
      Nat.card (IsBlockFamily.blockGroup G W i) ≤ 24 := by
    intro i hi
    have := card_le_of_isometry_finrank_two (hd i) (ω.restrict (W i))
      (fun x => halt.self_eq_zero (x : V)) hi (IsBlockFamily.blockGroup G W i) (by
        rintro _ ⟨h, rfl⟩ x y
        simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          restrictHom_apply]
        exact hiso _ h.2.1 x y)
    rwa [ZMod.card] at this
  refine hB.card_le.trans ?_
  rw [Fin.prod_univ_two]
  calc Nat.card (IsBlockFamily.blockGroup G W 0) * Nat.card (IsBlockFamily.blockGroup G W 1) *
        Nat.card hB.blockPerm.range ≤ 24 * 24 * 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (hH 0 h0) (hH 1 h1)) hR
    _ = 1152 := by norm_num

end TwoBlocks

/-! ## The bound -/

section Sp43

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

/-- **Primitive solvable subgroups of `GL(4, 3)` have order at most `2304`** (from
`MaxPrimitiveStructure`, `sp2` and `sp42`; the form is not used). -/
theorem card_le_of_primitive_finrank_four_zmod_three (hS : MaxPrimitiveStructure)
    (hPW : PalfyWolf) (hdim : finrank (ZMod 3) V = 4) (G : Subgroup (V ≃ₗ[ZMod 3] V))
    (hsolv : Group.IsSolvable G) (hprim : IsPrimitiveLin G) : Nat.card G ≤ 2304 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 3) (by omega)
  obtain ⟨H, hGH, hH⟩ := exists_isMaxSolvablePrimitive_le G hsolv hprim
  obtain ⟨D, hC, -⟩ := hS 3 V H hH
  have hfr := D.finrank_eq
  rw [hdim] at hfr
  refine (Subgroup.card_le_of_le hGH).trans ?_
  have ha0 : 0 < D.a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hfr; omega
  have hHC : Nat.card H ≤ D.a * Nat.card D.C :=
    Nat.le_of_dvd (Nat.mul_pos ha0 Nat.card_pos) D.index_dvd
  have hA := D.card_A_le
  have he4 : D.e ∣ 4 := Dvd.intro_left _ hfr.symm
  have hle : D.e ≤ 4 := Nat.le_of_dvd (by norm_num) he4
  interval_cases he : D.e
  · omega
  · -- `e = 1`: `|H| ≤ 4 (3⁴ - 1)`
    have ha : D.a = 4 := by omega
    have := D.card_le_of_e_eq_one hC he
    rw [ha] at this
    exact this.trans (by norm_num)
  · -- `e = 2`, `a = 2`: `|H| ≤ 2 · 6 · 4 · 8`
    have ha : D.a = 2 := by omega
    have hCB := hC (fun _ => 6) (by
      intro r hr
      rw [he, Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hr
      subst hr
      rw [he, Nat.Prime.factorization_self Nat.prime_two]
      exact solvableSpBound_two 2)
    rw [he, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton] at hCB
    rw [ha] at hA hHC
    calc Nat.card H ≤ 2 * Nat.card D.C := hHC
      _ ≤ 2 * (6 * Nat.card D.B) := Nat.mul_le_mul_left _ hCB
      _ = 48 * Nat.card D.A := by rw [D.card_B, he]; ring
      _ ≤ 48 * 8 := Nat.mul_le_mul_left _ hA
      _ ≤ 2304 := by norm_num
  · omega
  · -- `e = 4`, `a = 1`: `|H| ≤ |C| ≤ 72 · 16 · 2`
    have ha : D.a = 1 := by omega
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    have hCB := hC (fun _ => 72) (by
      intro r hr
      rw [he, h4, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
        Finset.mem_singleton] at hr
      subst hr
      rw [he, h4, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      exact solvableSpBound_four_two_of hS hPW)
    rw [he, h4, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Finset.prod_singleton] at hCB
    rw [ha] at hA hHC
    calc Nat.card H ≤ 1 * Nat.card D.C := hHC
      _ ≤ 1 * (72 * Nat.card D.B) := Nat.mul_le_mul_left _ hCB
      _ = 1152 * Nat.card D.A := by rw [D.card_B, he]; ring
      _ ≤ 1152 * 2 := Nat.mul_le_mul_left _ hA
      _ = 2304 := by norm_num

/-- **Solvable completely reducible subgroups of `Sp(4, 3)` have order at most `2304`.** -/
theorem card_le_of_finrank_four_zmod_three_isometry (hS : MaxPrimitiveStructure)
    (hPW : PalfyWolf) (hdim : finrank (ZMod 3) V = 4) (ω : LinearMap.BilinForm (ZMod 3) V)
    (halt : ω.IsAlt) (hnd : ω.Nondegenerate) (G : Subgroup (V ≃ₗ[ZMod 3] V))
    (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) (hsolv : Group.IsSolvable G)
    (hcr : IsCompletelyReducibleLin G) : Nat.card G ≤ 2304 := by
  classical
  have hfin : Finite V := Module.finite_of_finite (ZMod 3)
  by_cases hirr : IsIrreducibleLin G
  swap
  · exact card_le_of_reducible_finrank_four_zmod_three hPW hdim G hsolv hcr hirr
  by_cases hprim : IsPrimitiveLin G
  · exact card_le_of_primitive_finrank_four_zmod_three hS hPW hdim G hsolv hprim
  obtain ⟨k, W, hW⟩ := exists_imprimitivitySystem_ws2 hirr hprim
  have hB : IsBlockFamily G W := hW.isBlockFamily
  have hk2 : 2 ≤ k := hW.two_le
  obtain ⟨d', hkd, hbound⟩ := card_le_of_imprimitive_zmod hirr hW
  rw [hdim] at hkd
  have hd1 : 1 ≤ d' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hkd; omega
  have hk4 : k ≤ 4 := by nlinarith
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with hk | hk | hk
  · -- two blocks of dimension `2`
    subst hk
    have hdi : ∀ i, finrank (ZMod 3) (W i) = finrank (ZMod 3) (W 0) :=
      fun i => hW.finrank_eq_ws2 hirr i 0
    have hsum : finrank (ZMod 3) (W 0) + finrank (ZMod 3) (W 1) = 4 := by
      have h := hB.card_eq_prod
      rw [Fin.prod_univ_two, natCard_eq_pow_finrank_zmod_ws2 (q := 3),
        natCard_eq_pow_finrank_zmod_ws2 (q := 3), natCard_eq_pow_finrank_zmod_ws2 (q := 3),
        ← pow_add, hdim] at h
      exact (Nat.pow_right_injective (by norm_num) h).symm
    have hd : ∀ i, finrank (ZMod 3) (W i) = 2 := fun i => by
      rw [hdi i]; rw [hdi 1] at hsum; omega
    exact (card_le_of_two_blocks_zmod_three ω halt hnd G hiso hB hd).trans (by norm_num)
  · rw [hk] at hkd; omega
  · -- four blocks of dimension `1`: `|G| ≤ 2⁴ · 4!`
    have hd : d' = 1 := by rw [hk] at hkd; omega
    rw [hk, hd] at hbound
    exact hbound.trans (by decide)

end Sp43

/-- **`sp43` of `SmallSpBounds`** (weakened form of [Ser96, Lemma 2.10]): solvable completely
reducible subgroups of `Sp(4, 3)` have order at most `2304`. -/
theorem solvableSpBound_four_three_of (hS : MaxPrimitiveStructure) (hPW : PalfyWolf) :
    SolvableSpBound 3 4 2304 := by
  intro _ W _ _ _ hdim ω halt hnd G hiso hsolv hcr
  exact card_le_of_finrank_four_zmod_three_isometry hS hPW hdim ω halt hnd G hiso hsolv hcr

/-- **`SmallSpBounds` from `Sp82Dichotomy`** (the other three fields are proved). -/
theorem smallSpBounds_of_sp82 (hS : MaxPrimitiveStructure) (hPW : PalfyWolf)
    (h82 : Sp82Dichotomy) : SmallSpBounds :=
  smallSpBounds_of_sp43_sp82 hS hPW (solvableSpBound_four_three_of hS hPW) h82

end ShortestVectorLIP.HM16
