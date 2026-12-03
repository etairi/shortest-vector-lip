import ShortestVectorLIP.Groups.HM16.Bounds.SpBlocks

/-!
# [HM16] for solvable groups: case tools for `Sp(6, 2)` and `Sp(8, 2)` (M5, workstream WS2)

Shared steps of [Ser96, Lemma 2.11] (a) and (b), for a solvable completely reducible group `G`
of isometries of a nondegenerate alternating form `ω` over `𝔽₂`:

* `exists_proper_invariant_ws2b`: a reducible group has a proper nonzero invariant subspace;
* `exists_isotropic_compl`: a totally isotropic invariant `I ≠ 0` has an invariant complement
  `I' ≠ 0` to which restriction is injective;
* `card_le_of_pw_zmod_two`: Pálfy–Wolf over `𝔽₂` in dimension `≤ 5` (`≤ 844`) and `≤ 6`
  (`≤ 4016`);
* `card_le_two_mul_blockGroup_of_isotropic`: with two blocks, one totally isotropic, the kernel
  of the block action embeds into the group induced on the other block.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.11).
-/

namespace ShortestVectorLIP.HM16

open Module

section Tools

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
/-- A reducible group on a nonzero space has a proper nonzero invariant subspace. -/
theorem exists_proper_invariant_ws2b [Nontrivial V] {G : Subgroup (V ≃ₗ[ZMod 2] V)}
    (hnirr : ¬ IsIrreducibleLin G) :
    ∃ U : Submodule (ZMod 2) V, IsInvariantLin G U ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
  by_contra h
  push Not at h
  exact hnirr ⟨inferInstance, fun U hU => by
    by_cases h0 : U = ⊥
    · exact Or.inl h0
    · exact Or.inr (h U hU h0)⟩

/-- **A totally isotropic invariant subspace** `I ≠ 0` has an invariant complement `I' ≠ 0`, and
restriction to `I'` is injective. -/
theorem exists_isotropic_compl {ω : LinearMap.BilinForm (ZMod 2) V} (hnd : ω.Nondegenerate)
    {G : Subgroup (V ≃ₗ[ZMod 2] V)} (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y)
    (hcr : IsCompletelyReducibleLin G) {I : Submodule (ZMod 2) V} (hI : IsInvariantLin G I)
    (hIiso : ∀ x ∈ I, ∀ y ∈ I, ω x y = 0) (hIb : I ≠ ⊥) :
    ∃ (I' : Submodule (ZMod 2) V) (hI' : IsInvariantLin G I'), I' ≠ ⊥ ∧ IsCompl I I' ∧
      finrank (ZMod 2) I' + finrank (ZMod 2) I = finrank (ZMod 2) V ∧
      Function.Injective (restrictHom G I' hI') := by
  obtain ⟨I', hI', hc⟩ := hcr I hI
  refine ⟨I', hI', fun h => ?_, hc,
    by rw [add_comm]; exact Submodule.finrank_add_eq_of_isCompl hc,
    restrictHom_injective_of_isotropic hnd hiso hI hI' (by rw [sup_comm]; exact hc.sup_eq_top)
      hIiso⟩
  rw [h] at hc
  have hI : I = ⊤ := eq_top_of_isCompl_bot hc
  obtain ⟨x, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIb
  exact hx.2 (hnd.1 x fun y => hIiso x (hI ▸ Submodule.mem_top) y (hI ▸ Submodule.mem_top))

/-- An upper bound read off from a Pálfy–Wolf inequality over `𝔽₂`. -/
theorem le_of_pw_zmod_two_ws2b {n d m : ℕ} (h : 24 ^ 4 * n ^ 12 ≤ 2 ^ (d * 27))
    (hm : 2 ^ (d * 27) < 24 ^ 4 * (m + 1) ^ 12) : n ≤ m := by
  by_contra hlt
  push Not at hlt
  have : 24 ^ 4 * (m + 1) ^ 12 ≤ 24 ^ 4 * n ^ 12 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt 12)
  omega

/-- **Pálfy–Wolf over `𝔽₂`**: a solvable completely reducible group on a nonzero space of
dimension at most `5` has order at most `844`, of dimension at most `6` at most `4016`. -/
theorem card_le_of_pw_zmod_two (hPW : PalfyWolf) {U : Type} [AddCommGroup U]
    [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U] [Nontrivial U]
    (G : Subgroup (U ≃ₗ[ZMod 2] U)) (hsolv : Group.IsSolvable G)
    (hcr : IsCompletelyReducibleLin G) :
    (finrank (ZMod 2) U ≤ 5 → Nat.card G ≤ 844) ∧
      (finrank (ZMod 2) U ≤ 6 → Nat.card G ≤ 4016) := by
  have h := hPW 2 U G hsolv hcr
  rw [natCard_eq_pow_finrank_zmod_ws2 (q := 2) (W := U), ← pow_mul] at h
  refine ⟨fun h5 => ?_, fun h6 => ?_⟩
  · have h' := h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right 27 h5))
    exact le_of_pw_zmod_two_ws2b (d := 5) h' (by norm_num)
  · have h' := h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right 27 h6))
    exact le_of_pw_zmod_two_ws2b (d := 6) h' (by norm_num)

/-- **Two blocks, one totally isotropic**: `|G| ≤ 2 |Hᵢ|` for the group `Hᵢ` induced on the
other block ([Ser96, proof of Lemma 2.11]: "the pointwise stabilizer of `U` fixes `V`"). -/
theorem card_le_two_mul_blockGroup_of_isotropic {ω : LinearMap.BilinForm (ZMod 2) V}
    (hnd : ω.Nondegenerate) {G : Subgroup (V ≃ₗ[ZMod 2] V)}
    (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) {W : Fin 2 → Submodule (ZMod 2) V}
    (hB : IsBlockFamily G W) (i j : Fin 2) (hij : i ≠ j)
    (hj : ∀ x ∈ W j, ∀ y ∈ W j, ω x y = 0) :
    Nat.card G ≤ 2 * Nat.card (IsBlockFamily.blockGroup G W i) := by
  classical
  have hfin : Finite V := Module.finite_of_finite (ZMod 2)
  have hsup : W i ⊔ W j = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hB.sup_eq]
    refine iSup_le fun l => ?_
    rcases (by omega : l = i ∨ l = j) with h | h
    · rw [h]; exact le_sup_left
    · rw [h]; exact le_sup_right
  have hR : Nat.card hB.blockPerm.range ≤ 2 := by
    have := Subgroup.card_le_card_group hB.blockPerm.range
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hmem : ∀ g : hB.blockPerm.ker, ∀ l,
      ((g : G) : V ≃ₗ[ZMod 2] V) ∈ IsBlockFamily.blockStab G W l :=
    fun g l => hB.mem_blockStab_of_blockPerm (by
      have := g.2
      rw [MonoidHom.mem_ker] at this
      rw [this, Equiv.Perm.one_apply])
  let ι : hB.blockPerm.ker →* IsBlockFamily.blockStab G W i :=
    { toFun := fun g => ⟨_, hmem g i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let φ := (restrictHom (IsBlockFamily.blockStab G W i) (W i)
    (IsBlockFamily.isInvariantLin_blockStab i)).rangeRestrict.comp ι
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).mpr fun g hg => ?_
    have hg' : restrictHom (IsBlockFamily.blockStab G W i) (W i)
        (IsBlockFamily.isInvariantLin_blockStab i) (ι g) = 1 := congrArg Subtype.val hg
    rw [restrictHom_eq_one_iff] at hg'
    have hg1 : ((g : G) : V ≃ₗ[ZMod 2] V) = 1 :=
      eq_one_of_isotropic_compl_ws2b ω hnd hsup hj _ (hiso _ (g : G).2)
        (fun v hv => ((hmem g j).2 v).mpr hv) hg'
    exact Subtype.ext (Subtype.ext hg1)
  have hK : Nat.card hB.blockPerm.ker ≤ Nat.card (IsBlockFamily.blockGroup G W i) :=
    Nat.card_le_card_of_injective φ hφ
  have hcard : Nat.card G = Nat.card hB.blockPerm.range * Nat.card hB.blockPerm.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup hB.blockPerm.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange hB.blockPerm).toEquiv]
  rw [hcard]
  exact Nat.mul_le_mul hR hK

end Tools

end ShortestVectorLIP.HM16
