import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.TheoremE.Linear.ComponentGroup
import ShortestVectorLIP.Groups.TheoremE.Linear.ComponentRep

/-!
# Theorem E: the case "primitive, `F(G) = Z(G) < G`"

This file proves the case interface `LinearPrimitiveComponentCase` of
`Groups/TheoremE/Interfaces.lean` (`docs/notes/M10-study.md`, §5.2, case "Primitive,
`F(G) = Z(G) < G`"): for a finite primitive `G ≤ GL(V)`, `dim V = n ≥ 2`, in the class
`CompositionFactorsSatisfy · P`, not nilpotent, whose nilpotent normal subgroups are central,
there are `t ≥ 1`, `dᵢ ≥ 2` and `e ≥ 1` with `e ∏ dᵢ ≤ n` such that `G` has a nilpotent normal
subgroup (namely `Z(G)`) of index at most `c t * ∏ s(dᵢ) * b e`, given (A) below `n` with bounds
`b`, (B) up to `n` with bounds `c`, and (CF) with bound `s`.

## Proof

* `exists_components` (`Linear/ComponentGroup.lean`): a minimal normal `M/Z(G)` is nonabelian,
  and `E = ⁅M, M⁆` is the central product of the components `L₁, …, L_t`, `t ≥ 1`.
* `exists_constituent_component` (`Linear/ComponentRep.lean`): each `Lᵢ` acts faithfully and
  irreducibly on an irreducible `Lᵢ`-subspace `Wᵢ` of dimension `dᵢ ≥ 2`, the automorphisms of
  `Lᵢ` induced by `N_G(Lᵢ)` stabilize this representation, and (CF)
  (`CFInput.card_repStabilizer_le_of_linear`) bounds the stabilizer by `s(dᵢ)`; `Lᵢ/Z(Lᵢ)` has
  the property `P` (`CompositionFactorsSatisfy.quotient_center_of_isComponentFamily`).
* `exists_constituent_normal`: `C = C_G(E)` acts faithfully on an irreducible `C`-subspace of
  dimension `e`, so (A) in dimension `e < n` bounds a nilpotent normal subgroup of `C`.
* `mul_prod_finrank_le`: `e ∏ dᵢ ≤ n` (the multiplicity-space argument,
  `Linear/ComponentTensor.lean`).
* `hasNilpotentNormalOfIndexLE_of_components` (`Linear/ComponentGroup.lean`): the index count
  `[G : Z(G)] = [G : K] [K : C] [C : Z(G)] ≤ c t · ∏ s(dᵢ) · b e`, with (B) in degree `t ≤ n`
  for `G/K ↪ Sym(t)`.

The homogeneity of `V|_N` for `N ◁ G` (Clifford) is `isNIso_of_isPrimitiveLin_anyField` and the
faithfulness on a constituent is `eq_one_of_isPrimitiveLin`, both of helper te-lin-a
(`Groups/TheoremE/Linear/Basic.lean`).
-/

namespace ShortestVectorLIP.TheoremE

open Module HM16 Subgroup ComponentCase

/-- **Theorem E, case "primitive, `F(G) = Z(G) < G`"** (`docs/notes/M10-study.md`, §5.2): the
case interface `LinearPrimitiveComponentCase`. The nilpotent normal subgroup is `Z(G)`, with
`t` the number of components of `E = ⁅M, M⁆`, `dᵢ` the dimensions of their irreducible
constituents and `e` that of the irreducible constituents of `C_G(E)`. -/
theorem linearPrimitiveComponentCase : LinearPrimitiveComponentCase := by
  intro P hP n b c s _ hA hB hCF V _ _ _ hV G _ hG hprim hnil hcen
  obtain ⟨M, hMn, t, L, ht, hL⟩ := exists_components hcen hnil
  -- the constituents of the components
  have hcomp := fun i => exists_constituent_component (F := ℂ) hprim hL i
  choose W ρ hρ hirr hd2 hstab hdim using hcomp
  -- the constituent of `C = C_G(E)`
  obtain ⟨Y, ρC, hρC, he1, hedim⟩ := exists_constituent_normal (F := ℂ) hprim
    (N := centralizer ((⁅M, M⁆ : Subgroup G) : Set G)) inferInstance
  -- dimensions
  have hden : finrank ℂ Y * ∏ i, finrank ℂ (W i) ≤ n :=
    (mul_prod_finrank_le hprim hL _ _ hedim hdim).trans_eq hV
  have hpow : 2 ^ t ≤ ∏ i, finrank ℂ (W i) := by
    calc 2 ^ t = ∏ _i : Fin t, 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i, finrank ℂ (W i) := Finset.prod_le_prod fun i _ => hd2 i
  have h2 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hprod : ∏ i, finrank ℂ (W i) ≤ n :=
    (Nat.le_mul_of_pos_left _ he1).trans hden
  have htn : t ≤ n := by
    have := Nat.lt_two_pow_self (n := t)
    omega
  have he2 : finrank ℂ Y * 2 ≤ n :=
    (Nat.mul_le_mul_left _ (h2.trans hpow)).trans hden
  have hen : finrank ℂ Y < n := by omega
  refine ⟨t, fun i => finrank ℂ (W i), finrank ℂ Y, ht, hd2, he1, hden, ?_⟩
  refine hasNilpotentNormalOfIndexLE_of_components hP hG hcen hL (hB t htn)
    (fun i => repStabilizer (ρ i)) (fun i => ?_) hstab ?_
  · exact hCF.card_repStabilizer_le_of_linear (hL.isQuasisimple i)
      (hG.quotient_center_of_isComponentFamily hL i) (ρ i) (hρ i) (hirr i)
  · exact hA _ hen _ (hG.normal hP _) Y rfl ρC hρC

end ShortestVectorLIP.TheoremE
