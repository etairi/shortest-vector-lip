import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2Facts
import ShortestVectorLIP.Groups.Degree.Special.ThreeLocal

/-!
# Degree bounds for the library's models of `F₄(2)` and `²E₆(2)` (M10 data plan §5, D5)

The relations of `Degree/Special/E6Twisted2Facts.lean` are the two configurations of
`Groups/Degree/Special/ThreeLocal.lean`:

* `isCubeThirteen_model`: `e = (gZ, gA, gB)` and `h = gH` form a `3³:13` (`IsCubeThirteen`),
  with `h` acting by `cubeA` (`h e₀ h⁻¹ = e₁²`, `h e₁ h⁻¹ = e₀² e₁ e₂`, `h e₂ h⁻¹ = e₀ e₂`);
* `isExtraspecialThree_model`: `q = (gA, gB, gU, gU2)`, `z = gZ`, `t = gT` form a `3^{1+4}`
  with an element inverting its center (`IsExtraspecialThree`, commutator matrix `mMat`).

All seven elements lie in `F₄(2) = groupJ ≤ ²E₆(2) = stdGroup`, so

* `degreeBound_groupJ : DegreeBound groupJ 13` (affine Frobenius lemma, every cover), and
* `degreeBound_stdGroup : DegreeBound stdGroup 15` (T7 + T4 if `3` divides the kernel, T0 + T6
  otherwise).

The transport to TauCeti's catalog groups is in `Degree/Special/F4Two.lean` and
`Degree/Special/E6Twisted2.lean`.
-/

namespace ShortestVectorLIP.Degree.E6TwistedCert

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley.C2E6Overlap CFSG.LieType.Chevalley.C2E6Std
  CFSG.Monster.B.E6.StdF4Radical

attribute [local irreducible] gZ gA gB gH gU gU2 gT

/-- The generators `e₀, e₁, e₂` of the `3³`. -/
noncomputable def cubeE : Fin 3 → ModGL Tag.E6 K := ![gZ, gA, gB]

/-- The action of `gH` on the `3³`: `gH eᵢ gH⁻¹ = cubeElt cubeE (cubeA i)`. -/
def cubeA : Fin 3 → Fin 3 → ZMod 3 := ![![0, 2, 0], ![2, 1, 1], ![1, 0, 1]]

/-- An inverse of `mMat`. -/
def mMatInv : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  !![0, 0, 1, 0; 0, 0, 0, 2; 2, 0, 0, 0; 0, 1, 0, 0]

theorem mMat_mul_mMatInv : mMat * mMatInv = 1 := by decide +kernel

theorem fin_three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem cubeLin_cubeA_fix : ∀ v : Fin 3 → ZMod 3, cubeLin cubeA v = v → v = 0 := by
  decide +kernel

/-- **`3³:13` in the model.** -/
theorem isCubeThirteen_model : IsCubeThirteen cubeE gH cubeA where
  comm i j := by
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact commute_gZ_gA | exact commute_gZ_gA.symm
      | exact commute_gZ_gB | exact commute_gZ_gB.symm
      | exact commute_gA_gB | exact commute_gA_gB.symm
  cube i := by
    fin_cases i
    · exact gZ_pow_three
    · exact gA_pow_three
    · exact gB_pow_three
  inj v hv := by
    by_contra hne
    have hsum : (v 0).val + (v 1).val + (v 2).val ≠ 0 := by
      intro h0
      apply hne
      funext i
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        exact (ZMod.val_eq_zero _).mp (by omega)
    exact cube_ne_one (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) hsum hv
  conj i := by
    fin_cases i
    · show gH * gZ * gH⁻¹ = gZ ^ (0 : ZMod 3).val * gA ^ (2 : ZMod 3).val * gB ^ (0 : ZMod 3).val
      rw [show (0 : ZMod 3).val = 0 from rfl, show (2 : ZMod 3).val = 2 from rfl, pow_zero,
        pow_zero, one_mul, mul_one]
      exact conj_gH_gZ
    · show gH * gA * gH⁻¹ = gZ ^ (2 : ZMod 3).val * gA ^ (1 : ZMod 3).val * gB ^ (1 : ZMod 3).val
      rw [show (2 : ZMod 3).val = 2 from rfl, show (1 : ZMod 3).val = 1 from rfl, pow_one,
        pow_one]
      exact conj_gH_gA
    · show gH * gB * gH⁻¹ = gZ ^ (1 : ZMod 3).val * gA ^ (0 : ZMod 3).val * gB ^ (1 : ZMod 3).val
      rw [show (1 : ZMod 3).val = 1 from rfl, show (0 : ZMod 3).val = 0 from rfl, pow_one,
        pow_zero, mul_one, pow_one]
      exact conj_gH_gB
  fix := cubeLin_cubeA_fix
  pow_thirteen := gH_pow_thirteen

/-- **`3^{1+4}` with an element inverting its center, in the model.** -/
theorem isExtraspecialThree_model : IsExtraspecialThree qE gZ gT mMat where
  q_cube := qE_pow_three
  z_cube := gZ_pow_three
  z_ne_one := gZ_ne_one
  comm_z i := by
    fin_cases i
    · exact commute_gZ_gA.symm
    · exact commute_gZ_gB.symm
    · exact commute_gU_gZ
    · exact commute_gU2_gZ
  comm := commutator_q
  det := Matrix.isUnit_det_of_right_inverse mMat_mul_mMatInv
  inv := conj_gT_gZ

theorem cubeE_mem_groupJ (i : Fin 3) : cubeE i ∈ groupJ := by
  fin_cases i
  · exact gZ_mem_groupJ
  · exact gA_mem_groupJ
  · exact gB_mem_groupJ

theorem qE_mem_groupJ (i : Fin 4) : qE i ∈ groupJ := by
  fin_cases i
  · exact gA_mem_groupJ
  · exact gB_mem_groupJ
  · exact gU_mem_groupJ
  · exact gU2_mem_groupJ

/-- **`DegreeBound F₄(2) 13`** in the library's model `groupJ` (affine Frobenius lemma). -/
theorem degreeBound_groupJ : DegreeBound groupJ 13 :=
  (IsCubeThirteen.of_map (e := fun i => (⟨cubeE i, cubeE_mem_groupJ i⟩ : groupJ))
    (h := ⟨gH, gH_mem_groupJ⟩) groupJ.subtype Subtype.val_injective
    isCubeThirteen_model).degreeBound

/-- **`DegreeBound ²E₆(2) 15`** in the library's model `stdGroup`. -/
theorem degreeBound_stdGroup : DegreeBound stdGroup 15 :=
  degreeBound_fifteen_of_threeLocal
    (IsCubeThirteen.of_map
      (e := fun i => (⟨cubeE i, groupJ_le_stdGroup (cubeE_mem_groupJ i)⟩ : stdGroup))
      (h := ⟨gH, groupJ_le_stdGroup gH_mem_groupJ⟩) stdGroup.subtype Subtype.val_injective
      isCubeThirteen_model)
    (IsExtraspecialThree.of_map
      (q := fun i => (⟨qE i, groupJ_le_stdGroup (qE_mem_groupJ i)⟩ : stdGroup))
      (z := ⟨gZ, groupJ_le_stdGroup gZ_mem_groupJ⟩) (t := ⟨gT, groupJ_le_stdGroup gT_mem_groupJ⟩)
      stdGroup.subtype Subtype.val_injective isExtraspecialThree_model)

end ShortestVectorLIP.Degree.E6TwistedCert
