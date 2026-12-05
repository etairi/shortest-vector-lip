import CFSG.RankThree.PartTwo.Sec4.Census.BridgeSuzuki
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIPWithCFSG.Degree.Special.Base
import ShortestVectorLIP.Groups.Degree.Special.Suzuki

/-!
# (CF_{Q₆,60}) for `Sz(8)` (M10 data plan §5, row `Sz(8)`)

The catalog group `suzuki 1` is isomorphic to AxiomMath/CFSG's `suzukiGroup 1 K`, `|K| = 8`
(`CFSG.RankThree.PartTwo.Sec4.Census.suzukiModel_of_index`). The PN certificate `13:4` of
`Groups/Degree/Special/Suzuki.lean` (words in `suzukiS 1 1 0`, `suzukiS 1 x 0` and `suzukiW`,
transported from `FF8`) gives `DegreeBound 4` for every cover, and
`|Aut Sz(8)| ≤ 29120 · 3 ≤ 60³`.

## Main results

* `degreeBound_Sz8`, `cfBound_Sz8`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Blueprint CFSG.StandardType.FrameRoute
  CFSG.HardMathSupport.Solomon.Coordinator.I1420

/-- `suzukiS` commutes with ring homomorphisms. -/
theorem special_suzukiS_map {K L : Type} [Field K] [Field L] (σ : K →+* L) (a : ℕ) (u v : K) :
    (suzukiS a u v).map σ = suzukiS a (σ u) (σ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suzukiS, suzukiN, map_add, map_mul, map_pow]

/-- `suzukiW` commutes with ring homomorphisms. -/
theorem special_suzukiW_map {K L : Type} [Field K] [Field L] (σ : K →+* L) :
    (suzukiW K).map σ = suzukiW L := by
  ext i j
  simp only [suzukiW, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem szS10_eq : szS10 = suzukiS 1 (1 : FF8) 0 := by decide +kernel

theorem szS20_eq : szS20 = suzukiS 1 (FF8.of 2) 0 := by decide +kernel

theorem szW_eq : szW = suzukiW FF8 := by decide +kernel

/-- **`Sz(8)`: degree at least `4` for every cover**, and the catalog group is finite. -/
theorem degreeBound_Sz8 (hv : (LieTypeIndex.suzuki 1).Valid) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.suzuki 1, hv⟩).Group 4 ∧
      Finite (CFSGIndex.lie ⟨LieTypeIndex.suzuki 1, hv⟩).Group := by
  obtain ⟨-, a, -, K, _, _, ha, hK, ⟨e⟩⟩ :=
    CFSG.RankThree.PartTwo.Sec4.Census.suzukiModel_of_index 1 hv
  obtain rfl : a = 1 := by omega
  let σ : FF8 →+* K :=
    (ringEquivOfNatCardEq FF8 K (by rw [FF8.natCard, hK]; norm_num)).toRingHom
  have hS10 : Matrix.GeneralLinearGroup.map σ szS10u ∈ suzukiGroup 1 K :=
    Subgroup.subset_closure (Or.inl ⟨σ 1, σ 0, by
      change szS10.map σ = _
      rw [szS10_eq, special_suzukiS_map]⟩)
  have hS20 : Matrix.GeneralLinearGroup.map σ szS20u ∈ suzukiGroup 1 K :=
    Subgroup.subset_closure (Or.inl ⟨σ (FF8.of 2), σ 0, by
      change szS20.map σ = _
      rw [szS20_eq, special_suzukiS_map]⟩)
  have hW : Matrix.GeneralLinearGroup.map σ szWu ∈ suzukiGroup 1 K :=
    Subgroup.subset_closure (Or.inr (Or.inr (by
      change szW.map σ = _
      rw [szW_eq, special_suzukiW_map])))
  have hD := degreeBound_suzukiEight σ (suzukiGroup 1 K) hS10 hS20 hW
  have := special_finite_gl (ι := Fin 4) (K := K)
  exact ⟨hD.of_mulEquiv e.symm, Finite.of_equiv _ e.symm.toEquiv⟩

/-- **(CF_{Q₆,60}) for `Sz(8)`.** -/
theorem cfBound_Sz8 (hv : (LieTypeIndex.suzuki 1).Valid) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.suzuki 1, hv⟩).Group := by
  obtain ⟨hD, hfin⟩ := degreeBound_Sz8 hv
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ hD ?_
  simp only [lieOrderFormula, tmLieOut]
  decide

end ShortestVectorLIP.Degree
