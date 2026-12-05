import CFSG.Quasithin.Background.G2UAdjoint
import ShortestVectorLIPWithCFSG.Degree.Bridges
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIPWithCFSG.Degree.Special.Base
import ShortestVectorLIP.Groups.Degree.Special.G2Three
import ShortestVectorLIP.Groups.Degree.Special.G2Four

/-!
# (CF_{Q₆,60}) for `G₂(3)` and `G₂(4)` (M10 data plan §5, rows `G₂(3)`, `G₂(4)`)

The catalog group `G2 q` is isomorphic to AxiomMath/CFSG's adjoint Chevalley group
`adjointGroup .G2 K`, `K = GaloisField p e` (`q = p ^ e`; cf-d1's
`nonempty_adjointGroup_mulEquiv_G2`, `Degree/Bridges.lean`). For a ring isomorphism
`σ : K ≃+* L` onto `L = ZMod 3` (`q = 3`) or `L = FF4` (`q = 4`), the library's
`CFSG.Quasithin.G2U.glEquiv σ` maps the generators `xOp .G2 K i c`, `yOp .G2 K i c` to the
matrices `XMat L i (σ c)`, `YMat L i (σ c)` (`endEquiv_xOp`, `endEquiv_yOp`), so the image `H` of
the adjoint group in `GL (Fin 14) L` contains the generator units of
`Groups/Degree/Special/G2Three.lean`, `G2Four.lean` (whose literal matrices are identified with
`XMat L i 1`, `YMat L i 1` here by `decide`). Their PN certificates (`13:6` for `G₂(3)`, `7:6` for
`G₂(4)`) give `DegreeBound H 6`, transported to the catalog group. The automorphism bounds are
`|G₂(3)| · 2 ≤ 60⁵` and `|G₂(4)| · 2 ≤ 60⁵` (cf-assembly's `cfBound_lie_of_degreeBound`).

## Main results

* `degreeBound_G2_3`, `cfBound_G2_3` (`q.card = 3`); `degreeBound_G2_4`, `cfBound_G2_4`
  (`q.card = 4`).
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Blueprint.Chevalley CFSG.Quasithin.G2U CFSG.StandardType.FrameRoute
  CFSG.HardMathSupport.Solomon.Coordinator.I1420

theorem g2tX0_eq_XMat : g2tX0 = XMat (ZMod 3) (ix 0) 1 := by decide +kernel

theorem g2tY0_eq_YMat : g2tY0 = YMat (ZMod 3) (ix 0) 1 := by decide +kernel

theorem g2tX1_eq_XMat : g2tX1 = XMat (ZMod 3) (ix 1) 1 := by decide +kernel

theorem g2tY1_eq_YMat : g2tY1 = YMat (ZMod 3) (ix 1) 1 := by decide +kernel

theorem g2fX0_eq_XMat : g2fX0 = XMat FF4 (ix 0) 1 := by decide +kernel

theorem g2fY0_eq_YMat : g2fY0 = YMat FF4 (ix 0) 1 := by decide +kernel

theorem g2fX1_eq_XMat : g2fX1 = XMat FF4 (ix 1) 1 := by decide +kernel

theorem g2fY1_eq_YMat : g2fY1 = YMat FF4 (ix 1) 1 := by decide +kernel

/-- **A unit whose matrix is a generator matrix lies in the image of the adjoint group**: if
`u : GL (Fin 14) L` has matrix `XMat L i (σ c)` or `YMat L i (σ c)`, then `u` is the image under
`glEquiv σ` of the generator `xOp .G2 K i c` resp. `yOp .G2 K i c` of `adjointGroup .G2 K`. -/
theorem special_mem_map_adjointGroup_G2 {K L : Type*} [Field K] [CommRing L] (σ : K ≃+* L)
    {i : Fin Tag.G2.rank} {c : K} (u : GL (Fin 14) L)
    (hu : (u : Matrix (Fin 14) (Fin 14) L) = XMat L i (σ c) ∨
      (u : Matrix (Fin 14) (Fin 14) L) = YMat L i (σ c)) :
    u ∈ (adjointGroup .G2 K).map (glEquiv σ).toMonoidHom := by
  refine ⟨(glEquiv σ).symm u, Subgroup.subset_closure ⟨i, c, ?_⟩, by simp⟩
  rcases hu with hu | hu
  · refine Or.inl ((endEquiv σ).injective ?_)
    rw [← coe_glEquiv, MulEquiv.apply_symm_apply, endEquiv_xOp, hu]
  · refine Or.inr ((endEquiv σ).injective ?_)
    rw [← coe_glEquiv, MulEquiv.apply_symm_apply, endEquiv_yOp, hu]

set_option maxHeartbeats 2000000 in
/-- **`G₂(3)`: degree at least `6` for every cover**, and the catalog group is finite. -/
theorem degreeBound_G2_3 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) (hq : q.card = 3) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group 6 ∧
      Finite (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group := by
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_three one_pos (hq.trans (pow_one 3).symm)
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e⟩ := nonempty_adjointGroup_mulEquiv_G2 q hv
  have hK : Nat.card (GaloisField q.p q.exponent) = 3 := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', hp, he, pow_one]
  let σ : GaloisField q.p q.exponent ≃+* ZMod 3 :=
    ringEquivOfNatCardEq _ _ (by rw [hK, Nat.card_zmod])
  have hD := degreeBound_G2Three ((adjointGroup .G2 (GaloisField q.p q.exponent)).map
      (glEquiv σ).toMonoidHom)
    (special_mem_map_adjointGroup_G2 σ (i := ix 0) (c := σ.symm 1) g2tX0u
      (Or.inl (by rw [RingEquiv.apply_symm_apply]; exact g2tX0_eq_XMat)))
    (special_mem_map_adjointGroup_G2 σ (i := ix 0) (c := σ.symm 1) g2tY0u
      (Or.inr (by rw [RingEquiv.apply_symm_apply]; exact g2tY0_eq_YMat)))
    (special_mem_map_adjointGroup_G2 σ (i := ix 1) (c := σ.symm 1) g2tX1u
      (Or.inl (by rw [RingEquiv.apply_symm_apply]; exact g2tX1_eq_XMat)))
    (special_mem_map_adjointGroup_G2 σ (i := ix 1) (c := σ.symm 1) g2tY1u
      (Or.inr (by rw [RingEquiv.apply_symm_apply]; exact g2tY1_eq_YMat)))
  let f := (adjointGroup .G2 (GaloisField q.p q.exponent)).equivMapOfInjective
    (glEquiv σ).toMonoidHom (glEquiv σ).injective
  have := special_finite_gl (ι := Fin 14) (K := ZMod 3)
  exact ⟨(hD.of_mulEquiv f.symm).of_mulEquiv e,
    Finite.of_equiv _ (f.symm.trans e).toEquiv⟩

/-- **(CF_{Q₆,60}) for `G₂(3)`.** -/
theorem cfBound_G2_3 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) (hq : q.card = 3) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group := by
  obtain ⟨hD, hfin⟩ := degreeBound_G2_3 q hv hq
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_three one_pos (hq.trans (pow_one 3).symm)
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ hD ?_
  simp only [lieOrderFormula, tmLieOut, hq, hp, he]
  decide

set_option maxHeartbeats 2000000 in
/-- **`G₂(4)`: degree at least `6` for every cover**, and the catalog group is finite. -/
theorem degreeBound_G2_4 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) (hq : q.card = 4) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group 6 ∧
      Finite (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group := by
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two two_pos (hq.trans (by norm_num))
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e⟩ := nonempty_adjointGroup_mulEquiv_G2 q hv
  have hK : Nat.card (GaloisField q.p q.exponent) = 4 := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', hp, he]
    norm_num
  let σ : GaloisField q.p q.exponent ≃+* FF4 :=
    ringEquivOfNatCardEq _ _ (by rw [hK, FF4.natCard])
  have hD := degreeBound_G2Four ((adjointGroup .G2 (GaloisField q.p q.exponent)).map
      (glEquiv σ).toMonoidHom)
    (special_mem_map_adjointGroup_G2 σ (i := ix 0) (c := σ.symm 1) g2fX0u
      (Or.inl (by rw [RingEquiv.apply_symm_apply]; exact g2fX0_eq_XMat)))
    (special_mem_map_adjointGroup_G2 σ (i := ix 0) (c := σ.symm 1) g2fY0u
      (Or.inr (by rw [RingEquiv.apply_symm_apply]; exact g2fY0_eq_YMat)))
    (special_mem_map_adjointGroup_G2 σ (i := ix 1) (c := σ.symm 1) g2fX1u
      (Or.inl (by rw [RingEquiv.apply_symm_apply]; exact g2fX1_eq_XMat)))
    (special_mem_map_adjointGroup_G2 σ (i := ix 1) (c := σ.symm 1) g2fY1u
      (Or.inr (by rw [RingEquiv.apply_symm_apply]; exact g2fY1_eq_YMat)))
  let f := (adjointGroup .G2 (GaloisField q.p q.exponent)).equivMapOfInjective
    (glEquiv σ).toMonoidHom (glEquiv σ).injective
  have := special_finite_gl (ι := Fin 14) (K := FF4)
  exact ⟨(hD.of_mulEquiv f.symm).of_mulEquiv e,
    Finite.of_equiv _ (f.symm.trans e).toEquiv⟩

/-- **(CF_{Q₆,60}) for `G₂(4)`.** -/
theorem cfBound_G2_4 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) (hq : q.card = 4) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.G2 q, hv⟩).Group := by
  obtain ⟨hD, hfin⟩ := degreeBound_G2_4 q hv hq
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two two_pos (hq.trans (by norm_num))
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ hD ?_
  simp only [lieOrderFormula, tmLieOut, hq, hp, he]
  decide

end ShortestVectorLIP.Degree
