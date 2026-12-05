import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIPWithCFSG.Degree.Special.Base
import ShortestVectorLIP.Groups.Degree.Special.Unitary

/-!
# (CF_{Q₆,60}) for `U₄(2)` and `U₄(3)` (M10 data plan §5, rows `U₄(2)`, `U₄(3)`)

The catalog group `twistedA 3 q` is isomorphic to AxiomMath/CFSG's
`StatedProj (StatedSU 4 (p ^ f) (GaloisField p (2 f)))`, `q = p ^ f`
(`CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj`). The certificates of
`Groups/Degree/Special/Unitary.lean`, transported along a ring isomorphism from the computable
`FF4`, `FF9`, give:

* `U₄(2)` (`q = 2`): `DegreeBound 4` for every cover (PN `5:4`), and
  `|Aut U₄(2)| ≤ 25920 · 2 ≤ 60³`;
* `U₄(3)` (`q = 3`): `DegreeBound 6` for every cover (`3^{1+2}` with an inverting element for
  kernels prime to `3`; center lemma and PN `5:4` otherwise), and
  `|Aut U₄(3)| ≤ 3265920 · 8 ≤ 60⁵`.

## Main results

* `degreeBound_U4_2`, `cfBound_U4_2` (`q.card = 2`); `degreeBound_U4_3`, `cfBound_U4_3`
  (`q.card = 3`).
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Open CFSG.StandardType.FrameRoute
  CFSG.HardMathSupport.Solomon.Coordinator.I1420

/-- **`U₄(2)`: degree at least `4` for every cover**, and the catalog group is finite. -/
theorem degreeBound_U4_2 (q : PrimePower) (hv : (LieTypeIndex.twistedA 3 q).Valid)
    (hq : q.card = 2) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group 4 ∧
      Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group := by
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two one_pos (hq.trans (pow_one 2).symm)
  have hc : ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩ = 2 :=
    (LieTypeIndex.characteristic_twistedA 3 q).trans hp
  have hf : ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩ = 1 :=
    (LieTypeIndex.fieldExponent_twistedA 3 q).trans he
  let e := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 3 q hv
  have hK : Nat.card (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)) = 4 := by
    rw [GaloisField.card _ _ (by rw [hf]; norm_num), hc, hf]
    norm_num
  let σ := (ringEquivOfNatCardEq FF4 (GaloisField (ValidLieTypeIndex.characteristic
    ⟨.twistedA 3 q, hv⟩) (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩))
    (by rw [FF4.natCard, hK])).toRingHom
  have hD : DegreeBound (StatedProj (StatedSU (3 + 1)
      (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩ ^
        ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)
      (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩)
        (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)))) 4 :=
    degreeBound_u4Two σ (by rw [hc, hf, pow_one]) _ _
      (fun A hA => Subgroup.subset_closure hA) (special_statedScalars_offDiag (by decide))
  have := special_finite_statedProj (StatedSU (3 + 1)
    (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩ ^
      ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)
    (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)))
  exact ⟨hD.of_mulEquiv e.symm, Finite.of_equiv _ e.symm.toEquiv⟩

/-- **(CF_{Q₆,60}) for `U₄(2) = PSp₄(3)`.** -/
theorem cfBound_U4_2 (q : PrimePower) (hv : (LieTypeIndex.twistedA 3 q).Valid)
    (hq : q.card = 2) : CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group := by
  obtain ⟨hD, hfin⟩ := degreeBound_U4_2 q hv hq
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two one_pos (hq.trans (pow_one 2).symm)
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ hD ?_
  simp only [lieOrderFormula, tmLieOut, hq, he]
  decide

/-- **`U₄(3)`: degree at least `6` for every cover**, and the catalog group is finite. -/
theorem degreeBound_U4_3 (q : PrimePower) (hv : (LieTypeIndex.twistedA 3 q).Valid)
    (hq : q.card = 3) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group 6 ∧
      Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group := by
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_three one_pos (hq.trans (pow_one 3).symm)
  have hc : ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩ = 3 :=
    (LieTypeIndex.characteristic_twistedA 3 q).trans hp
  have hf : ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩ = 1 :=
    (LieTypeIndex.fieldExponent_twistedA 3 q).trans he
  let e := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 3 q hv
  have hK : Nat.card (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)) = 9 := by
    rw [GaloisField.card _ _ (by rw [hf]; norm_num), hc, hf]
    norm_num
  let σ := (ringEquivOfNatCardEq FF9 (GaloisField (ValidLieTypeIndex.characteristic
    ⟨.twistedA 3 q, hv⟩) (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩))
    (by rw [FF9.natCard, hK])).toRingHom
  have hD : DegreeBound (StatedProj (StatedSU (3 + 1)
      (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩ ^
        ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)
      (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩)
        (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)))) 6 :=
    degreeBound_u4Three σ (by rw [hc, hf, pow_one]) _ _
      (fun A hA => Subgroup.subset_closure hA) (special_statedScalars_offDiag (by decide))
  have := special_finite_statedProj (StatedSU (3 + 1)
    (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩ ^
      ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)
    (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA 3 q, hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA 3 q, hv⟩)))
  exact ⟨hD.of_mulEquiv e.symm, Finite.of_equiv _ e.symm.toEquiv⟩

/-- **(CF_{Q₆,60}) for `U₄(3)`.** -/
theorem cfBound_U4_3 (q : PrimePower) (hv : (LieTypeIndex.twistedA 3 q).Valid)
    (hq : q.card = 3) : CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 3 q, hv⟩).Group := by
  obtain ⟨hD, hfin⟩ := degreeBound_U4_3 q hv hq
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_three one_pos (hq.trans (pow_one 3).symm)
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ hD ?_
  simp only [lieOrderFormula, tmLieOut, hq, he]
  decide

end ShortestVectorLIP.Degree
