import ShortestVectorLIPWithCFSG.Degree.TypeA
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIPWithCFSG.Degree.Special.Base
import ShortestVectorLIP.Groups.Degree.Special.L34

/-!
# (CF_{Q₆,60}) for `L₃(4)` (M10 data plan §5, row `L₃(4)`)

The catalog group `A 2 q`, `q = 4`, is `PSL₃(K)` for `K = GaloisField 2 2` (cf-d1's `typeACover`,
`Degree/TypeA.lean`: the surjection `SL₃(K) →* A 2 q` with kernel the center). Composed with
`SL₃(FF4) → SL₃(K)` (a ring isomorphism `FF4 ≃+* K`), it has exactly the scalars as kernel, so
the `3² : Q₈` bound `eight_le_finrank_of_l34` applies. For a cover `π : L →* X` with central kernel:

* `|ker π|` odd: cf-d1's `le_finrank_typeA_of_odd_ker` gives `12 ≤ dim W`;
* `|ker π|` even and prime to `3`: `8 ≤ dim W` (`3² : Q₈`);
* `6 ∣ |ker π|`: `6 ∣ dim W` (center lemma).

So `DegreeBound X 6` for every cover, and `|Aut L₃(4)| ≤ 20160 · 12 ≤ 60⁵`.

## Main results

* `degreeBound_L3_4`, `cfBound_L3_4` (`q.card = 4`).
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.StandardType.FrameRoute CFSG.HardMathSupport.Solomon.Coordinator.I1420

/-- **`L₃(4)`: degree at least `6` for every cover**, and the catalog group is finite. -/
theorem degreeBound_L3_4 (q : PrimePower) (hv : (LieTypeIndex.A 2 q).Valid) (hq : q.card = 4) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.A 2 q, hv⟩).Group 6 ∧
      Finite (CFSGIndex.lie ⟨LieTypeIndex.A 2 q, hv⟩).Group := by
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two two_pos (hq.trans (by norm_num))
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hK : Nat.card (GaloisField q.p q.exponent) = 4 := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', hp, he]
    norm_num
  let σ : FF4 ≃+* GaloisField q.p q.exponent :=
    ringEquivOfNatCardEq _ _ (by rw [FF4.natCard, hK])
  let φ : Matrix.SpecialLinearGroup (Fin 3) FF4 →*
      ValidLieTypeIndex.Group ⟨LieTypeIndex.A 2 q, hv⟩ :=
    (typeACover 2 q hv).comp (Matrix.SpecialLinearGroup.map σ.toRingHom)
  have hφ : ∀ A, φ A = 1 ↔ ∃ c : FF4, (A : Matrix (Fin 3) (Fin 3) FF4) = c • 1 := by
    intro A
    change typeACover 2 q hv (Matrix.SpecialLinearGroup.map σ.toRingHom A) = 1 ↔ _
    rw [← MonoidHom.mem_ker, typeACover_ker, Matrix.SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro ⟨r, -, hr⟩
      have hent : ∀ i j, σ ((A : Matrix (Fin 3) (Fin 3) FF4) i j) = if i = j then r else 0 := by
        intro i j
        have h1 := congrFun (congrFun hr i) j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply] at h1
        rw [h1]
        rfl
      refine ⟨(A : Matrix (Fin 3) (Fin 3) FF4) 0 0, ?_⟩
      ext i j
      apply σ.injective
      rw [hent, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with hij
      · rw [mul_one, hent, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · rw [mul_zero, map_zero]
    · rintro ⟨c, hc⟩
      refine ⟨σ c, ?_, ?_⟩
      · have hdet := A.2
        rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
        rw [Fintype.card_fin, ← map_pow, hdet, map_one]
      · ext i j
        rw [Matrix.SpecialLinearGroup.map_apply_coe, hc]
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  refine ⟨?_, Finite.of_surjective _ (typeACover_surjective 2 q hv)⟩
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ hirr
  by_cases hodd : Odd (Nat.card π.ker)
  · exact le_trans (by norm_num) (le_finrank_typeA_of_odd_ker q hv hq π hπ hker hodd ρ hρ)
  · have h2 : 2 ∣ Nat.card π.ker := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
    by_cases h3 : Nat.Coprime 3 (Nat.card π.ker)
    · exact le_trans (by norm_num) (eight_le_finrank_of_l34 φ hφ ⟨hπ, hker, h3⟩ ρ hρ)
    · have h3' : 3 ∣ Nat.card π.ker := (Nat.Prime.dvd_iff_not_coprime Nat.prime_three).mpr h3
      exact le_finrank_of_dvd_natCard_ker hker ρ hρ hirr
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3')

/-- **(CF_{Q₆,60}) for `L₃(4)`.** -/
theorem cfBound_L3_4 (q : PrimePower) (hv : (LieTypeIndex.A 2 q).Valid) (hq : q.card = 4) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.A 2 q, hv⟩).Group := by
  obtain ⟨hD, hfin⟩ := degreeBound_L3_4 q hv hq
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two two_pos (hq.trans (by norm_num))
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ hD ?_
  simp only [lieOrderFormula, tmLieOut, hq, he]
  decide

end ShortestVectorLIP.Degree
