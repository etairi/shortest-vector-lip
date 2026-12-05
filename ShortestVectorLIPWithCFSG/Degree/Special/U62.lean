import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIPWithCFSG.Degree.Twisted.TwistedA
import ShortestVectorLIP.Groups.Degree.Special.UnitarySix
import ShortestVectorLIP.Groups.Degree.Arith.Special

/-!
# (CF_{Q₆,60}) for `U₆(2)` (M10 data plan §5, work package D5)

TauCeti's catalog group `twistedA 5 q`, `q = 2`, is `PSU₆(2)`; `R₆₀(U₆(2)) = 8`
(`need_U6_2`). Let `π : L → X` be a perfect central extension and `W` a faithful irreducible
complex representation of `L`.

* If `|ker π|` is odd: the Heisenberg bound of the `²A` family (cf-tw's
  `le_finrank_twistedA_of_coprime_ker`, `ShortestVectorLIPWithCFSG/Degree/Twisted/TwistedA.lean`)
  gives `degTwistedA 5 2 = 16 ≤ dim W`.
* If `|ker π|` is even: the `2³:7` of `Groups/Degree/Special/UnitarySix.lean` (affine Frobenius
  lemma, toolkit T7) gives `7 ≤ dim W`, and `2` divides `|ker π|`, hence `|Z(L)|`, hence
  `dim W` (center lemma, toolkit T4); so `8 ≤ dim W`.

The Schur multiplier is not used.

* `degreeBound_U6_2`: `DegreeBound X 8`, through the library's bridge
  `CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj` to
  `StatedProj (StatedSU 6 (p ^ f) (GaloisField p (2 f)))`, `p ^ f = 2`.
* `cfBound_U6_2`: the field `U6_2` of `CFQ6Inputs`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §5; `docs/notes/M10-phase0b.md`, Table B.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Open

/-- **`U₆(2)`: degree at least `8` for every cover**: the `²A` Heisenberg bound `16` for odd
kernels, and `2³:7` (bound `7`) plus the center lemma (`2 ∣ dim W`) for even kernels. -/
theorem degreeBound_U6_2 (q : PrimePower) (hv : (LieTypeIndex.twistedA 5 q).Valid)
    (hq : q.card = 2) : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 5 q, hv⟩).Group 8 := by
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ hirr
  have hpe : q.p = 2 ∧ q.exponent = 1 := Nat.prime_two.pow_eq_iff.mp (q.card_def.symm.trans hq)
  by_cases hcop : Nat.Coprime q.p (Nat.card π.ker)
  · have h := le_finrank_twistedA_of_coprime_ker 5 q hv π hπ hker hcop ρ hρ
    rw [hq] at h
    have h16 : degTwistedA 5 2 = 16 := by decide
    omega
  · have h2 : 2 ∣ Nat.card π.ker := by
      rw [hpe.1] at hcop
      exact (Nat.Prime.dvd_iff_not_coprime Nat.prime_two).mpr hcop
    have h2d : 2 ∣ finrank ℂ W :=
      h2.trans ((Subgroup.card_dvd_of_le hker).trans (natCard_center_dvd_finrank ρ hρ hirr))
    have hc : ValidLieTypeIndex.characteristic ⟨LieTypeIndex.twistedA 5 q, hv⟩ = 2 :=
      (LieTypeIndex.characteristic_twistedA 5 q).trans hpe.1
    have hf : ValidLieTypeIndex.fieldExponent ⟨LieTypeIndex.twistedA 5 q, hv⟩ = 1 :=
      (LieTypeIndex.fieldExponent_twistedA 5 q).trans hpe.2
    have hm : ValidLieTypeIndex.characteristic ⟨LieTypeIndex.twistedA 5 q, hv⟩ ^
        ValidLieTypeIndex.fieldExponent ⟨LieTypeIndex.twistedA 5 q, hv⟩ = 2 := by
      rw [hc, hf, pow_one]
    let _ : Fintype (GaloisField (ValidLieTypeIndex.characteristic ⟨LieTypeIndex.twistedA 5 q, hv⟩)
        (2 * ValidLieTypeIndex.fieldExponent ⟨LieTypeIndex.twistedA 5 q, hv⟩)) :=
      Fintype.ofFinite _
    have hcard : Fintype.card FieldFour = Fintype.card (GaloisField
        (ValidLieTypeIndex.characteristic ⟨LieTypeIndex.twistedA 5 q, hv⟩)
        (2 * ValidLieTypeIndex.fieldExponent ⟨LieTypeIndex.twistedA 5 q, hv⟩)) := by
      rw [Fintype.card_eq_nat_card (α := GaloisField _ _), GaloisField.card _ _ (by omega), hc, hf,
        FieldFour.card]
      norm_num
    let e := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 5 q hv
    have hπ' : Function.Surjective (e.toMonoidHom.comp π) := e.surjective.comp hπ
    have hker' : (e.toMonoidHom.comp π).ker ≤ Subgroup.center L := by
      intro x hx
      apply hker
      rw [MonoidHom.mem_ker] at hx ⊢
      simpa using hx
    have h7 : 7 ≤ finrank ℂ W :=
      le_finrank_seven_unitarySix (FiniteField.ringEquivOfCardEq hcard).toRingHom hm
        (N := StatedScalars (Fin 6) _) (fun _ hx => exists_eq_scalar_of_mem_range_scalar hx)
        hπ' hker' ρ hρ hirr
    omega

/-- **(CF_{Q₆,60}) for `U₆(2)`** (the field `CFQ6Inputs.U6_2`). -/
theorem cfBound_U6_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedA 5 q).Valid),
    q.card = 2 → CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedA 5 q, hv⟩).Group := by
  intro q hv hq
  have hpe : q.p = 2 ∧ q.exponent = 1 := Nat.prime_two.pow_eq_iff.mp (q.card_def.symm.trans hq)
  let _ : Fintype (GaloisField (ValidLieTypeIndex.characteristic ⟨LieTypeIndex.twistedA 5 q, hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨LieTypeIndex.twistedA 5 q, hv⟩)) :=
    Fintype.ofFinite _
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedA 5 q, hv⟩).Group := Finite.of_equiv _
    (CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj 5 q hv).symm.toEquiv
  refine cfBound_of_degreeBound (degreeBound_U6_2 q hv hq) ?_
  calc Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.twistedA 5 q, hv⟩).Group)
      ≤ ordTwistedA 5 q.card * outTwistedA 5 q.card q.exponent :=
        natCard_mulAut_twistedA_le 5 q hv
    _ = ordTwistedA 5 2 * outTwistedA 5 2 1 := by rw [hq, hpe.2]
    _ ≤ 60 ^ (8 - 1) := need_U6_2.1

end ShortestVectorLIP.Degree
