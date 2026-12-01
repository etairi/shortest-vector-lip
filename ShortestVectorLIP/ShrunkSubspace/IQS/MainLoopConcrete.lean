import ShortestVectorLIP.ShrunkSubspace.IQS.MainLoop
import ShortestVectorLIP.ShrunkSubspace.IQS.Regularity
import ShortestVectorLIP.ShrunkSubspace.IQS.BareissFinder

/-!
# [IQS18] Thm. 1.5 with the concrete regularity lemma

The main loop of `MainLoop` instantiated with the Bareiss maximal-minor finder (`MaxMinorFinder.bareiss`) and the
constructive regularity lemma `iqsRoundUpOpt MaxMinorFinder.bareiss` ([IQS18] Lemma 4.1, `Regularity`). These are the
non-vacuous forms of `ncCertificate_spec` and `ncCertificate_castQ`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

/-- **[IQS18] Thm. 1.5, concrete**: for every square rational family `B`, the main loop returns `0 < d ≤ n + 1` and
coefficients `X` with the Wong certificate for `Σᵢ Bᵢ ⊗ Xᵢ` in `ℬ^{d}`. -/
theorem ncCertificate_spec_bareiss {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) :
    ∃ d X, ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) B = some ⟨d, X⟩ ∧ 0 < d ∧
      d ≤ n + 1 ∧ IsWongCertificate (blowupMatrix B X) (blowup B d) :=
  ncCertificate_spec _ _ B

/-- **The certificate for S2, concrete**: for every integer family `A` of `m × n` matrices, `0 < d ≤ n + m + 1` and the
Wong certificate for `Σᵢ Aᵢ ⊗ Xᵢ` in the blow-up of `A`, as `exists_den_of_certificate` and
`isSmallestShrunk_complex_of_certificate` require. -/
theorem ncCertificate_castQ_bareiss {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    ∃ d X, ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A) = some ⟨d, X⟩ ∧
      0 < d ∧ d ≤ n + m + 1 ∧ IsWongCertificate (blowupMatrix (castQ A) X) (blowup (castQ A) d) :=
  ncCertificate_castQ _ _ A

end ShortestVectorLIP.ShrunkSubspace
