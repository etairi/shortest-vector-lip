import ShortestVectorLIP.ShrunkSubspace.IQS.BlowUpIndex

/-!
# The constructive regularity lemma: specification (interface for stage S3.7)

[IQS18] Lemma 4.1 (constructive regularity of blow-ups, with windows) as a structure `RoundUpOpt`: a procedure on
blow-up coefficients together with its specification. The main loop of [IQS18] Thm. 1.5 (`MainLoop`, stage S3.8) is
proved correct for every `RoundUpOpt`; stage S3.7 ([IQS17] Lemmas 5.4, 5.7 and Algorithm 1 with the window procedure of
[IQS18] p. 13) supplies an instance over `ℚ`.

* `RoundUpOpt.window_eq`: the window of `Σᵢ Bᵢ ⊗ Xᵢ` is the blow-up matrix of the window space `⟨Bᵢ[I, J]⟩`.
* `RoundUpOpt.rank_window`, `RoundUpOpt.le_rank`: the output window has rank `r d`, so the output has rank at least `r d`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

/-! ### The constructive regularity lemma as an interface (stage S3.7) -/

/-- **[IQS18] Lemma 4.1** (regularity of blow-ups, constructive, with windows; [IQS17] Lemma 5.7 and Algorithm 1 for
the rank part), as a procedure with its specification, stated as in [IQS18] p. 13: "For `ℬ ≤ M(n, F)` and
`𝒜 = ℬ^{d}` [...]. Given a
matrix `A ∈ 𝒜` with `rk A > (r − 1)d`, there exists a deterministic algorithm that returns `Ã ∈ 𝒜` and an `r × r`
window `W` in `Ã` such that `W` is nonsingular (of rank `rd`)." Matrices of `𝒜 = ℬ^{d}` are given by coefficients with
respect to the basis `B` of `ℬ`: `A = Σᵢ Bᵢ ⊗ Xᵢ` (`blowupMatrix B X`; every matrix of `𝒜` has this form,
`mem_span_blowup_iff_exists_blowupMatrix`, and `coeffsOf` computes coefficients). `run B d r X = (X', I, J)`: `Ã` has
coefficients `X'`, and the window (returned as an `Option`: the window type `Fin r → Fin n` is empty when
`n = 0 < r`, so a total procedure cannot always return one) consists of the `d × d` blocks `(I k, J l)`, `k, l < r`. The field-size hypothesis
`|F| = (rd)^{Ω(1)}` of [IQS18] is void over infinite fields such as `ℚ`. -/
structure RoundUpOpt (K : Type) [Field K] where
  /-- The procedure. -/
  run : {p n : ℕ} → (Fin p → Matrix (Fin n) (Fin n) K) → (d r : ℕ) → (Fin p → Matrix (Fin d) (Fin d) K) →
    (Fin p → Matrix (Fin d) (Fin d) K) × Option ((Fin r → Fin n) × (Fin r → Fin n))
  /-- Whenever `rk A > (r − 1) d`, a window is returned, and it is nonsingular. -/
  window_det_ne_zero : ∀ {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) K) (d r : ℕ)
    (X : Fin p → Matrix (Fin d) (Fin d) K), (r - 1) * d < (blowupMatrix B X).rank →
    ∃ I J, (run B d r X).2 = some (I, J) ∧
      ((blowupMatrix B (run B d r X).1).submatrix (Prod.map I id) (Prod.map J id)).det ≠ 0

namespace RoundUpOpt

variable {K : Type} [Field K] (RU : RoundUpOpt K) {p n : ℕ}

/-- The window of `Σᵢ Bᵢ ⊗ Xᵢ` is the blow-up matrix of the window space `⟨Bᵢ[I, J]⟩`. -/
theorem window_eq {m : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) K) {d r : ℕ} (X : Fin p → Matrix (Fin d) (Fin d) K)
    (I : Fin r → Fin m) (J : Fin r → Fin n) :
    (blowupMatrix B X).submatrix (Prod.map I id) (Prod.map J id) = blowupMatrix (fun i => (B i).submatrix I J) X := by
  rw [blowupMatrix_submatrix]
  rfl

/-- Under the rank hypothesis a window `(I, J)` is returned, and the window space has a nonsingular blow-up matrix:
rank `r d`, full. -/
theorem rank_window (B : Fin p → Matrix (Fin n) (Fin n) K) (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K)
    (h : (r - 1) * d < (blowupMatrix B X).rank) :
    ∃ I J, (RU.run B d r X).2 = some (I, J) ∧
      (blowupMatrix (fun i => (B i).submatrix I J) (RU.run B d r X).1).rank = r * d := by
  obtain ⟨I, J, hIJ, hdet⟩ := RU.window_det_ne_zero B d r X h
  rw [window_eq] at hdet
  exact ⟨I, J, hIJ, by rw [rank_of_det_ne_zero hdet, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]⟩

/-- The output has rank at least `r d`. -/
theorem le_rank (B : Fin p → Matrix (Fin n) (Fin n) K) (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K)
    (h : (r - 1) * d < (blowupMatrix B X).rank) : r * d ≤ (blowupMatrix B (RU.run B d r X).1).rank := by
  obtain ⟨I, J, -, h1⟩ := RU.rank_window B d r X h
  rw [← window_eq] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le _ _ _

end RoundUpOpt

end ShortestVectorLIP.ShrunkSubspace
