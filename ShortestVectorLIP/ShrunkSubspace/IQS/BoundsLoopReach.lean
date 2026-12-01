import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChainLoop

/-!
# The states visited by the blow-up reduction (stage S5.9c, Level F)

The blow-up reduction `reduceBlowup RU W fuel D X` of a round of the main loop of [IQS18] Thm. 1.5 (`MainLoop`,
[IQS18] Lemma 5.2 iterated) runs the regularity lemma `RU.run` on every state that it visits. A word-RAM implementation
needs the size hypothesis of the regularity lemma at every visited state, not only at the output. This file lists the
visited states (`ReduceBlowupReach`) and carries the invariant of `reduceBlowup_spec` along them.

* `ReduceBlowupReach RU W fuel D X f D' X'`: the triples `(f, D', X')` (remaining fuel, size, coefficients) visited by
  `reduceBlowup RU W fuel D X`; along them the fuel and the size decrease together (`ReduceBlowupReach.le`) and the
  reduction does not change (`ReduceBlowupReach.reduceBlowup_eq`).
* `ReduceBlowupReach.isNat_le`: **the rank invariant along every visited state.** Under the size hypothesis
  `RoundUpSizeBound RU g` of part 1 (`BoundsBaseLoop`), starting from a nonsingular `Σᵢ Wᵢ ⊗ Xᵢ` (rank `k D`) whose
  coefficients are natural numbers at most `G`, with `g k D₀ k ≤ G` for all `D₀ < D`, every visited state `(f, D', X')`
  has `0 < D' ≤ D`, a nonsingular `Σᵢ Wᵢ ⊗ X'ᵢ` (rank `k D'`) and coefficients that are natural numbers at most `G`. This
  is part 1's `reduceBlowup_isNat_le` (which bounds the output) for every visited state; the step is Track A's
  `reduceBlowup_step_bounds` (`BoundsChainLoop`).

It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix

section Reach

variable {K : Type} [Field K] (RU : RoundUpOpt K) {p k : ℕ} (W : Fin p → Matrix (Fin k) (Fin k) K)

/-- **The states visited by the blow-up reduction** `reduceBlowup RU W fuel D X`, as triples `(f, D', X')` of the
remaining fuel, the size and the coefficients: the start `(fuel, D, X)`, and from a visited state `(f + 1, D₀ + 1, X')`
with `k + 1 < D₀ + 1` the state `(f, D₀, (RU.run W D₀ k X'|).1)`, `X'|` the top left corner of `X'`. -/
inductive ReduceBlowupReach (fuel D : ℕ) (X : Fin p → Matrix (Fin D) (Fin D) K) :
    (f D' : ℕ) → (Fin p → Matrix (Fin D') (Fin D') K) → Prop
  | refl : ReduceBlowupReach fuel D X fuel D X
  | step {f D₀ : ℕ} {X' : Fin p → Matrix (Fin (D₀ + 1)) (Fin (D₀ + 1)) K} :
      ReduceBlowupReach fuel D X (f + 1) (D₀ + 1) X' → k + 1 < D₀ + 1 →
      ReduceBlowupReach fuel D X f D₀ (RU.run W D₀ k fun i => (X' i).submatrix Fin.castSucc Fin.castSucc).1

variable {RU W}

/-- Along the visited states the fuel and the size decrease together. -/
theorem ReduceBlowupReach.le {fuel D : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) K} {f D' : ℕ}
    {X' : Fin p → Matrix (Fin D') (Fin D') K} (h : ReduceBlowupReach RU W fuel D X f D' X') :
    f + D = fuel + D' ∧ D' ≤ D ∧ f ≤ fuel := by
  induction h with
  | refl => omega
  | step _ _ ih => omega

/-- **The blow-up reduction does not change along the visited states.** -/
theorem ReduceBlowupReach.reduceBlowup_eq {fuel D : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) K} {f D' : ℕ}
    {X' : Fin p → Matrix (Fin D') (Fin D') K} (h : ReduceBlowupReach RU W fuel D X f D' X') :
    reduceBlowup RU W f D' X' = reduceBlowup RU W fuel D X := by
  induction h with
  | refl => rfl
  | step _ hlt ih =>
    rw [← ih, reduceBlowup, ite_eq_left hlt]

/-- **The rank invariant along the visited states of the blow-up reduction** (the version of `reduceBlowup_isNat_le`
for every visited state): under the size hypothesis `RoundUpSizeBound RU g`, on the `k × k` window space `W` (`0 < k`),
starting from a nonsingular `Σᵢ Wᵢ ⊗ Xᵢ` in `W^{D}` (rank `k D`, `0 < D`) whose coefficients are natural numbers at most
`G`, with `g k D₀ k ≤ G` for all `D₀ < D`, every visited state `(f, D', X')` has `0 < D' ≤ D`, rank
`rk (Σᵢ Wᵢ ⊗ X'ᵢ) = k D'`, and coefficients that are natural numbers at most `G`. -/
theorem ReduceBlowupReach.isNat_le {g : ℕ → ℕ → ℕ → ℕ} (hRU : RoundUpSizeBound RU g) (hk : 0 < k)
    {fuel D : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) K} (hD : 0 < D) (hX : (blowupMatrix W X).rank = k * D) {G : ℕ}
    (hg : ∀ D₀, D₀ < D → g k D₀ k ≤ G) (hXc : ∀ i j l, ∃ t : ℕ, t ≤ G ∧ X i j l = t) {f D' : ℕ}
    {X' : Fin p → Matrix (Fin D') (Fin D') K} (h : ReduceBlowupReach RU W fuel D X f D' X') :
    0 < D' ∧ D' ≤ D ∧ (blowupMatrix W X').rank = k * D' ∧ ∀ i j l, ∃ t : ℕ, t ≤ G ∧ X' i j l = t := by
  induction h with
  | refl => exact ⟨hD, le_rfl, hX, hXc⟩
  | step _ hlt ih =>
    obtain ⟨-, hle, hrk, -⟩ := ih
    obtain ⟨-, hrk', hc⟩ := reduceBlowup_step_bounds hRU hk W 0 _ _ hrk hlt
    refine ⟨by omega, by omega, hrk', fun i j l => ?_⟩
    obtain ⟨t, ht, he⟩ := hc i j l
    exact ⟨t, ht.trans (hg _ (by omega)), he⟩

end Reach

end ShortestVectorLIP.ShrunkSubspace
