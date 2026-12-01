import ShortestVectorLIP.ShrunkSubspace.IQS.CycBounds
import ShortestVectorLIP.ShrunkSubspace.IQS.Regularity
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBaseBits

/-!
# Bit-length bounds and finder calls of the constructive regularity lemma (stage S3.9, part 2b)

Bounds on every number stored by `roundUpRank` ([IQS17] Algorithm 1) and `iqsRegularize` ([IQS18] Lemma 4.1), and the
number and dimensions of their calls to the maximal-minor finder, polynomial in `n`, `m`, `d`, `r`, `p` and the bit
size of the input. The arithmetic of `ℚ(ζ_d)` is bounded in `CycBounds`; the numbers stored by the Bareiss finder are
bounded by Track A's `bareissElimCols_size_le` (cslib-frontier's `stageEntryBound`) in terms of the heights of the
entries of its input, which this file bounds.

**Inputs.** The family `B` and the coefficients `X` are fractions over common denominators `e_B ≤ 2 ^ c_B`,
`e_X ≤ 2 ^ c_X` with numerators at most `2 ^ a_B`, `2 ^ a_X` (`IsFracLE`; `exists_isFracLE_of_hasCommonDen` from
`HasCommonDen`, which `hasCommonDen_of_ratHeightLE` gives for entries of bounded height).

**Values at grid points.** At a grid point `(y₀, x₀) = (a, b)` with `a, b ≤ g` natural, everything is a rational
multiple of a power of `ζ_d` or a sum of such: closed forms `iqsGammaAt_cycOfRat`, `iqsCoordNumAt_cycOfRat` (through
`cycMul_cycOfRat_left/right`, `cycPow_cycOfRat`), whence the bounds of `Γ_q(a, b)` (`isFracLE_iqsGammaAt`), of the
coordinate numerators (`isFracLE_iqsCoordNumAt`), of the values of the codes (`isFracLE_iqsVal1`, `isFracLE_iqsVal2`),
of the tested matrices (`isFracLE_iqsEv1`, `isFracLE_iqsEv2`; their partial sums have the same bounds) and of their
block regular representations, the matrices passed to the finder. Every product formed on the way is a `cycMul` of two
values that these lemmas and closed forms bound (powers of `ζ_d`, rational constants, entries of `Γ_q`, values of
codes, tested entries), so the numbers it forms are bounded by `isFracLE_of_mem_cycMulNums` with these bounds.

**Calls of the finder** (through `F.rk` in the rank tests). `iqsCalls1`, `iqsCalls2` and `roundUpRankCalls` list the
matrices on which `roundUpRank F B d r X` calls the finder: for line 5, the block regular representation of the matrix
of every code vector of the data-reduction trace (Track A's `dataReduceTrace`) at every point of the grid
`{0, …, 2 d r₁}²`, `r₁ = (r − 1) d + 1`; for line 8 the same on the grid `{0, …, d · r d}²`. `roundUpRank_congr`:
`roundUpRank` depends on the finder only through its ranks on these matrices.
* `length_roundUpRankCalls_le`: at most `roundUpCallCount p d r = p d² ((r₁ + 1)(2 d r₁ + 1)² + (r d + 1)(r d² + 1)²)`
  calls;
* each is a `(|m| d φ(d)) × (|n| d φ(d))` matrix over `ℚ` (by its type), whose entries have height at most
  `2 ^ roundUpExp p d r a_B c_B a_X c_X` (`ratHeightLE_of_mem_roundUpRankCalls`), with
  `roundUpExp = 7 d² + 16 d + 4 d s + s + size p + a_B + c_B + a_X + c_X + 1`, `s = size ((r + 1)(d + 1))`;
* everything `MaxMinorFinder.bareiss` stores on them has bit length at most
  `bareissBits (|m| d φ(d)) (|n| d φ(d)) (roundUpExp …)` (`bareissElimCols_size_le_of_mem_roundUpRankCalls`).

**The window procedure** `iqsRegularize`: at most `m + n + 1` rounds (`iqsWindowStates`, `length_iqsWindowStates_le`);
after the first, the coefficients are natural numbers at most `r d` (`iqsWindowStates_coeffs`). Its finder calls
(`iqsRegularizeRankCalls`, `iqsRegularizeMinorCalls`, `iqsRegularizeSubCalls`; `iqsRegularize_congr`) number at most
`(m + n + 1)(roundUpCallCount p d r + 2)`, on `(m d φ(d)) × (n d φ(d))`, `(m d) × (n d)` and `(r d) × (n d)` matrices
whose entries have height at most `2 ^ iqsRegularizeExp`, `iqsRegularizeExp = roundUpExp p d r a_B c_B (a_X + s) c_X`
(`ratHeightLE_of_mem_iqsRegularizeRankCalls`, `ratHeightLE_of_mem_iqsRegularizeMinorCalls`,
`ratHeightLE_of_mem_iqsRegularizeSubCalls`, and the corresponding `bareissElimCols_size_le_of_mem_…`). The output
coefficients are natural numbers at most `r d` (`iqsRegularize_entry`; for the main loop, Track A's
`roundUpSizeBound_iqsRoundUpOpt`).

**Numbers stored by data reduction**: the candidates are natural numbers at most `r₁` and `r d`, the grid points
natural numbers at most `2 d r₁ + 1` and `r d² + 1`, the coefficients carried from line 5 to line 8 natural numbers at
most `r₁` (`iqsCoeffs1_nat`).

**Summary** (`iqsRegularize_calls_ratBits_le`): if the entries of `B` and `X` have bit size (`ratBits`) at most `h_B`
and `h_X`, `iqsRegularize` makes at most `(m + n + 1)(roundUpCallCount p d r + 2)` finder calls, on matrices of the
three shapes above whose entries have bit size at most `2 e + 2`, `e = iqsRegularizeInputExp p m n d r h_B h_X`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra

/-! ### Grids, candidates and common denominators -/

section Grid

/-- The grid `iqsGrid d N` has `N` points. -/
theorem length_iqsGrid (d N : ℕ) : (iqsGrid d N).length = N := by simp [iqsGrid]

/-- The candidate set `iqsRatCodes q N` has `N` elements. -/
theorem length_iqsRatCodes (q N : ℕ) : (iqsRatCodes q N).length = N := by simp [iqsRatCodes]

/-- The coordinates of the points of the grid `gridPoints (iqsGrid d N) 2` are natural numbers at most `N`. -/
theorem iqsGridPoint {d N : ℕ} {pt : Fin 2 → CycVec d} (hpt : pt ∈ gridPoints (iqsGrid d N) 2) (i : Fin 2) :
    ∃ k : ℕ, k ≤ N ∧ pt i = cycOfRat (k : ℚ) := by
  obtain ⟨k, hk, h⟩ := List.mem_map.1 (mem_gridPoints.1 hpt i)
  exact ⟨k, (List.mem_range.1 hk).le, h.symm⟩

/-- The rational codes tested by data reduction with the candidates `{0, …, N}` are natural numbers at most `N`. -/
theorem iqsTrace_inr {q N : ℕ} {test : (Fin q → IqsCode q) → Bool} {c : Fin q → IqsCode q}
    (hc : c ∈ dataReduceTrace test (iqsRatCodes q (N + 1)) Sum.inl) (j : Fin q) (s : ℚ) (hs : c j = .inr s) :
    ∃ t : ℕ, t ≤ N ∧ s = t := by
  rcases mem_dataReduceTrace hc j with h | h
  · obtain ⟨t, ht, he⟩ := List.mem_map.1 h
    refine ⟨t, Nat.lt_succ_iff.1 (List.mem_range.1 ht), ?_⟩
    exact (Sum.inr.inj (he.trans hs)).symm
  · rw [hs] at h
    exact absurd h (by simp)

/-- A vector with a common denominator consists of fractions over that denominator. -/
theorem exists_isFracLE_of_hasCommonDen {ι : Type*} {v : ι → ℚ} {N E : ℕ} (hv : HasCommonDen v N E) :
    ∃ e, 0 < e ∧ e ≤ E ∧ ∀ i, IsFracLE e N (v i) := by
  obtain ⟨u, e, he, heE, hu, hvu⟩ := hv
  refine ⟨e, he, heE, fun i => ⟨u i, ?_, hu i⟩⟩
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  rw [hvu i]
  field_simp

/-- The enumeration of `(Fin a × Fin b) × Fin c` has `a b c` elements. -/
theorem finEnum_card_fin_prod_prod (a b c : ℕ) : FinEnum.card ((Fin a × Fin b) × Fin c) = a * b * c := by
  rw [FinEnum.card_eq_fintypeCard, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]

end Grid

/-! ### Values at grid points -/

section Specialize

variable {d : ℕ} [NeZero d]

/-- **The matrices `Γ_q` at a rational point** `(a, b)`: their nonzero entries are rational multiples of powers of
`ζ_d`. -/
theorem iqsGammaAt_cycOfRat (a b : ℚ) (q : Fin d × Fin d) (j i : Fin d) :
    iqsGammaAt (cycOfRat a) (cycOfRat b) q j i = if j = q.2 + i then
      ((if (q.2 : ℕ) + i < d then 1 else b) * a ^ (q.1 : ℕ)) • cycZetaPow d ((q.1 : ℕ) * j) else 0 := by
  simp only [iqsGammaAt, Matrix.of_apply, cycPow_cycOfRat, cycMul_cycOfRat_right, ite_cycOfRat, smul_smul]

/-- **Bounds for `Γ_q` at a grid point** `(a, b)`, `a, b ≤ g`: integers at most `g ^ d · cycZetaBound d`. -/
theorem isFracLE_iqsGammaAt {a b g : ℕ} (ha : a ≤ g) (hb : b ≤ g) (hg : 1 ≤ g) (q : Fin d × Fin d) (j i : Fin d)
    (t : Fin d.totient) :
    IsFracLE 1 (g ^ d * cycZetaBound d) (iqsGammaAt (cycOfRat (a : ℚ)) (cycOfRat (b : ℚ)) q j i t) := by
  rw [iqsGammaAt_cycOfRat]
  have hq := q.1.isLt
  split_ifs with h1 h2
  · rw [Pi.smul_apply, smul_eq_mul]
    have hc : (1 : ℚ) * (a : ℚ) ^ (q.1 : ℕ) = ((a ^ (q.1 : ℕ) : ℕ) : ℚ) := by push_cast; ring
    rw [hc]
    refine (isFracLE_natCast ?_).mul_int (isIntLE_cycZetaPow d _ t)
    calc a ^ (q.1 : ℕ) ≤ g ^ (q.1 : ℕ) := Nat.pow_le_pow_left ha _
      _ ≤ g ^ d := Nat.pow_le_pow_right hg hq.le
  · rw [Pi.smul_apply, smul_eq_mul]
    have hc : (b : ℚ) * (a : ℚ) ^ (q.1 : ℕ) = ((b * a ^ (q.1 : ℕ) : ℕ) : ℚ) := by push_cast; ring
    rw [hc]
    refine (isFracLE_natCast ?_).mul_int (isIntLE_cycZetaPow d _ t)
    calc b * a ^ (q.1 : ℕ) ≤ g * g ^ (q.1 : ℕ) := Nat.mul_le_mul hb (Nat.pow_le_pow_left ha _)
      _ = g ^ ((q.1 : ℕ) + 1) := by ring
      _ ≤ g ^ d := Nat.pow_le_pow_right hg hq
  · exact isFracLE_zero

/-- **The coordinate numerators at a rational point** `(a, b)`, for a rational matrix `M`: a rational multiple of a sum
of rational multiples of powers of `ζ_d`. -/
theorem iqsCoordNumAt_cycOfRat (M : Matrix (Fin d) (Fin d) ℚ) (a b : ℚ) (q : Fin d × Fin d) :
    iqsCoordNumAt (M.map cycOfRat) (cycOfRat a) (cycOfRat b) q =
      a ^ (d - 1 - (q.1 : ℕ)) • ∑ j : Fin d, ((if (q.2 : ℕ) ≤ j then b else 1) * M j (j - q.2)) •
        cycZetaPow d ((d - 1) * ((q.1 : ℕ) * j)) := by
  simp only [iqsCoordNumAt, cycPow_cycOfRat, cycMul_cycOfRat_left, Matrix.map_apply, cycMul_cycOfRat_right,
    ite_cycOfRat, smul_smul]

/-- **Bounds for the coordinate numerators at a grid point** `(a, b)`, `1 ≤ g`, `a, b ≤ g`, for a matrix of fractions
over `eX` with numerators at most `NX`: fractions over `eX` with numerators at most `d NX cycZetaBound d · g ^ d`. -/
theorem isFracLE_iqsCoordNumAt {M : Matrix (Fin d) (Fin d) ℚ} {eX NX : ℕ} (hM : ∀ j k, IsFracLE eX NX (M j k))
    {a b g : ℕ} (ha : a ≤ g) (hb : b ≤ g) (hg : 1 ≤ g) (q : Fin d × Fin d) (t : Fin d.totient) :
    IsFracLE eX (d * (NX * cycZetaBound d) * g ^ d)
      (iqsCoordNumAt (M.map cycOfRat) (cycOfRat (a : ℚ)) (cycOfRat (b : ℚ)) q t) := by
  rw [iqsCoordNumAt_cycOfRat, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)), IsFracLE eX (g * NX * cycZetaBound d)
      ((((if (q.2 : ℕ) ≤ j then (b : ℚ) else 1) * M j (j - q.2)) • cycZetaPow d ((d - 1) * ((q.1 : ℕ) * j))) t) := by
    intro j _
    rw [Pi.smul_apply, smul_eq_mul]
    have hc : IsFracLE 1 g (if (q.2 : ℕ) ≤ j then (b : ℚ) else 1) := by
      split_ifs
      · exact isFracLE_natCast hb
      · exact isFracLE_one.mono hg
    have h := (hc.mul (hM j (j - q.2))).mul_int (isIntLE_cycZetaPow d ((d - 1) * ((q.1 : ℕ) * j)) t)
    rwa [one_mul] at h
  have hsum := IsFracLE.sum_const Finset.univ hterm
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hapow : IsFracLE 1 (g ^ (d - 1)) ((a : ℚ) ^ (d - 1 - (q.1 : ℕ))) := by
    have h := isFracLE_natCast (N := g ^ (d - 1)) (t := a ^ (d - 1 - (q.1 : ℕ)))
      ((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hg (Nat.sub_le _ _)))
    rwa [Nat.cast_pow] at h
  have h := hapow.mul hsum
  rw [one_mul] at h
  refine h.mono (le_of_eq ?_)
  have hgd : g ^ d = g ^ (d - 1) * g := by rw [← pow_succ, Nat.sub_add_cancel NeZero.one_le]
  rw [hgd]
  ring

/-- **The values of the codes of line 5 at a grid point** `pt` with natural coordinates at most `g ≥ 1`: an input
code gives a coordinate numerator; a candidate `s ≤ s₁` gives `d s a^{d−1} b`. Fractions over `eX` with numerators at
most `d g^d (NX cycZetaBound d + s₁ eX)`. -/
theorem isFracLE_iqsVal1 {p : ℕ} (X : Fin p → Matrix (Fin d) (Fin d) ℚ) {eX NX s₁ g : ℕ}
    (hX : ∀ i j k, IsFracLE eX NX (X i j k)) (hg : 1 ≤ g) {c : IqsCode (p * (d * d))}
    (hc : ∀ s, c = .inr s → ∃ t : ℕ, t ≤ s₁ ∧ s = t) {pt : Fin 2 → CycVec d}
    (hpt : ∀ i, ∃ k : ℕ, k ≤ g ∧ pt i = cycOfRat (k : ℚ)) (t : Fin d.totient) :
    IsFracLE eX (d * g ^ d * (NX * cycZetaBound d + s₁ * eX)) (iqsVal1 d X c pt t) := by
  obtain ⟨a, ha, ha'⟩ := hpt 0
  obtain ⟨b, hb, hb'⟩ := hpt 1
  cases c with
  | inl j =>
    simp only [iqsVal1, ha', hb']
    refine (isFracLE_iqsCoordNumAt (hX _) ha hb hg _ t).mono ?_
    calc d * (NX * cycZetaBound d) * g ^ d = d * g ^ d * (NX * cycZetaBound d) := by ring
      _ ≤ d * g ^ d * (NX * cycZetaBound d + s₁ * eX) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  | inr s =>
    obtain ⟨s', hs', rfl⟩ := hc s rfl
    simp only [iqsVal1, ha', hb', cycPow_cycOfRat, cycMul_cycOfRat_left, smul_cycOfRat]
    have hv : (d : ℚ) * (s' : ℚ) * ((a : ℚ) ^ (d - 1) * b) = ((d * s' * (a ^ (d - 1) * b) : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hv]
    have hle : d * s' * (a ^ (d - 1) * b) ≤ d * s₁ * g ^ d := by
      have hgd : g ^ d = g ^ (d - 1) * g := by rw [← pow_succ, Nat.sub_add_cancel NeZero.one_le]
      rw [hgd]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hs') (Nat.mul_le_mul (Nat.pow_le_pow_left ha _) hb)
    have h := (isFracLE_cycOfRat (d := d) (isFracLE_natCast hle) t).scale eX
    rw [one_mul] at h
    refine h.mono ?_
    calc d * s₁ * g ^ d * eX = d * g ^ d * (s₁ * eX) := by ring
      _ ≤ d * g ^ d * (NX * cycZetaBound d + s₁ * eX) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- The numerator bound of the values of the codes of line 5. -/
def iqsVal1Bound (d g eX NX s₁ : ℕ) : ℕ := d * g ^ d * (NX * cycZetaBound d + s₁ * eX)

/-- The numerator bound of the entries of the matrices of line 5. -/
def iqsEv1Bound (p d g eX NX s₁ NB : ℕ) : ℕ :=
  p * (d * d) * (cycMulFactor d * (iqsVal1Bound d g eX NX s₁ * (NB * (g ^ d * cycZetaBound d))))

/-- **The matrices of line 5 at a grid point**: fractions over `eX eB` with numerators at most
`iqsEv1Bound p d g eX NX s₁ NB` (so are their partial sums over the codes). -/
theorem isFracLE_iqsEv1 {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    {eB NB eX NX s₁ g : ℕ} (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hX : ∀ i j k, IsFracLE eX NX (X i j k))
    (hg : 1 ≤ g) {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hc : ∀ j s, c j = .inr s → ∃ t : ℕ, t ≤ s₁ ∧ s = t) {pt : Fin 2 → CycVec d}
    (hpt : ∀ i, ∃ k : ℕ, k ≤ g ∧ pt i = cycOfRat (k : ℚ)) (x : m × Fin d) (y : n × Fin d) (t : Fin d.totient) :
    IsFracLE (eX * eB) (iqsEv1Bound p d g eX NX s₁ NB) (iqsEv1 B d X c pt x y t) := by
  obtain ⟨a, ha, ha'⟩ := hpt 0
  obtain ⟨b, hb, hb'⟩ := hpt 1
  rw [iqsEv1, Matrix.sum_apply, Finset.sum_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (p * (d * d)))), IsFracLE (eX * eB)
      (cycMulFactor d * (iqsVal1Bound d g eX NX s₁ * (NB * (g ^ d * cycZetaBound d))))
      (((iqsKronAt (B (iqsIdx p d j).1) (iqsGammaAt (pt 0) (pt 1) (iqsIdx p d j).2)).map
        (cycMul (iqsVal1 d X (c j) pt))) x y t) := by
    intro j _
    rw [Matrix.map_apply, iqsKronAt, Matrix.of_apply]
    have hw : ∀ i, IsFracLE (eB * 1) (NB * (g ^ d * cycZetaBound d))
        ((B (iqsIdx p d j).1 x.1 y.1 • iqsGammaAt (pt 0) (pt 1) (iqsIdx p d j).2 x.2 y.2) i) := by
      intro i
      rw [Pi.smul_apply, smul_eq_mul, ha', hb']
      exact (hB _ _ _).mul (isFracLE_iqsGammaAt ha hb hg _ _ _ i)
    have h := isFracLE_cycMul (fun i => isFracLE_iqsVal1 X hX hg (hc j) hpt i) hw t
    rwa [mul_one] at h
  have h := IsFracLE.sum_const Finset.univ hterm
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- **The values of the codes of line 8 at a grid point**, for coefficients `v` that are natural numbers at most `s₁`
and candidates `s ≤ s₂`: integers at most `d² s₁ g^d cycZetaBound d + s₂`. -/
theorem isFracLE_iqsVal2 {p : ℕ} (v : Fin p → Fin d × Fin d → ℚ) {s₁ s₂ g : ℕ}
    (hv : ∀ i q, ∃ t : ℕ, t ≤ s₁ ∧ v i q = t) (hg : 1 ≤ g) {c : IqsCode (p * (d * d))}
    (hc : ∀ s, c = .inr s → ∃ t : ℕ, t ≤ s₂ ∧ s = t) {pt : Fin 2 → CycVec d}
    (hpt : ∀ i, ∃ k : ℕ, k ≤ g ∧ pt i = cycOfRat (k : ℚ)) (t : Fin d.totient) :
    IsFracLE 1 (d * d * (s₁ * (g ^ d * cycZetaBound d)) + s₂) (iqsVal2 d v c pt t) := by
  obtain ⟨a, ha, ha'⟩ := hpt 0
  obtain ⟨b, hb, hb'⟩ := hpt 1
  cases c with
  | inl x =>
    simp only [iqsVal2, Finset.sum_apply]
    have hterm : ∀ p' ∈ (Finset.univ : Finset (Fin d × Fin d)), IsFracLE 1 (s₁ * (g ^ d * cycZetaBound d))
        (cycMul (cycOfRat (v (iqsIdx p d x).1 p'))
          (iqsGammaAt (pt 0) (pt 1) p' (iqsIdx p d x).2.1 (iqsIdx p d x).2.2) t) := by
      intro p' _
      obtain ⟨tv, htv, hv'⟩ := hv (iqsIdx p d x).1 p'
      rw [cycMul_cycOfRat_left, Pi.smul_apply, smul_eq_mul, hv', ha', hb']
      have h := (isFracLE_natCast htv).mul
        (isFracLE_iqsGammaAt ha hb hg p' (iqsIdx p d x).2.1 (iqsIdx p d x).2.2 t)
      rwa [one_mul] at h
    have h := IsFracLE.sum_const Finset.univ hterm
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    exact h.mono (Nat.le_add_right _ _)
  | inr s =>
    obtain ⟨s', hs', rfl⟩ := hc s rfl
    simp only [iqsVal2]
    exact (isFracLE_cycOfRat (isFracLE_natCast hs') t).mono (Nat.le_add_left _ _)

omit [NeZero d] in
/-- The entries of the family `Bᵢ ⊗ E_{jk}` of line 8 are entries of `B` or `0`. -/
theorem isFracLE_iqsFam2 {m n : Type} {p : ℕ} {B : Fin p → Matrix m n ℚ} {eB NB : ℕ}
    (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (x : Fin (p * (d * d))) (a : m × Fin d) (b : n × Fin d) :
    IsFracLE eB NB (iqsFam2 (d := d) B x a b) := by
  rw [iqsFam2, blowup, Matrix.kroneckerMap_apply]
  have h1 : IsIntLE 1 (Matrix.single (iqsIdx p d x).2.1 (iqsIdx p d x).2.2 (1 : ℚ) a.2 b.2) := by
    rw [Matrix.single_apply]
    split_ifs
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  have h := (hB (iqsIdx p d x).1 a.1 b.1).mul_int h1
  rwa [mul_one] at h

/-- The numerator bound of the entries of the matrices of line 8. -/
def iqsEv2Bound (p d g s₁ s₂ NB : ℕ) : ℕ := p * (d * d) * (NB * (d * d * (s₁ * (g ^ d * cycZetaBound d)) + s₂))

/-- **The matrices of line 8 at a grid point**: fractions over `eB` with numerators at most
`iqsEv2Bound p d g s₁ s₂ NB` (so are their partial sums). -/
theorem isFracLE_iqsEv2 {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ) (v : Fin p → Fin d × Fin d → ℚ)
    {eB NB s₁ s₂ g : ℕ} (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hv : ∀ i q, ∃ t : ℕ, t ≤ s₁ ∧ v i q = t)
    (hg : 1 ≤ g) {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hc : ∀ j s, c j = .inr s → ∃ t : ℕ, t ≤ s₂ ∧ s = t) {pt : Fin 2 → CycVec d}
    (hpt : ∀ i, ∃ k : ℕ, k ≤ g ∧ pt i = cycOfRat (k : ℚ)) (x : m × Fin d) (y : n × Fin d) (t : Fin d.totient) :
    IsFracLE eB (iqsEv2Bound p d g s₁ s₂ NB) (iqsEv2 B d v c pt x y t) := by
  rw [iqsEv2, Matrix.sum_apply, Finset.sum_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (p * (d * d)))), IsFracLE eB
      (NB * (d * d * (s₁ * (g ^ d * cycZetaBound d)) + s₂))
      ((((iqsFam2 (d := d) B j).map cycOfRat).map (cycMul (iqsVal2 d v (c j) pt))) x y t) := by
    intro j _
    rw [Matrix.map_apply, Matrix.map_apply, cycMul_cycOfRat_right, Pi.smul_apply, smul_eq_mul]
    have h := (isFracLE_iqsFam2 hB j x y).mul (isFracLE_iqsVal2 v hv hg (hc j) hpt t)
    rwa [mul_one] at h
  have h := IsFracLE.sum_const Finset.univ hterm
  rwa [Finset.card_univ, Fintype.card_fin] at h

end Specialize

/-! ### Bit lengths of the bounds -/

section Exponents

/-- The exponent `7 d² + 16 d + 4 d s + s + size p + a_B + c_B + a_X + c_X + 1`, `s = size ((r + 1)(d + 1))`: the
entries of the matrices on which `roundUpRank` calls the finder have height at most `2 ^ roundUpExp …` when `B` and
`X` are fractions over denominators at most `2 ^ c_B`, `2 ^ c_X` with numerators at most `2 ^ a_B`, `2 ^ a_X`. -/
def roundUpExp (p d r aB cB aX cX : ℕ) : ℕ :=
  7 * d ^ 2 + 16 * d + 4 * d * Nat.size ((r + 1) * (d + 1)) + Nat.size ((r + 1) * (d + 1)) + Nat.size p + aB + cB +
    aX + cX + 1

/-- `roundUpExp` is monotone in the bit sizes of `X`. -/
theorem roundUpExp_mono {p d r aB cB aX cX aX' cX' : ℕ} (h1 : aX ≤ aX') (h2 : cX ≤ cX') :
    roundUpExp p d r aB cB aX cX ≤ roundUpExp p d r aB cB aX' cX' := by
  unfold roundUpExp
  omega

/-- The parameters of the algorithm are at most `2 ^ s`, `s = size ((r + 1)(d + 1))`, and the grid sizes at most
`2 ^ (2 s + 2)`. -/
theorem roundUp_params_le (d r : ℕ) :
    (r - 1) * d + 1 ≤ 2 ^ Nat.size ((r + 1) * (d + 1)) ∧ r * d ≤ 2 ^ Nat.size ((r + 1) * (d + 1)) ∧
      ((r - 1) * d + 1) * (2 * d) + 1 ≤ 2 ^ (2 * Nat.size ((r + 1) * (d + 1)) + 2) ∧
      r * d * d + 1 ≤ 2 ^ (2 * Nat.size ((r + 1) * (d + 1)) + 2) := by
  set t := (r + 1) * (d + 1) with ht
  have h4 : t < 2 ^ Nat.size t := Nat.lt_size_self t
  have hrd : r * d ≤ r * d + r + d := by omega
  have h0 : (r - 1) * d ≤ r * d := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h1 : (r - 1) * d + 1 ≤ t := by rw [ht]; nlinarith
  have h1' : r * d ≤ t := by rw [ht]; nlinarith
  have h2 : 2 * d ≤ 2 * t := by rw [ht]; nlinarith
  have h3 : 1 ≤ t := by rw [ht]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hsq : t * t ≤ 2 ^ Nat.size t * 2 ^ Nat.size t := Nat.mul_le_mul h4.le h4.le
  have hpow : 2 ^ (2 * Nat.size t + 2) = 4 * (2 ^ Nat.size t * 2 ^ Nat.size t) := by
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    ring_nf
  refine ⟨h1.trans h4.le, h1'.trans h4.le, ?_, ?_⟩
  · rw [hpow]
    calc ((r - 1) * d + 1) * (2 * d) + 1 ≤ t * (2 * t) + 1 := by gcongr
      _ ≤ 4 * (t * t) := by nlinarith
      _ ≤ 4 * (2 ^ Nat.size t * 2 ^ Nat.size t) := Nat.mul_le_mul_left 4 hsq
  · rw [hpow]
    have h5 : r * d * d + 1 ≤ t * t := by rw [ht]; nlinarith
    calc r * d * d + 1 ≤ t * t := h5
      _ ≤ 4 * (t * t) := by omega
      _ ≤ 4 * (2 ^ Nat.size t * 2 ^ Nat.size t) := Nat.mul_le_mul_left 4 hsq

/-- **Bit length of the entries of the matrices of line 5** passed to the finder: their numerators are at most
`2 ^ roundUpExp …`. -/
theorem iqsNum1_le {p d r eX NX NB aB aX cX : ℕ} (cB : ℕ) (hNB : NB ≤ 2 ^ aB) (hNX : NX ≤ 2 ^ aX)
    (heX : eX ≤ 2 ^ cX) :
    cycMulFactor d * (iqsEv1Bound p d (((r - 1) * d + 1) * (2 * d) + 1) eX NX ((r - 1) * d + 1) NB *
      cycZetaBound d) ≤ 2 ^ roundUpExp p d r aB cB aX cX := by
  obtain ⟨hr₁, -, hg, -⟩ := roundUp_params_le d r
  set s := Nat.size ((r + 1) * (d + 1)) with hs
  set g := ((r - 1) * d + 1) * (2 * d) + 1 with hgdef
  have hK := cycMulFactor_le d
  have hZ := cycZetaBound_le d
  have hgd : g ^ d ≤ 2 ^ ((2 * s + 2) * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hg d
  have hp : p ≤ 2 ^ Nat.size p := (Nat.lt_size_self p).le
  have hd : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hdd : d * d ≤ 2 ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hd hd
  have hsum : NX * cycZetaBound d + ((r - 1) * d + 1) * eX ≤ 2 ^ (aX + (d ^ 2 + d) + s + cX + 1) := by
    have e1 : NX * cycZetaBound d ≤ 2 ^ (aX + (d ^ 2 + d)) := by rw [pow_add]; exact Nat.mul_le_mul hNX hZ
    have e2 : ((r - 1) * d + 1) * eX ≤ 2 ^ (s + cX) := by rw [pow_add]; exact Nat.mul_le_mul hr₁ heX
    have e3 : 2 ^ (aX + (d ^ 2 + d)) ≤ 2 ^ (aX + (d ^ 2 + d) + s + cX) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : 2 ^ (s + cX) ≤ 2 ^ (aX + (d ^ 2 + d) + s + cX) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega
  unfold iqsEv1Bound iqsVal1Bound
  calc cycMulFactor d * (p * (d * d) * (cycMulFactor d * (d * g ^ d * (NX * cycZetaBound d +
        ((r - 1) * d + 1) * eX) * (NB * (g ^ d * cycZetaBound d)))) * cycZetaBound d)
      ≤ 2 ^ (2 * d ^ 2 + 3 * d) * (2 ^ Nat.size p * 2 ^ (2 * d) * (2 ^ (2 * d ^ 2 + 3 * d) * (2 ^ d *
        2 ^ ((2 * s + 2) * d) * 2 ^ (aX + (d ^ 2 + d) + s + cX + 1) * (2 ^ aB * (2 ^ ((2 * s + 2) * d) *
        2 ^ (d ^ 2 + d))))) * 2 ^ (d ^ 2 + d)) := by gcongr
    _ ≤ 2 ^ roundUpExp p d r aB cB aX cX := by
      simp only [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      unfold roundUpExp
      rw [← hs]
      ring_nf
      omega

/-- **Bit length of the entries of the matrices of line 8** passed to the finder (`d ≥ 1`). -/
theorem iqsNum2_le {p d r NB aB : ℕ} (cB aX cX : ℕ) (hd1 : 1 ≤ d) (hNB : NB ≤ 2 ^ aB) :
    cycMulFactor d * (iqsEv2Bound p d (r * d * d + 1) ((r - 1) * d + 1) (r * d) NB * cycZetaBound d) ≤
      2 ^ roundUpExp p d r aB cB aX cX := by
  obtain ⟨hr₁, hrd, -, hg⟩ := roundUp_params_le d r
  set s := Nat.size ((r + 1) * (d + 1)) with hs
  set g := r * d * d + 1 with hgdef
  have hK := cycMulFactor_le d
  have hZ := cycZetaBound_le d
  have hgd : g ^ d ≤ 2 ^ ((2 * s + 2) * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hg d
  have hp : p ≤ 2 ^ Nat.size p := (Nat.lt_size_self p).le
  have hd : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hdd : d * d ≤ 2 ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hd hd
  have hsum : d * d * (((r - 1) * d + 1) * (g ^ d * cycZetaBound d)) + r * d ≤
      2 ^ (2 * d + s + (2 * s + 2) * d + (d ^ 2 + d) + s + 1) := by
    have e1 : d * d * (((r - 1) * d + 1) * (g ^ d * cycZetaBound d)) ≤
        2 ^ (2 * d + s + (2 * s + 2) * d + (d ^ 2 + d)) := by
      rw [pow_add, pow_add, pow_add]
      exact Nat.mul_le_mul hdd (Nat.mul_le_mul hr₁ (Nat.mul_le_mul hgd hZ)) |>.trans (le_of_eq (by ring))
    have e3 : 2 ^ (2 * d + s + (2 * s + 2) * d + (d ^ 2 + d)) ≤
        2 ^ (2 * d + s + (2 * s + 2) * d + (d ^ 2 + d) + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : 2 ^ s ≤ 2 ^ (2 * d + s + (2 * s + 2) * d + (d ^ 2 + d) + s) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega
  have hds : s ≤ d * s := Nat.le_mul_of_pos_left s hd1
  unfold iqsEv2Bound
  calc cycMulFactor d * (p * (d * d) * (NB * (d * d * (((r - 1) * d + 1) * (g ^ d * cycZetaBound d)) + r * d)) *
        cycZetaBound d)
      ≤ 2 ^ (2 * d ^ 2 + 3 * d) * (2 ^ Nat.size p * 2 ^ (2 * d) * (2 ^ aB *
        2 ^ (2 * d + s + (2 * s + 2) * d + (d ^ 2 + d) + s + 1)) * 2 ^ (d ^ 2 + d)) := by gcongr
    _ ≤ 2 ^ roundUpExp p d r aB cB aX cX := by
      simp only [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      unfold roundUpExp
      rw [← hs]
      ring_nf
      ring_nf at hds
      omega

end Exponents

/-! ### The finder calls of `roundUpRank` -/

section Calls

variable (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}
  (B : Fin p → Matrix m n ℚ) (d : ℕ) [NeZero d]

/-- **The finder calls of line 5**: the rank tests of `iqsRound1 F B d r₁ X` call the finder (`F.rk`) on the block
regular representation of the matrix of every code vector of the data-reduction trace at every point of the grid
`{0, …, 2 d r₁}²`, in this order (`gridTest` stops at the first success: these are at most the matrices it tests). -/
def iqsCalls1 (r₁ : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    List (Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ) :=
  (dataReduceTrace (iqsTest1 F B d r₁ X) (iqsRatCodes (p * (d * d)) (r₁ + 1)) Sum.inl).flatMap fun c =>
    (gridPoints (iqsGrid d (r₁ * (2 * d) + 1)) 2).map fun pt => blockRegRep (iqsEv1 B d X c pt)

/-- **The finder calls of line 8**, on the grid `{0, …, d r₂}²`. -/
def iqsCalls2 (r₂ : ℕ) (v : Fin p → Fin d × Fin d → ℚ) :
    List (Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ) :=
  (dataReduceTrace (iqsTest2 F B d r₂ v) (iqsRatCodes (p * (d * d)) (r₂ + 1)) Sum.inl).flatMap fun c =>
    (gridPoints (iqsGrid d (r₂ * d + 1)) 2).map fun pt => blockRegRep (iqsEv2 B d v c pt)

omit [NeZero d] in
/-- At most `p d² (r₁ + 1)(2 d r₁ + 1)²` finder calls in line 5. -/
theorem length_iqsCalls1_le (r₁ : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    (iqsCalls1 F B d r₁ X).length ≤ p * (d * d) * (r₁ + 1) * (r₁ * (2 * d) + 1) ^ 2 := by
  rw [iqsCalls1, List.length_flatMap]
  have h1 : ∀ c : Fin (p * (d * d)) → IqsCode (p * (d * d)),
      ((gridPoints (iqsGrid d (r₁ * (2 * d) + 1)) 2).map fun pt => blockRegRep (iqsEv1 B d X c pt)).length =
        (r₁ * (2 * d) + 1) ^ 2 := by
    intro c
    rw [List.length_map, length_gridPoints, length_iqsGrid]
  simp only [h1, List.map_const', List.sum_replicate, smul_eq_mul]
  have h2 := length_dataReduceTrace_le (iqsTest1 F B d r₁ X) (iqsRatCodes (p * (d * d)) (r₁ + 1)) Sum.inl
  rw [length_iqsRatCodes] at h2
  exact Nat.mul_le_mul_right _ h2

omit [NeZero d] in
/-- At most `p d² (r₂ + 1)(d r₂ + 1)²` finder calls in line 8. -/
theorem length_iqsCalls2_le (r₂ : ℕ) (v : Fin p → Fin d × Fin d → ℚ) :
    (iqsCalls2 F B d r₂ v).length ≤ p * (d * d) * (r₂ + 1) * (r₂ * d + 1) ^ 2 := by
  rw [iqsCalls2, List.length_flatMap]
  have h1 : ∀ c : Fin (p * (d * d)) → IqsCode (p * (d * d)),
      ((gridPoints (iqsGrid d (r₂ * d + 1)) 2).map fun pt => blockRegRep (iqsEv2 B d v c pt)).length =
        (r₂ * d + 1) ^ 2 := by
    intro c
    rw [List.length_map, length_gridPoints, length_iqsGrid]
  simp only [h1, List.map_const', List.sum_replicate, smul_eq_mul]
  have h2 := length_dataReduceTrace_le (iqsTest2 F B d r₂ v) (iqsRatCodes (p * (d * d)) (r₂ + 1)) Sum.inl
  rw [length_iqsRatCodes] at h2
  exact Nat.mul_le_mul_right _ h2

omit [NeZero d] in
/-- The coefficients carried from line 5 to line 8 are natural numbers at most `r₁`. -/
theorem iqsCoeffs1_nat (r₁ : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (i : Fin p) (q : Fin d × Fin d) :
    ∃ t : ℕ, t ≤ r₁ ∧ iqsCoeffs1 F B d r₁ X i q = t := by
  obtain ⟨t, ht, he⟩ := iqsCodeVal_dataReduce_lt (N := r₁ + 1) (iqsTest1 F B d r₁ X) ((iqsIdx p d).symm (i, q))
  exact ⟨t, by omega, he⟩

/-- **The entries of the matrices of line 5 passed to the finder**: fractions over `eX eB` with numerators at most
`cycMulFactor d · iqsEv1Bound … · cycZetaBound d`. -/
theorem isFracLE_of_mem_iqsCalls1 {r₁ : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ} {eB NB eX NX : ℕ}
    (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hX : ∀ i j k, IsFracLE eX NX (X i j k))
    {M : Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ} (hM : M ∈ iqsCalls1 F B d r₁ X)
    (u : (m × Fin d) × Fin d.totient) (v : (n × Fin d) × Fin d.totient) :
    IsFracLE (eX * eB) (cycMulFactor d * (iqsEv1Bound p d (r₁ * (2 * d) + 1) eX NX r₁ NB * cycZetaBound d))
      (M u v) := by
  obtain ⟨c, hc, hMc⟩ := List.mem_flatMap.1 hM
  obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hMc
  exact isFracLE_blockRegRep (fun x y i => isFracLE_iqsEv1 B X hB hX (by omega)
    (fun j s hs => iqsTrace_inr hc j s hs) (iqsGridPoint hpt) x y i) u v

/-- **The entries of the matrices of line 8 passed to the finder**, for coefficients that are natural numbers at most
`s₁`: fractions over `eB` with numerators at most `cycMulFactor d · iqsEv2Bound … · cycZetaBound d`. -/
theorem isFracLE_of_mem_iqsCalls2 {r₂ s₁ : ℕ} {v : Fin p → Fin d × Fin d → ℚ} {eB NB : ℕ}
    (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hv : ∀ i q, ∃ t : ℕ, t ≤ s₁ ∧ v i q = t)
    {M : Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ} (hM : M ∈ iqsCalls2 F B d r₂ v)
    (u : (m × Fin d) × Fin d.totient) (w : (n × Fin d) × Fin d.totient) :
    IsFracLE eB (cycMulFactor d * (iqsEv2Bound p d (r₂ * d + 1) s₁ r₂ NB * cycZetaBound d)) (M u w) := by
  obtain ⟨c, hc, hMc⟩ := List.mem_flatMap.1 hM
  obtain ⟨pt, hpt, rfl⟩ := List.mem_map.1 hMc
  exact isFracLE_blockRegRep (fun x y i => isFracLE_iqsEv2 B v hB hv (by omega)
    (fun j s hs => iqsTrace_inr hc j s hs) (iqsGridPoint hpt) x y i) u w

end Calls

section CallsTotal

variable (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}
  (B : Fin p → Matrix m n ℚ)

/-- **The finder calls of `roundUpRank F B d r X`** ([IQS17] Algorithm 1): those of line 5 (with `r₁ = (r − 1) d + 1`)
and of line 8 (with `r₂ = r d`, on the coefficients `iqsCoeffs1` returned by line 5); none for `d = 0`. -/
def roundUpRankCalls (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    List (Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ) :=
  if hd : d = 0 then [] else
    haveI : NeZero d := ⟨hd⟩
    iqsCalls1 F B d ((r - 1) * d + 1) X ++ iqsCalls2 F B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X)

/-- The bound `p d² ((r₁ + 1)(2 d r₁ + 1)² + (r d + 1)(r d² + 1)²)`, `r₁ = (r − 1) d + 1`, on the number of finder
calls of `roundUpRank`. -/
def roundUpCallCount (p d r : ℕ) : ℕ :=
  p * (d * d) * (((r - 1) * d + 1 + 1) * (((r - 1) * d + 1) * (2 * d) + 1) ^ 2 + (r * d + 1) * (r * d * d + 1) ^ 2)

/-- **Number of finder calls of `roundUpRank`**: at most `roundUpCallCount p d r`. -/
theorem length_roundUpRankCalls_le (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    (roundUpRankCalls F B d r X).length ≤ roundUpCallCount p d r := by
  by_cases hd : d = 0
  · rw [roundUpRankCalls, dite_eq_left hd]
    exact Nat.zero_le _
  · have : NeZero d := ⟨hd⟩
    rw [roundUpRankCalls, dite_eq_right hd, List.length_append]
    have h1 := length_iqsCalls1_le F B d ((r - 1) * d + 1) X
    have h2 := length_iqsCalls2_le F B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X)
    calc _ ≤ p * (d * d) * ((r - 1) * d + 1 + 1) * (((r - 1) * d + 1) * (2 * d) + 1) ^ 2 +
          p * (d * d) * (r * d + 1) * (r * d * d + 1) ^ 2 := Nat.add_le_add h1 h2
      _ = roundUpCallCount p d r := by rw [roundUpCallCount]; ring

/-- **Heights of the entries of the matrices on which `roundUpRank` calls the finder**: if `B` and `X` are fractions
over denominators `0 < e_B ≤ 2 ^ c_B`, `0 < e_X ≤ 2 ^ c_X` with numerators at most `2 ^ a_B`, `2 ^ a_X`, every entry
has height at most `2 ^ roundUpExp p d r a_B c_B a_X c_X`. -/
theorem ratHeightLE_of_mem_roundUpRankCalls {d r : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {eB NB eX NX aB cB aX cX : ℕ} (heB : 0 < eB) (heX : 0 < eX) (hB : ∀ i x y, IsFracLE eB NB (B i x y))
    (hX : ∀ i j k, IsFracLE eX NX (X i j k)) (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB) (hNX : NX ≤ 2 ^ aX)
    (heX' : eX ≤ 2 ^ cX) {M : Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ}
    (hM : M ∈ roundUpRankCalls F B d r X) (u : (m × Fin d) × Fin d.totient) (v : (n × Fin d) × Fin d.totient) :
    RatHeightLE (roundUpExp p d r aB cB aX cX) (M u v) := by
  by_cases hd : d = 0
  · rw [roundUpRankCalls, dite_eq_left hd] at hM
    exact absurd hM List.not_mem_nil
  have : NeZero d := ⟨hd⟩
  have hden : eX * eB ≤ 2 ^ roundUpExp p d r aB cB aX cX := by
    calc eX * eB ≤ 2 ^ cX * 2 ^ cB := Nat.mul_le_mul heX' heB'
      _ = 2 ^ (cX + cB) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by unfold roundUpExp; omega)
  rw [roundUpRankCalls, dite_eq_right hd, List.mem_append] at hM
  rcases hM with hM | hM
  · exact (isFracLE_of_mem_iqsCalls1 F B d hB hX hM u v).ratHeightLE (Nat.mul_pos heX heB)
      (iqsNum1_le cB hNB hNX heX') hden
  · have h := isFracLE_of_mem_iqsCalls2 F B d hB (iqsCoeffs1_nat F B d ((r - 1) * d + 1) X) hM u v
    refine h.ratHeightLE heB (iqsNum2_le cB aX cX (Nat.pos_of_ne_zero hd) hNB) ?_
    exact heB'.trans (Nat.pow_le_pow_right (by norm_num) (by unfold roundUpExp; omega))

/-- **Everything the Bareiss finder stores on the matrices of `roundUpRankCalls`** has bit length at most
`bareissBits (|m| d φ(d)) (|n| d φ(d)) (roundUpExp …)` (the entries and pivot determinants of every intermediate state,
the entries of the cleared table, the row multipliers; Track A's `bareissElimCols_size_le`). -/
theorem bareissElimCols_size_le_of_mem_roundUpRankCalls {d r : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {eB NB eX NX aB cB aX cX : ℕ} (heB : 0 < eB) (heX : 0 < eX) (hB : ∀ i x y, IsFracLE eB NB (B i x y))
    (hX : ∀ i j k, IsFracLE eX NX (X i j k)) (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB) (hNX : NX ≤ 2 ^ aX)
    (heX' : eX ≤ 2 ^ cX) {M : Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ}
    (hM : M ∈ roundUpRankCalls F B d r X) {k : ℕ} (hk : k ≤ FinEnum.card ((n × Fin d) × Fin d.totient)) :
    (∀ (i : Fin (FinEnum.card ((m × Fin d) × Fin d.totient))) (j : Fin (FinEnum.card ((n × Fin d) × Fin d.totient))),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i j).natAbs.size ≤
        bareissBits (FinEnum.card ((m × Fin d) × Fin d.totient)) (FinEnum.card ((n × Fin d) × Fin d.totient))
          (roundUpExp p d r aB cB aX cX)) ∧
      (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).pivotDet.natAbs.size ≤
        bareissBits (FinEnum.card ((m × Fin d) × Fin d.totient)) (FinEnum.card ((n × Fin d) × Fin d.totient))
          (roundUpExp p d r aB cB aX cX) ∧
      (∀ (i : Fin (FinEnum.card ((m × Fin d) × Fin d.totient))) (j : Fin (FinEnum.card ((n × Fin d) × Fin d.totient))),
        ((clearDenoms (MaxMinorFinder.bareissTable M)).toMatrix i j).natAbs.size ≤
          bareissBits (FinEnum.card ((m × Fin d) × Fin d.totient)) (FinEnum.card ((n × Fin d) × Fin d.totient))
            (roundUpExp p d r aB cB aX cX)) ∧
      ∀ i : Fin (FinEnum.card ((m × Fin d) × Fin d.totient)),
        (rowMultiplier (MaxMinorFinder.bareissTable M) i).size ≤
          bareissBits (FinEnum.card ((m × Fin d) × Fin d.totient)) (FinEnum.card ((n × Fin d) × Fin d.totient))
            (roundUpExp p d r aB cB aX cX) :=
  bareissElimCols_size_le M
    (fun i j => ratHeightLE_of_mem_roundUpRankCalls F B heB heX hB hX hNB heB' hNX heX' hM i j) hk

/-- A rank test only depends on the rank of the block regular representation. -/
theorem iqsRankTest_congr {F F' : MaxMinorFinder ℚ} {d : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [FinEnum m']
    [FinEnum n'] (s : ℕ) (b : Matrix m' n' (CycVec d)) (h : F.rk (blockRegRep b) = F'.rk (blockRegRep b)) :
    iqsRankTest F s b = iqsRankTest F' s b := by
  simp only [iqsRankTest, iqsTab_eq, h]

/-- **`roundUpRank` depends on the finder only through its ranks on `roundUpRankCalls`.** -/
theorem roundUpRank_congr {F F' : MaxMinorFinder ℚ} (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (h : ∀ M ∈ roundUpRankCalls F B d r X, F.rk M = F'.rk M) : roundUpRank F B d r X = roundUpRank F' B d r X := by
  by_cases hd : d = 0
  · rw [roundUpRank, roundUpRank, dite_eq_left hd, dite_eq_left hd]
  have : NeZero d := ⟨hd⟩
  rw [roundUpRankCalls, dite_eq_right hd] at h
  rw [roundUpRank, roundUpRank, dite_eq_right hd, dite_eq_right hd]
  have h1 : iqsRound1 F B d ((r - 1) * d + 1) X = iqsRound1 F' B d ((r - 1) * d + 1) X := by
    refine (dataReduce_congr_of_trace fun c hc => ?_).1
    refine List.any_congr_mem fun pt hpt => iqsRankTest_congr _ _ (h _ (List.mem_append_left _ ?_))
    exact List.mem_flatMap.2 ⟨c, hc, List.mem_map_of_mem hpt⟩
  have hv : iqsCoeffs1 F B d ((r - 1) * d + 1) X = iqsCoeffs1 F' B d ((r - 1) * d + 1) X := by
    simp only [iqsCoeffs1, h1]
  have h2 : iqsRound2 F B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X) =
      iqsRound2 F' B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X) := by
    refine (dataReduce_congr_of_trace fun c hc => ?_).1
    refine List.any_congr_mem fun pt hpt => iqsRankTest_congr _ _ (h _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.2 ⟨c, hc, List.mem_map_of_mem hpt⟩
  show (fun i => Matrix.of fun j k => iqsCodeVal (iqsRound2 F B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X)
      ((iqsIdx p d).symm (i, (j, k))))) = (fun i => Matrix.of fun j k => iqsCodeVal (iqsRound2 F' B d (r * d)
      (iqsCoeffs1 F' B d ((r - 1) * d + 1) X) ((iqsIdx p d).symm (i, (j, k)))))
  rw [h2, hv]

end CallsTotal

/-! ### The window procedure `iqsRegularize` -/

section Window

variable (F : MaxMinorFinder ℚ) {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (d r : ℕ)

/-- **The rounds of the window procedure**: the states `(aR, aC, X)` at the start of the rounds of
`iqsWindowLoop F B d r fuel aR aC X`, in order. -/
def iqsWindowStates : ℕ → (Fin m → Bool) → (Fin n → Bool) → (Fin p → Matrix (Fin d) (Fin d) ℚ) →
    List ((Fin m → Bool) × (Fin n → Bool) × (Fin p → Matrix (Fin d) (Fin d) ℚ))
  | 0, _, _, _ => []
  | fuel + 1, aR, aC, X =>
    (aR, aC, X) ::
      match iqsSizedMinor F (blowupMatrix (iqsMask aR aC B) (roundUpRank F (iqsMask aR aC B) d r X)) (r * d) with
      | none => []
      | some (I, J) =>
        match (List.finRange n).find? (iqsPartial J) with
        | some b => iqsWindowStates fuel aR (Function.update aC b false) (roundUpRank F (iqsMask aR aC B) d r X)
        | none =>
          match (List.finRange m).find? (iqsPartial I) with
          | some a => iqsWindowStates fuel (Function.update aR a false) aC (roundUpRank F (iqsMask aR aC B) d r X)
          | none => []

/-- **At most `fuel` rounds** (`m + n + 1` for `iqsRegularize`). -/
theorem length_iqsWindowStates_le : ∀ (fuel : ℕ) (aR : Fin m → Bool) (aC : Fin n → Bool)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ), (iqsWindowStates F B d r fuel aR aC X).length ≤ fuel
  | 0, _, _, _ => by rw [iqsWindowStates, List.length_nil]
  | fuel + 1, aR, aC, X => by
    rw [iqsWindowStates, List.length_cons, Nat.add_le_add_iff_right]
    split
    · exact Nat.zero_le _
    · split
      · exact length_iqsWindowStates_le fuel _ _ _
      · split
        · exact length_iqsWindowStates_le fuel _ _ _
        · exact Nat.zero_le _

/-- **The coefficients of the rounds**: those of the first round are the input; after it, they are natural numbers at
most `r d` (outputs of `roundUpRank`, `roundUpRank_entry`). -/
theorem iqsWindowStates_coeffs : ∀ (fuel : ℕ) (aR : Fin m → Bool) (aC : Fin n → Bool)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ), ∀ st ∈ iqsWindowStates F B d r fuel aR aC X,
      st.2.2 = X ∨ ∀ i j k, ∃ t : ℕ, t ≤ r * d ∧ st.2.2 i j k = t
  | 0, _, _, _ => by
    intro st hst
    rw [iqsWindowStates] at hst
    exact absurd hst List.not_mem_nil
  | fuel + 1, aR, aC, X => by
    intro st hst
    rw [iqsWindowStates, List.mem_cons] at hst
    rcases hst with rfl | hst
    · exact Or.inl rfl
    · right
      have hX' := roundUpRank_entry F (iqsMask aR aC B) d r X
      split at hst
      · exact absurd hst List.not_mem_nil
      · split at hst
        · rcases iqsWindowStates_coeffs fuel _ _ _ st hst with h | h
          · rw [h]
            exact hX'
          · exact h
        · split at hst
          · rcases iqsWindowStates_coeffs fuel _ _ _ st hst with h | h
            · rw [h]
              exact hX'
            · exact h
          · exact absurd hst List.not_mem_nil

/-- The blow-up matrix `Σᵢ (masked Bᵢ) ⊗ X'ᵢ` of a round (`X'` the output of `roundUpRank`), on which `iqsSizedMinor`
calls the finder. -/
def iqsRoundMatrix (st : (Fin m → Bool) × (Fin n → Bool) × (Fin p → Matrix (Fin d) (Fin d) ℚ)) :
    Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ :=
  blowupMatrix (iqsMask st.1 st.2.1 B) (roundUpRank F (iqsMask st.1 st.2.1 B) d r st.2.2)

/-- **The finder calls of the rank tests of `iqsRegularize`**: those of `roundUpRank` in every round. -/
def iqsRegularizeRankCalls (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    List (Matrix ((Fin m × Fin d) × Fin d.totient) ((Fin n × Fin d) × Fin d.totient) ℚ) :=
  (iqsWindowStates F B d r (m + n + 1) (fun _ => true) (fun _ => true) X).flatMap fun st =>
    roundUpRankCalls F (iqsMask st.1 st.2.1 B) d r st.2.2

/-- **The first finder calls of `iqsSizedMinor` in `iqsRegularize`**: on the blow-up matrix of every round. -/
def iqsRegularizeMinorCalls (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : List (Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) :=
  (iqsWindowStates F B d r (m + n + 1) (fun _ => true) (fun _ => true) X).map (iqsRoundMatrix F B d r)

/-- **The second finder calls of `iqsSizedMinor` in `iqsRegularize`**: on the blow-up matrix of a round restricted to
the first `r d` rows of its maximal minor, when there are that many. -/
def iqsRegularizeSubCalls (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : List (Matrix (Fin (r * d)) (Fin n × Fin d) ℚ) :=
  (iqsWindowStates F B d r (m + n + 1) (fun _ => true) (fun _ => true) X).flatMap fun st =>
    if h : r * d ≤ (F.find (iqsRoundMatrix F B d r st)).size then
      [(iqsRoundMatrix F B d r st).submatrix
        (fun t : Fin (r * d) => (F.find (iqsRoundMatrix F B d r st)).rows (Fin.castLE h t)) id]
    else []

/-- **Number of finder calls of `iqsRegularize`**: at most `(m + n + 1) · roundUpCallCount p d r` in the rank tests,
and at most `m + n + 1` of each of the two calls of `iqsSizedMinor`. -/
theorem length_iqsRegularizeCalls_le (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    (iqsRegularizeRankCalls F B d r X).length ≤ (m + n + 1) * roundUpCallCount p d r ∧
      (iqsRegularizeMinorCalls F B d r X).length ≤ m + n + 1 ∧
      (iqsRegularizeSubCalls F B d r X).length ≤ m + n + 1 := by
  have hs := length_iqsWindowStates_le F B d r (m + n + 1) (fun _ => true) (fun _ => true) X
  refine ⟨?_, ?_, ?_⟩
  · rw [iqsRegularizeRankCalls, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (roundUpCallCount p d r) ?_).trans ?_
    · intro x hx
      obtain ⟨st, -, rfl⟩ := List.mem_map.1 hx
      exact length_roundUpRankCalls_le F _ d r _
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hs
  · rw [iqsRegularizeMinorCalls, List.length_map]
    exact hs
  · rw [iqsRegularizeSubCalls, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ 1 ?_).trans ?_
    · intro x hx
      obtain ⟨st, -, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> simp
    · rw [List.length_map, smul_eq_mul, mul_one]
      exact hs

/-- In total, `iqsRegularize` calls the finder at most `(m + n + 1)(roundUpCallCount p d r + 2)` times. -/
theorem length_iqsRegularizeCalls_add_le (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    (iqsRegularizeRankCalls F B d r X).length + (iqsRegularizeMinorCalls F B d r X).length +
      (iqsRegularizeSubCalls F B d r X).length ≤ (m + n + 1) * (roundUpCallCount p d r + 2) := by
  obtain ⟨h1, h2, h3⟩ := length_iqsRegularizeCalls_le F B d r X
  calc _ ≤ (m + n + 1) * roundUpCallCount p d r + (m + n + 1) + (m + n + 1) := by omega
    _ = (m + n + 1) * (roundUpCallCount p d r + 2) := by ring

/-- The exponent `roundUpExp p d r a_B c_B (a_X + s) c_X`, `s = size ((r + 1)(d + 1))`, of the heights of the entries
of the matrices on which `iqsRegularize` calls the finder (after the first round, the coefficients are natural numbers
at most `r d ≤ 2 ^ s`). -/
def iqsRegularizeExp (p d r aB cB aX cX : ℕ) : ℕ := roundUpExp p d r aB cB (aX + Nat.size ((r + 1) * (d + 1))) cX

omit F in
/-- Masking keeps the bounds of the family. -/
theorem isFracLE_iqsMask {eB NB : ℕ} (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (aR : Fin m → Bool)
    (aC : Fin n → Bool) (i : Fin p) (x : Fin m) (y : Fin n) : IsFracLE eB NB (iqsMask aR aC B i x y) := by
  simp only [iqsMask, Matrix.of_apply]
  split_ifs
  · exact hB i x y
  · exact isFracLE_zero

variable {B d r}
variable {eB NB eX NX aB cB aX cX : ℕ}

/-- **Heights of the entries of the matrices of the rank tests of `iqsRegularize`**: at most
`2 ^ iqsRegularizeExp …`. -/
theorem ratHeightLE_of_mem_iqsRegularizeRankCalls {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (heB : 0 < eB)
    (heX : 0 < eX) (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hX : ∀ i j k, IsFracLE eX NX (X i j k))
    (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB) (hNX : NX ≤ 2 ^ aX) (heX' : eX ≤ 2 ^ cX)
    {M : Matrix ((Fin m × Fin d) × Fin d.totient) ((Fin n × Fin d) × Fin d.totient) ℚ}
    (hM : M ∈ iqsRegularizeRankCalls F B d r X) (u : (Fin m × Fin d) × Fin d.totient)
    (v : (Fin n × Fin d) × Fin d.totient) : RatHeightLE (iqsRegularizeExp p d r aB cB aX cX) (M u v) := by
  obtain ⟨st, hst, hM⟩ := List.mem_flatMap.1 hM
  have hmask := isFracLE_iqsMask B hB st.1 st.2.1
  rcases iqsWindowStates_coeffs F B d r _ _ _ X st hst with h | h
  · rw [h] at hM
    exact (ratHeightLE_of_mem_roundUpRankCalls F (iqsMask st.1 st.2.1 B) heB heX hmask hX hNB heB' hNX heX' hM u
      v).mono (roundUpExp_mono (Nat.le_add_right _ _) le_rfl)
  · have hX1 : ∀ i j k, IsFracLE 1 (r * d) (st.2.2 i j k) := fun i j k => by
      obtain ⟨t, ht, he⟩ := h i j k
      rw [he]
      exact isFracLE_natCast ht
    exact (ratHeightLE_of_mem_roundUpRankCalls F (iqsMask st.1 st.2.1 B) heB Nat.one_pos hmask hX1 hNB heB'
      (roundUp_params_le d r).2.1 (by norm_num : 1 ≤ 2 ^ 0) hM u v).mono
      (roundUpExp_mono (Nat.le_add_left _ _) (Nat.zero_le _))

/-- The entries of the blow-up matrix of a round: fractions over `eB` with numerators at most `p NB r d`. -/
theorem isFracLE_iqsRoundMatrix (hB : ∀ i x y, IsFracLE eB NB (B i x y))
    (st : (Fin m → Bool) × (Fin n → Bool) × (Fin p → Matrix (Fin d) (Fin d) ℚ)) (x : Fin m × Fin d)
    (y : Fin n × Fin d) : IsFracLE eB (p * (NB * (r * d))) (iqsRoundMatrix F B d r st x y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  rw [iqsRoundMatrix, blowupMatrix_apply_eq_sum]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin p)), IsFracLE eB (NB * (r * d))
      (iqsMask st.1 st.2.1 B i a a' * roundUpRank F (iqsMask st.1 st.2.1 B) d r st.2.2 i b b') := by
    intro i _
    obtain ⟨t, ht, he⟩ := roundUpRank_entry F (iqsMask st.1 st.2.1 B) d r st.2.2 i b b'
    rw [he]
    have h := (isFracLE_iqsMask B hB st.1 st.2.1 i a a').mul (isFracLE_natCast ht)
    rwa [mul_one] at h
  have h := IsFracLE.sum_const Finset.univ hterm
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The heights of the entries of the blow-up matrix of a round are at most `2 ^ iqsRegularizeExp …`. -/
theorem ratHeightLE_iqsRoundMatrix (heB : 0 < eB) (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hNB : NB ≤ 2 ^ aB)
    (heB' : eB ≤ 2 ^ cB) (st : (Fin m → Bool) × (Fin n → Bool) × (Fin p → Matrix (Fin d) (Fin d) ℚ))
    (x : Fin m × Fin d) (y : Fin n × Fin d) :
    RatHeightLE (iqsRegularizeExp p d r aB cB aX cX) (iqsRoundMatrix F B d r st x y) := by
  refine (isFracLE_iqsRoundMatrix F hB st x y).ratHeightLE heB ?_ ?_
  · have hp : p ≤ 2 ^ Nat.size p := (Nat.lt_size_self p).le
    have hrd := (roundUp_params_le d r).2.1
    calc p * (NB * (r * d)) ≤ 2 ^ Nat.size p * (2 ^ aB * 2 ^ Nat.size ((r + 1) * (d + 1))) :=
          Nat.mul_le_mul hp (Nat.mul_le_mul hNB hrd)
      _ = 2 ^ (Nat.size p + aB + Nat.size ((r + 1) * (d + 1))) := by simp only [← pow_add, add_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by unfold iqsRegularizeExp roundUpExp; omega)
  · exact heB'.trans (Nat.pow_le_pow_right (by norm_num) (by unfold iqsRegularizeExp roundUpExp; omega))

/-- **Heights of the entries of the blow-up matrices of `iqsRegularize`** (first calls of `iqsSizedMinor`). -/
theorem ratHeightLE_of_mem_iqsRegularizeMinorCalls {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (heB : 0 < eB)
    (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB)
    {M : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ} (hM : M ∈ iqsRegularizeMinorCalls F B d r X) (u : Fin m × Fin d)
    (v : Fin n × Fin d) : RatHeightLE (iqsRegularizeExp p d r aB cB aX cX) (M u v) := by
  obtain ⟨st, -, rfl⟩ := List.mem_map.1 hM
  exact ratHeightLE_iqsRoundMatrix F heB hB hNB heB' st u v

/-- **Heights of the entries of the restricted matrices of `iqsRegularize`** (second calls of `iqsSizedMinor`). -/
theorem ratHeightLE_of_mem_iqsRegularizeSubCalls {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (heB : 0 < eB)
    (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB)
    {M : Matrix (Fin (r * d)) (Fin n × Fin d) ℚ} (hM : M ∈ iqsRegularizeSubCalls F B d r X) (u : Fin (r * d))
    (v : Fin n × Fin d) : RatHeightLE (iqsRegularizeExp p d r aB cB aX cX) (M u v) := by
  obtain ⟨st, -, hM⟩ := List.mem_flatMap.1 hM
  split_ifs at hM with h
  · rw [List.mem_singleton] at hM
    subst hM
    rw [Matrix.submatrix_apply]
    exact ratHeightLE_iqsRoundMatrix F heB hB hNB heB' st _ v
  · exact absurd hM List.not_mem_nil

/-- **Everything the Bareiss finder stores in the rank tests of `iqsRegularize`** (on `(m d φ(d)) × (n d φ(d))`
matrices) has bit length at most `bareissBits (m d φ(d)) (n d φ(d)) (iqsRegularizeExp …)`. -/
theorem bareissElimCols_size_le_of_mem_iqsRegularizeRankCalls {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (heB : 0 < eB) (heX : 0 < eX) (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hX : ∀ i j k, IsFracLE eX NX (X i j k))
    (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB) (hNX : NX ≤ 2 ^ aX) (heX' : eX ≤ 2 ^ cX)
    {M : Matrix ((Fin m × Fin d) × Fin d.totient) ((Fin n × Fin d) × Fin d.totient) ℚ}
    (hM : M ∈ iqsRegularizeRankCalls F B d r X) {k : ℕ} (hk : k ≤ n * d * d.totient) :
    (∀ (i : Fin (m * d * d.totient)) (j : Fin (n * d * d.totient)),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i j).natAbs.size ≤
        bareissBits (m * d * d.totient) (n * d * d.totient) (iqsRegularizeExp p d r aB cB aX cX)) ∧
      (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).pivotDet.natAbs.size ≤
        bareissBits (m * d * d.totient) (n * d * d.totient) (iqsRegularizeExp p d r aB cB aX cX) := by
  obtain ⟨h1, h2, -, -⟩ := bareissElimCols_size_le M
    (fun i j => ratHeightLE_of_mem_iqsRegularizeRankCalls F heB heX hB hX hNB heB' hNX heX' hM i j) (k := k)
    (by rw [finEnum_card_fin_prod_prod]; exact hk)
  rw [finEnum_card_fin_prod_prod, finEnum_card_fin_prod_prod] at h1 h2
  exact ⟨h1, h2⟩

/-- **Everything the Bareiss finder stores on the blow-up matrices of `iqsRegularize`** (`(m d) × (n d)`) has bit
length at most `bareissBits (m d) (n d) (iqsRegularizeExp …)`. -/
theorem bareissElimCols_size_le_of_mem_iqsRegularizeMinorCalls {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (heB : 0 < eB) (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB)
    {M : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ} (hM : M ∈ iqsRegularizeMinorCalls F B d r X) {k : ℕ}
    (hk : k ≤ n * d) :
    (∀ (i : Fin (m * d)) (j : Fin (n * d)),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i j).natAbs.size ≤
        bareissBits (m * d) (n * d) (iqsRegularizeExp p d r aB cB aX cX)) ∧
      (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).pivotDet.natAbs.size ≤
        bareissBits (m * d) (n * d) (iqsRegularizeExp p d r aB cB aX cX) := by
  obtain ⟨h1, h2, -, -⟩ := bareissElimCols_size_le M
    (fun i j => ratHeightLE_of_mem_iqsRegularizeMinorCalls (aX := aX) (cX := cX) F heB hB hNB heB' hM i j) (k := k)
    (by rw [finEnum_card_fin_prod]; exact hk)
  rw [finEnum_card_fin_prod, finEnum_card_fin_prod] at h1 h2
  exact ⟨h1, h2⟩

/-- **Everything the Bareiss finder stores on the restricted matrices of `iqsRegularize`** (`(r d) × (n d)`) has bit
length at most `bareissBits (r d) (n d) (iqsRegularizeExp …)`. -/
theorem bareissElimCols_size_le_of_mem_iqsRegularizeSubCalls {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (heB : 0 < eB) (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB)
    {M : Matrix (Fin (r * d)) (Fin n × Fin d) ℚ} (hM : M ∈ iqsRegularizeSubCalls F B d r X) {k : ℕ}
    (hk : k ≤ n * d) :
    (∀ (i : Fin (r * d)) (j : Fin (n * d)),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i j).natAbs.size ≤
        bareissBits (r * d) (n * d) (iqsRegularizeExp p d r aB cB aX cX)) ∧
      (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).pivotDet.natAbs.size ≤
        bareissBits (r * d) (n * d) (iqsRegularizeExp p d r aB cB aX cX) := by
  have hcard : FinEnum.card (Fin (r * d)) = r * d := by rw [FinEnum.card_eq_fintypeCard, Fintype.card_fin]
  obtain ⟨h1, h2, -, -⟩ := bareissElimCols_size_le M
    (fun i j => ratHeightLE_of_mem_iqsRegularizeSubCalls (aX := aX) (cX := cX) F heB hB hNB heB' hM i j) (k := k)
    (by rw [finEnum_card_fin_prod]; exact hk)
  rw [hcard, finEnum_card_fin_prod] at h1 h2
  exact ⟨h1, h2⟩

/-- `iqsSizedMinor F M s` with the maximal minor `D` of `M` as a parameter (`iqsSizedMinor_eq_of`). -/
def iqsSizedMinorOf (F : MaxMinorFinder ℚ) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    (M : Matrix α β ℚ) (s : ℕ) (D : MinorData α β) : Option ((Fin s → α) × (Fin s → β)) :=
  if h : s ≤ D.size then
    if h' : (F.find (M.submatrix (fun t : Fin s => D.rows (Fin.castLE h t)) id)).size = s then
      some ((fun t : Fin s => D.rows (Fin.castLE h t)) ∘
          (F.find (M.submatrix (fun t : Fin s => D.rows (Fin.castLE h t)) id)).rows ∘ Fin.cast h'.symm,
        (F.find (M.submatrix (fun t : Fin s => D.rows (Fin.castLE h t)) id)).cols ∘ Fin.cast h'.symm)
    else none
  else none

/-- `iqsSizedMinor` is `iqsSizedMinorOf` at the maximal minor found by the finder. -/
theorem iqsSizedMinor_eq_of (F : MaxMinorFinder ℚ) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    (M : Matrix α β ℚ) (s : ℕ) : iqsSizedMinor F M s = iqsSizedMinorOf F M s (F.find M) := rfl

/-- `iqsSizedMinorOf` depends on the finder only through its minors on the restriction of the matrix to the first `s`
rows of `D`. -/
theorem iqsSizedMinorOf_congr {F F' : MaxMinorFinder ℚ} {α β : Type} [Fintype α] [Fintype β] [FinEnum α]
    [FinEnum β] (M : Matrix α β ℚ) (s : ℕ) (D : MinorData α β)
    (h2 : ∀ h : s ≤ D.size, F.find (M.submatrix (fun t : Fin s => D.rows (Fin.castLE h t)) id) =
      F'.find (M.submatrix (fun t : Fin s => D.rows (Fin.castLE h t)) id)) :
    iqsSizedMinorOf F M s D = iqsSizedMinorOf F' M s D := by
  unfold iqsSizedMinorOf
  by_cases h : s ≤ D.size
  · rw [dite_eq_left h, dite_eq_left h]
    exact congrArg (fun E : MinorData (Fin s) β => if h' : E.size = s then
      some ((fun t : Fin s => D.rows (Fin.castLE h t)) ∘ E.rows ∘ Fin.cast h'.symm, E.cols ∘ Fin.cast h'.symm)
      else none) (h2 h)
  · rw [dite_eq_right h, dite_eq_right h]

/-- `iqsSizedMinor` depends on the finder only through its minors on the matrix and on the restriction of the matrix
to the first `s` rows of its maximal minor. -/
theorem iqsSizedMinor_congr {F F' : MaxMinorFinder ℚ} {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    (M : Matrix α β ℚ) (s : ℕ) (h1 : F.find M = F'.find M)
    (h2 : ∀ h : s ≤ (F.find M).size, F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id) =
      F'.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)) :
    iqsSizedMinor F M s = iqsSizedMinor F' M s := by
  rw [iqsSizedMinor_eq_of, iqsSizedMinor_eq_of, ← h1]
  exact iqsSizedMinorOf_congr M s (F.find M) h2

/-- The finders agree on the calls of the round of the state `st`. -/
def IqsRoundAgree (F F' : MaxMinorFinder ℚ)
    (st : (Fin m → Bool) × (Fin n → Bool) × (Fin p → Matrix (Fin d) (Fin d) ℚ)) : Prop :=
  (∀ M ∈ roundUpRankCalls F (iqsMask st.1 st.2.1 B) d r st.2.2, F.rk M = F'.rk M) ∧
    F.find (iqsRoundMatrix F B d r st) = F'.find (iqsRoundMatrix F B d r st) ∧
    ∀ h : r * d ≤ (F.find (iqsRoundMatrix F B d r st)).size,
      F.find ((iqsRoundMatrix F B d r st).submatrix
        (fun t : Fin (r * d) => (F.find (iqsRoundMatrix F B d r st)).rows (Fin.castLE h t)) id) =
      F'.find ((iqsRoundMatrix F B d r st).submatrix
        (fun t : Fin (r * d) => (F.find (iqsRoundMatrix F B d r st)).rows (Fin.castLE h t)) id)

variable (B d r) in
/-- The window loop depends on the finder only through its calls in the rounds it runs. -/
theorem iqsWindowLoop_congr {F F' : MaxMinorFinder ℚ} : ∀ (fuel : ℕ) (aR : Fin m → Bool) (aC : Fin n → Bool)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ),
    (∀ st ∈ iqsWindowStates F B d r fuel aR aC X, IqsRoundAgree (B := B) (d := d) (r := r) F F' st) →
      iqsWindowLoop F B d r fuel aR aC X = iqsWindowLoop F' B d r fuel aR aC X
  | 0, _, _, _, _ => rfl
  | fuel + 1, aR, aC, X, h => by
    obtain ⟨h1, h2, h3⟩ := h (aR, aC, X) (by rw [iqsWindowStates]; exact List.mem_cons_self)
    have hX' := roundUpRank_congr (iqsMask aR aC B) d r X h1
    have hS := iqsSizedMinor_congr (blowupMatrix (iqsMask aR aC B) (roundUpRank F (iqsMask aR aC B) d r X))
      (r * d) h2 h3
    rw [iqsWindowLoop, iqsWindowLoop, ← hX', ← hS]
    rcases hm : iqsSizedMinor F (blowupMatrix (iqsMask aR aC B) (roundUpRank F (iqsMask aR aC B) d r X)) (r * d)
      with _ | ⟨I, J⟩
    · rfl
    · dsimp only
      rcases hb : (List.finRange n).find? (iqsPartial J) with _ | b
      · dsimp only
        rcases ha : (List.finRange m).find? (iqsPartial I) with _ | a
        · rfl
        · dsimp only
          refine iqsWindowLoop_congr fuel _ _ _ fun st hst => h st ?_
          rw [iqsWindowStates, hm]
          dsimp only
          rw [hb]
          dsimp only
          rw [ha]
          exact List.mem_cons_of_mem _ hst
      · dsimp only
        refine iqsWindowLoop_congr fuel _ _ _ fun st hst => h st ?_
        rw [iqsWindowStates, hm]
        dsimp only
        rw [hb]
        exact List.mem_cons_of_mem _ hst

variable (B d r) in
/-- **`iqsRegularize` depends on the finder only through its ranks on `iqsRegularizeRankCalls` and its minors on
`iqsRegularizeMinorCalls` and `iqsRegularizeSubCalls`.** -/
theorem iqsRegularize_congr {F F' : MaxMinorFinder ℚ} (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (hrk : ∀ M ∈ iqsRegularizeRankCalls F B d r X, F.rk M = F'.rk M)
    (hmin : ∀ M ∈ iqsRegularizeMinorCalls F B d r X, F.find M = F'.find M)
    (hsub : ∀ M ∈ iqsRegularizeSubCalls F B d r X, F.find M = F'.find M) :
    iqsRegularize F B d r X = iqsRegularize F' B d r X := by
  refine iqsWindowLoop_congr B d r _ _ _ X fun st hst => ⟨fun M hM => hrk M (List.mem_flatMap.2 ⟨st, hst, hM⟩),
    hmin _ (List.mem_map_of_mem hst), fun h => hsub _ (List.mem_flatMap.2 ⟨st, hst, ?_⟩)⟩
  rw [dite_eq_left h]
  exact List.mem_singleton_self _

end Window

/-! ### Summary in the word-RAM size measure -/

section Summary

open WordRAM

/-- Entries of bit size at most `h` have a common denominator: from `ratBits` to fractions. -/
theorem exists_isFracLE_of_ratBits_le {ι : Type*} [Fintype ι] {v : ι → ℚ} {h : ℕ} (hv : ∀ i, ratBits (v i) ≤ h) :
    ∃ e, 0 < e ∧ e ≤ 2 ^ (Fintype.card ι * h) ∧ ∀ i, IsFracLE e (2 ^ ((Fintype.card ι + 1) * h)) (v i) :=
  exists_isFracLE_of_hasCommonDen (hasCommonDen_of_ratHeightLE fun i => ratHeightLE_of_ratBits_le (hv i))

/-- The exponent `iqsRegularizeExp p d r ((p m n + 1) h_B) (p m n h_B) ((p d² + 1) h_X) (p d² h_X)` for inputs whose
entries have bit size at most `h_B` and `h_X`; it is a polynomial in `p, m, n, d, h_B, h_X` and
`size ((r + 1)(d + 1))`. -/
def iqsRegularizeInputExp (p m n d r hB hX : ℕ) : ℕ :=
  iqsRegularizeExp p d r ((p * (m * n) + 1) * hB) (p * (m * n) * hB) ((p * (d * d) + 1) * hX) (p * (d * d) * hX)

/-- **The finder calls of `iqsRegularize` in the word-RAM size measure** ([IQS18] Lemma 4.1 over `ℚ`). If the entries
of `B` and `X` have bit size (`ratBits`) at most `h_B` and `h_X`, then `iqsRegularize F B d r X` calls the finder at
most `(m + n + 1)(roundUpCallCount p d r + 2)` times, on `(m d φ(d)) × (n d φ(d))` (`iqsRegularizeRankCalls`),
`(m d) × (n d)` (`iqsRegularizeMinorCalls`) and `(r d) × (n d)` (`iqsRegularizeSubCalls`) rational matrices whose
entries have bit size at most `2 e + 2`, `e = iqsRegularizeInputExp p m n d r h_B h_X`; it depends on the finder only
through these calls (`iqsRegularize_congr`). -/
theorem iqsRegularize_calls_ratBits_le (F : MaxMinorFinder ℚ) {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) {hB hX : ℕ} (hBb : ∀ i x y, ratBits (B i x y) ≤ hB)
    (hXb : ∀ i j k, ratBits (X i j k) ≤ hX) :
    (iqsRegularizeRankCalls F B d r X).length + (iqsRegularizeMinorCalls F B d r X).length +
        (iqsRegularizeSubCalls F B d r X).length ≤ (m + n + 1) * (roundUpCallCount p d r + 2) ∧
      (∀ M ∈ iqsRegularizeRankCalls F B d r X, ∀ u v,
        ratBits (M u v) ≤ 2 * iqsRegularizeInputExp p m n d r hB hX + 2) ∧
      (∀ M ∈ iqsRegularizeMinorCalls F B d r X, ∀ u v,
        ratBits (M u v) ≤ 2 * iqsRegularizeInputExp p m n d r hB hX + 2) ∧
      ∀ M ∈ iqsRegularizeSubCalls F B d r X, ∀ u v,
        ratBits (M u v) ≤ 2 * iqsRegularizeInputExp p m n d r hB hX + 2 := by
  obtain ⟨eB, heB, heB', hBf⟩ := exists_isFracLE_of_ratBits_le
    (v := fun t : Fin p × Fin m × Fin n => B t.1 t.2.1 t.2.2) fun t => hBb t.1 t.2.1 t.2.2
  obtain ⟨eX, heX, heX', hXf⟩ := exists_isFracLE_of_ratBits_le
    (v := fun t : Fin p × Fin d × Fin d => X t.1 t.2.1 t.2.2) fun t => hXb t.1 t.2.1 t.2.2
  simp only [Fintype.card_prod, Fintype.card_fin] at heB' hBf heX' hXf
  have hB' : ∀ i x y, IsFracLE eB (2 ^ ((p * (m * n) + 1) * hB)) (B i x y) := fun i x y => hBf (i, x, y)
  have hX' : ∀ i j k, IsFracLE eX (2 ^ ((p * (d * d) + 1) * hX)) (X i j k) := fun i j k => hXf (i, j, k)
  refine ⟨length_iqsRegularizeCalls_add_le F B d r X, fun M hM u v => ?_, fun M hM u v => ?_, fun M hM u v => ?_⟩
  · exact ratBits_le_of_ratHeightLE
      (ratHeightLE_of_mem_iqsRegularizeRankCalls F heB heX hB' hX' le_rfl heB' le_rfl heX' hM u v)
  · exact ratBits_le_of_ratHeightLE
      (ratHeightLE_of_mem_iqsRegularizeMinorCalls (aX := (p * (d * d) + 1) * hX) (cX := p * (d * d) * hX) F heB hB'
        le_rfl heB' hM u v)
  · exact ratBits_le_of_ratHeightLE
      (ratHeightLE_of_mem_iqsRegularizeSubCalls (aX := (p * (d * d) + 1) * hX) (cX := p * (d * d) * hX) F heB hB'
        le_rfl heB' hM u v)

end Summary

end ShortestVectorLIP.ShrunkSubspace
