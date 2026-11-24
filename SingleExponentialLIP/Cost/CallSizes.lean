import SingleExponentialLIP.WordRAM.CostMono
import SingleExponentialLIP.Cost.LDLHeights

/-!
# Polynomial sizes of the arguments of the cited [MV13] and [KB79] programs

The word-RAM routines of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors* charge each cited program at its actual call argument:

* `RelevantW` (Lemma 2, through the integer realization in the proof of Theorem 2) charges the
  Voronoi algorithm of [MV13] by `RelevantW.callBound CV G B = citedExpPolyBound CV.c |B|
  (intMatSize M)` for the integer realization `M = (gramRealize (gramOf G B)).M`;
* `HNFW` (Lemma 1, [KB79]) charges the square Hermite normal form by
  `HNFW.callBound C X = citedPolyBound C.c (intMatSize (X_P)ᵀ)` for the square pivot submatrix
  `X_P` of its argument `X` (`0` without a call). The arguments `X` are `[intRows L | I]` inside
  `SpanBasisW` (hence inside `ProjBasisW`, for `L = B.map (projAwayF G W)`, and in the second call
  of `SectionBasisW`, for the integer combinations of the kernel vectors), `[sectionRows G B W | I]`
  in the first call of `SectionBasisW`, and `[A | I]` inside `IntKernelW`.

The cost theorem (Theorem 3) needs these sizes in terms of uniform size parameters. This module
bounds them by explicit polynomials in the dimensions and the input heights (`ht ≤ H`,
`Cost/Heights.lean`), with explicit constants.

## Main results

All input entries have height at most `H`; `G` is an `n × n` Gram matrix.

* **[MV13]** (`intMatSize_gramRealize_gramOf_le`, `relevant_callBound_le`): for positive definite
  `G` and a linearly independent list `B` of at most `r` vectors,
  `intMatSize (gramRealize (gramOf G B)).M ≤ 1777 n⁴ r¹⁰ (H + 1)²`, hence
  `RelevantW.callBound CV G B ≤ citedExpPolyBound CV.c r (1777 n⁴ r¹⁰ (H + 1)²)` (through
  `RelevantW.callBound_le_of_le`). For any positive definite `Q : r × r` with entries of height at
  most `h`, `intMatSize (gramRealize Q).M ≤ r + 12 r⁴ (h + 1) + 108 r¹⁰ (h + 1)²`
  (`intMatSize_gramRealize_le`, from `N ≤ 12 r⁴ (h + 1)` columns and entries of height at most
  `9 r⁵ (h + 1)`, `Cost/Heights.lean`); the Gram matrix `gramOf G B` has heights at most
  `h = n² (3 H + 1) + 2`, and `h + 1 ≤ 4 n² (H + 1)` for `n ≥ 1` (`HQ_add_one_le`).
* **[KB79]**: the actual argument `(X_P)ᵀ` is no larger than `X` (`HNFW.intMatSize_call_le`), so
  a size bound `S` for `X` gives `HNFW.callBound C X ≤ citedPolyBound C.c S`
  (`hnf_callBound_le_of_le`). At the call sites:
  * `SpanBasisW` on a list `L` of at most `k` vectors of length `n`: `≤ 4 (n + k + 1)⁴ (H + 1)`
    (`spanBasis_callArg_le`, `spanBasis_callBound_le`);
  * `IntKernelW` on an integer `k × N` matrix: `≤ 3 (k + N + 1)² (H + 1)` (`intKernel_callArg_le`,
    `intKernel_callBound_le`);
  * `ProjBasisW G B W` and the first call of `SectionBasisW G B W`, for `|B| ≤ k` and `|W| ≤ r`:
    `≤ 136 (n + k + r + 1)¹² (H + 1)` (`projBasis_callArg_le`, `projBasis_callBound_le`,
    `sectionBasis_callArg₁_le`, `sectionBasis_callBound₁_le`);
  * the second call of `SectionBasisW G B W`: `≤ 168 (n + k + r + 1)¹⁶ (H + 1)`
    (`sectionBasis_callArg₂_le`, `sectionBasis_callBound₂_le`).
* The instruction and allocation bounds with the contract bounds at these polynomials:
  `relevant_time_le`, `relevant_alloc_le`, `spanBasis_time_le`, `spanBasis_alloc_le`,
  `intKernel_time_le`, `intKernel_alloc_le`, `projBasis_time_le`, `projBasis_alloc_le`,
  `sectionBasis_time_le`, `sectionBasis_alloc_le`.

## Implementation notes

The integer matrix `[famRows P | I]` of `k` vectors of length `n` with entries of height at most
`h` has entries of at most `(k n + 1) h + 1` bits (`natAbs_famRows_le`), so its size is at most
`augHtSize k n h = k + n + k n ((k n + 1) h + 1) + k + k² ≤ 4 (n + k + 1)⁴ (h + 1)`. The heights of
the projections, of the kernel vectors and of their combinations are those of
`WordRAM/Lattice/Sections.lean` (`projHt ≤ 33 s⁸ (H + 1)` and `comboHt + 1 ≤ 42 s¹² (H + 1)` for
`s = n + k + r + 1`: `projHt_le_pow`, `comboHt_add_one_le_pow`). The bounds are monotone in all
parameters, so uniform bounds on the dimensions and heights can be substituted.
-/

namespace SingleExponentialLIP.WordRAM

open Algorithm
open scoped Matrix

namespace CallSizes

/-! ### Bit lengths and sizes from heights -/

/-- **Bits from heights**: the bit length of an integer is at most its height,
`intBitSize z ≤ ht z`. -/
theorem intBitSize_le_ht (z : ℤ) : intBitSize z ≤ ht (z : ℚ) := by
  unfold intBitSize
  rw [ht_intCast]
  refine Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 ?_)
  rcases Nat.eq_zero_or_pos z.natAbs with h | h
  · rw [h, Nat.log_zero_right]
    norm_num
  · have h₁ := Nat.pow_log_le_self 2 h.ne'
    have h₂ := le_max_left z.natAbs 1
    omega

/-- An integer of absolute value at most `2 ^ e` has at most `e + 1` bits. -/
theorem intBitSize_le_of_natAbs_le {z : ℤ} {e : ℕ} (h : z.natAbs ≤ 2 ^ e) :
    intBitSize z ≤ e + 1 := by
  have h₂ := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by norm_num)] at h₂
  unfold intBitSize
  omega

/-- **The size of an integer matrix** whose entries have at most `b` bits:
`intMatSize A ≤ k + l + k (l b)`. -/
theorem intMatSize_le_of_intBitSize_le {k l b : ℕ} {A : Matrix (Fin k) (Fin l) ℤ}
    (hA : ∀ i j, intBitSize (A i j) ≤ b) : intMatSize A ≤ k + l + k * (l * b) := by
  unfold intMatSize
  have hrow : ∀ i, ∑ j, intBitSize (A i j) ≤ l * b := fun i =>
    (Finset.sum_le_sum fun j _ => hA i j).trans (by simp)
  have hall : ∑ i, ∑ j, intBitSize (A i j) ≤ k * (l * b) :=
    (Finset.sum_le_sum fun i _ => hrow i).trans (by simp)
  omega

/-! ### [MV13]: the integer realization of the Gram matrix -/

/-- **The size of the integer realization of a rational Gram matrix** (the realization in the
proof of Theorem 2): for positive definite `Q : Matrix (Fin r) (Fin r) ℚ` with entries of height at
most `h`, the realization `M` (`N ≤ 12 r⁴ (h + 1)` columns, entries of height at most
`9 r⁵ (h + 1)`) has `intMatSize M ≤ r + 12 r⁴ (h + 1) + 108 r¹⁰ (h + 1)²`. -/
theorem intMatSize_gramRealize_le {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {h : ℕ}
    (hh : ∀ i j, ht (Q i j) ≤ h) :
    intMatSize (gramRealize Q).M ≤ r + 12 * r ^ 4 * (h + 1) + 108 * r ^ 10 * (h + 1) ^ 2 := by
  have hN := gramRealize_N_le_poly hQ hh
  have hb : ∀ i j, intBitSize ((gramRealize Q).M i j) ≤ 9 * r ^ 5 * (h + 1) := fun i j =>
    (intBitSize_le_ht _).trans (ht_gramRealize_M_le_poly hQ hh i j)
  have hsz := intMatSize_le_of_intBitSize_le hb
  have h₁ : r * ((gramRealize Q).N * (9 * r ^ 5 * (h + 1))) ≤
      r * (12 * r ^ 4 * (h + 1) * (9 * r ^ 5 * (h + 1))) := by gcongr
  have h₂ : r * (12 * r ^ 4 * (h + 1) * (9 * r ^ 5 * (h + 1))) = 108 * r ^ 10 * (h + 1) ^ 2 := by
    ring
  omega

/-- The height bound `HQ n H = n² (3 H + 1) + 2` of the Gram matrix `gramOf G B`
(`RelevantW.ht_gramOf_le`) satisfies `HQ n H + 1 ≤ 4 n² (H + 1)` for `n ≥ 1`. -/
theorem HQ_add_one_le {n H : ℕ} (hn : 1 ≤ n) : RelevantW.HQ n H + 1 ≤ 4 * n ^ 2 * (H + 1) := by
  have h₁ : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have e₁ : RelevantW.HQ n H + 1 = 3 * (n ^ 2 * H) + n ^ 2 + 3 := by
    unfold RelevantW.HQ
    ring
  have e₂ : 4 * n ^ 2 * (H + 1) = 4 * (n ^ 2 * H) + 4 * n ^ 2 := by ring
  omega

/-- **The [MV13] call argument** (Lemma 2, through the realization of Theorem 2's proof): for a
positive definite `G : Matrix (Fin n) (Fin n) ℚ` and a linearly independent list `B` of at most `r`
vectors, all entries of height at most `H`, the integer realization `M` of `gramOf G B` has
`intMatSize M ≤ 1777 n⁴ r¹⁰ (H + 1)²`. -/
theorem intMatSize_gramRealize_gramOf_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {r H : ℕ} (hr : B.length ≤ r)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    intMatSize (gramRealize (gramOf G B)).M ≤ 1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2 := by
  refine (intMatSize_gramRealize_le (RelevantW.posDef_gramOf_of_posDef hG hB)
    (RelevantW.ht_gramOf_le hGH hBH)).trans ?_
  have hLn : B.length ≤ n := RelevantW.length_le_of_linearIndependent hB
  generalize B.length = L at hr hLn ⊢
  rcases Nat.eq_zero_or_pos L with h0 | hL0
  · subst h0
    simp
  have hn : 1 ≤ n := Nat.lt_of_lt_of_le hL0 hLn
  have hX := HQ_add_one_le (H := H) hn
  generalize RelevantW.HQ n H + 1 = X at hX ⊢
  have hH : 0 < H + 1 := Nat.succ_pos H
  have h₁ : L ≤ L ^ 10 * n ^ 4 * (H + 1) ^ 2 :=
    (Nat.le_self_pow (by norm_num) L).trans ((Nat.le_mul_of_pos_right _ (pow_pos hn 4)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hH 2)))
  have h₂ : 12 * L ^ 4 * X ≤ 48 * (L ^ 10 * n ^ 4 * (H + 1) ^ 2) := by
    calc 12 * L ^ 4 * X ≤ 12 * L ^ 4 * (4 * n ^ 2 * (H + 1)) := Nat.mul_le_mul_left _ hX
      _ = 48 * (L ^ 4 * n ^ 2 * (H + 1)) := by ring
      _ ≤ 48 * (L ^ 10 * n ^ 4 * (H + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_right hL0 (by norm_num)) (Nat.pow_le_pow_right hn (by norm_num)))
          (Nat.le_self_pow (by norm_num) _))
  have h₃ : 108 * L ^ 10 * X ^ 2 ≤ 1728 * (L ^ 10 * n ^ 4 * (H + 1) ^ 2) := by
    calc 108 * L ^ 10 * X ^ 2 ≤ 108 * L ^ 10 * (4 * n ^ 2 * (H + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX 2)
      _ = 1728 * (L ^ 10 * n ^ 4 * (H + 1) ^ 2) := by ring
  have h₄ : L ^ 10 * n ^ 4 * (H + 1) ^ 2 ≤ r ^ 10 * n ^ 4 * (H + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 10))
  have e : 1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2 = 1777 * (r ^ 10 * n ^ 4 * (H + 1) ^ 2) := by ring
  omega

/-- **The [MV13] contract bound of `RelevantW` at uniform sizes** (Lemma 2): for a positive
definite `G : Matrix (Fin n) (Fin n) ℚ` and a linearly independent list `B` of at most `r` vectors,
all entries of height at most `H`,
`RelevantW.callBound CV G B ≤ citedExpPolyBound CV.c r (1777 n⁴ r¹⁰ (H + 1)²)`. -/
theorem relevant_callBound_le {VO : VoronoiOracle} (CV : VoronoiCode VO) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {r H : ℕ} (hr : B.length ≤ r)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    RelevantW.callBound CV G B ≤ citedExpPolyBound CV.c r (1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2) :=
  RelevantW.callBound_le_of_le CV hr (intMatSize_gramRealize_gramOf_le hG hB hr hGH hBH)

/-- `relevant_callBound_le` with the height hypothesis `sideH G B ≤ H` of the lattice-step
transitions (`WordRAM/Machine/LatticeCo.lean`). -/
theorem relevant_callBound_le_of_sideH {VO : VoronoiOracle} (CV : VoronoiCode VO) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {r H : ℕ} (hr : B.length ≤ r)
    (hH : LatticeCoW.sideH G B ≤ H) :
    RelevantW.callBound CV G B ≤
      citedExpPolyBound CV.c r (1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2) := by
  rw [LatticeCoW.sideH_eq_htCall, htCall_le_iff] at hH
  exact relevant_callBound_le CV hG hB hr hH.1 hH.2

/-- **The instruction bound of `RelevantW` at uniform sizes**: `RelevantW.time_le_bound` with the
[MV13] contract bound at `1777 n⁴ r¹⁰ (H + 1)²`. -/
theorem relevant_time_le {VO : VoronoiOracle} (CV : VoronoiCode VO) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {r H : ℕ} (hr : B.length ≤ r)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    RelevantW.time CV G B H ≤ citedExpPolyBound CV.c r (1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2) +
      RelevantW.polyTime n B.length (GramRealizeW.NB B.length (RelevantW.HQ n H))
        (2 * (2 ^ B.length - 1)) H := by
  have h₁ := RelevantW.time_le_bound CV hG hB hGH hBH
  have h₂ := relevant_callBound_le CV hG hB hr hGH hBH
  omega

/-- **The allocation of `RelevantW` at uniform sizes**. -/
theorem relevant_alloc_le {VO : VoronoiOracle} (CV : VoronoiCode VO) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {r H : ℕ} (hr : B.length ≤ r)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    RelevantW.alloc CV G B H ≤ citedExpPolyBound CV.c r (1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2) +
      RelevantW.polyAlloc n B.length (GramRealizeW.NB B.length (RelevantW.HQ n H))
        (2 * (2 ^ B.length - 1)) H := by
  have h₁ := RelevantW.alloc_le_bound CV hG hB hGH hBH
  have h₂ := relevant_callBound_le CV hG hB hr hGH hBH
  omega

/-! ### [KB79]: the arguments of the square normal form -/

/-- The size bound `k + n + k n ((k n + 1) h + 1) + k + k²` of `[famRows P | I]` for `k` vectors of
length `n` with entries of height at most `h`. -/
def augHtSize (k n h : ℕ) : ℕ := k + n + k * (n * ((k * n + 1) * h + 1)) + k + k * k

/-- `augHtSize` is monotone in all its arguments. -/
@[gcongr]
theorem augHtSize_mono {k k' n n' h h' : ℕ} (hk : k ≤ k') (hn : n ≤ n') (hh : h ≤ h') :
    augHtSize k n h ≤ augHtSize k' n' h' := by
  unfold augHtSize
  gcongr

/-- **Closed form of `augHtSize`**: `augHtSize k n h ≤ 4 (n + k + 1)⁴ (h + 1)`. -/
theorem augHtSize_le_poly (k n h : ℕ) : augHtSize k n h ≤ 4 * (n + k + 1) ^ 4 * (h + 1) := by
  unfold augHtSize
  obtain ⟨s, hs⟩ : ∃ s, n + k + 1 = s := ⟨_, rfl⟩
  rw [hs]
  have hk : k ≤ s := by omega
  have hn : n ≤ s := by omega
  have h₁ : 1 ≤ s := by omega
  have a₁ : k * (n * ((k * n + 1) * h + 1)) ≤ s * (s * ((s * s + 1) * h + 1)) :=
    Nat.mul_le_mul hk (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul hk hn) 1)) 1))
  have e₁ : s * (s * ((s * s + 1) * h + 1)) = s ^ 4 * h + s ^ 2 * h + s ^ 2 := by ring
  have a₂ : k * k ≤ s ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hk hk
  have a₃ : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have a₄ : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h₁ (by norm_num)
  have a₅ : s ^ 2 * h ≤ s ^ 4 * h := Nat.mul_le_mul_right _ a₄
  have e₂ : 4 * s ^ 4 * (h + 1) = 4 * (s ^ 4 * h) + 4 * s ^ 4 := by ring
  omega

/-- **The size of `[famRows P | I]`** for `k` vectors of length `n` with entries of height at most
`h`: the cleared entries are at most `2^((k n + 1) h)` (`natAbs_famRows_le`), so
`intMatSize [famRows P | I] ≤ augHtSize k n h`. -/
theorem intMatSize_augmentId_famRows_le_ht {k n h : ℕ} {P : Fin k → Vec n}
    (hP : ∀ i j, ht (P i j) ≤ h) : intMatSize (augmentId (famRows P)) ≤ augHtSize k n h := by
  rw [SectionsW.intMatSize_augmentId]
  have hb : ∀ i j, intBitSize (famRows P i j) ≤ (k * n + 1) * h + 1 := fun i j =>
    intBitSize_le_of_natAbs_le (natAbs_famRows_le hP i j)
  have := intMatSize_le_of_intBitSize_le hb
  unfold augHtSize
  omega

/-- **The size of `[intRows L | I]`** for at most `k` vectors of length `n` with entries of height
at most `H`: `intMatSize [intRows L | I] ≤ 4 (n + k + 1)⁴ (H + 1)`. -/
theorem intMatSize_augmentId_intRows_le_poly {n k H : ℕ} {L : List (Vec n)} (hk : L.length ≤ k)
    (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ H) :
    intMatSize (augmentId (intRows L)) ≤ 4 * (n + k + 1) ^ 4 * (H + 1) := by
  have h₁ : intMatSize (augmentId (intRows L)) ≤ augHtSize L.length n H :=
    intMatSize_augmentId_famRows_le_ht (P := L.get) fun i j => hL _ (List.get_mem L i) j
  refine h₁.trans ((augHtSize_le_poly _ _ _).trans ?_)
  have hs : n + L.length + 1 ≤ n + k + 1 := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4))

/-- **The size of `[A | I]`** for an integer `k × N` matrix `A` with entries of height at most `H`:
`intMatSize [A | I] = intMatSize A + k + k² ≤ 3 (k + N + 1)² (H + 1)`. -/
theorem intMatSize_augmentId_le_poly {k N H : ℕ} {A : Matrix (Fin k) (Fin N) ℤ}
    (hA : ∀ i j, ht (A i j : ℚ) ≤ H) :
    intMatSize (augmentId A) ≤ 3 * (k + N + 1) ^ 2 * (H + 1) := by
  rw [SectionsW.intMatSize_augmentId]
  have h₁ := intMatSize_le_of_intBitSize_le fun i j => (intBitSize_le_ht (A i j)).trans (hA i j)
  obtain ⟨s, hs⟩ : ∃ s, k + N + 1 = s := ⟨_, rfl⟩
  rw [hs]
  have hks : k ≤ s := by omega
  have hNs : N ≤ s := by omega
  have a₁ : k * (N * H) ≤ s * (s * H) := Nat.mul_le_mul hks (Nat.mul_le_mul_right _ hNs)
  have a₂ : k * k ≤ s * s := Nat.mul_le_mul hks hks
  have a₃ : s ≤ s * s := Nat.le_mul_self s
  have e₁ : 3 * s ^ 2 * (H + 1) = 3 * (s * (s * H)) + 3 * (s * s) := by ring
  omega

/-- `projHt n k' r' H ≤ 33 s⁸ (H + 1)` for `k' ≤ k`, `r' ≤ r` and `s = n + k + r + 1` (the height
bound `33 m⁴ (H + 1)` of the projections, `m = n² + k' n + r' n ≤ s²`). -/
theorem projHt_le_pow {n k r k' r' H : ℕ} (hk : k' ≤ k) (hr : r' ≤ r) :
    SectionsW.projHt n k' r' H ≤ 33 * ((n + k + r + 1) ^ 8 * (H + 1)) := by
  have hE : SectionsW.entryBound n k' r' ≤ (n + k + r + 1) ^ 2 := by
    unfold SectionsW.entryBound
    have e : n * n + k' * n + r' * n = (n + k' + r') * n := by ring
    rw [e, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold SectionsW.projHt
  generalize n + k + r + 1 = s at hE ⊢
  calc 33 * SectionsW.entryBound n k' r' ^ 4 * (H + 1)
      ≤ 33 * (s ^ 2) ^ 4 * (H + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 4))
    _ = 33 * (s ^ 8 * (H + 1)) := by ring

/-- `comboHt n k' r' H + 1 ≤ 42 s¹² (H + 1)` for `k' ≤ k`, `r' ≤ r` and `s = n + k + r + 1` (the
height bound of the integer combinations of `B` by the kernel vectors in `SectionBasisW`, through
`rowsHt` and `kerHt`). -/
theorem comboHt_add_one_le_pow {n k r k' r' H : ℕ} (hk : k' ≤ k) (hr : r' ≤ r) :
    SectionsW.comboHt n k' r' H + 1 ≤ 42 * ((n + k + r + 1) ^ 12 * (H + 1)) := by
  have hP := projHt_le_pow (n := n) (H := H) hk hr
  obtain ⟨s, hs⟩ : ∃ s, n + k + r + 1 = s := ⟨_, rfl⟩
  rw [hs] at hP ⊢
  have hks : k' ≤ s := by omega
  have h₁ : 1 ≤ s := by omega
  have hH : 0 < H + 1 := Nat.succ_pos H
  have hkn : k' * n + 1 ≤ s ^ 2 := by
    have e : (k' + 1) * (n + 1) = k' * n + k' + n + 1 := by ring
    have : (k' + 1) * (n + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    rw [sq]
    omega
  have hR : SectionsW.rowsHt n k' r' H ≤ 33 * (s ^ 10 * (H + 1)) + 2 := by
    unfold SectionsW.rowsHt
    have a : (k' * n + 1) * SectionsW.projHt n k' r' H ≤ s ^ 2 * (33 * (s ^ 8 * (H + 1))) :=
      Nat.mul_le_mul hkn hP
    have e : s ^ 2 * (33 * (s ^ 8 * (H + 1))) = 33 * (s ^ 10 * (H + 1)) := by ring
    omega
  have hK : SectionsW.kerHt n k' r' H ≤ s ^ 2 + 33 * (s ^ 11 * (H + 1)) + 2 * s + 2 := by
    unfold SectionsW.kerHt
    have a₁ : k' * k' ≤ s ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hks hks
    have a₂ : k' * SectionsW.rowsHt n k' r' H ≤ s * (33 * (s ^ 10 * (H + 1)) + 2) :=
      Nat.mul_le_mul hks hR
    have e : s * (33 * (s ^ 10 * (H + 1)) + 2) = 33 * (s ^ 11 * (H + 1)) + 2 * s := by ring
    omega
  unfold SectionsW.comboHt
  have a₃ : k' * (SectionsW.kerHt n k' r' H + H + 1) ≤
      s * (s ^ 2 + 33 * (s ^ 11 * (H + 1)) + 2 * s + 2 + H + 1) :=
    Nat.mul_le_mul hks (by omega)
  have e : s * (s ^ 2 + 33 * (s ^ 11 * (H + 1)) + 2 * s + 2 + H + 1) =
      s ^ 3 + 33 * (s ^ 12 * (H + 1)) + 2 * s ^ 2 + 2 * s + s * (H + 1) := by ring
  have hT : s ^ 12 ≤ s ^ 12 * (H + 1) := Nat.le_mul_of_pos_right _ hH
  have b₀ : 1 ≤ s ^ 12 := Nat.one_le_pow _ _ h₁
  have b₁ : s ^ 3 ≤ s ^ 12 := Nat.pow_le_pow_right h₁ (by norm_num)
  have b₂ : s ^ 2 ≤ s ^ 12 := Nat.pow_le_pow_right h₁ (by norm_num)
  have b₃ : s ≤ s ^ 12 := Nat.le_self_pow (by norm_num) s
  have b₄ : s * (H + 1) ≤ s ^ 12 * (H + 1) := Nat.mul_le_mul_right _ b₃
  omega

/-- The arithmetic of the projected calls: `4 (n + k' + 1)⁴ (projHt n k' r' H + 1) ≤
136 (n + k + r + 1)¹² (H + 1)` for `k' ≤ k`, `r' ≤ r`. -/
theorem projCall_le_pow {n k r k' r' H : ℕ} (hk : k' ≤ k) (hr : r' ≤ r) :
    4 * (n + k' + 1) ^ 4 * (SectionsW.projHt n k' r' H + 1) ≤
      136 * (n + k + r + 1) ^ 12 * (H + 1) := by
  have hP := projHt_le_pow (n := n) (H := H) hk hr
  have hs : n + k' + 1 ≤ n + k + r + 1 := by omega
  generalize n + k + r + 1 = s at hP hs ⊢
  have h₁ : 1 ≤ s ^ 8 * (H + 1) :=
    (Nat.one_le_pow _ _ (by omega)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos H))
  have hp : SectionsW.projHt n k' r' H + 1 ≤ 34 * (s ^ 8 * (H + 1)) := by omega
  calc 4 * (n + k' + 1) ^ 4 * (SectionsW.projHt n k' r' H + 1)
      ≤ 4 * s ^ 4 * (34 * (s ^ 8 * (H + 1))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)) hp
    _ = 136 * s ^ 12 * (H + 1) := by ring

/-- The arithmetic of the combination call: `4 (n + k' + 1)⁴ (comboHt n k' r' H + 1) ≤
168 (n + k + r + 1)¹⁶ (H + 1)` for `k' ≤ k`, `r' ≤ r`. -/
theorem comboCall_le_pow {n k r k' r' H : ℕ} (hk : k' ≤ k) (hr : r' ≤ r) :
    4 * (n + k' + 1) ^ 4 * (SectionsW.comboHt n k' r' H + 1) ≤
      168 * (n + k + r + 1) ^ 16 * (H + 1) := by
  have hC := comboHt_add_one_le_pow (n := n) (H := H) hk hr
  have hs : n + k' + 1 ≤ n + k + r + 1 := by omega
  generalize n + k + r + 1 = s at hC hs ⊢
  calc 4 * (n + k' + 1) ^ 4 * (SectionsW.comboHt n k' r' H + 1)
      ≤ 4 * s ^ 4 * (42 * (s ^ 12 * (H + 1))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)) hC
    _ = 168 * s ^ 16 * (H + 1) := by ring

/-- **The size of the [KB79] argument of `ProjBasisW`**, `[intRows (B.map (projAwayF G W)) | I]`,
for `|B| ≤ k`, `|W| ≤ r` and entries of `G`, `B`, `W` of height at most `H`:
`≤ 136 (n + k + r + 1)¹² (H + 1)`. -/
theorem intMatSize_augmentId_intRows_proj_le {n k r H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    intMatSize (augmentId (intRows (B.map (projAwayF G W)))) ≤
      136 * (n + k + r + 1) ^ 12 * (H + 1) :=
  (intMatSize_augmentId_intRows_le_poly (k := B.length) (List.length_map _).le
    (SectionsW.ht_mem_map_projAwayF_le hG hB hW)).trans (projCall_le_pow hk hr)

/-- **The size of the first [KB79] argument of `SectionBasisW`**, `[sectionRows G B W | I]`, for
`|B| ≤ k`, `|W| ≤ r` and entries of height at most `H`: `≤ 136 (n + k + r + 1)¹² (H + 1)`. -/
theorem intMatSize_augmentId_sectionRows_le {n k r H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    intMatSize (augmentId (sectionRows G B W)) ≤ 136 * (n + k + r + 1) ^ 12 * (H + 1) := by
  have h₁ : intMatSize (augmentId (sectionRows G B W)) ≤
      augHtSize B.length n (SectionsW.projHt n B.length W.length H) :=
    intMatSize_augmentId_famRows_le_ht (P := fun i => projAwayF G W (B.get i))
      (SectionsW.ht_projAwayF_get_le hG hB hW)
  exact h₁.trans ((augHtSize_le_poly _ _ _).trans (projCall_le_pow hk hr))

/-- **The size of the second [KB79] argument of `SectionBasisW`**, `[intRows L | I]` for the list
`L` of the integer combinations of `B` by the integral kernel of `sectionRows G B W` (for any
Hermite normal form oracle `O'`), for `|B| ≤ k`, `|W| ≤ r` and entries of height at most `H`:
`≤ 168 (n + k + r + 1)¹⁶ (H + 1)`. -/
theorem intMatSize_augmentId_intRows_combo_le (O' : HNFOracle) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    intMatSize (augmentId (intRows ((intKernel O'.toHermiteOracle (sectionRows G B W)).map
      (intCombo B)))) ≤ 168 * (n + k + r + 1) ^ 16 * (H + 1) :=
  (intMatSize_augmentId_intRows_le_poly (k := B.length) (SectionsW.combo_sizes O' hG hB hW).1
    (fun _ hx j => SectionsW.ht_combo_le O' hG hB hW hx j)).trans (comboCall_le_pow hk hr)

/-- **`HNFW.callBound` from a size bound on its argument**: the actual call argument, the square
pivot submatrix `(X_P)ᵀ`, is no larger than `X` (`HNFW.intMatSize_call_le`), so
`intMatSize X ≤ S` gives `HNFW.callBound C X ≤ citedPolyBound C.c S`. -/
theorem hnf_callBound_le_of_le {O : SquareHNFOracle} (C : SquareHNFCode O) {k N S : ℕ}
    {X : Matrix (Fin k) (Fin N) ℤ} (hX : intMatSize X ≤ S) :
    HNFW.callBound C X ≤ citedPolyBound C.c S :=
  (HNFW.callBound_le C X).trans (citedPolyBound_le_of_le C.c hX)

/-! #### `SpanBasisW` -/

/-- **The [KB79] call argument of `SpanBasisW`** (Lemma 1) on a list `L` of at most `k` vectors of
length `n` with entries of height at most `H`: the square pivot submatrix of `[intRows L | I]` has
size at most `4 (n + k + 1)⁴ (H + 1)`. -/
theorem spanBasis_callArg_le {n k H : ℕ} {L : List (Vec n)} (hk : L.length ≤ k)
    (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ H)
    (h : ∀ i, (hnfLead (hnfRref (augmentId (intRows L)) i)).isSome) :
    intMatSize ((augmentId (intRows L)).submatrix id (hnfPiv (augmentId (intRows L)) h))ᵀ ≤
      4 * (n + k + 1) ^ 4 * (H + 1) :=
  (HNFW.intMatSize_call_le _ h).trans (intMatSize_augmentId_intRows_le_poly hk hL)

/-- **The [KB79] contract bound of `SpanBasisW` at uniform sizes**: for at most `k` vectors of
length `n` with entries of height at most `H`,
`HNFW.callBound C [intRows L | I] ≤ citedPolyBound C.c (4 (n + k + 1)⁴ (H + 1))`. -/
theorem spanBasis_callBound_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k H : ℕ}
    {L : List (Vec n)} (hk : L.length ≤ k) (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ H) :
    HNFW.callBound C (augmentId (intRows L)) ≤
      citedPolyBound C.c (4 * (n + k + 1) ^ 4 * (H + 1)) :=
  hnf_callBound_le_of_le C (intMatSize_augmentId_intRows_le_poly hk hL)

/-- **The instruction bound of `SpanBasisW`** with the [KB79] contract bound at
`4 (n + k + 1)⁴ (H + 1)`. -/
theorem spanBasis_time_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k H : ℕ}
    {L : List (Vec n)} (hk : L.length ≤ k) (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ H) :
    SpanBasisW.time C L ≤ citedPolyBound C.c (4 * (n + k + 1) ^ 4 * (H + 1)) +
      HNFW.polyTime L.length (n + L.length) (intMatSize (augmentId (intRows L))) +
      SpanBasisW.polyTime L.length n (SpanBasisW.ratVecListSize L) := by
  have := spanBasis_callBound_le C hk hL
  unfold SpanBasisW.time HNFW.time
  omega

/-- **The allocation of `SpanBasisW`** with the [KB79] contract bound at
`4 (n + k + 1)⁴ (H + 1)`. -/
theorem spanBasis_alloc_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k H : ℕ}
    {L : List (Vec n)} (hk : L.length ≤ k) (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ H) :
    SpanBasisW.alloc C L ≤ citedPolyBound C.c (4 * (n + k + 1) ^ 4 * (H + 1)) +
      HNFW.polyAlloc L.length (n + L.length) (intMatSize (augmentId (intRows L))) +
      SpanBasisW.polyAlloc L.length n (SpanBasisW.ratVecListSize L) := by
  have := spanBasis_callBound_le C hk hL
  unfold SpanBasisW.alloc HNFW.alloc
  omega

/-! #### `IntKernelW` -/

/-- **The [KB79] call argument of `IntKernelW`** (Lemma 1) on an integer `k × N` matrix `A` with
entries of height at most `H`: the square pivot submatrix of `[A | I]` has size at most
`3 (k + N + 1)² (H + 1)`. -/
theorem intKernel_callArg_le {k N H : ℕ} {A : Matrix (Fin k) (Fin N) ℤ}
    (hA : ∀ i j, ht (A i j : ℚ) ≤ H) (h : ∀ i, (hnfLead (hnfRref (augmentId A) i)).isSome) :
    intMatSize ((augmentId A).submatrix id (hnfPiv (augmentId A) h))ᵀ ≤
      3 * (k + N + 1) ^ 2 * (H + 1) :=
  (HNFW.intMatSize_call_le _ h).trans (intMatSize_augmentId_le_poly hA)

/-- **The [KB79] contract bound of `IntKernelW` at uniform sizes**:
`HNFW.callBound C [A | I] ≤ citedPolyBound C.c (3 (k + N + 1)² (H + 1))`. -/
theorem intKernel_callBound_le {O : SquareHNFOracle} (C : SquareHNFCode O) {k N H : ℕ}
    {A : Matrix (Fin k) (Fin N) ℤ} (hA : ∀ i j, ht (A i j : ℚ) ≤ H) :
    HNFW.callBound C (augmentId A) ≤ citedPolyBound C.c (3 * (k + N + 1) ^ 2 * (H + 1)) :=
  hnf_callBound_le_of_le C (intMatSize_augmentId_le_poly hA)

/-- **The instruction bound of `IntKernelW`** with the [KB79] contract bound at
`3 (k + N + 1)² (H + 1)`. -/
theorem intKernel_time_le {O : SquareHNFOracle} (C : SquareHNFCode O) {k N H : ℕ}
    {A : Matrix (Fin k) (Fin N) ℤ} (hA : ∀ i j, ht (A i j : ℚ) ≤ H) :
    IntKernelW.time C A ≤ citedPolyBound C.c (3 * (k + N + 1) ^ 2 * (H + 1)) +
      IntKernelW.polyTime k N (intMatSize A) := by
  have := intKernel_callBound_le C hA
  unfold IntKernelW.time
  omega

/-- **The allocation of `IntKernelW`** with the [KB79] contract bound at
`3 (k + N + 1)² (H + 1)`. -/
theorem intKernel_alloc_le {O : SquareHNFOracle} (C : SquareHNFCode O) {k N H : ℕ}
    {A : Matrix (Fin k) (Fin N) ℤ} (hA : ∀ i j, ht (A i j : ℚ) ≤ H) :
    IntKernelW.alloc C A ≤ citedPolyBound C.c (3 * (k + N + 1) ^ 2 * (H + 1)) +
      IntKernelW.polyAlloc k N (intMatSize A) := by
  have := intKernel_callBound_le C hA
  unfold IntKernelW.alloc
  omega

/-! #### `ProjBasisW` -/

/-- **The [KB79] call argument of `ProjBasisW`** (Lemma 1, the projection `π_{W⊥} ℤB`) for
`|B| ≤ k`, `|W| ≤ r` and entries of `G`, `B`, `W` of height at most `H`: the square pivot
submatrix of `[intRows (B.map (projAwayF G W)) | I]` has size at most
`136 (n + k + r + 1)¹² (H + 1)`. -/
theorem projBasis_callArg_le {n k r H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)}
    (hk : B.length ≤ k) (hr : W.length ≤ r) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H)
    (h : ∀ i, (hnfLead (hnfRref (augmentId (intRows (B.map (projAwayF G W)))) i)).isSome) :
    intMatSize ((augmentId (intRows (B.map (projAwayF G W)))).submatrix id
      (hnfPiv (augmentId (intRows (B.map (projAwayF G W)))) h))ᵀ ≤
      136 * (n + k + r + 1) ^ 12 * (H + 1) :=
  (HNFW.intMatSize_call_le _ h).trans (intMatSize_augmentId_intRows_proj_le hk hr hG hB hW)

/-- **The [KB79] contract bound of `ProjBasisW` at uniform sizes**:
`HNFW.callBound C [intRows (B.map (projAwayF G W)) | I] ≤
citedPolyBound C.c (136 (n + k + r + 1)¹² (H + 1))`. -/
theorem projBasis_callBound_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    HNFW.callBound C (augmentId (intRows (B.map (projAwayF G W)))) ≤
      citedPolyBound C.c (136 * (n + k + r + 1) ^ 12 * (H + 1)) :=
  hnf_callBound_le_of_le C (intMatSize_augmentId_intRows_proj_le hk hr hG hB hW)

/-- **The instruction bound of `ProjBasisW`** with the [KB79] contract bound at
`136 (n + k + r + 1)¹² (H + 1)`. -/
theorem projBasis_time_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    ProjBasisW.time C G B W H ≤ citedPolyBound C.c (136 * (n + k + r + 1) ^ 12 * (H + 1)) +
      ProjBasisW.polyTime n B.length W.length H := by
  have := projBasis_callBound_le C hk hr hG hB hW
  unfold ProjBasisW.time
  omega

/-- **The allocation of `ProjBasisW`** with the [KB79] contract bound at
`136 (n + k + r + 1)¹² (H + 1)`. -/
theorem projBasis_alloc_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    ProjBasisW.alloc C G B W H ≤ citedPolyBound C.c (136 * (n + k + r + 1) ^ 12 * (H + 1)) +
      ProjBasisW.polyAlloc n B.length W.length H := by
  have := projBasis_callBound_le C hk hr hG hB hW
  unfold ProjBasisW.alloc
  omega

/-! #### `SectionBasisW` -/

/-- **The first [KB79] call argument of `SectionBasisW`** (Lemma 1, the section `ℤB ∩ ⟨W⟩`) for
`|B| ≤ k`, `|W| ≤ r` and entries of height at most `H`: the square pivot submatrix of
`[sectionRows G B W | I]` has size at most `136 (n + k + r + 1)¹² (H + 1)`. -/
theorem sectionBasis_callArg₁_le {n k r H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H)
    (h : ∀ i, (hnfLead (hnfRref (augmentId (sectionRows G B W)) i)).isSome) :
    intMatSize ((augmentId (sectionRows G B W)).submatrix id
      (hnfPiv (augmentId (sectionRows G B W)) h))ᵀ ≤ 136 * (n + k + r + 1) ^ 12 * (H + 1) :=
  (HNFW.intMatSize_call_le _ h).trans (intMatSize_augmentId_sectionRows_le hk hr hG hB hW)

/-- **The second [KB79] call argument of `SectionBasisW`** (the integral basis of the combinations
of `B` by the integral kernel of `sectionRows G B W`, for any Hermite normal form oracle `O'`) for
`|B| ≤ k`, `|W| ≤ r` and entries of height at most `H`: the square pivot submatrix of
`[intRows L | I]` has size at most `168 (n + k + r + 1)¹⁶ (H + 1)`. -/
theorem sectionBasis_callArg₂_le (O' : HNFOracle) {n k r H : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r) (hG : ∀ i j, ht (G i j) ≤ H)
    (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H) (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H)
    (h : ∀ i, (hnfLead (hnfRref (augmentId (intRows ((intKernel O'.toHermiteOracle
      (sectionRows G B W)).map (intCombo B)))) i)).isSome) :
    intMatSize ((augmentId (intRows ((intKernel O'.toHermiteOracle (sectionRows G B W)).map
      (intCombo B)))).submatrix id (hnfPiv (augmentId (intRows ((intKernel O'.toHermiteOracle
        (sectionRows G B W)).map (intCombo B)))) h))ᵀ ≤ 168 * (n + k + r + 1) ^ 16 * (H + 1) :=
  (HNFW.intMatSize_call_le _ h).trans (intMatSize_augmentId_intRows_combo_le O' hk hr hG hB hW)

/-- **The first [KB79] contract bound of `SectionBasisW` at uniform sizes**:
`HNFW.callBound C [sectionRows G B W | I] ≤ citedPolyBound C.c (136 (n + k + r + 1)¹² (H + 1))`. -/
theorem sectionBasis_callBound₁_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    HNFW.callBound C (augmentId (sectionRows G B W)) ≤
      citedPolyBound C.c (136 * (n + k + r + 1) ^ 12 * (H + 1)) :=
  hnf_callBound_le_of_le C (intMatSize_augmentId_sectionRows_le hk hr hG hB hW)

/-- **The second [KB79] contract bound of `SectionBasisW` at uniform sizes** (at the actual call
argument of `SectionBasisW.time`, through `(SquareHNFOracle.toHNFOracle O).toHermiteOracle`):
`≤ citedPolyBound C.c (168 (n + k + r + 1)¹⁶ (H + 1))`. -/
theorem sectionBasis_callBound₂_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    HNFW.callBound C (augmentId (intRows ((intKernel
      (SquareHNFOracle.toHNFOracle O).toHermiteOracle (sectionRows G B W)).map (intCombo B)))) ≤
      citedPolyBound C.c (168 * (n + k + r + 1) ^ 16 * (H + 1)) :=
  hnf_callBound_le_of_le C
    (intMatSize_augmentId_intRows_combo_le (SquareHNFOracle.toHNFOracle O) hk hr hG hB hW)

/-- **The instruction bound of `SectionBasisW`** with the two [KB79] contract bounds at
`136 (n + k + r + 1)¹² (H + 1)` and `168 (n + k + r + 1)¹⁶ (H + 1)`. -/
theorem sectionBasis_time_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    SectionBasisW.time C G B W H ≤ citedPolyBound C.c (136 * (n + k + r + 1) ^ 12 * (H + 1)) +
      citedPolyBound C.c (168 * (n + k + r + 1) ^ 16 * (H + 1)) +
      SectionBasisW.polyTime n B.length W.length H := by
  have h₁ := sectionBasis_callBound₁_le C hk hr hG hB hW
  have h₂ := sectionBasis_callBound₂_le C hk hr hG hB hW
  unfold SectionBasisW.time
  omega

/-- **The allocation of `SectionBasisW`** with the two [KB79] contract bounds at
`136 (n + k + r + 1)¹² (H + 1)` and `168 (n + k + r + 1)¹⁶ (H + 1)`. -/
theorem sectionBasis_alloc_le {O : SquareHNFOracle} (C : SquareHNFCode O) {n k r H : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} (hk : B.length ≤ k) (hr : W.length ≤ r)
    (hG : ∀ i j, ht (G i j) ≤ H) (hB : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ H) :
    SectionBasisW.alloc C G B W H ≤ citedPolyBound C.c (136 * (n + k + r + 1) ^ 12 * (H + 1)) +
      citedPolyBound C.c (168 * (n + k + r + 1) ^ 16 * (H + 1)) +
      SectionBasisW.polyAlloc n B.length W.length H := by
  have h₁ := sectionBasis_callBound₁_le C hk hr hG hB hW
  have h₂ := sectionBasis_callBound₂_le C hk hr hG hB hW
  unfold SectionBasisW.alloc
  omega

end CallSizes

end SingleExponentialLIP.WordRAM
