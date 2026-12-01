import ShortestVectorLIP.MV13.VoronoiCell

/-!
# MV13.Bounds

Explicit iteration and size bounds for the computable [MV13] algorithms of `MV13.Algorithms`, for a
word-RAM implementation of `mv13Run` within `2^{O(k)} · poly(size)` (Theorem 4.10's
`Õ(2^{3.5k})` for a basis of rank `k`). New.

## Iterations

Every loop runs at most its fuel (by definition), and the fuels are explicit:
* `CVPP2` on a lattice of rank `r`: `2ʳ` iterations, each one scan of the list `cV`
  (Lemma 4.1); `cvpp2TraceZ` lists the targets scanned.
* `CVPP`: `depthZ α₀ + 2` rounds with `depthZ α₀ ≤ ⌈log₂ (2‖t‖²)⌉` (`depthZ_argmaxZ_le`), each one
  scan of `V` and one `CVPP2`; `cvppTraceZ` lists the round targets.
* `RankReduce`: at most `rrFuel B` iterations and at most `h = 1 + ⌊2μ/‖b*_n‖⌋ < rrFuel B` calls of
  `cvp` (`lemma_4_7`); for an LLL-reduced basis (also after doubling) `rrFuel B ≤ ⌊√(2ⁿ)⌋ + 2`
  (`rrFuel_le_of_isLLLReduced`, `rrFuel_two_smul_le`): this is where MV13's Lemma 4.6 (LLL
  preprocessing) enters.
* `VRelevant` at level `n`: `2ⁿ` calls of `RankReduce` (`length_vRelevantZ`); `VFilter` on
  `2^{n+1}` vectors, keeping at most `2(2ⁿ − 1)` (`length_le_of_relevant`); `VoronoiCell`: the
  levels `2, …, k`.

## Sizes

With `N = maxNormSq B` (the largest squared row norm of the input, at least `1`):
* the reduced basis: `‖b'ᵢ‖² ≤ 2^{k−1} N` (`lllInt_dot_le`, [LLL82, (1.12)]);
* the relevant vectors of every level: `‖v‖² ≤ k 2^{k−1} N` (`voronoiLevels_dot_le`);
* the targets `B_n c`, `c ∈ {0,1}ⁿ`, of `VRelevant`: `‖B_n c‖² ≤ n Σᵢ ‖bᵢ‖²`
  (`dot_sum_bits01_le`);
* the targets of the calls of `CVPP` inside `RankReduce` in `VRelevant`: `B_n c + i·2b_n` with
  `(2i + c_n)² < 2ⁿ` (`rankReduceTargets_two_smul`, by Lemmas 4.7 and 4.6, with the center
  `a = −c_n/2`, `rrCenter_two_smul_sum`), so of squared norm at most
  `2n Σᵢ ‖bᵢ‖² + 2^{n+2} ‖b_n‖²` (`rankReduceTargets_two_smul_dot_le`);
* inside `CVPP` and `CVPP2` no target is longer than the input target (`cvppTraceZ_norm_le`,
  `cvpp2TraceZ_norm_le`); the scan value is at most `2‖t‖²` (`argmaxZ_le`) and the scale
  `⌈α/2⌉` at most `‖t‖²` (`scaleOf_argmaxZ_le`); every integer compared by the scan is a dot product
  of these vectors, bounded by Cauchy–Schwarz (`dot_sq_le`);
* the rational Gram–Schmidt data of `RankReduce` (`rrData_int`): with the Gram determinants
  `d = d_{n−1}`, `D = d_n ≤ ∏ ‖bᵢ‖²` (positive integers), `d ‖b*_n‖² = D`, and `D a`, `D τ²` are
  integers with `(D a)² ≤ ‖t‖² d D` and `0 ≤ D τ² ≤ D ‖t‖²`; so the test
  `(i − a)²‖b*_n‖² + τ² < ‖x‖²` is an integer comparison after multiplying by `d D`.

`voronoiLevel_bounds` collects, for every level `n = j + 2 ≤ k` of the run on the reduced basis,
the number of calls, the fuel of `RankReduce` and the sizes of the lists and targets above, in terms
of `k`, `n` and `N`.
-/

noncomputable section

open Set Submodule InnerProductSpace

namespace ShortestVectorLIP.MV13

open ShortestVectorLIP.LLL (toK vecK gso gsNormSq lllInt maxNormSq)

variable {m r : ℕ}

/-! ## Integer Cauchy–Schwarz -/

theorem dot_self_nonneg_int (v : Fin m → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- `⟨t, v⟩² ≤ ‖t‖² ‖v‖²` for integer vectors. -/
theorem dot_sq_le (t v : Fin m → ℤ) : (t ⬝ᵥ v) ^ 2 ≤ (t ⬝ᵥ t) * (v ⬝ᵥ v) := by
  have h := abs_real_inner_le_norm (toE t) (toE v)
  have h2 : |inner ℝ (toE t) (toE v)| ^ 2 ≤ (‖toE t‖ * ‖toE v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, inner_toE, norm_sq_toE, norm_sq_toE] at h2
  exact_mod_cast h2

/-- `⟨t, v⟩ ≤ ‖t‖² ‖v‖²` for integer vectors. -/
theorem dot_le_mul (t v : Fin m → ℤ) : t ⬝ᵥ v ≤ (t ⬝ᵥ t) * (v ⬝ᵥ v) := by
  have h := dot_sq_le t v
  have hnn : 0 ≤ (t ⬝ᵥ t) * (v ⬝ᵥ v) := mul_nonneg (dot_self_nonneg_int t) (dot_self_nonneg_int v)
  by_cases hp : t ⬝ᵥ v ≤ 0
  · linarith
  · push Not at hp
    nlinarith

theorem one_le_dot_self {v : Fin m → ℤ} (hv : v ≠ 0) : 1 ≤ v ⬝ᵥ v := by
  have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dot_self_nonneg_int v)
    (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  omega

/-! ## The scan, the depth and the scale of CVPP -/

theorem natCast_toNat_dot (t : Fin m → ℤ) :
    (((t ⬝ᵥ t).toNat : ℕ) : ℚ) = ((t ⬝ᵥ t : ℤ) : ℚ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (dot_self_nonneg_int t)]

/-- **The scan value is at most `2‖t‖²`** for a list of nonzero integer vectors
(`2⟨t, v⟩/‖v‖² ≤ 2‖t‖/‖v‖ ≤ 2‖t‖²`). -/
theorem argmaxZ_le (t : Fin m → ℤ) (V : List (Fin m → ℤ)) (hV : ∀ v ∈ V, v ≠ 0) :
    (argmaxZ t V).1 ≤ 2 * ((t ⬝ᵥ t : ℤ) : ℚ) := by
  obtain ⟨h0, -, harg⟩ := argmaxZ_spec t V
  have htt : (0 : ℚ) ≤ ((t ⬝ᵥ t : ℤ) : ℚ) := by exact_mod_cast dot_self_nonneg_int t
  by_cases hpos : 0 < (argmaxZ t V).1
  · obtain ⟨hmem, hrat⟩ := harg hpos
    rw [← hrat, ratioZ]
    have hvv := one_le_dot_self (hV _ hmem)
    have hvvQ : (1 : ℚ) ≤ (((argmaxZ t V).2 ⬝ᵥ (argmaxZ t V).2 : ℤ) : ℚ) := by exact_mod_cast hvv
    rw [div_le_iff₀ (by linarith)]
    have h1 := dot_le_mul t (argmaxZ t V).2
    have h1Q : (((t ⬝ᵥ (argmaxZ t V).2 : ℤ)) : ℚ) ≤
        ((t ⬝ᵥ t : ℤ) : ℚ) * (((argmaxZ t V).2 ⬝ᵥ (argmaxZ t V).2 : ℤ) : ℚ) := by
      exact_mod_cast h1
    linarith
  · push Not at hpos; linarith

/-- **The depth of CVPP**: `depthZ α₀ ≤ ⌈log₂ (2‖t‖²)⌉`, so `CVPP` makes at most
`⌈log₂ (2‖t‖²)⌉ + 2` rounds. -/
theorem depthZ_argmaxZ_le (t : Fin m → ℤ) (V : List (Fin m → ℤ)) (hV : ∀ v ∈ V, v ≠ 0) :
    depthZ (argmaxZ t V).1 ≤ Nat.clog 2 (2 * (t ⬝ᵥ t).toNat) := by
  unfold depthZ
  refine Nat.clog_mono_right 2 (Nat.ceil_le.mpr ?_)
  have h := argmaxZ_le t V hV
  have : ((2 * (t ⬝ᵥ t).toNat : ℕ) : ℚ) = 2 * ((t ⬝ᵥ t : ℤ) : ℚ) := by
    rw [Nat.cast_mul, natCast_toNat_dot]; norm_num
  rw [this]; exact h

/-- **The scale of CVPP**: `⌈α₀/2⌉ ≤ ‖t‖²`. -/
theorem scaleOf_argmaxZ_le (t : Fin m → ℤ) (V : List (Fin m → ℤ)) (hV : ∀ v ∈ V, v ≠ 0) :
    scaleOf (argmaxZ t V).1 ≤ (t ⬝ᵥ t).toNat := by
  unfold scaleOf
  refine Nat.ceil_le.mpr ?_
  have h := argmaxZ_le t V hV
  rw [natCast_toNat_dot]; linarith

/-! ## The targets of CVPP2 and CVPP -/

/-- **The targets scanned by `CVPP2`** (one per iteration, the same recursion as `cvpp2Z`). -/
def cvpp2TraceZ (W : List (Fin m → ℤ)) : ℕ → (Fin m → ℤ) → List (Fin m → ℤ)
  | 0, _ => []
  | f + 1, t => t :: if (argmaxZ t W).1 ≤ 1 then [] else cvpp2TraceZ W f (t - (argmaxZ t W).2)

theorem length_cvpp2TraceZ_le (W : List (Fin m → ℤ)) :
    ∀ f t, (cvpp2TraceZ W f t).length ≤ f
  | 0, t => by simp [cvpp2TraceZ]
  | f + 1, t => by
    rw [cvpp2TraceZ]
    split_ifs
    · simp
    · simpa using length_cvpp2TraceZ_le W f _

/-- **No target of `CVPP2` is longer than the first** (MV13, proof of Lemma 4.1: the norms
strictly decrease). -/
theorem cvpp2TraceZ_norm_le {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {V : List (Fin m → ℤ)} (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B)))
    {c : ℕ} (hc : 0 < c) (t₀ : Euclidean m) :
    ∀ f t, toE t ∈ visitSet (latOf (rowsE B)) t₀ c →
      ∀ s ∈ cvpp2TraceZ (V.map ((c : ℤ) • ·)) f t, ‖toE s‖ ≤ ‖toE t‖ := by
  intro f
  induction f with
  | zero => intro t _ s hs; simp [cvpp2TraceZ] at hs
  | succ f ih =>
    intro t ht s hs
    rw [cvpp2TraceZ] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_rfl
    · by_cases hq : (argmaxZ t (V.map ((c : ℤ) • ·))).1 ≤ 1
      · rw [ite_eq_left hq] at hs; simp at hs
      · rw [ite_eq_right hq] at hs
        obtain ⟨-, hgo⟩ := cvpp2Z_step hB hV hc ht.2
        obtain ⟨v₀, hv₀, hv₀e, hlt, hcell⟩ := hgo hq
        rw [hv₀e] at hs
        have ht' : toE (t - (c : ℤ) • v₀) ∈ visitSet (latOf (rowsE B)) t₀ c := by
          rw [toE_sub, toE_natCast_smul]
          refine ⟨?_, hcell⟩
          obtain ⟨w, hw, hwe⟩ := ht.1
          refine ⟨w - toE v₀, (latOf (rowsE B)).sub_mem hw ((hV v₀).mp hv₀).1, ?_⟩
          rw [smul_sub, ← hwe]; abel
        have := ih _ ht' s hs
        rw [toE_sub, toE_natCast_smul] at this
        exact this.trans hlt.le

/-- **The round targets of `CVPP`** (the same recursion as `cvppLoopZ`). -/
def cvppTraceZ (V : List (Fin m → ℤ)) (f₂ : ℕ) : ℕ → (Fin m → ℤ) → List (Fin m → ℤ)
  | 0, _ => []
  | f + 1, t => t :: if (argmaxZ t V).1 ≤ 1 then [] else
      cvppTraceZ V f₂ f (cvpp2Z (V.map (((scaleOf (argmaxZ t V).1 : ℕ) : ℤ) • ·)) f₂ t)

theorem length_cvppTraceZ_le (V : List (Fin m → ℤ)) (f₂ : ℕ) :
    ∀ f t, (cvppTraceZ V f₂ f t).length ≤ f
  | 0, t => by simp [cvppTraceZ]
  | f + 1, t => by
    rw [cvppTraceZ]
    split_ifs
    · simp
    · simpa using length_cvppTraceZ_le V f₂ f _

/-- **No round target of `CVPP` is longer than the input target** (each `CVPP2` returns a vector at
most as long as its input). With `cvpp2TraceZ_norm_le`, every target scanned by `CVPP` is at most as
long as the input. -/
theorem cvppTraceZ_norm_le {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {V : List (Fin m → ℤ)} (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) :
    ∀ f t, ∀ s ∈ cvppTraceZ V (2 ^ r) f t, ‖toE s‖ ≤ ‖toE t‖ := by
  intro f
  induction f with
  | zero => intro t s hs; simp [cvppTraceZ] at hs
  | succ f ih =>
    intro t s hs
    rw [cvppTraceZ] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_rfl
    · by_cases hq : (argmaxZ t V).1 ≤ 1
      · rw [ite_eq_left hq] at hs; simp at hs
      · rw [ite_eq_right hq] at hs
        have hq1 : 1 < (argmaxZ t V).1 := lt_of_not_ge hq
        set c := scaleOf (argmaxZ t V).1 with hcdef
        have hc1 : 1 ≤ c := by
          rw [hcdef, scaleOf]; exact Nat.one_le_ceil_iff.mpr (by linarith)
        have hcα : (argmaxZ t V).1 ≤ 2 * c := by
          have := Nat.le_ceil ((argmaxZ t V).1 / 2)
          rw [hcdef, scaleOf]; linarith
        have htα : toE t ∈ cellS (2 * c) (latOf (rowsE B)) :=
          mem_cellS_of_argmaxZ hB hV (by positivity) (by exact_mod_cast hcα)
        obtain ⟨-, -, h3⟩ := cvpp2Z_scaled hB hV hc1 htα
        exact (ih _ s hs).trans h3

/-! ## RankReduce on LLL-reduced bases -/

/-- **The fuel of `RankReduce` for an LLL-reduced basis** of `n = r + 1` vectors:
`rrFuel B ≤ ⌊√(2ⁿ)⌋ + 2`, from `Σᵢ ‖b*ᵢ‖² ≤ (2ⁿ − 1)‖b*_n‖²` (MV13's use of LLL, Lemma 4.6). -/
theorem rrFuel_le_of_isLLLReduced {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (hred : ShortestVectorLIP.LLL.IsLLLReduced (toK B : Fin (r + 1) → Fin m → ℚ)) :
    rrFuel B ≤ Nat.sqrt (2 ^ (r + 1)) + 2 := by
  unfold rrFuel
  have hpos : 0 < gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r) :=
    ShortestVectorLIP.LLL.gsNormSq_pos (ShortestVectorLIP.LLL.linearIndependent_toK_rat hB) _
  have hsum := sum_gsNormSq_le_of_isLLLReduced hred
  have hQ : (∑ i, gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) i) /
      gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r) ≤ ((2 ^ (r + 1) : ℕ) : ℚ) := by
    rw [div_le_iff₀ hpos]
    push_cast
    nlinarith
  have h1 := Nat.ceil_le.mpr hQ
  have h2 := Nat.sqrt_le_sqrt h1
  omega

/-- The doubled basis of an LLL-reduced basis is LLL-reduced. -/
theorem isLLLReduced_two_smul {B : Fin r → Fin m → ℤ}
    (hred : ShortestVectorLIP.LLL.IsLLLReduced (toK B : Fin r → Fin m → ℚ)) :
    ShortestVectorLIP.LLL.IsLLLReduced
      (toK (fun i => (2 : ℤ) • B i) : Fin r → Fin m → ℚ) := by
  rw [toK_two_smul]
  exact IsLLLReduced.smul_family hred two_ne_zero

/-- **The fuel of `RankReduce` in `VRelevant`** (basis `2B_n`, `B_n` LLL-reduced):
`rrFuel (2B_n) ≤ ⌊√(2ⁿ)⌋ + 2`. -/
theorem rrFuel_two_smul_le {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (hred : ShortestVectorLIP.LLL.IsLLLReduced (toK B : Fin (r + 1) → Fin m → ℚ)) :
    rrFuel (fun i => (2 : ℤ) • B i) ≤ Nat.sqrt (2 ^ (r + 1)) + 2 :=
  rrFuel_le_of_isLLLReduced (linearIndependent_two_smul hB) (isLLLReduced_two_smul hred)

/-! ## Sizes -/

/-- **The rows of the reduced basis** ([LLL82, (1.12)] with the input rows as the independent
vectors): `‖b'ᵢ‖² ≤ 2^{k−1} N`, `N = maxNormSq B`. -/
theorem lllInt_dot_le {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) (i : Fin k) :
    lllInt B i ⬝ᵥ lllInt B i ≤ 2 ^ (k - 1) * (maxNormSq B : ℤ) := by
  have hQ := ShortestVectorLIP.LLL.linearIndependent_toK_rat hB
  have hred := ShortestVectorLIP.LLL.lllInt_isReduced B hQ
  have hx : ∀ l, (toK B : Fin k → Fin m → ℚ) l ∈
      Submodule.span ℤ (Set.range (toK (lllInt B) : Fin k → Fin m → ℚ)) := by
    intro l
    rw [ShortestVectorLIP.LLL.lllInt_span B hQ]
    exact Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨l, hl⟩ := hred.exists_dot_le (toK B) hx hQ i i.2
  rw [ShortestVectorLIP.LLL.toK_apply, ShortestVectorLIP.LLL.toK_apply,
    ShortestVectorLIP.LLL.vecK_dot, ShortestVectorLIP.LLL.vecK_dot] at hl
  have hN := ShortestVectorLIP.LLL.dot_le_maxNormSq B l
  have hlZ : lllInt B i ⬝ᵥ lllInt B i ≤ 2 ^ (k - 1) * (B l ⬝ᵥ B l) := by exact_mod_cast hl
  calc lllInt B i ⬝ᵥ lllInt B i ≤ 2 ^ (k - 1) * (B l ⬝ᵥ B l) := hlZ
    _ ≤ 2 ^ (k - 1) * (maxNormSq B : ℤ) :=
        mul_le_mul_of_nonneg_left hN (by positivity)

/-- The sum of the squared row norms of a prefix of the reduced basis. -/
theorem sum_prefix_lllInt_le {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {j : ℕ} (hj : j ≤ k) :
    ∑ i, prefixZ (lllInt B) j i ⬝ᵥ prefixZ (lllInt B) j i ≤
      j * (2 ^ (k - 1) * (maxNormSq B : ℤ)) := by
  calc ∑ i, prefixZ (lllInt B) j i ⬝ᵥ prefixZ (lllInt B) j i
      ≤ ∑ _i : Fin j, 2 ^ (k - 1) * (maxNormSq B : ℤ) := Finset.sum_le_sum fun i _ => by
        rw [prefixZ_apply _ hj]; exact lllInt_dot_le hB _
    _ = j * (2 ^ (k - 1) * (maxNormSq B : ℤ)) := by simp

/-- **The relevant vectors of every level** of `VoronoiCell` on the reduced basis:
`‖v‖² ≤ k 2^{k−1} N`. -/
theorem voronoiLevels_dot_le {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {j : ℕ} (hj : j ≤ k) {v : Fin m → ℤ} (hv : v ∈ voronoiLevels (lllInt B) j) :
    v ⬝ᵥ v ≤ k * (2 ^ (k - 1) * (maxNormSq B : ℤ)) := by
  have hB' := linearIndependent_lllInt hB
  have hrel := ((voronoiLevels_spec hB' j hj).2 v).mp hv
  have h1 := dot_self_le_of_relevant (linearIndependent_prefixZ hB' hj) hrel
  have h2 := sum_prefix_lllInt_le hB hj
  have h3 : (j : ℤ) * (2 ^ (k - 1) * (maxNormSq B : ℤ)) ≤ k * (2 ^ (k - 1) * (maxNormSq B : ℤ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  linarith

/-- **The targets of `VRelevant`**: for `c ∈ {0,1}ⁿ`, `‖Σ cᵢ bᵢ‖² ≤ n Σᵢ ‖bᵢ‖²`. -/
theorem dot_sum_bits01_le {n : ℕ} (B : Fin n → Fin m → ℤ) {c : Fin n → ℤ} (hc : c ∈ bits01 n) :
    (∑ i, c i • B i) ⬝ᵥ (∑ i, c i • B i) ≤ n * ∑ i, B i ⬝ᵥ B i := by
  have hc' := (mem_bits01 c).mp hc
  have h1 : ‖toE (∑ i, c i • B i)‖ ≤ ∑ i, ‖toE (B i)‖ := by
    rw [toE_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [toE_zsmul, norm_smul]
    rcases hc' i with h | h <;> rw [h] <;> simp
  have h2 : (∑ i, ‖toE (B i)‖) ^ 2 ≤ n * ∑ i, ‖toE (B i)‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖toE (B i)‖)
    simpa using this
  have h3 : ‖toE (∑ i, c i • B i)‖ ^ 2 ≤ n * ∑ i, ‖toE (B i)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  simp only [norm_sq_toE] at h3
  exact_mod_cast h3

/-! ## The CVPP targets of `VRelevant` -/

/-- The last Gram–Schmidt coordinate of a combination: `gsc b n (Σ xᵢ bᵢ) = x_n`. -/
theorem gsc_last_sum {n : ℕ} {b : Fin (r + 1) → Euclidean n} (hb : LinearIndependent ℝ b)
    (x : Fin (r + 1) → ℝ) : gsc b (Fin.last r) (∑ i, x i • b i) = x (Fin.last r) := by
  have hpos := gs_normSq_pos hb (Fin.last r)
  rw [gsc, sum_inner, Fin.sum_univ_castSucc]
  have h0 : ∑ i : Fin r, inner ℝ (x (Fin.castSucc i) • b (Fin.castSucc i))
      (gramSchmidt ℝ b (Fin.last r)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [real_inner_smul_left, inner_gs_of_lt b (Fin.castSucc_lt_last i), mul_zero]
  rw [h0, zero_add, real_inner_smul_left, inner_gs_self, mul_div_assoc, div_self hpos.ne',
    mul_one]

/-- The center of `RankReduce` on the doubled basis `2B_n` at the lattice point `Σ cᵢ bᵢ` is
`a = −α = −c_n/2`. -/
theorem rrCenter_two_smul_sum {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (c : Fin (r + 1) → ℤ) :
    ((rrCenter (fun i => (2 : ℤ) • B i) (∑ i, c i • B i) : ℚ) : ℝ) =
      -((c (Fin.last r) : ℝ) / 2) := by
  have hb2 := linearIndependent_rowsE (linearIndependent_two_smul hB)
  have ha : ((rrCenter (fun i => (2 : ℤ) • B i) (∑ i, c i • B i) : ℚ) : ℝ) =
      -gsc (rowsE (fun i => (2 : ℤ) • B i)) (Fin.last r) (toE (∑ i, c i • B i)) := by
    rw [gsc_rowsE, rrCenter]; push_cast; ring
  rw [ha]
  have he : toE (∑ i, c i • B i) =
      ∑ i, ((c i : ℝ) / 2) • rowsE (fun i => (2 : ℤ) • B i) i := by
    rw [toE_sum_smul, rowsE_two_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]; congr 1; ring
  rw [he, gsc_last_sum hb2]

/-- **The layers searched by `RankReduce` in `VRelevant`**: on the doubled basis `2B_n` of an
LLL-reduced `B_n` (`n = r + 1`) and the target `Σ cᵢ bᵢ`, every call of the oracle is on a target
`Σ cᵢ bᵢ + i·2b_n` with `(2i + c_n)² < 2ⁿ`: by Lemma 4.7, `(i + c_n/2)²‖2b*_n‖² ≤ μ(2Λ_n)²`, and by
Lemma 4.6 `4μ(2Λ_n)² < 2ⁿ ‖2b*_n‖²`. -/
theorem rankReduceTargets_two_smul {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (hred : ShortestVectorLIP.LLL.IsLLLReduced (toK B : Fin (r + 1) → Fin m → ℚ))
    {cvp : (Fin m → ℤ) → (Fin m → ℤ)}
    (hcvp : ∀ s, IsShortestIn (latOf (rowsE (fun i => (2 : ℤ) • B i) ∘ Fin.castSucc)) (toE s)
      (toE (cvp s)))
    (c : Fin (r + 1) → ℤ) :
    ∀ s ∈ rankReduceTargets (fun i => (2 : ℤ) • B i) cvp (∑ i, c i • B i),
      ∃ i : ℤ, s = ∑ l, c l • B l + i • ((2 : ℤ) • B (Fin.last r)) ∧
        (2 * i + c (Fin.last r)) ^ 2 < 2 ^ (r + 1) := by
  intro s hs
  have hB2 := linearIndependent_two_smul hB
  have hb2 := linearIndependent_rowsE hB2
  obtain ⟨-, -, -, -, h5⟩ := lemma_4_7 hB2 hcvp (∑ i, c i • B i)
  obtain ⟨i, hi, hiR⟩ := h5 s hs
  refine ⟨i, hi, ?_⟩
  have hred2 := isLLLReduced_two_smul hred
  have hlll : ∀ p k : Fin (r + 1), (p : ℕ) + 1 = k →
      ‖gramSchmidt ℝ (rowsE (fun i => (2 : ℤ) • B i)) p‖ ^ 2 ≤
        2 * ‖gramSchmidt ℝ (rowsE (fun i => (2 : ℤ) • B i)) k‖ ^ 2 := by
    intro p k hpk
    rw [norm_sq_gramSchmidt_rowsE, norm_sq_gramSchmidt_rowsE]
    exact_mod_cast hred2.gsNormSq_le_two_mul hpk
  have h46 := lemma_4_6_sq hb2 hlll (Fin.last r)
  have hpref : coveringRadius (pref (rowsE (fun i => (2 : ℤ) • B i))
      (show ((Fin.last r : Fin (r + 1)) : ℕ) + 1 ≤ r + 1 by simp)) =
      coveringRadius (rowsE (fun i => (2 : ℤ) • B i)) := rfl
  rw [hpref, Fin.val_last] at h46
  rw [rrCenter_two_smul_sum hB c] at hiR
  have hG := gs_normSq_pos hb2 (Fin.last r)
  have hkey : ((2 * i + c (Fin.last r) : ℤ) : ℝ) ^ 2 < 2 ^ (r + 1) := by
    have e : ((2 * i + c (Fin.last r) : ℤ) : ℝ) ^ 2 =
        4 * ((i : ℝ) - -((c (Fin.last r) : ℝ) / 2)) ^ 2 := by
      push_cast; ring
    rw [e]
    by_contra hge
    push Not at hge
    have := mul_le_mul_of_nonneg_right hge hG.le
    nlinarith
  exact_mod_cast hkey

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²` for integer vectors. -/
theorem dot_add_le (x y : Fin m → ℤ) : (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  have h := dot_self_nonneg_int (x - y)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm y x] at h ⊢
  linarith

/-- **The CVPP targets of `VRelevant` are short**: on the doubled basis of an LLL-reduced `B_n` and
the target `Σ cᵢ bᵢ`, `c ∈ {0,1}ⁿ`, every oracle target `s` has
`‖s‖² ≤ 2 n Σᵢ ‖bᵢ‖² + 2^{n+2} ‖b_n‖²`. -/
theorem rankReduceTargets_two_smul_dot_le {B : Fin (r + 1) → Fin m → ℤ}
    (hB : LinearIndependent ℤ B)
    (hred : ShortestVectorLIP.LLL.IsLLLReduced (toK B : Fin (r + 1) → Fin m → ℚ))
    {cvp : (Fin m → ℤ) → (Fin m → ℤ)}
    (hcvp : ∀ s, IsShortestIn (latOf (rowsE (fun i => (2 : ℤ) • B i) ∘ Fin.castSucc)) (toE s)
      (toE (cvp s)))
    {c : Fin (r + 1) → ℤ} (hc : c ∈ bits01 (r + 1)) :
    ∀ s ∈ rankReduceTargets (fun i => (2 : ℤ) • B i) cvp (∑ i, c i • B i),
      s ⬝ᵥ s ≤ 2 * ((r + 1) * ∑ i, B i ⬝ᵥ B i) +
        2 ^ (r + 3) * (B (Fin.last r) ⬝ᵥ B (Fin.last r)) := by
  intro s hs
  obtain ⟨i, rfl, hi⟩ := rankReduceTargets_two_smul hB hred hcvp c s hs
  have hcl : c (Fin.last r) = 0 ∨ c (Fin.last r) = 1 := (mem_bits01 c).mp hc _
  -- `(2i)² ≤ 2^{n+1}`
  have h2i : (2 * i) ^ 2 ≤ 2 ^ (r + 2) := by
    have h1 : (2 * i + c (Fin.last r)) ^ 2 ≤ 2 ^ (r + 1) - 1 := by omega
    have h2 : (2 * i) ^ 2 ≤ 2 * (2 * i + c (Fin.last r)) ^ 2 + 2 * c (Fin.last r) ^ 2 := by
      nlinarith [sq_nonneg (2 * i + 2 * c (Fin.last r))]
    have h3 : c (Fin.last r) ^ 2 ≤ 1 := by rcases hcl with h | h <;> rw [h] <;> norm_num
    have h4 : (2 : ℤ) ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
    omega
  have hy : i • ((2 : ℤ) • B (Fin.last r)) = (2 * i) • B (Fin.last r) := by
    rw [smul_smul, mul_comm]
  rw [hy]
  have hdy : ((2 * i) • B (Fin.last r)) ⬝ᵥ ((2 * i) • B (Fin.last r)) =
      (2 * i) ^ 2 * (B (Fin.last r) ⬝ᵥ B (Fin.last r)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have ht := dot_sum_bits01_le B hc
  have hbb := dot_self_nonneg_int (B (Fin.last r))
  have h1 := dot_add_le (∑ l, c l • B l) ((2 * i) • B (Fin.last r))
  rw [hdy] at h1
  have h5 : (2 * i) ^ 2 * (B (Fin.last r) ⬝ᵥ B (Fin.last r)) ≤
      2 ^ (r + 2) * (B (Fin.last r) ⬝ᵥ B (Fin.last r)) := mul_le_mul_of_nonneg_right h2i hbb
  have h6 : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by ring
  push_cast at ht
  nlinarith

/-! ## The rational data of `RankReduce` -/

/-- **The rational data of `RankReduce` are integers over Gram determinants**, with explicit sizes
(for an integer implementation of the test `(i − a)²‖b*_n‖² + τ² < ‖x‖²`, multiplied by
`d_{n−1} d_n`). For a basis `B_n` of `n = r + 1` rows, with `d = d_{n−1}` and `D = d_n` the Gram
determinants (`ShortestVectorLIP.LLL.gsDet`): `d, D` are positive integers with
`D ≤ ∏ᵢ ‖bᵢ‖²` (Hadamard) and `d ‖b*_n‖² = D` ([LLL82, (1.27)]); `D a ∈ ℤ` with
`(D a)² ≤ ‖t‖² d D` ([LLL82, (1.28)]); and `D τ² ∈ ℤ` with `0 ≤ D τ² ≤ D ‖t‖²` (the remark after
[LLL82, (1.29)]). -/
theorem rrData_int {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B) (t : Fin m → ℤ) :
    ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) r *
        gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r) =
      ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) ∧
    (∃ d D : ℤ, ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) r = d ∧
      ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) = D ∧
      0 < d ∧ 0 < D ∧ D ≤ ∏ i, B i ⬝ᵥ B i) ∧
    (∃ z : ℤ, ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) *
        rrCenter B t = z ∧
      (z : ℚ) ^ 2 ≤ ((t ⬝ᵥ t : ℤ) : ℚ) *
        ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) r *
        ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1)) ∧
    (∃ z : ℤ, ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) *
        rrTau2 B t = z ∧ 0 ≤ z ∧
      (z : ℚ) ≤ ShortestVectorLIP.LLL.gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) *
        ((t ⬝ᵥ t : ℤ) : ℚ)) := by
  set bq : Fin (r + 1) → Fin m → ℚ := toK B with hbq
  have hQ : LinearIndependent ℚ bq := ShortestVectorLIP.LLL.linearIndependent_toK_rat hB
  set d := ShortestVectorLIP.LLL.gsDet bq r with hd
  set D := ShortestVectorLIP.LLL.gsDet bq (r + 1) with hD
  set G2 := gsNormSq bq (Fin.last r) with hG2
  have hsucc : d * G2 = D := (ShortestVectorLIP.LLL.gsDet_succ bq (Nat.lt_succ_self r)).symm
  have hdpos : 0 < d := ShortestVectorLIP.LLL.gsDet_pos hQ r
  have hDpos : 0 < D := ShortestVectorLIP.LLL.gsDet_pos hQ (r + 1)
  have hG2pos : 0 < G2 := ShortestVectorLIP.LLL.gsNormSq_pos hQ _
  refine ⟨hsucc, ?_, ?_, ?_⟩
  · -- the determinants are integers
    refine ⟨(ShortestVectorLIP.LLL.gramZ B r (Nat.le_succ r)).det,
      (ShortestVectorLIP.LLL.gramZ B (r + 1) le_rfl).det,
      ShortestVectorLIP.LLL.gsDet_toK B (Nat.le_succ r),
      ShortestVectorLIP.LLL.gsDet_toK B le_rfl, ?_, ?_, ?_⟩
    · have h1 : d = ((ShortestVectorLIP.LLL.gramZ B r (Nat.le_succ r)).det : ℚ) :=
        ShortestVectorLIP.LLL.gsDet_toK B (Nat.le_succ r)
      have h2 := hdpos
      rw [h1] at h2
      exact_mod_cast h2
    · have h1 : D = ((ShortestVectorLIP.LLL.gramZ B (r + 1) le_rfl).det : ℚ) :=
        ShortestVectorLIP.LLL.gsDet_toK B le_rfl
      have h2 := hDpos
      rw [h1] at h2
      exact_mod_cast h2
    · have h1 := ShortestVectorLIP.LLL.gsDet_le_prod_dot bq
      have h2 := ShortestVectorLIP.LLL.gsDet_toK (K := ℚ) B (le_refl (r + 1))
      rw [← hbq] at h2
      rw [h2] at h1
      have h3 : ∏ i, bq i ⬝ᵥ bq i = ((∏ i, B i ⬝ᵥ B i : ℤ) : ℚ) := by
        push_cast
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hbq, ShortestVectorLIP.LLL.toK_apply, ShortestVectorLIP.LLL.vecK_dot]
      rw [h3] at h1
      exact_mod_cast h1
  · -- `D a = −⟨t, d b*_n⟩`
    obtain ⟨y, hy⟩ := ShortestVectorLIP.LLL.gsDet_smul_gso_int (K := ℚ) B (Fin.last r)
    rw [← hbq, Fin.val_last, ← hd] at hy
    refine ⟨-(t ⬝ᵥ y), ?_, ?_⟩
    · have e1 : vecK t ⬝ᵥ gso bq (Fin.last r) * d = ((t ⬝ᵥ y : ℤ) : ℚ) := by
        rw [← ShortestVectorLIP.LLL.vecK_dot, ← hy, dotProduct_smul, smul_eq_mul, mul_comm]
      have hG2ne : G2 ≠ 0 := hG2pos.ne'
      rw [rrCenter, ← hbq, ← hG2, ← hsucc]
      push_cast
      rw [← e1]
      calc d * G2 * -(vecK t ⬝ᵥ gso bq (Fin.last r) / G2)
          = -(d * (vecK t ⬝ᵥ gso bq (Fin.last r) / G2 * G2)) := by ring
        _ = -(vecK t ⬝ᵥ gso bq (Fin.last r) * d) := by rw [div_mul_cancel₀ _ hG2ne]; ring
    · have hyy : ((y ⬝ᵥ y : ℤ) : ℚ) = d * D := by
        rw [← ShortestVectorLIP.LLL.vecK_dot, ← hy, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, ← hsucc]
        unfold G2 gsNormSq
        ring
      have hcs := dot_sq_le t y
      have hcsQ : ((t ⬝ᵥ y : ℤ) : ℚ) ^ 2 ≤ ((t ⬝ᵥ t : ℤ) : ℚ) * ((y ⬝ᵥ y : ℤ) : ℚ) := by
        exact_mod_cast hcs
      rw [hyy] at hcsQ
      push_cast
      nlinarith
  · -- `D τ² = ⟨t, D π⊥(t)⟩`
    obtain ⟨w, hw⟩ := ShortestVectorLIP.LLL.gsDet_smul_proj_int (K := ℚ) B (le_refl (r + 1)) t
    rw [← hbq, ← hD] at hw
    set p := ShortestVectorLIP.LLL.proj bq (r + 1) (vecK t) with hp
    -- `p ⊥ (t − p)`
    have horth : p ⬝ᵥ (vecK t - p) = 0 := by
      have hmem := ShortestVectorLIP.LLL.sub_proj_mem_span bq (le_refl (r + 1)) (vecK t)
      rw [← hp] at hmem
      rw [dotProduct_comm]
      refine ShortestVectorLIP.LLL.dot_eq_zero_of_mem_span hmem ?_
      rintro u ⟨j, rfl⟩
      rw [dotProduct_comm]
      exact ShortestVectorLIP.LLL.proj_dot_b bq (r + 1) (vecK t) (t := Fin.castLE le_rfl j) j.2
    have hpp : p ⬝ᵥ p = p ⬝ᵥ vecK t := by
      have : p ⬝ᵥ vecK t = p ⬝ᵥ p + p ⬝ᵥ (vecK t - p) := by
        rw [dotProduct_sub]; ring
      rw [this, horth, add_zero]
    have hτ : rrTau2 B t = p ⬝ᵥ p := rfl
    refine ⟨w ⬝ᵥ t, ?_, ?_, ?_⟩
    · rw [hτ, hpp, ← smul_eq_mul, ← smul_dotProduct, hw, ShortestVectorLIP.LLL.vecK_dot]
    · have h1 : (0 : ℚ) ≤ D * (p ⬝ᵥ p) :=
        mul_nonneg hDpos.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (p i))
      have h2 : D * (p ⬝ᵥ p) = ((w ⬝ᵥ t : ℤ) : ℚ) := by
        rw [hpp, ← smul_eq_mul, ← smul_dotProduct, hw, ShortestVectorLIP.LLL.vecK_dot]
      rw [h2] at h1
      exact_mod_cast h1
    · have h2 : D * (p ⬝ᵥ p) = ((w ⬝ᵥ t : ℤ) : ℚ) := by
        rw [hpp, ← smul_eq_mul, ← smul_dotProduct, hw, ShortestVectorLIP.LLL.vecK_dot]
      rw [← h2]
      -- `‖p‖² ≤ ‖t‖²`
      have hle : p ⬝ᵥ p ≤ ((t ⬝ᵥ t : ℤ) : ℚ) := by
        have hsplit : ((t ⬝ᵥ t : ℤ) : ℚ) = p ⬝ᵥ p + (vecK t - p) ⬝ᵥ (vecK t - p) := by
          rw [← ShortestVectorLIP.LLL.vecK_dot]
          have e : vecK t = p + (vecK t - p) := by abel
          conv_lhs => rw [e]
          rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm (vecK t - p) p,
            horth]
          ring
        have : (0 : ℚ) ≤ (vecK t - p) ⬝ᵥ (vecK t - p) :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg _
        linarith
      exact mul_le_mul_of_nonneg_left hle hDpos.le

/-! ## The levels of the run -/

/-- **Explicit bounds for level `n = j + 2` of `VoronoiCell`** on the reduced basis
`B' = lllInt B` (`B` with `k` linearly independent rows, `N = maxNormSq B`): `VRelevant` makes
`2ⁿ` calls of `RankReduce` on targets `B'_n c` with `‖B'_n c‖² ≤ n² 2^{k−1} N`; the list
`V_{n−1}` it uses has at most `2(2^{n−1} − 1)` vectors of squared norm at most `k 2^{k−1} N`; each
`RankReduce` runs at most `⌊√(2ⁿ)⌋ + 2` iterations and calls `CVPP(·, 2V_{n−1})` at most
`⌊√(2ⁿ)⌋ + 1` times, on targets of squared norm at most `(2n² + 2^{n+2}) 2^{k−1} N`. Inside such a
`CVPP` call on `s`, `cvppTraceZ_norm_le`, `cvpp2TraceZ_norm_le`, `depthZ_argmaxZ_le` and
`scaleOf_argmaxZ_le` bound the rounds (`⌈log₂(2‖s‖²)⌉ + 2`), the `CVPP2` iterations
(`2^{n−1}` each), the targets (`‖·‖ ≤ ‖s‖`) and the scale (`≤ ‖s‖²`). -/
theorem voronoiLevel_bounds {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {j : ℕ} (hj : j + 2 ≤ k) :
    (vRelevantZ (prefixZ (lllInt B) (j + 2)) (voronoiLevels (lllInt B) (j + 1))).length =
        2 ^ (j + 2) ∧
      (voronoiLevels (lllInt B) (j + 1)).length ≤ 2 * (2 ^ (j + 1) - 1) ∧
      (∀ v ∈ voronoiLevels (lllInt B) (j + 1),
        v ⬝ᵥ v ≤ k * (2 ^ (k - 1) * (maxNormSq B : ℤ))) ∧
      rrFuel (fun i => (2 : ℤ) • prefixZ (lllInt B) (j + 2) i) ≤ Nat.sqrt (2 ^ (j + 2)) + 2 ∧
      ∀ c ∈ bits01 (j + 2),
        (∑ i, c i • prefixZ (lllInt B) (j + 2) i) ⬝ᵥ (∑ i, c i • prefixZ (lllInt B) (j + 2) i) ≤
            (j + 2) * ((j + 2) * (2 ^ (k - 1) * (maxNormSq B : ℤ))) ∧
          (rankReduceTargets (fun i => (2 : ℤ) • prefixZ (lllInt B) (j + 2) i)
            (cvppZ (j + 1) ((voronoiLevels (lllInt B) (j + 1)).map ((2 : ℤ) • ·)))
            (∑ i, c i • prefixZ (lllInt B) (j + 2) i)).length ≤ Nat.sqrt (2 ^ (j + 2)) + 1 ∧
          ∀ s ∈ rankReduceTargets (fun i => (2 : ℤ) • prefixZ (lllInt B) (j + 2) i)
            (cvppZ (j + 1) ((voronoiLevels (lllInt B) (j + 1)).map ((2 : ℤ) • ·)))
            (∑ i, c i • prefixZ (lllInt B) (j + 2) i),
            s ⬝ᵥ s ≤
              (2 * ((j + 2) * (j + 2)) + 2 ^ (j + 4)) * (2 ^ (k - 1) * (maxNormSq B : ℤ)) := by
  set B' := lllInt B with hB'def
  have hB' : LinearIndependent ℤ B' := linearIndependent_lllInt hB
  have hred : ShortestVectorLIP.LLL.IsLLLReduced (toK B' : Fin k → Fin m → ℚ) :=
    ShortestVectorLIP.LLL.lllInt_isReduced B (ShortestVectorLIP.LLL.linearIndependent_toK_rat hB)
  set Bn := prefixZ B' (j + 2) with hBn
  have hBnLI : LinearIndependent ℤ Bn := linearIndependent_prefixZ hB' hj
  have hBnred : ShortestVectorLIP.LLL.IsLLLReduced (toK Bn : Fin (j + 2) → Fin m → ℚ) :=
    isLLLReduced_prefixZ hred hj
  obtain ⟨hnd, hmem⟩ := voronoiLevels_spec hB' (j + 1) (by omega)
  have hV : ∀ v, v ∈ voronoiLevels B' (j + 1) ↔
      toE v ∈ relevantSet (latOf (rowsE (Bn ∘ Fin.castSucc))) := by
    intro v; rw [hBn, prefixZ_castSucc]; exact hmem v
  -- the oracle of `RankReduce` is correct
  have hB2' : LinearIndependent ℤ ((fun i => (2 : ℤ) • Bn i) ∘ Fin.castSucc) :=
    (linearIndependent_two_smul hBnLI).comp _ (Fin.castSucc_injective _)
  have hV2 := mem_map_two_smul_iff (B := Bn ∘ Fin.castSucc) hV
  have hcvp : ∀ s, IsShortestIn (latOf (rowsE (fun i => (2 : ℤ) • Bn i) ∘ Fin.castSucc)) (toE s)
      (toE (cvppZ (j + 1) ((voronoiLevels B' (j + 1)).map ((2 : ℤ) • ·)) s)) :=
    fun s => (theorem_4_2 hB2' hV2 s).2.2.1
  have hsumB : ∑ i, Bn i ⬝ᵥ Bn i ≤ (j + 2) * (2 ^ (k - 1) * (maxNormSq B : ℤ)) := by
    have := sum_prefix_lllInt_le hB hj
    rw [← hB'def, ← hBn] at this
    exact_mod_cast this
  have hFuel : rrFuel (fun i => (2 : ℤ) • Bn i) ≤ Nat.sqrt (2 ^ (j + 2)) + 2 :=
    rrFuel_two_smul_le hBnLI hBnred
  have hlast : Bn (Fin.last (j + 1)) ⬝ᵥ Bn (Fin.last (j + 1)) ≤
      2 ^ (k - 1) * (maxNormSq B : ℤ) := by
    rw [hBn, prefixZ_apply _ hj]; exact lllInt_dot_le hB _
  have hN : (0 : ℤ) ≤ 2 ^ (k - 1) * (maxNormSq B : ℤ) := by positivity
  refine ⟨length_vRelevantZ _ _, ?_, fun v hv => voronoiLevels_dot_le hB (by omega) hv, hFuel,
    fun c hc => ⟨?_, ?_, ?_⟩⟩
  · -- the relevant vectors of `Λ_{n−1}`
    have := length_le_of_relevant (linearIndependent_prefixZ hB' (show j + 1 ≤ k by omega)) hnd
      fun v hv => (hmem v).mp hv
    exact this
  · have h1 := dot_sum_bits01_le Bn hc
    have h2 : ((j + 2 : ℕ) : ℤ) * ∑ i, Bn i ⬝ᵥ Bn i ≤
        ((j + 2 : ℕ) : ℤ) * ((j + 2) * (2 ^ (k - 1) * (maxNormSq B : ℤ))) :=
      mul_le_mul_of_nonneg_left hsumB (by positivity)
    push_cast at h1 h2 ⊢
    linarith
  · obtain ⟨-, -, h3, h4, -⟩ := lemma_4_7 (linearIndependent_two_smul hBnLI) hcvp
      (∑ i, c i • Bn i)
    unfold rankReduceTargets at h3 ⊢
    omega
  · intro s hs
    have h := rankReduceTargets_two_smul_dot_le hBnLI hBnred hcvp hc s hs
    have h1 : ((j + 1 : ℕ) + 1 : ℤ) * ∑ i, Bn i ⬝ᵥ Bn i ≤
        ((j + 2 : ℕ) : ℤ) * ((j + 2) * (2 ^ (k - 1) * (maxNormSq B : ℤ))) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hsumB (by positivity)
    have h2 : (2 : ℤ) ^ (j + 1 + 3) * (Bn (Fin.last (j + 1)) ⬝ᵥ Bn (Fin.last (j + 1))) ≤
        2 ^ (j + 4) * (2 ^ (k - 1) * (maxNormSq B : ℤ)) := by
      rw [show j + 1 + 3 = j + 4 by ring]
      exact mul_le_mul_of_nonneg_left hlast (by positivity)
    push_cast at h h1 ⊢
    nlinarith

end ShortestVectorLIP.MV13

end
