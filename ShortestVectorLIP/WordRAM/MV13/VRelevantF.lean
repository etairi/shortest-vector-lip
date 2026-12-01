import ShortestVectorLIP.WordRAM.MV13.TargetW
import ShortestVectorLIP.WordRAM.MV13.RRIterF

/-!
# [MV13] on the word RAM, IX: the facts behind `VRelevant`

For level `n = j + 2` of `VoronoiCell` on the reduced basis `B' = lllInt B₀` ([MV13,
Algorithm 3]), the word-RAM program of `VRelevant` runs `RankReduce` in the integer form
`MV13W.rrLoopI` on the targets `tsum (rowsOf B') idx n`, `idx < 2ⁿ`. This module collects what
the programs need for each target (`rrFacts`): the output is that of `RankReduce`, the run makes
`L < rrFuel` oracle calls with `L ≤ ⌊√(2ⁿ)⌋ + 1`, the oracle context, and the sizes; and one global
bound `Qbd k N₀` on all the integers of the run (`le_Qbd_*`). It proves no numbered lemma of the
paper; the facts come from [MV13, Lemmas 4.6–4.8, Theorem 4.2] as formalized in `MV13.Bounds`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open ShortestVectorLIP.MV13
open ShortestVectorLIP.LLL (toK gsDet lllInt maxNormSq)

variable {m : ℕ}

/-! ### Rows and bits -/

/-- Row `i` of `M`, `0` beyond the rows. -/
def rowsOf {k : ℕ} (M : Fin k → Fin m → ℤ) (i : ℕ) : Fin m → ℤ :=
  if h : i < k then M ⟨i, h⟩ else 0

/-- A row inside the range. -/
theorem rowsOf_of_lt {k : ℕ} (M : Fin k → Fin m → ℤ) {i : ℕ} (h : i < k) :
    rowsOf M i = M ⟨i, h⟩ := dite_eq_left h

/-- The target of `VRelevant` as a partial sum over the rows. -/
theorem sum_bits_prefixZ {k : ℕ} (M : Fin k → Fin m → ℤ) {n : ℕ} (hn : n ≤ k) (idx : ℕ) :
    ∑ i : Fin n, bitZ idx (i : ℕ) • prefixZ M n i = tsum (rowsOf M) idx n := by
  rw [tsum, ← Fin.sum_univ_eq_sum_range (fun i => bitZ idx i • rowsOf M i) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prefixZ_apply M hn i, rowsOf_of_lt M (lt_of_lt_of_le i.2 hn)]
  rfl

/-- The last row of a prefix. -/
theorem prefixZ_last {k : ℕ} (M : Fin k → Fin m → ℤ) {j : ℕ} (hj : j + 1 ≤ k) :
    prefixZ M (j + 1) (Fin.last j) = rowsOf M j := by
  rw [prefixZ_apply M hj, rowsOf_of_lt M (by omega)]
  rfl

/-- The top bit of an index below `2^{n+1}`. -/
theorem bitZ_top {n idx : ℕ} (h : idx < 2 ^ (n + 1)) : bitZ idx n = ((idx / 2 ^ n : ℕ) : ℤ) := by
  unfold bitZ
  congr 1
  have : idx / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h; omega
  exact Nat.mod_eq_of_lt this

/-! ### The size bound -/

/-- `2^{k−1} N`: the squared norms of the rows of the reduced basis are at most this. -/
def Ebd (k N : ℕ) : ℕ := 2 ^ (k - 1) * N

/-- **One bound on all the integers of the run**: `(k + 4)² 2^{k+4} E^{k+1}`, `E = Ebd k N`. -/
def Qbd (k N : ℕ) : ℕ := (k + 4) ^ 2 * 2 ^ (k + 4) * Ebd k N ^ (k + 1)

/-- `Ebd k N ≥ 1` for `N ≥ 1`. -/
theorem one_le_Ebd {k N : ℕ} (hN : 1 ≤ N) : 1 ≤ Ebd k N := by
  unfold Ebd; have := Nat.one_le_two_pow (n := k - 1); nlinarith

/-- `Ebd k N ≤ Qbd k N` for `N ≥ 1`. -/
theorem Ebd_le_Qbd {k N : ℕ} (hN : 1 ≤ N) : Ebd k N ≤ Qbd k N := by
  unfold Qbd
  have hE := one_le_Ebd (k := k) hN
  have h1 : Ebd k N ≤ Ebd k N ^ (k + 1) := Nat.le_self_pow (by omega) _
  have h2 : 0 < (k + 4) ^ 2 * 2 ^ (k + 4) := by positivity
  calc Ebd k N ≤ Ebd k N ^ (k + 1) := h1
    _ ≤ (k + 4) ^ 2 * 2 ^ (k + 4) * Ebd k N ^ (k + 1) := Nat.le_mul_of_pos_left _ h2

/-- A multiple `a E` with `a ≤ (k + 4)² 2^{k+4}` is at most `Qbd`. -/
theorem mul_Ebd_le_Qbd {k N a : ℕ} (hN : 1 ≤ N) (ha : a ≤ (k + 4) ^ 2 * 2 ^ (k + 4)) :
    a * Ebd k N ≤ Qbd k N := by
  unfold Qbd
  have hE := one_le_Ebd (k := k) hN
  have h1 : Ebd k N ≤ Ebd k N ^ (k + 1) := Nat.le_self_pow (by omega) _
  exact Nat.mul_le_mul ha h1

/-- A power `E^e` with `e ≤ k + 1` is at most `Qbd`. -/
theorem pow_Ebd_le_Qbd {k N e : ℕ} (hN : 1 ≤ N) (he : e ≤ k + 1) : Ebd k N ^ e ≤ Qbd k N := by
  unfold Qbd
  have hE := one_le_Ebd (k := k) hN
  have h1 : Ebd k N ^ e ≤ Ebd k N ^ (k + 1) := Nat.pow_le_pow_right (by omega) he
  have h2 : 0 < (k + 4) ^ 2 * 2 ^ (k + 4) := by positivity
  exact h1.trans (Nat.le_mul_of_pos_left _ h2)

/-- `2^k + 3 ≤ Qbd k N` for `N ≥ 1`. -/
theorem pow_le_Qbd {k N : ℕ} (hN : 1 ≤ N) : 2 ^ k + 3 ≤ Qbd k N := by
  have h : 2 ^ k + 3 ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
    have h1 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h4 : 2 ^ (k + 4) ≤ (k + 4) ^ 2 * 2 ^ (k + 4) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  calc 2 ^ k + 3 ≤ (2 ^ k + 3) * Ebd k N := Nat.le_mul_of_pos_right _ (one_le_Ebd hN)
    _ ≤ Qbd k N := mul_Ebd_le_Qbd hN h

/-! ### The rows of the reduced basis -/

/-- The rows of the reduced basis have squared norm at most `Ebd k N₀` ([LLL82, (1.12)]). -/
theorem rowsOf_dot_le {k : ℕ} {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) (i : ℕ) :
    rowsOf (lllInt B₀) i ⬝ᵥ rowsOf (lllInt B₀) i ≤ (Ebd k (maxNormSq B₀) : ℤ) := by
  unfold rowsOf
  split_ifs with h
  · have := lllInt_dot_le hB₀ ⟨i, h⟩
    unfold Ebd; push_cast; exact this
  · simp only [dotProduct_zero]; positivity

/-- The partial sums of the rows have entries at most `l Ebd`. -/
theorem tsum_entry_le {k : ℕ} {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀)
    (idx l : ℕ) (c : Fin m) :
    ((tsum (rowsOf (lllInt B₀)) idx l c).natAbs : ℤ) ≤ l * (Ebd k (maxNormSq B₀) : ℤ) := by
  induction l with
  | zero => simp [tsum]
  | succ l ih =>
    rw [tsum_succ]
    have e : (tsum (rowsOf (lllInt B₀)) idx l + bitZ idx l • rowsOf (lllInt B₀) l) c =
        tsum (rowsOf (lllInt B₀)) idx l c + bitZ idx l * rowsOf (lllInt B₀) l c := by simp
    rw [e]
    have h1 : ((tsum (rowsOf (lllInt B₀)) idx l c + bitZ idx l * rowsOf (lllInt B₀) l c).natAbs : ℤ)
        ≤ ((tsum (rowsOf (lllInt B₀)) idx l c).natAbs : ℤ) +
          ((bitZ idx l * rowsOf (lllInt B₀) l c).natAbs : ℤ) := by
      exact_mod_cast Int.natAbs_add_le _ _
    have h2 : ((bitZ idx l * rowsOf (lllInt B₀) l c).natAbs : ℤ) ≤ (Ebd k (maxNormSq B₀) : ℤ) := by
      have h3 := natAbs_entry_le (rowsOf (lllInt B₀) l) c
      have h4 := rowsOf_dot_le hB₀ l
      rcases bitZ_zero_or_one idx l with h | h
      · rw [h, zero_mul, Int.natAbs_zero]; push_cast; positivity
      · rw [h, one_mul]; linarith
    have h5 : ((l + 1 : ℕ) : ℤ) * (Ebd k (maxNormSq B₀) : ℤ) =
        (l : ℤ) * (Ebd k (maxNormSq B₀) : ℤ) + (Ebd k (maxNormSq B₀) : ℤ) := by push_cast; ring
    rw [h5]
    linarith

/-! ### The facts for one target -/

/-- **Everything `RankReduceW` needs for the target `idx`** of level `n = j + 2` (`B' = lllInt B₀`,
`V = voronoiLevels B' (j + 1)`, the oracle `cvppZ (j + 1) (2V)`, `t = tsum (rowsOf B') idx n`,
`c = bitZ idx (j + 1)`, `bₙ = rowsOf B' (j + 1)`, and integers `d`, `D` equal to the Gram
determinants `d_{n−1}`, `d_n` of the prefix): the output of `RankReduce` is the integer loop, the
run makes `L < rrFuel` calls with `L ≤ ⌊√(2ⁿ)⌋ + 1`, the oracle context, and the sizes. -/
theorem rrFacts {k : ℕ} {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) {j : ℕ}
    (hj : j + 2 ≤ k) {idx : ℕ} (hidx : idx < 2 ^ (j + 2)) {dI DI : ℤ}
    (hd : (dI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ) (j + 1))
    (hD : (DI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ)
      (j + 2)) :
    -- the output
    rankReduceZ (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i)
        (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
        (∑ i : Fin (j + 2), bitZ idx (i : ℕ) • prefixZ (lllInt B₀) (j + 2) i) =
      rrLoopI (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
        (tsum (rowsOf (lllInt B₀)) idx (j + 2)) ((2 : ℤ) • rowsOf (lllInt B₀) (j + 1))
        (bitZ idx (j + 1)) DI dI (rrFuel (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i))
        (-bitZ idx (j + 1)) (1 - bitZ idx (j + 1)) (tsum (rowsOf (lllInt B₀)) idx (j + 2)) ∧
    -- the calls
    (rrTargetsI (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
        (tsum (rowsOf (lllInt B₀)) idx (j + 2)) ((2 : ℤ) • rowsOf (lllInt B₀) (j + 1))
        (bitZ idx (j + 1)) DI dI (rrFuel (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i))
        (-bitZ idx (j + 1)) (1 - bitZ idx (j + 1))
        (tsum (rowsOf (lllInt B₀)) idx (j + 2))).length <
      rrFuel (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i) ∧
    (rrTargetsI (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
        (tsum (rowsOf (lllInt B₀)) idx (j + 2)) ((2 : ℤ) • rowsOf (lllInt B₀) (j + 1))
        (bitZ idx (j + 1)) DI dI (rrFuel (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i))
        (-bitZ idx (j + 1)) (1 - bitZ idx (j + 1))
        (tsum (rowsOf (lllInt B₀)) idx (j + 2))).length ≤ Nat.sqrt (2 ^ (j + 2)) + 1 ∧
    (∀ s ∈ rrTargetsI (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
        (tsum (rowsOf (lllInt B₀)) idx (j + 2)) ((2 : ℤ) • rowsOf (lllInt B₀) (j + 1))
        (bitZ idx (j + 1)) DI dI (rrFuel (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i))
        (-bitZ idx (j + 1)) (1 - bitZ idx (j + 1)) (tsum (rowsOf (lllInt B₀)) idx (j + 2)),
      s ⬝ᵥ s ≤ (2 * ((j + 2) * (j + 2)) + 2 ^ (j + 4)) * (Ebd k (maxNormSq B₀) : ℤ)) ∧
    -- the target and the output
    tsum (rowsOf (lllInt B₀)) idx (j + 2) ⬝ᵥ tsum (rowsOf (lllInt B₀)) idx (j + 2) ≤
      (j + 2) * ((j + 2) * (Ebd k (maxNormSq B₀) : ℤ)) ∧
    rankReduceZ (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i)
        (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
        (∑ i : Fin (j + 2), bitZ idx (i : ℕ) • prefixZ (lllInt B₀) (j + 2) i) ⬝ᵥ
      rankReduceZ (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i)
        (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
        (∑ i : Fin (j + 2), bitZ idx (i : ℕ) • prefixZ (lllInt B₀) (j + 2) i) ≤
      (j + 2) * ((j + 2) * (Ebd k (maxNormSq B₀) : ℤ)) ∧
    -- the oracle context
    LinearIndependent ℤ ((fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i) ∘ Fin.castSucc) ∧
    (∀ v, v ∈ (voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·) ↔
      toE v ∈ relevantSet (latOf (rowsE
        ((fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i) ∘ Fin.castSucc)))) := by
  set B' := lllInt B₀ with hB'def
  have hB' : LinearIndependent ℤ B' := linearIndependent_lllInt hB₀
  set Bn := prefixZ B' (j + 2) with hBn
  have hBnLI : LinearIndependent ℤ Bn := linearIndependent_prefixZ hB' hj
  obtain ⟨hlenU, -, -, -, hcs⟩ := voronoiLevel_bounds hB₀ hj
  obtain ⟨-, hmem⟩ := voronoiLevels_spec hB' (j + 1) (by omega)
  have hV : ∀ v, v ∈ voronoiLevels B' (j + 1) ↔
      toE v ∈ relevantSet (latOf (rowsE (Bn ∘ Fin.castSucc))) := by
    intro v; rw [hBn, prefixZ_castSucc]; exact hmem v
  have hB2 : LinearIndependent ℤ ((fun i => (2 : ℤ) • Bn i) ∘ Fin.castSucc) :=
    (linearIndependent_two_smul hBnLI).comp _ (Fin.castSucc_injective _)
  have hV2 := mem_map_two_smul_iff (B := Bn ∘ Fin.castSucc) hV
  have hcvp : ∀ s, IsShortestIn (latOf (rowsE (fun i => (2 : ℤ) • Bn i) ∘ Fin.castSucc)) (toE s)
      (toE (cvppZ (j + 1) ((voronoiLevels B' (j + 1)).map ((2 : ℤ) • ·)) s)) :=
    fun s => (theorem_4_2 hB2 hV2 s).2.2.1
  -- the vector of bits
  have hbits : bitsVec (j + 2) idx ∈ bits01 (j + 2) := by
    rw [bits01_eq]; exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
  have hsum : ∑ i : Fin (j + 2), bitZ idx (i : ℕ) • Bn i = tsum (rowsOf B') idx (j + 2) :=
    sum_bits_prefixZ B' hj idx
  have hlast : Bn (Fin.last (j + 1)) = rowsOf B' (j + 1) := prefixZ_last B' hj
  have hc : bitsVec (j + 2) idx (Fin.last (j + 1)) = 0 ∨
      bitsVec (j + 2) idx (Fin.last (j + 1)) = 1 := bitZ_zero_or_one _ _
  obtain ⟨hRR, hTg⟩ := rankReduceZ_two_smul_eq hBnLI
    (cvppZ (j + 1) ((voronoiLevels B' (j + 1)).map ((2 : ℤ) • ·))) hc hd hD
  have hcl : bitsVec (j + 2) idx (Fin.last (j + 1)) = bitZ idx (j + 1) := rfl
  have hsum' : ∑ i, bitsVec (j + 2) idx i • Bn i = tsum (rowsOf B') idx (j + 2) := hsum
  rw [hcl, hsum', hlast] at hRR hTg
  obtain ⟨htt, hlen, hts⟩ := hcs _ hbits
  rw [hsum'] at htt hlen hts
  rw [hTg] at hlen hts
  obtain ⟨-, hnorm, hcalls, hfuel, -⟩ := lemma_4_7 (linearIndependent_two_smul hBnLI) hcvp
    (tsum (rowsOf B') idx (j + 2))
  have hcalls' := hcalls
  unfold rankReduceTargets at hcalls'
  have hfl : ⌊rrCenter (fun i => (2 : ℤ) • Bn i) (tsum (rowsOf B') idx (j + 2))⌋ =
      -bitZ idx (j + 1) := by
    have ha := rrCenter_two_smul_sum' hBnLI (bitsVec (j + 2) idx)
    rw [hcl, hsum'] at ha
    rw [ha]
    rcases bitZ_zero_or_one idx (j + 1) with h | h <;> rw [h] <;> norm_num
  have hEdef : (2 : ℤ) ^ (k - 1) * (maxNormSq B₀ : ℤ) = (Ebd k (maxNormSq B₀) : ℤ) := by
    unfold Ebd; push_cast; ring
  refine ⟨?_, ?_, hlen, ?_, ?_, ?_, hB2, hV2⟩
  · rw [hsum]; exact hRR
  · rw [← hTg]
    exact lt_of_le_of_lt hcalls hfuel
  · intro s hs
    have := hts s hs
    rw [hEdef] at this
    linarith
  · rw [hEdef] at htt
    linarith
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [norm_sq_toE, norm_sq_toE] at h1
    have h2 : rankReduceZ (fun i => (2 : ℤ) • Bn i)
        (cvppZ (j + 1) ((voronoiLevels B' (j + 1)).map ((2 : ℤ) • ·)))
        (tsum (rowsOf B') idx (j + 2)) ⬝ᵥ rankReduceZ (fun i => (2 : ℤ) • Bn i)
        (cvppZ (j + 1) ((voronoiLevels B' (j + 1)).map ((2 : ℤ) • ·)))
        (tsum (rowsOf B') idx (j + 2)) ≤
        tsum (rowsOf B') idx (j + 2) ⬝ᵥ tsum (rowsOf B') idx (j + 2) := by exact_mod_cast h1
    rw [hsum]
    rw [hEdef] at htt
    linarith

/-- **The Gram determinants of a prefix of the reduced basis are bounded** (Hadamard): `0 < d` and
`d ≤ Ebd^e` for `d = d_e` of the prefix `B'_e`, `1 ≤ e ≤ k`. -/
theorem gsDet_prefix_le {k : ℕ} {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) {e : ℕ}
    (he : e ≤ k) {dI : ℤ}
    (hd : (dI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) e) : Fin e → Fin m → ℚ) e) :
    0 < dI ∧ dI ≤ (Ebd k (maxNormSq B₀) : ℤ) ^ e := by
  have hB' : LinearIndependent ℤ (lllInt B₀) := linearIndependent_lllInt hB₀
  have hP : LinearIndependent ℤ (prefixZ (lllInt B₀) e) := linearIndependent_prefixZ hB' he
  have hQ := ShortestVectorLIP.LLL.linearIndependent_toK_rat hP
  have hpos := ShortestVectorLIP.LLL.gsDet_pos hQ e
  have hle := ShortestVectorLIP.LLL.gsDet_le_prod_dot
    (toK (prefixZ (lllInt B₀) e) : Fin e → Fin m → ℚ)
  rw [← hd] at hpos hle
  refine ⟨by exact_mod_cast hpos, ?_⟩
  have h1 : ∏ i, (toK (prefixZ (lllInt B₀) e) : Fin e → Fin m → ℚ) i ⬝ᵥ
      (toK (prefixZ (lllInt B₀) e) : Fin e → Fin m → ℚ) i ≤
      ∏ _i : Fin e, ((Ebd k (maxNormSq B₀) : ℤ) : ℚ) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
    · rw [ShortestVectorLIP.LLL.toK_apply, ShortestVectorLIP.LLL.vecK_dot,
        prefixZ_apply _ he]
      have := lllInt_dot_le hB₀ (Fin.castLE he i)
      have h2 : ((lllInt B₀ (Fin.castLE he i) ⬝ᵥ lllInt B₀ (Fin.castLE he i) : ℤ) : ℚ) ≤
          (((2 : ℤ) ^ (k - 1) * (maxNormSq B₀ : ℤ) : ℤ) : ℚ) := by exact_mod_cast this
      unfold Ebd; push_cast at h2 ⊢; exact h2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h3 : (dI : ℚ) ≤ ((Ebd k (maxNormSq B₀) : ℤ) : ℚ) ^ e := hle.trans h1
  exact_mod_cast h3

end ShortestVectorLIP.WordRAM.MV13W
