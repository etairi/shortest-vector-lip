import ShortestVectorLIP.WordRAM.MV13.Basic
import ShortestVectorLIP.WordRAM.Linear.IsotypicKer
import ShortestVectorLIP.WordRAM.OracleContracts
import ShortestVectorLIP.MV13.VoronoiCell

/-!
# [MV13] on the word RAM: the independence test

The word-RAM implementation of the Voronoi cell algorithm of Micciancio–Voulgaris ([MV13],
`ShortestVectorLIP.MV13.mv13Run`) first tests whether the rows of its integer input
`B : Matrix (Fin k) (Fin m) ℤ` are linearly independent (`MV13.linIndepTest`, all Gram–Schmidt
vectors over `ℚ` nonzero). The program `IndepW` computes this test exactly, with an explicit
instruction bound. It proves no numbered lemma of the paper.

## Method

The test is decided by a rank computation over `ℚ`:

* Level F (`linIndepTest_iff_ratRank`): `linIndepTest B` holds iff the rational table `ratTab B` of
  the entries of `B` cast to `ℚ` has rank `k` (cslib-frontier's `ratRank`, equal to
  `Matrix.rank` by `ratRank_eq`). The proof goes through `MV13.linIndepTest_iff` (independence over
  `ℤ`), the equivalence of independence over `ℤ` and over `ℚ` for integer vectors, and Mathlib's
  `LinearIndependent.rank_matrix` and `Matrix.rank_eq_finrank_span_row`.
* The program writes a rational table of `ratTab B` (`RatTableAt`) at the frontier, every cell
  once: the natural number `1` (two cells), the header `k, m`, the `k m` entry pointers and the
  `k m` rational records (`RatAt`, two cells each: a pointer to the integer `B i j` of the input
  table, shared, and a pointer to the shared `1`). Both tables are row-major with `m` columns, so
  one loop over the flat index `i m + j` writes the pointer and the record of each entry. Then it
  runs `IsoRankW` (`WordRAM/Linear/IsotypicKer.lean`, the rank by Bareiss–Jordan elimination) on
  it, with numerators bounded by `2 ^ s`, `s = intMatSize B`, and sets `flag` to `1` iff the rank
  is `k`.

## Costs

`time s = 2 ^ 14 (s + 1) ^ 9` bounds the instructions and the cells (`cost_le`), from
`IsoKer.elimK k m s ≤ 3 (s + 1)³` and the cost functions of `ClearDenomsW` and
`BareissElimColsW`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM Cslib.LinearAlgebra

namespace IndepW

/-! ### Level F: the test as a rank -/

/-- The rational table of an integer matrix: its entries cast to `ℚ`, row by row. -/
def ratTab {k m : ℕ} (B : Fin k → Fin m → ℤ) : RatTable :=
  ⟨k, m, List.ofFn fun i : Fin k => List.ofFn fun j : Fin m => ((B i j : ℤ) : ℚ)⟩

/-- The rational table of `B` is rectangular. -/
theorem ratTab_wellFormed {k m : ℕ} (B : Fin k → Fin m → ℤ) :
    (ratTab B).WellFormed := by
  refine ⟨List.length_ofFn, fun r hr => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact List.length_ofFn

/-- The entries of the rational table of `B` are those of `B`, cast to `ℚ`. -/
theorem ratTab_entry {k m : ℕ} (B : Fin k → Fin m → ℤ) {i j : ℕ} (hi : i < k)
    (hj : j < m) : (ratTab B).entry i j = ((B ⟨i, hi⟩ ⟨j, hj⟩ : ℤ) : ℚ) := by
  have h1 : i <
      (List.ofFn fun i : Fin k => List.ofFn fun j : Fin m => ((B i j : ℤ) : ℚ)).length := by
    rw [List.length_ofFn]; exact hi
  have h2 : j < (List.ofFn fun j : Fin m => ((B ⟨i, hi⟩ j : ℤ) : ℚ)).length := by
    rw [List.length_ofFn]; exact hj
  show ((List.ofFn fun i : Fin k => List.ofFn fun j : Fin m => ((B i j : ℤ) : ℚ)).getD i
    []).getD j 0 = _
  rw [List.getD_eq_getElem _ _ h1, List.getElem_ofFn, List.getD_eq_getElem _ _ h2,
    List.getElem_ofFn]

/-- The matrix of the rational table of `B` is `B` cast to `ℚ`. -/
theorem ratTab_toMatrix {k m : ℕ} (B : Fin k → Fin m → ℤ) :
    (ratTab B).toMatrix = Matrix.of fun i j => ((B i j : ℤ) : ℚ) := by
  ext i j
  exact ratTab_entry B i.2 j.2

/-- **The test as a rank.** The rows of `B` pass `MV13.linIndepTest` iff the rational table of
`B` has rank `k`. -/
theorem linIndepTest_iff_ratRank {k m : ℕ} (B : Fin k → Fin m → ℤ) :
    MV13.linIndepTest B = true ↔ ratRank (ratTab B) = k := by
  have hQ : MV13.linIndepTest B = true ↔
      LinearIndependent ℚ (LLL.toK B : Fin k → Fin m → ℚ) := by
    rw [MV13.linIndepTest_iff]
    constructor
    · exact LLL.linearIndependent_toK_rat
    · intro h
      have h1 : LinearIndependent ℤ (LLL.toK B : Fin k → Fin m → ℚ) := h.restrict_scalars' ℤ
      have h2 : (LLL.toK B : Fin k → Fin m → ℚ) = LLL.castLin m ℚ ∘ B := rfl
      rw [h2] at h1
      exact h1.of_comp
  have hR : ratRank (ratTab B) = (Matrix.of fun i j => ((B i j : ℤ) : ℚ)).rank := by
    rw [ratRank_eq, ratTab_toMatrix]
    rfl
  rw [hQ, hR]
  constructor
  · intro h
    have := LinearIndependent.rank_matrix (M := Matrix.of fun i j => ((B i j : ℤ) : ℚ)) h
    rw [this, Fintype.card_fin]
  · intro h
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have := Matrix.rank_eq_finrank_span_row (Matrix.of fun i j => ((B i j : ℤ) : ℚ))
    rw [h] at this
    exact this

/-! ### The cells of the rational table -/

/-- The natural number `1` from its two cells. -/
theorem natAt_one_cells {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {p f : ℕ} (h0 : mem p = 1)
    (h1 : mem (p + 1) = 1) (hf : p + 2 ≤ f) : NatAt w mem p 1 f := by
  refine ⟨⟨by rw [h0, digitLen_one hw], fun i hi => ?_⟩, ?_⟩
  · rw [digitLen_one hw] at hi
    have : i = 0 := by omega
    subst this
    rw [digitsOf_one hw]
    simpa using h1
  · unfold blockEnd
    rw [digitLen_one hw]
    omega

/-- **The rational table of `B`** from the cells written by the program: the `1` at `F`, the
header `k, m` at `F + 2`, the pointer of entry `i` at `F + 4 + i` to its record at
`F + 4 + N + 2 i`, which points to the integer of the input table and to the `1`. -/
theorem ratTableAt_of_cells {w : ℕ} (hw : 2 ≤ w) {mem mem' : ℕ → ℕ} {k m F P N f : ℕ}
    {B : Fin k → Fin m → ℤ} {T : IntTable} (hT : IntTableAt w mem P T F)
    (hTk : T.numRows = k) (hTm : T.numCols = m)
    (hTB : ∀ (i : Fin k) (j : Fin m), T.entry i j = B i j) (hN : k * m = N)
    (hlow : ∀ b < F, mem' b = mem b) (h0 : mem' F = 1) (h1 : mem' (F + 1) = 1)
    (h2 : mem' (F + 2) = k) (h3 : mem' (F + 3) = m)
    (hcells : ∀ i < N, mem' (F + 4 + i) = F + 4 + N + 2 * i ∧
      mem' (F + 4 + N + 2 * i) = mem (P + 2 + i) ∧ mem' (F + 4 + N + 2 * i + 1) = F)
    (hf : F + 4 + N + N + N ≤ f) :
    RatTableAt w mem' (F + 2) (ratTab B) f := by
  obtain ⟨-, -, -, -, hTe⟩ := hT
  refine ⟨ratTab_wellFormed B, ?_, h2, ?_, fun i hi j hj => ?_⟩
  · show F + 2 + 2 + k * m ≤ f
    omega
  · show mem' (F + 2 + 1) = m
    exact h3
  · have hi' : i < k := hi
    have hj' : j < m := hj
    have hidx : i * m + j < N := by
      have h := Nat.mul_le_mul_right m (show i + 1 ≤ k by omega)
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨c₁, c₂, c₃⟩ := hcells (i * m + j) hidx
    show RatAt w mem' (mem' (F + 2 + 2 + (i * m + j))) ((ratTab B).entry i j) f
    rw [show F + 2 + 2 + (i * m + j) = F + 4 + (i * m + j) by ring, c₁, ratTab_entry B hi' hj']
    refine ⟨by omega, ?_, ?_⟩
    · rw [c₂, Rat.num_intCast]
      have e : T.entry i j = B ⟨i, hi'⟩ ⟨j, hj'⟩ := hTB ⟨i, hi'⟩ ⟨j, hj'⟩
      have h := hTe i (by omega) j (by omega)
      rw [hTm, e] at h
      exact (h.mono_mem hlow).mono (show F ≤ f by omega)
    · rw [c₃, Rat.den_intCast]
      exact natAt_one_cells hw h0 h1 (by omega)

/-- Every entry of `B` is at most `2 ^ intMatSize B` in absolute value. -/
theorem natAbs_le_two_pow_size {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) (i : Fin k)
    (j : Fin m) : (B i j).natAbs ≤ 2 ^ intMatSize B := by
  have h1 : (B i j).natAbs < 2 ^ intBitSize (B i j) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : intBitSize (B i j) ≤ ∑ j', intBitSize (B i j') :=
    Finset.single_le_sum (f := fun j' => intBitSize (B i j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h3 : ∑ j', intBitSize (B i j') ≤ ∑ i', ∑ j', intBitSize (B i' j') :=
    Finset.single_le_sum (f := fun i' => ∑ j', intBitSize (B i' j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h4 : intBitSize (B i j) ≤ intMatSize B := by unfold intMatSize; omega
  exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h4)

/-! ### Costs -/

/-- The bit-length parameter of the elimination is at most `3 (s + 1)³`. -/
theorem elimK_le {k m s : ℕ} (hk : k ≤ s) (hm : m ≤ s) :
    IsoKer.elimK k m s ≤ 3 * (s + 1) ^ 3 := by
  unfold IsoKer.elimK stageEntryBound
  obtain ⟨t, ht⟩ : ∃ t, min k m + 1 = t := ⟨_, rfl⟩
  rw [ht]
  have hts : t ≤ s + 1 := by have := min_le_left k m; omega
  have hfac : t.factorial ≤ 2 ^ (t * t) :=
    calc t.factorial ≤ t ^ t := Nat.factorial_le_pow t
      _ ≤ (2 ^ t) ^ t := Nat.pow_le_pow_left Nat.lt_two_pow_self.le t
      _ = 2 ^ (t * t) := (pow_mul 2 t t).symm
  have hB : 2 ^ ((m + 1) * s) + 1 ≤ 2 ^ ((m + 1) * s + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := (m + 1) * s)
    omega
  have hpow : (2 ^ ((m + 1) * s) + 1) ^ t ≤ 2 ^ (((m + 1) * s + 1) * t) :=
    calc (2 ^ ((m + 1) * s) + 1) ^ t ≤ (2 ^ ((m + 1) * s + 1)) ^ t := Nat.pow_le_pow_left hB t
      _ = 2 ^ (((m + 1) * s + 1) * t) := (pow_mul 2 _ t).symm
  have hE : t * t + ((m + 1) * s + 1) * t ≤ (s + 1) ^ 3 + (s + 1) := by
    have h1 : t * t ≤ (s + 1) * (s + 1) := Nat.mul_le_mul hts hts
    have h2 : ((m + 1) * s + 1) * t ≤ ((s + 1) * s + 1) * (s + 1) := by gcongr
    have h3 : (s + 1) * (s + 1) + ((s + 1) * s + 1) * (s + 1) = (s + 1) ^ 3 + (s + 1) := by ring
    omega
  have hX : t.factorial * (2 ^ ((m + 1) * s) + 1) ^ t ≤ 2 ^ ((s + 1) ^ 3 + (s + 1)) :=
    calc t.factorial * (2 ^ ((m + 1) * s) + 1) ^ t
        ≤ 2 ^ (t * t) * 2 ^ (((m + 1) * s + 1) * t) := Nat.mul_le_mul hfac hpow
      _ = 2 ^ (t * t + ((m + 1) * s + 1) * t) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((s + 1) ^ 3 + (s + 1)) := Nat.pow_le_pow_right (by norm_num) hE
  have hlog : Nat.log 2 (t.factorial * (2 ^ ((m + 1) * s) + 1) ^ t) ≤ (s + 1) ^ 3 + (s + 1) :=
    (Nat.log_mono_right hX).trans (Nat.log_pow (by norm_num) _).le
  have h3 : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

/-- The instruction bound of clearing the denominators. -/
theorem clear_time_le {k m s : ℕ} (hk : k ≤ s) (hm : m ≤ s) :
    ClearDenomsW.time k m s ≤ 837 * (s + 1) ^ 6 := by
  have hL : ClearDenomsW.size m s + 1 ≤ 2 * (s + 1) ^ 2 := by
    unfold ClearDenomsW.size
    nlinarith
  have hL2 : (ClearDenomsW.size m s + 1) ^ 2 ≤ 4 * (s + 1) ^ 4 :=
    calc (ClearDenomsW.size m s + 1) ^ 2 ≤ (2 * (s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hL 2
      _ = 4 * (s + 1) ^ 4 := by ring
  have hP : ClearDenomsW.prodTime (ClearDenomsW.size m s) ≤ 160 * (s + 1) ^ 4 := by
    unfold ClearDenomsW.prodTime
    omega
  have hE : ClearDenomsW.entryTime (ClearDenomsW.size m s) ≤ 640 * (s + 1) ^ 4 := by
    unfold ClearDenomsW.entryTime
    omega
  have e2 : (s + 1) ^ 2 ≤ (s + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : s + 1 ≤ (s + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  unfold ClearDenomsW.time
  calc _ ≤ (s + 1) * ((s + 1) * (160 * (s + 1) ^ 4 + 640 * (s + 1) ^ 4 + 4) + 17) + 16 := by
        gcongr <;> omega
    _ ≤ 837 * (s + 1) ^ 6 := by nlinarith [e2, e1]

/-- The instruction bound of the elimination over all columns. -/
theorem elimCols_time_le {k m K s : ℕ} (hk : k ≤ s) (hm : m ≤ s) (hK : K ≤ 3 * (s + 1) ^ 3) :
    BareissElimColsW.time k m m K ≤ 11426 * (s + 1) ^ 9 := by
  have hK1 : K + 1 ≤ 4 * (s + 1) ^ 3 := by
    have := Nat.one_le_pow 3 (s + 1) (by omega)
    omega
  have hE : BareissEntry.time K ≤ 11200 * (s + 1) ^ 6 := by
    unfold BareissEntry.time
    calc 700 * (K + 1) ^ 2 ≤ 700 * (4 * (s + 1) ^ 3) ^ 2 := by gcongr
      _ = 11200 * (s + 1) ^ 6 := by ring
  have hS : BareissStepW.time k m K ≤
      (s + 1) * (s + 1) * (11200 * (s + 1) ^ 6 + 22) + 50 * (s + 1) + 100 := by
    unfold BareissStepW.time
    gcongr <;> omega
  have e3 : (s + 1) ^ 3 ≤ (s + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : (s + 1) ^ 2 ≤ (s + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : s + 1 ≤ (s + 1) ^ 9 := Nat.le_self_pow (by norm_num) _
  unfold BareissElimColsW.time
  calc _ ≤ (s + 1) * ((s + 1) * (s + 1) * (11200 * (s + 1) ^ 6 + 22) + 50 * (s + 1) + 100 + 10) +
        4 * (s + 1) + 40 := by gcongr <;> omega
    _ ≤ 11426 * (s + 1) ^ 9 := by nlinarith [e3, e2, e1]

/-- The cells of clearing the denominators. -/
theorem clear_alloc_le {k m s : ℕ} (hk : k ≤ s) (hm : m ≤ s) :
    ClearDenomsW.alloc k m s ≤ 35 * (s + 1) ^ 6 := by
  have hLs : ClearDenomsW.size m s ≤ (s + 1) ^ 2 := by
    unfold ClearDenomsW.size
    nlinarith
  have hX2 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hX24 : (s + 1) ^ 2 ≤ (s + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPA : ClearDenomsW.prodAlloc (ClearDenomsW.size m s) ≤ 3 * (s + 1) ^ 4 := by
    unfold ClearDenomsW.prodAlloc
    omega
  have hEA : ClearDenomsW.entryAlloc (ClearDenomsW.size m s) ≤ 27 * (s + 1) ^ 4 := by
    unfold ClearDenomsW.entryAlloc
    have h : ClearDenomsW.size m s + 2 ≤ 3 * (s + 1) ^ 2 := by omega
    calc 3 * (ClearDenomsW.size m s + 2) ^ 2 ≤ 3 * (3 * (s + 1) ^ 2) ^ 2 := by gcongr
      _ = 27 * (s + 1) ^ 4 := by ring
  have e2 : (s + 1) ^ 2 ≤ (s + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : s + 1 ≤ (s + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  unfold ClearDenomsW.alloc ClearDenomsW.rowAlloc
  calc _ ≤ (s + 1) * (s + 1) + 2 +
        (s + 1) * ((s + 1) * (3 * (s + 1) ^ 4 + 27 * (s + 1) ^ 4) + 2) := by gcongr <;> omega
    _ ≤ 35 * (s + 1) ^ 6 := by nlinarith [e2, e1]

/-- The cells of the elimination over all columns. -/
theorem elimCols_alloc_le {k m K s : ℕ} (hk : k ≤ s) (hm : m ≤ s) (hK : K ≤ 3 * (s + 1) ^ 3) :
    BareissElimColsW.alloc k m m K ≤ 424 * (s + 1) ^ 9 := by
  have hK1 : K + 1 ≤ 4 * (s + 1) ^ 3 := by
    have := Nat.one_le_pow 3 (s + 1) (by omega)
    omega
  have hE : BareissEntry.alloc K ≤ 400 * (s + 1) ^ 6 := by
    unfold BareissEntry.alloc
    calc 25 * (K + 1) ^ 2 ≤ 25 * (4 * (s + 1) ^ 3) ^ 2 := by gcongr
      _ = 400 * (s + 1) ^ 6 := by ring
  have hS : BareissStepW.alloc k m K ≤
      (s + 1) * (s + 1) * (400 * (s + 1) ^ 6 + 1) + 3 * (s + 1) + 10 := by
    unfold BareissStepW.alloc
    gcongr <;> omega
  have e3 : (s + 1) ^ 3 ≤ (s + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : (s + 1) ^ 2 ≤ (s + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : s + 1 ≤ (s + 1) ^ 9 := Nat.le_self_pow (by norm_num) _
  unfold BareissElimColsW.alloc
  calc _ ≤ (s + 1) * ((s + 1) * (s + 1) * (400 * (s + 1) ^ 6 + 1) + 3 * (s + 1) + 10) +
        (s + 1) + 9 := by gcongr <;> omega
    _ ≤ 424 * (s + 1) ^ 9 := by nlinarith [e3, e2, e1]

/-- **The instruction bound**, also a bound on the cells allocated, for an integer matrix of size
`s = intMatSize B` (`k, m ≤ s`). -/
def time (s : ℕ) : ℕ := 2 ^ 14 * (s + 1) ^ 9

/-- `time` is monotone. -/
theorem time_mono {s s' : ℕ} (h : s ≤ s') : time s ≤ time s' := by
  unfold time
  gcongr

/-- **The closed form** of `time` (it is its own definition). -/
theorem time_le (s : ℕ) : time s ≤ 2 ^ 14 * (s + 1) ^ 9 := le_refl _

/-- **The costs fit `time`**: the rank computation of `IsoRankW` with the loop writing the
rational table (instructions), and the cells of the table with those of `IsoRankW`. -/
theorem cost_le {k m s : ℕ} (hk : k ≤ s) (hm : m ≤ s) :
    IsoRankW.time k m s + 12 * (k * m) + 31 ≤ time s ∧
      4 + 3 * (k * m) + IsoRankW.alloc k m s ≤ time s := by
  have hK := elimK_le hk hm
  have hCT := clear_time_le hk hm
  have hET := elimCols_time_le hk hm hK
  have hCA := clear_alloc_le hk hm
  have hEA := elimCols_alloc_le hk hm hK
  have hkm : k * m ≤ (s + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have e6 : (s + 1) ^ 6 ≤ (s + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : (s + 1) ^ 2 ≤ (s + 1) ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e0 : 1 ≤ (s + 1) ^ 9 := Nat.one_le_pow _ _ (by omega)
  unfold IsoRankW.time IsoRankW.alloc IsoElimW.time IsoElimW.alloc time
  constructor <;> omega

/-! ### The program -/

/-- The table of `IsoRankW` (bank register `IsoRankW.pm`). -/
abbrev rPm : Fin 160 := 120
/-- The radix of `IsoRankW` (bank register `IsoRankW.beta`). -/
abbrev rBeta : Fin 160 := 121
/-- The half width of `IsoRankW` (bank register `IsoRankW.half`). -/
abbrev rHalf : Fin 160 := 122
/-- The frontier of `IsoRankW` (bank register `IsoRankW.frontier`). -/
abbrev rFrontier : Fin 160 := 123
/-- The rank computed by `IsoRankW` (bank register `IsoRankW.rk`). -/
abbrev rRk : Fin 160 := 124
/-- Constant one. -/
abbrev one : Fin 160 := 128
/-- Constant two. -/
abbrev two : Fin 160 := 129
/-- The number `k` of rows. -/
abbrev nr : Fin 160 := 130
/-- The number `m` of columns. -/
abbrev nc : Fin 160 := 131
/-- The number `k m` of entries. -/
abbrev tot : Fin 160 := 132
/-- The address of the natural number `1`. -/
abbrev p1 : Fin 160 := 133
/-- The address of the rational table. -/
abbrev tab : Fin 160 := 134
/-- The address of the entry pointers of the rational table. -/
abbrev tb : Fin 160 := 135
/-- The address of the rational records. -/
abbrev rb : Fin 160 := 136
/-- The address of the entry pointers of the input table. -/
abbrev src : Fin 160 := 137
/-- Input: the integer table of `B` (preserved). -/
abbrev pa : Fin 160 := 150
/-- The radix (preserved). -/
abbrev beta : Fin 160 := 151
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 160 := 152
/-- The frontier. -/
abbrev frontier : Fin 160 := 153
/-- Output: `1` if the rows of `B` are linearly independent, else `0`. -/
abbrev flag : Fin 160 := 154
/-- The loop index: the flat index `i m + j` of the entry. -/
abbrev idx : Fin 160 := 155
/-- Scratch: the pointer to the integer of the entry. -/
abbrev tmp : Fin 160 := 156
/-- Scratch: the address of the record of the entry. -/
abbrev rec : Fin 160 := 157
/-- Scratch address. -/
abbrev addr : Fin 160 := 158
/-- The rank. -/
abbrev rk : Fin 160 := 159

/-- One entry: its record `[pointer to B i j, pointer to 1]` at `rb + 2 idx` and the pointer to
the record at `tb + idx`. -/
def body : Code .standard 160 := ram[
  tmp ← src + idx; tmp ← *tmp;
  rec ← rb + idx; rec ← rec + idx;
  *rec ← tmp; addr ← rec + one; *addr ← p1;
  addr ← tb + idx; *addr ← rec;
  idx ← idx + one ]

/-- The loop over the entries. -/
def loop : Code .standard 160 := .loop (.lt idx tot) body

/-- **The independence test** `MV13.linIndepTest`: the rational table of `B` at the frontier (the
`1`, the header, the entry pointers and the records), its rank (`IsoRankW`, in the bank
`0, …, 127`), and `flag = 1` iff the rank is `k`. -/
def program : Code .standard 160 := ram[
  one ← #1; two ← #2;
  nr ← *pa; addr ← pa + one; nc ← *addr; tot ← nr * nc; src ← pa + two;
  p1 ← frontier; *p1 ← one; addr ← p1 + one; *addr ← one;
  tab ← p1 + two; *tab ← nr; addr ← tab + one; *addr ← nc;
  tb ← tab + two; rb ← tb + tot; idx ← #0;
  ⟪loop⟫;
  frontier ← rb + tot; frontier ← frontier + tot;
  rPm ← tab; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪IsoRankW.program.rename (natBank (by norm_num))⟫;
  frontier ← rFrontier; rk ← rRk;
  if rk = nr then [ flag ← #1 ] else [ flag ← #0 ] ]

/-- The invariant after `j` entries, for the data `x₀` at the start of the loop: the registers
outside the body's are those of `x₀`, the cells below `F + 4` are those of `x₀`, and entry
`i < j` has its pointer at `F + 4 + i` and its record at `F + 4 + N + 2 i`. -/
def Inv (x₀ : Data 160) (F P N : ℕ) (j : ℕ) (y : Data 160) : Prop :=
  (∀ q : Fin 160, q ≠ idx → q ≠ tmp → q ≠ rec → q ≠ addr → y.regs q = x₀.regs q) ∧
    (∀ b < F + 4, y.mem b = x₀.mem b) ∧
    ∀ i < j, y.mem (F + 4 + i) = F + 4 + N + 2 * i ∧
      y.mem (F + 4 + N + 2 * i) = x₀.mem (P + 2 + i) ∧ y.mem (F + 4 + N + 2 * i + 1) = F

/-- **One entry.** -/
theorem body_step {w : ℕ} (x₀ : Data 160) {F P N : ℕ} (hsrc : x₀.regs src = P + 2)
    (hrb : x₀.regs rb = F + 4 + N) (htb : x₀.regs tb = F + 4) (hp1 : x₀.regs p1 = F)
    (hone : x₀.regs one = 1) (hPN : P + 2 + N ≤ F) (hfit : Fits w (F + 4 + N + N + N))
    (y : Data 160) (hy : Inv x₀ F P N (y.regs idx) y) (hlt : y.regs idx < N) :
    ∃ y', ExecWithin w body y y' 10 ∧ Inv x₀ F P N (y.regs idx + 1) y' ∧
      y'.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hreg, hlow, hcells⟩ := hy
  have e_src : y.regs src = P + 2 := by
    rw [hreg src (by decide) (by decide) (by decide) (by decide), hsrc]
  have e_rb : y.regs rb = F + 4 + N := by
    rw [hreg rb (by decide) (by decide) (by decide) (by decide), hrb]
  have e_tb : y.regs tb = F + 4 := by
    rw [hreg tb (by decide) (by decide) (by decide) (by decide), htb]
  have e_p1 : y.regs p1 = F := by
    rw [hreg p1 (by decide) (by decide) (by decide) (by decide), hp1]
  have e_one : y.regs one = 1 := by
    rw [hreg one (by decide) (by decide) (by decide) (by decide), hone]
  have hm : y.mem (P + 2 + j) = x₀.mem (P + 2 + j) := hlow _ (by omega)
  unfold body
  wram_exec [e_src, hj, hm, e_rb, e_one, e_p1, e_tb]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ => ?_, fun b hb => ?_, fun i hi => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hreg q h₁ h₂ h₃ h₄
  · wram_simp
    exact hlow b hb
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hij | hij
    · obtain ⟨c₁, c₂, c₃⟩ := hcells i hij
      exact ⟨by wram_simp; exact c₁, by wram_simp; exact c₂, by wram_simp; exact c₃⟩
    · subst hij
      exact ⟨by wram_simp; omega, by wram_simp, by wram_simp⟩

/-- **The independence test on the word RAM.** For an integer table of
`B : Matrix (Fin k) (Fin m) ℤ` at `pa` below the frontier `F` (`IntMatTableAt`), the radix in
`beta` and `w / 2` in `half`, the program sets `flag` to `1` if `MV13.linIndepTest B` holds and
to `0` otherwise, within `time (intMatSize B)` instructions and cells. Memory below `F`, `pa`,
`beta` and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {k m F : ℕ} {B : Matrix (Fin k) (Fin m) ℤ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpa : IntMatTableAt w x.mem (x.regs pa) B F)
    (hfit : Fits w (F + time (intMatSize B))) :
    ∃ y, ExecWithin w program x y (time (intMatSize B)) ∧
      y.regs flag = (if MV13.linIndepTest B then 1 else 0) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + time (intMatSize B) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hP] at hpa ⊢
  obtain ⟨T, ⟨hTwf, hTsz, hTr, hTc, hTe⟩, hTk, hTm, hTB⟩ := hpa
  have hbits := natAbs_le_two_pow_size B
  obtain ⟨s, hs⟩ : ∃ s, intMatSize B = s := ⟨_, rfl⟩
  rw [hs] at hfit hbits ⊢
  have hks : k ≤ s := by rw [← hs]; unfold intMatSize; omega
  have hms : m ≤ s := by rw [← hs]; unfold intMatSize; omega
  obtain ⟨hcT, hcA⟩ := cost_le hks hms
  obtain ⟨N, hN⟩ : ∃ N, k * m = N := ⟨_, rfl⟩
  rw [hN] at hcT hcA
  have hPN : P + 2 + N ≤ F := by rw [← hN, ← hTk, ← hTm]; exact hTsz
  have hfF : Fits w (F + 4 + N + N + N) := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hk' : x.mem P = k := by rw [hTr, hTk]
  have hm' : x.mem (P + 1) = m := by rw [hTc, hTm]
  unfold program
  wram_exec [hP, hk', hm', hN, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have k₁ : x₁.regs src = P + 2 ∧ x₁.regs rb = F + 4 + N ∧ x₁.regs tb = F + 4 ∧
      x₁.regs p1 = F ∧ x₁.regs one = 1 ∧ x₁.regs idx = 0 ∧ x₁.regs tot = N ∧
      x₁.regs tab = F + 2 ∧ x₁.regs nr = k ∧ x₁.regs pa = P ∧ x₁.regs beta = radix w ∧
      x₁.regs half = w / 2 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hP, hf, hk', hm', hN, hbeta, hhalf]
  obtain ⟨k₁src, k₁rb, k₁tb, k₁p1, k₁one, k₁idx, k₁tot, k₁tab, k₁nr, k₁pa, k₁β, k₁h⟩ := k₁
  have c₁ : x₁.mem F = 1 ∧ x₁.mem (F + 1) = 1 ∧ x₁.mem (F + 2) = k ∧ x₁.mem (F + 3) = m ∧
      ∀ b < F, x₁.mem b = x.mem b := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, fun b hb => ?_⟩ <;> wram_simp [hP, hf, hk', hm', hN]
  obtain ⟨c₁0, c₁1, c₁2, c₁3, c₁low⟩ := c₁
  have hI : Inv x₁ F P N (x₁.regs idx) x₁ := by
    rw [k₁idx]
    exact ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := idx) (limit := tot) (N := N)
    (T := 10) (body := body) (Inv x₁ F P N)
    (fun y hy => by rw [hy.1 tot (by decide) (by decide) (by decide) (by decide), k₁tot])
    (fun y hy hlt => body_step x₁ k₁src k₁rb k₁tb k₁p1 k₁one hPN hfF y hy hlt)
    (by omega) hI
  rw [k₁idx, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hreg, hlow, hcells⟩ := hyI
  have e : y.regs rb = F + 4 + N ∧ y.regs tot = N ∧ y.regs tab = F + 2 ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs nr = k ∧ y.regs pa = P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rwa [hreg _ (by decide) (by decide) (by decide) (by decide)])
  obtain ⟨e_rb, e_tot, e_tab, e_β, e_h, e_nr, e_pa⟩ := e
  have hM : RatTableAt w y.mem (F + 2) (ratTab B) (F + 4 + N + N + N) :=
    ratTableAt_of_cells hw ⟨hTwf, hTsz, hTr, hTc, hTe⟩ hTk hTm hTB hN
      (fun b hb => by rw [hlow b (by omega), c₁low b hb])
      (by rw [hlow F (by omega), c₁0]) (by rw [hlow (F + 1) (by omega), c₁1])
      (by rw [hlow (F + 2) (by omega), c₁2]) (by rw [hlow (F + 3) (by omega), c₁3])
      (fun i hi => by
        obtain ⟨d₁, d₂, d₃⟩ := hcells i hi
        exact ⟨d₁, by rw [d₂, c₁low _ (by omega)], d₃⟩)
      le_rfl
  have hb : ∀ i < (ratTab B).numRows, ∀ j < (ratTab B).numCols,
      ((ratTab B).entry i j).num.natAbs ≤ 2 ^ s ∧ ((ratTab B).entry i j).den ≤ 2 ^ s := by
    intro i hi j hj
    rw [ratTab_entry B hi hj, Rat.num_intCast, Rat.den_intCast]
    exact ⟨hbits _ _, Nat.one_le_two_pow⟩
  have hTI : IsoRankW.time (ratTab B).numRows (ratTab B).numCols s = IsoRankW.time k m s := rfl
  have hAI : IsoRankW.alloc (ratTab B).numRows (ratTab B).numCols s = IsoRankW.alloc k m s :=
    rfl
  wram_exec [e_rb, e_tot, e_tab, e_β, e_h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  wram_call (IsoRankW.exec_rename (natBank (k := 128) (n := 160) (by norm_num))
    (natBank_injective _) hw x₂ (M := ratTab B) (b := s) (f := F + 4 + N + N + N)
    (by subst hx₂; wram_simp [e_β]) (by subst hx₂; wram_simp [e_h])
    (by subst hx₂; wram_simp [e_rb, e_tot]) (by subst hx₂; wram_simp [e_tab]; exact hM) hb
    (hfit.of_le (by omega)))
    with y₂ ⟨hrk₂, hlo₂, hhi₂, hmem₂, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rFrontier = F' := ⟨_, rfl⟩
  have hrk₂' : y₂.regs rRk = ratRank (ratTab B) := hrk₂
  replace hlo₂ : F + 4 + N + N + N ≤ F₂ := hF₂ ▸ hlo₂
  replace hhi₂ : F₂ ≤ F + 4 + N + N + N + IsoRankW.alloc k m s := hF₂ ▸ hhi₂
  have g₂ : ∀ q : Fin 160, 128 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs nr = k ∧ y₂.regs pa = P ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hx₂; wram_simp [e_nr, e_pa, e_β, e_h])
  obtain ⟨k₂nr, k₂pa, k₂β, k₂h⟩ := k₂
  have hm₂ : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hlow a (by omega), c₁low a ha]
  by_cases hc : ratRank (ratTab B) = k
  · have hT : MV13.linIndepTest B = true := (linIndepTest_iff_ratRank B).mpr hc
    wram_exec [hF₂, hrk₂', k₂nr, hc]
    refine ⟨by wram_simp; exact (ite_eq_left hT).symm, by wram_simp; omega,
      by wram_simp; omega,
      fun a ha => by wram_simp; exact hm₂ a ha, by wram_simp [k₂pa], by wram_simp [k₂β],
      by wram_simp [k₂h]⟩
  · have hT : ¬MV13.linIndepTest B = true := fun h => hc ((linIndepTest_iff_ratRank B).mp h)
    wram_exec [hF₂, hrk₂', k₂nr, hc]
    refine ⟨by wram_simp; exact (ite_eq_right hT).symm, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hm₂ a ha, by wram_simp [k₂pa],
      by wram_simp [k₂β], by wram_simp [k₂h]⟩

/-- `IndepW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 160 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k m F : ℕ} {B : Matrix (Fin k) (Fin m) ℤ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hpa : IntMatTableAt w x.mem (x.regs (g pa)) B F)
    (hfit : Fits w (F + time (intMatSize B))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (intMatSize B)) ∧
      y.regs (g flag) = (if MV13.linIndepTest B then 1 else 0) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + time (intMatSize B) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end IndepW

end ShortestVectorLIP.WordRAM.MV13W

