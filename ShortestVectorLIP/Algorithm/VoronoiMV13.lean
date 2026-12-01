import ShortestVectorLIP.MV13.VoronoiCell
import ShortestVectorLIP.Algorithm.Oracles
import ShortestVectorLIP.WordRAM.OracleContracts

/-!
# The [MV13] Voronoi oracle

The cited Voronoi cell algorithm [MV13] enters the formalization as the oracle structure
`Algorithm.VoronoiOracle` (`Algorithm/Oracles.lean`): the relevant vectors of the lattice spanned
by the rows of an integer basis, each once, relevance being Voronoi's criterion
(`Algorithm.IsRelevantInt`). This module implements it with the deterministic algorithm of
Micciancio–Voulgaris (Algorithms 1–3, Theorem 4.10 of the full version), formalized in
`ShortestVectorLIP.MV13`, so `VoronoiOracle` is no longer a hypothesis of Level F.

## The function

`mv13VoronoiOracle.run B = MV13.mv13Run B`: if the rows of `B` are linearly independent
(`MV13.linIndepTest`, all Gram–Schmidt vectors over `ℚ` nonzero), `VoronoiCell(B)`: our LLL
(`LLL.lllInt`) as `Preprocess`, `V₁ = {b₁, −b₁}`, and `V_k = VFilter(±VRelevant(B_k, V_{k−1}))`
with the repaired `VRelevant` (MV13's `RankReduce` called with the basis `2B_k`); otherwise the
empty list. The specification of `VoronoiOracle` constrains only linearly independent `B`, so
rank-deficient input need not be handled; it is answered by `[]`, which keeps the output-size
bound of `WordRAM.VoronoiCode` valid for every input.

## Main results

* `inRowLattice_iff`, `isRelevantInt_iff_mem_relevantSet`: `IsRelevantInt B v` is MV13's relevance
  (`MV13.relevantSet`, Voronoi's criterion `MV13.OnlyShortestPair`, which by `MV13.theorem_3_2` is
  MV13's own definition, the minimal set `V` with `V(Λ) = ⋂_{v ∈ V} H_v`) of `toE v` for the lattice
  `latOf (rowsE B)` of `Euclidean m`.
* `mv13VoronoiOracle : VoronoiOracle`: `nodup` and `mem_iff` from `MV13.theorem_4_10`.
* `mv13VoronoiOracle_run_size`: the output-size bound of the word-RAM contract
  `WordRAM.VoronoiCode.run_size` with `c = 2`:
  `intVecListSize (run B) ≤ citedExpPolyBound 2 k (intMatSize B) = 2^{2k} (2(s + 1))²` for
  `B : k × m`, `s = intMatSize B`. With `s` there are at most `2(2ᵏ − 1) < 2^{k+1}` relevant vectors
  (`MV13.length_le_of_relevant`), each with `‖v‖² ≤ Σᵢ ‖bᵢ‖² ≤ 4ˢ`
  (`MV13.dot_self_le_of_relevant`), so every entry has at most `s + 1` bits, and the total is at
  most `2^{k+1} (s + 1)² ≤ 2^{2k} (2(s + 1))²`.

## References

* [MV13] D. Micciancio, P. Voulgaris, *A deterministic single exponential time algorithm for most
  lattice problems based on Voronoi cell computations*, SIAM J. Comput. 42(3) (2013) 1364–1391;
  full version ECCC TR10-014 rev. 1.
-/

namespace ShortestVectorLIP.Algorithm

open ShortestVectorLIP.MV13 ShortestVectorLIP.WordRAM

/-- Membership in the row lattice as an integer combination of the rows. -/
theorem inRowLattice_iff {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℤ) (v : Fin m → ℤ) :
    InRowLattice B v ↔ ∃ c : Fin r → ℤ, v = ∑ i, c i • B i := by
  simp only [InRowLattice, Matrix.vecMul_eq_sum]

/-- **`IsRelevantInt` is MV13's relevance**: `IsRelevantInt B v` iff `toE v` is a relevant vector
of the lattice `latOf (rowsE B)` (Voronoi's criterion in `Euclidean m`). -/
theorem isRelevantInt_iff_mem_relevantSet {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℤ)
    (v : Fin m → ℤ) : IsRelevantInt B v ↔ toE v ∈ relevantSet (latOf (rowsE B)) := by
  refine Iff.trans ?_ (mem_relevantSet_rowsE_iff B v).symm
  simp only [IsRelevantInt, inRowLattice_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun u hu ⟨t, ht, hut⟩ hle => h3 u hu ⟨t, ht, ?_⟩ hle⟩
    rw [hut, two_smul, two_smul]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun u hu ⟨t, ht, hut⟩ hle => h3 u hu ⟨t, ht, ?_⟩ hle⟩
    rw [hut, two_smul, two_smul]

/-- **[MV13]** The deterministic Voronoi cell algorithm (Algorithms 1–3 and Theorem 4.10 of the full
version) as a `VoronoiOracle`: for an integer basis `B` (linearly independent rows) it lists the
relevant vectors of the lattice spanned by the rows, each once. -/
def mv13VoronoiOracle : VoronoiOracle where
  run B := mv13Run B
  nodup B hB := (mv13Run_spec hB).1
  mem_iff B hB v := by rw [(mv13Run_spec hB).2 v, isRelevantInt_iff_mem_relevantSet]

theorem mv13VoronoiOracle_run {r m : ℕ} (B : Matrix (Fin r) (Fin m) ℤ) :
    mv13VoronoiOracle.run B = mv13Run B := rfl

/-! ### The output size -/

/-- `|z| < 2^{intBitSize z}`. -/
theorem natAbs_lt_two_pow_intBitSize (z : ℤ) : z.natAbs < 2 ^ intBitSize z :=
  Nat.lt_pow_succ_log_self one_lt_two z.natAbs

/-- `|z| < 2ᵇ` gives `intBitSize z ≤ b` (for `b ≥ 1`). -/
theorem intBitSize_le_of_natAbs_lt {z : ℤ} {b : ℕ} (hb : 1 ≤ b) (h : z.natAbs < 2 ^ b) :
    intBitSize z ≤ b := by
  unfold intBitSize
  rcases Nat.eq_zero_or_pos z.natAbs with h0 | hpos
  · rw [h0, Nat.log_zero_right]; omega
  · have := Nat.log_lt_of_lt_pow hpos.ne' h
    omega

/-- The entries of a relevant vector have at most `intMatSize B + 1` bits: `|vⱼ|² ≤ ‖v‖² ≤
Σᵢ ‖bᵢ‖² ≤ km 4^{β} ≤ 4^{intMatSize B}` (`β` the total bit length of the entries of `B`). -/
theorem intBitSize_le_of_relevant {k m : ℕ} {B : Matrix (Fin k) (Fin m) ℤ}
    (hB : LinearIndependent ℤ B) {v : Fin m → ℤ}
    (hv : toE v ∈ relevantSet (latOf (rowsE B))) (j : Fin m) :
    intBitSize (v j) ≤ intMatSize B + 1 := by
  set β := ∑ i, ∑ l, intBitSize (B i l) with hβ
  have hs : intMatSize B = k + m + β := rfl
  -- every entry of `B` is below `2^β`
  have hent : ∀ i l, (B i l).natAbs < 2 ^ β := by
    intro i l
    have h1 : intBitSize (B i l) ≤ β := by
      have h2 : intBitSize (B i l) ≤ ∑ l', intBitSize (B i l') :=
        Finset.single_le_sum (f := fun l' => intBitSize (B i l')) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ l)
      have h3 : ∑ l', intBitSize (B i l') ≤ β :=
        Finset.single_le_sum (f := fun i' => ∑ l', intBitSize (B i' l')) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    exact (natAbs_lt_two_pow_intBitSize _).trans_le (Nat.pow_le_pow_right two_pos h1)
  -- `Σᵢ ‖bᵢ‖² ≤ km 4^β`
  have hsum : ∑ i, B i ⬝ᵥ B i ≤ ((k * m * 4 ^ β : ℕ) : ℤ) := by
    have h1 : ∀ i, B i ⬝ᵥ B i ≤ ((m * 4 ^ β : ℕ) : ℤ) := by
      intro i
      have : ∀ l, B i l * B i l ≤ ((4 ^ β : ℕ) : ℤ) := by
        intro l
        have h2 : (B i l).natAbs * (B i l).natAbs ≤ 4 ^ β := by
          have := hent i l
          calc (B i l).natAbs * (B i l).natAbs ≤ 2 ^ β * 2 ^ β :=
                Nat.mul_le_mul this.le this.le
            _ = 4 ^ β := by rw [← mul_pow]; norm_num
        have h3 : B i l * B i l = (((B i l).natAbs * (B i l).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Int.natAbs_mul_self']
        rw [h3]; exact_mod_cast h2
      calc B i ⬝ᵥ B i = ∑ l, B i l * B i l := rfl
        _ ≤ ∑ _l : Fin m, ((4 ^ β : ℕ) : ℤ) := Finset.sum_le_sum fun l _ => this l
        _ = ((m * 4 ^ β : ℕ) : ℤ) := by simp
    calc ∑ i, B i ⬝ᵥ B i ≤ ∑ _i : Fin k, ((m * 4 ^ β : ℕ) : ℤ) := Finset.sum_le_sum fun i _ => h1 i
      _ = ((k * m * 4 ^ β : ℕ) : ℤ) := by simp [mul_assoc]
  -- `km 4^β ≤ 4^s`
  have hkm : k * m * 4 ^ β ≤ 4 ^ intMatSize B := by
    rw [hs, pow_add, pow_add]
    have hk : k ≤ 4 ^ k := (Nat.lt_pow_self (by norm_num)).le
    have hm : m ≤ 4 ^ m := (Nat.lt_pow_self (by norm_num)).le
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hm)
  -- `|vⱼ|² ≤ ‖v‖²`
  have hvj : v j * v j ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun l => v l * v l) (fun l _ => mul_self_nonneg (v l))
      (Finset.mem_univ j)
  have hv2 := dot_self_le_of_relevant hB hv
  have hsq : (v j).natAbs * (v j).natAbs ≤ 4 ^ intMatSize B := by
    have : ((v j).natAbs * (v j).natAbs : ℤ) ≤ ((4 ^ intMatSize B : ℕ) : ℤ) := by
      rw [Int.natAbs_mul_self' (v j)]
      calc v j * v j ≤ v ⬝ᵥ v := hvj
        _ ≤ ∑ i, B i ⬝ᵥ B i := hv2
        _ ≤ ((k * m * 4 ^ β : ℕ) : ℤ) := hsum
        _ ≤ ((4 ^ intMatSize B : ℕ) : ℤ) := by exact_mod_cast hkm
    exact_mod_cast this
  have hlt : (v j).natAbs < 2 ^ (intMatSize B + 1) := by
    by_contra hge
    push Not at hge
    have h1 : 2 ^ (intMatSize B + 1) * 2 ^ (intMatSize B + 1) ≤
        (v j).natAbs * (v j).natAbs := Nat.mul_le_mul hge hge
    have h2 : 2 ^ (intMatSize B + 1) * 2 ^ (intMatSize B + 1) = 4 * 4 ^ intMatSize B := by
      rw [← mul_pow, pow_succ]; ring
    have h3 : 0 < 4 ^ intMatSize B := by positivity
    omega
  exact intBitSize_le_of_natAbs_lt (by omega) hlt

/-- **The output-size bound of the [MV13] oracle** (`WordRAM.VoronoiCode.run_size` with `c = 2`):
for every integer `k × m` matrix `B`,
`intVecListSize (run B) ≤ 2^{2k} (2 (intMatSize B + 1))²`. -/
theorem mv13VoronoiOracle_run_size {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) :
    intVecListSize (mv13VoronoiOracle.run B) ≤ citedExpPolyBound 2 k (intMatSize B) := by
  rw [mv13VoronoiOracle_run]
  set s := intMatSize B with hsdef
  have hms : m ≤ s := by rw [hsdef, intMatSize]; omega
  unfold citedExpPolyBound
  by_cases hB : LinearIndependent ℤ B
  · obtain ⟨hnd, hmem⟩ := mv13Run_spec hB
    set W := mv13Run B with hW
    -- at most `2^{k+1}` vectors
    have hlen : W.length ≤ 2 ^ (k + 1) := by
      have := length_le_of_relevant hB hnd fun v hv => (hmem v).mp hv
      have h2 : 2 * (2 ^ k - 1) ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
      omega
    -- each vector has at most `m (s + 1)` bits
    have hvec : ∀ v ∈ W, ∑ j, intBitSize (v j) ≤ m * (s + 1) := by
      intro v hv
      calc ∑ j, intBitSize (v j) ≤ ∑ _j : Fin m, (s + 1) :=
            Finset.sum_le_sum fun j _ => intBitSize_le_of_relevant hB ((hmem v).mp hv) j
        _ = m * (s + 1) := by simp
    have hsum : (W.map fun v => ∑ j, intBitSize (v j)).sum ≤ W.length * (m * (s + 1)) := by
      have := List.sum_le_length_nsmul (W.map fun v => ∑ j, intBitSize (v j)) (m * (s + 1))
        (fun x hx => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          exact hvec v hv)
      simpa using this
    have hsize : intVecListSize W ≤ W.length + m + W.length * (m * (s + 1)) := by
      unfold intVecListSize; omega
    -- `L + m + L m (s + 1) ≤ 2^{k+1} (s + 1)² ≤ 2^{2k} (2(s + 1))²`
    have h1 : W.length * (m * (s + 1)) ≤ 2 ^ (k + 1) * (s * (s + 1)) :=
      Nat.mul_le_mul hlen (Nat.mul_le_mul_right _ hms)
    have h2 : 2 ^ (k + 1) * (s + 1) ^ 2 ≤ 2 ^ (2 * k) * (2 * (s + 1)) ^ 2 := by
      have : 2 ^ (k + 1) ≤ 2 ^ (2 * k) * 4 := by
        rw [pow_succ]
        have : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right two_pos (by omega)
        omega
      calc 2 ^ (k + 1) * (s + 1) ^ 2 ≤ 2 ^ (2 * k) * 4 * (s + 1) ^ 2 :=
            Nat.mul_le_mul_right _ this
        _ = 2 ^ (2 * k) * (2 * (s + 1)) ^ 2 := by ring
    have h3 : W.length + m + W.length * (m * (s + 1)) ≤ 2 ^ (k + 1) * (s + 1) ^ 2 := by
      have h4 : s ≤ 2 ^ (k + 1) * s := Nat.le_mul_of_pos_left _ (by positivity)
      nlinarith
    omega
  · rw [mv13Run_of_not hB]
    have h1 : intVecListSize ([] : List (Fin m → ℤ)) = m := by simp [intVecListSize]
    rw [h1]
    have h2 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
    have h3 : m ≤ (2 * (s + 1)) ^ 2 := by nlinarith
    calc m ≤ (2 * (s + 1)) ^ 2 := h3
      _ ≤ 2 ^ (2 * k) * (2 * (s + 1)) ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)

end ShortestVectorLIP.Algorithm
