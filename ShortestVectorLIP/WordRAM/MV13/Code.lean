import ShortestVectorLIP.WordRAM.MV13.CostW
import ShortestVectorLIP.WordRAM.MV13.CvppW
import ShortestVectorLIP.WordRAM.MV13.VFilterW
import ShortestVectorLIP.Algorithm.VoronoiMV13

/-!
# [MV13] on the word RAM, XVII: the code of the Voronoi oracle

`WordRAM.mv13VoronoiCode : VoronoiCode Algorithm.mv13VoronoiOracle`: the program `TopW.program`
with the codes of `CVPP` (`CvppW`) and `VFilter` (`VFilterW`), which computes
`mv13VoronoiOracle.run B = MV13.mv13Run B` exactly on an integer table of `B`, within
`citedExpPolyBound 32 k s = 2^{32 k} (32 (s + 1))^{32}` instructions and cells
(`k` rows, `s = intMatSize B`). The bound runs through `X = 2^{k+6} (s + 1)²` and the bit bound
`K = 16 (s + 1)²` (`WordRAM/MV13/CostW.lean`). It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM ShortestVectorLIP.MV13 ShortestVectorLIP.WordRAM.MV13W
open ShortestVectorLIP.LLL (lllInt maxNormSq)

namespace MV13W

variable {m : ℕ}

/-! ### The codes of `CVPP` and `VFilter` -/

/-- The code of `CVPP` ([MV13, Algorithm 1]): `CvppW`, with the closed form
`2^{40} (P + 1)(N + 1)(m + 1)(b + 1)⁵`. -/
def cvppSpec : CvppSpec where
  program := CvppW.program
  time := CvppW.time
  time_mono := CvppW.time_mono
  C := 2 ^ 40
  e := 5
  time_le := CvppW.time_le
  exec := CvppW.exec

/-- The code of `VFilter` ([MV13, Algorithm 3]): `VFilterW`, with the closed form
`2^{40} (N + 1)² (m + 1)(b + 1)⁴`. -/
def vfilterSpec : VFilterSpec where
  program := VFilterW.program
  time := VFilterW.time
  time_mono := VFilterW.time_mono
  C := 2 ^ 40
  e := 4
  time_le := VFilterW.time_le
  exec := VFilterW.exec

/-! ### Sizes -/

/-- The number of rows is at most the size. -/
theorem rows_le_intMatSize {k : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) : k ≤ intMatSize B := by
  unfold intMatSize; omega

/-- The number of columns is at most the size. -/
theorem cols_le_intMatSize {k : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) : m ≤ intMatSize B := by
  unfold intMatSize; omega

/-- A squared row norm is at most `4^s`, `s = intMatSize B`. -/
theorem dot_le_four_pow {k : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) (i : Fin k) :
    B i ⬝ᵥ B i ≤ ((4 ^ intMatSize B : ℕ) : ℤ) := by
  set β := ∑ i, ∑ l, intBitSize (B i l) with hβ
  have hs : intMatSize B = k + m + β := rfl
  have hent : ∀ l, (B i l).natAbs < 2 ^ β := by
    intro l
    have h1 : intBitSize (B i l) ≤ β :=
      le_trans (Finset.single_le_sum (f := fun l' => intBitSize (B i l'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
        (Finset.single_le_sum (f := fun i' => ∑ l', intBitSize (B i' l'))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact (Algorithm.natAbs_lt_two_pow_intBitSize _).trans_le (Nat.pow_le_pow_right two_pos h1)
  have hsq : ∀ l, B i l * B i l ≤ ((4 ^ β : ℕ) : ℤ) := by
    intro l
    have h2 : (B i l).natAbs * (B i l).natAbs ≤ 4 ^ β := by
      calc (B i l).natAbs * (B i l).natAbs ≤ 2 ^ β * 2 ^ β :=
            Nat.mul_le_mul (hent l).le (hent l).le
        _ = 4 ^ β := by rw [← mul_pow]; norm_num
    have h3 : B i l * B i l = (((B i l).natAbs * (B i l).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']
    rw [h3]; exact_mod_cast h2
  have hm4 : m * 4 ^ β ≤ 4 ^ intMatSize B := by
    rw [hs, pow_add, pow_add]
    have hm : m ≤ 4 ^ m := (Nat.lt_pow_self (by norm_num)).le
    have hk : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    calc m * 4 ^ β ≤ 4 ^ m * 4 ^ β := Nat.mul_le_mul_right _ hm
      _ = 1 * 4 ^ m * 4 ^ β := by ring
      _ ≤ 4 ^ k * 4 ^ m * 4 ^ β := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
  calc B i ⬝ᵥ B i = ∑ l, B i l * B i l := rfl
    _ ≤ ∑ _l : Fin m, ((4 ^ β : ℕ) : ℤ) := Finset.sum_le_sum fun l _ => hsq l
    _ = ((m * 4 ^ β : ℕ) : ℤ) := by simp
    _ ≤ ((4 ^ intMatSize B : ℕ) : ℤ) := by exact_mod_cast hm4

/-- `maxNormSq B ≤ 4^s`, `s = intMatSize B`. -/
theorem maxNormSq_le_four_pow {k : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) :
    maxNormSq B ≤ 4 ^ intMatSize B := by
  show max 1 (Finset.univ.sup fun i => (B i ⬝ᵥ B i).toNat) ≤ _
  exact max_le (Nat.one_le_pow _ _ (by norm_num))
    (Finset.sup_le fun i _ => Int.toNat_le.mpr (dot_le_four_pow B i))

/-- The bit length of `maxNormSq B` is at most `2 s + 1`. -/
theorem log_maxNormSq_le {k : ℕ} (B : Matrix (Fin k) (Fin m) ℤ) :
    Nat.log 2 (maxNormSq B) + 1 ≤ 2 * intMatSize B + 1 := by
  have h1 := maxNormSq_le_four_pow B
  have h0 : maxNormSq B ≠ 0 := by have := ShortestVectorLIP.LLL.one_le_maxNormSq B; omega
  have h2 : maxNormSq B < 2 ^ (2 * intMatSize B + 1) := by
    have : 4 ^ intMatSize B = 2 ^ (2 * intMatSize B) := by rw [pow_mul]; norm_num
    rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow h0 h2
  omega

/-- `maxNormSq (lllInt B) ≤ 2^{k−1} maxNormSq B` for linearly independent rows. -/
theorem maxNormSq_lllInt_le {k : ℕ} {B : Matrix (Fin k) (Fin m) ℤ} (hB : LinearIndependent ℤ B) :
    maxNormSq (lllInt B) ≤ 2 ^ (k - 1) * maxNormSq B := by
  have hN1 := ShortestVectorLIP.LLL.one_le_maxNormSq B
  have hb : ∀ i, (lllInt B i ⬝ᵥ lllInt B i).toNat ≤ 2 ^ (k - 1) * maxNormSq B := fun i =>
    Int.toNat_le.mpr (by push_cast; exact lllInt_dot_le hB i)
  have h1 : 1 ≤ 2 ^ (k - 1) * maxNormSq B := by
    have := Nat.one_le_two_pow (n := k - 1); nlinarith
  show max 1 (Finset.univ.sup fun i => (lllInt B i ⬝ᵥ lllInt B i).toNat) ≤ _
  exact max_le h1 (Finset.sup_le fun i _ => hb i)

/-- The bit length of `maxNormSq (lllInt B)` is at most `2 s + k + 1`. -/
theorem log_maxNormSq_lllInt_le {k : ℕ} {B : Matrix (Fin k) (Fin m) ℤ}
    (hB : LinearIndependent ℤ B) :
    Nat.log 2 (maxNormSq (lllInt B)) + 1 ≤ 2 * intMatSize B + k + 1 := by
  have h1 := maxNormSq_lllInt_le hB
  have h2 := maxNormSq_le_four_pow B
  have h0 : maxNormSq (lllInt B) ≠ 0 := by
    have := ShortestVectorLIP.LLL.one_le_maxNormSq (lllInt B); omega
  have h3 : maxNormSq (lllInt B) < 2 ^ (2 * intMatSize B + k + 1) := by
    have e1 : 4 ^ intMatSize B = 2 ^ (2 * intMatSize B) := by rw [pow_mul]; norm_num
    have e2 : 2 ^ (k - 1) * 2 ^ (2 * intMatSize B) = 2 ^ (k - 1 + 2 * intMatSize B) := by
      rw [← pow_add]
    have e3 : 2 ^ (k - 1 + 2 * intMatSize B) < 2 ^ (2 * intMatSize B + k + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    calc maxNormSq (lllInt B) ≤ 2 ^ (k - 1) * maxNormSq B := h1
      _ ≤ 2 ^ (k - 1) * 4 ^ intMatSize B := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (k - 1 + 2 * intMatSize B) := by rw [e1, e2]
      _ < 2 ^ (2 * intMatSize B + k + 1) := e3
  have := Nat.log_lt_of_lt_pow h0 h3
  omega

/-- `|V_k| ≤ 2^{k+1}` for linearly independent rows. -/
theorem length_voronoiLevels_le {k : ℕ} {B : Matrix (Fin k) (Fin m) ℤ}
    (hB : LinearIndependent ℤ B) : (voronoiLevels (lllInt B) k).length ≤ 2 ^ (k + 1) := by
  obtain ⟨hnd, hmem⟩ := mv13Run_spec hB
  have hrun : mv13Run B = voronoiLevels (lllInt B) k := by
    simp [mv13Run, (linIndepTest_iff B).mpr hB, voronoiCellZ]
  have h := length_le_of_relevant hB hnd fun v hv => (hmem v).mp hv
  rw [hrun] at h
  have h2 : 2 * (2 ^ k - 1) ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  omega

end MV13W

/-! ### The code -/

open MV13W in
/-- **The [MV13] Voronoi oracle on the word RAM**: `TopW.program` with the codes of `CVPP` and
`VFilter`; it computes `mv13VoronoiOracle.run B = MV13.mv13Run B` exactly within
`citedExpPolyBound 32 k (intMatSize B)` instructions and cells. -/
def mv13VoronoiCode : VoronoiCode Algorithm.mv13VoronoiOracle where
  r := 400
  code := TopW.program cvppSpec vfilterSpec
  pa := TopW.pa
  beta := TopW.beta
  half := TopW.half
  frontier := TopW.frontier
  res := TopW.res
  roles_nodup := by decide
  c := 32
  run_size := fun {k m} B => by
    refine (Algorithm.mv13VoronoiOracle_run_size B).trans ?_
    unfold citedExpPolyBound
    have h1 : 2 ^ (2 * k) ≤ 2 ^ (32 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 * (intMatSize B + 1)) ^ 2 ≤ (32 * (intMatSize B + 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 : (32 * (intMatSize B + 1)) ^ 2 ≤ (32 * (intMatSize B + 1)) ^ 32 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Nat.mul_le_mul h1 (h2.trans h3)
  exec := fun {w} x {k m f} {B} hw hbeta hhalf hf hB hfit => by
    have hk := rows_le_intMatSize B
    have hm := cols_le_intMatSize B
    have hL := log_maxNormSq_le B
    have hX1 : 1 ≤ 2 ^ (k + 6) * (intMatSize B + 1) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hp6 : 64 * 2 ^ k = 2 ^ (k + 6) := by ring
    have hpk : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
    have hp2 : 2 ^ (k + 2) * 16 = 2 ^ (k + 6) := by ring
    have hp1 : 2 ^ (k + 1) * 2 = 2 ^ (k + 2) := by ring
    have hsq : intMatSize B + 1 ≤ (intMatSize B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have hsX : (intMatSize B + 1) ^ 2 ≤ 2 ^ (k + 6) * (intMatSize B + 1) ^ 2 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have hKX : 16 * (intMatSize B + 1) ^ 2 ≤ 2 ^ (k + 6) * (intMatSize B + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have hpX : 2 ^ (k + 2) ≤ 2 ^ (k + 6) * (intMatSize B + 1) ^ 2 := by
      have : 1 ≤ (intMatSize B + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc 2 ^ (k + 2) ≤ 2 ^ (k + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (k + 6) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (k + 6) * (intMatSize B + 1) ^ 2 := Nat.mul_le_mul_left _ this
    have hT := top_time_le_X hX1 (S := cvppSpec) (VS := vfilterSpec) CvppW.time_le
      VFilterW.time_le (k := k) (m := m) (s := intMatSize B)
      (L := Nat.log 2 (maxNormSq B) + 1) (L'' := 2 * intMatSize B + k + 1)
      (K := 16 * (intMatSize B + 1) ^ 2) (NV'' := 2 ^ (k + 1)) (by omega) hKX (by omega) hpX
      (by omega) (by omega) (by omega) (by omega)
    have hA := top_alloc_le_X hX1 (S := cvppSpec) (VS := vfilterSpec) CvppW.time_le
      VFilterW.time_le (k := k) (m := m) (s := intMatSize B)
      (L := Nat.log 2 (maxNormSq B) + 1) (L'' := 2 * intMatSize B + k + 1)
      (K := 16 * (intMatSize B + 1) ^ 2) (NV'' := 2 ^ (k + 1)) (by omega) hKX (by omega) hpX
      (by omega) (by omega) (by omega) (by omega)
    have hC := pow_X_le_cited k (intMatSize B)
    obtain ⟨y, hy, hres, hF₁, hF₂, hmem, hpa, hbeta', hhalf'⟩ :=
      TopW.exec cvppSpec vfilterSpec hw x (F := f) (K := 16 * (intMatSize B + 1) ^ 2)
        (L'' := 2 * intMatSize B + k + 1) (NV'' := 2 ^ (k + 1)) hbeta hhalf hf hB
        (two_Qbd_lt hk (maxNormSq_le_four_pow B)) log_maxNormSq_lllInt_le
        length_voronoiLevels_le (hfit.of_le (by omega))
    refine ⟨y, hy.mono (by omega), hres, hF₁, by omega, hmem, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hpa
    · exact hbeta'
    · exact hhalf'

end ShortestVectorLIP.WordRAM
