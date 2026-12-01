import ShortestVectorLIP.WordRAM.IQS.BlowupPencil
import ShortestVectorLIP.WordRAM.IQS.EvConst
import ShortestVectorLIP.WordRAM.IQS.FinderW
import ShortestVectorLIP.WordRAM.IQS.FormsFInc

/-!
# [IQS18] on the word RAM: the search for `λ` of the rank increment

The rank increment of the [IQS18]-based shrunk-subspace oracle ([IQS18] Thm. 5.1; [IQS17] Algorithm 2, lines 24–25,
`incrementFromPath`) searches, for the matrices `A' = A₀ ⊗ I_{d'}` and `C'` (the path pencil), the first scalar `λ` of a
list `S` with `rk (A' + λ C') > r`: `findLambda F.rk (A₀ ⊗ₖ 1) C' r S`. For `S = {0, …, k − 1}` (`natScalars N` is
`k = N + 2`) the search is a loop over the natural numbers `c < k` (`findLambda_range_map`, `FormsFInc.lean`). This
module runs it on the word RAM. It proves no numbered lemma of the paper.

## The program (`FindLambdaW`, 136 registers)

The flag `0`; then for `c = 0, …, k − 1`, while the flag is `0`: the rational `c` (`RatOfWordW`, bank `0, …, 23`), the
pencil `A₀ ⊗ₖ I_{d'} + c • C` (`PencilW`, bank `0, …, 100`), its rank by the Bareiss finder (`FinderW`, bank
`0, …, 119`), and, if `r` is smaller than the rank, the flag `1` and the address of the pencil in `res`. The rounds after
the first success only advance the counter.

## Costs

For `a = card α`, `b = card β` and every entry of `A₀`, `C` and of the pencils of at most `K` bits (the rational `c` has
at most `k + 2` bits, `ratBits_natCast_le`), one round costs at most
`iterTime a b d' k K = RatOfWordW.time k + PencilW.time a b d' (K + k + 2) (K + k + 2) + FinderW.time (a d') (b d') K + 30`
instructions and `iterAlloc a b d' k K` cells, and the program
`time a b d' k K = k (iterTime a b d' k K + 2) + 10` instructions and `alloc a b d' k K = k iterAlloc a b d' k K + k + 1`
cells, with the closed forms `time ≤ 270000 (a + 1)(b + 1)⁶(d' + 1)⁷(k + 1)⁴(K + 1)³` and
`alloc ≤ 4400 (a + 1)(b + 1)⁶(d' + 1)⁷(k + 1)³(K + 1)²`.

## Main results

* `FindLambdaW.exec`, `FindLambdaW.exec_rename`: the flag and the pencil of `findLambda`.
* `FindLambdaW.time_mono`, `alloc_mono`, `time_le`, `alloc_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Kronecker Matrix

namespace FindLambdaW

/-! ### Registers and program -/

/-- `RatOfWordW.vv` in its bank. -/
abbrev rVv : Fin 136 := 20
/-- `RatOfWordW.beta` in its bank. -/
abbrev rBeta : Fin 136 := 21
/-- `RatOfWordW.frontier` in its bank. -/
abbrev rFrontier : Fin 136 := 22
/-- `RatOfWordW.res` in its bank. -/
abbrev rRes : Fin 136 := 23
/-- `PencilW.pA` in its bank. -/
abbrev nA : Fin 136 := 77
/-- `PencilW.pC` in its bank. -/
abbrev nC : Fin 136 := 78
/-- `PencilW.pc` in its bank. -/
abbrev nc : Fin 136 := 79
/-- `PencilW.dp` in its bank. -/
abbrev nDp : Fin 136 := 80
/-- `PencilW.beta` in its bank. -/
abbrev nBeta : Fin 136 := 81
/-- `PencilW.half` in its bank. -/
abbrev nHalf : Fin 136 := 82
/-- `PencilW.frontier` in its bank. -/
abbrev nFrontier : Fin 136 := 83
/-- `PencilW.res` in its bank. -/
abbrev nRes : Fin 136 := 84
/-- `FinderW.pm` in its bank. -/
abbrev fPm : Fin 136 := 111
/-- `FinderW.beta` in its bank. -/
abbrev fBeta : Fin 136 := 112
/-- `FinderW.half` in its bank. -/
abbrev fHalf : Fin 136 := 113
/-- `FinderW.frontier` in its bank. -/
abbrev fFrontier : Fin 136 := 114
/-- `FinderW.res` in its bank. -/
abbrev fRes : Fin 136 := 115
/-- `FinderW.rk` in its bank. -/
abbrev fRk : Fin 136 := 116
/-- Input: the matrix `A₀` (`FMatAt`; preserved). -/
abbrev pa : Fin 136 := 120
/-- Input: the matrix `C` (`FMatAt`; preserved). -/
abbrev pc : Fin 136 := 121
/-- Input: the rank `r` to exceed (preserved). -/
abbrev rr : Fin 136 := 122
/-- Input: the number `k` of scalars `0, …, k − 1` (preserved). -/
abbrev kk : Fin 136 := 123
/-- Input: the blow-up size `d'` (preserved). -/
abbrev dp : Fin 136 := 124
/-- The radix (preserved). -/
abbrev beta : Fin 136 := 125
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 136 := 126
/-- The frontier. -/
abbrev frontier : Fin 136 := 127
/-- Output: the address of the pencil `A₀ ⊗ₖ I + λ • C` (if the flag is `1`). -/
abbrev res : Fin 136 := 128
/-- Output: `1` if a scalar was found, `0` otherwise. -/
abbrev flag : Fin 136 := 129
/-- The scalar `c` of the round. -/
abbrev cc : Fin 136 := 130
/-- Constant one. -/
abbrev one : Fin 136 := 131
/-- Constant zero. -/
abbrev zero : Fin 136 := 132
/-- The address of the rational `c`. -/
abbrev pr : Fin 136 := 133
/-- The address of the pencil of the round. -/
abbrev pp : Fin 136 := 134
/-- Scratch. -/
abbrev t : Fin 136 := 135

/-- One round: if no scalar was found yet, the rational `c`, the pencil `A₀ ⊗ₖ I + c • C`, its rank, and the test
`r < rank`; then the next `c`. -/
def body : Code .standard 136 := ram[
  if flag = zero then [
    rVv ← cc; rBeta ← beta; rFrontier ← frontier;
    ⟪RatOfWordW.program.rename (natBank (by norm_num))⟫;
    pr ← rRes; frontier ← rFrontier;
    nA ← pa; nC ← pc; nc ← pr; nDp ← dp; nBeta ← beta; nHalf ← half; nFrontier ← frontier;
    ⟪PencilW.program.rename (natBank (by norm_num))⟫;
    pp ← nRes; frontier ← nFrontier;
    fPm ← pp; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
    ⟪FinderW.program.rename (natBank (by norm_num))⟫;
    frontier ← fFrontier; t ← fRk;
    if rr < t then [ flag ← one; res ← pp ] else [ t ← t ] ]
  else [ t ← t ];
  cc ← cc + one ]

/-- **The search for `λ` on the word RAM**: the flag `0`, then `body` for `c = 0, …, k − 1`. -/
def program : Code .standard 136 := ram[
  one ← #1; zero ← #0; flag ← #0; res ← #0; cc ← #0;
  while cc < kk do [ ⟪body⟫ ] ]

/-! ### Costs -/

/-- The bit (and digit) bound of the inputs of the pencil: the entries of `A₀` and `C`, and the rational `c < k`. -/
def bits (K k : ℕ) : ℕ := K + k + 2

/-- The instruction bound of one round, for `a = card α`, `b = card β`. -/
def iterTime (a b d' k K : ℕ) : ℕ :=
  RatOfWordW.time k + PencilW.time a b d' (bits K k) (bits K k) + FinderW.time (a * d') (b * d') K + 30

/-- The cells allocated by one round. -/
def iterAlloc (a b d' k K : ℕ) : ℕ :=
  RatOfWordW.alloc k + PencilW.alloc a b d' (bits K k) (bits K k) + FinderW.alloc (a * d') (b * d') K

/-- The instruction bound. -/
def time (a b d' k K : ℕ) : ℕ := k * (iterTime a b d' k K + 2) + 10

/-- The cells allocated at the frontier. -/
def alloc (a b d' k K : ℕ) : ℕ := k * iterAlloc a b d' k K + k + 1

/-- `bits` is monotone. -/
theorem bits_mono {K K' k k' : ℕ} (hK : K ≤ K') (hk : k ≤ k') : bits K k ≤ bits K' k' := by
  unfold bits; omega

/-- `iterTime` is monotone. -/
theorem iterTime_mono {a a' b b' e e' k k' K K' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') (hk : k ≤ k')
    (hK : K ≤ K') : iterTime a b e k K ≤ iterTime a' b' e' k' K' := by
  unfold iterTime
  have h₁ : RatOfWordW.time k ≤ RatOfWordW.time k' := by unfold RatOfWordW.time; omega
  have h₂ := PencilW.time_mono ha hb he (bits_mono hK hk) (bits_mono hK hk)
  have h₃ := FinderW.time_mono (Nat.mul_le_mul ha he) (Nat.mul_le_mul hb he) hK
  omega

/-- `iterAlloc` is monotone. -/
theorem iterAlloc_mono {a a' b b' e e' k k' K K' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') (hk : k ≤ k')
    (hK : K ≤ K') : iterAlloc a b e k K ≤ iterAlloc a' b' e' k' K' := by
  unfold iterAlloc
  have h₁ : RatOfWordW.alloc k ≤ RatOfWordW.alloc k' := by unfold RatOfWordW.alloc; omega
  have h₂ := PencilW.alloc_mono ha hb he (bits_mono hK hk) (bits_mono hK hk)
  have h₃ := FinderW.alloc_mono (Nat.mul_le_mul ha he) (Nat.mul_le_mul hb he) hK
  omega

/-- `time` is monotone. -/
theorem time_mono {a a' b b' e e' k k' K K' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') (hk : k ≤ k')
    (hK : K ≤ K') : time a b e k K ≤ time a' b' e' k' K' := by
  unfold time
  have := Nat.mul_le_mul hk (Nat.add_le_add_right (iterTime_mono ha hb he hk hK) 2)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {a a' b b' e e' k k' K K' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') (hk : k ≤ k')
    (hK : K ≤ K') : alloc a b e k K ≤ alloc a' b' e' k' K' := by
  unfold alloc
  have := Nat.mul_le_mul hk (iterAlloc_mono ha hb he hk hK)
  omega

/-! ### Closed forms -/

/-- `(x y + 1) ≤ (x + 1)(y + 1)`. -/
private theorem mul_add_one_le (x y : ℕ) : x * y + 1 ≤ (x + 1) * (y + 1) := by
  have e : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
  omega

/-- `K + k + 3 ≤ 3 (K + 1)(k + 1)`. -/
private theorem bits_add_one_le (K k : ℕ) : bits K k + 1 ≤ 3 * ((K + 1) * (k + 1)) := by
  unfold bits
  have e : (K + 1) * (k + 1) = K * k + K + k + 1 := by ring
  omega

/-- **Closed form of one round.** -/
theorem iterTime_le (a b e k K : ℕ) :
    iterTime a b e k K ≤ 260000 * ((a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 3 * (K + 1) ^ 3) := by
  obtain ⟨A, hA⟩ : ∃ v, a + 1 = v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ v, b + 1 = v := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ v, e + 1 = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, k + 1 = v := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hE1 : 1 ≤ E := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hR1 : 1 ≤ R := by omega
  rw [hA, hB, hE, hQ, hR]
  obtain ⟨X, hX⟩ : ∃ v, A * B ^ 6 * E ^ 7 * Q ^ 3 * R ^ 3 = v := ⟨_, rfl⟩
  have hB6 : B ≤ B ^ 6 := Nat.le_self_pow (by norm_num) B
  have hE27 : E ^ 2 ≤ E ^ 7 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hE7 : E ≤ E ^ 7 := Nat.le_self_pow (by norm_num) E
  have hQ3 : Q ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) Q
  have hR23 : R ^ 2 ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hpos : ∀ x : ℕ, 1 ≤ x → ∀ n : ℕ, 1 ≤ x ^ n := fun x hx n => Nat.one_le_pow _ _ hx
  -- the rational `c`
  have h₁ : RatOfWordW.time k ≤ 38 * X := by
    have : Q ≤ X := by
      rw [← hX]
      calc Q ≤ Q ^ 3 := hQ3
        _ = 1 * 1 * 1 * Q ^ 3 * 1 := by ring
        _ ≤ A * B ^ 6 * E ^ 7 * Q ^ 3 * R ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA1 (hpos B hB1 6)) (hpos E hE1 7)) le_rfl)
            (hpos R hR1 3)
    unfold RatOfWordW.time; omega
  -- the pencil
  have h₂ : PencilW.time a b e (bits K k) (bits K k) ≤ 216540 * X := by
    have hp := PencilW.time_le a b e (bits K k) (bits K k)
    have hb3 : bits K k + 1 ≤ 3 * (R * Q) := by rw [← hR, ← hQ]; exact bits_add_one_le K k
    obtain ⟨Z, hZ⟩ : ∃ v, bits K k + 1 = v := ⟨_, rfl⟩
    rw [hZ, hA, hB, hE] at hp
    rw [hZ] at hb3
    have hZ3 : Z * Z ^ 2 ≤ 27 * (R ^ 3 * Q ^ 3) := by
      calc Z * Z ^ 2 = Z ^ 3 := by ring
        _ ≤ (3 * (R * Q)) ^ 3 := Nat.pow_le_pow_left hb3 3
        _ = 27 * (R ^ 3 * Q ^ 3) := by ring
    have hrest : A * B * E ^ 2 * (R ^ 3 * Q ^ 3) ≤ X := by
      rw [← hX]
      calc A * B * E ^ 2 * (R ^ 3 * Q ^ 3) = A * B * E ^ 2 * Q ^ 3 * R ^ 3 := by ring
        _ ≤ A * B ^ 6 * E ^ 7 * Q ^ 3 * R ^ 3 := by gcongr
    calc PencilW.time a b e (bits K k) (bits K k) ≤ 8020 * (A * B * E ^ 2) * (Z * Z ^ 2) := hp
      _ ≤ 8020 * (A * B * E ^ 2) * (27 * (R ^ 3 * Q ^ 3)) := Nat.mul_le_mul_left _ hZ3
      _ = 216540 * (A * B * E ^ 2 * (R ^ 3 * Q ^ 3)) := by ring
      _ ≤ 216540 * X := Nat.mul_le_mul_left _ hrest
  -- the finder
  have h₃ : FinderW.time (a * e) (b * e) K ≤ 36000 * X := by
    have hf := FinderW.time_le (a * e) (b * e) K
    have hae : a * e + 1 ≤ A * E := by rw [← hA, ← hE]; exact mul_add_one_le a e
    have hbe : b * e + 1 ≤ B * E := by rw [← hB, ← hE]; exact mul_add_one_le b e
    rw [hR] at hf
    obtain ⟨U, hU⟩ : ∃ v, a * e + 1 = v := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ v, b * e + 1 = v := ⟨_, rfl⟩
    rw [hU, hV] at hf
    rw [hU] at hae
    rw [hV] at hbe
    have hrest : U * V ^ 6 * R ^ 2 ≤ X := by
      rw [← hX]
      calc U * V ^ 6 * R ^ 2 ≤ (A * E) * (B * E) ^ 6 * R ^ 3 := by gcongr
        _ = A * B ^ 6 * E ^ 7 * 1 * R ^ 3 := by ring
        _ ≤ A * B ^ 6 * E ^ 7 * Q ^ 3 * R ^ 3 := by gcongr; exact hpos Q hQ1 3
    calc FinderW.time (a * e) (b * e) K ≤ 36000 * U * V ^ 6 * R ^ 2 := hf
      _ = 36000 * (U * V ^ 6 * R ^ 2) := by ring
      _ ≤ 36000 * X := Nat.mul_le_mul_left _ hrest
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold iterTime
  omega

/-- **Closed form of `time`.** `FindLambdaW.time a b d' k K ≤ 270000 (a + 1)(b + 1)⁶(d' + 1)⁷(k + 1)⁴(K + 1)³`. -/
theorem time_le (a b e k K : ℕ) :
    time a b e k K ≤ 270000 * (a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 4 * (K + 1) ^ 3 := by
  have h := iterTime_le a b e k K
  obtain ⟨X, hX⟩ : ∃ v, (a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 3 * (K + 1) ^ 3 = v := ⟨_, rfl⟩
  rw [hX] at h
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : 270000 * (a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 4 * (K + 1) ^ 3 = 270000 * ((k + 1) * X) := by
    rw [← hX]; ring
  rw [e₁]
  unfold time
  have h₂ : k * (iterTime a b e k K + 2) ≤ k * (260002 * X) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : k * (260002 * X) = 260002 * (k * X) := by ring
  have e₃ : 270000 * ((k + 1) * X) = 270000 * (k * X) + 270000 * X := by ring
  omega

/-- **Closed form of one round's allocation.** -/
theorem iterAlloc_le (a b e k K : ℕ) :
    iterAlloc a b e k K ≤ 4300 * ((a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 2 * (K + 1) ^ 2) := by
  obtain ⟨A, hA⟩ : ∃ v, a + 1 = v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ v, b + 1 = v := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ v, e + 1 = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, k + 1 = v := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hE1 : 1 ≤ E := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hR1 : 1 ≤ R := by omega
  rw [hA, hB, hE, hQ, hR]
  obtain ⟨X, hX⟩ : ∃ v, A * B ^ 6 * E ^ 7 * Q ^ 2 * R ^ 2 = v := ⟨_, rfl⟩
  have hB6 : B ≤ B ^ 6 := Nat.le_self_pow (by norm_num) B
  have hE27 : E ^ 2 ≤ E ^ 7 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hQ2 : Q ≤ Q ^ 2 := Nat.le_self_pow (by norm_num) Q
  have hpos : ∀ x : ℕ, 1 ≤ x → ∀ n : ℕ, 1 ≤ x ^ n := fun x hx n => Nat.one_le_pow _ _ hx
  have h₁ : RatOfWordW.alloc k ≤ 7 * X := by
    have : Q ≤ X := by
      rw [← hX]
      calc Q ≤ Q ^ 2 := hQ2
        _ = 1 * 1 * 1 * Q ^ 2 * 1 := by ring
        _ ≤ A * B ^ 6 * E ^ 7 * Q ^ 2 * R ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA1 (hpos B hB1 6)) (hpos E hE1 7)) le_rfl)
            (hpos R hR1 2)
    unfold RatOfWordW.alloc; omega
  have h₂ : PencilW.alloc a b e (bits K k) (bits K k) ≤ 2916 * X := by
    have hp := PencilW.alloc_le a b e (bits K k) (bits K k)
    have hb3 : bits K k + 1 ≤ 3 * (R * Q) := by rw [← hR, ← hQ]; exact bits_add_one_le K k
    obtain ⟨Z, hZ⟩ : ∃ v, bits K k + 1 = v := ⟨_, rfl⟩
    rw [hZ, hA, hB, hE] at hp
    rw [hZ] at hb3
    have hZ2 : Z * Z ≤ 9 * (R ^ 2 * Q ^ 2) := by
      calc Z * Z ≤ (3 * (R * Q)) * (3 * (R * Q)) := Nat.mul_le_mul hb3 hb3
        _ = 9 * (R ^ 2 * Q ^ 2) := by ring
    have hrest : A * B * E ^ 2 * (R ^ 2 * Q ^ 2) ≤ X := by
      rw [← hX]
      calc A * B * E ^ 2 * (R ^ 2 * Q ^ 2) = A * B * E ^ 2 * Q ^ 2 * R ^ 2 := by ring
        _ ≤ A * B ^ 6 * E ^ 7 * Q ^ 2 * R ^ 2 := by gcongr
    calc PencilW.alloc a b e (bits K k) (bits K k) ≤ 324 * (A * B * E ^ 2) * (Z * Z) := hp
      _ ≤ 324 * (A * B * E ^ 2) * (9 * (R ^ 2 * Q ^ 2)) := Nat.mul_le_mul_left _ hZ2
      _ = 2916 * (A * B * E ^ 2 * (R ^ 2 * Q ^ 2)) := by ring
      _ ≤ 2916 * X := Nat.mul_le_mul_left _ hrest
  have h₃ : FinderW.alloc (a * e) (b * e) K ≤ 1300 * X := by
    have hf := FinderW.alloc_le (a * e) (b * e) K
    have hae : a * e + 1 ≤ A * E := by rw [← hA, ← hE]; exact mul_add_one_le a e
    have hbe : b * e + 1 ≤ B * E := by rw [← hB, ← hE]; exact mul_add_one_le b e
    rw [hR] at hf
    obtain ⟨U, hU⟩ : ∃ v, a * e + 1 = v := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ v, b * e + 1 = v := ⟨_, rfl⟩
    rw [hU, hV] at hf
    rw [hU] at hae
    rw [hV] at hbe
    have hrest : U * V ^ 6 * R ^ 2 ≤ X := by
      rw [← hX]
      calc U * V ^ 6 * R ^ 2 ≤ (A * E) * (B * E) ^ 6 * R ^ 2 := by gcongr
        _ = A * B ^ 6 * E ^ 7 * 1 * R ^ 2 := by ring
        _ ≤ A * B ^ 6 * E ^ 7 * Q ^ 2 * R ^ 2 := by gcongr; exact hpos Q hQ1 2
    calc FinderW.alloc (a * e) (b * e) K ≤ 1300 * U * V ^ 6 * R ^ 2 := hf
      _ = 1300 * (U * V ^ 6 * R ^ 2) := by ring
      _ ≤ 1300 * X := Nat.mul_le_mul_left _ hrest
  unfold iterAlloc
  omega

/-- **Closed form of `alloc`.** `FindLambdaW.alloc a b d' k K ≤ 4400 (a + 1)(b + 1)⁶(d' + 1)⁷(k + 1)³(K + 1)²`. -/
theorem alloc_le (a b e k K : ℕ) :
    alloc a b e k K ≤ 4400 * (a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 3 * (K + 1) ^ 2 := by
  have h := iterAlloc_le a b e k K
  obtain ⟨X, hX⟩ : ∃ v, (a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 2 * (K + 1) ^ 2 = v := ⟨_, rfl⟩
  rw [hX] at h
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hkX : k ≤ k * X := Nat.le_mul_of_pos_right k (by omega)
  have e₁ : 4400 * (a + 1) * (b + 1) ^ 6 * (e + 1) ^ 7 * (k + 1) ^ 3 * (K + 1) ^ 2 = 4400 * ((k + 1) * X) := by
    rw [← hX]; ring
  rw [e₁]
  unfold alloc
  have h₂ : k * iterAlloc a b e k K ≤ k * (4300 * X) := Nat.mul_le_mul_left _ h
  have e₂ : k * (4300 * X) = 4300 * (k * X) := by ring
  have e₃ : 4400 * ((k + 1) * X) = 4400 * (k * X) + 4400 * X := by ring
  omega

/-! ### The loop -/

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]

/-- The test of the search at the natural number `c`: `r < rk (A₀ ⊗ₖ I_{d'} + c • C)`. -/
def lamTest {d' : ℕ} (A₀ : Matrix α β ℚ) (C : Matrix (α × Fin d') (β × Fin d') ℚ) (r c : ℕ) : Bool :=
  decide (r < MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C))

/-- The search over the first `c + 1` naturals: the search over the first `c`, or `c` itself. -/
theorem find?_range_succ (q : ℕ → Bool) (c : ℕ) :
    (List.range (c + 1)).find? q = ((List.range c).find? q).or (if q c = true then some c else none) := by
  rw [List.range_succ, List.find?_append, List.find?_singleton]

/-- The invariant of the loop after `c` rounds, from the data `y₀` at its start (frontier `f`): the registers at or
above `120` other than the frontier, `res`, the flag, the counter and the scratch, the frontier, the memory below `f`,
and the result of the search among `0, …, c − 1`: the flag `0` if there is none, the flag `1` and the pencil of the
first success otherwise. -/
def Inv (w : ℕ) (y₀ : Data 136) {d' : ℕ} (A₀ : Matrix α β ℚ) (C : Matrix (α × Fin d') (β × Fin d') ℚ)
    (r f A : ℕ) (c : ℕ) (y : Data 136) : Prop :=
  (∀ q : Fin 136, 120 ≤ q.val → q ≠ frontier → q ≠ res → q ≠ flag → q ≠ cc → q ≠ pr → q ≠ pp → q ≠ t →
    y.regs q = y₀.regs q) ∧
  f ≤ y.regs frontier ∧ y.regs frontier ≤ f + c * A ∧ (∀ a < f, y.mem a = y₀.mem a) ∧
  ((List.range c).find? (lamTest A₀ C r) = none → y.regs flag = 0) ∧
  ∀ c₀, (List.range c).find? (lamTest A₀ C r) = some c₀ →
    y.regs flag = 1 ∧
      FMatAt w y.mem (y.regs res) (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c₀ : ℚ) • C) (y.regs frontier)

set_option maxHeartbeats 4000000 in
/-- **One round.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 136) {d' : ℕ} {A₀ : Matrix α β ℚ}
    {C : Matrix (α × Fin d') (β × Fin d') ℚ} {r k K f PA PC : ℕ}
    (r_pa : y₀.regs pa = PA) (r_pc : y₀.regs pc = PC) (r_rr : y₀.regs rr = r) (r_dp : y₀.regs dp = d')
    (r_beta : y₀.regs beta = radix w) (r_half : y₀.regs half = w / 2) (r_one : y₀.regs one = 1)
    (r_zero : y₀.regs zero = 0) (hA : FMatAt w y₀.mem PA A₀ f) (hC : FMatAt w y₀.mem PC C f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ K) (hCb : ∀ i j, ratBits (C i j) ≤ K)
    (hPb : ∀ c < k, ∀ i j, ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) i j) ≤ K)
    (hfit : Fits w (f + k * iterAlloc (FinEnum.card α) (FinEnum.card β) d' k K + k)) (y : Data 136)
    (hy : Inv w y₀ A₀ C r f (iterAlloc (FinEnum.card α) (FinEnum.card β) d' k K) (y.regs cc) y)
    (hlt : y.regs cc < k) :
    ∃ z, ExecWithin w body y z (iterTime (FinEnum.card α) (FinEnum.card β) d' k K) ∧
      Inv w y₀ A₀ C r f (iterAlloc (FinEnum.card α) (FinEnum.card β) d' k K) (y.regs cc + 1) z ∧
      z.regs cc = y.regs cc + 1 := by
  obtain ⟨c, hc⟩ : ∃ c, y.regs cc = c := ⟨_, rfl⟩
  rw [hc] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hmem, hnone, hsome⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 hsome
  set A := iterAlloc (FinEnum.card α) (FinEnum.card β) d' k K with hAdef
  have hA₁le : RatOfWordW.alloc k + PencilW.alloc (FinEnum.card α) (FinEnum.card β) d' (bits K k) (bits K k) +
      FinderW.alloc (FinEnum.card α * d') (FinEnum.card β * d') K = A := rfl
  have hAt : F + A ≤ f + k * A := by
    have : (c + 1) * A ≤ k * A := Nat.mul_le_mul_right A hlt
    rw [Nat.succ_mul] at this; omega
  have g : ∀ q : Fin 136, 120 ≤ q.val → q ≠ frontier → q ≠ res → q ≠ flag → q ≠ cc → q ≠ pr → q ≠ pp → q ≠ t →
      y.regs q = y₀.regs q := hregs
  have s_pa : y.regs pa = PA := by
    rw [g pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pa]
  have s_pc : y.regs pc = PC := by
    rw [g pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pc]
  have s_rr : y.regs rr = r := by
    rw [g rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_rr]
  have s_dp : y.regs dp = d' := by
    rw [g dp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_dp]
  have s_beta : y.regs beta = radix w := by
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r_beta]
  have s_half : y.regs half = w / 2 := by
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r_half]
  have s_one : y.regs one = 1 := by
    rw [g one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have s_zero : y.regs zero = 0 := by
    rw [g zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r_zero]
  have hc1 : Fits w (c + 1) := hfit.of_le (by omega)
  by_cases hfound : ∃ c₀, (List.range c).find? (lamTest A₀ C r) = some c₀
  · -- a scalar was found earlier: only the counter advances
    obtain ⟨c₀, hc₀⟩ := hfound
    obtain ⟨hfl, hres⟩ := hsome c₀ hc₀
    have hc₀' : (List.range (c + 1)).find? (lamTest A₀ C r) = some c₀ := by
      rw [find?_range_succ, hc₀]; rfl
    unfold body
    wram_exec [hfl, s_zero, s_one, hc]
    refine ⟨by unfold iterTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, by wram_simp; omega, ?_,
      fun a ha => by wram_simp; exact hmem a ha, fun h => absurd (h.symm.trans hc₀') (by simp), fun c₁ hc₁ => ?_⟩,
      by wram_simp⟩
    · wram_simp
      exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    · wram_simp
      have : c * A ≤ (c + 1) * A := Nat.mul_le_mul_right A (by omega)
      omega
    · rw [hc₀'] at hc₁
      cases hc₁
      wram_simp
      rw [hF]
      exact ⟨hfl, hres⟩
  · -- no scalar yet: one test
    have hnone' : (List.range c).find? (lamTest A₀ C r) = none := by
      cases h : (List.range c).find? (lamTest A₀ C r) with
      | none => rfl
      | some c₀ => exact absurd ⟨c₀, h⟩ hfound
    have hfl : y.regs flag = 0 := hnone hnone'
    have hA₀ : FMatAt w y.mem PA A₀ F := (hA.mono_mem hmem).mono hF0
    have hC₀ : FMatAt w y.mem PC C F := (hC.mono_mem hmem).mono hF0
    have hck : c ≤ 2 ^ k := (lt_trans hlt Nat.lt_two_pow_self).le
    have hcf : Fits w c := hfit.of_le (by omega)
    -- the rational `c`
    unfold body
    wram_exec [hfl, s_zero, hc, s_beta, hF]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
    wram_call (RatOfWordW.exec hw (x₁.comap (natBank (k := 24) (n := 136) (by norm_num))) (v := c) (l := k)
      (f := F)
      (by show x₁.regs rBeta = radix w; subst hx₁; wram_simp [s_beta])
      (by show x₁.regs rFrontier = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs rVv = c; subst hx₁; wram_simp [hc])
      hcf hck (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hrat₁, -, -, hlo₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
    have hres₁' : y₁.regs rRes = F := hres₁
    have hrat₁' : RatAt w y₁.mem F (c : ℚ) F₁ := by rw [← hF₁]; exact hrat₁
    have hlo₁' : F + 2 ≤ F₁ := by rw [← hF₁]; exact hlo₁
    have hhi₁' : F₁ ≤ F + RatOfWordW.alloc k := by rw [← hF₁]; exact hhi₁
    have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
    have k₁ : ∀ q : Fin 136, 24 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
    have t_pa : y₁.regs pa = PA := by rw [k₁ pa (by decide)]; subst hx₁; wram_simp [s_pa]
    have t_pc : y₁.regs pc = PC := by rw [k₁ pc (by decide)]; subst hx₁; wram_simp [s_pc]
    have t_dp : y₁.regs dp = d' := by rw [k₁ dp (by decide)]; subst hx₁; wram_simp [s_dp]
    have t_beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [s_beta]
    have t_half : y₁.regs half = w / 2 := by rw [k₁ half (by decide)]; subst hx₁; wram_simp [s_half]
    have kr₁ : ∀ q : Fin 136, 120 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
      rw [k₁ q (by omega)]
      have m₁ : q ≠ rVv := RatVec.fin_ne_of_lt hq (by decide)
      have m₂ : q ≠ rBeta := RatVec.fin_ne_of_lt hq (by decide)
      have m₃ : q ≠ rFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₁; wram_simp
    have hA₁ : FMatAt w y₁.mem PA A₀ F₁ := (hA₀.mono_mem hm₁).mono (by omega)
    have hC₁ : FMatAt w y₁.mem PC C F₁ := (hC₀.mono_mem hm₁).mono (by omega)
    -- the pencil
    have hcb : ratBits (c : ℚ) ≤ bits K k := by have := ratBits_natCast_le hck; unfold bits; omega
    have hcd : ratDigits w (c : ℚ) ≤ bits K k := (iqs_ratDigits_le_ratBits hw _).trans hcb
    have hAb' : ∀ i j, ratBits (A₀ i j) ≤ bits K k := fun i j => by have := hAb i j; unfold bits; omega
    have hAd' : ∀ i j, ratDigits w (A₀ i j) ≤ bits K k := fun i j => (iqs_ratDigits_le_ratBits hw _).trans (hAb' i j)
    have hCb' : ∀ i j, ratBits (C i j) ≤ bits K k := fun i j => by have := hCb i j; unfold bits; omega
    have hCd' : ∀ i j, ratDigits w (C i j) ≤ bits K k := fun i j => (iqs_ratDigits_le_ratBits hw _).trans (hCb' i j)
    wram_exec [hres₁', hF₁, t_pa, t_pc, t_dp, t_beta, t_half]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    wram_call (PencilW.exec hw (x₂.comap (natBank (k := 101) (n := 136) (by norm_num))) (A₀ := A₀) (C := C)
      (c := (c : ℚ)) (f := F₁) (bb := bits K k) (ℓ := bits K k)
      (by show x₂.regs nBeta = radix w; subst hx₂; wram_simp [t_beta])
      (by show x₂.regs nHalf = w / 2; subst hx₂; wram_simp [t_half])
      (by show x₂.regs nFrontier = F₁; subst hx₂; wram_simp [hF₁])
      (by show x₂.regs nDp = d'; subst hx₂; wram_simp [t_dp])
      (by show FMatAt w x₂.mem (x₂.regs nA) A₀ F₁; rw [em₂]; subst hx₂; wram_simp [t_pa]; exact hA₁)
      (by show FMatAt w x₂.mem (x₂.regs nC) C F₁; rw [em₂]; subst hx₂; wram_simp [t_pc]; exact hC₁)
      (by show RatAt w x₂.mem (x₂.regs nc) (c : ℚ) F₁; rw [em₂]; subst hx₂; wram_simp [hres₁']; exact hrat₁')
      hAb' hAd' hCb' hCd' hcb hcd (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hP₂, hres₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs nFrontier = F' := ⟨_, rfl⟩
    have hres₂' : y₂.regs nRes = F₁ := hres₂
    have hP₂' : FMatAt w y₂.mem F₁ (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) F₂ := by
      rw [← hF₂, ← hres₂']; exact hP₂
    have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ F₁ + PencilW.alloc (FinEnum.card α) (FinEnum.card β) d' (bits K k) (bits K k) := by
      rw [← hF₂]; exact hhi₂
    have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
    have k₂ : ∀ q : Fin 136, 101 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
    have u_beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide)]; subst hx₂; wram_simp [t_beta]
    have u_half : y₂.regs half = w / 2 := by rw [k₂ half (by decide)]; subst hx₂; wram_simp [t_half]
    have kr₂ : ∀ q : Fin 136, 120 ≤ q.val → q ≠ pr → q ≠ frontier → y₂.regs q = y₁.regs q := fun q hq n₁ n₂ => by
      rw [k₂ q (by omega)]
      have m₁ : q ≠ nA := RatVec.fin_ne_of_lt hq (by decide)
      have m₂ : q ≠ nC := RatVec.fin_ne_of_lt hq (by decide)
      have m₃ : q ≠ nc := RatVec.fin_ne_of_lt hq (by decide)
      have m₄ : q ≠ nDp := RatVec.fin_ne_of_lt hq (by decide)
      have m₅ : q ≠ nBeta := RatVec.fin_ne_of_lt hq (by decide)
      have m₆ : q ≠ nHalf := RatVec.fin_ne_of_lt hq (by decide)
      have m₇ : q ≠ nFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₂; wram_simp
    -- the rank
    have e₁ : FinEnum.card (α × Fin d') = FinEnum.card α * d' := PencilW.card_prod_fin
    have e₂ : FinEnum.card (β × Fin d') = FinEnum.card β * d' := PencilW.card_prod_fin
    have eT : FinderW.time (FinEnum.card (α × Fin d')) (FinEnum.card (β × Fin d')) K =
        FinderW.time (FinEnum.card α * d') (FinEnum.card β * d') K := by rw [e₁, e₂]
    have eA : FinderW.alloc (FinEnum.card (α × Fin d')) (FinEnum.card (β × Fin d')) K =
        FinderW.alloc (FinEnum.card α * d') (FinEnum.card β * d') K := by rw [e₁, e₂]
    wram_exec [hres₂', hF₂, u_beta, u_half]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    wram_call (FinderW.exec hw (x₃.comap (natBank (k := 120) (n := 136) (by norm_num)))
      (M := A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) (b := K) (f := F₂)
      (by show x₃.regs fBeta = radix w; subst hx₃; wram_simp [u_beta])
      (by show x₃.regs fHalf = w / 2; subst hx₃; wram_simp [u_half])
      (by show x₃.regs fFrontier = F₂; subst hx₃; wram_simp [hF₂])
      (by show FMatAt w x₃.mem (x₃.regs fPm) _ F₂; rw [em₃]; subst hx₃; wram_simp [hres₂']; exact hP₂')
      (fun i j => ratHeightLE_of_ratBits_le (hPb c hlt i j)) (hfit.of_le (by rw [eA]; omega)))
      renamed (natBank_injective _) with y₃ ⟨⟨-, hrk₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
    obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs fFrontier = F' := ⟨_, rfl⟩
    have hrk₃' : y₃.regs fRk =
        MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) :=
      hrk₃.trans (FinderW.rk_eq _)
    have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
    have hhi₃' : F₃ ≤ F₂ + FinderW.alloc (FinEnum.card α * d') (FinEnum.card β * d') K := by
      rw [← hF₃, ← eA]; exact hhi₃
    have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
    have k₃ : ∀ q : Fin 136, 120 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq => hout₃ q (natBank_ne _ hq)
    have kr₃ : ∀ q : Fin 136, 120 ≤ q.val → q ≠ pp → q ≠ frontier → y₃.regs q = y₂.regs q := fun q hq n₁ n₂ => by
      rw [k₃ q hq]
      have m₁ : q ≠ fPm := RatVec.fin_ne_of_lt hq (by decide)
      have m₂ : q ≠ fBeta := RatVec.fin_ne_of_lt hq (by decide)
      have m₃ : q ≠ fHalf := RatVec.fin_ne_of_lt hq (by decide)
      have m₄ : q ≠ fFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₃; wram_simp
    have v_pp : y₃.regs pp = F₁ := by rw [k₃ pp (by decide)]; subst hx₃; wram_simp [hres₂']
    have v_rr : y₃.regs rr = r := by
      rw [kr₃ rr (by decide) (by decide) (by decide), kr₂ rr (by decide) (by decide) (by decide),
        kr₁ rr (by decide), s_rr]
    have v_one : y₃.regs one = 1 := by
      rw [kr₃ one (by decide) (by decide) (by decide), kr₂ one (by decide) (by decide) (by decide),
        kr₁ one (by decide), s_one]
    have v_cc : y₃.regs cc = c := by
      rw [kr₃ cc (by decide) (by decide) (by decide), kr₂ cc (by decide) (by decide) (by decide),
        kr₁ cc (by decide), hc]
    have v_flag : y₃.regs flag = 0 := by
      rw [kr₃ flag (by decide) (by decide) (by decide), kr₂ flag (by decide) (by decide) (by decide),
        kr₁ flag (by decide), hfl]
    have v_regs : ∀ q : Fin 136, 120 ≤ q.val → q ≠ frontier → q ≠ res → q ≠ flag → q ≠ cc → q ≠ pr → q ≠ pp →
        q ≠ t → y₃.regs q = y₀.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
      rw [kr₃ q hq h₆ h₁, kr₂ q hq h₅ h₁, kr₁ q hq]
      exact g q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hmy : ∀ a < f, y₃.mem a = y₀.mem a := fun a ha => by
      rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a (by omega), hmem a ha]
    have hFA : F₃ ≤ f + (c + 1) * A := by rw [Nat.succ_mul]; omega
    have hP₃ : FMatAt w y₃.mem F₁ (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) F₃ :=
      (hP₂'.mono_mem hm₃).mono hlo₃'
    by_cases hlam : r < MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C)
    · -- the test succeeds
      have htest : lamTest A₀ C r c = true := by unfold lamTest; exact decide_eq_true hlam
      have hfind : (List.range (c + 1)).find? (lamTest A₀ C r) = some c := by
        rw [find?_range_succ, hnone', htest]; rfl
      wram_exec [hF₃, hrk₃', v_rr, v_one, v_pp, v_cc]
      refine ⟨by unfold iterTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => by wram_simp; exact hmy a ha,
        fun h => absurd (h.symm.trans hfind) (by simp), fun c₁ hc₁ => ?_⟩, by wram_simp⟩
      · wram_simp
        exact v_regs q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      · rw [hfind] at hc₁
        cases hc₁
        wram_simp
        exact hP₃
    · -- the test fails
      have htest : lamTest A₀ C r c = false := by unfold lamTest; exact decide_eq_false hlam
      have hfind : (List.range (c + 1)).find? (lamTest A₀ C r) = none := by
        rw [find?_range_succ, hnone', htest]; rfl
      have hlam' : ¬ r < y₃.regs fRk := by rw [hrk₃']; exact hlam
      wram_exec [hF₃, hrk₃', v_rr, v_one, v_pp, v_cc]
      refine ⟨by unfold iterTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => by wram_simp; exact hmy a ha, fun _ => by wram_simp; exact v_flag,
        fun c₁ hc₁ => absurd hc₁ (by rw [hfind]; simp)⟩, by wram_simp⟩
      wram_simp
      exact v_regs q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

/-! ### The program -/

/-- **The search for `λ` on the word RAM.** For `w ≥ 2`, matrices `A₀ : Matrix α β ℚ` at `pa` and
`C : Matrix (α × Fin d') (β × Fin d') ℚ` at `pc` (`FMatAt`) below the frontier `f`, `r` in `rr`, `k` in `kk`, `d'` in
`dp`, the radix in `beta`, `w / 2` in `half`, every entry of `A₀`, `C` and of the pencils `A₀ ⊗ₖ I + c • C` (`c < k`)
of at most `K` bits, and the largest address `f + alloc (card α) (card β) d' k K` fitting a word, the program computes
`findLambda bareiss.rk (A₀ ⊗ₖ I_{d'}) C r [0, …, k − 1]`: the flag `1` and, at the address in `res`, the pencil
`A₀ ⊗ₖ I + λ • C` (`FMatAt`) of the first scalar `λ` found, or the flag `0`, within `time (card α) (card β) d' k K`
instructions; all new cells lie in `[f, f + alloc (card α) (card β) d' k K)`. Memory below `f` and the inputs are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {d' : ℕ} {A₀ : Matrix α β ℚ}
    {C : Matrix (α × Fin d') (β × Fin d') ℚ} {r k K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hrr : x.regs rr = r) (hkk : x.regs kk = k) (hdp : x.regs dp = d')
    (hA : FMatAt w x.mem (x.regs pa) A₀ f) (hC : FMatAt w x.mem (x.regs pc) C f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ K) (hCb : ∀ i j, ratBits (C i j) ≤ K)
    (hPb : ∀ c < k, ∀ i j, ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) i j) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) d' k K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) d' k K) ∧
      (match findLambda MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ)) C r
          ((List.range k).map (Nat.cast : ℕ → ℚ)) with
        | some c => y.regs flag = 1 ∧
            FMatAt w y.mem (y.regs res) (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • C) (y.regs frontier)
        | none => y.regs flag = 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) d' k K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pc = x.regs pc ∧ y.regs rr = r ∧ y.regs kk = k ∧ y.regs dp = d' := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hPA] at hA ⊢
  rw [hPC] at hC ⊢
  have hal : alloc (FinEnum.card α) (FinEnum.card β) d' k K =
      k * iterAlloc (FinEnum.card α) (FinEnum.card β) d' k K + k + 1 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := (fits_one (by omega)).of_le (by omega)
  unfold program
  wram_exec []
  refine WP.name fun x₀ hx₀ => ?_
  have e_mem : x₀.mem = x.mem := by subst hx₀; rfl
  have e_cc : x₀.regs cc = 0 := by subst hx₀; wram_simp
  have e_flag : x₀.regs flag = 0 := by subst hx₀; wram_simp
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have e_r : ∀ q : Fin 136, q ≠ one → q ≠ zero → q ≠ flag → q ≠ res → q ≠ cc → x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hx₀; wram_simp
  have e_pa : x₀.regs pa = PA := by rw [e_r pa (by decide) (by decide) (by decide) (by decide) (by decide), hPA]
  have e_pc : x₀.regs pc = PC := by rw [e_r pc (by decide) (by decide) (by decide) (by decide) (by decide), hPC]
  have e_rr : x₀.regs rr = r := by rw [e_r rr (by decide) (by decide) (by decide) (by decide) (by decide), hrr]
  have e_kk : x₀.regs kk = k := by rw [e_r kk (by decide) (by decide) (by decide) (by decide) (by decide), hkk]
  have e_dp : x₀.regs dp = d' := by rw [e_r dp (by decide) (by decide) (by decide) (by decide) (by decide), hdp]
  have e_beta : x₀.regs beta = radix w := by
    rw [e_r beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have e_half : x₀.regs half = w / 2 := by
    rw [e_r half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  have e_fr : x₀.regs frontier = f := by
    rw [e_r frontier (by decide) (by decide) (by decide) (by decide) (by decide), hf]
  have hI₀ : Inv w x₀ A₀ C r f (iterAlloc (FinEnum.card α) (FinEnum.card β) d' k K) (x₀.regs cc) x₀ := by
    rw [e_cc]
    refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, by rw [e_fr], by rw [e_fr]; omega, fun _ _ => rfl,
      fun _ => e_flag, fun c₀ hc₀ => ?_⟩
    simp at hc₀
  obtain ⟨y, hrun, ⟨hregs, hF0, hF1, hmem, hnone, hsome⟩, -⟩ := ExecWithin.loop_count (index := cc) (limit := kk)
    (N := k) (T := iterTime (FinEnum.card α) (FinEnum.card β) d' k K) (body := body)
    (Inv w x₀ A₀ C r f (iterAlloc (FinEnum.card α) (FinEnum.card β) d' k K))
    (fun z hz => by
      rw [hz.1 kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), e_kk])
    (body_exec hw x₀ e_pa e_pc e_rr e_dp e_beta e_half e_one e_zero (by rw [e_mem]; exact hA)
      (by rw [e_mem]; exact hC) hAb hCb hPb (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [e_cc, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have g : ∀ q : Fin 136, 120 ≤ q.val → q ≠ frontier → q ≠ res → q ≠ flag → q ≠ cc → q ≠ pr → q ≠ pp → q ≠ t →
      y.regs q = x₀.regs q := hregs
  refine ⟨by unfold time; omega, ?_, hF0, by omega, fun a ha => by rw [hmem a ha, e_mem], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [findLambda_range_map]
    cases hfd : (List.range k).find? fun c : ℕ =>
        decide (r < MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C)) with
    | none => exact hnone hfd
    | some c₀ => exact hsome c₀ hfd
  · rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      e_beta]
  · rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      e_half]
  · rw [g pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pa]
  · rw [g pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pc]
  · rw [g rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_rr]
  · rw [g kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_kk]
  · rw [g dp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_dp]

/-- **The search for `λ` on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 136 → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {d' : ℕ}
    {A₀ : Matrix α β ℚ} {C : Matrix (α × Fin d') (β × Fin d') ℚ} {r k K f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hrr : x.regs (g rr) = r) (hkk : x.regs (g kk) = k) (hdp : x.regs (g dp) = d')
    (hA : FMatAt w x.mem (x.regs (g pa)) A₀ f) (hC : FMatAt w x.mem (x.regs (g pc)) C f)
    (hAb : ∀ i j, ratBits (A₀ i j) ≤ K) (hCb : ∀ i j, ratBits (C i j) ≤ K)
    (hPb : ∀ c < k, ∀ i j, ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + (c : ℚ) • C) i j) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) d' k K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) d' k K) ∧
      (match findLambda MaxMinorFinder.bareiss.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ)) C r
          ((List.range k).map (Nat.cast : ℕ → ℚ)) with
        | some c => y.regs (g flag) = 1 ∧
            FMatAt w y.mem (y.regs (g res)) (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • C) (y.regs (g frontier))
        | none => y.regs (g flag) = 0) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) d' k K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g rr) = r ∧ y.regs (g kk) = k ∧
      y.regs (g dp) = d' ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hrr hkk hdp hA hC hAb hCb hPb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end FindLambdaW

end ShortestVectorLIP.WordRAM.IqsW
