import SingleExponentialLIP.WordRAM.LinAlg.Proj
import SingleExponentialLIP.Cost.LDLHeights

/-!
# Symmetric Gaussian elimination on the word RAM

The proof of Theorem 2 of the paper factors the rational Gram matrix `Q_K = Uᵀ D U` by symmetric
Gaussian elimination before calling [MV13]; at Level F this is `Algorithm.ldl`
(`Algorithm/GramRealize.lean`). This file implements `ldl` on the word RAM, refining the Level-F
function exactly (the outputs are `(ldl Q).1` and `(ldl Q).2` themselves), with explicit
instruction and memory bounds polynomial in the size `r` and in the height bound `H` of the entries
of `Q`, obtained from the heights of all intermediate values (`Cost/LDLHeights.lean`). It proves no
numbered statement of the paper. `sqrtList` and the rest of `gramRealize` are not implemented here.

## Programs

* `PivotRowW` (90 registers; `RatDiv` in the bank `0, …, 76`): for an `ℕ`-indexed matrix `A`
  stored as an `(m + 1) × (m + 1)` `MatAt` (`GramRealizeW.natSq`) with `A 0 0 ≠ 0`, the vector of
  the first-row quotients `A 0 (j + 1) / A 0 0`, `j < m`, at the frontier `f` (`VecAt`).
* `SchurW` (96 registers; `RatMul` and `RatSub` in the bank `0, …, 76`): from the matrix `A`
  (size `m + 1`) and a vector `v` (length `m`), the `m × m` matrix
  `A (i + 1) (j + 1) - v i · A 0 (j + 1)` at `f` (`MatAt`), the entries in row-major order through
  a single loop (`i = e / m`, `j = e % m`). With `v` the pivot row this is the Schur complement
  `Algorithm.schurNat A` (`SchurW.entry_eq_schurNat`).
* `LDLW` (118 registers; `PivotRowW`, `SchurW` and cslib-frontier's `ArrayCopy` in the bank
  `0, …, 95`): `ldl Q = (U, D)` for a positive definite `Q`. The setup (`setupHead`, `setupZero`,
  `setupOne`) writes the header of `U` and its `r²` pointer cells at `f`, the vector `D` at
  `f + 2 + r²`, the rationals `0` at `L = f + r² + r + 3` and `1` at `L + 6`; a loop (`fill`) points
  every cell of `U` to `0`. Stage `k` (`stage`, `stageTail`) computes the pivot row `v` of the
  current Schur complement `S_k = schurIter k (natMat Q)` (`PivotRowW`) and `S_{k+1}` (`SchurW`),
  copies the pointers of `v` into the cells `(k, k + 1), …, (k, r - 1)` of `U` (`ArrayCopy`), and
  points the cell `(k, k)` to `1` and the cell `k` of `D` to `S_k 0 0`. The values are those of
  `ldl` by `ldl_fst_eq_ite` and `ldl_snd_eq_schurIter`.

## Sizes and costs

For `Q` positive definite with entries of height at most `H`, every entry of every `S_k` and of
every pivot row has height at most `h = ldlHtBound r H = r² + r (r² + 1) H + 2`
(`ht_schurIter_le`, `ht_schurIter_pivotRow_le`), hence at most `b = ldlBits r H = 2 h` bits and
digits (`GramRealizeW.ratBits_le_two_mul_ht`, `GramRealizeW.ratDigits_le_ratBits`); products are
handled by `sizes_rat_mul`. The bounds are

* `PivotRowW.time m β ℓ = m (RatDiv.time (2 β) (2 ℓ) + 17) + 13`,
  `PivotRowW.alloc m β ℓ = m + 1 + m RatDiv.alloc (2 β) (2 ℓ)`;
* `SchurW.time m β ℓ = m² (RatMul.time (2 β) (2 ℓ) + RatSub.time (3 β) (3 ℓ) + 33) + 15`,
  `SchurW.alloc m β ℓ = m² + 2 + m² (RatMul.alloc (2 β) (2 ℓ) + RatSub.alloc (3 β) (3 ℓ))`;
* `LDLW.stageTime r b = PivotRowW.time r b b + SchurW.time r b b + 7 r + 34`,
  `LDLW.stageAlloc r b = PivotRowW.alloc r b b + SchurW.alloc r b b`,
  `LDLW.time r H = r (stageTime r b + 2) + 5 r² + 45`,
  `LDLW.alloc r H = r² + r + 14 + r stageAlloc r b`, with `b = ldlBits r H`;
* closed forms `LDLW.time_le_poly`: `time r H ≤ 555000 (r + 1)⁹ (H + 1)²` and
  `LDLW.alloc_le_poly`: `alloc r H ≤ 18375 (r + 1)⁹ (H + 1)²`.

The word size enters only through `2 ≤ w` and the single `Fits` hypothesis on the largest address.

## Main results

* `PivotRowW.exec`, `SchurW.exec`, `LDLW.exec`, and their `exec_rename` forms on injectively
  renamed registers. `LDLW.exec` gives `MatAt w y.mem f (ldl Q).1 …` and
  `VecAt w y.mem (f + 2 + r²) (ldl Q).2 …`.
* `LDLW.time_le_poly`, `LDLW.alloc_le_poly`: the closed forms.
* `GramRealizeW.ratBits_le_two_mul_ht`, `GramRealizeW.ratDigits_le_ratBits`: sizes from heights;
  `GramRealizeW.ratAt_one`: the five cells of the rational `1`.

## Implementation notes

All routines follow the allocation discipline: nothing below the initial frontier `f` is written,
and results start at `f`. In `LDLW` the only cells below the running frontier written after the
setup are the pointer cells of `U` and `D`, in the window `[f, L)`; every datum that must survive
these writes (the matrix `Q` below `f`; the rationals `0`, `1`, the Schur complements and the pivot
rows at or above `L`) is tracked by `GramRealizeW.Framed` (valid for every memory agreeing with the
current one outside the window), and the table invariant (`LDLW.Tables`) is advanced by the
memory-only lemma `LDLW.tables_step`. Matrices of the elimination are `ℕ`-indexed
(`Algorithm.natMat`, `Algorithm.schurIter`), so that sizes `r - k` need no casts. The arithmetic
side conditions in large contexts are proved by `omega` after `clear * - …`, which keeps
`stage_exec` within `maxHeartbeats 1000000`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword
open scoped Matrix

/-! ### Preliminaries -/

namespace GramRealizeW

/-- The `n × n` matrix of an `ℕ`-indexed matrix. -/
def natSq (n : ℕ) (A : ℕ → ℕ → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => A i j

/-- The entries of a stored `natSq`. -/
theorem matAt_natSq_entry {w : ℕ} {m : ℕ → ℕ} {p n f : ℕ} {A : ℕ → ℕ → ℚ}
    (h : MatAt w m p (natSq n A) f) {i j : ℕ} (hi : i < n) (hj : j < n) :
    RatAt w m (m (p + 2 + (i * n + j))) (A i j) f :=
  h.2.2.2 ⟨i, hi⟩ ⟨j, hj⟩

/-- `natSq` only depends on the entries in its range. -/
theorem natSq_congr {n : ℕ} {A B : ℕ → ℕ → ℚ} (h : ∀ i j, i < n → j < n → A i j = B i j) :
    natSq n A = natSq n B := by
  ext i j
  exact h i j i.2 j.2

/-- The bit length of a numerator or denominator is at most the height. -/
theorem log_add_one_le_ht {q : ℚ} {N : ℕ} (hN : N ≤ max q.num.natAbs q.den) :
    Nat.log 2 N + 1 ≤ ht q := by
  have h := max_add_two_le_two_pow_ht q
  have h2 := two_le_ht q
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [Nat.log_zero_right]
    omega
  · have hlt : N < 2 ^ ht q := by omega
    have := Nat.log_lt_of_lt_pow hN0.ne' hlt
    omega

/-- **Bits from heights**: `ratBits q ≤ 2 ht q`. -/
theorem ratBits_le_two_mul_ht (q : ℚ) : ratBits q ≤ 2 * ht q := by
  unfold ratBits
  have h₁ := log_add_one_le_ht (q := q) (le_max_left _ _)
  have h₂ := log_add_one_le_ht (q := q) (le_max_right _ _)
  omega

/-- **Digits from bits**: `ratDigits w q ≤ ratBits q`. -/
theorem ratDigits_le_ratBits {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q := by
  unfold ratDigits ratBits
  have := digitLen_le_log hw q.num.natAbs
  have := digitLen_le_log hw q.den
  omega

/-- `RatDiv.time` is monotone. -/
theorem ratDiv_time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatDiv.time n l ≤ RatDiv.time n' l' := by
  unfold RatDiv.time
  gcongr

/-- `RatDiv.alloc` is monotone. -/
theorem ratDiv_alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatDiv.alloc n l ≤ RatDiv.alloc n' l' := by
  unfold RatDiv.alloc
  gcongr

/-- A property of memory that holds for every memory agreeing with `m` below `F` outside the
window `[f, L)`: it survives writes in the window and writes at or above `F`. -/
def Framed (P : (ℕ → ℕ) → Prop) (m : ℕ → ℕ) (f L F : ℕ) : Prop :=
  ∀ m' : ℕ → ℕ, (∀ a < F, (a < f ∨ L ≤ a) → m' a = m a) → P m'

namespace Framed

variable {P P' : (ℕ → ℕ) → Prop} {m m₂ : ℕ → ℕ} {f L F : ℕ}

/-- A framed property holds for the memory itself. -/
theorem self (h : Framed P m f L F) : P m :=
  h m fun _ _ _ => rfl

/-- Memory agreeing outside the window keeps a framed property. -/
theorem of_eq (h : Framed P m f L F) (hm : ∀ a < F, (a < f ∨ L ≤ a) → m₂ a = m a) :
    Framed P m₂ f L F :=
  fun m' hm' => h m' fun a ha hr => (hm' a ha hr).trans (hm a ha hr)

/-- A write in the window keeps a framed property. -/
theorem update (h : Framed P m f L F) {a v : ℕ} (ha₁ : f ≤ a) (ha₂ : a < L) :
    Framed P (Function.update m a v) f L F :=
  h.of_eq fun b _ hb => Function.update_of_ne (by omega) _ _

/-- Raising the frontier. -/
theorem mono (h : Framed P m f L F) {F' : ℕ} (hF : F ≤ F') : Framed P m f L F' :=
  fun m' hm' => h m' fun a ha hr => hm' a (by omega) hr

/-- Weakening the framed property. -/
theorem map (h : Framed P m f L F) (hP : ∀ m, P m → P' m) : Framed P' m f L F :=
  fun m' hm' => hP m' (h m' hm')

end Framed

/-- A rational below `f` is framed. -/
theorem framed_ratAt_below {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {q : ℚ} {f L F : ℕ}
    (h : RatAt w m p q f) (hF : f ≤ F) : Framed (fun m' => RatAt w m' p q F) m f L F :=
  fun _ hm' => (h.mono_mem fun a ha => hm' a (by omega) (Or.inl ha)).mono hF

/-- A rational whose cells lie at or above `L` is framed. -/
theorem framed_ratAt_above {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {q : ℚ} {f L F : ℕ}
    (h : RatAt w m p q F) (hp : L ≤ p) (h₀ : L ≤ m p) (h₁ : L ≤ m (p + 1)) :
    Framed (fun m' => RatAt w m' p q F) m f L F :=
  fun _ hm' => Proj.ratAt_of_eq_above h hp h₀ h₁ fun a ha haF => hm' a haF (Or.inr ha)

/-- A matrix below `f` is framed. -/
theorem framed_matAt_below {w : ℕ} {m : ℕ → ℕ} {p k l : ℕ} {M : Matrix (Fin k) (Fin l) ℚ}
    {f L F : ℕ} (h : MatAt w m p M f) (hF : f ≤ F) :
    Framed (fun m' => MatAt w m' p M F) m f L F :=
  fun _ hm' => RatVec.matAt_mono (h.mono_mem fun a ha => hm' a (by omega) (Or.inl ha)) hF

/-- A matrix whose cells and entries lie at or above `L` is framed. -/
theorem framed_matAt_above {w : ℕ} {m : ℕ → ℕ} {p k l : ℕ} {M : Matrix (Fin k) (Fin l) ℚ}
    {f L F : ℕ} (h : MatAt w m p M F) (hp : L ≤ p)
    (hent : ∀ (i : Fin k) (j : Fin l), L ≤ m (p + 2 + (i * l + j)) ∧
      L ≤ m (m (p + 2 + (i * l + j))) ∧ L ≤ m (m (p + 2 + (i * l + j)) + 1)) :
    Framed (fun m' => MatAt w m' p M F) m f L F := by
  intro m' hm'
  obtain ⟨hpF, hk, hl, hA⟩ := h
  have hidx : ∀ (i : Fin k) (j : Fin l), (i : ℕ) * l + j < k * l := by
    intro i j
    have hi := i.2
    have hj := j.2
    nlinarith
  refine ⟨hpF, by rw [hm' p (by omega) (Or.inr hp), hk], ?_, fun i j => ?_⟩
  · rw [hm' (p + 1) (by
      rcases Nat.eq_zero_or_pos (k * l) with h0 | h0 <;> omega) (Or.inr (by omega)), hl]
  · have hc : m' (p + 2 + (i * l + j)) = m (p + 2 + (i * l + j)) :=
      hm' _ (by have := hidx i j; omega) (Or.inr (by omega))
    rw [hc]
    obtain ⟨h₁, h₂, h₃⟩ := hent i j
    exact Proj.ratAt_of_eq_above (hA i j) h₁ h₂ h₃ fun a ha haF => hm' a haF (Or.inr ha)

/-- **The rational `1`.** The five cells `[p + 2, p + 3, 0, 1, 1]` at `p` store `1`: pointers to
the integer `1` (sign `0`, block `[1, 1]` at `p + 3`) and to the same block `[1, 1]`. -/
theorem ratAt_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p f : ℕ} (h₀ : m p = p + 2)
    (h₁ : m (p + 1) = p + 3) (h₂ : m (p + 2) = 0) (h₃ : m (p + 3) = 1) (h₄ : m (p + 4) = 1)
    (hf : p + 5 ≤ f) : RatAt w m p 1 f := by
  have hb : Holds w m (p + 3) 1 :=
    NatAddBit.holds_one hw h₃ (by rw [show p + 3 + 1 = p + 4 by omega]; exact h₄)
  have he : blockEnd w (p + 3) 1 ≤ f := by
    unfold blockEnd
    rw [NatAddBit.digitLen_one hw]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [h₀, Rat.num_one]
    refine ⟨by rw [h₂]; rfl, ?_⟩
    rw [show (1 : ℤ).natAbs = 1 from rfl, show p + 2 + 1 = p + 3 by omega]
    exact ⟨hb, he⟩
  · rw [h₁, Rat.den_one]
    exact ⟨hb, he⟩

end GramRealizeW

/-! ### The pivot row -/

namespace PivotRowW

open RatVec GramRealizeW

/-- The dividend of `RatDiv.program` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 90 := 57
/-- The divisor of `RatDiv.program` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 90 := 58
/-- The radix of `RatDiv.program` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 90 := 59
/-- The half width of `RatDiv.program` (bank register `RatArith.half`). -/
abbrev rHalf : Fin 90 := 60
/-- The frontier of `RatDiv.program` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 90 := 61
/-- The result of `RatDiv.program` (bank register `RatArith.res`). -/
abbrev rRes : Fin 90 := 62
/-- Address of the matrix `A` (preserved). -/
abbrev ps : Fin 90 := 77
/-- The radix (preserved). -/
abbrev beta : Fin 90 := 78
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 90 := 79
/-- The frontier. -/
abbrev frontier : Fin 90 := 80
/-- The result: the address of the vector, the initial frontier. -/
abbrev res : Fin 90 := 81
/-- Constant one. -/
abbrev one : Fin 90 := 82
/-- Constant two. -/
abbrev two : Fin 90 := 83
/-- Constant three. -/
abbrev three : Fin 90 := 84
/-- The length `m` of the pivot row. -/
abbrev len : Fin 90 := 85
/-- The loop index `j`. -/
abbrev idx : Fin 90 := 86
/-- The address `f + 1` of the pointer cells of the result. -/
abbrev out : Fin 90 := 87
/-- Scratch. -/
abbrev t : Fin 90 := 88
/-- Scratch. -/
abbrev s : Fin 90 := 89

/-- The entry `j`: the pointers to `A 0 (j + 1)` (cell `ps + 3 + j`) and to `A 0 0` (cell
`ps + 2`), the quotient (`RatDiv`), whose address goes into the cell `f + 1 + j`. -/
def body : Code .standard 90 := ram[
  t ← ps + three; t ← t + idx; t ← *t; rPa ← t;
  s ← ps + two; s ← *s; rPb ← s;
  rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatDiv.program.rename (natBank (by norm_num))⟫;
  t ← rRes; s ← out + idx; *s ← t; frontier ← rFrontier; idx ← idx + one ]

/-- **The pivot row** of a stored `(m + 1) × (m + 1)` matrix: the length cell and the `m` pointer
cells at the frontier `f`, then `body` for `j = 0, …, m - 1`. -/
def program : Code .standard 90 := ram[
  one ← #1; two ← #2; three ← #3; len ← *ps; len ← len - one;
  res ← frontier; *res ← len; t ← len + one; frontier ← frontier + t;
  out ← res + one; idx ← #0;
  while idx < len do [ ⟪body⟫ ] ]

/-- The instruction bound, for a pivot row of length `m` and entries of at most `β` bits and `ℓ`
digits. -/
def time (m β ℓ : ℕ) : ℕ := m * (RatDiv.time (2 * β) (2 * ℓ) + 17) + 13

/-- The cells allocated at the frontier: the vector and `m` quotients. -/
def alloc (m β ℓ : ℕ) : ℕ := m + 1 + m * RatDiv.alloc (2 * β) (2 * ℓ)

/-- The invariant of the loop after `j` rounds, for the initial data `x`, the initial frontier `f`
and the cells `D` allocated by a round. -/
def Inv (w : ℕ) (x : Data 90) (A : ℕ → ℕ → ℚ) (f m D j : ℕ) (y : Data 90) : Prop :=
  y.regs ps = x.regs ps ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs len = m ∧
    y.regs out = f + 1 ∧
    f + m + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + m + 1 + j * D ∧ y.mem f = m ∧
    (∀ i < j, f + m + 1 ≤ y.mem (f + 1 + i) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + i)) (A 0 (i + 1) / A 0 0) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One entry.** From the invariant after `j < m` rounds, `body` reaches the invariant after
`j + 1` rounds within `RatDiv.time (2 β) (2 ℓ) + 15` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 90) {A : ℕ → ℕ → ℚ} {m f β ℓ : ℕ}
    (hps : MatAt w x.mem (x.regs ps) (natSq (m + 1) A) f) (hA0 : A 0 0 ≠ 0)
    (hAb : ∀ j < m + 1, ratBits (A 0 j) ≤ β) (hAd : ∀ j < m + 1, ratDigits w (A 0 j) ≤ ℓ)
    (hfit : Fits w (f + alloc m β ℓ)) (y : Data 90)
    (hy : Inv w x A f m (RatDiv.alloc (2 * β) (2 * ℓ)) (y.regs idx) y) (hlt : y.regs idx < m) :
    ∃ z, ExecWithin w body y z (RatDiv.time (2 * β) (2 * ℓ) + 15) ∧
      Inv w x A f m (RatDiv.alloc (2 * β) (2 * ℓ)) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_ps, g_beta, g_half, g_res, g_one, g_two, g_three, g_len, g_out, hF0, hF, hk0, hent,
    hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  rw [hpS] at hps g_ps
  have hal : alloc m β ℓ = m + 1 + m * RatDiv.alloc (2 * β) (2 * ℓ) := rfl
  have hjA : (j + 1) * RatDiv.alloc (2 * β) (2 * ℓ) ≤ m * RatDiv.alloc (2 * β) (2 * ℓ) :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * RatDiv.alloc (2 * β) (2 * ℓ) =
      j * RatDiv.alloc (2 * β) (2 * ℓ) + RatDiv.alloc (2 * β) (2 * ℓ) := Nat.succ_mul _ _
  have hpk : pS + 1 + (m + 1) * (m + 1) < f := hps.1
  have hmm : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
  -- the operands
  have hS : MatAt w y.mem pS (natSq (m + 1) A) F := matAt_mono (hps.mono_mem hmem) (by omega)
  have hRa : RatAt w y.mem (y.mem (pS + 3 + j)) (A 0 (j + 1)) F := by
    have h := matAt_natSq_entry hS (i := 0) (j := j + 1) (by omega) (by omega)
    rwa [show pS + 2 + (0 * (m + 1) + (j + 1)) = pS + 3 + j by ring] at h
  have hRb : RatAt w y.mem (y.mem (pS + 2)) (A 0 0) F := by
    have h := matAt_natSq_entry hS (i := 0) (j := 0) (by omega) (by omega)
    rwa [show pS + 2 + (0 * (m + 1) + 0) = pS + 2 by ring] at h
  -- the sizes
  have hab := hAb (j + 1) (by omega)
  have had := hAd (j + 1) (by omega)
  have hbb := hAb 0 (by omega)
  have hbd := hAd 0 (by omega)
  have htm := ratDiv_time_mono
    (show ratBits (A 0 (j + 1)) + ratBits (A 0 0) ≤ 2 * β by omega)
    (show ratDigits w (A 0 (j + 1)) + ratDigits w (A 0 0) ≤ 2 * ℓ by omega)
  have ham := ratDiv_alloc_mono
    (show ratBits (A 0 (j + 1)) + ratBits (A 0 0) ≤ 2 * β by omega)
    (show ratDigits w (A 0 (j + 1)) + ratDigits w (A 0 0) ≤ 2 * ℓ by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hf3 : Fits w (pS + 3) := hfit.of_le (by omega)
  have hf3j : Fits w (pS + 3 + j) := hfit.of_le (by omega)
  have hf2 : Fits w (pS + 2) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_ps, g_three, hj, g_two, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the quotient `A 0 (j + 1) / A 0 0` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (pS + 3 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = y.mem (pS + 2) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 90, 77 ≤ r'.val → r' ≠ t → r' ≠ s → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ rPa := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ rPb := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ rBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ rHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ rFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (RatDiv.exec hw (x₁.comap (natBank (k := 77) (n := 90) (by norm_num)))
    (q₁ := A 0 (j + 1)) (q₂ := A 0 0) (f := F) hA0 e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hRa)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [e₂, em₁]; exact hRb)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (A 0 (j + 1) / A 0 0) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatDiv.alloc (ratBits (A 0 (j + 1)) + ratBits (A 0 0))
      (ratDigits w (A 0 (j + 1)) + ratDigits w (A 0 0)) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ r' : Fin 90, 77 ≤ r'.val → r' ≠ t → r' ≠ s → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂]
  have y₁out : y₁.regs out = f + 1 := by
    rw [k₂ out (by decide) (by decide) (by decide), g_out]
  have y₁idx : y₁.regs idx = j := by rw [k₂ idx (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfo : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁out, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [k₂ ps (by decide) (by decide) (by decide), g_ps, hpS]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [k₂ res (by decide) (by decide) (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₂ two (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [k₂ three (by decide) (by decide) (by decide), g_three]
  · wram_simp; rw [k₂ len (by decide) (by decide) (by decide), g_len]
  · wram_simp; exact y₁out
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · by_cases hij : i = j
    · subst hij
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have hi' : i < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i hi'
      have hP := h₄.1
      have r₀ : y₁.mem (f + 1 + i) = y.mem (f + 1 + i) := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 1 + i)) = y.mem (y.mem (f + 1 + i)) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 1 + i) + 1) = y.mem (y.mem (f + 1 + i) + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The pivot row.** For `w ≥ 2`, an `ℕ`-indexed matrix `A` stored as an `(m + 1) × (m + 1)`
matrix at `ps` below the frontier `f` (`MatAt`), with `A 0 0 ≠ 0` and first-row entries of at
most `β` bits and `ℓ` digits, the radix in `beta`, the half width `w / 2` in `half`, and the
largest address `f + alloc m β ℓ` fitting a word, the program writes the vector of the quotients
`A 0 (j + 1) / A 0 0` (`j < m`) at `f` (`VecAt`: the length cell `f`, the pointer cells `f + 1 + j`,
and the entries at or above `f + m + 1`, each with its two pointers above it), leaves `f` in `res`
and advances the frontier past it, at most to `f + alloc m β ℓ`, within `time m β ℓ`
instructions. Memory below `f`, the radix, `half` and `ps` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 90) {A : ℕ → ℕ → ℚ} {m f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hps : MatAt w x.mem (x.regs ps) (natSq (m + 1) A) f) (hA0 : A 0 0 ≠ 0)
    (hAb : ∀ j < m + 1, ratBits (A 0 j) ≤ β) (hAd : ∀ j < m + 1, ratDigits w (A 0 j) ≤ ℓ)
    (hfit : Fits w (f + alloc m β ℓ)) :
    ∃ y, ExecWithin w program x y (time m β ℓ) ∧
      y.regs res = f ∧
      VecAt w y.mem f (fun j : Fin m => A 0 (j + 1) / A 0 0) (y.regs frontier) ∧
      (∀ i : Fin m, f + m + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs frontier ≤ f + alloc m β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs ps = x.regs ps := by
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  have hps' := hps
  rw [hpS] at hps'
  obtain ⟨hpn, hn, -⟩ := hps'
  have hal : alloc m β ℓ = m + 1 + m * RatDiv.alloc (2 * β) (2 * ℓ) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    have h4 : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    show 3 < 2 ^ w
    norm_num at h4
    omega
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hk1 : Fits w (m + 1) := hfit.of_le (by omega)
  have hfk : Fits w (f + (m + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpS, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x A f m (RatDiv.alloc (2 * β) (2 * ℓ)) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hpS], by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hhalf], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := m)
    (body := body) (Inv w x A f m (RatDiv.alloc (2 * β) (2 * ℓ)))
    (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_exec hw x hps hA0 hAb hAd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_ps, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hyk, hent, hmem⟩ := hPy
  have hT : m * (RatDiv.time (2 * β) (2 * ℓ) + 15 + 2) + 2 + 11 = time m β ℓ := by
    unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk, fun i => ?_⟩,
    fun i => ?_, by omega, hmem, g_beta, g_half, g_ps⟩
  · exact (hent i i.2).2.2.2
  · exact ⟨(hent i i.2).1, (hent i i.2).2.1, (hent i i.2).2.2.1⟩

/-- **The pivot row on renamed registers.** `PivotRowW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 90 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A : ℕ → ℕ → ℚ} {m f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hps : MatAt w x.mem (x.regs (g ps)) (natSq (m + 1) A) f)
    (hA0 : A 0 0 ≠ 0)
    (hAb : ∀ j < m + 1, ratBits (A 0 j) ≤ β) (hAd : ∀ j < m + 1, ratDigits w (A 0 j) ≤ ℓ)
    (hfit : Fits w (f + alloc m β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m β ℓ) ∧
      y.regs (g res) = f ∧
      VecAt w y.mem f (fun j : Fin m => A 0 (j + 1) / A 0 0) (y.regs (g frontier)) ∧
      (∀ i : Fin m, f + m + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs (g frontier) ≤ f + alloc m β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g ps) = x.regs (g ps) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hps hA0 hAb hAd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end PivotRowW

/-! ### The Schur complement -/

namespace SchurW

open RatVec GramRealizeW

/-- The first operand of `RatMul` and `RatSub` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 96 := 57
/-- The second operand of `RatMul` and `RatSub` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 96 := 58
/-- The radix of the bank (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 96 := 59
/-- The half width of the bank (bank register `RatArith.half`). -/
abbrev rHalf : Fin 96 := 60
/-- The frontier of the bank (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 96 := 61
/-- The result of the bank (bank register `RatArith.res`). -/
abbrev rRes : Fin 96 := 62
/-- Address of the matrix `A` (preserved). -/
abbrev ps : Fin 96 := 77
/-- Address of the vector `v` (preserved). -/
abbrev pv : Fin 96 := 78
/-- The radix (preserved). -/
abbrev beta : Fin 96 := 79
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 96 := 80
/-- The frontier. -/
abbrev frontier : Fin 96 := 81
/-- The result: the address of the matrix, the initial frontier. -/
abbrev res : Fin 96 := 82
/-- Constant one. -/
abbrev one : Fin 96 := 83
/-- Constant two. -/
abbrev two : Fin 96 := 84
/-- Constant three. -/
abbrev three : Fin 96 := 85
/-- The size `m + 1` of `A`. -/
abbrev dim : Fin 96 := 86
/-- The size `m` of the result. -/
abbrev sub : Fin 96 := 87
/-- The number `m²` of entries. -/
abbrev cnt : Fin 96 := 88
/-- The index `e = i m + j` of the entry `(i, j)`. -/
abbrev idx : Fin 96 := 89
/-- The address `f + 2` of the entry pointers. -/
abbrev base : Fin 96 := 90
/-- The row `i = e / m`. -/
abbrev ii : Fin 96 := 91
/-- The column `j = e % m`. -/
abbrev jj : Fin 96 := 92
/-- The address of the product `v i · A 0 (j + 1)`. -/
abbrev prod : Fin 96 := 93
/-- Scratch. -/
abbrev t : Fin 96 := 94
/-- Scratch. -/
abbrev s : Fin 96 := 95

/-- The entry of index `e = i m + j`: the product `v i · A 0 (j + 1)` (`RatMul`, from the cells
`pv + 1 + i` and `ps + 3 + j`) and the difference `A (i + 1) (j + 1) - v i · A 0 (j + 1)`
(`RatSub`, from the cell `ps + 2 + ((i + 1) (m + 1) + j + 1)`), whose address goes into the cell
`f + 2 + e`. -/
def body : Code .standard 96 := ram[
  ii ← idx / sub; jj ← idx % sub;
  t ← pv + one; t ← t + ii; t ← *t; rPa ← t;
  s ← ps + three; s ← s + jj; s ← *s; rPb ← s;
  rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  prod ← rRes; frontier ← rFrontier;
  t ← ii * dim; t ← t + dim; t ← t + jj; t ← t + ps; t ← t + three; t ← *t; rPa ← t; rPb ← prod;
  rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatSub.program.rename (natBank (by norm_num))⟫;
  t ← rRes; s ← base + idx; *s ← t; frontier ← rFrontier; idx ← idx + one ]

/-- **The Schur complement step**: the header `m, m` and the `m²` entry pointers at the frontier
`f`, then `body` for the entries `e = 0, …, m² - 1` in row-major order. -/
def program : Code .standard 96 := ram[
  one ← #1; two ← #2; three ← #3; dim ← *ps; sub ← dim - one; cnt ← sub * sub;
  res ← frontier; *res ← sub; t ← res + one; *t ← sub;
  base ← res + two; frontier ← base + cnt; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The cells allocated by one entry. -/
def bodyAlloc (β ℓ : ℕ) : ℕ := RatMul.alloc (2 * β) (2 * ℓ) + RatSub.alloc (3 * β) (3 * ℓ)

/-- The instruction bound, for a result of size `m` and entries of at most `β` bits and `ℓ`
digits. -/
def time (m β ℓ : ℕ) : ℕ :=
  m * m * (RatMul.time (2 * β) (2 * ℓ) + RatSub.time (3 * β) (3 * ℓ) + 33) + 15

/-- The cells allocated at the frontier: the header, the `m²` pointers and `m²` entries with their
products. -/
def alloc (m β ℓ : ℕ) : ℕ := m * m + 2 + m * m * bodyAlloc β ℓ

/-- The value of the entry `(i, j)`. -/
abbrev entry (A : ℕ → ℕ → ℚ) (v : ℕ → ℚ) (i j : ℕ) : ℚ := A (i + 1) (j + 1) - v i * A 0 (j + 1)

/-- The invariant of the loop after `e` entries. -/
def Inv (w : ℕ) (x : Data 96) (A : ℕ → ℕ → ℚ) (v : ℕ → ℚ) (m f D e : ℕ) (y : Data 96) : Prop :=
  y.regs ps = x.regs ps ∧ y.regs pv = x.regs pv ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs three = 3 ∧ y.regs dim = m + 1 ∧ y.regs sub = m ∧ y.regs cnt = m * m ∧
    y.regs base = f + 2 ∧
    f + 2 + m * m ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + m * m + e * D ∧
    y.mem f = m ∧ y.mem (f + 1) = m ∧
    (∀ e' < e, f + 2 + m * m ≤ y.mem (f + 2 + e') ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e')) ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e') + 1) ∧
      RatAt w y.mem (y.mem (f + 2 + e')) (entry A v (e' / m) (e' % m)) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- The cell of the entry `(i + 1, j + 1)` of an `(m + 1) × (m + 1)` matrix is inside it. -/
theorem idx_succ_lt {i j m : ℕ} (hi : i < m) (hj : j < m) :
    (i + 1) * (m + 1) + (j + 1) < (m + 1) * (m + 1) := by
  nlinarith

/-- Row-major cells of an `m × m` matrix. -/
theorem rowMajor_lt {i j m : ℕ} (hi : i < m) (hj : j < m) : i * m + j < m * m := by
  nlinarith

/-- **One entry.** From the invariant after `e < m²` entries, `body` reaches the invariant after
`e + 1` entries. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 96) {A : ℕ → ℕ → ℚ} {v : ℕ → ℚ} {m f β ℓ : ℕ}
    (hps : MatAt w x.mem (x.regs ps) (natSq (m + 1) A) f)
    (hpv : VecAt w x.mem (x.regs pv) (fun i : Fin m => v i) f)
    (hAb : ∀ i j, i < m + 1 → j < m + 1 → ratBits (A i j) ≤ β)
    (hAd : ∀ i j, i < m + 1 → j < m + 1 → ratDigits w (A i j) ≤ ℓ)
    (hvb : ∀ i < m, ratBits (v i) ≤ β) (hvd : ∀ i < m, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc m β ℓ)) (y : Data 96)
    (hy : Inv w x A v m f (bodyAlloc β ℓ) (y.regs idx) y) (hlt : y.regs idx < m * m) :
    ∃ z, ExecWithin w body y z (RatMul.time (2 * β) (2 * ℓ) + RatSub.time (3 * β) (3 * ℓ) + 31) ∧
      Inv w x A v m f (bodyAlloc β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_ps, g_pv, g_beta, g_half, g_res, g_one, g_two, g_three, g_dim, g_sub, g_cnt, g_base,
    hF0, hF, hk0, hk1, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpS] at hps g_ps
  rw [hpV] at hpv g_pv
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
  obtain ⟨i, hi⟩ : ∃ i, e / m = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, e % m = j := ⟨_, rfl⟩
  have him : i < m := hi ▸ Nat.div_lt_of_lt_mul hlt
  have hjm : j < m := hj ▸ Nat.mod_lt _ hmpos
  have hal : alloc m β ℓ = m * m + 2 + m * m * bodyAlloc β ℓ := rfl
  have hba : bodyAlloc β ℓ = RatMul.alloc (2 * β) (2 * ℓ) + RatSub.alloc (3 * β) (3 * ℓ) := rfl
  have heA : (e + 1) * bodyAlloc β ℓ ≤ m * m * bodyAlloc β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * bodyAlloc β ℓ = e * bodyAlloc β ℓ + bodyAlloc β ℓ := Nat.succ_mul _ _
  have hpk : pS + 1 + (m + 1) * (m + 1) < f := hps.1
  have hpvk : pV + m < f := hpv.1
  have hidx : (i + 1) * (m + 1) + (j + 1) < (m + 1) * (m + 1) := idx_succ_lt him hjm
  have haddr : pS + 2 + ((i + 1) * (m + 1) + (j + 1)) = i * (m + 1) + (m + 1) + j + pS + 3 := by
    ring
  have hexp : (i + 1) * (m + 1) = i * (m + 1) + (m + 1) := by ring
  have haddr_lt : i * (m + 1) + (m + 1) + j + pS + 3 < f := by omega
  -- the operands
  have hS : MatAt w y.mem pS (natSq (m + 1) A) F := matAt_mono (hps.mono_mem hmem) (by omega)
  have hV : VecAt w y.mem pV (fun i : Fin m => v i) F := vecAt_mono (hpv.mono_mem hmem) (by omega)
  have hRv : RatAt w y.mem (y.mem (pV + 1 + i)) (v i) F := hV.2.2 ⟨i, him⟩
  have hR0 : RatAt w y.mem (y.mem (pS + 3 + j)) (A 0 (j + 1)) F := by
    have h := matAt_natSq_entry hS (i := 0) (j := j + 1) (by omega) (by omega)
    rwa [show pS + 2 + (0 * (m + 1) + (j + 1)) = pS + 3 + j by ring] at h
  have hRij : RatAt w y.mem (y.mem (i * (m + 1) + (m + 1) + j + pS + 3)) (A (i + 1) (j + 1)) F := by
    have h := matAt_natSq_entry hS (i := i + 1) (j := j + 1) (by omega) (by omega)
    rwa [haddr] at h
  -- the sizes
  have hvb' := hvb i him
  have hvd' := hvd i him
  have h0b := hAb 0 (j + 1) (by omega) (by omega)
  have h0d := hAd 0 (j + 1) (by omega) (by omega)
  have hijb := hAb (i + 1) (j + 1) (by omega) (by omega)
  have hijd := hAd (i + 1) (j + 1) (by omega) (by omega)
  obtain ⟨hpb, hpd⟩ := sizes_rat_mul hw (v i) (A 0 (j + 1))
  have htm₁ := ratMul_time_mono
    (show ratBits (v i) + ratBits (A 0 (j + 1)) ≤ 2 * β by omega)
    (show ratDigits w (v i) + ratDigits w (A 0 (j + 1)) ≤ 2 * ℓ by omega)
  have ham₁ := ratMul_alloc_mono
    (show ratBits (v i) + ratBits (A 0 (j + 1)) ≤ 2 * β by omega)
    (show ratDigits w (v i) + ratDigits w (A 0 (j + 1)) ≤ 2 * ℓ by omega)
  have htm₂ := VecSubW.ratSub_time_mono
    (show ratBits (A (i + 1) (j + 1)) + ratBits (v i * A 0 (j + 1)) ≤ 3 * β by omega)
    (show ratDigits w (A (i + 1) (j + 1)) + ratDigits w (v i * A 0 (j + 1)) ≤ 3 * ℓ by omega)
  have ham₂ := VecSubW.ratSub_alloc_mono
    (show ratBits (A (i + 1) (j + 1)) + ratBits (v i * A 0 (j + 1)) ≤ 3 * β by omega)
    (show ratDigits w (A (i + 1) (j + 1)) + ratDigits w (v i * A 0 (j + 1)) ≤ 3 * ℓ by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfi : Fits w i := hfit.of_le (by omega)
  have hfei : Fits w (e / m) := hi ▸ hfi
  have hfj : Fits w j := hfit.of_le (by omega)
  have hfej : Fits w (e % m) := hj ▸ hfj
  have hfv1 : Fits w (pV + 1) := hfit.of_le (by omega)
  have hfv1i : Fits w (pV + 1 + i) := hfit.of_le (by omega)
  have hfs3 : Fits w (pS + 3) := hfit.of_le (by omega)
  have hfs3j : Fits w (pS + 3 + j) := hfit.of_le (by omega)
  unfold body
  wram_exec [he, g_sub, hi, hj, g_pv, g_one, g_ps, g_three, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the product `v i · A 0 (j + 1)` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (pV + 1 + i) := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = y.mem (pS + 3 + j) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 96, 77 ≤ r'.val → r' ≠ t → r' ≠ s → r' ≠ ii → r' ≠ jj →
      x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂ h₃ h₄
    have n₁ : r' ≠ rPa := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ rPb := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ rBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ rHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ rFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  have x₁ii : x₁.regs ii = i := by subst hx₁; wram_simp
  have x₁jj : x₁.regs jj = j := by subst hx₁; wram_simp
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 96) (by norm_num)))
    (q₁ := v i) (q₂ := A 0 (j + 1)) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hRv)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [e₂, em₁]; exact hR0)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (v i * A 0 (j + 1)) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (ratBits (v i) + ratBits (A 0 (j + 1)))
      (ratDigits w (v i) + ratDigits w (A 0 (j + 1))) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ r' : Fin 96, 77 ≤ r'.val → r' ≠ t → r' ≠ s → r' ≠ ii → r' ≠ jj →
      y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ h₃ h₄ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂ h₃ h₄]
  have y₁ii : y₁.regs ii = i := by rw [hout₁ ii (natBank_ne _ (by decide)), x₁ii]
  have y₁jj : y₁.regs jj = j := by rw [hout₁ jj (natBank_ne _ (by decide)), x₁jj]
  have y₁dim : y₁.regs dim = m + 1 := by
    rw [k₁ dim (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  have y₁ps : y₁.regs ps = pS := by
    rw [k₁ ps (by decide) (by decide) (by decide) (by decide) (by decide), g_ps]
  have y₁three : y₁.regs three = 3 := by
    rw [k₁ three (by decide) (by decide) (by decide) (by decide) (by decide), g_three]
  have y₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by decide) (by decide) (by decide) (by decide) (by decide), g_half]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hcell : y₁.mem (i * (m + 1) + (m + 1) + j + pS + 3) =
      y.mem (i * (m + 1) + (m + 1) + j + pS + 3) := hm₁ _ (by omega)
  have hfa₁ : Fits w (i * (m + 1)) := hfit.of_le (by omega)
  have hfa₂ : Fits w (i * (m + 1) + (m + 1)) := hfit.of_le (by omega)
  have hfa₃ : Fits w (i * (m + 1) + (m + 1) + j) := hfit.of_le (by omega)
  have hfa₄ : Fits w (i * (m + 1) + (m + 1) + j + pS) := hfit.of_le (by omega)
  have hfa₅ : Fits w (i * (m + 1) + (m + 1) + j + pS + 3) := hfit.of_le (by omega)
  wram_exec [hres₁', hF₁, y₁ii, y₁dim, y₁jj, y₁ps, y₁three, hcell, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- the difference `A (i + 1) (j + 1) - v i · A 0 (j + 1)` at `F₁`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs rPa = y.mem (i * (m + 1) + (m + 1) + j + pS + 3) := by subst hx₂; wram_simp
  have f₂ : x₂.regs rPb = F := by subst hx₂; wram_simp
  have f₃ : x₂.regs rBeta = radix w := by subst hx₂; wram_simp
  have f₄ : x₂.regs rHalf = w / 2 := by subst hx₂; wram_simp
  have f₅ : x₂.regs rFrontier = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ r' : Fin 96, 77 ≤ r'.val → r' ≠ t → r' ≠ prod → r' ≠ frontier →
      x₂.regs r' = y₁.regs r' := by
    intro r' hr' h₁ h₂ h₃
    have n₁ : r' ≠ rPa := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ rPb := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ rBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ rHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ rFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₂; wram_simp
  have hRij₂ : RatAt w x₂.mem (y.mem (i * (m + 1) + (m + 1) + j + pS + 3)) (A (i + 1) (j + 1))
      F₁ := by
    rw [em₂]; exact (hRij.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hRp₂ : RatAt w x₂.mem F (v i * A 0 (j + 1)) F₁ := by rw [em₂]; exact hR₁'
  wram_call (RatSub.exec hw (x₂.comap (natBank (k := 77) (n := 96) (by norm_num)))
    (q₁ := A (i + 1) (j + 1)) (q₂ := v i * A 0 (j + 1)) (f := F₁) f₃ f₄ f₅
    (by show RatAt w x₂.mem (x₂.regs rPa) _ F₁; rw [f₁]; exact hRij₂)
    (by show RatAt w x₂.mem (x₂.regs rPb) _ F₁; rw [f₂]; exact hRp₂)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs rRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem F₁ (A (i + 1) (j + 1) - v i * A 0 (j + 1)) F₂ := hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F₁ + RatSub.alloc (ratBits (A (i + 1) (j + 1)) + ratBits (v i * A 0 (j + 1)))
      (ratDigits w (A (i + 1) (j + 1)) + ratDigits w (v i * A 0 (j + 1))) := hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ + 1 < F₂ := hR₂'.1
  have k₂ : ∀ r' : Fin 96, 77 ≤ r'.val → r' ≠ t → r' ≠ s → r' ≠ ii → r' ≠ jj → r' ≠ prod →
      r' ≠ frontier → y₂.regs r' = y.regs r' := fun r' hr' h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hout₂ r' (natBank_ne _ hr'), g₂ r' hr' h₁ h₅ h₆, k₁ r' hr' h₁ h₂ h₃ h₄]
  have y₂base : y₂.regs base = f + 2 := by
    rw [k₂ base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_base]
  have y₂idx : y₂.regs idx = e := by
    rw [k₂ idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), he]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_one]
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  have hfb : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', y₂base, y₂idx, hF₂, y₂one]
  have kk : ∀ r' : Fin 96, 77 ≤ r'.val → r' ≠ t → r' ≠ s → r' ≠ ii → r' ≠ jj → r' ≠ prod →
      r' ≠ frontier → r' ≠ idx → y₂.regs r' = y.regs r' := fun r' hr' h₁ h₂ h₃ h₄ h₅ h₆ _ =>
    k₂ r' hr' h₁ h₂ h₃ h₄ h₅ h₆
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [kk ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_ps, hpS]
  · wram_simp; rw [kk pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pv, hpV]
  · wram_simp; rw [kk beta (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [kk half (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [kk res (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_res]
  · wram_simp; exact y₂one
  · wram_simp; rw [kk two (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [kk three (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_three]
  · wram_simp; rw [kk dim (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_dim]
  · wram_simp; rw [kk sub (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_sub]
  · wram_simp; rw [kk cnt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_cnt]
  · wram_simp; exact y₂base
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₂ f (by omega), hk0]
  · wram_simp; rw [hm₂ (f + 1) (by omega), hk1]
  · by_cases hee : e' = e
    · subst hee
      rw [hi, hj]
      wram_simp
      refine ⟨by omega, hp₂, hq₂, ?_⟩
      exact ratAt_update_of_lt hR₂' (by omega) (by omega) (by omega)
    · have he'' : e' < e := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent e' he''
      have hP := h₄.1
      have r₀ : y₂.mem (f + 2 + e') = y.mem (f + 2 + e') := hm₂ _ (by omega)
      have r₁ : y₂.mem (y.mem (f + 2 + e')) = y.mem (y.mem (f + 2 + e')) := hm₂ _ (by omega)
      have r₂ : y₂.mem (y.mem (f + 2 + e') + 1) = y.mem (y.mem (f + 2 + e') + 1) :=
        hm₂ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₂ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₂ a (by omega), hmem a ha]

/-- **The Schur complement step.** For `w ≥ 2`, an `ℕ`-indexed matrix `A` stored as an
`(m + 1) × (m + 1)` matrix at `ps` and a vector `v` of length `m` at `pv`, below the frontier `f`
(`MatAt`, `VecAt`), entries of at most `β` bits and `ℓ` digits, the radix in `beta`, the half width
`w / 2` in `half`, and the largest address `f + alloc m β ℓ` fitting a word, the program writes
the `m × m` matrix of the entries `A (i + 1) (j + 1) - v i · A 0 (j + 1)` at `f` (`MatAt`; every
entry at or above `f + 2 + m²`, with its two pointers above it), leaves `f` in `res` and advances
the frontier past it, at most to `f + alloc m β ℓ`, within `time m β ℓ` instructions. Memory below
`f`, the radix, `half`, `ps` and `pv` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 96) {A : ℕ → ℕ → ℚ} {v : ℕ → ℚ} {m f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hps : MatAt w x.mem (x.regs ps) (natSq (m + 1) A) f)
    (hpv : VecAt w x.mem (x.regs pv) (fun i : Fin m => v i) f)
    (hAb : ∀ i j, i < m + 1 → j < m + 1 → ratBits (A i j) ≤ β)
    (hAd : ∀ i j, i < m + 1 → j < m + 1 → ratDigits w (A i j) ≤ ℓ)
    (hvb : ∀ i < m, ratBits (v i) ≤ β) (hvd : ∀ i < m, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc m β ℓ)) :
    ∃ y, ExecWithin w program x y (time m β ℓ) ∧
      y.regs res = f ∧ MatAt w y.mem f (natSq m (entry A v)) (y.regs frontier) ∧
      (∀ i j : ℕ, i < m → j < m → f + 2 + m * m ≤ y.mem (f + 2 + (i * m + j)) ∧
        y.mem (f + 2 + (i * m + j)) + 2 ≤ y.mem (y.mem (f + 2 + (i * m + j))) ∧
        y.mem (f + 2 + (i * m + j)) + 2 ≤ y.mem (y.mem (f + 2 + (i * m + j)) + 1)) ∧
      y.regs frontier ≤ f + alloc m β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs ps = x.regs ps ∧
      y.regs pv = x.regs pv := by
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs ps = p := ⟨_, rfl⟩
  have hps' := hps
  rw [hpS] at hps'
  obtain ⟨hpn, hn, -⟩ := hps'
  have hal : alloc m β ℓ = m * m + 2 + m * m * bodyAlloc β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    have h4 : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    show 3 < 2 ^ w
    norm_num at h4
    omega
  have hmsq := Nat.le_mul_self m
  have hfm : Fits w m := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hmm : Fits w (m * m) := hfit.of_le (by omega)
  have hf2m : Fits w (f + 2 + m * m) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpS, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x A v m f (bodyAlloc β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hpS], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun e' he' => absurd he' (Nat.not_lt_zero _), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt) (N := m * m)
    (body := body) (Inv w x A v m f (bodyAlloc β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hps hpv hAb hAd hvb hvd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_ps, g_pv, g_beta, g_half, g_res, -, -, -, -, -, -, -, hF0, hF, hyk0, hyk1, hent,
    hmem⟩ := hPy
  have hT : m * m * (RatMul.time (2 * β) (2 * ℓ) + RatSub.time (3 * β) (3 * ℓ) + 31 + 2) + 2 +
      13 = time m β ℓ := by
    unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk0, hyk1, fun i j => ?_⟩,
    fun i j hi hj => ?_, by omega, hmem, g_beta, g_half, g_ps, g_pv⟩
  · have hij := rowMajor_lt i.2 j.2
    obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := (i : ℕ)) j.2
    have h := (hent (i * m + j) hij).2.2.2
    rw [hd, hm] at h
    exact h
  · have hij := rowMajor_lt hi hj
    exact ⟨(hent _ hij).1, (hent _ hij).2.1, (hent _ hij).2.2.1⟩

/-- **The Schur complement step on renamed registers.** `SchurW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 96 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A : ℕ → ℕ → ℚ} {v : ℕ → ℚ} {m f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hps : MatAt w x.mem (x.regs (g ps)) (natSq (m + 1) A) f)
    (hpv : VecAt w x.mem (x.regs (g pv)) (fun i : Fin m => v i) f)
    (hAb : ∀ i j, i < m + 1 → j < m + 1 → ratBits (A i j) ≤ β)
    (hAd : ∀ i j, i < m + 1 → j < m + 1 → ratDigits w (A i j) ≤ ℓ)
    (hvb : ∀ i < m, ratBits (v i) ≤ β) (hvd : ∀ i < m, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc m β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m β ℓ) ∧
      y.regs (g res) = f ∧ MatAt w y.mem f (natSq m (entry A v)) (y.regs (g frontier)) ∧
      (∀ i j : ℕ, i < m → j < m → f + 2 + m * m ≤ y.mem (f + 2 + (i * m + j)) ∧
        y.mem (f + 2 + (i * m + j)) + 2 ≤ y.mem (y.mem (f + 2 + (i * m + j))) ∧
        y.mem (f + 2 + (i * m + j)) + 2 ≤ y.mem (y.mem (f + 2 + (i * m + j)) + 1)) ∧
      y.regs (g frontier) ≤ f + alloc m β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g ps) = x.regs (g ps) ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hps hpv hAb hAd hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Monotonicity of `time` in the size. -/
theorem time_mono {m m' β ℓ : ℕ} (h : m ≤ m') : time m β ℓ ≤ time m' β ℓ := by
  unfold time
  gcongr

/-- Monotonicity of `alloc` in the size. -/
theorem alloc_mono {m m' β ℓ : ℕ} (h : m ≤ m') : alloc m β ℓ ≤ alloc m' β ℓ := by
  unfold alloc
  gcongr

/-- With the pivot row `v i = A 0 (i + 1) / A 0 0`, the result is the Schur complement. -/
theorem entry_eq_schurNat (A : ℕ → ℕ → ℚ) (i j : ℕ) :
    entry A (fun i => A 0 (i + 1) / A 0 0) i j = Algorithm.schurNat A i j := by
  unfold entry Algorithm.schurNat
  ring

end SchurW

namespace PivotRowW

/-- Monotonicity of `time` in the length. -/
theorem time_mono {m m' β ℓ : ℕ} (h : m ≤ m') : time m β ℓ ≤ time m' β ℓ := by
  unfold time
  gcongr

/-- Monotonicity of `alloc` in the length. -/
theorem alloc_mono {m m' β ℓ : ℕ} (h : m ≤ m') : alloc m β ℓ ≤ alloc m' β ℓ := by
  unfold alloc
  gcongr

end PivotRowW

/-! ### Symmetric Gaussian elimination -/

namespace LDLW

open RatVec GramRealizeW Algorithm

/-- The matrix of `PivotRowW` (bank register `PivotRowW.ps`). -/
abbrev pPs : Fin 118 := 77
/-- The radix of `PivotRowW` (bank register `PivotRowW.beta`). -/
abbrev pBeta : Fin 118 := 78
/-- The half width of `PivotRowW` (bank register `PivotRowW.half`). -/
abbrev pHalf : Fin 118 := 79
/-- The frontier of `PivotRowW` (bank register `PivotRowW.frontier`). -/
abbrev pFrontier : Fin 118 := 80
/-- The result of `PivotRowW` (bank register `PivotRowW.res`). -/
abbrev pRes : Fin 118 := 81
/-- The matrix of `SchurW` (bank register `SchurW.ps`). -/
abbrev sPs : Fin 118 := 77
/-- The vector of `SchurW` (bank register `SchurW.pv`). -/
abbrev sPv : Fin 118 := 78
/-- The radix of `SchurW` (bank register `SchurW.beta`). -/
abbrev sBeta : Fin 118 := 79
/-- The half width of `SchurW` (bank register `SchurW.half`). -/
abbrev sHalf : Fin 118 := 80
/-- The frontier of `SchurW` (bank register `SchurW.frontier`). -/
abbrev sFrontier : Fin 118 := 81
/-- The result of `SchurW` (bank register `SchurW.res`). -/
abbrev sRes : Fin 118 := 82
/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 118 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 118 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 118 := 2
/-- Address of the matrix `Q` (preserved). -/
abbrev pq : Fin 118 := 96
/-- The radix (preserved). -/
abbrev beta : Fin 118 := 97
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 118 := 98
/-- The frontier. -/
abbrev frontier : Fin 118 := 99
/-- The result `U`: the initial frontier `f`. -/
abbrev resU : Fin 118 := 100
/-- The result `D`: the address `f + 2 + r²`. -/
abbrev resD : Fin 118 := 101
/-- Constant one. -/
abbrev one : Fin 118 := 102
/-- Constant two. -/
abbrev two : Fin 118 := 103
/-- The size `r`. -/
abbrev dim : Fin 118 := 104
/-- The number `r²` of cells of `U`. -/
abbrev nn : Fin 118 := 105
/-- The address `f + 2` of the cells of `U`. -/
abbrev ub : Fin 118 := 106
/-- The address `L` of the rational `0`. -/
abbrev zr : Fin 118 := 107
/-- The address `L + 6` of the rational `1`. -/
abbrev on : Fin 118 := 108
/-- The stage `k`. -/
abbrev stg : Fin 118 := 109
/-- The size `r - k` of the current Schur complement. -/
abbrev sz : Fin 118 := 110
/-- The address of the current Schur complement. -/
abbrev cur : Fin 118 := 111
/-- The address of the pivot row. -/
abbrev pv : Fin 118 := 112
/-- The address of the next Schur complement. -/
abbrev nxt : Fin 118 := 113
/-- The index of the filling loop. -/
abbrev idx : Fin 118 := 114
/-- Scratch. -/
abbrev t : Fin 118 := 115
/-- Scratch. -/
abbrev s : Fin 118 := 116
/-- Scratch. -/
abbrev u : Fin 118 := 117

/-- One cell of `U`: the pointer to the rational `0`. -/
def fill : Code .standard 118 := ram[ t ← ub + idx; *t ← zr; idx ← idx + one ]

/-- The end of a stage: the pointer to `1` in the cell `(k, k)` of `U` (the cell before the copied
pointers), the pointer to `S_k 0 0` in the cell `k` of `D`, and the next stage. -/
def stageTail : Code .standard 118 := ram[
  t ← t - one; *t ← on;
  s ← cur + two; s ← *s; u ← resD + one; u ← u + stg; *u ← s;
  cur ← nxt; stg ← stg + one; sz ← sz - one ]

/-- **Stage `k`**: the pivot row `v` of the current Schur complement `S_k` (`PivotRowW`), the next
Schur complement (`SchurW`), the pointers of `v` copied to the cells `(k, k + 1), …, (k, r - 1)` of
`U` (`ArrayCopy`), and `stageTail`. -/
def stage : Code .standard 118 := ram[
  pPs ← cur; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪PivotRowW.program.rename (natBank (by norm_num))⟫;
  pv ← pRes; frontier ← pFrontier;
  sPs ← cur; sPv ← pv; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SchurW.program.rename (natBank (by norm_num))⟫;
  nxt ← sRes; frontier ← sFrontier;
  t ← stg * dim; t ← t + stg; t ← t + ub; t ← t + one;
  cSrc ← pv + one; cDst ← t; cLen ← sz - one;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  ⟪stageTail⟫ ]

/-- The setup, first part: the headers of `U` (at `f`) and `D` (at `f + 2 + r²`), and the
registers. -/
def setupHead : Code .standard 118 := ram[
  one ← #1; two ← #2; dim ← *pq; nn ← dim * dim;
  resU ← frontier; *resU ← dim; t ← resU + one; *t ← dim;
  ub ← resU + two; resD ← ub + nn; *resD ← dim;
  zr ← resD + one; zr ← zr + dim ]

/-- The setup, second part: the rational `0` at `L` (`[L + 2, L + 4, 0, 0, 1, 1]`). -/
def setupZero : Code .standard 118 := ram[
  t ← zr + two; *zr ← t; s ← #0; *t ← s; t ← t + one; *t ← s;
  t ← t + one; u ← zr + one; *u ← t; *t ← one; t ← t + one; *t ← one ]

/-- The setup, third part: the rational `1` at `L + 6` (`[L + 8, L + 9, 0, 1, 1]`), the frontier
`L + 11` and the index of the filling loop. -/
def setupOne : Code .standard 118 := ram[
  on ← t + one; t ← on + two; *on ← t; *t ← s; t ← t + one; u ← on + one; *u ← t;
  *t ← one; t ← t + one; *t ← one; t ← t + one; frontier ← t; idx ← #0 ]

/-- **Symmetric Gaussian elimination** `ldl Q = (U, D)`: the header and the `r²` cells of `U` at
the frontier `f`, the vector `D` at `f + 2 + r²`, the rationals `0` at `L = f + r² + r + 3` and `1`
at `L + 6`, the cells of `U` pointing to `0`, and the stages `k = 0, …, r - 1`. -/
def program : Code .standard 118 := ram[
  ⟪setupHead⟫; ⟪setupZero⟫; ⟪setupOne⟫;
  while idx < nn do [ ⟪fill⟫ ];
  cur ← pq; stg ← #0; sz ← dim;
  while stg < dim do [ ⟪stage⟫ ] ]

/-- The bound `2 h` on the bits and digits of all intermediate values, `h = ldlHtBound r H`. -/
def ldlBits (r H : ℕ) : ℕ := 2 * ldlHtBound r H

/-- The instruction bound of a stage. -/
def stageTime (r b : ℕ) : ℕ := PivotRowW.time r b b + SchurW.time r b b + 7 * r + 34

/-- The cells allocated by a stage. -/
def stageAlloc (r b : ℕ) : ℕ := PivotRowW.alloc r b b + SchurW.alloc r b b

/-- The instruction bound, for size `r` and entries of height at most `H`. -/
def time (r H : ℕ) : ℕ := r * (stageTime r (ldlBits r H) + 2) + 5 * (r * r) + 45

/-- The cells allocated at the frontier. -/
def alloc (r H : ℕ) : ℕ := r * r + r + 14 + r * stageAlloc r (ldlBits r H)

/-- The address `L = f + r² + r + 3` of the rational `0`; the rational `1` is at `L + 6`. -/
def zAddr (f r : ℕ) : ℕ := f + r * r + r + 3

/-- The value of `zAddr`. -/
theorem zAddr_eq (f r : ℕ) : zAddr f r = f + r * r + r + 3 := rfl

/-- The value pointed to by the cell `(i, j)` of `U` after `k` stages. -/
def uVal {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) (k : ℕ) (i j : Fin r) : ℚ :=
  if (i : ℕ) < k then (ldl Q).1 i j else 0

/-- The cells of the rationals `0` at `L` and `1` at `L + 6`. -/
def ConstCells (m : ℕ → ℕ) (L : ℕ) : Prop :=
  m L = L + 2 ∧ m (L + 1) = L + 4 ∧ m (L + 2) = 0 ∧ m (L + 3) = 0 ∧ m (L + 4) = 1 ∧
    m (L + 5) = 1 ∧ m (L + 6) = L + 8 ∧ m (L + 7) = L + 9 ∧ m (L + 8) = 0 ∧ m (L + 9) = 1 ∧
    m (L + 10) = 1

/-- The constant cells only depend on `[L, L + 11)`. -/
theorem ConstCells.of_eq {m m' : ℕ → ℕ} {L : ℕ} (h : ConstCells m L)
    (hm : ∀ a, L ≤ a → a < L + 11 → m' a = m a) : ConstCells m' L := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h
  exact ⟨by rw [hm _ (by omega) (by omega)]; exact h₀, by rw [hm _ (by omega) (by omega)]; exact h₁,
    by rw [hm _ (by omega) (by omega)]; exact h₂, by rw [hm _ (by omega) (by omega)]; exact h₃,
    by rw [hm _ (by omega) (by omega)]; exact h₄, by rw [hm _ (by omega) (by omega)]; exact h₅,
    by rw [hm _ (by omega) (by omega)]; exact h₆, by rw [hm _ (by omega) (by omega)]; exact h₇,
    by rw [hm _ (by omega) (by omega)]; exact h₈, by rw [hm _ (by omega) (by omega)]; exact h₉,
    by rw [hm _ (by omega) (by omega)]; exact h₁₀⟩

/-- The rational `0` at `L` is framed. -/
theorem framed_zero {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {f L F : ℕ} (h : ConstCells m L)
    (hF : L + 11 ≤ F) : Framed (fun m' => RatAt w m' L 0 F) m f L F := by
  intro m' hm'
  have h' : ConstCells m' L := h.of_eq fun a ha ha' => hm' a (by omega) (Or.inr ha)
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -⟩ := h'
  exact ratAt_zero hw h₀ h₁ h₂ h₃ h₄ h₅ (by omega)

/-- The rational `1` at `L + 6` is framed. -/
theorem framed_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {f L F : ℕ} (h : ConstCells m L)
    (hF : L + 11 ≤ F) : Framed (fun m' => RatAt w m' (L + 6) 1 F) m f L F := by
  intro m' hm'
  have h' : ConstCells m' L := h.of_eq fun a ha ha' => hm' a (by omega) (Or.inr ha)
  obtain ⟨-, -, -, -, -, -, h₆, h₇, h₈, h₉, h₁₀⟩ := h'
  exact ratAt_one hw (by rw [h₆]) (by rw [h₇]) (by rw [show L + 6 + 2 = L + 8 by omega]; exact h₈)
    (by rw [show L + 6 + 3 = L + 9 by omega]; exact h₉)
    (by rw [show L + 6 + 4 = L + 10 by omega]; exact h₁₀) (by omega)

/-- The tables of `U` and `D` after `k` stages, with frontier `F`: every cell of `U` points to its
value (`uVal`), and the first `k` cells of `D` to the pivots, all framed. -/
def Tables (w : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) (f k F : ℕ) (m : ℕ → ℕ) : Prop :=
  (∀ i j : Fin r, Framed (fun m' => RatAt w m' (m (f + 2 + (i * r + j))) (uVal Q k i j) F) m f
    (zAddr f r) F) ∧
  ∀ i : Fin r, (i : ℕ) < k → Framed (fun m' => RatAt w m' (m (f + 2 + r * r + 1 + i))
    ((ldl Q).2 i) F) m f (zAddr f r) F

/-- A framed rational keeps its frame under a change of memory outside the window, with a larger
frontier. -/
theorem framed_ratAt_transfer {w : ℕ} {m₀ m₃ : ℕ → ℕ} {p : ℕ} {q : ℚ} {f L F F₂ : ℕ}
    (h : Framed (fun m' => RatAt w m' p q F) m₀ f L F) (hF : F ≤ F₂)
    (hagree : ∀ a < F, (a < f ∨ L ≤ a) → m₃ a = m₀ a) :
    Framed (fun m' => RatAt w m' p q F₂) m₃ f L F₂ :=
  ((h.of_eq hagree).mono hF).map fun _ hR => hR.mono hF

/-- **The tables after a stage.** The facts on the memory after stage `k` that give the tables
after `k + 1` stages. -/
theorem tables_step {w : ℕ} (hw : 2 ≤ w) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {f k F F₂ c : ℕ} {m₀ m₃ : ℕ → ℕ} (hk : k < r) (hF : zAddr f r + 11 ≤ F) (hF₂ : F ≤ F₂)
    (hT : Tables w Q f k F m₀)
    (hS : Framed (fun m' => MatAt w m' c (natSq (r - k) (schurIter k (natMat Q))) F) m₀ f
      (zAddr f r) F)
    (hreg : c + 2 + (r - k) * (r - k) ≤ f ∨ zAddr f r ≤ c)
    (hC : ConstCells m₃ (zAddr f r))
    (hagree : ∀ a < F, (a < f ∨ zAddr f r ≤ a) → m₃ a = m₀ a)
    (hother : ∀ i j : Fin r, ((i : ℕ) ≠ k ∨ (j : ℕ) < k) →
      m₃ (f + 2 + (i * r + j)) = m₀ (f + 2 + (i * r + j)))
    (hdiag : m₃ (f + 2 + (k * r + k)) = zAddr f r + 6)
    (hrow : ∀ j : ℕ, k < j → j < r → zAddr f r ≤ m₃ (f + 2 + (k * r + j)) ∧
      zAddr f r ≤ m₃ (m₃ (f + 2 + (k * r + j))) ∧ zAddr f r ≤ m₃ (m₃ (f + 2 + (k * r + j)) + 1) ∧
      RatAt w m₃ (m₃ (f + 2 + (k * r + j)))
        (schurIter k (natMat Q) 0 (j - k) / schurIter k (natMat Q) 0 0) F₂)
    (hDk : m₃ (f + 2 + r * r + 1 + k) = m₀ (c + 2))
    (hDo : ∀ i < k, m₃ (f + 2 + r * r + 1 + i) = m₀ (f + 2 + r * r + 1 + i)) :
    Tables w Q f (k + 1) F₂ m₃ := by
  obtain ⟨hU, hD⟩ := hT
  refine ⟨fun i j => ?_, fun i hi => ?_⟩
  · by_cases hcase : (i : ℕ) ≠ k ∨ (j : ℕ) < k
    · have hv : uVal Q (k + 1) i j = uVal Q k i j := by
        unfold uVal
        by_cases hik : (i : ℕ) < k
        · rw [ite_eq_left hik, ite_eq_left (by omega)]
        · rw [ite_eq_right hik]
          by_cases hik' : (i : ℕ) = k
          · rw [ite_eq_left (by omega)]
            exact ldl_fst_eq_zero_of_lt Q (by
              rw [Fin.lt_def]
              rcases hcase with h | h
              · exact absurd hik' h
              · omega)
          · rw [ite_eq_right (by omega)]
      rw [hother i j hcase, hv]
      exact framed_ratAt_transfer (hU i j) hF₂ hagree
    · have hik : (i : ℕ) = k := by omega
      have hjk : k ≤ (j : ℕ) := by omega
      have hcell : f + 2 + (i * r + j) = f + 2 + (k * r + j) := by rw [hik]
      rw [hcell]
      by_cases hjk' : (j : ℕ) = k
      · have hv : uVal Q (k + 1) i j = 1 := by
          unfold uVal
          rw [ite_eq_left (by omega), show j = i from Fin.ext (by omega)]
          exact ldl_fst_diag Q i
        rw [show f + 2 + (k * r + j) = f + 2 + (k * r + k) by rw [hjk'], hdiag, hv]
        exact (framed_one hw hC (by omega)).mono le_rfl
      · obtain ⟨h₁, h₂, h₃, hR⟩ := hrow j (by omega) j.2
        have hv : uVal Q (k + 1) i j =
            schurIter k (natMat Q) 0 (j - k) / schurIter k (natMat Q) 0 0 := by
          unfold uVal
          rw [ite_eq_left (by omega), ldl_fst_eq_schurIter Q (show i < j by rw [Fin.lt_def]; omega),
            hik]
        rw [hv]
        exact framed_ratAt_above hR h₁ h₂ h₃
  · by_cases hik : (i : ℕ) < k
    · rw [hDo i hik]
      exact framed_ratAt_transfer (hD i hik) hF₂ hagree
    · have hik' : (i : ℕ) = k := by omega
      rw [show f + 2 + r * r + 1 + (i : ℕ) = f + 2 + r * r + 1 + k by rw [hik'], hDk,
        ldl_snd_eq_schurIter, hik']
      intro m' hm'
      have hm₀ : ∀ a < F, (a < f ∨ zAddr f r ≤ a) → m' a = m₀ a := fun a ha hr =>
        (hm' a (by omega) hr).trans (hagree a ha hr)
      have hM := hS m' hm₀
      have hMc := hM.1
      have hr' : 0 < r - k := by omega
      have hR := matAt_natSq_entry hM (i := 0) (j := 0) hr' hr'
      rw [show c + 2 + (0 * (r - k) + 0) = c + 2 by ring] at hR
      have hc2 : m' (c + 2) = m₀ (c + 2) := hm₀ (c + 2) (by
        have : 1 ≤ (r - k) * (r - k) := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega) (by
        rcases hreg with h | h
        · left
          have : 1 ≤ (r - k) * (r - k) := Nat.one_le_iff_ne_zero.2 (by positivity)
          omega
        · right; omega)
      rw [hc2] at hR
      exact hR.mono hF₂

/-- **The end of a stage.** -/
theorem stageTail_exec {w : ℕ} (x : Data 118) {d L c pD k F₁ n : ℕ} (ht : x.regs t = d + 1)
    (hone : x.regs one = 1) (hon : x.regs on = L) (hcur : x.regs cur = c)
    (htwo : x.regs two = 2) (hD : x.regs resD = pD) (hstg : x.regs stg = k)
    (hnxt : x.regs nxt = F₁) (hsz : x.regs sz = n + 1) (hf₀ : Fits w d) (hf₁ : Fits w (c + 2))
    (hf₂ : Fits w (pD + 1)) (hf₃ : Fits w (pD + 1 + k)) (hf₄ : Fits w (k + 1)) (hfn : Fits w n)
    (hne : c + 2 ≠ d) :
    ∃ z, ExecWithin w stageTail x z 10 ∧
      z.mem = Function.update (Function.update x.mem d L) (pD + 1 + k) (x.mem (c + 2)) ∧
      z.regs cur = F₁ ∧ z.regs stg = k + 1 ∧ z.regs sz = n ∧
      ∀ q : Fin 118, q ≠ t → q ≠ s → q ≠ u → q ≠ cur → q ≠ stg → q ≠ sz →
        z.regs q = x.regs q := by
  unfold stageTail
  wram_exec [ht, hone, hon, hcur, htwo, hD, hstg, hnxt, hsz]
  refine ⟨?_, by wram_simp, by wram_simp, by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
  · wram_simp

/-- The invariant of the stages after `k` stages, for the initial data `x`, the initial frontier
`f` and the cells `SA` allocated by a stage. -/
def StageInv (w : ℕ) (x : Data 118) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) (f SA k : ℕ)
    (y : Data 118) : Prop :=
  y.regs pq = x.regs pq ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs resU = f ∧ y.regs resD = f + 2 + r * r ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs dim = r ∧ y.regs ub = f + 2 ∧ y.regs zr = zAddr f r ∧ y.regs on = zAddr f r + 6 ∧
    y.regs sz = r - k ∧ k ≤ r ∧
    zAddr f r + 11 ≤ y.regs frontier ∧ y.regs frontier ≤ zAddr f r + 11 + k * SA ∧
    y.mem f = r ∧ y.mem (f + 1) = r ∧ y.mem (f + 2 + r * r) = r ∧
    ConstCells y.mem (zAddr f r) ∧ Tables w Q f k (y.regs frontier) y.mem ∧
    Framed (fun m' => MatAt w m' (y.regs cur) (natSq (r - k) (schurIter k (natMat Q)))
      (y.regs frontier)) y.mem f (zAddr f r) (y.regs frontier) ∧
    (y.regs cur + 2 + (r - k) * (r - k) ≤ f ∨ zAddr f r ≤ y.regs cur) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- Rows of a row-major table: the cells of row `i ≠ k` are outside row `k`. -/
theorem rowMajor_outside {i k r j : ℕ} (hik : i ≠ k) (hj : j < r) :
    i * r + j < k * r ∨ k * r + r ≤ i * r + j := by
  rcases Nat.lt_or_gt_of_ne hik with h | h
  · left
    have := Nat.mul_le_mul_right r (show i + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this
    omega
  · right
    have := Nat.mul_le_mul_right r (show k + 1 ≤ i by omega)
    rw [Nat.succ_mul] at this
    omega

/-- An address outside the window `[f, L)` differs from one inside it. -/
theorem ne_of_window {a b f L : ℕ} (ha : a < f ∨ L ≤ a) (hb₁ : f ≤ b) (hb₂ : b < L) : a ≠ b := by
  omega

/-- An address outside the window `[f, L)` is outside every block inside it. -/
theorem not_mem_of_window {a lo hi f L : ℕ} (ha : a < f ∨ L ≤ a) (h₁ : f ≤ lo) (h₂ : hi ≤ L) :
    ¬(lo ≤ a ∧ a < hi) := by
  omega

/-- The written cells of stage `k`: the cell `d = f + 2 + k r + k` of `(k, k)`, the copied block
`[d + 1, d + 1 + m)` of `(k, k + 1), …, (k, r - 1)` (with `m = r - (k + 1)`), and the cell
`f + 2 + r² + 1 + k` of `D`, all in the window `[f, f + r² + r + 3)`. -/
theorem stage_cells {f r k m : ℕ} (hk : k < r) (hm : r - (k + 1) = m) :
    k * r + k + (f + 2) + 1 + m = f + 2 + (k * r + r) ∧ k * r + r ≤ r * r ∧
    f ≤ k * r + k + (f + 2) ∧ k * r + k + (f + 2) + 1 + m ≤ f + 2 + r * r ∧
    f + 2 + r * r + 1 + k < f + r * r + r + 3 := by
  have hkr : k * r + r ≤ r * r := by
    have := Nat.mul_le_mul_right r (show k + 1 ≤ r by omega)
    rw [Nat.succ_mul] at this
    exact this
  refine ⟨by omega, hkr, by omega, by omega, by omega⟩

/-- A cell `(i, j)` of `U` not written by stage `k` (`i ≠ k` or `j < k`) is none of the written
cells. -/
theorem other_cell {f r k m i j : ℕ} (hi : i < r) (hj : j < r) (hk : k < r)
    (hm : r - (k + 1) = m) (h : i ≠ k ∨ j < k) :
    f + 2 + (i * r + j) ≠ f + 2 + r * r + 1 + k ∧ f + 2 + (i * r + j) ≠ k * r + k + (f + 2) ∧
    ¬(k * r + k + (f + 2) + 1 ≤ f + 2 + (i * r + j) ∧
      f + 2 + (i * r + j) < k * r + k + (f + 2) + 1 + m) ∧
    f + 2 + (i * r + j) < f + 2 + r * r := by
  obtain ⟨h₁, h₂, -, -, -⟩ := stage_cells (f := f) hk hm
  have hij := SchurW.rowMajor_lt hi hj
  by_cases hik : i = k
  · subst hik
    have hjk : j < i := by omega
    omega
  · rcases rowMajor_outside (r := r) (j := j) hik hj with h' | h' <;> omega

/-- A cell `(k, j)`, `j > k`, of `U` is in the copied block. -/
theorem row_cell {f r k m j : ℕ} (hkj : k < j) (hj : j < r) (hm : r - (k + 1) = m) :
    f + 2 + (k * r + j) = k * r + k + (f + 2) + 1 + (j - k - 1) ∧ j - k - 1 < m ∧
    f + 2 + (k * r + j) ≠ f + 2 + r * r + 1 + k ∧ f + 2 + (k * r + j) ≠ k * r + k + (f + 2) := by
  obtain ⟨-, h₂, -, -, -⟩ := stage_cells (f := f) (show k < r by omega) hm
  have : k * r + j < k * r + r := by omega
  refine ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 1000000 in
/-- **One stage.** From the invariant after `k < r` stages, `stage` reaches the invariant after
`k + 1` stages within `stageTime r (ldlBits r H)` instructions. -/
theorem stage_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 118) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hQ : Q.PosDef) {H f : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H) (hfit : Fits w (f + alloc r H))
    (y : Data 118) (hy : StageInv w x Q f (stageAlloc r (ldlBits r H)) (y.regs stg) y)
    (hlt : y.regs stg < r) :
    ∃ z, ExecWithin w stage y z (stageTime r (ldlBits r H)) ∧
      StageInv w x Q f (stageAlloc r (ldlBits r H)) (y.regs stg + 1) z ∧
      z.regs stg = y.regs stg + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs stg = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨g_pq, g_beta, g_half, g_resU, g_resD, g_one, g_two, g_dim, g_ub, g_zr, g_on, g_sz, -,
    hF0, hF, hm0, hm1, hmD, hC, hT, hS, hreg, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hT hS
  rw [hc] at hS hreg
  have hLd : zAddr f r = f + r * r + r + 3 := rfl
  obtain ⟨b, hb⟩ : ∃ b, ldlBits r H = b := ⟨_, rfl⟩
  have hb' : b = 2 * ldlHtBound r H := hb.symm
  rw [hb] at hF ⊢
  obtain ⟨m, hm⟩ : ∃ m, r - (k + 1) = m := ⟨_, rfl⟩
  have hnm : r - k = m + 1 := by omega
  have hSk : MatAt w y.mem c (natSq (m + 1) (schurIter k (natMat Q))) F := by
    rw [← hnm]; exact hS.self
  have hcF : c + 1 + (m + 1) * (m + 1) < F := hSk.1
  have hmsq : 1 ≤ (m + 1) * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  -- the sizes
  have hAb : ∀ i j, ratBits (schurIter k (natMat Q) i j) ≤ b := fun i j =>
    (ratBits_le_two_mul_ht _).trans (by have := ht_schurIter_le hQ hH k i j; omega)
  have hAd : ∀ i j, ratDigits w (schurIter k (natMat Q) i j) ≤ b := fun i j =>
    (ratDigits_le_ratBits hw _).trans (hAb i j)
  have hvb : ∀ i, ratBits (schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0) ≤ b :=
    fun i => (ratBits_le_two_mul_ht _).trans (by
      have := ht_schurIter_pivotRow_le hQ hH k i; omega)
  have hvd : ∀ i, ratDigits w (schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0) ≤
      b := fun i => (ratDigits_le_ratBits hw _).trans (hvb i)
  have hA0 : schurIter k (natMat Q) 0 0 ≠ 0 := (schurIter_natMat_pos hQ hlt).ne'
  -- the costs
  have hPT : PivotRowW.time m b b ≤ PivotRowW.time r b b := PivotRowW.time_mono (by omega)
  have hST : SchurW.time m b b ≤ SchurW.time r b b := SchurW.time_mono (by omega)
  have hPA : PivotRowW.alloc m b b ≤ PivotRowW.alloc r b b := PivotRowW.alloc_mono (by omega)
  have hSA : SchurW.alloc m b b ≤ SchurW.alloc r b b := SchurW.alloc_mono (by omega)
  have hSAd : stageAlloc r b = PivotRowW.alloc r b b + SchurW.alloc r b b := rfl
  have hSTd : stageTime r b = PivotRowW.time r b b + SchurW.time r b b + 7 * r + 34 := rfl
  have hal : alloc r H = r * r + r + 14 + r * stageAlloc r b := by
    unfold alloc; rw [hb]
  have hkSA : (k + 1) * stageAlloc r b ≤ r * stageAlloc r b := Nat.mul_le_mul_right _ hlt
  have hsSA : (k + 1) * stageAlloc r b = k * stageAlloc r b + stageAlloc r b := Nat.succ_mul _ _
  have hcap : zAddr f r + 11 + (k + 1) * stageAlloc r b ≤ f + alloc r H := by
    rw [hal, hLd]
    omega
  have hFk : F + stageAlloc r b ≤ f + alloc r H := by omega
  have hfF : Fits w F := hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨hd1m, hkr, hdf, hcopyD, hpDk⟩ := stage_cells (f := f) hlt hm
  have hpDL : f + 2 + r * r + 1 + k < zAddr f r := by rw [hLd]; exact hpDk
  have hdL : k * r + k + (f + 2) < zAddr f r := by rw [hLd]; omega
  have hcopyL : k * r + k + (f + 2) + 1 + m ≤ zAddr f r := by rw [hLd]; omega
  have hLF : zAddr f r ≤ F := by omega
  have hdisj : k * r + k + (f + 2) + 1 + m ≤ F + 1 := by omega
  have hPAm : m + 1 ≤ PivotRowW.alloc m b b := by unfold PivotRowW.alloc; omega
  have hfs : Fits w (F + 1 + m) := hfit.of_le (by omega)
  have hfd : Fits w (k * r + k + (f + 2) + 1 + m) := hfit.of_le (by omega)
  have hf_d : Fits w (k * r + k + (f + 2)) := hfit.of_le (by omega)
  have hc2F : c + 2 < F := by omega
  have hf_c2 : Fits w (c + 2) := hfit.of_le (by omega)
  have hf_pD1 : Fits w (f + 2 + r * r + 1) := hfit.of_le (by omega)
  have hf_pD1k : Fits w (f + 2 + r * r + 1 + k) := hfit.of_le (by omega)
  have hf_k1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hc2w : c + 2 < f ∨ zAddr f r ≤ c + 2 := by
    rw [hnm] at hreg
    rcases hreg with h | h
    · left; omega
    · right; omega
  have hne : c + 2 ≠ k * r + k + (f + 2) := ne_of_window hc2w hdf hdL
  unfold stage
  wram_exec [hc, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the pivot row of `S_k` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs pPs = c := by subst hx₁; wram_simp
  have e₂ : x₁.regs pBeta = radix w := by subst hx₁; wram_simp
  have e₃ : x₁.regs pHalf = w / 2 := by subst hx₁; wram_simp
  have e₄ : x₁.regs pFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 118, 96 ≤ r'.val → x₁.regs r' = y.regs r' := by
    intro r' hr'
    have n₁ : r' ≠ pPs := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ pBeta := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ pHalf := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ pFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (PivotRowW.exec hw (x₁.comap (natBank (k := 90) (n := 118) (by norm_num)))
    (A := schurIter k (natMat Q)) (m := m) (f := F) (β := b) (ℓ := b) e₂ e₃ e₄
    (by show MatAt w x₁.mem (x₁.regs pPs) _ F; rw [e₁, em₁]; exact hSk) hA0
    (fun j _ => hAb 0 j) (fun j _ => hAd 0 j) (hfit.of_le (by
      have : PivotRowW.alloc m b b ≤ stageAlloc r b := by omega
      omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, hab₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs pRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs pFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem F
      (fun j : Fin m => schurIter k (natMat Q) 0 (j + 1) / schurIter k (natMat Q) 0 0) F₁ :=
    hF₁ ▸ hV₁
  have hhi₁' : F₁ ≤ F + PivotRowW.alloc m b b := hF₁ ▸ hhi₁
  have hFF₁ : F + m < F₁ := hV₁'.1
  have k₁ : ∀ r' : Fin 118, 96 ≤ r'.val → y₁.regs r' = y.regs r' :=
    fun r' hr' => by rw [hout₁ r' (natBank_ne _ (by omega)), g₁ r' hr']
  have y₁cur : y₁.regs cur = c := by rw [k₁ cur (by decide), hc]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), g_beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), g_half]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hF₁k : F₁ + SchurW.alloc m b b ≤ F + stageAlloc r b := by omega
  have hfF₁ : Fits w F₁ := hfit.of_le (by omega)
  wram_exec [hres₁', hF₁, y₁cur, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- the next Schur complement at `F₁`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs sPs = c := by subst hx₂; wram_simp
  have f₂ : x₂.regs sPv = F := by subst hx₂; wram_simp
  have f₃ : x₂.regs sBeta = radix w := by subst hx₂; wram_simp
  have f₄ : x₂.regs sHalf = w / 2 := by subst hx₂; wram_simp
  have f₅ : x₂.regs sFrontier = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ r' : Fin 118, 96 ≤ r'.val → r' ≠ pv → r' ≠ frontier →
      x₂.regs r' = y₁.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ sPs := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ sPv := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ sBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ sHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ sFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₂; wram_simp
  have x₂pv : x₂.regs pv = F := by subst hx₂; wram_simp
  have hSk₂ : MatAt w x₂.mem c (natSq (m + 1) (schurIter k (natMat Q))) F₁ := by
    rw [em₂]; exact matAt_mono (hSk.mono_mem hm₁) (by omega)
  wram_call (SchurW.exec hw (x₂.comap (natBank (k := 96) (n := 118) (by norm_num)))
    (A := schurIter k (natMat Q))
    (v := fun i => schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0)
    (m := m) (f := F₁) (β := b) (ℓ := b) f₃ f₄ f₅
    (by show MatAt w x₂.mem (x₂.regs sPs) _ F₁; rw [f₁]; exact hSk₂)
    (by show VecAt w x₂.mem (x₂.regs sPv) _ F₁; rw [f₂, em₂]; exact hV₁')
    (fun i j _ _ => hAb i j) (fun i j _ _ => hAd i j) (fun i _ => hvb i) (fun i _ => hvd i)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hM₂, hab₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs sRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs sFrontier = F' := ⟨_, rfl⟩
  have hM₂' : MatAt w y₂.mem F₁ (natSq m (SchurW.entry (schurIter k (natMat Q))
      (fun i => schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0))) F₂ := hF₂ ▸ hM₂
  have hhi₂' : F₂ ≤ F₁ + SchurW.alloc m b b := hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ + 1 + m * m < F₂ := hM₂'.1
  have hF₂lo : zAddr f r + 11 ≤ F₂ := by clear * - hF0 hFF₁ hF₁F₂; omega
  have hF₂le : F₂ ≤ zAddr f r + 11 + (k + 1) * stageAlloc r b := by
    clear * - hhi₂' hF₁k hF hsSA; omega
  have k₂ : ∀ r' : Fin 118, 96 ≤ r'.val → r' ≠ pv → r' ≠ frontier → y₂.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₂ r' (natBank_ne _ (by omega)), g₂ r' hr' h₁ h₂, k₁ r' hr']
  have y₂pv : y₂.regs pv = F := by rw [hout₂ pv (natBank_ne _ (by decide)), x₂pv]
  have y₂stg : y₂.regs stg = k := by rw [k₂ stg (by decide) (by decide) (by decide), hk]
  have y₂dim : y₂.regs dim = r := by rw [k₂ dim (by decide) (by decide) (by decide), g_dim]
  have y₂ub : y₂.regs ub = f + 2 := by rw [k₂ ub (by decide) (by decide) (by decide), g_ub]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have y₂sz : y₂.regs sz = m + 1 := by
    rw [k₂ sz (by decide) (by decide) (by decide), g_sz, hnm]
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hkr : k * r + r ≤ r * r := by
    have := Nat.mul_le_mul_right r (show k + 1 ≤ r by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hfa₁ : Fits w (k * r) := hfit.of_le (by omega)
  have hfa₂ : Fits w (k * r + k) := hfit.of_le (by omega)
  have hfa₃ : Fits w (k * r + k + (f + 2)) := hfit.of_le (by omega)
  have hfa₄ : Fits w (k * r + k + (f + 2) + 1) := hfit.of_le (by omega)
  have hfa₅ : Fits w (F + 1) := hfit.of_le (by omega)
  have hfm : Fits w m := hfit.of_le (by omega)
  wram_exec [hres₂', hF₂, y₂stg, y₂dim, y₂ub, y₂one, y₂pv, y₂sz]
  refine WP.name fun x₃ hx₃ => ?_
  -- the copy of the pointers of the pivot row into the cells `(k, k + 1), …` of `U`
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (natBank (by norm_num : 7 ≤ 118) ArrayCopy.src) = F + 1 := by
    show x₃.regs cSrc = F + 1
    subst hx₃; wram_simp
  have c₂ : x₃.regs (natBank (by norm_num : 7 ≤ 118) ArrayCopy.dst) =
      k * r + k + (f + 2) + 1 := by
    show x₃.regs cDst = _
    subst hx₃; wram_simp
  have c₃ : x₃.regs (natBank (by norm_num : 7 ≤ 118) ArrayCopy.len) = m := by
    show x₃.regs cLen = m
    subst hx₃; wram_simp
  have g₃ : ∀ r' : Fin 118, 96 ≤ r'.val → r' ≠ nxt → r' ≠ frontier → r' ≠ t →
      x₃.regs r' = y₂.regs r' := by
    intro r' hr' h₁ h₂ h₃
    have n₁ : r' ≠ cSrc := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ cDst := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ cLen := fin_ne_of_lt hr' (by decide)
    subst hx₃; wram_simp
  have x₃t : x₃.regs t = k * r + k + (f + 2) + 1 := by subst hx₃; wram_simp
  have x₃nxt : x₃.regs nxt = F₁ := by subst hx₃; wram_simp
  have x₃fr : x₃.regs frontier = F₂ := by subst hx₃; wram_simp
  wram_call (Proj.copy_exec (by norm_num : 7 ≤ 118) x₃ c₁ c₂ c₃ h1 hfs hfd hdisj) with y₃
    ⟨hm₃, hr₃⟩
  -- the end of the stage
  have k₃ : ∀ r' : Fin 118, 96 ≤ r'.val → r' ≠ nxt → r' ≠ frontier → r' ≠ t → r' ≠ pv →
      y₃.regs r' = y.regs r' := fun r' hr' h₁ h₂ h₃ h₄ => by
    rw [hr₃ r' (by omega), g₃ r' hr' h₁ h₂ h₃, k₂ r' hr' h₄ h₂]
  have y₃t : y₃.regs t = k * r + k + (f + 2) + 1 := by rw [hr₃ t (by decide), x₃t]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have y₃on : y₃.regs on = zAddr f r + 6 := by
    rw [k₃ on (by decide) (by decide) (by decide) (by decide) (by decide), g_on]
  have y₃cur : y₃.regs cur = c := by
    rw [k₃ cur (by decide) (by decide) (by decide) (by decide) (by decide), hc]
  have y₃two : y₃.regs two = 2 := by
    rw [k₃ two (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  have y₃resD : y₃.regs resD = f + 2 + r * r := by
    rw [k₃ resD (by decide) (by decide) (by decide) (by decide) (by decide), g_resD]
  have y₃stg : y₃.regs stg = k := by
    rw [k₃ stg (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have y₃nxt : y₃.regs nxt = F₁ := by rw [hr₃ nxt (by decide), x₃nxt]
  have y₃sz : y₃.regs sz = m + 1 := by
    rw [k₃ sz (by decide) (by decide) (by decide) (by decide) (by decide), g_sz, hnm]
  wram_call (stageTail_exec y₃ (d := k * r + k + (f + 2)) (L := zAddr f r + 6) (c := c)
    (pD := f + 2 + r * r) (k := k) (F₁ := F₁) (n := m) y₃t y₃one y₃on y₃cur y₃two y₃resD y₃stg
    y₃nxt y₃sz hf_d hf_c2 hf_pD1 hf_pD1k hf_k1 hfm hne) with z
      ⟨hzmem, hzcur, hzstg, hzsz, hzregs⟩
  -- the memory after the stage
  have hzread : ∀ a, a ≠ f + 2 + r * r + 1 + k → a ≠ k * r + k + (f + 2) →
      ¬(k * r + k + (f + 2) + 1 ≤ a ∧ a < k * r + k + (f + 2) + 1 + m) → z.mem a = y₂.mem a := by
    intro a h₁ h₂ h₃
    rw [hzmem, Function.update_of_ne h₁, Function.update_of_ne h₂, hm₃,
      ArrayCopy.copyPrefix_outside h₃, em₃]
  have hFF₁' : F ≤ F₁ := by omega
  have hy₂y : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hm₂ a (lt_of_lt_of_le ha hFF₁'), hm₁ a ha]
  have hzout : ∀ a, (a < f ∨ zAddr f r ≤ a) → z.mem a = y₂.mem a := fun a hr =>
    hzread a (ne_of_window hr (by omega) hpDL) (ne_of_window hr hdf hdL)
      (not_mem_of_window hr (by omega) hcopyL)
  have hagree : ∀ a < F, (a < f ∨ zAddr f r ≤ a) → z.mem a = y.mem a := fun a ha hr => by
    rw [hzout a hr, hy₂y a ha]
  have hc2 : y₃.mem (c + 2) = y.mem (c + 2) := by
    rw [hm₃, ArrayCopy.copyPrefix_outside (not_mem_of_window hc2w (by omega) hcopyL), em₃,
      hy₂y _ hc2F]
  have hz : ∀ r' : Fin 118, 96 ≤ r'.val → r' ≠ nxt → r' ≠ frontier → r' ≠ t → r' ≠ pv →
      r' ≠ s → r' ≠ u → r' ≠ cur → r' ≠ stg → r' ≠ sz → z.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by
      rw [hzregs r' h₃ h₅ h₆ h₇ h₈ h₉, k₃ r' hr' h₁ h₂ h₃ h₄]
  have hzfr : z.regs frontier = F₂ := by
    rw [hzregs frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hr₃ frontier (by decide), x₃fr]
  have hCz : ConstCells z.mem (zAddr f r) :=
    hC.of_eq fun a ha ha' => hagree a (lt_of_lt_of_le ha' hF0) (Or.inr ha)
  refine ⟨by omega, ?_, hzstg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, hCz, ?_,
    ?_, ?_, ?_⟩
  · rw [hz pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_pq]
  · rw [hz beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hz half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_half]
  · rw [hz resU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_resU]
  · rw [hz resD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_resD]
  · rw [hz one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hz two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hz dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [hz ub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_ub]
  · rw [hz zr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_zr]
  · rw [hz on (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_on]
  · rw [hzsz, hm]
  · rw [hzfr]; exact hF₂lo
  · rw [hzfr]; exact hF₂le
  · rw [hzread f (by clear * -; omega) (by clear * -; omega) (by clear * -; omega),
      hy₂y f (by clear * - hLF hLd; omega)]
    exact hm0
  · rw [hzread (f + 1) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega),
      hy₂y (f + 1) (by clear * - hLF hLd; omega)]
    exact hm1
  · rw [hzread (f + 2 + r * r) (by clear * -; omega) (by clear * - hkr hlt; omega)
      (by clear * - hcopyD; omega), hy₂y (f + 2 + r * r) (by clear * - hLF hLd; omega)]
    exact hmD
  · rw [hzfr]
    refine tables_step hw hlt hF0 (by clear * - hFF₁ hF₁F₂; omega) hT hS hreg hCz hagree
      (fun i j h => ?_) ?_ (fun j hkj hj => ?_) ?_ (fun i hi => ?_)
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := other_cell (f := f) i.2 j.2 hlt hm h
      rw [hzread _ h₁ h₂ h₃, hy₂y _ (by clear * - h₄ hLF hLd; omega)]
    · rw [show f + 2 + (k * r + k) = k * r + k + (f + 2) by ring, hzmem,
        Function.update_of_ne (ne_of_lt (by clear * - hkr hlt; omega)), Function.update_self]
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := row_cell (f := f) hkj hj hm
      have hcell : z.mem (f + 2 + (k * r + j)) = y₁.mem (F + 1 + (j - k - 1)) := by
        rw [hzmem, Function.update_of_ne e₃, Function.update_of_ne e₄, e₁, hm₃,
          ArrayCopy.copyPrefix_read e₂, em₃, hm₂ _ (by clear * - e₂ hFF₁; omega)]
      obtain ⟨a₁, a₂, a₃⟩ := hab₁ ⟨j - k - 1, e₂⟩
      have hR := hV₁'.2.2 ⟨j - k - 1, e₂⟩
      simp only at a₁ a₂ a₃ hR
      have hRF := hR.1
      have hzp : ∀ a, F ≤ a → a < F₁ → z.mem a = y₁.mem a := fun a ha ha' => by
        rw [hzout a (Or.inr (le_trans hLF ha)), hm₂ a ha']
      have hRz := (Proj.ratAt_of_eq_above hR (by clear * - a₁; omega) (by clear * - a₁ a₂; omega)
        (by clear * - a₁ a₃; omega) hzp).mono (show F₁ ≤ F₂ by clear * - hF₁F₂; omega)
      have hv : schurIter k (natMat Q) 0 (j - k) = schurIter k (natMat Q) 0 (j - k - 1 + 1) := by
        rw [show j - k - 1 + 1 = j - k by clear * - hkj; omega]
      rw [hv, hcell]
      refine ⟨by clear * - a₁ hLF; omega, ?_, ?_, hRz⟩
      · rw [hzp _ (by clear * - a₁; omega) (by clear * - hRF; omega)]
        clear * - a₁ a₂ hLF; omega
      · rw [hzp _ (by clear * - a₁; omega) (by clear * - hRF; omega)]
        clear * - a₁ a₃ hLF; omega
    · rw [hzmem, Function.update_self, hc2]
    · rw [hzread _ (by clear * - hi; omega) (by clear * - hkr hlt; omega)
        (by clear * - hcopyD; omega), hy₂y _ (by clear * - hi hlt hLF hLd; omega)]
  · rw [hzcur, hzfr, hm]
    have hent : ∀ (i j : Fin m), zAddr f r ≤ y₂.mem (F₁ + 2 + (i * m + j)) ∧
        zAddr f r ≤ y₂.mem (y₂.mem (F₁ + 2 + (i * m + j))) ∧
        zAddr f r ≤ y₂.mem (y₂.mem (F₁ + 2 + (i * m + j)) + 1) := fun i j => by
      obtain ⟨h₁, h₂, h₃⟩ := hab₂ i j i.2 j.2
      refine ⟨by clear * - h₁ hLF hFF₁; omega, by clear * - h₁ h₂ hLF hFF₁; omega,
        by clear * - h₁ h₃ hLF hFF₁; omega⟩
    have hFr := framed_matAt_above (f := f) hM₂' (by clear * - hLF hFF₁; omega) hent
    have hconv : natSq m (SchurW.entry (schurIter k (natMat Q))
        (fun i => schurIter k (natMat Q) 0 (i + 1) / schurIter k (natMat Q) 0 0)) =
        natSq m (schurIter (k + 1) (natMat Q)) :=
      natSq_congr fun i j _ _ => by rw [SchurW.entry_eq_schurNat, schurIter_succ']
    rw [hconv] at hFr
    exact hFr.of_eq fun a _ hr => hzout a hr
  · right
    rw [hzcur]
    clear * - hLF hFF₁
    omega
  · intro a ha
    rw [hagree a (by clear * - ha hLF hLd; omega) (Or.inl ha), hmem a ha]

/-- **The setup, first part.** -/
theorem setupHead_exec {w : ℕ} (x : Data 118) {pQ r f : ℕ} (hpq : x.regs pq = pQ)
    (hn : x.mem pQ = r) (hf : x.regs frontier = f) (h1 : Fits w 1) (h2 : Fits w 2)
    (hfit : Fits w (f + r * r + r + 3)) :
    ∃ y, ExecWithin w setupHead x y 13 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs dim = r ∧
      y.regs nn = r * r ∧ y.regs resU = f ∧ y.regs ub = f + 2 ∧ y.regs resD = f + 2 + r * r ∧
      y.regs zr = zAddr f r ∧
      y.mem = Function.update (Function.update (Function.update x.mem f r) (f + 1) r)
        (f + 2 + r * r) r ∧
      ∀ q : Fin 118, 96 ≤ q.val → q ≠ one → q ≠ two → q ≠ dim → q ≠ nn → q ≠ resU → q ≠ t →
        q ≠ ub → q ≠ resD → q ≠ zr → y.regs q = x.regs q := by
  have hfr : Fits w r := hfit.of_le (by nlinarith)
  have hfrr : Fits w (r * r) := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by nlinarith)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by nlinarith)
  have hf₃ : Fits w (f + 2 + r * r) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + r * r + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + r * r + 1 + r) := hfit.of_le (by omega)
  unfold setupHead
  wram_exec [hpq, hn, hf]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp; rw [zAddr_eq]; omega, ?_, fun q _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
  · wram_simp

/-- **The setup, second part.** -/
theorem setupZero_exec {w : ℕ} (x : Data 118) {L : ℕ} (hzr : x.regs zr = L)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hfit : Fits w (L + 6)) :
    ∃ y, ExecWithin w setupZero x y 12 ∧ y.regs t = L + 5 ∧ y.regs s = 0 ∧
      y.mem L = L + 2 ∧ y.mem (L + 1) = L + 4 ∧ y.mem (L + 2) = 0 ∧ y.mem (L + 3) = 0 ∧
      y.mem (L + 4) = 1 ∧ y.mem (L + 5) = 1 ∧ (∀ a, (a < L ∨ L + 6 ≤ a) → y.mem a = x.mem a) ∧
      ∀ q : Fin 118, q ≠ t → q ≠ s → q ≠ u → y.regs q = x.regs q := by
  have h₁ : Fits w (L + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (L + 2) := hfit.of_le (by omega)
  have h₃ : Fits w (L + 2 + 1) := hfit.of_le (by omega)
  have h₄ : Fits w (L + 2 + 1 + 1) := hfit.of_le (by omega)
  have h₅ : Fits w (L + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold setupZero
  wram_exec [hzr, hone, htwo]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, fun a ha => ?_, fun q h₁ h₂ h₃ => ?_⟩
  · wram_simp
  · wram_simp

/-- **The setup, third part.** -/
theorem setupOne_exec {w : ℕ} (x : Data 118) {L : ℕ} (ht : x.regs t = L + 5)
    (hs : x.regs s = 0) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hfit : Fits w (L + 11)) :
    ∃ y, ExecWithin w setupOne x y 13 ∧ y.regs on = L + 6 ∧ y.regs frontier = L + 11 ∧
      y.regs idx = 0 ∧
      y.mem (L + 6) = L + 8 ∧ y.mem (L + 7) = L + 9 ∧ y.mem (L + 8) = 0 ∧ y.mem (L + 9) = 1 ∧
      y.mem (L + 10) = 1 ∧ (∀ a, (a < L + 6 ∨ L + 11 ≤ a) → y.mem a = x.mem a) ∧
      ∀ q : Fin 118, q ≠ on → q ≠ t → q ≠ u → q ≠ frontier → q ≠ idx →
        y.regs q = x.regs q := by
  have h₁ : Fits w (L + 5 + 1) := hfit.of_le (by omega)
  have h₂ : Fits w (L + 5 + 1 + 2) := hfit.of_le (by omega)
  have h₃ : Fits w (L + 5 + 1 + 2 + 1) := hfit.of_le (by omega)
  have h₄ : Fits w (L + 5 + 1 + 1) := hfit.of_le (by omega)
  have h₅ : Fits w (L + 5 + 1 + 2 + 1 + 1) := hfit.of_le (by omega)
  have h₆ : Fits w (L + 5 + 1 + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have h₇ : Fits w 0 := hfit.of_le (by omega)
  unfold setupOne
  wram_exec [ht, hs, hone, htwo]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, fun a ha => ?_, fun q h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
  · wram_simp

/-- The invariant of the filling loop after `j` rounds, from the data `y₀` at its start: the
registers other than `t` and `idx`, the cells `d + i` (`i < j`) pointing to `Z`, and the other
cells. -/
def FillInv (y₀ : Data 118) (d Z j : ℕ) (y : Data 118) : Prop :=
  (∀ q : Fin 118, q ≠ t → q ≠ idx → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (d + i) = Z) ∧ (∀ a, ¬(d ≤ a ∧ a < d + j) → y.mem a = y₀.mem a)

/-- **One cell of `U`.** -/
theorem fill_exec {w : ℕ} (y₀ : Data 118) {d Z N : ℕ} (hub : y₀.regs ub = d)
    (hzr : y₀.regs zr = Z) (hone : y₀.regs one = 1) (hfit : Fits w (d + N)) (y : Data 118)
    (hy : FillInv y₀ d Z (y.regs idx) y) (hlt : y.regs idx < N) :
    ∃ z, ExecWithin w fill y z 3 ∧ FillInv y₀ d Z (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_ub : y.regs ub = d := by rw [hregs ub (by decide) (by decide), hub]
  have r_zr : y.regs zr = Z := by rw [hregs zr (by decide) (by decide), hzr]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (d + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => Z) hpre hrest rfl
  unfold fill
  wram_exec [r_ub, hj, r_zr, r_one]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-- `natSq r (natMat Q) = Q`. -/
theorem natSq_natMat {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) : natSq r (natMat Q) = Q := by
  ext i j
  exact natMat_fin Q i j

/-- **Symmetric Gaussian elimination** `ldl Q = (U, D)`. For `w ≥ 2`, a positive definite
`Q : Matrix (Fin r) (Fin r) ℚ` at `pq` below the frontier `f` (`MatAt`) with entries of height at
most `H`, the radix in `beta`, the half width `w / 2` in `half`, and the largest address
`f + alloc r H` fitting a word, the program writes `U = (ldl Q).1` at `f` (`MatAt`, `resU = f`) and
`D = (ldl Q).2` at `f + 2 + r²` (`VecAt`, in `resD`), advances the frontier past them, at most to
`f + alloc r H`, within `time r H` instructions. Memory below `f`, the radix, `half` and `pq` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 118) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hQ : Q.PosDef) {H f : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpq : MatAt w x.mem (x.regs pq) Q f) (hfit : Fits w (f + alloc r H)) :
    ∃ y, ExecWithin w program x y (time r H) ∧
      y.regs resU = f ∧ MatAt w y.mem f (ldl Q).1 (y.regs frontier) ∧
      y.regs resD = f + 2 + r * r ∧ VecAt w y.mem (f + 2 + r * r) (ldl Q).2 (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc r H ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pq = x.regs pq := by
  obtain ⟨pQ, hpQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  have hpq' := hpq
  rw [hpQ] at hpq'
  obtain ⟨hpn, hn, -⟩ := hpq'
  have hal : alloc r H = r * r + r + 14 + r * stageAlloc r (ldlBits r H) := rfl
  have hLd := zAddr_eq f r
  have h1 : Fits w 1 := fits_one (by clear * - hw; omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hcap : f + r * r + r + 14 ≤ f + alloc r H := by rw [hal]; clear * -; omega
  have hLf : zAddr f r + 11 ≤ f + alloc r H := by rw [hLd]; clear * - hcap; omega
  have hpqQ : MatAt w x.mem pQ Q f := hpQ ▸ hpq
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (setupHead_exec x hpQ hn hf h1 h2 (hfit.of_le (by clear * - hcap; omega))) with x₁
    ⟨a_one, a_two, a_dim, a_nn, a_resU, a_ub, a_resD, a_zr, a_mem, a_regs⟩
  refine WP.seq ?_
  wram_call (setupZero_exec x₁ a_zr a_one a_two (hfit.of_le (by clear * - hLf; omega))) with x₂
    ⟨b_t, b_s, b₀, b₁, b₂, b₃, b₄, b₅, b_mem, b_regs⟩
  refine WP.seq ?_
  wram_call (setupOne_exec x₂ (L := zAddr f r) b_t b_s
    (by rw [b_regs one (by decide) (by decide) (by decide), a_one])
    (by rw [b_regs two (by decide) (by decide) (by decide), a_two]) (hfit.of_le hLf)) with x₀
    ⟨c_on, c_fr, e_idx, c₆, c₇, c₈, c₉, c₁₀, c_mem, c_regs⟩
  -- the data at the start of the filling loop
  have hreg : ∀ q : Fin 118, 96 ≤ q.val → q ≠ one → q ≠ two → q ≠ dim → q ≠ nn → q ≠ resU →
      q ≠ t → q ≠ ub → q ≠ resD → q ≠ zr → q ≠ s → q ≠ u → q ≠ on → q ≠ frontier → q ≠ idx →
      x₀.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ => by
    rw [c_regs q h₁₂ h₆ h₁₁ h₁₃ h₁₄, b_regs q h₆ h₁₀ h₁₁, a_regs q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉]
  have hcb : ∀ q : Fin 118, q ≠ on → q ≠ t → q ≠ u → q ≠ frontier → q ≠ idx → q ≠ s →
      x₀.regs q = x₁.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [c_regs q h₁ h₂ h₃ h₄ h₅, b_regs q h₂ h₆ h₃]
  have e_ub : x₀.regs ub = f + 2 := by
    rw [hcb ub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_ub]
  have e_zr : x₀.regs zr = zAddr f r := by
    rw [hcb zr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_zr]
  have e_one : x₀.regs one = 1 := by
    rw [hcb one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_one]
  have e_nn : x₀.regs nn = r * r := by
    rw [hcb nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_nn]
  have e_resU : x₀.regs resU = f := by
    rw [hcb resU (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_resU]
  have e_resD : x₀.regs resD = f + 2 + r * r := by
    rw [hcb resD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_resD]
  have e_two : x₀.regs two = 2 := by
    rw [hcb two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_two]
  have e_dim : x₀.regs dim = r := by
    rw [hcb dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a_dim]
  have e_pq : x₀.regs pq = pQ := by
    rw [hreg pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpQ]
  have e_beta : x₀.regs beta = radix w := by
    rw [hreg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hbeta]
  have e_half : x₀.regs half = w / 2 := by
    rw [hreg half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hhalf]
  have hfL : f + 2 + r * r < zAddr f r := by clear * - hLd; omega
  have hmA : ∀ a, a < zAddr f r → x₀.mem a = x₁.mem a := fun a ha => by
    rw [c_mem a (Or.inl (by clear * - ha; omega)), b_mem a (Or.inl ha)]
  have hx₁m : ∀ a, a ≠ f → a ≠ f + 1 → a ≠ f + 2 + r * r → x₁.mem a = x.mem a :=
    fun a h₁ h₂ h₃ => by
      rw [a_mem, Function.update_of_ne h₃, Function.update_of_ne h₂, Function.update_of_ne h₁]
  have n₁ : f ≠ f + 2 + r * r := by clear * -; omega
  have n₂ : f ≠ f + 1 := by clear * -; omega
  have n₃ : f + 1 ≠ f + 2 + r * r := by clear * -; omega
  have c_f : x₀.mem f = r := by
    rw [hmA f (by clear * - hfL; omega), a_mem, Function.update_of_ne n₁,
      Function.update_of_ne n₂, Function.update_self]
  have c_f1 : x₀.mem (f + 1) = r := by
    rw [hmA (f + 1) (by clear * - hfL; omega), a_mem, Function.update_of_ne n₃,
      Function.update_self]
  have c_pD : x₀.mem (f + 2 + r * r) = r := by
    rw [hmA (f + 2 + r * r) hfL, a_mem, Function.update_self]
  have c_C : ConstCells x₀.mem (zAddr f r) := by
    have hZ : ∀ a, zAddr f r ≤ a → a < zAddr f r + 6 → x₀.mem a = x₂.mem a := fun a _ ha' =>
      c_mem a (Or.inl ha')
    have l₁ : zAddr f r + 1 < zAddr f r + 6 := by clear * -; omega
    have l₂ : zAddr f r + 2 < zAddr f r + 6 := by clear * -; omega
    have l₃ : zAddr f r + 3 < zAddr f r + 6 := by clear * -; omega
    have l₄ : zAddr f r + 4 < zAddr f r + 6 := by clear * -; omega
    have l₅ : zAddr f r + 5 < zAddr f r + 6 := by clear * -; omega
    refine ⟨by rw [hZ _ le_rfl (by clear * -; omega)]; exact b₀,
      by rw [hZ _ (Nat.le_add_right _ _) l₁]; exact b₁,
      by rw [hZ _ (Nat.le_add_right _ _) l₂]; exact b₂,
      by rw [hZ _ (Nat.le_add_right _ _) l₃]; exact b₃,
      by rw [hZ _ (Nat.le_add_right _ _) l₄]; exact b₄,
      by rw [hZ _ (Nat.le_add_right _ _) l₅]; exact b₅, c₆, c₇, c₈, c₉, c₁₀⟩
  have cm : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by
    rw [hmA a (by clear * - ha hfL; omega), hx₁m a (by clear * - ha; omega)
      (by clear * - ha; omega) (by clear * - ha; omega)]
  -- the filling loop
  obtain ⟨y₁, hrun₁, ⟨hregs₁, hpre₁, hrest₁⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := nn) (N := r * r) (T := 3) (body := fill) (FillInv x₀ (f + 2) (zAddr f r))
    (fun y hy => by rw [hy.1 nn (by decide) (by decide), e_nn])
    (fill_exec x₀ e_ub e_zr e_one (hfit.of_le (by clear * - hcap; omega)))
    (by rw [e_idx]; exact Nat.zero_le _)
    ⟨fun _ _ _ => rfl, fun i hi => by rw [e_idx] at hi; exact absurd hi (Nat.not_lt_zero _),
      fun a _ => rfl⟩
  rw [e_idx, Nat.sub_zero] at hrun₁
  refine WP.seq (WP.of_execWithin hrun₁ ?_)
  have y₁pq : y₁.regs pq = pQ := by rw [hregs₁ pq (by decide) (by decide), e_pq]
  have y₁dim : y₁.regs dim = r := by rw [hregs₁ dim (by decide) (by decide), e_dim]
  wram_exec [y₁pq, y₁dim]
  refine WP.name fun x₃ hx₃ => ?_
  have hx₃stg : x₃.regs stg = 0 := by subst hx₃; wram_simp
  have hx₃mem : x₃.mem = y₁.mem := by subst hx₃; rfl
  have hx₃r : ∀ q : Fin 118, q ≠ cur → q ≠ stg → q ≠ sz → q ≠ t → q ≠ idx →
      x₃.regs q = x₀.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅
    rw [← hregs₁ q h₄ h₅]
    subst hx₃; wram_simp
  have hx₃cur : x₃.regs cur = pQ := by subst hx₃; wram_simp
  have hx₃sz : x₃.regs sz = r := by subst hx₃; wram_simp
  have hx₃fr : x₃.regs frontier = zAddr f r + 11 := by
    rw [hx₃r frontier (by decide) (by decide) (by decide) (by decide) (by decide), c_fr]
  have hm₃ : ∀ a, (a < f + 2 ∨ f + 2 + r * r ≤ a) → x₃.mem a = x₀.mem a := fun a ha => by
    rw [hx₃mem, hrest₁ a (by clear * - ha; omega)]
  have hC₃ : ConstCells x₃.mem (zAddr f r) :=
    c_C.of_eq fun a ha _ => hm₃ a (Or.inr (by clear * - ha hfL; omega))
  have hx₃P : StageInv w x Q f (stageAlloc r (ldlBits r H)) (x₃.regs stg) x₃ := by
    rw [hx₃stg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hx₃sz]; rfl, Nat.zero_le _,
      by rw [hx₃fr], by rw [hx₃fr, Nat.zero_mul, Nat.add_zero], ?_, ?_, ?_, hC₃,
      ⟨fun i j => ?_, fun i hi => ?_⟩, ?_, ?_, ?_⟩
    · rw [hx₃r pq (by decide) (by decide) (by decide) (by decide) (by decide), e_pq, hpQ]
    · rw [hx₃r beta (by decide) (by decide) (by decide) (by decide) (by decide), e_beta]
    · rw [hx₃r half (by decide) (by decide) (by decide) (by decide) (by decide), e_half]
    · rw [hx₃r resU (by decide) (by decide) (by decide) (by decide) (by decide), e_resU]
    · rw [hx₃r resD (by decide) (by decide) (by decide) (by decide) (by decide), e_resD]
    · rw [hx₃r one (by decide) (by decide) (by decide) (by decide) (by decide), e_one]
    · rw [hx₃r two (by decide) (by decide) (by decide) (by decide) (by decide), e_two]
    · rw [hx₃r dim (by decide) (by decide) (by decide) (by decide) (by decide), e_dim]
    · rw [hx₃r ub (by decide) (by decide) (by decide) (by decide) (by decide), e_ub]
    · rw [hx₃r zr (by decide) (by decide) (by decide) (by decide) (by decide), e_zr]
    · rw [hx₃r on (by decide) (by decide) (by decide) (by decide) (by decide), c_on]
    · rw [hm₃ f (Or.inl (by clear * -; omega)), c_f]
    · rw [hm₃ (f + 1) (Or.inl (by clear * -; omega)), c_f1]
    · rw [hm₃ (f + 2 + r * r) (Or.inr le_rfl), c_pD]
    · have hij := SchurW.rowMajor_lt i.2 j.2
      have hv : uVal Q 0 i j = 0 := by unfold uVal; rw [ite_eq_right (Nat.not_lt_zero _)]
      rw [hx₃fr, hv, hx₃mem, hpre₁ _ hij]
      exact framed_zero hw (by rw [← hx₃mem]; exact hC₃) le_rfl
    · exact absurd hi (Nat.not_lt_zero _)
    · rw [hx₃cur, hx₃fr, Nat.sub_zero, schurIter_zero, natSq_natMat]
      refine framed_matAt_below (hpqQ.mono_mem fun a ha => ?_) (by clear * - hfL; omega)
      rw [hm₃ a (Or.inl (by clear * - ha; omega)), cm a ha]
    · left
      rw [hx₃cur, Nat.sub_zero]
      clear * - hpn
      omega
    · intro a ha
      rw [hm₃ a (Or.inl (by clear * - ha; omega)), cm a ha]
  -- the stages
  obtain ⟨y₂, hrun₂, hP₂, -⟩ := ExecWithin.loop_count (index := stg) (limit := dim) (N := r)
    (body := stage) (StageInv w x Q f (stageAlloc r (ldlBits r H)))
    (fun y hy => hy.2.2.2.2.2.2.2.1) (stage_exec hw x hQ hH hfit)
    (by rw [hx₃stg]; exact Nat.zero_le _) hx₃P
  rw [hx₃stg, Nat.sub_zero] at hrun₂
  refine WP.of_execWithin hrun₂ ?_
  obtain ⟨g_pq, g_beta, g_half, g_resU, g_resD, -, -, -, -, -, -, -, -, hF0, hF, hm0, hm1, hmD,
    -, ⟨hU, hD⟩, -, -, hmem⟩ := hP₂
  have hT : r * (stageTime r (ldlBits r H) + 2) + 2 + 3 + (r * r * (3 + 2) + 2) + 13 + 12 + 13 =
      time r H := by
    unfold time; ring
  have hfin₁ : f + 1 + r * r < y₂.regs frontier := by clear * - hF0 hLd; omega
  have hfin₂ : f + 2 + r * r + r < y₂.regs frontier := by clear * - hF0 hLd; omega
  have hfin₃ : y₂.regs frontier ≤ f + alloc r H := by clear * - hF hal hLd; omega
  refine ⟨by clear * - hT; omega, g_resU, ⟨hfin₁, hm0, hm1, fun i j => ?_⟩, g_resD,
    ⟨hfin₂, hmD, fun i => (hD i i.2).self⟩, hfin₃, hmem, g_beta, g_half, g_pq⟩
  have h := (hU i j).self
  unfold uVal at h
  rwa [ite_eq_left i.2] at h

/-- **Symmetric Gaussian elimination on renamed registers.** `LDLW.exec` for the program run on
the registers chosen by an injective `g`; the registers outside the image of `g` are
unchanged. -/
theorem exec_rename {rr w : ℕ} (g : Fin 118 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H f : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hpq : MatAt w x.mem (x.regs (g pq)) Q f) (hfit : Fits w (f + alloc r H)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r H) ∧
      y.regs (g resU) = f ∧ MatAt w y.mem f (ldl Q).1 (y.regs (g frontier)) ∧
      y.regs (g resD) = f + 2 + r * r ∧
      VecAt w y.mem (f + 2 + r * r) (ldl Q).2 (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc r H ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pq) = x.regs (g pq) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hQ hH hbeta hhalf hf hpq hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-! #### Closed forms -/

/-- `ldlBits r H + 1 ≤ 5 (r + 1)³ (H + 1)`. -/
theorem ldlBits_succ_le (r H : ℕ) : ldlBits r H + 1 ≤ 5 * (r + 1) ^ 3 * (H + 1) := by
  unfold ldlBits ldlHtBound
  nlinarith [Nat.zero_le (r ^ 3 * H), Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2 * H),
    Nat.zero_le (r ^ 2), Nat.zero_le (r * H), Nat.zero_le r, Nat.zero_le H]

/-- The instruction bound of a stage, in `R = r + 1` and `B = b + 1`: `22100 R² B²`. -/
theorem stageTime_le (r b : ℕ) : stageTime r b ≤ 22100 * (r + 1) ^ 2 * (b + 1) ^ 2 := by
  have hD : RatDiv.time (2 * b) (2 * b) ≤ 3400 * (b + 1) ^ 2 := by
    unfold RatDiv.time; nlinarith [Nat.zero_le b]
  have hM : RatMul.time (2 * b) (2 * b) ≤ 3400 * (b + 1) ^ 2 := by
    unfold RatMul.time; nlinarith [Nat.zero_le b]
  have hS : RatSub.time (3 * b) (3 * b) ≤ 15000 * (b + 1) ^ 2 := by
    unfold RatSub.time; nlinarith [Nat.zero_le b]
  have hB : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos b)
  have hR : r + 1 ≤ (r + 1) ^ 2 := by nlinarith
  have hP : PivotRowW.time r b b ≤ 3500 * (r + 1) * (b + 1) ^ 2 := by
    unfold PivotRowW.time
    have := Nat.mul_le_mul_left r (Nat.add_le_add_right hD 17)
    nlinarith
  have hW : SchurW.time r b b ≤ 18500 * (r + 1) ^ 2 * (b + 1) ^ 2 := by
    unfold SchurW.time
    have := Nat.mul_le_mul_left (r * r) (Nat.add_le_add_right (Nat.add_le_add hM hS) 33)
    nlinarith
  unfold stageTime
  have h₁ : 3500 * (r + 1) * (b + 1) ^ 2 ≤ 3500 * (r + 1) ^ 2 * (b + 1) ^ 2 := by
    have := Nat.mul_le_mul_right ((b + 1) ^ 2) hR
    nlinarith
  have h₂ : 7 * r + 34 ≤ 41 * (r + 1) ^ 2 * (b + 1) ^ 2 := by nlinarith
  linarith

/-- **Closed form of the instruction bound**: `time r H ≤ 555000 (r + 1)⁹ (H + 1)²`. -/
theorem time_le_poly (r H : ℕ) : time r H ≤ 555000 * (r + 1) ^ 9 * (H + 1) ^ 2 := by
  have hst := stageTime_le r (ldlBits r H)
  have hb := ldlBits_succ_le r H
  have hb2 : (ldlBits r H + 1) ^ 2 ≤ 25 * (r + 1) ^ 6 * (H + 1) ^ 2 := by
    calc (ldlBits r H + 1) ^ 2 ≤ (5 * (r + 1) ^ 3 * (H + 1)) ^ 2 := Nat.pow_le_pow_left hb 2
      _ = 25 * (r + 1) ^ 6 * (H + 1) ^ 2 := by ring
  have hB : 1 ≤ (ldlBits r H + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hT : time r H ≤ 22200 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := by
    unfold time
    have h₁ := Nat.mul_le_mul_left r (Nat.add_le_add_right hst 2)
    have h₂ : r * (22100 * (r + 1) ^ 2 * (ldlBits r H + 1) ^ 2) ≤
        22100 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := by
      have : r * (r + 1) ^ 2 ≤ (r + 1) ^ 3 := by nlinarith
      nlinarith
    have h₃ : 2 * r + 5 * (r * r) + 45 ≤ 100 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := by
      have : 2 * r + 5 * (r * r) + 45 ≤ 100 * (r + 1) ^ 3 := by nlinarith
      nlinarith
    nlinarith
  calc time r H ≤ 22200 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := hT
    _ ≤ 22200 * (r + 1) ^ 3 * (25 * (r + 1) ^ 6 * (H + 1) ^ 2) := by gcongr
    _ = 555000 * (r + 1) ^ 9 * (H + 1) ^ 2 := by ring

/-- The cells allocated by a stage, in `R = r + 1` and `B = b + 1`: `719 R² B²`. -/
theorem stageAlloc_le (r b : ℕ) : stageAlloc r b ≤ 719 * (r + 1) ^ 2 * (b + 1) ^ 2 := by
  have hD : RatDiv.alloc (2 * b) (2 * b) ≤ 106 * (b + 1) ^ 2 := by
    unfold RatDiv.alloc; nlinarith [Nat.zero_le b]
  have hM : RatMul.alloc (2 * b) (2 * b) ≤ 100 * (b + 1) ^ 2 := by
    unfold RatMul.alloc; nlinarith [Nat.zero_le b]
  have hS : RatSub.alloc (3 * b) (3 * b) ≤ 508 * (b + 1) ^ 2 := by
    unfold RatSub.alloc; nlinarith [Nat.zero_le b]
  have hB : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos b)
  have hR : r + 1 ≤ (r + 1) ^ 2 := by nlinarith
  have hP : PivotRowW.alloc r b b ≤ 108 * (r + 1) ^ 2 * (b + 1) ^ 2 := by
    unfold PivotRowW.alloc
    have := Nat.mul_le_mul_left r hD
    nlinarith
  have hW : SchurW.alloc r b b ≤ 611 * (r + 1) ^ 2 * (b + 1) ^ 2 := by
    unfold SchurW.alloc SchurW.bodyAlloc
    have := Nat.mul_le_mul_left (r * r) (Nat.add_le_add hM hS)
    nlinarith
  unfold stageAlloc
  linarith

/-- **Closed form of the allocation bound**: `alloc r H ≤ 18375 (r + 1)⁹ (H + 1)²`. -/
theorem alloc_le_poly (r H : ℕ) : alloc r H ≤ 18375 * (r + 1) ^ 9 * (H + 1) ^ 2 := by
  have hsa := stageAlloc_le r (ldlBits r H)
  have hb := ldlBits_succ_le r H
  have hb2 : (ldlBits r H + 1) ^ 2 ≤ 25 * (r + 1) ^ 6 * (H + 1) ^ 2 := by
    calc (ldlBits r H + 1) ^ 2 ≤ (5 * (r + 1) ^ 3 * (H + 1)) ^ 2 := Nat.pow_le_pow_left hb 2
      _ = 25 * (r + 1) ^ 6 * (H + 1) ^ 2 := by ring
  have hB : 1 ≤ (ldlBits r H + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hA : alloc r H ≤ 735 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := by
    unfold alloc
    have h₁ := Nat.mul_le_mul_left r hsa
    have h₂ : r * (719 * (r + 1) ^ 2 * (ldlBits r H + 1) ^ 2) ≤
        719 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := by
      have : r * (r + 1) ^ 2 ≤ (r + 1) ^ 3 := by nlinarith
      nlinarith
    have h₃ : r * r + r + 14 ≤ 16 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := by
      have : r * r + r + 14 ≤ 16 * (r + 1) ^ 3 := by nlinarith
      nlinarith
    nlinarith
  calc alloc r H ≤ 735 * (r + 1) ^ 3 * (ldlBits r H + 1) ^ 2 := hA
    _ ≤ 735 * (r + 1) ^ 3 * (25 * (r + 1) ^ 6 * (H + 1) ^ 2) := by gcongr
    _ = 18375 * (r + 1) ^ 9 * (H + 1) ^ 2 := by ring

end LDLW

end SingleExponentialLIP.WordRAM
