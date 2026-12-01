import ShortestVectorLIP.WordRAM.IQS.EvForms

/-!
# [IQS18] on the word RAM: the scalars of an evaluation at a grid point

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The values and the matrices of the rank tests at a grid
point `(a, b)` (`IQS/EvForms.lean`) use the rationals `a`, `b`, `d`, the values `k` of the candidate codes, the powers
`a^k` and the products `a^k b`, `k < d`. This module computes them. It proves no numbered lemma of the paper.

* `RatOfWordW`: a word `v` as the rational `v` (`RatAt`): the pointers, the denominator block `[1, 1]`, the sign cell
  and the block of `v` (`NatOfWord`).
* `PowW`: the vectors `(a^k)_{k<d}` and `(a^k b)_{k<d}` (`VecAt`), by `2 d` products (`RatMul`), all entries above the
  pointer cells (`RatAbove`).

## Sizes and costs

For natural numbers `a, b ≤ 2^l`, the entries `a^k` and `a^k b` (`k < d`) have at most `powBits d l = (d + 1) l + 2`
bits (`ratBits_natCast_pow_le`). Costs:

* `RatOfWordW.time l = 7 (l + 1) + 25`, `RatOfWordW.alloc l = l + 7`, for `v ≤ 2^l`;
* `PowW.time d l = d (2 RatMul.time (2 powBits d l) (2 powBits d l) + 30) + 30`,
  `PowW.alloc d l = 2 d + 7 + 2 d RatMul.alloc (2 powBits d l) (2 powBits d l)`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

/-! ### Sizes of natural numbers and their powers -/

section Sizes

/-- A natural number `N ≤ 2 ^ b` has at most `b + 2` bits as a rational. -/
theorem ratBits_natCast_le {N b : ℕ} (hN : N ≤ 2 ^ b) : ratBits (N : ℚ) ≤ b + 2 := by
  unfold ratBits
  rw [Rat.num_natCast, Rat.den_natCast, Nat.log_one_right, Int.natAbs_natCast]
  have := (Nat.log_mono_right hN).trans (Nat.log_pow (by norm_num) b).le
  omega

/-- The bound `(d + 1) l + 2` on the bits of `a^k` and `a^k b` for `a, b ≤ 2^l`, `k < d`. -/
def powBits (d l : ℕ) : ℕ := (d + 1) * l + 2

/-- **The powers**: for `a, b ≤ 2^l` and `k < d`, `a^k` and `a^k b` have at most `powBits d l` bits. -/
theorem ratBits_natCast_pow_le {a b l d k : ℕ} (ha : a ≤ 2 ^ l) (hb : b ≤ 2 ^ l) (hk : k < d) :
    ratBits ((a : ℚ) ^ k) ≤ powBits d l ∧ ratBits ((a : ℚ) ^ k * b) ≤ powBits d l := by
  have h1 : a ^ k ≤ 2 ^ (k * l) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ha k
  have h2 : a ^ k * b ≤ 2 ^ ((k + 1) * l) := by
    rw [Nat.add_mul, Nat.one_mul, pow_add]
    exact Nat.mul_le_mul h1 hb
  have e1 : ((a : ℚ) ^ k) = ((a ^ k : ℕ) : ℚ) := by push_cast; ring
  have e2 : ((a : ℚ) ^ k * b) = ((a ^ k * b : ℕ) : ℚ) := by push_cast; ring
  rw [e2, e1]
  have h3 := ratBits_natCast_le h1
  have h4 := ratBits_natCast_le h2
  have h5 : k * l ≤ (d + 1) * l := Nat.mul_le_mul_right _ (by omega)
  have h6 : (k + 1) * l ≤ (d + 1) * l := Nat.mul_le_mul_right _ (by omega)
  unfold powBits
  omega

end Sizes

/-! ### A word as a rational -/

namespace RatOfWordW

/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev nVv : Fin 24 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev nBeta : Fin 24 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev nFrontier : Fin 24 := 2
/-- Constant one. -/
abbrev one : Fin 24 := 10
/-- Constant zero. -/
abbrev zero : Fin 24 := 11
/-- Scratch. -/
abbrev ta : Fin 24 := 12
/-- Input: the word `v` (preserved). -/
abbrev vv : Fin 24 := 20
/-- The radix (preserved). -/
abbrev beta : Fin 24 := 21
/-- The frontier. -/
abbrev frontier : Fin 24 := 22
/-- Output: the address of the rational, the initial frontier. -/
abbrev res : Fin 24 := 23

/-- The bank of `NatOfWord`. -/
theorem h10 : 10 ≤ 24 := by norm_num

/-- Scratch. -/
abbrev sa : Fin 24 := 13

/-- **A word as a rational** at the frontier `f`: the pointers `f + 4` (numerator) and `f + 2` (denominator), the
block `[1, 1]` of the denominator at `f + 2`, the sign cell `0` at `f + 4` and the block of `v` at `f + 5`. -/
def program : Code .standard 24 := ram[
  one ← #1; zero ← #0; res ← frontier;
  ta ← res + one; ta ← ta + one; ta ← ta + one; ta ← ta + one; *res ← ta;
  ta ← res + one; sa ← ta + one; *ta ← sa;
  *sa ← one; ta ← sa + one; *ta ← one;
  ta ← ta + one; *ta ← zero; ta ← ta + one;
  nVv ← vv; nBeta ← beta; nFrontier ← ta;
  ⟪NatOfWord.program.rename (natBank h10)⟫;
  frontier ← nFrontier ]

/-- The instruction bound, for a word `v ≤ 2^l`. -/
def time (l : ℕ) : ℕ := 7 * (l + 1) + 31

/-- The cells allocated, for a word `v ≤ 2^l`. -/
def alloc (l : ℕ) : ℕ := l + 7

/-- **A word as a rational.** For `w ≥ 2`, a word `v ≤ 2^l` in `vv`, the radix in `beta` and the largest address
`f + alloc l` fitting a word, the program writes the rational `v` at the frontier `f` (`RatAt`, both pointers above
`f + 2`), leaves `f` in `res` and advances the frontier, at most to `f + alloc l`, within `time l` instructions. Memory
below `f`, the radix and `vv` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {v l f : ℕ} (hbeta : x.regs beta = radix w)
    (hf : x.regs frontier = f) (hvv : x.regs vv = v) (hv : Fits w v) (hvl : v ≤ 2 ^ l)
    (hfit : Fits w (f + alloc l)) :
    ∃ y, ExecWithin w program x y (time l) ∧ y.regs res = f ∧ RatAt w y.mem f (v : ℚ) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧ f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc l ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs vv = v := by
  have hdl : digitLen w v ≤ l + 1 := by
    have := digitLen_le_log hw v
    have := (Nat.log_mono_right hvl).trans (Nat.log_pow (by norm_num) l).le
    omega
  have hal : alloc l = l + 7 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : ∀ k ≤ 5, Fits w (f + k) := fun k hk => hfit.of_le (by omega)
  have hf₁ := hfa 1 (by omega)
  have hf₂ := hfa 2 (by omega)
  have hf₃ := hfa 3 (by omega)
  have hf₄ := hfa 4 (by omega)
  have hf₅ := hfa 5 (by omega)
  unfold program
  wram_exec [hf, hvv, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  have c₀ : x₁.mem f = f + 4 := by subst hx₁; wram_simp [hf]
  have c₁ : x₁.mem (f + 1) = f + 2 := by subst hx₁; wram_simp [hf]
  have c₂ : x₁.mem (f + 2) = 1 := by subst hx₁; wram_simp [hf]
  have c₃ : x₁.mem (f + 3) = 1 := by subst hx₁; wram_simp [hf]
  have c₄ : x₁.mem (f + 4) = 0 := by subst hx₁; wram_simp [hf]
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have g_v : x₁.regs nVv = v := by subst hx₁; wram_simp [hvv]
  have g_b : x₁.regs nBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_f : x₁.regs nFrontier = f + 5 := by subst hx₁; wram_simp [hf]
  have g_keep : ∀ q : Fin 24, 10 ≤ q.val → x₁.regs q = x.regs q ∨ q = one ∨ q = zero ∨ q = ta ∨ q = sa ∨ q = res := by
    intro q hq
    by_cases h₁ : q = one
    · exact Or.inr (Or.inl h₁)
    by_cases h₂ : q = zero
    · exact Or.inr (Or.inr (Or.inl h₂))
    by_cases h₃ : q = ta
    · exact Or.inr (Or.inr (Or.inr (Or.inl h₃)))
    by_cases h₄ : q = sa
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₄))))
    by_cases h₅ : q = res
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₅))))
    left
    have n₁ : q ≠ nVv := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ nBeta := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ nFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hnat : NatOfWord.alloc (digitLen w v) ≤ l + 2 := by unfold NatOfWord.alloc; omega
  wram_call (NatOfWord.exec hw (x₁.comap (natBank h10)) (f := f + 5) g_b g_f (by show Fits w (x₁.regs nVv); rw [g_v]; exact hv)
    (by show Fits w (f + 5 + NatOfWord.alloc (digitLen w (x₁.regs nVv))); rw [g_v]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hH₁, hbe₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs nFrontier = F := ⟨_, rfl⟩
  have hH₁' : Holds w y₁.mem (f + 5) (x₁.regs nVv) := hH₁
  rw [g_v] at hH₁'
  have hbe₁' : blockEnd w (f + 5) (x₁.regs nVv) ≤ y₁.regs nFrontier := hbe₁
  rw [g_v, hF₁] at hbe₁'
  have hhi₁' : y₁.regs nFrontier ≤ f + 5 + NatOfWord.alloc (digitLen w (x₁.regs nVv)) := hhi₁
  rw [g_v, hF₁] at hhi₁'
  have hNT : NatOfWord.time (digitLen w (x₁.regs (natBank h10 NatOfWord.vv))) ≤ 7 * (l + 1) + 10 := by
    show NatOfWord.time (digitLen w (x₁.regs nVv)) ≤ _
    rw [g_v]
    unfold NatOfWord.time
    omega
  have hlo₁ : f + 5 ≤ F₁ := by unfold blockEnd at hbe₁'; omega
  have hm₂ : ∀ a < f + 5, y₁.mem a = x₁.mem a := hmem₁
  have k_v : y₁.regs vv = v := by rw [hout₁ vv (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hvv]
  have k_b : y₁.regs beta = radix w := by rw [hout₁ beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
  have k_r : y₁.regs res = f := by rw [hout₁ res (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hf]
  wram_exec [hF₁]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_⟩
  · unfold time
    omega
  · wram_simp [k_r]
  · wram_simp [k_r]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm₂ f (by omega), c₀, Rat.num_natCast]
      refine ⟨by rw [hm₂ (f + 4) (by omega), c₄]; simp, ?_⟩
      rw [Int.natAbs_natCast, show f + 4 + 1 = f + 5 by omega]
      exact ⟨hH₁', hbe₁'⟩
    · rw [hm₂ (f + 1) (by omega), c₁, Rat.den_natCast]
      refine ⟨NatAddBit.holds_one hw (by rw [hm₂ (f + 2) (by omega), c₂])
        (by rw [show f + 2 + 1 = f + 3 by omega, hm₂ (f + 3) (by omega), c₃]), ?_⟩
      unfold blockEnd
      rw [NatAddBit.digitLen_one hw]
      omega
  · wram_simp [k_r]
    rw [hm₂ f (by omega), c₀]
    omega
  · wram_simp [k_r]
    rw [hm₂ (f + 1) (by omega), c₁]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hm₂ a (by omega), hm₁ a ha]
  · wram_simp; exact k_b
  · wram_simp; exact k_v

/-- **A word as a rational on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {v l f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f) (hvv : x.regs (g vv) = v) (hv : Fits w v)
    (hvl : v ≤ 2 ^ l) (hfit : Fits w (f + alloc l)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l) ∧ y.regs (g res) = f ∧
      RatAt w y.mem f (v : ℚ) (y.regs (g frontier)) ∧ f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      f + 2 ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g vv) = v ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hvv hv hvl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end RatOfWordW

/-! ### The powers of `a` -/

namespace PowW

/-- The first factor of `RatMul` (bank register `RatArith.pa`). -/
abbrev mPa : Fin 112 := 57
/-- The second factor of `RatMul` (bank register `RatArith.pb`). -/
abbrev mPb : Fin 112 := 58
/-- The radix of `RatMul` (bank register `RatArith.beta`). -/
abbrev mBeta : Fin 112 := 59
/-- The half width of `RatMul` (bank register `RatArith.half`). -/
abbrev mHalf : Fin 112 := 60
/-- The frontier of `RatMul` (bank register `RatArith.frontier`). -/
abbrev mFrontier : Fin 112 := 61
/-- The result of `RatMul` (bank register `RatArith.res`). -/
abbrev mRes : Fin 112 := 62
/-- Constant one. -/
abbrev one : Fin 112 := 77
/-- Constant two. -/
abbrev two : Fin 112 := 78
/-- Constant zero. -/
abbrev zero : Fin 112 := 79
/-- The address of `a^k`. -/
abbrev cur : Fin 112 := 80
/-- The loop index `k`. -/
abbrev kk : Fin 112 := 81
/-- Scratch. -/
abbrev ta : Fin 112 := 82
/-- Scratch. -/
abbrev sa : Fin 112 := 83
/-- Output: the address `f` of the vector `(a^k)_k`. -/
abbrev rpw : Fin 112 := 84
/-- Output: the address `f + d + 1` of the vector `(a^k b)_k`. -/
abbrev rbp : Fin 112 := 85
/-- Input: the rational `a` (preserved). -/
abbrev pa : Fin 112 := 96
/-- Input: the rational `b` (preserved). -/
abbrev pb : Fin 112 := 97
/-- Input: `d` (preserved). -/
abbrev dd : Fin 112 := 98
/-- The radix (preserved). -/
abbrev beta : Fin 112 := 99
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 112 := 100
/-- The frontier. -/
abbrev frontier : Fin 112 := 101

/-- The bank of `RatMul`. -/
theorem h77 : 77 ≤ 112 := by norm_num

/-- Round `k`: the pointer to `a^k`, the product `a^k b` (`RatMul`) and the next power `a^k a` (`RatMul`). -/
def body : Code .standard 112 := ram[
  ta ← rpw + one; ta ← ta + kk; *ta ← cur;
  mPa ← cur; mPb ← pb; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪RatMul.program.rename (natBank h77)⟫;
  sa ← mRes; ta ← rbp + one; ta ← ta + kk; *ta ← sa; frontier ← mFrontier;
  mPa ← cur; mPb ← pa; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪RatMul.program.rename (natBank h77)⟫;
  cur ← mRes; frontier ← mFrontier; kk ← kk + one ]

/-- **The vectors `(a^k)_{k<d}` and `(a^k b)_{k<d}`** at `f` and `f + d + 1`: the two length cells, the rational `1` at
`L = f + 2 d + 2` (`[L + 2, L + 3, 0, 1, 1]`), then `body` for `k = 0, …, d − 1`. -/
def program : Code .standard 112 := ram[
  one ← #1; two ← #2; zero ← #0;
  rpw ← frontier; *rpw ← dd; ta ← dd + one; rbp ← rpw + ta; *rbp ← dd;
  cur ← rbp + ta;
  ta ← cur + two; *cur ← ta; sa ← cur + one; ta ← ta + one; *sa ← ta;
  ta ← cur + two; *ta ← zero; ta ← ta + one; *ta ← one; ta ← ta + one; *ta ← one;
  frontier ← ta + one; kk ← #0;
  while kk < dd do [ ⟪body⟫ ] ]

/-- The bound on the bits and digits of the operands of the products. -/
def opBits (d l : ℕ) : ℕ := 2 * powBits d l

/-- The cells allocated by a round. -/
def roundAlloc (d l : ℕ) : ℕ := 2 * RatMul.alloc (opBits d l) (opBits d l)

/-- The instruction bound, for `a, b ≤ 2^l`. -/
def time (d l : ℕ) : ℕ := d * (2 * RatMul.time (opBits d l) (opBits d l) + 25) + 24

/-- The cells allocated at the frontier. -/
def alloc (d l : ℕ) : ℕ := 2 * d + 7 + d * roundAlloc d l

/-- The invariant after `k` rounds, for the data `x₀` at the start of the loop, `L = f + 2 d + 2` and the cells `A`
allocated by a round. -/
def Inv (w : ℕ) (x₀ : Data 112) (a b : ℚ) (f d L A : ℕ) (k : ℕ) (y : Data 112) : Prop :=
  (∀ q : Fin 112, 77 ≤ q.val → q ≠ cur → q ≠ kk → q ≠ ta → q ≠ sa → q ≠ frontier → y.regs q = x₀.regs q) ∧
    L + 5 ≤ y.regs frontier ∧ y.regs frontier ≤ L + 5 + k * A ∧
    RatAbove w y.mem (y.regs cur) (a ^ k) L (y.regs frontier) ∧
    (∀ k' < k, RatAbove w y.mem (y.mem (f + 1 + k')) (a ^ k') L (y.regs frontier) ∧
      RatAbove w y.mem (y.mem (f + d + 2 + k')) (a ^ k' * b) L (y.regs frontier)) ∧
    (∀ a' < L, (∀ k' < k, a' ≠ f + 1 + k' ∧ a' ≠ f + d + 2 + k') → y.mem a' = x₀.mem a')

/-- `RatMul.time` is monotone. -/
theorem ratMul_time_mono' {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : RatMul.time n l ≤ RatMul.time n' l' := by
  unfold RatMul.time
  gcongr

/-- `RatMul.alloc` is monotone. -/
theorem ratMul_alloc_mono' {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : RatMul.alloc n l ≤ RatMul.alloc n' l' := by
  unfold RatMul.alloc
  gcongr

set_option maxHeartbeats 2000000 in
/-- **One round.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 112) {a b l d f : ℕ}
    (x0_rpw : x₀.regs rpw = f) (x0_rbp : x₀.regs rbp = f + d + 1) (x0_one : x₀.regs one = 1)
    (x0_beta : x₀.regs beta = radix w) (x0_half : x₀.regs half = w / 2)
    (hpa : RatAt w x₀.mem (x₀.regs pa) (a : ℚ) f) (hpb : RatAt w x₀.mem (x₀.regs pb) (b : ℚ) f)
    (ha : a ≤ 2 ^ l) (hb : b ≤ 2 ^ l) (hfit : Fits w (f + alloc d l)) (y : Data 112)
    (hy : Inv w x₀ (a : ℚ) (b : ℚ) f d (f + 2 * d + 2) (roundAlloc d l) (y.regs kk) y) (hlt : y.regs kk < d) :
    ∃ z, ExecWithin w body y z (2 * RatMul.time (opBits d l) (opBits d l) + 23) ∧
      Inv w x₀ (a : ℚ) (b : ℚ) f d (f + 2 * d + 2) (roundAlloc d l) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hFlo, hFhi, hcur, hcells, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Cp, hC⟩ : ∃ C, y.regs cur = C := ⟨_, rfl⟩
  rw [hF] at hFlo hFhi hcur hcells
  rw [hC] at hcur
  obtain ⟨PA, hPA⟩ : ∃ P, x₀.regs pa = P := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ P, x₀.regs pb = P := ⟨_, rfl⟩
  rw [hPA] at hpa
  rw [hPB] at hpb
  set L := f + 2 * d + 2 with hL
  set A := roundAlloc d l with hA
  have r_rpw : y.regs rpw = f := by rw [hregs rpw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_rpw]
  have r_rbp : y.regs rbp = f + d + 1 := by
    rw [hregs rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_rbp]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_one]
  have r_beta : y.regs beta = radix w := by
    rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]
  have r_half : y.regs half = w / 2 := by
    rw [hregs half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_half]
  have r_pa : y.regs pa = PA := by rw [hregs pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPA]
  have r_pb : y.regs pb = PB := by rw [hregs pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPB]
  -- sizes
  have hsz := ratBits_natCast_pow_le ha hb hlt
  have hsz1 := ratBits_natCast_pow_le ha hb (show 0 < d by omega)
  have hbits₁ : ratBits ((a : ℚ) ^ k) + ratBits (b : ℚ) ≤ opBits d l := by
    have : ratBits (b : ℚ) ≤ powBits d l := by
      have := ratBits_natCast_le hb
      unfold powBits; nlinarith
    unfold opBits; omega
  have hbits₂ : ratBits ((a : ℚ) ^ k) + ratBits (a : ℚ) ≤ opBits d l := by
    have : ratBits (a : ℚ) ≤ powBits d l := by
      have := ratBits_natCast_le ha
      unfold powBits; nlinarith
    unfold opBits; omega
  have hdig₁ : ratDigits w ((a : ℚ) ^ k) + ratDigits w (b : ℚ) ≤ opBits d l := by
    have := GramRealizeW.ratDigits_le_ratBits hw ((a : ℚ) ^ k)
    have := GramRealizeW.ratDigits_le_ratBits hw (b : ℚ)
    omega
  have hdig₂ : ratDigits w ((a : ℚ) ^ k) + ratDigits w (a : ℚ) ≤ opBits d l := by
    have := GramRealizeW.ratDigits_le_ratBits hw ((a : ℚ) ^ k)
    have := GramRealizeW.ratDigits_le_ratBits hw (a : ℚ)
    omega
  have hT₁ := ratMul_time_mono' hbits₁ hdig₁
  have hT₂ := ratMul_time_mono' hbits₂ hdig₂
  have hA₁ := ratMul_alloc_mono' hbits₁ hdig₁
  have hA₂ := ratMul_alloc_mono' hbits₂ hdig₂
  have hal : alloc d l = 2 * d + 7 + d * A := rfl
  have hroundA : A = 2 * RatMul.alloc (opBits d l) (opBits d l) := rfl
  have hkA : (k + 1) * A ≤ d * A := Nat.mul_le_mul_right _ hlt
  have hsA : (k + 1) * A = k * A + A := Nat.succ_mul _ _
  have hFfit : F + A ≤ f + alloc d l := by rw [hal]; omega
  -- the operands
  have hlowf : ∀ a' < f, y.mem a' = x₀.mem a' := fun a' ha' => hmem a' (by omega) fun k' _ => ⟨by omega, by omega⟩
  have hRb : RatAt w y.mem PB (b : ℚ) F := (hpb.mono_mem hlowf).mono (by omega)
  have hRa : RatAt w y.mem PA (a : ℚ) F := (hpa.mono_mem hlowf).mono (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + d + 1 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + d + 1 + 1 + k) := hfit.of_le (by omega)
  have hf₅ : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_rpw, r_one, hk, hC, r_pb, r_beta, r_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update y.mem (f + 1 + k) Cp := by subst hx₁; rfl
  have g₁a : x₁.regs mPa = Cp := by subst hx₁; wram_simp [hC]
  have g₁b : x₁.regs mPb = PB := by subst hx₁; wram_simp [r_pb]
  have g₁c : x₁.regs mBeta = radix w := by subst hx₁; wram_simp [r_beta]
  have g₁d : x₁.regs mHalf = w / 2 := by subst hx₁; wram_simp [r_half]
  have g₁e : x₁.regs mFrontier = F := by subst hx₁; wram_simp [hF]
  have g₁keep : ∀ q : Fin 112, 77 ≤ q.val → q ≠ ta → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hcur₁ : RatAbove w x₁.mem Cp ((a : ℚ) ^ k) L F := by rw [em₁]; exact hcur.update_of_lt (by omega)
  have hRb₁ : RatAt w x₁.mem PB (b : ℚ) F := by
    refine (hpb.mono_mem fun a' ha' => ?_).mono (by omega)
    rw [em₁, Function.update_of_ne (by omega), hlowf a' ha']
  wram_call (RatMul.exec hw (x₁.comap (natBank h77)) (q₁ := (a : ℚ) ^ k) (q₂ := (b : ℚ)) (f := F)
    g₁c g₁d g₁e (by show RatAt w x₁.mem (x₁.regs mPa) _ F; rw [g₁a]; exact hcur₁.2.2.2)
    (by show RatAt w x₁.mem (x₁.regs mPb) _ F; rw [g₁b]; exact hRb₁) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFrontier = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  have hR₁' : RatAt w y₁.mem F ((a : ℚ) ^ k * b) F₁ := by rw [← hF₁]; exact hR₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (ratBits ((a : ℚ) ^ k) + ratBits (b : ℚ))
      (ratDigits w ((a : ℚ) ^ k) + ratDigits w (b : ℚ)) := by rw [← hF₁]; exact hhi₁
  have hlo₁ : F + 1 < F₁ := hR₁'.1
  have hm₁ : ∀ a' < F, y₁.mem a' = x₁.mem a' := hmem₁
  have k₁ : ∀ q : Fin 112, 77 ≤ q.val → q ≠ ta → y₁.regs q = y.regs q := fun q hq h₁ => by
    rw [hout₁ q (natBank_ne _ hq), g₁keep q hq h₁]
  have y₁rbp : y₁.regs rbp = f + d + 1 := by rw [k₁ rbp (by decide) (by decide), r_rbp]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), r_one]
  have y₁kk : y₁.regs kk = k := by rw [k₁ kk (by decide) (by decide), hk]
  have y₁cur : y₁.regs cur = Cp := by rw [k₁ cur (by decide) (by decide), hC]
  have y₁pa : y₁.regs pa = PA := by rw [k₁ pa (by decide) (by decide), r_pa]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), r_beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide) (by decide), r_half]
  wram_exec [hres₁', y₁rbp, y₁one, y₁kk, hF₁, y₁cur, y₁pa, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = Function.update y₁.mem (f + d + 1 + 1 + k) F := by subst hx₂; rfl
  have g₂a : x₂.regs mPa = Cp := by subst hx₂; wram_simp [y₁cur]
  have g₂b : x₂.regs mPb = PA := by subst hx₂; wram_simp [y₁pa]
  have g₂c : x₂.regs mBeta = radix w := by subst hx₂; wram_simp [y₁beta]
  have g₂d : x₂.regs mHalf = w / 2 := by subst hx₂; wram_simp [y₁half]
  have g₂e : x₂.regs mFrontier = F₁ := by subst hx₂; wram_simp [hF₁]
  have g₂keep : ∀ q : Fin 112, 77 ≤ q.val → q ≠ ta → q ≠ sa → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  -- the memory before the second product
  have hcur₂ : RatAbove w x₂.mem Cp ((a : ℚ) ^ k) L F₁ := by
    have h₁ : RatAbove w y₁.mem Cp ((a : ℚ) ^ k) L F := hcur₁.mono_mem fun a' ha' => hm₁ a' ha'
    rw [em₂]
    exact (h₁.update_of_lt (show f + d + 1 + 1 + k < L by omega)).mono (by omega)
  have hRa₂ : RatAt w x₂.mem PA (a : ℚ) F₁ := by
    refine (hpa.mono_mem fun a' ha' => ?_).mono (by omega)
    rw [em₂, Function.update_of_ne (by omega), hm₁ a' (by omega), em₁, Function.update_of_ne (by omega),
      hlowf a' ha']
  wram_call (RatMul.exec hw (x₂.comap (natBank h77)) (q₁ := (a : ℚ) ^ k) (q₂ := (a : ℚ)) (f := F₁)
    g₂c g₂d g₂e (by show RatAt w x₂.mem (x₂.regs mPa) _ F₁; rw [g₂a]; exact hcur₂.2.2.2)
    (by show RatAt w x₂.mem (x₂.regs mPb) _ F₁; rw [g₂b]; exact hRa₂) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs mRes = F₁ := hres₂
  have hR₂' : RatAt w y₂.mem F₁ ((a : ℚ) ^ k * a) F₂ := by rw [← hF₂]; exact hR₂
  have hhi₂' : F₂ ≤ F₁ + RatMul.alloc (ratBits ((a : ℚ) ^ k) + ratBits (a : ℚ))
      (ratDigits w ((a : ℚ) ^ k) + ratDigits w (a : ℚ)) := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F₁ + 1 < F₂ := hR₂'.1
  have hm₂ : ∀ a' < F₁, y₂.mem a' = x₂.mem a' := hmem₂
  have k₂ : ∀ q : Fin 112, 77 ≤ q.val → q ≠ ta → q ≠ sa → q ≠ frontier → y₂.regs q = y₁.regs q :=
    fun q hq h₁ h₂ h₃ => by rw [hout₂ q (natBank_ne _ hq), g₂keep q hq h₁ h₂ h₃]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide) (by decide) (by decide) (by decide), y₁kk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide) (by decide), y₁one]
  wram_exec [hres₂', hF₂, y₂kk, y₂one]
  have hpow : (a : ℚ) ^ k * a = (a : ℚ) ^ (k + 1) := (pow_succ _ _).symm
  -- the memory after the round
  have hmy : ∀ a' < F, y₂.mem a' = Function.update (Function.update y.mem (f + 1 + k) Cp)
      (f + d + 1 + 1 + k) F a' := fun a' ha' => by
    rw [hm₂ a' (by omega), em₂]
    by_cases h : a' = f + d + 1 + 1 + k
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h, hm₁ a' ha', em₁]
  have htr : ∀ {P : ℕ} {q : ℚ}, RatAbove w y.mem P q L F → RatAbove w y₂.mem P q L F₂ := fun h =>
    (((h.update_of_lt (show f + 1 + k < L by omega)).update_of_lt
      (show f + d + 1 + 1 + k < L by omega)).mono_mem hmy).mono (by omega)
  have hnew : RatAbove w y₂.mem F ((a : ℚ) ^ k * b) L F₂ := by
    have h₁ : RatAbove w y₁.mem F ((a : ℚ) ^ k * b) L F₁ := ⟨by omega, by omega, by omega, hR₁'⟩
    have h₂ := h₁.update_of_lt (show f + d + 1 + 1 + k < L by omega) (v := F)
    refine (h₂.mono_mem fun a' ha' => ?_).mono (by omega)
    rw [hm₂ a' ha', em₂]
  unfold Inv
  refine ⟨⟨fun q h₀ h₁ h₂ h₃ h₄ h₅ => ?_, ?_, ?_, ?_, fun k' hk' => ?_, fun a' ha' hne => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₂ q h₀ h₃ h₄ h₅, k₁ q h₀ h₃]
    exact hregs q h₀ h₁ h₂ h₃ h₄ h₅
  · wram_simp; omega
  · wram_simp
    have : RatMul.alloc (ratBits ((a : ℚ) ^ k) + ratBits (b : ℚ)) (ratDigits w ((a : ℚ) ^ k) + ratDigits w (b : ℚ)) +
        RatMul.alloc (ratBits ((a : ℚ) ^ k) + ratBits (a : ℚ)) (ratDigits w ((a : ℚ) ^ k) + ratDigits w (a : ℚ)) ≤ A := by
      rw [hroundA]; omega
    omega
  · wram_simp
    rw [← hpow]
    exact ⟨by omega, by omega, by omega, hR₂'⟩
  · wram_simp
    have e₁ : y₂.mem (f + 1 + k') = if k' = k then Cp else y.mem (f + 1 + k') := by
      rw [hmy _ (by omega)]
      split_ifs with hkk
      · subst hkk; rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have e₂ : y₂.mem (f + d + 2 + k') = if k' = k then F else y.mem (f + d + 2 + k') := by
      rw [hmy _ (by omega)]
      split_ifs with hkk
      · subst hkk; rw [show f + d + 2 + k' = f + d + 1 + 1 + k' by omega, Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [e₁, e₂]
    by_cases hkk : k' = k
    · subst hkk
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      exact ⟨htr hcur, hnew⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hkk), ite_eq_right_iff.mpr (fun h => absurd h hkk)]
      obtain ⟨hP₁, hP₂⟩ := hcells k' (by omega)
      exact ⟨htr hP₁, htr hP₂⟩
  · wram_simp
    rw [hmy a' (by omega), Function.update_of_ne (hne k (by omega)).2.symm.symm,
      Function.update_of_ne (hne k (by omega)).1]
    exact hmem a' ha' fun k' hk' => hne k' (by omega)

/-- **The powers of `a`.** For `w ≥ 2`, `d` in `dd`, the rationals `a, b ≤ 2^l` (natural numbers) at `pa` and `pb`,
the radix and the half width in `beta` and `half`, and the largest address `f + alloc d l` fitting a word, the program
writes the vectors `(a^k)_{k<d}` at the frontier `f` and `(a^k b)_{k<d}` at `f + d + 1` (`VecAt`), leaves these
addresses in `rpw` and `rbp`, and advances the frontier, at most to `f + alloc d l`, within `time d l` instructions.
Memory below `f`, the radix, the half width, `dd`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 112) {a b l d f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hpa : RatAt w x.mem (x.regs pa) (a : ℚ) f) (hpb : RatAt w x.mem (x.regs pb) (b : ℚ) f)
    (ha : a ≤ 2 ^ l) (hb : b ≤ 2 ^ l) (hfit : Fits w (f + alloc d l)) :
    ∃ y, ExecWithin w program x y (time d l) ∧
      y.regs rpw = f ∧ y.regs rbp = f + d + 1 ∧
      VecAt w y.mem f (fun k : Fin d => (a : ℚ) ^ (k : ℕ)) (y.regs frontier) ∧
      VecAt w y.mem (f + d + 1) (fun k : Fin d => (a : ℚ) ^ (k : ℕ) * b) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d l ∧ (∀ a' < f, y.mem a' = x.mem a') ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs dd = d ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨PA, hPA⟩ : ∃ P, x.regs pa = P := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ P, x.regs pb = P := ⟨_, rfl⟩
  rw [hPA] at hpa ⊢
  rw [hPB] at hpb ⊢
  have hal : alloc d l = 2 * d + 7 + d * roundAlloc d l := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₀ : Fits w (d + 1) := hfit.of_le (by omega)
  have hf₁ : Fits w (f + (d + 1)) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + (d + 1) + (d + 1)) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + (d + 1) + (d + 1) + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + (d + 1) + (d + 1) + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + (d + 1) + (d + 1) + 2 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + (d + 1) + (d + 1) + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + (d + 1) + (d + 1) + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hdd]
  refine WP.name fun x₀ hx₀ => ?_
  have x0_kk : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have x0_rpw : x₀.regs rpw = f := by subst hx₀; wram_simp [hf]
  have x0_rbp : x₀.regs rbp = f + d + 1 := by subst hx₀; wram_simp [hf, hdd]; omega
  have x0_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x0_cur : x₀.regs cur = f + 2 * d + 2 := by subst hx₀; wram_simp [hf, hdd]; omega
  have x0_fr : x₀.regs frontier = f + 2 * d + 2 + 5 := by subst hx₀; wram_simp [hf, hdd]; omega
  have x0_dd : x₀.regs dd = d := by subst hx₀; wram_simp [hdd]
  have x0_beta : x₀.regs beta = radix w := by subst hx₀; wram_simp [hbeta]
  have x0_half : x₀.regs half = w / 2 := by subst hx₀; wram_simp [hhalf]
  have x0_pa : x₀.regs pa = PA := by subst hx₀; wram_simp [hPA]
  have x0_pb : x₀.regs pb = PB := by subst hx₀; wram_simp [hPB]
  have x0_f : x₀.mem f = d := by subst hx₀; wram_simp [hf, hdd]
  have x0_fd : x₀.mem (f + d + 1) = d := by subst hx₀; wram_simp [hf, hdd]
  have x0_L0 : x₀.mem (f + 2 * d + 2) = f + 2 * d + 2 + 2 := by subst hx₀; wram_simp [hf, hdd]; omega
  have x0_L1 : x₀.mem (f + 2 * d + 2 + 1) = f + 2 * d + 2 + 3 := by subst hx₀; wram_simp [hf, hdd]; omega
  have x0_L2 : x₀.mem (f + 2 * d + 2 + 2) = 0 := by subst hx₀; wram_simp [hf, hdd]
  have x0_L3 : x₀.mem (f + 2 * d + 2 + 3) = 1 := by subst hx₀; wram_simp [hf, hdd]
  have x0_L4 : x₀.mem (f + 2 * d + 2 + 4) = 1 := by subst hx₀; wram_simp [hf, hdd]
  have x0_lo : ∀ a' < f, x₀.mem a' = x.mem a' := fun a' ha' => by subst hx₀; wram_simp
  have hpa₀ : RatAt w x₀.mem (x₀.regs pa) (a : ℚ) f := by rw [x0_pa]; exact hpa.mono_mem x0_lo
  have hpb₀ : RatAt w x₀.mem (x₀.regs pb) (b : ℚ) f := by rw [x0_pb]; exact hpb.mono_mem x0_lo
  have hone : RatAbove w x₀.mem (f + 2 * d + 2) 1 (f + 2 * d + 2) (f + 2 * d + 2 + 5) :=
    ⟨le_rfl, by omega, by omega, GramRealizeW.ratAt_one hw x0_L0 x0_L1 x0_L2 x0_L3 x0_L4 le_rfl⟩
  have hI₀ : Inv w x₀ (a : ℚ) (b : ℚ) f d (f + 2 * d + 2) (roundAlloc d l) (x₀.regs kk) x₀ := by
    rw [x0_kk]
    refine ⟨fun _ _ _ _ _ _ _ => rfl, by omega, by omega, ?_, fun k' hk' => absurd hk' (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩
    rw [x0_fr, x0_cur, pow_zero]
    exact hone
  obtain ⟨y, hrun, ⟨q_regs, q_lo, q_hi, -, q_cells, q_mem⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := dd)
    (N := d) (T := 2 * RatMul.time (opBits d l) (opBits d l) + 23) (body := body)
    (Inv w x₀ (a : ℚ) (b : ℚ) f d (f + 2 * d + 2) (roundAlloc d l))
    (fun z hz => by
      rw [hz.1 dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_dd])
    (fun z hz hlt => body_exec hw x₀ x0_rpw x0_rbp x0_one x0_beta x0_half hpa₀ hpb₀ ha hb hfit z hz hlt)
    (by omega) hI₀
  rw [x0_kk, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have k_reg : ∀ q : Fin 112, 77 ≤ q.val → q ≠ cur → q ≠ kk → q ≠ ta → q ≠ sa → q ≠ frontier →
      y.regs q = x₀.regs q := q_regs
  have y_f : y.mem f = d := by rw [q_mem f (by omega) fun k' hk' => ⟨by omega, by omega⟩, x0_f]
  have y_fd : y.mem (f + d + 1) = d := by
    rw [q_mem (f + d + 1) (by omega) fun k' hk' => ⟨by omega, by omega⟩, x0_fd]
  have hT : d * (2 * RatMul.time (opBits d l) (opBits d l) + 23 + 2) =
      d * (2 * RatMul.time (opBits d l) (opBits d l) + 25) := by ring
  refine ⟨by unfold time; omega, ?_, ?_, ⟨by omega, y_f, fun i => ?_⟩, ⟨by omega, y_fd, fun i => ?_⟩, by omega,
    by rw [hal]; omega, fun a' ha' => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k_reg rpw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_rpw]
  · rw [k_reg rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_rbp]
  · exact (q_cells i i.2).1.2.2.2
  · rw [show f + d + 1 + 1 + (i : ℕ) = f + d + 2 + i by omega]
    exact (q_cells i i.2).2.2.2.2
  · rw [q_mem a' (by omega) fun k' hk' => ⟨by omega, by omega⟩, x0_lo a' ha']
  · rw [k_reg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]
  · rw [k_reg half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_half]
  · rw [k_reg dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_dd]
  · rw [k_reg pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_pa]
  · rw [k_reg pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x0_pb]

/-- **The powers of `a` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 112 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {a b l d f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hdd : x.regs (g dd) = d) (hpa : RatAt w x.mem (x.regs (g pa)) (a : ℚ) f)
    (hpb : RatAt w x.mem (x.regs (g pb)) (b : ℚ) f) (ha : a ≤ 2 ^ l) (hb : b ≤ 2 ^ l)
    (hfit : Fits w (f + alloc d l)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d l) ∧
      y.regs (g rpw) = f ∧ y.regs (g rbp) = f + d + 1 ∧
      VecAt w y.mem f (fun k : Fin d => (a : ℚ) ^ (k : ℕ)) (y.regs (g frontier)) ∧
      VecAt w y.mem (f + d + 1) (fun k : Fin d => (a : ℚ) ^ (k : ℕ) * b) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d l ∧ (∀ a' < f, y.mem a' = x.mem a') ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g dd) = d ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hpa hpb ha hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

/-- `time` is monotone. -/
theorem time_mono {d d' l l' : ℕ} (hd : d ≤ d') (hl : l ≤ l') : time d l ≤ time d' l' := by
  have h1 : opBits d l ≤ opBits d' l' := by
    unfold opBits powBits; have := Nat.mul_le_mul (show d + 1 ≤ d' + 1 by omega) hl; omega
  have h2 := ratMul_time_mono' h1 h1
  unfold time
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {d d' l l' : ℕ} (hd : d ≤ d') (hl : l ≤ l') : alloc d l ≤ alloc d' l' := by
  have h1 : opBits d l ≤ opBits d' l' := by
    unfold opBits powBits; have := Nat.mul_le_mul (show d + 1 ≤ d' + 1 by omega) hl; omega
  have h2 := ratMul_alloc_mono' h1 h1
  unfold alloc roundAlloc
  gcongr

end PowW

end ShortestVectorLIP.WordRAM.IqsW
