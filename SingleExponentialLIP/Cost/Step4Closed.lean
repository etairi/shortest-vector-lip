import SingleExponentialLIP.Cost.PolyB.Step4
import SingleExponentialLIP.Cost.ShellStepClosed

/-!
# The transitions of Step 4 in closed form (Lemma 18, Corollary 2, Theorem 3, Lemma 20)

`Cost/Step4Bounds2.lean` bounds every executed start and resume transition of the Step 4 code of
Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* (§3.3, "One lattice call and its fibers", with Lemma 18 and Corollary 2) by
`step4Bound cH n n' H FH AH PB BA` (`start4_le`, `resume4_le`), an explicit composition of the
library's cost functions at the uniform heights `H = shellHt c n n' b₀`, `FH = filterHt c n n' b₀`
and `AH = asmHt c n n' b₀` of Lemma 20, linear in the point filter's bound `PB` and the assembly's
bound `BA` (`step4Bound_eq_add`). This file puts it in closed form, as `Cost/ShellStepClosed.lean`
does for the shell step, with the growth classes of `Cost/PolyB.lean` and the compositional lemma
`Step4Bounds.step4Bound_polyB` (`Cost/PolyB/Step4.lean`), on the domain `(n, n', H, FH, AH)` with
the size `2^{n + n'} (H + 1) (FH + 1) (AH + 1)` (`step4ClosedSize`).

## Main results

* **`step4Bound_closedForm_add`**: for every constant `cH` (of the [KB79] code) there are `A`, `e`
  with `step4Bound cH n n' H FH AH PB BA ≤ A (2^{n + n'} (H + 1) (FH + 1) (AH + 1))^e + PB + 2 BA`
  for all `n`, `n'`, `H`, `FH`, `AH`, `PB`, `BA` (the exact linear part of `step4Bound_eq_add`);
  with named constants `step4Bound_le_closedForm` (`step4Const`, `step4Exp`).
* **The heights of Lemma 18's answers and of its pair cosets in single-exponential form**, as
  `ShellStepBounds.filterHt_add_one_le`: `asmHt_add_one_le`,
  `asmHt c n n' b₀ + 1 ≤ 2^{asmHtExp (n + n' + c + 1)} (b₀ + 1)^{asmHtExp}`, and
  `pairHt_add_one_le` (`pairHtExp`), for absolute exponents.
* **`step4Bound_heights_le`**: at the heights of Lemma 20, with `E = step4TransExp cH`,
  `step4Bound cH n n' (shellHt cO n n' b₀) (filterHt cO n n' b₀) (asmHt cO n n' b₀) PB BA ≤
  2^{E (n + n' + cO + 1)} (b₀ + 1)^E + PB + 2 BA`. The exponent `E` depends only on the constant
  `cH` of the [KB79] code (`cH = K.CH.c` in `start4_le`, `resume4_le`); the constant `cO` of
  [FSG23] enters only through the heights.
* `start4_le_closedForm`, `resume4_le_closedForm`: the fields `start4`, `resume4` of `SubTimeLe`
  for the Step 4 code with the bound in this form.

## Notes

* The constants come from the existential statements of `Cost/PolyB.lean` (they are not computed);
  `step4Const`, `step4Exp`, `asmHtExp`, `pairHtExp` and `step4TransExp` choose them.
* The growth analysis of the closure of `step4Bound` (`Cost/PolyB/Step4RD.lean`,
  `Cost/PolyB/Step4.lean`) finds no cost growing faster than the paper allows: every cost function
  of Step 4 is polynomial in its arguments, and the only exponential is the number
  `blockA n = 2 (2^n − 1)` of points per side (Lemma 2; the label pairs of the table loop number at
  most `(blockA n)²`), whose exponent is the dimension `n`.
-/

namespace SingleExponentialLIP.WordRAM.Step4Bounds

open Cslib.WordRAM Algorithm
open SingleExponentialLIP.Step4Bounds (asmHt pairHt)
open SingleExponentialLIP.ShellStepBounds (shellHt filterHt answerHt shellT shellHt_add_one_le)
open SingleExponentialLIP.WordRAM.ShellStepBounds (heightSize two_pow_le_heightSize
  filterHtClosed_arith filterHtExp filterHt_add_one_le)

/-! ### The domain of the closed form -/

/-- The size of the closed form on `(n, n', H, FH, AH)`: `2^{n + n'} (H + 1) (FH + 1) (AH + 1)`.
The dimensions `n`, `n'` are logarithmic in it, the heights `H`, `FH`, `AH` polynomial. -/
def step4ClosedSize (a : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1)

/-- `2^k ≤ step4ClosedSize a` for `k ≤ n + n'`. -/
theorem two_pow_le_step4ClosedSize (a : ℕ × ℕ × ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≤ a.1 + a.2.1) :
    2 ^ k ≤ step4ClosedSize a := by
  unfold step4ClosedSize
  calc 2 ^ k ≤ 2 ^ (a.1 + a.2.1) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- `1 ≤ step4ClosedSize a`. -/
theorem one_le_step4ClosedSize (a : ℕ × ℕ × ℕ × ℕ × ℕ) : 1 ≤ step4ClosedSize a :=
  Nat.one_le_two_pow.trans (two_pow_le_step4ClosedSize a (Nat.zero_le _))

/-- The dimension `n` is logarithmic in `step4ClosedSize`. -/
theorem logB_step4ClosedSize_fst : LogB step4ClosedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.1) :=
  LogB.of_two_pow_le fun a => two_pow_le_step4ClosedSize a (by omega)

/-- The dimension `n'` is logarithmic in `step4ClosedSize`. -/
theorem logB_step4ClosedSize_snd : LogB step4ClosedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.1) :=
  LogB.of_two_pow_le fun a => two_pow_le_step4ClosedSize a (by omega)

/-- The height `H` is polynomial in `step4ClosedSize`. -/
theorem polyB_step4ClosedSize_height :
    PolyB step4ClosedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.1) := by
  refine PolyB.of_le_size fun a => ?_
  unfold step4ClosedSize
  calc a.2.2.1 ≤ a.2.2.1 + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The height `FH` is polynomial in `step4ClosedSize`. -/
theorem polyB_step4ClosedSize_filter :
    PolyB step4ClosedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.2.1) := by
  refine PolyB.of_le_size fun a => ?_
  unfold step4ClosedSize
  calc a.2.2.2.1 ≤ a.2.2.2.1 + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _))
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The height `AH` is polynomial in `step4ClosedSize`. -/
theorem polyB_step4ClosedSize_asm :
    PolyB step4ClosedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ => a.2.2.2.2) := by
  refine PolyB.of_le_size fun a => ?_
  unfold step4ClosedSize
  calc a.2.2.2.2 ≤ a.2.2.2.2 + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2.1 + 1) * (a.2.2.2.2 + 1) :=
        Nat.le_mul_of_pos_left _
          (Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)) (Nat.succ_pos _))

/-- **`step4Bound` (at `PB = BA = 0`) is polynomial in `step4ClosedSize`**, for every constant
`cH`. -/
theorem step4Bound_polyB_step4ClosedSize (cH : ℕ) :
    PolyB step4ClosedSize (fun a : ℕ × ℕ × ℕ × ℕ × ℕ =>
      step4Bound cH a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 0 0) :=
  step4Bound_polyB cH logB_step4ClosedSize_fst logB_step4ClosedSize_snd.polyB
    polyB_step4ClosedSize_height polyB_step4ClosedSize_filter polyB_step4ClosedSize_asm
    (PolyB.const 0) (PolyB.const 0)

/-! ### The closed form of `step4Bound` -/

/-- **The closed form of `step4Bound`**: for every constant `cH` there are `A`, `e` with
`step4Bound cH n n' H FH AH PB BA ≤ A (2^{n + n'} (H + 1) (FH + 1) (AH + 1))^e + PB + 2 BA` for all
`n`, `n'`, `H`, `FH`, `AH`, `PB`, `BA`. -/
theorem step4Bound_closedForm_add (cH : ℕ) : ∃ A e : ℕ, ∀ n n' H FH AH PB BA : ℕ,
    step4Bound cH n n' H FH AH PB BA ≤
      A * (2 ^ (n + n') * (H + 1) * (FH + 1) * (AH + 1)) ^ e + PB + 2 * BA := by
  obtain ⟨A, e, h⟩ := step4Bound_polyB_step4ClosedSize cH
  refine ⟨A * 2 ^ e, e, fun n n' H FH AH PB BA => ?_⟩
  rw [step4Bound_eq_add]
  have h1 := h (n, n', H, FH, AH)
  have h2 : step4ClosedSize (n, n', H, FH, AH) + 1 ≤ 2 * step4ClosedSize (n, n', H, FH, AH) := by
    have := one_le_step4ClosedSize (n, n', H, FH, AH)
    omega
  have h3 : step4Bound cH n n' H FH AH 0 0 ≤
      A * 2 ^ e * (2 ^ (n + n') * (H + 1) * (FH + 1) * (AH + 1)) ^ e := by
    calc step4Bound cH n n' H FH AH 0 0 ≤ A * (step4ClosedSize (n, n', H, FH, AH) + 1) ^ e := h1
      _ ≤ A * (2 * step4ClosedSize (n, n', H, FH, AH)) ^ e :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left h2 e)
      _ = A * 2 ^ e * (2 ^ (n + n') * (H + 1) * (FH + 1) * (AH + 1)) ^ e := by
          rw [mul_pow]
          unfold step4ClosedSize
          ring
  exact Nat.add_le_add_right (Nat.add_le_add_right h3 _) _

/-- The constant `A` of the closed form of `step4Bound` (`step4Bound_closedForm_add`). -/
noncomputable def step4Const (cH : ℕ) : ℕ :=
  (step4Bound_closedForm_add cH).choose

/-- The exponent `e` of the closed form of `step4Bound` (`step4Bound_closedForm_add`). -/
noncomputable def step4Exp (cH : ℕ) : ℕ :=
  (step4Bound_closedForm_add cH).choose_spec.choose

/-- **The closed form of `step4Bound` with named constants**:
`step4Bound cH n n' H FH AH PB BA ≤ step4Const cH · (2^{n + n'} (H + 1) (FH + 1) (AH + 1))^e + PB +
2 BA`, `e = step4Exp cH`. -/
theorem step4Bound_le_closedForm (cH n n' H FH AH PB BA : ℕ) :
    step4Bound cH n n' H FH AH PB BA ≤
      step4Const cH * (2 ^ (n + n') * (H + 1) * (FH + 1) * (AH + 1)) ^ step4Exp cH + PB +
        2 * BA :=
  (step4Bound_closedForm_add cH).choose_spec.choose_spec n n' H FH AH PB BA

/-! ### The heights of Lemma 18's answers and of its pair cosets -/

/-- `Step4Bounds.asmHt c n n' b₀` as a function of the height `U = lipCallHt c n n' b₀` of the
lattice calls (`asmHt_eq_asmHtOf`; `2^54 shellT^82 (U + 1)` is `shellHt`). -/
def asmHtOf (c n n' U : ℕ) : ℕ :=
  2 ^ 54 * shellT c n n' ^ 82 * (U + 1) +
      answerGenHt n (answerFormHt n (2 ^ 54 * shellT c n n' ^ 82 * (U + 1))) +
    (blockA n * n' * (2 ^ 54 * shellT c n n' ^ 82 * (U + 1)) +
        cramerExp n' (2 ^ 54 * shellT c n n' ^ 82 * (U + 1)) +
      answerFormHt n (2 ^ 54 * shellT c n n' ^ 82 * (U + 1)) + 2)

/-- `asmHt` through `asmHtOf`. -/
theorem asmHt_eq_asmHtOf (c n n' b₀ : ℕ) :
    asmHt c n n' b₀ = asmHtOf c n n' (lipCallHt c n n' b₀) :=
  rfl

/-- `asmHtOf` is polynomial for logarithmic `c`, `n`, `n'` and polynomial `U`. -/
theorem asmHtOf_polyB {α : Type*} {sz : SizeFun α} {c n n' U : α → ℕ} (hc : LogB sz c)
    (hn : LogB sz n) (hn' : LogB sz n') (hU : PolyB sz U) :
    PolyB sz (fun x => asmHtOf (c x) (n x) (n' x) (U x)) := by
  unfold asmHtOf answerGenHt answerFormHt cramerExp shellT
  fun_prop

/-- `pairHt c n n' b₀` as a function of the height `U = lipCallHt c n n' b₀` of the lattice calls
(`pairHt_eq_pairHtOf`; the first summand is `answerHt`, the second `2 shellHt + 1`). -/
def pairHtOf (c n n' U : ℕ) : ℕ :=
  2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (U + 1) + (2 * (2 ^ 54 * shellT c n n' ^ 82 * (U + 1)) + 1)

/-- `pairHt` through `pairHtOf`. -/
theorem pairHt_eq_pairHtOf (c n n' b₀ : ℕ) :
    pairHt c n n' b₀ = pairHtOf c n n' (lipCallHt c n n' b₀) :=
  rfl

/-- `pairHtOf` is polynomial for logarithmic `c`, `n`, `n'` and polynomial `U`. -/
theorem pairHtOf_polyB {α : Type*} {sz : SizeFun α} {c n n' U : α → ℕ} (hc : LogB sz c)
    (hn : LogB sz n) (hn' : LogB sz n') (hU : PolyB sz U) :
    PolyB sz (fun x => pairHtOf (c x) (n x) (n' x) (U x)) := by
  unfold pairHtOf shellT
  fun_prop

/-- The coordinates `c`, `n`, `n'` are logarithmic in `heightSize`, and `U` polynomial. -/
theorem heightSize_classes :
    LogB heightSize (fun a : ℕ × ℕ × ℕ × ℕ => a.1) ∧
      LogB heightSize (fun a : ℕ × ℕ × ℕ × ℕ => a.2.1) ∧
      LogB heightSize (fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.1) ∧
      PolyB heightSize (fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.2) :=
  ⟨LogB.of_two_pow_le fun a => two_pow_le_heightSize a (by omega),
    LogB.of_two_pow_le fun a => two_pow_le_heightSize a (by omega),
    LogB.of_two_pow_le fun a => two_pow_le_heightSize a (by omega),
    PolyB.of_le_size fun a => by
      unfold heightSize
      calc a.2.2.2 ≤ a.2.2.2 + 1 := Nat.le_succ _
        _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2 + 1) :=
            Nat.le_mul_of_pos_left _ Nat.one_le_two_pow⟩

/-- **The height of Lemma 18's answers in single-exponential form**: there is an absolute `K` with
`asmHt c n n' b₀ + 1 ≤ 2^{K (n + n' + c + 1)} (b₀ + 1)^K`. -/
theorem asmHt_add_one_le_closed :
    ∃ K : ℕ, ∀ c n n' b₀ : ℕ,
      asmHt c n n' b₀ + 1 ≤ 2 ^ (K * (n + n' + c + 1)) * (b₀ + 1) ^ K := by
  obtain ⟨hc, hn, hn', hU⟩ := heightSize_classes
  obtain ⟨A, e, h⟩ := asmHtOf_polyB hc hn hn' hU
  refine ⟨A + 40 + 2001 * e, fun c n n' b₀ => ?_⟩
  have hU1 := lipCallHt_add_one_le c n n' b₀
  have h1 : asmHt c n n' b₀ ≤
      A * (2 ^ (c + n + n') * (lipCallHt c n n' b₀ + 1) + 1) ^ e := by
    rw [asmHt_eq_asmHtOf]
    exact h (c, n, n', lipCallHt c n n' b₀)
  have hs : n + n' + c + 1 = c + n + n' + 1 := by omega
  rw [hs] at hU1 ⊢
  have h2 := filterHtClosed_arith (A := A) (e := e) hU1
  omega

/-- The absolute exponent of `asmHt_add_one_le_closed`. -/
noncomputable def asmHtExp : ℕ :=
  asmHt_add_one_le_closed.choose

/-- **`asmHt c n n' b₀ + 1 ≤ 2^{asmHtExp (n + n' + c + 1)} (b₀ + 1)^{asmHtExp}`** (the height of
Lemma 18's answers at the executed Step 4 calls, `step4Asm_out_le`). -/
theorem asmHt_add_one_le (c n n' b₀ : ℕ) :
    asmHt c n n' b₀ + 1 ≤ 2 ^ (asmHtExp * (n + n' + c + 1)) * (b₀ + 1) ^ asmHtExp :=
  asmHt_add_one_le_closed.choose_spec c n n' b₀

/-- **The height of the pair cosets of Lemma 18's instances in single-exponential form**: there
is an absolute `K` with `pairHt c n n' b₀ + 1 ≤ 2^{K (n + n' + c + 1)} (b₀ + 1)^K`. -/
theorem pairHt_add_one_le_closed :
    ∃ K : ℕ, ∀ c n n' b₀ : ℕ,
      pairHt c n n' b₀ + 1 ≤ 2 ^ (K * (n + n' + c + 1)) * (b₀ + 1) ^ K := by
  obtain ⟨hc, hn, hn', hU⟩ := heightSize_classes
  obtain ⟨A, e, h⟩ := pairHtOf_polyB hc hn hn' hU
  refine ⟨A + 40 + 2001 * e, fun c n n' b₀ => ?_⟩
  have hU1 := lipCallHt_add_one_le c n n' b₀
  have h1 : pairHt c n n' b₀ ≤
      A * (2 ^ (c + n + n') * (lipCallHt c n n' b₀ + 1) + 1) ^ e := by
    rw [pairHt_eq_pairHtOf]
    exact h (c, n, n', lipCallHt c n n' b₀)
  have hs : n + n' + c + 1 = c + n + n' + 1 := by omega
  rw [hs] at hU1 ⊢
  have h2 := filterHtClosed_arith (A := A) (e := e) hU1
  omega

/-- The absolute exponent of `pairHt_add_one_le_closed`. -/
noncomputable def pairHtExp : ℕ :=
  pairHt_add_one_le_closed.choose

/-- **`pairHt c n n' b₀ + 1 ≤ 2^{pairHtExp (n + n' + c + 1)} (b₀ + 1)^{pairHtExp}`** (the height of
the pair cosets of the executed instances of Lemma 18, `step4Pair_facts`). -/
theorem pairHt_add_one_le (c n n' b₀ : ℕ) :
    pairHt c n n' b₀ + 1 ≤ 2 ^ (pairHtExp * (n + n' + c + 1)) * (b₀ + 1) ^ pairHtExp :=
  pairHt_add_one_le_closed.choose_spec c n n' b₀

/-! ### The Step 4 transitions at the heights of Lemma 20 -/

/-- The arithmetic of the Step 4 transitions at the heights of Lemma 20: for `m ≥ 1`,
`2^N ≤ 2^m`, `H + 1 ≤ 2^{2300 m} (b₀ + 1)`, `FH + 1 ≤ 2^{K m} (b₀ + 1)^K` and
`AH + 1 ≤ 2^{K' m} (b₀ + 1)^{K'}`, `A (2^N (H + 1) (FH + 1) (AH + 1))^e ≤ 2^{E m} (b₀ + 1)^E` with
`E = A + (2302 + K + K') e`. -/
theorem step4Closed_arith {A e K K' m N H FH AH b₀ : ℕ} (hm1 : 1 ≤ m) (hN : 2 ^ N ≤ 2 ^ m)
    (hH : H + 1 ≤ 2 ^ (2300 * m) * (b₀ + 1)) (hF : FH + 1 ≤ 2 ^ (K * m) * (b₀ + 1) ^ K)
    (hAH : AH + 1 ≤ 2 ^ (K' * m) * (b₀ + 1) ^ K') :
    A * (2 ^ N * (H + 1) * (FH + 1) * (AH + 1)) ^ e ≤
      2 ^ ((A + (2302 + K + K') * e) * m) * (b₀ + 1) ^ (A + (2302 + K + K') * e) := by
  have hX : 2 ^ N * (H + 1) * (FH + 1) * (AH + 1) ≤
      2 ^ ((2301 + K + K') * m) * (b₀ + 1) ^ (K + K' + 1) := by
    calc 2 ^ N * (H + 1) * (FH + 1) * (AH + 1) ≤
          2 ^ m * (2 ^ (2300 * m) * (b₀ + 1)) * (2 ^ (K * m) * (b₀ + 1) ^ K) *
            (2 ^ (K' * m) * (b₀ + 1) ^ K') :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hH) hF) hAH
      _ = 2 ^ ((2301 + K + K') * m) * (b₀ + 1) ^ (K + K' + 1) := by
          rw [show (2301 + K + K') * m = m + 2300 * m + K * m + K' * m by ring,
            show K + K' + 1 = 1 + K + K' by ring]
          simp only [pow_add, pow_one]
          ring
  have hA : A ≤ 2 ^ (A * m) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hm1))
  have hb : 1 ≤ b₀ + 1 := Nat.succ_pos _
  have hE1 : A + (2301 + K + K') * e ≤ A + (2302 + K + K') * e := by
    have := Nat.mul_le_mul_right e (show 2301 + K + K' ≤ 2302 + K + K' by omega)
    omega
  have hE2 : (K + K' + 1) * e ≤ A + (2302 + K + K') * e := by
    have := Nat.mul_le_mul_right e (show K + K' + 1 ≤ 2302 + K + K' by omega)
    omega
  calc A * (2 ^ N * (H + 1) * (FH + 1) * (AH + 1)) ^ e ≤
        2 ^ (A * m) * (2 ^ ((2301 + K + K') * m) * (b₀ + 1) ^ (K + K' + 1)) ^ e :=
        Nat.mul_le_mul hA (Nat.pow_le_pow_left hX e)
    _ = 2 ^ ((A + (2301 + K + K') * e) * m) * (b₀ + 1) ^ ((K + K' + 1) * e) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        ring
    _ ≤ 2 ^ ((A + (2302 + K + K') * e) * m) * (b₀ + 1) ^ (A + (2302 + K + K') * e) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m hE1))
          (Nat.pow_le_pow_right hb hE2)

/-- The exponent of the Step 4 transitions in single-exponential form:
`step4Const + (2302 + filterHtExp + asmHtExp) step4Exp`. It depends only on the constant `cH` of
the [KB79] code. -/
noncomputable def step4TransExp (cH : ℕ) : ℕ :=
  step4Const cH + (2302 + filterHtExp + asmHtExp) * step4Exp cH

/-- **The Step 4 bound at the heights of Lemma 20, in single-exponential form**: with
`H = shellHt cO n n' b₀`, `FH = filterHt cO n n' b₀`, `AH = asmHt cO n n' b₀` and
`E = step4TransExp cH`, `step4Bound cH n n' H FH AH PB BA ≤ 2^{E (n + n' + cO + 1)} (b₀ + 1)^E +
PB + 2 BA`. -/
theorem step4Bound_heights_le (cH cO n n' b₀ PB BA : ℕ) :
    step4Bound cH n n' (shellHt cO n n' b₀) (filterHt cO n n' b₀) (asmHt cO n n' b₀) PB BA ≤
      2 ^ (step4TransExp cH * (n + n' + cO + 1)) * (b₀ + 1) ^ step4TransExp cH + PB + 2 * BA := by
  have h1 := step4Bound_le_closedForm cH n n' (shellHt cO n n' b₀) (filterHt cO n n' b₀)
    (asmHt cO n n' b₀) PB BA
  have h2 := step4Closed_arith (A := step4Const cH) (e := step4Exp cH)
    (by omega : 1 ≤ n + n' + cO + 1)
    (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (n + n') ≤ 2 ^ (n + n' + cO + 1))
    (shellHt_add_one_le cO n n' b₀) (filterHt_add_one_le cO n n' b₀) (asmHt_add_one_le cO n n' b₀)
  unfold step4TransExp
  omega

/-! ### The fields of `SubTimeLe` for Step 4 in closed form -/

variable {n n' : ℕ} {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The field `start4` of `SubTimeLe` in closed form** for the Step 4 code
`Step4CoW.coRepTransitionCode G G' K`: every executed start of Step 4 takes at most
`2^{E (n + n' + SO.c + 1)} (b₀ + 1)^E + PB + 2 BA` instructions, `E = step4TransExp K.CH.c`. -/
theorem start4_le_closedForm (K : Step4CoW.Codes BS PF MO O) (hG : G.PosDef) (hG' : G'.PosDef)
    {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀)
    (w PB BA : ℕ) :
    ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) (W : List (Vec n))
      (W' : List (Vec n')),
      LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
      branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' →
      (Step4CoW.coRepTransitionCode G G' K).startTime w (D, X, X', W, W') ≤
        2 ^ (step4TransExp K.CH.c * (n + n' + SO.c + 1)) * (b₀ + 1) ^ step4TransExp K.CH.c + PB +
          2 * BA :=
  fun D X ρ X' ρ' W W' h hbr =>
    (start4_le K hG hG' h2 hGH hGH' w PB BA D X ρ X' ρ' W W' h hbr).trans
      (step4Bound_heights_le K.CH.c SO.c n n' b₀ PB BA)

/-- **The field `resume4` of `SubTimeLe` in closed form** for the Step 4 code
`Step4CoW.coRepTransitionCode G G' K`, under the hypotheses of `resume4_le`: every executed resume
of Step 4 takes at most `2^{E (n + n' + SO.c + 1)} (b₀ + 1)^E + PB + 2 BA` instructions,
`E = step4TransExp K.CH.c`. -/
theorem resume4_le_closedForm (K : Step4CoW.Codes BS PF MO O) (hPV : PF.ValidOut)
    (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {PB BA : ℕ}
    (hPB : WordRAM.ShellStepBounds.ShellPointFilterTimeLe K.P w G G' SO.c b₀ PB)
    (hBA : AsmTimeLe K w VO GO SO G G' BA) :
    ∀ (r'' : Req n n') (s : (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').σ) (a : Ans n n'),
      LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
        (Sum.inr (Sum.inr (Sum.inl s))) a →
      (Step4CoW.coRepTransitionCode G G' K).resumeTime w s a ≤
        2 ^ (step4TransExp K.CH.c * (n + n' + SO.c + 1)) * (b₀ + 1) ^ step4TransExp K.CH.c + PB +
          2 * BA :=
  fun r'' s a h =>
    (resume4_le K hPV hPF hG hG' h2 hGH hGH' w hPB hBA r'' s a h).trans
      (step4Bound_heights_le K.CH.c SO.c n n' b₀ PB BA)

end SingleExponentialLIP.WordRAM.Step4Bounds
