import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Growth classes of cost bounds: logarithmic, polynomial and single-exponential in a size

The running time of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* (Theorem 1) is `2^{O(n)} poly(b)`. On the word RAM its cost bounds are
explicit compositions of the library's cost functions (`WordRAM/…`), evaluated at size parameters:
dimensions and ranks (which occur in exponents, as in the `2 (2^r − 1)` relevant vectors of
Lemma 2), list lengths, digit lengths and heights (polynomial), and magnitude bounds such as
Bareiss' and the Hermite normal form's entry bounds (single-exponential, used only through
`Nat.log`, digit lengths or bit lengths). This file sets up the growth classes in which such
compositions are put in closed form, and the automation that does it.

## Main definitions

For a domain `α` with a size function `sz : α → ℕ` (`SizeFun α`) and `f : α → ℕ`:

* `LogB sz f`: `f a ≤ A (⌊log₂ (sz a)⌋ + 1)` for some `A`; dimensions and ranks.
* `PolyB sz f`: `f a ≤ A (sz a + 1)^e` for some `A`, `e`; running times.
* `ExpB sz f`: `f a ≤ 2^{A (sz a + 1)^e}` for some `A`, `e`; magnitude bounds.

## Main results

* Inclusions `LogB → PolyB → ExpB` (`LogB.polyB`, `PolyB.expB`, `LogB.expB`), monotonicity
  (`LogB.mono`, …), and change of size (`PolyB.of_size_le`, …, for a size polynomial in another).
* Closure lemmas for each class: constants, functions bounded by the size (`PolyB.of_le_size`,
  `LogB.of_two_pow_le`, `ExpB.of_le_two_pow`), `+`, truncated `-`, `/`, `min`, `max`, `ite`; `*` and
  `^` with a constant exponent for `PolyB` and `ExpB` (only multiplication by a constant for `LogB`:
  `⌊log₂ s⌋²` is not `O(log s)`); `ExpB.pow` (`ExpB ^ PolyB`); finite sums of length in `PolyB`
  (`PolyB.finset_sum`, `PolyB.sum_range`, `PolyB.list_sum`, the `ExpB` versions, and `LogB` sums of
  constant length).
* The transitions between the classes: `b^LogB ⊆ PolyB` (`PolyB.const_pow`), `b^PolyB ⊆ ExpB`
  (`ExpB.const_pow`); `Nat.log b` and `Nat.clog b` take `ExpB` to `PolyB` (`PolyB.log`,
  `PolyB.clog`) and `PolyB` to `LogB` (`LogB.log`, `LogB.clog`); the factorial takes `PolyB` to
  `ExpB` (`ExpB.factorial`); `Int.toNat` of a cast (`PolyB.toNat_natCast`, …).

## Automation

`LogB`, `PolyB` and `ExpB` are registered as `fun_prop` function properties, and the closure and
transition lemmas as `fun_prop` theorems (in compositional form). A goal such as
`PolyB sz (fun a => 2 ^ (c * r a) * (c * (s a + 1)) ^ c)` with `LogB sz r` and `PolyB sz s` in the
context is proved by `fun_prop`: it decomposes the expression, picks the lemma whose varying
arguments match (for `x ^ y`: `PolyB.pow` when only the base varies, `PolyB.const_pow` when only the
exponent varies, `ExpB.pow` when both do), and uses the inclusions (`LogB → PolyB → ExpB`, closed
under composition so that one transition step suffices) for hypotheses of a smaller class. A cost
function `F` gets a compositional lemma `PolyB sz g₁ → … → PolyB sz (fun a => F (g₁ a) … (gₖ a))`
(with `LogB` hypotheses for arguments in exponents and an `ExpB` conclusion for magnitude bounds),
proved by `unfold F; fun_prop` and tagged `@[fun_prop]` (unless `F` is reducible, see below), so
the lemmas compose (`Cost/PolyB/*.lean`).

## Implementation notes

* `SizeFun α` is an abbreviation for `α → ℕ`. `fun_prop` takes the first explicit argument whose
  type is syntactically a function type as the function a property talks about; with
  `sz : α → ℕ` that would be the size, not `f`. Any `α → ℕ` can be passed as a `SizeFun α`.
* The classes only bound `f` from above; they are closed under taking smaller functions
  (`PolyB.mono`), which handles truncated subtraction, division and `min`.
* For `min f g`, only `min_left` (a bound on `f`) is a `fun_prop` lemma, and `f - g`, `f / g` need a
  bound on `f` only: then `fun_prop` proves a bound on such an expression in one determined way, and
  a compositional lemma whose hypotheses are inferred by the same rules (`docs/tools/costpoly-gen`)
  uses all of them. `min_right` is available for direct use.
* A lemma about a reducible definition (an `abbrev`) should not be tagged `@[fun_prop]`: `fun_prop`
  registers a theorem under the head symbol of its statement after unfolding reducible definitions
  (`HMul.hMul`, …), where it would be tried, and fail, on every product. `fun_prop` unfolds
  reducible definitions in goals itself.
-/

namespace SingleExponentialLIP

/-- A size function on a domain `α`. It is an abbreviation for `α → ℕ`, with its own name so that
`fun_prop` takes the second explicit argument `f` of `PolyB sz f` (not `sz`) as the function the
property is about. -/
abbrev SizeFun (α : Type*) : Type _ := α → ℕ

variable {α : Type*}

/-- `f` grows at most logarithmically in the size: `f a ≤ A (⌊log₂ (sz a)⌋ + 1)` for a constant
`A`. Dimensions and ranks, which occur in exponents, are bounded in this class. -/
@[fun_prop]
def LogB (sz : SizeFun α) (f : α → ℕ) : Prop :=
  ∃ A, ∀ a, f a ≤ A * (Nat.log 2 (sz a) + 1)

/-- `f` grows at most polynomially in the size: `f a ≤ A (sz a + 1)^e` for constants `A`, `e`. -/
@[fun_prop]
def PolyB (sz : SizeFun α) (f : α → ℕ) : Prop :=
  ∃ A e, ∀ a, f a ≤ A * (sz a + 1) ^ e

/-- `f` grows at most single-exponentially in the size: `f a ≤ 2^{A (sz a + 1)^e}` for constants
`A`, `e`. Magnitude bounds (used only through logarithms or bit lengths) are bounded in this
class. -/
@[fun_prop]
def ExpB (sz : SizeFun α) (f : α → ℕ) : Prop :=
  ∃ A e, ∀ a, f a ≤ 2 ^ (A * (sz a + 1) ^ e)

/-! ### Arithmetic facts -/

/-- `2^{⌊log₂ s⌋} ≤ s + 1`. -/
theorem polyB_two_pow_log_le (s : ℕ) : 2 ^ Nat.log 2 s ≤ s + 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact (Nat.pow_log_le_self 2 hs.ne').trans (Nat.le_succ s)

/-- `s + 1 ≤ 2^{⌊log₂ s⌋ + 1}`. -/
theorem polyB_succ_le_two_pow_log (s : ℕ) : s + 1 ≤ 2 ^ (Nat.log 2 s + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) s

/-- `2^{⌊log₂ s⌋ + 1} ≤ 2 (s + 1)`. -/
theorem polyB_two_pow_log_succ_le (s : ℕ) : 2 ^ (Nat.log 2 s + 1) ≤ 2 * (s + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (polyB_two_pow_log_le s)

/-- `b^k ≤ 2^{(⌊log₂ b⌋ + 1) k}`. -/
theorem polyB_pow_le_two_pow (b k : ℕ) : b ^ k ≤ 2 ^ ((Nat.log 2 b + 1) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) b).le k

/-- `⌊log_b n⌋ ≤ ⌊log₂ n⌋` for every base `b` (the logarithm vanishes for `b ≤ 1`). -/
theorem polyB_log_le_log_two (b n : ℕ) : Nat.log b n ≤ Nat.log 2 n := by
  rcases Nat.lt_or_ge b 2 with hb | hb
  · rw [Nat.log_of_left_le_one (by omega)]
    exact Nat.zero_le _
  · exact Nat.log_anti_left (by norm_num) hb

/-- `⌈log_b n⌉ ≤ ⌊log₂ n⌋ + 1` for every base `b` (the logarithm vanishes for `b ≤ 1`). -/
theorem polyB_clog_le_log_two_add_one (b n : ℕ) : Nat.clog b n ≤ Nat.log 2 n + 1 := by
  rcases Nat.lt_or_ge b 2 with hb | hb
  · rw [Nat.clog_of_left_le_one (by omega)]
    exact Nat.zero_le _
  · exact (Nat.clog_anti_left (by norm_num) hb).trans
      (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) n).le)

/-- `(s + 1)^e ≤ (s + 1)^{e + d}`. -/
theorem polyB_pow_le_pow_add (s e d : ℕ) : (s + 1) ^ e ≤ (s + 1) ^ (e + d) :=
  Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.le_add_right e d)

/-- `(s + 1)^d ≤ (s + 1)^{e + d}`. -/
theorem polyB_pow_le_pow_add' (s e d : ℕ) : (s + 1) ^ d ≤ (s + 1) ^ (e + d) :=
  Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.le_add_left d e)

variable {sz : SizeFun α} {f g : α → ℕ}

/-! ### Monotonicity and inclusions -/

/-- `LogB` is closed under smaller functions. -/
theorem LogB.mono (hg : LogB sz g) (h : ∀ a, f a ≤ g a) : LogB sz f := by
  obtain ⟨A, hA⟩ := hg
  exact ⟨A, fun a => (h a).trans (hA a)⟩

/-- `PolyB` is closed under smaller functions. -/
theorem PolyB.mono (hg : PolyB sz g) (h : ∀ a, f a ≤ g a) : PolyB sz f := by
  obtain ⟨A, e, hA⟩ := hg
  exact ⟨A, e, fun a => (h a).trans (hA a)⟩

/-- `ExpB` is closed under smaller functions. -/
theorem ExpB.mono (hg : ExpB sz g) (h : ∀ a, f a ≤ g a) : ExpB sz f := by
  obtain ⟨A, e, hA⟩ := hg
  exact ⟨A, e, fun a => (h a).trans (hA a)⟩

/-- Logarithmic functions are polynomial. -/
@[fun_prop]
theorem LogB.polyB (hf : LogB sz f) : PolyB sz f := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨A, 1, fun a => (hA a).trans ?_⟩
  rw [pow_one]
  exact Nat.mul_le_mul_left A (Nat.add_le_add_right (Nat.log_le_self 2 _) 1)

/-- Polynomial functions are single-exponential. -/
@[fun_prop]
theorem PolyB.expB (hf : PolyB sz f) : ExpB sz f := by
  obtain ⟨A, e, hA⟩ := hf
  exact ⟨A, e, fun a => (hA a).trans Nat.lt_two_pow_self.le⟩

/-- Logarithmic functions are single-exponential. -/
@[fun_prop]
theorem LogB.expB (hf : LogB sz f) : ExpB sz f :=
  hf.polyB.expB

/-! ### Constants and functions bounded by the size -/

/-- Constants are logarithmic. -/
@[fun_prop]
theorem LogB.const (c : ℕ) : LogB sz (fun _ => c) :=
  ⟨c, fun _ => Nat.le_mul_of_pos_right c (Nat.succ_pos _)⟩

/-- Constants are polynomial. -/
@[fun_prop]
theorem PolyB.const (c : ℕ) : PolyB sz (fun _ => c) :=
  ⟨c, 0, fun _ => by rw [pow_zero, mul_one]⟩

/-- Constants are single-exponential. -/
@[fun_prop]
theorem ExpB.const (c : ℕ) : ExpB sz (fun _ => c) :=
  ⟨c, 0, fun _ => by rw [pow_zero, mul_one]; exact Nat.lt_two_pow_self.le⟩

/-- A function bounded by `⌊log₂ (sz a)⌋` is logarithmic. -/
theorem LogB.of_le_log (h : ∀ a, f a ≤ Nat.log 2 (sz a)) : LogB sz f :=
  ⟨1, fun a => by rw [one_mul]; exact (h a).trans (Nat.le_succ _)⟩

/-- A function with `2^{f a} ≤ sz a` is logarithmic (for example a dimension `n` for a size
containing the factor `2^n`). -/
theorem LogB.of_two_pow_le (h : ∀ a, 2 ^ f a ≤ sz a) : LogB sz f :=
  LogB.of_le_log fun a => Nat.le_log_of_pow_le (by norm_num) (h a)

/-- A function bounded by the size is polynomial. -/
theorem PolyB.of_le_size (h : ∀ a, f a ≤ sz a) : PolyB sz f :=
  ⟨1, 1, fun a => by rw [one_mul, pow_one]; exact (h a).trans (Nat.le_succ _)⟩

/-- The size is polynomial in itself. -/
theorem PolyB.size : PolyB sz sz :=
  PolyB.of_le_size fun _ => le_rfl

/-- A function bounded by `2^{sz a}` is single-exponential. -/
theorem ExpB.of_le_two_pow (h : ∀ a, f a ≤ 2 ^ sz a) : ExpB sz f :=
  ⟨1, 1, fun a =>
    (h a).trans (Nat.pow_le_pow_right (by norm_num) (by rw [one_mul, pow_one]; omega))⟩

/-! ### Sums -/

/-- Sums of logarithmic functions are logarithmic. -/
@[fun_prop]
theorem LogB.add (hf : LogB sz f) (hg : LogB sz g) : LogB sz (fun a => f a + g a) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun a => by rw [add_mul]; exact Nat.add_le_add (hA a) (hB a)⟩

/-- Sums of polynomial functions are polynomial. -/
@[fun_prop]
theorem PolyB.add (hf : PolyB sz f) (hg : PolyB sz g) : PolyB sz (fun a => f a + g a) := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, d, hB⟩ := hg
  refine ⟨A + B, e + d, fun a => ?_⟩
  calc f a + g a ≤ A * (sz a + 1) ^ e + B * (sz a + 1) ^ d := Nat.add_le_add (hA a) (hB a)
    _ ≤ A * (sz a + 1) ^ (e + d) + B * (sz a + 1) ^ (e + d) :=
        Nat.add_le_add (Nat.mul_le_mul_left A (polyB_pow_le_pow_add _ e d))
          (Nat.mul_le_mul_left B (polyB_pow_le_pow_add' _ e d))
    _ = (A + B) * (sz a + 1) ^ (e + d) := (add_mul A B _).symm

/-- Sums of single-exponential functions are single-exponential. -/
@[fun_prop]
theorem ExpB.add (hf : ExpB sz f) (hg : ExpB sz g) : ExpB sz (fun a => f a + g a) := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, d, hB⟩ := hg
  refine ⟨A + B + 1, e + d, fun a => ?_⟩
  have h1 := polyB_pow_le_pow_add (sz a) e d
  have h2 := polyB_pow_le_pow_add' (sz a) e d
  have h3 : 1 ≤ (sz a + 1) ^ (e + d) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hX : A * (sz a + 1) ^ e + B * (sz a + 1) ^ d + 1 ≤ (A + B + 1) * (sz a + 1) ^ (e + d) := by
    calc A * (sz a + 1) ^ e + B * (sz a + 1) ^ d + 1 ≤
        A * (sz a + 1) ^ (e + d) + B * (sz a + 1) ^ (e + d) + 1 * (sz a + 1) ^ (e + d) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A h1) (Nat.mul_le_mul_left B h2))
            (by rw [one_mul]; exact h3)
      _ = (A + B + 1) * (sz a + 1) ^ (e + d) := by ring
  calc f a + g a ≤ 2 ^ (A * (sz a + 1) ^ e) + 2 ^ (B * (sz a + 1) ^ d) :=
        Nat.add_le_add (hA a) (hB a)
    _ ≤ 2 ^ (A * (sz a + 1) ^ e + B * (sz a + 1) ^ d) +
        2 ^ (A * (sz a + 1) ^ e + B * (sz a + 1) ^ d) :=
        Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
    _ = 2 ^ (A * (sz a + 1) ^ e + B * (sz a + 1) ^ d + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ ((A + B + 1) * (sz a + 1) ^ (e + d)) := Nat.pow_le_pow_right (by norm_num) hX

/-! ### Products and powers -/

/-- A constant times a logarithmic function is logarithmic. -/
@[fun_prop]
theorem LogB.const_mul (c : ℕ) (hf : LogB sz f) : LogB sz (fun a => c * f a) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨c * A, fun a => by rw [mul_assoc]; exact Nat.mul_le_mul_left c (hA a)⟩

/-- A logarithmic function times a constant is logarithmic. -/
@[fun_prop]
theorem LogB.mul_const (c : ℕ) (hf : LogB sz f) : LogB sz (fun a => f a * c) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨c * A, fun a => ?_⟩
  calc f a * c ≤ A * (Nat.log 2 (sz a) + 1) * c := Nat.mul_le_mul_right c (hA a)
    _ = c * A * (Nat.log 2 (sz a) + 1) := by ring

/-- Products of polynomial functions are polynomial. -/
@[fun_prop]
theorem PolyB.mul (hf : PolyB sz f) (hg : PolyB sz g) : PolyB sz (fun a => f a * g a) := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, d, hB⟩ := hg
  refine ⟨A * B, e + d, fun a => ?_⟩
  calc f a * g a ≤ A * (sz a + 1) ^ e * (B * (sz a + 1) ^ d) := Nat.mul_le_mul (hA a) (hB a)
    _ = A * B * (sz a + 1) ^ (e + d) := by rw [pow_add]; ring

/-- Products of single-exponential functions are single-exponential. -/
@[fun_prop]
theorem ExpB.mul (hf : ExpB sz f) (hg : ExpB sz g) : ExpB sz (fun a => f a * g a) := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, d, hB⟩ := hg
  refine ⟨A + B, e + d, fun a => ?_⟩
  have hX : A * (sz a + 1) ^ e + B * (sz a + 1) ^ d ≤ (A + B) * (sz a + 1) ^ (e + d) := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left A (polyB_pow_le_pow_add _ e d))
      (Nat.mul_le_mul_left B (polyB_pow_le_pow_add' _ e d))
  calc f a * g a ≤ 2 ^ (A * (sz a + 1) ^ e) * 2 ^ (B * (sz a + 1) ^ d) :=
        Nat.mul_le_mul (hA a) (hB a)
    _ = 2 ^ (A * (sz a + 1) ^ e + B * (sz a + 1) ^ d) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((A + B) * (sz a + 1) ^ (e + d)) := Nat.pow_le_pow_right (by norm_num) hX

/-- A polynomial function to a constant power is polynomial. -/
@[fun_prop]
theorem PolyB.pow (hf : PolyB sz f) (k : ℕ) : PolyB sz (fun a => f a ^ k) := by
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨A ^ k, e * k, fun a => ?_⟩
  calc f a ^ k ≤ (A * (sz a + 1) ^ e) ^ k := Nat.pow_le_pow_left (hA a) k
    _ = A ^ k * (sz a + 1) ^ (e * k) := by rw [mul_pow, pow_mul]

/-- A single-exponential function to a polynomial power is single-exponential. -/
@[fun_prop]
theorem ExpB.pow (hf : ExpB sz f) (hg : PolyB sz g) : ExpB sz (fun a => f a ^ g a) := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, d, hB⟩ := hg
  refine ⟨A * B, e + d, fun a => ?_⟩
  calc f a ^ g a ≤ (2 ^ (A * (sz a + 1) ^ e)) ^ g a := Nat.pow_le_pow_left (hA a) _
    _ = 2 ^ (A * (sz a + 1) ^ e * g a) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (A * B * (sz a + 1) ^ (e + d)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc A * (sz a + 1) ^ e * g a ≤ A * (sz a + 1) ^ e * (B * (sz a + 1) ^ d) :=
              Nat.mul_le_mul_left _ (hB a)
          _ = A * B * (sz a + 1) ^ (e + d) := by rw [pow_add]; ring

/-- **`b^LogB ⊆ PolyB`**: a constant to a logarithmic power is polynomial
(`2^{A (⌊log₂ s⌋ + 1)} ≤ (2 (s + 1))^A`). -/
@[fun_prop]
theorem PolyB.const_pow (b : ℕ) (hg : LogB sz g) : PolyB sz (fun a => b ^ g a) := by
  obtain ⟨A, hA⟩ := hg
  refine ⟨2 ^ ((Nat.log 2 b + 1) * A), (Nat.log 2 b + 1) * A, fun a => ?_⟩
  calc b ^ g a ≤ 2 ^ ((Nat.log 2 b + 1) * g a) := polyB_pow_le_two_pow b (g a)
    _ ≤ 2 ^ ((Nat.log 2 b + 1) * (A * (Nat.log 2 (sz a) + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (hA a))
    _ = (2 ^ (Nat.log 2 (sz a) + 1)) ^ ((Nat.log 2 b + 1) * A) := by
        rw [← pow_mul]
        congr 1
        ring
    _ ≤ (2 * (sz a + 1)) ^ ((Nat.log 2 b + 1) * A) :=
        Nat.pow_le_pow_left (polyB_two_pow_log_succ_le (sz a)) _
    _ = 2 ^ ((Nat.log 2 b + 1) * A) * (sz a + 1) ^ ((Nat.log 2 b + 1) * A) := mul_pow _ _ _

/-- **`b^PolyB ⊆ ExpB`**: a constant to a polynomial power is single-exponential. -/
@[fun_prop]
theorem ExpB.const_pow (b : ℕ) (hg : PolyB sz g) : ExpB sz (fun a => b ^ g a) := by
  obtain ⟨A, e, hA⟩ := hg
  refine ⟨(Nat.log 2 b + 1) * A, e, fun a => ?_⟩
  calc b ^ g a ≤ 2 ^ ((Nat.log 2 b + 1) * g a) := polyB_pow_le_two_pow b (g a)
    _ ≤ 2 ^ ((Nat.log 2 b + 1) * A * (sz a + 1) ^ e) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (hA a)

/-! ### Truncated subtraction, division, `min`, `max`, `ite` -/

/-- `LogB` is closed under truncated subtraction (of anything). -/
@[fun_prop]
theorem LogB.sub (hf : LogB sz f) : LogB sz (fun a => f a - g a) :=
  hf.mono fun _ => Nat.sub_le _ _

/-- `PolyB` is closed under truncated subtraction (of anything). -/
@[fun_prop]
theorem PolyB.sub (hf : PolyB sz f) : PolyB sz (fun a => f a - g a) :=
  hf.mono fun _ => Nat.sub_le _ _

/-- `ExpB` is closed under truncated subtraction (of anything). -/
@[fun_prop]
theorem ExpB.sub (hf : ExpB sz f) : ExpB sz (fun a => f a - g a) :=
  hf.mono fun _ => Nat.sub_le _ _

/-- `LogB` is closed under division (by anything). -/
@[fun_prop]
theorem LogB.div (hf : LogB sz f) : LogB sz (fun a => f a / g a) :=
  hf.mono fun _ => Nat.div_le_self _ _

/-- `PolyB` is closed under division (by anything). -/
@[fun_prop]
theorem PolyB.div (hf : PolyB sz f) : PolyB sz (fun a => f a / g a) :=
  hf.mono fun _ => Nat.div_le_self _ _

/-- `ExpB` is closed under division (by anything). -/
@[fun_prop]
theorem ExpB.div (hf : ExpB sz f) : ExpB sz (fun a => f a / g a) :=
  hf.mono fun _ => Nat.div_le_self _ _

/-- `min f g` is logarithmic if `f` is. -/
@[fun_prop]
theorem LogB.min_left (hf : LogB sz f) : LogB sz (fun a => min (f a) (g a)) :=
  hf.mono fun _ => min_le_left _ _

/-- `min f g` is logarithmic if `g` is (not a `fun_prop` lemma, see the implementation notes). -/
theorem LogB.min_right (hg : LogB sz g) : LogB sz (fun a => min (f a) (g a)) :=
  hg.mono fun _ => min_le_right _ _

/-- `min f g` is polynomial if `f` is. -/
@[fun_prop]
theorem PolyB.min_left (hf : PolyB sz f) : PolyB sz (fun a => min (f a) (g a)) :=
  hf.mono fun _ => min_le_left _ _

/-- `min f g` is polynomial if `g` is (not a `fun_prop` lemma, see the implementation notes). -/
theorem PolyB.min_right (hg : PolyB sz g) : PolyB sz (fun a => min (f a) (g a)) :=
  hg.mono fun _ => min_le_right _ _

/-- `min f g` is single-exponential if `f` is. -/
@[fun_prop]
theorem ExpB.min_left (hf : ExpB sz f) : ExpB sz (fun a => min (f a) (g a)) :=
  hf.mono fun _ => min_le_left _ _

/-- `min f g` is single-exponential if `g` is (not a `fun_prop` lemma, see the implementation
notes). -/
theorem ExpB.min_right (hg : ExpB sz g) : ExpB sz (fun a => min (f a) (g a)) :=
  hg.mono fun _ => min_le_right _ _

/-- `max` of logarithmic functions is logarithmic. -/
@[fun_prop]
theorem LogB.max (hf : LogB sz f) (hg : LogB sz g) : LogB sz (fun a => max (f a) (g a)) :=
  (hf.add hg).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- `max` of polynomial functions is polynomial. -/
@[fun_prop]
theorem PolyB.max (hf : PolyB sz f) (hg : PolyB sz g) : PolyB sz (fun a => max (f a) (g a)) :=
  (hf.add hg).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- `max` of single-exponential functions is single-exponential. -/
@[fun_prop]
theorem ExpB.max (hf : ExpB sz f) (hg : ExpB sz g) : ExpB sz (fun a => max (f a) (g a)) :=
  (hf.add hg).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- A conditional between logarithmic functions is logarithmic. -/
@[fun_prop]
theorem LogB.ite {p : α → Prop} [DecidablePred p] (hf : LogB sz f) (hg : LogB sz g) :
    LogB sz (fun a => if p a then f a else g a) :=
  (hf.add hg).mono fun a => by split_ifs <;> omega

/-- A conditional between polynomial functions is polynomial. -/
@[fun_prop]
theorem PolyB.ite {p : α → Prop} [DecidablePred p] (hf : PolyB sz f) (hg : PolyB sz g) :
    PolyB sz (fun a => if p a then f a else g a) :=
  (hf.add hg).mono fun a => by split_ifs <;> omega

/-- A conditional between single-exponential functions is single-exponential. -/
@[fun_prop]
theorem ExpB.ite {p : α → Prop} [DecidablePred p] (hf : ExpB sz f) (hg : ExpB sz g) :
    ExpB sz (fun a => if p a then f a else g a) :=
  (hf.add hg).mono fun a => by split_ifs <;> omega

/-! ### Logarithms and factorials -/

/-- **`log ExpB ⊆ PolyB`**: the logarithm (any base) of a single-exponential function is
polynomial. -/
@[fun_prop]
theorem PolyB.log (b : ℕ) (hf : ExpB sz f) : PolyB sz (fun a => Nat.log b (f a)) := by
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨A, e, fun a => (polyB_log_le_log_two b (f a)).trans ?_⟩
  calc Nat.log 2 (f a) ≤ Nat.log 2 (2 ^ (A * (sz a + 1) ^ e)) := Nat.log_mono_right (hA a)
    _ = A * (sz a + 1) ^ e := Nat.log_pow (by norm_num) _

/-- The logarithm (any base) of a single-exponential function is single-exponential. -/
@[fun_prop]
theorem ExpB.log (b : ℕ) (hf : ExpB sz f) : ExpB sz (fun a => Nat.log b (f a)) :=
  (PolyB.log b hf).expB

/-- **`log PolyB ⊆ LogB`**: the logarithm (any base) of a polynomial function is logarithmic
(`⌊log₂ (A (s + 1)^e)⌋ ≤ ⌊log₂ A⌋ + 1 + e (⌊log₂ s⌋ + 1)`). -/
@[fun_prop]
theorem LogB.log (b : ℕ) (hf : PolyB sz f) : LogB sz (fun a => Nat.log b (f a)) := by
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨Nat.log 2 A + 1 + e, fun a => (polyB_log_le_log_two b (f a)).trans ?_⟩
  have h3 : f a ≤ 2 ^ (Nat.log 2 A + 1 + (Nat.log 2 (sz a) + 1) * e) := by
    calc f a ≤ A * (sz a + 1) ^ e := hA a
      _ ≤ 2 ^ (Nat.log 2 A + 1) * (2 ^ (Nat.log 2 (sz a) + 1)) ^ e :=
          Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by norm_num) A).le
            (Nat.pow_le_pow_left (polyB_succ_le_two_pow_log (sz a)) e)
      _ = 2 ^ (Nat.log 2 A + 1 + (Nat.log 2 (sz a) + 1) * e) := by rw [← pow_mul, ← pow_add]
  calc Nat.log 2 (f a) ≤ Nat.log 2 (2 ^ (Nat.log 2 A + 1 + (Nat.log 2 (sz a) + 1) * e)) :=
        Nat.log_mono_right h3
    _ = Nat.log 2 A + 1 + (Nat.log 2 (sz a) + 1) * e := Nat.log_pow (by norm_num) _
    _ ≤ (Nat.log 2 A + 1) * (Nat.log 2 (sz a) + 1) + (Nat.log 2 (sz a) + 1) * e :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
    _ = (Nat.log 2 A + 1 + e) * (Nat.log 2 (sz a) + 1) := by ring

/-- **`clog ExpB ⊆ PolyB`**: the upper logarithm (any base) of a single-exponential function is
polynomial. -/
@[fun_prop]
theorem PolyB.clog (b : ℕ) (hf : ExpB sz f) : PolyB sz (fun a => Nat.clog b (f a)) :=
  ((PolyB.log 2 hf).add (PolyB.const 1)).mono fun a => polyB_clog_le_log_two_add_one b (f a)

/-- The upper logarithm (any base) of a single-exponential function is single-exponential. -/
@[fun_prop]
theorem ExpB.clog (b : ℕ) (hf : ExpB sz f) : ExpB sz (fun a => Nat.clog b (f a)) :=
  (PolyB.clog b hf).expB

/-- **`clog PolyB ⊆ LogB`**: the upper logarithm (any base) of a polynomial function is
logarithmic. -/
@[fun_prop]
theorem LogB.clog (b : ℕ) (hf : PolyB sz f) : LogB sz (fun a => Nat.clog b (f a)) :=
  ((LogB.log 2 hf).add (LogB.const 1)).mono fun a => polyB_clog_le_log_two_add_one b (f a)

/-- **The factorial of a polynomial function is single-exponential** (`m! ≤ m^m ≤ 2^{m²}`). -/
@[fun_prop]
theorem ExpB.factorial (hf : PolyB sz f) : ExpB sz (fun a => (f a).factorial) := by
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨A * A, e + e, fun a => ?_⟩
  calc (f a).factorial ≤ f a ^ f a := Nat.factorial_le_pow _
    _ ≤ (2 ^ f a) ^ f a := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (f a * f a) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (A * A * (sz a + 1) ^ (e + e)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc f a * f a ≤ A * (sz a + 1) ^ e * (A * (sz a + 1) ^ e) := Nat.mul_le_mul (hA a) (hA a)
          _ = A * A * (sz a + 1) ^ (e + e) := by rw [pow_add]; ring

/-! ### `Int.toNat` of casts -/

/-- `Int.toNat` of the cast of a logarithmic function. -/
theorem LogB.toNat_natCast (hf : LogB sz f) : LogB sz (fun a => ((f a : ℕ) : ℤ).toNat) := by
  simpa only [Int.toNat_natCast] using hf

/-- `Int.toNat` of the cast of a polynomial function. -/
theorem PolyB.toNat_natCast (hf : PolyB sz f) : PolyB sz (fun a => ((f a : ℕ) : ℤ).toNat) := by
  simpa only [Int.toNat_natCast] using hf

/-- `Int.toNat` of the cast of a single-exponential function. -/
theorem ExpB.toNat_natCast (hf : ExpB sz f) : ExpB sz (fun a => ((f a : ℕ) : ℤ).toNat) := by
  simpa only [Int.toNat_natCast] using hf

/-! ### Finite sums -/

/-- **Finite sums**: a sum over `s a` whose number of terms is polynomial and whose terms are at
most a polynomial `g` is polynomial. -/
theorem PolyB.finset_sum {ι : Type*} {s : α → Finset ι} {F : α → ι → ℕ}
    (hs : PolyB sz (fun a => (s a).card)) (hg : PolyB sz g) (hF : ∀ a, ∀ i ∈ s a, F a i ≤ g a) :
    PolyB sz (fun a => ∑ i ∈ s a, F a i) :=
  (hs.mul hg).mono fun a => by
    simpa only [nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_card_nsmul (s a) (F a) (g a) (hF a)

/-- Finite sums of single-exponential terms over a polynomial number of indices are
single-exponential. -/
theorem ExpB.finset_sum {ι : Type*} {s : α → Finset ι} {F : α → ι → ℕ}
    (hs : PolyB sz (fun a => (s a).card)) (hg : ExpB sz g) (hF : ∀ a, ∀ i ∈ s a, F a i ≤ g a) :
    ExpB sz (fun a => ∑ i ∈ s a, F a i) :=
  (hs.expB.mul hg).mono fun a => by
    simpa only [nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_card_nsmul (s a) (F a) (g a) (hF a)

/-- Finite sums of logarithmic terms over a constant number of indices are logarithmic. -/
theorem LogB.finset_sum {ι : Type*} (s : Finset ι) {F : α → ι → ℕ} (hg : LogB sz g)
    (hF : ∀ a, ∀ i ∈ s, F a i ≤ g a) : LogB sz (fun a => ∑ i ∈ s, F a i) :=
  (LogB.const_mul s.card hg).mono fun a => by
    simpa only [nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_card_nsmul s (F a) (g a) (hF a)

/-- Sums over `Finset.range (L a)` of terms at most `g a`, for polynomial `L` and `g`. -/
theorem PolyB.sum_range {L : α → ℕ} {F : α → ℕ → ℕ} (hL : PolyB sz L) (hg : PolyB sz g)
    (hF : ∀ a, ∀ i < L a, F a i ≤ g a) : PolyB sz (fun a => ∑ i ∈ Finset.range (L a), F a i) :=
  PolyB.finset_sum (by simpa only [Finset.card_range] using hL) hg
    fun a i hi => hF a i (Finset.mem_range.1 hi)

/-- Sums over `Finset.range (L a)` of terms at most `g a`, for polynomial `L` and single-exponential
`g`. -/
theorem ExpB.sum_range {L : α → ℕ} {F : α → ℕ → ℕ} (hL : PolyB sz L) (hg : ExpB sz g)
    (hF : ∀ a, ∀ i < L a, F a i ≤ g a) : ExpB sz (fun a => ∑ i ∈ Finset.range (L a), F a i) :=
  ExpB.finset_sum (by simpa only [Finset.card_range] using hL) hg
    fun a i hi => hF a i (Finset.mem_range.1 hi)

/-- Sums of lists of polynomial length whose entries are at most a polynomial `g`. -/
theorem PolyB.list_sum {l : α → List ℕ} (hl : PolyB sz (fun a => (l a).length))
    (hg : PolyB sz g) (hF : ∀ a, ∀ x ∈ l a, x ≤ g a) : PolyB sz (fun a => (l a).sum) :=
  (hl.mul hg).mono fun a => by
    simpa only [nsmul_eq_mul, Nat.cast_id] using List.sum_le_length_nsmul (l a) (g a) (hF a)

/-- Sums of lists of polynomial length whose entries are at most a single-exponential `g`. -/
theorem ExpB.list_sum {l : α → List ℕ} (hl : PolyB sz (fun a => (l a).length))
    (hg : ExpB sz g) (hF : ∀ a, ∀ x ∈ l a, x ≤ g a) : ExpB sz (fun a => (l a).sum) :=
  (hl.expB.mul hg).mono fun a => by
    simpa only [nsmul_eq_mul, Nat.cast_id] using List.sum_le_length_nsmul (l a) (g a) (hF a)

/-! ### Change of size and of domain -/

/-- **Change of size**: if `sz'` is polynomial in `sz`, functions polynomial in `sz'` are
polynomial in `sz`. -/
theorem PolyB.of_size_le {sz' : SizeFun α} (hs : PolyB sz sz') (hf : PolyB sz' f) :
    PolyB sz f := by
  obtain ⟨B, d, hB⟩ := hs
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨A * (B + 1) ^ e, d * e, fun a => ?_⟩
  have h1 : sz' a + 1 ≤ (B + 1) * (sz a + 1) ^ d := by
    have := Nat.one_le_pow d (sz a + 1) (Nat.succ_pos _)
    calc sz' a + 1 ≤ B * (sz a + 1) ^ d + 1 * (sz a + 1) ^ d := Nat.add_le_add (hB a) (by omega)
      _ = (B + 1) * (sz a + 1) ^ d := (add_mul B 1 _).symm
  calc f a ≤ A * (sz' a + 1) ^ e := hA a
    _ ≤ A * ((B + 1) * (sz a + 1) ^ d) ^ e := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h1 e)
    _ = A * (B + 1) ^ e * (sz a + 1) ^ (d * e) := by rw [mul_pow, ← pow_mul]; ring

/-- **Change of size** for `LogB`: if `sz'` is polynomial in `sz`, functions logarithmic in `sz'`
are logarithmic in `sz`. -/
theorem LogB.of_size_le {sz' : SizeFun α} (hs : PolyB sz sz') (hf : LogB sz' f) :
    LogB sz f := by
  obtain ⟨A, hA⟩ := hf
  exact (LogB.const_mul A ((LogB.log 2 hs).add (LogB.const 1))).mono hA

/-- **Change of size** for `ExpB`: if `sz'` is polynomial in `sz`, functions single-exponential in
`sz'` are single-exponential in `sz`. -/
theorem ExpB.of_size_le {sz' : SizeFun α} (hs : PolyB sz sz') (hf : ExpB sz' f) :
    ExpB sz f := by
  obtain ⟨A, e, hA⟩ := hf
  have hp : PolyB sz (fun a => A * (sz' a + 1) ^ e) :=
    (PolyB.of_size_le hs ⟨A, e, fun _ => le_rfl⟩ : PolyB sz (fun a => A * (sz' a + 1) ^ e))
  exact (ExpB.const_pow 2 hp).mono hA

/-- Pulling back along a map of domains. -/
theorem LogB.comp {β : Type*} (φ : β → α) (hf : LogB sz f) :
    LogB (fun b => sz (φ b)) (fun b => f (φ b)) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, fun b => hA (φ b)⟩

/-- Pulling back along a map of domains. -/
theorem PolyB.comp {β : Type*} (φ : β → α) (hf : PolyB sz f) :
    PolyB (fun b => sz (φ b)) (fun b => f (φ b)) := by
  obtain ⟨A, e, hA⟩ := hf
  exact ⟨A, e, fun b => hA (φ b)⟩

/-- Pulling back along a map of domains. -/
theorem ExpB.comp {β : Type*} (φ : β → α) (hf : ExpB sz f) :
    ExpB (fun b => sz (φ b)) (fun b => f (φ b)) := by
  obtain ⟨A, e, hA⟩ := hf
  exact ⟨A, e, fun b => hA (φ b)⟩

end SingleExponentialLIP
