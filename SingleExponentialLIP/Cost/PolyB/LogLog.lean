import SingleExponentialLIP.Cost.PolyB

/-!
# Growth classes below the logarithm and quasi-polynomial arguments

`Cost/PolyB.lean` defines the growth classes `LogB ⊂ PolyB ⊂ ExpB` of the cost bounds of Algorithm
1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(Theorem 3). The base cases of Step 1 call the graph-isomorphism code of [Bab16], whose contract
bound is quasi-polynomial, `citedQuasiPolyBound c s = 2^{c ⌊log₂ (s + 2)⌋^c}`, at
`s = 2 (A + A²)` with `A < baseA n = 2^{2 g(n)}` points, `g(n) = max 8 ⌈log₂ 2n⌉³`. The bound is
polynomial in a size `sz` with `log₂ sz ≥ n` because `⌊log₂ s⌋ = O(g(n))` is polylogarithmic in
`n`: every power of it is `O(n)`. This file adds the two classes that express this
compositionally.

## Main definitions

* `LogLogB sz f`: every power of `f` is logarithmic, `∀ k, LogB sz (f^k)`; for example
  `⌈log₂ D⌉³` for a logarithmic `D` (`f` is polylogarithmic in `log sz`).
* `ExpLogLogB sz f`: `⌊log₂ f⌋` is `LogLogB`; for example `2^{2 g(D)}` for a logarithmic `D`. These
  are the arguments at which a quasi-polynomial bound is polynomial.

`LogLogB ⊂ LogB ⊂ ExpLogLogB ⊂ PolyB`, and both new classes are `fun_prop` properties.

## Main results

* **Polylog ≤ linear**: `polyB_succ_pow_le_two_pow`: `(L + 1)^k ≤ k^k 2^k 2^L`, and
  `polyB_log_succ_pow_le`: `(⌊log₂ x⌋ + 1)^k ≤ k^k 2^k (x + 1)`.
* Inclusions (`fun_prop` transitions, closed under composition): `LogLogB.logB`,
  `LogLogB.expLogLogB`, `LogLogB.polyB`, `LogLogB.expB`, `LogB.expLogLogB` (the logarithm of a
  logarithmic function is `LogLogB`, by polylog ≤ linear), `ExpLogLogB.polyB`, `ExpLogLogB.expB`.
* Closure of `LogLogB`: constants, `+`, `*`, `^` (any constant exponent), truncated `-`, `/`,
  `min`, `max`, `ite`; `Nat.log b` and `Nat.clog b` of `ExpLogLogB` functions
  (`LogLogB.log`, `LogLogB.clog`), and `LogB.pow_of_logLogB` (powers of `LogLogB` functions are
  `LogB`).
* Closure of `ExpLogLogB`: constants, `+`, `*`, `^` with a constant exponent, `b^g` for a
  `LogLogB` exponent `g` (`ExpLogLogB.const_pow`), truncated `-`, `/`, `min`, `max`, `ite`.

With these, `fun_prop` proves for example
`PolyB sz (fun a => citedQuasiPolyBound c (2 (A a + A a ^ 2)))` from `ExpLogLogB sz A`, and
`ExpLogLogB sz (fun a => 2 ^ (2 * max 8 (Nat.clog 2 (2 * D a) ^ 3)))` from `LogB sz D`.

## Implementation notes

As in `Cost/PolyB.lean`, only `min_left` is a `fun_prop` lemma for `min`, and truncated
subtraction and division need a bound on the left argument only.
-/

namespace SingleExponentialLIP

/-! ### Polylog ≤ linear -/

/-- **Polynomials are dominated by exponentials**: `(L + 1)^k ≤ k^k 2^k 2^L`. (With
`m = ⌈(L + 1)/k⌉`: `L + 1 ≤ k m`, `m < 2^m` and `k m ≤ L + k`.) -/
theorem polyB_succ_pow_le_two_pow (k L : ℕ) : (L + 1) ^ k ≤ k ^ k * 2 ^ k * 2 ^ L := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Nat.one_le_two_pow
  set m := (L + k) / k with hm
  have h1 : k * m + (L + k) % k = L + k := Nat.div_add_mod (L + k) k
  have h2 : (L + k) % k < k := Nat.mod_lt _ hk
  have hlo : L + 1 ≤ k * m := by omega
  have hhi : k * m ≤ L + k := by omega
  calc (L + 1) ^ k ≤ (k * m) ^ k := Nat.pow_le_pow_left hlo k
    _ = k ^ k * m ^ k := mul_pow _ _ _
    _ ≤ k ^ k * (2 ^ m) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)
    _ = k ^ k * 2 ^ (k * m) := by rw [← pow_mul, mul_comm m k]
    _ ≤ k ^ k * 2 ^ (k + L) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = k ^ k * 2 ^ k * 2 ^ L := by rw [pow_add, mul_assoc]

/-- **Polylog ≤ linear**: `(⌊log₂ x⌋ + 1)^k ≤ k^k 2^k (x + 1)`. -/
theorem polyB_log_succ_pow_le (k x : ℕ) : (Nat.log 2 x + 1) ^ k ≤ k ^ k * 2 ^ k * (x + 1) :=
  (polyB_succ_pow_le_two_pow k (Nat.log 2 x)).trans
    (Nat.mul_le_mul_left _ (polyB_two_pow_log_le x))

/-- `⌊log₂ (x + y)⌋ ≤ ⌊log₂ x⌋ + ⌊log₂ y⌋ + 1`. -/
theorem polyB_log_add_le (x y : ℕ) : Nat.log 2 (x + y) ≤ Nat.log 2 x + Nat.log 2 y + 1 := by
  have hx : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hy : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
  have hx' : 2 ^ (Nat.log 2 x + 1) ≤ 2 ^ (Nat.log 2 x + Nat.log 2 y + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hy' : 2 ^ (Nat.log 2 y + 1) ≤ 2 ^ (Nat.log 2 x + Nat.log 2 y + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h : x + y < 2 ^ (Nat.log 2 x + Nat.log 2 y + 1 + 1) := by
    rw [pow_succ]
    omega
  exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow' (by omega) h)

/-- `⌊log₂ (x y)⌋ ≤ ⌊log₂ x⌋ + ⌊log₂ y⌋ + 1`. -/
theorem polyB_log_mul_le (x y : ℕ) : Nat.log 2 (x * y) ≤ Nat.log 2 x + Nat.log 2 y + 1 := by
  have hx : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hy : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
  have h : x * y < 2 ^ (Nat.log 2 x + Nat.log 2 y + 1 + 1) := by
    calc x * y < 2 ^ (Nat.log 2 x + 1) * 2 ^ (Nat.log 2 y + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt hx hy
      _ = 2 ^ (Nat.log 2 x + Nat.log 2 y + 1 + 1) := by rw [← pow_add]; congr 1; ring
  exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow' (by omega) h)

/-- `⌊log₂ (b^g)⌋ ≤ (⌊log₂ b⌋ + 1) g`. -/
theorem polyB_log_pow_le (b g : ℕ) : Nat.log 2 (b ^ g) ≤ (Nat.log 2 b + 1) * g :=
  (Nat.log_mono_right (polyB_pow_le_two_pow b g)).trans (Nat.log_pow (by norm_num) _).le

/-- `x y ≤ x² + y²` for natural numbers. -/
theorem polyB_mul_le_sq_add_sq (x y : ℕ) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := Nat.mul_le_mul_right y h
      _ ≤ x ^ 2 + y ^ 2 := by rw [sq, sq]; exact Nat.le_add_left _ _
  · calc x * y ≤ x * x := Nat.mul_le_mul_left x h
      _ ≤ x ^ 2 + y ^ 2 := by rw [sq, sq]; exact Nat.le_add_right _ _

/-- `(x + y)^k ≤ 2^k (x^k + y^k)`. -/
theorem polyB_add_pow_le (x y k : ℕ) : (x + y) ^ k ≤ 2 ^ k * (x ^ k + y ^ k) := by
  have h1 : x + y ≤ 2 * max x y := by omega
  have h2 : max x y ^ k ≤ x ^ k + y ^ k := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact Nat.le_add_left _ _
    · rw [max_eq_left h]; exact Nat.le_add_right _ _
  calc (x + y) ^ k ≤ (2 * max x y) ^ k := Nat.pow_le_pow_left h1 k
    _ = 2 ^ k * max x y ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (x ^ k + y ^ k) := Nat.mul_le_mul_left _ h2

variable {α : Type*}

/-! ### The classes -/

/-- `f` is polylogarithmic in the logarithm of the size: every power of `f` is logarithmic,
`f a ^ k ≤ A_k (⌊log₂ (sz a)⌋ + 1)`. For example `⌈log₂ D⌉³` for a logarithmic `D`. -/
@[fun_prop]
def LogLogB (sz : SizeFun α) (f : α → ℕ) : Prop :=
  ∀ k, LogB sz (fun a => f a ^ k)

/-- `f` is at most exponential in a `LogLogB` function: `⌊log₂ f⌋` is `LogLogB`. For example
`2^{2 g(D)}` for a logarithmic `D`. A quasi-polynomial bound `2^{c ⌊log₂ (s + 2)⌋^c}` is polynomial
at such arguments `s` (`ExpLogLogB ⊂ PolyB` as well). -/
@[fun_prop]
def ExpLogLogB (sz : SizeFun α) (f : α → ℕ) : Prop :=
  LogLogB sz (fun a => Nat.log 2 (f a))

variable {sz : SizeFun α} {f g : α → ℕ}

/-! ### `LogLogB` -/

/-- `LogLogB` is closed under smaller functions. -/
theorem LogLogB.mono (hg : LogLogB sz g) (h : ∀ a, f a ≤ g a) : LogLogB sz f :=
  fun k => (hg k).mono fun a => Nat.pow_le_pow_left (h a) k

/-- Powers of a `LogLogB` function are logarithmic. -/
@[fun_prop]
theorem LogB.pow_of_logLogB (hf : LogLogB sz f) (k : ℕ) : LogB sz (fun a => f a ^ k) :=
  hf k

/-- `LogLogB` functions are logarithmic. -/
@[fun_prop]
theorem LogLogB.logB (hf : LogLogB sz f) : LogB sz f :=
  (hf 1).mono fun _ => by rw [pow_one]

/-- `LogLogB` functions are polynomial. -/
@[fun_prop]
theorem LogLogB.polyB (hf : LogLogB sz f) : PolyB sz f :=
  hf.logB.polyB

/-- `LogLogB` functions are single-exponential. -/
@[fun_prop]
theorem LogLogB.expB (hf : LogLogB sz f) : ExpB sz f :=
  hf.logB.expB

/-- Constants are `LogLogB`. -/
@[fun_prop]
theorem LogLogB.const (c : ℕ) : LogLogB sz (fun _ => c) :=
  fun k => LogB.const (c ^ k)

/-- Sums of `LogLogB` functions are `LogLogB`. -/
@[fun_prop]
theorem LogLogB.add (hf : LogLogB sz f) (hg : LogLogB sz g) :
    LogLogB sz (fun a => f a + g a) :=
  fun k => (LogB.const_mul (2 ^ k) ((hf k).add (hg k))).mono fun _ => polyB_add_pow_le _ _ k

/-- Products of `LogLogB` functions are `LogLogB` (`(f g)^k ≤ f^{2k} + g^{2k}`). -/
@[fun_prop]
theorem LogLogB.mul (hf : LogLogB sz f) (hg : LogLogB sz g) :
    LogLogB sz (fun a => f a * g a) :=
  fun k => ((hf (2 * k)).add (hg (2 * k))).mono fun a => by
    rw [mul_pow, pow_mul', pow_mul' (g a)]
    exact polyB_mul_le_sq_add_sq _ _

/-- Powers of `LogLogB` functions are `LogLogB`. -/
@[fun_prop]
theorem LogLogB.pow (hf : LogLogB sz f) (j : ℕ) : LogLogB sz (fun a => f a ^ j) :=
  fun k => (hf (j * k)).mono fun a => by rw [pow_mul]

/-- `LogLogB` is closed under truncated subtraction (of anything). -/
@[fun_prop]
theorem LogLogB.sub (hf : LogLogB sz f) : LogLogB sz (fun a => f a - g a) :=
  hf.mono fun _ => Nat.sub_le _ _

/-- `LogLogB` is closed under division (by anything). -/
@[fun_prop]
theorem LogLogB.div (hf : LogLogB sz f) : LogLogB sz (fun a => f a / g a) :=
  hf.mono fun _ => Nat.div_le_self _ _

/-- `min f g` is `LogLogB` if `f` is. -/
@[fun_prop]
theorem LogLogB.min_left (hf : LogLogB sz f) : LogLogB sz (fun a => min (f a) (g a)) :=
  hf.mono fun _ => min_le_left _ _

/-- `min f g` is `LogLogB` if `g` is (not a `fun_prop` lemma). -/
theorem LogLogB.min_right (hg : LogLogB sz g) : LogLogB sz (fun a => min (f a) (g a)) :=
  hg.mono fun _ => min_le_right _ _

/-- `max` of `LogLogB` functions is `LogLogB`. -/
@[fun_prop]
theorem LogLogB.max (hf : LogLogB sz f) (hg : LogLogB sz g) :
    LogLogB sz (fun a => max (f a) (g a)) :=
  (hf.add hg).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- A conditional between `LogLogB` functions is `LogLogB`. -/
@[fun_prop]
theorem LogLogB.ite {p : α → Prop} [DecidablePred p] (hf : LogLogB sz f) (hg : LogLogB sz g) :
    LogLogB sz (fun a => if p a then f a else g a) :=
  (hf.add hg).mono fun a => by split_ifs <;> omega

/-! ### `ExpLogLogB` -/

/-- `ExpLogLogB` is closed under smaller functions. -/
theorem ExpLogLogB.mono (hg : ExpLogLogB sz g) (h : ∀ a, f a ≤ g a) : ExpLogLogB sz f :=
  LogLogB.mono hg fun a => Nat.log_mono_right (h a)

/-- **The logarithm (any base) of an `ExpLogLogB` function is `LogLogB`.** -/
@[fun_prop]
theorem LogLogB.log (b : ℕ) (hf : ExpLogLogB sz f) : LogLogB sz (fun a => Nat.log b (f a)) :=
  LogLogB.mono hf fun a => polyB_log_le_log_two b (f a)

/-- The upper logarithm (any base) of an `ExpLogLogB` function is `LogLogB`. -/
@[fun_prop]
theorem LogLogB.clog (b : ℕ) (hf : ExpLogLogB sz f) : LogLogB sz (fun a => Nat.clog b (f a)) :=
  LogLogB.mono (LogLogB.add hf (LogLogB.const 1)) fun a => polyB_clog_le_log_two_add_one b (f a)

/-- `LogLogB` functions are `ExpLogLogB` (`⌊log₂ f⌋ ≤ f`). -/
@[fun_prop]
theorem LogLogB.expLogLogB (hf : LogLogB sz f) : ExpLogLogB sz f :=
  LogLogB.mono hf fun a => Nat.log_le_self 2 (f a)

/-- **Logarithmic functions are `ExpLogLogB`**: the logarithm of a logarithmic function is
`LogLogB`, by polylog ≤ linear (`polyB_log_succ_pow_le`). -/
@[fun_prop]
theorem LogB.expLogLogB (hf : LogB sz f) : ExpLogLogB sz f := by
  obtain ⟨A, hA⟩ := hf
  intro k
  refine ⟨k ^ k * 2 ^ k * (A + 1), fun a => ?_⟩
  calc Nat.log 2 (f a) ^ k ≤ (Nat.log 2 (f a) + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) k
    _ ≤ k ^ k * 2 ^ k * (f a + 1) := polyB_log_succ_pow_le k (f a)
    _ ≤ k ^ k * 2 ^ k * ((A + 1) * (Nat.log 2 (sz a) + 1)) := by
        refine Nat.mul_le_mul_left _ ?_
        calc f a + 1 ≤ A * (Nat.log 2 (sz a) + 1) + 1 * (Nat.log 2 (sz a) + 1) :=
              Nat.add_le_add (hA a) (by omega)
          _ = (A + 1) * (Nat.log 2 (sz a) + 1) := (add_mul A 1 _).symm
    _ = k ^ k * 2 ^ k * (A + 1) * (Nat.log 2 (sz a) + 1) := by ring

/-- **`ExpLogLogB` functions are polynomial** (`f < 2^{⌊log₂ f⌋ + 1}`, a constant to a logarithmic
power). -/
@[fun_prop]
theorem ExpLogLogB.polyB (hf : ExpLogLogB sz f) : PolyB sz f :=
  (PolyB.const_pow 2 ((LogLogB.logB hf).add (LogB.const 1))).mono fun a =>
    (Nat.lt_pow_succ_log_self (by norm_num) (f a)).le

/-- `ExpLogLogB` functions are single-exponential. -/
@[fun_prop]
theorem ExpLogLogB.expB (hf : ExpLogLogB sz f) : ExpB sz f :=
  hf.polyB.expB

/-- Constants are `ExpLogLogB`. -/
@[fun_prop]
theorem ExpLogLogB.const (c : ℕ) : ExpLogLogB sz (fun _ => c) :=
  LogLogB.const (Nat.log 2 c)

/-- Sums of `ExpLogLogB` functions are `ExpLogLogB`. -/
@[fun_prop]
theorem ExpLogLogB.add (hf : ExpLogLogB sz f) (hg : ExpLogLogB sz g) :
    ExpLogLogB sz (fun a => f a + g a) :=
  LogLogB.mono ((LogLogB.add hf hg).add (LogLogB.const 1)) fun _ => polyB_log_add_le _ _

/-- Products of `ExpLogLogB` functions are `ExpLogLogB`. -/
@[fun_prop]
theorem ExpLogLogB.mul (hf : ExpLogLogB sz f) (hg : ExpLogLogB sz g) :
    ExpLogLogB sz (fun a => f a * g a) :=
  LogLogB.mono ((LogLogB.add hf hg).add (LogLogB.const 1)) fun _ => polyB_log_mul_le _ _

/-- An `ExpLogLogB` function to a constant power is `ExpLogLogB`. -/
@[fun_prop]
theorem ExpLogLogB.pow (hf : ExpLogLogB sz f) (k : ℕ) : ExpLogLogB sz (fun a => f a ^ k) :=
  LogLogB.mono (LogLogB.mul (LogLogB.add hf (LogLogB.const 1)) (LogLogB.const k)) fun a =>
    polyB_log_pow_le (f a) k

/-- **A constant to a `LogLogB` power is `ExpLogLogB`** (`⌊log₂ (b^g)⌋ ≤ (⌊log₂ b⌋ + 1) g`). -/
@[fun_prop]
theorem ExpLogLogB.const_pow (b : ℕ) (hg : LogLogB sz g) : ExpLogLogB sz (fun a => b ^ g a) :=
  LogLogB.mono (LogLogB.mul (LogLogB.const (Nat.log 2 b + 1)) hg) fun a => polyB_log_pow_le b (g a)

/-- `ExpLogLogB` is closed under truncated subtraction (of anything). -/
@[fun_prop]
theorem ExpLogLogB.sub (hf : ExpLogLogB sz f) : ExpLogLogB sz (fun a => f a - g a) :=
  hf.mono fun _ => Nat.sub_le _ _

/-- `ExpLogLogB` is closed under division (by anything). -/
@[fun_prop]
theorem ExpLogLogB.div (hf : ExpLogLogB sz f) : ExpLogLogB sz (fun a => f a / g a) :=
  hf.mono fun _ => Nat.div_le_self _ _

/-- `min f g` is `ExpLogLogB` if `f` is. -/
@[fun_prop]
theorem ExpLogLogB.min_left (hf : ExpLogLogB sz f) : ExpLogLogB sz (fun a => min (f a) (g a)) :=
  hf.mono fun _ => min_le_left _ _

/-- `min f g` is `ExpLogLogB` if `g` is (not a `fun_prop` lemma). -/
theorem ExpLogLogB.min_right (hg : ExpLogLogB sz g) : ExpLogLogB sz (fun a => min (f a) (g a)) :=
  hg.mono fun _ => min_le_right _ _

/-- `max` of `ExpLogLogB` functions is `ExpLogLogB`. -/
@[fun_prop]
theorem ExpLogLogB.max (hf : ExpLogLogB sz f) (hg : ExpLogLogB sz g) :
    ExpLogLogB sz (fun a => max (f a) (g a)) :=
  (hf.add hg).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- A conditional between `ExpLogLogB` functions is `ExpLogLogB`. -/
@[fun_prop]
theorem ExpLogLogB.ite {p : α → Prop} [DecidablePred p] (hf : ExpLogLogB sz f)
    (hg : ExpLogLogB sz g) : ExpLogLogB sz (fun a => if p a then f a else g a) :=
  (hf.add hg).mono fun a => by split_ifs <;> omega

/-- Pulling back along a map of domains. -/
theorem LogLogB.comp {β : Type*} (φ : β → α) (hf : LogLogB sz f) :
    LogLogB (fun b => sz (φ b)) (fun b => f (φ b)) :=
  fun k => (hf k).comp φ

/-- Pulling back along a map of domains. -/
theorem ExpLogLogB.comp {β : Type*} (φ : β → α) (hf : ExpLogLogB sz f) :
    ExpLogLogB (fun b => sz (φ b)) (fun b => f (φ b)) :=
  LogLogB.comp φ hf

end SingleExponentialLIP
