import ShortestVectorLIP.ShrunkSubspace.IQS.CyclicData
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBaseLoop

/-!
# Bit-length bounds for the arithmetic of `ℚ(ζ_d)` (stage S3.9, part 2a)

The rank tests of [IQS17] Algorithm 1 (`RoundUpRank`) evaluate matrices over `ℚ(ζ_d) = ℚ[x]/Φ_d` at grid points
through the computable arithmetic of `Cyclotomic` and `CyclicData` (coordinate vectors `CycVec d` in the power basis,
`cycMul`, `cycZetaPow`, `cycPow`, `cycRegRep`). This file bounds every number that this arithmetic forms, in the bit
lengths of its inputs.

**Fractions over a fixed denominator** (`IsFracLE e N x`: `e x` is an integer of absolute value at most `N`). Sums
keep `e` and add the numerator bounds, products multiply both (`IsFracLE.add`, `IsFracLE.mul`, `IsFracLE.sum`), so
that bit lengths add up along products instead of multiplying, as they would for heights of sums of rationals with
unrelated denominators. `IsFracLE.ratHeightLE` converts to the heights of `BoundsBase`.

**The coefficients of `Φ_d`** are integers of absolute value at most `2 ^ φ(d)` (`abs_coeff_cyclotomic_le`,
`isIntLE_of_mem_cycList`): `Φ_d = ∏ (X − μ)` over the `φ(d)` primitive `d`-th roots of unity in `ℂ`, so its
coefficients are elementary symmetric functions of `φ(d)` numbers of modulus `1` (`norm_esymm_le_choose`).

**Every number formed by the list arithmetic.** For the schoolbook product, the long division and the product of a list
of polynomials, `cycLMulNums`, `cycLDivModNums` and `cycLProdNums` list the numbers formed at every step (the
intermediate lists and coefficients, and the results of the recursive calls); they are bounded by
`isFracLE_of_mem_cycLMulNums` (`|a| N₁ N₂` over `e₁ e₂`), `cycLDivMod_bound` (`A (G + 1) ^ |f|` over `e` for a
divisor with integer coefficients at most `G`) and `cycLProd_bound` (`(L C) ^ |ls|`). The computation of `Φ_d` by
recursion over the divisors forms the numbers `cycListNums d`, integers of absolute value at most
`cycListBound d = 2 ((d 2^d)^d + 1)^(d + 1)` (`isIntLE_of_mem_cycListNums`).

**Arithmetic of `ℚ(ζ_d)`.** With `cycMulFactor d = φ(d) (2^φ(d) + 1)^(2 φ(d))` and `cycZetaBound d = (2^φ(d) + 1)^d`:
* `isFracLE_cycMul`, `isFracLE_of_mem_cycMulNums`: the product of vectors with bounds `(e₁, N₁)` and `(e₂, N₂)`, and
  every number formed while computing it (`cycMulNums`, plus the constant `cycListNums d`), have bounds
  `(e₁ e₂, cycMulFactor d · N₁ N₂)`;
* `isIntLE_cycZetaPow`: the coordinates of `ζ^s` are integers at most `cycZetaBound d` for every `s`, since
  `cycZetaPow d s = cycZetaPow d (s % d)` (`cycZetaPow_mod`); the long division forming them for `x^s` forms
  integers at most `(2^φ(d) + 1)^(s + 1)` (`isIntLE_of_mem_cycZetaPowNums`);
* `cycMul_cycOfRat_left`, `cycMul_cycOfRat_right`, `cycPow_cycOfRat`: products with rational constants are scalar
  multiples, so their values keep the tight bounds of their factors (`isFracLE_of_mem_cycPowNums_cycOfRat` for the
  numbers formed by `cycPow`);
* `isFracLE_cycRegRep`, `isFracLE_blockRegRep`: the regular representation, the matrices passed to the rank finder.

Bit lengths of the bounds: `cycMulFactor d ≤ 2 ^ (2 d² + 3 d)` and `cycZetaBound d ≤ 2 ^ (d² + d)`
(`cycMulFactor_le`, `cycZetaBound_le`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Polynomial

/-! ### Fractions over a fixed denominator -/

section Frac

/-- `x` is a fraction `z / e` with `z` an integer of absolute value at most `N`: `e x` is an integer of absolute value
at most `N`. -/
def IsFracLE (e N : ℕ) (x : ℚ) : Prop := IsIntLE N (e * x)

variable {e e₁ e₂ N N₁ N₂ : ℕ} {x y : ℚ}

/-- A numerator bound can be weakened. -/
theorem IsFracLE.mono (hx : IsFracLE e N x) (h : N ≤ N₁) : IsFracLE e N₁ x := IsIntLE.mono hx h

/-- `0` is a fraction over every denominator. -/
theorem isFracLE_zero : IsFracLE e N 0 := ⟨0, by simp, by simp⟩

/-- Fractions over denominator `1` are integers. -/
theorem isFracLE_one_iff : IsFracLE 1 N x ↔ IsIntLE N x := by
  rw [IsFracLE, Nat.cast_one, one_mul]

/-- An integer is a fraction over denominator `1`. -/
theorem IsIntLE.isFracLE (hx : IsIntLE N x) : IsFracLE 1 N x := isFracLE_one_iff.2 hx

/-- A natural number `t ≤ N` is a fraction over denominator `1` with numerator at most `N`. -/
theorem isFracLE_natCast {t : ℕ} (ht : t ≤ N) : IsFracLE 1 N (t : ℚ) := (isIntLE_natCast ht).isFracLE

/-- `1` is a fraction over denominator `1` with numerator at most `1`. -/
theorem isFracLE_one : IsFracLE 1 1 (1 : ℚ) := ⟨1, by simp, by simp⟩

/-- Sums over a common denominator: the numerator bounds add up. -/
theorem IsFracLE.add (hx : IsFracLE e N₁ x) (hy : IsFracLE e N₂ y) : IsFracLE e (N₁ + N₂) (x + y) := by
  obtain ⟨a, ha, hab⟩ := hx
  obtain ⟨b, hb, hbb⟩ := hy
  refine ⟨a + b, by rw [mul_add, ha, hb]; push_cast; ring, (abs_add_le a b).trans ?_⟩
  push_cast
  linarith

/-- Negation keeps the bounds. -/
theorem IsFracLE.neg (hx : IsFracLE e N x) : IsFracLE e N (-x) := by
  obtain ⟨a, ha, hab⟩ := hx
  exact ⟨-a, by rw [mul_neg, ha]; push_cast; ring, by rwa [abs_neg]⟩

/-- Products: the denominators and the numerator bounds multiply. -/
theorem IsFracLE.mul (hx : IsFracLE e₁ N₁ x) (hy : IsFracLE e₂ N₂ y) : IsFracLE (e₁ * e₂) (N₁ * N₂) (x * y) := by
  obtain ⟨a, ha, hab⟩ := hx
  obtain ⟨b, hb, hbb⟩ := hy
  refine ⟨a * b, ?_, ?_⟩
  · push_cast
    calc (e₁ : ℚ) * e₂ * (x * y) = (e₁ * x) * (e₂ * y) := by ring
      _ = a * b := by rw [ha, hb]
  · rw [abs_mul]
    push_cast
    exact mul_le_mul hab hbb (abs_nonneg _) (by positivity)

/-- Product with an integer on the right: the denominator is kept. -/
theorem IsFracLE.mul_int {G : ℕ} {g : ℚ} (hx : IsFracLE e N x) (hg : IsIntLE G g) : IsFracLE e (N * G) (x * g) := by
  have h := hx.mul hg.isFracLE
  rwa [mul_one] at h

/-- Product with an integer on the left: the denominator is kept. -/
theorem IsFracLE.int_mul {G : ℕ} {g : ℚ} (hg : IsIntLE G g) (hx : IsFracLE e N x) : IsFracLE e (G * N) (g * x) := by
  have h := hg.isFracLE.mul hx
  rwa [one_mul] at h

/-- A fraction over `e` is a fraction over every multiple `e k`. -/
theorem IsFracLE.scale (hx : IsFracLE e N x) (k : ℕ) : IsFracLE (e * k) (N * k) x := by
  obtain ⟨a, ha, hab⟩ := hx
  refine ⟨a * k, ?_, ?_⟩
  · push_cast
    rw [← ha]
    ring
  · rw [abs_mul, Int.abs_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_right hab (by positivity)

/-- Finite sums over a common denominator. -/
theorem IsFracLE.sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} {M : ι → ℕ} (hf : ∀ i ∈ s, IsFracLE e (M i) (f i)) :
    IsFracLE e (∑ i ∈ s, M i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact isFracLE_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite sums of terms with the same bounds. -/
theorem IsFracLE.sum_const {ι : Type*} (s : Finset ι) {f : ι → ℚ} (hf : ∀ i ∈ s, IsFracLE e N (f i)) :
    IsFracLE e (s.card * N) (∑ i ∈ s, f i) := by
  have h := IsFracLE.sum s (M := fun _ => N) hf
  rwa [Finset.sum_const, smul_eq_mul] at h

/-- **From fractions to heights**: a fraction over `0 < e ≤ 2 ^ h` with numerator at most `2 ^ h` has height at most
`2 ^ h`. -/
theorem IsFracLE.ratHeightLE (hx : IsFracLE e N x) (he : 0 < e) {h : ℕ} (hN : N ≤ 2 ^ h) (he' : e ≤ 2 ^ h) :
    RatHeightLE h x := by
  obtain ⟨a, ha, hab⟩ := hx
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hx' : x = (a : ℚ) / ((e : ℤ) : ℚ) := by
    rw [Int.cast_natCast, ← ha]
    field_simp
  obtain ⟨h1, h2⟩ := natAbs_num_le_and_den_le_of_eq_div (by exact_mod_cast he.ne') hx'
  have h3 : a.natAbs ≤ N := by
    have : (a.natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact hab
    exact_mod_cast this
  refine ⟨h1.trans (h3.trans hN), h2.trans ?_⟩
  rw [Int.natAbs_natCast]
  exact he'

end Frac

/-! ### The coefficients of `Φ_d` -/

section CycCoeff

/-- The elementary symmetric functions of complex numbers of modulus `1`: `‖e_k(s)‖ ≤ C(|s|, k)`. -/
theorem norm_esymm_le_choose (s : Multiset ℂ) (hs : ∀ μ ∈ s, ‖μ‖ = 1) (k : ℕ) :
    ‖s.esymm k‖ ≤ (s.card.choose k : ℝ) := by
  rw [Multiset.esymm]
  refine (norm_multiset_sum_le _).trans (le_of_eq ?_)
  rw [Multiset.map_map]
  have h1 : ∀ t ∈ Multiset.powersetCard k s, ((fun x : ℂ => ‖x‖) ∘ Multiset.prod) t = 1 := by
    intro t ht
    rw [Function.comp_apply, Multiset.norm_prod]
    have h2 : Multiset.map norm t = Multiset.map (fun _ => (1 : ℝ)) t :=
      Multiset.map_congr rfl fun μ hμ => hs μ (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hμ)
    rw [h2, Multiset.map_const', Multiset.prod_replicate, one_pow]
  rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, Multiset.card_powersetCard,
    nsmul_eq_mul, mul_one]

/-- **The coefficients of `Φ_d` are at most `2 ^ φ(d)`** in absolute value: `Φ_d = ∏ (X − μ)` over the `φ(d)`
primitive `d`-th roots of unity in `ℂ`, so its coefficients are elementary symmetric functions of `φ(d)` numbers of
modulus `1`, at most `C(φ(d), k) ≤ 2 ^ φ(d)`. -/
theorem abs_coeff_cyclotomic_le (d k : ℕ) : |(cyclotomic d ℤ).coeff k| ≤ 2 ^ d.totient := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [cyclotomic_zero, coeff_one, Nat.totient_zero, pow_zero]
    split_ifs <;> simp
  have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
  set s := (primitiveRoots d ℂ).val with hs
  have hcard : s.card = d.totient := hζ.card_primitiveRoots
  have hnorm : ∀ μ ∈ s, ‖μ‖ = 1 := fun μ hμ => ((mem_primitiveRoots hd).1 hμ).norm'_eq_one hd.ne'
  have hprod : cyclotomic d ℂ = (s.map fun μ => X - C μ).prod := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Finset.prod_eq_multiset_prod]
  have hc : (((cyclotomic d ℤ).coeff k : ℤ) : ℂ) = (s.map fun μ => X - C μ).prod.coeff k := by
    rw [← hprod, ← map_cyclotomic_int d ℂ, coeff_map, eq_intCast]
  have key : ‖(s.map fun μ => X - C μ).prod.coeff k‖ ≤ 2 ^ d.totient := by
    by_cases hk : k ≤ s.card
    · rw [Multiset.prod_X_sub_C_coeff s hk, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_esymm_le_choose s hnorm _).trans ?_
      rw [← hcard]
      exact_mod_cast Nat.choose_le_two_pow _ _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega), norm_zero]
      positivity
  rw [← hc, Complex.norm_intCast] at key
  exact_mod_cast key

/-- **The coefficient list of `Φ_d`** consists of integers of absolute value at most `2 ^ φ(d)`. -/
theorem isIntLE_of_mem_cycList {d : ℕ} {x : ℚ} (hx : x ∈ cycList d) : IsIntLE (2 ^ d.totient) x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have h1 : (cycList d)[i] = ((cyclotomic d ℤ).coeff i : ℚ) := by
    rw [← List.getD_eq_getElem _ 0 hi, ← coeff_cycListToPoly, cycListToPoly_cycList, ← map_cyclotomic_int d ℚ,
      coeff_map, eq_intCast]
  exact ⟨_, h1, by exact_mod_cast abs_coeff_cyclotomic_le d i⟩

end CycCoeff

/-! ### Every number formed by the list arithmetic -/

section Lists

/-- The entries of a sum of coefficient lists are entries of one summand or sums of entries of both. -/
theorem mem_cycLAdd {a b : List ℚ} {z : ℚ} (hz : z ∈ cycLAdd a b) :
    z ∈ a ∨ z ∈ b ∨ ∃ x ∈ a, ∃ y ∈ b, z = x + y := by
  induction a generalizing b with
  | nil => exact Or.inr (Or.inl hz)
  | cons x l ih =>
    cases b with
    | nil => exact Or.inl hz
    | cons y m =>
      rw [cycLAdd, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr (Or.inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, rfl⟩)
      · rcases ih hz with h | h | ⟨x', hx', y', hy', rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
        · exact Or.inr (Or.inr ⟨x', List.mem_cons_of_mem _ hx', y', List.mem_cons_of_mem _ hy', rfl⟩)

/-- The length of a sum of coefficient lists. -/
theorem length_cycLAdd (a b : List ℚ) : (cycLAdd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [cycLAdd]
  | cons x l ih =>
    cases b with
    | nil => simp [cycLAdd]
    | cons y m =>
      simp only [cycLAdd, List.length_cons, ih]
      omega

/-- The length of a product of coefficient lists is at most the sum of the lengths. -/
theorem length_cycLMul_le (a b : List ℚ) : (cycLMul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [cycLMul]
  | cons x l ih =>
    simp only [cycLMul, length_cycLAdd, List.length_cons, cycLSmul, List.length_map]
    omega

variable {e e₁ e₂ N₁ N₂ : ℕ}

/-- Entries of a sum of coefficient lists. -/
theorem isFracLE_of_mem_cycLAdd {a b : List ℚ} (ha : ∀ x ∈ a, IsFracLE e N₁ x) (hb : ∀ y ∈ b, IsFracLE e N₂ y)
    {z : ℚ} (hz : z ∈ cycLAdd a b) : IsFracLE e (N₁ + N₂) z := by
  rcases mem_cycLAdd hz with h | h | ⟨x, hx, y, hy, rfl⟩
  · exact (ha z h).mono (Nat.le_add_right _ _)
  · exact (hb z h).mono (Nat.le_add_left _ _)
  · exact (ha x hx).add (hb y hy)

/-- Entries of a scalar multiple of a coefficient list. -/
theorem isFracLE_of_mem_cycLSmul {c : ℚ} {l : List ℚ} (hc : IsFracLE e₁ N₁ c) (hl : ∀ x ∈ l, IsFracLE e₂ N₂ x)
    {z : ℚ} (hz : z ∈ cycLSmul c l) : IsFracLE (e₁ * e₂) (N₁ * N₂) z := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact hc.mul (hl x hx)

/-- Entries of the negative of a coefficient list. -/
theorem isFracLE_of_mem_cycLSmul_neg_one {l : List ℚ} (hl : ∀ x ∈ l, IsFracLE e N₁ x) {z : ℚ}
    (hz : z ∈ cycLSmul (-1) l) : IsFracLE e N₁ z := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  rw [neg_one_mul]
  exact (hl x hx).neg

/-- Entries of a difference of coefficient lists. -/
theorem isFracLE_of_mem_cycLSub {a b : List ℚ} (ha : ∀ x ∈ a, IsFracLE e N₁ x) (hb : ∀ y ∈ b, IsFracLE e N₂ y)
    {z : ℚ} (hz : z ∈ cycLSub a b) : IsFracLE e (N₁ + N₂) z :=
  isFracLE_of_mem_cycLAdd ha (fun _ hy => isFracLE_of_mem_cycLSmul_neg_one hb hy) hz

/-- Entries of a product of coefficient lists: at most `|a| N₁ N₂` over `e₁ e₂`. -/
theorem isFracLE_of_mem_cycLMul {a b : List ℚ} (ha : ∀ x ∈ a, IsFracLE e₁ N₁ x)
    (hb : ∀ y ∈ b, IsFracLE e₂ N₂ y) : ∀ z ∈ cycLMul a b, IsFracLE (e₁ * e₂) (a.length * (N₁ * N₂)) z := by
  induction a with
  | nil =>
    intro z hz
    simp [cycLMul] at hz
  | cons x l ih =>
    intro z hz
    rw [cycLMul] at hz
    have h1 : ∀ y ∈ cycLSmul x b, IsFracLE (e₁ * e₂) (N₁ * N₂) y :=
      fun y hy => isFracLE_of_mem_cycLSmul (ha x List.mem_cons_self) hb hy
    have h2 : ∀ y ∈ 0 :: cycLMul l b, IsFracLE (e₁ * e₂) (l.length * (N₁ * N₂)) y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact isFracLE_zero
      · exact ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) y hy
    refine (isFracLE_of_mem_cycLAdd h1 h2 hz).mono (le_of_eq ?_)
    rw [List.length_cons]
    ring

/-- **Every number formed by the schoolbook product** `cycLMul a b`: at each step `a₀ :: a'`, the entries of `a₀ b`
and of the partial product `cycLMul (a₀ :: a') b` (the shift `0 ::` forms no new number), then recursively. -/
def cycLMulNums : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, m => cycLSmul a m ++ cycLMul (a :: l) m ++ cycLMulNums l m

/-- The numbers formed by `cycLMul a b` are at most `|a| N₁ N₂` over `e₁ e₂`. -/
theorem isFracLE_of_mem_cycLMulNums {a b : List ℚ} (ha : ∀ x ∈ a, IsFracLE e₁ N₁ x)
    (hb : ∀ y ∈ b, IsFracLE e₂ N₂ y) : ∀ z ∈ cycLMulNums a b, IsFracLE (e₁ * e₂) (a.length * (N₁ * N₂)) z := by
  induction a with
  | nil =>
    intro z hz
    simp [cycLMulNums] at hz
  | cons x l ih =>
    intro z hz
    rw [cycLMulNums, List.mem_append, List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · refine (isFracLE_of_mem_cycLSmul (ha x List.mem_cons_self) hb hz).mono ?_
      rw [List.length_cons]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · exact isFracLE_of_mem_cycLMul ha hb z hz
    · refine (ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) z hz).mono ?_
      rw [List.length_cons]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- **Every number formed by the long division** `cycLDivMod g m f`: at each step `a :: f'`, the coefficient
`c = (a :: r').getD m 0` (`r'` the remainder of `f'`), the entries of `c g` and `−c g`, of `(a :: r') − c g` (before
its truncation to `m` entries), and of the results `(q', r')` of the recursive call on `f'`, then recursively. -/
def cycLDivModNums (g : List ℚ) (m : ℕ) : List ℚ → List ℚ
  | [] => []
  | a :: f =>
    let qr := cycLDivMod g m f
    let c := (a :: qr.2).getD m 0
    (c :: cycLSmul c g) ++ cycLSmul (-1) (cycLSmul c g) ++ cycLSub (a :: qr.2) (cycLSmul c g) ++ qr.1 ++ qr.2 ++
      cycLDivModNums g m f

/-- **Bounds for the long division** by a list `g` of integers of absolute value at most `G`: if the dividend `f`
consists of fractions over `e` with numerators at most `A`, the quotient, the remainder and every number formed by
the division are fractions over `e` with numerators at most `A (G + 1) ^ |f|`. -/
theorem cycLDivMod_bound {g : List ℚ} {G : ℕ} (hg : ∀ x ∈ g, IsIntLE G x) (m : ℕ) {e A : ℕ} :
    ∀ f : List ℚ, (∀ x ∈ f, IsFracLE e A x) →
      (∀ x ∈ (cycLDivMod g m f).1, IsFracLE e (A * (G + 1) ^ f.length) x) ∧
      (∀ x ∈ (cycLDivMod g m f).2, IsFracLE e (A * (G + 1) ^ f.length) x) ∧
      ∀ x ∈ cycLDivModNums g m f, IsFracLE e (A * (G + 1) ^ f.length) x
  | [], _ => by simp [cycLDivMod, cycLDivModNums]
  | a :: f, hf => by
    obtain ⟨h1, h2, h3⟩ := cycLDivMod_bound hg m f fun x hx => hf x (List.mem_cons_of_mem _ hx)
    set R := A * (G + 1) ^ f.length with hR
    have hAR : A ≤ R := Nat.le_mul_of_pos_right A (pow_pos (Nat.succ_pos G) _)
    have hfin : R + R * G = A * (G + 1) ^ (a :: f).length := by
      rw [List.length_cons, pow_succ, hR]
      ring
    have hle : R ≤ A * (G + 1) ^ (a :: f).length := by rw [← hfin]; omega
    have hle' : R * G ≤ A * (G + 1) ^ (a :: f).length := by rw [← hfin]; omega
    have hr₁ : ∀ x ∈ a :: (cycLDivMod g m f).2, IsFracLE e R x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hf x List.mem_cons_self).mono hAR
      · exact h2 x hx
    have hc : IsFracLE e R ((a :: (cycLDivMod g m f).2).getD m 0) := by
      rcases lt_or_ge m (a :: (cycLDivMod g m f).2).length with hm | hm
      · rw [List.getD_eq_getElem _ _ hm]
        exact hr₁ _ (List.getElem_mem hm)
      · rw [List.getD_eq_default _ _ hm]
        exact isFracLE_zero
    have hcg : ∀ x ∈ cycLSmul ((a :: (cycLDivMod g m f).2).getD m 0) g, IsFracLE e (R * G) x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hc.mul_int (hg y hy)
    have hsub : ∀ x ∈ cycLSub (a :: (cycLDivMod g m f).2) (cycLSmul ((a :: (cycLDivMod g m f).2).getD m 0) g),
        IsFracLE e (R + R * G) x := fun x hx => isFracLE_of_mem_cycLSub hr₁ hcg hx
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [cycLDivMod_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc.mono hle
      · exact (h1 x hx).mono hle
    · intro x hx
      rw [cycLDivMod_cons] at hx
      exact (hsub x (List.mem_of_mem_take hx)).mono (le_of_eq hfin)
    · simp only [cycLDivModNums, List.forall_mem_append, List.forall_mem_cons, and_assoc]
      refine ⟨hc.mono hle, fun x hx => (hcg x hx).mono hle',
        fun x hx => (isFracLE_of_mem_cycLSmul_neg_one hcg hx).mono hle', fun x hx => (hsub x hx).mono (le_of_eq hfin),
        fun x hx => (h1 x hx).mono hle, fun x hx => (h2 x hx).mono hle, fun x hx => (h3 x hx).mono hle⟩

/-- **Every number formed by the product of a list of polynomials** `cycLProd ls = ls.foldr cycLMul [1]`: the
numbers of the schoolbook products `cycLMul l (cycLProd ls')` for the suffixes `l :: ls'` of `ls` (whose results are
the partial products), and `1`. -/
def cycLProdNums : List (List ℚ) → List ℚ
  | [] => [1]
  | l :: ls => cycLMulNums l (cycLProd ls) ++ cycLProdNums ls

/-- **Bounds for the product of a list of integer polynomials**: if every factor has at most `L` coefficients, all
integers of absolute value at most `C`, with `1 ≤ L C`, the product and every number formed by its computation are
integers of absolute value at most `(L C) ^ |ls|`. -/
theorem cycLProd_bound {L C : ℕ} (hLC : 1 ≤ L * C) :
    ∀ ls : List (List ℚ), (∀ l ∈ ls, l.length ≤ L ∧ ∀ x ∈ l, IsIntLE C x) →
      (∀ x ∈ cycLProd ls, IsIntLE ((L * C) ^ ls.length) x) ∧
        ∀ x ∈ cycLProdNums ls, IsIntLE ((L * C) ^ ls.length) x
  | [], _ => by
    simp only [cycLProd, List.foldr_nil, cycLProdNums, List.mem_singleton, List.length_nil, pow_zero]
    exact ⟨fun x hx => ⟨1, by rw [hx]; simp, by simp⟩, fun x hx => ⟨1, by rw [hx]; simp, by simp⟩⟩
  | l :: ls, hls => by
    obtain ⟨h1, h2⟩ := cycLProd_bound hLC ls fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')
    obtain ⟨hlL, hlC⟩ := hls l List.mem_cons_self
    have hpow : (L * C) ^ ls.length ≤ (L * C) ^ (l :: ls).length :=
      Nat.pow_le_pow_right hLC (by rw [List.length_cons]; omega)
    have hbound : l.length * (C * (L * C) ^ ls.length) ≤ (L * C) ^ (l :: ls).length := by
      rw [List.length_cons, pow_succ]
      calc l.length * (C * (L * C) ^ ls.length) ≤ L * (C * (L * C) ^ ls.length) := Nat.mul_le_mul_right _ hlL
        _ = (L * C) ^ ls.length * (L * C) := by ring
    have hmul : ∀ z ∈ cycLMulNums l (cycLProd ls), IsIntLE ((L * C) ^ (l :: ls).length) z := by
      intro z hz
      have h := isFracLE_of_mem_cycLMulNums (e₁ := 1) (e₂ := 1) (fun x hx => (hlC x hx).isFracLE)
        (fun x hx => (h1 x hx).isFracLE) z hz
      rw [one_mul] at h
      exact isFracLE_one_iff.1 (h.mono hbound)
    have hprod : ∀ z ∈ cycLMul l (cycLProd ls), IsIntLE ((L * C) ^ (l :: ls).length) z := by
      intro z hz
      have h := isFracLE_of_mem_cycLMul (e₁ := 1) (e₂ := 1) (fun x hx => (hlC x hx).isFracLE)
        (fun x hx => (h1 x hx).isFracLE) z hz
      rw [one_mul] at h
      exact isFracLE_one_iff.1 (h.mono hbound)
    refine ⟨fun x hx => hprod x hx, ?_⟩
    simp only [cycLProdNums, List.forall_mem_append]
    exact ⟨hmul, fun x hx => (h2 x hx).mono hpow⟩

end Lists

/-! ### The computation of `Φ_d` -/

section CycList

/-- The coefficient lists of the `Φ_e`, `e` a proper divisor of `d`, in the order in which `cycList` computes them. -/
def cycDens (d : ℕ) : List (List ℚ) := ((List.range d).filter (· ∣ d)).map cycList

/-- One step of the recursion of `cycList`. -/
theorem cycList_eq_cycListStep {d : ℕ} (hd : d ≠ 0) : cycList d = cycListStep d (cycDens d) := by
  rw [cycList, ite_eq_right hd, cycDens, List.attach_map_val (f := cycList)]

/-- `cycList d` has at most `φ(d) + 1` entries. -/
theorem length_cycList_le (d : ℕ) : (cycList d).length ≤ d.totient + 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [cycList]
    simp
  · rw [cycList_eq_cycListStep hd, cycListStep]
    exact List.length_take_le _ _

/-- The coefficient list of `x^d − 1` has `d + 1` entries. -/
theorem length_cycLXPowSubOne (d : ℕ) : (cycLXPowSubOne d).length = d + 1 := by
  simp [cycLXPowSubOne, cycLSub, length_cycLAdd, cycLSmul]

/-- The entries of the coefficient list of `x^d − 1` are integers of absolute value at most `2`. -/
theorem isIntLE_of_mem_cycLXPowSubOne {d : ℕ} {x : ℚ} (hx : x ∈ cycLXPowSubOne d) : IsIntLE 2 x := by
  rw [cycLXPowSubOne] at hx
  have h1 : ∀ y ∈ List.replicate d (0 : ℚ) ++ [1], IsFracLE 1 1 y := by
    intro y hy
    rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
    rcases hy with ⟨-, rfl⟩ | rfl
    · exact isFracLE_zero
    · exact isFracLE_one
  have h2 : ∀ y ∈ ([1] : List ℚ), IsFracLE 1 1 y := by
    intro y hy
    rw [List.mem_singleton] at hy
    rw [hy]
    exact isFracLE_one
  exact isFracLE_one_iff.1 (isFracLE_of_mem_cycLSub h1 h2 hx)

/-- **Every number formed by one step** `cycListStep d dens`: those of the product of `dens`, the numbers `0, 1, −1`
of the coefficient list of `x^d − 1` (`cycLXPowSubOne`), and those of the long division (whose quotient, truncated,
is the result). -/
def cycListStepNums (d : ℕ) (dens : List (List ℚ)) : List ℚ :=
  cycLProdNums dens ++ [0, 1, -1] ++ cycLDivModNums (cycLProd dens) (d - d.totient) (cycLXPowSubOne d)

/-- **Every number formed by the computation of `cycList d`**: it recurses over the divisors of `d`, so these are the
numbers of the steps at all divisors `e ≥ 1` of `d` (and `1`, for `Φ_0 = 1`). -/
def cycListNums (d : ℕ) : List ℚ :=
  1 :: ((List.range (d + 1)).filter fun e => e ∣ d ∧ e ≠ 0).flatMap fun e => cycListStepNums e (cycDens e)

/-- The bound `2 ((d 2^d)^d + 1)^(d + 1)` on the numbers formed by the computation of `Φ_d`. -/
def cycListBound (d : ℕ) : ℕ := 2 * ((d * 2 ^ d) ^ d + 1) ^ (d + 1)

/-- The factors of the product in a step of `cycList` at `1 ≤ e ≤ d` have at most `d` coefficients, integers of
absolute value at most `2 ^ d`, and there are at most `d` of them. -/
theorem cycDens_bound {d e : ℕ} (hed : e ≤ d) :
    (cycDens e).length ≤ d ∧ ∀ l ∈ cycDens e, l.length ≤ d ∧ ∀ x ∈ l, IsIntLE (2 ^ d) x := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [cycDens, List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hed)
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hl
    rw [List.mem_filter, List.mem_range] at he'
    have hφ : e'.totient < d := (Nat.totient_le e').trans_lt (he'.1.trans_le hed)
    refine ⟨(length_cycList_le e').trans (by omega), fun x hx => ?_⟩
    exact (isIntLE_of_mem_cycList hx).mono (Nat.pow_le_pow_right (by norm_num) hφ.le)

/-- **The numbers formed by the computation of `Φ_d`** are integers of absolute value at most `cycListBound d`. -/
theorem isIntLE_of_mem_cycListNums {d : ℕ} {x : ℚ} (hx : x ∈ cycListNums d) : IsIntLE (cycListBound d) x := by
  have hB1 : 1 ≤ cycListBound d := by
    rw [cycListBound]
    have := Nat.one_le_pow (d + 1) ((d * 2 ^ d) ^ d + 1) (Nat.succ_pos _)
    omega
  rw [cycListNums, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨e, he, hx⟩
  · exact ⟨1, by simp, by rw [abs_one]; exact_mod_cast hB1⟩
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at he
  obtain ⟨he1, hed0, he0⟩ := he
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact he0 (Nat.lt_one_iff.1 he1)
  have hed : e ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hed0
  obtain ⟨hlen, hfac⟩ := cycDens_bound hed
  set P := (d * 2 ^ d) ^ d with hP
  have hLC : 1 ≤ d * 2 ^ d := Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.two_pow_pos d)
  obtain ⟨hprod, hnums⟩ := cycLProd_bound hLC (cycDens e) hfac
  have hPle : (d * 2 ^ d) ^ (cycDens e).length ≤ P := Nat.pow_le_pow_right hLC hlen
  have hdiv := (cycLDivMod_bound (G := P) (fun x hx => (hprod x hx).mono hPle) (e - e.totient) (e := 1) (A := 2)
    (cycLXPowSubOne e) fun x hx => (isIntLE_of_mem_cycLXPowSubOne hx).isFracLE).2.2
  rw [length_cycLXPowSubOne] at hdiv
  have hP1 : P ≤ cycListBound d := by
    have h2 : P + 1 ≤ (P + 1) ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) _
    show P ≤ 2 * (P + 1) ^ (d + 1)
    omega
  have hdivle : 2 * (P + 1) ^ (e + 1) ≤ cycListBound d :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (Nat.succ_pos P) (by omega))
  rw [cycListStepNums, List.mem_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact (hnums x hx).mono (hPle.trans hP1)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by rw [abs_one]; exact_mod_cast hB1⟩
    · exact ⟨-1, by simp, by rw [abs_neg, abs_one]; exact_mod_cast hB1⟩
  · exact isFracLE_one_iff.1 ((hdiv x hx).mono hdivle)

end CycList

/-! ### The arithmetic of `ℚ(ζ_d)` -/

section CycVecArith

variable {d : ℕ} {e e₁ e₂ N N₁ N₂ : ℕ}

/-- The factor `φ(d) (2^φ(d) + 1)^(2 φ(d))` by which `cycMul` multiplies numerator bounds. -/
def cycMulFactor (d : ℕ) : ℕ := d.totient * (2 ^ d.totient + 1) ^ (2 * d.totient)

/-- The bound `(2^φ(d) + 1)^d` on the coordinates of the powers of `ζ_d`. -/
def cycZetaBound (d : ℕ) : ℕ := (2 ^ d.totient + 1) ^ d

/-- The entries of `cycOfList l` are entries of `l` or `0`. -/
theorem isFracLE_cycOfList {l : List ℚ} (hl : ∀ x ∈ l, IsFracLE e N x) (i : Fin d.totient) :
    IsFracLE e N ((cycOfList l : CycVec d) i) := by
  simp only [cycOfList]
  rcases lt_or_ge (i : ℕ) l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    exact isFracLE_zero

/-- **Reduction modulo `Φ_d`**: the coordinates of `cycReduce d l` are fractions over `e` with numerators at most
`A (2^φ(d) + 1) ^ |l|` if the entries of `l` are fractions over `e` with numerators at most `A`. -/
theorem isFracLE_cycReduce {l : List ℚ} {A : ℕ} (hl : ∀ x ∈ l, IsFracLE e A x) (i : Fin d.totient) :
    IsFracLE e (A * (2 ^ d.totient + 1) ^ l.length) (cycReduce d l i) :=
  isFracLE_cycOfList (cycLDivMod_bound (fun _ hx => isIntLE_of_mem_cycList (d := d) hx) d.totient l hl).2.1 i

/-- The product list of two coordinate vectors has at most `2 φ(d)` entries, fractions over `e₁ e₂` with numerators at
most `φ(d) N₁ N₂`. -/
theorem cycLMul_ofFn_bound {v w : CycVec d} (hv : ∀ i, IsFracLE e₁ N₁ (v i)) (hw : ∀ i, IsFracLE e₂ N₂ (w i)) :
    (cycLMul (List.ofFn v) (List.ofFn w)).length ≤ 2 * d.totient ∧
      (∀ z ∈ cycLMul (List.ofFn v) (List.ofFn w), IsFracLE (e₁ * e₂) (d.totient * (N₁ * N₂)) z) ∧
      ∀ z ∈ cycLMulNums (List.ofFn v) (List.ofFn w), IsFracLE (e₁ * e₂) (d.totient * (N₁ * N₂)) z := by
  have hv' : ∀ x ∈ List.ofFn v, IsFracLE e₁ N₁ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hv i
  have hw' : ∀ x ∈ List.ofFn w, IsFracLE e₂ N₂ x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hw i
  refine ⟨?_, ?_, ?_⟩
  · have h := length_cycLMul_le (List.ofFn v) (List.ofFn w)
    rw [List.length_ofFn, List.length_ofFn] at h
    omega
  · have h := isFracLE_of_mem_cycLMul hv' hw'
    rwa [List.length_ofFn] at h
  · have h := isFracLE_of_mem_cycLMulNums hv' hw'
    rwa [List.length_ofFn] at h

/-- **Products in `ℚ(ζ_d)`**: the coordinates of `cycMul v w` are fractions over `e₁ e₂` with numerators at most
`cycMulFactor d · N₁ N₂`. -/
theorem isFracLE_cycMul {v w : CycVec d} (hv : ∀ i, IsFracLE e₁ N₁ (v i)) (hw : ∀ i, IsFracLE e₂ N₂ (w i))
    (i : Fin d.totient) : IsFracLE (e₁ * e₂) (cycMulFactor d * (N₁ * N₂)) (cycMul v w i) := by
  obtain ⟨hlen, hl, -⟩ := cycLMul_ofFn_bound hv hw
  refine (isFracLE_cycReduce hl i).mono ?_
  calc d.totient * (N₁ * N₂) * (2 ^ d.totient + 1) ^ (cycLMul (List.ofFn v) (List.ofFn w)).length
      ≤ d.totient * (N₁ * N₂) * (2 ^ d.totient + 1) ^ (2 * d.totient) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hlen)
    _ = cycMulFactor d * (N₁ * N₂) := by rw [cycMulFactor]; ring

/-- **Every number formed by `cycMul v w`** (besides the constant numbers `cycListNums d` of `Φ_d`): those of the
schoolbook product of the coordinate lists and of its long division by `Φ_d`. -/
def cycMulNums (v w : CycVec d) : List ℚ :=
  cycLMulNums (List.ofFn v) (List.ofFn w) ++ cycLDivModNums (cycList d) d.totient (cycLMul (List.ofFn v) (List.ofFn w))

/-- The numbers formed by `cycMul v w` are fractions over `e₁ e₂` with numerators at most `cycMulFactor d · N₁ N₂`. -/
theorem isFracLE_of_mem_cycMulNums {v w : CycVec d} (hv : ∀ i, IsFracLE e₁ N₁ (v i))
    (hw : ∀ i, IsFracLE e₂ N₂ (w i)) : ∀ x ∈ cycMulNums v w, IsFracLE (e₁ * e₂) (cycMulFactor d * (N₁ * N₂)) x := by
  obtain ⟨hlen, hl, hnums⟩ := cycLMul_ofFn_bound hv hw
  have hfac : d.totient * (N₁ * N₂) ≤ cycMulFactor d * (N₁ * N₂) := by
    rw [cycMulFactor, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))
  have hdiv := (cycLDivMod_bound (fun _ hx => isIntLE_of_mem_cycList (d := d) hx) d.totient _ hl).2.2
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact (hnums x hx).mono hfac
  · refine (hdiv x hx).mono ?_
    calc d.totient * (N₁ * N₂) * (2 ^ d.totient + 1) ^ (cycLMul (List.ofFn v) (List.ofFn w)).length
        ≤ d.totient * (N₁ * N₂) * (2 ^ d.totient + 1) ^ (2 * d.totient) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hlen)
      _ = cycMulFactor d * (N₁ * N₂) := by rw [cycMulFactor]; ring

/-- The coordinates of a rational number: the number itself, then zeros. -/
theorem cycOfRat_apply (q : ℚ) (i : Fin d.totient) : (cycOfRat q : CycVec d) i = if (i : ℕ) = 0 then q else 0 := by
  simp only [cycOfRat, cycOfList]
  rcases h : (i : ℕ) with _ | k
  · simp
  · simp

/-- The coordinates of a rational number keep its bounds. -/
theorem isFracLE_cycOfRat {q : ℚ} (hq : IsFracLE e N q) (i : Fin d.totient) :
    IsFracLE e N ((cycOfRat q : CycVec d) i) := by
  rw [cycOfRat_apply]
  split_ifs
  · exact hq
  · exact isFracLE_zero

/-- A rational multiple of a rational number. -/
theorem smul_cycOfRat (q t : ℚ) : q • (cycOfRat t : CycVec d) = cycOfRat (q * t) := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, cycOfRat_apply, cycOfRat_apply]
  split_ifs <;> simp

/-- Conditional rational numbers. -/
theorem ite_cycOfRat (P : Prop) [Decidable P] (q t : ℚ) :
    (if P then (cycOfRat q : CycVec d) else cycOfRat t) = cycOfRat (if P then q else t) := by
  split_ifs <;> rfl

/-- The product with a rational number on the left is a scalar multiple. -/
theorem cycMul_cycOfRat_left [NeZero d] (q : ℚ) (w : CycVec d) : cycMul (cycOfRat q) w = q • w := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_cycOfRat, toCyc_smul, Algebra.smul_def]

/-- The product with a rational number on the right is a scalar multiple. -/
theorem cycMul_cycOfRat_right [NeZero d] (v : CycVec d) (q : ℚ) : cycMul v (cycOfRat q) = q • v := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_cycOfRat, toCyc_smul, Algebra.smul_def, mul_comm]

/-- The powers of a rational number. -/
theorem cycPow_cycOfRat [NeZero d] (q : ℚ) : ∀ k : ℕ, cycPow (cycOfRat q : CycVec d) k = cycOfRat (q ^ k)
  | 0 => by rw [cycPow, pow_zero]
  | k + 1 => by rw [cycPow, cycPow_cycOfRat q k, cycMul_cycOfRat_left, smul_cycOfRat, pow_succ]

/-- **The powers of `ζ_d` are periodic** with period `d`. -/
theorem cycZetaPow_mod (d : ℕ) [NeZero d] (s : ℕ) : cycZetaPow d s = cycZetaPow d (s % d) := by
  apply toCyc_injective d
  rw [toCyc_cycZetaPow, toCyc_cycZetaPow]
  conv_lhs => rw [← Nat.mod_add_div s d]
  rw [pow_add, pow_mul, (isPrimitiveRoot_cycZeta d).pow_eq_one, one_pow, mul_one]

/-- The dividend `x^s` of `cycZetaPow d s` consists of integers of absolute value at most `1`. -/
theorem isFracLE_of_mem_replicate_one {s : ℕ} {x : ℚ} (hx : x ∈ List.replicate s (0 : ℚ) ++ [1]) :
    IsFracLE 1 1 x := by
  rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ⟨-, rfl⟩ | rfl
  · exact isFracLE_zero
  · exact isFracLE_one

/-- **The coordinates of the powers of `ζ_d`** are integers of absolute value at most `cycZetaBound d`. -/
theorem isIntLE_cycZetaPow (d : ℕ) [NeZero d] (s : ℕ) (i : Fin d.totient) :
    IsIntLE (cycZetaBound d) (cycZetaPow d s i) := by
  rw [cycZetaPow_mod, cycZetaPow]
  have h := isFracLE_cycReduce (d := d) (l := List.replicate (s % d) (0 : ℚ) ++ [1])
    (fun x hx => isFracLE_of_mem_replicate_one hx) i
  rw [List.length_append, List.length_replicate, List.length_singleton, one_mul] at h
  refine isFracLE_one_iff.1 (h.mono ?_)
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mod_lt s (NeZero.pos d))

/-- **Every number formed by `cycZetaPow d s`** (besides `cycListNums d`): those of the long division of `x^s` by
`Φ_d`. -/
def cycZetaPowNums (d s : ℕ) : List ℚ := cycLDivModNums (cycList d) d.totient (List.replicate s 0 ++ [1])

/-- The numbers formed by `cycZetaPow d s` are integers of absolute value at most `(2^φ(d) + 1)^(s + 1)`. -/
theorem isIntLE_of_mem_cycZetaPowNums {s : ℕ} {x : ℚ} (hx : x ∈ cycZetaPowNums d s) :
    IsIntLE ((2 ^ d.totient + 1) ^ (s + 1)) x := by
  have h := (cycLDivMod_bound (fun _ hx => isIntLE_of_mem_cycList (d := d) hx) d.totient _
    fun x hx => isFracLE_of_mem_replicate_one (s := s) hx).2.2 x hx
  rw [List.length_append, List.length_replicate, List.length_singleton, one_mul] at h
  exact isFracLE_one_iff.1 h

/-- **Every number formed by `cycPow v k`** (besides `cycListNums d`): those of the products
`cycMul (cycPow v i) v`, `i < k`. -/
def cycPowNums (v : CycVec d) (k : ℕ) : List ℚ := (List.range k).flatMap fun i => cycMulNums (cycPow v i) v

/-- The numbers formed by the powers `cycPow (cycOfRat a) k` of a natural number `a ≤ g` are integers of absolute value
at most `cycMulFactor d · g ^ k`. -/
theorem isFracLE_of_mem_cycPowNums_cycOfRat [NeZero d] {a g k : ℕ} (ha : a ≤ g) {x : ℚ}
    (hx : x ∈ cycPowNums (cycOfRat (a : ℚ) : CycVec d) k) : IsFracLE 1 (cycMulFactor d * g ^ k) x := by
  rw [cycPowNums, List.mem_flatMap] at hx
  obtain ⟨i, hi, hx⟩ := hx
  rw [List.mem_range] at hi
  rw [cycPow_cycOfRat] at hx
  have hpow : a ^ i * a ≤ g ^ k := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have ha0 : a = 0 := Nat.le_zero.1 ha
      subst ha0
      simp
    · calc a ^ i * a = a ^ (i + 1) := by ring
        _ ≤ g ^ (i + 1) := Nat.pow_le_pow_left ha _
        _ ≤ g ^ k := Nat.pow_le_pow_right hg hi
  have ha1 : IsFracLE 1 (a ^ i) ((a : ℚ) ^ i) := by
    have h := isFracLE_natCast (N := a ^ i) (t := a ^ i) le_rfl
    rwa [Nat.cast_pow] at h
  have h := isFracLE_of_mem_cycMulNums (fun j => isFracLE_cycOfRat ha1 j)
    (fun j => isFracLE_cycOfRat (isFracLE_natCast (N := a) (t := a) le_rfl) j) x hx
  rw [one_mul] at h
  exact h.mono (Nat.mul_le_mul_left _ hpow)

/-- **The regular representation**: the entries of `cycRegRep v` (the coordinates of `v ζ^j`) are fractions over `e`
with numerators at most `cycMulFactor d · N · cycZetaBound d`. -/
theorem isFracLE_cycRegRep [NeZero d] {v : CycVec d} (hv : ∀ i, IsFracLE e N (v i)) (i j : Fin d.totient) :
    IsFracLE e (cycMulFactor d * (N * cycZetaBound d)) (cycRegRep v i j) := by
  have h := isFracLE_cycMul hv (fun t => (isIntLE_cycZetaPow d j t).isFracLE) i
  rwa [mul_one] at h

/-- **The block regular representation** (the matrices whose ranks over `ℚ` the rank tests compute). -/
theorem isFracLE_blockRegRep [NeZero d] {m n : Type*} {M : Matrix m n (CycVec d)}
    (hM : ∀ x y i, IsFracLE e N (M x y i)) (u : m × Fin d.totient) (v : n × Fin d.totient) :
    IsFracLE e (cycMulFactor d * (N * cycZetaBound d)) (blockRegRep M u v) :=
  isFracLE_cycRegRep (hM u.1 v.1) u.2 v.2

/-- `cycZetaBound d ≤ 2 ^ (d² + d)`. -/
theorem cycZetaBound_le (d : ℕ) : cycZetaBound d ≤ 2 ^ (d ^ 2 + d) := by
  have h1 : 2 ^ d.totient + 1 ≤ 2 ^ (d + 1) := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.totient_le d)
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := d)
    omega
  calc cycZetaBound d ≤ (2 ^ (d + 1)) ^ d := Nat.pow_le_pow_left h1 d
    _ = 2 ^ (d ^ 2 + d) := by rw [← pow_mul]; congr 1; ring

/-- `cycMulFactor d ≤ 2 ^ (2 d² + 3 d)`. -/
theorem cycMulFactor_le (d : ℕ) : cycMulFactor d ≤ 2 ^ (2 * d ^ 2 + 3 * d) := by
  have h1 : 2 ^ d.totient + 1 ≤ 2 ^ (d + 1) := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.totient_le d)
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := d)
    omega
  have h2 : d.totient ≤ 2 ^ d := (Nat.totient_le d).trans Nat.lt_two_pow_self.le
  calc cycMulFactor d ≤ 2 ^ d * (2 ^ (d + 1)) ^ (2 * d) :=
        Nat.mul_le_mul h2 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _)
          (Nat.mul_le_mul_left 2 (Nat.totient_le d))))
    _ = 2 ^ (2 * d ^ 2 + 3 * d) := by rw [← pow_mul, ← pow_add]; congr 1; ring

end CycVecArith

end ShortestVectorLIP.ShrunkSubspace
