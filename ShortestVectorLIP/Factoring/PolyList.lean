import Mathlib

/-!
# Polynomials as coefficient lists

This module provides the list-polynomial arithmetic used by the polynomial tools of the factoring
algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, Sect. 3]: a polynomial is a list of
coefficients, lowest degree first, read by `toPoly` exactly as `toPolyZ` of
`Algorithm/Oracles.lean` reads integer lists (`toPoly l = ∑ i, C l[i] * X ^ i`). Every
operation is a computable function on lists, deterministic and iterative (loops are
`Nat.iterate` with explicit fuel), with a correspondence lemma to Mathlib's `Polynomial`.

## Main definitions and results

* `toPoly`, `coeff_toPoly`, `toPoly_cons`, `toPoly_append`: the reading of a list.
* `trim` (drop trailing zeros), `deg`, `lead`: `deg_eq : deg l = (toPoly l).natDegree`,
  `lead_eq : lead l = (toPoly l).leadingCoeff`, `length_trim`.
* `add`, `neg`, `sub`, `smul`, `shift`, `mul`, `derivL`, `List.map`: `toPoly_add`, `toPoly_neg`,
  `toPoly_sub`, `toPoly_smul`, `toPoly_shift`, `toPoly_mul`, `toPoly_derivL`, `toPoly_map`, with
  length formulas.
* Long division by a monic polynomial over a commutative ring (`divModMonic`, `modMonic`):
  `toPoly_divModMonic_fst = /ₘ`, `toPoly_divModMonic_snd = %ₘ` ([vzGG, Sect. 2.4, Algorithm 2.5]).
* Over a field: division with remainder (`divModF`, matching Mathlib's `/` and `%`), the monic
  gcd by Euclid's algorithm (`gcdF`, `toPoly_gcdF : = gcd`; [vzGG, Algorithm 3.5]), and the
  inverse modulo a monic polynomial (`invModF`, `invModF_spec`; a half-extended variant of
  [vzGG, Algorithm 3.6] with the cofactor reduced modulo `h` at every step).
* Over `ℤ`: content and primitive part (`contentZ`, `primPartZ`, `primPartZ_spec`; [vzGG,
  Sect. 6.2]), exact division (`divExactZ`, `divExactZ_spec`), reduction of the coefficients
  modulo `m` into `[0, m)` (`modZ`), reduction to and lifting from `ZMod p` (`toZMod`, `ofZMod`).
* Sizes in exact division: every partial quotient coefficient is `0` or the corresponding
  coefficient of the true quotient `q` (`DivExactInv`, `divExactInv_step`), so the intermediate
  values satisfy `|Q_n| ≤ |q_n|` and `|r_n| ≤ |f_n| + (Σ |q_i|)(Σ |g_j|)`
  (`divExactZ_iterate_bound`; `abs_coeff_mul_le`), and with Mignotte's bound
  (`sumAbsCoeff_le_of_dvd`) at most `|f_n| + ((n+1) 2^n Σ |f_i|)²` (`divExactZ_iterate_bound'`).
* **Mignotte's factor bound** ([vzGG, Sect. 6.6, Cor. 6.33], [LLL82, proof of (3.6)] citing
  Mignotte [10]):
  `natAbs_coeff_le_of_dvd` (`|g_i| ≤ 2^{deg g} Σ |f_j|`), adapted from
  `ShortestVectorLIP.BSBounds.natAbs_coeff_le_of_dvd` (same proof, re-proved here so that this
  file imports only Mathlib), and the Euclidean-norm form `sq_coeff_le_of_dvd`
  (`|g_i|² ≤ 4^{deg g} Σ f_j²`, Landau's inequality `mahlerMeasure_le_sqrt_sum_sq_norm_coeff`).
* Operation counts (`divStepOps`, `divModMonicOps`, `modMonicOps`, `divModFOps`, `gcdFOps`,
  `invModFOps`, `primPartZOps`, `divExactZOps`): one unit per arithmetic operation or comparison
  on coefficients, as functions of bounds on the list lengths; the length lemmas
  (`length_divModMonic_snd_le`, `length_divModMonic_fst_le`, `length_modMonic_le`,
  `length_gcdF_le`, `invModF_spec`, `length_divExactZ_le`, …) make them applicable. These are
  declared costs, as in `Algorithm/HNFMod.lean`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
* [vzGG] J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-! ### Reading a list as a polynomial -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The polynomial with coefficient list `l`, lowest degree first. The formula is that of
`toPolyZ` in `Algorithm/Oracles.lean`, so the two agree on `List ℤ` by definition. -/
noncomputable def toPoly (l : List R) : R[X] :=
  ∑ i : Fin l.length, C l[i] * X ^ (i : ℕ)

/-- `toPoly` as a sum over `Finset.range`. -/
theorem toPoly_eq_sum_range (l : List R) :
    toPoly l = ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i := by
  rw [toPoly, ← Fin.sum_univ_eq_sum_range (fun i => C (l.getD i 0) * X ^ i) l.length]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

/-- The coefficients of `toPoly l` are the entries of `l`. -/
theorem coeff_toPoly (l : List R) (n : ℕ) : (toPoly l).coeff n = l.getD n 0 := by
  rw [toPoly_eq_sum_range, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 hn)]

/-- Two lists read as the same polynomial iff their padded entries agree. -/
theorem toPoly_eq_toPoly_iff {a b : List R} :
    toPoly a = toPoly b ↔ ∀ n, a.getD n 0 = b.getD n 0 := by
  constructor
  · intro h n
    rw [← coeff_toPoly, ← coeff_toPoly, h]
  · intro h
    ext n
    rw [coeff_toPoly, coeff_toPoly, h]

@[simp] theorem toPoly_nil : toPoly ([] : List R) = 0 := by
  ext n
  simp [coeff_toPoly]

theorem toPoly_cons (a : R) (l : List R) : toPoly (a :: l) = C a + X * toPoly l := by
  ext n
  rw [coeff_add, coeff_C, coeff_toPoly]
  cases n with
  | zero => simp
  | succ n => simp [coeff_X_mul, coeff_toPoly]

theorem toPoly_singleton (a : R) : toPoly [a] = C a := by
  rw [toPoly_cons, toPoly_nil, mul_zero, add_zero]

theorem toPoly_append (l₁ l₂ : List R) :
    toPoly (l₁ ++ l₂) = toPoly l₁ + X ^ l₁.length * toPoly l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, toPoly_cons, toPoly_cons, ih, List.length_cons, pow_succ', mul_add,
      add_assoc, mul_assoc]

theorem toPoly_replicate_zero (k : ℕ) : toPoly (List.replicate k (0 : R)) = 0 := by
  ext n
  rw [coeff_toPoly, coeff_zero]
  by_cases h : n < k
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 h)]

/-- Trailing zeros do not change the polynomial. -/
theorem toPoly_append_replicate_zero (l : List R) (k : ℕ) :
    toPoly (l ++ List.replicate k 0) = toPoly l := by
  rw [toPoly_append, toPoly_replicate_zero, mul_zero, add_zero]

/-- Coefficients at or beyond the length vanish. -/
theorem coeff_toPoly_eq_zero {l : List R} {n : ℕ} (hn : l.length ≤ n) : (toPoly l).coeff n = 0 := by
  rw [coeff_toPoly, List.getD_eq_default _ _ hn]

/-- The degree of `toPoly l` is below the length of `l`. -/
theorem degree_toPoly_lt (l : List R) : (toPoly l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  exact coeff_toPoly_eq_zero (by exact_mod_cast hm)

/-- The degree of `toPoly l` is at most the length of `l` minus one. -/
theorem natDegree_toPoly_le (l : List R) : (toPoly l).natDegree ≤ l.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have h1 : l.length - 1 < N := by exact_mod_cast hN
  exact coeff_toPoly_eq_zero (by omega)

/-- A list with nonzero last entry has degree `length - 1`. -/
theorem natDegree_toPoly_of_getLast_ne_zero {l : List R} (hl : l ≠ []) (h : l.getLast hl ≠ 0) :
    (toPoly l).natDegree = l.length - 1 := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  have hc : (toPoly l).coeff (l.length - 1) = l.getLast hl := by
    rw [coeff_toPoly, List.getD_eq_getElem _ _ (by omega), List.getLast_eq_getElem]
  refine le_antisymm (natDegree_toPoly_le l) (le_natDegree_of_ne_zero ?_)
  rw [hc]
  exact h

/-- A list with nonzero last entry has leading coefficient its last entry. -/
theorem leadingCoeff_toPoly_of_getLast_ne_zero {l : List R} (hl : l ≠ []) (h : l.getLast hl ≠ 0) :
    (toPoly l).leadingCoeff = l.getLast hl := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  rw [leadingCoeff, natDegree_toPoly_of_getLast_ne_zero hl h, coeff_toPoly,
    List.getD_eq_getElem _ _ (by omega), List.getLast_eq_getElem]

/-- The canonical list of a polynomial: its coefficients up to the degree. -/
noncomputable def ofPoly (p : R[X]) : List R :=
  (List.range (p.natDegree + 1)).map p.coeff

theorem length_ofPoly (p : R[X]) : (ofPoly p).length = p.natDegree + 1 := by
  simp [ofPoly]

/-- `ofPoly p` represents `p`. -/
theorem toPoly_ofPoly (p : R[X]) : toPoly (ofPoly p) = p := by
  ext n
  rw [coeff_toPoly]
  by_cases hn : n < p.natDegree + 1
  · rw [List.getD_eq_getElem _ _ (by rw [length_ofPoly]; exact hn)]
    simp [ofPoly]
  · rw [List.getD_eq_default _ _ (by rw [length_ofPoly]; omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]

/-! ### Arithmetic on lists -/

/-- Sum of coefficient lists. -/
def add : List R → List R → List R
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: add l m

@[simp] theorem add_nil_left (m : List R) : add [] m = m := by
  cases m <;> rfl

@[simp] theorem add_nil_right (l : List R) : add l [] = l := by
  cases l <;> rfl

theorem toPoly_add (a b : List R) : toPoly (add a b) = toPoly a + toPoly b := by
  induction a generalizing b with
  | nil => simp
  | cons x l ih =>
    cases b with
    | nil => simp
    | cons y m =>
      rw [add, toPoly_cons, toPoly_cons, toPoly_cons, ih, C_add]
      noncomm_ring

theorem length_add (a b : List R) : (add a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x l ih =>
    cases b with
    | nil => simp
    | cons y m => simp [add, ih, Nat.succ_max_succ]

/-- Scalar multiple `c • l` of a coefficient list. -/
def smul (c : R) (l : List R) : List R := l.map (c * ·)

theorem toPoly_smul (c : R) (l : List R) : toPoly (smul c l) = C c * toPoly l := by
  ext n
  rw [coeff_C_mul, coeff_toPoly, coeff_toPoly, smul]
  by_cases h : n < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 h),
      List.getD_eq_default _ _ (not_lt.1 h), mul_zero]

@[simp] theorem length_smul (c : R) (l : List R) : (smul c l).length = l.length := by
  simp [smul]

/-- Multiplication by `X ^ k`: `k` zeros in front. -/
def shift (k : ℕ) (l : List R) : List R := List.replicate k 0 ++ l

theorem toPoly_shift (k : ℕ) (l : List R) : toPoly (shift k l) = X ^ k * toPoly l := by
  rw [shift, toPoly_append, toPoly_replicate_zero, zero_add, List.length_replicate]

@[simp] theorem length_shift (k : ℕ) (l : List R) : (shift k l).length = k + l.length := by
  simp [shift]

/-- Product of coefficient lists (schoolbook). -/
def mul : List R → List R → List R
  | [], _ => []
  | a :: l, m => add (smul a m) (0 :: mul l m)

theorem toPoly_mul (a b : List R) : toPoly (mul a b) = toPoly a * toPoly b := by
  induction a with
  | nil => simp [mul]
  | cons x l ih =>
    rw [mul, toPoly_add, toPoly_smul, toPoly_cons, toPoly_cons, ih, C_0, zero_add, add_mul,
      mul_assoc]

theorem length_mul_le (a b : List R) : (mul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [mul]
  | cons x l ih =>
    rw [mul, length_add, length_smul, List.length_cons, List.length_cons]
    omega

theorem length_mul_le' (a b : List R) (hb : b ≠ []) : (mul a b).length ≤ a.length + b.length - 1 := by
  have hb' : 0 < b.length := List.length_pos_iff.2 hb
  induction a with
  | nil => simp [mul]
  | cons x l ih =>
    rw [mul, length_add, length_smul, List.length_cons, List.length_cons]
    omega

/-- Formal derivative: entry `j` of `derivLAux i l` is `l[j] * (i + j)`. -/
def derivLAux : ℕ → List R → List R
  | _, [] => []
  | i, a :: l => (a * (i : R)) :: derivLAux (i + 1) l

/-- The formal derivative of a coefficient list. -/
def derivL (l : List R) : List R := derivLAux 1 l.tail

theorem getD_derivLAux (i : ℕ) (l : List R) (j : ℕ) :
    (derivLAux i l).getD j 0 = l.getD j 0 * ((i + j : ℕ) : R) := by
  induction l generalizing i j with
  | nil => simp [derivLAux]
  | cons a l ih =>
    cases j with
    | zero => simp [derivLAux]
    | succ j =>
      rw [derivLAux, List.getD_cons_succ, ih, List.getD_cons_succ]
      congr 2
      omega

@[simp] theorem length_derivLAux (i : ℕ) (l : List R) : (derivLAux i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp [derivLAux, ih]

theorem length_derivL (l : List R) : (derivL l).length = l.length - 1 := by
  simp [derivL]

theorem toPoly_derivL (l : List R) : toPoly (derivL l) = derivative (toPoly l) := by
  ext n
  rw [coeff_derivative, coeff_toPoly, coeff_toPoly, derivL, getD_derivLAux]
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.tail_cons, List.getD_cons_succ, Nat.cast_add, Nat.cast_one]
    rw [add_comm (1 : R)]

theorem toPoly_map {S : Type*} [Semiring S] (φ : R →+* S) (l : List R) :
    toPoly (l.map φ) = (toPoly l).map φ := by
  ext n
  rw [coeff_map, coeff_toPoly, coeff_toPoly]
  by_cases h : n < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 h),
      List.getD_eq_default _ _ (not_lt.1 h), map_zero]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Negation of a coefficient list. -/
def neg (l : List R) : List R := l.map (- ·)

theorem toPoly_neg (l : List R) : toPoly (neg l) = -toPoly l := by
  ext n
  rw [coeff_neg, coeff_toPoly, coeff_toPoly, neg]
  by_cases h : n < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 h),
      List.getD_eq_default _ _ (not_lt.1 h), neg_zero]

@[simp] theorem length_neg (l : List R) : (neg l).length = l.length := by
  simp [neg]

/-- Difference of coefficient lists. -/
def sub (a b : List R) : List R := add a (neg b)

theorem toPoly_sub (a b : List R) : toPoly (sub a b) = toPoly a - toPoly b := by
  rw [sub, toPoly_add, toPoly_neg, sub_eq_add_neg]

theorem length_sub (a b : List R) : (sub a b).length = max a.length b.length := by
  rw [sub, length_add, length_neg]

end Ring

/-! ### Trailing zeros, degree and leading coefficient -/

section Trim

variable {R : Type*} [Semiring R] [DecidableEq R]

/-- `a :: t` with trailing zeros removed, given that `t` has none. -/
def trimCons (a : R) (t : List R) : List R := if t = [] ∧ a = 0 then [] else a :: t

/-- Remove the trailing zeros of a coefficient list. -/
def trim : List R → List R
  | [] => []
  | a :: l => trimCons a (trim l)

@[simp] theorem trim_nil : trim ([] : List R) = [] := rfl

theorem trim_cons (a : R) (l : List R) : trim (a :: l) = trimCons a (trim l) := rfl

theorem toPoly_trim (l : List R) : toPoly (trim l) = toPoly l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [trim_cons, trimCons]
    split_ifs with h
    · rw [toPoly_nil, toPoly_cons, ← ih, h.1, h.2, toPoly_nil, C_0, mul_zero, add_zero]
    · rw [toPoly_cons, toPoly_cons, ih]

theorem trim_getLast_ne_zero (l : List R) (h : trim l ≠ []) : (trim l).getLast h ≠ 0 := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    simp only [trim_cons, trimCons] at h ⊢
    split_ifs at h ⊢ with hc
    · exact absurd rfl h
    · by_cases ht : trim l = []
      · simp only [ht]
        intro ha
        exact hc ⟨ht, ha⟩
      · rw [List.getLast_cons ht]
        exact ih ht

theorem length_trim_le (l : List R) : (trim l).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [trim_cons, trimCons]
    split_ifs <;> simp [ih]

theorem trim_eq_nil_iff (l : List R) : trim l = [] ↔ toPoly l = 0 := by
  constructor
  · intro h
    rw [← toPoly_trim, h, toPoly_nil]
  · intro h
    by_contra hne
    have h1 := natDegree_toPoly_of_getLast_ne_zero hne (trim_getLast_ne_zero l hne)
    have h2 := leadingCoeff_toPoly_of_getLast_ne_zero hne (trim_getLast_ne_zero l hne)
    rw [toPoly_trim, h, leadingCoeff_zero] at h2
    exact trim_getLast_ne_zero l hne h2.symm

/-- The degree of a coefficient list: that of the polynomial it represents (`0` for zero). -/
def deg (l : List R) : ℕ := (trim l).length - 1

/-- The leading coefficient of a coefficient list (`0` for zero). -/
def lead (l : List R) : R := (trim l).getLastD 0

theorem deg_eq (l : List R) : deg l = (toPoly l).natDegree := by
  by_cases h : trim l = []
  · rw [deg, h, (trim_eq_nil_iff l).1 h]
    rfl
  · rw [deg, ← natDegree_toPoly_of_getLast_ne_zero h (trim_getLast_ne_zero l h), toPoly_trim]

theorem lead_eq (l : List R) : lead l = (toPoly l).leadingCoeff := by
  by_cases h : trim l = []
  · rw [lead, h, (trim_eq_nil_iff l).1 h]
    rfl
  · rw [lead, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some,
      ← leadingCoeff_toPoly_of_getLast_ne_zero h (trim_getLast_ne_zero l h), toPoly_trim]

/-- The length of the trimmed list is the number of coefficients up to the degree. -/
theorem length_trim (l : List R) :
    (trim l).length = if toPoly l = 0 then 0 else (toPoly l).natDegree + 1 := by
  split_ifs with h
  · rw [(trim_eq_nil_iff l).2 h, List.length_nil]
  · have hne : trim l ≠ [] := fun h' => h ((trim_eq_nil_iff l).1 h')
    have := natDegree_toPoly_of_getLast_ne_zero hne (trim_getLast_ne_zero l hne)
    rw [toPoly_trim] at this
    have hpos : 0 < (trim l).length := List.length_pos_iff.2 hne
    omega

theorem length_trim_of_ne_zero {l : List R} (h : toPoly l ≠ 0) :
    (trim l).length = deg l + 1 := by
  rw [length_trim, ite_eq_right h, deg_eq]

theorem trim_trim (l : List R) : trim (trim l) = trim l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [trim_cons, trimCons]
    split_ifs with h
    · rfl
    · rw [trim_cons, ih, trimCons, ite_eq_right h]

end Trim

/-! ### Long division by a monic polynomial -/

section DivMonic

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- The division loop is finished: the remainder is zero or of degree below `deg g`. -/
def DivDone (g r : List R) : Prop := trim r = [] ∨ deg r < deg g

instance (g r : List R) : Decidable (DivDone g r) := by
  unfold DivDone
  infer_instance

/-- One step of long division by `g` on the state `(q, r)`: unless finished, subtract
`lead r · X^{deg r - deg g} · g` from `r` and add the monomial to `q`. -/
def divStep (g : List R) (s : List R × List R) : List R × List R :=
  if DivDone g s.2 then s
  else (add s.1 (shift (deg s.2 - deg g) [lead s.2]),
    sub s.2 (shift (deg s.2 - deg g) (smul (lead s.2) g)))

/-- **Long division** of `f` by a monic `g`: `f.length` steps of `divStep (trim g)` from
`([], f)`; returns `(q, r)` with `f = q g + r`, `deg r < deg g` (`divModMonic_spec`). -/
def divModMonic (f g : List R) : List R × List R :=
  (divStep (trim g))^[f.length] ([], f)

/-- The remainder of `f` modulo a monic `g`, without trailing zeros. -/
def modMonic (f g : List R) : List R := trim (divModMonic f g).2

theorem divStep_of_done {g : List R} {s : List R × List R} (h : DivDone g s.2) :
    divStep g s = s := by
  rw [divStep, ite_eq_left h]

/-- `q g + r` is invariant under a division step. -/
theorem divStep_inv (g : List R) (s : List R × List R) :
    toPoly (divStep g s).1 * toPoly g + toPoly (divStep g s).2 =
      toPoly s.1 * toPoly g + toPoly s.2 := by
  unfold divStep
  split_ifs with h
  · rfl
  · simp only [toPoly_add, toPoly_sub, toPoly_shift, toPoly_smul, toPoly_singleton]
    ring

theorem deg_trim (l : List R) : deg (trim l) = deg l := by
  rw [deg_eq, deg_eq, toPoly_trim]

theorem lead_trim (l : List R) : lead (trim l) = lead l := by
  rw [lead_eq, lead_eq, toPoly_trim]

theorem length_trim_le_deg_succ (l : List R) : (trim l).length ≤ deg l + 1 := by
  unfold deg
  omega

theorem deg_succ_eq {l : List R} (h : trim l ≠ []) : deg l + 1 = (trim l).length := by
  have := List.length_pos_iff.2 h
  unfold deg
  omega

theorem deg_lt_length {l : List R} (h : trim l ≠ []) : deg l < l.length := by
  have h1 := deg_succ_eq h
  have h2 := length_trim_le l
  omega

/-- In a step on a monic divisor, the remainder strictly shrinks: its trimmed length (`0` for
zero, else degree plus one) drops. -/
theorem length_trim_divStep_lt [Nontrivial R] {g : List R} (hg : (toPoly g).Monic)
    {s : List R × List R} (h : ¬ DivDone g s.2) :
    (trim (divStep g s).2).length < (trim s.2).length := by
  have h' := h
  unfold DivDone at h'
  push Not at h'
  obtain ⟨hr, hdeg⟩ := h'
  have hr0 : toPoly s.2 ≠ 0 := fun h0 => hr ((trim_eq_nil_iff _).2 h0)
  rw [divStep, ite_eq_right h]
  dsimp only
  have hc0 : lead s.2 ≠ 0 := by
    rw [lead_eq]
    exact leadingCoeff_ne_zero.2 hr0
  have hq : toPoly (shift (deg s.2 - deg g) (smul (lead s.2) g)) =
      C (lead s.2) * X ^ (deg s.2 - deg g) * toPoly g := by
    rw [toPoly_shift, toPoly_smul]
    ring
  have hP0 : C (lead s.2) * X ^ (deg s.2 - deg g) ≠ 0 := by
    intro h0
    have := congrArg leadingCoeff h0
    rw [leadingCoeff_C_mul_X_pow, leadingCoeff_zero] at this
    exact hc0 this
  have hlcq : (C (lead s.2) * X ^ (deg s.2 - deg g) * toPoly g).leadingCoeff = lead s.2 := by
    rw [leadingCoeff_mul_monic hg, leadingCoeff_C_mul_X_pow]
  have hdq : (C (lead s.2) * X ^ (deg s.2 - deg g) * toPoly g).natDegree =
      (toPoly s.2).natDegree := by
    rw [← hg.natDegree_mul_comm, hg.natDegree_mul' hP0, natDegree_C_mul_X_pow _ _ hc0]
    rw [deg_eq, deg_eq] at hdeg ⊢
    omega
  have hQ0 : C (lead s.2) * X ^ (deg s.2 - deg g) * toPoly g ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hlcq
    exact hc0 hlcq.symm
  have hlt : (toPoly s.2 - C (lead s.2) * X ^ (deg s.2 - deg g) * toPoly g).degree <
      (toPoly s.2).degree := by
    apply degree_sub_lt_left
    · rw [degree_eq_natDegree hr0, degree_eq_natDegree hQ0, hdq]
    · exact hr0
    · rw [hlcq, lead_eq]
  rw [length_trim, length_trim, toPoly_sub, hq, ite_eq_right hr0]
  split_ifs with h0
  · omega
  · have := natDegree_lt_natDegree h0 hlt
    omega

/-- After `t` steps, the division is finished or the remainder has shrunk by `t`. -/
theorem divStep_iterate_progress [Nontrivial R] {g : List R} (hg : (toPoly g).Monic)
    (s : List R × List R) (t : ℕ) :
    DivDone g ((divStep g)^[t] s).2 ∨
      (trim ((divStep g)^[t] s).2).length + t ≤ (trim s.2).length := by
  induction t with
  | zero => right; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · left
      rw [divStep_of_done h]
      exact h
    · by_cases hd : DivDone g ((divStep g)^[t] s).2
      · left
        rw [divStep_of_done hd]
        exact hd
      · right
        have := length_trim_divStep_lt hg hd
        omega

theorem divModMonic_done [Nontrivial R] {f g : List R} (hg : (toPoly g).Monic) :
    DivDone (trim g) (divModMonic f g).2 := by
  have hg' : (toPoly (trim g)).Monic := by rwa [toPoly_trim]
  have hf := length_trim_le f
  rcases divStep_iterate_progress hg' ([], f) f.length with h | h
  · exact h
  · left
    apply List.eq_nil_of_length_eq_zero
    rw [divModMonic]
    dsimp only at h
    omega

theorem divModMonic_inv (f g : List R) :
    toPoly f = toPoly (divModMonic f g).1 * toPoly g + toPoly (divModMonic f g).2 := by
  have key : ∀ t, toPoly ((divStep (trim g))^[t] ([], f)).1 * toPoly (trim g) +
      toPoly ((divStep (trim g))^[t] ([], f)).2 = toPoly f := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', divStep_inv, ih]
  rw [divModMonic, ← toPoly_trim g, key]

/-- **Correctness of long division** by a monic polynomial. -/
theorem divModMonic_spec [Nontrivial R] {f g : List R} (hg : (toPoly g).Monic) :
    toPoly f = toPoly (divModMonic f g).1 * toPoly g + toPoly (divModMonic f g).2 ∧
      (toPoly (divModMonic f g).2).degree < (toPoly g).degree := by
  refine ⟨divModMonic_inv f g, ?_⟩
  have hg0 : toPoly g ≠ 0 := hg.ne_zero
  rcases divModMonic_done (f := f) hg with h | h
  · rw [(trim_eq_nil_iff _).1 h, degree_zero]
    exact bot_lt_iff_ne_bot.2 (fun h' => hg0 (degree_eq_bot.1 h'))
  · rw [deg_trim, deg_eq, deg_eq] at h
    rw [degree_eq_natDegree hg0]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast h)

theorem toPoly_divModMonic_fst [Nontrivial R] {f g : List R} (hg : (toPoly g).Monic) :
    toPoly (divModMonic f g).1 = toPoly f /ₘ toPoly g := by
  obtain ⟨h1, h2⟩ := divModMonic_spec (f := f) hg
  refine ((div_modByMonic_unique _ _ hg ⟨?_, h2⟩).1).symm
  rw [h1]
  ring

theorem toPoly_divModMonic_snd [Nontrivial R] {f g : List R} (hg : (toPoly g).Monic) :
    toPoly (divModMonic f g).2 = toPoly f %ₘ toPoly g := by
  obtain ⟨h1, h2⟩ := divModMonic_spec (f := f) hg
  refine ((div_modByMonic_unique (toPoly (divModMonic f g).1) _ hg ⟨?_, h2⟩).2).symm
  rw [h1]
  ring

theorem toPoly_modMonic [Nontrivial R] {f g : List R} (hg : (toPoly g).Monic) :
    toPoly (modMonic f g) = toPoly f %ₘ toPoly g := by
  rw [modMonic, toPoly_trim, toPoly_divModMonic_snd hg]

/-- The remainder has at most `deg g` coefficients. -/
theorem length_modMonic_le [Nontrivial R] {f g : List R} (hg : (toPoly g).Monic) :
    (modMonic f g).length ≤ deg g := by
  have h2 := (divModMonic_spec (f := f) hg).2
  rw [modMonic, length_trim, deg_eq]
  split_ifs with h0
  · exact Nat.zero_le _
  · have hg0 : toPoly g ≠ 0 := hg.ne_zero
    have := natDegree_lt_natDegree h0 h2
    omega

/-- A step does not lengthen the remainder list. -/
theorem length_divStep_trim_snd_le (g : List R) (s : List R × List R) :
    (divStep (trim g) s).2.length ≤ s.2.length := by
  unfold divStep
  split_ifs with h
  · exact le_rfl
  · unfold DivDone at h
    push Not at h
    obtain ⟨hr, hdeg⟩ := h
    rw [deg_trim] at hdeg ⊢
    simp only [length_sub, length_shift, length_smul]
    have h1 := deg_succ_eq hr
    have h2 := length_trim_le s.2
    have h3 := length_trim_le_deg_succ g
    omega

/-- A step keeps the quotient list within `length r - deg g` entries. -/
theorem length_divStep_trim_fst_le (g : List R) (s : List R × List R) :
    (divStep (trim g) s).1.length ≤ max s.1.length (s.2.length - deg g) := by
  unfold divStep
  split_ifs with h
  · exact le_max_left _ _
  · unfold DivDone at h
    push Not at h
    obtain ⟨hr, hdeg⟩ := h
    rw [deg_trim] at hdeg ⊢
    simp only [length_add, length_shift, List.length_singleton]
    have h1 := deg_succ_eq hr
    have h2 := length_trim_le s.2
    omega

theorem length_divModMonic_snd_le (f g : List R) : (divModMonic f g).2.length ≤ f.length := by
  have key : ∀ t, ((divStep (trim g))^[t] ([], f)).2.length ≤ f.length := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (length_divStep_trim_snd_le g _).trans ih
  exact key _

theorem length_divModMonic_fst_le (f g : List R) :
    (divModMonic f g).1.length ≤ f.length - deg g := by
  have key : ∀ t, ((divStep (trim g))^[t] ([], f)).2.length ≤ f.length ∧
      ((divStep (trim g))^[t] ([], f)).1.length ≤ f.length - deg g := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(length_divStep_trim_snd_le g _).trans ih.1, ?_⟩
      have := length_divStep_trim_fst_le g ((divStep (trim g))^[t] ([], f))
      omega
  exact (key _).2

/-- Operation count of one division step on a remainder of length at most `L` and a divisor of
length at most `M`: trimming the remainder for the test, its degree and its leading coefficient
(`3 L` comparisons), the degree of the divisor (`M`), the scalar multiple (`M`), the subtraction
(`L`) and the update of the quotient (`L`). -/
def divStepOps (L M : ℕ) : ℕ := 5 * L + 2 * M + 1

/-- Operation count of `divModMonic f g` for `f.length ≤ L`, `g.length ≤ M`: trimming `g`, then
`L` steps on lists of length at most `L` (`length_divModMonic_snd_le`). -/
def divModMonicOps (L M : ℕ) : ℕ := M + L * divStepOps L M

/-- Operation count of `modMonic`: the division and the final trim. -/
def modMonicOps (L M : ℕ) : ℕ := divModMonicOps L M + L

end DivMonic

/-! ### Division, gcd and inverses over a field -/

section Field

variable {K : Type*} [Field K] [DecidableEq K]

/-- Division with remainder over a field: divide by the monic `(lead g)⁻¹ g`. -/
def divModF (f g : List K) : List K × List K :=
  (smul (lead g)⁻¹ (divModMonic f (smul (lead g)⁻¹ g)).1, (divModMonic f (smul (lead g)⁻¹ g)).2)

theorem monic_smul_lead_inv {g : List K} (hg : toPoly g ≠ 0) :
    (toPoly (smul (lead g)⁻¹ g)).Monic := by
  rw [toPoly_smul, lead_eq]
  exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hg))

theorem toPoly_divModF_fst {f g : List K} (hg : toPoly g ≠ 0) :
    toPoly (divModF f g).1 = toPoly f / toPoly g := by
  rw [divModF, toPoly_smul, toPoly_divModMonic_fst (monic_smul_lead_inv hg), div_def, toPoly_smul,
    lead_eq, mul_comm (C _) (toPoly g)]

theorem toPoly_divModF_snd {f g : List K} (hg : toPoly g ≠ 0) :
    toPoly (divModF f g).2 = toPoly f % toPoly g := by
  rw [divModF, toPoly_divModMonic_snd (monic_smul_lead_inv hg), mod_def, toPoly_smul, lead_eq,
    mul_comm (C _) (toPoly g)]

theorem length_divModF_snd_le (f g : List K) : (divModF f g).2.length ≤ f.length :=
  length_divModMonic_snd_le _ _

theorem length_divModF_fst_le (f g : List K) : (divModF f g).1.length ≤ f.length := by
  rw [divModF, length_smul]
  exact (length_divModMonic_fst_le _ _).trans (Nat.sub_le _ _)

/-- Over a field the remainder has smaller degree. -/
theorem length_trim_divModF_snd_lt {f g : List K} (hg : toPoly g ≠ 0) :
    (trim (divModF f g).2).length < (trim g).length := by
  rw [length_trim, length_trim, toPoly_divModF_snd hg, ite_eq_right hg]
  split_ifs with h0
  · omega
  · have := natDegree_lt_natDegree h0 (EuclideanDomain.mod_lt (toPoly f) hg)
    omega

/-- Operation count of `divModF` for lengths at most `L` and `M`: the leading coefficient and its
inverse (`M + 1`), the normalization of `g` (`M`), the division and the scaling of the quotient
(`L`). -/
def divModFOps (L M : ℕ) : ℕ := 2 * M + 1 + divModMonicOps L M + L

/-- One step of Euclid's algorithm on `(x, y)`: `(y, x mod y)`, unless `y = 0`. -/
def gcdStep (s : List K × List K) : List K × List K :=
  if trim s.2 = [] then s else (s.2, (divModF s.1 s.2).2)

/-- **The monic gcd** of `a` and `b` by Euclid's algorithm with `b.length + 1` steps, normalized
by the inverse of the leading coefficient ([vzGG, Algorithm 3.5]). -/
def gcdF (a b : List K) : List K :=
  smul (lead (trim (gcdStep^[b.length + 1] (a, b)).1))⁻¹ (trim (gcdStep^[b.length + 1] (a, b)).1)

theorem gcdStep_dvd_iff (s : List K × List K) (d : K[X]) :
    (d ∣ toPoly (gcdStep s).1 ∧ d ∣ toPoly (gcdStep s).2) ↔ (d ∣ toPoly s.1 ∧ d ∣ toPoly s.2) := by
  unfold gcdStep
  split_ifs with h
  · exact Iff.rfl
  · have h0 : toPoly s.2 ≠ 0 := fun h0 => h ((trim_eq_nil_iff _).2 h0)
    dsimp only
    rw [toPoly_divModF_snd h0]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(EuclideanDomain.dvd_mod_iff h1).1 h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (EuclideanDomain.dvd_mod_iff h2).2 h1⟩

theorem gcdStep_iterate_dvd_iff (s : List K × List K) (t : ℕ) (d : K[X]) :
    (d ∣ toPoly (gcdStep^[t] s).1 ∧ d ∣ toPoly (gcdStep^[t] s).2) ↔
      (d ∣ toPoly s.1 ∧ d ∣ toPoly s.2) := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih => rw [Function.iterate_succ_apply', gcdStep_dvd_iff, ih]

theorem gcdStep_iterate_progress (s : List K × List K) (t : ℕ) :
    trim (gcdStep^[t] s).2 = [] ∨ (trim (gcdStep^[t] s).2).length + t ≤ (trim s.2).length := by
  induction t with
  | zero => right; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases hd : trim (gcdStep^[t] s).2 = []
    · left
      rw [gcdStep, ite_eq_left hd]
      exact hd
    · rcases ih with h | h
      · exact absurd h hd
      · right
        rw [gcdStep, ite_eq_right hd]
        have h0 : toPoly (gcdStep^[t] s).2 ≠ 0 := fun h0 => hd ((trim_eq_nil_iff _).2 h0)
        have := length_trim_divModF_snd_lt (f := (gcdStep^[t] s).1) h0
        dsimp only
        omega

theorem gcdStep_iterate_final (a b : List K) : trim (gcdStep^[b.length + 1] (a, b)).2 = [] := by
  rcases gcdStep_iterate_progress (a, b) (b.length + 1) with h | h
  · exact h
  · have := length_trim_le b
    dsimp only at h
    omega

/-- **Correctness of `gcdF`**: it computes Mathlib's (normalized, i.e. monic) `gcd`. -/
theorem toPoly_gcdF (a b : List K) : toPoly (gcdF a b) = gcd (toPoly a) (toPoly b) := by
  set x := toPoly (gcdStep^[b.length + 1] (a, b)).1 with hx
  have hy : toPoly (gcdStep^[b.length + 1] (a, b)).2 = 0 :=
    (trim_eq_nil_iff _).1 (gcdStep_iterate_final a b)
  have hiff : ∀ d, d ∣ x ↔ (d ∣ toPoly a ∧ d ∣ toPoly b) := by
    intro d
    rw [← gcdStep_iterate_dvd_iff (a, b) (b.length + 1) d, hy, ← hx]
    simp
  have h1 : gcd (toPoly a) (toPoly b) ∣ x := (hiff _).2 ⟨gcd_dvd_left _ _, gcd_dvd_right _ _⟩
  have h2 : x ∣ gcd (toPoly a) (toPoly b) := by
    obtain ⟨ha, hb⟩ := (hiff x).1 dvd_rfl
    exact dvd_gcd ha hb
  rw [gcd_eq_normalize h1 h2, gcdF, toPoly_smul, toPoly_trim, lead_trim, lead_eq, ← hx,
    normalize_apply]
  by_cases hx0 : x = 0
  · rw [hx0]
    simp
  · rw [coe_normUnit_of_ne_zero hx0, mul_comm]

theorem length_gcdF_le (a b : List K) : (gcdF a b).length ≤ max a.length b.length := by
  have key : ∀ t, (gcdStep^[t] (a, b)).1.length ≤ max a.length b.length ∧
      (gcdStep^[t] (a, b)).2.length ≤ max a.length b.length := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      unfold gcdStep
      split_ifs
      · exact ih
      · exact ⟨ih.2, (length_divModF_snd_le _ _).trans ih.1⟩
  rw [gcdF, length_smul]
  exact (length_trim_le _).trans (key _).1

/-- Operation count of `gcdF` for inputs of lengths at most `L`: `L + 1` Euclid steps, each a
test (`L`) and a division with remainder on lists of length at most `L`, then the trim, the
leading coefficient, its inverse and the scaling (`3 L + 1`). -/
def gcdFOps (L : ℕ) : ℕ := (L + 1) * (L + divModFOps L L) + 3 * L + 1

/-- One step of the half-extended Euclidean algorithm modulo `h`: the state `((x, s), (y, t))`
keeps `h ∣ x − s g` and `h ∣ y − t g`; it becomes `((y, t), (x mod y, (s − ⌊x / y⌋ t) mod h))`. -/
def invModStep (h : List K) (st : (List K × List K) × (List K × List K)) :
    (List K × List K) × (List K × List K) :=
  if trim st.2.1 = [] then st
  else (st.2, ((divModF st.1.1 st.2.1).2,
    modMonic (sub st.1.2 (mul (divModF st.1.1 st.2.1).1 st.2.2)) h))

/-- **Inverse modulo a monic `h`**: `t` with `h ∣ t g − 1` and `deg t < deg h` when `g` and `h`
are coprime (`invModF_spec`). Euclid's algorithm on `(h, g mod h)`, tracking only the cofactor of
`g`, reduced modulo `h` (a variant of the Extended Euclidean Algorithm, [vzGG, Algorithm 3.6]);
`h.length + 1` steps. -/
def invModF (g h : List K) : List K :=
  smul (lead ((invModStep h)^[h.length + 1] ((h, []), (modMonic g h, modMonic [1] h))).1.1)⁻¹
    ((invModStep h)^[h.length + 1] ((h, []), (modMonic g h, modMonic [1] h))).1.2

/-- The invariant of the half-extended Euclidean algorithm. -/
def InvModInv (g h : List K) (st : (List K × List K) × (List K × List K)) : Prop :=
  toPoly h ∣ toPoly st.1.1 - toPoly st.1.2 * toPoly g ∧
    toPoly h ∣ toPoly st.2.1 - toPoly st.2.2 * toPoly g ∧
    (∀ d, (d ∣ toPoly st.1.1 ∧ d ∣ toPoly st.2.1) ↔ (d ∣ toPoly h ∧ d ∣ toPoly g)) ∧
    st.1.2.length ≤ deg h ∧ st.2.2.length ≤ deg h

theorem invModInv_init {g h : List K} (hh : (toPoly h).Monic) :
    InvModInv g h ((h, []), (modMonic g h, modMonic [1] h)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · dsimp only
    rw [toPoly_modMonic hh, toPoly_modMonic hh, modByMonic_eq_sub_mul_div (toPoly g) (toPoly h),
      modByMonic_eq_sub_mul_div (toPoly [1]) (toPoly h), toPoly_singleton, C_1]
    exact ⟨-(toPoly g /ₘ toPoly h) + (1 /ₘ toPoly h) * toPoly g, by ring⟩
  · intro d
    dsimp only
    rw [toPoly_modMonic hh, modByMonic_eq_sub_mul_div (toPoly g) (toPoly h)]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := dvd_add h2 (dvd_mul_of_dvd_left h1 (toPoly g /ₘ toPoly h))
      rwa [sub_add_cancel] at this
    · rintro ⟨h1, h2⟩
      exact ⟨h1, dvd_sub h2 (dvd_mul_of_dvd_left h1 _)⟩
  · simp
  · exact length_modMonic_le hh

theorem invModInv_step {g h : List K} (hh : (toPoly h).Monic) {st : (List K × List K) × (List K × List K)}
    (hI : InvModInv g h st) : InvModInv g h (invModStep h st) := by
  unfold invModStep
  split_ifs with hy
  · exact hI
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    have hy0 : toPoly st.2.1 ≠ 0 := fun h0 => hy ((trim_eq_nil_iff _).2 h0)
    refine ⟨h2, ?_, ?_, h5, length_modMonic_le hh⟩
    · dsimp only
      rw [toPoly_divModF_snd hy0, toPoly_modMonic hh, modByMonic_eq_sub_mul_div _ (toPoly h),
        toPoly_sub,
        toPoly_mul, toPoly_divModF_fst hy0, EuclideanDomain.mod_eq_sub_mul_div]
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      refine ⟨u - toPoly st.1.1 / toPoly st.2.1 * v +
        ((toPoly st.1.2 - toPoly st.1.1 / toPoly st.2.1 * toPoly st.2.2) /ₘ toPoly h) *
          toPoly g, ?_⟩
      linear_combination hu - toPoly st.1.1 / toPoly st.2.1 * hv
    · intro d
      dsimp only
      rw [← h3 d, toPoly_divModF_snd hy0]
      constructor
      · rintro ⟨e1, e2⟩
        exact ⟨(EuclideanDomain.dvd_mod_iff e1).1 e2, e1⟩
      · rintro ⟨e1, e2⟩
        exact ⟨e2, (EuclideanDomain.dvd_mod_iff e2).2 e1⟩

theorem invModStep_iterate_progress (h : List K) (st : (List K × List K) × (List K × List K))
    (t : ℕ) :
    trim ((invModStep h)^[t] st).2.1 = [] ∨
      (trim ((invModStep h)^[t] st).2.1).length + t ≤ (trim st.2.1).length := by
  induction t with
  | zero => right; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases hd : trim ((invModStep h)^[t] st).2.1 = []
    · left
      rw [invModStep, ite_eq_left hd]
      exact hd
    · rcases ih with e | e
      · exact absurd e hd
      · right
        rw [invModStep, ite_eq_right hd]
        have h0 : toPoly ((invModStep h)^[t] st).2.1 ≠ 0 :=
          fun h0 => hd ((trim_eq_nil_iff _).2 h0)
        have := length_trim_divModF_snd_lt (f := ((invModStep h)^[t] st).1.1) h0
        dsimp only
        omega

/-- **Correctness of `invModF`**: for a monic `h` and `g` coprime to `h`, `t = invModF g h`
satisfies `h ∣ t g − 1` and has at most `deg h` coefficients. -/
theorem invModF_spec {g h : List K} (hh : (toPoly h).Monic) (hcop : IsCoprime (toPoly g) (toPoly h)) :
    toPoly h ∣ toPoly (invModF g h) * toPoly g - 1 ∧ (invModF g h).length ≤ deg h := by
  set st := (invModStep h)^[h.length + 1] ((h, []), (modMonic g h, modMonic [1] h)) with hst
  have hI : InvModInv g h st := by
    rw [hst]
    have key : ∀ t, InvModInv g h ((invModStep h)^[t] ((h, []), (modMonic g h, modMonic [1] h))) := by
      intro t
      induction t with
      | zero => exact invModInv_init hh
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact invModInv_step hh ih
    exact key _
  have hy : toPoly st.2.1 = 0 := by
    apply (trim_eq_nil_iff _).1
    rcases invModStep_iterate_progress h ((h, []), (modMonic g h, modMonic [1] h)) (h.length + 1)
      with e | e
    · exact e
    · have h1 : (trim (modMonic g h)).length ≤ deg h := by
        have e : trim (modMonic g h) = modMonic g h := by
          unfold modMonic
          exact trim_trim _
        rw [e]
        exact length_modMonic_le hh
      have h2 : deg h ≤ h.length := (Nat.sub_le _ _).trans (length_trim_le h)
      dsimp only at e
      omega
  obtain ⟨h1, -, h3, h4, -⟩ := hI
  -- the first component is a unit
  have hxu : IsUnit (toPoly st.1.1) := by
    have := (h3 (toPoly st.1.1)).1 ⟨dvd_rfl, by rw [hy]; exact dvd_zero _⟩
    exact hcop.symm.isUnit_of_dvd' this.1 this.2
  obtain ⟨c, hc, hcx⟩ := Polynomial.isUnit_iff.1 hxu
  have hc0 : c ≠ 0 := hc.ne_zero
  have hlead : lead st.1.1 = c := by
    rw [lead_eq, ← hcx, leadingCoeff_C]
  refine ⟨?_, ?_⟩
  · rw [invModF, ← hst, toPoly_smul, hlead]
    obtain ⟨u, hu⟩ := h1
    refine ⟨-(C c⁻¹ * u), ?_⟩
    have : toPoly st.1.2 * toPoly g = toPoly st.1.1 - toPoly h * u := by rw [← hu]; ring
    rw [mul_assoc, this, ← hcx, mul_sub, ← C_mul, inv_mul_cancel₀ hc0, C_1]
    ring
  · rw [invModF, ← hst, length_smul]
    exact h4

/-- Operation count of `invModF g h` for `g.length ≤ L` and `h.length ≤ M`, `L, M ≥ 1`: the two
initial remainders, then `M + 1` steps on lists of length at most `M`, each a test, a division,
a product, a difference and a remainder, then the final scaling. -/
def invModFOps (L M : ℕ) : ℕ :=
  modMonicOps L M + modMonicOps 1 M +
    (M + 1) * (M + divModFOps M M + 2 * M * M + 2 * M + modMonicOps (2 * M) M) + 2 * M + 1

end Field

/-! ### Integer lists: content, primitive part, exact division, reductions -/

section Int

/-- Entries of a mapped list, padded with a value sent to the padding. -/
theorem getD_map_of_eq {α β : Type*} (f : α → β) {a : α} {b : β} (hf : f a = b) (l : List α)
    (n : ℕ) : (l.map f).getD n b = f (l.getD n a) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp [hf]

/-- Every coefficient of `toPoly l` is an entry of `l` or zero. -/
theorem coeff_toPoly_mem_or_zero (l : List ℤ) (n : ℕ) : (toPoly l).coeff n ∈ l ∨ (toPoly l).coeff n = 0 := by
  rw [coeff_toPoly]
  by_cases h : n < l.length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · right
    rw [List.getD_eq_default _ _ (not_lt.1 h)]

/-- `C r` divides `toPoly l` iff `r` divides every entry. -/
theorem C_dvd_toPoly_iff (r : ℤ) (l : List ℤ) : C r ∣ toPoly l ↔ ∀ a ∈ l, r ∣ a := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h a ha
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    have := h n
    rwa [coeff_toPoly, List.getD_eq_getElem _ _ hn] at this
  · intro h n
    rcases coeff_toPoly_mem_or_zero l n with h1 | h1
    · exact h _ h1
    · rw [h1]
      exact dvd_zero _

/-- The content: the gcd of the entries (`0` for a zero list). -/
def contentZ (l : List ℤ) : ℕ := l.foldr (fun a c => Int.gcd a c) 0

theorem contentZ_cons (a : ℤ) (l : List ℤ) : contentZ (a :: l) = Int.gcd a (contentZ l) := rfl

theorem contentZ_dvd {l : List ℤ} {a : ℤ} (ha : a ∈ l) : (contentZ l : ℤ) ∣ a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [contentZ_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (ih h)

theorem dvd_contentZ {l : List ℤ} {d : ℤ} (h : ∀ a ∈ l, d ∣ a) : d ∣ (contentZ l : ℤ) := by
  induction l with
  | nil => simp [contentZ]
  | cons b l ih =>
    rw [contentZ_cons]
    exact Int.dvd_coe_gcd (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem contentZ_ne_zero {l : List ℤ} (hl : toPoly l ≠ 0) : contentZ l ≠ 0 := by
  intro h0
  apply hl
  ext n
  rw [coeff_zero]
  rcases coeff_toPoly_mem_or_zero l n with h1 | h1
  · have := contentZ_dvd h1
    rwa [h0, Nat.cast_zero, zero_dvd_iff] at this
  · exact h1

/-- The signed content: `± contentZ l`, with the sign of the leading coefficient. -/
def primSign (l : List ℤ) : ℤ := if lead l < 0 then -(contentZ l : ℤ) else (contentZ l : ℤ)

/-- The primitive part with positive leading coefficient: the entries divided by `primSign l`. -/
def primPartZ (l : List ℤ) : List ℤ := if primSign l = 0 then l else l.map (· / primSign l)

theorem primSign_dvd {l : List ℤ} {a : ℤ} (ha : a ∈ l) : primSign l ∣ a := by
  unfold primSign
  split_ifs
  · exact (neg_dvd).2 (contentZ_dvd ha)
  · exact contentZ_dvd ha

theorem primSign_ne_zero {l : List ℤ} (hl : toPoly l ≠ 0) : primSign l ≠ 0 := by
  have := contentZ_ne_zero hl
  unfold primSign
  split_ifs <;> omega

/-- **The primitive part** ([vzGG, Sect. 6.2]): `l = primSign l · primPartZ l`, the primitive
part is primitive, and its leading coefficient is positive. -/
theorem primPartZ_spec {l : List ℤ} (hl : toPoly l ≠ 0) :
    toPoly l = C (primSign l) * toPoly (primPartZ l) ∧ (toPoly (primPartZ l)).IsPrimitive ∧
      0 < lead (primPartZ l) := by
  have hc := primSign_ne_zero hl
  have hpp : primPartZ l = l.map (· / primSign l) := by
    rw [primPartZ, ite_eq_right hc]
  have heq : toPoly l = C (primSign l) * toPoly (primPartZ l) := by
    ext n
    rw [coeff_C_mul, coeff_toPoly, coeff_toPoly, hpp,
      getD_map_of_eq (fun x => x / primSign l) (a := 0) (by simp)]
    by_cases h : n < l.length
    · rw [List.getD_eq_getElem _ _ h, Int.mul_ediv_cancel' (primSign_dvd (List.getElem_mem h))]
    · rw [List.getD_eq_default _ _ (not_lt.1 h), Int.zero_ediv, mul_zero]
  refine ⟨heq, ?_, ?_⟩
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_toPoly_iff, hpp] at hr
    have h1 : ∀ a ∈ l, r * primSign l ∣ a := by
      intro a ha
      have := hr (a / primSign l) (List.mem_map_of_mem ha)
      rw [← Int.mul_ediv_cancel' (primSign_dvd ha), mul_comm r]
      exact mul_dvd_mul_left _ this
    have h2 := dvd_contentZ h1
    have hcd : (contentZ l : ℤ) ∣ primSign l := by
      unfold primSign
      split_ifs
      · exact dvd_neg.2 dvd_rfl
      · exact dvd_rfl
    obtain ⟨k, hk⟩ := h2.trans hcd
    have : r * k = 1 := by
      have : primSign l * (r * k) = primSign l * 1 := by
        calc primSign l * (r * k) = r * primSign l * k := by ring
          _ = primSign l := hk.symm
          _ = primSign l * 1 := (mul_one _).symm
      exact mul_left_cancel₀ hc this
    exact isUnit_iff_exists_inv.2 ⟨k, this⟩
  · have hP : toPoly (primPartZ l) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      exact hl heq
    have hlc : lead l = primSign l * lead (primPartZ l) := by
      rw [lead_eq, lead_eq, heq, leadingCoeff_mul, leadingCoeff_C]
    have hl0 : lead l ≠ 0 := by
      rw [lead_eq]
      exact leadingCoeff_ne_zero.2 hl
    have hcpos := Nat.pos_of_ne_zero (contentZ_ne_zero hl)
    unfold primSign at hlc
    split_ifs at hlc with hneg
    · nlinarith
    · have : 0 < lead l := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hl0)
      nlinarith

theorem length_primPartZ (l : List ℤ) : (primPartZ l).length = l.length := by
  unfold primPartZ
  split_ifs <;> simp

/-- Operation count of `primPartZ` for `l.length ≤ L`: the content (`L` gcds), the leading
coefficient (`L`), and the divisions (`L`). -/
def primPartZOps (L : ℕ) : ℕ := 3 * L + 2

/-- One step of exact division by `g`: like `divStep`, with quotient coefficient
`lead r / lead g` (exact when `g ∣ r`). -/
def divExactStep (g : List ℤ) (s : List ℤ × List ℤ) : List ℤ × List ℤ :=
  if DivDone g s.2 then s
  else (add s.1 (shift (deg s.2 - deg g) [lead s.2 / lead g]),
    sub s.2 (shift (deg s.2 - deg g) (smul (lead s.2 / lead g) g)))

/-- **Exact division in `ℤ[X]`**: the quotient `f / g` when `g ∣ f` (`divExactZ_spec`). -/
def divExactZ (f g : List ℤ) : List ℤ := ((divExactStep (trim g))^[f.length] ([], f)).1

theorem divExactStep_inv (g : List ℤ) (s : List ℤ × List ℤ) :
    toPoly (divExactStep g s).1 * toPoly g + toPoly (divExactStep g s).2 =
      toPoly s.1 * toPoly g + toPoly s.2 := by
  unfold divExactStep
  split_ifs with h
  · rfl
  · simp only [toPoly_add, toPoly_sub, toPoly_shift, toPoly_smul, toPoly_singleton]
    ring

theorem divExactStep_dvd {g : List ℤ} {s : List ℤ × List ℤ} (h : toPoly g ∣ toPoly s.2) :
    toPoly g ∣ toPoly (divExactStep g s).2 := by
  unfold divExactStep
  split_ifs
  · exact h
  · simp only [toPoly_sub, toPoly_shift, toPoly_smul]
    exact dvd_sub h (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

theorem length_trim_divExactStep_lt {g : List ℤ} (hg0 : toPoly g ≠ 0) {s : List ℤ × List ℤ}
    (hdvd : toPoly g ∣ toPoly s.2) (h : ¬ DivDone g s.2) :
    (trim (divExactStep g s).2).length < (trim s.2).length := by
  have h' := h
  unfold DivDone at h'
  push Not at h'
  obtain ⟨hr, hdeg⟩ := h'
  have hr0 : toPoly s.2 ≠ 0 := fun h0 => hr ((trim_eq_nil_iff _).2 h0)
  rw [divExactStep, ite_eq_right h]
  dsimp only
  obtain ⟨w, hw⟩ := hdvd
  have hlc : lead s.2 / lead g * lead g = lead s.2 := by
    rw [lead_eq, lead_eq, hw, leadingCoeff_mul, mul_comm (toPoly g).leadingCoeff,
      Int.mul_ediv_cancel _ (leadingCoeff_ne_zero.2 hg0)]
  have hc0 : lead s.2 / lead g ≠ 0 := by
    intro h0
    rw [h0, zero_mul, lead_eq] at hlc
    exact leadingCoeff_ne_zero.2 hr0 hlc.symm
  have hq : toPoly (shift (deg s.2 - deg g) (smul (lead s.2 / lead g) g)) =
      C (lead s.2 / lead g) * X ^ (deg s.2 - deg g) * toPoly g := by
    rw [toPoly_shift, toPoly_smul]
    ring
  have hQ0 : C (lead s.2 / lead g) * X ^ (deg s.2 - deg g) * toPoly g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.2 hc0) (pow_ne_zero _ X_ne_zero)) hg0
  have hlcq : (C (lead s.2 / lead g) * X ^ (deg s.2 - deg g) * toPoly g).leadingCoeff =
      lead s.2 := by
    rw [leadingCoeff_mul, leadingCoeff_C_mul_X_pow, ← lead_eq, hlc]
  have hdq : (C (lead s.2 / lead g) * X ^ (deg s.2 - deg g) * toPoly g).natDegree =
      (toPoly s.2).natDegree := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.2 hc0) (pow_ne_zero _ X_ne_zero)) hg0,
      natDegree_C_mul_X_pow _ _ hc0]
    rw [deg_eq, deg_eq] at hdeg ⊢
    omega
  have hlt : (toPoly s.2 - C (lead s.2 / lead g) * X ^ (deg s.2 - deg g) * toPoly g).degree <
      (toPoly s.2).degree := by
    apply degree_sub_lt_left
    · rw [degree_eq_natDegree hr0, degree_eq_natDegree hQ0, hdq]
    · exact hr0
    · rw [hlcq, lead_eq]
  rw [length_trim, length_trim, toPoly_sub, hq, ite_eq_right hr0]
  split_ifs with h0
  · omega
  · have := natDegree_lt_natDegree h0 hlt
    omega

/-- **Correctness of exact division**: if `g ≠ 0` divides `f` in `ℤ[X]`, then
`f = divExactZ f g · g`. -/
theorem divExactZ_spec {f g : List ℤ} (hg0 : toPoly g ≠ 0) (hdvd : toPoly g ∣ toPoly f) :
    toPoly f = toPoly (divExactZ f g) * toPoly g := by
  have hg0' : toPoly (trim g) ≠ 0 := by rwa [toPoly_trim]
  have key : ∀ t, toPoly ((divExactStep (trim g))^[t] ([], f)).1 * toPoly g +
      toPoly ((divExactStep (trim g))^[t] ([], f)).2 = toPoly f ∧
      toPoly g ∣ toPoly ((divExactStep (trim g))^[t] ([], f)).2 ∧
      (DivDone (trim g) ((divExactStep (trim g))^[t] ([], f)).2 ∨
        (trim ((divExactStep (trim g))^[t] ([], f)).2).length + t ≤ (trim f).length) := by
    intro t
    induction t with
    | zero => exact ⟨by simp, hdvd, Or.inr (by simp)⟩
    | succ t ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, ?_⟩
      · rw [← toPoly_trim g, divExactStep_inv, toPoly_trim, h1]
      · rw [← toPoly_trim g] at h2 ⊢
        exact divExactStep_dvd h2
      · by_cases hd : DivDone (trim g) ((divExactStep (trim g))^[t] ([], f)).2
        · left
          rw [divExactStep, ite_eq_left hd]
          exact hd
        · right
          rw [← toPoly_trim g] at h2
          have := length_trim_divExactStep_lt hg0' h2 hd
          rcases h3 with h3 | h3
          · exact absurd h3 hd
          · omega
  obtain ⟨h1, h2, h3⟩ := key f.length
  have hdone : DivDone (trim g) ((divExactStep (trim g))^[f.length] ([], f)).2 := by
    rcases h3 with h3 | h3
    · exact h3
    · left
      apply List.eq_nil_of_length_eq_zero
      have := length_trim_le f
      omega
  have hr : toPoly ((divExactStep (trim g))^[f.length] ([], f)).2 = 0 := by
    rcases hdone with h | h
    · exact (trim_eq_nil_iff _).1 h
    · rw [deg_trim, deg_eq, deg_eq] at h
      exact eq_zero_of_dvd_of_natDegree_lt h2 h
  rw [divExactZ, ← h1, hr, add_zero]

theorem length_divExactZ_le (f g : List ℤ) : (divExactZ f g).length ≤ f.length - deg g := by
  have hs : ∀ s : List ℤ × List ℤ, (divExactStep (trim g) s).2.length ≤ s.2.length ∧
      (divExactStep (trim g) s).1.length ≤ max s.1.length (s.2.length - deg g) := by
    intro s
    unfold divExactStep
    split_ifs with h
    · exact ⟨le_rfl, le_max_left _ _⟩
    · unfold DivDone at h
      push Not at h
      obtain ⟨hr, hdeg⟩ := h
      rw [deg_trim] at hdeg ⊢
      simp only [length_sub, length_shift, length_smul, length_add, List.length_singleton]
      have h1 := deg_succ_eq hr
      have h2 := length_trim_le s.2
      have h3 := length_trim_le_deg_succ g
      omega
  have key : ∀ t, ((divExactStep (trim g))^[t] ([], f)).2.length ≤ f.length ∧
      ((divExactStep (trim g))^[t] ([], f)).1.length ≤ f.length - deg g := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have := hs ((divExactStep (trim g))^[t] ([], f))
      omega
  exact (key _).2

/-- The coefficient sum `Σ_{i ≤ deg P} |P_i|` of an integer polynomial. -/
def sumAbsCoeff (P : ℤ[X]) : ℤ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|

theorem sum_range_abs_coeff_le_sumAbsCoeff (P : ℤ[X]) (N : ℕ) :
    ∑ i ∈ Finset.range N, |P.coeff i| ≤ sumAbsCoeff P := by
  rw [← Finset.sum_filter_of_ne (p := fun i => i ≤ P.natDegree) (fun i _ hi => by
    by_contra h
    exact hi (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 h), abs_zero]))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  omega

/-- **Coefficients of a product**: `|(P G)_n| ≤ (Σ |P_i|) (Σ |G_j|)`. -/
theorem abs_coeff_mul_le (P G : ℤ[X]) (n : ℕ) :
    |(P * G).coeff n| ≤ sumAbsCoeff P * sumAbsCoeff G := by
  rw [coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (t := Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ?_ (fun _ _ _ => by positivity)).trans ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · rw [Finset.sum_product]
    simp only
    rw [← Finset.sum_mul_sum]
    exact mul_le_mul (sum_range_abs_coeff_le_sumAbsCoeff P _)
      (sum_range_abs_coeff_le_sumAbsCoeff G _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The invariant of exact division against the true quotient `q`: `Q g + r = f`, every
coefficient of `Q` is `0` or the corresponding coefficient of `q`, and the monomials of `Q` lie
above the current remainder. -/
def DivExactInv (f g : List ℤ) (q : ℤ[X]) (s : List ℤ × List ℤ) : Prop :=
  toPoly s.1 * toPoly g + toPoly s.2 = toPoly f ∧
    (∀ i, (toPoly s.1).coeff i = 0 ∨ (toPoly s.1).coeff i = q.coeff i) ∧
    (∀ i, (toPoly s.1).coeff i ≠ 0 →
      toPoly s.2 = 0 ∨ (toPoly s.2).natDegree < i + (toPoly g).natDegree)

theorem divExactInv_step {f g : List ℤ} {q : ℤ[X]} (hg0 : toPoly g ≠ 0)
    (hq : toPoly f = q * toPoly g) {s : List ℤ × List ℤ} (hI : DivExactInv f g q s) :
    DivExactInv f g q (divExactStep g s) := by
  unfold divExactStep
  split_ifs with h
  · exact hI
  obtain ⟨h1, h2, h3⟩ := hI
  have h' := h
  unfold DivDone at h'
  push Not at h'
  obtain ⟨hr, hdeg⟩ := h'
  have hr0 : toPoly s.2 ≠ 0 := fun h0 => hr ((trim_eq_nil_iff _).2 h0)
  have hk : deg s.2 - deg g = (toPoly s.2).natDegree - (toPoly g).natDegree := by
    rw [deg_eq, deg_eq]
  rw [deg_eq, deg_eq] at hdeg
  have hrq : toPoly s.2 = (q - toPoly s.1) * toPoly g := by
    have : toPoly s.1 * toPoly g + toPoly s.2 = q * toPoly g := by rw [h1, hq]
    linear_combination this
  have hqQ0 : q - toPoly s.1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrq
    exact hr0 hrq
  have hdegr : (toPoly s.2).natDegree = (q - toPoly s.1).natDegree + (toPoly g).natDegree := by
    rw [hrq, natDegree_mul hqQ0 hg0]
  have hdk : (q - toPoly s.1).natDegree = deg s.2 - deg g := by omega
  have hQk : (toPoly s.1).coeff (deg s.2 - deg g) = 0 := by
    by_contra hne
    rcases h3 _ hne with h0 | h0
    · exact hr0 h0
    · omega
  have hlc : lead s.2 = q.coeff (deg s.2 - deg g) * lead g := by
    rw [lead_eq, lead_eq, hrq, leadingCoeff_mul, leadingCoeff, hdk, coeff_sub, hQk, sub_zero]
  have hlg : lead g ≠ 0 := by rw [lead_eq]; exact leadingCoeff_ne_zero.2 hg0
  have hc : lead s.2 / lead g = q.coeff (deg s.2 - deg g) := by
    rw [hlc, Int.mul_ediv_cancel _ hlg]
  rw [hc]
  set k := deg s.2 - deg g with hkdef
  set c := q.coeff k with hcdef
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul, lead_eq] at hlc
    exact leadingCoeff_ne_zero.2 hr0 hlc
  have hsub : toPoly (sub s.2 (shift k (smul c g))) = toPoly s.2 - C c * X ^ k * toPoly g := by
    rw [toPoly_sub, toPoly_shift, toPoly_smul]
    ring
  have hdrop : toPoly (sub s.2 (shift k (smul c g))) = 0 ∨
      (toPoly (sub s.2 (shift k (smul c g)))).natDegree < (toPoly s.2).natDegree := by
    rw [hsub]
    have hX : C c * X ^ k ≠ 0 := mul_ne_zero (C_ne_zero.2 hc0) (pow_ne_zero _ X_ne_zero)
    have hS0 : C c * X ^ k * toPoly g ≠ 0 := mul_ne_zero hX hg0
    have hdS : (C c * X ^ k * toPoly g).natDegree = (toPoly s.2).natDegree := by
      rw [natDegree_mul hX hg0, natDegree_C_mul_X_pow _ _ hc0]
      omega
    have hlS : (C c * X ^ k * toPoly g).leadingCoeff = (toPoly s.2).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C_mul_X_pow, ← lead_eq, ← lead_eq, hlc]
    have hlt : (toPoly s.2 - C c * X ^ k * toPoly g).degree < (toPoly s.2).degree :=
      degree_sub_lt_left (by rw [degree_eq_natDegree hr0, degree_eq_natDegree hS0, hdS]) hr0
        hlS.symm
    by_cases h0 : toPoly s.2 - C c * X ^ k * toPoly g = 0
    · exact Or.inl h0
    · exact Or.inr (natDegree_lt_natDegree h0 hlt)
  have hnewQ : toPoly (add s.1 (shift k [c])) = toPoly s.1 + C c * X ^ k := by
    rw [toPoly_add, toPoly_shift, toPoly_singleton, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hnewQ, hsub, ← h1]
    ring
  · intro i
    dsimp only
    rw [hnewQ, coeff_add, coeff_C_mul_X_pow]
    by_cases hik : i = k
    · subst hik
      rw [hQk, ite_eq_left rfl, zero_add]
      exact Or.inr rfl
    · rw [ite_eq_right hik, add_zero]
      exact h2 i
  · intro i hi
    dsimp only at hi ⊢
    rw [hnewQ, coeff_add, coeff_C_mul_X_pow] at hi
    rcases hdrop with h0 | h0
    · exact Or.inl h0
    · right
      by_cases hik : i = k
      · subst hik
        omega
      · rw [ite_eq_right hik, add_zero] at hi
        rcases h3 i hi with h4 | h4
        · exact absurd h4 hr0
        · omega

/-- **Sizes in exact division**: if `f = q g` in `ℤ[X]`, every intermediate state of
`divExactZ f g` has partial quotient coefficients `|Q_n| ≤ |q_n|` and remainder coefficients
`|r_n| ≤ |f_n| + (Σ |q_i|)(Σ |g_j|)`; with Mignotte's bound (`natAbs_coeff_le_of_dvd`) both are
polynomial in the input size. -/
theorem divExactZ_iterate_bound {f g : List ℤ} (hg0 : toPoly g ≠ 0) {q : ℤ[X]}
    (hq : toPoly f = q * toPoly g) (t n : ℕ) :
    |(toPoly ((divExactStep (trim g))^[t] ([], f)).1).coeff n| ≤ |q.coeff n| ∧
      |(toPoly ((divExactStep (trim g))^[t] ([], f)).2).coeff n| ≤
        |(toPoly f).coeff n| + sumAbsCoeff q * sumAbsCoeff (toPoly g) := by
  have hg0' : toPoly (trim g) ≠ 0 := by rwa [toPoly_trim]
  have hq' : toPoly f = q * toPoly (trim g) := by rw [toPoly_trim]; exact hq
  have hI : ∀ t, DivExactInv f (trim g) q ((divExactStep (trim g))^[t] ([], f)) := by
    intro t
    induction t with
    | zero =>
      have e : toPoly ((divExactStep (trim g))^[0] ([], f)).1 = 0 := by
        rw [Function.iterate_zero_apply]
        exact toPoly_nil
      refine ⟨?_, fun i => Or.inl ?_, fun i hi => absurd ?_ hi⟩
      · rw [e, zero_mul, zero_add, Function.iterate_zero_apply]
      · rw [e, coeff_zero]
      · rw [e, coeff_zero]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact divExactInv_step hg0' hq' ih
  have hIt := hI t
  generalize (divExactStep (trim g))^[t] ([], f) = st at hIt ⊢
  obtain ⟨h1, h2, -⟩ := hIt
  rw [toPoly_trim] at h1
  have hQq : ∀ i, |(toPoly st.1).coeff i| ≤ |q.coeff i| := by
    intro i
    rcases h2 i with h | h <;> rw [h]
    rw [abs_zero]
    exact abs_nonneg _
  refine ⟨hQq n, ?_⟩
  have hr : toPoly st.2 = toPoly f - toPoly st.1 * toPoly g := by rw [← h1]; ring
  have hsQ : sumAbsCoeff (toPoly st.1) ≤ sumAbsCoeff q := by
    unfold sumAbsCoeff
    calc ∑ i ∈ Finset.range ((toPoly st.1).natDegree + 1), |(toPoly st.1).coeff i|
        ≤ ∑ i ∈ Finset.range ((toPoly st.1).natDegree + 1), |q.coeff i| :=
          Finset.sum_le_sum fun i _ => hQq i
      _ ≤ sumAbsCoeff q := sum_range_abs_coeff_le_sumAbsCoeff q _
  rw [hr, coeff_sub]
  have e1 : |(toPoly f).coeff n - (toPoly st.1 * toPoly g).coeff n| ≤
      |(toPoly f).coeff n| + |(toPoly st.1 * toPoly g).coeff n| := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg]
  have e2 := abs_coeff_mul_le (toPoly st.1) (toPoly g) n
  have e3 : sumAbsCoeff (toPoly st.1) * sumAbsCoeff (toPoly g) ≤
      sumAbsCoeff q * sumAbsCoeff (toPoly g) :=
    mul_le_mul_of_nonneg_right hsQ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  linarith

/-- Operation count of `divExactZ f g` for lengths at most `L` and `M`: as for `divModMonicOps`,
plus one integer division per step. -/
def divExactZOps (L M : ℕ) : ℕ := M + L * (divStepOps L M + 2)

/-- Reduction of the entries modulo `m`, into `[0, m)` for `m > 0`. -/
def modZ (m : ℤ) (l : List ℤ) : List ℤ := l.map (· % m)

@[simp] theorem length_modZ (m : ℤ) (l : List ℤ) : (modZ m l).length = l.length := by
  simp [modZ]

theorem C_dvd_toPoly_sub_modZ (m : ℤ) (l : List ℤ) : C m ∣ toPoly l - toPoly (modZ m l) := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  rw [coeff_sub, coeff_toPoly, coeff_toPoly, modZ,
    getD_map_of_eq (fun x => x % m) (a := 0) (Int.zero_emod m), Int.emod_def]
  exact ⟨l.getD n 0 / m, by ring⟩

theorem mem_modZ_bounds {m : ℤ} (hm : 0 < m) {l : List ℤ} {a : ℤ} (ha : a ∈ modZ m l) :
    0 ≤ a ∧ a < m := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩

/-- Reduction of an integer list modulo `p`. -/
def toZMod (p : ℕ) (l : List ℤ) : List (ZMod p) := l.map (Int.castRingHom (ZMod p))

@[simp] theorem length_toZMod (p : ℕ) (l : List ℤ) : (toZMod p l).length = l.length := by
  simp [toZMod]

theorem toPoly_toZMod (p : ℕ) (l : List ℤ) :
    toPoly (toZMod p l) = (toPoly l).map (Int.castRingHom (ZMod p)) := by
  rw [← toPoly_map]
  rfl

/-- The representatives in `[0, p)` of a list over `ZMod p`. -/
def ofZMod {p : ℕ} (l : List (ZMod p)) : List ℤ := l.map (fun a => (a.val : ℤ))

@[simp] theorem length_ofZMod {p : ℕ} (l : List (ZMod p)) : (ofZMod l).length = l.length := by
  simp [ofZMod]

theorem toZMod_ofZMod {p : ℕ} [NeZero p] (l : List (ZMod p)) : toZMod p (ofZMod l) = l := by
  unfold toZMod ofZMod
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro a _
  show (Int.castRingHom (ZMod p)) (a.val : ℤ) = a
  rw [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem map_toPoly_ofZMod {p : ℕ} [NeZero p] (l : List (ZMod p)) :
    (toPoly (ofZMod l)).map (Int.castRingHom (ZMod p)) = toPoly l := by
  rw [← toPoly_toZMod, toZMod_ofZMod]

theorem mem_ofZMod_bounds {p : ℕ} [NeZero p] {l : List (ZMod p)} {a : ℤ} (ha : a ∈ ofZMod l) :
    0 ≤ a ∧ a < p := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt b⟩

end Int

/-! ### Mignotte's factor bound -/

section Mignotte

/-- **Mignotte's coefficient bound** over `ℤ` ([vzGG, Cor. 6.33]; [LLL82, proof of (2.13)]): if
`g ∣ f` and `f ≠ 0`, then `|g_n| ≤ 2^{deg g} · Σ_{i ≤ deg f} |f_i|`. Same proof as
`ShortestVectorLIP.BSBounds.natAbs_coeff_le_of_dvd` (Mathlib's Mahler measure: Mignotte's bound
`norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure` for the cofactor, of Mahler
measure at least `1` since its leading coefficient is a nonzero integer, and
`mahlerMeasure_le_sum_norm_coeff`), re-proved so that this file imports only Mathlib. -/
theorem natAbs_coeff_le_of_dvd {f g : Polynomial ℤ} (hf : f ≠ 0) (hg : g ∣ f) (n : ℕ) :
    (g.coeff n).natAbs ≤
      2 ^ g.natDegree * ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs := by
  obtain ⟨q, rfl⟩ := hg
  have hq : q ≠ 0 := by
    rintro rfl
    exact hf (mul_zero g)
  set φ : ℤ →+* ℂ := Int.castRingHom ℂ with hφdef
  have hφ : Function.Injective φ := φ.injective_int
  have hnorm : ∀ z : ℤ, ‖φ z‖ = ((z.natAbs : ℕ) : ℝ) := fun z => by
    simp [φ, Complex.norm_intCast, Nat.cast_natAbs]
  have hQ : 1 ≤ (q.map φ).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective hφ, hnorm]
    have h0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
    exact_mod_cast Int.natAbs_pos.2 h0
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n (g.map φ)
    (q.map φ) hQ
  rw [← Polynomial.map_mul] at h1
  have h2 := mahlerMeasure_le_sum_norm_coeff ((g * q).map φ)
  rw [Polynomial.sum_def, support_map_of_injective _ hφ] at h2
  have h3 : ∑ i ∈ (g * q).support, ‖((g * q).map φ).coeff i‖ ≤
      ∑ i ∈ Finset.range ((g * q).natDegree + 1), (((g * q).coeff i).natAbs : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg supp_subset_range_natDegree_succ
      (fun _ _ _ => norm_nonneg _)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, hnorm]
  rw [natDegree_map_eq_of_injective hφ, coeff_map, hnorm] at h1
  have h5 : ((g.natDegree.choose n : ℕ) : ℝ) ≤ ((2 ^ g.natDegree : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have h6 : ((g.coeff n).natAbs : ℝ) ≤ ((2 ^ g.natDegree : ℕ) : ℝ) *
      ∑ i ∈ Finset.range ((g * q).natDegree + 1), (((g * q).coeff i).natAbs : ℝ) :=
    h1.trans (mul_le_mul h5 (h2.trans h3) (mahlerMeasure_nonneg _) (by positivity))
  exact_mod_cast h6

/-- **Mignotte's bound with the Euclidean norm** ([vzGG, Cor. 6.33]; Landau's inequality): if
`g ∣ f` and `f ≠ 0`, then `|g_n|² ≤ 4^{deg g} · Σ_{i ≤ deg f} f_i²`, i.e.
`|g_n| ≤ 2^{deg g} |f|` with `|f|` the Euclidean length of [LLL82]. -/
theorem sq_coeff_le_of_dvd {f g : Polynomial ℤ} (hf : f ≠ 0) (hg : g ∣ f) (n : ℕ) :
    (g.coeff n) ^ 2 ≤ 4 ^ g.natDegree * ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i) ^ 2 := by
  obtain ⟨q, rfl⟩ := hg
  have hq : q ≠ 0 := by
    rintro rfl
    exact hf (mul_zero g)
  set φ : ℤ →+* ℂ := Int.castRingHom ℂ with hφdef
  have hφ : Function.Injective φ := φ.injective_int
  have hnorm : ∀ z : ℤ, ‖φ z‖ = |(z : ℝ)| := fun z => by
    simp [φ, Complex.norm_intCast]
  have hQ : 1 ≤ (q.map φ).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective hφ, hnorm]
    have h0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
    have : (1 : ℝ) ≤ |(q.leadingCoeff : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    exact this
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n (g.map φ)
    (q.map φ) hQ
  rw [← Polynomial.map_mul] at h1
  have h2 := mahlerMeasure_le_sqrt_sum_sq_norm_coeff ((g * q).map φ)
  rw [support_map_of_injective _ hφ] at h2
  set S : ℝ := ∑ i ∈ Finset.range ((g * q).natDegree + 1), (((g * q).coeff i : ℤ) : ℝ) ^ 2
    with hS
  have h3 : ∑ i ∈ (g * q).support, ‖((g * q).map φ).coeff i‖ ^ 2 ≤ S := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg supp_subset_range_natDegree_succ
      (fun _ _ _ => by positivity)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, hnorm, sq_abs]
  rw [natDegree_map_eq_of_injective hφ, coeff_map, hnorm] at h1
  have hS0 : 0 ≤ S := by positivity
  have h4 : |((g.coeff n : ℤ) : ℝ)| ≤ (g.natDegree.choose n : ℝ) * √S :=
    h1.trans (mul_le_mul_of_nonneg_left (h2.trans (Real.sqrt_le_sqrt h3)) (by positivity))
  have h5 : ((g.coeff n : ℤ) : ℝ) ^ 2 ≤ ((g.natDegree.choose n : ℝ)) ^ 2 * S := by
    have := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hS0] at this
  have h6 : ((g.natDegree.choose n : ℝ)) ^ 2 ≤ (4 : ℝ) ^ g.natDegree := by
    have : (g.natDegree.choose n : ℝ) ≤ (2 : ℝ) ^ g.natDegree := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc ((g.natDegree.choose n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ g.natDegree) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ = (4 : ℝ) ^ g.natDegree := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h7 : ((g.coeff n : ℤ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ g.natDegree * S :=
    h5.trans (mul_le_mul_of_nonneg_right h6 hS0)
  rw [hS] at h7
  exact_mod_cast h7

/-- **The coefficient sum of a factor** (Mignotte): if `P ∣ F ≠ 0` in `ℤ[X]`, then
`Σ |P_i| ≤ (deg F + 1) 2^{deg F} Σ |F_i|`. -/
theorem sumAbsCoeff_le_of_dvd {F P : ℤ[X]} (hF : F ≠ 0) (hP : P ∣ F) :
    sumAbsCoeff P ≤ (F.natDegree + 1) * (2 ^ F.natDegree * sumAbsCoeff F) := by
  have hdeg : P.natDegree ≤ F.natDegree := natDegree_le_of_dvd hP hF
  have hS : (∑ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).natAbs : ℕ) = sumAbsCoeff F := by
    unfold sumAbsCoeff
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => Int.natCast_natAbs _
  have hcoeff : ∀ i, |P.coeff i| ≤ 2 ^ F.natDegree * sumAbsCoeff F := by
    intro i
    have h1 := natAbs_coeff_le_of_dvd hF hP i
    have h2 : 2 ^ P.natDegree ≤ 2 ^ F.natDegree := Nat.pow_le_pow_right (by norm_num) hdeg
    have h3 : ((P.coeff i).natAbs : ℤ) ≤ ((2 ^ F.natDegree *
        ∑ j ∈ Finset.range (F.natDegree + 1), (F.coeff j).natAbs : ℕ) : ℤ) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
    rw [Int.natCast_natAbs] at h3
    push_cast at h3
    rw [← hS]
    push_cast
    exact h3
  unfold sumAbsCoeff at *
  calc ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), 2 ^ F.natDegree * sumAbsCoeff F :=
        Finset.sum_le_sum fun i _ => hcoeff i
    _ = (P.natDegree + 1) * (2 ^ F.natDegree * sumAbsCoeff F) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (F.natDegree + 1) * (2 ^ F.natDegree * sumAbsCoeff F) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        exact_mod_cast Nat.succ_le_succ hdeg

/-- **Sizes in exact division, from the input alone**: if `g ∣ f ≠ 0`, every intermediate value
of `divExactZ f g` is at most `|f_n| + ((n+1) 2^n S)²` with `n = deg f`, `S = Σ |f_i|`
(partial quotients at most `(n+1) 2^n S`). -/
theorem divExactZ_iterate_bound' {f g : List ℤ} (hf0 : toPoly f ≠ 0) (hdvd : toPoly g ∣ toPoly f)
    (t n : ℕ) :
    |(toPoly ((divExactStep (trim g))^[t] ([], f)).1).coeff n| ≤
        ((toPoly f).natDegree + 1) * (2 ^ (toPoly f).natDegree * sumAbsCoeff (toPoly f)) ∧
      |(toPoly ((divExactStep (trim g))^[t] ([], f)).2).coeff n| ≤ |(toPoly f).coeff n| +
        (((toPoly f).natDegree + 1) * (2 ^ (toPoly f).natDegree * sumAbsCoeff (toPoly f))) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  have hg0 : toPoly g ≠ 0 := by
    intro h
    rw [h, zero_mul] at hq
    exact hf0 hq
  have hq' : toPoly f = q * toPoly g := by rw [hq, mul_comm]
  obtain ⟨h1, h2⟩ := divExactZ_iterate_bound hg0 hq' t n
  generalize (divExactStep (trim g))^[t] ([], f) = st at h1 h2 ⊢
  set M := ((toPoly f).natDegree + 1) * (2 ^ (toPoly f).natDegree * sumAbsCoeff (toPoly f))
  have hqM : sumAbsCoeff q ≤ M := sumAbsCoeff_le_of_dvd hf0 (Dvd.intro_left (toPoly g) hq.symm)
  have hgM : sumAbsCoeff (toPoly g) ≤ M := sumAbsCoeff_le_of_dvd hf0 (Dvd.intro q hq.symm)
  have hq0 : 0 ≤ sumAbsCoeff q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg0' : 0 ≤ sumAbsCoeff (toPoly g) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hqn : |q.coeff n| ≤ sumAbsCoeff q := by
    by_cases hn : n ≤ q.natDegree
    · unfold sumAbsCoeff
      exact Finset.single_le_sum (f := fun i => |q.coeff i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn), abs_zero]
      exact hq0
  refine ⟨h1.trans (hqn.trans hqM), h2.trans ?_⟩
  have h3 : sumAbsCoeff q * sumAbsCoeff (toPoly g) ≤ M * M := mul_le_mul hqM hgM hg0' (hq0.trans hqM)
  rw [sq]
  exact add_le_add_right h3 _

end Mignotte




end ShortestVectorLIP.Factoring
