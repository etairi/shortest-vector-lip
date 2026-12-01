import Mathlib

/-!
# The cyclotomic field `ℚ(ζ_d) = ℚ[x]/Φ_d` with a computable arithmetic layer

Stage S3.3 of milestone M8. [IQS17] §4.4.1 needs ranks of matrices over the cyclotomic field `ℚ(ζ_d)` and notes
(p. 13) that over the rationals this can be done in polynomial time. This file formalizes the reduction to linear
algebra over `ℚ`: an element of `ℚ(ζ_d)` is its coordinate vector over `ℚ` in the power basis, multiplication by it
is a `φ(d) × φ(d)` matrix over `ℚ`, and the rank over `ℚ(ζ_d)` is read off from a rank over `ℚ`.

## The field

* `CycField d = ℚ[x]/Φ_d` (`AdjoinRoot (cyclotomic d ℚ)`), a field for `d ≠ 0` since `Φ_d` is irreducible over `ℚ`
  (`cyclotomic_rat_irreducible_fact`).
* `cycZeta d`, the class of `x`, is a primitive `d`-th root of unity (`isPrimitiveRoot_cycZeta`);
  `finrank_cycField : [ℚ(ζ_d) : ℚ] = φ(d)`; `cycBasis d` is the power basis, `cycBasis_apply : cycBasis d i = ζ^i`.

## The computable layer

* An element is its coordinate vector `v : CycVec d = Fin φ(d) → ℚ` in the power basis, read by `toCyc`
  (`toCyc_eq_equivFun_symm`, `toCyc_bijective`, and `toCyc` is `ℚ`-linear: `toCyc_add`, `toCyc_smul`, …).
* Polynomials are coefficient lists, lowest degree first, read by `cycListToPoly`; sums, scalar multiples and products
  of lists (`cycLAdd`, `cycLSmul`, `cycLSub`, `cycLMul`) and long division by a monic list (`cycLDivMod`,
  `cycLDivMod_spec`) are computable.
* `cycList d` computes the coefficient list of `Φ_d` as the exact quotient of `x^d - 1` by the product of the `Φ_e`,
  `e` a proper divisor of `d` (`cycListToPoly_cycList`).
* The product `cycMul` (schoolbook product of the coordinate lists, reduced modulo `Φ_d`), the embedding `cycOfRat` of
  `ℚ` and the powers `cycZetaPow` of `ζ` are computable, with `toCyc_cycMul`, `toCyc_cycOfRat`, `toCyc_cycZetaPow`.

## Rank over `ℚ(ζ_d)` via `ℚ`

* `cycRegRep v` is the matrix of multiplication by `toCyc v` in the power basis (`cycRegRep_eq`), and `blockRegRep M`
  replaces every entry of a matrix `M` over `ℚ(ζ_d)` by its regular representation.
* `rank_regRepBlock`: for a field extension `E/F` with a finite basis `b`, the block matrix of left multiplications has
  rank `[E : F] · rank M` over `F`. Hence `rank_blockRegRep : rank_ℚ (blockRegRep M) = φ(d) · rank_{ℚ(ζ_d)} M`.

## References

* [IQS17] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Non-commutative Edmonds' problem and matrix semi-invariants*,
  Comput. Complexity 26 (2017); arXiv:1508.00690v2, §4.4.1.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Polynomial Module

/-! ### The field `ℚ(ζ_d)` -/

/-- The cyclotomic polynomial `Φ_d` is irreducible over `ℚ` for `d ≠ 0`, so `ℚ[x]/Φ_d` is a field. -/
instance cyclotomic_rat_irreducible_fact {d : ℕ} [NeZero d] : Fact (Irreducible (cyclotomic d ℚ)) :=
  ⟨cyclotomic.irreducible_rat (NeZero.pos d)⟩

/-- ℚ(ζ_d) = ℚ[x]/Φ_d. -/
abbrev CycField (d : ℕ) : Type := AdjoinRoot (cyclotomic d ℚ)

/-- The class `ζ_d` of `x` in `ℚ[x]/Φ_d`. -/
noncomputable def cycZeta (d : ℕ) : CycField d := AdjoinRoot.root _

/-- `ζ_d` is a primitive `d`-th root of unity. -/
theorem isPrimitiveRoot_cycZeta (d : ℕ) [NeZero d] : IsPrimitiveRoot (cycZeta d) d := by
  have hd : ((d : ℕ) : CycField d) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (CycField d)) d]
    exact (map_ne_zero_iff _ (algebraMap ℚ (CycField d)).injective).2 (Nat.cast_ne_zero.2 (NeZero.ne d))
  have : NeZero ((d : ℕ) : CycField d) := ⟨hd⟩
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic d (AdjoinRoot.of (cyclotomic d ℚ))]
  exact AdjoinRoot.isRoot_root _

/-- The power basis `1, ζ_d, …, ζ_d^{φ(d)-1}` of `ℚ(ζ_d)` over `ℚ`. -/
noncomputable def cycBasis (d : ℕ) [NeZero d] : Basis (Fin d.totient) ℚ (CycField d) :=
  (AdjoinRoot.powerBasis (cyclotomic_ne_zero d ℚ)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_cyclotomic]))

/-- The `i`-th vector of the power basis is `ζ_d ^ i`. -/
theorem cycBasis_apply (d : ℕ) [NeZero d] (i : Fin d.totient) : cycBasis d i = cycZeta d ^ (i : ℕ) := by
  simp only [cycBasis, Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
  rfl

/-- `[ℚ(ζ_d) : ℚ] = φ(d)`. -/
theorem finrank_cycField (d : ℕ) [NeZero d] : finrank ℚ (CycField d) = d.totient := by
  rw [finrank_eq_card_basis (cycBasis d), Fintype.card_fin]

/-! ### Polynomials as coefficient lists -/

/-- The polynomial with coefficient list `l`, lowest degree first: `∑ i, C l[i] * X ^ i`. -/
noncomputable def cycListToPoly (l : List ℚ) : ℚ[X] :=
  ∑ i : Fin l.length, C l[i] * X ^ (i : ℕ)

/-- `cycListToPoly` as a sum over `Finset.range`. -/
theorem cycListToPoly_eq_sum_range (l : List ℚ) :
    cycListToPoly l = ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i := by
  rw [cycListToPoly, ← Fin.sum_univ_eq_sum_range (fun i => C (l.getD i 0) * X ^ i) l.length]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

/-- The coefficients of `cycListToPoly l` are the entries of `l`. -/
theorem coeff_cycListToPoly (l : List ℚ) (n : ℕ) : (cycListToPoly l).coeff n = l.getD n 0 := by
  rw [cycListToPoly_eq_sum_range, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 hn)]

/-- The empty list is the zero polynomial. -/
@[simp] theorem cycListToPoly_nil : cycListToPoly [] = 0 := by
  simp [cycListToPoly]

/-- `a :: l` is `a + X · l`. -/
theorem cycListToPoly_cons (a : ℚ) (l : List ℚ) : cycListToPoly (a :: l) = C a + X * cycListToPoly l := by
  ext n
  rw [coeff_add, coeff_C, coeff_cycListToPoly]
  cases n with
  | zero => simp
  | succ n => simp [coeff_X_mul, coeff_cycListToPoly]

/-- A one-entry list is a constant. -/
theorem cycListToPoly_singleton (a : ℚ) : cycListToPoly [a] = C a := by
  rw [cycListToPoly_cons, cycListToPoly_nil, mul_zero, add_zero]

/-- Concatenation: `l₁ ++ l₂` is `l₁ + X ^ |l₁| · l₂`. -/
theorem cycListToPoly_append (l₁ l₂ : List ℚ) :
    cycListToPoly (l₁ ++ l₂) = cycListToPoly l₁ + X ^ l₁.length * cycListToPoly l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, cycListToPoly_cons, cycListToPoly_cons, ih, List.length_cons, pow_succ', mul_add,
      add_assoc, mul_assoc]

/-- A list of zeros is the zero polynomial. -/
theorem cycListToPoly_replicate_zero (k : ℕ) : cycListToPoly (List.replicate k (0 : ℚ)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, cycListToPoly_cons, ih, C_0, mul_zero, add_zero]

/-- The degree of `cycListToPoly l` is below the length of `l`. -/
theorem degree_cycListToPoly_lt (l : List ℚ) : (cycListToPoly l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_cycListToPoly, List.getD_eq_default _ _ (by exact_mod_cast hm)]

/-- Truncating a list after `m` entries does not change the polynomial if its coefficients of degree `≥ m`
vanish. -/
theorem cycListToPoly_take {l : List ℚ} {m : ℕ} (h : ∀ n, m ≤ n → (cycListToPoly l).coeff n = 0) :
    cycListToPoly (l.take m) = cycListToPoly l := by
  ext n
  rw [coeff_cycListToPoly]
  by_cases hn : n < m
  · rw [coeff_cycListToPoly]
    simp [List.getD_eq_getElem?_getD, hn]
  · rw [h n (not_lt.1 hn), List.getD_eq_default _ _ (le_trans (List.length_take_le _ _) (not_lt.1 hn))]

/-! ### Computable arithmetic on coefficient lists -/

/-- Sum of coefficient lists. -/
def cycLAdd : List ℚ → List ℚ → List ℚ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: cycLAdd l m

/-- `cycLAdd` adds the polynomials. -/
theorem cycListToPoly_cycLAdd (a b : List ℚ) :
    cycListToPoly (cycLAdd a b) = cycListToPoly a + cycListToPoly b := by
  induction a generalizing b with
  | nil => simp [cycLAdd]
  | cons x l ih =>
    cases b with
    | nil => simp [cycLAdd]
    | cons y m =>
      rw [cycLAdd, cycListToPoly_cons, cycListToPoly_cons, cycListToPoly_cons, ih, C_add]
      ring

/-- Scalar multiple of a coefficient list. -/
def cycLSmul (c : ℚ) (l : List ℚ) : List ℚ := l.map (c * ·)

/-- `cycLSmul c` multiplies the polynomial by the constant `c`. -/
theorem cycListToPoly_cycLSmul (c : ℚ) (l : List ℚ) :
    cycListToPoly (cycLSmul c l) = C c * cycListToPoly l := by
  induction l with
  | nil => simp [cycLSmul]
  | cons a l ih =>
    simp only [cycLSmul, List.map_cons] at ih ⊢
    rw [cycListToPoly_cons, cycListToPoly_cons, ih, C_mul]
    ring

/-- Difference of coefficient lists. -/
def cycLSub (a b : List ℚ) : List ℚ := cycLAdd a (cycLSmul (-1) b)

/-- `cycLSub` subtracts the polynomials. -/
theorem cycListToPoly_cycLSub (a b : List ℚ) :
    cycListToPoly (cycLSub a b) = cycListToPoly a - cycListToPoly b := by
  rw [cycLSub, cycListToPoly_cycLAdd, cycListToPoly_cycLSmul, C_neg, C_1, neg_one_mul, sub_eq_add_neg]

/-- Product of coefficient lists (schoolbook). -/
def cycLMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, m => cycLAdd (cycLSmul a m) (0 :: cycLMul l m)

/-- `cycLMul` multiplies the polynomials. -/
theorem cycListToPoly_cycLMul (a b : List ℚ) :
    cycListToPoly (cycLMul a b) = cycListToPoly a * cycListToPoly b := by
  induction a with
  | nil => simp [cycLMul]
  | cons x l ih =>
    rw [cycLMul, cycListToPoly_cycLAdd, cycListToPoly_cycLSmul, cycListToPoly_cons, cycListToPoly_cons, ih, C_0,
      zero_add, add_mul, mul_assoc]

/-- Product of a list of coefficient lists. -/
def cycLProd (ls : List (List ℚ)) : List ℚ := ls.foldr cycLMul [1]

/-- `cycLProd` multiplies out the polynomials of a list of coefficient lists. -/
theorem cycListToPoly_cycLProd (ls : List (List ℚ)) :
    cycListToPoly (cycLProd ls) = (ls.map cycListToPoly).prod := by
  induction ls with
  | nil => simp [cycLProd, cycListToPoly_singleton]
  | cons l ls ih =>
    rw [cycLProd, List.foldr_cons, cycListToPoly_cycLMul, ← cycLProd, ih, List.map_cons, List.prod_cons]

/-- **Long division** by a monic `g` of degree `m`, from the low end of the dividend: for `f = a :: f'`
(`f = a + X f'`), divide `f'` to get `f' = q' g + r'` with `|r'| ≤ m`; then `r₁ = a :: r'` has degree `≤ m`, and
subtracting `c g`, `c` the coefficient of degree `m` of `r₁`, leaves a remainder of degree `< m`. Returns `(q, r)`
with `f = q g + r` and `|r| ≤ m` (`cycLDivMod_spec`). -/
def cycLDivMod (g : List ℚ) (m : ℕ) : List ℚ → List ℚ × List ℚ
  | [] => ([], [])
  | a :: f =>
    let qr := cycLDivMod g m f
    let r₁ := a :: qr.2
    let c := r₁.getD m 0
    (c :: qr.1, (cycLSub r₁ (cycLSmul c g)).take m)

/-- The defining equation of `cycLDivMod` on a nonempty dividend. -/
theorem cycLDivMod_cons (g : List ℚ) (m : ℕ) (a : ℚ) (f : List ℚ) :
    cycLDivMod g m (a :: f) =
      ((a :: (cycLDivMod g m f).2).getD m 0 :: (cycLDivMod g m f).1,
        (cycLSub (a :: (cycLDivMod g m f).2) (cycLSmul ((a :: (cycLDivMod g m f).2).getD m 0) g)).take m) :=
  rfl

/-- Correctness of long division: if `g` is monic of degree `m`, then `cycLDivMod g m f = (q, r)` satisfies
`f = q g + r` and `|r| ≤ m`. -/
theorem cycLDivMod_spec {g : List ℚ} {m : ℕ} (hg : (cycListToPoly g).Monic)
    (hgm : (cycListToPoly g).natDegree = m) (f : List ℚ) :
    cycListToPoly f = cycListToPoly (cycLDivMod g m f).1 * cycListToPoly g +
        cycListToPoly (cycLDivMod g m f).2 ∧ (cycLDivMod g m f).2.length ≤ m := by
  induction f with
  | nil => simp [cycLDivMod]
  | cons a f ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [cycLDivMod_cons]
    set q' := (cycLDivMod g m f).1
    set r' := (cycLDivMod g m f).2
    set c := (a :: r').getD m 0 with hc
    set s := cycLSub (a :: r') (cycLSmul c g) with hs
    have hsP : cycListToPoly s = cycListToPoly (a :: r') - C c * cycListToPoly g := by
      rw [hs, cycListToPoly_cycLSub, cycListToPoly_cycLSmul]
    have hcoeff : ∀ n, m ≤ n → (cycListToPoly s).coeff n = 0 := by
      intro n hn
      rw [hsP, coeff_sub, coeff_C_mul, coeff_cycListToPoly]
      rcases Nat.lt_or_eq_of_le hn with hlt | heq
      · have hlen : (a :: r').length ≤ n := by
          rw [List.length_cons]
          omega
        rw [List.getD_eq_default _ _ hlen, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
      · rw [← heq, ← hc, ← hgm, hg.coeff_natDegree, mul_one, sub_self]
    refine ⟨?_, List.length_take_le _ _⟩
    rw [cycListToPoly_take hcoeff, hsP, cycListToPoly_cons, cycListToPoly_cons, cycListToPoly_cons, h1]
    ring

/-! ### The cyclotomic polynomial as a computable list -/

/-- The coefficient list of `x^d - 1`. -/
def cycLXPowSubOne (d : ℕ) : List ℚ := cycLSub (List.replicate d 0 ++ [1]) [1]

/-- `cycLXPowSubOne d` is the coefficient list of `X ^ d - 1`. -/
theorem cycListToPoly_cycLXPowSubOne (d : ℕ) : cycListToPoly (cycLXPowSubOne d) = X ^ d - 1 := by
  rw [cycLXPowSubOne, cycListToPoly_cycLSub, cycListToPoly_append, cycListToPoly_replicate_zero,
    cycListToPoly_singleton, List.length_replicate, zero_add, C_1, mul_one]

/-- One step of the computation of `Φ_d` (`d ≠ 0`) from the coefficient lists `dens` of the `Φ_e`, `e` a proper
divisor of `d`: the exact quotient of `x^d - 1` by their product (of degree `d - φ(d)`), truncated to its
`φ(d) + 1` coefficients. -/
def cycListStep (d : ℕ) (dens : List (List ℚ)) : List ℚ :=
  ((cycLDivMod (cycLProd dens) (d - d.totient) (cycLXPowSubOne d)).1).take (d.totient + 1)

/-- The coefficient list of the cyclotomic polynomial `Φ_d`, lowest degree first, computed by recursion over the
divisors: `Φ_d = (x^d - 1) / ∏_{e ∣ d, e < d} Φ_e` (and `Φ_0 = 1`). -/
def cycList (d : ℕ) : List ℚ :=
  if d = 0 then [1] else
    cycListStep d (((List.range d).filter (· ∣ d)).attach.map fun e => cycList e.1)
termination_by d
decreasing_by
  have h := e.2
  rw [List.mem_filter, List.mem_range] at h
  exact h.1

/-- Correctness of a step: if `dens` multiplies out to `∏_{e ∣ d, e < d} Φ_e`, the step returns `Φ_d`. -/
theorem cycListToPoly_cycListStep {d : ℕ} (hd : d ≠ 0) {dens : List (List ℚ)}
    (h : (dens.map cycListToPoly).prod = ∏ e ∈ d.properDivisors, cyclotomic e ℚ) :
    cycListToPoly (cycListStep d dens) = cyclotomic d ℚ := by
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  have hden : cycListToPoly (cycLProd dens) = ∏ e ∈ d.properDivisors, cyclotomic e ℚ := by
    rw [cycListToPoly_cycLProd, h]
  have hmon : (∏ e ∈ d.properDivisors, cyclotomic e ℚ).Monic :=
    monic_prod_of_monic _ _ fun e _ => cyclotomic.monic e ℚ
  have hprod : cyclotomic d ℚ * ∏ e ∈ d.properDivisors, cyclotomic e ℚ = X ^ d - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hpos ℚ, ← Nat.insert_self_properDivisors hd,
      Finset.prod_insert Nat.self_notMem_properDivisors]
  have hdeg : (∏ e ∈ d.properDivisors, cyclotomic e ℚ).natDegree = d - d.totient := by
    have h1 := congrArg natDegree hprod
    rw [(cyclotomic.monic d ℚ).natDegree_mul hmon, natDegree_cyclotomic, ← C_1, natDegree_X_pow_sub_C] at h1
    omega
  obtain ⟨h1, h2⟩ := cycLDivMod_spec (g := cycLProd dens) (m := d - d.totient)
    (by rw [hden]; exact hmon) (by rw [hden, hdeg]) (cycLXPowSubOne d)
  rw [cycListToPoly_cycLXPowSubOne, hden] at h1
  have hq : cycListToPoly (cycLDivMod (cycLProd dens) (d - d.totient) (cycLXPowSubOne d)).1 =
      cyclotomic d ℚ := by
    rw [cyclotomic_eq_X_pow_sub_one_div hpos]
    refine ((div_modByMonic_unique
      (cycListToPoly (cycLDivMod (cycLProd dens) (d - d.totient) (cycLXPowSubOne d)).1)
      (cycListToPoly (cycLDivMod (cycLProd dens) (d - d.totient) (cycLXPowSubOne d)).2) hmon ⟨?_, ?_⟩).1).symm
    · rw [h1]
      ring
    · refine lt_of_lt_of_le (degree_cycListToPoly_lt _) ?_
      rw [degree_eq_natDegree hmon.ne_zero, hdeg]
      exact_mod_cast h2
  rw [cycListStep, cycListToPoly_take, hq]
  intro n hn
  rw [hq]
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; omega)

/-- `cycList d` is the coefficient list of `Φ_d`. -/
theorem cycListToPoly_cycList (d : ℕ) : cycListToPoly (cycList d) = cyclotomic d ℚ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rw [cycList]
    split_ifs with hd
    · rw [hd, cyclotomic_zero, cycListToPoly_singleton, C_1]
    · refine cycListToPoly_cycListStep hd ?_
      rw [List.map_map]
      have hmap : ∀ e ∈ ((List.range d).filter (· ∣ d)).attach,
          (cycListToPoly ∘ fun e : {x // x ∈ (List.range d).filter (· ∣ d)} => cycList e.1) e =
            cyclotomic e.1 ℚ := by
        intro e _
        have he := e.2
        rw [List.mem_filter, List.mem_range] at he
        exact ih e.1 he.1
      rw [List.map_congr_left hmap, List.attach_map_val (f := fun e => cyclotomic e ℚ),
        ← List.prod_toFinset _ (List.nodup_range.filter _)]
      congr 1
      ext e
      simp [Nat.mem_properDivisors, and_comm]

/-- `cycList d` represents a monic polynomial. -/
theorem monic_cycListToPoly_cycList (d : ℕ) : (cycListToPoly (cycList d)).Monic := by
  rw [cycListToPoly_cycList]
  exact cyclotomic.monic d ℚ

/-- `cycList d` represents a polynomial of degree `φ(d)`. -/
theorem natDegree_cycListToPoly_cycList (d : ℕ) : (cycListToPoly (cycList d)).natDegree = d.totient := by
  rw [cycListToPoly_cycList, natDegree_cyclotomic]

/-! ### Coordinates in the power basis -/

/-- Coordinate vectors of elements of `ℚ(ζ_d)` in the power basis. -/
abbrev CycVec (d : ℕ) : Type := Fin d.totient → ℚ

/-- The element of `ℚ(ζ_d)` with coordinate vector `v` in the power basis: `∑ i, v i ζ_d ^ i`. -/
noncomputable def toCyc {d : ℕ} (v : CycVec d) : CycField d := ∑ i, v i • cycZeta d ^ (i : ℕ)

/-- `toCyc` is the inverse of the coordinate map of `cycBasis`. -/
theorem toCyc_eq_equivFun_symm {d : ℕ} [NeZero d] (v : CycVec d) : toCyc v = (cycBasis d).equivFun.symm v := by
  rw [Basis.equivFun_symm_apply, toCyc]
  simp only [cycBasis_apply]

/-- Every element of `ℚ(ζ_d)` has exactly one coordinate vector. -/
theorem toCyc_bijective (d : ℕ) [NeZero d] : Function.Bijective (toCyc : CycVec d → CycField d) := by
  have h : (toCyc : CycVec d → CycField d) = (cycBasis d).equivFun.symm := funext toCyc_eq_equivFun_symm
  rw [h]
  exact (cycBasis d).equivFun.symm.bijective

/-- `toCyc` is injective. -/
theorem toCyc_injective (d : ℕ) [NeZero d] : Function.Injective (toCyc : CycVec d → CycField d) :=
  (toCyc_bijective d).1

/-- The coordinates of `toCyc v` in `cycBasis` are `v`. -/
theorem cycBasis_repr_toCyc {d : ℕ} [NeZero d] (v : CycVec d) (i : Fin d.totient) :
    (cycBasis d).repr (toCyc v) i = v i := by
  rw [toCyc_eq_equivFun_symm, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- `toCyc` is additive. -/
theorem toCyc_add {d : ℕ} (v w : CycVec d) : toCyc (v + w) = toCyc v + toCyc w := by
  simp only [toCyc, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- `toCyc` maps the zero vector to `0`. -/
theorem toCyc_zero {d : ℕ} : toCyc (0 : CycVec d) = 0 := by
  simp only [toCyc, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- `toCyc` commutes with negation. -/
theorem toCyc_neg {d : ℕ} (v : CycVec d) : toCyc (-v) = -toCyc v := by
  simp only [toCyc, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- `toCyc` commutes with subtraction. -/
theorem toCyc_sub {d : ℕ} (v w : CycVec d) : toCyc (v - w) = toCyc v - toCyc w := by
  simp only [toCyc, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- `toCyc` is `ℚ`-linear. -/
theorem toCyc_smul {d : ℕ} (q : ℚ) (v : CycVec d) : toCyc (q • v) = q • toCyc v := by
  simp only [toCyc, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The class in `ℚ(ζ_d)` of the polynomial with coefficient list `l`. -/
theorem cycMk_cycListToPoly (d : ℕ) (l : List ℚ) :
    AdjoinRoot.mk (cyclotomic d ℚ) (cycListToPoly l) =
      ∑ i ∈ Finset.range l.length, l.getD i 0 • cycZeta d ^ i := by
  rw [cycListToPoly_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rfl

/-- The coordinate vector made of the first `φ(d)` entries of a list (padded by zeros). -/
def cycOfList {d : ℕ} (l : List ℚ) : CycVec d := fun i => l.getD i 0

/-- A list with at most `φ(d)` entries is the coordinate vector of the class of its polynomial. -/
theorem toCyc_cycOfList {d : ℕ} {l : List ℚ} (hl : l.length ≤ d.totient) :
    toCyc (cycOfList l : CycVec d) = AdjoinRoot.mk (cyclotomic d ℚ) (cycListToPoly l) := by
  have hsum : ∑ i ∈ Finset.range l.length, l.getD i 0 • cycZeta d ^ i =
      ∑ i ∈ Finset.range d.totient, l.getD i 0 • cycZeta d ^ i := by
    refine Finset.sum_subset (Finset.range_subset_range.2 hl) fun i _ hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [List.getD_eq_default _ _ hi, zero_smul]
  rw [cycMk_cycListToPoly, hsum, ← Fin.sum_univ_eq_sum_range (fun i => l.getD i 0 • cycZeta d ^ i)]
  rfl

/-- Reading the list of entries of a coordinate vector back gives the vector. -/
theorem cycOfList_ofFn {d : ℕ} (v : CycVec d) : (cycOfList (List.ofFn v) : CycVec d) = v := by
  funext i
  simp only [cycOfList]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- `toCyc v` is the class of the polynomial with coefficient list `v`. -/
theorem toCyc_eq_mk {d : ℕ} (v : CycVec d) :
    toCyc v = AdjoinRoot.mk (cyclotomic d ℚ) (cycListToPoly (List.ofFn v)) := by
  have hl : (List.ofFn v).length ≤ d.totient := by simp
  rw [← toCyc_cycOfList hl, cycOfList_ofFn]

/-! ### Computable arithmetic in `ℚ(ζ_d)` -/

/-- The coordinate vector of the class of the polynomial with coefficient list `l`: the remainder of `l` modulo
`Φ_d`. -/
def cycReduce (d : ℕ) (l : List ℚ) : CycVec d := cycOfList (cycLDivMod (cycList d) d.totient l).2

/-- `cycReduce d l` is the coordinate vector of the class of `cycListToPoly l` in `ℚ(ζ_d)`: reduction modulo
`Φ_d` changes the polynomial by a multiple of `Φ_d`, and the remainder has at most `φ(d)` coefficients. -/
theorem toCyc_cycReduce (d : ℕ) (l : List ℚ) :
    toCyc (cycReduce d l) = AdjoinRoot.mk (cyclotomic d ℚ) (cycListToPoly l) := by
  obtain ⟨h1, h2⟩ := cycLDivMod_spec (monic_cycListToPoly_cycList d) (natDegree_cycListToPoly_cycList d) l
  rw [cycReduce, toCyc_cycOfList h2, h1, cycListToPoly_cycList, map_add, map_mul, AdjoinRoot.mk_self, mul_zero,
    zero_add]

/-- Multiplication in `ℚ(ζ_d)` on coordinate vectors: the product of the coordinate lists, reduced modulo `Φ_d`. -/
def cycMul {d : ℕ} (v w : CycVec d) : CycVec d := cycReduce d (cycLMul (List.ofFn v) (List.ofFn w))

/-- Correctness of `cycMul`: it computes the product in `ℚ(ζ_d)`. -/
theorem toCyc_cycMul {d : ℕ} [NeZero d] (v w : CycVec d) : toCyc (cycMul v w) = toCyc v * toCyc w := by
  rw [cycMul, toCyc_cycReduce, cycListToPoly_cycLMul, map_mul, ← toCyc_eq_mk, ← toCyc_eq_mk]

/-- The coordinate vector of a rational number. -/
def cycOfRat {d : ℕ} (q : ℚ) : CycVec d := cycOfList [q]

/-- Correctness of `cycOfRat`: it computes the image of `q` in `ℚ(ζ_d)`. -/
theorem toCyc_cycOfRat {d : ℕ} [NeZero d] (q : ℚ) :
    toCyc (cycOfRat q : CycVec d) = algebraMap ℚ (CycField d) q := by
  have h : [q].length ≤ d.totient := Nat.totient_pos.2 (NeZero.pos d)
  rw [cycOfRat, toCyc_cycOfList h, cycListToPoly_singleton, AdjoinRoot.mk_C]
  exact (eq_ratCast _ q).trans (eq_ratCast _ q).symm

/-- The coordinate vector of `ζ_d ^ s`: `x^s` reduced modulo `Φ_d`. -/
def cycZetaPow (d s : ℕ) : CycVec d := cycReduce d (List.replicate s 0 ++ [1])

/-- Correctness of `cycZetaPow`: it computes the coordinates of `ζ_d ^ s`. -/
theorem toCyc_cycZetaPow (d : ℕ) [NeZero d] (s : ℕ) : toCyc (cycZetaPow d s) = cycZeta d ^ s := by
  rw [cycZetaPow, toCyc_cycReduce, cycListToPoly_append, cycListToPoly_replicate_zero, cycListToPoly_singleton,
    List.length_replicate, zero_add, C_1, mul_one, map_pow, AdjoinRoot.mk_X]
  rfl

/-! ### The regular representation and ranks -/

/-- The regular representation: the matrix over `ℚ` of multiplication by `toCyc v` in the power basis; column `j`
is the coordinate vector of `toCyc v · ζ_d ^ j`. -/
def cycRegRep {d : ℕ} (v : CycVec d) : Matrix (Fin d.totient) (Fin d.totient) ℚ :=
  Matrix.of fun i j => cycMul v (cycZetaPow d j) i

/-- Correctness of `cycRegRep`: it is the matrix of left multiplication by `toCyc v` in the power basis
(`Algebra.leftMulMatrix`). -/
theorem cycRegRep_eq {d : ℕ} [NeZero d] (v : CycVec d) :
    cycRegRep v = Algebra.leftMulMatrix (cycBasis d) (toCyc v) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, cycBasis_apply, ← toCyc_cycZetaPow, ← toCyc_cycMul, cycBasis_repr_toCyc]
  rfl

/-- The block regular representation of a matrix over `ℚ(ζ_d)` (given by coordinate vectors): every entry is
replaced by its regular representation. -/
def blockRegRep {d : ℕ} {m n : Type*} (M : Matrix m n (CycVec d)) :
    Matrix (m × Fin d.totient) (n × Fin d.totient) ℚ :=
  Matrix.of fun p q => cycRegRep (M p.1 q.1) p.2 q.2

/-- General: rank over F of the block regular representation is [E:F] times the rank over E. The block matrix is the
matrix of `M.mulVecLin`, with scalars restricted to `F`, in the bases of `n → E` and `m → E` built from `b`, and the
`F`-dimension of an `E`-subspace is `[E : F]` times its `E`-dimension. -/
theorem rank_regRepBlock {F E ι m n : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
    (b : Basis ι F E) [Fintype m] [Fintype n] (M : Matrix m n E) :
    (Matrix.of fun (p : m × ι) (q : n × ι) => Algebra.leftMulMatrix b (M p.1 q.1) p.2 q.2).rank =
      Fintype.card ι * M.rank := by
  classical
  set bn : Basis (n × ι) F (n → E) := (Pi.basis fun _ : n => b).reindex (Equiv.sigmaEquivProd n ι) with hbn
  set bm : Basis (m × ι) F (m → E) := (Pi.basis fun _ : m => b).reindex (Equiv.sigmaEquivProd m ι) with hbm
  have hB : (Matrix.of fun (p : m × ι) (q : n × ι) => Algebra.leftMulMatrix b (M p.1 q.1) p.2 q.2) =
      LinearMap.toMatrix bn bm (M.mulVecLin.restrictScalars F) := by
    ext ⟨p, i⟩ ⟨q, j⟩
    rw [LinearMap.toMatrix_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hbn, hbm,
      Basis.reindex_apply, Basis.repr_reindex_apply, Pi.basis_apply, Pi.basis_repr]
    simp
  rw [hB, Matrix.rank_eq_finrank_range_toLin _ bm bn, Matrix.toLin_toMatrix,
    LinearMap.range_restrictScalars, ← finrank_eq_card_basis b, Matrix.rank]
  rw [Module.finrank_mul_finrank F E]
  rfl

/-- **Rank over `ℚ(ζ_d)` computed via `ℚ`**: the block regular representation of a matrix over `ℚ(ζ_d)` has rank
`φ(d)` times its rank over `ℚ(ζ_d)`. -/
theorem rank_blockRegRep {d : ℕ} [NeZero d] {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (CycVec d)) :
    (blockRegRep M).rank = d.totient * (M.map toCyc).rank := by
  have h : blockRegRep M = Matrix.of fun (p : m × Fin d.totient) (q : n × Fin d.totient) =>
      Algebra.leftMulMatrix (cycBasis d) ((M.map toCyc) p.1 q.1) p.2 q.2 := by
    ext p q
    simp only [blockRegRep, Matrix.of_apply, Matrix.map_apply, cycRegRep_eq]
  rw [h, rank_regRepBlock, Fintype.card_fin]

end ShortestVectorLIP.ShrunkSubspace
