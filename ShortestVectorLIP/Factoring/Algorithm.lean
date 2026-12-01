import ShortestVectorLIP.Factoring.Lattice
import ShortestVectorLIP.Factoring.Berlekamp
import ShortestVectorLIP.Factoring.Resultant
import ShortestVectorLIP.LLL.Integral

/-!
# The algorithms of [LLL82, §3]: (3.1), (3.3), (3.5)

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §3 ("Description of the algorithm").

"Denote by `f` a primitive polynomial in `ℤ[X]` of degree `n`, with `n > 0`. In this section we
describe an algorithm that factors `f` into irreducible factors in `ℤ[X]`. We begin with two
auxiliary algorithms." This file defines the three algorithms as computable functions on
coefficient lists (lowest degree first, read by `toPoly`), with every loop driven by explicit
fuel, and proves the facts about them that do not need the propositions of §2. Their correctness
((3.6)) is in `ShortestVectorLIP.Factoring.Correct`.

## Algorithm (3.1) (`alg31 p k f h m`)

"Suppose that, in addition to `f` and `n`, a prime number `p`, a positive integer `k` and a
polynomial `h ∈ ℤ[X]` are given satisfying (2.1), (2.2), (2.3), and (2.4). Assume that the
coefficients of `h` are reduced modulo `p^k` … Let further an integer `m ≥ l` be given, and assume
that inequality (2.14) is satisfied … Let `L` be the lattice defined in (2.6), with basis
`{p^k X^i : 0 ≤ i < l} ∪ {h X^j : 0 ≤ j ≤ m − l}`. Applying algorithm (1.15) we find a reduced basis
`b_1, b_2, …, b_{m+1}` for `L`. If `|b_1| ≥ (p^{kl}/|f|^m)^{1/n}` then by (2.13) we have
`deg(h₀) > m`, and the algorithm stops. If `|b_1| < (p^{kl}/|f|^m)^{1/n}` then by (2.13) and (2.16)
we have `deg(h₀) ≤ m` and `h₀ = gcd(b_1, b_2, …, b_t)` with `t` as in (2.16)."

`alg31` builds `latBasis` (`Lattice.lean`), reduces it with the integral algorithm `LLL.lllInt` of
§1, tests (2.15) in the integer form `|f|^{2m} |b_1|^{2n} < (p^k)^{2l}` (`test217`, see
`cond_2_15_iff`), finds `t` as `1 +` the largest index satisfying (2.17) (`lastIdx`, one pass), and
returns `some (gcdPrim [b_1, …, b_t])` (the gcd by fraction-free elimination, see below), or `none`
when the test fails.

**Deviation (the gcd).** LLL82 compute `gcd(b_1, …, b_t)` "by repeated application of the
subresultant algorithm described in [7, Sect. 4.6.1]". `gcdPrim` instead uses fraction-free linear
algebra. With `m = max(1, max_j deg b_j)` (`gcdDeg`), let `V` be the `ℚ`-row space of the integer
matrix `gcdTable` with rows `X^i b_j` (`0 ≤ i < m`) and `2m` columns ordered from degree `2m − 1`
down to `0`. Every element of `V` is a multiple of the gcd `g`, and `g ∈ V`: `g = ∑ s_j b_j` with
`deg s_j < m` after reducing the `s_j` modulo `b_1/g` (`exists_small_bezout`; if `b_1/g` is
constant, `g` is a multiple of `b_1`). So `g` is, up to a scalar, the nonzero element of `V` of
least degree, which is the last nonzero row of the reduced row echelon form
(`rref_exists_le_of_mem_span`). `gcdRow` runs cslib-frontier's fraction-free Bareiss–Jordan
elimination `bareissElim` on `gcdTable` and reads, in its final table, the integer row of the last
pivot. It is `Δ` times the last nonzero row of the reduced row echelon form, for the final pivot
determinant `Δ ≠ 0` (cslib-frontier's `rationalElim` builds the reduced row echelon form from the
pivot rows by `scaledIntRow`; the proof uses this through the matrix over `ℚ`, `gcdTableQ`), so it
is a gcd over `ℚ` (`gcdRow_spec`). `gcdPrim` takes its primitive part with positive leading
coefficient (`primPartZ`) and removes trailing zeros (`trim`); by Gauss's lemma this is the gcd in
`ℤ[X]` up to sign whenever it is primitive (`gcdPrim_spec`). No rational number is computed. All
integers of the elimination are bounded by cslib-frontier's Hadamard/factorial bound
`stageEntryBound` (`ShortestVectorLIP.Factoring.Sizes`).

## Algorithm (3.3) (`alg33 p f h`)

"Write `l = deg(h)`. If `l = n` then `h₀ = f`, and the algorithm stops. Let now `l < n`. We first
calculate the least positive integer `k` for which (2.14) holds with `m` replaced by `n − 1`:
`p^{kl} > 2^{(n−1)n/2} (2(n−1) choose n−1)^{n/2} |f|^{2n−1}`. Next we modify `h`, without changing
`(h mod p)`, in such a way that (2.2) holds for the value of `k` just calculated … This can be
accomplished by the use of Hensel's lemma … Let `u` be the greatest integer for which
`l ≤ (n − 1)/2^u`. We perform algorithm (3.1) for each of the values `m = [(n−1)/2^u],
[(n−1)/2^{u−1}], …, [(n−1)/2], n − 1` in succession, with `[x]` denoting the greatest integer
`≤ x`; but we stop as soon as for one of these values of `m` algorithm (3.1) succeeds in
determining `h₀`. If this does not occur for any `m` in the sequence then `deg(h₀) > n − 1`, so
`h₀ = f` and we stop."

* `bound33 n F = 2^{(n−1)n} C(2(n−1), n−1)^n F^{2n−1}` is the square of the right-hand side
  (`F = |f|²`); `leastK p l B` is the least `k ≥ 1` with `B < (p^k)^{2l}`, searched with fuel
  `⌊log₂ B⌋ + 1` (`leastK_spec`: the fuel suffices; the inequality is (3.3)'s by `cond_3_3_iff`).
* The lift is `henselLift` (`Hensel.lean`) with the cofactor `henselCofactor p f h`
  (`(f mod p) / (h mod p)` by exact division in `𝔽ₚ[X]`, lifted to `[0, p)`).
* `mSeq n l` is the sequence of `m`, with `u = ⌊log₂ ⌊(n − 1)/l⌋⌋` (`mSeq_u_spec`: the greatest
  `u` with `l · 2^u ≤ n − 1`, i.e. `l ≤ (n − 1)/2^u`); the loop is `List.findSome?`, which stops at
  the first success.

## Algorithm (3.5) (`factor35 f`)

"The first step is to calculate the resultant `R(f, f′)` … If `R(f, f′) = 0` then `f` and `f′`
have a greatest common divisor `g` in `ℤ[X]` of positive degree … Assume now that
`R(f, f′) ≠ 0`. In the second step we determine the smallest prime number `p` not dividing
`R(f, f′)`, and we decompose `(f mod p)` into irreducible factors in `𝔽ₚ[X]` by means of
Berlekamp's algorithm … In the third step we assume that we know a decomposition `f = f₁f₂` in
`ℤ[X]` such that the complete factorizations of `f₁` in `ℤ[X]` and `(f₂ mod p)` in `𝔽ₚ[X]` are
known. At the start we can take `f₁ = 1`, `f₂ = f`. In this situation we proceed as follows. If
`f₂ = ±1` then `f = ±f₁` is completely factored in `ℤ[X]`, and the algorithm stops. Suppose now
that `f₂` has positive degree, and choose an irreducible factor `(h mod p)` of `(f₂ mod p)` in
`𝔽ₚ[X]`. We may assume that the coefficients of `h` are reduced modulo `p` and that `h` has
leading coefficient `1`. Then we are in the situation described at the start of algorithm (3.3),
with `f₂` in the role of `f`, and we use that algorithm to find the irreducible factor `h₀` of `f₂`
in `ℤ[X]` for which `(h mod p)` divides `(h₀ mod p)`. We now replace `f₁` and `f₂` by `f₁h₀` and
`f₂/h₀`, respectively, and from the list of irreducible factors of `(f₂ mod p)` we delete those that
divide `(h₀ mod p)`. After this we return to the beginning of the third step. … Suppose now that
`R(f, f′) = 0`, let `g` be the gcd of `f` and `f′` in `ℤ[X]`, and put `f₀ = f/g`. Then `f₀` has no
multiple factors in `ℤ[X]`, so `R(f₀, f₀′) ≠ 0`, and we can factor `f₀` using the main part of the
algorithm. Since each irreducible factor of `g` in `ℤ[X]` divides `f₀` we can now complete the
factorization of `f = f₀g` by a few trial divisions."

* First step: `discrResAbs f` (`|R(f, f′)|`, `Resultant.lean`) and, if it vanishes,
  `sqfDecomp f = (f₀, g)`.
* Second and third steps (`factorSqf`): `p = smallPrime (discrResAbs f)`, `berlekamp p (f mod p)`,
  then the loop `step35` on the state `(factors of f₁, f₂, modular factors of f₂)` with fuel
  `deg f` (each pass that does not stop lowers `deg f₂`). The chosen `h` is the first remaining
  modular factor, lifted to `[0, p)` (`ofZMod`); the deletion test is `dvdMonicTest` (remainder
  zero); `f₂/h₀` is `divExactZ`.
* Trial divisions (`trialDiv`): `g` is divided by each factor of `f₀` as long as possible
  (`trialDivOne`, fuel `deg` of the current cofactor), with the test `dvdZTest` (exact division
  and multiplication back). `irreducible_dvd_of_dvd_derivative` is LLL82's "each irreducible
  factor of `g` in `ℤ[X]` divides `f₀`".

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial Cslib.LinearAlgebra

/-! ### `t` of (2.16): the last index satisfying a test -/

/-- `1 +` the largest `j < r` with `P j`, or `0` if there is none: one pass over
`j = 0, 1, …, r − 1`. -/
def lastIdx (P : ℕ → Bool) (r : ℕ) : ℕ :=
  (List.range r).foldl (fun acc j => if P j then j + 1 else acc) 0

theorem lastIdx_succ (P : ℕ → Bool) (r : ℕ) :
    lastIdx P (r + 1) = if P r then r + 1 else lastIdx P r := by
  rw [lastIdx, lastIdx, List.range_succ, List.foldl_append]
  rfl

/-- **`lastIdx` is `1 +` the last index satisfying the test.** -/
theorem lastIdx_spec (P : ℕ → Bool) (r : ℕ) :
    lastIdx P r ≤ r ∧ (∀ j, j < r → P j = true → j < lastIdx P r) ∧
      (0 < lastIdx P r → P (lastIdx P r - 1) = true) := by
  induction r with
  | zero => simp [lastIdx]
  | succ r ih =>
    rw [lastIdx_succ]
    by_cases h : P r = true
    · rw [ite_eq_left h]
      exact ⟨le_rfl, fun j hj _ => hj, fun _ => by simpa using h⟩
    · rw [ite_eq_right h]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by omega, fun j hj hPj => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj hPj
      · exact absurd hPj h

/-! ### The gcd of (3.1), by fraction-free elimination -/

/-- The degree bound `m = max(1, max_j deg b_j)` of the gcd computation. -/
def gcdDeg (bs : List (List ℤ)) : ℕ := max 1 (bs.foldr (fun b acc => max (deg b) acc) 0)

theorem one_le_gcdDeg (bs : List (List ℤ)) : 1 ≤ gcdDeg bs := le_max_left _ _

theorem deg_le_gcdDeg {bs : List (List ℤ)} {b : List ℤ} (hb : b ∈ bs) : deg b ≤ gcdDeg bs := by
  have key : ∀ l : List (List ℤ), ∀ b ∈ l, deg b ≤ l.foldr (fun b acc => max (deg b) acc) 0 := by
    intro l
    induction l with
    | nil => exact fun b hb => absurd hb List.not_mem_nil
    | cons a l ih =>
      intro b hb
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_max_left _ _
      · exact (ih b hb).trans (le_max_right _ _)
  exact (key bs b hb).trans (le_max_right _ _)

/-- Entry `c` of the row `X^i b_j` of the gcd matrix: the coefficient of `X^{2m−1−c}`. -/
def gcdEntry (bs : List (List ℤ)) (m j i c : ℕ) : ℤ :=
  if i ≤ 2 * m - 1 - c then (bs.getD j []).getD (2 * m - 1 - c - i) 0 else 0

/-- **The matrix of the gcd of (3.1)**: with `m = gcdDeg bs`, the integer rows `X^i b_j` (row
`j m + i`, `j < t`, `0 ≤ i < m`), each with `2m` columns, from the coefficient of `X^{2m−1}` down to
that of `X⁰`. -/
def gcdTable (bs : List (List ℤ)) : IntTable :=
  ⟨bs.length * gcdDeg bs, 2 * gcdDeg bs, Cslib.tabulateTable (bs.length * gcdDeg bs)
    (2 * gcdDeg bs) fun r c => gcdEntry bs (gcdDeg bs) (r / gcdDeg bs) (r % gcdDeg bs) c⟩

/-- The gcd matrix has `t m` rows (`t = bs.length`, `m = gcdDeg bs`). -/
theorem gcdTable_numRows (bs : List (List ℤ)) :
    (gcdTable bs).numRows = bs.length * gcdDeg bs := rfl

/-- The gcd matrix has `2m` columns (`m = gcdDeg bs`). -/
theorem gcdTable_numCols (bs : List (List ℤ)) : (gcdTable bs).numCols = 2 * gcdDeg bs := rfl

/-- **The gcd row**: the fraction-free Bareiss–Jordan elimination of `gcdTable bs`
(cslib-frontier's `bareissElim`), and in its final table the row of the last pivot (the pivot
found in the largest column), read in ascending order of degrees. It is `Δ` times the last nonzero
row of the reduced row echelon form, the monic gcd over `ℚ`, for the final pivot determinant
`Δ ≠ 0`; `gcdRow_spec` proves that it is a gcd over `ℚ`. Edge cases: when every `b_j` is a
constant, `gcdDeg bs = 1` and the rows are `(0, b_j)`; when no `b_j` is nonzero, there is no pivot
and the row read is row `0` of the zero table (or empty, if `bs = []`). `gcdRow_spec` and
`gcdPrim_spec` assume some `b_j ≠ 0`. -/
def gcdRow (bs : List (List ℤ)) : List ℤ :=
  let st := bareissElim (gcdTable bs)
  (st.table.rows.getD (st.pivotRows.getD (st.pivotRows.length - 1) 0) []).reverse

/-- **The gcd of algorithm (3.1)**, `gcd(b_1, …, b_t)`: the gcd row (`gcdRow`) with its content
removed (positive leading coefficient), trimmed. -/
def gcdPrim (bs : List (List ℤ)) : List ℤ := trim (primPartZ (gcdRow bs))

/-! #### Vectors listed from the highest degree down -/

/-- The polynomial `∑_c w_c X^{N−1−c}` of a vector listing coefficients from degree `N − 1` down
to `0` (the column order of `gcdTable`). -/
noncomputable def revPoly {N : ℕ} (w : Fin N → ℚ) : ℚ[X] := ∑ c, C (w c) * X ^ (N - 1 - (c : ℕ))

theorem coeff_revPoly {N : ℕ} (w : Fin N → ℚ) (k : ℕ) :
    (revPoly w).coeff k = if h : k < N then w ⟨N - 1 - k, by omega⟩ else 0 := by
  rw [revPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨N - 1 - k, by omega⟩]
    · rw [ite_eq_left (show k = N - 1 - (N - 1 - k) by omega)]
    · intro c _ hc
      refine ite_eq_right fun hk => hc (Fin.ext ?_)
      have := c.isLt
      show (c : ℕ) = N - 1 - k
      omega
    · simp
  · refine Finset.sum_eq_zero fun c _ => ite_eq_right fun hk => ?_
    have := c.isLt
    omega

theorem coeff_revPoly_rev {N : ℕ} (w : Fin N → ℚ) (c : Fin N) :
    (revPoly w).coeff (N - 1 - (c : ℕ)) = w c := by
  rw [coeff_revPoly, dite_eq_left (by have := c.isLt; omega)]
  congr 1
  ext
  show N - 1 - (N - 1 - (c : ℕ)) = c
  have := c.isLt
  omega

theorem revPoly_add {N : ℕ} (v w : Fin N → ℚ) : revPoly (v + w) = revPoly v + revPoly w := by
  simp only [revPoly, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]

theorem revPoly_smul {N : ℕ} (a : ℚ) (v : Fin N → ℚ) : revPoly (a • v) = C a * revPoly v := by
  simp only [revPoly, Pi.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum, mul_assoc]

theorem revPoly_zero {N : ℕ} : revPoly (0 : Fin N → ℚ) = 0 := by
  simp [revPoly]

/-- `revPoly` as a `ℚ`-linear map. -/
noncomputable def revPolyL (N : ℕ) : (Fin N → ℚ) →ₗ[ℚ] ℚ[X] where
  toFun := revPoly
  map_add' := revPoly_add
  map_smul' a v := by rw [revPoly_smul, RingHom.id_apply, smul_eq_C_mul]

theorem revPolyL_apply {N : ℕ} (v : Fin N → ℚ) : revPolyL N v = revPoly v := rfl

theorem revPoly_injective {N : ℕ} : Function.Injective (revPoly : (Fin N → ℚ) → ℚ[X]) := by
  intro v w h
  funext c
  rw [← coeff_revPoly_rev v c, ← coeff_revPoly_rev w c, h]

/-- If the first nonzero entry of `w` is in column `c₀`, then `revPoly w` has degree
`N − 1 − c₀`. -/
theorem natDegree_revPoly_of_lead {N : ℕ} {w : Fin N → ℚ} {c₀ : Fin N} (h0 : ∀ j < c₀, w j = 0)
    (h1 : w c₀ ≠ 0) : (revPoly w).natDegree = N - 1 - (c₀ : ℕ) := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [coeff_revPoly_rev]; exact h1)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_revPoly]
  split_ifs with h
  · apply h0
    rw [Fin.lt_def]
    show N - 1 - k < c₀
    have := c₀.isLt
    omega
  · rfl

theorem le_natDegree_revPoly {N : ℕ} {v : Fin N → ℚ} {j : Fin N} (hj : v j ≠ 0) :
    N - 1 - (j : ℕ) ≤ (revPoly v).natDegree :=
  le_natDegree_of_ne_zero (by rw [coeff_revPoly_rev]; exact hj)

/-! #### Two facts behind the method -/

/-- **The last nonzero row of a reduced row echelon form has the largest leading column**: if row
`i_w` of `U` has its leading entry in column `c_w` and the rows below it vanish, every nonzero `v`
in the row space has a nonzero entry in a column `≤ c_w`. (Write `v = ∑ c_i U_i`; for the first row
`i₀` with `c_i ≠ 0` and `U_i ≠ 0`, the entry of `v` at the leading column of `U_{i₀}` is
`c_{i₀} U_{i₀, ·} ≠ 0`, the later rows vanishing there.) -/
theorem rref_exists_le_of_mem_span {R C : ℕ} {U : Matrix (Fin R) (Fin C) ℚ}
    (hU : U.IsReducedRowEchelon) {iw : Fin R} (hlast : ∀ i, iw < i → U i = 0) {cw : Fin C}
    (hcw : U.IsLeadingEntry iw cw) {v : Fin C → ℚ}
    (hv : v ∈ Submodule.span ℚ (Set.range U)) (hv0 : v ≠ 0) : ∃ j, j ≤ cw ∧ v j ≠ 0 := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hv
  have hlt_lead : ∀ {i₁ i₂ : Fin R} {c₁ c₂ : Fin C}, i₁ < i₂ → U.IsLeadingEntry i₁ c₁ →
      U.IsLeadingEntry i₂ c₂ → c₁ < c₂ := by
    intro i₁ i₂ c₁ c₂ h12 h1 h2
    by_contra hle
    push Not at hle
    exact h2.2 (hU.isRowEchelon h12 fun j₁ hj₁ => h1.1 j₁ (lt_of_lt_of_le hj₁ hle))
  set S := Finset.univ.filter fun i => c i ≠ 0 ∧ U i ≠ 0 with hS
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hv0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hci : c i = 0
    · rw [hci, zero_smul]
    · have hUi : U i = 0 := by
        by_contra hUi
        have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hci, hUi⟩
        rw [hne] at hiS
        exact absurd hiS (Finset.notMem_empty _)
      rw [hUi, smul_zero]
  set i₀ := S.min' hSne with hi₀
  obtain ⟨-, hci₀, hUi₀⟩ := Finset.mem_filter.1 (Finset.min'_mem S hSne)
  obtain ⟨c₀, hc₀⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 hUi₀
  have hi₀w : i₀ ≤ iw := by
    by_contra h
    push Not at h
    exact hUi₀ (hlast i₀ h)
  have hc₀w : c₀ ≤ cw := by
    have hc₀i : U.IsLeadingEntry i₀ c₀ := hc₀
    rcases eq_or_lt_of_le hi₀w with h | h
    · rw [h] at hc₀i
      exact le_of_eq (hc₀i.unique hcw)
    · exact (hlt_lead h hc₀i hcw).le
  refine ⟨c₀, hc₀w, ?_⟩
  have hval : (∑ i, c i • U i) c₀ = c i₀ * U i₀ c₀ := by
    rw [Finset.sum_apply, Finset.sum_eq_single i₀]
    · simp only [Pi.smul_apply, smul_eq_mul]
    · intro i _ hne
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hci : c i = 0
      · rw [hci, zero_mul]
      · by_cases hUi : U i = 0
        · rw [hUi]
          simp
        · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hci, hUi⟩
          have hlt : i₀ < i := lt_of_le_of_ne (Finset.min'_le S i hiS) (Ne.symm hne)
          obtain ⟨ci, hci'⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 hUi
          rw [hci'.1 c₀ (hlt_lead hlt hc₀ hci'), mul_zero]
    · simp
  rw [hval]
  exact mul_ne_zero hci₀ hc₀.2

/-- **A Bezout identity with small cofactors**: if `G = ∑ S_j B_j` divides every `B_j`, all of
degree `≤ m` (`m ≥ 1`), and `B_{j₀} ≠ 0`, then `G = ∑ S'_j B_j` with `deg S'_j < m`. With
`Q = B_{j₀}/G`: if `Q` is constant, `G` is a multiple of `B_{j₀}`; otherwise reduce `S_j` modulo
`Q` for `j ≠ j₀` (the quotients move into the cofactor of `B_{j₀}`, as `Q B_j = B_{j₀} (B_j/G)`),
and then `deg S'_{j₀} < m − deg G` by comparing degrees. -/
theorem exists_small_bezout {t m : ℕ} (hm : 1 ≤ m) (B : Fin t → ℚ[X])
    (hdeg : ∀ j, (B j).natDegree ≤ m) {G : ℚ[X]} (hG : ∀ j, G ∣ B j) {j₀ : Fin t}
    (hj₀ : B j₀ ≠ 0) {S : Fin t → ℚ[X]} (hS : ∑ j, S j * B j = G) :
    ∃ S' : Fin t → ℚ[X], (∀ j, (S' j).natDegree < m) ∧ ∑ j, S' j * B j = G := by
  classical
  obtain ⟨Q, hQ⟩ := hG j₀
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact hj₀ hQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hj₀ hQ
  have hdegB : (B j₀).natDegree = G.natDegree + Q.natDegree := by
    rw [hQ, natDegree_mul hG0 hQ0]
  have hBm := hdeg j₀
  by_cases hQd : Q.natDegree = 0
  · -- `B_{j₀} = q G`
    obtain ⟨q, rfl⟩ : ∃ q, Q = C q := ⟨_, eq_C_of_natDegree_eq_zero hQd⟩
    have hq0 : q ≠ 0 := fun h => hQ0 (by rw [h, C_0])
    refine ⟨fun j => if j = j₀ then C q⁻¹ else 0, fun j => ?_, ?_⟩
    · dsimp only
      by_cases hj : j = j₀
      · rw [ite_eq_left hj, natDegree_C]
        omega
      · rw [ite_eq_right hj, natDegree_zero]
        omega
    · rw [Finset.sum_eq_single j₀ (fun j _ hj => by dsimp only; rw [ite_eq_right hj, zero_mul])
        (fun h => absurd (Finset.mem_univ j₀) h)]
      dsimp only
      rw [ite_eq_left rfl, hQ, mul_comm G, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hq0, C_1,
        one_mul]
  · choose D hD using hG
    set S' : Fin t → ℚ[X] := fun j => if j = j₀ then
      S j₀ + ∑ i ∈ Finset.univ.erase j₀, (S i / Q) * D i else S j % Q with hS'
    have hsum : ∑ j, S' j * B j = G := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← hS,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have e1 : S' j₀ = S j₀ + ∑ i ∈ Finset.univ.erase j₀, (S i / Q) * D i := by
        simp only [hS', ↓reduceIte]
      have e2 : ∀ j ∈ Finset.univ.erase j₀, S' j * B j + (S j / Q) * D j * B j₀ = S j * B j := by
        intro j hj
        simp only [hS']
        rw [ite_eq_right (Finset.ne_of_mem_erase hj), hQ, hD j]
        have := EuclideanDomain.div_add_mod (S j) Q
        linear_combination (G * D j) * this
      rw [e1, add_mul, Finset.sum_mul, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => by rw [add_comm]; exact e2 j hj
    refine ⟨S', fun j => ?_, hsum⟩
    by_cases hj : j = j₀
    · -- the cofactor of `B_{j₀}`
      subst hj
      by_cases hz : S' j = 0
      · rw [hz, natDegree_zero]
        omega
      have hrest : S' j * B j = G - ∑ i ∈ Finset.univ.erase j, S' i * B i := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        ring
      have hN : (G - ∑ i ∈ Finset.univ.erase j, S' i * B i).natDegree ≤
          Q.natDegree - 1 + m := by
        refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
        refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        have hi' : i ≠ j := Finset.ne_of_mem_erase hi
        simp only [hS']
        rw [ite_eq_right hi']
        refine (natDegree_mul_le).trans ?_
        have h1 : (S i % Q).natDegree < Q.natDegree := natDegree_mod_lt _ hQd
        have h2 := hdeg i
        omega
      rw [← hrest, natDegree_mul hz hj₀] at hN
      omega
    · simp only [hS']
      rw [ite_eq_right hj]
      have h1 : (S j % Q).natDegree < Q.natDegree := natDegree_mod_lt _ hQd
      omega

/-! #### The elimination and the reduced row echelon form -/

/-- The gcd matrix is rectangular. -/
theorem gcdTable_wellFormed (bs : List (List ℤ)) : (gcdTable bs).WellFormed :=
  Cslib.isTableShape_tabulateTable _ _ _

theorem gcdTable_entry {bs : List (List ℤ)} {r c : ℕ} (hr : r < bs.length * gcdDeg bs)
    (hc : c < 2 * gcdDeg bs) :
    (gcdTable bs).entry r c = gcdEntry bs (gcdDeg bs) (r / gcdDeg bs) (r % gcdDeg bs) c :=
  Cslib.rowEntry_tabulateTable_of_lt _ hr hc

/-- The gcd matrix over `ℚ`, for the proofs only: cslib-frontier's `rationalElim` of it runs the
elimination of `gcdTable bs` (`clearDenoms_gcdTableQ`) and adds the reduced row echelon form, whose
properties (`rationalElim_spec`) give those of the gcd row. -/
def gcdTableQ (bs : List (List ℤ)) : RatTable :=
  ⟨bs.length * gcdDeg bs, 2 * gcdDeg bs, (List.range (bs.length * gcdDeg bs)).map fun r =>
    (List.range (2 * gcdDeg bs)).map fun c =>
      ((gcdEntry bs (gcdDeg bs) (r / gcdDeg bs) (r % gcdDeg bs) c : ℤ) : ℚ)⟩

theorem gcdTableQ_entry {bs : List (List ℤ)} {r c : ℕ} (hr : r < bs.length * gcdDeg bs)
    (hc : c < 2 * gcdDeg bs) :
    (gcdTableQ bs).entry r c = gcdEntry bs (gcdDeg bs) (r / gcdDeg bs) (r % gcdDeg bs) c := by
  simp only [RatTable.entry, gcdTableQ]
  rw [List.getD_map_range _ _ hr, List.getD_map_range _ _ hc]

/-- Clearing the denominators of a row of integers gives the integers back. -/
theorem clearRow_map_intCast (l : List ℤ) : clearRow (l.map ((↑) : ℤ → ℚ)) = l := by
  have key : ∀ (l : List ℤ) (acc : ℕ),
      (l.map ((↑) : ℤ → ℚ)).foldl (fun acc q => acc * q.den) acc = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons a l ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, Rat.den_intCast, mul_one]
      exact ih acc
  have hd : rowDenomProd (l.map ((↑) : ℤ → ℚ)) = 1 := key l 1
  show (l.map ((↑) : ℤ → ℚ)).map
    (fun q => q.num * Int.ofNat (rowDenomProd (l.map ((↑) : ℤ → ℚ)) / q.den)) = l
  rw [hd, List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun a _ => ?_
  simp

/-- `rationalElim (gcdTableQ bs)` eliminates `gcdTable bs`: clearing the denominators of the
matrix over `ℚ` gives the integer matrix back. -/
theorem clearDenoms_gcdTableQ (bs : List (List ℤ)) : clearDenoms (gcdTableQ bs) = gcdTable bs := by
  unfold clearDenoms gcdTable Cslib.tabulateTable
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have h1 : normalizedRatRow (gcdTableQ bs) i = ((List.range (2 * gcdDeg bs)).map fun c =>
      gcdEntry bs (gcdDeg bs) (i / gcdDeg bs) (i % gcdDeg bs) c).map ((↑) : ℤ → ℚ) := by
    unfold normalizedRatRow
    rw [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    rw [List.mem_range] at hc
    exact gcdTableQ_entry hi hc
  rw [h1, clearRow_map_intCast]

/-- **The rows of the gcd matrix**: row `r = j m + i` is `X^i b_j`. -/
theorem revPoly_gcdTableQ_row (bs : List (List ℤ)) (r : Fin (gcdTableQ bs).numRows) :
    revPoly ((gcdTableQ bs).toMatrix r) = X ^ ((r : ℕ) % gcdDeg bs) *
      (toPoly (bs.getD ((r : ℕ) / gcdDeg bs) [])).map (Int.castRingHom ℚ) := by
  have hm1 := one_le_gcdDeg bs
  have hr : (r : ℕ) < bs.length * gcdDeg bs := r.isLt
  have hj : (r : ℕ) / gcdDeg bs < bs.length := (Nat.div_lt_iff_lt_mul (by omega)).2 hr
  have hi : (r : ℕ) % gcdDeg bs < gcdDeg bs := Nat.mod_lt _ (by omega)
  have hdeg : (toPoly (bs.getD ((r : ℕ) / gcdDeg bs) [])).natDegree ≤ gcdDeg bs := by
    rw [← deg_eq, List.getD_eq_getElem _ _ hj]
    exact deg_le_gcdDeg (List.getElem_mem _)
  ext k
  rw [coeff_revPoly, coeff_X_pow_mul']
  have hN : (gcdTableQ bs).numCols = 2 * gcdDeg bs := rfl
  by_cases h1 : k < (gcdTableQ bs).numCols
  · rw [dite_eq_left h1]
    have hk : k < 2 * gcdDeg bs := h1
    have hc : (gcdTableQ bs).numCols - 1 - k < 2 * gcdDeg bs := by omega
    show (gcdTableQ bs).entry r ((gcdTableQ bs).numCols - 1 - k) = _
    rw [gcdTableQ_entry hr hc, gcdEntry]
    have e : 2 * gcdDeg bs - 1 - ((gcdTableQ bs).numCols - 1 - k) = k := by
      rw [hN]
      omega
    rw [e]
    by_cases h2 : (r : ℕ) % gcdDeg bs ≤ k
    · rw [ite_eq_left h2, ite_eq_left h2, coeff_map, coeff_toPoly, eq_intCast]
    · rw [ite_eq_right h2, ite_eq_right h2, Int.cast_zero]
  · rw [dite_eq_right h1]
    have hk : ¬ k < 2 * gcdDeg bs := h1
    by_cases h2 : (r : ℕ) % gcdDeg bs ≤ k
    · rw [ite_eq_left h2, coeff_map, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · rw [ite_eq_right h2]

/-- **The pivot entries of the elimination**: in a state of cslib-frontier's Bareiss–Jordan
elimination, the entry of the pivot row number `a` in its pivot column is the pivot determinant
(`Matrix.bareissMatrix_pivot_col_self`). -/
theorem bareiss_pivot_entry {T : IntTable} {c : ℕ} {st : BareissState}
    (hinv : BareissInv T c st) {a : ℕ} (ha : a < st.pivotRows.length) :
    st.table.entry st.pivotRows[a] (st.pivotCols[a]'(hinv.len_eq ▸ ha)) = st.pivotDet := by
  have hrow : st.pivotRows[a] < T.numRows := hinv.row_lt _ (List.getElem_mem _)
  have hcol : st.pivotCols[a]'(hinv.len_eq ▸ ha) < T.numCols :=
    hinv.col_dim _ (List.getElem_mem _)
  have hΔ : Matrix.pivotDet T.toMatrix (finSel st.pivotRows rfl hinv.row_lt)
      (finSel st.pivotCols hinv.len_eq hinv.col_dim) ≠ 0 := by
    rw [← hinv.pivotDet_eq]; exact hinv.pivotDet_ne_zero
  have h1 := hinv.table_eq ⟨_, hrow⟩ ⟨_, hcol⟩
  have h2 := Matrix.bareissMatrix_pivot_col_self T.toMatrix
    (Matrix.injective_of_pivotDet_ne_zero hΔ).1 (finSel st.pivotCols hinv.len_eq hinv.col_dim)
    ⟨a, ha⟩
  exact (h1.trans h2).trans hinv.pivotDet_eq.symm

/-- **The gcd row is a gcd over `ℚ`** of the entries (if one of them is nonzero): it is nonzero,
and its divisors over `ℚ` are exactly the common divisors. The row space `V` of the gcd matrix
consists of multiples of the gcd `G` (the rows are `X^i b_j`) and contains `G`
(`exists_small_bezout`), so `G` is, up to a scalar, the nonzero element of `V` of least degree. The
reduced row echelon form of the matrix (`rationalElim`) has the scaled pivot rows of the final
Bareiss table as its rows, in the order of their pivot columns, and zero rows after them; so its
row number `k − 1` (`k` the number of pivots) is the last nonzero row, which has the least degree
(`rref_exists_le_of_mem_span`); and the gcd row is `Δ` times it, reversed. -/
theorem gcdRow_spec {bs : List (List ℤ)} (hbs : ∃ b ∈ bs, toPoly b ≠ 0) :
    toPoly (gcdRow bs) ≠ 0 ∧ ∀ d : ℚ[X], d ∣ (toPoly (gcdRow bs)).map (Int.castRingHom ℚ) ↔
      ∀ b ∈ bs, d ∣ (toPoly b).map (Int.castRingHom ℚ) := by
  classical
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have hm1 := one_le_gcdDeg bs
  set B : Fin bs.length → ℚ[X] := fun j => (toPoly bs[j]).map φ with hB
  have hBget : ∀ j : Fin bs.length, (toPoly (bs.getD j [])).map φ = B j := fun j => by
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  have hBmem : ∀ b ∈ bs, ∃ j : Fin bs.length, B j = (toPoly b).map φ := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    exact ⟨⟨j, hj⟩, rfl⟩
  have hBdeg : ∀ j, (B j).natDegree ≤ gcdDeg bs := fun j =>
    natDegree_map_le.trans (by rw [← deg_eq]; exact deg_le_gcdDeg (List.getElem_mem _))
  obtain ⟨b₀, hb₀, hb₀0⟩ := hbs
  obtain ⟨j₀, hj₀⟩ := hBmem b₀ hb₀
  have hBj₀ : B j₀ ≠ 0 := by
    rw [hj₀]
    exact (Polynomial.map_ne_zero_iff hinj).2 hb₀0
  -- the gcd `G`, a generator of the ideal of the entries
  set I : Ideal ℚ[X] := Ideal.span (Set.range B) with hI
  set G := Submodule.IsPrincipal.generator I with hG
  have hGdvd : ∀ j, G ∣ B j := fun j => by
    have h1 : B j ∈ I := Ideal.subset_span ⟨j, rfl⟩
    rw [← Ideal.span_singleton_generator I] at h1
    exact Ideal.mem_span_singleton.1 h1
  obtain ⟨S, hS⟩ : ∃ S : Fin bs.length → ℚ[X], ∑ j, S j * B j = G := by
    obtain ⟨S, hS⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℚ[X]).1 (Submodule.IsPrincipal.generator_mem I)
    exact ⟨S, by simpa only [smul_eq_mul] using hS⟩
  have hGuniv : ∀ d, (∀ j, d ∣ B j) → d ∣ G := fun d hd => by
    rw [← hS]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hd j) _
  have hG0 : G ≠ 0 := fun h0 => hBj₀ (by obtain ⟨c, hc⟩ := hGdvd j₀; rw [hc, h0, zero_mul])
  obtain ⟨S', hS'deg, hS'⟩ := exists_small_bezout hm1 B hBdeg hGdvd hBj₀ hS
  -- the row space `V` of the gcd matrix over `ℚ`
  set M := gcdTableQ bs with hM
  set V := Submodule.span ℚ (Set.range M.toMatrix) with hV
  have hidx : ∀ (j : Fin bs.length) (i : Fin (gcdDeg bs)),
      (j : ℕ) * gcdDeg bs + i < M.numRows := by
    intro j i
    show (j : ℕ) * gcdDeg bs + i < bs.length * gcdDeg bs
    have h1 := j.isLt
    have h2 := i.isLt
    nlinarith
  have hrowji : ∀ (j : Fin bs.length) (i : Fin (gcdDeg bs)),
      revPoly (M.toMatrix ⟨(j : ℕ) * gcdDeg bs + i, hidx j i⟩) = X ^ (i : ℕ) * B j := by
    intro j i
    rw [revPoly_gcdTableQ_row, ← hφ]
    have e1 : ((j : ℕ) * gcdDeg bs + i) % gcdDeg bs = i := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have e2 : ((j : ℕ) * gcdDeg bs + i) / gcdDeg bs = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.isLt, zero_add]
    simp only [e1, e2, hBget]
  have hrowdvd : ∀ r : Fin M.numRows, G ∣ revPoly (M.toMatrix r) := by
    intro r
    rw [revPoly_gcdTableQ_row, ← hφ]
    have hj : (r : ℕ) / gcdDeg bs < bs.length := (Nat.div_lt_iff_lt_mul (by omega)).2 r.isLt
    rw [hBget ⟨_, hj⟩]
    exact dvd_mul_of_dvd_right (hGdvd _) _
  have hVdvd : ∀ v ∈ V, G ∣ revPoly v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, rfl⟩
      exact hrowdvd r
    · rw [revPoly_zero]
      exact dvd_zero _
    · intro x y _ _ hx hy
      rw [revPoly_add]
      exact dvd_add hx hy
    · intro a x _ hx
      rw [revPoly_smul]
      exact dvd_mul_of_dvd_right hx _
  obtain ⟨vG, hvGV, hvG⟩ : ∃ v ∈ V, revPoly v = G := by
    refine ⟨∑ j : Fin bs.length, ∑ i : Fin (gcdDeg bs),
      (S' j).coeff i • M.toMatrix ⟨(j : ℕ) * gcdDeg bs + i, hidx j i⟩,
      Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
    rw [← revPolyL_apply, map_sum]
    simp only [map_sum, map_smul, revPolyL_apply, hrowji]
    rw [← hS']
    refine Finset.sum_congr rfl fun j _ => ?_
    have hS'j : S' j = ∑ i ∈ Finset.range (gcdDeg bs), C ((S' j).coeff i) * X ^ i := by
      conv_lhs => rw [as_sum_range' (S' j) (gcdDeg bs) (hS'deg j)]
      exact Finset.sum_congr rfl fun i _ => (C_mul_X_pow_eq_monomial).symm
    conv_rhs => rw [hS'j]
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((S' j).coeff i) * X ^ i * B j) (gcdDeg bs)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, mul_assoc]
  have hvG0 : vG ≠ 0 := by
    rintro rfl
    rw [revPoly_zero] at hvG
    exact hG0 hvG.symm
  -- the reduced row echelon form `U`: the scaled pivot rows of the elimination `st`, then zeros
  have hcd : clearDenoms M = gcdTable bs := clearDenoms_gcdTableQ bs
  have hrows : (rationalElim M).rref.rows =
      (bareissElim (gcdTable bs)).pivotRows.map
        (scaledIntRow (bareissElim (gcdTable bs)).table (bareissElim (gcdTable bs)).pivotDet) ++
      List.replicate (M.numRows - (bareissElim (gcdTable bs)).pivotRows.length)
        (List.replicate M.numCols 0) := by
    rw [← hcd]
    rfl
  obtain ⟨hwf, hrref, -, hspan, -⟩ := rationalElim_spec M
  set U := (rationalElim M).rref with hU
  set st := bareissElim (gcdTable bs) with hst
  have hinv : BareissInv (gcdTable bs) (gcdTable bs).numCols st :=
    bareissElim_inv (gcdTable_wellFormed bs)
  have hUR : U.numRows = M.numRows := rfl
  have hUC : U.numCols = M.numCols := rfl
  have hMC : M.numCols = (gcdTable bs).numCols := rfl
  have hkR : st.pivotRows.length ≤ M.numRows := by
    have h1 := hwf.1
    rw [hrows] at h1
    simp only [List.length_append, List.length_map, List.length_replicate] at h1
    omega
  have hzero : ∀ i : Fin U.numRows, st.pivotRows.length ≤ (i : ℕ) → U.toMatrix i = 0 := by
    intro i hi
    funext j
    show (U.rows.getD i []).getD j 0 = 0
    have hiR : (i : ℕ) < M.numRows := i.isLt
    rw [hrows, List.getD_append_right _ _ _ _ (by simp only [List.length_map]; omega),
      List.getD_replicate _ (by simp only [List.length_map]; omega)]
    exact List.getD_replicate _ j.isLt
  have hpiv : ∀ (a : ℕ) (ha : a < st.pivotRows.length) (j : ℕ), j < M.numCols →
      U.entry a j = Rat.divInt (st.table.entry st.pivotRows[a] j) st.pivotDet := by
    intro a ha j hj
    have hal : a < (st.pivotRows.map (scaledIntRow st.table st.pivotDet)).length := by
      rw [List.length_map]
      exact ha
    show (U.rows.getD a []).getD j 0 = _
    rw [hrows, List.getD_append _ _ _ _ hal, List.getD_eq_getElem _ _ hal, List.getElem_map]
    exact List.getD_map_range _ 0 (by rw [hinv.dims.2]; exact hj)
  -- there is a pivot, as `G ≠ 0` lies in the row space
  have hvGU : vG ∈ Submodule.span ℚ (Set.range U.toMatrix) := by rw [hspan]; exact hvGV
  have hk0 : 0 < st.pivotRows.length := by
    by_contra hk0
    have hbot : Submodule.span ℚ (Set.range U.toMatrix) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      exact hzero i (by omega)
    rw [hbot] at hvGU
    exact hvG0 ((Submodule.mem_bot ℚ).1 hvGU)
  -- the last pivot row `iw = k − 1` of `U`; its pivot entry is `Δ / Δ = 1`
  have hka : st.pivotRows.length - 1 < st.pivotRows.length := by omega
  have hkU : st.pivotRows.length - 1 < U.numRows := by rw [hUR]; omega
  set iw : Fin U.numRows := ⟨st.pivotRows.length - 1, hkU⟩ with hiw
  have hlast : ∀ i, iw < i → U.toMatrix i = 0 := by
    intro i hi
    rw [Fin.lt_def] at hi
    exact hzero i (by change st.pivotRows.length - 1 < (i : ℕ) at hi; omega)
  have hcwlt : st.pivotCols[st.pivotRows.length - 1]'(hinv.len_eq ▸ hka) < M.numCols :=
    hinv.col_dim _ (List.getElem_mem _)
  have hΔ0 : (st.pivotDet : ℚ) ≠ 0 := by exact_mod_cast hinv.pivotDet_ne_zero
  have hw0 : U.toMatrix iw ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨_, hcwlt⟩
    change U.entry (st.pivotRows.length - 1)
      (st.pivotCols[st.pivotRows.length - 1]'(hinv.len_eq ▸ hka)) = 0 at h1
    rw [hpiv _ hka _ hcwlt, bareiss_pivot_entry hinv hka, Rat.divInt_eq_div, div_self hΔ0] at h1
    exact one_ne_zero h1
  -- the last pivot row has the least degree in the row space
  obtain ⟨cw, hcw⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 hw0
  have hdegw : (revPoly (U.toMatrix iw)).natDegree = U.numCols - 1 - (cw : ℕ) :=
    natDegree_revPoly_of_lead hcw.1 hcw.2
  obtain ⟨j, hjc, hj⟩ := rref_exists_le_of_mem_span hrref hlast hcw hvGU hvG0
  have hdegG : U.numCols - 1 - (j : ℕ) ≤ G.natDegree := by
    have h1 := le_natDegree_revPoly (N := U.numCols) hj
    rwa [show revPoly (N := U.numCols) vG = G from hvG] at h1
  have hwV : U.toMatrix iw ∈ V := by
    have h1 : U.toMatrix iw ∈ Submodule.span ℚ (Set.range U.toMatrix) :=
      Submodule.subset_span ⟨iw, rfl⟩
    rw [hspan] at h1
    exact h1
  have hGw : G ∣ revPoly (U.toMatrix iw) := hVdvd _ hwV
  have hw0' : revPoly (U.toMatrix iw) ≠ 0 := fun h0 =>
    hw0 (revPoly_injective (by rw [h0, revPoly_zero]))
  have hassoc : Associated G (revPoly (U.toMatrix iw)) := by
    refine associated_of_dvd_of_natDegree_le hGw hw0' ?_
    rw [hdegw]
    have : (j : ℕ) ≤ cw := hjc
    omega
  -- the output: the integer row of the last pivot, `Δ` times row `iw` of `U`, reversed
  have hp : st.pivotRows.getD (st.pivotRows.length - 1) 0 =
      st.pivotRows[st.pivotRows.length - 1] := List.getD_eq_getElem _ _ hka
  have hprow : st.pivotRows[st.pivotRows.length - 1] < st.table.rows.length := by
    rw [hinv.wellFormed.1, hinv.dims.1]
    exact hinv.row_lt _ (List.getElem_mem _)
  have hlen : (st.table.rows.getD st.pivotRows[st.pivotRows.length - 1] []).length =
      M.numCols := by
    rw [List.getD_eq_getElem _ _ hprow, hinv.wellFormed.2 _ (List.getElem_mem _), hinv.dims.2,
      hMC]
  have hmd : ∀ x : ℚ, (st.pivotDet : ℚ) * (x / st.pivotDet) = x := fun x => by
    field_simp
  have hout : (toPoly (gcdRow bs)).map φ = C (st.pivotDet : ℚ) * revPoly (U.toMatrix iw) := by
    ext n
    rw [coeff_map, coeff_C_mul, coeff_revPoly, coeff_toPoly]
    show φ (((st.table.rows.getD (st.pivotRows.getD (st.pivotRows.length - 1) 0) []).reverse).getD
      n 0) = _
    rw [hp]
    split_ifs with hn
    · rw [List.getD_reverse n (by rw [hlen]; exact hn), hlen, eq_intCast]
      change _ = (st.pivotDet : ℚ) * U.entry (st.pivotRows.length - 1) (U.numCols - 1 - n)
      rw [hpiv _ hka _ (by omega), Rat.divInt_eq_div, hmd]
      rfl
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, hlen]; omega), map_zero, mul_zero]
  have hCu : IsUnit (C (st.pivotDet : ℚ)) := isUnit_C.2 (Ne.isUnit hΔ0)
  refine ⟨fun h0 => ?_, fun d => ?_⟩
  · have h1 : (toPoly (gcdRow bs)).map φ = 0 := by rw [h0, Polynomial.map_zero]
    rw [hout] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact hΔ0 (C_eq_zero.1 h)
    · exact hw0' h
  · rw [hout, hCu.dvd_mul_left, ← hassoc.dvd_iff_dvd_right]
    constructor
    · intro hd b hb
      obtain ⟨j, hj⟩ := hBmem b hb
      rw [← hj]
      exact hd.trans (hGdvd j)
    · intro hd
      exact hGuniv d fun j => hd _ (List.getElem_mem _)

/-- **Specification of `gcdPrim`**: if some entry is nonzero, `gcdPrim bs` is primitive with
positive leading coefficient, divides every entry in `ℤ[X]`, and is divisible by every primitive
common divisor (Gauss's lemma). -/
theorem gcdPrim_spec {bs : List (List ℤ)} (hbs : ∃ b ∈ bs, toPoly b ≠ 0) :
    (toPoly (gcdPrim bs)).IsPrimitive ∧ 0 < lead (gcdPrim bs) ∧
      (∀ b ∈ bs, toPoly (gcdPrim bs) ∣ toPoly b) ∧
      (∀ d : ℤ[X], d.IsPrimitive → (∀ b ∈ bs, d ∣ toPoly b) → d ∣ toPoly (gcdPrim bs)) := by
  set φ := Int.castRingHom ℚ with hφ
  obtain ⟨hc0, hGiff⟩ := gcdRow_spec hbs
  set c := gcdRow bs with hc
  set G := (toPoly c).map φ with hG
  obtain ⟨hpp1, hpp2, hpp3⟩ := primPartZ_spec hc0
  have hP : toPoly (gcdPrim bs) = toPoly (primPartZ c) := by rw [gcdPrim, toPoly_trim]
  have hs0 : (primSign c : ℚ) ≠ 0 := by exact_mod_cast primSign_ne_zero hc0
  -- over `ℚ`, `P = s⁻¹ G`
  have hPq : (toPoly (gcdPrim bs)).map φ = C ((primSign c : ℚ))⁻¹ * G := by
    have h1 : G = C (primSign c : ℚ) * (toPoly (gcdPrim bs)).map φ := by
      rw [hG, hP, hpp1, Polynomial.map_mul, map_C, eq_intCast]
    rw [h1, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs0, C_1, one_mul]
  have hprim : (toPoly (gcdPrim bs)).IsPrimitive := by rw [hP]; exact hpp2
  refine ⟨hprim, by rw [gcdPrim, lead_trim]; exact hpp3, ?_, ?_⟩
  · intro b hb
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim, hPq,
      (isUnit_C.2 (Ne.isUnit (inv_ne_zero hs0))).mul_left_dvd]
    exact (hGiff G).1 dvd_rfl b hb
  · intro d hd hdb
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hd, hPq]
    refine dvd_mul_of_dvd_right ((hGiff _).2 fun b hb => ?_) _
    exact Polynomial.map_dvd _ (hdb b hb)

/-! ### Algorithm (3.1) -/

/-- **The test (2.15)/(2.17)** in integer form for the `j`-th vector of a family:
`F^m |b_j|^{2n} < Q` with `F = |f|²`, `Q = (p^k)^{2l}` (`cond_2_15_iff`); `false` for `j ≥ r`. -/
def test217 (F m n Q : ℕ) {r : ℕ} (b : Fin r → Fin r → ℤ) (j : ℕ) : Bool :=
  if hj : j < r then decide (F ^ m * vecNormSq (b ⟨j, hj⟩) ^ n < Q) else false

/-- The first `t` vectors of a family, as coefficient lists. -/
def firstRows {r : ℕ} (b : Fin r → Fin r → ℤ) (t : ℕ) : List (List ℤ) :=
  (List.range t).map fun j => if hj : j < r then List.ofFn (b ⟨j, hj⟩) else []

/-- **Algorithm (3.1)** ([LLL82, (3.1)]): reduce the basis of `L` (`latBasis`, with `q = p^k`,
`l = deg h`) by the integral reduction algorithm `LLL.lllInt` (algorithm (1.15)); if `b_1` fails
(2.15), return `none` ("`deg(h₀) > m`"); otherwise return `gcd(b_1, …, b_t)` (`gcdPrim`) with `t`
`1 +` the largest index satisfying (2.17). -/
def alg31 (p k : ℕ) (f h : List ℤ) (m : ℕ) : Option (List ℤ) :=
  let b := LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)
  let ok := test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h)) b
  if ok 0 then some (gcdPrim (firstRows b (lastIdx ok (m + 1)))) else none

/-! ### The `k` of (3.3) -/

/-- The square of the right-hand side of (3.3)'s inequality for `F = |f|²`:
`2^{(n−1)n} C(2(n−1), n−1)^n F^{2n−1}` (`cond_3_3_iff`). -/
def bound33 (n F : ℕ) : ℕ := 2 ^ ((n - 1) * n) * (2 * (n - 1)).choose (n - 1) ^ n * F ^ (2 * n - 1)

/-- Search for the first `k ≥ k₀` with `B < (p^k)^{2l}`, with fuel. -/
def leastKAux (p l B : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if B < (p ^ k) ^ (2 * l) then k else leastKAux p l B fuel (k + 1)

/-- **The `k` of (3.3)**: "the least positive integer `k` for which (2.14) holds with `m`
replaced by `n − 1`", in the integer form `B < (p^k)^{2l}` with `B = bound33 n |f|²`: the search
`k = 1, 2, …` with fuel `⌊log₂ B⌋ + 1`, which suffices (`leastK_spec`). -/
def leastK (p l B : ℕ) : ℕ := leastKAux p l B (Nat.log 2 B + 1) 1

theorem leastKAux_spec (p l B : ℕ) :
    ∀ fuel k : ℕ, k ≤ leastKAux p l B fuel k ∧ leastKAux p l B fuel k ≤ k + fuel ∧
      (∀ k', k ≤ k' → k' < leastKAux p l B fuel k → ¬ B < (p ^ k') ^ (2 * l)) ∧
      (B < (p ^ leastKAux p l B fuel k) ^ (2 * l) ∨ leastKAux p l B fuel k = k + fuel)
  | 0, k => by
    refine ⟨by simp [leastKAux], by simp [leastKAux], fun k' h1 h2 => ?_,
      Or.inr (by simp [leastKAux])⟩
    simp only [leastKAux] at h2
    omega
  | fuel + 1, k => by
    rw [leastKAux]
    by_cases hB : B < (p ^ k) ^ (2 * l)
    · rw [ite_eq_left hB]
      exact ⟨le_rfl, by omega, fun k' h1 h2 => absurd h2 (not_lt.2 h1), Or.inl hB⟩
    · rw [ite_eq_right hB]
      obtain ⟨h1, h2, h3, h4⟩ := leastKAux_spec p l B fuel (k + 1)
      refine ⟨by omega, by omega, fun k' hk1 hk2 => ?_, by omega⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1
      · exact hB
      · exact h3 k' hk1 hk2

/-- `2^k ≤ (p^k)^{2l}` for `p ≥ 2`, `l ≥ 1`. -/
theorem two_pow_le_pow_pow {p l : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l) (k : ℕ) :
    2 ^ k ≤ (p ^ k) ^ (2 * l) := by
  calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
    _ = (p ^ k) ^ 1 := (pow_one _).symm
    _ ≤ (p ^ k) ^ (2 * l) := Nat.pow_le_pow_right (pow_pos (by omega) k) (by omega)

/-- **The `k` of (3.3) is the least positive integer with `B < (p^k)^{2l}`**, and the fuel
`⌊log₂ B⌋ + 1` suffices: `k ≤ ⌊log₂ B⌋ + 1` (for `p ≥ 2`, `l ≥ 1`). -/
theorem leastK_spec {p l : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l) (B : ℕ) :
    1 ≤ leastK p l B ∧ B < (p ^ leastK p l B) ^ (2 * l) ∧
      (∀ k', 1 ≤ k' → k' < leastK p l B → ¬ B < (p ^ k') ^ (2 * l)) ∧
      leastK p l B ≤ Nat.log 2 B + 1 := by
  have hdef : leastK p l B = leastKAux p l B (Nat.log 2 B + 1) 1 := rfl
  rw [hdef]
  obtain ⟨h1, h2, h3, h4⟩ := leastKAux_spec p l B (Nat.log 2 B + 1) 1
  have hK : B < (p ^ (Nat.log 2 B + 1)) ^ (2 * l) :=
    (Nat.lt_pow_succ_log_self (by norm_num) B).trans_le (two_pow_le_pow_pow hp hl _)
  have hle : leastKAux p l B (Nat.log 2 B + 1) 1 ≤ Nat.log 2 B + 1 := by
    by_contra hlt
    exact h3 (Nat.log 2 B + 1) (by omega) (by omega) hK
  refine ⟨h1, ?_, h3, hle⟩
  rcases h4 with h4 | h4
  · exact h4
  · omega

/-- **(2.14) for every `m ≤ n − 1` from (3.3)'s inequality**: for `F ≥ 1` and `m ≤ n − 1`,
`2^{mn} C(2m, m)^n F^{m+n} ≤ bound33 n F`. -/
theorem cond214_le_bound33 {n m F : ℕ} (hm : m ≤ n - 1) (hF : 1 ≤ F) :
    2 ^ (m * n) * (2 * m).choose m ^ n * F ^ (m + n) ≤ bound33 n F := by
  unfold bound33
  have h1 : 2 ^ (m * n) ≤ 2 ^ ((n - 1) * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hm)
  have h2 : (2 * m).choose m ^ n ≤ (2 * (n - 1)).choose (n - 1) ^ n :=
    Nat.pow_le_pow_left (choose_two_mul_mono hm) n
  have h3 : F ^ (m + n) ≤ F ^ (2 * n - 1) := Nat.pow_le_pow_right hF (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-! ### The sequence of values of `m` in (3.3) -/

/-- **The values of `m` in (3.3)**: `[(n−1)/2^u], [(n−1)/2^{u−1}], …, [(n−1)/2], n − 1` with
`u = ⌊log₂ ⌊(n − 1)/l⌋⌋` (`mSeq_u_spec`). -/
def mSeq (n l : ℕ) : List ℕ :=
  (List.range (Nat.log 2 ((n - 1) / l) + 1)).reverse.map fun i => (n - 1) / 2 ^ i

/-- **`u` is the greatest integer with `l ≤ (n − 1)/2^u`** ([LLL82, (3.3)]): for `1 ≤ l ≤ n − 1`,
`u = ⌊log₂ ⌊(n − 1)/l⌋⌋` satisfies `l · 2^u ≤ n − 1 < l · 2^{u+1}`, and in real numbers
`l ≤ (n − 1)/2^{u'}` iff `u' ≤ u`. -/
theorem mSeq_u_spec {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n - 1) :
    l * 2 ^ (Nat.log 2 ((n - 1) / l)) ≤ n - 1 ∧ n - 1 < l * 2 ^ (Nat.log 2 ((n - 1) / l) + 1) ∧
      ∀ u' : ℕ, ((l : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2 ^ u' ↔ u' ≤ Nat.log 2 ((n - 1) / l)) := by
  set u := Nat.log 2 ((n - 1) / l) with hu
  have hq : (n - 1) / l ≠ 0 := by
    rw [Ne, Nat.div_eq_zero_iff]
    omega
  have h1 : 2 ^ u ≤ (n - 1) / l := Nat.pow_log_le_self 2 hq
  have h2 : (n - 1) / l < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1' : l * 2 ^ u ≤ n - 1 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).1 h1
  have h2' : n - 1 < l * 2 ^ (u + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).1 h2
  refine ⟨h1', h2', fun u' => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra hlt
    have h3 : l * 2 ^ (u + 1) ≤ l * 2 ^ u' :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : ((l * 2 ^ u' : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by push_cast; exact h
    have h5 : l * 2 ^ u' ≤ n - 1 := by exact_mod_cast h4
    omega
  · intro h
    have h3 : l * 2 ^ u' ≤ l * 2 ^ u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
    have : ((l * 2 ^ u' : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h3.trans h1'
    push_cast at this
    exact this

/-- Every `m` in the sequence satisfies `l ≤ m ≤ n − 1`, and `n − 1` is in the sequence. -/
theorem mSeq_spec {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n - 1) :
    (∀ m ∈ mSeq n l, l ≤ m ∧ m ≤ n - 1) ∧ n - 1 ∈ mSeq n l := by
  obtain ⟨h1, -, -⟩ := mSeq_u_spec hl hln
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_reverse, List.mem_range] at hi
    refine ⟨?_, Nat.div_le_self _ _⟩
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc l * 2 ^ i ≤ l * 2 ^ Nat.log 2 ((n - 1) / l) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ n - 1 := h1
  · exact List.mem_map.2 ⟨0, by simp, by simp⟩

/-! ### The Hensel cofactor -/

/-- The cofactor of `h` in `f` modulo `p`: `(f mod p) / (h mod p)` by long division in `𝔽ₚ[X]`,
lifted to `[0, p)`. -/
def henselCofactor (p : ℕ) (f h : List ℤ) : List ℤ :=
  ofZMod (divModMonic (toZMod p f) (toZMod p h)).1

/-- If `(h mod p)` is monic and divides `(f mod p)`, then `f ≡ h · henselCofactor p f h (mod p)`,
the hypothesis of `henselLift`. -/
theorem henselCofactor_spec {p : ℕ} [Fact p.Prime] {f h : List ℤ}
    (hm : (toPoly (toZMod p h)).Monic) (hd : toPoly (toZMod p h) ∣ toPoly (toZMod p f)) :
    C (p : ℤ) ∣ toPoly f - toPoly h * toPoly (henselCofactor p f h) := by
  rw [hensel_C_dvd_iff_map_eq_zero, Polynomial.map_sub, Polynomial.map_mul, henselCofactor,
    map_toPoly_ofZMod, toPoly_divModMonic_fst hm, ← toPoly_toZMod, ← toPoly_toZMod]
  rw [sub_eq_zero]
  have := modByMonic_add_div (toPoly (toZMod p f)) (toPoly (toZMod p h))
  rw [(modByMonic_eq_zero_iff_dvd hm).2 hd, zero_add] at this
  exact this.symm

/-- The lift to `[0, p)` of a monic polynomial over `ZMod p` is monic over `ℤ`. -/
theorem monic_toPoly_ofZMod {p : ℕ} [Fact p.Prime] {l : List (ZMod p)} (hm : (toPoly l).Monic) :
    (toPoly (ofZMod l)).Monic := by
  have hcoeff : ∀ i, (toPoly (ofZMod l)).coeff i = (((toPoly l).coeff i).val : ℤ) := by
    intro i
    rw [coeff_toPoly, coeff_toPoly, ofZMod,
      getD_map_of_eq (fun a : ZMod p => (a.val : ℤ)) (a := 0) (by simp)]
  have hle : (toPoly (ofZMod l)).natDegree ≤ (toPoly l).natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi)]
    simp
  have hlc : (toPoly (ofZMod l)).coeff (toPoly l).natDegree = 1 := by
    rw [hcoeff, ← leadingCoeff, hm.leadingCoeff]
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one]
    rfl
  have hdeg : (toPoly (ofZMod l)).natDegree = (toPoly l).natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hlc]; exact one_ne_zero)
  rw [Monic, leadingCoeff, hdeg, hlc]

/-! ### Algorithm (3.3) -/

/-- **Algorithm (3.3)** ([LLL82, (3.3)]): the irreducible factor `h₀` of `f` with
`(h mod p) ∣ (h₀ mod p)`. If `l = n`, `h₀ = f`; otherwise `k = leastK` for (3.3)'s inequality,
Hensel lifting of `h` to precision `p^k`, and algorithm (3.1) for `m` in `mSeq n l` until the first
success, `f` if there is none. -/
def alg33 (p : ℕ) [Fact p.Prime] (f h : List ℤ) : List ℤ :=
  if deg h = deg f then f
  else
    let k := leastK p (deg h) (bound33 (deg f) (listNormSq f))
    let H := (henselLift p f h (henselCofactor p f h) k).1
    ((mSeq (deg f) (deg h)).findSome? fun m => alg31 p k f H m).getD f

/-! ### Algorithm (3.5) -/

/-- Divisibility by a monic polynomial: the remainder is zero. -/
def dvdMonicTest {R : Type*} [CommRing R] [DecidableEq R] (q a : List R) : Bool :=
  (modMonic a q).isEmpty

theorem dvdMonicTest_iff {R : Type*} [CommRing R] [DecidableEq R] [Nontrivial R] {q : List R}
    (hq : (toPoly q).Monic) (a : List R) : dvdMonicTest q a = true ↔ toPoly q ∣ toPoly a := by
  rw [dvdMonicTest, List.isEmpty_iff, modMonic, trim_eq_nil_iff, toPoly_divModMonic_snd hq,
    modByMonic_eq_zero_iff_dvd hq]

/-- **One pass of the third step of (3.5)** on the state `(factors of f₁, f₂, the irreducible
factors of (f₂ mod p))`: if `deg f₂ = 0` nothing changes; otherwise, with `(h mod p)` the first
modular factor and `h` its lift to `[0, p)`, `h₀ = alg33 p f₂ h` is added to the factors,
`f₂` becomes `f₂/h₀`, and the modular factors dividing `(h₀ mod p)` are deleted. -/
def step35 (p : ℕ) [Fact p.Prime] (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    List (List ℤ) × List ℤ × List (List (ZMod p)) :=
  if deg s.2.1 = 0 then s
  else
    match s.2.2 with
    | [] => s
    | hb :: _ =>
      (alg33 p s.2.1 (ofZMod hb) :: s.1, divExactZ s.2.1 (alg33 p s.2.1 (ofZMod hb)),
        s.2.2.filter fun q => !dvdMonicTest q (toZMod p (alg33 p s.2.1 (ofZMod hb))))

/-- **Steps 2–3 of (3.5)** for `f` with `R(f, f′) ≠ 0`: `p` the smallest prime not dividing
`R(f, f′)`, Berlekamp's factorization of `(f mod p)`, and `deg f` passes of `step35` from
`([], f, berlekamp p (f mod p))`; returns the factors found. -/
def factorSqf (f : List ℤ) : List (List ℤ) :=
  if hp : primeTest (smallPrime (discrResAbs f)) = true then
    haveI : Fact (smallPrime (discrResAbs f)).Prime := ⟨(primeTest_iff _).1 hp⟩
    ((step35 (smallPrime (discrResAbs f)))^[deg f]
      ([], f, berlekamp (smallPrime (discrResAbs f)) (toZMod (smallPrime (discrResAbs f)) f))).1
  else []

/-- Divisibility test in `ℤ[X]`: exact division and multiplication back. -/
def dvdZTest (q g : List ℤ) : Bool := (trim (sub g (mul (divExactZ g q) q))).isEmpty

theorem dvdZTest_iff {q : List ℤ} (hq : toPoly q ≠ 0) (g : List ℤ) :
    dvdZTest q g = true ↔ toPoly q ∣ toPoly g := by
  rw [dvdZTest, List.isEmpty_iff, trim_eq_nil_iff, toPoly_sub, toPoly_mul, sub_eq_zero]
  constructor
  · intro h
    exact ⟨_, by rw [h, mul_comm]⟩
  · intro h
    exact divExactZ_spec hq h

/-- Divide `g` by `q` as long as possible (at most `fuel` times), collecting the copies of `q`. -/
def trialDivOne (q : List ℤ) : ℕ → List ℤ → List (List ℤ) × List ℤ
  | 0, g => ([], g)
  | fuel + 1, g =>
    if dvdZTest q g then
      let r := trialDivOne q fuel (divExactZ g q)
      (q :: r.1, r.2)
    else ([], g)

/-- **The trial divisions of (3.5)**: `g` is divided by each `q ∈ F` as long as possible (fuel:
the degree of the current cofactor). Returns the factors collected and the final cofactor. -/
def trialDiv (F : List (List ℤ)) (g : List ℤ) : List (List ℤ) × List ℤ :=
  F.foldl (fun acc q => let r := trialDivOne q (deg acc.2) acc.2; (acc.1 ++ r.1, r.2)) ([], g)

/-- **Algorithm (3.5)** ([LLL82, (3.5)]): if `R(f, f′) ≠ 0`, `factorSqf f`; otherwise factor
`f₀ = f / gcd(f, f′)` by `factorSqf` and complete the factorization of `f = f₀ g` by trial
divisions of `g`. -/
def factor35 (f : List ℤ) : List (List ℤ) :=
  if discrResAbs f = 0 then
    factorSqf (sqfDecomp f).1 ++ (trialDiv (factorSqf (sqfDecomp f).1) (sqfDecomp f).2).1
  else factorSqf f

/-! ### Trial divisions -/

/-- **`trialDivOne`**: `g = q^e · g′` exactly; the collected factors are copies of `q`; and if
`q` has positive degree, `g ≠ 0` and the fuel is at least `deg g`, then `q ∤ g′`. -/
theorem trialDivOne_spec {q : List ℤ} (hq : 0 < (toPoly q).natDegree) :
    ∀ (fuel : ℕ) (g : List ℤ),
      toPoly g = ((trialDivOne q fuel g).1.map toPoly).prod * toPoly (trialDivOne q fuel g).2 ∧
      (∀ x ∈ (trialDivOne q fuel g).1, x = q) ∧
      (toPoly g ≠ 0 → (toPoly g).natDegree ≤ fuel → ¬ toPoly q ∣ toPoly (trialDivOne q fuel g).2)
  | 0, g => by
    refine ⟨by simp [trialDivOne], by simp [trialDivOne], fun hg hdeg hdvd => ?_⟩
    simp only [trialDivOne] at hdvd
    have := natDegree_le_of_dvd hdvd hg
    omega
  | fuel + 1, g => by
    have hq0 : toPoly q ≠ 0 := ne_zero_of_natDegree_gt hq
    by_cases hd : dvdZTest q g = true
    · have hdiv := (dvdZTest_iff hq0 g).1 hd
      have hge := divExactZ_spec hq0 hdiv
      obtain ⟨h1, h2, h3⟩ := trialDivOne_spec hq fuel (divExactZ g q)
      simp only [trialDivOne, hd, ↓reduceIte, List.map_cons, List.prod_cons, List.mem_cons]
      refine ⟨by rw [mul_assoc, ← h1, hge, mul_comm], fun x hx => hx.elim id (h2 x), ?_⟩
      intro hg hdeg
      apply h3
      · intro h0
        rw [h0, zero_mul] at hge
        exact hg hge
      · have h4 : (toPoly g).natDegree =
            (toPoly (divExactZ g q)).natDegree + (toPoly q).natDegree := by
          rw [hge, natDegree_mul (fun h0 => hg (by rw [hge, h0, zero_mul])) hq0]
        omega
    · have hd' : dvdZTest q g = false := by simpa using hd
      simp only [trialDivOne, hd', Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, by simp, fun _ _ hdvd => hd ((dvdZTest_iff hq0 g).2 hdvd)⟩

/-- **`trialDiv`**: `g = (∏ collected) · g′`, every collected factor belongs to `F`, and no
`q ∈ F` of positive degree divides the final cofactor `g′` (for `g ≠ 0`). -/
theorem trialDiv_spec {F : List (List ℤ)} (hF : ∀ q ∈ F, 0 < (toPoly q).natDegree) (g : List ℤ) :
    toPoly g = ((trialDiv F g).1.map toPoly).prod * toPoly (trialDiv F g).2 ∧
      (∀ x ∈ (trialDiv F g).1, x ∈ F) ∧
      (toPoly g ≠ 0 → ∀ q ∈ F, ¬ toPoly q ∣ toPoly (trialDiv F g).2) := by
  -- the invariant along the fold, over a suffix `G` of `F`
  have key : ∀ (G : List (List ℤ)), (∀ q ∈ G, q ∈ F) → ∀ acc : List (List ℤ) × List ℤ,
      toPoly g = (acc.1.map toPoly).prod * toPoly acc.2 → (∀ x ∈ acc.1, x ∈ F) →
      (toPoly g ≠ 0 → ∀ q ∈ F, q ∉ G → ¬ toPoly q ∣ toPoly acc.2) →
      let r := G.foldl (fun acc q => let r := trialDivOne q (deg acc.2) acc.2;
        (acc.1 ++ r.1, r.2)) acc
      toPoly g = (r.1.map toPoly).prod * toPoly r.2 ∧ (∀ x ∈ r.1, x ∈ F) ∧
        (toPoly g ≠ 0 → ∀ q ∈ F, ¬ toPoly q ∣ toPoly r.2) := by
    intro G
    induction G with
    | nil =>
      intro _ acc h1 h2 h3
      exact ⟨h1, h2, fun hg q hq => h3 hg q hq (List.not_mem_nil)⟩
    | cons q G ih =>
      intro hGF acc h1 h2 h3
      rw [List.foldl_cons]
      have hqF : q ∈ F := hGF q (List.mem_cons_self)
      obtain ⟨t1, t2, t3⟩ := trialDivOne_spec (hF q hqF) (deg acc.2) acc.2
      refine ih (fun x hx => hGF x (List.mem_cons_of_mem _ hx)) _ ?_ ?_ ?_
      · rw [List.map_append, List.prod_append, mul_assoc, ← t1]
        exact h1
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [t2 x hx]
          exact hqF
      · intro hg q' hq' hq'G
        have hacc0 : toPoly acc.2 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at h1
          exact hg h1
        by_cases hqq : q' = q
        · subst hqq
          exact t3 hacc0 (by rw [deg_eq])
        · have hnot : q' ∉ q :: G := by
            simp only [List.mem_cons, not_or]
            exact ⟨hqq, hq'G⟩
          intro hdvd
          apply h3 hg q' hq' hnot
          exact hdvd.trans ⟨_, by rw [t1, mul_comm]⟩
  have := key F (fun q hq => hq) ([], g) (by simp) (by simp)
    (fun _ q hq hnot => absurd hq hnot)
  exact this

/-! ### Irreducible factors of `gcd(f, f′)` divide `f / gcd(f, f′)` -/

/-- **[LLL82, (3.5)]: "each irreducible factor of `g` in `ℤ[X]` divides `f₀`"**, for `f = f₀ g`
with `g ∣ f′`, `f ≠ 0`. Over `ℚ`: if an irreducible `R` of positive degree divides `g` but not
`f₀`, let `R^e` be the exact power of `R` dividing `f = R^e U`; then `R^e ∣ g ∣ f′ =
e R^{e−1} R′ U + R^e U′`, so `R ∣ e R′ U`, hence `R ∣ R′`, impossible as `0 ≠ deg R′ < deg R`. -/
theorem irreducible_dvd_of_dvd_derivative {f f₀ g r : ℤ[X]} (hf : f ≠ 0) (hfg : f = f₀ * g)
    (hg' : g ∣ derivative f) (hr : Irreducible r) (hrdeg : 0 < r.natDegree) (hrg : r ∣ g) :
    r ∣ f₀ := by
  classical
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have hrprim : r.IsPrimitive := hr.isPrimitive hrdeg.ne'
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hrprim]
  by_contra hnot
  set R := r.map φ with hR
  set F := f.map φ with hF
  have hRirr : Irreducible R := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hrprim).1 hr
  have hRprime : Prime R := hRirr.prime
  have hRdeg : 0 < R.natDegree := by rw [hR, natDegree_map_eq_of_injective hinj]; exact hrdeg
  have hF0 : F ≠ 0 := fun h0 => hf ((Polynomial.map_eq_zero_iff hinj).1 h0)
  -- the exact power of `R` in `F`
  have hex : ∃ e, ¬ R ^ (e + 1) ∣ F := by
    refine ⟨F.natDegree, fun hd => ?_⟩
    have := natDegree_le_of_dvd hd hF0
    rw [natDegree_pow] at this
    nlinarith
  set e := Nat.find hex with he
  have he1 : ¬ R ^ (e + 1) ∣ F := Nat.find_spec hex
  have hRg : R ∣ g.map φ := Polynomial.map_dvd φ hrg
  have hgF : g.map φ ∣ F := by rw [hF, hfg, Polynomial.map_mul]; exact dvd_mul_left _ _
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, zero_add, pow_one] at he1
    exact he1 (hRg.trans hgF)
  have heF : R ^ e ∣ F := by
    obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he0
    have := Nat.find_min hex (show e' < e by omega)
    rw [he'] at *
    simpa using this
  -- `R^e ∣ g`, hence `R^e ∣ F′`
  have heg : R ^ e ∣ g.map φ := by
    have h1 : R ^ e ∣ f₀.map φ * g.map φ := by rw [← Polynomial.map_mul, ← hfg]; exact heF
    exact hRprime.pow_dvd_of_dvd_mul_left e hnot h1
  have heF' : R ^ e ∣ derivative F := by
    rw [hF, derivative_map]
    exact heg.trans (Polynomial.map_dvd φ hg')
  obtain ⟨U, hU⟩ := heF
  have hRU : ¬ R ∣ U := by
    rintro ⟨V, rfl⟩
    exact he1 ⟨V, by rw [hU, pow_succ, mul_assoc]⟩
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he0
  -- differentiate `F = R^e U`
  have hder : derivative F = R ^ e' * (C (e : ℚ) * derivative R * U + R * derivative U) := by
    rw [hU, derivative_mul, derivative_pow, he', Nat.succ_sub_one, pow_succ]
    push_cast
    ring
  have h2 : R ^ e' * R ∣ R ^ e' * (C (e : ℚ) * derivative R * U) := by
    have h3 : R ^ e' * R ∣ R ^ e' * (C (e : ℚ) * derivative R * U + R * derivative U) := by
      rw [← hder, ← pow_succ, show e' + 1 = e by omega]
      exact heF'
    have h4 : R ^ e' * R ∣ R ^ e' * (R * derivative U) := ⟨derivative U, by ring⟩
    have := dvd_sub h3 h4
    rwa [mul_add, add_sub_cancel_right] at this
  have hRe' : R ^ e' ≠ 0 := pow_ne_zero _ hRprime.ne_zero
  have h5 : R ∣ C (e : ℚ) * derivative R * U := (mul_dvd_mul_iff_left hRe').1 h2
  rcases hRprime.dvd_or_dvd h5 with h6 | h6
  · rcases hRprime.dvd_or_dvd h6 with h7 | h7
    · have hu : IsUnit (C (e : ℚ)) := isUnit_C.2 (Ne.isUnit (by exact_mod_cast he0))
      exact hRprime.not_isUnit (isUnit_of_dvd_unit h7 hu)
    · have hd0 : derivative R ≠ 0 := by
        intro h0
        rw [derivative_eq_zero] at h0
        omega
      have := natDegree_le_of_dvd h7 hd0
      have := natDegree_derivative_lt (p := R) (by omega)
      omega
  · exact hRU h6

end ShortestVectorLIP.Factoring
