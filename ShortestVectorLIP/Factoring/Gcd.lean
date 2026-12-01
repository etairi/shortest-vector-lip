import ShortestVectorLIP.Factoring.PolyList
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-!
# The gcd of integer polynomials by fraction-free elimination

The factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, §3] computes greatest common
divisors in `ℤ[X]` twice: `h₀ = gcd(b_1, …, b_t)` in algorithm (3.1), and, in the first step of
(3.5), `g = gcd(f, f′)` when `R(f, f′) = 0` ("`f` and `f′` have a greatest common divisor `g` in
`ℤ[X]` of positive degree … put `f₀ = f/g`"; `sqfDecomp` in `Resultant.lean`). This file computes
both by fraction-free linear algebra.

**Deviation (the gcd).** LLL82 compute such gcds "by repeated application of the subresultant
algorithm described in [7, Sect. 4.6.1]". `gcdPrim` instead uses fraction-free linear algebra.
With `m = max(1, max_j deg b_j)` (`gcdDeg`), let `V` be the `ℚ`-row space of the integer matrix
`gcdTable` with rows `X^i b_j` (`0 ≤ i < m`) and `2m` columns ordered from degree `2m − 1` down to
`0`. Every element of `V` is a multiple of the gcd `g`, and `g ∈ V`: `g = ∑ s_j b_j` with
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

## Main definitions

* `gcdDeg`, `gcdEntry`, `gcdTable`: the integer matrix with rows `X^i b_j`.
* `gcdRow`: the row of the last pivot of `bareissElim (gcdTable bs)`, read in ascending order of
  degrees; `gcdPrim`: its primitive part, trimmed.

## Main results

* `gcdRow_spec`: the gcd row is a gcd over `ℚ` (if some entry is nonzero).
* `gcdPrim_spec`: `gcdPrim bs` is primitive with positive leading coefficient, divides every entry
  in `ℤ[X]`, and is divisible by every primitive common divisor.
* `rref_exists_le_of_mem_span`, `exists_small_bezout`: the two facts behind the method.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
* [7] D. E. Knuth, *The Art of Computer Programming*, Vol. 2, *Seminumerical Algorithms*
  (cited by [LLL82] for the subresultant algorithm).
-/

namespace ShortestVectorLIP.Factoring

open Polynomial Cslib.LinearAlgebra

/-! ### The gcd matrix and the gcd row -/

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

end ShortestVectorLIP.Factoring
