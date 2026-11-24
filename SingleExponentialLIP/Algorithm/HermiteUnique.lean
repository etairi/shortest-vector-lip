import SingleExponentialLIP.Algorithm.Hermite
import SingleExponentialLIP.Algorithm.Lattices
import SingleExponentialLIP.Cost.Heights

/-!
# Uniqueness of the Hermite normal form and canonical integral bases (Lemmas 1 and 20)

The proof of Lemma 20 of the paper (*Heights between lattice calls*) bounds the heights of the
lattice bases along a block by recomputing them from the original input columns: "Recompute
projections of the original input columns from this basis and compute a lattice basis for their
integer span by Lemma 1. Each basis […] has height `D^{O(1)} (H + 1)` independently of `i`." The
Level-F code computes these bases step by step instead (`docs/LEVELF_API.md`, "Canonical data").
Wherever both compute a basis of the same lattice, they compute the same basis, hence with the same
heights, because the basis computed by `spanBasis` from a Hermite normal form oracle depends only
on the lattice spanned by its input. This module proves that, from the uniqueness of the row-style
Hermite normal form (`IsHermite`), and derives height bounds for `spanBasis` in terms of any
generating list of the same lattice. (That the two computations produce the same lattices is a
separate fact, not treated here.)

* **Leading terms.** In a combination `c ᵥ* H` of the rows of a matrix in Hermite normal form, if
  the coefficients before `l₀` vanish, the entries before the pivot column `piv l₀` vanish and the
  entry there is `c l₀ · H l₀ (piv l₀)` (`IsHermiteAt.vecMul_apply_of_lt`,
  `IsHermiteAt.vecMul_apply_pivot`). So the first nonzero entry of a nonzero lattice vector is at
  the pivot column of its first nonzero coefficient, and a combination vanishing before `piv i` has
  no coefficient before `i` (`IsHermiteAt.coeff_eq_zero_of_lt`).
* **Uniqueness of the Hermite normal form.** Let `H`, `H'` be in Hermite normal form with the same
  row lattice. Their pivot columns are the leading columns of the nonzero lattice vectors, so they
  agree (`IsHermiteAt.mem_range_of_mem_span`, `IsHermiteAt.piv_eq_of_span_eq`). Writing row `i` of
  `H'` as `c ᵥ* H`, the coefficients before `i` vanish and the pivot of `H'` is `c i > 0` times that
  of `H` (`IsHermiteAt.coeff_of_mem_span`); comparing both directions, the pivots are equal and
  `c i = 1`. If row `i` of `H'` differed from that of `H`, the first nonzero coefficient of
  `c - eᵢ` would sit at some `l₀ > i`, and the two rows `i` would differ by `(c - eᵢ) l₀` times the
  pivot `H l₀ (piv l₀)` in the pivot column of `l₀`, where both entries are reduced into
  `[0, H l₀ (piv l₀))` — impossible (`IsHermiteAt.row_eq_of_mem_span`). Hence
  `IsHermite.eq_of_span_eq`; with possibly different numbers of rows, the numbers agree (the rows
  are bases of the same free `ℤ`-module, `IsHermite.card_eq_of_span_eq`) and so do the lists of rows
  (`IsHermite.ofFn_eq_of_span_eq`). In the form `H₁ = V₁ B`, `H₂ = V₂ B` with `V₁`, `V₂`
  unimodular: `isHermite_unique` (and `isHermite_unique_mult`: `V₁ = V₂` for independent rows of
  `B`); for `H = V B`, `H' = V' B'` with `B`, `B'` of the same row lattice:
  `IsHermite.eq_of_eq_mul_of_span_eq`.
* **The oracle's output depends only on the row lattice** (`HNFOracle.run_eq_of_isHermite`,
  `HNFOracle.run_eq_run`, `HNFOracle.run_eq_of_span_eq`, `HNFOracle.ofFn_run_eq_of_span_eq`).
* **Canonicity of `spanBasis`.** For `A = intRows B`, the rows of `O.run [A | I]` before the rank,
  restricted to the `A`-columns, are in Hermite normal form (`HNFOracle.isHermite_hermiteRows`) and
  span the row lattice of `A` (`span_hermiteRows`), so they are the Hermite normal form of that
  lattice (`HNFOracle.ofFn_hermiteRows_eq_run`). Multiplying a Hermite normal form by a positive
  integer keeps it in Hermite normal form (`IsHermite.mul_left`). If `R`, `R'` are in Hermite normal
  form and `R / d`, `R' / d'` span the same lattice `L`, then `d' R` and `d R'` are Hermite normal
  forms of the same integer lattice `d d' L`, hence equal, and dividing by `d d'` gives
  `R / d = R' / d'` (`ofFn_divCast_eq_of_span_eq`). No minimal denominator is needed. With
  `H = O.toHermiteOracle`: if `span ℤ B = span ℤ B'`, then `spanBasis H B = spanBasis H B'`
  (`spanBasis_eq_of_span_eq`); consequences `spanBasis_spanBasis` and, for a linearly independent
  real family `b`, `spanBasis_eq_of_latticeOf_eq` (the basis depends only on the realized lattice).
  Bases of projections and sections are `spanBasis` of derived lists, so they equal the
  `spanBasis` of any list generating the same realized lattice
  (`projBasis_eq_spanBasis_of_latticeOf_eq`, `sectionBasis_eq_spanBasis_of_latticeOf_eq`; under the
  Level-F conventions of `Algorithm/Lattices.lean`).
* **Heights from any generating list.** The entries of `spanBasis O.toHermiteOracle B` have height
  at most `3 m'² (H' + 1)` for every list `B'` with the same `ℤ`-span, of at most `m'` entries
  (`B'.length · n ≤ m'`) of height at most `H'` (`ht_spanBasis_le_poly_of_span_eq`; dimension form
  `ht_spanBasis_le_of_span_eq`; realized-lattice form `ht_spanBasis_le_poly_of_latticeOf_eq`; for
  projection and section bases `ht_projBasis_le_poly_of_latticeOf_eq`,
  `ht_sectionBasis_le_poly_of_latticeOf_eq`). This is Lemma 1's `m^{O(1)} (H + 1)` for the smallest
  available generating list, which is what Lemma 20's recomputation uses. (An entry `x j` exists
  only if `m' ≥ 1`, as in the proof of `ht_spanBasis_le_poly`, and then `3 m'² ≤ 3 m'³` has the
  form `c m'^c` with `c = 3`.)

## Main results

* `SingleExponentialLIP.Algorithm.IsHermite.eq_of_span_eq`, `IsHermite.card_eq_of_span_eq`,
  `IsHermite.ofFn_eq_of_span_eq`, `IsHermite.eq_of_eq_mul_of_span_eq`, `isHermite_unique`,
  `isHermite_unique_mult`: uniqueness of the Hermite normal form.
* `SingleExponentialLIP.Algorithm.HNFOracle.run_eq_of_span_eq`, `HNFOracle.ofFn_run_eq_of_span_eq`:
  the row lattice determines the oracle's output.
* `SingleExponentialLIP.Algorithm.HNFOracle.isHermite_hermiteRows`,
  `HNFOracle.ofFn_hermiteRows_eq_run`, `ofFn_divCast_eq_of_span_eq`, `spanBasis_eq_of_span_eq`,
  `spanBasis_eq_of_latticeOf_eq`, `projBasis_eq_spanBasis_of_latticeOf_eq`,
  `sectionBasis_eq_spanBasis_of_latticeOf_eq`: canonicity of `spanBasis` and of the bases built
  on it.
* `SingleExponentialLIP.ht_spanBasis_le_of_span_eq`, `ht_spanBasis_le_poly_of_span_eq`,
  `ht_spanBasis_le_poly_of_latticeOf_eq`, `ht_projBasis_le_poly_of_latticeOf_eq`,
  `ht_sectionBasis_le_poly_of_latticeOf_eq`: heights from any generating list.
-/

namespace SingleExponentialLIP.Algorithm

open Matrix Submodule

/-! ### Leading terms of combinations of echelon rows -/

section Leading

variable {k N : ℕ} {H : Matrix (Fin k) (Fin N) ℤ} {piv : Fin k → Fin N}

/-- The entries of a combination of rows. -/
private theorem vecMul_apply_sum (c : Fin k → ℤ) (H : Matrix (Fin k) (Fin N) ℤ) (j : Fin N) :
    (c ᵥ* H) j = ∑ l, c l * H l j :=
  rfl

/-- **Leading term**, zeros: if the coefficients before `l₀` vanish, the combination `c ᵥ* H` of
the rows of a Hermite normal form vanishes before the pivot column of row `l₀`. -/
theorem IsHermiteAt.vecMul_apply_of_lt (hH : IsHermiteAt H piv) {c : Fin k → ℤ} {l₀ : Fin k}
    (hc : ∀ l < l₀, c l = 0) {j : Fin N} (hj : j < piv l₀) : (c ᵥ* H) j = 0 := by
  rw [vecMul_apply_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l l₀ with hl | hl
  · rw [hc l hl, zero_mul]
  · rw [hH.eq_zero l j (hj.trans_le (hH.strictMono.monotone hl)), mul_zero]

/-- **Leading term**, value: if the coefficients before `l₀` vanish, the combination `c ᵥ* H` of
the rows of a Hermite normal form has entry `c l₀ · H l₀ (piv l₀)` at the pivot column of
row `l₀`. -/
theorem IsHermiteAt.vecMul_apply_pivot (hH : IsHermiteAt H piv) {c : Fin k → ℤ} {l₀ : Fin k}
    (hc : ∀ l < l₀, c l = 0) : (c ᵥ* H) (piv l₀) = c l₀ * H l₀ (piv l₀) := by
  rw [vecMul_apply_sum, Finset.sum_eq_single l₀]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hl | hl
    · rw [hc l hl, zero_mul]
    · rw [hH.eq_zero l (piv l₀) (hH.strictMono hl), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ l₀) h

/-- If a combination `c ᵥ* H` of the rows of a Hermite normal form vanishes before the pivot column
of row `i`, its coefficients before `i` vanish. -/
theorem IsHermiteAt.coeff_eq_zero_of_lt (hH : IsHermiteAt H piv) {c : Fin k → ℤ} {i : Fin k}
    (hv : ∀ j < piv i, (c ᵥ* H) j = 0) : ∀ l < i, c l = 0 := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro hl
    have h₁ := hH.vecMul_apply_pivot (c := c) (l₀ := l) fun l' hl' => ih l' hl' (hl'.trans hl)
    rw [hv _ (hH.strictMono hl)] at h₁
    exact (mul_eq_zero.1 h₁.symm).resolve_right (hH.pos l).ne'

/-- A nonzero coefficient vector has a first nonzero coefficient. -/
private theorem exists_first_ne_zero {c : Fin k → ℤ} (hc : c ≠ 0) :
    ∃ l₀, c l₀ ≠ 0 ∧ ∀ l < l₀, c l = 0 := by
  classical
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hc
  have hne : (Finset.univ.filter fun l => c l ≠ 0).Nonempty :=
    ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun l' hl' => ?_⟩
  by_contra h
  exact absurd (Finset.min'_le _ l' (Finset.mem_filter.2 ⟨Finset.mem_univ l', h⟩)) (not_le.2 hl')

/-- The rows of a Hermite normal form are linearly independent. -/
theorem IsHermiteAt.linearIndependent (hH : IsHermiteAt H piv) : LinearIndependent ℤ H.row :=
  linearIndependent_of_echelon H piv hH.strictMono hH.eq_zero fun i => (hH.pos i).ne'

/-- The members of the row lattice of `H` are the combinations `c ᵥ* H`. -/
theorem exists_vecMul_eq_of_mem_span_row {v : Fin N → ℤ} (hv : v ∈ span ℤ (Set.range H.row)) :
    ∃ c : Fin k → ℤ, v = c ᵥ* H := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hv
  exact ⟨c, hc.symm.trans (Matrix.vecMul_eq_sum c H).symm⟩

end Leading

/-! ### Uniqueness of the Hermite normal form -/

section Uniqueness

variable {k k' N : ℕ}

/-- **Pivot columns.** If the rows of a Hermite normal form `H'` lie in the row lattice of a Hermite
normal form `H`, every pivot column of `H'` is a pivot column of `H`: the first nonzero entry of
row `i` of `H'` is at its pivot column, and also at the pivot column of the first nonzero
coefficient of row `i` in the rows of `H`. -/
theorem IsHermiteAt.mem_range_of_mem_span {H : Matrix (Fin k) (Fin N) ℤ} {piv : Fin k → Fin N}
    {H' : Matrix (Fin k') (Fin N) ℤ} {piv' : Fin k' → Fin N} (hH : IsHermiteAt H piv)
    (hH' : IsHermiteAt H' piv') (h : ∀ i, H' i ∈ span ℤ (Set.range H.row)) (i : Fin k') :
    piv' i ∈ Set.range piv := by
  obtain ⟨c, hc⟩ := exists_vecMul_eq_of_mem_span_row (h i)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h₀ := hH'.pos i
    rw [hc, Matrix.zero_vecMul, Pi.zero_apply] at h₀
    exact lt_irrefl 0 h₀
  obtain ⟨l₀, hl₀, hmin⟩ := exists_first_ne_zero hc0
  refine ⟨l₀, ?_⟩
  have h₂ : H' i (piv l₀) ≠ 0 := by
    rw [hc, hH.vecMul_apply_pivot hmin]
    exact mul_ne_zero hl₀ (hH.pos l₀).ne'
  rcases lt_trichotomy (piv l₀) (piv' i) with hlt | heq | hgt
  · exact absurd (hH'.eq_zero i _ hlt) h₂
  · exact heq
  · have h₁ : H' i (piv' i) = 0 := by
      rw [hc]
      exact hH.vecMul_apply_of_lt hmin hgt
    exact absurd h₁ (hH'.pos i).ne'

/-- **Pivot columns are determined by the row lattice.** Two Hermite normal forms with the same row
lattice have the same pivot columns. -/
theorem IsHermiteAt.piv_eq_of_span_eq {H H' : Matrix (Fin k) (Fin N) ℤ}
    {piv piv' : Fin k → Fin N} (hH : IsHermiteAt H piv) (hH' : IsHermiteAt H' piv')
    (h : span ℤ (Set.range H.row) = span ℤ (Set.range H'.row)) : piv = piv' := by
  have h₁ : ∀ i, H' i ∈ span ℤ (Set.range H.row) := fun i => by
    rw [h]
    exact subset_span ⟨i, rfl⟩
  have h₂ : ∀ i, H i ∈ span ℤ (Set.range H'.row) := fun i => by
    rw [← h]
    exact subset_span ⟨i, rfl⟩
  refine (hH.strictMono.range_inj_of_wellFoundedLT hH'.strictMono).1
    (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨i, rfl⟩
    exact hH'.mem_range_of_mem_span hH h₂ i
  · rintro _ ⟨i, rfl⟩
    exact hH.mem_range_of_mem_span hH' h₁ i

/-- **Coefficients of a row.** For Hermite normal forms `H`, `H'` with the same pivot columns, if
row `i` of `H'` is the combination `c ᵥ* H`, then the coefficients before `i` vanish, the pivot of
`H'` in row `i` is `c i` times that of `H`, and `c i > 0`. -/
theorem IsHermiteAt.coeff_of_mem_span {H H' : Matrix (Fin k) (Fin N) ℤ} {piv : Fin k → Fin N}
    (hH : IsHermiteAt H piv) (hH' : IsHermiteAt H' piv) {i : Fin k} {c : Fin k → ℤ}
    (hc : H' i = c ᵥ* H) : (∀ l < i, c l = 0) ∧ H' i (piv i) = c i * H i (piv i) ∧ 0 < c i := by
  have hlow : ∀ l < i, c l = 0 :=
    hH.coeff_eq_zero_of_lt fun j hj => by
      rw [← hc]
      exact hH'.eq_zero i j hj
  have hpiv : H' i (piv i) = c i * H i (piv i) := by
    rw [hc]
    exact hH.vecMul_apply_pivot hlow
  refine ⟨hlow, hpiv, ?_⟩
  have h₁ := hH'.pos i
  have h₂ := hH.pos i
  rw [hpiv] at h₁
  by_contra hn
  have h₃ : c i ≤ 0 := not_lt.1 hn
  nlinarith

/-- **Rows.** For Hermite normal forms `H`, `H'` with the same pivot columns and the same pivots, if
the rows of `H'` lie in the row lattice of `H`, the rows agree. -/
theorem IsHermiteAt.row_eq_of_mem_span {H H' : Matrix (Fin k) (Fin N) ℤ} {piv : Fin k → Fin N}
    (hH : IsHermiteAt H piv) (hH' : IsHermiteAt H' piv) (hd : ∀ i, H' i (piv i) = H i (piv i))
    (h : ∀ i, H' i ∈ span ℤ (Set.range H.row)) (i : Fin k) : H' i = H i := by
  classical
  obtain ⟨c, hc⟩ := exists_vecMul_eq_of_mem_span_row (h i)
  obtain ⟨hlow, hpiv, -⟩ := hH.coeff_of_mem_span hH' hc
  have hci : c i = 1 := by
    have h₁ := hd i
    rw [hpiv] at h₁
    exact Int.eq_one_of_mul_eq_self_left (hH.pos i).ne' h₁
  obtain ⟨e, he⟩ : ∃ e : Fin k → ℤ, e = c - Pi.single i 1 := ⟨_, rfl⟩
  have hsi : Pi.single i 1 ᵥ* H = H i := Matrix.single_one_vecMul i H
  have hev : e ᵥ* H = H' i - H i := by
    rw [he, Matrix.sub_vecMul, hsi, ← hc]
  have helow : ∀ l ≤ i, e l = 0 := by
    intro l hl
    rw [he, Pi.sub_apply]
    rcases hl.lt_or_eq with hl | rfl
    · rw [hlow l hl, Pi.single_eq_of_ne hl.ne, sub_zero]
    · rw [Pi.single_eq_same, hci, sub_self]
  by_contra hne
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_vecMul] at hev
    exact hne (sub_eq_zero.1 hev.symm)
  obtain ⟨l₀, hl₀, hmin⟩ := exists_first_ne_zero he0
  have hil : i < l₀ := lt_of_not_ge fun hle => hl₀ (helow l₀ hle)
  have hval : H' i (piv l₀) - H i (piv l₀) = e l₀ * H l₀ (piv l₀) := by
    rw [← hH.vecMul_apply_pivot hmin, hev, Pi.sub_apply]
  obtain ⟨h₁, h₂⟩ := hH.reduced l₀ i hil
  obtain ⟨h₃, h₄⟩ := hH'.reduced l₀ i hil
  rw [hd l₀] at h₄
  have hdpos := hH.pos l₀
  rcases lt_or_gt_of_ne hl₀ with hneg | hpos
  · have h₅ : e l₀ ≤ -1 := by omega
    have h₆ := mul_le_mul_of_nonneg_right h₅ hdpos.le
    linarith
  · have h₅ : 1 ≤ e l₀ := by omega
    have h₆ := mul_le_mul_of_nonneg_right h₅ hdpos.le
    linarith

/-- **Uniqueness of the Hermite normal form.** Two matrices in Hermite normal form with the same
row lattice are equal. -/
theorem IsHermite.eq_of_span_eq {H H' : Matrix (Fin k) (Fin N) ℤ} (hH : IsHermite H)
    (hH' : IsHermite H') (h : span ℤ (Set.range H.row) = span ℤ (Set.range H'.row)) :
    H = H' := by
  obtain ⟨piv, hp⟩ := isHermite_iff_exists_isHermiteAt.1 hH
  obtain ⟨piv', hp'⟩ := isHermite_iff_exists_isHermiteAt.1 hH'
  obtain rfl := hp.piv_eq_of_span_eq hp' h
  have h₁ : ∀ i, H' i ∈ span ℤ (Set.range H.row) := fun i => by
    rw [h]
    exact subset_span ⟨i, rfl⟩
  have h₂ : ∀ i, H i ∈ span ℤ (Set.range H'.row) := fun i => by
    rw [← h]
    exact subset_span ⟨i, rfl⟩
  have hd : ∀ i, H' i (piv i) = H i (piv i) := fun i => by
    obtain ⟨c, hc⟩ := exists_vecMul_eq_of_mem_span_row (h₁ i)
    obtain ⟨c', hc'⟩ := exists_vecMul_eq_of_mem_span_row (h₂ i)
    obtain ⟨-, e₁, p₁⟩ := hp.coeff_of_mem_span hp' hc
    obtain ⟨-, e₂, p₂⟩ := hp'.coeff_of_mem_span hp hc'
    have q₁ : 1 ≤ c i := by omega
    have q₂ : 1 ≤ c' i := by omega
    have r₁ := mul_le_mul_of_nonneg_right q₁ (hp.pos i).le
    have r₂ := mul_le_mul_of_nonneg_right q₂ (hp'.pos i).le
    rw [one_mul] at r₁ r₂
    linarith
  exact Matrix.ext fun i j => congrFun (hp.row_eq_of_mem_span hp' hd h₁ i).symm j

/-- **The number of rows of a Hermite normal form** is the rank of its row lattice: two Hermite
normal forms with the same row lattice have the same number of rows. -/
theorem IsHermite.card_eq_of_span_eq {H : Matrix (Fin k) (Fin N) ℤ}
    {H' : Matrix (Fin k') (Fin N) ℤ} (hH : IsHermite H) (hH' : IsHermite H')
    (h : span ℤ (Set.range H.row) = span ℤ (Set.range H'.row)) : k = k' := by
  obtain ⟨piv, hp⟩ := isHermite_iff_exists_isHermiteAt.1 hH
  obtain ⟨piv', hp'⟩ := isHermite_iff_exists_isHermiteAt.1 hH'
  have h₁ := finrank_span_eq_card hp.linearIndependent
  rw [h, finrank_span_eq_card hp'.linearIndependent] at h₁
  simp only [Fintype.card_fin] at h₁
  exact h₁.symm

/-- **Uniqueness of the Hermite normal form**, for possibly different numbers of rows: two matrices
in Hermite normal form with the same row lattice have the same list of rows. -/
theorem IsHermite.ofFn_eq_of_span_eq {H : Matrix (Fin k) (Fin N) ℤ}
    {H' : Matrix (Fin k') (Fin N) ℤ} (hH : IsHermite H) (hH' : IsHermite H')
    (h : span ℤ (Set.range H.row) = span ℤ (Set.range H'.row)) :
    List.ofFn H.row = List.ofFn H'.row := by
  obtain rfl := hH.card_eq_of_span_eq hH' h
  rw [hH.eq_of_span_eq hH' h]

/-- **The row lattice determines the Hermite normal form**: if `H = V B` and `H' = V' B'` are in
Hermite normal form, with `V`, `V'` unimodular and `B`, `B'` spanning the same row lattice, then
`H = H'`. -/
theorem IsHermite.eq_of_eq_mul_of_span_eq {B B' H H' : Matrix (Fin k) (Fin N) ℤ}
    {V V' : Matrix (Fin k) (Fin k) ℤ} (hV : IsUnit V) (hV' : IsUnit V') (hH : H = V * B)
    (hH' : H' = V' * B') (hHerm : IsHermite H) (hHerm' : IsHermite H')
    (h : span ℤ (Set.range B.row) = span ℤ (Set.range B'.row)) : H = H' := by
  refine hHerm.eq_of_span_eq hHerm' ?_
  rw [hH, hH', span_range_mul_of_isUnit hV, span_range_mul_of_isUnit hV', h]

/-- **Uniqueness of the Hermite normal form**, multiplier form: if `H₁ = V₁ B` and `H₂ = V₂ B` are
in Hermite normal form with `V₁`, `V₂` unimodular, then `H₁ = H₂`. -/
theorem IsHermite.eq_of_eq_mul {B H₁ H₂ : Matrix (Fin k) (Fin N) ℤ}
    {V₁ V₂ : Matrix (Fin k) (Fin k) ℤ} (hV₁ : IsUnit V₁) (hV₂ : IsUnit V₂) (h₁ : H₁ = V₁ * B)
    (h₂ : H₂ = V₂ * B) (hH₁ : IsHermite H₁) (hH₂ : IsHermite H₂) : H₁ = H₂ :=
  IsHermite.eq_of_eq_mul_of_span_eq hV₁ hV₂ h₁ h₂ hH₁ hH₂ rfl

/-- **Uniqueness of the Hermite normal form** (the form used for Lemma 1): for `B` with linearly
independent rows, if `H₁ = V₁ B` and `H₂ = V₂ B` are in Hermite normal form with `V₁`, `V₂`
unimodular, then `H₁ = H₂`. (The independence of the rows of `B` is not needed, see
`IsHermite.eq_of_eq_mul`; it holds automatically when `H₁ = V₁ B` is in Hermite normal form.) -/
theorem isHermite_unique {B H₁ H₂ : Matrix (Fin k) (Fin N) ℤ} {V₁ V₂ : Matrix (Fin k) (Fin k) ℤ}
    (_hB : LinearIndependent ℤ B) (hV₁ : IsUnit V₁) (hV₂ : IsUnit V₂) (h₁ : H₁ = V₁ * B)
    (h₂ : H₂ = V₂ * B) (hH₁ : IsHermite H₁) (hH₂ : IsHermite H₂) : H₁ = H₂ :=
  IsHermite.eq_of_eq_mul hV₁ hV₂ h₁ h₂ hH₁ hH₂

/-- **Uniqueness of the transformation**: under the hypotheses of `isHermite_unique`, `V₁ = V₂`. -/
theorem isHermite_unique_mult {B H₁ H₂ : Matrix (Fin k) (Fin N) ℤ}
    {V₁ V₂ : Matrix (Fin k) (Fin k) ℤ} (hB : LinearIndependent ℤ B) (hV₁ : IsUnit V₁)
    (hV₂ : IsUnit V₂) (h₁ : H₁ = V₁ * B) (h₂ : H₂ = V₂ * B) (hH₁ : IsHermite H₁)
    (hH₂ : IsHermite H₂) : V₁ = V₂ :=
  eq_of_mul_eq_mul_of_linearIndependent hB
    (h₁.symm.trans ((isHermite_unique hB hV₁ hV₂ h₁ h₂ hH₁ hH₂).trans h₂))

end Uniqueness

/-! ### The oracle's normal form depends only on the row lattice -/

namespace HNFOracle

variable (O : HNFOracle) {k k' N : ℕ}

/-- The oracle's normal form has the row lattice of its input. -/
theorem span_run {B : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B) :
    span ℤ (Set.range (O.run B).row) = span ℤ (Set.range B.row) := by
  obtain ⟨-, V, hV, hRV⟩ := O.spec B hB
  rw [hRV, span_range_mul_of_isUnit hV]

/-- **The oracle returns the Hermite normal form**: for `B` with linearly independent rows,
`O.run B` is the unique matrix in Hermite normal form with the row lattice of `B`. -/
theorem run_eq_of_isHermite {B H : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B)
    (hH : IsHermite H) (h : span ℤ (Set.range H.row) = span ℤ (Set.range B.row)) :
    O.run B = H :=
  (O.spec B hB).1.eq_of_span_eq hH (by rw [O.span_run hB, h])

/-- Two oracles return the same normal form. -/
theorem run_eq_run (O' : HNFOracle) {B : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B) :
    O.run B = O'.run B :=
  O.run_eq_of_isHermite hB (O'.spec B hB).1 (O'.span_run hB)

/-- **The row lattice determines the normal form**: matrices with linearly independent rows and the
same row lattice have the same normal form. -/
theorem run_eq_of_span_eq {B B' : Matrix (Fin k) (Fin N) ℤ} (hB : LinearIndependent ℤ B)
    (hB' : LinearIndependent ℤ B') (h : span ℤ (Set.range B.row) = span ℤ (Set.range B'.row)) :
    O.run B = O.run B' :=
  (O.spec B hB).1.eq_of_span_eq (O.spec B' hB').1 (by rw [O.span_run hB, O.span_run hB', h])

/-- **The row lattice determines the normal form**, for possibly different numbers of rows: the
lists of rows of the normal forms agree (in particular, so do the numbers of rows). -/
theorem ofFn_run_eq_of_span_eq {B : Matrix (Fin k) (Fin N) ℤ} {B' : Matrix (Fin k') (Fin N) ℤ}
    (hB : LinearIndependent ℤ B) (hB' : LinearIndependent ℤ B')
    (h : span ℤ (Set.range B.row) = span ℤ (Set.range B'.row)) :
    List.ofFn (O.run B).row = List.ofFn (O.run B').row :=
  (O.spec B hB).1.ofFn_eq_of_span_eq (O.spec B' hB').1 (by rw [O.span_run hB, O.span_run hB', h])

/-- **The top rows of `HNF([A | I])`**: the rows of `O.run [A | I]` before the rank, restricted to
the `A`-columns (the Hermite rows of `O.toHermiteOracle`), are in Hermite normal form. With
`span_hermiteRows`, they are the Hermite normal form of the row lattice of `A`. -/
theorem isHermite_hermiteRows {m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ) :
    IsHermite (hermiteRows O.toHermiteOracle A) := by
  obtain ⟨⟨piv, hT⟩, -⟩ := O.spec_augmentId A
  have hr : (O.toHermiteOracle.run A).2 ≤ k := O.toHermiteOracle.rank_le A
  have hlt : ∀ i : Fin (O.toHermiteOracle.run A).2, (piv (Fin.castLE hr i) : ℕ) < m :=
    fun i => (O.lt_hermiteRank_iff hT _).1 i.isLt
  obtain ⟨p, hp⟩ : ∃ p : Fin (O.toHermiteOracle.run A).2 → Fin m,
      ∀ i, (p i : ℕ) = piv (Fin.castLE hr i) :=
    ⟨fun i => ⟨piv (Fin.castLE hr i), hlt i⟩, fun i => rfl⟩
  have hent : ∀ (i : Fin (O.toHermiteOracle.run A).2) (j : Fin m),
      hermiteRows O.toHermiteOracle A i j =
        O.run (augmentId A) (Fin.castLE hr i) (Fin.castAdd k j) :=
    fun i j => O.hermiteMult_mul_apply A _ j
  have hcast : ∀ i, Fin.castAdd k (p i) = piv (Fin.castLE hr i) := fun i => Fin.ext (hp i)
  refine ⟨p, fun i i' hii' => ?_, fun i j hj => ?_, fun i => ?_, fun i l hli => ?_⟩
  · rw [Fin.lt_def, hp, hp]
    exact Fin.lt_def.1 (hT.strictMono (Fin.lt_def.2 (Fin.lt_def.1 hii')))
  · rw [hent]
    refine hT.eq_zero _ _ (Fin.lt_def.2 ?_)
    rw [Fin.val_castAdd, ← hp i]
    exact Fin.lt_def.1 hj
  · rw [hent, hcast]
    exact hT.pos _
  · rw [hent, hent, hcast]
    exact hT.reduced _ _ (Fin.lt_def.2 (Fin.lt_def.1 hli))

/-- **The top rows of `HNF([A | I])` are the Hermite normal form of the row lattice of `A`** (with
the zero rows removed): they are the rows of `O.run A'` for any `A'` with linearly independent rows
spanning the row lattice of `A`. -/
theorem ofFn_hermiteRows_eq_run {m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    {A' : Matrix (Fin k') (Fin m) ℤ} (hA' : LinearIndependent ℤ A')
    (h : span ℤ (Set.range A'.row) = span ℤ (Set.range A.row)) :
    List.ofFn (hermiteRows O.toHermiteOracle A) = List.ofFn (O.run A').row :=
  (O.isHermite_hermiteRows A).ofFn_eq_of_span_eq (O.spec A' hA').1
    ((span_hermiteRows O.toHermiteOracle A).trans (h.symm.trans (O.span_run hA').symm))

end HNFOracle

/-! ### Canonicity of `spanBasis` -/

section Canonical

variable {n : ℕ}

/-- Multiplying a Hermite normal form by a positive integer gives a Hermite normal form. -/
theorem IsHermite.mul_left {k N : ℕ} {H : Matrix (Fin k) (Fin N) ℤ} (hH : IsHermite H) {c : ℤ}
    (hc : 0 < c) : IsHermite (Matrix.of fun i j => c * H i j) := by
  obtain ⟨piv, h₁, h₂, h₃, h₄⟩ := hH
  refine ⟨piv, h₁, fun i j hj => ?_, fun i => ?_, fun i l hli => ?_⟩
  · show c * H i j = 0
    rw [h₂ i j hj, mul_zero]
  · show 0 < c * H i (piv i)
    exact mul_pos hc (h₃ i)
  · show 0 ≤ c * H l (piv i) ∧ c * H l (piv i) < c * H i (piv i)
    exact ⟨mul_nonneg hc.le (h₄ i l hli).1, mul_lt_mul_of_pos_left (h₄ i l hli).2 hc⟩

/-- Dividing `c · R` by `c d` is dividing `R` by `d`. -/
private theorem divCast_mul_comp {r : ℕ} (R : Fin r → Fin n → ℤ) {c : ℕ} (hc : 0 < c) (d : ℕ) :
    divCast (c * d) ∘ (Matrix.of fun i j => (c : ℤ) * R i j).row = divCast d ∘ R := by
  funext i j
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  show (((c : ℤ) * R i j : ℤ) : ℚ) / ((c * d : ℕ) : ℚ) = (R i j : ℚ) / (d : ℚ)
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_left _ _ hc']

/-- **Canonical rational bases.** If `R`, `R'` are in Hermite normal form and `R / d`, `R' / d'`
(`d`, `d' > 0`) span the same lattice, then `R / d = R' / d'` (as lists of rows): `d' R` and `d R'`
are Hermite normal forms of the same integer lattice, hence equal. -/
theorem ofFn_divCast_eq_of_span_eq {r r' : ℕ} {R : Fin r → Fin n → ℤ} {R' : Fin r' → Fin n → ℤ}
    (hR : IsHermite R) (hR' : IsHermite R') {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d')
    (h : span ℤ (Set.range (divCast d ∘ R)) = span ℤ (Set.range (divCast d' ∘ R'))) :
    List.ofFn (divCast d ∘ R) = List.ofFn (divCast d' ∘ R') := by
  have e₁ := divCast_mul_comp R hd' d
  have e₂ := divCast_mul_comp R' hd d'
  rw [Nat.mul_comm d d'] at e₂
  have hspan : span ℤ (Set.range (Matrix.of fun i j => (d' : ℤ) * R i j).row) =
      span ℤ (Set.range (Matrix.of fun i j => (d : ℤ) * R' i j).row) := by
    refine map_injective_of_injective (divCast_injective (Nat.mul_pos hd' hd)) ?_
    rw [map_span, map_span, ← Set.range_comp, ← Set.range_comp, e₁, e₂, h]
  have hlist := (hR.mul_left (c := (d' : ℤ)) (by exact_mod_cast hd')).ofFn_eq_of_span_eq
    (hR'.mul_left (c := (d : ℤ)) (by exact_mod_cast hd)) hspan
  rw [← e₁, ← e₂, ← List.map_ofFn, ← List.map_ofFn, hlist]

/-- The Hermite rows of `intRows B`, divided by `commonDen B`, span the integer span of `B`. -/
theorem span_range_divCast_hermiteRows (H : HermiteOracle) (B : List (Vec n)) :
    span ℤ (Set.range (divCast (commonDen B) ∘ hermiteRows H (intRows B))) =
      span ℤ {x | x ∈ B} := by
  rw [← setOf_mem_ofFn, ← spanBasis_eq, span_spanBasis]

variable (O : HNFOracle)

/-- **Canonicity of `spanBasis`** (the "canonical data" rule for Lemma 20): with the Hermite oracle
`O.toHermiteOracle`, the integral basis computed by `spanBasis` depends only on the `ℤ`-span of the
generating list, not on the list nor on its common denominator. -/
theorem spanBasis_eq_of_span_eq {B B' : List (Vec n)}
    (h : span ℤ {x | x ∈ B} = span ℤ {x | x ∈ B'}) :
    spanBasis O.toHermiteOracle B = spanBasis O.toHermiteOracle B' := by
  rw [spanBasis_eq, spanBasis_eq]
  refine ofFn_divCast_eq_of_span_eq (O.isHermite_hermiteRows _) (O.isHermite_hermiteRows _)
    (commonDen_pos B) (commonDen_pos B') ?_
  rw [span_range_divCast_hermiteRows, span_range_divCast_hermiteRows, h]

/-- `spanBasis` is idempotent: recomputing the basis from a computed basis returns it. -/
theorem spanBasis_spanBasis (B : List (Vec n)) :
    spanBasis O.toHermiteOracle (spanBasis O.toHermiteOracle B) = spanBasis O.toHermiteOracle B :=
  spanBasis_eq_of_span_eq O (span_spanBasis _ B)

/-- **Canonicity of `spanBasis`, realized form**: for a linearly independent real family `b`, the
basis depends only on the realized lattice `latticeOf b B`. -/
theorem spanBasis_eq_of_latticeOf_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : Fin n → E} (hli : LinearIndependent ℝ b) {B B' : List (Vec n)}
    (h : latticeOf b B = latticeOf b B') :
    spanBasis O.toHermiteOracle B = spanBasis O.toHermiteOracle B' := by
  refine spanBasis_eq_of_span_eq O ?_
  rw [latticeOf_eq_map, latticeOf_eq_map] at h
  have hinj : Function.Injective (realizeHom b) := by
    rw [coe_realizeHom]
    exact realize_injective hli
  exact toAddSubgroup_injective (AddSubgroup.map_injective hinj h)

end Canonical

/-! ### Canonicity of projection and section bases -/

section Realized

open scoped RealInnerProductSpace

variable (O : HNFOracle) {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E}
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}

/-- **Canonicity of `projBasis`** (projections `π_{W⊥} ℤB`, Lemma 1): the computed basis is the
`spanBasis` of any list `B'` generating the projected lattice, for instance the projections of the
original input columns, as in Lemma 20's recomputation. -/
theorem projBasis_eq_spanBasis_of_latticeOf_eq (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b)
    {B W B' : List (Vec n)}
    (h : projAway (span ℝ (realize b '' {x | x ∈ W})) (latticeOf b B) = latticeOf b B') :
    projBasis O.toHermiteOracle G B W = spanBasis O.toHermiteOracle B' := by
  have h₁ := latticeOf_projBasis O.toHermiteOracle hQ hb hbQ B W
  rw [projBasis] at h₁ ⊢
  rw [latticeOf_spanBasis] at h₁
  exact spanBasis_eq_of_latticeOf_eq O hli (h₁.trans h)

/-- **Canonicity of `sectionBasis`** (sections `ℤB ∩ ⟨W⟩`, Lemma 1): the computed basis is the
`spanBasis` of any list `B'` generating the section. -/
theorem sectionBasis_eq_spanBasis_of_latticeOf_eq (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b)
    {B W B' : List (Vec n)}
    (h : cutLattice (latticeOf b B) (span ℝ (realize b '' {x | x ∈ W})) = latticeOf b B') :
    sectionBasis O.toHermiteOracle G B W = spanBasis O.toHermiteOracle B' := by
  have h₁ := latticeOf_sectionBasis O.toHermiteOracle hQ hb hbQ hli B W
  rw [sectionBasis] at h₁ ⊢
  rw [latticeOf_spanBasis] at h₁
  exact spanBasis_eq_of_latticeOf_eq O hli (h₁.trans h)

end Realized

end SingleExponentialLIP.Algorithm

/-! ### Heights of `spanBasis` from any generating list -/

namespace SingleExponentialLIP

open Algorithm Submodule

variable (O : HNFOracle) {n : ℕ}

/-- **Integral basis heights from any generating list** (Lemma 1 with Lemma 20's recomputation):
if `B'` spans the same lattice as `B` and has `k' = B'.length` vectors with entries of height at
most `H'`, every entry of `spanBasis O.toHermiteOracle B` has height at most
`k'² + k' (k' n + 1) H' + 2`, whatever the length and the heights of `B`. -/
theorem ht_spanBasis_le_of_span_eq {B B' : List (Vec n)} {H' : ℕ}
    (h : span ℤ {x | x ∈ B} = span ℤ {x | x ∈ B'}) (hB' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H')
    {x : Vec n} (hx : x ∈ spanBasis O.toHermiteOracle B) (j : Fin n) :
    ht (x j) ≤ B'.length * B'.length + B'.length * ((B'.length * n + 1) * H') + 2 := by
  rw [spanBasis_eq_of_span_eq O h] at hx
  exact ht_spanBasis_le O hB' hx j

/-- **Integral basis heights from any generating list, Lemma 1 form**: if `B'` spans the same
lattice as `B` and has at most `m'` entries (`B'.length · n ≤ m'`), each of height at most `H'`,
every entry of `spanBasis O.toHermiteOracle B` has height at most `3 m'² (H' + 1)`, whatever the
length and the heights of `B`. -/
theorem ht_spanBasis_le_poly_of_span_eq {B B' : List (Vec n)} {m' H' : ℕ}
    (h : span ℤ {x | x ∈ B} = span ℤ {x | x ∈ B'}) (hm : B'.length * n ≤ m')
    (hB' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {x : Vec n} (hx : x ∈ spanBasis O.toHermiteOracle B)
    (j : Fin n) : ht (x j) ≤ 3 * m' ^ 2 * (H' + 1) := by
  rw [spanBasis_eq_of_span_eq O h] at hx
  exact ht_spanBasis_le_poly O hm hB' hx j

/-- **Integral basis heights from any generating list, realized form**: for a linearly independent
real family `b`, if `latticeOf b B = latticeOf b B'` and `B'` has at most `m'` entries of height at
most `H'`, every entry of `spanBasis O.toHermiteOracle B` has height at most `3 m'² (H' + 1)`. -/
theorem ht_spanBasis_le_poly_of_latticeOf_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} (hli : LinearIndependent ℝ b) {B B' : List (Vec n)}
    {m' H' : ℕ} (h : latticeOf b B = latticeOf b B') (hm : B'.length * n ≤ m')
    (hB' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {x : Vec n} (hx : x ∈ spanBasis O.toHermiteOracle B)
    (j : Fin n) : ht (x j) ≤ 3 * m' ^ 2 * (H' + 1) := by
  rw [spanBasis_eq_of_latticeOf_eq O hli h] at hx
  exact ht_spanBasis_le_poly O hm hB' hx j

section Realized

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

/-- **Projection basis heights from any generating list**: if `B'` generates the projected lattice
`π_{W⊥} ℤB` (in the realization `b`) and has at most `m'` entries of height at most `H'`, every
entry of `projBasis O.toHermiteOracle G B W` has height at most `3 m'² (H' + 1)`, whatever the
heights of `B`, `W` and `G`. -/
theorem ht_projBasis_le_poly_of_latticeOf_eq (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b)
    {B W B' : List (Vec n)} {m' H' : ℕ}
    (h : projAway (span ℝ (realize b '' {x | x ∈ W})) (latticeOf b B) = latticeOf b B')
    (hm : B'.length * n ≤ m') (hB' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {x : Vec n}
    (hx : x ∈ projBasis O.toHermiteOracle G B W) (j : Fin n) :
    ht (x j) ≤ 3 * m' ^ 2 * (H' + 1) := by
  rw [projBasis_eq_spanBasis_of_latticeOf_eq O hQ hb hbQ hli h] at hx
  exact ht_spanBasis_le_poly O hm hB' hx j

/-- **Section basis heights from any generating list**: if `B'` generates the section `ℤB ∩ ⟨W⟩`
(in the realization `b`) and has at most `m'` entries of height at most `H'`, every entry of
`sectionBasis O.toHermiteOracle G B W` has height at most `3 m'² (H' + 1)`. -/
theorem ht_sectionBasis_le_poly_of_latticeOf_eq (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hli : LinearIndependent ℝ b)
    {B W B' : List (Vec n)} {m' H' : ℕ}
    (h : cutLattice (latticeOf b B) (span ℝ (realize b '' {x | x ∈ W})) = latticeOf b B')
    (hm : B'.length * n ≤ m') (hB' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {x : Vec n}
    (hx : x ∈ sectionBasis O.toHermiteOracle G B W) (j : Fin n) :
    ht (x j) ≤ 3 * m' ^ 2 * (H' + 1) := by
  rw [sectionBasis_eq_spanBasis_of_latticeOf_eq O hQ hb hbQ hli h] at hx
  exact ht_spanBasis_le_poly O hm hB' hx j

end Realized

end SingleExponentialLIP
