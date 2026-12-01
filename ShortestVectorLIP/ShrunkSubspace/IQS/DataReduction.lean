import Mathlib
import ShortestVectorLIP.ShrunkSubspace.IQS.Minors

/-!
# Data reduction and rank over a rational function field ([IQS18] Lemma 2.1, [IQS17] Lemma 5.3, Prop. 4.8)

**Data reduction** ([IQS18] Lemma 2.1 = [IQS17] Lemma 5.3; both papers attribute the method to [dGIR96, Lemma 2.2]).
If `A' = Σᵢ a'ᵢ Bᵢ` has rank at least `r` and `S` is a set of more than `r` scalars, the coefficients can be replaced
one at a time by elements of `S` without the rank dropping below `r`: for the first coefficient, the determinant of a
fixed nonzero `r × r` minor of `x B₁ + a'₂ B₂ + … + a'_ℓ B_ℓ` is a polynomial in `x` of degree at most `r`, nonzero
because it is nonzero at `x = a'₁`, so it has a non-root `a₁ ∈ S`.

* `exists_mem_le_rank_sum_update_smul`: one replacement step.
* `dataReduce`: the algorithm, computable and polymorphic in the codes `α` of the coefficients. It processes the
  coordinates `0, …, p − 1` in order and replaces coordinate `i` by the first `s ∈ S` (in list order) for which the
  caller's test accepts the new coefficient vector. The field of the rank statement may be noncomputable (e.g. a
  field of rational functions); only the test has to be computable.
* `dataReduce_spec`: if the test decides `r ≤ rank (Σᵢ interp (cᵢ) • Bᵢ)` (only for the vectors whose coordinates lie
  in `S` or agree with the input), `r < #(interp '' S)` and the input has rank at least `r`, then every output
  coordinate lies in `S` and the output still has rank at least `r`. `dataReduceRun_snd_le`: at most `p * S.length`
  tests.
* `exists_mem_finset_le_rank_sum_smul`: the mathematical statement over any field `K`, with `S ⊆ K`.
* `exists_mem_finset_le_rank_sum_smul_of_map`, `dataReduce_spec_of_map`: the form in which the papers state it,
  `Bᵢ` defined over a subfield `F` (the image of `F` under a ring homomorphism `F → K`) and `S ⊆ F`: the result is the
  image of the `F`-matrix `Σᵢ sᵢ Bᵢ`, whose rank over `F` is the same. [IQS17] Lemma 5.4 (Algorithm 1, lines 5 and 8)
  applies the method once to matrices `Bᵢ ⊗ Cⱼ` over the extension field itself (the general statement) and once to
  matrices `Bᵢ ⊗ Eⱼₖ` defined over `F` (the subfield form).

**Rank over a rational function field by specialization** ([IQS17] Prop. 4.8). For a matrix `P` over `F[X₁, …, X_k]`
with entries of total degree at most `D`, and any field `L` into which `F[X₁, …, X_k]` embeds (e.g. its fraction field):

* `rank_map_eval_le_rank_map`: no specialization `Xⱼ ↦ xⱼ ∈ F` has larger rank than `P` over `L`;
* `exists_mem_le_rank_map_eval`: if `r ≤ rank_L P` and `r * D < #S`, some point of the grid `S^k` keeps rank at least
  `r` (a nonzero `r × r` minor is a nonzero polynomial of total degree at most `r * D`, and by the combinatorial
  Nullstellensatz it does not vanish on the whole grid);
* `exists_mem_rank_map_eval_eq`, `isGreatest_rank_map_eval`: if `min (#rows) (#cols) * D < #S`, the rank over `L` is the
  maximum of the ranks of the specializations at the points of `S^k`.

The papers clear the denominators of a matrix with rational-function entries first; `rank_smul_of_ne_zero` says that
this does not change the rank, and the statements here are about the resulting polynomial matrix, so `D` bounds the
total degrees of its entries after clearing denominators (in [IQS17] Prop. 4.8, `D` bounds the degrees of the
numerators and denominators before clearing).

**Grid algorithm.** `gridPoints S k` lists `S^k` (`mem_gridPoints`, `length_gridPoints`); `gridTest` asks whether some
grid point passes a test and `gridMaxRank` takes the maximum of a rank function over the grid. `gridTest_eq_true_iff`
and `gridMaxRank_eq`: under the cardinality hypotheses above they decide `r ≤ rank_L P`, resp. compute `rank_L P`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix

section DataReductionMath

variable {K : Type*} [Field K] {k l : Type*} [Fintype k] [Fintype l] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype k] [Fintype l] in
/-- Changing one coefficient of a linear combination: `Σⱼ (update c i s)ⱼ Bⱼ = s Bᵢ + Σ_{j ≠ i} cⱼ Bⱼ`. -/
theorem sum_update_smul_eq_smul_add (B : ι → Matrix k l K) (c : ι → K) (i : ι) (s : K) :
    ∑ j, Function.update c i s j • B j = s • B i + ∑ j ∈ Finset.univ.erase i, c j • B j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j => Function.update c i s j • B j) (Finset.mem_univ i),
    Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **One step of data reduction** ([IQS18] Lemma 2.1, proof). If `Σⱼ cⱼ Bⱼ` has rank at least `r` and `S` has more
than `r` elements, then the coefficient `cᵢ` can be replaced by some `s ∈ S` keeping rank at least `r`: the
determinant of a nonzero `r × r` minor, as a function of the `i`-th coefficient, is a nonzero polynomial of degree at
most `r`. -/
theorem exists_mem_le_rank_sum_update_smul (B : ι → Matrix k l K) (c : ι → K) (i : ι) {r : ℕ}
    (S : Finset K) (hS : r < S.card) (hr : r ≤ (∑ j, c j • B j).rank) :
    ∃ s ∈ S, r ≤ (∑ j, Function.update c i s j • B j).rank := by
  obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero_of_le_rank _ hr
  set M : Matrix k l K := ∑ j ∈ Finset.univ.erase i, c j • B j with hM
  set q : Polynomial K := ((Polynomial.X : Polynomial K) • ((B i).submatrix f g).map Polynomial.C +
    (M.submatrix f g).map Polynomial.C).det with hq
  have hsum : ∀ s : K, ∑ j, Function.update c i s j • B j = s • B i + M :=
    fun s => sum_update_smul_eq_smul_add B c i s
  have heval : ∀ s : K, q.eval s = ((∑ j, Function.update c i s j • B j).submatrix f g).det := by
    intro s
    rw [hsum, hq, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp
    ring
  have hq0 : q ≠ 0 := by
    intro h0
    apply hfg
    have h1 := heval (c i)
    rw [h0, Polynomial.eval_zero, Function.update_eq_self] at h1
    exact h1.symm
  have hdeg : q.natDegree ≤ r := by
    have h1 := Polynomial.natDegree_det_X_add_C_le ((B i).submatrix f g) (M.submatrix f g)
    rwa [Fintype.card_fin] at h1
  have hs : ∃ s ∈ S, q.eval s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hq0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q S hcon (hdeg.trans_lt hS))
  obtain ⟨s, hsS, hs0⟩ := hs
  exact ⟨s, hsS, le_rank_of_submatrix_det_ne_zero _ f g (by rw [← heval]; exact hs0)⟩

end DataReductionMath

section DataReductionAlgorithm

variable {α : Type*} {p : ℕ}

/-- One step of the data-reduction algorithm: replace coordinate `i` of `c` by the first `s ∈ S` (in list order) such
that `test (update c i s)` holds; if there is none, leave `c` unchanged. -/
def dataReduceStep (test : (Fin p → α) → Bool) (S : List α) (c : Fin p → α) (i : Fin p) : Fin p → α :=
  match S.find? fun s => test (Function.update c i s) with
  | some s => Function.update c i s
  | none => c

/-- **Data reduction, algorithm** ([IQS18] Lemma 2.1, [IQS17] Lemma 5.3). Apply `dataReduceStep` to the coordinates
`0, …, p − 1` in this order, starting from `a`. -/
def dataReduce (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) : Fin p → α :=
  (List.finRange p).foldl (dataReduceStep test S) a

/-- The number of evaluations of `q` made by `List.find? q S`. -/
def findTestCount (q : α → Bool) : List α → ℕ
  | [] => 0
  | s :: S => match q s with
    | true => 1
    | false => findTestCount q S + 1

/-- `List.find?` makes at most `S.length` evaluations. -/
theorem findTestCount_le_length (q : α → Bool) (S : List α) : findTestCount q S ≤ S.length := by
  induction S with
  | nil => exact le_rfl
  | cons s S ih =>
    rw [findTestCount, List.length_cons]
    cases q s
    · exact Nat.succ_le_succ ih
    · exact Nat.succ_le_succ (Nat.zero_le _)

/-- `dataReduce` instrumented with the number of calls of `test`: the first component is `dataReduce test S a`
(`dataReduceRun_fst`), the second component counts the calls of `test` (`dataReduceRun_snd_le`). -/
def dataReduceRun (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) : (Fin p → α) × ℕ :=
  (List.finRange p).foldl
    (fun st i => (dataReduceStep test S st.1 i, st.2 + findTestCount (fun s => test (Function.update st.1 i s)) S))
    (a, 0)

private theorem dataReduceRun_foldl (test : (Fin p → α) → Bool) (S : List α) (L : List (Fin p)) (c : Fin p → α)
    (N : ℕ) :
    (L.foldl (fun st i => (dataReduceStep test S st.1 i,
        st.2 + findTestCount (fun s => test (Function.update st.1 i s)) S)) (c, N)).1 =
        L.foldl (dataReduceStep test S) c ∧
      (L.foldl (fun st i => (dataReduceStep test S st.1 i,
        st.2 + findTestCount (fun s => test (Function.update st.1 i s)) S)) (c, N)).2 ≤
        N + L.length * S.length := by
  induction L generalizing c N with
  | nil => exact ⟨rfl, by simp⟩
  | cons i L ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2⟩ := ih (dataReduceStep test S c i)
      (N + findTestCount (fun s => test (Function.update c i s)) S)
    refine ⟨h1, h2.trans ?_⟩
    have h3 := findTestCount_le_length (fun s => test (Function.update c i s)) S
    rw [add_one_mul]
    omega

/-- The first component of `dataReduceRun` is `dataReduce`. -/
theorem dataReduceRun_fst (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) :
    (dataReduceRun test S a).1 = dataReduce test S a :=
  (dataReduceRun_foldl test S (List.finRange p) a 0).1

/-- **Number of tests.** `dataReduce` calls `test` at most `p * S.length` times. -/
theorem dataReduceRun_snd_le (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) :
    (dataReduceRun test S a).2 ≤ p * S.length := by
  have h := (dataReduceRun_foldl test S (List.finRange p) a 0).2
  rwa [List.length_finRange, zero_add] at h

/-- If the search of `dataReduceStep` finds `s`, the step sets coordinate `i` to `s`. -/
theorem dataReduceStep_of_find?_eq_some {test : (Fin p → α) → Bool} {S : List α} {c : Fin p → α} {i : Fin p}
    {s : α} (h : S.find? (fun s => test (Function.update c i s)) = some s) :
    dataReduceStep test S c i = Function.update c i s := by
  rw [dataReduceStep, h]

variable {K : Type*} [Field K] [DecidableEq K] {k l : Type*} [Fintype k] [Fintype l]

/-- **Correctness of one step.** Under the hypotheses of `dataReduce_spec`, for a vector `c` whose coordinates lie in
`S` or agree with `a` and of rank at least `r`, the step at `i` puts an element of `S` at coordinate `i`, leaves the
other coordinates unchanged and keeps rank at least `r`. -/
theorem dataReduceStep_spec (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) (interp : α → K)
    (B : Fin p → Matrix k l K) {r : ℕ}
    (htest : ∀ c : Fin p → α, (∀ j, c j ∈ S ∨ c j = a j) →
      (test c = true ↔ r ≤ (∑ j, interp (c j) • B j).rank))
    (hS : r < (S.map interp).toFinset.card) (c : Fin p → α) (hc : ∀ j, c j ∈ S ∨ c j = a j)
    (hcr : r ≤ (∑ j, interp (c j) • B j).rank) (i : Fin p) :
    dataReduceStep test S c i i ∈ S ∧ (∀ j, j ≠ i → dataReduceStep test S c i j = c j) ∧
      r ≤ (∑ j, interp (dataReduceStep test S c i j) • B j).rank := by
  have hupd : ∀ s ∈ S, ∀ j, Function.update c i s j ∈ S ∨ Function.update c i s j = a j := by
    intro s hs j
    rcases eq_or_ne j i with rfl | hji
    · left
      rw [Function.update_self]
      exact hs
    · rw [Function.update_of_ne hji]
      exact hc j
  have hcomp : ∀ s j, interp (Function.update c i s j) =
      Function.update (fun j => interp (c j)) i (interp s) j :=
    fun s j => Function.apply_update (fun _ => interp) c i s j
  obtain ⟨s', hs'S, hs'r⟩ := exists_mem_le_rank_sum_update_smul B (fun j => interp (c j)) i _ hS hcr
  obtain ⟨s, hsS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs'S)
  have htrue : test (Function.update c i s) = true := by
    rw [htest _ (hupd s hsS)]
    simp only [hcomp]
    exact hs'r
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, S.find? (fun s => test (Function.update c i s)) = some s₀ := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨s, hsS, htrue⟩
  have hs₀S : s₀ ∈ S := List.mem_of_find?_eq_some hs₀
  have hs₀t : test (Function.update c i s₀) = true := by
    have h := List.find?_some hs₀
    exact h
  rw [dataReduceStep_of_find?_eq_some hs₀]
  refine ⟨by rw [Function.update_self]; exact hs₀S, fun j hj => Function.update_of_ne hj _ _, ?_⟩
  exact (htest _ (hupd s₀ hs₀S)).mp hs₀t

private theorem dataReduce_foldl_spec (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) (interp : α → K)
    (B : Fin p → Matrix k l K) {r : ℕ}
    (htest : ∀ c : Fin p → α, (∀ j, c j ∈ S ∨ c j = a j) →
      (test c = true ↔ r ≤ (∑ j, interp (c j) • B j).rank))
    (hS : r < (S.map interp).toFinset.card) (L : List (Fin p)) (hL : L.Nodup) (c : Fin p → α)
    (hc : ∀ j, c j ∈ S ∨ c j = a j) (hcr : r ≤ (∑ j, interp (c j) • B j).rank) :
    (∀ j, L.foldl (dataReduceStep test S) c j ∈ S ∨ L.foldl (dataReduceStep test S) c j = a j) ∧
      r ≤ (∑ j, interp (L.foldl (dataReduceStep test S) c j) • B j).rank ∧
      (∀ j ∈ L, L.foldl (dataReduceStep test S) c j ∈ S) ∧
      (∀ j, j ∉ L → L.foldl (dataReduceStep test S) c j = c j) := by
  induction L generalizing c with
  | nil => exact ⟨hc, hcr, fun j hj => by simp at hj, fun j _ => rfl⟩
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨h1, h2, h3⟩ := dataReduceStep_spec test S a interp B htest hS c hc hcr i
    have hc₁ : ∀ j, dataReduceStep test S c i j ∈ S ∨ dataReduceStep test S c i j = a j := by
      intro j
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl h1
      · rw [h2 j hji]
        exact hc j
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hL.2 (dataReduceStep test S c i) hc₁ h3
    simp only [List.foldl_cons]
    refine ⟨ih1, ih2, fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hjL
      · rw [ih4 j hL.1]
        exact h1
      · exact ih3 j hjL
    · rw [List.mem_cons, not_or] at hj
      rw [ih4 j hj.2, h2 j hj.1]

/-- **Data reduction, correctness** ([IQS18] Lemma 2.1, [IQS17] Lemma 5.3). Let `interp : α → K` interpret the codes,
`B` a family of matrices over a field `K`, and `test` a test that decides `r ≤ rank (Σⱼ interp (cⱼ) • Bⱼ)` for every
code vector `c` whose coordinates lie in `S` or agree with the input `a` (the only vectors the algorithm tests). If
`S` has more than `r` distinct interpretations and the input has rank at least `r`, then every coordinate of the
output lies in `S` and the output has rank at least `r`. -/
theorem dataReduce_spec (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) (interp : α → K)
    (B : Fin p → Matrix k l K) {r : ℕ}
    (htest : ∀ c : Fin p → α, (∀ j, c j ∈ S ∨ c j = a j) →
      (test c = true ↔ r ≤ (∑ j, interp (c j) • B j).rank))
    (hS : r < (S.map interp).toFinset.card) (ha : r ≤ (∑ j, interp (a j) • B j).rank) :
    (∀ i, dataReduce test S a i ∈ S) ∧ r ≤ (∑ j, interp (dataReduce test S a j) • B j).rank := by
  obtain ⟨-, h2, h3, -⟩ := dataReduce_foldl_spec test S a interp B htest hS (List.finRange p)
    (List.nodup_finRange p) a (fun j => Or.inr rfl) ha
  exact ⟨fun i => h3 i (List.mem_finRange i), h2⟩

end DataReductionAlgorithm

section DataReductionCorollaries

variable {K : Type*} [Field K] {k l : Type*} [Fintype k] [Fintype l] {ι : Type*} [Fintype ι]

/-- **Data reduction** ([IQS18] Lemma 2.1, [IQS17] Lemma 5.3), over a field `K` with `S ⊆ K`, for a finite family
`B : ι → Matrix k l K` (e.g. `ι = Fin p`): if `Σᵢ aᵢ Bᵢ` has rank at least `r` and `S` has more than `r` elements,
some `a'` with all coordinates in `S` has `rank (Σᵢ a'ᵢ Bᵢ) ≥ r`. Proved by running `dataReduce` along an enumeration
of `ι`. -/
theorem exists_mem_finset_le_rank_sum_smul (B : ι → Matrix k l K) (a : ι → K) {r : ℕ} (S : Finset K)
    (hS : r < S.card) (ha : r ≤ (∑ i, a i • B i).rank) :
    ∃ a' : ι → K, (∀ i, a' i ∈ S) ∧ r ≤ (∑ i, a' i • B i).rank := by
  classical
  let e := Fintype.equivFin ι
  have hsum : ∀ c : ι → K, ∑ j, c (e.symm j) • B (e.symm j) = ∑ i, c i • B i :=
    fun c => e.symm.sum_comp (fun i => c i • B i)
  obtain ⟨h1, h2⟩ := dataReduce_spec (fun c => decide (r ≤ (∑ j, c j • B (e.symm j)).rank)) S.toList
    (fun j => a (e.symm j)) id (fun j => B (e.symm j)) (fun c _ => decide_eq_true_iff) (by simpa using hS)
    (by simpa only [id, hsum] using ha)
  refine ⟨fun i => dataReduce _ S.toList (fun j => a (e.symm j)) (e i), fun i => Finset.mem_toList.mp (h1 _), ?_⟩
  rw [← hsum]
  simpa only [id, Equiv.apply_symm_apply] using h2

omit [Fintype k] [Fintype l] in
/-- The image of a linear combination of matrices under a ring homomorphism. -/
theorem map_sum_smul_eq_sum_smul_map {F : Type*} [Field F] (φ : F →+* K) (B : ι → Matrix k l F)
    (s : ι → F) : (∑ i, s i • B i).map φ = ∑ i, φ (s i) • (B i).map φ := by
  ext a b
  simp [Matrix.sum_apply, map_sum]

/-- **Data reduction, subfield form** ([IQS18] Lemma 2.1, [IQS17] Lemma 5.3, as stated there). Let `φ : F → K` be a
homomorphism of fields, `B` a family of matrices over `F` (the papers take an `F`-basis of a matrix space; this is not
needed) and `S ⊆ F` with more than `r` elements. If `Σᵢ aᵢ φ(Bᵢ)` has rank at least `r` for some `a` over `K`, then
some `s` with coordinates in `S` has `rank (Σᵢ sᵢ Bᵢ) ≥ r` (over `F`; the rank of its image
`Σᵢ φ(sᵢ) φ(Bᵢ)` over `K` is the same, `map_sum_smul_eq_sum_smul_map`, `rank_map_eq_of_injective`). -/
theorem exists_mem_finset_le_rank_sum_smul_of_map {F : Type*} [Field F] (φ : F →+* K) (B : ι → Matrix k l F)
    (a : ι → K) {r : ℕ} (S : Finset F) (hS : r < S.card) (ha : r ≤ (∑ i, a i • (B i).map φ).rank) :
    ∃ s : ι → F, (∀ i, s i ∈ S) ∧ r ≤ (∑ i, s i • B i).rank := by
  classical
  obtain ⟨a', ha'S, ha'r⟩ := exists_mem_finset_le_rank_sum_smul (fun i => (B i).map φ) a
    (S.map ⟨φ, φ.injective⟩) (by rwa [Finset.card_map]) ha
  have hs : ∀ i, ∃ s ∈ S, φ s = a' i := fun i => by simpa using ha'S i
  choose s hsS hsa using hs
  refine ⟨s, hsS, ?_⟩
  rw [← rank_map_eq_of_injective _ φ, map_sum_smul_eq_sum_smul_map]
  simpa [hsa] using ha'r

variable {α : Type*} [DecidableEq K] {p : ℕ}

/-- **Data reduction algorithm, subfield form.** As `dataReduce_spec` for the family `φ(Bᵢ)` over `K`, where the codes
in `S` interpret into the image of `F` (`interp s = φ (interpF s)`): the output has all coordinates in `S` and the
`F`-matrix `Σᵢ interpF (outᵢ) Bᵢ` has rank at least `r`. This is the use in [IQS17] Algorithm 1, line 8. -/
theorem dataReduce_spec_of_map {F : Type*} [Field F] (φ : F →+* K) (test : (Fin p → α) → Bool) (S : List α)
    (a : Fin p → α) (interp : α → K) (interpF : α → F) (hinterp : ∀ s ∈ S, interp s = φ (interpF s))
    (B : Fin p → Matrix k l F) {r : ℕ}
    (htest : ∀ c : Fin p → α, (∀ j, c j ∈ S ∨ c j = a j) →
      (test c = true ↔ r ≤ (∑ j, interp (c j) • (B j).map φ).rank))
    (hS : r < (S.map interp).toFinset.card) (ha : r ≤ (∑ j, interp (a j) • (B j).map φ).rank) :
    (∀ i, dataReduce test S a i ∈ S) ∧ r ≤ (∑ j, interpF (dataReduce test S a j) • B j).rank := by
  obtain ⟨h1, h2⟩ := dataReduce_spec test S a interp (fun j => (B j).map φ) htest hS ha
  refine ⟨h1, ?_⟩
  rw [← rank_map_eq_of_injective _ φ, map_sum_smul_eq_sum_smul_map]
  simpa only [hinterp _ (h1 _)] using h2

end DataReductionCorollaries

section GridSpecialization

variable {F : Type*} [Field F] {σ : Type*} {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- A nonzero scalar multiple of a matrix over a domain has the same rank (used to clear a common denominator of
rational-function entries). -/
theorem rank_smul_of_ne_zero {R : Type*} [CommRing R] [IsDomain R] (B : Matrix m n R) {c : R} (hc : c ≠ 0) :
    (c • B).rank = B.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero hc)

/-- The total degree of the determinant of a matrix of polynomials of total degree at most `D` is at most `D` times its
size. -/
theorem totalDegree_det_le_card_mul {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ (MvPolynomial σ R)) {D : ℕ} (h : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card κ * D := by
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun τ _ => ?_
  calc ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ R) * ∏ i, M (τ i) i).totalDegree
      ≤ ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ R)).totalDegree +
          (∏ i, M (τ i) i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i : κ, (M (τ i) i).totalDegree := by
        gcongr
        · rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.totalDegree_C]
        · exact MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ 0 + ∑ _i : κ, D := by gcongr with i; exact h _ _
    _ = Fintype.card κ * D := by simp

/-- **[IQS17] Prop. 4.8, easy direction.** Specializing the variables of a polynomial matrix to values in `F` does not
increase its rank over a field `L` into which `F[σ]` embeds. -/
theorem rank_map_eval_le_rank_map (P : Matrix m n (MvPolynomial σ F)) {L : Type*} [Field L]
    {φ : MvPolynomial σ F →+* L} (hφ : Function.Injective φ) (x : σ → F) :
    (P.map (MvPolynomial.eval x)).rank ≤ (P.map φ).rank :=
  rank_map_le_rank_map P (MvPolynomial.eval x) hφ

/-- **[IQS17] Prop. 4.8, grid step.** Let `P` be a matrix over `F[σ]` (finitely many variables) with entries of total
degree at most `D`, and `φ : F[σ] → L` a homomorphism into a field (e.g. into the fraction field; injectivity is not
needed here). If `r ≤ rank_L P` and `S ⊆ F` has more than `r * D` elements, some point of the grid `S^σ` specializes
`P` to a matrix of rank at least `r`. -/
theorem exists_mem_le_rank_map_eval [Finite σ] (P : Matrix m n (MvPolynomial σ F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) {L : Type*} [Field L] {φ : MvPolynomial σ F →+* L} {r : ℕ}
    (S : Finset F) (hS : r * D < S.card) (hr : r ≤ (P.map φ).rank) :
    ∃ x : σ → F, (∀ i, x i ∈ S) ∧ r ≤ (P.map (MvPolynomial.eval x)).rank := by
  classical
  obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero_of_le_rank (P.map φ) hr
  set Q : MvPolynomial σ F := (P.submatrix f g).det with hQ
  have hφQ : φ Q = ((P.map φ).submatrix f g).det := by
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]
  have hevalQ : ∀ x : σ → F, MvPolynomial.eval x Q = ((P.map (MvPolynomial.eval x)).submatrix f g).det := by
    intro x
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hfg
    rw [← hφQ, h0, map_zero]
  have hdeg : Q.totalDegree ≤ r * D := by
    have h1 := totalDegree_det_le_card_mul (P.submatrix f g) (fun i j => hD (f i) (g j))
    rwa [Fintype.card_fin] at h1
  have hx : ∃ x : σ → F, (∀ i, x i ∈ S) ∧ MvPolynomial.eval x Q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hQ0 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S) (fun i => ?_) hcon)
    exact (MvPolynomial.degreeOf_le_totalDegree Q i).trans_lt (hdeg.trans_lt hS)
  obtain ⟨x, hxS, hx0⟩ := hx
  exact ⟨x, hxS, le_rank_of_submatrix_det_ne_zero _ f g (by rw [← hevalQ]; exact hx0)⟩

/-- **[IQS17] Prop. 4.8.** If `S ⊆ F` has more than `min (#rows) (#cols) * D` elements, some point of the grid `S^σ`
specializes `P` to a matrix over `F` with the same rank as `P` over `L`. -/
theorem exists_mem_rank_map_eval_eq [Finite σ] (P : Matrix m n (MvPolynomial σ F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) {L : Type*} [Field L] {φ : MvPolynomial σ F →+* L}
    (hφ : Function.Injective φ) (S : Finset F) (hS : min (Fintype.card m) (Fintype.card n) * D < S.card) :
    ∃ x : σ → F, (∀ i, x i ∈ S) ∧ (P.map (MvPolynomial.eval x)).rank = (P.map φ).rank := by
  have hle : (P.map φ).rank ≤ min (Fintype.card m) (Fintype.card n) :=
    le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)
  obtain ⟨x, hxS, hx⟩ := exists_mem_le_rank_map_eval P hD S ((Nat.mul_le_mul_right D hle).trans_lt hS) le_rfl
  exact ⟨x, hxS, le_antisymm (rank_map_eval_le_rank_map P hφ x) hx⟩

/-- **[IQS17] Prop. 4.8, as a maximum.** Under the hypotheses of `exists_mem_rank_map_eval_eq`, the rank of `P` over
`L` is the greatest rank of a specialization of `P` at a point of the grid `S^σ`. -/
theorem isGreatest_rank_map_eval [Finite σ] (P : Matrix m n (MvPolynomial σ F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) {L : Type*} [Field L] {φ : MvPolynomial σ F →+* L}
    (hφ : Function.Injective φ) (S : Finset F) (hS : min (Fintype.card m) (Fintype.card n) * D < S.card) :
    IsGreatest {ρ | ∃ x : σ → F, (∀ i, x i ∈ S) ∧ (P.map (MvPolynomial.eval x)).rank = ρ} (P.map φ).rank := by
  obtain ⟨x, hxS, hx⟩ := exists_mem_rank_map_eval_eq P hD hφ S hS
  exact ⟨⟨x, hxS, hx⟩, fun ρ ⟨y, _, hy⟩ => hy ▸ rank_map_eval_le_rank_map P hφ y⟩

/-- **[IQS17] Prop. 4.8 over the field of rational functions** `F(σ) = FractionRing F[σ]`. -/
theorem exists_mem_rank_map_eval_eq_fractionRing [Finite σ] (P : Matrix m n (MvPolynomial σ F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) (S : Finset F)
    (hS : min (Fintype.card m) (Fintype.card n) * D < S.card) :
    ∃ x : σ → F, (∀ i, x i ∈ S) ∧ (P.map (MvPolynomial.eval x)).rank =
      (P.map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))).rank :=
  exists_mem_rank_map_eval_eq P hD (IsFractionRing.injective _ _) S hS

end GridSpecialization

section GridAlgorithm

variable {α β : Type*}

/-- All points `Fin k → α` with values in the list `S` (the grid `S^k`), as a list of length `S.length ^ k`. -/
def gridPoints (S : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => (gridPoints S k).flatMap fun x => S.map fun s => Fin.cons s x

/-- A function `Fin k → α` is a grid point iff all its values lie in `S`. -/
theorem mem_gridPoints {S : List α} {k : ℕ} {x : Fin k → α} : x ∈ gridPoints S k ↔ ∀ i, x i ∈ S := by
  induction k with
  | zero =>
    rw [gridPoints, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | succ k ih =>
    simp only [gridPoints, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨y, hy, s, hs, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hs
      · simpa using ih.mp hy j
    · intro hx
      exact ⟨Fin.tail x, ih.mpr fun j => hx j.succ, x 0, hx 0, Fin.cons_self_tail x⟩

/-- The grid `S^k` has `S.length ^ k` points (counted with multiplicity). -/
theorem length_gridPoints (S : List α) (k : ℕ) : (gridPoints S k).length = S.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [gridPoints, List.length_flatMap, ih, pow_succ]

/-- **Grid test**: whether some grid point `x ∈ S^k` passes `t (ev x)`. Here `ev x` is the caller's code for the
specialization at `x` and `t` a test on such codes. -/
def gridTest {k : ℕ} (ev : (Fin k → α) → β) (t : β → Bool) (S : List α) : Bool :=
  (gridPoints S k).any fun x => t (ev x)

/-- **Grid maximum**: the maximum of `rk (ev x)` over the grid points `x ∈ S^k` (`0` for an empty grid). -/
def gridMaxRank {k : ℕ} (ev : (Fin k → α) → β) (rk : β → ℕ) (S : List α) : ℕ :=
  (gridPoints S k).foldr (fun x acc => max (rk (ev x)) acc) 0

private theorem foldr_max_le_iff_gridAux {γ : Type*} (f : γ → ℕ) (L : List γ) (b : ℕ) :
    L.foldr (fun x acc => max (f x) acc) 0 ≤ b ↔ ∀ x ∈ L, f x ≤ b := by
  induction L with
  | nil => simp
  | cons y L ih => simp [ih]

private theorem le_foldr_max_gridAux {γ : Type*} (f : γ → ℕ) {L : List γ} {x : γ} (hx : x ∈ L) :
    f x ≤ L.foldr (fun x acc => max (f x) acc) 0 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact le_max_left _ _
    · exact (ih hxL).trans (le_max_right _ _)

variable {F : Type*} [Field F] [DecidableEq F] {k : ℕ} {m n : Type*} [Fintype m] [Fintype n]

/-- **Correctness of the grid test** ([IQS17] Prop. 4.8). Let `P` be a matrix over `F[X₀, …, X_{k-1}]` with entries
of total degree at most `D`, `φ` an injective homomorphism into a field `L`, and suppose that for every grid point
`x ∈ S^k` the test `t (ev x)` decides `r ≤ rank (P(interp ∘ x))`. If the codes in `S` have more than `r * D` distinct
interpretations in `F`, then `gridTest ev t S` decides `r ≤ rank_L P`. -/
theorem gridTest_eq_true_iff (P : Matrix m n (MvPolynomial (Fin k) F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) {L : Type*} [Field L] {φ : MvPolynomial (Fin k) F →+* L}
    (hφ : Function.Injective φ) (ev : (Fin k → α) → β) (t : β → Bool) (S : List α) (interp : α → F) {r : ℕ}
    (ht : ∀ x : Fin k → α, (∀ i, x i ∈ S) →
      (t (ev x) = true ↔ r ≤ (P.map (MvPolynomial.eval (interp ∘ x))).rank))
    (hS : r * D < (S.map interp).toFinset.card) :
    gridTest ev t S = true ↔ r ≤ (P.map φ).rank := by
  rw [gridTest, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, htx⟩
    exact ((ht x (mem_gridPoints.mp hx)).mp htx).trans (rank_map_eval_le_rank_map P hφ _)
  · intro hr
    obtain ⟨y, hyS, hy⟩ := exists_mem_le_rank_map_eval P hD _ hS hr
    have hlift : ∀ i, ∃ s ∈ S, interp s = y i := fun i => List.mem_map.mp (List.mem_toFinset.mp (hyS i))
    choose x hxS hxy using hlift
    refine ⟨x, mem_gridPoints.mpr hxS, (ht x hxS).mpr ?_⟩
    have hxy' : interp ∘ x = y := funext hxy
    rw [hxy']
    exact hy

/-- **Correctness of the grid maximum** ([IQS17] Prop. 4.8). If `rk (ev x)` is the rank of `P(interp ∘ x)` for every
grid point `x ∈ S^k` and the codes in `S` have more than `min (#rows) (#cols) * D` distinct interpretations, then
`gridMaxRank ev rk S` is the rank of `P` over `L`. -/
theorem gridMaxRank_eq (P : Matrix m n (MvPolynomial (Fin k) F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) {L : Type*} [Field L] {φ : MvPolynomial (Fin k) F →+* L}
    (hφ : Function.Injective φ) (ev : (Fin k → α) → β) (rk : β → ℕ) (S : List α) (interp : α → F)
    (hrk : ∀ x : Fin k → α, (∀ i, x i ∈ S) → rk (ev x) = (P.map (MvPolynomial.eval (interp ∘ x))).rank)
    (hS : min (Fintype.card m) (Fintype.card n) * D < (S.map interp).toFinset.card) :
    gridMaxRank ev rk S = (P.map φ).rank := by
  apply le_antisymm
  · refine (foldr_max_le_iff_gridAux (fun x => rk (ev x)) _ _).mpr fun x hx => ?_
    rw [hrk x (mem_gridPoints.mp hx)]
    exact rank_map_eval_le_rank_map P hφ _
  · obtain ⟨y, hyS, hy⟩ := exists_mem_rank_map_eval_eq P hD hφ _ hS
    have hlift : ∀ i, ∃ s ∈ S, interp s = y i := fun i => List.mem_map.mp (List.mem_toFinset.mp (hyS i))
    choose x hxS hxy using hlift
    have hxy' : interp ∘ x = y := funext hxy
    calc (P.map φ).rank = rk (ev x) := by rw [hrk x hxS, hxy', hy]
      _ ≤ gridMaxRank ev rk S := le_foldr_max_gridAux (fun x => rk (ev x)) (mem_gridPoints.mpr hxS)

/-- `gridTest_eq_true_iff` with the hypothesis split as in the description of the algorithm: `ev x` interprets (under
`interpM`) to the specialization `P(interp ∘ x)` and `t` is a correct rank test over `F`. -/
theorem gridTest_eq_true_iff_of_interp (P : Matrix m n (MvPolynomial (Fin k) F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) {L : Type*} [Field L] {φ : MvPolynomial (Fin k) F →+* L}
    (hφ : Function.Injective φ) (ev : (Fin k → α) → β) (t : β → Bool) (S : List α) (interp : α → F)
    (interpM : β → Matrix m n F)
    (hev : ∀ x : Fin k → α, (∀ i, x i ∈ S) → interpM (ev x) = P.map (MvPolynomial.eval (interp ∘ x))) {r : ℕ}
    (ht : ∀ b, t b = true ↔ r ≤ (interpM b).rank) (hS : r * D < (S.map interp).toFinset.card) :
    gridTest ev t S = true ↔ r ≤ (P.map φ).rank :=
  gridTest_eq_true_iff P hD hφ ev t S interp (fun x hx => by rw [ht, hev x hx]) hS

/-- `gridMaxRank_eq` with the hypothesis split: `ev x` interprets to `P(interp ∘ x)` and `rk` is the rank. -/
theorem gridMaxRank_eq_of_interp (P : Matrix m n (MvPolynomial (Fin k) F)) {D : ℕ}
    (hD : ∀ i j, (P i j).totalDegree ≤ D) {L : Type*} [Field L] {φ : MvPolynomial (Fin k) F →+* L}
    (hφ : Function.Injective φ) (ev : (Fin k → α) → β) (rk : β → ℕ) (S : List α) (interp : α → F)
    (interpM : β → Matrix m n F)
    (hev : ∀ x : Fin k → α, (∀ i, x i ∈ S) → interpM (ev x) = P.map (MvPolynomial.eval (interp ∘ x)))
    (hrk : ∀ b, rk b = (interpM b).rank)
    (hS : min (Fintype.card m) (Fintype.card n) * D < (S.map interp).toFinset.card) :
    gridMaxRank ev rk S = (P.map φ).rank :=
  gridMaxRank_eq P hD hφ ev rk S interp (fun x hx => by rw [hrk, hev x hx]) hS

end GridAlgorithm

end ShortestVectorLIP.ShrunkSubspace
