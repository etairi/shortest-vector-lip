import SingleExponentialLIP.Cost.DriverCost
import SingleExponentialLIP.Algorithm.PointFilterF

/-!
# Heights and sizes of the answers of the executed calls (Lemma 20, Theorem 3)

`Cost/DriverCost.lean` reduces the running time of the stack driver of Algorithm 1.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* to a bound on each
executed transition; a resume transition receives the answer of `latticeF … k`/`shellF … k` to a
child request (`lipExecResume_iff`). `Cost/BlockHeights.lean` bounds the heights of the requests
(Lemma 20). This module bounds the **answers**, the compact cosets returned by the executed calls:
their shape (rank and reference basis), the heights of the entries of the reference basis `src`,
of the representative images `rep` and of the generators `gens`, and the number of generators.

## Main definitions

* `chainSrcF H O G fuel B`: the reference basis of a lattice answer, the integral bases
  `spanBasis H X(Kᵢ)` of the shells of the projection chain of `B`, concatenated (Lemma 3 at every
  level of the backward pass); `chainPtsF H O G fuel B`: the points of the chain shells.
* `PointFilter.Pruned F`: the generators returned by the point filter number at most
  `⌊log₂ 3^{d²}⌋` once they are isometries; `pruned_pointFilterOf` (Corollary 1 prunes by strict
  enlargement, `matPrune` in the union step `assembleF`).
* `ExecCallOK b b' G G' k r`: the hypotheses of Proposition 2 (`recursionF_spec`) at the call of
  the request `r` with fuel `k`.
* The height bounds `cramerExp`, `answerFormHt`, `answerGenHt`, `answerRepHt` (in terms of
  `blockA`, `blockPtHt`, `blockSpanHt` of `BlockHeights`), and `lipCallHt c n n' b₀` (the height of
  the lattice calls of `lipF`, `lipF_execLattice_ht_le`).
* `LipAnswerBounds N VO G h r C`: the bounds on the answer `C` to the request `r`.

## Main results

* **Enough fuel along the executed recursion** (`ExecCallOK.child`, `ExecCallOK.of_execCall`,
  `ExecCallOK.of_lipExecCall`): every executed call of `lipMachine` from `lipF`'s top-level call
  meets the hypotheses of Proposition 2, so its answer is correct (the children are those of
  `ReachedReq.of_execCall_lipMachine`, the fuel arithmetic that of `recursionF_spec`).
* **Shape**, structural (every fuel): a finite answer is over `spanBasis H X`
  (`ofFn_src_shellStepF`, as the step specifications state; for `|X| ≤ 1` this uses
  `spanBasis H X = []`, true for centered configurations, `answerHt_spanBasis_eq_nil`); a lattice
  answer over `chainSrcF H O G |B| B` when its finite answers are over the integral bases of their
  shells (`ofFn_src_latticeChainF`).
* **Images of the reference basis**: for a finite answer, every `(a ∘ g)(src i)` (`g ∈ G`) lies in
  `ℤX'` (`answerHt_image_mem_span_of_pointTransporter`); for a lattice answer, in the lattice of the
  target chain shells (`answerHt_apply_mem_latticeOf_chainPtsF`: an element of `Iso(ℤB, ℤB')`
  restricts level by level as in Lemma 3).
* **Generator counts**, from the validity of the answer alone: `length_gens_shellStepF_le`
  (`≤ |X|² + ⌊log₂ 3^{d²}⌋`: the base case of Step 1 returns at most `A²` Gram-graph generators,
  Steps 3–5 return point filter outputs or merges of Lemma 17), `length_gens_latticeStepF_le`
  (`≤ ⌊log₂ 3^{d²}⌋`); tools: `answerHt_isStrictEnlargement_matPrune` (pruning from its output),
  `answerHt_valid_of_rebase` (rebasing is reversible on validity).
* **The answers at enough fuel**: `shellF_answer_spec`, `latticeF_answer_spec`.
* **Heights in terms of the block heights**: `answerHt_ht_apply_le_of_mem_span` (a vector of `ℤT`
  of known norm: the common denominator of `T`, and Cauchy–Schwarz `y_k² ≤ (G'⁻¹)_kk yᵀ G' y` as in
  Theorem 2's proof), `answerHt_ht_gen_le` (Lemma 8's bound (20)), `shell_answer_ht_le` (the
  finite calls of a block, `BlockFinite`), `lattice_answer_ht_le` (the lattice calls); closed form
  `answerHt_bounds_le_pow` (`≤ 2^22 t^32 (h + 1)` for `n, n', D, 2^D ≤ t`).
* **For `lipF`**: `lipAnswerBounds_of_lipExecCall` (the answer of every executed call) and
  `lipAnswerBounds_of_lipExecResume` (the answer of every resume transition), at the height
  `lipCallHt c n n' b₀`; they compose with `ReachedReq` and `lipExecResume_reached`. In closed
  form: `htCoset_le_of_lipAnswerBounds` (`htCoset C ≤ 2^22 ((n + n') 2^n)^32 (h + 1)`) and
  `length_gens_le_of_lipAnswerBounds` (`|gens| ≤ 4^{n + 1} + 2 n²`).

## Notes

* **The reference basis of a lattice answer is not `spanBasis H B`.** The backward pass of
  Algorithm 1.1 returns cosets over the product bases of Lemma 3, level by level, so over
  `chainSrcF H O G |B| B`, a basis of `ℤX(K₀) ⊕ ℤX(K₁) ⊕ …` (canonical, since `spanBasis` is the
  Hermite normal form). Only the top-level conversion `toAnswerF` rebases onto the input basis.
  `LatticeCallSpec` states no basis.
* **The generator counts need a pruned point filter**: the interface `PointFilter` does not bound
  the number of generators it returns. `PointFilter.Pruned` is the property used, and it holds for
  `pointFilterOf`. Every answer is a base case, a point filter output (Step 3, lattice calls) or a
  merge of Lemma 17 (Steps 4 and 5; inside Step 4 the subgroup generators of Lemma 16 only label
  the recursive instances of Lemma 18, and the returned generators are pruned by the merge), so no
  generator list grows along the recursion.
* The representative images of a finite answer lie in `ℤX'` (denominators dividing the common
  denominator of `X'`) and have the norms of the reference basis (isometry); those of a lattice
  answer lie in the lattice of the target chain shells. Their heights are therefore bounded by the
  block heights, without recomputation.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule

/-! ### Pruned generator lists -/

section Prune

variable {d : ℕ}

/-- The kept list is a prefix of the output of `matPrune`. -/
theorem answerHt_prefix_matPrune (O : MembershipOracle) :
    ∀ kept xs : List (GL (Fin d) ℤ), kept <+: matPrune O kept xs
  | kept, [] => List.prefix_refl _
  | kept, x :: xs => by
    simp only [matPrune]
    split_ifs
    · exact answerHt_prefix_matPrune O kept xs
    · exact (List.prefix_append kept [x]).trans (answerHt_prefix_matPrune O _ xs)

/-- **Pruning, from the output alone**: if every element kept by `matPrune` is an integral isometry
of a positive definite `Q`, the output is strictly enlarging (the membership oracle answers
correctly on isometries). No hypothesis on the discarded candidates is needed. -/
theorem answerHt_isStrictEnlargement_matPrune (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) :
    ∀ kept xs : List (GL (Fin d) ℤ), IsStrictEnlargement kept →
      (∀ x ∈ matPrune O kept xs, IsQIsometry Q x) → IsStrictEnlargement (matPrune O kept xs)
  | kept, [], hk, _ => hk
  | kept, x :: xs, hk, hiso => by
    by_cases hmem : (matMem O kept x).isSome
    · have heq : matPrune O kept (x :: xs) = matPrune O kept xs := by
        simp only [matPrune]
        rw [ite_eq_left hmem]
      rw [heq] at hiso ⊢
      exact answerHt_isStrictEnlargement_matPrune O hQ kept xs hk hiso
    · have heq : matPrune O kept (x :: xs) = matPrune O (kept ++ [x]) xs := by
        simp only [matPrune]
        rw [ite_eq_right hmem]
      rw [heq] at hiso ⊢
      have hpre := answerHt_prefix_matPrune O (kept ++ [x]) xs
      have hkx : ∀ y ∈ kept ++ [x], IsQIsometry Q y := fun y hy => hiso y (hpre.subset hy)
      have hx : x ∉ Subgroup.closure {y | y ∈ kept} := fun h =>
        hmem ((isSome_matMem_iff O hQ (fun y hy => hkx y (List.mem_append_left _ hy))
          (hkx x (List.mem_append_right _ (List.mem_singleton_self x)))).2 h)
      exact answerHt_isStrictEnlargement_matPrune O hQ (kept ++ [x]) xs
        (hk.append_singleton hx) hiso

/-- **The generator bound for a pruned list of isometries** (Section 4, Lemma 8): if the output of
`matPrune O [] xs` consists of integral isometries of a positive definite `Q`, it has at most
`⌊log₂ 3^{d²}⌋` elements. -/
theorem answerHt_length_matPrune_le (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) (xs : List (GL (Fin d) ℤ))
    (hiso : ∀ x ∈ matPrune O [] xs, IsQIsometry Q x) :
    (matPrune O [] xs).length ≤ Nat.log 2 (3 ^ (d * d)) :=
  (length_le_log_card_closure hQ hiso (answerHt_isStrictEnlargement_matPrune O hQ [] xs
    IsStrictEnlargement.nil hiso)).trans
    (Nat.log_mono_right (card_le_three_pow hQ (closure_le_aut hiso)))

/-- `filterMap` keeps the length when every value is defined. -/
theorem answerHt_length_filterMap_of_isSome {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, (f x).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    rw [List.filterMap_cons_some hy, List.length_cons, List.length_cons,
      answerHt_length_filterMap_of_isSome f l fun z hz => h z (List.mem_cons_of_mem _ hz)]

end Prune

/-! ### Merges, point filters and rebasing: generator counts from validity -/

section Counts

variable {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The merge of Lemma 17, from its validity alone**: a valid merge `C.mergeWith O Ds` with
positive definite Gram matrix has at most `⌊log₂ 3^{d²}⌋` generators (its generators are pruned by
strict enlargement, `matPrune`). -/
theorem answerHt_length_gens_mergeWith_le (O : MembershipOracle) {C : CosetF n n'}
    {Ds : List (CosetF n n')} (hv : (C.mergeWith O Ds).Valid G G') (hQ : (C.gram G).PosDef) :
    (C.mergeWith O Ds).gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) :=
  answerHt_length_matPrune_le O hQ _ hv.isQIsometry

/-- **A pruned point filter** (Corollary 1 returns generators pruned by strict enlargement): an
output whose generators are integral isometries of the positive definite Gram matrix of the basis
(as for a valid filtered coset) has at most `⌊log₂ 3^{d²}⌋` generators. -/
def Algorithm.PointFilter.Pruned (F : PointFilter) : Prop :=
  ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (C : CosetF n n') (X : List (Record n)) (Y : List (Record n')) (r : Fin C.d → Vec n')
    (gs : List (GL (Fin C.d) ℤ)), F.run G G' C X Y = some (r, gs) → (C.gram G).PosDef →
    (∀ g ∈ gs, IsQIsometry (C.gram G) g) → gs.length ≤ Nat.log 2 (3 ^ (C.d * C.d))

/-- The union step of Corollary 1 returns a pruned list. -/
theorem answerHt_exists_eq_matPrune_of_assembleF {d : ℕ} {M : MembershipOracle}
    {l : List (GL (Fin d) ℤ × List (GL (Fin d) ℤ))} {v : GL (Fin d) ℤ}
    {gs : List (GL (Fin d) ℤ)} (h : PointFilterF.assembleF M l = some (v, gs)) :
    ∃ xs, gs = matPrune M [] xs := by
  cases l with
  | nil => exact absurd h (by simp [PointFilterF.assembleF])
  | cons p rest =>
    obtain ⟨v₀, H⟩ := p
    simp only [PointFilterF.assembleF, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.2.symm⟩

/-- **The point filter of Corollary 1 is pruned** (`pointFilterOf`): its generators are the output
of `matPrune` in the union step (`assembleF`), so they number at most `⌊log₂ 3^{d²}⌋` once they are
isometries (`length_pointFilterF_le` gives the same bound from the validity of the input). -/
theorem pruned_pointFilterOf (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) : (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL).Pruned := by
  intro n n' G G' C X Y r gs h hQ hiso
  change pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = some (r, gs) at h
  simp only [pointFilterF] at h
  obtain ⟨X₀, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Y₀, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨v, gs'⟩, hsome, hrg⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hrg
  obtain ⟨-, rfl⟩ := hrg
  obtain ⟨xs, rfl⟩ := answerHt_exists_eq_matPrune_of_assembleF hsome
  exact answerHt_length_matPrune_le M hQ xs hiso

variable {C C' : CosetF n n'}

/-- **Rebasing keeps the generator count.** -/
theorem answerHt_length_gens_rebase {src' : Fin C.d → Vec n} (h : C.rebase src' = some C') :
    C'.gens.length = C.gens.length := by
  obtain ⟨P, P', -, -, hall, rfl⟩ := CosetF.rebase_spec h
  exact answerHt_length_filterMap_of_isSome _ _ hall

/-- **Rebasing is reversible on validity**: if the rebased coset is valid, so is the original one
(the change-of-basis matrices are inverse, so the Gram matrices, the representative images and
the generators correspond). -/
theorem answerHt_valid_of_rebase {src' : Fin C.d → Vec n} (h : C.rebase src' = some C')
    (hC' : C'.Valid G G') : C.Valid G G' := by
  obtain ⟨P, P', hP, hP', hall, rfl⟩ := CosetF.rebase_spec h
  have hli' : LinearIndependent ℚ src' := hC'.linearIndependent
  have hP'P : P' * P = 1 := by
    apply colComb_injective hli'
    rw [← colComb_colComb, hP', hP, colComb_one]
  have hPP' : P * P' = 1 := mul_eq_one_comm.1 hP'P
  have hrep : colComb (colComb C.rep P) P' = C.rep := by
    rw [colComb_colComb, hPP', colComb_one]
  refine ⟨?_, fun i j => ?_, fun g hg => ?_⟩
  · rw [← hP']
    exact linearIndependent_colComb hli' hPP'
  · have h1 := hC'.form_rep
    rw [← hrep, ← hP', form_colComb_colComb, form_colComb_colComb]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [h1 k l]
  · obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 (hall g hg)
    have hrat := conjGL?_spec hg'
    have hmem : g' ∈ (⟨C.d, src', colComb C.rep P, C.gens.filterMap (conjGL? P P')⟩ :
        CosetF n n').gens := List.mem_filterMap.2 ⟨g, hg, hg'⟩
    have hiso := hC'.isQIsometry g' hmem
    rw [CosetF.isQIsometry_iff_form_srcImage] at hiso ⊢
    -- `g (src i) = (g' (src' P'))`, through the inverse change of basis
    have himg : C.srcImage g = colComb ((⟨C.d, src', colComb C.rep P,
        C.gens.filterMap (conjGL? P P')⟩ : CosetF n n').srcImage g') P' := by
      rw [CosetF.srcImage_eq_colComb, CosetF.srcImage_eq_colComb]
      show colComb C.src (ratMat g.1) = colComb (colComb src' (ratMat g'.1)) P'
      rw [hrat, colComb_colComb, ← hP', colComb_colComb]
      congr 1
      calc P' * ratMat g.1 = P' * ratMat g.1 * (P * P') := by rw [hPP', Matrix.mul_one]
        _ = P' * ratMat g.1 * P * P' := by simp only [Matrix.mul_assoc]
    intro i j
    rw [himg, form_colComb_colComb, ← hP', form_colComb_colComb]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hiso k l]

/-- The basis of a coset rebased to a list is that list. -/
theorem answerHt_ofFn_src_rebaseList {S : List (Vec n)} (h : C.rebaseList S = some C') :
    List.ofFn C'.src = S := by
  unfold CosetF.rebaseList at h
  split_ifs at h with hd
  obtain ⟨P, P', -, -, -, rfl⟩ := CosetF.rebase_spec h
  show List.ofFn (fun i => S.get (Fin.cast hd i)) = S
  rw [List.ofFn_congr hd]
  simp only [Fin.cast_cast, Fin.cast_eq_self, List.ofFn_get]

/-- Rebasing to a list keeps the rank and the generator count. -/
theorem answerHt_rebaseList_d_gens {S : List (Vec n)} (h : C.rebaseList S = some C') :
    C'.d = C.d ∧ C'.gens.length = C.gens.length := by
  unfold CosetF.rebaseList at h
  split_ifs at h with hd
  refine ⟨?_, answerHt_length_gens_rebase h⟩
  obtain ⟨P, P', -, -, -, rfl⟩ := CosetF.rebase_spec h
  rfl

/-- Rebasing to a list is reversible on validity. -/
theorem answerHt_valid_of_rebaseList {S : List (Vec n)} (h : C.rebaseList S = some C')
    (hC' : C'.Valid G G') : C.Valid G G' := by
  unfold CosetF.rebaseList at h
  split_ifs at h with hd
  exact answerHt_valid_of_rebase h hC'

end Counts

/-! ### The reference bases of the answers -/

section Shape

variable {n n' : ℕ}

/-- **The reference basis of a lattice answer** (Algorithm 1.1, lines 15–19: Lemma 3 at every level
of the projection chain): the integral bases `spanBasis H X(Kᵢ)` of the shells of the chain of
`B` (with fuel `fuel`), in order, concatenated. -/
def chainSrcF (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) (fuel : ℕ)
    (B : List (Vec n)) : List (Vec n) :=
  (shellChainF H O G fuel B).flatMap fun p => spanBasis H p.1

/-- The points of the shells of the projection chain of `B` (with fuel `fuel`), concatenated. -/
def chainPtsF (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) (fuel : ℕ)
    (B : List (Vec n)) : List (Vec n) :=
  (shellChainF H O G fuel B).flatMap Prod.fst

variable (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)

/-- With no fuel, the reference basis is empty. -/
@[simp]
theorem chainSrcF_zero (B : List (Vec n)) : chainSrcF H O G 0 B = [] := rfl

/-- The empty basis has the empty reference basis. -/
@[simp]
theorem chainSrcF_succ_nil (fuel : ℕ) : chainSrcF H O G (fuel + 1) [] = [] := rfl

/-- One level of the chain: the integral basis of the shell, then the deeper levels. -/
theorem chainSrcF_succ_cons (fuel : ℕ) (x : Vec n) (xs : List (Vec n)) :
    chainSrcF H O G (fuel + 1) (x :: xs) =
      spanBasis H (shellOf O G (x :: xs)) ++ chainSrcF H O G fuel (quotientF H O G (x :: xs)) := by
  simp only [chainSrcF, shellChainF, List.flatMap_cons]

/-- With no fuel, there are no chain points. -/
@[simp]
theorem chainPtsF_zero (B : List (Vec n)) : chainPtsF H O G 0 B = [] := rfl

/-- The empty basis has no chain points. -/
@[simp]
theorem chainPtsF_succ_nil (fuel : ℕ) : chainPtsF H O G (fuel + 1) [] = [] := rfl

/-- One level of the chain: the points of the shell, then the deeper levels. -/
theorem chainPtsF_succ_cons (fuel : ℕ) (x : Vec n) (xs : List (Vec n)) :
    chainPtsF H O G (fuel + 1) (x :: xs) =
      shellOf O G (x :: xs) ++ chainPtsF H O G fuel (quotientF H O G (x :: xs)) := by
  simp only [chainPtsF, shellChainF, List.flatMap_cons]

variable {H O G}

/-- **The shape of a lattice answer**: if every executed finite call of the chain recursion that
returns a coset returns one over the integral basis `spanBasis H X` of its shell, the chain
recursion returns a coset over `chainSrcF H O G fuel B` (the product bases of Lemma 3, level by
level; the filters of Theorem 2 keep the basis). -/
theorem ofFn_src_latticeChainF (F : PointFilter)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ) :
    ∀ (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n')) (C : CosetF n n'),
      (∀ p ∈ latticeChainCallsF H O S G G' D fuel B B', ∀ C₁ : CosetF n n',
        S D p.1.1 p.1.2 p.2.1 p.2.2 = some C₁ → List.ofFn C₁.src = spanBasis H p.1.1) →
      latticeChainF F H O S G G' D fuel B B' = some C → List.ofFn C.src = chainSrcF H O G fuel B
  | 0, B, B', C, _, h => by
    rw [latticeChainF_zero] at h
    cases h
    rfl
  | fuel + 1, [], [], C, _, h => by
    rw [latticeChainF_succ_nil_nil] at h
    cases h
    rfl
  | fuel + 1, [], y :: ys, C, _, h => by
    rw [latticeChainF_succ_nil_left F H O S G G' D fuel (List.cons_ne_nil y ys)] at h
    cases h
  | fuel + 1, x :: xs, [], C, _, h => by
    rw [latticeChainF_succ_nil_right F H O S G G' D fuel (List.cons_ne_nil x xs)] at h
    cases h
  | fuel + 1, x :: xs, y :: ys, C, hS, h => by
    rw [latticeChainF_succ_of_ne_nil F H O S G G' D fuel (List.cons_ne_nil x xs)
      (List.cons_ne_nil y ys)] at h
    rw [latticeChainCallsF_succ_of_ne_nil H O S G G' D fuel (List.cons_ne_nil x xs)
      (List.cons_ne_nil y ys)] at hS
    by_cases hsig : sigF H O G (x :: xs) = sigF H O G' (y :: ys)
    · rw [ite_eq_left hsig] at h hS
      unfold liftF at h
      obtain ⟨C₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨C₂, h₂, h⟩ := Option.bind_eq_some_iff.1 h
      unfold latticeFilterF at h
      obtain ⟨⟨r, gs⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h
      have e₁ := hS _ List.mem_cons_self C₁ h₁
      simp only [h₁, Option.isSome_some, ↓reduceIte] at hS
      have e₂ := ofFn_src_latticeChainF F S G' D fuel _ _ C₂
        (fun p hp => hS p (List.mem_cons_of_mem _ hp)) h₂
      show List.ofFn (Fin.append C₁.src C₂.src) = _
      rw [List.ofFn_fin_append, e₁, e₂, chainSrcF_succ_cons]
    · rw [ite_eq_right hsig] at h
      cases h

/-- A merge (Lemma 17) returns the merge of one of the given cosets with the others. -/
theorem answerHt_merge_eq_some {O' : MembershipOracle} {l : List (CosetF n n')}
    {C : CosetF n n'} (h : CosetF.merge O' l = some C) :
    ∃ C₀ Ds, C₀ ∈ l ∧ C = C₀.mergeWith O' Ds := by
  cases l with
  | nil => exact absurd h (by simp)
  | cons C₀ Ds =>
    rw [CosetF.merge_cons] at h
    cases h
    exact ⟨C₀, Ds, List.mem_cons_self, rfl⟩

/-- The center of a singleton is its point. -/
private theorem answerHt_center_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) : center ({x} : Finset E) = x := by
  rw [center_eq_of_mem (Finset.mem_singleton_self x)]
  have hbot : direction ({x} : Finset E) = ⊥ := by
    rw [direction, Finset.coe_singleton, vectorSpan_singleton]
  have hmem := le_of_eq hbot (starProjection_apply_mem (direction ({x} : Finset E)) x)
  rw [(Submodule.mem_bot ℝ).1 hmem, sub_zero]

/-- **A small centered configuration has the empty integral basis**: for `|X| ≤ 1` with center `0`
(the base case of Step 1), `spanBasis H X = []`. -/
theorem answerHt_spanBasis_eq_nil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (H : HermiteOracle) {b : Fin n → E} (hbli : LinearIndependent ℝ b)
    {X : List (Vec n)} (hX : X.length ≤ 1) (hc : center (X.map (realize b)).toFinset = 0) :
    spanBasis H X = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [length_spanBasis_eq_finrank_span_toFinset H hbli X]
  match X, hX with
  | [], _ => simp
  | [x], _ =>
    have hs : (([x].map (realize b)).toFinset : Finset E) = {realize b x} := by simp
    have hx : realize b x = 0 := by
      rw [hs, answerHt_center_singleton] at hc
      exact hc
    simp [hx]

variable {SO : ShrunkSubspaceOracle} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {HO : HermiteOracle} {GO : GraphIsoOracle} {G' : Matrix (Fin n') (Fin n') ℚ}
  {X : List (Vec n)} {X' : List (Vec n')} {C : CosetF n n'}

/-- The shape of the base cases of Step 1. -/
theorem answerHt_ofFn_src_baseCaseF (hsmall : X.length ≤ 1 → spanBasis HO X = [])
    (h : baseCaseF GO HO G G' X X' = some C) : List.ofFn C.src = spanBasis HO X := by
  unfold baseCaseF at h
  by_cases h₁ : X.length ≠ X'.length
  · rw [ite_eq_left h₁] at h
    cases h
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : X.length ≤ 1
    · rw [ite_eq_left h₂] at h
      cases h
      rw [hsmall h₂]
      rfl
    · rw [ite_eq_right h₂] at h
      obtain ⟨⟨σ, S⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact List.ofFn_get _

/-- The shape of Step 3 (rebased to `spanBasis H X`). -/
theorem answerHt_ofFn_src_step3F {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {W : List (Vec n)} {W' : List (Vec n')} (h : step3F PF HO L G G' X X' W W' = some C) :
    List.ofFn C.src = spanBasis HO X := by
  unfold step3F at h
  obtain ⟨C₁, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨C₂, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact answerHt_ofFn_src_rebaseList h

/-- The shape of Step 4 (rebased to `spanBasis H X`). -/
theorem answerHt_ofFn_src_step4F {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {W : List (Vec n)} {W' : List (Vec n')} (h : step4F BS PF MO HO S L G G' X X' W W' = some C) :
    List.ofFn C.src = spanBasis HO X := by
  unfold step4F step4WithF at h
  obtain ⟨C₁, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨D, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact answerHt_ofFn_src_rebaseList h

/-- The shape of a coset `C_w` of Step 5 (rebased to `spanBasis H X`). -/
theorem answerHt_ofFn_src_tupleCosetF {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {rho2 rho2' s s' : ℚ} {Mt : Vec n → Vec n' → Option (CosetF n n')} {zs : List (Vec n)}
    {ws : List (Vec n')} (h : tupleCosetF PF MO HO L G G' X X' rho2 rho2' s s' Mt zs ws = some C) :
    List.ofFn C.src = spanBasis HO X := by
  unfold tupleCosetF at h
  split_ifs at h
  obtain ⟨Gw, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Lw, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact answerHt_ofFn_src_rebaseList h

/-- The shape of Step 5 (a merge of cosets over `spanBasis H X`). -/
theorem answerHt_ofFn_src_step5F {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {rho2 rho2' : ℚ} (h : step5F PF MO HO S L G G' X X' rho2 rho2' = some C) :
    List.ofFn C.src = spanBasis HO X := by
  unfold step5F step5WithF at h
  obtain ⟨C₀, Ds, hC₀, rfl⟩ := answerHt_merge_eq_some h
  obtain ⟨ws, -, hws⟩ := List.mem_filterMap.1 hC₀
  have e := answerHt_ofFn_src_tupleCosetF hws
  exact e

/-- **The shape of a finite answer**: every coset returned by one step of `Shell_D(X, X')` is over
the integral basis `spanBasis H X` of `ℤX` (for `|X| ≤ 1` this needs `spanBasis H X = []`, which
holds for centered configurations, `answerHt_spanBasis_eq_nil`). This is structural: no
correctness of the recursive calls is used. -/
theorem ofFn_src_shellStepF {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')} {D : ℕ} {ρ ρ' : ℚ}
    (hsmall : X.length ≤ 1 → spanBasis HO X = [])
    (h : shellStepF SO PF BS MO HO GO S L G G' D X ρ X' ρ' = some C) :
    List.ofFn C.src = spanBasis HO X := by
  rcases hbr : branchF SO HO D G G' X X' ρ ρ' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
  · rw [shellStepF_of_reject PF BS MO HO GO SO G G' hbr] at h
    cases h
  · rw [shellStepF_of_trivial PF BS MO HO GO SO G G' hbr] at h
    exact answerHt_ofFn_src_baseCaseF hsmall h
  · rw [shellStepF_of_gramGraph PF BS MO HO GO SO G G' hbr] at h
    exact answerHt_ofFn_src_baseCaseF hsmall h
  · rw [shellStepF_of_cut3 PF BS MO HO GO SO G G' hbr] at h
    exact answerHt_ofFn_src_step3F h
  · rw [shellStepF_of_cut4 PF BS MO HO GO SO G G' hbr] at h
    exact answerHt_ofFn_src_step4F h
  · rw [shellStepF_of_stars PF BS MO HO GO SO G G' hbr] at h
    exact answerHt_ofFn_src_step5F h

end Shape

/-! ### The executed calls have enough fuel -/

section Exec

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
  {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The hypotheses of Proposition 2 at a call** (those of `recursionF_spec`), for the call of a
request with fuel `k`: a lattice request `L(ℤB, ℤB')` on independent bases with
`fuelBound |B| ≤ k`; a shell request `Shell_D(X, X')` under the standing hypotheses
`ShellCallInv`, with `d = dim ⟨X⟩ ≤ D` and `finiteFuelBound D d ≤ k`. -/
def ExecCallOK (b : Fin n → E) (b' : Fin n' → E) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : ℕ → Req n n' → Prop
  | k, .lattice B B' => LinearIndependent ℚ B.get ∧ LinearIndependent ℚ B'.get ∧
      fuelBound B.length ≤ k
  | k, .shell D X ρ X' ρ' => ShellCallInv b b' G G' X ρ X' ρ' ∧
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D ∧
      finiteFuelBound D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E))) ≤ k

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- `ExecCallOK` at a lattice request. -/
theorem execCallOK_lattice {k : ℕ} {B : List (Vec n)} {B' : List (Vec n')} :
    ExecCallOK b b' G G' k (.lattice B B') ↔
      LinearIndependent ℚ B.get ∧ LinearIndependent ℚ B'.get ∧ fuelBound B.length ≤ k :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- `ExecCallOK` at a shell request. -/
theorem execCallOK_shell {k D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} :
    ExecCallOK b b' G G' k (.shell D X ρ X' ρ') ↔
      ShellCallInv b b' G G' X ρ X' ρ' ∧
        Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D ∧
        finiteFuelBound D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E))) ≤ k :=
  Iff.rfl

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)

/-- **The fuel suffices along the executed recursion** (the induction step of Proposition 2,
`recursionF_spec`, read along the machine's calls): the requests issued by an executed call with
fuel `k + 1` meeting `ExecCallOK` meet it with fuel `k`. The children are those of
`ReachedReq.of_execCall_lipMachine`: the chain shells of a lattice call, and by the branch of
Steps 1–2 the lattice calls of Step 3, the label lattice and centered fibers of Step 4, and the
centered levels and star lattices of Step 5. -/
theorem ExecCallOK.child (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {k' : ℕ} {r' r'' : Req n n'}
    (h : ExecCallOK b b' G G' (k' + 1) r')
    (hr : r'' ∈ Machine.execCalls (lipMachine PF BS MO HO VO GO SO G G')
      (lipMachineBound HO SO G G') (machineSpec PF BS MO HO VO GO SO G G') k' r') :
    ExecCallOK b b' G G' k' r'' := by
  have hr' : r'' ∈ (Machine.dispatchCo (latticeCo PF HO VO G G')
      (shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G'))).callsOf
      (Machine.fuelRec (machineSpec PF BS MO HO VO GO SO G G') k')
      (Machine.dispatchBound (fun a => a.1.length)
        (shellCoBound HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G'))) r' := hr
  cases r' with
  | lattice B B' =>
    obtain ⟨hB, hB', hf⟩ := execCallOK_lattice.1 h
    rw [Machine.dispatchCo_callsOf_lattice, latticeCo_callsOf] at hr'
    obtain ⟨⟨⟨X, q⟩, ⟨X', q'⟩⟩, he, rfl⟩ := List.mem_map.1 hr'
    have hz := (latticeStepCallsF_isPrefix HO VO _ G G' B B').subset he
    obtain ⟨hp1, hp2⟩ := List.of_mem_zip hz
    obtain ⟨B₀, hB₀, hB₀ne, hB₀len, he₁⟩ :=
      exists_of_mem_shellChainF HO VO hQ hb hbQ hbli hB hp1
    obtain ⟨B₀', hB₀', -, -, he₂⟩ := exists_of_mem_shellChainF HO VO hQ' hb' hbQ' hbli' hB' hp2
    simp only [Prod.mk.injEq] at he₁ he₂
    obtain ⟨rfl, rfl⟩ := he₁
    obtain ⟨rfl, rfl⟩ := he₂
    have hd := (finrank_span_shellOf_le VO hb hbli hB₀).trans hB₀len
    show ExecCallOK b b' G G' k' (.shell B.length _ _ _ _)
    refine execCallOK_shell.2 ⟨shellCallInv_shellOf VO hb hb' hbli hbli' hB₀ hB₀' hB₀ne, hd, ?_⟩
    have := finiteFuelBound_add_one_le hd
    dsimp only
    omega
  | shell D X ρ X' ρ' =>
    obtain ⟨hinv, hdim, hf⟩ := execCallOK_shell.1 h
    rw [Machine.dispatchCo_callsOf_shell] at hr'
    rcases hbr : branchF SO HO D G G' X X' ρ ρ' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
    · simp [shellCo_callsOf, hbr] at hr'
    · simp [shellCo_callsOf, hbr] at hr'
    · simp [shellCo_callsOf, hbr] at hr'
    all_goals
      have hne : branchF SO HO D G G' X X' ρ ρ' ≠ .reject := by
        rw [hbr]
        exact fun h => by cases h
      have hnl : ¬(branchF SO HO D G G' X X' ρ ρ').IsLeaf := by
        rw [hbr]
        exact id
      have hp := branchTestsPass_of_branchF hne hnl
      obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
        List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
      have hρ : Real.sqrt (ρ : ℝ) ^ 2 = ρ :=
        sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hinv.form_eq hx₀)
    · -- Step 3: the section and projection lattices
      obtain ⟨hd1, hr1, hr2⟩ := step3_ranks_of_branchF_eq_cut3 SO HO hQ hb hbQ hbli hb' hbli'
        hinv.nodup hinv.nodup' hρ hbr
      simp only [shellCo_callsOf, hbr] at hr'
      rw [step3Co_callsOf] at hr'
      rcases List.mem_cons.1 hr' with rfl | hr''
      · refine execCallOK_lattice.2 ⟨linearIndependent_sectionBasis HO G _ W,
          linearIndependent_sectionBasis HO G' _ W', ?_⟩
        have := fuelBound_add_one_le hdim hd1 hr1.le
        omega
      · split_ifs at hr'' with hsome
        · rw [List.mem_singleton] at hr''
          subst hr''
          refine execCallOK_lattice.2 ⟨linearIndependent_projBasis HO G _ W,
            linearIndependent_projBasis HO G' _ W', ?_⟩
          have := fuelBound_add_one_le hdim hd1 hr2.le
          omega
        · exact absurd hr'' List.not_mem_nil
    · -- Step 4: the label lattice and the centered fibers
      obtain ⟨hd1, hr4, hfib⟩ := step4_ranks_of_branchF_eq_cut4 SO HO hQ hQ' hb hb' hbQ hbQ' hbli
        hbli' hinv.nodup hinv.nodup' hρ hbr
      simp only [shellCo_callsOf, hbr] at hr'
      rw [step4Co_callsOf] at hr'
      rcases List.mem_append.1 hr' with hl | hfb
      · rw [List.mem_singleton] at hl
        subst hl
        refine execCallOK_lattice.2 ⟨linearIndependent_spanBasis HO _,
          linearIndependent_spanBasis HO _, ?_⟩
        have := fuelBound_add_one_le (r := (step4LatticeArgsF HO G G' X X' W W').1.length) hdim
          hd1 (by omega)
        omega
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hfb
        have hlt := hfib p
        refine execCallOK_shell.2 ⟨shellCallInv_centeredF hQ hQ' hb hb' hbQ hbQ'
          (hinv.nodup.filter _) (hinv.nodup'.filter _)
          (fun x hx => hinv.form_eq x (List.mem_filter.1 hx).1)
          (fun x hx => hinv.form_eq' x (List.mem_filter.1 hx).1), by omega, ?_⟩
        have := finiteFuelBound_lt (D := D) hlt
        omega
    · -- Step 5: the centered levels and the star lattices
      obtain ⟨hd1, hr5, hlev⟩ := step5_ranks_of_branchF_eq_stars SO HO hQ hQ' hb hb' hbQ hbQ' hbli
        hbli' hinv.nodup hinv.nodup' hρ hinv.form_eq hbr
      simp only [shellCo_callsOf, hbr] at hr'
      rw [step5Co_callsOf] at hr'
      rcases List.mem_append.1 hr' with hl | hs
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        have hlt := hlev q hq
        refine execCallOK_shell.2 ⟨shellCallInv_centeredF hQ hQ' hb hb' hbQ hbQ'
          (nodup_levelF hinv.nodup _ _) (nodup_levelF hinv.nodup' _ _)
          (fun x hx => hinv.form_eq x (mem_levelF.1 hx).1)
          (fun x hx => hinv.form_eq' x (mem_levelF.1 hx).1), by omega, ?_⟩
        have := finiteFuelBound_lt (D := D) hlt
        omega
      · obtain ⟨ws, -, rfl⟩ := List.mem_map.1 hs
        refine execCallOK_lattice.2 ⟨linearIndependent_projBasis HO G _ _,
          linearIndependent_projBasis HO G' _ _, ?_⟩
        have := fuelBound_add_one_le
          (r := (step5LatticeArgsF HO G G' X X' ρ ρ' (greedyPivotsF G X ρ) ws).1.length)
          hdim hd1 (by have := hr5 ws; omega)
        omega

/-- **Every executed call has enough fuel**: below a call meeting `ExecCallOK`, every executed
call of `lipMachine` meets `ExecCallOK` with its own fuel. -/
theorem ExecCallOK.of_execCall (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {k : ℕ} {r : Req n n'} (hr : ExecCallOK b b' G G' k r)
    {k' : ℕ} {r' : Req n n'}
    (h : Machine.ExecCall (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
      (machineSpec PF BS MO HO VO GO SO G G') k r k' r') :
    ExecCallOK b b' G G' k' r' := by
  induction h with
  | root => exact hr
  | child _ hr' ih => exact ih.child PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli' hr'

end Exec

/-! ### Where the images of the reference basis lie -/

section Images

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- An isometry carrying `S` onto `S'` maps the lattice generated by `S` into the one generated by
`S'`. -/
theorem answerHt_apply_mem_closure {V V' : Submodule ℝ E} (u : SubIso V V') {S S' : Set E}
    (h : u '' S = S') {x : E} (hx : x ∈ AddSubgroup.closure S) :
    u x ∈ AddSubgroup.closure S' := by
  have h1 := AddSubgroup.mem_map_of_mem u.toLinearMap.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at h1
  have h2 : (u.toLinearMap.toAddMonoidHom : E → E) '' S = S' := h
  rw [h2] at h1
  exact h1

/-- A lattice lies in the real span of its generators. -/
theorem answerHt_mem_span_of_mem_closure {S : Set E} {x : E} (hx : x ∈ AddSubgroup.closure S) :
    x ∈ span ℝ S :=
  (AddSubgroup.closure_le (K := (span ℝ S).toAddSubgroup)).2 (fun _ hy => subset_span hy) hx

/-- A rational vector realized in the lattice generated by realized vectors of a list lies in the
integer span of the list (for an independent realization). -/
theorem answerHt_mem_span_int_of_realize_mem (hbli' : LinearIndependent ℝ b')
    {T : List (Vec n')} {y : Vec n'} (h : realize b' y ∈ latticeOf b' T) :
    y ∈ span ℤ {x | x ∈ T} := by
  rw [latticeOf_eq_map] at h
  obtain ⟨z, hz, hzy⟩ := AddSubgroup.mem_map.1 h
  rw [coe_realizeHom] at hzy
  rw [← realize_injective hbli' hzy]
  exact hz

/-- **The images of the reference basis under the elements of a valid coset**: if every isometry of
the realized set `T` sends the realized reference basis into `S`, so do all the maps `a ∘ g`
(`g ∈ ⟨gens⟩`): each is realized by an isometry of `T`. -/
theorem answerHt_realize_image_mem [FiniteDimensional ℝ E]
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    {C : CosetF n n'} (hC : C.Valid G G') {V V' : Submodule ℝ E} {T : Set (SubIso V V')}
    (hR : C.Realizes b b' V V' T) {S : Set E}
    (hS : ∀ u ∈ T, ∀ i, u (realize b (C.src i)) ∈ S) {g : GL (Fin C.d) ℤ} (hg : g ∈ C.group)
    (i : Fin C.d) : realize b' (C.image g i) ∈ S := by
  obtain ⟨rfl, rfl, hT⟩ := hR
  obtain ⟨u, hu⟩ := CosetF.exists_isoOf hb hb' hC (CosetF.isQIsometry_of_mem_group hC hg)
  rw [← hu i]
  exact hS u ((hT u).2 ⟨g, hg, hu⟩) i

/-- **The images of a finite answer** lie in the integer span of the target configuration: for a
valid coset over `spanBasis H X` realizing `Iso(X, X')`, every image `(a ∘ g)(src i)` (`g ∈ G`)
lies in `ℤX'` (an isometry carrying `X` onto `X'` carries `ℤX` onto `ℤX'`). -/
theorem answerHt_image_mem_span_of_pointTransporter [FiniteDimensional ℝ E] [DecidableEq E]
    (H : HermiteOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli' : LinearIndependent ℝ b')
    {X : List (Vec n)} {X' : List (Vec n')} {C : CosetF n n'} (hC : C.Valid G G')
    (hsrc : List.ofFn C.src = spanBasis H X)
    (hR : C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))
      (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset))
    {g : GL (Fin C.d) ℤ} (hg : g ∈ C.group) (i : Fin C.d) :
    C.image g i ∈ span ℤ {x | x ∈ X'} := by
  refine answerHt_mem_span_int_of_realize_mem hbli' (answerHt_realize_image_mem hb hb' hC hR
    (fun u hu k => ?_) hg i)
  have hk : C.src k ∈ spanBasis H X := by
    rw [← hsrc]
    exact List.mem_ofFn.2 ⟨k, rfl⟩
  have h1 : realize b (C.src k) ∈ AddSubgroup.closure
      (((X.map (realize b)).toFinset : Finset E) : Set E) := by
    have := realize_mem_latticeOf b hk
    rwa [latticeOf_spanBasis, latticeOf, ← coe_toFinset_map_realize] at this
  have h2 := answerHt_apply_mem_closure u hu h1
  have e : AddSubgroup.closure (((X'.map (realize b')).toFinset : Finset E) : Set E) =
      latticeOf b' X' := by
    rw [coe_toFinset_map_realize]
    rfl
  rw [← e]
  exact h2

variable [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
  {Q Q' : Submodule ℚ E}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The realized shell generates the lattice of the shortest shell. -/
theorem answerHt_latticeOf_shellOf (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) :
    latticeOf b (shellOf O G B) =
      AddSubgroup.closure (shortestShell (latticeOf b B) hK : Set E) := by
  rw [latticeOf, ← coe_toFinset_map_realize, toFinset_map_realize_shellOf O hb hbli hB hK]

/-- The reference basis of a lattice answer lies in the real span of the lattice. -/
theorem answerHt_realize_mem_latticeSpan_of_mem_chainSrcF (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) :
    ∀ (fuel : ℕ) (B : List (Vec n)), LinearIndependent ℚ B.get →
      ∀ x ∈ chainSrcF H O G fuel B, realize b x ∈ latticeSpan (latticeOf b B)
  | 0, B, _, x, hx => by simp at hx
  | fuel + 1, [], _, x, hx => by simp at hx
  | fuel + 1, y :: ys, hB, x, hx => by
    have hK := locallyFinite_latticeOf hQ hbQ (y :: ys)
    rw [chainSrcF_succ_cons] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have h1 := realize_mem_latticeOf b hx
      rw [latticeOf_spanBasis, answerHt_latticeOf_shellOf O hb hbli hB hK] at h1
      exact shellSpan_le _ hK (answerHt_mem_span_of_mem_closure h1)
    · have h1 := answerHt_realize_mem_latticeSpan_of_mem_chainSrcF H O hQ hb hbQ hbli fuel _
        (linearIndependent_quotientF H O G (y :: ys)) x hx
      rw [latticeOf_quotientF H O hQ hb hbQ hbli hB hK] at h1
      have hsup := sup_span_projAway (shellSpan_le (latticeOf b (y :: ys)) hK)
      exact hsup.le (Submodule.mem_sup_right h1)

/-- **The images of the reference basis of a lattice answer** (Lemma 3 at every level of the
projection chain): every isometry `u ∈ Iso(ℤB, ℤB')` sends the realized reference basis
`chainSrcF H O G fuel B` into the lattice generated by the target chain shells
`chainPtsF H O G' fuel B'` (at level `i`, `u` restricts to an element of `Iso(X(Kᵢ), X(K'ᵢ))` on
the shell span and to an element of `Iso(Jᵢ, J'ᵢ)` on its complement). -/
theorem answerHt_apply_mem_latticeOf_chainPtsF (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') :
    ∀ (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get → ∀ (K K' : AddSubgroup E), latticeOf b B = K →
      latticeOf b' B' = K' → ∀ u ∈ latticeTransporter K K', ∀ x ∈ chainSrcF H O G fuel B,
        u (realize b x) ∈ latticeOf b' (chainPtsF H O G' fuel B')
  | 0, B, B', _, _, K, K', _, _, u, _, x, hx => by simp at hx
  | fuel + 1, [], B', _, _, K, K', _, _, u, _, x, hx => by simp at hx
  | fuel + 1, y :: ys, [], hB, hB', K, K', hKB, hKB', u, hu, x, hx => by
    subst hKB hKB'
    rw [latticeTransporter_eq_empty_of_length_ne hbli hbli' hB hB' (by simp)] at hu
    exact absurd hu (Set.notMem_empty u)
  | fuel + 1, y :: ys, y' :: ys', hB, hB', K, K', hKB, hKB', u, hu, x, hx => by
    subst hKB hKB'
    have hK := locallyFinite_latticeOf hQ hbQ (y :: ys)
    have hK' := locallyFinite_latticeOf hQ' hbQ' (y' :: ys')
    obtain ⟨⟨f, hf, g, hg, hfg⟩, -⟩ := (mem_latticeTransporter_iff hK hK' u).1 hu
    have hVK := shellSpan_le (latticeOf b (y :: ys)) hK
    have horth := isOrtho_latticeSpan_projAway hVK
    rw [chainPtsF_succ_cons]
    rw [chainSrcF_succ_cons] at hx
    rcases List.mem_append.1 hx with hx | hx
    · -- the shell level: `u = f` on the shell span
      have h1 := realize_mem_latticeOf b hx
      rw [latticeOf_spanBasis, answerHt_latticeOf_shellOf O hb hbli hB hK] at h1
      have hmem : realize b x ∈ shellSpan (latticeOf b (y :: ys)) hK :=
        answerHt_mem_span_of_mem_closure h1
      have hg0 : g (realize b x) = 0 := g.vanish (isOrtho_iff_le.1 horth hmem)
      rw [hfg, hg0, add_zero]
      have h2 := answerHt_apply_mem_closure f hf h1
      rw [← answerHt_latticeOf_shellOf O hb' hbli' hB' hK'] at h2
      refine AddSubgroup.closure_mono ?_ h2
      exact Set.image_mono fun z hz => List.mem_append_left _ hz
    · -- the deeper levels: `u = g` on the span of `J`
      have hJ := latticeOf_quotientF H O hQ hb hbQ hbli hB hK
      have hJ' := latticeOf_quotientF H O hQ' hb' hbQ' hbli' hB' hK'
      have hmem := answerHt_realize_mem_latticeSpan_of_mem_chainSrcF H O hQ hb hbQ hbli fuel _
        (linearIndependent_quotientF H O G (y :: ys)) x hx
      rw [hJ] at hmem
      have hf0 : f (realize b x) = 0 := f.vanish (isOrtho_iff_le.1 horth.symm hmem)
      rw [hfg, hf0, zero_add]
      have h2 := answerHt_apply_mem_latticeOf_chainPtsF H O hQ hQ' hb hb' hbQ hbQ' hbli hbli' fuel
        _ _ (linearIndependent_quotientF H O G (y :: ys))
        (linearIndependent_quotientF H O G' (y' :: ys')) _ _ hJ hJ' g hg x hx
      refine AddSubgroup.closure_mono ?_ h2
      exact Set.image_mono fun z hz => List.mem_append_right _ hz

end Images

/-! ### Heights of target vectors (the representative images) -/

section TargetHeights

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b' : Fin n' → E} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The entries of a vector of `ℤT` become integers after multiplication by `commonDen T`. -/
theorem answerHt_exists_int_of_mem_span {T : List (Vec n')} {y : Vec n'}
    (hy : y ∈ span ℤ {x | x ∈ T}) (k : Fin n') : ∃ z : ℤ, (commonDen T : ℚ) * y k = z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact ⟨intRows T i k, by rw [intRows_cast]; rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [Pi.add_apply, mul_add, ha, hc, Int.cast_add]⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨a * c, ?_⟩
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, ← hc]
    ring

/-- **Cauchy–Schwarz for the coordinates** (as in the proof of Theorem 2, against the dual basis):
for the Gram matrix `G'` of an independent family `b'`, `G'` is invertible and
`y_k² ≤ (G'⁻¹)_kk · yᵀ G' y`. -/
theorem answerHt_sq_apply_le (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli' : LinearIndependent ℝ b') (y : Vec n') (k : Fin n') :
    G'.det ≠ 0 ∧ y k ^ 2 ≤ G'⁻¹ k k * form G' y y := by
  have hgram : Matrix.gram ℝ b' = G'.map (Rat.castHom ℝ) := by
    ext i j
    rw [Matrix.gram_apply, hb', Matrix.map_apply, Rat.coe_castHom]
  have hdet : IsUnit (G'.map (Rat.castHom ℝ)).det :=
    hgram ▸ isUnit_det_gram_of_linearIndependent hbli'
  have hdet' : G'.det ≠ 0 := by
    intro h0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at hdet
    exact not_isUnit_zero hdet
  refine ⟨hdet', ?_⟩
  have hP : (G'⁻¹).map (Rat.castHom ℝ) * Matrix.gram ℝ b' = 1 := by
    rw [hgram, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet'),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h := sq_le_mul_norm_sq_of_mul_gram_eq_one hP (fun j => (y j : ℝ)) k
  have hr : ∑ j, (y j : ℝ) • b' j = realize b' y := rfl
  rw [hr, norm_sq_realize hb', Matrix.map_apply, Rat.coe_castHom] at h
  exact_mod_cast h

/-- The exponent of Cramer's bound for the entries of the inverse of a `d × d` matrix with entries
of height at most `H` (`abs_inv_apply_le_two_pow`). -/
def cramerExp (d H : ℕ) : ℕ := d * d + d * H + d * (d * d * H)

/-- **Heights of a vector of a lattice, from its norm** (the representative images): for an
independent family `b'` with Gram matrix `G'` (entries of height at most `hG`), a vector `y` of the
integer span of a list `T` (entries of height at most `hT`) with `ht (yᵀ G' y) ≤ f` has entries of
height at most `|T| n' hT + cramerExp n' hG + f + 2`: the denominators divide `commonDen T`
(`≤ 2^{|T| n' hT}`), and `|y_k|² ≤ (G'⁻¹)_kk yᵀ G' y ≤ 2^{cramerExp n' hG + f}`. -/
theorem answerHt_ht_apply_le_of_mem_span (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli' : LinearIndependent ℝ b') {T : List (Vec n')} {hT : ℕ}
    (hTH : ∀ x ∈ T, ∀ k, ht (x k) ≤ hT) {hG : ℕ} (hGH : ∀ i j, ht (G' i j) ≤ hG) {y : Vec n'}
    (hy : y ∈ span ℤ {x | x ∈ T}) {f : ℕ} (hf : ht (form G' y y) ≤ f) (k : Fin n') :
    ht (y k) ≤ T.length * n' * hT + cramerExp n' hG + f + 2 := by
  obtain ⟨hdet, hsq⟩ := answerHt_sq_apply_le hb' hbli' y k
  set E₁ := cramerExp n' hG with hE₁
  have hinv : |G'⁻¹ k k| ≤ 2 ^ E₁ := abs_inv_apply_le_two_pow hdet hGH k k
  have hform : |form G' y y| ≤ 2 ^ f :=
    (abs_le_two_pow_ht _).trans (pow_le_pow_right₀ (by norm_num) hf)
  have hy2 : y k ^ 2 ≤ 2 ^ (E₁ + f) := by
    calc y k ^ 2 ≤ G'⁻¹ k k * form G' y y := hsq
      _ ≤ |G'⁻¹ k k * form G' y y| := le_abs_self _
      _ = |G'⁻¹ k k| * |form G' y y| := abs_mul _ _
      _ ≤ 2 ^ E₁ * 2 ^ f := mul_le_mul hinv hform (abs_nonneg _) (by positivity)
      _ = 2 ^ (E₁ + f) := by rw [pow_add]
  have habs : |y k| ≤ 2 ^ (E₁ + f) := by
    rcases le_or_gt |y k| 1 with h1 | h1
    · exact h1.trans (one_le_pow₀ (by norm_num))
    · calc |y k| ≤ |y k| ^ 2 := by nlinarith [abs_nonneg (y k)]
        _ = y k ^ 2 := sq_abs _
        _ ≤ 2 ^ (E₁ + f) := hy2
  obtain ⟨z, hz⟩ := answerHt_exists_int_of_mem_span hy k
  set e₁ := T.length * n' * hT with he₁
  have hc : commonDen T ≤ 2 ^ e₁ := commonDen_le_two_pow hTH
  have hcpos : 0 < commonDen T := commonDen_pos T
  have hcq : (0 : ℚ) < commonDen T := by exact_mod_cast hcpos
  have hyk : y k = (z : ℚ) / (commonDen T : ℚ) := by
    rw [← hz]
    field_simp
  have hz' : (z.natAbs : ℚ) ≤ 2 ^ (e₁ + (E₁ + f)) := by
    have h1 : (z.natAbs : ℚ) = (commonDen T : ℚ) * |y k| := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← hz, abs_mul, abs_of_pos hcq]
    rw [h1, pow_add]
    exact mul_le_mul (by exact_mod_cast hc) habs (abs_nonneg _) (by positivity)
  have hzn : z.natAbs ≤ 2 ^ (e₁ + (E₁ + f)) := by exact_mod_cast hz'
  have hcn : commonDen T ≤ 2 ^ (e₁ + (E₁ + f)) :=
    hc.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
  rw [hyk]
  have := ht_intCast_div_natCast_le hzn hcpos hcn
  omega

variable {G : Matrix (Fin n) (Fin n) ℚ}

/-- The images of the reference basis under the elements of a valid coset have the squared norms
of the reference basis vectors. -/
theorem answerHt_form_image_self {C : CosetF n n'} (hC : C.Valid G G') {g : GL (Fin C.d) ℤ}
    (hg : g ∈ C.group) (i : Fin C.d) :
    form G' (C.image g i) (C.image g i) = form G (C.src i) (C.src i) := by
  rw [CosetF.form_image hC g i i, CosetF.isQIsometry_of_mem_group hC hg]
  rfl

end TargetHeights

/-! ### Generator counts of the answers of the steps -/

section GenCounts

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {SO : ShrunkSubspaceOracle} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {HO : HermiteOracle} {GO : GraphIsoOracle} {X : List (Vec n)} {X' : List (Vec n')}
  {C : CosetF n n'}

/-- The generators of the Gram-graph automorphism group found by the individualization search
(Step 1): at most `A²` (one per level and image). -/
theorem answerHt_length_autGens_le {A : ℕ} (O : GraphIsoOracle) (Γ : Fin A → Fin A → ℚ) :
    (autGens O Γ).length ≤ A * A := by
  unfold autGens
  rw [List.length_flatMap]
  have h : ∀ x ∈ (List.finRange A).map fun i =>
      (((List.finRange A).filter fun j => i ≤ j).filterMap (autRep O Γ i)).length, x ≤ A := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans
      (List.length_finRange).le)
  have h2 := List.sum_le_length_nsmul _ A h
  simpa using h2

/-- **Generators of the base cases of Step 1**: none for the zero-space map, at most `A²` (with
`A = |X|`) for the Gram-graph transporter. -/
theorem answerHt_length_gens_baseCaseF (h : baseCaseF GO HO G G' X X' = some C) :
    C.gens.length ≤ X.length * X.length := by
  unfold baseCaseF at h
  by_cases h₁ : X.length ≠ X'.length
  · rw [ite_eq_left h₁] at h
    cases h
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : X.length ≤ 1
    · rw [ite_eq_left h₂] at h
      cases h
      exact Nat.zero_le _
    · rw [ite_eq_right h₂] at h
      obtain ⟨⟨σ, S⟩, hS, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨σ₀, -, he⟩ := Option.map_eq_some_iff.1 hS
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact (length_gens_pointCoset_le HO).trans (answerHt_length_autGens_le GO _)

variable (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
include hb hbli

/-- **Generators of Step 3**: the point filter's output (Corollary 1), rebased; for a valid answer
and a pruned point filter, at most `⌊log₂ 3^{d²}⌋`. -/
theorem answerHt_length_gens_step3F (hPF : PF.Pruned)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')} {W : List (Vec n)}
    {W' : List (Vec n')} (h : step3F PF HO L G G' X X' W W' = some C) (hv : C.Valid G G') :
    C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
  unfold step3F at h
  obtain ⟨C₁, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨C₂, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨r, gs⟩, hrun, h⟩ := Option.bind_eq_some_iff.1 h
  have hv' := answerHt_valid_of_rebaseList h hv
  obtain ⟨hd, hlen⟩ := answerHt_rebaseList_d_gens h
  have hQ : ((C₁.prod C₂).gram G).PosDef := CosetF.posDef_gram hb hbli hv'.linearIndependent
  have key := hPF G G' (C₁.prod C₂) _ _ r gs hrun hQ hv'.isQIsometry
  rw [hlen, show C.d = (C₁.prod C₂).d from hd]
  exact key

omit hb hbli in
/-- The assembly of Lemma 18 returns the zero-space map or a merge (Lemma 17). -/
theorem answerHt_assemblyF_eq_some {Bs : BalancedSplit} {F : PointFilter} {O : MembershipOracle}
    {H : HermiteOracle} {fuel : ℕ} {I : AsmInst n n'} {D : CosetF n n'}
    (h : assemblyF Bs F O H fuel G G' I = some D) :
    D = zeroCosetF n n' ∨ ∃ (C₀ : CosetF n n') (Ds : List (CosetF n n')), D = C₀.mergeWith O Ds := by
  have hstep : ∀ rec : AsmInst n n' → Option (CosetF n n'), asmStep Bs F O H G G' rec I = some D →
      D = zeroCosetF n n' ∨
        ∃ (C₀ : CosetF n n') (Ds : List (CosetF n n')), D = C₀.mergeWith O Ds := by
    intro rec h
    unfold asmStep at h
    by_cases h₁ : I.pts.dedup.length ≠ I.pts'.dedup.length
    · rw [ite_eq_left h₁] at h
      cases h
    · rw [ite_eq_right h₁] at h
      by_cases h₂ : I.pts.dedup.length = 0
      · rw [ite_eq_left h₂] at h
        cases h
        exact Or.inl rfl
      · rw [ite_eq_right h₂] at h
        by_cases h₃ : I.w ≤ 1
        · rw [ite_eq_left h₃] at h
          unfold asmLeaf asmMerge at h
          obtain ⟨C₀, Ds, -, rfl⟩ := answerHt_merge_eq_some h
          exact Or.inr ⟨C₀, Ds, rfl⟩
        · rw [ite_eq_right h₃] at h
          unfold asmSplit asmMerge at h
          obtain ⟨C₀, Ds, -, rfl⟩ := answerHt_merge_eq_some h
          exact Or.inr ⟨C₀, Ds, rfl⟩
  cases fuel with
  | zero => exact hstep _ (by rw [← assemblyF_zero]; exact h)
  | succ k => exact hstep _ (by rw [← assemblyF_succ]; exact h)

/-- **Generators of Step 4**: Lemma 18's answer (a merge, Lemma 17), rebased; for a valid answer, at
most `⌊log₂ 3^{d²}⌋`. -/
theorem answerHt_length_gens_step4F {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {W : List (Vec n)} {W' : List (Vec n')} (h : step4F BS PF MO HO S L G G' X X' W W' = some C)
    (hv : C.Valid G G') : C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
  unfold step4F step4WithF at h
  obtain ⟨C₁, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.1 h
  have hvD := answerHt_valid_of_rebaseList h hv
  obtain ⟨hd, hlen⟩ := answerHt_rebaseList_d_gens h
  rw [hlen, show C.d = D.d from hd]
  rcases answerHt_assemblyF_eq_some hD with rfl | ⟨C₀, Ds, rfl⟩
  · exact Nat.zero_le _
  · exact answerHt_length_gens_mergeWith_le MO hvD (CosetF.posDef_gram hb hbli hvD.linearIndependent)

/-- **Generators of Step 5**: the merge of the cosets `C_w` (Lemma 17); for a valid answer, at most
`⌊log₂ 3^{d²}⌋`. -/
theorem answerHt_length_gens_step5F {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {rho2 rho2' : ℚ} (h : step5F PF MO HO S L G G' X X' rho2 rho2' = some C)
    (hv : C.Valid G G') : C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
  unfold step5F step5WithF at h
  obtain ⟨C₀, Ds, -, rfl⟩ := answerHt_merge_eq_some h
  exact answerHt_length_gens_mergeWith_le MO hv (CosetF.posDef_gram hb hbli hv.linearIndependent)

/-- **Generators of a finite answer** (one step of `Shell_D(X, X')`), for a pruned point filter and
a valid answer: at most `|X|²` in the base case of Step 1 (Gram-graph generators), and at most
`⌊log₂ 3^{d²}⌋` in Steps 3–5 (pruned by the point filter or by the merge of Lemma 17). No
correctness of the recursive calls is used beyond the validity of the answer. -/
theorem length_gens_shellStepF_le (hPF : PF.Pruned)
    {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')} {D : ℕ} {ρ ρ' : ℚ}
    (h : shellStepF SO PF BS MO HO GO S L G G' D X ρ X' ρ' = some C) (hv : C.Valid G G') :
    C.gens.length ≤ X.length * X.length + Nat.log 2 (3 ^ (C.d * C.d)) := by
  rcases hbr : branchF SO HO D G G' X X' ρ ρ' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
  · rw [shellStepF_of_reject PF BS MO HO GO SO G G' hbr] at h
    cases h
  · rw [shellStepF_of_trivial PF BS MO HO GO SO G G' hbr] at h
    exact (answerHt_length_gens_baseCaseF h).trans (Nat.le_add_right _ _)
  · rw [shellStepF_of_gramGraph PF BS MO HO GO SO G G' hbr] at h
    exact (answerHt_length_gens_baseCaseF h).trans (Nat.le_add_right _ _)
  · rw [shellStepF_of_cut3 PF BS MO HO GO SO G G' hbr] at h
    exact (answerHt_length_gens_step3F hb hbli hPF h hv).trans (Nat.le_add_left _ _)
  · rw [shellStepF_of_cut4 PF BS MO HO GO SO G G' hbr] at h
    exact (answerHt_length_gens_step4F hb hbli h hv).trans (Nat.le_add_left _ _)
  · rw [shellStepF_of_stars PF BS MO HO GO SO G G' hbr] at h
    exact (answerHt_length_gens_step5F hb hbli h hv).trans (Nat.le_add_left _ _)

/-- **Generators of a lattice answer** (Algorithm 1.1: the filter of Theorem 2 on the product of
Lemma 3 at the top level of the chain, or the zero-rank coset), for a pruned point filter and a
valid answer: at most `⌊log₂ 3^{d²}⌋`. -/
theorem length_gens_latticeStepF_le (hPF : PF.Pruned) (VO : VoronoiOracle)
    {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')} {B : List (Vec n)}
    {B' : List (Vec n')} (h : latticeStepF PF HO VO S G G' B B' = some C) (hv : C.Valid G G') :
    C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
  unfold latticeStepF at h
  split_ifs at h with hlen
  have key : ∀ (fuel : ℕ) (B₁ : List (Vec n)) (B₁' : List (Vec n')),
      latticeChainF PF HO VO S G G' B.length fuel B₁ B₁' = some C →
        C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
    intro fuel B₁ B₁' h
    match fuel, B₁, B₁' with
    | 0, _, _ =>
      rw [latticeChainF_zero] at h
      cases h
      exact Nat.zero_le _
    | fuel + 1, [], [] =>
      rw [latticeChainF_succ_nil_nil] at h
      cases h
      exact Nat.zero_le _
    | fuel + 1, [], y :: ys =>
      rw [latticeChainF_succ_nil_left PF HO VO S G G' _ fuel (List.cons_ne_nil y ys)] at h
      cases h
    | fuel + 1, x :: xs, [] =>
      rw [latticeChainF_succ_nil_right PF HO VO S G G' _ fuel (List.cons_ne_nil x xs)] at h
      cases h
    | fuel + 1, x :: xs, y :: ys =>
      rw [latticeChainF_succ_of_ne_nil PF HO VO S G G' _ fuel (List.cons_ne_nil x xs)
        (List.cons_ne_nil y ys)] at h
      split_ifs at h with hsig
      unfold liftF at h
      obtain ⟨C₁, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨C₂, -, h⟩ := Option.bind_eq_some_iff.1 h
      unfold latticeFilterF at h
      obtain ⟨⟨r, gs⟩, hrun, rfl⟩ := Option.map_eq_some_iff.1 h
      exact hPF G G' (C₁.prod C₂) _ _ r gs hrun
        (CosetF.posDef_gram hb hbli hv.linearIndependent) hv.isQIsometry
  exact key _ _ _ h

end GenCounts

/-! ### The answers of the executed calls: shape, images, generators -/

section Answers

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
  {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}
  (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)

/-- **The answer of a finite call** `Shell_D(X, X')` executed with enough fuel (`ExecCallOK`; for a
pruned point filter): a valid coset over the integral basis `spanBasis H X` of `ℤX` (so of rank
`dim ⟨X⟩ ≤ D`), whose maps `a ∘ g` (`g ∈ G`, in particular the representative `a`) send the
reference basis into `ℤX'`, with at most `|X|² + ⌊log₂ 3^{d²}⌋` generators. -/
theorem shellF_answer_spec (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hPF : PF.Pruned) {fuel D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ} (hok : ExecCallOK b b' G G' fuel (.shell D X ρ X' ρ'))
    {C : CosetF n n'} (hC : shellF PF BS MO HO VO GO SO G G' fuel D X ρ X' ρ' = some C) :
    C.Valid G G' ∧ List.ofFn C.src = spanBasis HO X ∧ C.d ≤ D ∧
      (∀ g ∈ C.group, ∀ i, C.image g i ∈ span ℤ {x | x ∈ X'}) ∧
      C.gens.length ≤ X.length * X.length + Nat.log 2 (3 ^ (C.d * C.d)) := by
  obtain ⟨hinv, hdim, hfuel⟩ := execCallOK_shell.1 hok
  have hct := computesTransporter_shellF PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    hinv hdim hfuel
  obtain ⟨hv, hR⟩ := hct.2 C hC
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by unfold finiteFuelBound at hfuel; omega⟩
  rw [shellF_succ] at hC
  have hsmall : X.length ≤ 1 → spanBasis HO X = [] := fun h1 =>
    answerHt_spanBasis_eq_nil HO hbli h1 (hinv.center_eq h1).1
  have hsrc := ofFn_src_shellStepF hsmall hC
  refine ⟨hv, hsrc, ?_, fun g hg i =>
    answerHt_image_mem_span_of_pointTransporter HO hb hb' hbli' hv hsrc hR hg i,
    length_gens_shellStepF_le hb hbli hPF hC hv⟩
  have hlen : C.d = (spanBasis HO X).length := by rw [← hsrc, List.length_ofFn]
  rw [hlen, length_spanBasis_eq_finrank_span_toFinset HO hbli X]
  exact hdim

/-- **The answer of a lattice call** `L(ℤB, ℤB')` executed with enough fuel (`ExecCallOK`; for a
pruned point filter): a valid coset of rank `|B|` over the concatenated integral bases
`chainSrcF H O G |B| B` of the shells of the projection chain (Lemma 3 at every level), whose maps
`a ∘ g` send the reference basis into the lattice generated by the target chain shells
`chainPtsF H O G' |B| B'`, with at most `⌊log₂ 3^{d²}⌋` generators. -/
theorem latticeF_answer_spec (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hPF : PF.Pruned) {fuel : ℕ} {B : List (Vec n)}
    {B' : List (Vec n')} (hok : ExecCallOK b b' G G' fuel (.lattice B B')) {C : CosetF n n'}
    (hC : latticeF PF BS MO HO VO GO SO G G' fuel B B' = some C) :
    C.Valid G G' ∧ List.ofFn C.src = chainSrcF HO VO G B.length B ∧ C.d = B.length ∧
      (∀ g ∈ C.group, ∀ i, C.image g i ∈ span ℤ {x | x ∈ chainPtsF HO VO G' B.length B'}) ∧
      C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
  obtain ⟨hB, hB', hfuel⟩ := execCallOK_lattice.1 hok
  have hspec := latticeCallSpec_latticeF PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    hB hB' hfuel
  obtain ⟨hv, hR⟩ := hspec.valid_realizes C hC
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by unfold fuelBound at hfuel; omega⟩
  rw [latticeF_succ] at hC
  -- the shape: the chain of Lemma 3, with finite answers over `spanBasis` of the shells
  have hsrc : List.ofFn C.src = chainSrcF HO VO G B.length B := by
    have hC' := hC
    unfold latticeStepF at hC'
    split_ifs at hC' with hlen
    refine ofFn_src_latticeChainF PF _ G' B.length B.length B B' C (fun p hp C₁ h₁ => ?_) hC'
    have hp' : p ∈ latticeStepCallsF HO VO (shellF PF BS MO HO VO GO SO G G' f) G G' B B' := by
      rw [latticeStepCallsF, ite_eq_left hlen]
      exact hp
    have hz := (latticeStepCallsF_isPrefix HO VO _ G G' B B').subset hp'
    obtain ⟨hp1, -⟩ := List.of_mem_zip hz
    obtain ⟨B₀, hB₀, hB₀ne, -, he⟩ := exists_of_mem_shellChainF HO VO hQ hb hbQ hbli hB hp1
    cases f with
    | zero =>
      rw [shellF_zero] at h₁
      cases h₁
    | succ f' =>
      rw [shellF_succ] at h₁
      refine ofFn_src_shellStepF (fun h1 => ?_) h₁
      have h2 := two_le_length_shellOf VO hb hbli hB₀ hB₀ne
      rw [he] at h1
      exact absurd h1 (by simp only; omega)
  refine ⟨hv, hsrc, ?_, fun g hg i => ?_, length_gens_latticeStepF_le hb hbli hPF VO hC hv⟩
  · have h1 := length_eq_finrank hbli hB
    rw [hR.1, finrank_span_eq_card (CosetF.linearIndependent_realize_src hbli hv),
      Fintype.card_fin] at h1
    exact h1.symm
  · refine answerHt_mem_span_int_of_realize_mem hbli' (answerHt_realize_image_mem hb hb' hv hR
      (fun u hu k => ?_) hg i)
    refine answerHt_apply_mem_latticeOf_chainPtsF HO VO hQ hQ' hb hb' hbQ hbQ' hbli hbli' B.length
      B B' hB hB' _ _ rfl rfl u hu (C.src k) ?_
    rw [← hsrc]
    exact List.mem_ofFn.2 ⟨k, rfl⟩

end Answers

/-! ### Heights of the answers in terms of the block heights (Lemma 20) -/

section Heights

/-- The height bound `n² (3 h + 1) + 2` of `xᵀ G y` for entries of height at most `h`
(`ht_form_le`): the Gram entries of a reference basis. -/
def answerFormHt (n h : ℕ) : ℕ := n * n * (3 * h + 1) + 2

/-- The height bound for the entries of the elements of the group of a valid coset of rank at most
`d` whose Gram entries have height at most `q` (Lemma 8's bound (20) with Cramer's rule,
`ht_entry_le_of_mem_group`). -/
def answerGenHt (d q : ℕ) : ℕ := d * d + d * q + d * (d * d * q) + q + 2

/-- **The height bound for the representative images of the answers of a block** of rank `D`:
`m` target points of height at most `blockPtHt n' D H'` (their common denominator), Cramer's
exponent for the target Gram matrix (entries of height at most `H'`), and the height of the
squared norms of the reference basis (`blockSpanHt n D H`, the source data of height at most
`H`). -/
def answerRepHt (m n n' D H H' : ℕ) : ℕ :=
  m * n' * blockPtHt n' D H' + cramerExp n' H' + answerFormHt n (blockSpanHt n D H) + 2

/-- `⌊log₂ 3^m⌋ ≤ 2 m`. -/
theorem answerHt_log_three_pow_le (m : ℕ) : Nat.log 2 (3 ^ m) ≤ 2 * m :=
  calc Nat.log 2 (3 ^ m) ≤ Nat.log 2 (2 ^ (2 * m)) :=
        Nat.log_mono_right (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) m)
    _ = 2 * m := Nat.log_pow (by norm_num) _

/-- `answerRepHt` grows with the number of target points. -/
theorem answerRepHt_mono {m m' : ℕ} (hm : m ≤ m') (n n' D H H' : ℕ) :
    answerRepHt m n n' D H H' ≤ answerRepHt m' n n' D H H' := by
  unfold answerRepHt
  gcongr

/-- **The answer bounds in closed form** (per block, as `restartHt_le_pow`): for `1 ≤ n`, `1 ≤ D`
and `n, n', D, 2^D ≤ t` (for instance `t = (n + n') 2^D`), the height bounds of `LipAnswerBounds`
(reference basis, representative images with up to `D · blockA D` target points, generators) are at
most `2^22 t^32 (h + 1)`: a factor `2^{O(D)} poly(n + n')` per block, as for the requests
(`restartHt_le_pow`). -/
theorem answerHt_bounds_le_pow {n n' D t : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hnt : n ≤ t)
    (hn't : n' ≤ t) (hDt : D ≤ t) (h2t : 2 ^ D ≤ t) (h : ℕ) :
    blockSpanHt n D h ≤ 2 ^ 22 * t ^ 32 * (h + 1) ∧
      answerRepHt (D * blockA D) n n' D h h ≤ 2 ^ 22 * t ^ 32 * (h + 1) ∧
      answerGenHt D (answerFormHt n (blockSpanHt n D h)) ≤ 2 ^ 22 * t ^ 32 * (h + 1) := by
  have ht : 1 ≤ t := hn.trans hnt
  have hP : ∀ a ≤ 32, t ^ a * (h + 1) ≤ t ^ 32 * (h + 1) := fun a ha =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht ha)
  have hP' : ∀ a ≤ 32, t ^ a ≤ t ^ 32 * (h + 1) := fun a ha => pow_le_pow_mul_succ ht ha h
  have e22 : 2 ^ 22 * t ^ 32 * (h + 1) = 4194304 * (t ^ 32 * (h + 1)) := by norm_num; ring
  set hs := blockSpanHt n D h with hhs
  have hs1 : hs ≤ 408012 * (t ^ 27 * (h + 1)) := by
    have := blockSpanHt_le_pow hn hD hnt hDt h2t h
    rw [← hhs] at this
    calc hs ≤ 408012 * t ^ 27 * (h + 1) := this
      _ = 408012 * (t ^ 27 * (h + 1)) := by ring
  have hq : answerFormHt n hs ≤ 1224039 * (t ^ 29 * (h + 1)) := by
    unfold answerFormHt
    have hnn : n * n ≤ t ^ 2 := by nlinarith
    calc n * n * (3 * hs + 1) + 2 ≤ t ^ 2 * (3 * (408012 * (t ^ 27 * (h + 1))) + 1) + 2 := by
          gcongr
      _ = 1224036 * (t ^ 29 * (h + 1)) + t ^ 2 + 2 := by ring
      _ ≤ 1224039 * (t ^ 29 * (h + 1)) := by
          have h1 : t ^ 2 ≤ t ^ 29 * (h + 1) := pow_le_pow_mul_succ ht (by norm_num) h
          have h2 : 1 ≤ t ^ 29 * (h + 1) := Nat.mul_pos (Nat.pow_pos ht) (Nat.succ_pos _)
          omega
  refine ⟨?_, ?_, ?_⟩
  · have := hP 27 (by norm_num)
    omega
  · unfold answerRepHt
    rw [← hhs]
    have hm : D * blockA D ≤ 2 * t ^ 2 :=
      calc D * blockA D ≤ t * (2 * t) := Nat.mul_le_mul hDt (blockA_le h2t)
        _ = 2 * t ^ 2 := by ring
    have hpt : D * blockA D * n' * blockPtHt n' D h ≤ 68000 * (t ^ 26 * (h + 1)) := by
      rcases Nat.eq_zero_or_pos n' with h0 | hn'
      · rw [h0]
        simp
      · have hb := blockPtHt_le_pow hn' hD hn't hDt h
        calc D * blockA D * n' * blockPtHt n' D h ≤
              2 * t ^ 2 * t * (34000 * t ^ 23 * (h + 1)) := by gcongr
          _ = 68000 * (t ^ 26 * (h + 1)) := by ring
    have hcr : cramerExp n' h ≤ 3 * (t ^ 3 * (h + 1)) := by
      unfold cramerExp
      have h1 : n' * n' ≤ t ^ 3 * (h + 1) := by
        calc n' * n' ≤ t * t := Nat.mul_le_mul hn't hn't
          _ = t ^ 2 := by ring
          _ ≤ t ^ 3 * (h + 1) := pow_le_pow_mul_succ ht (by norm_num) h
      have h2 : n' * h ≤ t ^ 3 * (h + 1) := by
        calc n' * h ≤ t * (h + 1) := Nat.mul_le_mul hn't (Nat.le_succ h)
          _ = t ^ 1 * (h + 1) := by ring
          _ ≤ t ^ 3 * (h + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by norm_num))
      have h3 : n' * (n' * n' * h) ≤ t ^ 3 * (h + 1) := by
        calc n' * (n' * n' * h) ≤ t * (t * t * (h + 1)) := by
              gcongr
              exact Nat.le_succ h
          _ = t ^ 3 * (h + 1) := by ring
      omega
    have h26 := hP 26 (by norm_num)
    have h29 := hP 29 (by norm_num)
    have h3 := hP 3 (by norm_num)
    have h0 := hP' 0 (by norm_num)
    rw [pow_zero] at h0
    omega
  · unfold answerGenHt
    set q := answerFormHt n hs with hqq
    have hq2 : q ≤ 1224039 * (t ^ 29 * (h + 1)) := hq
    have hDq : D * q ≤ 1224039 * (t ^ 30 * (h + 1)) := by
      calc D * q ≤ t * (1224039 * (t ^ 29 * (h + 1))) := Nat.mul_le_mul hDt hq2
        _ = 1224039 * (t ^ 30 * (h + 1)) := by ring
    have hDDq : D * (D * D * q) ≤ 1224039 * (t ^ 32 * (h + 1)) := by
      calc D * (D * D * q) ≤ t * (t * t * (1224039 * (t ^ 29 * (h + 1)))) := by gcongr
        _ = 1224039 * (t ^ 32 * (h + 1)) := by ring
    have hDD : D * D ≤ t ^ 32 * (h + 1) := by
      calc D * D ≤ t * t := Nat.mul_le_mul hDt hDt
        _ = t ^ 2 := by ring
        _ ≤ t ^ 32 * (h + 1) := hP' 2 (by norm_num)
    have h30 := hP 30 (by norm_num)
    have h29 := hP 29 (by norm_num)
    have h0 := hP' 0 (by norm_num)
    rw [pow_zero] at h0
    omega

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
  {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- A vector of the reference basis of a lattice answer lies in the integral basis of a chain
shell. -/
theorem answerHt_exists_of_mem_chainSrcF {H : HermiteOracle} {O : VoronoiOracle} {fuel : ℕ}
    {B : List (Vec n)} {x : Vec n} (hx : x ∈ chainSrcF H O G fuel B) :
    ∃ i, x ∈ spanBasis H (shellOf O G (chainBasisF H O G B i)) := by
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [getElem_shellChainF H O G fuel B i hi] at hxp
  exact ⟨i, hxp⟩

/-- A target point of a lattice answer is a point of a chain shell. -/
theorem answerHt_exists_of_mem_chainPtsF {H : HermiteOracle} {O : VoronoiOracle} {fuel : ℕ}
    {B : List (Vec n)} {x : Vec n} (hx : x ∈ chainPtsF H O G fuel B) :
    ∃ i, x ∈ shellOf O G (chainBasisF H O G B i) := by
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [getElem_shellChainF H O G fuel B i hi] at hxp
  exact ⟨i, hxp⟩

omit [DecidableEq E] in
/-- The number of target points of a lattice answer: at most `|B| · 2 (2^{|B|} − 1)`. -/
theorem answerHt_length_chainPtsF_le (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (fuel : ℕ) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) :
    (chainPtsF H O G fuel B).length ≤ B.length * blockA B.length := by
  unfold chainPtsF
  rw [List.length_flatMap]
  have h : ∀ x ∈ (shellChainF H O G fuel B).map fun p => p.1.length, x ≤ blockA B.length := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [getElem_shellChainF H O G fuel B i hi]
    exact (isBlockPts_shellOf H O G B i).length_le hb hbli hB
  have h2 := List.sum_le_length_nsmul _ _ h
  rw [List.length_map, smul_eq_mul] at h2
  exact h2.trans (Nat.mul_le_mul_right _ (length_shellChainF_le H O hQ hb hbQ hbli fuel hB))

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The group elements of a valid coset whose reference basis and metric have entries of height
at most `h` have entries of height at most `answerGenHt d (answerFormHt n h)` for any `d ≥ C.d`. -/
theorem answerHt_ht_gen_le (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    {C : CosetF n n'} (hv : C.Valid G G') {h : ℕ} (hG : ∀ i j, ht (G i j) ≤ h)
    (hsrc : ∀ i k, ht (C.src i k) ≤ h) {d : ℕ} (hd : C.d ≤ d) {g : GL (Fin C.d) ℤ}
    (hg : g ∈ C.group) (i j : Fin C.d) :
    ht (g.1 i j : ℚ) ≤ answerGenHt d (answerFormHt n h) := by
  refine (ht_entry_le_of_mem_group hb hbli hv hG hsrc hg i j).trans ?_
  unfold answerGenHt answerFormHt
  gcongr

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The representative images of a valid coset whose maps send the reference basis into `ℤT` have
the height bound of `answerHt_ht_apply_le_of_mem_span`, with the squared norms read off the
reference basis. -/
theorem answerHt_ht_rep_le (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli' : LinearIndependent ℝ b') {C : CosetF n n'} (hv : C.Valid G G') {T : List (Vec n')}
    (hmaps : ∀ g ∈ C.group, ∀ i, C.image g i ∈ span ℤ {x | x ∈ T}) {hT : ℕ}
    (hTH : ∀ x ∈ T, ∀ k, ht (x k) ≤ hT) {hG' : ℕ} (hGH' : ∀ i j, ht (G' i j) ≤ hG') {h : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ h) (hsrc : ∀ i k, ht (C.src i k) ≤ h) (i : Fin C.d) (a : Fin n') :
    ht (C.rep i a) ≤ T.length * n' * hT + cramerExp n' hG' + answerFormHt n h + 2 := by
  have hy := hmaps 1 (one_mem _) i
  rw [CosetF.image_one] at hy
  have hf : ht (form G' (C.rep i) (C.rep i)) ≤ answerFormHt n h := by
    have e := answerHt_form_image_self hv (one_mem C.group) i
    rw [CosetF.image_one] at e
    rw [e]
    exact ht_form_le hG (hsrc i) (hsrc i)
  exact answerHt_ht_apply_le_of_mem_span hb' hbli' hTH hGH' hy hf a

variable {PF : PointFilter} {VO : VoronoiOracle} {SO : ShrunkSubspaceOracle}

/-- **Lemma 20 for the answers of the finite calls of a block** (heights of the returned cosets):
let `Shell_D(X, X')` be a finite call of the block of `L(ℤB, ℤB')` (`BlockFinite`, with a Hermite
normal form oracle `N`), `H` bound the entries of `G` and `B`, `H'` those of `G'` and `B'`, and let
`C` be a valid coset over `spanBasis H X` whose maps send the reference basis into `ℤX'` (the
answer, `shellF_answer_spec`). Then `C.d ≤ |B|`; the reference basis has entries of height at most
`blockSpanHt n |B| H`; the representative images at most
`answerRepHt (blockA |B|) n n' |B| H H'`; every element of the group (in particular every generator)
at most `answerGenHt |B| (answerFormHt n (blockSpanHt n |B| H))`. -/
theorem shell_answer_ht_le (N : HNFOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get) {H H' : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hGH' : ∀ i j, ht (G' i j) ≤ H') (hBH' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hfin : BlockFinite PF N.toHermiteOracle VO SO G G' B B' D X ρ X' ρ') {C : CosetF n n'}
    (hv : C.Valid G G') (hsrc : List.ofFn C.src = spanBasis N.toHermiteOracle X)
    (hmaps : ∀ g ∈ C.group, ∀ i, C.image g i ∈ span ℤ {x | x ∈ X'}) :
    C.d ≤ B.length ∧ (∀ i a, ht (C.src i a) ≤ blockSpanHt n B.length H) ∧
      (∀ i a, ht (C.rep i a) ≤ answerRepHt (blockA B.length) n n' B.length H H') ∧
      ∀ g ∈ C.group, ∀ i j,
        ht (g.1 i j : ℚ) ≤ answerGenHt B.length (answerFormHt n (blockSpanHt n B.length H)) := by
  obtain ⟨hX, hX', -, -, -⟩ := hfin.isBlockPts hQ hQ' hb hb' hbQ hbQ' hbli hbli'
  have hlen := hfin.length_eq
  have hB1 := hfin.one_le_length
  set hs := blockSpanHt n B.length H with hhs
  have hmem : ∀ i, C.src i ∈ spanBasis N.toHermiteOracle X := fun i => by
    rw [← hsrc]
    exact List.mem_ofFn.2 ⟨i, rfl⟩
  have hsrcH : ∀ i a, ht (C.src i a) ≤ hs := fun i a =>
    (hX.restart_facts N hQ hb hbQ hbli hB hGH hBH (Fin.pos a) hB1).2.2.1 _ (hmem i) a
  have hGs : ∀ i j, ht (G i j) ≤ hs := fun i j =>
    (hGH i j).trans ((le_blockPtHt n B.length H).trans (blockPtHt_le_blockSpanHt (Fin.pos i) hB1 H))
  have hd : C.d ≤ B.length := by
    have e : C.d = (spanBasis N.toHermiteOracle X).length := by rw [← hsrc, List.length_ofFn]
    rw [e, length_spanBasis_eq_finrank_span_toFinset _ hbli X]
    exact hX.finrank_le hQ hb hbQ hbli hB
  refine ⟨hd, hsrcH, fun i a => ?_, fun g hg i j => answerHt_ht_gen_le hb hbli hv hGs hsrcH hd hg i j⟩
  have hX'len : X'.length ≤ blockA B.length := by
    rw [hlen]
    exact hX'.length_le hb' hbli' hB'
  have hTH : ∀ x ∈ X', ∀ k, ht (x k) ≤ blockPtHt n' B.length H' := fun x hx k => by
    rw [hlen]
    exact hX'.ht_le hQ' hb' hbQ' hbli' hB' hGH' hBH' hx k
  refine (answerHt_ht_rep_le hb' hbli' hv hmaps hTH hGH' hGs hsrcH i a).trans ?_
  unfold answerRepHt
  gcongr

omit [DecidableEq E] in
/-- **Lemma 20 for the answers of the lattice calls** (heights of the returned cosets): for a
lattice call `L(ℤB, ℤB')` on independent bases of equal length (with a Hermite normal form oracle
`N`), with `H` bounding the entries of `G` and `B` and `H'` those of `G'` and `B'`, and a valid
coset `C` of rank `|B|` over `chainSrcF N.toHermiteOracle VO G |B| B` whose maps send the reference
basis into the lattice of the target chain shells (the answer, `latticeF_answer_spec`): the
reference basis has entries of height at most `blockSpanHt n |B| H`; the representative images at
most `answerRepHt (|B| blockA |B|) n n' |B| H H'`; every element of the group at most
`answerGenHt |B| (answerFormHt n (blockSpanHt n |B| H))`. -/
theorem lattice_answer_ht_le (N : HNFOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hlen : B.length = B'.length) {H H' : ℕ} (hGH : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (hGH' : ∀ i j, ht (G' i j) ≤ H')
    (hBH' : ∀ x ∈ B', ∀ j, ht (x j) ≤ H') {C : CosetF n n'} (hv : C.Valid G G')
    (hsrc : List.ofFn C.src = chainSrcF N.toHermiteOracle VO G B.length B) (hd : C.d = B.length)
    (hmaps : ∀ g ∈ C.group, ∀ i,
      C.image g i ∈ span ℤ {x | x ∈ chainPtsF N.toHermiteOracle VO G' B.length B'}) :
    (∀ i a, ht (C.src i a) ≤ blockSpanHt n B.length H) ∧
      (∀ i a, ht (C.rep i a) ≤
        answerRepHt (B.length * blockA B.length) n n' B.length H H') ∧
      ∀ g ∈ C.group, ∀ i j,
        ht (g.1 i j : ℚ) ≤ answerGenHt B.length (answerFormHt n (blockSpanHt n B.length H)) := by
  rcases Nat.eq_zero_or_pos B.length with h0 | hB1
  · -- rank `0`: no reference basis, nothing to bound
    have hd0 : C.d = 0 := hd.trans h0
    have hfin : ∀ i : Fin C.d, False := fun i => by
      have := i.isLt
      omega
    exact ⟨fun i => (hfin i).elim, fun i => (hfin i).elim, fun _ _ i => (hfin i).elim⟩
  set hs := blockSpanHt n B.length H with hhs
  have hsrcH : ∀ i a, ht (C.src i a) ≤ hs := fun i a => by
    have hmem : C.src i ∈ chainSrcF N.toHermiteOracle VO G B.length B := by
      rw [← hsrc]
      exact List.mem_ofFn.2 ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := answerHt_exists_of_mem_chainSrcF hmem
    exact ((isBlockPts_shellOf N.toHermiteOracle VO G B j).restart_facts N hQ hb hbQ hbli hB hGH
      hBH (Fin.pos a) hB1).2.2.1 _ hj a
  have hGs : ∀ i j, ht (G i j) ≤ hs := fun i j =>
    (hGH i j).trans ((le_blockPtHt n B.length H).trans (blockPtHt_le_blockSpanHt (Fin.pos i) hB1 H))
  refine ⟨hsrcH, fun i a => ?_,
    fun g hg i j => answerHt_ht_gen_le hb hbli hv hGs hsrcH hd.le hg i j⟩
  have hTH : ∀ x ∈ chainPtsF N.toHermiteOracle VO G' B.length B', ∀ k,
      ht (x k) ≤ blockPtHt n' B.length H' := fun x hx k => by
    obtain ⟨j, hj⟩ := answerHt_exists_of_mem_chainPtsF hx
    rw [hlen]
    exact (isBlockPts_shellOf N.toHermiteOracle VO G' B' j).ht_le hQ' hb' hbQ' hbli' hB' hGH' hBH'
      hj k
  have hTlen : (chainPtsF N.toHermiteOracle VO G' B.length B').length ≤
      B.length * blockA B.length := by
    rw [hlen]
    exact answerHt_length_chainPtsF_le _ VO hQ' hb' hbQ' hbli' _ hB'
  refine (answerHt_ht_rep_le hb' hbli' hv hmaps hTH hGH' hGs hsrcH i a).trans ?_
  unfold answerRepHt
  gcongr

end Heights

/-! ### The executed recursion of `lipF` -/

section LipF

variable {n n' : ℕ}

/-- **The height bound of Lemma 20 for the lattice calls of `lipF`** (`lipF_execLattice_ht_le`):
every entry of the bases of every lattice call of the executed recursion of `lipF`, and every entry
of `G`, `G'` (for `n + n' ≥ 1`), has height at most
`(2^55 ((n + n') (c + 1))⁸²)^{2 ⌊log₂ n⌋ + 2} · 2^{246 n} · (b₀ + 1) − 1`, `c` the constant of
[FSG23] and `b₀ ≥ 2` a bound for the entries of `G`, `G'`. -/
def lipCallHt (c n n' b₀ : ℕ) : ℕ :=
  SingleExponentialLIP.blockFactor c n n' ^ (2 * Nat.log 2 n + 2) * 2 ^ (246 * n) * (b₀ + 1) - 1

/-- `b₀ ≤ lipCallHt c n n' b₀` when there is a coordinate. -/
theorem le_lipCallHt {c b₀ : ℕ} (hnn : 1 ≤ n + n') : b₀ ≤ lipCallHt c n n' b₀ := by
  have hF : 1 ≤ SingleExponentialLIP.blockFactor c n n' := by
    unfold SingleExponentialLIP.blockFactor
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos hnn (Nat.succ_pos _)))
  have h1 : b₀ + 1 ≤ SingleExponentialLIP.blockFactor c n n' ^ (2 * Nat.log 2 n + 2) *
      2 ^ (246 * n) * (b₀ + 1) :=
    calc b₀ + 1 = 1 * 1 * (b₀ + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hF) Nat.one_le_two_pow)
  unfold lipCallHt
  omega

/-- **The bounds on the answer `C` to a request `r` of the executed recursion of `lipF`** (in terms
of the block heights of `Cost/BlockHeights.lean`, at the height `h = lipCallHt c n n' b₀` of the
lattice calls):

* a lattice request `L(ℤB, ℤB')`: `|B| ≤ n`; `C` has rank `|B|` and the reference basis
  `chainSrcF N.toHermiteOracle VO G |B| B` (the integral bases of the chain shells); entries of the
  reference basis of height at most `blockSpanHt n |B| h`, of the representative images at most
  `answerRepHt (|B| blockA |B|) n n' |B| h h`, of the generators at most
  `answerGenHt |B| (answerFormHt n (blockSpanHt n |B| h))`; at most `2 |B|²` generators;
* a shell request `Shell_D(X, X')`: `1 ≤ D ≤ n`; `C` has rank at most `D` and the reference basis
  `spanBasis N.toHermiteOracle X`; entries of the reference basis of height at most
  `blockSpanHt n D h`, of the representative images at most `answerRepHt (blockA D) n n' D h h`, of
  the generators at most `answerGenHt D (answerFormHt n (blockSpanHt n D h))`; at most
  `blockA D² + 2 D²` generators (`blockA D = 2 (2^D − 1)`). -/
def LipAnswerBounds (N : HNFOracle) (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (h : ℕ) : Req n n' → CosetF n n' → Prop
  | .lattice B _, C => B.length ≤ n ∧ List.ofFn C.src = chainSrcF N.toHermiteOracle VO G B.length B ∧
      C.d = B.length ∧ (∀ i a, ht (C.src i a) ≤ blockSpanHt n B.length h) ∧
      (∀ i a, ht (C.rep i a) ≤ answerRepHt (B.length * blockA B.length) n n' B.length h h) ∧
      (∀ g ∈ C.gens, ∀ i j,
        ht (g.1 i j : ℚ) ≤ answerGenHt B.length (answerFormHt n (blockSpanHt n B.length h))) ∧
      C.gens.length ≤ 2 * (B.length * B.length)
  | .shell D X _ _ _, C => 1 ≤ D ∧ D ≤ n ∧ List.ofFn C.src = spanBasis N.toHermiteOracle X ∧
      C.d ≤ D ∧ (∀ i a, ht (C.src i a) ≤ blockSpanHt n D h) ∧
      (∀ i a, ht (C.rep i a) ≤ answerRepHt (blockA D) n n' D h h) ∧
      (∀ g ∈ C.gens, ∀ i j, ht (g.1 i j : ℚ) ≤ answerGenHt D (answerFormHt n (blockSpanHt n D h))) ∧
      C.gens.length ≤ blockA D * blockA D + 2 * (D * D)

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The executed calls of `lipF` have enough fuel** (the hypotheses of Proposition 2,
`recursionF_spec`, in the realization `srcVec G n'`, `tgtVec n G'` of the instance). -/
theorem ExecCallOK.of_lipExecCall [DecidableEq (EuclideanSpace ℝ (Fin (n + n')))]
    (hG : G.PosDef) (hG' : G'.PosDef) {k : ℕ} {r : Req n n'}
    (h : LipExecCall PF BS MO HO VO GO SO G G' k r) :
    ExecCallOK (srcVec G n') (tgtVec n G') G G' k r :=
  ExecCallOK.of_execCall PF BS MO HO VO GO SO (isRationalForm_pairForm hG hG')
    (isRationalForm_pairForm hG hG') (inner_srcVec hG) (inner_tgtVec hG')
    (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG')
    (execCallOK_lattice.2 ⟨linearIndependent_inputBasisF n, linearIndependent_inputBasisF n',
      by rw [length_inputBasisF]⟩) h

/-- A lattice step returning a coset is on bases of equal length (the rank test of line 1). -/
theorem answerHt_length_eq_of_latticeStepF {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ →
    Option (CosetF n n')} {B : List (Vec n)} {B' : List (Vec n')} {C : CosetF n n'}
    (h : latticeStepF PF HO VO S G G' B B' = some C) : B.length = B'.length := by
  unfold latticeStepF at h
  by_contra hne
  rw [ite_eq_right hne] at h
  cases h

/-- **Lemma 20 for the answers of `lipF`'s executed recursion** (heights and sizes of the returned
cosets): for positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, a Hermite normal
form oracle `N` and a pruned point filter (`PointFilter.Pruned`, e.g. `pointFilterOf`), every
executed call `r` of `lipMachine` (with fuel `k`) whose answer
`Req.answer (latticeF … k) (shellF … k) r` is `some C` satisfies `LipAnswerBounds` at the height
`lipCallHt c n n' b₀` of the lattice calls. -/
theorem lipAnswerBounds_of_lipExecCall (N : HNFOracle) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k : ℕ} {r : Req n n'}
    (h : LipExecCall PF BS MO N.toHermiteOracle VO GO SO G G' k r) {C : CosetF n n'}
    (hC : Req.answer (latticeF PF BS MO N.toHermiteOracle VO GO SO G G' k)
      (shellF PF BS MO N.toHermiteOracle VO GO SO G G' k) r = some C) :
    LipAnswerBounds N VO G (lipCallHt SO.c n n' b₀) r C := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  have hok := ExecCallOK.of_lipExecCall PF BS MO N.toHermiteOracle VO GO SO hG hG' h
  have hreach := ReachedReq.of_lipExecCall PF BS MO N.toHermiteOracle VO GO SO G G' h
  set U := lipCallHt SO.c n n' b₀ with hU
  -- the heights of the reached lattice calls, and the input independence
  have hlat : ∀ {d : ℕ} {B : List (Vec n)} {B' : List (Vec n')},
      ExecLattice PF MO N.toHermiteOracle VO SO G G' (inputBasisF n) (inputBasisF n') d B B' →
      LinearIndependent ℚ B.get ∧ LinearIndependent ℚ B'.get ∧ B.length ≤ n ∧
        (∀ x ∈ B, ∀ j, ht (x j) ≤ U) ∧ ∀ x ∈ B', ∀ j, ht (x j) ≤ U := by
    intro d B B' hex
    obtain ⟨hB, hB', hrank, -⟩ := hex.ht_le N hQ hQ hb hb' hbQ hbQ' hbli hbli'
      (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n') hGH hGH'
      (fun x hx j => (ht_mem_inputBasisF_le hx j).trans h2)
      (fun x hx j => (ht_mem_inputBasisF_le hx j).trans h2)
    obtain ⟨hBU, hBU'⟩ := lipF_execLattice_ht_le N hG hG' h2 hGH hGH' hex
    refine ⟨hB, hB', ?_, fun x hx j => ?_, fun x hx j => ?_⟩
    · rw [length_inputBasisF] at hrank
      have h32 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
      have : 2 ^ d * B.length ≤ 2 ^ d * n :=
        (Nat.mul_le_mul_right _ h32).trans hrank
      exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos d)
    · have := hBU x hx j
      rw [hU, lipCallHt]
      omega
    · have := hBU' x hx j
      rw [hU, lipCallHt]
      omega
  have hGU : ∀ i j, ht (G i j) ≤ U := fun i j =>
    (hGH i j).trans (le_lipCallHt (by have := Fin.pos i; omega))
  have hGU' : ∀ i j, ht (G' i j) ≤ U := fun i j =>
    (hGH' i j).trans (le_lipCallHt (by have := Fin.pos i; omega))
  cases r with
  | lattice B B' =>
    obtain ⟨d, hex⟩ := hreach
    obtain ⟨hB, hB', hBn, hBU, hBU'⟩ := hlat hex
    obtain ⟨hv, hsrc, hd, hmaps, hgens⟩ := latticeF_answer_spec PF BS MO N.toHermiteOracle VO GO
      SO hQ hQ hb hb' hbQ hbQ' hbli hbli' hPF hok hC
    have hlen : B.length = B'.length := by
      obtain ⟨-, -, hf⟩ := execCallOK_lattice.1 hok
      obtain ⟨f, rfl⟩ : ∃ f, k = f + 1 := ⟨k - 1, by unfold fuelBound at hf; omega⟩
      exact answerHt_length_eq_of_latticeStepF PF N.toHermiteOracle VO hC
    obtain ⟨hsrcH, hrepH, hgenH⟩ := lattice_answer_ht_le N hQ hQ hb hb' hbQ hbQ' hbli hbli' hB hB'
      hlen hGU hBU hGU' hBU' hv hsrc hd hmaps
    refine ⟨hBn, hsrc, hd, hsrcH, hrepH, fun g hg i j => hgenH g (Subgroup.subset_closure hg) i j,
      hgens.trans ?_⟩
    rw [hd]
    exact answerHt_log_three_pow_le _
  | shell D X ρ X' ρ' =>
    obtain ⟨d, B, B', hex, hfin⟩ := hreach
    obtain ⟨hB, hB', hBn, hBU, hBU'⟩ := hlat hex
    obtain ⟨hv, hsrc, hdD, hmaps, hgens⟩ := shellF_answer_spec PF BS MO N.toHermiteOracle VO GO SO
      hQ hQ hb hb' hbQ hbQ' hbli hbli' hPF hok hC
    obtain ⟨hX, -, -, -, hD⟩ := hfin.isBlockPts hQ hQ hb hb' hbQ hbQ' hbli hbli'
    have hB1 := hfin.one_le_length
    obtain ⟨-, hsrcH, hrepH, hgenH⟩ := shell_answer_ht_le N hQ hQ hb hb' hbQ hbQ' hbli hbli' hB hB'
      hGU hBU hGU' hBU' hfin hv hsrc hmaps
    subst hD
    refine ⟨hB1, hBn, hsrc, hdD, hsrcH, hrepH,
      fun g hg i j => hgenH g (Subgroup.subset_closure hg) i j, hgens.trans ?_⟩
    have hXA : X.length ≤ blockA B.length := hX.length_le hb hbli hB
    have hlog := answerHt_log_three_pow_le (C.d * C.d)
    have hdd : C.d * C.d ≤ B.length * B.length := Nat.mul_le_mul hdD hdD
    have hXX : X.length * X.length ≤ blockA B.length * blockA B.length := Nat.mul_le_mul hXA hXA
    omega

/-- **Lemma 20 for the answers of the resume transitions of `lipF`**: for every resume triple
`(r'', s, a)` of `lipMachine` (`LipExecResume`, the transitions bounded by `DriverCost`'s
per-transition bound) with `a = some C`, the answer `C` to the request `r''` satisfies
`LipAnswerBounds` at the height `lipCallHt c n n' b₀`, under the hypotheses of
`lipAnswerBounds_of_lipExecCall`. -/
theorem lipAnswerBounds_of_lipExecResume (N : HNFOracle) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {r'' : Req n n'}
    {s : (lipMachine PF BS MO N.toHermiteOracle VO GO SO G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO N.toHermiteOracle VO GO SO G G' r'' s a) {C : CosetF n n'}
    (ha : a = some C) : LipAnswerBounds N VO G (lipCallHt SO.c n n' b₀) r'' C := by
  obtain ⟨k', hc, rfl⟩ := Machine.ExecResume.execCall h
  rw [fuelRec_machineSpec] at ha
  exact lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO N hPF hG hG' h2 hGH hGH' hc ha

/-- **The height of an answer of `lipF`'s recursion in closed form** (`htCoset`, the inventory of
`Cost/BlockHeights.lean`): under `LipAnswerBounds` at the height `h` (for `n ≥ 1`), every entry of
the reference basis, of the representative images and of the generators has height at most
`2^22 ((n + n') 2^n)^32 (h + 1)` (`answerHt_bounds_le_pow` at `t = (n + n') 2^n`, since the block
rank is at most `n`). At `h = lipCallHt c n n' b₀` this is
`2^22 ((n + n') 2^n)^32 (2^55 ((n + n') (c + 1))⁸²)^{2 ⌊log₂ n⌋ + 2} 2^{246 n} (b₀ + 1)`, of the form
`2^{O(n)} (b₀ + 1)` of Theorem 3 (with the factor `n^{O(log n)}` of `lipF_execLattice_ht_le`). -/
theorem htCoset_le_of_lipAnswerBounds {N : HNFOracle} {VO : VoronoiOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {h : ℕ} {r : Req n n'} {C : CosetF n n'}
    (hC : LipAnswerBounds N VO G h r C) (hn : 1 ≤ n) :
    htCoset C ≤ 2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (h + 1) := by
  set t := (n + n') * 2 ^ n with htdef
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hnt : n ≤ t :=
    calc n ≤ (n + n') * 1 := by omega
      _ ≤ t := Nat.mul_le_mul_left _ h2n
  have hn't : n' ≤ t :=
    calc n' ≤ (n + n') * 1 := by omega
      _ ≤ t := Nat.mul_le_mul_left _ h2n
  have hpow : ∀ D : ℕ, D ≤ n → 2 ^ D ≤ t := fun D hD =>
    calc 2 ^ D ≤ 1 * 2 ^ n := by rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) hD
      _ ≤ t := Nat.mul_le_mul_right _ (by omega)
  cases r with
  | lattice B B' =>
    obtain ⟨hBn, -, hd, hsrc, hrep, hgen, hlen⟩ := hC
    rcases Nat.eq_zero_or_pos B.length with h0 | hB1
    · have hd0 : C.d = 0 := hd.trans h0
      have hgens : C.gens = [] := List.eq_nil_of_length_eq_zero (by rw [h0] at hlen; omega)
      refine htCoset_le_iff.2 ⟨fun i => ?_, fun i => ?_, fun g hg => ?_⟩
      · exact absurd i.isLt (by omega)
      · exact absurd i.isLt (by omega)
      · rw [hgens] at hg
        exact absurd hg List.not_mem_nil
    · obtain ⟨b₁, b₂, b₃⟩ := answerHt_bounds_le_pow hn hB1 hnt hn't (hBn.trans hnt) (hpow _ hBn) h
      exact htCoset_le_iff.2 ⟨fun i a => (hsrc i a).trans b₁, fun i a => (hrep i a).trans b₂,
        fun g hg i j => (hgen g hg i j).trans b₃⟩
  | shell D X ρ X' ρ' =>
    obtain ⟨hD1, hDn, -, -, hsrc, hrep, hgen, -⟩ := hC
    obtain ⟨b₁, b₂, b₃⟩ := answerHt_bounds_le_pow hn hD1 hnt hn't (hDn.trans hnt) (hpow _ hDn) h
    have hm : blockA D ≤ D * blockA D := Nat.le_mul_of_pos_left _ hD1
    exact htCoset_le_iff.2 ⟨fun i a => (hsrc i a).trans b₁,
      fun i a => ((hrep i a).trans (answerRepHt_mono hm _ _ _ _ _)).trans b₂,
      fun g hg i j => (hgen g hg i j).trans b₃⟩

/-- `blockA D ≤ 2^{D + 1}`. -/
theorem answerHt_blockA_le (D : ℕ) : blockA D ≤ 2 ^ (D + 1) := by
  unfold blockA
  rw [pow_succ]
  omega

/-- **The number of generators of an answer of `lipF`'s recursion**: under `LipAnswerBounds`, at
most `4^{n + 1} + 2 n²` (the base case of Step 1 returns at most `|X|² ≤ (2 (2^n − 1))²`
Gram-graph generators; pruned lists have at most `⌊log₂ 3^{d²}⌋ ≤ 2 n²` elements). -/
theorem length_gens_le_of_lipAnswerBounds {N : HNFOracle} {VO : VoronoiOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {h : ℕ} {r : Req n n'} {C : CosetF n n'}
    (hC : LipAnswerBounds N VO G h r C) : C.gens.length ≤ 4 ^ (n + 1) + 2 * (n * n) := by
  cases r with
  | lattice B B' =>
    obtain ⟨hBn, -, -, -, -, -, hlen⟩ := hC
    have : B.length * B.length ≤ n * n := Nat.mul_le_mul hBn hBn
    exact hlen.trans ((Nat.mul_le_mul_left 2 this).trans (Nat.le_add_left _ _))
  | shell D X ρ X' ρ' =>
    obtain ⟨-, hDn, -, -, -, -, -, hlen⟩ := hC
    have hA : blockA D ≤ 2 ^ (n + 1) :=
      (answerHt_blockA_le D).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hAA : blockA D * blockA D ≤ 4 ^ (n + 1) := by
      calc blockA D * blockA D ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul hA hA
        _ = 4 ^ (n + 1) := by rw [← mul_pow]; norm_num
    have : D * D ≤ n * n := Nat.mul_le_mul hDn hDn
    exact hlen.trans (Nat.add_le_add hAA (Nat.mul_le_mul_left 2 this))

end LipF

end SingleExponentialLIP
