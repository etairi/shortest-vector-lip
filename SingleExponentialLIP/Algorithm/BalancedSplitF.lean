import SingleExponentialLIP.Algorithm.HalvingTools

/-!
# Lemma 16 at Level F: the balanced split

Lemma 16 of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* (*A balanced subspace with a small orbit*, Section 5.1): "Suppose `dim E = w ≥ 2`. Let a
finite `G ≤ O(E)` be given by generators and a full `G`-invariant lattice. One can
deterministically compute a subgroup `H ≤ G`, a left transversal of `H` in `G`, and a rational
`H`-invariant subspace `S` with `[G : H] ≤ 2^{O(w)}`, `w/3 ≤ dim S ≤ 2w/3`."

This module implements the computation described in the proofs of Lemmas 14 and 16, proves it
correct, and discharges the interface `BalancedSplit` of `Algorithm/Interfaces.lean`
(`balancedSplitOf`). The tools are in `Algorithm/HalvingTools.lean`.

## The algorithm

* **States** (`HState`): generators of `Γ`, the symbol action `σ` (a function on matrices,
  multiplicative on `Γ`), and the equations of `T` in the original coordinates. The invariant (21)
  is `StateInv` (`F = ℚ[ρ(ker σ)]` a field, `dim T > 2w/3`).
* **The halving step** (`halvingStepF`, Lemma 14): `P_s`, the setwise stabilizer of `Ω₁` (orbit
  search on symbol sets); `P₀ = P_s ∩ C(F)` (orbit search on the generators of `ker σ`, computed
  by `pstab`, under conjugation compared on `T`); `N₁ = ker(P₀ → Sym(Ω₁))` (`pstab`); the
  dimensions of the intersections `T ∩ E_j` with the ambient `N₁`-isotypic summands of Lemma 15;
  the dichotomy `pickF`: a balanced sum (its stabilizer in `P₀`, by orbit search on subspaces), or
  the large summand, handled by `homStepF`: `B = End_A(T)` by linear equations, `J = A` or `B` by
  the computed dimensions, `P₁ = C(J)`; in case `J = B` also `N₂ ∩ P₁` (`pstab`),
  `P₂ = C(ρ(N₂ ∩ P₁))`, `N₂ ∩ P₂`, and the `ρ(N₂ ∩ P₂)`-isotypic intersections (a balanced sum,
  or the new state on `Ω₂`). Each subgroup comes with its orbit transversal; the products of the
  transversals give the transversal of the step.
* **The loop** (`loopF`, Lemma 16): from Lemma 10 (`T = E`, so `F = ℚ`), apply the halving step
  until a balanced sum is returned or `m ≤ 1`; in the terminal case (`terminalF`) pass to the
  kernel of `ρ` (orbit search on a basis of `T`) and take `⌈w/3⌉` basis vectors.
* `balancedSplitF`, with the type of `BalancedSplit.run`.

## Main results

* `halvingStepF_spec` (Lemma 14 computed): from a state satisfying (21), `StepSpec`: either a
  subgroup with a transversal of length `≤ 2^{(C+21)(L(m,w)+w)}` and a basis of a balanced invariant
  subspace, or a new state satisfying (21) on at most `⌈m/2⌉` symbols with a transversal of length
  `≤ 2^{(C+21) L(m,w)}`, for every Jordan constant `C` (`JordanSectionBound C`) and [KP89]. The
  computed subgroups are exactly the stabilizers used in `Groups/Halving` (via
  `homogeneous_explicit` for the homogeneous case), so its index lemmas apply. `homStepF_spec`
  covers the homogeneous part, under the hypotheses `HomCtx` that `homCtx_of_pickF_eq_large`
  establishes in the large case of the dichotomy.
* `terminalF_spec`, `loopF_spec` (the budget `expRest`, `step_le_expRest`, `final_exp_le`).
* `balancedSplitF_spec`: `BalancedSplit.spec` with the explicit constant
  `c = cOf C = 1763 (C + 21) + 32`.
* `balancedSplitOf : BalancedSplit`, and `isCompactIso_lipF_balancedSplitOf`: Theorem 1's output
  specification for `lipF` with `pointFilterOf` and `balancedSplitOf`, so no internal interface
  remains.

## Notes on the paper's argument

No gap was found. Points made explicit here:
* The objects whose stabilizers give the centralizers `C(F)`, `C(A)`, `C(B)`, `C(D)` are spanning
  lists of matrices (generators of `ker σ`, of `N₁`, a basis of `B` lifted to matrices, generators
  of `N₂ ∩ P₁`) under conjugation, compared by agreement on `T`; the stabilizer is exactly the
  centralizer, so the orbit length is the index bounded in Lemma 14. Centralizing `K` before `J`
  is not needed computationally (`C(J) ⊆ C(K)` as `K ⊆ J`); it only enters the index bound.
* `J` is selected by `dim A ≤ dim B`, both computed as ranks of restrictions to `T`.
* (27) is proved for every invariant `T` (`mem_summands_algT_iff`), so the summands are computed
  from equations in the original coordinates; the equations of `T` accumulate the rows of the
  matrices `f_j(z_u)` of Lemma 15. The heights of these equations are not bounded here.
* The subspace stabilizer of a balanced sum is taken in `P₀`, which permutes the ambient
  `N₁`-summands (`Isotypic.exists_perm_isotypicSummand`); its index is at most `2^{#summands} ≤ 2^w`.
-/

namespace SingleExponentialLIP.Algorithm.BalancedSplitF

open Matrix Submodule PairStabilizer Module Halving

variable {w : ℕ}

/-! ### The two halves of the symbols -/

section Halves

/-- The first `⌊m/2⌋` symbols (`Ω₁`). -/
def lowList (m : ℕ) : List (Fin m) := (List.finRange m).take (m / 2)

/-- The last `⌈m/2⌉` symbols (`Ω₂`). -/
def highList (m : ℕ) : List (Fin m) := (List.finRange m).drop (m / 2)

/-- `Ω₁` has no repetition. -/
theorem nodup_lowList (m : ℕ) : (lowList m).Nodup :=
  (List.nodup_finRange m).sublist (List.take_sublist _ _)

/-- `Ω₂` has no repetition. -/
theorem nodup_highList (m : ℕ) : (highList m).Nodup :=
  (List.nodup_finRange m).sublist (List.drop_sublist _ _)

/-- Membership in `Ω₁`. -/
theorem mem_lowList {m : ℕ} (i : Fin m) : i ∈ lowList m ↔ i.val < m / 2 := by
  rw [lowList, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp at hk ⊢
    omega
  · intro h
    exact ⟨i.val, by simp; omega, by simp⟩

/-- `Ω₂` is the complement of `Ω₁`. -/
theorem mem_highList_iff_not_mem_lowList {m : ℕ} (i : Fin m) :
    i ∈ highList m ↔ i ∉ lowList m := by
  have happ : lowList m ++ highList m = List.finRange m := List.take_append_drop _ _
  have hnd : (lowList m ++ highList m).Nodup := happ ▸ List.nodup_finRange m
  have hi : i ∈ lowList m ++ highList m := happ ▸ List.mem_finRange i
  constructor
  · intro h hl
    exact List.disjoint_of_nodup_append hnd hl h
  · intro h
    rcases List.mem_append.1 hi with h' | h'
    · exact absurd h' h
    · exact h'

/-- Membership in `Ω₂`. -/
theorem mem_highList {m : ℕ} (i : Fin m) : i ∈ highList m ↔ m / 2 ≤ i.val := by
  rw [mem_highList_iff_not_mem_lowList, mem_lowList]
  omega

/-- `|Ω₁| = ⌊m/2⌋`. -/
theorem length_lowList (m : ℕ) : (lowList m).length = m / 2 := by
  simp [lowList]
  omega

/-- `|Ω₂| = m - ⌊m/2⌋ = ⌈m/2⌉`. -/
theorem length_highList (m : ℕ) : (highList m).length = m - m / 2 := by
  simp [highList]

/-- The symbol action restricted to an invariant list of symbols (`Lemma10.restrictPerm`). -/
def restrictSym {m : ℕ} (l : List (Fin m)) (hl : l.Nodup)
    (sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)) (g : GL (Fin w) ℤ) : Equiv.Perm (Fin l.length) :=
  Lemma10.restrictPerm l hl (sym g)

/-- `restrictSym` is multiplicative on elements preserving the list. -/
theorem restrictSym_mul {m : ℕ} {l : List (Fin m)} (hl : l.Nodup)
    {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)} {g h : GL (Fin w) ℤ}
    (hgh : sym (g * h) = sym g * sym h) (hg : ∀ x, sym g x ∈ l ↔ x ∈ l)
    (hh : ∀ x, sym h x ∈ l ↔ x ∈ l) :
    restrictSym l hl sym (g * h) = restrictSym l hl sym g * restrictSym l hl sym h := by
  rw [restrictSym, restrictSym, restrictSym, hgh]
  exact Lemma10.restrictPerm_mul hl hg hh

/-- The restricted action is trivial iff the list is fixed pointwise. -/
theorem restrictSym_eq_one_iff {m : ℕ} {l : List (Fin m)} (hl : l.Nodup)
    {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)} {g : GL (Fin w) ℤ}
    (hg : ∀ x, sym g x ∈ l ↔ x ∈ l) :
    restrictSym l hl sym g = 1 ↔ ∀ x ∈ l, sym g x = x := by
  constructor
  · intro h x hx
    exact Lemma10.apply_eq_of_restrictPerm_eq_one hl hg h hx
  · intro h
    refine Equiv.ext fun k => List.nodup_iff_injective_get.1 hl ?_
    rw [restrictSym, Lemma10.get_restrictPerm hl hg, Equiv.Perm.one_apply]
    exact h _ (List.get_mem l k)

end Halves

/-! ### The dichotomy on dimensions -/

section Pick

/-- The first index of a list of naturals whose entry satisfies `p`. -/
def firstIdx (p : ℕ → Bool) : List ℕ → Option ℕ
  | [] => none
  | d :: ds => if p d then some 0 else (firstIdx p ds).map (· + 1)

/-- A returned index is valid and satisfies the test. -/
theorem firstIdx_some {p : ℕ → Bool} :
    ∀ {ds : List ℕ} {i : ℕ}, firstIdx p ds = some i → ∃ h : i < ds.length, p ds[i] = true
  | [], _, h => by simp [firstIdx] at h
  | d :: ds, i, h => by
    simp only [firstIdx] at h
    split_ifs at h with hd
    · cases h
      exact ⟨by simp, hd⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hlt, hp⟩ := firstIdx_some hj
      exact ⟨by simp; omega, hp⟩

/-- If no index is returned, no entry satisfies the test. -/
theorem firstIdx_none {p : ℕ → Bool} :
    ∀ {ds : List ℕ}, firstIdx p ds = none → ∀ d ∈ ds, p d = false
  | [], _, d, hd => absurd hd List.not_mem_nil
  | d :: ds, h, e, he => by
    simp only [firstIdx] at h
    split_ifs at h with hd
    rw [Option.map_eq_none_iff] at h
    rcases List.mem_cons.1 he with rfl | he
    · simpa using hd
    · exact firstIdx_none h e he

/-- The result of the dichotomy: a large summand, or the indices of a balanced sum. -/
inductive Pick where
  | large (i : ℕ)
  | balanced (I : List ℕ)

/-- The length of the shortest prefix whose sum reaches `w/3`. -/
def prefixLen (w : ℕ) (ds : List ℕ) : ℕ :=
  ((List.range (ds.length + 1)).find? fun k => decide (w ≤ 3 * (ds.take k).sum)).getD ds.length

/-- **The dichotomy of Lemma 14** ("If all dimensions are at most `2w/3`, choose a summand of
dimension at least `w/3`, or accumulate summands of dimension below `w/3` until their sum reaches
`w/3`. Otherwise the unique summand of dimension `> 2w/3` …"), on the list of dimensions. -/
def pickF (w : ℕ) (ds : List ℕ) : Pick :=
  match firstIdx (fun d => decide (2 * w < 3 * d)) ds with
  | some i => .large i
  | none =>
    match firstIdx (fun d => decide (w ≤ 3 * d)) ds with
    | some i => .balanced [i]
    | none => .balanced (List.range (prefixLen w ds))

/-- **The accumulated prefix**: if the entries are below `w/3` and sum to at least `w/3`, the shortest prefix reaching `w/3` has sum in `[w/3, 2w/3]`. -/
theorem prefixLen_spec {w : ℕ} {ds : List ℕ} (htot : w ≤ 3 * ds.sum)
    (hsmall : ∀ d ∈ ds, 3 * d < w) :
    prefixLen w ds ≤ ds.length ∧ w ≤ 3 * (ds.take (prefixLen w ds)).sum ∧
      3 * (ds.take (prefixLen w ds)).sum ≤ 2 * w := by
  set k := prefixLen w ds with hk
  have hex : ∃ x ∈ List.range (ds.length + 1), decide (w ≤ 3 * (ds.take x).sum) = true :=
    ⟨ds.length, List.mem_range.2 (by omega), by simpa using htot⟩
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 hex)
  have hkk' : k = k' := by rw [hk, prefixLen, hk', Option.getD_some]
  have hmem := List.mem_of_find?_eq_some hk'
  have hsat := List.find?_some hk'
  rw [List.mem_range] at hmem
  rw [decide_eq_true_iff] at hsat
  -- minimality: the previous prefix is below `w/3`
  have hmin : ∀ j < k', ¬ w ≤ 3 * (ds.take j).sum := by
    intro j hj hle
    have := List.find?_eq_some_iff_getElem.1 hk'
    obtain ⟨-, i, hi, hik, hbefore⟩ := this
    simp only [List.getElem_range] at hik
    subst hik
    have := hbefore j hj
    simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this hle
  refine ⟨by omega, hkk' ▸ hsat, ?_⟩
  rw [hkk']
  rcases Nat.eq_zero_or_pos k' with h0 | hpos
  · subst h0
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    have hj : j < ds.length := by omega
    rw [List.sum_take_succ ds j hj]
    have h1 := hmin j (by omega)
    have h2 := hsmall _ (List.getElem_mem hj)
    omega

end Pick

/-! ### Summand equations -/

section SumMat

variable (FO : FactorOracle) (mats : List (Isotypic.Mat w))

/-- `∏_{j ∈ I} f_j(z_u)`, whose kernel is the sum of the summands indexed by `I` (Lemma 15). -/
def sumMat (I : List ℕ) : Isotypic.Mat w :=
  (((List.finRange (Isotypic.minpolyFactors FO (Isotypic.centerGen mats)).length).filter
    fun j => decide (j.val ∈ I)).map
      fun j => Isotypic.evalZ (Isotypic.minpolyFactors FO (Isotypic.centerGen mats))[j]
        (Isotypic.centerGen mats)).prod

/-- The index set of a list of naturals. -/
def idxSet (I : List ℕ) : Finset (Fin (Isotypic.numSummands FO mats)) :=
  Finset.univ.filter fun j => j.val ∈ I

variable {FO mats}

/-- **Lemma 15 (sums of summands)**: the kernel of `sumMat I` is `⨆_{j ∈ I} E_j`. -/
theorem ker_sumMat (I : List ℕ) :
    LinearMap.ker (sumMat FO mats I).mulVecLin = ⨆ j ∈ idxSet FO mats I, ES FO mats j := by
  have h := Isotypic.span_summandSumBasisAt FO (Isotypic.centerGen mats) (idxSet FO mats I)
  rw [Isotypic.summandSumBasisAt, Isotypic.span_kerBasis] at h
  have hfilter : ((List.finRange (Isotypic.minpolyFactors FO (Isotypic.centerGen mats)).length).filter
      fun j => decide (j ∈ idxSet FO mats I)) =
      ((List.finRange (Isotypic.minpolyFactors FO (Isotypic.centerGen mats)).length).filter
      fun j => decide (j.val ∈ I)) := by
    refine List.filter_congr fun j _ => ?_
    simp [idxSet]
  rw [hfilter] at h
  exact h

/-- The equations of `T ∩ ⨆_{j ∈ I} E_j`. -/
theorem eqsSub_sumMat (eqs : List (Vec w)) (I : List ℕ) :
    eqsSub (eqs ++ rowsOf (sumMat FO mats I)) = eqsSub eqs ⊓ ⨆ j ∈ idxSet FO mats I, ES FO mats j := by
  rw [eqsSub_append, eqsSub_rowsOf, ker_sumMat]

/-- The index set of a single index. -/
theorem idxSet_singleton (j : Fin (Isotypic.numSummands FO mats)) :
    idxSet FO mats [j.val] = {j} := by
  ext i
  simp [idxSet, Fin.ext_iff]

/-- The equations of `T ∩ E_j`. -/
theorem eqsSub_sumMat_singleton (eqs : List (Vec w)) (j : Fin (Isotypic.numSummands FO mats)) :
    eqsSub (eqs ++ rowsOf (sumMat FO mats [j.val])) = eqsSub eqs ⊓ ES FO mats j := by
  rw [eqsSub_sumMat, idxSet_singleton]
  simp

end SumMat

/-! ### The halving step -/

/-- **A state** of Lemma 16's construction: generators of `Γ`, the symbol action (a function on
matrices, multiplicative on `Γ`), and the equations of `T` in the original coordinates. -/
structure HState (w : ℕ) where
  /-- The number of symbols. -/
  m : ℕ
  /-- Generators of `Γ`. -/
  gens : List (GL (Fin w) ℤ)
  /-- The action on the symbols. -/
  sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)
  /-- The equations of `T` (rows). -/
  eqs : List (Vec w)

/-- The outcome of a halving step: a balanced subspace (generators of `H`, a transversal, a basis
of `S`), or a new state (with a transversal). -/
inductive StepOut (w : ℕ) where
  | balanced (H tr : List (GL (Fin w) ℤ)) (S : List (Vec w))
  | next (st : HState w) (tr : List (GL (Fin w) ℤ))

/-- The dimensions of the intersections of `T` with the summands for `mats`. -/
def dimsF (FO : FactorOracle) (mats : List (Isotypic.Mat w)) (eqs : List (Vec w)) : List ℕ :=
  (List.range (Isotypic.minpolyFactors FO (Isotypic.centerGen mats)).length).map fun j =>
    (eqsBasis (eqs ++ rowsOf (sumMat FO mats [j]))).length

/-- **The homogeneous part of the halving step** (Lemma 14, after restricting to the large
`N₁`-summand, equations `eqs'`): compute `B = End_A(T)`, select `J`, centralize it; in case
`J = B` also centralize `D = ρ(N₂ ∩ P₁)` and split along the `ρ(N₂ ∩ P₂)`-isotypic summands. -/
def homStepF (M : MembershipOracle) (FO : FactorOracle) (m : ℕ)
    (sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)) (g₀ : List (GL (Fin w) ℤ))
    (mats₁ : List (Isotypic.Mat w)) (eqs' : List (Vec w)) (tr : List (GL (Fin w) ℤ)) :
    StepOut w :=
  let Tb' := eqsBasis eqs'
  let Bb := centBasis eqs' Tb' mats₁
  if resRank Tb' (Isotypic.algBasis mats₁) ≤ resRank Tb' Bb then
    let r₃ := stabF M g₀ conjAct (agreeB Tb') mats₁
    .next ⟨(lowList m).length, r₃.1, restrictSym (lowList m) (nodup_lowList m) sym, eqs'⟩
      (prodTransversal tr r₃.2)
  else
    let r₃ := stabF M g₀ conjAct (agreeB Tb') Bb
    let n₂ := kerGensF M r₃.1 (restrictSym (highList m) (nodup_highList m) sym)
    let r₄ := stabF M r₃.1 conjAct (agreeB Tb') (n₂.map rm)
    let n₂' := kerGensF M r₄.1 (restrictSym (highList m) (nodup_highList m) sym)
    let mats₂ := n₂'.map rm
    let tr' := prodTransversal tr (prodTransversal r₃.2 r₄.2)
    match pickF w (dimsF FO mats₂ eqs') with
    | .balanced I => .balanced r₄.1 tr' (eqsBasis (eqs' ++ rowsOf (sumMat FO mats₂ I)))
    | .large j => .next ⟨(highList m).length, r₄.1,
        restrictSym (highList m) (nodup_highList m) sym, eqs' ++ rowsOf (sumMat FO mats₂ [j])⟩ tr'

/-- **The halving step** (Lemma 14, computed). From a state `(Γ, σ, T)`: the setwise stabilizer
`P_s` of `Ω₁` (orbit search on symbol sets), the centralizer `P₀` of `F = ℚ[ρ(ker σ)]` in it
(orbit search on the restricted kernel generators under conjugation, `ker σ` by `pstab`),
`N₁ = ker(P₀ → Sym(Ω₁))` (by `pstab`), and the intersections of `T` with the ambient
`N₁`-isotypic summands (Lemma 15, equations in the original coordinates). A balanced sum gives
its stabilizer (orbit search on subspaces); otherwise the large summand is passed to `homStepF`. -/
def halvingStepF (M : MembershipOracle) (FO : FactorOracle) (st : HState w) : StepOut w :=
  let r₁ := stabF M st.gens (finsetAct st.sym) (fun a b => decide (a = b)) (lowList st.m).toFinset
  let kg := kerGensF M st.gens st.sym
  let r₂ := stabF M r₁.1 conjAct (agreeB (eqsBasis st.eqs)) (kg.map rm)
  let n₁ := kerGensF M r₂.1 (restrictSym (lowList st.m) (nodup_lowList st.m) st.sym)
  let mats₁ := n₁.map rm
  match pickF w (dimsF FO mats₁ st.eqs) with
  | .balanced I =>
    let Sb := eqsBasis (st.eqs ++ rowsOf (sumMat FO mats₁ I))
    let r₃ := stabF M r₂.1 vecAct spanEqB Sb
    .balanced r₃.1 (prodTransversal r₁.2 (prodTransversal r₂.2 r₃.2)) Sb
  | .large i =>
    homStepF M FO st.m st.sym r₂.1 mats₁ (st.eqs ++ rowsOf (sumMat FO mats₁ [i]))
      (prodTransversal r₁.2 r₂.2)

/-! ### Transversals -/

section Trans

variable {Γ : Type*} [Group Γ]

/-- `tr` is a left transversal of `H` in `G`: contained in `G`, covering the left cosets of `H`
in `G`, and meeting each coset at most once. -/
def IsLeftTransversal (G H : Subgroup Γ) (tr : List Γ) : Prop :=
  (∀ t ∈ tr, t ∈ G) ∧ (∀ g ∈ G, ∃ t ∈ tr, ∃ h ∈ H, g = t * h) ∧
    ∀ t ∈ tr, ∀ t' ∈ tr, t⁻¹ * t' ∈ H → t = t'

/-- **Products of transversals** (`PairStabilizer.prodTransversal_spec`). -/
theorem IsLeftTransversal.prod {G H J : Subgroup Γ} {tr₁ tr₂ : List Γ} (h₁ : IsLeftTransversal G H tr₁)
    (h₂ : IsLeftTransversal H J tr₂) (hJH : J ≤ H) (hHG : H ≤ G) :
    IsLeftTransversal G J (prodTransversal tr₁ tr₂) :=
  prodTransversal_spec hJH hHG h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2

/-- A transversal with the stabilizer data of `stabF`. -/
theorem stabF_isLeftTransversal (M : MembershipOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {gens : List (GL (Fin w) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {X : Type*}
    {act : GL (Fin w) ℤ → X → X} {r : X → X → Bool} {rel : X → X → Prop} {x₀ : X}
    (hact : ActSpec (subAct gens act) r rel (subGens gens)) :
    (∀ g, g ∈ closureList (stabF M gens act r x₀).1 ↔
      g ∈ closureList gens ∧ rel (act g x₀) x₀) ∧
    IsLeftTransversal (closureList gens) (closureList (stabF M gens act r x₀).1) (stabF M gens act r x₀).2 ∧
    (stabF M gens act r x₀).2.length ≤
      (closureList (stabF M gens act r x₀).1).relIndex (closureList gens) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := stabF_spec M hQ hgens hact
  have := (finite_and_card_le hQ hgens).1
  exact ⟨h1, ⟨h2, h3, h4⟩, length_le_relIndex _ h5 h2 h4⟩

/-- The generators of a stabilizer are isometries. -/
theorem stabF_iso (M : MembershipOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {gens : List (GL (Fin w) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {X : Type*}
    (act : GL (Fin w) ℤ → X → X) (r : X → X → Bool) (x₀ : X) :
    ∀ g ∈ (stabF M gens act r x₀).1, IsQIsometry Q g := by
  intro g hg
  have hall : ∀ y ∈ ((actSchreier (subAct gens act) r (subGens gens) x₀ (orbitFuel w)).map
      fun y => (y.1 : GL (Fin w) ℤ)), IsQIsometry Q y := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact closure_le_aut hgens z.1.2
  rcases (matPrune_spec M hQ _ [] (fun _ h => absurd h List.not_mem_nil) hall).2.1 g hg with
    h | h
  · exact absurd h List.not_mem_nil
  · exact hall g h

/-- The generators of a kernel are isometries. -/
theorem kerGensF_iso (M : MembershipOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {gens : List (GL (Fin w) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {k : ℕ}
    (α : GL (Fin w) ℤ → Equiv.Perm (Fin k)) : ∀ g ∈ kerGensF M gens α, IsQIsometry Q g := by
  intro g hg
  have hall : ∀ y ∈ ((PermGroup.pstab M (gens.map (combinedPermFun α))
      ((List.finRange k).map (Fin.natAdd (3 ^ w)))).map fun x => SLP.eval gens x.2),
      IsQIsometry Q y := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact isQIsometry_eval hgens x.2
  rcases (matPrune_spec M hQ _ [] (fun _ h => absurd h List.not_mem_nil) hall).2.1 g hg with
    h | h
  · exact absurd h List.not_mem_nil
  · exact hall g h

end Trans

/-! ### Subgroups of subgroups -/

theorem relIndex_eq_index_comap {Γ : Type*} [Group Γ] (H K : Subgroup Γ) :
    H.relIndex K = (H.comap K.subtype).index := by
  rw [Subgroup.index_comap, Subgroup.range_subtype]

/-! ### Finite matrix groups as groups of units -/

/-- The rational matrices of a matrix group, as units. -/
def glUnits (w : ℕ) : GL (Fin w) ℤ →* (Isotypic.Mat w)ˣ :=
  Units.map (RingHom.mapMatrix (Int.castRingHom ℚ)).toMonoidHom

/-- The units `glUnits w g` are the rational matrices `rm g`. -/
theorem coe_glUnits (g : GL (Fin w) ℤ) : ((glUnits w g : (Isotypic.Mat w)ˣ) : Isotypic.Mat w) = rm g :=
  rfl

/-- The units given by the generators of a finite matrix group lie in a finite group of units. -/
theorem finite_units_of {Q : Isotypic.Mat w} (hQ : Q.PosDef) {ns : List (GL (Fin w) ℤ)}
    (hns : ∀ n ∈ ns, IsQIsometry Q n) :
    Finite ((closureList ns).map (glUnits w)) ∧
      ∀ X ∈ ns.map rm, ∃ h ∈ (closureList ns).map (glUnits w), (h : Isotypic.Mat w) = X := by
  have := (finite_and_card_le hQ hns).1
  refine ⟨Finite.of_surjective (fun g : closureList ns => (⟨glUnits w g, g, g.2, rfl⟩ :
    (closureList ns).map (glUnits w))) ?_, ?_⟩
  · rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  · intro X hX
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    exact ⟨glUnits w n, ⟨n, Subgroup.subset_closure hn, rfl⟩, rfl⟩

/-- Semisimplicity and the idempotent data for the generators of a finite matrix group. -/
theorem semisimple_and_idemData (FO : FactorOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {ns : List (GL (Fin w) ℤ)} (hns : ∀ n ∈ ns, IsQIsometry Q n) :
    IsSemisimpleRing (Isotypic.genAlg (ns.map rm)) ∧ ∃ e, IdemData FO (ns.map rm) e := by
  obtain ⟨hfin, hH⟩ := finite_units_of hQ hns
  exact ⟨Isotypic.isSemisimpleRing_genAlg _ _ hH, exists_idemData FO _ _ hH⟩

/-! ### Restrictions and representations -/

section Rep

variable {T : Submodule ℚ (Vec w)}

/-- Invariance under the generators gives invariance under the group. -/
theorem preservesT_closure_of_gens {gens : List (GL (Fin w) ℤ)} (h : ∀ g ∈ gens, PreservesT T (rm g)) :
    ∀ g ∈ closureList gens, PreservesT T (rm g) :=
  invariant_closure h

/-- Two matrices commute on `T` iff their restrictions commute. -/
theorem resT_comm_iff {X Y : Isotypic.Mat w} (hX : PreservesT T X) (hY : PreservesT T Y) :
    resT T X * resT T Y = resT T Y * resT T X ↔ ∀ v ∈ T, (X * Y) *ᵥ v = (Y * X) *ᵥ v := by
  rw [← resT_mul hX hY, ← resT_mul hY hX, resT_eq_iff (hX.mul hY) (hY.mul hX)]

/-- Conjugation fixes a matrix on `T` iff the restrictions commute. -/
theorem conj_agree_iff {g : GL (Fin w) ℤ} {X : Isotypic.Mat w} (hg : PreservesT T (rm g))
    (hg' : PreservesT T (rm g⁻¹)) (hX : PreservesT T X) :
    (∀ v ∈ T, (rm g * X * rm g⁻¹) *ᵥ v = X *ᵥ v) ↔
      resT T (rm g) * resT T X = resT T X * resT T (rm g) := by
  rw [resT_comm_iff hg hX]
  constructor
  · intro h v hv
    have := h _ (hg v hv)
    rw [← mulVec_mulVec _ (rm g * X) (rm g⁻¹), rm_inv_mulVec_mulVec] at this
    rw [this, mulVec_mulVec]
  · intro h v hv
    have := h _ (hg' v hv)
    rw [← mulVec_mulVec _ (rm g * X) (rm g⁻¹), this, ← mulVec_mulVec, rm_mulVec_inv_mulVec]

/-- The image of a `T`-submodule under a restricted matrix. -/
theorem map_resT_map_subtype {X : Isotypic.Mat w} (hX : PreservesT T X) (S : Submodule ℚ T) :
    (S.map (resT T X)).map T.subtype = (S.map T.subtype).map X.mulVecLin := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext v
  simp [resT_apply hX]

end Rep

end SingleExponentialLIP.Algorithm.BalancedSplitF

namespace SingleExponentialLIP.Algorithm.BalancedSplitF

open Matrix Submodule PairStabilizer Module Halving

variable {w : ℕ}

/-- The additive group structure of a subspace (a shortcut that type-class search does not find
reliably inside the endomorphism ring of the subspace; as in `Algorithm/Isotypic.lean`). -/
local instance (priority := high) addCommGroupSubspaceBSF (V : Submodule ℚ (Vec w)) :
    AddCommGroup V :=
  Submodule.addCommGroup V

/-! ### The invariant (21) and the specification of a step -/

/-- The algebra `F = ℚ[ρ(ker σ)]` on `T`, for a group `K` with symbol action `sym`. -/
noncomputable def kerAlgT {m : ℕ} (K : Subgroup (GL (Fin w) ℤ))
    (sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)) (T : Submodule ℚ (Vec w)) :
    Subalgebra ℚ (Module.End ℚ T) :=
  Algebra.adjoin ℚ ((fun g => resT T (rm g)) '' {g | g ∈ K ∧ sym g = 1})

/-- **The invariant (21)** of a concrete state: the generators are integral isometries, the symbol
action is multiplicative on `Γ`, `T` is `Γ`-invariant with `dim T > 2w/3`, and `F = ℚ[ρ(ker σ)]`
is a field. -/
structure StateInv (Q : Isotypic.Mat w) (st : HState w) : Prop where
  iso : ∀ g ∈ st.gens, IsQIsometry Q g
  mul : ∀ g ∈ closureList st.gens, ∀ h ∈ closureList st.gens,
    st.sym (g * h) = st.sym g * st.sym h
  inv : ∀ g ∈ st.gens, PreservesT (eqsSub st.eqs) (rm g)
  lt : 2 * w < 3 * finrank ℚ (eqsSub st.eqs)
  field : IsField (kerAlgT (closureList st.gens) st.sym (eqsSub st.eqs))

/-- **The specification of a halving step** from a state with group `Γ` on `m` symbols, for a
Jordan constant `C`: either a subgroup `H ≤ Γ` (isometries), a transversal of `H` in `Γ` of length
`≤ 2^{(C+21)(L(m,w)+w)}`, and an independent basis of an `H`-invariant balanced subspace; or a new
state satisfying (21) with at most `⌈m/2⌉` symbols and a subgroup of `Γ`, with a transversal of
length `≤ 2^{(C+21) L(m,w)}`. -/
def StepSpec (Q : Isotypic.Mat w) (Γ : Subgroup (GL (Fin w) ℤ)) (m C : ℕ) : StepOut w → Prop
  | .balanced H tr S => (∀ h ∈ H, IsQIsometry Q h) ∧ closureList H ≤ Γ ∧
      IsLeftTransversal Γ (closureList H) tr ∧ tr.length ≤ 2 ^ ((C + 21) * (halvingL m w + w)) ∧
      LinearIndependent ℚ S.get ∧ (∀ h ∈ H, ∀ v ∈ S, rm h *ᵥ v ∈ span ℚ {x | x ∈ S}) ∧
      w ≤ 3 * S.length ∧ 3 * S.length ≤ 2 * w
  | .next st' tr => StateInv Q st' ∧ st'.m ≤ (m + 1) / 2 ∧ closureList st'.gens ≤ Γ ∧
      IsLeftTransversal Γ (closureList st'.gens) tr ∧ tr.length ≤ 2 ^ ((C + 21) * halvingL m w)

/-! ### Algebra facts -/

section AlgFacts

variable {T : Submodule ℚ (Vec w)}

/-- Commuting with `algT` is commuting with its generators. -/
theorem comm_algT_iff {mats : List (Isotypic.Mat w)} (u : Module.End ℚ T) :
    (∀ y ∈ algT mats T, u * y = y * u) ↔ ∀ X ∈ mats, u * resT T X = resT T X * u := by
  constructor
  · exact fun h X hX => h _ (Algebra.subset_adjoin ⟨X, hX, rfl⟩)
  · intro h y hy
    refine commute_of_mem_adjoin ?_ hy
    rintro _ ⟨X, hX, rfl⟩
    exact h X hX

/-- Commuting with a span is commuting with its generators. -/
theorem comm_span_iff {S : Set (Module.End ℚ T)} (u : Module.End ℚ T) :
    (∀ y ∈ span ℚ S, u * y = y * u) ↔ ∀ x ∈ S, u * x = x * u := by
  constructor
  · exact fun h x hx => h x (subset_span hx)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [mul_zero, zero_mul]
    | add x z _ _ hx hz => rw [mul_add, add_mul, hx, hz]
    | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]

/-- The restricted algebra of a semisimple algebra is semisimple. -/
theorem isSemisimpleRing_algT {mats : List (Isotypic.Mat w)} (hT : ∀ X ∈ mats, PreservesT T X)
    [IsSemisimpleRing (Isotypic.genAlg mats)] : IsSemisimpleRing (algT mats T) := by
  let f : Isotypic.genAlg mats →+* algT mats T :=
    { toFun := fun a => ⟨resT T a, resT_mem_algT hT a.2⟩
      map_one' := Subtype.ext resT_one
      map_mul' := fun a b =>
        Subtype.ext (resT_mul (preservesT_of_mem_genAlg hT a.2) (preservesT_of_mem_genAlg hT b.2))
      map_zero' := Subtype.ext resT_zero
      map_add' := fun a b =>
        Subtype.ext (resT_add (preservesT_of_mem_genAlg hT a.2) (preservesT_of_mem_genAlg hT b.2)) }
  refine RingHom.isSemisimpleRing_of_surjective f ?_
  rintro ⟨y, hy⟩
  obtain ⟨a, ha⟩ := exists_of_mem_algT hT hy
  exact ⟨a, Subtype.ext ha⟩

/-- **Inside one ambient summand, the restricted algebra has the single summand `T`.** -/
theorem summands_algT_eq_top {FO : FactorOracle} {mats : List (Isotypic.Mat w)}
    {e : Fin (Isotypic.numSummands FO mats) → Isotypic.Mat w} (he : IdemData FO mats e)
    [IsSemisimpleRing (Isotypic.genAlg mats)] (hT : ∀ X ∈ mats, PreservesT T X)
    {j : Fin (Isotypic.numSummands FO mats)} (hle : T ≤ ES FO mats j) :
    ∀ W ∈ summands (algT mats T), W = ⊤ := by
  intro W hW
  obtain ⟨i, hi, rfl⟩ := (mem_summands_algT_iff he hT W).1 hW
  by_cases hij : i = j
  · subst hij
    rw [eq_top_iff]
    intro v _
    exact hle v.2
  · exfalso
    apply hi
    have hd : Disjoint (ES FO mats i) (ES FO mats j) :=
      (Isotypic.iSupIndep_isotypicSummand FO mats).pairwiseDisjoint hij
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hvT, hvE⟩ := Submodule.mem_inf.1 hv
    exact (Submodule.disjoint_def.1 hd) v hvE (hle hvT)

/-- Invariance of `T ∩ E_j` under matrices commuting with `algT` on `T`. -/
theorem preservesT_inf_ES_of_comm {FO : FactorOracle} {mats : List (Isotypic.Mat w)}
    {e : Fin (Isotypic.numSummands FO mats) → Isotypic.Mat w} (he : IdemData FO mats e)
    [IsSemisimpleRing (Isotypic.genAlg mats)] (hT : ∀ X ∈ mats, PreservesT T X) {Y : Isotypic.Mat w}
    (hY : PreservesT T Y) (hcomm : ∀ X ∈ mats, resT T Y * resT T X = resT T X * resT T Y)
    (j : Fin (Isotypic.numSummands FO mats)) : PreservesT (T ⊓ ES FO mats j) Y := by
  intro v hv
  by_cases hj : T ⊓ ES FO mats j = ⊥
  · rw [hj] at hv ⊢
    rw [Submodule.mem_bot] at hv
    rw [hv, mulVec_zero]
    exact Submodule.zero_mem _
  have hW := (mem_summands_algT_iff he hT ((ES FO mats j).comap T.subtype)).2 ⟨j, hj, rfl⟩
  obtain ⟨hvT, hvE⟩ := Submodule.mem_inf.1 hv
  have h := mapsTo_summands_of_commute hW ((comm_algT_iff (resT T Y)).2 hcomm)
    (v := ⟨v, hvT⟩) hvE
  rw [Submodule.mem_comap, Submodule.subtype_apply, resT_apply hY] at h
  exact Submodule.mem_inf.2 ⟨hY v hvT, h⟩

/-- Invariance of a sum of intersections. -/
theorem preservesT_inf_iSup_ES_of_comm {FO : FactorOracle} {mats : List (Isotypic.Mat w)}
    {e : Fin (Isotypic.numSummands FO mats) → Isotypic.Mat w} (he : IdemData FO mats e)
    [IsSemisimpleRing (Isotypic.genAlg mats)] (hT : ∀ X ∈ mats, PreservesT T X) {Y : Isotypic.Mat w}
    (hY : PreservesT T Y) (hcomm : ∀ X ∈ mats, resT T Y * resT T X = resT T X * resT T Y)
    (I : Finset (Fin (Isotypic.numSummands FO mats))) :
    PreservesT (T ⊓ ⨆ j ∈ I, ES FO mats j) Y := by
  rw [inf_iSup_ES_eq he hT I]
  intro v hv
  induction hv using Submodule.iSup_induction' with
  | mem j x hx =>
    induction hx using Submodule.iSup_induction' with
    | mem hj y hy =>
      exact (le_biSup (fun j => T ⊓ ES FO mats j) hj) (preservesT_inf_ES_of_comm he hT hY hcomm j y hy)
    | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy

end AlgFacts

/-! ### The dimension list -/

section Dims

variable {FO : FactorOracle} {mats : List (Isotypic.Mat w)}

/-- The computed dimension list, as dimensions of the intersections `T ∩ E_j`. -/
theorem dimsF_eq (eqs : List (Vec w)) :
    dimsF FO mats eqs = (List.range (Isotypic.numSummands FO mats)).map fun j =>
      if h : j < Isotypic.numSummands FO mats then
        finrank ℚ ↥(eqsSub eqs ⊓ ES FO mats ⟨j, h⟩) else 0 := by
  unfold dimsF
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < Isotypic.numSummands FO mats := List.mem_range.1 hj
  rw [dite_eq_left hj', length_eqsBasis]
  have := eqsSub_sumMat_singleton (FO := FO) (mats := mats) eqs ⟨j, hj'⟩
  rw [this]

/-- **The dichotomy, on dimension functions.** If the dimensions sum to more than `2w/3`, `pickF`
returns a summand of dimension `> 2w/3`, or index set with sum in `[w/3, 2w/3]`. -/
theorem pickF_spec {n w : ℕ} (d : Fin n → ℕ) (htot : 2 * w < 3 * ∑ j, d j) :
    let ds := (List.range n).map fun j => if h : j < n then d ⟨j, h⟩ else 0
    (∀ i, pickF w ds = .large i → ∃ h : i < n, 2 * w < 3 * d ⟨i, h⟩) ∧
    (∀ I, pickF w ds = .balanced I →
      w ≤ 3 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ∈ I), d j ∧
        3 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ∈ I), d j ≤ 2 * w) := by
  intro ds
  have hlen : ds.length = n := by simp [ds]
  have hget : ∀ (i : ℕ) (hi : i < ds.length), ds[i] = d ⟨i, hlen ▸ hi⟩ := by
    intro i hi
    simp [ds, dite_eq_left (hlen ▸ hi : i < n)]
  have hsum : ds.sum = ∑ j, d j := by
    simp only [ds]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  -- sums over index sets of the forms `[i]` and `range k`
  have hsingle : ∀ i (hi : i < n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ∈ [i]), d j = d ⟨i, hi⟩ := by
    intro i hi
    have : Finset.univ.filter (fun j : Fin n => j.val ∈ [i]) = {⟨i, hi⟩} := by
      ext j
      simp [Fin.ext_iff]
    rw [this, Finset.sum_singleton]
  have hrange : ∀ k ≤ n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ∈ List.range k), d j = (ds.take k).sum := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < ds.length := by omega
      rw [List.sum_take_succ ds k hk', ← ih (by omega), hget k hk']
      have : Finset.univ.filter (fun j : Fin n => j.val ∈ List.range (k + 1)) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin n => j.val ∈ List.range k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range,
          Finset.mem_insert, Fin.ext_iff]
        omega
      rw [this, Finset.sum_insert (by simp), add_comm]
  constructor
  · intro i hi
    simp only [pickF] at hi
    split at hi
    · next j hj =>
      cases hi
      obtain ⟨hlt, hp⟩ := firstIdx_some hj
      rw [decide_eq_true_iff, hget] at hp
      exact ⟨hlen ▸ hlt, hp⟩
    · split at hi <;> exact absurd hi (by simp)
  · intro I hI
    simp only [pickF] at hI
    split at hI
    · exact absurd hI (by simp)
    · next hnone =>
      have hbig : ∀ x ∈ ds, ¬ 2 * w < 3 * x := fun x hx => by
        have := firstIdx_none hnone x hx
        simpa using this
      split at hI
      · next j hj =>
        cases hI
        obtain ⟨hlt, hp⟩ := firstIdx_some hj
        rw [decide_eq_true_iff, hget] at hp
        rw [hsingle j (hlen ▸ hlt)]
        refine ⟨hp, ?_⟩
        have := hbig _ (List.getElem_mem hlt)
        rw [hget] at this
        omega
      · next hnone' =>
        cases hI
        have hsmall : ∀ x ∈ ds, 3 * x < w := fun x hx => by
          have := firstIdx_none hnone' x hx
          simp at this
          omega
        obtain ⟨hk, h1, h2⟩ := prefixLen_spec (w := w) (ds := ds) (by omega) hsmall
        rw [hrange _ (hlen ▸ hk)]
        exact ⟨h1, h2⟩

end Dims

/-! ### Helpers for the conjugation stabilizers -/

section Helpers

variable {T : Submodule ℚ (Vec w)}

/-- **The conjugation stabilizer is a centralizer**: the computed subgroup consists of the
elements whose restrictions to `T` commute with the restrictions of the listed matrices. -/
theorem mem_conjStab_iff (M : MembershipOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {gens : List (GL (Fin w) ℤ)} (hgens : ∀ g ∈ gens, IsQIsometry Q g) {Tb : List (Vec w)}
    (hTb : span ℚ {x | x ∈ Tb} = T) (hT : ∀ g ∈ gens, PreservesT T (rm g))
    {Xs : List (Isotypic.Mat w)} (hXs : ∀ X ∈ Xs, PreservesT T X) (g : GL (Fin w) ℤ) :
    g ∈ closureList (stabF M gens conjAct (agreeB Tb) Xs).1 ↔
      g ∈ closureList gens ∧ ∀ X ∈ Xs, resT T (rm g) * resT T X = resT T X * resT T (rm g) := by
  have hT' : ∀ g ∈ gens, ∀ v ∈ span ℚ {x | x ∈ Tb}, rm g *ᵥ v ∈ span ℚ {x | x ∈ Tb} := by
    rw [hTb]
    exact hT
  rw [(stabF_isLeftTransversal M hQ hgens (actSpec_conj gens Tb hT')).1, hTb]
  constructor
  · rintro ⟨hg, hagree⟩
    have hgi := invariant_closure hT g hg
    have hgi' := invariant_closure hT _ (Subgroup.inv_mem _ hg)
    refine ⟨hg, fun X hX => ?_⟩
    rw [conjAct, agreeOn_map_iff] at hagree
    exact (conj_agree_iff hgi hgi' (hXs X hX)).1 (hagree X hX)
  · rintro ⟨hg, hcomm⟩
    have hgi := invariant_closure hT g hg
    have hgi' := invariant_closure hT _ (Subgroup.inv_mem _ hg)
    refine ⟨hg, ?_⟩
    rw [conjAct, agreeOn_map_iff]
    exact fun X hX => (conj_agree_iff hgi hgi' (hXs X hX)).2 (hcomm X hX)

/-- Restrictions of the elements of a finite generated group lie in the generated algebra. -/
theorem resT_mem_algT_of_closure {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {ns : List (GL (Fin w) ℤ)} (hns : ∀ n ∈ ns, IsQIsometry Q n) (hT : ∀ n ∈ ns, PreservesT T (rm n))
    {p : GL (Fin w) ℤ} (hp : p ∈ closureList ns) : resT T (rm p) ∈ algT (ns.map rm) T := by
  have := (finite_and_card_le hQ hns).1
  have hK : ∀ g ∈ closureList ns, PreservesT T (rm g) := invariant_closure hT
  rw [← adjoin_repT_closure (closureList ns) hK (fun n hn => Subgroup.subset_closure hn)]
  exact Algebra.subset_adjoin ⟨⟨p, hp⟩, hp, rfl⟩

/-- Commuting with the generators of a finite group gives commuting with all its elements. -/
theorem comm_closure_of_comm {Q : Isotypic.Mat w} (hQ : Q.PosDef) {ns : List (GL (Fin w) ℤ)}
    (hns : ∀ n ∈ ns, IsQIsometry Q n) (hT : ∀ n ∈ ns, PreservesT T (rm n)) {u : Module.End ℚ T}
    (hu : ∀ n ∈ ns, u * resT T (rm n) = resT T (rm n) * u) :
    ∀ p ∈ closureList ns, u * resT T (rm p) = resT T (rm p) * u := by
  intro p hp
  refine (comm_algT_iff u).2 ?_ _ (resT_mem_algT_of_closure hQ hns hT hp)
  intro X hX
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
  exact hu n hn

/-- The kernel algebra, through the generators of the kernel. -/
theorem kerAlgT_eq_algT {Q : Isotypic.Mat w} (hQ : Q.PosDef) {m : ℕ}
    {K : Subgroup (GL (Fin w) ℤ)} {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)}
    {ns : List (GL (Fin w) ℤ)} (hns : ∀ n ∈ ns, IsQIsometry Q n) (hT : ∀ n ∈ ns, PreservesT T (rm n))
    (hker : ∀ g, g ∈ closureList ns ↔ g ∈ K ∧ sym g = 1) :
    kerAlgT K sym T = algT (ns.map rm) T := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨g, hg, rfl⟩
    exact resT_mem_algT_of_closure hQ hns hT ((hker g).2 hg)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    exact Algebra.subset_adjoin ⟨n, (hker n).1 (Subgroup.subset_closure hn), rfl⟩

end Helpers

/-! ### The homogeneous part -/

/-- **The hypotheses of the homogeneous part** (after the large `N₁`-summand `T' = eqsSub eqs'`
was found): `P₀ = ⟨g₀⟩` stabilizes `Ω₁` and `T'`, `N₁ = ⟨n₁⟩` is its kernel on `Ω₁`, the
restricted algebra `A = ℚ[ρ(N₁)]` is simple, and `P₀` centralizes `ρ(ker σ)` on `T'`. -/
structure HomCtx (Q : Isotypic.Mat w) (m : ℕ) (sym : GL (Fin w) ℤ → Equiv.Perm (Fin m))
    (g₀ n₁ : List (GL (Fin w) ℤ)) (eqs' : List (Vec w)) : Prop where
  iso₀ : ∀ g ∈ g₀, IsQIsometry Q g
  iso₁ : ∀ g ∈ n₁, IsQIsometry Q g
  mul : ∀ g ∈ closureList g₀, ∀ h ∈ closureList g₀, sym (g * h) = sym g * sym h
  low : ∀ g ∈ closureList g₀, ∀ x, sym g x ∈ lowList m ↔ x ∈ lowList m
  ker₁ : ∀ g, g ∈ closureList n₁ ↔ g ∈ closureList g₀ ∧ ∀ x ∈ lowList m, sym g x = x
  inv : ∀ g ∈ g₀, PreservesT (eqsSub eqs') (rm g)
  lt : 2 * w < 3 * finrank ℚ (eqsSub eqs')
  simple : IsSimpleRing (algT (n₁.map rm) (eqsSub eqs'))
  cen : ∀ g ∈ closureList g₀, ∀ c ∈ closureList g₀, sym c = 1 →
    resT (eqsSub eqs') (rm g) * resT (eqsSub eqs') (rm c) =
      resT (eqsSub eqs') (rm c) * resT (eqsSub eqs') (rm g)

/-- Elements of `P₀` preserve `Ω₂`. -/
theorem HomCtx.high {Q : Isotypic.Mat w} {m : ℕ} {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)}
    {g₀ n₁ : List (GL (Fin w) ℤ)} {eqs' : List (Vec w)} (h : HomCtx Q m sym g₀ n₁ eqs') :
    ∀ g ∈ closureList g₀, ∀ x, sym g x ∈ highList m ↔ x ∈ highList m := fun g hg x => by
  rw [mem_highList_iff_not_mem_lowList, mem_highList_iff_not_mem_lowList, h.low g hg x]

/-- **Specification of the homogeneous part** (Lemma 14 after the restriction to the large
`N₁`-summand): under `HomCtx`, given a transversal of `P₀ = ⟨g₀⟩` in `Γ` of length `≤ 2^m w`,
the outcome of `homStepF` meets `StepSpec`. The computed subgroups are exactly those of
`homogeneous_explicit`: `P₁ = C(J)` (`J = A` or `B`, selected by the computed dimensions), and in
case `J = B`, `P₂ = P₁ ∩ C(ρ(N₂ ∩ P₁))`, the new symbols `Ω₂` and `T''` a `ρ(N₂ ∩ P₂)`-isotypic
intersection. -/
theorem homStepF_spec (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (M : MembershipOracle) (FO : FactorOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef) {m : ℕ}
    {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)} {g₀ n₁ : List (GL (Fin w) ℤ)}
    {eqs' : List (Vec w)} (h : HomCtx Q m sym g₀ n₁ eqs') {Γ : Subgroup (GL (Fin w) ℤ)}
    (hΓ : closureList g₀ ≤ Γ) {tr : List (GL (Fin w) ℤ)} (htr : IsLeftTransversal Γ (closureList g₀) tr)
    (htrlen : tr.length ≤ 2 ^ m * w) :
    StepSpec Q Γ m C (homStepF M FO m sym g₀ (n₁.map rm) eqs' tr) := by
  classical
  have hTb' : span ℚ {x | x ∈ eqsBasis eqs'} = eqsSub eqs' := span_eqsBasis eqs'
  have hfin₀ : Finite (closureList g₀) := (finite_and_card_le hQ h.iso₀).1
  have hinvP₀ : ∀ g ∈ closureList g₀, PreservesT (eqsSub eqs') (rm g) := invariant_closure h.inv
  have hn₁P₀ : ∀ n ∈ n₁, n ∈ closureList g₀ := fun n hn =>
    ((h.ker₁ n).1 (Subgroup.subset_closure hn)).1
  have hn₁inv : ∀ X ∈ n₁.map rm, PreservesT (eqsSub eqs') X := by
    intro X hX
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    exact hinvP₀ n (hn₁P₀ n hn)
  have hTw : finrank ℚ (eqsSub eqs') ≤ w :=
    (Submodule.finrank_le (eqsSub eqs')).trans (by simp)
  have hw1 : 1 ≤ w := by have := h.lt; omega
  -- the abstract objects of `homogeneous_explicit`
  set ρ := repT (closureList g₀) (eqsSub eqs') hinvP₀ with hρ
  set σ := homOfMulOn (closureList g₀) sym h.mul with hσ
  set s : Finset (Fin m) := (lowList m).toFinset with hs
  have hs' : ∀ g : closureList g₀, ∀ i, σ g i ∈ s ↔ i ∈ s := fun g i => by
    simp only [hs, List.mem_toFinset, hσ, homOfMulOn_apply]
    exact h.low g g.2 i
  set N₁H : Subgroup (closureList g₀) := (closureList n₁).comap (closureList g₀).subtype
    with hN₁Hdef
  have hN₁H : ∀ g, g ∈ N₁H ↔ ∀ i ∈ s, σ g i = i := fun g => by
    rw [hN₁Hdef, Subgroup.mem_comap, Subgroup.coe_subtype, h.ker₁]
    simp only [hs, List.mem_toFinset, hσ, homOfMulOn_apply]
    exact ⟨fun hg => hg.2, fun hg => ⟨g.2, hg⟩⟩
  have hfin₁ : Finite (closureList n₁) := (finite_and_card_le hQ h.iso₁).1
  have hAH : algOf ρ N₁H = algT (n₁.map rm) (eqsSub eqs') :=
    adjoin_repT_closure (closureList g₀) hinvP₀ hn₁P₀
  have hsimple : IsSimpleRing (algOf ρ N₁H) := hAH ▸ h.simple
  have hcen : ∀ g c : closureList g₀, σ c = 1 → ρ g * ρ c = ρ c * ρ g := fun g c hc =>
    h.cen g g.2 c c.2 hc
  have hρapp : ∀ g : closureList g₀, ρ g = resT (eqsSub eqs') (rm g) := fun g => rfl
  obtain ⟨hcaseA, hcaseB⟩ :=
    homogeneous_explicit hKP hC ρ σ s hs' hTw h.lt N₁H hN₁H hcen hsimple
  have hdimA : finrank ℚ (algOf ρ N₁H) =
      resRank (eqsBasis eqs') (Isotypic.algBasis (n₁.map rm)) := by
    rw [hAH]
    exact finrank_algT_eq_resRank hTb' hn₁inv
  have hdimB : finrank ℚ (centOf (algOf ρ N₁H)) =
      resRank (eqsBasis eqs') (centBasis eqs' (eqsBasis eqs') (n₁.map rm)) := by
    rw [hAH]
    exact finrank_centralizer_eq_resRank hTb' hn₁inv
  have hactP₀ : ∀ g ∈ g₀, ∀ v ∈ span ℚ {x | x ∈ eqsBasis eqs'},
      rm g *ᵥ v ∈ span ℚ {x | x ∈ eqsBasis eqs'} := by
    rw [hTb']
    exact h.inv
  dsimp only [homStepF]
  split_ifs with hdim
  · /- Case `J = A`: `P₁ = C(A)`, new state on `Ω₁`. -/
    have hAB : finrank ℚ (algOf ρ N₁H) ≤ finrank ℚ (centOf (algOf ρ N₁H)) := by
      rw [hdimA, hdimB]
      exact hdim
    obtain ⟨hidx, hfield⟩ := hcaseA hAB
    have hiso₃ := stabF_iso M hQ h.iso₀ conjAct (agreeB (eqsBasis eqs')) (n₁.map rm)
    obtain ⟨-, htr₃, hlen₃⟩ := stabF_isLeftTransversal M hQ h.iso₀ (x₀ := n₁.map rm)
      (actSpec_conj g₀ (eqsBasis eqs') hactP₀)
    have hmem₃ := mem_conjStab_iff M hQ h.iso₀ hTb' h.inv hn₁inv
    set r₃ := stabF M g₀ conjAct (agreeB (eqsBasis eqs')) (n₁.map rm) with hr₃
    have hP₁P₀ : closureList r₃.1 ≤ closureList g₀ := fun g hg => ((hmem₃ g).1 hg).1
    have hcomap : (closureList r₃.1).comap (closureList g₀).subtype =
        centralizerOf ρ (algOf ρ N₁H) := by
      ext g
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, hmem₃, mem_centralizerOf, hAH]
      simp only [hρapp, SetLike.mem_coe]
      rw [comm_algT_iff]
      exact ⟨fun hg => hg.2, fun hg => ⟨g.2, hg⟩⟩
    have hrel₃ : (closureList r₃.1).relIndex (closureList g₀) ≤
        2 ^ ((C + 19) * halvingL m w) := by
      rw [relIndex_eq_index_comap, hcomap]
      exact hidx
    refine ⟨⟨hiso₃, ?_, ?_, h.lt, ?_⟩, ?_, hP₁P₀.trans hΓ, htr.prod htr₃ hP₁P₀ hΓ, ?_⟩
    · intro g hg g' hg'
      exact restrictSym_mul (nodup_lowList m) (h.mul g (hP₁P₀ hg) g' (hP₁P₀ hg'))
        (h.low g (hP₁P₀ hg)) (h.low g' (hP₁P₀ hg'))
    · intro g hg
      exact hinvP₀ g (hP₁P₀ (Subgroup.subset_closure hg))
    · have hset : (fun g => resT (eqsSub eqs') (rm g)) '' {g | g ∈ closureList r₃.1 ∧
          restrictSym (lowList m) (nodup_lowList m) sym g = 1} =
          ρ '' ((N₁H ⊓ centralizerOf ρ (algOf ρ N₁H) : Subgroup (closureList g₀)) :
            Set (closureList g₀)) := by
        ext y
        constructor
        · rintro ⟨g, ⟨hg, hg1⟩, rfl⟩
          refine ⟨⟨g, hP₁P₀ hg⟩, Subgroup.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
          · show g ∈ closureList n₁
            rw [h.ker₁]
            exact ⟨hP₁P₀ hg,
              (restrictSym_eq_one_iff (nodup_lowList m) (h.low g (hP₁P₀ hg))).1 hg1⟩
          · rw [← hcomap]
            exact hg
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨hxN, hxC⟩ := Subgroup.mem_inf.1 hx
          rw [← hcomap] at hxC
          refine ⟨x, ⟨hxC, ?_⟩, rfl⟩
          rw [restrictSym_eq_one_iff (nodup_lowList m) (h.low x x.2)]
          have : (x : GL (Fin w) ℤ) ∈ closureList n₁ := hxN
          exact ((h.ker₁ x).1 this).2
      show IsField (kerAlgT _ _ _)
      rw [kerAlgT, hset]
      exact hfield
    · show (lowList m).length ≤ (m + 1) / 2
      rw [length_lowList]
      omega
    · rw [length_prodTransversal]
      calc tr.length * r₃.2.length ≤ (2 ^ m * w) * 2 ^ ((C + 19) * halvingL m w) :=
            Nat.mul_le_mul htrlen (hlen₃.trans hrel₃)
        _ ≤ 2 ^ ((C + 19 + 2) * halvingL m w) := halving_bound_main hw1
        _ = 2 ^ ((C + 21) * halvingL m w) := by rw [show C + 19 + 2 = C + 21 by omega]
  · /- Case `J = B`. -/
    have hBA : finrank ℚ (centOf (algOf ρ N₁H)) < finrank ℚ (algOf ρ N₁H) := by
      rw [hdimA, hdimB]
      omega
    have hBbinv : ∀ X ∈ centBasis eqs' (eqsBasis eqs') (n₁.map rm), PreservesT (eqsSub eqs') X :=
      fun X hX => ((mem_span_centBasis hTb' (n₁.map rm) X).1 (subset_span hX)).1
    have hiso₃ := stabF_iso M hQ h.iso₀ conjAct (agreeB (eqsBasis eqs'))
      (centBasis eqs' (eqsBasis eqs') (n₁.map rm))
    obtain ⟨-, htr₃, hlen₃⟩ := stabF_isLeftTransversal M hQ h.iso₀
      (x₀ := centBasis eqs' (eqsBasis eqs') (n₁.map rm)) (actSpec_conj g₀ (eqsBasis eqs') hactP₀)
    have hmem₃ := mem_conjStab_iff M hQ h.iso₀ hTb' h.inv hBbinv
    set r₃ := stabF M g₀ conjAct (agreeB (eqsBasis eqs'))
      (centBasis eqs' (eqsBasis eqs') (n₁.map rm)) with hr₃
    have hP₁P₀ : closureList r₃.1 ≤ closureList g₀ := fun g hg => ((hmem₃ g).1 hg).1
    have hcomap₁ : (closureList r₃.1).comap (closureList g₀).subtype = caseBP₁ ρ N₁H := by
      ext g
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, hmem₃, caseBP₁, mem_centralizerOf]
      have key : (∀ x ∈ (centOf (algOf ρ N₁H) : Set (Module.End ℚ (eqsSub eqs'))),
          ρ g * x = x * ρ g) ↔ ∀ X ∈ centBasis eqs' (eqsBasis eqs') (n₁.map rm),
            ρ g * resT (eqsSub eqs') X = resT (eqsSub eqs') X * ρ g := by
        have hcent : ∀ b, b ∈ (centOf (algOf ρ N₁H) : Set (Module.End ℚ (eqsSub eqs'))) ↔
            b ∈ span ℚ (resT (eqsSub eqs') ''
              {X | X ∈ centBasis eqs' (eqsBasis eqs') (n₁.map rm)}) := by
          intro b
          rw [hAH]
          exact mem_centralizer_iff_mem_span hTb' hn₁inv b
        constructor
        · intro hx X hX
          exact hx _ ((hcent _).2 (subset_span ⟨X, hX, rfl⟩))
        · intro hX x hx
          refine (comm_span_iff (ρ g)).2 ?_ x ((hcent x).1 hx)
          rintro _ ⟨X, hXm, rfl⟩
          exact hX X hXm
      rw [key]
      exact ⟨fun hg => hg.2, fun hg => ⟨g.2, hg⟩⟩
    -- the kernel `N₂` on `Ω₂`
    have hmul₂ : ∀ g ∈ closureList g₀, ∀ g' ∈ closureList g₀,
        restrictSym (highList m) (nodup_highList m) sym (g * g') =
          restrictSym (highList m) (nodup_highList m) sym g *
            restrictSym (highList m) (nodup_highList m) sym g' := fun g hg g' hg' =>
      restrictSym_mul _ (h.mul g hg g' hg') (h.high g hg) (h.high g' hg')
    set N₂H := (homOfMulOn (closureList g₀) (restrictSym (highList m) (nodup_highList m) sym)
      hmul₂).ker with hN₂Hdef
    have hN₂H : ∀ g, g ∈ N₂H ↔ ∀ i ∉ s, σ g i = i := fun g => by
      rw [hN₂Hdef, MonoidHom.mem_ker, homOfMulOn_apply,
        restrictSym_eq_one_iff _ (h.high g g.2)]
      simp only [hs, List.mem_toFinset, hσ, homOfMulOn_apply, mem_highList_iff_not_mem_lowList]
    obtain ⟨hidx₂, hcen₂⟩ := hcaseB hBA N₂H hN₂H
    have hmem_n₂ := mem_closure_kerGensF M hQ hiso₃
      (restrictSym (highList m) (nodup_highList m) sym)
      (fun g hg g' hg' => hmul₂ g (hP₁P₀ hg) g' (hP₁P₀ hg'))
    have hiso_n₂ := kerGensF_iso M hQ hiso₃ (restrictSym (highList m) (nodup_highList m) sym)
    set n₂ := kerGensF M r₃.1 (restrictSym (highList m) (nodup_highList m) sym) with hn₂def
    have hn₂P₁ : ∀ n ∈ n₂, n ∈ closureList r₃.1 := fun n hn =>
      ((hmem_n₂ n).1 (Subgroup.subset_closure hn)).1
    have hn₂inv : ∀ n ∈ n₂, PreservesT (eqsSub eqs') (rm n) := fun n hn =>
      hinvP₀ n (hP₁P₀ (hn₂P₁ n hn))
    have hn₂matsinv : ∀ X ∈ n₂.map rm, PreservesT (eqsSub eqs') X := by
      intro X hX
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
      exact hn₂inv n hn
    have hinv₃ : ∀ g ∈ r₃.1, PreservesT (eqsSub eqs') (rm g) := fun g hg =>
      hinvP₀ g (hP₁P₀ (Subgroup.subset_closure hg))
    have hact₃ : ∀ g ∈ r₃.1, ∀ v ∈ span ℚ {x | x ∈ eqsBasis eqs'},
        rm g *ᵥ v ∈ span ℚ {x | x ∈ eqsBasis eqs'} := by
      rw [hTb']
      exact hinv₃
    have hiso₄ := stabF_iso M hQ hiso₃ conjAct (agreeB (eqsBasis eqs')) (n₂.map rm)
    obtain ⟨-, htr₄, hlen₄⟩ := stabF_isLeftTransversal M hQ hiso₃ (x₀ := n₂.map rm)
      (actSpec_conj r₃.1 (eqsBasis eqs') hact₃)
    have hmem₄ := mem_conjStab_iff M hQ hiso₃ hTb' hinv₃ hn₂matsinv
    set r₄ := stabF M r₃.1 conjAct (agreeB (eqsBasis eqs')) (n₂.map rm) with hr₄
    have hP₂P₁ : closureList r₄.1 ≤ closureList r₃.1 := fun g hg => ((hmem₄ g).1 hg).1
    have hP₂P₀ : closureList r₄.1 ≤ closureList g₀ := hP₂P₁.trans hP₁P₀
    have hmemN₂B : ∀ p : closureList g₀,
        p ∈ N₂H ⊓ (closureList r₃.1).comap (closureList g₀).subtype ↔
          (p : GL (Fin w) ℤ) ∈ closureList n₂ := by
      intro p
      rw [hmem_n₂, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.coe_subtype,
        hN₂Hdef, MonoidHom.mem_ker, homOfMulOn_apply]
      exact And.comm
    have hcomap₂ : (closureList r₄.1).comap (closureList g₀).subtype = caseBP₂ ρ N₁H N₂H := by
      ext g
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, hmem₄]
      show _ ↔ g ∈ caseBP₁ ρ N₁H ∧
        g ∈ centralizerOf ρ (ρ '' ((N₂H ⊓ caseBP₁ ρ N₁H : Subgroup (closureList g₀)) :
          Set (closureList g₀)))
      rw [← hcomap₁, Subgroup.mem_comap, Subgroup.coe_subtype, mem_centralizerOf]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro hX _ ⟨p, hp, rfl⟩
        exact comm_closure_of_comm hQ hiso_n₂ hn₂inv
          (fun n hn => hX (rm n) (List.mem_map_of_mem hn)) p ((hmemN₂B p).1 hp)
      · intro hX X hXmem
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hXmem
        exact hX _ ⟨⟨n, hP₁P₀ (hn₂P₁ n hn)⟩, (hmemN₂B _).2 (Subgroup.subset_closure hn), rfl⟩
    have hrel₄ : (closureList r₃.1).relIndex (closureList g₀) *
        (closureList r₄.1).relIndex (closureList r₃.1) ≤ 2 ^ ((C + 19) * halvingL m w) := by
      rw [mul_comm, Subgroup.relIndex_mul_relIndex _ _ _ hP₂P₁ hP₁P₀, relIndex_eq_index_comap,
        hcomap₂]
      exact hidx₂
    have hlen₃₄ : r₃.2.length * r₄.2.length ≤ 2 ^ ((C + 19) * halvingL m w) :=
      (Nat.mul_le_mul hlen₃ hlen₄).trans hrel₄
    have htr' : IsLeftTransversal Γ (closureList r₄.1) (prodTransversal tr (prodTransversal r₃.2 r₄.2)) :=
      htr.prod (htr₃.prod htr₄ hP₂P₁ hP₁P₀) hP₂P₀ hΓ
    have hlen' : (prodTransversal tr (prodTransversal r₃.2 r₄.2)).length ≤
        2 ^ ((C + 21) * halvingL m w) := by
      rw [length_prodTransversal, length_prodTransversal]
      calc tr.length * (r₃.2.length * r₄.2.length) ≤
            (2 ^ m * w) * 2 ^ ((C + 19) * halvingL m w) := Nat.mul_le_mul htrlen hlen₃₄
        _ ≤ 2 ^ ((C + 19 + 2) * halvingL m w) := halving_bound_main hw1
        _ = 2 ^ ((C + 21) * halvingL m w) := by rw [show C + 19 + 2 = C + 21 by omega]
    -- `N₂ ∩ P₂` and the algebra `A₂` it generates
    have hmem_n₂' := mem_closure_kerGensF M hQ hiso₄
      (restrictSym (highList m) (nodup_highList m) sym)
      (fun g hg g' hg' => hmul₂ g (hP₂P₀ hg) g' (hP₂P₀ hg'))
    have hiso_n₂' := kerGensF_iso M hQ hiso₄ (restrictSym (highList m) (nodup_highList m) sym)
    set n₂' := kerGensF M r₄.1 (restrictSym (highList m) (nodup_highList m) sym) with hn₂'def
    have hn₂'P₂ : ∀ n ∈ n₂', n ∈ closureList r₄.1 := fun n hn =>
      ((hmem_n₂' n).1 (Subgroup.subset_closure hn)).1
    have hn₂'inv : ∀ X ∈ n₂'.map rm, PreservesT (eqsSub eqs') X := by
      intro X hX
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
      exact hinvP₀ n (hP₂P₀ (hn₂'P₂ n hn))
    obtain ⟨hss₂, e₂, he₂⟩ := semisimple_and_idemData FO hQ hiso_n₂'
    -- `P₂` centralizes `ρ(N₂ ∩ P₂)` on `T'`
    have hcomm₂ : ∀ g ∈ closureList r₄.1, ∀ X ∈ n₂'.map rm,
        resT (eqsSub eqs') (rm g) * resT (eqsSub eqs') X =
          resT (eqsSub eqs') X * resT (eqsSub eqs') (rm g) := by
      intro g hg X hX
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
      have hnP₂ := hn₂'P₂ n hn
      have hgB : (⟨g, hP₂P₀ hg⟩ : closureList g₀) ∈ caseBP₂ ρ N₁H N₂H := by
        rw [← hcomap₂]
        exact hg
      have hnB : (⟨n, hP₂P₀ hnP₂⟩ : closureList g₀) ∈ N₂H ⊓ caseBP₂ ρ N₁H N₂H := by
        refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
        · rw [hN₂Hdef, MonoidHom.mem_ker, homOfMulOn_apply]
          exact ((hmem_n₂' n).1 (Subgroup.subset_closure hn)).2
        · rw [← hcomap₂]
          exact hnP₂
      have := hcen₂ _ hgB _ hnB
      simpa only [hρapp] using this
    have hcommA₂ : ∀ X ∈ n₂'.map rm, ∀ Y ∈ n₂'.map rm, ∀ v ∈ eqsSub eqs',
        (X * Y) *ᵥ v = (Y * X) *ᵥ v := by
      intro X hX Y hY
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
      exact (resT_comm_iff (hn₂'inv _ hX) (hn₂'inv Y hY)).1
        (hcomm₂ n (hn₂'P₂ n hn) Y hY)
    -- the dichotomy on the `ρ(N₂ ∩ P₂)`-isotypic intersections
    have hsum' : ∑ j, finrank ℚ ↥(eqsSub eqs' ⊓ ES FO (n₂'.map rm) j) =
        finrank ℚ (eqsSub eqs') := (finrank_eq_sum_inf_ES he₂ hn₂'inv).symm
    obtain ⟨hlarge, hbal⟩ := pickF_spec (w := w)
      (fun j => finrank ℚ ↥(eqsSub eqs' ⊓ ES FO (n₂'.map rm) j)) (by rw [hsum']; exact h.lt)
    rw [dimsF_eq]
    split
    · next I heq =>
      obtain ⟨hb1, hb2⟩ := hbal I heq
      have hSeq := eqsSub_sumMat (FO := FO) (mats := n₂'.map rm) eqs' I
      have hSdim : finrank ℚ ↥(eqsSub (eqs' ++ rowsOf (sumMat FO (n₂'.map rm) I))) =
          ∑ j ∈ idxSet FO (n₂'.map rm) I, finrank ℚ ↥(eqsSub eqs' ⊓ ES FO (n₂'.map rm) j) := by
        rw [hSeq]
        exact finrank_inf_iSup_ES he₂ hn₂'inv _
      refine ⟨hiso₄, hP₂P₀.trans hΓ, htr', hlen'.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ (by omega))), linearIndependent_eqsBasis _, ?_, ?_, ?_⟩
      · intro g hg v hv
        rw [span_eqsBasis, hSeq]
        have hvS : v ∈ eqsSub (eqs' ++ rowsOf (sumMat FO (n₂'.map rm) I)) := by
          rw [← span_eqsBasis]
          exact subset_span hv
        rw [hSeq] at hvS
        exact preservesT_inf_iSup_ES_of_comm he₂ hn₂'inv (hinvP₀ g (hP₂P₀ (Subgroup.subset_closure hg)))
          (hcomm₂ g (Subgroup.subset_closure hg)) _ v hvS
      · rw [length_eqsBasis, hSdim]
        exact hb1
      · rw [length_eqsBasis, hSdim]
        exact hb2
    · next j heq =>
      obtain ⟨hjn, hjd⟩ := hlarge j heq
      have hT''eq := eqsSub_sumMat_singleton (FO := FO) (mats := n₂'.map rm) eqs' ⟨j, hjn⟩
      have hinv'' : ∀ g ∈ closureList r₄.1,
          PreservesT (eqsSub (eqs' ++ rowsOf (sumMat FO (n₂'.map rm) [j]))) (rm g) := by
        intro g hg
        rw [show [j] = [(⟨j, hjn⟩ : Fin _).val] from rfl, hT''eq]
        exact preservesT_inf_ES_of_comm he₂ hn₂'inv (hinvP₀ g (hP₂P₀ hg)) (hcomm₂ g hg) _
      refine ⟨⟨hiso₄, ?_, fun g hg => hinv'' g (Subgroup.subset_closure hg), ?_, ?_⟩, ?_,
        hP₂P₀.trans hΓ, htr', hlen'⟩
      · intro g hg g' hg'
        exact restrictSym_mul (nodup_highList m) (h.mul g (hP₂P₀ hg) g' (hP₂P₀ hg'))
          (h.high g (hP₂P₀ hg)) (h.high g' (hP₂P₀ hg'))
      · show 2 * w < 3 * finrank ℚ ↥(eqsSub (eqs' ++ rowsOf (sumMat FO (n₂'.map rm) [j])))
        rw [show [j] = [(⟨j, hjn⟩ : Fin _).val] from rfl, hT''eq]
        exact hjd
      · show IsField (kerAlgT _ _ _)
        set T'' := eqsSub (eqs' ++ rowsOf (sumMat FO (n₂'.map rm) [j])) with hT''def
        have hle : T'' ≤ ES FO (n₂'.map rm) ⟨j, hjn⟩ := by
          rw [hT''eq]
          exact inf_le_right
        have hleT : T'' ≤ eqsSub eqs' := by
          rw [hT''eq]
          exact inf_le_left
        have hn₂'inv'' : ∀ n ∈ n₂', PreservesT T'' (rm n) := fun n hn => hinv'' n (hn₂'P₂ n hn)
        have hmats'' : ∀ X ∈ n₂'.map rm, PreservesT T'' X := by
          intro X hX
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
          exact hn₂'inv'' n hn
        rw [kerAlgT_eq_algT hQ hiso_n₂' hn₂'inv'' (fun g => hmem_n₂' g)]
        have hss'' := isSemisimpleRing_algT (T := T'') hmats''
        have hpos : 0 < finrank ℚ T'' := by
          have : 2 * w < 3 * finrank ℚ T'' := by
            rw [hT''eq]
            exact hjd
          omega
        have hnt : Nontrivial T'' := Module.nontrivial_of_finrank_pos hpos
        refine isField_of_summands _ (summands_algT_eq_top he₂ hmats'' hle) ?_
        intro x hx y hy
        refine adjoin_comm ?_ hx hy
        rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
        rw [resT_comm_iff (hmats'' X hX) (hmats'' Y hY)]
        intro v hv
        exact hcommA₂ X hX Y hY v (hleT hv)
      · show (highList m).length ≤ (m + 1) / 2
        rw [length_highList]
        omega

/-! ### Helpers for the first part of the step -/

section FirstHelpers

/-- A permutation fixes a set of symbols iff it preserves membership. -/
theorem finset_image_eq_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
    s.image π = s ↔ ∀ x, π x ∈ s ↔ x ∈ s := by
  constructor
  · intro h x
    constructor
    · intro hx
      rw [← h, Finset.mem_image] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← π.injective hyx]
    · intro hx
      rw [← h]
      exact Finset.mem_image_of_mem π hx
  · intro h
    ext z
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h y).2 hy
    · intro hz
      refine ⟨π.symm z, (h _).1 ?_, π.apply_symm_apply z⟩
      rwa [π.apply_symm_apply]

/-- The matrix action of `GL_w(ℤ)` on `ℚ^w`. -/
def matAct (w : ℕ) : GL (Fin w) ℤ →* Module.End ℚ (Vec w) where
  toFun g := (rm g).mulVecLin
  map_one' := by rw [rm_one, Matrix.mulVecLin_one]; rfl
  map_mul' g h := by rw [rm_mul, Matrix.mulVecLin_mul]; rfl

/-- `matAct` acts by matrix-vector products. -/
theorem matAct_apply (g : GL (Fin w) ℤ) (v : Vec w) : matAct w g v = rm g *ᵥ v :=
  rfl

/-- Elements of a finite generated group have matrices in the generated algebra. -/
theorem rm_mem_genAlg_of_closure {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {ns : List (GL (Fin w) ℤ)} (hns : ∀ n ∈ ns, IsQIsometry Q n) {p : GL (Fin w) ℤ}
    (hp : p ∈ closureList ns) : rm p ∈ Isotypic.genAlg (ns.map rm) := by
  have := (finite_and_card_le hQ hns).1
  have hmem : (⟨p, hp⟩ : closureList ns) ∈ Submonoid.closure {y | y ∈ subGens ns} := by
    rw [← mem_closure_iff_mem_submonoid_of_finite]
    have htop : Subgroup.closure {y | y ∈ subGens ns} = ⊤ := closureList_subGens ns
    rw [htop]
    exact Subgroup.mem_top _
  have key : ∀ y : closureList ns, y ∈ Submonoid.closure {y | y ∈ subGens ns} →
      rm (y : GL (Fin w) ℤ) ∈ Isotypic.genAlg (ns.map rm) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem x hx => exact Algebra.subset_adjoin (List.mem_map.2 ⟨x, mem_subGens.1 hx, rfl⟩)
    | one => rw [Subgroup.coe_one, rm_one]; exact Subalgebra.one_mem _
    | mul x y _ _ hx hy => rw [Subgroup.coe_mul, rm_mul]; exact Subalgebra.mul_mem _ hx hy
  exact key _ hmem

/-- The inverse unit is the matrix of the inverse. -/
theorem coe_glUnits_inv (g : GL (Fin w) ℤ) :
    (((glUnits w g)⁻¹ : (Isotypic.Mat w)ˣ) : Isotypic.Mat w) = rm g⁻¹ := by
  rw [← map_inv]
  rfl

/-- Conjugation by an element normalizing `⟨ns⟩` maps `ℚ[ns]` into itself. -/
theorem conjBy_mem_genAlg {Q : Isotypic.Mat w} (hQ : Q.PosDef) {ns : List (GL (Fin w) ℤ)}
    (hns : ∀ n ∈ ns, IsQIsometry Q n) {g : GL (Fin w) ℤ}
    (hg : ∀ n ∈ ns, g * n * g⁻¹ ∈ closureList ns) {a : Isotypic.Mat w}
    (ha : a ∈ Isotypic.genAlg (ns.map rm)) :
    Isotypic.conjBy (glUnits w g) a ∈ Isotypic.genAlg (ns.map rm) := by
  induction ha using Algebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    rw [Isotypic.conjBy, coe_glUnits, coe_glUnits_inv, ← rm_mul, ← rm_mul]
    exact rm_mem_genAlg_of_closure hQ hns (hg n hn)
  | algebraMap r =>
    rw [Isotypic.conjBy, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    have : Isotypic.conjBy (glUnits w g) (x + y) =
        Isotypic.conjBy (glUnits w g) x + Isotypic.conjBy (glUnits w g) y := by
      simp only [Isotypic.conjBy, Matrix.mul_add, Matrix.add_mul]
    rw [this]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [← Isotypic.conjBy_mul]
    exact Subalgebra.mul_mem _ hx hy

/-- Elements normalizing `⟨ns⟩` (with their inverses) normalize `ℚ[ns]`. -/
theorem conjBy_mem_genAlg_iff {Q : Isotypic.Mat w} (hQ : Q.PosDef) {ns : List (GL (Fin w) ℤ)}
    (hns : ∀ n ∈ ns, IsQIsometry Q n) {g : GL (Fin w) ℤ}
    (hg : ∀ n ∈ ns, g * n * g⁻¹ ∈ closureList ns)
    (hg' : ∀ n ∈ ns, g⁻¹ * n * g⁻¹⁻¹ ∈ closureList ns) (a : Isotypic.Mat w) :
    Isotypic.conjBy (glUnits w g) a ∈ Isotypic.genAlg (ns.map rm) ↔
      a ∈ Isotypic.genAlg (ns.map rm) := by
  constructor
  · intro h
    have := conjBy_mem_genAlg hQ hns hg' h
    rwa [map_inv, Isotypic.conjBy_inv_conjBy] at this
  · exact conjBy_mem_genAlg hQ hns hg

/-- An element preserving `T` together with its inverse maps `T` onto `T`. -/
theorem map_eq_of_preservesT {T : Submodule ℚ (Vec w)} {g : GL (Fin w) ℤ} (hg : PreservesT T (rm g))
    (hg' : PreservesT T (rm g⁻¹)) : T.map (rm g).mulVecLin = T := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact hg v hv
  · intro v hv
    exact ⟨rm g⁻¹ *ᵥ v, hg' v hv, rm_mulVec_inv_mulVec g v⟩

/-- The matrix of an element of `GL_w(ℤ)` acts injectively. -/
theorem injective_rm_mulVecLin (g : GL (Fin w) ℤ) : Function.Injective (rm g).mulVecLin := by
  intro x y hxy
  have := congrArg (fun u => rm g⁻¹ *ᵥ u) hxy
  simpa only [Matrix.mulVecLin_apply, rm_inv_mulVec_mulVec] using this

/-- The image of an intersection with a sum of summands under a permutation of the summands. -/
theorem map_inf_iSup_ES {FO : FactorOracle} {mats : List (Isotypic.Mat w)}
    {T : Submodule ℚ (Vec w)} {g : GL (Fin w) ℤ} (hgT : T.map (rm g).mulVecLin = T)
    {π : Equiv.Perm (Fin (Isotypic.numSummands FO mats))}
    (hπ : ∀ i, (ES FO mats i).map (rm g).mulVecLin = ES FO mats (π i))
    (J : Finset (Fin (Isotypic.numSummands FO mats))) :
    (T ⊓ ⨆ j ∈ J, ES FO mats j).map (rm g).mulVecLin = T ⊓ ⨆ j ∈ J.image π, ES FO mats j := by
  classical
  rw [Submodule.map_inf _ (injective_rm_mulVecLin g), hgT, Finset.iSup_finset_image]
  congr 1
  simp only [Submodule.map_iSup, hπ]

/-- There are at most `w` summands. -/
theorem numSummands_le (FO : FactorOracle) (mats : List (Isotypic.Mat w)) :
    Isotypic.numSummands FO mats ≤ w := by
  classical
  have h := (Isotypic.iSupIndep_isotypicSummand FO mats).subtype_ne_bot_le_finrank
  have hcard : Fintype.card {i // Isotypic.isotypicSummand FO mats i ≠ ⊥} =
      Isotypic.numSummands FO mats := by
    rw [Fintype.card_subtype, Finset.filter_true_of_mem fun i _ =>
      Isotypic.isotypicSummand_ne_bot FO mats i, Finset.card_univ, Fintype.card_fin]
  rw [hcard] at h
  simpa using h

end FirstHelpers

/-- A conjugate of an element fixing the symbols of `l` pointwise fixes them, for `g` preserving
`l`. -/
theorem fix_conj {m : ℕ} {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)} {K : Subgroup (GL (Fin w) ℤ)}
    (hmul : ∀ g ∈ K, ∀ h ∈ K, sym (g * h) = sym g * sym h) {l : List (Fin m)}
    {g n : GL (Fin w) ℤ} (hg : g ∈ K) (hn : n ∈ K) (hgl : ∀ x, sym g⁻¹ x ∈ l ↔ x ∈ l)
    (hnfix : ∀ x ∈ l, sym n x = x) : ∀ x ∈ l, sym (g * n * g⁻¹) x = x := by
  intro x hx
  have hg' : g⁻¹ ∈ K := K.inv_mem hg
  rw [hmul _ (K.mul_mem hg hn) _ hg', hmul _ hg _ hn, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    hnfix _ ((hgl x).2 hx), ← Equiv.Perm.mul_apply, ← hmul _ hg _ hg', mul_inv_cancel,
    map_one_of_mul hmul, Equiv.Perm.one_apply]

/-- **The hypotheses of the homogeneous part in the large case** (Lemma 14; the context `HomCtx`
of `homStepF_spec`, as used by `halvingStepF_spec`). For a state `⟨m, gens, sym, eqs⟩` satisfying
(21), let `P₀ = P_s ∩ C(F)` be the stabilizer computed by `halvingStepF` (`P_s` the setwise
stabilizer of `Ω₁`, `F = ℚ[ρ(ker σ)]`) and `N₁` its kernel on `Ω₁`. If the dichotomy on the
dimensions of the `N₁`-isotypic intersections returns a large summand `i`, then `P₀`, `N₁` and
`T' = T ∩ E_i` satisfy `HomCtx`. In particular `P₀` preserves `T'` (the field `inv`): `P₀`
normalizes `N₁`, so it permutes the ambient `N₁`-isotypic summands and preserves the unique
summand meeting `T` in dimension `> 2w/3`. -/
theorem homCtx_of_pickF_eq_large (M : MembershipOracle) (FO : FactorOracle) {Q : Isotypic.Mat w}
    (hQ : Q.PosDef) {m : ℕ} {gens : List (GL (Fin w) ℤ)} {sym : GL (Fin w) ℤ → Equiv.Perm (Fin m)}
    {eqs : List (Vec w)} (hst : StateInv Q ⟨m, gens, sym, eqs⟩) {i : ℕ}
    (heq : pickF w (dimsF FO ((kerGensF M (stabF M (stabF M gens (finsetAct sym)
      (fun a b => decide (a = b)) (lowList m).toFinset).1 conjAct (agreeB (eqsBasis eqs))
      ((kerGensF M gens sym).map rm)).1 (restrictSym (lowList m) (nodup_lowList m) sym)).map rm)
      eqs) = .large i) :
    HomCtx Q m sym (stabF M (stabF M gens (finsetAct sym) (fun a b => decide (a = b))
        (lowList m).toFinset).1 conjAct (agreeB (eqsBasis eqs)) ((kerGensF M gens sym).map rm)).1
      (kerGensF M (stabF M (stabF M gens (finsetAct sym) (fun a b => decide (a = b))
        (lowList m).toFinset).1 conjAct (agreeB (eqsBasis eqs)) ((kerGensF M gens sym).map rm)).1
        (restrictSym (lowList m) (nodup_lowList m) sym))
      (eqs ++ rowsOf (sumMat FO ((kerGensF M (stabF M (stabF M gens (finsetAct sym)
        (fun a b => decide (a = b)) (lowList m).toFinset).1 conjAct (agreeB (eqsBasis eqs))
        ((kerGensF M gens sym).map rm)).1 (restrictSym (lowList m) (nodup_lowList m) sym)).map rm)
        [i])) := by
  classical
  set r₁ := stabF M gens (finsetAct sym) (fun a b => decide (a = b)) (lowList m).toFinset
    with hr₁
  set kg := kerGensF M gens sym with hkgdef
  set r₂ := stabF M r₁.1 conjAct (agreeB (eqsBasis eqs)) (kg.map rm) with hr₂
  set n₁ := kerGensF M r₂.1 (restrictSym (lowList m) (nodup_lowList m) sym) with hn₁def
  have hTb : span ℚ {x | x ∈ eqsBasis eqs} = eqsSub eqs := span_eqsBasis eqs
  have hinvΓ : ∀ g ∈ closureList gens, PreservesT (eqsSub eqs) (rm g) := invariant_closure hst.inv
  have hlt : 2 * w < 3 * finrank ℚ (eqsSub eqs) := hst.lt
  -- `P_s`: the setwise stabilizer of `Ω₁`
  have hact₁ := actSpec_finset gens sym hst.mul
  obtain ⟨hmem₁, -, -⟩ := stabF_isLeftTransversal M hQ hst.iso (x₀ := (lowList m).toFinset) hact₁
  have hiso₁ := stabF_iso M hQ hst.iso (finsetAct sym) (fun a b => decide (a = b))
    (lowList m).toFinset
  have hPs : ∀ g, g ∈ closureList r₁.1 ↔
      g ∈ closureList gens ∧ ∀ x, sym g x ∈ lowList m ↔ x ∈ lowList m := by
    intro g
    rw [hmem₁]
    simp only [finsetAct]
    rw [finset_image_eq_iff]
    simp only [List.mem_toFinset]
  have hPsΓ : closureList r₁.1 ≤ closureList gens := fun g hg => ((hPs g).1 hg).1
  -- `ker σ`
  have hkg := mem_closure_kerGensF M hQ hst.iso sym hst.mul
  have hiso_kg := kerGensF_iso M hQ hst.iso sym
  have hkgΓ : ∀ c ∈ kg, c ∈ closureList gens := fun c hc =>
    ((hkg c).1 (Subgroup.subset_closure hc)).1
  have hkginv : ∀ c ∈ kg, PreservesT (eqsSub eqs) (rm c) := fun c hc => hinvΓ c (hkgΓ c hc)
  have hkgmats : ∀ X ∈ kg.map rm, PreservesT (eqsSub eqs) X := by
    intro X hX
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hX
    exact hkginv c hc
  -- `P₀ = P_s ∩ C(F)`
  have hinv₁ : ∀ g ∈ r₁.1, PreservesT (eqsSub eqs) (rm g) := fun g hg =>
    hinvΓ g (hPsΓ (Subgroup.subset_closure hg))
  have hiso₂ := stabF_iso M hQ hiso₁ conjAct (agreeB (eqsBasis eqs)) (kg.map rm)
  have hmem₂ := mem_conjStab_iff M hQ hiso₁ hTb hinv₁ hkgmats
  have hP₀Ps : closureList r₂.1 ≤ closureList r₁.1 := fun g hg => ((hmem₂ g).1 hg).1
  have hP₀Γ : closureList r₂.1 ≤ closureList gens := hP₀Ps.trans hPsΓ
  -- `N₁ = ker(P₀ → Sym(Ω₁))`
  have hlowP₀ : ∀ g ∈ closureList r₂.1, ∀ x, sym g x ∈ lowList m ↔ x ∈ lowList m :=
    fun g hg => ((hPs g).1 (hP₀Ps hg)).2
  have hmulP₀ : ∀ g ∈ closureList r₂.1, ∀ h ∈ closureList r₂.1,
      restrictSym (lowList m) (nodup_lowList m) sym (g * h) =
        restrictSym (lowList m) (nodup_lowList m) sym g *
          restrictSym (lowList m) (nodup_lowList m) sym h := fun g hg h hh =>
    restrictSym_mul _ (hst.mul g (hP₀Γ hg) h (hP₀Γ hh)) (hlowP₀ g hg) (hlowP₀ h hh)
  have hn₁ := mem_closure_kerGensF M hQ hiso₂ (restrictSym (lowList m) (nodup_lowList m) sym)
    hmulP₀
  have hiso_n₁ := kerGensF_iso M hQ hiso₂ (restrictSym (lowList m) (nodup_lowList m) sym)
  have hker₁ : ∀ g, g ∈ closureList n₁ ↔
      g ∈ closureList r₂.1 ∧ ∀ x ∈ lowList m, sym g x = x := by
    intro g
    rw [hn₁]
    constructor
    · rintro ⟨hg, h1⟩
      exact ⟨hg, (restrictSym_eq_one_iff _ (hlowP₀ g hg)).1 h1⟩
    · rintro ⟨hg, h1⟩
      exact ⟨hg, (restrictSym_eq_one_iff _ (hlowP₀ g hg)).2 h1⟩
  have hn₁P₀ : ∀ n ∈ n₁, n ∈ closureList r₂.1 := fun n hn =>
    ((hker₁ n).1 (Subgroup.subset_closure hn)).1
  have hn₁inv : ∀ X ∈ n₁.map rm, PreservesT (eqsSub eqs) X := by
    intro X hX
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    exact hinvΓ n (hP₀Γ (hn₁P₀ n hn))
  -- `hss₁` is the semisimplicity instance used by `simple`
  obtain ⟨hss₁, e₁, he₁⟩ := semisimple_and_idemData FO hQ hiso_n₁
  -- `P₀` normalizes `N₁`, hence permutes the ambient summands
  have hnormal : ∀ g ∈ closureList r₂.1, ∀ n ∈ n₁, g * n * g⁻¹ ∈ closureList n₁ := by
    intro g hg n hn
    rw [hker₁]
    have hnP₀ := hn₁P₀ n hn
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hnP₀) (Subgroup.inv_mem _ hg), ?_⟩
    exact fix_conj (fun a ha b hb => hst.mul a (hP₀Γ ha) b (hP₀Γ hb)) hg hnP₀
      (hlowP₀ _ (Subgroup.inv_mem _ hg)) ((hker₁ n).1 (Subgroup.subset_closure hn)).2
  have hfinU := finite_units_of hQ hiso_n₁
  have hred₁ := @Isotypic.isReduced_center_genAlg _ (n₁.map rm) _ hfinU.1 hfinU.2
  have hperm : ∀ g ∈ closureList r₂.1, ∃ π : Equiv.Perm (Fin (Isotypic.numSummands FO
      (n₁.map rm))), ∀ i, (ES FO (n₁.map rm) i).map (rm g).mulVecLin =
        ES FO (n₁.map rm) (π i) := fun g hg =>
    Isotypic.exists_perm_isotypicSummand FO hred₁ (glUnits w g)
      (conjBy_mem_genAlg_iff hQ hiso_n₁ (hnormal g hg) (hnormal g⁻¹ (Subgroup.inv_mem _ hg)))
  have hTmap : ∀ g ∈ closureList r₂.1, (eqsSub eqs).map (rm g).mulVecLin = eqsSub eqs :=
    fun g hg => map_eq_of_preservesT (hinvΓ g (hP₀Γ hg)) (hinvΓ _ (Subgroup.inv_mem _ (hP₀Γ hg)))
  -- the dichotomy on the `N₁`-isotypic intersections: a large summand `i`
  have hsum : ∑ j, finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) j) = finrank ℚ (eqsSub eqs) :=
    (finrank_eq_sum_inf_ES he₁ hn₁inv).symm
  obtain ⟨hlarge, -⟩ := pickF_spec (w := w)
    (fun j => finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) j)) (by rw [hsum]; exact hlt)
  rw [dimsF_eq] at heq
  obtain ⟨hin, hid⟩ := hlarge i heq
  have hT'eq := eqsSub_sumMat_singleton (FO := FO) (mats := n₁.map rm) eqs ⟨i, hin⟩
  have hT'le : eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) [i])) ≤ eqsSub eqs := by
    rw [show [i] = [(⟨i, hin⟩ : Fin _).val] from rfl, hT'eq]
    exact inf_le_left
  -- `P₀` preserves `T' = T ∩ E_i`
  have hinvT' : ∀ g ∈ closureList r₂.1,
      PreservesT (eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) [i]))) (rm g) := by
    intro g hg v hv
    rw [show [i] = [(⟨i, hin⟩ : Fin _).val] from rfl, hT'eq] at hv ⊢
    obtain ⟨π, hπ⟩ := hperm g hg
    have hmap := map_inf_iSup_ES (hTmap g hg) hπ {⟨i, hin⟩}
    simp only [Finset.image_singleton, Finset.mem_singleton, iSup_iSup_eq_left] at hmap
    by_cases hπi : π ⟨i, hin⟩ = ⟨i, hin⟩
    · rw [hπi] at hmap
      rw [← hmap]
      exact Submodule.mem_map_of_mem hv
    · exfalso
      have hd1 : finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩)) =
          finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩) := by
        rw [← hmap]
        exact (Submodule.equivMapOfInjective _ (injective_rm_mulVecLin g) _).finrank_eq.symm
      have hdisj : Disjoint (eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩)
          (eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩)) :=
        (iSupIndep_inf_ES (eqsSub eqs)).pairwiseDisjoint (Ne.symm hπi)
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq
        (eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩) (eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩))
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h3
      have h4 := Submodule.finrank_mono (sup_le (inf_le_left :
        eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩ ≤ eqsSub eqs) (inf_le_left :
        eqsSub eqs ⊓ ES FO (n₁.map rm) (π ⟨i, hin⟩) ≤ eqsSub eqs))
      have hTw : finrank ℚ (eqsSub eqs) ≤ w := (Submodule.finrank_le _).trans (by simp)
      have : 2 * w < 3 * finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) ⟨i, hin⟩) := hid
      omega
  have hmats' : ∀ X ∈ n₁.map rm,
      PreservesT (eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) [i]))) X := by
    intro X hX
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    exact hinvT' n (hn₁P₀ n hn)
  have hlt' : 2 * w < 3 * finrank ℚ ↥(eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) [i]))) := by
    rw [show [i] = [(⟨i, hin⟩ : Fin _).val] from rfl, hT'eq]
    exact hid
  exact
    { iso₀ := hiso₂
      iso₁ := hiso_n₁
      mul := fun g hg h hh => hst.mul g (hP₀Γ hg) h (hP₀Γ hh)
      low := hlowP₀
      ker₁ := hker₁
      inv := fun g hg => hinvT' g (Subgroup.subset_closure hg)
      lt := hlt'
      simple := by
        have := isSemisimpleRing_algT hmats'
        have hpos : 0 < finrank ℚ ↥(eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) [i]))) := by
          omega
        have hnt : Nontrivial ↥(eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) [i]))) :=
          Module.nontrivial_of_finrank_pos hpos
        refine isSimpleRing_of_summands _ (summands_algT_eq_top (j := ⟨i, hin⟩) he₁ hmats' ?_)
        rw [show [i] = [(⟨i, hin⟩ : Fin _).val] from rfl, hT'eq]
        exact inf_le_right
      cen := by
        intro g hg c hc hc1
        have hckg : c ∈ closureList kg := (hkg c).2 ⟨hP₀Γ hc, hc1⟩
        have hgcomm : ∀ c' ∈ kg, resT (eqsSub eqs) (rm g) * resT (eqsSub eqs) (rm c') =
            resT (eqsSub eqs) (rm c') * resT (eqsSub eqs) (rm g) := fun c' hc' =>
          ((hmem₂ g).1 hg).2 (rm c') (List.mem_map_of_mem hc')
        have hT := comm_closure_of_comm hQ hiso_kg hkginv hgcomm c hckg
        rw [resT_comm_iff (hinvΓ g (hP₀Γ hg)) (hinvΓ c (hP₀Γ hc))] at hT
        rw [resT_comm_iff (hinvT' g hg) (hinvT' c hc)]
        intro v hv
        exact hT v (hT'le hv) }

/-- **Specification of the halving step** (Lemma 14, computed): from a state satisfying (21), the
outcome of `halvingStepF` meets `StepSpec` for every Jordan constant `C` (with [KP89]). The
subgroups computed by orbit search are exactly those of the mathematics: the setwise stabilizer
`P_s` of `Ω₁`, the centralizer `P₀ = P_s ∩ C(F)` of `F = ℚ[ρ(ker σ)]`, the stabilizer of a
balanced sum of `N₁`-isotypic intersections, and the subgroups of `homStepF`. -/
theorem halvingStepF_spec (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (M : MembershipOracle) (FO : FactorOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {st : HState w} (hst : StateInv Q st) :
    StepSpec Q (closureList st.gens) st.m C (halvingStepF M FO st) := by
  classical
  obtain ⟨m, gens, sym, eqs⟩ := st
  dsimp only [halvingStepF]
  have hTb : span ℚ {x | x ∈ eqsBasis eqs} = eqsSub eqs := span_eqsBasis eqs
  have hinvΓ : ∀ g ∈ closureList gens, PreservesT (eqsSub eqs) (rm g) := invariant_closure hst.inv
  have hTw : finrank ℚ (eqsSub eqs) ≤ w := (Submodule.finrank_le _).trans (by simp)
  have hlt : 2 * w < 3 * finrank ℚ (eqsSub eqs) := hst.lt
  have hw1 : 1 ≤ w := by omega
  have hTpos : 0 < finrank ℚ (eqsSub eqs) := by omega
  have hTnt : Nontrivial (eqsSub eqs) := Module.nontrivial_of_finrank_pos hTpos
  -- `P_s`: the setwise stabilizer of `Ω₁`
  have hact₁ := actSpec_finset gens sym hst.mul
  obtain ⟨hmem₁, htr₁, hlen₁⟩ := stabF_isLeftTransversal M hQ hst.iso (x₀ := (lowList m).toFinset) hact₁
  have hiso₁ := stabF_iso M hQ hst.iso (finsetAct sym) (fun a b => decide (a = b))
    (lowList m).toFinset
  set r₁ := stabF M gens (finsetAct sym) (fun a b => decide (a = b)) (lowList m).toFinset
    with hr₁
  have hPs : ∀ g, g ∈ closureList r₁.1 ↔
      g ∈ closureList gens ∧ ∀ x, sym g x ∈ lowList m ↔ x ∈ lowList m := by
    intro g
    rw [hmem₁]
    simp only [finsetAct]
    rw [finset_image_eq_iff]
    simp only [List.mem_toFinset]
  have hPsΓ : closureList r₁.1 ≤ closureList gens := fun g hg => ((hPs g).1 hg).1
  have hrel₁ : (closureList r₁.1).relIndex (closureList gens) ≤ 2 ^ m := by
    rw [relIndex_eq_index_comap]
    have : (closureList r₁.1).comap (closureList gens).subtype =
        finsetStab (homOfMulOn (closureList gens) sym hst.mul) (lowList m).toFinset := by
      ext g
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, hPs, mem_finsetStab]
      simp only [homOfMulOn_apply, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
    rw [this]
    exact index_finsetStab_le _ _
  -- `ker σ` and `F`
  have hkg := mem_closure_kerGensF M hQ hst.iso sym hst.mul
  have hiso_kg := kerGensF_iso M hQ hst.iso sym
  set kg := kerGensF M gens sym with hkgdef
  have hkgΓ : ∀ c ∈ kg, c ∈ closureList gens := fun c hc =>
    ((hkg c).1 (Subgroup.subset_closure hc)).1
  have hkginv : ∀ c ∈ kg, PreservesT (eqsSub eqs) (rm c) := fun c hc => hinvΓ c (hkgΓ c hc)
  have hkgmats : ∀ X ∈ kg.map rm, PreservesT (eqsSub eqs) X := by
    intro X hX
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hX
    exact hkginv c hc
  have hF : kerAlgT (closureList gens) sym (eqsSub eqs) = algT (kg.map rm) (eqsSub eqs) :=
    kerAlgT_eq_algT hQ hiso_kg hkginv (fun g => hkg g)
  have hFfield : IsField (algT (kg.map rm) (eqsSub eqs)) := hF ▸ hst.field
  -- `P₀ = P_s ∩ C(F)`
  have hinv₁ : ∀ g ∈ r₁.1, PreservesT (eqsSub eqs) (rm g) := fun g hg =>
    hinvΓ g (hPsΓ (Subgroup.subset_closure hg))
  have hact₂ : ∀ g ∈ r₁.1, ∀ v ∈ span ℚ {x | x ∈ eqsBasis eqs},
      rm g *ᵥ v ∈ span ℚ {x | x ∈ eqsBasis eqs} := by
    rw [hTb]
    exact hinv₁
  obtain ⟨-, htr₂, hlen₂⟩ := stabF_isLeftTransversal M hQ hiso₁ (x₀ := kg.map rm)
    (actSpec_conj r₁.1 (eqsBasis eqs) hact₂)
  have hiso₂ := stabF_iso M hQ hiso₁ conjAct (agreeB (eqsBasis eqs)) (kg.map rm)
  have hmem₂ := mem_conjStab_iff M hQ hiso₁ hTb hinv₁ hkgmats
  set r₂ := stabF M r₁.1 conjAct (agreeB (eqsBasis eqs)) (kg.map rm) with hr₂
  have hP₀Ps : closureList r₂.1 ≤ closureList r₁.1 := fun g hg => ((hmem₂ g).1 hg).1
  have hP₀Γ : closureList r₂.1 ≤ closureList gens := hP₀Ps.trans hPsΓ
  have hrel₂ : (closureList r₂.1).relIndex (closureList r₁.1) ≤ w := by
    have hfin₁ : Finite (closureList r₁.1) := (finite_and_card_le hQ hiso₁).1
    have hinvPs : ∀ g ∈ closureList r₁.1, PreservesT (eqsSub eqs) (rm g) := fun g hg =>
      hinvΓ g (hPsΓ hg)
    have hmulPs : ∀ g ∈ closureList r₁.1, ∀ h ∈ closureList r₁.1, sym (g * h) = sym g * sym h :=
      fun g hg h hh => hst.mul g (hPsΓ hg) h (hPsΓ hh)
    set ρ₁ := repT (closureList r₁.1) (eqsSub eqs) hinvPs with hρ₁
    have hρ₁app : ∀ g, ρ₁ g = resT (eqsSub eqs) (rm g) := fun g => rfl
    set σ₁ := homOfMulOn (closureList r₁.1) sym hmulPs with hσ₁
    have hkgPs : ∀ c ∈ kg, c ∈ closureList r₁.1 := fun c hc => (hPs c).2 ⟨hkgΓ c hc, fun x => by
      rw [((hkg c).1 (Subgroup.subset_closure hc)).2]
      rfl⟩
    have hfin_kg : Finite (closureList kg) := (finite_and_card_le hQ hiso_kg).1
    have hker : σ₁.ker = (closureList kg).comap (closureList r₁.1).subtype := by
      ext g
      rw [MonoidHom.mem_ker, hσ₁, homOfMulOn_apply, Subgroup.mem_comap, Subgroup.coe_subtype, hkg]
      exact ⟨fun h => ⟨hPsΓ g.2, h⟩, fun h => h.2⟩
    have hFH : Algebra.adjoin ℚ (ρ₁ '' (σ₁.ker : Set (closureList r₁.1))) =
        algT (kg.map rm) (eqsSub eqs) := by
      rw [hker]
      exact adjoin_repT_closure (closureList r₁.1) hinvPs hkgPs
    have hnorm : ∀ g, ∀ x ∈ algT (kg.map rm) (eqsSub eqs),
        ρ₁ g * x * ρ₁ g⁻¹ ∈ algT (kg.map rm) (eqsSub eqs) := by
      intro g x hx
      rw [← hFH] at hx ⊢
      exact conj_mem_adjoin_image ρ₁ σ₁.ker g hx
    have hidx := index_ker_conjOn_le ρ₁ (algT (kg.map rm) (eqsSub eqs)) hnorm hFfield
    rw [ker_conjOn_eq] at hidx
    have hcomap : (closureList r₂.1).comap (closureList r₁.1).subtype =
        centralizerOf ρ₁ (algT (kg.map rm) (eqsSub eqs)) := by
      ext g
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, hmem₂, mem_centralizerOf]
      simp only [hρ₁app, SetLike.mem_coe]
      rw [comm_algT_iff]
      exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
    rw [relIndex_eq_index_comap, hcomap]
    exact hidx.trans ((finrank_le_of_isField _ hFfield).trans hTw)
  -- `N₁ = ker(P₀ → Sym(Ω₁))`
  have hlowP₀ : ∀ g ∈ closureList r₂.1, ∀ x, sym g x ∈ lowList m ↔ x ∈ lowList m :=
    fun g hg => ((hPs g).1 (hP₀Ps hg)).2
  have hmulP₀ : ∀ g ∈ closureList r₂.1, ∀ h ∈ closureList r₂.1,
      restrictSym (lowList m) (nodup_lowList m) sym (g * h) =
        restrictSym (lowList m) (nodup_lowList m) sym g *
          restrictSym (lowList m) (nodup_lowList m) sym h := fun g hg h hh =>
    restrictSym_mul _ (hst.mul g (hP₀Γ hg) h (hP₀Γ hh)) (hlowP₀ g hg) (hlowP₀ h hh)
  have hn₁ := mem_closure_kerGensF M hQ hiso₂ (restrictSym (lowList m) (nodup_lowList m) sym)
    hmulP₀
  have hiso_n₁ := kerGensF_iso M hQ hiso₂ (restrictSym (lowList m) (nodup_lowList m) sym)
  set n₁ := kerGensF M r₂.1 (restrictSym (lowList m) (nodup_lowList m) sym) with hn₁def
  have hker₁ : ∀ g, g ∈ closureList n₁ ↔ g ∈ closureList r₂.1 ∧ ∀ x ∈ lowList m, sym g x = x := by
    intro g
    rw [hn₁]
    constructor
    · rintro ⟨hg, h1⟩
      exact ⟨hg, (restrictSym_eq_one_iff _ (hlowP₀ g hg)).1 h1⟩
    · rintro ⟨hg, h1⟩
      exact ⟨hg, (restrictSym_eq_one_iff _ (hlowP₀ g hg)).2 h1⟩
  have hn₁P₀ : ∀ n ∈ n₁, n ∈ closureList r₂.1 := fun n hn =>
    ((hker₁ n).1 (Subgroup.subset_closure hn)).1
  have hn₁inv : ∀ X ∈ n₁.map rm, PreservesT (eqsSub eqs) X := by
    intro X hX
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
    exact hinvΓ n (hP₀Γ (hn₁P₀ n hn))
  obtain ⟨-, e₁, he₁⟩ := semisimple_and_idemData FO hQ hiso_n₁
  -- `P₀` normalizes `N₁`, hence permutes the ambient summands
  have hnormal : ∀ g ∈ closureList r₂.1, ∀ n ∈ n₁, g * n * g⁻¹ ∈ closureList n₁ := by
    intro g hg n hn
    rw [hker₁]
    have hnP₀ := hn₁P₀ n hn
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (Subgroup.subset_closure hnP₀ |>
      fun _ => hnP₀)) (Subgroup.inv_mem _ hg), ?_⟩
    exact fix_conj (fun a ha b hb => hst.mul a (hP₀Γ ha) b (hP₀Γ hb)) hg hnP₀
      (hlowP₀ _ (Subgroup.inv_mem _ hg)) ((hker₁ n).1 (Subgroup.subset_closure hn)).2
  have hfinU := finite_units_of hQ hiso_n₁
  have hred₁ := @Isotypic.isReduced_center_genAlg _ (n₁.map rm) _ hfinU.1 hfinU.2
  have hperm : ∀ g ∈ closureList r₂.1, ∃ π : Equiv.Perm (Fin (Isotypic.numSummands FO
      (n₁.map rm))), ∀ i, (ES FO (n₁.map rm) i).map (rm g).mulVecLin =
        ES FO (n₁.map rm) (π i) := fun g hg =>
    Isotypic.exists_perm_isotypicSummand FO hred₁ (glUnits w g)
      (conjBy_mem_genAlg_iff hQ hiso_n₁ (hnormal g hg) (hnormal g⁻¹ (Subgroup.inv_mem _ hg)))
  have hTmap : ∀ g ∈ closureList r₂.1, (eqsSub eqs).map (rm g).mulVecLin = eqsSub eqs :=
    fun g hg => map_eq_of_preservesT (hinvΓ g (hP₀Γ hg)) (hinvΓ _ (Subgroup.inv_mem _ (hP₀Γ hg)))
  -- the dichotomy on the `N₁`-isotypic intersections
  have hsum : ∑ j, finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) j) = finrank ℚ (eqsSub eqs) :=
    (finrank_eq_sum_inf_ES he₁ hn₁inv).symm
  obtain ⟨-, hbal⟩ := pickF_spec (w := w)
    (fun j => finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) j)) (by rw [hsum]; exact hlt)
  have hlen₁₂ : (prodTransversal r₁.2 r₂.2).length ≤ 2 ^ m * w := by
    rw [length_prodTransversal]
    exact Nat.mul_le_mul (hlen₁.trans hrel₁) (hlen₂.trans hrel₂)
  rw [dimsF_eq]
  split
  · /- A balanced sum: its stabilizer in `P₀`. -/
    next I heq =>
    obtain ⟨hb1, hb2⟩ := hbal I heq
    have hSeq := eqsSub_sumMat (FO := FO) (mats := n₁.map rm) eqs I
    have hSdim : finrank ℚ ↥(eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) I))) =
        ∑ j ∈ idxSet FO (n₁.map rm) I, finrank ℚ ↥(eqsSub eqs ⊓ ES FO (n₁.map rm) j) := by
      rw [hSeq]
      exact finrank_inf_iSup_ES he₁ hn₁inv _
    have hSb := span_eqsBasis (eqs ++ rowsOf (sumMat FO (n₁.map rm) I))
    obtain ⟨hmem₃, htr₃, hlen₃⟩ := stabF_isLeftTransversal M hQ hiso₂
      (x₀ := eqsBasis (eqs ++ rowsOf (sumMat FO (n₁.map rm) I))) (actSpec_span r₂.1)
    have hiso₃ := stabF_iso M hQ hiso₂ vecAct spanEqB
      (eqsBasis (eqs ++ rowsOf (sumMat FO (n₁.map rm) I)))
    set r₃ := stabF M r₂.1 vecAct spanEqB (eqsBasis (eqs ++ rowsOf (sumMat FO (n₁.map rm) I)))
      with hr₃
    have hHP₀ : closureList r₃.1 ≤ closureList r₂.1 := fun g hg => ((hmem₃ g).1 hg).1
    have hrel₃ : (closureList r₃.1).relIndex (closureList r₂.1) ≤ 2 ^ w := by
      rw [relIndex_eq_index_comap]
      have hcomap : (closureList r₃.1).comap (closureList r₂.1).subtype =
          subspaceStab ((matAct w).comp (closureList r₂.1).subtype)
            (eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) I))) := by
        ext g
        rw [Subgroup.mem_comap, Subgroup.coe_subtype, hmem₃]
        show _ ↔ (eqsSub (eqs ++ rowsOf (sumMat FO (n₁.map rm) I))).map
          (matAct w (g : GL (Fin w) ℤ)) = _
        rw [span_vecAct, hSb]
        exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
      rw [hcomap]
      refine (index_subspaceStab_le _ _
        (Finset.univ.image fun J : Finset (Fin (Isotypic.numSummands FO (n₁.map rm))) =>
          eqsSub eqs ⊓ ⨆ j ∈ J, ES FO (n₁.map rm) j) ?_).trans ?_
      · intro g
        obtain ⟨π, hπ⟩ := hperm g g.2
        refine Finset.mem_image.2 ⟨(idxSet FO (n₁.map rm) I).image π, Finset.mem_univ _, ?_⟩
        rw [hSeq]
        exact (map_inf_iSup_ES (hTmap g g.2) hπ _).symm
      · calc _ ≤ (Finset.univ : Finset (Finset (Fin (Isotypic.numSummands FO
              (n₁.map rm))))).card := Finset.card_image_le
          _ = 2 ^ Isotypic.numSummands FO (n₁.map rm) := by
              rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (numSummands_le FO _)
    refine ⟨hiso₃, hHP₀.trans hP₀Γ,
      htr₁.prod (htr₂.prod htr₃ hHP₀ hP₀Ps) (hHP₀.trans hP₀Ps) hPsΓ, ?_,
      linearIndependent_eqsBasis _, ?_, ?_, ?_⟩
    · rw [length_prodTransversal, length_prodTransversal]
      calc r₁.2.length * (r₂.2.length * r₃.2.length) ≤ 2 ^ m * (w * 2 ^ w) :=
            Nat.mul_le_mul (hlen₁.trans hrel₁)
              (Nat.mul_le_mul (hlen₂.trans hrel₂) (hlen₃.trans hrel₃))
        _ = 2 ^ w * (2 ^ m * w) := by ring
        _ ≤ 2 ^ ((C + 19 + 2) * (halvingL m w + w)) := halving_bound_balanced hw1
        _ = 2 ^ ((C + 21) * (halvingL m w + w)) := by rw [show C + 19 + 2 = C + 21 by omega]
    · intro h hh v hv
      have hh' := (hmem₃ h).1 (Subgroup.subset_closure hh)
      rw [← hh'.2]
      exact subset_span (List.mem_map_of_mem hv)
    · rw [length_eqsBasis, hSdim]
      exact hb1
    · rw [length_eqsBasis, hSdim]
      exact hb2
  · /- The large summand: the homogeneous part (`homCtx_of_pickF_eq_large`). -/
    next i heq =>
    exact homStepF_spec hKP hC M FO hQ
      (homCtx_of_pickF_eq_large M FO hQ hst (by rw [dimsF_eq]; exact heq)) hP₀Γ
      (htr₁.prod htr₂ hP₀Ps hPsΓ) hlen₁₂

/-! ### The terminal case `m ≤ 1` -/

/-- **The terminal case of Lemma 16** ("In the latter case `P = ker σ`. Pass to the kernel of `ρ` at
index `|C| ≤ 2w²` and choose any `⌈w/3⌉` basis vectors of `T`"): the kernel of the action on `T`
(orbit search on the basis of `T`), the accumulated transversal, and the first `⌈w/3⌉` basis
vectors. -/
def terminalF (M : MembershipOracle) (st : HState w) (tr : List (GL (Fin w) ℤ)) :
    List (GL (Fin w) ℤ) × List (GL (Fin w) ℤ) × List (Vec w) :=
  let r := stabF M st.gens vecAct (fun a b => decide (a = b)) (eqsBasis st.eqs)
  (r.1, prodTransversal tr r.2, (eqsBasis st.eqs).take ((w + 2) / 3))

/-- The final specification, relative to a group `G`: generators of `H ≤ G` (isometries), a
transversal of `H` in `G` of length `≤ B`, and a basis of an `H`-invariant balanced subspace. -/
def FinalSpec (Q : Isotypic.Mat w) (G : Subgroup (GL (Fin w) ℤ)) (B : ℕ)
    (out : List (GL (Fin w) ℤ) × List (GL (Fin w) ℤ) × List (Vec w)) : Prop :=
  (∀ h ∈ out.1, IsQIsometry Q h) ∧ closureList out.1 ≤ G ∧ IsLeftTransversal G (closureList out.1) out.2.1 ∧
    out.2.1.length ≤ B ∧ LinearIndependent ℚ out.2.2.get ∧
    (∀ h ∈ out.1, ∀ s ∈ out.2.2, rm h *ᵥ s ∈ span ℚ {x | x ∈ out.2.2}) ∧
    w ≤ 3 * out.2.2.length ∧ 3 * out.2.2.length ≤ 2 * w

/-- A list fixed by `List.map f` is fixed pointwise by `f`. -/
theorem forall_eq_of_map_eq_self {α : Type*} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, x, hx => absurd hx List.not_mem_nil
  | a :: l, h, x, hx => by
    rw [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact forall_eq_of_map_eq_self h.2 x hx

/-- **Specification of the terminal case.** -/
theorem terminalF_spec (M : MembershipOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef)
    {st : HState w} (hst : StateInv Q st) (hm : st.m ≤ 1) (hw : 2 ≤ w)
    {G : Subgroup (GL (Fin w) ℤ)} (hG : closureList st.gens ≤ G) {tr : List (GL (Fin w) ℤ)}
    (htr : IsLeftTransversal G (closureList st.gens) tr) {B : ℕ} (hB : tr.length ≤ B) :
    FinalSpec Q G (B * (2 * w ^ 2)) (terminalF M st tr) := by
  classical
  obtain ⟨m, gens, sym, eqs⟩ := st
  dsimp only [terminalF]
  have hTb : span ℚ {x | x ∈ eqsBasis eqs} = eqsSub eqs := span_eqsBasis eqs
  have hinvΓ : ∀ g ∈ closureList gens, PreservesT (eqsSub eqs) (rm g) := invariant_closure hst.inv
  have hTw : finrank ℚ (eqsSub eqs) ≤ w := (Submodule.finrank_le _).trans (by simp)
  have hlt : 2 * w < 3 * finrank ℚ (eqsSub eqs) := hst.lt
  have hTpos : 0 < finrank ℚ (eqsSub eqs) := by omega
  have hTnt : Nontrivial (eqsSub eqs) := Module.nontrivial_of_finrank_pos hTpos
  have hfin : Finite (closureList gens) := (finite_and_card_le hQ hst.iso).1
  obtain ⟨hmem, htr', hlen⟩ := stabF_isLeftTransversal M hQ hst.iso (x₀ := eqsBasis eqs) (actSpec_vecEq gens)
  have hiso := stabF_iso M hQ hst.iso vecAct (fun a b => decide (a = b)) (eqsBasis eqs)
  set r := stabF M gens vecAct (fun a b => decide (a = b)) (eqsBasis eqs) with hr
  have hfix : ∀ g, g ∈ closureList r.1 ↔ g ∈ closureList gens ∧ ∀ t ∈ eqsBasis eqs, rm g *ᵥ t = t := by
    intro g
    rw [hmem]
    refine and_congr_right fun _ => ⟨fun h => forall_eq_of_map_eq_self h, fun h => ?_⟩
    show (eqsBasis eqs).map (fun v => rm g *ᵥ v) = eqsBasis eqs
    conv_rhs => rw [← List.map_id (eqsBasis eqs)]
    exact List.map_congr_left h
  have hKΓ : closureList r.1 ≤ closureList gens := fun g hg => ((hfix g).1 hg).1
  -- the index `[Γ : ker ρ] = |ρ(Γ)| ≤ 2 [F : ℚ]² ≤ 2 w²`
  have hrel : (closureList r.1).relIndex (closureList gens) ≤ 2 * w ^ 2 := by
    set ρ := repT (closureList gens) (eqsSub eqs) hinvΓ with hρ
    rw [relIndex_eq_index_comap]
    have hcomap : (closureList r.1).comap (closureList gens).subtype = ρ.toHomUnits.ker := by
      ext g
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, hfix, MonoidHom.mem_ker]
      constructor
      · rintro ⟨-, hg⟩
        apply Units.ext
        show resT (eqsSub eqs) (rm g) = 1
        rw [← resT_one, resT_eq_iff (hinvΓ g g.2) preservesT_one]
        intro v hv
        rw [← hTb] at hv
        rw [one_mulVec]
        exact (agree_span_iff (eqsBasis eqs) (rm g) 1).2 (fun t ht => by rw [hg t ht, one_mulVec])
          v hv |>.trans (one_mulVec v)
      · intro hg
        refine ⟨g.2, fun t ht => ?_⟩
        have h1 : resT (eqsSub eqs) (rm g) = 1 := congrArg Units.val hg
        rw [← resT_one, resT_eq_iff (hinvΓ g g.2) preservesT_one] at h1
        rw [h1 t (hTb ▸ subset_span ht), one_mulVec]
    rw [hcomap, Subgroup.index_ker]
    have hF : IsField (kerAlgT (closureList gens) sym (eqsSub eqs)) := hst.field
    have hsym1 : ∀ g, sym g = 1 := fun g => by
      ext i
      have : Subsingleton (Fin m) := by
        rw [Fin.subsingleton_iff_le_one]
        exact hm
      exact congrArg Fin.val (Subsingleton.elim _ _)
    have hfinR : Finite ρ.toHomUnits.range :=
      Finite.of_surjective _ ρ.toHomUnits.rangeRestrict_surjective
    have hcard := card_le_two_mul_finrank_sq_of_isField _ hF ρ.toHomUnits.range (by
      rintro _ ⟨g, rfl⟩
      exact Algebra.subset_adjoin ⟨g, ⟨g.2, hsym1 g⟩, rfl⟩)
    exact hcard.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      ((finrank_le_of_isField _ hF).trans hTw) 2))
  -- the chosen basis vectors
  have hlenTb : (eqsBasis eqs).length = finrank ℚ (eqsSub eqs) := length_eqsBasis eqs
  have hk : (w + 2) / 3 ≤ (eqsBasis eqs).length := by omega
  have hlentake : ((eqsBasis eqs).take ((w + 2) / 3)).length = (w + 2) / 3 := by
    rw [List.length_take]
    omega
  refine ⟨hiso, hKΓ.trans hG, htr.prod htr' hKΓ hG, ?_, ?_, ?_, ?_, ?_⟩
  · rw [length_prodTransversal]
    exact Nat.mul_le_mul hB (hlen.trans hrel)
  · have hli := linearIndependent_eqsBasis eqs
    have heq : ((eqsBasis eqs).take ((w + 2) / 3)).get =
        (eqsBasis eqs).get ∘ fun i => ⟨i.val, lt_of_lt_of_le i.2 (List.length_take_le' _ _)⟩ := by
      funext i
      simp [List.get_eq_getElem, List.getElem_take]
    rw [heq]
    exact hli.comp _ fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)
  · intro h hh s hs
    have hfixh := ((hfix h).1 (Subgroup.subset_closure hh)).2
    rw [hfixh s (List.mem_of_mem_take hs)]
    exact subset_span hs
  · rw [hlentake]
    omega
  · rw [hlentake]
    omega

/-! ### The exponent budget -/

section Budget

/-- `ℓ = ⌈log₂(2w)⌉`. -/
abbrev lw (w : ℕ) : ℕ := Nat.clog 2 (2 * w)

/-- `X(w) = ⌊√w⌋ ℓ + ℓ² + 1`. -/
abbrev Xw (w : ℕ) : ℕ := Nat.sqrt w * lw w + lw w ^ 2 + 1

/-- **The exponent budget** for finishing Lemma 16 from a state with `m` symbols:
`(C + 21)(2m + (⌈log₂ m⌉ + 2) X(w) + w) + 2ℓ`. -/
def expRest (C w m : ℕ) : ℕ := (C + 21) * (2 * m + (Nat.clog 2 m + 2) * Xw w + w) + 2 * lw w

/-- `L(m, w) + 1 = m + X(w)`. -/
theorem halvingL_add_one (m w : ℕ) : halvingL m w + 1 = m + Xw w := by
  unfold halvingL Xw lw
  ring

/-- The terminal index `2w²` fits the budget. -/
theorem two_mul_sq_le_pow_expRest (C w m : ℕ) : 2 * w ^ 2 ≤ 2 ^ expRest C w m := by
  have h2w := two_mul_le_two_pow_clog w
  have hb : 2 * w ^ 2 ≤ 2 ^ (2 * lw w) := by
    calc 2 * w ^ 2 ≤ (2 * w) ^ 2 := by nlinarith
      _ ≤ (2 ^ lw w) ^ 2 := Nat.pow_le_pow_left h2w 2
      _ = 2 ^ (2 * lw w) := by rw [← pow_mul, mul_comm]
  exact hb.trans (Nat.pow_le_pow_right (by norm_num) (by unfold expRest; omega))

/-- A balanced outcome fits the budget. -/
theorem balanced_le_expRest (C w m : ℕ) : (C + 21) * (halvingL m w + w) ≤ expRest C w m := by
  have hL := halvingL_add_one m w
  have h2 : Xw w ≤ (Nat.clog 2 m + 2) * Xw w := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : halvingL m w + w ≤ 2 * m + (Nat.clog 2 m + 2) * Xw w + w := by omega
  have := Nat.mul_le_mul_left (C + 21) h1
  unfold expRest
  omega

/-- A continuing step fits the budget: `(C+21) L(m, w) + e(m') ≤ e(m)` for `m' ≤ ⌈m/2⌉`. -/
theorem step_le_expRest (C w : ℕ) {m m' : ℕ} (hm : 2 ≤ m) (hm' : m' ≤ (m + 1) / 2) :
    (C + 21) * halvingL m w + expRest C w m' ≤ expRest C w m := by
  have hclog : Nat.clog 2 m' + 1 ≤ Nat.clog 2 m := by
    rw [Nat.clog_of_two_le (by norm_num) hm]
    have := Nat.clog_mono_right 2 (show m' ≤ (m + 2 - 1) / 2 by omega)
    omega
  have hX : (Nat.clog 2 m' + 2) * Xw w + Xw w ≤ (Nat.clog 2 m + 2) * Xw w := by
    calc (Nat.clog 2 m' + 2) * Xw w + Xw w = (Nat.clog 2 m' + 3) * Xw w := by ring
      _ ≤ (Nat.clog 2 m + 2) * Xw w := Nat.mul_le_mul_right _ (by omega)
  have hL := halvingL_add_one m w
  have key : halvingL m w + (2 * m' + (Nat.clog 2 m' + 2) * Xw w + w) ≤
      2 * m + (Nat.clog 2 m + 2) * Xw w + w := by omega
  have := Nat.mul_le_mul_left (C + 21) key
  rw [Nat.mul_add] at this
  unfold expRest
  omega

/-- The budget is monotone in the number of symbols. -/
theorem expRest_mono (C w : ℕ) {m m'' : ℕ} (h : m ≤ m'') : expRest C w m ≤ expRest C w m'' := by
  have h1 := Nat.clog_mono_right 2 h
  have h2 : (Nat.clog 2 m + 2) * Xw w ≤ (Nat.clog 2 m'' + 2) * Xw w :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 := Nat.mul_le_mul_left (C + 21) (show 2 * m + (Nat.clog 2 m + 2) * Xw w + w ≤
    2 * m'' + (Nat.clog 2 m'' + 2) * Xw w + w by omega)
  unfold expRest
  omega

/-- **The constant of Lemma 16's index bound** `[G : H] ≤ 2^{c w}`, for a Jordan constant `C`. -/
def cOf (C : ℕ) : ℕ := 1763 * (C + 21) + 32

/-- `ℓ + 1 ≤ 4 · 2^{⌊ℓ/4⌋}`. -/
theorem succ_le_four_mul_two_pow (l : ℕ) : l + 1 ≤ 4 * 2 ^ (l / 4) := by
  have h1 : l / 4 < 2 ^ (l / 4) := Nat.lt_two_pow_self
  omega

/-- **The total budget**: `24 w + e(17 w) ≤ c w`. -/
theorem final_exp_le (C : ℕ) {w : ℕ} (hw : 1 ≤ w) : 24 * w + expRest C w (17 * w) ≤ cOf C * w := by
  unfold expRest cOf Xw lw
  set l := Nat.clog 2 (2 * w) with hl
  set t := 2 ^ (l / 4) with ht
  set r := Nat.sqrt w with hr
  have hl1 : 1 ≤ l := one_le_clog hw
  have h2w : 2 * w ≤ 2 ^ l := two_mul_le_two_pow_clog w
  have h4w : 2 ^ l ≤ 4 * w := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * w) (by omega)
    rw [← hl] at h
    have : 2 ^ l = 2 * 2 ^ l.pred := by
      rw [← pow_succ']
      congr 1
      rw [Nat.pred_eq_sub_one]
      omega
    omega
  have hclog : Nat.clog 2 (17 * w) ≤ l + 4 := Nat.clog_le_of_le_pow (by rw [pow_add]; omega)
  have hlt : l + 1 ≤ 4 * t := succ_le_four_mul_two_pow l
  have ht1 : 1 ≤ t := Nat.one_le_two_pow
  have ht4 : t ^ 4 ≤ 4 * w := by
    calc t ^ 4 = 2 ^ (4 * (l / 4)) := by rw [ht, ← pow_mul, mul_comm]
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 4 * w := h4w
  have hr2 : r ^ 2 ≤ w := Nat.sqrt_le' w
  -- `t² r ≤ 2w`
  have htr : t ^ 2 * r ≤ 2 * w := by
    rw [← Nat.mul_self_le_mul_self_iff]
    calc t ^ 2 * r * (t ^ 2 * r) = t ^ 4 * r ^ 2 := by ring
      _ ≤ (4 * w) * w := Nat.mul_le_mul ht4 hr2
      _ = 2 * w * (2 * w) := by ring
  have hA : (l + 6) * (r * l) ≤ 192 * w := by
    calc (l + 6) * (r * l) ≤ (24 * t) * (r * (4 * t)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ = 96 * (t ^ 2 * r) := by ring
      _ ≤ 96 * (2 * w) := Nat.mul_le_mul_left _ htr
      _ = 192 * w := by ring
  have hB : (l + 6) * (l ^ 2 + 1) ≤ 1536 * w := by
    have hsq : l ^ 2 + 1 ≤ 16 * t ^ 2 := by
      calc l ^ 2 + 1 ≤ (l + 1) ^ 2 := by nlinarith
        _ ≤ (4 * t) ^ 2 := Nat.pow_le_pow_left hlt 2
        _ = 16 * t ^ 2 := by ring
    calc (l + 6) * (l ^ 2 + 1) ≤ (24 * t) * (16 * t ^ 2) := Nat.mul_le_mul (by omega) hsq
      _ = 384 * (t ^ 3 * 1) := by ring
      _ ≤ 384 * (t ^ 3 * t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht1)
      _ = 384 * t ^ 4 := by ring
      _ ≤ 384 * (4 * w) := Nat.mul_le_mul_left _ ht4
      _ = 1536 * w := by ring
  have hX : (Nat.clog 2 (17 * w) + 2) * (r * l + l ^ 2 + 1) ≤ 1728 * w := by
    calc (Nat.clog 2 (17 * w) + 2) * (r * l + l ^ 2 + 1) ≤ (l + 6) * (r * l + l ^ 2 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (l + 6) * (r * l) + (l + 6) * (l ^ 2 + 1) := by ring
      _ ≤ 192 * w + 1536 * w := Nat.add_le_add hA hB
      _ = 1728 * w := by ring
  have hll : l < 2 ^ l := Nat.lt_two_pow_self
  have h2l : 2 * l ≤ 8 * w := by omega
  have hmain : (C + 21) * (2 * (17 * w) + (Nat.clog 2 (17 * w) + 2) * (r * l + l ^ 2 + 1) + w) ≤
      (C + 21) * (1763 * w) := Nat.mul_le_mul_left _ (by omega)
  have : (C + 21) * (1763 * w) = 1763 * (C + 21) * w := by ring
  have : (1763 * (C + 21) + 32) * w = 1763 * (C + 21) * w + 32 * w := by ring
  omega

end Budget

/-! ### Lemma 16: the loop -/

/-- **Lemma 16's loop** ("Apply Lemma 14 until a balanced sum is returned or `m ≤ 1`"), with fuel:
the transversals of the steps are multiplied. -/
def loopF (M : MembershipOracle) (FO : FactorOracle) :
    ℕ → HState w → List (GL (Fin w) ℤ) →
      List (GL (Fin w) ℤ) × List (GL (Fin w) ℤ) × List (Vec w)
  | 0, st, tr => terminalF M st tr
  | fuel + 1, st, tr =>
    if st.m ≤ 1 then terminalF M st tr
    else
      match halvingStepF M FO st with
      | .balanced H tr' S => (H, prodTransversal tr tr', S)
      | .next st' tr' => loopF M FO fuel st' (prodTransversal tr tr')

/-- The final specification is monotone in the length bound. -/
theorem FinalSpec.mono {Q : Isotypic.Mat w} {G : Subgroup (GL (Fin w) ℤ)} {B B' : ℕ}
    {out : List (GL (Fin w) ℤ) × List (GL (Fin w) ℤ) × List (Vec w)} (h : FinalSpec Q G B out)
    (hB : B ≤ B') : FinalSpec Q G B' out :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hB, h.2.2.2.2⟩

/-- **Specification of the loop**: from a state satisfying (21) with a transversal of length
`≤ B` of its group in `G`, the loop returns `H`, a transversal of `H` in `G` of length
`≤ B · 2^{e(m)}`, and a balanced `H`-invariant subspace (fuel at least the number of symbols). -/
theorem loopF_spec (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (M : MembershipOracle) (FO : FactorOracle) {Q : Isotypic.Mat w} (hQ : Q.PosDef) (hw : 2 ≤ w) :
    ∀ (fuel : ℕ) (st : HState w) (tr : List (GL (Fin w) ℤ)) (G : Subgroup (GL (Fin w) ℤ))
      (B : ℕ), StateInv Q st → st.m ≤ fuel → closureList st.gens ≤ G →
      IsLeftTransversal G (closureList st.gens) tr → tr.length ≤ B →
      FinalSpec Q G (B * 2 ^ expRest C w st.m) (loopF M FO fuel st tr) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st tr G B hst hm hG htr hB
    exact (terminalF_spec M hQ hst (by omega) hw hG htr hB).mono
      (Nat.mul_le_mul_left _ (two_mul_sq_le_pow_expRest C w st.m))
  | succ fuel ih =>
    intro st tr G B hst hm hG htr hB
    simp only [loopF]
    split_ifs with hm1
    · exact (terminalF_spec M hQ hst hm1 hw hG htr hB).mono
        (Nat.mul_le_mul_left _ (two_mul_sq_le_pow_expRest C w st.m))
    · have hstep := halvingStepF_spec hKP hC M FO hQ hst
      cases hout : halvingStepF M FO st with
      | balanced H tr' S =>
        rw [hout] at hstep
        obtain ⟨hiso, hle, htr', hlen', hli, hinv, h1, h2⟩ := hstep
        refine ⟨hiso, hle.trans hG, htr.prod htr' hle hG, ?_, hli, hinv, h1, h2⟩
        rw [length_prodTransversal]
        calc tr.length * tr'.length ≤ B * 2 ^ ((C + 21) * (halvingL st.m w + w)) :=
              Nat.mul_le_mul hB hlen'
          _ ≤ B * 2 ^ expRest C w st.m := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by norm_num) (balanced_le_expRest C w st.m))
      | next st' tr' =>
        rw [hout] at hstep
        obtain ⟨hst', hm', hle, htr', hlen'⟩ := hstep
        have hfuel : st'.m ≤ fuel := by omega
        have h := ih st' (prodTransversal tr tr') G (B * 2 ^ ((C + 21) * halvingL st.m w)) hst'
          hfuel (hle.trans hG) (htr.prod htr' hle hG)
          (by rw [length_prodTransversal]; exact Nat.mul_le_mul hB hlen')
        refine h.mono ?_
        rw [Nat.mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (step_le_expRest C w (by omega) hm'))

/-! ### `BalancedSplit` implemented -/

/-- **Lemma 16** (*A balanced subspace with a small orbit*), computed: Lemma 10's subgroup `J`,
faithful action on `m₀ ≤ 17 w` symbols and transversal (`Lemma10.lemma10F`), the initial state
`(J, ρ, T = E)` (`F = ℚ`), and the loop with fuel `m₀ + 1`. The type is that of
`BalancedSplit.run`. -/
def balancedSplitF (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) {w : ℕ}
    (_Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) :
    List (GL (Fin w) ℤ) × List (GL (Fin w) ℤ) × List (Vec w) :=
  loopF M FO ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1)
    ⟨(Lemma10.lemma10F M P16 O15 O11 O6 OL S).m, (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens,
      Lemma10.rhoF M P16 O15 O11 O6 OL S, []⟩
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T

/-- The kernel algebra of the initial state is trivial: Lemma 10's action is faithful. -/
theorem isField_kerAlgT_init {d : ℕ} {S : List (GL (Fin d) ℤ)} {out : Lemma10.Lemma10Out d}
    {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin out.m)} (hL : Lemma10.IsLemma10Output S out ρ)
    (hd : 1 ≤ d) : IsField (kerAlgT (closureList out.gens) ρ (eqsSub ([] : List (Vec d)))) := by
  have hpos : 0 < finrank ℚ ↥(eqsSub ([] : List (Vec d))) := by
    rw [eqsSub_nil, finrank_top, Module.finrank_fin_fun]
    omega
  have hnt : Nontrivial (eqsSub ([] : List (Vec d))) := Module.nontrivial_of_finrank_pos hpos
  have hρ1 : ρ 1 = 1 := map_one_of_mul (K := closureList out.gens) hL.map_mul
  have hle : kerAlgT (closureList out.gens) ρ (eqsSub ([] : List (Vec d))) ≤ ⊥ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, ⟨hg, hg1⟩, rfl⟩
    have : g = 1 := hL.injOn hg (Subgroup.one_mem _) (by rw [hg1, hρ1])
    subst this
    show resT (eqsSub ([] : List (Vec d))) (rm 1) ∈ (⊥ : Subalgebra ℚ (Module.End ℚ _))
    rw [rm_one, resT_one]
    exact Subalgebra.one_mem _
  refine isField_of_le hle ?_
  exact MulEquiv.isField (Field.toIsField ℚ) (Algebra.botEquiv ℚ _).toMulEquiv

/-- **Lemma 16** (*A balanced subspace with a small orbit*): `balancedSplitF` meets
`BalancedSplit.spec` with the explicit constant `c = cOf C = 1763 (C + 21) + 32`, for every Jordan
constant `C` (`JordanSectionBound C`, from [Col07]), assuming [KP89] (Lemma 12) and the hypotheses
of Lemma 10 ([HM16], [GK00], [Rob24]); the oracles carry their specifications. -/
theorem balancedSplitF_spec (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) {w : ℕ}
    (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) (hQ : Q.PosDef)
    (hS : ∀ g ∈ S, IsQIsometry Q g) (hw : 2 ≤ w) :
    let out := balancedSplitF M P16 O15 O11 O6 OL FO Q S
    (∀ h ∈ out.1, h ∈ Subgroup.closure {x | x ∈ S}) ∧
      (∀ t ∈ out.2.1, t ∈ Subgroup.closure {x | x ∈ S}) ∧
      (∀ g ∈ Subgroup.closure {x | x ∈ S}, ∃ t ∈ out.2.1,
        t⁻¹ * g ∈ Subgroup.closure {x | x ∈ out.1}) ∧
      out.2.1.length ≤ 2 ^ (cOf C * w) ∧
      LinearIndependent ℚ out.2.2.get ∧
      (∀ h ∈ out.1, ∀ s ∈ out.2.2, ratMat h.1 *ᵥ s ∈ span ℚ {x | x ∈ out.2.2}) ∧
      w ≤ 3 * out.2.2.length ∧ 3 * out.2.2.length ≤ 2 * w := by
  intro out
  have hL := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS
  set L := Lemma10.lemma10F M P16 O15 O11 O6 OL S with hLdef
  have hJS : closureList L.gens ≤ closureList S :=
    (Subgroup.closure_le _).2 fun g hg => hL.gens_mem g hg
  have hst₀ : StateInv Q (⟨L.m, L.gens, Lemma10.rhoF M P16 O15 O11 O6 OL S, []⟩ : HState w) :=
    { iso := fun g hg => closure_le_aut hS (hL.gens_mem g hg)
      mul := hL.map_mul
      inv := fun g _ v hv => by rw [eqsSub_nil] at hv ⊢; exact Submodule.mem_top
      lt := by
        show 2 * w < 3 * finrank ℚ ↥(eqsSub ([] : List (Vec w)))
        rw [eqsSub_nil, finrank_top, Module.finrank_fin_fun]
        omega
      field := isField_kerAlgT_init hL (by omega) }
  have htr₀ : IsLeftTransversal (closureList S) (closureList L.gens) L.T := by
    refine ⟨hL.T_mem, fun g hg => ?_, hL.T_distinct⟩
    obtain ⟨t, ht, htg⟩ := hL.T_cover g hg
    exact ⟨t, ht, t⁻¹ * g, htg, (mul_inv_cancel_left t g).symm⟩
  have hfin := loopF_spec hKP hC M FO hQ hw (L.m + 1) _ L.T (closureList S) (2 ^ (24 * w)) hst₀
    (by show L.m ≤ L.m + 1; omega) hJS htr₀ hL.T_length
  obtain ⟨-, hle, ⟨-, hcov, -⟩, hlen, hli, hinv, h1, h2⟩ := hfin
  refine ⟨fun h hh => hle (Subgroup.subset_closure hh), fun t ht => ?_, fun g hg => ?_, ?_,
    hli, hinv, h1, h2⟩
  · obtain ⟨hTmem, -, -⟩ := (show IsLeftTransversal (closureList S) (closureList out.1) out.2.1 from
      (loopF_spec hKP hC M FO hQ hw (L.m + 1) _ L.T (closureList S) (2 ^ (24 * w)) hst₀
        (by show L.m ≤ L.m + 1; omega) hJS htr₀ hL.T_length).2.2.1)
    exact hTmem t ht
  · obtain ⟨t, ht, k, hk, rfl⟩ := hcov g hg
    exact ⟨t, ht, by rw [inv_mul_cancel_left]; exact hk⟩
  · refine hlen.trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hm := hL.m_le
    calc 24 * w + expRest C w L.m ≤ 24 * w + expRest C w (17 * w) :=
          Nat.add_le_add_left (expRest_mono C w hm) _
      _ ≤ cOf C * w := final_exp_le C (by omega)

end SingleExponentialLIP.Algorithm.BalancedSplitF

namespace SingleExponentialLIP.Algorithm

open BalancedSplitF

/-- **The balanced split of Lemma 16**, built from `balancedSplitF` and its specification, for a
Jordan constant `C` (taken as a parameter so that the construction is computable; the final
theorem obtains it from `exists_jordanSectionBound`), under [KP89] and the hypotheses of
Lemma 10. It discharges the interface `BalancedSplit`, with `c = cOf C`. -/
def balancedSplitOf (hKP : KovacsPraeger) (C : ℕ) (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (FO : FactorOracle) : BalancedSplit where
  c := cOf C
  run := balancedSplitF M P16 O15 O11 O6 OL FO
  spec := fun Q S hQ hS hw =>
    balancedSplitF_spec hKP hC hHM hGK hRob M P16 O15 O11 O6 OL FO Q S hQ hS hw

/-- **Theorem 1's output specification with Corollary 1 and Lemma 16 implemented**:
`isCompactIso_lipF` with the point filter `pointFilterOf` and the balanced split `balancedSplitOf`,
so no internal interface remains. For positive definite rational `G`, `G'`, the answer is `none`
exactly when `Iso(G, G') = ∅`, and otherwise `(U, S)` with `U ∈ Iso(G, G')`, `⟨S⟩ = Aut(G)` and
`Iso(G, G') = U Aut(G)`. Hypotheses: [HM16], [GK00], [Rob24] (Lemma 10), [KP89] and a Jordan
constant `C` ([Col07], Lemma 12); the oracles carry their specifications. -/
theorem isCompactIso_lipF_balancedSplitOf (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (hKP : KovacsPraeger) (C : ℕ) (hC : JordanSectionBound.{0} C)
    (CL : CanonLabelingOracle) (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (OL : SimpleQuotientRepOracle) (FO : FactorOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef)
    (hG' : G'.PosDef) :
    (lipF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)
      (balancedSplitOf hKP C hC hHM hGK hRob M P16 O15 O11 O6 OL FO) M HO VO GO SO G G').IsCompactIso
        G G' :=
  isCompactIso_lipF _ _ M HO VO GO SO hG hG'

end SingleExponentialLIP.Algorithm
