import ShortestVectorLIP.WordRAM.Factoring.BerlekampW4

/-!
# Berlekamp's algorithm on the word RAM, V: Level-F facts for the splitting phase

This file collects the Level-F facts about the splitting phase of Berlekamp's algorithm
(`berlekampSplitOne`, `berlekampSplitBy`, `berlekampSplitVec`, `berlekampSplitAll` of
`Factoring/Berlekamp.lean`, [LLL82, §3]) and about `berlekamp` itself that its word-RAM
implementation needs: the loops step by step, and bounds on the sizes valid for **every** input.

## The number of factors, unconditionally

`Factoring/Berlekamp.lean` bounds the number of factors through the invariant `BerlekampInv`,
which needs `f` squarefree. The word-RAM programs must be exact and costed on every input, so we
use a weaker invariant that needs nothing: `SplitDeg n G` says that the factors are nonzero, of
positive degree, with degrees adding up to `n`. A split `g = gcd(g, w) · g / gcd(g, w)` of a nonzero
`g` keeps it (`splitDeg_splitOne`: the degrees of the nonzero factors add up), hence so do all the
passes (`splitDeg_splitBy`, `splitDeg_splitVec`, `splitDeg_splitAll`), and there are never more
than `n` factors (`SplitDeg.length_le`). For `berlekamp p f` with `n = deg (berlekampMonic f) ≥ 1`
the start `[berlekampMonic f]` satisfies `SplitDeg n` (`splitDeg_monic`); for `n = 0` there are no
kernel vectors and `berlekamp p f = [berlekampMonic f]` (`berlekamp_of_deg_zero`).

## The loops

* `splitBy_take_succ`: a splitting pass factor by factor (`flatMap`);
* `splitVec_take_succ`, `berlekampElts_getD`: the loop over `s = 0, 1, …, p − 1`;
* `splitAll_take_succ`: the loop over the kernel vectors;
* `sub_singleton_eq_axpyL`: `v − s = axpyL v (−s) [1] 0`;
* `berlekamp_eq_kernelOfRows`, `deg_berlekampMonic`: the shape of `berlekamp p f`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

section SplitDeg

variable {K : Type*} [Field K] [DecidableEq K]

/-- The degree invariant of the splitting phase: nonzero factors of positive degree whose degrees
add up to `n`. -/
def SplitDeg (n : ℕ) (G : List (List K)) : Prop :=
  (∀ g ∈ G, toPoly g ≠ 0 ∧ 1 ≤ deg g) ∧ (G.map deg).sum = n

/-- A list of lists of positive degree has at most as many entries as the sum of the degrees. -/
theorem length_le_sum_deg : ∀ (G : List (List K)), (∀ g ∈ G, 1 ≤ deg g) →
    G.length ≤ (G.map deg).sum
  | [], _ => by simp
  | g :: G, h => by
    have h1 := h g List.mem_cons_self
    have h2 := length_le_sum_deg G (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- **At most `n` factors.** -/
theorem SplitDeg.length_le {n : ℕ} {G : List (List K)} (h : SplitDeg n G) : G.length ≤ n :=
  h.2 ▸ length_le_sum_deg G (fun g hg => (h.1 g hg).2)

/-- **One split keeps the invariant**: for a nonzero `g` of positive degree, `gcd(g, w)` and
`g / gcd(g, w)` are nonzero and their degrees add up to `deg g`. -/
theorem splitDeg_splitOne (w : List K) {g : List K} (hg : toPoly g ≠ 0) (hg1 : 1 ≤ deg g) :
    SplitDeg (deg g) (berlekampSplitOne w g) := by
  have hD := toPoly_gcdF g w
  have hD0 : toPoly (gcdF g w) ≠ 0 := by
    rw [hD, Ne, gcd_eq_zero_iff]
    exact fun h => hg h.1
  have hq : toPoly (divModF g (gcdF g w)).1 = toPoly g / toPoly (gcdF g w) :=
    toPoly_divModF_fst hD0
  have hdvd : toPoly (gcdF g w) ∣ toPoly g := by
    rw [hD]
    exact gcd_dvd_left _ _
  have hmul : toPoly (gcdF g w) * toPoly (divModF g (gcdF g w)).1 = toPoly g := by
    rw [hq]
    exact EuclideanDomain.mul_div_cancel' hD0 hdvd
  have hq0 : toPoly (divModF g (gcdF g w)).1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hg hmul.symm
  have hdeg : deg (gcdF g w) + deg (divModF g (gcdF g w)).1 = deg g := by
    rw [deg_eq, deg_eq, deg_eq, ← hmul, natDegree_mul hD0 hq0]
  unfold berlekampSplitOne
  dsimp only
  split_ifs with h
  · refine ⟨fun g' hg' => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · exact ⟨hD0, h.1⟩
      · exact ⟨hq0, by omega⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact hdeg
  · refine ⟨fun g' hg' => ?_, by simp⟩
    rw [List.mem_singleton] at hg'
    subst hg'
    exact ⟨hg, hg1⟩

/-- The invariant for a list built by `flatMap` from pieces that satisfy it for each factor. -/
theorem splitDeg_flatMap (f : List K → List (List K))
    (hf : ∀ g, toPoly g ≠ 0 → 1 ≤ deg g → SplitDeg (deg g) (f g)) :
    ∀ (G : List (List K)) {n : ℕ}, SplitDeg n G → SplitDeg n (G.flatMap f)
  | [], _, h => h
  | g :: G, n, h => by
    have hg := h.1 g List.mem_cons_self
    have hG : SplitDeg (G.map deg).sum G := ⟨fun g' hg' => h.1 g' (List.mem_cons_of_mem _ hg'), rfl⟩
    have h1 := hf g hg.1 hg.2
    have h2 := splitDeg_flatMap f hf G hG
    have hsum : n = deg g + (G.map deg).sum := by
      rw [← h.2, List.map_cons, List.sum_cons]
    rw [List.flatMap_cons]
    refine ⟨fun g' hg' => ?_, ?_⟩
    · rcases List.mem_append.1 hg' with hg' | hg'
      · exact h1.1 g' hg'
      · exact h2.1 g' hg'
    · rw [List.map_append, List.sum_append, h1.2, h2.2, hsum]

/-- A splitting pass keeps the invariant. -/
theorem splitDeg_splitBy (w : List K) {n : ℕ} {G : List (List K)} (h : SplitDeg n G) :
    SplitDeg n (berlekampSplitBy w G) :=
  splitDeg_flatMap _ (fun _ hg hg1 => splitDeg_splitOne w hg hg1) G h

/-- The loop over `s ∈ elts` keeps the invariant. -/
theorem splitDeg_splitVec (v : List K) :
    ∀ (elts : List K) {n : ℕ} {G : List (List K)}, SplitDeg n G →
      SplitDeg n (berlekampSplitVec elts v G)
  | [], _, _, h => h
  | s :: ss, _, _, h => by
    rw [berlekampSplitVec, List.foldl_cons]
    exact splitDeg_splitVec v ss (splitDeg_splitBy _ h)

/-- The loop over the kernel vectors keeps the invariant. -/
theorem splitDeg_splitAll (elts : List K) :
    ∀ (V : List (List K)) {n : ℕ} {G : List (List K)}, SplitDeg n G →
      SplitDeg n (berlekampSplitAll elts V G)
  | [], _, _, h => h
  | v :: V, _, _, h => by
    rw [berlekampSplitAll, List.foldl_cons]
    exact splitDeg_splitAll elts V (splitDeg_splitVec v elts h)

/-! ### The loops step by step -/

/-- A splitting pass, one factor further. -/
theorem splitBy_take_succ (w : List K) (G : List (List K)) {k : ℕ} (hk : k < G.length) :
    berlekampSplitBy w (G.take (k + 1)) =
      berlekampSplitBy w (G.take k) ++ berlekampSplitOne w (G.getD k []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, berlekampSplitBy,
    berlekampSplitBy, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem _ _ hk]

/-- The loop over `s ∈ elts`, one value further. -/
theorem splitVec_take_succ (v elts : List K) (G : List (List K)) {k : ℕ} (hk : k < elts.length) :
    berlekampSplitVec (elts.take (k + 1)) v G =
      berlekampSplitBy (sub v [elts.getD k 0]) (berlekampSplitVec (elts.take k) v G) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, berlekampSplitVec,
    berlekampSplitVec, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem _ _ hk]

/-- The loop over the kernel vectors, one vector further. -/
theorem splitAll_take_succ (elts : List K) (V G : List (List K)) {k : ℕ} (hk : k < V.length) :
    berlekampSplitAll elts (V.take (k + 1)) G =
      berlekampSplitVec elts (V.getD k []) (berlekampSplitAll elts (V.take k) G) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, berlekampSplitAll,
    berlekampSplitAll, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem _ _ hk]

end SplitDeg

/-- `v − s = axpyL v (−s) [1] 0`. -/
theorem sub_singleton_eq_axpyL {R : Type*} [Ring R] (v : List R) (s : R) :
    sub v [s] = PolyW.axpyL v (-s) [1] 0 := by
  rw [PolyW.sub_eq_axpyL]
  apply PolyW.list_ext_getD
  · rw [PolyW.length_axpyL, PolyW.length_axpyL, List.length_singleton, List.length_singleton]
  · intro i _
    rw [PolyW.getD_axpyL, PolyW.getD_axpyL, ite_eq_left (Nat.zero_le i),
      ite_eq_left (Nat.zero_le i), Nat.sub_zero]
    rcases i with _ | i
    · simp
    · simp

/-! ### The elements of `𝔽ₚ` and the shape of `berlekamp` -/

section Fp

variable {p : ℕ} [Fact p.Prime]

/-- The `k`-th element of `berlekampElts p` is `k`. -/
theorem berlekampElts_getD {k : ℕ} (hk : k < p) : (berlekampElts p).getD k 0 = (k : ZMod p) := by
  rw [berlekampElts, List.getD_eq_getElem _ _ (by simp; exact hk), List.getElem_map,
    List.getElem_range]

/-- The degree of the monic associate is its length minus one. -/
theorem deg_berlekampMonic (f : List (ZMod p)) :
    deg (berlekampMonic f) = (berlekampMonic f).length - 1 := by
  by_cases hf : toPoly f = 0
  · have : trim f = [] := (trim_eq_nil_iff f).2 hf
    rw [berlekampMonic, this]
    rfl
  · rw [length_berlekampMonic hf, deg_eq, natDegree_berlekampMonic hf]
    rfl

/-- `berlekamp` through the kernel computed from the rows. -/
theorem berlekamp_eq_kernelOfRows (f : List (ZMod p)) :
    berlekamp p f = berlekampSplitAll (berlekampElts p)
      (kernelOfRows (berlekampRows p (berlekampMonic f))) [berlekampMonic f] := by
  rw [kernelOfRows_rows]
  rfl

/-- For a constant (or zero) `f` there is nothing to split. -/
theorem berlekamp_of_deg_zero {f : List (ZMod p)} (h : deg (berlekampMonic f) = 0) :
    berlekamp p f = [berlekampMonic f] := by
  rw [berlekamp, berlekampKernel, h]
  rfl

/-- For `deg (berlekampMonic f) ≥ 1` the monic associate starts the invariant. -/
theorem splitDeg_monic {f : List (ZMod p)} (h : 1 ≤ deg (berlekampMonic f)) :
    SplitDeg (deg (berlekampMonic f)) [berlekampMonic f] := by
  have hF0 : toPoly (berlekampMonic f) ≠ 0 := by
    intro h0
    rw [deg_eq, h0, natDegree_zero] at h
    omega
  exact ⟨fun g hg => by rw [List.mem_singleton] at hg; subst hg; exact ⟨hF0, h⟩, by simp⟩

/-- For `deg (berlekampMonic f) ≥ 1` the monic associate is monic. -/
theorem monic_of_one_le_deg {f : List (ZMod p)} (h : 1 ≤ deg (berlekampMonic f)) :
    (toPoly (berlekampMonic f)).Monic := by
  apply berlekampMonic_monic
  intro h0
  have : trim f = [] := (trim_eq_nil_iff f).2 h0
  rw [berlekampMonic, this] at h
  have h' : deg (smul (lead f)⁻¹ ([] : List (ZMod p))) = 0 := rfl
  omega

end Fp

end BerlekampW

end ShortestVectorLIP.WordRAM
