import SingleExponentialLIP.WordRAM.OracleContracts
import SingleExponentialLIP.WordRAM.LinAlg.Proj
import SingleExponentialLIP.Algorithm.GramGraph
import SingleExponentialLIP.Algorithm.BaseCosets

/-!
# The Gram-graph transporter on the word RAM (Step 1 of `Shell_D`, [Bab16])

Step 1 of `Shell_D` (§3.3 of the paper) computes, for small shells, the transporter `Iso(X, X')`
from the Gram matrices of the two point sets with Babai's isomorphism test for colored graphs
[Bab16]. At Level F this is `Algorithm/GramGraph.lean`: the oriented ordered-pair encoding
`gramGraph`, the decision query `gramQuery`, the individualization search `findIso`, the coset
representatives `autRep`, the generators `autGens` and `gramTransporter`; the Gram matrix of a point
list is `gramMatF` (`Algorithm/BaseCosets.lean`). This file implements exactly these functions on
cslib-frontier's word RAM (same outputs in the same order, and the same oracle queries in the same
order), taking a word-RAM program for [Bab16] as a structure argument `C : GraphIsoCode O` (the
hypothesis of `WordRAM/OracleContracts.lean`) and calling it through `Code.rename`. The cited
program is the only hypothesis. No numbered lemma of the paper is proved here.

## Colors

The pair vertex `(i, j)` of `gramGraph vals Γ ι` has the color `2 t + 1`, where `t =
vals.idxOf (Γ i j)` is the rank of the entry among the distinct values `vals = gramVals Γ Γ'`
(`List.dedup` of the entries of `Γ`, then of `Γ'`, row-major); a point `i` has the color `2 ι i`
with `ι = indivColor P ≤ |P| ≤ A`. These Level-F colors are already word-sized (`t < A² + A'²`, below
an address), so they are kept as they are. `GramColorsW` computes the ranks exactly as Level F: it
materializes `List.dedup` from the right (`dedup (a :: l) = if a ∈ l then dedup l else a :: dedup l`,
`GramShell.dedup_drop_step`) as an array of pointers to the entries, then scans it for the first
occurrence of each entry (`List.idxOf`, `GramShell.idxOf_eq_of_not_mem_take`). Rationals are
compared by `RatEqW` (numerators by `IntCmp`, denominators by `NatCmp`; lowest terms make equality
of rationals equality of their representations).

## Programs

* `RatEqW` (24 registers): the flag `q₁ = q₂` for two `RatAt` rationals.
* `GramColorsW` (52 registers; `RatEqW` in the bank `0, …, 23`): the color indices of the entries
  of `Γ` and `Γ'`.
* `GramGraphW` (24 registers): `gramGraph vals Γ ι` in the `ColoredGraphAt` layout from the color
  indices and the individualization (`n = A + A²` vertices; adjacency `GramShell.adjCode` on vertex
  numbers, `GramShell.gramAdj_toNat`).
* `GramQueryW` (`C.r + 20` registers; `C.code` in the bank `0, …, C.r - 1`): one decision query:
  it rewrites the `A` point colors of the two graphs in place (`2 ι` and `2 (ι ∘ τ⁻¹)`) and runs
  `C.code`; the flag is `O.run` on the two graphs (`gramQuery` for `ι = indivColor P`).
* `IndivSearchW` (`C.r + 60` registers): the search `GramShell.searchF q P₀ k₀ τ₀ d`
  (`indivSearch` for `d = true`, `indivSearchLoop` for `d = false`, levels `k₀, …, A - 1`) on a work
  area holding the colors of `P` and of `k :: P` (`GramShell.indivColor_cons`), the current
  bijection and both Gram graphs. At each level the candidates are tried in order
  (`List.find?` on the filtered candidates, `GramShell.find?_indivCandidates`): the trial bijection
  `indivMove τ k x` is made by swapping two entries in place, queried, and swapped back if rejected.
* `FindIsoW` (`C.r + 90`): `findIso O Γ Γ'` (`GramShell.findIso_eq_searchF`).
* `AutRepW` (`C.r + 80`): `autRep O Γ i j` from the color indices of `Γ`
  (`GramShell.autRep_eq_searchF`).
* `AutGensW` (`C.r + 110`): `autGens O Γ` as one pass over the pairs in row-major order
  (`GramShell.autGens_eq_filterMap`), appending each representative found.
* `GramTransporterW` (`C.r + 140`): `gramTransporter O Γ Γ'`.
* `GramMatW.exec`: `gramMatF G X` is computed by `GramTableW` (`LinAlg/Proj.lean`): its table is
  `gramMatF G X` in the `MatAt` layout (`GramMatW.matAt_gramMatF`).

## Representations

Gram matrices are `MatAt` matrices (the layout of `RatTableAt`, so `GramTableW`'s output is used
as it is). A bijection `σ : Fin A ≃ Fin A'` is a `FinEquivAt` word array (the layout of `PermAt`),
a permutation a `PermAt`, the generators a `PermListAt`, a graph a `ColoredGraphAt`.

## Costs

Let `T = GramQueryW.callBound C A = citedQuasiPolyBound C.c (2 (A + A²))`, the contract's bound at
the actual graph sizes (both graphs have `A + A²` vertices). Then `GramQueryW.time C A = 12 A + 16 +
T`, and `GramTransporterW.time_eq`: `GramTransporterW.time C A ℓ = A² (A² + 2) T + polyTime A ℓ`,
where `A² (A² + 2)` bounds the number of queries (as `gramTransporterCalls_le` at Level F) and
`polyTime A ℓ = 2 GramColorsW.time A A ℓ + (A² + 1) IndivSearchW.frontTime A + 12 A⁵ + 65 A⁴ +
59 A³ + 157 A² + 25 A + 105` is an explicit polynomial in `A` and the digit bound `ℓ` of the entries
(`GramColorsW.time A A ℓ = O(A⁴ ℓ)`, `IndivSearchW.frontTime A = O(A⁴)`). For entries computed by
`gramMatF G X`, `GramMatW.sizes_gramMatF` gives `ℓ ≤ Proj.formDigits n ℓ₀` (and bits at most
`Proj.formBits n β`) in terms of the bounds `β`, `ℓ₀` on the entries of `G` and `X`
(`Proj.sizes_form`), and `GramMatW.ratDigits_le_ratBits` bounds digits by bits. The allocations
`alloc` are explicit sums of the work areas and one contract bound `T` (room for one call). The
word size enters only through `2 ≤ w` and the single `Fits` hypothesis.

## Implementation notes

All new data are written at or above the initial frontier; nothing below it changes. Results lie
inside `[f, frontier)` (pointers in `res`, `resσ`, `resS`), as in `LinAlg/Bareiss.lean`. Every call
of the cited program runs with its frontier at the top of the caller's work area, which is fully
written before the call (graphs, colors, bijection); its output is only a flag, and its scratch
above the work area is abandoned. The only reserved cells written later are the `A²` pointer slots
of the generator list; they are written by `AutGensW` itself, and every representative lies at a
proven fresh address above them (`AutRepW.exec`: `res = f + 4 A`), so no output shares an unwritten
cell. Own registers lie above the banks; preservation across calls uses the frame of
`ExecWithin.rename_post`, preservation across loops `ExecWithin.regs_eq` with `Code.Preserves`
proved by `simp`.

## Main results

`RatEqW.exec`, `GramColorsW.exec`, `GramGraphW.exec`, `GramQueryW.exec`, `IndivSearchW.exec`,
`FindIsoW.exec`, `AutRepW.exec`, `AutGensW.exec`, `GramTransporterW.exec`, each with
`exec_rename`; `GramMatW.exec`, `GramTransporterW.time_eq`. Level F (namespace `GramShell`):
`gramVertexEquiv_of_lt`, `gramVertexEquiv_of_ge`, `gramAdj_toNat`, `gramColor_of_lt`,
`gramColor_of_ge`, `gramPairs_eq_ofFn`, `gramVals_eq_entryList`, `dedup_drop_step`,
`idxOf_eq_of_not_mem_take`, `indivColor_cons`, `indivSearchLoop_drop`, `levelAbove_eq_drop`,
`indivColor_levelUpTo`, `autGens_eq_filterMap`, `findIso_eq_searchF`, `autRep_eq_searchF`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace GramShell

open Algorithm

/-! ### Level F: the vertex numbering of the Gram graph in closed form -/

/-- The point vertices come first. -/
theorem gramVertexEquiv_of_lt {A u : ℕ} (h : u < A + A * A) (hu : u < A) :
    gramVertexEquiv A ⟨u, h⟩ = Sum.inl ⟨u, hu⟩ := by
  have e : (⟨u, h⟩ : Fin (A + A * A)) = Fin.castAdd (A * A) ⟨u, hu⟩ := rfl
  rw [e]
  simp only [gramVertexEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]

/-- The pair vertex `A + e` is the ordered pair `(e / A, e % A)`. -/
theorem gramVertexEquiv_of_ge {A u : ℕ} (h : u < A + A * A) (hu : A ≤ u) :
    gramVertexEquiv A ⟨u, h⟩ = Sum.inr (⟨(u - A) / A, Nat.div_lt_of_lt_mul (by omega)⟩,
      ⟨(u - A) % A, Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos A with h0 | h0
        · subst h0; simp at h
        · exact h0)⟩) := by
  have e : (⟨u, h⟩ : Fin (A + A * A)) = Fin.natAdd A ⟨u - A, by omega⟩ := by
    ext; simp; omega
  rw [e]
  simp only [gramVertexEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finProdFinEquiv_symm_apply]
  rfl

/-- The adjacency of the Gram graph on vertex numbers, as a word. -/
def adjCode (A u v : ℕ) : ℕ :=
  if u < A then (if v < A then 0 else if u = (v - A) / A then 1 else 0)
  else if v < A then (if v = (u - A) / A then 1 else 0)
  else if (u - A) / A = (u - A) % A then 0
  else if (v - A) / A = (u - A) % A then (if (v - A) % A = (u - A) / A then 1 else 0) else 0

/-- **Adjacency in closed form.** -/
theorem gramAdj_toNat (A : ℕ) (u v : Fin (A + A * A)) :
    (gramAdj (gramVertexEquiv A u) (gramVertexEquiv A v)).toNat = adjCode A u v := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  by_cases hua : u < A <;> by_cases hva : v < A
  · rw [gramVertexEquiv_of_lt hu hua, gramVertexEquiv_of_lt hv hva]
    simp [gramAdj, adjCode, hua, hva]
  · rw [gramVertexEquiv_of_lt hu hua, gramVertexEquiv_of_ge hv (by omega)]
    simp only [gramAdj, adjCode, hua, hva, ite_true, ite_false]
    by_cases h : u = (v - A) / A
    · simp [h]
    · simp [h, Fin.ext_iff]
  · rw [gramVertexEquiv_of_ge hu (by omega), gramVertexEquiv_of_lt hv hva]
    simp only [gramAdj, adjCode, hua, hva, ite_true, ite_false]
    by_cases h : v = (u - A) / A
    · simp [h]
    · simp [h, Fin.ext_iff]
  · rw [gramVertexEquiv_of_ge hu (by omega), gramVertexEquiv_of_ge hv (by omega)]
    simp only [gramAdj, adjCode, hua, hva, ite_false]
    by_cases h1 : (u - A) / A = (u - A) % A
    · simp [h1, Fin.ext_iff]
    · by_cases h2 : (v - A) / A = (u - A) % A
      · by_cases h3 : (v - A) % A = (u - A) / A
        · simp [h1, h2, h3, Fin.ext_iff]
        · simp [h1, h2, h3, Fin.ext_iff]
      · simp [h1, h2, Fin.ext_iff]

/-- The color of a point vertex. -/
theorem gramColor_of_lt (vals : List ℚ) {A : ℕ} (Γ : Fin A → Fin A → ℚ) (ι : Fin A → ℕ) {u : ℕ}
    (h : u < A + A * A) (hu : u < A) :
    gramColor vals Γ ι (gramVertexEquiv A ⟨u, h⟩) = 2 * ι ⟨u, hu⟩ := by
  rw [gramVertexEquiv_of_lt h hu]
  rfl

/-- The color of a pair vertex. -/
theorem gramColor_of_ge (vals : List ℚ) {A : ℕ} (Γ : Fin A → Fin A → ℚ) (ι : Fin A → ℕ) {u : ℕ}
    (h : u < A + A * A) (hu : A ≤ u) :
    ∃ (a b : Fin A), (a : ℕ) = (u - A) / A ∧ (b : ℕ) = (u - A) % A ∧
      gramColor vals Γ ι (gramVertexEquiv A ⟨u, h⟩) = 2 * vals.idxOf (Γ a b) + 1 := by
  rw [gramVertexEquiv_of_ge h hu]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-! ### Level F: lists -/

/-- The ordered pairs of points, row-major. -/
def gramPairs (A : ℕ) : List (Fin A × Fin A) :=
  (List.finRange A).flatMap fun i => (List.finRange A).map fun j => (i, j)

theorem gramPairs_eq_ofFn (A : ℕ) :
    gramPairs A = List.ofFn fun e : Fin (A * A) => (e.divNat, e.modNat) := by
  rw [List.ofFn_mul, gramPairs, List.flatMap_def, List.ofFn_eq_map]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro j _
  have hj := j.2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (i : ℕ) = (i * A + j) / A
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  · show (j : ℕ) = (i * A + j) % A
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem length_gramPairs (A : ℕ) : (gramPairs A).length = A * A := by
  rw [gramPairs_eq_ofFn, List.length_ofFn]

theorem getElem_gramPairs {A e : ℕ} (he : e < (gramPairs A).length) :
    (gramPairs A)[e] = (⟨e / A, Nat.div_lt_of_lt_mul (by rw [length_gramPairs] at he; exact he)⟩,
      ⟨e % A, Nat.mod_lt _ (by
        rw [length_gramPairs] at he
        rcases Nat.eq_zero_or_pos A with h0 | h0
        · subst h0; simp at he
        · exact h0)⟩) := by
  simp only [gramPairs_eq_ofFn, List.getElem_ofFn]
  rfl

/-- The entries of a Gram matrix in row-major order. -/
theorem gramEntries_eq {A : ℕ} (Γ : Fin A → Fin A → ℚ) :
    ((List.finRange A).flatMap fun i => (List.finRange A).map (Γ i)) =
      (gramPairs A).map fun p => Γ p.1 p.2 := by
  rw [gramPairs, List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map]
  rfl

/-- The common value list as the deduplicated concatenation of the two entry lists. -/
theorem gramVals_eq {A A' : ℕ} (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ) :
    gramVals Γ Γ' = ((gramPairs A).map (fun p => Γ p.1 p.2) ++
      (gramPairs A').map (fun p => Γ' p.1 p.2)).dedup := by
  rw [gramVals, gramEntries_eq, gramEntries_eq]

/-- One more element in a prefix: `find?` on prefixes. -/
theorem find?_take_succ {α : Type*} (p : α → Bool) (l : List α) {x : ℕ} (hx : x < l.length) :
    (l.take (x + 1)).find? p = ((l.take x).find? p).or (if p l[x] then some l[x] else none) := by
  rw [List.take_add_one, List.find?_append, List.getElem?_eq_getElem hx]
  by_cases h : p l[x] <;> simp [h]

/-- `idxOf` from a prefix scan: the first position holding `a`. -/
theorem idxOf_eq_of_not_mem_take {α : Type*} [DecidableEq α] {l : List α} {a : α} {t : ℕ}
    (ht : t < l.length) (hat : l[t] = a) (hnot : a ∉ l.take t) : l.idxOf a = t := by
  unfold List.idxOf
  rw [List.findIdx_eq ht]
  refine ⟨by simp [hat], fun j hj => ?_⟩
  have hmem : l[j] ∈ l.take t := List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩
  have hne : l[j] ≠ a := fun h => hnot (h ▸ hmem)
  simp [hne]

/-- `idxOf` is determined by a prefix containing the element. -/
theorem idxOf_eq_idxOf_take {α : Type*} [DecidableEq α] {l : List α} {a : α} {t : ℕ}
    (h : a ∈ l.take t) : l.idxOf a = (l.take t).idxOf a := by
  conv_lhs => rw [← List.take_append_drop t l]
  exact List.idxOf_append_of_mem h

/-! ### Level F: individualization colors and the search along the levels -/

/-- The individualization colors after one more point. -/
theorem indivColor_cons {A : ℕ} (k : Fin A) (P : List (Fin A)) (i : Fin A) :
    indivColor (k :: P) i =
      if i = k then 1 else if indivColor P i = 0 then 0 else indivColor P i + 1 := by
  unfold indivColor
  by_cases hik : i = k
  · subst hik; simp
  · by_cases hiP : i ∈ P
    · simp [hik, hiP, List.idxOf_cons_ne _ (Ne.symm hik)]
    · simp [hik, hiP]

/-- Individualization colors are at most the number of individualized points. -/
theorem indivColor_le_length {A : ℕ} (P : List (Fin A)) (i : Fin A) :
    indivColor P i ≤ P.length := by
  unfold indivColor
  split_ifs with h
  · exact List.idxOf_lt_length_iff.2 h
  · exact Nat.zero_le _

/-- No point is individualized: all colors vanish. -/
theorem indivColor_nil {A : ℕ} (i : Fin A) : indivColor ([] : List (Fin A)) i = 0 := by
  simp [indivColor]

/-- The search at level `k` (the remaining levels being `k, k + 1, …, A - 1`). -/
theorem indivSearchLoop_drop {A A' : ℕ} (q : List (Fin A) → (Fin A ≃ Fin A') → Bool)
    (P : List (Fin A)) (τ : Fin A ≃ Fin A') {k : ℕ} (hk : k < A) :
    indivSearchLoop q P ((List.finRange A).drop k) τ =
      match (indivCandidates P).find? (fun x => q (⟨k, hk⟩ :: P) (indivMove τ ⟨k, hk⟩ x)) with
      | none => none
      | some x => indivSearchLoop q (⟨k, hk⟩ :: P) ((List.finRange A).drop (k + 1))
          (indivMove τ ⟨k, hk⟩ x) := by
  have hl : k < (List.finRange A).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hl]
  have : (List.finRange A)[k] = ⟨k, hk⟩ := by simp
  rw [this]
  rfl

/-- No level is left. -/
theorem indivSearchLoop_drop_length {A A' : ℕ} (q : List (Fin A) → (Fin A ≃ Fin A') → Bool)
    (P : List (Fin A)) (τ : Fin A ≃ Fin A') :
    indivSearchLoop q P ((List.finRange A).drop A) τ = some τ := by
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl

/-- The candidates in order, as a filter of the points. -/
theorem find?_indivCandidates {A : ℕ} (P : List (Fin A)) (p : Fin A → Bool) :
    (indivCandidates P).find? p = (List.finRange A).find? fun x => decide (x ∉ P) && p x := by
  unfold indivCandidates
  rw [List.find?_filter]
  congr 1

/-- The levels above `i` are the points after the first `i + 1`. -/
theorem levelAbove_eq_drop {A : ℕ} (i : Fin A) :
    levelAbove i = (List.finRange A).drop (i + 1) := by
  unfold levelAbove
  conv_lhs => rw [← List.take_append_drop (i + 1) (List.finRange A)]
  rw [List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append]
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    simp only [List.getElem_drop, List.getElem_finRange, decide_eq_true_eq]
    rw [Fin.lt_def]
    simp
    omega
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    simp only [List.getElem_take, List.getElem_finRange, decide_eq_true_eq, not_lt]
    rw [Fin.le_def]
    simp only [List.length_take, List.length_finRange] at hj
    simp
    omega

/-- The points up to `i`. -/
theorem levelUpTo_eq_take {A : ℕ} (i : Fin A) :
    levelUpTo i = (List.finRange A).take (i + 1) := by
  unfold levelUpTo
  conv_lhs => rw [← List.take_append_drop (i + 1) (List.finRange A)]
  rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    simp only [List.getElem_drop, List.getElem_finRange, decide_eq_true_eq, not_le]
    rw [Fin.lt_def]
    simp
    omega
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
    simp only [List.getElem_take, List.getElem_finRange, decide_eq_true_eq]
    rw [Fin.le_def]
    simp only [List.length_take, List.length_finRange] at hj
    simp
    omega

/-- The individualization colors of the points up to `i`. -/
theorem indivColor_levelUpTo {A : ℕ} (i t : Fin A) :
    indivColor (levelUpTo i) t = if (t : ℕ) ≤ i then (t : ℕ) + 1 else 0 := by
  unfold indivColor
  by_cases ht : (t : ℕ) ≤ i
  · have hmem : t ∈ levelUpTo i := mem_levelUpTo.2 (Fin.le_def.2 ht)
    rw [ite_eq_left hmem, ite_eq_left ht, levelUpTo_eq_take]
    have hnd : ((List.finRange A).take (i + 1)).Nodup := (List.nodup_finRange A).sublist
      (List.take_sublist _ _)
    have hl : (t : ℕ) < ((List.finRange A).take (i + 1)).length := by simp; omega
    have he : ((List.finRange A).take (i + 1))[(t : ℕ)] = t := by simp
    have := hnd.idxOf_getElem t hl
    rw [he] at this
    rw [this]
  · have hmem : t ∉ levelUpTo i := fun h => ht (Fin.le_def.1 (mem_levelUpTo.1 h))
    rw [ite_eq_right hmem, ite_eq_right ht]

/-- The length of `levelUpTo i`. -/
theorem length_levelUpTo {A : ℕ} (i : Fin A) : (levelUpTo i).length = (i : ℕ) + 1 := by
  rw [levelUpTo_eq_take, List.length_take, List.length_finRange]
  omega

/-! ### Level F: the generators as one pass over the pairs -/

/-- The representative searched for the pair `p`, when `p.1 ≤ p.2`. -/
def autStep (O : GraphIsoOracle) {A : ℕ} (Γ : Fin A → Fin A → ℚ) (p : Fin A × Fin A) :
    Option (Equiv.Perm (Fin A)) :=
  if p.1 ≤ p.2 then autRep O Γ p.1 p.2 else none

/-- **`autGens` in one pass** over the pairs in row-major order. -/
theorem autGens_eq_filterMap (O : GraphIsoOracle) {A : ℕ} (Γ : Fin A → Fin A → ℚ) :
    autGens O Γ = (gramPairs A).filterMap (autStep O Γ) := by
  rw [autGens, gramPairs, List.filterMap_flatMap]
  congr 1
  funext i
  rw [List.filterMap_map, List.filterMap_filter]
  congr 1
  funext j
  simp [autStep, Function.comp]

end GramShell

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Representations -/

section Repr

/-- A bijection `σ : Fin A ≃ Fin A'` at `p`, as a word array: the cell `p` holds `A` and the cell
`p + 1 + i` holds `σ i`, all below `f` (the layout of `PermAt`). -/
def FinEquivAt (_w : ℕ) (m : ℕ → ℕ) (p : ℕ) {A A' : ℕ} (σ : Fin A ≃ Fin A') (f : ℕ) : Prop :=
  p + 1 + A ≤ f ∧ m p = A ∧ ∀ i : Fin A, m (p + 1 + (i : ℕ)) = (σ i : ℕ)

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ}

/-- **Frame.** A bijection below `f` stays valid when memory below `f` is unchanged. -/
theorem FinEquivAt.mono_mem {A A' : ℕ} {σ : Fin A ≃ Fin A'} (h : FinEquivAt w m p σ f)
    (hm : ∀ a < f, m' a = m a) : FinEquivAt w m' p σ f := by
  obtain ⟨hp, hA, hσ⟩ := h
  exact ⟨hp, by rw [hm p (by omega), hA], fun i => by
    rw [hm _ (by have := i.2; omega), hσ i]⟩

/-- Raising the bound keeps a bijection valid. -/
theorem FinEquivAt.mono {A A' : ℕ} {σ : Fin A ≃ Fin A'} (h : FinEquivAt w m p σ f) {f' : ℕ}
    (hf : f ≤ f') : FinEquivAt w m p σ f' :=
  ⟨h.1.trans hf, h.2⟩

/-- **The representation determines the bijection.** -/
theorem FinEquivAt.unique {A A' : ℕ} {σ τ : Fin A ≃ Fin A'} {f' : ℕ} (h : FinEquivAt w m p σ f)
    (h' : FinEquivAt w m p τ f') : σ = τ :=
  Equiv.ext fun i => Fin.ext ((h.2.2 i).symm.trans (h'.2.2 i))

/-- A permutation is a bijection in the same layout. -/
theorem finEquivAt_iff_permAt {A : ℕ} {σ : Equiv.Perm (Fin A)} :
    FinEquivAt w m p σ f ↔ PermAt w m p σ f := Iff.rfl

/-- **Frame.** A colored graph at `p` depends only on its cells `[p, p + 1 + n² + n)`. -/
theorem ColoredGraphAt.frame {Γ : Algorithm.ColoredGraph} (h : ColoredGraphAt m p Γ f)
    (hm : ∀ a, p ≤ a → a < p + 1 + Γ.n * Γ.n + Γ.n → m' a = m a) : ColoredGraphAt m' p Γ f := by
  obtain ⟨hp, hn, hadj, hcol⟩ := h
  refine ⟨hp, by rw [hm p le_rfl (by omega), hn], fun u v => ?_, fun u => ?_⟩
  · have hidx : (u : ℕ) * Γ.n + v < Γ.n * Γ.n := by
      have hu := u.2
      have hv := v.2
      have : (u : ℕ) * Γ.n + v < ((u : ℕ) + 1) * Γ.n := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hu)
    rw [hm _ (by omega) (by omega)]
    exact hadj u v
  · rw [hm _ (by omega) (by have := u.2; omega)]
    exact hcol u

/-- Raising the bound keeps a colored graph valid. -/
theorem ColoredGraphAt.mono {Γ : Algorithm.ColoredGraph} (h : ColoredGraphAt m p Γ f) {f' : ℕ}
    (hf : f ≤ f') : ColoredGraphAt m p Γ f' :=
  ⟨h.1.trans hf, h.2⟩

/-- **Recoloring the points of a Gram graph.** Rewriting the `A` point-color cells with `2 ι'`, and
nothing else of the graph, gives the Gram graph with the individualization `ι'`. -/
theorem ColoredGraphAt.gramGraph_recolor {vals : List ℚ} {A : ℕ} {Γ : Fin A → Fin A → ℚ}
    {ι ι' : Fin A → ℕ} (h : ColoredGraphAt m p (Algorithm.gramGraph vals Γ ι) f)
    (hm : ∀ a, p ≤ a → a < p + 1 + (A + A * A) * (A + A * A) + (A + A * A) →
      (a < p + 1 + (A + A * A) * (A + A * A) ∨ p + 1 + (A + A * A) * (A + A * A) + A ≤ a) →
        m' a = m a)
    (hc : ∀ u : Fin A, m' (p + 1 + (A + A * A) * (A + A * A) + u) = 2 * ι' u) :
    ColoredGraphAt m' p (Algorithm.gramGraph vals Γ ι') f := by
  obtain ⟨hp, hn, hadj, hcol⟩ := h
  have hp' : p + 1 + (A + A * A) * (A + A * A) + (A + A * A) ≤ f := hp
  have hn' : m p = A + A * A := hn
  refine ⟨hp', ?_, fun u v => ?_, fun u => ?_⟩
  · show m' p = A + A * A
    rw [hm p le_rfl (by omega) (Or.inl (by omega)), hn']
  · obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    have hu' : u < A + A * A := hu
    have hv' : v < A + A * A := hv
    have hidx : u * (A + A * A) + v < (A + A * A) * (A + A * A) := by
      have : u * (A + A * A) + v < (u + 1) * (A + A * A) := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hu')
    have e := hadj ⟨u, hu⟩ ⟨v, hv⟩
    change m (p + 1 + (u * (A + A * A) + v)) = _ at e
    change m' (p + 1 + (u * (A + A * A) + v)) = _
    rw [hm _ (by omega) (by omega) (Or.inl (by omega)), e]
    rfl
  · obtain ⟨u, hu⟩ := u
    have hu' : u < A + A * A := hu
    by_cases huA : u < A
    · have := hc ⟨u, huA⟩
      simp only at this
      change m' (p + 1 + (A + A * A) * (A + A * A) + u) =
        Algorithm.gramColor vals Γ ι' (Algorithm.gramVertexEquiv A ⟨u, hu⟩)
      rw [this, GramShell.gramColor_of_lt vals Γ ι' hu huA]
    · have e := hcol ⟨u, hu⟩
      change m (p + 1 + (A + A * A) * (A + A * A) + u) =
        Algorithm.gramColor vals Γ ι (Algorithm.gramVertexEquiv A ⟨u, hu⟩) at e
      change m' (p + 1 + (A + A * A) * (A + A * A) + u) =
        Algorithm.gramColor vals Γ ι' (Algorithm.gramVertexEquiv A ⟨u, hu⟩)
      rw [hm _ (by omega) (by omega) (Or.inr (by omega)), e]
      obtain ⟨a, b, ha, hb, h1⟩ := GramShell.gramColor_of_ge vals Γ ι hu (by omega)
      obtain ⟨a', b', ha', hb', h2⟩ := GramShell.gramColor_of_ge vals Γ ι' hu (by omega)
      have : a = a' := Fin.ext (ha.trans ha'.symm)
      have : b = b' := Fin.ext (hb.trans hb'.symm)
      subst a' b'
      rw [h1, h2]

end Repr

/-! ### Equality of rationals -/

namespace RatEqW

/-- The first operand of `IntCmp` (bank register `IntCmp.pa`). -/
abbrev iPa : Fin 24 := 12
/-- The second operand of `IntCmp` (bank register `IntCmp.pb`). -/
abbrev iPb : Fin 24 := 13
/-- The answer of `IntCmp` (bank register `IntCmp.ord`). -/
abbrev iOrd : Fin 24 := 14
/-- The first operand of `NatCmp` (bank register `NatCmp.pa`). -/
abbrev cPa : Fin 24 := 0
/-- The second operand of `NatCmp` (bank register `NatCmp.pb`). -/
abbrev cPb : Fin 24 := 1
/-- The answer of `NatCmp` (bank register `NatCmp.ord`). -/
abbrev cOrd : Fin 24 := 4
/-- Address of the first rational (preserved). -/
abbrev pa : Fin 24 := 18
/-- Address of the second rational (preserved). -/
abbrev pb : Fin 24 := 19
/-- The answer: `1` if the rationals are equal and `0` otherwise. -/
abbrev flag : Fin 24 := 20
/-- Scratch. -/
abbrev s : Fin 24 := 21
/-- Scratch. -/
abbrev t : Fin 24 := 22
/-- Constant one. -/
abbrev one : Fin 24 := 23

/-- **Equality of two rationals in lowest terms**: compare the numerators (`IntCmp`), and if they
are equal the denominators (`NatCmp`). -/
def program : Code .standard 24 := ram[
  one ← #1; s ← *pa; t ← *pb; iPa ← s; iPb ← t;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  if iOrd = one then [
    s ← pa + one; s ← *s; t ← pb + one; t ← *t; cPa ← s; cPb ← t;
    ⟪NatCmp.program.rename (natBank (by norm_num))⟫;
    if cOrd = one then [ flag ← #1 ] else [ flag ← #0 ]
  ] else [ flag ← #0 ] ]

/-- The instruction bound, for digit counts `l₁ = ratDigits w q₁` and `l₂ = ratDigits w q₂`. -/
def time (l₁ l₂ : ℕ) : ℕ := 6 * (l₁ + l₂) + 60

/-- **Equality test.** For rationals `q₁` at `pa` and `q₂` at `pb` below an address `f` that fits
a word, the program sets `flag` to `1` if `q₁ = q₂` and to `0` otherwise, within
`6 (ratDigits w q₁ + ratDigits w q₂) + 60` instructions. Memory, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {q₁ q₂ : ℚ} {f : ℕ}
    (hp : RatAt w x.mem (x.regs pa) q₁ f) (hq : RatAt w x.mem (x.regs pb) q₂ f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time (ratDigits w q₁) (ratDigits w q₂)) ∧
      y.regs flag = (if q₁ = q₂ then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hp ⊢
  rw [hpB] at hq ⊢
  obtain ⟨hpA1, hnum₁, hden₁⟩ := hp
  obtain ⟨hpB1, hnum₂, hden₂⟩ := hq
  have h1 : Fits w 1 := fits_one (by omega)
  have hfA : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfB : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hpA, hpB]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs iPa = x.mem pA := by subst hx₁; wram_simp
  have e₂ : x₁.regs iPb = x.mem pB := by subst hx₁; wram_simp
  have em : x₁.mem = x.mem := by subst hx₁; wram_simp
  wram_call (IntCmp.exec hw (x₁.comap (natBank (k := 18) (n := 24) (by norm_num)))
    (z₁ := q₁.num) (z₂ := q₂.num) (f := f)
    (by show IntAt w x₁.mem (x₁.regs iPa) _ f; rw [e₁, em]; exact hnum₁)
    (by show IntAt w x₁.mem (x₁.regs iPb) _ f; rw [e₂, em]; exact hnum₂) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hord₁, hmem₁, -, -⟩, hout₁⟩
  have hord₁' : y₁.regs iOrd =
      if q₁.num < q₂.num then 0 else if q₁.num = q₂.num then 1 else 2 := hord₁
  have k₁pa : y₁.regs pa = pA := by
    rw [hout₁ pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpA]
  have k₁pb : y₁.regs pb = pB := by
    rw [hout₁ pb (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpB]
  have k₁one : y₁.regs one = 1 := by
    rw [hout₁ one (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  have hm₁ : y₁.mem = x.mem := by rw [hmem₁, em]
  by_cases hn : q₁.num = q₂.num
  · have hord : y₁.regs iOrd = 1 := by
      rw [hord₁', ite_eq_right (by omega), ite_eq_left hn]
    wram_exec [hord, k₁one, k₁pa, k₁pb, hm₁]
    refine WP.name fun x₂ hx₂ => ?_
    have f₁ : x₂.regs cPa = x.mem (pA + 1) := by subst hx₂; wram_simp [k₁pa, hm₁]
    have f₂ : x₂.regs cPb = x.mem (pB + 1) := by subst hx₂; wram_simp [k₁pb, hm₁]
    have em₂ : x₂.mem = x.mem := by subst hx₂; wram_simp [hm₁]
    wram_call (NatCmp.exec hw (x₂.comap (natBank (k := 12) (n := 24) (by norm_num)))
      (A := q₁.den) (B := q₂.den)
      (by show Holds w x₂.mem (x₂.regs cPa) _; rw [f₁, em₂]; exact hden₁.1)
      (by show Holds w x₂.mem (x₂.regs cPb) _; rw [f₂, em₂]; exact hden₂.1)
      (by show Fits w (blockEnd w (x₂.regs cPa) _); rw [f₁]; exact hfit.of_le hden₁.2)
      (by show Fits w (blockEnd w (x₂.regs cPb) _); rw [f₂]; exact hfit.of_le hden₂.2))
      renamed (natBank_injective _) with y₂ ⟨⟨hord₂, hmem₂, -, -, -, -⟩, hout₂⟩
    have hord₂' : y₂.regs cOrd =
        if q₁.den < q₂.den then 0 else if q₁.den = q₂.den then 1 else 2 := hord₂
    have k₂pa : y₂.regs pa = pA := by
      rw [hout₂ pa (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁pa]
    have k₂pb : y₂.regs pb = pB := by
      rw [hout₂ pb (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁pb]
    have k₂one : y₂.regs one = 1 := by
      rw [hout₂ one (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁one]
    have hm₂ : y₂.mem = x.mem := by rw [hmem₂, em₂]
    by_cases hd : q₁.den = q₂.den
    · have hord' : y₂.regs cOrd = 1 := by
        rw [hord₂', ite_eq_right (by omega), ite_eq_left hd]
      have hq : q₁ = q₂ := Rat.ext hn hd
      wram_exec [hord', k₂one]
      refine ⟨by unfold ratDigits IntCmp.time NatCmp.time; omega, ?_, ?_, ?_, ?_⟩
      · wram_simp; rw [ite_eq_left hq]
      · wram_simp [hm₂]
      · wram_simp [k₂pa]
      · wram_simp [k₂pb]
    · have hord' : y₂.regs cOrd ≠ 1 := by
        rw [hord₂']; split_ifs <;> omega
      have hq : q₁ ≠ q₂ := fun h => hd (by rw [h])
      wram_exec [k₂one]
      refine ⟨by unfold ratDigits IntCmp.time NatCmp.time; omega, ?_, ?_, ?_, ?_⟩
      · wram_simp; rw [ite_eq_right hq]
      · wram_simp [hm₂]
      · wram_simp [k₂pa]
      · wram_simp [k₂pb]
  · have hord : y₁.regs iOrd ≠ 1 := by
      rw [hord₁']; split_ifs <;> omega
    have hq : q₁ ≠ q₂ := fun h => hn (by rw [h])
    wram_exec [k₁one]
    refine ⟨by unfold ratDigits IntCmp.time; omega, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [ite_eq_right hq]
    · wram_simp [hm₁]
    · wram_simp [k₁pa]
    · wram_simp [k₁pb]

/-- **Equality test on renamed registers.** `RatEqW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q₁ q₂ : ℚ} {f : ℕ} (hp : RatAt w x.mem (x.regs (g pa)) q₁ f)
    (hq : RatAt w x.mem (x.regs (g pb)) q₂ f) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time (ratDigits w q₁) (ratDigits w q₂)) ∧
      y.regs (g flag) = (if q₁ = q₂ then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hp hq hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end RatEqW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The Gram graph in memory -/

namespace GramGraphW

open Algorithm

/-- The number `A` of points (preserved). -/
abbrev na : Fin 24 := 0
/-- The address of the color indices `cᵢⱼ` of the pair vertices, row-major (preserved). -/
abbrev pc : Fin 24 := 1
/-- The address of the individualization colors `ι i` of the points (preserved). -/
abbrev pind : Fin 24 := 2
/-- The frontier. -/
abbrev frontier : Fin 24 := 3
/-- The result: the address of the graph, the initial frontier. -/
abbrev res : Fin 24 := 4
/-- The number `n = A + A²` of vertices. -/
abbrev n : Fin 24 := 5
/-- The number `n²` of adjacency cells. -/
abbrev nn : Fin 24 := 6
/-- The address `f + 1` of the first adjacency cell. -/
abbrev base : Fin 24 := 7
/-- The index of the adjacency cell. -/
abbrev c : Fin 24 := 8
/-- The row `c / n`. -/
abbrev ru : Fin 24 := 9
/-- The column `c % n`. -/
abbrev rv : Fin 24 := 10
/-- Scratch. -/
abbrev re : Fin 24 := 11
/-- Scratch. -/
abbrev ra : Fin 24 := 12
/-- Scratch. -/
abbrev rb : Fin 24 := 13
/-- Scratch. -/
abbrev rc : Fin 24 := 14
/-- Scratch. -/
abbrev rd : Fin 24 := 15
/-- The value of the cell. -/
abbrev val : Fin 24 := 16
/-- Scratch. -/
abbrev t : Fin 24 := 17
/-- The address of the first color cell. -/
abbrev cb : Fin 24 := 18
/-- The vertex of the color cell. -/
abbrev u : Fin 24 := 19
/-- Constant one. -/
abbrev one : Fin 24 := 20
/-- Constant zero. -/
abbrev zero : Fin 24 := 21
/-- Scratch. -/
abbrev rs : Fin 24 := 22

/-- The cells of the Gram graph on `A` points: the vertex count, `n²` adjacency cells and `n`
colors, `n = A + A²`. -/
def gsize (A : ℕ) : ℕ := 1 + (A + A * A) * (A + A * A) + (A + A * A)

/-- The adjacency `adjCode A (c / n) (c % n)` of the cell `c`, by cases. -/
def adjVal : Code .standard 24 := ram[
  ru ← c / n; rv ← c % n;
  if ru < na then [
    if rv < na then [ val ← zero ] else [
      re ← rv - na; ra ← re / na;
      if ru = ra then [ val ← one ] else [ val ← zero ] ]
  ] else [
    re ← ru - na; ra ← re / na; rb ← re % na;
    if rv < na then [
      if rv = ra then [ val ← one ] else [ val ← zero ]
    ] else [
      re ← rv - na; rc ← re / na; rd ← re % na;
      if ra = rb then [ val ← zero ] else [
        if rc = rb then [
          if rd = ra then [ val ← one ] else [ val ← zero ]
        ] else [ val ← zero ] ] ] ] ]

/-- One adjacency cell. -/
def adjBody : Code .standard 24 := ram[ ⟪adjVal⟫; t ← base + c; *t ← val; c ← c + one ]

/-- The color of the vertex `u`: `2 ι u` for a point, `2 c + 1` for a pair. -/
def colVal : Code .standard 24 := ram[
  if u < na then [ t ← pind + u; t ← *t; t ← t + t ]
  else [ re ← u - na; t ← pc + re; t ← *t; t ← t + t; t ← t + one ] ]

/-- One color cell. -/
def colBody : Code .standard 24 := ram[ ⟪colVal⟫; rs ← cb + u; *rs ← t; u ← u + one ]

/-- **The Gram graph** at the frontier: the vertex count, the adjacency cells, the colors. -/
def program : Code .standard 24 := ram[
  one ← #1; zero ← #0;
  n ← na * na; n ← na + n; nn ← n * n;
  res ← frontier; *res ← n; base ← res + one;
  c ← #0;
  while c < nn do [ ⟪adjBody⟫ ];
  cb ← base + nn; u ← #0;
  while u < n do [ ⟪colBody⟫ ];
  frontier ← cb + n ]

/-- The instruction bound for `A` points. -/
def time (A : ℕ) : ℕ := 24 * ((A + A * A) * (A + A * A)) + 12 * (A + A * A) + 20

/-- The adjacency value in closed form. -/
theorem adjVal_exec {w A j : ℕ} (y : Data 24) (hc : y.regs c = j) (hn : y.regs n = A + A * A)
    (hna : y.regs na = A) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hlt : j < (A + A * A) * (A + A * A)) (hfit : Fits w j) :
    ∃ z, ExecWithin w adjVal y z 18 ∧
      z.regs val = GramShell.adjCode A (j / (A + A * A)) (j % (A + A * A)) ∧ z.mem = y.mem := by
  have hNpos : 0 < A + A * A := by
    rcases Nat.eq_zero_or_pos (A + A * A) with h | h
    · rw [h] at hlt; simp at hlt
    · exact h
  obtain ⟨U, hU⟩ : ∃ U, j / (A + A * A) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, j % (A + A * A) = V := ⟨_, rfl⟩
  have hUj : U ≤ j := hU ▸ Nat.div_le_self _ _
  have hVj : V ≤ j := hV ▸ Nat.mod_le _ _
  obtain ⟨X1, hX1⟩ : ∃ X, (V - A) / A = X := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ X, (V - A) % A = X := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, (U - A) / A = X := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ X, (U - A) % A = X := ⟨_, rfl⟩
  have hX1j : X1 ≤ j := hX1 ▸ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans hVj
  have hY1j : Y1 ≤ j := hY1 ▸ ((Nat.mod_le _ _).trans (Nat.sub_le _ _)).trans hVj
  have hX2j : X2 ≤ j := hX2 ▸ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans hUj
  have hY2j : Y2 ≤ j := hY2 ▸ ((Nat.mod_le _ _).trans (Nat.sub_le _ _)).trans hUj
  have fU : Fits w U := hfit.of_le hUj
  have fV : Fits w V := hfit.of_le hVj
  have fVA : Fits w (V - A) := hfit.of_le (by omega)
  have fUA : Fits w (U - A) := hfit.of_le (by omega)
  have fX1 : Fits w X1 := hfit.of_le hX1j
  have fY1 : Fits w Y1 := hfit.of_le hY1j
  have fX2 : Fits w X2 := hfit.of_le hX2j
  have fY2 : Fits w Y2 := hfit.of_le hY2j
  rw [hU, hV]
  simp only [GramShell.adjCode, hX1, hY1, hX2, hY2]
  unfold adjVal
  wram_exec [hc, hn, hna, hone, hzero, hU, hV, hX1, hY1, hX2, hY2]
  all_goals (refine ⟨?_, rfl⟩; wram_simp; split_ifs; omega)

/-- **Frame.** The invariant of the adjacency loop after `j` cells. -/
def AdjInv (m₀ : ℕ → ℕ) (A f pC pI : ℕ) (j : ℕ) (y : Data 24) : Prop :=
  y.regs na = A ∧ y.regs pc = pC ∧ y.regs pind = pI ∧ y.regs n = A + A * A ∧
    y.regs nn = (A + A * A) * (A + A * A) ∧ y.regs base = f + 1 ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧
    (∀ j' < j, y.mem (f + 1 + j') = GramShell.adjCode A (j' / (A + A * A)) (j' % (A + A * A))) ∧
    ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = Function.update m₀ f (A + A * A) a

/-- One adjacency cell. -/
theorem adj_step {w A f pC pI : ℕ} {m₀ : ℕ → ℕ} (hfit : Fits w (f + gsize A)) (y : Data 24)
    (hy : AdjInv m₀ A f pC pI (y.regs c) y) (hlt : y.regs c < (A + A * A) * (A + A * A)) :
    ∃ z, ExecWithin w adjBody y z 21 ∧ AdjInv m₀ A f pC pI (y.regs c + 1) z ∧
      z.regs c = y.regs c + 1 := by
  obtain ⟨g_na, g_pc, g_pi, g_n, g_nn, g_base, g_res, g_one, g_zero, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs c = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hgs : gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
  have fj : Fits w j := hfit.of_le (by omega)
  have fj1 : Fits w (j + 1) := hfit.of_le (by omega)
  have ffj : Fits w (f + 1 + j) := hfit.of_le (by omega)
  obtain ⟨z₁, hz₁, hval, hmem⟩ := adjVal_exec y hj g_n g_na g_one g_zero hlt fj
  have p_c : z₁.regs c = j := by rw [hz₁.regs_eq (by decide), hj]
  have p_base : z₁.regs base = f + 1 := by rw [hz₁.regs_eq (by decide), g_base]
  have p_one : z₁.regs one = 1 := by rw [hz₁.regs_eq (by decide), g_one]
  have p_na : z₁.regs na = A := by rw [hz₁.regs_eq (by decide), g_na]
  have p_pc : z₁.regs pc = pC := by rw [hz₁.regs_eq (by decide), g_pc]
  have p_pi : z₁.regs pind = pI := by rw [hz₁.regs_eq (by decide), g_pi]
  have p_n : z₁.regs n = A + A * A := by rw [hz₁.regs_eq (by decide), g_n]
  have p_nn : z₁.regs nn = (A + A * A) * (A + A * A) := by rw [hz₁.regs_eq (by decide), g_nn]
  have p_res : z₁.regs res = f := by rw [hz₁.regs_eq (by decide), g_res]
  have p_zero : z₁.regs zero = 0 := by rw [hz₁.regs_eq (by decide), g_zero]
  obtain ⟨hc', -⟩ := prefix_write_step
    (e := fun j' => GramShell.adjCode A (j' / (A + A * A)) (j' % (A + A * A)))
    (m := z₁.mem) (m₀ := Function.update m₀ f (A + A * A)) (d := f + 1) (j := j)
    (fun i hi => by rw [hmem]; exact hdone i hi) (fun a ha => by rw [hmem]; exact hrest a ha) rfl
  unfold adjBody
  wram_exec
  refine WP.of_execWithin hz₁ ?_
  wram_exec [p_c, p_base, p_one, hval]
  refine ⟨?_, by wram_simp [p_c]⟩
  unfold AdjInv
  exact ⟨by wram_simp [p_na], by wram_simp [p_pc], by wram_simp [p_pi], by wram_simp [p_n],
    by wram_simp [p_nn], by wram_simp [p_base], by wram_simp [p_res], by wram_simp [p_one],
    by wram_simp [p_zero], fun i hi => by wram_simp; exact hc' i hi,
    fun a ha => by wram_simp; rw [hmem]; exact hrest a (by omega)⟩

/-- The color of vertex `j` read from the arrays of `m`. -/
def colorCode (m : ℕ → ℕ) (A pC pI j : ℕ) : ℕ :=
  if j < A then 2 * m (pI + j) else 2 * m (pC + (j - A)) + 1

/-- The color value. -/
theorem colVal_exec {w A j pC pI F : ℕ} (y : Data 24) (hu : y.regs u = j) (hna : y.regs na = A)
    (hpc : y.regs pc = pC) (hpi : y.regs pind = pI) (hone : y.regs one = 1)
    (hj : j < A + A * A) (hpcA : pC + A * A ≤ F) (hpiA : pI + A ≤ F)
    (hcv : ∀ e < A * A, y.mem (pC + e) ≤ 2 * (A * A)) (hiv : ∀ i < A, y.mem (pI + i) ≤ A)
    (hfit : Fits w (F + 4 * (A * A) + 2)) :
    ∃ z, ExecWithin w colVal y z 7 ∧ z.regs t = colorCode y.mem A pC pI j ∧ z.mem = y.mem := by
  unfold colVal colorCode
  by_cases hjA : j < A
  · have hv := hiv j hjA
    have hAA : A ≤ A * A := Nat.le_mul_self A
    have f₁ : Fits w (pI + j) := hfit.of_le (by omega)
    have f₂ : Fits w (y.mem (pI + j)) := hfit.of_le (by omega)
    have f₃ : Fits w (y.mem (pI + j) + y.mem (pI + j)) := hfit.of_le (by omega)
    wram_exec [hu, hna, hpi]
    refine ⟨?_, rfl⟩
    wram_simp
    rw [ite_eq_left hjA]
    omega
  · have he : j - A < A * A := by omega
    have hv := hcv (j - A) he
    have f₀ : Fits w (j - A) := hfit.of_le (by omega)
    have f₁ : Fits w (pC + (j - A)) := hfit.of_le (by omega)
    have f₂ : Fits w (y.mem (pC + (j - A))) := hfit.of_le (by omega)
    have f₃ : Fits w (y.mem (pC + (j - A)) + y.mem (pC + (j - A))) := hfit.of_le (by omega)
    have f₄ : Fits w (y.mem (pC + (j - A)) + y.mem (pC + (j - A)) + 1) := hfit.of_le (by omega)
    wram_exec [hu, hna, hpc, hone]
    refine ⟨?_, rfl⟩
    wram_simp
    rw [ite_eq_right hjA]
    omega

/-- The invariant of the color loop after `j` cells. -/
def ColInv (m₁ : ℕ → ℕ) (A f pC pI : ℕ) (j : ℕ) (y : Data 24) : Prop :=
  y.regs na = A ∧ y.regs pc = pC ∧ y.regs pind = pI ∧ y.regs n = A + A * A ∧
    y.regs cb = f + 1 + (A + A * A) * (A + A * A) ∧ y.regs res = f ∧ y.regs one = 1 ∧
    (∀ j' < j, y.mem (f + 1 + (A + A * A) * (A + A * A) + j') = colorCode m₁ A pC pI j') ∧
    ∀ a, ¬(f + 1 + (A + A * A) * (A + A * A) ≤ a ∧ a < f + 1 + (A + A * A) * (A + A * A) + j) →
      y.mem a = m₁ a

/-- One color cell. -/
theorem col_step {w A f pC pI : ℕ} {m₁ : ℕ → ℕ} (hpcA : pC + A * A ≤ f) (hpiA : pI + A ≤ f)
    (hcv : ∀ e < A * A, m₁ (pC + e) ≤ 2 * (A * A)) (hiv : ∀ i < A, m₁ (pI + i) ≤ A)
    (hfit : Fits w (f + gsize A)) (h4 : 4 * (A * A) + 2 ≤ gsize A) (y : Data 24)
    (hy : ColInv m₁ A f pC pI (y.regs u) y) (hlt : y.regs u < A + A * A) :
    ∃ z, ExecWithin w colBody y z 10 ∧ ColInv m₁ A f pC pI (y.regs u + 1) z ∧
      z.regs u = y.regs u + 1 := by
  obtain ⟨g_na, g_pc, g_pi, g_n, g_cb, g_res, g_one, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs u = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hgs : gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
  have hlow : ∀ a < f, y.mem a = m₁ a := fun a ha => hrest a (by omega)
  obtain ⟨z₁, hz₁, hval, hmem⟩ := colVal_exec (F := f) y hj g_na g_pc g_pi g_one hlt hpcA hpiA
    (fun e he => by rw [hlow _ (by omega)]; exact hcv e he)
    (fun i hi => by rw [hlow _ (by omega)]; exact hiv i hi) (hfit.of_le (by omega))
  have hcode : colorCode y.mem A pC pI j = colorCode m₁ A pC pI j := by
    unfold colorCode
    split_ifs
    · rw [hlow _ (by omega)]
    · rw [hlow _ (by omega)]
  have p_u : z₁.regs u = j := by rw [hz₁.regs_eq (by decide), hj]
  have p_cb : z₁.regs cb = f + 1 + (A + A * A) * (A + A * A) := by
    rw [hz₁.regs_eq (by decide), g_cb]
  have p_one : z₁.regs one = 1 := by rw [hz₁.regs_eq (by decide), g_one]
  have p_na : z₁.regs na = A := by rw [hz₁.regs_eq (by decide), g_na]
  have p_pc : z₁.regs pc = pC := by rw [hz₁.regs_eq (by decide), g_pc]
  have p_pi : z₁.regs pind = pI := by rw [hz₁.regs_eq (by decide), g_pi]
  have p_n : z₁.regs n = A + A * A := by rw [hz₁.regs_eq (by decide), g_n]
  have p_res : z₁.regs res = f := by rw [hz₁.regs_eq (by decide), g_res]
  have ffj : Fits w (f + 1 + (A + A * A) * (A + A * A) + j) := hfit.of_le (by omega)
  have fj1 : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', -⟩ := prefix_write_step (e := fun j' => colorCode m₁ A pC pI j')
    (m := z₁.mem) (m₀ := m₁) (d := f + 1 + (A + A * A) * (A + A * A)) (j := j)
    (fun i hi => by rw [hmem]; exact hdone i hi) (fun a ha => by rw [hmem]; exact hrest a ha) rfl
  unfold colBody
  wram_exec
  refine WP.of_execWithin hz₁ ?_
  rw [hcode] at hval
  wram_exec [p_u, p_cb, p_one, hval]
  refine ⟨?_, by wram_simp [p_u]⟩
  unfold ColInv
  exact ⟨by wram_simp [p_na], by wram_simp [p_pc], by wram_simp [p_pi], by wram_simp [p_n],
    by wram_simp [p_cb], by wram_simp [p_res], by wram_simp [p_one],
    fun i hi => by wram_simp; exact hc' i hi,
    fun a ha => by wram_simp; rw [hmem]; exact hrest a (by omega)⟩

/-- Row-major indices: `(i n + j) / n = i` and `(i n + j) % n = j` for `j < n`. -/
theorem rowMajor_div_mod' {i j k : ℕ} (hj : j < k) : (i * k + j) / k = i ∧ (i * k + j) % k = j :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩

/-- **The Gram graph.** For `A` points in `na`, color indices `cₐ_b = vals.idxOf (Γ a b)` at
`pc` (row-major, at most `2 A²`) and individualization colors `ι i ≤ A` at `pind`, all below the
frontier `f`, and `f + gsize A` fitting a word, the program writes the colored graph
`gramGraph vals Γ ι` at `f` (`ColoredGraphAt`), leaves `f` in `res` and advances the frontier to
`f + gsize A`, within `time A` instructions. Memory below `f`, `na`, `pc` and `pind` are
unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {A : ℕ} {vals : List ℚ} {Γ : Fin A → Fin A → ℚ}
    {ι : Fin A → ℕ} {f : ℕ} (hna : x.regs na = A) (hf : x.regs frontier = f)
    (hpc : x.regs pc + A * A ≤ f) (hpi : x.regs pind + A ≤ f)
    (hc : ∀ a b : Fin A, x.mem (x.regs pc + (a * A + b)) = vals.idxOf (Γ a b))
    (hi : ∀ i : Fin A, x.mem (x.regs pind + i) = ι i)
    (hcv : ∀ a b, vals.idxOf (Γ a b) ≤ 2 * (A * A)) (hiv : ∀ i, ι i ≤ A)
    (hfit : Fits w (f + gsize A)) :
    ∃ y, ExecWithin w program x y (time A) ∧ y.regs res = f ∧
      ColoredGraphAt y.mem f (gramGraph vals Γ ι) (y.regs frontier) ∧
      y.regs frontier = f + gsize A ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs na = A ∧ y.regs pc = x.regs pc ∧ y.regs pind = x.regs pind := by
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨pI, hpI⟩ : ∃ p, x.regs pind = p := ⟨_, rfl⟩
  rw [hpC] at hpc hc ⊢
  rw [hpI] at hpi hi ⊢
  have hgs : gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
  have h4 : 4 * (A * A) + 2 ≤ gsize A ∨ A = 0 := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · exact Or.inr h0
    · left
      have h4' : 4 ≤ (1 + A) * (1 + A) := by nlinarith
      have : 4 * (A * A) ≤ (A + A * A) * (A + A * A) := by
        calc 4 * (A * A) ≤ ((1 + A) * (1 + A)) * (A * A) := Nat.mul_le_mul_right _ h4'
          _ = (A + A * A) * (A + A * A) := by ring
      omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fA : Fits w (A * A) := hfit.of_le (by nlinarith)
  have fN : Fits w (A + A * A) := hfit.of_le (by omega)
  have fNN : Fits w ((A + A * A) * (A + A * A)) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ffNN : Fits w (f + 1 + (A + A * A) * (A + A * A)) := hfit.of_le (by omega)
  have ffg : Fits w (f + 1 + (A + A * A) * (A + A * A) + (A + A * A)) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hna, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀c : x₀.regs c = 0 := by subst hx₀; wram_simp
  have hI₀ : AdjInv x.mem A f pC pI (x₀.regs c) x₀ := by
    rw [hx₀c]
    subst hx₀
    unfold AdjInv
    refine ⟨by wram_simp [hna], by wram_simp [hpC], by wram_simp [hpI], by wram_simp [hna],
      by wram_simp [hna], by wram_simp [hf], by wram_simp [hf], by wram_simp, by wram_simp,
      fun j hj => absurd hj (Nat.not_lt_zero _), fun a _ => ?_⟩
    wram_simp [hf, hna]
    rfl
  obtain ⟨x₁, hrun₁, hI₁, -⟩ := ExecWithin.loop_count (index := c) (limit := nn)
    (N := (A + A * A) * (A + A * A)) (body := adjBody) (AdjInv x.mem A f pC pI)
    (fun y hy => hy.2.2.2.2.1) (adj_step hfit) (by omega) hI₀
  rw [hx₀c, Nat.sub_zero] at hrun₁
  refine WP.of_execWithin hrun₁ ?_
  obtain ⟨a_na, a_pc, a_pi, a_n, a_nn, a_base, a_res, a_one, a_zero, a_done, a_rest⟩ := hI₁
  wram_exec [a_base, a_nn]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂u : x₂.regs u = 0 := by subst hx₂; wram_simp
  have hm₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have hlow₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by
    rw [a_rest a (by omega), Function.update_of_ne (by omega)]
  have hJ₀ : ColInv x₁.mem A f pC pI (x₂.regs u) x₂ := by
    rw [hx₂u]
    subst hx₂
    unfold ColInv
    exact ⟨by wram_simp [a_na], by wram_simp [a_pc], by wram_simp [a_pi], by wram_simp [a_n],
      by wram_simp [a_base, a_nn], by wram_simp [a_res], by wram_simp [a_one],
      fun j hj => absurd hj (Nat.not_lt_zero _), fun a _ => rfl⟩
  have hcv' : ∀ e < A * A, x₁.mem (pC + e) ≤ 2 * (A * A) := by
    intro e he
    rw [hlow₁ _ (by omega)]
    have hApos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with h | h
      · subst h; simp at he
      · exact h
    obtain ⟨hd, hm⟩ := rowMajor_div_mod' (i := e / A) (Nat.mod_lt e hApos)
    have hea : e / A < A := Nat.div_lt_of_lt_mul he
    have heb : e % A < A := Nat.mod_lt e hApos
    have := hc ⟨e / A, hea⟩ ⟨e % A, heb⟩
    simp only at this
    rw [Nat.div_add_mod' e A] at this
    rw [this]
    exact hcv _ _
  have hiv' : ∀ i < A, x₁.mem (pI + i) ≤ A := by
    intro i hi'
    rw [hlow₁ _ (by omega)]
    have := hi ⟨i, hi'⟩
    simp only at this
    rw [this]
    exact hiv _
  have h4' : ∀ k, k < A + A * A → 4 * (A * A) + 2 ≤ gsize A := fun k hk => by
    rcases h4 with h | h
    · exact h
    · subst h; simp at hk
  obtain ⟨x₃, hrun₂, hJ₁, -⟩ := ExecWithin.loop_count (index := u) (limit := n)
    (N := A + A * A) (body := colBody) (ColInv x₁.mem A f pC pI)
    (fun y hy => hy.2.2.2.1)
    (fun y hy hlt => col_step hpc hpi hcv' hiv' hfit (h4' _ hlt) y hy hlt) (by omega) hJ₀
  rw [hx₂u, Nat.sub_zero] at hrun₂
  refine WP.of_execWithin hrun₂ ?_
  obtain ⟨b_na, b_pc, b_pi, b_n, b_cb, b_res, -, b_done, b_rest⟩ := hJ₁
  wram_exec [b_cb, b_n]
  have hm₃ : ∀ a < f + 1 + (A + A * A) * (A + A * A), x₃.mem a = x₁.mem a :=
    fun a ha => b_rest a (by omega)
  refine ⟨by wram_simp [b_res], ⟨by wram_simp; exact le_rfl, ?_, fun u' v' => ?_, fun u' => ?_⟩,
    by wram_simp; omega, fun a ha => ?_, by wram_simp [b_na], by wram_simp [b_pc],
    by wram_simp [b_pi]⟩
  · show x₃.mem f = A + A * A
    rw [hm₃ f (by omega), a_rest f (by omega), Function.update_self]
  · obtain ⟨u', hu'⟩ := u'
    obtain ⟨v', hv'⟩ := v'
    have hu'' : u' < A + A * A := hu'
    have hv'' : v' < A + A * A := hv'
    have hidx : u' * (A + A * A) + v' < (A + A * A) * (A + A * A) := by
      have : u' * (A + A * A) + v' < (u' + 1) * (A + A * A) := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hu'')
    show x₃.mem (f + 1 + (u' * (A + A * A) + v')) = _
    rw [hm₃ _ (by omega), a_done _ hidx]
    obtain ⟨hd, hm⟩ := rowMajor_div_mod' (i := u') hv''
    rw [hd, hm]
    exact (GramShell.gramAdj_toNat A ⟨u', hu'⟩ ⟨v', hv'⟩).symm
  · obtain ⟨u', hu'⟩ := u'
    have hu'' : u' < A + A * A := hu'
    show x₃.mem (f + 1 + (A + A * A) * (A + A * A) + u') =
      gramColor vals Γ ι (gramVertexEquiv A ⟨u', hu'⟩)
    rw [b_done u' hu'']
    unfold colorCode
    by_cases huA : u' < A
    · rw [ite_eq_left huA, GramShell.gramColor_of_lt vals Γ ι hu' huA, hlow₁ _ (by omega)]
      have := hi ⟨u', huA⟩
      simp only at this
      rw [this]
    · rw [ite_eq_right huA, hlow₁ _ (by omega)]
      obtain ⟨a, b, ha, hb, hcol⟩ := GramShell.gramColor_of_ge vals Γ ι hu' (by omega)
      rw [hcol]
      have := hc a b
      rw [ha, hb, Nat.div_add_mod' (u' - A) A] at this
      rw [this]
  · show x₃.mem a = x.mem a
    rw [hm₃ a (by omega), hlow₁ a ha]

end GramGraphW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace GramShell

open Algorithm

/-! ### Level F: the value list -/

/-- The entries of `Γ`, then those of `Γ'`, row-major: the list that `gramVals` deduplicates. -/
def entryList {A A' : ℕ} (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ) : List ℚ :=
  (gramPairs A).map (fun p => Γ p.1 p.2) ++ (gramPairs A').map (fun p => Γ' p.1 p.2)

variable {A A' : ℕ} (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ)

theorem length_entryList : (entryList Γ Γ').length = A * A + A' * A' := by
  simp [entryList, length_gramPairs]

theorem gramVals_eq_entryList : gramVals Γ Γ' = (entryList Γ Γ').dedup := gramVals_eq Γ Γ'

/-- The entries of `Γ` come first. -/
theorem entryList_getD_left (a b : Fin A) :
    (entryList Γ Γ').getD (a * A + b) 0 = Γ a b := by
  have hab : (a : ℕ) * A + b < A * A := by
    have ha := a.2
    have hb := b.2
    have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
  have hl : (a : ℕ) * A + b < (gramPairs A).length := by rw [length_gramPairs]; exact hab
  rw [entryList, List.getD_eq_getElem _ _ (by simp [length_gramPairs]; omega),
    List.getElem_append_left (by simpa using hl), List.getElem_map, getElem_gramPairs]
  obtain ⟨hd, hm⟩ := GramGraphW.rowMajor_div_mod' (i := (a : ℕ)) b.2
  congr 1
  · exact Fin.ext hd
  · exact Fin.ext hm

/-- The entries of `Γ'` come after the `A²` entries of `Γ`. -/
theorem entryList_getD_right (a b : Fin A') :
    (entryList Γ Γ').getD (A * A + (a * A' + b)) 0 = Γ' a b := by
  have hab : (a : ℕ) * A' + b < A' * A' := by
    have ha := a.2
    have hb := b.2
    have : (a : ℕ) * A' + b < (a + 1) * A' := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
  have hl : (a : ℕ) * A' + b < (gramPairs A').length := by rw [length_gramPairs]; exact hab
  rw [entryList, List.getD_eq_getElem _ _ (by simp [length_gramPairs]; omega),
    List.getElem_append_right (by simp [length_gramPairs])]
  simp only [List.length_map, length_gramPairs, Nat.add_sub_cancel_left, List.getElem_map]
  rw [getElem_gramPairs]
  obtain ⟨hd, hm⟩ := GramGraphW.rowMajor_div_mod' (i := (a : ℕ)) b.2
  congr 1
  · exact Fin.ext hd
  · exact Fin.ext hm

/-- One step of the deduplication from the right. -/
theorem dedup_drop_step (l : List ℚ) {k : ℕ} (hk : k < l.length) :
    (l.drop k).dedup = if l.getD k 0 ∈ (l.drop (k + 1)).dedup then (l.drop (k + 1)).dedup
      else l.getD k 0 :: (l.drop (k + 1)).dedup := by
  rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem _ _ hk]
  by_cases h : l[k] ∈ (l.drop (k + 1)).dedup
  · rw [ite_eq_left h, List.dedup_cons_of_mem (List.mem_dedup.1 h)]
  · rw [ite_eq_right h, List.dedup_cons_of_notMem (fun h' => h (List.mem_dedup.2 h'))]

/-- Membership in a longer prefix. -/
theorem mem_take_succ_iff {α : Type*} (l : List α) (a : α) {i : ℕ} (hi : i < l.length) :
    a ∈ l.take (i + 1) ↔ a ∈ l.take i ∨ l.getD i a = a := by
  rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem _ _ hi]
  simp [eq_comm]

end GramShell

/-! ### The color indices -/

namespace GramColorsW

open Algorithm

/-- The first rational of `RatEqW` (bank register `RatEqW.pa`). -/
abbrev qPa : Fin 52 := 18
/-- The second rational of `RatEqW` (bank register `RatEqW.pb`). -/
abbrev qPb : Fin 52 := 19
/-- The answer of `RatEqW` (bank register `RatEqW.flag`). -/
abbrev qFlag : Fin 52 := 20
/-- The address of `Γ` (`MatAt`, preserved). -/
abbrev pg : Fin 52 := 24
/-- The address of `Γ'` (`MatAt`, preserved). -/
abbrev pg2 : Fin 52 := 25
/-- The frontier. -/
abbrev frontier : Fin 52 := 26
/-- The result: the address of the color indices of `Γ`. -/
abbrev res : Fin 52 := 27
/-- The result: the address of the color indices of `Γ'`. -/
abbrev res2 : Fin 52 := 28
/-- `A`. -/
abbrev na : Fin 52 := 29
/-- `A'`. -/
abbrev nb : Fin 52 := 30
/-- `A²`. -/
abbrev nsa : Fin 52 := 31
/-- `A'²`. -/
abbrev nsb : Fin 52 := 32
/-- `N = A² + A'²`. -/
abbrev nN : Fin 52 := 33
/-- The address of the pointer list `L` of the entries. -/
abbrev Lp : Fin 52 := 34
/-- The address `f + 2N` of the color indices; the deduplicated list ends there. -/
abbrev Cp : Fin 52 := 35
/-- The length of the deduplicated list so far. -/
abbrev dl : Fin 52 := 36
/-- The number of entries deduplicated. -/
abbrev cnt : Fin 52 := 37
/-- The entry whose index is computed. -/
abbrev k : Fin 52 := 38
/-- The pointer to the current entry. -/
abbrev v : Fin 52 := 39
/-- Membership flag. -/
abbrev mem : Fin 52 := 40
/-- Scan index. -/
abbrev i : Fin 52 := 41
/-- Scratch. -/
abbrev s : Fin 52 := 42
/-- Scratch. -/
abbrev t : Fin 52 := 43
/-- Constant one. -/
abbrev one : Fin 52 := 44
/-- Constant zero. -/
abbrev zero : Fin 52 := 45
/-- Constant two. -/
abbrev two : Fin 52 := 46
/-- The index found. -/
abbrev idx : Fin 52 := 47
/-- Found flag. -/
abbrev fnd : Fin 52 := 48
/-- Scratch. -/
abbrev u : Fin 52 := 49
/-- The destination of a copy. -/
abbrev rdst : Fin 52 := 50
/-- The length of a copy. -/
abbrev lim : Fin 52 := 51

/-- Copy one word. -/
def copyBody : Code .standard 52 := ram[ t ← s + i; t ← *t; u ← rdst + i; *u ← t; i ← i + one ]

/-- Compare the entry `v` with the `i`-th element of the deduplicated list (at `s + i`). -/
def memBody : Code .standard 52 := ram[
  t ← s + i; t ← *t; qPa ← t; qPb ← v;
  ⟪RatEqW.program.rename (natBank (by norm_num))⟫;
  t ← qFlag; if t = one then [ mem ← one ] else [ t ← t ]; i ← i + one ]

/-- Deduplication step: the entry `L[N - 1 - cnt]` is prepended unless it occurs already. -/
def dedupBody : Code .standard 52 := ram[
  t ← nN - cnt; t ← t - one; t ← Lp + t; v ← *t;
  mem ← #0; s ← Cp - dl; i ← #0;
  while i < dl do [ ⟪memBody⟫ ];
  if mem = zero then [ s ← s - one; *s ← v; dl ← dl + one ] else [ t ← t ];
  cnt ← cnt + one ]

/-- Index scan: the first position of the deduplicated list holding the entry `v`. -/
def scanBody : Code .standard 52 := ram[
  if fnd = zero then [
    t ← s + i; t ← *t; qPa ← t; qPb ← v;
    ⟪RatEqW.program.rename (natBank (by norm_num))⟫;
    t ← qFlag;
    if t = one then [ fnd ← one; idx ← i ] else [ t ← t ]
  ] else [ t ← t ];
  i ← i + one ]

/-- The color index of the entry `k`. -/
def idxBody : Code .standard 52 := ram[
  t ← Lp + k; v ← *t;
  fnd ← #0; idx ← dl; s ← Cp - dl; i ← #0;
  while i < dl do [ ⟪scanBody⟫ ];
  t ← Cp + k; *t ← idx;
  k ← k + one ]

/-- **The color indices** of the entries of `Γ` and `Γ'`: the pointer list `L` of the `N` entries,
its deduplication `gramVals Γ Γ'` from the right (as `List.dedup`), and for each entry its first
position in it (as `List.idxOf`). -/
def program : Code .standard 52 := ram[
  one ← #1; zero ← #0; two ← #2;
  na ← *pg; nb ← *pg2; nsa ← na * na; nsb ← nb * nb; nN ← nsa + nsb;
  Lp ← frontier; Cp ← Lp + nN; Cp ← Cp + nN;
  s ← pg + two; rdst ← Lp; lim ← nsa; i ← #0;
  while i < lim do [ ⟪copyBody⟫ ];
  s ← pg2 + two; rdst ← Lp + nsa; lim ← nsb; i ← #0;
  while i < lim do [ ⟪copyBody⟫ ];
  dl ← #0; cnt ← #0;
  while cnt < nN do [ ⟪dedupBody⟫ ];
  k ← #0;
  while k < nN do [ ⟪idxBody⟫ ];
  res ← Cp; res2 ← Cp + nsa; frontier ← Cp + nN ]

/-- The cost of one equality test on entries of at most `ℓ` digits. -/
def eqTime (ℓ : ℕ) : ℕ := RatEqW.time ℓ ℓ

/-- The instruction bound, for `A` and `A'` points and entries of at most `ℓ` digits: the two
copies, the deduplication and the index loop (each over at most `N = A² + A'²` entries, with at
most `N` equality tests per entry), and the glue. -/
def time (A A' ℓ : ℕ) : ℕ :=
  A * A * (5 + 2) + 2 + A' * A' * (5 + 2) + 2 +
    (A * A + A' * A') * ((A * A + A' * A') * (eqTime ℓ + 11) + 15 + 2) + 2 +
    (A * A + A' * A') * ((A * A + A' * A') * (eqTime ℓ + 12) + 11 + 2) + 2 + 30

/-- The cells allocated: the pointer list, the deduplication buffer and the indices. -/
def alloc (A A' : ℕ) : ℕ := 3 * (A * A + A' * A')

/-! #### The copy loop -/

/-- The invariant of the copy loop. -/
def CopyInv (m₀ : ℕ → ℕ) (S Dd K : ℕ) (j : ℕ) (y : Data 52) : Prop :=
  y.regs s = S ∧ y.regs rdst = Dd ∧ y.regs lim = K ∧ y.regs one = 1 ∧
    (∀ i' < j, y.mem (Dd + i') = m₀ (S + i')) ∧
    ∀ a, ¬(Dd ≤ a ∧ a < Dd + j) → y.mem a = m₀ a

theorem copy_step {w S Dd K : ℕ} {m₀ : ℕ → ℕ} (hdisj : S + K ≤ Dd) (hfit : Fits w (Dd + K))
    (y : Data 52) (hy : CopyInv m₀ S Dd K (y.regs i) y) (hlt : y.regs i < K) :
    ∃ z, ExecWithin w copyBody y z 5 ∧ CopyInv m₀ S Dd K (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨g_s, g_d, g_l, g_one, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hread : y.mem (S + j) = m₀ (S + j) := hrest _ (by omega)
  have f₁ : Fits w (S + j) := hfit.of_le (by omega)
  have f₂ : Fits w (Dd + j) := hfit.of_le (by omega)
  have f₃ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', -⟩ := prefix_write_step (e := fun i' => m₀ (S + i')) (m := y.mem) (m₀ := m₀)
    (d := Dd) (j := j) hdone hrest rfl
  unfold copyBody
  wram_exec [hj, g_s, g_d, g_one, hread]
  refine ⟨?_, by wram_simp⟩
  unfold CopyInv
  exact ⟨by wram_simp [g_s], by wram_simp [g_d], by wram_simp [g_l], by wram_simp [g_one],
    fun i' hi' => by wram_simp; exact hc' i' hi',
    fun a ha => by wram_simp; exact hrest a (by omega)⟩

end GramColorsW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace GramColorsW

open Algorithm

/-! #### The membership scan -/

/-- The invariant of the membership scan of the entry `a` (pointer `V`) in the deduplicated list
`D` (pointers at `S`, `S + 1`, …), memory `m` fixed. -/
def MemInv (D : List ℚ) (a : ℚ) (m : ℕ → ℕ) (S V dlv : ℕ) (j : ℕ) (y : Data 52) : Prop :=
  y.regs s = S ∧ y.regs v = V ∧ y.regs dl = dlv ∧ y.regs one = 1 ∧ y.mem = m ∧
    y.regs mem = if a ∈ D.take j then 1 else 0

theorem mem_step {w f ℓ : ℕ} (hw : 2 ≤ w) {x : Data 52} {D : List ℚ} {a : ℚ} {m : ℕ → ℕ}
    {S V dlv : ℕ} (hD : D.length = dlv) (hm : ∀ a' < f, m a' = x.mem a')
    (hDc : ∀ t < dlv, RatAt w x.mem (m (S + t)) (D.getD t 0) f)
    (hV : RatAt w x.mem V a f) (hDℓ : ∀ q ∈ D, ratDigits w q ≤ ℓ) (haℓ : ratDigits w a ≤ ℓ)
    (hfit : Fits w (S + dlv)) (hff : Fits w f)
    (y : Data 52) (hy : MemInv D a m S V dlv (y.regs i) y) (hlt : y.regs i < dlv) :
    ∃ z, ExecWithin w memBody y z (eqTime ℓ + 9) ∧ MemInv D a m S V dlv (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨g_s, g_v, g_dl, g_one, g_m, g_mem⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at g_mem hlt ⊢
  have f₁ : Fits w (S + j) := hfit.of_le (by omega)
  have f₂ : Fits w (j + 1) := hfit.of_le (by omega)
  have hP := hDc j hlt
  have hjD : j < D.length := by omega
  have hqℓ : ratDigits w (D.getD j 0) ≤ ℓ :=
    hDℓ _ (by rw [List.getD_eq_getElem _ _ hjD]; exact List.getElem_mem hjD)
  unfold memBody
  wram_exec [hj, g_s, g_v, g_m]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs qPa = m (S + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs qPb = V := by subst hx₁; wram_simp [g_v]
  have em : x₁.mem = m := by subst hx₁; wram_simp [g_m]
  wram_call (RatEqW.exec hw (x₁.comap (natBank (k := 24) (n := 52) (by norm_num)))
    (q₁ := D.getD j 0) (q₂ := a) (f := f)
    (by show RatAt w x₁.mem (x₁.regs qPa) _ f; rw [e₁, em]; exact hP.mono_mem hm)
    (by show RatAt w x₁.mem (x₁.regs qPb) _ f; rw [e₂, em]; exact hV.mono_mem hm) hff)
    renamed (natBank_injective _) with z₁ ⟨⟨hflag, hmem₁, -, -⟩, hout₁⟩
  have hflag' : z₁.regs qFlag = if D.getD j 0 = a then 1 else 0 := hflag
  have k_s : z₁.regs s = S := by
    rw [hout₁ s (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_s]
  have k_v : z₁.regs v = V := by
    rw [hout₁ v (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_v]
  have k_dl : z₁.regs dl = dlv := by
    rw [hout₁ dl (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_dl]
  have k_one : z₁.regs one = 1 := by
    rw [hout₁ one (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_one]
  have k_i : z₁.regs i = j := by
    rw [hout₁ i (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hj]
  have k_mem : z₁.regs mem = if a ∈ D.take j then 1 else 0 := by
    rw [hout₁ mem (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_mem]
  have k_m : z₁.mem = m := by rw [hmem₁, em]
  have hiff := GramShell.mem_take_succ_iff D a hjD
  rw [List.getD_eq_getElem _ _ hjD] at hiff
  have hgd : D.getD j 0 = D[j] := List.getD_eq_getElem _ _ hjD
  by_cases hq : D.getD j 0 = a
  · rw [ite_eq_left hq] at hflag'
    wram_exec [hflag', k_one, k_i]
    refine ⟨by unfold eqTime RatEqW.time at *; omega, ?_, by wram_simp [k_i]⟩
    unfold MemInv
    refine ⟨by wram_simp [k_s], by wram_simp [k_v], by wram_simp [k_dl], by wram_simp [k_one],
      by wram_simp [k_m], ?_⟩
    wram_simp
    rw [ite_eq_left (hiff.2 (Or.inr (hgd ▸ hq)))]
  · rw [ite_eq_right hq] at hflag'
    wram_exec [hflag', k_one, k_i]
    refine ⟨by unfold eqTime RatEqW.time at *; omega, ?_, by wram_simp [k_i]⟩
    unfold MemInv
    refine ⟨by wram_simp [k_s], by wram_simp [k_v], by wram_simp [k_dl], by wram_simp [k_one],
      by wram_simp [k_m], ?_⟩
    wram_simp [k_mem]
    have : a ∈ D.take (j + 1) ↔ a ∈ D.take j := by
      rw [hiff]; constructor
      · rintro (h | h)
        · exact h
        · exact absurd (hgd ▸ h) hq
      · exact Or.inl
    by_cases hin : a ∈ D.take j
    · rw [ite_eq_left hin, ite_eq_left (this.2 hin)]
    · rw [ite_eq_right hin, ite_eq_right (fun h => hin (this.1 h))]

/-! #### The deduplication step -/

/-- The invariant of the deduplication loop after `c` entries, taken from the right: the list
`dedup (drop (N - c) L)` at the top of the buffer below `f + 2N`, as pointers. -/
def DedupInv (w : ℕ) (x : Data 52) (Lv : List ℚ) (m₁ : ℕ → ℕ) (f N : ℕ) (c : ℕ)
    (y : Data 52) : Prop :=
  y.regs nN = N ∧ y.regs Lp = f ∧ y.regs Cp = f + 2 * N ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs dl = ((Lv.drop (N - c)).dedup).length ∧
    (∀ t < ((Lv.drop (N - c)).dedup).length,
      RatAt w x.mem (y.mem (f + 2 * N - ((Lv.drop (N - c)).dedup).length + t))
        (((Lv.drop (N - c)).dedup).getD t 0) f) ∧
    ∀ a, ¬(f + N ≤ a ∧ a < f + 2 * N) → y.mem a = m₁ a

theorem dedup_step {w f N ℓ : ℕ} (hw : 2 ≤ w) {x : Data 52} {Lv : List ℚ} {m₁ : ℕ → ℕ}
    (hLv : Lv.length = N) (hm₁ : ∀ a < f, m₁ a = x.mem a)
    (hL : ∀ e < N, RatAt w x.mem (m₁ (f + e)) (Lv.getD e 0) f)
    (hℓ : ∀ q ∈ Lv, ratDigits w q ≤ ℓ) (hfit : Fits w (f + 3 * N))
    (y : Data 52) (hy : DedupInv w x Lv m₁ f N (y.regs cnt) y) (hlt : y.regs cnt < N) :
    ∃ z, ExecWithin w dedupBody y z (N * (eqTime ℓ + 11) + 15) ∧
      DedupInv w x Lv m₁ f N (y.regs cnt + 1) z ∧ z.regs cnt = y.regs cnt + 1 := by
  obtain ⟨g_nN, g_Lp, g_Cp, g_one, g_zero, g_dl, hDc, hfr⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs cnt = c := ⟨_, rfl⟩
  rw [hc] at g_dl hDc hlt ⊢
  obtain ⟨kk, hkk⟩ : ∃ kk, N - c - 1 = kk := ⟨_, rfl⟩
  have hkkN : kk < N := by omega
  have hstep : (Lv.drop (N - (c + 1))).dedup =
      if Lv.getD kk 0 ∈ (Lv.drop (N - c)).dedup then (Lv.drop (N - c)).dedup
      else Lv.getD kk 0 :: (Lv.drop (N - c)).dedup := by
    have h1 : N - (c + 1) = kk := by omega
    have h2 : kk + 1 = N - c := by omega
    rw [h1, GramShell.dedup_drop_step Lv (by omega : kk < Lv.length), h2]
  generalize hD : (Lv.drop (N - c)).dedup = D at g_dl hDc hstep
  obtain ⟨dlv, hdlv⟩ : ∃ d, D.length = d := ⟨_, rfl⟩
  rw [hdlv] at g_dl hDc
  have hdlc : dlv ≤ c := by
    rw [← hdlv, ← hD]
    exact (List.dedup_sublist _).length_le.trans (by simp [hLv]; omega)
  have hff : Fits w f := hfit.of_le (by omega)
  have hV : RatAt w x.mem (y.mem (f + kk)) (Lv.getD kk 0) f := by
    rw [hfr _ (by omega)]; exact hL kk hkkN
  have hDℓ : ∀ q ∈ D, ratDigits w q ≤ ℓ := fun q hq =>
    hℓ q (List.mem_of_mem_drop (List.mem_dedup.1 (hD ▸ hq)))
  have haℓ : ratDigits w (Lv.getD kk 0) ≤ ℓ :=
    hℓ _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have hlow : ∀ a < f, y.mem a = x.mem a := fun a ha => (hfr a (by omega)).trans (hm₁ a ha)
  have f₁ : Fits w (N - c) := hfit.of_le (by omega)
  have f₂ : Fits w kk := hfit.of_le (by omega)
  have f₃ : Fits w (f + kk) := hfit.of_le (by omega)
  have f₄ : Fits w (f + 2 * N - dlv) := hfit.of_le (by omega)
  have f₄' : Fits w (f + 2 * N - dlv - 1) := hfit.of_le (by omega)
  have f₅ : Fits w (c + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (dlv + 1) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold dedupBody
  wram_exec [g_nN, hc, g_one, g_Lp, g_Cp, g_dl, hkk]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁i : x₁.regs i = 0 := by subst hx₁; wram_simp
  have hMI : MemInv D (Lv.getD kk 0) y.mem (f + 2 * N - dlv) (y.mem (f + kk)) dlv
      (x₁.regs i) x₁ := by
    rw [hx₁i]
    subst hx₁
    unfold MemInv
    refine ⟨by wram_simp, by wram_simp, by wram_simp [g_dl], by wram_simp [g_one], rfl, ?_⟩
    wram_simp
    simp
  obtain ⟨x₂, hrun, hMI₂, -⟩ := ExecWithin.loop_count (index := i) (limit := dl) (N := dlv)
    (body := memBody)
    (MemInv D (Lv.getD kk 0) y.mem (f + 2 * N - dlv) (y.mem (f + kk)) dlv)
    (fun y hy => hy.2.2.1)
    (mem_step hw hdlv hlow hDc hV hDℓ haℓ (hfit.of_le (by omega)) hff) (by omega) hMI
  rw [hx₁i, Nat.sub_zero] at hrun
  obtain ⟨k_s, k_v, k_dl, k_one, k_m, k_mem⟩ := hMI₂
  rw [List.take_of_length_le (by omega)] at k_mem
  have k_cnt : x₂.regs cnt = c := by rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [hc]
  have k_nN : x₂.regs nN = N := by rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [g_nN]
  have k_Lp : x₂.regs Lp = f := by rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [g_Lp]
  have k_Cp : x₂.regs Cp = f + 2 * N := by
    rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [g_Cp]
  have k_zero : x₂.regs zero = 0 := by
    rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [g_zero]
  have htime : dlv * (eqTime ℓ + 9 + 2) ≤ N * (eqTime ℓ + 11) :=
    Nat.mul_le_mul_right _ (by omega)
  refine WP.of_execWithin hrun ?_
  by_cases hin : Lv.getD kk 0 ∈ D
  · rw [ite_eq_left hin] at k_mem hstep
    wram_exec [k_mem, k_zero, k_cnt, k_one]
    refine ⟨?_, by wram_simp⟩
    unfold DedupInv
    rw [hstep]
    refine ⟨by wram_simp [k_nN], by wram_simp [k_Lp], by wram_simp [k_Cp], by wram_simp [k_one],
      by wram_simp [k_zero], by wram_simp [k_dl, hdlv], fun t ht => ?_, fun a ha => ?_⟩
    · wram_simp [k_m]
      rw [hdlv]
      exact hDc t (by omega)
    · wram_simp [k_m]
      exact hfr a ha
  · rw [ite_eq_right hin] at k_mem hstep
    wram_exec [k_mem, k_zero, k_cnt, k_one, k_s, k_v, k_dl]
    refine ⟨?_, by wram_simp⟩
    unfold DedupInv
    rw [hstep]
    refine ⟨by wram_simp [k_nN], by wram_simp [k_Lp], by wram_simp [k_Cp], by wram_simp [k_one],
      by wram_simp [k_zero], by wram_simp; simp [hdlv], fun t ht => ?_, fun a ha => ?_⟩
    · simp only [List.length_cons, hdlv] at ht ⊢
      rcases t with _ | t
      · wram_simp
        simpa using hV
      · wram_simp [k_m]
        have : f + 2 * N - (dlv + 1) + (t + 1) = f + 2 * N - dlv + t := by omega
        rw [this]
        simpa using hDc t (by omega)
    · wram_simp [k_m]
      exact hfr a ha

/-! #### The index scan -/

/-- The invariant of the index scan of the entry `a` (pointer `V`) in `vals` (pointers at `S`,
`S + 1`, …), memory `m` fixed: the first position of `a` among the first `j`, or none yet. -/
def ScanInv (vals : List ℚ) (a : ℚ) (m : ℕ → ℕ) (S V dlv : ℕ) (j : ℕ) (y : Data 52) : Prop :=
  y.regs s = S ∧ y.regs v = V ∧ y.regs dl = dlv ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.mem = m ∧
    (if a ∈ vals.take j then y.regs fnd = 1 ∧ y.regs idx = vals.idxOf a
      else y.regs fnd = 0 ∧ y.regs idx = dlv)

theorem scan_step {w f ℓ : ℕ} (hw : 2 ≤ w) {x : Data 52} {vals : List ℚ} {a : ℚ} {m : ℕ → ℕ}
    {S V dlv : ℕ} (hD : vals.length = dlv) (hm : ∀ a' < f, m a' = x.mem a')
    (hDc : ∀ t < dlv, RatAt w x.mem (m (S + t)) (vals.getD t 0) f)
    (hV : RatAt w x.mem V a f) (hDℓ : ∀ q ∈ vals, ratDigits w q ≤ ℓ) (haℓ : ratDigits w a ≤ ℓ)
    (hfit : Fits w (S + dlv)) (hff : Fits w f)
    (y : Data 52) (hy : ScanInv vals a m S V dlv (y.regs i) y) (hlt : y.regs i < dlv) :
    ∃ z, ExecWithin w scanBody y z (eqTime ℓ + 10) ∧ ScanInv vals a m S V dlv (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨g_s, g_v, g_dl, g_one, g_zero, g_m, g_st⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at g_st hlt ⊢
  have f₁ : Fits w (S + j) := hfit.of_le (by omega)
  have f₂ : Fits w (j + 1) := hfit.of_le (by omega)
  have hjD : j < vals.length := by omega
  have hiff := GramShell.mem_take_succ_iff vals a hjD
  rw [List.getD_eq_getElem _ _ hjD] at hiff
  have hgd : vals.getD j 0 = vals[j] := List.getD_eq_getElem _ _ hjD
  by_cases hin : a ∈ vals.take j
  · rw [ite_eq_left hin] at g_st
    obtain ⟨g_fnd, g_idx⟩ := g_st
    unfold scanBody
    wram_exec [g_fnd, g_zero, hj, g_one]
    refine ⟨?_, by wram_simp⟩
    unfold ScanInv
    refine ⟨by wram_simp [g_s], by wram_simp [g_v], by wram_simp [g_dl], by wram_simp [g_one],
      by wram_simp [g_zero], by wram_simp [g_m], ?_⟩
    rw [ite_eq_left (hiff.2 (Or.inl hin))]
    exact ⟨by wram_simp [g_fnd], by wram_simp [g_idx]⟩
  · rw [ite_eq_right hin] at g_st
    obtain ⟨g_fnd, g_idx⟩ := g_st
    have hP := hDc j hlt
    have hqℓ : ratDigits w (vals.getD j 0) ≤ ℓ :=
      hDℓ _ (by rw [hgd]; exact List.getElem_mem hjD)
    unfold scanBody
    wram_exec [g_fnd, g_zero, hj, g_s, g_v, g_m]
    refine WP.name fun x₁ hx₁ => ?_
    have e₁ : x₁.regs qPa = m (S + j) := by subst hx₁; wram_simp
    have e₂ : x₁.regs qPb = V := by subst hx₁; wram_simp [g_v]
    have em : x₁.mem = m := by subst hx₁; wram_simp [g_m]
    wram_call (RatEqW.exec hw (x₁.comap (natBank (k := 24) (n := 52) (by norm_num)))
      (q₁ := vals.getD j 0) (q₂ := a) (f := f)
      (by show RatAt w x₁.mem (x₁.regs qPa) _ f; rw [e₁, em]; exact hP.mono_mem hm)
      (by show RatAt w x₁.mem (x₁.regs qPb) _ f; rw [e₂, em]; exact hV.mono_mem hm) hff)
      renamed (natBank_injective _) with z₁ ⟨⟨hflag, hmem₁, -, -⟩, hout₁⟩
    have hflag' : z₁.regs qFlag = if vals.getD j 0 = a then 1 else 0 := hflag
    have k_s : z₁.regs s = S := by
      rw [hout₁ s (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_s]
    have k_v : z₁.regs v = V := by
      rw [hout₁ v (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_v]
    have k_dl : z₁.regs dl = dlv := by
      rw [hout₁ dl (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_dl]
    have k_one : z₁.regs one = 1 := by
      rw [hout₁ one (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_one]
    have k_zero : z₁.regs zero = 0 := by
      rw [hout₁ zero (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_zero]
    have k_i : z₁.regs i = j := by
      rw [hout₁ i (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hj]
    have k_fnd : z₁.regs fnd = 0 := by
      rw [hout₁ fnd (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_fnd]
    have k_idx : z₁.regs idx = dlv := by
      rw [hout₁ idx (natBank_ne _ (by decide))]; subst hx₁; wram_simp [g_idx]
    have k_m : z₁.mem = m := by rw [hmem₁, em]
    by_cases hq : vals.getD j 0 = a
    · rw [ite_eq_left hq] at hflag'
      wram_exec [hflag', k_one, k_i]
      refine ⟨by unfold eqTime RatEqW.time at *; omega, ?_, by wram_simp [k_i]⟩
      unfold ScanInv
      refine ⟨by wram_simp [k_s], by wram_simp [k_v], by wram_simp [k_dl], by wram_simp [k_one],
        by wram_simp [k_zero], by wram_simp [k_m], ?_⟩
      rw [ite_eq_left (hiff.2 (Or.inr (hgd ▸ hq)))]
      refine ⟨by wram_simp, ?_⟩
      wram_simp
      exact (GramShell.idxOf_eq_of_not_mem_take hjD (hgd ▸ hq) hin).symm
    · rw [ite_eq_right hq] at hflag'
      wram_exec [hflag', k_one, k_i]
      refine ⟨by unfold eqTime RatEqW.time at *; omega, ?_, by wram_simp [k_i]⟩
      unfold ScanInv
      refine ⟨by wram_simp [k_s], by wram_simp [k_v], by wram_simp [k_dl], by wram_simp [k_one],
        by wram_simp [k_zero], by wram_simp [k_m], ?_⟩
      have hnot : a ∉ vals.take (j + 1) := by
        rw [hiff]; rintro (h | h)
        · exact hin h
        · exact hq (hgd ▸ h)
      rw [ite_eq_right hnot]
      exact ⟨by wram_simp [k_fnd], by wram_simp [k_idx]⟩

/-! #### The index step -/

/-- The invariant of the index loop after `kk` entries: their indices at `f + 2N`. -/
def IdxInv (vals Lv : List ℚ) (m₂ : ℕ → ℕ) (f N dlv : ℕ) (kk : ℕ) (y : Data 52) : Prop :=
  y.regs nN = N ∧ y.regs Lp = f ∧ y.regs Cp = f + 2 * N ∧ y.regs dl = dlv ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧
    (∀ k' < kk, y.mem (f + 2 * N + k') = vals.idxOf (Lv.getD k' 0)) ∧
    ∀ a, ¬(f + 2 * N ≤ a ∧ a < f + 2 * N + kk) → y.mem a = m₂ a

theorem idx_step {w f N ℓ dlv : ℕ} (hw : 2 ≤ w) {x : Data 52} {Lv vals : List ℚ}
    {m₂ : ℕ → ℕ} (hD : vals.length = dlv) (hdN : dlv ≤ N) (hm₂ : ∀ a < f, m₂ a = x.mem a)
    (hL : ∀ e < N, RatAt w x.mem (m₂ (f + e)) (Lv.getD e 0) f)
    (hDc : ∀ t < dlv, RatAt w x.mem (m₂ (f + 2 * N - dlv + t)) (vals.getD t 0) f)
    (hℓ : ∀ q ∈ Lv, ratDigits w q ≤ ℓ) (hvℓ : ∀ q ∈ vals, ratDigits w q ≤ ℓ)
    (hLv : Lv.length = N) (hfit : Fits w (f + 3 * N))
    (y : Data 52) (hy : IdxInv vals Lv m₂ f N dlv (y.regs k) y) (hlt : y.regs k < N) :
    ∃ z, ExecWithin w idxBody y z (N * (eqTime ℓ + 12) + 11) ∧
      IdxInv vals Lv m₂ f N dlv (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨g_nN, g_Lp, g_Cp, g_dl, g_one, g_zero, hdone, hrest⟩ := hy
  obtain ⟨kk, hkk⟩ : ∃ kk, y.regs k = kk := ⟨_, rfl⟩
  rw [hkk] at hdone hrest hlt ⊢
  have hff : Fits w f := hfit.of_le (by omega)
  have hlow : ∀ a < f, y.mem a = x.mem a := fun a ha => (hrest a (by omega)).trans (hm₂ a ha)
  have hV : RatAt w x.mem (y.mem (f + kk)) (Lv.getD kk 0) f := by
    rw [hrest _ (by omega)]; exact hL kk hlt
  have hDc' : ∀ t < dlv, RatAt w x.mem (y.mem (f + 2 * N - dlv + t)) (vals.getD t 0) f :=
    fun t ht => by rw [hrest _ (by omega)]; exact hDc t ht
  have haℓ : ratDigits w (Lv.getD kk 0) ≤ ℓ :=
    hℓ _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have f₁ : Fits w (f + kk) := hfit.of_le (by omega)
  have f₂ : Fits w (f + 2 * N - dlv) := hfit.of_le (by omega)
  have f₃ : Fits w (f + 2 * N + kk) := hfit.of_le (by omega)
  have f₄ : Fits w (kk + 1) := hfit.of_le (by omega)
  have f₅ : Fits w dlv := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold idxBody
  wram_exec [g_Lp, hkk, g_dl, g_Cp]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁i : x₁.regs i = 0 := by subst hx₁; wram_simp
  have hSI : ScanInv vals (Lv.getD kk 0) y.mem (f + 2 * N - dlv) (y.mem (f + kk)) dlv
      (x₁.regs i) x₁ := by
    rw [hx₁i]
    subst hx₁
    unfold ScanInv
    refine ⟨by wram_simp, by wram_simp, by wram_simp [g_dl], by wram_simp [g_one],
      by wram_simp [g_zero], rfl, ?_⟩
    rw [ite_eq_right (by simp)]
    exact ⟨by wram_simp, by wram_simp [g_dl]⟩
  obtain ⟨x₂, hrun, hSI₂, -⟩ := ExecWithin.loop_count (index := i) (limit := dl) (N := dlv)
    (body := scanBody)
    (ScanInv vals (Lv.getD kk 0) y.mem (f + 2 * N - dlv) (y.mem (f + kk)) dlv)
    (fun y hy => hy.2.2.1)
    (scan_step hw hD hlow hDc' hV hvℓ haℓ (hfit.of_le (by omega)) hff) (by omega) hSI
  rw [hx₁i, Nat.sub_zero] at hrun
  obtain ⟨-, -, k_dl, k_one, k_zero, k_m, k_st⟩ := hSI₂
  have k_idx : x₂.regs idx = vals.idxOf (Lv.getD kk 0) := by
    rw [List.take_of_length_le (by omega)] at k_st
    split_ifs at k_st with hin
    · exact k_st.2
    · rw [k_st.2, List.idxOf_eq_length hin, hD]
  have k_k : x₂.regs k = kk := by rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [hkk]
  have k_nN : x₂.regs nN = N := by rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [g_nN]
  have k_Lp : x₂.regs Lp = f := by rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [g_Lp]
  have k_Cp : x₂.regs Cp = f + 2 * N := by
    rw [hrun.regs_eq (by decide)]; subst hx₁; wram_simp [g_Cp]
  have htime : dlv * (eqTime ℓ + 10 + 2) ≤ N * (eqTime ℓ + 12) :=
    Nat.mul_le_mul_right _ hdN
  obtain ⟨hc', -⟩ := prefix_write_step (e := fun k' => vals.idxOf (Lv.getD k' 0))
    (m := x₂.mem) (m₀ := m₂) (d := f + 2 * N) (j := kk)
    (fun i hi => by rw [k_m]; exact hdone i hi) (fun a ha => by rw [k_m]; exact hrest a ha) rfl
  refine WP.of_execWithin hrun ?_
  wram_exec [k_Cp, k_k, k_idx, k_one]
  refine ⟨?_, by wram_simp⟩
  unfold IdxInv
  exact ⟨by wram_simp [k_nN], by wram_simp [k_Lp], by wram_simp [k_Cp], by wram_simp [k_dl],
    by wram_simp [k_one], by wram_simp [k_zero], fun i hi => by wram_simp; exact hc' i hi,
    fun a ha => by
      wram_simp
      rw [k_m]; exact hrest a (by omega)⟩

/-! #### The color indices -/

/-- The entry `e` of the value list, read through the pointer cells of the two matrices. -/
theorem entry_ratAt {w : ℕ} {m : ℕ → ℕ} {f A A' PG PG2 : ℕ} {Γ : Fin A → Fin A → ℚ}
    {Γ' : Fin A' → Fin A' → ℚ}
    (hGe : ∀ (a b : Fin A), RatAt w m (m (PG + 2 + (a * A + b))) (Γ a b) f)
    (hGe' : ∀ (a b : Fin A'), RatAt w m (m (PG2 + 2 + (a * A' + b))) (Γ' a b) f)
    {e : ℕ} (he : e < A * A + A' * A') :
    RatAt w m (if e < A * A then m (PG + 2 + e) else m (PG2 + 2 + (e - A * A)))
      ((GramShell.entryList Γ Γ').getD e 0) f := by
  by_cases h : e < A * A
  · have hA : 0 < A := by
      rcases Nat.eq_zero_or_pos A with h0 | h0
      · subst h0; simp at h
      · exact h0
    have ha : e / A < A := Nat.div_lt_of_lt_mul h
    have hb : e % A < A := Nat.mod_lt _ hA
    have hab := hGe ⟨e / A, ha⟩ ⟨e % A, hb⟩
    have hval := GramShell.entryList_getD_left Γ Γ' ⟨e / A, ha⟩ ⟨e % A, hb⟩
    simp only [Nat.div_add_mod'] at hab hval
    rw [ite_eq_left h, hval]
    exact hab
  · have h' : e - A * A < A' * A' := by omega
    have hA : 0 < A' := by
      rcases Nat.eq_zero_or_pos A' with h0 | h0
      · subst h0; simp at h'
      · exact h0
    have ha : (e - A * A) / A' < A' := Nat.div_lt_of_lt_mul h'
    have hb : (e - A * A) % A' < A' := Nat.mod_lt _ hA
    have hab := hGe' ⟨(e - A * A) / A', ha⟩ ⟨(e - A * A) % A', hb⟩
    have hval := GramShell.entryList_getD_right Γ Γ' ⟨(e - A * A) / A', ha⟩ ⟨(e - A * A) % A', hb⟩
    simp only [Nat.div_add_mod'] at hab hval
    rw [ite_eq_right h, show A * A + (e - A * A) = e by omega] at *
    rw [hval]
    exact hab

/-- The entries of the value list have at most `ℓ` digits. -/
theorem ratDigits_entryList_le {w ℓ A A' : ℕ} {Γ : Fin A → Fin A → ℚ}
    {Γ' : Fin A' → Fin A' → ℚ} (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ)
    (hℓ' : ∀ a b, ratDigits w (Γ' a b) ≤ ℓ) : ∀ q ∈ GramShell.entryList Γ Γ', ratDigits w q ≤ ℓ := by
  intro q hq
  simp only [GramShell.entryList, List.mem_append, List.mem_map] at hq
  rcases hq with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact hℓ _ _
  · exact hℓ' _ _

/-- **The color indices.** For `w ≥ 2`, Gram matrices `Γ` (`A × A`) at `pg` and `Γ'`
(`A' × A'`) at `pg2` (`MatAt`) below the frontier `f`, entries of at most `ℓ` digits, and
`f + alloc A A'` fitting a word, the program writes, at `res = f + 2N` (`N = A² + A'²`), the color
index `(gramVals Γ Γ').idxOf (Γ a b)` of every entry of `Γ` (row-major), and at
`res2 = f + 2N + A²` that of every entry of `Γ'`, exactly as the Level-F encoding `gramColor`
ranks the values (`List.dedup`, then `List.idxOf`), within `time A A' ℓ` instructions. The
frontier ends at `f + 3N`; memory below `f`, `pg` and `pg2` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 52) {A A' ℓ f : ℕ} {Γ : Fin A → Fin A → ℚ}
    {Γ' : Fin A' → Fin A' → ℚ} (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) Γ f) (hG' : MatAt w x.mem (x.regs pg2) Γ' f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hℓ' : ∀ a b, ratDigits w (Γ' a b) ≤ ℓ)
    (hfit : Fits w (f + alloc A A')) :
    ∃ y, ExecWithin w program x y (time A A' ℓ) ∧
      y.regs res = f + 2 * (A * A + A' * A') ∧
      y.regs res2 = f + 2 * (A * A + A' * A') + A * A ∧
      (∀ a b : Fin A, y.mem (f + 2 * (A * A + A' * A') + (a * A + b)) =
        (gramVals Γ Γ').idxOf (Γ a b)) ∧
      (∀ a b : Fin A', y.mem (f + 2 * (A * A + A' * A') + A * A + (a * A' + b)) =
        (gramVals Γ Γ').idxOf (Γ' a b)) ∧
      y.regs frontier = f + alloc A A' ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pg = x.regs pg ∧ y.regs pg2 = x.regs pg2 := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  rw [hPG] at hG ⊢
  rw [hPG2] at hG' ⊢
  obtain ⟨hGb, hGA, -, hGe⟩ := hG
  obtain ⟨hGb', hGA', -, hGe'⟩ := hG'
  obtain ⟨N, hN⟩ : ∃ N, A * A + A' * A' = N := ⟨_, rfl⟩
  have hal : alloc A A' = 3 * N := by rw [alloc, hN]
  rw [hal] at hfit ⊢
  rw [hN]
  have hT : time A A' ℓ = A * A * (5 + 2) + 2 + A' * A' * (5 + 2) + 2 +
      N * (N * (eqTime ℓ + 11) + 15 + 2) + 2 + N * (N * (eqTime ℓ + 12) + 11 + 2) + 2 + 30 := by
    rw [time, hN]
  rw [hT]
  set Lv := GramShell.entryList Γ Γ' with hLvdef
  have hLv : Lv.length = N := by rw [hLvdef, GramShell.length_entryList, hN]
  have hℓLv : ∀ q ∈ Lv, ratDigits w q ≤ ℓ := ratDigits_entryList_le hℓ hℓ'
  have hvals : gramVals Γ Γ' = Lv.dedup := GramShell.gramVals_eq_entryList Γ Γ'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fA : Fits w (A * A) := hfit.of_le (by omega)
  have fA' : Fits w (A' * A') := hfit.of_le (by omega)
  have fN : Fits w N := hfit.of_le (by omega)
  have ffN : Fits w (f + N) := hfit.of_le (by omega)
  have ff2N : Fits w (f + N + N) := hfit.of_le (by omega)
  have ffA : Fits w (f + A * A) := hfit.of_le (by omega)
  have fPG : Fits w (PG + 2) := hfit.of_le (by omega)
  have fPG2 : Fits w (PG2 + 2) := hfit.of_le (by omega)
  have ffC : Fits w (f + N + N + A * A) := hfit.of_le (by omega)
  have ffE : Fits w (f + N + N + N) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPG, hPG2, hGA, hGA', hf, hN]
  -- the first copy
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have hC₀ : CopyInv x₀.mem (PG + 2) f (A * A) (x₀.regs i) x₀ := by
    rw [hx₀i]; subst hx₀; unfold CopyInv
    exact ⟨by wram_simp [hPG], by wram_simp [hf], by wram_simp [hGA], by wram_simp,
      fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun a _ => rfl⟩
  obtain ⟨x₁, hrun₁, hC₁, -⟩ := ExecWithin.loop_count (index := i) (limit := lim) (N := A * A)
    (body := copyBody) (CopyInv x₀.mem (PG + 2) f (A * A)) (fun y hy => hy.2.2.1)
    (copy_step (by omega) ffA) (by omega) hC₀
  rw [hx₀i, Nat.sub_zero] at hrun₁
  obtain ⟨-, -, -, c₁one, c₁done, c₁rest⟩ := hC₁
  have hx₀m : x₀.mem = x.mem := by subst hx₀; rfl
  have r₁ : ∀ r : Fin 52, copyBody.Preserves r → x₁.regs r = x₀.regs r := fun r hr =>
    hrun₁.regs_eq hr
  have x₁pg2 : x₁.regs pg2 = PG2 := by rw [r₁ _ (by decide)]; subst hx₀; wram_simp [hPG2]
  have x₁Lp : x₁.regs Lp = f := by rw [r₁ _ (by decide)]; subst hx₀; wram_simp [hf]
  have x₁nsa : x₁.regs nsa = A * A := by rw [r₁ _ (by decide)]; subst hx₀; wram_simp [hGA]
  have x₁nsb : x₁.regs nsb = A' * A' := by rw [r₁ _ (by decide)]; subst hx₀; wram_simp [hGA']
  have x₁two : x₁.regs two = 2 := by rw [r₁ _ (by decide)]; subst hx₀; wram_simp
  refine WP.of_execWithin hrun₁ ?_
  wram_exec [x₁pg2, x₁Lp, x₁nsa, x₁nsb, x₁two]
  -- the second copy
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂i : x₂.regs i = 0 := by subst hx₂; wram_simp
  have hx₂m : x₂.mem = x₁.mem := by subst hx₂; rfl
  have hC₂ : CopyInv x₂.mem (PG2 + 2) (f + A * A) (A' * A') (x₂.regs i) x₂ := by
    rw [hx₂i]; subst hx₂; unfold CopyInv
    exact ⟨by wram_simp [x₁pg2], by wram_simp [x₁Lp], by wram_simp [x₁nsb],
      by wram_simp [c₁one], fun i' hi' => absurd hi' (Nat.not_lt_zero _), fun a _ => rfl⟩
  obtain ⟨x₃, hrun₂, hC₃, -⟩ := ExecWithin.loop_count (index := i) (limit := lim)
    (N := A' * A') (body := copyBody) (CopyInv x₂.mem (PG2 + 2) (f + A * A) (A' * A'))
    (fun y hy => hy.2.2.1) (copy_step (by omega) (hfit.of_le (by omega))) (by omega) hC₂
  rw [hx₂i, Nat.sub_zero] at hrun₂
  obtain ⟨-, -, -, c₃one, c₃done, c₃rest⟩ := hC₃
  -- the memory after the copies
  have hm₁ : ∀ a < f, x₃.mem a = x.mem a := fun a ha => by
    rw [c₃rest a (by omega), hx₂m, c₁rest a (by omega), hx₀m]
  have hL : ∀ e < N, RatAt w x.mem (x₃.mem (f + e)) (Lv.getD e 0) f := by
    intro e he
    have hr := entry_ratAt (m := x.mem) hGe hGe' (e := e) (by omega)
    by_cases heA : e < A * A
    · rw [ite_eq_left heA] at hr
      rw [c₃rest _ (by omega), hx₂m, c₁done e heA, hx₀m]
      exact hr
    · rw [ite_eq_right heA] at hr
      have := c₃done (e - A * A) (by omega)
      rw [show f + A * A + (e - A * A) = f + e by omega, hx₂m] at this
      rw [this, c₁rest _ (by omega), hx₀m]
      exact hr
  have r₂ : ∀ r : Fin 52, copyBody.Preserves r → x₃.regs r = x₂.regs r := fun r hr =>
    hrun₂.regs_eq hr
  have x₃nN : x₃.regs nN = N := by
    rw [r₂ _ (by decide)]; subst hx₂; wram_simp; rw [r₁ _ (by decide)]; subst hx₀; wram_simp [hN]
  have x₃Lp : x₃.regs Lp = f := by rw [r₂ _ (by decide)]; subst hx₂; wram_simp [x₁Lp]
  have x₃Cp : x₃.regs Cp = f + 2 * N := by
    rw [r₂ _ (by decide)]; subst hx₂; wram_simp; rw [r₁ _ (by decide)]; subst hx₀; wram_simp
    omega
  have x₃zero : x₃.regs zero = 0 := by
    rw [r₂ _ (by decide)]; subst hx₂; wram_simp; rw [r₁ _ (by decide)]; subst hx₀; wram_simp
  refine WP.of_execWithin hrun₂ ?_
  wram_exec
  -- the deduplication
  refine WP.name fun x₄ hx₄ => ?_
  have hx₄c : x₄.regs cnt = 0 := by subst hx₄; wram_simp
  have hD₀ : DedupInv w x Lv x₃.mem f N (x₄.regs cnt) x₄ := by
    rw [hx₄c]; subst hx₄; unfold DedupInv
    rw [Nat.sub_zero, List.drop_of_length_le (by omega)]
    exact ⟨by wram_simp [x₃nN], by wram_simp [x₃Lp], by wram_simp [x₃Cp], by wram_simp [c₃one],
      by wram_simp [x₃zero], by wram_simp; simp, fun t ht => absurd ht (by simp), fun a _ => rfl⟩
  obtain ⟨x₅, hrun₃, hD₁, -⟩ := ExecWithin.loop_count (index := cnt) (limit := nN) (N := N)
    (body := dedupBody) (DedupInv w x Lv x₃.mem f N) (fun y hy => hy.1)
    (dedup_step hw hLv hm₁ hL hℓLv hfit) (by omega) hD₀
  rw [hx₄c, Nat.sub_zero] at hrun₃
  obtain ⟨d_nN, d_Lp, d_Cp, d_one, d_zero, d_dl, d_Dc, d_fr⟩ := hD₁
  rw [Nat.sub_self, List.drop_zero, ← hvals] at d_dl d_Dc
  have hdN : (gramVals Γ Γ').length ≤ N := by
    rw [hvals, ← hLv]; exact (List.dedup_sublist _).length_le
  have hm₂ : ∀ a < f, x₅.mem a = x.mem a := fun a ha => by rw [d_fr a (by omega), hm₁ a ha]
  have hL₂ : ∀ e < N, RatAt w x.mem (x₅.mem (f + e)) (Lv.getD e 0) f := fun e he => by
    rw [d_fr _ (by omega)]; exact hL e he
  have hvℓ : ∀ q ∈ gramVals Γ Γ', ratDigits w q ≤ ℓ := fun q hq =>
    hℓLv q (List.mem_dedup.1 (hvals ▸ hq))
  refine WP.of_execWithin hrun₃ ?_
  wram_exec
  -- the indices
  refine WP.name fun x₆ hx₆ => ?_
  have hx₆k : x₆.regs k = 0 := by subst hx₆; wram_simp
  have hI₀ : IdxInv (gramVals Γ Γ') Lv x₅.mem f N (gramVals Γ Γ').length (x₆.regs k) x₆ := by
    rw [hx₆k]; subst hx₆; unfold IdxInv
    exact ⟨by wram_simp [d_nN], by wram_simp [d_Lp], by wram_simp [d_Cp], by wram_simp [d_dl],
      by wram_simp [d_one], by wram_simp [d_zero], fun k' hk' => absurd hk' (Nat.not_lt_zero _),
      fun a _ => rfl⟩
  obtain ⟨x₇, hrun₄, hI₁, -⟩ := ExecWithin.loop_count (index := k) (limit := nN) (N := N)
    (body := idxBody) (IdxInv (gramVals Γ Γ') Lv x₅.mem f N (gramVals Γ Γ').length)
    (fun y hy => hy.1)
    (idx_step hw rfl hdN hm₂ hL₂ d_Dc hℓLv hvℓ hLv hfit) (by omega) hI₀
  rw [hx₆k, Nat.sub_zero] at hrun₄
  obtain ⟨i_nN, i_Lp, i_Cp, -, -, -, i_done, i_rest⟩ := hI₁
  have x₇nsa : x₇.regs nsa = A * A := by
    rw [hrun₄.regs_eq (by decide)]; subst hx₆; wram_simp
    rw [hrun₃.regs_eq (by decide)]; subst hx₄; wram_simp
    rw [r₂ _ (by decide)]; subst hx₂; wram_simp [x₁nsa]
  have x₇pg : x₇.regs pg = PG := by
    rw [hrun₄.regs_eq (by decide)]; subst hx₆; wram_simp
    rw [hrun₃.regs_eq (by decide)]; subst hx₄; wram_simp
    rw [r₂ _ (by decide)]; subst hx₂; wram_simp
    rw [r₁ _ (by decide)]; subst hx₀; wram_simp [hPG]
  have x₇pg2 : x₇.regs pg2 = PG2 := by
    rw [hrun₄.regs_eq (by decide)]; subst hx₆; wram_simp
    rw [hrun₃.regs_eq (by decide)]; subst hx₄; wram_simp
    rw [r₂ _ (by decide)]; subst hx₂; wram_simp [x₁pg2]
  refine WP.of_execWithin hrun₄ ?_
  wram_exec [i_Cp, x₇nsa, i_nN]
  refine ⟨by wram_simp, by wram_simp, fun a b => ?_, fun a b => ?_, by wram_simp; omega,
    fun a ha => ?_, by wram_simp [x₇pg], by wram_simp [x₇pg2]⟩
  · have hab : (a : ℕ) * A + b < A * A := by
      have ha := a.2
      have hb := b.2
      have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
    wram_simp
    rw [i_done _ (by omega), GramShell.entryList_getD_left]
  · have hab : (a : ℕ) * A' + b < A' * A' := by
      have ha := a.2
      have hb := b.2
      have : (a : ℕ) * A' + b < (a + 1) * A' := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
    wram_simp
    rw [show f + 2 * N + A * A + (↑a * A' + ↑b) = f + 2 * N + (A * A + (a * A' + b)) by omega,
      i_done _ (by omega), GramShell.entryList_getD_right]
  · wram_simp
    rw [i_rest a (by omega), hm₂ a ha]

/-- **The color indices on renamed registers.** `GramColorsW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 52 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A A' ℓ f : ℕ} {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    (hf : x.regs (g frontier) = f)
    (hG : MatAt w x.mem (x.regs (g pg)) Γ f) (hG' : MatAt w x.mem (x.regs (g pg2)) Γ' f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hℓ' : ∀ a b, ratDigits w (Γ' a b) ≤ ℓ)
    (hfit : Fits w (f + alloc A A')) :
    ∃ y, ExecWithin w (program.rename g) x y (time A A' ℓ) ∧
      y.regs (g res) = f + 2 * (A * A + A' * A') ∧
      y.regs (g res2) = f + 2 * (A * A + A' * A') + A * A ∧
      (∀ a b : Fin A, y.mem (f + 2 * (A * A + A' * A') + (a * A + b)) =
        (gramVals Γ Γ').idxOf (Γ a b)) ∧
      (∀ a b : Fin A', y.mem (f + 2 * (A * A + A' * A') + A * A + (a * A' + b)) =
        (gramVals Γ Γ').idxOf (Γ' a b)) ∧
      y.regs (g frontier) = f + alloc A A' ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g pg2) = x.regs (g pg2) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hG hG' hℓ hℓ' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end GramColorsW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### One decision query -/

namespace GramQueryW

open Algorithm

variable {O : GraphIsoOracle}

/-- The bank of the cited program `C.code` (registers `0, …, C.r - 1`). -/
def gC (C : GraphIsoCode O) : Fin C.r → Fin (C.r + 20) := Fin.castLE (by omega)

theorem gC_injective (C : GraphIsoCode O) : (gC C).Injective := Fin.castLE_injective _

theorem gC_val (C : GraphIsoCode O) (i : Fin C.r) : (gC C i : ℕ) < C.r := i.2

/-- The address of the source graph (preserved). -/
def gs (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r, by omega⟩
/-- The address of the target graph (preserved). -/
def gt (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 1, by omega⟩
/-- The address of the individualization colors `ι` (preserved). -/
def colp (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 2, by omega⟩
/-- The address of the entries of the bijection `τ` (preserved). -/
def taup (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 3, by omega⟩
/-- The number `A` of points (preserved). -/
def na (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 4, by omega⟩
/-- The radix (preserved). -/
def beta (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 5, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 6, by omega⟩
/-- The frontier (preserved): the cited program works above it. -/
def frontier (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 7, by omega⟩
/-- The answer: `1` if the oracle accepts and `0` otherwise. -/
def flag (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 8, by omega⟩
/-- Loop index. -/
def ri (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 9, by omega⟩
/-- Scratch. -/
def rt (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 10, by omega⟩
/-- Scratch. -/
def rs (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 11, by omega⟩
/-- Constant one. -/
def one (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 12, by omega⟩
/-- The address of the first point color of the source graph. -/
def cs (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 13, by omega⟩
/-- The address of the first point color of the target graph. -/
def ct (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 14, by omega⟩
/-- The number `n = A + A²` of vertices. -/
def rn (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 15, by omega⟩
/-- The offset `n² + 1` of the colors. -/
def off (C : GraphIsoCode O) : Fin (C.r + 20) := ⟨C.r + 16, by omega⟩

/-- Write the point colors `2 ι i` of the source graph and `2 ι i` at the point `τ i` of the
target graph. -/
def colorBody (C : GraphIsoCode O) : Code .standard (C.r + 20) :=
  let colp := colp C; let taup := taup C; let i := ri C; let t := rt C; let s := rs C
  let one := one C; let cs := cs C; let ct := ct C
  ram[ t ← colp + i; t ← *t; t ← t + t; s ← cs + i; *s ← t;
    s ← taup + i; s ← *s; s ← ct + s; *s ← t; i ← i + one ]

/-- **One decision query**: recolor the points of the two Gram graphs, from the colors `ι` and
the bijection `τ`, and run the cited program `C.code` on them. -/
def program (C : GraphIsoCode O) : Code .standard (C.r + 20) :=
  let gs := gs C; let gt := gt C; let na := na C; let beta := beta C; let half := half C
  let frontier := frontier C; let flag := flag C; let i := ri C; let one := one C
  let cs := cs C; let ct := ct C; let n := rn C; let off := off C
  let bPa := gC C C.pa; let bPb := gC C C.pb; let bBeta := gC C C.beta; let bHalf := gC C C.half
  let bFrontier := gC C C.frontier; let bFlag := gC C C.flag
  ram[ one ← #1; n ← na * na; n ← na + n; off ← n * n; off ← off + one;
    cs ← gs + off; ct ← gt + off; i ← #0;
    while i < na do [ ⟪colorBody C⟫ ];
    bPa ← gs; bPb ← gt; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
    ⟪C.code.rename (gC C)⟫;
    flag ← bFlag ]

/-- The contract's bound on two Gram graphs on `A` points. -/
def callBound (C : GraphIsoCode O) (A : ℕ) : ℕ :=
  citedQuasiPolyBound C.c ((A + A * A) + (A + A * A))

/-- The instruction bound: the recoloring and one call of the cited program. -/
def time (C : GraphIsoCode O) (A : ℕ) : ℕ := 12 * A + 16 + callBound C A

/-- The recoloring writes only `ri`, `rt`, `rs`. -/
theorem colorBody_preserves (C : GraphIsoCode O) (q : Fin (C.r + 20)) (h₁ : q ≠ ri C)
    (h₂ : q ≠ rt C) (h₃ : q ≠ rs C) : (colorBody C).Preserves q := by
  simp [colorBody, Code.Preserves, Op.dest, Op.bin, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]

/-- Distinctness of the named registers of `GramQueryW`. -/
macro "qreg_ne" : tactic => `(tactic| simp [Fin.ext_iff, gs, gt, colp, taup, na, beta, half,
  frontier, flag, ri, rt, rs, one, cs, ct, rn, off])

/-- The invariant of the recoloring loop after `j` points. -/
def ColorInv (C : GraphIsoCode O) (m₀ : ℕ → ℕ) {A : ℕ} (ι : Fin A → ℕ)
    (τ : Equiv.Perm (Fin A)) (CP TP CS CT : ℕ) (j : ℕ) (y : Data (C.r + 20)) : Prop :=
  y.regs (colp C) = CP ∧ y.regs (taup C) = TP ∧ y.regs (cs C) = CS ∧ y.regs (ct C) = CT ∧
    y.regs (one C) = 1 ∧ y.regs (na C) = A ∧
    (∀ i : Fin A, (i : ℕ) < j → y.mem (CS + i) = 2 * ι i) ∧
    (∀ i : Fin A, (i : ℕ) < j → y.mem (CT + τ i) = 2 * ι i) ∧
    ∀ a, (∀ i : Fin A, (i : ℕ) < j → a ≠ CS + i ∧ a ≠ CT + τ i) → y.mem a = m₀ a

theorem color_step (C : GraphIsoCode O) {w : ℕ} {m₀ : ℕ → ℕ} {A : ℕ} {ι : Fin A → ℕ}
    {τ : Equiv.Perm (Fin A)} {CP TP CS CT : ℕ}
    (hcol : ∀ i : Fin A, m₀ (CP + i) = ι i) (hι : ∀ i, ι i ≤ A)
    (htau : ∀ i : Fin A, m₀ (TP + i) = τ i)
    (hCP : CP + A ≤ CS) (hTP : TP + A ≤ CS) (hCS : CS + A ≤ CT) (hfit : Fits w (CT + A))
    (y : Data (C.r + 20)) (hy : ColorInv C m₀ ι τ CP TP CS CT (y.regs (ri C)) y)
    (hlt : y.regs (ri C) < A) :
    ∃ z, ExecWithin w (colorBody C) y z 10 ∧ ColorInv C m₀ ι τ CP TP CS CT (y.regs (ri C) + 1) z ∧
      z.regs (ri C) = y.regs (ri C) + 1 := by
  obtain ⟨g_cp, g_tp, g_cs, g_ct, g_one, g_na, hS, hT, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs (ri C) = j := ⟨_, rfl⟩
  rw [hj] at hS hT hrest hlt ⊢
  set jj : Fin A := ⟨j, hlt⟩ with hjj
  have hread₁ : y.mem (CP + j) = ι jj := by
    rw [hrest _ (fun i hi => ⟨by omega, by have := (τ i).2; omega⟩)]; exact hcol jj
  have hread₂ : y.mem (TP + j) = τ jj := by
    rw [hrest _ (fun i hi => ⟨by omega, by have := (τ i).2; omega⟩)]; exact htau jj
  have hιj := hι jj
  have hτj := (τ jj).2
  have f₁ : Fits w (CP + j) := hfit.of_le (by omega)
  have f₂ : Fits w (ι jj + ι jj) := hfit.of_le (by omega)
  have f₃ : Fits w (CS + j) := hfit.of_le (by omega)
  have f₄ : Fits w (TP + j) := hfit.of_le (by omega)
  have f₅ : Fits w (CT + (τ jj : ℕ)) := hfit.of_le (by omega)
  have f₆ : Fits w (j + 1) := hfit.of_le (by omega)
  have hne : CS + j ≠ CT + (τ jj : ℕ) := by omega
  unfold colorBody
  dsimp only
  wram_exec [hj, g_cp, g_tp, g_cs, g_ct, g_one, hread₁, hread₂]
  refine ⟨?_, by wram_simp⟩
  unfold ColorInv
  refine ⟨by wram_simp [g_cp], by wram_simp [g_tp], by wram_simp [g_cs], by wram_simp [g_ct],
    by wram_simp [g_one], by wram_simp [g_na], fun i hi => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · have h₁ : CS + (i : ℕ) ≠ CT + (τ jj : ℕ) := by omega
      have h₂ : CS + (i : ℕ) ≠ CS + j := by omega
      wram_simp
      rw [hS i hi]
    · have hi' : i = jj := Fin.ext hi
      subst hi'
      wram_simp
      omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · have hτne : (τ i : ℕ) ≠ τ jj := by
        intro h
        have := τ.injective (Fin.ext h)
        rw [this] at hi
        simp [hjj] at hi
      have h₁ : CT + (τ i : ℕ) ≠ CT + (τ jj : ℕ) := by omega
      have h₂ : CT + (τ i : ℕ) ≠ CS + j := by have := (τ i).2; omega
      wram_simp
      rw [hT i hi]
    · have hi' : i = jj := Fin.ext hi
      subst hi'
      wram_simp
      omega
  · obtain ⟨h₁, h₂⟩ := ha jj (by simp [hjj])
    wram_simp
    exact hrest a (fun i hi => ha i (by omega))

/-- **One decision query.** Given the cited program `C` for [Bab16] (`GraphIsoCode O`), two Gram
graphs on `A` points at `gs` and `gt` (`ColoredGraphAt`, any individualizations `ι₁`, `ι₂`) below
the frontier `top`, colors `ι i ≤ A` at `colp` and a permutation `τ` at `taup` below `gs`, the
program rewrites the point colors of the two graphs to `2 ι` and `2 (ι ∘ τ⁻¹)`, calls `C.code`
on them (frontier `top`), and sets `flag` to the oracle's answer
`O.run (gramGraph vals Γ ι) (gramGraph vals Γ' (ι ∘ τ⁻¹))`, within `time C A` instructions: the
contract's bound at the actual graph sizes `2 (A + A²)` plus `12 A + 16`. Memory below `gs` is
unchanged and the graphs keep their new colors. -/
theorem exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 20)) {A : ℕ}
    {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {ι₁ ι₂ ι : Fin A → ℕ} {τ : Equiv.Perm (Fin A)}
    {top : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = top) (hna : x.regs (na C) = A)
    (hgS : ColoredGraphAt x.mem (x.regs (gs C)) (gramGraph vals Γ ι₁) top)
    (hgT : ColoredGraphAt x.mem (x.regs (gt C)) (gramGraph vals Γ' ι₂) top)
    (hST : x.regs (gs C) + GramGraphW.gsize A ≤ x.regs (gt C))
    (hcol : ∀ i : Fin A, x.mem (x.regs (colp C) + i) = ι i) (hι : ∀ i, ι i ≤ A)
    (hcolb : x.regs (colp C) + A ≤ x.regs (gs C))
    (htau : ∀ i : Fin A, x.mem (x.regs (taup C) + i) = τ i)
    (htaub : x.regs (taup C) + A ≤ x.regs (gs C))
    (hfit : Fits w (top + callBound C A)) :
    ∃ y, ExecWithin w (program C) x y (time C A) ∧
      y.regs (flag C) =
        (O.run (gramGraph vals Γ ι) (gramGraph vals Γ' fun j => ι (τ.symm j))).toNat ∧
      ColoredGraphAt y.mem (x.regs (gs C)) (gramGraph vals Γ ι) top ∧
      ColoredGraphAt y.mem (x.regs (gt C)) (gramGraph vals Γ' fun j => ι (τ.symm j)) top ∧
      (∀ a < x.regs (gs C), y.mem a = x.mem a) ∧
      y.regs (gs C) = x.regs (gs C) ∧ y.regs (gt C) = x.regs (gt C) ∧
      y.regs (colp C) = x.regs (colp C) ∧ y.regs (taup C) = x.regs (taup C) ∧
      y.regs (na C) = A ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (frontier C) = top := by
  obtain ⟨GS, hGS⟩ : ∃ p, x.regs (gs C) = p := ⟨_, rfl⟩
  obtain ⟨GT, hGT⟩ : ∃ p, x.regs (gt C) = p := ⟨_, rfl⟩
  obtain ⟨CP, hCP⟩ : ∃ p, x.regs (colp C) = p := ⟨_, rfl⟩
  obtain ⟨TP, hTP⟩ : ∃ p, x.regs (taup C) = p := ⟨_, rfl⟩
  rw [hGS] at hgS hST hcolb htaub ⊢
  rw [hGT] at hgT hST ⊢
  rw [hCP] at hcol hcolb ⊢
  rw [hTP] at htau htaub ⊢
  have hgsz : GramGraphW.gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
  have hTtop : GT + 1 + (A + A * A) * (A + A * A) + (A + A * A) ≤ top := hgT.1
  have hinj := gC_injective C
  have sC : ∀ (i : Fin C.r) (q : Fin (C.r + 20)), C.r ≤ (q : ℕ) → gC C i ≠ q :=
    fun i q hq h => by have := gC_val C i; rw [h] at this; omega
  have s_gs := fun i => sC i (gs C) (by simp [gs])
  have s_gt := fun i => sC i (gt C) (by simp [gt])
  have s_colp := fun i => sC i (colp C) (by simp [colp])
  have s_taup := fun i => sC i (taup C) (by simp [taup])
  have s_na := fun i => sC i (na C) (by simp [na])
  have s_beta := fun i => sC i (beta C) (by simp [beta])
  have s_half := fun i => sC i (half C) (by simp [half])
  have s_fr := fun i => sC i (frontier C) (by simp [frontier])
  have s_flag := fun i => sC i (flag C) (by simp [flag])
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n₁, n₂, n₃, n₄, -⟩, ⟨n₅, n₆, n₇, -⟩, ⟨n₈, n₉, -⟩, ⟨n₁₀, -⟩, -, -⟩ := hnd
  have hTb : callBound C A = citedQuasiPolyBound C.c ((A + A * A) + (A + A * A)) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fAA : Fits w (A * A) := hfit.of_le (by nlinarith)
  have fn : Fits w (A + A * A) := hfit.of_le (by omega)
  have fnn : Fits w ((A + A * A) * (A + A * A)) := hfit.of_le (by omega)
  have fnn1 : Fits w ((A + A * A) * (A + A * A) + 1) := hfit.of_le (by omega)
  have fcs : Fits w (GS + ((A + A * A) * (A + A * A) + 1)) := hfit.of_le (by omega)
  have fct : Fits w (GT + ((A + A * A) * (A + A * A) + 1)) := hfit.of_le (by omega)
  unfold program time
  dsimp only
  wram_exec [hna, hGS, hGT]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs (ri C) = 0 := by subst hx₀; wram_simp
  have hx₀m : x₀.mem = x.mem := by subst hx₀; rfl
  have hI₀ : ColorInv C x.mem ι τ CP TP (GS + ((A + A * A) * (A + A * A) + 1))
      (GT + ((A + A * A) * (A + A * A) + 1)) (x₀.regs (ri C)) x₀ := by
    rw [hx₀i]; subst hx₀; unfold ColorInv
    exact ⟨by wram_simp [hCP], by wram_simp [hTP], by wram_simp [hGS], by wram_simp [hGT],
      by wram_simp, by wram_simp [hna], fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun a _ => rfl⟩
  obtain ⟨x₁, hrun, hI₁, -⟩ := ExecWithin.loop_count (index := ri C) (limit := na C) (N := A)
    (body := colorBody C)
    (ColorInv C x.mem ι τ CP TP (GS + ((A + A * A) * (A + A * A) + 1))
      (GT + ((A + A * A) * (A + A * A) + 1)))
    (fun y hy => hy.2.2.2.2.2.1)
    (color_step C hcol hι htau (by omega) (by omega) (by omega) (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨-, -, -, -, -, -, hS₁, hT₁, hrest₁⟩ := hI₁
  -- the recolored graphs
  have hS' : ColoredGraphAt x₁.mem GS (gramGraph vals Γ ι) top := by
    refine hgS.gramGraph_recolor (fun a h₁ h₂ h₃ => ?_) (fun u => ?_)
    · rw [hrest₁ a (fun i _ => ⟨by have := i.2; omega, by have := (τ i).2; omega⟩)]
    · have := hS₁ u u.2
      rw [show GS + 1 + (A + A * A) * (A + A * A) + (u : ℕ) =
        GS + ((A + A * A) * (A + A * A) + 1) + u by omega]
      exact this
  have hT' : ColoredGraphAt x₁.mem GT (gramGraph vals Γ' fun j => ι (τ.symm j)) top := by
    refine hgT.gramGraph_recolor (fun a h₁ h₂ h₃ => ?_) (fun u => ?_)
    · rw [hrest₁ a (fun i _ => ⟨by have := i.2; omega, by
        intro h
        have hτ := (τ i).2
        rcases h₃ with h₃ | h₃ <;> omega⟩)]
    · have := hT₁ (τ.symm u) (τ.symm u).2
      rw [Equiv.apply_symm_apply] at this
      rw [show GT + 1 + (A + A * A) * (A + A * A) + (u : ℕ) =
        GT + ((A + A * A) * (A + A * A) + 1) + u by omega]
      exact this
  have pres : ∀ q : Fin (C.r + 20), q ≠ ri C → q ≠ rt C → q ≠ rs C → x₁.regs q = x₀.regs q :=
    fun q h₁ h₂ h₃ => hrun.regs_eq (colorBody_preserves C q h₁ h₂ h₃)
  have x₁gs : x₁.regs (gs C) = GS := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hGS]
  have x₁gt : x₁.regs (gt C) = GT := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hGT]
  have x₁cp : x₁.regs (colp C) = CP := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hCP]
  have x₁tp : x₁.regs (taup C) = TP := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hTP]
  have x₁na : x₁.regs (na C) = A := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hna]
  have x₁beta : x₁.regs (beta C) = radix w := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hbeta]
  have x₁half : x₁.regs (half C) = w / 2 := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hhalf]
  have x₁fr : x₁.regs (frontier C) = top := by
    rw [pres _ (by qreg_ne) (by qreg_ne) (by qreg_ne)]; subst hx₀; wram_simp [hf]
  have hlow₁ : ∀ a < GS, x₁.mem a = x.mem a := fun a ha =>
    hrest₁ a (fun i _ => ⟨by omega, by have := (τ i).2; omega⟩)
  refine WP.of_execWithin hrun ?_
  wram_exec [x₁gs, x₁gt, x₁beta, x₁half, x₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  have b₁ : x₂.regs (gC C C.beta) = radix w := by subst hx₂; wram_simp [x₁beta]
  have b₂ : x₂.regs (gC C C.half) = w / 2 := by subst hx₂; wram_simp [x₁half]
  have b₃ : x₂.regs (gC C C.frontier) = top := by subst hx₂; wram_simp [x₁fr]
  have b₄ : x₂.regs (gC C C.pa) = GS := by subst hx₂; wram_simp [x₁gs]
  have b₅ : x₂.regs (gC C C.pb) = GT := by subst hx₂; wram_simp [x₁gt]
  have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have hspec := C.exec_rename hinj x₂ (Γ := gramGraph vals Γ ι)
    (Δ := gramGraph vals Γ' fun j => ι (τ.symm j)) hw b₁ b₂ b₃
    (by rw [b₄, em₂]; exact hS') (by rw [b₅, em₂]; exact hT') hfit
  unfold CitedRunIn at hspec
  wram_call hspec with y₂ ⟨hout₂, -, -, hm₂, -, hfr₂⟩
  have k_gs : y₂.regs (gs C) = GS := by rw [hfr₂ _ s_gs]; subst hx₂; wram_simp [x₁gs]
  have k_gt : y₂.regs (gt C) = GT := by rw [hfr₂ _ s_gt]; subst hx₂; wram_simp [x₁gt]
  have k_cp : y₂.regs (colp C) = CP := by rw [hfr₂ _ s_colp]; subst hx₂; wram_simp [x₁cp]
  have k_tp : y₂.regs (taup C) = TP := by rw [hfr₂ _ s_taup]; subst hx₂; wram_simp [x₁tp]
  have k_na : y₂.regs (na C) = A := by rw [hfr₂ _ s_na]; subst hx₂; wram_simp [x₁na]
  have k_beta : y₂.regs (beta C) = radix w := by
    rw [hfr₂ _ s_beta]; subst hx₂; wram_simp [x₁beta]
  have k_half : y₂.regs (half C) = w / 2 := by rw [hfr₂ _ s_half]; subst hx₂; wram_simp [x₁half]
  have k_fr : y₂.regs (frontier C) = top := by rw [hfr₂ _ s_fr]; subst hx₂; wram_simp [x₁fr]
  have hm₂' : ∀ a < top, y₂.mem a = x₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  have hcb : citedQuasiPolyBound C.c ((gramGraph vals Γ ι).n +
      (gramGraph vals Γ' fun j => ι (τ.symm j)).n) =
      citedQuasiPolyBound C.c (A + A * A + (A + A * A)) := rfl
  wram_exec [hout₂]
  refine ⟨by wram_simp, (hS'.mono_mem hm₂'), (hT'.mono_mem hm₂'), fun a ha => ?_,
    by wram_simp [k_gs], by wram_simp [k_gt], by wram_simp [k_cp], by wram_simp [k_tp],
    by wram_simp [k_na], by wram_simp [k_beta], by wram_simp [k_half], by wram_simp [k_fr]⟩
  have hGStop : GS < top := by have := hgS.1; omega
  show y₂.mem a = x.mem a
  rw [hm₂' a (by omega), hlow₁ a ha]

/-- **One decision query on renamed registers.** `GramQueryW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename (C : GraphIsoCode O) {r w : ℕ} (g : Fin (C.r + 20) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {A : ℕ}
    {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {ι₁ ι₂ ι : Fin A → ℕ} {τ : Equiv.Perm (Fin A)}
    {top : ℕ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = top) (hna : x.regs (g (na C)) = A)
    (hgS : ColoredGraphAt x.mem (x.regs (g (gs C))) (gramGraph vals Γ ι₁) top)
    (hgT : ColoredGraphAt x.mem (x.regs (g (gt C))) (gramGraph vals Γ' ι₂) top)
    (hST : x.regs (g (gs C)) + GramGraphW.gsize A ≤ x.regs (g (gt C)))
    (hcol : ∀ i : Fin A, x.mem (x.regs (g (colp C)) + i) = ι i) (hι : ∀ i, ι i ≤ A)
    (hcolb : x.regs (g (colp C)) + A ≤ x.regs (g (gs C)))
    (htau : ∀ i : Fin A, x.mem (x.regs (g (taup C)) + i) = τ i)
    (htaub : x.regs (g (taup C)) + A ≤ x.regs (g (gs C)))
    (hfit : Fits w (top + callBound C A)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C A) ∧
      y.regs (g (flag C)) =
        (O.run (gramGraph vals Γ ι) (gramGraph vals Γ' fun j => ι (τ.symm j))).toNat ∧
      ColoredGraphAt y.mem (x.regs (g (gs C))) (gramGraph vals Γ ι) top ∧
      ColoredGraphAt y.mem (x.regs (g (gt C))) (gramGraph vals Γ' fun j => ι (τ.symm j)) top ∧
      (∀ a < x.regs (g (gs C)), y.mem a = x.mem a) ∧
      y.regs (g (gs C)) = x.regs (g (gs C)) ∧ y.regs (g (gt C)) = x.regs (g (gt C)) ∧
      y.regs (g (colp C)) = x.regs (g (colp C)) ∧ y.regs (g (taup C)) = x.regs (g (taup C)) ∧
      y.regs (g (na C)) = A ∧ y.regs (g (beta C)) = radix w ∧ y.regs (g (half C)) = w / 2 ∧
      y.regs (g (frontier C)) = top ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hna hgS hgT hST hcol hι
      hcolb htau htaub hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end GramQueryW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The individualization search -/

namespace GramShell

open Algorithm

/-- The decision query on Gram graphs with value list `vals` (`gramQuery` for
`vals = gramVals Γ Γ'`). -/
def queryF (O : GraphIsoOracle) (vals : List ℚ) {A : ℕ} (Γ Γ' : Fin A → Fin A → ℚ)
    (P : List (Fin A)) (τ : Fin A ≃ Fin A) : Bool :=
  O.run (gramGraph vals Γ (indivColor P)) (gramGraph vals Γ' fun j => indivColor P (τ.symm j))

theorem gramQuery_eq_queryF (O : GraphIsoOracle) {A : ℕ} (Γ Γ' : Fin A → Fin A → ℚ) :
    gramQuery O Γ Γ' = queryF O (gramVals Γ Γ') Γ Γ' := rfl

/-- The search from the level `k₀`, with (`d = true`) or without the initial test. -/
def searchF {A : ℕ} (q : List (Fin A) → (Fin A ≃ Fin A) → Bool) (P₀ : List (Fin A)) (k₀ : ℕ)
    (τ₀ : Fin A ≃ Fin A) (d : Bool) : Option (Fin A ≃ Fin A) :=
  if d then indivSearch q P₀ ((List.finRange A).drop k₀) τ₀
  else indivSearchLoop q P₀ ((List.finRange A).drop k₀) τ₀

/-- A point is individualized exactly when its color is nonzero. -/
theorem indivColor_eq_zero_iff {A : ℕ} (P : List (Fin A)) (i : Fin A) :
    indivColor P i = 0 ↔ i ∉ P := by
  unfold indivColor
  split_ifs with h <;> simp [h]

end GramShell

namespace IndivSearchW

open Algorithm

variable {O : GraphIsoOracle}

/-- The bank of `GramQueryW` (registers `0, …, C.r + 19`). -/
def gQ (C : GraphIsoCode O) : Fin (C.r + 20) → Fin (C.r + 60) := Fin.castLE (by omega)
/-- The bank of `GramGraphW` (registers `0, …, 23`). -/
def gG (C : GraphIsoCode O) : Fin 24 → Fin (C.r + 60) := Fin.castLE (by omega)

theorem gQ_injective (C : GraphIsoCode O) : (gQ C).Injective := Fin.castLE_injective _
theorem gG_injective (C : GraphIsoCode O) : (gG C).Injective := Fin.castLE_injective _

theorem gQ_ne (C : GraphIsoCode O) {q : Fin (C.r + 60)} (hq : C.r + 30 ≤ q.val)
    (j : Fin (C.r + 20)) : gQ C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gQ] at this; omega

theorem gG_ne (C : GraphIsoCode O) {q : Fin (C.r + 60)} (hq : C.r + 30 ≤ q.val)
    (j : Fin 24) : gG C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gG] at this; omega

/-- The color indices of the source graph (preserved). -/
def pcs (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 30, by omega⟩
/-- The color indices of the target graph (preserved). -/
def pct (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 31, by omega⟩
/-- The initial individualization colors (preserved). -/
def pc0 (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 32, by omega⟩
/-- The entries of the initial bijection (preserved). -/
def pt0 (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 33, by omega⟩
/-- The number `A` of points (preserved). -/
def na (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 34, by omega⟩
/-- The first level `k₀` (preserved). -/
def k0 (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 35, by omega⟩
/-- `1` for an initial test (`indivSearch`), `0` without (`indivSearchLoop`) (preserved). -/
def dinit (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 36, by omega⟩
/-- The radix (preserved). -/
def beta (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 37, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 38, by omega⟩
/-- The frontier. -/
def frontier (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 39, by omega⟩
/-- The answer: `1` if a bijection was found. -/
def flag (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 40, by omega⟩
/-- The result: the address of the bijection (`PermAt`). -/
def res (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 41, by omega⟩
/-- The current individualization colors (`f`). -/
def colA (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 42, by omega⟩
/-- The colors after the next point (`f + A`). -/
def colB (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 43, by omega⟩
/-- The header of the bijection (`f + 2A`). -/
def tau (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 44, by omega⟩
/-- The entries of the bijection (`f + 2A + 1`). -/
def taue (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 45, by omega⟩
/-- The source graph. -/
def gS (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 46, by omega⟩
/-- The target graph. -/
def gT (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 47, by omega⟩
/-- The end of the work area, the frontier of the queries. -/
def top (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 48, by omega⟩
/-- The level. -/
def rk (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 49, by omega⟩
/-- The candidate. -/
def rx (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 50, by omega⟩
/-- Found flag of the level. -/
def fd (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 51, by omega⟩
/-- Failure flag. -/
def failed (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 52, by omega⟩
/-- Loop index. -/
def ri (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 53, by omega⟩
/-- Scratch. -/
def rt (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 54, by omega⟩
/-- Scratch. -/
def rs (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 55, by omega⟩
/-- Scratch. -/
def ru (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 56, by omega⟩
/-- Scratch. -/
def rv (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 57, by omega⟩
/-- Constant one. -/
def one (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 58, by omega⟩
/-- Constant zero. -/
def zero (C : GraphIsoCode O) : Fin (C.r + 60) := ⟨C.r + 59, by omega⟩

/-- One query on the two graphs, with the colors at `cp` and the bijection at `tp`. -/
def query (C : GraphIsoCode O) (cp tp : Fin (C.r + 60)) : Code .standard (C.r + 60) :=
  let qGs := gQ C (GramQueryW.gs C); let qGt := gQ C (GramQueryW.gt C)
  let qColp := gQ C (GramQueryW.colp C); let qTaup := gQ C (GramQueryW.taup C)
  let qNa := gQ C (GramQueryW.na C); let qBeta := gQ C (GramQueryW.beta C)
  let qHalf := gQ C (GramQueryW.half C); let qFr := gQ C (GramQueryW.frontier C)
  let gS := gS C; let gT := gT C; let na := na C; let beta := beta C; let half := half C
  let top := top C
  ram[ qGs ← gS; qGt ← gT; qColp ← cp; qTaup ← tp; qNa ← na; qBeta ← beta; qHalf ← half;
    qFr ← top; ⟪(GramQueryW.program C).rename (gQ C)⟫ ]

/-- The answer register of the query. -/
def qFlag (C : GraphIsoCode O) : Fin (C.r + 60) := gQ C (GramQueryW.flag C)

/-- **One query.** The flag of the query is the oracle's answer on the Gram graphs recolored by
`ι` and `ι ∘ τ⁻¹`; the graphs keep these colors, memory below `gS` and all registers from
`C.r + 30` on are unchanged. -/
theorem query_exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (C.r + 60))
    {cp tp : Fin (C.r + 60)} (hcp : C.r + 30 ≤ cp.val) (htp : C.r + 30 ≤ tp.val) {A : ℕ}
    {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {ι₁ ι₂ ι : Fin A → ℕ} {τ : Equiv.Perm (Fin A)}
    {GS GT TOP : ℕ}
    (hna : y.regs (na C) = A) (hbeta : y.regs (beta C) = radix w)
    (hhalf : y.regs (half C) = w / 2) (hgS : y.regs (gS C) = GS) (hgT : y.regs (gT C) = GT)
    (htop : y.regs (top C) = TOP)
    (hS : ColoredGraphAt y.mem GS (gramGraph vals Γ ι₁) TOP)
    (hT : ColoredGraphAt y.mem GT (gramGraph vals Γ' ι₂) TOP)
    (hST : GS + GramGraphW.gsize A ≤ GT)
    (hcol : ∀ i : Fin A, y.mem (y.regs cp + i) = ι i) (hι : ∀ i, ι i ≤ A)
    (hcolb : y.regs cp + A ≤ GS)
    (htau : ∀ i : Fin A, y.mem (y.regs tp + i) = τ i) (htaub : y.regs tp + A ≤ GS)
    (hfit : Fits w (TOP + GramQueryW.callBound C A)) :
    ∃ z, ExecWithin w (query C cp tp) y z (GramQueryW.time C A + 8) ∧
      z.regs (qFlag C) =
        (O.run (gramGraph vals Γ ι) (gramGraph vals Γ' fun j => ι (τ.symm j))).toNat ∧
      ColoredGraphAt z.mem GS (gramGraph vals Γ ι) TOP ∧
      ColoredGraphAt z.mem GT (gramGraph vals Γ' fun j => ι (τ.symm j)) TOP ∧
      (∀ a < GS, z.mem a = y.mem a) ∧ ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → z.regs q = y.regs q := by
  obtain ⟨CP, hCP⟩ : ∃ p, y.regs cp = p := ⟨_, rfl⟩
  obtain ⟨TP, hTP⟩ : ∃ p, y.regs tp = p := ⟨_, rfl⟩
  rw [hCP] at hcol hcolb
  rw [hTP] at htau htaub
  have hinj := gQ_injective C
  have s_gS := gQ_ne C (q := gS C) (by simp [gS])
  have s_gT := gQ_ne C (q := gT C) (by simp [gT])
  have s_na := gQ_ne C (q := na C) (by simp [na])
  have s_beta := gQ_ne C (q := beta C) (by simp [beta])
  have s_half := gQ_ne C (q := half C) (by simp [half])
  have s_top := gQ_ne C (q := top C) (by simp [top])
  have s_cp := gQ_ne C hcp
  have s_tp := gQ_ne C htp
  unfold query
  dsimp only
  wram_exec [hgS, hgT, hCP, hTP, hna, hbeta, hhalf, htop]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs (gQ C (GramQueryW.gs C)) = GS := by subst hx₁; wram_simp [hgS]
  have e₂ : x₁.regs (gQ C (GramQueryW.gt C)) = GT := by subst hx₁; wram_simp [hgT]
  have e₃ : x₁.regs (gQ C (GramQueryW.colp C)) = CP := by subst hx₁; wram_simp [hCP]
  have e₄ : x₁.regs (gQ C (GramQueryW.taup C)) = TP := by subst hx₁; wram_simp [hTP]
  have e₅ : x₁.regs (gQ C (GramQueryW.na C)) = A := by subst hx₁; wram_simp [hna]
  have e₆ : x₁.regs (gQ C (GramQueryW.beta C)) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₇ : x₁.regs (gQ C (GramQueryW.half C)) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₈ : x₁.regs (gQ C (GramQueryW.frontier C)) = TOP := by subst hx₁; wram_simp [htop]
  have em : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (GramQueryW.exec C hw (x₁.comap (gQ C)) (vals := vals) (Γ := Γ) (Γ' := Γ')
    (ι₁ := ι₁) (ι₂ := ι₂) (ι := ι) (τ := τ) (top := TOP) e₆ e₇ e₈ e₅
    (by show ColoredGraphAt x₁.mem (x₁.regs (gQ C (GramQueryW.gs C))) _ TOP; rw [e₁, em]; exact hS)
    (by show ColoredGraphAt x₁.mem (x₁.regs (gQ C (GramQueryW.gt C))) _ TOP; rw [e₂, em]; exact hT)
    (by show x₁.regs (gQ C (GramQueryW.gs C)) + _ ≤ x₁.regs (gQ C (GramQueryW.gt C))
        rw [e₁, e₂]; exact hST)
    (by intro i; show x₁.mem (x₁.regs (gQ C (GramQueryW.colp C)) + i) = _; rw [e₃, em]; exact hcol i)
    hι
    (by show x₁.regs (gQ C (GramQueryW.colp C)) + A ≤ x₁.regs (gQ C (GramQueryW.gs C))
        rw [e₃, e₁]; exact hcolb)
    (by intro i; show x₁.mem (x₁.regs (gQ C (GramQueryW.taup C)) + i) = _; rw [e₄, em]; exact htau i)
    (by show x₁.regs (gQ C (GramQueryW.taup C)) + A ≤ x₁.regs (gQ C (GramQueryW.gs C))
        rw [e₄, e₁]; exact htaub)
    hfit) renamed hinj with z ⟨⟨hflag, hS', hT', hlow, -, -, -, -, -, -, -, -⟩, hout⟩
  refine ⟨by omega, hflag, ?_, ?_, ?_, fun q hq => ?_⟩
  · rw [e₁] at hS'; exact hS'
  · rw [e₂] at hT'; exact hT'
  · intro a ha; rw [hlow a (by rw [e₁]; exact ha), em]
  · rw [hout q (gQ_ne C hq)]; subst hx₁; wram_simp

/-! #### Words of the search state -/

/-- The individualization colors of `P` as a total function of the point number. -/
def cc (A : ℕ) (P : List (Fin A)) (i : ℕ) : ℕ := if h : i < A then indivColor P ⟨i, h⟩ else 0

theorem cc_of_lt {A : ℕ} (P : List (Fin A)) (i : Fin A) : cc A P i = indivColor P i := by
  simp [cc]

/-- The colors after the point `kk`, from those before. -/
theorem cc_cons {A : ℕ} (P : List (Fin A)) (kk : Fin A) {j : ℕ} (hj : j < A) :
    cc A (kk :: P) j = if j = kk then 1 else if cc A P j = 0 then 0 else cc A P j + 1 := by
  simp only [cc, hj, ↓reduceDIte]
  rw [GramShell.indivColor_cons]
  simp [Fin.ext_iff]

theorem cc_le {A : ℕ} (P : List (Fin A)) (j : ℕ) : cc A P j ≤ P.length := by
  unfold cc
  split_ifs
  · exact GramShell.indivColor_le_length _ _
  · exact Nat.zero_le _

/-! #### The colors after the next point -/

/-- The color of point `i` after the point `k`: `1` for `k`, `c + 1` for an earlier one. -/
def col2Val (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let i := ri C; let t := rt C; let u := ru C; let k := rk C; let one := one C
  let zero := zero C
  ram[ if i = k then [ u ← one ] else [ if t = zero then [ u ← zero ] else [ u ← t + one ] ] ]

/-- One color after the point `k`. -/
def col2Body (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let colA := colA C; let colB := colB C; let i := ri C; let t := rt C; let s := rs C
  let u := ru C; let one := one C
  ram[ t ← colA + i; t ← *t; ⟪col2Val C⟫; s ← colB + i; *s ← u; i ← i + one ]

theorem col2Val_exec (C : GraphIsoCode O) {w j kk c : ℕ} (y : Data (C.r + 60))
    (hi : y.regs (ri C) = j) (hk : y.regs (rk C) = kk) (ht : y.regs (rt C) = c)
    (hone : y.regs (one C) = 1) (hzero : y.regs (zero C) = 0) (hfit : Fits w (c + 1)) :
    ∃ z, ExecWithin w (col2Val C) y z 5 ∧
      z.regs (ru C) = (if j = kk then 1 else if c = 0 then 0 else c + 1) ∧ z.mem = y.mem ∧
      ∀ q, q ≠ ru C → z.regs q = y.regs q := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold col2Val
  dsimp only
  wram_exec [hi, hk, ht, hone, hzero]
  all_goals refine ⟨?_, rfl, fun q hq => by wram_simp⟩
  all_goals wram_simp
  all_goals (split_ifs; omega)

/-- The invariant of the color loop after `j` points. -/
def Col2Inv (C : GraphIsoCode O) (m₀ : ℕ → ℕ) {A : ℕ} (P : List (Fin A)) (kk : Fin A) (f : ℕ)
    (j : ℕ) (y : Data (C.r + 60)) : Prop :=
  y.regs (colA C) = f ∧ y.regs (colB C) = f + A ∧ y.regs (rk C) = kk ∧ y.regs (one C) = 1 ∧
    y.regs (zero C) = 0 ∧ (∀ i < j, y.mem (f + A + i) = cc A (kk :: P) i) ∧
    ∀ a, ¬(f + A ≤ a ∧ a < f + A + j) → y.mem a = m₀ a

theorem col2_step (C : GraphIsoCode O) {w f A : ℕ} {m₀ : ℕ → ℕ} {P : List (Fin A)} {kk : Fin A}
    (hcol : ∀ i < A, m₀ (f + i) = cc A P i) (hP : P.length < A) (hfit : Fits w (f + 2 * A))
    (y : Data (C.r + 60)) (hy : Col2Inv C m₀ P kk f (y.regs (ri C)) y)
    (hlt : y.regs (ri C) < A) :
    ∃ z, ExecWithin w (col2Body C) y z 10 ∧ Col2Inv C m₀ P kk f (y.regs (ri C) + 1) z ∧
      z.regs (ri C) = y.regs (ri C) + 1 := by
  obtain ⟨g_ca, g_cb, g_k, g_one, g_zero, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs (ri C) = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hread : y.mem (f + j) = cc A P j := by rw [hrest _ (by omega)]; exact hcol j hlt
  have hcle := cc_le P j
  have f₁ : Fits w (f + j) := hfit.of_le (by omega)
  have f₂ : Fits w (cc A P j + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (f + A + j) := hfit.of_le (by omega)
  have f₄ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold col2Body
  dsimp only
  wram_exec [g_ca, hj, hread]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨z₁, hz₁, hu, hm, hregs⟩ := col2Val_exec C (j := j) (kk := kk) (c := cc A P j) x₁
    (by subst hx₁; wram_simp [hj]) (by subst hx₁; wram_simp [g_k])
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [g_one]) (by subst hx₁; wram_simp [g_zero])
    f₂
  have hval : (if j = (kk : ℕ) then 1 else if cc A P j = 0 then 0 else cc A P j + 1) =
      cc A (kk :: P) j := (cc_cons P kk hlt).symm
  rw [hval] at hu
  have p_cb : z₁.regs (colB C) = f + A := by
    rw [hregs _ (by simp [Fin.ext_iff, colB, ru])]; subst hx₁; wram_simp [g_cb]
  have p_i : z₁.regs (ri C) = j := by
    rw [hregs _ (by simp [Fin.ext_iff, ri, ru])]; subst hx₁; wram_simp [hj]
  have p_one : z₁.regs (one C) = 1 := by
    rw [hregs _ (by simp [Fin.ext_iff, one, ru])]; subst hx₁; wram_simp [g_one]
  have p_ca : z₁.regs (colA C) = f := by
    rw [hregs _ (by simp [Fin.ext_iff, colA, ru])]; subst hx₁; wram_simp [g_ca]
  have p_k : z₁.regs (rk C) = kk := by
    rw [hregs _ (by simp [Fin.ext_iff, rk, ru])]; subst hx₁; wram_simp [g_k]
  have p_zero : z₁.regs (zero C) = 0 := by
    rw [hregs _ (by simp [Fin.ext_iff, zero, ru])]; subst hx₁; wram_simp [g_zero]
  have em : x₁.mem = y.mem := by subst hx₁; rfl
  obtain ⟨hc', -⟩ := prefix_write_step (e := cc A (kk :: P)) (m := z₁.mem) (m₀ := m₀)
    (d := f + A) (j := j) (fun i hi => by rw [hm, em]; exact hdone i hi)
    (fun a ha => by rw [hm, em]; exact hrest a ha) rfl
  refine WP.of_execWithin hz₁ ?_
  wram_exec [p_cb, p_i, hu, p_one]
  refine ⟨?_, by wram_simp [p_i]⟩
  unfold Col2Inv
  exact ⟨by wram_simp [p_ca], by wram_simp [p_cb], by wram_simp [p_k], by wram_simp [p_one],
    by wram_simp [p_zero], fun i hi => by wram_simp; exact hc' i hi,
    fun a ha => by
      wram_simp
      rw [hm, em]; exact hrest a (by omega)⟩

/-! #### Swapping two entries of the bijection -/

/-- Swap the entries `k` and `x` of the bijection: the trial bijection `indivMove τ k x`. -/
def swapCode (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let te := taue C; let k := rk C; let x := rx C; let s := rs C; let u := ru C; let v := rv C
  let t := rt C
  ram[ s ← te + k; u ← *s; v ← te + x; t ← *v; *s ← t; *v ← u ]

theorem swapCode_exec (C : GraphIsoCode O) {w TE A : ℕ} {kk xx : Fin A}
    {σ : Equiv.Perm (Fin A)} (y : Data (C.r + 60)) (hte : y.regs (taue C) = TE)
    (hk : y.regs (rk C) = kk) (hx : y.regs (rx C) = xx)
    (hσ : ∀ i : Fin A, y.mem (TE + i) = σ i) (hfit : Fits w (TE + A)) :
    ∃ z, ExecWithin w (swapCode C) y z 6 ∧
      (∀ i : Fin A, z.mem (TE + i) = indivMove σ kk xx i) ∧
      (∀ a, (a < TE ∨ TE + A ≤ a) → z.mem a = y.mem a) ∧
      ∀ q, q ≠ rs C → q ≠ ru C → q ≠ rv C → q ≠ rt C → z.regs q = y.regs q := by
  have f₁ : Fits w (TE + kk) := hfit.of_le (by have := kk.2; omega)
  have f₂ : Fits w (TE + xx) := hfit.of_le (by have := xx.2; omega)
  have r₁ := hσ kk
  have r₂ := hσ xx
  unfold swapCode
  dsimp only
  wram_exec [hte, hk, hx, r₁, r₂]
  refine ⟨fun i => ?_, fun a ha => ?_, fun q h₁ h₂ h₃ h₄ => by wram_simp⟩
  · simp only [Data.write_mem, Data.set_mem]
    show Function.update (Function.update y.mem (TE + kk) (σ xx)) (TE + xx) (σ kk) (TE + i) =
      (σ (Equiv.swap kk xx i) : ℕ)
    by_cases hix : i = xx
    · subst hix; rw [Function.update_self, Equiv.swap_apply_right]
    · have h₁ : TE + (i : ℕ) ≠ TE + xx := by intro h; exact hix (Fin.ext (by omega))
      rw [Function.update_of_ne h₁]
      by_cases hik : i = kk
      · subst hik; rw [Function.update_self, Equiv.swap_apply_left]
      · have h₂ : TE + (i : ℕ) ≠ TE + kk := by intro h; exact hik (Fin.ext (by omega))
        rw [Function.update_of_ne h₂, Equiv.swap_apply_of_ne_of_ne hik hix, hσ i]
  · have h₁ : a ≠ TE + kk := by have := kk.2; omega
    have h₂ : a ≠ TE + xx := by have := xx.2; omega
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁]

end IndivSearchW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace IndivSearchW

open Algorithm

variable {O : GraphIsoOracle}

/-! #### The fixed part of the state -/

/-- The own registers that the levels never write (all but `rk, …, rv`). -/
def IsConst (C : GraphIsoCode O) (q : Fin (C.r + 60)) : Prop :=
  C.r + 30 ≤ q.val ∧ (q.val < C.r + 49 ∨ C.r + 58 ≤ q.val)

theorem IsConst.ne {C : GraphIsoCode O} {q : Fin (C.r + 60)} (hq : IsConst C q) :
    q ≠ rk C ∧ q ≠ rx C ∧ q ≠ fd C ∧ q ≠ failed C ∧ q ≠ ri C ∧ q ≠ rt C ∧ q ≠ rs C ∧
      q ≠ ru C ∧ q ≠ rv C := by
  obtain ⟨-, h⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
    simp [rk, rx, fd, failed, ri, rt, rs, ru, rv] at h

theorem IsConst.bank {C : GraphIsoCode O} {q : Fin (C.r + 60)} (hq : IsConst C q) :
    (∀ j, gQ C j ≠ q) ∧ ∀ j, gG C j ≠ q :=
  ⟨gQ_ne C hq.1, gG_ne C hq.1⟩

/-- The registers fixed during the levels. -/
def Regs (C : GraphIsoCode O) (w f A GS GT TOP : ℕ) (y : Data (C.r + 60)) : Prop :=
  y.regs (na C) = A ∧ y.regs (colA C) = f ∧ y.regs (colB C) = f + A ∧
    y.regs (taue C) = f + 2 * A + 1 ∧ y.regs (gS C) = GS ∧ y.regs (gT C) = GT ∧
    y.regs (top C) = TOP ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
    y.regs (one C) = 1 ∧ y.regs (zero C) = 0 ∧ y.regs (tau C) = f + 2 * A

theorem isConst_na (C : GraphIsoCode O) : IsConst C (na C) := ⟨by simp [na], by simp [na]⟩
theorem isConst_colA (C : GraphIsoCode O) : IsConst C (colA C) := ⟨by simp [colA], by simp [colA]⟩
theorem isConst_colB (C : GraphIsoCode O) : IsConst C (colB C) := ⟨by simp [colB], by simp [colB]⟩
theorem isConst_taue (C : GraphIsoCode O) : IsConst C (taue C) := ⟨by simp [taue], by simp [taue]⟩
theorem isConst_tau (C : GraphIsoCode O) : IsConst C (tau C) := ⟨by simp [tau], by simp [tau]⟩
theorem isConst_gS (C : GraphIsoCode O) : IsConst C (gS C) := ⟨by simp [gS], by simp [gS]⟩
theorem isConst_gT (C : GraphIsoCode O) : IsConst C (gT C) := ⟨by simp [gT], by simp [gT]⟩
theorem isConst_top (C : GraphIsoCode O) : IsConst C (top C) := ⟨by simp [top], by simp [top]⟩
theorem isConst_beta (C : GraphIsoCode O) : IsConst C (beta C) := ⟨by simp [beta], by simp [beta]⟩
theorem isConst_half (C : GraphIsoCode O) : IsConst C (half C) := ⟨by simp [half], by simp [half]⟩
theorem isConst_one (C : GraphIsoCode O) : IsConst C (one C) := ⟨by simp [one], by simp [one]⟩
theorem isConst_zero (C : GraphIsoCode O) : IsConst C (zero C) := ⟨by simp [zero], by simp [zero]⟩
theorem isConst_pcs (C : GraphIsoCode O) : IsConst C (pcs C) := ⟨by simp [pcs], by simp [pcs]⟩
theorem isConst_pct (C : GraphIsoCode O) : IsConst C (pct C) := ⟨by simp [pct], by simp [pct]⟩
theorem isConst_pc0 (C : GraphIsoCode O) : IsConst C (pc0 C) := ⟨by simp [pc0], by simp [pc0]⟩
theorem isConst_pt0 (C : GraphIsoCode O) : IsConst C (pt0 C) := ⟨by simp [pt0], by simp [pt0]⟩
theorem isConst_k0 (C : GraphIsoCode O) : IsConst C (k0 C) := ⟨by simp [k0], by simp [k0]⟩
theorem isConst_dinit (C : GraphIsoCode O) : IsConst C (dinit C) :=
  ⟨by simp [dinit], by simp [dinit]⟩
theorem isConst_frontier (C : GraphIsoCode O) : IsConst C (frontier C) :=
  ⟨by simp [frontier], by simp [frontier]⟩

theorem Regs.congr {C : GraphIsoCode O} {w f A GS GT TOP : ℕ} {y z : Data (C.r + 60)}
    (h : Regs C w f A GS GT TOP y) (hz : ∀ q, IsConst C q → z.regs q = y.regs q) :
    Regs C w f A GS GT TOP z := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := h
  exact ⟨by rw [hz _ (isConst_na C), h₁], by rw [hz _ (isConst_colA C), h₂],
    by rw [hz _ (isConst_colB C), h₃], by rw [hz _ (isConst_taue C), h₄],
    by rw [hz _ (isConst_gS C), h₅], by rw [hz _ (isConst_gT C), h₆],
    by rw [hz _ (isConst_top C), h₇], by rw [hz _ (isConst_beta C), h₈],
    by rw [hz _ (isConst_half C), h₉], by rw [hz _ (isConst_one C), h₁₀],
    by rw [hz _ (isConst_zero C), h₁₁], by rw [hz _ (isConst_tau C), h₁₂]⟩

/-- The memory of the search: as `m₀` below `f`, the header `A` of the bijection, and the two Gram
graphs with some individualizations. -/
def Mem (m₀ : ℕ → ℕ) (f A : ℕ) (vals : List ℚ) (Γ Γ' : Fin A → Fin A → ℚ) (GS GT TOP : ℕ)
    (m : ℕ → ℕ) : Prop :=
  (∀ a < f, m a = m₀ a) ∧ m (f + 2 * A) = A ∧
    (∃ ι₁, ColoredGraphAt m GS (gramGraph vals Γ ι₁) TOP) ∧
    ∃ ι₂, ColoredGraphAt m GT (gramGraph vals Γ' ι₂) TOP

theorem Mem.frame {m₀ m m' : ℕ → ℕ} {f A : ℕ} {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ}
    {GS GT TOP : ℕ} (h : Mem m₀ f A vals Γ Γ' GS GT TOP m) (_hGS : f + 2 * A < GS)
    (hGT : GS ≤ GT) (hm : ∀ a, (a < f ∨ a = f + 2 * A ∨ GS ≤ a) → m' a = m a) :
    Mem m₀ f A vals Γ Γ' GS GT TOP m' := by
  obtain ⟨h₁, h₂, ⟨ι₁, h₃⟩, ⟨ι₂, h₄⟩⟩ := h
  exact ⟨fun a ha => by rw [hm a (Or.inl ha), h₁ a ha],
    by rw [hm _ (Or.inr (Or.inl rfl)), h₂],
    ⟨ι₁, h₃.frame fun a ha _ => hm a (Or.inr (Or.inr ha))⟩,
    ⟨ι₂, h₄.frame fun a ha _ => hm a (Or.inr (Or.inr (by omega)))⟩⟩

/-- The geometry of the work area: the colors at `f`, `f + A`, the bijection at `f + 2A`, the
graphs at `GS = f + 3A + 1` and `GT = GS + gsize A`, the end `TOP = GT + gsize A`. -/
def Geom (f A GS GT TOP : ℕ) : Prop :=
  GS = f + 3 * A + 1 ∧ GT = GS + GramGraphW.gsize A ∧ TOP = GT + GramGraphW.gsize A

theorem geom_frame {f A GS a : ℕ} (hGS : GS = f + 3 * A + 1)
    (ha : a < f ∨ a = f + 2 * A ∨ GS ≤ a) : a < f + 2 * A + 1 ∨ f + 2 * A + 1 + A ≤ a := by
  omega

/-! #### One trial of a candidate -/

/-- Try the candidate `x`: swap the entries `k`, `x`, query, and swap back unless accepted. -/
def trial (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let t := rt C; let fd := fd C; let one := one C; let qf := qFlag C
  ram[ ⟪swapCode C⟫; ⟪query C (colB C) (taue C)⟫; t ← qf;
    if t = one then [ fd ← one ] else [ ⟪swapCode C⟫ ] ]

set_option maxHeartbeats 1000000 in
/-- **One trial.** With the colors `cc (k :: P)` in `colB` and the bijection `τ` at `taue`, the
trial sets `fd` to `1` and leaves `indivMove τ k x` if the query accepts it, and otherwise leaves
`fd` and `τ` unchanged. -/
theorem trial_exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (C.r + 60))
    {f A GS GT TOP : ℕ} {m₀ : ℕ → ℕ} {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ}
    {P' : List (Fin A)} {τ : Equiv.Perm (Fin A)} {kk xx : Fin A}
    (hR : Regs C w f A GS GT TOP y) (hG : Geom f A GS GT TOP)
    (hM : Mem m₀ f A vals Γ Γ' GS GT TOP y.mem)
    (hk : y.regs (rk C) = kk) (hx : y.regs (rx C) = xx)
    (hcolB : ∀ i < A, y.mem (f + A + i) = cc A P' i) (hP' : P'.length ≤ A)
    (hτ : ∀ i : Fin A, y.mem (f + 2 * A + 1 + i) = τ i)
    (hfit : Fits w (TOP + GramQueryW.callBound C A)) :
    ∃ z, ExecWithin w (trial C) y z (GramQueryW.time C A + 23) ∧
      z.regs (fd C) =
        (if GramShell.queryF O vals Γ Γ' P' (indivMove τ kk xx) then 1 else y.regs (fd C)) ∧
      (∀ i : Fin A, z.mem (f + 2 * A + 1 + i) =
        (if GramShell.queryF O vals Γ Γ' P' (indivMove τ kk xx) then indivMove τ kk xx i
          else τ i)) ∧
      (∀ a < f + 2 * A + 1, z.mem a = y.mem a) ∧ Mem m₀ f A vals Γ Γ' GS GT TOP z.mem ∧
      (∀ q, IsConst C q → z.regs q = y.regs q) ∧ z.regs (rk C) = kk ∧ z.regs (rx C) = xx ∧
      z.regs (failed C) = y.regs (failed C) := by
  obtain ⟨g_na, g_ca, g_cb, g_te, g_gs, g_gt, g_top, g_beta, g_half, g_one, g_zero, -⟩ := hR
  obtain ⟨hGS, hGT, hTOP⟩ := hG
  have hgsz : GramGraphW.gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
  have fTE : Fits w (f + 2 * A + 1 + A) := hfit.of_le (by omega)
  -- the first swap
  obtain ⟨z₁, hz₁, hτ₁, hfr₁, hreg₁⟩ := swapCode_exec C (TE := f + 2 * A + 1) (σ := τ) y g_te hk hx
    hτ fTE
  have hM₁ : Mem m₀ f A vals Γ Γ' GS GT TOP z₁.mem :=
    hM.frame (by omega) (by omega) fun a ha => hfr₁ a (by omega)
  have hR₁ : ∀ q, IsConst C q → z₁.regs q = y.regs q := fun q hq => by
    obtain ⟨-, -, -, -, -, n₁, n₂, n₃, n₄⟩ := hq.ne
    exact hreg₁ q n₂ n₃ n₄ n₁
  have z₁na : z₁.regs (na C) = A := by rw [hR₁ _ (isConst_na C), g_na]
  have z₁cb : z₁.regs (colB C) = f + A := by rw [hR₁ _ (isConst_colB C), g_cb]
  have z₁te : z₁.regs (taue C) = f + 2 * A + 1 := by rw [hR₁ _ (isConst_taue C), g_te]
  have z₁gs : z₁.regs (gS C) = GS := by rw [hR₁ _ (isConst_gS C), g_gs]
  have z₁gt : z₁.regs (gT C) = GT := by rw [hR₁ _ (isConst_gT C), g_gt]
  have z₁top : z₁.regs (top C) = TOP := by rw [hR₁ _ (isConst_top C), g_top]
  have z₁beta : z₁.regs (beta C) = radix w := by rw [hR₁ _ (isConst_beta C), g_beta]
  have z₁half : z₁.regs (half C) = w / 2 := by rw [hR₁ _ (isConst_half C), g_half]
  have z₁one : z₁.regs (one C) = 1 := by rw [hR₁ _ (isConst_one C), g_one]
  obtain ⟨-, -, ⟨ι₁, hS₁⟩, ⟨ι₂, hT₁⟩⟩ := hM₁
  -- the query
  obtain ⟨z₂, hz₂, hflag₂, hS₂, hT₂, hlow₂, hreg₂⟩ := query_exec C hw z₁ (cp := colB C)
    (tp := taue C) (by simp [colB]) (by simp [taue]) (vals := vals) (Γ := Γ) (Γ' := Γ')
    (ι₁ := ι₁) (ι₂ := ι₂) (ι := indivColor P') (τ := indivMove τ kk xx)
    z₁na z₁beta z₁half z₁gs z₁gt z₁top hS₁ hT₁ (by omega)
    (fun i => by
      rw [z₁cb, hfr₁ _ (by have := i.2; omega), hcolB i i.2, cc_of_lt])
    (fun i => (GramShell.indivColor_le_length P' i).trans hP')
    (by rw [z₁cb]; omega)
    (fun i => by rw [z₁te]; exact hτ₁ i)
    (by rw [z₁te]; omega) hfit
  have hflag' : z₂.regs (qFlag C) =
      (GramShell.queryF O vals Γ Γ' P' (indivMove τ kk xx)).toNat := hflag₂
  have hlowy : ∀ a < f + 2 * A + 1, z₂.mem a = y.mem a := fun a ha => by
    rw [hlow₂ a (by omega), hfr₁ a (by omega)]
  have hτ₂ : ∀ i : Fin A, z₂.mem (f + 2 * A + 1 + i) = indivMove τ kk xx i := fun i => by
    rw [hlow₂ _ (by have := i.2; omega), hτ₁ i]
  have hM₂ : Mem m₀ f A vals Γ Γ' GS GT TOP z₂.mem := by
    obtain ⟨hM₀, hMh, -, -⟩ := hM
    exact ⟨fun a ha => by rw [hlowy a (by omega), hM₀ a ha],
      by rw [hlowy _ (by omega), hMh], ⟨_, hS₂⟩, ⟨_, hT₂⟩⟩
  have hR₂ : ∀ q, IsConst C q → z₂.regs q = y.regs q := fun q hq => by
    rw [hreg₂ q hq.1, hR₁ q hq]
  have own : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → q ≠ rs C → q ≠ ru C → q ≠ rv C →
      q ≠ rt C → z₂.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [hreg₂ q hq, hreg₁ q h₁ h₂ h₃ h₄]
  have z₂one : z₂.regs (one C) = 1 := by rw [hR₂ _ (isConst_one C), g_one]
  have z₂k : z₂.regs (rk C) = kk := by
    rw [own _ (by simp [rk]) (by simp [Fin.ext_iff, rk, rs]) (by simp [Fin.ext_iff, rk, ru])
      (by simp [Fin.ext_iff, rk, rv]) (by simp [Fin.ext_iff, rk, rt]), hk]
  have z₂x : z₂.regs (rx C) = xx := by
    rw [own _ (by simp [rx]) (by simp [Fin.ext_iff, rx, rs]) (by simp [Fin.ext_iff, rx, ru])
      (by simp [Fin.ext_iff, rx, rv]) (by simp [Fin.ext_iff, rx, rt]), hx]
  have z₂fd : z₂.regs (fd C) = y.regs (fd C) := own _ (by simp [fd])
    (by simp [Fin.ext_iff, fd, rs]) (by simp [Fin.ext_iff, fd, ru])
    (by simp [Fin.ext_iff, fd, rv]) (by simp [Fin.ext_iff, fd, rt])
  have z₂fail : z₂.regs (failed C) = y.regs (failed C) := own _ (by simp [failed])
    (by simp [Fin.ext_iff, failed, rs]) (by simp [Fin.ext_iff, failed, ru])
    (by simp [Fin.ext_iff, failed, rv]) (by simp [Fin.ext_iff, failed, rt])
  have z₂te : z₂.regs (taue C) = f + 2 * A + 1 := by rw [hR₂ _ (isConst_taue C), g_te]
  unfold trial
  dsimp only
  wram_exec
  refine WP.of_execWithin hz₁ ?_
  wram_exec
  refine WP.of_execWithin hz₂ ?_
  by_cases hb : GramShell.queryF O vals Γ Γ' P' (indivMove τ kk xx) = true
  · rw [hb] at hflag'
    simp only [Bool.toNat_true] at hflag'
    wram_exec [hflag', z₂one]
    refine ⟨?_, fun i => ?_, fun a ha => ?_, ?_, fun q hq => ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [ite_eq_left hb]
    · wram_simp; rw [ite_eq_left hb]; exact hτ₂ i
    · wram_simp; exact hlowy a ha
    · wram_simp; exact hM₂
    · obtain ⟨m₁, -, m₃, -, -, m₆, -, -, -⟩ := hq.ne
      wram_simp; exact hR₂ q hq
    · wram_simp [z₂k]
    · wram_simp [z₂x]
    · wram_simp [z₂fail]
  · have hb' : GramShell.queryF O vals Γ Γ' P' (indivMove τ kk xx) = false := by simpa using hb
    rw [hb'] at hflag'
    simp only [Bool.toNat_false] at hflag'
    wram_exec [hflag', z₂one]
    refine WP.name fun z₃ hz₃ => ?_
    have z₃te : z₃.regs (taue C) = f + 2 * A + 1 := by subst hz₃; wram_simp [z₂te]
    have z₃k : z₃.regs (rk C) = kk := by subst hz₃; wram_simp [z₂k]
    have z₃x : z₃.regs (rx C) = xx := by subst hz₃; wram_simp [z₂x]
    have z₃fd : z₃.regs (fd C) = y.regs (fd C) := by subst hz₃; wram_simp [z₂fd]
    have z₃fail : z₃.regs (failed C) = y.regs (failed C) := by subst hz₃; wram_simp [z₂fail]
    have z₃c : ∀ q, IsConst C q → z₃.regs q = y.regs q := by
      intro q hq
      have m₆ : q ≠ rt C := hq.ne.2.2.2.2.2.1
      subst hz₃; wram_simp; exact hR₂ q hq
    have z₃m : z₃.mem = z₂.mem := by subst hz₃; rfl
    obtain ⟨z₄, hz₄, hτ₄, hfr₄, hreg₄⟩ := swapCode_exec C (TE := f + 2 * A + 1)
      (σ := indivMove τ kk xx) z₃ z₃te z₃k z₃x (fun i => by rw [z₃m]; exact hτ₂ i) fTE
    refine WP.of_execWithin hz₄ ⟨by omega, ?_, fun i => ?_, fun a ha => ?_, ?_, fun q hq => ?_,
      ?_, ?_, ?_⟩
    · rw [ite_eq_right hb, hreg₄ _ (by simp [Fin.ext_iff, fd, rs])
        (by simp [Fin.ext_iff, fd, ru]) (by simp [Fin.ext_iff, fd, rv])
        (by simp [Fin.ext_iff, fd, rt]), z₃fd]
    · rw [ite_eq_right hb, hτ₄ i]
      simp [indivMove, Equiv.swap_apply_self]
    · rw [hfr₄ a (Or.inl ha), z₃m, hlowy a ha]
    · exact hM₂.frame (by omega) (by omega) fun a ha => by
        rw [hfr₄ a (geom_frame hGS ha), z₃m]
    · obtain ⟨-, -, -, -, -, m₆, m₇, m₈, m₉⟩ := hq.ne
      rw [hreg₄ q m₇ m₈ m₉ m₆, z₃c q hq]
    · rw [hreg₄ _ (by simp [Fin.ext_iff, rk, rs]) (by simp [Fin.ext_iff, rk, ru])
        (by simp [Fin.ext_iff, rk, rv]) (by simp [Fin.ext_iff, rk, rt]), z₃k]
    · rw [hreg₄ _ (by simp [Fin.ext_iff, rx, rs]) (by simp [Fin.ext_iff, rx, ru])
        (by simp [Fin.ext_iff, rx, rv]) (by simp [Fin.ext_iff, rx, rt]), z₃x]
    · rw [hreg₄ _ (by simp [Fin.ext_iff, failed, rs]) (by simp [Fin.ext_iff, failed, ru])
        (by simp [Fin.ext_iff, failed, rv]) (by simp [Fin.ext_iff, failed, rt]), z₃fail]

/-! #### The candidates of a level -/

/-- The test of the candidate `x` at level `kk`: not individualized, and accepted by the query. -/
def pF (O : GraphIsoOracle) (vals : List ℚ) {A : ℕ} (Γ Γ' : Fin A → Fin A → ℚ)
    (P : List (Fin A)) (τ : Equiv.Perm (Fin A)) (kk x : Fin A) : Bool :=
  decide (x ∉ P) && GramShell.queryF O vals Γ Γ' (kk :: P) (indivMove τ kk x)

/-- The bijection after the candidates found so far. -/
def tauOf {A : ℕ} (τ : Equiv.Perm (Fin A)) (kk : Fin A) : Option (Fin A) → Equiv.Perm (Fin A)
  | none => τ
  | some x => indivMove τ kk x

/-- The found flag after the candidates found so far. -/
def fdOf {A : ℕ} : Option (Fin A) → ℕ
  | none => 0
  | some _ => 1

/-- One candidate: try it if no candidate was accepted yet and it is not individualized. -/
def candBody (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let fd := fd C; let zero := zero C; let colA := colA C; let x := rx C; let t := rt C
  let one := one C
  ram[ if fd = zero then [
      t ← colA + x; t ← *t;
      if t = zero then [ ⟪trial C⟫ ] else [ t ← t ]
    ] else [ t ← t ];
    x ← x + one ]

/-- The invariant of the candidate loop of level `kk` after `j` candidates. -/
def CandInv (C : GraphIsoCode O) (w f A GS GT TOP : ℕ) (m₀ : ℕ → ℕ) (vals : List ℚ)
    (Γ Γ' : Fin A → Fin A → ℚ) (P : List (Fin A)) (τ : Equiv.Perm (Fin A)) (kk : Fin A)
    (j : ℕ) (y : Data (C.r + 60)) : Prop :=
  Regs C w f A GS GT TOP y ∧ Mem m₀ f A vals Γ Γ' GS GT TOP y.mem ∧ y.regs (rk C) = kk ∧
    y.regs (failed C) = 0 ∧ (∀ i < A, y.mem (f + i) = cc A P i) ∧
    (∀ i < A, y.mem (f + A + i) = cc A (kk :: P) i) ∧
    y.regs (fd C) = fdOf (((List.finRange A).take j).find? (pF O vals Γ Γ' P τ kk)) ∧
    ∀ i : Fin A, y.mem (f + 2 * A + 1 + i) =
      tauOf τ kk (((List.finRange A).take j).find? (pF O vals Γ Γ' P τ kk)) i

set_option maxHeartbeats 1000000 in
/-- One candidate. -/
theorem cand_step (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) {f A GS GT TOP : ℕ}
    {m₀ : ℕ → ℕ} {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {P : List (Fin A)}
    {τ : Equiv.Perm (Fin A)} {kk : Fin A} (hG : Geom f A GS GT TOP) (hP : P.length < A)
    (hfit : Fits w (TOP + GramQueryW.callBound C A))
    (y : Data (C.r + 60)) (hy : CandInv C w f A GS GT TOP m₀ vals Γ Γ' P τ kk (y.regs (rx C)) y)
    (hlt : y.regs (rx C) < A) :
    ∃ z, ExecWithin w (candBody C) y z (GramQueryW.time C A + 28) ∧
      CandInv C w f A GS GT TOP m₀ vals Γ Γ' P τ kk (y.regs (rx C) + 1) z ∧
      z.regs (rx C) = y.regs (rx C) + 1 := by
  obtain ⟨hR, hM, g_k, g_fail, hcolA, hcolB, g_fd, hτ⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs (rx C) = j := ⟨_, rfl⟩
  rw [hj] at g_fd hτ hlt ⊢
  have hR' := hR
  obtain ⟨g_na, g_ca, g_cb, g_te, g_gs, g_gt, g_top, g_beta, g_half, g_one, g_zero, -⟩ := hR'
  obtain ⟨hGS, hGT, hTOP⟩ := hG
  set xx : Fin A := ⟨j, hlt⟩ with hxx
  have hjl : j < (List.finRange A).length := by simp [hlt]
  have hstep := GramShell.find?_take_succ (pF O vals Γ Γ' P τ kk) (List.finRange A) hjl
  have hget : (List.finRange A)[j] = xx := by simp [hxx]
  rw [hget] at hstep
  have f₁ : Fits w (f + j) := hfit.of_le (by omega)
  have f₂ : Fits w (j + 1) := hfit.of_le (by omega)
  have hcj : y.mem (f + j) = cc A P j := hcolA j hlt
  rcases hF : ((List.finRange A).take j).find? (pF O vals Γ Γ' P τ kk) with _ | y₀
  · -- no candidate accepted yet
    rw [hF] at g_fd hτ hstep
    simp only [fdOf] at g_fd
    simp only [tauOf] at hτ
    simp only [Option.none_or] at hstep
    by_cases hin : xx ∈ P
    · -- `x` is individualized: skip it
      have hc0 : cc A P j ≠ 0 := by
        rw [show j = (xx : ℕ) from rfl, cc_of_lt]
        exact fun h => (GramShell.indivColor_eq_zero_iff P xx).1 h hin
      have hpx : pF O vals Γ Γ' P τ kk xx = false := by simp [pF, hin]
      rw [hpx] at hstep
      simp only [Bool.false_eq_true, ite_false] at hstep
      unfold candBody
      dsimp only
      wram_exec [g_fd, g_zero, g_ca, hj, hcj, g_one]
      refine ⟨?_, by wram_simp⟩
      refine ⟨hR.congr fun q hq => ?_, by wram_simp; exact hM, by wram_simp [g_k],
        by wram_simp [g_fail], fun i hi => by wram_simp; exact hcolA i hi,
        fun i hi => by wram_simp; exact hcolB i hi, ?_, fun i => ?_⟩
      · obtain ⟨-, n₂, -, -, -, n₆, -, -, -⟩ := hq.ne
        wram_simp
      · wram_simp; rw [hstep]; exact g_fd
      · wram_simp; rw [hstep]; exact hτ i
    · -- `x` is a candidate: try it
      have hc0 : cc A P j = 0 := by
        rw [show j = (xx : ℕ) from rfl, cc_of_lt]
        exact (GramShell.indivColor_eq_zero_iff P xx).2 hin
      have hpx : pF O vals Γ Γ' P τ kk xx =
          GramShell.queryF O vals Γ Γ' (kk :: P) (indivMove τ kk xx) := by simp [pF, hin]
      rw [hpx] at hstep
      unfold candBody
      dsimp only
      wram_exec [g_fd, g_zero, g_ca, hj, hcj, hc0]
      refine WP.name fun y₁ hy₁ => ?_
      have hR₁ : Regs C w f A GS GT TOP y₁ := hR.congr fun q hq => by
        obtain ⟨-, -, -, -, -, n₆, -, -, -⟩ := hq.ne
        subst hy₁; wram_simp
      have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
      obtain ⟨y₂, hy₂, hfd₂, hτ₂, hlow₂, hM₂, hc₂, hk₂, hx₂, hfail₂⟩ :=
        trial_exec C hw y₁ (P' := kk :: P) (τ := τ) (kk := kk) (xx := xx) hR₁
          ⟨hGS, hGT, hTOP⟩ (hm₁ ▸ hM) (by subst hy₁; wram_simp [g_k])
          (by subst hy₁; wram_simp [hj]; rfl) (fun i hi => by rw [hm₁]; exact hcolB i hi)
          (by simp; omega) (fun i => by rw [hm₁]; exact hτ i) hfit
      have hfd₁ : y₁.regs (fd C) = 0 := by subst hy₁; wram_simp [g_fd]
      have hfail₁ : y₁.regs (failed C) = 0 := by subst hy₁; wram_simp [g_fail]
      have hone₂ : y₂.regs (one C) = 1 := by
        rw [hc₂ _ (isConst_one C)]; subst hy₁; wram_simp [g_one]
      have hx₂' : y₂.regs (rx C) = j := hx₂
      refine WP.of_execWithin hy₂ ?_
      wram_exec [hx₂', hone₂]
      refine ⟨?_, by wram_simp⟩
      refine ⟨(hR₁.congr hc₂).congr fun q hq => ?_, by wram_simp; exact hM₂,
        by wram_simp [hk₂], by wram_simp [hfail₂, hfail₁],
        fun i hi => by wram_simp; rw [hlow₂ _ (by omega), hm₁]; exact hcolA i hi,
        fun i hi => by wram_simp; rw [hlow₂ _ (by omega), hm₁]; exact hcolB i hi, ?_,
        fun i => ?_⟩
      · obtain ⟨-, n₂, -, -, -, -, -, -, -⟩ := hq.ne
        wram_simp
      · wram_simp
        rw [hfd₂, hfd₁, hstep]
        by_cases hb : GramShell.queryF O vals Γ Γ' (kk :: P) (indivMove τ kk xx) = true
        · simp [hb, fdOf]
        · simp [hb, fdOf]
      · wram_simp
        rw [hτ₂ i, hstep]
        by_cases hb : GramShell.queryF O vals Γ Γ' (kk :: P) (indivMove τ kk xx) = true
        · simp [hb, tauOf]
        · simp [hb, tauOf]
  · -- a candidate was accepted: skip
    rw [hF] at g_fd hτ hstep
    simp only [fdOf] at g_fd
    simp only [tauOf] at hτ
    simp only [Option.some_or] at hstep
    unfold candBody
    dsimp only
    wram_exec [g_fd, g_zero, hj, g_one]
    refine ⟨?_, by wram_simp⟩
    refine ⟨hR.congr fun q hq => ?_, by wram_simp; exact hM, by wram_simp [g_k],
      by wram_simp [g_fail], fun i hi => by wram_simp; exact hcolA i hi,
      fun i hi => by wram_simp; exact hcolB i hi, ?_, fun i => ?_⟩
    · obtain ⟨-, n₂, -, -, -, n₆, -, -, -⟩ := hq.ne
      wram_simp
    · wram_simp; rw [hstep]; exact g_fd
    · wram_simp; rw [hstep]; exact hτ i

end IndivSearchW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace IndivSearchW

open Algorithm

variable {O : GraphIsoOracle}

/-! #### Copies of word arrays -/

/-- Copy the word `i` from `src + i` to `dst + i`. -/
def copyBody (C : GraphIsoCode O) (src dst : Fin (C.r + 60)) : Code .standard (C.r + 60) :=
  let i := ri C; let t := rt C; let s := rs C; let one := one C
  ram[ t ← src + i; t ← *t; s ← dst + i; *s ← t; i ← i + one ]

theorem copyBody_preserves (C : GraphIsoCode O) (src dst q : Fin (C.r + 60)) (h₁ : q ≠ ri C)
    (h₂ : q ≠ rt C) (h₃ : q ≠ rs C) : (copyBody C src dst).Preserves q := by
  simp [copyBody, Code.Preserves, Op.dest, Op.bin, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]

/-- The invariant of a copy loop after `j` words. -/
def CopyInv (C : GraphIsoCode O) (m₀ : ℕ → ℕ) (src dst : Fin (C.r + 60)) (A S D : ℕ) (j : ℕ)
    (y : Data (C.r + 60)) : Prop :=
  y.regs src = S ∧ y.regs dst = D ∧ y.regs (one C) = 1 ∧ y.regs (na C) = A ∧
    (∀ i < j, y.mem (D + i) = m₀ (S + i)) ∧ ∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = m₀ a

theorem copy_step (C : GraphIsoCode O) {w A S D : ℕ} {m₀ : ℕ → ℕ} {src dst : Fin (C.r + 60)}
    (hs₁ : src ≠ ri C) (hs₂ : src ≠ rt C) (hs₃ : src ≠ rs C) (hd₁ : dst ≠ ri C)
    (hd₂ : dst ≠ rt C) (hd₃ : dst ≠ rs C) (hdisj : S + A ≤ D ∨ D + A ≤ S)
    (hfit : Fits w (S + A)) (hfit' : Fits w (D + A))
    (y : Data (C.r + 60)) (hy : CopyInv C m₀ src dst A S D (y.regs (ri C)) y)
    (hlt : y.regs (ri C) < A) :
    ∃ z, ExecWithin w (copyBody C src dst) y z 5 ∧
      CopyInv C m₀ src dst A S D (y.regs (ri C) + 1) z ∧ z.regs (ri C) = y.regs (ri C) + 1 := by
  obtain ⟨g_s, g_d, g_one, g_na, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs (ri C) = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hread : y.mem (S + j) = m₀ (S + j) := hrest _ (by omega)
  have f₁ : Fits w (S + j) := hfit.of_le (by omega)
  have f₂ : Fits w (D + j) := hfit'.of_le (by omega)
  have f₃ : Fits w (j + 1) := hfit.of_le (by omega)
  have hone_ri : one C ≠ ri C := by simp [Fin.ext_iff, one, ri]
  have hone_rt : one C ≠ rt C := by simp [Fin.ext_iff, one, rt]
  have hone_rs : one C ≠ rs C := by simp [Fin.ext_iff, one, rs]
  have hna_ri : na C ≠ ri C := by simp [Fin.ext_iff, na, ri]
  have hna_rt : na C ≠ rt C := by simp [Fin.ext_iff, na, rt]
  have hna_rs : na C ≠ rs C := by simp [Fin.ext_iff, na, rs]
  obtain ⟨hc', -⟩ := prefix_write_step (e := fun i => m₀ (S + i)) (m := y.mem) (m₀ := m₀)
    (d := D) (j := j) hdone hrest rfl
  unfold copyBody
  dsimp only
  wram_exec [g_s, g_d, hj, hread, g_one]
  refine ⟨?_, by wram_simp⟩
  unfold CopyInv
  exact ⟨by wram_simp [g_s], by wram_simp [g_d], by wram_simp [g_one], by wram_simp [g_na],
    fun i hi => by wram_simp; exact hc' i hi,
    fun a ha => by wram_simp; exact hrest a (by omega)⟩

/-- **A copy loop**: the `A` words at `S` are copied to `D`. -/
theorem copy_loop (C : GraphIsoCode O) {w : ℕ} (y : Data (C.r + 60)) {src dst : Fin (C.r + 60)}
    {S D A : ℕ} (hs₁ : src ≠ ri C) (hs₂ : src ≠ rt C) (hs₃ : src ≠ rs C) (hd₁ : dst ≠ ri C)
    (hd₂ : dst ≠ rt C) (hd₃ : dst ≠ rs C) (hsrc : y.regs src = S) (hdst : y.regs dst = D)
    (hone : y.regs (one C) = 1) (hna : y.regs (na C) = A) (hi : y.regs (ri C) = 0)
    (hdisj : S + A ≤ D ∨ D + A ≤ S) (hfit : Fits w (S + A)) (hfit' : Fits w (D + A)) :
    ∃ z, ExecWithin w (.loop (.lt (ri C) (na C)) (copyBody C src dst)) y z (A * (5 + 2) + 2) ∧
      (∀ i < A, z.mem (D + i) = y.mem (S + i)) ∧
      (∀ a, ¬(D ≤ a ∧ a < D + A) → z.mem a = y.mem a) ∧
      ∀ q, q ≠ ri C → q ≠ rt C → q ≠ rs C → z.regs q = y.regs q := by
  have hI₀ : CopyInv C y.mem src dst A S D (y.regs (ri C)) y := by
    rw [hi]
    exact ⟨hsrc, hdst, hone, hna, fun i hi => absurd hi (Nat.not_lt_zero _), fun a _ => rfl⟩
  obtain ⟨z, hz, hI, -⟩ := ExecWithin.loop_count (index := ri C) (limit := na C) (N := A)
    (body := copyBody C src dst) (CopyInv C y.mem src dst A S D) (fun y hy => hy.2.2.2.1)
    (copy_step C hs₁ hs₂ hs₃ hd₁ hd₂ hd₃ hdisj hfit hfit') (by omega) hI₀
  rw [hi, Nat.sub_zero] at hz
  obtain ⟨-, -, -, -, hdone, hrest⟩ := hI
  exact ⟨z, hz, hdone, hrest, fun q h₁ h₂ h₃ =>
    hz.regs_eq (copyBody_preserves C src dst q h₁ h₂ h₃)⟩

/-! #### The colors after the next point, as a loop -/

theorem col2Body_preserves (C : GraphIsoCode O) (q : Fin (C.r + 60)) (h₁ : q ≠ ri C)
    (h₂ : q ≠ rt C) (h₃ : q ≠ rs C) (h₄ : q ≠ ru C) : (col2Body C).Preserves q := by
  simp [col2Body, col2Val, Code.Preserves, Op.dest, Op.bin, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃,
    Ne.symm h₄]

/-- **The colors after the point `kk`**: `colB` receives `cc (kk :: P)`. -/
theorem col2_loop (C : GraphIsoCode O) {w f A : ℕ} (y : Data (C.r + 60)) {P : List (Fin A)}
    {kk : Fin A} (hca : y.regs (colA C) = f) (hcb : y.regs (colB C) = f + A)
    (hk : y.regs (rk C) = kk) (hone : y.regs (one C) = 1) (hzero : y.regs (zero C) = 0)
    (hna : y.regs (na C) = A) (hi : y.regs (ri C) = 0)
    (hcol : ∀ i < A, y.mem (f + i) = cc A P i) (hP : P.length < A) (hfit : Fits w (f + 2 * A)) :
    ∃ z, ExecWithin w (.loop (.lt (ri C) (na C)) (col2Body C)) y z (A * (10 + 2) + 2) ∧
      (∀ i < A, z.mem (f + A + i) = cc A (kk :: P) i) ∧
      (∀ a, ¬(f + A ≤ a ∧ a < f + A + A) → z.mem a = y.mem a) ∧
      ∀ q, q ≠ ri C → q ≠ rt C → q ≠ rs C → q ≠ ru C → z.regs q = y.regs q := by
  have hna_ri : na C ≠ ri C := by simp [Fin.ext_iff, na, ri]
  have hna_rt : na C ≠ rt C := by simp [Fin.ext_iff, na, rt]
  have hna_rs : na C ≠ rs C := by simp [Fin.ext_iff, na, rs]
  have hna_ru : na C ≠ ru C := by simp [Fin.ext_iff, na, ru]
  let I : ℕ → Data (C.r + 60) → Prop := fun j z =>
    Col2Inv C y.mem P kk f j z ∧ z.regs (na C) = A
  have hI₀ : I (y.regs (ri C)) y := by
    rw [hi]
    exact ⟨⟨hca, hcb, hk, hone, hzero, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun a _ => rfl⟩, hna⟩
  obtain ⟨z, hz, ⟨hI, -⟩, -⟩ := ExecWithin.loop_count (index := ri C) (limit := na C) (N := A)
    (body := col2Body C) I (fun y hy => hy.2)
    (fun z hz hlt => by
      obtain ⟨z', hz', hI', hi'⟩ := col2_step C (fun i hi => hcol i hi) hP hfit z hz.1 hlt
      exact ⟨z', hz', ⟨hI', by rw [hz'.regs_eq (col2Body_preserves C _ hna_ri hna_rt hna_rs
        hna_ru), hz.2]⟩, hi'⟩)
    (by omega) hI₀
  rw [hi, Nat.sub_zero] at hz
  obtain ⟨-, -, -, -, -, hdone, hrest⟩ := hI
  exact ⟨z, hz, hdone, hrest, fun q h₁ h₂ h₃ h₄ =>
    hz.regs_eq (col2Body_preserves C q h₁ h₂ h₃ h₄)⟩

/-! #### One level -/

/-- **One level** `k`: the colors after the point `k`, the candidates in order, and either failure
or the new colors. -/
def levelBody (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let failed := failed C; let zero := zero C; let one := one C; let i := ri C; let na := na C
  let fd := fd C; let x := rx C; let t := rt C; let k := rk C
  ram[ if failed = zero then [
      i ← #0;
      while i < na do [ ⟪col2Body C⟫ ];
      fd ← #0; x ← #0;
      while x < na do [ ⟪candBody C⟫ ];
      if fd = zero then [ failed ← one ] else [
        i ← #0;
        while i < na do [ ⟪copyBody C (colB C) (colA C)⟫ ] ]
    ] else [ t ← t ];
    k ← k + one ]

/-- The instruction bound of one level. -/
def levelTime (C : GraphIsoCode O) (A : ℕ) : ℕ :=
  A * (10 + 2) + 2 + (A * (GramQueryW.time C A + 28 + 2) + 2) + (A * (5 + 2) + 2) + 10

/-- The invariant of the levels: the fixed registers and memory, the level `k`, and either failure
with the result `none`, or colors `cc P` and a bijection `τ` from which the search continues to the
result `R`. -/
def LevelInv (C : GraphIsoCode O) (w f A GS GT TOP : ℕ) (m₀ : ℕ → ℕ) (vals : List ℚ)
    (Γ Γ' : Fin A → Fin A → ℚ) (R : Option (Equiv.Perm (Fin A))) (k : ℕ) (y : Data (C.r + 60)) :
    Prop :=
  Regs C w f A GS GT TOP y ∧ Mem m₀ f A vals Γ Γ' GS GT TOP y.mem ∧ y.regs (rk C) = k ∧
    ((y.regs (failed C) = 1 ∧ R = none) ∨
      (y.regs (failed C) = 0 ∧ ∃ (P : List (Fin A)) (τ : Equiv.Perm (Fin A)), P.length ≤ k ∧
        (∀ i < A, y.mem (f + i) = cc A P i) ∧ (∀ i : Fin A, y.mem (f + 2 * A + 1 + i) = τ i) ∧
        R = indivSearchLoop (GramShell.queryF O vals Γ Γ') P ((List.finRange A).drop k) τ))

set_option maxHeartbeats 1000000 in
/-- **One level** of the search: from the state of level `k` to that of level `k + 1`. -/
theorem level_step (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) {f A GS GT TOP : ℕ}
    {m₀ : ℕ → ℕ} {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {R : Option (Equiv.Perm (Fin A))}
    (hG : Geom f A GS GT TOP) (hfit : Fits w (TOP + GramQueryW.callBound C A))
    (y : Data (C.r + 60)) (hy : LevelInv C w f A GS GT TOP m₀ vals Γ Γ' R (y.regs (rk C)) y)
    (hlt : y.regs (rk C) < A) :
    ∃ z, ExecWithin w (levelBody C) y z (levelTime C A) ∧
      LevelInv C w f A GS GT TOP m₀ vals Γ Γ' R (y.regs (rk C) + 1) z ∧
      z.regs (rk C) = y.regs (rk C) + 1 := by
  obtain ⟨hR, hM, -, hst⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs (rk C) = k := ⟨_, rfl⟩
  rw [hk] at hst hlt ⊢
  have hR' := hR
  obtain ⟨g_na, g_ca, g_cb, g_te, g_gs, g_gt, g_top, g_beta, g_half, g_one, g_zero, g_tau⟩ := hR'
  obtain ⟨hGS, hGT, hTOP⟩ := hG
  have hgsz : GramGraphW.gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
  have fk : Fits w (k + 1) := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  rcases hst with ⟨g_fail, hRn⟩ | ⟨g_fail, P, τ, hPk, hcol, hτ, hReq⟩
  · -- failed already: skip the level
    unfold levelBody levelTime
    dsimp only
    wram_exec [g_fail, g_zero, hk, g_one]
    refine ⟨?_, by wram_simp⟩
    refine ⟨hR.congr fun q hq => ?_, by wram_simp; exact hM, by wram_simp,
      Or.inl ⟨by wram_simp [g_fail], hRn⟩⟩
    obtain ⟨n₁, -, -, -, -, n₆, -, -, -⟩ := hq.ne
    wram_simp
  · set kk : Fin A := ⟨k, hlt⟩ with hkk
    have hP : P.length < A := by omega
    unfold levelBody levelTime
    dsimp only
    wram_exec [g_fail, g_zero]
    -- the colors after `kk`
    refine WP.name fun y₁ hy₁ => ?_
    have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
    obtain ⟨z₁, hz₁, hcolB₁, hfr₁, hreg₁⟩ := col2_loop C (w := w) (f := f) (A := A) (P := P)
      (kk := kk) y₁
      (by subst hy₁; wram_simp [g_ca]) (by subst hy₁; wram_simp [g_cb])
      (by subst hy₁; wram_simp [hk]; rfl) (by subst hy₁; wram_simp [g_one])
      (by subst hy₁; wram_simp [g_zero]) (by subst hy₁; wram_simp [g_na])
      (by subst hy₁; wram_simp) (fun i hi => by rw [hm₁]; exact hcol i hi) hP
      (hfit.of_le (by omega))
    have c₁ : ∀ q, IsConst C q → z₁.regs q = y.regs q := fun q hq => by
      obtain ⟨-, -, -, -, n₅, n₆, n₇, n₈, -⟩ := hq.ne
      rw [hreg₁ q n₅ n₆ n₇ n₈]; subst hy₁; wram_simp
    have hR₁ : Regs C w f A GS GT TOP z₁ := hR.congr c₁
    have z₁k : z₁.regs (rk C) = k := by
      rw [hreg₁ _ (by simp [Fin.ext_iff, rk, ri]) (by simp [Fin.ext_iff, rk, rt])
        (by simp [Fin.ext_iff, rk, rs]) (by simp [Fin.ext_iff, rk, ru])]
      subst hy₁; wram_simp [hk]
    have z₁fail : z₁.regs (failed C) = 0 := by
      rw [hreg₁ _ (by simp [Fin.ext_iff, failed, ri]) (by simp [Fin.ext_iff, failed, rt])
        (by simp [Fin.ext_iff, failed, rs]) (by simp [Fin.ext_iff, failed, ru])]
      subst hy₁; wram_simp [g_fail]
    have hfr₁' : ∀ a, (a < f + A ∨ f + 2 * A ≤ a) → z₁.mem a = y.mem a := fun a ha => by
      rw [hfr₁ a (by omega), hm₁]
    have hM₁ : Mem m₀ f A vals Γ Γ' GS GT TOP z₁.mem :=
      hM.frame (by omega) (by omega) fun a ha => hfr₁' a (by omega)
    refine WP.of_execWithin hz₁ ?_
    wram_exec
    -- the candidates
    refine WP.name fun y₂ hy₂ => ?_
    have hy₂x : y₂.regs (rx C) = 0 := by subst hy₂; wram_simp
    have hI₀ : CandInv C w f A GS GT TOP m₀ vals Γ Γ' P τ kk (y₂.regs (rx C)) y₂ := by
      rw [hy₂x]
      refine ⟨hR₁.congr fun q hq => ?_, by subst hy₂; exact hM₁,
        by subst hy₂; wram_simp [z₁k]; rfl,
        by subst hy₂; wram_simp [z₁fail],
        fun i hi => by subst hy₂; wram_simp; rw [hfr₁' _ (by omega)]; exact hcol i hi,
        fun i hi => by subst hy₂; wram_simp; exact hcolB₁ i hi, by subst hy₂; wram_simp; rfl,
        fun i => by
          subst hy₂; wram_simp
          rw [hfr₁' _ (by have := i.2; omega)]
          exact hτ i⟩
      obtain ⟨-, n₂, n₃, -, -, -, -, -, -⟩ := hq.ne
      subst hy₂; wram_simp
    obtain ⟨z₂, hz₂, hI₂, -⟩ := ExecWithin.loop_count (index := rx C) (limit := na C) (N := A)
      (body := candBody C) (CandInv C w f A GS GT TOP m₀ vals Γ Γ' P τ kk)
      (fun y hy => hy.1.1) (cand_step C hw ⟨hGS, hGT, hTOP⟩ hP hfit) (by omega) hI₀
    rw [hy₂x, Nat.sub_zero] at hz₂
    refine WP.of_execWithin hz₂ ?_
    obtain ⟨hR₂, hM₂, g_k₂, g_fail₂, hcolA₂, hcolB₂, g_fd₂, hτ₂⟩ := hI₂
    rw [List.take_of_length_le (by simp)] at g_fd₂ hτ₂
    have hF : (List.finRange A).find? (pF O vals Γ Γ' P τ kk) =
        (indivCandidates P).find?
          (fun x => GramShell.queryF O vals Γ Γ' (kk :: P) (indivMove τ kk x)) := by
      rw [GramShell.find?_indivCandidates]; rfl
    rw [hF] at g_fd₂ hτ₂
    rw [GramShell.indivSearchLoop_drop (GramShell.queryF O vals Γ Γ') P τ hlt] at hReq
    have hR₂' := hR₂
    obtain ⟨-, -, -, -, -, -, -, -, -, z₂one, z₂zero, -⟩ := hR₂'
    have z₂k : z₂.regs (rk C) = k := g_k₂
    rcases hFr : (indivCandidates P).find?
        (fun x => GramShell.queryF O vals Γ Γ' (kk :: P) (indivMove τ kk x)) with _ | x₀
    · -- no candidate: failure
      rw [hFr] at g_fd₂; rw [hFr] at hReq
      simp only at hReq
      simp only [fdOf] at g_fd₂
      wram_exec [g_fd₂, z₂zero, z₂one, z₂k]
      refine ⟨?_, by wram_simp⟩
      refine ⟨hR₂.congr fun q hq => ?_, by wram_simp; exact hM₂, by wram_simp,
        Or.inl ⟨by wram_simp, hReq⟩⟩
      obtain ⟨n₁, -, -, n₄, -, -, -, -, -⟩ := hq.ne
      wram_simp
    · -- the candidate `x₀`: the new colors
      rw [hFr] at g_fd₂; rw [hFr] at hτ₂; rw [hFr] at hReq
      simp only at hReq
      simp only [fdOf] at g_fd₂
      simp only [tauOf] at hτ₂
      have z₂ca : z₂.regs (colA C) = f := hR₂.2.1
      have z₂cb : z₂.regs (colB C) = f + A := hR₂.2.2.1
      have z₂na : z₂.regs (na C) = A := hR₂.1
      wram_exec [g_fd₂, z₂zero]
      refine WP.name fun y₃ hy₃ => ?_
      have hm₃ : y₃.mem = z₂.mem := by subst hy₃; rfl
      obtain ⟨z₃, hz₃, hcp, hfr₃, hreg₃⟩ := copy_loop C (src := colB C) (dst := colA C)
        (S := f + A) (D := f) (A := A) y₃
        (by simp [Fin.ext_iff, colB, ri]) (by simp [Fin.ext_iff, colB, rt])
        (by simp [Fin.ext_iff, colB, rs]) (by simp [Fin.ext_iff, colA, ri])
        (by simp [Fin.ext_iff, colA, rt]) (by simp [Fin.ext_iff, colA, rs])
        (by subst hy₃; wram_simp [z₂cb]) (by subst hy₃; wram_simp [z₂ca])
        (by subst hy₃; wram_simp [z₂one]) (by subst hy₃; wram_simp [z₂na])
        (by subst hy₃; wram_simp) (Or.inr (by omega)) (hfit.of_le (by omega))
        (hfit.of_le (by omega))
      have c₃ : ∀ q, IsConst C q → z₃.regs q = z₂.regs q := fun q hq => by
        obtain ⟨-, -, -, -, n₅, n₆, n₇, -, -⟩ := hq.ne
        rw [hreg₃ q n₅ n₆ n₇]; subst hy₃; wram_simp
      have z₃k : z₃.regs (rk C) = k := by
        rw [hreg₃ _ (by simp [Fin.ext_iff, rk, ri]) (by simp [Fin.ext_iff, rk, rt])
          (by simp [Fin.ext_iff, rk, rs])]
        subst hy₃; wram_simp [z₂k]
      have z₃fail : z₃.regs (failed C) = 0 := by
        rw [hreg₃ _ (by simp [Fin.ext_iff, failed, ri]) (by simp [Fin.ext_iff, failed, rt])
          (by simp [Fin.ext_iff, failed, rs])]
        subst hy₃; wram_simp [g_fail₂]
      have z₃one : z₃.regs (one C) = 1 := by rw [c₃ _ (isConst_one C), z₂one]
      refine WP.of_execWithin hz₃ ?_
      wram_exec [z₃k, z₃one]
      refine ⟨?_, by wram_simp⟩
      have hM₃ : Mem m₀ f A vals Γ Γ' GS GT TOP z₃.mem :=
        hM₂.frame (by omega) (by omega) fun a ha => by rw [hfr₃ a (by omega), hm₃]
      refine ⟨(hR₂.congr c₃).congr fun q hq => ?_, by wram_simp; exact hM₃,
        by wram_simp, Or.inr ⟨by wram_simp [z₃fail], kk :: P, indivMove τ kk x₀,
          by simp; omega, fun i hi => ?_, fun i => ?_, hReq⟩⟩
      · obtain ⟨n₁, -, -, -, -, -, -, -, -⟩ := hq.ne
        wram_simp
      · wram_simp
        rw [hcp i hi, hm₃]
        exact hcolB₂ i hi
      · wram_simp
        rw [hfr₃ _ (by have := i.2; omega), hm₃]
        exact hτ₂ i

end IndivSearchW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace IndivSearchW

open Algorithm

variable {O : GraphIsoOracle}

/-! #### The front: the work area -/

/-- The work area: the colors and the bijection copied from the inputs, and the two Gram graphs
(`GramGraphW`) with the initial colors. -/
def front (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let one := one C; let zero := zero C; let colA := colA C; let colB := colB C; let tau := tau C
  let taue := taue C; let na := na C; let frontier := frontier C; let i := ri C
  let gS := gS C; let gT := gT C; let top := top C; let pcs := pcs C; let pct := pct C
  let failed := failed C
  let gNa := gG C GramGraphW.na; let gPc := gG C GramGraphW.pc
  let gPind := gG C GramGraphW.pind; let gFr := gG C GramGraphW.frontier
  ram[ one ← #1; zero ← #0;
    colA ← frontier; colB ← colA + na; tau ← colB + na; taue ← tau + one; *tau ← na;
    i ← #0; while i < na do [ ⟪copyBody C (pc0 C) (colA)⟫ ];
    i ← #0; while i < na do [ ⟪copyBody C (pt0 C) (taue)⟫ ];
    gS ← taue + na;
    gNa ← na; gPc ← pcs; gPind ← colA; gFr ← gS; ⟪GramGraphW.program.rename (gG C)⟫;
    gT ← gFr;
    gNa ← na; gPc ← pct; gPind ← colA; gFr ← gT; ⟪GramGraphW.program.rename (gG C)⟫;
    top ← gFr; failed ← #0 ]

/-- The instruction bound of the front. -/
def frontTime (A : ℕ) : ℕ := A * (5 + 2) + 2 + (A * (5 + 2) + 2) + 2 * GramGraphW.time A + 30

/-- The cells of the work area. -/
def area (A : ℕ) : ℕ := 3 * A + 1 + 2 * GramGraphW.gsize A

set_option maxHeartbeats 1000000 in
theorem front_exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 60)) {A f : ℕ}
    {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {P₀ : List (Fin A)} {τ₀ : Equiv.Perm (Fin A)}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hna : x.regs (na C) = A)
    (hpcs : x.regs (pcs C) + A * A ≤ f) (hpct : x.regs (pct C) + A * A ≤ f)
    (hcs : ∀ a b : Fin A, x.mem (x.regs (pcs C) + (a * A + b)) = vals.idxOf (Γ a b))
    (hct : ∀ a b : Fin A, x.mem (x.regs (pct C) + (a * A + b)) = vals.idxOf (Γ' a b))
    (hcv : ∀ a b, vals.idxOf (Γ a b) ≤ 2 * (A * A))
    (hcv' : ∀ a b, vals.idxOf (Γ' a b) ≤ 2 * (A * A))
    (hpc0 : x.regs (pc0 C) + A ≤ f) (hc0 : ∀ i : Fin A, x.mem (x.regs (pc0 C) + i) = indivColor P₀ i)
    (hpt0 : x.regs (pt0 C) + A ≤ f) (ht0 : ∀ i : Fin A, x.mem (x.regs (pt0 C) + i) = τ₀ i)
    (hP₀ : P₀.length ≤ A) (hfit : Fits w (f + area A)) :
    ∃ y, ExecWithin w (front C) x y (frontTime A) ∧
      Regs C w f A (f + 3 * A + 1) (f + 3 * A + 1 + GramGraphW.gsize A) (f + area A) y ∧
      Mem x.mem f A vals Γ Γ' (f + 3 * A + 1) (f + 3 * A + 1 + GramGraphW.gsize A)
        (f + area A) y.mem ∧
      (∀ i < A, y.mem (f + i) = cc A P₀ i) ∧ (∀ i : Fin A, y.mem (f + 2 * A + 1 + i) = τ₀ i) ∧
      y.regs (failed C) = 0 ∧ y.regs (k0 C) = x.regs (k0 C) ∧
      y.regs (dinit C) = x.regs (dinit C) := by
  obtain ⟨PCS, hPCS⟩ : ∃ p, x.regs (pcs C) = p := ⟨_, rfl⟩
  obtain ⟨PCT, hPCT⟩ : ∃ p, x.regs (pct C) = p := ⟨_, rfl⟩
  obtain ⟨PC0, hPC0⟩ : ∃ p, x.regs (pc0 C) = p := ⟨_, rfl⟩
  obtain ⟨PT0, hPT0⟩ : ∃ p, x.regs (pt0 C) = p := ⟨_, rfl⟩
  rw [hPCS] at hpcs hcs
  rw [hPCT] at hpct hct
  rw [hPC0] at hpc0 hc0
  rw [hPT0] at hpt0 ht0
  have hgsz : GramGraphW.gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
  have har : area A = 3 * A + 1 + 2 * GramGraphW.gsize A := rfl
  have hinjG := gG_injective C
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fA : Fits w (f + A) := hfit.of_le (by omega)
  have fA2 : Fits w (f + A + A) := hfit.of_le (by omega)
  have fA3 : Fits w (f + A + A + 1) := hfit.of_le (by omega)
  have fA4 : Fits w (f + A + A + 1 + A) := hfit.of_le (by omega)
  have fGT : Fits w (f + A + A + 1 + A + GramGraphW.gsize A) := hfit.of_le (by omega)
  have fTOP : Fits w (f + A + A + 1 + A + GramGraphW.gsize A + GramGraphW.gsize A) :=
    hfit.of_le (by omega)
  have s_c := fun (q : Fin (C.r + 60)) (hq : C.r + 30 ≤ q.val) => gG_ne C hq
  have sG_na := s_c (na C) (by simp [na])
  have sG_pcs := s_c (pcs C) (by simp [pcs])
  have sG_pct := s_c (pct C) (by simp [pct])
  have sG_colA := s_c (colA C) (by simp [colA])
  have sG_gS := s_c (gS C) (by simp [gS])
  have sG_gT := s_c (gT C) (by simp [gT])
  have hι : ∀ i, indivColor P₀ i ≤ A := fun i => (GramShell.indivColor_le_length P₀ i).trans hP₀
  have hlowx : ∀ i : Fin A, x.mem (PC0 + i) = cc A P₀ i := fun i => by rw [hc0 i, cc_of_lt]
  unfold front frontTime
  dsimp only
  wram_exec [hf, hna]
  -- the colors
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀m : ∀ a, a ≠ f + A + A → x₀.mem a = x.mem a := fun a ha => by
    subst hx₀; wram_simp
  obtain ⟨z₀, hz₀, hcp₀, hfr₀, hreg₀⟩ := copy_loop C (src := pc0 C) (dst := colA C)
    (S := PC0) (D := f) (A := A) x₀
    (by simp [Fin.ext_iff, pc0, ri]) (by simp [Fin.ext_iff, pc0, rt])
    (by simp [Fin.ext_iff, pc0, rs]) (by simp [Fin.ext_iff, colA, ri])
    (by simp [Fin.ext_iff, colA, rt]) (by simp [Fin.ext_iff, colA, rs])
    (by subst hx₀; wram_simp [hPC0]) (by subst hx₀; wram_simp [hf])
    (by subst hx₀; wram_simp) (by subst hx₀; wram_simp [hna]) (by subst hx₀; wram_simp)
    (Or.inl hpc0) (hfit.of_le (by omega)) fA
  have c₀ : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → q ≠ ri C → q ≠ rt C → q ≠ rs C →
      z₀.regs q = x₀.regs q := fun q _ h₁ h₂ h₃ => hreg₀ q h₁ h₂ h₃
  refine WP.of_execWithin hz₀ ?_
  have z₀taue : z₀.regs (taue C) = f + A + A + 1 := by
    rw [c₀ _ (by simp [taue]) (by simp [Fin.ext_iff, taue, ri]) (by simp [Fin.ext_iff, taue, rt])
      (by simp [Fin.ext_iff, taue, rs])]; subst hx₀; wram_simp [hf, hna]
  have z₀pt0 : z₀.regs (pt0 C) = PT0 := by
    rw [c₀ _ (by simp [pt0]) (by simp [Fin.ext_iff, pt0, ri]) (by simp [Fin.ext_iff, pt0, rt])
      (by simp [Fin.ext_iff, pt0, rs])]; subst hx₀; wram_simp [hPT0]
  have z₀one : z₀.regs (one C) = 1 := by
    rw [c₀ _ (by simp [one]) (by simp [Fin.ext_iff, one, ri]) (by simp [Fin.ext_iff, one, rt])
      (by simp [Fin.ext_iff, one, rs])]; subst hx₀; wram_simp
  have z₀na : z₀.regs (na C) = A := by
    rw [c₀ _ (by simp [na]) (by simp [Fin.ext_iff, na, ri]) (by simp [Fin.ext_iff, na, rt])
      (by simp [Fin.ext_iff, na, rs])]; subst hx₀; wram_simp [hna]
  wram_exec
  -- the bijection
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = z₀.mem := by subst hx₁; rfl
  obtain ⟨z₁, hz₁, hcp₁, hfr₁, hreg₁⟩ := copy_loop C (src := pt0 C) (dst := taue C)
    (S := PT0) (D := f + A + A + 1) (A := A) x₁
    (by simp [Fin.ext_iff, pt0, ri]) (by simp [Fin.ext_iff, pt0, rt])
    (by simp [Fin.ext_iff, pt0, rs]) (by simp [Fin.ext_iff, taue, ri])
    (by simp [Fin.ext_iff, taue, rt]) (by simp [Fin.ext_iff, taue, rs])
    (by subst hx₁; wram_simp [z₀pt0]) (by subst hx₁; wram_simp [z₀taue])
    (by subst hx₁; wram_simp [z₀one]) (by subst hx₁; wram_simp [z₀na]) (by subst hx₁; wram_simp)
    (Or.inl (by omega)) (hfit.of_le (by omega)) fA4
  have c₁ : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → q ≠ ri C → q ≠ rt C → q ≠ rs C →
      z₁.regs q = x₀.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hreg₁ q h₁ h₂ h₃]; subst hx₁; wram_simp; exact c₀ q hq h₁ h₂ h₃
  -- the memory after the copies
  have m₁ : ∀ a, (a < f ∨ f + A + A + 1 + A ≤ a) → z₁.mem a = x.mem a := fun a ha => by
    rw [hfr₁ a (by omega), hx₁m, hfr₀ a (by omega)]
    exact hx₀m a (by omega)
  have hdr₁ : z₁.mem (f + A + A) = A := by
    rw [hfr₁ _ (by omega), hx₁m, hfr₀ _ (by omega)]; subst hx₀; wram_simp
  have hcol₁ : ∀ i < A, z₁.mem (f + i) = cc A P₀ i := fun i hi => by
    rw [hfr₁ _ (by omega), hx₁m, hcp₀ i hi, hx₀m _ (by omega)]
    exact hlowx ⟨i, hi⟩
  have hτ₁ : ∀ i : Fin A, z₁.mem (f + A + A + 1 + i) = τ₀ i := fun i => by
    rw [hcp₁ i i.2, hx₁m, hfr₀ _ (by omega), hx₀m _ (by omega)]
    exact ht0 i
  have r₁ : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → q ≠ ri C → q ≠ rt C → q ≠ rs C →
      z₁.regs q = x₀.regs q := c₁
  have z₁taue : z₁.regs (taue C) = f + A + A + 1 := by
    rw [r₁ _ (by simp [taue]) (by simp [Fin.ext_iff, taue, ri]) (by simp [Fin.ext_iff, taue, rt])
      (by simp [Fin.ext_iff, taue, rs])]; subst hx₀; wram_simp [hf, hna]
  have z₁na : z₁.regs (na C) = A := by
    rw [r₁ _ (by simp [na]) (by simp [Fin.ext_iff, na, ri]) (by simp [Fin.ext_iff, na, rt])
      (by simp [Fin.ext_iff, na, rs])]; subst hx₀; wram_simp [hna]
  have z₁pcs : z₁.regs (pcs C) = PCS := by
    rw [r₁ _ (by simp [pcs]) (by simp [Fin.ext_iff, pcs, ri]) (by simp [Fin.ext_iff, pcs, rt])
      (by simp [Fin.ext_iff, pcs, rs])]; subst hx₀; wram_simp [hPCS]
  have z₁pct : z₁.regs (pct C) = PCT := by
    rw [r₁ _ (by simp [pct]) (by simp [Fin.ext_iff, pct, ri]) (by simp [Fin.ext_iff, pct, rt])
      (by simp [Fin.ext_iff, pct, rs])]; subst hx₀; wram_simp [hPCT]
  have z₁colA : z₁.regs (colA C) = f := by
    rw [r₁ _ (by simp [colA]) (by simp [Fin.ext_iff, colA, ri]) (by simp [Fin.ext_iff, colA, rt])
      (by simp [Fin.ext_iff, colA, rs])]; subst hx₀; wram_simp [hf]
  refine WP.of_execWithin hz₁ ?_
  wram_exec [z₁taue, z₁na, z₁pcs, z₁colA]
  -- the source graph
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : x₂.mem = z₁.mem := by subst hx₂; rfl
  wram_call (GramGraphW.exec (x₂.comap (gG C)) (A := A) (vals := vals) (Γ := Γ)
    (ι := fun i => indivColor P₀ i) (f := f + A + A + 1 + A)
    (by show x₂.regs (gG C GramGraphW.na) = A; subst hx₂; wram_simp [z₁na])
    (by show x₂.regs (gG C GramGraphW.frontier) = _; subst hx₂; wram_simp [z₁taue, z₁na])
    (by show x₂.regs (gG C GramGraphW.pc) + A * A ≤ _; subst hx₂; wram_simp [z₁pcs]; omega)
    (by show x₂.regs (gG C GramGraphW.pind) + A ≤ _; subst hx₂; wram_simp [z₁colA]; omega)
    (by
      intro a b
      have hab : (a : ℕ) * A + b < A * A := by
        have ha := a.2; have hb := b.2
        have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
      show x₂.mem (x₂.regs (gG C GramGraphW.pc) + (a * A + b)) = _
      have e : x₂.regs (gG C GramGraphW.pc) = PCS := by subst hx₂; wram_simp [z₁pcs]
      rw [e, hx₂m, m₁ _ (by omega)]
      exact hcs a b)
    (by
      intro i
      show x₂.mem (x₂.regs (gG C GramGraphW.pind) + i) = _
      have e : x₂.regs (gG C GramGraphW.pind) = f := by subst hx₂; wram_simp [z₁colA]
      rw [e, hx₂m, hcol₁ i i.2, cc_of_lt])
    hcv hι (hfit.of_le (by omega)))
    renamed hinjG with y₃ ⟨⟨-, hgr₃, hfr₃, hlow₃, -, -, -⟩, hout₃⟩
  have o₃ : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → y₃.regs q = x₂.regs q := fun q hq =>
    hout₃ q (gG_ne C hq)
  rw [hfr₃] at hgr₃
  have y₃na : y₃.regs (na C) = A := by rw [o₃ _ (by simp [na])]; subst hx₂; wram_simp [z₁na]
  have y₃pct : y₃.regs (pct C) = PCT := by rw [o₃ _ (by simp [pct])]; subst hx₂; wram_simp [z₁pct]
  have y₃colA : y₃.regs (colA C) = f := by
    rw [o₃ _ (by simp [colA])]; subst hx₂; wram_simp [z₁colA]
  wram_exec [y₃na, y₃pct, y₃colA, hfr₃]
  -- the target graph
  refine WP.name fun x₄ hx₄ => ?_
  have hx₄m : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (GramGraphW.exec (x₄.comap (gG C)) (A := A) (vals := vals) (Γ := Γ')
    (ι := fun i => indivColor P₀ i) (f := f + A + A + 1 + A + GramGraphW.gsize A)
    (by show x₄.regs (gG C GramGraphW.na) = A; subst hx₄; wram_simp [y₃na])
    (by show x₄.regs (gG C GramGraphW.frontier) = _; subst hx₄; wram_simp [hfr₃])
    (by show x₄.regs (gG C GramGraphW.pc) + A * A ≤ _; subst hx₄; wram_simp [y₃pct]; omega)
    (by show x₄.regs (gG C GramGraphW.pind) + A ≤ _; subst hx₄; wram_simp [y₃colA]; omega)
    (by
      intro a b
      have hab : (a : ℕ) * A + b < A * A := by
        have ha := a.2; have hb := b.2
        have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
      show x₄.mem (x₄.regs (gG C GramGraphW.pc) + (a * A + b)) = _
      have e : x₄.regs (gG C GramGraphW.pc) = PCT := by subst hx₄; wram_simp [y₃pct]
      rw [e, hx₄m, hlow₃ _ (by omega), hx₂m, m₁ _ (by omega)]
      exact hct a b)
    (by
      intro i
      show x₄.mem (x₄.regs (gG C GramGraphW.pind) + i) = _
      have e : x₄.regs (gG C GramGraphW.pind) = f := by subst hx₄; wram_simp [y₃colA]
      rw [e, hx₄m, hlow₃ _ (by omega), hx₂m, hcol₁ i i.2, cc_of_lt])
    hcv' hι (hfit.of_le (by omega)))
    renamed hinjG with y₅ ⟨⟨-, hgr₅, hfr₅, hlow₅, -, -, -⟩, hout₅⟩
  have o₅ : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → y₅.regs q = x₄.regs q := fun q hq =>
    hout₅ q (gG_ne C hq)
  rw [hfr₅] at hgr₅
  have keep : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → q ≠ gS C → q ≠ gT C →
      y₅.regs q = z₁.regs q := by
    intro q hq h₁ h₂
    have b := gG_ne C hq
    rw [o₅ q hq]; subst hx₄; wram_simp; rw [o₃ q hq]; subst hx₂; wram_simp
  have base : ∀ q : Fin (C.r + 60), C.r + 30 ≤ q.val → q ≠ gS C → q ≠ gT C → q ≠ ri C →
      q ≠ rt C → q ≠ rs C → y₅.regs q = x₀.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [keep q hq h₁ h₂, r₁ q hq h₃ h₄ h₅]
  have y₅gS : y₅.regs (gS C) = f + A + A + 1 + A := by
    rw [o₅ _ (by simp [gS])]; subst hx₄; wram_simp; rw [o₃ _ (by simp [gS])]; subst hx₂
    wram_simp [z₁taue, z₁na]
  have y₅gT : y₅.regs (gT C) = f + A + A + 1 + A + GramGraphW.gsize A := by
    rw [o₅ _ (by simp [gT])]; subst hx₄; wram_simp [hfr₃]
  have hm₅ : ∀ a < f + A + A + 1 + A + GramGraphW.gsize A, y₅.mem a = y₃.mem a := fun a ha => by
    rw [hlow₅ a ha, hx₄m]
  have hm₃ : ∀ a < f + A + A + 1 + A, y₃.mem a = z₁.mem a := fun a ha => by
    rw [hlow₃ a ha, hx₂m]
  have eGS : f + 3 * A + 1 = f + A + A + 1 + A := by omega
  have eTOP : f + area A = f + A + A + 1 + A + GramGraphW.gsize A + GramGraphW.gsize A := by
    rw [har]; omega
  wram_exec [hfr₅]
  refine ⟨?_, ?_, fun i hi => ?_, fun i => ?_, by wram_simp, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp
      rw [base _ (by simp [na]) (by simp [Fin.ext_iff, na, gS]) (by simp [Fin.ext_iff, na, gT])
        (by simp [Fin.ext_iff, na, ri]) (by simp [Fin.ext_iff, na, rt])
        (by simp [Fin.ext_iff, na, rs])]
      subst hx₀; wram_simp [hna]
    · wram_simp
      rw [base _ (by simp [colA]) (by simp [Fin.ext_iff, colA, gS])
        (by simp [Fin.ext_iff, colA, gT]) (by simp [Fin.ext_iff, colA, ri])
        (by simp [Fin.ext_iff, colA, rt]) (by simp [Fin.ext_iff, colA, rs])]
      subst hx₀; wram_simp [hf]
    · wram_simp
      rw [base _ (by simp [colB]) (by simp [Fin.ext_iff, colB, gS])
        (by simp [Fin.ext_iff, colB, gT]) (by simp [Fin.ext_iff, colB, ri])
        (by simp [Fin.ext_iff, colB, rt]) (by simp [Fin.ext_iff, colB, rs])]
      subst hx₀; wram_simp [hf, hna]
    · wram_simp
      rw [base _ (by simp [taue]) (by simp [Fin.ext_iff, taue, gS])
        (by simp [Fin.ext_iff, taue, gT]) (by simp [Fin.ext_iff, taue, ri])
        (by simp [Fin.ext_iff, taue, rt]) (by simp [Fin.ext_iff, taue, rs])]
      subst hx₀; wram_simp [hf, hna]; omega
    · wram_simp [y₅gS]; omega
    · wram_simp [y₅gT]; omega
    · wram_simp; omega
    · wram_simp
      rw [base _ (by simp [beta]) (by simp [Fin.ext_iff, beta, gS])
        (by simp [Fin.ext_iff, beta, gT]) (by simp [Fin.ext_iff, beta, ri])
        (by simp [Fin.ext_iff, beta, rt]) (by simp [Fin.ext_iff, beta, rs])]
      subst hx₀; wram_simp [hbeta]
    · wram_simp
      rw [base _ (by simp [half]) (by simp [Fin.ext_iff, half, gS])
        (by simp [Fin.ext_iff, half, gT]) (by simp [Fin.ext_iff, half, ri])
        (by simp [Fin.ext_iff, half, rt]) (by simp [Fin.ext_iff, half, rs])]
      subst hx₀; wram_simp [hhalf]
    · wram_simp
      rw [base _ (by simp [one]) (by simp [Fin.ext_iff, one, gS])
        (by simp [Fin.ext_iff, one, gT]) (by simp [Fin.ext_iff, one, ri])
        (by simp [Fin.ext_iff, one, rt]) (by simp [Fin.ext_iff, one, rs])]
      subst hx₀; wram_simp
    · wram_simp
      rw [base _ (by simp [zero]) (by simp [Fin.ext_iff, zero, gS])
        (by simp [Fin.ext_iff, zero, gT]) (by simp [Fin.ext_iff, zero, ri])
        (by simp [Fin.ext_iff, zero, rt]) (by simp [Fin.ext_iff, zero, rs])]
      subst hx₀; wram_simp
    · wram_simp
      rw [base _ (by simp [tau]) (by simp [Fin.ext_iff, tau, gS])
        (by simp [Fin.ext_iff, tau, gT]) (by simp [Fin.ext_iff, tau, ri])
        (by simp [Fin.ext_iff, tau, rt]) (by simp [Fin.ext_iff, tau, rs])]
      subst hx₀; wram_simp [hf, hna]; omega
  · refine ⟨fun a ha => ?_, ?_, ⟨fun i => indivColor P₀ i, ?_⟩, ⟨fun i => indivColor P₀ i, ?_⟩⟩
    · wram_simp; rw [hm₅ a (by omega), hm₃ a (by omega), m₁ a (Or.inl ha)]
    · wram_simp; rw [hm₅ _ (by omega), hm₃ _ (by omega), show f + 2 * A = f + A + A by omega, hdr₁]
    · rw [eGS, eTOP]
      exact (hgr₃.mono_mem fun a ha => hm₅ a ha).mono (by omega)
    · rw [eGS, eTOP]
      exact hgr₅
  · wram_simp; rw [hm₅ _ (by omega), hm₃ _ (by omega)]; exact hcol₁ i hi
  · wram_simp; rw [hm₅ _ (by omega), hm₃ _ (by omega), show f + 2 * A + 1 = f + A + A + 1 by omega]
    exact hτ₁ i
  · wram_simp
    rw [base _ (by simp [k0]) (by simp [Fin.ext_iff, k0, gS])
      (by simp [Fin.ext_iff, k0, gT]) (by simp [Fin.ext_iff, k0, ri])
      (by simp [Fin.ext_iff, k0, rt]) (by simp [Fin.ext_iff, k0, rs])]
    subst hx₀; wram_simp
  · wram_simp
    rw [base _ (by simp [dinit]) (by simp [Fin.ext_iff, dinit, gS])
      (by simp [Fin.ext_iff, dinit, gT]) (by simp [Fin.ext_iff, dinit, ri])
      (by simp [Fin.ext_iff, dinit, rt]) (by simp [Fin.ext_iff, dinit, rs])]
    subst hx₀; wram_simp

/-! #### The initial test, the levels, the answer -/

/-- The initial test (`indivSearch`), when `dinit = 1`. -/
def initQ (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let dinit := dinit C; let one := one C; let t := rt C; let failed := failed C
  let qf := qFlag C
  ram[ if dinit = one then [
      ⟪query C (colA C) (taue C)⟫; t ← qf;
      if t = one then [ t ← t ] else [ failed ← one ]
    ] else [ t ← t ] ]

/-- The answer: the flag, the address of the bijection, the frontier. -/
def outCode (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let failed := failed C; let zero := zero C; let one := one C; let flag := flag C
  let res := res C; let tau := tau C; let frontier := frontier C; let top := top C
  ram[ if failed = zero then [ flag ← one ] else [ flag ← zero ]; res ← tau; frontier ← top ]

/-- **The individualization search** on the word RAM: the work area, the initial test if
`dinit = 1`, the levels `k₀, …, A - 1`, and the answer. -/
def program (C : GraphIsoCode O) : Code .standard (C.r + 60) :=
  let k := rk C; let k0 := k0 C; let na := na C
  ram[ ⟪front C⟫; ⟪initQ C⟫; k ← k0; while k < na do [ ⟪levelBody C⟫ ]; ⟪outCode C⟫ ]

/-- The instruction bound of the initial test. -/
def initTime (C : GraphIsoCode O) (A : ℕ) (d : Bool) : ℕ :=
  if d then GramQueryW.time C A + 13 else 3

/-- **The instruction bound** of the search on `A` points: the front, the initial test
(`d = true`), at most `A` levels of at most `A` queries each, and the answer. -/
def time (C : GraphIsoCode O) (A : ℕ) (d : Bool) : ℕ :=
  frontTime A + initTime C A d + 1 + (A * (levelTime C A + 2) + 2) + 5

/-- The cells used: the work area and the room of one call of the cited program above it. -/
def alloc (C : GraphIsoCode O) (A : ℕ) : ℕ := area A + GramQueryW.callBound C A

set_option maxHeartbeats 1000000 in
/-- The initial test establishes the invariant of the levels at `k₀`. -/
theorem init_exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (C.r + 60))
    {f A GS GT TOP k₀ : ℕ} {m₀ : ℕ → ℕ} {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ}
    {P₀ : List (Fin A)} {τ₀ : Equiv.Perm (Fin A)} {d : Bool}
    (hR : Regs C w f A GS GT TOP y) (hG : Geom f A GS GT TOP)
    (hM : Mem m₀ f A vals Γ Γ' GS GT TOP y.mem) (hcol : ∀ i < A, y.mem (f + i) = cc A P₀ i)
    (hτ : ∀ i : Fin A, y.mem (f + 2 * A + 1 + i) = τ₀ i) (hfail : y.regs (failed C) = 0)
    (hd : y.regs (dinit C) = d.toNat) (hP₀ : P₀.length ≤ k₀) (hk₀ : k₀ ≤ A)
    (hfit : Fits w (TOP + GramQueryW.callBound C A)) :
    ∃ z, ExecWithin w (initQ C) y z (initTime C A d) ∧ Regs C w f A GS GT TOP z ∧
      Mem m₀ f A vals Γ Γ' GS GT TOP z.mem ∧
      ((z.regs (failed C) = 1 ∧ GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d = none) ∨
        (z.regs (failed C) = 0 ∧ ∃ (P : List (Fin A)) (τ : Equiv.Perm (Fin A)), P.length ≤ k₀ ∧
          (∀ i < A, z.mem (f + i) = cc A P i) ∧ (∀ i : Fin A, z.mem (f + 2 * A + 1 + i) = τ i) ∧
          GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d =
            indivSearchLoop (GramShell.queryF O vals Γ Γ') P ((List.finRange A).drop k₀) τ)) ∧
      ∀ q, IsConst C q → z.regs q = y.regs q := by
  have hR' := hR
  obtain ⟨g_na, g_ca, g_cb, g_te, g_gs, g_gt, g_top, g_beta, g_half, g_one, g_zero, g_tau⟩ := hR'
  obtain ⟨hGS, hGT, hTOP⟩ := hG
  cases d with
  | false =>
    rw [show initTime C A false = 3 from rfl]
    unfold initQ
    dsimp only
    wram_exec [hd, g_one]
    refine ⟨?_, by wram_simp; exact hM, Or.inr ⟨by wram_simp [hfail], P₀, τ₀, hP₀,
      fun i hi => by wram_simp; exact hcol i hi, fun i => by wram_simp; exact hτ i, rfl⟩,
      fun q hq => ?_⟩
    · exact hR.congr fun q hq => by obtain ⟨-, -, -, -, -, n₆, -, -, -⟩ := hq.ne; wram_simp
    · obtain ⟨-, -, -, -, -, n₆, -, -, -⟩ := hq.ne; wram_simp
  | true =>
    have hgsz : GramGraphW.gsize A = 1 + (A + A * A) * (A + A * A) + (A + A * A) := rfl
    obtain ⟨hM₀, hMh, ⟨ι₁, hS⟩, ⟨ι₂, hT⟩⟩ := hM
    obtain ⟨z₁, hz₁, hflag₁, hS₁, hT₁, hlow₁, hreg₁⟩ := query_exec C hw y (cp := colA C)
      (tp := taue C) (by simp [colA]) (by simp [taue]) (vals := vals) (Γ := Γ) (Γ' := Γ')
      (ι₁ := ι₁) (ι₂ := ι₂) (ι := indivColor P₀) (τ := τ₀) g_na g_beta g_half g_gs g_gt g_top hS hT
      (by omega) (fun i => by rw [g_ca, hcol i i.2, cc_of_lt])
      (fun i => (GramShell.indivColor_le_length P₀ i).trans (by omega)) (by rw [g_ca]; omega)
      (fun i => by rw [g_te]; exact hτ i) (by rw [g_te]; omega) hfit
    have hflag' : z₁.regs (qFlag C) = (GramShell.queryF O vals Γ Γ' P₀ τ₀).toNat := hflag₁
    have hRz : ∀ q, IsConst C q → z₁.regs q = y.regs q := fun q hq => hreg₁ q hq.1
    have z₁one : z₁.regs (one C) = 1 := by rw [hRz _ (isConst_one C), g_one]
    have z₁fail : z₁.regs (failed C) = 0 := by rw [hreg₁ _ (by simp [failed]), hfail]
    have hlow : ∀ a < GS, z₁.mem a = y.mem a := hlow₁
    have hM₁ : Mem m₀ f A vals Γ Γ' GS GT TOP z₁.mem :=
      ⟨fun a ha => by rw [hlow a (by omega), hM₀ a ha], by rw [hlow _ (by omega), hMh],
        ⟨_, hS₁⟩, ⟨_, hT₁⟩⟩
    rw [show initTime C A true = GramQueryW.time C A + 13 from rfl]
    unfold initQ
    dsimp only
    wram_exec [hd, g_one]
    refine WP.of_execWithin hz₁ ?_
    by_cases hq : GramShell.queryF O vals Γ Γ' P₀ τ₀ = true
    · rw [hq] at hflag'
      simp only [Bool.toNat_true] at hflag'
      wram_exec [hflag', z₁one]
      refine ⟨?_, by wram_simp; exact hM₁, Or.inr ⟨by wram_simp [z₁fail], P₀, τ₀, hP₀,
        fun i hi => by wram_simp; rw [hlow _ (by omega)]; exact hcol i hi,
        fun i => by wram_simp; rw [hlow _ (by omega)]; exact hτ i, ?_⟩, fun q hq' => ?_⟩
      · exact (hR.congr hRz).congr fun q hq' => by
          obtain ⟨-, -, -, -, -, n₆, -, -, -⟩ := hq'.ne; wram_simp
      · simp [GramShell.searchF, indivSearch, hq]
      · obtain ⟨-, -, -, -, -, n₆, -, -, -⟩ := hq'.ne; wram_simp; exact hRz q hq'
    · have hq' : GramShell.queryF O vals Γ Γ' P₀ τ₀ = false := by simpa using hq
      rw [hq'] at hflag'
      simp only [Bool.toNat_false] at hflag'
      wram_exec [hflag', z₁one]
      refine ⟨?_, by wram_simp; exact hM₁, Or.inl ⟨by wram_simp, ?_⟩, fun q hq'' => ?_⟩
      · exact (hR.congr hRz).congr fun q hq'' => by
          obtain ⟨-, -, -, n₄, -, n₆, -, -, -⟩ := hq''.ne; wram_simp
      · simp [GramShell.searchF, indivSearch, hq']
      · obtain ⟨-, -, -, n₄, -, n₆, -, -, -⟩ := hq''.ne; wram_simp; exact hRz q hq''

set_option maxHeartbeats 1000000 in
/-- **The individualization search on the word RAM.** For the cited program `C` of [Bab16], the
color indices `cₐ_b = vals.idxOf (Γ a b)` and `vals.idxOf (Γ' a b)` of two Gram matrices on `A`
points at `pcs`, `pct`, the colors `indivColor P₀` at `pc0` and a permutation `τ₀` at `pt0`, all
below the frontier `f`, a level `k₀ ≤ A` with `|P₀| ≤ k₀`, `dinit = d` and `f + alloc C A` fitting a
word, the program computes `searchF q P₀ k₀ τ₀ d` for the query `q = queryF O vals Γ Γ'` (which is
`gramQuery O Γ Γ'` for `vals = gramVals Γ Γ'`): `flag` is `1` exactly when it is `some σ`, and then
`res` points to `σ` (`PermAt`). It runs within `time C A d` instructions, leaves the frontier at
`f + area A`, and does not change memory below `f`, `beta` or `half`. -/
theorem exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 60)) {A f k₀ : ℕ}
    {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {P₀ : List (Fin A)} {τ₀ : Equiv.Perm (Fin A)}
    {d : Bool}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hna : x.regs (na C) = A)
    (hk0 : x.regs (k0 C) = k₀) (hd : x.regs (dinit C) = d.toNat)
    (hpcs : x.regs (pcs C) + A * A ≤ f) (hpct : x.regs (pct C) + A * A ≤ f)
    (hcs : ∀ a b : Fin A, x.mem (x.regs (pcs C) + (a * A + b)) = vals.idxOf (Γ a b))
    (hct : ∀ a b : Fin A, x.mem (x.regs (pct C) + (a * A + b)) = vals.idxOf (Γ' a b))
    (hcv : ∀ a b, vals.idxOf (Γ a b) ≤ 2 * (A * A))
    (hcv' : ∀ a b, vals.idxOf (Γ' a b) ≤ 2 * (A * A))
    (hpc0 : x.regs (pc0 C) + A ≤ f) (hc0 : ∀ i : Fin A, x.mem (x.regs (pc0 C) + i) = indivColor P₀ i)
    (hpt0 : x.regs (pt0 C) + A ≤ f) (ht0 : ∀ i : Fin A, x.mem (x.regs (pt0 C) + i) = τ₀ i)
    (hP₀ : P₀.length ≤ k₀) (hk₀ : k₀ ≤ A) (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w (program C) x y (time C A d) ∧
      y.regs (flag C) =
        (GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d).isSome.toNat ∧
      (∀ σ, GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d = some σ →
        PermAt w y.mem (y.regs (res C)) σ (y.regs (frontier C))) ∧
      y.regs (frontier C) = f + area A ∧ y.regs (res C) = f + 2 * A ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 := by
  have har : area A = 3 * A + 1 + 2 * GramGraphW.gsize A := rfl
  have hal : alloc C A = area A + GramQueryW.callBound C A := rfl
  obtain ⟨y₁, hy₁, hR₁, hM₁, hcol₁, hτ₁, hfail₁, hk0₁, hd₁⟩ := front_exec C hw x (vals := vals)
    (Γ := Γ) (Γ' := Γ') (P₀ := P₀) (τ₀ := τ₀) hbeta hhalf hf hna hpcs hpct hcs hct hcv hcv'
    hpc0 hc0 hpt0 ht0 (by omega) (hfit.of_le (by omega))
  have hG : Geom f A (f + 3 * A + 1) (f + 3 * A + 1 + GramGraphW.gsize A) (f + area A) :=
    ⟨rfl, rfl, by omega⟩
  have hfitT : Fits w (f + area A + GramQueryW.callBound C A) := hfit.of_le (by omega)
  obtain ⟨y₂, hy₂, hR₂, hM₂, hst₂, hc₂⟩ := init_exec C hw y₁ (k₀ := k₀) hR₁ hG hM₁ hcol₁ hτ₁
    hfail₁ (hd₁.trans hd) hP₀ hk₀ hfitT
  have y₂k0 : y₂.regs (k0 C) = k₀ := by rw [hc₂ _ (isConst_k0 C), hk0₁, hk0]
  have y₂one : y₂.regs (one C) = 1 := hR₂.2.2.2.2.2.2.2.2.2.1
  have fk : Fits w k₀ := hfit.of_le (by omega)
  unfold program time
  dsimp only
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂k0]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃k : y₃.regs (rk C) = k₀ := by subst hy₃; wram_simp
  have hL₀ : LevelInv C w f A (f + 3 * A + 1) (f + 3 * A + 1 + GramGraphW.gsize A) (f + area A)
      x.mem vals Γ Γ' (GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d)
      (y₃.regs (rk C)) y₃ := by
    rw [hy₃k]
    refine ⟨hR₂.congr fun q hq => ?_, by subst hy₃; exact hM₂, by subst hy₃; wram_simp, ?_⟩
    · obtain ⟨n₁, -, -, -, -, -, -, -, -⟩ := hq.ne
      subst hy₃; wram_simp
    · rcases hst₂ with ⟨hf₂, hR⟩ | ⟨hf₂, P, τ, hP, hc, ht, hR⟩
      · exact Or.inl ⟨by subst hy₃; wram_simp [hf₂], hR⟩
      · exact Or.inr ⟨by subst hy₃; wram_simp [hf₂], P, τ, hP,
          fun i hi => by subst hy₃; exact hc i hi, fun i => by subst hy₃; exact ht i, hR⟩
  obtain ⟨y₄, hy₄, hL₄, -⟩ := ExecWithin.loop_count (index := rk C) (limit := na C) (N := A)
    (body := levelBody C)
    (LevelInv C w f A (f + 3 * A + 1) (f + 3 * A + 1 + GramGraphW.gsize A) (f + area A) x.mem vals
      Γ Γ' (GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d))
    (fun y hy => hy.1.1) (level_step C hw hG hfitT) (by omega) hL₀
  rw [hy₃k] at hy₄
  have htime : (A - k₀) * (levelTime C A + 2) ≤ A * (levelTime C A + 2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le A k₀)
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨hR₄, hM₄, -, hst₄⟩ := hL₄
  have hR₄' := hR₄
  obtain ⟨-, -, -, -, -, -, g_top, g_beta, g_half, g_one, g_zero, g_tau⟩ := hR₄'
  obtain ⟨hM₄₀, hM₄h, -, -⟩ := hM₄
  rcases hst₄ with ⟨hfail, hRn⟩ | ⟨hfail, P, τ, -, -, hτ₄, hReq⟩
  · unfold outCode
    dsimp only
    wram_exec [hfail, g_zero, g_one, g_tau, g_top]
    refine ⟨?_, fun σ hσ => absurd hσ (by rw [hRn]; simp), by wram_simp, by wram_simp,
      fun a ha => ?_, by wram_simp [g_beta], by wram_simp [g_half]⟩
    · wram_simp; rw [hRn]; rfl
    · wram_simp; exact hM₄₀ a ha
  · rw [GramShell.indivSearchLoop_drop_length] at hReq
    unfold outCode
    dsimp only
    wram_exec [hfail, g_zero, g_one, g_tau, g_top]
    refine ⟨?_, fun σ hσ => ?_, by wram_simp, by wram_simp, fun a ha => ?_,
      by wram_simp [g_beta], by wram_simp [g_half]⟩
    · wram_simp; rw [hReq]; rfl
    · rw [hReq] at hσ
      obtain rfl := Option.some.inj hσ
      wram_simp
      refine ⟨by omega, hM₄h, fun i => ?_⟩
      have := hτ₄ i
      rw [show f + 2 * A + 1 + (i : ℕ) = f + 2 * A + 1 + i from rfl] at this
      exact this
    · wram_simp; exact hM₄₀ a ha

end IndivSearchW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace GramShell

open Algorithm

/-- `findIso` for equal sizes is the search from level `0` without initial test. -/
theorem findIso_eq_searchF (O : GraphIsoOracle) {A : ℕ} (Γ Γ' : Fin A → Fin A → ℚ) :
    findIso O Γ Γ' =
      searchF (queryF O (gramVals Γ Γ') Γ Γ') [] 0 (Equiv.refl (Fin A)) false := by
  simp only [findIso, searchF, dite_true, finCongr_refl, List.drop_zero, Bool.false_eq_true,
    ite_false]
  rfl

/-- `findIso` for different sizes fails. -/
theorem findIso_of_ne (O : GraphIsoOracle) {A A' : ℕ} (Γ : Fin A → Fin A → ℚ)
    (Γ' : Fin A' → Fin A' → ℚ) (h : A ≠ A') : findIso O Γ Γ' = none := by
  simp [findIso, h]

/-- `autRep` is the search from level `i + 1` with initial test. -/
theorem autRep_eq_searchF (O : GraphIsoOracle) {A : ℕ} (Γ : Fin A → Fin A → ℚ) (i j : Fin A) :
    autRep O Γ i j =
      searchF (queryF O (gramVals Γ Γ) Γ Γ) (levelUpTo i) (i + 1) (Equiv.swap i j) true := by
  simp only [autRep, searchF, levelAbove_eq_drop, ite_true]
  rfl

/-- The color indices are at most `A² + A'²`. -/
theorem idxOf_gramVals_le {A A' : ℕ} (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ)
    (q : ℚ) (hq : q ∈ entryList Γ Γ') : (gramVals Γ Γ').idxOf q ≤ A * A + A' * A' := by
  have hmem : q ∈ gramVals Γ Γ' := by rw [gramVals_eq_entryList]; exact List.mem_dedup.2 hq
  have h1 := List.idxOf_lt_length_iff.2 hmem
  have h2 : (gramVals Γ Γ').length ≤ (entryList Γ Γ').length := by
    rw [gramVals_eq_entryList]; exact (List.dedup_sublist _).length_le
  rw [length_entryList] at h2
  omega

theorem mem_entryList_left {A A' : ℕ} (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ)
    (a b : Fin A) : Γ a b ∈ entryList Γ Γ' := by
  simp only [entryList, List.mem_append, List.mem_map]
  exact Or.inl ⟨(a, b), by simp [gramPairs], rfl⟩

theorem mem_entryList_right {A A' : ℕ} (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ)
    (a b : Fin A') : Γ' a b ∈ entryList Γ Γ' := by
  simp only [entryList, List.mem_append, List.mem_map]
  exact Or.inr ⟨(a, b), by simp [gramPairs], rfl⟩

end GramShell

/-! ### The representative search `findIso` -/

namespace FindIsoW

open Algorithm

variable {O : GraphIsoOracle}

/-- The bank of `GramColorsW` (registers `0, …, 51`). -/
def gK (C : GraphIsoCode O) : Fin 52 → Fin (C.r + 90) := Fin.castLE (by omega)
/-- The bank of `IndivSearchW` (registers `0, …, C.r + 59`). -/
def gI (C : GraphIsoCode O) : Fin (C.r + 60) → Fin (C.r + 90) := Fin.castLE (by omega)

theorem gK_injective (C : GraphIsoCode O) : (gK C).Injective := Fin.castLE_injective _
theorem gI_injective (C : GraphIsoCode O) : (gI C).Injective := Fin.castLE_injective _

theorem gK_ne (C : GraphIsoCode O) {q : Fin (C.r + 90)} (hq : C.r + 60 ≤ q.val) (j : Fin 52) :
    gK C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gK] at this; omega

theorem gI_ne (C : GraphIsoCode O) {q : Fin (C.r + 90)} (hq : C.r + 60 ≤ q.val)
    (j : Fin (C.r + 60)) : gI C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gI] at this; omega

/-- The address of `Γ` (`MatAt`, preserved). -/
def pg (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 60, by omega⟩
/-- The address of `Γ'` (`MatAt`, preserved). -/
def pg2 (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 61, by omega⟩
/-- The radix (preserved). -/
def beta (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 62, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 63, by omega⟩
/-- The frontier. -/
def frontier (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 64, by omega⟩
/-- The answer: `1` if a Gram isomorphism was found. -/
def flag (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 65, by omega⟩
/-- The result: the address of the Gram isomorphism (`FinEquivAt`). -/
def res (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 66, by omega⟩
/-- `A`. -/
def na (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 67, by omega⟩
/-- `A'`. -/
def nb (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 68, by omega⟩
/-- The initial colors (all `0`). -/
def c0 (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 69, by omega⟩
/-- The initial bijection (the identity). -/
def t0 (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 70, by omega⟩
/-- Loop index. -/
def ri (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 71, by omega⟩
/-- Scratch. -/
def rs (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 72, by omega⟩
/-- Constant one. -/
def one (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 73, by omega⟩
/-- Constant zero. -/
def zero (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 74, by omega⟩
/-- The color indices of `Γ`. -/
def cs1 (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 75, by omega⟩
/-- The color indices of `Γ'`. -/
def cs2 (C : GraphIsoCode O) : Fin (C.r + 90) := ⟨C.r + 76, by omega⟩

/-- The initial colors `0` and the identity, entry `i`. -/
def initBody (C : GraphIsoCode O) : Code .standard (C.r + 90) :=
  let c0 := c0 C; let t0 := t0 C; let i := ri C; let s := rs C; let one := one C
  let zero := zero C
  ram[ s ← c0 + i; *s ← zero; s ← t0 + i; *s ← i; i ← i + one ]

/-- **The representative search** (`findIso`): the size test; the color indices
(`GramColorsW`); the initial colors and bijection; the individualization search from level `0`
without initial test (`IndivSearchW`). -/
def program (C : GraphIsoCode O) : Code .standard (C.r + 90) :=
  let pg := pg C; let pg2 := pg2 C; let beta := beta C; let half := half C
  let frontier := frontier C; let flag := flag C; let res := res C; let na := na C; let nb := nb C
  let c0 := c0 C; let t0 := t0 C; let i := ri C; let s := rs C; let one := one C
  let zero := zero C; let cs1 := cs1 C; let cs2 := cs2 C
  let kPg := gK C GramColorsW.pg; let kPg2 := gK C GramColorsW.pg2
  let kFr := gK C GramColorsW.frontier; let kRes := gK C GramColorsW.res
  let kRes2 := gK C GramColorsW.res2
  let sPcs := gI C (IndivSearchW.pcs C); let sPct := gI C (IndivSearchW.pct C)
  let sPc0 := gI C (IndivSearchW.pc0 C); let sPt0 := gI C (IndivSearchW.pt0 C)
  let sNa := gI C (IndivSearchW.na C); let sK0 := gI C (IndivSearchW.k0 C)
  let sDinit := gI C (IndivSearchW.dinit C); let sBeta := gI C (IndivSearchW.beta C)
  let sHalf := gI C (IndivSearchW.half C); let sFr := gI C (IndivSearchW.frontier C)
  let sFlag := gI C (IndivSearchW.flag C); let sRes := gI C (IndivSearchW.res C)
  ram[ one ← #1; zero ← #0; na ← *pg; nb ← *pg2;
    if na = nb then [
      kPg ← pg; kPg2 ← pg2; kFr ← frontier; ⟪GramColorsW.program.rename (gK C)⟫;
      cs1 ← kRes; cs2 ← kRes2; frontier ← kFr;
      c0 ← frontier; t0 ← c0 + na; i ← #0;
      while i < na do [ ⟪initBody C⟫ ];
      s ← t0 + na; frontier ← s;
      sPcs ← cs1; sPct ← cs2; sPc0 ← c0; sPt0 ← t0; sNa ← na; sK0 ← zero; sDinit ← zero;
      sBeta ← beta; sHalf ← half; sFr ← frontier;
      ⟪(IndivSearchW.program C).rename (gI C)⟫;
      flag ← sFlag; res ← sRes; frontier ← sFr
    ] else [ flag ← zero; res ← frontier ] ]

/-- **The instruction bound** of `findIso` on `A` points with entries of at most `ℓ` digits: the
color indices, the initial arrays and the search (`A` levels of at most `A` queries). -/
def time (C : GraphIsoCode O) (A ℓ : ℕ) : ℕ :=
  GramColorsW.time A A ℓ + (A * (5 + 2) + 2) + IndivSearchW.time C A false + 40

/-- The cells used: the color indices, the initial arrays, the search, and the room of one call
of the cited program. -/
def alloc (C : GraphIsoCode O) (A A' : ℕ) : ℕ :=
  GramColorsW.alloc A A' + 2 * A + IndivSearchW.alloc C A

/-- The invariant of the initial arrays after `j` entries. -/
def InitInv (C : GraphIsoCode O) (m₀ : ℕ → ℕ) (C0 T0 A : ℕ) (j : ℕ) (y : Data (C.r + 90)) :
    Prop :=
  y.regs (c0 C) = C0 ∧ y.regs (t0 C) = T0 ∧ y.regs (one C) = 1 ∧ y.regs (zero C) = 0 ∧
    y.regs (na C) = A ∧ (∀ i < j, y.mem (C0 + i) = 0 ∧ y.mem (T0 + i) = i) ∧
    ∀ a, (∀ i < j, a ≠ C0 + i ∧ a ≠ T0 + i) → y.mem a = m₀ a

theorem init_step (C : GraphIsoCode O) {w : ℕ} {m₀ : ℕ → ℕ} {C0 A : ℕ}
    (hfit : Fits w (C0 + A + A)) (y : Data (C.r + 90))
    (hy : InitInv C m₀ C0 (C0 + A) A (y.regs (ri C)) y) (hlt : y.regs (ri C) < A) :
    ∃ z, ExecWithin w (initBody C) y z 5 ∧ InitInv C m₀ C0 (C0 + A) A (y.regs (ri C) + 1) z ∧
      z.regs (ri C) = y.regs (ri C) + 1 := by
  obtain ⟨g_c0, g_t0, g_one, g_zero, g_na, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs (ri C) = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have f₁ : Fits w (C0 + j) := hfit.of_le (by omega)
  have f₂ : Fits w (C0 + A + j) := hfit.of_le (by omega)
  have f₃ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold initBody
  dsimp only
  wram_exec [g_c0, g_t0, hj, g_zero, g_one]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [g_c0], by wram_simp [g_t0], by wram_simp [g_one], by wram_simp [g_zero],
    by wram_simp [g_na], fun i hi => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · obtain ⟨h₁, h₂⟩ := hdone i hi
      exact ⟨by wram_simp; exact h₁, by wram_simp; exact h₂⟩
    · subst hi
      exact ⟨by wram_simp, by wram_simp⟩
  · obtain ⟨h₁, h₂⟩ := ha j (by omega)
    wram_simp
    exact hrest a fun i hi => ha i (by omega)

set_option maxHeartbeats 1000000 in
/-- **`findIso` on the word RAM.** For the cited program `C` of [Bab16], Gram matrices `Γ`
(`A × A`) at `pg` and `Γ'` (`A' × A'`) at `pg2` (`MatAt`) below the frontier `f`, entries of at most
`ℓ` digits, the radix in `beta`, `w / 2` in `half`, and `f + alloc C A A'` fitting a word, the
program sets `flag` to `1` exactly when `findIso O Γ Γ'` succeeds, and then `res` points to the
returned Gram isomorphism (`FinEquivAt`), within `time C A ℓ` instructions. All new data lie in
`[f, frontier)`, memory below `f` and the registers `beta`, `half`, `pg`, `pg2` are unchanged. -/
theorem exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 90)) {A A' ℓ f : ℕ}
    {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hG : MatAt w x.mem (x.regs (pg C)) Γ f) (hG' : MatAt w x.mem (x.regs (pg2 C)) Γ' f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hℓ' : ∀ a b, ratDigits w (Γ' a b) ≤ ℓ)
    (hfit : Fits w (f + alloc C A A')) :
    ∃ y, ExecWithin w (program C) x y (time C A ℓ) ∧
      y.regs (flag C) = (findIso O Γ Γ').isSome.toNat ∧
      (∀ σ, findIso O Γ Γ' = some σ →
        FinEquivAt w y.mem (y.regs (res C)) σ (y.regs (frontier C))) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C A A' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pg2 C) = x.regs (pg2 C) := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs (pg2 C) = p := ⟨_, rfl⟩
  rw [hPG] at hG ⊢
  rw [hPG2] at hG' ⊢
  have hGA : x.mem PG = A := hG.2.1
  have hGA' : x.mem PG2 = A' := hG'.2.1
  have hal : alloc C A A' = GramColorsW.alloc A A' + 2 * A + IndivSearchW.alloc C A := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have s_c := fun (q : Fin (C.r + 90)) (hq : C.r + 60 ≤ q.val) => gK_ne C hq
  have s_i := fun (q : Fin (C.r + 90)) (hq : C.r + 60 ≤ q.val) => gI_ne C hq
  have hinjK := gK_injective C
  have hinjI := gI_injective C
  by_cases hAA : A = A'
  · subst hAA
    have hcal : GramColorsW.alloc A A = 3 * (A * A + A * A) := rfl
    have har : IndivSearchW.area A ≤ IndivSearchW.alloc C A := by
      unfold IndivSearchW.alloc; omega
    unfold program time
    dsimp only
    wram_exec [hPG, hPG2, hGA, hGA', hf]
    -- the color indices
    refine WP.name fun x₁ hx₁ => ?_
    have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (GramColorsW.exec hw (x₁.comap (gK C)) (A := A) (A' := A) (ℓ := ℓ) (f := f)
      (Γ := Γ) (Γ' := Γ')
      (by show x₁.regs (gK C GramColorsW.frontier) = f; subst hx₁; wram_simp [hf])
      (by show MatAt w x₁.mem (x₁.regs (gK C GramColorsW.pg)) Γ f
          rw [hx₁m, show x₁.regs (gK C GramColorsW.pg) = PG by subst hx₁; wram_simp [hPG]]
          exact hG)
      (by show MatAt w x₁.mem (x₁.regs (gK C GramColorsW.pg2)) Γ' f
          rw [hx₁m, show x₁.regs (gK C GramColorsW.pg2) = PG2 by subst hx₁; wram_simp [hPG2]]
          exact hG')
      hℓ hℓ' (hfit.of_le (by omega)))
      renamed hinjK with y₂ ⟨⟨hres₂, hres2₂, hidx₂, hidx2₂, hfr₂, hlow₂, -, -⟩, hout₂⟩
    have o₂ : ∀ q : Fin (C.r + 90), C.r + 60 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
      hout₂ q (s_c q hq)
    have y₂na : y₂.regs (na C) = A := by rw [o₂ _ (by simp [na])]; subst hx₁; wram_simp [hGA]
    have y₂one : y₂.regs (one C) = 1 := by rw [o₂ _ (by simp [one])]; subst hx₁; wram_simp
    have y₂zero : y₂.regs (zero C) = 0 := by rw [o₂ _ (by simp [zero])]; subst hx₁; wram_simp
    wram_exec [hres₂, hres2₂, hfr₂, y₂na]
    -- the initial arrays
    refine WP.name fun x₃ hx₃ => ?_
    have hx₃i : x₃.regs (ri C) = 0 := by subst hx₃; wram_simp
    have hx₃m : x₃.mem = y₂.mem := by subst hx₃; rfl
    set F₁ := f + GramColorsW.alloc A A with hF₁
    have fF : Fits w (F₁ + A + A) := hfit.of_le (by omega)
    have hI₀ : InitInv C y₂.mem F₁ (F₁ + A) A (x₃.regs (ri C)) x₃ := by
      rw [hx₃i]
      refine ⟨by subst hx₃; wram_simp, by subst hx₃; wram_simp, by subst hx₃; wram_simp [y₂one],
        by subst hx₃; wram_simp [y₂zero], by subst hx₃; wram_simp [y₂na],
        fun i hi => absurd hi (Nat.not_lt_zero _), fun a _ => by rw [hx₃m]⟩
    obtain ⟨x₄, hrun₄, hI₄, -⟩ := ExecWithin.loop_count (index := ri C) (limit := na C) (N := A)
      (body := initBody C) (InitInv C y₂.mem F₁ (F₁ + A) A) (fun y hy => hy.2.2.2.2.1)
      (init_step C fF) (by omega) hI₀
    rw [hx₃i, Nat.sub_zero] at hrun₄
    obtain ⟨-, -, -, -, -, hdone₄, hrest₄⟩ := hI₄
    have pres₄ : ∀ q : Fin (C.r + 90), q ≠ rs C → q ≠ ri C → x₄.regs q = x₃.regs q :=
      fun q h₁ h₂ => hrun₄.regs_eq (by simp [initBody, Code.Preserves, Op.dest, Op.bin,
        Ne.symm h₁, Ne.symm h₂])
    have x₄t0 : x₄.regs (t0 C) = F₁ + A := by
      rw [pres₄ _ (by simp [Fin.ext_iff, t0, rs]) (by simp [Fin.ext_iff, t0, ri])]
      subst hx₃; wram_simp
    have x₄na : x₄.regs (na C) = A := by
      rw [pres₄ _ (by simp [Fin.ext_iff, na, rs]) (by simp [Fin.ext_iff, na, ri])]
      subst hx₃; wram_simp [y₂na]
    have x₄c0 : x₄.regs (c0 C) = F₁ := by
      rw [pres₄ _ (by simp [Fin.ext_iff, c0, rs]) (by simp [Fin.ext_iff, c0, ri])]
      subst hx₃; wram_simp
    have x₄cs1 : x₄.regs (cs1 C) = f + 2 * (A * A + A * A) := by
      rw [pres₄ _ (by simp [Fin.ext_iff, cs1, rs]) (by simp [Fin.ext_iff, cs1, ri])]
      subst hx₃; wram_simp
    have x₄cs2 : x₄.regs (cs2 C) = f + 2 * (A * A + A * A) + A * A := by
      rw [pres₄ _ (by simp [Fin.ext_iff, cs2, rs]) (by simp [Fin.ext_iff, cs2, ri])]
      subst hx₃; wram_simp
    have x₄zero : x₄.regs (zero C) = 0 := by
      rw [pres₄ _ (by simp [Fin.ext_iff, zero, rs]) (by simp [Fin.ext_iff, zero, ri])]
      subst hx₃; wram_simp [y₂zero]
    have x₄beta : x₄.regs (beta C) = radix w := by
      rw [pres₄ _ (by simp [Fin.ext_iff, beta, rs]) (by simp [Fin.ext_iff, beta, ri])]
      subst hx₃; wram_simp; rw [o₂ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
    have x₄half : x₄.regs (half C) = w / 2 := by
      rw [pres₄ _ (by simp [Fin.ext_iff, half, rs]) (by simp [Fin.ext_iff, half, ri])]
      subst hx₃; wram_simp; rw [o₂ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
    have x₄pg : x₄.regs (pg C) = PG := by
      rw [pres₄ _ (by simp [Fin.ext_iff, pg, rs]) (by simp [Fin.ext_iff, pg, ri])]
      subst hx₃; wram_simp; rw [o₂ _ (by simp [pg])]; subst hx₁; wram_simp [hPG]
    have x₄pg2 : x₄.regs (pg2 C) = PG2 := by
      rw [pres₄ _ (by simp [Fin.ext_iff, pg2, rs]) (by simp [Fin.ext_iff, pg2, ri])]
      subst hx₃; wram_simp; rw [o₂ _ (by simp [pg2])]; subst hx₁; wram_simp [hPG2]
    have hm₄ : ∀ a < F₁, x₄.mem a = y₂.mem a := fun a ha => hrest₄ a fun i _ => ⟨by omega, by omega⟩
    refine WP.of_execWithin hrun₄ ?_
    wram_exec [x₄t0, x₄na, x₄cs1, x₄cs2, x₄c0, x₄zero, x₄beta, x₄half]
    -- the search
    refine WP.name fun x₅ hx₅ => ?_
    have hx₅m : x₅.mem = x₄.mem := by subst hx₅; rfl
    have hcvΓ : ∀ a b, (Algorithm.gramVals Γ Γ').idxOf (Γ a b) ≤ 2 * (A * A) := fun a b =>
      (GramShell.idxOf_gramVals_le Γ Γ' _ (GramShell.mem_entryList_left Γ Γ' a b)).trans
        (by omega)
    have hcvΓ' : ∀ a b, (Algorithm.gramVals Γ Γ').idxOf (Γ' a b) ≤ 2 * (A * A) := fun a b =>
      (GramShell.idxOf_gramVals_le Γ Γ' _ (GramShell.mem_entryList_right Γ Γ' a b)).trans
        (by omega)
    wram_call (IndivSearchW.exec C hw (x₅.comap (gI C)) (A := A) (f := F₁ + A + A) (k₀ := 0)
      (vals := Algorithm.gramVals Γ Γ') (Γ := Γ) (Γ' := Γ') (P₀ := []) (τ₀ := Equiv.refl _)
      (d := false)
      (by show x₅.regs (gI C (IndivSearchW.beta C)) = _; subst hx₅; wram_simp [x₄beta])
      (by show x₅.regs (gI C (IndivSearchW.half C)) = _; subst hx₅; wram_simp [x₄half])
      (by show x₅.regs (gI C (IndivSearchW.frontier C)) = _; subst hx₅; wram_simp [x₄t0, x₄na])
      (by show x₅.regs (gI C (IndivSearchW.na C)) = _; subst hx₅; wram_simp [x₄na])
      (by show x₅.regs (gI C (IndivSearchW.k0 C)) = _; subst hx₅; wram_simp [x₄zero])
      (by show x₅.regs (gI C (IndivSearchW.dinit C)) = _; subst hx₅; wram_simp [x₄zero]; rfl)
      (by show x₅.regs (gI C (IndivSearchW.pcs C)) + A * A ≤ _
          subst hx₅; wram_simp [x₄cs1]; omega)
      (by show x₅.regs (gI C (IndivSearchW.pct C)) + A * A ≤ _
          subst hx₅; wram_simp [x₄cs2]; omega)
      (by intro a b
          show x₅.mem (x₅.regs (gI C (IndivSearchW.pcs C)) + (a * A + b)) = _
          have e : x₅.regs (gI C (IndivSearchW.pcs C)) = f + 2 * (A * A + A * A) := by
            subst hx₅; wram_simp [x₄cs1]
          have hab : (a : ℕ) * A + b < A * A := by
            have ha := a.2; have hb := b.2
            have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
          rw [e, hx₅m, hm₄ _ (by omega)]
          exact hidx₂ a b)
      (by intro a b
          show x₅.mem (x₅.regs (gI C (IndivSearchW.pct C)) + (a * A + b)) = _
          have e : x₅.regs (gI C (IndivSearchW.pct C)) = f + 2 * (A * A + A * A) + A * A := by
            subst hx₅; wram_simp [x₄cs2]
          have hab : (a : ℕ) * A + b < A * A := by
            have ha := a.2; have hb := b.2
            have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
          rw [e, hx₅m, hm₄ _ (by omega)]
          exact hidx2₂ a b)
      hcvΓ hcvΓ'
      (by show x₅.regs (gI C (IndivSearchW.pc0 C)) + A ≤ _; subst hx₅; wram_simp [x₄c0]; omega)
      (by intro i
          show x₅.mem (x₅.regs (gI C (IndivSearchW.pc0 C)) + i) = _
          have e : x₅.regs (gI C (IndivSearchW.pc0 C)) = F₁ := by subst hx₅; wram_simp [x₄c0]
          rw [e, hx₅m, (hdone₄ i i.2).1, GramShell.indivColor_nil])
      (by show x₅.regs (gI C (IndivSearchW.pt0 C)) + A ≤ _; subst hx₅; wram_simp [x₄t0]; omega)
      (by intro i
          show x₅.mem (x₅.regs (gI C (IndivSearchW.pt0 C)) + i) = _
          have e : x₅.regs (gI C (IndivSearchW.pt0 C)) = F₁ + A := by subst hx₅; wram_simp [x₄t0]
          rw [e, hx₅m, (hdone₄ i i.2).2]
          rfl)
      (by simp) (by omega) (hfit.of_le (by omega)))
      renamed hinjI with y₆ ⟨⟨hflag₆, hperm₆, hfr₆, hres₆, hlow₆, -, -⟩, hout₆⟩
    have o₆ : ∀ q : Fin (C.r + 90), C.r + 60 ≤ q.val → y₆.regs q = x₅.regs q := fun q hq =>
      hout₆ q (s_i q hq)
    rw [← GramShell.findIso_eq_searchF] at hflag₆ hperm₆
    wram_exec [hflag₆, hfr₆]
    refine ⟨by wram_simp, fun σ hσ => ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp
      exact finEquivAt_iff_permAt.2 (hfr₆ ▸ hperm₆ σ hσ)
    · wram_simp
      rw [hlow₆ a (by omega), hx₅m, hm₄ a (by omega), hlow₂ a ha, hx₁m]
    · wram_simp; rw [o₆ _ (by simp [beta])]; subst hx₅; wram_simp [x₄beta]
    · wram_simp; rw [o₆ _ (by simp [half])]; subst hx₅; wram_simp [x₄half]
    · wram_simp; rw [o₆ _ (by simp [pg])]; subst hx₅; wram_simp [x₄pg]
    · wram_simp; rw [o₆ _ (by simp [pg2])]; subst hx₅; wram_simp [x₄pg2]
  · unfold program time
    dsimp only
    wram_exec [hPG, hPG2, hGA, hGA', hf]
    refine ⟨?_, fun σ hσ => ?_, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega,
      fun a _ => ?_,
      by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hPG], by wram_simp [hPG2]⟩
    · wram_simp; rw [GramShell.findIso_of_ne O Γ Γ' hAA]; rfl
    · rw [GramShell.findIso_of_ne O Γ Γ' hAA] at hσ; exact absurd hσ (by simp)
    · wram_simp

end FindIsoW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### One coset representative `autRep` -/

namespace AutRepW

open Algorithm

variable {O : GraphIsoOracle}

/-- The bank of `IndivSearchW` (registers `0, …, C.r + 59`). -/
def gI (C : GraphIsoCode O) : Fin (C.r + 60) → Fin (C.r + 80) := Fin.castLE (by omega)

theorem gI_injective (C : GraphIsoCode O) : (gI C).Injective := Fin.castLE_injective _

theorem gI_ne (C : GraphIsoCode O) {q : Fin (C.r + 80)} (hq : C.r + 60 ≤ q.val)
    (j : Fin (C.r + 60)) : gI C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gI] at this; omega

/-- The color indices of `Γ` for `gramVals Γ Γ` (preserved). -/
def pc (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 60, by omega⟩
/-- `A` (preserved). -/
def na (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 61, by omega⟩
/-- The level `i` (preserved). -/
def ii (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 62, by omega⟩
/-- The image `j` (preserved). -/
def jj (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 63, by omega⟩
/-- The radix (preserved). -/
def beta (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 64, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 65, by omega⟩
/-- The frontier. -/
def frontier (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 66, by omega⟩
/-- The answer: `1` if a representative was found. -/
def flag (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 67, by omega⟩
/-- The result: the address of the representative (`PermAt`). -/
def res (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 68, by omega⟩
/-- The initial colors. -/
def c0 (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 69, by omega⟩
/-- The initial bijection. -/
def t0 (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 70, by omega⟩
/-- Loop index. -/
def ru (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 71, by omega⟩
/-- Scratch. -/
def rt (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 72, by omega⟩
/-- Scratch. -/
def rs (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 73, by omega⟩
/-- Constant one. -/
def one (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 74, by omega⟩
/-- Constant zero. -/
def zero (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 75, by omega⟩
/-- The first level `i + 1`. -/
def kz (C : GraphIsoCode O) : Fin (C.r + 80) := ⟨C.r + 76, by omega⟩

/-- The color of the point `u` in `levelUpTo i`: `u + 1` for `u ≤ i`, else `0`. -/
def colV (C : GraphIsoCode O) : Code .standard (C.r + 80) :=
  let ii := ii C; let u := ru C; let t := rt C; let one := one C; let zero := zero C
  ram[ if ii < u then [ t ← zero ] else [ t ← u + one ] ]

/-- The image of the point `u` under the transposition of `i` and `j`. -/
def tauV (C : GraphIsoCode O) : Code .standard (C.r + 80) :=
  let ii := ii C; let jj := jj C; let u := ru C; let t := rt C
  ram[ if u = ii then [ t ← jj ] else [ if u = jj then [ t ← ii ] else [ t ← u ] ] ]

/-- The initial color and bijection at the point `u`. -/
def initBody (C : GraphIsoCode O) : Code .standard (C.r + 80) :=
  let c0 := c0 C; let t0 := t0 C; let u := ru C; let t := rt C; let s := rs C; let one := one C
  ram[ ⟪colV C⟫; s ← c0 + u; *s ← t; ⟪tauV C⟫; s ← t0 + u; *s ← t; u ← u + one ]

/-- **One coset representative** (`autRep O Γ i j`) from the color indices of `Γ`: the colors of
`levelUpTo i`, the transposition `swap i j`, and the individualization search from level `i + 1`
with initial test (`IndivSearchW`, `dinit = 1`). -/
def program (C : GraphIsoCode O) : Code .standard (C.r + 80) :=
  let pc := pc C; let na := na C; let ii := ii C; let beta := beta C; let half := half C
  let frontier := frontier C; let flag := flag C; let res := res C; let c0 := c0 C
  let t0 := t0 C; let u := ru C; let s := rs C; let one := one C; let zero := zero C
  let kz := kz C
  let sPcs := gI C (IndivSearchW.pcs C); let sPct := gI C (IndivSearchW.pct C)
  let sPc0 := gI C (IndivSearchW.pc0 C); let sPt0 := gI C (IndivSearchW.pt0 C)
  let sNa := gI C (IndivSearchW.na C); let sK0 := gI C (IndivSearchW.k0 C)
  let sDinit := gI C (IndivSearchW.dinit C); let sBeta := gI C (IndivSearchW.beta C)
  let sHalf := gI C (IndivSearchW.half C); let sFr := gI C (IndivSearchW.frontier C)
  let sFlag := gI C (IndivSearchW.flag C); let sRes := gI C (IndivSearchW.res C)
  ram[ one ← #1; zero ← #0;
    c0 ← frontier; t0 ← c0 + na; u ← #0;
    while u < na do [ ⟪initBody C⟫ ];
    s ← t0 + na; frontier ← s; kz ← ii + one;
    sPcs ← pc; sPct ← pc; sPc0 ← c0; sPt0 ← t0; sNa ← na; sK0 ← kz; sDinit ← one;
    sBeta ← beta; sHalf ← half; sFr ← frontier;
    ⟪(IndivSearchW.program C).rename (gI C)⟫;
    flag ← sFlag; res ← sRes; frontier ← sFr ]

/-- The instruction bound: the initial arrays and the search with initial test. -/
def time (C : GraphIsoCode O) (A : ℕ) : ℕ :=
  A * (15 + 2) + 2 + IndivSearchW.time C A true + 30

/-- The cells used: the initial arrays and the search. -/
def alloc (C : GraphIsoCode O) (A : ℕ) : ℕ := 2 * A + IndivSearchW.alloc C A

theorem colV_exec (C : GraphIsoCode O) {w i u : ℕ} (y : Data (C.r + 80)) (hi : y.regs (ii C) = i)
    (hu : y.regs (ru C) = u) (hone : y.regs (one C) = 1) (hzero : y.regs (zero C) = 0)
    (hfit : Fits w (u + 1)) :
    ∃ z, ExecWithin w (colV C) y z 3 ∧ z.regs (rt C) = (if i < u then 0 else u + 1) ∧
      z.mem = y.mem ∧ ∀ q, q ≠ rt C → z.regs q = y.regs q := by
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold colV
  dsimp only
  wram_exec [hi, hu, hone, hzero]
  all_goals refine ⟨?_, rfl, fun q hq => by wram_simp⟩
  all_goals wram_simp
  all_goals (split_ifs; omega)

theorem tauV_exec (C : GraphIsoCode O) {w i j u : ℕ} (y : Data (C.r + 80))
    (hi : y.regs (ii C) = i) (hj : y.regs (jj C) = j) (hu : y.regs (ru C) = u) :
    ∃ z, ExecWithin w (tauV C) y z 5 ∧
      z.regs (rt C) = (if u = i then j else if u = j then i else u) ∧
      z.mem = y.mem ∧ ∀ q, q ≠ rt C → z.regs q = y.regs q := by
  unfold tauV
  dsimp only
  wram_exec [hi, hj, hu]
  all_goals refine ⟨?_, rfl, fun q hq => by wram_simp⟩
  all_goals wram_simp
  all_goals (split_ifs; omega)

/-- The color of `u` in `levelUpTo i`, as a word. -/
def colv (i u : ℕ) : ℕ := if i < u then 0 else u + 1

/-- The image of `u` under the transposition of `i` and `j`, as a word. -/
def tauv (i j u : ℕ) : ℕ := if u = i then j else if u = j then i else u

/-- The invariant of the initial arrays after `k` points. -/
def InitInv (C : GraphIsoCode O) (m₀ : ℕ → ℕ) (i j C0 A : ℕ) (k : ℕ) (y : Data (C.r + 80)) :
    Prop :=
  y.regs (c0 C) = C0 ∧ y.regs (t0 C) = C0 + A ∧ y.regs (one C) = 1 ∧ y.regs (zero C) = 0 ∧
    y.regs (na C) = A ∧ y.regs (ii C) = i ∧ y.regs (jj C) = j ∧
    (∀ u < k, y.mem (C0 + u) = colv i u ∧ y.mem (C0 + A + u) = tauv i j u) ∧
    ∀ a, (∀ u < k, a ≠ C0 + u ∧ a ≠ C0 + A + u) → y.mem a = m₀ a

theorem init_step (C : GraphIsoCode O) {w : ℕ} {m₀ : ℕ → ℕ} {i j C0 A : ℕ}
    (hfit : Fits w (C0 + A + A + 1)) (y : Data (C.r + 80))
    (hy : InitInv C m₀ i j C0 A (y.regs (ru C)) y) (hlt : y.regs (ru C) < A) :
    ∃ z, ExecWithin w (initBody C) y z 15 ∧ InitInv C m₀ i j C0 A (y.regs (ru C) + 1) z ∧
      z.regs (ru C) = y.regs (ru C) + 1 := by
  obtain ⟨g_c0, g_t0, g_one, g_zero, g_na, g_i, g_j, hdone, hrest⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs (ru C) = k := ⟨_, rfl⟩
  rw [hk] at hdone hrest hlt ⊢
  have f₁ : Fits w (k + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (C0 + k) := hfit.of_le (by omega)
  have f₃ : Fits w (C0 + A + k) := hfit.of_le (by omega)
  obtain ⟨z₁, hz₁, hv₁, hm₁, hr₁⟩ := colV_exec C y g_i hk g_one g_zero f₁
  have z₁c0 : z₁.regs (c0 C) = C0 := by rw [hr₁ _ (by simp [Fin.ext_iff, c0, rt]), g_c0]
  have z₁u : z₁.regs (ru C) = k := by rw [hr₁ _ (by simp [Fin.ext_iff, ru, rt]), hk]
  unfold initBody
  dsimp only
  wram_exec
  refine WP.of_execWithin hz₁ ?_
  wram_exec [z₁c0, z₁u, hv₁]
  refine WP.name fun y₂ hy₂ => ?_
  obtain ⟨z₂, hz₂, hv₂, hm₂, hr₂⟩ := tauV_exec C (w := w) y₂ (i := i) (j := j) (u := k)
    (by subst hy₂; wram_simp; rw [hr₁ _ (by simp [Fin.ext_iff, ii, rt]), g_i])
    (by subst hy₂; wram_simp; rw [hr₁ _ (by simp [Fin.ext_iff, jj, rt]), g_j])
    (by subst hy₂; wram_simp [z₁u])
  have pres : ∀ q : Fin (C.r + 80), q ≠ rt C → q ≠ rs C → z₂.regs q = y.regs q := fun q h₁ h₂ => by
    rw [hr₂ q h₁]; subst hy₂; wram_simp; rw [hr₁ q h₁]
  have z₂t0 : z₂.regs (t0 C) = C0 + A := by
    rw [pres _ (by simp [Fin.ext_iff, t0, rt]) (by simp [Fin.ext_iff, t0, rs]), g_t0]
  have z₂u : z₂.regs (ru C) = k := by
    rw [pres _ (by simp [Fin.ext_iff, ru, rt]) (by simp [Fin.ext_iff, ru, rs]), hk]
  have z₂one : z₂.regs (one C) = 1 := by
    rw [pres _ (by simp [Fin.ext_iff, one, rt]) (by simp [Fin.ext_iff, one, rs]), g_one]
  have hm₂' : z₂.mem = Function.update y.mem (C0 + k) (colv i k) := by
    rw [hm₂]; subst hy₂; simp [colv, hm₁]
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂t0, z₂u, hv₂, z₂one]
  refine ⟨?_, by wram_simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun a ha => ?_⟩
  · wram_simp; rw [pres _ (by simp [Fin.ext_iff, c0, rt]) (by simp [Fin.ext_iff, c0, rs]), g_c0]
  · wram_simp [z₂t0]
  · wram_simp [z₂one]
  · wram_simp; rw [pres _ (by simp [Fin.ext_iff, zero, rt]) (by simp [Fin.ext_iff, zero, rs]),
      g_zero]
  · wram_simp; rw [pres _ (by simp [Fin.ext_iff, na, rt]) (by simp [Fin.ext_iff, na, rs]), g_na]
  · wram_simp; rw [pres _ (by simp [Fin.ext_iff, ii, rt]) (by simp [Fin.ext_iff, ii, rs]), g_i]
  · wram_simp; rw [pres _ (by simp [Fin.ext_iff, jj, rt]) (by simp [Fin.ext_iff, jj, rs]), g_j]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
    · obtain ⟨h₁, h₂⟩ := hdone u hu
      have n₁ : C0 + u ≠ C0 + A + k := by omega
      have n₂ : C0 + u ≠ C0 + k := by omega
      have n₃ : C0 + A + u ≠ C0 + A + k := by omega
      have n₄ : C0 + A + u ≠ C0 + k := by omega
      refine ⟨?_, ?_⟩
      · wram_simp; rw [hm₂', Function.update_of_ne n₂, h₁]
      · wram_simp; rw [hm₂', Function.update_of_ne n₄, h₂]
    · subst hu
      have n₁ : C0 + u ≠ C0 + A + u := by omega
      refine ⟨?_, by wram_simp; rfl⟩
      wram_simp; rw [hm₂', Function.update_self]
  · obtain ⟨h₁, h₂⟩ := ha k (by omega)
    wram_simp
    rw [hm₂', Function.update_of_ne h₁]
    exact hrest a fun u hu => ha u (by omega)

theorem colv_eq {A : ℕ} (i t : Fin A) : colv i t = indivColor (levelUpTo i) t := by
  rw [GramShell.indivColor_levelUpTo]
  unfold colv
  split_ifs <;> omega

theorem tauv_eq {A : ℕ} (i j t : Fin A) : tauv i j t = (Equiv.swap i j t : ℕ) := by
  rw [Equiv.swap_apply_def]
  unfold tauv
  by_cases h₁ : t = i
  · subst h₁; simp
  · by_cases h₂ : t = j
    · subst h₂
      have : (t : ℕ) ≠ i := fun h => h₁ (Fin.ext h)
      simp [h₁, this]
    · have h₁' : (t : ℕ) ≠ i := fun h => h₁ (Fin.ext h)
      have h₂' : (t : ℕ) ≠ j := fun h => h₂ (Fin.ext h)
      simp [h₁, h₂, h₁', h₂']

set_option maxHeartbeats 1000000 in
/-- **`autRep` on the word RAM.** For the cited program `C` of [Bab16], the color indices
`(gramVals Γ Γ).idxOf (Γ a b)` of a Gram matrix on `A` points at `pc` below the frontier `f`,
points `i`, `j` in `ii`, `jj`, the radix in `beta`, `w / 2` in `half`, and `f + alloc C A`
fitting a word, the program sets `flag` to `1` exactly when `autRep O Γ i j` succeeds, and then
`res` points to the representative (`PermAt`), within `time C A` instructions. The frontier ends
at `f + 2A + area A`; memory below `f` and the input registers are unchanged. -/
theorem exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 80)) {A f : ℕ}
    {Γ : Fin A → Fin A → ℚ} {i j : Fin A}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hna : x.regs (na C) = A) (hi : x.regs (ii C) = i)
    (hj : x.regs (jj C) = j) (hpc : x.regs (pc C) + A * A ≤ f)
    (hc : ∀ a b : Fin A, x.mem (x.regs (pc C) + (a * A + b)) = (gramVals Γ Γ).idxOf (Γ a b))
    (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w (program C) x y (time C A) ∧
      y.regs (flag C) = (autRep O Γ i j).isSome.toNat ∧
      (∀ g, autRep O Γ i j = some g → PermAt w y.mem (y.regs (res C)) g (y.regs (frontier C))) ∧
      y.regs (frontier C) = f + 2 * A + IndivSearchW.area A ∧ y.regs (res C) = f + 2 * A + 2 * A ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (pc C) = x.regs (pc C) ∧ y.regs (na C) = A ∧ y.regs (ii C) = i ∧
      y.regs (jj C) = j ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 := by
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs (pc C) = p := ⟨_, rfl⟩
  rw [hPC] at hpc hc ⊢
  have hal : alloc C A = 2 * A + IndivSearchW.alloc C A := rfl
  have har : IndivSearchW.area A ≤ IndivSearchW.alloc C A := by unfold IndivSearchW.alloc; omega
  have harea : 1 ≤ IndivSearchW.area A := by unfold IndivSearchW.area; omega
  have hiA := i.2
  have hjA := j.2
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fA2 : Fits w (f + A + A) := hfit.of_le (by omega)
  have fi1 : Fits w ((i : ℕ) + 1) := hfit.of_le (by omega)
  have s_i := fun (q : Fin (C.r + 80)) (hq : C.r + 60 ≤ q.val) => gI_ne C hq
  have hinjI := gI_injective C
  unfold program time
  dsimp only
  wram_exec [hf, hna]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀u : x₀.regs (ru C) = 0 := by subst hx₀; wram_simp
  have hx₀m : x₀.mem = x.mem := by subst hx₀; rfl
  have hI₀ : InitInv C x₀.mem i j f A (x₀.regs (ru C)) x₀ := by
    rw [hx₀u]
    refine ⟨by subst hx₀; wram_simp [hf], by subst hx₀; wram_simp [hf, hna],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hna],
      by subst hx₀; wram_simp [hi], by subst hx₀; wram_simp [hj],
      fun u hu => absurd hu (Nat.not_lt_zero _), fun a _ => rfl⟩
  obtain ⟨x₁, hrun₁, hI₁, -⟩ := ExecWithin.loop_count (index := ru C) (limit := na C) (N := A)
    (body := initBody C) (InitInv C x₀.mem i j f A) (fun y hy => hy.2.2.2.2.1)
    (init_step C (hfit.of_le (by omega))) (by omega) hI₀
  rw [hx₀u, Nat.sub_zero] at hrun₁
  obtain ⟨x₁c0, x₁t0, x₁one, -, x₁na, x₁i, -, hdone₁, hrest₁⟩ := hI₁
  have pres₁ : ∀ q : Fin (C.r + 80), q ≠ rt C → q ≠ rs C → q ≠ ru C →
      x₁.regs q = x₀.regs q := fun q h₁ h₂ h₃ =>
    hrun₁.regs_eq (by simp [initBody, colV, tauV, Code.Preserves, Op.dest, Op.bin, Ne.symm h₁,
      Ne.symm h₂, Ne.symm h₃])
  have x₁pc : x₁.regs (pc C) = PC := by
    rw [pres₁ _ (by simp [Fin.ext_iff, pc, rt]) (by simp [Fin.ext_iff, pc, rs])
      (by simp [Fin.ext_iff, pc, ru])]; subst hx₀; wram_simp [hPC]
  have x₁beta : x₁.regs (beta C) = radix w := by
    rw [pres₁ _ (by simp [Fin.ext_iff, beta, rt]) (by simp [Fin.ext_iff, beta, rs])
      (by simp [Fin.ext_iff, beta, ru])]; subst hx₀; wram_simp [hbeta]
  have x₁half : x₁.regs (half C) = w / 2 := by
    rw [pres₁ _ (by simp [Fin.ext_iff, half, rt]) (by simp [Fin.ext_iff, half, rs])
      (by simp [Fin.ext_iff, half, ru])]; subst hx₀; wram_simp [hhalf]
  have x₁jj : x₁.regs (jj C) = j := by
    rw [pres₁ _ (by simp [Fin.ext_iff, jj, rt]) (by simp [Fin.ext_iff, jj, rs])
      (by simp [Fin.ext_iff, jj, ru])]; subst hx₀; wram_simp [hj]
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by
    rw [hrest₁ a fun u _ => ⟨by omega, by omega⟩, hx₀m]
  refine WP.of_execWithin hrun₁ ?_
  wram_exec [x₁t0, x₁na, x₁i, x₁one, x₁pc, x₁c0, x₁beta, x₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : x₂.mem = x₁.mem := by subst hx₂; rfl
  wram_call (IndivSearchW.exec C hw (x₂.comap (gI C)) (A := A) (f := f + A + A)
    (k₀ := (i : ℕ) + 1) (vals := Algorithm.gramVals Γ Γ) (Γ := Γ) (Γ' := Γ)
    (P₀ := levelUpTo i) (τ₀ := Equiv.swap i j) (d := true)
    (by show x₂.regs (gI C (IndivSearchW.beta C)) = _; subst hx₂; wram_simp [x₁beta])
    (by show x₂.regs (gI C (IndivSearchW.half C)) = _; subst hx₂; wram_simp [x₁half])
    (by show x₂.regs (gI C (IndivSearchW.frontier C)) = _; subst hx₂; wram_simp [x₁t0, x₁na])
    (by show x₂.regs (gI C (IndivSearchW.na C)) = _; subst hx₂; wram_simp [x₁na])
    (by show x₂.regs (gI C (IndivSearchW.k0 C)) = _; subst hx₂; wram_simp [x₁i])
    (by show x₂.regs (gI C (IndivSearchW.dinit C)) = _; subst hx₂; wram_simp [x₁one]; rfl)
    (by show x₂.regs (gI C (IndivSearchW.pcs C)) + A * A ≤ _; subst hx₂; wram_simp [x₁pc]; omega)
    (by show x₂.regs (gI C (IndivSearchW.pct C)) + A * A ≤ _; subst hx₂; wram_simp [x₁pc]; omega)
    (by intro a b
        show x₂.mem (x₂.regs (gI C (IndivSearchW.pcs C)) + (a * A + b)) = _
        have e : x₂.regs (gI C (IndivSearchW.pcs C)) = PC := by subst hx₂; wram_simp [x₁pc]
        have hab : (a : ℕ) * A + b < A * A := by
          have ha := a.2; have hb := b.2
          have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
        rw [e, hx₂m, hm₁ _ (by omega)]
        exact hc a b)
    (by intro a b
        show x₂.mem (x₂.regs (gI C (IndivSearchW.pct C)) + (a * A + b)) = _
        have e : x₂.regs (gI C (IndivSearchW.pct C)) = PC := by subst hx₂; wram_simp [x₁pc]
        have hab : (a : ℕ) * A + b < A * A := by
          have ha := a.2; have hb := b.2
          have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
        rw [e, hx₂m, hm₁ _ (by omega)]
        exact hc a b)
    (fun a b => (GramShell.idxOf_gramVals_le Γ Γ _ (GramShell.mem_entryList_left Γ Γ a b)).trans
      (by omega))
    (fun a b => (GramShell.idxOf_gramVals_le Γ Γ _ (GramShell.mem_entryList_left Γ Γ a b)).trans
      (by omega))
    (by show x₂.regs (gI C (IndivSearchW.pc0 C)) + A ≤ _; subst hx₂; wram_simp [x₁c0]; omega)
    (by intro t
        show x₂.mem (x₂.regs (gI C (IndivSearchW.pc0 C)) + t) = _
        have e : x₂.regs (gI C (IndivSearchW.pc0 C)) = f := by subst hx₂; wram_simp [x₁c0]
        rw [e, hx₂m, (hdone₁ t t.2).1, colv_eq])
    (by show x₂.regs (gI C (IndivSearchW.pt0 C)) + A ≤ _; subst hx₂; wram_simp [x₁t0]; omega)
    (by intro t
        show x₂.mem (x₂.regs (gI C (IndivSearchW.pt0 C)) + t) = _
        have e : x₂.regs (gI C (IndivSearchW.pt0 C)) = f + A := by subst hx₂; wram_simp [x₁t0]
        rw [e, hx₂m, (hdone₁ t t.2).2, tauv_eq])
    (by rw [GramShell.length_levelUpTo]) (by omega) (hfit.of_le (by omega)))
    renamed hinjI with y₃ ⟨⟨hflag₃, hperm₃, hfr₃, hres₃, hlow₃, -, -⟩, hout₃⟩
  have o₃ : ∀ q : Fin (C.r + 80), C.r + 60 ≤ q.val → y₃.regs q = x₂.regs q := fun q hq =>
    hout₃ q (s_i q hq)
  rw [← GramShell.autRep_eq_searchF] at hflag₃ hperm₃
  wram_exec [hflag₃, hfr₃, hres₃]
  refine ⟨by wram_simp, fun g hg => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    have := hperm₃ g hg
    rw [hres₃] at this
    rw [hfr₃] at this; exact this
  · wram_simp; rw [hlow₃ a (by omega), hx₂m, hm₁ a ha]
  · wram_simp; rw [o₃ _ (by simp [pc])]; subst hx₂; wram_simp [x₁pc]
  · wram_simp; rw [o₃ _ (by simp [na])]; subst hx₂; wram_simp [x₁na]
  · wram_simp; rw [o₃ _ (by simp [ii])]; subst hx₂; wram_simp [x₁i]
  · wram_simp; rw [o₃ _ (by simp [jj])]; subst hx₂; wram_simp [x₁jj]
  · wram_simp; rw [o₃ _ (by simp [beta])]; subst hx₂; wram_simp [x₁beta]
  · wram_simp; rw [o₃ _ (by simp [half])]; subst hx₂; wram_simp [x₁half]

end AutRepW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

theorem GramShell.filterMap_take_succ {α β : Type*} (f : α → Option β) (l : List α) {x : ℕ}
    (hx : x < l.length) :
    (l.take (x + 1)).filterMap f = (l.take x).filterMap f ++ (f l[x]).toList := by
  rw [List.take_add_one, List.filterMap_append, List.getElem?_eq_getElem hx]
  cases h : f l[x] <;> simp [h]

/-! ### The generators `autGens` -/

namespace AutGensW

open Algorithm

variable {O : GraphIsoOracle}

/-- The bank of `GramColorsW` (registers `0, …, 51`). -/
def gK (C : GraphIsoCode O) : Fin 52 → Fin (C.r + 110) := Fin.castLE (by omega)
/-- The bank of `AutRepW` (registers `0, …, C.r + 79`). -/
def gA (C : GraphIsoCode O) : Fin (C.r + 80) → Fin (C.r + 110) := Fin.castLE (by omega)

theorem gK_injective (C : GraphIsoCode O) : (gK C).Injective := Fin.castLE_injective _
theorem gA_injective (C : GraphIsoCode O) : (gA C).Injective := Fin.castLE_injective _

theorem gK_ne (C : GraphIsoCode O) {q : Fin (C.r + 110)} (hq : C.r + 80 ≤ q.val) (j : Fin 52) :
    gK C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gK] at this; omega

theorem gA_ne (C : GraphIsoCode O) {q : Fin (C.r + 110)} (hq : C.r + 80 ≤ q.val)
    (j : Fin (C.r + 80)) : gA C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gA] at this; omega

/-- The address of `Γ` (`MatAt`, preserved). -/
def pg (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 80, by omega⟩
/-- The radix (preserved). -/
def beta (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 81, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 82, by omega⟩
/-- The frontier. -/
def frontier (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 83, by omega⟩
/-- The result: the address of the list of generators (`PermListAt`). -/
def res (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 84, by omega⟩
/-- `A`. -/
def na (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 85, by omega⟩
/-- `A²`. -/
def nsq (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 86, by omega⟩
/-- The color indices of `Γ` for `gramVals Γ Γ`. -/
def cidx (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 87, by omega⟩
/-- The list of generators: the count, then `A²` pointer slots. -/
def lst (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 88, by omega⟩
/-- The number of generators found. -/
def cnt (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 89, by omega⟩
/-- The pair index `e = i A + j`. -/
def re (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 90, by omega⟩
/-- The level `i`. -/
def ii (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 91, by omega⟩
/-- The image `j`. -/
def jj (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 92, by omega⟩
/-- Scratch. -/
def rs (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 93, by omega⟩
/-- Scratch. -/
def rt (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 94, by omega⟩
/-- Constant one. -/
def one (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 95, by omega⟩
/-- Constant zero. -/
def zero (C : GraphIsoCode O) : Fin (C.r + 110) := ⟨C.r + 96, by omega⟩

/-- The representative for the pair `(i, j)`, appended to the list when it exists. -/
def genCall (C : GraphIsoCode O) : Code .standard (C.r + 110) :=
  let beta := beta C; let half := half C; let frontier := frontier C; let na := na C
  let cidx := cidx C; let lst := lst C; let cnt := cnt C; let ii := ii C; let jj := jj C
  let s := rs C; let t := rt C; let one := one C
  let aPc := gA C (AutRepW.pc C); let aNa := gA C (AutRepW.na C); let aI := gA C (AutRepW.ii C)
  let aJ := gA C (AutRepW.jj C); let aBeta := gA C (AutRepW.beta C)
  let aHalf := gA C (AutRepW.half C); let aFr := gA C (AutRepW.frontier C)
  let aFlag := gA C (AutRepW.flag C); let aRes := gA C (AutRepW.res C)
  ram[ aPc ← cidx; aNa ← na; aI ← ii; aJ ← jj; aBeta ← beta; aHalf ← half; aFr ← frontier;
    ⟪(AutRepW.program C).rename (gA C)⟫;
    frontier ← aFr; t ← aFlag;
    if t = one then [ s ← lst + one; s ← s + cnt; t ← aRes; *s ← t; cnt ← cnt + one; *lst ← cnt ]
      else [ t ← t ] ]

/-- The pair `e = i A + j`: a representative when `i ≤ j`. -/
def genBody (C : GraphIsoCode O) : Code .standard (C.r + 110) :=
  let na := na C; let e := re C; let ii := ii C; let jj := jj C; let t := rt C; let one := one C
  ram[ ii ← e / na; jj ← e % na;
    if jj < ii then [ t ← t ] else [ ⟪genCall C⟫ ];
    e ← e + one ]

/-- **The generators** (`autGens O Γ`): the color indices of `Γ` for `gramVals Γ Γ`
(`GramColorsW`), then for every pair `(i, j)` in row-major order with `i ≤ j` the representative
`autRep O Γ i j` (`AutRepW`), appended to the list when it exists. -/
def program (C : GraphIsoCode O) : Code .standard (C.r + 110) :=
  let pg := pg C; let frontier := frontier C; let res := res C; let na := na C
  let nsq := nsq C; let cidx := cidx C; let lst := lst C; let cnt := cnt C; let e := re C
  let s := rs C; let one := one C; let zero := zero C
  let kPg := gK C GramColorsW.pg; let kPg2 := gK C GramColorsW.pg2
  let kFr := gK C GramColorsW.frontier; let kRes := gK C GramColorsW.res
  ram[ one ← #1; zero ← #0;
    kPg ← pg; kPg2 ← pg; kFr ← frontier; ⟪GramColorsW.program.rename (gK C)⟫;
    cidx ← kRes; frontier ← kFr;
    na ← *pg; nsq ← na * na;
    lst ← frontier; *lst ← zero; s ← lst + one; s ← s + nsq; frontier ← s;
    cnt ← #0; e ← #0;
    while e < nsq do [ ⟪genBody C⟫ ];
    res ← lst ]

/-- **The instruction bound** of `autGens`: the color indices and `A²` pairs, each at most one
`autRep` (at most `A² + 1` queries). -/
def time (C : GraphIsoCode O) (A ℓ : ℕ) : ℕ :=
  GramColorsW.time A A ℓ + (A * A * (AutRepW.time C A + 21 + 2) + 2) + 20

/-- The cells used: the color indices, the list, the `A²` searches, and the room of one call of
the cited program. -/
def alloc (C : GraphIsoCode O) (A : ℕ) : ℕ :=
  GramColorsW.alloc A A + 1 + A * A + A * A * (2 * A + IndivSearchW.area A) +
    GramQueryW.callBound C A

/-- The list of the representatives found for the first `e` pairs. -/
def genList (O : GraphIsoOracle) {A : ℕ} (Γ : Fin A → Fin A → ℚ) (e : ℕ) :
    List (Equiv.Perm (Fin A)) :=
  ((GramShell.gramPairs A).take e).filterMap (GramShell.autStep O Γ)

/-- The invariant of the pairs after `e` of them. -/
def GenInv (C : GraphIsoCode O) (w A CI L PG : ℕ) (m₁ : ℕ → ℕ) (Γ : Fin A → Fin A → ℚ)
    (e : ℕ) (y : Data (C.r + 110)) : Prop :=
  y.regs (pg C) = PG ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
    y.regs (na C) = A ∧ y.regs (nsq C) = A * A ∧ y.regs (cidx C) = CI ∧ y.regs (lst C) = L ∧
    y.regs (one C) = 1 ∧ y.regs (cnt C) = (genList O Γ e).length ∧
    L + 1 + A * A ≤ y.regs (frontier C) ∧
    y.regs (frontier C) ≤ L + 1 + A * A + e * (2 * A + IndivSearchW.area A) ∧
    (∀ a < L, y.mem a = m₁ a) ∧ y.mem L = (genList O Γ e).length ∧
    ∀ k < (genList O Γ e).length, L + 1 + A * A ≤ y.mem (L + 1 + k) ∧
      PermAt w y.mem (y.mem (L + 1 + k)) ((genList O Γ e).getD k 1) (y.regs (frontier C))

theorem length_genList_le (O : GraphIsoOracle) {A : ℕ} (Γ : Fin A → Fin A → ℚ) (e : ℕ) :
    (genList O Γ e).length ≤ e := by
  unfold genList
  exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

set_option maxHeartbeats 1000000 in
/-- One pair. -/
theorem gen_step (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) {A CI L PG : ℕ} {m₁ : ℕ → ℕ}
    {Γ : Fin A → Fin A → ℚ} (hCI : CI + A * A ≤ L)
    (hc : ∀ a b : Fin A, m₁ (CI + (a * A + b)) = (gramVals Γ Γ).idxOf (Γ a b))
    (hfit : Fits w (L + 1 + A * A + A * A * (2 * A + IndivSearchW.area A) +
      GramQueryW.callBound C A))
    (y : Data (C.r + 110)) (hy : GenInv C w A CI L PG m₁ Γ (y.regs (re C)) y)
    (hlt : y.regs (re C) < A * A) :
    ∃ z, ExecWithin w (genBody C) y z (AutRepW.time C A + 21) ∧
      GenInv C w A CI L PG m₁ Γ (y.regs (re C) + 1) z ∧ z.regs (re C) = y.regs (re C) + 1 := by
  obtain ⟨g_pg, g_beta, g_half, g_na, g_nsq, g_ci, g_lst, g_one, g_cnt, hF₀, hF₁, hlow, hcnt,
    hgen⟩ := hy
  obtain ⟨e, he⟩ : ∃ e, y.regs (re C) = e := ⟨_, rfl⟩
  rw [he] at g_cnt hF₁ hcnt hgen hlt ⊢
  obtain ⟨F, hF⟩ : ∃ F, y.regs (frontier C) = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hF₁ hgen
  have hApos : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at hlt
    · exact h
  have hdivA : e / A < A := Nat.div_lt_of_lt_mul hlt
  have hmodA : e % A < A := Nat.mod_lt _ hApos
  have hdiv_le : e / A ≤ e := Nat.div_le_self _ _
  have hmod_le : e % A ≤ e := Nat.mod_le _ _
  have hpair : (GramShell.gramPairs A)[e]'(by rw [GramShell.length_gramPairs]; exact hlt) =
      (⟨e / A, hdivA⟩, ⟨e % A, hmodA⟩) := GramShell.getElem_gramPairs _
  have hstep : genList O Γ (e + 1) = genList O Γ e ++
      (GramShell.autStep O Γ (⟨e / A, hdivA⟩, ⟨e % A, hmodA⟩)).toList := by
    unfold genList
    rw [GramShell.filterMap_take_succ _ _ (by rw [GramShell.length_gramPairs]; exact hlt), hpair]
  have hlen := length_genList_le O Γ e
  have hsucc : (e + 1) * (2 * A + IndivSearchW.area A) =
      e * (2 * A + IndivSearchW.area A) + (2 * A + IndivSearchW.area A) := Nat.succ_mul _ _
  have heX : (e + 1) * (2 * A + IndivSearchW.area A) ≤
      A * A * (2 * A + IndivSearchW.area A) := Nat.mul_le_mul_right _ hlt
  have fe : Fits w e := hfit.of_le (by omega)
  have fdiv : Fits w (e / A) := hfit.of_le (by omega)
  have fmod : Fits w (e % A) := hfit.of_le (by omega)
  have fe1 : Fits w (e + 1) := hfit.of_le (by omega)
  by_cases hji : e % A < e / A
  · -- `j < i`: no representative
    have hnone : GramShell.autStep O Γ (⟨e / A, hdivA⟩, ⟨e % A, hmodA⟩) = none := by
      simp only [GramShell.autStep, Fin.le_def]
      rw [ite_eq_right (by omega)]
    rw [hnone, Option.toList_none, List.append_nil] at hstep
    unfold genBody
    dsimp only
    wram_exec [he, g_na, g_one]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [g_pg], by wram_simp [g_beta], by wram_simp [g_half], by wram_simp [g_na],
      by wram_simp [g_nsq], by wram_simp [g_ci], by wram_simp [g_lst], by wram_simp [g_one],
      by wram_simp [g_cnt, hstep], by wram_simp [hF]; omega, by wram_simp [hF]; omega,
      fun a ha => by wram_simp; exact hlow a ha, by wram_simp [hcnt, hstep],
      fun k hk => ?_⟩
    rw [hstep] at hk ⊢
    obtain ⟨h₁, h₂⟩ := hgen k hk
    exact ⟨by wram_simp; exact h₁, by wram_simp [hF]; exact h₂⟩
  · -- `i ≤ j`: the representative `autRep O Γ i j`
    have hsome : GramShell.autStep O Γ (⟨e / A, hdivA⟩, ⟨e % A, hmodA⟩) =
        autRep O Γ ⟨e / A, hdivA⟩ ⟨e % A, hmodA⟩ := by
      simp only [GramShell.autStep, Fin.le_def]
      rw [ite_eq_left (by omega)]
    rw [hsome] at hstep
    have harea : 1 ≤ IndivSearchW.area A := by unfold IndivSearchW.area; omega
    have hlt' : (genList O Γ e).length < A * A := by omega
    have hinjA := gA_injective C
    unfold genBody
    dsimp only
    wram_exec [he, g_na]
    unfold genCall
    dsimp only
    wram_exec [g_ci, g_na, g_beta, g_half, hF]
    refine WP.name fun x₂ hx₂ => ?_
    have hx₂m : x₂.mem = y.mem := by subst hx₂; rfl
    have a₁ : x₂.regs (gA C (AutRepW.beta C)) = radix w := by subst hx₂; wram_simp [g_beta]
    have a₂ : x₂.regs (gA C (AutRepW.half C)) = w / 2 := by subst hx₂; wram_simp [g_half]
    have a₃ : x₂.regs (gA C (AutRepW.frontier C)) = F := by subst hx₂; wram_simp [hF]
    have a₄ : x₂.regs (gA C (AutRepW.na C)) = A := by subst hx₂; wram_simp [g_na]
    have a₅ : x₂.regs (gA C (AutRepW.ii C)) = e / A := by subst hx₂; wram_simp
    have a₆ : x₂.regs (gA C (AutRepW.jj C)) = e % A := by subst hx₂; wram_simp
    have a₇ : x₂.regs (gA C (AutRepW.pc C)) = CI := by subst hx₂; wram_simp [g_ci]
    wram_call (AutRepW.exec C hw (x₂.comap (gA C)) (A := A) (f := F) (Γ := Γ)
      (i := ⟨e / A, hdivA⟩) (j := ⟨e % A, hmodA⟩) a₁ a₂ a₃ a₄ a₅ a₆
      (by show x₂.regs (gA C (AutRepW.pc C)) + A * A ≤ F; rw [a₇]; omega)
      (by intro a b
          show x₂.mem (x₂.regs (gA C (AutRepW.pc C)) + (a * A + b)) = _
          have hab : (a : ℕ) * A + b < A * A := by
            have ha := a.2; have hb := b.2
            have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
          rw [a₇, hx₂m, hlow _ (by omega)]
          exact hc a b)
      (hfit.of_le (by unfold AutRepW.alloc IndivSearchW.alloc; omega)))
      renamed (gA_injective C) with y₃ ⟨⟨hflag₃, hperm₃, hfr₃, hres₃, hlow₃, -, -, -, -, -, -⟩,
        hout₃⟩
    have o₃ : ∀ q : Fin (C.r + 110), C.r + 80 ≤ q.val → y₃.regs q = x₂.regs q := fun q hq =>
      hout₃ q (gA_ne C hq)
    have y₃lst : y₃.regs (lst C) = L := by rw [o₃ _ (by simp [lst])]; subst hx₂; wram_simp [g_lst]
    have y₃cnt : y₃.regs (cnt C) = (genList O Γ e).length := by
      rw [o₃ _ (by simp [cnt])]; subst hx₂; wram_simp [g_cnt]
    have y₃one : y₃.regs (one C) = 1 := by rw [o₃ _ (by simp [one])]; subst hx₂; wram_simp [g_one]
    have y₃e : y₃.regs (re C) = e := by rw [o₃ _ (by simp [re])]; subst hx₂; wram_simp [he]
    have keep : ∀ q : Fin (C.r + 110), C.r + 80 ≤ q.val → q ≠ ii C → q ≠ jj C →
        y₃.regs q = y.regs q := fun q hq h₁ h₂ => by
      rw [o₃ q hq]; have := gA_ne C hq; subst hx₂; wram_simp
    have hm₃ : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by rw [hlow₃ a ha, hx₂m]
    rcases hA : autRep O Γ ⟨e / A, hdivA⟩ ⟨e % A, hmodA⟩ with _ | g
    · -- no representative
      rw [hA] at hflag₃ hstep
      simp only [Option.isSome_none, Bool.toNat_false] at hflag₃
      simp only [Option.toList_none, List.append_nil] at hstep
      wram_exec [hfr₃, hflag₃, y₃one, y₃e]
      refine ⟨?_, by wram_simp⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp [y₃one], by wram_simp [y₃cnt, hstep],
        by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, fun k hk => ?_⟩
      · wram_simp; rw [keep _ (by simp [pg]) (by simp [Fin.ext_iff, pg, ii])
          (by simp [Fin.ext_iff, pg, jj]), g_pg]
      · wram_simp; rw [keep _ (by simp [beta]) (by simp [Fin.ext_iff, beta, ii])
          (by simp [Fin.ext_iff, beta, jj]), g_beta]
      · wram_simp; rw [keep _ (by simp [half]) (by simp [Fin.ext_iff, half, ii])
          (by simp [Fin.ext_iff, half, jj]), g_half]
      · wram_simp; rw [keep _ (by simp [na]) (by simp [Fin.ext_iff, na, ii])
          (by simp [Fin.ext_iff, na, jj]), g_na]
      · wram_simp; rw [keep _ (by simp [nsq]) (by simp [Fin.ext_iff, nsq, ii])
          (by simp [Fin.ext_iff, nsq, jj]), g_nsq]
      · wram_simp; rw [keep _ (by simp [cidx]) (by simp [Fin.ext_iff, cidx, ii])
          (by simp [Fin.ext_iff, cidx, jj]), g_ci]
      · wram_simp [y₃lst]
      · wram_simp; rw [hm₃ a (by omega)]; exact hlow a ha
      · wram_simp; rw [hm₃ _ (by omega), hcnt, hstep]
      · rw [hstep] at hk ⊢
        obtain ⟨h₁, h₂⟩ := hgen k hk
        have hp₁ : y.mem (L + 1 + k) + 1 + A ≤ F := h₂.1
        refine ⟨by wram_simp; rw [hm₃ _ (by omega)]; exact h₁, ?_⟩
        wram_simp
        rw [hm₃ _ (by omega)]
        exact (h₂.frame fun a ha₁ ha₂ => hm₃ a (by omega)).mono (by omega)
    · -- the representative `g`: append it
      rw [hA] at hflag₃ hstep
      simp only [Option.isSome_some, Bool.toNat_true] at hflag₃
      simp only [Option.toList_some] at hstep
      have hp := hperm₃ g hA
      rw [hres₃, hfr₃] at hp
      have hlen₁ : (genList O Γ (e + 1)).length = (genList O Γ e).length + 1 := by
        rw [hstep, List.length_append, List.length_singleton]
      wram_exec [hfr₃, hflag₃, y₃one, y₃lst, y₃cnt, hres₃, y₃e]
      refine ⟨?_, by wram_simp⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp [y₃one], by wram_simp [hlen₁],
        by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, fun k hk => ?_⟩
      · wram_simp; rw [keep _ (by simp [pg]) (by simp [Fin.ext_iff, pg, ii])
          (by simp [Fin.ext_iff, pg, jj]), g_pg]
      · wram_simp; rw [keep _ (by simp [beta]) (by simp [Fin.ext_iff, beta, ii])
          (by simp [Fin.ext_iff, beta, jj]), g_beta]
      · wram_simp; rw [keep _ (by simp [half]) (by simp [Fin.ext_iff, half, ii])
          (by simp [Fin.ext_iff, half, jj]), g_half]
      · wram_simp; rw [keep _ (by simp [na]) (by simp [Fin.ext_iff, na, ii])
          (by simp [Fin.ext_iff, na, jj]), g_na]
      · wram_simp; rw [keep _ (by simp [nsq]) (by simp [Fin.ext_iff, nsq, ii])
          (by simp [Fin.ext_iff, nsq, jj]), g_nsq]
      · wram_simp; rw [keep _ (by simp [cidx]) (by simp [Fin.ext_iff, cidx, ii])
          (by simp [Fin.ext_iff, cidx, jj]), g_ci]
      · wram_simp [y₃lst]
      · wram_simp; rw [hm₃ a (by omega)]; exact hlow a ha
      · wram_simp [hlen₁]
      · rw [hlen₁] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · obtain ⟨h₁, h₂⟩ := hgen k hk
          have hp₁ : y.mem (L + 1 + k) + 1 + A ≤ F := h₂.1
          have hgd : (genList O Γ (e + 1)).getD k 1 = (genList O Γ e).getD k 1 := by
            rw [hstep, List.getD_append _ _ _ _ hk]
          rw [hgd]
          have n₁ : L + 1 + k ≠ L + 1 + (genList O Γ e).length := by omega
          have n₂ : L + 1 + k ≠ L := by omega
          refine ⟨by wram_simp; rw [hm₃ _ (by omega)]; exact h₁, ?_⟩
          wram_simp
          rw [hm₃ _ (by omega)]
          refine (h₂.frame fun a ha₁ ha₂ => ?_).mono (by omega)
          have n₃ : a ≠ L + 1 + (genList O Γ e).length := by omega
          have n₄ : a ≠ L := by omega
          simp only [Function.update_of_ne n₃,
            Function.update_of_ne n₄]
          exact hm₃ a (by omega)
        · subst hk
          have hgd : (genList O Γ (e + 1)).getD (genList O Γ e).length 1 = g := by
            rw [hstep, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
            rfl
          rw [hgd]
          refine ⟨by wram_simp; omega, ?_⟩
          wram_simp
          refine hp.frame fun a ha₁ ha₂ => ?_
          have n₃ : a ≠ L + 1 + (genList O Γ e).length := by omega
          have n₄ : a ≠ L := by omega
          simp only [Function.update_of_ne n₃,
            Function.update_of_ne n₄]

set_option maxHeartbeats 1000000 in
/-- **`autGens` on the word RAM.** For the cited program `C` of [Bab16], a Gram matrix `Γ`
(`A × A`) at `pg` (`MatAt`) below the frontier `f`, entries of at most `ℓ` digits, the radix in
`beta`, `w / 2` in `half`, and `f + alloc C A` fitting a word, the program writes the list
`autGens O Γ` (`PermListAt`, in the order of `autGens`) and leaves its address in `res`, within
`time C A ℓ` instructions. All new data lie in `[f, frontier)`; memory below `f`, `beta`, `half`
and `pg` are unchanged. -/
theorem exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 110)) {A ℓ f : ℕ}
    {Γ : Fin A → Fin A → ℚ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hG : MatAt w x.mem (x.regs (pg C)) Γ f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w (program C) x y (time C A ℓ) ∧
      PermListAt w y.mem (y.regs (res C)) (autGens O Γ) (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C A ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  rw [hPG] at hG ⊢
  have hGA : x.mem PG = A := hG.2.1
  have hal : alloc C A = GramColorsW.alloc A A + 1 + A * A +
      A * A * (2 * A + IndivSearchW.area A) + GramQueryW.callBound C A := rfl
  have hcal : GramColorsW.alloc A A = 3 * (A * A + A * A) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have fAA : Fits w (A * A) := hfit.of_le (by omega)
  have hinjK := gK_injective C
  have hinjA := gA_injective C
  unfold program time
  dsimp only
  wram_exec [hPG, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gK C GramColorsW.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₂ : x₁.regs (gK C GramColorsW.pg) = PG := by subst hx₁; wram_simp [hPG]
  have a₃ : x₁.regs (gK C GramColorsW.pg2) = PG := by subst hx₁; wram_simp [hPG]
  wram_call (GramColorsW.exec hw (x₁.comap (gK C)) (A := A) (A' := A) (ℓ := ℓ) (f := f)
    (Γ := Γ) (Γ' := Γ) a₁
    (by show MatAt w x₁.mem (x₁.regs (gK C GramColorsW.pg)) Γ f; rw [a₂, hx₁m]; exact hG)
    (by show MatAt w x₁.mem (x₁.regs (gK C GramColorsW.pg2)) Γ f; rw [a₃, hx₁m]; exact hG)
    hℓ hℓ (hfit.of_le (by omega)))
    renamed hinjK with y₂ ⟨⟨hres₂, -, hidx₂, -, hfr₂, hlow₂, -, -⟩, hout₂⟩
  have o₂ : ∀ q : Fin (C.r + 110), C.r + 80 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (gK_ne C hq)
  have y₂pg : y₂.regs (pg C) = PG := by rw [o₂ _ (by simp [pg])]; subst hx₁; wram_simp [hPG]
  have y₂one : y₂.regs (one C) = 1 := by rw [o₂ _ (by simp [one])]; subst hx₁; wram_simp
  have y₂zero : y₂.regs (zero C) = 0 := by rw [o₂ _ (by simp [zero])]; subst hx₁; wram_simp
  have y₂beta : y₂.regs (beta C) = radix w := by
    rw [o₂ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have y₂half : y₂.regs (half C) = w / 2 := by
    rw [o₂ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  have hmA : y₂.mem PG = A := by rw [hlow₂ _ (by have := hG.1; omega), hx₁m, hGA]
  have fL : Fits w (f + 3 * (A * A + A * A)) := hfit.of_le (by omega)
  have fL1 : Fits w (f + 3 * (A * A + A * A) + 1) := hfit.of_le (by omega)
  have fL2 : Fits w (f + 3 * (A * A + A * A) + 1 + A * A) := hfit.of_le (by omega)
  wram_exec [hres₂, hfr₂, y₂pg, hmA, y₂one, y₂zero]
  refine WP.name fun x₃ hx₃ => ?_
  set L := f + 3 * (A * A + A * A) with hL
  set CI := f + 2 * (A * A + A * A) with hCI
  have hx₃m : ∀ a, a ≠ L → x₃.mem a = y₂.mem a := fun a ha => by subst hx₃; wram_simp
  have hc₃ : ∀ a b : Fin A, x₃.mem (CI + (a * A + b)) = (gramVals Γ Γ).idxOf (Γ a b) := by
    intro a b
    have hab : (a : ℕ) * A + b < A * A := by
      have ha := a.2; have hb := b.2
      have : (a : ℕ) * A + b < (a + 1) * A := by rw [Nat.succ_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ ha)
    rw [hx₃m _ (by omega)]
    exact hidx₂ a b
  have hx₃e : x₃.regs (re C) = 0 := by subst hx₃; wram_simp
  have hI₀ : GenInv C w A CI L PG x₃.mem Γ (x₃.regs (re C)) x₃ := by
    rw [hx₃e]
    have hnil : genList O Γ 0 = [] := by simp [genList]
    refine ⟨by subst hx₃; wram_simp [y₂pg], by subst hx₃; wram_simp [y₂beta],
      by subst hx₃; wram_simp [y₂half], by subst hx₃; wram_simp [hmA],
      by subst hx₃; wram_simp [hmA], by subst hx₃; wram_simp [hres₂],
      by subst hx₃; wram_simp [hfr₂]; omega, by subst hx₃; wram_simp [y₂one],
      by subst hx₃; wram_simp [hnil]; rfl, by subst hx₃; wram_simp [hfr₂, hmA]; omega,
      by subst hx₃; wram_simp [hfr₂, hmA]; omega, fun a _ => rfl,
      by rw [hnil]; subst hx₃; wram_simp [hfr₂]; rfl,
      fun k hk => by rw [hnil] at hk; exact absurd hk (Nat.not_lt_zero _)⟩
  obtain ⟨x₄, hrun₄, hI₄, -⟩ := ExecWithin.loop_count (index := re C) (limit := nsq C)
    (N := A * A) (body := genBody C) (GenInv C w A CI L PG x₃.mem Γ)
    (fun y hy => hy.2.2.2.2.1) (gen_step C hw (by omega) hc₃ (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [hx₃e, Nat.sub_zero] at hrun₄
  obtain ⟨i_pg, i_beta, i_half, -, -, -, i_lst, -, -, hF₀, hF₁, hlow₄, hcnt₄, hgen₄⟩ := hI₄
  have hfull : genList O Γ (A * A) = autGens O Γ := by
    rw [GramShell.autGens_eq_filterMap, genList,
      List.take_of_length_le (by rw [GramShell.length_gramPairs])]
  rw [hfull] at hcnt₄ hgen₄
  have hlen : (autGens O Γ).length ≤ A * A := length_autGens_le O Γ
  refine WP.of_execWithin hrun₄ ?_
  wram_exec [i_lst]
  refine ⟨⟨by wram_simp; omega, by wram_simp; exact hcnt₄, fun k hk => ?_⟩, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, by wram_simp [i_beta], by wram_simp [i_half],
    by wram_simp [i_pg]⟩
  · obtain ⟨-, h₂⟩ := hgen₄ k hk
    rw [List.getD_eq_getElem _ _ hk] at h₂
    wram_simp
    exact h₂
  · wram_simp
    rw [hlow₄ a (by omega), hx₃m a (by omega), hlow₂ a ha, hx₁m]

end AutGensW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The Gram-graph transporter `gramTransporter` -/

namespace GramTransporterW

open Algorithm

variable {O : GraphIsoOracle}

/-- The bank of `FindIsoW` (registers `0, …, C.r + 89`). -/
def gF (C : GraphIsoCode O) : Fin (C.r + 90) → Fin (C.r + 140) := Fin.castLE (by omega)
/-- The bank of `AutGensW` (registers `0, …, C.r + 109`). -/
def gG (C : GraphIsoCode O) : Fin (C.r + 110) → Fin (C.r + 140) := Fin.castLE (by omega)

theorem gF_injective (C : GraphIsoCode O) : (gF C).Injective := Fin.castLE_injective _
theorem gG_injective (C : GraphIsoCode O) : (gG C).Injective := Fin.castLE_injective _

theorem gF_ne (C : GraphIsoCode O) {q : Fin (C.r + 140)} (hq : C.r + 110 ≤ q.val)
    (j : Fin (C.r + 90)) : gF C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gF] at this; omega

theorem gG_ne (C : GraphIsoCode O) {q : Fin (C.r + 140)} (hq : C.r + 110 ≤ q.val)
    (j : Fin (C.r + 110)) : gG C j ≠ q := fun h => by
  have := j.2; have := congrArg Fin.val h; simp [gG] at this; omega

/-- The address of `Γ` (`MatAt`, preserved). -/
def pg (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 110, by omega⟩
/-- The address of `Γ'` (`MatAt`, preserved). -/
def pg2 (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 111, by omega⟩
/-- The radix (preserved). -/
def beta (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 112, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 113, by omega⟩
/-- The frontier. -/
def frontier (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 114, by omega⟩
/-- The answer: `1` if there is a Gram isomorphism. -/
def flag (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 115, by omega⟩
/-- The result: the address of the Gram isomorphism `σ` (`FinEquivAt`). -/
def resσ (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 116, by omega⟩
/-- The result: the address of the generators `S` (`PermListAt`). -/
def resS (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 117, by omega⟩
/-- Scratch. -/
def rt (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 118, by omega⟩
/-- Constant one. -/
def one (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 119, by omega⟩
/-- Constant zero. -/
def zero (C : GraphIsoCode O) : Fin (C.r + 140) := ⟨C.r + 120, by omega⟩

/-- **The Gram-graph transporter** (`gramTransporter`): `findIso` (`FindIsoW`), and if it succeeds
the generators `autGens` (`AutGensW`). -/
def program (C : GraphIsoCode O) : Code .standard (C.r + 140) :=
  let pg := pg C; let pg2 := pg2 C; let beta := beta C; let half := half C
  let frontier := frontier C; let flag := flag C; let resσ := resσ C; let resS := resS C
  let t := rt C; let one := one C; let zero := zero C
  let fPg := gF C (FindIsoW.pg C); let fPg2 := gF C (FindIsoW.pg2 C)
  let fBeta := gF C (FindIsoW.beta C); let fHalf := gF C (FindIsoW.half C)
  let fFr := gF C (FindIsoW.frontier C); let fFlag := gF C (FindIsoW.flag C)
  let fRes := gF C (FindIsoW.res C)
  let gPg := gG C (AutGensW.pg C); let gBeta := gG C (AutGensW.beta C)
  let gHalf := gG C (AutGensW.half C); let gFr := gG C (AutGensW.frontier C)
  let gRes := gG C (AutGensW.res C)
  ram[ one ← #1; zero ← #0;
    fPg ← pg; fPg2 ← pg2; fBeta ← beta; fHalf ← half; fFr ← frontier;
    ⟪(FindIsoW.program C).rename (gF C)⟫;
    t ← fFlag; resσ ← fRes; frontier ← fFr;
    if t = one then [
      gPg ← pg; gBeta ← beta; gHalf ← half; gFr ← frontier;
      ⟪(AutGensW.program C).rename (gG C)⟫;
      resS ← gRes; frontier ← gFr; flag ← one
    ] else [ flag ← zero ] ]

/-- **The instruction bound** of `gramTransporter`: `findIso` and `autGens`. -/
def time (C : GraphIsoCode O) (A ℓ : ℕ) : ℕ :=
  FindIsoW.time C A ℓ + AutGensW.time C A ℓ + 30

/-- The cells used. -/
def alloc (C : GraphIsoCode O) (A A' : ℕ) : ℕ := FindIsoW.alloc C A A' + AutGensW.alloc C A

set_option maxHeartbeats 1000000 in
/-- **`gramTransporter` on the word RAM.** For the cited program `C` of [Bab16] (a structure
argument: the hypothesis of `WordRAM/OracleContracts.lean`), Gram matrices `Γ` (`A × A`) at `pg`
and `Γ'` (`A' × A'`) at `pg2` (`MatAt`) below the frontier `f`, entries of at most `ℓ` digits, the
radix in `beta`, `w / 2` in `half`, and `f + alloc C A A'` fitting a word, the program sets `flag`
to `1` exactly when `gramTransporter O Γ Γ'` is `some (σ, S)`, and then `resσ` points to `σ`
(`FinEquivAt`) and `resS` to `S` (`PermListAt`), within `time C A ℓ` instructions. All new data lie
in `[f, frontier)`; memory below `f`, `beta`, `half`, `pg` and `pg2` are unchanged. -/
theorem exec (C : GraphIsoCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 140)) {A A' ℓ f : ℕ}
    {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f)
    (hG : MatAt w x.mem (x.regs (pg C)) Γ f) (hG' : MatAt w x.mem (x.regs (pg2 C)) Γ' f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hℓ' : ∀ a b, ratDigits w (Γ' a b) ≤ ℓ)
    (hfit : Fits w (f + alloc C A A')) :
    ∃ y, ExecWithin w (program C) x y (time C A ℓ) ∧
      y.regs (flag C) = (gramTransporter O Γ Γ').isSome.toNat ∧
      (∀ σ S, gramTransporter O Γ Γ' = some (σ, S) →
        FinEquivAt w y.mem (y.regs (resσ C)) σ (y.regs (frontier C)) ∧
          PermListAt w y.mem (y.regs (resS C)) S (y.regs (frontier C))) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C A A' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pg2 C) = x.regs (pg2 C) := by
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs (pg2 C) = p := ⟨_, rfl⟩
  rw [hPG] at hG ⊢
  rw [hPG2] at hG' ⊢
  have hal : alloc C A A' = FindIsoW.alloc C A A' + AutGensW.alloc C A := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hinjF := gF_injective C
  have hinjG := gG_injective C
  unfold program time
  dsimp only
  wram_exec [hPG, hPG2, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gF C (FindIsoW.beta C)) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₂ : x₁.regs (gF C (FindIsoW.half C)) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₃ : x₁.regs (gF C (FindIsoW.frontier C)) = f := by subst hx₁; wram_simp [hf]
  have a₄ : x₁.regs (gF C (FindIsoW.pg C)) = PG := by subst hx₁; wram_simp [hPG]
  have a₅ : x₁.regs (gF C (FindIsoW.pg2 C)) = PG2 := by subst hx₁; wram_simp [hPG2]
  wram_call (FindIsoW.exec C hw (x₁.comap (gF C)) (ℓ := ℓ) (Γ := Γ) (Γ' := Γ') a₁ a₂ a₃
    (by show MatAt w x₁.mem (x₁.regs (gF C (FindIsoW.pg C))) Γ f; rw [a₄, hx₁m]; exact hG)
    (by show MatAt w x₁.mem (x₁.regs (gF C (FindIsoW.pg2 C))) Γ' f; rw [a₅, hx₁m]; exact hG')
    hℓ hℓ' (hfit.of_le (by omega)))
    renamed hinjF with y₂ ⟨⟨hflag₂, hσ₂, hF₂₁, hF₂₂, hlow₂, -, -, -, -⟩, hout₂⟩
  have o₂ : ∀ q : Fin (C.r + 140), C.r + 110 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (gF_ne C hq)
  have y₂one : y₂.regs (one C) = 1 := by rw [o₂ _ (by simp [one])]; subst hx₁; wram_simp
  have y₂zero : y₂.regs (zero C) = 0 := by rw [o₂ _ (by simp [zero])]; subst hx₁; wram_simp
  have y₂pg : y₂.regs (pg C) = PG := by rw [o₂ _ (by simp [pg])]; subst hx₁; wram_simp [hPG]
  have y₂pg2 : y₂.regs (pg2 C) = PG2 := by rw [o₂ _ (by simp [pg2])]; subst hx₁; wram_simp [hPG2]
  have y₂beta : y₂.regs (beta C) = radix w := by
    rw [o₂ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have y₂half : y₂.regs (half C) = w / 2 := by
    rw [o₂ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₂.regs (gF C (FindIsoW.frontier C)) = F := ⟨_, rfl⟩
  rw [hF₁] at hσ₂ hF₂₁ hF₂₂
  rcases hfind : findIso O Γ Γ' with _ | σ
  · -- no Gram isomorphism
    rw [hfind] at hflag₂
    simp only [Option.isSome_none, Bool.toNat_false] at hflag₂
    have hgt : gramTransporter O Γ Γ' = none := by simp [gramTransporter, hfind]
    wram_exec [hflag₂, y₂one, y₂zero, hF₁]
    refine ⟨?_, fun σ S h => absurd h (by rw [hgt]; simp), by wram_simp; omega,
      by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [hgt]; rfl
    · wram_simp; rw [hlow₂ a ha, hx₁m]
    · wram_simp [y₂beta]
    · wram_simp [y₂half]
    · wram_simp [y₂pg]
    · wram_simp [y₂pg2]
  · -- the generators
    rw [hfind] at hflag₂
    simp only [Option.isSome_some, Bool.toNat_true] at hflag₂
    have hgt : gramTransporter O Γ Γ' = some (σ, autGens O Γ) := by
      simp [gramTransporter, hfind]
    have hσ := hσ₂ σ hfind
    obtain ⟨RS, hRS⟩ : ∃ p, y₂.regs (gF C (FindIsoW.res C)) = p := ⟨_, rfl⟩
    rw [hRS] at hσ
    wram_exec [hflag₂, y₂one, y₂pg, y₂beta, y₂half, hF₁, hRS]
    refine WP.name fun x₃ hx₃ => ?_
    have hx₃m : x₃.mem = y₂.mem := by subst hx₃; rfl
    have b₁ : x₃.regs (gG C (AutGensW.beta C)) = radix w := by subst hx₃; wram_simp [y₂beta]
    have b₂ : x₃.regs (gG C (AutGensW.half C)) = w / 2 := by subst hx₃; wram_simp [y₂half]
    have b₃ : x₃.regs (gG C (AutGensW.frontier C)) = F₁ := by subst hx₃; wram_simp
    have b₄ : x₃.regs (gG C (AutGensW.pg C)) = PG := by subst hx₃; wram_simp [y₂pg]
    have hmf : ∀ a < f, x₃.mem a = x.mem a := fun a ha => by rw [hx₃m, hlow₂ a ha, hx₁m]
    wram_call (AutGensW.exec C hw (x₃.comap (gG C)) (ℓ := ℓ) (Γ := Γ) b₁ b₂ b₃
      (by show MatAt w x₃.mem (x₃.regs (gG C (AutGensW.pg C))) Γ F₁
          rw [b₄]; exact RatVec.matAt_mono (hG.mono_mem hmf) hF₂₁)
      hℓ (hfit.of_le (by omega)))
      renamed hinjG with y₄ ⟨⟨hS₄, hF₄₁, hF₄₂, hlow₄, -, -, -⟩, hout₄⟩
    have o₄ : ∀ q : Fin (C.r + 140), C.r + 110 ≤ q.val → y₄.regs q = x₃.regs q := fun q hq =>
      hout₄ q (gG_ne C hq)
    have y₄one : y₄.regs (one C) = 1 := by rw [o₄ _ (by simp [one])]; subst hx₃; wram_simp [y₂one]
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₄.regs (gG C (AutGensW.frontier C)) = F := ⟨_, rfl⟩
    rw [hF₂] at hS₄ hF₄₁ hF₄₂
    have hm₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hlow₄ a ha, hx₃m]
    wram_exec [y₄one, hF₂]
    refine ⟨?_, fun σ' S h => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [hgt]; rfl
    · rw [hgt] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [o₄ _ (by simp [resσ])]
        subst hx₃; wram_simp
        exact (hσ.mono_mem fun a ha => hm₄ a ha).mono hF₄₁
      · wram_simp
        exact hS₄
    · wram_simp; rw [hm₄ a (by omega), hlow₂ a ha, hx₁m]
    · wram_simp; rw [o₄ _ (by simp [beta])]; subst hx₃; wram_simp [y₂beta]
    · wram_simp; rw [o₄ _ (by simp [half])]; subst hx₃; wram_simp [y₂half]
    · wram_simp; rw [o₄ _ (by simp [pg])]; subst hx₃; wram_simp [y₂pg]
    · wram_simp; rw [o₄ _ (by simp [pg2])]; subst hx₃; wram_simp [y₂pg2]

end GramTransporterW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Renamed forms -/

namespace GramGraphW

open Algorithm

/-- **The Gram graph on renamed registers.** `GramGraphW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (x : Data r) {A : ℕ}
    {vals : List ℚ} {Γ : Fin A → Fin A → ℚ} {ι : Fin A → ℕ} {f : ℕ}
    (hna : x.regs (g na) = A) (hf : x.regs (g frontier) = f)
    (hpc : x.regs (g pc) + A * A ≤ f) (hpi : x.regs (g pind) + A ≤ f)
    (hc : ∀ a b : Fin A, x.mem (x.regs (g pc) + (a * A + b)) = vals.idxOf (Γ a b))
    (hi : ∀ i : Fin A, x.mem (x.regs (g pind) + i) = ι i)
    (hcv : ∀ a b, vals.idxOf (Γ a b) ≤ 2 * (A * A)) (hiv : ∀ i, ι i ≤ A)
    (hfit : Fits w (f + gsize A)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A) ∧ y.regs (g res) = f ∧
      ColoredGraphAt y.mem f (gramGraph vals Γ ι) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + gsize A ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g na) = A ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g pind) = x.regs (g pind) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hna hf hpc hpi hc hi hcv hiv hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end GramGraphW

namespace IndivSearchW

open Algorithm

variable {O : GraphIsoOracle}

/-- **The individualization search on renamed registers.** -/
theorem exec_rename (C : GraphIsoCode O) {r w : ℕ} (g : Fin (C.r + 60) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {A f k₀ : ℕ}
    {vals : List ℚ} {Γ Γ' : Fin A → Fin A → ℚ} {P₀ : List (Fin A)} {τ₀ : Equiv.Perm (Fin A)}
    {d : Bool}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hna : x.regs (g (na C)) = A)
    (hk0 : x.regs (g (k0 C)) = k₀) (hd : x.regs (g (dinit C)) = d.toNat)
    (hpcs : x.regs (g (pcs C)) + A * A ≤ f) (hpct : x.regs (g (pct C)) + A * A ≤ f)
    (hcs : ∀ a b : Fin A, x.mem (x.regs (g (pcs C)) + (a * A + b)) = vals.idxOf (Γ a b))
    (hct : ∀ a b : Fin A, x.mem (x.regs (g (pct C)) + (a * A + b)) = vals.idxOf (Γ' a b))
    (hcv : ∀ a b, vals.idxOf (Γ a b) ≤ 2 * (A * A))
    (hcv' : ∀ a b, vals.idxOf (Γ' a b) ≤ 2 * (A * A))
    (hpc0 : x.regs (g (pc0 C)) + A ≤ f)
    (hc0 : ∀ i : Fin A, x.mem (x.regs (g (pc0 C)) + i) = indivColor P₀ i)
    (hpt0 : x.regs (g (pt0 C)) + A ≤ f)
    (ht0 : ∀ i : Fin A, x.mem (x.regs (g (pt0 C)) + i) = τ₀ i)
    (hP₀ : P₀.length ≤ k₀) (hk₀ : k₀ ≤ A) (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C A d) ∧
      y.regs (g (flag C)) =
        (GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d).isSome.toNat ∧
      (∀ σ, GramShell.searchF (GramShell.queryF O vals Γ Γ') P₀ k₀ τ₀ d = some σ →
        PermAt w y.mem (y.regs (g (res C))) σ (y.regs (g (frontier C)))) ∧
      y.regs (g (frontier C)) = f + area A ∧ y.regs (g (res C)) = f + 2 * A ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g (beta C)) = radix w ∧ y.regs (g (half C)) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hna hk0 hd hpcs hpct hcs hct
      hcv hcv' hpc0 hc0 hpt0 ht0 hP₀ hk₀ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end IndivSearchW

namespace FindIsoW

open Algorithm

variable {O : GraphIsoOracle}

/-- **`findIso` on renamed registers.** -/
theorem exec_rename (C : GraphIsoCode O) {r w : ℕ} (g : Fin (C.r + 90) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {A A' ℓ f : ℕ}
    {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f)
    (hG : MatAt w x.mem (x.regs (g (pg C))) Γ f) (hG' : MatAt w x.mem (x.regs (g (pg2 C))) Γ' f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hℓ' : ∀ a b, ratDigits w (Γ' a b) ≤ ℓ)
    (hfit : Fits w (f + alloc C A A')) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C A ℓ) ∧
      y.regs (g (flag C)) = (findIso O Γ Γ').isSome.toNat ∧
      (∀ σ, findIso O Γ Γ' = some σ →
        FinEquivAt w y.mem (y.regs (g (res C))) σ (y.regs (g (frontier C)))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C A A' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (pg2 C)) = x.regs (g (pg2 C)) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hG hG' hℓ hℓ' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end FindIsoW

namespace AutRepW

open Algorithm

variable {O : GraphIsoOracle}

/-- **`autRep` on renamed registers.** -/
theorem exec_rename (C : GraphIsoCode O) {r w : ℕ} (g : Fin (C.r + 80) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {A f : ℕ} {Γ : Fin A → Fin A → ℚ}
    {i j : Fin A}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hna : x.regs (g (na C)) = A)
    (hi : x.regs (g (ii C)) = i) (hj : x.regs (g (jj C)) = j)
    (hpc : x.regs (g (pc C)) + A * A ≤ f)
    (hc : ∀ a b : Fin A, x.mem (x.regs (g (pc C)) + (a * A + b)) = (gramVals Γ Γ).idxOf (Γ a b))
    (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C A) ∧
      y.regs (g (flag C)) = (autRep O Γ i j).isSome.toNat ∧
      (∀ p, autRep O Γ i j = some p →
        PermAt w y.mem (y.regs (g (res C))) p (y.regs (g (frontier C)))) ∧
      y.regs (g (frontier C)) = f + 2 * A + IndivSearchW.area A ∧
      y.regs (g (res C)) = f + 2 * A + 2 * A ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g (pc C)) = x.regs (g (pc C)) ∧ y.regs (g (na C)) = A ∧ y.regs (g (ii C)) = i ∧
      y.regs (g (jj C)) = j ∧ y.regs (g (beta C)) = radix w ∧ y.regs (g (half C)) = w / 2 ∧
      ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hna hi hj hpc hc hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end AutRepW

namespace AutGensW

open Algorithm

variable {O : GraphIsoOracle}

/-- **`autGens` on renamed registers.** -/
theorem exec_rename (C : GraphIsoCode O) {r w : ℕ} (g : Fin (C.r + 110) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {A ℓ f : ℕ} {Γ : Fin A → Fin A → ℚ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hG : MatAt w x.mem (x.regs (g (pg C))) Γ f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hfit : Fits w (f + alloc C A)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C A ℓ) ∧
      PermListAt w y.mem (y.regs (g (res C))) (autGens O Γ) (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C A ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hG hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end AutGensW

namespace GramTransporterW

open Algorithm

variable {O : GraphIsoOracle}

/-- **`gramTransporter` on renamed registers.** -/
theorem exec_rename (C : GraphIsoCode O) {r w : ℕ} (g : Fin (C.r + 140) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {A A' ℓ f : ℕ}
    {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f)
    (hG : MatAt w x.mem (x.regs (g (pg C))) Γ f) (hG' : MatAt w x.mem (x.regs (g (pg2 C))) Γ' f)
    (hℓ : ∀ a b, ratDigits w (Γ a b) ≤ ℓ) (hℓ' : ∀ a b, ratDigits w (Γ' a b) ≤ ℓ)
    (hfit : Fits w (f + alloc C A A')) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C A ℓ) ∧
      y.regs (g (flag C)) = (gramTransporter O Γ Γ').isSome.toNat ∧
      (∀ σ S, gramTransporter O Γ Γ' = some (σ, S) →
        FinEquivAt w y.mem (y.regs (g (resσ C))) σ (y.regs (g (frontier C))) ∧
          PermListAt w y.mem (y.regs (g (resS C))) S (y.regs (g (frontier C)))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C A A' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (pg2 C)) = x.regs (g (pg2 C)) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hG hG' hℓ hℓ' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- The part of the instruction bound of `gramTransporter` not spent in the cited program: an
explicit polynomial in `A` and the digit bound `ℓ` (through `GramColorsW.time` and
`GramGraphW.time`). -/
def polyTime (A ℓ : ℕ) : ℕ :=
  2 * GramColorsW.time A A ℓ + (A * A + 1) * IndivSearchW.frontTime A + 12 * A ^ 5 +
    65 * A ^ 4 + 59 * A ^ 3 + 157 * A ^ 2 + 25 * A + 105

/-- **The instruction bound of `gramTransporter`**: at most `A² (A² + 2)` oracle calls
(`gramTransporterCalls_le` at Level F), each charged with the contract's bound
`citedQuasiPolyBound C.c (2 (A + A²))` at the actual graph sizes, plus `polyTime A ℓ`. -/
theorem time_eq (C : GraphIsoCode O) (A ℓ : ℕ) :
    time C A ℓ = A * A * (A * A + 2) * GramQueryW.callBound C A + polyTime A ℓ := by
  simp only [time, FindIsoW.time, AutGensW.time, AutRepW.time, IndivSearchW.time,
    IndivSearchW.levelTime, GramQueryW.time, polyTime]
  rw [show IndivSearchW.initTime C A false = 3 from rfl,
    show IndivSearchW.initTime C A true = GramQueryW.time C A + 13 from rfl]
  unfold GramQueryW.time
  ring

end GramTransporterW

/-! ### The Gram matrix `gramMatF` -/

namespace GramMatW

open Algorithm

/-- **`gramMatF` as a matrix in memory**: the rational table `gramTable G X` written by
`GramTableW` is the matrix `gramMatF G X` (`MatAt`, same layout). -/
theorem matAt_gramMatF {w : ℕ} {m : ℕ → ℕ} {p f n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} (h : RatTableAt w m p (gramTable G X) f) :
    MatAt w m p (gramMatF G X) f := by
  obtain ⟨-, hp, hr, hc, he⟩ := h
  refine ⟨by simp only at hp; omega, hr, hc, fun i j => ?_⟩
  have := he i i.2 j j.2
  rw [gramTable_entry G X i.2 j.2] at this
  exact this

/-- **The Gram matrix on the word RAM** (`gramMatF G X`, refined by `GramTableW` of
`LinAlg/Proj.lean`): for `w ≥ 2`, `G` (`MatAt`) and the list `X` (`VecListAt`) below the frontier
`f` with entries of at most `β` bits and `ℓ` digits, and `f + GramTableW.alloc n |X| β ℓ` fitting a
word, the program `GramTableW.program` writes `gramMatF G X` at `f` (`MatAt`) within
`GramTableW.time n |X| β ℓ` instructions; memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs GramTableW.beta = radix w) (hhalf : x.regs GramTableW.half = w / 2)
    (hf : x.regs GramTableW.frontier = f) (hpg : MatAt w x.mem (x.regs GramTableW.pg) G f)
    (hpv : VecListAt w x.mem (x.regs GramTableW.pv) X.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + GramTableW.alloc n X.length β ℓ)) :
    ∃ y, ExecWithin w GramTableW.program x y (GramTableW.time n X.length β ℓ) ∧
      y.regs GramTableW.res = f ∧ MatAt w y.mem f (gramMatF G X) (y.regs GramTableW.frontier) ∧
      y.regs GramTableW.frontier ≤ f + GramTableW.alloc n X.length β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs GramTableW.beta = radix w ∧
      y.regs GramTableW.half = w / 2 := by
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, -, -⟩ :=
    GramTableW.exec hw x hbeta hhalf hf hpg hpv hGb hGd hVb hVd hfit
  exact ⟨y, hy, h₁, matAt_gramMatF h₂, h₃, h₄, h₅, h₆⟩

/-- Digit counts are at most bit lengths, for every width `w ≥ 2`. -/
theorem ratDigits_le_ratBits {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q := by
  unfold ratDigits ratBits
  have h₁ := digitLen_le_log hw q.num.natAbs
  have h₂ := digitLen_le_log hw q.den
  omega

/-- **Heights of the Gram entries** (Level F, from `Proj.sizes_form`): for `G` and the vectors of
`X` with entries of at most `β` bits and `ℓ` digits, every entry of `gramMatF G X` has at most
`Proj.formBits n β = 4 (Form.bits n β) n + 3` bits and `Proj.formDigits n ℓ` digits. -/
theorem sizes_gramMatF {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (i j : Fin X.length) :
    ratBits (gramMatF G X i j) ≤ Proj.formBits n β ∧
      ratDigits w (gramMatF G X i j) ≤ Proj.formDigits n ℓ :=
  Proj.sizes_form hw hGb hGd (hVb _ (List.getElem_mem i.2)) (hVd _ (List.getElem_mem i.2))
    (hVb _ (List.getElem_mem j.2)) (hVd _ (List.getElem_mem j.2))

end GramMatW

end SingleExponentialLIP.WordRAM
