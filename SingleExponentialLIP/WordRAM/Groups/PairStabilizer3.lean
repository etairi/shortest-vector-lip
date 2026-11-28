import SingleExponentialLIP.WordRAM.Groups.PairStabilizer2

/-!
# The pair stabilizer `J` of Lemma 10 on the word RAM, part 3: generating pairs, the assignment, and the transversal of `G/J`

Continuation of `WordRAM/Groups/PairStabilizer2.lean` (Lemma 10, last paragraph: "For each
`i ∈ I_B`, enumerate an ordered generating pair `pᵢ` of `Sᵢ` [GK00]. On assignments
`p = (pᵢ)_{i∈I_B}` …"; "Multiply the two transversals to obtain one for `G/J`"). Word-RAM (Level W)
refinements, exact, of `pairProgs?`, `genPair`, `assignment` and `transversalGJ`
(`Algorithm/PairStabilizer.lean`); no Level-F definition was changed. It proves no numbered lemma of
the paper.

## Level F

* `GenPairF.pairTest`, `pairIdx?` (the first index `t < M²` whose pair `(t / M, t % M)` of values
  passes the order test), `pairOf`; `flatMap_pairs_eq`, **`pairProgs?_eq`** (the search of
  `pairProgs?` by indices), **`genPair_eq`** (`genPair` read off the values `valsFrom` on the [LST26]
  images and on `gT ++ gR`: the value route, no program of `eltProgs` is built), `find?_range_succ`,
  `length_valsFrom_pos`.
* Sizes: `valsFrom_self_spec` (the values on the generators of the chain are distinct and fix the
  points already fixed), **`length_eltProgs_eq_card`** (`|eltProgs O imgs| = |⟨imgs⟩|`),
  `card_run_eq_relIndex`, **`length_eltProgs_eq_relIndex`** (under the hypotheses of `genPair_spec`,
  `M = |eltProgs O imgs| = [S̃ : R] = |Sᵢ|`: at most `|Sᵢ|²` candidate pairs per factor).

## Programs

* `PairSearchW` (`20 + (96 + (C.r + 16))` registers; `OrderW`, `NatCmp` in the bank from `20`):
  **`exec`** refines `pairIdx?`: one loop over `t < M²`; each test (skipped after a success) writes
  `[vI[t / M], vI[t % M]]` in a reused scratch, its order (`OrderW`) and the comparison (`NatCmp`);
  `time C m M = M² (testTime C m + 7) + 15`, `testTime C m = OrderW.time C m 2 +
  NatCmp.time (m² + 1) (m² + 1) + 30`, `alloc C m M = 3 + OrderW.alloc C m 2 + M²` (the slack `M²`
  makes the loop bound fit a word); the frontier is restored.
* `GenPairW` (`32 + bG C CQ` registers, `bG C CQ = (24 + (16 + (110 + (C.r + 16)))) + CQ.r`): phase A
  (`gT ++ gR` by `PermListAppendW`, the [LST26] call `SimpleQuotientRepCode`), phase B (the points
  `0, …, m - 1`, `OrderW` on the images, `ValsW` on the images and on `gT ++ gR`), phase C
  (`PairSearchW`, then the pair or twice `PermOne`); **`exec`** refines `genPair O OL gR gT`;
  `time C CQ N sT sR m s M = PermListAppendW.time sT sR + qBound CQ N sT sR + 20 + bTime C m s N M +
  cTime C m M N`, `alloc … = (1 + sT + sR) + qBound CQ N sT sR + bAlloc C m s N M + cAlloc C m M N`,
  with `qBound CQ N sT sR = (CQ.c (N + sT + 2 sR + 1))^CQ.c` and, at the call, `m`, `s` the degree and
  number of the [LST26] images and `M = |eltProgs O imgs|` (`bTime`, `cTime`: `OrderW`, two `ValsW`,
  `PairSearchW`, `PermOne`).
* `AssignW` (`24 + (32 + bG C CQ)` registers): **`exec`** refines `assignment O OL gR IB`
  (`PairListAt` at `res = f`): the output is reserved first and filled with the sentinel, then one
  `GenPairW` per factor; `time = 10 |IB| + |IB| (maxTime + 30) + 40`, `alloc = 1 + 2 |IB| +
  |IB| maxAlloc` with the largest bounds of a factor (`maxTime`, `maxAlloc`).
* `TransGJW` (48 registers; `PermProgToListW`, `PermRowW` in the bank `0–20`): **`exec`** refines
  `prodTransversal T₁ (L.map Prod.fst)`, i.e. `transversalGJ O OL gR gH IB T₁` for
  `L = pairTransversal O OL gR gH IB` (`transversalGJ_eq`, the output of `PairTransversalW.exec`);
  `time N k₁ k₂ = PermProgToListW.time k₂ + 4 k₁ k₂ + k₁ (PermRowW.time k₂ N + 17) + 50`,
  `alloc N k₁ k₂ = 2 + k₂ + k₁ k₂ + k₁ PermRowW.alloc k₂ N`.

## Hazard

The only cited output used is that of [LST26], inside `GenPairW`; nothing is written below the
frontier after that call. `AssignW` reserves its output before the cited calls of the factors and
fills it with the sentinel `2^w - 1`, so that each pointer write keeps every representation valid
below the frontier (`permAt_update_sent`). The membership code is used only through its flag.

## Not done here

Closed-form bounds of `GenPairW.time` in terms of the [LST26] bound alone (it needs monotonicity of
`OrderW.time`, `ValsW.time` in the degree `m`), and the top-level composition of Lemma 10's last
paragraph (`AssignW`, then `PairTransversalW` and `PairStabGensW`, then `TransGJW`).
-/

namespace SingleExponentialLIP.WordRAM.PairStabW

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.PairStabilizer

/-! ### Level F: the generating-pair search through values -/

namespace GenPairF

open Algorithm.PermGroup EltF

variable {m N : ℕ}

/-- The order test of `pairProgs?` on the index `t` of the pair `(t / M, t % M)` of values
(`M = |vI|`). -/
def pairTest (O : MembershipOracle) (vI : List (Equiv.Perm (Fin m))) (ord : ℕ) (t : ℕ) : Bool :=
  PermGroup.order O [vI.getD (t / vI.length) 1, vI.getD (t % vI.length) 1] == ord

/-- The first index `t < M²` passing the order test. -/
def pairIdx? (O : MembershipOracle) (vI : List (Equiv.Perm (Fin m))) (ord : ℕ) : Option ℕ :=
  (List.range (vI.length * vI.length)).find? (pairTest O vI ord)

/-- The pair found from the values: the values on `T` with the indices `t / M`, `t % M` of the
first index passing the test, or `(1, 1)`. -/
def pairOf (O : MembershipOracle) (vI : List (Equiv.Perm (Fin m)))
    (vG : List (Equiv.Perm (Fin N))) (ord : ℕ) : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) :=
  match pairIdx? O vI ord with
  | some t => (vG.getD (t / vI.length) 1, vG.getD (t % vI.length) 1)
  | none => (1, 1)

/-- The ordered pairs of a list, by index: the pair `t` is `(E[t / |E|], E[t % |E|])`. -/
theorem flatMap_pairs_eq {α : Type*} (E : List α) (d : α) :
    (E.flatMap fun P => E.map fun Q => (P, Q)) =
      (List.range (E.length * E.length)).map fun t =>
        (E.getD (t / E.length) d, E.getD (t % E.length) d) := by
  have hl : ∀ P ∈ E, ((fun P => E.map fun Q => (P, Q)) P).length = E.length :=
    fun _ _ => List.length_map _
  refine List.ext_getElem (by rw [RadicalRemoval.length_flatMap_const hl]; simp) ?_
  intro t h₁ h₂
  obtain ⟨e₁, e₂, e₃⟩ := RadicalRemovalW.RadicalF.getElem_flatMap_const E hl t h₁
  rw [e₃]
  have hE : 0 < E.length := by
    rw [List.length_map, List.length_range] at h₂
    rcases Nat.eq_zero_or_pos E.length with h | h
    · rw [h] at h₂; omega
    · exact h
  have hd : t / E.length < E.length := e₁
  have hm : t % E.length < E.length := Nat.mod_lt _ hE
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hd,
    List.getD_eq_getElem _ _ hm]

/-- **The generating-pair search by indices**: `pairProgs?` returns the programs with the indices
`t / M`, `t % M` of the first index `t` whose values pass the order test. -/
theorem pairProgs?_eq (O : MembershipOracle) (imgs : List (Equiv.Perm (Fin m))) :
    pairProgs? O imgs =
      (pairIdx? O ((eltProgs O imgs).map (SLP.eval imgs)) (PermGroup.order O imgs)).map fun t =>
        ((eltProgs O imgs).getD (t / (eltProgs O imgs).length) [],
          (eltProgs O imgs).getD (t % (eltProgs O imgs).length) []) := by
  unfold pairProgs? pairIdx?
  simp only
  rw [flatMap_pairs_eq _ [], List.find?_map, List.length_map]
  congr 2
  funext t
  simp only [Function.comp_apply, pairTest, List.length_map]
  rw [show (1 : Equiv.Perm (Fin m)) = SLP.eval imgs [] from rfl, List.getD_map, List.getD_map]

/-- **`genPair` through values**: the lifted pair is read off the values on `gT ++ gR` of the
elements of `⟨imgs⟩`, at the indices found by the order test on their values on `imgs`
(`EltF.valsFrom`, the value route: no program of `eltProgs` is built). -/
theorem genPair_eq (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gT : List (Equiv.Perm (Fin N))) :
    genPair O OL gR gT =
      pairOf O (valsFrom O (OL.run (gT ++ gR) gR).2 (OL.run (gT ++ gR) gR).2 []
          (List.finRange (OL.run (gT ++ gR) gR).1))
        (valsFrom O (OL.run (gT ++ gR) gR).2 (gT ++ gR) [] (List.finRange (OL.run (gT ++ gR) gR).1))
        (PermGroup.order O (OL.run (gT ++ gR) gR).2) := by
  rw [← map_eval_eltProgs, ← map_eval_eltProgs]
  unfold genPair pairOf
  rw [pairProgs?_eq]
  cases h : pairIdx? O ((eltProgs O (OL.run (gT ++ gR) gR).2).map
      (SLP.eval (OL.run (gT ++ gR) gR).2)) (PermGroup.order O (OL.run (gT ++ gR) gR).2) with
  | none => rfl
  | some t =>
    simp only [Option.map_some, List.length_map]
    rw [show (1 : Equiv.Perm (Fin N)) = SLP.eval (gT ++ gR) [] from rfl, List.getD_map,
      List.getD_map]

/-- One more index of the search. -/
theorem find?_range_succ (p : ℕ → Bool) (t : ℕ) :
    (List.range (t + 1)).find? p = ((List.range t).find? p).or (if p t then some t else none) := by
  rw [List.range_succ, List.find?_append, List.find?_singleton]

/-- The values are nonempty (each level has a point, the last level is `[1]`). -/
theorem length_valsFrom_pos {Γ : Type*} [Group Γ] (O : MembershipOracle)
    (Sc : List (Equiv.Perm (Fin m))) (T : List Γ) (pts : List (Fin m)) :
    0 < (valsFrom O Sc T [] pts).length := by
  have h := length_valsFrom_le O Sc T pts pts.length le_rfl
  rw [valsFrom_end] at h
  have h' : 1 ≤ (valsFrom O Sc T [] pts).length := by simpa using h
  omega

/-- **The values on the generators of the chain are distinct and fix the points already fixed**:
the values of `valsFrom O Sc Sc done rest` are pairwise distinct and fix every point of `done`
(the representatives of distinct orbit points differ at the new point; within a block the tail is
multiplied by one element). -/
theorem valsFrom_self_spec (O : MembershipOracle) (Sc : List (Equiv.Perm (Fin m)))
    (rest : List (Fin m)) : ∀ done : List (Fin m),
      (valsFrom O Sc Sc done rest).Nodup ∧
        ∀ v ∈ valsFrom O Sc Sc done rest, ∀ q ∈ done, v q = q := by
  induction rest with
  | nil =>
    intro done
    refine ⟨List.nodup_singleton _, fun v hv q _ => ?_⟩
    simp only [valsFrom, List.mem_singleton] at hv
    rw [hv]
    rfl
  | cons p rest ih =>
    intro done
    obtain ⟨ihn, ihf⟩ := ih (done ++ [p])
    have hK : (pstab O Sc done).map (fun y => SLP.eval Sc y.2) =
        (pstab O Sc done).map Prod.fst :=
      List.map_congr_left fun y hy => PermGroup.eval_pstab O Sc done y hy
    have hblk : ∀ x ∈ orbitTransversal ((pstab O Sc done).map Prod.fst) p,
        ∀ v ∈ (valsFrom O Sc Sc (done ++ [p]) rest).map
          (fun t => SLP.eval ((pstab O Sc done).map fun y => SLP.eval Sc y.2) x.2 * t),
        (∀ q ∈ done, v q = q) ∧ v p = x.1 := by
      intro x hx v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
      rw [hK]
      have hc := SLP.eval_mem_closure ((pstab O Sc done).map Prod.fst) x.2
      have hcf := RadicalRemoval.apply_eq_of_mem_closure_pstab O Sc done hc
      have hcp := PermGroup.eval_orbitTransversal _ p x hx
      refine ⟨fun q hq => ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, ihf t ht q (List.mem_append_left _ hq), hcf q hq]
      · rw [Equiv.Perm.mul_apply, ihf t ht p (by simp), hcp]
    refine ⟨?_, fun v hv q hq => ?_⟩
    · rw [valsFrom, List.nodup_flatMap]
      refine ⟨fun x _ => ihn.map (mul_right_injective _), ?_⟩
      have hnd := PermGroup.nodup_orbitTransversal ((pstab O Sc done).map Prod.fst) p
      refine (List.pairwise_map.1 hnd).imp_of_mem fun {a b} ha hb hab v hva hvb => hab ?_
      exact (hblk a ha v hva).2.symm.trans (hblk b hb v hvb).2
    · rw [valsFrom, List.mem_flatMap] at hv
      obtain ⟨x, hx, hvx⟩ := hv
      exact (hblk x hx v hvx).1 q hq

/-- **The number of elements enumerated by `eltProgs` is the order of the group.** -/
theorem length_eltProgs_eq_card (O : MembershipOracle) (imgs : List (Equiv.Perm (Fin m))) :
    (eltProgs O imgs).length = Nat.card (closureList imgs) := by
  have hV := map_eval_eltProgs O imgs imgs
  have hnd : ((eltProgs O imgs).map (SLP.eval imgs)).Nodup := by
    rw [hV]; exact (valsFrom_self_spec O imgs _ []).1
  have hmem : ∀ g, g ∈ closureList imgs ↔
      g ∈ ((eltProgs O imgs).map (SLP.eval imgs)).toFinset := by
    intro g
    rw [List.mem_toFinset]
    constructor
    · intro hg
      obtain ⟨P, hP, rfl⟩ := exists_mem_eltProgs O imgs hg
      exact List.mem_map_of_mem hP
    · intro hg
      obtain ⟨P, -, rfl⟩ := List.mem_map.1 hg
      exact SLP.eval_mem_closure imgs P
  have hlen : (eltProgs O imgs).length = ((eltProgs O imgs).map (SLP.eval imgs)).length := by
    simp
  rw [hlen, ← List.toFinset_card_of_nodup hnd, Nat.card_congr (Equiv.subtypeEquivRight hmem),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **The order of the image group of [LST26] is the order of the factor** `S̃/R` (for `S̃/R`
nonabelian simple, the hypotheses of `genPair_spec`). -/
theorem card_run_eq_relIndex (OL : SimpleQuotientRepOracle) {gR gT : List (Equiv.Perm (Fin N))}
    (hR : NormalIn (closureList gR) (preimageClosure gT gR))
    (hs : IsSimpleMod (closureList gR) (preimageClosure gT gR))
    (hna : IsNonabelianMod (closureList gR) (preimageClosure gT gR)) :
    Nat.card (closureList (OL.run (gT ++ gR) gR).2) =
      (closureList gR).relIndex (preimageClosure gT gR) := by
  have hA := closureList_append_eq_preimageClosure gT gR
  rw [← hA] at hR hs hna ⊢
  obtain ⟨φ, hker, himgs⟩ := OL.rep (gT ++ gR) gR hR hs hna
  rw [attach_map_eq_map_subGens] at himgs
  have hrange := range_eq_closureList_map_subGens φ
  rw [← himgs] at hrange
  rw [← hrange, ← Subgroup.index_ker, hker]
  rfl

/-- **At most `|Sᵢ|²` candidate pairs** (Lemma 10, "enumerate an ordered generating pair `pᵢ` of
`Sᵢ`"): under the hypotheses of `genPair_spec`, the number `M` of elements enumerated for the
factor is `[S̃ : R] = |Sᵢ|`, so the pair search of `genPair` tests at most `|Sᵢ|²` pairs. -/
theorem length_eltProgs_eq_relIndex (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    {gR gT : List (Equiv.Perm (Fin N))}
    (hR : NormalIn (closureList gR) (preimageClosure gT gR))
    (hs : IsSimpleMod (closureList gR) (preimageClosure gT gR))
    (hna : IsNonabelianMod (closureList gR) (preimageClosure gT gR)) :
    (eltProgs O (OL.run (gT ++ gR) gR).2).length =
      (closureList gR).relIndex (preimageClosure gT gR) := by
  rw [length_eltProgs_eq_card, card_run_eq_relIndex OL hR hs hna]

end GenPairF

/-! ### `PairSearchW`: the first pair of values passing the order test -/

namespace PairSearchW

open GenPairF

variable {O : MembershipOracle}

/-- The bank of the routines: register `j` is register `20 + j`. -/
def sbank (C : MembershipCode O) {k : ℕ} (hk : k ≤ 96 + OrderW.bk C) (j : Fin k) :
    Fin (20 + (96 + OrderW.bk C)) :=
  ⟨20 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem sbank_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ 96 + OrderW.bk C) :
    (sbank C hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [sbank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers. -/
theorem sbank_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ 96 + OrderW.bk C) (j : Fin k)
    (i : Fin (20 + (96 + OrderW.bk C))) (hi : i.val < 20) : sbank C hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [sbank] at this
  omega

theorem h12 (C : MembershipCode O) : 12 ≤ 96 + OrderW.bk C := by omega

section Regs

variable {C : MembershipCode O}

/-- Input: the values `vI` (`PermListAt`, degree `m`; preserved). -/
abbrev pv : Fin (20 + (96 + OrderW.bk C)) := ⟨0, by omega⟩
/-- Input: the order to match (a block, `Holds`; preserved). -/
abbrev pord : Fin (20 + (96 + OrderW.bk C)) := ⟨1, by omega⟩
/-- Input: the degree `m` (preserved). -/
abbrev mm : Fin (20 + (96 + OrderW.bk C)) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (20 + (96 + OrderW.bk C)) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (20 + (96 + OrderW.bk C)) := ⟨4, by omega⟩
/-- The frontier (restored at the end). -/
abbrev frontier : Fin (20 + (96 + OrderW.bk C)) := ⟨5, by omega⟩
/-- Output: `1` if a pair is found and `0` otherwise. -/
abbrev found : Fin (20 + (96 + OrderW.bk C)) := ⟨6, by omega⟩
/-- Output: the index of the pair found. -/
abbrev tsel : Fin (20 + (96 + OrderW.bk C)) := ⟨7, by omega⟩
/-- Loop index: the index `t` of the pair `(t / M, t % M)`. -/
abbrev tt : Fin (20 + (96 + OrderW.bk C)) := ⟨8, by omega⟩
/-- The number `M²` of pairs. -/
abbrev lim : Fin (20 + (96 + OrderW.bk C)) := ⟨9, by omega⟩
/-- The number `M` of values. -/
abbrev nM : Fin (20 + (96 + OrderW.bk C)) := ⟨10, by omega⟩
/-- Scratch. -/
abbrev t : Fin (20 + (96 + OrderW.bk C)) := ⟨11, by omega⟩
/-- Scratch. -/
abbrev a : Fin (20 + (96 + OrderW.bk C)) := ⟨12, by omega⟩
/-- Constant one. -/
abbrev one : Fin (20 + (96 + OrderW.bk C)) := ⟨13, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (20 + (96 + OrderW.bk C)) := ⟨14, by omega⟩
/-- Constant two. -/
abbrev two : Fin (20 + (96 + OrderW.bk C)) := ⟨15, by omega⟩
/-- The base of the scratch (the initial frontier). -/
abbrev fz : Fin (20 + (96 + OrderW.bk C)) := ⟨16, by omega⟩
/-- Scratch address. -/
abbrev u : Fin (20 + (96 + OrderW.bk C)) := ⟨17, by omega⟩
/-- Bank register `OrderW.pS`. -/
abbrev oS : Fin (20 + (96 + OrderW.bk C)) := ⟨20, by omega⟩
/-- Bank register `OrderW.nn`. -/
abbrev oNn : Fin (20 + (96 + OrderW.bk C)) := ⟨21, by omega⟩
/-- Bank register `OrderW.beta`. -/
abbrev oBeta : Fin (20 + (96 + OrderW.bk C)) := ⟨22, by omega⟩
/-- Bank register `OrderW.half`. -/
abbrev oHalf : Fin (20 + (96 + OrderW.bk C)) := ⟨23, by omega⟩
/-- Bank register `OrderW.frontier`. -/
abbrev oFr : Fin (20 + (96 + OrderW.bk C)) := ⟨24, by omega⟩
/-- Bank register `OrderW.res`. -/
abbrev oRes : Fin (20 + (96 + OrderW.bk C)) := ⟨25, by omega⟩
/-- Bank register `NatCmp.pa`. -/
abbrev cPa : Fin (20 + (96 + OrderW.bk C)) := ⟨20, by omega⟩
/-- Bank register `NatCmp.pb`. -/
abbrev cPb : Fin (20 + (96 + OrderW.bk C)) := ⟨21, by omega⟩
/-- Bank register `NatCmp.ord`. -/
abbrev cOrd : Fin (20 + (96 + OrderW.bk C)) := ⟨24, by omega⟩

end Regs

/-- The test of the pair `tt`: the list `[vI[tt / M], vI[tt % M]]` at the scratch base, its order
(`OrderW`), the comparison with the given order (`NatCmp`), and the record of `tt` on success. -/
def test (C : MembershipCode O) : Code .standard (20 + (96 + OrderW.bk C)) := ram[
  a ← tt / nM; a ← pv + a; a ← a + one; a ← *a;
  t ← tt % nM; t ← pv + t; t ← t + one; t ← *t;
  *fz ← two; u ← fz + one; *u ← a; u ← u + one; *u ← t; u ← u + one;
  oS ← fz; oNn ← mm; oBeta ← beta; oHalf ← half; oFr ← u;
  ⟪(OrderW.program C).rename (sbank C le_rfl)⟫;
  cPa ← oRes; cPb ← pord; ⟪NatCmp.program.rename (sbank C (h12 C))⟫; t ← cOrd;
  if t = one then [ found ← one; tsel ← tt ] else [ t ← t ] ]

/-- One index: the test, unless a pair was found. -/
def body (C : MembershipCode O) : Code .standard (20 + (96 + OrderW.bk C)) := ram[
  if found = zero then [ ⟪test C⟫ ] else [ t ← t ]; tt ← tt + one ]

/-- All indices `t < M²`. -/
def loop (C : MembershipCode O) : Code .standard (20 + (96 + OrderW.bk C)) :=
  .loop (.lt tt lim) (body C)

/-- **The pair search** (refines `GenPairF.pairIdx?`): the first index `t < M²` whose pair of
values `vI[t / M]`, `vI[t % M]` generates a group of the given order; the scratch of each test is
reused, and the frontier is restored. -/
def program (C : MembershipCode O) : Code .standard (20 + (96 + OrderW.bk C)) := ram[
  one ← #1; zero ← #0; two ← #2; nM ← *pv; lim ← nM * nM; found ← #0; tsel ← #0;
  fz ← frontier; tt ← #0; ⟪loop C⟫; frontier ← fz ]

/-- The instruction bound of one test, for degree `m`. -/
def testTime (C : MembershipCode O) (m : ℕ) : ℕ :=
  OrderW.time C m 2 + NatCmp.time (m * m + 1) (m * m + 1) + 30

/-- The instruction bound of one index. -/
def bodyTime (C : MembershipCode O) (m : ℕ) : ℕ := testTime C m + 5

/-- **The instruction bound**, for degree `m` and `M` values: at most `M²` tests. -/
def time (C : MembershipCode O) (m M : ℕ) : ℕ := M * M * (bodyTime C m + 2) + 15

/-- **The cells used** above the frontier (the scratch of one test), plus the slack `M²` (the
number of pairs is a loop bound, so it must fit a word). -/
def alloc (C : MembershipCode O) (m M : ℕ) : ℕ := 3 + OrderW.alloc C m 2 + M * M

set_option maxHeartbeats 16000000 in
/-- **One test.** -/
theorem test_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (20 + (96 + OrderW.bk C))) {m F0 PV PO ordI tv : ℕ}
    {vI : List (Equiv.Perm (Fin m))}
    (hpv : y.regs pv = PV) (hpord : y.regs pord = PO) (hmm : y.regs mm = m)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hfz : y.regs fz = F0)
    (htt : y.regs tt = tv) (hnM : y.regs nM = vI.length) (hone : y.regs one = 1)
    (htwo : y.regs two = 2)
    (hvI : PermListAt w y.mem PV vI F0) (hord : Holds w y.mem PO ordI)
    (hordE : blockEnd w PO ordI ≤ F0) (hdl : digitLen w ordI ≤ m * m + 1)
    (ht : tv < vI.length * vI.length)
    (hfit : Fits w (F0 + alloc C m vI.length)) :
    ∃ z, ExecWithin w (test C) y z (testTime C m) ∧
      (∀ r : Fin (20 + (96 + OrderW.bk C)), r.val < 20 → r ≠ found → r ≠ tsel → r ≠ t →
        r ≠ a → r ≠ u → z.regs r = y.regs r) ∧
      z.regs found = (if pairTest O vI ordI tv then 1 else y.regs found) ∧
      z.regs tsel = (if pairTest O vI ordI tv then tv else y.regs tsel) ∧
      (∀ c < F0, z.mem c = y.mem c) := by
  have hal : alloc C m vI.length = 3 + OrderW.alloc C m 2 + vI.length * vI.length := rfl
  have hM : 0 < vI.length := by
    rcases Nat.eq_zero_or_pos vI.length with h | h
    · rw [h] at ht; omega
    · exact h
  have hi : tv / vI.length < vI.length := by
    rw [Nat.div_lt_iff_lt_mul hM]; exact ht
  have hj : tv % vI.length < vI.length := Nat.mod_lt _ hM
  have hvf := hvI.1
  have hlen := hvI.2.1
  have hPi := hvI.2.2 _ hi
  have hPj := hvI.2.2 _ hj
  have hpi := hPi.lt
  have hpj := hPj.lt
  have f1 : Fits w (tv / vI.length) := hfit.of_le (by omega)
  have f2 : Fits w (PV + tv / vI.length) := hfit.of_le (by omega)
  have f3 : Fits w (PV + tv / vI.length + 1) := hfit.of_le (by omega)
  have f4 : Fits w (tv % vI.length) := hfit.of_le (by omega)
  have f5 : Fits w (PV + tv % vI.length) := hfit.of_le (by omega)
  have f6 : Fits w (PV + tv % vI.length + 1) := hfit.of_le (by omega)
  have f7 : Fits w (F0 + 1) := hfit.of_le (by omega)
  have f8 : Fits w (F0 + 1 + 1) := hfit.of_le (by omega)
  have f9 : Fits w (F0 + 1 + 1 + 1) := hfit.of_le (by omega)
  have e1 : PV + tv / vI.length + 1 = PV + 1 + tv / vI.length := by omega
  have e2 : PV + tv % vI.length + 1 = PV + 1 + tv % vI.length := by omega
  obtain ⟨Ai, hAi⟩ : ∃ v, y.mem (PV + 1 + tv / vI.length) = v := ⟨_, rfl⟩
  obtain ⟨Aj, hAj⟩ : ∃ v, y.mem (PV + 1 + tv % vI.length) = v := ⟨_, rfl⟩
  have hnz : vI.length ≠ 0 := by omega
  unfold test
  wram_exec [htt, hnM, hpv, hone, e1, e2, hAi, hAj, hfz, htwo, hmm, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update (Function.update (Function.update y.mem F0 2) (F0 + 1) Ai)
      (F0 + 1 + 1) Aj := by subst hx₁; rfl
  have mlo₁ : ∀ c < F0, x₁.mem c = y.mem c := fun c hc => by
    rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  set S2 : List (Equiv.Perm (Fin m)) := [vI.getD (tv / vI.length) 1, vI.getD (tv % vI.length) 1]
    with hS2
  have hS2l : PermListAt w x₁.mem F0 S2 (F0 + 3) := by
    have c0 : x₁.mem F0 = 2 := by
      rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    have c1 : x₁.mem (F0 + 1) = Ai := by
      rw [em₁, Function.update_of_ne (by omega), Function.update_self]
    have c2 : x₁.mem (F0 + 1 + 1) = Aj := by rw [em₁, Function.update_self]
    refine ⟨by simp [hS2], by rw [c0]; simp [hS2], fun k hk => ?_⟩
    simp only [hS2, List.length_cons, List.length_nil] at hk
    have hPi' := (hPi.mono_mem mlo₁).mono (show F0 ≤ F0 + 3 by omega)
    have hPj' := (hPj.mono_mem mlo₁).mono (show F0 ≤ F0 + 3 by omega)
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [hS2, List.getElem_cons_zero, List.getD_eq_getElem _ _ hi]
      rw [show F0 + 1 + 0 = F0 + 1 by omega, c1, ← hAi]
      exact hPi'
    · simp only [hS2, List.getElem_cons_succ, List.getElem_cons_zero,
        List.getD_eq_getElem _ _ hj]
      rw [c2, ← hAj]
      exact hPj'
  have hfO : Fits w (F0 + 3 + OrderW.alloc C m S2.length) := hfit.of_le (by simp [hS2]; omega)
  wram_call (OrderW.exec C hw (x₁.comap (sbank C le_rfl)) (N := m) (f := F0 + 3) (S := S2)
      (by show x₁.regs oFr = F0 + 3; subst hx₁; wram_simp)
      (by show x₁.regs oNn = m; subst hx₁; wram_simp)
      (by show x₁.regs oBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs oHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs oS) S2 (F0 + 3)
          rw [show x₁.regs oS = F0 by subst hx₁; wram_simp]; exact hS2l)
      hfO)
    renamed (sbank_injective C le_rfl) with y₂ ⟨⟨hA₂, hAlo₂, hAend₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  obtain ⟨PA, hPA⟩ : ∃ v, y₂.regs oRes = v := ⟨_, rfl⟩
  have hA₂' : Holds w y₂.mem PA (PermGroup.order O S2) := by rw [← hPA]; exact hA₂
  have hAend₂' : blockEnd w PA (PermGroup.order O S2) ≤ y₂.regs (sbank C le_rfl OrderW.frontier) := by
    rw [← hPA]; exact hAend₂
  have hhi₂' : y₂.regs (sbank C le_rfl OrderW.frontier) ≤ F0 + 3 + OrderW.alloc C m S2.length :=
    hhi₂
  have k₂ : ∀ r : Fin (20 + (96 + OrderW.bk C)), r.val < 20 → y₂.regs r = x₁.regs r :=
    fun r hr => hout₂ r fun q => sbank_ne C le_rfl q r hr
  have m₂ : ∀ c < F0 + 3, y₂.mem c = x₁.mem c := hmem₂
  have hord₂ : Holds w y₂.mem PO ordI :=
    hord.of_eqOn fun c _ hc => by rw [m₂ c (by omega), mlo₁ c (by omega)]
  have y₂pord : y₂.regs pord = PO := by rw [k₂ pord (by simp)]; subst hx₁; wram_simp [hpord]
  have fA : Fits w (blockEnd w PA (PermGroup.order O S2)) := hfit.of_le (by simp [hS2] at hhi₂'; omega)
  have fB : Fits w (blockEnd w PO ordI) := hfit.of_le (by omega)
  wram_exec [hPA, y₂pord]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have x₃a : x₃.regs cPa = PA := by subst hx₃; wram_simp
  have x₃b : x₃.regs cPb = PO := by subst hx₃; wram_simp
  wram_call (NatCmp.exec_rename (sbank C (h12 C)) (sbank_injective C (h12 C)) hw x₃
      (A := PermGroup.order O S2) (B := ordI)
      (by show Holds w x₃.mem (x₃.regs cPa) _; rw [em₃, x₃a]; exact hA₂')
      (by show Holds w x₃.mem (x₃.regs cPb) _; rw [em₃, x₃b]; exact hord₂)
      (by show Fits w (blockEnd w (x₃.regs cPa) _); rw [x₃a]; exact fA)
      (by show Fits w (blockEnd w (x₃.regs cPb) _); rw [x₃b]; exact fB))
    with y₃ ⟨hcmp₃, hmem₃, -, -, -, -, hout₃⟩
  have hcmp₃' : y₃.regs cOrd = (if PermGroup.order O S2 < ordI then 0
      else if PermGroup.order O S2 = ordI then 1 else 2) := hcmp₃
  have k₃ : ∀ r : Fin (20 + (96 + OrderW.bk C)), r.val < 20 → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r fun q => sbank_ne C (h12 C) q r hr
  have back : ∀ r : Fin (20 + (96 + OrderW.bk C)), r.val < 20 → r ≠ t → r ≠ a → r ≠ u →
      y₃.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    rw [k₃ r hr]
    have n₁ : r ≠ cPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cPb := Fin.ne_of_val_ne (by simp; omega)
    subst hx₃
    wram_simp
    rw [k₂ r hr]
    have n₃ : r ≠ oS := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ oNn := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ oBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ oHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ oFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  have y₃one : y₃.regs one = 1 := by
    rw [back one (by simp) (by simp) (by simp) (by simp), hone]
  have y₃tt : y₃.regs tt = tv := by
    rw [back tt (by simp) (by simp) (by simp) (by simp), htt]
  have m₃ : ∀ c < F0, y₃.mem c = y.mem c := fun c hc => by
    rw [hmem₃, em₃, m₂ c (by omega), mlo₁ c hc]
  have hS2len : S2.length = 2 := by simp [hS2]
  have hdA := WordRAM.digitLen_permOrder_le hw O S2
  have hNT : NatCmp.time (digitLen w (PermGroup.order O S2)) (digitLen w ordI) ≤
      NatCmp.time (m * m + 1) (m * m + 1) := by unfold NatCmp.time; omega
  have hpt : pairTest O vI ordI tv = decide (PermGroup.order O S2 = ordI) := by
    unfold pairTest
    rw [← hS2]
    by_cases h : PermGroup.order O S2 = ordI <;> simp [h]
  by_cases heq : PermGroup.order O S2 = ordI
  · have hc1 : y₃.regs cOrd = 1 := by rw [hcmp₃']; exact (IsAltTestW.cmp_eq_one_iff _ _).2 heq
    have hptT : pairTest O vI ordI tv = true := by rw [hpt]; simp [heq]
    wram_exec [hc1, y₃one, y₃tt]
    refine ⟨by unfold testTime; rw [hS2len] at *; omega, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_, ?_, ?_,
      fun c hc => ?_⟩
    · wram_simp
      exact back r hr h₃ h₄ h₅
    · wram_simp [hptT]
    · wram_simp [hptT]
    · wram_simp
      exact m₃ c hc
  · obtain ⟨v, hv, hv1⟩ : ∃ v, y₃.regs cOrd = v ∧ v ≠ 1 := ⟨_, rfl, by
      rw [hcmp₃']; intro h; exact heq ((IsAltTestW.cmp_eq_one_iff _ _).1 h)⟩
    have hptF : pairTest O vI ordI tv = false := by rw [hpt]; simp [heq]
    wram_exec [hv, y₃one]
    refine ⟨by unfold testTime; rw [hS2len] at *; omega, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_, ?_, ?_,
      fun c hc => ?_⟩
    · wram_simp
      exact back r hr h₃ h₄ h₅
    · wram_simp [hptF]
      exact back found (by simp) (by simp) (by simp) (by simp)
    · wram_simp [hptF]
      exact back tsel (by simp) (by simp) (by simp) (by simp)
    · wram_simp
      exact m₃ c hc

/-- **The invariant of the search** after the indices `t < tv`. -/
structure SInv (C : MembershipCode O) (y₀ : Data (20 + (96 + OrderW.bk C))) {m : ℕ}
    (vI : List (Equiv.Perm (Fin m))) (ordI F0 : ℕ) (tv : ℕ) (y : Data (20 + (96 + OrderW.bk C))) :
    Prop where
  regs : ∀ r : Fin (20 + (96 + OrderW.bk C)), r.val < 20 → r ≠ found → r ≠ tsel → r ≠ tt →
    r ≠ t → r ≠ a → r ≠ u → y.regs r = y₀.regs r
  tt_eq : y.regs tt = tv
  found_eq : y.regs found = if ((List.range tv).find? (pairTest O vI ordI)).isSome then 1 else 0
  tsel_eq : ∀ s, (List.range tv).find? (pairTest O vI ordI) = some s → y.regs tsel = s
  mem_lo : ∀ c < F0, y.mem c = y₀.mem c

set_option maxHeartbeats 8000000 in
/-- **One index of the search.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (20 + (96 + OrderW.bk C))} {m F0 PV PO ordI : ℕ}
    {vI : List (Equiv.Perm (Fin m))}
    (hpv : y₀.regs pv = PV) (hpord : y₀.regs pord = PO) (hmm : y₀.regs mm = m)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hfz : y₀.regs fz = F0)
    (hnM : y₀.regs nM = vI.length) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hzero : y₀.regs zero = 0)
    (hvI : PermListAt w y₀.mem PV vI F0) (hord : Holds w y₀.mem PO ordI)
    (hordE : blockEnd w PO ordI ≤ F0) (hdl : digitLen w ordI ≤ m * m + 1)
    (hfit : Fits w (F0 + alloc C m vI.length))
    (y : Data (20 + (96 + OrderW.bk C))) (hy : SInv C y₀ vI ordI F0 (y.regs tt) y)
    (hlt : y.regs tt < vI.length * vI.length) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C m) ∧ SInv C y₀ vI ordI F0 (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨tv, htv⟩ : ∃ v, y.regs tt = v := ⟨_, rfl⟩
  rw [htv] at hy hlt ⊢
  obtain ⟨hregs, -, hfound, htsel, hmem⟩ := hy
  have yr : ∀ r : Fin (20 + (96 + OrderW.bk C)), r.val < 20 → r ≠ found → r ≠ tsel → r ≠ tt →
      r ≠ t → r ≠ a → r ≠ u → y.regs r = y₀.regs r := hregs
  have ypv : y.regs pv = PV := by
    rw [yr pv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpv]
  have ypord : y.regs pord = PO := by
    rw [yr pord (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpord]
  have ymm : y.regs mm = m := by
    rw [yr mm (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hmm]
  have ybeta : y.regs beta = radix w := by
    rw [yr beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have yhalf : y.regs half = w / 2 := by
    rw [yr half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have yfz : y.regs fz = F0 := by
    rw [yr fz (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hfz]
  have ynM : y.regs nM = vI.length := by
    rw [yr nM (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnM]
  have yone : y.regs one = 1 := by
    rw [yr one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have ytwo : y.regs two = 2 := by
    rw [yr two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htwo]
  have yzero : y.regs zero = 0 := by
    rw [yr zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
  have hvI' : PermListAt w y.mem PV vI F0 := hvI.mono_mem hmem
  have hord' : Holds w y.mem PO ordI :=
    hord.of_eqOn fun c _ hc => hmem c (by omega)
  have fM : Fits w (tv + 1) := hfit.of_le (by unfold alloc; omega)
  have hrs := find?_range_succ (pairTest O vI ordI) tv
  cases hcase : (List.range tv).find? (pairTest O vI ordI) with
  | none =>
    rw [hcase] at hfound
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hfound
    unfold body
    wram_exec [hfound, yzero]
    refine WP.name fun y₁ hy₁ => ?_
    rw [hy₁]
    obtain ⟨z, hz, hzr, hzf, hzt, hzm⟩ := test_exec C hw y ypv ypord ymm ybeta yhalf yfz htv ynM
      yone ytwo hvI' hord' hordE hdl hlt hfit
    refine WP.of_execWithin hz ?_
    have zone : z.regs one = 1 := by
      rw [hzr one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), yone]
    have ztt : z.regs tt = tv := by
      rw [hzr tt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htv]
    wram_exec [ztt, zone]
    refine ⟨by unfold bodyTime; omega, ⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp, ?_, ?_,
      fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [hzr r hr h₁ h₂ h₄ h₅ h₆]
      exact yr r hr h₁ h₂ h₃ h₄ h₅ h₆
    · wram_simp
      rw [hzf, hfound, hrs, hcase]
      by_cases hp : pairTest O vI ordI tv <;> simp [hp]
    · intro s hs
      wram_simp
      rw [hrs, hcase] at hs
      by_cases hp : pairTest O vI ordI tv
      · simp [hp] at hs
        rw [hzt]
        simp only [hp, ite_true]
        exact hs
      · simp [hp] at hs
    · wram_simp
      rw [hzm c hc]
      exact hmem c hc
  | some s₀ =>
    rw [hcase] at hfound htsel
    simp only [Option.isSome_some, ite_true] at hfound
    have hne : (1 : ℕ) ≠ 0 := by omega
    unfold body
    wram_exec [hfound, yzero, htv, yone]
    refine ⟨by unfold bodyTime; omega, ⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp, ?_, ?_,
      fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp
      exact yr r hr h₁ h₂ h₃ h₄ h₅ h₆
    · wram_simp
      rw [hfound, hrs, hcase]
      simp
    · intro s hs
      wram_simp
      rw [hrs, hcase] at hs
      simp at hs
      rw [← hs]
      exact htsel s₀ rfl
    · wram_simp
      exact hmem c hc

set_option maxHeartbeats 8000000 in
/-- **The pair search on the word RAM** (refines `GenPairF.pairIdx?`). For `w ≥ 2`, the radix in
`beta`, `w / 2` in `half`, values `vI` of degree `m` at `pv` (`PermListAt`) and an order `ord` at
`pord` (`Holds`, at most `m² + 1` digits), both below the frontier `f`, `m` in `mm`, and
`f + alloc C m |vI|` fitting a word, the program tests the pairs `(vI[t / M], vI[t % M])` for
`t < M²` (`M = |vI|`) in order, the order of each by `OrderW` and the comparison by `NatCmp`,
skipping the tests after the first success: `found` is `1` iff `pairIdx? O vI ord` is some, and
then `tsel` holds it, within `time C m |vI|` instructions (at most `M²` tests). The scratch of the
tests is reused and the frontier is restored; memory below `f` and the input registers are
unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (20 + (96 + OrderW.bk C)))
    {m f PV PO ordI : ℕ} {vI : List (Equiv.Perm (Fin m))}
    (hf : x.regs frontier = f) (hpv : x.regs pv = PV) (hpord : x.regs pord = PO)
    (hmm : x.regs mm = m) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hvI : PermListAt w x.mem PV vI f) (hord : Holds w x.mem PO ordI)
    (hordE : blockEnd w PO ordI ≤ f) (hdl : digitLen w ordI ≤ m * m + 1)
    (hfit : Fits w (f + alloc C m vI.length)) :
    ∃ y, ExecWithin w (program C) x y (time C m vI.length) ∧
      y.regs found = (if (pairIdx? O vI ordI).isSome then 1 else 0) ∧
      (∀ s, pairIdx? O vI ordI = some s → y.regs tsel = s) ∧
      y.regs frontier = f ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pv = PV ∧ y.regs pord = PO ∧ y.regs mm = m ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hal : alloc C m vI.length = 3 + OrderW.alloc C m 2 + vI.length * vI.length := rfl
  have hvf := hvI.1
  have hlen := hvI.2.1
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h1 : Fits w 1 := h2.of_le (by omega)
  have fMM : Fits w (vI.length * vI.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpv, hlen, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀tt : y₀.regs tt = 0 := by subst hy₀; wram_simp
  have hI₀ : SInv C y₀ vI ordI f (y₀.regs tt) y₀ := by
    rw [y₀tt]
    refine ⟨fun r _ _ _ _ _ _ _ => rfl, y₀tt, ?_, fun s hs => by simp at hs, fun c _ => rfl⟩
    subst hy₀; wram_simp; simp
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := tt) (limit := lim)
    (body := body C) (N := vI.length * vI.length) (T := bodyTime C m)
    (SInv C y₀ vI ordI f)
    (fun y hy => by
      rw [hy.regs lim (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      subst hy₀; wram_simp)
    (fun y hy hlt => body_step C hw (y₀ := y₀) (m := m) (F0 := f) (PV := PV) (PO := PO)
      (ordI := ordI) (vI := vI) (by subst hy₀; wram_simp [hpv]) (by subst hy₀; wram_simp [hpord])
      (by subst hy₀; wram_simp [hmm]) (by subst hy₀; wram_simp [hbeta])
      (by subst hy₀; wram_simp [hhalf]) (by subst hy₀; wram_simp [hf])
      (by subst hy₀; wram_simp) (by subst hy₀; wram_simp) (by subst hy₀; wram_simp)
      (by subst hy₀; wram_simp) (by rw [em₀]; exact hvI) (by rw [em₀]; exact hord) hordE hdl
      hfit y hy hlt)
    (by rw [y₀tt]; exact Nat.zero_le _) hI₀
  rw [y₀tt, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g₁, -, gfound, gtsel, gmem⟩ := hI₁
  have r₁ : ∀ r : Fin (20 + (96 + OrderW.bk C)), r.val < 20 → r ≠ found → r ≠ tsel → r ≠ tt →
      r ≠ t → r ≠ a → r ≠ u → y₁.regs r = y₀.regs r := g₁
  have y₁fz : y₁.regs fz = f := by
    rw [r₁ fz (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₀; wram_simp [hf]
  wram_exec [y₁fz]
  refine ⟨by unfold time; omega, ?_, ?_, by wram_simp, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [gfound]
    rfl
  · intro s hs
    wram_simp
    exact gtsel s hs
  · wram_simp
    rw [gmem c hc, em₀]
  · wram_simp
    rw [r₁ pv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₀; wram_simp [hpv]
  · wram_simp
    rw [r₁ pord (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₀; wram_simp [hpord]
  · wram_simp
    rw [r₁ mm (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₀; wram_simp [hmm]
  · wram_simp
    rw [r₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₀; wram_simp [hbeta]
  · wram_simp
    rw [r₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₀; wram_simp [hhalf]

/-- **The pair search on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (20 + (96 + OrderW.bk C)) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {m f PV PO ordI : ℕ}
    {vI : List (Equiv.Perm (Fin m))}
    (hf : x.regs (g frontier) = f) (hpv : x.regs (g pv) = PV) (hpord : x.regs (g pord) = PO)
    (hmm : x.regs (g mm) = m) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2)
    (hvI : PermListAt w x.mem PV vI f) (hord : Holds w x.mem PO ordI)
    (hordE : blockEnd w PO ordI ≤ f) (hdl : digitLen w ordI ≤ m * m + 1)
    (hfit : Fits w (f + alloc C m vI.length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C m vI.length) ∧
      y.regs (g found) = (if (pairIdx? O vI ordI).isSome then 1 else 0) ∧
      (∀ s, pairIdx? O vI ordI = some s → y.regs (g tsel) = s) ∧
      y.regs (g frontier) = f ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pv) = PV ∧ y.regs (g pord) = PO ∧ y.regs (g mm) = m ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hpv hpord hmm hbeta hhalf hvI hord hordE
      hdl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end PairSearchW

/-! ### `GenPairW`: the lifted generating pair of one factor -/

namespace GenPairW

open GenPairF EltF

variable {O : MembershipOracle} {OL : SimpleQuotientRepOracle}

/-- The size of the bank shared by the routines (`ValsW` is the largest of the routines with the
membership code, the [LST26] code is added). -/
def bG (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) : ℕ :=
  (24 + (16 + (110 + OrderW.bk C))) + CQ.r

/-- The bank: register `j` of a routine is register `32 + j`. -/
def gbank {K k : ℕ} (hk : k ≤ K) (j : Fin k) : Fin (32 + K) := ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem gbank_injective {K k : ℕ} (hk : k ≤ K) : (gbank hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [gbank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers. -/
theorem gbank_ne {K k : ℕ} (hk : k ≤ K) (j : Fin k) (i : Fin (32 + K)) (hi : i.val < 32) :
    gbank hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [gbank] at this
  omega

theorem leV (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    24 + (16 + (110 + OrderW.bk C)) ≤ bG C CQ := by unfold bG; omega
theorem leQ (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) : CQ.r ≤ bG C CQ := by
  unfold bG; omega
theorem leO (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    96 + OrderW.bk C ≤ bG C CQ := by unfold bG; omega
theorem leS (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    20 + (96 + OrderW.bk C) ≤ bG C CQ := by unfold bG; omega
theorem le12 (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) : 12 ≤ bG C CQ := by
  unfold bG; omega

section Regs

variable {K : ℕ}

/-- Input: the generators `gT` of the factor (`PermListAt`; preserved). -/
abbrev pT : Fin (32 + K) := ⟨0, by omega⟩
/-- Input: the generators `gR` of `R` (`PermListAt`; preserved). -/
abbrev pR : Fin (32 + K) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (32 + K) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + K) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + K) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + K) := ⟨5, by omega⟩
/-- Output: the address of the first permutation of the pair (`PermAt`). -/
abbrev resA : Fin (32 + K) := ⟨6, by omega⟩
/-- Output: the address of the second permutation of the pair (`PermAt`). -/
abbrev resB : Fin (32 + K) := ⟨7, by omega⟩
/-- The list `gT ++ gR`. -/
abbrev pGs : Fin (32 + K) := ⟨8, by omega⟩
/-- The output of [LST26] (`DegPermListAt`). -/
abbrev pQ : Fin (32 + K) := ⟨9, by omega⟩
/-- The degree `m` of the images. -/
abbrev mdeg : Fin (32 + K) := ⟨10, by omega⟩
/-- The images (`PermListAt`). -/
abbrev pImg : Fin (32 + K) := ⟨11, by omega⟩
/-- The points `0, …, m - 1` (a word array). -/
abbrev pPts : Fin (32 + K) := ⟨12, by omega⟩
/-- The order of the group of the images (a block). -/
abbrev pOrd : Fin (32 + K) := ⟨13, by omega⟩
/-- The values on the images (`PermListAt`). -/
abbrev pVI : Fin (32 + K) := ⟨14, by omega⟩
/-- The values on `gT ++ gR` (`PermListAt`). -/
abbrev pVG : Fin (32 + K) := ⟨15, by omega⟩
/-- The flag of the search. -/
abbrev found : Fin (32 + K) := ⟨16, by omega⟩
/-- The index found by the search. -/
abbrev tsel : Fin (32 + K) := ⟨17, by omega⟩
/-- The number of values. -/
abbrev nM : Fin (32 + K) := ⟨18, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + K) := ⟨19, by omega⟩
/-- Scratch. -/
abbrev a : Fin (32 + K) := ⟨20, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + K) := ⟨21, by omega⟩
/-- Loop index of the points. -/
abbrev kk : Fin (32 + K) := ⟨22, by omega⟩

end Regs

section BankRegs

variable {C : MembershipCode O} {CQ : SimpleQuotientRepCode OL}

/-- Bank register `PermListAppendW.pa`. -/
abbrev aPa : Fin (32 + bG C CQ) := ⟨32, by have := le12 C CQ; omega⟩
/-- Bank register `PermListAppendW.pb`. -/
abbrev aPb : Fin (32 + bG C CQ) := ⟨33, by have := le12 C CQ; omega⟩
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aFr : Fin (32 + bG C CQ) := ⟨34, by have := le12 C CQ; omega⟩
/-- Bank register `PermListAppendW.res`. -/
abbrev aRes : Fin (32 + bG C CQ) := ⟨35, by have := le12 C CQ; omega⟩
/-- Bank register `CQ.pG`. -/
abbrev qG : Fin (32 + bG C CQ) := gbank (leQ C CQ) CQ.pG
/-- Bank register `CQ.pK`. -/
abbrev qK : Fin (32 + bG C CQ) := gbank (leQ C CQ) CQ.pK
/-- Bank register `CQ.beta`. -/
abbrev qBeta : Fin (32 + bG C CQ) := gbank (leQ C CQ) CQ.beta
/-- Bank register `CQ.half`. -/
abbrev qHalf : Fin (32 + bG C CQ) := gbank (leQ C CQ) CQ.half
/-- Bank register `CQ.frontier`. -/
abbrev qFr : Fin (32 + bG C CQ) := gbank (leQ C CQ) CQ.frontier
/-- Bank register `CQ.res`. -/
abbrev qRes : Fin (32 + bG C CQ) := gbank (leQ C CQ) CQ.res
/-- Bank register `OrderW.pS`. -/
abbrev oS : Fin (32 + bG C CQ) := ⟨32, by have := le12 C CQ; omega⟩
/-- Bank register `OrderW.nn`. -/
abbrev oNn : Fin (32 + bG C CQ) := ⟨33, by have := le12 C CQ; omega⟩
/-- Bank register `OrderW.beta`. -/
abbrev oBeta : Fin (32 + bG C CQ) := ⟨34, by have := le12 C CQ; omega⟩
/-- Bank register `OrderW.half`. -/
abbrev oHalf : Fin (32 + bG C CQ) := ⟨35, by have := le12 C CQ; omega⟩
/-- Bank register `OrderW.frontier`. -/
abbrev oFr : Fin (32 + bG C CQ) := ⟨36, by have := le12 C CQ; omega⟩
/-- Bank register `OrderW.res`. -/
abbrev oRes : Fin (32 + bG C CQ) := ⟨37, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.pSc`. -/
abbrev vSc : Fin (32 + bG C CQ) := ⟨32, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.pT`. -/
abbrev vT : Fin (32 + bG C CQ) := ⟨33, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.mm`. -/
abbrev vMm : Fin (32 + bG C CQ) := ⟨34, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.nn`. -/
abbrev vNn : Fin (32 + bG C CQ) := ⟨35, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.pts`. -/
abbrev vPts : Fin (32 + bG C CQ) := ⟨36, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.np`. -/
abbrev vNp : Fin (32 + bG C CQ) := ⟨37, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.beta`. -/
abbrev vBeta : Fin (32 + bG C CQ) := ⟨38, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.half`. -/
abbrev vHalf : Fin (32 + bG C CQ) := ⟨39, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.frontier`. -/
abbrev vFr : Fin (32 + bG C CQ) := ⟨40, by have := le12 C CQ; omega⟩
/-- Bank register `ValsW.res`. -/
abbrev vRes : Fin (32 + bG C CQ) := ⟨41, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.pv`. -/
abbrev sPv : Fin (32 + bG C CQ) := ⟨32, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.pord`. -/
abbrev sPord : Fin (32 + bG C CQ) := ⟨33, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.mm`. -/
abbrev sMm : Fin (32 + bG C CQ) := ⟨34, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.beta`. -/
abbrev sBeta : Fin (32 + bG C CQ) := ⟨35, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.half`. -/
abbrev sHalf : Fin (32 + bG C CQ) := ⟨36, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.frontier`. -/
abbrev sFr : Fin (32 + bG C CQ) := ⟨37, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.found`. -/
abbrev sFound : Fin (32 + bG C CQ) := ⟨38, by have := le12 C CQ; omega⟩
/-- Bank register `PairSearchW.tsel`. -/
abbrev sTsel : Fin (32 + bG C CQ) := ⟨39, by have := le12 C CQ; omega⟩
/-- Bank register `PermOne.frontier`. -/
abbrev pFr : Fin (32 + bG C CQ) := ⟨34, by have := le12 C CQ; omega⟩
/-- Bank register `PermOne.res`. -/
abbrev pRes : Fin (32 + bG C CQ) := ⟨35, by have := le12 C CQ; omega⟩
/-- Bank register `PermOne.n`. -/
abbrev pN : Fin (32 + bG C CQ) := ⟨36, by have := le12 C CQ; omega⟩

end BankRegs

/-- The input roles of the [LST26] code are distinct registers. -/
theorem qroles (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    (qG (C := C) (CQ := CQ)) ≠ qK ∧ (qG (C := C) (CQ := CQ)) ≠ qBeta ∧
      (qG (C := C) (CQ := CQ)) ≠ qHalf ∧ (qG (C := C) (CQ := CQ)) ≠ qFr ∧
      (qK (C := C) (CQ := CQ)) ≠ qBeta ∧ (qK (C := C) (CQ := CQ)) ≠ qHalf ∧
      (qK (C := C) (CQ := CQ)) ≠ qFr ∧ (qBeta (C := C) (CQ := CQ)) ≠ qHalf ∧
      (qBeta (C := C) (CQ := CQ)) ≠ qFr ∧ (qHalf (C := C) (CQ := CQ)) ≠ qFr := by
  have hnd := CQ.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -⟩ := hnd
  have inj := gbank_injective (leQ C CQ)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- [LST26] in its bank. -/
def repCode (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := CQ.code.rename (gbank (leQ C CQ))

/-- The concatenation `gT ++ gR` (`PermListAppendW`) and the [LST26] call on `(gT ++ gR, gR)`;
the degree and the images are read at once. -/
def phaseA (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := ram[
  one ← #1; aPa ← pT; aPb ← pR; aFr ← frontier;
  ⟪PermListAppendW.program.rename (gbank (le12 C CQ))⟫; pGs ← aRes; frontier ← aFr;
  qG ← pGs; qK ← pR; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪repCode C CQ⟫; pQ ← qRes; frontier ← qFr;
  mdeg ← *pQ; pImg ← pQ + one; pImg ← *pImg ]

/-- The bound of the [LST26] contract at the call. -/
def callBound (CQ : SimpleQuotientRepCode OL) {N : ℕ} (gT gR : List (Equiv.Perm (Fin N))) :
    ℕ :=
  citedPolyBound CQ.c (permListsSize [gT ++ gR, gR])

/-- **The state after the first phase** from `x` (frontier `f`). -/
structure APost (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (w : ℕ)
    (x : Data (32 + bG C CQ)) {N : ℕ} (gT gR : List (Equiv.Perm (Fin N))) (f : ℕ)
    (y : Data (32 + bG C CQ)) : Prop where
  keep : ∀ i : Fin (32 + bG C CQ), i.val < 5 → y.regs i = x.regs i
  one_eq : y.regs one = 1
  gs : PermListAt w y.mem (y.regs pGs) (gT ++ gR) (y.regs frontier)
  mdeg_eq : y.regs mdeg = (OL.run (gT ++ gR) gR).1
  imgs : PermListAt w y.mem (y.regs pImg) (OL.run (gT ++ gR) gR).2 (y.regs frontier)
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + (1 + gT.length + gR.length) + callBound CQ gT gR
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 8000000 in
/-- **The first phase.** -/
theorem phaseA_exec (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + bG C CQ)) {N f : ℕ} {gT gR : List (Equiv.Perm (Fin N))}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) gT f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + (1 + gT.length + gR.length) + callBound CQ gT gR)) :
    ∃ y, ExecWithin w (phaseA C CQ) x y
        (PermListAppendW.time gT.length gR.length + callBound CQ gT gR + 20) ∧
      APost C CQ w x gT gR f y := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := qroles C CQ
  have hcb : callBound CQ gT gR = citedPolyBound CQ.c (permListsSize [gT ++ gR, gR]) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hTf := hT.1
  have hRf := hR.1
  unfold phaseA
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PermListAppendW.exec (x₁.comap (gbank (le12 C CQ))) (N := N) (f := f) (l₁ := gT)
      (l₂ := gR)
      (by show x₁.regs aFr = f; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs aPa) gT f; rw [em₁]; subst hx₁; wram_simp; exact hT)
      (by show PermListAt w x₁.mem (x₁.regs aPb) gR f; rw [em₁]; subst hx₁; wram_simp; exact hR)
      (hfit.of_le (by omega)))
    renamed (gbank_injective _) with y₁ ⟨⟨hres₁, hgs₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs aRes = f := hres₁
  have hfr₁' : y₁.regs aFr = f + 1 + gT.length + gR.length := hfr₁
  have hgs₁' : PermListAt w y₁.mem f (gT ++ gR) (f + 1 + gT.length + gR.length) := by
    rw [← hfr₁']; exact hgs₁
  have k₁ : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₁.regs i = x₁.regs i :=
    fun i hi => hout₁ i fun j => gbank_ne _ j i hi
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁pR : y₁.regs pR = x.regs pR := by rw [k₁ pR (by simp)]; subst hx₁; wram_simp
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hx₁; wram_simp [hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hx₁; wram_simp [hhalf]
  obtain ⟨F₁, hF₁⟩ : ∃ v, f + 1 + gT.length + gR.length = v := ⟨_, rfl⟩
  rw [hF₁] at hfr₁' hgs₁'
  wram_exec [hres₁', hfr₁', y₁pR, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hcq := CQ.exec (x₂.comap (gbank (leQ C CQ))) (N := N) (f := F₁) (gG := gT ++ gR) (gK := gR)
      hw
      (by show x₂.regs qBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs qHalf = w / 2; subst hx₂; wram_simp)
      (by show x₂.regs qFr = F₁; subst hx₂; wram_simp)
      (by show PermListAt w x₂.mem (x₂.regs qG) (gT ++ gR) F₁; rw [em₂]; subst hx₂; wram_simp; exact hgs₁')
      (by show PermListAt w x₂.mem (x₂.regs qK) gR F₁; rw [em₂]; subst hx₂; wram_simp; exact (hR.mono_mem m₁).mono (by omega))
      (hfit.of_le (by omega))
  unfold CitedRun at hcq
  wram_call hcq renamed (gbank_injective _) with y₂ ⟨⟨hout₂, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  obtain ⟨P2, hP2⟩ : ∃ p, y₂.regs qRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs qFr = F' := ⟨_, rfl⟩
  have hout₂' : DegPermListAt w y₂.mem P2 (OL.run (gT ++ gR) gR) F₂ := by
    rw [← hP2, ← hF₂]; exact hout₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + callBound CQ gT gR := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₂.regs i = x₂.regs i :=
    fun i hi => hframe₂ i fun j => gbank_ne _ j i hi
  have m₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hP2f := hout₂'.1
  have hdeg : y₂.mem P2 = (OL.run (gT ++ gR) gR).1 := hout₂'.2.1
  have himg := hout₂'.2.2
  have fP2 : Fits w (P2 + 1) := hfit.of_le (by omega)
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp)]
    subst hx₂
    wram_simp
    rw [k₁ one (by simp)]
    subst hx₁
    wram_simp
  wram_exec [hP2, hF₂, hdeg, y₂one]
  refine ⟨fun i hi => ?_, ?_, ?_, by wram_simp, ?_, ?_, ?_, fun c hc => ?_⟩
  · have n₁ : i ≠ pImg := Fin.ne_of_val_ne (by show i.val ≠ 11; omega)
    have n₂ : i ≠ mdeg := Fin.ne_of_val_ne (by show i.val ≠ 10; omega)
    have n₃ : i ≠ frontier := Fin.ne_of_val_ne (by show i.val ≠ 5; omega)
    have n₄ : i ≠ pQ := Fin.ne_of_val_ne (by show i.val ≠ 9; omega)
    wram_simp
    rw [k₂ i (by omega)]
    subst hx₂
    have n₅ : i ≠ qG := (gbank_ne _ _ i (by omega)).symm
    have n₆ : i ≠ qK := (gbank_ne _ _ i (by omega)).symm
    have n₇ : i ≠ qBeta := (gbank_ne _ _ i (by omega)).symm
    have n₈ : i ≠ qHalf := (gbank_ne _ _ i (by omega)).symm
    have n₉ : i ≠ qFr := (gbank_ne _ _ i (by omega)).symm
    have n₁₀ : i ≠ pGs := Fin.ne_of_val_ne (by show i.val ≠ 8; omega)
    wram_simp
    rw [k₁ i (by omega)]
    subst hx₁
    have n₁₁ : i ≠ one := Fin.ne_of_val_ne (by show i.val ≠ 21; omega)
    wram_simp
  · wram_simp [y₂one]
  · wram_simp
    rw [k₂ pGs (by simp)]
    subst hx₂
    wram_simp
    exact (hgs₁'.mono_mem fun c hc => m₂ c hc).mono hlo₂'
  · wram_simp
    exact himg
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]

/-- Write the point `kk` at `pPts + kk`. -/
def fillBody {K : ℕ} : Code .standard (32 + K) := ram[ t ← pPts + kk; *t ← kk; kk ← kk + one ]

/-- The points `0, …, m - 1`. -/
def fillLoop {K : ℕ} : Code .standard (32 + K) := .loop (.lt kk mdeg) fillBody

/-- `OrderW` in its bank. -/
def orderCode (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := (OrderW.program C).rename (gbank (leO C CQ))

/-- `ValsW` in its bank. -/
def valsCode (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := (ValsW.program C).rename (gbank (leV C CQ))

/-- The points `0, …, m - 1`, the order of `⟨imgs⟩` (`OrderW`), and the values of the elements of
`⟨imgs⟩` on `imgs` and on `gT ++ gR` (`ValsW`, twice). -/
def phaseB (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := ram[
  pPts ← frontier; kk ← #0; ⟪fillLoop⟫; frontier ← pPts + mdeg;
  oS ← pImg; oNn ← mdeg; oBeta ← beta; oHalf ← half; oFr ← frontier; ⟪orderCode C CQ⟫;
  pOrd ← oRes; frontier ← oFr;
  vSc ← pImg; vT ← pImg; vMm ← mdeg; vNn ← mdeg; vPts ← pPts; vNp ← mdeg; vBeta ← beta;
  vHalf ← half; vFr ← frontier; ⟪valsCode C CQ⟫; pVI ← vRes; frontier ← vFr;
  vSc ← pImg; vT ← pGs; vMm ← mdeg; vNn ← nn; vPts ← pPts; vNp ← mdeg; vBeta ← beta;
  vHalf ← half; vFr ← frontier; ⟪valsCode C CQ⟫; pVG ← vRes; frontier ← vFr ]

/-- The instruction bound of the second phase, for degree `m` of the images, `s` images, degree
`N` and `M` elements. -/
def bTime (C : MembershipCode O) (m s N M : ℕ) : ℕ :=
  m * 5 + OrderW.time C m s + ValsW.time C m s m M m + ValsW.time C m s N M m + 60

/-- The cells allocated by the second phase. -/
def bAlloc (C : MembershipCode O) (m s N M : ℕ) : ℕ :=
  m + OrderW.alloc C m s + ValsW.alloc C m s m M m + ValsW.alloc C m s N M m

/-- The points as a word array. -/
theorem wordsAt_finRange {m₀ : ℕ → ℕ} {P F m : ℕ} (hPF : P + m ≤ F)
    (h : ∀ a < m, m₀ (P + a) = a) : WordsAt m₀ P ((List.finRange m).map Fin.val) F := by
  refine ⟨by simpa using hPF, fun a ha => ?_⟩
  simp only [List.length_map, List.length_finRange] at ha
  rw [h a ha, List.getD_eq_getElem _ _ (by simpa using ha)]
  simp

/-- **The state after the second phase** from `y` (frontier `F`). -/
structure BPost (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (w : ℕ)
    (y : Data (32 + bG C CQ)) {m N : ℕ} (imgs : List (Equiv.Perm (Fin m)))
    (gs : List (Equiv.Perm (Fin N))) (F : ℕ) (z : Data (32 + bG C CQ)) : Prop where
  keep : ∀ i : Fin (32 + bG C CQ), i.val < 32 → i ≠ pPts → i ≠ kk → i ≠ t → i ≠ frontier →
    i ≠ pOrd → i ≠ pVI → i ≠ pVG → z.regs i = y.regs i
  ord : Holds w z.mem (z.regs pOrd) (PermGroup.order O imgs)
  ord_end : blockEnd w (z.regs pOrd) (PermGroup.order O imgs) ≤ z.regs frontier
  vI : PermListAt w z.mem (z.regs pVI) (valsFrom O imgs imgs [] (List.finRange m))
    (z.regs frontier)
  vG : PermListAt w z.mem (z.regs pVG) (valsFrom O imgs gs [] (List.finRange m))
    (z.regs frontier)
  lo : F ≤ z.regs frontier
  hi : z.regs frontier ≤ F + bAlloc C m imgs.length N (eltProgs O imgs).length
  mem_lt : ∀ c < F, z.mem c = y.mem c

set_option maxHeartbeats 16000000 in
/-- **The second phase.** -/
theorem phaseB_exec (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (32 + bG C CQ)) {m N F : ℕ} {imgs : List (Equiv.Perm (Fin m))}
    {gs : List (Equiv.Perm (Fin N))}
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hnn : y.regs nn = N) (hmdeg : y.regs mdeg = m) (hone : y.regs one = 1)
    (himgs : PermListAt w y.mem (y.regs pImg) imgs F) (hgs : PermListAt w y.mem (y.regs pGs) gs F)
    (hfit : Fits w (F + bAlloc C m imgs.length N (eltProgs O imgs).length)) :
    ∃ z, ExecWithin w (phaseB C CQ) y z (bTime C m imgs.length N (eltProgs O imgs).length) ∧
      BPost C CQ w y imgs gs F z := by
  have hal : bAlloc C m imgs.length N (eltProgs O imgs).length = m + OrderW.alloc C m imgs.length +
      ValsW.alloc C m imgs.length m (eltProgs O imgs).length m +
      ValsW.alloc C m imgs.length N (eltProgs O imgs).length m := rfl
  have hlen : (List.finRange m).length = m := List.length_finRange
  have hMI : (valsFrom O imgs imgs [] (List.finRange m)).length ≤ (eltProgs O imgs).length := by
    rw [length_valsFrom]; rfl
  have hMG : (valsFrom O imgs gs [] (List.finRange m)).length ≤ (eltProgs O imgs).length := by
    rw [length_valsFrom]; rfl
  obtain ⟨PI, hPI⟩ : ∃ v, y.regs pImg = v := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ v, y.regs pGs = v := ⟨_, rfl⟩
  rw [hPI] at himgs
  rw [hPG] at hgs
  have fF : Fits w F := hfit.of_le (by omega)
  have fFm : Fits w (F + m) := hfit.of_le (by omega)
  unfold phaseB
  wram_exec [hF]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀kk : y₀.regs kk = 0 := by subst hy₀; wram_simp
  -- the points
  obtain ⟨y₁, hy₁, ⟨g₁, g₂, g₃, -⟩, -⟩ := ExecWithin.loop_count (w := w) (index := kk)
    (limit := mdeg) (body := fillBody) (N := m) (T := 3)
    (fun j z => (∀ a < j, z.mem (F + a) = a) ∧
      (∀ c, ¬(F ≤ c ∧ c < F + j) → z.mem c = y₀.mem c) ∧
      (∀ r : Fin (32 + bG C CQ), r ≠ kk → r ≠ t → z.regs r = y₀.regs r) ∧ j ≤ m)
    (fun z hz => by
      rw [hz.2.2.1 mdeg (by simp) (by simp)]; subst hy₀; wram_simp [hmdeg])
    (fun z hz hlt => by
      obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
      rw [hj] at hz hlt ⊢
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hz
      have zP : z.regs pPts = F := by
        rw [e₃ pPts (by simp) (by simp)]; subst hy₀; wram_simp
      have zone : z.regs one = 1 := by
        rw [e₃ one (by simp) (by simp)]; subst hy₀; wram_simp [hone]
      have f₁ : Fits w (F + j) := hfit.of_le (by omega)
      have f₂ : Fits w (j + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [zP, hj, zone]
      refine ⟨⟨fun a ha => ?_, fun c hc => ?_, fun r h₁ h₂ => ?_, by omega⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | rfl
        · have : F + a ≠ F + j := by omega
          wram_simp
          exact e₁ a ha'
        · wram_simp
      · have : c ≠ F + j := by omega
        wram_simp
        exact e₂ c (by omega)
      · wram_simp
        exact e₃ r h₁ h₂)
    (by rw [y₀kk]; exact Nat.zero_le _)
    (by rw [y₀kk]; exact ⟨fun a ha => absurd ha (Nat.not_lt_zero _), fun c _ => rfl,
      fun r _ _ => rfl, Nat.zero_le _⟩)
  rw [y₀kk, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  have r₁ : ∀ r : Fin (32 + bG C CQ), r ≠ kk → r ≠ t → y₁.regs r = y₀.regs r := g₃
  have em₀ : y₀.mem = y.mem := by subst hy₀; rfl
  have m₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [g₂ c (by omega), em₀]
  have y₁P : y₁.regs pPts = F := by rw [r₁ pPts (by simp) (by simp)]; subst hy₀; wram_simp
  have y₁m : y₁.regs mdeg = m := by
    rw [r₁ mdeg (by simp) (by simp)]; subst hy₀; wram_simp [hmdeg]
  have y₁I : y₁.regs pImg = PI := by
    rw [r₁ pImg (by simp) (by simp)]; subst hy₀; wram_simp [hPI]
  have y₁beta : y₁.regs beta = radix w := by
    rw [r₁ beta (by simp) (by simp)]; subst hy₀; wram_simp [hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [r₁ half (by simp) (by simp)]; subst hy₀; wram_simp [hhalf]
  have hpts₁ : WordsAt y₁.mem F ((List.finRange m).map Fin.val) (F + m) :=
    wordsAt_finRange le_rfl g₁
  have himgs₁ : PermListAt w y₁.mem PI imgs (F + m) := (himgs.mono_mem m₁).mono (by omega)
  have fO : Fits w (F + m + OrderW.alloc C m imgs.length) := hfit.of_le (by omega)
  wram_exec [y₁P, y₁m, y₁I, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (OrderW.exec C hw (x₂.comap (gbank (leO C CQ))) (N := m) (f := F + m) (S := imgs)
      (by show x₂.regs oFr = F + m; subst hx₂; wram_simp)
      (by show x₂.regs oNn = m; subst hx₂; wram_simp)
      (by show x₂.regs oBeta = radix w; subst hx₂; wram_simp)
      (by show x₂.regs oHalf = w / 2; subst hx₂; wram_simp)
      (by show PermListAt w x₂.mem (x₂.regs oS) imgs (F + m)
          rw [em₂, show x₂.regs oS = PI by subst hx₂; wram_simp]; exact himgs₁)
      fO)
    renamed (gbank_injective _) with y₂ ⟨⟨hord₂, hordlo₂, hordE₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  obtain ⟨PO, hPO⟩ : ∃ v, y₂.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs oFr = v := ⟨_, rfl⟩
  have hord₂' : Holds w y₂.mem PO (PermGroup.order O imgs) := by rw [← hPO]; exact hord₂
  have hordE₂' : blockEnd w PO (PermGroup.order O imgs) ≤ F₂ := by
    rw [← hPO, ← hF₂]; exact hordE₂
  have hhi₂' : F₂ ≤ F + m + OrderW.alloc C m imgs.length := by rw [← hF₂]; exact hhi₂
  have hordlo₂' : F + m ≤ PO := by rw [← hPO]; exact hordlo₂
  have hlo₂' : F + m ≤ F₂ := by
    have h' : PO ≤ blockEnd w PO (PermGroup.order O imgs) := by unfold blockEnd; omega
    omega
  have k₂ : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₂.regs i = x₂.regs i :=
    fun i hi => hout₂ i fun j => gbank_ne _ j i hi
  have m₂ : ∀ c < F + m, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have y₂I : y₂.regs pImg = PI := by rw [k₂ pImg (by simp)]; subst hx₂; wram_simp [y₁I]
  have y₂m : y₂.regs mdeg = m := by rw [k₂ mdeg (by simp)]; subst hx₂; wram_simp [y₁m]
  have y₂P : y₂.regs pPts = F := by rw [k₂ pPts (by simp)]; subst hx₂; wram_simp [y₁P]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hx₂; wram_simp [y₁beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hx₂; wram_simp [y₁half]
  have himgs₂ : PermListAt w y₂.mem PI imgs F₂ :=
    (himgs₁.mono_mem m₂).mono (by omega)
  have hpts₂ : WordsAt y₂.mem F ((List.finRange m).map Fin.val) F₂ :=
    (hpts₁.mono_mem m₂).mono (by omega)
  have fV₁ : Fits w (F₂ + ValsW.alloc C m imgs.length m (eltProgs O imgs).length
      (List.finRange m).length) := hfit.of_le (by rw [hlen]; omega)
  wram_exec [hPO, hF₂, y₂I, y₂m, y₂P, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (ValsW.exec C hw (x₃.comap (gbank (leV C CQ))) (m := m) (n := m)
      (M := (eltProgs O imgs).length) (f := F₂) (P := F) (Sc := imgs) (T := imgs)
      (pts' := List.finRange m)
      (by show x₃.regs vFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs vMm = m; subst hx₃; wram_simp)
      (by show x₃.regs vNn = m; subst hx₃; wram_simp)
      (by show x₃.regs vBeta = radix w; subst hx₃; wram_simp)
      (by show x₃.regs vHalf = w / 2; subst hx₃; wram_simp)
      (by show PermListAt w x₃.mem (x₃.regs vSc) imgs F₂
          rw [em₃, show x₃.regs vSc = PI by subst hx₃; wram_simp]; exact himgs₂)
      (by show PermListAt w x₃.mem (x₃.regs vT) imgs F₂
          rw [em₃, show x₃.regs vT = PI by subst hx₃; wram_simp]; exact himgs₂)
      (by show x₃.regs vPts = F; subst hx₃; wram_simp)
      (by show x₃.regs vNp = (List.finRange m).length; rw [hlen]; subst hx₃; wram_simp)
      (by show WordsAt x₃.mem F _ F₂; rw [em₃]; exact hpts₂) hMI fV₁)
    renamed (gbank_injective _) with y₃ ⟨⟨hvI₃, hlo₃, hhi₃, hmem₃, -⟩, hout₃⟩
  obtain ⟨PVI, hPVI⟩ : ∃ v, y₃.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs vFr = v := ⟨_, rfl⟩
  have hvI₃' : PermListAt w y₃.mem PVI (valsFrom O imgs imgs [] (List.finRange m)) F₃ := by
    rw [← hPVI, ← hF₃]; exact hvI₃
  have hhi₃' : F₃ ≤ F₂ + ValsW.alloc C m imgs.length m (eltProgs O imgs).length m := by
    rw [hlen] at hhi₃; rw [← hF₃]; exact hhi₃
  have hlo₃'' : F₂ ≤ PVI := by rw [← hPVI]; exact hlo₃
  have hlo₃' : F₂ ≤ F₃ := by have := hvI₃'.1; omega
  have k₃ : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₃.regs i = x₃.regs i :=
    fun i hi => hout₃ i fun j => gbank_ne _ j i hi
  have m₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have y₃I : y₃.regs pImg = PI := by rw [k₃ pImg (by simp)]; subst hx₃; wram_simp [y₂I]
  have y₃G : y₃.regs pGs = PG := by
    rw [k₃ pGs (by simp)]; subst hx₃; wram_simp; rw [k₂ pGs (by simp)]; subst hx₂; wram_simp
    rw [r₁ pGs (by simp) (by simp)]; subst hy₀; wram_simp [hPG]
  have y₃n : y₃.regs nn = N := by
    rw [k₃ nn (by simp)]; subst hx₃; wram_simp; rw [k₂ nn (by simp)]; subst hx₂; wram_simp
    rw [r₁ nn (by simp) (by simp)]; subst hy₀; wram_simp [hnn]
  have y₃m : y₃.regs mdeg = m := by rw [k₃ mdeg (by simp)]; subst hx₃; wram_simp [y₂m]
  have y₃P : y₃.regs pPts = F := by rw [k₃ pPts (by simp)]; subst hx₃; wram_simp [y₂P]
  have y₃beta : y₃.regs beta = radix w := by rw [k₃ beta (by simp)]; subst hx₃; wram_simp [y₂beta]
  have y₃half : y₃.regs half = w / 2 := by rw [k₃ half (by simp)]; subst hx₃; wram_simp [y₂half]
  have himgs₃ : PermListAt w y₃.mem PI imgs F₃ :=
    (himgs₂.mono_mem m₃).mono (by omega)
  have hgs₂ : PermListAt w y₂.mem PG gs F :=
    hgs.mono_mem fun c hc => by rw [m₂ c (by omega), m₁ c hc]
  have hgs₃ : PermListAt w y₃.mem PG gs F₃ :=
    ((hgs₂.mono_mem fun c hc => m₃ c (by omega)).mono (by omega))
  have hpts₃ : WordsAt y₃.mem F ((List.finRange m).map Fin.val) F₃ :=
    (hpts₂.mono_mem m₃).mono (by omega)
  have fV₂ : Fits w (F₃ + ValsW.alloc C m imgs.length N (eltProgs O imgs).length
      (List.finRange m).length) := hfit.of_le (by rw [hlen]; omega)
  wram_exec [hPVI, hF₃, y₃I, y₃G, y₃n, y₃m, y₃P, y₃beta, y₃half]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (ValsW.exec C hw (x₄.comap (gbank (leV C CQ))) (m := m) (n := N)
      (M := (eltProgs O imgs).length) (f := F₃) (P := F) (Sc := imgs) (T := gs)
      (pts' := List.finRange m)
      (by show x₄.regs vFr = F₃; subst hx₄; wram_simp)
      (by show x₄.regs vMm = m; subst hx₄; wram_simp)
      (by show x₄.regs vNn = N; subst hx₄; wram_simp)
      (by show x₄.regs vBeta = radix w; subst hx₄; wram_simp)
      (by show x₄.regs vHalf = w / 2; subst hx₄; wram_simp)
      (by show PermListAt w x₄.mem (x₄.regs vSc) imgs F₃
          rw [em₄, show x₄.regs vSc = PI by subst hx₄; wram_simp]; exact himgs₃)
      (by show PermListAt w x₄.mem (x₄.regs vT) gs F₃
          rw [em₄, show x₄.regs vT = PG by subst hx₄; wram_simp]; exact hgs₃)
      (by show x₄.regs vPts = F; subst hx₄; wram_simp)
      (by show x₄.regs vNp = (List.finRange m).length; rw [hlen]; subst hx₄; wram_simp)
      (by show WordsAt x₄.mem F _ F₃; rw [em₄]; exact hpts₃) hMG fV₂)
    renamed (gbank_injective _) with y₄ ⟨⟨hvG₄, hlo₄, hhi₄, hmem₄, -⟩, hout₄⟩
  obtain ⟨PVG, hPVG⟩ : ∃ v, y₄.regs vRes = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs vFr = v := ⟨_, rfl⟩
  have hvG₄' : PermListAt w y₄.mem PVG (valsFrom O imgs gs [] (List.finRange m)) F₄ := by
    rw [← hPVG, ← hF₄]; exact hvG₄
  have hhi₄' : F₄ ≤ F₃ + ValsW.alloc C m imgs.length N (eltProgs O imgs).length m := by
    rw [hlen] at hhi₄; rw [← hF₄]; exact hhi₄
  have hlo₄'' : F₃ ≤ PVG := by rw [← hPVG]; exact hlo₄
  have hlo₄' : F₃ ≤ F₄ := by have := hvG₄'.1; omega
  have k₄ : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₄.regs i = x₄.regs i :=
    fun i hi => hout₄ i fun j => gbank_ne _ j i hi
  have m₄ : ∀ c < F₃, y₄.mem c = y₃.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
  have eT1 : ValsW.time C m imgs.length m (eltProgs O imgs).length (List.finRange m).length =
      ValsW.time C m imgs.length m (eltProgs O imgs).length m := by rw [hlen]
  have eT2 : ValsW.time C m imgs.length N (eltProgs O imgs).length (List.finRange m).length =
      ValsW.time C m imgs.length N (eltProgs O imgs).length m := by rw [hlen]
  wram_exec [hPVG, hF₄]
  refine ⟨by unfold bTime; omega, ⟨fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c hc => ?_⟩⟩
  · wram_simp
    rw [k₄ i hi]
    subst hx₄
    have n₁ : i ≠ vSc := Fin.ne_of_val_ne (by show i.val ≠ 32; omega)
    have n₂ : i ≠ vT := Fin.ne_of_val_ne (by show i.val ≠ 33; omega)
    have n₃ : i ≠ vMm := Fin.ne_of_val_ne (by show i.val ≠ 34; omega)
    have n₄ : i ≠ vNn := Fin.ne_of_val_ne (by show i.val ≠ 35; omega)
    have n₅ : i ≠ vPts := Fin.ne_of_val_ne (by show i.val ≠ 36; omega)
    have n₆ : i ≠ vNp := Fin.ne_of_val_ne (by show i.val ≠ 37; omega)
    have n₇ : i ≠ vBeta := Fin.ne_of_val_ne (by show i.val ≠ 38; omega)
    have n₈ : i ≠ vHalf := Fin.ne_of_val_ne (by show i.val ≠ 39; omega)
    have n₉ : i ≠ vFr := Fin.ne_of_val_ne (by show i.val ≠ 40; omega)
    have n₁₀ : i ≠ oS := Fin.ne_of_val_ne (by show i.val ≠ 32; omega)
    have n₁₁ : i ≠ oNn := Fin.ne_of_val_ne (by show i.val ≠ 33; omega)
    have n₁₂ : i ≠ oBeta := Fin.ne_of_val_ne (by show i.val ≠ 34; omega)
    have n₁₃ : i ≠ oHalf := Fin.ne_of_val_ne (by show i.val ≠ 35; omega)
    have n₁₄ : i ≠ oFr := Fin.ne_of_val_ne (by show i.val ≠ 36; omega)
    wram_simp
    rw [k₃ i hi]
    subst hx₃
    wram_simp
    rw [k₂ i hi]
    subst hx₂
    wram_simp
    rw [r₁ i h₂ h₃]
    subst hy₀
    wram_simp
  · wram_simp
    rw [k₄ pOrd (by simp)]; subst hx₄; wram_simp; rw [k₃ pOrd (by simp)]; subst hx₃; wram_simp
    exact (hord₂'.of_eqOn fun c _ hc => by
      rw [m₄ c (by omega), m₃ c (by omega)])
  · wram_simp
    rw [k₄ pOrd (by simp)]; subst hx₄; wram_simp; rw [k₃ pOrd (by simp)]; subst hx₃; wram_simp
    omega
  · wram_simp
    rw [k₄ pVI (by simp)]; subst hx₄; wram_simp
    exact (hvI₃'.mono_mem m₄).mono (by omega)
  · wram_simp
    exact hvG₄'
  · wram_simp
    omega
  · wram_simp
    rw [hal]
    omega
  · wram_simp
    rw [m₄ c (by omega), m₃ c (by omega), m₂ c (by omega), m₁ c hc]

/-- `PairSearchW` in its bank. -/
def searchCode (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := (PairSearchW.program C).rename (gbank (leS C CQ))

/-- `PermOne` in its bank. -/
def oneCode (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := PermOne.program.rename (gbank (le12 C CQ))

/-- The pair search (`PairSearchW`), then the pair: the values on `gT ++ gR` with the indices
`t / M`, `t % M` of the index `t` found, or twice the identity (`PermOne`). -/
def phaseC (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := ram[
  sPv ← pVI; sPord ← pOrd; sMm ← mdeg; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪searchCode C CQ⟫; found ← sFound; tsel ← sTsel;
  if found = one then [ nM ← *pVI; a ← tsel / nM; a ← pVG + a; a ← a + one; resA ← *a;
    t ← tsel % nM; t ← pVG + t; t ← t + one; resB ← *t ]
  else [ pN ← nn; pFr ← frontier; ⟪oneCode C CQ⟫; resA ← pRes; resB ← pRes; frontier ← pFr ] ]

/-- The instruction bound of the third phase, for degree `m` of the images, `M` elements and
degree `N`. -/
def cTime (C : MembershipCode O) (m M N : ℕ) : ℕ := PairSearchW.time C m M + PermOne.time N + 30

/-- The cells used by the third phase. -/
def cAlloc (C : MembershipCode O) (m M N : ℕ) : ℕ := PairSearchW.alloc C m M + PermOne.alloc N

/-- **The state after the third phase** from `z` (frontier `F`). -/
structure CPost (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (w : ℕ)
    (z : Data (32 + bG C CQ)) {m N : ℕ} (vI : List (Equiv.Perm (Fin m)))
    (vG : List (Equiv.Perm (Fin N))) (ordI F : ℕ) (y : Data (32 + bG C CQ)) : Prop where
  resA_eq : PermAt w y.mem (y.regs resA) (pairOf O vI vG ordI).1 (y.regs frontier)
  resB_eq : PermAt w y.mem (y.regs resB) (pairOf O vI vG ordI).2 (y.regs frontier)
  keep : ∀ i : Fin (32 + bG C CQ), i.val < 5 → y.regs i = z.regs i
  lo : F ≤ y.regs frontier
  hi : y.regs frontier ≤ F + cAlloc C m vI.length N
  mem_lt : ∀ c < F, y.mem c = z.mem c

set_option maxHeartbeats 16000000 in
/-- **The third phase.** -/
theorem phaseC_exec (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {w : ℕ} (hw : 2 ≤ w)
    (z : Data (32 + bG C CQ)) {m N F PVI PVG PO ordI : ℕ} {vI : List (Equiv.Perm (Fin m))}
    {vG : List (Equiv.Perm (Fin N))}
    (hF : z.regs frontier = F) (hbeta : z.regs beta = radix w) (hhalf : z.regs half = w / 2)
    (hnn : z.regs nn = N) (hmdeg : z.regs mdeg = m) (hone : z.regs one = 1)
    (hpVI : z.regs pVI = PVI) (hpVG : z.regs pVG = PVG) (hpOrd : z.regs pOrd = PO)
    (hvI : PermListAt w z.mem PVI vI F) (hvG : PermListAt w z.mem PVG vG F)
    (hlenG : vG.length = vI.length)
    (hord : Holds w z.mem PO ordI) (hordE : blockEnd w PO ordI ≤ F)
    (hdl : digitLen w ordI ≤ m * m + 1)
    (hfit : Fits w (F + cAlloc C m vI.length N)) :
    ∃ y, ExecWithin w (phaseC C CQ) z y (cTime C m vI.length N) ∧
      CPost C CQ w z vI vG ordI F y := by
  have hal : cAlloc C m vI.length N = PairSearchW.alloc C m vI.length + PermOne.alloc N := rfl
  have hPOA : PermOne.alloc N = N + 1 := rfl
  have hvf := hvI.1
  have hgf := hvG.1
  have hvlen := hvI.2.1
  unfold phaseC
  wram_exec [hpVI, hpOrd, hmdeg, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = z.mem := by subst hx₁; rfl
  wram_call (PairSearchW.exec C hw (x₁.comap (gbank (leS C CQ))) (m := m) (f := F) (PV := PVI)
      (PO := PO) (ordI := ordI) (vI := vI)
      (by show x₁.regs sFr = F; subst hx₁; wram_simp)
      (by show x₁.regs sPv = PVI; subst hx₁; wram_simp)
      (by show x₁.regs sPord = PO; subst hx₁; wram_simp)
      (by show x₁.regs sMm = m; subst hx₁; wram_simp)
      (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem PVI vI F; rw [em₁]; exact hvI)
      (by show Holds w x₁.mem PO ordI; rw [em₁]; exact hord) hordE hdl
      (hfit.of_le (by omega)))
    renamed (gbank_injective _) with y₁ ⟨⟨hfound₁, htsel₁, hfr₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hfound₁' : y₁.regs sFound = (if (pairIdx? O vI ordI).isSome then 1 else 0) := hfound₁
  have htsel₁' : ∀ s, pairIdx? O vI ordI = some s → y₁.regs sTsel = s := htsel₁
  have hfr₁' : y₁.regs sFr = F := hfr₁
  have k₁ : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₁.regs i = x₁.regs i :=
    fun i hi => hout₁ i fun j => gbank_ne _ j i hi
  have m₁ : ∀ c < F, y₁.mem c = z.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have back : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₁.regs i = z.regs i := by
    intro i hi
    rw [k₁ i hi]
    subst hx₁
    have n₁ : i ≠ sPv := Fin.ne_of_val_ne (by show i.val ≠ 32; omega)
    have n₂ : i ≠ sPord := Fin.ne_of_val_ne (by show i.val ≠ 33; omega)
    have n₃ : i ≠ sMm := Fin.ne_of_val_ne (by show i.val ≠ 34; omega)
    have n₄ : i ≠ sBeta := Fin.ne_of_val_ne (by show i.val ≠ 35; omega)
    have n₅ : i ≠ sHalf := Fin.ne_of_val_ne (by show i.val ≠ 36; omega)
    have n₆ : i ≠ sFr := Fin.ne_of_val_ne (by show i.val ≠ 37; omega)
    wram_simp
  have y₁one : y₁.regs one = 1 := by rw [back one (by simp), hone]
  have y₁F : y₁.regs frontier = F := by rw [back frontier (by simp), hF]
  have y₁VI : y₁.regs pVI = PVI := by rw [back pVI (by simp), hpVI]
  have y₁VG : y₁.regs pVG = PVG := by rw [back pVG (by simp), hpVG]
  have y₁nn : y₁.regs nn = N := by rw [back nn (by simp), hnn]
  have hSA : PairSearchW.alloc C m vI.length = 3 + OrderW.alloc C m 2 + vI.length * vI.length :=
    rfl
  cases hcase : pairIdx? O vI ordI with
  | some t₀ =>
    have hf1 : y₁.regs sFound = 1 := by rw [hfound₁', hcase]; rfl
    have ht₀ : y₁.regs sTsel = t₀ := htsel₁' t₀ hcase
    have hmem := List.mem_of_find?_eq_some hcase
    rw [List.mem_range] at hmem
    have hM : 0 < vI.length := by
      rcases Nat.eq_zero_or_pos vI.length with h | h
      · rw [h] at hmem; omega
      · exact h
    have hi : t₀ / vI.length < vI.length := by rw [Nat.div_lt_iff_lt_mul hM]; exact hmem
    have hj : t₀ % vI.length < vI.length := Nat.mod_lt _ hM
    have hmVI : y₁.mem PVI = vI.length := by rw [m₁ PVI (by omega), hvlen]
    have hnz : vI.length ≠ 0 := by omega
    have fa1 : Fits w (t₀ / vI.length) := hfit.of_le (by omega)
    have fa2 : Fits w (PVG + t₀ / vI.length) := hfit.of_le (by omega)
    have fa3 : Fits w (PVG + t₀ / vI.length + 1) := hfit.of_le (by omega)
    have fb1 : Fits w (t₀ % vI.length) := hfit.of_le (by omega)
    have fb2 : Fits w (PVG + t₀ % vI.length) := hfit.of_le (by omega)
    have fb3 : Fits w (PVG + t₀ % vI.length + 1) := hfit.of_le (by omega)
    have e1 : PVG + t₀ / vI.length + 1 = PVG + 1 + t₀ / vI.length := by omega
    have e2 : PVG + t₀ % vI.length + 1 = PVG + 1 + t₀ % vI.length := by omega
    wram_exec [hf1, y₁one, ht₀, y₁VI, hmVI, y₁VG, e1, e2]
    have hi' : t₀ / vI.length < vG.length := by rw [hlenG]; exact hi
    have hj' : t₀ % vI.length < vG.length := by rw [hlenG]; exact hj
    have hPi := hvG.2.2 _ hi'
    have hPj := hvG.2.2 _ hj'
    have hpo : pairOf O vI vG ordI = (vG.getD (t₀ / vI.length) 1, vG.getD (t₀ % vI.length) 1) := by
      unfold pairOf; rw [hcase]
    refine ⟨by unfold cTime PairSearchW.time; omega, ⟨?_, ?_, fun i hi => ?_, by wram_simp; omega,
      by wram_simp; omega, fun c hc => ?_⟩⟩
    · wram_simp
      rw [hpo, List.getD_eq_getElem _ _ hi', y₁F, m₁ _ (by omega)]
      exact hPi.mono_mem m₁
    · wram_simp
      rw [hpo, List.getD_eq_getElem _ _ hj', y₁F, m₁ _ (by omega)]
      exact hPj.mono_mem m₁
    · have n₁ : i ≠ resA := Fin.ne_of_val_ne (by show i.val ≠ 6; omega)
      have n₂ : i ≠ resB := Fin.ne_of_val_ne (by show i.val ≠ 7; omega)
      have n₃ : i ≠ found := Fin.ne_of_val_ne (by show i.val ≠ 16; omega)
      have n₄ : i ≠ tsel := Fin.ne_of_val_ne (by show i.val ≠ 17; omega)
      have n₅ : i ≠ nM := Fin.ne_of_val_ne (by show i.val ≠ 18; omega)
      have n₆ : i ≠ t := Fin.ne_of_val_ne (by show i.val ≠ 19; omega)
      have n₇ : i ≠ a := Fin.ne_of_val_ne (by show i.val ≠ 20; omega)
      wram_simp
      exact back i (by omega)
    · wram_simp
      exact m₁ c hc
  | none =>
    obtain ⟨v, hv, hv1⟩ : ∃ v, y₁.regs sFound = v ∧ v ≠ 1 := ⟨_, rfl, by rw [hfound₁', hcase]; simp⟩
    have hfO : Fits w (F + PermOne.alloc N) := hfit.of_le (by omega)
    wram_exec [hv, y₁one, y₁nn, y₁F]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    wram_call (PermOne.exec (x₂.comap (gbank (le12 C CQ))) (N := N) (f := F)
        (by show x₂.regs pFr = F; subst hx₂; wram_simp)
        (by show x₂.regs pN = N; subst hx₂; wram_simp) hfO)
      renamed (gbank_injective _) with y₂ ⟨⟨hres₂, hI₂, hhi₂, hmem₂, -⟩, hout₂⟩
    have hres₂' : y₂.regs pRes = F := hres₂
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs pFr = v := ⟨_, rfl⟩
    have hI₂' : PermAt w y₂.mem F (1 : Equiv.Perm (Fin N)) F₂ := by rw [← hF₂]; exact hI₂
    have hhi₂' : F₂ ≤ F + PermOne.alloc N := by rw [← hF₂]; exact hhi₂
    have k₂ : ∀ i : Fin (32 + bG C CQ), i.val < 32 → y₂.regs i = x₂.regs i :=
      fun i hi => hout₂ i fun j => gbank_ne _ j i hi
    have m₂ : ∀ c < F, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
    have hpo : pairOf O vI vG ordI = (1, 1) := by unfold pairOf; rw [hcase]
    have hlo₂ := hI₂'.1
    wram_exec [hres₂', hF₂]
    refine ⟨by unfold cTime; omega, ⟨?_, ?_, fun i hi => ?_, by wram_simp; omega,
      by wram_simp; omega, fun c hc => ?_⟩⟩
    · wram_simp
      rw [hpo]
      exact hI₂'
    · wram_simp
      rw [hpo]
      exact hI₂'
    · have n₁ : i ≠ resA := Fin.ne_of_val_ne (by show i.val ≠ 6; omega)
      have n₂ : i ≠ resB := Fin.ne_of_val_ne (by show i.val ≠ 7; omega)
      have n₃ : i ≠ frontier := Fin.ne_of_val_ne (by show i.val ≠ 5; omega)
      wram_simp
      rw [k₂ i (by omega)]
      subst hx₂
      have n₄ : i ≠ pN := Fin.ne_of_val_ne (by show i.val ≠ 36; omega)
      have n₅ : i ≠ pFr := Fin.ne_of_val_ne (by show i.val ≠ 34; omega)
      have n₆ : i ≠ found := Fin.ne_of_val_ne (by show i.val ≠ 16; omega)
      have n₇ : i ≠ tsel := Fin.ne_of_val_ne (by show i.val ≠ 17; omega)
      wram_simp
      exact back i (by omega)
    · wram_simp
      rw [m₂ c hc, m₁ c hc]

/-- The bound of the [LST26] contract, for degree `N` and `sT`, `sR` generators. -/
def qBound (CQ : SimpleQuotientRepCode OL) (N sT sR : ℕ) : ℕ :=
  citedPolyBound CQ.c (N + (sT + sR + sR))

/-- The bound at the call. -/
theorem callBound_eq (CQ : SimpleQuotientRepCode OL) {N : ℕ} (gT gR : List (Equiv.Perm (Fin N))) :
    callBound CQ gT gR = qBound CQ N gT.length gR.length := by
  simp [callBound, qBound, permListsSize, Nat.add_assoc]

/-- **The generating pair of one factor** (refines `genPair O OL gR gT`). -/
def program (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (32 + bG C CQ) := ram[ ⟪phaseA C CQ⟫; ⟪phaseB C CQ⟫; ⟪phaseC C CQ⟫ ]

/-- **The instruction bound**, for degree `N`, `sT` generators of the factor, `sR` generators of
`R`, the degree `m` and the number `s` of the [LST26] images, and `M` elements of the image
group (`M = |eltProgs O imgs| = |⟨imgs⟩|`; at most `M²` candidate pairs). -/
def time (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (N sT sR m s M : ℕ) : ℕ :=
  PermListAppendW.time sT sR + qBound CQ N sT sR + 20 + bTime C m s N M + cTime C m M N

/-- **The cells used.** -/
def alloc (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (N sT sR m s M : ℕ) : ℕ :=
  (1 + sT + sR) + qBound CQ N sT sR + bAlloc C m s N M + cAlloc C m M N

set_option maxHeartbeats 16000000 in
/-- **The generating pair of one factor on the word RAM** (refines `genPair O OL gR gT` exactly,
through `GenPairF.genPair_eq`). For `w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, the generators
`gT` of the factor and `gR` of `R` at `pT`, `pR` (`PermListAt`) below the frontier `f`, `N` in `nn`,
and `f + alloc …` fitting a word, the program writes `gT ++ gR` (`PermListAppendW`), calls [LST26]
(`SimpleQuotientRepCode`) on `(gT ++ gR, gR)`, computes the order of the image group (`OrderW`) and
the values of its elements on the images and on `gT ++ gR` (`ValsW`), searches the first pair of
values generating the image group (`PairSearchW`, at most `M²` order tests for `M` elements), and
leaves in `resA`, `resB` the addresses of the two permutations of `genPair O OL gR gT`
(`PermAt`), within `time …` instructions. Nothing is written below the frontier after the
[LST26] call (the hazard of `docs/BIGNUM_BRIEF.md` does not arise); the membership code is used
only through its flag. Memory below `f` and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + bG C CQ)) {N f : ℕ} {gT gR : List (Equiv.Perm (Fin N))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hT : PermListAt w x.mem (x.regs pT) gT f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + alloc C CQ N gT.length gR.length (OL.run (gT ++ gR) gR).1
      (OL.run (gT ++ gR) gR).2.length (eltProgs O (OL.run (gT ++ gR) gR).2).length)) :
    ∃ y, ExecWithin w (program C CQ) x y (time C CQ N gT.length gR.length
        (OL.run (gT ++ gR) gR).1 (OL.run (gT ++ gR) gR).2.length
        (eltProgs O (OL.run (gT ++ gR) gR).2).length) ∧
      PermAt w y.mem (y.regs resA) (genPair O OL gR gT).1 (y.regs frontier) ∧
      PermAt w y.mem (y.regs resB) (genPair O OL gR gT).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C CQ N gT.length gR.length (OL.run (gT ++ gR) gR).1
        (OL.run (gT ++ gR) gR).2.length (eltProgs O (OL.run (gT ++ gR) gR).2).length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + bG C CQ), i.val < 5 → y.regs i = x.regs i := by
  have hcb := callBound_eq CQ gT gR
  have hal : alloc C CQ N gT.length gR.length (OL.run (gT ++ gR) gR).1
      (OL.run (gT ++ gR) gR).2.length (eltProgs O (OL.run (gT ++ gR) gR).2).length =
      (1 + gT.length + gR.length) + qBound CQ N gT.length gR.length +
        bAlloc C (OL.run (gT ++ gR) gR).1 (OL.run (gT ++ gR) gR).2.length N
          (eltProgs O (OL.run (gT ++ gR) gR).2).length +
        cAlloc C (OL.run (gT ++ gR) gR).1 (eltProgs O (OL.run (gT ++ gR) gR).2).length N := rfl
  obtain ⟨yA, hyA, hA⟩ := phaseA_exec C CQ hw x hf hbeta hhalf hT hR
    (hfit.of_le (by rw [hcb]; omega))
  obtain ⟨FA, hFA⟩ : ∃ v, yA.regs frontier = v := ⟨_, rfl⟩
  have hAlo := hA.lo
  have hAhi := hA.hi
  rw [hFA, hcb] at hAhi
  rw [hFA] at hAlo
  have hgsA := hA.gs
  have himA := hA.imgs
  rw [hFA] at hgsA himA
  have yAbeta : yA.regs beta = radix w := by rw [hA.keep beta (by simp), hbeta]
  have yAhalf : yA.regs half = w / 2 := by rw [hA.keep half (by simp), hhalf]
  have yAnn : yA.regs nn = N := by rw [hA.keep nn (by simp), hnn]
  obtain ⟨yB, hyB, hB⟩ := phaseB_exec C CQ hw yA (m := (OL.run (gT ++ gR) gR).1)
    (N := N) (F := FA) (imgs := (OL.run (gT ++ gR) gR).2) (gs := gT ++ gR) hFA yAbeta yAhalf
    yAnn hA.mdeg_eq hA.one_eq himA hgsA (hfit.of_le (by omega))
  obtain ⟨FB, hFB⟩ : ∃ v, yB.regs frontier = v := ⟨_, rfl⟩
  have hBlo := hB.lo
  have hBhi := hB.hi
  rw [hFB] at hBlo hBhi
  have kB := hB.keep
  have yBbeta : yB.regs beta = radix w := by
    rw [kB beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), yAbeta]
  have yBhalf : yB.regs half = w / 2 := by
    rw [kB half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), yAhalf]
  have yBnn : yB.regs nn = N := by
    rw [kB nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), yAnn]
  have yBm : yB.regs mdeg = (OL.run (gT ++ gR) gR).1 := by
    rw [kB mdeg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hA.mdeg_eq]
  have yBone : yB.regs one = 1 := by
    rw [kB one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hA.one_eq]
  have hvI := hB.vI
  have hvG := hB.vG
  have hord := hB.ord
  have hordE := hB.ord_end
  rw [hFB] at hvI hvG hordE
  have hlenI : (valsFrom O (OL.run (gT ++ gR) gR).2 (OL.run (gT ++ gR) gR).2 []
      (List.finRange (OL.run (gT ++ gR) gR).1)).length =
      (eltProgs O (OL.run (gT ++ gR) gR).2).length := by rw [length_valsFrom]; rfl
  have hlenG : (valsFrom O (OL.run (gT ++ gR) gR).2 (gT ++ gR) []
      (List.finRange (OL.run (gT ++ gR) gR).1)).length =
      (valsFrom O (OL.run (gT ++ gR) gR).2 (OL.run (gT ++ gR) gR).2 []
        (List.finRange (OL.run (gT ++ gR) gR).1)).length := by
    rw [length_valsFrom, length_valsFrom]
  obtain ⟨yC, hyC, hC⟩ := phaseC_exec C CQ hw yB (F := FB) hFB yBbeta yBhalf yBnn yBm yBone
    rfl rfl rfl hvI hvG hlenG hord hordE (WordRAM.digitLen_permOrder_le hw O _)
    (by rw [hlenI]; exact hfit.of_le (by omega))
  unfold program
  wram_exec
  refine WP.of_execWithin hyA ?_
  refine WP.seq (WP.of_execWithin hyB ?_)
  refine WP.of_execWithin hyC ?_
  have hgp := genPair_eq O OL gR gT
  have hcT : cTime C (OL.run (gT ++ gR) gR).1 (valsFrom O (OL.run (gT ++ gR) gR).2
      (OL.run (gT ++ gR) gR).2 [] (List.finRange (OL.run (gT ++ gR) gR).1)).length N =
      cTime C (OL.run (gT ++ gR) gR).1 (eltProgs O (OL.run (gT ++ gR) gR).2).length N := by
    rw [hlenI]
  have hChi := hC.hi
  rw [hlenI] at hChi
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, fun c hc => ?_, fun i hi => ?_⟩
  · rw [hgp]; exact hC.resA_eq
  · rw [hgp]; exact hC.resB_eq
  · have := hC.lo; omega
  · rw [hal]; omega
  · rw [hC.mem_lt c (by omega), hB.mem_lt c (by omega), hA.mem_lt c hc]
  · rw [hC.keep i hi, kB i (by omega) (Fin.ne_of_val_ne (by show i.val ≠ 12; omega))
      (Fin.ne_of_val_ne (by show i.val ≠ 22; omega)) (Fin.ne_of_val_ne (by show i.val ≠ 19; omega))
      (Fin.ne_of_val_ne (by show i.val ≠ 5; omega)) (Fin.ne_of_val_ne (by show i.val ≠ 13; omega))
      (Fin.ne_of_val_ne (by show i.val ≠ 14; omega)) (Fin.ne_of_val_ne (by show i.val ≠ 15; omega)),
      hA.keep i hi]

/-- **The generating pair of one factor on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {r' w : ℕ}
    (g : Fin (32 + bG C CQ) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ}
    {gT gR : List (Equiv.Perm (Fin N))}
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2)
    (hT : PermListAt w x.mem (x.regs (g pT)) gT f) (hR : PermListAt w x.mem (x.regs (g pR)) gR f)
    (hfit : Fits w (f + alloc C CQ N gT.length gR.length (OL.run (gT ++ gR) gR).1
      (OL.run (gT ++ gR) gR).2.length (eltProgs O (OL.run (gT ++ gR) gR).2).length)) :
    ∃ y, ExecWithin w ((program C CQ).rename g) x y (time C CQ N gT.length gR.length
        (OL.run (gT ++ gR) gR).1 (OL.run (gT ++ gR) gR).2.length
        (eltProgs O (OL.run (gT ++ gR) gR).2).length) ∧
      PermAt w y.mem (y.regs (g resA)) (genPair O OL gR gT).1 (y.regs (g frontier)) ∧
      PermAt w y.mem (y.regs (g resB)) (genPair O OL gR gT).2 (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc C CQ N gT.length gR.length (OL.run (gT ++ gR) gR).1
        (OL.run (gT ++ gR) gR).2.length (eltProgs O (OL.run (gT ++ gR) gR).2).length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (32 + bG C CQ), i.val < 5 → y.regs (g i) = x.regs (g i)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C CQ hw (x.comap g) hf hnn hbeta hhalf hT hR hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end GenPairW

/-! ### `AssignW`: the assignment `IB.map (genPair O OL gR)` -/

namespace AssignW

open GenPairF

variable {O : MembershipOracle} {OL : SimpleQuotientRepOracle}

/-- The bank: register `j` of `GenPairW` is register `24 + j`. -/
def abank (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (j : Fin ((32 + GenPairW.bG C CQ))) :
    Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨24 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem abank_injective (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    (abank C CQ).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers. -/
theorem abank_ne (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (j : Fin ((32 + GenPairW.bG C CQ)))
    (i : Fin (24 + (32 + GenPairW.bG C CQ))) (hi : i.val < 24) : abank C CQ j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [abank] at this
  omega

section Regs

variable {C : MembershipCode O} {CQ : SimpleQuotientRepCode OL}

/-- Input: the factors `IB` (`PermListListAt`; preserved). -/
abbrev pIB : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨0, by omega⟩
/-- Input: the generators `gR` of `R` (`PermListAt`; preserved). -/
abbrev pR : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨5, by omega⟩
/-- Output: the assignment (`PairListAt`). -/
abbrev res : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨6, by omega⟩
/-- The number of factors. -/
abbrev nb : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨7, by omega⟩
/-- The end of the reserved cells. -/
abbrev lim : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨8, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨9, by omega⟩
/-- Scratch. -/
abbrev t : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨10, by omega⟩
/-- Scratch. -/
abbrev a : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨12, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨13, by omega⟩
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨14, by omega⟩
/-- Bank register `GenPairW.pT`. -/
abbrev gPT : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨24, by omega⟩
/-- Bank register `GenPairW.pR`. -/
abbrev gPR : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨25, by omega⟩
/-- Bank register `GenPairW.nn`. -/
abbrev gNn : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨26, by omega⟩
/-- Bank register `GenPairW.beta`. -/
abbrev gBeta : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨27, by omega⟩
/-- Bank register `GenPairW.half`. -/
abbrev gHalf : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨28, by omega⟩
/-- Bank register `GenPairW.frontier`. -/
abbrev gFr : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨29, by omega⟩
/-- Bank register `GenPairW.resA`. -/
abbrev gResA : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨30, by omega⟩
/-- Bank register `GenPairW.resB`. -/
abbrev gResB : Fin (24 + (32 + GenPairW.bG C CQ)) := ⟨31, by omega⟩

end Regs

/-- Fill the cell `fl` with the sentinel. -/
def fillBody {C : MembershipCode O} {CQ : SimpleQuotientRepCode OL} :
    Code .standard (24 + (32 + GenPairW.bG C CQ)) := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop {C : MembershipCode O} {CQ : SimpleQuotientRepCode OL} :
    Code .standard (24 + (32 + GenPairW.bG C CQ)) := .loop (.lt fl lim) fillBody

/-- The sentinel, the length cell of the output and its pointer cells filled with the sentinel
(reserved before the cited calls of the factors). -/
def setup {C : MembershipCode O} {CQ : SimpleQuotientRepCode OL} :
    Code .standard (24 + (32 + GenPairW.bG C CQ)) := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one; nb ← *pIB; res ← frontier; *res ← nb; t ← nb + nb; lim ← res + one;
  lim ← lim + t; fl ← res + one; ⟪fillLoop⟫; frontier ← lim; kk ← #0 ]

/-- `GenPairW` in its bank. -/
def gpCode (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (24 + (32 + GenPairW.bG C CQ)) := (GenPairW.program C CQ).rename (abank C CQ)

/-- One factor: its generating pair (`GenPairW`), whose two addresses are stored in the cells of
the factor (which hold the sentinel). -/
def body (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (24 + (32 + GenPairW.bG C CQ)) := ram[
  t ← pIB + one; t ← t + kk; t ← *t;
  gPT ← t; gPR ← pR; gNn ← nn; gBeta ← beta; gHalf ← half; gFr ← frontier; ⟪gpCode C CQ⟫;
  frontier ← gFr; a ← kk + kk; a ← res + a; a ← a + one; *a ← gResA; a ← a + one; *a ← gResB;
  kk ← kk + one ]

/-- All factors. -/
def loop (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (24 + (32 + GenPairW.bG C CQ)) := .loop (.lt kk nb) (body C CQ)

/-- **The assignment** (refines `assignment O OL gR IB = IB.map (genPair O OL gR)`). -/
def program (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) :
    Code .standard (24 + (32 + GenPairW.bG C CQ)) := ram[ ⟪setup⟫; ⟪loop C CQ⟫ ]

/-- The instruction bound of the generating pair of the factor `gT`. -/
def factorTime (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR gT : List (Equiv.Perm (Fin N))) : ℕ :=
  GenPairW.time C CQ N gT.length gR.length (OL.run (gT ++ gR) gR).1
    (OL.run (gT ++ gR) gR).2.length (eltProgs O (OL.run (gT ++ gR) gR).2).length

/-- The cells used by the generating pair of the factor `gT`. -/
def factorAlloc (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR gT : List (Equiv.Perm (Fin N))) : ℕ :=
  GenPairW.alloc C CQ N gT.length gR.length (OL.run (gT ++ gR) gR).1
    (OL.run (gT ++ gR) gR).2.length (eltProgs O (OL.run (gT ++ gR) gR).2).length

/-- The largest instruction bound of a factor. -/
def maxTime (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) : ℕ :=
  (IB.map (factorTime C CQ (OL := OL) gR)).foldr max 0

/-- The largest cell bound of a factor. -/
def maxAlloc (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) : ℕ :=
  (IB.map (factorAlloc C CQ (OL := OL) gR)).foldr max 0

/-- **The instruction bound**: at most the largest bound of a factor per factor. -/
def time (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) : ℕ :=
  10 * IB.length + IB.length * (maxTime C CQ (OL := OL) gR IB + 30) + 40

/-- **The cells used**: the output, and at most the largest bound of a factor per factor. -/
def alloc (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {N : ℕ}
    (gR : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) : ℕ :=
  1 + 2 * IB.length + IB.length * maxAlloc C CQ (OL := OL) gR IB

/-- A member of a list is at most the maximum. -/
theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- **The state after the setup** from `x` (frontier `f`). -/
structure SetupPost (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (w : ℕ)
    (x : Data (24 + (32 + GenPairW.bG C CQ))) {N : ℕ} (IB : List (List (Equiv.Perm (Fin N)))) (f : ℕ)
    (y : Data (24 + (32 + GenPairW.bG C CQ))) : Prop where
  keep : ∀ i : Fin (24 + (32 + GenPairW.bG C CQ)), i.val < 5 → y.regs i = x.regs i
  res_eq : y.regs res = f
  nb_eq : y.regs nb = IB.length
  fr_eq : y.regs frontier = f + 1 + 2 * IB.length
  one_eq : y.regs one = 1
  kk_eq : y.regs kk = 0
  len : y.mem f = IB.length
  sent : ∀ j < 2 * IB.length, y.mem (f + 1 + j) = 2 ^ w - 1
  mem_lt : ∀ c < f, y.mem c = x.mem c

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem setup_exec (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (24 + (32 + GenPairW.bG C CQ))) {N f : ℕ} {IB : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs frontier = f) (hIB : PermListListAt w x.mem (x.regs pIB) IB f)
    (hfit : Fits w (f + 1 + 2 * IB.length)) :
    ∃ y, ExecWithin w setup x y (8 * IB.length + 20) ∧ SetupPost C CQ w x IB f y := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + 1 + 2 * IB.length < 2 ^ w := hfit
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have hIf := hIB.1
  have hIl := hIB.2.1
  have fI2 : Fits w (IB.length + IB.length) := hfit.of_le (by omega)
  have fR1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fRL : Fits w (f + 1 + (IB.length + IB.length)) := hfit.of_le (by omega)
  unfold setup
  wram_exec [hsh, hV2, hIl, hf]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = Function.update x.mem f IB.length := by subst hy₂; rfl
  have hy₂fl : y₂.regs fl = f + 1 := by subst hy₂; wram_simp
  obtain ⟨y₃, hy₃, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody) (N := f + 1 + (IB.length + IB.length))
    (T := 2)
    (fun c y => f + 1 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧
      y.regs lim = f + 1 + (IB.length + IB.length) ∧
      y.regs one = 1 ∧ (∀ e, f + 1 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < f + 1 ∨ c ≤ e) → y.mem e = y₂.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₂.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hy₂fl]; omega)
    (by
      rw [hy₂fl]
      refine ⟨le_rfl, by subst hy₂; wram_simp, by subst hy₂; wram_simp,
        by subst hy₂; wram_simp, fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => rfl, fun r _ => rfl⟩)
  rw [hy₂fl] at hy₃
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  have r₃ : ∀ q : Fin (24 + (32 + GenPairW.bG C CQ)), q ≠ fl → y₃.regs q = y₂.regs q := gregs
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_, fun j hj => ?_,
    fun c hc => ?_⟩
  · have n₁ : i ≠ fl := Fin.ne_of_val_ne (by show i.val ≠ 14; omega)
    have n₂ : i ≠ kk := Fin.ne_of_val_ne (by show i.val ≠ 9; omega)
    have n₃ : i ≠ frontier := Fin.ne_of_val_ne (by show i.val ≠ 5; omega)
    wram_simp
    rw [r₃ i n₁]
    subst hy₂
    have n₄ : i ≠ lim := Fin.ne_of_val_ne (by show i.val ≠ 8; omega)
    have n₅ : i ≠ t := Fin.ne_of_val_ne (by show i.val ≠ 10; omega)
    have n₆ : i ≠ res := Fin.ne_of_val_ne (by show i.val ≠ 6; omega)
    have n₇ : i ≠ nb := Fin.ne_of_val_ne (by show i.val ≠ 7; omega)
    have n₈ : i ≠ vv := Fin.ne_of_val_ne (by show i.val ≠ 13; omega)
    have n₉ : i ≠ one := Fin.ne_of_val_ne (by show i.val ≠ 12; omega)
    wram_simp
  · wram_simp; rw [r₃ res (by simp)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ nb (by simp)]; subst hy₂; wram_simp
  · wram_simp; omega
  · wram_simp [g₃]
  · wram_simp
    rw [gmem f (Or.inl (by omega)), em₂, Function.update_self]
  · wram_simp
    exact gsent _ (by omega) (by omega)
  · wram_simp
    rw [gmem c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega)]

/-- **The invariant of the factors** after `k` factors, from the state `y₀` after the setup. -/
structure LInv (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) (w : ℕ)
    (y₀ : Data (24 + (32 + GenPairW.bG C CQ))) {N : ℕ} (gR : List (Equiv.Perm (Fin N)))
    (IB : List (List (Equiv.Perm (Fin N)))) (f A : ℕ) (k : ℕ) (y : Data (24 + (32 + GenPairW.bG C CQ))) : Prop where
  keep : ∀ i : Fin (24 + (32 + GenPairW.bG C CQ)), i.val < 24 → i ≠ kk → i ≠ t → i ≠ a → i ≠ frontier →
    y.regs i = y₀.regs i
  kk_eq : y.regs kk = k
  k_le : k ≤ IB.length
  lo : f + 1 + 2 * IB.length ≤ y.regs frontier
  hi : y.regs frontier ≤ f + 1 + 2 * IB.length + k * A
  mem_lo : ∀ c < f, y.mem c = y₀.mem c
  len : y.mem f = IB.length
  pairs : ∀ j (hj : j < IB.length), j < k →
    PermAt w y.mem (y.mem (f + 1 + 2 * j)) (genPair O OL gR IB[j]).1 (y.regs frontier) ∧
      PermAt w y.mem (y.mem (f + 2 + 2 * j)) (genPair O OL gR IB[j]).2 (y.regs frontier)
  sent : ∀ j, k ≤ j → j < IB.length →
    y.mem (f + 1 + 2 * j) = 2 ^ w - 1 ∧ y.mem (f + 2 + 2 * j) = 2 ^ w - 1

set_option maxHeartbeats 16000000 in
/-- **One factor.** -/
theorem body_step (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (24 + (32 + GenPairW.bG C CQ))} {N f PIB PR : ℕ} {gR : List (Equiv.Perm (Fin N))}
    {IB : List (List (Equiv.Perm (Fin N)))}
    (hpIB : y₀.regs pIB = PIB) (hpR : y₀.regs pR = PR) (hnn : y₀.regs nn = N)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hres : y₀.regs res = f)
    (hone : y₀.regs one = 1)
    (hIB : PermListListAt w y₀.mem PIB IB f) (hR : PermListAt w y₀.mem PR gR f)
    (hfit : Fits w (f + 1 + 2 * IB.length + IB.length * maxAlloc C CQ (OL := OL) gR IB))
    (y : Data (24 + (32 + GenPairW.bG C CQ)))
    (hy : LInv C CQ w y₀ gR IB f (maxAlloc C CQ (OL := OL) gR IB) (y.regs kk) y)
    (hlt : y.regs kk < IB.length) :
    ∃ z, ExecWithin w (body C CQ) y z (maxTime C CQ (OL := OL) gR IB + 30) ∧
      LInv C CQ w y₀ gR IB f (maxAlloc C CQ (OL := OL) gR IB) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have kp := hy.keep
  have yr : ∀ i : Fin (24 + (32 + GenPairW.bG C CQ)), i.val < 24 → i ≠ kk → i ≠ t → i ≠ a → i ≠ frontier →
      y.regs i = y₀.regs i := kp
  have ypIB : y.regs pIB = PIB := by
    rw [yr pIB (by simp) (by simp) (by simp) (by simp) (by simp), hpIB]
  have ypR : y.regs pR = PR := by rw [yr pR (by simp) (by simp) (by simp) (by simp) (by simp), hpR]
  have ynn : y.regs nn = N := by rw [yr nn (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
  have ybeta : y.regs beta = radix w := by
    rw [yr beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have yhalf : y.regs half = w / 2 := by
    rw [yr half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have yres : y.regs res = f := by
    rw [yr res (by simp) (by simp) (by simp) (by simp) (by simp), hres]
  have yone : y.regs one = 1 := by
    rw [yr one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have hIBf := hIB.1
  have hIBl := hIB.2.1
  have hRf := hR.1
  have hgT := hIB.2.2 k hlt
  have hcellk : y.mem (PIB + 1 + k) = y₀.mem (PIB + 1 + k) := hy.mem_lo _ (by omega)
  have hmlo : ∀ c < f, y.mem c = y₀.mem c := hy.mem_lo
  have hgT' : PermListAt w y.mem (y₀.mem (PIB + 1 + k)) IB[k] F :=
    ((hgT.mono_mem hmlo).mono (by omega))
  have hR' : PermListAt w y.mem PR gR F := (hR.mono_mem hmlo).mono (by omega)
  have hfA : factorAlloc C CQ (OL := OL) gR IB[k] ≤ maxAlloc C CQ (OL := OL) gR IB :=
    le_foldr_max (List.mem_map.2 ⟨IB[k], List.getElem_mem hlt, rfl⟩)
  have hfT : factorTime C CQ (OL := OL) gR IB[k] ≤ maxTime C CQ (OL := OL) gR IB :=
    le_foldr_max (List.mem_map.2 ⟨IB[k], List.getElem_mem hlt, rfl⟩)
  have hkA : (k + 1) * maxAlloc C CQ (OL := OL) gR IB ≤
      IB.length * maxAlloc C CQ (OL := OL) gR IB := Nat.mul_le_mul_right _ hlt
  have hexp : (k + 1) * maxAlloc C CQ (OL := OL) gR IB =
      k * maxAlloc C CQ (OL := OL) gR IB + maxAlloc C CQ (OL := OL) gR IB := by ring
  have f1 : Fits w (PIB + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PIB + 1 + k) := hfit.of_le (by omega)
  have e1 : PIB + 1 + k = PIB + 1 + k := rfl
  unfold body
  wram_exec [ypIB, yone, hk, hcellk, ypR, ynn, ybeta, yhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have hfac : Fits w (F + GenPairW.alloc C CQ N IB[k].length gR.length
      (OL.run (IB[k] ++ gR) gR).1 (OL.run (IB[k] ++ gR) gR).2.length
      (eltProgs O (OL.run (IB[k] ++ gR) gR).2).length) := by
    refine hfit.of_le ?_
    have : GenPairW.alloc C CQ N IB[k].length gR.length (OL.run (IB[k] ++ gR) gR).1
        (OL.run (IB[k] ++ gR) gR).2.length (eltProgs O (OL.run (IB[k] ++ gR) gR).2).length =
        factorAlloc C CQ (OL := OL) gR IB[k] := rfl
    omega
  wram_call (GenPairW.exec C CQ hw (x₁.comap (abank C CQ)) (N := N) (f := F) (gT := IB[k])
      (gR := gR)
      (by show x₁.regs gFr = F; subst hx₁; wram_simp)
      (by show x₁.regs gNn = N; subst hx₁; wram_simp)
      (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs gHalf = w / 2; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs gPT) IB[k] F
          rw [em₁, show x₁.regs gPT = y₀.mem (PIB + 1 + k) by subst hx₁; wram_simp]; exact hgT')
      (by show PermListAt w x₁.mem (x₁.regs gPR) gR F
          rw [em₁, show x₁.regs gPR = PR by subst hx₁; wram_simp]; exact hR')
      hfac)
    renamed (abank_injective C CQ) with y₂ ⟨⟨hA₂, hB₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFr = v := ⟨_, rfl⟩
  obtain ⟨RA, hRA⟩ : ∃ v, y₂.regs gResA = v := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, y₂.regs gResB = v := ⟨_, rfl⟩
  have hA₂' : PermAt w y₂.mem RA (genPair O OL gR IB[k]).1 F₂ := by
    rw [← hRA, ← hF₂]; exact hA₂
  have hB₂' : PermAt w y₂.mem RB (genPair O OL gR IB[k]).2 F₂ := by
    rw [← hRB, ← hF₂]; exact hB₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + factorAlloc C CQ (OL := OL) gR IB[k] := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ i : Fin (24 + (32 + GenPairW.bG C CQ)), i.val < 24 → y₂.regs i = x₁.regs i :=
    fun i hi => hout₂ i fun j => abank_ne C CQ j i hi
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂res : y₂.regs res = f := by rw [k₂ res (by simp)]; subst hx₁; wram_simp [yres]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hx₁; wram_simp [yone]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by simp)]; subst hx₁; wram_simp [hk]
  have fF₂ : Fits w F₂ := hfit.of_le (by omega)
  have fk1 : Fits w (k + k) := hfit.of_le (by omega)
  have fk2 : Fits w (f + (k + k)) := hfit.of_le (by omega)
  have fk3 : Fits w (f + (k + k) + 1) := hfit.of_le (by omega)
  have fk4 : Fits w (f + (k + k) + 1 + 1) := hfit.of_le (by omega)
  have fk5 : Fits w (k + 1) := hfit.of_le (by omega)
  have hs₀ := hy.sent k le_rfl hlt
  have hs1 : y₂.mem (f + 1 + 2 * k) = 2 ^ w - 1 := by rw [m₂ _ (by omega), hs₀.1]
  have hs2 : y₂.mem (f + 2 + 2 * k) = 2 ^ w - 1 := by rw [m₂ _ (by omega), hs₀.2]
  have ea : f + (k + k) + 1 = f + 1 + 2 * k := by omega
  have eb : f + (k + k) + 1 + 1 = f + 2 + 2 * k := by omega
  wram_exec [hF₂, y₂res, y₂kk, y₂one, hRA, hRB, ea, eb]
  -- the two writes keep every permutation valid below `F₂`
  have hs2' : y₂.mem (f + 1 + 2 * k + 1) = 2 ^ w - 1 := by
    rw [show f + 1 + 2 * k + 1 = f + 2 + 2 * k by omega]; exact hs2
  have keep2 : ∀ {p : ℕ} {σ : Equiv.Perm (Fin N)}, PermAt w y₂.mem p σ F₂ →
      PermAt w (Function.update (Function.update y₂.mem (f + 1 + 2 * k) RA) (f + 1 + 2 * k + 1)
        RB) p σ F₂ := fun h =>
    RadicalRemovalW.RadicalGensW.permAt_update_sent fF₂
      (RadicalRemovalW.RadicalGensW.permAt_update_sent fF₂ h hs1)
      (by rw [Function.update_of_ne (by omega)]; exact hs2')
  refine ⟨by unfold factorTime at hfT; omega, ⟨fun i hi h₁ h₂ h₃ h₄ => ?_, by wram_simp,
    by omega, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, ?_, fun j hj hjk => ?_,
    fun j hj₁ hj₂ => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₂ i hi]
    subst hx₁
    have n₁ : i ≠ gPT := Fin.ne_of_val_ne (by show i.val ≠ 24; omega)
    have n₂ : i ≠ gPR := Fin.ne_of_val_ne (by show i.val ≠ 25; omega)
    have n₃ : i ≠ gNn := Fin.ne_of_val_ne (by show i.val ≠ 26; omega)
    have n₄ : i ≠ gBeta := Fin.ne_of_val_ne (by show i.val ≠ 27; omega)
    have n₅ : i ≠ gHalf := Fin.ne_of_val_ne (by show i.val ≠ 28; omega)
    have n₆ : i ≠ gFr := Fin.ne_of_val_ne (by show i.val ≠ 29; omega)
    wram_simp
    exact kp i hi h₁ h₂ h₃ h₄
  · have ne1 : c ≠ f + 1 + 2 * k := by omega
    have ne2 : c ≠ f + 1 + 2 * k + 1 := by omega
    wram_simp
    rw [m₂ c (by omega)]
    exact hy.mem_lo c hc
  · have ne1 : f ≠ f + 1 + 2 * k := by omega
    have ne2 : f ≠ f + 1 + 2 * k + 1 := by omega
    wram_simp
    rw [m₂ f (by omega)]
    exact hy.len
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | rfl
    · obtain ⟨d1, d2⟩ := hy.pairs j hj hjk'
      rw [hF] at d1 d2
      have ne1 : f + 1 + 2 * j ≠ f + 1 + 2 * k := by omega
      have ne2 : f + 1 + 2 * j ≠ f + 1 + 2 * k + 1 := by omega
      have ne3 : f + 2 + 2 * j ≠ f + 1 + 2 * k := by omega
      have ne4 : f + 2 + 2 * j ≠ f + 1 + 2 * k + 1 := by omega
      wram_simp
      refine ⟨?_, ?_⟩
      · rw [m₂ _ (by omega)]
        exact keep2 (((d1.mono_mem m₂).mono hlo₂'))
      · rw [m₂ _ (by omega)]
        exact keep2 (((d2.mono_mem m₂).mono hlo₂'))
    · have e2 : f + 2 + 2 * j = f + 1 + 2 * j + 1 := by omega
      have ne1 : f + 1 + 2 * j ≠ f + 1 + 2 * j + 1 := by omega
      rw [e2]
      wram_simp
      exact ⟨keep2 hA₂', keep2 hB₂'⟩
  · obtain ⟨d1, d2⟩ := hy.sent j (by omega) hj₂
    have ne1 : f + 1 + 2 * j ≠ f + 1 + 2 * k := by omega
    have ne2 : f + 1 + 2 * j ≠ f + 1 + 2 * k + 1 := by omega
    have ne3 : f + 2 + 2 * j ≠ f + 1 + 2 * k := by omega
    have ne4 : f + 2 + 2 * j ≠ f + 1 + 2 * k + 1 := by omega
    wram_simp
    exact ⟨by rw [m₂ _ (by omega), d1], by rw [m₂ _ (by omega), d2]⟩

set_option maxHeartbeats 8000000 in
/-- **The assignment on the word RAM** (refines `assignment O OL gR IB = IB.map (genPair O OL gR)`
exactly). For `w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, the factors `IB` at `pIB`
(`PermListListAt`) and the generators `gR` of `R` at `pR` (`PermListAt`) below the frontier `f`,
`N` in `nn`, and `f + alloc …` fitting a word, the program writes the assignment at `f`
(`PairListAt`, the address in `res`): the length cell and the `2 |IB|` pointer cells are reserved
first and filled with the sentinel `2^w - 1`, then for each factor the generating pair is computed
(`GenPairW`, with its [LST26] call) and its two addresses are written into the cells of the
factor, which hold the sentinel (so the representations valid below the frontier, including the
cited outputs, are not affected: `permAt_update_sent`; this is the hazard rule of
`docs/BIGNUM_BRIEF.md`), within `time …` instructions (at most the largest bound of a factor per
factor). Memory below `f` and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (24 + (32 + GenPairW.bG C CQ))) {N f : ℕ} {gR : List (Equiv.Perm (Fin N))}
    {IB : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs frontier = f) (hnn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2)
    (hIB : PermListListAt w x.mem (x.regs pIB) IB f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + alloc C CQ (OL := OL) gR IB)) :
    ∃ y, ExecWithin w (program C CQ) x y (time C CQ (OL := OL) gR IB) ∧
      PairListAt w y.mem (y.regs res) (assignment O OL gR IB) (y.regs frontier) ∧
      y.regs res = f ∧ y.regs frontier ≤ f + alloc C CQ (OL := OL) gR IB ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (24 + (32 + GenPairW.bG C CQ)), i.val < 5 → y.regs i = x.regs i := by
  have hal : alloc C CQ (OL := OL) gR IB =
      1 + 2 * IB.length + IB.length * maxAlloc C CQ (OL := OL) gR IB := rfl
  obtain ⟨y₀, hy₀, hS⟩ := setup_exec C CQ hw x hf hIB (hfit.of_le (by omega))
  have hk0 := hS.keep
  have hI₀ : LInv C CQ w y₀ gR IB f (maxAlloc C CQ (OL := OL) gR IB) (y₀.regs kk) y₀ := by
    rw [hS.kk_eq]
    refine ⟨fun _ _ _ _ _ _ => rfl, hS.kk_eq, Nat.zero_le _, by rw [hS.fr_eq],
      by rw [hS.fr_eq]; omega, fun _ _ => rfl, hS.len,
      fun j _ hj => absurd hj (Nat.not_lt_zero _), fun j _ hj => ⟨hS.sent _ (by omega), ?_⟩⟩
    rw [show f + 2 + 2 * j = f + 1 + (2 * j + 1) by omega]
    exact hS.sent _ (by omega)
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := nb)
    (body := body C CQ) (N := IB.length) (T := maxTime C CQ (OL := OL) gR IB + 30)
    (LInv C CQ w y₀ gR IB f (maxAlloc C CQ (OL := OL) gR IB))
    (fun y hy => by
      rw [hy.keep nb (by simp) (by simp) (by simp) (by simp) (by simp), hS.nb_eq])
    (fun y hy hlt => body_step C CQ hw (y₀ := y₀) (N := N) (f := f) (PIB := x.regs pIB)
      (PR := x.regs pR) (gR := gR) (IB := IB) (hk0 pIB (by simp)) (hk0 pR (by simp))
      (by rw [hk0 nn (by simp), hnn]) (by rw [hk0 beta (by simp), hbeta])
      (by rw [hk0 half (by simp), hhalf]) hS.res_eq hS.one_eq (hIB.mono_mem hS.mem_lt)
      (hR.mono_mem hS.mem_lt) (hfit.of_le (by omega)) y hy hlt)
    (by rw [hS.kk_eq]; exact Nat.zero_le _) hI₀
  rw [hS.kk_eq, Nat.sub_zero] at hy₁
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.of_execWithin hy₁ ?_
  have kp := hI₁.keep
  have y₁res : y₁.regs res = f := by
    rw [kp res (by simp) (by simp) (by simp) (by simp) (by simp), hS.res_eq]
  have hlenA : (assignment O OL gR IB).length = IB.length := List.length_map _
  have hTe : IB.length * (maxTime C CQ (OL := OL) gR IB + 30 + 2) =
      IB.length * (maxTime C CQ (OL := OL) gR IB + 30) + 2 * IB.length := by ring
  refine ⟨by unfold time; omega, ⟨?_, ?_, fun j hj => ?_⟩, y₁res, ?_, fun c hc => ?_,
    fun i hi => ?_⟩
  · rw [y₁res, hlenA]; exact hI₁.lo
  · rw [y₁res, hlenA]; exact hI₁.len
  · rw [hlenA] at hj
    rw [y₁res]
    obtain ⟨d1, d2⟩ := hI₁.pairs j hj hj
    simp only [assignment, List.getElem_map]
    exact ⟨d1, d2⟩
  · have := hI₁.hi; rw [hal]; omega
  · rw [hI₁.mem_lo c hc, hS.mem_lt c hc]
  · rw [kp i (by omega) (Fin.ne_of_val_ne (by show i.val ≠ 9; omega))
      (Fin.ne_of_val_ne (by show i.val ≠ 10; omega)) (Fin.ne_of_val_ne (by show i.val ≠ 11; omega))
      (Fin.ne_of_val_ne (by show i.val ≠ 5; omega)), hk0 i hi]

/-- **The assignment on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) (CQ : SimpleQuotientRepCode OL) {r' w : ℕ}
    (g : Fin (24 + (32 + GenPairW.bG C CQ)) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ}
    {gR : List (Equiv.Perm (Fin N))} {IB : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2)
    (hIB : PermListListAt w x.mem (x.regs (g pIB)) IB f)
    (hR : PermListAt w x.mem (x.regs (g pR)) gR f)
    (hfit : Fits w (f + alloc C CQ (OL := OL) gR IB)) :
    ∃ y, ExecWithin w ((program C CQ).rename g) x y (time C CQ (OL := OL) gR IB) ∧
      PairListAt w y.mem (y.regs (g res)) (assignment O OL gR IB) (y.regs (g frontier)) ∧
      y.regs (g res) = f ∧ y.regs (g frontier) ≤ f + alloc C CQ (OL := OL) gR IB ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (24 + (32 + GenPairW.bG C CQ)), i.val < 5 → y.regs (g i) = x.regs (g i)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C CQ hw (x.comap g) hf hnn hbeta hhalf hIB hR hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end AssignW

/-! ### `TransGJW`: the transversal of `G/J` -/

namespace TransGJW

open GenPairF

/-- The entries of a product of transversals. -/
theorem getElem_prodTransversal {N : ℕ} (T₁ T₂ : List (Equiv.Perm (Fin N))) {e j : ℕ}
    (he : e < T₁.length) (hj : j < T₂.length) :
    ∃ h, (prodTransversal T₁ T₂)[e * T₂.length + j]'h = T₁[e] * T₂[j] := by
  have hl : ∀ x ∈ T₁, ((fun t₁ : Equiv.Perm (Fin N) => T₂.map fun t₂ => t₁ * t₂) x).length =
      T₂.length := fun x _ => List.length_map _
  have hi : e * T₂.length + j < (prodTransversal T₁ T₂).length := by
    rw [length_prodTransversal]
    have : (e + 1) * T₂.length ≤ T₁.length * T₂.length := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨h₁, h₂, e₁⟩ := RadicalRemovalW.RadicalF.getElem_flatMap_const T₁ hl _ hi
  have hd : (e * T₂.length + j) / T₂.length = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hm : (e * T₂.length + j) % T₂.length = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  refine ⟨hi, ?_⟩
  unfold prodTransversal
  rw [e₁]
  simp only [hd, hm, List.getElem_map]

/-- Bank register `PermProgToListW.pa`. -/
abbrev cPa : Fin 48 := 0
/-- Bank register `PermProgToListW.frontier`. -/
abbrev cFr : Fin 48 := 1
/-- Bank register `PermProgToListW.res`. -/
abbrev cRes : Fin 48 := 2
/-- Bank register `PermRowW.pv`. -/
abbrev rPv : Fin 48 := 12
/-- Bank register `PermRowW.pl`. -/
abbrev rPl : Fin 48 := 13
/-- Bank register `PermRowW.frontier`. -/
abbrev rFr : Fin 48 := 14
/-- Bank register `PermRowW.base`. -/
abbrev rBase : Fin 48 := 15
/-- Bank register `PermRowW.n2`. -/
abbrev rN2 : Fin 48 := 16
/-- Input: Lemma 9's transversal `T₁` (`PermListAt`; preserved). -/
abbrev pT1 : Fin 48 := 24
/-- Input: the transversal of `H/J` with programs (`PermProgListAt`; preserved). -/
abbrev pP : Fin 48 := 25
/-- The frontier. -/
abbrev frontier : Fin 48 := 26
/-- Output: the transversal of `G/J` (`PermListAt`). -/
abbrev res : Fin 48 := 27
/-- The permutations of the transversal of `H/J` (`PermListAt`). -/
abbrev pT2 : Fin 48 := 28
/-- The length of `T₁`. -/
abbrev n1 : Fin 48 := 29
/-- The length of `T₂`. -/
abbrev n2 : Fin 48 := 30
/-- The first pointer cell of the result. -/
abbrev out1 : Fin 48 := 31
/-- Loop index over `T₁`. -/
abbrev ee : Fin 48 := 32
/-- The current element of `T₁`. -/
abbrev v : Fin 48 := 33
/-- Scratch. -/
abbrev t : Fin 48 := 34
/-- Scratch. -/
abbrev a : Fin 48 := 35
/-- Constant one. -/
abbrev one : Fin 48 := 36
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin 48 := 37
/-- The cell being filled with the sentinel. -/
abbrev fl : Fin 48 := 38
/-- The end of the reserved cells. -/
abbrev lim : Fin 48 := 39
/-- The first cell of the current row. -/
abbrev base : Fin 48 := 40

/-- Fill the cell `fl` with the sentinel. -/
def fillBody : Code .standard 48 := ram[ *fl ← vv; fl ← fl + one ]

/-- Fill `[fl, lim)` with the sentinel. -/
def fillLoop : Code .standard 48 := .loop (.lt fl lim) fillBody

/-- The sentinel, the permutations `T₂` of the transversal of `H/J` (`PermProgToListW`), and the
output list (its length, and its pointer cells filled with the sentinel). -/
def setup : Code .standard 48 := ram[
  one ← #1; t ← width%; t ← t - one; vv ← one <<< t; vv ← vv - one; vv ← vv + vv;
  vv ← vv + one;
  cPa ← pP; cFr ← frontier; ⟪PermProgToListW.program.rename (natBank (by norm_num))⟫;
  pT2 ← cRes; frontier ← cFr;
  n1 ← *pT1; n2 ← *pT2; t ← n1 * n2; res ← frontier; *res ← t; out1 ← res + one;
  lim ← out1 + t; frontier ← lim; fl ← out1; ⟪fillLoop⟫; ee ← #0 ]

/-- One element `t₁` of `T₁`: the row of products `t₁ t₂` (`PermRowW`). -/
def entry : Code .standard 48 := ram[
  a ← pT1 + one; a ← a + ee; v ← *a; base ← ee * n2; base ← out1 + base;
  rPv ← v; rPl ← pT2; rFr ← frontier; rBase ← base; rN2 ← n2;
  ⟪PermRowW.program.rename (natBank (by norm_num))⟫; frontier ← rFr; ee ← ee + one ]

/-- All elements of `T₁`. -/
def loop : Code .standard 48 := .loop (.lt ee n1) entry

/-- **The transversal of `G/J`** (refines `prodTransversal T₁ (L.map Prod.fst)`, hence
`transversalGJ`). -/
def program : Code .standard 48 := ram[ ⟪setup⟫; ⟪loop⟫ ]

/-- The instruction bound, for degree `N`, `k₁ = |T₁|` and `k₂ = |T₂|`. -/
def time (N k₁ k₂ : ℕ) : ℕ :=
  PermProgToListW.time k₂ + 4 * (k₁ * k₂) + k₁ * (PermRowW.time k₂ N + 17) + 50

/-- The cells allocated. -/
def alloc (N k₁ k₂ : ℕ) : ℕ := 2 + k₂ + k₁ * k₂ + k₁ * PermRowW.alloc k₂ N

/-- **The state after the setup** from `x`. -/
structure SetupPost (w : ℕ) (x : Data 48) {N : ℕ} (T₁ T₂ : List (Equiv.Perm (Fin N)))
    (f RES : ℕ) (y : Data 48) : Prop where
  keep : ∀ i : Fin 48, i = pT1 ∨ i = pP → y.regs i = x.regs i
  pT2_eq : y.regs pT2 = f
  res_eq : y.regs res = RES
  n1_eq : y.regs n1 = T₁.length
  n2_eq : y.regs n2 = T₂.length
  out1_eq : y.regs out1 = RES + 1
  fr_eq : y.regs frontier = RES + 1 + T₁.length * T₂.length
  one_eq : y.regs one = 1
  ee_eq : y.regs ee = 0
  t2 : PermListAt w y.mem f T₂ RES
  len : y.mem RES = T₁.length * T₂.length
  sent : ∀ j < T₁.length * T₂.length, y.mem (RES + 1 + j) = 2 ^ w - 1
  mem_lt : ∀ c < f, y.mem c = x.mem c
  res_def : RES = f + 1 + T₂.length

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {N f : ℕ}
    {T₁ : List (Equiv.Perm (Fin N))} {L : List (Equiv.Perm (Fin N) × SLP)}
    (hf : x.regs frontier = f) (hT₁ : PermListAt w x.mem (x.regs pT1) T₁ f)
    (hL : PermProgListAt w x.mem (x.regs pP) L f)
    (hfit : Fits w (f + 1 + L.length + 1 + T₁.length * L.length)) :
    ∃ y, ExecWithin w setup x y
        (PermProgToListW.time L.length + 4 * (T₁.length * L.length) + 40) ∧
      SetupPost w x T₁ (L.map Prod.fst) f (f + 1 + L.length) y := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + 1 + L.length + 1 + T₁.length * L.length < 2 ^ w := hfit
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have hT1f := hT₁.1
  have hT1l := hT₁.2.1
  unfold setup
  wram_exec [hsh, hV2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PermProgToListW.exec (x₁.comap (natBank (k := 12) (n := 48) (by norm_num)))
      (f := f) (L := L)
      (by show x₁.regs cFr = f; subst hx₁; wram_simp)
      (by show PermProgListAt w x₁.mem (x₁.regs cPa) L f
          rw [em₁]; subst hx₁; wram_simp; exact hL)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT2₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = f := hres₁
  have hfr₁' : y₁.regs cFr = f + 1 + L.length := hfr₁
  have hT2₁' : PermListAt w y₁.mem f (L.map Prod.fst) (f + 1 + L.length) := by
    rw [← hfr₁']; exact hT2₁
  have k₁ : ∀ i : Fin 48, 12 ≤ i.val → y₁.regs i = x₁.regs i :=
    fun i hi => hout₁ i (natBank_ne _ hi)
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have y₁T1 : y₁.regs pT1 = x.regs pT1 := by rw [k₁ pT1 (by decide)]; subst hx₁; wram_simp
  have hn1 : y₁.mem (x.regs pT1) = T₁.length := by rw [m₁ _ (by omega), hT1l]
  have hn2 : y₁.mem f = L.length := by rw [hT2₁'.2.1, List.length_map]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp
  have y₁vv : y₁.regs vv = 2 ^ w - 1 := by rw [k₁ vv (by decide)]; subst hx₁; wram_simp
  set RES := f + 1 + L.length with hRES
  set T := T₁.length * L.length with hT
  have fR : Fits w (RES + 1 + T) := hfit.of_le (by omega)
  have fR1 : Fits w (RES + 1) := hfit.of_le (by omega)
  have fT : Fits w T := hfit.of_le (by omega)
  wram_exec [hres₁', hfr₁', y₁T1, hn1, hn2, y₁one]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = Function.update y₁.mem RES T := by subst hy₂; rfl
  have hy₂fl : y₂.regs fl = RES + 1 := by subst hy₂; wram_simp
  obtain ⟨y₃, hy₃, ⟨-, g₁, g₂, g₃, gsent, gmem, gregs⟩, -⟩ := ExecWithin.loop_count (w := w)
    (index := fl) (limit := lim) (body := fillBody) (N := RES + 1 + T) (T := 2)
    (fun c y => RES + 1 ≤ c ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs lim = RES + 1 + T ∧
      y.regs one = 1 ∧ (∀ e, RES + 1 ≤ e → e < c → y.mem e = 2 ^ w - 1) ∧
      (∀ e, (e < RES + 1 ∨ c ≤ e) → y.mem e = y₂.mem e) ∧ ∀ r, r ≠ fl → y.regs r = y₂.regs r)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hy
      obtain ⟨c, hc⟩ : ∃ c, y.regs fl = c := ⟨_, rfl⟩
      rw [hc] at e₀ e₄ e₅ hlt ⊢
      have fc : Fits w (c + 1) := hfit.of_le (by omega)
      unfold fillBody
      wram_exec [hc, e₁, e₃]
      refine ⟨⟨by omega, by wram_simp [e₁], by wram_simp [e₂], by wram_simp [e₃],
        fun e he₁ he₂ => ?_, fun e he => ?_, fun r hr => ?_⟩, by wram_simp⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 he₂ with he₂ | rfl
        · have : e ≠ c := by omega
          wram_simp
          exact e₄ e he₁ he₂
        · wram_simp
      · have : e ≠ c := by omega
        wram_simp
        exact e₅ e (by omega)
      · rw [Data.set_regs_of_ne hr, Data.write_regs]
        exact e₆ r hr)
    (by rw [hy₂fl]; omega)
    (by
      rw [hy₂fl]
      refine ⟨le_rfl, by subst hy₂; wram_simp [y₁vv], by subst hy₂; wram_simp [hT],
        by subst hy₂; wram_simp [y₁one], fun e he₁ he₂ => absurd he₂ (by omega),
        fun e _ => rfl, fun r _ => rfl⟩)
  rw [hy₂fl] at hy₃
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  have r₃ : ∀ q : Fin 48, q ≠ fl → q ≠ ee → y₃.regs q = y₂.regs q := fun q h₁ _ => gregs q h₁
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_, ?_,
    fun j hj => ?_, fun c hc => ?_, by rw [List.length_map]⟩
  · rcases hi with rfl | rfl
    · wram_simp; rw [r₃ pT1 (by decide) (by decide)]; subst hy₂; wram_simp [y₁T1]
    · wram_simp; rw [r₃ pP (by decide) (by decide)]; subst hy₂; wram_simp
      rw [k₁ pP (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [r₃ pT2 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ res (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ n1 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ n2 (by decide) (by decide)]; subst hy₂; wram_simp [List.length_map]
  · wram_simp; rw [r₃ out1 (by decide) (by decide)]; subst hy₂; wram_simp
  · wram_simp; rw [r₃ frontier (by decide) (by decide)]; subst hy₂; wram_simp [List.length_map]
  · wram_simp [g₃]
  · wram_simp
    refine hT2₁'.mono_mem fun c hc => ?_
    rw [gmem c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega)]
  · wram_simp
    rw [gmem RES (Or.inl (by omega)), em₂, Function.update_self, List.length_map]
  · rw [List.length_map] at hj
    wram_simp
    exact gsent _ (by omega) (by omega)
  · wram_simp
    rw [gmem c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega), m₁ c hc]

/-- **The invariant of the loop** after `e` elements of `T₁`. -/
structure EntInv (w : ℕ) {N : ℕ} (T₁ T₂ : List (Equiv.Perm (Fin N))) (m₀ : ℕ → ℕ)
    (RES LIM A : ℕ) (y₀ : Data 48) (e : ℕ) (y : Data 48) : Prop where
  keep : ∀ i : Fin 48, 24 ≤ i.val → i ≠ t → i ≠ a → i ≠ v → i ≠ base → i ≠ frontier →
    i ≠ ee → y.regs i = y₀.regs i
  ee_eq : y.regs ee = e
  e_le : e ≤ T₁.length
  lo : LIM ≤ y.regs frontier
  hi : y.regs frontier ≤ LIM + e * A
  mem_lo : ∀ c < RES + 1, y.mem c = m₀ c
  recs : ∀ j (hj : j < (prodTransversal T₁ T₂).length), j < e * T₂.length →
    PermAt w y.mem (y.mem (RES + 1 + j)) (prodTransversal T₁ T₂)[j] (y.regs frontier)
  sent : ∀ j, e * T₂.length ≤ j → j < T₁.length * T₂.length → y.mem (RES + 1 + j) = 2 ^ w - 1

set_option maxHeartbeats 8000000 in
/-- **One element of `T₁`.** -/
theorem entry_step {w : ℕ} {N f RES PT1 PT2 : ℕ} {T₁ T₂ : List (Equiv.Perm (Fin N))}
    {m₀ : ℕ → ℕ} {y₀ : Data 48}
    (hpT1 : y₀.regs pT1 = PT1) (hpT2 : y₀.regs pT2 = PT2) (hn2 : y₀.regs n2 = T₂.length)
    (hout1 : y₀.regs out1 = RES + 1) (hone : y₀.regs one = 1)
    (hT₁ : PermListAt w m₀ PT1 T₁ f) (hT₂ : PermListAt w m₀ PT2 T₂ RES) (hfRES : f ≤ RES)
    (hfit : Fits w (RES + 1 + T₁.length * T₂.length + T₁.length * PermRowW.alloc T₂.length N))
    (y : Data 48)
    (hy : EntInv w T₁ T₂ m₀ RES (RES + 1 + T₁.length * T₂.length) (PermRowW.alloc T₂.length N)
      y₀ (y.regs ee) y)
    (hlt : y.regs ee < T₁.length) :
    ∃ z, ExecWithin w entry y z (PermRowW.time T₂.length N + 15) ∧
      EntInv w T₁ T₂ m₀ RES (RES + 1 + T₁.length * T₂.length) (PermRowW.alloc T₂.length N) y₀
        (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨LIM, hLIM⟩ : ∃ v, v = RES + 1 + T₁.length * T₂.length := ⟨_, rfl⟩
  rw [← hLIM] at hy hfit ⊢
  have kp := hy.keep
  have ypT1 : y.regs pT1 = PT1 := by
    rw [kp pT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpT1]
  have ypT2 : y.regs pT2 = PT2 := by
    rw [kp pT2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpT2]
  have yn2 : y.regs n2 = T₂.length := by
    rw [kp n2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hn2]
  have yout1 : y.regs out1 = RES + 1 := by
    rw [kp out1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hout1]
  have yone : y.regs one = 1 := by
    rw [kp one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hone]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have hT1f := hT₁.1
  have hT2f := hT₂.1
  have hP := hT₁.2.2 e hlt
  have hmv : y.mem (PT1 + 1 + e) = m₀ (PT1 + 1 + e) := hy.mem_lo _ (by omega)
  have heA : (e + 1) * PermRowW.alloc T₂.length N ≤ T₁.length * PermRowW.alloc T₂.length N :=
    Nat.mul_le_mul_right _ hlt
  have hexp : (e + 1) * PermRowW.alloc T₂.length N =
      e * PermRowW.alloc T₂.length N + PermRowW.alloc T₂.length N := by ring
  have hen2 : (e + 1) * T₂.length ≤ T₁.length * T₂.length := Nat.mul_le_mul_right _ hlt
  have hexp2 : (e + 1) * T₂.length = e * T₂.length + T₂.length := by ring
  have f₁ : Fits w (PT1 + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (PT1 + 1 + e) := hfit.of_le (by omega)
  have f₆ : Fits w (e * T₂.length) := hfit.of_le (by omega)
  have f₇ : Fits w (RES + 1 + e * T₂.length) := hfit.of_le (by omega)
  unfold entry
  wram_exec [ypT1, yone, he, hmv, yn2, yout1, ypT2, hF]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 48, 24 ≤ r.val → r ≠ v → r ≠ base → r ≠ a → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ rPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ rPl := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ rFr := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ rBase := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ rN2 := Fin.ne_of_val_ne (by simp; omega)
    subst hy₃
    wram_simp
  have hT₂₃ : PermListAt w y₃.mem PT2 T₂ F := by
    refine (hT₂.mono_mem fun c hc => ?_).mono (by omega)
    rw [em₃, hy.mem_lo c (by omega)]
  have hv₃ : PermAt w y₃.mem (m₀ (PT1 + 1 + e)) T₁[e] F := by
    refine (hP.mono_mem fun c hc => ?_).mono (by omega)
    rw [em₃, hy.mem_lo c (by omega)]
  have hsent₃ : ∀ j < T₂.length, y₃.mem (RES + 1 + e * T₂.length + j) = 2 ^ w - 1 := by
    intro j hj
    rw [em₃, show RES + 1 + e * T₂.length + j = RES + 1 + (e * T₂.length + j) by omega]
    exact hy.sent _ (by omega) (by omega)
  wram_call (PermRowW.exec (y₃.comap (natBank (k := 21) (n := 48) (by norm_num)))
      (n := N) (f := F) (B := RES + 1 + e * T₂.length) (v := T₁[e]) (Lp := T₂)
      (by show y₃.regs rFr = F; subst hy₃; wram_simp)
      (by show y₃.regs rBase = RES + 1 + e * T₂.length; subst hy₃; wram_simp)
      (by show y₃.regs rN2 = T₂.length; subst hy₃; wram_simp)
      (by show PermAt w y₃.mem (y₃.regs rPv) _ F
          rw [show y₃.regs rPv = m₀ (PT1 + 1 + e) by subst hy₃; wram_simp]; exact hv₃)
      (by show PermListAt w y₃.mem (y₃.regs rPl) T₂ F
          rw [show y₃.regs rPl = PT2 by subst hy₃; wram_simp]; exact hT₂₃)
      (by omega) hsent₃ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hrow₄, hlo₄, hhi₄, hns₄, hout₄, -, -, -, -⟩,
      hframe₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs rFr = v := ⟨_, rfl⟩
  have hrow₄' : ∀ j (hj : j < T₂.length), PermAt w y₄.mem (y₄.mem (RES + 1 + e * T₂.length + j))
      (T₁[e] * T₂[j]) F₄ := by rw [← hF₄]; exact hrow₄
  have hlo₄' : F ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F + PermRowW.alloc T₂.length N := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ r : Fin 48, 24 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hframe₄ r (natBank_ne _ (by omega))
  have y₄ee : y₄.regs ee = e := by
    rw [k₄ ee (by decide), g₃ ee (by decide) (by decide) (by decide) (by decide), he]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide), g₃ one (by decide) (by decide) (by decide) (by decide), yone]
  have f₈ : Fits w (e + 1) := hfit.of_le (by omega)
  wram_exec [hF₄, y₄ee, y₄one]
  have hlen := length_prodTransversal T₁ T₂
  refine ⟨⟨fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp,
    by omega, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun j hj hje => ?_,
    fun j hj₁ hj₂ => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₄ i hi, g₃ i hi h₃ h₄ h₂]
    exact kp i hi h₁ h₂ h₃ h₄ h₅ h₆
  · wram_simp
    rw [hout₄ c (by omega) (Or.inl (by omega)), em₃]
    exact hy.mem_lo c hc
  · wram_simp
    rcases Nat.lt_or_ge j (e * T₂.length) with hj' | hj'
    · have hc : y₄.mem (RES + 1 + j) = y.mem (RES + 1 + j) := by
        rw [hout₄ _ (by omega) (Or.inl (by omega)), em₃]
      rw [hc]
      have h₀ := hy.recs j hj hj'
      rw [hF] at h₀
      have h₁ : PermAt w y₃.mem (y.mem (RES + 1 + j)) (prodTransversal T₁ T₂)[j] F :=
        h₀.mono_mem fun c _ => by rw [em₃]
      exact (permAt_keep_sent (hfit.of_le (by omega)) h₁ le_rfl hns₄).mono hlo₄'
    · obtain ⟨j', rfl⟩ : ∃ j', j = e * T₂.length + j' := ⟨j - e * T₂.length, by omega⟩
      have hj'' : j' < T₂.length := by omega
      obtain ⟨hidx, hget⟩ := getElem_prodTransversal T₁ T₂ hlt hj''
      rw [show RES + 1 + (e * T₂.length + j') = RES + 1 + e * T₂.length + j' by omega, hget]
      exact hrow₄' j' hj''
  · wram_simp
    rw [hout₄ _ (by omega) (Or.inr (by omega)), em₃]
    exact hy.sent j (by omega) hj₂

set_option maxHeartbeats 4000000 in
/-- **The product of the transversals on the word RAM** (refines
`prodTransversal T₁ (L.map Prod.fst)`; for `L = pairTransversal O OL gR gH IB`, the output of
`PairTransversalW.exec`, this is `transversalGJ O OL gR gH IB T₁`, `transversalGJ_eq`). For `w ≥ 2`,
a list `T₁` at `pT1` (`PermListAt`) and a list `L` of permutations with programs at `pP`
(`PermProgListAt`) of degree `N`, both below the frontier `f`, and `f + alloc N |T₁| |L|` fitting
a word, the program writes the products `t₁ t₂` (`t₁ ∈ T₁` outer, `t₂ ∈ L.map Prod.fst` inner) at
the address left in `res` (`PermListAt`), within `time N |T₁| |L|` instructions. The pointer cells
of the result are filled with the sentinel first and each is written once. Memory below `f` and
the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {N f : ℕ}
    {T₁ : List (Equiv.Perm (Fin N))} {L : List (Equiv.Perm (Fin N) × SLP)}
    (hf : x.regs frontier = f) (hT₁ : PermListAt w x.mem (x.regs pT1) T₁ f)
    (hL : PermProgListAt w x.mem (x.regs pP) L f)
    (hfit : Fits w (f + alloc N T₁.length L.length)) :
    ∃ y, ExecWithin w program x y (time N T₁.length L.length) ∧
      PermListAt w y.mem (y.regs res) (prodTransversal T₁ (L.map Prod.fst)) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc N T₁.length L.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pT1 = x.regs pT1 ∧ y.regs pP = x.regs pP := by
  have hal : alloc N T₁.length L.length = 2 + L.length + T₁.length * L.length +
      T₁.length * PermRowW.alloc L.length N := rfl
  obtain ⟨y₀, hy₀, hS⟩ := setup_exec hw x hf hT₁ hL (hfit.of_le (by omega))
  have hl2 : (L.map Prod.fst).length = L.length := List.length_map _
  have hk : ∀ i : Fin 48, i = pT1 ∨ i = pP → y₀.regs i = x.regs i := hS.keep
  have hT₁₀ : PermListAt w y₀.mem (x.regs pT1) T₁ f := hT₁.mono_mem hS.mem_lt
  have hI₀ : EntInv w T₁ (L.map Prod.fst) y₀.mem (f + 1 + L.length)
      (f + 1 + L.length + 1 + T₁.length * (L.map Prod.fst).length)
      (PermRowW.alloc (L.map Prod.fst).length N) y₀ (y₀.regs ee) y₀ := by
    rw [hS.ee_eq]
    refine ⟨fun _ _ _ _ _ _ _ _ => rfl, hS.ee_eq, Nat.zero_le _, by rw [hS.fr_eq],
      by rw [hS.fr_eq]; omega, fun _ _ => rfl, fun j _ hj => absurd hj (by simp),
      fun j _ hj => hS.sent j hj⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (w := w) (index := ee) (limit := n1)
    (body := entry) (N := T₁.length) (T := PermRowW.time (L.map Prod.fst).length N + 15)
    (EntInv w T₁ (L.map Prod.fst) y₀.mem (f + 1 + L.length)
      (f + 1 + L.length + 1 + T₁.length * (L.map Prod.fst).length)
      (PermRowW.alloc (L.map Prod.fst).length N) y₀)
    (fun y hy => by
      rw [hy.keep n1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hS.n1_eq])
    (fun y hy hlt => entry_step (f := f) (hk pT1 (Or.inl rfl)) hS.pT2_eq hS.n2_eq hS.out1_eq
      hS.one_eq hT₁₀ hS.t2 (by omega) (hfit.of_le (by rw [hl2]; omega)) y hy hlt)
    (by rw [hS.ee_eq]; exact Nat.zero_le _) hI₀
  rw [hS.ee_eq, Nat.sub_zero] at hy₁
  have kp := hI₁.keep
  have hlen := length_prodTransversal T₁ (L.map Prod.fst)
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.of_execWithin hy₁ ?_
  have y₁res : y₁.regs res = f + 1 + L.length := by
    rw [kp res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hS.res_eq]
  rw [hl2] at hI₁ hlen
  have hTT : T₁.length * (PermRowW.time (L.map Prod.fst).length N + 15 + 2) =
      T₁.length * (PermRowW.time L.length N + 17) := by rw [List.length_map]
  refine ⟨by unfold time; omega, ⟨?_, ?_, fun j hj => ?_⟩, ?_, ?_, fun c hc => ?_, ?_, ?_⟩
  · rw [y₁res, hlen]; have := hI₁.lo; omega
  · rw [y₁res, hI₁.mem_lo _ (by omega), hS.len, hlen, hl2]
  · rw [y₁res]
    exact hI₁.recs j hj (by rw [hlen] at hj; rw [hl2]; exact hj)
  · rw [y₁res]; omega
  · have := hI₁.hi; rw [hal]; omega
  · rw [hI₁.mem_lo c (by omega), hS.mem_lt c hc]
  · rw [kp pT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pT1 (Or.inl rfl)]
  · rw [kp pP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk pP (Or.inr rfl)]

/-- `transversalGJ` is the product of `T₁` with the permutations of `pairTransversal`. -/
theorem transversalGJ_eq (O : MembershipOracle) (OL : SimpleQuotientRepOracle) {N : ℕ}
    (gR gH : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N))))
    (T₁ : List (Equiv.Perm (Fin N))) :
    transversalGJ O OL gR gH IB T₁ =
      prodTransversal T₁ ((pairTransversal O OL gR gH IB).map Prod.fst) := rfl

/-- **The product of the transversals on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 48 → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w)
    (x : Data r) {N f : ℕ} {T₁ : List (Equiv.Perm (Fin N))} {L : List (Equiv.Perm (Fin N) × SLP)}
    (hf : x.regs (gr frontier) = f) (hT₁ : PermListAt w x.mem (x.regs (gr pT1)) T₁ f)
    (hL : PermProgListAt w x.mem (x.regs (gr pP)) L f)
    (hfit : Fits w (f + alloc N T₁.length L.length)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time N T₁.length L.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (prodTransversal T₁ (L.map Prod.fst))
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc N T₁.length L.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pT1) = x.regs (gr pT1) ∧
      y.regs (gr pP) = x.regs (gr pP) ∧ ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec hw (x.comap gr) hf hT₁ hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end TransGJW


end SingleExponentialLIP.WordRAM.PairStabW
