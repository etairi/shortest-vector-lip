import SingleExponentialLIP.WordRAM.CostMono4
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseAll

/-!
# Monotonicity of the word-RAM cost functions, XIV: the phases of Lemma 18's assembly

Continuation of `WordRAM/CostMono4.lean` for the 37 modules `WordRAM/Machine/AsmPhase*` (the seven
phase routines of the assembly of indexed point sets, Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2; `AsmPhaseW.phasesOf`), so that
`gcongr` goes through the cost compositions of the phases when they are evaluated at the uniform
bounds of the final theorem. No statement of the paper is proved here.

## Coverage

The generator `docs/tools/costmono5-gen` (version 5 of `docs/tools/costmono4-gen`: the same
enumeration, closure and statement printer, with the 37 phase modules as the cost-bound modules
whose every natural-number-valued definition with an explicit natural-number argument is a root)
finds 41 such definitions in the phase modules that are not in the closure of `CostMono4.lean`
(1448 closure members in all; the callees in the library are covered by `CostMono.lean`–
`CostMono4.lean`).

* **Six get a `_mono` lemma** varying all their arguments, each proved by `unfold F; gcongr`:
  `AsmPhaseW.ConcatW.time`, `AsmPhaseW.DedupW.stepTime`, `AsmPhaseW.DedupW.time`,
  `AsmPhaseW.ConsW.time`, `AsmPhaseW.ZipW.time`, `AsmPhaseW.TblArrW.time`.
* **The other 35 have the word size `w` as their only explicit natural-number argument**; the data
  (instances `AsmTab`, frames, tables, labels, cosets) are not natural numbers. For them `w` is kept
  fixed and no `_mono` lemma is stated, for one of two reasons.
  * *Digit counts* (base `radix w = 2^{⌊w/2⌋}`), which decrease as `w` grows (`digitLen_anti`,
    `CostMono3`): `AsmPhaseW.vecDigits`, `listDigits`, `genDigits`, `cosGenDigits`,
    `EqSndElem.digits`, `EqSndElem.time`, `PieceGetW.digits`, `PieceGetW.time`,
    `PairGetW.digits₁`, `digits₂`, `stepTime`, `time`, and the costs built from them through
    `MapW` at fixed element codes: `KeySliceW.time`, `NotMemElem.time`, `LeafEqW.time`,
    `GetPW.time`, `GetPpW.tgtTime`, `GetPpW.time`, `GetCW.pairTime`, `GetCW.time`,
    `FirstW.time`, `SideDataW.time`, `NodeW.time`, `PtsW.time`, `SecondW.time`. For the twelve
    first ones, `F_anti` below (`@[gcongr]`) states the antitonicity in `w`; with
    `vecDigits_not_mono_wordSize` and `listDigits_not_mono_wordSize` (counterexamples at the word
    sizes `2 < 4`) none of them is monotone in `w`. (The final bounds do not need the antitonicity:
    for every `w ≥ 2` the digit counts are at most the bit lengths, `ratDigits_le_ratBits`.)
  * *Abstract instruction bounds of codes*, about which nothing is assumed: the element code of the
    generic map (`MapW.sumTime`, `MapW.time`), the element code of a slice (`SliceW.time`), the
    gluing codes (`CandW.time`, via `GlueW.GlueFoldW`), the label-map candidates and the membership
    code of the leaf (`LeafW.time`), the membership code of the merge (`MergeCoreW.mergeTime`,
    `MergeCoreW.time`, `MergeCodeW.time`), and Lemma 16's code and the normal-form code of the frame
    (`FrameSplitW.time`, `FrameW.time`).

## Method

As for `CostMono.lean`–`CostMono4.lean`: an enumeration of the environment, the closure of the cost
functions, statements printed by a meta-program and proved by `unfold F; gcongr`. The antitone
lemmas and the counterexamples are written by hand (`overrides5.py`): maxima over finite sets and
lists of the antitone `ratDigits_anti`, `digitLen_anti` (`CostMono3`), and `decide`.
-/

namespace SingleExponentialLIP.WordRAM

open Algorithm

/-! ### `WordRAM/Machine/AsmPhase3.lean` -/

/-- `AsmPhaseW.ConcatW.time` is monotone in its size arguments `N`, `M`. -/
@[gcongr] theorem AsmPhaseW.ConcatW.time_mono {N N' : ℕ} {M M' : ℕ} (hN : N ≤ N') (hM : M ≤ M') :
    AsmPhaseW.ConcatW.time N M ≤ AsmPhaseW.ConcatW.time N' M' := by
  unfold AsmPhaseW.ConcatW.time; gcongr

/-! ### `WordRAM/Machine/AsmPhase4.lean` -/

/-- `AsmPhaseW.DedupW.stepTime` is monotone in its size arguments `k`, `N`, `ℓ`. -/
@[gcongr] theorem AsmPhaseW.DedupW.stepTime_mono {k k' : ℕ} {N N' : ℕ} {ℓ ℓ' : ℕ} (hk : k ≤ k')
    (hN : N ≤ N') (hℓ : ℓ ≤ ℓ') :
    AsmPhaseW.DedupW.stepTime k N ℓ ≤ AsmPhaseW.DedupW.stepTime k' N' ℓ' := by
  unfold AsmPhaseW.DedupW.stepTime; gcongr

/-- `AsmPhaseW.DedupW.time` is monotone in its size arguments `k`, `N`, `ℓ`. -/
@[gcongr] theorem AsmPhaseW.DedupW.time_mono {k k' : ℕ} {N N' : ℕ} {ℓ ℓ' : ℕ} (hk : k ≤ k')
    (hN : N ≤ N') (hℓ : ℓ ≤ ℓ') :
    AsmPhaseW.DedupW.time k N ℓ ≤ AsmPhaseW.DedupW.time k' N' ℓ' := by
  unfold AsmPhaseW.DedupW.time; gcongr

/-- A maximum over a list of an antitone family is antitone. -/
private theorem foldr_max_map_le {γ : Type*} (l : List γ) (f g : γ → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    exact max_le_max (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- `AsmPhaseW.vecDigits w v` (the largest digit count of an entry of `v`) is antitone in the word
size `w`, by `ratDigits_anti`. -/
@[gcongr] theorem AsmPhaseW.vecDigits_anti {k : ℕ} {v : Vec k} {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.vecDigits w' v ≤ AsmPhaseW.vecDigits w v := by
  unfold AsmPhaseW.vecDigits
  exact Finset.sup_mono_fun fun i _ => ratDigits_anti hw

/-- `AsmPhaseW.vecDigits` is not monotone in the word size `w`:
`vecDigits 4 (4) = 3 < 4 = vecDigits 2 (4)` (`ratDigits_not_mono_wordSize`). -/
theorem AsmPhaseW.vecDigits_not_mono_wordSize :
    AsmPhaseW.vecDigits 4 (fun _ : Fin 1 => (4 : ℚ)) <
      AsmPhaseW.vecDigits 2 (fun _ : Fin 1 => (4 : ℚ)) := by
  decide

/-- `AsmPhaseW.listDigits w L` (the largest digit count of an entry of a vector of `L`) is
antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.listDigits_anti {k : ℕ} {L : List (Vec k)} {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.listDigits w' L ≤ AsmPhaseW.listDigits w L := by
  unfold AsmPhaseW.listDigits
  exact foldr_max_map_le L _ _ fun v _ => AsmPhaseW.vecDigits_anti hw

/-- `AsmPhaseW.listDigits` is not monotone in the word size `w` (`vecDigits_not_mono_wordSize`). -/
theorem AsmPhaseW.listDigits_not_mono_wordSize :
    AsmPhaseW.listDigits 4 [fun _ : Fin 1 => (4 : ℚ)] <
      AsmPhaseW.listDigits 2 [fun _ : Fin 1 => (4 : ℚ)] := by
  decide

/-! ### `WordRAM/Machine/AsmPhase6.lean` -/

/-- `AsmPhaseW.ConsW.time` is monotone in its size argument `N`. -/
@[gcongr] theorem AsmPhaseW.ConsW.time_mono {N N' : ℕ} (hN : N ≤ N') :
    AsmPhaseW.ConsW.time N ≤ AsmPhaseW.ConsW.time N' := by
  unfold AsmPhaseW.ConsW.time; gcongr

/-- `AsmPhaseW.ZipW.time` is monotone in its size argument `N`. -/
@[gcongr] theorem AsmPhaseW.ZipW.time_mono {N N' : ℕ} (hN : N ≤ N') :
    AsmPhaseW.ZipW.time N ≤ AsmPhaseW.ZipW.time N' := by
  unfold AsmPhaseW.ZipW.time; gcongr

/-! ### `WordRAM/Machine/AsmPhase7.lean` -/

/-- `AsmPhaseW.EqSndElem.digits` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.EqSndElem.digits_anti {k k' : ℕ} {v : Vec k} {p : Vec k' × Vec k}
    {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.EqSndElem.digits w' v p ≤ AsmPhaseW.EqSndElem.digits w v p := by
  unfold AsmPhaseW.EqSndElem.digits
  gcongr

/-- `AsmPhaseW.EqSndElem.time` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.EqSndElem.time_anti {k k' : ℕ} {v : Vec k} {p : Vec k' × Vec k}
    {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.EqSndElem.time w' v p ≤ AsmPhaseW.EqSndElem.time w v p := by
  unfold AsmPhaseW.EqSndElem.time
  gcongr

/-! ### `WordRAM/Machine/AsmPhaseGet3.lean` -/

/-- `AsmPhaseW.PieceGetW.digits` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.PieceGetW.digits_anti {k m : ℕ} {tb : List (Vec k × List (Vec m))}
    {y : Vec k} {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.PieceGetW.digits w' tb y ≤ AsmPhaseW.PieceGetW.digits w tb y := by
  unfold AsmPhaseW.PieceGetW.digits
  gcongr

/-- `AsmPhaseW.PieceGetW.time` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.PieceGetW.time_anti {k m : ℕ} {tb : List (Vec k × List (Vec m))}
    {y : Vec k} {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.PieceGetW.time w' tb y ≤ AsmPhaseW.PieceGetW.time w tb y := by
  unfold AsmPhaseW.PieceGetW.time
  gcongr

/-! ### `WordRAM/Machine/AsmPhaseGet4.lean` -/

/-- `AsmPhaseW.PairGetW.digits₁` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.PairGetW.digits₁_anti {n n' k l : ℕ}
    {tb : List ((Vec k × Vec l) × Option (CosetF n n'))} {y : Vec k} {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.PairGetW.digits₁ w' tb y ≤ AsmPhaseW.PairGetW.digits₁ w tb y := by
  unfold AsmPhaseW.PairGetW.digits₁
  gcongr

/-- `AsmPhaseW.PairGetW.digits₂` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.PairGetW.digits₂_anti {n n' k l : ℕ}
    {tb : List ((Vec k × Vec l) × Option (CosetF n n'))} {z : Vec l} {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.PairGetW.digits₂ w' tb z ≤ AsmPhaseW.PairGetW.digits₂ w tb z := by
  unfold AsmPhaseW.PairGetW.digits₂
  gcongr

/-- `AsmPhaseW.PairGetW.stepTime` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.PairGetW.stepTime_anti {n n' k l : ℕ}
    {tb : List ((Vec k × Vec l) × Option (CosetF n n'))} {y : Vec k} {z : Vec l} {w w' : ℕ}
    (hw : w ≤ w') :
    AsmPhaseW.PairGetW.stepTime w' tb y z ≤ AsmPhaseW.PairGetW.stepTime w tb y z := by
  unfold AsmPhaseW.PairGetW.stepTime
  gcongr

/-- `AsmPhaseW.PairGetW.time` is antitone in the word size `w`. -/
@[gcongr] theorem AsmPhaseW.PairGetW.time_anti {n n' k l : ℕ}
    {tb : List ((Vec k × Vec l) × Option (CosetF n n'))} {y : Vec k} {z : Vec l} {w w' : ℕ}
    (hw : w ≤ w') :
    AsmPhaseW.PairGetW.time w' tb y z ≤ AsmPhaseW.PairGetW.time w tb y z := by
  unfold AsmPhaseW.PairGetW.time
  gcongr

/-! ### `WordRAM/Machine/AsmPhaseMerge.lean` -/

/-- `AsmPhaseW.genDigits` (the largest digit count of an entry of an integer matrix) is antitone in
the word size `w`, by `digitLen_anti`. -/
@[gcongr] theorem AsmPhaseW.genDigits_anti {d : ℕ} {g : GL (Fin d) ℤ} {w w' : ℕ} (hw : w ≤ w') :
    AsmPhaseW.genDigits w' g ≤ AsmPhaseW.genDigits w g := by
  unfold AsmPhaseW.genDigits
  exact Finset.sup_mono_fun fun i _ => Finset.sup_mono_fun fun j _ => digitLen_anti hw le_rfl

/-- `AsmPhaseW.cosGenDigits` (the largest digit count of a generator of the cosets) is antitone in
the word size `w`. -/
@[gcongr] theorem AsmPhaseW.cosGenDigits_anti {n n' : ℕ} {Ds : List (CosetF n n')} {w w' : ℕ}
    (hw : w ≤ w') : AsmPhaseW.cosGenDigits w' Ds ≤ AsmPhaseW.cosGenDigits w Ds := by
  unfold AsmPhaseW.cosGenDigits
  exact foldr_max_map_le Ds _ _ fun C _ =>
    foldr_max_map_le C.gens _ _ fun g _ => AsmPhaseW.genDigits_anti hw

/-! ### `WordRAM/Machine/AsmPhaseSecond.lean` -/

/-- `AsmPhaseW.TblArrW.time` is monotone in its size argument `N`. -/
@[gcongr] theorem AsmPhaseW.TblArrW.time_mono {N N' : ℕ} (hN : N ≤ N') :
    AsmPhaseW.TblArrW.time N ≤ AsmPhaseW.TblArrW.time N' := by
  unfold AsmPhaseW.TblArrW.time; gcongr

end SingleExponentialLIP.WordRAM
