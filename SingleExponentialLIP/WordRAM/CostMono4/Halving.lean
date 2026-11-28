import SingleExponentialLIP.WordRAM.CostMono3
import SingleExponentialLIP.WordRAM.Linear.HalvingTools7
import SingleExponentialLIP.WordRAM.Linear.HalvingTools8

/-!
# Monotonicity of the word-RAM cost functions, X: Lemma 16's tools

Continuation of `WordRAM/CostMono3.lean` (see `WordRAM/CostMono4.lean` for the overview):
`@[gcongr]` lemmas `F_mono` for the cost functions of `Linear/HalvingTools7` (the comparison of
lists of vectors `VecListEqW`, the codes `VecEqEncW`, `FinsetEncW`, `FinsetEqEncW`, and the
stabilizers `StabVecEqW`, `StabFinsetW`) and `Linear/HalvingTools8` (the rows `OuterRowW`,
`CommRowW`, `CentRowsW`, the centralizer basis `CentBasisW`, `IsoSumMatW`, `AppendRowsW`,
`SumEqsBasisW`, and the bit bound `centBits`), monotone in all their explicit natural-number
arguments that do not occur in later types. Every lemma is proved by `unfold F; gcongr`, in an order
where the lemmas of the functions that `F` calls come first, except the costs of the stabilizers: as
for `StabConjW` and `StabVecSpanW` in `CostMono2`, the generic `StabFW` is instantiated at the
reference codes `refVec d β`, `refVecEq d β` (resp. `refFinset M`, `refFinsetEq M`), which vary with
the size arguments; the proofs unfold `StabFW`, `StabSearchW` and `PairStabW.ActOrbitW` down to the
code fields, which are the costs `VecEncW.time`, `VecEqEncW.time` (resp. `FinsetEncW.time`,
`FinsetEqEncW.time`) of the encodings.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `WordRAM/Linear/HalvingTools7.lean` -/

/-- `HalvingToolsW.FinsetEncW.time` is monotone in `M`. -/
@[gcongr] theorem HalvingToolsW.FinsetEncW.time_mono {M M' : ℕ} (hM : M ≤ M') :
    HalvingToolsW.FinsetEncW.time M ≤ HalvingToolsW.FinsetEncW.time M' := by
  unfold HalvingToolsW.FinsetEncW.time; gcongr

/-- `HalvingToolsW.FinsetEqEncW.time` is monotone in `M`. -/
@[gcongr] theorem HalvingToolsW.FinsetEqEncW.time_mono {M M' : ℕ} (hM : M ≤ M') :
    HalvingToolsW.FinsetEqEncW.time M ≤ HalvingToolsW.FinsetEqEncW.time M' := by
  unfold HalvingToolsW.FinsetEqEncW.time; gcongr

/-- `HalvingToolsW.StabFinsetW.alloc` is monotone in `d`, `L`, `n`, `M`, `ℓ`. The codes
`refFinset M`, `refFinsetEq M` vary with `M`: proof by unfolding `StabFW`, `StabSearchW` and
`ActOrbitW` down to the code fields `FinsetEncW.time`, `FinsetEqEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabFinsetW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' L L' n n' M M' ℓ ℓ' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n')
    (hM : M ≤ M') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabFinsetW.alloc C d L n M ℓ ≤
      HalvingToolsW.StabFinsetW.alloc C d' L' n' M' ℓ' := by
  unfold HalvingToolsW.StabFinsetW.alloc HalvingToolsW.StabFW.alloc HalvingToolsW.StabSearchW.alloc
    PairStabW.ActOrbitW.stabAlloc PairStabW.ActOrbitW.alloc PairStabW.ActOrbitW.entryAlloc
    PairStabW.ActOrbitW.schAlloc
  have e₁ : ∀ M N s, (HalvingToolsW.refFinset M).time N s = HalvingToolsW.FinsetEncW.time M :=
    fun _ _ _ => rfl
  have e₂ : ∀ M N cs s, (HalvingToolsW.refFinsetEq M).time N cs s =
      HalvingToolsW.FinsetEqEncW.time M := fun _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

/-- `HalvingToolsW.StabFinsetW.time` is monotone in `d`, `L`, `n`, `M`, `ℓ`. The codes
`refFinset M`, `refFinsetEq M` vary with `M`: proof by unfolding `StabFW`, `StabSearchW` and
`ActOrbitW` down to the code fields `FinsetEncW.time`, `FinsetEqEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabFinsetW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' L L' n n' M M' ℓ ℓ' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n')
    (hM : M ≤ M') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabFinsetW.time C d L n M ℓ ≤
      HalvingToolsW.StabFinsetW.time C d' L' n' M' ℓ' := by
  unfold HalvingToolsW.StabFinsetW.time HalvingToolsW.StabFW.time HalvingToolsW.StabSearchW.time
    PairStabW.ActOrbitW.stabTime PairStabW.ActOrbitW.time PairStabW.ActOrbitW.roundTime
    PairStabW.ActOrbitW.entryTime PairStabW.ActOrbitW.taskTime PairStabW.ActOrbitW.schTime
    PairStabW.ActOrbitW.schEntryTime PairStabW.ActOrbitW.schTaskTime
  have e₁ : ∀ M N s, (HalvingToolsW.refFinset M).time N s = HalvingToolsW.FinsetEncW.time M :=
    fun _ _ _ => rfl
  have e₂ : ∀ M N cs s, (HalvingToolsW.refFinsetEq M).time N cs s =
      HalvingToolsW.FinsetEqEncW.time M := fun _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

/-- `HalvingToolsW.VecListEqW.bodyTime` is monotone in `d`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.VecListEqW.bodyTime_mono {d d' ℓ ℓ' : ℕ} (hd : d ≤ d')
    (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.VecListEqW.bodyTime d ℓ ≤ HalvingToolsW.VecListEqW.bodyTime d' ℓ' := by
  unfold HalvingToolsW.VecListEqW.bodyTime; gcongr

/-- `HalvingToolsW.VecListEqW.time` is monotone in `n`, `d`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.VecListEqW.time_mono {n n' d d' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.VecListEqW.time n d ℓ ≤ HalvingToolsW.VecListEqW.time n' d' ℓ' := by
  unfold HalvingToolsW.VecListEqW.time; gcongr

/-- `HalvingToolsW.VecListEqW.alloc` is monotone in `ℓ`. -/
@[gcongr] theorem HalvingToolsW.VecListEqW.alloc_mono {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.VecListEqW.alloc ℓ ≤ HalvingToolsW.VecListEqW.alloc ℓ' := by
  unfold HalvingToolsW.VecListEqW.alloc; gcongr

/-- `HalvingToolsW.VecEqEncW.time` is monotone in `d`, `β`, `s`. -/
@[gcongr] theorem HalvingToolsW.VecEqEncW.time_mono {d d' β β' s s' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hs : s ≤ s') :
    HalvingToolsW.VecEqEncW.time d β s ≤ HalvingToolsW.VecEqEncW.time d' β' s' := by
  unfold HalvingToolsW.VecEqEncW.time; gcongr

/-- `HalvingToolsW.StabVecEqW.alloc` is monotone in `d`, `β`, `L`, `n`, `s`, `ℓ`. The codes
`refVec d β`, `refVecEq d β` vary with `d`, `β`: proof by unfolding `StabFW`, `StabSearchW` and
`ActOrbitW` down to the code fields `VecEncW.time`, `VecEqEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabVecEqW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' β β' L L' n n' s s' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hL : L ≤ L') (hn : n ≤ n') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabVecEqW.alloc C d β L n s ℓ ≤
      HalvingToolsW.StabVecEqW.alloc C d' β' L' n' s' ℓ' := by
  unfold HalvingToolsW.StabVecEqW.alloc HalvingToolsW.StabFW.alloc HalvingToolsW.StabSearchW.alloc
    PairStabW.ActOrbitW.stabAlloc PairStabW.ActOrbitW.alloc PairStabW.ActOrbitW.entryAlloc
    PairStabW.ActOrbitW.schAlloc
  have e₁ : ∀ d β N s, (HalvingToolsW.refVec d β).time N s = HalvingToolsW.VecEncW.time d s β :=
    fun _ _ _ _ => rfl
  have e₂ : ∀ d β N cs s, (HalvingToolsW.refVecEq d β).time N cs s =
      HalvingToolsW.VecEqEncW.time d β s := fun _ _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

/-- `HalvingToolsW.StabVecEqW.time` is monotone in `d`, `β`, `L`, `n`, `s`, `ℓ`. The codes
`refVec d β`, `refVecEq d β` vary with `d`, `β`: proof by unfolding `StabFW`, `StabSearchW` and
`ActOrbitW` down to the code fields `VecEncW.time`, `VecEqEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabVecEqW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' β β' L L' n n' s s' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hL : L ≤ L') (hn : n ≤ n') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabVecEqW.time C d β L n s ℓ ≤
      HalvingToolsW.StabVecEqW.time C d' β' L' n' s' ℓ' := by
  unfold HalvingToolsW.StabVecEqW.time HalvingToolsW.StabFW.time HalvingToolsW.StabSearchW.time
    PairStabW.ActOrbitW.stabTime PairStabW.ActOrbitW.time PairStabW.ActOrbitW.roundTime
    PairStabW.ActOrbitW.entryTime PairStabW.ActOrbitW.taskTime PairStabW.ActOrbitW.schTime
    PairStabW.ActOrbitW.schEntryTime PairStabW.ActOrbitW.schTaskTime
  have e₁ : ∀ d β N s, (HalvingToolsW.refVec d β).time N s = HalvingToolsW.VecEncW.time d s β :=
    fun _ _ _ _ => rfl
  have e₂ : ∀ d β N cs s, (HalvingToolsW.refVecEq d β).time N cs s =
      HalvingToolsW.VecEqEncW.time d β s := fun _ _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

/-! ### `WordRAM/Linear/HalvingTools8.lean` -/

/-- `HalvingToolsW.AppendRowsW.alloc` is monotone in `ne`, `d`. -/
@[gcongr] theorem HalvingToolsW.AppendRowsW.alloc_mono {ne ne' d d' : ℕ} (hne : ne ≤ ne')
    (hd : d ≤ d') :
    HalvingToolsW.AppendRowsW.alloc ne d ≤ HalvingToolsW.AppendRowsW.alloc ne' d' := by
  unfold HalvingToolsW.AppendRowsW.alloc; gcongr

/-- `HalvingToolsW.AppendRowsW.time` is monotone in `ne`, `d`. -/
@[gcongr] theorem HalvingToolsW.AppendRowsW.time_mono {ne ne' d d' : ℕ} (hne : ne ≤ ne')
    (hd : d ≤ d') :
    HalvingToolsW.AppendRowsW.time ne d ≤ HalvingToolsW.AppendRowsW.time ne' d' := by
  unfold HalvingToolsW.AppendRowsW.time; gcongr

/-- `HalvingToolsW.CentRowsW.nRows` is monotone in `d`, `ne`, `nt`, `nm`. -/
@[gcongr] theorem HalvingToolsW.CentRowsW.nRows_mono {d d' ne ne' nt nt' nm nm' : ℕ} (hd : d ≤ d')
    (hne : ne ≤ ne') (hnt : nt ≤ nt') (hnm : nm ≤ nm') :
    HalvingToolsW.CentRowsW.nRows d ne nt nm ≤ HalvingToolsW.CentRowsW.nRows d' ne' nt' nm' := by
  unfold HalvingToolsW.CentRowsW.nRows; gcongr

/-- `HalvingToolsW.OuterRowW.entryAlloc` is monotone in `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.OuterRowW.entryAlloc_mono {β β' ℓ ℓ' : ℕ} (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.OuterRowW.entryAlloc β ℓ ≤ HalvingToolsW.OuterRowW.entryAlloc β' ℓ' := by
  unfold HalvingToolsW.OuterRowW.entryAlloc; gcongr

/-- `HalvingToolsW.OuterRowW.alloc` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.OuterRowW.alloc_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.OuterRowW.alloc d β ℓ ≤ HalvingToolsW.OuterRowW.alloc d' β' ℓ' := by
  unfold HalvingToolsW.OuterRowW.alloc; gcongr

/-- `HalvingToolsW.CommRowW.entryAlloc` is monotone in `β`, `ℓ`, `VB`, `VL`. -/
@[gcongr] theorem HalvingToolsW.CommRowW.entryAlloc_mono {β β' ℓ ℓ' VB VB' VL VL' : ℕ} (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') (hVB : VB ≤ VB') (hVL : VL ≤ VL') :
    HalvingToolsW.CommRowW.entryAlloc β ℓ VB VL ≤
      HalvingToolsW.CommRowW.entryAlloc β' ℓ' VB' VL' := by
  unfold HalvingToolsW.CommRowW.entryAlloc; gcongr

/-- `HalvingToolsW.CommRowW.alloc` is monotone in `d`, `β`, `ℓ`, `VB`, `VL`. -/
@[gcongr] theorem HalvingToolsW.CommRowW.alloc_mono {d d' β β' ℓ ℓ' VB VB' VL VL' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') (hVB : VB ≤ VB') (hVL : VL ≤ VL') :
    HalvingToolsW.CommRowW.alloc d β ℓ VB VL ≤ HalvingToolsW.CommRowW.alloc d' β' ℓ' VB' VL' := by
  unfold HalvingToolsW.CommRowW.alloc; gcongr

/-- `HalvingToolsW.CentRowsW.vB` is monotone in `d`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentRowsW.vB_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    HalvingToolsW.CentRowsW.vB d β ≤ HalvingToolsW.CentRowsW.vB d' β' := by
  unfold HalvingToolsW.CentRowsW.vB; gcongr

/-- `HalvingToolsW.CentRowsW.vL` is monotone in `d`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentRowsW.vL_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    HalvingToolsW.CentRowsW.vL d β ≤ HalvingToolsW.CentRowsW.vL d' β' := by
  unfold HalvingToolsW.CentRowsW.vL; gcongr

/-- `HalvingToolsW.CentRowsW.rowAlloc` is monotone in `d`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentRowsW.rowAlloc_mono {d d' β β' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') :
    HalvingToolsW.CentRowsW.rowAlloc d β ≤ HalvingToolsW.CentRowsW.rowAlloc d' β' := by
  unfold HalvingToolsW.CentRowsW.rowAlloc; gcongr

/-- `HalvingToolsW.CentRowsW.alloc` is monotone in `d`, `ne`, `nt`, `nm`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentRowsW.alloc_mono {d d' ne ne' nt nt' nm nm' β β' : ℕ}
    (hd : d ≤ d') (hne : ne ≤ ne') (hnt : nt ≤ nt') (hnm : nm ≤ nm') (hβ : β ≤ β') :
    HalvingToolsW.CentRowsW.alloc d ne nt nm β ≤
      HalvingToolsW.CentRowsW.alloc d' ne' nt' nm' β' := by
  unfold HalvingToolsW.CentRowsW.alloc; gcongr

/-- `HalvingToolsW.centBits` is monotone in `d`, `β`. -/
@[gcongr] theorem HalvingToolsW.centBits_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    HalvingToolsW.centBits d β ≤ HalvingToolsW.centBits d' β' := by
  unfold HalvingToolsW.centBits; gcongr

/-- `HalvingToolsW.CentBasisW.alloc` is monotone in `d`, `ne`, `nt`, `nm`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentBasisW.alloc_mono {d d' ne ne' nt nt' nm nm' β β' : ℕ}
    (hd : d ≤ d') (hne : ne ≤ ne') (hnt : nt ≤ nt') (hnm : nm ≤ nm') (hβ : β ≤ β') :
    HalvingToolsW.CentBasisW.alloc d ne nt nm β ≤
      HalvingToolsW.CentBasisW.alloc d' ne' nt' nm' β' := by
  unfold HalvingToolsW.CentBasisW.alloc; gcongr

/-- `HalvingToolsW.OuterRowW.entryTime` is monotone in `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.OuterRowW.entryTime_mono {β β' ℓ ℓ' : ℕ} (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.OuterRowW.entryTime β ℓ ≤ HalvingToolsW.OuterRowW.entryTime β' ℓ' := by
  unfold HalvingToolsW.OuterRowW.entryTime; gcongr

/-- `HalvingToolsW.OuterRowW.time` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.OuterRowW.time_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.OuterRowW.time d β ℓ ≤ HalvingToolsW.OuterRowW.time d' β' ℓ' := by
  unfold HalvingToolsW.OuterRowW.time; gcongr

/-- `HalvingToolsW.CommRowW.entryTime` is monotone in `β`, `ℓ`, `VB`, `VL`. -/
@[gcongr] theorem HalvingToolsW.CommRowW.entryTime_mono {β β' ℓ ℓ' VB VB' VL VL' : ℕ} (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') (hVB : VB ≤ VB') (hVL : VL ≤ VL') :
    HalvingToolsW.CommRowW.entryTime β ℓ VB VL ≤
      HalvingToolsW.CommRowW.entryTime β' ℓ' VB' VL' := by
  unfold HalvingToolsW.CommRowW.entryTime; gcongr

/-- `HalvingToolsW.CommRowW.time` is monotone in `d`, `β`, `ℓ`, `VB`, `VL`. -/
@[gcongr] theorem HalvingToolsW.CommRowW.time_mono {d d' β β' ℓ ℓ' VB VB' VL VL' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') (hVB : VB ≤ VB') (hVL : VL ≤ VL') :
    HalvingToolsW.CommRowW.time d β ℓ VB VL ≤ HalvingToolsW.CommRowW.time d' β' ℓ' VB' VL' := by
  unfold HalvingToolsW.CommRowW.time; gcongr

/-- `HalvingToolsW.CentRowsW.rowTime` is monotone in `d`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentRowsW.rowTime_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    HalvingToolsW.CentRowsW.rowTime d β ≤ HalvingToolsW.CentRowsW.rowTime d' β' := by
  unfold HalvingToolsW.CentRowsW.rowTime; gcongr

/-- `HalvingToolsW.CentRowsW.time` is monotone in `d`, `ne`, `nt`, `nm`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentRowsW.time_mono {d d' ne ne' nt nt' nm nm' β β' : ℕ}
    (hd : d ≤ d') (hne : ne ≤ ne') (hnt : nt ≤ nt') (hnm : nm ≤ nm') (hβ : β ≤ β') :
    HalvingToolsW.CentRowsW.time d ne nt nm β ≤ HalvingToolsW.CentRowsW.time d' ne' nt' nm' β' := by
  unfold HalvingToolsW.CentRowsW.time; gcongr

/-- `HalvingToolsW.CentBasisW.time` is monotone in `d`, `ne`, `nt`, `nm`, `β`. -/
@[gcongr] theorem HalvingToolsW.CentBasisW.time_mono {d d' ne ne' nt nt' nm nm' β β' : ℕ}
    (hd : d ≤ d') (hne : ne ≤ ne') (hnt : nt ≤ nt') (hnm : nm ≤ nm') (hβ : β ≤ β') :
    HalvingToolsW.CentBasisW.time d ne nt nm β ≤
      HalvingToolsW.CentBasisW.time d' ne' nt' nm' β' := by
  unfold HalvingToolsW.CentBasisW.time; gcongr

/-- `HalvingToolsW.IsoSumMatW.alloc` is monotone in `d`, `m`, `n`, `b`, `bP`. -/
@[gcongr] theorem HalvingToolsW.IsoSumMatW.alloc_mono {d d' m m' n n' b b' bP bP' : ℕ} (hd : d ≤ d')
    (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbP : bP ≤ bP') :
    HalvingToolsW.IsoSumMatW.alloc d m n b bP ≤ HalvingToolsW.IsoSumMatW.alloc d' m' n' b' bP' := by
  unfold HalvingToolsW.IsoSumMatW.alloc; gcongr

/-- `HalvingToolsW.IsoSumMatW.time` is monotone in `d`, `m`, `n`, `b`, `bP`. -/
@[gcongr] theorem HalvingToolsW.IsoSumMatW.time_mono {d d' m m' n n' b b' bP bP' : ℕ} (hd : d ≤ d')
    (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbP : bP ≤ bP') :
    HalvingToolsW.IsoSumMatW.time d m n b bP ≤ HalvingToolsW.IsoSumMatW.time d' m' n' b' bP' := by
  unfold HalvingToolsW.IsoSumMatW.time; gcongr

/-- `HalvingToolsW.SumEqsBasisW.alloc` is monotone in `d`, `ne`, `m`, `n`, `b`, `be`, `bP`. -/
@[gcongr] theorem HalvingToolsW.SumEqsBasisW.alloc_mono
    {d d' ne ne' m m' n n' b b' be be' bP bP' : ℕ} (hd : d ≤ d') (hne : ne ≤ ne') (hm : m ≤ m')
    (hn : n ≤ n') (hb : b ≤ b') (hbe : be ≤ be') (hbP : bP ≤ bP') :
    HalvingToolsW.SumEqsBasisW.alloc d ne m n b be bP ≤
      HalvingToolsW.SumEqsBasisW.alloc d' ne' m' n' b' be' bP' := by
  unfold HalvingToolsW.SumEqsBasisW.alloc; gcongr

/-- `HalvingToolsW.SumEqsBasisW.time` is monotone in `d`, `ne`, `m`, `n`, `b`, `be`, `bP`. -/
@[gcongr] theorem HalvingToolsW.SumEqsBasisW.time_mono
    {d d' ne ne' m m' n n' b b' be be' bP bP' : ℕ} (hd : d ≤ d') (hne : ne ≤ ne') (hm : m ≤ m')
    (hn : n ≤ n') (hb : b ≤ b') (hbe : be ≤ be') (hbP : bP ≤ bP') :
    HalvingToolsW.SumEqsBasisW.time d ne m n b be bP ≤
      HalvingToolsW.SumEqsBasisW.time d' ne' m' n' b' be' bP' := by
  unfold HalvingToolsW.SumEqsBasisW.time; gcongr

end SingleExponentialLIP.WordRAM
