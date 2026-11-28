import SingleExponentialLIP.WordRAM.CostMono3
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples10
import SingleExponentialLIP.WordRAM.Machine.AsmCoW
import SingleExponentialLIP.WordRAM.Machine.AsmCoW2
import SingleExponentialLIP.WordRAM.Machine.AsmCoW3
import SingleExponentialLIP.WordRAM.Machine.AsmCoW4
import SingleExponentialLIP.WordRAM.Machine.AsmCoW5
import SingleExponentialLIP.WordRAM.Machine.AsmCoW6
import SingleExponentialLIP.WordRAM.Machine.AsmCoW7
import SingleExponentialLIP.WordRAM.Machine.AsmCoW8
import SingleExponentialLIP.WordRAM.Groups.PointFilter5

/-!
# Monotonicity of the word-RAM cost functions, IX: Step 5's table, Lemma 18's transitions

Continuation of `WordRAM/CostMono3.lean` for the word-RAM modules integrated after it (*Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, Algorithm 1.1; see
`WordRAM/CostMono4.lean` for the overview): `@[gcongr]` lemmas for the cost functions of the table
of Eq. (16) of Step 5 (`Machine/Step5Tuples10`, `Step5TuplesW.MTabW`), in an order where the lemmas
of the functions that a cost calls come first.

## The word size

* **Antitone: the pieces.** The costs of the level pieces and of the pieces of `M_{z,z'}` are stated
  at the digit counts of the actual data: `Step5TuplesW.MTabW.pieceCost` (the lookup of the stored
  answer, `LookupW.time`), `levT` (one level value), `levMax` (their maximum), `piecesT`, `piecesA`
  (with the pair coset `PairCosetW.time`). Digit counts decrease as the word size grows
  (`digitLen_anti`, `CostMono3`), so these costs are antitone in `w`: for each of them `F_anti`
  (`@[gcongr]`) is antitone in `w` and monotone in `β`, and `F_not_mono_wordSize` is a
  counterexample to monotonicity in `w` at the word sizes `2 < 4` (from
  `Step5TuplesW.LookupW.time_not_mono_wordSize` and
  `Step5TuplesW.PairCosetW.time_not_mono_wordSize`, at empty point lists). The `_mono` lemmas of
  `levT`, `levMax`, `piecesT`, `piecesA` vary `β` with `w` fixed; `pieceCost` (only argument `w`)
  has no `_mono` lemma. By `F_anti`, a bound at a word size `w₀` holds at every `w ≥ w₀`.
* **Abstract: the gluing.** `Step5TuplesW.MTabW.glueT`, `glueA` (the gluing of the pieces by
  `GlueFoldW`) depend on `w` only through the abstract instruction bounds of the gluing codes `K`
  (`GlueW.GlueFoldW.time`, `alloc`, without a lemma in `CostMono2`): no lemma. Hence `w` is fixed in
  `midT`, `midA`, `pairT` (which vary `β`), and `pairMax`, `MTabW.time` (only argument `w`) get no
  lemma.

`Machine/AsmCoW`–`AsmCoW8` (Lemma 18's assembly relative to seven phase contracts) have five costs
with an explicit natural-number argument, `AsmCoW.startTime`, `resumeTime`, `nextTime`, `advTime`,
`pairCost` (`Machine/AsmCoW3`), whose only such argument is the word size `w`, which enters only
through the abstract instruction bounds of the phases (`Φ.pts.time`, `Φ.leaf.time`, `Φ.frame.time`,
`Φ.node.time`, `Φ.first.time`, `Φ.second.time`, `Φ.merge.time`): `w` is fixed, no lemma. Likewise
`PointFilterW.ttimeG` (`Groups/PointFilter5`, through `PointFilterW.vtime`, which has no lemma in
`CostMono2`). `AsmCoW.loopμ` (`Machine/AsmCoW4`) is the potential of the table loop, not a cost
bound.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `WordRAM/Machine/Step5Tuples10.lean` -/

/-- `Step5TuplesW.MTabW.pieceCost w G G' Fl Fl' ans` (the lookup of the stored answer of two levels
at the digit counts of their keys, then the completion of `R_D`) is antitone in the word size `w`,
by `Step5TuplesW.LookupW.time_anti`. -/
@[gcongr] theorem Step5TuplesW.MTabW.pieceCost_anti {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {Fl : List (Algorithm.Vec n)}
    {Fl' : List (Algorithm.Vec n')} {ans : Algorithm.Step5CoAnswers n n'} {w w' : ℕ}
    (hw : w ≤ w') :
    Step5TuplesW.MTabW.pieceCost w' G G' Fl Fl' ans ≤
      Step5TuplesW.MTabW.pieceCost w G G' Fl Fl' ans := by
  unfold Step5TuplesW.MTabW.pieceCost
  gcongr

/-- `Step5TuplesW.MTabW.pieceCost` is not monotone in the word size `w`
(`Step5TuplesW.LookupW.time_not_mono_wordSize`, at empty levels). -/
theorem Step5TuplesW.MTabW.pieceCost_not_mono_wordSize :
    Step5TuplesW.MTabW.pieceCost (n := 1) (n' := 0) 4 0 0 [] [] [(([fun _ => 4], []), none)] <
      Step5TuplesW.MTabW.pieceCost (n := 1) (n' := 0) 2 0 0 [] []
        [(([fun _ => 4], []), none)] := by
  have := Step5TuplesW.LookupW.time_not_mono_wordSize
  unfold Step5TuplesW.MTabW.pieceCost
  exact Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_right this _) _) _

/-- `Step5TuplesW.MTabW.levT` is monotone in `β`. The word size `w` is fixed: the cost is antitone
in `w` (digit counts; `levT_anti`, `levT_not_mono_wordSize`). -/
@[gcongr] theorem Step5TuplesW.MTabW.levT_mono {n n' w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {a : ℚ} {β β₂ : ℕ} (hβ : β ≤ β₂) :
    Step5TuplesW.MTabW.levT w G G' X X' rho2 rho2' ans β z z' a ≤
      Step5TuplesW.MTabW.levT w G G' X X' rho2 rho2' ans β₂ z z' a := by
  unfold Step5TuplesW.MTabW.levT; gcongr

/-- `Step5TuplesW.MTabW.levT` (one level value: the levels, the tests of `R_D`, the lookup of the
piece) is antitone in the word size `w` (by `Step5TuplesW.MTabW.pieceCost_anti`) and monotone in
`β`. -/
@[gcongr] theorem Step5TuplesW.MTabW.levT_anti {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {a : ℚ} {w w' β β' : ℕ}
    (hw : w ≤ w') (hβ : β ≤ β') :
    Step5TuplesW.MTabW.levT w' G G' X X' rho2 rho2' ans β z z' a ≤
      Step5TuplesW.MTabW.levT w G G' X X' rho2 rho2' ans β' z z' a := by
  unfold Step5TuplesW.MTabW.levT
  gcongr

/-- `Step5TuplesW.MTabW.levT` is not monotone in the word size `w`
(`Step5TuplesW.MTabW.pieceCost_not_mono_wordSize`, with no points: the levels are empty). -/
theorem Step5TuplesW.MTabW.levT_not_mono_wordSize :
    Step5TuplesW.MTabW.levT (n := 1) (n' := 0) 4 0 0 [] [] 0 0 [(([fun _ => 4], []), none)]
        0 0 0 0 <
      Step5TuplesW.MTabW.levT (n := 1) (n' := 0) 2 0 0 [] [] 0 0 [(([fun _ => 4], []), none)]
        0 0 0 0 := by
  have := Step5TuplesW.MTabW.pieceCost_not_mono_wordSize
  unfold Step5TuplesW.MTabW.levT
  exact Nat.add_lt_add_right (Nat.add_lt_add_left this _) _

/-- `Step5TuplesW.MTabW.levMax` is monotone in `β`. The word size `w` is fixed: the cost is antitone
in `w` (digit counts; `levMax_anti`, `levMax_not_mono_wordSize`). By induction on the list (a
maximum of monotone costs). -/
@[gcongr] theorem Step5TuplesW.MTabW.levMax_mono {n n' w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {LV : List ℚ} {β β₂ : ℕ} (hβ : β ≤ β₂) :
    Step5TuplesW.MTabW.levMax w G G' X X' rho2 rho2' ans β z z' LV ≤
      Step5TuplesW.MTabW.levMax w G G' X X' rho2 rho2' ans β₂ z z' LV := by
  unfold Step5TuplesW.MTabW.levMax
  have key : ∀ (l : List ℚ) (f g : ℚ → ℕ), (∀ a, f a ≤ g a) →
      (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
    intro l f g h
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact max_le_max (h a) ih
  exact key LV _ _ fun a => Step5TuplesW.MTabW.levT_mono hβ

/-- `Step5TuplesW.MTabW.levMax` is antitone in the word size `w` and monotone in `β`, by
`Step5TuplesW.MTabW.levT_anti` (a maximum of antitone costs, by induction on the list). -/
@[gcongr] theorem Step5TuplesW.MTabW.levMax_anti {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {LV : List ℚ} {w w' β β' : ℕ}
    (hw : w ≤ w') (hβ : β ≤ β') :
    Step5TuplesW.MTabW.levMax w' G G' X X' rho2 rho2' ans β z z' LV ≤
      Step5TuplesW.MTabW.levMax w G G' X X' rho2 rho2' ans β' z z' LV := by
  unfold Step5TuplesW.MTabW.levMax
  have key : ∀ (l : List ℚ) (f g : ℚ → ℕ), (∀ a, f a ≤ g a) →
      (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
    intro l f g h
    induction l with
    | nil => exact le_rfl
    | cons a l ih => exact max_le_max (h a) ih
  exact key LV _ _ fun a => Step5TuplesW.MTabW.levT_anti hw hβ

/-- `Step5TuplesW.MTabW.levMax` is not monotone in the word size `w`
(`Step5TuplesW.MTabW.levT_not_mono_wordSize`, at one level value). -/
theorem Step5TuplesW.MTabW.levMax_not_mono_wordSize :
    Step5TuplesW.MTabW.levMax (n := 1) (n' := 0) 4 0 0 [] [] 0 0 [(([fun _ => 4], []), none)]
        0 0 0 [0] <
      Step5TuplesW.MTabW.levMax (n := 1) (n' := 0) 2 0 0 [] [] 0 0 [(([fun _ => 4], []), none)]
        0 0 0 [0] := by
  have := Step5TuplesW.MTabW.levT_not_mono_wordSize
  unfold Step5TuplesW.MTabW.levMax
  simpa only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
    using this

/-- `Step5TuplesW.MTabW.piecesA` is monotone in `β`. The word size `w` is fixed: the cost is
antitone in `w` (digit counts; `piecesA_anti`, `piecesA_not_mono_wordSize`). -/
@[gcongr] theorem Step5TuplesW.MTabW.piecesA_mono {n n' w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {LV : List ℚ} {β β₂ : ℕ} (hβ : β ≤ β₂) :
    Step5TuplesW.MTabW.piecesA w G G' X X' rho2 rho2' ans β z z' LV ≤
      Step5TuplesW.MTabW.piecesA w G G' X X' rho2 rho2' ans β₂ z z' LV := by
  unfold Step5TuplesW.MTabW.piecesA; gcongr

/-- `Step5TuplesW.MTabW.piecesA` (the cells of the pieces of `M_{z,z'}`) is antitone in
the word size `w` (by `Step5TuplesW.PairCosetW.time_anti`, `Step5TuplesW.MTabW.levMax_anti`) and
monotone in `β`. -/
@[gcongr] theorem Step5TuplesW.MTabW.piecesA_anti {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {LV : List ℚ} {w w' β β' : ℕ}
    (hw : w ≤ w') (hβ : β ≤ β') :
    Step5TuplesW.MTabW.piecesA w' G G' X X' rho2 rho2' ans β z z' LV ≤
      Step5TuplesW.MTabW.piecesA w G G' X X' rho2 rho2' ans β' z z' LV := by
  unfold Step5TuplesW.MTabW.piecesA
  gcongr

/-- `Step5TuplesW.MTabW.piecesA` is not monotone in the word size `w`
(`Step5TuplesW.PairCosetW.time_not_mono_wordSize`, with no level values). -/
theorem Step5TuplesW.MTabW.piecesA_not_mono_wordSize :
    Step5TuplesW.MTabW.piecesA 4 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) [] [] 0 0 [] 0 (fun _ => 1) (fun _ => 0) [] <
      Step5TuplesW.MTabW.piecesA 2 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) [] [] 0 0 [] 0 (fun _ => 1) (fun _ => 0) [] := by
  have := Step5TuplesW.PairCosetW.time_not_mono_wordSize
  unfold Step5TuplesW.MTabW.piecesA
  simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
  omega

/-- `Step5TuplesW.MTabW.midA` is monotone in `β`. The word size `w` is fixed: it enters through the
abstract gluing codes `K` (`GlueFoldW.time`, `alloc`) and through digit counts (where the cost is
antitone in `w`). -/
@[gcongr] theorem Step5TuplesW.MTabW.midA_mono {n n' : ℕ} {PF : Algorithm.PointFilter}
    {MO : Algorithm.MembershipOracle} {O : Algorithm.SquareHNFOracle} {K : GlueW.GlueCodes PF MO O}
    {w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')} {rho2 rho2' : ℚ}
    {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n} {z' : Algorithm.Vec n'} {β β₂ : ℕ}
    (hβ : β ≤ β₂) :
    Step5TuplesW.MTabW.midA K w G G' X X' rho2 rho2' ans β z z' ≤
      Step5TuplesW.MTabW.midA K w G G' X X' rho2 rho2' ans β₂ z z' := by
  unfold Step5TuplesW.MTabW.midA; gcongr

/-- `Step5TuplesW.MTabW.piecesT` is monotone in `β`. The word size `w` is fixed: the cost is
antitone in `w` (digit counts; `piecesT_anti`, `piecesT_not_mono_wordSize`). -/
@[gcongr] theorem Step5TuplesW.MTabW.piecesT_mono {n n' w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {LV : List ℚ} {β β₂ : ℕ} (hβ : β ≤ β₂) :
    Step5TuplesW.MTabW.piecesT w G G' X X' rho2 rho2' ans β z z' LV ≤
      Step5TuplesW.MTabW.piecesT w G G' X X' rho2 rho2' ans β₂ z z' LV := by
  unfold Step5TuplesW.MTabW.piecesT; gcongr

/-- `Step5TuplesW.MTabW.piecesT` (the instruction bound of the pieces of `M_{z,z'}`) is antitone in
the word size `w` (by `Step5TuplesW.PairCosetW.time_anti`, `Step5TuplesW.MTabW.levMax_anti`) and
monotone in `β`. -/
@[gcongr] theorem Step5TuplesW.MTabW.piecesT_anti {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {rho2 rho2' : ℚ} {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {LV : List ℚ} {w w' β β' : ℕ}
    (hw : w ≤ w') (hβ : β ≤ β') :
    Step5TuplesW.MTabW.piecesT w' G G' X X' rho2 rho2' ans β z z' LV ≤
      Step5TuplesW.MTabW.piecesT w G G' X X' rho2 rho2' ans β' z z' LV := by
  unfold Step5TuplesW.MTabW.piecesT
  gcongr

/-- `Step5TuplesW.MTabW.piecesT` is not monotone in the word size `w`
(`Step5TuplesW.PairCosetW.time_not_mono_wordSize`, with no level values). -/
theorem Step5TuplesW.MTabW.piecesT_not_mono_wordSize :
    Step5TuplesW.MTabW.piecesT 4 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) [] [] 0 0 [] 0 (fun _ => 1) (fun _ => 0) [] <
      Step5TuplesW.MTabW.piecesT 2 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) [] [] 0 0 [] 0 (fun _ => 1) (fun _ => 0) [] := by
  have := Step5TuplesW.PairCosetW.time_not_mono_wordSize
  unfold Step5TuplesW.MTabW.piecesT
  simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
  omega

/-- `Step5TuplesW.MTabW.midT` is monotone in `β`. The word size `w` is fixed: it enters through the
abstract gluing codes `K` (`GlueFoldW.time`, `alloc`) and through digit counts (where the cost is
antitone in `w`). -/
@[gcongr] theorem Step5TuplesW.MTabW.midT_mono {n n' : ℕ} {PF : Algorithm.PointFilter}
    {MO : Algorithm.MembershipOracle} {O : Algorithm.SquareHNFOracle} {K : GlueW.GlueCodes PF MO O}
    {w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')} {rho2 rho2' : ℚ}
    {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n} {z' : Algorithm.Vec n'} {β β₂ : ℕ}
    (hβ : β ≤ β₂) :
    Step5TuplesW.MTabW.midT K w G G' X X' rho2 rho2' ans β z z' ≤
      Step5TuplesW.MTabW.midT K w G G' X X' rho2 rho2' ans β₂ z z' := by
  unfold Step5TuplesW.MTabW.midT; gcongr

/-- `Step5TuplesW.MTabW.pairT` is monotone in `β`. The word size `w` is fixed: it enters through the
abstract gluing codes `K` (`GlueFoldW.time`, `alloc`) and through digit counts (where the cost is
antitone in `w`). -/
@[gcongr] theorem Step5TuplesW.MTabW.pairT_mono {n n' : ℕ} {PF : Algorithm.PointFilter}
    {MO : Algorithm.MembershipOracle} {O : Algorithm.SquareHNFOracle} {K : GlueW.GlueCodes PF MO O}
    {w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')} {rho2 rho2' : ℚ}
    {ans : Algorithm.Step5CoAnswers n n'} {z : Algorithm.Vec n} {z' : Algorithm.Vec n'} {β β₂ : ℕ}
    (hβ : β ≤ β₂) :
    Step5TuplesW.MTabW.pairT K w G G' X X' rho2 rho2' ans β z z' ≤
      Step5TuplesW.MTabW.pairT K w G G' X X' rho2 rho2' ans β₂ z z' := by
  unfold Step5TuplesW.MTabW.pairT; gcongr

end SingleExponentialLIP.WordRAM
