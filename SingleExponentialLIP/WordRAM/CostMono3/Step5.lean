import SingleExponentialLIP.WordRAM.CostMono2
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples5
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples6
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples7
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples8
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples9

/-!
# Monotonicity of the word-RAM cost functions, VII: Step 5's tuple routines and digit counts

Continuation of `WordRAM/CostMono2.lean` (see `WordRAM/CostMono3.lean` for the overview):
`@[gcongr]` lemmas for the cost functions of `Machine/Step5Tuples5`–`Step5Tuples9` (Step 5's tuple
phase: the coset `C_w`, the context, the lookup of the stored answers, the pair cosets) and of the
digit counts `digitLen`, `ratDigits` they are stated at.

## The word size and the digit counts

* `digitLen w N`, the number of base-`radix w` digits of `N` (`radix w = 2^{⌊w/2⌋}`), is monotone in
  `N` (`digitLen_mono` of `Bignum/Shift`, tagged `@[gcongr]` here) and **antitone** in `w`
  (`digitLen_anti`); it is not monotone in `w`, even at word sizes `w ≥ 2`
  (`digitLen_not_mono_wordSize : digitLen 4 4 < digitLen 2 4`). Hence `ratDigits w q`
  (`ratDigits_anti`, `ratDigits_not_mono_wordSize`) and the costs of Step 5 stated at the digit
  counts of the actual data decrease as `w` grows: the lookup of `Machine/Step5Tuples7`
  (`Step5TuplesW.LookupW.vdig`, `dig2`, `entryTime`, `loopTime`, `time`, whose only natural-number
  argument is `w`: no monotonicity lemma), and the pair coset of `Machine/Step5Tuples8`
  (`Step5TuplesW.PairCosetW.formsTime`, `time`, whose `_mono` lemmas vary `β`, `ℓ` with `w` fixed).
  For each of these functions `F`, `F_anti` (`@[gcongr]`) states the antitonicity in `w` (and the
  monotonicity in the other size arguments), and `F_not_mono_wordSize` is a counterexample to
  monotonicity in `w`, at the word sizes `2 < 4`. By `F_anti`, a bound on such a cost at a word size
  `w₀` holds at every word size `w ≥ w₀`. No side condition makes them monotone in `w`.
* `Step5TuplesW.CosetW.someTime`, `CosetW.time` (`Machine/Step5Tuples5`) take the word size as their
  only natural-number argument, which enters only through the abstract point-filter bound
  `PointFilterCode.time`: `w` is fixed, no lemma.
* `Step5TuplesW.CtxW.time` (`Machine/Step5Tuples6`) does not depend on its word-size argument; its
  lemma varies it. `Machine/Step5Tuples9` defines no cost function.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `WordRAM/Bignum/Basic.lean` -/

-- `digitLen`: an existing lemma of the `gcongr` form.
attribute [gcongr] digitLen_mono

/-- `digitLen` is antitone in the word size `w` (the radix `2^{⌊w/2⌋}` grows with `w`) and
monotone in `N`: `digitLen w' N ≤ digitLen w N'` for `w ≤ w'`, `N ≤ N'`. -/
@[gcongr] theorem digitLen_anti {w w' N N' : ℕ} (hw : w ≤ w') (hN : N ≤ N') :
    digitLen w' N ≤ digitLen w N' := by
  refine (digitLen_mono hN).trans ?_
  have hb : Cslib.WordRAM.Multiword.radix w ≤ Cslib.WordRAM.Multiword.radix w' :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right hw)
  have hb1 : 1 ≤ Cslib.WordRAM.Multiword.radix w := Nat.one_le_two_pow
  unfold digitLen digitsOf
  rcases Nat.lt_or_ge 1 (Cslib.WordRAM.Multiword.radix w') with h' | h'
  · rw [Nat.digits_length_le_iff h']
    rcases Nat.lt_or_ge 1 (Cslib.WordRAM.Multiword.radix w) with h | h
    · exact (Nat.lt_base_pow_length_digits h).trans_le (Nat.pow_le_pow_left hb _)
    · have e : Cslib.WordRAM.Multiword.radix w = 1 := by omega
      rw [e, Nat.digits_one, List.length_replicate]
      exact Nat.lt_pow_self h'
  · have e' : Cslib.WordRAM.Multiword.radix w' = 1 := by omega
    have e : Cslib.WordRAM.Multiword.radix w = 1 := by omega
    rw [e, e']

/-- `digitLen` is not monotone in the word size `w`, even at word sizes `w ≥ 2`:
`4 = 100₂ = 10₄` has three digits at `w = 2` (radix `2`) and two at `w = 4` (radix `4`). -/
theorem digitLen_not_mono_wordSize : digitLen 4 4 < digitLen 2 4 := by
  decide

/-! ### `WordRAM/Bignum/Rat.lean` -/

/-- `ratDigits w q` (the digits of the numerator and of the denominator of `q`) is antitone in
the word size `w`, by `digitLen_anti`. -/
@[gcongr] theorem ratDigits_anti {q : ℚ} {w w' : ℕ} (hw : w ≤ w') :
    ratDigits w' q ≤ ratDigits w q := by
  unfold ratDigits
  gcongr

/-- `ratDigits` is not monotone in the word size `w`: `ratDigits 4 4 = 3 < 4 = ratDigits 2 4`. -/
theorem ratDigits_not_mono_wordSize : ratDigits 4 4 < ratDigits 2 4 := by
  decide

/-! ### `WordRAM/Machine/Step5Tuples6.lean` -/

/-- `Step5TuplesW.CtxW.time` is monotone in `w`. It does not depend on `w`. -/
@[gcongr] theorem Step5TuplesW.CtxW.time_mono {n n' : ℕ} {PF : Algorithm.PointFilter}
    {MO : Algorithm.MembershipOracle} {O : Algorithm.SquareHNFOracle} {K : GlueW.GlueCodes PF MO O}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Algorithm.Step5CoFrame n n'} {w w₂ : ℕ} (_hw : w ≤ w₂) :
    Step5TuplesW.CtxW.time K G G' w fr ≤ Step5TuplesW.CtxW.time K G G' w₂ fr := by
  unfold Step5TuplesW.CtxW.time; gcongr

/-! ### `WordRAM/Machine/Step5Tuples7.lean` -/

/-- `Step5TuplesW.VecListEqW.innerTime` is monotone in `k`, `ℓ`. -/
@[gcongr] theorem Step5TuplesW.VecListEqW.innerTime_mono {k k' ℓ ℓ' : ℕ} (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') :
    Step5TuplesW.VecListEqW.innerTime k ℓ ≤ Step5TuplesW.VecListEqW.innerTime k' ℓ' := by
  unfold Step5TuplesW.VecListEqW.innerTime; gcongr

/-- `Step5TuplesW.VecListEqW.time` is monotone in `k`, `N`, `ℓ`. -/
@[gcongr] theorem Step5TuplesW.VecListEqW.time_mono {k k' N N' ℓ ℓ' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hℓ : ℓ ≤ ℓ') :
    Step5TuplesW.VecListEqW.time k N ℓ ≤ Step5TuplesW.VecListEqW.time k' N' ℓ' := by
  unfold Step5TuplesW.VecListEqW.time; gcongr

/-- `Step5TuplesW.LookupW.vdig w L` (the largest digit count of the entries of `L`) is antitone
in the word size `w`, by `ratDigits_anti` (a maximum of antitone functions, by induction on the
lists). -/
@[gcongr] theorem Step5TuplesW.LookupW.vdig_anti {k : ℕ} {L : List (Fin k → ℚ)} {w w' : ℕ}
    (hw : w ≤ w') : Step5TuplesW.LookupW.vdig w' L ≤ Step5TuplesW.LookupW.vdig w L := by
  have key : ∀ {α : Type} (l : List α) (f g : α → ℕ), (∀ x, f x ≤ g x) →
      (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
    intro α l f g h
    induction l with
    | nil => exact le_rfl
    | cons x l ih => exact max_le_max (h x) ih
  unfold Step5TuplesW.LookupW.vdig
  refine key L _ _ fun v => ?_
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact key _ _ _ fun i => ratDigits_anti hw

/-- `Step5TuplesW.LookupW.vdig` is not monotone in the word size `w`
(`ratDigits_not_mono_wordSize`). -/
theorem Step5TuplesW.LookupW.vdig_not_mono_wordSize :
    Step5TuplesW.LookupW.vdig 4 [fun _ : Fin 1 => (4 : ℚ)] <
      Step5TuplesW.LookupW.vdig 2 [fun _ : Fin 1 => (4 : ℚ)] := by
  decide

/-- `Step5TuplesW.LookupW.dig2 w L L'` (the digit bound of the comparison of two lists) is
antitone in the word size `w`. -/
@[gcongr] theorem Step5TuplesW.LookupW.dig2_anti {k : ℕ} {L L' : List (Fin k → ℚ)} {w w' : ℕ}
    (hw : w ≤ w') :
    Step5TuplesW.LookupW.dig2 w' L L' ≤ Step5TuplesW.LookupW.dig2 w L L' := by
  unfold Step5TuplesW.LookupW.dig2
  gcongr

/-- `Step5TuplesW.LookupW.dig2` is not monotone in the word size `w`. -/
theorem Step5TuplesW.LookupW.dig2_not_mono_wordSize :
    Step5TuplesW.LookupW.dig2 4 [fun _ : Fin 1 => (4 : ℚ)] [] <
      Step5TuplesW.LookupW.dig2 2 [fun _ : Fin 1 => (4 : ℚ)] [] := by
  decide

/-- `Step5TuplesW.LookupW.entryTime w Y Y' e` (the comparisons of one entry, at the digit counts
of the keys) is antitone in the word size `w`. -/
@[gcongr] theorem Step5TuplesW.LookupW.entryTime_anti {n n' : ℕ} {Y : List (Algorithm.Vec n)}
    {Y' : List (Algorithm.Vec n')}
    {e : (List (Algorithm.Vec n) × List (Algorithm.Vec n')) × Algorithm.Ans n n'} {w w' : ℕ}
    (hw : w ≤ w') :
    Step5TuplesW.LookupW.entryTime w' Y Y' e ≤ Step5TuplesW.LookupW.entryTime w Y Y' e := by
  unfold Step5TuplesW.LookupW.entryTime
  gcongr

/-- `Step5TuplesW.LookupW.entryTime` is not monotone in the word size `w`. -/
theorem Step5TuplesW.LookupW.entryTime_not_mono_wordSize :
    Step5TuplesW.LookupW.entryTime (n := 1) (n' := 0) 4 [] [] (([fun _ => 4], []), none) <
      Step5TuplesW.LookupW.entryTime (n := 1) (n' := 0) 2 [] [] (([fun _ => 4], []), none) := by
  decide

/-- `Step5TuplesW.LookupW.loopTime w Y Y' ans` (the walk over the stored answers) is antitone in
the word size `w`, by induction on the answers. -/
@[gcongr] theorem Step5TuplesW.LookupW.loopTime_anti {n n' : ℕ} {Y : List (Algorithm.Vec n)}
    {Y' : List (Algorithm.Vec n')} {ans : Algorithm.Step5CoAnswers n n'} {w w' : ℕ}
    (hw : w ≤ w') :
    Step5TuplesW.LookupW.loopTime w' Y Y' ans ≤ Step5TuplesW.LookupW.loopTime w Y Y' ans := by
  induction ans with
  | nil => exact le_rfl
  | cons e es ih =>
    have h := Step5TuplesW.LookupW.entryTime_anti (Y := Y) (Y' := Y') (e := e) hw
    show Step5TuplesW.LookupW.entryTime w' Y Y' e + 2 +
        (if e.1 = (Y, Y') then 2 else Step5TuplesW.LookupW.loopTime w' Y Y' es) ≤
      Step5TuplesW.LookupW.entryTime w Y Y' e + 2 +
        (if e.1 = (Y, Y') then 2 else Step5TuplesW.LookupW.loopTime w Y Y' es)
    split_ifs <;> omega

/-- `Step5TuplesW.LookupW.loopTime` is not monotone in the word size `w`. -/
theorem Step5TuplesW.LookupW.loopTime_not_mono_wordSize :
    Step5TuplesW.LookupW.loopTime (n := 1) (n' := 0) 4 [] [] [(([fun _ => 4], []), none)] <
      Step5TuplesW.LookupW.loopTime (n := 1) (n' := 0) 2 [] [] [(([fun _ => 4], []), none)] := by
  decide

/-- `Step5TuplesW.LookupW.time w Y Y' ans` (the lookup) is antitone in the word size `w`. -/
@[gcongr] theorem Step5TuplesW.LookupW.time_anti {n n' : ℕ} {Y : List (Algorithm.Vec n)}
    {Y' : List (Algorithm.Vec n')} {ans : Algorithm.Step5CoAnswers n n'} {w w' : ℕ}
    (hw : w ≤ w') :
    Step5TuplesW.LookupW.time w' Y Y' ans ≤ Step5TuplesW.LookupW.time w Y Y' ans := by
  unfold Step5TuplesW.LookupW.time
  gcongr

/-- `Step5TuplesW.LookupW.time` is not monotone in the word size `w`. -/
theorem Step5TuplesW.LookupW.time_not_mono_wordSize :
    Step5TuplesW.LookupW.time (n := 1) (n' := 0) 4 [] [] [(([fun _ => 4], []), none)] <
      Step5TuplesW.LookupW.time (n := 1) (n' := 0) 2 [] [] [(([fun _ => 4], []), none)] := by
  decide

/-! ### `WordRAM/Machine/Step5Tuples8.lean` -/

/-- `Step5TuplesW.PairCosetW.formsTime` is monotone in `β`, `ℓ`. The word size `w` is fixed: the
cost is antitone in `w` (digit counts `ratDigits w`; `formsTime_anti`,
`formsTime_not_mono_wordSize`). -/
@[gcongr] theorem Step5TuplesW.PairCosetW.formsTime_mono {n n' w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {z : Algorithm.Vec n} {z' : Algorithm.Vec n'} {β β₂ ℓ ℓ₂ : ℕ}
    (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    Step5TuplesW.PairCosetW.formsTime w β ℓ G G' z z' ≤
      Step5TuplesW.PairCosetW.formsTime w β₂ ℓ₂ G G' z z' := by
  unfold Step5TuplesW.PairCosetW.formsTime; gcongr

/-- `Step5TuplesW.PairCosetW.formsTime` is antitone in the word size `w` and monotone in `β`,
`ℓ`. -/
@[gcongr] theorem Step5TuplesW.PairCosetW.formsTime_anti {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {w w' β β' ℓ ℓ' : ℕ} (hw : w ≤ w') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    Step5TuplesW.PairCosetW.formsTime w' β ℓ G G' z z' ≤
      Step5TuplesW.PairCosetW.formsTime w β' ℓ' G G' z z' := by
  unfold Step5TuplesW.PairCosetW.formsTime
  gcongr

/-- `Step5TuplesW.PairCosetW.formsTime` is not monotone in the word size `w`: for `G = (4)`,
`z = (1)` and the empty `G'`, `z'`, the squared norm `4` has fewer digits at `w = 4` than at
`w = 2`. -/
theorem Step5TuplesW.PairCosetW.formsTime_not_mono_wordSize :
    Step5TuplesW.PairCosetW.formsTime 4 0 0 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) (fun _ => 1) (fun _ => 0) <
      Step5TuplesW.PairCosetW.formsTime 2 0 0 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) (fun _ => 1) (fun _ => 0) := by
  have e₁ : Algorithm.form (fun _ _ : Fin 1 => (4 : ℚ)) (fun _ => 1) (fun _ => 1) = 4 := by
    simp [Algorithm.form, Matrix.mulVec, dotProduct]
  have e₂ : Algorithm.form (fun _ _ : Fin 0 => (0 : ℚ)) (fun _ => 0) (fun _ => 0) = 0 := by
    simp [Algorithm.form, Matrix.mulVec, dotProduct]
  unfold Step5TuplesW.PairCosetW.formsTime
  rw [e₁, e₂]
  decide

/-- `Step5TuplesW.PairCosetW.time` is monotone in `β`, `ℓ`. The word size `w` is fixed: the cost is
antitone in `w` (digit counts `ratDigits w`; `time_anti`, `time_not_mono_wordSize`). -/
@[gcongr] theorem Step5TuplesW.PairCosetW.time_mono {n n' w : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {z : Algorithm.Vec n} {z' : Algorithm.Vec n'} {β β₂ ℓ ℓ₂ : ℕ}
    (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    Step5TuplesW.PairCosetW.time w β ℓ G G' z z' ≤
      Step5TuplesW.PairCosetW.time w β₂ ℓ₂ G G' z z' := by
  unfold Step5TuplesW.PairCosetW.time; gcongr

/-- `Step5TuplesW.PairCosetW.time` is antitone in the word size `w` and monotone in `β`, `ℓ`. -/
@[gcongr] theorem Step5TuplesW.PairCosetW.time_anti {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {z : Algorithm.Vec n}
    {z' : Algorithm.Vec n'} {w w' β β' ℓ ℓ' : ℕ} (hw : w ≤ w') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    Step5TuplesW.PairCosetW.time w' β ℓ G G' z z' ≤
      Step5TuplesW.PairCosetW.time w β' ℓ' G G' z z' := by
  unfold Step5TuplesW.PairCosetW.time
  gcongr

/-- `Step5TuplesW.PairCosetW.time` is not monotone in the word size `w`
(`Step5TuplesW.PairCosetW.formsTime_not_mono_wordSize`). -/
theorem Step5TuplesW.PairCosetW.time_not_mono_wordSize :
    Step5TuplesW.PairCosetW.time 4 0 0 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) (fun _ => 1) (fun _ => 0) <
      Step5TuplesW.PairCosetW.time 2 0 0 (fun _ _ : Fin 1 => (4 : ℚ))
        (fun _ _ : Fin 0 => (0 : ℚ)) (fun _ => 1) (fun _ => 0) := by
  have := Step5TuplesW.PairCosetW.formsTime_not_mono_wordSize
  unfold Step5TuplesW.PairCosetW.time
  omega

end SingleExponentialLIP.WordRAM
