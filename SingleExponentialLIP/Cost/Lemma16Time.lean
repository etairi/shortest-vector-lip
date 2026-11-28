import SingleExponentialLIP.WordRAM.Linear.Lemma16WFinal
import SingleExponentialLIP.Cost.BSBounds3
import SingleExponentialLIP.Cost.PointFilterClosedSizes
import SingleExponentialLIP.Cost.PointFilterClosedOuter

/-!
# Lemma 16 on the word RAM: the states of the loop that occur (Level F)

The word-RAM code of Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* (*A balanced subspace with a small orbit*, Section 5.1;
`Lemma16CodeW.program K SC TC`, `WordRAM/Linear/Lemma16WCode.lean`) runs the loop `LoopW.loop SC TC`
of halving steps (Lemma 14) from Lemma 10's first-order state. Its instruction bound charges the
loop at `LoopW.loopTime`, defined by the recursion of `loopD`: the halving-step code `SC` and the
product of the transversals at every state with at least two symbols, and the terminal code at the
last state. This file characterizes, at Level F, the states at which these costs are charged, so
that they can be bounded by the sizes of the input. No numbered statement of the paper is proved
here; the facts are those of the proof of Lemma 16 (`loopF_spec`, `loopF_ok`).

## Main definitions

* **`LoopOcc M FO P16 O15 O11 O6 OL S n D tr`**: the states `(fuel, first-order state, accumulated
  transversal)` of the loop that occur, from `(m₀ + 1, initData, T)` (Lemma 10) along the halving
  steps that continue (`halvingStepD … = .next D' tr'`, at least two symbols).
* **`StateFacts M P16 O15 O11 O6 OL Q S D`**: the facts at such a state that the costs need: the
  invariant (21) (`StateInv`, so the generators are integral isometries of `Q`, with entries bounded
  through `isoBits`), `⟨D.gens⟩ ≤ ⟨S⟩`, at most `m₀ ≤ 17 d` symbols, at most `m₀ + 1` halvings in
  the chain, at most `3^d · 3^d` generators (at most `2 d²` after a halving: a pruned list), the
  equations of heights at most `bsR1 d (isoBits d (matBits Q))` (`Cost/BSBounds2.lean`) and at most
  `2 d` equations per halving.
* `LoopFacts … C Q S n D tr`: `StateFacts` with the fuel (`m ≤ n`, `n + |chain| = m₀ + 1`) and the
  transversal (in `⟨S⟩`, `|tr| 2^{e(m)} ≤ 2^{24 d} 2^{e(m₀)}` for the exponent budget
  `e = expRest C d` of `loopF_spec`).
* **`StepTimeLe SC w Q S BS`**: the hypothesis on the halving-step code: `SC.time w Q S D ≤ BS` at
  every state that occurs with fuel at least one and at least two symbols.

## Main results

* `halvingStepD_next_shape`: a continuing halving step extends the chain by one bit, appends at
  most `2 d` equations and returns pruned generators (`matPrune`).
* **`LoopOcc.facts`**: the states that occur satisfy `LoopFacts`, for `Q` positive definite,
  isometric `S` and `d ≥ 2`, assuming [KP89], a Jordan constant `C`, [HM16], [GK00], [Rob24]
  (Lemmas 10 and 14 at Level F: `lemma10F_spec`, `halvingStepF_spec`; heights:
  `stepOK_halvingStepF`).
* `LoopFacts.length_tr_le`: `|tr| ≤ 2^{cOf C · d}`; `length_stepTr_le`: the transversal of a
  halving step has at most `2^{cOf C · d}` elements; `length_stabF_terminal_le`: at a terminal state
  (at most one symbol) the orbit of the basis of `T` has at most `2 d²` points (`terminalF_spec`).
* `vecsBits_le_of_rowsLe`, `vecsBits_eqsBasis_le`, `length_eqsBasis_le`: the bit lengths and the
  number of the equations and of their kernel basis.
* `StateFacts.m_le_mul` (at most `17 d` symbols), `StateFacts.intMatBits_gens_le` (generator
  entries of at most `isoBits d (matBits Q) + 2` bits), `StateFacts.digitLen_le` (elements of
  `⟨D.gens⟩` with entries of at most `isoLQ Q` digits).
* **`stepTimeLe_of_facts`**: `StepTimeLe` from a bound of the step code at every state meeting
  `StateFacts` with at least two symbols (the form in which an implementation of `SC` provides it).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16Time

open Algorithm Algorithm.BalancedSplitF Algorithm.PairStabilizer Lemma16W PointFilterW.Heights

variable {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {d : ℕ}

/-! ### The states that occur -/

/-- **The states of Lemma 16's loop that occur** (fuel, first-order state, accumulated
transversal): the initial state `(m₀ + 1, initData, T)` of `Lemma16CodeW.mainC` (Lemma 10's degree
`m₀`, its subgroup `J`, the empty chain, no equations, its transversal `T` of `G/J`), and the state
after a halving step that continues (fuel `n + 1`, at least two symbols,
`halvingStepD … = .next D' tr'`). These are the states at which `LoopW.loopTime` charges an
iteration. -/
inductive LoopOcc (M : MembershipOracle) (FO : FactorOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (S : List (GL (Fin d) ℤ)) :
    ℕ → HData d → List (GL (Fin d) ℤ) → Prop
  /-- The initial state. -/
  | init : LoopOcc M FO P16 O15 O11 O6 OL S ((Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1)
      (initData M P16 O15 O11 O6 OL S) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
  /-- The state after a halving step that continues. -/
  | step {n : ℕ} {D D' : HData d} {tr tr' : List (GL (Fin d) ℤ)} :
      LoopOcc M FO P16 O15 O11 O6 OL S (n + 1) D tr →
      2 ≤ (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 →
      halvingStepD M FO (rho0 M P16 O15 O11 O6 OL S) D = .next D' tr' →
      LoopOcc M FO P16 O15 O11 O6 OL S n D' (prodTransversal tr tr')

/-- **The Level-F facts at a state of the loop that occurs** (for `Q` positive definite with
isometric generators `S` of `G`, `d ≥ 2`; `LoopOcc.facts`), with `m₀ = (lemma10F … S).m` the degree
of Lemma 10's action: the invariant (21), `⟨D.gens⟩ ≤ ⟨S⟩`, at most `m₀ ≤ 17 d` symbols, at most
`m₀ + 1` halvings in the chain, at most `3^d · 3^d` generators (at most `2 d²` after a halving),
equations of heights at most `bsR1 d (isoBits d (matBits Q))`, at most `2 d` equations per
halving. -/
structure StateFacts (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ))
    (D : HData d) : Prop where
  /-- The invariant (21) (`StateInv`): the generators are integral isometries of `Q`, the symbol
  action is multiplicative on `Γ`, `T` is `Γ`-invariant with `dim T > 2d/3`, and `F` is a field. -/
  inv : StateInv Q (D.toHState (rho0 M P16 O15 O11 O6 OL S))
  /-- `Γ ≤ G`. -/
  le : closureList D.gens ≤ closureList S
  /-- At most `m₀` symbols. -/
  m_le : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤
    (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m
  /-- `m₀ ≤ 17 d` (Lemma 10). -/
  m₀_le : (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ≤ 17 * d
  /-- At most `m₀ + 1` halvings in the chain. -/
  bits_le : D.bits.length ≤ (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1
  /-- At most `3^d · 3^d` generators. -/
  gens_le : D.gens.length ≤ 3 ^ d * 3 ^ d
  /-- After a halving, at most `2 d²` generators (a pruned list of isometries, Lemma 8). -/
  gens_pruned : D.bits ≠ [] → D.gens.length ≤ 2 * (d * d)
  /-- The equations of `T` have heights at most `bsR1 d (isoBits d (matBits Q))`. -/
  rows : BSBounds.RowsLe (BSBounds.bsR1 d (IntBoundW.isoBits d (matBits Q))) D.eqs
  /-- At most `2 d` equations per halving. -/
  eqs_le : D.eqs.length ≤ 2 * d * D.bits.length

/-- **The Level-F facts at a state of the loop that occurs, with the fuel and the transversal**:
`StateFacts`, at most `n` symbols at fuel `n`, `n + |chain| = m₀ + 1`, the transversal in `⟨S⟩`
and `|tr| 2^{e(m)} ≤ 2^{24 d} 2^{e(m₀)}` for the exponent budget `e = expRest C d` of the loop
(`loopF_spec`). -/
structure LoopFacts (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (C : ℕ) (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) (n : ℕ) (D : HData d) (tr : List (GL (Fin d) ℤ)) : Prop where
  /-- The facts about the state. -/
  st : StateFacts M P16 O15 O11 O6 OL Q S D
  /-- At most `n` symbols at fuel `n`. -/
  m_le_fuel : (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ n
  /-- The fuel and the chain. -/
  fuel_add : n + D.bits.length = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m + 1
  /-- The transversal lies in `G`. -/
  tr_mem : ∀ t ∈ tr, t ∈ closureList S
  /-- The length of the transversal, against the exponent budget. -/
  tr_len : tr.length * 2 ^ expRest C d (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤
    2 ^ (24 * d) * 2 ^ expRest C d (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m

/-! ### The shape of a continuing halving step -/

/-- **A continuing halving step** (`halvingStepD … = .next D' tr'`) extends the chain by one bit,
appends at most `2 d` equations (the rows of one or two `d × d` matrices `sumMat`) and returns the
generators of a stabilizer computed by `stabF`, a pruned list (`matPrune M []`). -/
theorem halvingStepD_next_shape {s₀ : SymAct d} {D D' : HData d} {tr' : List (GL (Fin d) ℤ)}
    (h : halvingStepD M FO s₀ D = .next D' tr') :
    (∃ b, D'.bits = D.bits ++ [b]) ∧ D'.eqs.length ≤ D.eqs.length + 2 * d ∧
      ∃ xs, D'.gens = matPrune M [] xs := by
  unfold halvingStepD at h
  dsimp only at h
  split at h
  · cases h
  · unfold homStepD at h
    dsimp only at h
    split_ifs at h
    · cases h
      refine ⟨⟨true, rfl⟩, ?_, ⟨_, rfl⟩⟩
      simp only [List.length_append, rowsOf, List.length_ofFn]
      omega
    · split at h
      · cases h
      · cases h
        refine ⟨⟨false, rfl⟩, ?_, ⟨_, rfl⟩⟩
        simp only [List.length_append, rowsOf, List.length_ofFn]
        omega

/-! ### Arithmetic -/

/-- `2 d ≤ 3^d`. -/
theorem two_mul_le_three_pow : ∀ d : ℕ, 2 * d ≤ 3 ^ d
  | 0 => by norm_num
  | d + 1 => by
    have := two_mul_le_three_pow d
    have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

/-- `2 d² ≤ 3^d · 3^d`. -/
theorem two_mul_sq_le_three_pow_mul (d : ℕ) : 2 * (d * d) ≤ 3 ^ d * 3 ^ d := by
  have h₁ := two_mul_le_three_pow d
  have h₂ : d ≤ 3 ^ d := by omega
  calc 2 * (d * d) = (2 * d) * d := by ring
    _ ≤ 3 ^ d * 3 ^ d := Nat.mul_le_mul h₁ h₂

/-- `⌊log₂ 3^{d²}⌋ ≤ 2 d²`. -/
theorem log_three_pow_sq_le (d : ℕ) : Nat.log 2 (3 ^ (d * d)) ≤ 2 * (d * d) := by
  have h : 3 ^ (d * d) ≤ 2 ^ (2 * (d * d)) :=
    calc 3 ^ (d * d) ≤ 4 ^ (d * d) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (d * d)) := by rw [pow_mul 2 2 (d * d)]; norm_num
  calc Nat.log 2 (3 ^ (d * d)) ≤ Nat.log 2 (2 ^ (2 * (d * d))) := Nat.log_mono_right h
    _ = 2 * (d * d) := Nat.log_pow (by norm_num) _

/-- The exponent budget of a state with at most `m₀ ≤ 17 d` symbols fits `cOf C · d`. -/
theorem expRest_le_cOf (C : ℕ) {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ 17 * d) :
    24 * d + expRest C d m ≤ cOf C * d :=
  (Nat.add_le_add_left (expRest_mono C d hm) _).trans (final_exp_le C hd)

/-! ### The facts at the states that occur -/

section Facts

variable (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C) (hHM : HalasiMaroti)
  (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound) {Q : Matrix (Fin d) (Fin d) ℚ}
  (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) (hd : 2 ≤ d)

include hKP hC hHM hGK hRob hQ hS hd in
/-- **The states of the loop that occur satisfy `LoopFacts`** (for `Q` positive definite, isometric
`S`, `d ≥ 2`; [KP89], a Jordan constant `C`, [HM16], [GK00], [Rob24]): at the initial state by
Lemma 10 (`lemma10F_spec`, `stateInv_init`); along a continuing halving step by Lemma 14
(`halvingStepF_spec`: the invariant, at most `⌈m/2⌉` symbols, `Γ' ≤ Γ`, a transversal of length at
most `2^{(C+21) L(m, d)}`, against the budget by `step_le_expRest`), the heights of the new
equations (`stepOK_halvingStepF`, `ht_rowsOf_sumMat_le`) and the shape of the step
(`halvingStepD_next_shape`; pruned generators by `answerHt_length_matPrune_le`). -/
theorem LoopOcc.facts {n : ℕ} {D : HData d} {tr : List (GL (Fin d) ℤ)}
    (h : LoopOcc M FO P16 O15 O11 O6 OL S n D tr) :
    LoopFacts M P16 O15 O11 O6 OL C Q S n D tr := by
  have hL := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS
  have hrow : ∀ gens : List (GL (Fin d) ℤ), (∀ g ∈ gens, IsQIsometry Q g) → ∀ I,
      BSBounds.RowsLe (BSBounds.bsR1 d (IntBoundW.isoBits d (matBits Q)))
        (rowsOf (sumMat FO (gens.map rm) I)) :=
    fun _ hgens I => BSBounds.ht_rowsOf_sumMat_le FO hQ (Lemma16W.ht_le_matBits Q) hgens I
  induction h with
  | init =>
    refine ⟨⟨Lemma16CodeW.stateInv_init hHM hGK hRob (by omega) hQ hS,
      (Subgroup.closure_le _).2 fun g hg => hL.gens_mem g hg, le_rfl, hL.m_le,
      by simp [initData], PointFilterClosed.length_lemma10F_gens_le S,
      fun h => absurd rfl h, BSBounds.rowsLe_nil _, by simp [initData]⟩,
      Nat.le_succ _, by simp [initData], hL.T_mem, Nat.mul_le_mul_right _ hL.T_length⟩
  | @step n D D' tr tr' _ hm hout ih =>
    obtain ⟨st, hmf, hfa, htrm, htrl⟩ := ih
    have hspec : StepSpec Q (closureList (D.toHState (rho0 M P16 O15 O11 O6 OL S)).gens)
        (D.toHState (rho0 M P16 O15 O11 O6 OL S)).m C
        (StepOut.next (D'.toHState (rho0 M P16 O15 O11 O6 OL S)) tr') := by
      have := halvingStepF_spec hKP hC M FO hQ st.inv
      rwa [halvingStepF_eq, hout] at this
    obtain ⟨hinv', hm', hle', htr', hlen'⟩ := hspec
    have hok : BSBounds.StepOK Q M (BSBounds.bsR1 d (IntBoundW.isoBits d (matBits Q)))
        (StepOut.next (D'.toHState (rho0 M P16 O15 O11 O6 OL S)) tr') := by
      have := BSBounds.stepOK_halvingStepF M FO hQ hrow st.inv.iso st.rows
      rwa [halvingStepF_eq, hout] at this
    obtain ⟨⟨b, hb⟩, heqs, xs, hxs⟩ := halvingStepD_next_shape hout
    have hm'' : (symChain (rho0 M P16 O15 O11 O6 OL S) D'.bits).1 ≤
        ((symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 + 1) / 2 := hm'
    have hblen : D'.bits.length = D.bits.length + 1 := by rw [hb, List.length_append]; rfl
    have hgens : D'.gens.length ≤ 2 * (d * d) := by
      have hiso : ∀ x ∈ matPrune M [] xs, IsQIsometry Q x := by
        rw [← hxs]
        exact hinv'.iso
      rw [hxs]
      exact (answerHt_length_matPrune_le M hQ xs hiso).trans (log_three_pow_sq_le d)
    have hbud := step_le_expRest C d hm hm''
    refine ⟨⟨hinv', hle'.trans st.le, by have := st.m_le; omega, st.m₀_le, by omega,
      hgens.trans (two_mul_sq_le_three_pow_mul d), fun _ => hgens, hok.2, ?_⟩, by omega, by omega,
      LoopW.mem_of_mem_prodTransversal htrm fun t ht => st.le (htr'.1 t ht), ?_⟩
    · rw [hblen, Nat.mul_succ]
      have := st.eqs_le
      omega
    · rw [length_prodTransversal]
      calc tr.length * tr'.length *
            2 ^ expRest C d (symChain (rho0 M P16 O15 O11 O6 OL S) D'.bits).1 ≤
          tr.length * 2 ^ ((C + 21) * halvingL (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 d) *
            2 ^ expRest C d (symChain (rho0 M P16 O15 O11 O6 OL S) D'.bits).1 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen')
        _ = tr.length *
            2 ^ ((C + 21) * halvingL (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 d +
              expRest C d (symChain (rho0 M P16 O15 O11 O6 OL S) D'.bits).1) := by
            rw [pow_add, Nat.mul_assoc]
        _ ≤ tr.length * 2 ^ expRest C d (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hbud)
        _ ≤ _ := htrl

end Facts

/-! ### Consequences -/

/-- **The accumulated transversal has at most `2^{cOf C · d}` elements** at a state that occurs
(`d ≥ 1`). -/
theorem LoopFacts.length_tr_le {C : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}
    {n : ℕ} {D : HData d} {tr : List (GL (Fin d) ℤ)} (hd : 1 ≤ d)
    (h : LoopFacts M P16 O15 O11 O6 OL C Q S n D tr) : tr.length ≤ 2 ^ (cOf C * d) := by
  have h₁ : tr.length ≤ tr.length *
      2 ^ expRest C d (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  calc tr.length ≤ 2 ^ (24 * d) * 2 ^ expRest C d (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m :=
        h₁.trans h.tr_len
    _ = 2 ^ (24 * d + expRest C d (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m) :=
        (pow_add _ _ _).symm
    _ ≤ 2 ^ (cOf C * d) := Nat.pow_le_pow_right (by norm_num) (expRest_le_cOf C hd h.st.m₀_le)

/-- The transversal of an outcome of a halving step. -/
def stepTr : StepOutD d → List (GL (Fin d) ℤ)
  | .balanced _ tr _ => tr
  | .next _ tr => tr

/-- **The transversal of a halving step has at most `2^{cOf C · d}` elements** at a state with at
most `17 d` symbols satisfying (21) (`halvingStepF_spec`; the budget by `balanced_le_expRest`). -/
theorem length_stepTr_le (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hd : 1 ≤ d) {s₀ : SymAct d} {D : HData d}
    (hinv : StateInv Q (D.toHState s₀)) (hm : (symChain s₀ D.bits).1 ≤ 17 * d) :
    (stepTr (halvingStepD M FO s₀ D)).length ≤ 2 ^ (cOf C * d) := by
  have hspec := halvingStepF_spec hKP hC M FO hQ hinv
  rw [halvingStepF_eq] at hspec
  have hb : (C + 21) * halvingL (symChain s₀ D.bits).1 d ≤ cOf C * d := by
    have h₁ := balanced_le_expRest C d (symChain s₀ D.bits).1
    have h₂ := expRest_le_cOf C hd hm
    have h₃ : (C + 21) * halvingL (symChain s₀ D.bits).1 d ≤
        (C + 21) * (halvingL (symChain s₀ D.bits).1 d + d) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  have hb' : (C + 21) * (halvingL (symChain s₀ D.bits).1 d + d) ≤ cOf C * d := by
    have h₁ := balanced_le_expRest C d (symChain s₀ D.bits).1
    have h₂ := expRest_le_cOf C hd hm
    omega
  revert hspec
  cases halvingStepD M FO s₀ D with
  | balanced H tr S' =>
    intro hspec
    exact hspec.2.2.2.1.trans (Nat.pow_le_pow_right (by norm_num) hb')
  | next D' tr =>
    intro hspec
    exact hspec.2.2.2.2.trans (Nat.pow_le_pow_right (by norm_num) hb)

/-- **The orbit of the basis of `T` at a terminal state** (at most one symbol, (21)) has at most
`2 d²` points: the kernel of the action on `T` has index `|ρ(Γ)| ≤ 2 [F : ℚ]² ≤ 2 d²`
(`terminalF_spec` with the trivial transversal `[1]`). -/
theorem length_stabF_terminal_le {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (hd : 2 ≤ d)
    {s₀ : SymAct d} {D : HData d} (hinv : StateInv Q (D.toHState s₀))
    (hm : (symChain s₀ D.bits).1 ≤ 1) :
    (stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).2.length ≤ 2 * d ^ 2 := by
  have htr1 : IsLeftTransversal (closureList D.gens) (closureList D.gens)
      [(1 : GL (Fin d) ℤ)] := by
    refine ⟨fun t ht => ?_, fun g hg => ⟨1, List.mem_singleton_self _, g, hg, (one_mul g).symm⟩,
      fun t ht t' ht' _ => ?_⟩
    · rw [List.mem_singleton] at ht
      rw [ht]
      exact Subgroup.one_mem _
    · rw [List.mem_singleton] at ht ht'
      rw [ht, ht']
  have h := (terminalF_spec M hQ hinv hm hd le_rfl htr1 (B := 1) (by simp)).2.2.2.1
  rw [terminalF_eq] at h
  have e : (prodTransversal [(1 : GL (Fin d) ℤ)]
      (stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).2).length =
      (stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).2.length := by
    rw [length_prodTransversal, List.length_singleton, one_mul]
  have h' : (prodTransversal [(1 : GL (Fin d) ℤ)]
      (stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).2).length ≤
      1 * (2 * d ^ 2) := h
  rw [e, one_mul] at h'
  exact h'

/-- **The orbit list of the terminal code is the transversal of `stabF`** (`stabF_snd_enc`). -/
theorem orbLen_eq (M : MembershipOracle) (D : HData d) :
    TermW.orbLen D =
      (stabF M D.gens vecAct (fun a b => decide (a = b)) (eqsBasis D.eqs)).2.length := by
  rw [HalvingToolsW.stabF_snd_enc, List.length_map]

/-- Equations of heights at most `R` have at most `2 R` bits. -/
theorem vecsBits_le_of_rowsLe {R : ℕ} {eqs : List (Vec d)} (h : BSBounds.RowsLe R eqs) :
    vecsBits eqs ≤ 2 * R :=
  PointFilterClosed.lmax_le_of fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    exact PointFilterClosed.vecBits_le_of fun i =>
      (GramRealizeW.ratBits_le_two_mul_ht _).trans (by have := h v hv i; omega)

/-- **The kernel basis of equations of heights at most `R`** has at most `2 bsS1 d R` bits
(`ht_eqsBasis_le`). -/
theorem vecsBits_eqsBasis_le {R : ℕ} {eqs : List (Vec d)} (h : BSBounds.RowsLe R eqs) :
    vecsBits (eqsBasis eqs) ≤ 2 * BSBounds.bsS1 d R :=
  vecsBits_le_of_rowsLe fun s hs i => BSBounds.ht_eqsBasis_le h s hs i

/-- The kernel basis has at most `d` vectors. -/
theorem length_eqsBasis_le (eqs : List (Vec d)) : (eqsBasis eqs).length ≤ d := by
  rw [length_eqsBasis]
  exact (Submodule.finrank_le _).trans (by simp)

/-- At a state meeting `StateFacts`, at most `17 d` symbols. -/
theorem StateFacts.m_le_mul {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}
    {D : HData d} (h : StateFacts M P16 O15 O11 O6 OL Q S D) :
    (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 ≤ 17 * d :=
  h.m_le.trans h.m₀_le

/-- **The generators through `isoBits`**: at a state meeting `StateFacts`, for `Q` positive
definite, every generator has entries of at most `isoBits d (matBits Q) + 2` bits (Lemma 8,
Eq. (20)). -/
theorem StateFacts.intMatBits_gens_le {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} {D : HData d} (h : StateFacts M P16 O15 O11 O6 OL Q S D) :
    ∀ g ∈ D.gens, intMatBits g.1 ≤ IntBoundW.isoBits d (matBits Q) + 2 :=
  fun g hg => PointFilterClosed.intMatBits_le_of_mem_aut hQ (h.inv.iso g hg)

/-- **The digits of the group elements**: at a state meeting `StateFacts`, for `Q` positive definite
and isometric `S`, every element of `⟨D.gens⟩` has entries of at most `isoLQ Q` digits. -/
theorem StateFacts.digitLen_le {w : ℕ} (hw : 2 ≤ w) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) {D : HData d}
    (h : StateFacts M P16 O15 O11 O6 OL Q S D) :
    ∀ g ∈ closureList D.gens, ∀ r c, digitLen w (g.1 r c).natAbs ≤ Lemma16CodeW.isoLQ Q :=
  fun g hg => Lemma16CodeW.digitLen_le_isoLQ hw hQ hS g (h.le hg)

/-! ### The hypothesis on the halving step -/

/-- **The time of the halving-step code at the states that occur is at most `BS`**: at every state
of the loop that occurs with fuel at least one and at least two symbols (exactly the states at which
`LoopW.loopTime` charges `SC.time`). -/
def StepTimeLe (SC : StepCode M FO P16 O15 O11 O6 OL) (w : ℕ) (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)) (BS : ℕ) : Prop :=
  ∀ (n : ℕ) (D : HData d) (tr : List (GL (Fin d) ℤ)),
    LoopOcc M FO P16 O15 O11 O6 OL S (n + 1) D tr →
    2 ≤ (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 → SC.time w Q S D ≤ BS

/-- **`StepTimeLe` from the facts**: a bound of the step code at every state meeting `StateFacts`
with at least two symbols gives `StepTimeLe` (for `Q` positive definite, isometric `S`, `d ≥ 2`;
[KP89], a Jordan constant `C`, [HM16], [GK00], [Rob24]). -/
theorem stepTimeLe_of_facts (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) (hd : 2 ≤ d) {SC : StepCode M FO P16 O15 O11 O6 OL}
    {w BS : ℕ}
    (h : ∀ D : HData d, StateFacts M P16 O15 O11 O6 OL Q S D →
      2 ≤ (symChain (rho0 M P16 O15 O11 O6 OL S) D.bits).1 → SC.time w Q S D ≤ BS) :
    StepTimeLe SC w Q S BS :=
  fun _ _ _ hocc hm => h _ (hocc.facts hKP hC hHM hGK hRob hQ hS hd).st hm

/-- A larger bound. -/
theorem StepTimeLe.mono {SC : StepCode M FO P16 O15 O11 O6 OL} {w : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {BS BS' : ℕ}
    (h : StepTimeLe SC w Q S BS) (hle : BS ≤ BS') : StepTimeLe SC w Q S BS' :=
  fun n D tr hocc hm => (h n D tr hocc hm).trans hle

end SingleExponentialLIP.WordRAM.Lemma16Time
