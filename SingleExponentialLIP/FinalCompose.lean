import SingleExponentialLIP.Cost.FinalCost
import SingleExponentialLIP.Cost.Step4Closed
import SingleExponentialLIP.Cost.Step5Closed
import SingleExponentialLIP.Cost.PointFilterClosedTailLattice
import SingleExponentialLIP.Cost.PointFilterClosedTailStep5
import SingleExponentialLIP.WordRAM.Machine.AsmCoW8
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples11

/-!
# The final theorem from the assembly time and the heights of Step 5

`Final.lean` reduces Theorem 1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* on the word RAM (`CompactLatticeIsomorphismTheorem`) to the cited results
`h : CitedResults` and the remaining codes `RemainingCodes h`, and `Cost/FinalCost.lean` reduces
the cost part of the latter to a bound on the executed transitions of the driver (Theorem 3). This
file composes the integrated pieces and checks that their interfaces fit: given the seven phase
routines `Φ` of the assembly of Lemma 18 (`AsmCoW.Phases`), **only two hypotheses remain**,

* `hBA`: the assembly code `AsmCoW.assemblyCodeOfPhases Φ` runs in
  `2^{E (n + n' + c + 1)} (b₀ + 1)^E` instructions at the instances of Lemma 18 that occur
  (`Step4Bounds.AsmTimeLe`, `c = h.SO.c`, `b₀ = a.entryHt = b + 1`), and
* `h5`: Lemma 20 for the internal cosets of Step 5 (the Level-F hypotheses
  `Step5Bounds.Step5CosetHts` and `Step5Bounds.Step5TableHts`) at a rank bound `d ≤ n` and bounds
  `m`, `hh`, `FH`, `mP`, `βP` of the same single-exponential form,

each with one exponent `E` for all instances with `n = n'` and positive definite Gram matrices (and
all widths `w ≥ 2` for `hBA`). The point filter needs no hypothesis: its closed forms are
`Cost/PointFilterClosedTailLattice.lean` (lattice step, Step 3, Step 4) and
`Cost/PointFilterClosedTailStep5.lean` (Step 5).

## The composition

1. **The codes.** `step4Codes h Φ = ⟨h.CH, h.P, assemblyCodeOfPhases Φ⟩` (`Step4CoW.Codes`); the
   Step 4 code on the instance `a` is `Step4CoW.coRepTransitionCode a.G a.G' (step4Codes h Φ)`,
   whose argument representation is that of the shell step (`arg4` by
   `Step4CoW.transitionCode_argAt`, an `Iff.rfl`) and whose code part is
   `Step4CoW.step4Data (step4Codes h Φ)` on every instance (`Step4CoW.codeData_transitionCode`,
   `rfl`); `stepCodes h Φ = StepCodes.ofStep4 …` adds the implemented Step 5 routines.
2. **`SubTimeLe`** (`transitionBound_parts`): the Step 4 fields from
   `Step4Bounds.start4_le_closedForm`, `Step4Bounds.resume4_le_closedForm` with the point filter
   bound `pfAllPB` of `shellPointFilterTimeLe_P` and the assembly bound `BA`; the Step 5 fields from
   `Step5Bounds.subTimeLe_ofStep4_full` with the point filter bound `step5PB` of
   `step5PointFilterTimeLe_P`. Then every executed transition is bounded by
   `PointFilterClosed.lipCode_transition_le_P`, and the Step 5 bound is put in closed form by
   `Step5Bounds.step5Bound_heights_le_of_le` (the rank bound `d ≤ n`).
3. **The closed form** (`step5PB_closedForm`, `compose_arith`, `transitionBound_closedForm`): the
   point filter's Step 5 bound `step5PB` at the arguments of Step 5 is single-exponential when
   `d ≤ n` and `m`, `hh` are (`polyB_seSz_step5PB`, the growth classes of `Cost/PolyB.lean`, and
   the monotonicity `step5PB_le_of_coset_le`), and all terms combine into
   `2^{E₀ (n + n' + c + 1)} (b₀ + 1)^{E₀}` with one exponent `E₀` (`composeExp`) that depends only
   on the constants of the cited codes (through `h`) and on the exponents of `hBA`, `h5`.
4. **The cost bound** `costBound_of_parts` (`costBound_of_entryHtBound`) and the final theorem
   **`compactLatticeIsomorphismTheorem_of_parts`** (`compactLatticeIsomorphismTheorem_of_cited`
   with `RemainingCodes` built from `stepCodes h Φ`). Its program is
   `TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P D4 D5` with
   `D4 = step4Data (step4Codes h Φ)` and `D5 = (stepCodes h Φ).D5` (`program_eq_of_parts`, `rfl`;
   `stepCodes_D5`), built from the cited codes, the point filter code, the code parts of the
   phases and the gluing codes only.

## Adapters

The uniform bounds of the cost analysis are stated for any height bound `b₀ ≥ 2` of the entries of
`G`, `G'`; the final theorem uses `b₀ = a.entryHt = b + 1` (`Cost/FinalCost.lean`). The adapters
`asmTimeLe_entryHt_of_forall` and `step5Hts_entryHt_of_forall` derive the two hypotheses in the
form of the final theorem from their versions for every such `b₀`.

## Findings

The integrated pieces fit: the composition needs no adapter beyond the specialization
`b₀ := a.entryHt` and the monotonicity of `step5PB` in its coset bounds
(`step5PB_le_of_coset_le`, missing from `Cost/PointFilterClosedTailStep5.lean`). The parameter `d`
of `Step5CosetHts`, `Step5TableHts` must be a **rank
bound** (`d ≤ n`: it occurs in an exponent, through the merge of Lemma 17 on `3^d` points and the
rank `2 d + n` of the point filter's arguments in Step 5), while `m`, `hh`, `FH`, `mP`, `βP` may
be single-exponential. No existing file is changed.
-/

namespace SingleExponentialLIP

namespace FinalCompose

open WordRAM Algorithm

/-! ### The codes of Steps 4 and 5 -/

section Codes

variable (h : CitedResults) (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))

/-- **The codes called by Step 4** in the final theorem: the cited [KB79] code `h.CH`, the point
filter code `h.P` (Corollary 1) and the assembly code of Lemma 18 built from the phases `Φ`. -/
noncomputable def step4Codes : Step4CoW.Codes h.BS h.PF h.MO h.O :=
  ⟨h.CH, h.P, AsmCoW.assemblyCodeOfPhases Φ⟩

/-- **The Step 4 code on the instance `a`**:
`Step4CoW.coRepTransitionCode a.G a.G' (step4Codes h Φ)`; the argument records written by the
shell step are its arguments (`Step4CoW.transitionCode_argAt`, an `Iff.rfl`). -/
noncomputable def step4Code (a : Instance) : Step4Code h a where
  T4 := Step4CoW.coRepTransitionCode a.G a.G' (step4Codes h Φ)
  arg4 := fun _ hA =>
    (Step4CoW.transitionCode_argAt (Step4CoW.compat_coRep a.G a.G') (step4Codes h Φ)).2 hA

/-- **Instance independence of Step 4**: on every instance, the code part of the Step 4 code is
`Step4CoW.step4Data (step4Codes h Φ)` (`Step4CoW.codeData_transitionCode`, `rfl`). -/
theorem codeData_step4Code (a : Instance) :
    TopLevelW.codeData (step4Code h Φ a).T4 = Step4CoW.step4Data (step4Codes h Φ) :=
  Step4CoW.codeData_transitionCode (Step4CoW.compat_coRep a.G a.G') (step4Codes h Φ)

/-- **The codes of Steps 4 and 5 of the final theorem** (`StepCodes.ofStep4`): the Step 4 codes
`step4Code h Φ` and the implemented routines of Step 5. -/
noncomputable def stepCodes : StepCodes h :=
  StepCodes.ofStep4 h (Step4CoW.step4Data (step4Codes h Φ)) (step4Code h Φ) (codeData_step4Code h Φ)

/-- The code part of Step 4 of `stepCodes h Φ`. -/
theorem stepCodes_D4 : (stepCodes h Φ).D4 = Step4CoW.step4Data (step4Codes h Φ) :=
  rfl

/-- The Step 4 code of `stepCodes h Φ` on the instance `a`. -/
theorem stepCodes_subCodes_T4 (a : Instance) :
    ((stepCodes h Φ).subCodes a).T4 = Step4CoW.coRepTransitionCode a.G a.G' (step4Codes h Φ) :=
  rfl

/-- The Step 5 code of `stepCodes h Φ` on the instance `a` (`StepCodes.ofStep4_subCodes_T5`). -/
theorem stepCodes_subCodes_T5 (a : Instance) :
    ((stepCodes h Φ).subCodes a).T5 = Step5TuplesW.step5CodeFull h.glueCodes a.G a.G' :=
  rfl

/-- **The code part of Step 5 of `stepCodes h Φ` depends only on the codes of the gluing**
(`StepCodes.D5_ofStep4`). -/
theorem stepCodes_D5 :
    (stepCodes h Φ).D5 =
      TopLevelW.codeData (Step5TriplesW.transitionCode TopLevelW.refRep_compat5
        (TopLevelW.refTuple h.PF h.MO (LatticeCoW.hermiteOf h.O)
          (Step5TuplesW.tupleDataOf
            (Step5TuplesW.tupDataOf h.glueCodes (Step5TuplesW.mtabData h.glueCodes))))) :=
  StepCodes.D5_ofStep4 h _ _ _

end Codes

/-! ### The point filter in Step 5 in closed form -/

section Step5PB

/-- The point filter's bound of Step 5 at the arguments of `Step5Bounds.subTimeLe_ofStep4_full`
(rank bounds `n`, `A = blockA n` points, height `shellHt`, the star lattice answers' bounds
`(n, 4^{n+1} + 2 n², answerHt)`), with both coset bounds `m`, `h₀` given by a polynomial function
`Y`, is polynomial in `seSz (c, n, n', b₀) = 2^{n + n' + c + 1} (b₀ + 1)`. -/
theorem polyB_seSz_step5PB (h : CitedResults) {Y : ℕ × ℕ × ℕ × ℕ → ℕ}
    (hY : PolyB PointFilterClosed.seSz Y) :
    PolyB PointFilterClosed.seSz (fun x : ℕ × ℕ × ℕ × ℕ =>
      PointFilterClosed.pfConst h * (2 ^ (3 * x.2.1) *
        PointFilterClosed.step5Sz x.2.1 x.2.2.1 (blockA x.2.1)
          (ShellStepBounds.shellHt x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.1 (Y x) (Y x) x.2.1
          (4 ^ (x.2.1 + 1) + 2 * (x.2.1 * x.2.1))
          (ShellStepBounds.answerHt x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.2.2) ^
        PointFilterClosed.pfExp h) := by
  have hn := PointFilterClosed.logB_seSz_n
  have hn' := PointFilterClosed.logB_seSz_n'
  have hc := PointFilterClosed.logB_seSz_c
  have hnP := PointFilterClosed.logB_seSz_n.polyB
  have hn'P := PointFilterClosed.logB_seSz_n'.polyB
  have hcP := PointFilterClosed.logB_seSz_c.polyB
  have hb := PointFilterClosed.polyB_seSz_b
  have hU := PointFilterClosed.polyB_seSz_lipCallHt
  unfold PointFilterClosed.step5Sz PointFilterClosed.pfSize PointFilterClosed.step5Ht blockA
    ShellStepBounds.shellHt ShellStepBounds.answerHt ShellStepBounds.shellT
  fun_prop

/-- **`step5PB` is monotone in the coset bounds** `m`, `h₀` (the number of generators and the
height of the cosets of the gluing steps): the adapter that lets the closed form be taken at a
common bound of `m` and `h₀`. -/
theorem step5PB_le_of_coset_le (h : CitedResults) {n n' A H d m m' h₀ h₀' dL mL hL b₀ : ℕ}
    (hm : m ≤ m') (hh₀ : h₀ ≤ h₀') :
    PointFilterClosed.step5PB h n n' A H d m h₀ dL mL hL b₀ ≤
      PointFilterClosed.step5PB h n n' A H d m' h₀' dL mL hL b₀ := by
  have hsz : PointFilterClosed.step5Sz n n' A H d m h₀ dL mL hL b₀ ≤
      PointFilterClosed.step5Sz n n' A H d m' h₀' dL mL hL b₀ := by
    unfold PointFilterClosed.step5Sz PointFilterClosed.pfSize PointFilterClosed.step5Ht
    omega
  unfold PointFilterClosed.step5PB
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsz) _)

/-- **The point filter's bound of Step 5 is single-exponential**: for every exponent `EH` there is
`E` such that, for a rank bound `d ≤ n` and coset bounds `m`, `h₀ ≤ 2^{EH (n + n' + c + 1)}
(b₀ + 1)^{EH}`, the bound `step5PB` of `PointFilterClosed.step5PointFilterTimeLe_P` at the
arguments of Step 5 is at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E`. -/
theorem step5PB_closedForm (h : CitedResults) (EH : ℕ) : ∃ E : ℕ, ∀ c n n' b₀ d m h₀ : ℕ, d ≤ n →
    m ≤ 2 ^ (EH * (n + n' + c + 1)) * (b₀ + 1) ^ EH →
    h₀ ≤ 2 ^ (EH * (n + n' + c + 1)) * (b₀ + 1) ^ EH →
    PointFilterClosed.step5PB h n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) d m h₀ n
        (4 ^ (n + 1) + 2 * (n * n)) (ShellStepBounds.answerHt c n n' b₀) b₀ ≤
      2 ^ (E * (n + n' + c + 1)) * (b₀ + 1) ^ E := by
  obtain ⟨A, e, hA⟩ := polyB_seSz_step5PB h (Y := fun x => PointFilterClosed.seSz x ^ EH)
    (PolyB.size.pow EH)
  refine ⟨A + 2 * e, fun c n n' b₀ d m h₀ hd hm hh₀ => ?_⟩
  have e1 : PointFilterClosed.seSz (c, n, n', b₀) ^ EH =
      2 ^ (EH * (n + n' + c + 1)) * (b₀ + 1) ^ EH := by
    show (2 ^ (n + n' + c + 1) * (b₀ + 1)) ^ EH = _
    rw [mul_pow, ← pow_mul, Nat.mul_comm (n + n' + c + 1) EH]
  calc PointFilterClosed.step5PB h n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) d m h₀ n
        (4 ^ (n + 1) + 2 * (n * n)) (ShellStepBounds.answerHt c n n' b₀) b₀ ≤
      PointFilterClosed.step5PB h n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) d
        (PointFilterClosed.seSz (c, n, n', b₀) ^ EH) (PointFilterClosed.seSz (c, n, n', b₀) ^ EH) n
        (4 ^ (n + 1) + 2 * (n * n)) (ShellStepBounds.answerHt c n n' b₀) b₀ :=
      step5PB_le_of_coset_le h (hm.trans_eq e1.symm) (hh₀.trans_eq e1.symm)
    _ ≤ PointFilterClosed.pfConst h * (2 ^ (3 * n) *
        PointFilterClosed.step5Sz n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) n
          (PointFilterClosed.seSz (c, n, n', b₀) ^ EH) (PointFilterClosed.seSz (c, n, n', b₀) ^ EH)
          n (4 ^ (n + 1) + 2 * (n * n)) (ShellStepBounds.answerHt c n n' b₀) b₀) ^
        PointFilterClosed.pfExp h := PointFilterClosed.step5PB_le_of_rank_le h hd le_rfl
    _ ≤ 2 ^ ((A + 2 * e) * (n + n' + c + 1)) * (b₀ + 1) ^ (A + 2 * e) :=
      PointFilterClosed.le_expPoly_of_le_seSz hA c n n' b₀

end Step5PB

/-! ### Every executed transition -/

section Transitions

variable (h : CitedResults) (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))

/-- **Every executed transition of the final code, from the parts** (Theorem 3 composed with the
closed forms of Steps 4 and 5): on an instance with positive definite Gram matrices, at a width
`w ≥ 2`, if the assembly costs at most `BA` at the instances of Lemma 18 that occur
(`Step4Bounds.AsmTimeLe`) and the cosets of Step 5 meet `Step5CosetHts`, `Step5TableHts` at a rank
bound `d ≤ n`, then every executed start and resume transition of the final code costs at most

`2^{EP s} (b₀ + 1)^{EP} + 2 (2^{E4 s} (b₀ + 1)^{E4} + pfAllPB + 2 BA)
  + 2 (2^{2 E5 s} (b₀ + 1)^{2 E5} (m + hh + FH + mP + βP + 1)^{2 E5} + step5PBCoeff n · step5PB)`

with `s = n + n' + c + 1`, `c = h.SO.c`, `b₀ = a.entryHt`, `EP = lipPExp …`,
`E4 = step4TransExp h.CH.c`, `E5 = step5TransExp h.CH.c h.MC.c`, and the point filter's bounds
`pfAllPB` (Steps 3, 4 and the lattice step) and `step5PB` (Step 5). -/
theorem transitionBound_parts (a : Instance) (hG : a.G.PosDef) (hG' : a.G'.PosDef) {w : ℕ}
    (hw : 2 ≤ w) {BA : ℕ}
    (hBA : Step4Bounds.AsmTimeLe (step4Codes h Φ) w h.VO h.GO h.SO a.G a.G' BA)
    {d m hh FH mP βP : ℕ} (hd : d ≤ a.n)
    (hC : Step5Bounds.Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH)
    (hT : Step5Bounds.Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP) :
    TransitionBound h (stepCodes h Φ) a w
      (FinalCost.expPolyBound (PointFilterClosed.lipPExp h h.CG.c h.CV.c h.CH.c h.CS.c h.SO.c)
          (a.n + a.n' + h.SO.c) a.entryHt +
        2 * (FinalCost.expPolyBound (Step4Bounds.step4TransExp h.CH.c) (a.n + a.n' + h.SO.c)
            a.entryHt + PointFilterClosed.pfAllPB h a.n a.n' h.SO.c a.entryHt + 2 * BA) +
        2 * (FinalCost.expPolyBound (2 * Step5Bounds.step5TransExp h.CH.c h.MC.c)
              (a.n + a.n' + h.SO.c) a.entryHt *
            (m + hh + FH + mP + βP + 1) ^ (2 * Step5Bounds.step5TransExp h.CH.c h.MC.c) +
          Step5Bounds.step5PBCoeff a.n *
            PointFilterClosed.step5PB h a.n a.n' (blockA a.n)
              (ShellStepBounds.shellHt h.SO.c a.n a.n' a.entryHt) d m hh a.n
              (4 ^ (a.n + 1) + 2 * (a.n * a.n)) (ShellStepBounds.answerHt h.SO.c a.n a.n' a.entryHt)
              a.entryHt)) := by
  have h2 := a.two_le_entryHt
  have hGH := a.ht_G_le_entryHt
  have hGH' := a.ht_G'_le_entryHt
  have hsub := Step5Bounds.subTimeLe_ofStep4_full h (Step4CoW.step4Data (step4Codes h Φ))
    (step4Code h Φ) (codeData_step4Code h Φ) a hG hG' h2 hGH hGH' hw
    (Step4Bounds.start4_le_closedForm (step4Codes h Φ) hG hG' h2 hGH hGH' w
      (PointFilterClosed.pfAllPB h a.n a.n' h.SO.c a.entryHt) BA)
    (Step4Bounds.resume4_le_closedForm (step4Codes h Φ) h.PF_validOut h.PF_pruned hG hG' h2 hGH
      hGH' w (PointFilterClosed.shellPointFilterTimeLe_P h w a.G' hG hGH) hBA)
    (PointFilterClosed.step5PointFilterTimeLe_P h w a.G' hG hGH (blockA a.n)
      (ShellStepBounds.shellHt h.SO.c a.n a.n' a.entryHt) d m hh a.n
      (4 ^ (a.n + 1) + 2 * (a.n * a.n)) (ShellStepBounds.answerHt h.SO.c a.n a.n' a.entryHt))
    hC hT
  obtain ⟨hs, hr⟩ := PointFilterClosed.lipCode_transition_le_P h h.BS h.MO h.CV h.CH h.CS h.CG _
    hG hG' h2 hGH hGH' w hsub
  have h5b := Step5Bounds.step5Bound_heights_le_of_le h.CH.c h.SO.c h.MC hd a.n' a.entryHt m hh FH
    mP βP (PointFilterClosed.step5PB h a.n a.n' (blockA a.n)
      (ShellStepBounds.shellHt h.SO.c a.n a.n' a.entryHt) d m hh a.n
      (4 ^ (a.n + 1) + 2 * (a.n * a.n)) (ShellStepBounds.answerHt h.SO.c a.n a.n' a.entryHt)
      a.entryHt)
  exact TransitionBound.mono ⟨hs, hr⟩ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h5b) _)

end Transitions

/-! ### The closed form -/

section ClosedForm

open FinalCost

/-- The exponent of the composed bound: the sum of the exponents `EP` (lattice and shell steps),
`E4` (Step 4), `EF` (`pfAllPB`), `EA` (the assembly), `2 E5 + (EH + 6) (2 E5)` (Step 5, with the
coset bounds raised to the power `2 E5`) and `40 + E5'` (`step5PBCoeff n ≤ 2^{33 n + 7}` times the
point filter's Step 5 bound), plus `13` for the constant factor of the `13` summands. -/
def composeExp (EP E4 EF EA E5 EH E5' : ℕ) : ℕ :=
  EP + E4 + EF + EA + (2 * E5 + (EH + 6) * (2 * E5)) + (40 + E5') + 13

/-- **The arithmetic of the composition**: with every part in the form
`expPolyBound e N b = 2^{e (N + 1)} (b + 1)^e`, the bound of `transitionBound_parts` is at most
`expPolyBound (composeExp …) N b`. -/
theorem compose_arith {N b EP E4 EF EA E5 EH E5' P4 BA S C P5 : ℕ}
    (hP4 : P4 ≤ expPolyBound EF N b) (hBA : BA ≤ expPolyBound EA N b)
    (hS : S ≤ 5 * expPolyBound EH N b) (hC : C ≤ expPolyBound 40 N b)
    (hP5 : P5 ≤ expPolyBound E5' N b) :
    expPolyBound EP N b + 2 * (expPolyBound E4 N b + P4 + 2 * BA) +
        2 * (expPolyBound (2 * E5) N b * (S + 1) ^ (2 * E5) + C * P5) ≤
      expPolyBound (composeExp EP E4 EF EA E5 EH E5') N b := by
  set M := EP + E4 + EF + EA + (2 * E5 + (EH + 6) * (2 * E5)) + (40 + E5') with hM
  have e : composeExp EP E4 EF EA E5 EH E5' = M + 13 := rfl
  rw [e]
  have h1 : expPolyBound EP N b ≤ expPolyBound M N b := expPolyBound_mono (by omega) N b
  have h2 : expPolyBound E4 N b ≤ expPolyBound M N b := expPolyBound_mono (by omega) N b
  have h3 : P4 ≤ expPolyBound M N b := hP4.trans (expPolyBound_mono (by omega) N b)
  have h4 : BA ≤ expPolyBound M N b := hBA.trans (expPolyBound_mono (by omega) N b)
  have hS1 : S + 1 ≤ expPolyBound (EH + 6) N b := by
    have h6 := const_mul_le_expPolyBound 6 (le_refl (expPolyBound EH N b))
    have h7 := one_le_expPolyBound EH N b
    omega
  have h5 : expPolyBound (2 * E5) N b * (S + 1) ^ (2 * E5) ≤ expPolyBound M N b :=
    (mul_le_expPolyBound (le_refl _) (pow_le_expPolyBound hS1 (2 * E5))).trans
      (expPolyBound_mono (by omega) N b)
  have h6 : C * P5 ≤ expPolyBound M N b :=
    (mul_le_expPolyBound hC hP5).trans (expPolyBound_mono (by omega) N b)
  have h7 : 13 * expPolyBound M N b ≤ expPolyBound (M + 13) N b :=
    const_mul_le_expPolyBound 13 (le_refl _)
  omega

variable (h : CitedResults) (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))

/-- **Every executed transition in single-exponential form**: for exponents `EA` (the assembly)
and `EH` (the coset bounds of Step 5) there is one exponent `E₀` such that on every instance with
positive definite Gram matrices, at every width `w ≥ 2`, under the assembly bound
`2^{EA s} (b₀ + 1)^{EA}` and the Step 5 hypotheses at a rank bound `d ≤ n` with `m`, `hh`, `FH`,
`mP`, `βP ≤ 2^{EH s} (b₀ + 1)^{EH}` (`s = n + n' + c + 1`, `c = h.SO.c`, `b₀ = a.entryHt`), every
executed transition of the final code costs at most `2^{E₀ s} (b₀ + 1)^{E₀}`. -/
theorem transitionBound_closedForm (EA EH : ℕ) : ∃ E₀ : ℕ, ∀ a : Instance, a.G.PosDef →
    a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
    Step4Bounds.AsmTimeLe (step4Codes h Φ) w h.VO h.GO h.SO a.G a.G'
      (2 ^ (EA * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ EA) →
    ∀ d m hh FH mP βP : ℕ, d ≤ a.n →
      Step5Bounds.Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH →
      Step5Bounds.Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP →
      m ≤ 2 ^ (EH * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ EH →
      hh ≤ 2 ^ (EH * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ EH →
      FH ≤ 2 ^ (EH * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ EH →
      mP ≤ 2 ^ (EH * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ EH →
      βP ≤ 2 ^ (EH * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ EH →
      TransitionBound h (stepCodes h Φ) a w
        (2 ^ (E₀ * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E₀) := by
  obtain ⟨E5', hE5'⟩ := step5PB_closedForm h EH
  refine ⟨composeExp (PointFilterClosed.lipPExp h h.CG.c h.CV.c h.CH.c h.CS.c h.SO.c)
      (Step4Bounds.step4TransExp h.CH.c) (PointFilterClosed.pfAllExp h) EA
      (Step5Bounds.step5TransExp h.CH.c h.MC.c) EH E5',
    fun a hG hG' w hw hBA d m hh FH mP βP hd hC hT hm hhh hFH hmP hβP => ?_⟩
  refine (transitionBound_parts h Φ a hG hG' hw hBA hd hC hT).mono ?_
  have hC5 : Step5Bounds.step5PBCoeff a.n ≤ expPolyBound 40 (a.n + a.n' + h.SO.c) a.entryHt :=
    (Step5Bounds.step5PBCoeff_le a.n).trans (two_pow_le_expPolyBound_of_le (by omega))
  exact compose_arith (PointFilterClosed.pfAllPB_le h a.n a.n' h.SO.c a.entryHt) le_rfl
    (show m + hh + FH + mP + βP ≤ 5 * expPolyBound EH (a.n + a.n' + h.SO.c) a.entryHt by
      unfold expPolyBound
      omega)
    hC5 (hE5' h.SO.c a.n a.n' a.entryHt d m hh hd hm hhh)

/-- **The cost bound of the final theorem from the parts** (`costBound_of_entryHtBound` with
`transitionBound_closedForm`): under the hypotheses `hBA` and `h5` of
`compactLatticeIsomorphismTheorem_of_parts`, the codes `stepCodes h Φ` meet `CostBound` for some
constants `c`, `k`. -/
theorem costBound_of_parts
    (hBA : ∃ E : ℕ, ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      Step4Bounds.AsmTimeLe (step4Codes h Φ) w h.VO h.GO h.SO a.G a.G'
        (2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E))
    (h5 : ∃ E : ℕ, ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef →
      ∃ d m hh FH mP βP : ℕ, d ≤ a.n ∧
        Step5Bounds.Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH ∧
        Step5Bounds.Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP ∧
        m ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        hh ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        FH ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        mP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        βP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E) :
    ∃ c k : ℕ, CostBound h (stepCodes h Φ) c k := by
  obtain ⟨EA, hA⟩ := hBA
  obtain ⟨EH, hH⟩ := h5
  obtain ⟨E₀, hE₀⟩ := transitionBound_closedForm h Φ EA EH
  refine ⟨_, _, costBound_of_entryHtBound h (stepCodes h Φ) h.SO.c E₀
    fun a hnn hG hG' w hw => ?_⟩
  obtain ⟨d, m, hh, FH, mP, βP, hd, hC, hT, hm, hhh, hFH, hmP, hβP⟩ := hH a hnn hG hG'
  exact hE₀ a hG hG' w hw (hA a hnn hG hG' w hw) d m hh FH mP βP hd hC hT hm hhh hFH hmP hβP

/-- **The program of the final theorem from the parts**: for any constants `c`, `k` and cost bound,
the program of the remaining codes `⟨stepCodes h Φ, c, k, hb⟩` is
`TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P (step4Data (step4Codes h Φ)) (stepCodes h Φ).D5`,
built from the cited codes, the point filter code, the code parts of the assembly phases `Φ` (in
`step4Data`) and the code part of Step 5 (a function of `h.glueCodes` only,
`StepCodes.D5_ofStep4`) — no instance data (proof `rfl`). -/
theorem program_eq_of_parts {c k : ℕ} (hb : CostBound h (stepCodes h Φ) c k) :
    (⟨stepCodes h Φ, c, k, hb⟩ : RemainingCodes h).program =
      TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P (Step4CoW.step4Data (step4Codes h Φ))
        (stepCodes h Φ).D5 :=
  rfl

end ClosedForm

/-! ### Adapters: the height bound `b₀ = a.entryHt` -/

section Adapters

variable (h : CitedResults) (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))

/-- **The assembly hypothesis at `b₀ = a.entryHt` from its version for every height bound**: a
bound `2^{E (n + n' + c + 1)} (b₀ + 1)^E` for every `b₀ ≥ 2` bounding the heights of the entries
of `G`, `G'` gives the hypothesis `hBA` of `compactLatticeIsomorphismTheorem_of_parts`
(`Instance.two_le_entryHt`, `Instance.ht_G_le_entryHt`, `Instance.ht_G'_le_entryHt`). -/
theorem asmTimeLe_entryHt_of_forall {E : ℕ}
    (hA : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ b₀ : ℕ, 2 ≤ b₀ →
      (∀ i j, ht (a.G i j) ≤ b₀) → (∀ i j, ht (a.G' i j) ≤ b₀) → ∀ w : ℕ, 2 ≤ w →
      Step4Bounds.AsmTimeLe (step4Codes h Φ) w h.VO h.GO h.SO a.G a.G'
        (2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E)) :
    ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      Step4Bounds.AsmTimeLe (step4Codes h Φ) w h.VO h.GO h.SO a.G a.G'
        (2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E) :=
  fun a hnn hG hG' => hA a hnn hG hG' a.entryHt a.two_le_entryHt a.ht_G_le_entryHt
    a.ht_G'_le_entryHt

/-- **The Step 5 hypothesis at `b₀ = a.entryHt` from its version for every height bound**: the
Level-F bounds of Step 5 for every `b₀ ≥ 2` bounding the heights of the entries of `G`, `G'`, with
parameters given as functions of `b₀`, give the hypothesis `h5` of
`compactLatticeIsomorphismTheorem_of_parts`. -/
theorem step5Hts_entryHt_of_forall {E : ℕ}
    (hH : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ b₀ : ℕ, 2 ≤ b₀ →
      (∀ i j, ht (a.G i j) ≤ b₀) → (∀ i j, ht (a.G' i j) ≤ b₀) →
      ∃ d m hh FH mP βP : ℕ, d ≤ a.n ∧
        Step5Bounds.Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH ∧
        Step5Bounds.Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP ∧
        m ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        hh ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        FH ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        mP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        βP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E) :
    ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef →
      ∃ d m hh FH mP βP : ℕ, d ≤ a.n ∧
        Step5Bounds.Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH ∧
        Step5Bounds.Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP ∧
        m ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        hh ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        FH ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        mP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        βP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E :=
  fun a hnn hG hG' => hH a hnn hG hG' a.entryHt a.two_le_entryHt a.ht_G_le_entryHt
    a.ht_G'_le_entryHt

end Adapters

end FinalCompose

/-! ### The final theorem -/

open WordRAM Algorithm in
/-- **Theorem 1 on the word RAM from the cited results, the assembly phases, the assembly time and
the heights of Step 5.** Let `h` be the cited results and `Φ` the seven phase routines of the
assembly of Lemma 18 (`AsmCoW.Phases`). Suppose that, with one exponent `E` for all instances with
`n = n'` and positive definite Gram matrices (`c = h.SO.c`, `b₀ = a.entryHt = b + 1`):

* `hBA` (Lemma 18's running time): at every width `w ≥ 2`, the assembly code
  `assemblyCodeOfPhases Φ` costs at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E` instructions at the
  instances of Lemma 18 that occur (`Step4Bounds.AsmTimeLe` for the Step 4 codes
  `⟨h.CH, h.P, assemblyCodeOfPhases Φ⟩`);
* `h5` (Lemma 20 for the internal cosets of Step 5): the Level-F hypotheses
  `Step5Bounds.Step5CosetHts` and `Step5Bounds.Step5TableHts` hold at a rank bound `d ≤ n` and
  bounds `m`, `hh`, `FH`, `mP`, `βP` each at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E`.

Then `CompactLatticeIsomorphismTheorem` holds, with the program
`TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P (step4Data (step4Codes h Φ)) (stepCodes h Φ).D5`
(`FinalCompose.program_eq_of_parts`). The point filter needs no hypothesis (its closed forms are
`Cost/PointFilterClosedTailLattice.lean` and `Cost/PointFilterClosedTailStep5.lean`). Proof:
`compactLatticeIsomorphismTheorem_of_cited` with the remaining codes
`⟨FinalCompose.stepCodes h Φ, c, k, _⟩` of `FinalCompose.costBound_of_parts`. -/
theorem compactLatticeIsomorphismTheorem_of_parts (h : CitedResults)
    (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))
    (hBA : ∃ E : ℕ, ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      Step4Bounds.AsmTimeLe
        (⟨h.CH, h.P, AsmCoW.assemblyCodeOfPhases Φ⟩ : Step4CoW.Codes h.BS h.PF h.MO h.O) w h.VO
        h.GO h.SO a.G a.G' (2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E))
    (h5 : ∃ E : ℕ, ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef →
      ∃ d m hh FH mP βP : ℕ, d ≤ a.n ∧
        Step5Bounds.Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH ∧
        Step5Bounds.Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP ∧
        m ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        hh ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        FH ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        mP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        βP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E) :
    CompactLatticeIsomorphismTheorem := by
  obtain ⟨c, k, hb⟩ := FinalCompose.costBound_of_parts h Φ hBA h5
  exact compactLatticeIsomorphismTheorem_of_cited h ⟨FinalCompose.stepCodes h Φ, c, k, hb⟩

end SingleExponentialLIP
