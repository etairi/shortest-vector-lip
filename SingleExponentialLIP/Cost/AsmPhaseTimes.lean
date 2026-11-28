import SingleExponentialLIP.Cost.AsmPhaseTimesLeaf2
import SingleExponentialLIP.Cost.AsmPhaseTimesFrame
import SingleExponentialLIP.Cost.AsmPhaseTimesNode
import SingleExponentialLIP.WordRAM.Linear.Lemma16WStepFinal

/-!
# The phase times of Lemma 18's assembly, and the final theorem relative to Lemma 16's time

`FinalCompose2.compactLatticeIsomorphismTheorem_of_phases_poly` reduces Theorem 1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* on the word RAM
(`CompactLatticeIsomorphismTheorem`) to the seven phase bounds of the assembly of indexed point sets
(Lemma 18, `AsmPhaseTimeLe`), polynomial in the size `asmBdSize n n' b₀ B` of the bounded data at
the uniform bounds `B = FinalCompose.asmBdOf h cS a` (for every constant `cS` of Lemma 16's bounds
`BSBounded h.BS cS`). This file discharges that hypothesis for the phases `h.phases SC` of the final
theorem (`AsmPhaseW.phasesOf h.CH h.MC h.glueCodes (h.bsCodeOfStep SC)`), relative to one hypothesis
on the time of Lemma 16's code at positive definite Gram matrices and isometric generators:

`(h.bsCodeOfStep SC).time w Q S ≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e`

(the paper's `2^{O(w)} poly(b)` for Lemma 16; the case where Lemma 16's guard fails is bounded in
`Cost/AsmPhaseTimesFrame.lean`). The seven phase bounds are those of `Cost/AsmPhaseTimesPts.lean`
(points), `AsmPhaseTimesLeaf2.lean` (leaf: the gluings of Lemma 5 with Corollary 1 inside, through
`Cost/AsmPhaseTimesGlue.lean` for the heights of the gluings of arbitrary bounded pieces),
`AsmPhaseTimesFrame.lean` (frame: Lemma 16 and the normal forms of [KB79]), `AsmPhaseTimesNode.lean`
(relabeled node), `AsmPhaseTimesFirst.lean`, `AsmPhaseTimesSecond.lean` (the two recursive calls)
and `AsmPhaseTimesMerge.lean` (merge).

## Main results

* **`CitedResults.phaseBounds_poly h SC hBT`**: the hypothesis `hΦ` of
  `compactLatticeIsomorphismTheorem_of_phases_poly` for `h.phases SC`.
* **`compactLatticeIsomorphismTheorem_of_step h SC hBT`**: Theorem 1 on the word RAM, for any
  halving-step code `SC`, from the time bound `hBT` of `h.bsCodeOfStep SC`.
* **`compactLatticeIsomorphismTheorem_of_bsTime h hBT`**: the same for the halving-step code of the
  final theorem, `h.stepCodeW` (`h.bsCodeW = h.bsCodeOfStep h.stepCodeW`).
-/

namespace SingleExponentialLIP

open WordRAM WordRAM.AsmPhaseTimes WordRAM.PointFilterW.Heights Algorithm

namespace CitedResults

variable (h : CitedResults)

/-- **The phase bounds of the final theorem**: for a halving-step code `SC` whose Lemma 16 code
`h.bsCodeOfStep SC` costs at most `A (2^d (d + |S| + matBits Q + gensBits S + 1))^e` on positive
definite `Q` with isometric generators `S`, the phases `h.phases SC` meet the hypothesis of
`compactLatticeIsomorphismTheorem_of_phases_poly`: for every `cS` with `BSBounded h.BS cS` there are
`A`, `e` with all seven phase bounds at most `A (asmBdSize … + 1)^e` at the uniform bounds
`FinalCompose.asmBdOf h cS a`, on every instance with `n = n'` and positive definite Gram matrices,
at every word size `w ≥ 2`. -/
theorem phaseBounds_poly (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL)
    (hBT : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
      (S : List (GL (Fin d) ℤ)), Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
      (h.bsCodeOfStep SC).time w Q S ≤
        A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e) :
    ∀ cS : ℕ, AsmBounds.BSBounded h.BS cS → ∃ A e : ℕ, ∀ a : Instance, a.n = a.n' →
      a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w → ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe (h.phases SC) w a.G a.G' (FinalCompose.asmBdOf h cS a)
          BP BL BF BN B1 B2 BM ∧
        BP ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BL ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BF ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BN ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        B1 ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        B2 ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BM ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  intro cS hcS
  obtain ⟨AP, eP, hP⟩ := pts_le_asmBdSize h SC cS
  obtain ⟨AL, eL, hL⟩ := leaf_le_asmBdSize h SC cS
  obtain ⟨AF, eF, hF⟩ := frame_le_asmBdSize h SC cS hcS hBT
  obtain ⟨AN, eN, hN⟩ := node_le_asmBdSize h SC cS
  obtain ⟨A1, e1, h1⟩ := first_le_asmBdSize h SC cS
  obtain ⟨A2, e2, h2⟩ := second_le_asmBdSize h SC cS
  obtain ⟨AM, eM, hM⟩ := merge_le_asmBdSize h SC cS
  set A := AP + AL + AF + AN + A1 + A2 + AM with hAdef
  set e := eP + eL + eF + eN + e1 + e2 + eM with hedef
  refine ⟨A, e, fun a hnn hG hG' w hw => ?_⟩
  set S := AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1 with hS
  have hS1 : 1 ≤ S := by omega
  -- every phase constant and exponent is below the common ones
  have up : ∀ {A₀ e₀ : ℕ}, A₀ ≤ A → e₀ ≤ e → A₀ * S ^ e₀ ≤ A * S ^ e := fun hA he =>
    Nat.mul_le_mul hA (Nat.pow_le_pow_right hS1 he)
  refine ⟨A * S ^ e, A * S ^ e, A * S ^ e, A * S ^ e, A * S ^ e, A * S ^ e, A * S ^ e, ?_,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  exact
    { pts := fun T hT => (hP a w hw T hT).trans (up (by omega) (by omega))
      leaf := fun T hT hw1 => (hL a hG hG' w hw T hT hw1).trans (up (by omega) (by omega))
      frame := fun T hT hw2 => (hF a hG w hw T hT hw2).trans (up (by omega) (by omega))
      node := fun fr t hfr ht => (hN a w hw fr t hfr ht).trans (up (by omega) (by omega))
      first := fun fr T' q hfr hT hq₁ hq₂ =>
        (h1 a w hw fr T' q hfr hT hq₁ hq₂).trans (up (by omega) (by omega))
      second := fun fr T' tbl hfr hT htbl =>
        (h2 a w hw fr T' tbl hfr hT htbl).trans (up (by omega) (by omega))
      merge := fun S' cands hS' hSv hc hcv =>
        (hM a w hw S' cands hS' hSv hc hcv).trans (up (by omega) (by omega)) }

end CitedResults

/-- **Theorem 1 on the word RAM from the time of Lemma 16** (for any halving-step code `SC`): if
the Lemma 16 code `h.bsCodeOfStep SC` costs at most `A (2^d (d + |S| + matBits Q + gensBits S +
1))^e` on positive definite Gram matrices `Q` of size `d` with isometric generators `S` (the paper's
`2^{O(w)} poly(b)` of Lemma 16), then `CompactLatticeIsomorphismTheorem` holds, with the phases
`h.phases SC` of the assembly (`compactLatticeIsomorphismTheorem_of_phases_poly` and
`CitedResults.phaseBounds_poly`). -/
theorem compactLatticeIsomorphismTheorem_of_step (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL)
    (hBT : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
      (S : List (GL (Fin d) ℤ)), Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
      (h.bsCodeOfStep SC).time w Q S ≤
        A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_phases_poly h (h.phases SC) (h.phaseBounds_poly SC hBT)

/-- **Theorem 1 on the word RAM from the time of Lemma 16's code of the final theorem**: if
`h.bsCodeW` (Lemma 16 with the halving step `h.stepCodeW`) costs at most
`A (2^d (d + |S| + matBits Q + gensBits S + 1))^e` on positive definite Gram matrices `Q` of size `d`
with isometric generators `S`, then `CompactLatticeIsomorphismTheorem` holds, with the phases
`h.phases h.stepCodeW`. -/
theorem compactLatticeIsomorphismTheorem_of_bsTime (h : CitedResults)
    (hBT : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
      (S : List (GL (Fin d) ℤ)), Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
      h.bsCodeW.time w Q S ≤
        A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_step h h.stepCodeW hBT

end SingleExponentialLIP
