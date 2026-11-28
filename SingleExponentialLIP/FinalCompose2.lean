import SingleExponentialLIP.FinalCompose
import SingleExponentialLIP.Cost.AsmClosed
import SingleExponentialLIP.Cost.Step5Heights4
import SingleExponentialLIP.Cost.BSBounds4

/-!
# The final theorem from the phase times of the assembly

`FinalCompose.lean` reduces Theorem 1 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* on the word RAM (`CompactLatticeIsomorphismTheorem`) to the cited
results `h`, the seven phase routines `Φ` of the assembly of Lemma 18 (`AsmCoW.Phases`) and two
hypotheses, `hBA` (the running time of the assembly code at the instances of Lemma 18 that occur)
and `h5` (Lemma 20 for the internal cosets of Step 5)
(`compactLatticeIsomorphismTheorem_of_parts`). This file removes both.

* **`h5`** holds (`FinalCompose.step5Hts_holds`): `Cost/Step5Heights3.lean` discharges
  `Step5CosetHts` and `Step5TableHts` at the rank bound `d = n` with the explicit parameters
  `step5M`, `step5H`, `filtHt`, `step5MP`, `step5BetaP` (`step5CosetHts_holds`,
  `step5TableHts_holds`, from `h.PF_validOut` and `h.PF_pruned`), and `Cost/Step5Heights4.lean` puts
  them in single-exponential form (`step5Params_add_one_le`, exponent `step5ParamsExp`).
* **`hBA`** follows from its sources (`FinalCompose.asmTimeLe_of_phaseBounds`): Lemma 16's bounds
  `BSBounded h.BS cS` (`Cost/AsmBounds3.lean`, the last sentence of the paper's Lemma 16: not part
  of the interface `BalancedSplit`; they hold for some `cS` by `CitedResults.bsBounded_BS`,
  `Cost/BSBounds4.lean`) and the phase hypotheses `AsmPhaseTimeLe` at the uniform bounds
  `asmBd cS h.BS.c n (asmRootHt h.SO.c n n' b₀)` of `Cost/AsmBounds6.lean`, with every phase bound
  at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E` (`c = h.SO.c`, `b₀ = a.entryHt`):
  `asmTimeLe_of_phases` (`Cost/AsmBounds7.lean`) gives `AsmTimeLe` with the bound
  `asmTimeBound h.BS.c n (asmStepBound …)`, and `asmTimeBound_le_of_le` (`Cost/AsmClosed.lean`)
  puts it in the form `2^{E' (n + n' + c + 1)} (b₀ + 1)^{E'}` with
  `E' = asmTimeExp h.BS.c h.BS.c + E + 3 = 2 h.BS.c + E + 25`.

## Main results

* **`compactLatticeIsomorphismTheorem_of_phases h Φ hΦ`**: Theorem 1 on the word RAM from the
  cited results, the phases and the phase-time bounds `hΦ` (for every `cS` with
  `BSBounded h.BS cS`, one exponent `E` with all seven phase bounds at most
  `2^{E (n + n' + c + 1)} (b₀ + 1)^E` on every instance with `n = n'` and positive definite Gram
  matrices, at every width `w ≥ 2`). No other hypothesis remains: the constant `cS` is chosen in the
  proof (`CitedResults.bsBounded_BS`), so `hΦ` is stated for every `cS` meeting Lemma 16's bounds
  (the premise `BSBounded h.BS cS` is available to the phase implementations, e.g. for the frame,
  whose time depends on the sizes of Lemma 16's outputs).
* **`compactLatticeIsomorphismTheorem_of_phases_poly`**: the same with phase bounds polynomial in
  the size `asmBdSize n n' b₀ B` of the bounded data (`A (asmBdSize … + 1)^e`; dimensions and ranks
  in the exponent, counts and heights as factors), the form in which bit-length time bounds of the
  phase implementations deliver them; through `FinalCompose.phaseBounds_closedForm_of_poly` (the
  uniform parameters in closed form, `asmBdSize_add_one_le`).
* Adapter: `FinalCompose.phaseBounds_entryHt_of_forall` (the phase bounds at `b₀ = a.entryHt` from
  their version for every height bound `b₀ ≥ 2` of the entries of `G`, `G'`, as
  `asmTimeLe_entryHt_of_forall` for `hBA`).

The program is unchanged: `TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P
(step4Data (step4Codes h Φ)) (stepCodes h Φ).D5` (`FinalCompose.program_eq_of_parts`).
-/

namespace SingleExponentialLIP

namespace FinalCompose

open WordRAM Algorithm

/-! ### Step 5: the heights hold -/

/-- **The hypothesis `h5` of `compactLatticeIsomorphismTheorem_of_parts` holds**: on every instance
with positive definite Gram matrices, the Level-F hypotheses `Step5CosetHts` and `Step5TableHts`
hold at the rank bound `d = n` and the explicit parameters `m = step5M n`,
`hh = step5H h.SO.c n n' b₀`, `FH = filtHt h.SO.c n n' b₀`, `mP = step5MP n` and
`βP = step5BetaP h.SO.c n n' b₀` (`Step5Heights.step5CosetHts_holds`,
`Step5Heights.step5TableHts_holds` at `b₀ = a.entryHt`), each at most
`2^{E (n + n' + c + 1)} (b₀ + 1)^E` with `E = step5ParamsExp` (`step5Params_add_one_le`). -/
theorem step5Hts_holds (h : CitedResults) :
    ∃ E : ℕ, ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef →
      ∃ d m hh FH mP βP : ℕ, d ≤ a.n ∧
        Step5Bounds.Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH ∧
        Step5Bounds.Step5TableHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP ∧
        m ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        hh ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        FH ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        mP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        βP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E := by
  refine ⟨Step5Heights.step5ParamsExp, fun a _ hG hG' => ?_⟩
  have hP := Step5Heights.step5Params_add_one_le h.SO.c a.n a.n' a.entryHt
  exact ⟨a.n, Step5Heights.step5M a.n, Step5Heights.step5H h.SO.c a.n a.n' a.entryHt,
    Step5Heights.filtHt h.SO.c a.n a.n' a.entryHt, Step5Heights.step5MP a.n,
    Step5Heights.step5BetaP h.SO.c a.n a.n' a.entryHt, le_rfl,
    Step5Heights.step5CosetHts_holds h.PF_validOut h.PF_pruned hG hG' a.two_le_entryHt
      a.ht_G_le_entryHt a.ht_G'_le_entryHt,
    Step5Heights.step5TableHts_holds h.PF_pruned hG hG' a.two_le_entryHt a.ht_G_le_entryHt
      a.ht_G'_le_entryHt, by omega, by omega, by omega, by omega, by omega⟩

/-! ### The assembly: `hBA` from Lemma 16's bounds and the phase times -/

section Assembly

variable (h : CitedResults) (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))

/-- **The hypothesis `hBA` of `compactLatticeIsomorphismTheorem_of_parts` from its sources**: for
Lemma 16 with the bounds `BSBounded h.BS cS` and phases `Φ` meeting `AsmPhaseTimeLe` at the uniform
bounds `asmBd cS h.BS.c n (asmRootHt h.SO.c n n' b₀)` (`b₀ = a.entryHt`) with all seven phase bounds
at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E` (`c = h.SO.c`), the assembly code
`assemblyCodeOfPhases Φ` meets `AsmTimeLe` with the bound `2^{E' (n + n' + c + 1)} (b₀ + 1)^{E'}`,
`E' = asmTimeExp h.BS.c h.BS.c + E + 3` (`asmTimeLe_of_phases`, with `h.PF_validOut`,
`h.PF_pruned`, and `asmTimeBound_le_of_le`). -/
theorem asmTimeLe_of_phaseBounds {cS : ℕ} (hBS : AsmBounds.BSBounded h.BS cS) {E : ℕ}
    (hΦ : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe Φ w a.G a.G'
          (AsmBounds.asmBd cS h.BS.c a.n (AsmBounds.asmRootHt h.SO.c a.n a.n' a.entryHt))
          BP BL BF BN B1 B2 BM ∧
        BP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BL ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BF ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BN ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        B1 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        B2 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BM ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E) :
    ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      Step4Bounds.AsmTimeLe
        (⟨h.CH, h.P, AsmCoW.assemblyCodeOfPhases Φ⟩ : Step4CoW.Codes h.BS h.PF h.MO h.O) w h.VO
        h.GO h.SO a.G a.G'
        (2 ^ ((WordRAM.AsmBounds.asmTimeExp h.BS.c h.BS.c + E + 3) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (WordRAM.AsmBounds.asmTimeExp h.BS.c h.BS.c + E + 3)) := by
  intro a hnn hG hG' w hw
  obtain ⟨BP, BL, BF, BN, B1, B2, BM, hph, hP, hL, hF, hN, h1, h2, hM⟩ := hΦ a hnn hG hG' w hw
  have hT := WordRAM.AsmBounds.asmTimeLe_of_phases (VO := h.VO) (GO := h.GO) (SO := h.SO)
    h.PF_validOut h.PF_pruned hG hG' a.two_le_entryHt a.ht_G_le_entryHt a.ht_G'_le_entryHt hBS Φ
    h.CH h.P w hph
  intro d T hocc
  exact (hT d T hocc).trans (WordRAM.AsmBounds.asmTimeBound_le_of_le hP hL hF hN h1 h2 hM)

/-- **The phase bounds at `b₀ = a.entryHt` from their version for every height bound** (as
`asmTimeLe_entryHt_of_forall` for `hBA`): phase bounds at the uniform bounds
`asmBd cS h.BS.c n (asmRootHt h.SO.c n n' b₀)` and at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E`
for every `b₀ ≥ 2` bounding the heights of the entries of `G`, `G'` give them at `b₀ = a.entryHt`
(`Instance.two_le_entryHt`, `Instance.ht_G_le_entryHt`, `Instance.ht_G'_le_entryHt`). -/
theorem phaseBounds_entryHt_of_forall {cS E : ℕ}
    (hΦ : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ b₀ : ℕ, 2 ≤ b₀ →
      (∀ i j, ht (a.G i j) ≤ b₀) → (∀ i j, ht (a.G' i j) ≤ b₀) → ∀ w : ℕ, 2 ≤ w →
      ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe Φ w a.G a.G'
          (AsmBounds.asmBd cS h.BS.c a.n (AsmBounds.asmRootHt h.SO.c a.n a.n' b₀))
          BP BL BF BN B1 B2 BM ∧
        BP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        BL ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        BF ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        BN ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        B1 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        B2 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E ∧
        BM ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (b₀ + 1) ^ E) :
    ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe Φ w a.G a.G'
          (AsmBounds.asmBd cS h.BS.c a.n (AsmBounds.asmRootHt h.SO.c a.n a.n' a.entryHt))
          BP BL BF BN B1 B2 BM ∧
        BP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BL ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BF ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BN ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        B1 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        B2 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BM ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E :=
  fun a hnn hG hG' => hΦ a hnn hG hG' a.entryHt a.two_le_entryHt a.ht_G_le_entryHt
    a.ht_G'_le_entryHt

/-- The uniform bounds of the assembly on the instance `a` for Lemma 16's constant `cS`:
`asmBd cS h.BS.c n (asmRootHt h.SO.c n n' b₀)` at `b₀ = a.entryHt`. -/
noncomputable abbrev asmBdOf (cS : ℕ) (a : Instance) : WordRAM.AsmBounds.AsmBd :=
  AsmBounds.asmBd cS h.BS.c a.n (AsmBounds.asmRootHt h.SO.c a.n a.n' a.entryHt)

/-- **The phase bounds in single-exponential form from bounds polynomial in the size of the
bounded data**: phase bounds at most `A (asmBdSize n n' b₀ B + 1)^e` at the uniform bounds
`B = asmBdOf h cS a` (`b₀ = a.entryHt`) are at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E` with
`E = A + asmSizeExp cS h.BS.c · e` (`le_closedForm_of_le_asmBdSize`: the uniform parameters in
closed form). -/
theorem phaseBounds_closedForm_of_poly {cS A e : ℕ}
    (hΦ : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe Φ w a.G a.G' (asmBdOf h cS a) BP BL BF BN B1 B2 BM ∧
        BP ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (asmBdOf h cS a) + 1) ^ e ∧
        BL ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (asmBdOf h cS a) + 1) ^ e ∧
        BF ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (asmBdOf h cS a) + 1) ^ e ∧
        BN ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (asmBdOf h cS a) + 1) ^ e ∧
        B1 ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (asmBdOf h cS a) + 1) ^ e ∧
        B2 ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (asmBdOf h cS a) + 1) ^ e ∧
        BM ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (asmBdOf h cS a) + 1) ^ e) :
    ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe Φ w a.G a.G'
          (AsmBounds.asmBd cS h.BS.c a.n (AsmBounds.asmRootHt h.SO.c a.n a.n' a.entryHt))
          BP BL BF BN B1 B2 BM ∧
        BP ≤ 2 ^ ((A + AsmBounds.asmSizeExp cS h.BS.c * e) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (A + AsmBounds.asmSizeExp cS h.BS.c * e) ∧
        BL ≤ 2 ^ ((A + AsmBounds.asmSizeExp cS h.BS.c * e) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (A + AsmBounds.asmSizeExp cS h.BS.c * e) ∧
        BF ≤ 2 ^ ((A + AsmBounds.asmSizeExp cS h.BS.c * e) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (A + AsmBounds.asmSizeExp cS h.BS.c * e) ∧
        BN ≤ 2 ^ ((A + AsmBounds.asmSizeExp cS h.BS.c * e) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (A + AsmBounds.asmSizeExp cS h.BS.c * e) ∧
        B1 ≤ 2 ^ ((A + AsmBounds.asmSizeExp cS h.BS.c * e) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (A + AsmBounds.asmSizeExp cS h.BS.c * e) ∧
        B2 ≤ 2 ^ ((A + AsmBounds.asmSizeExp cS h.BS.c * e) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (A + AsmBounds.asmSizeExp cS h.BS.c * e) ∧
        BM ≤ 2 ^ ((A + AsmBounds.asmSizeExp cS h.BS.c * e) * (a.n + a.n' + h.SO.c + 1)) *
          (a.entryHt + 1) ^ (A + AsmBounds.asmSizeExp cS h.BS.c * e) := by
  intro a hnn hG hG' w hw
  obtain ⟨BP, BL, BF, BN, B1, B2, BM, hph, hP, hL, hF, hN, h1, h2, hM⟩ := hΦ a hnn hG hG' w hw
  exact ⟨BP, BL, BF, BN, B1, B2, BM, hph, AsmBounds.le_closedForm_of_le_asmBdSize hP,
    AsmBounds.le_closedForm_of_le_asmBdSize hL, AsmBounds.le_closedForm_of_le_asmBdSize hF,
    AsmBounds.le_closedForm_of_le_asmBdSize hN, AsmBounds.le_closedForm_of_le_asmBdSize h1,
    AsmBounds.le_closedForm_of_le_asmBdSize h2, AsmBounds.le_closedForm_of_le_asmBdSize hM⟩

end Assembly

end FinalCompose

/-! ### The final theorem -/

open WordRAM Algorithm in
/-- **Theorem 1 on the word RAM from the cited results and the phase times of the assembly.** Let
`h` be the cited results and `Φ` the seven phase routines of the assembly of Lemma 18
(`AsmCoW.Phases`). Suppose `hΦ` (the running times of the seven phases): for every `cS` with
`BSBounded h.BS cS` (Lemma 16's bounds: at most `cS (w + 1)^{cS}` generators of `H`, and a basis of
`S` of height at most `cS (w + 1)^{cS} (h + 1)` for Gram entries of height at most `h`) there is one
exponent `E` such that on every instance with `n = n'` and positive definite Gram matrices, at every
width `w ≥ 2`, the phases meet `AsmPhaseTimeLe` at the uniform bounds
`asmBd cS h.BS.c n (asmRootHt h.SO.c n n' b₀)` (`b₀ = a.entryHt = b + 1`) with phase bounds `BP`
(points and counts), `BL` (leaf), `BF` (frame, Lemma 16), `BN` (relabeled node), `B1` (first call),
`B2` (second call), `BM` (merge), each at most `2^{E (n + n' + c + 1)} (b₀ + 1)^E`, `c = h.SO.c`.

Then `CompactLatticeIsomorphismTheorem` holds, with the program
`TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P (step4Data (step4Codes h Φ)) (stepCodes h Φ).D5`
(`FinalCompose.program_eq_of_parts`). Proof: a constant `cS` with `BSBounded h.BS cS` from
`CitedResults.bsBounded_BS`, then `compactLatticeIsomorphismTheorem_of_parts` with `hBA` from
`FinalCompose.asmTimeLe_of_phaseBounds` (exponent `2 h.BS.c + E + 25`) and `h5` from
`FinalCompose.step5Hts_holds`. -/
theorem compactLatticeIsomorphismTheorem_of_phases (h : CitedResults)
    (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))
    (hΦ : ∀ cS : ℕ, AsmBounds.BSBounded h.BS cS → ∃ E : ℕ, ∀ a : Instance, a.n = a.n' →
      a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w → ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe Φ w a.G a.G'
          (AsmBounds.asmBd cS h.BS.c a.n (AsmBounds.asmRootHt h.SO.c a.n a.n' a.entryHt))
          BP BL BF BN B1 B2 BM ∧
        BP ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BL ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BF ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BN ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        B1 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        B2 ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E ∧
        BM ≤ 2 ^ (E * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E) :
    CompactLatticeIsomorphismTheorem := by
  obtain ⟨cS, hcS⟩ := h.bsBounded_BS
  obtain ⟨E, hE⟩ := hΦ cS hcS
  exact compactLatticeIsomorphismTheorem_of_parts h Φ
    ⟨_, FinalCompose.asmTimeLe_of_phaseBounds h Φ hcS hE⟩ (FinalCompose.step5Hts_holds h)

open WordRAM Algorithm in
/-- **Theorem 1 on the word RAM with phase bounds polynomial in the size of the bounded data**:
as `compactLatticeIsomorphismTheorem_of_phases`, with every phase bound at most
`A (asmBdSize n n' b₀ B + 1)^e` at the uniform bounds `B = FinalCompose.asmBdOf h cS a` (the size
`2^{n + n' + W + CD} (A + K + NG + NR + H + CG + b₀ + 1)` of the data bounded by `B`), for constants
`A`, `e` depending on `cS` only (`FinalCompose.phaseBounds_closedForm_of_poly`). -/
theorem compactLatticeIsomorphismTheorem_of_phases_poly (h : CitedResults)
    (Φ : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O))
    (hΦ : ∀ cS : ℕ, AsmBounds.BSBounded h.BS cS → ∃ A e : ℕ, ∀ a : Instance, a.n = a.n' →
      a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w → ∃ BP BL BF BN B1 B2 BM : ℕ,
        WordRAM.AsmBounds.AsmPhaseTimeLe Φ w a.G a.G' (FinalCompose.asmBdOf h cS a)
          BP BL BF BN B1 B2 BM ∧
        BP ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BL ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BF ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BN ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        B1 ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        B2 ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e ∧
        BM ≤ A * (AsmBounds.asmBdSize a.n a.n' a.entryHt (FinalCompose.asmBdOf h cS a) + 1) ^ e) :
    CompactLatticeIsomorphismTheorem := by
  refine compactLatticeIsomorphismTheorem_of_phases h Φ fun cS hcS => ?_
  obtain ⟨A, e, hAe⟩ := hΦ cS hcS
  exact ⟨_, FinalCompose.phaseBounds_closedForm_of_poly h Φ hAe⟩

end SingleExponentialLIP
