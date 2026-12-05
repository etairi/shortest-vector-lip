import ShortestVectorLIP.Algorithm.BalancedSplitF
import ShortestVectorLIP.WordRAM.Machine.TopLevel3
import ShortestVectorLIP.WordRAM.Machine.Step5Tuples4
import ShortestVectorLIP.WordRAM.Groups.PointFilter3
import ShortestVectorLIP.WordRAM.Groups.PointFilter4
import ShortestVectorLIP.WordRAM.Groups.PointFilter5
import ShortestVectorLIP.Cost.LatticeStepBounds
import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW6
import ShortestVectorLIP.WordRAM.Lattice.HNFModW6
import ShortestVectorLIP.Groups.Jordan
import ShortestVectorLIP.WordRAM.FactorLLL82.Top
import ShortestVectorLIP.WordRAM.MV13.Code
import ShortestVectorLIP.WordRAM.IQS.IqsAssembly
import ShortestVectorLIP.WordRAM.SW19.CoCostAll
import ShortestVectorLIP.WordRAM.KL90.PNSWCost
import ShortestVectorLIP.WordRAM.KL90.RepW10
import ShortestVectorLIP.WordRAM.KL90.RadQuotWCost
import ShortestVectorLIP.WordRAM.KL90.Lemma93Cost
import ShortestVectorLIP.Cited.CFSGConsequences
import ShortestVectorLIP.Groups.HM16.Theorem
import ShortestVectorLIP.WordRAM.Bab16.WCode

/-!
# The final theorem: Theorem 1 from the cited results and the remaining word-RAM codes

This module pins down the statement of the end-to-end theorem of the formalization of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*: Theorem 1 on the word
RAM (`CompactLatticeIsomorphismTheorem`, `Statement.lean`) follows from

* **the cited results** (`CitedResults`): only structural theorems on finite groups, namely
  [Rob24] and [Col07] Theorem A of `Cited/Structural.lean` and the three results tied to the
  classification of finite simple groups (`CFSGConsequences`, `Cited/CFSGConsequences.lean`:
  [GK00], Schreier's conjecture, the Feit–Thompson theorem); [HM16] Theorem 1.1 for solvable
  groups, which Lemma 9 uses, is proved in `Groups/HM16/` (`HM16.halasiMaroti_holds`), and
  `CitedResults.halasiMaroti` gives it; Jordan's theorem [Col07, Corollary 3] is proved, with
  Müller's bound `25^{n²}`, in `Groups/Jordan.lean`, and `CitedResults.collins3` gives it. Every
  algorithm the paper cites is implemented, with a word-RAM code meeting its contract
  (`WordRAM/OracleContracts.lean`): constructive membership, the Hermite normal form, factoring
  over `ℚ`, the Voronoi-relevant vectors, the smallest shrunk subspace, the canonical labeling of
  hereditarily finite objects, the four quotient-group algorithms of [KL90] (P16(i), P15(i),
  P11(iii), P6(i)), the minimal-degree representation of a simple quotient ([LST26]) and graph
  isomorphism ([Bab16], through the vendored graph-iso-lean) (`CitedResults.MO`,
  `CitedResults.MC`, `CitedResults.O`, `CitedResults.CH`, `CitedResults.FO`, `CitedResults.CF`,
  `CitedResults.VO`, `CitedResults.CV`, `CitedResults.SO`, `CitedResults.CS`, `CitedResults.CL`,
  `CitedResults.CLC`, `CitedResults.P16`, `CitedResults.CP`, `CitedResults.O15`,
  `CitedResults.C15`, `CitedResults.O11`, `CitedResults.C11`, `CitedResults.O6`,
  `CitedResults.C6`, `CitedResults.OL`, `CitedResults.CQ`, `CitedResults.GO`,
  `CitedResults.CG`);
* **the remaining word-RAM pieces** (`RemainingCodes`; built in `FinalCompose.lean`,
  `FinalCompose2.lean` and `Cost/`, from which `Main.lean` concludes): the codes of Step 4 (one per
  instance, with the same code part on all instances), the code parts and per-instance contracts of
  the three routines of Step 5's tuple phase (`Step5TuplesW.TupSpec`), and the cost bound
  (`CostBound`: two constants `c`, `k` with `lipTime ≤ 2^{c n} (b + 1)^c` and `lipAlloc` fitting a
  word at every width `w ≥ k (n + ⌊log₂ b⌋ + 1)`, **on the instances with `n = n'`** only: the
  top-level program with the rank test of `WordRAM/Machine/TopLevel3.lean` rejects `n ≠ n'` within
  `O(b)` instructions, where `TopLevel2`'s bound `lipTime` is exponential in `n'`).

## The guarded balanced split (Level F)

Lemma 16 (`BalancedSplit`) is used in guarded form, as Corollary 1 is (`guardedPF`,
`WordRAM/Groups/PointFilter.lean`): its word-RAM code can only refine `balancedSplitF` exactly on
valid data, and validity cannot be carried by the answers of the recursion (the note of
`WordRAM/Machine/TopLevel2.lean`).

* `posDefTest Q`: `Q` is symmetric and the pivots of the symmetric elimination `ldl Q`
  (`Algorithm/GramRealize.lean`) are positive; decidable, and **equivalent to `Q.PosDef`**
  (`posDefTest_iff`). The converse of `ldl_pos` is the Sylvester-type argument: a symmetric matrix
  with nonzero pivots is `Uᵀ D U` (`ldl_factor_of_symm`, the proof of `ldl_factor` without positive
  definiteness), `U` is unit upper triangular, hence invertible (`mulVec_injective_ldl_fst`), and
  `Uᵀ D U` is positive definite for positive `D` (`Matrix.PosDef.conjTranspose_mul_mul_same`).
* `bsGuard Q S`: `2 ≤ w`, `posDefTest Q`, and every element of `S` is a `Q`-isometry; decidable.
* **`guardedBS BS`**: `run Q S = BS.run Q S` under the guard and `([], [], [])` otherwise, with
  `c = BS.c`; its specification is `BS.spec`, since the hypotheses of `BalancedSplit.spec` imply the
  guard (`bsGuard_of_posDef`). Under the guard, `Q` is positive definite and `S` consists of
  isometries (`posDef_of_bsGuard`, `isQIsometry_of_bsGuard`), so a word-RAM code of `guardedBS`
  has a total contract.
* `guardedPF_validOut`: the guarded point filter keeps `PointFilter.ValidOut`
  (`Cost/LatticeStepBounds.lean`), as it keeps `PointFilter.Pruned` (`guardedPF_pruned`).

## The cited results and the instantiation

* `CitedResults` (fields documented with their citations); `nonempty_citedResults_iff`: an
  element exists exactly when the structural results hold (with the three tied to the
  classification bundled in `CFSGConsequences`). `h.guralnickKantor` is
  `h.cfsg.guralnickKantor`; `h.halasiMaroti` is `HM16.halasiMaroti_holds` and `h.collins3` is
  `collinsCorollary3_holds`, both proved. The graph-isomorphism oracle `h.GO` is
  `Bab16.babOracle` and its code `h.CG` is `WordRAM.Bab16.babCode` (`GO_eq`, `CG_eq`).
* Derived from `h : CitedResults`: the point filter `h.PF = guardedPF (pointFilterOf …)` (Corollary
  1, Level F; pruned and with valid outputs, `h.PF_pruned`, `h.PF_validOut`, as the cost analysis
  needs) with its total word-RAM code `h.P = PointFilterClosed.pointFilterCodeFixed …` (from the
  Lemma 10 codes `h.lemma10Codes`); the Jordan constant `h.jordanConst = Σ_{i<71} 25^{i²} + 2`
  (`jordanConst_spec`, from [Col07, Theorem A] and Jordan's theorem with Müller's bound; it enters
  only the index constant `c` of the balanced split, never a program). All these definitions are
  computable: the constants `c` of the time bounds of `h.CLC`, of the [KL90] and [LST26] codes
  `h.CP`, `h.C15`, `h.C11`, `h.C6`, `h.CQ` and of the [Bab16] code `h.CG` are read off the
  existence proofs of their bounds (`extract_witness`, `Tools/ExtractWitness.lean`), and their
  programs are fixed terms (`WordRAM.SW19W.sw19CodeAll_code`,
  `WordRAM.KL90W.radQuotCodeCited_code`, `WordRAM.KL90W.SocleW.kl90SocleCodeC_code`,
  `WordRAM.KL90W.ChiefW.kl90ChiefSeriesCodeC_code`, `WordRAM.KL90W.p6CodeOf_code`,
  `WordRAM.KL90W.kl90RepCode_code`, `WordRAM.Bab16.babProgram`);
  the balanced split `h.BS = guardedBS (balancedSplitOf …)` (Lemma 16; `h.bsOf C hC` for any Jordan
  constant); the codes of the gluing `h.glueCodes` (Lemma 5).
* `Step4Code h a`, `StepCodes h` (the codes of Steps 4 and 5, assembled per instance by
  `StepCodes.subCodes` through `Step5TuplesW.subCodes`), `CostBound`, and `RemainingCodes h`.

## Main results

* `posDefTest_iff`, `guardedBS`, `guardedBS_run_of_guard`, `guardedBS_run_of_not_guard`,
  `guardedPF_validOut`.
* `CitedResults.isCompactIso_lipF`: Theorem 1's output specification for the guarded oracles;
  `CitedResults.PF_pruned`, `CitedResults.PF_validOut`.
* `StepCodes.codeData_subCodes_T4`, `StepCodes.codeData_subCodes_T5`: the code parts of the codes
  of Steps 4 and 5 are the same on every instance; `StepCodes.lipCode_resumeTime_inl_le`: the
  lattice resume transitions of the final code at the uniform bounds of `Cost/LatticeStepBounds`
  (where `h.PF_validOut` and `h.PF_pruned` are used).
* **`RemainingCodes.program_spec`**: the one fixed program `R.program`
  (`TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P R.codes.D4 R.codes.D5`, with the rank test,
  built from the cited codes and the code parts of Steps 4 and 5 only) meets Theorem 1's
  specification with the constants `max (R.c + 1) 8` and `max R.k 8`.
* **`compactLatticeIsomorphismTheorem_of_cited`**: `CitedResults → RemainingCodes h →
  CompactLatticeIsomorphismTheorem`, by `TopLevelW.compactLatticeIsomorphismTheorem_of_codes2`
  with `PF := h.PF`, `P := h.P`, `BS := h.BS`; and `compactLatticeIsomorphismTheorem_of_nonempty`
  (the same with `Nonempty CitedResults` and remaining codes for every choice of the cited data).

No existing file is changed.
-/

namespace ShortestVectorLIP

/- The definitions below are computable for Lean's code generator, including the codes of Lemma 10,
the point filter code `P`, the gluing codes, the codes of Step 5 and `RemainingCodes.program`: the
constants of the time bounds of the cited codes `CitedResults.CLC`, `CitedResults.CP`,
`CitedResults.C15`, `CitedResults.C11`, `CitedResults.C6`, `CitedResults.CQ`, `CitedResults.CG`
are computable terms, read off the existence proofs of their bounds by `extract_witness`
(`Tools/ExtractWitness.lean`: `WordRAM.SW19W.sw19Const`, `WordRAM.KL90W.radQuotConst`,
`WordRAM.KL90W.SocleW.socleConst`, `WordRAM.KL90W.ChiefW.chiefConst`, `WordRAM.KL90W.p6Const`,
`WordRAM.KL90W.kl90RepConst`, `WordRAM.Bab16.babConst` and the constants of their cited parts;
the [Bab16] constant `WordRAM.Bab16.babC` also reads static quantities of the compiled program
`babAM`), and the Jordan constant is the explicit `Σ_{i<71} 25^{i²} + 2`. Most of these constants
are far too large to evaluate, and so is the compiled program `babAM`: it must never be unfolded
or reduced in a proof (`CitedResults.GO` and `CitedResults.CG` are irreducible). -/

/-! ### The guarded balanced split (Level F) -/

namespace Algorithm

open Matrix

section PosDefTest

variable {r : ℕ}

/-- The Schur complement of a symmetric matrix is symmetric. -/
theorem schurStep_symm_of_symm {Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ}
    (hs : ∀ i j, Q j i = Q i j) (i j : Fin r) : schurStep Q j i = schurStep Q i j := by
  simp only [schurStep, of_apply]
  rw [hs i.succ j.succ]
  ring

/-- **`LDLᵀ` factorization of a symmetric matrix with nonzero pivots**: `Q = Uᵀ D U` for
`(U, D) = ldl Q` (the proof of `ldl_factor`, which uses positive definiteness only through
symmetry and nonzero pivots). -/
theorem ldl_factor_of_symm {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q j i = Q i j)
    (hp : ∀ i, (ldl Q).2 i ≠ 0) : Q = (ldl Q).1ᵀ * diagonal (ldl Q).2 * (ldl Q).1 := by
  induction r with
  | zero => ext i; exact i.elim0
  | succ r ih =>
    have ha : Q 0 0 ≠ 0 := by
      have h0 := hp 0
      rwa [ldl_snd_zero] at h0
    have hS : ∀ i j, schurStep Q i j =
        ∑ k, (ldl (schurStep Q)).1 k i * (ldl (schurStep Q)).2 k * (ldl (schurStep Q)).1 k j :=
      fun i j => by
        rw [← transpose_mul_diagonal_mul_apply]
        refine congrFun (congrFun (ih (schurStep_symm_of_symm hs) fun k => ?_) i) j
        have hk := hp k.succ
        rwa [ldl_snd_succ] at hk
    ext i j
    rw [transpose_mul_diagonal_mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp; field_simp
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [ha, hs 0 i.succ]
      | succ j =>
        simp only [ldl_fst_zero_succ, ldl_snd_zero, ldl_fst_succ_succ, ldl_snd_succ]
        rw [← hS i j]
        simp only [schurStep, of_apply]
        field_simp
        ring

/-- The factor `U` of `ldl Q` is invertible (unit upper triangular, so `det U = 1`). -/
theorem mulVec_injective_ldl_fst (Q : Matrix (Fin r) (Fin r) ℚ) :
    Function.Injective (ldl Q).1.mulVec := by
  have hT : (ldl Q).1.IsUpperTriangular := by
    intro i j hij
    exact ldl_fst_eq_zero_of_lt Q hij
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular hT]
  simp [ldl_fst_diag]

/-- **A symmetric matrix whose elimination pivots are positive is positive definite**
(Sylvester-type converse of `ldl_pos`): `Q = Uᵀ D U` with `U` invertible and `D` positive. -/
theorem posDef_of_symm_of_ldl_pos {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q j i = Q i j)
    (hp : ∀ i, 0 < (ldl Q).2 i) : Q.PosDef := by
  have hF := ldl_factor_of_symm hs fun i => (hp i).ne'
  have h := (Matrix.PosDef.diagonal hp).conjTranspose_mul_mul_same (mulVec_injective_ldl_fst Q)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [hF]
  exact h

/-- **A computable positive-definiteness test**: `Q` is symmetric (`Qᵀ = Q`) and the pivots of the
symmetric elimination `ldl Q` (`Algorithm/GramRealize.lean`) are positive. It is equivalent to
`Q.PosDef` (`posDefTest_iff`). -/
def posDefTest (Q : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  Q.IsSymm ∧ ∀ i, 0 < (ldl Q).2 i

/-- The test is decidable (an equality of rational matrices and comparisons of rationals). -/
instance (Q : Matrix (Fin r) (Fin r) ℚ) : Decidable (posDefTest Q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The test decides positive definiteness**: a rational matrix passes `posDefTest` exactly when
it is positive definite (`posDef_symm`, `ldl_pos`; conversely `posDef_of_symm_of_ldl_pos`). -/
theorem posDefTest_iff (Q : Matrix (Fin r) (Fin r) ℚ) : posDefTest Q ↔ Q.PosDef :=
  ⟨fun h => posDef_of_symm_of_ldl_pos h.1.apply h.2,
    fun hQ => ⟨Matrix.IsSymm.ext (posDef_symm hQ), ldl_pos hQ⟩⟩

end PosDefTest

section Guarded

variable {w : ℕ}

/-- **The guard of the balanced split**: `2 ≤ w`, `Q` passes the positive-definiteness test, and
every element of `S` is a `Q`-isometry (an equality of rational matrices). -/
def bsGuard (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) : Prop :=
  2 ≤ w ∧ posDefTest Q ∧ ∀ g ∈ S, IsQIsometry Q g

/-- The guard is decidable. -/
instance (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) : Decidable (bsGuard Q S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The hypotheses of `BalancedSplit.spec` imply the guard. -/
theorem bsGuard_of_posDef {Q : Matrix (Fin w) (Fin w) ℚ} {S : List (GL (Fin w) ℤ)}
    (hQ : Q.PosDef) (hS : ∀ g ∈ S, IsQIsometry Q g) (hw : 2 ≤ w) : bsGuard Q S :=
  ⟨hw, (posDefTest_iff Q).2 hQ, hS⟩

/-- **The guard is exactly the hypotheses of `BalancedSplit.spec`.** -/
theorem bsGuard_iff (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) :
    bsGuard Q S ↔ 2 ≤ w ∧ Q.PosDef ∧ ∀ g ∈ S, IsQIsometry Q g := by
  rw [bsGuard, posDefTest_iff]

/-- Under the guard, `Q` is positive definite. -/
theorem posDef_of_bsGuard {Q : Matrix (Fin w) (Fin w) ℚ} {S : List (GL (Fin w) ℤ)}
    (h : bsGuard Q S) : Q.PosDef :=
  (posDefTest_iff Q).1 h.2.1

/-- Under the guard, every element of `S` is a `Q`-isometry. -/
theorem isQIsometry_of_bsGuard {Q : Matrix (Fin w) (Fin w) ℚ} {S : List (GL (Fin w) ℤ)}
    (h : bsGuard Q S) : ∀ g ∈ S, IsQIsometry Q g :=
  h.2.2

/-- **The guarded balanced split** (Lemma 16 under a run-time guard): `BS.run Q S` when the guard
`bsGuard Q S` holds (`2 ≤ w`, `Q` positive definite by `posDefTest`, isometric `S`), and the
trivial output `([], [], [])` otherwise, with the constant `c = BS.c`. Its specification is that
of `BS`: the hypotheses of `BalancedSplit.spec` imply the guard (`bsGuard_of_posDef`). -/
def guardedBS (BS : BalancedSplit) : BalancedSplit where
  c := BS.c
  run Q S := if bsGuard Q S then BS.run Q S else ([], [], [])
  spec Q S hQ hS hw := by
    rw [ite_eq_left (bsGuard_of_posDef hQ hS hw)]
    exact BS.spec Q S hQ hS hw

/-- The guarded balanced split runs `BS` under the guard. -/
theorem guardedBS_run_of_guard (BS : BalancedSplit) {Q : Matrix (Fin w) (Fin w) ℚ}
    {S : List (GL (Fin w) ℤ)} (h : bsGuard Q S) : (guardedBS BS).run Q S = BS.run Q S :=
  ite_eq_left h

/-- The guarded balanced split returns `([], [], [])` when the guard fails. -/
theorem guardedBS_run_of_not_guard (BS : BalancedSplit) {Q : Matrix (Fin w) (Fin w) ℚ}
    {S : List (GL (Fin w) ℤ)} (h : ¬ bsGuard Q S) : (guardedBS BS).run Q S = ([], [], []) :=
  ite_eq_right h

/-- The index constant of the guarded balanced split is that of `BS`. -/
theorem guardedBS_c (BS : BalancedSplit) : (guardedBS BS).c = BS.c :=
  rfl

end Guarded

/-- **The guarded point filter has valid outputs when the point filter does**
(`PointFilter.ValidOut` of `Cost/LatticeStepBounds.lean`): it returns either `PF.run` or
`none`. -/
theorem guardedPF_validOut {PF : PointFilter} (h : PF.ValidOut) : (guardedPF PF).ValidOut := by
  intro n n' G G' C X Y r gs hC hQ hrun
  by_cases hg : pfGuard G C
  · rw [guardedPF_run_of_guard PF hg] at hrun
    exact h G G' C X Y r gs hC hQ hrun
  · rw [guardedPF_run_of_not_guard PF hg] at hrun
    exact absurd hrun (by simp)

end Algorithm

/-! ### The cited results -/

open Algorithm WordRAM

/-- **The cited results**, exactly the hypotheses of the final theorem: the structural results on
finite groups used by the proofs (`Cited/Structural.lean`, and `CFSGConsequences` for the three
tied to the classification of finite simple groups). No cited algorithm is left among them: every
algorithm the paper cites is implemented, as a Level-F oracle (`Algorithm/Oracles.lean`,
`Algorithm/CitedOracles.lean`: a function with its specification) together with a word-RAM code
computing that function within the cited bound (`WordRAM/OracleContracts.lean`). Constructive
membership, which the paper cites from [KL90], the Hermite normal form, which it cites from [KB79],
factoring over `ℚ`, which it cites from [LLL82], the Voronoi-relevant vectors, which it cites from
[MV13], the smallest shrunk subspace, which it cites from [FSG23], the canonical labeling of
hereditarily finite objects, which it cites from [SW19], the solvable radical, the socle, a chief
series and centralizers in a quotient, which it cites from [KL90, P16(i), P15(i), P11(iii),
P6(i)], the minimal-degree representation of a simple quotient, which it cites from [LST26,
Thm. 2.11], and isomorphism of vertex-colored graphs, which it cites from [Bab16], are implemented:
`CitedResults.MO`, `CitedResults.MC` are the
Schreier–Sims oracle and its word-RAM code, `CitedResults.O`, `CitedResults.CH` the modular
Hermite normal form and its word-RAM code, `CitedResults.FO`, `CitedResults.CF` the factoring
algorithm (3.5) of [LLL82] and its word-RAM code, `CitedResults.VO`, `CitedResults.CV` the Voronoi
cell algorithm of [MV13] and its word-RAM code, `CitedResults.SO`, `CitedResults.CS` the
shrunk-subspace oracle built on the deterministic algorithm of [IQS18] and its word-RAM code,
`CitedResults.CL`, `CitedResults.CLC` the canonical labeling algorithm of [SW19] (Theorem 17 of
the full version) and its word-RAM code, `CitedResults.P16`, `CitedResults.CP`,
`CitedResults.O15`, `CitedResults.C15`, `CitedResults.O11`, `CitedResults.C11`, `CitedResults.O6`,
`CitedResults.C6` the [KL90] procedures of `Algorithm/KL90/` (after Luks 1987 and 1993) and their
word-RAM codes (`WordRAM/KL90/`), `CitedResults.OL`, `CitedResults.CQ` the representation
procedure of `Algorithm/KL90/RepOracle.lean` and its word-RAM code, and `CitedResults.GO`,
`CitedResults.CG` the graph-isomorphism oracle of `Bab16/Oracle.lean` (graph-iso-lean's
quasipolynomial algorithm, without the classification) and its word-RAM code
(`WordRAM/Bab16/WCode.lean`). P16(i), P15(i) and P11(iii) rest on Schreier's conjecture and the
Feit–Thompson theorem (`h.cfsg`); P6(i), the representation procedure and graph isomorphism on
no cited result. An element exists exactly when every cited statement holds
(`nonempty_citedResults_iff`). The
structural results [GK00], [Rob24] enter through Lemma 10 (Corollary 1 and Lemma 16),
[Col07, Theorem A] through Lemma 12 (Lemma 16 only). [HM16, Theorem 1.1], which Lemma 9 (hence
Lemma 10) uses for solvable groups, is proved for them (`HM16.halasiMaroti_holds`,
`Groups/HM16/`), so it is not a field: `CitedResults.halasiMaroti` supplies it. Jordan's theorem
[Col07, Corollary 3], which Lemma 12 uses with Theorem A, is proved with Müller's bound `25^{n²}`
(`collinsCorollary3_holds`, `Groups/Jordan.lean`), so it is not a field: `CitedResults.collins3`
supplies it. The abelian
section bound of Lemma 12 is proved, in the weaker form `|U/V| ≤ |ker σ| · 2^m` that Lemma 14 uses
(`card_quotient_le_two_pow`, `Groups/AbelianQuotientBound.lean`), so [KP89] is not a hypothesis.

With no algorithm left among them, every field is a theorem, so `CitedResults` is a proposition:
the conjunction of the cited structural results (`nonempty_citedResults_iff`).
-/
structure CitedResults : Prop where
  /-- **The results tied to the classification of finite simple groups**
  (`CFSGConsequences`): [GK00, Theorem 8.1] (two-generation, used in Lemma 10;
  `CitedResults.guralnickKantor`), Schreier's conjecture and the Feit–Thompson theorem (used by
  the implementations of [KL90] P16(i), P15(i) and P11(iii): `CitedResults.P16`,
  `CitedResults.O15`, `CitedResults.O11`). -/
  cfsg : CFSGConsequences
  /-- **[Rob24, Theorem 1.2(i)], the bound on `α`** (Robinson, `RobinsonBound`): a finite subgroup
  `H` of `GL(n, ℂ)` with no alternating composition factor of degree greater than `6` (the paper's
  hypothesis; Robinson's theorem allows `151`) has a nilpotent normal subgroup of index at most
  `60^{n-1}`, that is, `[H : F(H)] ≤ 60^{n-1}` for the Fitting subgroup `F(H)`. Used in Lemma 10
  (`|S_B| ≤ 60^{d-1}`, as `F(E) ≤ R`). The abelian form (the bound on `γ`, and Corollary 1.7) is
  not used: its proof in [Rob24] is incomplete (see `RobinsonBound`). -/
  robinson : RobinsonBound
  /-- **[Col07, Theorem A]** (Collins, `CollinsTheoremA`): Jordan's theorem with index at most
  `(2n)^{42 n}` for `n ≥ 71` (weakened from Theorem A's `(n + 1)!`). Used in Lemma 12
  (`exists_jordanSectionBound`), with Jordan's theorem for every `n` (`CitedResults.collins3`,
  proved). -/
  collinsA : CollinsTheoremA

/-- **The cited results exist exactly when every cited statement holds**: the structural results
[Rob24], [Col07] Theorem A, and `CFSGConsequences` ([GK00], Schreier's conjecture, the
Feit–Thompson theorem). [HM16] is proved (`CitedResults.halasiMaroti`), and every cited algorithm
is implemented, graph isomorphism ([Bab16]) included (`CitedResults.GO`, `CitedResults.CG`), so
these are not hypotheses. -/
theorem nonempty_citedResults_iff : Nonempty CitedResults ↔
    CFSGConsequences ∧ RobinsonBound ∧ CollinsTheoremA := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.cfsg, h.robinson, h.collinsA⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, h3⟩⟩

namespace CitedResults

variable (h : CitedResults)

/-- **Jordan's theorem is not a hypothesis**: [Col07, Corollary 3] (`CollinsCorollary3`) is
proved, with Müller's bound `f(n) = 25^{n²}` (`collinsCorollary3_holds`, `Groups/Jordan.lean`).
This theorem keeps the former field name, so `h.collins3` still provides it. -/
theorem collins3 (_h : CitedResults) : CollinsCorollary3 :=
  collinsCorollary3_holds

/-- **[HM16, Theorem 1.1] is not a hypothesis**: for solvable groups, as the paper uses it in
Lemma 9 (a solvable completely reducible linear group over `𝔽_p` has a strong base of size at
most `3`, and at most `2` for `p ≥ 5`; `HalasiMaroti`), it is proved
(`HM16.halasiMaroti_holds`, `Groups/HM16/Theorem.lean`). This theorem keeps the former field name,
so `h.halasiMaroti` still provides it. -/
theorem halasiMaroti (_h : CitedResults) : HalasiMaroti :=
  HM16.halasiMaroti_holds

/-- **[GK00, Theorem 8.1]** (two-generation of finite nonabelian simple groups), one of the
results tied to the classification (`h.cfsg`). This theorem keeps the former field name, so
`h.guralnickKantor` still provides it. -/
theorem guralnickKantor (h : CitedResults) : GuralnickKantor.{0} :=
  h.cfsg.guralnickKantor

/-- **Constructive membership is not a hypothesis**: the Schreier–Sims oracle of
`Algorithm/SchreierSims.lean` (an iterative form of Sims's algorithm after Knuth), used in
Lemmas 5, 8–11 and 14–18 and Corollary 1 (orbits, stabilizers, pruning of generators).

It is irreducible, so that elaboration treats it as the former hypothesis and never unfolds the
algorithm; `MO_eq` gives its value. -/
@[irreducible] def MO (_h : CitedResults) : MembershipOracle := Algorithm.schreierSimsOracle

/-- The value of `CitedResults.MO`. -/
theorem MO_eq (h : CitedResults) : h.MO = Algorithm.schreierSimsOracle := by
  unfold MO
  rfl

/-- The word-RAM code of constructive membership (`WordRAM/Groups/SchreierSimsW6.lean`), within
`(10 (N + |S| + 1))^10` instructions, transported along `MO_eq`. -/
def MC (h : CitedResults) : MembershipCode h.MO :=
  cast (congrArg MembershipCode (MO_eq h).symm) WordRAM.schreierSimsCode

/-- **The Hermite normal form is not a hypothesis**: the modular algorithm of
`Algorithm/HNFMod.lean` (the normal form of the column lattice computed modulo `|det A|`, with the
determinant from Bareiss elimination), which the paper cites from [KB79]. Used in Lemma 1, through
`LatticeCoW.hermiteOf`. Irreducible like `MO`; `O_eq` gives its value. -/
@[irreducible] def O (_h : CitedResults) : SquareHNFOracle := Algorithm.hnfModOracle

/-- The value of `CitedResults.O`. -/
theorem O_eq (h : CitedResults) : h.O = Algorithm.hnfModOracle := by
  unfold O
  rfl

/-- The word-RAM code of the Hermite normal form (`WordRAM/Lattice/HNFModW6.lean`), within
`(12 (s + 1))^12` instructions for an input of size `s`, transported along `O_eq`. -/
def CH (h : CitedResults) : SquareHNFCode h.O :=
  cast (congrArg SquareHNFCode (O_eq h).symm) WordRAM.hnfModCode

/-- **Factoring over `ℚ` is not a hypothesis**: the factoring algorithm (3.5) of [LLL82]
(`Algorithm/FactorLLL82.lean`, `Algorithm.lll82FactorOracle`: Berlekamp modulo the least prime not
dividing `R(f, f′)`, Hensel lifting, lattice basis reduction, Theorem (3.6)), which the paper cites
for Lemma 15, hence Lemma 16. Irreducible like `MO`; `FO_eq` gives its value. -/
@[irreducible] def FO (_h : CitedResults) : FactorOracle := Algorithm.lll82FactorOracle

/-- The value of `CitedResults.FO`. -/
theorem FO_eq (h : CitedResults) : h.FO = Algorithm.lll82FactorOracle := by
  unfold FO
  rfl

/-- The word-RAM code of factoring (`WordRAM/FactorLLL82/Top.lean`), within `(33 (s + 1))^33`
instructions for an input of size `s`, transported along `FO_eq`. It is not used by the reduction
`compactLatticeIsomorphismTheorem_of_cited`: it is needed by the word-RAM code of Lemma 16, inside
the remaining codes of Step 4. -/
def CF (h : CitedResults) : FactorCode h.FO :=
  cast (congrArg FactorCode (FO_eq h).symm) WordRAM.lll82FactorCode

/-- **The Voronoi-relevant vectors are not a hypothesis**: the deterministic Voronoi cell algorithm
of [MV13, Sec. 2–4 and Thm. 4.10 of the full version] (`Algorithm/VoronoiMV13.lean`,
`Algorithm.mv13VoronoiOracle`: LLL preprocessing, RankReduce, CVPP, VRelevant on `2B_n`, VFilter),
used in Lemma 2 and Theorem 2. Irreducible like `MO`; `VO_eq` gives its value. -/
@[irreducible] def VO (_h : CitedResults) : VoronoiOracle := Algorithm.mv13VoronoiOracle

/-- The value of `CitedResults.VO`. -/
theorem VO_eq (h : CitedResults) : h.VO = Algorithm.mv13VoronoiOracle := by
  unfold VO
  rfl

/-- The word-RAM code of the Voronoi cell algorithm (`WordRAM/MV13/Code.lean`), within
`2^{32 k} (32 (s + 1))^32` instructions for rank `k` and input size `s`, transported along
`VO_eq`. -/
def CV (h : CitedResults) : VoronoiCode h.VO :=
  cast (congrArg VoronoiCode (VO_eq h).symm) WordRAM.mv13VoronoiCode

/-- **The smallest shrunk subspace is not a hypothesis**: the oracle of `Algorithm/ShrunkIQS.lean`
(`Algorithm.iqsShrunkSubspaceOracle`: a blow-up certificate from the deterministic algorithm of
[IQS18] Thm. 1.5 with the constructive regularity lemma [IQS18] Lemma 4.1, the second Wong
sequence of [FSG23] Lemmas 6.3 and 6.6, and the orthogonal projector with the denominator bound of
[FSG23] Thm. 3.14), which the paper cites from [FSG23, Thms. 3.14–3.15] for Lemma 7. Irreducible
like `MO`; `SO_eq` gives its value. -/
@[irreducible] def SO (_h : CitedResults) : ShrunkSubspaceOracle :=
  Algorithm.iqsShrunkSubspaceOracle

/-- The value of `CitedResults.SO`. -/
theorem SO_eq (h : CitedResults) : h.SO = Algorithm.iqsShrunkSubspaceOracle := by
  unfold SO
  rfl

/-- The word-RAM code of the smallest shrunk subspace (`WordRAM/IQS/IqsAssembly.lean`), within
`(2883 (s + 1))^2883` instructions for an input of size `s`, transported along `SO_eq`. -/
def CS (h : CitedResults) : ShrunkSubspaceCode h.SO :=
  cast (congrArg ShrunkSubspaceCode (SO_eq h).symm) WordRAM.iqsShrunkSubspaceCode

/-- **The canonical labeling of hereditarily finite objects is not a hypothesis**: the algorithm
of Schweitzer and Wiebking (`Algorithm.sw19Oracle`, `Algorithm/CanonSW19.lean`: CL_Point, CL_Diag,
CL_Int, CL_Hyper, CL_Set and CL_Object of Lemmas 3, 5, 8, 12, 15 and Theorem 17 of the full
version, over the Schreier–Sims oracle, as a fuelled recursion), which the paper cites from
[SW19] for Corollary 1. Irreducible like `MO`; `CL_eq` gives its value. -/
@[irreducible] def CL (_h : CitedResults) : CanonLabelingOracle := Algorithm.sw19Oracle

/-- The value of `CitedResults.CL`. -/
theorem CL_eq (h : CitedResults) : h.CL = Algorithm.sw19Oracle := by
  unfold CL
  rfl

/-- The word-RAM code of the canonical labeling (`WordRAM/SW19/CoCostAll.lean`: the six
procedures as one coroutine on the generic driver, one fixed program), within
`2^{c N} (c (s + 1))^c` instructions for an object over `Fin N` of size `s`, transported along
`CL_eq`. Irreducible, so that elaboration treats it as the former hypothesis and never unfolds the
SW19 code; `CLC_eq` gives its value. -/
@[irreducible] def CLC (h : CitedResults) : CanonLabelingCode h.CL :=
  cast (congrArg CanonLabelingCode (CL_eq h).symm) WordRAM.SW19W.sw19CodeAll

/-- The value of `CitedResults.CLC`. -/
theorem CLC_eq (h : CitedResults) :
    h.CLC = cast (congrArg CanonLabelingCode (CL_eq h).symm) WordRAM.SW19W.sw19CodeAll := by
  unfold CLC
  rfl

/-- **The solvable radical of a quotient is not a hypothesis**: [KL90, P16(i)] for every `K ⊴ G`
(`Algorithm.KL90.kl90SolvableRadicalOracleCited`, `Algorithm/KL90/SocleBridge.lean` and
`Algorithm/KL90/RadQuot*.lean`: the radical chain of Luk93 §9 with SOL-NORM, a recursion through
the simple factors of the socle and the action on them, over the Schreier–Sims oracle), which the
paper cites for Lemma 9. Its specification is correct given Schreier's conjecture and the
Feit–Thompson theorem (`h.cfsg`). Irreducible like `MO`; `P16_eq` gives its value. -/
@[irreducible] def P16 (h : CitedResults) : QuotientSolvableRadicalOracle :=
  Algorithm.KL90.kl90SolvableRadicalOracleCited h.MO h.cfsg.feitThompson h.cfsg.schreier

/-- The value of `CitedResults.P16`. -/
theorem P16_eq (h : CitedResults) :
    h.P16 =
      Algorithm.KL90.kl90SolvableRadicalOracleCited h.MO h.cfsg.feitThompson h.cfsg.schreier := by
  unfold P16
  rfl

/-- The word-RAM code of the solvable radical (`WordRAM/KL90/RadQuotWCost.lean`,
`WordRAM.KL90W.radQuotCodeCited` with the radical-chain code `radImagesCodeOf` over the
Lemma-9.3′ code `lemma93CodeOf`, the centralizer code `centralizerCodeOf` and the socle-factor
code `SfLoopW.sfCodeW` with Luks's simplicity test `PnsConcreteW.roundCode h.MC`; one fixed
program, `radQuotCodeCited_code`), within `(c (s + 1))^c` instructions, transported along
`P16_eq`. Irreducible, so that elaboration treats it as the former hypothesis and never unfolds
the [KL90] code; `CP_eq` gives its value. -/
@[irreducible] def CP (h : CitedResults) : QuotientSolvableRadicalCode h.P16 :=
  cast (congrArg QuotientSolvableRadicalCode (P16_eq h).symm)
    (KL90W.radQuotCodeCited h.MO h.cfsg.feitThompson h.cfsg.schreier h.MC
      (KL90W.radImagesCodeOf h.MC (KL90W.lemma93CodeOf h.MC) (KL90W.centralizerCodeOf h.MC))
      (KL90W.centralizerCodeOf h.MC)
      (KL90W.SfLoopW.sfCodeW h.MC (KL90W.pnsFnCodeOf (KL90W.PnsConcreteW.roundCode h.MC) h.MC)
        (KL90W.centralizerCodeOf h.MC) (KL90W.pnsSizeOK_pnsFn h.MO))
      (KL90W.radTimeLemma93Const_spec h.MC) (KL90W.centralizerConst_spec h.MC)
      (KL90W.sfLoopConst_spec h.MC).2)

/-- The value of `CitedResults.CP`. -/
theorem CP_eq (h : CitedResults) :
    h.CP = cast (congrArg QuotientSolvableRadicalCode (P16_eq h).symm)
      (KL90W.radQuotCodeCited h.MO h.cfsg.feitThompson h.cfsg.schreier h.MC
        (KL90W.radImagesCodeOf h.MC (KL90W.lemma93CodeOf h.MC) (KL90W.centralizerCodeOf h.MC))
        (KL90W.centralizerCodeOf h.MC)
        (KL90W.SfLoopW.sfCodeW h.MC (KL90W.pnsFnCodeOf (KL90W.PnsConcreteW.roundCode h.MC) h.MC)
          (KL90W.centralizerCodeOf h.MC) (KL90W.pnsSizeOK_pnsFn h.MO))
        (KL90W.radTimeLemma93Const_spec h.MC) (KL90W.centralizerConst_spec h.MC)
        (KL90W.sfLoopConst_spec h.MC).2) := by
  unfold CP
  rfl

/-- **The socle of a quotient is not a hypothesis**: [KL90, P15(i)] on the inputs of Lemma 10
(`K` the solvable radical; `Algorithm.KL90.kl90SocleOracle`, `Algorithm/KL90/SocleBridge.lean`
and `Algorithm/KL90/Socle*.lean`: the radical chain, then the simple factors of the socle by
Luks's simplicity test of Luk87 §5, their conjugates and a centralizer recursion, over the
Schreier–Sims oracle). Its specification is correct given Schreier's conjecture and the
Feit–Thompson theorem (`h.cfsg`). Irreducible like `MO`; `O15_eq` gives its value. -/
@[irreducible] def O15 (h : CitedResults) : QuotientSocleOracle :=
  Algorithm.KL90.kl90SocleOracle h.MO h.cfsg.feitThompson h.cfsg.schreier

/-- The value of `CitedResults.O15`. -/
theorem O15_eq (h : CitedResults) :
    h.O15 = Algorithm.KL90.kl90SocleOracle h.MO h.cfsg.feitThompson h.cfsg.schreier := by
  unfold O15
  rfl

/-- The word-RAM code of the socle (`WordRAM/KL90/PNSWCost.lean`,
`WordRAM.KL90W.SocleW.kl90SocleCodeC` with the centralizer code `centralizerCodeOf` and the
radical-chain code `radImagesCodeOf` over the Lemma-9.3′ code `lemma93CodeOf`; one fixed program,
`SocleW.kl90SocleCodeC_code`), within `(c (s + 1))^c` instructions, transported along `O15_eq`.
Irreducible, so that elaboration treats it as the former hypothesis and never unfolds the [KL90]
code; `C15_eq` gives its value. -/
@[irreducible] def C15 (h : CitedResults) : QuotientSocleCode h.O15 :=
  cast (congrArg QuotientSocleCode (O15_eq h).symm)
    (KL90W.SocleW.kl90SocleCodeC h.MC (KL90W.centralizerCodeOf h.MC)
      (KL90W.radImagesCodeOf h.MC (KL90W.lemma93CodeOf h.MC) (KL90W.centralizerCodeOf h.MC))
      h.cfsg.feitThompson h.cfsg.schreier (KL90W.centralizerConst_spec h.MC)
      (KL90W.radTimeLemma93Const_spec h.MC))

/-- The value of `CitedResults.C15`. -/
theorem C15_eq (h : CitedResults) :
    h.C15 = cast (congrArg QuotientSocleCode (O15_eq h).symm)
      (KL90W.SocleW.kl90SocleCodeC h.MC (KL90W.centralizerCodeOf h.MC)
        (KL90W.radImagesCodeOf h.MC (KL90W.lemma93CodeOf h.MC) (KL90W.centralizerCodeOf h.MC))
        h.cfsg.feitThompson h.cfsg.schreier (KL90W.centralizerConst_spec h.MC)
        (KL90W.radTimeLemma93Const_spec h.MC)) := by
  unfold C15
  rfl

/-- **Centralizers in a quotient are not a hypothesis**: [KL90, P6(i)] on the inputs of Lemma 10
(`K` the solvable radical; `Algorithm.KL90.kl90CentralizerOracle`,
`Algorithm/KL90/RadicalSpec.lean`: the centralizer in the image of the radical chain, Luk93
Prop. 7.3, pulled back, over the Schreier–Sims oracle). It uses no cited result. Irreducible like
`MO`; `O6_eq` gives its value. -/
@[irreducible] def O6 (h : CitedResults) : QuotientCentralizerOracle :=
  Algorithm.KL90.kl90CentralizerOracle h.MO

/-- The value of `CitedResults.O6`. -/
theorem O6_eq (h : CitedResults) : h.O6 = Algorithm.KL90.kl90CentralizerOracle h.MO := by
  unfold O6
  rfl

/-- The word-RAM code of the centralizers (`WordRAM/KL90/Lemma93Cost.lean`,
`WordRAM.KL90W.p6CodeOf h.MC`; one fixed program, `p6CodeOf_code`), within `(c (s + 1))^c`
instructions, transported along `O6_eq`. Irreducible, so that elaboration treats it as the former
hypothesis and never unfolds the [KL90] code; `C6_eq` gives its value. -/
@[irreducible] def C6 (h : CitedResults) : QuotientCentralizerCode h.O6 :=
  cast (congrArg QuotientCentralizerCode (O6_eq h).symm) (KL90W.p6CodeOf h.MC)

/-- The value of `CitedResults.C6`. -/
theorem C6_eq (h : CitedResults) :
    h.C6 = cast (congrArg QuotientCentralizerCode (O6_eq h).symm) (KL90W.p6CodeOf h.MC) := by
  unfold C6
  rfl

/-- **A chief series of a quotient is not a hypothesis**: [KL90, P11(iii)] on the inputs of
Lemma 10 (`Algorithm.KL90.kl90ChiefSeriesOracle`, `Algorithm/KL90/SocleBridge.lean` and
`Algorithm/KL90/ChiefSeries.lean`: the chain of maximal normal subgroups from the top, by Luk87 §6,
with Luks's simplicity test of Luk87 §5, over the Schreier–Sims oracle). Its specification is
correct given Schreier's conjecture and the Feit–Thompson theorem (`h.cfsg`). Irreducible like
`MO`; `O11_eq` gives its value. -/
@[irreducible] def O11 (h : CitedResults) : QuotientChiefSeriesOracle :=
  Algorithm.KL90.kl90ChiefSeriesOracle h.MO h.cfsg.feitThompson h.cfsg.schreier

/-- The value of `CitedResults.O11`. -/
theorem O11_eq (h : CitedResults) :
    h.O11 = Algorithm.KL90.kl90ChiefSeriesOracle h.MO h.cfsg.feitThompson h.cfsg.schreier := by
  unfold O11
  rfl

/-- The word-RAM code of the chief series (`WordRAM/KL90/PNSWCost.lean`,
`WordRAM.KL90W.ChiefW.kl90ChiefSeriesCodeC` with Luks's simplicity test
`PnsConcreteW.roundCode h.MC`; one fixed program, `ChiefW.kl90ChiefSeriesCodeC_code`), within
`(c (s + 1))^c` instructions, transported along `O11_eq`. Irreducible, so that elaboration treats
it as the former hypothesis and never unfolds the [KL90] code; `C11_eq` gives its value. -/
@[irreducible] def C11 (h : CitedResults) : QuotientChiefSeriesCode h.O11 :=
  cast (congrArg QuotientChiefSeriesCode (O11_eq h).symm)
    (WordRAM.KL90W.ChiefW.kl90ChiefSeriesCodeC h.MC h.cfsg.feitThompson h.cfsg.schreier)

/-- The value of `CitedResults.C11`. -/
theorem C11_eq (h : CitedResults) :
    h.C11 = cast (congrArg QuotientChiefSeriesCode (O11_eq h).symm)
      (WordRAM.KL90W.ChiefW.kl90ChiefSeriesCodeC h.MC h.cfsg.feitThompson h.cfsg.schreier) := by
  unfold C11
  rfl

/-- **The minimal-degree representation of a simple quotient is not a hypothesis**: [LST26,
Thm. 2.11] (`Algorithm.KL90.kl90SimpleQuotientRepOracle`, `Algorithm/KL90/RepOracle.lean`: the
coset trick of Luk87 §6, the primitive action on the cosets of a maximal subgroup containing `K`,
and, for alternating quotients, the order test and the natural-action search after Kantor, over
the Schreier–Sims oracle), which the paper cites for Lemma 10. It uses no cited result; its
minimality is proved on the input class of `SimpleQuotientRepOracle.minimal` (`G/K ≅ Alt(t)`,
`t ≥ 5`). Irreducible like `MO`; `OL_eq` gives its value. -/
@[irreducible] def OL (h : CitedResults) : SimpleQuotientRepOracle :=
  Algorithm.KL90.kl90SimpleQuotientRepOracle h.MO

/-- The value of `CitedResults.OL`. -/
theorem OL_eq (h : CitedResults) : h.OL = Algorithm.KL90.kl90SimpleQuotientRepOracle h.MO := by
  unfold OL
  rfl

/-- The word-RAM code of the representation (`WordRAM/KL90/RepW10.lean`,
`WordRAM.KL90W.kl90RepCode h.MC`; one fixed program, `WordRAM.KL90W.kl90RepCode_code`), within
`(c (s + 1))^c` instructions, `s = N + |gG| + |gK|`, transported along `OL_eq`. Irreducible, so
that elaboration treats it as the former hypothesis and never unfolds the code; `CQ_eq` gives its
value. -/
@[irreducible] def CQ (h : CitedResults) : SimpleQuotientRepCode h.OL :=
  cast (congrArg SimpleQuotientRepCode (OL_eq h).symm) (WordRAM.KL90W.kl90RepCode h.MC)

/-- The value of `CitedResults.CQ`. -/
theorem CQ_eq (h : CitedResults) :
    h.CQ = cast (congrArg SimpleQuotientRepCode (OL_eq h).symm)
      (WordRAM.KL90W.kl90RepCode h.MC) := by
  unfold CQ
  rfl

/-- **Graph isomorphism is not a hypothesis**: the oracle `Bab16.babOracle` (`Bab16/Oracle.lean`:
`run Γ Δ` decides whether a colored isomorphism `Fin Γ.n ≃ Fin Δ.n` exists, for all colored
graphs), which the paper cites from [Bab16] for Step 1 of `Shell_D` (the base case). The
quasipolynomial algorithm of the vendored graph-iso-lean, which does not use the classification
of finite simple groups, computes it as a closed program of graph-iso-lean's cost language
(`Bab16.babEntry_runs`, from `GraphIso.Wielandt.mainSolve_final`). It uses no cited result.
Irreducible like `MO`; `GO_eq` gives its value. -/
@[irreducible] def GO (_h : CitedResults) : GraphIsoOracle := Bab16.babOracle

/-- The value of `CitedResults.GO`. -/
theorem GO_eq (h : CitedResults) : h.GO = Bab16.babOracle := by
  unfold GO
  rfl

/-- The word-RAM code of graph isomorphism (`WordRAM/Bab16/WCode.lean`, `WordRAM.Bab16.babCode`:
graph-iso-lean's closed program compiled by a verified compiler to an abstract machine, which the
fixed program `WordRAM.Bab16.babProgram` runs on the word RAM), within
`2^{c (log₂ (n + 2))^c}` instructions, `n = Γ.n + Δ.n`, with the computable constant
`c = WordRAM.Bab16.babC`, transported along `GO_eq`. Irreducible, so that elaboration treats it as
the former hypothesis and never unfolds the compiled program; `CG_eq` gives its value. -/
@[irreducible] def CG (h : CitedResults) : GraphIsoCode h.GO :=
  cast (congrArg GraphIsoCode (GO_eq h).symm) WordRAM.Bab16.babCode

/-- The value of `CitedResults.CG`. -/
theorem CG_eq (h : CitedResults) :
    h.CG = cast (congrArg GraphIsoCode (GO_eq h).symm) WordRAM.Bab16.babCode := by
  unfold CG
  rfl

/-- **The point filter of the final theorem** (Corollary 1, Level F): `pointFilterOf` (Lemma 10
from [HM16] (proved), [GK00], [Rob24], the [KL90] and [LST26] oracles, the canonical labeling of
[SW19]) under the guard `pfGuard` (`guardedPF`). -/
def PF : PointFilter :=
  guardedPF (pointFilterOf h.halasiMaroti h.guralnickKantor h.robinson h.CL h.MO h.P16 h.O15
    h.O11 h.O6 h.OL)

/-- The codes of Lemma 10 on the word RAM (`Lemma10W.Codes`): constructive membership, [KL90]
P16(i), P15(i), P11(iii), P6(i) and [LST26]. -/
def lemma10Codes : Lemma10W.Codes h.MO h.P16 h.O15 h.O11 h.O6 h.OL :=
  ⟨h.MC, h.CP, h.C15, h.C11, h.C6, h.CQ⟩

/-- **Corollary 1 on the word RAM** (total contract `ShellCoW.PointFilterCode` for `h.PF`):
`PointFilterClosed.pointFilterCodeFixed` from the membership code, the canonical labeling code and
the codes of Lemma 10. It is the program of `PointFilterW.pointFilterCodeOfCodes`
(`pointFilterCodeFixed_code`, `rfl`) with the repaired time bound of
`WordRAM/Groups/PointFilter5.lean` (Lemma 10's bound at the bit lengths of the Gram matrix, and the
point filter charged only when the guard holds); the first bound is not single-exponential
(`Cost/PointFilterClosed.lean`). -/
def P : ShellCoW.PointFilterCode h.PF :=
  WordRAM.PointFilterClosed.pointFilterCodeFixed h.halasiMaroti h.guralnickKantor h.robinson h.MC
    h.CLC h.lemma10Codes

/-- The point filter of the final theorem is pruned (`PointFilter.Pruned`, used by the answer
heights of `Cost/AnswerHeights.lean` and the lattice-step bounds of
`Cost/LatticeStepBounds.lean`). -/
theorem PF_pruned : h.PF.Pruned :=
  pruned_guardedPF_pointFilterOf h.halasiMaroti h.guralnickKantor h.robinson h.CL h.MO h.P16 h.O15
    h.O11 h.O6 h.OL

/-- The point filter of the final theorem has valid outputs on valid cosets
(`PointFilter.ValidOut`, used by the lattice-step bounds of `Cost/LatticeStepBounds.lean`):
`guardedPF_validOut` and `validOut_pointFilterOf`. -/
theorem PF_validOut : h.PF.ValidOut :=
  guardedPF_validOut (validOut_pointFilterOf h.halasiMaroti h.guralnickKantor h.robinson h.CL h.MO
    h.P16 h.O15 h.O11 h.O6 h.OL)

/-- **The balanced split for a Jordan constant** `C` (Lemma 16, Level F): `balancedSplitOf` (from
[Col07] through `C`, the hypotheses of Lemma 10 and the oracles, including [LLL82]) under
the guard `bsGuard` (`guardedBS`). Its `run` does not depend on `C` (`bsOf_run`). -/
def bsOf (C : ℕ) (hC : JordanSectionBound.{0} C) : BalancedSplit :=
  guardedBS (balancedSplitOf C hC h.halasiMaroti h.guralnickKantor h.robinson h.MO h.P16 h.O15
    h.O11 h.O6 h.OL h.FO)

/-- The `run` of `h.bsOf C hC` is the guarded `balancedSplitF`, for every Jordan constant. -/
theorem bsOf_run (C : ℕ) (hC : JordanSectionBound.{0} C) {w : ℕ} (Q : Matrix (Fin w) (Fin w) ℚ)
    (S : List (GL (Fin w) ℤ)) :
    (h.bsOf C hC).run Q S = if bsGuard Q S then
      BalancedSplitF.balancedSplitF h.MO h.P16 h.O15 h.O11 h.O6 h.OL h.FO Q S else ([], [], []) :=
  rfl

/-- **A Jordan constant**, explicitly `Σ_{i<71} 25^{i²} + 2`: the constant of the uniform form of
Jordan's theorem (`collins_uniform_of`) for [Col07, Theorem A] and Jordan's theorem with Müller's
bound `25^{n²}` (`jordan_finite_GL`, which proves [Col07, Corollary 3]). It does not depend on `h`
(the argument keeps the notation `h.jordanConst`), and it enters only the index constant `c` of the
balanced split `h.BS`, never a function or a program. -/
def jordanConst (_h : CitedResults) : ℕ := (∑ i ∈ Finset.range 71, 25 ^ (i ^ 2)) + 2

/-- The constant is a Jordan constant (`jordanSectionBound_of`, `collins_uniform_of` with
[Col07, Theorem A] `h.collinsA` and `jordan_finite_GL`). -/
theorem jordanConst_spec : JordanSectionBound.{0} h.jordanConst :=
  jordanSectionBound_of (collins_uniform_of (f := fun n => 25 ^ (n ^ 2)) h.collinsA
    fun n _ G hG => @jordan_finite_GL n G hG)

/-- **The balanced split of the final theorem** (Lemma 16, guarded): `h.bsOf` at the Jordan
constant `h.jordanConst`. -/
def BS : BalancedSplit :=
  h.bsOf h.jordanConst h.jordanConst_spec

/-- The `run` of `h.BS` is the guarded `balancedSplitF` (computable; independent of the choice of
the Jordan constant). -/
theorem BS_run {w : ℕ} (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)) :
    h.BS.run Q S = if bsGuard Q S then
      BalancedSplitF.balancedSplitF h.MO h.P16 h.O15 h.O11 h.O6 h.OL h.FO Q S else ([], [], []) :=
  rfl

/-- **Theorem 1's output specification for the oracles of the final theorem** (`isCompactIso_lipF`
with the guarded point filter `h.PF` and the guarded balanced split `h.BS`). -/
theorem isCompactIso_lipF {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) (hG' : G'.PosDef) :
    (lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO G G').IsCompactIso G G' :=
  Algorithm.isCompactIso_lipF _ _ _ _ _ _ _ hG hG'

/-- **The codes of the gluing** (Lemma 5; `GlueW.GlueCodes`): the point filter `h.P`, the
membership code and the normal form code. -/
def glueCodes : GlueW.GlueCodes h.PF h.MO h.O :=
  ⟨h.P, h.MC, h.CH⟩

/-- The code part of Step 5's tuple phase (`Step5TuplesW.TupData`) with the gluing codes
`h.glueCodes` and the code parts `X`, `M`, `C` of its three routines. -/
def tupData (X : Step5TuplesW.CtxData) (M : Step5TuplesW.MTabData) (C : Step5TuplesW.CosetData) :
    Step5TuplesW.TupData h.PF h.MO h.O :=
  ⟨h.glueCodes, X, M, C⟩

end CitedResults

/-! ### The remaining word-RAM pieces -/

/-- **A word-RAM code of Step 4 on the instance `a`**: a transition code of the coroutine
`step4Co h.BS h.PF h.MO (hermiteOf h.O) a.G a.G'` (Step 4 with Lemma 18 and Corollary 2, using the
guarded balanced split and point filter) for the shared representations `LatticeCoW.coRep`, whose
argument representation accepts the argument records written by the shell step (`arg4`, the
field of `ShellCoW.SubCodes`). -/
structure Step4Code (h : CitedResults) (a : Instance) where
  /-- The transition code. -/
  T4 : TransitionCode (LatticeCoW.coRep a.G a.G')
    (step4Co h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O) a.G a.G')
  /-- The argument records of Step 4 written by the shell step are arguments of `T4`. -/
  arg4 : ∀ {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {X : List (Vec a.n)} {ρ : ℚ} {X' : List (Vec a.n')}
    {ρ' : ℚ} {W : List (Vec a.n)} {W' : List (Vec a.n')},
    branchF h.SO (LatticeCoW.hermiteOf h.O) d a.G a.G' X X' ρ ρ' = .cut4 W W' →
    ShellCoW.Step4ArgAt w m p (d, X, X', W, W') f → T4.ArgAt.At w m p (d, X, X', W, W') f

/-- **The codes of Steps 4 and 5** (built in `FinalCompose.lean`), with instance-independent code
parts:

* Step 4: a code `step4 a` on every instance `a`, all with the same code part `D4`
  (`TopLevelW.codeData`: register count, programs and roles);
* Step 5: the code parts `tupX`, `tupM`, `tupC` of the three routines of the tuple phase (the data
  of a frame, the table of the cosets `M_{z,z'}`, the coset `C_w`), which with the gluing codes
  `h.glueCodes` form the code part `h.tupData tupX tupM tupC`, and their contracts
  `Step5TuplesW.TupSpec` on every instance. The rest of Step 5 (frame, greedy pivots, level
  comparisons, the tuple loop) is built (`Step5TuplesW.subCodes`). -/
structure StepCodes (h : CitedResults) where
  /-- The code part of the codes of Step 4, the same on every instance. -/
  D4 : TopLevelW.CodeData
  /-- The code of Step 4 on each instance. -/
  step4 : ∀ a : Instance, Step4Code h a
  /-- Instance independence of Step 4: every `step4 a` has the code part `D4`. -/
  step4_codeData : ∀ a : Instance, TopLevelW.codeData (step4 a).T4 = D4
  /-- The code part of the routine computing the data of a frame (`CtxSpec`). -/
  tupX : Step5TuplesW.CtxData
  /-- The code part of the routine computing the table of the cosets `M_{z,z'}` (`MTabSpec`). -/
  tupM : Step5TuplesW.MTabData
  /-- The code part of the routine computing the coset `C_w` (`CosetSpec`). -/
  tupC : Step5TuplesW.CosetData
  /-- The contracts of the three routines on each instance. -/
  tupSpec : ∀ a : Instance,
    Step5TuplesW.TupSpec h.PF h.MO h.O a.G a.G' (h.tupData tupX tupM tupC)

namespace StepCodes

variable {h : CitedResults} (K : StepCodes h)

/-- **The codes of Steps 4 and 5 on the instance `a`** (`ShellCoW.SubCodes`): `step4 a` and the
Step 5 transitions of `Step5TuplesW.subCodes` with the tuple contracts `tupSpec a`. -/
def subCodes (a : Instance) :
    ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') h.O h.SO a.G a.G'
      (step4Co h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O) a.G a.G')
      (step5Co h.PF h.MO (LatticeCoW.hermiteOf h.O) a.G a.G') :=
  Step5TuplesW.subCodes (K.step4 a).T4 (K.step4 a).arg4 (Step5CoW.compat_coRep a.G a.G')
    (K.tupSpec a)

/-- **The code part of the Step 5 codes**: that of the Step 5 transitions at the reference
instance with the tuple code part `Step5TuplesW.tupleDataOf (h.tupData tupX tupM tupC)`. -/
def D5 : TopLevelW.CodeData :=
  TopLevelW.codeData (Step5TriplesW.transitionCode TopLevelW.refRep_compat5
    (TopLevelW.refTuple h.PF h.MO (LatticeCoW.hermiteOf h.O)
      (Step5TuplesW.tupleDataOf (h.tupData K.tupX K.tupM K.tupC))))

/-- The Step 4 code on every instance has the code part `D4`. -/
theorem codeData_subCodes_T4 (a : Instance) : TopLevelW.codeData (K.subCodes a).T4 = K.D4 :=
  K.step4_codeData a

/-- **Instance independence of Step 5**: the Step 5 code on every instance has the code part `D5`
(`Step5TuplesW.codeData_transitionCode`). -/
theorem codeData_subCodes_T5 (a : Instance) : TopLevelW.codeData (K.subCodes a).T5 = K.D5 :=
  Step5TuplesW.codeData_transitionCode (Step5CoW.compat_coRep a.G a.G') (K.tupSpec a)

/-- **The lattice resume transitions of the final code** (Theorem 3 for the lattice step:
`WordRAM.LatticeStepBounds.lipCode_resumeTime_inl_le` for the guarded point filter `h.PF`, whose
outputs are valid and pruned, `h.PF_validOut` and `h.PF_pruned`): for positive definite `G`, `G'`
with entries of height at most `b₀ ≥ 2` and a point filter cost bound `PB` on the arguments of the
backward pass (`PointFilterTimeLe`), every executed resume transition of a suspended lattice step
of `lipCode … (K.subCodes a)` costs at most `latticeStepBound … + 40` instructions. A step of
the cost bound `CostBound`. -/
theorem lipCode_resumeTime_inl_le (a : Instance) (hG : a.G.PosDef) (hG' : a.G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (a.G i j) ≤ b₀) (hGH' : ∀ i j, ht (a.G' i j) ≤ b₀) (w : ℕ)
    {ρ PB : ℕ} (hnρ : a.n ≤ ρ)
    (hPB : WordRAM.LatticeStepBounds.PointFilterTimeLe h.P w a.G a.G' h.SO.c b₀ ρ PB)
    {r'' : Req a.n a.n'} {s : LatticeCoState a.n a.n'} {ans : Ans a.n a.n'}
    (hex : LipExecResume h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' r''
      (Sum.inl s) ans) :
    (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)).resumeTime w
        (Sum.inl s) ans ≤
      WordRAM.LatticeStepBounds.latticeStepBound h.CV.c h.CH.c a.n a.n' ρ
        (latticeStepHt h.SO.c a.n a.n' b₀) PB + 40 :=
  WordRAM.LatticeStepBounds.lipCode_resumeTime_inl_le h.BS h.MO h.CV h.CH h.CS h.CG h.P
    (K.subCodes a) h.PF_validOut h.PF_pruned hG hG' h2 hGH hGH' w hnρ hPB hex

end StepCodes

/-- **The cost bound** (the hypothesis `hbd` of
`TopLevelW.compactLatticeIsomorphismTheorem_of_codes2`) for the codes `K` and constants `c`, `k`:
on every instance **with `n = n'`** and positive definite Gram matrices, at every width
`w ≥ k (n + ⌊log₂ b⌋ + 1)` (`logWidth k (2ⁿ b)`), `2 ≤ w`, the cells of the top-level program fit
a word (`lipAlloc`), and its instruction bound `lipTime` is at most `2^{c n} (b + 1)^c`. Instances
with `n ≠ n'` need no hypothesis: the program with the rank test (`TopLevelW.refTopProgram2`)
rejects them within `O(b)` instructions. The proof of the bound uses the properties of the guarded
point filter `h.PF_validOut`, `h.PF_pruned` (as in `StepCodes.lipCode_resumeTime_inl_le`). -/
def CostBound (h : CitedResults) (K : StepCodes h) (c k : ℕ) : Prop :=
  ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ,
    Cslib.WordRAM.logWidth k (2 ^ a.n * a.bits) ≤ w →
      2 ≤ w ∧
        Cslib.WordRAM.Fits w
          (TopLevelW.lipAlloc h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w) ∧
        TopLevelW.lipTime h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w ≤
          2 ^ (c * a.n) * (a.bits + 1) ^ c

/-- **What remains to prove Theorem 1 on the word RAM, given the cited results**: the codes of
Steps 4 and 5 with instance-independent code parts (`StepCodes`), and constants `c`, `k` with the
cost bound `CostBound` on the instances with `n = n'` (heights of Lemma 20, the node bound, the
cited bounds). -/
structure RemainingCodes (h : CitedResults) where
  /-- The codes of Steps 4 and 5. -/
  codes : StepCodes h
  /-- The exponent of the time bound `2^{c n} (b + 1)^c`. -/
  c : ℕ
  /-- The width constant: words of at least `k (n + ⌊log₂ b⌋ + 1)` bits. -/
  k : ℕ
  /-- The cost bound. -/
  bound : CostBound h codes c k

namespace RemainingCodes

variable {h : CitedResults} (R : RemainingCodes h)

/-- **The one fixed program of Theorem 1** (`TopLevelW.refTopProgram2`, with the rank test): the
top-level program of the reference transition code, built from the cited codes `h.CV`, `h.CH`,
`h.CS`, `h.CG`, the point filter code `h.P` and the code parts `D4`, `D5` of Steps 4 and 5 only (no
instance data, no Jordan constant). It is computable: the time constants of the cited codes it
carries are computable terms (`extract_witness`, `Tools/ExtractWitness.lean`). -/
def program : Cslib.WordRAM.Program .standard
    (14 + (TopLevelW.refMachineCode h.CV h.CH h.CS h.CG h.P R.codes.D4 R.codes.D5).r + 277) :=
  TopLevelW.refTopProgram2 h.CV h.CH h.CS h.CG h.P R.codes.D4 R.codes.D5

/-- **Theorem 1 for the program `R.program`**, with the time exponent `max (R.c + 1) 8` and the
width constant `max R.k 8`: on every instance with positive definite Gram matrices, at every width
`w ≥ max R.k 8 · (n + ⌊log₂ b⌋ + 1)`, the program started on the input `bitWords (encInstance a)`
returns the encoding of a correct answer (`Answer.IsCompactIso`) within
`2^{c' n} (b + 1)^{c'}` instructions, `c' = max (R.c + 1) 8` (`TopLevelW.refTopProgram2_spec`). -/
theorem program_spec : ∀ a : Instance, a.G.PosDef → a.G'.PosDef → ∀ w : ℕ,
    Cslib.WordRAM.logWidth (max R.k 8) (2 ^ a.n * a.bits) ≤ w →
      ∃ (ans : Answer a.n a.n') (steps : ℕ),
        Cslib.WordRAM.ExecutesList w R.program
            (Cslib.WordRAM.State.init (bitWords (encInstance a)))
            (bitWords (encAnswer a.n a.n' ans)) steps ∧
          steps ≤ 2 ^ (max (R.c + 1) 8 * a.n) * (a.bits + 1) ^ max (R.c + 1) 8 ∧
          ans.IsCompactIso a.G a.G' :=
  TopLevelW.refTopProgram2_spec h.PF h.BS h.MO h.O h.VO h.GO h.SO h.CV h.CH h.CS h.CG h.P
    R.codes.D4 R.codes.D5 R.codes.subCodes R.codes.codeData_subCodes_T4
    R.codes.codeData_subCodes_T5 R.c R.k R.bound

end RemainingCodes

/-! ### The final theorem -/

/-- **Theorem 1 on the word RAM from the cited results and the remaining codes.** Given the cited
results `h` (the structural results [Rob24], [Col07] Theorem A and the consequences of the
classification `h.cfsg` ([GK00], Schreier's conjecture, the Feit–Thompson theorem); `h` also
provides the implemented algorithms with their codes, [Bab16] included, and the proved [HM16]
(`h.halasiMaroti`) and Jordan's theorem (`h.collins3`)) and the remaining
pieces `R` (the codes of Steps 4 and 5 with instance-independent code parts, and the cost bound on
the instances with `n = n'`), `CompactLatticeIsomorphismTheorem` holds, with the one program
`R.program` (`RemainingCodes.program_spec`). Proof:
`TopLevelW.compactLatticeIsomorphismTheorem_of_codes2` (the top-level program with the rank test)
with the guarded point filter `h.PF = guardedPF (pointFilterOf …)`, its code
`h.P = PointFilterClosed.pointFilterCodeFixed …`, and the guarded balanced split
`h.BS = guardedBS (balancedSplitOf …)`. -/
theorem compactLatticeIsomorphismTheorem_of_cited (h : CitedResults) (R : RemainingCodes h) :
    CompactLatticeIsomorphismTheorem :=
  TopLevelW.compactLatticeIsomorphismTheorem_of_codes2 h.PF h.BS h.MO h.O h.VO h.GO h.SO h.CV h.CH
    h.CS h.CG h.P R.codes.D4 R.codes.D5 R.codes.subCodes R.codes.codeData_subCodes_T4
    R.codes.codeData_subCodes_T5 R.c R.k R.bound

/-- **Theorem 1 on the word RAM, propositional form**: if the cited results hold
(`nonempty_citedResults_iff`) and, for every proof of the cited results, the remaining codes
exist, then `CompactLatticeIsomorphismTheorem` holds. -/
theorem compactLatticeIsomorphismTheorem_of_nonempty (hC : Nonempty CitedResults)
    (hR : ∀ h : CitedResults, Nonempty (RemainingCodes h)) : CompactLatticeIsomorphismTheorem := by
  obtain ⟨h⟩ := hC
  obtain ⟨R⟩ := hR h
  exact compactLatticeIsomorphismTheorem_of_cited h R

end ShortestVectorLIP
