import SingleExponentialLIP.Cost.ShellStepBounds
import SingleExponentialLIP.WordRAM.CostMono2

/-!
# Uniform bounds for the shell transitions of the driver (Lemma 20, Theorem 3)

`Cost/DriverCost.lean` reduces the running time of the stack driver of Algorithm 1.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* to a bound `B` on each
executed transition (`TopLevelW.time_lipCode_le`); `Cost/LatticeStepBounds.lean` bounds the lattice
transitions. This module bounds the **shell transitions** of `TopLevelW.lipCode` (the shell step
`ShellCoW.transitionCode` of `Shell_D`, §3.3), on the executed transitions of `lipF`, at the
uniform heights of Lemma 20 (`Cost/ShellStepBounds.lean`), and combines both into one uniform bound
for all transitions.

## The costs

`ShellCoW.startTime K w (D, X, ρ, X', ρ') = preCost + dispatchCost`: `preCost` charges the integral
bases of both spans (`spanCost`, [KB79]), Steps 1–2 (`branchCost`: the two [FSG23] calls and
`BranchW`) and `4 D`; `dispatchCost` charges, by branch, `30` (reject), the base cases of Step 1
(`baseCost`: `BaseCaseW`, with the [Bab16] call), the start of Step 3 (`step3Cost`: two section and
two projection bases), or the start of the codes `T4`, `T5` of Steps 4 and 5. The resume time is
`step3ResumeTime + 30` for Step 3 (`finishCost` after the second answer: the product, the singleton
records, the point filter of Corollary 1, and on success the rebasing `rebCost`), or the resume of
`T4`, `T5` plus `80`. The dispatcher of `lipCode` adds `40`.

## Main definitions (namespace `WordRAM.ShellStepBounds`)

* Component bounds, explicit in the library's cost functions: `spanTimeBound`, `spanAllocBound`
  (`SpanBasisW` on at most `A` vectors of height at most `H`), `branchBound` (Steps 1–2),
  `baseBound` (Step 1's base cases), `sectBound`, `step3Bound` (Step 3's start), `prodBound`,
  `rebBound`, `finishBound` (Step 3's end).
* The hypotheses: **`SubTimeLe S w B4 B5`** (the start and resume times of `S.T4`, `S.T5` are at
  most `B4`, `B5` at the arguments and states that occur in the executed recursion of `lipF`,
  characterized by `LipExecStart`/`LipExecResume`; Level-F facts about them:
  `ShellStepBounds.shellReqFacts_of_lipExecStart`, `step4_of_lipExecResume`,
  `step5_of_lipExecResume_facts`, `step5PivotFacts_of_lipExecStart` (Eq. (34): `A^k ≤ 2^{32 d}`
  for the candidate tuples of Step 5)), and **`ShellPointFilterTimeLe P w G G' c b₀ PB`** (the point
  filter costs at most `PB` on the cosets and singleton records of Step 3's end).
* **`shellStepBound CG cS cO cH n n' H FH PB B4 B5`**: the sum of the bounds of all branches, with
  the uniform heights `H = shellHt c n n' b₀`, `FH = filterHt c n n' b₀`; linear in `PB`, `B4`,
  `B5`.
* `lipStepBound`: `latticeStepBound` (at rank `max n n'`) plus `shellStepBound` plus `40`.

## Main results

* `startTime_shell_le`, **`lipCode_startTime_shell_le`**: every executed start of a shell request
  costs at most `shellStepBound … (+ 40 in lipCode)`.
* `resumeTime_shell_le`, **`lipCode_resumeTime_inr_le`**: every executed resume of a suspended shell
  step (`Sum.inr st`) costs at most `shellStepBound … (+ 40)`.
* **`lipCode_transition_le`**: one uniform bound `lipStepBound` for all executed transitions
  (lattice and shell) of `lipCode`, under `PointFilter.ValidOut`, `PointFilter.Pruned`, the point
  filter bounds of the lattice step (`LatticeStepBounds.PointFilterTimeLe`) and of Step 3
  (`ShellPointFilterTimeLe`) with the same `PB`, and `SubTimeLe`;
  **`time_lipCode_le_lipStepBound`**: the driver runs within
  `2 · 2^{2^199 n} (lipStepBound + 34) + 10` instructions; `PointFilterTimeLeAll` (one point
  filter hypothesis implying both, `.lattice`, `.shell`) and
  `time_lipCode_le_of_pointFilterTimeLeAll`.

## Notes

* **The base cases are bounded through the window test.** `baseCost` contains the [Bab16] contract
  bound `citedQuasiPolyBound c (2 (A + A²)) = 2^{c ⌊log₂(2 (A + A²) + 2)⌋^c}` (`A² (A² + 2)` calls),
  which at the trivial bound `A ≤ blockA n = 2 (2^n − 1)` would be `2^{Θ(n^c)}`; the base cases
  run only for `|X| ≤ 1` or `window |X| < g(D)`, so `|X| < baseA n = 2^{2 g(n)}`, `g(n) = max 8
  ⌈log₂ 2n⌉³` (`ShellStepBounds.length_lt_baseA_of_branchF`), and the bound is
  `2^{c (4 g(n) + O(1))^c} = 2^{O(log^{3c} n)}`.
* **Charged in every branch.** `preCost` contains `branchCost` (both [FSG23] calls and the whole of
  `BranchW`) even when Step 1 rejects or selects a base case, since `branchCost` bounds the code
  `branch1` that runs before the dispatch; its arguments are polynomial in `A ≤ 2^{n+1}` and the
  heights, so this is harmless.
* `rebCost` is charged at the coset filtered at the end of Step 3 before rebasing; its heights are
  bounded by `filterHt` through `PointFilter.ValidOut` (`ShellStepBounds.step3Finish_facts`).
* Closed forms (polynomial bounds of the library cost functions) are not treated here.
-/

namespace SingleExponentialLIP.WordRAM.ShellStepBounds

open Cslib.WordRAM Algorithm SingleExponentialLIP.ShellStepBounds

variable {n n' : ℕ}

/-! ### Integral bases of spans (`SpanBasisW`) -/

/-- The size bound `A + m + A (m (2 h))` of `ratVecListSize` for at most `A` vectors of dimension
`m` with entries of height at most `h` (`SectionsW.ratVecListSize_le`). -/
def listSize (m A h : ℕ) : ℕ := A + m + A * (m * (2 * h))

/-- The instruction bound of `SpanBasisW` on at most `A` vectors of dimension `m` with entries of
height at most `h`: the [KB79] contract bound at the size `augSize A m (listSize m A h)` and the
polynomial parts. -/
def spanTimeBound (c m A h : ℕ) : ℕ :=
  citedPolyBound c (SpanBasisW.augSize A m (listSize m A h)) +
    HNFW.polyTime A (m + A) (SpanBasisW.augSize A m (listSize m A h)) +
    SpanBasisW.polyTime A m (listSize m A h)

/-- The allocation bound of `SpanBasisW` (as `spanTimeBound`). -/
def spanAllocBound (c m A h : ℕ) : ℕ :=
  citedPolyBound c (SpanBasisW.augSize A m (listSize m A h)) +
    HNFW.polyAlloc A (m + A) (SpanBasisW.augSize A m (listSize m A h)) +
    SpanBasisW.polyAlloc A m (listSize m A h)

variable {O : SquareHNFOracle}

/-- `ratVecListSize` at the uniform bounds. -/
theorem ratVecListSize_le_listSize {m : ℕ} {L : List (Vec m)} {A h : ℕ} (hA : L.length ≤ A)
    (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ h) : SpanBasisW.ratVecListSize L ≤ listSize m A h := by
  have h₁ := SectionsW.ratVecListSize_le hL
  have h₂ : L.length * (m * (2 * h)) ≤ A * (m * (2 * h)) := Nat.mul_le_mul_right _ hA
  unfold listSize
  omega

/-- **`SpanBasisW.time` at the uniform bounds.** -/
theorem spanTime_le_bound (CH : SquareHNFCode O) {m : ℕ} {L : List (Vec m)} {A h : ℕ}
    (hA : L.length ≤ A) (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ h) :
    SpanBasisW.time CH L ≤ spanTimeBound CH.c m A h := by
  have hS := ratVecListSize_le_listSize hA hL
  have h₁ := SectionsW.spanTime_le CH hA hS
  have h₂ := SectionsW.callBound_intRows_le CH hA hS
  unfold spanTimeBound
  omega

/-- **`SpanBasisW.alloc` at the uniform bounds.** -/
theorem spanAlloc_le_bound (CH : SquareHNFCode O) {m : ℕ} {L : List (Vec m)} {A h : ℕ}
    (hA : L.length ≤ A) (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ h) :
    SpanBasisW.alloc CH L ≤ spanAllocBound CH.c m A h := by
  have hS := ratVecListSize_le_listSize hA hL
  have h₁ := SectionsW.spanAlloc_le CH hA hS
  have h₂ := SectionsW.callBound_intRows_le CH hA hS
  unfold spanAllocBound
  omega

/-- **`ShellCoW.spanCost` at the uniform bounds.** -/
theorem spanCost_le_bound (CH : SquareHNFCode O) {m : ℕ} {L : List (Vec m)} {A h : ℕ}
    (hA : L.length ≤ A) (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ h) :
    ShellCoW.spanCost CH L ≤ spanTimeBound CH.c m A h + spanAllocBound CH.c m A h + 10 := by
  have h₁ := spanTime_le_bound CH hA hL
  have h₂ := spanAlloc_le_bound CH hA hL
  unfold ShellCoW.spanCost
  omega

/-! ### Steps 1–2 (`BranchW` and the [FSG23] calls) -/

/-- **The bound of Steps 1–2** for dimensions `n`, `n'`, at most `A` points and stars per side,
integral bases of at most `d` vectors, heights at most `H` and the block parameter at most `D`: the
two [FSG23] contract bounds at `DichotomyW.familySizeBound` (constant `cS` of the code) and the
fixed parts of `BranchW` at the bit bound `2 H` (constant `cO` of the oracle). -/
def branchBound (cS cO n n' A d H D : ℕ) : ℕ :=
  2 * (citedPolyBound cS (DichotomyW.familySizeBound n d A (2 * H)) +
      citedPolyBound cS (DichotomyW.familySizeBound n' d A (2 * H))) +
    ShellBranchW.BranchW.time cO n n' A d A A (2 * H) (2 * H) D +
    ShellBranchW.BranchW.alloc cO n n' A d A A (2 * H) (2 * H) + 30

variable {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The height bound `branchHt` of Steps 1–2 under `ShellReqFacts`. -/
theorem branchHt_le {H D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hf : ShellReqFacts (LatticeCoW.hermiteOf O) SO G G' H D X ρ X' ρ') :
    ShellCoW.branchHt O G G' X X' ρ ρ' ≤ H := by
  unfold ShellCoW.branchHt ShellCoW.baseHt
  exact max_le (max_le (max_le (max_le (htMat_le_iff.2 hf.htG) (htMat_le_iff.2 hf.htG'))
    (max_le (htPts_le_iff.2 hf.htX) (htPts_le_iff.2 hf.htX'))) (max_le hf.htρ hf.htρ'))
    (max_le (htPts_le_iff.2 hf.htSpan) (htPts_le_iff.2 hf.htSpan'))

/-- The height bound `baseHt` of the base cases under `ShellReqFacts`. -/
theorem baseHt_le {H D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hf : ShellReqFacts (LatticeCoW.hermiteOf O) SO G G' H D X ρ X' ρ') :
    ShellCoW.baseHt G G' X X' ≤ H := by
  unfold ShellCoW.baseHt
  exact max_le (max_le (htMat_le_iff.2 hf.htG) (htMat_le_iff.2 hf.htG'))
    (max_le (htPts_le_iff.2 hf.htX) (htPts_le_iff.2 hf.htX'))

/-- The [FSG23] call size of one side at the uniform bounds. -/
theorem familySize_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {X : List (Vec m)} {ρ : ℚ}
    {A d H : ℕ} (hXA : X.length ≤ A) (hd : (spanBasis (LatticeCoW.hermiteOf O) X).length ≤ d)
    (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H)
    (hS : ∀ v ∈ spanBasis (LatticeCoW.hermiteOf O) X, ∀ k, ht (v k) ≤ H) :
    intMatFamilySize (dichotomyMatrices (spanBasis (LatticeCoW.hermiteOf O) X)
      (starListsF M X ρ (thresholdF M X ρ))) ≤ DichotomyW.familySizeBound m d A (2 * H) := by
  have hBV : ∀ v ∈ spanBasis (LatticeCoW.hermiteOf O) X, ∀ j, ratBits (v j) ≤ 2 * H :=
    fun v hv j => (SectionsW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 (hS v hv j))
  have hUs : ∀ L ∈ starListsF M X ρ (thresholdF M X ρ), ∀ v ∈ L, ∀ j, ratBits (v j) ≤ 2 * H :=
    fun L hL v hv j => (SectionsW.ratBits_le_two_mul_ht _).trans
      (Nat.mul_le_mul_left 2 (hX v (mem_of_mem_starListsF hL hv) j))
  refine (DichotomyW.intMatFamilySize_dichotomyMatrices_le hBV hUs).trans ?_
  exact DichotomyW.familySizeBound_mono le_rfl hd
    ((length_starListsF_le M X ρ _).trans hXA) le_rfl

/-- **`ShellCoW.branchCost` at the uniform bounds**: at most `branchBound` with `A = blockA n`
points, `d = n`, the height `H` and `D ≤ n`. -/
theorem branchCost_le (CS : ShrunkSubspaceCode SO) {H D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ}
    (hf : ShellReqFacts (LatticeCoW.hermiteOf O) SO G G' H D X ρ X' ρ') :
    ShellCoW.branchCost CS O G G' X X' ρ ρ' D ≤ branchBound CS.c SO.c n n' (blockA n) n H n := by
  have hXA : X.length ≤ blockA n := hf.length_le.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hX'A : X'.length ≤ blockA n :=
    hf.length_le'.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hd : (spanBasis (LatticeCoW.hermiteOf O) X).length ≤ n := hf.span_length.trans hf.le_left
  have hd' : (spanBasis (LatticeCoW.hermiteOf O) X').length ≤ n :=
    hf.span_length'.trans hf.le_left
  have hs : (starListsF G X ρ (thresholdF G X ρ)).length ≤ blockA n :=
    (length_starListsF_le G X ρ _).trans hXA
  have hs' : (starListsF G' X' ρ' (thresholdF G' X' ρ')).length ≤ blockA n :=
    (length_starListsF_le G' X' ρ' _).trans hX'A
  have hb := branchHt_le hf
  have f₁ := citedPolyBound_mono (le_refl CS.c) (familySize_le (O := O) (M := G) (ρ := ρ) hXA hd
    hf.htX hf.htSpan)
  have f₂ := citedPolyBound_mono (le_refl CS.c) (familySize_le (O := O) (M := G') (ρ := ρ') hX'A
    hd' hf.htX' hf.htSpan')
  have t₁ : ShellBranchW.BranchW.time SO.c n n' X.length
      (spanBasis (LatticeCoW.hermiteOf O) X).length (starListsF G X ρ (thresholdF G X ρ)).length
      (starListsF G' X' ρ' (thresholdF G' X' ρ')).length
      (2 * ShellCoW.branchHt O G G' X X' ρ ρ') (2 * ShellCoW.branchHt O G G' X X' ρ ρ') D ≤
      ShellBranchW.BranchW.time SO.c n n' (blockA n) n (blockA n) (blockA n) (2 * H) (2 * H) n :=
    ShellBranchW.BranchW.time_mono le_rfl le_rfl le_rfl hXA hd hs hs'
      (Nat.mul_le_mul_left 2 hb) (Nat.mul_le_mul_left 2 hb) hf.le_left
  have t₂ : ShellBranchW.BranchW.alloc SO.c n n' X.length
      (spanBasis (LatticeCoW.hermiteOf O) X).length (starListsF G X ρ (thresholdF G X ρ)).length
      (starListsF G' X' ρ' (thresholdF G' X' ρ')).length (2 * ShellCoW.branchHt O G G' X X' ρ ρ')
      (2 * ShellCoW.branchHt O G G' X X' ρ ρ') ≤
      ShellBranchW.BranchW.alloc SO.c n n' (blockA n) n (blockA n) (blockA n) (2 * H) (2 * H) :=
    ShellBranchW.BranchW.alloc_mono le_rfl le_rfl le_rfl hXA hd hs hs'
      (Nat.mul_le_mul_left 2 hb) (Nat.mul_le_mul_left 2 hb)
  unfold ShellCoW.branchCost branchBound
  omega

/-! ### The base cases of Step 1 (`BaseCaseW`, [Bab16]) -/

/-- **The bound of the base cases** for dimensions `n`, `n'`, at most `A` points, integral bases
of at most `d` vectors and heights at most `H`: `BaseCaseW.time` and `alloc` with the [KB79] part
of `PointCosetW` at `spanTimeBound`/`spanAllocBound` and the [Bab16] part `GramTransporterW` at `A`
points (`A² (A² + 2)` calls of the contract bound `citedQuasiPolyBound`). -/
def baseBound {GO : GraphIsoOracle} (CG : GraphIsoCode GO) (cH n n' A d H : ℕ) : ℕ :=
  (GramTableW.time n A (BaseCosetsW.BaseCaseW.inBits H) (BaseCosetsW.BaseCaseW.inBits H) +
      GramTableW.time n' A (BaseCosetsW.BaseCaseW.inBits H) (BaseCosetsW.BaseCaseW.inBits H) +
      GramTransporterW.time CG A (BaseCosetsW.BaseCaseW.gramDigits n n' H) +
      (spanTimeBound cH n A H + BaseCosetsW.PointCosetW.tailTime n n' A d (A * A) H + 30) + 40 +
      BaseCosetsW.ZeroCosetW.time + 40) +
    (GramTableW.alloc n A (BaseCosetsW.BaseCaseW.inBits H) (BaseCosetsW.BaseCaseW.inBits H) +
      GramTableW.alloc n' A (BaseCosetsW.BaseCaseW.inBits H) (BaseCosetsW.BaseCaseW.inBits H) +
      GramTransporterW.alloc CG A A +
      (spanAllocBound cH n A H + BaseCosetsW.PointCosetW.tailAlloc n n' A d (A * A) H) +
      BaseCosetsW.ZeroCosetW.alloc + 4) + 20

/-- **`ShellCoW.baseCost` at the uniform bounds**: for at most `A` points (in the base cases,
`A = baseA n`), at most `baseBound` with `d = n`. -/
theorem baseCost_le {GO : GraphIsoOracle} (CG : GraphIsoCode GO) (CH : SquareHNFCode O)
    {H D A : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hf : ShellReqFacts (LatticeCoW.hermiteOf O) SO G G' H D X ρ X' ρ') (hXA : X.length ≤ A) :
    ShellCoW.baseCost CG CH G G' X X' ≤ baseBound CG CH.c n n' A n H := by
  have hb := baseHt_le hf
  have hd : (spanBasis O.toHNFOracle.toHermiteOracle X).length ≤ n :=
    hf.span_length.trans hf.le_left
  have hAA : X.length * X.length ≤ A * A := Nat.mul_le_mul hXA hXA
  have hi := BaseCosetsW.BaseCaseW.inBits_mono hb
  have g₁ := GramTableW.time_mono (le_refl n) hXA hi hi
  have g₂ := GramTableW.time_mono (le_refl n') hXA hi hi
  have g₃ := GramTableW.alloc_mono (le_refl n) hXA hi hi
  have g₄ := GramTableW.alloc_mono (le_refl n') hXA hi hi
  have g₅ := GramTransporterW.time_mono (C := CG) hXA
    (BaseCosetsW.BaseCaseW.gramDigits_mono (le_refl n) (le_refl n') hb)
  have g₆ := GramTransporterW.alloc_mono (C := CG) hXA hXA
  have s₁ := spanTime_le_bound CH hXA (fun x hx k => (hf.htX x hx k))
  have s₂ := spanAlloc_le_bound CH hXA (fun x hx k => (hf.htX x hx k))
  have p₁ := BaseCosetsW.PointCosetW.tailTime_mono (le_refl n) (le_refl n') hXA hd hAA hb
  have p₂ := BaseCosetsW.PointCosetW.tailAlloc_mono (le_refl n) (le_refl n') hXA hd hAA hb
  unfold ShellCoW.baseCost BaseCosetsW.BaseCaseW.time BaseCosetsW.BaseCaseW.mainTime
    BaseCosetsW.PointCosetW.time BaseCosetsW.BaseCaseW.alloc BaseCosetsW.PointCosetW.alloc baseBound
  omega

/-! ### The start of Step 3 (section and projection bases) -/

/-- The bound of one section basis (`ShellCoW.sectCost`) in dimension `m` for at most `k` generators
and `r` cut vectors of height at most `H` (`SectionBasisW.time_le`, `alloc_le`). -/
def sectBound (c m k r H : ℕ) : ℕ :=
  2 * (citedPolyBound c (SpanBasisW.augSize k m (SectionsW.projHt m k r H)) +
      citedPolyBound c (SpanBasisW.augSize k m (SectionBasisW.comboSize m k r H))) +
    SectionBasisW.polyTime m k r H + SectionBasisW.polyAlloc m k r H + 20

/-- **`ShellCoW.sectCost` at the uniform bounds.** -/
theorem sectCost_le (CH : SquareHNFCode O) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    {L W : List (Vec m)} {k r H : ℕ} (hk : L.length ≤ k) (hr : W.length ≤ r)
    (hH : LatticeCoW.quotH M L W ≤ H) : ShellCoW.sectCost CH M L W ≤ sectBound CH.c m k r H := by
  have hG : ∀ i j, ht (M i j) ≤ LatticeCoW.quotH M L W := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hB : ∀ b ∈ L, ∀ j, ht (b j) ≤ LatticeCoW.quotH M L W := fun b hb j =>
    (htPts_le_iff.1 le_rfl b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hW : ∀ v ∈ W, ∀ j, ht (v j) ≤ LatticeCoW.quotH M L W := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₁ := SectionBasisW.time_le CH hG hB hW
  have h₂ := SectionBasisW.alloc_le CH hG hB hW
  have m₁ : citedPolyBound CH.c (SpanBasisW.augSize L.length m
      (SectionsW.projHt m L.length W.length (LatticeCoW.quotH M L W))) ≤
      citedPolyBound CH.c (SpanBasisW.augSize k m (SectionsW.projHt m k r H)) := by
    gcongr
  have m₂ : citedPolyBound CH.c (SpanBasisW.augSize L.length m
      (SectionBasisW.comboSize m L.length W.length (LatticeCoW.quotH M L W))) ≤
      citedPolyBound CH.c (SpanBasisW.augSize k m (SectionBasisW.comboSize m k r H)) := by
    gcongr
  have m₃ := SectionBasisW.polyTime_mono (le_refl m) hk hr hH
  have m₄ := SectionBasisW.polyAlloc_mono (le_refl m) hk hr hH
  unfold ShellCoW.sectCost sectBound
  omega

/-- **`ShellCoW.projCost` at the uniform bounds** (`LatticeCoW.quotCost_le`). -/
theorem projCost_le (CH : SquareHNFCode O) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    {L W : List (Vec m)} {k r H : ℕ} (hk : L.length ≤ k) (hr : W.length ≤ r)
    (hH : LatticeCoW.quotH M L W ≤ H) :
    ShellCoW.projCost CH M L W ≤ LatticeCoW.quotPoly CH.c m k r H + 20 := by
  have h₁ := LatticeCoW.quotCost_le CH M L W
  have h₂ := LatticeCoW.quotPoly_mono (le_refl CH.c) (le_refl m) hk hr hH
  unfold ShellCoW.projCost
  omega

/-- **The bound of the start of Step 3**: two section bases and two projection bases of at most `d`
generators away from at most `d` cut vectors, at the height `H`. -/
def step3Bound (c n n' d H : ℕ) : ℕ :=
  sectBound c n d d H + sectBound c n' d d H + (LatticeCoW.quotPoly c n d d H + 20) +
    (LatticeCoW.quotPoly c n' d d H + 20) + 100

/-- **`ShellCoW.step3Cost` at the uniform bounds**, in the Step 3 branch. -/
theorem step3Cost_le (CH : SquareHNFCode O) {H D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')}
    (hf : ShellReqFacts (LatticeCoW.hermiteOf O) SO G G' H D X ρ X' ρ')
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut3 W W') :
    ShellCoW.step3Cost CH G G' X X' W W' ≤ step3Bound CH.c n n' n H := by
  obtain ⟨rfl, rfl⟩ := eq_starCutF_of_branchF_eq_cut3 hbr
  have hk : (spanBasis (LatticeCoW.hermiteOf O) X).length ≤ n := hf.span_length.trans hf.le_left
  have hk' : (spanBasis (LatticeCoW.hermiteOf O) X').length ≤ n :=
    hf.span_length'.trans hf.le_left
  have hr : (starCutF SO (LatticeCoW.hermiteOf O) G X ρ).length ≤ n :=
    hf.cut_length.trans hf.le_left
  have hr' : (starCutF SO (LatticeCoW.hermiteOf O) G' X' ρ').length ≤ n :=
    hf.cut_length'.trans hf.le_left
  have hq : LatticeCoW.quotH G (spanBasis (LatticeCoW.hermiteOf O) X)
      (starCutF SO (LatticeCoW.hermiteOf O) G X ρ) ≤ H :=
    max_le (htMat_le_iff.2 hf.htG) (max_le (htPts_le_iff.2 hf.htSpan) (htPts_le_iff.2 hf.htCut))
  have hq' : LatticeCoW.quotH G' (spanBasis (LatticeCoW.hermiteOf O) X')
      (starCutF SO (LatticeCoW.hermiteOf O) G' X' ρ') ≤ H :=
    max_le (htMat_le_iff.2 hf.htG')
      (max_le (htPts_le_iff.2 hf.htSpan') (htPts_le_iff.2 hf.htCut'))
  have e₁ := sectCost_le CH hk hr hq
  have e₂ := sectCost_le CH hk' hr' hq'
  have e₃ := projCost_le CH hk hr hq
  have e₄ := projCost_le CH hk' hr' hq'
  unfold ShellCoW.step3Cost step3Bound
  omega

/-! ### The end of Step 3 (product, point filter, rebasing) -/

/-- The bound of the orthogonal product of two cosets of rank at most `n` with at most `2 n²`
generators each (`ShellCoW.prodCost`). -/
def prodBound (n : ℕ) : ℕ :=
  ProdW.time n n (2 * (n * n)) (2 * (n * n)) + ProdW.alloc n n (4 * (n * n)) + 10

/-- **`ShellCoW.prodCost` at the uniform bounds.** -/
theorem prodCost_le {C₁ C₂ : CosetF n n'} (hd : C₁.d + C₂.d ≤ n)
    (hg₁ : C₁.gens.length ≤ 2 * (n * n)) (hg₂ : C₂.gens.length ≤ 2 * (n * n)) :
    ShellCoW.prodCost C₁ C₂ ≤ prodBound n := by
  have h₁ := ProdW.time_mono (by omega : C₁.d ≤ n) (by omega : C₂.d ≤ n) hg₁ hg₂
  have h₂ := ProdW.alloc_mono (by omega : C₁.d ≤ n) (by omega : C₂.d ≤ n)
    (by omega : C₁.gens.length + C₂.gens.length ≤ 4 * (n * n))
  unfold ShellCoW.prodCost prodBound
  omega

/-- **The bound of the rebasing to `spanBasis X`** (`ShellCoW.rebCost`) for at most `A` points of
height at most `H` and a coset of rank at most `n` with at most `2 n²` generators and
`htCoset ≤ FH`. -/
def rebBound (cH n n' A H FH : ℕ) : ℕ :=
  (spanTimeBound cH n A H + RebaseListW.time n n' n (FH + H) (2 * FH) (2 * FH) (2 * (n * n)) +
      20) +
    (spanAllocBound cH n A H + RebaseListW.alloc n n' n (FH + H) (2 * FH) (2 * FH) (2 * (n * n))) +
    10

/-- **`ShellCoW.rebCost` at the uniform bounds.** -/
theorem rebCost_le (CH : SquareHNFCode O) {C : CosetF n n'} {X : List (Vec n)} {A H FH : ℕ}
    (hXA : X.length ≤ A) (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H)
    (hS : ∀ v ∈ spanBasis (LatticeCoW.hermiteOf O) X, ∀ k, ht (v k) ≤ H) (hd : C.d ≤ n)
    (hC : htCoset C ≤ FH) (hm : C.gens.length ≤ 2 * (n * n)) :
    ShellCoW.rebCost CH C X ≤ rebBound CH.c n n' A H FH := by
  have h₁ := spanTime_le_bound CH hXA hX
  have h₂ := spanAlloc_le_bound CH hXA hX
  have hr : ShellCoW.rebHt O C X ≤ FH + H :=
    max_le (hC.trans (Nat.le_add_right _ _)) ((htPts_le_iff.2 hS).trans (Nat.le_add_left _ _))
  have h₃ := RebaseListW.time_mono (le_refl n) (le_refl n') hd hr (Nat.mul_le_mul_left 2 hC)
    (Nat.mul_le_mul_left 2 hC) hm
  have h₄ := RebaseListW.alloc_mono (le_refl n) (le_refl n') hd hr (Nat.mul_le_mul_left 2 hC)
    (Nat.mul_le_mul_left 2 hC) hm
  unfold ShellCoW.rebCost RebaseSpanW.time RebaseSpanW.alloc rebBound
  omega

/-- **The bound of the end of Step 3** (`ShellCoW.finishCost`): the product, the singleton records
of at most `A` points per side, the point filter bound `PB`, and the rebasing. -/
def finishBound (cH n n' A H FH PB : ℕ) : ℕ :=
  prodBound n + 2 * ShellCoW.singCost A + PB + (rebBound cH n n' A H FH + 60) + 100

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {VO : VoronoiOracle}
  {GO : GraphIsoOracle}

/-- **The hypothesis on the cost of the point filter at the end of Step 3**: `P.time w G G'` is at
most `PB` on every coset `C` of rank at most `n` with at most `4 n²` generators and
`htCoset C ≤ answerHt c n n' b₀`, and the singleton records of lists `L`, `L'` of at most
`blockA n = 2 (2^n − 1)` points with entries of height at most `shellHt c n n' b₀`. These are the
arguments of the point filter in the executed Step 3 (the product `C₁.prod C₂` of the answers of
the section and projection lattices, and the configurations of the shell request,
`ShellStepBounds.step3Finish_facts`). -/
def ShellPointFilterTimeLe (P : ShellCoW.PointFilterCode PF) (w : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (c b₀ PB : ℕ) : Prop :=
  ∀ (C : CosetF n n') (L : List (Vec n)) (L' : List (Vec n')), C.d ≤ n →
    C.gens.length ≤ 4 * (n * n) → htCoset C ≤ answerHt c n n' b₀ →
    L.length ≤ blockA n → L'.length ≤ blockA n →
    (∀ x ∈ L, ∀ j, ht (x j) ≤ shellHt c n n' b₀) →
    (∀ x ∈ L', ∀ j, ht (x j) ≤ shellHt c n n' b₀) →
    P.time w G G' C (singletonRecords L) (singletonRecords L') ≤ PB

/-- **The hypotheses on the codes `S.T4`, `S.T5` of Steps 4 and 5**: their start and resume times
are at most `B4`, `B5` at the arguments and states that occur in the executed recursion of `lipF`:

* `start4`: the start of `T4` on `(D, X, X', W, W')` for every started shell request
  `Shell_D(X, X')` (`LipExecStart`) in the branch `cut4 W W'` (facts:
  `ShellStepBounds.shellReqFacts_of_lipExecStart`);
* `resume4`: the resume of `T4` in every state `s` of a resume triple
  `LipExecResume … r'' (Sum.inr (Sum.inr (Sum.inl s))) a` (facts:
  `ShellStepBounds.step4_of_lipExecResume`: a suspension of `step4Co` on the arguments of an
  executed shell call in the branch `cut4`);
* `start5`, `resume5`: the same for `T5` in the branch `stars` (facts:
  `ShellStepBounds.step5PivotFacts_of_lipExecStart`, `step5_of_lipExecResume_facts`, with Eq. (34)
  `A^k ≤ 2^{32 d}` for the `k` executed pivots). -/
structure SubTimeLe (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (VO : VoronoiOracle) (GO : GraphIsoOracle) (w B4 B5 : ℕ) : Prop where
  /-- The starts of Step 4. -/
  start4 : ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) (W : List (Vec n))
    (W' : List (Vec n')),
    LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
    branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' →
    S.T4.startTime w (D, X, X', W, W') ≤ B4
  /-- The resumes of Step 4. -/
  resume4 : ∀ (r'' : Req n n') (s : (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').σ)
    (a : Ans n n'),
    LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inr (Sum.inl s))) a →
    S.T4.resumeTime w s a ≤ B4
  /-- The starts of Step 5. -/
  start5 : ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
    LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
    branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
    S.T5.startTime w (D, X, X', ρ, ρ') ≤ B5
  /-- The resumes of Step 5. -/
  resume5 : ∀ (r'' : Req n n') (s : (step5Co PF MO (LatticeCoW.hermiteOf O) G G').σ)
    (a : Ans n n'),
    LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inr (Sum.inr s))) a →
    S.T5.resumeTime w s a ≤ B5

/-! ### The uniform bound of the shell transitions -/

/-- **The uniform bound of the shell transitions** for dimensions `n`, `n'`, the uniform heights
`H` (data of the shell requests, `shellHt`) and `FH` (filtered cosets, `filterHt`), the point
filter bound `PB` and the bounds `B4`, `B5` of the codes of Steps 4 and 5: the sum of the bounds of
all branches of the start code (`preCost`: `spanCost` twice, `branchBound`, `4 n + 60`; the base
cases at `baseA n` points; the start of Step 3; the starts of `T4`, `T5`) and of the resume code
(the end of Step 3; the resumes of `T4`, `T5`). -/
def shellStepBound {GO : GraphIsoOracle} (CG : GraphIsoCode GO) (cS cO cH n n' H FH PB B4 B5 : ℕ) :
    ℕ :=
  (spanTimeBound cH n (blockA n) H + spanAllocBound cH n (blockA n) H + 10) +
    (spanTimeBound cH n' (blockA n) H + spanAllocBound cH n' (blockA n) H + 10) +
    branchBound cS cO n n' (blockA n) n H n + 4 * n + 60 +
    (baseBound CG cH n n' (baseA n) n H + 30) + (step3Bound cH n n' n H + 30) + (B4 + 90) +
    (B5 + 90) + (finishBound cH n n' (blockA n) H FH PB + 50 + 30) + (B4 + 80) + (B5 + 80) + 200

/-- `shellStepBound` is linear in the point filter's bound and in `B4`, `B5`. -/
theorem shellStepBound_eq_add {GO : GraphIsoOracle} (CG : GraphIsoCode GO)
    (cS cO cH n n' H FH PB B4 B5 : ℕ) :
    shellStepBound CG cS cO cH n n' H FH PB B4 B5 =
      shellStepBound CG cS cO cH n n' H FH 0 0 0 + PB + 2 * B4 + 2 * B5 := by
  unfold shellStepBound finishBound
  ring

variable {CV : VoronoiCode VO} {CH : SquareHNFCode O} {CS : ShrunkSubspaceCode SO}
  {CG : GraphIsoCode GO}

/-- **The start transitions of the shell step at the uniform bounds** (Theorem 3): for positive
definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, every shell request
`Shell_D(X, X')` started in the executed recursion of `lipF` costs at most
`shellStepBound CG CS.c SO.c CH.c n n' (shellHt …) (filterHt …) PB B4 B5` instructions in the shell
step `ShellCoW.startTime ⟨CH, CS, CG, P, S⟩`, under `SubTimeLe` for the starts of Steps 4 and 5. -/
theorem startTime_shell_le (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w PB : ℕ) {B4 B5 : ℕ} (hsub : SubTimeLe S VO GO w B4 B5)
    {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ')) :
    ShellCoW.startTime (⟨CH, CS, CG, P, S⟩ : ShellCoW.ShellCodes (LatticeCoW.coRep G G') PF O GO SO
        G G' (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
        (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) w (D, X, ρ, X', ρ') ≤
      shellStepBound CG CS.c SO.c CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀) PB B4
        B5 := by
  have hf := shellReqFacts_of_lipExecStart hG hG' h2 hGH hGH' h
  have hXA : X.length ≤ blockA n := hf.length_le.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hX'A : X'.length ≤ blockA n :=
    hf.length_le'.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have s₁ := spanCost_le_bound CH hXA hf.htX
  have s₂ := spanCost_le_bound CH hX'A hf.htX'
  have b₁ := branchCost_le CS hf
  have hDn := hf.le_left
  have hpre : ShellCoW.preCost (⟨CH, CS, CG, P, S⟩ : ShellCoW.ShellCodes (LatticeCoW.coRep G G')
      PF O GO SO G G' (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) (D, X, ρ, X', ρ') =
      ShellCoW.spanCost CH X + ShellCoW.spanCost CH X' + ShellCoW.branchCost CS O G G' X X' ρ ρ' D +
        4 * D + 60 := rfl
  unfold ShellCoW.startTime
  rw [hpre]
  rcases hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' with
    _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
  · simp only [ShellCoW.dispatchCost, hbr]
    unfold shellStepBound
    omega
  · simp only [ShellCoW.dispatchCost, hbr]
    have hb := baseCost_le CG CH hf
      (((length_lt_baseA_of_branchF (Or.inl hbr)).trans_le (baseA_mono hDn)).le)
    unfold shellStepBound
    omega
  · simp only [ShellCoW.dispatchCost, hbr]
    have hb := baseCost_le CG CH hf
      (((length_lt_baseA_of_branchF (Or.inr hbr)).trans_le (baseA_mono hDn)).le)
    unfold shellStepBound
    omega
  · simp only [ShellCoW.dispatchCost, hbr]
    have hb := step3Cost_le CH hf hbr
    unfold shellStepBound
    omega
  · simp only [ShellCoW.dispatchCost, hbr]
    have hb := hsub.start4 D X ρ X' ρ' W W' h hbr
    unfold shellStepBound
    omega
  · simp only [ShellCoW.dispatchCost, hbr]
    have hb := hsub.start5 D X ρ X' ρ' h hbr
    unfold shellStepBound
    omega

/-- **The end of Step 3 at the uniform bounds**: at a resume triple `(r'', second C₁ X X', some C₂)`
of the executed recursion of `lipF`, for a point filter with valid pruned outputs whose code costs
at most `PB` on the arguments of `ShellPointFilterTimeLe`, `ShellCoW.finishCost` is at most
`finishBound CH.c n n' (blockA n) (shellHt …) (filterHt …) PB`. -/
theorem finishCost_le_of_lipExecResume (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {PB : ℕ} (hPB : ShellPointFilterTimeLe P w G G' SO.c b₀ PB) {r'' : Req n n'}
    {C₁ C₂ : CosetF n n'} {X : List (Vec n)} {X' : List (Vec n')}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inl (.second C₁ X X'))) (some C₂)) :
    ShellCoW.finishCost (⟨CH, CS, CG, P, S⟩ : ShellCoW.ShellCodes (LatticeCoW.coRep G G') PF O GO
        SO G G' (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
        (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) w C₁ C₂ X X' ≤
      finishBound CH.c n n' (blockA n) (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀) PB := by
  obtain ⟨⟨D, ρ, ρ', hf⟩, hd, hg₁, hg₂, hPht, hout⟩ :=
    step3Finish_facts hPV hPF hG hG' h2 hGH hGH' h
  have hXA : X.length ≤ blockA n := hf.length_le.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hX'A : X'.length ≤ blockA n :=
    hf.length_le'.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hp := prodCost_le hd hg₁ hg₂
  have hs₁ := LatticeStepBounds.singCost_mono hXA
  have hs₂ := LatticeStepBounds.singCost_mono hX'A
  have hlen : (C₁.prod C₂).gens.length ≤ 4 * (n * n) := by
    simp only [CosetF.prod, List.length_append, List.length_map]
    omega
  have hPT : P.time w G G' (C₁.prod C₂) (X.map fun v => ((0 : ℕ), [v]))
      (X'.map fun v => ((0 : ℕ), [v])) ≤ PB :=
    hPB (C₁.prod C₂) X X' hd hlen hPht hXA hX'A hf.htX hf.htX'
  unfold ShellCoW.finishCost finishBound
  rcases hrun : PF.run G G' (C₁.prod C₂) (X.map fun v => ((0 : ℕ), [v]))
      (X'.map fun v => ((0 : ℕ), [v])) with _ | ⟨r, gs⟩
  · simp only
    omega
  · obtain ⟨hgs, hht⟩ := hout r gs hrun
    have hreb := rebCost_le (n' := n') CH (C := (C₁.prod C₂).withRep r gs) hXA hf.htX hf.htSpan hd
      hht hgs
    simp only
    omega

/-- **The resume transitions of the shell step at the uniform bounds** (Theorem 3): for positive
definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, a point filter with valid pruned
outputs on valid cosets whose code costs at most `PB` on the arguments of `ShellPointFilterTimeLe`,
and `SubTimeLe` for the resumes of Steps 4 and 5, every resume transition of a suspended shell step
in the executed recursion of `lipF` (`LipExecResume … r'' (Sum.inr st) a`) costs at most
`shellStepBound CG CS.c SO.c CH.c n n' (shellHt …) (filterHt …) PB B4 B5` instructions in
`ShellCoW.resumeTime ⟨CH, CS, CG, P, S⟩`. -/
theorem resumeTime_shell_le (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {PB B4 B5 : ℕ} (hPB : ShellPointFilterTimeLe P w G G' SO.c b₀ PB)
    (hsub : SubTimeLe S VO GO w B4 B5) {r'' : Req n n'}
    {st : Step3CoState n n' ⊕ (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').σ ⊕
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inr st) a) :
    ShellCoW.resumeTime (⟨CH, CS, CG, P, S⟩ : ShellCoW.ShellCodes (LatticeCoW.coRep G G') PF O GO
        SO G G' (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
        (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) w st a ≤
      shellStepBound CG CS.c SO.c CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀) PB B4
        B5 := by
  rcases st with s | s | s
  · rcases s with ⟨X, X', W, W'⟩ | ⟨C₁, X, X'⟩ <;> rcases a with _ | C₂
    · show 20 + 30 ≤ _
      unfold shellStepBound
      omega
    · show 90 + 30 ≤ _
      unfold shellStepBound
      omega
    · show 20 + 30 ≤ _
      unfold shellStepBound
      omega
    · have hfin := finishCost_le_of_lipExecResume (CH := CH) (CS := CS) (CG := CG) P S hPV hPF hG
        hG' h2 hGH hGH' w hPB h
      show ShellCoW.finishCost _ w C₁ C₂ X X' + 50 + 30 ≤ _
      unfold shellStepBound
      omega
  · have hb := hsub.resume4 r'' s a h
    show S.T4.resumeTime w s a + 80 ≤ _
    unfold shellStepBound
    omega
  · have hb := hsub.resume5 r'' s a h
    show S.T5.resumeTime w s a + 80 ≤ _
    unfold shellStepBound
    omega

/-- **The shell transitions of `lipCode`** (`TopLevelW.lipCode`, whose dispatcher adds `40`): every
executed start transition on a shell request costs at most `shellStepBound … + 40` instructions,
under `SubTimeLe`. -/
theorem lipCode_startTime_shell_le (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w PB : ℕ) {B4 B5 : ℕ} (hsub : SubTimeLe S VO GO w B4 B5)
    {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ')) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).startTime w (.shell D X ρ X' ρ') ≤
      shellStepBound CG CS.c SO.c CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀) PB B4
        B5 + 40 :=
  Nat.add_le_add_right (startTime_shell_le P S hG hG' h2 hGH hGH' w PB hsub h) 40

/-- **The shell transitions of `lipCode`**: every executed resume transition of a suspended shell
step (`Sum.inr st`) costs at most `shellStepBound … + 40` instructions, under the hypotheses of
`resumeTime_shell_le`. -/
theorem lipCode_resumeTime_inr_le (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {PB B4 B5 : ℕ} (hPB : ShellPointFilterTimeLe P w G G' SO.c b₀ PB)
    (hsub : SubTimeLe S VO GO w B4 B5) {r'' : Req n n'}
    {st : Step3CoState n n' ⊕ (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').σ ⊕
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inr st) a) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).resumeTime w (Sum.inr st) a ≤
      shellStepBound CG CS.c SO.c CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀) PB B4
        B5 + 40 :=
  Nat.add_le_add_right (resumeTime_shell_le P S hPV hPF hG hG' h2 hGH hGH' w hPB hsub h) 40

/-! ### One uniform bound for all transitions -/

/-- **The uniform bound of all transitions of `lipCode`**: the lattice step's bound
`latticeStepBound` at rank `max n n'` and height `latticeStepHt` plus the shell step's bound
`shellStepBound` at the heights `shellHt`, `filterHt`, plus the dispatcher's `40`. -/
def lipStepBound {GO : GraphIsoOracle} (CG : GraphIsoCode GO) (cV cH cS cO n n' b₀ PB B4 B5 : ℕ) :
    ℕ :=
  LatticeStepBounds.latticeStepBound cV cH n n' (max n n') (latticeStepHt cO n n' b₀) PB +
    shellStepBound CG cS cO cH n n' (shellHt cO n n' b₀) (filterHt cO n n' b₀) PB B4 B5 + 40

/-- **Theorem 3, all transitions** (the per-transition bound `B` of `TopLevelW.time_lipCode_le`):
for positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, a point filter with valid
pruned outputs on valid cosets (`PointFilter.ValidOut`, `PointFilter.Pruned`, as `h.PF` of
`Final.lean`) whose code costs at most `PB` on the arguments of the backward pass of the lattice
step (`LatticeStepBounds.PointFilterTimeLe` at rank `max n n'`) and of the end of Step 3
(`ShellPointFilterTimeLe`), and codes of Steps 4 and 5 meeting `SubTimeLe` with `B4`, `B5`, every
executed start transition and every executed resume transition of `lipCode` costs at most
`lipStepBound CG CV.c CH.c CS.c SO.c n n' b₀ PB B4 B5` instructions. -/
theorem lipCode_transition_le (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {PB B4 B5 : ℕ} (hPBL : LatticeStepBounds.PointFilterTimeLe P w G G' SO.c b₀ (max n n') PB)
    (hPB : ShellPointFilterTimeLe P w G G' SO.c b₀ PB) (hsub : SubTimeLe S VO GO w B4 B5) :
    (∀ r', LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r' →
      (TopLevelW.lipCode BS MO CV CH CS CG P S).startTime w r' ≤
        lipStepBound CG CV.c CH.c CS.c SO.c n n' b₀ PB B4 B5) ∧
    (∀ r'' s a, LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' s a →
      (TopLevelW.lipCode BS MO CV CH CS CG P S).resumeTime w s a ≤
        lipStepBound CG CV.c CH.c CS.c SO.c n n' b₀ PB B4 B5) := by
  refine ⟨fun r' h => ?_, fun r'' s a h => ?_⟩
  · cases r' with
    | lattice B B' =>
      have := LatticeStepBounds.lipCode_startTime_lattice_le BS MO CV CH CS CG P S hG hG' h2 hGH
        hGH' w PB h
      unfold lipStepBound
      omega
    | shell D X ρ X' ρ' =>
      have := lipCode_startTime_shell_le (CV := CV) (CH := CH) (CS := CS) (CG := CG) P S hG hG' h2
        hGH hGH' w PB hsub h
      unfold lipStepBound
      omega
  · rcases s with s | st
    · have := LatticeStepBounds.lipCode_resumeTime_inl_le BS MO CV CH CS CG P S hPV hPF hG hG' h2
        hGH hGH' w (le_max_left n n') hPBL h
      unfold lipStepBound
      omega
    · have := lipCode_resumeTime_inr_le (CV := CV) (CH := CH) (CS := CS) (CG := CG) P S hPV hPF hG
        hG' h2 hGH hGH' w hPB hsub h
      unfold lipStepBound
      omega

/-- **The running time of the driver of `lipCode` at the uniform bound** (Theorem 3, the
composition of `TopLevelW.time_lipCode_le` with `lipCode_transition_le`): under the hypotheses of
`lipCode_transition_le`, the driver run with gas `2 · 2^{2^199 n}` from the top-level lattice
request on the input bases with fuel `fuelBound n` takes at most
`2 · 2^{2^199 n} (lipStepBound … + 34) + 10` instructions. -/
theorem time_lipCode_le_lipStepBound (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {PB B4 B5 : ℕ} (hPBL : LatticeStepBounds.PointFilterTimeLe P w G G' SO.c b₀ (max n n') PB)
    (hPB : ShellPointFilterTimeLe P w G G' SO.c b₀ PB) (hsub : SubTimeLe S VO GO w B4 B5) :
    MachineDriver.time (TopLevelW.lipCode BS MO CV CH CS CG P S) w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) * (lipStepBound CG CV.c CH.c CS.c SO.c n n' b₀ PB B4 B5 + 34) + 10 := by
  obtain ⟨hs, hr⟩ := lipCode_transition_le P S hPV hPF hG hG' h2 hGH hGH' w hPBL hPB hsub
  exact TopLevelW.time_lipCode_le BS MO CV CH CS CG P S hG hG' w hs hr

/-- **One hypothesis on the cost of the point filter for all transitions**: `P.time w G G'` is at
most `PB` on every coset `C` of rank at most `n` with at most `4^{n+1} + 4 n²` generators and
`htCoset C ≤ answerHt c n n' b₀`, and the singleton records of lists of at most
`blockA (max n n')` vectors with entries of height at most `relHt … + shellHt …` (source and
target). It implies the hypotheses of the lattice step (`LatticeStepBounds.PointFilterTimeLe` at
rank `max n n'`, `PointFilterTimeLeAll.lattice`) and of Step 3 (`ShellPointFilterTimeLe`,
`PointFilterTimeLeAll.shell`). -/
def PointFilterTimeLeAll (P : ShellCoW.PointFilterCode PF) (w : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (c b₀ PB : ℕ) : Prop :=
  ∀ (C : CosetF n n') (L : List (Vec n)) (L' : List (Vec n')), C.d ≤ n →
    C.gens.length ≤ 4 ^ (n + 1) + 4 * (n * n) → htCoset C ≤ answerHt c n n' b₀ →
    L.length ≤ blockA (max n n') → L'.length ≤ blockA (max n n') →
    (∀ x ∈ L, ∀ j, ht (x j) ≤
      LatticeCoW.relHt n (max n n') (latticeStepHt c n n' b₀) + shellHt c n n' b₀) →
    (∀ x ∈ L', ∀ j, ht (x j) ≤
      LatticeCoW.relHt n' (max n n') (latticeStepHt c n n' b₀) + shellHt c n n' b₀) →
    P.time w G G' C (singletonRecords L) (singletonRecords L') ≤ PB

/-- The combined hypothesis gives that of the lattice step at rank `max n n'`. -/
theorem PointFilterTimeLeAll.lattice {P : ShellCoW.PointFilterCode PF} {w c b₀ PB : ℕ}
    (h : PointFilterTimeLeAll P w G G' c b₀ PB) :
    LatticeStepBounds.PointFilterTimeLe P w G G' c b₀ (max n n') PB :=
  fun C L L' hd hg hC hL hL' hLH hL'H => h C L L' hd hg hC hL hL'
    (fun x hx j => (hLH x hx j).trans (Nat.le_add_right _ _))
    (fun x hx j => (hL'H x hx j).trans (Nat.le_add_right _ _))

/-- The combined hypothesis gives that of Step 3. -/
theorem PointFilterTimeLeAll.shell {P : ShellCoW.PointFilterCode PF} {w c b₀ PB : ℕ}
    (h : PointFilterTimeLeAll P w G G' c b₀ PB) : ShellPointFilterTimeLe P w G G' c b₀ PB :=
  fun C L L' hd hg hC hL hL' hLH hL'H => h C L L' hd (hg.trans (Nat.le_add_left _ _)) hC
    (hL.trans (LatticeStepBounds.blockA_mono (le_max_left n n')))
    (hL'.trans (LatticeStepBounds.blockA_mono (le_max_left n n')))
    (fun x hx j => (hLH x hx j).trans (Nat.le_add_left _ _))
    (fun x hx j => (hL'H x hx j).trans (Nat.le_add_left _ _))

/-- **Theorem 3, all transitions, with one point filter hypothesis**: under
`PointFilterTimeLeAll` and the other hypotheses of `lipCode_transition_le`, the driver of
`lipCode` run with gas `2 · 2^{2^199 n}` takes at most
`2 · 2^{2^199 n} (lipStepBound … + 34) + 10` instructions. -/
theorem time_lipCode_le_of_pointFilterTimeLeAll (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {PB B4 B5 : ℕ} (hPB : PointFilterTimeLeAll P w G G' SO.c b₀ PB)
    (hsub : SubTimeLe S VO GO w B4 B5) :
    MachineDriver.time (TopLevelW.lipCode BS MO CV CH CS CG P S) w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) * (lipStepBound CG CV.c CH.c CS.c SO.c n n' b₀ PB B4 B5 + 34) + 10 :=
  time_lipCode_le_lipStepBound P S hPV hPF hG hG' h2 hGH hGH' w hPB.lattice hPB.shell hsub

end SingleExponentialLIP.WordRAM.ShellStepBounds
