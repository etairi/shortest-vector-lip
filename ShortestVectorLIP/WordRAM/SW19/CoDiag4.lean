import ShortestVectorLIP.WordRAM.SW19.CoDiag
import ShortestVectorLIP.WordRAM.SW19.CoDiag3

/-!
# [SW19, Lemma 5] on the word RAM: the states and the first transition of CL_Diag (M9, W3)

The coroutine `diagCo O` of CL_Diag (`WordRAM/SW19/CoDiag.lean`) on the word RAM: the
representation of its states and the program of its first transition `diagStart O`, in the shape
of `ProcTrans 1 (diagCo O)` (`WordRAM/SW19/CoApiLayout.lean`). It proves no numbered statement of
[SW19] or of the paper.

## States (`diagStateRep O`)

* `final n`: the frame `[1, 0, n]`;
* `second n A₂`: the frame `[1, 1, n, →A₂]` (`VSetAt`);
* `branch st`: the frame of the branch loop, `branchRankRep O 1 2 1` (kind `2`).

## The first transition (`DiagW.startCode C`, `7 + (33 + bkD C)` registers)

One shared bank at `40 + j` for all routines (`DiagScanW`, `DiagLiftW`, `MinOrbitW`, `DiagEqW`,
`HalfW`, `BranchesW`, `BranchStartW`, `DiagSplitW`, and for the resumption `AnsGetW`,
`BranchResumeW`). From the request `[1, n, →A, →D]`:

1. `loadCode`: read the request; `|A|` and `A.min'` (`DiagScanW`);
2. `|A| = 0`: the answer `D` (`emptyCode`); `|A| = 1`: the request of CL_Point
   `[0, n + n, n + min A, →D]`, the frame `[1, 0, n]` (`singleCode`);
3. otherwise (`bigCode`): `liftV A` (`DiagLiftW`), `O = minOrbit D (liftV A)` (`MinOrbitW`), the
   test `O = liftV A` (`DiagEqW`); transitive: `half`, `branches`, `BranchStartW` with procedure `1`
   and kind `2` (`transCode`); intransitive: the parts `A₁ = diagOrbit`, `A₂ = diagRest`
   (`DiagSplitW`), the request `[1, n, →A₁, →D]` and the frame `[1, 1, n, →A₂]` (`intransCode`).

`exec`: the outcome record of `diagStart O (.diag n A D)` within `startCost C n |D.2| ℓ`
instructions and cells, `ℓ = diagEll D A` the number of branches of the transitive case.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### The states of CL_Diag in memory -/

section State

/-- **A state of CL_Diag** at `p`: `final n` is `[1, 0, n]`, `second n A₂` is `[1, 1, n, →A₂]`,
`branch st` is a frame of the branch loop of procedure `1` with kind `2`. -/
def DiagFrameAt (O : MembershipOracle) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : DiagSt → ℕ → Prop
  | .final n, f => p + 2 < f ∧ m p = 1 ∧ m (p + 1) = 0 ∧ m (p + 2) = n
  | .second n A₂, f => p + 3 < f ∧ m p = 1 ∧ m (p + 1) = 1 ∧ m (p + 2) = n ∧
      VSetAt w m (m (p + 3)) A₂ f
  | .branch st, f => (branchRankRep O 1 2 1).At w m p st f

variable {O : MembershipOracle} {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ}

/-- **Frame.** A state below `f` stays valid when memory below `f` is unchanged. -/
theorem DiagFrameAt.mono_mem {s : DiagSt} (h : DiagFrameAt O w m p s f)
    (hm : ∀ a < f, m' a = m a) : DiagFrameAt O w m' p s f := by
  cases s with
  | final n =>
    obtain ⟨hp, h0, h1, h2⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) hp, h2]⟩
  | second n A₂ =>
    obtain ⟨hp, h0, h1, h2, h3⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1],
      by rw [hm (p + 2) (by omega), h2], ?_⟩
    rw [hm (p + 3) hp]
    exact h3.mono_mem hm
  | branch st => exact (branchRankRep O 1 2 1).mono_mem h hm

/-- Raising the bound keeps a state valid. -/
theorem DiagFrameAt.mono {s : DiagSt} (h : DiagFrameAt O w m p s f) {f' : ℕ} (hf : f ≤ f') :
    DiagFrameAt O w m p s f' := by
  cases s with
  | final n => exact ⟨by have := h.1; omega, h.2⟩
  | second n A₂ =>
    exact ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.mono hf⟩
  | branch st => exact (branchRankRep O 1 2 1).mono h hf

/-- **The states of CL_Diag** as a memory representation. -/
def diagStateRep (O : MembershipOracle) : MemRep DiagSt :=
  ⟨DiagFrameAt O, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- The first cell of a state record is the procedure `1`. -/
theorem diagStateRep_tag {s : DiagSt} (h : (diagStateRep O).At w m p s f) : p < f ∧ m p = 1 := by
  cases s with
  | final n => exact ⟨by have := h.1; omega, h.2.1⟩
  | second n A₂ => exact ⟨by have := h.1; omega, h.2.1⟩
  | branch st => exact ⟨by have := h.1.1; omega, h.1.2.1⟩

end State

/-- The number of branches of the transitive case of CL_Diag at `(A, D)` (the orbit of
`ρ⁻¹(half D (liftV A))`, `length_branches`). -/
def diagEll {n : ℕ} (D : LCoset (n + n)) (A : Finset (Fin n)) : ℕ :=
  (subsetOrbit D.2 ((half D (liftV A)).map D.1⁻¹.toEmbedding)).length

namespace DiagW

variable {O : MembershipOracle}

/-! ### Registers -/

/-- The registers of the shared bank. -/
abbrev bkD (C : MembershipCode O) : ℕ := 112 + C.r + (40 + BranchResumeW.bkB C diagObjBuilder)

/-- The degree parameter `n`. -/
abbrev rn {M : ℕ} : Fin (7 + (33 + M)) := ⟨7, by omega⟩
/-- The focus `A`. -/
abbrev rA {M : ℕ} : Fin (7 + (33 + M)) := ⟨8, by omega⟩
/-- The allowed labelings `D`. -/
abbrev rD {M : ℕ} : Fin (7 + (33 + M)) := ⟨9, by omega⟩
/-- `n + n`. -/
abbrev rnn {M : ℕ} : Fin (7 + (33 + M)) := ⟨10, by omega⟩
/-- `|A|`. -/
abbrev rcnt {M : ℕ} : Fin (7 + (33 + M)) := ⟨11, by omega⟩
/-- The least element of `A`. -/
abbrev rfirst {M : ℕ} : Fin (7 + (33 + M)) := ⟨12, by omega⟩
/-- Address scratch. -/
abbrev rt {M : ℕ} : Fin (7 + (33 + M)) := ⟨13, by omega⟩
/-- Value scratch. -/
abbrev ru {M : ℕ} : Fin (7 + (33 + M)) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev rone {M : ℕ} : Fin (7 + (33 + M)) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev rzero {M : ℕ} : Fin (7 + (33 + M)) := ⟨16, by omega⟩
/-- `liftV A`. -/
abbrev rL {M : ℕ} : Fin (7 + (33 + M)) := ⟨17, by omega⟩
/-- `minOrbit D (liftV A)`. -/
abbrev rO {M : ℕ} : Fin (7 + (33 + M)) := ⟨18, by omega⟩
/-- `0` iff the orbit is the whole focus. -/
abbrev rneq {M : ℕ} : Fin (7 + (33 + M)) := ⟨19, by omega⟩
/-- The canonical half. -/
abbrev rH {M : ℕ} : Fin (7 + (33 + M)) := ⟨20, by omega⟩
/-- The branches. -/
abbrev rB {M : ℕ} : Fin (7 + (33 + M)) := ⟨21, by omega⟩
/-- The first part. -/
abbrev rA1 {M : ℕ} : Fin (7 + (33 + M)) := ⟨22, by omega⟩
/-- The second part. -/
abbrev rA2 {M : ℕ} : Fin (7 + (33 + M)) := ⟨23, by omega⟩
/-- The request record. -/
abbrev rq {M : ℕ} : Fin (7 + (33 + M)) := ⟨24, by omega⟩
/-- The state record. -/
abbrev rfr {M : ℕ} : Fin (7 + (33 + M)) := ⟨25, by omega⟩
/-- Constant two. -/
abbrev rtwo {M : ℕ} : Fin (7 + (33 + M)) := ⟨26, by omega⟩
/-- The kind of a state (resumption). -/
abbrev rkd {M : ℕ} : Fin (7 + (33 + M)) := ⟨27, by omega⟩
/-- The answer read (resumption). -/
abbrev rlam {M : ℕ} : Fin (7 + (33 + M)) := ⟨28, by omega⟩

section Banks

variable (C : MembershipCode O)

/-- The shared bank: register `j` of a routine with at most `bkD C` registers is register
`40 + j` (the routines run one after the other). -/
def abank {kk : ℕ} (hk : kk ≤ bkD C) (j : Fin kk) : Fin (7 + (33 + bkD C)) :=
  ⟨40 + j.val, by have := j.2; omega⟩

theorem abank_injective {kk : ℕ} (hk : kk ≤ bkD C) : (abank C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem abank_ne {kk : ℕ} (hk : kk ≤ bkD C) (j : Fin kk) (r : Fin (7 + (33 + bkD C)))
    (hr : r.val < 40) : abank C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

theorem le_12 : 12 ≤ bkD C := by unfold bkD; omega
theorem le_16 : 16 ≤ bkD C := by unfold bkD; omega
theorem le_28 : 28 ≤ bkD C := by unfold bkD; omega
theorem le_30 : 30 ≤ bkD C := by unfold bkD; omega
theorem le_40 : 40 ≤ bkD C := by unfold bkD; omega
theorem le_82 : 82 ≤ bkD C := by unfold bkD; omega
theorem le_br : 96 + BranchesW.pk C ≤ bkD C := by unfold bkD BranchesW.pk; omega
theorem le_rs : 40 + BranchResumeW.bkB C diagObjBuilder ≤ bkD C := by unfold bkD; omega

/-- Routines with 12 registers in the bank. -/
abbrev b12 : Fin 12 → Fin (7 + (33 + bkD C)) := abank C (le_12 C)
/-- Routines with 16 registers in the bank. -/
abbrev b16 : Fin 16 → Fin (7 + (33 + bkD C)) := abank C (le_16 C)
/-- `AnsGetW` in the bank. -/
abbrev b28 : Fin 28 → Fin (7 + (33 + bkD C)) := abank C (le_28 C)
/-- `HalfW` in the bank. -/
abbrev b30 : Fin 30 → Fin (7 + (33 + bkD C)) := abank C (le_30 C)
/-- `BranchStartW` in the bank. -/
abbrev b40 : Fin 40 → Fin (7 + (33 + bkD C)) := abank C (le_40 C)
/-- `MinOrbitW` in the bank. -/
abbrev b82 : Fin 82 → Fin (7 + (33 + bkD C)) := abank C (le_82 C)
/-- `BranchesW` in the bank. -/
abbrev bbr : Fin (96 + BranchesW.pk C) → Fin (7 + (33 + bkD C)) := abank C (le_br C)
/-- `BranchResumeW` in the bank. -/
abbrev brs : Fin (40 + BranchResumeW.bkB C diagObjBuilder) → Fin (7 + (33 + bkD C)) :=
  abank C (le_rs C)

end Banks

section Roles

variable {C : MembershipCode O}

/-- `DiagScanW.pA` in the bank. -/
abbrev qPa : Fin (7 + (33 + bkD C)) := b12 C DiagScanW.pA
/-- `DiagScanW.cnt` in the bank. -/
abbrev qCnt : Fin (7 + (33 + bkD C)) := b12 C DiagScanW.cnt
/-- `DiagScanW.first` in the bank. -/
abbrev qFirst : Fin (7 + (33 + bkD C)) := b12 C DiagScanW.first
/-- `DiagLiftW.pA` in the bank. -/
abbrev lPa : Fin (7 + (33 + bkD C)) := b12 C DiagLiftW.pA
/-- `DiagLiftW.frontier` in the bank. -/
abbrev lFr : Fin (7 + (33 + bkD C)) := b12 C DiagLiftW.frontier
/-- `DiagLiftW.res` in the bank. -/
abbrev lRes : Fin (7 + (33 + bkD C)) := b12 C DiagLiftW.res
/-- `MinOrbitW.pD` in the bank. -/
abbrev oPd : Fin (7 + (33 + bkD C)) := b82 C MinOrbitW.pD
/-- `MinOrbitW.pA` in the bank. -/
abbrev oPa : Fin (7 + (33 + bkD C)) := b82 C MinOrbitW.pA
/-- `MinOrbitW.frontier` in the bank. -/
abbrev oFr : Fin (7 + (33 + bkD C)) := b82 C MinOrbitW.frontier
/-- `MinOrbitW.res` in the bank. -/
abbrev oRes : Fin (7 + (33 + bkD C)) := b82 C MinOrbitW.res
/-- `DiagEqW.pX` in the bank. -/
abbrev ePx : Fin (7 + (33 + bkD C)) := b12 C DiagEqW.pX
/-- `DiagEqW.pY` in the bank. -/
abbrev ePy : Fin (7 + (33 + bkD C)) := b12 C DiagEqW.pY
/-- `DiagEqW.neq` in the bank. -/
abbrev eNeq : Fin (7 + (33 + bkD C)) := b12 C DiagEqW.neq
/-- `HalfW.pD` in the bank. -/
abbrev hPd : Fin (7 + (33 + bkD C)) := b30 C HalfW.pD
/-- `HalfW.pA` in the bank. -/
abbrev hPa : Fin (7 + (33 + bkD C)) := b30 C HalfW.pA
/-- `HalfW.frontier` in the bank. -/
abbrev hFr : Fin (7 + (33 + bkD C)) := b30 C HalfW.frontier
/-- `HalfW.res` in the bank. -/
abbrev hRes : Fin (7 + (33 + bkD C)) := b30 C HalfW.res
/-- `BranchesW.pD` in the bank. -/
abbrev bPd : Fin (7 + (33 + bkD C)) := bbr C BranchesW.pD
/-- `BranchesW.pB` in the bank. -/
abbrev bPb : Fin (7 + (33 + bkD C)) := bbr C BranchesW.pB
/-- `BranchesW.beta` in the bank. -/
abbrev bBeta : Fin (7 + (33 + bkD C)) := bbr C BranchesW.beta
/-- `BranchesW.half` in the bank. -/
abbrev bHalf : Fin (7 + (33 + bkD C)) := bbr C BranchesW.half
/-- `BranchesW.frontier` in the bank. -/
abbrev bFr : Fin (7 + (33 + bkD C)) := bbr C BranchesW.frontier
/-- `BranchesW.res` in the bank. -/
abbrev bRs : Fin (7 + (33 + bkD C)) := bbr C BranchesW.res
/-- `BranchStartW.pq` in the bank. -/
abbrev sPq : Fin (7 + (33 + bkD C)) := b40 C BranchStartW.pq
/-- `BranchStartW.pbs` in the bank. -/
abbrev sPbs : Fin (7 + (33 + bkD C)) := b40 C BranchStartW.pbs
/-- `BranchStartW.dg` in the bank. -/
abbrev sDg : Fin (7 + (33 + bkD C)) := b40 C BranchStartW.dg
/-- `BranchStartW.frontier` in the bank. -/
abbrev sFr : Fin (7 + (33 + bkD C)) := b40 C BranchStartW.frontier
/-- `BranchStartW.res` in the bank. -/
abbrev sRes : Fin (7 + (33 + bkD C)) := b40 C BranchStartW.res
/-- `DiagSplitW.pA` in the bank. -/
abbrev pPa : Fin (7 + (33 + bkD C)) := b16 C DiagSplitW.pA
/-- `DiagSplitW.pO` in the bank. -/
abbrev pPo : Fin (7 + (33 + bkD C)) := b16 C DiagSplitW.pO
/-- `DiagSplitW.frontier` in the bank. -/
abbrev pFr : Fin (7 + (33 + bkD C)) := b16 C DiagSplitW.frontier
/-- `DiagSplitW.res1` in the bank. -/
abbrev pR1 : Fin (7 + (33 + bkD C)) := b16 C DiagSplitW.res1
/-- `DiagSplitW.res2` in the bank. -/
abbrev pR2 : Fin (7 + (33 + bkD C)) := b16 C DiagSplitW.res2

end Roles

section RoleFacts

variable (C : MembershipCode O)

/-- The input registers of the routines in the bank are distinct. -/
theorem roles :
    (lPa (C := C)) ≠ lFr ∧
    (oPd (C := C)) ≠ oPa ∧ (oPd (C := C)) ≠ oFr ∧ (oPa (C := C)) ≠ oFr ∧
    (ePx (C := C)) ≠ ePy ∧
    (hPd (C := C)) ≠ hPa ∧ (hPd (C := C)) ≠ hFr ∧ (hPa (C := C)) ≠ hFr ∧
    (pPa (C := C)) ≠ pPo ∧ (pPa (C := C)) ≠ pFr ∧ (pPo (C := C)) ≠ pFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The input registers of `BranchesW` and `BranchStartW` in the bank are distinct. -/
theorem roles2 :
    (bPd (C := C)) ≠ bPb ∧ (bPd (C := C)) ≠ bBeta ∧ (bPd (C := C)) ≠ bHalf ∧
    (bPd (C := C)) ≠ bFr ∧ (bPb (C := C)) ≠ bBeta ∧ (bPb (C := C)) ≠ bHalf ∧
    (bPb (C := C)) ≠ bFr ∧ (bBeta (C := C)) ≠ bHalf ∧ (bBeta (C := C)) ≠ bFr ∧
    (bHalf (C := C)) ≠ bFr ∧
    (sPq (C := C)) ≠ sPbs ∧ (sPq (C := C)) ≠ sDg ∧ (sPq (C := C)) ≠ sFr ∧
    (sPbs (C := C)) ≠ sDg ∧ (sPbs (C := C)) ≠ sFr ∧ (sDg (C := C)) ≠ sFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

end RoleFacts

/-! ### The programs -/

section Program

variable (C : MembershipCode O)

/-- `DiagScanW` in the bank. -/
def scanCode : Code .standard (7 + (33 + bkD C)) := DiagScanW.program.rename (b12 C)
/-- `DiagLiftW` in the bank. -/
def liftCode : Code .standard (7 + (33 + bkD C)) := DiagLiftW.program.rename (b12 C)
/-- `MinOrbitW` in the bank. -/
def orbCode : Code .standard (7 + (33 + bkD C)) := MinOrbitW.program.rename (b82 C)
/-- `DiagEqW` in the bank. -/
def eqCode : Code .standard (7 + (33 + bkD C)) := DiagEqW.program.rename (b12 C)
/-- `HalfW` in the bank. -/
def halfCode : Code .standard (7 + (33 + bkD C)) := HalfW.program.rename (b30 C)
/-- `BranchesW` in the bank. -/
def branchesCode : Code .standard (7 + (33 + bkD C)) := (BranchesW.program C).rename (bbr C)
/-- `BranchStartW` (procedure `1`, kind `2`) in the bank. -/
def bstartCode : Code .standard (7 + (33 + bkD C)) := (BranchStartW.program 1 2).rename (b40 C)
/-- `DiagSplitW` in the bank. -/
def splitCode : Code .standard (7 + (33 + bkD C)) := DiagSplitW.program.rename (b16 C)

/-- **Read the request**, `|A|` and `A.min'`. -/
def loadCode : Code .standard (7 + (33 + bkD C)) := ram[
  rone ← #1; rzero ← #0; rtwo ← #2;
  rt ← coPa + rone; rn ← *rt; rt ← rt + rone; rA ← *rt; rt ← rt + rone; rD ← *rt;
  rnn ← rn + rn; qPa ← rA; ⟪scanCode C⟫; rcnt ← qCnt; rfirst ← qFirst ]

/-- **`A = ∅`**: the answer `Δρ`. -/
def emptyCode : Code .standard (7 + (33 + bkD C)) := ram[
  coRes ← coFr; *coRes ← rone; rt ← coRes + rone; *rt ← rD; rt ← rt + rone; coFr ← rt ]

/-- **`|A| = 1`**: the request of CL_Point `[0, n + n, n + min A, →D]`, the frame `[1, 0, n]`. -/
def singleCode : Code .standard (7 + (33 + bkD C)) := ram[
  rq ← coFr; *rq ← rzero; rt ← rq + rone; *rt ← rnn; rt ← rt + rone; ru ← rn + rfirst;
  *rt ← ru; rt ← rt + rone; *rt ← rD;
  rfr ← rt + rone; *rfr ← rone; rt ← rfr + rone; *rt ← rzero; rt ← rt + rone; *rt ← rn;
  coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
  rt ← rt + rone; coFr ← rt ]

/-- **The test of transitivity**: `liftV A`, `O = minOrbit D (liftV A)`, `O = liftV A`. -/
def bigACode : Code .standard (7 + (33 + bkD C)) := ram[
  lPa ← rA; lFr ← coFr; ⟪liftCode C⟫; rL ← lRes; coFr ← lFr;
  oPd ← rD; oPa ← rL; oFr ← coFr; ⟪orbCode C⟫; rO ← oRes; coFr ← oFr;
  ePx ← rO; ePy ← rL; ⟪eqCode C⟫; rneq ← eNeq ]

/-- **The transitive case**: the canonical half, the branches, the first branch. -/
def transCode : Code .standard (7 + (33 + bkD C)) := ram[
  hPd ← rD; hPa ← rL; hFr ← coFr; ⟪halfCode C⟫; rH ← hRes; coFr ← hFr;
  bPd ← rD; bPb ← rH; bBeta ← coBeta; bHalf ← coHalf; bFr ← coFr; ⟪branchesCode C⟫;
  rB ← bRs; coFr ← bFr;
  sPq ← coPa; sPbs ← rB; sDg ← rnn; sFr ← coFr; ⟪bstartCode C⟫; coRes ← sRes; coFr ← sFr ]

/-- **The intransitive case**: the parts, the request `[1, n, →A₁, →D]`, the frame
`[1, 1, n, →A₂]`. -/
def intransCode : Code .standard (7 + (33 + bkD C)) := ram[
  pPa ← rA; pPo ← rO; pFr ← coFr; ⟪splitCode C⟫; rA1 ← pR1; rA2 ← pR2; coFr ← pFr;
  rq ← coFr; *rq ← rone; rt ← rq + rone; *rt ← rn; rt ← rt + rone; *rt ← rA1; rt ← rt + rone;
  *rt ← rD;
  rfr ← rt + rone; *rfr ← rone; rt ← rfr + rone; *rt ← rone; rt ← rt + rone; *rt ← rn;
  rt ← rt + rone; *rt ← rA2;
  coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
  rt ← rt + rone; coFr ← rt ]

/-- **The case `|A| ≥ 2`.** -/
def bigCode : Code .standard (7 + (33 + bkD C)) := ram[
  ⟪bigACode C⟫; if rneq = rzero then [ ⟪transCode C⟫ ] else [ ⟪intransCode C⟫ ] ]

/-- **The first transition of CL_Diag.** -/
def startCode : Code .standard (7 + (33 + bkD C)) := ram[
  ⟪loadCode C⟫;
  if rcnt = rzero then [ ⟪emptyCode C⟫ ] else [
    if rcnt = rone then [ ⟪singleCode C⟫ ] else [ ⟪bigCode C⟫ ] ] ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The instruction bound of `loadCode`. -/
def loadTime (n : ℕ) : ℕ := DiagScanW.time n + 20
/-- The instruction bound of `emptyCode`. -/
def emptyTime : ℕ := 10
/-- The instruction bound of `singleCode`. -/
def singleTime : ℕ := 30
/-- The instruction bound of `bigACode`. -/
def bigATime (n s : ℕ) : ℕ :=
  DiagLiftW.time n + MinOrbitW.time (n + n) s + DiagEqW.time (n + n) + 20
/-- The cells of `bigACode`. -/
def bigAAlloc (n : ℕ) : ℕ := (n + n + 1) + MinOrbitW.alloc (n + n)
/-- The instruction bound of `transCode`. -/
def transTime (n s ℓ : ℕ) : ℕ :=
  HalfW.time (n + n) + BranchesW.time C (n + n) s ℓ + BranchStartW.time (n + n) + 20
/-- The cells of `transCode`. -/
def transAlloc (n s ℓ : ℕ) : ℕ :=
  HalfW.alloc (n + n) + BranchesW.alloc C (n + n) s ℓ + BranchStartW.alloc (n + n)
/-- The instruction bound of `intransCode`. -/
def intransTime (n : ℕ) : ℕ := DiagSplitW.time n + 40
/-- The cells of `intransCode`. -/
def intransAlloc (n : ℕ) : ℕ := 2 * n + 2 + 11
/-- The instruction bound of `bigCode`. -/
def bigTime (n s ℓ : ℕ) : ℕ := bigATime n s + transTime C n s ℓ + intransTime n + 4
/-- The cells of `bigCode`. -/
def bigAlloc (n s ℓ : ℕ) : ℕ := bigAAlloc n + transAlloc C n s ℓ + intransAlloc n

/-- **The instruction bound of the first transition** for the parameter `n` (ground set
`n + n`), `s` generators of `Δ` and `ℓ` branches. -/
def startTimeOf (n s ℓ : ℕ) : ℕ :=
  loadTime n + emptyTime + singleTime + bigTime C n s ℓ + 4

/-- **The cells of the first transition.** -/
def startAllocOf (n s ℓ : ℕ) : ℕ := bigAlloc C n s ℓ + 10

/-- **The bound charged to the first transition** (instructions and cells). -/
def startCost (n s ℓ : ℕ) : ℕ := startTimeOf C n s ℓ + startAllocOf C n s ℓ

end Costs

/-! ### The phases -/

section Phases

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **Reading the request**, `|A|` and `A.min'` (`DiagScanW`). -/
theorem load_exec {w : ℕ} (x : Data (7 + (33 + bkD C))) {P f n0 : ℕ} {A : Finset (Fin n0)}
    {D : LCoset (n0 + n0)} (hP : x.regs coPa = P) (hq : CoReqAt w x.mem P (.diag n0 A D) f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w (loadCode C) x y (loadTime n0) ∧
      y.regs rone = 1 ∧ y.regs rzero = 0 ∧ y.regs rtwo = 2 ∧ y.regs rn = n0 ∧
      y.regs rA = x.mem (P + 2) ∧ y.regs rD = x.mem (P + 3) ∧ y.regs rnn = n0 + n0 ∧
      y.regs rcnt = A.card ∧ (∀ hA : A.Nonempty, y.regs rfirst = (A.min' hA : ℕ)) ∧
      y.mem = x.mem ∧ ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → y.regs j = x.regs j := by
  obtain ⟨hPf, -, hN, hA, hD⟩ := hq
  have hN' : x.mem (P + 1) = n0 := hN
  obtain ⟨Pa, hPa⟩ : ∃ v, x.mem (P + 2) = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  have hA' : VSetAt w x.mem Pa A f := by rw [← hPa]; exact hA
  have hD' : LCosetAt w x.mem Pd D f := by rw [← hPd]; exact hD
  have hρf := hD'.rep.1
  have f1 : Fits w (P + 3) := hfit.of_le (by omega)
  have f2 : Fits w (n0 + n0) := hfit.of_le (by omega)
  have f3 : Fits w 2 := hfit.of_le (by omega)
  unfold loadCode
  wram_exec [hP, hN', hPa, hPd]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (DiagScanW.exec (z₁.comap (b12 C)) (N := n0) (A := A) (f := f)
      (by show VSetAt w z₁.mem (z₁.regs qPa) A f; rw [em₁]; subst hz₁; wram_simp; exact hA')
      hfit)
    renamed (abank_injective C _) with u₁ ⟨⟨hcnt₁, hfirst₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hcnt₁' : u₁.regs qCnt = A.card := hcnt₁
  have hfirst₁' : ∀ hA : A.Nonempty, u₁.regs qFirst = (A.min' hA : ℕ) := hfirst₁
  have hmem₁' : u₁.mem = z₁.mem := hmem₁
  wram_exec [hcnt₁']
  refine ⟨by unfold loadTime; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, fun hne => ?_,
    by wram_simp [hmem₁', em₁], fun j hj => ?_⟩
  · wram_simp; rw [k₁ rone (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rzero (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rtwo (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rn (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ rA (by simp)]; subst hz₁; wram_simp [hPa]
  · wram_simp; rw [k₁ rD (by simp)]; subst hz₁; wram_simp [hPd]
  · wram_simp; rw [k₁ rnn (by simp)]; subst hz₁; wram_simp
  · wram_simp; exact hfirst₁' hne
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 1000000 in
/-- **`A = ∅`**: the done record of `Δρ`. -/
theorem empty_exec {w : ℕ} (x : Data (7 + (33 + bkD C))) {f Pd n0 : ℕ} {D : LCoset (n0 + n0)}
    (hf : x.regs coFr = f) (hone : x.regs rone = 1) (hD : x.regs rD = Pd)
    (hDc : LCosetAt w x.mem Pd D f) (hfit : Fits w (f + 2)) :
    ∃ y, ExecWithin w (emptyCode C) x y emptyTime ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes) (.done ⟨n0 + n0, D⟩)
        (y.regs coFr) ∧
      y.regs coFr = f + 2 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hDf := hDc.1
  unfold emptyCode
  wram_exec [hf, hone, hD]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp,
    fun c hc => by wram_simp, fun j hj h₁ h₂ => by wram_simp⟩
  show LCosetAt w _ _ D _
  wram_simp
  refine (hDc.mono_mem fun c hc => ?_).mono (by omega)
  sw19co_upd

set_option maxHeartbeats 2000000 in
/-- **`|A| = 1`**: the request of CL_Point, the frame `final n`, the call record. -/
theorem single_exec {w : ℕ} (x : Data (7 + (33 + bkD C))) {f Pd n0 : ℕ} {A : Finset (Fin n0)}
    {D : LCoset (n0 + n0)} (hA : A.Nonempty) (hf : x.regs coFr = f) (hone : x.regs rone = 1)
    (hzero : x.regs rzero = 0) (hn : x.regs rn = n0) (hnn : x.regs rnn = n0 + n0)
    (hfirst : x.regs rfirst = (A.min' hA : ℕ)) (hD : x.regs rD = Pd)
    (hDc : LCosetAt w x.mem Pd D f) (hfit : Fits w (f + 10 + n0 + n0)) :
    ∃ y, ExecWithin w (singleCode C) x y singleTime ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes)
        (.call (.point (n0 + n0) (Fin.natAdd n0 (A.min' hA)) D) (.final n0)) (y.regs coFr) ∧
      y.regs coFr = f + 10 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hDf := hDc.1
  have hmin := (A.min' hA).isLt
  have hr0 : (Req.point (n0 + n0) (Fin.natAdd n0 (A.min' hA)) D).rank = 0 := rfl
  have hN0 : reqN (Req.point (n0 + n0) (Fin.natAdd n0 (A.min' hA)) D) = n0 + n0 := rfl
  have hv : ((Fin.natAdd n0 (A.min' hA) : Fin (n0 + n0)) : ℕ) = n0 + (A.min' hA : ℕ) :=
    Fin.val_natAdd _ _
  unfold singleCode
  wram_exec [hf, hzero, hone, hnn, hn, hfirst, hD]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩,
    by wram_simp, fun c hc => by wram_simp, fun j hj h₁ h₂ => by wram_simp⟩
  · refine ⟨by wram_simp; omega, by wram_simp [hr0], by wram_simp [hN0], ?_, ?_⟩
    · show _ = ((Fin.natAdd n0 (A.min' hA) : Fin (n0 + n0)) : ℕ)
      wram_simp [hv]
    · show LCosetAt w _ _ D _
      wram_simp
      refine (hDc.mono_mem fun c hc => ?_).mono (by omega)
      sw19co_upd
  · exact ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp⟩

set_option maxHeartbeats 8000000 in
/-- **The test of transitivity**: `liftV A` (`DiagLiftW`), `minOrbit D (liftV A)` (`MinOrbitW`),
their equality (`DiagEqW`). -/
theorem bigA_exec {w : ℕ} (x : Data (7 + (33 + bkD C))) {f Pa Pd n0 : ℕ} {A : Finset (Fin n0)}
    {D : LCoset (n0 + n0)} (hf : x.regs coFr = f) (hA : x.regs rA = Pa) (hD : x.regs rD = Pd)
    (hAv : VSetAt w x.mem Pa A f) (hDc : LCosetAt w x.mem Pd D f)
    (hfit : Fits w (f + bigAAlloc n0)) :
    ∃ y, ExecWithin w (bigACode C) x y (bigATime n0 D.2.length) ∧
      VSetAt w y.mem (y.regs rL) (liftV A) (y.regs coFr) ∧
      VSetAt w y.mem (y.regs rO) (minOrbit D (liftV A)) (y.regs coFr) ∧
      (y.regs rneq = 0 ↔ minOrbit D (liftV A) = liftV A) ∧
      (y.regs rneq = 0 ∨ y.regs rneq = 1) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + bigAAlloc n0 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → j ≠ rL → j ≠ rO → j ≠ rneq → j ≠ coFr →
        y.regs j = x.regs j := by
  have hal : bigAAlloc n0 = (n0 + n0 + 1) + MinOrbitW.alloc (n0 + n0) := rfl
  have hDf := hDc.1
  obtain ⟨dl1, do1, do2, do3, de1, -, -, -, -, -, -⟩ := roles C
  unfold bigACode
  -- `liftV A`
  wram_exec [hA, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (DiagLiftW.exec (z₁.comap (b12 C)) (n0 := n0) (A := A) (f := f)
      (by show z₁.regs lFr = f; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs lPa) A f; rw [em₁]; subst hz₁; wram_simp; exact hAv)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hres₁' : u₁.regs lRes = f := hres₁
  have hL₁' : VSetAt w u₁.mem f (liftV A) (u₁.regs lFr) := hL₁
  have hfr₁' : u₁.regs lFr = f + (n0 + n0) + 1 := hfr₁
  rw [hfr₁'] at hL₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁D : u₁.regs rD = Pd := by rw [k₁ rD (by simp)]; subst hz₁; wram_simp [hD]
  -- `O = minOrbit D (liftV A)`
  wram_exec [hres₁', hfr₁', u₁D]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (MinOrbitW.exec (z₂.comap (b82 C)) (N := n0 + n0) (D := D) (A := liftV A)
      (f := f + (n0 + n0) + 1)
      (by show z₂.regs oFr = f + (n0 + n0) + 1; subst hz₂; wram_simp)
      (by show LCosetAt w z₂.mem (z₂.regs oPd) D (f + (n0 + n0) + 1)
          have e : z₂.regs oPd = Pd := by subst hz₂; wram_simp [u₁D]
          rw [em₂, e]
          exact (hDc.mono_mem u₁low).mono (by omega))
      (by show VSetAt w z₂.mem (z₂.regs oPa) (liftV A) (f + (n0 + n0) + 1)
          have e : z₂.regs oPa = f := by subst hz₂; wram_simp
          rw [em₂, e]
          exact hL₁')
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₂ ⟨⟨hres₂, hO₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => abank_ne C _ l j hj
  have hres₂' : f + (n0 + n0) + 1 ≤ u₂.regs oRes := hres₂
  have hO₂' : VSetAt w u₂.mem (u₂.regs oRes) (minOrbit D (liftV A)) (u₂.regs oFr) := hO₂
  have hlo₂' : f + (n0 + n0) + 1 ≤ u₂.regs oFr := hlo₂
  have hhi₂' : u₂.regs oFr ≤ f + (n0 + n0) + 1 + MinOrbitW.alloc (n0 + n0) := hhi₂
  obtain ⟨Po, hPo⟩ : ∃ v, u₂.regs oRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs oFr = v := ⟨_, rfl⟩
  rw [hPo, hF₂] at hO₂'
  rw [hPo] at hres₂'
  rw [hF₂] at hlo₂' hhi₂'
  have u₂low : ∀ c < f + (n0 + n0) + 1, u₂.mem c = u₁.mem c := fun c hc => by
    rw [hmem₂ c hc, em₂]
  have u₂L : u₂.regs rL = f := by rw [k₂ rL (by simp)]; subst hz₂; wram_simp
  have hL₂ : VSetAt w u₂.mem f (liftV A) F₂ := (hL₁'.mono_mem u₂low).mono (by omega)
  -- the test
  wram_exec [hPo, hF₂, u₂L]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (DiagEqW.exec (z₃.comap (b12 C)) (N := n0 + n0) (X := minOrbit D (liftV A))
      (Y := liftV A) (f := F₂)
      (by show VSetAt w z₃.mem (z₃.regs ePx) (minOrbit D (liftV A)) F₂
          have e : z₃.regs ePx = Po := by subst hz₃; wram_simp
          rw [em₃, e]; exact hO₂')
      (by show VSetAt w z₃.mem (z₃.regs ePy) (liftV A) F₂
          have e : z₃.regs ePy = f := by subst hz₃; wram_simp [u₂L]
          rw [em₃, e]; exact hL₂)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₃ ⟨⟨hiff₃, h01₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => abank_ne C _ l j hj
  have hiff₃' : u₃.regs eNeq = 0 ↔ minOrbit D (liftV A) = liftV A := hiff₃
  have h01₃' : u₃.regs eNeq = 0 ∨ u₃.regs eNeq = 1 := h01₃
  have hmem₃' : u₃.mem = z₃.mem := hmem₃
  have u₃L : u₃.regs rL = f := by rw [k₃ rL (by simp)]; subst hz₃; wram_simp [u₂L]
  have u₃O : u₃.regs rO = Po := by rw [k₃ rO (by simp)]; subst hz₃; wram_simp
  have u₃F : u₃.regs coFr = F₂ := by rw [k₃ coFr (by simp)]; subst hz₃; wram_simp
  wram_exec
  refine ⟨by unfold bigATime; omega, ?_, ?_, by wram_simp; exact hiff₃',
    by wram_simp; exact h01₃', by wram_simp [u₃F]; omega, by wram_simp [u₃F]; omega,
    fun c hc => ?_, fun j hj h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp
    rw [u₃L, u₃F, hmem₃', em₃]
    exact hL₂
  · wram_simp
    rw [u₃O, u₃F, hmem₃', em₃]
    exact hO₂'
  · wram_simp
    rw [hmem₃', em₃, u₂low c (by omega), u₁low c hc]
  · wram_simp
    rw [k₃ j hj]; subst hz₃; wram_simp
    rw [k₂ j hj]; subst hz₂; wram_simp
    rw [k₁ j hj]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **The transitive case**: `half`, `branches`, and the first transition of the branch loop
(`BranchStartW`, procedure `1`, kind `2`). -/
theorem trans_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (33 + bkD C))) {f P Pd L n0 : ℕ}
    {A : Finset (Fin n0)} {D : LCoset (n0 + n0)} (hf : x.regs coFr = f) (hP : x.regs coPa = P)
    (hD : x.regs rD = Pd) (hL : x.regs rL = L) (hnn : x.regs rnn = n0 + n0)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hq : CoReqAt w x.mem P (.diag n0 A D) f) (hDc : LCosetAt w x.mem Pd D f)
    (hLv : VSetAt w x.mem L (liftV A) f)
    (hfit : Fits w (f + transAlloc C n0 D.2.length (diagEll D A))) :
    ∃ y, ExecWithin w (transCode C) x y (transTime C n0 D.2.length (diagEll D A)) ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes)
        (coMapSt DiagSt.branch (branchStart O (.diag n0 A D) (branches O D (half D (liftV A)))))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + transAlloc C n0 D.2.length (diagEll D A) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hal : transAlloc C n0 D.2.length (diagEll D A) = HalfW.alloc (n0 + n0) +
      BranchesW.alloc C (n0 + n0) D.2.length (diagEll D A) + BranchStartW.alloc (n0 + n0) := rfl
  have hHA : HalfW.alloc (n0 + n0) = 2 * (n0 + n0) + 2 := rfl
  have hSA : BranchStartW.alloc (n0 + n0) = n0 + n0 + 21 := rfl
  have hba : BranchesW.alloc C (n0 + n0) D.2.length
      (subsetOrbit D.2 ((half D (liftV A)).map D.1⁻¹.toEmbedding)).length =
      BranchesW.alloc C (n0 + n0) D.2.length (diagEll D A) := rfl
  have hbt : BranchesW.time C (n0 + n0) D.2.length
      (subsetOrbit D.2 ((half D (liftV A)).map D.1⁻¹.toEmbedding)).length =
      BranchesW.time C (n0 + n0) D.2.length (diagEll D A) := rfl
  have hst : BranchStartW.time (Req.deg (.diag n0 A D)) = BranchStartW.time (n0 + n0) := rfl
  have hsa : BranchStartW.alloc (Req.deg (.diag n0 A D)) = BranchStartW.alloc (n0 + n0) := rfl
  have hPf := hq.lt
  obtain ⟨-, -, -, -, -, dh1, dh2, dh3, -, -, -⟩ := roles C
  obtain ⟨db1, db2, db3, db4, db5, db6, db7, db8, db9, db10, ds1, ds2, ds3, ds4, ds5, ds6⟩ :=
    roles2 C
  unfold transCode
  -- the canonical half
  wram_exec [hD, hL, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (HalfW.exec (z₁.comap (b30 C)) (N := n0 + n0) (D := D) (A := liftV A) (f := f)
      (by show z₁.regs hFr = f; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs hPd) D f; rw [em₁]; subst hz₁; wram_simp; exact hDc)
      (by show VSetAt w z₁.mem (z₁.regs hPa) (liftV A) f; rw [em₁]; subst hz₁; wram_simp
          exact hLv)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hres₁, hH₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hH₁' : VSetAt w u₁.mem (u₁.regs hRes) (half D (liftV A)) (u₁.regs hFr) := hH₁
  have hfr₁' : u₁.regs hFr = f + HalfW.alloc (n0 + n0) := hfr₁
  obtain ⟨H, hH⟩ : ∃ v, u₁.regs hRes = v := ⟨_, rfl⟩
  rw [hH, hfr₁'] at hH₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁D : u₁.regs rD = Pd := by rw [k₁ rD (by simp)]; subst hz₁; wram_simp [hD]
  have u₁beta : u₁.regs coBeta = radix w := by
    rw [k₁ coBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs coHalf = w / 2 := by
    rw [k₁ coHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁P : u₁.regs coPa = P := by rw [k₁ coPa (by simp)]; subst hz₁; wram_simp [hP]
  have u₁nn : u₁.regs rnn = n0 + n0 := by rw [k₁ rnn (by simp)]; subst hz₁; wram_simp [hnn]
  -- the branches
  wram_exec [hH, hfr₁', u₁D, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (BranchesW.exec C hw (z₂.comap (bbr C)) (N := n0 + n0) (D := D)
      (B := half D (liftV A)) (f := f + HalfW.alloc (n0 + n0))
      (by show z₂.regs bFr = _; subst hz₂; wram_simp)
      (by show z₂.regs bBeta = _; subst hz₂; wram_simp)
      (by show z₂.regs bHalf = _; subst hz₂; wram_simp)
      (by show LCosetAt w z₂.mem (z₂.regs bPd) D _
          have e : z₂.regs bPd = Pd := by subst hz₂; wram_simp
          rw [em₂, e]
          exact (hDc.mono_mem u₁low).mono (by omega))
      (by show VSetAt w z₂.mem (z₂.regs bPb) (half D (liftV A)) _
          have e : z₂.regs bPb = H := by subst hz₂; wram_simp
          rw [em₂, e]; exact hH₁')
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₂ ⟨⟨hres₂, hbs₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => abank_ne C _ l j hj
  have hbs₂' : LCosetListAt w u₂.mem (u₂.regs bRs) (branches O D (half D (liftV A)))
      (u₂.regs bFr) := hbs₂
  have hlo₂' : f + HalfW.alloc (n0 + n0) ≤ u₂.regs bFr := hlo₂
  have hhi₂' : u₂.regs bFr ≤ f + HalfW.alloc (n0 + n0) + BranchesW.alloc C (n0 + n0) D.2.length
      (subsetOrbit D.2 ((half D (liftV A)).map D.1⁻¹.toEmbedding)).length := hhi₂
  obtain ⟨Bp, hBp⟩ : ∃ v, u₂.regs bRs = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs bFr = v := ⟨_, rfl⟩
  rw [hBp, hF₂] at hbs₂'
  rw [hF₂] at hlo₂' hhi₂'
  have u₂low : ∀ c < f + HalfW.alloc (n0 + n0), u₂.mem c = u₁.mem c := fun c hc => by
    rw [hmem₂ c hc, em₂]
  have u₂P : u₂.regs coPa = P := by rw [k₂ coPa (by simp)]; subst hz₂; wram_simp [u₁P]
  have u₂nn : u₂.regs rnn = n0 + n0 := by rw [k₂ rnn (by simp)]; subst hz₂; wram_simp [u₁nn]
  -- the first branch
  wram_exec [hBp, hF₂, u₂P, u₂nn]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  have hreq₃ : CoReqAt w z₃.mem P (.diag n0 A D) F₂ := by
    rw [em₃]
    exact (hq.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono (by omega)
  have f12 : Fits w 2 := hfit.of_le (by omega)
  wram_call (BranchStartW.exec (O := O) 1 2 (z₃.comap (b40 C)) (f := F₂) (r := .diag n0 A D)
      (bs := branches O D (half D (liftV A)))
      (by show z₃.regs sFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs sDg = n0 + n0; subst hz₃; wram_simp)
      (by show CoReqAt w z₃.mem (z₃.regs sPq) (.diag n0 A D) F₂
          have e : z₃.regs sPq = P := by subst hz₃; wram_simp
          rw [e]; exact hreq₃)
      (by show LCosetListAt w z₃.mem (z₃.regs sPbs) (branches O D (half D (liftV A))) F₂
          have e : z₃.regs sPbs = Bp := by subst hz₃; wram_simp
          rw [em₃, e]; exact hbs₂')
      (f12.of_le (by omega)) f12
      (hfit.of_le (show F₂ + BranchStartW.alloc (n0 + n0) ≤ _ by omega)))
    renamed (abank_injective C _) with u₃ ⟨⟨hY₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => abank_ne C _ l j hj
  have hY₃' : GYieldAt coRep (branchRep O 1 2) w u₃.mem (u₃.regs sRes)
      (branchStart O (.diag n0 A D) (branches O D (half D (liftV A)))) (u₃.regs sFr) := hY₃
  have hlo₃' : F₂ ≤ u₃.regs sFr := hlo₃
  have hhi₃' : u₃.regs sFr ≤ F₂ + BranchStartW.alloc (n0 + n0) := hhi₃
  have hY₄ := gYieldAt_coMapSt (g := DiagSt.branch) (S' := diagStateRep O) (fun hs => hs)
    (gYieldAt_branchStart_rank (i := 1) rfl hY₃')
  wram_exec
  refine ⟨by unfold transTime; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp; exact hY₄
  · wram_simp; rw [hmem₃ c (by omega), em₃, u₂low c (by omega), u₁low c hc]
  · wram_simp
    rw [k₃ j (by omega)]; subst hz₃; wram_simp
    rw [k₂ j (by omega)]; subst hz₂; wram_simp
    rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **The intransitive case**: the parts `A₁ = diagOrbit`, `A₂ = diagRest` (`DiagSplitW`), the
request `[1, n, →A₁, →D]`, the frame `second n A₂`, the call record. -/
theorem intrans_exec {w : ℕ} (x : Data (7 + (33 + bkD C))) {f Pa Po Pd n0 : ℕ}
    {A : Finset (Fin n0)} {D : LCoset (n0 + n0)} (hf : x.regs coFr = f) (hA : x.regs rA = Pa)
    (hOr : x.regs rO = Po) (hD : x.regs rD = Pd) (hn : x.regs rn = n0) (hone : x.regs rone = 1)
    (hzero : x.regs rzero = 0) (hAv : VSetAt w x.mem Pa A f)
    (hOv : VSetAt w x.mem Po (minOrbit D (liftV A)) f) (hDc : LCosetAt w x.mem Pd D f)
    (hfit : Fits w (f + intransAlloc n0)) :
    ∃ y, ExecWithin w (intransCode C) x y (intransTime n0) ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes)
        (.call (.diag n0 (diagOrbit minOrbit A D) D) (.second n0 (diagRest minOrbit A D)))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + intransAlloc n0 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hal : intransAlloc n0 = 2 * n0 + 2 + 11 := rfl
  have hDf := hDc.1
  have hr1 : (Req.diag n0 (diagOrbit minOrbit A D) D).rank = 1 := rfl
  have hN1 : reqN (Req.diag n0 (diagOrbit minOrbit A D) D) = n0 := rfl
  obtain ⟨-, -, -, -, -, -, -, -, dp1, dp2, dp3⟩ := roles C
  unfold intransCode
  wram_exec [hA, hOr, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (DiagSplitW.exec (z₁.comap (b16 C)) (n0 := n0) (A := A) (O := minOrbit D (liftV A))
      (f := f)
      (by show z₁.regs pFr = f; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs pPa) A f; rw [em₁]; subst hz₁; wram_simp; exact hAv)
      (by show VSetAt w z₁.mem (z₁.regs pPo) _ f; rw [em₁]; subst hz₁; wram_simp; exact hOv)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hr1₁, hr2₁, hA1, hA2, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hr1' : u₁.regs pR1 = f := hr1₁
  have hr2' : u₁.regs pR2 = f + n0 + 1 := hr2₁
  have hA1' : VSetAt w u₁.mem f (diagOrbit minOrbit A D) (u₁.regs pFr) := hA1
  have hA2' : VSetAt w u₁.mem (f + n0 + 1) (diagRest minOrbit A D) (u₁.regs pFr) := hA2
  have hfr₁' : u₁.regs pFr = f + 2 * n0 + 2 := hfr₁
  rw [hfr₁'] at hA1' hA2'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hDc₁ : LCosetAt w u₁.mem Pd D f := hDc.mono_mem u₁low
  have u₁n : u₁.regs rn = n0 := by rw [k₁ rn (by simp)]; subst hz₁; wram_simp [hn]
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁zero : u₁.regs rzero = 0 := by rw [k₁ rzero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁D : u₁.regs rD = Pd := by rw [k₁ rD (by simp)]; subst hz₁; wram_simp [hD]
  have fF : Fits w (f + 2 * n0 + 2 + 11) := hfit.of_le (by omega)
  wram_exec [hr1', hr2', hfr₁', u₁one, u₁n, u₁D, u₁zero]
  refine ⟨by unfold intransTime; omega, ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩,
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp [hr1], by wram_simp [hN1], ?_, ?_⟩
    · show VSetAt w _ _ (diagOrbit minOrbit A D) _
      wram_simp
      refine (hA1'.mono_mem fun c hc => ?_).mono (by omega)
      sw19co_upd
    · show LCosetAt w _ _ D _
      wram_simp
      refine (hDc₁.mono_mem fun c hc => ?_).mono (by omega)
      sw19co_upd
  · refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, ?_⟩
    show VSetAt w _ _ (diagRest minOrbit A D) _
    wram_simp
    refine (hA2'.mono_mem fun c hc => ?_).mono (by omega)
    sw19co_upd
  · wram_simp; rw [u₁low c hc]
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 4000000 in
/-- **The case `|A| ≥ 2`**: the test of transitivity, then the transitive or the intransitive
case. -/
theorem big_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (33 + bkD C))) {f P Pa Pd n0 : ℕ}
    {A : Finset (Fin n0)} {D : LCoset (n0 + n0)} (hA : A.Nonempty) (h1 : A.card ≠ 1)
    (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hrA : x.regs rA = Pa) (hD : x.regs rD = Pd)
    (hn : x.regs rn = n0) (hnn : x.regs rnn = n0 + n0) (hone : x.regs rone = 1)
    (hzero : x.regs rzero = 0) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hq : CoReqAt w x.mem P (.diag n0 A D) f)
    (hAv : VSetAt w x.mem Pa A f) (hDc : LCosetAt w x.mem Pd D f)
    (hfit : Fits w (f + bigAlloc C n0 D.2.length (diagEll D A))) :
    ∃ y, ExecWithin w (bigCode C) x y (bigTime C n0 D.2.length (diagEll D A)) ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes) (diagStart O (.diag n0 A D))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + bigAlloc C n0 D.2.length (diagEll D A) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hal : bigAlloc C n0 D.2.length (diagEll D A) = bigAAlloc n0 +
      transAlloc C n0 D.2.length (diagEll D A) + intransAlloc n0 := rfl
  have htm : bigTime C n0 D.2.length (diagEll D A) = bigATime n0 D.2.length +
      transTime C n0 D.2.length (diagEll D A) + intransTime n0 + 4 := rfl
  obtain ⟨y₁, hy₁, hL₁, hO₁, hiff₁, h01₁, hlo₁, hhi₁, hmem₁, hkeep₁⟩ :=
    bigA_exec C x hf hrA hD hAv hDc (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs coFr = v := ⟨_, rfl⟩
  rw [hF₁] at hL₁ hO₁ hlo₁ hhi₁
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → y₁.regs j = x.regs j :=
    fun j hj hj' => hkeep₁ j (by omega) (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
      (by rintro rfl; simp at hj) hj'
  have y₁P : y₁.regs coPa = P := by rw [k₁ coPa (by simp) (by simp), hP]
  have y₁beta : y₁.regs coBeta = radix w := by rw [k₁ coBeta (by simp) (by simp), hbeta]
  have y₁half : y₁.regs coHalf = w / 2 := by rw [k₁ coHalf (by simp) (by simp), hhalf]
  have y₁A : y₁.regs rA = Pa := by
    rw [hkeep₁ rA (by simp) (by simp) (by simp) (by simp) (by simp), hrA]
  have y₁D : y₁.regs rD = Pd := by
    rw [hkeep₁ rD (by simp) (by simp) (by simp) (by simp) (by simp), hD]
  have y₁n : y₁.regs rn = n0 := by
    rw [hkeep₁ rn (by simp) (by simp) (by simp) (by simp) (by simp), hn]
  have y₁nn : y₁.regs rnn = n0 + n0 := by
    rw [hkeep₁ rnn (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
  have y₁one : y₁.regs rone = 1 := by
    rw [hkeep₁ rone (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have y₁zero : y₁.regs rzero = 0 := by
    rw [hkeep₁ rzero (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
  have hq₁ : CoReqAt w y₁.mem P (.diag n0 A D) F₁ := (hq.mono_mem hmem₁).mono hlo₁
  have hA₁ : VSetAt w y₁.mem Pa A F₁ := (hAv.mono_mem hmem₁).mono hlo₁
  have hD₁ : LCosetAt w y₁.mem Pd D F₁ := (hDc.mono_mem hmem₁).mono hlo₁
  rw [diagStart_diag, dite_eq_left hA, ite_eq_right h1]
  unfold bigCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  by_cases ht : minOrbit D (liftV A) = liftV A
  · have hz : y₁.regs rneq = 0 := hiff₁.2 ht
    rw [ite_eq_left ht]
    wram_exec [hz, y₁zero]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      trans_exec C hw y₁ hF₁ y₁P y₁D rfl y₁nn y₁beta y₁half hq₁ hD₁ hL₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [htm]; omega, hY₂, by omega, by omega,
      fun c hc => by rw [hmem₂ c (by omega), hmem₁ c hc], fun j hj h₂ h₃ => ?_⟩
    rw [hkeep₂ j hj h₂ h₃, k₁ j hj h₂]
  · have hne : y₁.regs rneq = 1 := by
      rcases h01₁ with h | h
      · exact absurd (hiff₁.1 h) ht
      · exact h
    rw [ite_eq_right ht]
    wram_exec [hne, y₁zero]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      intrans_exec C y₁ hF₁ y₁A rfl y₁D y₁n y₁one y₁zero hA₁ hO₁ hD₁ (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [htm]; omega, hY₂, by omega, by omega,
      fun c hc => by rw [hmem₂ c (by omega), hmem₁ c hc], fun j hj h₂ h₃ => ?_⟩
    rw [hkeep₂ j hj h₂ h₃, k₁ j hj h₂]

end Phases

/-! ### The first transition -/

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **The first transition of CL_Diag on the word RAM** (refines `diagStart O`, `O` the oracle
of `C`), as a contract in the shape of `ProcTrans`: with the request `.diag n A D` at `coPa`
(`CoReqAt`) below the frontier `f`, `radix w` in `coBeta`, `w / 2` in `coHalf`, and
`f + startCost C n |D.2| (diagEll D A)` fitting a word, the program writes the outcome record of
`diagStart O (.diag n A D)` (states as `diagStateRep O`) at the address in `coRes`, within
`startCost C n |D.2| (diagEll D A)` instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (33 + bkD C))) {f n0 : ℕ} {A : Finset (Fin n0)}
    {D : LCoset (n0 + n0)} (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hf : x.regs coFr = f) (hq : CoReqAt w x.mem (x.regs coPa) (.diag n0 A D) f)
    (hfit : Fits w (f + startCost C n0 D.2.length (diagEll D A))) :
    CitedRun w (startCode C) x coFr [coEnv, coBeta, coHalf] f
      (startCost C n0 D.2.length (diagEll D A))
      fun y => GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes)
        (diagStart O (.diag n0 A D)) (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs coPa = v := ⟨_, rfl⟩
  rw [hP] at hq
  have hc : startCost C n0 D.2.length (diagEll D A) =
      startTimeOf C n0 D.2.length (diagEll D A) + startAllocOf C n0 D.2.length (diagEll D A) :=
    rfl
  have ht : startTimeOf C n0 D.2.length (diagEll D A) = loadTime n0 + emptyTime + singleTime +
      bigTime C n0 D.2.length (diagEll D A) + 4 := rfl
  have ha : startAllocOf C n0 D.2.length (diagEll D A) =
      bigAlloc C n0 D.2.length (diagEll D A) + 10 := rfl
  have hba : bigAlloc C n0 D.2.length (diagEll D A) = bigAAlloc n0 +
      transAlloc C n0 D.2.length (diagEll D A) + intransAlloc n0 := rfl
  have hbaa : bigAAlloc n0 = (n0 + n0 + 1) + MinOrbitW.alloc (n0 + n0) := rfl
  have he : emptyTime = 10 := rfl
  have hs : singleTime = 30 := rfl
  have hq₀ := hq
  obtain ⟨hPf, -, -, hAv, hDc⟩ := hq₀
  obtain ⟨Pa, hPa⟩ : ∃ v, x.mem (P + 2) = v := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  have hA' : VSetAt w x.mem Pa A f := by rw [← hPa]; exact hAv
  have hD' : LCosetAt w x.mem Pd D f := by rw [← hPd]; exact hDc
  obtain ⟨y₁, hy₁, y₁one, y₁zero, -, y₁n, y₁A, y₁D, y₁nn, y₁cnt, y₁first, y₁m, y₁roles⟩ :=
    load_exec C x hP hq (hfit.of_le (by omega))
  rw [hPa] at y₁A
  rw [hPd] at y₁D
  have y₁f : y₁.regs coFr = f := by rw [y₁roles coFr (by simp), hf]
  have y₁P : y₁.regs coPa = P := by rw [y₁roles coPa (by simp), hP]
  have y₁beta : y₁.regs coBeta = radix w := by rw [y₁roles coBeta (by simp), hbeta]
  have y₁half : y₁.regs coHalf = w / 2 := by rw [y₁roles coHalf (by simp), hhalf]
  have hkeep : ∀ y : Data (7 + (33 + bkD C)), (∀ j : Fin (7 + (33 + bkD C)), j.val < 7 →
      j ≠ coFr → j ≠ coRes → y.regs j = y₁.regs j) →
      ∀ i ∈ [coEnv, coBeta, coHalf], y.regs i = x.regs i := by
    intro y hy i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [hy _ (by simp) (by simp) (by simp), y₁roles _ (by simp)]
  unfold CitedRun startCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · have hc1 : y₁.regs rcnt = 1 := by rw [y₁cnt, h1]
      rw [diagStart_diag, dite_eq_left hA, ite_eq_left h1]
      wram_exec [hc1, y₁zero, y₁one]
      obtain ⟨y₂, hy₂, hY₂, hfr₂, hmem₂, hkeep₂⟩ :=
        single_exec C y₁ hA y₁f y₁one y₁zero y₁n y₁nn (y₁first hA) y₁D (by rw [y₁m]; exact hD')
          (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ⟨by rw [hc, ht]; omega, hY₂, by omega, by omega,
        fun c hc' => by rw [hmem₂ c hc', y₁m], hkeep y₂ hkeep₂⟩
    · have hc0 : ¬A.card = 0 := fun h => by
        rw [Finset.card_eq_zero] at h; rw [h] at hA; exact Finset.not_nonempty_empty hA
      wram_exec [y₁cnt, y₁zero, y₁one, hc0, h1]
      obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
        big_exec C hw y₁ hA h1 y₁f y₁P y₁A y₁D y₁n y₁nn y₁one y₁zero y₁beta y₁half
          (by rw [y₁m]; exact hq) (by rw [y₁m]; exact hA') (by rw [y₁m]; exact hD')
          (hfit.of_le (by omega))
      refine WP.of_execWithin hy₂ ⟨by rw [hc, ht]; omega, hY₂, hlo₂, by omega,
        fun c hc' => by rw [hmem₂ c hc', y₁m], hkeep y₂ hkeep₂⟩
  · have hc0 : y₁.regs rcnt = 0 := by
      rw [y₁cnt, Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.1 hA
    rw [diagStart_diag, dite_eq_right hA]
    wram_exec [hc0, y₁zero]
    obtain ⟨y₂, hy₂, hY₂, hfr₂, hmem₂, hkeep₂⟩ :=
      empty_exec C y₁ y₁f y₁one y₁D (by rw [y₁m]; exact hD') (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [hc, ht]; omega, hY₂, by omega, by omega,
      fun c hc' => by rw [hmem₂ c hc', y₁m], hkeep y₂ hkeep₂⟩

end Main

end DiagW

end ShortestVectorLIP.WordRAM.SW19W
