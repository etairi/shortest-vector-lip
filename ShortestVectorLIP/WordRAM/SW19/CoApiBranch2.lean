import ShortestVectorLIP.WordRAM.SW19.CoApiBranch

/-!
# [SW19] on the word RAM: the branch loop of the transitive cases, part 2 (M9, W3)

`BranchResumeW C B tg kd` refines `branchResume O` (`WordRAM/SW19/CoApi.lean`) for the procedure
whose relabeled objects are written by the builder `B : ObjBuilder i`, with the keys of the oracle
`O` of the membership code `C`. It proves no numbered statement of [SW19] or of the paper.

## The program (`40 + bkB C B` registers)

One bank shared by `AnsGetW`, `LexCmpW`, `MergeW`, the builder and `SerW`, at `40 + j`. Interface: `pf 0` (the state,
`branchRankRep O tg kd i`), `pa 1` (the answer), `beta 2`, `half 3`, `frontier 4`, `res 5`.

1. `phaseA`: read the state; `r.deg` from the request record (`deg_eq_reqN`); `Λ = a.get r.deg`
   (`AnsGetW`); the relabeled object `(emb x, Δρ)^{Λ.1}` (builder); its key `κ = brKey O r Λ`
   (`SerW`).
2. `phaseB`: one comparison of `κ` with the least key `μ` so far (`LexCmpW`, none for the first
   answer), and the update of the answers of least key: a fresh chain cell `[→Λ, →next]` or none
   (`minSel_cons_of_lt`, `minSel_cons_of_eq`, `minSel_cons_of_gt`).
3. `phaseNext` (`i + 1 < |bs|`): the request of branch `i + 1` (the request record with its last
   cell replaced), the state `[tg, kd, →r, →bs, i + 1, →μ', →chain', |chain'|]`, the call record.
   `phaseFinal` (otherwise): the chain reversed into a list (`minSel_reverse`), `MergeW`, the done
   record.

## Main results

* `BranchResumeW.exec`: one resumption of the branch loop equals `branchResume O st a` exactly, with
  the states as `branchRankRep O tg kd i`; its instruction bound `time C B st a` and cells
  `alloc C B st a` are explicit in the ground set, the size of the object, the length of the key, and
  the answers of least key.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### The cells of a chain -/

section Chain

/-- The address of the `j`-th cell of the chain at `q`. -/
def chainCell (m : ℕ → ℕ) (q : ℕ) : ℕ → ℕ
  | 0 => q
  | j + 1 => m (chainCell m q j + 1)

/-- The cells after the first are those of the chain at the next pointer. -/
theorem chainCell_succ_eq (m : ℕ → ℕ) (q : ℕ) :
    ∀ j, chainCell m q (j + 1) = chainCell m (m (q + 1)) j
  | 0 => rfl
  | j + 1 => by
    show m (chainCell m q (j + 1) + 1) = m (chainCell m (m (q + 1)) j + 1)
    rw [chainCell_succ_eq m q j]

/-- **The cells of a stored chain**: the `j`-th cell lies below `f` and points to the `j`-th
coset. -/
theorem MatchChainAt.cell {w : ℕ} {m : ℕ → ℕ} {M : ℕ} :
    ∀ {q f : ℕ} {l : List (LCoset M)}, MatchChainAt w m q l f → ∀ j (hj : j < l.length),
      chainCell m q j + 1 < f ∧ LCosetAt w m (m (chainCell m q j)) l[j] f
  | _, _, [], _, j, hj => absurd hj (by simp)
  | _, _, _ :: _, h, 0, _ => ⟨h.1, h.2.1⟩
  | _, _, _ :: rest, h, j + 1, hj => by
    rw [chainCell_succ_eq]
    exact MatchChainAt.cell h.2.2 j (by simp at hj; omega)

end Chain

namespace BranchResumeW

variable {O : MembershipOracle} {i : ℕ}

/-- The registers of the banks. -/
abbrev bkB (C : MembershipCode O) (B : ObjBuilder i) : ℕ :=
  70 + MergeW.bk C + B.rk + SerTrans.rT C

/-- Input: the state (kept). -/
abbrev pf {M : ℕ} : Fin (40 + M) := ⟨0, by omega⟩
/-- Input: the answer (kept). -/
abbrev pa {M : ℕ} : Fin (40 + M) := ⟨1, by omega⟩
/-- `radix w` (kept). -/
abbrev beta {M : ℕ} : Fin (40 + M) := ⟨2, by omega⟩
/-- `w / 2` (kept). -/
abbrev half {M : ℕ} : Fin (40 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (40 + M) := ⟨4, by omega⟩
/-- Output: the outcome record. -/
abbrev res {M : ℕ} : Fin (40 + M) := ⟨5, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (40 + M) := ⟨6, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (40 + M) := ⟨7, by omega⟩
/-- Constant two. -/
abbrev two {M : ℕ} : Fin (40 + M) := ⟨8, by omega⟩
/-- The request. -/
abbrev q {M : ℕ} : Fin (40 + M) := ⟨9, by omega⟩
/-- The branches. -/
abbrev pbs {M : ℕ} : Fin (40 + M) := ⟨10, by omega⟩
/-- The index of the branch answered. -/
abbrev ii {M : ℕ} : Fin (40 + M) := ⟨11, by omega⟩
/-- The least key so far. -/
abbrev pmu {M : ℕ} : Fin (40 + M) := ⟨12, by omega⟩
/-- The chain of the answers of least key. -/
abbrev pch {M : ℕ} : Fin (40 + M) := ⟨13, by omega⟩
/-- Its length. -/
abbrev cnt {M : ℕ} : Fin (40 + M) := ⟨14, by omega⟩
/-- The ground set of the request. -/
abbrev dg {M : ℕ} : Fin (40 + M) := ⟨15, by omega⟩
/-- The answer read at the ground set. -/
abbrev lam {M : ℕ} : Fin (40 + M) := ⟨16, by omega⟩
/-- The relabeled object. -/
abbrev obj {M : ℕ} : Fin (40 + M) := ⟨17, by omega⟩
/-- Its key. -/
abbrev kap {M : ℕ} : Fin (40 + M) := ⟨18, by omega⟩
/-- The comparison code. -/
abbrev code {M : ℕ} : Fin (40 + M) := ⟨19, by omega⟩
/-- The new least key. -/
abbrev nmu {M : ℕ} : Fin (40 + M) := ⟨20, by omega⟩
/-- The new chain. -/
abbrev nch {M : ℕ} : Fin (40 + M) := ⟨21, by omega⟩
/-- Its length. -/
abbrev ncnt {M : ℕ} : Fin (40 + M) := ⟨22, by omega⟩
/-- Address scratch. -/
abbrev t {M : ℕ} : Fin (40 + M) := ⟨23, by omega⟩
/-- Value scratch. -/
abbrev u {M : ℕ} : Fin (40 + M) := ⟨24, by omega⟩
/-- Address scratch. -/
abbrev s {M : ℕ} : Fin (40 + M) := ⟨25, by omega⟩
/-- The number of branches. -/
abbrev len {M : ℕ} : Fin (40 + M) := ⟨26, by omega⟩
/-- The index of the next branch. -/
abbrev i1 {M : ℕ} : Fin (40 + M) := ⟨27, by omega⟩
/-- The next branch. -/
abbrev c1 {M : ℕ} : Fin (40 + M) := ⟨28, by omega⟩
/-- The request record. -/
abbrev rq {M : ℕ} : Fin (40 + M) := ⟨29, by omega⟩
/-- The state record. -/
abbrev fr {M : ℕ} : Fin (40 + M) := ⟨30, by omega⟩
/-- The procedure. -/
abbrev ctg {M : ℕ} : Fin (40 + M) := ⟨31, by omega⟩
/-- The kind of the state. -/
abbrev ckd {M : ℕ} : Fin (40 + M) := ⟨32, by omega⟩
/-- The list of the answers of least key. -/
abbrev hd {M : ℕ} : Fin (40 + M) := ⟨33, by omega⟩
/-- The chain cursor. -/
abbrev cur {M : ℕ} : Fin (40 + M) := ⟨34, by omega⟩
/-- The list cursor. -/
abbrev dst {M : ℕ} : Fin (40 + M) := ⟨35, by omega⟩
/-- The loop index. -/
abbrev k {M : ℕ} : Fin (40 + M) := ⟨36, by omega⟩
/-- The merged coset. -/
abbrev node {M : ℕ} : Fin (40 + M) := ⟨37, by omega⟩

section Banks

variable (C : MembershipCode O) (B : ObjBuilder i)

/-- The shared bank: register `j` of a routine with at most `bkB C B` registers is register
`40 + j` (the routines run one after the other). -/
def abank {kk : ℕ} (hk : kk ≤ bkB C B) (j : Fin kk) : Fin (40 + bkB C B) :=
  ⟨40 + j.val, by have := j.2; omega⟩

theorem abank_injective {kk : ℕ} (hk : kk ≤ bkB C B) : (abank C B hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem abank_ne {kk : ℕ} (hk : kk ≤ bkB C B) (j : Fin kk) (r : Fin (40 + bkB C B))
    (hr : r.val < 40) : abank C B hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

theorem le_get : 28 ≤ bkB C B := by unfold bkB; omega
theorem le_cmp : 16 ≤ bkB C B := by unfold bkB; omega
theorem le_merge : 8 + MergeW.bk C ≤ bkB C B := by unfold bkB; omega
theorem le_build : 4 + B.rk ≤ bkB C B := by unfold bkB; omega
theorem le_ser : 14 + SerTrans.rT C ≤ bkB C B := by unfold bkB; omega

/-- `AnsGetW` in the shared bank. -/
abbrev gbank : Fin 28 → Fin (40 + bkB C B) := abank C B (le_get C B)
/-- `LexCmpW` in the shared bank. -/
abbrev lbank : Fin 16 → Fin (40 + bkB C B) := abank C B (le_cmp C B)
/-- `MergeW` in the shared bank. -/
abbrev mbank : Fin (8 + MergeW.bk C) → Fin (40 + bkB C B) := abank C B (le_merge C B)
/-- The builder in the shared bank. -/
abbrev bbank : Fin (4 + B.rk) → Fin (40 + bkB C B) := abank C B (le_build C B)
/-- `SerW` in the shared bank. -/
abbrev sbank : Fin (14 + SerTrans.rT C) → Fin (40 + bkB C B) := abank C B (le_ser C B)

theorem gbank_injective : (gbank C B).Injective := abank_injective C B _
theorem lbank_injective : (lbank C B).Injective := abank_injective C B _
theorem mbank_injective : (mbank C B).Injective := abank_injective C B _
theorem bbank_injective : (bbank C B).Injective := abank_injective C B _
theorem sbank_injective : (sbank C B).Injective := abank_injective C B _

theorem gbank_ne (j : Fin 28) (r : Fin (40 + bkB C B)) (hr : r.val < 40) : gbank C B j ≠ r :=
  abank_ne C B _ j r hr
theorem lbank_ne (j : Fin 16) (r : Fin (40 + bkB C B)) (hr : r.val < 40) : lbank C B j ≠ r :=
  abank_ne C B _ j r hr
theorem mbank_ne (j : Fin (8 + MergeW.bk C)) (r : Fin (40 + bkB C B)) (hr : r.val < 40) :
    mbank C B j ≠ r :=
  abank_ne C B _ j r hr
theorem bbank_ne (j : Fin (4 + B.rk)) (r : Fin (40 + bkB C B)) (hr : r.val < 40) :
    bbank C B j ≠ r :=
  abank_ne C B _ j r hr
theorem sbank_ne (j : Fin (14 + SerTrans.rT C)) (r : Fin (40 + bkB C B)) (hr : r.val < 40) :
    sbank C B j ≠ r :=
  abank_ne C B _ j r hr

end Banks

section Roles

variable {C : MembershipCode O} {B : ObjBuilder i}

/-- `AnsGetW.pa` in its bank. -/
abbrev gPa : Fin (40 + bkB C B) := gbank C B AnsGetW.pa
/-- `AnsGetW.nd` in its bank. -/
abbrev gNd : Fin (40 + bkB C B) := gbank C B AnsGetW.nd
/-- `AnsGetW.frontier` in its bank. -/
abbrev gFr : Fin (40 + bkB C B) := gbank C B AnsGetW.frontier
/-- `AnsGetW.res` in its bank. -/
abbrev gRes : Fin (40 + bkB C B) := gbank C B AnsGetW.res
/-- `LexCmpW.pa` in its bank. -/
abbrev lPa : Fin (40 + bkB C B) := lbank C B LexCmpW.pa
/-- `LexCmpW.pb` in its bank. -/
abbrev lPb : Fin (40 + bkB C B) := lbank C B LexCmpW.pb
/-- `LexCmpW.res` in its bank. -/
abbrev lRes : Fin (40 + bkB C B) := lbank C B LexCmpW.res
/-- `MergeW.pl` in its bank. -/
abbrev mPl : Fin (40 + bkB C B) := mbank C B MergeW.pl
/-- `MergeW.nn` in its bank. -/
abbrev mNn : Fin (40 + bkB C B) := mbank C B MergeW.nn
/-- `MergeW.beta` in its bank. -/
abbrev mBeta : Fin (40 + bkB C B) := mbank C B MergeW.beta
/-- `MergeW.half` in its bank. -/
abbrev mHalf : Fin (40 + bkB C B) := mbank C B MergeW.half
/-- `MergeW.frontier` in its bank. -/
abbrev mFr : Fin (40 + bkB C B) := mbank C B MergeW.frontier
/-- `MergeW.res` in its bank. -/
abbrev mRes : Fin (40 + bkB C B) := mbank C B MergeW.res
/-- The builder's request in its bank. -/
abbrev bQ : Fin (40 + bkB C B) := bbank C B obQ
/-- The builder's permutation in its bank. -/
abbrev bPerm : Fin (40 + bkB C B) := bbank C B obPerm
/-- The builder's frontier in its bank. -/
abbrev bFr : Fin (40 + bkB C B) := bbank C B obFr
/-- The builder's result in its bank. -/
abbrev bRes : Fin (40 + bkB C B) := bbank C B obRes
/-- `SerW`'s pointer in its bank. -/
abbrev sPtr : Fin (40 + bkB C B) := sbank C B GMachineDriver.ptr
/-- `SerW`'s frontier in its bank. -/
abbrev sFr : Fin (40 + bkB C B) := sbank C B GMachineDriver.frontier
/-- `SerW`'s `radix w` in its bank. -/
abbrev sBeta : Fin (40 + bkB C B) := sbank C B (GMachineDriver.bank SerTrans.beta)
/-- `SerW`'s `w / 2` in its bank. -/
abbrev sHalf : Fin (40 + bkB C B) := sbank C B (GMachineDriver.bank SerTrans.half)

end Roles

section RoleFacts

variable (C : MembershipCode O) (B : ObjBuilder i)

/-- The bank registers of the routine are distinct. -/
theorem broles :
    (bQ (C := C) (B := B)) ≠ bPerm ∧
    (bQ (C := C) (B := B)) ≠ bFr ∧
    (bPerm (C := C) (B := B)) ≠ bFr ∧
    (bQ (C := C) (B := B)) ≠ t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The bank registers of the routine are distinct. -/
theorem sroles :
    (sPtr (C := C) (B := B)) ≠ sFr ∧
    (sPtr (C := C) (B := B)) ≠ sBeta ∧
    (sPtr (C := C) (B := B)) ≠ sHalf ∧
    (sFr (C := C) (B := B)) ≠ sBeta ∧
    (sFr (C := C) (B := B)) ≠ sHalf ∧
    (sBeta (C := C) (B := B)) ≠ sHalf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-- The bank registers of the routine are distinct. -/
theorem lroles :
    (lPa (C := C) (B := B)) ≠ lPb := by
  intro e
  have := congrArg Fin.val e
  simp [abank] at this

/-- The bank registers of the routine are distinct. -/
theorem mroles :
    (mPl (C := C) (B := B)) ≠ mNn ∧
    (mPl (C := C) (B := B)) ≠ mBeta ∧
    (mPl (C := C) (B := B)) ≠ mHalf ∧
    (mPl (C := C) (B := B)) ≠ mFr ∧
    (mNn (C := C) (B := B)) ≠ mBeta ∧
    (mNn (C := C) (B := B)) ≠ mHalf ∧
    (mNn (C := C) (B := B)) ≠ mFr ∧
    (mBeta (C := C) (B := B)) ≠ mHalf ∧
    (mBeta (C := C) (B := B)) ≠ mFr ∧
    (mHalf (C := C) (B := B)) ≠ mFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

end RoleFacts

section Program

variable (C : MembershipCode O) (B : ObjBuilder i)

/-- `AnsGetW` in its bank. -/
def getCode : Code .standard (40 + bkB C B) := AnsGetW.program.rename (gbank C B)
/-- `LexCmpW` in its bank. -/
def cmpCode' : Code .standard (40 + bkB C B) := LexCmpW.program.rename (lbank C B)
/-- `MergeW` in its bank. -/
def mergeCode : Code .standard (40 + bkB C B) := (MergeW.program C).rename (mbank C B)
/-- The builder in its bank. -/
def buildCode : Code .standard (40 + bkB C B) := B.code.rename (bbank C B)
/-- `SerW` in its bank. -/
def serCode : Code .standard (40 + bkB C B) := (SerW.program C).rename (sbank C B)

/-- **Phase A, first part**: read the state and the ground set of the request. -/
def phaseA1 : Code .standard (40 + bkB C B) := ram[
  zero ← #0; one ← #1; two ← #2;
  t ← pf + two; q ← *t; t ← t + one; pbs ← *t; t ← t + one; ii ← *t; t ← t + one; pmu ← *t;
  t ← t + one; pch ← *t; t ← t + one; cnt ← *t;
  t ← q + one; dg ← *t; u ← *q; if u = one then [ dg ← dg + dg ] else [ dg ← dg + zero ] ]

/-- **Phase A, second part**: `Λ = a.get r.deg`, the relabeled object, its key. -/
def phaseA2 : Code .standard (40 + bkB C B) := ram[
  gPa ← pa; gNd ← dg; gFr ← frontier; ⟪getCode C B⟫; lam ← gRes; frontier ← gFr;
  bQ ← q; t ← lam + one; t ← *t; bPerm ← t; bFr ← frontier; ⟪buildCode C B⟫; obj ← bRes;
  frontier ← bFr;
  sPtr ← obj; sFr ← frontier; sBeta ← beta; sHalf ← half; ⟪serCode C B⟫; kap ← sPtr;
  frontier ← sFr ]

/-- **Phase A**: read the state, the ground set, `Λ = a.get r.deg`, the relabeled object, its
key. -/
def phaseA : Code .standard (40 + bkB C B) := ram[ ⟪phaseA1 C B⟫; ⟪phaseA2 C B⟫ ]

/-- **Phase B**: compare the key with the least key so far and update the answers of least key. -/
def phaseB : Code .standard (40 + bkB C B) := ram[
  if cnt = zero then [ code ← zero ] else [ lPa ← kap; lPb ← pmu; ⟪cmpCode' C B⟫; code ← lRes ];
  if code = zero then [
    nmu ← kap; nch ← frontier; *nch ← lam; t ← nch + one; *t ← zero; t ← t + one; frontier ← t;
    ncnt ← one ]
  else [
    if code = one then [
      nmu ← pmu; nch ← frontier; *nch ← lam; t ← nch + one; *t ← pch; t ← t + one;
      frontier ← t; ncnt ← cnt + one ]
    else [ nmu ← pmu; nch ← pch; ncnt ← cnt ] ] ]

/-- **The next branch**: its request, the new state, the call record. -/
def phaseNext (tg kd : ℕ) : Code .standard (40 + bkB C B) := ram[
  t ← pbs + one; t ← t + i1; c1 ← *t;
  rq ← frontier; u ← *q; *rq ← u;
  t ← rq + one; s ← q + one; u ← *s; *t ← u;
  t ← t + one; s ← s + one; u ← *s; *t ← u;
  t ← t + one; *t ← c1;
  fr ← t + one; ctg ← #tg; *fr ← ctg;
  t ← fr + one; ckd ← #kd; *t ← ckd;
  t ← t + one; *t ← q;
  t ← t + one; *t ← pbs;
  t ← t + one; *t ← i1;
  t ← t + one; *t ← nmu;
  t ← t + one; *t ← nch;
  t ← t + one; *t ← ncnt;
  res ← t + one; *res ← zero;
  t ← res + one; *t ← rq;
  t ← t + one; *t ← fr;
  t ← t + one; frontier ← t ]

/-- One cell of the chain, written at the list cursor (which goes down). -/
def revBody : Code .standard (40 + bkB C B) := ram[
  t ← *cur; *dst ← t; dst ← dst - one; t ← cur + one; cur ← *t; k ← k + one ]

/-- All cells of the chain. -/
def revLoop : Code .standard (40 + bkB C B) := .loop (.lt k ncnt) (revBody C B)

/-- **The end of the loop**: the chain reversed into a list, its merge, the done record. -/
def phaseFinal : Code .standard (40 + bkB C B) := ram[
  hd ← frontier; *hd ← ncnt; dst ← hd + ncnt; cur ← nch; k ← #0; ⟪revLoop C B⟫;
  t ← hd + ncnt; t ← t + one; frontier ← t;
  mPl ← hd; mNn ← dg; mBeta ← beta; mHalf ← half; mFr ← frontier; ⟪mergeCode C B⟫;
  node ← mRes; frontier ← mFr;
  res ← frontier; *res ← one; t ← res + one; *t ← node; t ← t + one; frontier ← t ]

/-- **One resumption of the branch loop** (`branchResume`). -/
def program (tg kd : ℕ) : Code .standard (40 + bkB C B) := ram[
  ⟪phaseA C B⟫; ⟪phaseB C B⟫; len ← *pbs; i1 ← ii + one;
  if i1 < len then [ ⟪phaseNext C B tg kd⟫ ] else [ ⟪phaseFinal C B⟫ ] ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O) (B : ObjBuilder i)

/-- The answer read at the ground set. -/
abbrev ansOf (st : BranchSt) (a : Ans) : LCoset st.r.deg := a.get st.r.deg

/-- The answers after this one, most recent first. -/
abbrev accOf (st : BranchSt) (a : Ans) : List (LCoset st.r.deg) := ansOf st a :: st.accRev

/-- The answers of least key after this one, in order (merged at the end). -/
abbrev finalList (O : MembershipOracle) (st : BranchSt) (a : Ans) : List (LCoset st.r.deg) :=
  (minSel (brKey O st.r) (accOf st a)).reverse

/-- The instruction bound of phase A. -/
def timeA (st : BranchSt) : ℕ :=
  AnsGetW.time st.r.deg + B.time st.r + SerW.time C st.r.deg (Keys.objSize (reqObj st.r)) + 60

/-- The cells of phase A. -/
def allocA (st : BranchSt) : ℕ :=
  AnsGetW.alloc st.r.deg + B.alloc st.r + SerW.alloc C st.r.deg (Keys.objSize (reqObj st.r))

/-- The instruction bound of phase B. -/
def timeB (O : MembershipOracle) (st : BranchSt) (a : Ans) : ℕ :=
  LexCmpW.time (brKey O st.r (ansOf st a)).length + 30

/-- The instruction bound of the end, for the list `l` of the answers of least key (in order). -/
def timeFinalOf {M : ℕ} (l : List (LCoset M)) : ℕ :=
  l.length * 8 + MergeW.time C M l.length ((l.map fun c => c.2.length + 1).sum) + 40

/-- The cells of the end, for the list `l` of the answers of least key (in order). -/
def allocFinalOf {M : ℕ} (l : List (LCoset M)) : ℕ :=
  l.length + 3 + MergeW.alloc C M l.length ((l.map fun c => c.2.length + 1).sum)

/-- **The instruction bound of one resumption.** -/
def time (st : BranchSt) (a : Ans) : ℕ :=
  timeA C B st + timeB O st a + timeFinalOf C (finalList O st a) + 80

/-- **The cells used by one resumption.** -/
def alloc (st : BranchSt) (a : Ans) : ℕ :=
  allocA C B st + allocFinalOf C (finalList O st a) + 20

end Costs

/-! ### Phase A -/

/-- The instruction bound of the first part of phase A. -/
def tA1 : ℕ := 25

/-- The instruction bound of phase B, for a key of length `n`. -/
def tB (n : ℕ) : ℕ := LexCmpW.time n + 30

/-- The instruction bound of the next branch. -/
def tNext : ℕ := 60

section PhaseA

variable (C : MembershipCode O) (B : ObjBuilder i)

/-- **Phase A, first part**: the cells of the state and the ground set of the request. -/
theorem phaseA1_exec {w : ℕ} (x : Data (40 + bkB C B)) {p Q : ℕ} {r : Req}
    (hp : x.regs pf = p) (hQ : x.mem (p + 2) = Q) (hQtag : x.mem Q = r.rank)
    (hQsize : x.mem (Q + 1) = reqN r) (fp : Fits w (p + 7)) (fQ : Fits w (Q + 1))
    (fd : Fits w r.deg) (f2 : Fits w 2) :
    ∃ y, ExecWithin w (phaseA1 C B) x y tA1 ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.regs two = 2 ∧ y.regs q = Q ∧ y.regs pbs = x.mem (p + 3) ∧ y.regs ii = x.mem (p + 4) ∧
      y.regs pmu = x.mem (p + 5) ∧ y.regs pch = x.mem (p + 6) ∧ y.regs cnt = x.mem (p + 7) ∧
      y.regs dg = r.deg ∧ y.mem = x.mem ∧
      ∀ j : Fin (40 + bkB C B), j.val < 6 → y.regs j = x.regs j := by
  have hdeg := deg_eq_reqN r
  have f1 : Fits w 1 := f2.of_le (by omega)
  unfold phaseA1
  by_cases h1 : r.rank = 1
  · rw [ite_eq_left h1] at hdeg
    rw [hdeg] at fd
    wram_exec [hp, hQ, hQtag, hQsize, h1]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hdeg],
      by wram_simp, fun j hj => ?_⟩
    rcases j with ⟨j, hj'⟩
    simp only at hj
    interval_cases j <;> wram_simp
  · rw [ite_eq_right h1] at hdeg
    wram_exec [hp, hQ, hQtag, hQsize, h1]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hdeg],
      by wram_simp, fun j hj => ?_⟩
    rcases j with ⟨j, hj'⟩
    simp only at hj
    interval_cases j <;> wram_simp

set_option maxHeartbeats 8000000 in
/-- **Phase A, second part**: `Λ = a.get r.deg` (`AnsGetW`), the relabeled object (the builder),
its key (`SerW`). -/
theorem phaseA2_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkB C B)) {f : ℕ} {r : Req} {a : Ans}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hone : x.regs one = 1)
    (hdg : x.regs dg = r.deg) (hri : r.rank = i) (ha : CoAnsAt w x.mem (x.regs pa) a f)
    (hreq : CoReqAt w x.mem (x.regs q) r f)
    (hfit : Fits w (f + (AnsGetW.alloc r.deg + B.alloc r +
      SerW.alloc C r.deg (Keys.objSize (reqObj r))))) :
    ∃ y, ExecWithin w (phaseA2 C B) x y
        (AnsGetW.time r.deg + B.time r + SerW.time C r.deg (Keys.objSize (reqObj r)) + 30) ∧
      LCosetAt w y.mem (y.regs lam) (a.get r.deg) (y.regs frontier) ∧
      WordListAt w y.mem (y.regs kap) (brKey O r (a.get r.deg)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + (AnsGetW.alloc r.deg + B.alloc r +
        SerW.alloc C r.deg (Keys.objSize (reqObj r))) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (40 + bkB C B), j.val < 40 → j ≠ lam → j ≠ obj → j ≠ kap → j ≠ t →
        j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs q = v := ⟨_, rfl⟩
  rw [hPa] at ha
  rw [hQ] at hreq
  have hsz : Keys.objSize (CanonTransporter.relabelObj (a.get r.deg).1 (reqObj r)) =
      Keys.objSize (reqObj r) := objSize_relabelObj _ _
  obtain ⟨db1, db2, db3, db4⟩ := broles C B
  obtain ⟨ds1, ds2, ds3, ds4, ds5, ds6⟩ := sroles C B
  unfold phaseA2
  -- `Λ = a.get r.deg`
  wram_exec [hPa, hdg, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (gbank C B)) (M := r.deg) (f := f) (a := a)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp [hf])
      (by show z₁.regs gNd = r.deg; subst hz₁; wram_simp [hdg])
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp [hPa]; exact ha)
      (hfit.of_le (by omega)))
    renamed (gbank_injective C B) with u₁ ⟨⟨hΛ₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (40 + bkB C B), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => gbank_ne C B l j hj
  have hΛ₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get r.deg) (u₁.regs gFr) := hΛ₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc r.deg := hhi₁
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁q : u₁.regs q = Q := by rw [k₁ q (by simp)]; subst hz₁; wram_simp [hQ]
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp [hone]
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hΛ₁'
  rw [hF₁] at hlo₁' hhi₁'
  have hLf := hΛ₁'.1
  obtain ⟨R, hR⟩ : ∃ v, u₁.mem (L + 1) = v := ⟨_, rfl⟩
  have hperm : PermAt w u₁.mem R (a.get r.deg).1 F₁ := by rw [← hR]; exact hΛ₁'.rep
  have fL : Fits w (L + 1) := hfit.of_le (by omega)
  -- the relabeled object
  wram_exec [hL, hF₁, u₁q, hR, u₁one]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  have hb1 : (z₂.comap (bbank C B)).regs obFr = F₁ := by
    show z₂.regs bFr = F₁
    subst hz₂
    wram_simp
  have hb2 : CoReqAt w (z₂.comap (bbank C B)).mem ((z₂.comap (bbank C B)).regs obQ) r F₁ := by
    show CoReqAt w z₂.mem (z₂.regs bQ) r F₁
    have e : z₂.regs bQ = Q := by subst hz₂; wram_simp [u₁q]
    rw [em₂, e]
    exact (hreq.mono_mem u₁low).mono (by omega)
  have hb3 : PermAt w (z₂.comap (bbank C B)).mem ((z₂.comap (bbank C B)).regs obPerm)
      (a.get r.deg).1 F₁ := by
    show PermAt w z₂.mem (z₂.regs bPerm) (a.get r.deg).1 F₁
    have e : z₂.regs bPerm = R := by subst hz₂; wram_simp [hR]
    rw [em₂, e]
    exact hperm
  wram_call (B.exec (z₂.comap (bbank C B)) (f := F₁) (r := r) (π := (a.get r.deg).1) hw hri
      hb1 hb2 hb3 (hfit.of_le (by omega)))
    renamed (bbank_injective C B) with u₂ ⟨⟨hX₂, hlo₂, hhi₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (40 + bkB C B), j.val < 40 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => bbank_ne C B l j hj
  have hX₂' : HFObjAt w u₂.mem (u₂.regs bRes)
      (CanonTransporter.relabelObj (a.get r.deg).1 (reqObj r)) (u₂.regs bFr) := hX₂
  have hlo₂' : F₁ ≤ u₂.regs bFr := hlo₂
  have hhi₂' : u₂.regs bFr ≤ F₁ + B.alloc r := hhi₂
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂beta : u₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hz₂; wram_simp [u₁beta]
  have u₂half : u₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hz₂; wram_simp [u₁half]
  have u₂lam : u₂.regs lam = L := by rw [k₂ lam (by simp)]; subst hz₂; wram_simp [hL]
  obtain ⟨X, hX⟩ : ∃ v, u₂.regs bRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs bFr = v := ⟨_, rfl⟩
  rw [hX, hF₂] at hX₂'
  rw [hF₂] at hlo₂' hhi₂'
  -- its key
  wram_exec [hX, hF₂, u₂beta, u₂half]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (SerW.exec C hw (z₃.comap (sbank C B)) (N := r.deg) (f := F₂)
      (X := CanonTransporter.relabelObj (a.get r.deg).1 (reqObj r))
      (by show z₃.regs sFr = F₂; subst hz₃; wram_simp)
      (by show HFObjAt w z₃.mem (z₃.regs sPtr) _ F₂
          rw [em₃]; subst hz₃; wram_simp; exact hX₂')
      (by show z₃.regs sBeta = radix w; subst hz₃; wram_simp)
      (by show z₃.regs sHalf = w / 2; subst hz₃; wram_simp)
      (hfit.of_le (by rw [hsz]; omega)))
    renamed (sbank_injective C B) with u₃ ⟨⟨hK₃, hlo₃, hhi₃, hmem₃, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin (40 + bkB C B), j.val < 40 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => sbank_ne C B l j hj
  have hK₃' : WordListAt w u₃.mem (u₃.regs sPtr)
      (ser O (CanonTransporter.relabelObj (a.get r.deg).1 (reqObj r))) (u₃.regs sFr) := hK₃
  have hlo₃' : F₂ ≤ u₃.regs sFr := hlo₃
  have hhi₃' : u₃.regs sFr ≤ F₂ + SerW.alloc C r.deg
      (Keys.objSize (CanonTransporter.relabelObj (a.get r.deg).1 (reqObj r))) := hhi₃
  rw [hsz] at hhi₃'
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃lam : u₃.regs lam = L := by rw [k₃ lam (by simp)]; subst hz₃; wram_simp [u₂lam]
  wram_exec
  refine ⟨by simp only [hsz]; omega, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
    rw [u₃lam]
    refine (hΛ₁'.mono_mem fun c hc => ?_).mono (by omega)
    rw [u₃low c (by omega), u₂low c hc]
  · wram_simp
    exact hK₃'
  · wram_simp
    rw [u₃low c (by omega), u₂low c (by omega), u₁low c hc]
  · wram_simp
    rw [k₃ j hj]
    subst hz₃
    wram_simp
    rw [k₂ j hj]
    subst hz₂
    wram_simp
    rw [k₁ j hj]
    subst hz₁
    wram_simp

/-- **Phase A**: the cells of the state, `Λ = a.get r.deg`, the relabeled object, its key. -/
theorem phaseA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkB C B)) {f p tg kd : ℕ}
    {st : BranchSt} {a : Ans} (hf : x.regs frontier = f) (hp : x.regs pf = p)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hst : BranchFrameAt O tg kd w x.mem p st f) (hri : st.r.rank = i)
    (ha : CoAnsAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + allocA C B st)) :
    ∃ y, ExecWithin w (phaseA C B) x y (timeA C B st) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs q = x.mem (p + 2) ∧
      y.regs pbs = x.mem (p + 3) ∧ y.regs ii = st.i ∧ y.regs pmu = x.mem (p + 5) ∧
      y.regs pch = x.mem (p + 6) ∧ y.regs cnt = (minSel (brKey O st.r) st.accRev).length ∧
      y.regs dg = st.r.deg ∧
      LCosetAt w y.mem (y.regs lam) (ansOf st a) (y.regs frontier) ∧
      WordListAt w y.mem (y.regs kap) (brKey O st.r (ansOf st a)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + allocA C B st ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pf = p ∧ y.regs pa = x.regs pa ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨hpf, -, -, hreq, -, hi, -, -, -, hcnt⟩ := hst
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (p + 2) = v := ⟨_, rfl⟩
  rw [hQ] at hreq
  have hQf := hreq.lt
  have hal : allocA C B st = AnsGetW.alloc st.r.deg + B.alloc st.r +
      SerW.alloc C st.r.deg (Keys.objSize (reqObj st.r)) := rfl
  have hGA : AnsGetW.alloc st.r.deg = st.r.deg + 5 := rfl
  obtain ⟨y₁, hy₁, y₁zero, y₁one, y₁two, y₁q, y₁pbs, y₁ii, y₁pmu, y₁pch, y₁cnt, y₁dg, y₁mem,
      y₁low⟩ :=
    phaseA1_exec C B x (r := st.r) hp hQ hreq.tag hreq.size (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have y₁f : y₁.regs frontier = f := by rw [y₁low frontier (by simp), hf]
  have y₁beta : y₁.regs beta = radix w := by rw [y₁low beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [y₁low half (by simp), hhalf]
  have y₁pa : y₁.regs pa = x.regs pa := y₁low pa (by simp)
  have y₁pf : y₁.regs pf = p := by rw [y₁low pf (by simp), hp]
  obtain ⟨y₂, hy₂, hΛ₂, hK₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
    phaseA2_exec C B hw y₁ (r := st.r) (a := a) y₁f y₁beta y₁half y₁one y₁dg hri
      (by rw [y₁mem, y₁pa]; exact ha) (by rw [y₁mem, y₁q]; exact hreq) (by rw [← hal]; exact hfit)
  refine ⟨y₂, (hy₁.seq hy₂).mono (by unfold timeA tA1; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hΛ₂, hK₂, hlo₂, by rw [hal]; exact hhi₂, fun c hc => by rw [hmem₂ c hc, y₁mem], ?_, ?_, ?_, ?_⟩
  · rw [hkeep₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      y₁zero]
  · rw [hkeep₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁one]
  · rw [hkeep₂ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁two]
  · rw [hkeep₂ q (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁q, hQ]
  · rw [hkeep₂ pbs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁pbs]
  · rw [hkeep₂ ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁ii, hi]
  · rw [hkeep₂ pmu (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁pmu]
  · rw [hkeep₂ pch (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁pch]
  · rw [hkeep₂ cnt (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁cnt,
      hcnt]
  · rw [hkeep₂ dg (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁dg]
  · rw [hkeep₂ pf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁pf]
  · rw [hkeep₂ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁pa]
  · rw [hkeep₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      y₁beta]
  · rw [hkeep₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      y₁half]

end PhaseA

/-! ### Phase B: the update -/

section PhaseB

variable (C : MembershipCode O) (B : ObjBuilder i)

set_option maxHeartbeats 4000000 in
/-- **Phase B**: from the answers `acc` so far (their least key `μ` and the chain of the answers of
least key) and the new answer `Λ` with its key, the least key and the chain of the answers of least
key of `Λ :: acc`, with one comparison (none for the first answer). -/
theorem phaseB_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (40 + bkB C B)) {F M : ℕ}
    {key : LCoset M → List ℕ} {acc : List (LCoset M)} {Λ : LCoset M}
    (hF : y.regs frontier = F) (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (hcnt : y.regs cnt = (minSel key acc).length)
    (hch : MatchChainAt w y.mem (y.regs pch) (minSel key acc) F)
    (hmu : acc ≠ [] → ∃ μ, WordListAt w y.mem (y.regs pmu) μ F ∧ (∀ x ∈ acc, μ ≤ key x) ∧
      ∃ x ∈ acc, key x = μ)
    (hlam : LCosetAt w y.mem (y.regs lam) Λ F) (hkap : WordListAt w y.mem (y.regs kap) (key Λ) F)
    (hfc : Fits w ((minSel key acc).length + 1)) (hfit : Fits w (F + 2)) :
    ∃ z, ExecWithin w (phaseB C B) y z (tB (key Λ).length) ∧
      (∃ μ', WordListAt w z.mem (z.regs nmu) μ' (z.regs frontier) ∧
        (∀ x ∈ Λ :: acc, μ' ≤ key x) ∧ ∃ x ∈ Λ :: acc, key x = μ') ∧
      MatchChainAt w z.mem (z.regs nch) (minSel key (Λ :: acc)) (z.regs frontier) ∧
      z.regs ncnt = (minSel key (Λ :: acc)).length ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + 2 ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (40 + bkB C B), j.val < 40 → j ≠ code → j ≠ nmu → j ≠ nch → j ≠ ncnt → j ≠ t →
        j ≠ frontier → z.regs j = y.regs j := by
  obtain ⟨Ka, hKa⟩ : ∃ v, y.regs kap = v := ⟨_, rfl⟩
  obtain ⟨La, hLa⟩ : ∃ v, y.regs lam = v := ⟨_, rfl⟩
  obtain ⟨Mu, hMu⟩ : ∃ v, y.regs pmu = v := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ v, y.regs pch = v := ⟨_, rfl⟩
  rw [hKa] at hkap
  rw [hLa] at hlam
  rw [hCh] at hch
  have hLaF := hlam.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hkapF : ∀ m' : ℕ → ℕ, (∀ c < F, m' c = y.mem c) → WordListAt w m' Ka (key Λ) (F + 2) :=
    fun m' hm => (hkap.mono_mem hm).mono (by omega)
  have hlamF : ∀ m' : ℕ → ℕ, (∀ c < F, m' c = y.mem c) → LCosetAt w m' La Λ (F + 2) :=
    fun m' hm => (hlam.mono_mem hm).mono (by omega)
  have hchF : ∀ m' : ℕ → ℕ, (∀ c < F, m' c = y.mem c) →
      MatchChainAt w m' Ch (minSel key acc) (F + 2) :=
    fun m' hm => (hch.mono_mem hm).mono (by omega)
  have dl := lroles C B
  unfold phaseB
  by_cases hc0 : (minSel key acc).length = 0
  · -- the first answer
    have hacc : acc = [] := by
      by_contra hne
      exact minSel_ne_nil hne (List.length_eq_zero_iff.1 hc0)
    subst hacc
    have hc0' : y.regs cnt = 0 := by rw [hcnt]; rfl
    wram_exec [hc0', hzero, hKa, hLa, hF, hone]
    refine ⟨by unfold tB; omega, ⟨key Λ, ?_, fun x hx => ?_, ⟨Λ, List.mem_singleton_self Λ, rfl⟩⟩, ?_, ?_,
      by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp,
      fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp⟩
    · wram_simp
      exact hkapF _ fun c hc => by sw19co_upd
    · rw [List.mem_singleton.1 hx]
    · rw [minSel_singleton]
      refine ⟨by wram_simp; omega, ?_, trivial⟩
      wram_simp
      exact hlamF _ fun c hc => by sw19co_upd
    · rw [minSel_singleton, List.length_singleton]
      wram_simp
  · -- a comparison with the least key so far
    have hne : acc ≠ [] := by
      rintro rfl
      exact hc0 rfl
    obtain ⟨μ, hμw, hμle, hμex⟩ := hmu hne
    rw [hMu] at hμw
    have hcne : ¬y.regs cnt = 0 := by rw [hcnt]; exact hc0
    wram_exec [hcne, hzero, hKa, hMu]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = y.mem := by subst hz₁; rfl
    wram_call (LexCmpW.exec hw (z₁.comap (lbank C B)) (l₁ := key Λ) (l₂ := μ) (f := F)
        (by show WordListAt w z₁.mem (z₁.regs lPa) (key Λ) F
            rw [em₁]; subst hz₁; wram_simp [hKa]; exact hkap)
        (by show WordListAt w z₁.mem (z₁.regs lPb) μ F
            rw [em₁]; subst hz₁; wram_simp [hMu]; exact hμw)
        (hfit.of_le (by omega)))
      renamed (lbank_injective C B) with u₁ ⟨⟨hcode₁, hmem₁, -, -⟩, hframe₁⟩
    have k₁ : ∀ j : Fin (40 + bkB C B), j.val < 40 → u₁.regs j = z₁.regs j :=
      fun j hj => hframe₁ j fun l => lbank_ne C B l j hj
    have hcode₁' : u₁.regs lRes = cmpCode (key Λ) μ := hcode₁
    have em₁' : u₁.mem = y.mem := by rw [hmem₁, em₁]
    have u₁zero : u₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hz₁; wram_simp [hzero]
    have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp [hone]
    have u₁kap : u₁.regs kap = Ka := by rw [k₁ kap (by simp)]; subst hz₁; wram_simp [hKa]
    have u₁lam : u₁.regs lam = La := by rw [k₁ lam (by simp)]; subst hz₁; wram_simp [hLa]
    have u₁pmu : u₁.regs pmu = Mu := by rw [k₁ pmu (by simp)]; subst hz₁; wram_simp [hMu]
    have u₁pch : u₁.regs pch = Ch := by rw [k₁ pch (by simp)]; subst hz₁; wram_simp [hCh]
    have u₁cnt : u₁.regs cnt = (minSel key acc).length := by
      rw [k₁ cnt (by simp)]; subst hz₁; wram_simp [hcnt]
    have u₁f : u₁.regs frontier = F := by rw [k₁ frontier (by simp)]; subst hz₁; wram_simp [hF]
    have u₁keep : ∀ j : Fin (40 + bkB C B), j.val < 40 → j ≠ code → u₁.regs j = y.regs j := by
      intro j hj hjc
      rw [k₁ j hj]
      subst hz₁
      wram_simp
    rcases lt_trichotomy (key Λ) μ with hlt | heq | hgt
    · -- a new least key
      have hc : cmpCode (key Λ) μ = 0 := cmpCode_eq_zero_iff.2 hlt
      have hmin := minSel_cons_of_lt hμle hlt
      wram_exec [hcode₁', hc, u₁zero, u₁kap, u₁lam, u₁f, u₁one]
      refine ⟨by unfold tB; omega, ⟨key Λ, ?_, fun x hx => ?_, ⟨Λ, List.mem_cons_self, rfl⟩⟩, ?_, ?_,
        by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; rw [em₁'],
        fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp; exact u₁keep j hj h₁⟩
      · wram_simp
        exact hkapF _ fun c hc => by sw19co_upd; rw [em₁']
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact le_of_lt (lt_of_lt_of_le hlt (hμle x hx))
      · rw [hmin]
        refine ⟨by wram_simp; omega, ?_, trivial⟩
        wram_simp
        exact hlamF _ fun c hc => by sw19co_upd; rw [em₁']
      · rw [hmin, List.length_singleton]
        wram_simp
    · -- another answer of the least key
      have hc : cmpCode (key Λ) μ = 1 := cmpCode_eq_one_iff.2 heq
      have hmin := minSel_cons_of_eq hμex heq hμle
      have hc0' : (1 : ℕ) ≠ 0 := by omega
      wram_exec [hcode₁', hc, u₁zero, u₁one, u₁pmu, u₁lam, u₁f, u₁pch, u₁cnt]
      refine ⟨by unfold tB; omega, ⟨μ, ?_, fun x hx => ?_, ?_⟩, ?_, ?_, by wram_simp; omega,
        by wram_simp; omega, fun c hc => by wram_simp; rw [em₁'],
        fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp; exact u₁keep j hj h₁⟩
      · wram_simp
        exact (hμw.mono_mem fun c hc => by sw19co_upd; rw [em₁']).mono (by omega)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact le_of_eq heq.symm
        · exact hμle x hx
      · obtain ⟨b, hb, hkb⟩ := hμex
        exact ⟨b, List.mem_cons_of_mem _ hb, hkb⟩
      · rw [hmin]
        refine ⟨by wram_simp; omega, ?_, ?_⟩
        · wram_simp
          exact hlamF _ fun c hc => by sw19co_upd; rw [em₁']
        · wram_simp
          exact hchF _ fun c hc => by sw19co_upd; rw [em₁']
      · rw [hmin, List.length_cons]
        wram_simp
    · -- a larger key
      have hc : cmpCode (key Λ) μ = 2 := cmpCode_eq_two_iff.2 hgt
      have hmin := minSel_cons_of_gt hμex hgt
      wram_exec [hcode₁', hc, u₁zero, u₁one, u₁pmu, u₁pch, u₁cnt, u₁f]
      refine ⟨by unfold tB; omega, ⟨μ, ?_, fun x hx => ?_, ?_⟩, ?_, ?_, by wram_simp; omega,
        by wram_simp; omega, fun c hc => by wram_simp; rw [em₁'],
        fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp; exact u₁keep j hj h₁⟩
      · wram_simp
        rw [em₁']
        exact hμw.mono (by omega)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact le_of_lt hgt
        · exact hμle x hx
      · obtain ⟨b, hb, hkb⟩ := hμex
        exact ⟨b, List.mem_cons_of_mem _ hb, hkb⟩
      · rw [hmin]
        wram_simp
        rw [em₁']
        exact hch.mono (by omega)
      · rw [hmin]
        wram_simp

end PhaseB

/-! ### The next branch -/

section PhaseNext

variable (C : MembershipCode O) (B : ObjBuilder i)

set_option maxHeartbeats 4000000 in
/-- **The next branch**: the request of branch `i + 1` (the request record with its last cell
replaced), the state `⟨r, bs, i + 1, acc'⟩`, the call record. -/
theorem phaseNext_exec (tg kd : ℕ) {w : ℕ} (z : Data (40 + bkB C B)) {F Qa Bsa : ℕ}
    {st : BranchSt} {acc' : List (LCoset st.r.deg)}
    (hF : z.regs frontier = F) (hzero : z.regs zero = 0) (hone : z.regs one = 1)
    (hq : z.regs q = Qa) (hreq : CoReqAt w z.mem Qa st.r F)
    (hpbs : z.regs pbs = Bsa) (hbs : LCosetListAt w z.mem Bsa st.bs F)
    (hi1 : z.regs i1 = st.i + 1) (hlt : st.i + 1 < st.bs.length) (hri : st.r.rank = i)
    (hlen : acc'.length = st.i + 1)
    (hmu : ∃ μ', WordListAt w z.mem (z.regs nmu) μ' F ∧ (∀ x ∈ acc', μ' ≤ brKey O st.r x) ∧
      ∃ x ∈ acc', brKey O st.r x = μ')
    (hch : MatchChainAt w z.mem (z.regs nch) (minSel (brKey O st.r) acc') F)
    (hcnt : z.regs ncnt = (minSel (brKey O st.r) acc').length)
    (htg : Fits w tg) (hkd : Fits w kd) (hfit : Fits w (F + 15)) :
    ∃ y, ExecWithin w (phaseNext C B tg kd) z y tNext ∧
      GYieldAt coRep (branchRankRep O tg kd i) w y.mem (y.regs res)
        (.call (withD st.r st.bs[st.i + 1]) ⟨st.r, st.bs, st.i + 1, acc'⟩) (y.regs frontier) ∧
      y.regs frontier = F + 15 ∧ (∀ c < F, y.mem c = z.mem c) ∧
      ∀ j : Fin (40 + bkB C B), j.val < 6 → j ≠ frontier → j ≠ res → y.regs j = z.regs j := by
  obtain ⟨Nm, hNm⟩ : ∃ v, z.regs nmu = v := ⟨_, rfl⟩
  obtain ⟨Nc, hNc⟩ : ∃ v, z.regs nch = v := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ : ∃ v, z.regs ncnt = v := ⟨_, rfl⟩
  rw [hNm] at hmu
  rw [hNc] at hch
  rw [hCn] at hcnt
  have hQf := hreq.lt
  have hBf := hbs.1
  have hc1 : LCosetAt w z.mem (z.mem (Bsa + 1 + (st.i + 1))) st.bs[st.i + 1] F :=
    hbs.2.2 (st.i + 1) hlt
  obtain ⟨C1, hC1⟩ : ∃ v, z.mem (Bsa + 1 + (st.i + 1)) = v := ⟨_, rfl⟩
  rw [hC1] at hc1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fB : Fits w (Bsa + 1 + (st.i + 1)) := hfit.of_le (by omega)
  have fQ : Fits w (Qa + 2) := hfit.of_le (by omega)
  have hqy : ∀ m' : ℕ → ℕ, (∀ c < F, m' c = z.mem c) → CoReqAt w m' Qa st.r (F + 15) :=
    fun m' hm => (hreq.mono_mem hm).mono (by omega)
  unfold phaseNext
  wram_exec [hpbs, hi1, hC1, hq, hF, hzero, hone, hNm, hNc, hCn]
  refine ⟨?_, by wram_simp, fun c hc => by wram_simp, fun j hj h₁ h₂ => ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · refine CoReqAt.withD (q := Qa) (hqy _ fun c hc => by wram_simp) (by wram_simp; omega)
        (by wram_simp) (by wram_simp) (by wram_simp) ?_
      wram_simp
      exact (hc1.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · refine ⟨⟨by wram_simp; omega, by wram_simp, by wram_simp, ?_, ?_, by wram_simp, hlt,
        fun _ => ?_, ?_, by wram_simp; rw [hcnt]⟩, hri, hlen⟩
      · wram_simp
        exact hqy _ fun c hc => by sw19co_upd
      · wram_simp
        exact (hbs.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · obtain ⟨μ', hμw, hle, hex⟩ := hmu
        refine ⟨μ', ?_, hle, hex⟩
        wram_simp
        exact (hμw.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · wram_simp
        exact (hch.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · rcases j with ⟨j, hj'⟩
    simp only at hj
    interval_cases j <;> first | (wram_simp; done) | (exfalso; exact h₁ rfl) | (exfalso; exact h₂ rfl)

end PhaseNext

/-! ### The end: the reversal of the chain and the merge -/

section PhaseFinal

variable (C : MembershipCode O) (B : ObjBuilder i)

/-- The invariant of the reversal after `j` cells: the list at `F` (`Nc` entries) gets the pointer
of the `j'`-th cell of the chain at `Ch` (in the memory `m₀` at the start of the loop) at
`F + Nc - j'`, for `j' < j`. -/
def RInv (x₀ : Data (40 + bkB C B)) (F Ch Nc : ℕ) (m₀ : ℕ → ℕ) (j : ℕ)
    (y : Data (40 + bkB C B)) : Prop :=
  y.regs dst = F + Nc - j ∧ y.regs cur = chainCell m₀ Ch j ∧
    (∀ j' < j, y.mem (F + Nc - j') = m₀ (chainCell m₀ Ch j')) ∧
    (∀ c, (c ≤ F + Nc - j ∨ F + Nc < c) → y.mem c = m₀ c) ∧
    ∀ r : Fin (40 + bkB C B), r ≠ t → r ≠ dst → r ≠ cur → r ≠ k → y.regs r = x₀.regs r

/-- One cell of the reversal. -/
theorem rev_step {w : ℕ} {x₀ : Data (40 + bkB C B)} {F Ch Nc M : ℕ} {m₀ : ℕ → ℕ}
    {l : List (LCoset M)} (hch : MatchChainAt w m₀ Ch l F) (hNc : l.length = Nc)
    (hone : x₀.regs one = 1) (hfit : Fits w (F + Nc + 1)) (y : Data (40 + bkB C B))
    (hy : RInv C B x₀ F Ch Nc m₀ (y.regs k) y) (hlt : y.regs k < Nc) :
    ∃ z, ExecWithin w (revBody C B) y z 6 ∧ RInv C B x₀ F Ch Nc m₀ (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ydst, ycur, ywr, yfr, yregs⟩ := hy
  have hcell := MatchChainAt.cell hch j (by omega)
  have yone : y.regs one = 1 := by
    rw [yregs one (by simp) (by simp) (by simp) (by simp), hone]
  have r1 : y.mem (chainCell m₀ Ch j) = m₀ (chainCell m₀ Ch j) := yfr _ (Or.inl (by omega))
  have f1 : Fits w (F + Nc - j) := hfit.of_le (by omega)
  have f2 : Fits w (chainCell m₀ Ch j + 1) := hfit.of_le (by omega)
  have f3 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold revBody
  wram_exec [ycur, r1, ydst, yone, hj]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    omega
  · wram_simp
    rw [yfr _ (Or.inl (by omega))]
    rfl
  · intro j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
    · wram_simp
      exact ywr j' hj'
    · wram_simp
  · intro c hc
    wram_simp
    exact yfr c (by omega)
  · intro r h₁ h₂ h₃ h₄
    wram_simp
    exact yregs r h₁ h₂ h₃ h₄

set_option maxHeartbeats 8000000 in
/-- **The end of the loop**: the chain `l` (most recent first) reversed into a list at the
frontier, its merge (`MergeW`), the done record of `⟨M, merge O l.reverse⟩`. -/
theorem phaseFinal_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (40 + bkB C B)) {F M : ℕ}
    {l : List (LCoset M)} {σ : Type} {S : MemRep σ}
    (hF : z.regs frontier = F) (hone : z.regs one = 1) (hbeta : z.regs beta = radix w)
    (hhalf : z.regs half = w / 2) (hdg : z.regs dg = M)
    (hch : MatchChainAt w z.mem (z.regs nch) l F) (hcnt : z.regs ncnt = l.length)
    (hfit : Fits w (F + allocFinalOf C l.reverse)) :
    ∃ y, ExecWithin w (phaseFinal C B) z y (timeFinalOf C l.reverse) ∧
      GYieldAt coRep S w y.mem (y.regs res) (.done ⟨M, merge O l.reverse⟩) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + allocFinalOf C l.reverse ∧
      (∀ c < F, y.mem c = z.mem c) ∧
      ∀ j : Fin (40 + bkB C B), j.val < 6 → j ≠ frontier → j ≠ res → y.regs j = z.regs j := by
  obtain ⟨Ch, hCh⟩ : ∃ v, z.regs nch = v := ⟨_, rfl⟩
  rw [hCh] at hch
  obtain ⟨Nc, hNc⟩ : ∃ v, l.length = v := ⟨_, rfl⟩
  rw [hNc] at hcnt
  have hal : allocFinalOf C l.reverse =
      Nc + 3 + MergeW.alloc C M Nc ((l.reverse.map fun c => c.2.length + 1).sum) := by
    unfold allocFinalOf
    rw [List.length_reverse, hNc]
  have htm : timeFinalOf C l.reverse =
      Nc * 8 + MergeW.time C M Nc ((l.reverse.map fun c => c.2.length + 1).sum) + 40 := by
    unfold timeFinalOf
    rw [List.length_reverse, hNc]
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fN : Fits w (F + Nc + 1) := hfit.of_le (by omega)
  obtain ⟨dm1, dm2, dm3, dm4, dm5, dm6, dm7, dm8, dm9, dm10⟩ := mroles C B
  unfold phaseFinal
  wram_exec [hF, hcnt, hCh]
  refine WP.name fun z₁ hz₁ => ?_
  have z₁k : z₁.regs k = 0 := by subst hz₁; wram_simp
  have z₁one : z₁.regs one = 1 := by subst hz₁; wram_simp [hone]
  have z₁ncnt : z₁.regs ncnt = Nc := by subst hz₁; wram_simp [hcnt]
  have z₁F : z₁.mem F = Nc := by subst hz₁; wram_simp [hcnt]
  have z₁low : ∀ c < F, z₁.mem c = z.mem c := fun c hc => by subst hz₁; wram_simp
  have hch₁ : MatchChainAt w z₁.mem Ch l F := hch.mono_mem z₁low
  have hI₀ : RInv C B z₁ F Ch Nc z₁.mem (z₁.regs k) z₁ := by
    rw [z₁k]
    refine ⟨by subst hz₁; wram_simp [hcnt], by subst hz₁; wram_simp [hCh]; rfl,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl, fun r _ _ _ _ => rfl⟩
  obtain ⟨z₂, hz₂, ⟨-, -, z₂wr, z₂fr, z₂regs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := ncnt) (body := revBody C B) (N := Nc) (T := 6)
      (RInv C B z₁ F Ch Nc z₁.mem)
      (fun y hy => by rw [hy.2.2.2.2 ncnt (by simp) (by simp) (by simp) (by simp), z₁ncnt])
      (rev_step C B hch₁ hNc z₁one fN) (by omega) hI₀
  rw [z₁k, Nat.sub_zero] at hz₂
  have z₂hd : z₂.regs hd = F := by
    rw [z₂regs hd (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hF]
  have z₂ncnt : z₂.regs ncnt = Nc := by
    rw [z₂regs ncnt (by simp) (by simp) (by simp) (by simp), z₁ncnt]
  have z₂one : z₂.regs one = 1 := by
    rw [z₂regs one (by simp) (by simp) (by simp) (by simp), z₁one]
  have z₂dg : z₂.regs dg = M := by
    rw [z₂regs dg (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hdg]
  have z₂beta : z₂.regs beta = radix w := by
    rw [z₂regs beta (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hbeta]
  have z₂half : z₂.regs half = w / 2 := by
    rw [z₂regs half (by simp) (by simp) (by simp) (by simp)]; subst hz₁; wram_simp [hhalf]
  have z₂low : ∀ c < F, z₂.mem c = z.mem c := fun c hc => by
    rw [z₂fr c (Or.inl (by omega)), z₁low c hc]
  have hlist : LCosetListAt w z₂.mem F l.reverse (F + Nc + 1) := by
    refine ⟨by rw [List.length_reverse]; omega, ?_, fun idx hidx => ?_⟩
    · rw [z₂fr F (Or.inl (by omega)), z₁F, List.length_reverse, hNc]
    · rw [List.length_reverse] at hidx
      have hj' : Nc - 1 - idx < Nc := by omega
      have e : F + 1 + idx = F + Nc - (Nc - 1 - idx) := by omega
      rw [e, z₂wr (Nc - 1 - idx) hj']
      have hcell := MatchChainAt.cell hch₁ (Nc - 1 - idx) (by omega)
      rw [List.getElem_reverse]
      have e2 : l.length - 1 - idx = Nc - 1 - idx := by omega
      simp only [e2]
      exact (hcell.2.mono_mem fun c hc => z₂fr c (Or.inl (by omega))).mono (by omega)
  refine WP.of_execWithin hz₂ ?_
  wram_exec [z₂hd, z₂ncnt, z₂one, z₂dg, z₂beta, z₂half]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = z₂.mem := by subst hz₃; rfl
  have hm1 : (z₃.comap (mbank C B)).regs MergeW.frontier = F + Nc + 1 := by
    show z₃.regs mFr = F + Nc + 1
    subst hz₃
    wram_simp
  have hm2 : (z₃.comap (mbank C B)).regs MergeW.nn = M := by
    show z₃.regs mNn = M
    subst hz₃
    wram_simp
  have hm3 : (z₃.comap (mbank C B)).regs MergeW.beta = radix w := by
    show z₃.regs mBeta = radix w
    subst hz₃
    wram_simp
  have hm4 : (z₃.comap (mbank C B)).regs MergeW.half = w / 2 := by
    show z₃.regs mHalf = w / 2
    subst hz₃
    wram_simp
  have hm5 : LCosetListAt w (z₃.comap (mbank C B)).mem ((z₃.comap (mbank C B)).regs MergeW.pl)
      l.reverse (F + Nc + 1) := by
    show LCosetListAt w z₃.mem (z₃.regs mPl) l.reverse (F + Nc + 1)
    have e : z₃.regs mPl = F := by subst hz₃; wram_simp
    rw [em₃, e]
    exact hlist
  wram_call (MergeW.exec C hw (z₃.comap (mbank C B)) (N := M) (f := F + Nc + 1) (n := Nc)
      (T := (l.reverse.map fun c => c.2.length + 1).sum) (l := l.reverse) hm1 hm2 hm3 hm4 hm5
      (by rw [List.length_reverse]; omega) le_rfl (hfit.of_le (by rw [hal]; omega)))
    renamed (mbank_injective C B) with u₄ ⟨⟨hres₄, hnode₄, hlo₄, hhi₄, hmem₄, -, -, -, -⟩,
      hframe₄⟩
  have k₄ : ∀ j : Fin (40 + bkB C B), j.val < 40 → u₄.regs j = z₃.regs j :=
    fun j hj => hframe₄ j fun l => mbank_ne C B l j hj
  have hnode₄' : LCosetAt w u₄.mem (u₄.regs mRes) (merge O l.reverse) (u₄.regs mFr) := hnode₄
  have hlo₄' : F + Nc + 1 ≤ u₄.regs mFr := hlo₄
  have hhi₄' : u₄.regs mFr ≤ F + Nc + 1 +
      MergeW.alloc C M Nc ((l.reverse.map fun c => c.2.length + 1).sum) := hhi₄
  have u₄one : u₄.regs one = 1 := by rw [k₄ one (by simp)]; subst hz₃; wram_simp [z₂one]
  have u₄low : ∀ c < F, u₄.mem c = z.mem c := fun c hc => by
    rw [hmem₄ c (by omega), em₃, z₂low c hc]
  have hres₄' : u₄.regs mRes < u₄.regs mFr := by have := hnode₄'.1; omega
  have fE : Fits w (u₄.regs mFr + 1 + 1) := hfit.of_le (by rw [hal]; omega)
  wram_exec [u₄one]
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
    fun c hc => by wram_simp; exact u₄low c hc, fun j hj h₁ h₂ => ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    show LCosetAt w _ _ (merge O l.reverse) _
    wram_simp
    exact (hnode₄'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · rcases j with ⟨j, hj'⟩
    simp only at hj
    have hj6 : j ≠ 4 := fun e => h₁ (by subst e; rfl)
    have hj5 : j ≠ 5 := fun e => h₂ (by subst e; rfl)
    wram_simp
    rw [k₄ ⟨j, hj'⟩ (by simp only; omega)]
    subst hz₃
    wram_simp
    rw [z₂regs ⟨j, hj'⟩ (by intro e; simp [Fin.ext_iff] at e; omega)
      (by intro e; simp [Fin.ext_iff] at e; omega) (by intro e; simp [Fin.ext_iff] at e; omega)
      (by intro e; simp [Fin.ext_iff] at e; omega)]
    subst hz₁
    wram_simp

end PhaseFinal

/-! ### One resumption -/

section Main

variable (C : MembershipCode O) (B : ObjBuilder i)

set_option maxHeartbeats 8000000 in
/-- **One resumption of the branch loop on the word RAM** (refines `branchResume O`, `O` the
oracle of `C`). With a state `st` of the loop of procedure `i` at `pf` (`branchRankRep O tg kd i`)
and an answer `a` at `pa` (`CoAnsAt`), below the frontier `f`, `radix w` in `beta`, `w / 2` in `half`,
and `tg`, `kd`, `f + alloc C B st a` fitting a word, the program writes the outcome record of
`branchResume O st a` at the address in `res`, within `time C B st a` instructions; the frontier
ends in `[f, f + alloc C B st a]`, memory below `f` and the inputs are unchanged. -/
theorem exec (tg kd : ℕ) {w : ℕ} (hw : 2 ≤ w) (x : Data (40 + bkB C B)) {f : ℕ} {st : BranchSt}
    {a : Ans} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hst : (branchRankRep O tg kd i).At w x.mem (x.regs pf) st f)
    (ha : CoAnsAt w x.mem (x.regs pa) a f) (htg : Fits w tg) (hkd : Fits w kd)
    (hfit : Fits w (f + alloc C B st a)) :
    ∃ y, ExecWithin w (program C B tg kd) x y (time C B st a) ∧
      GYieldAt coRep (branchRankRep O tg kd i) w y.mem (y.regs res) (branchResume O st a)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C B st a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pf = x.regs pf ∧ y.regs pa = x.regs pa ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨p, hp⟩ : ∃ v, x.regs pf = v := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  rw [hp] at hst ⊢
  rw [hPa]
  obtain ⟨hfr, hri, hlen⟩ := hst
  have hfr₀ := hfr
  obtain ⟨hpf, -, -, hreq, hbs, -, hilt, hmu, hch, -⟩ := hfr₀
  have hal : alloc C B st a = allocA C B st + allocFinalOf C (finalList O st a) + 20 := rfl
  have htm : time C B st a = timeA C B st + timeB O st a + timeFinalOf C (finalList O st a) + 80 :=
    rfl
  have hBf := hbs.1
  have hlenB := hbs.2.1
  -- Phase A
  obtain ⟨y₁, hy₁, y₁zero, y₁one, y₁two, y₁q, y₁pbs, y₁ii, y₁pmu, y₁pch, y₁cnt, y₁dg, hΛ, hK,
      hlo₁, hhi₁, hmem₁, y₁pf, y₁pa, y₁beta, y₁half⟩ :=
    phaseA_exec C B hw x hf hp hbeta hhalf hfr hri ha (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hΛ hK hlo₁ hhi₁
  have hch₁ : MatchChainAt w y₁.mem (y₁.regs pch) (minSel (brKey O st.r) st.accRev) F₁ := by
    rw [y₁pch]; exact (hch.mono_mem hmem₁).mono hlo₁
  have hmu₁ : st.accRev ≠ [] → ∃ μ, WordListAt w y₁.mem (y₁.regs pmu) μ F₁ ∧
      (∀ z ∈ st.accRev, μ ≤ brKey O st.r z) ∧ ∃ z ∈ st.accRev, brKey O st.r z = μ := by
    intro hne
    obtain ⟨μ, hμ, hle, hex⟩ := hmu hne
    exact ⟨μ, by rw [y₁pmu]; exact (hμ.mono_mem hmem₁).mono hlo₁, hle, hex⟩
  have hml := length_minSel_le (key := brKey O st.r) st.accRev
  have hfc : Fits w ((minSel (brKey O st.r) st.accRev).length + 1) :=
    hfit.of_le (by rw [hal]; omega)
  -- Phase B
  obtain ⟨y₂, hy₂, hμ₂, hch₂, hcnt₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
    phaseB_exec C B hw y₁ (key := brKey O st.r) (acc := st.accRev) (Λ := ansOf st a) hF₁ y₁zero
      y₁one y₁cnt hch₁ hmu₁ hΛ hK hfc (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at hμ₂ hch₂ hlo₂ hhi₂
  have keep₂ : ∀ j : Fin (40 + bkB C B), j.val < 19 → j.val ≠ 4 → y₂.regs j = y₁.regs j := by
    intro j hj h4
    refine hkeep₂ j (by omega) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · intro e; subst e; simp at hj h4
  have y₂pbs : y₂.regs pbs = x.mem (p + 3) := by rw [keep₂ pbs (by simp) (by simp), y₁pbs]
  have y₂ii : y₂.regs ii = st.i := by rw [keep₂ ii (by simp) (by simp), y₁ii]
  have y₂q : y₂.regs q = x.mem (p + 2) := by rw [keep₂ q (by simp) (by simp), y₁q]
  have y₂zero : y₂.regs zero = 0 := by rw [keep₂ zero (by simp) (by simp), y₁zero]
  have y₂one : y₂.regs one = 1 := by rw [keep₂ one (by simp) (by simp), y₁one]
  have y₂dg : y₂.regs dg = st.r.deg := by rw [keep₂ dg (by simp) (by simp), y₁dg]
  have y₂beta : y₂.regs beta = radix w := by rw [keep₂ beta (by simp) (by simp), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by rw [keep₂ half (by simp) (by simp), y₁half]
  have y₂pf : y₂.regs pf = p := by rw [keep₂ pf (by simp) (by simp), y₁pf]
  have y₂pa : y₂.regs pa = Pa := by rw [keep₂ pa (by simp) (by simp), y₁pa, hPa]
  have y₂low : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [hmem₂ c (by omega), hmem₁ c hc]
  have y₂len : y₂.mem (x.mem (p + 3)) = st.bs.length := by rw [y₂low _ (by omega), hlenB]
  have fi : Fits w (st.i + 1) := hfit.of_le (by rw [hal]; omega)
  have hreq₂ : CoReqAt w y₂.mem (x.mem (p + 2)) st.r F₂ := (hreq.mono_mem y₂low).mono (by omega)
  have hbs₂ : LCosetListAt w y₂.mem (x.mem (p + 3)) st.bs F₂ :=
    (hbs.mono_mem y₂low).mono (by omega)
  unfold program
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  by_cases hnx : st.i + 1 < st.bs.length
  · -- the next branch
    have hbr : branchResume O st a = .call (withD st.r st.bs[st.i + 1])
        ⟨st.r, st.bs, st.i + 1, accOf st a⟩ := by
      rw [branchResume, dite_eq_left hnx]
    rw [hbr]
    wram_exec [y₂pbs, y₂len, y₂ii, y₂one, hnx]
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₂.mem := by subst hz₃; rfl
    obtain ⟨y₃, hy₃, hY₃, hfr₃, hmem₃, hkeep₃⟩ :=
      phaseNext_exec C B tg kd z₃ (st := st) (acc' := accOf st a) (F := F₂) (Qa := x.mem (p + 2))
        (Bsa := x.mem (p + 3))
        (by subst hz₃; wram_simp [hF₂]) (by subst hz₃; wram_simp [y₂zero])
        (by subst hz₃; wram_simp [y₂one]) (by subst hz₃; wram_simp [y₂q])
        (by rw [em₃]; exact hreq₂) (by subst hz₃; wram_simp [y₂pbs]) (by rw [em₃]; exact hbs₂)
        (by subst hz₃; wram_simp [y₂ii]) hnx hri (by rw [List.length_cons, hlen])
        (by rw [em₃]; obtain ⟨μ', h₁, h₂, h₃⟩ := hμ₂; exact ⟨μ', by subst hz₃; wram_simp; exact h₁,
          h₂, h₃⟩)
        (by rw [em₃]; subst hz₃; wram_simp; exact hch₂) (by subst hz₃; wram_simp; exact hcnt₂)
        htg hkd (hfit.of_le (by rw [hal]; omega))
    refine WP.of_execWithin hy₃ ⟨by rw [htm]; unfold timeB tB tNext at *; omega, hY₃,
      by rw [hfr₃]; omega,
      by rw [hfr₃, hal]; omega, fun c hc => by rw [hmem₃ c (by omega), em₃, y₂low c hc], ?_, ?_,
      ?_, ?_⟩
    · rw [hkeep₃ pf (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂pf]
    · rw [hkeep₃ pa (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂pa]
    · rw [hkeep₃ beta (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂beta]
    · rw [hkeep₃ half (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂half]
  · -- the end of the loop
    have hbr : branchResume O st a =
        .done ⟨st.r.deg, merge O (minSel (brKey O st.r) (accOf st a)).reverse⟩ := by
      rw [branchResume, dite_eq_right hnx, branchFinal, minSel_reverse]
    rw [hbr]
    wram_exec [y₂pbs, y₂len, y₂ii, y₂one, hnx]
    refine WP.name fun z₃ hz₃ => ?_
    have em₃ : z₃.mem = y₂.mem := by subst hz₃; rfl
    have e1 : timeFinalOf C (finalList O st a) =
        timeFinalOf C (minSel (brKey O st.r) (accOf st a)).reverse := rfl
    have e2 : allocFinalOf C (finalList O st a) =
        allocFinalOf C (minSel (brKey O st.r) (accOf st a)).reverse := rfl
    obtain ⟨y₃, hy₃, hY₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ :=
      phaseFinal_exec C B hw z₃ (F := F₂) (M := st.r.deg) (l := minSel (brKey O st.r) (accOf st a))
        (S := branchRankRep O tg kd i)
        (by subst hz₃; wram_simp [hF₂]) (by subst hz₃; wram_simp [y₂one])
        (by subst hz₃; wram_simp [y₂beta]) (by subst hz₃; wram_simp [y₂half])
        (by subst hz₃; wram_simp [y₂dg]) (by rw [em₃]; subst hz₃; wram_simp; exact hch₂)
        (by subst hz₃; wram_simp; exact hcnt₂) (hfit.of_le (by rw [hal, e2]; omega))
    refine WP.of_execWithin hy₃ ⟨by rw [htm, e1]; unfold timeB tB at *; omega, hY₃, by omega,
      by rw [hal, e2]; omega, fun c hc => by rw [hmem₃ c (by omega), em₃, y₂low c hc], ?_, ?_, ?_,
      ?_⟩
    · rw [hkeep₃ pf (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂pf]
    · rw [hkeep₃ pa (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂pa]
    · rw [hkeep₃ beta (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂beta]
    · rw [hkeep₃ half (by simp) (by simp) (by simp)]; subst hz₃; wram_simp [y₂half]

end Main

end BranchResumeW

end ShortestVectorLIP.WordRAM.SW19W
