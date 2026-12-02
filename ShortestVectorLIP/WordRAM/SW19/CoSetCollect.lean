import ShortestVectorLIP.WordRAM.SW19.CoSetTrans
import ShortestVectorLIP.WordRAM.SW19.CoSetIter
import ShortestVectorLIP.WordRAM.SW19.CoSetClasses2

/-!
# [SW19, Lemma 15] on the word RAM: the collections of CL_Set, part 1 (M9, W5)

The resumption of the collections `eqMix` (kind `4`) and `ne` (kind `5`) of the coroutine
`setCo O` (`WordRAM/SW19/CoSet.lean`): read the frame, the answer `Λ = a.get N` (`AnsGetW`), a new
cell `[→Λ, →ans]` of the chain of the answers, then either the request of the next bundle or the
final (`WordRAM/SW19/CoSetFinal*.lean`). It proves no numbered statement of [SW19] or of the paper.

## The register file (`40 + bkS C` registers)

The register file of `BranchResumeW C setObjW` (`WordRAM/SW19/CoApiBranch2.lean`), with the same
roles `pf 0` (the state), `pa 1` (the answer), `beta 2`, `half 3`, `frontier 4`, `res 5`, own
registers `6 … 39`, and one shared bank at `40 + j` (`BranchResumeW.abank`) for `AnsGetW`, `SerW`,
`SetEmbW`, `OrdClassesW` and `IterStepW`.

## Main results

* `CoSet.KeyChainAt`: a chain of word lists (keys), most recent first, and its cells;
* `phaseR_exec`: the cells of the frame, `Λ = a.get N`, the new chain cell, the number of bundles and
  the next index;
* `next_exec`: the request `[4, N, →ys[i+1], →Δρ]` of the next bundle, the frame
  `[4, kd, →r, →ys, i + 1, →chain, ·, ·]` and the call record;
* `rev_exec`: the reversal of a chain of pointers into an array (`revLoop`), with `lcosetList_of_rev`
  and `wordListList_of_rev` for the answers and the keys.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

/-! ### Chains of keys -/

section KeyChain

/-- **A chain of word lists** at `q`, most recent first: two-cell nodes `[→κ, →next]`
(`WordListAt`), all below `f`. -/
def KeyChainAt (w : ℕ) (m : ℕ → ℕ) : ℕ → List (List ℕ) → ℕ → Prop
  | _, [], _ => True
  | q, κ :: rest, f => q + 1 < f ∧ WordListAt w m (m q) κ f ∧ KeyChainAt w m (m (q + 1)) rest f

variable {w : ℕ} {m m' : ℕ → ℕ}

/-- **Frame.** A chain of word lists below `f` stays valid when memory below `f` is unchanged. -/
theorem KeyChainAt.mono_mem {q f : ℕ} {l : List (List ℕ)} (h : KeyChainAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : KeyChainAt w m' q l f := by
  induction l generalizing q with
  | nil => trivial
  | cons κ rest ih =>
    obtain ⟨hq, hκ, hr⟩ := h
    refine ⟨hq, ?_, ?_⟩
    · rw [hm q (by omega)]
      exact hκ.mono_mem hm
    · rw [hm (q + 1) hq]
      exact ih hr

/-- Raising the bound keeps a chain of word lists valid. -/
theorem KeyChainAt.mono {q f f' : ℕ} {l : List (List ℕ)} (h : KeyChainAt w m q l f)
    (hf : f ≤ f') : KeyChainAt w m q l f' := by
  induction l generalizing q with
  | nil => trivial
  | cons κ rest ih => exact ⟨by have := h.1; omega, h.2.1.mono hf, ih h.2.2⟩

/-- **The cells of a stored chain of word lists**: the `j`-th cell lies below `f` and points to the
`j`-th word list. -/
theorem KeyChainAt.cell : ∀ {q f : ℕ} {l : List (List ℕ)}, KeyChainAt w m q l f →
    ∀ j (hj : j < l.length), chainCell m q j + 1 < f ∧ WordListAt w m (m (chainCell m q j)) l[j] f
  | _, _, [], _, j, hj => absurd hj (by simp)
  | _, _, _ :: _, h, 0, _ => ⟨h.1, h.2.1⟩
  | _, _, _ :: rest, h, j + 1, hj => by
    rw [chainCell_succ_eq]
    exact KeyChainAt.cell h.2.2 j (by simp at hj; omega)

end KeyChain

namespace CollectResumeW

variable {O : MembershipOracle}

/-- The registers of the bank (those of `BranchResumeW C setObjW`). -/
abbrev bkS (C : MembershipCode O) : ℕ := BranchResumeW.bkB C setObjW

/-! ### Registers -/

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
/-- The request record. -/
abbrev q {M : ℕ} : Fin (40 + M) := ⟨8, by omega⟩
/-- The bundle instances. -/
abbrev pbs {M : ℕ} : Fin (40 + M) := ⟨9, by omega⟩
/-- The index of the bundle answered. -/
abbrev ii {M : ℕ} : Fin (40 + M) := ⟨10, by omega⟩
/-- The chain of the answers so far. -/
abbrev pans {M : ℕ} : Fin (40 + M) := ⟨11, by omega⟩
/-- Frame cell `6`: the cosets `Γ_b` (kind `4`) or the sets `S_b` (kind `5`). -/
abbrev g6 {M : ℕ} : Fin (40 + M) := ⟨12, by omega⟩
/-- Frame cell `7` (kind `4`: the focus `A₁`); the second cell of the class records. -/
abbrev g7 {M : ℕ} : Fin (40 + M) := ⟨13, by omega⟩
/-- The degree `N`. -/
abbrev nn {M : ℕ} : Fin (40 + M) := ⟨14, by omega⟩
/-- Address scratch. -/
abbrev t {M : ℕ} : Fin (40 + M) := ⟨15, by omega⟩
/-- Value scratch. -/
abbrev u {M : ℕ} : Fin (40 + M) := ⟨16, by omega⟩
/-- Address scratch. -/
abbrev s {M : ℕ} : Fin (40 + M) := ⟨17, by omega⟩
/-- The answer read over `Fin N`. -/
abbrev lam {M : ℕ} : Fin (40 + M) := ⟨18, by omega⟩
/-- The new chain of the answers. -/
abbrev nch {M : ℕ} : Fin (40 + M) := ⟨19, by omega⟩
/-- The number of bundles. -/
abbrev len {M : ℕ} : Fin (40 + M) := ⟨20, by omega⟩
/-- The index of the next bundle (the number of answers). -/
abbrev i1 {M : ℕ} : Fin (40 + M) := ⟨21, by omega⟩
/-- The next bundle instance. -/
abbrev c1 {M : ℕ} : Fin (40 + M) := ⟨22, by omega⟩
/-- The request record written. -/
abbrev rq {M : ℕ} : Fin (40 + M) := ⟨23, by omega⟩
/-- The frame written. -/
abbrev fr {M : ℕ} : Fin (40 + M) := ⟨24, by omega⟩
/-- The array of the answers. -/
abbrev hd {M : ℕ} : Fin (40 + M) := ⟨25, by omega⟩
/-- The cursor of a reversal (going down). -/
abbrev dst {M : ℕ} : Fin (40 + M) := ⟨26, by omega⟩
/-- The chain cursor of a reversal. -/
abbrev cur {M : ℕ} : Fin (40 + M) := ⟨27, by omega⟩
/-- The counter of a reversal. -/
abbrev k {M : ℕ} : Fin (40 + M) := ⟨28, by omega⟩
/-- The chain of the keys. -/
abbrev kch {M : ℕ} : Fin (40 + M) := ⟨29, by omega⟩
/-- A key (or the relabeled object). -/
abbrev kap {M : ℕ} : Fin (40 + M) := ⟨30, by omega⟩
/-- The array of the keys. -/
abbrev hk {M : ℕ} : Fin (40 + M) := ⟨31, by omega⟩
/-- The entries. -/
abbrev pe {M : ℕ} : Fin (40 + M) := ⟨32, by omega⟩
/-- The classes. -/
abbrev pcl {M : ℕ} : Fin (40 + M) := ⟨33, by omega⟩
/-- The number of classes. -/
abbrev nc {M : ℕ} : Fin (40 + M) := ⟨34, by omega⟩
/-- The array of the class instances. -/
abbrev pin {M : ℕ} : Fin (40 + M) := ⟨35, by omega⟩
/-- The third cell of the class records (kind `4`: the parameter `C`). -/
abbrev pC {M : ℕ} : Fin (40 + M) := ⟨36, by omega⟩
/-- The allowed coset `Δρ` of the request. -/
abbrev pD {M : ℕ} : Fin (40 + M) := ⟨37, by omega⟩
/-- A loop index. -/
abbrev kk {M : ℕ} : Fin (40 + M) := ⟨38, by omega⟩
/-- A record (or the universe). -/
abbrev rr {M : ℕ} : Fin (40 + M) := ⟨39, by omega⟩

/-! ### The bank -/

section Banks

variable (C : MembershipCode O)

theorem le_emb : 60 ≤ bkS C := by
  unfold bkS BranchResumeW.bkB; omega
theorem le_ord : 80 ≤ bkS C := by
  unfold bkS BranchResumeW.bkB; have : setObjW.rk = 68 := rfl; omega
theorem le_step : 16 ≤ bkS C := by
  unfold bkS BranchResumeW.bkB; omega

/-- `SetEmbW` in the shared bank. -/
abbrev ebank : Fin 60 → Fin (40 + bkS C) := BranchResumeW.abank C setObjW (le_emb C)
/-- `OrdClassesW` in the shared bank. -/
abbrev obank : Fin 80 → Fin (40 + bkS C) := BranchResumeW.abank C setObjW (le_ord C)
/-- `IterStepW` in the shared bank. -/
abbrev ibank : Fin 16 → Fin (40 + bkS C) := BranchResumeW.abank C setObjW (le_step C)

theorem ebank_injective : (ebank C).Injective := BranchResumeW.abank_injective C setObjW _
theorem obank_injective : (obank C).Injective := BranchResumeW.abank_injective C setObjW _
theorem ibank_injective : (ibank C).Injective := BranchResumeW.abank_injective C setObjW _

theorem bank_ne {kk' : ℕ} (hk : kk' ≤ bkS C) (j : Fin kk') (r : Fin (40 + bkS C))
    (hr : r.val < 40) : BranchResumeW.abank C setObjW hk j ≠ r :=
  BranchResumeW.abank_ne C setObjW hk j r hr

end Banks

section Roles

variable {C : MembershipCode O}

/-- `AnsGetW.pa` in the bank. -/
abbrev gPa : Fin (40 + bkS C) := BranchResumeW.gbank C setObjW AnsGetW.pa
/-- `AnsGetW.nd` in the bank. -/
abbrev gNd : Fin (40 + bkS C) := BranchResumeW.gbank C setObjW AnsGetW.nd
/-- `AnsGetW.frontier` in the bank. -/
abbrev gFr : Fin (40 + bkS C) := BranchResumeW.gbank C setObjW AnsGetW.frontier
/-- `AnsGetW.res` in the bank. -/
abbrev gRes : Fin (40 + bkS C) := BranchResumeW.gbank C setObjW AnsGetW.res
/-- `SetEmbW.px` in the bank. -/
abbrev ePx : Fin (40 + bkS C) := ebank C SetEmbW.px
/-- `SetEmbW.pp` in the bank. -/
abbrev ePp : Fin (40 + bkS C) := ebank C SetEmbW.pp
/-- `SetEmbW.frontier` in the bank. -/
abbrev eFr : Fin (40 + bkS C) := ebank C SetEmbW.frontier
/-- `SetEmbW.res` in the bank. -/
abbrev eRes : Fin (40 + bkS C) := ebank C SetEmbW.res
/-- `SerW`'s pointer in the bank. -/
abbrev sPtr : Fin (40 + bkS C) := BranchResumeW.sbank C setObjW GMachineDriver.ptr
/-- `SerW`'s frontier in the bank. -/
abbrev sFr : Fin (40 + bkS C) := BranchResumeW.sbank C setObjW GMachineDriver.frontier
/-- `SerW`'s `radix w` in the bank. -/
abbrev sBeta : Fin (40 + bkS C) :=
  BranchResumeW.sbank C setObjW (GMachineDriver.bank SerTrans.beta)
/-- `SerW`'s `w / 2` in the bank. -/
abbrev sHalf : Fin (40 + bkS C) :=
  BranchResumeW.sbank C setObjW (GMachineDriver.bank SerTrans.half)
/-- `OrdClassesW.pe` in the bank. -/
abbrev oPe : Fin (40 + bkS C) := obank C OrdClassesW.pe
/-- `OrdClassesW.pk` in the bank. -/
abbrev oPk : Fin (40 + bkS C) := obank C OrdClassesW.pk
/-- `OrdClassesW.frontier` in the bank. -/
abbrev oFr : Fin (40 + bkS C) := obank C OrdClassesW.frontier
/-- `OrdClassesW.res` in the bank. -/
abbrev oRes : Fin (40 + bkS C) := obank C OrdClassesW.res
/-- `IterStepW.nn` in the bank. -/
abbrev iN : Fin (40 + bkS C) := ibank C IterStepW.nn
/-- `IterStepW.pxs` in the bank. -/
abbrev iXs : Fin (40 + bkS C) := ibank C IterStepW.pxs
/-- `IterStepW.idx` in the bank. -/
abbrev iIdx : Fin (40 + bkS C) := ibank C IterStepW.idx
/-- `IterStepW.pD` in the bank. -/
abbrev iD : Fin (40 + bkS C) := ibank C IterStepW.pD
/-- `IterStepW.frontier` in the bank. -/
abbrev iFr : Fin (40 + bkS C) := ibank C IterStepW.frontier
/-- `IterStepW.res` in the bank. -/
abbrev iRes : Fin (40 + bkS C) := ibank C IterStepW.res

end Roles

section RoleFacts

variable (C : MembershipCode O)

/-- The input registers of the routines in the bank are distinct. -/
theorem roles :
    (gPa (C := C)) ≠ gNd ∧ (gPa (C := C)) ≠ gFr ∧ (gNd (C := C)) ≠ gFr ∧
    (ePx (C := C)) ≠ ePp ∧ (ePx (C := C)) ≠ eFr ∧ (ePp (C := C)) ≠ eFr ∧
    (sPtr (C := C)) ≠ sFr ∧ (sPtr (C := C)) ≠ sBeta ∧ (sPtr (C := C)) ≠ sHalf ∧
    (sFr (C := C)) ≠ sBeta ∧ (sFr (C := C)) ≠ sHalf ∧ (sBeta (C := C)) ≠ sHalf ∧
    (oPe (C := C)) ≠ oPk ∧ (oPe (C := C)) ≠ oFr ∧ (oPk (C := C)) ≠ oFr ∧
    (iN (C := C)) ≠ iXs ∧ (iN (C := C)) ≠ iIdx ∧ (iN (C := C)) ≠ iD ∧ (iN (C := C)) ≠ iFr ∧
    (iXs (C := C)) ≠ iIdx ∧ (iXs (C := C)) ≠ iD ∧ (iXs (C := C)) ≠ iFr ∧
    (iIdx (C := C)) ≠ iD ∧ (iIdx (C := C)) ≠ iFr ∧ (iD (C := C)) ≠ iFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [BranchResumeW.abank] at this

end RoleFacts

/-! ### Programs -/

section Program

variable (C : MembershipCode O)

/-- `AnsGetW` in the bank. -/
abbrev getCode : Code .standard (40 + bkS C) := BranchResumeW.getCode C setObjW
/-- `SerW` in the bank. -/
abbrev serCode : Code .standard (40 + bkS C) := BranchResumeW.serCode C setObjW
/-- `SetEmbW` in the bank. -/
def embCode : Code .standard (40 + bkS C) := SetEmbW.program.rename (ebank C)
/-- `OrdClassesW` in the bank. -/
def ordCode : Code .standard (40 + bkS C) := OrdClassesW.program.rename (obank C)
/-- `IterStepW rk kd` in the bank. -/
def stepCode (rk kd : ℕ) : Code .standard (40 + bkS C) :=
  (IterStepW.program rk kd).rename (ibank C)

/-- **Reading the frame and the answer**: the cells of the frame, `N` from the request record,
`Λ = a.get N`, the new chain cell `[→Λ, →ans]`, the number of bundles and the next index. -/
def phaseR : Code .standard (40 + bkS C) := ram[
  zero ← #0; one ← #1;
  t ← pf + one; t ← t + one; q ← *t; t ← t + one; pbs ← *t; t ← t + one; ii ← *t;
  t ← t + one; pans ← *t; t ← t + one; g6 ← *t; t ← t + one; g7 ← *t;
  t ← q + one; nn ← *t;
  gPa ← pa; gNd ← nn; gFr ← frontier; ⟪getCode C⟫; lam ← gRes; frontier ← gFr;
  nch ← frontier; *nch ← lam; t ← nch + one; *t ← pans; frontier ← t + one;
  len ← *pbs; i1 ← ii + one ]

/-- **The next bundle**: its request `[4, N, →ys[i+1], →Δρ]`, the frame
`[4, kd, →r, →ys, i + 1, →chain, g6, g7]`, the call record. -/
def nextCode (kd : ℕ) : Code .standard (40 + bkS C) := ram[
  t ← pbs + one; t ← t + i1; c1 ← *t;
  rq ← frontier; u ← #4; *rq ← u;
  t ← rq + one; *t ← nn;
  t ← t + one; *t ← c1;
  t ← t + one; s ← q + one; s ← s + one; s ← s + one; u ← *s; *t ← u;
  fr ← t + one; u ← #4; *fr ← u;
  t ← fr + one; u ← #kd; *t ← u;
  t ← t + one; *t ← q;
  t ← t + one; *t ← pbs;
  t ← t + one; *t ← i1;
  t ← t + one; *t ← nch;
  t ← t + one; *t ← g6;
  t ← t + one; *t ← g7;
  res ← t + one; *res ← zero;
  t ← res + one; *t ← rq;
  t ← t + one; *t ← fr;
  frontier ← t + one ]

/-- One cell of a reversal: the pointer of the chain cell at `cur`, written at `dst` (going down). -/
def revBody : Code .standard (40 + bkS C) := ram[
  t ← *cur; *dst ← t; dst ← dst - one; t ← cur + one; cur ← *t; k ← k + one ]

/-- **A reversal**: the first `i1` cells of the chain at `cur`, written from `dst` down. -/
def revLoop : Code .standard (40 + bkS C) := .loop (.lt k i1) (revBody C)

end Program

/-! ### Reading the frame and the answer -/

section PhaseR

variable (C : MembershipCode O)

/-- The instruction bound of `phaseR`, for the degree `N`. -/
def tR (N : ℕ) : ℕ := AnsGetW.time N + 40

set_option maxHeartbeats 4000000 in
/-- **Reading the frame and the answer.** From a frame at `pf` (cells `2 … 7`, the request record
at cell `2` with `N` in its cell `1`, the chain of the answers so far at cell `5`) and the answer `a`
at `pa`, below the frontier `f`: the registers hold the cells of the frame, `N`, the number of
bundles (the length cell of the array at cell `3`) and the next index; `nch` points to the chain of
`a.get N :: acc` (two cells after the node of `a.get N`). -/
theorem phaseR_exec {w : ℕ} (x : Data (40 + bkS C)) {f p Q N i Len : ℕ}
    {acc : List (LCoset N)} {a : Ans}
    (hf : x.regs frontier = f) (hp : x.regs pf = p) (hpf : p + 6 < f) (hQ : x.mem (p + 2) = Q)
    (hQf : Q + 1 < f) (hN : x.mem (Q + 1) = N) (hi : x.mem (p + 4) = i) (hif : i + 1 ≤ f)
    (hlen : x.mem (x.mem (p + 3)) = Len)
    (hch : MatchChainAt w x.mem (x.mem (p + 5)) acc f) (ha : CoAnsAt w x.mem (x.regs pa) a f)
    (hYf : x.mem (p + 3) < f) (hfit : Fits w (f + AnsGetW.alloc N + 2)) :
    ∃ y, ExecWithin w (phaseR C) x y (tR N) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs q = Q ∧ y.regs pbs = x.mem (p + 3) ∧
      y.regs ii = i ∧ y.regs g6 = x.mem (p + 6) ∧ y.regs g7 = x.mem (p + 7) ∧ y.regs nn = N ∧
      y.regs len = Len ∧ y.regs i1 = i + 1 ∧
      MatchChainAt w y.mem (y.regs nch) (a.get N :: acc) (y.regs frontier) ∧
      f ≤ y.regs nch ∧ y.regs frontier = y.regs nch + 2 ∧
      y.regs nch ≤ f + AnsGetW.alloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (40 + bkS C), j.val < 6 → j ≠ frontier → y.regs j = x.regs j := by
  have hGA : AnsGetW.alloc N = N + 5 := rfl
  obtain ⟨dg1, dg2, dg3, -⟩ := roles C
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨Ya, hYa⟩ : ∃ v, x.mem (p + 3) = v := ⟨_, rfl⟩
  obtain ⟨Pn, hPn⟩ : ∃ v, x.mem (p + 5) = v := ⟨_, rfl⟩
  rw [hPa] at ha
  rw [hYa] at hlen hYf ⊢
  rw [hPn] at hch
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fP : Fits w (p + 7) := hfit.of_le (by omega)
  have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
  unfold phaseR
  wram_exec [hp, hQ, hYa, hi, hPn, hN, hPa, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (BranchResumeW.gbank C setObjW)) (M := N) (f := f) (a := a)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp)
      (by show z₁.regs gNd = N; subst hz₁; wram_simp)
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (hfit.of_le (by omega)))
    renamed (BranchResumeW.gbank_injective C setObjW) with u₁ ⟨⟨hΛ₁, hlo₁, hhi₁, hmem₁, -, -⟩,
      hframe₁⟩
  have k₁ : ∀ j : Fin (40 + bkS C), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => BranchResumeW.gbank_ne C setObjW l j hj
  have hΛ₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get N) (u₁.regs gFr) := hΛ₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc N := hhi₁
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hΛ₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hz₁; wram_simp
  have u₁pans : u₁.regs pans = Pn := by rw [k₁ pans (by simp)]; subst hz₁; wram_simp
  have u₁pbs : u₁.regs pbs = Ya := by rw [k₁ pbs (by simp)]; subst hz₁; wram_simp
  have u₁ii : u₁.regs ii = i := by rw [k₁ ii (by simp)]; subst hz₁; wram_simp
  have u₁Ya : u₁.mem Ya = Len := by rw [u₁low Ya hYf, hlen]
  have fF : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  wram_exec [hL, hF₁, u₁one, u₁pans, u₁pbs, u₁ii, u₁Ya]
  refine ⟨by unfold tR; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp, by wram_simp; omega, fun c hc => ?_, fun j hj h₁ => ?_⟩
  · wram_simp; rw [k₁ zero (by simp)]; subst hz₁; wram_simp
  · wram_simp; exact u₁one
  · wram_simp; rw [k₁ q (by simp)]; subst hz₁; wram_simp
  · wram_simp; exact u₁pbs
  · wram_simp; exact u₁ii
  · wram_simp; rw [k₁ g6 (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ g7 (by simp)]; subst hz₁; wram_simp
  · wram_simp; rw [k₁ nn (by simp)]; subst hz₁; wram_simp
  · wram_simp
  · wram_simp
  · refine ⟨by wram_simp; omega, ?_, ?_⟩
    · wram_simp
      exact (hΛ₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (hch.mono_mem fun c hc => by sw19co_upd; rw [u₁low c (by omega)]).mono (by omega)
  · wram_simp; rw [u₁low c hc]
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

end PhaseR

/-! ### The next bundle -/

section Next

variable (C : MembershipCode O)

/-- The instruction bound of the next bundle. -/
def tNext : ℕ := 60

set_option maxHeartbeats 4000000 in
/-- **The next bundle on the word RAM.** With the request `r = .set N x D` at `q`, the bundle
instances `ys` at `pbs`, `i + 1 < |ys|` in `i1`, `N` in `nn`, below the frontier `F`: the request
`[4, N, →ys[i+1], →Δρ]`, the frame `[4, kd, →r, →ys, i + 1, nch, g6, g7]` (a state `st` by `hst`)
and the call record, in `15` cells. -/
theorem next_exec (kd : ℕ) (hkd : kd ≤ 5) {w : ℕ} (z : Data (40 + bkS C)) {F Qa Ysa N : ℕ}
    {x : SetInst N} {D : LCoset N} {ys : List (SetInst N)} {i : ℕ} {st : SetCoSt}
    (hF : z.regs frontier = F) (hzero : z.regs zero = 0) (hone : z.regs one = 1)
    (hq : z.regs q = Qa) (hreq : CoReqAt w z.mem Qa (.set N x D) F)
    (hpbs : z.regs pbs = Ysa) (hys : SetInstListAt w z.mem Ysa ys F)
    (hi1 : z.regs i1 = i + 1) (hlt : i + 1 < ys.length) (hnn : z.regs nn = N)
    (hst : ∀ {m : ℕ → ℕ} {p f : ℕ}, F ≤ p → p + 7 < f → (∀ c < F, m c = z.mem c) → m p = 4 →
      m (p + 1) = kd → m (p + 2) = Qa → m (p + 3) = Ysa → m (p + 4) = i + 1 →
      m (p + 5) = z.regs nch → m (p + 6) = z.regs g6 → m (p + 7) = z.regs g7 →
      SetStateAt O w m p st f)
    (hfit : Fits w (F + 15)) :
    ∃ y, ExecWithin w (nextCode C kd) z y tNext ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (.call (.set N ys[i + 1] D) st)
        (y.regs frontier) ∧
      y.regs frontier = F + 15 ∧ (∀ c < F, y.mem c = z.mem c) ∧
      ∀ j : Fin (40 + bkS C), j.val < 6 → j ≠ frontier → j ≠ res → y.regs j = z.regs j := by
  obtain ⟨Nc, hNc⟩ : ∃ v, z.regs nch = v := ⟨_, rfl⟩
  obtain ⟨G6, hG6⟩ : ∃ v, z.regs g6 = v := ⟨_, rfl⟩
  obtain ⟨G7, hG7⟩ : ∃ v, z.regs g7 = v := ⟨_, rfl⟩
  rw [hNc, hG6, hG7] at hst
  have hQf := hreq.lt
  have hYf := hys.1
  have hD : LCosetAt w z.mem (z.mem (Qa + 3)) D F := hreq.coset
  obtain ⟨D1, hD1⟩ : ∃ v, z.mem (Qa + 1 + 1 + 1) = v := ⟨_, rfl⟩
  rw [show Qa + 3 = Qa + 1 + 1 + 1 by omega, hD1] at hD
  have hc1 : SetInstAt w z.mem (z.mem (Ysa + 1 + (i + 1))) ys[i + 1] F := hys.2.2 (i + 1) hlt
  obtain ⟨C1, hC1⟩ : ∃ v, z.mem (Ysa + 1 + (i + 1)) = v := ⟨_, rfl⟩
  rw [hC1] at hc1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f4 : Fits w 4 := hfit.of_le (by omega)
  have fk : Fits w kd := hfit.of_le (by omega)
  have fB : Fits w (Ysa + 1 + (i + 1)) := hfit.of_le (by omega)
  have fQ : Fits w (Qa + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold nextCode
  wram_exec [hpbs, hi1, hC1, hq, hF, hzero, hone, hNc, hG6, hG7, hnn, hD1]
  refine ⟨?_, by wram_simp, fun c hc => by wram_simp, fun j hj h₁ h₂ => ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · show CoReqAt w _ _ (.set N ys[i + 1] D) _
      refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
      · show SetInstAt w _ _ ys[i + 1] _
        wram_simp
        exact (hc1.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · show LCosetAt w _ _ D _
        wram_simp
        exact (hD.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · exact hst (by wram_simp; omega) (by wram_simp; omega) (fun c hc => by wram_simp)
        (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
        (by wram_simp) (by wram_simp)
  · rcases j with ⟨j, hj'⟩
    simp only at hj
    interval_cases j <;> first | (wram_simp; done) | (exfalso; exact h₁ rfl) | (exfalso; exact h₂ rfl)

end Next

/-! ### Reversals -/

section Rev

variable (C : MembershipCode O)

/-- The invariant of a reversal after `j` cells: the array at `F` (`Nc` entries) gets the pointer
of the `j'`-th cell of the chain at `Ch` (in the memory `m₀` at the start) at `F + Nc - j'`, for
`j' < j`. -/
def RInv (x₀ : Data (40 + bkS C)) (F Ch Nc : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data (40 + bkS C)) :
    Prop :=
  y.regs dst = F + Nc - j ∧ y.regs cur = chainCell m₀ Ch j ∧
    (∀ j' < j, y.mem (F + Nc - j') = m₀ (chainCell m₀ Ch j')) ∧
    (∀ c, (c ≤ F + Nc - j ∨ F + Nc < c) → y.mem c = m₀ c) ∧
    ∀ r : Fin (40 + bkS C), r ≠ t → r ≠ dst → r ≠ cur → r ≠ k → y.regs r = x₀.regs r

/-- One cell of a reversal. -/
theorem rev_step {w : ℕ} {x₀ : Data (40 + bkS C)} {F Ch Nc : ℕ} {m₀ : ℕ → ℕ}
    (hcells : ∀ j < Nc, chainCell m₀ Ch j + 1 < F) (hone : x₀.regs one = 1)
    (hfit : Fits w (F + Nc + 1)) (y : Data (40 + bkS C))
    (hy : RInv C x₀ F Ch Nc m₀ (y.regs k) y) (hlt : y.regs k < Nc) :
    ∃ z, ExecWithin w (revBody C) y z 6 ∧ RInv C x₀ F Ch Nc m₀ (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ydst, ycur, ywr, yfr, yregs⟩ := hy
  have hcell := hcells j hlt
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

/-- **A reversal on the word RAM.** With `dst = F + Nc`, `cur = Ch`, `k = 0`, `i1 = Nc` and the
first `Nc` cells of the chain at `Ch` below `F`: the pointer of cell `j'` lands at `F + Nc - j'`;
memory at and below `F` and above `F + Nc` and the registers other than `t`, `dst`, `cur`, `k` are
unchanged. -/
theorem rev_exec {w : ℕ} (z : Data (40 + bkS C)) {F Ch Nc : ℕ}
    (hcells : ∀ j < Nc, chainCell z.mem Ch j + 1 < F) (hone : z.regs one = 1)
    (hdst : z.regs dst = F + Nc) (hcur : z.regs cur = Ch) (hk : z.regs k = 0)
    (hi1 : z.regs i1 = Nc) (hfit : Fits w (F + Nc + 1)) :
    ∃ y, ExecWithin w (revLoop C) z y (Nc * 8 + 2) ∧
      (∀ j' < Nc, y.mem (F + Nc - j') = z.mem (chainCell z.mem Ch j')) ∧
      (∀ c, (c ≤ F ∨ F + Nc < c) → y.mem c = z.mem c) ∧
      ∀ r : Fin (40 + bkS C), r ≠ t → r ≠ dst → r ≠ cur → r ≠ k → y.regs r = z.regs r := by
  have hI₀ : RInv C z F Ch Nc z.mem (z.regs k) z := by
    rw [hk]
    refine ⟨by rw [hdst]; omega, by rw [hcur]; rfl,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun c _ => rfl, fun r _ _ _ _ => rfl⟩
  obtain ⟨y, hy, ⟨-, -, ywr, yfr, yregs⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := i1) (body := revBody C) (N := Nc) (T := 6)
      (RInv C z F Ch Nc z.mem)
      (fun y hy => by rw [hy.2.2.2.2 i1 (by simp) (by simp) (by simp) (by simp), hi1])
      (rev_step C hcells hone hfit) (by omega) hI₀
  rw [hk, Nat.sub_zero] at hy
  exact ⟨y, hy.mono (by omega), ywr, fun c hc => yfr c (by omega), yregs⟩

variable {C}

/-- **The reversed chain of answers is an array**: after a reversal of the chain of `l` (`|l| = Nc`)
into the cells above `F`, with `Nc` at `F`, the array at `F` is `l.reverse`. -/
theorem lcosetList_of_rev {w M F Ch Nc : ℕ} {m₀ m : ℕ → ℕ} {l : List (LCoset M)}
    (hch : MatchChainAt w m₀ Ch l F) (hNc : l.length = Nc)
    (hwr : ∀ j' < Nc, m (F + Nc - j') = m₀ (chainCell m₀ Ch j'))
    (hfr : ∀ c, (c < F ∨ F + Nc < c) → m c = m₀ c) (hF : m F = Nc) :
    LCosetListAt w m F l.reverse (F + Nc + 1) := by
  refine ⟨by rw [List.length_reverse]; omega, by rw [hF, List.length_reverse, hNc],
    fun idx hidx => ?_⟩
  rw [List.length_reverse] at hidx
  have hj' : Nc - 1 - idx < Nc := by omega
  have e : F + 1 + idx = F + Nc - (Nc - 1 - idx) := by omega
  rw [e, hwr (Nc - 1 - idx) hj']
  have hcell := MatchChainAt.cell hch (Nc - 1 - idx) (by omega)
  rw [List.getElem_reverse]
  have e2 : l.length - 1 - idx = Nc - 1 - idx := by omega
  simp only [e2]
  exact (hcell.2.mono_mem fun c hc => hfr c (Or.inl hc)).mono (by omega)

/-- **The reversed chain of keys is an array of word lists.** -/
theorem wordListList_of_rev {w F Ch Nc : ℕ} {m₀ m : ℕ → ℕ} {l : List (List ℕ)}
    (hch : KeyChainAt w m₀ Ch l F) (hNc : l.length = Nc)
    (hwr : ∀ j' < Nc, m (F + Nc - j') = m₀ (chainCell m₀ Ch j'))
    (hfr : ∀ c, (c < F ∨ F + Nc < c) → m c = m₀ c) (hF : m F = Nc) :
    WordListListAt w m F l.reverse (F + Nc + 1) := by
  refine ⟨by rw [List.length_reverse]; omega, by rw [hF, List.length_reverse, hNc],
    fun idx hidx => ?_⟩
  rw [List.length_reverse] at hidx
  have hj' : Nc - 1 - idx < Nc := by omega
  have e : F + 1 + idx = F + Nc - (Nc - 1 - idx) := by omega
  rw [e, hwr (Nc - 1 - idx) hj']
  have hcell := KeyChainAt.cell hch (Nc - 1 - idx) (by omega)
  rw [List.getElem_reverse]
  have e2 : l.length - 1 - idx = Nc - 1 - idx := by omega
  simp only [e2]
  exact (hcell.2.mono_mem fun c hc => hfr c (Or.inl hc)).mono (by omega)

end Rev

end CollectResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
