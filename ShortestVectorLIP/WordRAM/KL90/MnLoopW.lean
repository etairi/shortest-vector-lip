import ShortestVectorLIP.WordRAM.KL90.MnActW
import ShortestVectorLIP.WordRAM.KL90.SsubW
import ShortestVectorLIP.WordRAM.KL90.PreimageW

/-!
# [KL90] stage W5 on the word RAM: a maximal normal subgroup (Luk87 §6)

Word-RAM (Level W) refinement of `maxNormal O p S M = mnRec O p (n² + 1) (S, M)`
(`Algorithm/KL90/ChiefMax.lean`; E. M. Luks, *Computing the composition factors of a permutation
group in polynomial time*, Combinatorica 7 (1987), §6): while the guard holds and the simplicity
test `p` returns a proper normal subgroup `N` of the image of the coset action, replace `M` by the
pruned preimage `mnNext O S M N`; the output is `M` when the guard fails, the kernel of the coset
action when `p` reports simplicity, and `[]` if the fuel runs out. No result of the paper is
proved here.

## Level F

* `mnP`, `mnG`, `mnOut`, **`mnRec_eq_stopIter`**: the loop as a stop-flag loop (`stopLoop_eq`);
* `length_stopIter_mn_le`: every value of `M` has at most `max |M| n²` generators.

## The program `MnLoopW.program C A P` (`32 + KB C A P` registers: `pS 0, pM 1, nn 2, beta 3,
half 4, frontier 5, res 6, …`; one bank at `32` shared by `A.code`, `P.code`, `KernelGensW`,
`PreimageGensW` and `PruneW`)

`n² + 1` iterations with a stop flag on the current list `cur`: the coset action `A.code`
(`MnActCodeW`); flag `0` stops with output `cur`; otherwise `P.code` on the images (degree `dg`);
tag `0` stops with output `kernelGens O S images` (`KernelGensW`); tag `1` gives `N`, and
`PreimageGensW` and `PruneW` give the next `cur`. At the end, the output if stopped, else the empty
list: **`maxNormal O p S M`** (`exec`, `CitedRun` shape). The bound `time C A P n s a` is the
monotone envelope of `(n² + 1)` iterations of `iterB`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section MnLevelF

variable (O : MembershipOracle) (p : PNSFn) {n : ℕ}

/-- The stop test of the loop: the guard fails or `p` reports simplicity. -/
def mnP (S M : List (Equiv.Perm (Fin n))) : Bool :=
  !repGuard O S M || (p _ (mnImgs O S M)).isNone

/-- One step of the loop: the next request `mnNext` when `p` returns `N`. -/
def mnG (S M : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  match p _ (mnImgs O S M) with
  | none => M
  | some N => mnNext O S M N

/-- The output at the stop: the kernel under the guard, `M` otherwise. -/
def mnOut (S M : List (Equiv.Perm (Fin n))) : List (Equiv.Perm (Fin n)) :=
  if repGuard O S M then kernelGens O S (mnImgs O S M) else M

/-- **The loop of Luk87 §6 with fuel `k`** is the output at the stop after `k` iterations with a
stop flag, and `[]` if it has not stopped. -/
theorem mnRec_eq_stopIter (S : List (Equiv.Perm (Fin n))) (k : ℕ) (M : List (Equiv.Perm (Fin n))) :
    mnRec O p k (S, M) =
      if (stopIter (mnP O p S) (mnG O p S) M k).1 then
        mnOut O S (stopIter (mnP O p S) (mnG O p S) M k).2
      else [] :=
  stopLoop_eq (mnP O p S) (mnG O p S) (mnOut O S) (fun k M => mnRec O p k (S, M)) (fun k M => by
    show mnRec O p (k + 1) (S, M) = _
    rw [mnRec_succ]
    by_cases hg : repGuard O S M = true
    · have h1 : mnOut O S M = kernelGens O S (mnImgs O S M) := by
        unfold mnOut; rw [ite_eq_left hg]
      rw [ite_eq_left hg]
      cases hpT : p _ (mnImgs O S M) with
      | none =>
        have hp1 : mnP O p S M = true := by unfold mnP; rw [hpT, hg]; rfl
        rw [mnBranch_of_none hpT, ite_eq_left hp1, h1]
      | some N =>
        have hp1 : mnP O p S M = false := by unfold mnP; rw [hpT, hg]; rfl
        have hg1 : mnG O p S M = mnNext O S M N := by unfold mnG; rw [hpT]
        rw [mnBranch_of_some hpT, ite_eq_right (by rw [hp1]; decide), hg1]
    · have hgf : repGuard O S M = false := by simpa using hg
      have hp1 : mnP O p S M = true := by unfold mnP; rw [hgf]; rfl
      rw [ite_eq_right hg, ite_eq_left hp1]
      unfold mnOut
      rw [ite_eq_right hg]) M k

/-- Every value of the loop has at most `max |M| n²` generators. -/
theorem length_stopIter_mn_le (S M : List (Equiv.Perm (Fin n))) (j : ℕ) :
    (stopIter (mnP O p S) (mnG O p S) M j).2.length ≤ max M.length (n * n) :=
  stopIter_induction (mnP O p S) (mnG O p S) M (fun L => L.length ≤ max M.length (n * n))
    (le_max_left _ _) (fun L h => by
      unfold mnG
      cases p _ (mnImgs O S L) with
      | none => exact h
      | some N => exact (length_mnNext_le O S L N).trans (le_max_right _ _)) j

/-- The images have one entry per generator. -/
theorem length_mnImgs (S M : List (Equiv.Perm (Fin n))) : (mnImgs O S M).length = S.length := by
  simp [mnImgs]

end MnLevelF

/-! ### The program -/

namespace MnLoopW

variable {O : MembershipOracle} {p : PNSFn}

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) (A : MnActCodeW O) (P : PnsFnCodeW p) : ℕ :=
  max (max A.r P.r) (max (16 + KernelGensW.bk C) (max (16 + PreimageGensW.bk C) (C.r + 16)))

section Banks

variable {C : MembershipCode O} {A : MnActCodeW O} {P : PnsFnCodeW p}

theorem le_KB_a : A.r ≤ KB C A P := le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_KB_p : P.r ≤ KB C A P := le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_KB_k : 16 + KernelGensW.bk C ≤ KB C A P := le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_KB_e : 16 + PreimageGensW.bk C ≤ KB C A P :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
theorem le_KB_q : C.r + 16 ≤ KB C A P :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

end Banks

variable (C : MembershipCode O) (A : MnActCodeW O) (P : PnsFnCodeW p)

/-- The bank of the coset action. -/
def ab (j : Fin A.r) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_a (C := C) (A := A) (P := P); omega⟩
/-- The bank of the simplicity test. -/
def pb (j : Fin P.r) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_p (C := C) (A := A) (P := P); omega⟩
/-- The bank of `KernelGensW`. -/
def kb (j : Fin (16 + KernelGensW.bk C)) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_k (C := C) (A := A) (P := P); omega⟩
/-- The bank of `PreimageGensW`. -/
def eb (j : Fin (16 + PreimageGensW.bk C)) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_e (C := C) (A := A) (P := P); omega⟩
/-- The bank of `PruneW`. -/
def qb (j : Fin (C.r + 16)) : Fin (32 + KB C A P) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_q (C := C) (A := A) (P := P); omega⟩

theorem ab_injective : (ab C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)
theorem pb_injective : (pb C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pb] at this; exact Fin.ext (by omega)
theorem kb_injective : (kb C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [kb] at this; exact Fin.ext (by omega)
theorem eb_injective : (eb C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [eb] at this; exact Fin.ext (by omega)
theorem qb_injective : (qb C A P).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [qb] at this; exact Fin.ext (by omega)
theorem ab_ne (j : Fin A.r) (i : Fin (32 + KB C A P)) (hi : i.val < 32) : ab C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ab] at this; omega
theorem pb_ne (j : Fin P.r) (i : Fin (32 + KB C A P)) (hi : i.val < 32) : pb C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [pb] at this; omega
theorem kb_ne (j : Fin (16 + KernelGensW.bk C)) (i : Fin (32 + KB C A P)) (hi : i.val < 32) :
    kb C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [kb] at this; omega
theorem eb_ne (j : Fin (16 + PreimageGensW.bk C)) (i : Fin (32 + KB C A P)) (hi : i.val < 32) :
    eb C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [eb] at this; omega
theorem qb_ne (j : Fin (C.r + 16)) (i : Fin (32 + KB C A P)) (hi : i.val < 32) :
    qb C A P j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [qb] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `S` (kept). -/
abbrev pS : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the generators `M` (kept). -/
abbrev pM : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (32 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the address of `maxNormal O p S M`. -/
abbrev res : Fin (32 + M) := ⟨6, by omega⟩
/-- The current list. -/
abbrev cur : Fin (32 + M) := ⟨7, by omega⟩
/-- The stop flag. -/
abbrev stop : Fin (32 + M) := ⟨8, by omega⟩
/-- The iteration index. -/
abbrev ii : Fin (32 + M) := ⟨9, by omega⟩
/-- The number `n² + 1` of iterations. -/
abbrev kmax : Fin (32 + M) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨11, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨12, by omega⟩
/-- The output at the stop. -/
abbrev out : Fin (32 + M) := ⟨13, by omega⟩
/-- The flag of the guard. -/
abbrev fl : Fin (32 + M) := ⟨14, by omega⟩
/-- The degree of the coset action. -/
abbrev dgr : Fin (32 + M) := ⟨15, by omega⟩
/-- The images. -/
abbrev pI : Fin (32 + M) := ⟨16, by omega⟩
/-- The answer of the test. -/
abbrev pa : Fin (32 + M) := ⟨17, by omega⟩
/-- Its tag. -/
abbrev tg : Fin (32 + M) := ⟨18, by omega⟩
/-- The list `N`. -/
abbrev pN : Fin (32 + M) := ⟨19, by omega⟩
/-- The preimage. -/
abbrev pre : Fin (32 + M) := ⟨20, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨21, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O} {A : MnActCodeW O} {P : PnsFnCodeW p}

abbrev aS : Fin (32 + KB C A P) := ab C A P A.pS
abbrev aM : Fin (32 + KB C A P) := ab C A P A.pM
abbrev aN : Fin (32 + KB C A P) := ab C A P A.nn
abbrev aBeta : Fin (32 + KB C A P) := ab C A P A.beta
abbrev aHalf : Fin (32 + KB C A P) := ab C A P A.half
abbrev aFr : Fin (32 + KB C A P) := ab C A P A.frontier
abbrev aFlag : Fin (32 + KB C A P) := ab C A P A.flag
abbrev aDg : Fin (32 + KB C A P) := ab C A P A.dg
abbrev aRes : Fin (32 + KB C A P) := ab C A P A.res
abbrev ppT : Fin (32 + KB C A P) := pb C A P P.pT
abbrev pnn : Fin (32 + KB C A P) := pb C A P P.nn
abbrev pbeta : Fin (32 + KB C A P) := pb C A P P.beta
abbrev phalf : Fin (32 + KB C A P) := pb C A P P.half
abbrev pfr : Fin (32 + KB C A P) := pb C A P P.frontier
abbrev pres : Fin (32 + KB C A P) := pb C A P P.res
abbrev kS : Fin (32 + KB C A P) := kb C A P KernelGensW.pS
abbrev kT : Fin (32 + KB C A P) := kb C A P KernelGensW.pT
abbrev kN : Fin (32 + KB C A P) := kb C A P KernelGensW.nn
abbrev kM : Fin (32 + KB C A P) := kb C A P KernelGensW.mm
abbrev kBeta : Fin (32 + KB C A P) := kb C A P KernelGensW.beta
abbrev kHalf : Fin (32 + KB C A P) := kb C A P KernelGensW.half
abbrev kFr : Fin (32 + KB C A P) := kb C A P KernelGensW.frontier
abbrev kRes : Fin (32 + KB C A P) := kb C A P KernelGensW.res
abbrev eS : Fin (32 + KB C A P) := eb C A P PreimageGensW.pS
abbrev eT : Fin (32 + KB C A P) := eb C A P PreimageGensW.pT
abbrev eU : Fin (32 + KB C A P) := eb C A P PreimageGensW.pU
abbrev eN : Fin (32 + KB C A P) := eb C A P PreimageGensW.nn
abbrev eM : Fin (32 + KB C A P) := eb C A P PreimageGensW.mm
abbrev eBeta : Fin (32 + KB C A P) := eb C A P PreimageGensW.beta
abbrev eHalf : Fin (32 + KB C A P) := eb C A P PreimageGensW.half
abbrev eFr : Fin (32 + KB C A P) := eb C A P PreimageGensW.frontier
abbrev eRes : Fin (32 + KB C A P) := eb C A P PreimageGensW.res
abbrev qPl : Fin (32 + KB C A P) := qb C A P PruneW.pl
abbrev qBeta : Fin (32 + KB C A P) := qb C A P PruneW.beta
abbrev qHalf : Fin (32 + KB C A P) := qb C A P PruneW.half
abbrev qFr : Fin (32 + KB C A P) := qb C A P PruneW.frontier
abbrev qRes : Fin (32 + KB C A P) := qb C A P PruneW.res

end BRegs

/-- The test and the step after a set guard: `P.code` on the images; tag `0`: the kernel
(`KernelGensW`) and stop; tag `1`: the preimage of `N` (`PreimageGensW`), pruned (`PruneW`). -/
def onGuard : Code .standard (32 + KB C A P) := ram[
  ppT ← pI; pnn ← dgr; pbeta ← beta; phalf ← half; pfr ← frontier;
  ⟪P.code.rename (pb C A P)⟫; pa ← pres; frontier ← pfr;
  tg ← *pa;
  if tg = zero then [
    kS ← pS; kT ← pI; kN ← nn; kM ← dgr; kBeta ← beta; kHalf ← half; kFr ← frontier;
    ⟪(KernelGensW.program C).rename (kb C A P)⟫; out ← kRes; frontier ← kFr; stop ← one ]
  else [
    pN ← pa + one; pN ← *pN;
    eS ← pS; eT ← pI; eU ← pN; eN ← nn; eM ← dgr; eBeta ← beta; eHalf ← half; eFr ← frontier;
    ⟪(PreimageGensW.program C).rename (eb C A P)⟫; pre ← eRes; frontier ← eFr;
    qPl ← pre; qBeta ← beta; qHalf ← half; qFr ← frontier;
    ⟪(PruneW.program C).rename (qb C A P)⟫; cur ← qRes; frontier ← qFr ] ]

/-- **One iteration** (skipped once stopped): the coset action, then `onGuard` if the guard holds,
else stop with output `cur`. -/
def body : Code .standard (32 + KB C A P) := ram[
  if stop = zero then [
    aS ← pS; aM ← cur; aN ← nn; aBeta ← beta; aHalf ← half; aFr ← frontier;
    ⟪A.code.rename (ab C A P)⟫; fl ← aFlag; dgr ← aDg; pI ← aRes; frontier ← aFr;
    if fl = zero then [ stop ← one; out ← cur ] else [ ⟪onGuard C A P⟫ ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- The iterations. -/
def loop : Code .standard (32 + KB C A P) := .loop (.lt ii kmax) (body C A P)

/-- **A maximal normal subgroup** `maxNormal O p S M`. -/
def program : Code .standard (32 + KB C A P) := ram[
  one ← #1; zero ← #0; stop ← #0; cur ← pM; out ← pM; kmax ← nn * nn; kmax ← kmax + one;
  ii ← #0; ⟪loop C A P⟫;
  if stop = zero then [ res ← frontier; *res ← zero; t ← frontier + one; frontier ← t ]
  else [ res ← out ] ]

/-- The cost of the kernel and of the preimage at degree `m` and `u` generators of `N`. -/
def kpB (n m s u : ℕ) : ℕ :=
  KernelGensW.time C n m s + KernelGensW.alloc C n m s + PreimageGensW.time C n m s s u +
    PreimageGensW.alloc C n m s s u

/-- `kpB` summed over all `m ≤ n` and `u ≤ (n + n²)²`. -/
def kpSum (n s : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (SsubW.lenB n + 1), kpB C n m s u

/-- The cost of pruning the preimage. -/
def pruneB (n : ℕ) : ℕ :=
  PruneW.time C n (SsubW.lenB n + (n + n) * (n + n)) +
    PruneW.alloc C n (SsubW.lenB n + (n + n) * (n + n))

/-- The instruction and cell bound of one iteration, for degree `n`, `s = |S|` and lists `M` of at
most `a` generators. -/
def iterB (n s a : ℕ) : ℕ := A.time n s a + P.time n s + kpSum C n s + pruneB C n + 80

/-- The bound of the loop for degree `n`, `s = |S|`, `a = |M|`. -/
def rawT (n s a : ℕ) : ℕ := (n * n + 1) * (iterB C A P n s (max a (n * n)) + 2) + 30

/-- **The instruction bound**: the monotone envelope of `rawT`. -/
def time (n s a : ℕ) : ℕ := mnwEnv3 (rawT C A P) n s a

/-- **The bound is monotone.** -/
theorem time_mono {n n' s s' a a' : ℕ} (hn : n ≤ n') (hs : s ≤ s') (ha : a ≤ a') :
    time C A P n s a ≤ time C A P n' s' a' :=
  mnwEnv3_mono _ hn hs ha

/-- One term of `kpSum`. -/
theorem kpB_le_kpSum {n m s u : ℕ} (hm : m ≤ n) (hu : u ≤ SsubW.lenB n) :
    kpB C n m s u ≤ kpSum C n s := by
  unfold kpSum
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
  exact Finset.single_le_sum (f := fun u => kpB C n m s u) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hu))

/-- The loop invariant after `j` iterations. -/
structure Inv (w : ℕ) (x : Data (32 + KB C A P)) {n : ℕ} (S M : List (Equiv.Perm (Fin n)))
    (f B : ℕ) (j : ℕ) (y : Data (32 + KB C A P)) : Prop where
  keep : ∀ q : Fin (32 + KB C A P), q.val < 5 → y.regs q = x.regs q
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kmax_eq : y.regs kmax = n * n + 1
  stop_eq : y.regs stop = if (stopIter (mnP O p S) (mnG O p S) M j).1 then 1 else 0
  cur : PermListAt w y.mem (y.regs cur) (stopIter (mnP O p S) (mnG O p S) M j).2 (y.regs frontier)
  out : (stopIter (mnP O p S) (mnG O p S) M j).1 = true →
    PermListAt w y.mem (y.regs out) (mnOut O S (stopIter (mnP O p S) (mnG O p S) M j).2)
      (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + j * B
  mem_lt : ∀ a < f, y.mem a = x.mem a

/-- The distinct input roles of a coset-action code. -/
theorem mnActCodeW_roles_ne (A : MnActCodeW O) :
    A.pS ≠ A.pM ∧ A.pS ≠ A.nn ∧ A.pS ≠ A.beta ∧ A.pS ≠ A.half ∧ A.pS ≠ A.frontier ∧
    A.pM ≠ A.nn ∧ A.pM ≠ A.beta ∧ A.pM ≠ A.half ∧ A.pM ≠ A.frontier ∧
    A.nn ≠ A.beta ∧ A.nn ≠ A.half ∧ A.nn ≠ A.frontier ∧
    A.beta ≠ A.half ∧ A.beta ≠ A.frontier ∧ A.half ≠ A.frontier := by
  have h := A.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The bound of `onGuard`. -/
abbrev onT (n s : ℕ) : ℕ := P.time n s + kpSum C n s + pruneB C n + 60

set_option maxHeartbeats 32000000 in
/-- **The test and the step under the guard.** If `p` reports simplicity, the loop stops with the
kernel in `out`; otherwise `cur` becomes `mnNext O S M N`. -/
theorem onGuard_exec (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (y : Data (32 + KB C A P))
    {n F : ℕ} {S Mc : List (Equiv.Perm (Fin n))} (hg : repGuard O S Mc = true)
    (hnn : y.regs nn = n) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hF : y.regs frontier = F) (h0 : y.regs zero = 0) (h1 : y.regs one = 1)
    (hdg : y.regs dgr = (mnPts O S Mc).length) (hS : PermListAt w y.mem (y.regs pS) S F)
    (hI : PermListAt w y.mem (y.regs pI) (mnImgs O S Mc) F)
    (hfit : Fits w (F + onT C P n S.length)) :
    ∃ z, ExecWithin w (onGuard C A P) y z (onT C P n S.length) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + onT C P n S.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      (∀ q : Fin (32 + KB C A P), q.val < 32 → q ≠ frontier → q ≠ stop → q ≠ out → q ≠ cur →
        q ≠ pa → q ≠ tg → q ≠ pN → q ≠ pre → z.regs q = y.regs q) ∧
      (mnP O p S Mc = true → z.regs stop = 1 ∧
        PermListAt w z.mem (z.regs out) (mnOut O S Mc) (z.regs frontier) ∧
        z.regs cur = y.regs cur) ∧
      (mnP O p S Mc = false → z.regs stop = y.regs stop ∧
        PermListAt w z.mem (z.regs cur) (mnG O p S Mc) (z.regs frontier)) := by
  have hdgn : (mnPts O S Mc).length ≤ n := length_mnPts_le_of_guard O hg
  have hIl : (mnImgs O S Mc).length = S.length := length_mnImgs O S Mc
  have hPT : P.time (mnPts O S Mc).length (mnImgs O S Mc).length ≤ P.time n S.length := by
    rw [hIl]; exact P.time_mono hdgn (le_refl _)
  have hoT : onT C P n S.length = P.time n S.length + kpSum C n S.length + pruneB C n + 60 := rfl
  have hprB : pruneB C n = PruneW.time C n (SsubW.lenB n + (n + n) * (n + n)) +
      PruneW.alloc C n (SsubW.lenB n + (n + n) * (n + n)) := rfl
  obtain ⟨d1, d2, d3, d4, -, d6, d7, d8, -, d10, d11, -, d13, -, -⟩ := SsubW.pnsFnCodeW_roles_ne P
  have hPi := pb_injective C A P
  have s1 : ppT (C := C) (A := A) (P := P) ≠ pnn := fun e => d1 (hPi e)
  have s2 : ppT (C := C) (A := A) (P := P) ≠ pbeta := fun e => d2 (hPi e)
  have s3 : ppT (C := C) (A := A) (P := P) ≠ phalf := fun e => d3 (hPi e)
  have s4 : ppT (C := C) (A := A) (P := P) ≠ pfr := fun e => d4 (hPi e)
  have s5 : pnn (C := C) (A := A) (P := P) ≠ pbeta := fun e => d6 (hPi e)
  have s6 : pnn (C := C) (A := A) (P := P) ≠ phalf := fun e => d7 (hPi e)
  have s7 : pnn (C := C) (A := A) (P := P) ≠ pfr := fun e => d8 (hPi e)
  have s8 : pbeta (C := C) (A := A) (P := P) ≠ phalf := fun e => d10 (hPi e)
  have s9 : pbeta (C := C) (A := A) (P := P) ≠ pfr := fun e => d11 (hPi e)
  have s10 : phalf (C := C) (A := A) (P := P) ≠ pfr := fun e => d13 (hPi e)
  have kS_kT : kS (C := C) (A := A) (P := P) ≠ kT := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kS_kN : kS (C := C) (A := A) (P := P) ≠ kN := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kS_kM : kS (C := C) (A := A) (P := P) ≠ kM := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kS_kBeta : kS (C := C) (A := A) (P := P) ≠ kBeta := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kS_kHalf : kS (C := C) (A := A) (P := P) ≠ kHalf := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kS_kFr : kS (C := C) (A := A) (P := P) ≠ kFr := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kT_kN : kT (C := C) (A := A) (P := P) ≠ kN := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kT_kM : kT (C := C) (A := A) (P := P) ≠ kM := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kT_kBeta : kT (C := C) (A := A) (P := P) ≠ kBeta := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kT_kHalf : kT (C := C) (A := A) (P := P) ≠ kHalf := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kT_kFr : kT (C := C) (A := A) (P := P) ≠ kFr := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kN_kM : kN (C := C) (A := A) (P := P) ≠ kM := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kN_kBeta : kN (C := C) (A := A) (P := P) ≠ kBeta := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kN_kHalf : kN (C := C) (A := A) (P := P) ≠ kHalf := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kN_kFr : kN (C := C) (A := A) (P := P) ≠ kFr := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kM_kBeta : kM (C := C) (A := A) (P := P) ≠ kBeta := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kM_kHalf : kM (C := C) (A := A) (P := P) ≠ kHalf := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kM_kFr : kM (C := C) (A := A) (P := P) ≠ kFr := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kBeta_kHalf : kBeta (C := C) (A := A) (P := P) ≠ kHalf := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kBeta_kFr : kBeta (C := C) (A := A) (P := P) ≠ kFr := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have kHalf_kFr : kHalf (C := C) (A := A) (P := P) ≠ kFr := fun e => by
    have := congrArg Fin.val e; simp [kb] at this
  have eS_eT : eS (C := C) (A := A) (P := P) ≠ eT := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eU : eS (C := C) (A := A) (P := P) ≠ eU := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eN : eS (C := C) (A := A) (P := P) ≠ eN := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eM : eS (C := C) (A := A) (P := P) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eBeta : eS (C := C) (A := A) (P := P) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eHalf : eS (C := C) (A := A) (P := P) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eS_eFr : eS (C := C) (A := A) (P := P) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eU : eT (C := C) (A := A) (P := P) ≠ eU := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eN : eT (C := C) (A := A) (P := P) ≠ eN := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eM : eT (C := C) (A := A) (P := P) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eBeta : eT (C := C) (A := A) (P := P) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eHalf : eT (C := C) (A := A) (P := P) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eT_eFr : eT (C := C) (A := A) (P := P) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eN : eU (C := C) (A := A) (P := P) ≠ eN := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eM : eU (C := C) (A := A) (P := P) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eBeta : eU (C := C) (A := A) (P := P) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eHalf : eU (C := C) (A := A) (P := P) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eU_eFr : eU (C := C) (A := A) (P := P) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eM : eN (C := C) (A := A) (P := P) ≠ eM := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eBeta : eN (C := C) (A := A) (P := P) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eHalf : eN (C := C) (A := A) (P := P) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eN_eFr : eN (C := C) (A := A) (P := P) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eM_eBeta : eM (C := C) (A := A) (P := P) ≠ eBeta := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eM_eHalf : eM (C := C) (A := A) (P := P) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eM_eFr : eM (C := C) (A := A) (P := P) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eBeta_eHalf : eBeta (C := C) (A := A) (P := P) ≠ eHalf := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eBeta_eFr : eBeta (C := C) (A := A) (P := P) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have eHalf_eFr : eHalf (C := C) (A := A) (P := P) ≠ eFr := fun e => by
    have := congrArg Fin.val e; simp [eb] at this
  have qPl_qBeta : qPl (C := C) (A := A) (P := P) ≠ qBeta := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qPl_qHalf : qPl (C := C) (A := A) (P := P) ≠ qHalf := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qPl_qFr : qPl (C := C) (A := A) (P := P) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qBeta_qHalf : qBeta (C := C) (A := A) (P := P) ≠ qHalf := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qBeta_qFr : qBeta (C := C) (A := A) (P := P) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  have qHalf_qFr : qHalf (C := C) (A := A) (P := P) ≠ qFr := fun e => by
    have := congrArg Fin.val e; simp [qb] at this
  unfold onGuard
  wram_exec []
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have r₁ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₁.regs q = y.regs q := by
    intro q hq
    have e1 : ∀ k, pb C A P k ≠ q := fun k => pb_ne C A P k q hq
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    P.exec_rename hPi y₁ hw (m := (mnPts O S Mc).length) (T := mnImgs O S Mc) (f := F)
      (by show y₁.regs pbeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs phalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs pfr = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs pnn = (mnPts O S Mc).length; subst hy₁; wram_simp [hdg])
      (by show PermListAt w y₁.mem (y₁.regs ppT) (mnImgs O S Mc) F; rw [em₁]; subst hy₁
          wram_simp; exact hI)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₂.regs q = y.regs q :=
    fun q hq => (hframe₂ q fun k => pb_ne C A P k q hq).trans (r₁ q hq)
  obtain ⟨Pa, hPa⟩ : ∃ v, y₂.regs pres = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs pfr = v := ⟨_, rfl⟩
  have hans : OptListAt w y₂.mem Pa (p _ (mnImgs O S Mc)) F₁ := by rw [← hPa, ← hF₁]; exact hout₂
  have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ F + P.time (mnPts O S Mc).length (mnImgs O S Mc).length := by
    rw [← hF₁]; exact hhi₂
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have hS₂ : PermListAt w y₂.mem (y.regs pS) S F₁ := (hS.mono_mem m₂).mono hlo₂'
  have hI₂ : PermListAt w y₂.mem (y.regs pI) (mnImgs O S Mc) F₁ := (hI.mono_mem m₂).mono hlo₂'
  cases hpT : p _ (mnImgs O S Mc) with
  | none =>
    rw [hpT] at hans
    obtain ⟨hPa1, hPa0⟩ := hans
    have hP1 : mnP O p S Mc = true := by unfold mnP; rw [hpT, hg]; rfl
    have hOut : mnOut O S Mc = kernelGens O S (mnImgs O S Mc) := by
      unfold mnOut; rw [ite_eq_left hg]
    have hkp := kpB_le_kpSum C (s := S.length) (u := 0) hdgn (Nat.zero_le _)
    have hkpE : kpB C n (mnPts O S Mc).length S.length 0 =
        KernelGensW.time C n (mnPts O S Mc).length S.length +
          KernelGensW.alloc C n (mnPts O S Mc).length S.length +
          PreimageGensW.time C n (mnPts O S Mc).length S.length S.length 0 +
          PreimageGensW.alloc C n (mnPts O S Mc).length S.length S.length 0 := rfl
    have hmin : min S.length (mnImgs O S Mc).length = S.length := by rw [hIl, min_self]
    have fPa : Fits w Pa := hfit.of_le (by omega)
    wram_exec [hPa, hF₁, hPa0, k₂ zero (by simp), h0]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    obtain ⟨y₄, hy₄, ⟨hres₄, hlo₄, hhi₄, hmem₄, -⟩, hframe₄⟩ :=
      ExecWithin.rename_post (kb_injective C A P)
        (KernelGensW.exec C hw (y₃.comap (kb C A P)) (n := n) (m := (mnPts O S Mc).length)
          (f := F₁) (S := S) (T := mnImgs O S Mc)
          (by show y₃.regs kFr = F₁; subst hy₃; wram_simp)
          (by show y₃.regs kN = n; subst hy₃; wram_simp [k₂ nn (by simp), hnn])
          (by show y₃.regs kM = (mnPts O S Mc).length; subst hy₃
              wram_simp [k₂ dgr (by simp), hdg])
          (by show y₃.regs kBeta = radix w; subst hy₃; wram_simp [k₂ beta (by simp), hbeta])
          (by show y₃.regs kHalf = w / 2; subst hy₃; wram_simp [k₂ half (by simp), hhalf])
          (by show PermListAt w y₃.mem (y₃.regs kS) S F₁; rw [em₃]; subst hy₃
              wram_simp [k₂ pS (by simp)]; exact hS₂)
          (by show PermListAt w y₃.mem (y₃.regs kT) (mnImgs O S Mc) F₁; rw [em₃]; subst hy₃
              wram_simp [k₂ pI (by simp)]; exact hI₂)
          (hfit.of_le (by rw [hmin]; omega)))
    rw [hmin] at hy₄
    refine WP.of_execWithin hy₄ ?_
    have hK₄ : PermListAt w y₄.mem (y₄.regs kRes) (kernelGens O S (mnImgs O S Mc))
        (y₄.regs kFr) := hres₄
    have hlo₄' : F₁ ≤ y₄.regs kRes := hlo₄
    have hhi₄' : y₄.regs kFr ≤ F₁ + KernelGensW.alloc C n (mnPts O S Mc).length S.length := by
      have := hhi₄; rw [hmin] at this; exact this
    have hK1 := hK₄.1
    have k₄ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₄.regs q = y₃.regs q :=
      fun q hq => hframe₄ q fun k => kb_ne C A P k q hq
    have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by
      have h7 : y₄.mem a = y₃.mem a := hmem₄ a ha
      rw [h7, em₃]
    have y₄one : y₄.regs one = 1 := by
      rw [k₄ one (by simp)]; subst hy₃; wram_simp [k₂ one (by simp), h1]
    wram_exec [y₄one]
    refine ⟨by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq e1 e2 e3 e4 e5 e6 e7 e8 => ?_, fun _ => ⟨by wram_simp, ?_, ?_⟩,
      fun h => absurd h (by rw [hP1]; decide)⟩
    · wram_simp; rw [m₄ a (by omega), m₂ a ha]
    · wram_simp; rw [k₄ q hq]
      have e9 : ∀ k, kb C A P k ≠ q := fun k => kb_ne C A P k q hq
      subst hy₃; wram_simp; exact k₂ q hq
    · wram_simp; rw [hOut]; exact hK₄
    · wram_simp; rw [k₄ cur (by simp)]; subst hy₃; wram_simp; exact k₂ cur (by simp)
  | some N =>
    rw [hpT] at hans
    obtain ⟨hPa1, hPa1v, hN⟩ := hans
    have hP1 : mnP O p S Mc = false := by unfold mnP; rw [hpT, hg]; rfl
    have hG1 : mnG O p S Mc = mnNext O S Mc N := by unfold mnG; rw [hpT]
    have hNl : N.length ≤ SsubW.lenB n := by
      have h2 := SsubW.lenB_mono hdgn
      unfold SsubW.lenB at h2 ⊢
      exact (hp _ _ N hpT).trans h2
    have hkp := kpB_le_kpSum C (s := S.length) hdgn hNl
    have hkpE : kpB C n (mnPts O S Mc).length S.length N.length =
        KernelGensW.time C n (mnPts O S Mc).length S.length +
          KernelGensW.alloc C n (mnPts O S Mc).length S.length +
          PreimageGensW.time C n (mnPts O S Mc).length S.length S.length N.length +
          PreimageGensW.alloc C n (mnPts O S Mc).length S.length S.length N.length := rfl
    have hpreL : (preimageGens O S (mnImgs O S Mc) N).length ≤
        SsubW.lenB n + (n + n) * (n + n) := by
      unfold preimageGens
      rw [List.length_append, List.length_map]
      have h3 := length_kernelGens_le O S (mnImgs O S Mc)
      have h4 : (n + (mnPts O S Mc).length) * (n + (mnPts O S Mc).length) ≤ (n + n) * (n + n) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hPrT := SsubW.pruneTime_mono' C (N := n) hpreL
    have hPrA := SsubW.pruneAlloc_mono' C (N := n) hpreL
    have fPa : Fits w (Pa + 1) := hfit.of_le (by omega)
    have hN₂ : PermListAt w y₂.mem (y₂.mem (Pa + 1)) N F₁ := hN
    wram_exec [hPa, hF₁, hPa1v, k₂ zero (by simp), h0, k₂ one (by simp), h1]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    obtain ⟨y₄, hy₄, hout₄, hres₄, hhi₄, hmem₄, -, -, -, -, -, -, -, hframe₄⟩ :=
      PreimageGensW.exec_rename C (eb C A P) (eb_injective C A P) hw y₃ (n := n)
        (m := (mnPts O S Mc).length) (f := F₁) (S := S) (T := mnImgs O S Mc) (U := N)
        (by show y₃.regs eFr = F₁; subst hy₃; wram_simp)
        (by show y₃.regs eN = n; subst hy₃; wram_simp [k₂ nn (by simp), hnn])
        (by show y₃.regs eM = (mnPts O S Mc).length; subst hy₃
            wram_simp [k₂ dgr (by simp), hdg])
        (by show y₃.regs eBeta = radix w; subst hy₃; wram_simp [k₂ beta (by simp), hbeta])
        (by show y₃.regs eHalf = w / 2; subst hy₃; wram_simp [k₂ half (by simp), hhalf])
        (by show PermListAt w y₃.mem (y₃.regs eS) S F₁; rw [em₃]; subst hy₃
            wram_simp [k₂ pS (by simp)]; exact hS₂)
        (by show PermListAt w y₃.mem (y₃.regs eT) (mnImgs O S Mc) F₁; rw [em₃]; subst hy₃
            wram_simp [k₂ pI (by simp)]; exact hI₂)
        (by show PermListAt w y₃.mem (y₃.regs eU) N F₁; rw [em₃]; subst hy₃
            wram_simp; exact hN₂)
        (hfit.of_le (by rw [hIl]; omega))
    rw [hIl] at hy₄ hhi₄
    refine WP.of_execWithin hy₄ ?_
    have k₄ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₄.regs q = y₃.regs q :=
      fun q hq => hframe₄ q fun k => eb_ne C A P k q hq
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs eFr = v := ⟨_, rfl⟩
    obtain ⟨PP, hPP⟩ : ∃ v, y₄.regs eRes = v := ⟨_, rfl⟩
    have hP₄ : PermListAt w y₄.mem PP (preimageGens O S (mnImgs O S Mc) N) F₂ := by
      rw [← hPP, ← hF₂]; exact hout₄
    have hhi₄' : F₂ ≤ F₁ + PreimageGensW.alloc C n (mnPts O S Mc).length S.length S.length
        N.length := by rw [← hF₂]; exact hhi₄
    have hlo₄' : F₁ ≤ F₂ := by
      have h5 := hP₄.1
      have h6 : F₁ ≤ PP := by rw [← hPP]; exact hres₄
      omega
    have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
    have y₄b : y₄.regs beta = radix w := by
      rw [k₄ beta (by simp)]; subst hy₃; wram_simp [k₂ beta (by simp), hbeta]
    have y₄h : y₄.regs half = w / 2 := by
      rw [k₄ half (by simp)]; subst hy₃; wram_simp [k₂ half (by simp), hhalf]
    wram_exec [hPP, hF₂, y₄b, y₄h]
    refine WP.name fun y₅ hy₅ => ?_
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    obtain ⟨y₆, hy₆, hres₆, hpr₆, -, -, hfr₆, hmem₆, -, -, -, hframe₆⟩ :=
      PruneW.exec_rename C (qb C A P) (qb_injective C A P) hw y₅
        (ps := preimageGens O S (mnImgs O S Mc) N) (f := F₂)
        (by show y₅.regs qFr = F₂; subst hy₅; wram_simp)
        (by show y₅.regs qBeta = radix w; subst hy₅; wram_simp)
        (by show y₅.regs qHalf = w / 2; subst hy₅; wram_simp)
        (by show PermListAt w y₅.mem (y₅.regs qPl) _ F₂; rw [em₅]; subst hy₅; wram_simp
            exact hP₄)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₆ ?_
    have k₆ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₆.regs q = y₅.regs q :=
      fun q hq => hframe₆ q fun k => qb_ne C A P k q hq
    have hfr₆' : y₆.regs qFr = F₂ + 2 + 2 * (preimageGens O S (mnImgs O S Mc) N).length := hfr₆
    have hres₆' : y₆.regs qRes = F₂ := hres₆
    have hPA : PruneW.alloc C n (preimageGens O S (mnImgs O S Mc) N).length =
        2 + 2 * (preimageGens O S (mnImgs O S Mc) N).length +
          citedPolyBound C.c (n + (preimageGens O S (mnImgs O S Mc) N).length) := rfl
    wram_exec [hres₆', hfr₆']
    refine ⟨by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq e1 e2 e3 e4 e5 e6 e7 e8 => ?_, fun h => absurd h (by rw [hP1]; decide),
      fun _ => ⟨?_, ?_⟩⟩
    · wram_simp
      rw [hmem₆ a (by omega), em₅, m₄ a (by omega), m₂ a ha]
    · wram_simp
      rw [k₆ q hq]
      have e9 : ∀ k, qb C A P k ≠ q := fun k => qb_ne C A P k q hq
      subst hy₅; wram_simp
      rw [k₄ q hq]
      have e10 : ∀ k, eb C A P k ≠ q := fun k => eb_ne C A P k q hq
      subst hy₃; wram_simp
      exact k₂ q hq
    · wram_simp
      rw [k₆ stop (by simp)]
      subst hy₅; wram_simp
      rw [k₄ stop (by simp)]
      subst hy₃; wram_simp
      exact k₂ stop (by simp)
    · wram_simp
      rw [hG1]
      rw [hfr₆] at hpr₆
      exact hpr₆

set_option maxHeartbeats 32000000 in
/-- **One iteration** of the loop. -/
theorem body_step (hp : PnsSizeOK p) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C A P)) {n f : ℕ}
    {S M : List (Equiv.Perm (Fin n))} (hnn : x.regs nn = n) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hfit : Fits w (f + (n * n + 1) * iterB C A P n S.length (max M.length (n * n))))
    (y : Data (32 + KB C A P))
    (hy : Inv C A P w x S M f (iterB C A P n S.length (max M.length (n * n))) (y.regs ii) y)
    (hlt : y.regs ii < n * n + 1) :
    ∃ z, ExecWithin w (body C A P) y z (iterB C A P n S.length (max M.length (n * n))) ∧
      Inv C A P w x S M f (iterB C A P n S.length (max M.length (n * n))) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ii = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hkeep, h1, h0, hkm, hst, hcur, hout, hflo, hfhi, hmlo⟩ := hy
  have y0 : y.regs pS = x.regs pS := hkeep pS (by simp)
  have ynn : y.regs nn = n := (hkeep nn (by simp)).trans hnn
  have yb : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have yh : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hcur hflo hfhi hout
  have hjB : (j + 1) * iterB C A P n S.length (max M.length (n * n)) ≤
      (n * n + 1) * iterB C A P n S.length (max M.length (n * n)) :=
    Nat.mul_le_mul_right _ hlt
  have hexp : (j + 1) * iterB C A P n S.length (max M.length (n * n)) =
      j * iterB C A P n S.length (max M.length (n * n)) +
        iterB C A P n S.length (max M.length (n * n)) := by ring
  have hIB : iterB C A P n S.length (max M.length (n * n)) =
      A.time n S.length (max M.length (n * n)) + onT C P n S.length + 20 := by
    unfold iterB onT; omega
  have hj1 : Fits w (j + 1) := by
    refine hfit.of_le ?_
    have : n * n + 1 ≤ (n * n + 1) * iterB C A P n S.length (max M.length (n * n)) :=
      Nat.le_mul_of_pos_right _ (by rw [hIB]; omega)
    omega
  have hSy : PermListAt w y.mem (x.regs pS) S F := (hS.mono_mem hmlo).mono hflo
  by_cases hs : (stopIter (mnP O p S) (mnG O p S) M j).1 = true
  · -- stopped
    rw [ite_eq_left hs] at hst
    have hnext := stopIter_succ_of_stopped (p := mnP O p S) (g := mnG O p S) (a₀ := M) hs
    unfold body
    wram_exec [hst, h0, hj, h1]
    refine ⟨⟨fun q hq => ?_, by wram_simp [h1], by wram_simp [h0], by wram_simp [hkm], ?_, ?_,
      fun h => ?_, by wram_simp [hF]; omega, by wram_simp [hF]; omega,
      fun a ha => by wram_simp; exact hmlo a ha⟩, by wram_simp⟩
    · have n1 : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
      have n2 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      wram_simp
      exact hkeep q hq
    · rw [hnext]; wram_simp [hst]; rw [ite_eq_left hs]
    · rw [hnext]; wram_simp [hF]; exact hcur
    · rw [hnext] at h ⊢; wram_simp [hF]; exact hout h
  · -- running: the coset action on the current list
    have hsf : (stopIter (mnP O p S) (mnG O p S) M j).1 = false := by simpa using hs
    rw [ite_eq_right hs] at hst
    set Mc := (stopIter (mnP O p S) (mnG O p S) M j).2 with hMc
    have hMcl : Mc.length ≤ max M.length (n * n) := length_stopIter_mn_le O p S M j
    have hAT := A.time_mono (le_refl n) (le_refl S.length) hMcl
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ :=
      mnActCodeW_roles_ne A
    have hAi := ab_injective C A P
    have a1 : aS (C := C) (A := A) (P := P) ≠ aM := fun e => d1 (hAi e)
    have a2 : aS (C := C) (A := A) (P := P) ≠ aN := fun e => d2 (hAi e)
    have a3 : aS (C := C) (A := A) (P := P) ≠ aBeta := fun e => d3 (hAi e)
    have a4 : aS (C := C) (A := A) (P := P) ≠ aHalf := fun e => d4 (hAi e)
    have a5 : aS (C := C) (A := A) (P := P) ≠ aFr := fun e => d5 (hAi e)
    have a6 : aM (C := C) (A := A) (P := P) ≠ aN := fun e => d6 (hAi e)
    have a7 : aM (C := C) (A := A) (P := P) ≠ aBeta := fun e => d7 (hAi e)
    have a8 : aM (C := C) (A := A) (P := P) ≠ aHalf := fun e => d8 (hAi e)
    have a9 : aM (C := C) (A := A) (P := P) ≠ aFr := fun e => d9 (hAi e)
    have a10 : aN (C := C) (A := A) (P := P) ≠ aBeta := fun e => d10 (hAi e)
    have a11 : aN (C := C) (A := A) (P := P) ≠ aHalf := fun e => d11 (hAi e)
    have a12 : aN (C := C) (A := A) (P := P) ≠ aFr := fun e => d12 (hAi e)
    have a13 : aBeta (C := C) (A := A) (P := P) ≠ aHalf := fun e => d13 (hAi e)
    have a14 : aBeta (C := C) (A := A) (P := P) ≠ aFr := fun e => d14 (hAi e)
    have a15 : aHalf (C := C) (A := A) (P := P) ≠ aFr := fun e => d15 (hAi e)
    unfold body
    wram_exec [hst, h0]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have r₁ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₁.regs q = y.regs q := by
      intro q hq
      have e1 : ∀ k, ab C A P k ≠ q := fun k => ab_ne C A P k q hq
      subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
      A.exec_rename hAi y₁ (n := n) (f := F) (S := S) (M := Mc) hw
        (by show y₁.regs aBeta = radix w; subst hy₁; wram_simp [yb])
        (by show y₁.regs aHalf = w / 2; subst hy₁; wram_simp [yh])
        (by show y₁.regs aFr = F; subst hy₁; wram_simp [hF])
        (by show y₁.regs aN = n; subst hy₁; wram_simp [ynn])
        (by show PermListAt w y₁.mem (y₁.regs aS) S F; rw [em₁]; subst hy₁; wram_simp [y0]
            exact hSy)
        (by show PermListAt w y₁.mem (y₁.regs aM) Mc F; rw [em₁]; subst hy₁; wram_simp
            exact hcur)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have k₂ : ∀ q : Fin (32 + KB C A P), q.val < 32 → y₂.regs q = y.regs q :=
      fun q hq => (hframe₂ q fun k => ab_ne C A P k q hq).trans (r₁ q hq)
    obtain ⟨hfl₂, hg₂⟩ := hout₂
    obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs aFr = v := ⟨_, rfl⟩
    have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
    have hhi₂' : F₁ ≤ F + A.time n S.length Mc.length := by rw [← hF₁]; exact hhi₂
    have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have hcur₂ : PermListAt w y₂.mem (y.regs cur) Mc F₁ := (hcur.mono_mem m₂).mono hlo₂'
    have hS₂ : PermListAt w y₂.mem (x.regs pS) S F₁ := (hSy.mono_mem m₂).mono hlo₂'
    have hfl₂' : y₂.regs aFlag = if repGuard O S Mc = true then 1 else 0 := hfl₂
    by_cases hg : repGuard O S Mc = true
    · -- the guard holds
      obtain ⟨hdg₂, hI₂⟩ := hg₂ hg
      have hdg₂' : y₂.regs aDg = (mnPts O S Mc).length := hdg₂
      have hI₂' : PermListAt w y₂.mem (y₂.regs aRes) (mnImgs O S Mc) F₁ := by
        rw [← hF₁]; exact hI₂
      rw [ite_eq_left hg] at hfl₂'
      wram_exec [hfl₂', k₂ zero (by simp), h0]
      refine WP.name fun y₃ hy₃ => ?_
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      have y₃c : ∀ q : Fin (32 + KB C A P), q.val < 32 → q ≠ fl → q ≠ dgr → q ≠ pI →
          q ≠ frontier → y₃.regs q = y.regs q := by
        intro q hq e1 e2 e3 e4; subst hy₃; wram_simp; exact k₂ q hq
      obtain ⟨z, hz, hzlo, hzhi, hzm, hzk, hzT, hzF⟩ :=
        onGuard_exec C A P hp hw y₃ (n := n) (F := F₁) (S := S) (Mc := Mc) hg
          (by rw [y₃c nn (by simp) (by simp) (by simp) (by simp) (by simp)]; exact ynn)
          (by rw [y₃c beta (by simp) (by simp) (by simp) (by simp) (by simp)]; exact yb)
          (by rw [y₃c half (by simp) (by simp) (by simp) (by simp) (by simp)]; exact yh)
          (by subst hy₃; wram_simp [hF₁])
          (by rw [y₃c zero (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h0)
          (by rw [y₃c one (by simp) (by simp) (by simp) (by simp) (by simp)]; exact h1)
          (by subst hy₃; wram_simp [hdg₂'])
          (by rw [em₃, y₃c pS (by simp) (by simp) (by simp) (by simp) (by simp), y0]; exact hS₂)
          (by rw [em₃]; subst hy₃; wram_simp; exact hI₂')
          (hfit.of_le (by omega))
      refine WP.of_execWithin hz ?_
      have zc : ∀ q : Fin (32 + KB C A P), q.val < 32 → q ≠ fl → q ≠ dgr → q ≠ pI →
          q ≠ frontier → q ≠ stop → q ≠ out → q ≠ cur → q ≠ pa → q ≠ tg → q ≠ pN → q ≠ pre →
          z.regs q = y.regs q := by
        intro q hq e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
        rw [hzk q hq e4 e5 e6 e7 e8 e9 e10 e11]; exact y₃c q hq e1 e2 e3 e4
      have zii : z.regs ii = j := by
        rw [zc ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]; exact hj
      have zone : z.regs one = 1 := by
        rw [zc one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]; exact h1
      have hzF₁ : F₁ ≤ z.regs frontier := hzlo
      have hzm' : ∀ a < F, z.mem a = y.mem a := fun a ha => by
        rw [hzm a (by omega), em₃, m₂ a ha]
      have hkp : ∀ q : Fin (32 + KB C A P), q.val < 5 → z.regs q = x.regs q := by
        intro q hq
        rw [zc q (by omega) (Fin.ne_of_val_ne (by show q.val ≠ 14; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 15; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 16; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 5; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 8; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 13; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 7; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 17; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 18; omega))
          (Fin.ne_of_val_ne (by show q.val ≠ 19; omega)) (Fin.ne_of_val_ne (by show q.val ≠ 20; omega))]
        exact hkeep q hq
      have zzero : z.regs zero = 0 := by
        rw [zc zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]; exact h0
      have zkmax : z.regs kmax = n * n + 1 := by
        rw [zc kmax (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]; exact hkm
      wram_exec [zii, zone]
      cases hP : mnP O p S Mc with
      | true =>
        obtain ⟨hzs, hzo, hzc⟩ := hzT hP
        have hnext := stopIter_succ_of_test (p := mnP O p S) (g := mnG O p S) (a₀ := M) hsf hP
        refine ⟨⟨fun q hq => ?_, by wram_simp [zone], by wram_simp [zzero], by wram_simp [zkmax],
          ?_, ?_, fun _ => ?_, by wram_simp; omega, by wram_simp; omega,
          fun a ha => by wram_simp; rw [hzm' a (by omega), hmlo a ha]⟩, by wram_simp⟩
        · have n2 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
          wram_simp; exact hkp q hq
        · rw [hnext]; wram_simp [hzs]
        · rw [hnext]; wram_simp
          rw [hzc, y₃c cur (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact (hcur₂.mono_mem fun a ha => by rw [hzm a ha, em₃]).mono hzF₁
        · rw [hnext]; wram_simp; exact hzo
      | false =>
        obtain ⟨hzs, hzc⟩ := hzF hP
        have hnext := stopIter_succ_of_not_test (p := mnP O p S) (g := mnG O p S) (a₀ := M) hsf hP
        refine ⟨⟨fun q hq => ?_, by wram_simp [zone], by wram_simp [zzero], by wram_simp [zkmax],
          ?_, ?_, fun h => ?_, by wram_simp; omega, by wram_simp; omega,
          fun a ha => by wram_simp; rw [hzm' a (by omega), hmlo a ha]⟩, by wram_simp⟩
        · have n2 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
          wram_simp; exact hkp q hq
        · rw [hnext]; wram_simp
          rw [hzs, y₃c stop (by simp) (by simp) (by simp) (by simp) (by simp), hst]; rfl
        · rw [hnext]; wram_simp; exact hzc
        · rw [hnext] at h; exact absurd h Bool.false_ne_true
    · -- the guard fails: stop with output `cur`
      have hgf : repGuard O S Mc = false := by simpa using hg
      rw [ite_eq_right hg] at hfl₂'
      have hP : mnP O p S Mc = true := by unfold mnP; rw [hgf]; rfl
      have hnext := stopIter_succ_of_test (p := mnP O p S) (g := mnG O p S) (a₀ := M) hsf hP
      have hOut : mnOut O S Mc = Mc := by unfold mnOut; rw [ite_eq_right hg]
      wram_exec [hfl₂', k₂ zero (by simp), h0, k₂ one (by simp), h1, k₂ ii (by simp), hj, hF₁]
      refine ⟨⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, by wram_simp; omega,
        by wram_simp; omega, fun a ha => by wram_simp; rw [m₂ a (by omega), hmlo a ha]⟩,
        by wram_simp⟩
      · have n1 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
        have n2 : q ≠ out := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
        have n3 : q ≠ stop := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
        have n4 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
        have n5 : q ≠ fl := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
        have n6 : q ≠ dgr := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
        have n7 : q ≠ pI := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
        wram_simp; rw [k₂ q (by omega)]; exact hkeep q hq
      · wram_simp; rw [k₂ one (by simp), h1]
      · wram_simp; rw [k₂ zero (by simp), h0]
      · wram_simp; rw [k₂ kmax (by simp), hkm]
      · rw [hnext]; wram_simp
      · rw [hnext]; wram_simp; rw [k₂ cur (by simp)]; exact hcur₂
      · rw [hnext]; wram_simp; rw [hOut, k₂ cur (by simp)]; exact hcur₂

set_option maxHeartbeats 8000000 in
/-- **A maximal normal subgroup on the word RAM** (Luk87 §6). For `w ≥ 2`, the radix in `beta`,
`w / 2` in `half`, generators `S`, `M` (degree `n` in `nn`) at `pS`, `pM` below the frontier `f`,
and `f + time C A P n |S| |M|` fitting a word, the program puts in `res` a pointer to
`maxNormal O p S M` (`PermListAt`) within `time C A P n |S| |M|` instructions. -/
theorem exec (hp : PnsSizeOK p) {w : ℕ} (x : Data (32 + KB C A P)) {n f : ℕ}
    {S M : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hM : PermListAt w x.mem (x.regs pM) M f)
    (hfit : Fits w (f + time C A P n S.length M.length)) :
    CitedRun w (program C A P) x frontier [pS, pM, nn, beta, half] f (time C A P n S.length M.length)
      fun y => PermListAt w y.mem (y.regs res) (maxNormal O p S M) (y.regs frontier) := by
  have hraw : rawT C A P n S.length M.length ≤ time C A P n S.length M.length :=
    le_mnwEnv3 _ _ _ _
  have hrawE : rawT C A P n S.length M.length =
      (n * n + 1) * (iterB C A P n S.length (max M.length (n * n)) + 2) + 30 := rfl
  have hIB1 : 1 ≤ iterB C A P n S.length (max M.length (n * n)) := by unfold iterB; omega
  have hm1 : (n * n + 1) * 1 ≤ (n * n + 1) * iterB C A P n S.length (max M.length (n * n)) :=
    Nat.mul_le_mul_left _ hIB1
  have hm2 : (n * n + 1) * iterB C A P n S.length (max M.length (n * n)) ≤
      (n * n + 1) * (iterB C A P n S.length (max M.length (n * n)) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have fn : Fits w (n * n) := hfit.of_le (by omega)
  have fn1 : Fits w (n * n + 1) := hfit.of_le (by omega)
  unfold CitedRun program
  refine WP.exists_execWithin ?_
  wram_exec [hnn]
  refine WP.name fun y hy => ?_
  have hyc : y.regs ii = 0 := by subst hy; wram_simp
  have hI₀ : Inv C A P w x S M f (iterB C A P n S.length (max M.length (n * n))) (y.regs ii) y := by
    rw [hyc]
    subst hy
    refine ⟨fun q hq => ?_, by wram_simp, by wram_simp, by wram_simp, ?_, ?_,
      fun h => absurd h (by simp [stopIter]), by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun a _ => by wram_simp⟩
    · have n1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have n2 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
      have n3 : q ≠ cur := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      have n4 : q ≠ kmax := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
      have n5 : q ≠ stop := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      have n6 : q ≠ ii := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      have n7 : q ≠ out := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
      wram_simp
    · wram_simp
      rfl
    · wram_simp [hf]
      exact hM
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := ii) (limit := kmax)
    (body := body C A P) (Inv C A P w x S M f (iterB C A P n S.length (max M.length (n * n))))
    (fun y hy => hy.kmax_eq) (body_step C A P hp hw x hnn hbeta hhalf hS (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hz0 := hIz.zero_eq
  have hz1 := hIz.one_eq
  have hzst := hIz.stop_eq
  have hzlo := hIz.fr_lo
  have hzhi := hIz.fr_hi
  have hout := mnRec_eq_stopIter O p S (n * n + 1) M
  obtain ⟨Fz, hFz⟩ : ∃ v, z.regs frontier = v := ⟨_, rfl⟩
  rw [hFz] at hzlo hzhi
  have hkz : ∀ q : Fin (32 + KB C A P), q.val < 5 → z.regs q = x.regs q := hIz.keep
  by_cases hs : (stopIter (mnP O p S) (mnG O p S) M (n * n + 1)).1 = true
  · rw [ite_eq_left hs] at hzst
    have hzo := hIz.out hs
    rw [hFz] at hzo
    have fz : Fits w (Fz + 1) := hfit.of_le (by omega)
    wram_exec [hzst, hz0]
    refine ⟨?_, by wram_simp [hFz]; omega, by wram_simp [hFz]; omega,
      fun a ha => by wram_simp; exact hIz.mem_lt a ha, fun q hq => ?_⟩
    · wram_simp [hFz]
      rw [maxNormal, hout, ite_eq_left hs]
      exact hzo
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> wram_simp <;> exact hkz _ (by simp)
  · rw [ite_eq_right hs] at hzst
    have fz : Fits w (Fz + 1) := hfit.of_le (by omega)
    wram_exec [hzst, hz0, hFz, hz1]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hIz.mem_lt a ha, fun q hq => ?_⟩
    · wram_simp
      rw [maxNormal, hout, ite_eq_right hs]
      exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> wram_simp <;> exact hkz _ (by simp)

/-- `MnLoopW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (hp : PnsSizeOK p) {r' : ℕ} {g : Fin (32 + KB C A P) → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {n f : ℕ} {S M : List (Equiv.Perm (Fin n))}
    (hw : 2 ≤ w) (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = n)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hM : PermListAt w x.mem (x.regs (g pM)) M f)
    (hfit : Fits w (f + time C A P n S.length M.length)) :
    CitedRunIn g w (program C A P) x frontier [pS, pM, nn, beta, half] f
      (time C A P n S.length M.length)
      fun y => PermListAt w y.mem (y.regs res) (maxNormal O p S M) (y.regs frontier) :=
  (exec C A P hp (x.comap g) hw hbeta hhalf hf hnn hS hM hfit).rename hg

end MnLoopW

end ShortestVectorLIP.WordRAM.KL90W
