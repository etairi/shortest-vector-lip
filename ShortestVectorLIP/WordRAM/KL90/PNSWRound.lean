import ShortestVectorLIP.WordRAM.KL90.PNSWLoopCost
import ShortestVectorLIP.WordRAM.KL90.PNSWMoved
import ShortestVectorLIP.WordRAM.KL90.ActionW2

/-!
# [KL90] stage W4 on the word RAM: one round of Luks's simplicity test

One round (`Algorithm/KL90/PNSRound.lean`, `pnsRound`, Luk87, Problem 5.2): Step 1 runs TEST_ACTION
on the orbit of the first moved point `x₁`; if it passes and the orbit has at least two points,
Steps 2–7 (`pnsRest O m T₁`) run on the images `T₁ = T.map (primAct …)` of the generators on the
blocks of a minimal block system, and a normal subgroup found there is pulled back by straight-line
programs (`liftRound`: `N.map (slpMap O T₁ T)`). This file gives the word-RAM program of a round for
a TEST_ACTION code `A` at points (`TestActCode O finRep unitCtxRep (fun _ => eqRel)`), a code `Rs`
of Steps 2–7 (`PnsRestCode O`) and a membership code `C`, and its instance of `PnsRoundCode O`. No
result of the paper is proved here.

## The register file (`24 + K A Rs C` registers)

Own registers `pT 0, nn 1, beta 2, half 3, frontier 4, tag 5, deg 6, res 7, one 8, zero 9, x1 10,
px 11, tg 12, dg 13, pN 14, g2 15, pI 16, kd 17`, and one bank at `24` shared (at different times)
by `MovedPtW`, the TEST_ACTION code `A`, the code `Rs` and `SLPMapListW C`.

## The program (`PnsRoundW.code A Rs C`)

`MovedPtW` (`x1 = movedVal T`); `x1 = n` → tag `0`. Otherwise the point cell `[x1]` at the frontier,
TEST_ACTION (`thr = fuel = n`); a decisive outcome is copied; on `pass` with `g2 = 1` the part
`restPart`: `Rs` on the images (degree `dg`, threshold `n`), then for tag `1` `SLPMapListW C` on the
images, `T` and the list (`liftRound`); otherwise tag `0`.

## Main results

* `PnsRoundW.rest_exec`: the part after a passed Step 1 computes `liftRound O T T₁ (pnsRest O m T₁)`.
* `PnsRoundW.exec`: the round computes `pnsRound O T` (`RoundOutAt`) within `time A Rs C m |T|`.
* `PnsRoundW.roundCode A Rs C : PnsRoundCode O`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F: the cases of a round -/

section LevelF

variable {O : MembershipOracle} {m : ℕ} {T : List (Equiv.Perm (Fin m))}

theorem pnsRound_of_movedPt_none (h : movedPt T = none) : pnsRound O T = .simple := by
  simp only [pnsRound, h]

theorem pnsRound_of_normal {x : Fin m} {N : List (Equiv.Perm (Fin m))} (h : movedPt T = some x)
    (ht : testAction O m eqRel T x m = .normal N) : pnsRound O T = .normal N := by
  simp only [pnsRound, h, ht]

theorem pnsRound_of_smaller {x : Fin m} {k' : ℕ} {U : List (Equiv.Perm (Fin k'))}
    (h : movedPt T = some x) (ht : testAction O m eqRel T x m = .smaller k' U) :
    pnsRound O T = .smaller k' U := by
  simp only [pnsRound, h, ht]

theorem pnsRound_of_pass {x : Fin m} (h : movedPt T = some x)
    (ht : testAction O m eqRel T x m = .pass) (h2 : 2 ≤ (orbitPts (eqRel (X := Fin m)) T [x] m).length) :
    pnsRound O T = liftRound O T (T.map (primAct eqRel T x m (Nat.lt_of_lt_of_le Nat.zero_lt_two h2)))
      (pnsRest O m (T.map (primAct eqRel T x m (Nat.lt_of_lt_of_le Nat.zero_lt_two h2)))) := by
  simp only [pnsRound, h, ht, dite_eq_left h2]

theorem pnsRound_of_pass_lt {x : Fin m} (h : movedPt T = some x)
    (ht : testAction O m eqRel T x m = .pass)
    (h2 : ¬2 ≤ (orbitPts (eqRel (X := Fin m)) T [x] m).length) : pnsRound O T = .simple := by
  simp only [pnsRound, h, ht, dite_eq_right h2]

/-- The value of `movedPt` as a word is below the degree exactly for `some`. -/
theorem movedVal_some {x : Fin m} (h : movedPt T = some x) : movedVal T = x := by
  simp only [movedVal, h, Option.elim_some]

theorem movedVal_none (h : movedPt T = none) : movedVal T = m := by
  simp only [movedVal, h, Option.elim_none]

end LevelF

namespace PnsRoundW

variable {O : MembershipOracle}

/-- The TEST_ACTION codes at points. -/
abbrev PtTestCode (O : MembershipOracle) : Type :=
  TestActCode O finRep unitCtxRep (fun _ => KL90.eqRel)

/-- The size of the shared bank. -/
abbrev K (A : PtTestCode O) (Rs : PnsRestCode O) (C : MembershipCode O) : ℕ :=
  max (max A.r Rs.r) (16 + SLPMapListW.bk C)

section Banks

variable {A : PtTestCode O} {Rs : PnsRestCode O} {C : MembershipCode O}

theorem le_K_a : A.r ≤ K A Rs C := le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_K_s : Rs.r ≤ K A Rs C := le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_K_l : 16 + SLPMapListW.bk C ≤ K A Rs C := le_max_right _ _
theorem le_K_m : 16 ≤ K A Rs C := le_trans (by omega) (le_K_l (A := A) (Rs := Rs) (C := C))

end Banks

variable (A : PtTestCode O) (Rs : PnsRestCode O) (C : MembershipCode O)

/-- The bank of the TEST_ACTION code. -/
def aB (j : Fin A.r) : Fin (24 + K A Rs C) :=
  ⟨24 + j.val, by have := j.2; have := le_K_a (A := A) (Rs := Rs) (C := C); omega⟩
/-- The bank of the code of Steps 2–7. -/
def sB (j : Fin Rs.r) : Fin (24 + K A Rs C) :=
  ⟨24 + j.val, by have := j.2; have := le_K_s (A := A) (Rs := Rs) (C := C); omega⟩
/-- The bank of `SLPMapListW`. -/
def lB (j : Fin (16 + SLPMapListW.bk C)) : Fin (24 + K A Rs C) :=
  ⟨24 + j.val, by have := j.2; have := le_K_l (A := A) (Rs := Rs) (C := C); omega⟩
/-- The bank of `MovedPtW`. -/
def mB (j : Fin 16) : Fin (24 + K A Rs C) :=
  ⟨24 + j.val, by have := j.2; have := le_K_m (A := A) (Rs := Rs) (C := C); omega⟩

theorem aB_injective : (aB A Rs C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [aB] at this; exact Fin.ext (by omega)
theorem sB_injective : (sB A Rs C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sB] at this; exact Fin.ext (by omega)
theorem lB_injective : (lB A Rs C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [lB] at this; exact Fin.ext (by omega)
theorem mB_injective : (mB A Rs C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [mB] at this; exact Fin.ext (by omega)

theorem aB_ne (j : Fin A.r) (i : Fin (24 + K A Rs C)) (hi : i.val < 24) : aB A Rs C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [aB] at this; omega
theorem sB_ne (j : Fin Rs.r) (i : Fin (24 + K A Rs C)) (hi : i.val < 24) : sB A Rs C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [sB] at this; omega
theorem lB_ne (j : Fin (16 + SLPMapListW.bk C)) (i : Fin (24 + K A Rs C)) (hi : i.val < 24) :
    lB A Rs C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [lB] at this; omega
theorem mB_ne (j : Fin 16) (i : Fin (24 + K A Rs C)) (hi : i.val < 24) : mB A Rs C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [mB] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (24 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin (24 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (24 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (24 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (24 + M) := ⟨4, by omega⟩
/-- Output: the tag of the round. -/
abbrev tag : Fin (24 + M) := ⟨5, by omega⟩
/-- Output: the degree of a smaller action. -/
abbrev deg : Fin (24 + M) := ⟨6, by omega⟩
/-- Output: the list of the round. -/
abbrev res : Fin (24 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (24 + M) := ⟨8, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (24 + M) := ⟨9, by omega⟩
/-- The first moved point. -/
abbrev x1 : Fin (24 + M) := ⟨10, by omega⟩
/-- The cell of the start point. -/
abbrev px : Fin (24 + M) := ⟨11, by omega⟩
/-- A tag. -/
abbrev tg : Fin (24 + M) := ⟨12, by omega⟩
/-- The number of blocks. -/
abbrev dg : Fin (24 + M) := ⟨13, by omega⟩
/-- A list. -/
abbrev pN : Fin (24 + M) := ⟨14, by omega⟩
/-- The flag `[2 ≤ |orbit|]`. -/
abbrev g2 : Fin (24 + M) := ⟨15, by omega⟩
/-- The images on the blocks. -/
abbrev pI : Fin (24 + M) := ⟨16, by omega⟩
/-- The degree of a smaller action of Steps 2–7. -/
abbrev kd : Fin (24 + M) := ⟨17, by omega⟩

end Regs

section BRegs

variable {A : PtTestCode O} {Rs : PnsRestCode O} {C : MembershipCode O}

/-- Bank register `MovedPtW.pT`. -/
abbrev mT : Fin (24 + K A Rs C) := mB A Rs C MovedPtW.pT
/-- Bank register `MovedPtW.nn`. -/
abbrev mN : Fin (24 + K A Rs C) := mB A Rs C MovedPtW.nn
/-- Bank register `MovedPtW.res`. -/
abbrev mRes : Fin (24 + K A Rs C) := mB A Rs C MovedPtW.res
/-- Bank register `A.pS`. -/
abbrev aS : Fin (24 + K A Rs C) := aB A Rs C A.pS
/-- Bank register `A.pc`. -/
abbrev aC : Fin (24 + K A Rs C) := aB A Rs C A.pc
/-- Bank register `A.px`. -/
abbrev aX : Fin (24 + K A Rs C) := aB A Rs C A.px
/-- Bank register `A.nn`. -/
abbrev aN : Fin (24 + K A Rs C) := aB A Rs C A.nn
/-- Bank register `A.thr`. -/
abbrev aThr : Fin (24 + K A Rs C) := aB A Rs C A.thr
/-- Bank register `A.fl`. -/
abbrev aFl : Fin (24 + K A Rs C) := aB A Rs C A.fl
/-- Bank register `A.beta`. -/
abbrev aBeta : Fin (24 + K A Rs C) := aB A Rs C A.beta
/-- Bank register `A.half`. -/
abbrev aHalf : Fin (24 + K A Rs C) := aB A Rs C A.half
/-- Bank register `A.frontier`. -/
abbrev aFr : Fin (24 + K A Rs C) := aB A Rs C A.frontier
/-- Bank register `A.tag`. -/
abbrev aTag : Fin (24 + K A Rs C) := aB A Rs C A.tag
/-- Bank register `A.deg`. -/
abbrev aDeg : Fin (24 + K A Rs C) := aB A Rs C A.deg
/-- Bank register `A.res`. -/
abbrev aRes : Fin (24 + K A Rs C) := aB A Rs C A.res
/-- Bank register `A.g2`. -/
abbrev aG2 : Fin (24 + K A Rs C) := aB A Rs C A.g2
/-- Bank register `A.img`. -/
abbrev aImg : Fin (24 + K A Rs C) := aB A Rs C A.img
/-- Bank register `Rs.pT`. -/
abbrev sT : Fin (24 + K A Rs C) := sB A Rs C Rs.pT
/-- Bank register `Rs.nn`. -/
abbrev sN : Fin (24 + K A Rs C) := sB A Rs C Rs.nn
/-- Bank register `Rs.thr`. -/
abbrev sThr : Fin (24 + K A Rs C) := sB A Rs C Rs.thr
/-- Bank register `Rs.beta`. -/
abbrev sBeta : Fin (24 + K A Rs C) := sB A Rs C Rs.beta
/-- Bank register `Rs.half`. -/
abbrev sHalf : Fin (24 + K A Rs C) := sB A Rs C Rs.half
/-- Bank register `Rs.frontier`. -/
abbrev sFr : Fin (24 + K A Rs C) := sB A Rs C Rs.frontier
/-- Bank register `Rs.tag`. -/
abbrev sTag : Fin (24 + K A Rs C) := sB A Rs C Rs.tag
/-- Bank register `Rs.deg`. -/
abbrev sDeg : Fin (24 + K A Rs C) := sB A Rs C Rs.deg
/-- Bank register `Rs.res`. -/
abbrev sRes : Fin (24 + K A Rs C) := sB A Rs C Rs.res
/-- Bank register `SLPMapListW.pS`. -/
abbrev lS : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.pS
/-- Bank register `SLPMapListW.pT`. -/
abbrev lT : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.pT
/-- Bank register `SLPMapListW.pU`. -/
abbrev lU : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.pU
/-- Bank register `SLPMapListW.mm`. -/
abbrev lM : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.mm
/-- Bank register `SLPMapListW.beta`. -/
abbrev lBeta : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.beta
/-- Bank register `SLPMapListW.half`. -/
abbrev lHalf : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.half
/-- Bank register `SLPMapListW.frontier`. -/
abbrev lFr : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.frontier
/-- Bank register `SLPMapListW.res`. -/
abbrev lRes : Fin (24 + K A Rs C) := lB A Rs C SLPMapListW.res

end BRegs

/-! ### The program -/

/-- **After a passed Step 1**: Steps 2–7 on the images, and the pull-back of a normal subgroup. -/
def restPart : Code .standard (24 + K A Rs C) := ram[
  sT ← pI; sN ← dg; sThr ← nn; sBeta ← beta; sHalf ← half; sFr ← frontier;
  ⟪Rs.code.rename (sB A Rs C)⟫; tg ← sTag; kd ← sDeg; pN ← sRes; frontier ← sFr;
  if tg = one then [
    lS ← pI; lT ← pT; lU ← pN; lM ← nn; lBeta ← beta; lHalf ← half; lFr ← frontier;
    ⟪(SLPMapListW.program C).rename (lB A Rs C)⟫; res ← lRes; frontier ← lFr; tag ← one ]
  else [ tag ← tg; deg ← kd; res ← pN ] ]

/-- **One round** (`pnsRound O T`). -/
def code : Code .standard (24 + K A Rs C) := ram[
  one ← #1; zero ← #0; mT ← pT; mN ← nn; ⟪MovedPtW.program.rename (mB A Rs C)⟫; x1 ← mRes;
  if x1 = nn then [ tag ← zero ]
  else [
    px ← frontier; *px ← x1; frontier ← px + one;
    aS ← pT; aC ← px; aX ← px; aN ← nn; aThr ← nn; aFl ← nn; aBeta ← beta; aHalf ← half;
    aFr ← frontier;
    ⟪A.code.rename (aB A Rs C)⟫; tg ← aTag; dg ← aDeg; pN ← aRes; g2 ← aG2; pI ← aImg;
    frontier ← aFr;
    if tg = zero then [
      if g2 = one then [ ⟪restPart A Rs C⟫ ] else [ tag ← zero ] ]
    else [ tag ← tg; deg ← dg; res ← pN ] ] ]

/-- The list bound of a normal output of Steps 2–7 on `k` points. -/
abbrev nb (k : ℕ) : ℕ := (k + k * k) * (k + k * k)

/-- The instruction bound of `restPart` for images of degree `k`, the degree `m` and `s`
generators. -/
def restTime (k m s : ℕ) : ℕ :=
  Rs.time k s + SLPMapListW.time C k m s (nb k) + SLPMapListW.alloc C k m s (nb k) + 30

/-- The instruction bound of a round for degree `m` and `s` generators. -/
def time (m s : ℕ) : ℕ :=
  MovedPtW.time m s + A.time m s 0 0 m + restTime Rs C m m s + 60

theorem nb_mono {k k' : ℕ} (h : k ≤ k') : nb k ≤ nb k' := by
  have : k + k * k ≤ k' + k' * k' := Nat.add_le_add h (Nat.mul_le_mul h h)
  exact Nat.mul_le_mul this this

theorem restTime_mono {k k' m s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') :
    restTime Rs C k m s ≤ restTime Rs C k' m s' := by
  unfold restTime
  have h1 := Rs.time_mono hk hs
  have h2 : SLPMapListW.time C k m s (nb k) ≤ SLPMapListW.time C k' m s' (nb k') := by
    have e1 := PnsW.slpMapListTime_mono C (b := m) (s := s) hk (nb_mono hk)
    have e2 : SLPMapListW.time C k' m s (nb k') ≤ SLPMapListW.time C k' m s' (nb k') := by
      unfold SLPMapListW.time SLPMapListW.stepTime SLPMapW.time
      have := citedPolyBound_le_of_le C.c (show k' + s ≤ k' + s' by omega)
      have h3 : SLPEvalPerm.time m (citedPolyBound C.c (k' + s)) ≤
          SLPEvalPerm.time m (citedPolyBound C.c (k' + s')) := by
        unfold SLPEvalPerm.time
        have := Nat.mul_le_mul_right (SLPEvalPerm.bodyTime m + 2) this
        omega
      have := Nat.mul_le_mul_left (nb k') (show citedPolyBound C.c (k' + s) +
        SLPEvalPerm.time m (citedPolyBound C.c (k' + s)) + BlockW.restrTime m + 30 + 15 + 6 ≤
        citedPolyBound C.c (k' + s') + SLPEvalPerm.time m (citedPolyBound C.c (k' + s')) +
        BlockW.restrTime m + 30 + 15 + 6 by omega)
      omega
    omega
  have h3 : SLPMapListW.alloc C k m s (nb k) ≤ SLPMapListW.alloc C k' m s' (nb k') := by
    have e1 := PnsW.slpMapListAlloc_mono C (b := m) (s := s) hk (nb_mono hk)
    have e2 : SLPMapListW.alloc C k' m s (nb k') ≤ SLPMapListW.alloc C k' m s' (nb k') := by
      unfold SLPMapListW.alloc SLPMapW.alloc
      have := citedPolyBound_le_of_le C.c (show k' + s ≤ k' + s' by omega)
      have h3 : SLPEvalPerm.alloc m (citedPolyBound C.c (k' + s)) ≤
          SLPEvalPerm.alloc m (citedPolyBound C.c (k' + s')) := by
        unfold SLPEvalPerm.alloc
        have := Nat.mul_le_mul_right (m + 1) this
        omega
      have := Nat.mul_le_mul_left (nb k') (show citedPolyBound C.c (k' + s) + 1 +
        SLPEvalPerm.alloc m (citedPolyBound C.c (k' + s)) + (m + 1) ≤
        citedPolyBound C.c (k' + s') + 1 + SLPEvalPerm.alloc m (citedPolyBound C.c (k' + s')) +
        (m + 1) by omega)
      omega
    omega
  omega

/-- The register roles of the code of Steps 2–7 are distinct. -/
theorem restCode_roles_ne :
    Rs.pT ≠ Rs.nn ∧ Rs.pT ≠ Rs.thr ∧ Rs.pT ≠ Rs.beta ∧ Rs.pT ≠ Rs.half ∧ Rs.pT ≠ Rs.frontier ∧
    Rs.nn ≠ Rs.thr ∧ Rs.nn ≠ Rs.beta ∧ Rs.nn ≠ Rs.half ∧ Rs.nn ≠ Rs.frontier ∧
    Rs.thr ≠ Rs.beta ∧ Rs.thr ≠ Rs.half ∧ Rs.thr ≠ Rs.frontier ∧ Rs.beta ≠ Rs.half ∧
    Rs.beta ≠ Rs.frontier ∧ Rs.half ≠ Rs.frontier := by
  have h := Rs.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 8000000 in
/-- **After a passed Step 1.** With the images `T₁` (degree `k` in `dg`) at `pI` and the
generators `T` (degree `m` in `nn`) at `pT`, the part computes `liftRound O T T₁ (pnsRest O m T₁)`
(`RoundOutAt`) within `restTime Rs C k m |T|` instructions. -/
theorem rest_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (24 + K A Rs C)) {m k f : ℕ}
    {T : List (Equiv.Perm (Fin m))} {T₁ : List (Equiv.Perm (Fin k))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = m) (hdg : x.regs dg = k) (hone : x.regs one = 1)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hT₁ : PermListAt w x.mem (x.regs pI) T₁ f)
    (hlen : T₁.length = T.length) (hfit : Fits w (f + restTime Rs C k m T.length)) :
    ∃ y, ExecWithin w (restPart A Rs C) x y (restTime Rs C k m T.length) ∧
      RoundOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res)
        (liftRound O T T₁ (pnsRest O m T₁)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + restTime Rs C k m T.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (24 + K A Rs C), q.val < 24 → q ≠ tag → q ≠ deg → q ≠ res → q ≠ frontier →
        q ≠ tg → q ≠ kd → q ≠ pN → y.regs q = x.regs q := by
  have hrT : restTime Rs C k m T.length = Rs.time k T.length +
      SLPMapListW.time C k m T.length (nb k) + SLPMapListW.alloc C k m T.length (nb k) + 30 := rfl
  rw [hrT] at hfit ⊢
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := restCode_roles_ne Rs
  have hSi := sB_injective A Rs C
  have l1 : sT (A := A) (Rs := Rs) (C := C) ≠ sN := fun e => d1 (hSi e)
  have l2 : sT (A := A) (Rs := Rs) (C := C) ≠ sThr := fun e => d2 (hSi e)
  have l3 : sT (A := A) (Rs := Rs) (C := C) ≠ sBeta := fun e => d3 (hSi e)
  have l4 : sT (A := A) (Rs := Rs) (C := C) ≠ sHalf := fun e => d4 (hSi e)
  have l5 : sT (A := A) (Rs := Rs) (C := C) ≠ sFr := fun e => d5 (hSi e)
  have l6 : sN (A := A) (Rs := Rs) (C := C) ≠ sThr := fun e => d6 (hSi e)
  have l7 : sN (A := A) (Rs := Rs) (C := C) ≠ sBeta := fun e => d7 (hSi e)
  have l8 : sN (A := A) (Rs := Rs) (C := C) ≠ sHalf := fun e => d8 (hSi e)
  have l9 : sN (A := A) (Rs := Rs) (C := C) ≠ sFr := fun e => d9 (hSi e)
  have l10 : sThr (A := A) (Rs := Rs) (C := C) ≠ sBeta := fun e => d10 (hSi e)
  have l11 : sThr (A := A) (Rs := Rs) (C := C) ≠ sHalf := fun e => d11 (hSi e)
  have l12 : sThr (A := A) (Rs := Rs) (C := C) ≠ sFr := fun e => d12 (hSi e)
  have l13 : sBeta (A := A) (Rs := Rs) (C := C) ≠ sHalf := fun e => d13 (hSi e)
  have l14 : sBeta (A := A) (Rs := Rs) (C := C) ≠ sFr := fun e => d14 (hSi e)
  have l15 : sHalf (A := A) (Rs := Rs) (C := C) ≠ sFr := fun e => d15 (hSi e)
  have o1 : ∀ j, sB A Rs C j ≠ pI := fun j => sB_ne A Rs C j _ (by simp)
  have o2 : ∀ j, sB A Rs C j ≠ dg := fun j => sB_ne A Rs C j _ (by simp)
  have o3 : ∀ j, sB A Rs C j ≠ nn := fun j => sB_ne A Rs C j _ (by simp)
  have o4 : ∀ j, sB A Rs C j ≠ beta := fun j => sB_ne A Rs C j _ (by simp)
  have o5 : ∀ j, sB A Rs C j ≠ half := fun j => sB_ne A Rs C j _ (by simp)
  have o6 : ∀ j, sB A Rs C j ≠ frontier := fun j => sB_ne A Rs C j _ (by simp)
  obtain ⟨PI, hPI⟩ : ∃ v, x.regs pI = v := ⟨_, rfl⟩
  rw [hPI] at hT₁
  unfold restPart
  refine WP.exists_execWithin ?_
  wram_exec [hPI, hdg, hnn, hbeta, hhalf, hf]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = x.mem := by subst hy₂; rfl
  have k₂ : ∀ q : Fin (24 + K A Rs C), q.val < 24 → y₂.regs q = x.regs q := by
    intro q hq
    have : ∀ j, sB A Rs C j ≠ q := fun j => sB_ne A Rs C j q hq
    subst hy₂; wram_simp
  have hfit₂ : Fits w (f + Rs.time k T₁.length) := hfit.of_le (by rw [hlen]; omega)
  obtain ⟨y₃, hy₃, hout₃, hlo₃, hhi₃, hmem₃, -, hframe₃⟩ :=
    Rs.exec_rename hSi y₂ hw (h := m)
      (by show y₂.regs sBeta = radix w; subst hy₂; wram_simp [hbeta])
      (by show y₂.regs sHalf = w / 2; subst hy₂; wram_simp [hhalf])
      (by show y₂.regs sFr = f; subst hy₂; wram_simp [hf])
      (by show y₂.regs sN = k; subst hy₂; wram_simp [hdg])
      (by show y₂.regs sThr = m; subst hy₂; wram_simp [hnn])
      (by show PermListAt w y₂.mem (y₂.regs sT) T₁ f; rw [em₂]; subst hy₂
          wram_simp [hPI]; exact hT₁)
      hfit₂
  refine WP.of_execWithin hy₃ ?_
  have r₃ : ∀ q : Fin (24 + K A Rs C), q.val < 24 → y₃.regs q = x.regs q := fun q hq =>
    (hframe₃ q fun j => sB_ne A Rs C j q hq).trans (k₂ q hq)
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₃.regs sFr = v := ⟨_, rfl⟩
  have hlo₃' : f ≤ F₂ := by rw [← hF₂]; exact hlo₃
  have hhi₃' : F₂ ≤ f + Rs.time k T₁.length := by rw [← hF₂]; exact hhi₃
  have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  obtain ⟨TG, hTG⟩ : ∃ v, y₃.regs sTag = v := ⟨_, rfl⟩
  obtain ⟨DG, hDG⟩ : ∃ v, y₃.regs sDeg = v := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ v, y₃.regs sRes = v := ⟨_, rfl⟩
  have hout₃' : RoundOutAt w y₃.mem TG DG PN (pnsRest O m T₁) F₂ := by
    rw [← hTG, ← hDG, ← hPN, ← hF₂]; exact hout₃
  have y₃one : y₃.regs one = 1 := (r₃ one (by simp)).trans hone
  have hRt : Rs.time k T₁.length = Rs.time k T.length := by rw [hlen]
  rw [hlen] at hhi₃'
  cases hr : pnsRest O m T₁ with
  | simple =>
    rw [hr] at hout₃'
    have hTG0 : TG = 0 := hout₃'
    wram_exec [hTG, hDG, hPN, hF₂, hTG0, y₃one]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact m₃ a ha,
      fun q hq e1 e2 e3 e4 e5 e6 e7 => ?_⟩
    · wram_simp
      rfl
    · wram_simp
      exact r₃ q hq
  | smaller k' U =>
    rw [hr] at hout₃'
    obtain ⟨hTG2, hDGk, hU₃⟩ := hout₃'
    wram_exec [hTG, hDG, hPN, hF₂, hTG2, y₃one]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact m₃ a ha,
      fun q hq e1 e2 e3 e4 e5 e6 e7 => ?_⟩
    · wram_simp
      exact ⟨rfl, hDGk, hU₃⟩
    · wram_simp
      exact r₃ q hq
  | normal N =>
    rw [hr] at hout₃'
    obtain ⟨hTG1, hN₃⟩ := hout₃'
    have hNl : N.length ≤ nb k := length_pnsRest_normal_le hr
    have hE1 : SLPMapListW.time C k m T₁.length N.length ≤
        SLPMapListW.time C k m T.length (nb k) := by
      rw [hlen]; exact PnsW.slpMapListTime_mono C le_rfl hNl
    have hE2 : SLPMapListW.alloc C k m T₁.length N.length ≤
        SLPMapListW.alloc C k m T.length (nb k) := by
      rw [hlen]; exact PnsW.slpMapListAlloc_mono C le_rfl hNl
    have hLi := lB_injective A Rs C
    have lne : ∀ i j : Fin (16 + SLPMapListW.bk C), i.val ≠ j.val →
        lB A Rs C i ≠ lB A Rs C j := fun i j h e => h (congrArg Fin.val (hLi e))
    have b1 : lS (A := A) (Rs := Rs) (C := C) ≠ lT := lne _ _ (by simp)
    have b2 : lS (A := A) (Rs := Rs) (C := C) ≠ lU := lne _ _ (by simp)
    have b3 : lS (A := A) (Rs := Rs) (C := C) ≠ lM := lne _ _ (by simp)
    have b4 : lS (A := A) (Rs := Rs) (C := C) ≠ lBeta := lne _ _ (by simp)
    have b5 : lS (A := A) (Rs := Rs) (C := C) ≠ lHalf := lne _ _ (by simp)
    have b6 : lS (A := A) (Rs := Rs) (C := C) ≠ lFr := lne _ _ (by simp)
    have b7 : lT (A := A) (Rs := Rs) (C := C) ≠ lU := lne _ _ (by simp)
    have b8 : lT (A := A) (Rs := Rs) (C := C) ≠ lM := lne _ _ (by simp)
    have b9 : lT (A := A) (Rs := Rs) (C := C) ≠ lBeta := lne _ _ (by simp)
    have b10 : lT (A := A) (Rs := Rs) (C := C) ≠ lHalf := lne _ _ (by simp)
    have b11 : lT (A := A) (Rs := Rs) (C := C) ≠ lFr := lne _ _ (by simp)
    have b12 : lU (A := A) (Rs := Rs) (C := C) ≠ lM := lne _ _ (by simp)
    have b13 : lU (A := A) (Rs := Rs) (C := C) ≠ lBeta := lne _ _ (by simp)
    have b14 : lU (A := A) (Rs := Rs) (C := C) ≠ lHalf := lne _ _ (by simp)
    have b15 : lU (A := A) (Rs := Rs) (C := C) ≠ lFr := lne _ _ (by simp)
    have b16 : lM (A := A) (Rs := Rs) (C := C) ≠ lBeta := lne _ _ (by simp)
    have b17 : lM (A := A) (Rs := Rs) (C := C) ≠ lHalf := lne _ _ (by simp)
    have b18 : lM (A := A) (Rs := Rs) (C := C) ≠ lFr := lne _ _ (by simp)
    have b19 : lBeta (A := A) (Rs := Rs) (C := C) ≠ lHalf := lne _ _ (by simp)
    have b20 : lBeta (A := A) (Rs := Rs) (C := C) ≠ lFr := lne _ _ (by simp)
    have b21 : lHalf (A := A) (Rs := Rs) (C := C) ≠ lFr := lne _ _ (by simp)
    have p1 : ∀ j, lB A Rs C j ≠ pI := fun j => lB_ne A Rs C j _ (by simp)
    have p2 : ∀ j, lB A Rs C j ≠ pT := fun j => lB_ne A Rs C j _ (by simp)
    have p3 : ∀ j, lB A Rs C j ≠ pN := fun j => lB_ne A Rs C j _ (by simp)
    have p4 : ∀ j, lB A Rs C j ≠ nn := fun j => lB_ne A Rs C j _ (by simp)
    have p5 : ∀ j, lB A Rs C j ≠ beta := fun j => lB_ne A Rs C j _ (by simp)
    have p6 : ∀ j, lB A Rs C j ≠ half := fun j => lB_ne A Rs C j _ (by simp)
    have p7 : ∀ j, lB A Rs C j ≠ frontier := fun j => lB_ne A Rs C j _ (by simp)
    have p8 : ∀ j, lB A Rs C j ≠ one := fun j => lB_ne A Rs C j _ (by simp)
    have p9 : ∀ j, lB A Rs C j ≠ tg := fun j => lB_ne A Rs C j _ (by simp)
    wram_exec [hTG, hDG, hPN, hF₂, hTG1, y₃one]
    refine WP.name fun y₄ hy₄ => ?_
    have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
    have hT₄ : PermListAt w y₄.mem (x.regs pT) T F₂ := by
      rw [em₄]; exact (hT.mono_mem m₃).mono hlo₃'
    have hT₁₄ : PermListAt w y₄.mem PI T₁ F₂ := by rw [em₄]; exact (hT₁.mono_mem m₃).mono hlo₃'
    have hcall := SLPMapListW.exec C hw (y₄.comap (lB A Rs C)) (a := k) (b := m) (f := F₂)
        (S := T₁) (T := T) (U := N)
        (by show y₄.regs lFr = F₂; subst hy₄; wram_simp [hF₂])
        (by show y₄.regs lM = m; subst hy₄; wram_simp [r₃ nn (by simp), hnn])
        (by show y₄.regs lBeta = radix w; subst hy₄; wram_simp [r₃ beta (by simp), hbeta])
        (by show y₄.regs lHalf = w / 2; subst hy₄; wram_simp [r₃ half (by simp), hhalf])
        (by show PermListAt w y₄.mem (y₄.regs lS) T₁ F₂; subst hy₄
            wram_simp [r₃ pI (by simp), hPI]; exact hT₁₄)
        (by show PermListAt w y₄.mem (y₄.regs lT) T F₂; subst hy₄
            wram_simp [r₃ pT (by simp)]; exact hT₄)
        (by show PermListAt w y₄.mem (y₄.regs lU) N F₂; rw [em₄]; subst hy₄
            wram_simp [hPN]; exact hN₃)
        (hfit.of_le (by omega))
    wram_call hcall renamed hLi with y₅ ⟨⟨hres₅, hL₅, hfr₅, hmem₅, -, -, -, -, -, -⟩, hout₅⟩
    have k₅ : ∀ q : Fin (24 + K A Rs C), q.val < 24 → y₅.regs q = y₄.regs q := fun q hq =>
      hout₅ q fun j => lB_ne A Rs C j q hq
    obtain ⟨F₃, hF₃⟩ : ∃ v, y₅.regs lFr = v := ⟨_, rfl⟩
    have hres₅' : y₅.regs lRes = F₂ := hres₅
    have hL₅' : PermListAt w y₅.mem F₂ (N.map (slpMap O T₁ T)) F₃ := by rw [← hF₃]; exact hL₅
    have hfr₅' : F₃ ≤ F₂ + SLPMapListW.alloc C k m T₁.length N.length := by
      rw [← hF₃]; exact hfr₅
    have hlo₅ := hL₅'.1
    have y₄one : y₄.regs one = 1 := by subst hy₄; wram_simp [y₃one]
    wram_exec [hres₅', hF₃, k₅ one (by simp), y₄one]
    have m₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
      rw [hmem₅ a (by omega), em₄, m₃ a ha]
    refine ⟨?_, ?_, ?_, fun a ha => ?_, fun q hq e1 e2 e3 e4 e5 e6 e7 => ?_⟩
    · wram_simp
      exact ⟨rfl, hL₅'⟩
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; exact m₅ a ha
    · wram_simp
      rw [k₅ q hq]
      subst hy₄; wram_simp
      exact r₃ q hq

/-- The register roles of the TEST_ACTION code read by the round are distinct. -/
theorem testCode_roles_ne :
    A.pS ≠ A.pc ∧
    A.pS ≠ A.px ∧
    A.pS ≠ A.nn ∧
    A.pS ≠ A.thr ∧
    A.pS ≠ A.fl ∧
    A.pS ≠ A.beta ∧
    A.pS ≠ A.half ∧
    A.pS ≠ A.frontier ∧
    A.pc ≠ A.px ∧
    A.pc ≠ A.nn ∧
    A.pc ≠ A.thr ∧
    A.pc ≠ A.fl ∧
    A.pc ≠ A.beta ∧
    A.pc ≠ A.half ∧
    A.pc ≠ A.frontier ∧
    A.px ≠ A.nn ∧
    A.px ≠ A.thr ∧
    A.px ≠ A.fl ∧
    A.px ≠ A.beta ∧
    A.px ≠ A.half ∧
    A.px ≠ A.frontier ∧
    A.nn ≠ A.thr ∧
    A.nn ≠ A.fl ∧
    A.nn ≠ A.beta ∧
    A.nn ≠ A.half ∧
    A.nn ≠ A.frontier ∧
    A.thr ≠ A.fl ∧
    A.thr ≠ A.beta ∧
    A.thr ≠ A.half ∧
    A.thr ≠ A.frontier ∧
    A.fl ≠ A.beta ∧
    A.fl ≠ A.half ∧
    A.fl ≠ A.frontier ∧
    A.beta ≠ A.half ∧
    A.beta ≠ A.frontier ∧
    A.half ≠ A.frontier := by
  have h := A.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 16000000 in
/-- **One round on the word RAM.** With generators `T` (`PermListAt`, degree `m` in `nn`) at `pT`
below the frontier `f`, `radix w` and `w / 2` in `beta`, `half`, the program computes
`pnsRound O T` (`RoundOutAt`) within `time A Rs C m |T|` instructions, in the shape of
`PnsRoundCode.exec`. -/
theorem exec {w : ℕ} (x : Data (24 + K A Rs C)) {m f : ℕ} {T : List (Equiv.Perm (Fin m))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = m) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + time A Rs C m T.length)) :
    CitedRun w (code A Rs C) x frontier [pT, nn, beta, half] f (time A Rs C m T.length)
      fun y => RoundOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (pnsRound O T)
        (y.regs frontier) := by
  have htime : time A Rs C m T.length = MovedPtW.time m T.length + A.time m T.length 0 0 m +
      restTime Rs C m m T.length + 60 := rfl
  rw [htime] at hfit ⊢
  have hmc : m * T.length = T.length * m := Nat.mul_comm _ _
  have hmv : MovedPtW.time m T.length = T.length * m * 17 + 10 := rfl
  have hTf := hT.1
  have f0 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  obtain ⟨PT, hPT⟩ : ∃ v, x.regs pT = v := ⟨_, rfl⟩
  rw [hPT] at hT
  obtain DS := testCode_roles_ne A
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35⟩ := DS
  have hAi := aB_injective A Rs C
  have a0 : aS (A := A) (Rs := Rs) (C := C) ≠ aC := fun e => d0 (hAi e)
  have a1 : aS (A := A) (Rs := Rs) (C := C) ≠ aX := fun e => d1 (hAi e)
  have a2 : aS (A := A) (Rs := Rs) (C := C) ≠ aN := fun e => d2 (hAi e)
  have a3 : aS (A := A) (Rs := Rs) (C := C) ≠ aThr := fun e => d3 (hAi e)
  have a4 : aS (A := A) (Rs := Rs) (C := C) ≠ aFl := fun e => d4 (hAi e)
  have a5 : aS (A := A) (Rs := Rs) (C := C) ≠ aBeta := fun e => d5 (hAi e)
  have a6 : aS (A := A) (Rs := Rs) (C := C) ≠ aHalf := fun e => d6 (hAi e)
  have a7 : aS (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d7 (hAi e)
  have a8 : aC (A := A) (Rs := Rs) (C := C) ≠ aX := fun e => d8 (hAi e)
  have a9 : aC (A := A) (Rs := Rs) (C := C) ≠ aN := fun e => d9 (hAi e)
  have a10 : aC (A := A) (Rs := Rs) (C := C) ≠ aThr := fun e => d10 (hAi e)
  have a11 : aC (A := A) (Rs := Rs) (C := C) ≠ aFl := fun e => d11 (hAi e)
  have a12 : aC (A := A) (Rs := Rs) (C := C) ≠ aBeta := fun e => d12 (hAi e)
  have a13 : aC (A := A) (Rs := Rs) (C := C) ≠ aHalf := fun e => d13 (hAi e)
  have a14 : aC (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d14 (hAi e)
  have a15 : aX (A := A) (Rs := Rs) (C := C) ≠ aN := fun e => d15 (hAi e)
  have a16 : aX (A := A) (Rs := Rs) (C := C) ≠ aThr := fun e => d16 (hAi e)
  have a17 : aX (A := A) (Rs := Rs) (C := C) ≠ aFl := fun e => d17 (hAi e)
  have a18 : aX (A := A) (Rs := Rs) (C := C) ≠ aBeta := fun e => d18 (hAi e)
  have a19 : aX (A := A) (Rs := Rs) (C := C) ≠ aHalf := fun e => d19 (hAi e)
  have a20 : aX (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d20 (hAi e)
  have a21 : aN (A := A) (Rs := Rs) (C := C) ≠ aThr := fun e => d21 (hAi e)
  have a22 : aN (A := A) (Rs := Rs) (C := C) ≠ aFl := fun e => d22 (hAi e)
  have a23 : aN (A := A) (Rs := Rs) (C := C) ≠ aBeta := fun e => d23 (hAi e)
  have a24 : aN (A := A) (Rs := Rs) (C := C) ≠ aHalf := fun e => d24 (hAi e)
  have a25 : aN (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d25 (hAi e)
  have a26 : aThr (A := A) (Rs := Rs) (C := C) ≠ aFl := fun e => d26 (hAi e)
  have a27 : aThr (A := A) (Rs := Rs) (C := C) ≠ aBeta := fun e => d27 (hAi e)
  have a28 : aThr (A := A) (Rs := Rs) (C := C) ≠ aHalf := fun e => d28 (hAi e)
  have a29 : aThr (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d29 (hAi e)
  have a30 : aFl (A := A) (Rs := Rs) (C := C) ≠ aBeta := fun e => d30 (hAi e)
  have a31 : aFl (A := A) (Rs := Rs) (C := C) ≠ aHalf := fun e => d31 (hAi e)
  have a32 : aFl (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d32 (hAi e)
  have a33 : aBeta (A := A) (Rs := Rs) (C := C) ≠ aHalf := fun e => d33 (hAi e)
  have a34 : aBeta (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d34 (hAi e)
  have a35 : aHalf (A := A) (Rs := Rs) (C := C) ≠ aFr := fun e => d35 (hAi e)
  have oa0 : ∀ j, aB A Rs C j ≠ pT := fun j => aB_ne A Rs C j _ (by simp)
  have oa1 : ∀ j, aB A Rs C j ≠ nn := fun j => aB_ne A Rs C j _ (by simp)
  have oa2 : ∀ j, aB A Rs C j ≠ beta := fun j => aB_ne A Rs C j _ (by simp)
  have oa3 : ∀ j, aB A Rs C j ≠ half := fun j => aB_ne A Rs C j _ (by simp)
  have oa4 : ∀ j, aB A Rs C j ≠ frontier := fun j => aB_ne A Rs C j _ (by simp)
  have oa5 : ∀ j, aB A Rs C j ≠ tag := fun j => aB_ne A Rs C j _ (by simp)
  have oa6 : ∀ j, aB A Rs C j ≠ deg := fun j => aB_ne A Rs C j _ (by simp)
  have oa7 : ∀ j, aB A Rs C j ≠ res := fun j => aB_ne A Rs C j _ (by simp)
  have oa8 : ∀ j, aB A Rs C j ≠ one := fun j => aB_ne A Rs C j _ (by simp)
  have oa9 : ∀ j, aB A Rs C j ≠ zero := fun j => aB_ne A Rs C j _ (by simp)
  have oa10 : ∀ j, aB A Rs C j ≠ x1 := fun j => aB_ne A Rs C j _ (by simp)
  have oa11 : ∀ j, aB A Rs C j ≠ px := fun j => aB_ne A Rs C j _ (by simp)
  have oa12 : ∀ j, aB A Rs C j ≠ tg := fun j => aB_ne A Rs C j _ (by simp)
  have oa13 : ∀ j, aB A Rs C j ≠ dg := fun j => aB_ne A Rs C j _ (by simp)
  have oa14 : ∀ j, aB A Rs C j ≠ pN := fun j => aB_ne A Rs C j _ (by simp)
  have oa15 : ∀ j, aB A Rs C j ≠ g2 := fun j => aB_ne A Rs C j _ (by simp)
  have oa16 : ∀ j, aB A Rs C j ≠ pI := fun j => aB_ne A Rs C j _ (by simp)
  have oa17 : ∀ j, aB A Rs C j ≠ kd := fun j => aB_ne A Rs C j _ (by simp)
  have om0 : ∀ j, mB A Rs C j ≠ pT := fun j => mB_ne A Rs C j _ (by simp)
  have om1 : ∀ j, mB A Rs C j ≠ nn := fun j => mB_ne A Rs C j _ (by simp)
  have om2 : ∀ j, mB A Rs C j ≠ beta := fun j => mB_ne A Rs C j _ (by simp)
  have om3 : ∀ j, mB A Rs C j ≠ half := fun j => mB_ne A Rs C j _ (by simp)
  have om4 : ∀ j, mB A Rs C j ≠ frontier := fun j => mB_ne A Rs C j _ (by simp)
  have om5 : ∀ j, mB A Rs C j ≠ tag := fun j => mB_ne A Rs C j _ (by simp)
  have om6 : ∀ j, mB A Rs C j ≠ deg := fun j => mB_ne A Rs C j _ (by simp)
  have om7 : ∀ j, mB A Rs C j ≠ res := fun j => mB_ne A Rs C j _ (by simp)
  have om8 : ∀ j, mB A Rs C j ≠ one := fun j => mB_ne A Rs C j _ (by simp)
  have om9 : ∀ j, mB A Rs C j ≠ zero := fun j => mB_ne A Rs C j _ (by simp)
  have om10 : ∀ j, mB A Rs C j ≠ x1 := fun j => mB_ne A Rs C j _ (by simp)
  have om11 : ∀ j, mB A Rs C j ≠ px := fun j => mB_ne A Rs C j _ (by simp)
  have om12 : ∀ j, mB A Rs C j ≠ tg := fun j => mB_ne A Rs C j _ (by simp)
  have om13 : ∀ j, mB A Rs C j ≠ dg := fun j => mB_ne A Rs C j _ (by simp)
  have om14 : ∀ j, mB A Rs C j ≠ pN := fun j => mB_ne A Rs C j _ (by simp)
  have om15 : ∀ j, mB A Rs C j ≠ g2 := fun j => mB_ne A Rs C j _ (by simp)
  have om16 : ∀ j, mB A Rs C j ≠ pI := fun j => mB_ne A Rs C j _ (by simp)
  have om17 : ∀ j, mB A Rs C j ≠ kd := fun j => mB_ne A Rs C j _ (by simp)
  have hMi := mB_injective A Rs C
  have mm1 : mT (A := A) (Rs := Rs) (C := C) ≠ mN := fun e => by
    have := congrArg Fin.val (hMi e); simp at this
  unfold CitedRun code
  refine WP.exists_execWithin ?_
  wram_exec [hPT, hnn]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin (24 + K A Rs C), q.val < 24 → q ≠ one → q ≠ zero →
      y₁.regs q = x.regs q := by
    intro q hq e1 e2
    have : ∀ j, mB A Rs C j ≠ q := fun j => mB_ne A Rs C j q hq
    subst hy₁; wram_simp
  have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp
  have y₁zero : y₁.regs zero = 0 := by subst hy₁; wram_simp
  wram_call (MovedPtW.exec (y₁.comap (mB A Rs C)) (n := m) (f := f) (T := T)
      (by show PermListAt w y₁.mem (y₁.regs mT) T f; rw [em₁]; subst hy₁; wram_simp [hPT]
          exact hT)
      (by show y₁.regs mN = m; subst hy₁; wram_simp [hnn])
      (hfit.of_le (by omega)))
    renamed hMi with y₂ ⟨⟨hres₂, hmem₂, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (24 + K A Rs C), q.val < 24 → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q fun j => mB_ne A Rs C j q hq
  have em₂ : y₂.mem = x.mem := by rw [hmem₂, em₁]
  have hres₂' : y₂.regs mRes = movedVal T := hres₂
  have y₂nn : y₂.regs nn = m := by rw [k₂ nn (by simp), k₁ nn (by simp) (by simp) (by simp), hnn]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), y₁one]
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp), y₁zero]
  have y₂fr : y₂.regs frontier = f := by
    rw [k₂ frontier (by simp), k₁ frontier (by simp) (by simp) (by simp), hf]
  have y₂keep : ∀ q : Fin (24 + K A Rs C), q.val < 24 → q ≠ one → q ≠ zero →
      y₂.regs q = x.regs q := fun q hq e1 e2 => (k₂ q hq).trans (k₁ q hq e1 e2)
  cases hmp : movedPt T with
  | none =>
    rw [movedVal_none hmp] at hres₂'
    wram_exec [hres₂', y₂nn, y₂zero]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; rw [em₂],
      fun q hq => ?_⟩
    · rw [pnsRound_of_movedPt_none hmp]
      wram_simp
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> wram_simp <;>
        exact y₂keep _ (by simp) (by simp) (by simp)
  | some x₀ =>
    rw [movedVal_some hmp] at hres₂'
    have hx₀ : (x₀ : ℕ) ≠ m := by have := x₀.2; omega
    wram_exec [hres₂', y₂nn, hx₀, y₂fr, y₂one]
    refine WP.name fun y₃ hy₃ => ?_
    have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
      have : a ≠ f := by omega
      subst hy₃; wram_simp; rw [em₂]
    have v₃ : y₃.mem f = x₀ := by subst hy₃; wram_simp [hres₂']
    have y₃keep : ∀ q : Fin (24 + K A Rs C), q.val < 24 → q ≠ one → q ≠ zero → q ≠ x1 →
        q ≠ px → q ≠ frontier → y₃.regs q = x.regs q := by
      intro q hq e1 e2 e3 e4 e5
      have : ∀ j, aB A Rs C j ≠ q := fun j => aB_ne A Rs C j q hq
      rw [← y₂keep q hq e1 e2]
      subst hy₃; wram_simp
    have y₃one : y₃.regs one = 1 := by subst hy₃; wram_simp [y₂one]
    have y₃zero : y₃.regs zero = 0 := by subst hy₃; wram_simp [y₂zero]
    have hT₃ : PermListAt w y₃.mem PT T (f + 1) := (hT.mono_mem m₃).mono (by omega)
    have y₂beta : y₂.regs beta = radix w := (y₂keep beta (by simp) (by simp) (by simp)).trans hbeta
    have y₂half : y₂.regs half = w / 2 := (y₂keep half (by simp) (by simp) (by simp)).trans hhalf
    have y₂pT : y₂.regs pT = PT := (y₂keep pT (by simp) (by simp) (by simp)).trans hPT
    have hfit₃ : Fits w (f + 1 + A.time m T.length 0 0 m) := hfit.of_le (by omega)
    obtain ⟨y₄, hy₄, ⟨hto, hpi⟩, hlo₄, hhi₄, hmem₄, -, hframe₄⟩ :=
      A.exec_rename hAi y₃ hw (h := m) (u := m) (c := ()) (x₀ := x₀)
        (by show y₃.regs aBeta = radix w; subst hy₃; wram_simp [y₂beta])
        (by show y₃.regs aHalf = w / 2; subst hy₃; wram_simp [y₂half])
        (by show y₃.regs aFr = f + 1; subst hy₃; wram_simp [y₂fr, y₂one])
        (by show y₃.regs aN = m; subst hy₃; wram_simp [y₂nn])
        (by show y₃.regs aThr = m; subst hy₃; wram_simp [y₂nn])
        (by show y₃.regs aFl = m; subst hy₃; wram_simp [y₂nn])
        (by show PermListAt w y₃.mem (y₃.regs aS) T (f + 1)
            rw [show y₃.regs aS = PT by subst hy₃; wram_simp [y₂pT]]
            exact hT₃)
        trivial
        (by show y₃.regs aX < f + 1 ∧ y₃.mem (y₃.regs aX) = x₀
            rw [show y₃.regs aX = f by subst hy₃; wram_simp [y₂fr]]
            exact ⟨by omega, v₃⟩)
        hfit₃
    refine WP.of_execWithin hy₄ ?_
    have hAt : A.time m T.length (unitCtxRep.size (N := m) ()) (finRep.size x₀) m =
        A.time m T.length 0 0 m := rfl
    have r₄ : ∀ q : Fin (24 + K A Rs C), q.val < 24 → y₄.regs q = y₃.regs q := fun q hq =>
      hframe₄ q fun j => aB_ne A Rs C j q hq
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs aFr = v := ⟨_, rfl⟩
    have hlo₄' : f + 1 ≤ F₄ := by rw [← hF₄]; exact hlo₄
    have hhi₄' : F₄ ≤ f + 1 + A.time m T.length 0 0 m := by rw [← hF₄]; exact hhi₄
    have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hmem₄ a (by omega), m₃ a ha]
    obtain ⟨TG, hTG⟩ : ∃ v, y₄.regs aTag = v := ⟨_, rfl⟩
    obtain ⟨DG, hDG⟩ : ∃ v, y₄.regs aDeg = v := ⟨_, rfl⟩
    obtain ⟨PN, hPN⟩ : ∃ v, y₄.regs aRes = v := ⟨_, rfl⟩
    obtain ⟨G2, hG2⟩ : ∃ v, y₄.regs aG2 = v := ⟨_, rfl⟩
    obtain ⟨PI, hPI⟩ : ∃ v, y₄.regs aImg = v := ⟨_, rfl⟩
    have hto' : TestOutAt w y₄.mem TG DG PN (testAction O m eqRel T x₀ m) F₄ := by
      rw [← hTG, ← hDG, ← hPN, ← hF₄]; exact hto
    have hpi' : PrimImgAt w y₄.mem G2 DG PI eqRel T x₀ m F₄ := by
      rw [← hG2, ← hDG, ← hPI, ← hF₄]; exact hpi
    have y₄one : y₄.regs one = 1 := (r₄ one (by simp)).trans y₃one
    have y₄zero : y₄.regs zero = 0 := (r₄ zero (by simp)).trans y₃zero
    have y₄keep : ∀ q : Fin (24 + K A Rs C), q.val < 24 → q ≠ one → q ≠ zero → q ≠ x1 →
        q ≠ px → q ≠ frontier → y₄.regs q = x.regs q := fun q hq e1 e2 e3 e4 e5 =>
      (r₄ q hq).trans (y₃keep q hq e1 e2 e3 e4 e5)
    cases ht : testAction O m eqRel T x₀ m with
    | normal N =>
      rw [ht] at hto'
      obtain ⟨hTG1, hN₄⟩ := hto'
      wram_exec [hTG, hDG, hPN, hG2, hPI, hF₄, hTG1, y₄zero]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact m₄ a ha,
        fun q hq => ?_⟩
      · rw [pnsRound_of_normal hmp ht]
        wram_simp
        exact ⟨rfl, hN₄⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> wram_simp <;>
          exact y₄keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    | smaller k' U =>
      rw [ht] at hto'
      obtain ⟨hTG2, hDGk, hU₄⟩ := hto'
      wram_exec [hTG, hDG, hPN, hG2, hPI, hF₄, hTG2, y₄zero]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact m₄ a ha,
        fun q hq => ?_⟩
      · rw [pnsRound_of_smaller hmp ht]
        wram_simp
        exact ⟨rfl, hDGk, hU₄⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> wram_simp <;>
          exact y₄keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    | pass =>
      rw [ht] at hto'
      have hTG0 : TG = 0 := hto'
      by_cases h2 : 2 ≤ (orbitPts (eqRel (X := Fin m)) T [x₀] m).length
      · have hcl : (actOrbit (eqRel (X := Fin m)) T [x₀] m).length ≤ m := by
          rw [← length_orbitPts]; exact length_orbitPts_eqRel_le T x₀
        unfold PrimImgAt at hpi'
        rw [dite_eq_left ⟨h2, hcl⟩] at hpi'
        obtain ⟨hG21, hDGk, hI₄⟩ := hpi'
        have hP : PrimOK eqRel T x₀ m := ⟨actRel_eqRel T, hcl, h2⟩
        have hk' : (primPts eqRel T x₀ m (Nat.lt_of_lt_of_le Nat.zero_lt_two h2)).length ≤ m :=
          (length_primPts_le _ hP).trans (length_orbitPts_eqRel_le T x₀)
        have hRm := restTime_mono Rs C (m := m) (s := T.length) (s' := T.length) hk' le_rfl
        have y₄beta : y₄.regs beta = radix w :=
          (y₄keep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
        have y₄half : y₄.regs half = w / 2 :=
          (y₄keep half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
        have y₄nn : y₄.regs nn = m :=
          (y₄keep nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hnn
        have y₄pT : y₄.regs pT = PT :=
          (y₄keep pT (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hPT
        wram_exec [hTG, hDG, hPN, hG2, hPI, hF₄, hTG0, hG21, y₄zero, y₄one]
        refine WP.name fun y₅ hy₅ => ?_
        have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
        obtain ⟨y₆, hy₆, hout₆, hlo₆, hhi₆, hmem₆, hk₆⟩ :=
          rest_exec A Rs C (O := O) hw y₅ (m := m) (f := F₄) (T := T)
            (T₁ := T.map (primAct eqRel T x₀ m (Nat.lt_of_lt_of_le Nat.zero_lt_two h2)))
            (by subst hy₅; wram_simp [y₄beta])
            (by subst hy₅; wram_simp [y₄half])
            (by subst hy₅; wram_simp [hF₄])
            (by subst hy₅; wram_simp [y₄nn])
            (by subst hy₅; wram_simp [hDG, hDGk])
            (by subst hy₅; wram_simp [y₄one])
            (by rw [em₅]; subst hy₅
                wram_simp [y₄pT]
                exact (hT.mono_mem m₄).mono (by omega))
            (by rw [em₅]; subst hy₅; wram_simp [hPI]; exact hI₄)
            (List.length_map _)
            (hfit.of_le (by omega))
        refine WP.of_execWithin hy₆ ?_
        refine ⟨by omega, ?_, by omega, by omega, fun a ha => ?_, fun q hq => ?_⟩
        · rw [pnsRound_of_pass hmp ht h2]
          exact hout₆
        · rw [hmem₆ a (by omega), em₅, m₄ a ha]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;>
            rw [hk₆ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp)] <;> subst hy₅ <;> wram_simp <;>
            exact y₄keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      · unfold PrimImgAt at hpi'
        rw [dite_eq_right (fun hg => h2 hg.1)] at hpi'
        wram_exec [hTG, hDG, hPN, hG2, hPI, hF₄, hTG0, hpi', y₄zero, y₄one]
        refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
          fun a ha => by wram_simp; exact m₄ a ha, fun q hq => ?_⟩
        · rw [pnsRound_of_pass_lt hmp ht h2]
          wram_simp
          rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> wram_simp <;>
            exact y₄keep _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `restTime` is monotone in all its arguments. -/
theorem restTime_mono₃ {k k' m m' s s' : ℕ} (hk : k ≤ k') (hm : m ≤ m') (hs : s ≤ s') :
    restTime Rs C k m s ≤ restTime Rs C k' m' s' := by
  have h1 := Rs.time_mono hk hs
  have hc : citedPolyBound C.c (k + s) ≤ citedPolyBound C.c (k' + s') :=
    citedPolyBound_le_of_le _ (by omega)
  have hn := nb_mono hk
  unfold restTime SLPMapListW.time SLPMapListW.stepTime SLPMapListW.alloc SLPMapW.time
    SLPMapW.alloc SLPEvalPerm.time SLPEvalPerm.bodyTime SLPEvalPerm.dispatchTime
    SLPEvalPerm.alloc BlockW.restrTime
  gcongr

/-- The bound of a round is monotone. -/
theorem time_mono {m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') :
    time A Rs C m s ≤ time A Rs C m' s' := by
  have h1 : A.time m s 0 0 m ≤ A.time m' s' 0 0 m' := A.time_mono hm hs le_rfl le_rfl hm
  have h2 := restTime_mono₃ Rs C hm hm hs
  have h3 : MovedPtW.time m s ≤ MovedPtW.time m' s' := by
    unfold MovedPtW.time
    have := Nat.mul_le_mul hs hm
    omega
  unfold time
  omega

/-- **One round as a `PnsRoundCode`**: the program `code A Rs C` with the contract `exec`. -/
def roundCode : PnsRoundCode O where
  r := 24 + K A Rs C
  code := code A Rs C
  pT := pT
  nn := nn
  beta := beta
  half := half
  frontier := frontier
  tag := tag
  deg := deg
  res := res
  roles_nodup := by simp
  time := time A Rs C
  time_mono := time_mono A Rs C
  exec := by
    intro w x k f T hw hbeta hhalf hf hnn hT hfit
    exact exec A Rs C x hw hbeta hhalf hf hnn hT hfit

/-- The program of the round code reads only the codes `A.code`, `Rs.code` and `C`. -/
theorem roundCode_code : (roundCode A Rs C).code = code A Rs C := rfl

end PnsRoundW

end ShortestVectorLIP.WordRAM.KL90W
