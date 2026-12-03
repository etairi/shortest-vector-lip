import ShortestVectorLIP.WordRAM.KL90.SocleWCodes
import ShortestVectorLIP.WordRAM.KL90.RepW2
import ShortestVectorLIP.WordRAM.KL90.ActImagesW

/-!
# [KL90] stage W5 on the word RAM: the coset action of Luk87 §6

Word-RAM (Level W) refinement of the coset action used by `maxNormal` (`Algorithm/KL90/ChiefMax.lean`;
E. M. Luks, *Computing the composition factors of a permutation group in polynomial time*,
Combinatorica 7 (1987), §6): from generators `S`, `M` of degree `n`, the guard `repGuard O S M`
and, under it, the degree `(mnPts O S M).length` of the action of `⟨S⟩` on the left cosets of
`ctSub O S M` and the images `mnImgs O S M` of the generators. It composes kl-w6's `RepGuardW`,
`CtSubW`, `CosetPtsW` (`RepW1.lean`, `RepW2.lean`) and kl-w1c's `ActImagesW`. No result of the
paper is proved here.

## Level F

* `mnw_length_ctSub_le`: `ctSub O S M` has at most `n² + |M|` generators;
* `mnw_cosetPtsCap_eq`: under the guard, the enumeration capped at `n` is `mnPts O S M`
  (`cosetPtsCap_eq` with `length_actOrbit_mn_le`);
* `mnw_permListAt_imgs`: the images computed by `ActImagesW` on these points are `mnImgs O S M`
  (`map_inducedFunA_eq`).

## The program `MnActW.program C` (`32 + KB C` registers: `pS 0, pM 1, nn 2, beta 3, half 4,
frontier 5, flag 6, dg 7, res 8, …`; one bank at `32` shared by the four parts)

`RepGuardW` gives the flag; if it is set: `H₀ = ctSub O S M` (`CtSubW`), the points
`cosetPtsCap O S H₀ n` (`CosetPtsW`, cap `n`), their number in `dg`, and the images (`ActImagesW` with
`elemActCode`, `cosetEqCode C` and the context `H₀`). The instruction bound `time C n s t` is the
monotone envelope (`mnwEnv3`, a sum over all smaller arguments) of the cost of the parts.

* **`mnActCodeW C : MnActCodeW O`** (one fixed program: `mnActCodeW_code`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F -/

section MnActF

variable (O : MembershipOracle) {n : ℕ}

/-- **The subgroup of the coset trick is small**: at most `n² + |M|` generators. -/
theorem mnw_length_ctSub_le (S M : List (Equiv.Perm (Fin n))) :
    (ctSub O S M).length ≤ n * n + M.length := by
  rcases h : ctIdx? O S M with _ | j
  · simp only [ctSub, h]
    omega
  · simp only [ctSub, h]
    rw [ctGens_eq_perms, List.length_append]
    have := RemRadF.length_perms_pstabChain_le O S (firstPts n (j + 1))
    omega

variable {O}

/-- **Under the guard, the enumeration capped at `n` is `mnPts O S M`.** -/
theorem mnw_cosetPtsCap_eq {S M : List (Equiv.Perm (Fin n))} (hg : repGuard O S M = true) :
    cosetPtsCap O S (ctSub O S M) n = mnPts O S M :=
  cosetPtsCap_eq O (length_actOrbit_mn_le hg)

/-- **The images of `ActImagesW`** on the capped points are `mnImgs O S M` under the guard. -/
theorem mnw_permListAt_imgs {S M : List (Equiv.Perm (Fin n))} (hg : repGuard O S M = true)
    {w : ℕ} {m : ℕ → ℕ} {q F : ℕ}
    (h : PermListAt w m q (S.map fun σ => KL90.permOfFn (inducedFunA (fun g x => g * x)
      (cosetRel O (ctSub O S M)) (cosetPtsCap O S (ctSub O S M) n) σ)) F) :
    PermListAt w m q (mnImgs O S M) F := by
  have key : ∀ pts pts' : List (Equiv.Perm (Fin n)), pts = pts' →
      PermListAt w m q (S.map fun σ => KL90.permOfFn (inducedFunA (fun g x => g * x)
        (cosetRel O (ctSub O S M)) pts σ)) F →
      PermListAt w m q (KL90.actImages (cosetRel O (ctSub O S M)) pts' S) F := by
    rintro pts _ rfl hp
    rwa [map_inducedFunA_eq (fun g x => g * x) (fun _ _ => rfl)] at hp
  exact key _ _ (mnw_cosetPtsCap_eq hg) h

end MnActF

/-! ### Monotone envelopes -/

section Env

/-- **The monotone envelope** of a bound in three arguments: the sum over all smaller arguments. -/
def mnwEnv3 (B : ℕ → ℕ → ℕ → ℕ) (n s t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (t + 1), B i j k

/-- The envelope is at least the bound. -/
theorem le_mnwEnv3 (B : ℕ → ℕ → ℕ → ℕ) (n s t : ℕ) : B n s t ≤ mnwEnv3 B n s t := by
  unfold mnwEnv3
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ n))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ s))
  exact Finset.single_le_sum (f := fun k => B n s k) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ t)

/-- The envelope is monotone. -/
theorem mnwEnv3_mono (B : ℕ → ℕ → ℕ → ℕ) {n n' s s' t t' : ℕ} (hn : n ≤ n') (hs : s ≤ s')
    (ht : t ≤ t') : mnwEnv3 B n s t ≤ mnwEnv3 B n' s' t' := by
  unfold mnwEnv3
  refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hn)))
    (Finset.sum_le_sum fun i _ => ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hs)))
    (Finset.sum_le_sum fun j _ => ?_)
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ ht))

/-- **A polynomial bound on the envelope**: for `B i j k ≤ A (i + j + k + 1)^e`,
`mnwEnv3 B n s t ≤ A (n + s + t + 1)^(e + 3)`. -/
theorem mnwEnv3_le {B : ℕ → ℕ → ℕ → ℕ} {A e : ℕ} (hB : ∀ i j k, B i j k ≤ A * (i + j + k + 1) ^ e)
    (n s t : ℕ) : mnwEnv3 B n s t ≤ A * (n + s + t + 1) ^ (e + 3) := by
  have hterm : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (s + 1),
      ∀ k ∈ Finset.range (t + 1), B i j k ≤ A * (n + s + t + 1) ^ e := by
    intro i hi j hj k hk
    rw [Finset.mem_range] at hi hj hk
    exact (hB i j k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e))
  have h1 : mnwEnv3 B n s t ≤ (n + 1) * ((s + 1) * ((t + 1) * (A * (n + s + t + 1) ^ e))) := by
    unfold mnwEnv3
    calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (t + 1),
          B i j k
        ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (s + 1), ∑ k ∈ Finset.range (t + 1),
          A * (n + s + t + 1) ^ e :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            Finset.sum_le_sum fun k hk => hterm i hi j hj k hk
      _ = (n + 1) * ((s + 1) * ((t + 1) * (A * (n + s + t + 1) ^ e))) := by simp
  refine h1.trans ?_
  have hn : n + 1 ≤ n + s + t + 1 := by omega
  have hs : s + 1 ≤ n + s + t + 1 := by omega
  have ht : t + 1 ≤ n + s + t + 1 := by omega
  calc (n + 1) * ((s + 1) * ((t + 1) * (A * (n + s + t + 1) ^ e)))
      ≤ (n + s + t + 1) * ((n + s + t + 1) * ((n + s + t + 1) * (A * (n + s + t + 1) ^ e))) := by
        gcongr
    _ = A * (n + s + t + 1) ^ (e + 3) := by ring

end Env

/-! ### The program -/

namespace MnActW

variable {O : MembershipOracle}

/-- The bank size of the orbit codes (`ActImagesW`). -/
abbrev AB (C : MembershipCode O) : ℕ := ActOrbitW.bk elemActCode (cosetEqCode C)

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) : ℕ :=
  max (max (16 + RepGuardW.bk C) (16 + CtSubW.bk C)) (max (16 + CosetPtsW.bk C) (48 + AB C))

section Banks

variable {C : MembershipCode O}

theorem le_KB_g : 16 + RepGuardW.bk C ≤ KB C := le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_KB_c : 16 + CtSubW.bk C ≤ KB C := le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_KB_o : 16 + CosetPtsW.bk C ≤ KB C := le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_KB_a : 48 + AB C ≤ KB C := le_trans (le_max_right _ _) (le_max_right _ _)

end Banks

variable (C : MembershipCode O)

/-- The bank of `RepGuardW`. -/
def gb (j : Fin (16 + RepGuardW.bk C)) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_g (C := C); omega⟩
/-- The bank of `CtSubW`. -/
def cb (j : Fin (16 + CtSubW.bk C)) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_c (C := C); omega⟩
/-- The bank of `CosetPtsW`. -/
def ob (j : Fin (16 + CosetPtsW.bk C)) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_o (C := C); omega⟩
/-- The bank of `ActImagesW`. -/
def ab (j : Fin (48 + AB C)) : Fin (32 + KB C) :=
  ⟨32 + j.val, by have := j.2; have := le_KB_a (C := C); omega⟩

theorem gb_injective : (gb C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [gb] at this; exact Fin.ext (by omega)
theorem cb_injective : (cb C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [cb] at this; exact Fin.ext (by omega)
theorem ob_injective : (ob C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ob] at this; exact Fin.ext (by omega)
theorem ab_injective : (ab C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)
theorem gb_ne (j : Fin (16 + RepGuardW.bk C)) (i : Fin (32 + KB C)) (hi : i.val < 32) :
    gb C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [gb] at this; omega
theorem cb_ne (j : Fin (16 + CtSubW.bk C)) (i : Fin (32 + KB C)) (hi : i.val < 32) :
    cb C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [cb] at this; omega
theorem ob_ne (j : Fin (16 + CosetPtsW.bk C)) (i : Fin (32 + KB C)) (hi : i.val < 32) :
    ob C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ob] at this; omega
theorem ab_ne (j : Fin (48 + AB C)) (i : Fin (32 + KB C)) (hi : i.val < 32) : ab C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ab] at this; omega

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
/-- Output: the flag of the guard. -/
abbrev flag : Fin (32 + M) := ⟨6, by omega⟩
/-- Output: the degree of the coset action. -/
abbrev dg : Fin (32 + M) := ⟨7, by omega⟩
/-- Output: the address of the images. -/
abbrev res : Fin (32 + M) := ⟨8, by omega⟩
/-- The subgroup `ctSub O S M`. -/
abbrev pH : Fin (32 + M) := ⟨9, by omega⟩
/-- The coset representatives. -/
abbrev pP : Fin (32 + M) := ⟨10, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨11, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨12, by omega⟩

end Regs

section BRegs

variable {C : MembershipCode O}

abbrev gG : Fin (32 + KB C) := gb C RepGuardW.pG
abbrev gK : Fin (32 + KB C) := gb C RepGuardW.pK
abbrev gBeta : Fin (32 + KB C) := gb C RepGuardW.beta
abbrev gHalf : Fin (32 + KB C) := gb C RepGuardW.half
abbrev gFr : Fin (32 + KB C) := gb C RepGuardW.frontier
abbrev gFlag : Fin (32 + KB C) := gb C RepGuardW.flag
abbrev cG : Fin (32 + KB C) := cb C CtSubW.pG
abbrev cK : Fin (32 + KB C) := cb C CtSubW.pK
abbrev cN : Fin (32 + KB C) := cb C CtSubW.nn
abbrev cBeta : Fin (32 + KB C) := cb C CtSubW.beta
abbrev cHalf : Fin (32 + KB C) := cb C CtSubW.half
abbrev cFr : Fin (32 + KB C) := cb C CtSubW.frontier
abbrev cRes : Fin (32 + KB C) := cb C CtSubW.res
abbrev oS : Fin (32 + KB C) := ob C CosetPtsW.pS
abbrev oH : Fin (32 + KB C) := ob C CosetPtsW.pH
abbrev oN : Fin (32 + KB C) := ob C CosetPtsW.nn
abbrev oK : Fin (32 + KB C) := ob C CosetPtsW.kf
abbrev oBeta : Fin (32 + KB C) := ob C CosetPtsW.beta
abbrev oHalf : Fin (32 + KB C) := ob C CosetPtsW.half
abbrev oFr : Fin (32 + KB C) := ob C CosetPtsW.frontier
abbrev oRes : Fin (32 + KB C) := ob C CosetPtsW.res
abbrev aS : Fin (32 + KB C) := ab C ActImagesW.pS
abbrev aP : Fin (32 + KB C) := ab C ActImagesW.pP
abbrev aC : Fin (32 + KB C) := ab C ActImagesW.pc
abbrev aN : Fin (32 + KB C) := ab C ActImagesW.nn
abbrev aBeta : Fin (32 + KB C) := ab C ActImagesW.beta
abbrev aHalf : Fin (32 + KB C) := ab C ActImagesW.half
abbrev aFr : Fin (32 + KB C) := ab C ActImagesW.frontier
abbrev aRes : Fin (32 + KB C) := ab C ActImagesW.res

end BRegs

/-- **The guarded part**: `ctSub`, the coset representatives (cap `n`), their number and the
images. -/
def main : Code .standard (32 + KB C) := ram[
  cG ← pS; cK ← pM; cN ← nn; cBeta ← beta; cHalf ← half; cFr ← frontier;
  ⟪(CtSubW.program C).rename (cb C)⟫; pH ← cRes; frontier ← cFr;
  oS ← pS; oH ← pH; oN ← nn; oK ← nn; oBeta ← beta; oHalf ← half; oFr ← frontier;
  ⟪(CosetPtsW.program C).rename (ob C)⟫; pP ← oRes; frontier ← oFr;
  dg ← *pP;
  aS ← pS; aP ← pP; aC ← pH; aN ← nn; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪(ActImagesW.program elemActCode (cosetEqCode C)).rename (ab C)⟫; res ← aRes; frontier ← aFr ]

/-- **The coset action of Luk87 §6**: the guard, then `main` if it is set. -/
def program : Code .standard (32 + KB C) := ram[
  zero ← #0;
  gG ← pS; gK ← pM; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪(RepGuardW.program C).rename (gb C)⟫; flag ← gFlag;
  if flag = zero then [ t ← t ] else [ ⟪main C⟫ ] ]

/-- The cost of the enumeration and of the images for a subgroup of `h` generators. -/
def onB (n s h : ℕ) : ℕ :=
  CosetPtsW.time C n s h n + CosetPtsW.alloc C n s h n +
    ActImagesW.time elemActCode (cosetEqCode C) n s n h 0 +
    ActImagesW.alloc elemActCode (cosetEqCode C) n s n h 0

/-- `onB` summed over all `h ≤ n² + t`. -/
def onSum (n s t : ℕ) : ℕ := ∑ h ∈ Finset.range (n * n + t + 1), onB C n s h

/-- **The bound of `main`**, for degree `n`, `s = |S|`, `t = |M|`. -/
def mainT (n s t : ℕ) : ℕ := CtSubW.time C n s t + CtSubW.alloc C n s t + onSum C n s t + 40

/-- **The cost of the parts**, for degree `n`, `s = |S|`, `t = |M|`. -/
def rawB (n s t : ℕ) : ℕ :=
  RepGuardW.time C n s t + RepGuardW.alloc C n s t + mainT C n s t + 20

/-- **The instruction bound**: the monotone envelope of `rawB`. -/
def time (n s t : ℕ) : ℕ := mnwEnv3 (rawB C) n s t

/-- **The bound is monotone.** -/
theorem time_mono {n n' s s' t t' : ℕ} (hn : n ≤ n') (hs : s ≤ s') (ht : t ≤ t') :
    time C n s t ≤ time C n' s' t' :=
  mnwEnv3_mono _ hn hs ht

/-- One term of `onSum`. -/
theorem onB_le_onSum {n s t h : ℕ} (hh : h ≤ n * n + t) : onB C n s h ≤ onSum C n s t :=
  Finset.single_le_sum (f := fun h => onB C n s h) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))

set_option maxHeartbeats 32000000 in
/-- **The guarded part**: under the guard, `dg = (mnPts O S M).length` and the images
`mnImgs O S M` at `res`. -/
theorem main_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + KB C)) {n f : ℕ}
    {S M : List (Equiv.Perm (Fin n))} (hg : repGuard O S M = true)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = n) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hM : PermListAt w x.mem (x.regs pM) M f) (hfit : Fits w (f + mainT C n S.length M.length)) :
    ∃ y, ExecWithin w (main C) x y (mainT C n S.length M.length) ∧
      y.regs dg = (mnPts O S M).length ∧
      PermListAt w y.mem (y.regs res) (mnImgs O S M) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + mainT C n S.length M.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ (∀ r : Fin (32 + KB C), r.val < 5 → y.regs r = x.regs r) ∧
      y.regs flag = x.regs flag := by
  -- the sizes
  have hHl : (ctSub O S M).length ≤ n * n + M.length := mnw_length_ctSub_le O S M
  have hpts : cosetPtsCap O S (ctSub O S M) n = mnPts O S M := mnw_cosetPtsCap_eq hg
  have hml : (cosetPtsCap O S (ctSub O S M) n).length ≤ n := by
    rw [hpts]; exact length_mnPts_le_of_guard O hg
  have hon := onB_le_onSum C (s := S.length) hHl
  have hOnE : onB C n S.length (ctSub O S M).length =
      CosetPtsW.time C n S.length (ctSub O S M).length n +
        CosetPtsW.alloc C n S.length (ctSub O S M).length n +
        ActImagesW.time elemActCode (cosetEqCode C) n S.length n (ctSub O S M).length 0 +
        ActImagesW.alloc elemActCode (cosetEqCode C) n S.length n (ctSub O S M).length 0 := rfl
  have hmT : mainT C n S.length M.length = CtSubW.time C n S.length M.length +
      CtSubW.alloc C n S.length M.length + onSum C n S.length M.length + 40 := rfl
  have hAIt := ActImagesW.time_mono elemActCode (cosetEqCode C) n (ctSub O S M).length 0
    (le_refl S.length) hml
  have hAIa := ActImagesW.alloc_mono elemActCode (cosetEqCode C) n (ctSub O S M).length 0
    (le_refl S.length) hml
  have hAIf : 1 + S.length + S.length * (3 * (cosetPtsCap O S (ctSub O S M) n).length + 2) ≤
      ActImagesW.alloc elemActCode (cosetEqCode C) n S.length
        (cosetPtsCap O S (ctSub O S M) n).length (ctSub O S M).length 0 := by
    unfold ActImagesW.alloc; omega
  have hcs : permListRep.size (ctSub O S M) = (ctSub O S M).length := rfl
  have cG_cK : cG (C := C) ≠ cK := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cG_cN : cG (C := C) ≠ cN := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cG_cBeta : cG (C := C) ≠ cBeta := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cG_cHalf : cG (C := C) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cG_cFr : cG (C := C) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cK_cN : cK (C := C) ≠ cN := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cK_cBeta : cK (C := C) ≠ cBeta := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cK_cHalf : cK (C := C) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cK_cFr : cK (C := C) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cN_cBeta : cN (C := C) ≠ cBeta := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cN_cHalf : cN (C := C) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cN_cFr : cN (C := C) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cBeta_cHalf : cBeta (C := C) ≠ cHalf := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cBeta_cFr : cBeta (C := C) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have cHalf_cFr : cHalf (C := C) ≠ cFr := fun e => by
    have := congrArg Fin.val e; simp [cb] at this
  have oS_oH : oS (C := C) ≠ oH := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oS_oN : oS (C := C) ≠ oN := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oS_oK : oS (C := C) ≠ oK := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oS_oBeta : oS (C := C) ≠ oBeta := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oS_oHalf : oS (C := C) ≠ oHalf := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oS_oFr : oS (C := C) ≠ oFr := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oH_oN : oH (C := C) ≠ oN := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oH_oK : oH (C := C) ≠ oK := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oH_oBeta : oH (C := C) ≠ oBeta := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oH_oHalf : oH (C := C) ≠ oHalf := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oH_oFr : oH (C := C) ≠ oFr := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oN_oK : oN (C := C) ≠ oK := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oN_oBeta : oN (C := C) ≠ oBeta := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oN_oHalf : oN (C := C) ≠ oHalf := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oN_oFr : oN (C := C) ≠ oFr := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oK_oBeta : oK (C := C) ≠ oBeta := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oK_oHalf : oK (C := C) ≠ oHalf := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oK_oFr : oK (C := C) ≠ oFr := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oBeta_oHalf : oBeta (C := C) ≠ oHalf := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oBeta_oFr : oBeta (C := C) ≠ oFr := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have oHalf_oFr : oHalf (C := C) ≠ oFr := fun e => by
    have := congrArg Fin.val e; simp [ob] at this
  have aS_aP : aS (C := C) ≠ aP := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aS_aC : aS (C := C) ≠ aC := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aS_aN : aS (C := C) ≠ aN := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aS_aBeta : aS (C := C) ≠ aBeta := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aS_aHalf : aS (C := C) ≠ aHalf := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aS_aFr : aS (C := C) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aP_aC : aP (C := C) ≠ aC := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aP_aN : aP (C := C) ≠ aN := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aP_aBeta : aP (C := C) ≠ aBeta := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aP_aHalf : aP (C := C) ≠ aHalf := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aP_aFr : aP (C := C) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aC_aN : aC (C := C) ≠ aN := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aC_aBeta : aC (C := C) ≠ aBeta := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aC_aHalf : aC (C := C) ≠ aHalf := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aC_aFr : aC (C := C) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aN_aBeta : aN (C := C) ≠ aBeta := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aN_aHalf : aN (C := C) ≠ aHalf := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aN_aFr : aN (C := C) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aBeta_aHalf : aBeta (C := C) ≠ aHalf := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aBeta_aFr : aBeta (C := C) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  have aHalf_aFr : aHalf (C := C) ≠ aFr := fun e => by
    have := congrArg Fin.val e; simp [ab] at this
  unfold main
  wram_exec []
  -- `H₀ = ctSub O S M`
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have y₁c : ∀ r : Fin (32 + KB C), r.val < 32 → y₁.regs r = x.regs r := by
    intro r hr
    have e1 : ∀ k, cb C k ≠ r := fun k => cb_ne C k r hr
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hres₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, hframe₂⟩ :=
    CtSubW.exec_rename C (cb C) (cb_injective C) hw y₁ (N := n) (f := f) (gG := S) (gK := M)
      (by show y₁.regs cFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs cN = n; subst hy₁; wram_simp [hnn])
      (by show y₁.regs cBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs cHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs cG) S f; rw [em₁]; subst hy₁; wram_simp; exact hS)
      (by show PermListAt w y₁.mem (y₁.regs cK) M f; rw [em₁]; subst hy₁; wram_simp; exact hM)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ r : Fin (32 + KB C), r.val < 32 → y₂.regs r = x.regs r :=
    fun r hr => (hframe₂ r fun k => cb_ne C k r hr).trans (y₁c r hr)
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs cFr = v := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ v, y₂.regs cRes = v := ⟨_, rfl⟩
  have hH₂ : PermListAt w y₂.mem PH (ctSub O S M) F₁ := by rw [← hPH, ← hF₁]; exact hres₂
  have hlo₂' : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ f + CtSubW.alloc C n S.length M.length := by rw [← hF₁]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have hS₂ : PermListAt w y₂.mem (x.regs pS) S F₁ := (hS.mono_mem m₂).mono hlo₂'
  -- the coset representatives
  wram_exec [hPH, hF₁]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  obtain ⟨y₄, hy₄, hres₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -, hframe₄⟩ :=
    CosetPtsW.exec_rename C (ob C) (ob_injective C) hw y₃ (N := n) (f := F₁) (K := n) (S := S)
      (H := ctSub O S M)
      (by show y₃.regs oFr = F₁; subst hy₃; wram_simp)
      (by show y₃.regs oN = n; subst hy₃; wram_simp [k₂ nn (by simp), hnn])
      (by show y₃.regs oK = n; subst hy₃; wram_simp [k₂ nn (by simp), hnn])
      (by show y₃.regs oBeta = radix w; subst hy₃; wram_simp [k₂ beta (by simp), hbeta])
      (by show y₃.regs oHalf = w / 2; subst hy₃; wram_simp [k₂ half (by simp), hhalf])
      (by show PermListAt w y₃.mem (y₃.regs oS) S F₁; rw [em₃]; subst hy₃
          wram_simp [k₂ pS (by simp)]; exact hS₂)
      (by show PermListAt w y₃.mem (y₃.regs oH) (ctSub O S M) F₁; rw [em₃]; subst hy₃
          wram_simp; exact hH₂)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ r : Fin (32 + KB C), r.val < 32 → y₄.regs r = y₃.regs r :=
    fun r hr => hframe₄ r fun k => ob_ne C k r hr
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs oFr = v := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ v, y₄.regs oRes = v := ⟨_, rfl⟩
  have hP₄ : PermListAt w y₄.mem PP (cosetPtsCap O S (ctSub O S M) n) F₂ := by
    rw [← hPP, ← hF₂]; exact hres₄
  have hlo₄' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₄
  have hhi₄' : F₂ ≤ F₁ + CosetPtsW.alloc C n S.length (ctSub O S M).length n := by
    rw [← hF₂]; exact hhi₄
  have m₄ : ∀ a < F₁, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have hPPlt : PP + 1 + (cosetPtsCap O S (ctSub O S M) n).length ≤ F₂ := hP₄.1
  have hPPv : y₄.mem PP = (cosetPtsCap O S (ctSub O S M) n).length := hP₄.2.1
  have fPP : Fits w PP := hfit.of_le (by omega)
  have back₄ : ∀ r : Fin (32 + KB C), r.val < 32 → r ≠ pH → r ≠ frontier →
      y₄.regs r = x.regs r := by
    intro r hr d1 d2
    rw [k₄ r hr]
    have e1 : ∀ k, ob C k ≠ r := fun k => ob_ne C k r hr
    subst hy₃; wram_simp
    exact k₂ r hr
  have y4pH : y₄.regs pH = PH := by rw [k₄ pH (by simp)]; subst hy₃; wram_simp
  have hS₄ : PermListAt w y₄.mem (x.regs pS) S F₂ := (hS₂.mono_mem m₄).mono hlo₄'
  have hH₄ : PermListAt w y₄.mem PH (ctSub O S M) F₂ := (hH₂.mono_mem m₄).mono hlo₄'
  -- the images
  wram_exec [hPP, hF₂, hPPv]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  obtain ⟨y₆, hy₆, hres₆, hout₆, hfr₆, hmem₆, -, -, -, -, -, -, hframe₆⟩ :=
    ActImagesW.exec_rename elemActCode (cosetEqCode C) (ab C) (ab_injective C) hw y₅ (N := n)
      (f := F₂) (S := S) (c := ctSub O S M) (pts := cosetPtsCap O S (ctSub O S M) n) (s := 0)
      (by show y₅.regs aFr = F₂; subst hy₅; wram_simp)
      (by show y₅.regs aN = n; subst hy₅
          wram_simp [back₄ nn (by simp) (by simp) (by simp), hnn])
      (by show y₅.regs aBeta = radix w; subst hy₅
          wram_simp [back₄ beta (by simp) (by simp) (by simp), hbeta])
      (by show y₅.regs aHalf = w / 2; subst hy₅
          wram_simp [back₄ half (by simp) (by simp) (by simp), hhalf])
      (by show PermListAt w y₅.mem (y₅.regs aS) S F₂; rw [em₅]; subst hy₅
          wram_simp [back₄ pS (by simp) (by simp) (by simp)]; exact hS₄)
      (by show PermListAt w y₅.mem (y₅.regs aP) (cosetPtsCap O S (ctSub O S M) n) F₂
          rw [em₅]; subst hy₅; wram_simp; exact hP₄)
      (by show PermListAt w y₅.mem (y₅.regs aC) (ctSub O S M) F₂; rw [em₅]; subst hy₅
          wram_simp [y4pH]; exact hH₄)
      (fun _ _ => rfl) (hfit.of_le (by rw [hcs]; omega))
  rw [hcs] at hy₆
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ r : Fin (32 + KB C), r.val < 32 → y₆.regs r = y₅.regs r :=
    fun r hr => hframe₆ r fun k => ab_ne C k r hr
  have hres₆' : y₆.regs aRes = F₂ := hres₆
  have hfr₆' : y₆.regs aFr = F₂ + 1 + S.length +
      S.length * (3 * (cosetPtsCap O S (ctSub O S M) n).length + 2) := hfr₆
  have hout₆' := mnw_permListAt_imgs hg hout₆
  wram_exec [hres₆', hfr₆']
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun r hr => ?_, ?_⟩
  · wram_simp
    rw [k₆ dg (by simp)]
    subst hy₅
    wram_simp
    rw [hpts]
  · wram_simp
    rw [hfr₆'] at hout₆'
    exact hout₆'
  · wram_simp
    rw [hmem₆ a (by omega), em₅, m₄ a (by omega), m₂ a ha]
  · have n1 : r ≠ res := Fin.ne_of_val_ne (by show r.val ≠ 8; omega)
    have n2 : r ≠ frontier := Fin.ne_of_val_ne (by show r.val ≠ 5; omega)
    wram_simp
    rw [k₆ r (by omega)]
    have e1 : ∀ k, ab C k ≠ r := fun k => ab_ne C k r (by omega)
    subst hy₅
    have n3 : r ≠ dg := Fin.ne_of_val_ne (by show r.val ≠ 7; omega)
    have n4 : r ≠ pP := Fin.ne_of_val_ne (by show r.val ≠ 10; omega)
    wram_simp
    exact back₄ r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 9; omega)) n2
  · wram_simp
    rw [k₆ flag (by simp)]
    subst hy₅
    wram_simp
    exact back₄ flag (by simp) (by simp) (by simp)

set_option maxHeartbeats 16000000 in
/-- **The coset action of Luk87 §6 on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in
`half`, generators `S`, `M` (degree `n` in `nn`) at `pS`, `pM` below the frontier `f`, and
`f + time C n |S| |M|` fitting a word, the program sets `flag` to `1` iff `repGuard O S M` and then
leaves `(mnPts O S M).length` in `dg` and a pointer to `mnImgs O S M` in `res`, within
`time C n |S| |M|` instructions (`MnActOut`, in the `CitedRun` shape). -/
theorem exec {w : ℕ} (x : Data (32 + KB C)) {n f : ℕ} {S M : List (Equiv.Perm (Fin n))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = n) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hM : PermListAt w x.mem (x.regs pM) M f) (hfit : Fits w (f + time C n S.length M.length)) :
    CitedRun w (program C) x frontier [pS, pM, nn, beta, half] f (time C n S.length M.length)
      fun y => MnActOut O w y.mem (y.regs flag) (y.regs dg) (y.regs res) S M (y.regs frontier) := by
  have hraw : rawB C n S.length M.length ≤ time C n S.length M.length := le_mnwEnv3 _ _ _ _
  have hrawE : rawB C n S.length M.length = RepGuardW.time C n S.length M.length +
      RepGuardW.alloc C n S.length M.length + mainT C n S.length M.length + 20 := rfl
  have hmT : 40 ≤ mainT C n S.length M.length := by unfold mainT; omega
  have gG_gK : gG (C := C) ≠ gK := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gG_gBeta : gG (C := C) ≠ gBeta := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gG_gHalf : gG (C := C) ≠ gHalf := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gG_gFr : gG (C := C) ≠ gFr := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gK_gBeta : gK (C := C) ≠ gBeta := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gK_gHalf : gK (C := C) ≠ gHalf := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gK_gFr : gK (C := C) ≠ gFr := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gBeta_gHalf : gBeta (C := C) ≠ gHalf := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gBeta_gFr : gBeta (C := C) ≠ gFr := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  have gHalf_gFr : gHalf (C := C) ≠ gFr := fun e => by
    have := congrArg Fin.val e; simp [gb] at this
  unfold CitedRun program
  refine WP.exists_execWithin ?_
  wram_exec []
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have y₁c : ∀ r : Fin (32 + KB C), r.val < 32 → r ≠ zero → y₁.regs r = x.regs r := by
    intro r hr d1
    have e1 : ∀ k, gb C k ≠ r := fun k => gb_ne C k r hr
    subst hy₁; wram_simp
  have y₁z : y₁.regs zero = 0 := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hfl₂, hmem₂, -, -, -, -, -, hframe₂⟩ :=
    RepGuardW.exec_rename C (gb C) (gb_injective C) hw y₁ (N := n) (f := f) (gG := S) (gK := M)
      (by show y₁.regs gFr = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs gHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs gG) S f; rw [em₁]; subst hy₁; wram_simp; exact hS)
      (by show PermListAt w y₁.mem (y₁.regs gK) M f; rw [em₁]; subst hy₁; wram_simp; exact hM)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ r : Fin (32 + KB C), r.val < 32 → y₂.regs r = y₁.regs r :=
    fun r hr => hframe₂ r fun k => gb_ne C k r hr
  have hfl₂' : y₂.regs gFlag = if repGuard O S M = true then 1 else 0 := hfl₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y2z : y₂.regs zero = 0 := (k₂ zero (by simp)).trans y₁z
  have y2f : y₂.regs frontier = f :=
    (k₂ frontier (by simp)).trans ((y₁c frontier (by simp) (by simp)).trans hf)
  have y2k : ∀ r : Fin (32 + KB C), r.val < 5 → y₂.regs r = x.regs r := fun r hr =>
    (k₂ r (by omega)).trans (y₁c r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 11; omega)))
  by_cases hg : repGuard O S M = true
  · rw [ite_eq_left hg] at hfl₂'
    wram_exec [hfl₂', y2z]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have y3k : ∀ r : Fin (32 + KB C), r.val < 5 → y₃.regs r = x.regs r := by
      intro r hr
      have n1 : r ≠ flag := Fin.ne_of_val_ne (by show r.val ≠ 6; omega)
      subst hy₃; wram_simp; exact y2k r hr
    have y3f : y₃.regs flag = 1 := by subst hy₃; wram_simp [hfl₂']
    have y3fr : y₃.regs frontier = f := by subst hy₃; wram_simp [y2f]
    obtain ⟨y₄, hy₄, hdg₄, hres₄, hlo₄, hhi₄, hmem₄, hk₄, hfl₄⟩ :=
      main_exec C hw y₃ (n := n) (f := f) hg ((y3k beta (by simp)).trans hbeta)
        ((y3k half (by simp)).trans hhalf) y3fr ((y3k nn (by simp)).trans hnn)
        (by rw [y3k pS (by simp)]; exact hS.mono_mem fun a ha => by rw [em₃, m₂ a ha])
        (by rw [y3k pM (by simp)]; exact hM.mono_mem fun a ha => by rw [em₃, m₂ a ha])
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₄ ?_
    refine ⟨by omega, ⟨?_, fun _ => ⟨hdg₄, hres₄⟩⟩, hlo₄, by omega, fun a ha => ?_,
      fun r hr => ?_⟩
    · rw [hfl₄, y3f, ite_eq_left hg]
    · rw [hmem₄ a ha, em₃, m₂ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rw [hk₄ _ (by simp), y3k _ (by simp)]
  · rw [ite_eq_right hg] at hfl₂'
    wram_exec [hfl₂', y2z, y2f]
    refine ⟨⟨?_, fun h => absurd h hg⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact m₂ a ha, fun r hr => ?_⟩
    · wram_simp [hfl₂']
      rw [ite_eq_right hg]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> wram_simp <;> exact y2k _ (by simp)

/-- `MnActW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' : ℕ} {g : Fin (32 + KB C) → Fin r'} (hg : g.Injective) {w : ℕ}
    (x : Data r') {n f : ℕ} {S M : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = n)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hM : PermListAt w x.mem (x.regs (g pM)) M f)
    (hfit : Fits w (f + time C n S.length M.length)) :
    CitedRunIn g w (program C) x frontier [pS, pM, nn, beta, half] f (time C n S.length M.length)
      fun y => MnActOut O w y.mem (y.regs flag) (y.regs dg) (y.regs res) S M (y.regs frontier) :=
  (exec C (x.comap g) hw hbeta hhalf hf hnn hS hM hfit).rename hg

end MnActW

/-- **The coset action of Luk87 §6 as a `MnActCodeW`** (the interface of `SocleWCodes.lean`), from
a membership code `C`. -/
def mnActCodeW {O : MembershipOracle} (C : MembershipCode O) : MnActCodeW O where
  r := 32 + MnActW.KB C
  code := MnActW.program C
  pS := MnActW.pS
  pM := MnActW.pM
  nn := MnActW.nn
  beta := MnActW.beta
  half := MnActW.half
  frontier := MnActW.frontier
  flag := MnActW.flag
  dg := MnActW.dg
  res := MnActW.res
  roles_nodup := by simp [Fin.ext_iff]
  time := MnActW.time C
  time_mono := fun hn hs ht => MnActW.time_mono C hn hs ht
  exec := fun {_} x {_ _} {_ _} hw hbeta hhalf hf hnn hS hM hfit =>
    MnActW.exec C x hw hbeta hhalf hf hnn hS hM hfit

/-- **One fixed program**: the code of `mnActCodeW C` is `MnActW.program C`. -/
theorem mnActCodeW_code {O : MembershipOracle} (C : MembershipCode O) :
    (mnActCodeW C).code = MnActW.program C := rfl

end ShortestVectorLIP.WordRAM.KL90W
