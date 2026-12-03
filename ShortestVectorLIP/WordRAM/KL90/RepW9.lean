import ShortestVectorLIP.WordRAM.KL90.RepW8

/-!
# [LST26, Thm. 2.11] on the word RAM (stage W6): the procedure

Word-RAM (Level W) refinement of `simpleQuotRun O gG gK` of `Algorithm/KL90/RepOracle.lean`, the
procedure behind `kl90SimpleQuotientRepOracle O`. No result of the paper is proved here.

## Level F

* `length_pos_of_repGuard`: under the guard `gG` is not empty (the degree `N` is read from its first
  permutation); `simpleQuotRun_of_not_repGuard`: `⟨0, []⟩` otherwise;
* `length_ctSub_le`: `|ctSub O gG gK| ≤ N² + |gK|`;
* **`simpleQuotRun_eq_finOut`**: under the guard, the procedure is the last step `finOut` on the
  images of `gG` under the action on the capped coset enumeration (fuel and cap `N`) of the climb
  from `ctSub` over the capped coset enumeration of `ctSub` (both enumerations are exact under the
  guard: `length_actOrbit_le_of_ctSub`, `maxSub_spec`), as computed by the program.

## Program

* `RepW C` (`32 + RB C` registers, `RB C = 32 + FinRepW.FB C`; own registers below `32`; the guard,
  `CtSubW`, `CosetPtsW`, `ClimbW`, `ActImagesW` and `FinRepW` in one bank at `32`): the guard
  `RepGuardW`; if it fails, `⟨0, []⟩`; otherwise `N` from the first generator of `G`, `H₀ = ctSub`
  (`CtSubW`), its coset points `ys` (`CosetPtsW`, cap `N`), the climb `M` (`ClimbW`), the coset
  points `Z` of `M` (`CosetPtsW`, cap `N`), the images `T` of `gG` (`ActImagesW`), and `finOut O T`
  (`FinRepW`, degree `|Z|`). **`DegPermListAt` of `simpleQuotRun O gG gK`.** The costs of the calls
  after `CtSubW` are taken at their worst over the possible lengths (`env1`, `FinRepW.env2`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW

/-! ### Level F -/

section RepTopF

variable (O : MembershipOracle) {N : ℕ}

/-- Under the guard, `G` has a generator. -/
theorem length_pos_of_repGuard {gG gK : List (Equiv.Perm (Fin N))}
    (h : repGuard O gG gK = true) : 0 < gG.length := by
  cases gG with
  | nil => simp [repGuard, subB] at h
  | cons g gs => simp

/-- Without the guard, the procedure returns `⟨0, []⟩`. -/
theorem simpleQuotRun_of_not_repGuard {gG gK : List (Equiv.Perm (Fin N))}
    (h : repGuard O gG gK = false) : simpleQuotRun O gG gK = ⟨0, []⟩ := by
  unfold simpleQuotRun
  simp [h]

/-- The subgroup of the coset trick has at most `N² + |gK|` generators. -/
theorem length_ctSub_le (gG gK : List (Equiv.Perm (Fin N))) :
    (ctSub O gG gK).length ≤ N * N + gK.length := by
  unfold ctSub
  split
  · rename_i j _
    rw [ctGens_eq_perms, List.length_append]
    have := RemRadF.length_perms_pstabChain_le O gG (firstPts N (j + 1))
    omega
  · omega

/-- **The procedure under the guard**, in the form computed by the program. -/
theorem simpleQuotRun_eq_finOut {gG gK : List (Equiv.Perm (Fin N))}
    (hg : repGuard O gG gK = true) :
    simpleQuotRun O gG gK = finOut O (gG.map fun g => KL90.permOfFn (inducedFunA (fun g x => g * x)
      (cosetRel O (climb O gG (ctSub O gG gK) (cosetPtsCap O gG (ctSub O gG gK) N)))
      (cosetPtsCap O gG (climb O gG (ctSub O gG gK) (cosetPtsCap O gG (ctSub O gG gK) N)) N)
      g)) := by
  obtain ⟨hK, hlt⟩ := repGuard_iff.1 hg
  have h1 : cosetPtsCap O gG (ctSub O gG gK) N = cosetPts O gG (ctSub O gG gK) N :=
    cosetPtsCap_eq O (length_actOrbit_le_of_ctSub hK hlt le_rfl)
  have h2 : climb O gG (ctSub O gG gK) (cosetPts O gG (ctSub O gG gK) N) = maxSub O gG gK := rfl
  have h3 : cosetPtsCap O gG (maxSub O gG gK) N = maxPts O gG gK :=
    cosetPtsCap_eq O (maxSub_spec hK hlt).2.2.2.2
  rw [h1, h2, h3, map_inducedFunA_eq (fun g x => g * x) (fun _ _ => rfl),
    simpleQuotRun_of_repGuard hg]
  show _ = finOut O (maxGens O gG gK)
  unfold finOut
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (List.map_map (g := (KL90.finRep O (maxGens O gG gK)).2) (f := maxImg O gG gK)
    (l := gG)).symm

end RepTopF

/-! ### `RepW` -/

namespace RepW

variable {O : MembershipOracle}

/-- The largest value of `g i` over `i < n`. -/
def env1 (n : ℕ) (g : ℕ → ℕ) : ℕ := (Finset.range n).sup g

theorem le_env1 {n i : ℕ} (g : ℕ → ℕ) (hi : i < n) : g i ≤ env1 n g :=
  Finset.le_sup (f := g) (Finset.mem_range.2 hi)

/-- The size of the shared bank: the layout of `FinRepW`. -/
abbrev RB (C : MembershipCode O) : ℕ := 32 + FinRepW.FB C

/-- The shared bank: register `j` is register `32 + j`. -/
def rb (C : MembershipCode O) {k : ℕ} (hk : k ≤ RB C) (j : Fin k) : Fin (32 + RB C) :=
  ⟨32 + j.val, by have := j.2; omega⟩

theorem rb_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ RB C) : (rb C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [rb] at this; exact Fin.ext (by omega)

theorem rb_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ RB C) (j : Fin k) (i : Fin (32 + RB C))
    (hi : i.val < 32) : rb C hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [rb] at this; omega

theorem leG (C : MembershipCode O) : 16 + RepGuardW.bk C ≤ RB C := by
  unfold RB FinRepW.FB SearchW.KB AltDegW.K OrderW.bk RepGuardW.bk
  omega

theorem leT (C : MembershipCode O) : 16 + CtSubW.bk C ≤ RB C := by
  unfold RB FinRepW.FB SearchW.KB AltDegW.K CtSubW.bk OrderW.bk
  omega

theorem leC (C : MembershipCode O) : 16 + CosetPtsW.bk C ≤ RB C := by
  have h : ActOrbitW.bk elemActCode (cosetEqCode C) = max 15 (44 + C.r) := rfl
  unfold RB FinRepW.FB SearchW.KB AltDegW.K OrderW.bk CosetPtsW.bk CosetPtsW.ob
  omega

theorem leL (C : MembershipCode O) : 16 + ClimbW.bk C ≤ RB C := by
  unfold RB FinRepW.FB SearchW.KB AltDegW.K OrderW.bk ClimbW.bk
  omega

theorem leI (C : MembershipCode O) : 48 + ActOrbitW.bk elemActCode (cosetEqCode C) ≤ RB C := by
  have h : ActOrbitW.bk elemActCode (cosetEqCode C) = max 15 (44 + C.r) := rfl
  unfold RB FinRepW.FB SearchW.KB AltDegW.K OrderW.bk
  omega

theorem leF (C : MembershipCode O) : 32 + FinRepW.FB C ≤ RB C := le_rfl

/-- `RepGuardW` in the bank. -/
abbrev gb (C : MembershipCode O) : Fin (16 + RepGuardW.bk C) → Fin (32 + RB C) := rb C (leG C)
/-- `CtSubW` in the bank. -/
abbrev tb (C : MembershipCode O) : Fin (16 + CtSubW.bk C) → Fin (32 + RB C) := rb C (leT C)
/-- `CosetPtsW` in the bank. -/
abbrev cb (C : MembershipCode O) : Fin (16 + CosetPtsW.bk C) → Fin (32 + RB C) := rb C (leC C)
/-- `ClimbW` in the bank. -/
abbrev lb (C : MembershipCode O) : Fin (16 + ClimbW.bk C) → Fin (32 + RB C) := rb C (leL C)
/-- `ActImagesW` in the bank. -/
abbrev ib (C : MembershipCode O) :
    Fin (48 + ActOrbitW.bk elemActCode (cosetEqCode C)) → Fin (32 + RB C) := rb C (leI C)
/-- `FinRepW` in the bank. -/
abbrev fb (C : MembershipCode O) : Fin (32 + FinRepW.FB C) → Fin (32 + RB C) := rb C (leF C)

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `gG` of `G` (`PermListAt`; preserved). -/
abbrev pG : Fin (32 + RB C) := ⟨0, by omega⟩
/-- Input: the generators `gK` of `K` (`PermListAt`; preserved). -/
abbrev pK : Fin (32 + RB C) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + RB C) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + RB C) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + RB C) := ⟨4, by omega⟩
/-- Output: the address of the degree and the images (`DegPermListAt`). -/
abbrev res : Fin (32 + RB C) := ⟨5, by omega⟩
/-- The guard. -/
abbrev flag : Fin (32 + RB C) := ⟨6, by omega⟩
/-- The degree `N`. -/
abbrev nn : Fin (32 + RB C) := ⟨7, by omega⟩
/-- The address of `ctSub O gG gK`. -/
abbrev pH0 : Fin (32 + RB C) := ⟨8, by omega⟩
/-- The address of its coset points. -/
abbrev pY : Fin (32 + RB C) := ⟨9, by omega⟩
/-- The address of the climb. -/
abbrev pM : Fin (32 + RB C) := ⟨10, by omega⟩
/-- The address of the coset points of the climb. -/
abbrev pZ : Fin (32 + RB C) := ⟨11, by omega⟩
/-- The address of the images. -/
abbrev pT : Fin (32 + RB C) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev a : Fin (32 + RB C) := ⟨13, by omega⟩
/-- Scratch. -/
abbrev b : Fin (32 + RB C) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + RB C) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + RB C) := ⟨16, by omega⟩

/-- Bank register `RepGuardW.pG`. -/
abbrev qG : Fin (32 + RB C) := ⟨32, by unfold RB; omega⟩
/-- Bank register `RepGuardW.pK`. -/
abbrev qK : Fin (32 + RB C) := ⟨33, by unfold RB; omega⟩
/-- Bank register `RepGuardW.beta`. -/
abbrev qB : Fin (32 + RB C) := ⟨34, by unfold RB; omega⟩
/-- Bank register `RepGuardW.half`. -/
abbrev qH : Fin (32 + RB C) := ⟨35, by unfold RB; omega⟩
/-- Bank register `RepGuardW.frontier`. -/
abbrev qF : Fin (32 + RB C) := ⟨36, by unfold RB; omega⟩
/-- Bank register `RepGuardW.flag`. -/
abbrev qFl : Fin (32 + RB C) := ⟨37, by unfold RB; omega⟩
/-- Bank register `CtSubW.pG`. -/
abbrev tG : Fin (32 + RB C) := ⟨32, by unfold RB; omega⟩
/-- Bank register `CtSubW.pK`. -/
abbrev tK : Fin (32 + RB C) := ⟨33, by unfold RB; omega⟩
/-- Bank register `CtSubW.nn`. -/
abbrev tN : Fin (32 + RB C) := ⟨34, by unfold RB; omega⟩
/-- Bank register `CtSubW.beta`. -/
abbrev tB : Fin (32 + RB C) := ⟨35, by unfold RB; omega⟩
/-- Bank register `CtSubW.half`. -/
abbrev tH : Fin (32 + RB C) := ⟨36, by unfold RB; omega⟩
/-- Bank register `CtSubW.frontier`. -/
abbrev tF : Fin (32 + RB C) := ⟨37, by unfold RB; omega⟩
/-- Bank register `CtSubW.res`. -/
abbrev tR : Fin (32 + RB C) := ⟨38, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.pS`. -/
abbrev oS : Fin (32 + RB C) := ⟨32, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.pH`. -/
abbrev oH : Fin (32 + RB C) := ⟨33, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.nn`. -/
abbrev oN : Fin (32 + RB C) := ⟨34, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.kf`. -/
abbrev oK : Fin (32 + RB C) := ⟨35, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.beta`. -/
abbrev oB : Fin (32 + RB C) := ⟨36, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.half`. -/
abbrev oHf : Fin (32 + RB C) := ⟨37, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.frontier`. -/
abbrev oF : Fin (32 + RB C) := ⟨38, by unfold RB; omega⟩
/-- Bank register `CosetPtsW.res`. -/
abbrev oR : Fin (32 + RB C) := ⟨39, by unfold RB; omega⟩
/-- Bank register `ClimbW.pG`. -/
abbrev lG : Fin (32 + RB C) := ⟨32, by unfold RB; omega⟩
/-- Bank register `ClimbW.pH`. -/
abbrev lH : Fin (32 + RB C) := ⟨33, by unfold RB; omega⟩
/-- Bank register `ClimbW.pY`. -/
abbrev lY : Fin (32 + RB C) := ⟨34, by unfold RB; omega⟩
/-- Bank register `ClimbW.beta`. -/
abbrev lB : Fin (32 + RB C) := ⟨35, by unfold RB; omega⟩
/-- Bank register `ClimbW.half`. -/
abbrev lHf : Fin (32 + RB C) := ⟨36, by unfold RB; omega⟩
/-- Bank register `ClimbW.frontier`. -/
abbrev lF : Fin (32 + RB C) := ⟨37, by unfold RB; omega⟩
/-- Bank register `ClimbW.res`. -/
abbrev lR : Fin (32 + RB C) := ⟨38, by unfold RB; omega⟩
/-- Bank register `ActImagesW.pS`. -/
abbrev iS : Fin (32 + RB C) := ⟨32, by unfold RB; omega⟩
/-- Bank register `ActImagesW.pP`. -/
abbrev iP : Fin (32 + RB C) := ⟨33, by unfold RB; omega⟩
/-- Bank register `ActImagesW.pc`. -/
abbrev iC : Fin (32 + RB C) := ⟨34, by unfold RB; omega⟩
/-- Bank register `ActImagesW.nn`. -/
abbrev iN : Fin (32 + RB C) := ⟨35, by unfold RB; omega⟩
/-- Bank register `ActImagesW.beta`. -/
abbrev iB : Fin (32 + RB C) := ⟨36, by unfold RB; omega⟩
/-- Bank register `ActImagesW.half`. -/
abbrev iH : Fin (32 + RB C) := ⟨37, by unfold RB; omega⟩
/-- Bank register `ActImagesW.frontier`. -/
abbrev iF : Fin (32 + RB C) := ⟨38, by unfold RB; omega⟩
/-- Bank register `ActImagesW.res`. -/
abbrev iR : Fin (32 + RB C) := ⟨39, by unfold RB; omega⟩
/-- Bank register `FinRepW.pT`. -/
abbrev fT : Fin (32 + RB C) := ⟨32, by unfold RB; omega⟩
/-- Bank register `FinRepW.nn`. -/
abbrev fN : Fin (32 + RB C) := ⟨33, by unfold RB; omega⟩
/-- Bank register `FinRepW.beta`. -/
abbrev fB : Fin (32 + RB C) := ⟨34, by unfold RB; omega⟩
/-- Bank register `FinRepW.half`. -/
abbrev fH : Fin (32 + RB C) := ⟨35, by unfold RB; omega⟩
/-- Bank register `FinRepW.frontier`. -/
abbrev fF : Fin (32 + RB C) := ⟨36, by unfold RB; omega⟩
/-- Bank register `FinRepW.res`. -/
abbrev fR : Fin (32 + RB C) := ⟨37, by unfold RB; omega⟩

end Regs

/-- `RepGuardW` in its bank. -/
def guardCode (C : MembershipCode O) : Code .standard (32 + RB C) :=
  (RepGuardW.program C).rename (gb C)

/-- `CtSubW` in its bank. -/
def ctCode (C : MembershipCode O) : Code .standard (32 + RB C) := (CtSubW.program C).rename (tb C)

/-- `CosetPtsW` in its bank. -/
def cosetCode (C : MembershipCode O) : Code .standard (32 + RB C) :=
  (CosetPtsW.program C).rename (cb C)

/-- `ClimbW` in its bank. -/
def climbCode (C : MembershipCode O) : Code .standard (32 + RB C) :=
  (ClimbW.program C).rename (lb C)

/-- `ActImagesW` (left multiplication, same coset) in its bank. -/
def imgCode (C : MembershipCode O) : Code .standard (32 + RB C) :=
  (ActImagesW.program elemActCode (cosetEqCode C)).rename (ib C)

/-- `FinRepW` in its bank. -/
def finCode (C : MembershipCode O) : Code .standard (32 + RB C) :=
  (FinRepW.program C).rename (fb C)

/-- The constants and the guard (`flag`). -/
def headCode (C : MembershipCode O) : Code .standard (32 + RB C) := ram[
  one ← #1; zero ← #0;
  qG ← pG; qK ← pK; qB ← beta; qH ← half; qF ← frontier; ⟪guardCode C⟫; flag ← qFl ]

/-- The output `⟨0, []⟩` (three cells at the frontier). -/
def nullCode (C : MembershipCode O) : Code .standard (32 + RB C) := ram[
  res ← frontier; *res ← zero; a ← res + one; b ← a + one; *a ← b; *b ← zero;
  frontier ← b + one ]

/-- `N` from the first generator of `G`, `ctSub`, its coset points, and the climb. -/
def partA (C : MembershipCode O) : Code .standard (32 + RB C) := ram[
  a ← pG + one; a ← *a; nn ← *a;
  tG ← pG; tK ← pK; tN ← nn; tB ← beta; tH ← half; tF ← frontier; ⟪ctCode C⟫;
  pH0 ← tR; frontier ← tF;
  oS ← pG; oH ← pH0; oN ← nn; oK ← nn; oB ← beta; oHf ← half; oF ← frontier; ⟪cosetCode C⟫;
  pY ← oR; frontier ← oF;
  lG ← pG; lH ← pH0; lY ← pY; lB ← beta; lHf ← half; lF ← frontier; ⟪climbCode C⟫;
  pM ← lR; frontier ← lF ]

/-- The coset points of the climb, the images, and the last step. -/
def partB (C : MembershipCode O) : Code .standard (32 + RB C) := ram[
  oS ← pG; oH ← pM; oN ← nn; oK ← nn; oB ← beta; oHf ← half; oF ← frontier; ⟪cosetCode C⟫;
  pZ ← oR; frontier ← oF;
  iS ← pG; iP ← pZ; iC ← pM; iN ← nn; iB ← beta; iH ← half; iF ← frontier; ⟪imgCode C⟫;
  pT ← iR; frontier ← iF;
  b ← *pZ; fT ← pT; fN ← b; fB ← beta; fH ← half; fF ← frontier; ⟪finCode C⟫;
  res ← fR; frontier ← fF ]

/-- **[LST26, Thm. 2.11] on the word RAM** (`simpleQuotRun O gG gK`). -/
def program (C : MembershipCode O) : Code .standard (32 + RB C) := ram[
  ⟪headCode C⟫; if flag = zero then [ ⟪nullCode C⟫ ] else [ ⟪partA C⟫; ⟪partB C⟫ ] ]

/-! #### Costs -/

/-- The bound on the number of coset points with cap `N`. -/
def yB (N a : ℕ) : ℕ := max 1 (N * (a + 1))

/-- A strict bound on the number of generators of the climb. -/
def mBd (N a b : ℕ) : ℕ := N * N + b + yB N a + 1

/-- The worst instruction bound of the first coset points. -/
def cos1T (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  env1 (N * N + b + 1) fun h => CosetPtsW.time C N a h N

/-- The worst cells of the first coset points. -/
def cos1A (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  env1 (N * N + b + 1) fun h => CosetPtsW.alloc C N a h N

/-- The worst instruction bound of the climb. -/
def climbT (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  FinRepW.env2 (N * N + b + 1) (yB N a + 1) fun h l => ClimbW.time C N a h l

/-- The worst cells of the climb. -/
def climbA (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  FinRepW.env2 (N * N + b + 1) (yB N a + 1) fun h l => ClimbW.alloc C N h l

/-- The worst instruction bound of the second coset points. -/
def cos2T (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  env1 (mBd N a b) fun h => CosetPtsW.time C N a h N

/-- The worst cells of the second coset points. -/
def cos2A (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  env1 (mBd N a b) fun h => CosetPtsW.alloc C N a h N

/-- The worst instruction bound of the images. -/
def imgT (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  FinRepW.env2 (mBd N a b) (yB N a + 1) fun h m =>
    ActImagesW.time elemActCode (cosetEqCode C) N a m h 0

/-- The worst cells of the images. -/
def imgA (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  FinRepW.env2 (mBd N a b) (yB N a + 1) fun h m =>
    ActImagesW.alloc elemActCode (cosetEqCode C) N a m h 0

/-- The worst instruction bound of the last step. -/
def finT (C : MembershipCode O) (N a : ℕ) : ℕ := env1 (yB N a + 1) fun p => FinRepW.time C p a

/-- The worst cells of the last step. -/
def finA (C : MembershipCode O) (N a : ℕ) : ℕ := env1 (yB N a + 1) fun p => FinRepW.alloc C p a

/-- The instruction bound of `partA`. -/
def partAT (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  CtSubW.time C N a b + cos1T C N a b + climbT C N a b + 40

/-- The cells of `partA`. -/
def partAA (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  CtSubW.alloc C N a b + cos1A C N a b + climbA C N a b

/-- The instruction bound of `partB`. -/
def partBT (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  cos2T C N a b + imgT C N a b + finT C N a + 40

/-- The cells of `partB`. -/
def partBA (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  cos2A C N a b + imgA C N a b + finA C N a

/-- **The instruction bound** for degree `N`, `a = |gG|`, `b = |gK|`. -/
def time (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  RepGuardW.time C N a b + partAT C N a b + partBT C N a b + 50

/-- **The cells used** for degree `N`, `a = |gG|`, `b = |gK|`. -/
def alloc (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  RepGuardW.alloc C N a b + partAA C N a b + partBA C N a b + 3

/-! #### The pieces -/

set_option maxHeartbeats 4000000 in
/-- **The guard** (`flag`), with the constants; frontier and memory below it unchanged. -/
theorem head_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + RB C)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + RepGuardW.alloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w (headCode C) x y (RepGuardW.time C N gG.length gK.length + 20) ∧
      y.regs flag = (if repGuard O gG gK = true then 1 else 0) ∧ y.regs one = 1 ∧
      y.regs zero = 0 ∧ y.regs frontier = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + RB C), q.val < 6 → y.regs q = x.regs q := by
  have f1 : Fits w 1 := fits_one (by omega)
  have f0 : Fits w 0 := fits_zero w
  unfold headCode
  wram_exec [hf, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (RepGuardW.exec C hw (y₁.comap (gb C)) (N := N) (f := f) (gG := gG) (gK := gK)
      (by show y₁.regs qF = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs qB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs qH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs qG) gG f; subst hy₁; wram_simp; exact hG)
      (by show PermListAt w y₁.mem (y₁.regs qK) gK f; subst hy₁; wram_simp; exact hK)
      hfit)
    renamed (rb_injective C _) with y₂ ⟨⟨hfl₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + RB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => rb_ne C _ j q hq
  have hfl₂' : y₂.regs qFl = (if repGuard O gG gK = true then 1 else 0) := hfl₂
  wram_exec [hfl₂']
  refine ⟨by wram_simp, ?_, ?_, ?_, fun a ha => by wram_simp; rw [hmem₂ a ha, em₁],
    fun q hq => ?_⟩
  · wram_simp; rw [k₂ one (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ zero (by simp)]; subst hy₁; wram_simp
  · wram_simp; rw [k₂ frontier (by simp)]; subst hy₁; wram_simp [hf]
  · have e1 : q ≠ flag := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have e2 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 15; omega)
    have e3 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have b0 : q ≠ qG := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ qK := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ qB := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ qH := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b4 : q ≠ qF := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    wram_simp
    rw [k₂ q (by omega)]; subst hy₁; wram_simp

set_option maxHeartbeats 1000000 in
/-- **The output `⟨0, []⟩`.** -/
theorem null_exec (C : MembershipCode O) {w : ℕ} (x : Data (32 + RB C)) {F : ℕ}
    (hF : x.regs frontier = F) (h1 : x.regs one = 1) (h0 : x.regs zero = 0)
    (hfit : Fits w (F + 3)) :
    ∃ y, ExecWithin w (nullCode C) x y 10 ∧
      DegPermListAt w y.mem (y.regs res) ⟨0, []⟩ (y.regs frontier) ∧ y.regs frontier = F + 3 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (32 + RB C), q.val < 4 → y.regs q = x.regs q := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold nullCode
  wram_exec [hF, h1, h0]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ⟨by wram_simp; simp, by wram_simp; simp, ?_⟩⟩,
    by wram_simp, fun a ha => by wram_simp, fun q hq => ?_⟩
  · intro k hk
    simp at hk
  · have e1 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have e2 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
    have e3 : q ≠ a := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
    have e4 : q ≠ b := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
    wram_simp

set_option maxHeartbeats 8000000 in
/-- **`partA`**: `N`, `ctSub`, its coset points (cap `N`) and the climb. -/
theorem partA_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + RB C)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (h1 : x.regs one = 1)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hg : 0 < gG.length) (hfit : Fits w (f + partAA C N gG.length gK.length)) :
    ∃ y, ExecWithin w (partA C) x y (partAT C N gG.length gK.length) ∧ y.regs nn = N ∧
      PermListAt w y.mem (y.regs pM)
        (climb O gG (ctSub O gG gK) (cosetPtsCap O gG (ctSub O gG gK) N)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + partAA C N gG.length gK.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + RB C), q.val < 4 → y.regs q = x.regs q := by
  set H₀ := ctSub O gG gK with hH₀
  set ys := cosetPtsCap O gG H₀ N with hys
  have hH₀l : H₀.length < N * N + gK.length + 1 := by
    have := length_ctSub_le O gG gK
    rw [← hH₀] at this
    omega
  have hysl : ys.length < yB N gG.length + 1 := by
    have := length_cosetPtsCap_le O gG H₀ N
    rw [← hys] at this
    unfold yB; omega
  have hC1T : CosetPtsW.time C N gG.length H₀.length N ≤ cos1T C N gG.length gK.length :=
    le_env1 (fun h => CosetPtsW.time C N gG.length h N) hH₀l
  have hC1A : CosetPtsW.alloc C N gG.length H₀.length N ≤ cos1A C N gG.length gK.length :=
    le_env1 (fun h => CosetPtsW.alloc C N gG.length h N) hH₀l
  have hLT : ClimbW.time C N gG.length H₀.length ys.length ≤ climbT C N gG.length gK.length :=
    FinRepW.le_env2 (fun h l => ClimbW.time C N gG.length h l) hH₀l hysl
  have hLA : ClimbW.alloc C N H₀.length ys.length ≤ climbA C N gG.length gK.length :=
    FinRepW.le_env2 (fun h l => ClimbW.alloc C N h l) hH₀l hysl
  have hpAA : partAA C N gG.length gK.length = CtSubW.alloc C N gG.length gK.length +
      cos1A C N gG.length gK.length + climbA C N gG.length gK.length := rfl
  have hpAT : partAT C N gG.length gK.length = CtSubW.time C N gG.length gK.length +
      cos1T C N gG.length gK.length + climbT C N gG.length gK.length + 40 := rfl
  -- the degree from the first generator
  obtain ⟨P1, hP1⟩ : ∃ v, x.mem (x.regs pG + 1) = v := ⟨_, rfl⟩
  have hN : x.mem P1 = N := by
    have := (hG.2.2 0 hg).2.1
    rw [Nat.add_zero, hP1] at this
    exact this
  have fG1 : Fits w (x.regs pG + 1) := hfit.of_le (by have := hG.1; omega)
  unfold partA
  wram_exec [h1, hP1, hN, hf, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (CtSubW.exec C hw (y₁.comap (tb C)) (N := N) (f := f) (gG := gG) (gK := gK)
      (by show y₁.regs tF = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs tN = N; subst hy₁; wram_simp)
      (by show y₁.regs tB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs tH = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs tG) gG f; subst hy₁; wram_simp; exact hG)
      (by show PermListAt w y₁.mem (y₁.regs tK) gK f; subst hy₁; wram_simp; exact hK)
      (hfit.of_le (by omega)))
    renamed (rb_injective C _) with y₂ ⟨⟨hH₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + RB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => rb_ne C _ j q hq
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs tR = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs tF = v := ⟨_, rfl⟩
  have hH₂' : PermListAt w y₂.mem R₂ H₀ F₂ := by rw [← hR₂, ← hF₂]; exact hH₂
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + CtSubW.alloc C N gG.length gK.length := by rw [← hF₂]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have own₂ : ∀ q : Fin (32 + RB C), q.val < 32 → y₂.regs q = y₁.regs q := k₂
  have y₂nn : y₂.regs nn = N := by rw [own₂ nn (by simp)]; subst hy₁; wram_simp
  have y₂pG : y₂.regs pG = x.regs pG := by rw [own₂ pG (by simp)]; subst hy₁; wram_simp
  have y₂beta : y₂.regs beta = radix w := by rw [own₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [own₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have hG₂ : PermListAt w y₂.mem (x.regs pG) gG F₂ := (hG.mono_mem m₂).mono hlo₂'
  wram_exec [hR₂, hF₂, y₂nn, y₂pG, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (CosetPtsW.exec C hw (y₃.comap (cb C)) (N := N) (f := F₂) (K := N) (S := gG) (H := H₀)
      (by show y₃.regs oF = F₂; subst hy₃; wram_simp)
      (by show y₃.regs oN = N; subst hy₃; wram_simp)
      (by show y₃.regs oK = N; subst hy₃; wram_simp)
      (by show y₃.regs oB = radix w; subst hy₃; wram_simp)
      (by show y₃.regs oHf = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs oS) gG F₂; rw [em₃]; subst hy₃; wram_simp; exact hG₂)
      (by show PermListAt w y₃.mem (y₃.regs oH) H₀ F₂; rw [em₃]; subst hy₃; wram_simp
          exact hH₂')
      (hfit.of_le (by omega)))
    renamed (rb_injective C _) with y₄ ⟨⟨hY₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (32 + RB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun j => rb_ne C _ j q hq
  obtain ⟨R₄, hR₄⟩ : ∃ v, y₄.regs oR = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs oF = v := ⟨_, rfl⟩
  have hY₄' : PermListAt w y₄.mem R₄ ys F₄ := by rw [← hR₄, ← hF₄]; exact hY₄
  have hlo₄' : F₂ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₂ + CosetPtsW.alloc C N gG.length H₀.length N := by rw [← hF₄]; exact hhi₄
  have m₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have y₄pG : y₄.regs pG = x.regs pG := by rw [k₄ pG (by simp)]; subst hy₃; wram_simp [y₂pG]
  have y₄pH0 : y₄.regs pH0 = R₂ := by rw [k₄ pH0 (by simp)]; subst hy₃; wram_simp
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by simp)]; subst hy₃; wram_simp [y₂beta]
  have y₄half : y₄.regs half = w / 2 := by rw [k₄ half (by simp)]; subst hy₃; wram_simp [y₂half]
  have y₄nn : y₄.regs nn = N := by rw [k₄ nn (by simp)]; subst hy₃; wram_simp [y₂nn]
  have hG₄ : PermListAt w y₄.mem (x.regs pG) gG F₄ := (hG₂.mono_mem m₄).mono hlo₄'
  have hH₄ : PermListAt w y₄.mem R₂ H₀ F₄ := (hH₂'.mono_mem m₄).mono hlo₄'
  wram_exec [hR₄, hF₄, y₄pG, y₄pH0, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (ClimbW.exec C hw (y₅.comap (lb C)) (N := N) (f := F₄) (gG := gG) (H := H₀) (ys := ys)
      (by show y₅.regs lF = F₄; subst hy₅; wram_simp)
      (by show y₅.regs lB = radix w; subst hy₅; wram_simp)
      (by show y₅.regs lHf = w / 2; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs lG) gG F₄; rw [em₅]; subst hy₅; wram_simp; exact hG₄)
      (by show PermListAt w y₅.mem (y₅.regs lH) H₀ F₄; rw [em₅]; subst hy₅; wram_simp; exact hH₄)
      (by show PermListAt w y₅.mem (y₅.regs lY) ys F₄; rw [em₅]; subst hy₅; wram_simp; exact hY₄')
      (hfit.of_le (by omega)))
    renamed (rb_injective C _) with y₆ ⟨⟨hM₆, hlo₆, hhi₆, hmem₆, -, -, -, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (32 + RB C), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun j => rb_ne C _ j q hq
  obtain ⟨R₆, hR₆⟩ : ∃ v, y₆.regs lR = v := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs lF = v := ⟨_, rfl⟩
  have hM₆' : PermListAt w y₆.mem R₆ (climb O gG H₀ ys) F₆ := by rw [← hR₆, ← hF₆]; exact hM₆
  have hlo₆' : F₄ ≤ F₆ := by rw [← hF₆]; exact hlo₆
  have hhi₆' : F₆ ≤ F₄ + ClimbW.alloc C N H₀.length ys.length := by rw [← hF₆]; exact hhi₆
  have y₆nn : y₆.regs nn = N := by rw [k₆ nn (by simp)]; subst hy₅; wram_simp [y₄nn]
  have back : ∀ q : Fin (32 + RB C), q.val < 4 → y₆.regs q = x.regs q := by
    intro q hq
    have e1 : q ≠ a := Fin.ne_of_val_ne (by show q.val ≠ 13; omega)
    have e2 : q ≠ nn := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have e3 : q ≠ pH0 := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have e4 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have e5 : q ≠ pY := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have b0 : q ≠ ⟨32, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ ⟨33, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ ⟨34, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ ⟨35, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b4 : q ≠ ⟨36, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b5 : q ≠ ⟨37, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have b6 : q ≠ ⟨38, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    rw [k₆ q (by omega)]; subst hy₅; wram_simp
    rw [k₄ q (by omega)]; subst hy₃; wram_simp
    rw [k₂ q (by omega)]; subst hy₁; wram_simp
  wram_exec [hR₆, hF₆]
  refine ⟨by wram_simp [y₆nn], by wram_simp; exact hM₆', by wram_simp; omega,
    by wram_simp; rw [hpAA]; omega,
    fun a ha => by wram_simp; rw [hmem₆ a (by omega), em₅, m₄ a (by omega), m₂ a ha],
    fun q hq => ?_⟩
  have e1 : q ≠ pM := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
  have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
  wram_simp
  exact back q hq

set_option maxHeartbeats 8000000 in
/-- **`partB`**: the coset points `Z` of `M` (cap `N`), the images of `gG`, and the last step. -/
theorem partB_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + RB C)) {N f nb : ℕ}
    {gG M : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hn : x.regs nn = N)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hM : PermListAt w x.mem (x.regs pM) M f)
    (hMl : M.length < mBd N gG.length nb) (hfit : Fits w (f + partBA C N gG.length nb)) :
    ∃ y, ExecWithin w (partB C) x y (partBT C N gG.length nb) ∧
      DegPermListAt w y.mem (y.regs res) (finOut O (gG.map fun g => KL90.permOfFn
        (inducedFunA (fun g x => g * x) (cosetRel O M) (cosetPtsCap O gG M N) g)))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + partBA C N gG.length nb ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + RB C), q.val < 4 → y.regs q = x.regs q := by
  set Z := cosetPtsCap O gG M N with hZ
  set T := gG.map fun g => KL90.permOfFn
    (inducedFunA (fun g x => g * x) (cosetRel O M) Z g) with hTdef
  have hZl : Z.length < yB N gG.length + 1 := by
    have := length_cosetPtsCap_le O gG M N
    rw [← hZ] at this
    unfold yB; omega
  have hTl : T.length = gG.length := List.length_map _
  have hC2T : CosetPtsW.time C N gG.length M.length N ≤ cos2T C N gG.length nb :=
    le_env1 (fun h => CosetPtsW.time C N gG.length h N) hMl
  have hC2A : CosetPtsW.alloc C N gG.length M.length N ≤ cos2A C N gG.length nb :=
    le_env1 (fun h => CosetPtsW.alloc C N gG.length h N) hMl
  have hcs : permListRep.size M = M.length := rfl
  have hIT : ActImagesW.time elemActCode (cosetEqCode C) N gG.length Z.length
      (permListRep.size M) 0 ≤ imgT C N gG.length nb :=
    FinRepW.le_env2 (fun h m => ActImagesW.time elemActCode (cosetEqCode C) N gG.length m h 0)
      hMl hZl
  have hIA : ActImagesW.alloc elemActCode (cosetEqCode C) N gG.length Z.length
      (permListRep.size M) 0 ≤ imgA C N gG.length nb :=
    FinRepW.le_env2 (fun h m => ActImagesW.alloc elemActCode (cosetEqCode C) N gG.length m h 0)
      hMl hZl
  have hFT : FinRepW.time C Z.length T.length ≤ finT C N gG.length := by
    rw [hTl]; exact le_env1 (fun p => FinRepW.time C p gG.length) hZl
  have hFA : FinRepW.alloc C Z.length T.length ≤ finA C N gG.length := by
    rw [hTl]; exact le_env1 (fun p => FinRepW.alloc C p gG.length) hZl
  have hpBA : partBA C N gG.length nb = cos2A C N gG.length nb + imgA C N gG.length nb +
      finA C N gG.length := rfl
  have hpBT : partBT C N gG.length nb = cos2T C N gG.length nb + imgT C N gG.length nb +
      finT C N gG.length + 40 := rfl
  have hIAe : ActImagesW.alloc elemActCode (cosetEqCode C) N gG.length Z.length
      (permListRep.size M) 0 = 1 + gG.length + gG.length * (3 * Z.length + 2) +
        elemActCode.time N 0 + (cosetEqCode C).time N (permListRep.size M) (0 + 0) := rfl
  unfold partB
  wram_exec [hf, hn, hbeta, hhalf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (CosetPtsW.exec C hw (y₁.comap (cb C)) (N := N) (f := f) (K := N) (S := gG) (H := M)
      (by show y₁.regs oF = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs oN = N; subst hy₁; wram_simp [hn])
      (by show y₁.regs oK = N; subst hy₁; wram_simp [hn])
      (by show y₁.regs oB = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs oHf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show PermListAt w y₁.mem (y₁.regs oS) gG f; subst hy₁; wram_simp; exact hG)
      (by show PermListAt w y₁.mem (y₁.regs oH) M f; subst hy₁; wram_simp; exact hM)
      (hfit.of_le (by omega)))
    renamed (rb_injective C _) with y₂ ⟨⟨hZ₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (32 + RB C), q.val < 32 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => rb_ne C _ j q hq
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs oR = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs oF = v := ⟨_, rfl⟩
  have hZ₂' : PermListAt w y₂.mem R₂ Z F₂ := by rw [← hR₂, ← hF₂]; exact hZ₂
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + CosetPtsW.alloc C N gG.length M.length N := by rw [← hF₂]; exact hhi₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂pG : y₂.regs pG = x.regs pG := by rw [k₂ pG (by simp)]; subst hy₁; wram_simp
  have y₂pM : y₂.regs pM = x.regs pM := by rw [k₂ pM (by simp)]; subst hy₁; wram_simp
  have y₂nn : y₂.regs nn = N := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [hn]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp)]; subst hy₁; wram_simp [hbeta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp)]; subst hy₁; wram_simp [hhalf]
  have hG₂ : PermListAt w y₂.mem (x.regs pG) gG F₂ := (hG.mono_mem m₂).mono hlo₂'
  have hM₂ : PermListAt w y₂.mem (x.regs pM) M F₂ := (hM.mono_mem m₂).mono hlo₂'
  wram_exec [hR₂, hF₂, y₂pG, y₂pM, y₂nn, y₂beta, y₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (ActImagesW.exec elemActCode (cosetEqCode C) hw (y₃.comap (ib C)) (N := N) (f := F₂)
      (S := gG) (c := M) (pts := Z) (s := 0)
      (by show y₃.regs iF = F₂; subst hy₃; wram_simp)
      (by show y₃.regs iN = N; subst hy₃; wram_simp)
      (by show y₃.regs iB = radix w; subst hy₃; wram_simp)
      (by show y₃.regs iH = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs iS) gG F₂; rw [em₃]; subst hy₃; wram_simp; exact hG₂)
      (by show PermListAt w y₃.mem (y₃.regs iP) Z F₂; rw [em₃]; subst hy₃; wram_simp; exact hZ₂')
      (by show PermListAt w y₃.mem (y₃.regs iC) M F₂; rw [em₃]; subst hy₃; wram_simp; exact hM₂)
      (fun _ _ => rfl) (hfit.of_le (by omega)))
    renamed (rb_injective C _) with y₄ ⟨⟨hres₄, hI₄, hfr₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (32 + RB C), q.val < 32 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun j => rb_ne C _ j q hq
  set F₄ := F₂ + 1 + gG.length + gG.length * (3 * Z.length + 2) with hF₄
  have hres₄' : y₄.regs iR = F₂ := hres₄
  have hfr₄' : y₄.regs iF = F₄ := hfr₄
  have hI₄' : PermListAt w y₄.mem F₂ T F₄ := by rw [← hfr₄']; exact hI₄
  have m₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have y₄pZ : y₄.regs pZ = R₂ := by rw [k₄ pZ (by simp)]; subst hy₃; wram_simp
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by simp)]; subst hy₃; wram_simp [y₂beta]
  have y₄half : y₄.regs half = w / 2 := by rw [k₄ half (by simp)]; subst hy₃; wram_simp [y₂half]
  have hZlen : y₄.mem R₂ = Z.length := by
    rw [m₄ R₂ (by have := hZ₂'.1; omega)]; exact hZ₂'.2.1
  wram_exec [hres₄', hfr₄', y₄pZ, hZlen, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (FinRepW.exec C hw (y₅.comap (fb C)) (p := Z.length) (f := F₄) (T := T)
      (by show y₅.regs fF = F₄; subst hy₅; wram_simp)
      (by show y₅.regs fN = Z.length; subst hy₅; wram_simp)
      (by show y₅.regs fB = radix w; subst hy₅; wram_simp)
      (by show y₅.regs fH = w / 2; subst hy₅; wram_simp)
      (by show PermListAt w y₅.mem (y₅.regs fT) T F₄; rw [em₅]; subst hy₅; wram_simp; exact hI₄')
      (hfit.of_le (by omega)))
    renamed (rb_injective C _) with y₆ ⟨⟨hO₆, hlo₆, hhi₆, hmem₆, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin (32 + RB C), q.val < 32 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun j => rb_ne C _ j q hq
  obtain ⟨R₆, hR₆⟩ : ∃ v, y₆.regs fR = v := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs fF = v := ⟨_, rfl⟩
  have hO₆' : DegPermListAt w y₆.mem R₆ (finOut O T) F₆ := by rw [← hR₆, ← hF₆]; exact hO₆
  have hlo₆' : F₄ ≤ F₆ := by rw [← hF₆]; exact hlo₆
  have hhi₆' : F₆ ≤ F₄ + FinRepW.alloc C Z.length T.length := by rw [← hF₆]; exact hhi₆
  have back : ∀ q : Fin (32 + RB C), q.val < 4 → y₆.regs q = x.regs q := by
    intro q hq
    have e1 : q ≠ pZ := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have e2 : q ≠ pT := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    have e3 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have e4 : q ≠ b := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
    have b0 : q ≠ ⟨32, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have b1 : q ≠ ⟨33, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have b2 : q ≠ ⟨34, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    have b3 : q ≠ ⟨35, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
    have b4 : q ≠ ⟨36, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 36; omega)
    have b5 : q ≠ ⟨37, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 37; omega)
    have b6 : q ≠ ⟨38, by unfold RB; omega⟩ := Fin.ne_of_val_ne (by show q.val ≠ 38; omega)
    rw [k₆ q (by omega)]; subst hy₅; wram_simp
    rw [k₄ q (by omega)]; subst hy₃; wram_simp
    rw [k₂ q (by omega)]; subst hy₁; wram_simp
  wram_exec [hR₆, hF₆]
  refine ⟨by wram_simp; exact hO₆', by wram_simp; omega, by wram_simp; rw [hpBA]; omega,
    fun a ha => by wram_simp; rw [hmem₆ a (by omega), em₅, m₄ a (by omega), m₂ a ha],
    fun q hq => ?_⟩
  have e1 : q ≠ res := Fin.ne_of_val_ne (by show q.val ≠ 5; omega)
  have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
  wram_simp
  exact back q hq

/-! #### The procedure -/

set_option maxHeartbeats 8000000 in
/-- **[LST26, Thm. 2.11] on the word RAM.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`,
generators `gG`, `gK` (degree `N`, `PermListAt`) at `pG`, `pK` below the frontier `f`, and
`f + alloc C N |gG| |gK|` fitting a word, the program leaves in `res` the address of
`simpleQuotRun O gG gK` (`DegPermListAt`), within `time C N |gG| |gK|` instructions. The frontier
ends in `[f, f + alloc C N |gG| |gK|]`; memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + RB C)) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hK : PermListAt w x.mem (x.regs pK) gK f)
    (hfit : Fits w (f + alloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N gG.length gK.length) ∧
      DegPermListAt w y.mem (y.regs res) (simpleQuotRun O gG gK) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C N gG.length gK.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ q : Fin (32 + RB C), q.val < 4 → y.regs q = x.regs q := by
  have hal : alloc C N gG.length gK.length = RepGuardW.alloc C N gG.length gK.length +
      partAA C N gG.length gK.length + partBA C N gG.length gK.length + 3 := rfl
  have htm : time C N gG.length gK.length = RepGuardW.time C N gG.length gK.length +
      partAT C N gG.length gK.length + partBT C N gG.length gK.length + 50 := rfl
  obtain ⟨y₁, h₁, hfl₁, h1₁, h0₁, hF₁, hmem₁, hkeep₁⟩ :=
    head_exec C hw x hf hbeta hhalf hG hK (hfit.of_le (by rw [hal]; omega))
  have hG₁ : PermListAt w y₁.mem (y₁.regs pG) gG f := by
    rw [hkeep₁ pG (by simp)]; exact hG.mono_mem hmem₁
  have hK₁ : PermListAt w y₁.mem (y₁.regs pK) gK f := by
    rw [hkeep₁ pK (by simp)]; exact hK.mono_mem hmem₁
  unfold program
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin h₁ ?_)
  cases hg : repGuard O gG gK with
  | false =>
    have hfl0 : y₁.regs flag = 0 := by rw [hfl₁, hg]; rfl
    obtain ⟨y₂, h₂, hout₂, hfr₂, hmem₂, hkeep₂⟩ := null_exec C y₁ hF₁ h1₁ h0₁
      (hfit.of_le (by rw [hal]; omega))
    refine WP.branch_eq hfl0 h0₁ (fun _ => WP.of_execWithin h₂ ?_) (fun h => absurd rfl h)
    refine ⟨by rw [htm]; omega, by rw [simpleQuotRun_of_not_repGuard O hg]; exact hout₂,
      by omega, by rw [hal]; omega, fun a ha => by rw [hmem₂ a ha, hmem₁ a ha], fun q hq => ?_⟩
    rw [hkeep₂ q hq, hkeep₁ q (by omega)]
  | true =>
    have hfl1 : y₁.regs flag = 1 := by rw [hfl₁, hg]; rfl
    have hpos := length_pos_of_repGuard O hg
    obtain ⟨y₂, h₂, hn₂, hM₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ := partA_exec C hw y₁ hF₁
      ((hkeep₁ beta (by simp)).trans hbeta) ((hkeep₁ half (by simp)).trans hhalf) h1₁ hG₁ hK₁
      hpos (hfit.of_le (by rw [hal]; omega))
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
    rw [hF₂] at hM₂ hlo₂ hhi₂
    have hMl : (climb O gG (ctSub O gG gK) (cosetPtsCap O gG (ctSub O gG gK) N)).length <
        mBd N gG.length gK.length := by
      have h1 := length_climb_le O gG (ctSub O gG gK) (cosetPtsCap O gG (ctSub O gG gK) N)
      have h2 := length_ctSub_le O gG gK
      have h3 := length_cosetPtsCap_le O gG (ctSub O gG gK) N
      unfold mBd yB; omega
    obtain ⟨y₃, h₃, hout₃, hlo₃, hhi₃, hmem₃, hkeep₃⟩ := partB_exec C hw y₂ (nb := gK.length) hF₂
      ((hkeep₂ beta (by simp)).trans ((hkeep₁ beta (by simp)).trans hbeta))
      ((hkeep₂ half (by simp)).trans ((hkeep₁ half (by simp)).trans hhalf)) hn₂
      (by rw [hkeep₂ pG (by simp)]; exact (hG₁.mono_mem hmem₂).mono hlo₂) hM₂ hMl
      (hfit.of_le (by rw [hal]; omega))
    have hne : ¬((1 : ℕ) = 0) := by omega
    refine WP.branch_eq hfl1 h0₁ (fun h => absurd h hne)
      (fun _ => WP.seq (WP.of_execWithin h₂ (WP.of_execWithin h₃ ?_)))
    refine ⟨by rw [htm]; omega, by rw [simpleQuotRun_eq_finOut O hg]; exact hout₃,
      by omega, by rw [hal]; omega,
      fun a ha => by rw [hmem₃ a (by omega), hmem₂ a ha, hmem₁ a ha], fun q hq => ?_⟩
    rw [hkeep₃ q hq, hkeep₂ q hq, hkeep₁ q (by omega)]

/-- **[LST26, Thm. 2.11] on the word RAM on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (32 + RB C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {N f : ℕ}
    {gG gK : List (Equiv.Perm (Fin N))} (hf : x.regs (gr frontier) = f)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hG : PermListAt w x.mem (x.regs (gr pG)) gG f) (hK : PermListAt w x.mem (x.regs (gr pK)) gK f)
    (hfit : Fits w (f + alloc C N gG.length gK.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C N gG.length gK.length) ∧
      DegPermListAt w y.mem (y.regs (gr res)) (simpleQuotRun O gG gK) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C N gG.length gK.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin (32 + RB C), q.val < 4 → y.regs (gr q) = x.regs (gr q)) ∧
      ∀ j, (∀ i, gr i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hbeta hhalf hG hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end RepW

end ShortestVectorLIP.WordRAM.KL90W
