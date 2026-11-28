import SingleExponentialLIP.WordRAM.Machine.Step4Co

/-!
# Step 4 of `Shell_D` on the word RAM: the called codes and the start

Continuation of `Step4Co.lean` (the transitions of the coroutine `step4Co BS PF MO HO G G'` of
`Algorithm/Step4Co.lean` on the word RAM); no numbered statement of the paper is proved here.

* `Codes BS PF MO O`: the cited program `CH` of [KB79] (`SquareHNFCode`, through `SpanBasisW` and
  `ProjBasisW`, for the Hermite oracle `LatticeCoW.hermiteOf O`), the point filter `P`
  (Corollary 1, `ShellCoW.PointFilterCode`) and the assembly `A` (Lemma 18, `AssemblyCode`). The
  programs of Step 4 depend only on these codes (the rule "one fixed program"): the register file
  is `Fin (zone K + 64)`, the called codes run in banks below `zone K` (`bk`), and the 64
  registers of Step 4 lie above it.
* Wrappers of the called routines, each with its exact contract and its bound at the actual
  heights of its inputs: `span1`, `proj1` (`SpanBasisW`, `ProjBasisW`), `side1` (`SideW`,
  `sideCost`), `sing1` (`SingletonsW`), `pf1` (the point filter), `with1` (`WithRepW`), `rdpre1`
  and `rdpost1` (`RDPreW`, `RDPostW`: the tests of `R_D` with the centered fibers, and the
  extension by the centers; `rdCost`, `postCost`), `form1` (`Form`, `formCost`), `tab1` (the table
  as an array, `ChainToArray`), `bwd1` (`BwdW`, `bwdCost`), `asm1` (the assembly), `reb1`
  (`RebaseListW`, `rebCostL`).
* **The start** (`start`, `start_exec`, in the form of `TransitionCode.exec_start`): the small sides
  `smallSideF` (`smallAt`), the labels and piece tables of both sides (`sideAt`), the frame record
  (`frameA`, `frameB`, `frame`), the integral bases `spanBasis Y`, `spanBasis Y'`, and the records
  of the label lattice request on `step4LatticeArgsF`, of the state `label fr` and of the
  outcome, within `startTime`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace Step4CoW

open Algorithm

variable {n n' : ℕ}

/-! ### The codes called by Step 4 -/

/-- **The codes called by Step 4**: the cited program `CH` of [KB79] (through `SpanBasisW` and
`ProjBasisW`, for the Hermite oracle `LatticeCoW.hermiteOf O`), the point filter `P`
(Corollary 1) and the assembly `A` (Lemma 18). -/
structure Codes (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (O : SquareHNFOracle) where
  /-- The cited program of [KB79]. -/
  CH : SquareHNFCode O
  /-- The point filter. -/
  P : ShellCoW.PointFilterCode PF
  /-- The assembly. -/
  A : AssemblyCode BS PF MO (LatticeCoW.hermiteOf O)

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- The bank of the called programs: the registers `0, …, zone K - 1`. -/
def zone (K : Codes BS PF MO O) : ℕ := K.CH.r + K.P.r + K.A.r + 300

/-! ### Registers

The programs run on `Fin (zone K + 64)`: the called programs in prefixes of the bank (`bk`), and
the registers `z, …, z + 63` below. -/

/-- First input: the arguments (start) or the suspended state (resume). -/
abbrev pa {z : ℕ} : Fin (z + 64) := ⟨z, by omega⟩
/-- Second input (resume): the answer. -/
abbrev pb {z : ℕ} : Fin (z + 64) := ⟨z + 1, by omega⟩
/-- The environment `[→G, →G']` (preserved). -/
abbrev env {z : ℕ} : Fin (z + 64) := ⟨z + 2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 64) := ⟨z + 3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 64) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 64) := ⟨z + 5, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (z + 64) := ⟨z + 6, by omega⟩
/-- The Gram matrix `G`. -/
abbrev pg1 {z : ℕ} : Fin (z + 64) := ⟨z + 7, by omega⟩
/-- The Gram matrix `G'`. -/
abbrev pg2 {z : ℕ} : Fin (z + 64) := ⟨z + 8, by omega⟩
/-- The block `D`. -/
abbrev dd {z : ℕ} : Fin (z + 64) := ⟨z + 9, by omega⟩
/-- The shell `X`. -/
abbrev px1 {z : ℕ} : Fin (z + 64) := ⟨z + 10, by omega⟩
/-- The shell `X'`. -/
abbrev px2 {z : ℕ} : Fin (z + 64) := ⟨z + 11, by omega⟩
/-- The cut basis `W`. -/
abbrev pw1 {z : ℕ} : Fin (z + 64) := ⟨z + 12, by omega⟩
/-- The cut basis `W'`. -/
abbrev pw2 {z : ℕ} : Fin (z + 64) := ⟨z + 13, by omega⟩
/-- Argument of a called program: a Gram matrix. -/
abbrev ag {z : ℕ} : Fin (z + 64) := ⟨z + 14, by omega⟩
/-- Argument of a called program: a list. -/
abbrev ab {z : ℕ} : Fin (z + 64) := ⟨z + 15, by omega⟩
/-- Argument of a called program: a second list. -/
abbrev aw {z : ℕ} : Fin (z + 64) := ⟨z + 16, by omega⟩
/-- Result of a called program. -/
abbrev ao {z : ℕ} : Fin (z + 64) := ⟨z + 17, by omega⟩
/-- Second result of a called program. -/
abbrev ao2 {z : ℕ} : Fin (z + 64) := ⟨z + 18, by omega⟩
/-- The basis `spanBasis X`. -/
abbrev ps1 {z : ℕ} : Fin (z + 64) := ⟨z + 19, by omega⟩
/-- The basis `spanBasis X'`. -/
abbrev ps2 {z : ℕ} : Fin (z + 64) := ⟨z + 20, by omega⟩
/-- The small side `Eb`. -/
abbrev pe1 {z : ℕ} : Fin (z + 64) := ⟨z + 21, by omega⟩
/-- The small side `Eb'`. -/
abbrev pe2 {z : ℕ} : Fin (z + 64) := ⟨z + 22, by omega⟩
/-- The labels `Y`. -/
abbrev py1 {z : ℕ} : Fin (z + 64) := ⟨z + 23, by omega⟩
/-- The labels `Y'`. -/
abbrev py2 {z : ℕ} : Fin (z + 64) := ⟨z + 24, by omega⟩
/-- The pieces of `X`. -/
abbrev pt1 {z : ℕ} : Fin (z + 64) := ⟨z + 25, by omega⟩
/-- The pieces of `X'`. -/
abbrev pt2 {z : ℕ} : Fin (z + 64) := ⟨z + 26, by omega⟩
/-- The frame. -/
abbrev pfr {z : ℕ} : Fin (z + 64) := ⟨z + 27, by omega⟩
/-- The basis `spanBasis Y`. -/
abbrev pB1 {z : ℕ} : Fin (z + 64) := ⟨z + 28, by omega⟩
/-- The basis `spanBasis Y'`. -/
abbrev pB2 {z : ℕ} : Fin (z + 64) := ⟨z + 29, by omega⟩
/-- The label coset `C`. -/
abbrev pc {z : ℕ} : Fin (z + 64) := ⟨z + 30, by omega⟩
/-- The table chain. -/
abbrev hd {z : ℕ} : Fin (z + 64) := ⟨z + 31, by omega⟩
/-- The number of rows. -/
abbrev cnt {z : ℕ} : Fin (z + 64) := ⟨z + 32, by omega⟩
/-- The index of the source label. -/
abbrev ii {z : ℕ} : Fin (z + 64) := ⟨z + 33, by omega⟩
/-- The index of the target label. -/
abbrev jj {z : ℕ} : Fin (z + 64) := ⟨z + 34, by omega⟩
/-- The number of source labels. -/
abbrev len1 {z : ℕ} : Fin (z + 64) := ⟨z + 35, by omega⟩
/-- The number of target labels. -/
abbrev len2 {z : ℕ} : Fin (z + 64) := ⟨z + 36, by omega⟩
/-- The current source fiber. -/
abbrev pF1 {z : ℕ} : Fin (z + 64) := ⟨z + 37, by omega⟩
/-- The current target fiber. -/
abbrev pF2 {z : ℕ} : Fin (z + 64) := ⟨z + 38, by omega⟩
/-- The center of the source fiber. -/
abbrev po1 {z : ℕ} : Fin (z + 64) := ⟨z + 39, by omega⟩
/-- The center of the target fiber. -/
abbrev po2 {z : ℕ} : Fin (z + 64) := ⟨z + 40, by omega⟩
/-- The centered source fiber. -/
abbrev pc1 {z : ℕ} : Fin (z + 64) := ⟨z + 41, by omega⟩
/-- The centered target fiber. -/
abbrev pc2 {z : ℕ} : Fin (z + 64) := ⟨z + 42, by omega⟩
/-- The squared radius of the source. -/
abbrev pr1 {z : ℕ} : Fin (z + 64) := ⟨z + 43, by omega⟩
/-- The squared radius of the target. -/
abbrev pr2 {z : ℕ} : Fin (z + 64) := ⟨z + 44, by omega⟩
/-- The flag of the tests of `R_D`. -/
abbrev flag {z : ℕ} : Fin (z + 64) := ⟨z + 45, by omega⟩
/-- The flag of the table loop. -/
abbrev go {z : ℕ} : Fin (z + 64) := ⟨z + 46, by omega⟩
/-- A record of the empty coset. -/
abbrev pnone {z : ℕ} : Fin (z + 64) := ⟨z + 47, by omega⟩
/-- The current row. -/
abbrev pent {z : ℕ} : Fin (z + 64) := ⟨z + 48, by omega⟩
/-- Constant zero. -/
abbrev cZero {z : ℕ} : Fin (z + 64) := ⟨z + 49, by omega⟩
/-- Constant one. -/
abbrev cOne {z : ℕ} : Fin (z + 64) := ⟨z + 50, by omega⟩
/-- Constant two. -/
abbrev cTwo {z : ℕ} : Fin (z + 64) := ⟨z + 51, by omega⟩
/-- Constant three. -/
abbrev cThree {z : ℕ} : Fin (z + 64) := ⟨z + 52, by omega⟩
/-- Constant four. -/
abbrev cFour {z : ℕ} : Fin (z + 64) := ⟨z + 53, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 64) := ⟨z + 54, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 64) := ⟨z + 55, by omega⟩
/-- Scratch. -/
abbrev tc {z : ℕ} : Fin (z + 64) := ⟨z + 56, by omega⟩
/-- An answer. -/
abbrev pans {z : ℕ} : Fin (z + 64) := ⟨z + 57, by omega⟩
/-- A state. -/
abbrev pst {z : ℕ} : Fin (z + 64) := ⟨z + 58, by omega⟩
/-- A request. -/
abbrev preq {z : ℕ} : Fin (z + 64) := ⟨z + 59, by omega⟩
/-- The answer of the last phase. -/
abbrev pfin {z : ℕ} : Fin (z + 64) := ⟨z + 60, by omega⟩
/-- A length. -/
abbrev l1 {z : ℕ} : Fin (z + 64) := ⟨z + 61, by omega⟩
/-- A length. -/
abbrev l2 {z : ℕ} : Fin (z + 64) := ⟨z + 62, by omega⟩
/-- The output of the point filter. -/
abbrev pfo {z : ℕ} : Fin (z + 64) := ⟨z + 63, by omega⟩

/-! ### Banks -/

section Banks

/-- A prefix of the bank, of `k ≤ zone K` registers. -/
def bk (K : Codes BS PF MO O) {k : ℕ} (h : k ≤ zone K) : Fin k → Fin (zone K + 64) :=
  Fin.castLE (by omega)

/-- A prefix of the bank is injective. -/
theorem bk_injective (K : Codes BS PF MO O) {k : ℕ} (h : k ≤ zone K) : (bk K h).Injective :=
  Fin.castLE_injective _

/-- A prefix of the bank avoids the registers from `zone K` on. -/
theorem bk_ne (K : Codes BS PF MO O) {k : ℕ} (h : k ≤ zone K) (i : Fin k)
    {q : Fin (zone K + 64)} (hq : zone K ≤ (q : ℕ)) : bk K h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bk, Fin.val_castLE] at h₁
  have := i.2
  omega

/-- `SpanBasisW` fits the bank. -/
theorem hSpan (K : Codes BS PF MO O) : K.CH.r + 170 ≤ zone K := by unfold zone; omega
/-- `ProjBasisW` fits the bank. -/
theorem hProj (K : Codes BS PF MO O) : K.CH.r + 200 ≤ zone K := by unfold zone; omega
/-- Small routines fit the bank. -/
theorem hSmall (K : Codes BS PF MO O) {k : ℕ} (hk : k ≤ 300) : k ≤ zone K := by
  unfold zone; omega
/-- The point filter fits the bank. -/
theorem hPF (K : Codes BS PF MO O) : K.P.r ≤ zone K := by unfold zone; omega
/-- The assembly fits the bank. -/
theorem hAsm (K : Codes BS PF MO O) : K.A.r ≤ zone K := by unfold zone; omega

end Banks

/-! ### The called programs in their banks -/

section Called

variable (K : Codes BS PF MO O)

/-- **An integral basis of the span** of the list at `ab` (`SpanBasisW`), result in `ao`. -/
def span1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSpan K) (SpanBasisW.pv K.CH)) ab)) <|
  .seq (.op (.copy (bk K (hSpan K) (SpanBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bk K (hSpan K) (SpanBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bk K (hSpan K) (SpanBasisW.frontier K.CH)) frontier)) <|
  .seq ((SpanBasisW.program K.CH).rename (bk K (hSpan K))) <|
  .seq (.op (.copy ao (bk K (hSpan K) (SpanBasisW.res K.CH)))) <|
  .op (.copy frontier (bk K (hSpan K) (SpanBasisW.frontier K.CH)))

/-- **An integral basis of the span on the word RAM**: `span1` leaves
`spanBasis (hermiteOf O) L` at `ao`, within `spanCost K.CH L` instructions and cells. -/
theorem span1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m : ℕ} {L : List (Vec m)}
    {f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hL : VecListAt w x.mem (x.regs ab) L.get f)
    (hfit : Fits w (f + ShellCoW.spanCost K.CH L)) :
    ∃ y, ExecWithin w (span1 K) x y (ShellCoW.spanCost K.CH L) ∧
      VecListAt w y.mem (y.regs ao) (spanBasis (LatticeCoW.hermiteOf O) L).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.spanCost K.CH L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  have hT : ShellCoW.spanCost K.CH L = SpanBasisW.time K.CH L + SpanBasisW.alloc K.CH L + 10 :=
    rfl
  have o₁ : ∀ i, bk K (hSpan K) i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K (hSpan K) i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K (hSpan K) i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K (hSpan K) i ≠ ao := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K (hSpan K) i ≠ ab := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K (hSpan K)
  have u₁ : ((SpanBasisW.pv K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 150 := rfl
  have u₂ : ((SpanBasisW.beta K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 151 := rfl
  have u₃ : ((SpanBasisW.half K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 152 := rfl
  have u₄ : ((SpanBasisW.frontier K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 153 := rfl
  have u₅ : ((SpanBasisW.res K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 154 := rfl
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  rw [hPL] at hL
  unfold span1
  wram_exec [hPL, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K (hSpan K) (SpanBasisW.pv K.CH)) = PL := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K (hSpan K) (SpanBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K (hSpan K) (SpanBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K (hSpan K) (SpanBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bk_ne K (hSpan K) (SpanBasisW.pv K.CH) hq
    have n₂ := bk_ne K (hSpan K) (SpanBasisW.beta K.CH) hq
    have n₃ := bk_ne K (hSpan K) (SpanBasisW.half K.CH) hq
    have n₄ := bk_ne K (hSpan K) (SpanBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (SpanBasisW.exec K.CH hw (x₁.comap (bk K (hSpan K))) a₂ a₃ a₄
    (by show VecListAt w x₁.mem (x₁.regs (bk K (hSpan K) (SpanBasisW.pv K.CH))) _ f
        rw [a₁, em₁]; exact hL)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K (hSpan K)) with y₁ ⟨⟨hSB₁, -, -, hF0₁, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (bk K (hSpan K) (SpanBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K (hSpan K) (SpanBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hSB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K (hSpan K) j hq).trans (g₁ q hq)
  wram_exec [hPS, hF₁r]
  refine ⟨by wram_simp; exact hSB₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **A basis of a projected lattice** (`ProjBasisW`) of the Gram matrix at `ag` and the lists at
`ab`, `aw`; result in `ao`. -/
def proj1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hProj K) (ProjBasisW.pg K.CH)) ag)) <|
  .seq (.op (.copy (bk K (hProj K) (ProjBasisW.pb K.CH)) ab)) <|
  .seq (.op (.copy (bk K (hProj K) (ProjBasisW.pw K.CH)) aw)) <|
  .seq (.op (.copy (bk K (hProj K) (ProjBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bk K (hProj K) (ProjBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bk K (hProj K) (ProjBasisW.frontier K.CH)) frontier)) <|
  .seq ((ProjBasisW.program K.CH).rename (bk K (hProj K))) <|
  .seq (.op (.copy ao (bk K (hProj K) (ProjBasisW.res K.CH)))) <|
  .op (.copy frontier (bk K (hProj K) (ProjBasisW.frontier K.CH)))

/-- **A basis of a projected lattice on the word RAM**: `proj1` leaves
`projBasis (hermiteOf O) M L W` at `ao`, within `projCost` instructions and cells. -/
theorem proj1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m f : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {L W : List (Vec m)} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : MatAt w x.mem (x.regs ag) M f) (hL : VecListAt w x.mem (x.regs ab) L.get f)
    (hW : VecListAt w x.mem (x.regs aw) W.get f)
    (hfit : Fits w (f + ShellCoW.projCost K.CH M L W)) :
    ∃ y, ExecWithin w (proj1 K) x y (ShellCoW.projCost K.CH M L W) ∧
      VecListAt w y.mem (y.regs ao) (projBasis (LatticeCoW.hermiteOf O) M L W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.projCost K.CH M L W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  have hT : ShellCoW.projCost K.CH M L W = ProjBasisW.time K.CH M L W (LatticeCoW.quotH M L W) +
      ProjBasisW.alloc K.CH M L W (LatticeCoW.quotH M L W) + 20 := rfl
  have hH₁ : ∀ i j, ht (M i j) ≤ LatticeCoW.quotH M L W := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hH₂ : ∀ b ∈ L, ∀ j, ht (b j) ≤ LatticeCoW.quotH M L W := fun b hb j =>
    (htPts_le_iff.1 le_rfl b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hH₃ : ∀ v ∈ W, ∀ j, ht (v j) ≤ LatticeCoW.quotH M L W := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have o₁ : ∀ i, bk K (hProj K) i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K (hProj K) i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K (hProj K) i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K (hProj K) i ≠ ao := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K (hProj K) i ≠ ag := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K (hProj K) i ≠ ab := fun i => bk_ne K _ i (by simp)
  have o₇ : ∀ i, bk K (hProj K) i ≠ aw := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K (hProj K)
  have u₁ : ((ProjBasisW.pg K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 170 := rfl
  have u₂ : ((ProjBasisW.pb K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 171 := rfl
  have u₃ : ((ProjBasisW.pw K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 172 := rfl
  have u₄ : ((ProjBasisW.beta K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 173 := rfl
  have u₅ : ((ProjBasisW.half K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 174 := rfl
  have u₆ : ((ProjBasisW.frontier K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 175 := rfl
  have u₇ : ((ProjBasisW.res K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 176 := rfl
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs ag = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, x.regs aw = p := ⟨_, rfl⟩
  rw [hPM] at hM
  rw [hPL] at hL
  rw [hPW] at hW
  unfold proj1
  wram_exec [hPM, hPL, hPW, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K (hProj K) (ProjBasisW.pg K.CH)) = PM := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K (hProj K) (ProjBasisW.pb K.CH)) = PL := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K (hProj K) (ProjBasisW.pw K.CH)) = PW := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K (hProj K) (ProjBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K (hProj K) (ProjBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk K (hProj K) (ProjBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bk_ne K (hProj K) (ProjBasisW.pg K.CH) hq
    have n₂ := bk_ne K (hProj K) (ProjBasisW.pb K.CH) hq
    have n₃ := bk_ne K (hProj K) (ProjBasisW.pw K.CH) hq
    have n₄ := bk_ne K (hProj K) (ProjBasisW.beta K.CH) hq
    have n₅ := bk_ne K (hProj K) (ProjBasisW.half K.CH) hq
    have n₆ := bk_ne K (hProj K) (ProjBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (ProjBasisW.exec K.CH hw (x₁.comap (bk K (hProj K))) (H := LatticeCoW.quotH M L W)
    a₄ a₅ a₆
    (by show MatAt w x₁.mem (x₁.regs (bk K (hProj K) (ProjBasisW.pg K.CH))) M f
        rw [a₁, em₁]; exact hM)
    (by show VecListAt w x₁.mem (x₁.regs (bk K (hProj K) (ProjBasisW.pb K.CH))) L.get f
        rw [a₂, em₁]; exact hL)
    (by show VecListAt w x₁.mem (x₁.regs (bk K (hProj K) (ProjBasisW.pw K.CH))) W.get f
        rw [a₃, em₁]; exact hW)
    hH₁ hH₂ hH₃ (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K (hProj K)) with y₁ ⟨⟨hSB₁, hF0₁, hF₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (bk K (hProj K) (ProjBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K (hProj K) (ProjBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hSB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K (hProj K) j hq).trans (g₁ q hq)
  wram_exec [hPS, hF₁r]
  refine ⟨by wram_simp; exact hSB₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Called

/-- The height of one side: the Gram matrix, the small side and the configuration. -/
def sideHt {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (Eb X : List (Vec m)) : ℕ :=
  max (htMat M) (max (htPts Eb) (htPts X))

/-- The instruction bound (and allocation) of `side1` on `(M, Eb, X)`: `SideW` at the bit bound
`2 sideHt` of the data and `2 htPts` of the projections. -/
def sideCost {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (Eb X : List (Vec m)) : ℕ :=
  SideW.time m X.length Eb.length (2 * sideHt M Eb X) (2 * sideHt M Eb X)
      (2 * htPts (X.map (projF M Eb))) +
    SideW.alloc m X.length Eb.length (2 * sideHt M Eb X) (2 * sideHt M Eb X)
      (2 * htPts (X.map (projF M Eb))) + 20

section Called2

variable (K : Codes BS PF MO O)

/-- **The labels and the pieces of one side** (`SideW`) of the Gram matrix at `ag`, the small
side at `aw` and the configuration at `ab`; the labels in `ao`, the pieces in `ao2`. -/
def side1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.pg) ag)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.pe) aw)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.px) ab)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.beta) beta)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.half) half)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.frontier) frontier)) <|
  .seq (SideW.program.rename (bk K (hSmall K (by norm_num : 194 ≤ 300)))) <|
  .seq (.op (.copy ao (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.resY))) <|
  .seq (.op (.copy ao2 (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.resP))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 194 ≤ 300)) SideW.frontier))

/-- **The labels and the pieces of one side on the word RAM**: `side1` leaves `labelsF M Eb X` at
`ao` and `pieceTab M Eb X` at `ao2`, within `sideCost M Eb X` instructions and cells. -/
theorem side1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m f : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {Eb X : List (Vec m)} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : MatAt w x.mem (x.regs ag) M f) (hE : VecListAt w x.mem (x.regs aw) Eb.get f)
    (hX : VecListAt w x.mem (x.regs ab) X.get f) (hfit : Fits w (f + sideCost M Eb X)) :
    ∃ y, ExecWithin w (side1 K) x y (sideCost M Eb X) ∧
      VecListAt w y.mem (y.regs ao) (labelsF M Eb X).get (y.regs frontier) ∧
      PieceTabAt w y.mem (y.regs ao2) (pieceTab M Eb X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + sideCost M Eb X ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ ao2 → j ≠ frontier →
        y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 194 ≤ 300) with hh
  have hT : sideCost M Eb X = SideW.time m X.length Eb.length (2 * sideHt M Eb X)
      (2 * sideHt M Eb X) (2 * htPts (X.map (projF M Eb))) + SideW.alloc m X.length Eb.length
      (2 * sideHt M Eb X) (2 * sideHt M Eb X) (2 * htPts (X.map (projF M Eb))) + 20 := rfl
  have hb : ∀ q : ℚ, ht q ≤ sideHt M Eb X → ratBits q ≤ 2 * sideHt M Eb X ∧
      ratDigits w q ≤ 2 * sideHt M Eb X := fun q hq => SectionsW.bits_of_ht hw hq
  have hGh : ∀ i j, ht (M i j) ≤ sideHt M Eb X := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hEh : ∀ v ∈ Eb, ∀ j, ht (v j) ≤ sideHt M Eb X := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hXh : ∀ v ∈ X, ∀ j, ht (v j) ≤ sideHt M Eb X := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKd : ∀ v ∈ X.map (projF M Eb), ∀ k, ratDigits w (v k) ≤ 2 * htPts (X.map (projF M Eb)) :=
    fun v hv k => (SectionsW.bits_of_ht hw ((htPts_le_iff.1 le_rfl) v hv k)).2
  have o₁ : ∀ i, bk K h i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K h i ≠ ao2 := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K h i ≠ ag := fun i => bk_ne K _ i (by simp)
  have o₇ : ∀ i, bk K h i ≠ ab := fun i => bk_ne K _ i (by simp)
  have o₈ : ∀ i, bk K h i ≠ aw := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs ag = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs aw = p := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  rw [hPM] at hM
  rw [hPE] at hE
  rw [hPX] at hX
  unfold side1
  wram_exec [hPM, hPE, hPX, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h SideW.pg) = PM := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h SideW.pe) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h SideW.px) = PX := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K h SideW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K h SideW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk K h SideW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bk_ne K h SideW.pg hq
    have n₂ := bk_ne K h SideW.pe hq
    have n₃ := bk_ne K h SideW.px hq
    have n₄ := bk_ne K h SideW.beta hq
    have n₅ := bk_ne K h SideW.half hq
    have n₆ := bk_ne K h SideW.frontier hq
    subst hx₁; wram_simp
  wram_call (SideW.exec hw (x₁.comap (bk K h)) (G := M) (Eb := Eb) (X := X)
    (β := 2 * sideHt M Eb X) (ℓ := 2 * sideHt M Eb X) (ℓ' := 2 * htPts (X.map (projF M Eb)))
    a₄ a₅ a₆
    (by show MatAt w x₁.mem (x₁.regs (bk K h SideW.pg)) M f; rw [a₁, em₁]; exact hM)
    (by show VecListAt w x₁.mem (x₁.regs (bk K h SideW.pe)) Eb.get f; rw [a₂, em₁]; exact hE)
    (by show VecListAt w x₁.mem (x₁.regs (bk K h SideW.px)) X.get f; rw [a₃, em₁]; exact hX)
    (fun i j => (hb _ (hGh i j)).1) (fun i j => (hb _ (hGh i j)).2)
    (fun v hv i => (hb _ (hEh v hv i)).1) (fun v hv i => (hb _ (hEh v hv i)).2)
    (fun v hv i => (hb _ (hXh v hv i)).1) (fun v hv i => (hb _ (hXh v hv i)).2)
    hKd (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K h) with y₁ ⟨⟨hY₁, hP₁, hF0₁, hF₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (bk K h SideW.resY) = p := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y₁.regs (bk K h SideW.resP) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K h SideW.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hPP, hF₁r] at hP₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq)
  wram_exec [hPY, hPP, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; exact hP₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ => by wram_simp; exact hfr₁ j hj⟩

end Called2

section Called3

variable (K : Codes BS PF MO O)

/-- **The singleton records** (`SingletonsW`) of the list at `ab`; result in `ao`. -/
def sing1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 16 ≤ 300)) ShellCoW.SingletonsW.px) ab)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 16 ≤ 300)) ShellCoW.SingletonsW.frontier)
    frontier)) <|
  .seq (ShellCoW.SingletonsW.program.rename (bk K (hSmall K (by norm_num : 16 ≤ 300)))) <|
  .seq (.op (.copy ao (bk K (hSmall K (by norm_num : 16 ≤ 300)) ShellCoW.SingletonsW.res))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 16 ≤ 300)) ShellCoW.SingletonsW.frontier))

/-- **The singleton records on the word RAM**: `sing1` leaves `singletonRecords L` at `ao`, within
`singCost |L|` instructions and cells. -/
theorem sing1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m f : ℕ} {L : List (Vec m)}
    (hf : x.regs frontier = f) (hL : VecListAt w x.mem (x.regs ab) L.get f)
    (hfit : Fits w (f + ShellCoW.singCost L.length)) :
    ∃ y, ExecWithin w (sing1 K) x y (ShellCoW.singCost L.length) ∧
      ShellCoW.RecordListAt w y.mem (y.regs ao) (singletonRecords L) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.singCost L.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 16 ≤ 300) with hh
  have hT : ShellCoW.singCost L.length = ShellCoW.SingletonsW.time L.length +
      ShellCoW.SingletonsW.alloc L.length + 10 := rfl
  have o₁ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ ab := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  rw [hPL] at hL
  unfold sing1
  wram_exec [hPL, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h ShellCoW.SingletonsW.px) = PL := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h ShellCoW.SingletonsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bk_ne K h ShellCoW.SingletonsW.px hq
    have n₂ := bk_ne K h ShellCoW.SingletonsW.frontier hq
    subst hx₁; wram_simp
  wram_call (ShellCoW.SingletonsW.exec hw (x₁.comap (bk K h)) (X := L) a₂
    (by show VecListAt w x₁.mem (x₁.regs (bk K h ShellCoW.SingletonsW.px)) _ f
        rw [a₁, em₁]; exact hL)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K h) with y₁ ⟨⟨hres₁, hR₁, hF₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K h ShellCoW.SingletonsW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁r] at hR₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq)
  wram_exec [hres₁, hF₁r]
  refine ⟨by wram_simp; exact hR₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The point filter** on the Gram matrices at `pg1`, `pg2`, the coset at `pc` and the record
lists at `ab`, `aw`; result in `pfo`. -/
def pf1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hPF K) K.P.pg) pg1)) <|
  .seq (.op (.copy (bk K (hPF K) K.P.pg') pg2)) <|
  .seq (.op (.copy (bk K (hPF K) K.P.pc) pc)) <|
  .seq (.op (.copy (bk K (hPF K) K.P.px) ab)) <|
  .seq (.op (.copy (bk K (hPF K) K.P.py) aw)) <|
  .seq (.op (.copy (bk K (hPF K) K.P.beta) beta)) <|
  .seq (.op (.copy (bk K (hPF K) K.P.half) half)) <|
  .seq (.op (.copy (bk K (hPF K) K.P.frontier) frontier)) <|
  .seq (K.P.code.rename (bk K (hPF K))) <|
  .seq (.op (.copy pfo (bk K (hPF K) K.P.res))) <|
  .op (.copy frontier (bk K (hPF K) K.P.frontier))

/-- **The point filter on the word RAM**: `pf1` leaves `PF.run G G' C X Y` (`OptRepGensAt`) at
`pfo`, within `K.P.time w G G' C X Y + 20` instructions and cells. -/
theorem pf1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hX : ShellCoW.RecordListAt w x.mem (x.regs ab) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs aw) Y f)
    (hfit : Fits w (f + K.P.time w G G' C X Y + 20)) :
    ∃ y, ExecWithin w (pf1 K) x y (K.P.time w G G' C X Y + 20) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs pfo) (PF.run G G' C X Y) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.P.time w G G' C X Y + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ pfo → j ≠ frontier →
        y.regs j = x.regs j := by
  have hnd := K.P.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩, ⟨e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅⟩,
    ⟨e₁₆, e₁₇, e₁₈, e₁₉, e₂₀, e₂₁⟩, ⟨e₂₂, e₂₃, e₂₄, e₂₅, e₂₆⟩, ⟨e₂₇, e₂₈, e₂₉, e₃₀⟩,
    ⟨e₃₁, e₃₂, e₃₃⟩, ⟨e₃₄, e₃₅⟩, e₃₆⟩ := hnd
  have o₁ : ∀ i, bk K (hPF K) i ≠ pg1 := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K (hPF K) i ≠ pg2 := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K (hPF K) i ≠ pc := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K (hPF K) i ≠ ab := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K (hPF K) i ≠ aw := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K (hPF K) i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₇ : ∀ i, bk K (hPF K) i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₈ : ∀ i, bk K (hPF K) i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₉ : ∀ i, bk K (hPF K) i ≠ pfo := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K (hPF K)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs aw = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpg'
  rw [hP3] at hC
  rw [hP4] at hX
  rw [hP5] at hY
  unfold pf1
  wram_exec [hP1, hP2, hP3, hP4, hP5, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K (hPF K) K.P.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K (hPF K) K.P.pg') = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K (hPF K) K.P.pc) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K (hPF K) K.P.px) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K (hPF K) K.P.py) = P5 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk K (hPF K) K.P.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk K (hPF K) K.P.half) = w / 2 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bk K (hPF K) K.P.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne K (hPF K) K.P.pg hq
    have m₂ := bk_ne K (hPF K) K.P.pg' hq
    have m₃ := bk_ne K (hPF K) K.P.pc hq
    have m₄ := bk_ne K (hPF K) K.P.px hq
    have m₅ := bk_ne K (hPF K) K.P.py hq
    have m₆ := bk_ne K (hPF K) K.P.beta hq
    have m₇ := bk_ne K (hPF K) K.P.half hq
    have m₈ := bk_ne K (hPF K) K.P.frontier hq
    subst hx₁; wram_simp
  wram_call ((K.P.exec (x₁.comap (bk K (hPF K))) (G := G) (G' := G') (C := C) (X := X) (Y := Y)
    hw a₆ a₇ a₈ hG hG'
    (by show MatAt w x₁.mem (x₁.regs (bk K (hPF K) K.P.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bk K (hPF K) K.P.pg')) G' f; rw [a₂, em₁]; exact hpg')
    (by show CosetAt w x₁.mem (x₁.regs (bk K (hPF K) K.P.pc)) C f; rw [a₃, em₁]; exact hC)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bk K (hPF K) K.P.px)) X f
        rw [a₄, em₁]; exact hX)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bk K (hPF K) K.P.py)) Y f
        rw [a₅, em₁]; exact hY)
    (hfit.of_le (by omega))).rename (bk_injective K (hPF K)))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk K (hPF K) K.P.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K (hPF K) K.P.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K (hPF K) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The coset with the filtered data** (`WithRepW`): `C.withRep r gs` for the coset at `pc` and
the output `some (r, gs)` of the point filter at `pfo`; result in `ao`. -/
def with1 : Code .standard (zone K + 64) :=
  .seq (.op (.bin .add ta pfo cOne)) <| .seq (.op (.load ta ta)) <|
  .seq (.op (.bin .add tb pfo cTwo)) <| .seq (.op (.load tb tb)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 8 ≤ 300)) WithRepW.pc) pc)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 8 ≤ 300)) WithRepW.pr) ta)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 8 ≤ 300)) WithRepW.pg) tb)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 8 ≤ 300)) WithRepW.frontier) frontier)) <|
  .seq (WithRepW.program.rename (bk K (hSmall K (by norm_num : 8 ≤ 300)))) <|
  .seq (.op (.copy ao (bk K (hSmall K (by norm_num : 8 ≤ 300)) WithRepW.res))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 8 ≤ 300)) WithRepW.frontier))

/-- **The coset with the filtered data on the word RAM**: `with1` leaves `C.withRep r gs`
(`CosetAt`) at `ao`, within `30` instructions and `4` cells. -/
theorem with1_exec {w : ℕ} (x : Data (zone K + 64)) {f : ℕ} {C : CosetF n n'}
    {r : Fin C.d → Vec n'} {gs : List (GL (Fin C.d) ℤ)} (hf : x.regs frontier = f)
    (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (hC : CosetAt w x.mem (x.regs pc) C f)
    (ho : ShellCoW.OptRepGensAt w x.mem (x.regs pfo) (some (r, gs)) f) (hfit : Fits w (f + 4)) :
    ∃ y, ExecWithin w (with1 K) x y 30 ∧
      CosetAt w y.mem (y.regs ao) (C.withRep r gs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 4 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ta → j ≠ tb → j ≠ ao → j ≠ frontier →
        y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 8 ≤ 300) with hh
  have hwt : WithRepW.time = 13 := rfl
  have hwa : WithRepW.alloc = 4 := rfl
  have o₁ : ∀ i, bk K h i ≠ pc := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ ta := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ tb := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨PO, hPO⟩ : ∃ p, x.regs pfo = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hPO] at ho
  rw [hPC] at hC
  obtain ⟨hp3, -, hr, hg⟩ := ho
  have fP1 : Fits w (PO + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (PO + 2) := hfit.of_le (by omega)
  unfold with1
  wram_exec [hPO, hPC, h1, h2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h WithRepW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h WithRepW.pr) = x.mem (PO + 1) := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h WithRepW.pg) = x.mem (PO + 2) := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K h WithRepW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → q ≠ ta → q ≠ tb →
      x₁.regs q = x.regs q := by
    intro q hq e₁ e₂
    have n₁ := bk_ne K h WithRepW.pc hq
    have n₂ := bk_ne K h WithRepW.pr hq
    have n₃ := bk_ne K h WithRepW.pg hq
    have n₄ := bk_ne K h WithRepW.frontier hq
    subst hx₁; wram_simp
  wram_call (WithRepW.exec (x₁.comap (bk K h)) (C := C) (r := r) (gs := gs) a₄
    (by show CosetAt w x₁.mem (x₁.regs (bk K h WithRepW.pc)) C f; rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bk K h WithRepW.pr)) r f; rw [a₂, em₁]; exact hr)
    (by show GLListAt w x₁.mem (x₁.regs (bk K h WithRepW.pg)) gs f; rw [a₃, em₁]; exact hg)
    (by rw [hwa]; exact hfit))
    renamed (bk_injective K h) with y₁ ⟨⟨hres₁, hC₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  rw [hwa] at hfr₁
  rw [hfr₁] at hC₁
  have hfr₁' : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → q ≠ ta → q ≠ tb →
      y₁.regs q = x.regs q :=
    fun q hq e₁ e₂ => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq e₁ e₂)
  wram_exec [hres₁, hfr₁]
  refine ⟨by wram_simp; exact hC₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ e₄ => by wram_simp; exact hfr₁' j hj e₁ e₂⟩

end Called3

/-- The height of the tests of `R_D` on `(F, F')`: the Gram matrices and the two fibers. -/
def rdHt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (F : List (Vec n))
    (F' : List (Vec n')) : ℕ :=
  max (max (htMat G) (htMat G')) (max (htPts F) (htPts F'))

/-- The instruction bound (and allocation) of `rdpre1` on `(F, F')`. -/
def rdCost (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (F : List (Vec n))
    (F' : List (Vec n')) : ℕ :=
  BaseCosetsW.RDPreW.time n n' F.length (2 * rdHt G G' F F') (2 * rdHt G G' F F') +
    BaseCosetsW.RDPreW.alloc n n' F.length (2 * rdHt G G' F F') (2 * rdHt G G' F F') + 20

/-- The height of a squared norm `form M u u`. -/
def formHt {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (u : Vec m) : ℕ := max (htMat M) (htVec u)

/-- The instruction bound (and allocation) of `form1` on `(M, u)`. -/
def formCost {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (u : Vec m) : ℕ :=
  Form.time m (2 * formHt M u) (2 * formHt M u) + Form.alloc m (2 * formHt M u) (2 * formHt M u) +
    20

/-- The instruction bound (and allocation) of `rdpost1` on the answer `a`. -/
def postCost (a : Option (CosetF n n')) : ℕ :=
  BaseCosetsW.RDPostW.time n a + BaseCosetsW.RDPostW.alloc a + 20

section Called4

variable (K : Codes BS PF MO O)

/-- **The tests of `R_D` and the centered fibers** (`RDPreW`) of the fibers at `pF1`, `pF2`: the
flag in `flag`, the centers in `po1`, `po2`, the centered fibers in `pc1`, `pc2`. -/
def rdpre1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.pg) pg1)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.pg2) pg2)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.pf) pF1)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.pf2) pF2)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.beta) beta)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.half) half)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.frontier)
    frontier)) <|
  .seq (BaseCosetsW.RDPreW.program.rename (bk K (hSmall K (by norm_num : 187 ≤ 300)))) <|
  .seq (.op (.copy flag (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.flag))) <|
  .seq (.op (.copy po1 (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.ro))) <|
  .seq (.op (.copy po2 (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.ro2))) <|
  .seq (.op (.copy pc1 (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.rc))) <|
  .seq (.op (.copy pc2 (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.rc2))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 187 ≤ 300)) BaseCosetsW.RDPreW.frontier))

/-- **The tests of `R_D` on the word RAM**: `rdpre1` sets `flag` to `rDTest G G' F F'` and, when
the tests pass, leaves the centers and the centered fibers in `po1`, `po2`, `pc1`, `pc2`, within
`rdCost G G' F F'` instructions and cells. -/
theorem rdpre1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {F : List (Vec n)}
    {F' : List (Vec n')} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpg : MatAt w x.mem (x.regs pg1) G f)
    (hpg' : MatAt w x.mem (x.regs pg2) G' f) (hF : VecListAt w x.mem (x.regs pF1) F.get f)
    (hF' : VecListAt w x.mem (x.regs pF2) F'.get f) (hfit : Fits w (f + rdCost G G' F F')) :
    ∃ y, ExecWithin w (rdpre1 K) x y (rdCost G G' F F') ∧
      y.regs flag = (if BaseCosetsW.rDTest G G' F F' then 1 else 0) ∧
      (BaseCosetsW.rDTest G G' F F' = true →
        VecAt w y.mem (y.regs po1) (centerF G F) (y.regs frontier) ∧
        VecAt w y.mem (y.regs po2) (centerF G' F') (y.regs frontier) ∧
        VecListAt w y.mem (y.regs pc1) (centeredF G F).get (y.regs frontier) ∧
        VecListAt w y.mem (y.regs pc2) (centeredF G' F').get (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + rdCost G G' F F' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ flag → j ≠ po1 → j ≠ po2 → j ≠ pc1 →
        j ≠ pc2 → j ≠ frontier → y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 187 ≤ 300) with hh
  set β := 2 * rdHt G G' F F' with hβ
  have hT : rdCost G G' F F' = BaseCosetsW.RDPreW.time n n' F.length β β +
      BaseCosetsW.RDPreW.alloc n n' F.length β β + 20 := rfl
  have hb : ∀ q : ℚ, ht q ≤ rdHt G G' F F' → ratBits q ≤ β ∧ ratDigits w q ≤ β :=
    fun q hq => SectionsW.bits_of_ht hw hq
  have hG₁ : ∀ i j, ht (G i j) ≤ rdHt G G' F F' := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hG₂ : ∀ i j, ht (G' i j) ≤ rdHt G G' F F' := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hF₁ : ∀ v ∈ F, ∀ j, ht (v j) ≤ rdHt G G' F F' := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hF₂ : ∀ v ∈ F', ∀ j, ht (v j) ≤ rdHt G G' F F' := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have o₁ : ∀ i, bk K h i ≠ pg1 := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ pg2 := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ pF1 := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ pF2 := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K h i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K h i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₇ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₈ : ∀ i, bk K h i ≠ flag := fun i => bk_ne K _ i (by simp)
  have o₉ : ∀ i, bk K h i ≠ po1 := fun i => bk_ne K _ i (by simp)
  have o₁₀ : ∀ i, bk K h i ≠ po2 := fun i => bk_ne K _ i (by simp)
  have o₁₁ : ∀ i, bk K h i ≠ pc1 := fun i => bk_ne K _ i (by simp)
  have o₁₂ : ∀ i, bk K h i ≠ pc2 := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pF1 = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs pF2 = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpg'
  rw [hP3] at hF
  rw [hP4] at hF'
  unfold rdpre1
  wram_exec [hP1, hP2, hP3, hP4, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h BaseCosetsW.RDPreW.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h BaseCosetsW.RDPreW.pg2) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h BaseCosetsW.RDPreW.pf) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K h BaseCosetsW.RDPreW.pf2) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K h BaseCosetsW.RDPreW.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk K h BaseCosetsW.RDPreW.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk K h BaseCosetsW.RDPreW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne K h BaseCosetsW.RDPreW.pg hq
    have m₂ := bk_ne K h BaseCosetsW.RDPreW.pg2 hq
    have m₃ := bk_ne K h BaseCosetsW.RDPreW.pf hq
    have m₄ := bk_ne K h BaseCosetsW.RDPreW.pf2 hq
    have m₅ := bk_ne K h BaseCosetsW.RDPreW.beta hq
    have m₆ := bk_ne K h BaseCosetsW.RDPreW.half hq
    have m₇ := bk_ne K h BaseCosetsW.RDPreW.frontier hq
    subst hx₁; wram_simp
  wram_call (BaseCosetsW.RDPreW.exec hw (x₁.comap (bk K h)) (G := G) (G' := G') (F := F) (F' := F')
    (β := β) (ℓ := β) a₅ a₆ a₇
    (by show MatAt w x₁.mem (x₁.regs (bk K h BaseCosetsW.RDPreW.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bk K h BaseCosetsW.RDPreW.pg2)) G' f
        rw [a₂, em₁]; exact hpg')
    (by show VecListAt w x₁.mem (x₁.regs (bk K h BaseCosetsW.RDPreW.pf)) F.get f
        rw [a₃, em₁]; exact hF)
    (by show VecListAt w x₁.mem (x₁.regs (bk K h BaseCosetsW.RDPreW.pf2)) F'.get f
        rw [a₄, em₁]; exact hF')
    (fun i j => (hb _ (hG₁ i j)).1) (fun i j => (hb _ (hG₁ i j)).2)
    (fun i j => (hb _ (hG₂ i j)).1) (fun i j => (hb _ (hG₂ i j)).2)
    (fun v hv i => (hb _ (hF₁ v hv i)).1) (fun v hv i => (hb _ (hF₁ v hv i)).2)
    (fun v hv i => (hb _ (hF₂ v hv i)).1) (fun v hv i => (hb _ (hF₂ v hv i)).2)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K h) with y₁
      ⟨⟨hfl₁, hres₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K h BaseCosetsW.RDPreW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨Fl, hFl⟩ : ∃ v, y₁.regs (bk K h BaseCosetsW.RDPreW.flag) = v := ⟨_, rfl⟩
  obtain ⟨O1, hO1⟩ : ∃ v, y₁.regs (bk K h BaseCosetsW.RDPreW.ro) = v := ⟨_, rfl⟩
  obtain ⟨O2, hO2⟩ : ∃ v, y₁.regs (bk K h BaseCosetsW.RDPreW.ro2) = v := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ v, y₁.regs (bk K h BaseCosetsW.RDPreW.rc) = v := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ v, y₁.regs (bk K h BaseCosetsW.RDPreW.rc2) = v := ⟨_, rfl⟩
  rw [hF₁r] at hlo₁ hhi₁
  rw [hF₁r, hO1, hO2, hC1, hC2] at hres₁
  rw [hFl] at hfl₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq)
  wram_exec [hF₁r, hFl, hO1, hO2, hC1, hC2]
  refine ⟨by wram_simp; exact hfl₁, fun ht => by wram_simp; exact hres₁ ht, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ e₄ e₅ e₆ => by wram_simp; exact hfr₁ j hj⟩

/-- **A squared norm** (`Form`): `form M u u` for the matrix at `ag` and the vector at `ab`;
result in `ao`. -/
def form1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.pg) ag)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.px) ab)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.py) ab)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.beta) beta)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.half) half)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.frontier) frontier)) <|
  .seq (Form.program.rename (bk K (hSmall K (by norm_num : 113 ≤ 300)))) <|
  .seq (.op (.copy ao (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.res))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 113 ≤ 300)) Form.frontier))

/-- **A squared norm on the word RAM**: `form1` leaves `form M u u` (`RatAt`) at `ao`, within
`formCost M u` instructions and cells. -/
theorem form1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m f : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {u : Vec m} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : MatAt w x.mem (x.regs ag) M f) (hu : VecAt w x.mem (x.regs ab) u f)
    (hfit : Fits w (f + formCost M u)) :
    ∃ y, ExecWithin w (form1 K) x y (formCost M u) ∧
      RatAt w y.mem (y.regs ao) (form M u u) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + formCost M u ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 113 ≤ 300) with hh
  set β := 2 * formHt M u with hβ
  have hT : formCost M u = Form.time m β β + Form.alloc m β β + 20 := rfl
  have hb : ∀ q : ℚ, ht q ≤ formHt M u → ratBits q ≤ β ∧ ratDigits w q ≤ β :=
    fun q hq => SectionsW.bits_of_ht hw hq
  have hMh : ∀ i j, ht (M i j) ≤ formHt M u := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have huh : ∀ i, ht (u i) ≤ formHt M u := fun i => (ht_le_htVec u i).trans (le_max_right _ _)
  have o₁ : ∀ i, bk K h i ≠ ag := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ ab := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs ag = p := ⟨_, rfl⟩
  obtain ⟨PU, hPU⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  rw [hPM] at hM
  rw [hPU] at hu
  unfold form1
  wram_exec [hPM, hPU, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h Form.pg) = PM := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h Form.px) = PU := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h Form.py) = PU := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K h Form.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K h Form.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk K h Form.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne K h Form.pg hq
    have m₂ := bk_ne K h Form.px hq
    have m₃ := bk_ne K h Form.py hq
    have m₄ := bk_ne K h Form.beta hq
    have m₅ := bk_ne K h Form.half hq
    have m₆ := bk_ne K h Form.frontier hq
    subst hx₁; wram_simp
  wram_call (Form.exec hw (x₁.comap (bk K h)) (G := M) (u := u) (v := u) (β := β) (ℓ := β)
    a₄ a₅ a₆ (by show MatAt w x₁.mem (x₁.regs (bk K h Form.pg)) M f; rw [a₁, em₁]; exact hM)
    (by show VecAt w x₁.mem (x₁.regs (bk K h Form.px)) u f; rw [a₂, em₁]; exact hu)
    (by show VecAt w x₁.mem (x₁.regs (bk K h Form.py)) u f; rw [a₃, em₁]; exact hu)
    (fun i j => (hb _ (hMh i j)).1) (fun i j => (hb _ (hMh i j)).2)
    (fun i => (hb _ (huh i)).1) (fun i => (hb _ (huh i)).2)
    (fun i => (hb _ (huh i)).1) (fun i => (hb _ (huh i)).2)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K h) with y₁ ⟨⟨hres₁, hR₁, -, -, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K h Form.frontier) = F := ⟨_, rfl⟩
  rw [hF₁r] at hR₁ hhi₁
  have hlo : f + 1 < F₁ := hR₁.1
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq)
  wram_exec [hres₁, hF₁r]
  refine ⟨by wram_simp; exact hR₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The part of `R_D` after the recursive call** (`RDPostW`): the answer at `pans` extended by
the centers at `po1`, `po2`; result in `ao`. -/
def rdpost1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 47 ≤ 300)) BaseCosetsW.RDPostW.pa) pans)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 47 ≤ 300)) BaseCosetsW.RDPostW.po) po1)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 47 ≤ 300)) BaseCosetsW.RDPostW.po2) po2)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 47 ≤ 300)) BaseCosetsW.RDPostW.frontier)
    frontier)) <|
  .seq (BaseCosetsW.RDPostW.program.rename (bk K (hSmall K (by norm_num : 47 ≤ 300)))) <|
  .seq (.op (.copy ao (bk K (hSmall K (by norm_num : 47 ≤ 300)) BaseCosetsW.RDPostW.res))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 47 ≤ 300)) BaseCosetsW.RDPostW.frontier))

/-- **The part of `R_D` after the recursive call on the word RAM**: `rdpost1` leaves
`a.map (centerExtend · o o')` (`OptCosetAt`) at `ao`, within `postCost a` instructions and
cells. -/
theorem rdpost1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ}
    {a : Option (CosetF n n')} {o : Vec n} {o' : Vec n'} (hf : x.regs frontier = f)
    (ha : OptCosetAt w x.mem (x.regs pans) a f) (ho : VecAt w x.mem (x.regs po1) o f)
    (ho' : VecAt w x.mem (x.regs po2) o' f) (hfit : Fits w (f + postCost a)) :
    ∃ y, ExecWithin w (rdpost1 K) x y (postCost a) ∧
      OptCosetAt w y.mem (y.regs ao) (a.map fun C => centerExtend C o o') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + postCost a ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 47 ≤ 300) with hh
  have hT : postCost a = BaseCosetsW.RDPostW.time n a + BaseCosetsW.RDPostW.alloc a + 20 := rfl
  have o₁ : ∀ i, bk K h i ≠ pans := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ po1 := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ po2 := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pans = p := ⟨_, rfl⟩
  obtain ⟨PO, hPO⟩ : ∃ p, x.regs po1 = p := ⟨_, rfl⟩
  obtain ⟨PO2, hPO2⟩ : ∃ p, x.regs po2 = p := ⟨_, rfl⟩
  rw [hPA] at ha
  rw [hPO] at ho
  rw [hPO2] at ho'
  unfold rdpost1
  wram_exec [hPA, hPO, hPO2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h BaseCosetsW.RDPostW.pa) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h BaseCosetsW.RDPostW.po) = PO := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h BaseCosetsW.RDPostW.po2) = PO2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K h BaseCosetsW.RDPostW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne K h BaseCosetsW.RDPostW.pa hq
    have m₂ := bk_ne K h BaseCosetsW.RDPostW.po hq
    have m₃ := bk_ne K h BaseCosetsW.RDPostW.po2 hq
    have m₄ := bk_ne K h BaseCosetsW.RDPostW.frontier hq
    subst hx₁; wram_simp
  wram_call (BaseCosetsW.RDPostW.exec hw (x₁.comap (bk K h)) (a := a) (o := o) (o' := o') a₄
    (by show OptCosetAt w x₁.mem (x₁.regs (bk K h BaseCosetsW.RDPostW.pa)) a f
        rw [a₁, em₁]; exact ha)
    (by show VecAt w x₁.mem (x₁.regs (bk K h BaseCosetsW.RDPostW.po)) o f; rw [a₂, em₁]; exact ho)
    (by show VecAt w x₁.mem (x₁.regs (bk K h BaseCosetsW.RDPostW.po2)) o' f
        rw [a₃, em₁]; exact ho')
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K h) with y₁ ⟨⟨hR₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₁.regs (bk K h BaseCosetsW.RDPostW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K h BaseCosetsW.RDPostW.frontier) = F := ⟨_, rfl⟩
  rw [hPR, hF₁r] at hR₁
  rw [hF₁r] at hlo₁ hhi₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq)
  wram_exec [hPR, hF₁r]
  refine ⟨by wram_simp; exact hR₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun c hc => by wram_simp; rw [hmem₁ c hc, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Called4

/-- The heights of the relabeled target labels: the coset and the labels. -/
def bwdHt (C : CosetF n n') (L : List (Vec n')) : ℕ := max (htCoset C) (htPts L)

/-- The bit bound of the basis and of the coordinates in `BwdW`. -/
def bwdβ (C : CosetF n n') (L : List (Vec n')) : ℕ :=
  max (2 * htCoset C) (2 * relK n' C.d (bwdHt C L))

/-- The instruction bound (and allocation) of `bwd1` on `(C, L)`. -/
def bwdCost (C : CosetF n n') (L : List (Vec n')) : ℕ :=
  BwdW.time n n' C.d (bwdHt C L) (bwdβ C L) L.length +
    BwdW.alloc n n' C.d (bwdHt C L) (bwdβ C L) L.length + 20

/-- The heights of a rebase of `C` onto `S`. -/
def rebHtL (C : CosetF n n') (S : List (Vec n)) : ℕ := max (htCoset C) (htPts S)

/-- The instruction bound (and allocation) of `reb1` on `(C, S)`. -/
def rebCostL (C : CosetF n n') (S : List (Vec n)) : ℕ :=
  RebaseListW.time n n' C.d (rebHtL C S) (2 * htCoset C) (2 * htCoset C) C.gens.length +
    RebaseListW.alloc n n' C.d (rebHtL C S) (2 * htCoset C) (2 * htCoset C) C.gens.length + 20

/-- Numerators and denominators from a height. -/
theorem num_den_le_of_ht {q : ℚ} {h : ℕ} (hq : ht q ≤ h) :
    q.num.natAbs ≤ 2 ^ h ∧ q.den ≤ 2 ^ h := by
  have := ht_le_iff.1 hq
  exact ⟨by have := le_max_left q.num.natAbs q.den; omega,
    by have := le_max_right q.num.natAbs q.den; omega⟩

section Called5

variable (K : Codes BS PF MO O)

/-- **The table as an array**: the header `[cnt]` at the frontier, then the row pointers of the
chain at `hd`, oldest first (`ChainToArray`); the address in `ao`. -/
def tab1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy ao frontier)) <|
  .seq (.op (.store ao cnt)) <|
  .seq (.op (.bin .add frontier ao cOne)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 10 ≤ 300)) DichotomyW.ChainToArray.hd) hd)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 10 ≤ 300)) DichotomyW.ChainToArray.cnt) cnt)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 10 ≤ 300)) DichotomyW.ChainToArray.frontier)
    frontier)) <|
  .seq (DichotomyW.ChainToArray.program.rename (bk K (hSmall K (by norm_num : 10 ≤ 300)))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 10 ≤ 300)) DichotomyW.ChainToArray.frontier))

/-- **The table as an array on the word RAM**: from the chain `tbl` at `hd` with `|tbl|` in `cnt`,
`tab1` leaves the pair table of `tbl.reverse` (`PairTabAt`) at `ao`, within `time |tbl| + 20`
instructions and `|tbl| + 1` cells. -/
theorem tab1_exec {w : ℕ} (x : Data (zone K + 64)) {f : ℕ} {tbl : Step4CoTable n n'}
    (hf : x.regs frontier = f) (h1 : x.regs cOne = 1) (hcnt : x.regs cnt = tbl.length)
    (htb : TblAt w x.mem (x.regs hd) tbl f) (hfit : Fits w (f + tbl.length + 2)) :
    ∃ y, ExecWithin w (tab1 K) x y (DichotomyW.ChainToArray.time tbl.length + 20) ∧
      PairTabAt w y.mem (y.regs ao) tbl.reverse (y.regs frontier) ∧
      y.regs frontier = f + 1 + tbl.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 10 ≤ 300) with hh
  have o₁ : ∀ i, bk K h i ≠ hd := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ cnt := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨H, hH⟩ : ∃ p, x.regs hd = p := ⟨_, rfl⟩
  rw [hH] at htb
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hch := chainAt_of_tblAt htb
  unfold tab1
  wram_exec [hf, hcnt, h1, hH]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have c₀ : x₁.mem f = tbl.length := by subst hx₁; wram_simp
  have a₁ : x₁.regs (bk K h DichotomyW.ChainToArray.hd) = H := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h DichotomyW.ChainToArray.cnt) = tbl.length := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h DichotomyW.ChainToArray.frontier) = f + 1 := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → q ≠ ao → q ≠ frontier →
      x₁.regs q = x.regs q := by
    intro q hq e₁ e₂
    have m₁ := bk_ne K h DichotomyW.ChainToArray.hd hq
    have m₂ := bk_ne K h DichotomyW.ChainToArray.cnt hq
    have m₃ := bk_ne K h DichotomyW.ChainToArray.frontier hq
    subst hx₁; wram_simp
  have x₁ao : x₁.regs ao = f := by subst hx₁; wram_simp
  wram_call (DichotomyW.ChainToArray.exec (x₁.comap (bk K h)) (v := tblPtr x.mem H tbl)
    (h := H) (N := tbl.length) (f := f + 1) a₁ a₂ a₃
    ((hch.mono_mem fun a ha => em₁ a ha).mono (by omega)) (by
      have := hfit; exact this.of_le (by omega)))
    renamed (bk_injective K h) with y₁ ⟨⟨-, hfr₁, hval₁, hmem₁⟩, hout₁⟩
  have hfr₁' : y₁.regs (bk K h DichotomyW.ChainToArray.frontier) = f + 1 + tbl.length := hfr₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [hmem₁ a (by omega), em₁ a ha]
  have k₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => bk_ne K h j hq
  have hP : PairTabAt w y₁.mem f tbl.reverse (f + 1 + tbl.length) := by
    refine ⟨by rw [List.length_reverse]; omega, by
      rw [hmem₁ f (by omega), c₀, List.length_reverse], fun e he => ?_⟩
    have he' : e < tbl.length := by rw [List.length_reverse] at he; exact he
    rw [hval₁ e he']
    exact ((pairEntryAt_tblPtr htb e he).mono_mem fun a ha => hm₁ a ha).mono (by omega)
  wram_exec [hfr₁']
  refine ⟨by wram_simp; rw [k₁ ao (by simp), x₁ao]; exact hP, by wram_simp,
    fun a ha => by wram_simp; exact hm₁ a ha,
    fun j hj e₁ e₂ => by wram_simp; rw [k₁ j hj, g₁ j hj e₁ e₂]⟩

/-- **The relabeled target labels** (`BwdW`) of the coset at `pc` and the list at `py2`; result
in `ao`. -/
def bwd1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 142 ≤ 300)) BwdW.pc) pc)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 142 ≤ 300)) BwdW.pl) py2)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 142 ≤ 300)) BwdW.beta) beta)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 142 ≤ 300)) BwdW.half) half)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 142 ≤ 300)) BwdW.frontier) frontier)) <|
  .seq (BwdW.program.rename (bk K (hSmall K (by norm_num : 142 ≤ 300)))) <|
  .seq (.op (.copy ao (bk K (hSmall K (by norm_num : 142 ≤ 300)) BwdW.res))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 142 ≤ 300)) BwdW.frontier))

/-- **The relabeled target labels on the word RAM**: `bwd1` leaves `L.map (step4BwdF C)` at `ao`,
within `bwdCost C L` instructions and cells. -/
theorem bwd1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ} {C : CosetF n n'}
    {L : List (Vec n')} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hL : VecListAt w x.mem (x.regs py2) L.get f) (hfit : Fits w (f + bwdCost C L)) :
    ∃ y, ExecWithin w (bwd1 K) x y (bwdCost C L) ∧
      VecListAt w y.mem (y.regs ao) (L.map (step4BwdF C)).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + bwdCost C L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 142 ≤ 300) with hh
  have hT : bwdCost C L = BwdW.time n n' C.d (bwdHt C L) (bwdβ C L) L.length +
      BwdW.alloc n n' C.d (bwdHt C L) (bwdβ C L) L.length + 20 := rfl
  obtain ⟨hsrc, hrep, -⟩ := htCoset_le_iff.1 (le_refl (htCoset C))
  have hBb : ∀ k l, (C.rep k l).num.natAbs ≤ 2 ^ bwdHt C L ∧ (C.rep k l).den ≤ 2 ^ bwdHt C L :=
    fun k l => num_den_le_of_ht ((hrep k l).trans (le_max_left _ _))
  have hYb : ∀ y ∈ L, ∀ l, (y l).num.natAbs ≤ 2 ^ bwdHt C L ∧ (y l).den ≤ 2 ^ bwdHt C L :=
    fun y hy l => num_den_le_of_ht (((htPts_le_iff.1 le_rfl) y hy l).trans (le_max_right _ _))
  have hSb : ∀ k l, ratBits (C.src k l) ≤ bwdβ C L := fun k l =>
    (SectionsW.ratBits_le_two_mul_ht _).trans
      ((Nat.mul_le_mul_left 2 (hsrc k l)).trans (le_max_left _ _))
  have hSd : ∀ k l, ratDigits w (C.src k l) ≤ bwdβ C L := fun k l =>
    (DichotomyW.ratDigits_le_ratBits hw _).trans (hSb k l)
  have hβ : 2 * relK n' C.d (bwdHt C L) ≤ bwdβ C L := le_max_right _ _
  have o₁ : ∀ i, bk K h i ≠ pc := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ py2 := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs py2 = p := ⟨_, rfl⟩
  rw [hPC] at hC
  rw [hPL] at hL
  unfold bwd1
  wram_exec [hPC, hPL, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h BwdW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h BwdW.pl) = PL := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h BwdW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K h BwdW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K h BwdW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne K h BwdW.pc hq
    have m₂ := bk_ne K h BwdW.pl hq
    have m₃ := bk_ne K h BwdW.beta hq
    have m₄ := bk_ne K h BwdW.half hq
    have m₅ := bk_ne K h BwdW.frontier hq
    subst hx₁; wram_simp
  wram_call (BwdW.exec hw (x₁.comap (bk K h)) (C := C) (L := L) (b := bwdHt C L) (β := bwdβ C L)
    a₃ a₄ a₅ (by show CosetAt w x₁.mem (x₁.regs (bk K h BwdW.pc)) C f; rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bk K h BwdW.pl)) L.get f; rw [a₂, em₁]; exact hL)
    hBb hYb hSb hSd hβ (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K h) with y₁ ⟨⟨hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₁.regs (bk K h BwdW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K h BwdW.frontier) = F := ⟨_, rfl⟩
  rw [hPR, hF₁r] at hV₁
  rw [hF₁r] at hlo₁ hhi₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq)
  wram_exec [hPR, hF₁r]
  refine ⟨by wram_simp; exact hV₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The assembly** (the code `A` of Lemma 18) on the Gram matrices at `pg1`, `pg2`, the
instance at `ab` and the fuel in `l1`; result in `ao`. -/
def asm1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hAsm K) K.A.pg) pg1)) <|
  .seq (.op (.copy (bk K (hAsm K) K.A.pg') pg2)) <|
  .seq (.op (.copy (bk K (hAsm K) K.A.pt) ab)) <|
  .seq (.op (.copy (bk K (hAsm K) K.A.pk) l1)) <|
  .seq (.op (.copy (bk K (hAsm K) K.A.beta) beta)) <|
  .seq (.op (.copy (bk K (hAsm K) K.A.half) half)) <|
  .seq (.op (.copy (bk K (hAsm K) K.A.frontier) frontier)) <|
  .seq (K.A.code.rename (bk K (hAsm K))) <|
  .seq (.op (.copy ao (bk K (hAsm K) K.A.res))) <|
  .op (.copy frontier (bk K (hAsm K) K.A.frontier))

/-- **The assembly on the word RAM**: `asm1` leaves `assemblyTabF BS PF MO (hermiteOf O) fuel G G' T`
(`OptCosetAt`) at `ao`, within `K.A.time w G G' fuel T + 20` instructions and cells. -/
theorem asm1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f fuel : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'}
    (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hT : AsmTabAt w x.mem (x.regs ab) T f) (hfuel : x.regs l1 = fuel)
    (hfit : Fits w (f + K.A.time w G G' fuel T + 20)) :
    ∃ y, ExecWithin w (asm1 K) x y (K.A.time w G G' fuel T + 20) ∧
      OptCosetAt w y.mem (y.regs ao) (assemblyTabF BS PF MO (LatticeCoW.hermiteOf O) fuel G G' T)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.A.time w G G' fuel T + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, n₂₄, n₂₅, n₂₆, n₂₇, n₂₈⟩ := K.A.roles_ne
  have o₁ : ∀ i, bk K (hAsm K) i ≠ pg1 := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K (hAsm K) i ≠ pg2 := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K (hAsm K) i ≠ ab := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K (hAsm K) i ≠ l1 := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K (hAsm K) i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K (hAsm K) i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₇ : ∀ i, bk K (hAsm K) i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₈ : ∀ i, bk K (hAsm K) i ≠ ao := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K (hAsm K)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpg'
  rw [hP3] at hT
  unfold asm1
  wram_exec [hP1, hP2, hP3, hfuel, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K (hAsm K) K.A.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K (hAsm K) K.A.pg') = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K (hAsm K) K.A.pt) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K (hAsm K) K.A.pk) = fuel := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K (hAsm K) K.A.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk K (hAsm K) K.A.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk K (hAsm K) K.A.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne K (hAsm K) K.A.pg hq
    have m₂ := bk_ne K (hAsm K) K.A.pg' hq
    have m₃ := bk_ne K (hAsm K) K.A.pt hq
    have m₄ := bk_ne K (hAsm K) K.A.pk hq
    have m₅ := bk_ne K (hAsm K) K.A.beta hq
    have m₆ := bk_ne K (hAsm K) K.A.half hq
    have m₇ := bk_ne K (hAsm K) K.A.frontier hq
    subst hx₁; wram_simp
  wram_call ((K.A.exec (x₁.comap (bk K (hAsm K))) (G := G) (G' := G') (T := T) (fuel := fuel)
    hw a₅ a₆ a₇ hG hG'
    (by show MatAt w x₁.mem (x₁.regs (bk K (hAsm K) K.A.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bk K (hAsm K) K.A.pg')) G' f; rw [a₂, em₁]; exact hpg')
    (by show AsmTabAt w x₁.mem (x₁.regs (bk K (hAsm K) K.A.pt)) T f; rw [a₃, em₁]; exact hT)
    a₄ (hfit.of_le (by omega))).rename (bk_injective K (hAsm K)))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk K (hAsm K) K.A.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K (hAsm K) K.A.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K (hAsm K) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **Rebasing to a list** (`RebaseListW`) of the coset at `ab` onto the list at `ps1`; result in
`ao`. -/
def reb1 : Code .standard (zone K + 64) :=
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 232 ≤ 300)) RebaseListW.pc) ab)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 232 ≤ 300)) RebaseListW.ps) ps1)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 232 ≤ 300)) RebaseListW.beta) beta)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 232 ≤ 300)) RebaseListW.half) half)) <|
  .seq (.op (.copy (bk K (hSmall K (by norm_num : 232 ≤ 300)) RebaseListW.frontier) frontier)) <|
  .seq (RebaseListW.program.rename (bk K (hSmall K (by norm_num : 232 ≤ 300)))) <|
  .seq (.op (.copy ao (bk K (hSmall K (by norm_num : 232 ≤ 300)) RebaseListW.res))) <|
  .op (.copy frontier (bk K (hSmall K (by norm_num : 232 ≤ 300)) RebaseListW.frontier))

/-- **Rebasing to a list on the word RAM**: `reb1` leaves `C.rebaseList S` (`OptCosetAt`) at `ao`,
within `rebCostL C S` instructions and cells. -/
theorem reb1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ} {C : CosetF n n'}
    {S : List (Vec n)} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hC : CosetAt w x.mem (x.regs ab) C f)
    (hS : VecListAt w x.mem (x.regs ps1) S.get f) (hfit : Fits w (f + rebCostL C S)) :
    ∃ y, ExecWithin w (reb1 K) x y (rebCostL C S) ∧
      OptCosetAt w y.mem (y.regs ao) (C.rebaseList S) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + rebCostL C S ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  set h := hSmall K (by norm_num : 232 ≤ 300) with hh
  have hT : rebCostL C S = RebaseListW.time n n' C.d (rebHtL C S) (2 * htCoset C)
      (2 * htCoset C) C.gens.length + RebaseListW.alloc n n' C.d (rebHtL C S) (2 * htCoset C)
      (2 * htCoset C) C.gens.length + 20 := rfl
  obtain ⟨hsrc, hrep, hgen⟩ := htCoset_le_iff.1 (le_refl (htCoset C))
  have hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ rebHtL C S ∧ (C.src k l).den ≤ 2 ^ rebHtL C S :=
    fun k l => num_den_le_of_ht ((hsrc k l).trans (le_max_left _ _))
  have hSb : ∀ v ∈ S, ∀ l, (v l).num.natAbs ≤ 2 ^ rebHtL C S ∧ (v l).den ≤ 2 ^ rebHtL C S :=
    fun v hv l => num_den_le_of_ht (((htPts_le_iff.1 le_rfl) v hv l).trans (le_max_right _ _))
  have hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ 2 * htCoset C := fun g hg i j =>
    (SectionsW.ratBits_le_two_mul_ht _).trans (by have := hgen g hg i j; omega)
  have hrb : ∀ k l, ratBits (C.rep k l) ≤ 2 * htCoset C := fun k l =>
    (SectionsW.ratBits_le_two_mul_ht _).trans (by have := hrep k l; omega)
  have o₁ : ∀ i, bk K h i ≠ ab := fun i => bk_ne K _ i (by simp)
  have o₂ : ∀ i, bk K h i ≠ ps1 := fun i => bk_ne K _ i (by simp)
  have o₃ : ∀ i, bk K h i ≠ beta := fun i => bk_ne K _ i (by simp)
  have o₄ : ∀ i, bk K h i ≠ half := fun i => bk_ne K _ i (by simp)
  have o₅ : ∀ i, bk K h i ≠ frontier := fun i => bk_ne K _ i (by simp)
  have o₆ : ∀ i, bk K h i ≠ ao := fun i => bk_ne K _ i (by simp)
  have hinj := bk_injective K h
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs ab = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs ps1 = p := ⟨_, rfl⟩
  rw [hPC] at hC
  rw [hPS] at hS
  unfold reb1
  wram_exec [hPC, hPS, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk K h RebaseListW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk K h RebaseListW.ps) = PS := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk K h RebaseListW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk K h RebaseListW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk K h RebaseListW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne K h RebaseListW.pc hq
    have m₂ := bk_ne K h RebaseListW.ps hq
    have m₃ := bk_ne K h RebaseListW.beta hq
    have m₄ := bk_ne K h RebaseListW.half hq
    have m₅ := bk_ne K h RebaseListW.frontier hq
    subst hx₁; wram_simp
  wram_call (RebaseListW.exec hw (x₁.comap (bk K h)) (C := C) (S := S) (b := rebHtL C S)
    (βg := 2 * htCoset C) (βr := 2 * htCoset C) a₃ a₄ a₅
    (by show CosetAt w x₁.mem (x₁.regs (bk K h RebaseListW.pc)) C f; rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bk K h RebaseListW.ps)) S.get f; rw [a₂, em₁]; exact hS)
    hsb hSb hgb hrb (hfit.of_le (by rw [hT]; omega)))
    renamed (bk_injective K h) with y₁ ⟨⟨hR₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₁.regs (bk K h RebaseListW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk K h RebaseListW.frontier) = F := ⟨_, rfl⟩
  rw [hPR, hF₁r] at hR₁
  rw [hF₁r] at hhi₁
  rw [hPR] at hlo₁
  have hlo : PR + 2 ≤ F₁ := by
    cases hrl : C.rebaseList S with
    | none => rw [hrl] at hR₁; exact hR₁.1
    | some D => rw [hrl] at hR₁; exact hR₁.1
  have hfr₁ : ∀ q : Fin (zone K + 64), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne K h j hq).trans (g₁ q hq)
  wram_exec [hPR, hF₁r]
  refine ⟨by wram_simp; exact hR₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Called5


/-! ### The frame of a Step 4 call -/

/-- The instruction bound (and allocation) of `smallAt` on `(M, X, W)`: the projected basis when
`W` is not the small side. -/
def smallCost (CH : SquareHNFCode O) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (X W : List (Vec m)) :
    ℕ :=
  (if W.length ≤ (spanBasis (LatticeCoW.hermiteOf O) X).length - W.length then 0
    else ShellCoW.projCost CH M (spanBasis (LatticeCoW.hermiteOf O) X) W) + 20

section FrameParts

variable (K : Codes BS PF MO O)

/-- `span1` on the list at `rx`, the result copied to `ro`. -/
def spanAt (rx ro : Fin (zone K + 64)) : Code .standard (zone K + 64) :=
  ram[ ab ← rx; ⟪span1 K⟫; ro ← ao ]

/-- `spanAt` leaves `spanBasis (hermiteOf O) L` at `ro`. -/
theorem spanAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m f : ℕ} {L : List (Vec m)}
    (rx ro : Fin (zone K + 64)) (hro : ro ≠ frontier) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hL : VecListAt w x.mem (x.regs rx) L.get f) (hfit : Fits w (f + ShellCoW.spanCost K.CH L)) :
    ∃ y, ExecWithin w (spanAt K rx ro) x y (ShellCoW.spanCost K.CH L + 2) ∧
      VecListAt w y.mem (y.regs ro) (spanBasis (LatticeCoW.hermiteOf O) L).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ShellCoW.spanCost K.CH L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ab → j ≠ ao → j ≠ ro → j ≠ frontier →
        y.regs j = x.regs j := by
  unfold spanAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 64), j ≠ ab → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  have eab : x₁.regs ab = x.regs rx := by subst hx₁; wram_simp
  wram_call (span1_exec K hw x₁ (by rw [e₁ beta (by simp)]; exact hbeta)
    (by rw [e₁ half (by simp)]; exact hhalf) ((e₁ frontier (by simp)).trans hf)
    (by rw [eab, em₁]; exact hL) hfit) with y₁ ⟨hS, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ => ?_⟩
  · wram_simp [hro]; exact hS
  · wram_simp [hro]; exact hF0
  · wram_simp [hro]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₃]; rw [hfr j hj a₂ a₄, e₁ j a₁]

/-- **The small side** `smallSideF` of the cut basis at `rw` in the span with basis at `rs`, for
the Gram matrix at `rg`: `W` itself if `|W| ≤ |S| - |W|`, otherwise `proj1`; result in `re`. -/
def smallAt (rg rs rw re : Fin (zone K + 64)) : Code .standard (zone K + 64) := ram[
  l1 ← *rw; l2 ← *rs; l2 ← l2 - l1;
  if l2 < l1 then [ ag ← rg; ab ← rs; aw ← rw; ⟪proj1 K⟫; re ← ao ] else [ re ← rw ] ]

/-- `smallAt` leaves `smallSideF (hermiteOf O) M X W` at `re`. -/
theorem smallAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m f : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {X W : List (Vec m)} (rg rs rw re : Fin (zone K + 64))
    (hre : re ≠ frontier) (hrw₁ : rw ≠ l1) (hrw₂ : rw ≠ l2)
    (hrs₁ : rs ≠ l1) (hrs₂ : rs ≠ l2) (hrg₁ : rg ≠ l1) (hrg₂ : rg ≠ l2) (hrs₃ : rs ≠ ag)
    (hrw₃ : rw ≠ ag) (hrw₄ : rw ≠ ab)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : MatAt w x.mem (x.regs rg) M f)
    (hS : VecListAt w x.mem (x.regs rs) (spanBasis (LatticeCoW.hermiteOf O) X).get f)
    (hW : VecListAt w x.mem (x.regs rw) W.get f) (hfit : Fits w (f + smallCost K.CH M X W)) :
    ∃ y, ExecWithin w (smallAt K rg rs rw re) x y (smallCost K.CH M X W) ∧
      VecListAt w y.mem (y.regs re) (smallSideF (LatticeCoW.hermiteOf O) M X W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + smallCost K.CH M X W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ l1 → j ≠ l2 → j ≠ ag → j ≠ ab → j ≠ aw →
        j ≠ ao → j ≠ re → j ≠ frontier → y.regs j = x.regs j := by
  set S := spanBasis (LatticeCoW.hermiteOf O) X with hSdef
  have hWl : x.mem (x.regs rw) = W.length := hW.2.1
  have hSl : x.mem (x.regs rs) = S.length := hS.2.1
  have hfl : Fits w W.length := hfit.of_le (by have := hW.1; omega)
  have hfs : Fits w S.length := hfit.of_le (by have := hS.1; omega)
  have hfs' : Fits w (S.length - W.length) := hfit.of_le (by have := hS.1; omega)
  unfold smallAt
  by_cases hsm : W.length ≤ S.length - W.length
  · have hT : smallCost K.CH M X W = 20 := by
      show (if W.length ≤ S.length - W.length then 0 else _) + 20 = 20
      rw [ite_eq_left hsm]
    have hnl : ¬ (S.length - W.length < W.length) := by omega
    have hsmF : smallSideF (LatticeCoW.hermiteOf O) M X W = W := by
      unfold smallSideF; rw [ite_eq_left hsm]
    rw [hT, hsmF]
    wram_exec [hWl, hSl, hnl, hrw₁, hrw₂, hrs₁, hrs₂]
    refine ⟨?_, by wram_simp [hre]; omega, by wram_simp [hre]; omega, fun a ha => by wram_simp,
      fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => by wram_simp [a₇, a₁, a₂]⟩
    wram_simp [hre]
    rw [hf]
    exact hW
  · have hT : smallCost K.CH M X W = ShellCoW.projCost K.CH M S W + 20 := by
      show (if W.length ≤ S.length - W.length then 0 else _) + 20 = _
      rw [ite_eq_right hsm]
    have hlt : S.length - W.length < W.length := by omega
    have hsmF : smallSideF (LatticeCoW.hermiteOf O) M X W =
        projBasis (LatticeCoW.hermiteOf O) M S W := by
      unfold smallSideF; rw [ite_eq_right hsm]
    rw [hT, hsmF]
    wram_exec [hWl, hSl, hlt, hrw₁, hrw₂, hrs₁, hrs₂]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ j : Fin (zone K + 64), j ≠ l1 → j ≠ l2 → j ≠ ag → j ≠ ab → j ≠ aw →
        x₁.regs j = x.regs j := by
      intro j a₁ a₂ a₃ a₄ a₅; subst hx₁; wram_simp
    have eag : x₁.regs ag = x.regs rg := by subst hx₁; wram_simp [hrg₁, hrg₂]
    have eab : x₁.regs ab = x.regs rs := by subst hx₁; wram_simp [hrs₁, hrs₂, hrs₃]
    have eaw : x₁.regs aw = x.regs rw := by subst hx₁; wram_simp [hrw₁, hrw₂, hrw₃, hrw₄]
    have eb : x₁.regs beta = x.regs beta := e₁ beta (by simp) (by simp) (by simp) (by simp) (by simp)
    wram_call (proj1_exec K hw x₁ (by rw [eb]; exact hbeta)
      (by rw [e₁ half (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hhalf)
      ((e₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp)).trans hf)
      (by rw [eag, em₁]; exact hM) (by rw [eab, em₁]; exact hS) (by rw [eaw, em₁]; exact hW)
      (hfit.of_le (by omega))) with y₁ ⟨hP, hF0, hF1, hm, hfr⟩
    wram_exec
    refine ⟨?_, by wram_simp [hre]; exact hF0, by wram_simp [hre]; omega,
      fun a ha => by wram_simp; rw [hm a ha, em₁],
      fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => ?_⟩
    · wram_simp [hre]; exact hP
    · wram_simp [a₇]; rw [hfr j hj a₆ a₈, e₁ j a₁ a₂ a₃ a₄ a₅]

/-- `side1` on the Gram matrix at `rg`, the small side at `rw` and the configuration at `rx`; the
labels copied to `ry`, the pieces to `rp`. -/
def sideAt (rg rw rx ry rp : Fin (zone K + 64)) : Code .standard (zone K + 64) :=
  ram[ ag ← rg; aw ← rw; ab ← rx; ⟪side1 K⟫; ry ← ao; rp ← ao2 ]

/-- `sideAt` leaves `labelsF M Eb X` at `ry` and `pieceTab M Eb X` at `rp`. -/
theorem sideAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {m f : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {Eb X : List (Vec m)} (rg rw rx ry rp : Fin (zone K + 64))
    (hry : ry ≠ frontier) (hrp : rp ≠ frontier) (hyp : ry ≠ rp) (hya : ry ≠ ao2)
    (hrw : rw ≠ ag) (hrx₁ : rx ≠ ag) (hrx₂ : rx ≠ aw)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : MatAt w x.mem (x.regs rg) M f) (hE : VecListAt w x.mem (x.regs rw) Eb.get f)
    (hX : VecListAt w x.mem (x.regs rx) X.get f) (hfit : Fits w (f + sideCost M Eb X)) :
    ∃ y, ExecWithin w (sideAt K rg rw rx ry rp) x y (sideCost M Eb X + 5) ∧
      VecListAt w y.mem (y.regs ry) (labelsF M Eb X).get (y.regs frontier) ∧
      PieceTabAt w y.mem (y.regs rp) (pieceTab M Eb X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + sideCost M Eb X ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ag → j ≠ aw → j ≠ ab → j ≠ ao → j ≠ ao2 →
        j ≠ ry → j ≠ rp → j ≠ frontier → y.regs j = x.regs j := by
  unfold sideAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 64), j ≠ ag → j ≠ aw → j ≠ ab → x₁.regs j = x.regs j := by
    intro j a₁ a₂ a₃; subst hx₁; wram_simp
  have eag : x₁.regs ag = x.regs rg := by subst hx₁; wram_simp
  have eaw : x₁.regs aw = x.regs rw := by subst hx₁; wram_simp [hrw]
  have eab : x₁.regs ab = x.regs rx := by subst hx₁; wram_simp [hrx₁, hrx₂]
  wram_call (side1_exec K hw x₁ (by rw [e₁ beta (by simp) (by simp) (by simp)]; exact hbeta)
    (by rw [e₁ half (by simp) (by simp) (by simp)]; exact hhalf)
    ((e₁ frontier (by simp) (by simp) (by simp)).trans hf)
    (by rw [eag, em₁]; exact hM) (by rw [eaw, em₁]; exact hE) (by rw [eab, em₁]; exact hX)
    hfit) with y₁ ⟨hY, hP, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => ?_⟩
  · wram_simp [hry, hyp]; exact hY
  · wram_simp [hrp, hya]; exact hP
  · wram_simp [hry, hrp]; exact hF0
  · wram_simp [hry, hrp]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₆, a₇]; rw [hfr j hj a₄ a₅ a₈, e₁ j a₁ a₂ a₃]

end FrameParts

/-- The cost of the first part of the frame: the spans of `X`, `X'` and the small sides. -/
def frameACost (K : Codes BS PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (a : Machine.Step4Args n n') : ℕ :=
  ShellCoW.spanCost K.CH a.2.1 + ShellCoW.spanCost K.CH a.2.2.1 +
    smallCost K.CH G a.2.1 a.2.2.2.1 + smallCost K.CH G' a.2.2.1 a.2.2.2.2 + 40

section FrameA

variable (K : Codes BS PF MO O)

/-- **The first part of the frame**: the arguments and the environment, the integral bases of `X`
and `X'` (`spanAt`) and the small sides (`smallAt`). -/
def frameA : Code .standard (zone K + 64) := ram[
  dd ← *pa; ta ← pa + cOne; px1 ← *ta; ta ← pa + cTwo; px2 ← *ta; ta ← pa + cThree; pw1 ← *ta;
  ta ← pa + cFour; pw2 ← *ta; pg1 ← *env; ta ← env + cOne; pg2 ← *ta;
  ⟪spanAt K px1 ps1⟫; ⟪spanAt K px2 ps2⟫;
  ⟪smallAt K pg1 ps1 pw1 pe1⟫; ⟪smallAt K pg2 ps2 pw2 pe2⟫ ]

/-- The registers kept by the frame. -/
abbrev keepF : List (Fin (zone K + 64)) := [pa, pb, env, beta, half, cZero, cOne, cTwo, cThree,
  cFour]

set_option maxHeartbeats 4000000 in
/-- **The first part of the frame on the word RAM.** -/
theorem frameA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {a : Machine.Step4Args n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (c₁ : x.regs cOne = 1) (c₂ : x.regs cTwo = 2) (c₃ : x.regs cThree = 3)
    (c₄ : x.regs cFour = 4) (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (harg : ShellCoW.Step4ArgAt w x.mem (x.regs pa) a f)
    (hfit : Fits w (f + frameACost K G G' a)) :
    ∃ y, ExecWithin w (frameA K) x y (frameACost K G G' a) ∧
      y.regs dd = a.1 ∧
      VecListAt w y.mem (y.regs px1) a.2.1.get (y.regs frontier) ∧
      VecListAt w y.mem (y.regs px2) a.2.2.1.get (y.regs frontier) ∧
      MatAt w y.mem (y.regs pg1) G (y.regs frontier) ∧
      MatAt w y.mem (y.regs pg2) G' (y.regs frontier) ∧
      VecListAt w y.mem (y.regs ps1) (spanBasis (LatticeCoW.hermiteOf O) a.2.1).get
        (y.regs frontier) ∧
      VecListAt w y.mem (y.regs pe1) (smallSideF (LatticeCoW.hermiteOf O) G a.2.1 a.2.2.2.1).get
        (y.regs frontier) ∧
      VecListAt w y.mem (y.regs pe2)
        (smallSideF (LatticeCoW.hermiteOf O) G' a.2.2.1 a.2.2.2.2).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + frameACost K G G' a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j ∈ keepF K, y.regs j = x.regs j := by
  obtain ⟨D, X, X', W, W'⟩ := a
  obtain ⟨hpa4, hD, hX, hX', hW, hW'⟩ := harg
  obtain ⟨henv1, hG, hG', -, -⟩ := henv
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPA] at hpa4 hD hX hX' hW hW'
  rw [hPE] at henv1 hG hG'
  have hT : frameACost K G G' (D, X, X', W, W') = ShellCoW.spanCost K.CH X +
      ShellCoW.spanCost K.CH X' + smallCost K.CH G X W + smallCost K.CH G' X' W' + 40 := rfl
  have hfits : ∀ v, v ≤ f + frameACost K G G' (D, X, X', W, W') → Fits w v :=
    fun v hv => hfit.of_le hv
  have f1 : Fits w (PA + 1) := hfits _ (by omega)
  have f2 : Fits w (PA + 2) := hfits _ (by omega)
  have f3 : Fits w (PA + 3) := hfits _ (by omega)
  have f4 : Fits w (PA + 4) := hfits _ (by omega)
  have f5 : Fits w (PE + 1) := hfits _ (by omega)
  have keep : ∀ j : Fin (zone K + 64), j ∈ keepF K → zone K ≤ (j : ℕ) ∧ j ≠ dd ∧ j ≠ ta ∧
      j ≠ px1 ∧ j ≠ px2 ∧ j ≠ pw1 ∧ j ≠ pw2 ∧ j ≠ pg1 ∧ j ≠ pg2 ∧ j ≠ ab ∧ j ≠ ao ∧ j ≠ ps1 ∧
      j ≠ ps2 ∧ j ≠ frontier ∧ j ≠ l1 ∧ j ≠ l2 ∧ j ≠ ag ∧ j ≠ aw ∧ j ≠ pe1 ∧ j ≠ pe2 := by
    intro j hj
    simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold frameA
  -- 0. the loads
  wram_exec [hPA, c₁, c₂, c₃, c₄, hPE, hD]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e₀ : ∀ j : Fin (zone K + 64), j ≠ dd → j ≠ ta → j ≠ px1 → j ≠ px2 → j ≠ pw1 → j ≠ pw2 →
      j ≠ pg1 → j ≠ pg2 → x₀.regs j = x.regs j := by
    intro j a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈; subst hx₀; wram_simp
  have v₀ : x₀.regs dd = D ∧ x₀.regs px1 = x.mem (PA + 1) ∧ x₀.regs px2 = x.mem (PA + 2) ∧
      x₀.regs pw1 = x.mem (PA + 3) ∧ x₀.regs pw2 = x.mem (PA + 4) ∧ x₀.regs pg1 = x.mem PE ∧
      x₀.regs pg2 = x.mem (PE + 1) := by
    subst hx₀; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hPA, hD, hPE]
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ := v₀
  have k₀ : ∀ j ∈ keepF K, x₀.regs j = x.regs j := fun j hj => by
    obtain ⟨-, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := keep j hj
    exact e₀ j h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  -- 1. the integral basis of `X`
  have b₀ : x₀.regs beta = radix w := by rw [k₀ beta (by simp)]; exact hbeta
  have h₀ : x₀.regs half = w / 2 := by rw [k₀ half (by simp)]; exact hhalf
  have fr₀ : x₀.regs frontier = f := by
    rw [e₀ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    exact hf
  have hX₀ : VecListAt w x₀.mem (x₀.regs px1) X.get f := by rw [v₂, em₀]; exact hX
  have hc₀ : Fits w (f + ShellCoW.spanCost K.CH X) := hfits _ (by omega)
  wram_call (spanAt_exec K hw x₀ (L := X) px1 ps1 (by simp) b₀ h₀ fr₀ hX₀ hc₀)
    with y₁ ⟨hS₁, hF0₁, hF1₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hS₁ hF0₁ hF1₁
  have mx₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₀]
  have r₁ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ab → j ≠ ao → j ≠ ps1 →
      j ≠ frontier → y₁.regs j = x₀.regs j := hfr₁
  -- 2. the integral basis of `X'`
  wram_exec
  wram_call (spanAt_exec K hw y₁ (L := X') px2 ps2 (by simp)
    (by rw [r₁ beta (by simp) (by simp) (by simp) (by simp) (by simp), k₀ beta (by simp)]
        exact hbeta)
    (by rw [r₁ half (by simp) (by simp) (by simp) (by simp) (by simp), k₀ half (by simp)]
        exact hhalf) hF₁
    (by rw [r₁ px2 (by simp) (by simp) (by simp) (by simp) (by simp), v₃]
        exact Proj.vecListAt_mono (hX'.mono_mem mx₁) hF0₁) (hfits _ (by omega)))
    with y₂ ⟨hS₂, hF0₂, hF1₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hS₂ hF0₂ hF1₂
  have mx₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hm₂ c (by omega), mx₁ c hc]
  have r₂ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ab → j ≠ ao → j ≠ ps1 → j ≠ ps2 →
      j ≠ frontier → y₂.regs j = x₀.regs j := fun j hj a₁ a₂ a₃ a₄ a₅ => by
    rw [hfr₂ j hj a₁ a₂ a₄ a₅, r₁ j hj a₁ a₂ a₃ a₅]
  have y₂ps1 : y₂.regs ps1 = y₁.regs ps1 := hfr₂ ps1 (by simp) (by simp) (by simp) (by simp)
    (by simp)
  have hS₁' : VecListAt w y₂.mem (y₂.regs ps1) (spanBasis (LatticeCoW.hermiteOf O) X).get F₂ := by
    rw [y₂ps1]; exact Proj.vecListAt_mono (hS₁.mono_mem hm₂) hF0₂
  -- 3. the small side of `W`
  have hG₂ : MatAt w y₂.mem (y₂.regs pg1) G F₂ := by
    rw [r₂ pg1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), v₆]
    exact RatVec.matAt_mono (hG.mono_mem mx₂) (by omega)
  have hW₂ : VecListAt w y₂.mem (y₂.regs pw1) W.get F₂ := by
    rw [r₂ pw1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), v₄]
    exact Proj.vecListAt_mono (hW.mono_mem mx₂) (by omega)
  wram_exec
  wram_call (smallAt_exec K hw y₂ (M := G) (X := X) (W := W) pg1 ps1 pw1 pe1 (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by rw [r₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      k₀ beta (by simp)]; exact hbeta)
    (by rw [r₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      k₀ half (by simp)]; exact hhalf) hF₂ hG₂ hS₁' hW₂ (hfits _ (by omega)))
    with y₃ ⟨hE₃, hF0₃, hF1₃, hm₃, hfr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hE₃ hF0₃ hF1₃
  have mx₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by rw [hm₃ c (by omega), mx₂ c hc]
  have r₃ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ab → j ≠ ao → j ≠ ps1 → j ≠ ps2 →
      j ≠ frontier → j ≠ l1 → j ≠ l2 → j ≠ ag → j ≠ aw → j ≠ pe1 → y₃.regs j = x₀.regs j :=
    fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ => by
      rw [hfr₃ j hj a₆ a₇ a₈ a₁ a₉ a₂ a₁₀ a₅, r₂ j hj a₁ a₂ a₃ a₄ a₅]
  have y₃ps1 : y₃.regs ps1 = y₂.regs ps1 := hfr₃ ps1 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have y₃ps2 : y₃.regs ps2 = y₂.regs ps2 := hfr₃ ps2 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 4. the small side of `W'`
  have hG₃ : MatAt w y₃.mem (y₃.regs pg2) G' F₃ := by
    rw [r₃ pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), v₇]
    exact RatVec.matAt_mono (hG'.mono_mem mx₃) (by omega)
  have hW₃ : VecListAt w y₃.mem (y₃.regs pw2) W'.get F₃ := by
    rw [r₃ pw2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), v₅]
    exact Proj.vecListAt_mono (hW'.mono_mem mx₃) (by omega)
  have hS₂' : VecListAt w y₃.mem (y₃.regs ps2) (spanBasis (LatticeCoW.hermiteOf O) X').get F₃ := by
    rw [y₃ps2]; exact Proj.vecListAt_mono (hS₂.mono_mem hm₃) hF0₃
  wram_call (smallAt_exec K hw y₃ (M := G') (X := X') (W := W') pg2 ps2 pw2 pe2 (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by rw [r₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), k₀ beta (by simp)]; exact hbeta)
    (by rw [r₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), k₀ half (by simp)]; exact hhalf)
    hF₃ hG₃ hS₂' hW₃ (hfits _ (by omega)))
    with y₄ ⟨hE₄, hF0₄, hF1₄, hm₄, hfr₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at hE₄ hF0₄ hF1₄
  have mx₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by rw [hm₄ c (by omega), mx₃ c hc]
  have r₄ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ab → j ≠ ao → j ≠ ps1 → j ≠ ps2 →
      j ≠ frontier → j ≠ l1 → j ≠ l2 → j ≠ ag → j ≠ aw → j ≠ pe1 → j ≠ pe2 →
      y₄.regs j = x₀.regs j :=
    fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ => by
      rw [hfr₄ j hj a₆ a₇ a₈ a₁ a₉ a₂ a₁₁ a₅, r₃ j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀]
  have y₄pe1 : y₄.regs pe1 = y₃.regs pe1 := hfr₄ pe1 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have y₄ps1 : y₄.regs ps1 = y₃.regs ps1 := hfr₄ ps1 (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have rr : ∀ j : Fin (zone K + 64), j ∈ [dd, px1, px2, pg1, pg2] → y₄.regs j = x₀.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      exact r₄ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)
  rw [hF₄]
  refine ⟨by rw [hT]; omega, by rw [rr dd (by simp), v₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, by rw [hT]; omega, mx₄, fun j hj => ?_⟩
  · rw [rr px1 (by simp), v₂]; exact Proj.vecListAt_mono (hX.mono_mem mx₄) (by omega)
  · rw [rr px2 (by simp), v₃]; exact Proj.vecListAt_mono (hX'.mono_mem mx₄) (by omega)
  · rw [rr pg1 (by simp), v₆]; exact RatVec.matAt_mono (hG.mono_mem mx₄) (by omega)
  · rw [rr pg2 (by simp), v₇]; exact RatVec.matAt_mono (hG'.mono_mem mx₄) (by omega)
  · rw [y₄ps1, y₃ps1]
    exact Proj.vecListAt_mono ((hS₁'.mono_mem hm₃).mono_mem fun a ha => hm₄ a (by omega))
      (by omega)
  · rw [y₄pe1]; exact Proj.vecListAt_mono (hE₃.mono_mem hm₄) hF0₄
  · exact hE₄
  · obtain ⟨h₀, -, -, -, -, -, -, -, -, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈,
      h₁₉⟩ := keep j hj
    rw [r₄ j h₀ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉, k₀ j hj]

end FrameA

/-- The cost of the second part of the frame: the labels and the pieces of both sides. -/
def frameBCost (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') : ℕ :=
  sideCost G fr.Eb fr.X + sideCost G' fr.Eb' fr.X' + 40

/-- **A frame record from its cells**: six cells `[D, →Y, →Y', →P, →P', →S]` at `F` over data
valid below `F`. -/
theorem frameAt_of_cells {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {w : ℕ} {m m₀ : ℕ → ℕ} {F PY PY' PT PT' PS : ℕ}
    {fr : Step4CoFrame n n'} (hm : ∀ c < F, m c = m₀ c) (c₀ : m F = fr.D) (c₁ : m (F + 1) = PY)
    (c₂ : m (F + 1 + 1) = PY') (c₃ : m (F + 1 + 1 + 1) = PT) (c₄ : m (F + 1 + 1 + 1 + 1) = PT')
    (c₅ : m (F + 1 + 1 + 1 + 1 + 1) = PS)
    (hY : VecListAt w m₀ PY (labelsF G fr.Eb fr.X).get F)
    (hY' : VecListAt w m₀ PY' (labelsF G' fr.Eb' fr.X').get F)
    (hP : PieceTabAt w m₀ PT (pieceTab G fr.Eb fr.X) F)
    (hP' : PieceTabAt w m₀ PT' (pieceTab G' fr.Eb' fr.X') F)
    (hS : VecListAt w m₀ PS (spanBasis HO fr.X).get F) : FrameAt HO G G' w m F fr (F + 6) := by
  have hm' : ∀ c < F, m c = m₀ c := hm
  refine ⟨by omega, c₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c₁]; exact Proj.vecListAt_mono (hY.mono_mem hm') (by omega)
  · rw [show F + 2 = F + 1 + 1 by omega, c₂]
    exact Proj.vecListAt_mono (hY'.mono_mem hm') (by omega)
  · rw [show F + 3 = F + 1 + 1 + 1 by omega, c₃]; exact (hP.mono_mem hm').mono (by omega)
  · rw [show F + 4 = F + 1 + 1 + 1 + 1 by omega, c₄]; exact (hP'.mono_mem hm').mono (by omega)
  · rw [show F + 5 = F + 1 + 1 + 1 + 1 + 1 by omega, c₅]
    exact Proj.vecListAt_mono (hS.mono_mem hm') (by omega)

section FrameB

variable (K : Codes BS PF MO O)

/-- **The second part of the frame**: the labels and the pieces of both sides (`sideAt`), then
the frame record `[D, →Y, →Y', →P, →P', →S]` at the frontier. -/
def frameB : Code .standard (zone K + 64) := ram[
  ⟪sideAt K pg1 pe1 px1 py1 pt1⟫; ⟪sideAt K pg2 pe2 px2 py2 pt2⟫;
  pfr ← frontier; *pfr ← dd; ta ← pfr + cOne; *ta ← py1; ta ← ta + cOne; *ta ← py2;
  ta ← ta + cOne; *ta ← pt1; ta ← ta + cOne; *ta ← pt2; ta ← ta + cOne; *ta ← ps1;
  frontier ← ta + cOne ]

set_option maxHeartbeats 4000000 in
/-- **The second part of the frame on the word RAM**: the frame record of `fr` at `pfr`, the
labels of both sides at `py1`, `py2`. -/
theorem frameB_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step4CoFrame n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (c₁ : x.regs cOne = 1) (hdd : x.regs dd = fr.D)
    (hX : VecListAt w x.mem (x.regs px1) fr.X.get f)
    (hX' : VecListAt w x.mem (x.regs px2) fr.X'.get f)
    (hG : MatAt w x.mem (x.regs pg1) G f) (hG' : MatAt w x.mem (x.regs pg2) G' f)
    (hS : VecListAt w x.mem (x.regs ps1) (spanBasis (LatticeCoW.hermiteOf O) fr.X).get f)
    (hE : VecListAt w x.mem (x.regs pe1) fr.Eb.get f)
    (hE' : VecListAt w x.mem (x.regs pe2) fr.Eb'.get f)
    (hfit : Fits w (f + frameBCost G G' fr)) :
    ∃ y, ExecWithin w (frameB K) x y (frameBCost G G' fr) ∧
      FrameAt (LatticeCoW.hermiteOf O) G G' w y.mem (y.regs pfr) fr (y.regs frontier) ∧
      VecListAt w y.mem (y.regs py1) (labelsF G fr.Eb fr.X).get (y.regs frontier) ∧
      VecListAt w y.mem (y.regs py2) (labelsF G' fr.Eb' fr.X').get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + frameBCost G G' fr ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j ∈ keepF K, y.regs j = x.regs j := by
  have hT : frameBCost G G' fr = sideCost G fr.Eb fr.X + sideCost G' fr.Eb' fr.X' + 40 := rfl
  have hfits : ∀ v, v ≤ f + frameBCost G G' fr → Fits w v := fun v hv => hfit.of_le hv
  have keep : ∀ j : Fin (zone K + 64), j ∈ keepF K → zone K ≤ (j : ℕ) ∧ j ≠ ag ∧ j ≠ aw ∧
      j ≠ ab ∧ j ≠ ao ∧ j ≠ ao2 ∧ j ≠ py1 ∧ j ≠ pt1 ∧ j ≠ py2 ∧ j ≠ pt2 ∧ j ≠ frontier ∧ j ≠ pfr ∧
      j ≠ ta := by
    intro j hj
    simp only [keepF, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold frameB
  -- 1. the source side
  wram_exec
  wram_call (sideAt_exec K hw x (M := G) (Eb := fr.Eb) (X := fr.X) pg1 pe1 px1 py1 pt1 (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hbeta hhalf hf hG hE hX
    (hfits _ (by omega))) with y₁ ⟨hY₁, hP₁, hF0₁, hF1₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hY₁ hP₁ hF0₁ hF1₁
  have r₁ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ag → j ≠ aw → j ≠ ab → j ≠ ao →
      j ≠ ao2 → j ≠ py1 → j ≠ pt1 → j ≠ frontier → y₁.regs j = x.regs j := hfr₁
  have rr₁ : ∀ j : Fin (zone K + 64), j ∈ [pg2, pe2, px2, ps1, dd, cOne, beta, half] →
      y₁.regs j = x.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact r₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)
  -- 2. the target side
  have mx₁ : ∀ c < f, y₁.mem c = x.mem c := hm₁
  wram_exec
  wram_call (sideAt_exec K hw y₁ (M := G') (Eb := fr.Eb') (X := fr.X') pg2 pe2 px2 py2 pt2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by rw [rr₁ beta (by simp)]; exact hbeta) (by rw [rr₁ half (by simp)]; exact hhalf) hF₁
    (by rw [rr₁ pg2 (by simp)]; exact RatVec.matAt_mono (hG'.mono_mem mx₁) hF0₁)
    (by rw [rr₁ pe2 (by simp)]; exact Proj.vecListAt_mono (hE'.mono_mem mx₁) hF0₁)
    (by rw [rr₁ px2 (by simp)]; exact Proj.vecListAt_mono (hX'.mono_mem mx₁) hF0₁)
    (hfits _ (by omega))) with y₂ ⟨hY₂, hP₂, hF0₂, hF1₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hY₂ hP₂ hF0₂ hF1₂
  have r₂ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ag → j ≠ aw → j ≠ ab → j ≠ ao →
      j ≠ ao2 → j ≠ py2 → j ≠ pt2 → j ≠ frontier → y₂.regs j = y₁.regs j := hfr₂
  have rr₂ : ∀ j : Fin (zone K + 64), j ∈ [py1, pt1, ps1, dd, cOne] → y₂.regs j = y₁.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      exact r₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)
  have hm₂' : ∀ c < F₁, y₂.mem c = y₁.mem c := hm₂
  have mx₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hm₂' c (by omega), mx₁ c hc]
  have d₀ : y₂.regs dd = fr.D := by rw [rr₂ dd (by simp), rr₁ dd (by simp), hdd]
  have d₁ : y₂.regs cOne = 1 := by rw [rr₂ cOne (by simp), rr₁ cOne (by simp), c₁]
  obtain ⟨PY, hPY⟩ : ∃ p, y₂.regs py1 = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, y₂.regs pt1 = p := ⟨_, rfl⟩
  obtain ⟨PY', hPY'⟩ : ∃ p, y₂.regs py2 = p := ⟨_, rfl⟩
  obtain ⟨PT', hPT'⟩ : ∃ p, y₂.regs pt2 = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₂.regs ps1 = p := ⟨_, rfl⟩
  have hY₁' : VecListAt w y₂.mem PY (labelsF G fr.Eb fr.X).get F₂ := by
    rw [← hPY, rr₂ py1 (by simp)]; exact Proj.vecListAt_mono (hY₁.mono_mem hm₂') hF0₂
  have hP₁' : PieceTabAt w y₂.mem PT (pieceTab G fr.Eb fr.X) F₂ := by
    rw [← hPT, rr₂ pt1 (by simp)]; exact (hP₁.mono_mem hm₂').mono hF0₂
  have hS₂ : VecListAt w y₂.mem PS (spanBasis (LatticeCoW.hermiteOf O) fr.X).get F₂ := by
    rw [← hPS, rr₂ ps1 (by simp), rr₁ ps1 (by simp)]
    exact Proj.vecListAt_mono (hS.mono_mem mx₂) (by omega)
  rw [hPY'] at hY₂
  rw [hPT'] at hP₂
  have fz : ∀ c, c ≤ 6 → Fits w (F₂ + c) := fun c hc => hfits _ (by omega)
  have g1 := fz 1 (by omega)
  have g2 : Fits w (F₂ + 1 + 1) := hfits _ (by omega)
  have g3 : Fits w (F₂ + 1 + 1 + 1) := hfits _ (by omega)
  have g4 : Fits w (F₂ + 1 + 1 + 1 + 1) := hfits _ (by omega)
  have g5 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1) := hfits _ (by omega)
  have g6 : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1) := hfits _ (by omega)
  wram_exec [hF₂, d₀, d₁, hPY, hPY', hPT, hPT', hPS]
  refine ⟨?_, ?_, ?_, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun c hc => by wram_simp; exact mx₂ c hc,
    fun j hj => ?_⟩
  · wram_simp
    exact frameAt_of_cells (m₀ := y₂.mem)
      (fun c hc => by simp (disch := omega) only [Function.update_of_ne])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_self])
      hY₁' hY₂ hP₁' hP₂ hS₂
  · wram_simp
    rw [hPY]
    exact Proj.vecListAt_mono (hY₁'.mono_mem fun c hc => by
      simp (disch := omega) only [Function.update_of_ne]) (by omega)
  · wram_simp
    rw [hPY']
    exact Proj.vecListAt_mono (hY₂.mono_mem fun c hc => by
      simp (disch := omega) only [Function.update_of_ne]) (by omega)
  · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := keep j hj
    wram_simp
    rw [r₂ j h₀ h₁ h₂ h₃ h₄ h₅ h₈ h₉ h₁₀, r₁ j h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₁₀]

end FrameB

/-- The cost of the frame. -/
def frameCost (K : Codes BS PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (a : Machine.Step4Args n n') : ℕ :=
  frameACost K G G' a + frameBCost G G' (step4CoFrameOf (LatticeCoW.hermiteOf O) G G' a) + 2

/-- **The start bound of Step 4**: the frame, the integral bases of the labels and the records. -/
def startTime (K : Codes BS PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (a : Machine.Step4Args n n') : ℕ :=
  frameCost K G G' a +
    ShellCoW.spanCost K.CH (labelsF G (smallSideF (LatticeCoW.hermiteOf O) G a.2.1 a.2.2.2.1)
      a.2.1) +
    ShellCoW.spanCost K.CH (labelsF G' (smallSideF (LatticeCoW.hermiteOf O) G' a.2.2.1 a.2.2.2.2)
      a.2.2.1) + 60

/-- **The outcome of the start from its cells**: the request `[0, →B, →B']`, the state
`[0, →fr]` and the record `[0, →req, →st]` at `F`, `F + 3`, `F + 5`. -/
theorem yieldAt_startRec {R : CoRep n n'} {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} {m m₀ : ℕ → ℕ}
    {F PB PB' PF : ℕ} {B : List (Vec n)} {B' : List (Vec n')} {fr : Step4CoFrame n n'}
    (hm : ∀ c < F, m c = m₀ c) (c₀ : m F = 0) (c₁ : m (F + 1) = PB) (c₂ : m (F + 1 + 1) = PB')
    (c₃ : m (F + 1 + 1 + 1) = 0) (c₄ : m (F + 1 + 1 + 1 + 1) = PF)
    (c₅ : m (F + 1 + 1 + 1 + 1 + 1) = 0) (c₆ : m (F + 1 + 1 + 1 + 1 + 1 + 1) = F)
    (c₇ : m (F + 1 + 1 + 1 + 1 + 1 + 1 + 1) = F + 1 + 1 + 1)
    (hB : VecListAt w m₀ PB B.get F) (hB' : VecListAt w m₀ PB' B'.get F)
    (hli : LinearIndependent ℚ B.get) (hli' : LinearIndependent ℚ B'.get)
    (hfr : FrameAt HO G G' w m₀ PF fr F) :
    YieldAt R (stateRep HO G G') w m (F + 1 + 1 + 1 + 1 + 1) (.call (.lattice B B') (.label fr))
      (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by
  refine ⟨by omega, c₅, ?_, ?_⟩
  · rw [show F + 1 + 1 + 1 + 1 + 1 + 1 = F + 1 + 1 + 1 + 1 + 1 + 1 from rfl, c₆]
    refine hR.req ⟨c₀, by omega, ?_, ?_, hli, hli'⟩
    · rw [c₁]; exact Proj.vecListAt_mono (hB.mono_mem hm) (by omega)
    · rw [show F + 2 = F + 1 + 1 by omega, c₂]
      exact Proj.vecListAt_mono (hB'.mono_mem hm) (by omega)
  · rw [show F + 1 + 1 + 1 + 1 + 1 + 2 = F + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, c₇]
    refine ⟨by omega, c₃, ?_⟩
    rw [show F + 1 + 1 + 1 + 1 = F + 1 + 1 + 1 + 1 from rfl, c₄]
    exact (hfr.mono_mem hm).mono (by omega)

section Start

variable (K : Codes BS PF MO O)

/-- **The frame** (`frameA`, then `frameB`). -/
def frame : Code .standard (zone K + 64) := .seq (frameA K) (frameB K)

/-- **The frame on the word RAM**: the frame record of `step4CoFrameOf (hermiteOf O) G G' a` at
`pfr` and the labels of both sides at `py1`, `py2`. -/
theorem frame_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 64)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {a : Machine.Step4Args n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (c₁ : x.regs cOne = 1) (c₂ : x.regs cTwo = 2) (c₃ : x.regs cThree = 3)
    (c₄ : x.regs cFour = 4) (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (harg : ShellCoW.Step4ArgAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + frameCost K G G' a)) :
    ∃ y, ExecWithin w (frame K) x y (frameCost K G G' a) ∧
      FrameAt (LatticeCoW.hermiteOf O) G G' w y.mem (y.regs pfr)
        (step4CoFrameOf (LatticeCoW.hermiteOf O) G G' a) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs py1)
        (labelsF G (smallSideF (LatticeCoW.hermiteOf O) G a.2.1 a.2.2.2.1) a.2.1).get
        (y.regs frontier) ∧
      VecListAt w y.mem (y.regs py2)
        (labelsF G' (smallSideF (LatticeCoW.hermiteOf O) G' a.2.2.1 a.2.2.2.2) a.2.2.1).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + frameCost K G G' a ∧
      (∀ c < f, y.mem c = x.mem c) ∧ ∀ j ∈ keepF K, y.regs j = x.regs j := by
  have hT : frameCost K G G' a = frameACost K G G' a +
      frameBCost G G' (step4CoFrameOf (LatticeCoW.hermiteOf O) G G' a) + 2 := rfl
  unfold frame
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (frameA_exec K hw x hbeta hhalf hf c₁ c₂ c₃ c₄ henv harg
    (hfit.of_le (by omega))) with y₁ ⟨hD, hX, hX', hG, hG', hS, hE, hE', hF0, hF1, hm, hk⟩
  wram_call (frameB_exec K hw y₁ (G := G) (G' := G')
    (fr := step4CoFrameOf (LatticeCoW.hermiteOf O) G G' a) (by rw [hk beta (by simp)]; exact hbeta)
    (by rw [hk half (by simp)]; exact hhalf) rfl (by rw [hk cOne (by simp)]; exact c₁) hD hX hX'
    hG hG' hS hE hE' (hfit.of_le (by omega)))
    with y₂ ⟨hFr, hY, hY', hF0₂, hF1₂, hm₂, hk₂⟩
  refine ⟨by omega, hFr, hY, hY', by omega, by omega, fun c hc => by rw [hm₂ c (by omega), hm c hc],
    fun j hj => by rw [hk₂ j hj, hk j hj]⟩

/-- **The start code of Step 4**: the constants; the frame; the integral bases `spanBasis Y`,
`spanBasis Y'` of the label lattices; the request `[0, →B, →B']`, the state `[0, →fr]` and the
outcome record `[0, →req, →st]`. -/
def start : Code .standard (zone K + 64) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3; cFour ← #4;
  ⟪frame K⟫;
  ⟪spanAt K py1 pB1⟫; ⟪spanAt K py2 pB2⟫;
  preq ← frontier; *preq ← cZero; ta ← preq + cOne; *ta ← pB1; ta ← ta + cOne; *ta ← pB2;
  pst ← ta + cOne; *pst ← cZero; ta ← pst + cOne; *ta ← pfr;
  res ← ta + cOne; *res ← cZero; ta ← res + cOne; *ta ← preq; ta ← ta + cOne; *ta ← pst;
  frontier ← ta + cOne ]

set_option maxHeartbeats 4000000 in
/-- **The start code on the word RAM**, in the form of `TransitionCode.exec_start`: from the
arguments at `pa` (`ShellCoW.Step4ArgAt`) and the environment at `env`, it writes the outcome
`(step4Co BS PF MO (hermiteOf O) G G').start a` (the label lattice request on
`step4LatticeArgsF`, suspending in `label`) and puts its address in `res`, within
`startTime K G G' a` instructions and cells, preserving `env`, `beta` and `half`. -/
theorem start_exec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') {w : ℕ} (x : Data (zone K + 64))
    {f : ℕ} {a : Machine.Step4Args n n'} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f) (harg : argRep.At w x.mem (x.regs pa) a f)
    (hfit : Fits w (f + startTime K G G' a)) :
    CitedRun w (start K) x frontier [env, beta, half] f (startTime K G G' a)
      fun y => YieldAt R (stateRep (LatticeCoW.hermiteOf O) G G') w y.mem (y.regs res)
        ((step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').start a) (y.regs frontier) := by
  set HO := LatticeCoW.hermiteOf O with hHO
  set Y := labelsF G (smallSideF HO G a.2.1 a.2.2.2.1) a.2.1 with hY
  set Y' := labelsF G' (smallSideF HO G' a.2.2.1 a.2.2.2.2) a.2.2.1 with hY'
  have hT : startTime K G G' a = frameCost K G G' a + ShellCoW.spanCost K.CH Y +
      ShellCoW.spanCost K.CH Y' + 60 := rfl
  have hfits : ∀ v, v ≤ f + startTime K G G' a → Fits w v := fun v hv => hfit.of_le hv
  have hstart : (step4Co BS PF MO HO G G').start a =
      .call (.lattice (spanBasis HO Y) (spanBasis HO Y')) (.label (step4CoFrameOf HO G G' a)) := rfl
  rw [hstart]
  have f1 : Fits w 1 := hfits _ (by omega)
  have f2 : Fits w 2 := hfits _ (by omega)
  have f3 : Fits w 3 := hfits _ (by omega)
  have f4 : Fits w 4 := hfits _ (by omega)
  show ∃ y, _
  unfold start
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 64), j ≠ cZero → j ≠ cOne → j ≠ cTwo → j ≠ cThree → j ≠ cFour →
      x₁.regs j = x.regs j := by
    intro j a₁ a₂ a₃ a₄ a₅; subst hx₁; wram_simp
  have v₁ : x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧ x₁.regs cThree = 3 ∧ x₁.regs cFour = 4 ∧
      x₁.regs cZero = 0 := by
    subst hx₁; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
  obtain ⟨d₁, d₂, d₃, d₄, d₀⟩ := v₁
  have henv' : LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs env) f := by
    rw [e₁ env (by simp) (by simp) (by simp) (by simp) (by simp), em₁]; exact hR.env henv
  have harg' : ShellCoW.Step4ArgAt w x₁.mem (x₁.regs pa) a f := by
    rw [e₁ pa (by simp) (by simp) (by simp) (by simp) (by simp), em₁]; exact harg
  -- 1. the frame
  wram_call (frame_exec K hw x₁ (G := G) (G' := G') (a := a)
    (by rw [e₁ beta (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hbeta)
    (by rw [e₁ half (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hhalf)
    (by rw [e₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hf)
    d₁ d₂ d₃ d₄ henv' harg' (hfits _ (by omega)))
    with y₁ ⟨hFr₁, hY₁, hY'₁, hF0₁, hF1₁, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hFr₁ hY₁ hY'₁ hF0₁ hF1₁
  have mx₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have kk₁ : ∀ j ∈ keepF K, y₁.regs j = x₁.regs j := hk₁
  -- 2. the integral basis of `Y`
  wram_exec
  wram_call (spanAt_exec K hw y₁ (L := Y) py1 pB1 (by simp)
    (by rw [kk₁ beta (by simp), e₁ beta (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hbeta)
    (by rw [kk₁ half (by simp), e₁ half (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hhalf) hF₁ hY₁ (hfits _ (by omega))) with y₂ ⟨hB₂, hF0₂, hF1₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hB₂ hF0₂ hF1₂
  have r₂ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ab → j ≠ ao → j ≠ pB1 →
      j ≠ frontier → y₂.regs j = y₁.regs j := hfr₂
  -- 3. the integral basis of `Y'`
  wram_exec
  wram_call (spanAt_exec K hw y₂ (L := Y') py2 pB2 (by simp)
    (by rw [r₂ beta (by simp) (by simp) (by simp) (by simp) (by simp), kk₁ beta (by simp),
          e₁ beta (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hbeta)
    (by rw [r₂ half (by simp) (by simp) (by simp) (by simp) (by simp), kk₁ half (by simp),
          e₁ half (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hhalf) hF₂
    (by rw [r₂ py2 (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact Proj.vecListAt_mono (hY'₁.mono_mem hm₂) hF0₂)
    (hfits _ (by omega))) with y₃ ⟨hB₃, hF0₃, hF1₃, hm₃, hfr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hB₃ hF0₃ hF1₃
  have r₃ : ∀ j : Fin (zone K + 64), zone K ≤ (j : ℕ) → j ≠ ab → j ≠ ao → j ≠ pB1 → j ≠ pB2 →
      j ≠ frontier → y₃.regs j = y₁.regs j := fun j hj a₁ a₂ a₃ a₄ a₅ => by
    rw [hfr₃ j hj a₁ a₂ a₄ a₅, r₂ j hj a₁ a₂ a₃ a₅]
  have hm₂' : ∀ c < F₁, y₂.mem c = y₁.mem c := hm₂
  have hm₃' : ∀ c < F₂, y₃.mem c = y₂.mem c := hm₃
  have m₃₁ : ∀ c < F₁, y₃.mem c = y₁.mem c := fun c hc => by
    rw [hm₃' c (by omega), hm₂' c hc]
  have kk₃ : ∀ j ∈ [env, beta, half, cZero, cOne, pfr], y₃.regs j = y₁.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact r₃ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have y₃pB1 : y₃.regs pB1 = y₂.regs pB1 := hfr₃ pB1 (by simp) (by simp) (by simp) (by simp)
    (by simp)
  obtain ⟨PB, hPB⟩ : ∃ p, y₃.regs pB1 = p := ⟨_, rfl⟩
  obtain ⟨PB', hPB'⟩ : ∃ p, y₃.regs pB2 = p := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ p, y₃.regs pfr = p := ⟨_, rfl⟩
  have z₀ : y₃.regs cZero = 0 := by
    rw [kk₃ cZero (by simp), kk₁ cZero (by simp)]; exact d₀
  have z₁ : y₃.regs cOne = 1 := by
    rw [kk₃ cOne (by simp), kk₁ cOne (by simp)]; exact d₁
  have hB₂' : VecListAt w y₃.mem PB (spanBasis HO Y).get F₃ := by
    rw [← hPB, y₃pB1]; exact Proj.vecListAt_mono (hB₂.mono_mem hm₃') hF0₃
  have hB₃' : VecListAt w y₃.mem PB' (spanBasis HO Y').get F₃ := by rw [← hPB']; exact hB₃
  have hFr₃ : FrameAt HO G G' w y₃.mem PF (step4CoFrameOf HO G G' a) F₃ := by
    rw [← hPF, kk₃ pfr (by simp)]; exact (hFr₁.mono_mem m₃₁).mono (by omega)
  have fz : ∀ c, c ≤ 8 → Fits w (F₃ + c) := fun c hc => hfits _ (by omega)
  have g1 : Fits w (F₃ + 1) := fz 1 (by omega)
  have g2 : Fits w (F₃ + 1 + 1) := fz 2 (by omega)
  have g3 : Fits w (F₃ + 1 + 1 + 1) := fz 3 (by omega)
  have g4 : Fits w (F₃ + 1 + 1 + 1 + 1) := fz 4 (by omega)
  have g5 : Fits w (F₃ + 1 + 1 + 1 + 1 + 1) := fz 5 (by omega)
  have g6 : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1) := fz 6 (by omega)
  have g7 : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 7 (by omega)
  have g8 : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := fz 8 (by omega)
  wram_exec [hF₃, z₀, z₁, hPB, hPB', hPF]
  have mx₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [m₃₁ c (by omega), mx₁ c hc]
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun c hc => by wram_simp; exact mx₃ c hc, ?_⟩
  · wram_simp
    exact yieldAt_startRec hR (m₀ := y₃.mem) (fun c hc => by simp (disch := omega) only
        [Function.update_of_ne])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_of_ne, Function.update_self])
      (by simp (disch := omega) only [Function.update_self])
      hB₂' hB₃' (linearIndependent_spanBasis HO Y) (linearIndependent_spanBasis HO Y') hFr₃
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · wram_simp
      rw [kk₃ env (by simp), kk₁ env (by simp), e₁ env (by simp) (by simp) (by simp) (by simp)
        (by simp)]
    · wram_simp
      rw [kk₃ beta (by simp), kk₁ beta (by simp), e₁ beta (by simp) (by simp) (by simp)
        (by simp) (by simp)]
    · wram_simp
      rw [kk₃ half (by simp), kk₁ half (by simp), e₁ half (by simp) (by simp) (by simp)
        (by simp) (by simp)]

end Start

end Step4CoW

end SingleExponentialLIP.WordRAM
