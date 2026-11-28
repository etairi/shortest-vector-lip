import SingleExponentialLIP.WordRAM.Machine.AsmCoW

/-!
# Lemma 18 on the word RAM: registers and the called phases

Continuation of `AsmCoW.lean` (the transitions of the coroutine `asmCo BS PF MO HO G G'` of
`Algorithm/AssemblyCo.lean`, one node of the first-order assembly of Lemma 18 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, on the word RAM); no
numbered statement of the paper is proved here.

* **Registers.** The programs run on `Fin (zone Φ + 48)`: the phases `Φ : Phases BS PF MO HO` and
  the zero coset (`BaseCosetsW.ZeroCosetW`) run in prefixes of the bank `0, …, zone Φ - 1` (`bk`),
  and the 48 registers of the transitions lie above it.
* **The called phases**, each with its exact contract: `pts1` (`PtsCode`), `leaf1` (`LeafCode`),
  `frame1` (`FrameCode`), `node1` (`NodeCode`), `first1` (`FirstCode`), `second1` (`SecondCode`),
  `merge1` (`MergeCode`) and `zero1` (the zero coset `zeroCosetF n n'`). Each copies its inputs into
  the bank, runs the renamed program, and copies its outputs and the frontier back; the registers
  of the transitions other than the outputs and the frontier are kept, and memory below the
  initial frontier is unchanged.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmCoW

variable {n n' : ℕ}

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-- The bank of the called programs: the registers `0, …, zone Φ - 1`. -/
def zone (Φ : Phases BS PF MO HO) : ℕ :=
  Φ.pts.r + Φ.leaf.r + Φ.frame.r + Φ.node.r + Φ.first.r + Φ.second.r + Φ.merge.r + 8

/-! ### Registers

The programs run on `Fin (zone Φ + 48)`: the called programs in prefixes of the bank (`bk`), and
the registers `z, …, z + 47` below. -/

/-- First input: the arguments (start) or the suspended state (resume). -/
abbrev pa {z : ℕ} : Fin (z + 48) := ⟨z, by omega⟩
/-- Second input (resume): the answer. -/
abbrev pb {z : ℕ} : Fin (z + 48) := ⟨z + 1, by omega⟩
/-- The environment `[→G, →G']` (preserved). -/
abbrev env {z : ℕ} : Fin (z + 48) := ⟨z + 2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 48) := ⟨z + 3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 48) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 48) := ⟨z + 5, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (z + 48) := ⟨z + 6, by omega⟩
/-- The Gram matrix `G`. -/
abbrev pg1 {z : ℕ} : Fin (z + 48) := ⟨z + 7, by omega⟩
/-- The Gram matrix `G'`. -/
abbrev pg2 {z : ℕ} : Fin (z + 48) := ⟨z + 8, by omega⟩
/-- The dimension `n`. -/
abbrev nn1 {z : ℕ} : Fin (z + 48) := ⟨z + 9, by omega⟩
/-- The dimension `n'`. -/
abbrev nn2 {z : ℕ} : Fin (z + 48) := ⟨z + 10, by omega⟩
/-- An instance (the node of the start, or a first call). -/
abbrev pti {z : ℕ} : Fin (z + 48) := ⟨z + 11, by omega⟩
/-- The points of the node. -/
abbrev ppts {z : ℕ} : Fin (z + 48) := ⟨z + 12, by omega⟩
/-- The number of distinct source points. -/
abbrev d1 {z : ℕ} : Fin (z + 48) := ⟨z + 13, by omega⟩
/-- The number of distinct target points. -/
abbrev d2 {z : ℕ} : Fin (z + 48) := ⟨z + 14, by omega⟩
/-- The frame. -/
abbrev pfr {z : ℕ} : Fin (z + 48) := ⟨z + 15, by omega⟩
/-- The index of the next transversal element. -/
abbrev kk {z : ℕ} : Fin (z + 48) := ⟨z + 16, by omega⟩
/-- The number of transversal elements. -/
abbrev nR {z : ℕ} : Fin (z + 48) := ⟨z + 17, by omega⟩
/-- The relabeled node. -/
abbrev pT {z : ℕ} : Fin (z + 48) := ⟨z + 18, by omega⟩
/-- Its pair data. -/
abbrev ppd {z : ℕ} : Fin (z + 48) := ⟨z + 19, by omega⟩
/-- The chain of second-call answers. -/
abbrev pcn {z : ℕ} : Fin (z + 48) := ⟨z + 20, by omega⟩
/-- The number of second-call answers. -/
abbrev ncn {z : ℕ} : Fin (z + 48) := ⟨z + 21, by omega⟩
/-- The chain of rows. -/
abbrev ptb {z : ℕ} : Fin (z + 48) := ⟨z + 22, by omega⟩
/-- The number of rows. -/
abbrev ntb {z : ℕ} : Fin (z + 48) := ⟨z + 23, by omega⟩
/-- The index of the source label. -/
abbrev ii {z : ℕ} : Fin (z + 48) := ⟨z + 24, by omega⟩
/-- The index of the target label. -/
abbrev jj {z : ℕ} : Fin (z + 48) := ⟨z + 25, by omega⟩
/-- The number of new source labels. -/
abbrev lenA {z : ℕ} : Fin (z + 48) := ⟨z + 26, by omega⟩
/-- The number of new target labels. -/
abbrev lenB {z : ℕ} : Fin (z + 48) := ⟨z + 27, by omega⟩
/-- The first call of the current pair. -/
abbrev pJ {z : ℕ} : Fin (z + 48) := ⟨z + 28, by omega⟩
/-- A record of the empty coset. -/
abbrev pnone {z : ℕ} : Fin (z + 48) := ⟨z + 29, by omega⟩
/-- An answer. -/
abbrev pans {z : ℕ} : Fin (z + 48) := ⟨z + 30, by omega⟩
/-- A state record. -/
abbrev pst {z : ℕ} : Fin (z + 48) := ⟨z + 31, by omega⟩
/-- The flag of the table loop. -/
abbrev go {z : ℕ} : Fin (z + 48) := ⟨z + 32, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 48) := ⟨z + 33, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 48) := ⟨z + 34, by omega⟩
/-- Scratch. -/
abbrev tc {z : ℕ} : Fin (z + 48) := ⟨z + 35, by omega⟩
/-- Result of a called program. -/
abbrev ao {z : ℕ} : Fin (z + 48) := ⟨z + 36, by omega⟩
/-- Second result of a called program. -/
abbrev ao2 {z : ℕ} : Fin (z + 48) := ⟨z + 37, by omega⟩
/-- A new row. -/
abbrev pent {z : ℕ} : Fin (z + 48) := ⟨z + 38, by omega⟩
/-- The basis `spanBasis X` of the frame. -/
abbrev pS {z : ℕ} : Fin (z + 48) := ⟨z + 39, by omega⟩
/-- Constant zero. -/
abbrev cZero {z : ℕ} : Fin (z + 48) := ⟨z + 40, by omega⟩
/-- Constant one. -/
abbrev cOne {z : ℕ} : Fin (z + 48) := ⟨z + 41, by omega⟩
/-- Constant two. -/
abbrev cTwo {z : ℕ} : Fin (z + 48) := ⟨z + 42, by omega⟩
/-- The new source labels. -/
abbrev pyl {z : ℕ} : Fin (z + 48) := ⟨z + 43, by omega⟩
/-- The new target labels. -/
abbrev pzl {z : ℕ} : Fin (z + 48) := ⟨z + 44, by omega⟩
/-- Scratch. -/
abbrev td {z : ℕ} : Fin (z + 48) := ⟨z + 45, by omega⟩
/-- Spare. -/
abbrev sp1 {z : ℕ} : Fin (z + 48) := ⟨z + 46, by omega⟩
/-- Spare. -/
abbrev sp2 {z : ℕ} : Fin (z + 48) := ⟨z + 47, by omega⟩

/-- Reading a cell of a memory written by straight-line code. -/
macro "asm_cell_tac" : tactic =>
  `(tactic| (simp (disch := omega) only [Function.update_apply, ite_eq_right, ite_true]))

/-! ### Banks -/

section Banks

/-- A prefix of the bank, of `k ≤ zone Φ` registers. -/
def bk (Φ : Phases BS PF MO HO) {k : ℕ} (h : k ≤ zone Φ) : Fin k → Fin (zone Φ + 48) :=
  Fin.castLE (by omega)

/-- A prefix of the bank is injective. -/
theorem bk_injective (Φ : Phases BS PF MO HO) {k : ℕ} (h : k ≤ zone Φ) : (bk Φ h).Injective :=
  Fin.castLE_injective _

/-- A prefix of the bank avoids the registers from `zone Φ` on. -/
theorem bk_ne (Φ : Phases BS PF MO HO) {k : ℕ} (h : k ≤ zone Φ) (i : Fin k)
    {q : Fin (zone Φ + 48)} (hq : zone Φ ≤ (q : ℕ)) : bk Φ h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bk, Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The points fit the bank. -/
theorem hPts (Φ : Phases BS PF MO HO) : Φ.pts.r ≤ zone Φ := by unfold zone; omega
/-- The leaf fits the bank. -/
theorem hLeaf (Φ : Phases BS PF MO HO) : Φ.leaf.r ≤ zone Φ := by unfold zone; omega
/-- The frame fits the bank. -/
theorem hFrame (Φ : Phases BS PF MO HO) : Φ.frame.r ≤ zone Φ := by unfold zone; omega
/-- The relabeled node fits the bank. -/
theorem hNode (Φ : Phases BS PF MO HO) : Φ.node.r ≤ zone Φ := by unfold zone; omega
/-- The first call fits the bank. -/
theorem hFirst (Φ : Phases BS PF MO HO) : Φ.first.r ≤ zone Φ := by unfold zone; omega
/-- The second call fits the bank. -/
theorem hSecond (Φ : Phases BS PF MO HO) : Φ.second.r ≤ zone Φ := by unfold zone; omega
/-- The merge fits the bank. -/
theorem hMerge (Φ : Phases BS PF MO HO) : Φ.merge.r ≤ zone Φ := by unfold zone; omega
/-- The zero coset fits the bank. -/
theorem hZero (Φ : Phases BS PF MO HO) : 8 ≤ zone Φ := by unfold zone; omega

end Banks

/-! ### The roles of the phases -/

section Roles

/-- The register roles of the points are distinct. -/
theorem PtsCode.roles_ne (C : PtsCode) :
    C.pt ≠ C.beta ∧ C.pt ≠ C.half ∧ C.pt ≠ C.frontier ∧ C.pt ≠ C.res ∧ C.pt ≠ C.cnt ∧
    C.pt ≠ C.cnt' ∧ C.beta ≠ C.half ∧ C.beta ≠ C.frontier ∧ C.beta ≠ C.res ∧ C.beta ≠ C.cnt ∧
    C.beta ≠ C.cnt' ∧ C.half ≠ C.frontier ∧ C.half ≠ C.res ∧ C.half ≠ C.cnt ∧ C.half ≠ C.cnt' ∧
    C.frontier ≠ C.res ∧ C.frontier ≠ C.cnt ∧ C.frontier ≠ C.cnt' ∧ C.res ≠ C.cnt ∧
    C.res ≠ C.cnt' ∧ C.cnt ≠ C.cnt' := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The register roles of the leaf are distinct. -/
theorem LeafCode.roles_ne (C : LeafCode PF MO HO) :
    C.pg ≠ C.pg' ∧ C.pg ≠ C.pt ∧ C.pg ≠ C.pp ∧ C.pg ≠ C.beta ∧ C.pg ≠ C.half ∧
    C.pg ≠ C.frontier ∧ C.pg ≠ C.res ∧ C.pg' ≠ C.pt ∧ C.pg' ≠ C.pp ∧ C.pg' ≠ C.beta ∧
    C.pg' ≠ C.half ∧ C.pg' ≠ C.frontier ∧ C.pg' ≠ C.res ∧ C.pt ≠ C.pp ∧ C.pt ≠ C.beta ∧
    C.pt ≠ C.half ∧ C.pt ≠ C.frontier ∧ C.pt ≠ C.res ∧ C.pp ≠ C.beta ∧ C.pp ≠ C.half ∧
    C.pp ≠ C.frontier ∧ C.pp ≠ C.res ∧ C.beta ≠ C.half ∧ C.beta ≠ C.frontier ∧
    C.beta ≠ C.res ∧ C.half ≠ C.frontier ∧ C.half ≠ C.res ∧ C.frontier ≠ C.res := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The register roles of the frame are distinct. -/
theorem FrameCode.roles_ne (C : FrameCode BS HO) :
    C.pg ≠ C.pt ∧ C.pg ≠ C.pp ∧ C.pg ≠ C.beta ∧ C.pg ≠ C.half ∧ C.pg ≠ C.frontier ∧
    C.pg ≠ C.res ∧ C.pt ≠ C.pp ∧ C.pt ≠ C.beta ∧ C.pt ≠ C.half ∧ C.pt ≠ C.frontier ∧
    C.pt ≠ C.res ∧ C.pp ≠ C.beta ∧ C.pp ≠ C.half ∧ C.pp ≠ C.frontier ∧ C.pp ≠ C.res ∧
    C.beta ≠ C.half ∧ C.beta ≠ C.frontier ∧ C.beta ≠ C.res ∧ C.half ≠ C.frontier ∧
    C.half ≠ C.res ∧ C.frontier ≠ C.res := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The register roles of the relabeled node are distinct. -/
theorem NodeCode.roles_ne (C : NodeCode HO) :
    C.pg ≠ C.pfr ∧ C.pg ≠ C.pk ∧ C.pg ≠ C.beta ∧ C.pg ≠ C.half ∧ C.pg ≠ C.frontier ∧
    C.pg ≠ C.res ∧ C.pg ≠ C.res' ∧ C.pfr ≠ C.pk ∧ C.pfr ≠ C.beta ∧ C.pfr ≠ C.half ∧
    C.pfr ≠ C.frontier ∧ C.pfr ≠ C.res ∧ C.pfr ≠ C.res' ∧ C.pk ≠ C.beta ∧ C.pk ≠ C.half ∧
    C.pk ≠ C.frontier ∧ C.pk ≠ C.res ∧ C.pk ≠ C.res' ∧ C.beta ≠ C.half ∧ C.beta ≠ C.frontier ∧
    C.beta ≠ C.res ∧ C.beta ≠ C.res' ∧ C.half ≠ C.frontier ∧ C.half ≠ C.res ∧ C.half ≠ C.res' ∧
    C.frontier ≠ C.res ∧ C.frontier ≠ C.res' ∧ C.res ≠ C.res' := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The register roles of the first call are distinct. -/
theorem FirstCode.roles_ne (C : FirstCode HO) :
    C.pg ≠ C.pfr ∧ C.pg ≠ C.pt ∧ C.pg ≠ C.pd ∧ C.pg ≠ C.pi ∧ C.pg ≠ C.pj ∧ C.pg ≠ C.beta ∧
    C.pg ≠ C.half ∧ C.pg ≠ C.frontier ∧ C.pg ≠ C.res ∧ C.pfr ≠ C.pt ∧ C.pfr ≠ C.pd ∧
    C.pfr ≠ C.pi ∧ C.pfr ≠ C.pj ∧ C.pfr ≠ C.beta ∧ C.pfr ≠ C.half ∧ C.pfr ≠ C.frontier ∧
    C.pfr ≠ C.res ∧ C.pt ≠ C.pd ∧ C.pt ≠ C.pi ∧ C.pt ≠ C.pj ∧ C.pt ≠ C.beta ∧ C.pt ≠ C.half ∧
    C.pt ≠ C.frontier ∧ C.pt ≠ C.res ∧ C.pd ≠ C.pi ∧ C.pd ≠ C.pj ∧ C.pd ≠ C.beta ∧
    C.pd ≠ C.half ∧ C.pd ≠ C.frontier ∧ C.pd ≠ C.res ∧ C.pi ≠ C.pj ∧ C.pi ≠ C.beta ∧
    C.pi ≠ C.half ∧ C.pi ≠ C.frontier ∧ C.pi ≠ C.res ∧ C.pj ≠ C.beta ∧ C.pj ≠ C.half ∧
    C.pj ≠ C.frontier ∧ C.pj ≠ C.res ∧ C.beta ≠ C.half ∧ C.beta ≠ C.frontier ∧
    C.beta ≠ C.res ∧ C.half ≠ C.frontier ∧ C.half ≠ C.res ∧ C.frontier ≠ C.res := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The register roles of the second call are distinct. -/
theorem SecondCode.roles_ne (C : SecondCode HO) :
    C.pg ≠ C.pfr ∧ C.pg ≠ C.pt ∧ C.pg ≠ C.pd ∧ C.pg ≠ C.ptb ∧ C.pg ≠ C.pn ∧ C.pg ≠ C.beta ∧
    C.pg ≠ C.half ∧ C.pg ≠ C.frontier ∧ C.pg ≠ C.res ∧ C.pfr ≠ C.pt ∧ C.pfr ≠ C.pd ∧
    C.pfr ≠ C.ptb ∧ C.pfr ≠ C.pn ∧ C.pfr ≠ C.beta ∧ C.pfr ≠ C.half ∧ C.pfr ≠ C.frontier ∧
    C.pfr ≠ C.res ∧ C.pt ≠ C.pd ∧ C.pt ≠ C.ptb ∧ C.pt ≠ C.pn ∧ C.pt ≠ C.beta ∧ C.pt ≠ C.half ∧
    C.pt ≠ C.frontier ∧ C.pt ≠ C.res ∧ C.pd ≠ C.ptb ∧ C.pd ≠ C.pn ∧ C.pd ≠ C.beta ∧
    C.pd ≠ C.half ∧ C.pd ≠ C.frontier ∧ C.pd ≠ C.res ∧ C.ptb ≠ C.pn ∧ C.ptb ≠ C.beta ∧
    C.ptb ≠ C.half ∧ C.ptb ≠ C.frontier ∧ C.ptb ≠ C.res ∧ C.pn ≠ C.beta ∧ C.pn ≠ C.half ∧
    C.pn ≠ C.frontier ∧ C.pn ≠ C.res ∧ C.beta ≠ C.half ∧ C.beta ≠ C.frontier ∧
    C.beta ≠ C.res ∧ C.half ≠ C.frontier ∧ C.half ≠ C.res ∧ C.frontier ≠ C.res := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The target dimension `pn'` of the second call is distinct from its other register roles. -/
theorem SecondCode.roles_ne_pn' (C : SecondCode HO) :
    C.pg ≠ C.pn' ∧ C.pfr ≠ C.pn' ∧ C.pt ≠ C.pn' ∧ C.pd ≠ C.pn' ∧ C.ptb ≠ C.pn' ∧
    C.pn ≠ C.pn' ∧ C.pn' ≠ C.beta ∧ C.pn' ≠ C.half ∧ C.pn' ≠ C.frontier ∧ C.pn' ≠ C.res := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- The register roles of the merge are distinct. -/
theorem MergeCode.roles_ne (C : MergeCode MO) :
    C.ps ≠ C.pc ∧ C.ps ≠ C.pn ∧ C.ps ≠ C.beta ∧ C.ps ≠ C.half ∧ C.ps ≠ C.frontier ∧
    C.ps ≠ C.res ∧ C.pc ≠ C.pn ∧ C.pc ≠ C.beta ∧ C.pc ≠ C.half ∧ C.pc ≠ C.frontier ∧
    C.pc ≠ C.res ∧ C.pn ≠ C.beta ∧ C.pn ≠ C.half ∧ C.pn ≠ C.frontier ∧ C.pn ≠ C.res ∧
    C.beta ≠ C.half ∧ C.beta ≠ C.frontier ∧ C.beta ≠ C.res ∧ C.half ≠ C.frontier ∧
    C.half ≠ C.res ∧ C.frontier ≠ C.res := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

end Roles

/-! ### The called phases -/

section Called

variable (Φ : Phases BS PF MO HO)

/-- **The points of the instance at `pti`** (`PtsCode`): the points in `ao`, the counts in `d1`,
`d2`. -/
def pts1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hPts Φ) Φ.pts.pt) pti)) <|
  .seq (.op (.copy (bk Φ (hPts Φ) Φ.pts.beta) beta)) <|
  .seq (.op (.copy (bk Φ (hPts Φ) Φ.pts.half) half)) <|
  .seq (.op (.copy (bk Φ (hPts Φ) Φ.pts.frontier) frontier)) <|
  .seq (Φ.pts.code.rename (bk Φ (hPts Φ))) <|
  .seq (.op (.copy ao (bk Φ (hPts Φ) Φ.pts.res))) <|
  .seq (.op (.copy d1 (bk Φ (hPts Φ) Φ.pts.cnt))) <|
  .seq (.op (.copy d2 (bk Φ (hPts Φ) Φ.pts.cnt'))) <|
  .op (.copy frontier (bk Φ (hPts Φ) Φ.pts.frontier))

/-- **The points on the word RAM**: `pts1` leaves `T.pts` (`VecListAt`) at `ao` and the counts
`|T.pts.dedup|`, `|T.pts'.dedup|` in `d1`, `d2`, within `Φ.pts.time w T + 20` instructions and
cells. -/
theorem pts1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ} {T : AsmTab n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pti) T f)
    (hfit : Fits w (f + Φ.pts.time w T + 20)) :
    ∃ y, ExecWithin w (pts1 Φ) x y (Φ.pts.time w T + 20) ∧
      VecListAt w y.mem (y.regs ao) T.pts.get (y.regs frontier) ∧
      y.regs d1 = T.pts.dedup.length ∧ y.regs d2 = T.pts'.dedup.length ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Φ.pts.time w T + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ d1 → j ≠ d2 → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := Φ.pts.roles_ne
  have o₁ : ∀ i, bk Φ (hPts Φ) i ≠ pti := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hPts Φ) i ≠ beta := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hPts Φ) i ≠ half := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hPts Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hPts Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hPts Φ) i ≠ d1 := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hPts Φ) i ≠ d2 := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hPts Φ)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pti = p := ⟨_, rfl⟩
  rw [hP1] at hT
  unfold pts1
  wram_exec [hP1, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hPts Φ) Φ.pts.pt) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk Φ (hPts Φ) Φ.pts.beta) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hPts Φ) Φ.pts.half) = w / 2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk Φ (hPts Φ) Φ.pts.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hPts Φ) Φ.pts.pt hq
    have m₂ := bk_ne Φ (hPts Φ) Φ.pts.beta hq
    have m₃ := bk_ne Φ (hPts Φ) Φ.pts.half hq
    have m₄ := bk_ne Φ (hPts Φ) Φ.pts.frontier hq
    subst hx₁; wram_simp
  wram_call ((Φ.pts.exec (x₁.comap (bk Φ (hPts Φ))) (T := T) hw a₂ a₃ a₄
    (by show Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bk Φ (hPts Φ) Φ.pts.pt)) T f
        rw [a₁, em₁]; exact hT)
    (hfit.of_le (by omega))).rename (bk_injective Φ (hPts Φ)))
    with y₁ ⟨⟨hO₁, hc₁, hc₂⟩, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk Φ (hPts Φ) Φ.pts.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk Φ (hPts Φ) Φ.pts.frontier) = F := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ c, y₁.regs (bk Φ (hPts Φ) Φ.pts.cnt) = c := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ c, y₁.regs (bk Φ (hPts Φ) Φ.pts.cnt') = c := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hc₁' : C₁ = T.pts.dedup.length := by rw [← hC₁]; exact hc₁
  have hc₂' : C₂ = T.pts'.dedup.length := by rw [← hC₂]; exact hc₂
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hPts Φ) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r, hC₁, hC₂]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; exact hc₁', by wram_simp; exact hc₂',
    by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ e₄ => by wram_simp; exact hfr₁ j hj⟩


/-- **The leaf** of the instance at `pti` with its points at `ppts` (`LeafCode`), result in `ao`. -/
def leaf1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hLeaf Φ) Φ.leaf.pg) pg1)) <|
  .seq (.op (.copy (bk Φ (hLeaf Φ) Φ.leaf.pg') pg2)) <|
  .seq (.op (.copy (bk Φ (hLeaf Φ) Φ.leaf.pt) pti)) <|
  .seq (.op (.copy (bk Φ (hLeaf Φ) Φ.leaf.pp) ppts)) <|
  .seq (.op (.copy (bk Φ (hLeaf Φ) Φ.leaf.beta) beta)) <|
  .seq (.op (.copy (bk Φ (hLeaf Φ) Φ.leaf.half) half)) <|
  .seq (.op (.copy (bk Φ (hLeaf Φ) Φ.leaf.frontier) frontier)) <|
  .seq (Φ.leaf.code.rename (bk Φ (hLeaf Φ))) <|
  .seq (.op (.copy ao (bk Φ (hLeaf Φ) Φ.leaf.res))) <|
  .op (.copy frontier (bk Φ (hLeaf Φ) Φ.leaf.frontier))

/-- **The leaf on the word RAM**: `leaf1` leaves `asmTabLeaf PF MO HO G G' T` (`OptCosetAt`) at
`ao`, within `Φ.leaf.time w G G' T + 20` instructions and cells. -/
theorem leaf1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'}
    (hG : G.PosDef) (hG' : G'.PosDef) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pti) T f)
    (hP : VecListAt w x.mem (x.regs ppts) T.pts.get f)
    (hfit : Fits w (f + Φ.leaf.time w G G' T + 20)) :
    ∃ y, ExecWithin w (leaf1 Φ) x y (Φ.leaf.time w G G' T + 20) ∧
      OptCosetAt w y.mem (y.regs ao) (asmTabLeaf PF MO HO G G' T) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Φ.leaf.time w G G' T + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, n₂₄, n₂₅, n₂₆, n₂₇, n₂₈⟩ := Φ.leaf.roles_ne
  have o₁ : ∀ i, bk Φ (hLeaf Φ) i ≠ pg1 := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hLeaf Φ) i ≠ pg2 := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hLeaf Φ) i ≠ pti := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hLeaf Φ) i ≠ ppts := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hLeaf Φ) i ≠ beta := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hLeaf Φ) i ≠ half := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hLeaf Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₈ : ∀ i, bk Φ (hLeaf Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hLeaf Φ)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pti = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs ppts = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpg'
  rw [hP3] at hT
  rw [hP4] at hP
  unfold leaf1
  wram_exec [hP1, hP2, hP3, hP4, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pg') = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pt) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pp) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hLeaf Φ) Φ.leaf.pg hq
    have m₂ := bk_ne Φ (hLeaf Φ) Φ.leaf.pg' hq
    have m₃ := bk_ne Φ (hLeaf Φ) Φ.leaf.pt hq
    have m₄ := bk_ne Φ (hLeaf Φ) Φ.leaf.pp hq
    have m₅ := bk_ne Φ (hLeaf Φ) Φ.leaf.beta hq
    have m₆ := bk_ne Φ (hLeaf Φ) Φ.leaf.half hq
    have m₇ := bk_ne Φ (hLeaf Φ) Φ.leaf.frontier hq
    subst hx₁; wram_simp
  wram_call ((Φ.leaf.exec (x₁.comap (bk Φ (hLeaf Φ))) (G := G) (G' := G') (T := T)
    hw a₅ a₆ a₇ hG hG'
    (by show MatAt w x₁.mem (x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pg')) G' f; rw [a₂, em₁]; exact hpg')
    (by show Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pt)) T f
        rw [a₃, em₁]; exact hT)
    (by show VecListAt w x₁.mem (x₁.regs (bk Φ (hLeaf Φ) Φ.leaf.pp)) T.pts.get f
        rw [a₄, em₁]; exact hP)
    (hfit.of_le (by omega))).rename (bk_injective Φ (hLeaf Φ)))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk Φ (hLeaf Φ) Φ.leaf.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk Φ (hLeaf Φ) Φ.leaf.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hLeaf Φ) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The frame** of the instance at `pti` with its points at `ppts` (`FrameCode`), result in
`ao`. -/
def frame1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hFrame Φ) Φ.frame.pg) pg1)) <|
  .seq (.op (.copy (bk Φ (hFrame Φ) Φ.frame.pt) pti)) <|
  .seq (.op (.copy (bk Φ (hFrame Φ) Φ.frame.pp) ppts)) <|
  .seq (.op (.copy (bk Φ (hFrame Φ) Φ.frame.beta) beta)) <|
  .seq (.op (.copy (bk Φ (hFrame Φ) Φ.frame.half) half)) <|
  .seq (.op (.copy (bk Φ (hFrame Φ) Φ.frame.frontier) frontier)) <|
  .seq (Φ.frame.code.rename (bk Φ (hFrame Φ))) <|
  .seq (.op (.copy ao (bk Φ (hFrame Φ) Φ.frame.res))) <|
  .op (.copy frontier (bk Φ (hFrame Φ) Φ.frame.frontier))

/-- **The frame on the word RAM**: `frame1` leaves `asmCoFrameOf BS HO G T` (`FrameAt HO`) at `ao`,
within `Φ.frame.time w G T + 20` instructions and cells. -/
theorem frame1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {T : AsmTab n n'} (hG : G.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hT : Step4CoW.AsmTabAt w x.mem (x.regs pti) T f)
    (hP : VecListAt w x.mem (x.regs ppts) T.pts.get f)
    (hfit : Fits w (f + Φ.frame.time w G T + 20)) :
    ∃ y, ExecWithin w (frame1 Φ) x y (Φ.frame.time w G T + 20) ∧
      FrameAt HO w y.mem (y.regs ao) (asmCoFrameOf BS HO G T) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Φ.frame.time w G T + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := Φ.frame.roles_ne
  have o₁ : ∀ i, bk Φ (hFrame Φ) i ≠ pg1 := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hFrame Φ) i ≠ pti := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hFrame Φ) i ≠ ppts := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hFrame Φ) i ≠ beta := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hFrame Φ) i ≠ half := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hFrame Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hFrame Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hFrame Φ)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pti = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs ppts = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP3] at hT
  rw [hP4] at hP
  unfold frame1
  wram_exec [hP1, hP3, hP4, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hFrame Φ) Φ.frame.pg) = P1 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hFrame Φ) Φ.frame.pt) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk Φ (hFrame Φ) Φ.frame.pp) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk Φ (hFrame Φ) Φ.frame.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk Φ (hFrame Φ) Φ.frame.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk Φ (hFrame Φ) Φ.frame.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hFrame Φ) Φ.frame.pg hq
    have m₃ := bk_ne Φ (hFrame Φ) Φ.frame.pt hq
    have m₄ := bk_ne Φ (hFrame Φ) Φ.frame.pp hq
    have m₅ := bk_ne Φ (hFrame Φ) Φ.frame.beta hq
    have m₆ := bk_ne Φ (hFrame Φ) Φ.frame.half hq
    have m₇ := bk_ne Φ (hFrame Φ) Φ.frame.frontier hq
    subst hx₁; wram_simp
  wram_call ((Φ.frame.exec (x₁.comap (bk Φ (hFrame Φ))) (G := G) (T := T) hw a₅ a₆ a₇ hG
    (by show MatAt w x₁.mem (x₁.regs (bk Φ (hFrame Φ) Φ.frame.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bk Φ (hFrame Φ) Φ.frame.pt)) T f
        rw [a₃, em₁]; exact hT)
    (by show VecListAt w x₁.mem (x₁.regs (bk Φ (hFrame Φ) Φ.frame.pp)) T.pts.get f
        rw [a₄, em₁]; exact hP)
    (hfit.of_le (by omega))).rename (bk_injective Φ (hFrame Φ)))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk Φ (hFrame Φ) Φ.frame.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk Φ (hFrame Φ) Φ.frame.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hFrame Φ) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The relabeled node** for the transversal element at the index `kk` of the frame at `pfr`
(`NodeCode`): the node in `ao`, its pair data in `ao2`. -/
def node1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hNode Φ) Φ.node.pg) pg1)) <|
  .seq (.op (.copy (bk Φ (hNode Φ) Φ.node.pfr) pfr)) <|
  .seq (.op (.copy (bk Φ (hNode Φ) Φ.node.pk) kk)) <|
  .seq (.op (.copy (bk Φ (hNode Φ) Φ.node.beta) beta)) <|
  .seq (.op (.copy (bk Φ (hNode Φ) Φ.node.half) half)) <|
  .seq (.op (.copy (bk Φ (hNode Φ) Φ.node.frontier) frontier)) <|
  .seq (Φ.node.code.rename (bk Φ (hNode Φ))) <|
  .seq (.op (.copy ao (bk Φ (hNode Φ) Φ.node.res))) <|
  .seq (.op (.copy ao2 (bk Φ (hNode Φ) Φ.node.res'))) <|
  .op (.copy frontier (bk Φ (hNode Φ) Φ.node.frontier))

/-- **The relabeled node on the word RAM**: `node1` leaves `fr.node.relabel t` (`AsmTabAt`) at `ao`
and its pair data (`PairDataAt`) at `ao2`, within `Φ.node.time w G fr t + 20` instructions and
cells. -/
theorem node1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f k : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'} {t : GL (Fin fr.node.w) ℤ}
    {ts : List (GL (Fin fr.node.w) ℤ)} (hG : G.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hfr : FrameAt HO w x.mem (x.regs pfr) fr f)
    (hk : x.regs kk = k) (hts : fr.R.drop k = t :: ts)
    (hfit : Fits w (f + Φ.node.time w G fr t + 20)) :
    ∃ y, ExecWithin w (node1 Φ) x y (Φ.node.time w G fr t + 20) ∧
      Step4CoW.AsmTabAt w y.mem (y.regs ao) (fr.node.relabel t) (y.regs frontier) ∧
      PairDataAt G w y.mem (y.regs ao2) fr (fr.node.relabel t) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Φ.node.time w G fr t + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ ao2 → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, n₂₄, n₂₅, n₂₆, n₂₇, n₂₈⟩ := Φ.node.roles_ne
  have o₁ : ∀ i, bk Φ (hNode Φ) i ≠ pg1 := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hNode Φ) i ≠ pfr := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hNode Φ) i ≠ kk := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hNode Φ) i ≠ beta := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hNode Φ) i ≠ half := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hNode Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hNode Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have o₈ : ∀ i, bk Φ (hNode Φ) i ≠ ao2 := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hNode Φ)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hfr
  unfold node1
  wram_exec [hP1, hP2, hk, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hNode Φ) Φ.node.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk Φ (hNode Φ) Φ.node.pfr) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hNode Φ) Φ.node.pk) = k := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk Φ (hNode Φ) Φ.node.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk Φ (hNode Φ) Φ.node.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk Φ (hNode Φ) Φ.node.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hNode Φ) Φ.node.pg hq
    have m₂ := bk_ne Φ (hNode Φ) Φ.node.pfr hq
    have m₃ := bk_ne Φ (hNode Φ) Φ.node.pk hq
    have m₅ := bk_ne Φ (hNode Φ) Φ.node.beta hq
    have m₆ := bk_ne Φ (hNode Φ) Φ.node.half hq
    have m₇ := bk_ne Φ (hNode Φ) Φ.node.frontier hq
    subst hx₁; wram_simp
  wram_call ((Φ.node.exec (x₁.comap (bk Φ (hNode Φ))) (G := G) (fr := fr) (t := t) (ts := ts)
    hw a₅ a₆ a₇ hG
    (by show MatAt w x₁.mem (x₁.regs (bk Φ (hNode Φ) Φ.node.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show FrameAt HO w x₁.mem (x₁.regs (bk Φ (hNode Φ) Φ.node.pfr)) fr f
        rw [a₂, em₁]; exact hfr)
    a₃ hts (hfit.of_le (by omega))).rename (bk_injective Φ (hNode Φ)))
    with y₁ ⟨⟨hO₁, hD₁⟩, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk Φ (hNode Φ) Φ.node.res) = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, y₁.regs (bk Φ (hNode Φ) Φ.node.res') = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk Φ (hNode Φ) Φ.node.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hPD, hF₁r] at hD₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hNode Φ) j hq).trans (g₁ q hq)
  wram_exec [hPO, hPD, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; exact hD₁, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ => by wram_simp; exact hfr₁ j hj⟩

/-- **The first call** at the indices `ii`, `jj` of the relabeled node at `pT` with its pair data at
`ppd` (`FirstCode`), result in `ao`. -/
def first1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.pg) pg1)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.pfr) pfr)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.pt) pT)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.pd) ppd)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.pi) ii)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.pj) jj)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.beta) beta)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.half) half)) <|
  .seq (.op (.copy (bk Φ (hFirst Φ) Φ.first.frontier) frontier)) <|
  .seq (Φ.first.code.rename (bk Φ (hFirst Φ))) <|
  .seq (.op (.copy ao (bk Φ (hFirst Φ) Φ.first.res))) <|
  .op (.copy frontier (bk Φ (hFirst Φ) Φ.first.frontier))

/-- **The first call on the word RAM**: `first1` leaves `asmCoFirstReq G fr T' q` (`AsmTabAt`) at
`ao` for `q = (π₁Y[i], π₁Z[j])`, within `Φ.first.time w G fr T' q + 20` instructions and cells. -/
theorem first1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f i j : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'} {T' : AsmTab n n'}
    {q : Vec n × Vec n} (hG : G.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hfr : FrameAt HO w x.mem (x.regs pfr) fr f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pT) T' f)
    (hpd : PairDataAt G w x.mem (x.regs ppd) fr T' f) (hi : x.regs ii = i) (hj : x.regs jj = j)
    (hiY : i < (labsY G fr T').length) (hjZ : j < (labsZ G fr T').length)
    (hq : q = ((labsY G fr T')[i], (labsZ G fr T')[j]))
    (hfit : Fits w (f + Φ.first.time w G fr T' q + 20)) :
    ∃ y, ExecWithin w (first1 Φ) x y (Φ.first.time w G fr T' q + 20) ∧
      Step4CoW.AsmTabAt w y.mem (y.regs ao) (asmCoFirstReq G fr T' q) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Φ.first.time w G fr T' q + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  have hR := Φ.first.roles_ne
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, n₂₄, n₂₅, n₂₆, n₂₇, n₂₈, n₂₉, n₃₀, n₃₁, n₃₂, n₃₃, n₃₄, n₃₅, n₃₆, n₃₇, n₃₈,
    n₃₉, n₄₀, n₄₁, n₄₂, n₄₃, n₄₄, n₄₅⟩ := hR
  have o₁ : ∀ i, bk Φ (hFirst Φ) i ≠ pg1 := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hFirst Φ) i ≠ pfr := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hFirst Φ) i ≠ pT := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hFirst Φ) i ≠ ppd := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hFirst Φ) i ≠ ii := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hFirst Φ) i ≠ jj := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hFirst Φ) i ≠ beta := fun i => bk_ne Φ _ i (by simp)
  have o₈ : ∀ i, bk Φ (hFirst Φ) i ≠ half := fun i => bk_ne Φ _ i (by simp)
  have o₉ : ∀ i, bk Φ (hFirst Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₁₀ : ∀ i, bk Φ (hFirst Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hFirst Φ)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs ppd = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hfr
  rw [hP3] at hT
  rw [hP4] at hpd
  unfold first1
  wram_exec [hP1, hP2, hP3, hP4, hi, hj, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hFirst Φ) Φ.first.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk Φ (hFirst Φ) Φ.first.pfr) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hFirst Φ) Φ.first.pt) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk Φ (hFirst Φ) Φ.first.pd) = P4 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bk Φ (hFirst Φ) Φ.first.pi) = i := by subst hx₁; wram_simp
  have a₉ : x₁.regs (bk Φ (hFirst Φ) Φ.first.pj) = j := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk Φ (hFirst Φ) Φ.first.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk Φ (hFirst Φ) Φ.first.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk Φ (hFirst Φ) Φ.first.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hFirst Φ) Φ.first.pg hq
    have m₂ := bk_ne Φ (hFirst Φ) Φ.first.pfr hq
    have m₃ := bk_ne Φ (hFirst Φ) Φ.first.pt hq
    have m₄ := bk_ne Φ (hFirst Φ) Φ.first.pd hq
    have m₈ := bk_ne Φ (hFirst Φ) Φ.first.pi hq
    have m₉ := bk_ne Φ (hFirst Φ) Φ.first.pj hq
    have m₅ := bk_ne Φ (hFirst Φ) Φ.first.beta hq
    have m₆ := bk_ne Φ (hFirst Φ) Φ.first.half hq
    have m₇ := bk_ne Φ (hFirst Φ) Φ.first.frontier hq
    subst hx₁; wram_simp
  wram_call ((Φ.first.exec (x₁.comap (bk Φ (hFirst Φ))) (G := G) (fr := fr) (T' := T') (q := q)
    hw a₅ a₆ a₇ hG
    (by show MatAt w x₁.mem (x₁.regs (bk Φ (hFirst Φ) Φ.first.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show FrameAt HO w x₁.mem (x₁.regs (bk Φ (hFirst Φ) Φ.first.pfr)) fr f
        rw [a₂, em₁]; exact hfr)
    (by show Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bk Φ (hFirst Φ) Φ.first.pt)) T' f
        rw [a₃, em₁]; exact hT)
    (by show PairDataAt G w x₁.mem (x₁.regs (bk Φ (hFirst Φ) Φ.first.pd)) fr T' f
        rw [a₄, em₁]; exact hpd)
    a₈ a₉ hiY hjZ hq (hfit.of_le (by omega))).rename (bk_injective Φ (hFirst Φ)))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk Φ (hFirst Φ) Φ.first.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk Φ (hFirst Φ) Φ.first.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hFirst Φ) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The second call** of the relabeled node at `pT` with its pair data at `ppd` on the rows at
`ptb` (`ntb` of them) and the target dimension in `nn2` (`SecondCode`), result in `ao`. -/
def second1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.pg) pg1)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.pfr) pfr)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.pt) pT)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.pd) ppd)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.ptb) ptb)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.pn) ntb)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.pn') nn2)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.beta) beta)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.half) half)) <|
  .seq (.op (.copy (bk Φ (hSecond Φ) Φ.second.frontier) frontier)) <|
  .seq (Φ.second.code.rename (bk Φ (hSecond Φ))) <|
  .seq (.op (.copy ao (bk Φ (hSecond Φ) Φ.second.res))) <|
  .op (.copy frontier (bk Φ (hSecond Φ) Φ.second.frontier))

/-- **The second call on the word RAM**: `second1` leaves `asmCoSecondReq G fr T' tbl.reverse`
(`AsmTabAt`) at `ao`, within `Φ.second.time w G fr T' tbl.reverse + 20` instructions and cells. -/
theorem second1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {fr : AsmCoFrame n n'} {T' : AsmTab n n'}
    {tbl : AsmCoTable n n'} (hG : G.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hfr : FrameAt HO w x.mem (x.regs pfr) fr f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pT) T' f)
    (hpd : PairDataAt G w x.mem (x.regs ppd) fr T' f) (htb : TblAt w x.mem (x.regs ptb) tbl f)
    (hn : x.regs ntb = tbl.length) (hnn : x.regs nn2 = n')
    (hfit : Fits w (f + Φ.second.time w G fr T' tbl.reverse + 20)) :
    ∃ y, ExecWithin w (second1 Φ) x y (Φ.second.time w G fr T' tbl.reverse + 20) ∧
      Step4CoW.AsmTabAt w y.mem (y.regs ao) (asmCoSecondReq G fr T' tbl.reverse)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Φ.second.time w G fr T' tbl.reverse + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  have hR := Φ.second.roles_ne
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, n₂₄, n₂₅, n₂₆, n₂₇, n₂₈, n₂₉, n₃₀, n₃₁, n₃₂, n₃₃, n₃₄, n₃₅, n₃₆, n₃₇, n₃₈,
    n₃₉, n₄₀, n₄₁, n₄₂, n₄₃, n₄₄, n₄₅⟩ := hR
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, -⟩ := Φ.second.roles_ne_pn'
  have o₁ : ∀ i, bk Φ (hSecond Φ) i ≠ pg1 := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hSecond Φ) i ≠ pfr := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hSecond Φ) i ≠ pT := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hSecond Φ) i ≠ ppd := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hSecond Φ) i ≠ ptb := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hSecond Φ) i ≠ ntb := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hSecond Φ) i ≠ beta := fun i => bk_ne Φ _ i (by simp)
  have o₈ : ∀ i, bk Φ (hSecond Φ) i ≠ half := fun i => bk_ne Φ _ i (by simp)
  have o₉ : ∀ i, bk Φ (hSecond Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₁₀ : ∀ i, bk Φ (hSecond Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have o₁₁ : ∀ i, bk Φ (hSecond Φ) i ≠ nn2 := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hSecond Φ)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pT = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs ppd = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs ptb = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hfr
  rw [hP3] at hT
  rw [hP4] at hpd
  rw [hP5] at htb
  unfold second1
  wram_exec [hP1, hP2, hP3, hP4, hP5, hn, hnn, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hSecond Φ) Φ.second.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk Φ (hSecond Φ) Φ.second.pfr) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hSecond Φ) Φ.second.pt) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bk Φ (hSecond Φ) Φ.second.pd) = P4 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bk Φ (hSecond Φ) Φ.second.ptb) = P5 := by subst hx₁; wram_simp
  have a₉ : x₁.regs (bk Φ (hSecond Φ) Φ.second.pn) = tbl.length := by subst hx₁; wram_simp
  have a₁₀ : x₁.regs (bk Φ (hSecond Φ) Φ.second.pn') = n' := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk Φ (hSecond Φ) Φ.second.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk Φ (hSecond Φ) Φ.second.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk Φ (hSecond Φ) Φ.second.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hSecond Φ) Φ.second.pg hq
    have m₂ := bk_ne Φ (hSecond Φ) Φ.second.pfr hq
    have m₃ := bk_ne Φ (hSecond Φ) Φ.second.pt hq
    have m₄ := bk_ne Φ (hSecond Φ) Φ.second.pd hq
    have m₈ := bk_ne Φ (hSecond Φ) Φ.second.ptb hq
    have m₉ := bk_ne Φ (hSecond Φ) Φ.second.pn hq
    have m₁₀ := bk_ne Φ (hSecond Φ) Φ.second.pn' hq
    have m₅ := bk_ne Φ (hSecond Φ) Φ.second.beta hq
    have m₆ := bk_ne Φ (hSecond Φ) Φ.second.half hq
    have m₇ := bk_ne Φ (hSecond Φ) Φ.second.frontier hq
    subst hx₁; wram_simp
  wram_call ((Φ.second.exec (x₁.comap (bk Φ (hSecond Φ))) (G := G) (fr := fr) (T' := T')
    (tbl := tbl) hw a₅ a₆ a₇ hG
    (by show MatAt w x₁.mem (x₁.regs (bk Φ (hSecond Φ) Φ.second.pg)) G f
        rw [a₁, em₁]; exact hpg)
    (by show FrameAt HO w x₁.mem (x₁.regs (bk Φ (hSecond Φ) Φ.second.pfr)) fr f
        rw [a₂, em₁]; exact hfr)
    (by show Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bk Φ (hSecond Φ) Φ.second.pt)) T' f
        rw [a₃, em₁]; exact hT)
    (by show PairDataAt G w x₁.mem (x₁.regs (bk Φ (hSecond Φ) Φ.second.pd)) fr T' f
        rw [a₄, em₁]; exact hpd)
    (by show TblAt w x₁.mem (x₁.regs (bk Φ (hSecond Φ) Φ.second.ptb)) tbl f
        rw [a₈, em₁]; exact htb)
    a₉ a₁₀ (hfit.of_le (by omega))).rename (bk_injective Φ (hSecond Φ)))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk Φ (hSecond Φ) Φ.second.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk Φ (hSecond Φ) Φ.second.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hSecond Φ) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The merge** of the answers at `pcn` (`ncn` of them) after the rebase to the basis at `pS`
(`MergeCode`), result in `ao`. -/
def merge1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hMerge Φ) Φ.merge.ps) pS)) <|
  .seq (.op (.copy (bk Φ (hMerge Φ) Φ.merge.pc) pcn)) <|
  .seq (.op (.copy (bk Φ (hMerge Φ) Φ.merge.pn) ncn)) <|
  .seq (.op (.copy (bk Φ (hMerge Φ) Φ.merge.beta) beta)) <|
  .seq (.op (.copy (bk Φ (hMerge Φ) Φ.merge.half) half)) <|
  .seq (.op (.copy (bk Φ (hMerge Φ) Φ.merge.frontier) frontier)) <|
  .seq (Φ.merge.code.rename (bk Φ (hMerge Φ))) <|
  .seq (.op (.copy ao (bk Φ (hMerge Φ) Φ.merge.res))) <|
  .op (.copy frontier (bk Φ (hMerge Φ) Φ.merge.frontier))

/-- **The merge on the word RAM**: `merge1` leaves
`CosetF.merge MO ((cands.reverse.filterMap id).filterMap (·.rebaseList S))` (`OptCosetAt`) at `ao`,
within `Φ.merge.time w S cands.reverse + 20` instructions and cells. -/
theorem merge1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (zone Φ + 48)) {f : ℕ}
    {S : List (Vec n)} {cands : List (Option (CosetF n n'))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hS : VecListAt w x.mem (x.regs pS) S.get f) (hc : CandsAt w x.mem (x.regs pcn) cands f)
    (hn : x.regs ncn = cands.length) (hfit : Fits w (f + Φ.merge.time w S cands.reverse + 20)) :
    ∃ y, ExecWithin w (merge1 Φ) x y (Φ.merge.time w S cands.reverse + 20) ∧
      OptCosetAt w y.mem (y.regs ao)
        (CosetF.merge MO ((cands.reverse.filterMap id).filterMap fun D => D.rebaseList S))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + Φ.merge.time w S cands.reverse + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := Φ.merge.roles_ne
  have o₁ : ∀ i, bk Φ (hMerge Φ) i ≠ pS := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hMerge Φ) i ≠ pcn := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hMerge Φ) i ≠ ncn := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hMerge Φ) i ≠ beta := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hMerge Φ) i ≠ half := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hMerge Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hMerge Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hMerge Φ)
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pS = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pcn = p := ⟨_, rfl⟩
  rw [hP1] at hS
  rw [hP2] at hc
  unfold merge1
  wram_exec [hP1, hP2, hn, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hMerge Φ) Φ.merge.ps) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk Φ (hMerge Φ) Φ.merge.pc) = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hMerge Φ) Φ.merge.pn) = cands.length := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bk Φ (hMerge Φ) Φ.merge.beta) = radix w := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bk Φ (hMerge Φ) Φ.merge.half) = w / 2 := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bk Φ (hMerge Φ) Φ.merge.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hMerge Φ) Φ.merge.ps hq
    have m₂ := bk_ne Φ (hMerge Φ) Φ.merge.pc hq
    have m₃ := bk_ne Φ (hMerge Φ) Φ.merge.pn hq
    have m₅ := bk_ne Φ (hMerge Φ) Φ.merge.beta hq
    have m₆ := bk_ne Φ (hMerge Φ) Φ.merge.half hq
    have m₇ := bk_ne Φ (hMerge Φ) Φ.merge.frontier hq
    subst hx₁; wram_simp
  wram_call ((Φ.merge.exec (x₁.comap (bk Φ (hMerge Φ))) (S := S) (cands := cands) hw a₅ a₆ a₇
    (by show VecListAt w x₁.mem (x₁.regs (bk Φ (hMerge Φ) Φ.merge.ps)) S.get f
        rw [a₁, em₁]; exact hS)
    (by show CandsAt w x₁.mem (x₁.regs (bk Φ (hMerge Φ) Φ.merge.pc)) cands f
        rw [a₂, em₁]; exact hc)
    a₃ (hfit.of_le (by omega))).rename (bk_injective Φ (hMerge Φ)))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bk Φ (hMerge Φ) Φ.merge.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bk Φ (hMerge Φ) Φ.merge.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hMerge Φ) j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The zero coset** `zeroCosetF n n'` (`ZeroCosetW`, with `n`, `n'` in `nn1`, `nn2`), then the
record `[1, →C]` of `some C` at the frontier; its address in `ao`. -/
def zero1 : Code .standard (zone Φ + 48) :=
  .seq (.op (.copy (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.nn) nn1)) <|
  .seq (.op (.copy (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.nn2) nn2)) <|
  .seq (.op (.copy (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.frontier) frontier)) <|
  .seq (BaseCosetsW.ZeroCosetW.program.rename (bk Φ (hZero Φ))) <|
  .seq (.op (.copy ta (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.res))) <|
  .seq (.op (.copy ao (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.frontier))) <|
  ram[ *ao ← cOne; tb ← ao + cOne; *tb ← ta; frontier ← tb + cOne ]

/-- **The zero coset on the word RAM**: `zero1` leaves `some (zeroCosetF n n')` (`OptCosetAt`) at
`ao`, within `50` instructions and `11` cells. -/
theorem zero1_exec {w : ℕ} (x : Data (zone Φ + 48)) {f : ℕ} (hf : x.regs frontier = f)
    (hn : x.regs nn1 = n) (hn' : x.regs nn2 = n') (h1 : x.regs cOne = 1)
    (hfit : Fits w (f + 11)) :
    ∃ y, ExecWithin w (zero1 Φ) x y 50 ∧
      OptCosetAt w y.mem (y.regs ao) (some (zeroCosetF n n')) (y.regs frontier) ∧
      y.regs frontier = f + 11 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone Φ + 48), zone Φ ≤ (j : ℕ) → j ≠ ao → j ≠ ta → j ≠ tb → j ≠ frontier →
        y.regs j = x.regs j := by
  have o₁ : ∀ i, bk Φ (hZero Φ) i ≠ nn1 := fun i => bk_ne Φ _ i (by simp)
  have o₂ : ∀ i, bk Φ (hZero Φ) i ≠ nn2 := fun i => bk_ne Φ _ i (by simp)
  have o₃ : ∀ i, bk Φ (hZero Φ) i ≠ frontier := fun i => bk_ne Φ _ i (by simp)
  have o₄ : ∀ i, bk Φ (hZero Φ) i ≠ ta := fun i => bk_ne Φ _ i (by simp)
  have o₅ : ∀ i, bk Φ (hZero Φ) i ≠ ao := fun i => bk_ne Φ _ i (by simp)
  have o₆ : ∀ i, bk Φ (hZero Φ) i ≠ tb := fun i => bk_ne Φ _ i (by simp)
  have o₇ : ∀ i, bk Φ (hZero Φ) i ≠ cOne := fun i => bk_ne Φ _ i (by simp)
  have hinj := bk_injective Φ (hZero Φ)
  have hal : BaseCosetsW.ZeroCosetW.alloc = 9 := rfl
  have ht : BaseCosetsW.ZeroCosetW.time = 30 := rfl
  unfold zero1
  wram_exec [hf, hn, hn']
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.nn) = n := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.nn2) = n' := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bk Φ (hZero Φ) BaseCosetsW.ZeroCosetW.frontier) = f := by
    subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bk_ne Φ (hZero Φ) BaseCosetsW.ZeroCosetW.nn hq
    have m₂ := bk_ne Φ (hZero Φ) BaseCosetsW.ZeroCosetW.nn2 hq
    have m₃ := bk_ne Φ (hZero Φ) BaseCosetsW.ZeroCosetW.frontier hq
    subst hx₁; wram_simp
  wram_call (BaseCosetsW.ZeroCosetW.exec_rename (bk Φ (hZero Φ)) hinj x₁ a₁ a₂ a₃
    (hfit.of_le (by rw [hal]; omega)))
    with y₁ ⟨hr₁, hC₁, hF₁, hmem₁, -, -, hout₁⟩
  rw [hal] at hF₁
  have hfr₁ : ∀ q : Fin (zone Φ + 48), zone Φ ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bk_ne Φ (hZero Φ) j hq).trans (g₁ q hq)
  have c₁ : y₁.regs cOne = 1 := by rw [hfr₁ cOne (by simp)]; exact h1
  have f₁ : Fits w (f + 9 + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (f + 9 + 1 + 1) := hfit.of_le (by omega)
  rw [hF₁] at hC₁
  wram_exec [hr₁, hF₁, c₁]
  refine ⟨?_, by wram_simp, fun a ha => ?_, fun j hj e₁ e₂ e₃ e₄ => ?_⟩
  · wram_simp
    refine ⟨by omega, by asm_cell_tac, ?_⟩
    simp (disch := omega) only [Function.update_apply, ite_eq_right, ite_true]
    exact (hC₁.mono_mem fun c hc => by
      simp (disch := omega) only [Function.update_of_ne]).mono (by omega)
  · wram_simp
    rw [hmem₁ a ha, em₁]
  · wram_simp
    exact hfr₁ j hj

end Called

end AsmCoW

end SingleExponentialLIP.WordRAM
