import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFrame2
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFrame3

/-!
# Lemma 18 on the word RAM: the frame of a split node (`FrameCode`)

Continuation of `AsmPhaseFrame3.lean`: the phase `AsmCoW.FrameCode` of the transitions of the
assembly coroutine (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors*, §5.2, with Lemma 16's split); no numbered statement of the paper is proved
here.

**`FrameW CH BSC`** (`FrameW.exec`) writes the frame `asmCoFrameOf BS HO G T` (`AsmCoW.FrameAt`,
`HO = hermiteOf O`): Lemma 16 and the child bases (`FrameSplitW`), the restricted generators
`gens₁`, `gens₂` (`MapW` with `restrictCode`), the inverses of the transversal (`MapW` with
`glInvCode`), the integral basis `spanBasis HO T.pts` (`SpanBasisW`), and the eight-cell record,
written last (no reserved cell is left unwritten across a call of a cited code).
**`frameCodeOf CH BSC : AsmCoW.FrameCode BS (hermiteOf O)`**, with `frameCodeOf_code` (`rfl`): its
program is `FrameW.program CH BSC`, which depends only on the code data of `CH` and `BSC`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

namespace FrameW

variable {O : SquareHNFOracle} {BS : BalancedSplit}

/-- The bank of the called programs: the registers `0, …, zone CH BSC - 1`. -/
def zone (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) : ℕ := CH.r + BSC.r + 300

/-! #### Registers (at `zone + i`) -/

/-- Input: `G` (preserved). -/
abbrev pg {z : ℕ} : Fin (z + 40) := ⟨z, by omega⟩
/-- Input: the instance `T` (preserved). -/
abbrev pt {z : ℕ} : Fin (z + 40) := ⟨z + 1, by omega⟩
/-- Input: the points of `T` (preserved). -/
abbrev pp {z : ℕ} : Fin (z + 40) := ⟨z + 2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 40) := ⟨z + 3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 40) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 40) := ⟨z + 5, by omega⟩
/-- Output: the frame. -/
abbrev res {z : ℕ} : Fin (z + 40) := ⟨z + 6, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (z + 40) := ⟨z + 7, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (z + 40) := ⟨z + 8, by omega⟩
/-- Scratch. -/
abbrev t {z : ℕ} : Fin (z + 40) := ⟨z + 9, by omega⟩
/-- Lemma 16's output. -/
abbrev rso {z : ℕ} : Fin (z + 40) := ⟨z + 10, by omega⟩
/-- The basis `B₁`. -/
abbrev rB1 {z : ℕ} : Fin (z + 40) := ⟨z + 11, by omega⟩
/-- The basis `B₂`. -/
abbrev rB2 {z : ℕ} : Fin (z + 40) := ⟨z + 12, by omega⟩
/-- The generators of Lemma 16's subgroup. -/
abbrev pH {z : ℕ} : Fin (z + 40) := ⟨z + 13, by omega⟩
/-- The transversal. -/
abbrev pR {z : ℕ} : Fin (z + 40) := ⟨z + 14, by omega⟩
/-- The environment `[→basis, →B₁]`. -/
abbrev e1 {z : ℕ} : Fin (z + 40) := ⟨z + 15, by omega⟩
/-- The environment `[→basis, →B₂]`. -/
abbrev e2 {z : ℕ} : Fin (z + 40) := ⟨z + 16, by omega⟩
/-- The generators `gens₁`. -/
abbrev g1 {z : ℕ} : Fin (z + 40) := ⟨z + 17, by omega⟩
/-- The generators `gens₂`. -/
abbrev g2 {z : ℕ} : Fin (z + 40) := ⟨z + 18, by omega⟩
/-- The inverses of the transversal. -/
abbrev ri {z : ℕ} : Fin (z + 40) := ⟨z + 19, by omega⟩
/-- The integral basis of the points. -/
abbrev sx {z : ℕ} : Fin (z + 40) := ⟨z + 20, by omega⟩
/-- The label basis. -/
abbrev pbas {z : ℕ} : Fin (z + 40) := ⟨z + 21, by omega⟩

/-! #### Banks -/

/-- The bank of `FrameSplitW`. -/
def bFS (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Fin (FrameSplitW.zone CH BSC + 32) → Fin (zone CH BSC + 40) :=
  Fin.castLE (by unfold zone FrameSplitW.zone; omega)

/-- The bank of `MapW` with `restrictCode`. -/
def bRG (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Fin (RestrictElem.data.r + 34) → Fin (zone CH BSC + 40) :=
  Fin.castLE (by unfold zone; show 190 + 34 ≤ _; omega)

/-- The bank of `MapW` with `glInvCode`. -/
def bGI (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Fin (GLInvElem.data.r + 34) → Fin (zone CH BSC + 40) :=
  Fin.castLE (by unfold zone; show 175 + 34 ≤ _; omega)

/-- The bank of `SpanBasisW`. -/
def bSP (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Fin (CH.r + 170) → Fin (zone CH BSC + 40) :=
  Fin.castLE (by unfold zone; omega)

theorem bFS_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bFS CH BSC).Injective := Fin.castLE_injective _
theorem bRG_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bRG CH BSC).Injective := Fin.castLE_injective _
theorem bGI_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bGI CH BSC).Injective := Fin.castLE_injective _
theorem bSP_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bSP CH BSC).Injective := Fin.castLE_injective _

theorem bFS_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS)
    (i : Fin (FrameSplitW.zone CH BSC + 32)) {q : Fin (zone CH BSC + 40)}
    (hq : zone CH BSC ≤ q.val) : bFS CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bFS, Fin.val_castLE] at h₁
  have := i.2
  unfold zone at hq
  unfold FrameSplitW.zone at this
  omega
theorem bRG_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS)
    (i : Fin (RestrictElem.data.r + 34)) {q : Fin (zone CH BSC + 40)}
    (hq : zone CH BSC ≤ q.val) : bRG CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bRG, Fin.val_castLE] at h₁
  have := i.2
  have h190 : RestrictElem.data.r = 190 := rfl
  unfold zone at hq
  omega
theorem bGI_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS)
    (i : Fin (GLInvElem.data.r + 34)) {q : Fin (zone CH BSC + 40)}
    (hq : zone CH BSC ≤ q.val) : bGI CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bGI, Fin.val_castLE] at h₁
  have := i.2
  have h175 : GLInvElem.data.r = 175 := rfl
  unfold zone at hq
  omega
theorem bSP_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) (i : Fin (CH.r + 170))
    {q : Fin (zone CH BSC + 40)} (hq : zone CH BSC ≤ q.val) : bSP CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bSP, Fin.val_castLE] at h₁
  have := i.2
  unfold zone at hq
  omega

/-- The input registers of `SpanBasisW` are distinct. -/
theorem sp_ne (CH : SquareHNFCode O) :
    SpanBasisW.pv CH ≠ SpanBasisW.beta CH ∧ SpanBasisW.pv CH ≠ SpanBasisW.half CH ∧
    SpanBasisW.pv CH ≠ SpanBasisW.frontier CH ∧ SpanBasisW.beta CH ≠ SpanBasisW.half CH ∧
    SpanBasisW.beta CH ≠ SpanBasisW.frontier CH ∧ SpanBasisW.half CH ≠ SpanBasisW.frontier CH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SpanBasisW.pv, SpanBasisW.beta, SpanBasisW.half, SpanBasisW.frontier, Fin.ext_iff]

/-! #### The program -/

/-- **The frame of a split node**: Lemma 16 and the child bases (`FrameSplitW`), the
environments `[→basis, →B₁]`, `[→basis, →B₂]`, the restricted generators (`MapW` with
`restrictCode`), the inverses of the transversal (`MapW` with `glInvCode`), `spanBasis` of the
points (`SpanBasisW`), and the record `[→T, →R, →R⁻¹, →B₁, →B₂, →gens₁, →gens₂, →S]`. -/
def program (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Code .standard (zone CH BSC + 40) :=
  .seq (.op (.copy (bFS CH BSC FrameSplitW.pg) pg)) <|
  .seq (.op (.copy (bFS CH BSC FrameSplitW.pt) pt)) <|
  .seq (.op (.copy (bFS CH BSC FrameSplitW.beta) beta)) <|
  .seq (.op (.copy (bFS CH BSC FrameSplitW.half) half)) <|
  .seq (.op (.copy (bFS CH BSC FrameSplitW.frontier) frontier)) <|
  .seq ((FrameSplitW.program CH BSC).rename (bFS CH BSC)) <|
  .seq (.op (.copy rso (bFS CH BSC FrameSplitW.rso))) <|
  .seq (.op (.copy rB1 (bFS CH BSC FrameSplitW.rB1))) <|
  .seq (.op (.copy rB2 (bFS CH BSC FrameSplitW.rB2))) <|
  .seq (.op (.copy frontier (bFS CH BSC FrameSplitW.frontier))) <|
  .seq (ram[ one ← #1; two ← #2; t ← pt + one; pbas ← *t; pH ← *rso; t ← rso + one; pR ← *t;
    e1 ← frontier; *e1 ← pbas; t ← e1 + one; *t ← rB1; e2 ← t + one; *e2 ← pbas;
    t ← e2 + one; *t ← rB2; frontier ← t + one ]) <|
  .seq (.op (.copy (bRG CH BSC MapW.pa) pH)) <|
  .seq (.op (.copy (bRG CH BSC MapW.pe) e1)) <|
  .seq (.op (.copy (bRG CH BSC MapW.beta) beta)) <|
  .seq (.op (.copy (bRG CH BSC MapW.half) half)) <|
  .seq (.op (.copy (bRG CH BSC MapW.frontier) frontier)) <|
  .seq ((MapW.program RestrictElem.data 1 1).rename (bRG CH BSC)) <|
  .seq (.op (.copy g1 (bRG CH BSC MapW.res))) <|
  .seq (.op (.copy frontier (bRG CH BSC MapW.frontier))) <|
  .seq (.op (.copy (bRG CH BSC MapW.pa) pH)) <|
  .seq (.op (.copy (bRG CH BSC MapW.pe) e2)) <|
  .seq (.op (.copy (bRG CH BSC MapW.beta) beta)) <|
  .seq (.op (.copy (bRG CH BSC MapW.half) half)) <|
  .seq (.op (.copy (bRG CH BSC MapW.frontier) frontier)) <|
  .seq ((MapW.program RestrictElem.data 1 1).rename (bRG CH BSC)) <|
  .seq (.op (.copy g2 (bRG CH BSC MapW.res))) <|
  .seq (.op (.copy frontier (bRG CH BSC MapW.frontier))) <|
  .seq (.op (.copy (bGI CH BSC MapW.pa) pR)) <|
  .seq (.op (.copy (bGI CH BSC MapW.pe) pR)) <|
  .seq (.op (.copy (bGI CH BSC MapW.beta) beta)) <|
  .seq (.op (.copy (bGI CH BSC MapW.half) half)) <|
  .seq (.op (.copy (bGI CH BSC MapW.frontier) frontier)) <|
  .seq ((MapW.program GLInvElem.data 1 1).rename (bGI CH BSC)) <|
  .seq (.op (.copy ri (bGI CH BSC MapW.res))) <|
  .seq (.op (.copy frontier (bGI CH BSC MapW.frontier))) <|
  .seq (.op (.copy (bSP CH BSC (SpanBasisW.pv CH)) pp)) <|
  .seq (.op (.copy (bSP CH BSC (SpanBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (bSP CH BSC (SpanBasisW.half CH)) half)) <|
  .seq (.op (.copy (bSP CH BSC (SpanBasisW.frontier CH)) frontier)) <|
  .seq ((SpanBasisW.program CH).rename (bSP CH BSC)) <|
  .seq (.op (.copy sx (bSP CH BSC (SpanBasisW.res CH)))) <|
  .seq (.op (.copy frontier (bSP CH BSC (SpanBasisW.frontier CH)))) <|
  ram[ res ← frontier; *res ← pt; t ← res + one; *t ← pR; t ← t + one; *t ← ri; t ← t + one;
    *t ← rB1; t ← t + one; *t ← rB2; t ← t + one; *t ← g1; t ← t + one; *t ← g2; t ← t + one;
    *t ← sx; frontier ← t + one ]

variable {n n' : ℕ}

/-- **The instruction bound** of the frame (also a bound on the cells). -/
def time (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) (w : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (T : AsmTab n n') : ℕ :=
  FrameSplitW.time CH BSC w G T +
    MapW.time (restrictCode n T.w (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).length) w
      (T.basis, (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).get) (T.splitOut BS G).1 +
    MapW.time (restrictCode n T.w (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).length) w
      (T.basis, (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).get) (T.splitOut BS G).1 +
    MapW.time (glInvCode T.w) w () (T.splitOut BS G).2.1 +
    SpanBasisW.time CH T.pts + SpanBasisW.alloc CH T.pts + 300

/-- The inverses of a list of matrices are a `filterMap`. -/
theorem filterMap_inv_eq {d : ℕ} (R : List (GL (Fin d) ℤ)) :
    R.filterMap (fun t => some t⁻¹) = R.map (·⁻¹) := by
  rw [show (fun t : GL (Fin d) ℤ => some t⁻¹) = some ∘ (·⁻¹) from rfl, List.filterMap_eq_map]

/-- **A frame record** written at `P`, from its components below `P`. -/
theorem frameAt_of {r : ℕ} {HO : HermiteOracle} {w : ℕ} {y : Data r} {rr rf : Fin r}
    {m₀ : ℕ → ℕ} {P F : ℕ} {fr : AsmCoFrame n n'} {pT pR pRi pB1 pB2 pG1 pG2 pS : ℕ}
    (hres : y.regs rr = P) (hfr : y.regs rf = F) (hF : P + 8 ≤ F)
    (hm : ∀ a < P, y.mem a = m₀ a) (c₀ : y.mem P = pT) (c₁ : y.mem (P + 1) = pR)
    (c₂ : y.mem (P + 1 + 1) = pRi) (c₃ : y.mem (P + 1 + 1 + 1) = pB1)
    (c₄ : y.mem (P + 1 + 1 + 1 + 1) = pB2) (c₅ : y.mem (P + 1 + 1 + 1 + 1 + 1) = pG1)
    (c₆ : y.mem (P + 1 + 1 + 1 + 1 + 1 + 1) = pG2)
    (c₇ : y.mem (P + 1 + 1 + 1 + 1 + 1 + 1 + 1) = pS)
    (hT : Step4CoW.AsmTabAt w m₀ pT fr.node P) (hR : GLListAt w m₀ pR fr.R P)
    (hRi : GLListAt w m₀ pRi (fr.R.map (·⁻¹)) P) (hB1 : VecListAt w m₀ pB1 fr.B₁.get P)
    (hB2 : VecListAt w m₀ pB2 fr.B₂.get P) (hG1 : GLListAt w m₀ pG1 fr.gens₁ P)
    (hG2 : GLListAt w m₀ pG2 fr.gens₂ P)
    (hS : VecListAt w m₀ pS (spanBasis HO fr.node.pts).get P) :
    AsmCoW.FrameAt HO w y.mem (y.regs rr) fr (y.regs rf) := by
  rw [hres, hfr]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c₀]; exact (hT.mono_mem hm).mono (by omega)
  · rw [c₁]; exact (hR.mono_mem hm).mono (by omega)
  · rw [show P + 2 = P + 1 + 1 by omega, c₂]; exact (hRi.mono_mem hm).mono (by omega)
  · rw [show P + 3 = P + 1 + 1 + 1 by omega, c₃]
    exact Proj.vecListAt_mono (hB1.mono_mem hm) (by omega)
  · rw [show P + 4 = P + 1 + 1 + 1 + 1 by omega, c₄]
    exact Proj.vecListAt_mono (hB2.mono_mem hm) (by omega)
  · rw [show P + 5 = P + 1 + 1 + 1 + 1 + 1 by omega, c₅]; exact (hG1.mono_mem hm).mono (by omega)
  · rw [show P + 6 = P + 1 + 1 + 1 + 1 + 1 + 1 by omega, c₆]
    exact (hG2.mono_mem hm).mono (by omega)
  · rw [show P + 7 = P + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega, c₇]
    exact Proj.vecListAt_mono (hS.mono_mem hm) (by omega)

set_option maxHeartbeats 16000000 in
/-- **The frame of a split node on the word RAM.** For `w ≥ 2`, `G` at `pg` (`MatAt`), a
first-order instance `T` at `pt` (`AsmTabAt`) and its points at `pp` (`VecListAt`), below the
frontier `f`, with `f + time CH BSC w G T` fitting a word, the program leaves at `res` the frame
`asmCoFrameOf BS HO G T` (`AsmCoW.FrameAt HO`, `HO = hermiteOf O`), within `time CH BSC w G T`
instructions; in the shape `CitedRun` (`beta`, `half` preserved). -/
theorem exec (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone CH BSC + 40)) {G : Matrix (Fin n) (Fin n) ℚ} {T : AsmTab n n'} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T f)
    (hP : VecListAt w x.mem (x.regs pp) T.pts.get f) (hfit : Fits w (f + time CH BSC w G T)) :
    CitedRun w (program CH BSC) x frontier [beta, half] f (time CH BSC w G T) fun y =>
      AsmCoW.FrameAt (LatticeCoW.hermiteOf O) w y.mem (y.regs res)
        (asmCoFrameOf BS (LatticeCoW.hermiteOf O) G T) (y.regs frontier) := by
  have iFS := bFS_injective CH BSC
  have iRG := bRG_injective CH BSC
  have iGI := bGI_injective CH BSC
  have iSP := bSP_injective CH BSC
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ := sp_ne CH
  have zr : ∀ c : ℕ, zone CH BSC ≤ zone CH BSC + c := fun c => Nat.le_add_right _ c
  have oF₁ : ∀ i, bFS CH BSC i ≠ pt := fun i => bFS_ne CH BSC i (zr 1)
  have oF₂ : ∀ i, bFS CH BSC i ≠ beta := fun i => bFS_ne CH BSC i (zr 3)
  have oF₃ : ∀ i, bFS CH BSC i ≠ half := fun i => bFS_ne CH BSC i (zr 4)
  have oF₄ : ∀ i, bFS CH BSC i ≠ frontier := fun i => bFS_ne CH BSC i (zr 5)
  have oF₅ : ∀ i, bFS CH BSC i ≠ rso := fun i => bFS_ne CH BSC i (zr 10)
  have oF₆ : ∀ i, bFS CH BSC i ≠ rB1 := fun i => bFS_ne CH BSC i (zr 11)
  have oF₇ : ∀ i, bFS CH BSC i ≠ rB2 := fun i => bFS_ne CH BSC i (zr 12)
  have oR₁ : ∀ i, bRG CH BSC i ≠ e1 := fun i => bRG_ne CH BSC i (zr 15)
  have oR₂ : ∀ i, bRG CH BSC i ≠ e2 := fun i => bRG_ne CH BSC i (zr 16)
  have oR₃ : ∀ i, bRG CH BSC i ≠ beta := fun i => bRG_ne CH BSC i (zr 3)
  have oR₄ : ∀ i, bRG CH BSC i ≠ half := fun i => bRG_ne CH BSC i (zr 4)
  have oR₅ : ∀ i, bRG CH BSC i ≠ frontier := fun i => bRG_ne CH BSC i (zr 5)
  have oR₆ : ∀ i, bRG CH BSC i ≠ g1 := fun i => bRG_ne CH BSC i (zr 17)
  have oR₇ : ∀ i, bRG CH BSC i ≠ g2 := fun i => bRG_ne CH BSC i (zr 18)
  have oR₈ : ∀ i, bRG CH BSC i ≠ pH := fun i => bRG_ne CH BSC i (zr 13)
  have oR₉ : ∀ i, bRG CH BSC i ≠ pR := fun i => bRG_ne CH BSC i (zr 14)
  have oR₁₀ : ∀ i, bRG CH BSC i ≠ pt := fun i => bRG_ne CH BSC i (zr 1)
  have oR₁₁ : ∀ i, bRG CH BSC i ≠ pp := fun i => bRG_ne CH BSC i (zr 2)
  have oR₁₂ : ∀ i, bRG CH BSC i ≠ rB1 := fun i => bRG_ne CH BSC i (zr 11)
  have oR₁₃ : ∀ i, bRG CH BSC i ≠ rB2 := fun i => bRG_ne CH BSC i (zr 12)
  have oR₁₄ : ∀ i, bRG CH BSC i ≠ one := fun i => bRG_ne CH BSC i (zr 7)
  have oI₁ : ∀ i, bGI CH BSC i ≠ pR := fun i => bGI_ne CH BSC i (zr 14)
  have oI₂ : ∀ i, bGI CH BSC i ≠ beta := fun i => bGI_ne CH BSC i (zr 3)
  have oI₃ : ∀ i, bGI CH BSC i ≠ half := fun i => bGI_ne CH BSC i (zr 4)
  have oI₄ : ∀ i, bGI CH BSC i ≠ frontier := fun i => bGI_ne CH BSC i (zr 5)
  have oI₅ : ∀ i, bGI CH BSC i ≠ g2 := fun i => bGI_ne CH BSC i (zr 18)
  have oI₆ : ∀ i, bGI CH BSC i ≠ ri := fun i => bGI_ne CH BSC i (zr 19)
  have oP₁ : ∀ i, bSP CH BSC i ≠ beta := fun i => bSP_ne CH BSC i (zr 3)
  have oP₂ : ∀ i, bSP CH BSC i ≠ half := fun i => bSP_ne CH BSC i (zr 4)
  have oP₃ : ∀ i, bSP CH BSC i ≠ frontier := fun i => bSP_ne CH BSC i (zr 5)
  have oP₄ : ∀ i, bSP CH BSC i ≠ ri := fun i => bSP_ne CH BSC i (zr 19)
  have oP₅ : ∀ i, bSP CH BSC i ≠ sx := fun i => bSP_ne CH BSC i (zr 20)
  have dR : (MapW.pa : Fin (RestrictElem.data.r + 34)) ≠ MapW.pe ∧
      (MapW.pa : Fin (RestrictElem.data.r + 34)) ≠ MapW.beta ∧
      (MapW.pa : Fin (RestrictElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.pa : Fin (RestrictElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.pe : Fin (RestrictElem.data.r + 34)) ≠ MapW.beta ∧
      (MapW.pe : Fin (RestrictElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.pe : Fin (RestrictElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.beta : Fin (RestrictElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.beta : Fin (RestrictElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.half : Fin (RestrictElem.data.r + 34)) ≠ MapW.frontier := by decide
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀⟩ := dR
  have dI : (MapW.pa : Fin (GLInvElem.data.r + 34)) ≠ MapW.pe ∧
      (MapW.pa : Fin (GLInvElem.data.r + 34)) ≠ MapW.beta ∧
      (MapW.pa : Fin (GLInvElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.pa : Fin (GLInvElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.pe : Fin (GLInvElem.data.r + 34)) ≠ MapW.beta ∧
      (MapW.pe : Fin (GLInvElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.pe : Fin (GLInvElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.beta : Fin (GLInvElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.beta : Fin (GLInvElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.half : Fin (GLInvElem.data.r + 34)) ≠ MapW.frontier := by decide
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀⟩ := dI
  have htm : time CH BSC w G T = FrameSplitW.time CH BSC w G T +
      MapW.time (restrictCode n T.w (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).length) w
        (T.basis, (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).get) (T.splitOut BS G).1 +
      MapW.time (restrictCode n T.w (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).length) w
        (T.basis, (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).get) (T.splitOut BS G).1 +
      MapW.time (glInvCode T.w) w () (T.splitOut BS G).2.1 +
      SpanBasisW.time CH T.pts + SpanBasisW.alloc CH T.pts + 300 := rfl
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, x.regs pp = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPT] at hT
  rw [hPP] at hP
  have hT' := hT
  obtain ⟨hT0, -, hTb, -, -, -, -, -, -, -, -⟩ := hT'
  obtain ⟨PB, hPB⟩ : ∃ p, x.mem (PT + 1) = p := ⟨_, rfl⟩
  rw [hPB] at hTb
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  -- Lemma 16 and the child bases
  unfold CitedRun program
  wram_exec [hPG, hPT, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bFS CH BSC FrameSplitW.pg) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bFS CH BSC FrameSplitW.pt) = PT := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bFS CH BSC FrameSplitW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bFS CH BSC FrameSplitW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bFS CH BSC FrameSplitW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bFS_ne CH BSC FrameSplitW.pg hq
    have m₂ := bFS_ne CH BSC FrameSplitW.pt hq
    have m₃ := bFS_ne CH BSC FrameSplitW.beta hq
    have m₄ := bFS_ne CH BSC FrameSplitW.half hq
    have m₅ := bFS_ne CH BSC FrameSplitW.frontier hq
    subst hx₁; wram_simp
  have hG₁ : MatAt w x₁.mem (x₁.regs (bFS CH BSC FrameSplitW.pg)) G f := by
    rw [a₁, em₁]; exact hG
  have hT₁ : Step4CoW.AsmTabAt w x₁.mem (x₁.regs (bFS CH BSC FrameSplitW.pt)) T f := by
    rw [a₂, em₁]; exact hT
  wram_call ((FrameSplitW.exec CH BSC hw (x₁.comap (bFS CH BSC)) (G := G) (T := T) (f := f)
    a₃ a₄ a₅ hG₁ hT₁ (hfit.of_le (by omega))).rename iFS)
    with y₁ ⟨⟨hO₁, hB1₁, hB2₁⟩, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bFS CH BSC FrameSplitW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨RSO, hRSO⟩ : ∃ p, y₁.regs (bFS CH BSC FrameSplitW.rso) = p := ⟨_, rfl⟩
  obtain ⟨RB1, hRB1⟩ : ∃ p, y₁.regs (bFS CH BSC FrameSplitW.rB1) = p := ⟨_, rfl⟩
  obtain ⟨RB2, hRB2⟩ : ∃ p, y₁.regs (bFS CH BSC FrameSplitW.rB2) = p := ⟨_, rfl⟩
  rw [hF₁, hRSO] at hO₁
  rw [hF₁, hRB1] at hB1₁
  rw [hF₁, hRB2] at hB2₁
  rw [hF₁] at hlo₁ hhi₁
  have k₁ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => bFS_ne CH BSC j hq
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  -- the environments
  have hO₁' := hO₁
  obtain ⟨hRSO2, hH₁, hR₁, -⟩ := hO₁'
  obtain ⟨PH, hPH⟩ : ∃ p, y₁.mem RSO = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₁.mem (RSO + 1) = p := ⟨_, rfl⟩
  rw [hPH] at hH₁
  rw [hPR] at hR₁
  have y₁pt : y₁.regs pt = PT := by rw [k₁ pt (zr 1), g₁ pt (zr 1), hPT]
  have y₁pp : y₁.regs pp = PP := by rw [k₁ pp (zr 2), g₁ pp (zr 2), hPP]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (zr 3), g₁ beta (zr 3), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (zr 4), g₁ half (zr 4), hhalf]
  have hyPB : y₁.mem (PT + 1) = PB := by rw [hm₁ _ (by omega), hPB]
  have fpt : Fits w (PT + 1) := hfit.of_le (by omega)
  have fr1 : Fits w (RSO + 1) := hfit.of_le (by omega)
  have fF1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  have fF3 : Fits w (F₁ + 1 + 1 + 1) := hfit.of_le (by omega)
  have fF4 : Fits w (F₁ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hRSO, hRB1, hRB2, hF₁, y₁pt, hyPB, hPH, hPR, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : ∀ a < F₁, x₂.mem a = y₁.mem a := fun a ha => by subst hx₂; wram_simp
  have hE₁ : (pairRep (famRep T.w n) (famRep (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).length
      n)).At w x₂.mem F₁ (T.basis, (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).get)
      (F₁ + 1 + 1 + 1 + 1) := by
    refine ⟨by omega, ?_, ?_⟩
    · have e : x₂.mem F₁ = PB := by subst hx₂; wram_simp
      show VecListAt w x₂.mem (x₂.mem F₁) T.basis _
      rw [e]
      exact Proj.vecListAt_mono (hTb.mono_mem fun a ha => by
        rw [em₂ a (by omega), hm₁ a ha]) (by omega)
    · have e : x₂.mem (F₁ + 1) = RB1 := by subst hx₂; wram_simp
      show VecListAt w x₂.mem (x₂.mem (F₁ + 1)) _ _
      rw [e]
      exact Proj.vecListAt_mono (hB1₁.mono_mem em₂) (by omega)
  have hE₂ : (pairRep (famRep T.w n) (famRep (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).length
      n)).At w x₂.mem (F₁ + 1 + 1) (T.basis, (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).get)
      (F₁ + 1 + 1 + 1 + 1) := by
    refine ⟨by omega, ?_, ?_⟩
    · have e : x₂.mem (F₁ + 1 + 1) = PB := by subst hx₂; wram_simp
      show VecListAt w x₂.mem (x₂.mem (F₁ + 1 + 1)) T.basis _
      rw [e]
      exact Proj.vecListAt_mono (hTb.mono_mem fun a ha => by
        rw [em₂ a (by omega), hm₁ a ha]) (by omega)
    · have e : x₂.mem (F₁ + 1 + 1 + 1) = RB2 := by subst hx₂; wram_simp
      show VecListAt w x₂.mem (x₂.mem (F₁ + 1 + 1 + 1)) _ _
      rw [e]
      exact Proj.vecListAt_mono (hB2₁.mono_mem em₂) (by omega)
  have hH₂ : ArrAt (glRep T.w) 1 w x₂.mem PH (T.splitOut BS G).1 (F₁ + 1 + 1 + 1 + 1) :=
    glListAt_iff.1 ((hH₁.mono_mem em₂).mono (by omega))
  have b₁ : x₂.regs (bRG CH BSC MapW.pa) = PH := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bRG CH BSC MapW.pe) = F₁ := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bRG CH BSC MapW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bRG CH BSC MapW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bRG CH BSC MapW.frontier) = F₁ + 1 + 1 + 1 + 1 := by subst hx₂; wram_simp
  have x₂pH : x₂.regs pH = PH := by subst hx₂; wram_simp
  have x₂pR : x₂.regs pR = PR := by subst hx₂; wram_simp
  have x₂e2 : x₂.regs e2 = F₁ + 1 + 1 := by subst hx₂; wram_simp
  have x₂pt : x₂.regs pt = PT := by subst hx₂; wram_simp [y₁pt]
  have x₂pp : x₂.regs pp = PP := by subst hx₂; wram_simp [y₁pp]
  have x₂beta : x₂.regs beta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by subst hx₂; wram_simp [y₁half]
  have x₂rB1 : x₂.regs rB1 = RB1 := by subst hx₂; wram_simp
  have x₂rB2 : x₂.regs rB2 = RB2 := by subst hx₂; wram_simp
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp
  -- `gens₁`
  wram_call ((MapW.exec (restrictCode n T.w (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).length)
    1 1 (by omega) le_rfl (by omega) hw (x₂.comap (bRG CH BSC))
    (e := (T.basis, (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).get))
    (l := (T.splitOut BS G).1) (f := F₁ + 1 + 1 + 1 + 1) b₃ b₄ b₅
    (by rw [show (x₂.comap (bRG CH BSC)).regs MapW.pe = F₁ from b₂]; exact hE₁)
    (by rw [show (x₂.comap (bRG CH BSC)).regs MapW.pa = PH from b₁]; exact hH₂)
    (hfit.of_le (by omega))).rename iRG)
    with y₂ ⟨⟨hA₂, -⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (bRG CH BSC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ p, y₂.regs (bRG CH BSC MapW.res) = p := ⟨_, rfl⟩
  rw [hF₂, hG1] at hA₂
  rw [hF₂] at hlo₂ hhi₂
  have k₂ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => bRG_ne CH BSC j hq
  have hm₂ : ∀ a < F₁ + 1 + 1 + 1 + 1, y₂.mem a = x₂.mem a := hmem₂
  -- `gens₂`
  have y₂pH : y₂.regs pH = PH := by rw [k₂ pH (zr 13), x₂pH]
  have y₂e2 : y₂.regs e2 = F₁ + 1 + 1 := by rw [k₂ e2 (zr 16), x₂e2]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (zr 3), x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (zr 4), x₂half]
  wram_exec [hG1, hF₂, y₂pH, y₂e2, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (bRG CH BSC MapW.pa) = PH := by subst hx₃; wram_simp
  have c₂ : x₃.regs (bRG CH BSC MapW.pe) = F₁ + 1 + 1 := by subst hx₃; wram_simp
  have c₃ : x₃.regs (bRG CH BSC MapW.beta) = radix w := by subst hx₃; wram_simp
  have c₄ : x₃.regs (bRG CH BSC MapW.half) = w / 2 := by subst hx₃; wram_simp
  have c₅ : x₃.regs (bRG CH BSC MapW.frontier) = F₂ := by subst hx₃; wram_simp
  have g₃ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → q ≠ g1 → q ≠ frontier →
      x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    have m₁ := bRG_ne CH BSC MapW.pa hq
    have m₂ := bRG_ne CH BSC MapW.pe hq
    have m₃ := bRG_ne CH BSC MapW.beta hq
    have m₄ := bRG_ne CH BSC MapW.half hq
    have m₅ := bRG_ne CH BSC MapW.frontier hq
    subst hx₃; wram_simp
  have hE₃ : (pairRep (famRep T.w n) (famRep (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).length
      n)).At w x₃.mem (F₁ + 1 + 1) (T.basis, (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).get) F₂ :=
    (pairRep (famRep T.w n) (famRep (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).length
      n)).mono ((pairRep (famRep T.w n) (famRep (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).length
      n)).mono_mem hE₂ fun a ha => by rw [em₃, hm₂ a ha]) (by omega)
  have hH₃ : ArrAt (glRep T.w) 1 w x₃.mem PH (T.splitOut BS G).1 F₂ :=
    (hH₂.mono_mem fun a ha => by rw [em₃, hm₂ a ha]).mono (by omega)
  wram_call ((MapW.exec (restrictCode n T.w (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).length)
    1 1 (by omega) le_rfl (by omega) hw (x₃.comap (bRG CH BSC))
    (e := (T.basis, (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).get))
    (l := (T.splitOut BS G).1) (f := F₂) c₃ c₄ c₅
    (by rw [show (x₃.comap (bRG CH BSC)).regs MapW.pe = F₁ + 1 + 1 from c₂]; exact hE₃)
    (by rw [show (x₃.comap (bRG CH BSC)).regs MapW.pa = PH from c₁]; exact hH₃)
    (hfit.of_le (by omega))).rename iRG)
    with y₃ ⟨⟨hA₃, -⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (bRG CH BSC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ p, y₃.regs (bRG CH BSC MapW.res) = p := ⟨_, rfl⟩
  rw [hF₃, hG2] at hA₃
  rw [hF₃] at hlo₃ hhi₃
  have k₃ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => bRG_ne CH BSC j hq
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  -- `R⁻¹`
  have kk₃ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → q ≠ g1 → q ≠ frontier →
      y₃.regs q = x₂.regs q := fun q hq h₁ h₂ => by rw [k₃ q hq, g₃ q hq h₁ h₂, k₂ q hq]
  have y₃pR : y₃.regs pR = PR := by rw [kk₃ pR (zr 14) (by simp) (by simp), x₂pR]
  have y₃beta : y₃.regs beta = radix w := by rw [kk₃ beta (zr 3) (by simp) (by simp), x₂beta]
  have y₃half : y₃.regs half = w / 2 := by rw [kk₃ half (zr 4) (by simp) (by simp), x₂half]
  wram_exec [hG2, hF₃, y₃pR, y₃beta, y₃half]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs (bGI CH BSC MapW.pa) = PR := by subst hx₄; wram_simp
  have d₂ : x₄.regs (bGI CH BSC MapW.pe) = PR := by subst hx₄; wram_simp
  have d₃ : x₄.regs (bGI CH BSC MapW.beta) = radix w := by subst hx₄; wram_simp
  have d₄ : x₄.regs (bGI CH BSC MapW.half) = w / 2 := by subst hx₄; wram_simp
  have d₅ : x₄.regs (bGI CH BSC MapW.frontier) = F₃ := by subst hx₄; wram_simp
  have g₄ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → q ≠ g2 → q ≠ frontier →
      x₄.regs q = y₃.regs q := by
    intro q hq h₁ h₂
    have m₁ := bGI_ne CH BSC MapW.pa hq
    have m₂ := bGI_ne CH BSC MapW.pe hq
    have m₃ := bGI_ne CH BSC MapW.beta hq
    have m₄ := bGI_ne CH BSC MapW.half hq
    have m₅ := bGI_ne CH BSC MapW.frontier hq
    subst hx₄; wram_simp
  have hR₄ : ArrAt (glRep T.w) 1 w x₄.mem PR (T.splitOut BS G).2.1 F₃ := by
    rw [em₄]
    exact glListAt_iff.1 ((hR₁.mono_mem fun a ha => by
      rw [hm₃ a (by omega), hm₂ a (by omega), em₂ a ha]).mono (by omega))
  wram_call ((MapW.exec (glInvCode T.w) 1 1 (by omega) le_rfl (by omega) hw
    (x₄.comap (bGI CH BSC)) (e := ()) (l := (T.splitOut BS G).2.1) (f := F₃) d₃ d₄ d₅ trivial
    (by rw [show (x₄.comap (bGI CH BSC)).regs MapW.pa = PR from d₁]; exact hR₄)
    (hfit.of_le (by omega))).rename iGI)
    with y₄ ⟨⟨hA₄, -⟩, hlo₄, hhi₄, hmem₄, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (bGI CH BSC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨RI, hRI⟩ : ∃ p, y₄.regs (bGI CH BSC MapW.res) = p := ⟨_, rfl⟩
  rw [hF₄, hRI] at hA₄
  rw [hF₄] at hlo₄ hhi₄
  have k₄ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => bGI_ne CH BSC j hq
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  -- `spanBasis` of the points
  have kk₄ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → q ≠ g1 → q ≠ g2 →
      q ≠ frontier → y₄.regs q = x₂.regs q := fun q hq h₁ h₂ h₃ => by
    rw [k₄ q hq, g₄ q hq h₂ h₃, kk₃ q hq h₁ h₃]
  have y₄pp : y₄.regs pp = PP := by rw [kk₄ pp (zr 2) (by simp) (by simp) (by simp), x₂pp]
  have y₄beta : y₄.regs beta = radix w := by
    rw [kk₄ beta (zr 3) (by simp) (by simp) (by simp), x₂beta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [kk₄ half (zr 4) (by simp) (by simp) (by simp), x₂half]
  wram_exec [hRI, hF₄, y₄pp, y₄beta, y₄half]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have e₁ : x₅.regs (bSP CH BSC (SpanBasisW.pv CH)) = PP := by subst hx₅; wram_simp
  have e₂ : x₅.regs (bSP CH BSC (SpanBasisW.beta CH)) = radix w := by subst hx₅; wram_simp
  have e₃ : x₅.regs (bSP CH BSC (SpanBasisW.half CH)) = w / 2 := by subst hx₅; wram_simp
  have e₄ : x₅.regs (bSP CH BSC (SpanBasisW.frontier CH)) = F₄ := by subst hx₅; wram_simp
  have g₅ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → q ≠ ri → q ≠ frontier →
      x₅.regs q = y₄.regs q := by
    intro q hq h₁ h₂
    have m₁ := bSP_ne CH BSC (SpanBasisW.pv CH) hq
    have m₂ := bSP_ne CH BSC (SpanBasisW.beta CH) hq
    have m₃ := bSP_ne CH BSC (SpanBasisW.half CH) hq
    have m₄ := bSP_ne CH BSC (SpanBasisW.frontier CH) hq
    subst hx₅; wram_simp
  have hmx₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), em₂ a (by omega), hm₁ a ha]
  have hP₅ : VecListAt w x₅.mem PP T.pts.get F₄ := by
    rw [em₅]; exact Proj.vecListAt_mono (hP.mono_mem hmx₄) (by omega)
  wram_call (SpanBasisW.exec_rename CH (bSP CH BSC) iSP hw x₅ (B := T.pts) (f := F₄) e₂ e₃ e₄
    (by rw [e₁]; exact hP₅) (hfit.of_le (by omega)))
    with y₅ ⟨hS₅, -, -, hlo₅, hhi₅, hmem₅, -, -, -, hout₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs (bSP CH BSC (SpanBasisW.frontier CH)) = F := ⟨_, rfl⟩
  obtain ⟨SX, hSX⟩ : ∃ p, y₅.regs (bSP CH BSC (SpanBasisW.res CH)) = p := ⟨_, rfl⟩
  rw [hF₅, hSX] at hS₅
  rw [hF₅] at hlo₅ hhi₅
  have k₅ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q fun j => bSP_ne CH BSC j hq
  have hm₅ : ∀ a < F₄, y₅.mem a = y₄.mem a := fun a ha => by rw [hmem₅ a ha, em₅]
  have hmx₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [hm₅ a (by omega), hmx₄ a ha]
  -- the record
  have kk₅ : ∀ q : Fin (zone CH BSC + 40), zone CH BSC ≤ q.val → q ≠ g1 → q ≠ g2 → q ≠ ri →
      q ≠ frontier → y₅.regs q = x₂.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [k₅ q hq, g₅ q hq h₃ h₄, kk₄ q hq h₁ h₂ h₄]
  have y₅pt : y₅.regs pt = PT := by
    rw [kk₅ pt (zr 1) (by simp) (by simp) (by simp) (by simp), x₂pt]
  have y₅pR : y₅.regs pR = PR := by
    rw [kk₅ pR (zr 14) (by simp) (by simp) (by simp) (by simp), x₂pR]
  have y₅rB1 : y₅.regs rB1 = RB1 := by
    rw [kk₅ rB1 (zr 11) (by simp) (by simp) (by simp) (by simp), x₂rB1]
  have y₅rB2 : y₅.regs rB2 = RB2 := by
    rw [kk₅ rB2 (zr 12) (by simp) (by simp) (by simp) (by simp), x₂rB2]
  have y₅one : y₅.regs one = 1 := by
    rw [kk₅ one (zr 7) (by simp) (by simp) (by simp) (by simp), x₂one]
  have y₅g1 : y₅.regs g1 = G1 := by
    rw [k₅ g1 (zr 17), g₅ g1 (zr 17) (by simp) (by simp), k₄ g1 (zr 17),
      g₄ g1 (zr 17) (by simp) (by simp), k₃ g1 (zr 17)]
    subst hx₃; wram_simp
  have y₅g2 : y₅.regs g2 = G2 := by
    rw [k₅ g2 (zr 18), g₅ g2 (zr 18) (by simp) (by simp), k₄ g2 (zr 18)]
    subst hx₄; wram_simp
  have y₅ri : y₅.regs ri = RI := by
    rw [k₅ ri (zr 19)]
    subst hx₅; wram_simp
  have fr : ∀ c, c ≤ 8 → Fits w (F₅ + c) := fun c hc => hfit.of_le (by omega)
  have fr1 := fr 1 (by omega)
  have fr2 := fr 2 (by omega)
  have fr3 := fr 3 (by omega)
  have fr4 := fr 4 (by omega)
  have fr5 := fr 5 (by omega)
  have fr6 := fr 6 (by omega)
  have fr7 := fr 7 (by omega)
  have fr8 := fr 8 (by omega)
  -- the components, below `F₅`
  have mF : ∀ a < F₁, y₅.mem a = y₁.mem a := fun a ha => by
    rw [hm₅ a (by omega), hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), em₂ a ha]
  have cT : Step4CoW.AsmTabAt w y₅.mem PT T F₅ := (hT.mono_mem hmx₅).mono (by omega)
  have cR : GLListAt w y₅.mem PR (T.splitOut BS G).2.1 F₅ := (hR₁.mono_mem mF).mono (by omega)
  have cRi : GLListAt w y₅.mem RI ((T.splitOut BS G).2.1.map (·⁻¹)) F₅ := by
    rw [← filterMap_inv_eq]
    exact glListAt_iff.2 ((hA₄.mono_mem fun a ha => by rw [hm₅ a ha]).mono (by omega))
  have cB1 : VecListAt w y₅.mem RB1 (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).get F₅ :=
    Proj.vecListAt_mono (hB1₁.mono_mem mF) (by omega)
  have cB2 : VecListAt w y₅.mem RB2 (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).get F₅ :=
    Proj.vecListAt_mono (hB2₁.mono_mem mF) (by omega)
  have cG1 : GLListAt w y₅.mem G1 (T.restrictGens (T.splitB₁ BS (LatticeCoW.hermiteOf O) G)
      (T.splitOut BS G).1) F₅ := by
    rw [restrictGens_eq_filterMap]
    exact glListAt_iff.2 ((hA₂.mono_mem fun a ha => by
      rw [hm₅ a (by omega), hm₄ a (by omega), hm₃ a ha]).mono (by omega))
  have cG2 : GLListAt w y₅.mem G2 (T.restrictGens (T.splitB₂ BS (LatticeCoW.hermiteOf O) G)
      (T.splitOut BS G).1) F₅ := by
    rw [restrictGens_eq_filterMap]
    exact glListAt_iff.2 ((hA₃.mono_mem fun a ha => by
      rw [hm₅ a (by omega), hm₄ a ha]).mono (by omega))
  have cS : VecListAt w y₅.mem SX (spanBasis (LatticeCoW.hermiteOf O) T.pts).get F₅ := hS₅
  wram_exec [hSX, hF₅, y₅pt, y₅one, y₅pR, y₅ri, y₅rB1, y₅rB2, y₅g1, y₅g2]
  refine ⟨frameAt_of (rr := res) (rf := frontier) (m₀ := y₅.mem) (P := F₅)
    (F := F₅ + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ ?_ (by omega) (fun a ha => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ cT cR cRi cB1 cB2 cG1 cG2 cS, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx₅ a ha, fun q hq => ?keep⟩
  case keep =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp
      rw [kk₅ beta (zr 3) (by simp) (by simp) (by simp) (by simp), x₂beta, hbeta]
    · wram_simp
      rw [kk₅ half (zr 4) (by simp) (by simp) (by simp) (by simp), x₂half, hhalf]
  all_goals wram_simp

end FrameW

/-- **The frame of a split node** (`AsmCoW.FrameCode`) from the codes of [KB79] and of Lemma 16. -/
def frameCodeOf {O : SquareHNFOracle} {BS : BalancedSplit} (CH : SquareHNFCode O)
    (BSC : BalancedSplitCode BS) : AsmCoW.FrameCode BS (LatticeCoW.hermiteOf O) where
  r := FrameW.zone CH BSC + 40
  code := FrameW.program CH BSC
  pg := FrameW.pg
  pt := FrameW.pt
  pp := FrameW.pp
  beta := FrameW.beta
  half := FrameW.half
  frontier := FrameW.frontier
  res := FrameW.res
  roles_nodup := by simp [Fin.ext_iff]
  time := fun w _ _ G T => FrameW.time CH BSC w G T
  exec := fun {_} x {_} {_} {_} {_} {_} hw hbeta hhalf hf _ hG hT hP hfit =>
    FrameW.exec CH BSC hw x hbeta hhalf hf hG hT hP hfit

/-- **One fixed program**: the program of `frameCodeOf CH BSC` is `FrameW.program CH BSC` (it
mentions only the code data of `CH` and `BSC`). -/
theorem frameCodeOf_code {O : SquareHNFOracle} {BS : BalancedSplit} (CH : SquareHNFCode O)
    (BSC : BalancedSplitCode BS) : (frameCodeOf CH BSC).code = FrameW.program CH BSC :=
  rfl


end AsmPhaseW

end SingleExponentialLIP.WordRAM
