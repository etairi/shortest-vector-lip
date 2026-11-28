import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFrame

/-!
# Lemma 18 on the word RAM: Lemma 16 and the child bases of a split node

Continuation of `AsmPhaseFrame.lean` (the frame of a split node of the assembly of Lemma 18 of
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no
numbered statement of the paper is proved here.

**`FrameSplitW CH BSC`** (`FrameSplitW.exec`): from `G` (`MatAt`) and a first-order instance `T`
(`AsmTabAt`), the output `T.splitOut BS G` of Lemma 16 (`BSOutAt`, through `BalancedSplitCode`
on the Gram matrix `T.labelGram G` of the label basis, `GramW`) and the bases `T.splitB₁ BS HO G`,
`T.splitB₂ BS HO G` of the child label lattices (`VecListAt`): `splitW₁` by `MapW` with
`linCombCode`, then `SectionBasisW`, `ProjBasisW`, `SectionBasisW` (`HO = hermiteOf O`).
The program depends only on the code data of `CH` and `BSC`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm PointFilterW.Heights

namespace AsmPhaseW

namespace FrameSplitW

variable {O : SquareHNFOracle} {BS : BalancedSplit}

/-- The bank of the called programs: the registers `0, …, zone CH BSC - 1`. -/
def zone (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) : ℕ := CH.r + BSC.r + 200

/-! #### Registers (at `zone + i`) -/

/-- Input: `G` (preserved). -/
abbrev pg {z : ℕ} : Fin (z + 32) := ⟨z, by omega⟩
/-- Input: the instance `T` (preserved). -/
abbrev pt {z : ℕ} : Fin (z + 32) := ⟨z + 1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 32) := ⟨z + 2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 32) := ⟨z + 3, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 32) := ⟨z + 4, by omega⟩
/-- Output: Lemma 16's output record. -/
abbrev rso {z : ℕ} : Fin (z + 32) := ⟨z + 5, by omega⟩
/-- Output: the basis `B₁`. -/
abbrev rB1 {z : ℕ} : Fin (z + 32) := ⟨z + 6, by omega⟩
/-- Output: the basis `B₂`. -/
abbrev rB2 {z : ℕ} : Fin (z + 32) := ⟨z + 7, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (z + 32) := ⟨z + 8, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (z + 32) := ⟨z + 9, by omega⟩
/-- Constant three. -/
abbrev three {z : ℕ} : Fin (z + 32) := ⟨z + 10, by omega⟩
/-- Scratch. -/
abbrev t {z : ℕ} : Fin (z + 32) := ⟨z + 11, by omega⟩
/-- The label coset record. -/
abbrev c0 {z : ℕ} : Fin (z + 32) := ⟨z + 12, by omega⟩
/-- The Gram matrix of the label basis. -/
abbrev gram {z : ℕ} : Fin (z + 32) := ⟨z + 13, by omega⟩
/-- The label basis. -/
abbrev pbas {z : ℕ} : Fin (z + 32) := ⟨z + 14, by omega⟩
/-- The generators. -/
abbrev pgens {z : ℕ} : Fin (z + 32) := ⟨z + 15, by omega⟩
/-- The dimension `n`. -/
abbrev nn {z : ℕ} : Fin (z + 32) := ⟨z + 16, by omega⟩
/-- The basis of Lemma 16's subspace. -/
abbrev pS {z : ℕ} : Fin (z + 32) := ⟨z + 17, by omega⟩
/-- The subspace in source coordinates (`splitW₁`). -/
abbrev pW1 {z : ℕ} : Fin (z + 32) := ⟨z + 18, by omega⟩
/-- The projected basis. -/
abbrev pP {z : ℕ} : Fin (z + 32) := ⟨z + 19, by omega⟩
/-- The label dimension. -/
abbrev ww {z : ℕ} : Fin (z + 32) := ⟨z + 20, by omega⟩

/-! #### Banks -/

/-- The bank of `GramW`. -/
def bGr (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) : Fin 134 → Fin (zone CH BSC + 32) :=
  Fin.castLE (by unfold zone; omega)

/-- The bank of the balanced split. -/
def bBS (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Fin BSC.r → Fin (zone CH BSC + 32) :=
  Fin.castLE (by unfold zone; omega)

/-- The bank of `MapW` with `linCombCode`. -/
def bLC (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Fin (LinCombElem.data.r + 34) → Fin (zone CH BSC + 32) :=
  Fin.castLE (by unfold zone; show 120 + 34 ≤ _; omega)

/-- The bank of `SectionBasisW` and `ProjBasisW`. -/
def bSB (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Fin (CH.r + 200) → Fin (zone CH BSC + 32) :=
  Fin.castLE (by unfold zone; omega)

theorem bGr_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bGr CH BSC).Injective := Fin.castLE_injective _
theorem bBS_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bBS CH BSC).Injective := Fin.castLE_injective _
theorem bLC_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bLC CH BSC).Injective := Fin.castLE_injective _
theorem bSB_injective (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    (bSB CH BSC).Injective := Fin.castLE_injective _

theorem bGr_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) (i : Fin 134)
    {q : Fin (zone CH BSC + 32)} (hq : zone CH BSC ≤ q.val) : bGr CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bGr, Fin.val_castLE] at h₁
  have := i.2
  unfold zone at hq
  omega
theorem bBS_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) (i : Fin BSC.r)
    {q : Fin (zone CH BSC + 32)} (hq : zone CH BSC ≤ q.val) : bBS CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bBS, Fin.val_castLE] at h₁
  have := i.2
  unfold zone at hq
  omega
theorem bLC_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS)
    (i : Fin (LinCombElem.data.r + 34)) {q : Fin (zone CH BSC + 32)}
    (hq : zone CH BSC ≤ q.val) : bLC CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bLC, Fin.val_castLE] at h₁
  have := i.2
  have h120 : LinCombElem.data.r = 120 := rfl
  unfold zone at hq
  omega
theorem bSB_ne (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) (i : Fin (CH.r + 200))
    {q : Fin (zone CH BSC + 32)} (hq : zone CH BSC ≤ q.val) : bSB CH BSC i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [bSB, Fin.val_castLE] at h₁
  have := i.2
  unfold zone at hq
  omega

/-- The registers of `SectionBasisW` are distinct. -/
theorem sb_ne (CH : SquareHNFCode O) :
    SectionBasisW.pg CH ≠ SectionBasisW.pb CH ∧ SectionBasisW.pg CH ≠ SectionBasisW.pw CH ∧
    SectionBasisW.pg CH ≠ SectionBasisW.beta CH ∧ SectionBasisW.pg CH ≠ SectionBasisW.half CH ∧
    SectionBasisW.pg CH ≠ SectionBasisW.frontier CH ∧
    SectionBasisW.pb CH ≠ SectionBasisW.pw CH ∧ SectionBasisW.pb CH ≠ SectionBasisW.beta CH ∧
    SectionBasisW.pb CH ≠ SectionBasisW.half CH ∧ SectionBasisW.pb CH ≠ SectionBasisW.frontier CH ∧
    SectionBasisW.pw CH ≠ SectionBasisW.beta CH ∧ SectionBasisW.pw CH ≠ SectionBasisW.half CH ∧
    SectionBasisW.pw CH ≠ SectionBasisW.frontier CH ∧
    SectionBasisW.beta CH ≠ SectionBasisW.half CH ∧
    SectionBasisW.beta CH ≠ SectionBasisW.frontier CH ∧
    SectionBasisW.half CH ≠ SectionBasisW.frontier CH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SectionBasisW.pg, SectionBasisW.pb, SectionBasisW.pw, SectionBasisW.beta,
      SectionBasisW.half, SectionBasisW.frontier, Fin.ext_iff]

/-- The registers of `ProjBasisW` are distinct. -/
theorem pb_ne (CH : SquareHNFCode O) :
    ProjBasisW.pg CH ≠ ProjBasisW.pb CH ∧ ProjBasisW.pg CH ≠ ProjBasisW.pw CH ∧
    ProjBasisW.pg CH ≠ ProjBasisW.beta CH ∧ ProjBasisW.pg CH ≠ ProjBasisW.half CH ∧
    ProjBasisW.pg CH ≠ ProjBasisW.frontier CH ∧
    ProjBasisW.pb CH ≠ ProjBasisW.pw CH ∧ ProjBasisW.pb CH ≠ ProjBasisW.beta CH ∧
    ProjBasisW.pb CH ≠ ProjBasisW.half CH ∧ ProjBasisW.pb CH ≠ ProjBasisW.frontier CH ∧
    ProjBasisW.pw CH ≠ ProjBasisW.beta CH ∧ ProjBasisW.pw CH ≠ ProjBasisW.half CH ∧
    ProjBasisW.pw CH ≠ ProjBasisW.frontier CH ∧
    ProjBasisW.beta CH ≠ ProjBasisW.half CH ∧
    ProjBasisW.beta CH ≠ ProjBasisW.frontier CH ∧
    ProjBasisW.half CH ≠ ProjBasisW.frontier CH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ProjBasisW.pg, ProjBasisW.pb, ProjBasisW.pw, ProjBasisW.beta,
      ProjBasisW.half, ProjBasisW.frontier, Fin.ext_iff]

/-! #### The program -/

/-- **Lemma 16 and the child bases**: the label coset record and its Gram matrix (`GramW`), the
balanced split (`BSC`), `splitW₁` (`MapW` with `linCombCode`), and `sectionBasis`, `projBasis`,
`sectionBasis` (`SectionBasisW`, `ProjBasisW`). -/
def program (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) :
    Code .standard (zone CH BSC + 32) :=
  .seq (ram[ one ← #1; two ← #2; three ← #3; ww ← *pt; t ← pt + one; pbas ← *t; t ← pt + two;
    pgens ← *t; t ← pbas + one; nn ← *t; c0 ← frontier; *c0 ← ww; t ← c0 + one; *t ← pbas;
    t ← c0 + two; *t ← pbas; t ← c0 + three; *t ← pgens; frontier ← t + one ]) <|
  .seq (.op (.copy (bGr CH BSC GramW.pG) pg)) <|
  .seq (.op (.copy (bGr CH BSC GramW.pc) c0)) <|
  .seq (.op (.copy (bGr CH BSC GramW.beta) beta)) <|
  .seq (.op (.copy (bGr CH BSC GramW.half) half)) <|
  .seq (.op (.copy (bGr CH BSC GramW.frontier) frontier)) <|
  .seq (GramW.program.rename (bGr CH BSC)) <|
  .seq (.op (.copy gram (bGr CH BSC GramW.res))) <|
  .seq (.op (.copy frontier (bGr CH BSC GramW.frontier))) <|
  .seq (.op (.copy (bBS CH BSC BSC.pq) gram)) <|
  .seq (.op (.copy (bBS CH BSC BSC.ps) pgens)) <|
  .seq (.op (.copy (bBS CH BSC BSC.beta) beta)) <|
  .seq (.op (.copy (bBS CH BSC BSC.half) half)) <|
  .seq (.op (.copy (bBS CH BSC BSC.frontier) frontier)) <|
  .seq (BSC.code.rename (bBS CH BSC)) <|
  .seq (.op (.copy rso (bBS CH BSC BSC.res))) <|
  .seq (.op (.copy frontier (bBS CH BSC BSC.frontier))) <|
  .seq (ram[ t ← rso + two; pS ← *t ]) <|
  .seq (.op (.copy (bLC CH BSC MapW.pa) pS)) <|
  .seq (.op (.copy (bLC CH BSC MapW.pe) pbas)) <|
  .seq (.op (.copy (bLC CH BSC MapW.beta) beta)) <|
  .seq (.op (.copy (bLC CH BSC MapW.half) half)) <|
  .seq (.op (.copy (bLC CH BSC MapW.frontier) frontier)) <|
  .seq (.op (.copy (bLC CH BSC MapW.dimv) nn)) <|
  .seq ((MapW.program LinCombElem.data 2 2).rename (bLC CH BSC)) <|
  .seq (.op (.copy pW1 (bLC CH BSC MapW.res))) <|
  .seq (.op (.copy frontier (bLC CH BSC MapW.frontier))) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.pg CH)) pg)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.pb CH)) pbas)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.pw CH)) pW1)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.half CH)) half)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.frontier CH)) frontier)) <|
  .seq ((SectionBasisW.program CH).rename (bSB CH BSC)) <|
  .seq (.op (.copy rB1 (bSB CH BSC (SectionBasisW.res CH)))) <|
  .seq (.op (.copy frontier (bSB CH BSC (SectionBasisW.frontier CH)))) <|
  .seq (.op (.copy (bSB CH BSC (ProjBasisW.pg CH)) pg)) <|
  .seq (.op (.copy (bSB CH BSC (ProjBasisW.pb CH)) pbas)) <|
  .seq (.op (.copy (bSB CH BSC (ProjBasisW.pw CH)) pW1)) <|
  .seq (.op (.copy (bSB CH BSC (ProjBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (bSB CH BSC (ProjBasisW.half CH)) half)) <|
  .seq (.op (.copy (bSB CH BSC (ProjBasisW.frontier CH)) frontier)) <|
  .seq ((ProjBasisW.program CH).rename (bSB CH BSC)) <|
  .seq (.op (.copy pP (bSB CH BSC (ProjBasisW.res CH)))) <|
  .seq (.op (.copy frontier (bSB CH BSC (ProjBasisW.frontier CH)))) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.pg CH)) pg)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.pb CH)) pbas)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.pw CH)) pP)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.half CH)) half)) <|
  .seq (.op (.copy (bSB CH BSC (SectionBasisW.frontier CH)) frontier)) <|
  .seq ((SectionBasisW.program CH).rename (bSB CH BSC)) <|
  .seq (.op (.copy rB2 (bSB CH BSC (SectionBasisW.res CH)))) <|
  .op (.copy frontier (bSB CH BSC (SectionBasisW.frontier CH)))

/-! #### Sizes and time -/

variable {n n' : ℕ}

/-- The bit bound of `GramW`. -/
def gramB (G : Matrix (Fin n) (Fin n) ℚ) (T : AsmTab n n') : ℕ := max (matBits G) (famBits T.basis)

/-- The height bound of the section and projection bases. -/
def htB (G : Matrix (Fin n) (Fin n) ℚ) (T : AsmTab n n') (W : List (Vec n)) : ℕ :=
  max (matHt G) (max (listHt (List.ofFn T.basis)) (listHt W))

/-- Lemma 16's subspace in source coordinates. -/
abbrev w1 (BS : BalancedSplit) (G : Matrix (Fin n) (Fin n) ℚ) (T : AsmTab n n') : List (Vec n) :=
  T.splitW₁ (T.splitOut BS G).2.2

/-- The projected basis. -/
abbrev p1 (BS : BalancedSplit) (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (T : AsmTab n n') : List (Vec n) :=
  projBasis HO G (List.ofFn T.basis) (w1 BS G T)

/-- **The instruction bound** (also a bound on the cells). -/
def time (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) (w : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (T : AsmTab n n') : ℕ :=
  GramW.time n T.labelCoset.d (gramB G T) + GramW.alloc n T.labelCoset.d (gramB G T) +
    BSC.time w (T.labelGram G) T.gens +
    MapW.time (linCombCode n T.w) w T.basis (T.splitOut BS G).2.2 +
    SectionBasisW.time CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
    SectionBasisW.alloc CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
    ProjBasisW.time CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
    ProjBasisW.alloc CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
    SectionBasisW.time CH G (List.ofFn T.basis) (p1 BS (LatticeCoW.hermiteOf O) G T)
      (htB G T (p1 BS (LatticeCoW.hermiteOf O) G T)) +
    SectionBasisW.alloc CH G (List.ofFn T.basis) (p1 BS (LatticeCoW.hermiteOf O) G T)
      (htB G T (p1 BS (LatticeCoW.hermiteOf O) G T)) + 200

/-- `splitW₁` is the map of the combination. -/
theorem filterMap_linComb_eq (T : AsmTab n n') (S : List (Vec T.w)) :
    S.filterMap (fun s => some (∑ i, s i • T.basis i)) = T.splitW₁ S := by
  rw [show (fun s : Vec T.w => some (∑ i, s i • T.basis i)) =
    some ∘ (fun s => ∑ i, s i • T.basis i) from rfl, List.filterMap_eq_map]
  rfl

set_option maxHeartbeats 16000000 in
/-- **Lemma 16 and the child bases on the word RAM.** For `w ≥ 2`, `G` at `pg` (`MatAt`) and a
first-order instance `T` at `pt` (`AsmTabAt`), below the frontier `f`, with
`f + time CH BSC w G T` fitting a word, the program leaves Lemma 16's output `T.splitOut BS G`
(`BSOutAt`) at `rso` and the child bases `T.splitB₁ BS HO G`, `T.splitB₂ BS HO G` (`VecListAt`) at
`rB1`, `rB2` (`HO = hermiteOf O`), within `time CH BSC w G T` instructions; in the shape
`CitedRun` (`pg`, `pt`, `beta`, `half` preserved). -/
theorem exec (CH : SquareHNFCode O) (BSC : BalancedSplitCode BS) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone CH BSC + 32)) {G : Matrix (Fin n) (Fin n) ℚ} {T : AsmTab n n'} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T f)
    (hfit : Fits w (f + time CH BSC w G T)) :
    CitedRun w (program CH BSC) x frontier [pg, pt, beta, half] f (time CH BSC w G T) fun y =>
      BSOutAt w y.mem (y.regs rso) (T.splitOut BS G) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs rB1) (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).get
        (y.regs frontier) ∧
      VecListAt w y.mem (y.regs rB2) (T.splitB₂ BS (LatticeCoW.hermiteOf O) G).get
        (y.regs frontier) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅⟩ := BSC.roles_ne
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀, s₁₁, s₁₂, s₁₃, s₁₄, s₁₅⟩ := sb_ne CH
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂, p₁₃, p₁₄, p₁₅⟩ := pb_ne CH
  have iGr := bGr_injective CH BSC
  have iBS := bBS_injective CH BSC
  have iLC := bLC_injective CH BSC
  have iSB := bSB_injective CH BSC
  have zr : ∀ c : ℕ, zone CH BSC ≤ zone CH BSC + c := fun c => Nat.le_add_right _ c
  have oG₁ : ∀ i, bGr CH BSC i ≠ c0 := fun i => bGr_ne CH BSC i (zr 12)
  have oG₂ : ∀ i, bGr CH BSC i ≠ beta := fun i => bGr_ne CH BSC i (zr 2)
  have oG₃ : ∀ i, bGr CH BSC i ≠ half := fun i => bGr_ne CH BSC i (zr 3)
  have oG₄ : ∀ i, bGr CH BSC i ≠ frontier := fun i => bGr_ne CH BSC i (zr 4)
  have oG₅ : ∀ i, bGr CH BSC i ≠ pg := fun i => bGr_ne CH BSC i (zr 0)
  have oG₆ : ∀ i, bGr CH BSC i ≠ pt := fun i => bGr_ne CH BSC i (zr 1)
  have oG₇ : ∀ i, bGr CH BSC i ≠ pbas := fun i => bGr_ne CH BSC i (zr 14)
  have oG₈ : ∀ i, bGr CH BSC i ≠ pgens := fun i => bGr_ne CH BSC i (zr 15)
  have oG₉ : ∀ i, bGr CH BSC i ≠ nn := fun i => bGr_ne CH BSC i (zr 16)
  have oG₁₀ : ∀ i, bGr CH BSC i ≠ two := fun i => bGr_ne CH BSC i (zr 9)
  have oG₁₁ : ∀ i, bGr CH BSC i ≠ gram := fun i => bGr_ne CH BSC i (zr 13)
  have oB₅ : ∀ i, bBS CH BSC i ≠ rso := fun i => bBS_ne CH BSC i (zr 5)
  have oL₆ : ∀ i, bLC CH BSC i ≠ pW1 := fun i => bLC_ne CH BSC i (zr 18)
  have oL₇ : ∀ i, bLC CH BSC i ≠ rso := fun i => bLC_ne CH BSC i (zr 5)
  have oL₈ : ∀ i, bLC CH BSC i ≠ pS := fun i => bLC_ne CH BSC i (zr 17)
  have oL₉ : ∀ i, bLC CH BSC i ≠ t := fun i => bLC_ne CH BSC i (zr 11)
  have oS₇ : ∀ i, bSB CH BSC i ≠ rB1 := fun i => bSB_ne CH BSC i (zr 6)
  have oS₈ : ∀ i, bSB CH BSC i ≠ rB2 := fun i => bSB_ne CH BSC i (zr 7)
  have oB₁ : ∀ i, bBS CH BSC i ≠ pgens := fun i => bBS_ne CH BSC i (zr 15)
  have oB₂ : ∀ i, bBS CH BSC i ≠ beta := fun i => bBS_ne CH BSC i (zr 2)
  have oB₃ : ∀ i, bBS CH BSC i ≠ half := fun i => bBS_ne CH BSC i (zr 3)
  have oB₄ : ∀ i, bBS CH BSC i ≠ frontier := fun i => bBS_ne CH BSC i (zr 4)
  have oL₁ : ∀ i, bLC CH BSC i ≠ pbas := fun i => bLC_ne CH BSC i (zr 14)
  have oL₂ : ∀ i, bLC CH BSC i ≠ beta := fun i => bLC_ne CH BSC i (zr 2)
  have oL₃ : ∀ i, bLC CH BSC i ≠ half := fun i => bLC_ne CH BSC i (zr 3)
  have oL₄ : ∀ i, bLC CH BSC i ≠ frontier := fun i => bLC_ne CH BSC i (zr 4)
  have oL₅ : ∀ i, bLC CH BSC i ≠ nn := fun i => bLC_ne CH BSC i (zr 16)
  have oS₁ : ∀ i, bSB CH BSC i ≠ pbas := fun i => bSB_ne CH BSC i (zr 14)
  have oS₂ : ∀ i, bSB CH BSC i ≠ beta := fun i => bSB_ne CH BSC i (zr 2)
  have oS₃ : ∀ i, bSB CH BSC i ≠ half := fun i => bSB_ne CH BSC i (zr 3)
  have oS₄ : ∀ i, bSB CH BSC i ≠ frontier := fun i => bSB_ne CH BSC i (zr 4)
  have oS₅ : ∀ i, bSB CH BSC i ≠ pW1 := fun i => bSB_ne CH BSC i (zr 18)
  have oS₆ : ∀ i, bSB CH BSC i ≠ pP := fun i => bSB_ne CH BSC i (zr 19)
  have dL : (MapW.pa : Fin (LinCombElem.data.r + 34)) ≠ MapW.pe ∧
      (MapW.pa : Fin (LinCombElem.data.r + 34)) ≠ MapW.beta ∧
      (MapW.pa : Fin (LinCombElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.pa : Fin (LinCombElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.pa : Fin (LinCombElem.data.r + 34)) ≠ MapW.dimv ∧
      (MapW.pe : Fin (LinCombElem.data.r + 34)) ≠ MapW.beta ∧
      (MapW.pe : Fin (LinCombElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.pe : Fin (LinCombElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.pe : Fin (LinCombElem.data.r + 34)) ≠ MapW.dimv ∧
      (MapW.beta : Fin (LinCombElem.data.r + 34)) ≠ MapW.half ∧
      (MapW.beta : Fin (LinCombElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.beta : Fin (LinCombElem.data.r + 34)) ≠ MapW.dimv ∧
      (MapW.half : Fin (LinCombElem.data.r + 34)) ≠ MapW.frontier ∧
      (MapW.half : Fin (LinCombElem.data.r + 34)) ≠ MapW.dimv ∧
      (MapW.frontier : Fin (LinCombElem.data.r + 34)) ≠ MapW.dimv := by decide
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁, l₁₂, l₁₃, l₁₄, l₁₅⟩ := dL
  have htm : time CH BSC w G T = GramW.time n T.labelCoset.d (gramB G T) +
      GramW.alloc n T.labelCoset.d (gramB G T) +
      BSC.time w (T.labelGram G) T.gens +
      MapW.time (linCombCode n T.w) w T.basis (T.splitOut BS G).2.2 +
      SectionBasisW.time CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
      SectionBasisW.alloc CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
      ProjBasisW.time CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
      ProjBasisW.alloc CH G (List.ofFn T.basis) (w1 BS G T) (htB G T (w1 BS G T)) +
      SectionBasisW.time CH G (List.ofFn T.basis) (p1 BS (LatticeCoW.hermiteOf O) G T)
        (htB G T (p1 BS (LatticeCoW.hermiteOf O) G T)) +
      SectionBasisW.alloc CH G (List.ofFn T.basis) (p1 BS (LatticeCoW.hermiteOf O) G T)
        (htB G T (p1 BS (LatticeCoW.hermiteOf O) G T)) + 200 := rfl
  -- the inputs
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hPG] at hG
  rw [hPT] at hT
  obtain ⟨hT0, hTw, hTb, hTg, -, -, -, -, -, -, -⟩ := hT
  obtain ⟨PB, hPB⟩ : ∃ p, x.mem (PT + 1) = p := ⟨_, rfl⟩
  obtain ⟨PGs, hPGs⟩ : ∃ p, x.mem (PT + 2) = p := ⟨_, rfl⟩
  rw [hPB] at hTb
  rw [hPGs] at hTg
  have hBn : x.mem (PB + 1) = n := hTb.2.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have fpt1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have fpt2 : Fits w (PT + 2) := hfit.of_le (by omega)
  have fpb1 : Fits w (PB + 1) := hfit.of_le (by have := hTb.1; omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 2) := hfit.of_le (by omega)
  have ff3 : Fits w (f + 3) := hfit.of_le (by omega)
  have ff4 : Fits w (f + 3 + 1) := hfit.of_le (by omega)
  -- segment 0 and the Gram matrix
  unfold CitedRun program
  wram_exec [hPT, hTw, hPB, hPGs, hBn, hf, hPG, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hC0 : CosetAt w x₁.mem f T.labelCoset (f + 3 + 1) := by
    refine ⟨le_refl _, by subst hx₁; wram_simp, ?_, ?_, ?_⟩
    · have e : x₁.mem (f + 1) = PB := by subst hx₁; wram_simp
      rw [e]; exact Proj.vecListAt_mono (hTb.mono_mem em₁) (by omega)
    · have e : x₁.mem (f + 2) = PB := by subst hx₁; wram_simp
      rw [e]; exact Proj.vecListAt_mono (hTb.mono_mem em₁) (by omega)
    · have e : x₁.mem (f + 3) = PGs := by subst hx₁; wram_simp
      rw [e]; exact (hTg.mono_mem em₁).mono (by omega)
  have a₁ : x₁.regs (bGr CH BSC GramW.pG) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bGr CH BSC GramW.pc) = f := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bGr CH BSC GramW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bGr CH BSC GramW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bGr CH BSC GramW.frontier) = f + 3 + 1 := by subst hx₁; wram_simp
  have x₁pg : x₁.regs pg = PG := by subst hx₁; wram_simp [hPG]
  have x₁pt : x₁.regs pt = PT := by subst hx₁; wram_simp [hPT]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁pbas : x₁.regs pbas = PB := by subst hx₁; wram_simp
  have x₁pgens : x₁.regs pgens = PGs := by subst hx₁; wram_simp
  have x₁nn : x₁.regs nn = n := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have hG₁ : MatAt w x₁.mem PG G (f + 3 + 1) := RatVec.matAt_mono (hG.mono_mem em₁) (by omega)
  wram_call (GramW.exec_rename (bGr CH BSC) iGr hw x₁ (G := G) (C := T.labelCoset)
    (f := f + 3 + 1) (β := gramB G T) a₃ a₄ a₅ (by rw [a₁]; exact hG₁) (by rw [a₂]; exact hC0)
    (fun i j => (ratBits_le_matBits G i j).trans (le_max_left _ _))
    (fun k i => (ratBits_le_famBits T.basis k i).trans (le_max_right _ _))
    (hfit.of_le (by omega)))
    with y₁ ⟨hres₁, hM₁, hhi₁, hmem₁, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bGr CH BSC GramW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁] at hM₁ hhi₁
  have hlo₁ : f + 3 + 1 < F₁ := by have := hM₁.1; omega
  have k₁ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => bGr_ne CH BSC j hq
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
    rw [hmem₁ a (by omega), em₁ a ha]
  -- Lemma 16
  have y₁pgens : y₁.regs pgens = PGs := by rw [k₁ pgens (zr 15), x₁pgens]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (zr 2), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (zr 3), x₁half]
  wram_exec [hres₁, hF₁, y₁pgens, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bBS CH BSC BSC.pq) = f + 3 + 1 := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bBS CH BSC BSC.ps) = PGs := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bBS CH BSC BSC.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bBS CH BSC BSC.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bBS CH BSC BSC.frontier) = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ gram → q ≠ frontier →
      x₂.regs q = y₁.regs q := by
    intro q hq e₁ e₂
    have m₁ := bBS_ne CH BSC BSC.pq hq
    have m₂ := bBS_ne CH BSC BSC.ps hq
    have m₃ := bBS_ne CH BSC BSC.beta hq
    have m₄ := bBS_ne CH BSC BSC.half hq
    have m₅ := bBS_ne CH BSC BSC.frontier hq
    subst hx₂; wram_simp
  have hQ₂ : MatAt w x₂.mem (f + 3 + 1) (T.labelGram G) F₁ := by rw [em₂]; exact hM₁
  have hS₂ : GLListAt w x₂.mem PGs T.gens F₁ := by
    rw [em₂]; exact (hTg.mono_mem hm₁).mono (by omega)
  wram_call ((BSC.exec (x₂.comap (bBS CH BSC)) (Q := T.labelGram G) (S := T.gens) (f := F₁) hw
    b₃ b₄ b₅ (by show MatAt w x₂.mem (x₂.regs (bBS CH BSC BSC.pq)) _ _; rw [b₁]; exact hQ₂)
    (by show GLListAt w x₂.mem (x₂.regs (bBS CH BSC BSC.ps)) _ _; rw [b₂]; exact hS₂)
    (hfit.of_le (by omega))).rename iBS)
    with y₂ ⟨hO₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (bBS CH BSC BSC.frontier) = F := ⟨_, rfl⟩
  obtain ⟨RSO, hRSO⟩ : ∃ p, y₂.regs (bBS CH BSC BSC.res) = p := ⟨_, rfl⟩
  rw [hF₂, hRSO] at hO₂
  rw [hF₂] at hlo₂ hhi₂
  have k₂ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => bBS_ne CH BSC j hq
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  -- `splitW₁`
  obtain ⟨PS, hPS⟩ : ∃ p, y₂.mem (RSO + 2) = p := ⟨_, rfl⟩
  have hO₂' := hO₂
  obtain ⟨hRSO2, -, -, hSv⟩ := hO₂'
  rw [hPS] at hSv
  have y₂pbas : y₂.regs pbas = PB := by
    rw [k₂ pbas (zr 14), g₂ pbas (zr 14) (by simp) (by simp), k₁ pbas (zr 14), x₁pbas]
  have y₂nn : y₂.regs nn = n := by
    rw [k₂ nn (zr 16), g₂ nn (zr 16) (by simp) (by simp), k₁ nn (zr 16), x₁nn]
  have y₂two : y₂.regs two = 2 := by
    rw [k₂ two (zr 9), g₂ two (zr 9) (by simp) (by simp), k₁ two (zr 9), x₁two]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (zr 2), g₂ beta (zr 2) (by simp) (by simp), y₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (zr 3), g₂ half (zr 3) (by simp) (by simp), y₁half]
  have fr2 : Fits w (RSO + 2) := hfit.of_le (by omega)
  wram_exec [hRSO, hF₂, y₂two, hPS, y₂pbas, y₂beta, y₂half, y₂nn]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (bLC CH BSC MapW.pa) = PS := by subst hx₃; wram_simp
  have c₂ : x₃.regs (bLC CH BSC MapW.pe) = PB := by subst hx₃; wram_simp
  have c₃ : x₃.regs (bLC CH BSC MapW.beta) = radix w := by subst hx₃; wram_simp
  have c₄ : x₃.regs (bLC CH BSC MapW.half) = w / 2 := by subst hx₃; wram_simp
  have c₅ : x₃.regs (bLC CH BSC MapW.frontier) = F₂ := by subst hx₃; wram_simp
  have c₆ : x₃.regs (bLC CH BSC MapW.dimv) = n := by subst hx₃; wram_simp
  have g₃ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ rso → q ≠ frontier →
      q ≠ t → q ≠ pS → x₃.regs q = y₂.regs q := by
    intro q hq e₁ e₂ e₃ e₄
    have m₁ := bLC_ne CH BSC MapW.pa hq
    have m₂ := bLC_ne CH BSC MapW.pe hq
    have m₃ := bLC_ne CH BSC MapW.beta hq
    have m₄ := bLC_ne CH BSC MapW.half hq
    have m₅ := bLC_ne CH BSC MapW.frontier hq
    have m₆ := bLC_ne CH BSC MapW.dimv hq
    subst hx₃; wram_simp
  have hmx₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]
  have hB₃ : VecListAt w x₃.mem PB T.basis F₂ := by
    rw [em₃]; exact Proj.vecListAt_mono (hTb.mono_mem hmx₂) (by omega)
  have hS₃ : ArrAt (vecRep T.w) 2 w x₃.mem PS (T.splitOut BS G).2.2 F₂ := by
    rw [em₃]; exact arrAt_of_vecListAt hSv
  wram_call ((MapW.exec (linCombCode n T.w) 2 2 (by omega) (by omega) le_rfl hw
    (x₃.comap (bLC CH BSC)) (e := T.basis) (l := (T.splitOut BS G).2.2) (f := F₂) c₃ c₄ c₅
    (by show VecListAt w x₃.mem (x₃.regs (bLC CH BSC MapW.pe)) _ _; rw [c₂]; exact hB₃)
    (by show ArrAt _ 2 w x₃.mem (x₃.regs (bLC CH BSC MapW.pa)) _ _; rw [c₁]; exact hS₃)
    (hfit.of_le (by omega))).rename iLC)
    with y₃ ⟨⟨hA₃, hd₃⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (bLC CH BSC MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, y₃.regs (bLC CH BSC MapW.res) = p := ⟨_, rfl⟩
  rw [hF₃, hPW] at hA₃
  rw [hPW] at hd₃
  rw [hF₃] at hlo₃ hhi₃
  have hW₃ : VecListAt w y₃.mem PW (w1 BS G T).get F₃ := by
    rw [w1, ← filterMap_linComb_eq]
    exact vecListAt_iff.2 ⟨hA₃, by rw [hd₃ trivial]; exact c₆⟩
  have k₃ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => bLC_ne CH BSC j hq
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have hmx₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [hm₃ a (by omega), hmx₂ a ha]
  -- `B₁`
  have kk₃ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ rso → q ≠ frontier →
      q ≠ t → q ≠ pS → q ≠ gram → y₃.regs q = x₁.regs q := fun q hq e₁ e₂ e₃ e₄ e₅ => by
    rw [k₃ q hq, g₃ q hq e₁ e₂ e₃ e₄, k₂ q hq, g₂ q hq e₅ e₂, k₁ q hq]
  have y₃pg : y₃.regs pg = PG := by
    rw [kk₃ pg (zr 0) (by simp) (by simp) (by simp) (by simp) (by simp), x₁pg]
  have y₃pbas : y₃.regs pbas = PB := by
    rw [kk₃ pbas (zr 14) (by simp) (by simp) (by simp) (by simp) (by simp), x₁pbas]
  have y₃beta : y₃.regs beta = radix w := by
    rw [kk₃ beta (zr 2) (by simp) (by simp) (by simp) (by simp) (by simp), x₁beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [kk₃ half (zr 3) (by simp) (by simp) (by simp) (by simp) (by simp), x₁half]
  wram_exec [hPW, hF₃, y₃pg, y₃pbas, y₃beta, y₃half]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs (bSB CH BSC (SectionBasisW.pg CH)) = PG := by subst hx₄; wram_simp
  have d₂ : x₄.regs (bSB CH BSC (SectionBasisW.pb CH)) = PB := by subst hx₄; wram_simp
  have d₃ : x₄.regs (bSB CH BSC (SectionBasisW.pw CH)) = PW := by subst hx₄; wram_simp
  have d₄ : x₄.regs (bSB CH BSC (SectionBasisW.beta CH)) = radix w := by subst hx₄; wram_simp
  have d₅ : x₄.regs (bSB CH BSC (SectionBasisW.half CH)) = w / 2 := by subst hx₄; wram_simp
  have d₆ : x₄.regs (bSB CH BSC (SectionBasisW.frontier CH)) = F₃ := by subst hx₄; wram_simp
  have g₄ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ pW1 → q ≠ frontier →
      x₄.regs q = y₃.regs q := by
    intro q hq e₁ e₂
    have m₁ := bSB_ne CH BSC (SectionBasisW.pg CH) hq
    have m₂ := bSB_ne CH BSC (SectionBasisW.pb CH) hq
    have m₃ := bSB_ne CH BSC (SectionBasisW.pw CH) hq
    have m₄ := bSB_ne CH BSC (SectionBasisW.beta CH) hq
    have m₅ := bSB_ne CH BSC (SectionBasisW.half CH) hq
    have m₆ := bSB_ne CH BSC (SectionBasisW.frontier CH) hq
    subst hx₄; wram_simp
  have hG₄ : MatAt w x₄.mem PG G F₃ := by
    rw [em₄]; exact RatVec.matAt_mono (hG.mono_mem hmx₃) (by omega)
  have hB₄ : VecListAt w x₄.mem PB (List.ofFn T.basis).get F₃ := by
    rw [em₄]
    exact SpanBasisW.vecListAt_ofFn (Proj.vecListAt_mono (hTb.mono_mem hmx₃) (by omega))
  have hW₄ : VecListAt w x₄.mem PW (w1 BS G T).get F₃ := by rw [em₄]; exact hW₃
  wram_call (SectionBasisW.exec_rename CH (bSB CH BSC) iSB hw x₄ (G := G)
    (B := List.ofFn T.basis) (W := w1 BS G T) (f := F₃) (H := htB G T (w1 BS G T)) d₄ d₅ d₆
    (by rw [d₁]; exact hG₄) (by rw [d₂]; exact hB₄) (by rw [d₃]; exact hW₄)
    (fun i j => (ht_le_matHt G i j).trans (le_max_left _ _))
    (fun b hb j => (ht_le_listHt hb j).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun v hv j => (ht_le_listHt hv j).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (hfit.of_le (by omega)))
    with y₄ ⟨hV₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (bSB CH BSC (SectionBasisW.frontier CH)) = F := ⟨_, rfl⟩
  obtain ⟨RB1, hRB1⟩ : ∃ p, y₄.regs (bSB CH BSC (SectionBasisW.res CH)) = p := ⟨_, rfl⟩
  rw [hF₄, hRB1] at hV₄
  rw [hF₄] at hlo₄ hhi₄
  have k₄ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => bSB_ne CH BSC j hq
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have hmx₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hm₄ a (by omega), hmx₃ a ha]
  -- `projBasis`
  have kk₄ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ pW1 → q ≠ frontier →
      y₄.regs q = y₃.regs q := fun q hq e₁ e₂ => by rw [k₄ q hq, g₄ q hq e₁ e₂]
  have y₄pg : y₄.regs pg = PG := by rw [kk₄ pg (zr 0) (by simp) (by simp), y₃pg]
  have y₄pbas : y₄.regs pbas = PB := by rw [kk₄ pbas (zr 14) (by simp) (by simp), y₃pbas]
  have y₄beta : y₄.regs beta = radix w := by rw [kk₄ beta (zr 2) (by simp) (by simp), y₃beta]
  have y₄half : y₄.regs half = w / 2 := by rw [kk₄ half (zr 3) (by simp) (by simp), y₃half]
  have x₄pW1 : x₄.regs pW1 = PW := by subst hx₄; wram_simp
  have y₄pW1 : y₄.regs pW1 = PW := by rw [k₄ pW1 (zr 18), x₄pW1]
  wram_exec [hRB1, hF₄, y₄pg, y₄pbas, y₄beta, y₄half, y₄pW1]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have e₁ : x₅.regs (bSB CH BSC (ProjBasisW.pg CH)) = PG := by subst hx₅; wram_simp
  have e₂ : x₅.regs (bSB CH BSC (ProjBasisW.pb CH)) = PB := by subst hx₅; wram_simp
  have e₃ : x₅.regs (bSB CH BSC (ProjBasisW.pw CH)) = PW := by subst hx₅; wram_simp
  have e₄ : x₅.regs (bSB CH BSC (ProjBasisW.beta CH)) = radix w := by subst hx₅; wram_simp
  have e₅ : x₅.regs (bSB CH BSC (ProjBasisW.half CH)) = w / 2 := by subst hx₅; wram_simp
  have e₆ : x₅.regs (bSB CH BSC (ProjBasisW.frontier CH)) = F₄ := by subst hx₅; wram_simp
  have g₅ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ rB1 → q ≠ frontier →
      x₅.regs q = y₄.regs q := by
    intro q hq h₁ h₂
    have m₁ := bSB_ne CH BSC (ProjBasisW.pg CH) hq
    have m₂ := bSB_ne CH BSC (ProjBasisW.pb CH) hq
    have m₃ := bSB_ne CH BSC (ProjBasisW.pw CH) hq
    have m₄ := bSB_ne CH BSC (ProjBasisW.beta CH) hq
    have m₅ := bSB_ne CH BSC (ProjBasisW.half CH) hq
    have m₆ := bSB_ne CH BSC (ProjBasisW.frontier CH) hq
    subst hx₅; wram_simp
  have hG₅ : MatAt w x₅.mem PG G F₄ := by
    rw [em₅]; exact RatVec.matAt_mono (hG.mono_mem hmx₄) (by omega)
  have hB₅ : VecListAt w x₅.mem PB (List.ofFn T.basis).get F₄ := by
    rw [em₅]
    exact SpanBasisW.vecListAt_ofFn (Proj.vecListAt_mono (hTb.mono_mem hmx₄) (by omega))
  have hW₅ : VecListAt w x₅.mem PW (w1 BS G T).get F₄ := by
    rw [em₅]; exact Proj.vecListAt_mono (hW₃.mono_mem hm₄) (by omega)
  wram_call (ProjBasisW.exec_rename CH (bSB CH BSC) iSB hw x₅ (G := G)
    (B := List.ofFn T.basis) (W := w1 BS G T) (f := F₄) (H := htB G T (w1 BS G T)) e₄ e₅ e₆
    (by rw [e₁]; exact hG₅) (by rw [e₂]; exact hB₅) (by rw [e₃]; exact hW₅)
    (fun i j => (ht_le_matHt G i j).trans (le_max_left _ _))
    (fun b hb j => (ht_le_listHt hb j).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun v hv j => (ht_le_listHt hv j).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (hfit.of_le (by omega)))
    with y₅ ⟨hV₅, hlo₅, hhi₅, hmem₅, -, -, -, -, -, hout₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs (bSB CH BSC (ProjBasisW.frontier CH)) = F := ⟨_, rfl⟩
  obtain ⟨PPr, hPPr⟩ : ∃ p, y₅.regs (bSB CH BSC (ProjBasisW.res CH)) = p := ⟨_, rfl⟩
  rw [hF₅, hPPr] at hV₅
  rw [hF₅] at hlo₅ hhi₅
  have k₅ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q fun j => bSB_ne CH BSC j hq
  have hm₅ : ∀ a < F₄, y₅.mem a = y₄.mem a := fun a ha => by rw [hmem₅ a ha, em₅]
  have hmx₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by rw [hm₅ a (by omega), hmx₄ a ha]
  -- `B₂`
  have kk₅ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ rB1 → q ≠ frontier →
      y₅.regs q = y₄.regs q := fun q hq h₁ h₂ => by rw [k₅ q hq, g₅ q hq h₁ h₂]
  have y₅pg : y₅.regs pg = PG := by rw [kk₅ pg (zr 0) (by simp) (by simp), y₄pg]
  have y₅pbas : y₅.regs pbas = PB := by rw [kk₅ pbas (zr 14) (by simp) (by simp), y₄pbas]
  have y₅beta : y₅.regs beta = radix w := by rw [kk₅ beta (zr 2) (by simp) (by simp), y₄beta]
  have y₅half : y₅.regs half = w / 2 := by rw [kk₅ half (zr 3) (by simp) (by simp), y₄half]
  wram_exec [hPPr, hF₅, y₅pg, y₅pbas, y₅beta, y₅half]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  have f₁ : x₆.regs (bSB CH BSC (SectionBasisW.pg CH)) = PG := by subst hx₆; wram_simp
  have f₂ : x₆.regs (bSB CH BSC (SectionBasisW.pb CH)) = PB := by subst hx₆; wram_simp
  have f₃ : x₆.regs (bSB CH BSC (SectionBasisW.pw CH)) = PPr := by subst hx₆; wram_simp
  have f₄ : x₆.regs (bSB CH BSC (SectionBasisW.beta CH)) = radix w := by subst hx₆; wram_simp
  have f₅ : x₆.regs (bSB CH BSC (SectionBasisW.half CH)) = w / 2 := by subst hx₆; wram_simp
  have f₆ : x₆.regs (bSB CH BSC (SectionBasisW.frontier CH)) = F₅ := by subst hx₆; wram_simp
  have g₆ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ pP → q ≠ frontier →
      x₆.regs q = y₅.regs q := by
    intro q hq h₁ h₂
    have m₁ := bSB_ne CH BSC (SectionBasisW.pg CH) hq
    have m₂ := bSB_ne CH BSC (SectionBasisW.pb CH) hq
    have m₃ := bSB_ne CH BSC (SectionBasisW.pw CH) hq
    have m₄ := bSB_ne CH BSC (SectionBasisW.beta CH) hq
    have m₅ := bSB_ne CH BSC (SectionBasisW.half CH) hq
    have m₆ := bSB_ne CH BSC (SectionBasisW.frontier CH) hq
    subst hx₆; wram_simp
  have hG₆ : MatAt w x₆.mem PG G F₅ := by
    rw [em₆]; exact RatVec.matAt_mono (hG.mono_mem hmx₅) (by omega)
  have hB₆ : VecListAt w x₆.mem PB (List.ofFn T.basis).get F₅ := by
    rw [em₆]
    exact SpanBasisW.vecListAt_ofFn (Proj.vecListAt_mono (hTb.mono_mem hmx₅) (by omega))
  have hP₆ : VecListAt w x₆.mem PPr (p1 BS (LatticeCoW.hermiteOf O) G T).get F₅ := by
    rw [em₆]; exact hV₅
  wram_call (SectionBasisW.exec_rename CH (bSB CH BSC) iSB hw x₆ (G := G)
    (B := List.ofFn T.basis) (W := p1 BS (LatticeCoW.hermiteOf O) G T) (f := F₅)
    (H := htB G T (p1 BS (LatticeCoW.hermiteOf O) G T)) f₄ f₅ f₆
    (by rw [f₁]; exact hG₆) (by rw [f₂]; exact hB₆) (by rw [f₃]; exact hP₆)
    (fun i j => (ht_le_matHt G i j).trans (le_max_left _ _))
    (fun b hb j => (ht_le_listHt hb j).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun v hv j => (ht_le_listHt hv j).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (hfit.of_le (by omega)))
    with y₆ ⟨hV₆, hlo₆, hhi₆, hmem₆, -, -, -, -, -, hout₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs (bSB CH BSC (SectionBasisW.frontier CH)) = F := ⟨_, rfl⟩
  obtain ⟨RB2, hRB2⟩ : ∃ p, y₆.regs (bSB CH BSC (SectionBasisW.res CH)) = p := ⟨_, rfl⟩
  rw [hF₆, hRB2] at hV₆
  rw [hF₆] at hlo₆ hhi₆
  have k₆ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → y₆.regs q = x₆.regs q :=
    fun q hq => hout₆ q fun j => bSB_ne CH BSC j hq
  have hm₆ : ∀ a < F₅, y₆.mem a = y₅.mem a := fun a ha => by rw [hmem₆ a ha, em₆]
  have hmx₆ : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by rw [hm₆ a (by omega), hmx₅ a ha]
  -- the outputs
  have kk₆ : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ pP → q ≠ frontier →
      y₆.regs q = y₅.regs q := fun q hq h₁ h₂ => by rw [k₆ q hq, g₆ q hq h₁ h₂]
  have y₆rso : y₆.regs rso = RSO := by
    rw [kk₆ rso (zr 5) (by simp) (by simp), kk₅ rso (zr 5) (by simp) (by simp),
      kk₄ rso (zr 5) (by simp) (by simp), k₃ rso (zr 5)]
    subst hx₃; wram_simp
  have y₆rB1 : y₆.regs rB1 = RB1 := by
    rw [kk₆ rB1 (zr 6) (by simp) (by simp), k₅ rB1 (zr 6)]
    subst hx₅; wram_simp
  have hOut : BSOutAt w y₆.mem RSO (T.splitOut BS G) F₆ := by
    refine BSOutAt.mono (BSOutAt.mono_mem hO₂ fun a ha => ?_) (by omega)
    rw [hm₆ a (by omega), hm₅ a (by omega), hm₄ a (by omega), hm₃ a ha]
  have hB1 : VecListAt w y₆.mem RB1 (T.splitB₁ BS (LatticeCoW.hermiteOf O) G).get F₆ := by
    refine Proj.vecListAt_mono (VecListAt.mono_mem hV₄ fun a ha => ?_) (by omega)
    rw [hm₆ a (by omega), hm₅ a ha]
  have kx : ∀ q : Fin (zone CH BSC + 32), zone CH BSC ≤ q.val → q ≠ pP → q ≠ frontier →
      q ≠ rB1 → q ≠ pW1 → q ≠ rso → q ≠ t → q ≠ pS → q ≠ gram → y₆.regs q = x₁.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
      rw [kk₆ q hq h₁ h₂, kk₅ q hq h₃ h₂, kk₄ q hq h₄ h₂, kk₃ q hq h₅ h₂ h₆ h₇ h₈]
  wram_exec [hRB2, hF₆]
  refine ⟨⟨?_, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx₆ a ha, fun q hq => ?_⟩
  · wram_simp; rw [y₆rso]; exact hOut
  · wram_simp; rw [y₆rB1]; exact hB1
  · wram_simp; exact hV₆
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · wram_simp
      rw [kx pg (zr 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), x₁pg, hPG]
    · wram_simp
      rw [kx pt (zr 1) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), x₁pt, hPT]
    · wram_simp
      rw [kx beta (zr 2) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), x₁beta, hbeta]
    · wram_simp
      rw [kx half (zr 3) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), x₁half, hhalf]

end FrameSplitW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
