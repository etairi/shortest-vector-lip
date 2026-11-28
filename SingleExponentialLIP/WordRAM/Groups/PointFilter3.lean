import SingleExponentialLIP.WordRAM.Groups.PointFilter2
import SingleExponentialLIP.WordRAM.Groups.Lemma10Exec

/-!
# Corollary 1 (filtering by point records) on the word RAM, part 3

The point filter of Corollary 1 on the word RAM, assembled from parts 1 and 2:

* **stages A–G** (`stA_exec` … `stG_exec`) and the program `vprogram MC CLC L10`, which refines
  `pointFilterF` exactly when `(C.gram G).PosDef` and the generators are isometries (`vexec`,
  bound `vtime`; hypotheses of Lemma 10 `HalasiMaroti`, `GuralnickKantor`, `RobinsonBound`):
  coordinates of `X` in `C.src` and of `Y` in `C.rep` (`CoordRecsW`), `Q = C.gram G` and its rows,
  the generators with inverses, Lemma 10 (the cited code `L10 : Lemma10Code`), the identity, the
  transversal loop (`HitsW`) and the union step (`AsmW`);
* **the guard on the word RAM** (`GuardW`): the rank of `C.src` (`GuardRankW`) and, for each
  generator, `gᵀ Q g = Q` (`IsoTestW`: `ColsOfIntW`, `GramTableW`, `MatEqW`; loop `GensTestW`);
* **the total program** `tprogram MC CLC L10` (the guard, then `vprogram` or the record `none`),
  which refines `guardedPF (pointFilterOf …)` on every represented input (`texec`, bound
  `ttime`); the instances `pointFilterCodeV` (`PointFilterCodeV (pointFilterOf …)`) and
  `pointFilterCodeOf` (`ShellCoW.PointFilterCode (guardedPF (pointFilterOf …))`), whose programs
  depend only on the cited codes (`pointFilterCodeOf_code`, `rfl`);
* the Lemma 10 code of `Lemma10W` as a `Lemma10Code` (`lemma10Code`) and the point filter from the
  cited codes alone (`pointFilterCodeOfCodes`).

Allocation discipline: every stage allocates at the frontier and leaves the memory below its
starting frontier unchanged; cells reserved before a cited call are filled with the sentinel
`2^w - 1`, which no representation reads, so outputs of cited codes that share cells below their
frontier are never overwritten.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm TupleTransporterW PointFilterF Heights CoordRecsF

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
  {L10 : Lemma10Code M P16 O15 O11 O6 OL}

/-! ### The point filter on the word RAM: registers and programs -/

/-- The size of the bank of the called programs. -/
abbrev bankSize (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) : ℕ :=
  L10.r + JTransW.bk MC CLC + MC.r + 400

/-- Input: a pointer to `G` (`MatAt`; preserved). -/
abbrev pg : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 0, by omega⟩
/-- Input: a pointer to `G'` (`MatAt`; preserved). -/
abbrev pg' : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 1, by omega⟩
/-- Input: a pointer to the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 2, by omega⟩
/-- Input: a pointer to the source records `X` (preserved). -/
abbrev px : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 3, by omega⟩
/-- Input: a pointer to the target records `Y` (preserved). -/
abbrev py : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 7, by omega⟩
/-- Output: the address of the result (`OptRepGensAt`). -/
abbrev res : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 8, by omega⟩
/-- The rank `C.d`. -/
abbrev dd : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 9, by omega⟩
/-- The address of `C.src` (`VecListAt`). -/
abbrev psrc : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 10, by omega⟩
/-- The address of `C.rep` (`VecListAt`). -/
abbrev prep : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 11, by omega⟩
/-- The address of `C.gens` (`GLListAt`). -/
abbrev pgens : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 12, by omega⟩
/-- The flag of the coordinates of `X`. -/
abbrev okX : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 13, by omega⟩
/-- The address of `X₀`. -/
abbrev pX0 : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 14, by omega⟩
/-- The flag of the coordinates of `Y`. -/
abbrev okY : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 15, by omega⟩
/-- The address of `Y₀`. -/
abbrev pY0 : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 16, by omega⟩
/-- The address of `Q = C.gram G` (`MatAt`). -/
abbrev pQm : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 17, by omega⟩
/-- The address of the rows of `Q` (`VecListAt`). -/
abbrev pQ : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 18, by omega⟩
/-- The address of `C.gens` with inverses (`GLPairListAt`). -/
abbrev pS2 : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 19, by omega⟩
/-- The degree `m` of Lemma 10. -/
abbrev mm : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 20, by omega⟩
/-- The generators of `J` (`GLListAt`). -/
abbrev pJl : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 21, by omega⟩
/-- The generators of `J` with inverses (`GLPairListAt`). -/
abbrev pJp : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 22, by omega⟩
/-- The permutations of Lemma 10 (`PermListAt`). -/
abbrev pP : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 23, by omega⟩
/-- The transversal (`GLPairListAt`). -/
abbrev pT : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 24, by omega⟩
/-- The identity with its inverse (`GLPairAt`). -/
abbrev pOne : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 25, by omega⟩
/-- The number of pairs. -/
abbrev nh : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 26, by omega⟩
/-- The first product. -/
abbrev pv : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 27, by omega⟩
/-- The generators of `J_X` of the first pair. -/
abbrev pH : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 28, by omega⟩
/-- The chain of the products. -/
abbrev pch : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 29, by omega⟩
/-- Constant one. -/
abbrev one : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 30, by omega⟩
/-- Constant two. -/
abbrev two : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 31, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 32, by omega⟩
/-- Scratch. -/
abbrev t : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨L10.r + JTransW.bk MC CLC + MC.r + 400 + 33, by omega⟩

/-- The low bank (`Fin.castLE`) for a called program with at most `bankSize` registers. -/
abbrev lowBank (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) {k : ℕ} (hk : k ≤ L10.r + JTransW.bk MC CLC + MC.r + 400) :
    Fin k → Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := natBank (by omega)

/-- Bank register `CoordRecsW.pb`. -/
abbrev crPb : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨124, by omega⟩
/-- Bank register `CoordRecsW.px`. -/
abbrev crPx : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨125, by omega⟩
/-- Bank register `CoordRecsW.beta`. -/
abbrev crBeta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨126, by omega⟩
/-- Bank register `CoordRecsW.half`. -/
abbrev crHalf : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨127, by omega⟩
/-- Bank register `CoordRecsW.frontier`. -/
abbrev crFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨128, by omega⟩
/-- Bank register `CoordRecsW.res`. -/
abbrev crRes : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨129, by omega⟩
/-- Bank register `CoordRecsW.ok`. -/
abbrev crOk : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨130, by omega⟩

/-- Read the coset and compute the coordinates of `X` in `C.src` (`CoordRecsW`). -/
def stA (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  one ← #1; two ← #2; zero ← #0;
  dd ← *pc; t ← pc + one; psrc ← *t; t ← t + one; prep ← *t; t ← t + one; pgens ← *t;
  crPb ← psrc; crPx ← px; crBeta ← beta; crHalf ← half; crFr ← frontier;
  ⟪CoordRecsW.program.rename (lowBank MC CLC L10 (k := 150) (by omega))⟫;
  okX ← crOk; pX0 ← crRes; frontier ← crFr ]


/-- The height parameter of the coordinates of `X` in `C.src`. -/
def bX {n n' : ℕ} (C : CosetF n n') (X : List (Record n)) : ℕ := max (famBits C.src) (recBits X)

/-- The height parameter of the coordinates of `Y` in `C.rep`. -/
def bY {n n' : ℕ} (C : CosetF n n') (Y : List (Record n')) : ℕ := max (famBits C.rep) (recBits Y)

/-- The own registers below `9` (the inputs, `beta`, `half`, and `res`) other than the frontier. -/
def Inputs (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448)) :
    Prop :=
  L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val ∧
    r.val < L10.r + JTransW.bk MC CLC + MC.r + 400 + 9 ∧ r ≠ frontier

set_option maxHeartbeats 4000000 in
/-- **Stage A**: the constants, the fields of the coset `C`, and the coordinates `X₀` of `X` in
`C.src` (`CoordRecsW`). -/
theorem stA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448))
    {n n' f : ℕ} {C : CosetF n n'} {X : List (Record n)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hX : ShellCoW.RecordListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + CoordRecsW.alloc n C.d (bX C X) X.length (tupMax X))) :
    ∃ y, ExecWithin w (stA MC CLC L10) x y
        (CoordRecsW.time n C.d (bX C X) X.length (tupMax X) + 20) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs dd = C.d ∧
      VecListAt w y.mem (y.regs psrc) C.src f ∧ VecListAt w y.mem (y.regs prep) C.rep f ∧
      GLListAt w y.mem (y.regs pgens) C.gens f ∧
      y.regs okX ≤ 1 ∧ (y.regs okX = 1 ↔ (coordRecords C.src X).isSome) ∧
      (∀ X₀, coordRecords C.src X = some X₀ →
        ShellCoW.RecordListAt w y.mem (y.regs pX0) X₀ (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + CoordRecsW.alloc n C.d (bX C X) X.length (tupMax X) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r, Inputs MC CLC L10 r → y.regs r = x.regs r := by
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  have hC' := hC
  rw [hPC] at hC'
  obtain ⟨hC4, hCd, hCs, hCr, hCg⟩ := hC'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have fPC1 : Fits w (PC + 1) := hfit.of_le (by omega)
  have fPC2 : Fits w (PC + 1 + 1) := hfit.of_le (by omega)
  have fPC3 : Fits w (PC + 1 + 1 + 1) := hfit.of_le (by omega)
  have e2 : PC + 1 + 1 = PC + 2 := by omega
  have e3 : PC + 1 + 1 + 1 = PC + 3 := by omega
  unfold stA
  wram_exec [hPC, hCd, e2, e3]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ one → r ≠ two → r ≠ zero → r ≠ dd →
      r ≠ t → r ≠ psrc → r ≠ prep → r ≠ pgens → y₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have n₁ : r ≠ crPb := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 124; omega)
    have n₂ : r ≠ crPx := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 125; omega)
    have n₃ : r ≠ crBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 126; omega)
    have n₄ : r ≠ crHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 127; omega)
    have n₅ : r ≠ crFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 128; omega)
    subst hy₁; wram_simp
  have hBb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ bX C X ∧ (C.src k l).den ≤ 2 ^ bX C X :=
    fun k l => num_den_le_of_ratBits_le ((ratBits_le_famBits C.src k l).trans (le_max_left _ _))
  have hXb : ∀ r ∈ X, ∀ v ∈ r.2, ∀ l, (v l).num.natAbs ≤ 2 ^ bX C X ∧ (v l).den ≤ 2 ^ bX C X :=
    fun r hr v hv l => num_den_le_of_ratBits_le ((ratBits_le_recBits hr hv l).trans
      (le_max_right _ _))
  wram_call (CoordRecsW.exec hw (y₁.comap (lowBank MC CLC L10 (k := 150) (by omega)))
      (n := n) (d := C.d) (f := f) (b := bX C X) (K := tupMax X) (B := C.src) (X := X)
      (by show y₁.regs crBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs crHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs crFr = f; subst hy₁; wram_simp [hf])
      (by show VecListAt w y₁.mem (y₁.regs crPb) C.src f
          rw [em₁]; subst hy₁; wram_simp; exact hCs)
      (by show ShellCoW.RecordListAt w y₁.mem (y₁.regs crPx) X f
          rw [em₁]; subst hy₁; wram_simp; exact hX)
      hBb hXb (fun r hr => length_le_tupMax hr) hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hok₂, hiff₂, hrec₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂v : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = y₁.regs r := k₂
  wram_exec
  refine ⟨by wram_simp; rw [y₂v one (by simp)]; subst hy₁; wram_simp,
    by wram_simp; rw [y₂v two (by simp)]; subst hy₁; wram_simp,
    by wram_simp; rw [y₂v zero (by simp)]; subst hy₁; wram_simp,
    by wram_simp; rw [y₂v dd (by simp)]; subst hy₁; wram_simp,
    ?_, ?_, ?_, by wram_simp; exact hok₂, by wram_simp; exact hiff₂,
    fun X₀ hX₀ => by wram_simp; exact hrec₂ X₀ hX₀, by wram_simp; exact hlo₂,
    by wram_simp; exact hhi₂, fun c hc => by wram_simp; exact m₂ c hc,
    fun r ⟨hr₁, hr₂, hr₃⟩ => ?_⟩
  · wram_simp
    rw [y₂v psrc (by simp)]
    subst hy₁; wram_simp
    exact hCs.mono_mem m₂
  · wram_simp
    rw [y₂v prep (by simp)]
    subst hy₁; wram_simp
    exact hCr.mono_mem m₂
  · wram_simp
    rw [y₂v pgens (by simp)]
    subst hy₁; wram_simp
    exact hCg.mono_mem m₂
  · have n₁ : r ≠ okX := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ pX0 := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [y₂v r hr₁, g₁ r hr₁ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]


/-- The coordinates of `Y` in `C.rep` (`CoordRecsW`). -/
def stB (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  crPb ← prep; crPx ← py; crBeta ← beta; crHalf ← half; crFr ← frontier;
  ⟪CoordRecsW.program.rename (lowBank MC CLC L10 (k := 150) (by omega))⟫;
  okY ← crOk; pY0 ← crRes; frontier ← crFr ]

/-- The result `none`: `[0, _]` at the frontier. -/
def noneRec (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  res ← frontier; *res ← zero; frontier ← res + two ]

set_option maxHeartbeats 4000000 in
/-- **Stage B**: the coordinates `Y₀` of `Y` in `C.rep` (`CoordRecsW`). -/
theorem stB_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448))
    {n n' F : ℕ} {C : CosetF n n'} {Y : List (Record n')}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hrep : VecListAt w x.mem (x.regs prep) C.rep F)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs py) Y F)
    (hfit : Fits w (F + CoordRecsW.alloc n' C.d (bY C Y) Y.length (tupMax Y))) :
    ∃ y, ExecWithin w (stB MC CLC L10) x y
        (CoordRecsW.time n' C.d (bY C Y) Y.length (tupMax Y) + 10) ∧
      y.regs okY ≤ 1 ∧ (y.regs okY = 1 ↔ (coordRecords C.rep Y).isSome) ∧
      (∀ Y₀, coordRecords C.rep Y = some Y₀ →
        ShellCoW.RecordListAt w y.mem (y.regs pY0) Y₀ (y.regs frontier)) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + CoordRecsW.alloc n' C.d (bY C Y) Y.length (tupMax Y) ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
        L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ okY → r ≠ pY0 → r ≠ frontier →
        y.regs r = x.regs r := by
  unfold stB
  wram_exec [hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ crPb := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 124; omega)
    have n₂ : r ≠ crPx := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 125; omega)
    have n₃ : r ≠ crBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 126; omega)
    have n₄ : r ≠ crHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 127; omega)
    have n₅ : r ≠ crFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 128; omega)
    subst hy₁; wram_simp
  have hBb : ∀ k l, (C.rep k l).num.natAbs ≤ 2 ^ bY C Y ∧ (C.rep k l).den ≤ 2 ^ bY C Y :=
    fun k l => num_den_le_of_ratBits_le ((ratBits_le_famBits C.rep k l).trans (le_max_left _ _))
  have hYb : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ l, (v l).num.natAbs ≤ 2 ^ bY C Y ∧ (v l).den ≤ 2 ^ bY C Y :=
    fun r hr v hv l => num_den_le_of_ratBits_le ((ratBits_le_recBits hr hv l).trans
      (le_max_right _ _))
  wram_call (CoordRecsW.exec hw (y₁.comap (lowBank MC CLC L10 (k := 150) (by omega)))
      (n := n') (d := C.d) (f := F) (b := bY C Y) (K := tupMax Y) (B := C.rep) (X := Y)
      (by show y₁.regs crBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs crHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs crFr = F; subst hy₁; wram_simp [hF])
      (by show VecListAt w y₁.mem (y₁.regs crPb) C.rep F
          rw [em₁]; subst hy₁; wram_simp; exact hrep)
      (by show ShellCoW.RecordListAt w y₁.mem (y₁.regs crPx) Y F
          rw [em₁]; subst hy₁; wram_simp; exact hY)
      hBb hYb (fun r hr => length_le_tupMax hr) hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hok₂, hiff₂, hrec₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ (by omega))
  wram_exec
  refine ⟨by wram_simp; exact hok₂, by wram_simp; exact hiff₂,
    fun Y₀ hY₀ => by wram_simp; exact hrec₂ Y₀ hY₀, by wram_simp; exact hlo₂,
    by wram_simp; exact hhi₂, fun c hc => by wram_simp; rw [hmem₂ c hc, em₁],
    fun r hr h₁ h₂ h₃ => by wram_simp; rw [k₂ r hr, g₁ r hr]⟩

/-- **The result `none`.** -/
theorem noneRec_exec {w : ℕ} (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448)) {F : ℕ}
    (hF : x.regs frontier = F) (hzero : x.regs zero = 0) (htwo : x.regs two = 2)
    (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (noneRec MC CLC L10) x y 3 ∧ y.regs res = F ∧ y.mem F = 0 ∧
      y.regs frontier = F + 2 ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r, r ≠ res → r ≠ frontier → y.regs r = x.regs r := by
  unfold noneRec
  wram_exec [hF, hzero, htwo]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun c hc => by wram_simp,
    fun r h₁ h₂ => by wram_simp⟩


/-- Bank register `GramW.pG`. -/
abbrev gPG : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨127, by omega⟩
/-- Bank register `GramW.pc`. -/
abbrev gPc : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨128, by omega⟩
/-- Bank register `GramW.beta`. -/
abbrev gBeta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨129, by omega⟩
/-- Bank register `GramW.half`. -/
abbrev gHalf : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨130, by omega⟩
/-- Bank register `GramW.frontier`. -/
abbrev gFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨131, by omega⟩
/-- Bank register `GramW.res`. -/
abbrev gRes : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨132, by omega⟩
/-- Bank register `RowsW.pm`. -/
abbrev rPm : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨0, by omega⟩
/-- Bank register `RowsW.frontier`. -/
abbrev rFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨1, by omega⟩
/-- Bank register `RowsW.res`. -/
abbrev rRes : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨2, by omega⟩
/-- Bank register `GLPairsOfW.pl`. -/
abbrev pPl : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨164, by omega⟩
/-- Bank register `GLPairsOfW.beta`. -/
abbrev pBeta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨165, by omega⟩
/-- Bank register `GLPairsOfW.half`. -/
abbrev pHalf : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨166, by omega⟩
/-- Bank register `GLPairsOfW.frontier`. -/
abbrev pFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨167, by omega⟩
/-- Bank register `GLPairsOfW.res`. -/
abbrev pRes : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨168, by omega⟩

/-- The Gram matrix `Q = C.gram G` (`GramW`), its rows (`RowsW`), and the generators of `C` with
inverses (`GLPairsOfW`). -/
def stC (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  gPG ← pg; gPc ← pc; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪GramW.program.rename (lowBank MC CLC L10 (k := 134) (by omega))⟫; pQm ← gRes; frontier ← gFr;
  rPm ← pQm; rFr ← frontier; ⟪RowsW.program.rename (lowBank MC CLC L10 (k := 16) (by omega))⟫;
  pQ ← rRes; frontier ← rFr;
  pPl ← pgens; pBeta ← beta; pHalf ← half; pFr ← frontier;
  ⟪RadicalRemovalW.GLPairsOfW.program.rename (lowBank MC CLC L10 (k := 178) (by omega))⟫;
  pS2 ← pRes; frontier ← pFr ]

/-- The height parameter of `GramW`: the entries of `G` and of `C.src`. -/
def βG {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : ℕ :=
  max (matBits G) (famBits C.src)

/-- The bit bound of the entries of the generators. -/
def gensB {n n' : ℕ} (C : CosetF n n') : ℕ := lmax (C.gens.map fun g => intMatBits g.1)

/-- The instruction bound of stage C. -/
def timeC {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : ℕ :=
  GramW.time n C.d (βG G C) + RowsW.time C.d C.d +
    RadicalRemovalW.GLPairsOfW.time C.gens.length C.d (gensB C) + 30

/-- The cells allocated by stage C. -/
def allocC {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : ℕ :=
  GramW.alloc n C.d (βG G C) + RowsW.alloc C.d C.d +
    RadicalRemovalW.GLPairsOfW.alloc C.gens.length C.d (gensB C)

/-- The entries of an integer matrix are bounded by `2 ^ intMatBits`. -/
theorem natAbs_le_two_pow_intMatBits {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    (A i j).natAbs ≤ 2 ^ intMatBits A := by
  have h := num_le_two_pow_ratBits ((A i j : ℤ) : ℚ)
  rw [Rat.num_intCast] at h
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (ratBits_le_intMatBits A i j))

/-- The entries of the generators of `C` are bounded by `2 ^ gensB C`. -/
theorem gens_natAbs_le {n n' : ℕ} (C : CosetF n n') :
    ∀ g ∈ C.gens, ∀ i j, (g.1 i j).natAbs ≤ 2 ^ gensB C := by
  intro g hg i j
  have h₁ := natAbs_le_two_pow_intMatBits g.1 i j
  have h₂ : intMatBits g.1 ≤ gensB C :=
    le_lmax (List.mem_map_of_mem (f := fun g : GL (Fin C.d) ℤ => intMatBits g.1) hg)
  exact h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)

set_option maxHeartbeats 4000000 in
/-- **Stage C**: `Q = C.gram G` (`MatAt`, `GramW`), its rows (`VecListAt`, `RowsW`), and the
generators of `C` with inverses (`GLPairListAt`, `GLPairsOfW`). -/
theorem stC_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448))
    {n n' F : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {C : CosetF n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hG : MatAt w x.mem (x.regs pg) G F) (hC : CosetAt w x.mem (x.regs pc) C F)
    (hgens : GLListAt w x.mem (x.regs pgens) C.gens F)
    (hfit : Fits w (F + allocC G C)) :
    ∃ y, ExecWithin w (stC MC CLC L10) x y (timeC G C) ∧
      MatAt w y.mem (y.regs pQm) (C.gram G) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs pQ) (C.gram G) (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs pS2) C.gens (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + allocC G C ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
        L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ pQm → r ≠ pQ → r ≠ pS2 →
        r ≠ frontier → y.regs r = x.regs r := by
  have hal : allocC G C = GramW.alloc n C.d (βG G C) + RowsW.alloc C.d C.d +
      RadicalRemovalW.GLPairsOfW.alloc C.gens.length C.d (gensB C) := rfl
  unfold stC
  wram_exec [hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ gPG := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 127; omega)
    have n₂ : r ≠ gPc := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 128; omega)
    have n₃ : r ≠ gBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 129; omega)
    have n₄ : r ≠ gHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 130; omega)
    have n₅ : r ≠ gFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 131; omega)
    subst hy₁; wram_simp
  wram_call (GramW.exec hw (y₁.comap (lowBank MC CLC L10 (k := 134) (by omega))) (G := G) (C := C)
      (f := F) (β := βG G C)
      (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs gHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs gFr = F; subst hy₁; wram_simp [hF])
      (by show MatAt w y₁.mem (y₁.regs gPG) G F
          rw [em₁]; subst hy₁; wram_simp; exact hG)
      (by show CosetAt w y₁.mem (y₁.regs gPc) C F
          rw [em₁]; subst hy₁; wram_simp; exact hC)
      (fun i j => (ratBits_le_matBits G i j).trans (le_max_left _ _))
      (fun k i => (ratBits_le_famBits C.src k i).trans (le_max_right _ _))
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hQ₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs gFr = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs gRes = F := hres₂
  have hQ₂' : MatAt w y₂.mem F (C.gram G) F₂ := by rw [← hF₂]; exact hQ₂
  have hhi₂' : F₂ ≤ F + GramW.alloc n C.d (βG G C) := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F < F₂ := by have := hQ₂'.1; omega
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hout₂ r (natBank_ne _ (by omega)), g₁ r hr]
  have m₂ : ∀ c < F, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  wram_exec [hres₂', hF₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (RowsW.exec hw (y₃.comap (lowBank MC CLC L10 (k := 16) (by omega)))
      (A := C.gram G) (f := F₂)
      (by show y₃.regs rFr = F₂; subst hy₃; wram_simp)
      (by show MatAt w y₃.mem (y₃.regs rPm) (C.gram G) F₂
          rw [em₃]; subst hy₃; wram_simp; exact hQ₂')
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hV₄, hfr₄, hmem₄, -⟩, hout₄⟩
  have hres₄' : y₄.regs rRes = F₂ := hres₄
  have hfr₄' : y₄.regs rFr = F₂ + RowsW.alloc C.d C.d := hfr₄
  have hV₄' : VecListAt w y₄.mem F₂ (C.gram G) (F₂ + RowsW.alloc C.d C.d) := by
    rw [← hfr₄']; exact hV₄
  have k₄ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₄.regs r = y₃.regs r :=
    fun r hr => hout₄ r (natBank_ne _ (by omega))
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have y₄pgens : y₄.regs pgens = x.regs pgens := by
    rw [k₄ pgens (by simp)]; subst hy₃; wram_simp; exact k₂ pgens (by simp)
  have y₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by simp)]; subst hy₃; wram_simp; rw [k₂ beta (by simp), hbeta]
  have y₄half : y₄.regs half = w / 2 := by
    rw [k₄ half (by simp)]; subst hy₃; wram_simp; rw [k₂ half (by simp), hhalf]
  wram_exec [hres₄', hfr₄', y₄pgens, y₄beta, y₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hb := gens_natAbs_le C
  have m₂₄ : ∀ c < F, y₄.mem c = x.mem c := fun c hc => by rw [m₄ c (by omega), m₂ c hc]
  wram_call (RadicalRemovalW.GLPairsOfW.exec hw (y₅.comap (lowBank MC CLC L10 (k := 178) (by omega)))
      (d := C.d) (b := gensB C) (f := F₂ + RowsW.alloc C.d C.d) (S := C.gens)
      (by show y₅.regs pFr = F₂ + RowsW.alloc C.d C.d; subst hy₅; wram_simp)
      (by show y₅.regs pBeta = radix w; subst hy₅; wram_simp)
      (by show y₅.regs pHalf = w / 2; subst hy₅; wram_simp)
      (by show GLListAt w y₅.mem (y₅.regs pPl) C.gens (F₂ + RowsW.alloc C.d C.d)
          rw [em₅]; subst hy₅; wram_simp
          exact (hgens.mono_mem m₂₄).mono (by omega))
      hb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hS₆, hlo₆, hhi₆, hmem₆, -, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs pFr = v := ⟨_, rfl⟩
  have hres₆' : y₆.regs pRes = F₂ + RowsW.alloc C.d C.d := hres₆
  have hS₆' : GLPairListAt w y₆.mem (F₂ + RowsW.alloc C.d C.d) C.gens F₆ := by
    rw [← hF₆]; exact hS₆
  have hlo₆' : F₂ + RowsW.alloc C.d C.d + 1 + C.gens.length ≤ F₆ := by rw [← hF₆]; exact hlo₆
  have hhi₆' : F₆ ≤ F₂ + RowsW.alloc C.d C.d +
      RadicalRemovalW.GLPairsOfW.alloc C.gens.length C.d (gensB C) := by rw [← hF₆]; exact hhi₆
  have k₆ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₆.regs r = y₅.regs r :=
    fun r hr => hout₆ r (natBank_ne _ (by omega))
  have m₆ : ∀ c < F₂ + RowsW.alloc C.d C.d, y₆.mem c = y₄.mem c := fun c hc => by
    rw [hmem₆ c hc, em₅]
  wram_exec [hres₆', hF₆]
  refine ⟨by unfold timeC; omega, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [m₆ c (by omega), m₄ c (by omega), m₂ c hc],
    fun r hr h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp
    rw [k₆ pQm (by simp)]
    subst hy₅; wram_simp
    rw [k₄ pQm (by simp)]
    subst hy₃; wram_simp
    exact RatVec.matAt_mono (hQ₂'.mono_mem fun c hc => by rw [m₆ c (by omega), m₄ c hc])
      (by omega)
  · wram_simp
    rw [k₆ pQ (by simp)]
    subst hy₅; wram_simp
    exact Proj.vecListAt_mono (hV₄'.mono_mem fun c hc => by rw [m₆ c hc]) (by omega)
  · wram_simp
    exact hS₆'
  · have n₁ : r ≠ pPl := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 164; omega)
    have n₂ : r ≠ pBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 165; omega)
    have n₃ : r ≠ pHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 166; omega)
    have n₄ : r ≠ pFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 167; omega)
    have n₅ : r ≠ rPm := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 0; omega)
    have n₆ : r ≠ rFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 1; omega)
    wram_simp
    rw [k₆ r hr]
    subst hy₅; wram_simp
    rw [k₄ r hr]
    subst hy₃; wram_simp
    exact k₂ r hr


/-! #### Stage D: Lemma 10 -/

/-- The bank of the Lemma 10 code (`Fin.castLE`). -/
abbrev l10B (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Fin L10.r → Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := natBank (by omega)

/-- Bank register `L10.dd`. -/
abbrev lDd : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.dd
/-- Bank register `L10.pq`. -/
abbrev lPq : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.pq
/-- Bank register `L10.pl`. -/
abbrev lPl : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.pl
/-- Bank register `L10.ph`. -/
abbrev lPh : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.ph
/-- Bank register `L10.beta`. -/
abbrev lBeta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.beta
/-- Bank register `L10.half`. -/
abbrev lHalf : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.half
/-- Bank register `L10.frontier`. -/
abbrev lFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.frontier
/-- Bank register `L10.resM`. -/
abbrev lM : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.resM
/-- Bank register `L10.resGl`. -/
abbrev lGl : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.resGl
/-- Bank register `L10.resGp`. -/
abbrev lGp : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.resGp
/-- Bank register `L10.resP`. -/
abbrev lP : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.resP
/-- Bank register `L10.resT`. -/
abbrev lT : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := l10B MC CLC L10 L10.resT

/-- **Stage D**: Lemma 10 (the cited code `L10`) on the rows of `Q` and the generators of `C`
(with and without inverses); its results `m`, the generators of `J`, the permutations and the
transversal are copied to own registers. -/
def stD (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  lDd ← dd; lPq ← pQ; lPl ← pgens; lPh ← pS2; lBeta ← beta; lHalf ← half; lFr ← frontier;
  ⟪L10.code.rename (l10B MC CLC L10)⟫;
  mm ← lM; pJl ← lGl; pJp ← lGp; pP ← lP; pT ← lT; frontier ← lFr ]

/-- The input roles of a Lemma 10 code are distinct. -/
theorem l10_roles (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    L10.dd ≠ L10.pq ∧ L10.dd ≠ L10.pl ∧ L10.dd ≠ L10.ph ∧ L10.dd ≠ L10.beta ∧
      L10.dd ≠ L10.half ∧ L10.dd ≠ L10.frontier ∧ L10.pq ≠ L10.pl ∧ L10.pq ≠ L10.ph ∧
      L10.pq ≠ L10.beta ∧ L10.pq ≠ L10.half ∧ L10.pq ≠ L10.frontier ∧ L10.pl ≠ L10.ph ∧
      L10.pl ≠ L10.beta ∧ L10.pl ≠ L10.half ∧ L10.pl ≠ L10.frontier ∧ L10.ph ≠ L10.beta ∧
      L10.ph ≠ L10.half ∧ L10.ph ≠ L10.frontier ∧ L10.beta ≠ L10.half ∧
      L10.beta ≠ L10.frontier ∧ L10.half ≠ L10.frontier := by
  have hnd := L10.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, -⟩, ⟨n23, n24, n25, n26, n27, -⟩,
    ⟨n34, n35, n36, n37, -⟩, ⟨n45, n46, n47, -⟩, ⟨n56, n57, -⟩, ⟨n67, -⟩, -⟩ := hnd
  exact ⟨n12, n13, n14, n15, n16, n17, n23, n24, n25, n26, n27, n34, n35, n36, n37, n45, n46,
    n47, n56, n57, n67⟩

set_option maxHeartbeats 4000000 in
/-- **Stage D**: the cited Lemma 10 code on `Q` (rows at `pQ`) and `S` (at `pgens` and, with
inverses, at `pS2`), for a positive definite `Q` and `Q`-isometries `S`. -/
theorem stD_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448))
    {d F : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hd : x.regs dd = d) (hQ : VecListAt w x.mem (x.regs pQ) Q F)
    (hS : GLListAt w x.mem (x.regs pgens) S F) (hS2 : GLPairListAt w x.mem (x.regs pS2) S F)
    (hQpd : Q.PosDef) (hSQ : ∀ s ∈ S, IsQIsometry Q s) (hfit : Fits w (F + L10.time w Q S)) :
    ∃ y, ExecWithin w (stD MC CLC L10) x y (L10.time w Q S + 20) ∧
      y.regs mm = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m ∧
      GLListAt w y.mem (y.regs pJl) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs pJp) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).gens
        (y.regs frontier) ∧
      PermListAt w y.mem (y.regs pP) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).perms
        (y.regs frontier) ∧
      GLPairListAt w y.mem (y.regs pT) (Lemma10.lemma10F M P16 O15 O11 O6 OL S).T
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + L10.time w Q S ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
        L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ mm → r ≠ pJl → r ≠ pJp →
        r ≠ pP → r ≠ pT → r ≠ frontier → y.regs r = x.regs r := by
  obtain ⟨n12, n13, n14, n15, n16, n17, n23, n24, n25, n26, n27, n34, n35, n36, n37, n45, n46,
    n47, n56, n57, n67⟩ := l10_roles L10
  have inj : (l10B MC CLC L10).Injective := natBank_injective _
  have e12 : lPq (MC := MC) (CLC := CLC) (L10 := L10) ≠ lDd := inj.ne (Ne.symm n12)
  have e13 : lPl (MC := MC) (CLC := CLC) (L10 := L10) ≠ lDd := inj.ne (Ne.symm n13)
  have e14 : lPh (MC := MC) (CLC := CLC) (L10 := L10) ≠ lDd := inj.ne (Ne.symm n14)
  have e15 : lBeta (MC := MC) (CLC := CLC) (L10 := L10) ≠ lDd := inj.ne (Ne.symm n15)
  have e16 : lHalf (MC := MC) (CLC := CLC) (L10 := L10) ≠ lDd := inj.ne (Ne.symm n16)
  have e17 : lFr (MC := MC) (CLC := CLC) (L10 := L10) ≠ lDd := inj.ne (Ne.symm n17)
  have e23 : lPl (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPq := inj.ne (Ne.symm n23)
  have e24 : lPh (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPq := inj.ne (Ne.symm n24)
  have e25 : lBeta (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPq := inj.ne (Ne.symm n25)
  have e26 : lHalf (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPq := inj.ne (Ne.symm n26)
  have e27 : lFr (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPq := inj.ne (Ne.symm n27)
  have e34 : lPh (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPl := inj.ne (Ne.symm n34)
  have e35 : lBeta (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPl := inj.ne (Ne.symm n35)
  have e36 : lHalf (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPl := inj.ne (Ne.symm n36)
  have e37 : lFr (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPl := inj.ne (Ne.symm n37)
  have e45 : lBeta (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPh := inj.ne (Ne.symm n45)
  have e46 : lHalf (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPh := inj.ne (Ne.symm n46)
  have e47 : lFr (MC := MC) (CLC := CLC) (L10 := L10) ≠ lPh := inj.ne (Ne.symm n47)
  have e56 : lHalf (MC := MC) (CLC := CLC) (L10 := L10) ≠ lBeta := inj.ne (Ne.symm n56)
  have e57 : lFr (MC := MC) (CLC := CLC) (L10 := L10) ≠ lBeta := inj.ne (Ne.symm n57)
  have e67 : lFr (MC := MC) (CLC := CLC) (L10 := L10) ≠ lHalf := inj.ne (Ne.symm n67)
  have own : ∀ (i : Fin L10.r) (r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448)),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → l10B MC CLC L10 i ≠ r :=
    fun i r hr => natBank_ne _ (by omega) i
  unfold stD
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → x₁.regs r = x.regs r := by
    intro r hr
    have o₁ := own L10.dd r hr
    have o₂ := own L10.pq r hr
    have o₃ := own L10.pl r hr
    have o₄ := own L10.ph r hr
    have o₅ := own L10.beta r hr
    have o₆ := own L10.half r hr
    have o₇ := own L10.frontier r hr
    subst hx₁; wram_simp [Ne.symm o₁, Ne.symm o₂, Ne.symm o₃, Ne.symm o₄, Ne.symm o₅,
      Ne.symm o₆, Ne.symm o₇]
  obtain ⟨y₂, hy₂, ⟨hM₂, hGl₂, hGp₂, hP₂, hT₂⟩, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    L10.exec_rename inj x₁ (d := d) (f := F) (Q := Q) (S := S) hw
      (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [e56, e57, hbeta])
      (by show x₁.regs lHalf = w / 2; subst hx₁; wram_simp [e67, hhalf])
      (by show x₁.regs lFr = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs lDd = d
          subst hx₁; wram_simp [e12, e13, e14, e15, e16, e17, hd])
      (by show VecListAt w x₁.mem (x₁.regs lPq) Q F
          rw [em₁]; subst hx₁; wram_simp [e23, e24, e25, e26, e27]; exact hQ)
      (by show GLListAt w x₁.mem (x₁.regs lPl) S F
          rw [em₁]; subst hx₁; wram_simp [e34, e35, e36, e37]; exact hS)
      (by show GLPairListAt w x₁.mem (x₁.regs lPh) S F
          rw [em₁]; subst hx₁; wram_simp [e45, e46, e47]; exact hS2)
      hQpd hSQ hfit
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hframe₂ r fun i => own i r hr, g₁ r hr]
  have hM₂' : y₂.regs lM = (Lemma10.lemma10F M P16 O15 O11 O6 OL S).m := hM₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs lFr = v := ⟨_, rfl⟩
  have hF₂' : (y₂.comap (l10B MC CLC L10)).regs L10.frontier = F₂ := hF₂
  rw [hF₂'] at hGl₂ hGp₂ hP₂ hT₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + L10.time w Q S := by rw [← hF₂]; exact hhi₂
  wram_exec [hM₂', hF₂]
  refine ⟨by wram_simp, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hmem₂ c hc, em₁], fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · wram_simp; exact hGl₂
  · wram_simp; exact hGp₂
  · wram_simp; exact hP₂
  · wram_simp; exact hT₂
  · wram_simp; exact k₂ r hr


/-! #### Stage E: the identity -/

/-- Bank register `GLOneW.dd`. -/
abbrev oDd : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨0, by omega⟩
/-- Bank register `GLOneW.frontier`. -/
abbrev oFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨1, by omega⟩
/-- Bank register `GLOneW.res`. -/
abbrev oRes : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨2, by omega⟩

/-- **Stage E**: the identity of `GL_d(ℤ)` with its inverse (`GLOneW`). -/
def stE (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  oDd ← dd; oFr ← frontier;
  ⟪GLOneW.program.rename (lowBank MC CLC L10 (k := 16) (by omega))⟫;
  pOne ← oRes; frontier ← oFr ]

set_option maxHeartbeats 4000000 in
/-- **Stage E**: the identity with its inverse (`GLPairAt`) at the frontier. -/
theorem stE_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448))
    {d F : ℕ} (hd : x.regs dd = d) (hF : x.regs frontier = F)
    (hfit : Fits w (F + GLOneW.alloc d)) :
    ∃ y, ExecWithin w (stE MC CLC L10) x y (GLOneW.time d + 10) ∧
      GLPairAt w y.mem (y.regs pOne) (1 : GL (Fin d) ℤ) (y.regs frontier) ∧
      y.regs frontier = F + GLOneW.alloc d ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
        L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ pOne → r ≠ frontier →
        y.regs r = x.regs r := by
  unfold stE
  wram_exec [hd, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ oDd := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 0; omega)
    have n₂ : r ≠ oFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 1; omega)
    subst hx₁; wram_simp
  wram_call (GLOneW.exec hw (x₁.comap (lowBank MC CLC L10 (k := 16) (by omega))) (dim := d)
      (f := F) (by show x₁.regs oDd = d; subst hx₁; wram_simp)
      (by show x₁.regs oFr = F; subst hx₁; wram_simp) hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hone₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs oRes = F := hres₂
  have hfr₂' : y₂.regs oFr = F + GLOneW.alloc d := hfr₂
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hout₂ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₂', hfr₂']
  refine ⟨?_, by wram_simp, fun c hc => by wram_simp; rw [hmem₂ c hc, em₁],
    fun r hr h₁ h₂ => by wram_simp; exact k₂ r hr⟩
  wram_simp
  exact hone₂ _ fun c _ _ => rfl

/-! #### Stage F: the transversal loop -/

/-- Bank register `HitsW.pq`. -/
abbrev hPq : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 0, by omega⟩
/-- Bank register `HitsW.pone`. -/
abbrev hPone : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 1, by omega⟩
/-- Bank register `HitsW.ph`. -/
abbrev hPh : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 2, by omega⟩
/-- Bank register `HitsW.pl`. -/
abbrev hPl : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 3, by omega⟩
/-- Bank register `HitsW.pp`. -/
abbrev hPp : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 4, by omega⟩
/-- Bank register `HitsW.mm`. -/
abbrev hMm : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 5, by omega⟩
/-- Bank register `HitsW.dd`. -/
abbrev hDd : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 6, by omega⟩
/-- Bank register `HitsW.pX`. -/
abbrev hPX : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 7, by omega⟩
/-- Bank register `HitsW.pY`. -/
abbrev hPY : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 8, by omega⟩
/-- Bank register `HitsW.pT`. -/
abbrev hPT : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 9, by omega⟩
/-- Bank register `HitsW.beta`. -/
abbrev hBeta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 10, by omega⟩
/-- Bank register `HitsW.half`. -/
abbrev hHalf : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 11, by omega⟩
/-- Bank register `HitsW.frontier`. -/
abbrev hFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 12, by omega⟩
/-- Bank register `HitsW.nh`. -/
abbrev hNh : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 17, by omega⟩
/-- Bank register `HitsW.pv`. -/
abbrev hPv : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 18, by omega⟩
/-- Bank register `HitsW.pH`. -/
abbrev hPH : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 19, by omega⟩
/-- Bank register `HitsW.pc`. -/
abbrev hPc : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) :=
  ⟨128 + JTransW.bk MC CLC + 20, by omega⟩

/-- **Stage F**: the transversal loop (`HitsW`) on `Q`, the identity, the output of Lemma 10, and
the coordinate records `X₀`, `Y₀`. -/
def stF (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  hPq ← pQ; hPone ← pOne; hPh ← pJp; hPl ← pJl; hPp ← pP; hMm ← mm; hDd ← dd; hPX ← pX0;
  hPY ← pY0; hPT ← pT; hBeta ← beta; hHalf ← half; hFr ← frontier;
  ⟪(HitsW.program MC CLC).rename
    (lowBank MC CLC L10 (k := 128 + JTransW.bk MC CLC + 32) (by omega))⟫;
  nh ← hNh; pv ← hPv; pH ← hPH; pch ← hPc; frontier ← hFr ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **Stage F**: the transversal loop (`HitsW.exec`) on top-level registers. -/
theorem stF_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448))
    {d m F : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {gens T : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin m)}
    {X Y : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hQ : VecListAt w x.mem (x.regs pQ) Q F)
    (hone : GLPairAt w x.mem (x.regs pOne) (1 : GL (Fin d) ℤ) F)
    (hgp : GLPairListAt w x.mem (x.regs pJp) gens F) (hgl : GLListAt w x.mem (x.regs pJl) gens F)
    (hperms : PermListAt w x.mem (x.regs pP) perms F) (hm : x.regs mm = m) (hd : x.regs dd = d)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs pX0) X F)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs pY0) Y F)
    (hT : GLPairListAt w x.mem (x.regs pT) T F)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g) (hρ : CanonTransporter.IsFaithfulRep gens perms ρ)
    (hTQ : ∀ t ∈ T, IsQIsometry Q t)
    (hfit : Fits w (F + HitsW.alloc MC CLC m gens.length perms.length Q T X Y)) :
    ∃ y, ExecWithin w (stF MC CLC L10) x y
        (HitsW.time MC CLC m gens.length perms.length Q T X Y + 30) ∧
      y.regs nh = (hitsF CL M Q gens perms T X Y).length ∧
      (∀ p H rest, hitsF CL M Q gens perms T X Y = (p, H) :: rest →
        GLPairAt w y.mem (y.regs pv) p (y.regs frontier) ∧
        GLPairListAt w y.mem (y.regs pH) H (y.regs frontier)) ∧
      ChainAt w y.mem (y.regs pch) ((hitsF CL M Q gens perms T X Y).reverse.map Prod.fst)
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + HitsW.alloc MC CLC m gens.length perms.length Q T X Y ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
        L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ nh → r ≠ pv → r ≠ pH →
        r ≠ pch → r ≠ frontier → y.regs r = x.regs r := by
  unfold stF
  wram_exec [hbeta, hhalf, hF, hm, hd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ hPq := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ hPone := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ hPh := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ hPl := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ hPp := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ hMm := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ hDd := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ hPX := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : r ≠ hPY := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : r ≠ hPT := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : r ≠ hBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₁₂ : r ≠ hHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₁₃ : r ≠ hFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (HitsW.exec hw (x₁.comap
        (lowBank MC CLC L10 (k := 128 + JTransW.bk MC CLC + 32) (by omega)))
      (d := d) (m := m) (f := F) (Q := Q) (gens := gens) (T := T) (perms := perms) (ρ := ρ)
      (X := X) (Y := Y)
      (by show x₁.regs hBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs hHalf = w / 2; subst hx₁; wram_simp)
      (by show x₁.regs hFr = F; subst hx₁; wram_simp)
      (by show VecListAt w x₁.mem (x₁.regs hPq) Q F
          rw [em₁]; subst hx₁; wram_simp; exact hQ)
      (by show GLPairAt w x₁.mem (x₁.regs hPone) (1 : GL (Fin d) ℤ) F
          rw [em₁]; subst hx₁; wram_simp; exact hone)
      (by show GLPairListAt w x₁.mem (x₁.regs hPh) gens F
          rw [em₁]; subst hx₁; wram_simp; exact hgp)
      (by show GLListAt w x₁.mem (x₁.regs hPl) gens F
          rw [em₁]; subst hx₁; wram_simp; exact hgl)
      (by show PermListAt w x₁.mem (x₁.regs hPp) perms F
          rw [em₁]; subst hx₁; wram_simp; exact hperms)
      (by show x₁.regs hMm = m; subst hx₁; wram_simp)
      (by show x₁.regs hDd = d; subst hx₁; wram_simp)
      (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs hPX) X F
          rw [em₁]; subst hx₁; wram_simp; exact hX)
      (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs hPY) Y F
          rw [em₁]; subst hx₁; wram_simp; exact hY)
      (by show GLPairListAt w x₁.mem (x₁.regs hPT) T F
          rw [em₁]; subst hx₁; wram_simp; exact hT)
      hQpd hgQ hρ hTQ hfit)
    renamed (natBank_injective _) with y₂
      ⟨⟨hnh₂, hfirst₂, hchain₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hout₂ r (natBank_ne _ (by omega)), g₁ r hr]
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs hFr = v := ⟨_, rfl⟩
  have hnh₂' : y₂.regs hNh = (hitsF CL M Q gens perms T X Y).length := hnh₂
  have hfirst₂' : ∀ p H rest, hitsF CL M Q gens perms T X Y = (p, H) :: rest →
      GLPairAt w y₂.mem (y₂.regs hPv) p F₂ ∧ GLPairListAt w y₂.mem (y₂.regs hPH) H F₂ :=
    fun p H rest h => by rw [← hF₂]; exact hfirst₂ p H rest h
  have hchain₂' : ChainAt w y₂.mem (y₂.regs hPc)
      ((hitsF CL M Q gens perms T X Y).reverse.map Prod.fst) F₂ := by
    rw [← hF₂]; exact hchain₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + HitsW.alloc MC CLC m gens.length perms.length Q T X Y := by
    rw [← hF₂]; exact hhi₂
  wram_exec [hnh₂', hF₂]
  refine ⟨by wram_simp, fun p H rest h => ?_, by wram_simp; exact hchain₂',
    by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; rw [hmem₂ c hc, em₁],
    fun r hr h₁ h₂ h₃ h₄ h₅ => by wram_simp; exact k₂ r hr⟩
  obtain ⟨hp, hH⟩ := hfirst₂' p H rest h
  exact ⟨by wram_simp; exact hp, by wram_simp; exact hH⟩

/-! #### Stage G: the union step -/

/-- Bank register `AsmW.nh`. -/
abbrev aNh : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 0, by omega⟩
/-- Bank register `AsmW.pv`. -/
abbrev aPv : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 1, by omega⟩
/-- Bank register `AsmW.pH`. -/
abbrev aPH : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 2, by omega⟩
/-- Bank register `AsmW.pc`. -/
abbrev aPc : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 3, by omega⟩
/-- Bank register `AsmW.pC`. -/
abbrev aPC : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 4, by omega⟩
/-- Bank register `AsmW.beta`. -/
abbrev aBeta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 5, by omega⟩
/-- Bank register `AsmW.half`. -/
abbrev aHalf : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 6, by omega⟩
/-- Bank register `AsmW.frontier`. -/
abbrev aFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 7, by omega⟩
/-- Bank register `AsmW.res`. -/
abbrev aRes : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨MC.r + 128 + 8, by omega⟩

/-- **Stage G**: the union step and the output record (`AsmW`). -/
def stG (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  aNh ← nh; aPv ← pv; aPH ← pH; aPc ← pch; aPC ← pc; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪(AsmW.program MC).rename (lowBank MC CLC L10 (k := MC.r + 160) (by omega))⟫;
  res ← aRes; frontier ← aFr ]

set_option maxHeartbeats 4000000 in
/-- **Stage G**: the union step (`AsmW.exec`) on top-level registers. -/
theorem stG_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448))
    {n n' F : ℕ} {C : CosetF n n'}
    {Q : Matrix (Fin C.d) (Fin C.d) ℚ} {hits : List (GL (Fin C.d) ℤ × List (GL (Fin C.d) ℤ))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hnh : x.regs nh = hits.length)
    (hfirst : ∀ v H rest, hits = (v, H) :: rest →
      GLPairAt w x.mem (x.regs pv) v F ∧ GLPairListAt w x.mem (x.regs pH) H F)
    (hchain : ChainAt w x.mem (x.regs pch) (hits.reverse.map Prod.fst) F)
    (hC : CosetAt w x.mem (x.regs pc) C F)
    (hQpd : Q.PosDef) (haut : ∀ p ∈ hits, p.1 ∈ aut Q ∧ ∀ g ∈ p.2, g ∈ aut Q)
    (hfit : Fits w (F + AsmW.cost MC C Q hits)) :
    ∃ y, ExecWithin w (stG MC CLC L10) x y (AsmW.cost MC C Q hits + 20) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs res)
        ((assembleF M hits).map fun p => (C.image p.1, p.2)) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + AsmW.cost MC C Q hits ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
        L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ res → r ≠ frontier →
        y.regs r = x.regs r := by
  unfold stG
  wram_exec [hbeta, hhalf, hF, hnh]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (AsmW.exec (M := M) hw (x₁.comap
        (lowBank MC CLC L10 (k := MC.r + 160) (by omega))) (f := F) (C := C) (Q := Q)
      (hits := hits)
      (by show x₁.regs aBeta = radix w; subst hx₁; wram_simp)
      (by show x₁.regs aHalf = w / 2; subst hx₁; wram_simp)
      (by show x₁.regs aFr = F; subst hx₁; wram_simp)
      (by show x₁.regs aNh = hits.length; subst hx₁; wram_simp)
      (fun v H rest h => by
        show GLPairAt w x₁.mem (x₁.regs aPv) v F ∧ GLPairListAt w x₁.mem (x₁.regs aPH) H F
        obtain ⟨h₁, h₂⟩ := hfirst v H rest h
        rw [em₁]
        exact ⟨by subst hx₁; wram_simp; exact h₁, by subst hx₁; wram_simp; exact h₂⟩)
      (by show ChainAt w x₁.mem (x₁.regs aPc) (hits.reverse.map Prod.fst) F
          rw [em₁]; subst hx₁; wram_simp; exact hchain)
      (by show CosetAt w x₁.mem (x₁.regs aPC) C F
          rw [em₁]; subst hx₁; wram_simp; exact hC)
      hQpd haut hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hout₂, hlo₂, hhi₂, hmem₂⟩, hframe₂⟩
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ aNh := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ aPv := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ aPH := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ aPc := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ aPC := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ aBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ aHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ aFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hframe₂ r (natBank_ne _ (by omega)), g₁ r hr]
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs aFr = v := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs aRes = v := ⟨_, rfl⟩
  have hout₂' : ShellCoW.OptRepGensAt w y₂.mem R₂
      ((assembleF M hits).map fun p => (C.image p.1, p.2)) F₂ := by
    rw [← hF₂, ← hR₂]; exact hout₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + AsmW.cost MC C Q hits := by rw [← hF₂]; exact hhi₂
  wram_exec [hF₂, hR₂]
  exact ⟨by wram_simp; exact hout₂', by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hmem₂ c hc, em₁],
    fun r hr h₁ h₂ => by wram_simp; exact k₂ r hr⟩

end PointFilterW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm TupleTransporterW PointFilterF Heights CoordRecsF

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
  {L10 : Lemma10Code M P16 O15 O11 O6 OL}

/-! ### The point filter under validity -/

/-- **The point filter on the word RAM** (exact on valid cosets): the coordinates `X₀` of `X` in
`C.src` (stage A) and `Y₀` of `Y` in `C.rep` (stage B), the record `none` if one of them fails;
otherwise `Q = C.gram G`, its rows and the generators with inverses (C), Lemma 10 (D), the identity
(E), the transversal loop (F) and the union step with the output record (G). -/
def vprogram (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  ⟪stA MC CLC L10⟫;
  if okX = one then [
    ⟪stB MC CLC L10⟫;
    if okY = one then [
      ⟪stC MC CLC L10⟫; ⟪stD MC CLC L10⟫; ⟪stE MC CLC L10⟫; ⟪stF MC CLC L10⟫;
      ⟪stG MC CLC L10⟫
    ] else [ ⟪noneRec MC CLC L10⟫ ]
  ] else [ ⟪noneRec MC CLC L10⟫ ] ]

/-- The output of Lemma 10 on the generators of `C`. -/
abbrev l10Out (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {n n' : ℕ} (C : CosetF n n') : Lemma10.Lemma10Out C.d :=
  Lemma10.lemma10F M P16 O15 O11 O6 OL C.gens

/-- The pairs of the transversal loop for the coordinate records `X₀`, `Y₀`. -/
abbrev hitsOf (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n')
    (X₀ Y₀ : List (Record C.d)) : List (GL (Fin C.d) ℤ × List (GL (Fin C.d) ℤ)) :=
  hitsF CL M (C.gram G) (l10Out M P16 O15 O11 O6 OL C).gens (l10Out M P16 O15 O11 O6 OL C).perms
    (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀

/-- **The cost of stages C–G** (instructions and cells) for the coordinate records `X₀`, `Y₀`:
`GramW`, `RowsW`, `GLPairsOfW`, the cited Lemma 10 code at `Q = C.gram G`, `GLOneW`, `HitsW` at
the output of Lemma 10, and `AsmW` at the pairs of the loop. -/
def tailCost (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (X₀ Y₀ : List (Record C.d)) : ℕ :=
  timeC G C + allocC G C + (L10.time w (C.gram G) C.gens + 20) +
    (GLOneW.time C.d + 10 + GLOneW.alloc C.d) +
    (HitsW.time MC CLC (l10Out M P16 O15 O11 O6 OL C).m
        (l10Out M P16 O15 O11 O6 OL C).gens.length (l10Out M P16 O15 O11 O6 OL C).perms.length
        (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀ + 30 +
      HitsW.alloc MC CLC (l10Out M P16 O15 O11 O6 OL C).m
        (l10Out M P16 O15 O11 O6 OL C).gens.length (l10Out M P16 O15 O11 O6 OL C).perms.length
        (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀) +
    (AsmW.cost MC C (C.gram G) (hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀) + 20)

/-- **The instruction bound of the point filter** (it also bounds the cells allocated): the two
coordinate stages, and the tail `tailCost` when both coordinate record sets exist. -/
def vtime (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (_G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) : ℕ :=
  CoordRecsW.time n C.d (bX C X) X.length (tupMax X) +
    CoordRecsW.alloc n C.d (bX C X) X.length (tupMax X) +
    CoordRecsW.time n' C.d (bY C Y) Y.length (tupMax Y) +
    CoordRecsW.alloc n' C.d (bY C Y) Y.length (tupMax Y) +
    ((coordRecords C.src X).bind fun X₀ => (coordRecords C.rep Y).map fun Y₀ =>
      tailCost MC CLC L10 w G C X₀ Y₀).getD 0 + 50

/-- `pointFilterF` when both coordinate record sets exist. -/
theorem pointFilterF_eq_of_some {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {X₀ Y₀ : List (Record C.d)} (hXr : coordRecords C.src X = some X₀)
    (hYr : coordRecords C.rep Y = some Y₀) :
    pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y =
      (assembleF M (hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀)).map
        fun p => (C.image p.1, p.2) := by
  simp only [pointFilterF, hXr, hYr, Option.bind_some]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **The point filter on the word RAM, under validity.** For `w ≥ 2`, `G` at `pg` (`MatAt`), a
coset `C` at `pc` (`CosetAt`) whose Gram matrix `Q = C.gram G` is positive definite and whose
generators are `Q`-isometries, record lists `X` at `px` and `Y` at `py`, all below the frontier
`f`, and `f + vtime …` fitting a word, the program writes the record of
`pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y` (`OptRepGensAt`) and leaves its address in `res`,
within `vtime …` instructions; the frontier stays in `[f, f + vtime …]`, memory below `f`, the
radix and `half` are unchanged. Hypotheses of Lemma 10: `HalasiMaroti`, `GuralnickKantor`,
`RobinsonBound`. -/
theorem vexec (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448)) {n n' f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQpd : (C.gram G).PosDef) (hgQ : ∀ g ∈ C.gens, IsQIsometry (C.gram G) g)
    (hG : MatAt w x.mem (x.regs pg) G f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs px) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs py) Y f)
    (hfit : Fits w (f + vtime MC CLC L10 w G G' C X Y)) :
    ∃ y, ExecWithin w (vprogram MC CLC L10) x y (vtime MC CLC L10 w G G' C X Y) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs res)
        (pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + vtime MC CLC L10 w G G' C X Y ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have htime : vtime MC CLC L10 w G G' C X Y =
      CoordRecsW.time n C.d (bX C X) X.length (tupMax X) +
        CoordRecsW.alloc n C.d (bX C X) X.length (tupMax X) +
        CoordRecsW.time n' C.d (bY C Y) Y.length (tupMax Y) +
        CoordRecsW.alloc n' C.d (bY C Y) Y.length (tupMax Y) +
        ((coordRecords C.src X).bind fun X₀ => (coordRecords C.rep Y).map fun Y₀ =>
          tailCost MC CLC L10 w G C X₀ Y₀).getD 0 + 50 := rfl
  have i_beta : Inputs MC CLC L10 beta := ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩
  have i_half : Inputs MC CLC L10 half := ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩
  have i_pg : Inputs MC CLC L10 pg := ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩
  have i_pc : Inputs MC CLC L10 pc := ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩
  have i_py : Inputs MC CLC L10 py := ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩
  unfold vprogram
  wram_exec
  wram_call (stA_exec hw x hbeta hhalf hf hC hX (hfit.of_le (by rw [htime]; omega)))
    with y₁ ⟨h1one, h1two, h1zero, h1dd, -, h1rep, h1gens, h1ok, h1iff, h1X₀, h1lo, h1hi, h1mem,
      h1in⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at h1lo h1hi
  have y1beta : y₁.regs beta = radix w := (h1in beta i_beta).trans hbeta
  have y1half : y₁.regs half = w / 2 := (h1in half i_half).trans hhalf
  cases hXr : coordRecords C.src X with
  | none =>
    have hok : y₁.regs okX = 0 := by
      have h := h1iff
      rw [hXr] at h
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false] at h
      omega
    have hPF : pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = none := by
      simp [pointFilterF, hXr]
    wram_exec [hok, h1one]
    wram_call (noneRec_exec y₁ hF₁ h1zero h1two (hfit.of_le (by rw [htime]; omega)))
      with y₂ ⟨hres₂, hm0₂, hfr₂, hmem₂, hk₂⟩
    refine ⟨by rw [htime]; omega, ?_, by rw [hfr₂]; omega, by rw [hfr₂, htime]; omega,
      fun c hc => by rw [hmem₂ c (by omega), h1mem c hc], ?_, ?_⟩
    · rw [hPF, hres₂, hfr₂]
      exact ⟨le_rfl, hm0₂⟩
    · rw [hk₂ beta (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)), h1in beta i_beta]
    · rw [hk₂ half (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)), h1in half i_half]
  | some X₀ =>
    have hok : y₁.regs okX = 1 := by
      have h := h1iff
      rw [hXr] at h
      exact h.2 rfl
    have hX₀ : ShellCoW.RecordListAt w y₁.mem (y₁.regs pX0) X₀ F₁ := by
      rw [← hF₁]; exact h1X₀ X₀ hXr
    have y1py : y₁.regs py = x.regs py := h1in py i_py
    have hY₁ : ShellCoW.RecordListAt w y₁.mem (y₁.regs py) Y F₁ := by
      rw [y1py]
      exact (hY.mono_mem fun c hc => h1mem c hc).mono h1lo
    wram_exec [hok, h1one]
    wram_call (stB_exec hw y₁ (F := F₁) (C := C) (Y := Y) y1beta y1half hF₁
        (Proj.vecListAt_mono h1rep h1lo) hY₁ (hfit.of_le (by rw [htime]; omega)))
      with y₂ ⟨h2ok, h2iff, h2Y₀, h2lo, h2hi, h2mem, h2keep⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
    rw [hF₂] at h2lo h2hi
    have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
        L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ okY → r ≠ pY0 → r ≠ frontier →
        y₂.regs r = y₁.regs r := h2keep
    have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
      rw [h2mem c (by omega), h1mem c hc]
    have y2one : y₂.regs one = 1 := by
      rw [k₂ one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])]; exact h1one
    have y2zero : y₂.regs zero = 0 := by
      rw [k₂ zero (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])]; exact h1zero
    have y2two : y₂.regs two = 2 := by
      rw [k₂ two (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])]; exact h1two
    have y2beta : y₂.regs beta = radix w := by
      rw [k₂ beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])]; exact y1beta
    have y2half : y₂.regs half = w / 2 := by
      rw [k₂ half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff])]; exact y1half
    cases hYr : coordRecords C.rep Y with
    | none =>
      have hok2 : y₂.regs okY = 0 := by
        have h := h2iff
        rw [hYr] at h
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false] at h
        omega
      have hPF : pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = none := by
        simp [pointFilterF, hXr, hYr]
      wram_exec [hok2, y2one]
      wram_call (noneRec_exec y₂ hF₂ y2zero y2two (hfit.of_le (by rw [htime]; omega)))
        with y₃ ⟨hres₃, hm0₃, hfr₃, hmem₃, hk₃⟩
      refine ⟨by rw [htime]; omega, ?_, by rw [hfr₃]; omega, by rw [hfr₃, htime]; omega,
        fun c hc => by rw [hmem₃ c (by omega), m₂ c hc], ?_, ?_⟩
      · rw [hPF, hres₃, hfr₃]
        exact ⟨le_rfl, hm0₃⟩
      · rw [hk₃ beta (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)), y2beta, hbeta]
      · rw [hk₃ half (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)), y2half, hhalf]
    | some Y₀ =>
      have hok2 : y₂.regs okY = 1 := by
        have h := h2iff
        rw [hYr] at h
        exact h.2 rfl
      have hY₀ : ShellCoW.RecordListAt w y₂.mem (y₂.regs pY0) Y₀ F₂ := by
        rw [← hF₂]; exact h2Y₀ Y₀ hYr
      have htail : ((coordRecords C.src X).bind fun X₀ => (coordRecords C.rep Y).map fun Y₀ =>
          tailCost MC CLC L10 w G C X₀ Y₀).getD 0 = tailCost MC CLC L10 w G C X₀ Y₀ := by
        rw [hXr, hYr]; rfl
      have htail' : tailCost MC CLC L10 w G C X₀ Y₀ =
          timeC G C + allocC G C + (L10.time w (C.gram G) C.gens + 20) +
            (GLOneW.time C.d + 10 + GLOneW.alloc C.d) +
            (HitsW.time MC CLC (l10Out M P16 O15 O11 O6 OL C).m
                (l10Out M P16 O15 O11 O6 OL C).gens.length
                (l10Out M P16 O15 O11 O6 OL C).perms.length
                (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀ + 30 +
              HitsW.alloc MC CLC (l10Out M P16 O15 O11 O6 OL C).m
                (l10Out M P16 O15 O11 O6 OL C).gens.length
                (l10Out M P16 O15 O11 O6 OL C).perms.length
                (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀) +
            (AsmW.cost MC C (C.gram G) (hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀) + 20) := rfl
      rw [htail, htail'] at htime
      have hPF := pointFilterF_eq_of_some (CL := CL) (M := M) (P16 := P16) (O15 := O15)
        (O11 := O11) (O6 := O6) (OL := OL) (G := G) (G' := G') hXr hYr
      -- Lemma 10 and the transversal loop
      have h10 := Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQpd hgQ
      have hJ : ∀ g ∈ closureList (l10Out M P16 O15 O11 O6 OL C).gens,
          g ∈ closureList C.gens := fun g hg =>
        (Subgroup.closure_le _).2 (fun s hs => h10.gens_mem s hs) hg
      have hgQ' : ∀ g ∈ (l10Out M P16 O15 O11 O6 OL C).gens, IsQIsometry (C.gram G) g :=
        fun g hg => (mem_aut_iff _ _).1 (closure_le_aut hgQ (h10.gens_mem g hg))
      have hρ : CanonTransporter.IsFaithfulRep (l10Out M P16 O15 O11 O6 OL C).gens
          (l10Out M P16 O15 O11 O6 OL C).perms (Lemma10.rhoF M P16 O15 O11 O6 OL C.gens) :=
        ⟨h10.map_mul, h10.injOn, h10.perms_eq⟩
      have hTQ : ∀ t ∈ (l10Out M P16 O15 O11 O6 OL C).T, IsQIsometry (C.gram G) t :=
        fun t ht => (mem_aut_iff _ _).1 (closure_le_aut hgQ (h10.T_mem t ht))
      have hsp := hitsF_spec CL M hQpd hgQ' hρ hJ h10.T_mem h10.T_cover X₀ Y₀
      have haut : ∀ p ∈ hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀,
          p.1 ∈ aut (C.gram G) ∧ ∀ g ∈ p.2, g ∈ aut (C.gram G) := fun p hp =>
        ⟨closure_le_aut hgQ (hsp.1 p hp).1, fun g hg =>
          closure_le_aut hgQ (hJ g ((hsp.2.1 p hp g).1 (Subgroup.subset_closure hg)).1)⟩
      wram_exec [hok2, y2one]
      -- stage C
      have y2pg : y₂.regs pg = x.regs pg := by
        rw [k₂ pg (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]; exact h1in pg i_pg
      have y2pc : y₂.regs pc = x.regs pc := by
        rw [k₂ pc (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]; exact h1in pc i_pc
      have y2pgens : y₂.regs pgens = y₁.regs pgens :=
        k₂ pgens (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have m₂₁ : ∀ c < f, y₂.mem c = y₁.mem c := fun c hc => h2mem c (by omega)
      wram_call (stC_exec hw y₂ (F := F₂) (G := G) (C := C) y2beta y2half hF₂
          (by rw [y2pg]; exact RatVec.matAt_mono (hG.mono_mem m₂) (by omega))
          (by rw [y2pc]; exact (hC.mono_mem m₂).mono (by omega))
          (by rw [y2pgens]; exact (h1gens.mono_mem m₂₁).mono (by omega))
          (hfit.of_le (by rw [htime]; omega)))
        with y₃ ⟨h3Qm, h3Q, h3S2, h3lo, h3hi, h3mem, h3keep⟩
      obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
      rw [hF₃] at h3Qm h3Q h3S2 h3lo h3hi
      have k₃ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
          L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ pQm → r ≠ pQ → r ≠ pS2 →
          r ≠ frontier → y₃.regs r = y₂.regs r := h3keep
      have y3beta : y₃.regs beta = radix w := by
        rw [k₃ beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y2beta
      have y3half : y₃.regs half = w / 2 := by
        rw [k₃ half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y2half
      have y3dd : y₃.regs dd = C.d := by
        rw [k₃ dd (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          k₂ dd (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]; exact h1dd
      have y3pgens : y₃.regs pgens = y₁.regs pgens := by
        rw [k₃ pgens (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y2pgens
      have m₃₁ : ∀ c < f, y₃.mem c = y₁.mem c := fun c hc => by
        rw [h3mem c (by omega), m₂₁ c hc]
      -- stage D
      wram_exec
      wram_call (stD_exec hw y₃ (d := C.d) (F := F₃) (Q := C.gram G) (S := C.gens) y3beta y3half
          hF₃ y3dd h3Q (by rw [y3pgens]; exact (h1gens.mono_mem m₃₁).mono (by omega)) h3S2
          hQpd hgQ (hfit.of_le (by rw [htime]; omega)))
        with y₄ ⟨h4m, h4Jl, h4Jp, h4P, h4T, h4lo, h4hi, h4mem, h4keep⟩
      obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
      rw [hF₄] at h4Jl h4Jp h4P h4T h4lo h4hi
      have k₄ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
          L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ mm → r ≠ pJl → r ≠ pJp →
          r ≠ pP → r ≠ pT → r ≠ frontier → y₄.regs r = y₃.regs r := h4keep
      have y4dd : y₄.regs dd = C.d := by
        rw [k₄ dd (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]; exact y3dd
      -- stage E
      wram_exec
      wram_call (stE_exec (MC := MC) (CLC := CLC) (L10 := L10) hw y₄ (d := C.d) (F := F₄) y4dd
          hF₄ (hfit.of_le (by rw [htime]; omega)))
        with y₅ ⟨h5one, h5fr, h5mem, h5keep⟩
      have k₅ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
          L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ pOne → r ≠ frontier →
          y₅.regs r = y₄.regs r := h5keep
      rw [h5fr] at h5one
      -- the registers and representations before stage F
      have nn₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
          L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val →
          r.val < L10.r + JTransW.bk MC CLC + MC.r + 400 + 15 → r ≠ frontier →
          y₅.regs r = y₁.regs r := by
        intro r hr₁ hr₂ hr₃
        rw [k₅ r hr₁ (Fin.ne_of_val_ne (by simp; omega)) hr₃,
          k₄ r hr₁ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
            (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
            (Fin.ne_of_val_ne (by simp; omega)) hr₃,
          k₃ r hr₁ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
            (Fin.ne_of_val_ne (by simp; omega)) hr₃,
          k₂ r hr₁ (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)) hr₃]
      have y5beta : y₅.regs beta = radix w := by
        rw [nn₁ beta (by simp) (by simp) (by simp [Fin.ext_iff])]; exact y1beta
      have y5half : y₅.regs half = w / 2 := by
        rw [nn₁ half (by simp) (by simp) (by simp [Fin.ext_iff])]; exact y1half
      have y5dd : y₅.regs dd = C.d := by
        rw [nn₁ dd (by simp) (by simp) (by simp [Fin.ext_iff])]; exact h1dd
      have y5pX0 : y₅.regs pX0 = y₁.regs pX0 := nn₁ pX0 (by simp) (by simp) (by simp [Fin.ext_iff])
      have y5pc : y₅.regs pc = x.regs pc := by
        rw [nn₁ pc (by simp) (by simp) (by simp [Fin.ext_iff])]; exact h1in pc i_pc
      have y5pY0 : y₅.regs pY0 = y₂.regs pY0 := by
        rw [k₅ pY0 (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          k₄ pY0 (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]),
          k₃ pY0 (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      have y5pQ : y₅.regs pQ = y₃.regs pQ := by
        rw [k₅ pQ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          k₄ pQ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff])]
      have y5mm : y₅.regs mm = (l10Out M P16 O15 O11 O6 OL C).m := by
        rw [k₅ mm (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact h4m
      have y5Jl : y₅.regs pJl = y₄.regs pJl :=
        k₅ pJl (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have y5Jp : y₅.regs pJp = y₄.regs pJp :=
        k₅ pJp (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have y5P : y₅.regs pP = y₄.regs pP :=
        k₅ pP (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have y5T : y₅.regs pT = y₄.regs pT :=
        k₅ pT (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      have m₅₄ : ∀ c < F₄, y₅.mem c = y₄.mem c := h5mem
      have m₅₃ : ∀ c < F₃, y₅.mem c = y₃.mem c := fun c hc => by
        rw [m₅₄ c (by omega), h4mem c hc]
      have m₅₂ : ∀ c < F₂, y₅.mem c = y₂.mem c := fun c hc => by
        rw [m₅₃ c (by omega), h3mem c hc]
      have m₅₁ : ∀ c < F₁, y₅.mem c = y₁.mem c := fun c hc => by
        rw [m₅₂ c (by omega), h2mem c hc]
      have F45 : F₄ ≤ F₄ + GLOneW.alloc C.d := Nat.le_add_right _ _
      -- stage F
      wram_exec
      wram_call (stF_exec hw y₅ (d := C.d) (m := (l10Out M P16 O15 O11 O6 OL C).m)
          (F := F₄ + GLOneW.alloc C.d) (Q := C.gram G) (gens := (l10Out M P16 O15 O11 O6 OL C).gens)
          (T := (l10Out M P16 O15 O11 O6 OL C).T) (perms := (l10Out M P16 O15 O11 O6 OL C).perms)
          (ρ := Lemma10.rhoF M P16 O15 O11 O6 OL C.gens) (X := X₀) (Y := Y₀)
          y5beta y5half h5fr
          (by rw [y5pQ]; exact Proj.vecListAt_mono (h3Q.mono_mem m₅₃) (by omega))
          h5one
          (by rw [y5Jp]; exact (h4Jp.mono_mem m₅₄).mono F45)
          (by rw [y5Jl]; exact (h4Jl.mono_mem m₅₄).mono F45)
          (by rw [y5P]; exact (h4P.mono_mem m₅₄).mono F45)
          y5mm y5dd
          (by rw [y5pX0]; exact (hX₀.mono_mem m₅₁).mono (by omega))
          (by rw [y5pY0]; exact (hY₀.mono_mem m₅₂).mono (by omega))
          (by rw [y5T]; exact (h4T.mono_mem m₅₄).mono F45)
          hQpd hgQ' hρ hTQ (hfit.of_le (by rw [htime]; omega)))
        with y₆ ⟨h6nh, h6first, h6chain, h6lo, h6hi, h6mem, h6keep⟩
      obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs frontier = v := ⟨_, rfl⟩
      rw [hF₆] at h6chain h6lo h6hi
      have h6first' : ∀ v H rest, hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀ = (v, H) :: rest →
          GLPairAt w y₆.mem (y₆.regs pv) v F₆ ∧ GLPairListAt w y₆.mem (y₆.regs pH) H F₆ :=
        fun v H rest h => by rw [← hF₆]; exact h6first v H rest h
      have k₆ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
          L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → r ≠ nh → r ≠ pv → r ≠ pH →
          r ≠ pch → r ≠ frontier → y₆.regs r = y₅.regs r := h6keep
      have y6beta : y₆.regs beta = radix w := by
        rw [k₆ beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y5beta
      have y6half : y₆.regs half = w / 2 := by
        rw [k₆ half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y5half
      have y6pc : y₆.regs pc = x.regs pc := by
        rw [k₆ pc (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y5pc
      have m₆ : ∀ c < f, y₆.mem c = x.mem c := fun c hc => by
        rw [h6mem c (by omega), m₅₁ c (by omega), h1mem c hc]
      -- stage G
      wram_call (stG_exec (MC := MC) (CLC := CLC) (L10 := L10) hw y₆ (F := F₆) (C := C)
          (Q := C.gram G) (hits := hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀) y6beta y6half hF₆
          h6nh h6first' h6chain
          (by rw [y6pc]; exact (hC.mono_mem m₆).mono (by omega)) hQpd haut
          (hfit.of_le (by rw [htime]; omega)))
        with y₇ ⟨h7out, h7lo, h7hi, h7mem, h7keep⟩
      refine ⟨by rw [htime]; omega, by rw [hPF]; exact h7out, by omega, by rw [htime]; omega,
        fun c hc => by rw [h7mem c (by omega), m₆ c hc], ?_, ?_⟩
      · rw [h7keep beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y6beta, hbeta]
      · rw [h7keep half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y6half, hhalf]

end PointFilterW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm

/-! ### The guard on the word RAM -/

/-! #### The rank of a list of vectors -/

namespace GuardRankW

/-- Bank register `Block.pUs`. -/
abbrev kPUs : Fin 180 := 140
/-- Bank register `Block.nn`. -/
abbrev kNn : Fin 180 := 142
/-- Bank register `Block.beta`. -/
abbrev kBeta : Fin 180 := 145
/-- Bank register `Block.half`. -/
abbrev kHalf : Fin 180 := 146
/-- Bank register `Block.frontier`. -/
abbrev kFrontier : Fin 180 := 147
/-- Bank register `Block.bi`. -/
abbrev kBi : Fin 180 := 148
/-- Bank register `Block.one`. -/
abbrev kOne : Fin 180 := 151
/-- Bank register `Block.two`. -/
abbrev kTwo : Fin 180 := 152
/-- Bank register `Block.rr`. -/
abbrev kRr : Fin 180 := 158
/-- Bank register `Block.zero`. -/
abbrev kZero : Fin 180 := 167
/-- The address of the list `L` (`VecListAt`; preserved). -/
abbrev pl : Fin 180 := 170
/-- The radix (preserved). -/
abbrev beta : Fin 180 := 171
/-- `w / 2` (preserved). -/
abbrev half : Fin 180 := 172
/-- The frontier. -/
abbrev frontier : Fin 180 := 173
/-- Output: `rankF L`. -/
abbrev rk : Fin 180 := 174
/-- Scratch. -/
abbrev t : Fin 180 := 175
/-- Scratch. -/
abbrev u : Fin 180 := 176

/-- **The rank `rankF L`** (the program of `RankW` in `WordRAM/Machine/Step5Co.lean`, repeated
here so that this module needs no import beyond the shell coroutine): the one-list record
`[1, →L]` at the frontier, then the first part of a block of `DichotomyW` (row table, cleared
table, Bareiss–Jordan elimination over the `n` columns), whose number of pivot rows is
`rankF L`. -/
def program : Code .standard 180 := ram[
  t ← #1; *frontier ← t; u ← frontier + t; *u ← pl;
  kPUs ← frontier; kBi ← #0; u ← pl + t; kNn ← *u; kOne ← #1; kTwo ← #2; kZero ← #0;
  kBeta ← beta; kHalf ← half; t ← #2; kFrontier ← frontier + t;
  ⟪DichotomyW.Block.front.rename (natBank (by norm_num))⟫;
  rk ← kRr; frontier ← kFrontier ]

/-- The instruction bound, for vectors of length `n`, lists of at most `N` vectors and entries of
at most `β` bits. -/
def time (n N β : ℕ) : ℕ := DichotomyW.Block.frontTime n N β + 20

/-- The cells allocated. -/
def alloc (n N β : ℕ) : ℕ := DichotomyW.Block.frontAlloc n N β + 3

/-- **The rank of a list on the word RAM.** For a list `L` of at most `N` vectors of length `n` at
`pl` (`VecListAt`) below the frontier `f`, entries of at most `β` bits, the program leaves
`rankF L` in `rk`, within `time n N β` instructions and `alloc n N β` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 180) {n : ℕ} {L : List (Vec n)} {f N β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpl : VecListAt w x.mem (x.regs pl) L.get f) (hN : L.length ≤ N)
    (hb : ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β) (hfit : Fits w (f + alloc n N β)) :
    ∃ y, ExecWithin w program x y (time n N β) ∧ y.regs rk = rankF L ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n N β ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pl = x.regs pl ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPL] at hpl
  have hpl' := hpl
  obtain ⟨hPLf, -, hk, -⟩ := hpl'
  have hal : alloc n N β = DichotomyW.Block.frontAlloc n N β + 3 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hp1 : Fits w (PL + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPL, hk]
  refine WP.name fun x₁ hx₁ => ?_
  have hUs : DichotomyW.VecListListAt w x₁.mem f [L] (f + 2) := by
    refine ⟨by simp, by subst hx₁; wram_simp; rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have e : x₁.mem (f + 1 + 0) = PL := by subst hx₁; wram_simp
    rw [e]
    refine Proj.vecListAt_mono (hpl.mono_mem fun a ha => ?_) (by omega)
    subst hx₁; wram_simp
  wram_call (DichotomyW.Block.front_exec hw (x₁.comap (natBank (k := 170) (n := 180) (by norm_num)))
    (Us := [L]) (i := 0) (N := N) (β := β) (pU := f) (f := f + 2) (F := f + 2) (by simp) hUs
    le_rfl (by simpa using hN) (by simpa using hb)
    (by show x₁.regs kPUs = f; subst hx₁; wram_simp)
    (by show x₁.regs kBi = 0; subst hx₁; wram_simp)
    (by show x₁.regs kNn = n; subst hx₁; wram_simp)
    (by show x₁.regs kOne = 1; subst hx₁; wram_simp)
    (by show x₁.regs kTwo = 2; subst hx₁; wram_simp)
    (by show x₁.regs kZero = 0; subst hx₁; wram_simp)
    (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs kFrontier = f + 2; subst hx₁; wram_simp)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨-, hrr, hF0, hF1, hmem₁, -⟩, hout₁⟩
  have hrr' : y₁.regs kRr = rankF L := hrr
  have hF0' : f + 2 ≤ y₁.regs kFrontier := hF0
  have hF1' : y₁.regs kFrontier ≤ f + 2 + DichotomyW.Block.frontAlloc n N β := hF1
  have k₁ : ∀ r : Fin 180, 170 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  wram_exec [hrr']
  refine ⟨by unfold time; omega, by wram_simp, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [show y₁.mem a = x₁.mem a from hmem₁ a (by omega)]
    subst hx₁; wram_simp
  · wram_simp; rw [k₁ pl (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₁ beta (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₁ half (by decide)]; subst hx₁; wram_simp

end GuardRankW

/-! #### Equality of two square rational matrices -/

namespace MatEqW

/-- Bank register `RatEqW.pa`. -/
abbrev rPa : Fin 34 := 18
/-- Bank register `RatEqW.pb`. -/
abbrev rPb : Fin 34 := 19
/-- Bank register `RatEqW.flag`. -/
abbrev rFlag : Fin 34 := 20
/-- The address of the first matrix `A` (`MatAt`; preserved). -/
abbrev pa : Fin 34 := 24
/-- The address of the second matrix `B` (`MatAt`; preserved). -/
abbrev pb : Fin 34 := 25
/-- Output: `1` if `A = B` and `0` otherwise. -/
abbrev flag : Fin 34 := 26
/-- The number `d²` of entries. -/
abbrev nn : Fin 34 := 27
/-- The entry index. -/
abbrev e : Fin 34 := 28
/-- Constant one. -/
abbrev one : Fin 34 := 29
/-- Constant two. -/
abbrev two : Fin 34 := 30
/-- Constant zero. -/
abbrev zero : Fin 34 := 31
/-- Scratch. -/
abbrev t : Fin 34 := 32
/-- Scratch. -/
abbrev s : Fin 34 := 33

/-- One entry: compare the rationals of index `e` (`RatEqW`), clearing the flag if they differ. -/
def body : Code .standard 34 := ram[
  t ← pa + two; t ← t + e; t ← *t; rPa ← t;
  s ← pb + two; s ← s + e; s ← *s; rPb ← s;
  ⟪RatEqW.program.rename (natBank (by norm_num))⟫;
  t ← rFlag;
  if t = one then [ t ← t ] else [ flag ← zero ];
  e ← e + one ]

/-- **Equality of two `d × d` rational matrices**, entry by entry in row-major order. -/
def program : Code .standard 34 := ram[
  one ← #1; two ← #2; zero ← #0; flag ← #1; e ← #0; t ← *pa; nn ← t * t;
  while e < nn do [ ⟪body⟫ ] ]

/-- The instruction bound, for `d × d` matrices with entries of at most `ℓ₁` and `ℓ₂` digits. -/
def time (d ℓ₁ ℓ₂ : ℕ) : ℕ := d * d * (RatEqW.time ℓ₁ ℓ₂ + 22) + 12

/-- The entry of index `k` of a square matrix in row-major order (`0` past the end). -/
def entryAt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (k : ℕ) : ℚ :=
  if h : k < d * d then
    A ⟨k / d, Nat.div_lt_of_lt_mul h⟩ ⟨k % d, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by
      subst h0; simp at h)⟩
  else 0

/-- The entry of index `i d + j` is `A i j`. -/
theorem entryAt_index {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    entryAt A (i * d + j) = A i j := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; exact i.elim0
  have hlt : (i : ℕ) * d + j < d * d := by
    have := i.2; have := j.2
    calc (i : ℕ) * d + j < i * d + d := by omega
      _ = (i + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ (by omega)
  have h1 : ((i : ℕ) * d + j) / d = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have h2 : ((i : ℕ) * d + j) % d = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  unfold entryAt
  rw [dite_eq_left hlt]
  congr 1 <;> exact Fin.ext (by assumption)

/-- Two square matrices are equal iff their entries of every index below `d²` agree. -/
theorem eq_iff_entryAt {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) :
    A = B ↔ ∀ k < d * d, entryAt A k = entryAt B k := by
  constructor
  · rintro rfl k _; rfl
  · intro h
    ext i j
    have hlt : (i : ℕ) * d + j < d * d := by
      have := i.2; have := j.2
      calc (i : ℕ) * d + j < i * d + d := by omega
        _ = (i + 1) * d := by ring
        _ ≤ d * d := Nat.mul_le_mul_right _ (by omega)
    have := h _ hlt
    rwa [entryAt_index, entryAt_index] at this

/-- The pointer of index `k < d²` of a matrix points to its entry `entryAt A k`. -/
theorem ratAt_entryAt {w : ℕ} {m : ℕ → ℕ} {p d f : ℕ} {A : Matrix (Fin d) (Fin d) ℚ}
    (h : MatAt w m p A f) {k : ℕ} (hk : k < d * d) :
    RatAt w m (m (p + 2 + k)) (entryAt A k) f := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk
  have hi : k / d < d := Nat.div_lt_of_lt_mul hk
  have hj : k % d < d := Nat.mod_lt _ hd
  have e : k / d * d + k % d = k := by
    have := Nat.div_add_mod k d
    rw [Nat.mul_comm] at this; exact this
  have h₁ := h.2.2.2 ⟨k / d, hi⟩ ⟨k % d, hj⟩
  simp only at h₁
  rw [e] at h₁
  unfold entryAt
  rw [dite_eq_left hk]
  exact h₁

/-- The invariant of the comparison loop after `k` entries. -/
def Inv (x : Data 34) {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℚ) (k : ℕ) (y : Data 34) :
    Prop :=
  y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs zero = 0 ∧ y.regs nn = d * d ∧
    y.regs flag = (if ∀ k' < k, entryAt A k' = entryAt B k' then 1 else 0) ∧ y.mem = x.mem

set_option maxHeartbeats 4000000 in
/-- **One entry** of the comparison. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 34} {d f ℓ₁ ℓ₂ : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℚ} (hA : MatAt w x.mem (x.regs pa) A f)
    (hB : MatAt w x.mem (x.regs pb) B f) (hA' : ∀ i j, ratDigits w (A i j) ≤ ℓ₁)
    (hB' : ∀ i j, ratDigits w (B i j) ≤ ℓ₂) (hfit : Fits w f) (y : Data 34)
    (hy : Inv x A B (y.regs e) y) (hlt : y.regs e < d * d) :
    ∃ z, ExecWithin w body y z (RatEqW.time ℓ₁ ℓ₂ + 20) ∧ Inv x A B (y.regs e + 1) z ∧
      z.regs e = y.regs e + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs e = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨y_pa, y_pb, y_one, y_two, y_zero, y_nn, y_flag, y_mem⟩ := hy
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hA y_pa
  rw [hPB] at hB y_pb
  have hAf := hA.1
  have hBf := hB.1
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hlt
  have fa₁ : Fits w (PA + 2) := hfit.of_le (by nlinarith)
  have fa₂ : Fits w (PA + 2 + k) := hfit.of_le (by nlinarith)
  have fb₁ : Fits w (PB + 2) := hfit.of_le (by nlinarith)
  have fb₂ : Fits w (PB + 2 + k) := hfit.of_le (by nlinarith)
  have fk : Fits w (k + 1) := hfit.of_le (by nlinarith)
  have hra := ratAt_entryAt hA hlt
  have hrb := ratAt_entryAt hB hlt
  rw [← y_mem] at hra hrb
  have hdA : ratDigits w (entryAt A k) ≤ ℓ₁ := by
    unfold entryAt; rw [dite_eq_left hlt]; exact hA' _ _
  have hdB : ratDigits w (entryAt B k) ≤ ℓ₂ := by
    unfold entryAt; rw [dite_eq_left hlt]; exact hB' _ _
  unfold body
  wram_exec [y_pa, y_pb, y_two, hk]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (RatEqW.exec hw (y₁.comap (natBank (k := 24) (n := 34) (by norm_num)))
      (q₁ := entryAt A k) (q₂ := entryAt B k) (f := f)
      (by show RatAt w y₁.mem (y₁.regs rPa) (entryAt A k) f
          rw [em₁]; subst hy₁; wram_simp; exact hra)
      (by show RatAt w y₁.mem (y₁.regs rPb) (entryAt B k) f
          rw [em₁]; subst hy₁; wram_simp; exact hrb) hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hmem₂, -, -⟩, hout₂⟩
  have hfl₂' : y₂.regs rFlag = if entryAt A k = entryAt B k then 1 else 0 := hfl₂
  have hmem₂' : y₂.mem = y.mem := by rw [show y₂.mem = y₁.mem from hmem₂, em₁]
  have k₂ : ∀ r : Fin 34, 24 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y2one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [y_one]
  have y2zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide)]; subst hy₁; wram_simp [y_zero]
  have y2e : y₂.regs e = k := by rw [k₂ e (by decide)]; subst hy₁; wram_simp [hk]
  have y2pa : y₂.regs pa = PA := by rw [k₂ pa (by decide)]; subst hy₁; wram_simp [y_pa]
  have y2pb : y₂.regs pb = PB := by rw [k₂ pb (by decide)]; subst hy₁; wram_simp [y_pb]
  have y2two : y₂.regs two = 2 := by rw [k₂ two (by decide)]; subst hy₁; wram_simp [y_two]
  have y2nn : y₂.regs nn = d * d := by rw [k₂ nn (by decide)]; subst hy₁; wram_simp [y_nn]
  have y2flag : y₂.regs flag = if ∀ k' < k, entryAt A k' = entryAt B k' then 1 else 0 := by
    rw [k₂ flag (by decide)]; subst hy₁; wram_simp [y_flag]
  have hTm : RatEqW.time (ratDigits w (entryAt A k)) (ratDigits w (entryAt B k)) ≤
      RatEqW.time ℓ₁ ℓ₂ := by unfold RatEqW.time; omega
  have hiff : (∀ k' < k + 1, entryAt A k' = entryAt B k') ↔
      (∀ k' < k, entryAt A k' = entryAt B k') ∧ entryAt A k = entryAt B k := by
    constructor
    · intro h; exact ⟨fun k' hk' => h k' (by omega), h k (by omega)⟩
    · rintro ⟨h₁, h₂⟩ k' hk'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with h | h
      · exact h₁ k' h
      · subst h; exact h₂
  by_cases heq : entryAt A k = entryAt B k
  · rw [ite_eq_left heq] at hfl₂'
    wram_exec [hfl₂', y2one, y2e]
    refine ⟨⟨by wram_simp [y2pa, hPA], by wram_simp [y2pb, hPB], by wram_simp [y2one],
      by wram_simp [y2two], by wram_simp [y2zero], by wram_simp [y2nn], ?_,
      by wram_simp; exact hmem₂'.trans y_mem⟩, by wram_simp⟩
    wram_simp
    rw [y2flag]
    by_cases hall : ∀ k' < k, entryAt A k' = entryAt B k'
    · rw [ite_eq_left hall, ite_eq_left (hiff.2 ⟨hall, heq⟩)]
    · rw [ite_eq_right hall, ite_eq_right fun h => hall (hiff.1 h).1]
  · rw [ite_eq_right heq] at hfl₂'
    wram_exec [hfl₂', y2one, y2zero, y2e]
    refine ⟨⟨by wram_simp [y2pa, hPA], by wram_simp [y2pb, hPB], by wram_simp [y2one],
      by wram_simp [y2two], by wram_simp [y2zero], by wram_simp [y2nn], ?_,
      by wram_simp; exact hmem₂'.trans y_mem⟩, by wram_simp⟩
    wram_simp
    rw [ite_eq_right fun h => heq (hiff.1 h).2]

set_option maxHeartbeats 4000000 in
/-- **Equality of two square rational matrices on the word RAM.** For `d × d` rational matrices
`A` at `pa` and `B` at `pb` (`MatAt`) below an address `f` that fits a word, with entries of at
most `ℓ₁` and `ℓ₂` digits, the program sets `flag` to `1` if `A = B` and to `0` otherwise, within
`time d ℓ₁ ℓ₂` instructions. Memory, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 34) {d f ℓ₁ ℓ₂ : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℚ} (hA : MatAt w x.mem (x.regs pa) A f)
    (hB : MatAt w x.mem (x.regs pb) B f) (hA' : ∀ i j, ratDigits w (A i j) ≤ ℓ₁)
    (hB' : ∀ i j, ratDigits w (B i j) ≤ ℓ₂) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time d ℓ₁ ℓ₂) ∧ y.regs flag = (if A = B then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  have hA₀ := hA
  rw [hPA] at hA₀
  have hdd : x.mem PA = d := hA₀.2.1
  have hAf := hA₀.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have fdd : Fits w (d * d) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPA, hdd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hI₁ : Inv x₁ A B (x₁.regs e) x₁ := by
    have he : x₁.regs e = 0 := by subst hx₁; wram_simp
    rw [he]
    refine ⟨rfl, rfl, by subst hx₁; wram_simp, by subst hx₁; wram_simp, by subst hx₁; wram_simp,
      by subst hx₁; wram_simp, ?_, rfl⟩
    have hfl : x₁.regs flag = 1 := by subst hx₁; wram_simp
    rw [hfl, ite_eq_left fun k' hk' => absurd hk' (Nat.not_lt_zero _)]
  have hA₁ : MatAt w x₁.mem (x₁.regs pa) A f := by
    rw [em₁, show x₁.regs pa = x.regs pa by subst hx₁; wram_simp]; exact hA
  have hB₁ : MatAt w x₁.mem (x₁.regs pb) B f := by
    rw [em₁, show x₁.regs pb = x.regs pb by subst hx₁; wram_simp]; exact hB
  have he₀ : x₁.regs e = 0 := by subst hx₁; wram_simp
  obtain ⟨y, hy, hIy, -⟩ := ExecWithin.loop_count (index := e) (limit := nn) (N := d * d)
    (body := body) (Inv x₁ A B) (fun y hy => hy.2.2.2.2.2.1)
    (body_step hw hA₁ hB₁ hA' hB' hfit) (by rw [he₀]; omega) hI₁
  rw [he₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨y_pa, y_pb, -, -, -, -, y_flag, y_mem⟩ := hIy
  have e₁ : d * d * (RatEqW.time ℓ₁ ℓ₂ + 20 + 2) = d * d * (RatEqW.time ℓ₁ ℓ₂ + 22) := by ring
  refine ⟨by unfold time; omega, ?_, by rw [y_mem, em₁], ?_, ?_⟩
  · rw [y_flag]
    by_cases hAB : A = B
    · rw [ite_eq_left ((eq_iff_entryAt A B).1 hAB), ite_eq_left hAB]
    · rw [ite_eq_right fun h => hAB ((eq_iff_entryAt A B).2 h), ite_eq_right hAB]
  · rw [y_pa]; subst hx₁; wram_simp
  · rw [y_pb]; subst hx₁; wram_simp

end MatEqW


/-! #### The isometry test of one generator -/

/-- The Gram matrix of the columns of `g` under `Q`: the entry `(i, j)` is
`form Q (intCols g i) (intCols g j)`, i.e. the entry of `gᵀ Q g`. -/
def colGram {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (g : GL (Fin d) ℤ) :
    Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => form Q (intCols g.1 i) (intCols g.1 j)

/-- `g` is a `Q`-isometry exactly when the Gram matrix of its columns is `Q`. -/
theorem isQIsometry_iff_colGram {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (g : GL (Fin d) ℤ) :
    IsQIsometry Q g ↔ Q = colGram Q g := by
  rw [isQIsometry_iff_form_intCols, ← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j => eq_comm

namespace IsoTestW

/-- Bank register `ColsOfIntW.pu`. -/
abbrev cPu : Fin 136 := 0
/-- Bank register `ColsOfIntW.frontier`. -/
abbrev cFr : Fin 136 := 1
/-- Bank register `ColsOfIntW.res`. -/
abbrev cRes : Fin 136 := 2
/-- Bank register `MatEqW.pa`. -/
abbrev ePa : Fin 136 := 24
/-- Bank register `MatEqW.pb`. -/
abbrev ePb : Fin 136 := 25
/-- Bank register `MatEqW.flag`. -/
abbrev eFlag : Fin 136 := 26
/-- Bank register `GramTableW.pg`. -/
abbrev gPg : Fin 136 := 113
/-- Bank register `GramTableW.pv`. -/
abbrev gPv : Fin 136 := 114
/-- Bank register `GramTableW.beta`. -/
abbrev gBeta : Fin 136 := 115
/-- Bank register `GramTableW.half`. -/
abbrev gHalf : Fin 136 := 116
/-- Bank register `GramTableW.frontier`. -/
abbrev gFr : Fin 136 := 117
/-- Bank register `GramTableW.res`. -/
abbrev gRes : Fin 136 := 118
/-- Input: the table of the matrix of `g` (`IntMatTableAt`; preserved). -/
abbrev pu : Fin 136 := 127
/-- Input: the matrix `Q` (`MatAt`; preserved). -/
abbrev pq : Fin 136 := 128
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 136 := 129
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 136 := 130
/-- The frontier. -/
abbrev frontier : Fin 136 := 131
/-- Output: `1` if `g` is a `Q`-isometry and `0` otherwise. -/
abbrev flag : Fin 136 := 132
/-- The address of the columns of `g`. -/
abbrev cols : Fin 136 := 133
/-- The address of the Gram table of the columns. -/
abbrev gq : Fin 136 := 134

/-- **The isometry test** `gᵀ Q g = Q`: the columns of `g` (`ColsOfIntW`), their Gram table under
`Q` (`GramTableW`), and its comparison with `Q` (`MatEqW`). -/
def program : Code .standard 136 := ram[
  cPu ← pu; cFr ← frontier;
  ⟪ColsOfIntW.program.rename (natBank (by norm_num))⟫;
  cols ← cRes; frontier ← cFr;
  gPg ← pq; gPv ← cols; gBeta ← beta; gHalf ← half; gFr ← frontier;
  ⟪GramTableW.program.rename (natBank (by norm_num))⟫;
  gq ← gRes; frontier ← gFr;
  ePa ← pq; ePb ← gq;
  ⟪MatEqW.program.rename (natBank (by norm_num))⟫;
  flag ← eFlag ]

/-- The instruction bound, for `d × d` matrices with entries of at most `β` bits. -/
def time (d β : ℕ) : ℕ :=
  ColsOfIntW.time d + GramTableW.time d d β β + MatEqW.time d β (Proj.formDigits d β) + 30

/-- The cells allocated. -/
def alloc (d β : ℕ) : ℕ := ColsOfIntW.alloc d + GramTableW.alloc d d β β

set_option maxHeartbeats 4000000 in
/-- **The isometry test on the word RAM.** For `w ≥ 2`, the matrix of `g ∈ GL_d(ℤ)` at `pu`
(`IntMatTableAt`) and `Q` at `pq` (`MatAt`) below the frontier `f`, entries of at most `β` bits,
and `f + alloc d β` fitting a word, the program sets `flag` to `1` if `g` is a `Q`-isometry and to
`0` otherwise, within `time d β` instructions and `alloc d β` cells. Memory below `f` and the
input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {d f β : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {g : GL (Fin d) ℤ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpu : IntMatTableAt w x.mem (x.regs pu) g.1 f)
    (hpq : MatAt w x.mem (x.regs pq) Q f) (hQb : ∀ i j, ratBits (Q i j) ≤ β)
    (hgb : ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β) (hfit : Fits w (f + alloc d β)) :
    ∃ y, ExecWithin w program x y (time d β) ∧
      y.regs flag = (if IsQIsometry Q g then 1 else 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d β ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pu = x.regs pu ∧ y.regs pq = x.regs pq ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hal : alloc d β = ColsOfIntW.alloc d + GramTableW.alloc d d β β := rfl
  have hlen : (List.ofFn (intCols g.1)).length = d := List.length_ofFn
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (ColsOfIntW.exec hw (x₁.comap (natBank (k := 16) (n := 136) (by norm_num))) (d := d)
      (M := g.1) (f := f) (by show x₁.regs cFr = f; subst hx₁; wram_simp)
      (by show IntMatTableAt w x₁.mem (x₁.regs cPu) g.1 f
          rw [em₁]; subst hx₁; wram_simp; exact hpu)
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs cRes = f := hres₂
  have hfr₂' : y₂.regs cFr = f + ColsOfIntW.alloc d := hfr₂
  have hV₂' : VecListAt w y₂.mem f (intCols g.1) (f + ColsOfIntW.alloc d) := by
    rw [← hfr₂']; exact hV₂
  have k₂ : ∀ r : Fin 136, 16 ≤ r.val → y₂.regs r = x₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y2pq : y₂.regs pq = x.regs pq := by rw [k₂ pq (by decide)]; subst hx₁; wram_simp
  have y2pu : y₂.regs pu = x.regs pu := by rw [k₂ pu (by decide)]; subst hx₁; wram_simp
  have y2beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have y2half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide)]; subst hx₁; wram_simp [hhalf]
  wram_exec [hres₂', hfr₂', y2pq, y2beta, y2half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hVb : ∀ v ∈ List.ofFn (intCols g.1), ∀ i, ratBits (v i) ≤ β := by
    intro v hv i
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
    exact hgb i k
  have hQd : ∀ i j, ratDigits w (Q i j) ≤ β := fun i j =>
    (CosetOps.ratDigits_le_ratBits hw _).trans (hQb i j)
  have hVd : ∀ v ∈ List.ofFn (intCols g.1), ∀ i, ratDigits w (v i) ≤ β := fun v hv i =>
    (CosetOps.ratDigits_le_ratBits hw _).trans (hVb v hv i)
  wram_call (GramTableW.exec hw (x₃.comap (natBank (k := 127) (n := 136) (by norm_num)))
      (G := Q) (V := List.ofFn (intCols g.1)) (f := f + ColsOfIntW.alloc d) (β := β) (ℓ := β)
      (by show x₃.regs gBeta = radix w; subst hx₃; wram_simp)
      (by show x₃.regs gHalf = w / 2; subst hx₃; wram_simp)
      (by show x₃.regs gFr = f + ColsOfIntW.alloc d; subst hx₃; wram_simp)
      (by show MatAt w x₃.mem (x₃.regs gPg) Q (f + ColsOfIntW.alloc d)
          rw [em₃]; subst hx₃; wram_simp
          exact RatVec.matAt_mono (hpq.mono_mem m₂) (by omega))
      (by show VecListAt w x₃.mem (x₃.regs gPv) (List.ofFn (intCols g.1)).get
            (f + ColsOfIntW.alloc d)
          rw [em₃]; subst hx₃; wram_simp; exact SpanBasisW.vecListAt_ofFn hV₂')
      hQb hQd hVb hVd (by rw [hlen]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hT₄, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs gFr = v := ⟨_, rfl⟩
  have hres₄' : y₄.regs gRes = f + ColsOfIntW.alloc d := hres₄
  have hT₄' : RatTableAt w y₄.mem (f + ColsOfIntW.alloc d)
      (gramTable Q (List.ofFn (intCols g.1))) F₄ := by rw [← hF₄]; exact hT₄
  have hhi₄' : F₄ ≤ f + ColsOfIntW.alloc d + GramTableW.alloc d d β β := by
    have h := hhi₄
    rw [hlen] at h
    rw [← hF₄]; exact h
  have hlo₄ : f + ColsOfIntW.alloc d < F₄ := by have := hT₄'.lt; omega
  have hM₄ : MatAt w y₄.mem (f + ColsOfIntW.alloc d) (colGram Q g) F₄ :=
    GramW.matAt_gram (C := (⟨d, intCols g.1, intCols g.1, []⟩ : CosetF d d)) hT₄'
  have k₄ : ∀ r : Fin 136, 127 ≤ r.val → y₄.regs r = x₃.regs r :=
    fun r hr => hout₄ r (natBank_ne _ hr)
  have m₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rw [hmem₄ c (by omega), em₃, m₂ c hc]
  have y4pq : y₄.regs pq = x.regs pq := by rw [k₄ pq (by decide)]; subst hx₃; wram_simp [y2pq]
  have y4pu : y₄.regs pu = x.regs pu := by rw [k₄ pu (by decide)]; subst hx₃; wram_simp [y2pu]
  have y4beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by decide)]; subst hx₃; wram_simp [y2beta]
  have y4half : y₄.regs half = w / 2 := by
    rw [k₄ half (by decide)]; subst hx₃; wram_simp [y2half]
  have hBd : ∀ i j, ratDigits w (colGram Q g i j) ≤ Proj.formDigits d β := fun i j =>
    (Proj.sizes_form hw hQb hQd (fun l => hgb l i)
      (fun l => (CosetOps.ratDigits_le_ratBits hw _).trans (hgb l i)) (fun l => hgb l j)
      (fun l => (CosetOps.ratDigits_le_ratBits hw _).trans (hgb l j))).2
  wram_exec [hres₄', hF₄, y4pq]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  wram_call (MatEqW.exec hw (x₅.comap (natBank (k := 34) (n := 136) (by norm_num)))
      (d := d) (f := F₄) (ℓ₁ := β) (ℓ₂ := Proj.formDigits d β) (A := Q) (B := colGram Q g)
      (by show MatAt w x₅.mem (x₅.regs ePa) Q F₄
          rw [em₅]; subst hx₅; wram_simp
          exact RatVec.matAt_mono (hpq.mono_mem m₄) (by omega))
      (by show MatAt w x₅.mem (x₅.regs ePb) (colGram Q g) F₄
          rw [em₅]; subst hx₅; wram_simp; exact hM₄)
      hQd hBd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hfl₆, hmem₆, -, -⟩, hout₆⟩
  have hfl₆' : y₆.regs eFlag = if Q = colGram Q g then 1 else 0 := hfl₆
  have hmem₆' : y₆.mem = y₄.mem := by rw [show y₆.mem = x₅.mem from hmem₆, em₅]
  have k₆ : ∀ r : Fin 136, 34 ≤ r.val → y₆.regs r = x₅.regs r :=
    fun r hr => hout₆ r (natBank_ne _ hr)
  have hiso : (if Q = colGram Q g then 1 else 0) = if IsQIsometry Q g then 1 else 0 := by
    by_cases h : IsQIsometry Q g
    · rw [ite_eq_left ((isQIsometry_iff_colGram Q g).1 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h ((isQIsometry_iff_colGram Q g).2 h'), ite_eq_right h]
  have e₁ : GramTableW.time d (List.ofFn (intCols g.1)).length β β = GramTableW.time d d β β := by
    rw [hlen]
  wram_exec [hfl₆']
  refine ⟨by unfold time; omega, by wram_simp; exact hiso, ?_, ?_,
    fun c hc => by wram_simp; rw [hmem₆', m₄ c hc], ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [k₆ frontier (by decide)]
    subst hx₅; wram_simp; omega
  · wram_simp
    rw [k₆ frontier (by decide)]
    subst hx₅; wram_simp; omega
  · wram_simp; rw [k₆ pu (by decide)]; subst hx₅; wram_simp [y4pu]
  · wram_simp; rw [k₆ pq (by decide)]; subst hx₅; wram_simp [y4pq]
  · wram_simp; rw [k₆ beta (by decide)]; subst hx₅; wram_simp [y4beta, hbeta]
  · wram_simp; rw [k₆ half (by decide)]; subst hx₅; wram_simp [y4half, hhalf]

end IsoTestW


/-! #### The isometry test of a list of generators -/

namespace GensTestW

/-- Bank register `IsoTestW.pu`. -/
abbrev iPu : Fin 147 := 127
/-- Bank register `IsoTestW.pq`. -/
abbrev iPq : Fin 147 := 128
/-- Bank register `IsoTestW.beta`. -/
abbrev iBeta : Fin 147 := 129
/-- Bank register `IsoTestW.half`. -/
abbrev iHalf : Fin 147 := 130
/-- Bank register `IsoTestW.frontier`. -/
abbrev iFr : Fin 147 := 131
/-- Bank register `IsoTestW.flag`. -/
abbrev iFlag : Fin 147 := 132
/-- Input: the generators `S` (`GLListAt`; preserved). -/
abbrev pl : Fin 147 := 136
/-- Input: the matrix `Q` (`MatAt`; preserved). -/
abbrev pq : Fin 147 := 137
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 147 := 138
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 147 := 139
/-- The frontier. -/
abbrev frontier : Fin 147 := 140
/-- Output: `1` if every generator is a `Q`-isometry and `0` otherwise. -/
abbrev flag : Fin 147 := 141
/-- The counter. -/
abbrev kk : Fin 147 := 142
/-- The length of `S`. -/
abbrev len : Fin 147 := 143
/-- Constant one. -/
abbrev one : Fin 147 := 144
/-- Constant zero. -/
abbrev zero : Fin 147 := 145
/-- Scratch. -/
abbrev t : Fin 147 := 146

/-- One generator: the isometry test (`IsoTestW`), clearing the flag if it fails. -/
def body : Code .standard 147 := ram[
  t ← pl + one; t ← t + kk; t ← *t; iPu ← t; iPq ← pq; iBeta ← beta; iHalf ← half;
  iFr ← frontier;
  ⟪IsoTestW.program.rename (natBank (by norm_num))⟫;
  frontier ← iFr; t ← iFlag;
  if t = one then [ t ← t ] else [ flag ← zero ];
  kk ← kk + one ]

/-- **The isometry test of every generator** of a list. -/
def program : Code .standard 147 := ram[
  one ← #1; zero ← #0; flag ← #1; kk ← #0; len ← *pl;
  while kk < len do [ ⟪body⟫ ] ]

/-- The instruction bound, for `k` generators of size `d` and entries of at most `β` bits. -/
def time (k d β : ℕ) : ℕ := k * (IsoTestW.time d β + 22) + 10

/-- The cells allocated. -/
def alloc (k d β : ℕ) : ℕ := k * IsoTestW.alloc d β

/-- The invariant of the loop after `k` generators. -/
def Inv (x : Data 147) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ))
    (f A k : ℕ) (y : Data 147) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs pq = x.regs pq ∧ y.regs beta = x.regs beta ∧
    y.regs half = x.regs half ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs len = S.length ∧
    y.regs flag = (if ∀ k' (hk' : k' < S.length), k' < k → IsQIsometry Q S[k'] then 1 else 0) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + k * A ∧ (∀ c < f, y.mem c = x.mem c)

set_option maxHeartbeats 4000000 in
/-- **One generator** of the test. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 147} {d f β : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hpl : GLListAt w x.mem (x.regs pl) S f) (hpq : MatAt w x.mem (x.regs pq) Q f)
    (hQb : ∀ i j, ratBits (Q i j) ≤ β) (hSb : ∀ g ∈ S, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hfit : Fits w (f + alloc S.length d β)) (y : Data 147)
    (hy : Inv x Q S f (IsoTestW.alloc d β) (y.regs kk) y) (hlt : y.regs kk < S.length) :
    ∃ z, ExecWithin w body y z (IsoTestW.time d β + 20) ∧
      Inv x Q S f (IsoTestW.alloc d β) (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨y_pl, y_pq, y_beta, y_half, y_one, y_zero, y_len, y_flag, hlo, hhi, y_mem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPL] at hpl y_pl
  have hal : alloc S.length d β = S.length * IsoTestW.alloc d β := rfl
  have hkA : (k + 1) * IsoTestW.alloc d β ≤ S.length * IsoTestW.alloc d β :=
    Nat.mul_le_mul_right _ hlt
  have hkA' : k * IsoTestW.alloc d β + IsoTestW.alloc d β = (k + 1) * IsoTestW.alloc d β := by
    ring
  have hplf := hpl.1
  have fp₁ : Fits w (PL + 1) := hfit.of_le (by omega)
  have fp₂ : Fits w (PL + 1 + k) := hfit.of_le (by omega)
  have fk : Fits w (k + 1) := hfit.of_le (by omega)
  have hcell : y.mem (PL + 1 + k) = x.mem (PL + 1 + k) := y_mem _ (by omega)
  have hg := hpl.2.2 k hlt
  unfold body
  wram_exec [y_pl, y_one, hk, hcell, y_pq, y_beta, y_half, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have m₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [em₁, y_mem c hc]
  wram_call (IsoTestW.exec hw (y₁.comap (natBank (k := 136) (n := 147) (by norm_num)))
      (d := d) (f := F) (β := β) (Q := Q) (g := S[k])
      (by show y₁.regs iBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs iHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs iFr = F; subst hy₁; wram_simp)
      (by show IntMatTableAt w y₁.mem (y₁.regs iPu) (S[k]).1 F
          have e : y₁.regs iPu = x.mem (PL + 1 + k) := by subst hy₁; wram_simp
          rw [e]; exact (hg.mono_mem m₁).mono hlo)
      (by show MatAt w y₁.mem (y₁.regs iPq) Q F
          have e : y₁.regs iPq = x.regs pq := by subst hy₁; wram_simp
          rw [e]; exact RatVec.matAt_mono (hpq.mono_mem m₁) hlo)
      hQb (hSb _ (List.getElem_mem hlt)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hfl₂' : y₂.regs iFlag = if IsQIsometry Q S[k] then 1 else 0 := hfl₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs iFr = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + IsoTestW.alloc d β := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 147, 136 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c (by omega), m₁ c hc]
  have y2one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [y_one]
  have y2zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide)]; subst hy₁; wram_simp [y_zero]
  have y2kk : y₂.regs kk = k := by rw [k₂ kk (by decide)]; subst hy₁; wram_simp [hk]
  have y2pl : y₂.regs pl = PL := by rw [k₂ pl (by decide)]; subst hy₁; wram_simp [y_pl]
  have y2pq : y₂.regs pq = x.regs pq := by rw [k₂ pq (by decide)]; subst hy₁; wram_simp [y_pq]
  have y2beta : y₂.regs beta = x.regs beta := by
    rw [k₂ beta (by decide)]; subst hy₁; wram_simp [y_beta]
  have y2half : y₂.regs half = x.regs half := by
    rw [k₂ half (by decide)]; subst hy₁; wram_simp [y_half]
  have y2len : y₂.regs len = S.length := by rw [k₂ len (by decide)]; subst hy₁; wram_simp [y_len]
  have y2flag : y₂.regs flag =
      (if ∀ k' (hk' : k' < S.length), k' < k → IsQIsometry Q S[k'] then 1 else 0) := by
    rw [k₂ flag (by decide)]; subst hy₁; wram_simp [y_flag]
  have hiff : (∀ k' (hk' : k' < S.length), k' < k + 1 → IsQIsometry Q S[k']) ↔
      (∀ k' (hk' : k' < S.length), k' < k → IsQIsometry Q S[k']) ∧ IsQIsometry Q S[k] := by
    constructor
    · intro h; exact ⟨fun k' hk' h' => h k' hk' (by omega), h k hlt (by omega)⟩
    · rintro ⟨h₁, h₂⟩ k' hk' h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h | h
      · exact h₁ k' hk' h
      · subst h; exact h₂
  by_cases hiso : IsQIsometry Q S[k]
  · rw [ite_eq_left hiso] at hfl₂'
    wram_exec [hfl₂', y2one, y2kk, hF₂]
    refine ⟨⟨by wram_simp [y2pl, hPL], by wram_simp [y2pq], by wram_simp [y2beta],
      by wram_simp [y2half], by wram_simp [y2one], by wram_simp [y2zero], by wram_simp [y2len],
      ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; exact m₂ c hc⟩,
      by wram_simp⟩
    wram_simp
    rw [y2flag]
    by_cases hall : ∀ k' (hk' : k' < S.length), k' < k → IsQIsometry Q S[k']
    · rw [ite_eq_left hall, ite_eq_left (hiff.2 ⟨hall, hiso⟩)]
    · rw [ite_eq_right hall, ite_eq_right fun h => hall (hiff.1 h).1]
  · rw [ite_eq_right hiso] at hfl₂'
    wram_exec [hfl₂', y2one, y2zero, y2kk, hF₂]
    refine ⟨⟨by wram_simp [y2pl, hPL], by wram_simp [y2pq], by wram_simp [y2beta],
      by wram_simp [y2half], by wram_simp [y2one], by wram_simp [y2zero], by wram_simp [y2len],
      ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; exact m₂ c hc⟩,
      by wram_simp⟩
    wram_simp
    rw [ite_eq_right fun h => hiso (hiff.1 h).2]

set_option maxHeartbeats 4000000 in
/-- **The isometry test of a list of generators on the word RAM.** For `w ≥ 2`, a list `S` at
`pl` (`GLListAt`) and `Q` at `pq` (`MatAt`) below the frontier `f`, entries of at most `β` bits,
and `f + alloc S.length d β` fitting a word, the program sets `flag` to `1` if every element of
`S` is a `Q`-isometry and to `0` otherwise, within `time S.length d β` instructions and
`alloc S.length d β` cells. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 147) {d f β : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpl : GLListAt w x.mem (x.regs pl) S f)
    (hpq : MatAt w x.mem (x.regs pq) Q f) (hQb : ∀ i j, ratBits (Q i j) ≤ β)
    (hSb : ∀ g ∈ S, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β)
    (hfit : Fits w (f + alloc S.length d β)) :
    ∃ y, ExecWithin w program x y (time S.length d β) ∧
      y.regs flag = (if ∀ g ∈ S, IsQIsometry Q g then 1 else 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc S.length d β ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  have hpl₀ := hpl
  rw [hPL] at hpl₀
  have hlen : x.mem PL = S.length := hpl₀.2.1
  have hal : alloc S.length d β = S.length * IsoTestW.alloc d β := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hPL, hlen]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hk₀ : x₁.regs kk = 0 := by subst hx₁; wram_simp
  have hI₁ : Inv x₁ Q S f (IsoTestW.alloc d β) (x₁.regs kk) x₁ := by
    rw [hk₀]
    refine ⟨rfl, rfl, rfl, rfl, by subst hx₁; wram_simp, by subst hx₁; wram_simp,
      by subst hx₁; wram_simp, ?_, by subst hx₁; wram_simp [hf]; omega,
      by subst hx₁; wram_simp [hf]; omega, fun c _ => rfl⟩
    have hfl : x₁.regs flag = 1 := by subst hx₁; wram_simp
    rw [hfl, ite_eq_left fun k' _ h' => absurd h' (Nat.not_lt_zero _)]
  have hpl₁ : GLListAt w x₁.mem (x₁.regs pl) S f := by
    rw [em₁, show x₁.regs pl = x.regs pl by subst hx₁; wram_simp]; exact hpl
  have hpq₁ : MatAt w x₁.mem (x₁.regs pq) Q f := by
    rw [em₁, show x₁.regs pq = x.regs pq by subst hx₁; wram_simp]; exact hpq
  have hbeta₁ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have hhalf₁ : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  obtain ⟨y, hy, hIy, -⟩ := ExecWithin.loop_count (index := kk) (limit := len) (N := S.length)
    (body := body) (Inv x₁ Q S f (IsoTestW.alloc d β)) (fun y hy => hy.2.2.2.2.2.2.1)
    (body_step hw hbeta₁ hhalf₁ hpl₁ hpq₁ hQb hSb hfit) (by rw [hk₀]; omega) hI₁
  rw [hk₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨-, -, -, -, -, -, -, y_flag, hlo, hhi, y_mem⟩ := hIy
  have e₁ : S.length * (IsoTestW.time d β + 20 + 2) = S.length * (IsoTestW.time d β + 22) := by
    ring
  refine ⟨by unfold time; omega, ?_, hlo, by rw [hal]; exact hhi,
    fun c hc => by rw [y_mem c hc, em₁]⟩
  rw [y_flag]
  have hall : (∀ k' (hk' : k' < S.length), k' < S.length → IsQIsometry Q S[k']) ↔
      ∀ g ∈ S, IsQIsometry Q g := by
    rw [List.forall_mem_iff_getElem]
    exact ⟨fun h k' hk' => h k' hk' hk', fun h k' hk' _ => h k' hk'⟩
  by_cases h : ∀ g ∈ S, IsQIsometry Q g
  · rw [ite_eq_left (hall.2 h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h (hall.1 h'), ite_eq_right h]

end GensTestW


/-! #### The guard -/

namespace GuardW

open Heights

/-- Bank register `GuardRankW.pl`. -/
abbrev kPl : Fin 194 := 170
/-- Bank register `GuardRankW.beta`. -/
abbrev kBeta : Fin 194 := 171
/-- Bank register `GuardRankW.half`. -/
abbrev kHalf : Fin 194 := 172
/-- Bank register `GuardRankW.frontier`. -/
abbrev kFr : Fin 194 := 173
/-- Bank register `GuardRankW.rk`. -/
abbrev kRk : Fin 194 := 174
/-- Bank register `GramW.pG`. -/
abbrev gPG : Fin 194 := 127
/-- Bank register `GramW.pc`. -/
abbrev gPc : Fin 194 := 128
/-- Bank register `GramW.beta`. -/
abbrev gBeta : Fin 194 := 129
/-- Bank register `GramW.half`. -/
abbrev gHalf : Fin 194 := 130
/-- Bank register `GramW.frontier`. -/
abbrev gFr : Fin 194 := 131
/-- Bank register `GramW.res`. -/
abbrev gRes : Fin 194 := 132
/-- Bank register `GensTestW.pl`. -/
abbrev sPl : Fin 194 := 136
/-- Bank register `GensTestW.pq`. -/
abbrev sPq : Fin 194 := 137
/-- Bank register `GensTestW.beta`. -/
abbrev sBeta : Fin 194 := 138
/-- Bank register `GensTestW.half`. -/
abbrev sHalf : Fin 194 := 139
/-- Bank register `GensTestW.frontier`. -/
abbrev sFr : Fin 194 := 140
/-- Bank register `GensTestW.flag`. -/
abbrev sFlag : Fin 194 := 141
/-- Input: a pointer to `G` (`MatAt`; preserved). -/
abbrev pg : Fin 194 := 180
/-- Input: a pointer to the coset `C` (`CosetAt`; preserved). -/
abbrev pc : Fin 194 := 181
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 194 := 182
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 194 := 183
/-- The frontier. -/
abbrev frontier : Fin 194 := 184
/-- Output: `1` if the guard `pfGuard G C` holds and `0` otherwise. -/
abbrev flag : Fin 194 := 185
/-- The rank `C.d`. -/
abbrev dd : Fin 194 := 186
/-- The address of `C.src`. -/
abbrev psrc : Fin 194 := 187
/-- The address of `C.gens`. -/
abbrev pgens : Fin 194 := 188
/-- The address of `Q = C.gram G`. -/
abbrev pQm : Fin 194 := 189
/-- Scratch. -/
abbrev t : Fin 194 := 190
/-- Constant one. -/
abbrev one : Fin 194 := 191
/-- Constant three. -/
abbrev three : Fin 194 := 192
/-- Constant zero. -/
abbrev zero : Fin 194 := 193

/-- **The guard of the point filter**: the rank of `C.src` (`GuardRankW`) compared with `C.d`;
if they agree, `Q = C.gram G` (`GramW`) and the isometry test of the generators (`GensTestW`). -/
def program : Code .standard 194 := ram[
  one ← #1; three ← #3; zero ← #0; dd ← *pc; t ← pc + one; psrc ← *t; t ← pc + three;
  pgens ← *t;
  kPl ← psrc; kBeta ← beta; kHalf ← half; kFr ← frontier;
  ⟪GuardRankW.program.rename (natBank (by norm_num))⟫;
  t ← kRk; frontier ← kFr;
  if t = dd then [
    gPG ← pg; gPc ← pc; gBeta ← beta; gHalf ← half; gFr ← frontier;
    ⟪GramW.program.rename (natBank (by norm_num))⟫;
    pQm ← gRes; frontier ← gFr;
    sPl ← pgens; sPq ← pQm; sBeta ← beta; sHalf ← half; sFr ← frontier;
    ⟪GensTestW.program.rename (natBank (by norm_num))⟫;
    flag ← sFlag; frontier ← sFr
  ] else [ flag ← zero ] ]

/-- The bit bound of the isometry tests: the entries of `Q = C.gram G` and of the generators. -/
def βI {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : ℕ :=
  max (matBits (C.gram G)) (gensB C)

/-- The instruction bound of the guard. -/
def time {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : ℕ :=
  GuardRankW.time n C.d (famBits C.src) + GramW.time n C.d (βG G C) +
    GensTestW.time C.gens.length C.d (βI G C) + 40

/-- The cells allocated by the guard. -/
def alloc {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : ℕ :=
  GuardRankW.alloc n C.d (famBits C.src) + GramW.alloc n C.d (βG G C) +
    GensTestW.alloc C.gens.length C.d (βI G C)

set_option maxHeartbeats 4000000 in
/-- **The guard on the word RAM.** For `w ≥ 2`, `G` at `pg` (`MatAt`) and a coset `C` at `pc`
(`CosetAt`) below the frontier `f`, and `f + alloc G C` fitting a word, the program sets `flag`
to `1` if `pfGuard G C` holds (`C.src` independent, generators isometries of `C.gram G`) and to
`0` otherwise, within `time G C` instructions and `alloc G C` cells. Memory below `f` is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 194) {n n' f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {C : CosetF n n'} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpg : MatAt w x.mem (x.regs pg) G f)
    (hpc : CosetAt w x.mem (x.regs pc) C f) (hfit : Fits w (f + alloc G C)) :
    ∃ y, ExecWithin w program x y (time G C) ∧
      y.regs flag = (if pfGuard G C then 1 else 0) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc G C ∧
      (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  have hpc' := hpc
  rw [hPC] at hpc'
  obtain ⟨hC4, hCd, hCs, -, hCg⟩ := hpc'
  have hal : alloc G C = GuardRankW.alloc n C.d (famBits C.src) + GramW.alloc n C.d (βG G C) +
      GensTestW.alloc C.gens.length C.d (βI G C) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have fPC1 : Fits w (PC + 1) := hfit.of_le (by omega)
  have fPC3 : Fits w (PC + 3) := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  unfold program
  wram_exec [hPC, hCd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hL : VecListAt w x₁.mem (x₁.regs kPl) (List.ofFn C.src).get f := by
    have e : x₁.regs kPl = x.mem (PC + 1) := by subst hx₁; wram_simp
    rw [e, em₁]; exact SpanBasisW.vecListAt_ofFn hCs
  have hLb : ∀ v ∈ List.ofFn C.src, ∀ j, ratBits (v j) ≤ famBits C.src := by
    intro v hv j
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
    exact ratBits_le_famBits C.src k j
  wram_call (GuardRankW.exec hw (x₁.comap (natBank (k := 180) (n := 194) (by norm_num)))
      (n := n) (L := List.ofFn C.src) (f := f) (N := C.d) (β := famBits C.src)
      (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs kFr = f; subst hx₁; wram_simp [hf])
      hL (by rw [List.length_ofFn]) hLb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hrk₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hrk₂' : y₂.regs kRk = rankF (List.ofFn C.src) := hrk₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs kFr = v := ⟨_, rfl⟩
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + GuardRankW.alloc n C.d (famBits C.src) := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin 194, 180 ≤ r.val → y₂.regs r = x₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y2dd : y₂.regs dd = C.d := by rw [k₂ dd (by decide)]; subst hx₁; wram_simp
  have y2zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide)]; subst hx₁; wram_simp
  by_cases hrank : rankF (List.ofFn C.src) = C.d
  · -- the rank test passes: `Q` and the isometry test
    have hrk₃ : y₂.regs kRk = C.d := hrk₂'.trans hrank
    have y2pg : y₂.regs pg = x.regs pg := by rw [k₂ pg (by decide)]; subst hx₁; wram_simp
    have y2pc : y₂.regs pc = PC := by rw [k₂ pc (by decide)]; subst hx₁; wram_simp [hPC]
    have y2beta : y₂.regs beta = radix w := by
      rw [k₂ beta (by decide)]; subst hx₁; wram_simp [hbeta]
    have y2half : y₂.regs half = w / 2 := by
      rw [k₂ half (by decide)]; subst hx₁; wram_simp [hhalf]
    have y2pgens : y₂.regs pgens = x.mem (PC + 3) := by
      rw [k₂ pgens (by decide)]; subst hx₁; wram_simp
    wram_exec [hrk₃, y2dd, hF₂, y2pg, y2pc, y2beta, y2half]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    wram_call (GramW.exec hw (x₃.comap (natBank (k := 134) (n := 194) (by norm_num)))
        (G := G) (C := C) (f := F₂) (β := βG G C)
        (by show x₃.regs gBeta = radix w; subst hx₃; wram_simp)
        (by show x₃.regs gHalf = w / 2; subst hx₃; wram_simp)
        (by show x₃.regs gFr = F₂; subst hx₃; wram_simp)
        (by show MatAt w x₃.mem (x₃.regs gPG) G F₂
            rw [em₃]; subst hx₃; wram_simp
            exact RatVec.matAt_mono (hpg.mono_mem m₂) hlo₂')
        (by show CosetAt w x₃.mem (x₃.regs gPc) C F₂
            rw [em₃]; subst hx₃; wram_simp
            rw [← hPC]; exact (hpc.mono_mem m₂).mono hlo₂')
        (fun i j => (ratBits_le_matBits G i j).trans (le_max_left _ _))
        (fun k i => (ratBits_le_famBits C.src k i).trans (le_max_right _ _))
        (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hQ₄, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
    obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs gFr = v := ⟨_, rfl⟩
    have hres₄' : y₄.regs gRes = F₂ := hres₄
    have hQ₄' : MatAt w y₄.mem F₂ (C.gram G) F₄ := by rw [← hF₄]; exact hQ₄
    have hhi₄' : F₄ ≤ F₂ + GramW.alloc n C.d (βG G C) := by rw [← hF₄]; exact hhi₄
    have hlo₄ : F₂ < F₄ := by have := hQ₄'.1; omega
    have k₄ : ∀ r : Fin 194, 134 ≤ r.val → y₄.regs r = x₃.regs r :=
      fun r hr => hout₄ r (natBank_ne _ hr)
    have m₄ : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
      rw [hmem₄ c (by omega), em₃, m₂ c hc]
    have y4pgens : y₄.regs pgens = x.mem (PC + 3) := by
      rw [k₄ pgens (by decide)]; subst hx₃; wram_simp [y2pgens]
    have y4beta : y₄.regs beta = radix w := by
      rw [k₄ beta (by decide)]; subst hx₃; wram_simp [y2beta]
    have y4half : y₄.regs half = w / 2 := by
      rw [k₄ half (by decide)]; subst hx₃; wram_simp [y2half]
    wram_exec [hres₄', hF₄, y4pgens, y4beta, y4half]
    refine WP.name fun x₅ hx₅ => ?_
    have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
    have hQb : ∀ i j, ratBits (C.gram G i j) ≤ βI G C := fun i j =>
      (ratBits_le_matBits (C.gram G) i j).trans (le_max_left _ _)
    have hSb : ∀ g ∈ C.gens, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ βI G C := fun g hg i j =>
      (ratBits_le_intMatBits g.1 i j).trans ((le_lmax (List.mem_map_of_mem
        (f := fun g : GL (Fin C.d) ℤ => intMatBits g.1) hg)).trans (le_max_right _ _))
    wram_call (GensTestW.exec hw (x₅.comap (natBank (k := 147) (n := 194) (by norm_num)))
        (d := C.d) (f := F₄) (β := βI G C) (Q := C.gram G) (S := C.gens)
        (by show x₅.regs sBeta = radix w; subst hx₅; wram_simp)
        (by show x₅.regs sHalf = w / 2; subst hx₅; wram_simp)
        (by show x₅.regs sFr = F₄; subst hx₅; wram_simp)
        (by show GLListAt w x₅.mem (x₅.regs sPl) C.gens F₄
            rw [em₅]; subst hx₅; wram_simp
            exact (hCg.mono_mem m₄).mono (by omega))
        (by show MatAt w x₅.mem (x₅.regs sPq) (C.gram G) F₄
            rw [em₅]; subst hx₅; wram_simp; exact hQ₄')
        hQb hSb (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₆ ⟨⟨hfl₆, hlo₆, hhi₆, hmem₆⟩, -⟩
    have hfl₆' : y₆.regs sFlag = if ∀ g ∈ C.gens, IsQIsometry (C.gram G) g then 1 else 0 :=
      hfl₆
    obtain ⟨F₆, hF₆⟩ : ∃ v, y₆.regs sFr = v := ⟨_, rfl⟩
    have hlo₆' : F₄ ≤ F₆ := by rw [← hF₆]; exact hlo₆
    have hhi₆' : F₆ ≤ F₄ + GensTestW.alloc C.gens.length C.d (βI G C) := by
      rw [← hF₆]; exact hhi₆
    wram_exec [hfl₆', hF₆]
    have hg : (if ∀ g ∈ C.gens, IsQIsometry (C.gram G) g then 1 else 0) =
        if pfGuard G C then 1 else 0 := by
      by_cases h : ∀ g ∈ C.gens, IsQIsometry (C.gram G) g
      · rw [ite_eq_left h, ite_eq_left ⟨hrank, h⟩]
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
    refine ⟨by unfold time; omega, by wram_simp; exact hg, by wram_simp; omega,
      by wram_simp; omega, fun c hc => by wram_simp; rw [hmem₆ c (by omega), em₅, m₄ c hc]⟩
  · -- the rank test fails
    have hne : y₂.regs kRk ≠ y₂.regs dd := by rw [hrk₂', y2dd]; exact hrank
    wram_exec [hne, y2zero]
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact m₂ c hc⟩
    wram_simp
    rw [ite_eq_right fun h => hrank h.1]

end GuardW


/-! ### The total point filter -/

section Total

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle} {MC : MembershipCode M} {CLC : CanonLabelingCode CL}
  {L10 : Lemma10Code M P16 O15 O11 O6 OL}

/-- Bank register `GuardW.pg`. -/
abbrev uPg : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨180, by omega⟩
/-- Bank register `GuardW.pc`. -/
abbrev uPc : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨181, by omega⟩
/-- Bank register `GuardW.beta`. -/
abbrev uBeta : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨182, by omega⟩
/-- Bank register `GuardW.half`. -/
abbrev uHalf : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨183, by omega⟩
/-- Bank register `GuardW.frontier`. -/
abbrev uFr : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨184, by omega⟩
/-- Bank register `GuardW.flag`. -/
abbrev uFlag : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448) := ⟨185, by omega⟩

/-- **The total point filter on the word RAM**: the guard (`GuardW`, in the bank), then the point
filter under validity (`vprogram`) if it holds, and the record `none` otherwise. It depends only on
the cited codes `MC`, `CLC`, `L10`. -/
def tprogram (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    Code .standard (L10.r + JTransW.bk MC CLC + MC.r + 448) := ram[
  uPg ← pg; uPc ← pc; uBeta ← beta; uHalf ← half; uFr ← frontier;
  ⟪GuardW.program.rename (lowBank MC CLC L10 (k := 194) (by omega))⟫;
  frontier ← uFr; t ← uFlag; one ← #1;
  if t = one then [ ⟪vprogram MC CLC L10⟫ ] else [ zero ← #0; two ← #2; ⟪noneRec MC CLC L10⟫ ] ]

/-- **The instruction bound of the total point filter** (it also bounds the cells allocated):
the guard (instructions and cells) and the point filter under validity. -/
def ttime (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) : ℕ :=
  GuardW.time G C + GuardW.alloc G C + vtime MC CLC L10 w G G' C X Y + 30

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **The total point filter on the word RAM** (refines `guardedPF (pointFilterOf …)` on every
represented input). For `w ≥ 2`, positive definite `G` at `pg` (`MatAt`), a coset `C` at `pc`
(`CosetAt`) and record lists `X` at `px`, `Y` at `py`, all below the frontier `f`, and
`f + ttime …` fitting a word, the program writes the record of
`(guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)).run G G' C X Y` and leaves its
address in `res`, within `ttime …` instructions; the frontier stays in `[f, f + ttime …]`; memory
below `f`, the radix and `half` are unchanged. -/
theorem texec (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (L10.r + JTransW.bk MC CLC + MC.r + 448)) {n n' f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hGpd : G.PosDef) (hG : MatAt w x.mem (x.regs pg) G f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs px) X f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs py) Y f)
    (hfit : Fits w (f + ttime MC CLC L10 w G G' C X Y)) :
    ∃ y, ExecWithin w (tprogram MC CLC L10) x y (ttime MC CLC L10 w G G' C X Y) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs res)
        ((guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)).run G G' C X Y)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + ttime MC CLC L10 w G G' C X Y ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have htime : ttime MC CLC L10 w G G' C X Y =
      GuardW.time G C + GuardW.alloc G C + vtime MC CLC L10 w G G' C X Y + 30 := rfl
  unfold tprogram
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ uPg := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 180; omega)
    have n₂ : r ≠ uPc := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 181; omega)
    have n₃ : r ≠ uBeta := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 182; omega)
    have n₄ : r ≠ uHalf := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 183; omega)
    have n₅ : r ≠ uFr := Fin.ne_of_val_ne (by show (r : ℕ) ≠ 184; omega)
    subst hx₁; wram_simp
  wram_call (GuardW.exec hw (x₁.comap (lowBank MC CLC L10 (k := 194) (by omega))) (G := G)
      (C := C) (f := f)
      (by show x₁.regs uBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs uHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs uFr = f; subst hx₁; wram_simp)
      (by show MatAt w x₁.mem (x₁.regs uPg) G f
          rw [em₁]; subst hx₁; wram_simp; exact hG)
      (by show CosetAt w x₁.mem (x₁.regs uPc) C f
          rw [em₁]; subst hx₁; wram_simp; exact hC)
      (hfit.of_le (by rw [htime]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hlo₂, hhi₂, hmem₂⟩, hout₂⟩
  have hfl₂' : y₂.regs uFlag = if pfGuard G C then 1 else 0 := hfl₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs uFr = v := ⟨_, rfl⟩
  have hlo₂' : f ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ f + GuardW.alloc G C := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ r : Fin (L10.r + JTransW.bk MC CLC + MC.r + 448),
      L10.r + JTransW.bk MC CLC + MC.r + 400 ≤ r.val → y₂.regs r = x.regs r :=
    fun r hr => by rw [hout₂ r (natBank_ne _ (by omega)), g₁ r hr]
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y2beta : y₂.regs beta = x.regs beta := k₂ beta (by simp)
  have y2half : y₂.regs half = x.regs half := k₂ half (by simp)
  have y2pg : y₂.regs pg = x.regs pg := k₂ pg (by simp)
  have y2pc : y₂.regs pc = x.regs pc := k₂ pc (by simp)
  have y2px : y₂.regs px = x.regs px := k₂ px (by simp)
  have y2py : y₂.regs py = x.regs py := k₂ py (by simp)
  by_cases hg : pfGuard G C
  · rw [ite_eq_left hg] at hfl₂'
    wram_exec [hfl₂', hF₂]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have m₃ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by rw [em₃, m₂ c hc]
    have hQpd := posDef_gram_of_pfGuard hGpd hg
    wram_call (vexec (MC := MC) (CLC := CLC) (L10 := L10) hHM hGK hRob hw y₃ (f := F₂) (G := G)
        (G' := G') (C := C) (X := X) (Y := Y)
        (by subst hy₃; wram_simp [y2beta, hbeta])
        (by subst hy₃; wram_simp [y2half, hhalf])
        (by subst hy₃; wram_simp)
        hQpd hg.2
        (by have e : y₃.regs pg = x.regs pg := by subst hy₃; wram_simp [y2pg]
            rw [e]; exact RatVec.matAt_mono (hG.mono_mem m₃) hlo₂')
        (by have e : y₃.regs pc = x.regs pc := by subst hy₃; wram_simp [y2pc]
            rw [e]; exact (hC.mono_mem m₃).mono hlo₂')
        (by have e : y₃.regs px = x.regs px := by subst hy₃; wram_simp [y2px]
            rw [e]; exact (hX.mono_mem m₃).mono hlo₂')
        (by have e : y₃.regs py = x.regs py := by subst hy₃; wram_simp [y2py]
            rw [e]; exact (hY.mono_mem m₃).mono hlo₂')
        (hfit.of_le (by rw [htime]; omega)))
      with y₄ ⟨hout₄, hlo₄, hhi₄, hmem₄, hb₄, hh₄⟩
    refine ⟨by rw [htime]; omega, ?_, by omega, by rw [htime]; omega,
      fun c hc => by rw [hmem₄ c (by omega), m₃ c hc], ?_, ?_⟩
    · rw [guardedPF_run_of_guard _ hg]; exact hout₄
    · rw [hb₄]; subst hy₃; wram_simp [y2beta]
    · rw [hh₄]; subst hy₃; wram_simp [y2half]
  · rw [ite_eq_right hg] at hfl₂'
    wram_exec [hfl₂', hF₂]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    wram_call (noneRec_exec (MC := MC) (CLC := CLC) (L10 := L10) y₃ (F := F₂)
        (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
        (hfit.of_le (by rw [htime]; omega)))
      with y₄ ⟨hres₄, hm0₄, hfr₄, hmem₄, hk₄⟩
    refine ⟨by rw [htime]; omega, ?_, by rw [hfr₄]; omega, by rw [hfr₄, htime]; omega,
      fun c hc => by rw [hmem₄ c (by omega), em₃, m₂ c hc], ?_, ?_⟩
    · rw [guardedPF_run_of_not_guard _ hg, hres₄, hfr₄]
      exact ⟨le_rfl, hm0₄⟩
    · rw [hk₄ beta (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))]
      subst hy₃; wram_simp [y2beta]
    · rw [hk₄ half (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))]
      subst hy₃; wram_simp [y2half]

/-- The registers of the point filter's contract are distinct. -/
theorem roles_nodup_pf :
    [pg (MC := MC) (CLC := CLC) (L10 := L10), pg', pc, px, py, beta, half, frontier, res].Nodup := by
  simp [Fin.ext_iff]

/-- **Corollary 1 on the word RAM under validity** (`PointFilterCodeV` for `pointFilterOf`): the
program `vprogram MC CLC L10` with the bound `vtime`, for the cited codes `MC` (membership),
`CLC` (canonical labeling) and `L10` (Lemma 10). Hypotheses of Lemma 10: `HalasiMaroti`,
`GuralnickKantor`, `RobinsonBound`. -/
def pointFilterCodeV (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (MC : MembershipCode M) (CLC : CanonLabelingCode CL) (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    PointFilterCodeV (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL) where
  r := L10.r + JTransW.bk MC CLC + MC.r + 448
  code := vprogram MC CLC L10
  pg := pg
  pg' := pg'
  pc := pc
  px := px
  py := py
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := roles_nodup_pf
  time := vtime MC CLC L10
  exec := by
    intro w x n n' f G G' C X Y hw hbeta hhalf hf _ _ hQpd hgQ hpg _ hpc hpx hpy hfit
    obtain ⟨y, hy, hout, hlo, hhi, hmem, hb, hh⟩ :=
      vexec hHM hGK hRob hw x hbeta hhalf hf hQpd hgQ hpg hpc hpx hpy hfit
    refine ⟨y, hy, hout, hlo, hhi, hmem, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hb
    · exact hh

/-- **Corollary 1 on the word RAM** (total; `ShellCoW.PointFilterCode` for the guarded point filter
`guardedPF (pointFilterOf …)`): the program `tprogram MC CLC L10` with the bound `ttime`, for the
cited codes `MC` (membership), `CLC` (canonical labeling) and `L10` (Lemma 10). Its contract holds
on all represented inputs (`G`, `G'` positive definite), with no validity hypothesis on the coset.
Hypotheses of Lemma 10: `HalasiMaroti`, `GuralnickKantor`, `RobinsonBound`. -/
def pointFilterCodeOf (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (MC : MembershipCode M) (CLC : CanonLabelingCode CL) (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    ShellCoW.PointFilterCode (guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)) where
  r := L10.r + JTransW.bk MC CLC + MC.r + 448
  code := tprogram MC CLC L10
  pg := pg
  pg' := pg'
  pc := pc
  px := px
  py := py
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := roles_nodup_pf
  time := ttime MC CLC L10
  exec := by
    intro w x n n' f G G' C X Y hw hbeta hhalf hf hGpd _ hpg _ hpc hpx hpy hfit
    obtain ⟨y, hy, hout, hlo, hhi, hmem, hb, hh⟩ :=
      texec hHM hGK hRob hw x hbeta hhalf hf hGpd hpg hpc hpx hpy hfit
    refine ⟨y, hy, hout, hlo, hhi, hmem, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hb
    · exact hh

/-- **The program of the total point filter depends only on the cited codes** (`rfl`): neither the
instance data nor the hypotheses of Lemma 10 enter it. -/
theorem pointFilterCodeOf_code (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    (pointFilterCodeOf hHM hGK hRob MC CLC L10).code = tprogram MC CLC L10 :=
  rfl

/-- The program of the point filter under validity depends only on the cited codes (`rfl`). -/
theorem pointFilterCodeV_code (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) :
    (pointFilterCodeV hHM hGK hRob MC CLC L10).code = vprogram MC CLC L10 :=
  rfl

end Total

end PointFilterW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP

namespace WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace PointFilterW

open Algorithm

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- **The Lemma 10 code of `Lemma10W` as a `Lemma10Code`** (`Lemma10W.exec_citedRun`, with the
bound `Lemma10W.ctime`). The program reads only `S` (at `pS`) and `d`; the pointers to the rows of
`Q` and to `S` with inverses are accepted and left untouched. -/
def lemma10Code (K : Lemma10W.Codes M P16 O15 O11 O6 OL) : Lemma10Code M P16 O15 O11 O6 OL where
  r := 64 + Lemma10W.bkSize K
  code := Lemma10W.program K
  dd := Lemma10W.dd
  pq := Lemma10W.pq
  pl := Lemma10W.pS
  ph := Lemma10W.ph
  beta := Lemma10W.beta
  half := Lemma10W.half
  frontier := Lemma10W.frontier
  resM := Lemma10W.resM
  resGl := Lemma10W.resG
  resGp := Lemma10W.resGP
  resP := Lemma10W.resP
  resT := Lemma10W.resT
  roles_nodup := Lemma10W.roles_nodup K
  time := fun _ {_} Q S => Lemma10W.ctime K Q S
  exec := fun {_} x {_ _ _ _} hw hbeta hhalf hf hd _ hS _ hQ hSQ hfit =>
    Lemma10W.exec_citedRun K x hw hbeta hhalf hf hd hS hQ hSQ hfit

/-- **Corollary 1 on the word RAM from the cited codes** (total `ShellCoW.PointFilterCode` for
`guardedPF (pointFilterOf …)`): `pointFilterCodeOf` with the Lemma 10 code `lemma10Code K` of
`Lemma10W`, a membership code `MC` (for the pruning of the union step; `K.CM` may be used) and a
canonical labeling code `CLC`. -/
def pointFilterCodeOfCodes (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    ShellCoW.PointFilterCode (guardedPF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL)) :=
  pointFilterCodeOf hHM hGK hRob MC CLC (lemma10Code K)

/-- The program of `pointFilterCodeOfCodes` depends only on the cited codes (`rfl`). -/
theorem pointFilterCodeOfCodes_code (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    (pointFilterCodeOfCodes hHM hGK hRob MC CLC K).code = tprogram MC CLC (lemma10Code K) :=
  rfl

end PointFilterW

end WordRAM

end SingleExponentialLIP
