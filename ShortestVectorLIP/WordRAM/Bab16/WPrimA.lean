import ShortestVectorLIP.WordRAM.Bab16.WConv
import ShortestVectorLIP.WordRAM.Bignum.Add
import ShortestVectorLIP.WordRAM.Bignum.Sub

/-!
# [Bab16], route A, stage 2: scalar and pointer primitives

The word-RAM code of the primitives of graph-iso-lean's cost language that act on single words or
allocate one cell (`docs/notes/Bab16-comp-handoff.md`, §3): `unit`, literals, the Boolean
operations, `add`, `sub`, `natEq`, `natLt` (on multi-word blocks, with the library routines
`NatAdd`, `NatSub` and `NatCmp`), and `pair`, `fst`, `snd`, `none`, `some`, `nil`, `cons`. Each
takes its arguments in `a0`, `a1` and leaves its result in `accR`; each spec states the result
representation and `Grows` (allocation only at the frontier). No numbered lemma of the paper
corresponds to this file; it serves the removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-- A run of a program that keeps `keepRegs`, moves the frontier forward by at most `T` and
changes no memory below it, grows its data. -/
theorem exists_grows {w T : ℕ} {c : Code .standard R} {x : Data R} {P : Data R → Prop}
    (hc : KeepsAll c)
    (h : ∃ y, ExecWithin w c x y T ∧ x.regs frontier ≤ y.regs frontier ∧
      y.regs frontier ≤ x.regs frontier + T ∧ (∀ a < x.regs frontier, y.mem a = x.mem a) ∧ P y) :
    ∃ y, ExecWithin w c x y T ∧ Grows x y T ∧ P y := by
  obtain ⟨y, hy, h1, h2, h3, hP⟩ := h
  exact ⟨y, hy, ⟨h1, h2, h3, ExecWithin.keepAll hc hy⟩, hP⟩

/-! ### Scalars -/

/-- `unit`. -/
def unitP : Code .standard R := ram[ accR ← zero ]

/-- A literal `k`, as a fresh block. -/
def natLitP (k : ℕ) : Code .standard R := ram[ t9 ← #k; ⟪ofWordC⟫; accR ← t8 ]

/-- A Boolean literal. -/
def boolLitP (b : Bool) : Code .standard R := ram[ accR ← #(b.toNat) ]

/-- Negation. -/
def notP : Code .standard R := ram[ accR ← one - a0 ]

/-- Conjunction. -/
def andP : Code .standard R := ram[ accR ← a0 * a1 ]

/-- Disjunction. -/
def orP : Code .standard R := ram[ if a0 = one then [ accR ← one ] else [ accR ← a1 ] ]

theorem unitP_spec {w : ℕ} {x : Data R} :
    ∃ y, ExecWithin w unitP x y 1 ∧ Grows x y 1 ∧
      ValAt w y.mem (y.regs frontier) .unit () (y.regs accR) := by
  refine exists_grows (by decide) ?_
  unfold unitP
  wram_exec
  exact ⟨by wfin, by wfin, fun a _ => by wram_simp, trivial⟩

theorem keepsAll_natLitP (k : ℕ) : KeepsAll (natLitP k) := (by decide : KeepsAll (natLitP 0))

theorem natLitP_spec {w k : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) (hk : Fits w k)
    (hfit : Fits w (x.regs frontier + 4)) :
    ∃ y, ExecWithin w (natLitP k) x y 42 ∧ Grows x y 42 ∧
      ValAt w y.mem (y.regs frontier) .nat k (y.regs accR) := by
  refine exists_grows (keepsAll_natLitP k) ?_
  unfold natLitP
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hg₁ : Glob w y₁ := by
    obtain ⟨hb, ho, hz, hf⟩ := hg
    subst hy₁
    exact ⟨by wram_simp [hb], by wram_simp [ho], by wram_simp [hz], by wram_simp [hf]⟩
  have hf₁ : y₁.regs frontier = x.regs frontier := by subst hy₁; wram_simp
  have hm₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (ofWordC_spec hw hg₁ (v := k) (by subst hy₁; wram_simp) hk (by rw [hf₁]; exact hfit))
    with y ⟨h8, hnat, hlt, hle, hmem, hout⟩
  wram_exec [h8]
  rw [hf₁] at h8 hnat hlt hle hmem
  refine ⟨by wfin, by wfin, fun a ha => ?_, ?_⟩
  · wram_simp [hmem a ha, hm₁]
  · wram_simp [h8, hf₁]
    exact hnat

theorem keepsAll_boolLitP (b : Bool) : KeepsAll (boolLitP b) := by cases b <;> decide

theorem boolLitP_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} (b : Bool) :
    ∃ y, ExecWithin w (boolLitP b) x y 1 ∧ Grows x y 1 ∧
      ValAt w y.mem (y.regs frontier) .bool b (y.regs accR) := by
  have hb : Fits w b.toNat := by
    cases b
    · exact fits_zero w
    · exact fits_one (by omega)
  refine exists_grows (keepsAll_boolLitP b) ?_
  unfold boolLitP
  wram_exec
  exact ⟨by wfin, by wfin, fun a _ => by wram_simp, by wram_simp; rfl⟩

theorem notP_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {b : Bool}
    (hb : ValAt w x.mem (x.regs frontier) .bool b (x.regs a0)) :
    ∃ y, ExecWithin w notP x y 1 ∧ Grows x y 1 ∧
      ValAt w y.mem (y.regs frontier) .bool (!b) (y.regs accR) := by
  obtain ⟨-, ho, -, -⟩ := hg
  change x.regs a0 = b.toNat at hb
  have h1 : Fits w 1 := fits_one (by omega)
  refine exists_grows (by decide) ?_
  unfold notP
  cases b <;> wram_exec [ho, hb, Bool.toNat_false, Bool.toNat_true] <;>
    exact ⟨by wfin, by wfin, fun a _ => by wram_simp, by wram_simp; rfl⟩

theorem andP_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} {b c : Bool}
    (hb : ValAt w x.mem (x.regs frontier) .bool b (x.regs a0))
    (hc : ValAt w x.mem (x.regs frontier) .bool c (x.regs a1)) :
    ∃ y, ExecWithin w andP x y 1 ∧ Grows x y 1 ∧
      ValAt w y.mem (y.regs frontier) .bool (b && c) (y.regs accR) := by
  change x.regs a0 = b.toNat at hb
  change x.regs a1 = c.toNat at hc
  have h1 : Fits w 1 := fits_one (by omega)
  refine exists_grows (by decide) ?_
  unfold andP
  cases b <;> cases c <;> wram_exec [hb, hc, Bool.toNat_false, Bool.toNat_true] <;>
    exact ⟨by wfin, by wfin, fun a _ => by wram_simp, by wram_simp; rfl⟩

theorem orP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {b c : Bool}
    (hb : ValAt w x.mem (x.regs frontier) .bool b (x.regs a0))
    (hc : ValAt w x.mem (x.regs frontier) .bool c (x.regs a1)) :
    ∃ y, ExecWithin w orP x y 3 ∧ Grows x y 3 ∧
      ValAt w y.mem (y.regs frontier) .bool (b || c) (y.regs accR) := by
  obtain ⟨-, ho, -, -⟩ := hg
  change x.regs a0 = b.toNat at hb
  change x.regs a1 = c.toNat at hc
  refine exists_grows (by decide) ?_
  unfold orP
  cases b <;> cases c <;> wram_exec [hb, hc, ho, Bool.toNat_false, Bool.toNat_true] <;>
    exact ⟨by wfin, by wfin, fun a _ => by wram_simp, by wram_simp; rfl⟩

/-! ### Multi-word arithmetic -/

/-- The bank map of `NatAdd`. -/
abbrev bank14 : Fin 14 → Fin R := bank (by decide)

/-- The bank map of `NatSub`. -/
abbrev bank16 : Fin 16 → Fin R := bank (by decide)

/-- Addition of the blocks at `a0` and `a1`. -/
def addP : Code .standard R := ram[
  k0 ← a0; k1 ← a1; k2 ← beta; k3 ← frontier; ⟪NatAdd.program.rename bank14⟫; accR ← k4;
  frontier ← k3 ]

theorem addP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {A B : ℕ}
    (hA : ValAt w x.mem (x.regs frontier) .nat A (x.regs a0))
    (hB : ValAt w x.mem (x.regs frontier) .nat B (x.regs a1))
    (hDA : digitLen w A ≤ D) (hDB : digitLen w B ≤ D)
    (hfit : Fits w (x.regs frontier + (20 * D + 30))) :
    ∃ y, ExecWithin w addP x y (20 * D + 30) ∧ Grows x y (20 * D + 30) ∧
      ValAt w y.mem (y.regs frontier) .nat (A + B) (y.regs accR) := by
  obtain ⟨hb, -, -, -⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs a0 = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs a1 = p := ⟨_, rfl⟩
  change NatAt w x.mem _ A _ at hA
  change NatAt w x.mem _ B _ at hB
  rw [hf, hpA] at hA
  rw [hf, hpB] at hB
  rw [hf] at hfit
  refine exists_grows (by decide) ?_
  unfold addP
  wram_exec [hpA, hpB, hb, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (NatAdd.exec hw (y₁.comap bank14) (A := A) (B := B) (f := f)
    (by show y₁.regs k2 = radix w; subst hy₁; wram_simp)
    (by show y₁.regs k3 = f; subst hy₁; wram_simp)
    (by show Holds w y₁.mem (y₁.regs k0) A; rw [em₁]; subst hy₁; wram_simp; exact hA.1)
    (by show blockEnd w (y₁.regs k0) A ≤ f; subst hy₁; wram_simp; exact hA.2)
    (by show Holds w y₁.mem (y₁.regs k1) B; rw [em₁]; subst hy₁; wram_simp; exact hB.1)
    (by show blockEnd w (y₁.regs k1) B ≤ f; subst hy₁; wram_simp; exact hB.2)
    (hfit.of_le (by unfold NatAdd.alloc; omega)))
    renamed (bank_injective (k := 14) (by decide)) with
    y ⟨⟨hres, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
  replace hres : y.regs k4 = f := hres
  replace hlo : blockEnd w f (A + B) ≤ y.regs k3 := hlo
  replace hhi : y.regs k3 ≤ f + NatAdd.alloc (digitLen w A) (digitLen w B) := hhi
  have hT : NatAdd.time (digitLen w A) (digitLen w B) ≤ 20 * D + 20 := by
    unfold NatAdd.time
    have : max (digitLen w A) (digitLen w B) ≤ D := max_le hDA hDB
    omega
  have hal : NatAdd.alloc (digitLen w A) (digitLen w B) ≤ D + 2 := by
    unfold NatAdd.alloc
    have : max (digitLen w A) (digitLen w B) ≤ D := max_le hDA hDB
    omega
  wram_exec [hres]
  simp only [hf]
  unfold blockEnd at hlo
  refine ⟨by wfin, by wfin, fun a ha => ?_, ?_⟩
  · wram_simp [hmem a ha, em₁]
  · wram_simp
    exact ⟨hH, by unfold blockEnd; omega⟩

/-- Truncated subtraction of the blocks at `a0` and `a1`: `0` (a fresh block `[0]`) if the first
is smaller, and `NatSub` otherwise. -/
def subP : Code .standard R := ram[
  k0 ← a0; k1 ← a1; ⟪cmpC⟫;
  if t8 = zero then [ t0 ← frontier; *t0 ← zero; accR ← t0; frontier ← t0 + one ]
  else [ k2 ← a0; k3 ← a1; k4 ← beta; k0 ← frontier; ⟪NatSub.program.rename bank16⟫;
    accR ← k1; frontier ← k0 ] ]

theorem subP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {A B : ℕ}
    (hA : ValAt w x.mem (x.regs frontier) .nat A (x.regs a0))
    (hB : ValAt w x.mem (x.regs frontier) .nat B (x.regs a1))
    (hDA : digitLen w A ≤ D) (hDB : digitLen w B ≤ D)
    (hfit : Fits w (x.regs frontier + (60 * D + 60))) :
    ∃ y, ExecWithin w subP x y (60 * D + 60) ∧ Grows x y (60 * D + 60) ∧
      ValAt w y.mem (y.regs frontier) .nat (A - B) (y.regs accR) := by
  obtain ⟨hb, ho, hz, -⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs a0 = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs a1 = p := ⟨_, rfl⟩
  change NatAt w x.mem _ A _ at hA
  change NatAt w x.mem _ B _ at hB
  rw [hf, hpA] at hA
  rw [hf, hpB] at hB
  rw [hf] at hfit
  refine exists_grows (by decide) ?_
  unfold subP
  wram_exec [hpA, hpB]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hf₁ : y₁.regs frontier = f := by subst hy₁; wram_simp [hf]
  wram_call (cmpC_spec hw (x := y₁) (A := A) (B := B)
    (by rw [em₁, hf₁]; subst hy₁; wram_simp; exact hA)
    (by rw [em₁, hf₁]; subst hy₁; wram_simp; exact hB)
    (by rw [hf₁]; exact hfit.of_le (by omega)))
    with y₂ ⟨hord, hmem₂, hout₂⟩
  have hreg₂ : ∀ j : Fin R, 16 ≤ j.val → j ≠ t8 → y₂.regs j = x.regs j := by
    intro j hj h8
    rw [hout₂ j hj h8]
    have e0 := ne_bank hj k0
    have e1 := ne_bank hj k1
    subst hy₁
    wram_simp
  have hz₂ : y₂.regs zero = 0 := by rw [hreg₂ zero (by decide) (by decide), hz]
  have ho₂ : y₂.regs one = 1 := by rw [hreg₂ one (by decide) (by decide), ho]
  have hf₂ : y₂.regs frontier = f := by rw [hreg₂ frontier (by decide) (by decide), hf]
  have hb₂ : y₂.regs beta = radix w := by rw [hreg₂ beta (by decide) (by decide), hb]
  have ha₂ : y₂.regs a0 = pA := by rw [hreg₂ a0 (by decide) (by decide), hpA]
  have hb₂' : y₂.regs a1 = pB := by rw [hreg₂ a1 (by decide) (by decide), hpB]
  have hm₂ : y₂.mem = x.mem := by rw [hmem₂, em₁]
  have hcmp : 6 * (digitLen w A + digitLen w B) + 14 ≤ 12 * D + 14 := by omega
  by_cases hAB : A < B
  · have h8 : y₂.regs t8 = 0 := by rw [hord]; simp [hAB]
    have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
    wram_exec [h8, hz₂, hf₂, ho₂]
    simp only [hf]
    refine ⟨by wfin, by wfin, fun a ha => ?_, ?_⟩
    · wram_simp [hm₂]
    · wram_simp
      rw [Nat.sub_eq_zero_of_le hAB.le]
      exact ⟨holds_zero (by simp), by unfold blockEnd; simp⟩
  · have h8 : y₂.regs t8 ≠ 0 := by
      rw [hord]
      split_ifs <;> omega
    have hBA : B ≤ A := by omega
    wram_exec [h8, hz₂, hf₂, ho₂, ha₂, hb₂', hb₂]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = x.mem := by subst hy₃; wram_simp [hm₂]
    wram_call (NatSub.exec hw (y₃.comap bank16) (A := A) (B := B) (f := f)
      (by show y₃.regs k4 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs k0 = f; subst hy₃; wram_simp)
      (by show Holds w y₃.mem (y₃.regs k2) A; rw [em₃]; subst hy₃; wram_simp; exact hA.1)
      (by show blockEnd w (y₃.regs k2) A ≤ f; subst hy₃; wram_simp; exact hA.2)
      (by show Holds w y₃.mem (y₃.regs k3) B; rw [em₃]; subst hy₃; wram_simp; exact hB.1)
      (by show blockEnd w (y₃.regs k3) B ≤ f; subst hy₃; wram_simp; exact hB.2)
      hBA (hfit.of_le (by unfold NatSub.alloc; omega)))
      renamed (bank_injective (k := 16) (by decide)) with
      y ⟨⟨hres, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
    replace hres : y.regs k1 = f := hres
    replace hlo : blockEnd w f (A - B) ≤ y.regs k0 := hlo
    replace hhi : y.regs k0 ≤ f + NatSub.alloc (digitLen w A) (digitLen w B) := hhi
    have hT : NatSub.time (digitLen w A) (digitLen w B) ≤ 44 * D + 22 := by
      unfold NatSub.time; omega
    unfold NatSub.alloc at hhi
    wram_exec [hres]
    simp only [hf]
    unfold blockEnd at hlo
    refine ⟨by wfin, by wfin, fun a ha => ?_, ?_⟩
    · wram_simp [hmem a ha, em₃]
    · wram_simp
      exact ⟨hH, by unfold blockEnd; omega⟩

/-- Compare the blocks at `a0` and `a1`, the code in `t8`. -/
def cmpArgs : Code .standard R := ram[ k0 ← a0; k1 ← a1; ⟪cmpC⟫ ]

theorem cmpArgs_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} {A B : ℕ}
    (hA : ValAt w x.mem (x.regs frontier) .nat A (x.regs a0))
    (hB : ValAt w x.mem (x.regs frontier) .nat B (x.regs a1))
    (hDA : digitLen w A ≤ D) (hDB : digitLen w B ≤ D) (hfit : Fits w (x.regs frontier)) :
    ∃ y, ExecWithin w cmpArgs x y (12 * D + 16) ∧
      y.regs t8 = (if A < B then 0 else if A = B then 1 else 2) ∧ y.mem = x.mem ∧
      ∀ j : Fin R, 16 ≤ j.val → j ≠ t8 → y.regs j = x.regs j := by
  change NatAt w x.mem _ A _ at hA
  change NatAt w x.mem _ B _ at hB
  unfold cmpArgs
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have hf₁ : y₁.regs frontier = x.regs frontier := by subst hy₁; wram_simp
  wram_call (cmpC_spec hw (x := y₁) (A := A) (B := B)
    (by rw [em₁, hf₁]; subst hy₁; wram_simp; exact hA)
    (by rw [em₁, hf₁]; subst hy₁; wram_simp; exact hB) (by rw [hf₁]; exact hfit))
    with y₂ ⟨hord, hmem₂, hout₂⟩
  refine ⟨by omega, hord, by rw [hmem₂, em₁], fun j hj h8 => ?_⟩
  rw [hout₂ j hj h8]
  have e0 := ne_bank hj k0
  have e1 := ne_bank hj k1
  subst hy₁
  wram_simp

/-- Equality of the blocks at `a0` and `a1`. -/
def natEqP : Code .standard R := ram[
  ⟪cmpArgs⟫; if t8 = one then [ accR ← one ] else [ accR ← zero ] ]

/-- Order of the blocks at `a0` and `a1`. -/
def natLtP : Code .standard R := ram[
  ⟪cmpArgs⟫; if t8 = zero then [ accR ← one ] else [ accR ← zero ] ]

theorem natEqP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {A B : ℕ}
    (hA : ValAt w x.mem (x.regs frontier) .nat A (x.regs a0))
    (hB : ValAt w x.mem (x.regs frontier) .nat B (x.regs a1))
    (hDA : digitLen w A ≤ D) (hDB : digitLen w B ≤ D) (hfit : Fits w (x.regs frontier)) :
    ∃ y, ExecWithin w natEqP x y (12 * D + 20) ∧ Grows x y (12 * D + 20) ∧
      ValAt w y.mem (y.regs frontier) .bool (A == B) (y.regs accR) := by
  obtain ⟨-, ho, hz, -⟩ := hg
  refine exists_grows (by decide) ?_
  unfold natEqP
  wram_exec
  wram_call (cmpArgs_spec hw hA hB hDA hDB hfit) with y₂ ⟨hord, hmem₂, hout₂⟩
  have ho₂ : y₂.regs one = 1 := by rw [hout₂ one (by decide) (by decide), ho]
  have hz₂ : y₂.regs zero = 0 := by rw [hout₂ zero (by decide) (by decide), hz]
  have hf₂ := hout₂ frontier (by decide) (by decide)
  by_cases hAB : A = B
  · have h8 : y₂.regs t8 = 1 := by rw [hord]; simp [hAB]
    wram_exec [h8, ho₂, hz₂]
    refine ⟨by wfin [hf₂], by wfin [hf₂],
      fun a ha => by wram_simp [hmem₂], ?_⟩
    wram_simp
    rw [hAB, beq_self_eq_true]
    rfl
  · have h8 : y₂.regs t8 ≠ 1 := by rw [hord]; split_ifs <;> omega
    wram_exec [h8, ho₂, hz₂]
    refine ⟨by wfin [hf₂], by wfin [hf₂],
      fun a ha => by wram_simp [hmem₂], ?_⟩
    wram_simp
    rw [beq_false_of_ne hAB]
    rfl

theorem natLtP_spec {w D : ℕ} (hw : 2 ≤ w) {x : Data R} (hg : Glob w x) {A B : ℕ}
    (hA : ValAt w x.mem (x.regs frontier) .nat A (x.regs a0))
    (hB : ValAt w x.mem (x.regs frontier) .nat B (x.regs a1))
    (hDA : digitLen w A ≤ D) (hDB : digitLen w B ≤ D) (hfit : Fits w (x.regs frontier)) :
    ∃ y, ExecWithin w natLtP x y (12 * D + 20) ∧ Grows x y (12 * D + 20) ∧
      ValAt w y.mem (y.regs frontier) .bool (decide (A < B)) (y.regs accR) := by
  obtain ⟨-, ho, hz, -⟩ := hg
  refine exists_grows (by decide) ?_
  unfold natLtP
  wram_exec
  wram_call (cmpArgs_spec hw hA hB hDA hDB hfit) with y₂ ⟨hord, hmem₂, hout₂⟩
  have ho₂ : y₂.regs one = 1 := by rw [hout₂ one (by decide) (by decide), ho]
  have hz₂ : y₂.regs zero = 0 := by rw [hout₂ zero (by decide) (by decide), hz]
  have hf₂ := hout₂ frontier (by decide) (by decide)
  by_cases hAB : A < B
  · have h8 : y₂.regs t8 = 0 := by rw [hord]; simp [hAB]
    wram_exec [h8, ho₂, hz₂]
    refine ⟨by wfin [hf₂], by wfin [hf₂],
      fun a ha => by wram_simp [hmem₂], ?_⟩
    wram_simp
    simp [ValAt, hAB]
  · have h8 : y₂.regs t8 ≠ 0 := by rw [hord]; split_ifs <;> omega
    wram_exec [h8, ho₂, hz₂]
    refine ⟨by wfin [hf₂], by wfin [hf₂],
      fun a ha => by wram_simp [hmem₂], ?_⟩
    wram_simp
    simp [ValAt, hAB]

/-! ### Pointer primitives -/

/-- A pair cell `[a0, a1]`. -/
def pairP : Code .standard R := ram[
  t0 ← frontier; *t0 ← a0; t1 ← t0 + one; *t1 ← a1; accR ← t0; frontier ← t1 + one ]

/-- The first component. -/
def fstP : Code .standard R := ram[ accR ← *a0 ]

/-- The second component. -/
def sndP : Code .standard R := ram[ t0 ← a0 + one; accR ← *t0 ]

/-- The cell `[0]` (`none` and `nil`). -/
def noneP : Code .standard R := ram[ t0 ← frontier; *t0 ← zero; accR ← t0; frontier ← t0 + one ]

/-- The cell `[1, a0]` (`some`). -/
def someP : Code .standard R := ram[
  t0 ← frontier; *t0 ← one; t1 ← t0 + one; *t1 ← a0; accR ← t0; frontier ← t1 + one ]

/-- The cell `[1, a0, a1]` (`cons`). -/
def consP : Code .standard R := ram[
  t0 ← frontier; *t0 ← one; t1 ← t0 + one; *t1 ← a0; t2 ← t1 + one; *t2 ← a1; accR ← t0;
  frontier ← t2 + one ]

theorem pairP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a b : Ty} {u : a.denote}
    {v : b.denote} (hu : ValAt w x.mem (x.regs frontier) a u (x.regs a0))
    (hv : ValAt w x.mem (x.regs frontier) b v (x.regs a1)) (hfit : Fits w (x.regs frontier + 2)) :
    ∃ y, ExecWithin w pairP x y 6 ∧ Grows x y 6 ∧
      ValAt w y.mem (y.regs frontier) (.prod a b) (u, v) (y.regs accR) := by
  obtain ⟨-, ho, -, -⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hu hv hfit
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  refine exists_grows (by decide) ?_
  unfold pairP
  wram_exec [hf, ho]
  simp only [hf]
  refine ⟨by wfin, by wfin, fun a ha => by wram_simp, ?_⟩
  wram_simp
  have hm : ∀ q < f, Function.update (Function.update x.mem f (x.regs a0)) (f + 1) (x.regs a1) q
      = x.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨by omega, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_self]
    exact ValAt.mono hm (by omega) _ _ _ hu
  · rw [Function.update_self]
    exact ValAt.mono hm (by omega) _ _ _ hv

theorem fstP_spec {w : ℕ} {x : Data R} {a b : Ty} {p : a.denote × b.denote}
    (hp : ValAt w x.mem (x.regs frontier) (.prod a b) p (x.regs a0)) :
    ∃ y, ExecWithin w fstP x y 1 ∧ Grows x y 1 ∧
      ValAt w y.mem (y.regs frontier) a p.1 (y.regs accR) := by
  refine exists_grows (by decide) ?_
  unfold fstP
  wram_exec
  refine ⟨by wfin, by wfin, fun a ha => by wram_simp, ?_⟩
  wram_simp
  exact hp.2.1

theorem sndP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a b : Ty} {p : a.denote × b.denote}
    (hp : ValAt w x.mem (x.regs frontier) (.prod a b) p (x.regs a0))
    (hfit : Fits w (x.regs frontier)) :
    ∃ y, ExecWithin w sndP x y 2 ∧ Grows x y 2 ∧
      ValAt w y.mem (y.regs frontier) b p.2 (y.regs accR) := by
  obtain ⟨-, ho, -, -⟩ := hg
  have hf1 : Fits w (x.regs a0 + 1) := hfit.of_le (by have := hp.1; omega)
  refine exists_grows (by decide) ?_
  unfold sndP
  wram_exec [ho]
  refine ⟨by wfin, by wfin, fun a ha => by wram_simp, ?_⟩
  wram_simp
  exact hp.2.2

theorem noneP_spec {w : ℕ} {x : Data R} (hg : Glob w x) (a : Ty)
    (hfit : Fits w (x.regs frontier + 1)) :
    ∃ y, ExecWithin w noneP x y 4 ∧ Grows x y 4 ∧
      ValAt w y.mem (y.regs frontier) (.option a) none (y.regs accR) := by
  obtain ⟨-, ho, hz, -⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hfit
  refine exists_grows (by decide) ?_
  unfold noneP
  wram_exec [hf, ho, hz]
  simp only [hf]
  refine ⟨by wfin, by wfin, fun a ha => by wram_simp, ?_⟩
  wram_simp
  exact ⟨by omega, by simp⟩

theorem nilP_spec {w : ℕ} {x : Data R} (hg : Glob w x) (a : Ty)
    (hfit : Fits w (x.regs frontier + 1)) :
    ∃ y, ExecWithin w noneP x y 4 ∧ Grows x y 4 ∧
      ValAt w y.mem (y.regs frontier) (.list a) [] (y.regs accR) := by
  obtain ⟨y, hy, hgy, hv⟩ := noneP_spec hg a hfit
  exact ⟨y, hy, hgy, hv⟩

theorem someP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a : Ty} {v : a.denote}
    (hv : ValAt w x.mem (x.regs frontier) a v (x.regs a0)) (hfit : Fits w (x.regs frontier + 2)) :
    ∃ y, ExecWithin w someP x y 6 ∧ Grows x y 6 ∧
      ValAt w y.mem (y.regs frontier) (.option a) (some v) (y.regs accR) := by
  obtain ⟨-, ho, -, -⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hv hfit
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  refine exists_grows (by decide) ?_
  unfold someP
  wram_exec [hf, ho]
  simp only [hf]
  refine ⟨by wfin, by wfin, fun a ha => by wram_simp, ?_⟩
  wram_simp
  have hm : ∀ q < f, Function.update (Function.update x.mem f 1) (f + 1) (x.regs a0) q
      = x.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨by omega, by rw [Function.update_of_ne (by omega), Function.update_self], ?_⟩
  rw [Function.update_self]
  exact ValAt.mono hm (by omega) _ _ _ hv

theorem consP_spec {w : ℕ} {x : Data R} (hg : Glob w x) {a : Ty} {v : a.denote}
    {l : List a.denote} (hv : ValAt w x.mem (x.regs frontier) a v (x.regs a0))
    (hl : ValAt w x.mem (x.regs frontier) (.list a) l (x.regs a1))
    (hfit : Fits w (x.regs frontier + 3)) :
    ∃ y, ExecWithin w consP x y 8 ∧ Grows x y 8 ∧
      ValAt w y.mem (y.regs frontier) (.list a) (v :: l) (y.regs accR) := by
  obtain ⟨-, ho, -, -⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hv hl hfit
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  refine exists_grows (by decide) ?_
  unfold consP
  wram_exec [hf, ho]
  simp only [hf]
  refine ⟨by wfin, by wfin, fun a ha => by wram_simp, ?_⟩
  wram_simp
  have hm : ∀ q < f, Function.update (Function.update (Function.update x.mem f 1) (f + 1)
      (x.regs a0)) (f + 1 + 1) (x.regs a1) q = x.mem q := fun q hq => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]
    exact ValAt.mono hm (by omega) _ _ _ hv
  · rw [show f + 2 = f + 1 + 1 by omega, Function.update_self]
    exact ValAt.mono hm (by omega) _ _ _ hl

end ShortestVectorLIP.WordRAM.Bab16
