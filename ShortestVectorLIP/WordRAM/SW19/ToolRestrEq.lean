import ShortestVectorLIP.WordRAM.SW19.ToolLift

/-!
# [SW19] on the word RAM: equality of restrictions `restrEqTest` (M9, W1)

`Algorithm.SW19.restrEqTest O C C' B` decides `C|_B = C'|_B` (for groups stabilizing `B`,
`restrEqTestSpec_restrEqTest`) as `CanonTransporter.cosetEqTest` on the two lifted restrictions
`liftRestr O C B` and `liftRestr O C' B`. This file refines it on the word RAM. It proves no
numbered statement of [SW19] or of the paper.

`RestrEqTestW` (`13 + (64 + C.r)` registers; `LiftRestrW` and `ObjEqW.cosetEq` of
`WordRAM/Groups/CanonTransporter2.lean` share the bank `13 + j`): `LiftRestrW` twice, then the
coset comparison of the two coset nodes (`ObjEqW.cosetEq`: one membership call for the
representatives and one per generator, all scratch above the frontier, which it restores). The
flag `(restrEqTest O C C' B).toNat` is left in `flag`. For `s` bounding both generator counts:
`time C N s = 2 LiftRestrW.time C N s + ObjEqW.cosetEqTime C N N² + 40`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.SW19

namespace RestrEqTestW

open Algorithm.PermGroup

variable {O : MembershipOracle}

/-- The size of the shared bank: the register file of `ObjEqW` (the larger one). -/
abbrev bk (C : MembershipCode O) : ℕ := 64 + C.r

/-- Input: the address of `C` (`LCosetAt`; preserved). -/
abbrev pC {M : ℕ} : Fin (13 + M) := ⟨0, by omega⟩
/-- Input: the address of `C'` (`LCosetAt`; preserved). -/
abbrev pC' {M : ℕ} : Fin (13 + M) := ⟨1, by omega⟩
/-- Input: the address of `B` (`VSetAt`; preserved). -/
abbrev pB {M : ℕ} : Fin (13 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (13 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (13 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (13 + M) := ⟨5, by omega⟩
/-- Output: `1` if the restrictions are equal, `0` otherwise. -/
abbrev flag {M : ℕ} : Fin (13 + M) := ⟨6, by omega⟩
/-- The address of `liftRestr O C B`. -/
abbrev n1 {M : ℕ} : Fin (13 + M) := ⟨7, by omega⟩
/-- The address of `liftRestr O C' B`. -/
abbrev n2 {M : ℕ} : Fin (13 + M) := ⟨8, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (13 + M) := ⟨9, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (13 + M) := ⟨10, by omega⟩

theorem le_bk (C : MembershipCode O) : 29 + LiftRestrW.bk C ≤ bk C := by
  unfold bk LiftRestrW.bk PruneNodeW.bk
  omega

/-- `LiftRestrW` in the shared bank: register `j` is register `13 + j`. -/
def lbank (C : MembershipCode O) (j : Fin (29 + LiftRestrW.bk C)) : Fin (13 + bk C) :=
  ⟨13 + j.val, by have := j.2; have := le_bk C; omega⟩

/-- `ObjEqW` in the shared bank: register `j` is register `13 + j`. -/
def ebank (C : MembershipCode O) (j : Fin (64 + C.r)) : Fin (13 + bk C) :=
  ⟨13 + j.val, by have := j.2; unfold bk; omega⟩

section Roles

variable {C : MembershipCode O}

/-- Bank register `LiftRestrW.pC`. -/
abbrev lPc : Fin (13 + bk C) := lbank C LiftRestrW.pC
/-- Bank register `LiftRestrW.pB`. -/
abbrev lPb : Fin (13 + bk C) := lbank C LiftRestrW.pB
/-- Bank register `LiftRestrW.beta`. -/
abbrev lBeta : Fin (13 + bk C) := lbank C LiftRestrW.beta
/-- Bank register `LiftRestrW.half`. -/
abbrev lHalf : Fin (13 + bk C) := lbank C LiftRestrW.half
/-- Bank register `LiftRestrW.frontier`. -/
abbrev lFr : Fin (13 + bk C) := lbank C LiftRestrW.frontier
/-- Bank register `LiftRestrW.res`. -/
abbrev lRes : Fin (13 + bk C) := lbank C LiftRestrW.res
/-- Bank register `ObjEqW.beta`. -/
abbrev eBeta : Fin (13 + bk C) := ebank C (ObjEqW.beta (C := C))
/-- Bank register `ObjEqW.half`. -/
abbrev eHalf : Fin (13 + bk C) := ebank C (ObjEqW.half (C := C))
/-- Bank register `ObjEqW.frontier`. -/
abbrev eFr : Fin (13 + bk C) := ebank C (ObjEqW.frontier (C := C))
/-- Bank register `ObjEqW.one`. -/
abbrev eOne : Fin (13 + bk C) := ebank C (ObjEqW.one (C := C))
/-- Bank register `ObjEqW.zero`. -/
abbrev eZero : Fin (13 + bk C) := ebank C (ObjEqW.zero (C := C))
/-- Bank register `ObjEqW.ca`. -/
abbrev eCa : Fin (13 + bk C) := ebank C (ObjEqW.ca (C := C))
/-- Bank register `ObjEqW.cb`. -/
abbrev eCb : Fin (13 + bk C) := ebank C (ObjEqW.cb (C := C))
/-- Bank register `ObjEqW.cfl`. -/
abbrev eCfl : Fin (13 + bk C) := ebank C (ObjEqW.cfl (C := C))

end Roles

/-- `LiftRestrW` in its bank. -/
def liftCode (C : MembershipCode O) : Code .standard (13 + bk C) :=
  (LiftRestrW.program C).rename (lbank C)

/-- `ObjEqW.cosetEq` in its bank. -/
def eqCode (C : MembershipCode O) : Code .standard (13 + bk C) :=
  (ObjEqW.cosetEq C).rename (ebank C)

/-- **`restrEqTest O C C' B`**: the two lifted restrictions, then their comparison. -/
def program (C : MembershipCode O) : Code .standard (13 + bk C) := ram[
  lPc ← pC; lPb ← pB; lBeta ← beta; lHalf ← half; lFr ← frontier; ⟪liftCode C⟫;
  n1 ← lRes; frontier ← lFr;
  lPc ← pC'; lPb ← pB; lBeta ← beta; lHalf ← half; lFr ← frontier; ⟪liftCode C⟫;
  n2 ← lRes; frontier ← lFr;
  one ← #1; zero ← #0;
  eCa ← n1; eCb ← n2; eBeta ← beta; eHalf ← half; eFr ← frontier; eOne ← one; eZero ← zero;
  ⟪eqCode C⟫; flag ← eCfl ]

/-- The instruction bound for degree `N` and at most `s` generators on each side. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ :=
  2 * LiftRestrW.time C N s + ObjEqW.cosetEqTime C N (N * N) + 40

/-- The cells used above the frontier (including the scratch of the comparison). -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  2 * LiftRestrW.alloc C N s + 2 * (N + 1) + citedPolyBound C.c (N + N * N)

theorem lbank_injective (C : MembershipCode O) : (lbank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [lbank] at this
  exact Fin.ext (by omega)

theorem lbank_ne (C : MembershipCode O) (j : Fin (29 + LiftRestrW.bk C)) (i : Fin (13 + bk C))
    (hi : i.val < 13) : lbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [lbank] at this
  omega

theorem ebank_injective (C : MembershipCode O) : (ebank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [ebank] at this
  exact Fin.ext (by omega)

theorem ebank_ne (C : MembershipCode O) (j : Fin (64 + C.r)) (i : Fin (13 + bk C))
    (hi : i.val < 13) : ebank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [ebank] at this
  omega

/-- The input roles of `LiftRestrW` are distinct registers. -/
theorem lroles (C : MembershipCode O) :
    (lPc (C := C)) ≠ lPb ∧ (lPc (C := C)) ≠ lBeta ∧ (lPc (C := C)) ≠ lHalf ∧
      (lPc (C := C)) ≠ lFr ∧ (lPb (C := C)) ≠ lBeta ∧ (lPb (C := C)) ≠ lHalf ∧
      (lPb (C := C)) ≠ lFr ∧ (lBeta (C := C)) ≠ lHalf ∧ (lBeta (C := C)) ≠ lFr ∧
      (lHalf (C := C)) ≠ lFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [lbank] at h

/-- The input roles of `ObjEqW.cosetEq` are distinct registers. -/
theorem eroles (C : MembershipCode O) :
    (eCa (C := C)) ≠ eCb ∧ (eCa (C := C)) ≠ eBeta ∧ (eCa (C := C)) ≠ eHalf ∧
      (eCa (C := C)) ≠ eFr ∧ (eCa (C := C)) ≠ eOne ∧ (eCa (C := C)) ≠ eZero ∧
      (eCb (C := C)) ≠ eBeta ∧ (eCb (C := C)) ≠ eHalf ∧ (eCb (C := C)) ≠ eFr ∧
      (eCb (C := C)) ≠ eOne ∧ (eCb (C := C)) ≠ eZero ∧ (eBeta (C := C)) ≠ eHalf ∧
      (eBeta (C := C)) ≠ eFr ∧ (eBeta (C := C)) ≠ eOne ∧ (eBeta (C := C)) ≠ eZero ∧
      (eHalf (C := C)) ≠ eFr ∧ (eHalf (C := C)) ≠ eOne ∧ (eHalf (C := C)) ≠ eZero ∧
      (eFr (C := C)) ≠ eOne ∧ (eFr (C := C)) ≠ eZero ∧ (eOne (C := C)) ≠ eZero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
  · intro e
    have h := congrArg Fin.val e
    simp [ebank] at h

set_option maxHeartbeats 2000000 in
/-- **Equality of restrictions on the word RAM** (refines `restrEqTest`). With labeling cosets
`C`, `C'` at `pC`, `pC'` (`LCosetAt`, degree `N`, at most `s` generators each) and a set of
vertices `B` at `pB` (`VSetAt`) below the frontier `f`, `radix w` in `beta`, `w / 2` in `half`, and
`f + alloc C N s` fitting a word, the program leaves `(restrEqTest O C C' B).toNat` in `flag`,
within `time C N s` instructions. The frontier ends in `[f, f + alloc C N s]` (the two lifted
restrictions stay there); memory below `f` and the input registers are unchanged. -/
theorem exec (CM : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (13 + bk CM)) {N f s : ℕ}
    {C C' : LCoset N} {B : Finset (Fin N)} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hC : LCosetAt w x.mem (x.regs pC) C f) (hC' : LCosetAt w x.mem (x.regs pC') C' f)
    (hB : VSetAt w x.mem (x.regs pB) B f) (hs : C.2.length ≤ s) (hs' : C'.2.length ≤ s)
    (hfit : Fits w (f + alloc CM N s)) :
    ∃ y, ExecWithin w (program CM) x y (time CM N s) ∧
      y.regs flag = (restrEqTest O C C' B).toNat ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc CM N s ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pC = x.regs pC ∧ y.regs pC' = x.regs pC' ∧ y.regs pB = x.regs pB ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Pc, hPc⟩ : ∃ p, x.regs pC = p := ⟨_, rfl⟩
  obtain ⟨Pc', hPc'⟩ : ∃ p, x.regs pC' = p := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ p, x.regs pB = p := ⟨_, rfl⟩
  rw [hPc] at hC
  rw [hPc'] at hC'
  rw [hPb] at hB
  have hal : alloc CM N s = 2 * LiftRestrW.alloc CM N s + 2 * (N + 1) +
      citedPolyBound CM.c (N + N * N) := rfl
  have hA1 := LiftRestrW.alloc_mono CM (le_refl N) hs
  have hA2 := LiftRestrW.alloc_mono CM (le_refl N) hs'
  have hT1 := LiftRestrW.time_mono CM (le_refl N) hs
  have hT2 := LiftRestrW.time_mono CM (le_refl N) hs'
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := lroles CM
  unfold program
  wram_exec [hPc, hPb, hbeta, hhalf, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (LiftRestrW.exec CM hw (z₁.comap (lbank CM)) (N := N) (f := f) (C := C) (B := B)
      (by show z₁.regs lFr = f; subst hz₁; wram_simp)
      (by show z₁.regs lBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs lHalf = w / 2; subst hz₁; wram_simp)
      (by show LCosetAt w z₁.mem (z₁.regs lPc) C f; rw [em₁]; subst hz₁; wram_simp; exact hC)
      (by show VSetAt w z₁.mem (z₁.regs lPb) B f; rw [em₁]; subst hz₁; wram_simp; exact hB)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (lbank_injective CM) with u₁ ⟨⟨hlo₁, hnode₁, hflo₁, hfhi₁, hmem₁, -, -, -, -⟩,
      hframe₁⟩
  have k₁ : ∀ i : Fin (13 + bk CM), i.val < 13 → u₁.regs i = z₁.regs i :=
    fun i hi => hframe₁ i fun j => lbank_ne CM j i hi
  have u₁pC' : u₁.regs pC' = Pc' := by rw [k₁ pC' (by simp)]; subst hz₁; wram_simp [hPc']
  have u₁pC : u₁.regs pC = Pc := by rw [k₁ pC (by simp)]; subst hz₁; wram_simp [hPc]
  have u₁pB : u₁.regs pB = Pb := by rw [k₁ pB (by simp)]; subst hz₁; wram_simp [hPb]
  have u₁beta : u₁.regs beta = radix w := by rw [k₁ beta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs half = w / 2 := by rw [k₁ half (by simp)]; subst hz₁; wram_simp [hhalf]
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  obtain ⟨F₁, hF₁⟩ : ∃ F, u₁.regs lFr = F := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R, u₁.regs lRes = R := ⟨_, rfl⟩
  rw [hF₁, hR₁] at hnode₁
  rw [hF₁] at hflo₁ hfhi₁
  rw [hR₁] at hlo₁
  wram_exec [hR₁, hF₁, u₁pC', u₁pB, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (LiftRestrW.exec CM hw (z₂.comap (lbank CM)) (N := N) (f := F₁) (C := C') (B := B)
      (by show z₂.regs lFr = F₁; subst hz₂; wram_simp)
      (by show z₂.regs lBeta = radix w; subst hz₂; wram_simp)
      (by show z₂.regs lHalf = w / 2; subst hz₂; wram_simp)
      (by show LCosetAt w z₂.mem (z₂.regs lPc) C' F₁
          rw [em₂]; subst hz₂; wram_simp; exact (hC'.mono_mem u₁low).mono hflo₁)
      (by show VSetAt w z₂.mem (z₂.regs lPb) B F₁
          rw [em₂]; subst hz₂; wram_simp; exact (hB.mono_mem u₁low).mono hflo₁)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (lbank_injective CM) with u₂ ⟨⟨hlo₂, hnode₂, hflo₂, hfhi₂, hmem₂, -, -, -, -⟩,
      hframe₂⟩
  have k₂ : ∀ i : Fin (13 + bk CM), i.val < 13 → u₂.regs i = z₂.regs i :=
    fun i hi => hframe₂ i fun j => lbank_ne CM j i hi
  have u₂n1 : u₂.regs n1 = R₁ := by rw [k₂ n1 (by simp)]; subst hz₂; wram_simp
  have u₂pC : u₂.regs pC = Pc := by rw [k₂ pC (by simp)]; subst hz₂; wram_simp [u₁pC]
  have u₂pC' : u₂.regs pC' = Pc' := by rw [k₂ pC' (by simp)]; subst hz₂; wram_simp [u₁pC']
  have u₂pB : u₂.regs pB = Pb := by rw [k₂ pB (by simp)]; subst hz₂; wram_simp [u₁pB]
  have u₂beta : u₂.regs beta = radix w := by
    rw [k₂ beta (by simp)]; subst hz₂; wram_simp [u₁beta]
  have u₂half : u₂.regs half = w / 2 := by
    rw [k₂ half (by simp)]; subst hz₂; wram_simp [u₁half]
  obtain ⟨F₂, hF₂⟩ : ∃ F, u₂.regs lFr = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R, u₂.regs lRes = R := ⟨_, rfl⟩
  rw [hF₂, hR₂] at hnode₂
  rw [hF₂] at hflo₂ hfhi₂
  rw [hR₂] at hlo₂
  have hnode₁' : HFObjAt w u₂.mem R₁ (liftRestr O C B).obj F₂ := by
    refine lcosetAt_iff_hfObjAt.1 ((hnode₁.mono_mem fun c hc => ?_).mono hflo₂)
    rw [hmem₂ c hc, em₂]
  have hnode₂' : HFObjAt w u₂.mem R₂ (liftRestr O C' B).obj F₂ :=
    lcosetAt_iff_hfObjAt.1 hnode₂
  have hl1 : (liftRestr O C B).2.length ≤ N * N := length_liftRestr_snd_le O C B
  have hl2 : (liftRestr O C' B).2.length ≤ N * N := length_liftRestr_snd_le O C' B
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21⟩ := eroles CM
  wram_exec [hR₂, hF₂, u₂n1, u₂beta, u₂half]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (ObjEqW.cosetEq_exec_rename CM (ebank CM) (ebank_injective CM) hw z₃ (N := N)
      (F := F₂) (s := N * N) (ρ := (liftRestr O C B).1) (S := (liftRestr O C B).2)
      (ρ' := (liftRestr O C' B).1) (S' := (liftRestr O C' B).2)
      (by show z₃.regs eBeta = radix w; subst hz₃; wram_simp)
      (by show z₃.regs eHalf = w / 2; subst hz₃; wram_simp)
      (by show z₃.regs eFr = F₂; subst hz₃; wram_simp)
      (by show z₃.regs eOne = 1; subst hz₃; wram_simp)
      (by show z₃.regs eZero = 0; subst hz₃; wram_simp)
      (by show HFObjAt w z₃.mem (z₃.regs eCa) (liftRestr O C B).obj F₂
          rw [em₃]; subst hz₃; wram_simp; exact hnode₁')
      (by show HFObjAt w z₃.mem (z₃.regs eCb) (liftRestr O C' B).obj F₂
          rw [em₃]; subst hz₃; wram_simp; exact hnode₂')
      hl1 hl2 (hfit.of_le (by rw [hal]; omega)))
    with u₃ ⟨hfl₃, hmem₃, -, hframe₃⟩
  have k₃ : ∀ i : Fin (13 + bk CM), i.val < 13 → u₃.regs i = z₃.regs i :=
    fun i hi => hframe₃ i fun j => ebank_ne CM j i hi
  have u₃pC : u₃.regs pC = Pc := by rw [k₃ pC (by simp)]; subst hz₃; wram_simp [u₂pC]
  have u₃pC' : u₃.regs pC' = Pc' := by rw [k₃ pC' (by simp)]; subst hz₃; wram_simp [u₂pC']
  have u₃pB : u₃.regs pB = Pb := by rw [k₃ pB (by simp)]; subst hz₃; wram_simp [u₂pB]
  have u₃beta : u₃.regs beta = radix w := by
    rw [k₃ beta (by simp)]; subst hz₃; wram_simp [u₂beta]
  have u₃half : u₃.regs half = w / 2 := by
    rw [k₃ half (by simp)]; subst hz₃; wram_simp [u₂half]
  have u₃fr : u₃.regs frontier = F₂ := by rw [k₃ frontier (by simp)]; subst hz₃; wram_simp
  wram_exec [hfl₃]
  refine ⟨by unfold time; omega, by wram_simp; rfl, by wram_simp [u₃fr]; omega,
    by wram_simp [u₃fr]; rw [hal]; omega, fun c hc => ?_, by wram_simp [u₃pC]; exact hPc.symm,
    by wram_simp [u₃pC']; exact hPc'.symm, by wram_simp [u₃pB]; exact hPb.symm,
    by wram_simp [u₃beta], by wram_simp [u₃half]⟩
  wram_simp
  rw [hmem₃ c (by omega), em₃, hmem₂ c (by omega), em₂, u₁low c hc]

/-- `RestrEqTestW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (CM : MembershipCode O) {r' w : ℕ} (g : Fin (13 + bk CM) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f s : ℕ} {C C' : LCoset N}
    {B : Finset (Fin N)} (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hC : LCosetAt w x.mem (x.regs (g pC)) C f)
    (hC' : LCosetAt w x.mem (x.regs (g pC')) C' f) (hB : VSetAt w x.mem (x.regs (g pB)) B f)
    (hs : C.2.length ≤ s) (hs' : C'.2.length ≤ s) (hfit : Fits w (f + alloc CM N s)) :
    ∃ y, ExecWithin w ((program CM).rename g) x y (time CM N s) ∧
      y.regs (g flag) = (restrEqTest O C C' B).toNat ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc CM N s ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pC) = x.regs (g pC) ∧ y.regs (g pC') = x.regs (g pC') ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CM hw (x.comap g) hf hbeta hhalf hC hC' hB hs hs' hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- `time` is monotone. -/
theorem time_mono (CM : MembershipCode O) {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    time CM N s ≤ time CM N' s' := by
  unfold time ObjEqW.cosetEqTime
  have := LiftRestrW.time_mono CM hN hs
  have h1 := Nat.mul_le_mul hN hN
  have := membership_citedPolyBound_le CM.c (show N + N * N ≤ N' + N' * N' by omega)
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono (CM : MembershipCode O) {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    alloc CM N s ≤ alloc CM N' s' := by
  unfold alloc
  have := LiftRestrW.alloc_mono CM hN hs
  have h1 := Nat.mul_le_mul hN hN
  have := membership_citedPolyBound_le CM.c (show N + N * N ≤ N' + N' * N' by omega)
  omega

end RestrEqTestW

end ShortestVectorLIP.WordRAM.SW19W
