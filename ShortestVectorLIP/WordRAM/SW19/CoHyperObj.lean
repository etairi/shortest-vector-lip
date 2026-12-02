import ShortestVectorLIP.WordRAM.SW19.CoApiBranch2

/-!
# [SW19, Lemma 12] on the word RAM: relabeled cosets (M9, W4)

The canonical forms compared by CL_Hyper (`cform`, `Algorithm/SW19/Branch.lean`) serialize
relabeled objects `relabelObj π X` ([SW19]'s `X^π`). Their atoms are relabeled labeling cosets
`ρ⟨S⟩π⁻¹ = (ρ π⁻¹)⟨π S π⁻¹⟩` (`hyperRelCoset`). This file writes them on the word RAM. It proves
no numbered statement of [SW19] or of the paper.

* `hyperRelCoset π C`, `relabelObj_obj`: the relabeled coset node is the relabeled atom.
* `HyperRelCosetW` (36 registers; `PermInv`, `PermMul` and `ConjGensW` share the bank `12 + j`):
  from a coset node `C` (`LCosetAt`) and `π` (`PermAt`), the coset node of `hyperRelCoset π C` at
  the frontier: `π⁻¹`, `C.1 * π⁻¹`, `C.2.map (π * · * π⁻¹)`, three cells.
  `time N s = PermInv.time N + PermMul.time N + ConjGensW.time N s + 40`,
  `alloc N s = PermInv.alloc N + PermMul.alloc N + ConjGensW.alloc N s + 3` for `s = |C.2|`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- **The relabeled coset** `ρ⟨S⟩π⁻¹ = (ρ π⁻¹)⟨π S π⁻¹⟩`. -/
def hyperRelCoset (π : Equiv.Perm (Fin N)) (C : LCoset N) : LCoset N :=
  (C.1 * π⁻¹, C.2.map fun s => π * s * π⁻¹)

/-- Relabeling a coset atom gives the atom of the relabeled coset. -/
theorem relabelObj_obj (π : Equiv.Perm (Fin N)) (C : LCoset N) :
    CanonTransporter.relabelObj π C.obj = (hyperRelCoset π C).obj :=
  rfl

/-- The relabeled coset has as many generators. -/
@[simp]
theorem length_hyperRelCoset_snd (π : Equiv.Perm (Fin N)) (C : LCoset N) :
    (hyperRelCoset π C).2.length = C.2.length := by
  simp [hyperRelCoset]

end LevelF

/-! ### `HyperRelCosetW` -/

namespace HyperRelCosetW

/-- Input: the coset node `C` (preserved). -/
abbrev pc : Fin 36 := 0
/-- Input: `π` (preserved). -/
abbrev pp : Fin 36 := 1
/-- The frontier. -/
abbrev frontier : Fin 36 := 2
/-- Output: the new coset node. -/
abbrev res : Fin 36 := 3
/-- Constant one. -/
abbrev one : Fin 36 := 4
/-- `π⁻¹`. -/
abbrev pinv : Fin 36 := 5
/-- `C.1 * π⁻¹`. -/
abbrev rho : Fin 36 := 6
/-- The conjugated generators. -/
abbrev gl : Fin 36 := 7
/-- Address scratch. -/
abbrev t : Fin 36 := 8
/-- `C.1`. -/
abbrev cr : Fin 36 := 9
/-- `C.2`. -/
abbrev cs : Fin 36 := 10

/-- The bank of the 12-register routines: register `j` is register `12 + j`. -/
def bk12 (j : Fin 12) : Fin 36 := ⟨12 + j.val, by have := j.2; omega⟩
/-- The bank of `ConjGensW`: register `j` is register `12 + j`. -/
def bk24 (j : Fin 24) : Fin 36 := ⟨12 + j.val, by have := j.2; omega⟩

theorem bk12_injective : bk12.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bk12] at this; exact Fin.ext (by omega)

theorem bk24_injective : bk24.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bk24] at this; exact Fin.ext (by omega)

theorem bk12_ne (j : Fin 12) (r : Fin 36) (hr : r.val < 12) : bk12 j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bk12] at this; omega

theorem bk24_ne (j : Fin 24) (r : Fin 36) (hr : r.val < 12) : bk24 j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [bk24] at this; omega

/-- Bank register `PermInv.pa`. -/
abbrev iPa : Fin 36 := bk12 PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr : Fin 36 := bk12 PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes : Fin 36 := bk12 PermInv.res
/-- Bank register `PermMul.pa`. -/
abbrev mPa : Fin 36 := bk12 PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev mPb : Fin 36 := bk12 PermMul.pb
/-- Bank register `PermMul.frontier`. -/
abbrev mFr : Fin 36 := bk12 PermMul.frontier
/-- Bank register `PermMul.res`. -/
abbrev mRes : Fin 36 := bk12 PermMul.res
/-- Bank register `ConjGensW.ph`. -/
abbrev cPh : Fin 36 := bk24 ConjGensW.ph
/-- Bank register `ConjGensW.phi`. -/
abbrev cPhi : Fin 36 := bk24 ConjGensW.phi
/-- Bank register `ConjGensW.px`. -/
abbrev cPx : Fin 36 := bk24 ConjGensW.px
/-- Bank register `ConjGensW.frontier`. -/
abbrev cFr : Fin 36 := bk24 ConjGensW.frontier
/-- Bank register `ConjGensW.res`. -/
abbrev cRes : Fin 36 := bk24 ConjGensW.res

/-- `PermInv` in its bank. -/
def invCode : Code .standard 36 := PermInv.program.rename bk12
/-- `PermMul` in its bank. -/
def mulCode : Code .standard 36 := PermMul.program.rename bk12
/-- `ConjGensW` in its bank. -/
def conjCode : Code .standard 36 := ConjGensW.program.rename bk24

/-- **The relabeled coset node** of `C` under `π`. -/
def program : Code .standard 36 := ram[
  one ← #1; t ← pc + one; cr ← *t; t ← t + one; cs ← *t;
  iPa ← pp; iFr ← frontier; ⟪invCode⟫; pinv ← iRes; frontier ← iFr;
  mPa ← cr; mPb ← pinv; mFr ← frontier; ⟪mulCode⟫; rho ← mRes; frontier ← mFr;
  cPh ← pp; cPhi ← pinv; cPx ← cs; cFr ← frontier; ⟪conjCode⟫; gl ← cRes; frontier ← cFr;
  res ← frontier; *res ← one; t ← res + one; *t ← rho; t ← t + one; *t ← gl; t ← t + one;
  frontier ← t ]

/-- The instruction bound for degree `N` and `s` generators. -/
def time (N s : ℕ) : ℕ := PermInv.time N + PermMul.time N + ConjGensW.time N s + 40

/-- The cells used above the frontier for degree `N` and `s` generators. -/
def alloc (N s : ℕ) : ℕ := PermInv.alloc N + PermMul.alloc N + ConjGensW.alloc N s + 3

theorem time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : time N s ≤ time N' s' := by
  unfold time PermInv.time PermMul.time ConjGensW.time
  have : s * (18 * N + 40) ≤ s' * (18 * N' + 40) := Nat.mul_le_mul hs (by omega)
  omega

theorem alloc_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') : alloc N s ≤ alloc N' s' := by
  unfold alloc PermInv.alloc PermMul.alloc ConjGensW.alloc
  have : s * (2 * (N + 1)) ≤ s' * (2 * (N' + 1)) := Nat.mul_le_mul hs (by omega)
  omega

set_option maxHeartbeats 1600000 in
/-- **The relabeled coset node on the word RAM.** With a coset node `C` at `pc` (`LCosetAt`) and a
permutation `π` at `pp` (`PermAt`), of degree `N`, below the frontier `f`, and
`f + alloc N |C.2|` fitting a word, the program writes the coset node of `hyperRelCoset π C` at the
address in `res` (at least `f`), within `time N |C.2|` instructions; the frontier ends in
`[f, f + alloc N |C.2|]`, memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 36) {N f : ℕ} {C : LCoset N} {π : Equiv.Perm (Fin N)}
    (hf : x.regs frontier = f) (hC : LCosetAt w x.mem (x.regs pc) C f)
    (hπ : PermAt w x.mem (x.regs pp) π f) (hfit : Fits w (f + alloc N C.2.length)) :
    ∃ y, ExecWithin w program x y (time N C.2.length) ∧
      LCosetAt w y.mem (y.regs res) (hyperRelCoset π C) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc N C.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pc = x.regs pc ∧ y.regs pp = x.regs pp := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs pc = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs pp = v := ⟨_, rfl⟩
  rw [hP] at hC
  rw [hQ] at hπ
  have hCf := hC.1
  obtain ⟨R0, hR0⟩ : ∃ v, x.mem (P + 1) = v := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ v, x.mem (P + 2) = v := ⟨_, rfl⟩
  have hρ : PermAt w x.mem R0 C.1 f := by rw [← hR0]; exact hC.rep
  have hS : PermListAt w x.mem S0 C.2 f := by rw [← hS0]; exact hC.gens
  have hal : alloc N C.2.length =
      PermInv.alloc N + PermMul.alloc N + ConjGensW.alloc N C.2.length + 3 := rfl
  have hIa : PermInv.alloc N = N + 1 := rfl
  have hMa : PermMul.alloc N = N + 1 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (P + 1) := hfit.of_le (by omega)
  have f3 : Fits w (P + 1 + 1) := hfit.of_le (by omega)
  unfold program
  -- `π⁻¹`
  wram_exec [hP, hR0, hS0, hQ, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (PermInv.exec (z₁.comap bk12) (N := N) (σ := π) (f := f)
      (by show z₁.regs iFr = f; subst hz₁; wram_simp [hf])
      (by show PermAt w z₁.mem (z₁.regs iPa) π f; rw [em₁]; subst hz₁; wram_simp [hQ]; exact hπ)
      (hfit.of_le (by omega)))
    renamed bk12_injective with u₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin 36, j.val < 12 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => bk12_ne l j hj
  have hres₁' : u₁.regs iRes = f := hres₁
  have hP₁' : PermAt w u₁.mem f π⁻¹ (u₁.regs iFr) := hP₁
  have hfr₁' : u₁.regs iFr ≤ f + PermInv.alloc N := hfr₁
  have hlo₁ : f + N + 1 ≤ u₁.regs iFr := by have := hP₁'.1; omega
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁cr : u₁.regs cr = R0 := by rw [k₁ cr (by decide)]; subst hz₁; wram_simp
  have u₁cs : u₁.regs cs = S0 := by rw [k₁ cs (by decide)]; subst hz₁; wram_simp
  have u₁pp : u₁.regs pp = Q := by rw [k₁ pp (by decide)]; subst hz₁; wram_simp [hQ]
  have u₁pc : u₁.regs pc = P := by rw [k₁ pc (by decide)]; subst hz₁; wram_simp [hP]
  have u₁one : u₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hz₁; wram_simp
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs iFr = v := ⟨_, rfl⟩
  rw [hF₁] at hP₁' hfr₁' hlo₁
  -- `C.1 * π⁻¹`
  wram_exec [u₁cr, hres₁', hF₁]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  have hρ₂ : PermAt w z₂.mem R0 C.1 F₁ := by
    rw [em₂]; exact (hρ.mono_mem u₁low).mono (by omega)
  wram_call (PermMul.exec (z₂.comap bk12) (N := N) (σ := C.1) (τ := π⁻¹) (f := F₁)
      (by show z₂.regs mFr = F₁; subst hz₂; wram_simp)
      (by show PermAt w z₂.mem (z₂.regs mPa) C.1 F₁
          have e : z₂.regs mPa = R0 := by subst hz₂; wram_simp
          rw [e]; exact hρ₂)
      (by show PermAt w z₂.mem (z₂.regs mPb) π⁻¹ F₁
          have e : z₂.regs mPb = f := by subst hz₂; wram_simp
          rw [e, em₂]; exact hP₁')
      (hfit.of_le (by omega)))
    renamed bk12_injective with u₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin 36, j.val < 12 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => bk12_ne l j hj
  have hres₂' : u₂.regs mRes = F₁ := hres₂
  have hP₂' : PermAt w u₂.mem F₁ (C.1 * π⁻¹) (u₂.regs mFr) := hP₂
  have hfr₂' : u₂.regs mFr ≤ F₁ + PermMul.alloc N := hfr₂
  have hlo₂ : F₁ + N + 1 ≤ u₂.regs mFr := by have := hP₂'.1; omega
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂cs : u₂.regs cs = S0 := by rw [k₂ cs (by decide)]; subst hz₂; wram_simp [u₁cs]
  have u₂pp : u₂.regs pp = Q := by rw [k₂ pp (by decide)]; subst hz₂; wram_simp [u₁pp]
  have u₂pc : u₂.regs pc = P := by rw [k₂ pc (by decide)]; subst hz₂; wram_simp [u₁pc]
  have u₂one : u₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hz₂; wram_simp [u₁one]
  have u₂pinv : u₂.regs pinv = f := by rw [k₂ pinv (by decide)]; subst hz₂; wram_simp [hres₁']
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs mFr = v := ⟨_, rfl⟩
  rw [hF₂] at hP₂' hfr₂' hlo₂
  -- `C.2.map (π * · * π⁻¹)`
  wram_exec [u₂pp, u₂pinv, u₂cs, hres₂', hF₂]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = u₂.mem := by subst hz₃; rfl
  wram_call (ConjGensW.exec (z₃.comap bk24) (N := N) (X := C.2) (h := π) (f := F₂)
      (by show z₃.regs cFr = F₂; subst hz₃; wram_simp)
      (by show PermAt w z₃.mem (z₃.regs cPh) π F₂
          have e : z₃.regs cPh = Q := by subst hz₃; wram_simp
          rw [e, em₃]
          exact ((hπ.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono
            (by omega)))
      (by show PermAt w z₃.mem (z₃.regs cPhi) π⁻¹ F₂
          have e : z₃.regs cPhi = f := by subst hz₃; wram_simp
          rw [e, em₃]
          exact (hP₁'.mono_mem u₂low).mono (by omega))
      (by show PermListAt w z₃.mem (z₃.regs cPx) C.2 F₂
          have e : z₃.regs cPx = S0 := by subst hz₃; wram_simp
          rw [e, em₃]
          exact ((hS.mono_mem fun c hc => by rw [u₂low c (by omega), u₁low c hc]).mono
            (by omega)))
      (hfit.of_le (by omega)))
    renamed bk24_injective with u₃ ⟨⟨hres₃, hL₃, hfr₃, hmem₃, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ j : Fin 36, j.val < 12 → u₃.regs j = z₃.regs j :=
    fun j hj => hframe₃ j fun l => bk24_ne l j hj
  have hres₃' : u₃.regs cRes = F₂ := hres₃
  have hL₃' : PermListAt w u₃.mem F₂ (C.2.map fun s => π * s * π⁻¹) (u₃.regs cFr) := hL₃
  have hfr₃' : u₃.regs cFr = F₂ + ConjGensW.alloc N C.2.length := hfr₃
  have u₃low : ∀ c < F₂, u₃.mem c = u₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have u₃pp : u₃.regs pp = Q := by rw [k₃ pp (by decide)]; subst hz₃; wram_simp [u₂pp]
  have u₃pc : u₃.regs pc = P := by rw [k₃ pc (by decide)]; subst hz₃; wram_simp [u₂pc]
  have u₃one : u₃.regs one = 1 := by rw [k₃ one (by decide)]; subst hz₃; wram_simp [u₂one]
  have u₃rho : u₃.regs rho = F₁ := by rw [k₃ rho (by decide)]; subst hz₃; wram_simp [hres₂']
  have hP₃ : PermAt w u₃.mem F₁ (C.1 * π⁻¹) F₂ := hP₂'.mono_mem u₃low
  obtain ⟨F₃, hF₃⟩ : ∃ v, u₃.regs cFr = v := ⟨_, rfl⟩
  rw [hF₃] at hL₃' hfr₃'
  have hL₃f := hL₃'.1
  have f4 : Fits w (F₃ + 1) := hfit.of_le (by omega)
  have f5 : Fits w (F₃ + 1 + 1) := hfit.of_le (by omega)
  have f6 : Fits w (F₃ + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hF₃, u₃one, u₃rho, hres₃']
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    by wram_simp [u₃pc, hP], by wram_simp [u₃pp, hQ]⟩
  · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · wram_simp
      exact (hP₃.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (hL₃'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp
    rw [u₃low c (by omega), u₂low c (by omega), u₁low c hc]

/-- `HyperRelCosetW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename {r' w : ℕ} (g : Fin 36 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {C : LCoset N} {π : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f)
    (hC : LCosetAt w x.mem (x.regs (g pc)) C f) (hπ : PermAt w x.mem (x.regs (g pp)) π f)
    (hfit : Fits w (f + alloc N C.2.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N C.2.length) ∧
      LCosetAt w y.mem (y.regs (g res)) (hyperRelCoset π C) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ y.regs (g frontier) ≤ f + alloc N C.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pc) = x.regs (g pc) ∧
      y.regs (g pp) = x.regs (g pp) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hC hπ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HyperRelCosetW

/-! ### `HyperRelVSetW` -/

section RelVSetF

variable {N : ℕ}

/-- **A relabeled set of vertices** as an object: `{π v | v ∈ A}`, in the order of `A`. -/
theorem relabelObj_vsetObj (π : Equiv.Perm (Fin N)) (A : Finset (Fin N)) :
    CanonTransporter.relabelObj π (vsetObj A) =
      .set ((vertexList A).map fun v => .vertex (π v)) := by
  rw [vsetObj, CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map, List.map_map]
  rfl

theorem hyperGetElem_append_single {α : Type*} (L : List α) (a : α) (i : ℕ)
    (hi : i < (L ++ [a]).length) : (L ++ [a])[i] = if h : i < L.length then L[i] else a := by
  split
  · rename_i h
    exact List.getElem_append_left h
  · rename_i h
    have hi' : i = L.length := by simp at hi; omega
    subst hi'
    simp

end RelVSetF

namespace HyperRelVSetW

open LiftRepF

/-- Input: the set `A` (`VSetAt`; preserved). -/
abbrev pA : Fin 20 := 0
/-- Input: `π` (`PermAt`; preserved). -/
abbrev pp : Fin 20 := 1
/-- The frontier. -/
abbrev frontier : Fin 20 := 2
/-- Output: the set node. -/
abbrev res : Fin 20 := 3
/-- Constant one. -/
abbrev one : Fin 20 := 4
/-- Constant zero. -/
abbrev zero : Fin 20 := 5
/-- Constant three. -/
abbrev three : Fin 20 := 6
/-- The degree. -/
abbrev n : Fin 20 := 7
/-- The vertex index. -/
abbrev v : Fin 20 := 8
/-- The vertices of `A` so far. -/
abbrev k : Fin 20 := 9
/-- The first vertex node (the initial frontier). -/
abbrev base : Fin 20 := 10
/-- `pA + 1`. -/
abbrev fa : Fin 20 := 11
/-- `pp + 1`. -/
abbrev pa1 : Fin 20 := 12
/-- Scratch. -/
abbrev t : Fin 20 := 13
/-- Scratch. -/
abbrev u : Fin 20 := 14
/-- The pointer index. -/
abbrev j : Fin 20 := 15
/-- The first pointer cell of the set node. -/
abbrev dst : Fin 20 := 16

/-- The vertex node of `v`, if `v ∈ A`. -/
def body1 : Code .standard 20 := ram[
  t ← fa + v; t ← *t;
  if t = one then [ u ← pa1 + v; u ← *u; t ← frontier; *t ← zero; t ← t + one; *t ← u;
    frontier ← t + one; k ← k + one ] else [ t ← t + zero ];
  v ← v + one ]

/-- All vertex nodes. -/
def loop1 : Code .standard 20 := .loop (.lt v n) body1

/-- The pointer to vertex node `j`. -/
def body2 : Code .standard 20 := ram[ t ← dst + j; u ← j + j; u ← base + u; *t ← u; j ← j + one ]

/-- All pointers. -/
def loop2 : Code .standard 20 := .loop (.lt j k) body2

/-- **The relabeled set of vertices**: the vertex nodes `[0, π v]` (`v ∈ A` increasing) at the
frontier, then the set node `[3, |A|, →…]`. -/
def program : Code .standard 20 := ram[
  zero ← #0; one ← #1; three ← #3; n ← *pA; fa ← pA + one; pa1 ← pp + one; base ← frontier;
  k ← #0; v ← #0; ⟪loop1⟫;
  res ← frontier; *res ← three; t ← res + one; *t ← k; dst ← t + one; j ← #0; ⟪loop2⟫;
  frontier ← dst + k ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 24 * N + 30

/-- The cells used above the frontier for degree `N`. -/
def alloc (N : ℕ) : ℕ := 3 * N + 2

/-- The invariant of the first loop after `vv` vertices. -/
def Inv1 (P0 Q0 N f : ℕ) (A : Finset (Fin N)) (π : Equiv.Perm (Fin N)) (m₀ : ℕ → ℕ) (vv : ℕ)
    (y : Data 20) : Prop :=
  y.regs pA = P0 ∧ y.regs fa = P0 + 1 ∧ y.regs pp = Q0 ∧ y.regs pa1 = Q0 + 1 ∧ y.regs n = N ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs three = 3 ∧ y.regs base = f ∧
    y.regs k = (preIn A vv).length ∧ y.regs frontier = f + 2 * (preIn A vv).length ∧
    (∀ i (hi : i < (preIn A vv).length),
      y.mem (f + 2 * i) = 0 ∧ y.mem (f + 2 * i + 1) = (π (preIn A vv)[i] : ℕ)) ∧
    ∀ c, (c < f ∨ f + 2 * (preIn A vv).length ≤ c) → y.mem c = m₀ c

theorem step1 {w P0 Q0 N f : ℕ} {A : Finset (Fin N)} {π : Equiv.Perm (Fin N)} {m₀ : ℕ → ℕ}
    (hA : VSetAt w m₀ P0 A f) (hπ : PermAt w m₀ Q0 π f) (hfit : Fits w (f + alloc N))
    (y : Data 20) (hy : Inv1 P0 Q0 N f A π m₀ (y.regs v) y) (hlt : y.regs v < N) :
    ∃ z, ExecWithin w body1 y z 14 ∧ Inv1 P0 Q0 N f A π m₀ (y.regs v + 1) z ∧
      z.regs v = y.regs v + 1 := by
  obtain ⟨vv, hvv⟩ : ∃ k, y.regs v = k := ⟨_, rfl⟩
  rw [hvv] at hy hlt ⊢
  obtain ⟨ypA, yfa, ypp, ypa1, yn, yone, yzero, ythree, ybase, yk, yfr, hdone, hrest⟩ := hy
  have hAf := hA.1
  have hπf := hπ.1
  have hal : alloc N = 3 * N + 2 := rfl
  have hL := length_preIn_le A vv
  have hflag : y.mem (P0 + 1 + vv) = if (⟨vv, hlt⟩ : Fin N) ∈ A then 1 else 0 := by
    rw [hrest _ (Or.inl (by omega))]; exact hA.2.2 ⟨vv, hlt⟩
  have hpre := preIn_succ A hlt
  have f1 : Fits w (P0 + 1 + vv) := hfit.of_le (by omega)
  have f2 : Fits w (vv + 1) := hfit.of_le (by omega)
  unfold body1
  by_cases hvA : (⟨vv, hlt⟩ : Fin N) ∈ A
  · rw [ite_eq_left hvA] at hflag hpre
    have hu : y.mem (Q0 + 1 + vv) = (π ⟨vv, hlt⟩ : ℕ) := by
      rw [hrest _ (Or.inl (by omega))]; exact hπ.2.2 ⟨vv, hlt⟩
    have f3 : Fits w (Q0 + 1 + vv) := hfit.of_le (by omega)
    have f4 : Fits w (f + 2 * (preIn A vv).length + 1) := hfit.of_le (by omega)
    have f5 : Fits w (f + 2 * (preIn A vv).length + 1 + 1) := hfit.of_le (by omega)
    have f6 : Fits w ((preIn A vv).length + 1) := hfit.of_le (by omega)
    have hLen : (preIn A (vv + 1)).length = (preIn A vv).length + 1 := by
      rw [hpre, List.length_append, List.length_singleton]
    wram_exec [yfa, hvv, hflag, yone, ypa1, hu, yfr, yzero, yk]
    refine ⟨⟨by wram_simp [ypA], by wram_simp [yfa], by wram_simp [ypp], by wram_simp [ypa1],
      by wram_simp [yn], by wram_simp [yone], by wram_simp [yzero], by wram_simp [ythree],
      by wram_simp [ybase], by wram_simp; rw [hLen], by wram_simp; rw [hLen]; omega,
      fun i hi => ?_, fun c hc => ?_⟩, by wram_simp⟩
    · have hget := hyperGetElem_append_single (preIn A vv) ⟨vv, hlt⟩ i (by rw [← hpre]; exact hi)
      simp only [hpre] at hi ⊢
      rw [hget]
      by_cases hil : i < (preIn A vv).length
      · rw [dite_eq_left hil]
        obtain ⟨h0, h1⟩ := hdone i hil
        refine ⟨?_, ?_⟩
        · wram_simp; exact h0
        · wram_simp; exact h1
      · rw [dite_eq_right hil]
        have hi' : i = (preIn A vv).length := by
          rw [List.length_append, List.length_singleton] at hi; omega
        subst hi'
        refine ⟨?_, ?_⟩
        · wram_simp
        · wram_simp
    · rw [hLen] at hc
      wram_simp
      exact hrest c (by omega)
  · rw [ite_eq_right hvA] at hflag hpre
    rw [List.append_nil] at hpre
    have hne : ¬(0 : ℕ) = 1 := by omega
    wram_exec [yfa, hvv, hflag, yone, hne, yzero]
    refine ⟨⟨by wram_simp [ypA], by wram_simp [yfa], by wram_simp [ypp], by wram_simp [ypa1],
      by wram_simp [yn], by wram_simp [yone], by wram_simp [yzero], by wram_simp [ythree],
      by wram_simp [ybase], by wram_simp [yk, hpre], by wram_simp [yfr, hpre],
      fun i hi => ?_, fun c hc => ?_⟩, by wram_simp⟩
    · rw [hpre] at hi
      have := hdone i hi
      simp only [hpre]
      wram_simp
      exact this
    · rw [hpre] at hc
      wram_simp
      exact hrest c hc

/-- The invariant of the second loop after `jj` pointers. -/
def Inv2 (f k₀ R : ℕ) (m₁ : ℕ → ℕ) (jj : ℕ) (y : Data 20) : Prop :=
  y.regs base = f ∧ y.regs dst = R + 2 ∧ y.regs k = k₀ ∧ y.regs one = 1 ∧ y.regs res = R ∧
    (∀ i < jj, y.mem (R + 2 + i) = f + (i + i)) ∧
    ∀ c, ¬(R + 2 ≤ c ∧ c < R + 2 + jj) → y.mem c = m₁ c

theorem step2 {w f k₀ R : ℕ} {m₁ : ℕ → ℕ} (hfit : Fits w (R + 2 + k₀)) (hR : f + 2 * k₀ ≤ R)
    (y : Data 20) (hy : Inv2 f k₀ R m₁ (y.regs j) y) (hlt : y.regs j < k₀) :
    ∃ z, ExecWithin w body2 y z 6 ∧ Inv2 f k₀ R m₁ (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨jj, hjj⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hjj] at hy hlt ⊢
  obtain ⟨ybase, ydst, yk, yone, yres, hdone, hrest⟩ := hy
  have f1 : Fits w (R + 2 + jj) := hfit.of_le (by omega)
  have f2 : Fits w (jj + jj) := hfit.of_le (by omega)
  have f3 : Fits w (f + (jj + jj)) := hfit.of_le (by omega)
  have f4 : Fits w (jj + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => f + (i + i)) hdone hrest
    (z := Function.update y.mem (R + 2 + jj) (f + (jj + jj))) rfl
  unfold body2
  wram_exec [ydst, hjj, ybase, yone]
  exact ⟨⟨by wram_simp [ybase], by wram_simp [ydst], by wram_simp [yk], by wram_simp [yone],
    by wram_simp [yres], fun i hi => by wram_simp; exact hc' i hi,
    fun c hc => by wram_simp; exact hrest c (by omega)⟩, by wram_simp⟩

set_option maxHeartbeats 1600000 in
/-- **The relabeled set of vertices on the word RAM.** With a set of vertices `A` at `pA`
(`VSetAt`) and `π` at `pp` (`PermAt`), of degree `N`, below the frontier `f`, and `f + alloc N`
fitting a word, the program writes `relabelObj π (vsetObj A)` (`HFObjAt`) at the address in `res`
(at least `f`), within `time N` instructions; the frontier ends in `[f, f + alloc N]`, memory below
`f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 20) {N f : ℕ} {A : Finset (Fin N)} {π : Equiv.Perm (Fin N)}
    (hf : x.regs frontier = f) (hA : VSetAt w x.mem (x.regs pA) A f)
    (hπ : PermAt w x.mem (x.regs pp) π f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧
      HFObjAt w y.mem (y.regs res) (CanonTransporter.relabelObj π (vsetObj A)) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pA = x.regs pA ∧ y.regs pp = x.regs pp := by
  obtain ⟨P0, hP0⟩ : ∃ p, x.regs pA = p := ⟨_, rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ p, x.regs pp = p := ⟨_, rfl⟩
  rw [hP0] at hA ⊢
  rw [hQ0] at hπ ⊢
  have hal : alloc N = 3 * N + 2 := rfl
  have hAf := hA.1
  have hAN := hA.2.1
  have hπf := hπ.1
  have f1 : Fits w (P0 + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Q0 + 1) := hfit.of_le (by omega)
  have f3 : Fits w 3 := hfit.of_le (by omega)
  unfold program
  wram_exec [hP0, hQ0, hAN, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁v : y₁.regs v = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv1 P0 Q0 N f A π x.mem (y₁.regs v) y₁ := by
    rw [hy₁v]
    subst hy₁
    refine ⟨by wram_simp [hP0], by wram_simp [hP0], by wram_simp [hQ0], by wram_simp [hQ0],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf],
      by wram_simp; simp [preIn_zero], by wram_simp [hf]; simp [preIn_zero], fun i hi => ?_,
      fun c _ => rfl⟩
    simp [preIn_zero] at hi
  obtain ⟨y₂, hy₂, ⟨y₂pA, -, y₂pp, -, -, y₂one, -, y₂three, y₂base, y₂k, y₂fr, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := v) (limit := n) (body := body1) (N := N) (T := 14)
      (Inv1 P0 Q0 N f A π x.mem) (fun z hz => hz.2.2.2.2.1) (step1 hA hπ hfit) (by omega) hI₁
  rw [hy₁v, Nat.sub_zero] at hy₂
  rw [preIn_self] at y₂k y₂fr hdone hrest
  have hk₀ := length_vertexList A
  have hcard : A.card ≤ N := by simpa using Finset.card_le_univ A
  obtain ⟨k₀, hk₀'⟩ : ∃ k, (vertexList A).length = k := ⟨_, rfl⟩
  rw [hk₀'] at y₂k y₂fr hrest
  have hk₀N : k₀ ≤ N := by omega
  have f4 : Fits w (f + 2 * k₀ + 1) := hfit.of_le (by omega)
  have f5 : Fits w (f + 2 * k₀ + 1 + 1) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂fr, y₂three, y₂one, y₂k]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃j : y₃.regs j = 0 := by subst hy₃; wram_simp
  have hI₂ : Inv2 f k₀ (f + 2 * k₀) y₃.mem (y₃.regs j) y₃ := by
    rw [hy₃j]
    subst hy₃
    exact ⟨by wram_simp [y₂base], by wram_simp, by wram_simp [y₂k], by wram_simp [y₂one],
      by wram_simp, fun i hi => absurd hi (Nat.not_lt_zero _), fun c _ => rfl⟩
  have hm₃ : ∀ c, c ≠ f + 2 * k₀ → c ≠ f + 2 * k₀ + 1 → y₃.mem c = y₂.mem c := by
    intro c h₁ h₂; subst hy₃; wram_simp
  have hm₃a : y₃.mem (f + 2 * k₀) = 3 := by
    subst hy₃; wram_simp
  have hm₃b : y₃.mem (f + 2 * k₀ + 1) = k₀ := by subst hy₃; wram_simp
  obtain ⟨y₄, hy₄, ⟨-, y₄dst, y₄k, -, y₄res, hptr, hrest₄⟩, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := k) (body := body2) (N := k₀) (T := 6)
      (Inv2 f k₀ (f + 2 * k₀) y₃.mem) (fun z hz => hz.2.2.1)
      (step2 (hfit.of_le (by omega)) le_rfl) (by omega) hI₂
  rw [hy₃j, Nat.sub_zero] at hy₄
  have y₄pA : y₄.regs pA = P0 := by
    rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [y₂pA]
  have y₄pp : y₄.regs pp = Q0 := by
    rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [y₂pp]
  have f6 : Fits w (f + 2 * k₀ + 2 + k₀) := hfit.of_le (by omega)
  refine WP.of_execWithin hy₄ ?_
  wram_exec [y₄dst, y₄k]
  refine ⟨by unfold time; omega, ?_, by wram_simp [y₄res]; omega, by wram_simp; omega, fun c hc => ?_,
    by wram_simp [y₄pA], by wram_simp [y₄pp]⟩
  · rw [relabelObj_vsetObj]
    refine HFObjAt.set _ ?_ ?_ ?_ ?_
    · wram_simp [y₄res]; simp only [List.length_map]; omega
    · wram_simp [y₄res]; rw [hrest₄ _ (by omega), hm₃a]
    · wram_simp [y₄res]; rw [hrest₄ _ (by omega), hm₃b, List.length_map, hk₀']
    · intro i hi
      rw [List.length_map, hk₀'] at hi
      wram_simp [y₄res]
      rw [hptr i hi]
      have hd := hdone i (by omega)
      rw [List.getElem_map]
      refine HFObjAt.vertex _ ?_ ?_ ?_
      · omega
      · rw [hrest₄ _ (by omega), hm₃ _ (by omega) (by omega), show f + (i + i) = f + 2 * i by omega,
          hd.1]
      · rw [hrest₄ _ (by omega), hm₃ _ (by omega) (by omega),
          show f + (i + i) + 1 = f + 2 * i + 1 by omega, hd.2]
  · wram_simp
    rw [hrest₄ c (by omega), hm₃ c (by omega) (by omega), hrest c (Or.inl hc)]

/-- `HyperRelVSetW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename {r' w : ℕ} (g : Fin 20 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {A : Finset (Fin N)} {π : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f)
    (hA : VSetAt w x.mem (x.regs (g pA)) A f) (hπ : PermAt w x.mem (x.regs (g pp)) π f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      HFObjAt w y.mem (y.regs (g res)) (CanonTransporter.relabelObj π (vsetObj A))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ y.regs (g frontier) ≤ f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pA) = x.regs (g pA) ∧
      y.regs (g pp) = x.regs (g pp) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hπ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HyperRelVSetW

end ShortestVectorLIP.WordRAM.SW19W
