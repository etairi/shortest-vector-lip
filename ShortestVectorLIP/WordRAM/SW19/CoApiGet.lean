import ShortestVectorLIP.WordRAM.SW19.CoApiLayout
import ShortestVectorLIP.WordRAM.SW19.ToolMerge

/-!
# [SW19] on the word RAM: reading an answer at a degree (M9, W-API)

The step `sw19Step O` reads every answer through `Ans.get a M` (`Algorithm/SW19/Spec.lean`): the
coset of the answer if its degree is `M`, and `(1, [])` otherwise. An answer is stored as the coset
node of its coset (`CoAnsAt`, `WordRAM/SW19/CoApiLayout.lean`), whose representative records the
degree, so the read is one comparison. This file provides it for all procedures. It proves no
numbered statement of [SW19] or of the paper.

`AnsGetW` (28 registers; `MergeNilW` in the bank `8 + j`): from an answer `a` at `pa` and a degree
`M` in `nd`, the address in `res` of a coset node of `a.get M`: the answer itself if `a.1 = M`
(nothing is written), and a fresh node of `(1, [])` over `Fin M` otherwise (`MergeNilW`).
`time M = MergeNilW.time M + 12`, `alloc M = MergeNilW.alloc M = M + 5`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace AnsGetW

/-- Input: the address of the answer (`CoAnsAt`; kept). -/
abbrev pa : Fin 28 := 0
/-- Input: the degree `M` (kept). -/
abbrev nd : Fin 28 := 1
/-- The frontier. -/
abbrev frontier : Fin 28 := 2
/-- Output: the address of a coset node of `a.get M`. -/
abbrev res : Fin 28 := 3
/-- Scratch. -/
abbrev t : Fin 28 := 4
/-- Constant one. -/
abbrev one : Fin 28 := 5

/-- The bank of `MergeNilW`: register `j` is register `8 + j`. -/
def ebank (j : Fin 20) : Fin 28 := ⟨8 + j.val, by have := j.2; omega⟩

/-- Bank register `MergeNilW.nn`. -/
abbrev eN : Fin 28 := ebank MergeNilW.nn
/-- Bank register `MergeNilW.frontier`. -/
abbrev eFr : Fin 28 := ebank MergeNilW.frontier
/-- Bank register `MergeNilW.res`. -/
abbrev eRes : Fin 28 := ebank MergeNilW.res

/-- `MergeNilW` in its bank. -/
def nilCode : Code .standard 28 := MergeNilW.program.rename ebank

theorem ebank_injective : ebank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [ebank] at this
  exact Fin.ext (by omega)

theorem ebank_ne (j : Fin 20) (i : Fin 28) (hi : i.val < 8) : ebank j ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [ebank] at this
  omega

/-- **`a.get M`**: compare the degree of the answer with `M`; on a mismatch, write `(1, [])`. -/
def program : Code .standard 28 := ram[
  one ← #1; t ← pa + one; t ← *t; t ← *t;
  if t = nd then [ res ← pa ] else [ eN ← nd; eFr ← frontier; ⟪nilCode⟫; res ← eRes;
    frontier ← eFr ] ]

/-- The instruction bound for the degree `M`. -/
def time (M : ℕ) : ℕ := MergeNilW.time M + 12

/-- The cells used above the frontier for the degree `M`. -/
def alloc (M : ℕ) : ℕ := MergeNilW.alloc M

theorem time_mono {M M' : ℕ} (h : M ≤ M') : time M ≤ time M' := by
  unfold time MergeNilW.time PermOne.time
  omega

theorem alloc_mono {M M' : ℕ} (h : M ≤ M') : alloc M ≤ alloc M' := by
  unfold alloc MergeNilW.alloc
  omega

/-- A stored answer of degree `M` is a stored coset of `a.get M`. -/
theorem lcosetAt_get_of_eq {w : ℕ} {m : ℕ → ℕ} {p f M : ℕ} {a : Ans} (ha : CoAnsAt w m p a f)
    (hM : a.1 = M) : LCosetAt w m p (a.get M) f := by
  obtain ⟨M', C⟩ := a
  dsimp only at hM
  subst hM
  rw [Ans.get_mk]
  exact ha

/-- An answer of another degree reads as `(1, [])`. -/
theorem get_of_ne {a : Ans} {M : ℕ} (hM : ¬a.1 = M) : a.get M = (1, []) := by
  rw [Ans.get, dite_eq_right hM]

set_option maxHeartbeats 400000 in
/-- **Reading an answer at a degree on the word RAM** (refines `Ans.get`). With an answer `a` at
`pa` (`CoAnsAt`) below the frontier `f`, a degree `M` in `nd`, and `f + alloc M` fitting a word,
the program leaves in `res` the address of a coset node of `a.get M`, within `time M`
instructions; the frontier ends in `[f, f + alloc M]`, memory below `f` and the inputs are
unchanged. -/
theorem exec {w : ℕ} (x : Data 28) {M f : ℕ} {a : Ans} (hf : x.regs frontier = f)
    (hnd : x.regs nd = M) (ha : CoAnsAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + alloc M)) :
    ∃ y, ExecWithin w program x y (time M) ∧
      LCosetAt w y.mem (y.regs res) (a.get M) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc M ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs nd = M := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hP] at ha
  have hdeg := ha.deg
  have hPf := ha.1
  obtain ⟨Q, hQ⟩ : ∃ q, x.mem (P + 1) = q := ⟨_, rfl⟩
  rw [hQ] at hdeg
  have hal : alloc M = M + 5 := rfl
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fP : Fits w (P + 1) := hfit.of_le (by omega)
  unfold program
  by_cases hM : a.1 = M
  · have hget := lcosetAt_get_of_eq ha hM
    wram_exec [hP, hQ, hdeg, hnd, hM]
    refine ⟨by unfold time; omega, ?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun c _ => by wram_simp, by wram_simp [hP], by wram_simp [hnd]⟩
    wram_simp [hf]
    exact hget
  · rw [get_of_ne hM]
    have hne : ¬a.1 = M := hM
    wram_exec [hP, hQ, hdeg, hnd, hne, hf]
    refine WP.name fun z₁ hz₁ => ?_
    wram_call (MergeNilW.exec (z₁.comap ebank) (N := M) (f := f)
        (by show z₁.regs eFr = f; subst hz₁; wram_simp [hf])
        (by show z₁.regs eN = M; subst hz₁; wram_simp [hnd])
        (by unfold alloc at hfit; exact hfit))
      renamed ebank_injective with u₁ ⟨⟨hres₁, hout₁, hfr₁, hmem₁, -⟩, hframe₁⟩
    have k₁ : ∀ i : Fin 28, i.val < 8 → u₁.regs i = z₁.regs i :=
      fun i hi => hframe₁ i fun j => ebank_ne j i hi
    have u₁pa : u₁.regs pa = P := by rw [k₁ pa (by decide)]; subst hz₁; wram_simp [hP]
    have u₁nd : u₁.regs nd = M := by rw [k₁ nd (by decide)]; subst hz₁; wram_simp [hnd]
    have hout₁' : LCosetAt w u₁.mem (u₁.regs eRes) ((1, []) : LCoset M) (u₁.regs eFr) := hout₁
    have hfr₁' : u₁.regs eFr = f + MergeNilW.alloc M := hfr₁
    have hres₁' : f ≤ u₁.regs eRes := hres₁
    wram_exec
    refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; unfold alloc; omega,
      fun c hc => ?_, by wram_simp [u₁pa]; exact hP.symm, by wram_simp [u₁nd]⟩
    · wram_simp
      exact hout₁'
    · wram_simp
      rw [hmem₁ c hc]
      subst hz₁
      rfl

/-- `AnsGetW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin 28 → Fin r') (hg : g.Injective) (x : Data r') {M f : ℕ}
    {a : Ans} (hf : x.regs (g frontier) = f) (hnd : x.regs (g nd) = M)
    (ha : CoAnsAt w x.mem (x.regs (g pa)) a f) (hfit : Fits w (f + alloc M)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M) ∧
      LCosetAt w y.mem (y.regs (g res)) (a.get M) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc M ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pa) = x.regs (g pa) ∧ y.regs (g nd) = M ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hnd ha hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end AnsGetW

end ShortestVectorLIP.WordRAM.SW19W
