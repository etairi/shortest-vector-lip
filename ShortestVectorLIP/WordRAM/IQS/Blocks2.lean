import ShortestVectorLIP.WordRAM.IQS.Blocks

/-!
# [IQS18] on the word RAM, VI (continued): masks of the window loop

The window procedure of [IQS18] Lemma 4.1 (`iqsWindowLoop`) starts from the full masks of block rows and columns and
deletes one block per round (`Function.update a b false`). Masks are word arrays of `0`/`1` (`MaskAt`). Both programs
write a fresh mask at the frontier (persistent data). It proves no numbered lemma of the paper.

* `FillW` (`8` registers): the full mask `fun _ => true` of length `k`; `time k = 5 k + 6`, `alloc k = k`.
* `MaskUpdW` (`12` registers): the mask `Function.update a b false` from the mask `a`; `time k = 10 k + 6`,
  `alloc k = k`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The full mask -/

namespace FillW

/-- The frontier. -/
abbrev frontier : Fin 8 := 0
/-- Input: the length `k` (preserved). -/
abbrev nk : Fin 8 := 1
/-- Output: the address of the mask. -/
abbrev res : Fin 8 := 2
/-- Constant one. -/
abbrev one : Fin 8 := 3
/-- The loop counter. -/
abbrev ix : Fin 8 := 4
/-- Scratch. -/
abbrev t : Fin 8 := 5

/-- One cell. -/
def body : Code .standard 8 := ram[ t ← res + ix; *t ← one; ix ← ix + one ]

/-- **The full mask** of length `k` at the frontier. -/
def program : Code .standard 8 := ram[ one ← #1; res ← frontier; frontier ← res + nk; ix ← #0;
  while ix < nk do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (k : ℕ) : ℕ := 5 * k + 6

/-- The invariant after `j` cells. -/
def Inv (y₀ : Data 8) (R : ℕ) (j : ℕ) (y : Data 8) : Prop :=
  (∀ q : Fin 8, q ≠ t → q ≠ ix → y.regs q = y₀.regs q) ∧ (∀ c < j, y.mem (R + c) = 1) ∧
    (∀ a, ¬(R ≤ a ∧ a < R + j) → y.mem a = y₀.mem a)

/-- One cell. -/
theorem body_exec {w : ℕ} (y₀ : Data 8) {R k : ℕ} (hres : y₀.regs res = R) (hone : y₀.regs one = 1)
    (hfit : Fits w (R + k)) (y : Data 8) (hy : Inv y₀ R (y.regs ix) y) (hlt : y.regs ix < k) :
    ∃ z, ExecWithin w body y z 3 ∧ Inv y₀ R (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ix = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_res : y.regs res = R := by rw [hregs res (by decide) (by decide), hres]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (R + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => (1 : ℕ)) hpre hrest rfl
  unfold body
  wram_exec [r_res, hj, r_one]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-- **The full mask on the word RAM.** For `k` in `nk`, the frontier `f` and the largest address `f + k` fitting a
word, the program writes the mask `fun _ => true` of length `k` at `f` (`MaskAt`), leaves `f` in `res` and advances the
frontier to `f + k`, within `time k` instructions. Memory below `f` and `nk` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 8) {k f : ℕ} (hf : x.regs frontier = f) (hk : x.regs nk = k)
    (hfit : Fits w (f + k)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.regs res = f ∧
      MaskAt y.mem f (fun _ : Fin k => true) (y.regs frontier) ∧ y.regs frontier = f + k ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs nk = k := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₀ : Fits w 0 := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hk]
  refine WP.name fun y₀ hy₀ => ?_
  have e_res : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e_ix : y₀.regs ix = 0 := by subst hy₀; wram_simp
  have e_k : y₀.regs nk = k := by subst hy₀; wram_simp [hk]
  have e_fr : y₀.regs frontier = f + k := by subst hy₀; wram_simp [hf, hk]
  have e_mem : y₀.mem = x.mem := by subst hy₀; rfl
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := nk) (N := k) (T := 3)
    (body := body) (Inv y₀ f) (fun y hy => by rw [hy.1 nk (by decide) (by decide), e_k])
    (body_exec y₀ e_res e_one hfit) (by omega) ⟨fun _ _ _ => rfl, fun c hc => by rw [e_ix] at hc; omega,
      fun a _ => rfl⟩
  rw [e_ix, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have y_fr : y.regs frontier = f + k := by rw [hregs frontier (by decide) (by decide), e_fr]
  refine ⟨by unfold time; omega, by rw [hregs res (by decide) (by decide), e_res], ?_, y_fr,
    fun a ha => by rw [hrest a (by omega), e_mem], by rw [hregs nk (by decide) (by decide), e_k]⟩
  rw [y_fr]
  refine ⟨by simp, fun c hc => ?_⟩
  simp only [List.length_ofFn] at hc
  rw [hpre c hc, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  rfl

/-- `FillW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 8 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {k f : ℕ}
    (hf : x.regs (g frontier) = f) (hk : x.regs (g nk) = k) (hfit : Fits w (f + k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.regs (g res) = f ∧
      MaskAt y.mem f (fun _ : Fin k => true) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + k ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g nk) = k ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hg (exec hw (x.comap g) hf hk hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end FillW

/-! ### Deleting a block from a mask -/

namespace MaskUpdW

/-- The frontier. -/
abbrev frontier : Fin 12 := 0
/-- Input: the mask (`MaskAt`; preserved). -/
abbrev pa : Fin 12 := 1
/-- Input: its length `k` (preserved). -/
abbrev nk : Fin 12 := 2
/-- Input: the block `b` to delete (preserved). -/
abbrev nb : Fin 12 := 3
/-- Output: the address of the new mask. -/
abbrev res : Fin 12 := 4
/-- Constant one. -/
abbrev one : Fin 12 := 5
/-- The loop counter. -/
abbrev ix : Fin 12 := 6
/-- Scratch. -/
abbrev t : Fin 12 := 7
/-- Scratch. -/
abbrev v : Fin 12 := 8

/-- One cell: the entry of the old mask, or `0` at the deleted block. -/
def body : Code .standard 12 := ram[
  t ← pa + ix; v ← *t; if ix = nb then [ v ← #0 ] else [ v ← v ]; t ← res + ix; *t ← v; ix ← ix + one ]

/-- **The mask `Function.update a b false`** at the frontier. -/
def program : Code .standard 12 := ram[ one ← #1; res ← frontier; frontier ← res + nk; ix ← #0;
  while ix < nk do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (k : ℕ) : ℕ := 10 * k + 6

/-- The invariant after `j` cells, for the old mask at `A` (from the data `y₀` at the start). -/
def Inv (y₀ : Data 12) (A R b : ℕ) (j : ℕ) (y : Data 12) : Prop :=
  (∀ q : Fin 12, q ≠ t → q ≠ v → q ≠ ix → y.regs q = y₀.regs q) ∧
    (∀ c < j, y.mem (R + c) = if c = b then 0 else y₀.mem (A + c)) ∧
    (∀ a, ¬(R ≤ a ∧ a < R + j) → y.mem a = y₀.mem a)

/-- One cell. -/
theorem body_exec {w : ℕ} (y₀ : Data 12) {A R b k : ℕ} (hpa : y₀.regs pa = A) (hres : y₀.regs res = R)
    (hb : y₀.regs nb = b) (hone : y₀.regs one = 1) (hAR : A + k ≤ R) (hv : ∀ c < k, y₀.mem (A + c) ≤ 1)
    (hfit : Fits w (R + k)) (y : Data 12) (hy : Inv y₀ A R b (y.regs ix) y) (hlt : y.regs ix < k) :
    ∃ z, ExecWithin w body y z 8 ∧ Inv y₀ A R b (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ix = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pa : y.regs pa = A := by rw [hregs pa (by decide) (by decide) (by decide), hpa]
  have r_res : y.regs res = R := by rw [hregs res (by decide) (by decide) (by decide), hres]
  have r_b : y.regs nb = b := by rw [hregs nb (by decide) (by decide) (by decide), hb]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have m_a : y.mem (A + j) = y₀.mem (A + j) := hrest _ (by omega)
  have hf₁ : Fits w (A + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (R + j) := hfit.of_le (by omega)
  have hf₃ : Fits w (j + 1) := hfit.of_le (by omega)
  have hf₀ : Fits w 0 := hfit.of_le (by omega)
  have hfv : Fits w (y₀.mem (A + j)) := hfit.of_le (by have := hv j hlt; omega)
  by_cases hjb : j = b
  · subst hjb
    unfold body
    wram_exec [r_pa, hj, m_a, r_b, r_res, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, fun c hc => ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs q h₁ h₂ h₃
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
      · have hne : R + j ≠ R + c := by omega
        have hne' : R + c ≠ R + j := by omega
        have hcj : c ≠ j := by omega
        wram_simp
        rw [hpre c hc', ite_eq_right hcj]
      · wram_simp
    · have hne : R + j ≠ a := fun h => ha ⟨by omega, by omega⟩
      have hne' : a ≠ R + j := fun h => ha ⟨by omega, by omega⟩
      wram_simp
      exact hrest a (fun h => ha ⟨h.1, by omega⟩)
  · unfold body
    wram_exec [r_pa, hj, m_a, r_b, hjb, r_res, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, fun c hc => ?_, fun a ha => ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs q h₁ h₂ h₃
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
      · have hne : R + j ≠ R + c := by omega
        have hne' : R + c ≠ R + j := by omega
        wram_simp
        exact hpre c hc'
      · wram_simp
        rw [ite_eq_right hjb]
    · have hne : R + j ≠ a := fun h => ha ⟨by omega, by omega⟩
      have hne' : a ≠ R + j := fun h => ha ⟨by omega, by omega⟩
      wram_simp
      exact hrest a (fun h => ha ⟨h.1, by omega⟩)

/-- **Deleting a block from a mask on the word RAM.** For a mask `a : Fin k → Bool` at `pa` (`MaskAt`) below the
frontier `f`, `k` in `nk`, a block `b` in `nb` and the largest address `f + k` fitting a word, the program writes the
mask `Function.update a b false` at `f` (`MaskAt`), leaves `f` in `res` and advances the frontier to `f + k`, within
`time k` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {k f A : ℕ} {a : Fin k → Bool} {b : Fin k}
    (hf : x.regs frontier = f) (hpa : x.regs pa = A) (hk : x.regs nk = k) (hb : x.regs nb = b)
    (hA : MaskAt x.mem A a f) (hfit : Fits w (f + k)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.regs res = f ∧
      MaskAt y.mem f (Function.update a b false) (y.regs frontier) ∧ y.regs frontier = f + k ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pa = A ∧ y.regs nk = k ∧ y.regs nb = b := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf : A + k ≤ f := by have := hA.1; simpa using this
  have hAv : ∀ c < k, x.mem (A + c) ≤ 1 := fun c hc => by
    rw [hA.get ⟨c, hc⟩]
    cases a ⟨c, hc⟩ <;> simp
  unfold program
  wram_exec [hf, hk]
  refine WP.name fun y₀ hy₀ => ?_
  have e_res : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have e_one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e_ix : y₀.regs ix = 0 := by subst hy₀; wram_simp
  have e_k : y₀.regs nk = k := by subst hy₀; wram_simp [hk]
  have e_pa : y₀.regs pa = A := by subst hy₀; wram_simp [hpa]
  have e_b : y₀.regs nb = b := by subst hy₀; wram_simp [hb]
  have e_fr : y₀.regs frontier = f + k := by subst hy₀; wram_simp [hf, hk]
  have e_mem : y₀.mem = x.mem := by subst hy₀; rfl
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := nk) (N := k) (T := 8)
    (body := body) (Inv y₀ A f b) (fun y hy => by rw [hy.1 nk (by decide) (by decide) (by decide), e_k])
    (body_exec y₀ e_pa e_res e_b e_one hAf (fun c hc => by rw [e_mem]; exact hAv c hc) hfit) (by omega)
    ⟨fun _ _ _ _ => rfl, fun c hc => by rw [e_ix] at hc; omega, fun a _ => rfl⟩
  rw [e_ix, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have y_fr : y.regs frontier = f + k := by rw [hregs frontier (by decide) (by decide) (by decide), e_fr]
  refine ⟨by unfold time; omega, by rw [hregs res (by decide) (by decide) (by decide), e_res], ?_, y_fr,
    fun c hc => by rw [hrest c (by omega), e_mem], by rw [hregs pa (by decide) (by decide) (by decide), e_pa],
    by rw [hregs nk (by decide) (by decide) (by decide), e_k], by rw [hregs nb (by decide) (by decide) (by decide), e_b]⟩
  rw [y_fr]
  refine ⟨by simp, fun c hc => ?_⟩
  simp only [List.length_ofFn] at hc
  rw [hpre c hc, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, e_mem]
  by_cases hcb : c = (b : ℕ)
  · rw [ite_eq_left hcb]
    have : (⟨c, hc⟩ : Fin k) = b := Fin.ext hcb
    rw [this, Function.update_self]
    rfl
  · rw [ite_eq_right hcb, hA.get ⟨c, hc⟩]
    have : (⟨c, hc⟩ : Fin k) ≠ b := fun h => hcb (by rw [← h])
    rw [Function.update_of_ne this]

/-- `MaskUpdW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {k f A : ℕ}
    {a : Fin k → Bool} {b : Fin k} (hf : x.regs (g frontier) = f) (hpa : x.regs (g pa) = A)
    (hk : x.regs (g nk) = k) (hb : x.regs (g nb) = b) (hA : MaskAt x.mem A a f) (hfit : Fits w (f + k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.regs (g res) = f ∧
      MaskAt y.mem f (Function.update a b false) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + k ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pa) = A ∧ y.regs (g nk) = k ∧ y.regs (g nb) = b ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpa hk hb hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end MaskUpdW

end ShortestVectorLIP.WordRAM.IqsW
