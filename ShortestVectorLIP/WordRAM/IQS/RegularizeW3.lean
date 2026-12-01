import ShortestVectorLIP.WordRAM.IQS.RegularizeW2

/-!
# [IQS18] on the word RAM, VIII (continued): the back of a round

The second part of a round of the window loop: without a minor the round stops (`noneCode`); with a minor `(I, J)`
it computes the blocks of `J` and of `I` (`BlocksW`), and deletes the first partial block column (`updC`), or else the
first partial block row (`updR`), or stops with the window `iqsWindowOf I J` (`winCode`). `RegularizeW.some_exec` is
the contract of the second case. It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RegularizeW

/-- **No minor**: the result is the coefficients at `pXn` and the window `none` (one cell `0`, three cells reserved). -/
theorem noneCode_exec {w : ℕ} (y : Data 448) {F L : ℕ} (hf : y.regs rgFrontier = F) (hthree : y.regs three = 3)
    (hone : y.regs one = 1) (hlim : y.regs lim = L) (hfit : Fits w (F + 3)) :
    ∃ z, ExecWithin w noneCode y z 8 ∧ z.regs rgFrontier = F + 3 ∧ z.regs rgRes = y.regs pXn ∧
      z.regs rgWin = F ∧ z.mem F = 0 ∧ (∀ a, a ≠ F → z.mem a = y.mem a) ∧ z.regs done = 1 ∧ z.regs cnt = L ∧
      ∀ q : Fin 448, q ≠ qw → q ≠ rgFrontier → q ≠ t → q ≠ rgRes → q ≠ rgWin → q ≠ done → q ≠ cnt →
        z.regs q = y.regs q := by
  have hf₀ : Fits w 0 := hfit.of_le (by omega)
  unfold noneCode
  wram_exec [hf, hthree, hone, hlim]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun a ha => by wram_simp, by wram_simp,
    by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩

set_option maxHeartbeats 4000000 in
/-- **Delete the first partial block column**: the mask `Function.update aC b false` at `pC`, the coefficients of the
next round at `pXc`, one more round. -/
theorem updC_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 448) {n F AC j : ℕ} {aC : Fin n → Bool} {b : Fin n}
    (hf : y.regs rgFrontier = F) (hpc : y.regs pC = AC) (hnn : y.regs nn = n) (hbJ : y.regs bJ = b)
    (hcnt : y.regs cnt = j) (hone : y.regs one = 1) (hC : MaskAt y.mem AC aC F) (hfit : Fits w (F + n))
    (hfj : Fits w (j + 1)) :
    ∃ z, ExecWithin w updC y z (MaskUpdW.time n + 8) ∧
      MaskAt z.mem (z.regs pC) (Function.update aC b false) (z.regs rgFrontier) ∧ z.regs rgFrontier = F + n ∧
      z.regs pXc = y.regs pXn ∧ z.regs cnt = j + 1 ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 448, 384 ≤ q.val → q ≠ pC → q ≠ rgFrontier → q ≠ pXc → q ≠ cnt → z.regs q = y.regs q := by
  unfold updC
  wram_exec [hf, hpc, hnn, hbJ]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin 448, 12 ≤ q.val → y₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ qFr := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₂ : q ≠ qPa := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₃ : q ≠ qNk := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₄ : q ≠ qNb := fun e => by rw [e] at hq; exact absurd hq (by decide)
    subst hy₁; wram_simp
  wram_call (MaskUpdW.exec_rename (natBank (k := 12) (n := 448) (by norm_num)) (natBank_injective _) hw y₁
    (k := n) (f := F) (A := AC) (a := aC) (b := b) (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp [hpc])
    (by subst hy₁; wram_simp [hnn]) (by subst hy₁; wram_simp [hbJ]) (by rw [em₁]; exact hC) hfit)
    with y₂ ⟨hres₂, hC₂, hF₂, hm₂, -, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 448, 12 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have r₂R : y₂.regs qRes = F := hres₂
  have r₂F : y₂.regs qFr = F + n := hF₂
  rw [hF₂] at hC₂
  have y₂x : y₂.regs pXn = y.regs pXn := by rw [k₂ pXn (by decide), k₁ pXn (by decide)]
  have y₂c : y₂.regs cnt = j := by rw [k₂ cnt (by decide), k₁ cnt (by decide), hcnt]
  have y₂o : y₂.regs one = 1 := by rw [k₂ one (by decide), k₁ one (by decide), hone]
  wram_exec [r₂R, r₂F, y₂x, y₂c, y₂o]
  refine ⟨by wram_simp; exact hC₂, by wram_simp, by wram_simp, by wram_simp, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp; rw [hm₂ a ha, em₁]
  · wram_simp; rw [k₂ q (by omega), k₁ q (by omega)]

set_option maxHeartbeats 4000000 in
/-- **Delete the first partial block row**: the mask `Function.update aR a false` at `pR`, the coefficients of the next
round at `pXc`, one more round. -/
theorem updR_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 448) {m F AR j : ℕ} {aR : Fin m → Bool} {a : Fin m}
    (hf : y.regs rgFrontier = F) (hpr : y.regs pR = AR) (hmm : y.regs mm = m) (haI : y.regs aI = a)
    (hcnt : y.regs cnt = j) (hone : y.regs one = 1) (hR : MaskAt y.mem AR aR F) (hfit : Fits w (F + m))
    (hfj : Fits w (j + 1)) :
    ∃ z, ExecWithin w updR y z (MaskUpdW.time m + 8) ∧
      MaskAt z.mem (z.regs pR) (Function.update aR a false) (z.regs rgFrontier) ∧ z.regs rgFrontier = F + m ∧
      z.regs pXc = y.regs pXn ∧ z.regs cnt = j + 1 ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ q : Fin 448, 384 ≤ q.val → q ≠ pR → q ≠ rgFrontier → q ≠ pXc → q ≠ cnt → z.regs q = y.regs q := by
  unfold updR
  wram_exec [hf, hpr, hmm, haI]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin 448, 12 ≤ q.val → y₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ qFr := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₂ : q ≠ qPa := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₃ : q ≠ qNk := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₄ : q ≠ qNb := fun e => by rw [e] at hq; exact absurd hq (by decide)
    subst hy₁; wram_simp
  wram_call (MaskUpdW.exec_rename (natBank (k := 12) (n := 448) (by norm_num)) (natBank_injective _) hw y₁
    (k := m) (f := F) (A := AR) (a := aR) (b := a) (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp [hpr])
    (by subst hy₁; wram_simp [hmm]) (by subst hy₁; wram_simp [haI]) (by rw [em₁]; exact hR) hfit)
    with y₂ ⟨hres₂, hR₂, hF₂, hm₂, -, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 448, 12 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have r₂R : y₂.regs qRes = F := hres₂
  have r₂F : y₂.regs qFr = F + m := hF₂
  rw [hF₂] at hR₂
  have y₂x : y₂.regs pXn = y.regs pXn := by rw [k₂ pXn (by decide), k₁ pXn (by decide)]
  have y₂c : y₂.regs cnt = j := by rw [k₂ cnt (by decide), k₁ cnt (by decide), hcnt]
  have y₂o : y₂.regs one = 1 := by rw [k₂ one (by decide), k₁ one (by decide), hone]
  wram_exec [r₂R, r₂F, y₂x, y₂c, y₂o]
  refine ⟨by wram_simp; exact hR₂, by wram_simp, by wram_simp, by wram_simp, fun c hc => ?_,
    fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp; rw [hm₂ c hc, em₁]
  · wram_simp; rw [k₂ q (by omega), k₁ q (by omega)]

/-- **The window of the blocks met**: if both lists have `r` entries, the flag `1` and the two list pointers,
otherwise the flag `0`, in three cells at the frontier; the result is the coefficients at `pXn`. -/
theorem winCode_exec {w : ℕ} (y : Data 448) {r F L LI LJ : ℕ} (hf : y.regs rgFrontier = F)
    (hthree : y.regs three = 3) (hone : y.regs one = 1) (hlim : y.regs lim = L) (hrr : y.regs rgR = r)
    (hlI : y.regs lI = LI) (hlJ : y.regs lJ = LJ) (hfit : Fits w (F + 3)) :
    ∃ z, ExecWithin w winCode y z 16 ∧ z.regs rgFrontier = F + 3 ∧ z.regs rgRes = y.regs pXn ∧
      z.regs rgWin = F ∧
      ((y.regs nI = r ∧ y.regs nJ = r ∧ z.mem F = 1 ∧ z.mem (F + 1) = LI ∧ z.mem (F + 2) = LJ) ∨
        (¬(y.regs nI = r ∧ y.regs nJ = r) ∧ z.mem F = 0)) ∧
      (∀ a, ¬(F ≤ a ∧ a < F + 3) → z.mem a = y.mem a) ∧ z.regs done = 1 ∧ z.regs cnt = L ∧
      ∀ q : Fin 448, q ≠ qw → q ≠ rgFrontier → q ≠ t → q ≠ rgRes → q ≠ rgWin → q ≠ done → q ≠ cnt →
        z.regs q = y.regs q := by
  have hf₀ : Fits w 0 := hfit.of_le (by omega)
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  by_cases hI : y.regs nI = r
  · by_cases hJ : y.regs nJ = r
    · unfold winCode
      wram_exec [hf, hthree, hone, hlim, hrr, hI, hJ, hlI, hlJ]
      refine ⟨by wram_simp, by wram_simp, by wram_simp, Or.inl ⟨hI, hJ, by wram_simp, by wram_simp, by wram_simp⟩,
        fun a ha => ?_, by wram_simp, by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
      have n₁ : F + 1 + 1 ≠ a := fun e => ha ⟨by omega, by omega⟩
      have n₂ : F + 1 ≠ a := fun e => ha ⟨by omega, by omega⟩
      have n₃ : F ≠ a := fun e => ha ⟨by omega, by omega⟩
      wram_simp
    · unfold winCode
      wram_exec [hf, hthree, hone, hlim, hrr, hI, hJ]
      refine ⟨by wram_simp, by wram_simp, by wram_simp, Or.inr ⟨fun h => hJ h.2, by wram_simp⟩,
        fun a ha => ?_, by wram_simp, by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
      have n₃ : F ≠ a := fun e => ha ⟨by omega, by omega⟩
      wram_simp
  · unfold winCode
    wram_exec [hf, hthree, hone, hlim, hrr, hI]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, Or.inr ⟨fun h => hI h.1, by wram_simp⟩,
      fun a ha => ?_, by wram_simp, by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
    have n₃ : F ≠ a := fun e => ha ⟨by omega, by omega⟩
    wram_simp

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
