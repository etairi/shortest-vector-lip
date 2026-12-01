import ShortestVectorLIP.WordRAM.IQS.EvConst

/-!
# [IQS18] on the word RAM: the values of the codes as rationals

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. A code vector `c` is stored as words (`CodeVecAt`): `0`
for an input code and `k + 1` for the candidate `k`. The evaluations at a grid point use the value `k` of a candidate as
a rational factor. This module computes the vector of the values `word − 1` (truncated: `0` for the input codes),
that is `iqsCodeVal (c j)`. It proves no numbered lemma of the paper.

* `KTabW`: for the words `vⱼ = m (P + j)`, `j < q`, the vector `(vⱼ − 1)_{j<q}` (`VecAt`), by `q` calls of
  `RatOfWordW`.

## Costs

For words at most `2^l + 1`: `KTabW.time q l = q (RatOfWordW.time l + 14) + 8`,
`KTabW.alloc q l = q + 1 + q RatOfWordW.alloc l`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace KTabW

/-- The word of `RatOfWordW` (bank register `RatOfWordW.vv`). -/
abbrev nVv : Fin 40 := 20
/-- The radix of `RatOfWordW` (bank register `RatOfWordW.beta`). -/
abbrev nBeta : Fin 40 := 21
/-- The frontier of `RatOfWordW` (bank register `RatOfWordW.frontier`). -/
abbrev nFrontier : Fin 40 := 22
/-- The result of `RatOfWordW` (bank register `RatOfWordW.res`). -/
abbrev nRes : Fin 40 := 23
/-- Constant one. -/
abbrev one : Fin 40 := 30
/-- Output: the address `f` of the vector. -/
abbrev res : Fin 40 := 31
/-- Input: the number `q` of words (preserved). -/
abbrev qq : Fin 40 := 32
/-- Input: the address `P` of the words (preserved). -/
abbrev pw : Fin 40 := 33
/-- The radix (preserved). -/
abbrev beta : Fin 40 := 34
/-- The frontier. -/
abbrev frontier : Fin 40 := 35
/-- The loop index `j`. -/
abbrev jj : Fin 40 := 36
/-- Scratch. -/
abbrev ta : Fin 40 := 37
/-- Scratch. -/
abbrev sa : Fin 40 := 38

/-- The bank of `RatOfWordW`. -/
theorem h24 : 24 ≤ 40 := by norm_num

/-- Round `j`: the word `vⱼ − 1` as a rational (`RatOfWordW`), its address into the cell `f + 1 + j`. -/
def body : Code .standard 40 := ram[
  ta ← pw + jj; ta ← *ta; ta ← ta - one;
  nVv ← ta; nBeta ← beta; nFrontier ← frontier;
  ⟪RatOfWordW.program.rename (natBank h24)⟫;
  sa ← res + one; sa ← sa + jj; ta ← nRes; *sa ← ta; frontier ← nFrontier; jj ← jj + one ]

/-- **The values of the words** at the frontier `f`: the length cell, the `q` pointer cells, then `body` for
`j = 0, …, q − 1`. -/
def program : Code .standard 40 := ram[
  one ← #1; res ← frontier; *res ← qq; ta ← qq + one; frontier ← frontier + ta; jj ← #0;
  while jj < qq do [ ⟪body⟫ ] ]

/-- The instruction bound, for words at most `2^l + 1`. -/
def time (q l : ℕ) : ℕ := q * (RatOfWordW.time l + 14) + 8

/-- The cells allocated at the frontier. -/
def alloc (q l : ℕ) : ℕ := q + 1 + q * RatOfWordW.alloc l

/-- The invariant after `j` rounds, for the data `x₀` at the start of the loop, the words `v` and `L = f + q + 1`. -/
def Inv (w : ℕ) (x₀ : Data 40) (v : ℕ → ℕ) (f L A : ℕ) (j : ℕ) (y : Data 40) : Prop :=
  (∀ r : Fin 40, 24 ≤ r.val → r ≠ jj → r ≠ ta → r ≠ sa → r ≠ frontier → y.regs r = x₀.regs r) ∧
    L ≤ y.regs frontier ∧ y.regs frontier ≤ L + j * A ∧
    (∀ j' < j, RatAbove w y.mem (y.mem (f + 1 + j')) ((v j' - 1 : ℕ) : ℚ) L (y.regs frontier)) ∧
    (∀ a < L, (∀ j' < j, a ≠ f + 1 + j') → y.mem a = x₀.mem a)

set_option maxHeartbeats 1000000 in
/-- **One round.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 40) {q l f P : ℕ} {v : ℕ → ℕ}
    (x0_res : x₀.regs res = f) (x0_one : x₀.regs one = 1) (x0_pw : x₀.regs pw = P)
    (x0_beta : x₀.regs beta = radix w) (hPf : P + q ≤ f) (hv : ∀ j < q, x₀.mem (P + j) = v j)
    (hvl : ∀ j < q, v j ≤ 2 ^ l + 1) (hL : Fits w (2 ^ l + 1)) (hfit : Fits w (f + alloc q l)) (y : Data 40)
    (hy : Inv w x₀ v f (f + q + 1) (RatOfWordW.alloc l) (y.regs jj) y) (hlt : y.regs jj < q) :
    ∃ z, ExecWithin w body y z (RatOfWordW.time l + 12) ∧
      Inv w x₀ v f (f + q + 1) (RatOfWordW.alloc l) (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hFlo, hFhi, hcells, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hFlo hFhi hcells
  have r_res : y.regs res = f := by rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), x0_res]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), x0_one]
  have r_pw : y.regs pw = P := by rw [hregs pw (by decide) (by decide) (by decide) (by decide) (by decide), x0_pw]
  have r_beta : y.regs beta = radix w := by
    rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]
  have hal : alloc q l = q + 1 + q * RatOfWordW.alloc l := rfl
  have hjA : (j + 1) * RatOfWordW.alloc l ≤ q * RatOfWordW.alloc l := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * RatOfWordW.alloc l = j * RatOfWordW.alloc l + RatOfWordW.alloc l := Nat.succ_mul _ _
  have c_v : y.mem (P + j) = v j := by
    rw [hmem (P + j) (by omega) fun j' _ => by omega, hv j hlt]
  have hvj := hvl j hlt
  have hf₁ : Fits w (P + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (v j - 1) := hL.of_le (le_trans (Nat.sub_le _ _) hvj)
  have hf₃ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have hf₅ : Fits w (j + 1) := hfit.of_le (by omega)
  have hvl' : v j - 1 ≤ 2 ^ l := Nat.sub_le_iff_le_add.mpr hvj
  unfold body
  wram_exec [r_pw, hj, c_v, r_one, r_beta, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_v : x₁.regs nVv = v j - 1 := by subst hx₁; wram_simp [r_pw, hj, c_v, r_one]
  have g_b : x₁.regs nBeta = radix w := by subst hx₁; wram_simp [r_beta]
  have g_f : x₁.regs nFrontier = F := by subst hx₁; wram_simp [hF]
  have g_keep : ∀ r : Fin 40, 24 ≤ r.val → r ≠ ta → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ nVv := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ nBeta := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ nFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (RatOfWordW.exec hw (x₁.comap (natBank h24)) (l := l) (f := F) g_b g_f g_v hf₂ hvl'
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hlo₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs nFrontier = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs nRes = F := hres₁
  have hR₁' : RatAt w y₁.mem F ((v j - 1 : ℕ) : ℚ) F₁ := by rw [← hF₁]; exact hR₁
  have hhi₁' : F₁ ≤ F + RatOfWordW.alloc l := by rw [← hF₁]; exact hhi₁
  have hlo₁' : F + 2 ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have k₁ : ∀ r : Fin 40, 24 ≤ r.val → r ≠ ta → y₁.regs r = y.regs r := fun r hr h₁ => by
    rw [hout₁ r (natBank_ne _ hr), g_keep r hr h₁]
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide) (by decide), r_res]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), r_one]
  have y₁jj : y₁.regs jj = j := by rw [k₁ jj (by decide) (by decide), hj]
  wram_exec [y₁res, y₁one, y₁jj, hres₁', hF₁]
  have hmy : ∀ a < F, (Function.update y₁.mem (f + 1 + j) F) a = Function.update y.mem (f + 1 + j) F a := by
    intro a ha
    by_cases h : a = f + 1 + j
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h, hmem₁ a ha, hm₁]
  have htr : ∀ {P' : ℕ} {r : ℚ}, RatAbove w y.mem P' r (f + q + 1) F →
      RatAbove w (Function.update y₁.mem (f + 1 + j) F) P' r (f + q + 1) F₁ := fun h =>
    ((h.update_of_lt (show f + 1 + j < f + q + 1 by omega)).mono_mem hmy).mono (by omega)
  have hnew : RatAbove w (Function.update y₁.mem (f + 1 + j) F) F ((v j - 1 : ℕ) : ℚ) (f + q + 1) F₁ := by
    have h₁ : RatAbove w y₁.mem F ((v j - 1 : ℕ) : ℚ) (f + q + 1) F₁ := ⟨by omega, by omega, by omega, hR₁'⟩
    exact h₁.update_of_lt (show f + 1 + j < f + q + 1 by omega)
  unfold Inv
  refine ⟨⟨fun r h₀ h₁ h₂ h₃ h₄ => ?_, ?_, ?_, fun j' hj' => ?_, fun a ha hne => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₁ r h₀ h₂]
    exact hregs r h₀ h₁ h₂ h₃ h₄
  · wram_simp; omega
  · wram_simp; omega
  · by_cases hjj : j' = j
    · subst hjj
      wram_simp
      exact hnew
    · wram_simp
      rw [hmem₁ _ (by omega), hm₁]
      exact htr (hcells j' (by omega))
  · have hne' := hne j (by omega)
    wram_simp
    rw [hmem₁ a (by omega), hm₁]
    exact hmem a ha fun j' hj' => hne j' (by omega)

/-- **The values of the words.** For `w ≥ 2`, `q` words `vⱼ ≤ 2^l + 1` at `P, …, P + q − 1` below the frontier `f`,
`2^l + 1` and the largest address `f + alloc q l` fitting a word, the program writes the vector `(vⱼ − 1)_{j<q}` at
`f` (`VecAt`), leaves `f` in `res` and advances the frontier, at most to `f + alloc q l`, within `time q l`
instructions. Memory below `f`, the radix, `qq` and `pw` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {q l f P : ℕ} {v : ℕ → ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hqq : x.regs qq = q) (hpw : x.regs pw = P)
    (hPf : P + q ≤ f) (hv : ∀ j < q, x.mem (P + j) = v j) (hvl : ∀ j < q, v j ≤ 2 ^ l + 1)
    (hL : Fits w (2 ^ l + 1)) (hfit : Fits w (f + alloc q l)) :
    ∃ y, ExecWithin w program x y (time q l) ∧ y.regs res = f ∧
      VecAt w y.mem f (fun j : Fin q => ((v j - 1 : ℕ) : ℚ)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc q l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs qq = q ∧ y.regs pw = P := by
  have hal : alloc q l = q + 1 + q * RatOfWordW.alloc l := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₀ : Fits w (q + 1) := hfit.of_le (by omega)
  have hf₁ : Fits w (f + (q + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hqq]
  refine WP.name fun x₀ hx₀ => ?_
  have x0_jj : x₀.regs jj = 0 := by subst hx₀; wram_simp
  have x0_res : x₀.regs res = f := by subst hx₀; wram_simp [hf]
  have x0_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x0_fr : x₀.regs frontier = f + q + 1 := by subst hx₀; wram_simp [hf, hqq]; omega
  have x0_qq : x₀.regs qq = q := by subst hx₀; wram_simp [hqq]
  have x0_pw : x₀.regs pw = P := by subst hx₀; wram_simp [hpw]
  have x0_beta : x₀.regs beta = radix w := by subst hx₀; wram_simp [hbeta]
  have x0_f : x₀.mem f = q := by subst hx₀; wram_simp [hf, hqq]
  have x0_lo : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have hv₀ : ∀ j < q, x₀.mem (P + j) = v j := fun j hj => by rw [x0_lo _ (by omega), hv j hj]
  have hI₀ : Inv w x₀ v f (f + q + 1) (RatOfWordW.alloc l) (x₀.regs jj) x₀ := by
    rw [x0_jj]
    exact ⟨fun _ _ _ _ _ _ => rfl, by omega, by omega, fun j' hj' => absurd hj' (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩
  obtain ⟨y, hrun, ⟨q_regs, q_lo, q_hi, q_cells, q_mem⟩, -⟩ := ExecWithin.loop_count (index := jj) (limit := qq)
    (N := q) (T := RatOfWordW.time l + 12) (body := body) (Inv w x₀ v f (f + q + 1) (RatOfWordW.alloc l))
    (fun z hz => by rw [hz.1 qq (by decide) (by decide) (by decide) (by decide) (by decide), x0_qq])
    (fun z hz hlt => body_exec hw x₀ x0_res x0_one x0_pw x0_beta hPf hv₀ hvl hL hfit z hz hlt)
    (by omega) hI₀
  rw [x0_jj, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have k_reg : ∀ r : Fin 40, 24 ≤ r.val → r ≠ jj → r ≠ ta → r ≠ sa → r ≠ frontier → y.regs r = x₀.regs r := q_regs
  have y_f : y.mem f = q := by rw [q_mem f (by omega) fun j' hj' => by omega, x0_f]
  have hT : q * (RatOfWordW.time l + 12 + 2) = q * (RatOfWordW.time l + 14) := by ring
  refine ⟨by unfold time; omega, ?_, ⟨by omega, y_f, fun i => (q_cells i i.2).2.2.2⟩, by omega, by rw [hal]; omega,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [k_reg res (by decide) (by decide) (by decide) (by decide) (by decide), x0_res]
  · rw [q_mem a (by omega) fun j' hj' => by omega, x0_lo a ha]
  · rw [k_reg beta (by decide) (by decide) (by decide) (by decide) (by decide), x0_beta]
  · rw [k_reg qq (by decide) (by decide) (by decide) (by decide) (by decide), x0_qq]
  · rw [k_reg pw (by decide) (by decide) (by decide) (by decide) (by decide), x0_pw]

/-- **The values of the words on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q l f P : ℕ} {v : ℕ → ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hqq : x.regs (g qq) = q) (hpw : x.regs (g pw) = P) (hPf : P + q ≤ f) (hv : ∀ j < q, x.mem (P + j) = v j)
    (hvl : ∀ j < q, v j ≤ 2 ^ l + 1) (hL : Fits w (2 ^ l + 1)) (hfit : Fits w (f + alloc q l)) :
    ∃ y, ExecWithin w (program.rename g) x y (time q l) ∧ y.regs (g res) = f ∧
      VecAt w y.mem f (fun j : Fin q => ((v j - 1 : ℕ) : ℚ)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc q l ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g qq) = q ∧ y.regs (g pw) = P ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hqq hpw hPf hv hvl hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- `time` is monotone. -/
theorem time_mono {q q' l l' : ℕ} (hq : q ≤ q') (hl : l ≤ l') : time q l ≤ time q' l' := by
  unfold time RatOfWordW.time
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {q q' l l' : ℕ} (hq : q ≤ q') (hl : l ≤ l') : alloc q l ≤ alloc q' l' := by
  unfold alloc RatOfWordW.alloc
  gcongr

end KTabW

end ShortestVectorLIP.WordRAM.IqsW
