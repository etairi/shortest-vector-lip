import ShortestVectorLIP.WordRAM.KL90.MaxBlockW2

/-!
# [KL90] toolkit on the word RAM (stage W1): minimal block systems, part 3

The program `MaxBlockW.program` computing `maxBlockLabels S x` of `Algorithm/KL90/Partition.lean`
(Luk87, Lemma 1.1(2): a minimal block system by maximal blocks) on the word RAM. No result of the
paper is proved here.

## Program (`Fin 96` registers; inputs `pS 0`, `px 1`, `nn 2`, `frontier 3`; output `res 4`)

The discrete labels at the frontier `f` (`idLoop`); then `M` rounds (`maxLoop`, fuel `M`) with a
stop flag (`maxLoop_eq_stopIter`). A round (`roundBody`, `round_exec`): the label of `x`, the array
of copies of `x` and the class of `x` (`fillLoop`, `clsLoop`), the candidates (`candLoop`,
`cand_exec`); a successful round copies the found labels in place (`copyLoop`), a round without
candidate sets the stop flag; the frontier is reset to `f + 1 + M`.

* **`exec`**: with `S` (`PermListAt`, degree `M`) at `pS` below `f`, `x` in `px`, `M` in `nn`:
  `FunAt y.mem f (maxBlockLabels S x) (f + 1 + M)`, `res = f`, final frontier `f + 1 + M`, memory
  below `f` and the inputs unchanged; `exec_rename`.
* Costs: `roundTime M l = M (candTime M l + 2) + 24 M + 30`,
  `time M l = M (roundTime M l + 4) + 6 M + 15`, `alloc M l = 4 M + 4 + l M` (the hypothesis
  `Fits w (f + alloc M |S|)`); `time_mono`, `alloc_mono`, `alloc_le_time`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm

/-- With the stop test, the round leaves the labels. -/
theorem maxStepD_of_maxTest {M : ℕ} {S : List (Equiv.Perm (Fin M))} {x : Fin M}
    {lab : Fin M → Fin M} (h : maxTest S x lab = true) : maxStepD S x lab = lab := by
  unfold maxTest at h
  unfold maxStepD
  cases e : KL90.maxStep S x lab with
  | none => rfl
  | some q => rw [e] at h; exact absurd h (by simp)

namespace MaxBlockW

/-- One round: the label of `x`, the arrays of the pairs, the candidates; the found labels copied
in place, or the stop flag; the frontier reset. -/
def roundBody : Code .standard 96 := ram[
  ad ← lb + one; ad ← ad + px; ux ← *ad;
  pA ← frontier; pB ← pA + mp1; saveY ← pB + mp1; frontier ← saveY;
  ii ← zero; ⟪fillLoop⟫;
  cnt ← zero; ii ← zero; ⟪clsLoop⟫;
  np ← cnt + one;
  fnd ← zero; yy ← zero; ⟪candLoop⟫;
  if fnd = zero then [ stp ← one ] else [ ii ← zero; ⟪copyLoop⟫ ];
  frontier ← saveR ]

/-- One iteration: a round unless stopped. -/
def iterBody : Code .standard 96 := ram[
  if stp = zero then [ ⟪roundBody⟫ ] else [ t ← t ]; kk ← kk + one ]

/-- `M` iterations. -/
def iterLoop : Code .standard 96 := .loop (.lt kk nn) iterBody

/-- **A minimal block system** (`maxBlockLabels S x`): the discrete labels at the frontier, then
`M` rounds with a stop flag. -/
def program : Code .standard 96 := ram[
  zero ← #0; one ← #1; mp1 ← nn + one;
  lb ← frontier; *lb ← nn; ii ← zero; ⟪idLoop⟫;
  frontier ← lb + mp1; saveR ← frontier;
  stp ← zero; kk ← zero; ⟪iterLoop⟫;
  res ← lb ]

/-- The instruction bound of one round, for `M` points and `l` generators. -/
def roundTime (M l : ℕ) : ℕ := M * (candTime M l + 2) + M * 24 + 30

/-- **The instruction bound**, for `M` points and `l` generators. -/
def time (M l : ℕ) : ℕ := M * (roundTime M l + 4) + M * 6 + 15

/-- **The cells used** (a word-size bound): the labels, the two arrays of pairs and one candidate
(`4 M + 4`), and `l M` for the indices of the merging loop of `BlockLabelsW`. -/
def alloc (M l : ℕ) : ℕ := 4 * M + 4 + l * M

/-- The registers below `32` changed by a round. -/
abbrev roundRegs : List (Fin 96) :=
  [ad, t, u, ux, cnt, ii, pA, pB, saveY, fnd, yy, nl, prop, np, ty, v, stp, frontier]

set_option maxHeartbeats 8000000 in
/-- **One round.** With labels `lab` (`FunAt`) at `L` (in `lb`), the generators `S` below `L`, `x`
in `px`, the frontier and `saveR` at `L + 1 + M`, `M` in `nn`, `M + 1` in `mp1` and `stp = 0`, the
round sets `stp` to `maxTest S x lab` and overwrites the labels by `maxStepD S x lab`; the
frontier ends at `L + 1 + M`; memory below `L` and the registers below `32` outside `roundRegs`
are unchanged. -/
theorem round_exec {w : ℕ} (z₀ : Data 96) {M L : ℕ} {S : List (Equiv.Perm (Fin M))}
    {lab : Fin M → Fin M} {x : Fin M} (hlb : z₀.regs lb = L) (hL : FunAt z₀.mem L lab (L + 1 + M))
    (hS : PermListAt w z₀.mem (z₀.regs pS) S L) (hpx : z₀.regs px = x)
    (hF : z₀.regs frontier = L + 1 + M) (hsR : z₀.regs saveR = L + 1 + M) (hnn : z₀.regs nn = M)
    (hmp : z₀.regs mp1 = M + 1) (hone : z₀.regs one = 1) (hzero : z₀.regs zero = 0)
    (hstp : z₀.regs stp = 0)
    (hfit : Fits w (L + 1 + M + (M + 1) + (M + 1) + 1 + M + S.length * M)) :
    ∃ z, ExecWithin w roundBody z₀ z (M * (candTime M S.length + 2) + M * 24 + 30) ∧
      z.regs stp = (maxTest S x lab).toNat ∧ FunAt z.mem L (maxStepD S x lab) (L + 1 + M) ∧
      z.regs frontier = L + 1 + M ∧ (∀ b < L, z.mem b = z₀.mem b) ∧
      ∀ j : Fin 96, j.val < 32 → j ∉ roundRegs → z.regs j = z₀.regs j := by
  set R := L + 1 + M with hRdef
  set B := R + (M + 1) with hBdef
  set Y := B + (M + 1) with hYdef
  have hreadX : z₀.mem (L + 1 + x) = lab x := hL.2.2 x
  have hxM := x.2
  have g0 : Fits w (L + 1) := hfit.of_le (by omega)
  have g1 : Fits w (L + 1 + x) := hfit.of_le (by omega)
  have g2 : Fits w B := hfit.of_le (by omega)
  have g3 : Fits w Y := hfit.of_le (by omega)
  unfold roundBody
  wram_exec [hlb, hone, hpx, hreadX, hF, hmp, hzero]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z₀.mem := by subst hz₁; rfl
  have k₁ : ∀ j : Fin 96, j ≠ ad → j ≠ ux → j ≠ pA → j ≠ pB → j ≠ saveY → j ≠ frontier →
      j ≠ ii → z₁.regs j = z₀.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅ h₆ h₇; subst hz₁; wram_simp
  obtain ⟨z₂, hz₂, hA₂, hm₂, hr₂⟩ := fill_exec z₁ (A := R) (M := M) (x := x)
    (by subst hz₁; wram_simp [hF]) (by subst hz₁; wram_simp [hpx])
    (by subst hz₁; wram_simp [hmp]) (by subst hz₁; wram_simp [hone])
    (by subst hz₁; wram_simp [hzero]) (hfit.of_le (by omega))
  refine WP.of_execWithin hz₂ ?_
  have k₂ : ∀ j : Fin 96, j ≠ ad → j ≠ ux → j ≠ pA → j ≠ pB → j ≠ saveY → j ≠ frontier →
      j ≠ ii → z₂.regs j = z₀.regs j := fun j h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [hr₂ j h₁ h₇, k₁ j h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  have z₂zero : z₂.regs zero = 0 := (k₂ zero (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hzero
  wram_exec [z₂zero]
  refine WP.name fun z₃ hz₃ => ?_
  have em₃ : z₃.mem = z₂.mem := by subst hz₃; rfl
  have hm₃ : ∀ b < R, z₃.mem b = z₀.mem b := fun b hb => by
    rw [em₃, hm₂ b (by omega), em₁]
  have z₁r : ∀ j : Fin 96, j ≠ ad → j ≠ ii → j ≠ cnt → z₃.regs j = z₁.regs j := by
    intro j h₁ h₂ h₃; subst hz₃; wram_simp; exact hr₂ j h₁ h₂
  obtain ⟨z₄, hz₄, hc₄, hB₄, hm₄, hr₄⟩ := cls_exec z₃ (L := L) (B := B) (lab := lab) (x := x)
    (by rw [z₁r lb (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [hlb])
    ((hL.mono_mem fun b hb => hm₃ b hb).mono (by omega))
    (by rw [z₁r pB (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [hF, hmp]; omega)
    (by rw [z₁r ux (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [hreadX])
    (by rw [z₁r nn (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [hnn])
    (by rw [z₁r one (by decide) (by decide) (by decide)]; subst hz₁; wram_simp [hone])
    (by subst hz₃; wram_simp [z₂zero]) (by subst hz₃; wram_simp [z₂zero])
    (hfit.of_le (by omega))
  refine WP.of_execWithin hz₄ ?_
  set c := (clsTake lab x M).length with hc
  have hcM : c ≤ M := by have := length_clsTake_le lab x M; omega
  have k₄ : ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ cnt → j ≠ ii → j ≠ ux → j ≠ pA → j ≠ pB →
      j ≠ saveY → j ≠ frontier → z₄.regs j = z₀.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    rw [hr₄ j h₁ h₂ h₃ h₄, z₁r j h₁ h₄ h₃, k₁ j h₁ h₅ h₆ h₇ h₈ h₉ h₄]
  have z₄one : z₄.regs one = 1 := (k₄ one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
  have z₄zero : z₄.regs zero = 0 := (k₄ zero (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero
  have g4 : Fits w (c + 1) := hfit.of_le (by omega)
  wram_exec [hc₄, z₄one, z₄zero]
  refine WP.name fun z₅ hz₅ => ?_
  have em₅ : z₅.mem = z₄.mem := by subst hz₅; rfl
  have z₅r : ∀ j : Fin 96, j ≠ np → j ≠ fnd → j ≠ yy → z₅.regs j = z₄.regs j := by
    intro j h₁ h₂ h₃; subst hz₅; wram_simp
  have z₅r' : ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ cnt → j ≠ ii → j ≠ ux → j ≠ pA → j ≠ pB →
      j ≠ saveY → j ≠ frontier → j ≠ np → j ≠ fnd → j ≠ yy → z₅.regs j = z₀.regs j :=
    fun j h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
      rw [z₅r j h₁₀ h₁₁ h₁₂, k₄ j h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉]
  have hz₁pA : z₁.regs pA = R := by subst hz₁; wram_simp [hF]
  have hz₁pB : z₁.regs pB = B := by subst hz₁; wram_simp [hF, hmp]; omega
  have hz₁sY : z₁.regs saveY = Y := by subst hz₁; wram_simp [hF, hmp]; omega
  have hz₁fr : z₁.regs frontier = Y := by subst hz₁; wram_simp [hF, hmp]; omega
  have hz₁ux : z₁.regs ux = lab x := by subst hz₁; wram_simp [hreadX]
  have hm₅ : ∀ b < B, z₅.mem b = z₀.mem b ∨ (R ≤ b ∧ b < R + (M + 1)) := by
    intro b hb
    by_cases hbR : R ≤ b ∧ b < R + (M + 1)
    · exact Or.inr hbR
    · left; rw [em₅, hm₄ b hb, em₃, hm₂ b hbR, em₁]
  obtain ⟨z₆, hz₆, hf₆, hs₆, hm₆, hr₆⟩ := cand_exec z₅ (L := L) (R := R) (B := B) (Y := Y)
    (S := S) (lab := lab) (x := x) rfl rfl rfl
    (by rw [z₅r' lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hlb)
    (by
      refine hL.mono_mem fun b hb => ?_
      rw [em₅, hm₄ b (by omega), em₃, hm₂ b (by omega), em₁])
    (by
      rw [z₅r' pS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hS.mono_mem fun b hb => by rw [em₅, hm₄ b (by omega), em₃, hm₂ b (by omega), em₁])
    (by rw [z₅r' px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpx)
    (by rw [z₅r pA (by decide) (by decide) (by decide), hr₄ pA (by decide) (by decide)
      (by decide) (by decide), z₁r pA (by decide) (by decide) (by decide), hz₁pA])
    (fun a ha => by rw [em₅, hm₄ _ (by omega), em₃]; exact hA₂ a ha)
    (by rw [z₅r pB (by decide) (by decide) (by decide), hr₄ pB (by decide) (by decide)
      (by decide) (by decide), z₁r pB (by decide) (by decide) (by decide), hz₁pB])
    (fun i hi => by rw [em₅]; exact hB₄ i hi)
    (by rw [z₅r cnt (by decide) (by decide) (by decide)]; exact hc₄)
    (by subst hz₅; wram_simp [hc₄]; rfl)
    (by rw [z₅r saveY (by decide) (by decide) (by decide), hr₄ saveY (by decide) (by decide)
      (by decide) (by decide), z₁r saveY (by decide) (by decide) (by decide), hz₁sY])
    (by rw [z₅r frontier (by decide) (by decide) (by decide), hr₄ frontier (by decide)
      (by decide) (by decide) (by decide), z₁r frontier (by decide) (by decide) (by decide),
      hz₁fr])
    (by rw [z₅r ux (by decide) (by decide) (by decide), hr₄ ux (by decide) (by decide)
      (by decide) (by decide), z₁r ux (by decide) (by decide) (by decide), hz₁ux])
    (by rw [z₅r' nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hnn)
    (by rw [z₅r one (by decide) (by decide) (by decide), z₄one])
    (by rw [z₅r zero (by decide) (by decide) (by decide), z₄zero])
    (by subst hz₅; wram_simp [z₄zero]) (by subst hz₅; wram_simp [z₄zero])
    (hfit.of_le (by omega))
  refine WP.of_execWithin hz₆ ?_
  have k₆ : ∀ j : Fin 96, j.val < 32 → j ∉ roundRegs → z₆.regs j = z₀.regs j := by
    intro j hj hn
    have hn' := hn
    simp only [roundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, -, -, h₁₈⟩ := hn'
    rw [hr₆ j hj (by simp [candRegs, h₁, h₂, h₃, h₆, h₁₀, h₁₁, h₁₂, h₁₃, h₁₅, h₁₈]),
      z₅r' j h₁ h₂ h₅ h₆ h₄ h₇ h₈ h₉ h₁₈ h₁₄ h₁₀ h₁₁]
  have z₆one : z₆.regs one = 1 := (k₆ one (by decide) (by decide)).trans hone
  have z₆zero : z₆.regs zero = 0 := (k₆ zero (by decide) (by decide)).trans hzero
  have z₆sR : z₆.regs saveR = R := (k₆ saveR (by decide) (by decide)).trans hsR
  have z₆stp : z₆.regs stp = 0 := by
    rw [hr₆ stp (by decide) (by decide), z₅r stp (by decide) (by decide) (by decide)]
    exact (k₄ stp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hstp
  have z₆nn : z₆.regs nn = M := (k₆ nn (by decide) (by decide)).trans hnn
  have z₆lb : z₆.regs lb = L := (k₆ lb (by decide) (by decide)).trans hlb
  have hmL : ∀ b < R, z₆.mem b = z₀.mem b := fun b hb => by
    rw [hm₆ b (by omega) (by omega), em₅, hm₄ b (by omega), em₃, hm₂ b (by omega), em₁]
  have hstep := maxStep_eq S x lab
  cases ho : (List.finRange M).find? (candP S x lab) with
  | none =>
    rw [ho] at hf₆ hstep
    simp only [Option.isSome_none, Bool.toNat_false, Option.map_none] at hf₆ hstep
    have hT : maxTest S x lab = true := by unfold maxTest; rw [hstep]; rfl
    have hD : maxStepD S x lab = lab := maxStepD_of_maxTest hT
    wram_exec [hf₆, z₆zero, z₆one, z₆sR]
    refine ⟨by rw [hT]; wram_simp; rfl, ?_, by wram_simp, fun b hb => ?_, fun j hj hn => ?_⟩
    · rw [hD]
      refine hL.mono_mem fun b hb => ?_
      wram_simp
      exact hmL b (by omega)
    · wram_simp
      exact hmL b (by omega)
    · have hn' := hn
      simp only [roundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h₁₇, h₁₈⟩ := hn'
      wram_simp
      exact k₆ j hj hn
  | some y₀ =>
    rw [ho] at hf₆ hstep
    simp only [Option.isSome_some, Bool.toNat_true, Option.map_some] at hf₆ hstep
    obtain ⟨hnl₆, hG₆⟩ := hs₆ y₀ ho
    have hT : maxTest S x lab = false := by unfold maxTest; rw [hstep]; rfl
    have hD : maxStepD S x lab = KL90.growCand S x lab y₀ := by
      unfold maxStepD; rw [hstep]; rfl
    wram_exec [hf₆, z₆zero, z₆one]
    refine WP.name fun z₇ hz₇ => ?_
    have em₇ : z₇.mem = z₆.mem := by subst hz₇; rfl
    obtain ⟨z₈, hz₈, hc₈, hm₈, hr₈⟩ := copy_exec z₇ (NL := Y) (L := L) (M := M)
      (by subst hz₇; wram_simp [hnl₆]) (by subst hz₇; wram_simp [z₆lb])
      (by subst hz₇; wram_simp [z₆nn]) (by subst hz₇; wram_simp [z₆one])
      (by subst hz₇; wram_simp [z₆zero]) (by omega) (hfit.of_le (by omega))
    refine WP.of_execWithin hz₈ ?_
    have z₈sR : z₈.regs saveR = R := by
      rw [hr₈ saveR (by decide) (by decide) (by decide) (by decide)]
      subst hz₇; wram_simp [z₆sR]
    have z₈stp : z₈.regs stp = 0 := by
      rw [hr₈ stp (by decide) (by decide) (by decide) (by decide)]
      subst hz₇; wram_simp [z₆stp]
    wram_exec [z₈sR]
    refine ⟨by rw [hT]; wram_simp [z₈stp]; rfl, ?_, by wram_simp, fun b hb => ?_,
      fun j hj hn => ?_⟩
    · rw [hD]
      refine ⟨le_rfl, ?_, fun i => ?_⟩
      · wram_simp
        rw [hm₈ L (by omega), em₇, hmL L (by omega)]
        exact hL.2.1
      · wram_simp
        rw [hc₈ i i.2, em₇]
        exact hG₆.2.2 i
    · wram_simp
      rw [hm₈ b (by omega), em₇]
      exact hmL b (by omega)
    · have hn' := hn
      simp only [roundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨h₁, h₂, -, -, -, h₆, -, -, -, -, -, -, -, -, -, h₁₆, -, h₁₈⟩ := hn'
      wram_simp
      rw [hr₈ j h₁ h₂ h₁₆ h₆]
      subst hz₇
      wram_simp
      exact k₆ j hj hn

set_option maxHeartbeats 8000000 in
/-- **The rounds.** With the discrete labels at `L` (in `lb`), the generators `S` below `L`, `x` in
`px`, the frontier and `saveR` at `L + 1 + M`, `M` in `nn`, `M + 1` in `mp1`, `stp = 0` and `kk = 0`,
the `M` iterations overwrite the labels by `maxBlockLabels S x`; the frontier ends at `L + 1 + M`;
memory below `L` and the registers below `32` outside `roundRegs` and `kk` are unchanged. -/
theorem iter_exec {w : ℕ} (z₀ : Data 96) {M L : ℕ} {S : List (Equiv.Perm (Fin M))} {x : Fin M}
    (hlb : z₀.regs lb = L) (hL : FunAt z₀.mem L (id : Fin M → Fin M) (L + 1 + M))
    (hS : PermListAt w z₀.mem (z₀.regs pS) S L) (hpx : z₀.regs px = x)
    (hF : z₀.regs frontier = L + 1 + M) (hsR : z₀.regs saveR = L + 1 + M) (hnn : z₀.regs nn = M)
    (hmp : z₀.regs mp1 = M + 1) (hone : z₀.regs one = 1) (hzero : z₀.regs zero = 0)
    (hstp : z₀.regs stp = 0) (hkk : z₀.regs kk = 0)
    (hfit : Fits w (L + 1 + M + (M + 1) + (M + 1) + 1 + M + S.length * M)) :
    ∃ z, ExecWithin w iterLoop z₀ z (M * (roundTime M S.length + 4) + 2) ∧
      FunAt z.mem L (KL90.maxBlockLabels S x) (L + 1 + M) ∧ z.regs frontier = L + 1 + M ∧
      (∀ b < L, z.mem b = z₀.mem b) ∧
      ∀ j : Fin 96, j.val < 32 → j ∉ roundRegs → j ≠ kk → z.regs j = z₀.regs j := by
  let P : ℕ → Data 96 → Prop := fun j z =>
    z.regs stp = (stopIter (maxTest S x) (maxStepD S x) id j).1.toNat ∧
      FunAt z.mem L (stopIter (maxTest S x) (maxStepD S x) id j).2 (L + 1 + M) ∧
      z.regs frontier = L + 1 + M ∧ (∀ b < L, z.mem b = z₀.mem b) ∧
      ∀ j : Fin 96, j.val < 32 → j ∉ roundRegs → j ≠ kk → z.regs j = z₀.regs j
  have hstep : ∀ z, P (z.regs kk) z → z.regs kk < M →
      ∃ z', ExecWithin w iterBody z z' (M * (candTime M S.length + 2) + M * 24 + 32) ∧
        P (z.regs kk + 1) z' ∧ z'.regs kk = z.regs kk + 1 := by
    intro z ⟨hzs, hzL, hzF, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs kk = k := ⟨_, rfl⟩
    rw [hk] at hzs hzL hlt ⊢
    have hr : ∀ j : Fin 96, j.val < 32 → j ∉ roundRegs → j ≠ kk → z.regs j = z₀.regs j := hzr
    have r_zero : z.regs zero = 0 := (hr zero (by decide) (by decide) (by decide)).trans hzero
    have r_one : z.regs one = 1 := (hr one (by decide) (by decide) (by decide)).trans hone
    have g : Fits w (k + 1) := hfit.of_le (by omega)
    cases hst : (stopIter (maxTest S x) (maxStepD S x) id k).1 with
    | true =>
      rw [hst] at hzs
      simp only [Bool.toNat_true] at hzs
      have hsucc := stopIter_succ_of_stopped (p := maxTest S x) (g := maxStepD S x) (a₀ := id) hst
      unfold iterBody
      wram_exec [hzs, r_zero, hk, r_one]
      refine ⟨⟨?_, ?_, by wram_simp [hzF], fun b hb => ?_, fun j hj hn hkj => ?_⟩, by wram_simp⟩
      · wram_simp [hzs]; rw [hsucc, hst]; rfl
      · rw [hsucc]; exact hzL
      · wram_simp; exact hzm b hb
      · have hn' := hn
        simp only [roundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
        obtain ⟨-, h₂, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hn'
        wram_simp
        exact hr j hj hn hkj
    | false =>
      rw [hst] at hzs
      simp only [Bool.toNat_false] at hzs
      set lab := (stopIter (maxTest S x) (maxStepD S x) id k).2 with hlab
      unfold iterBody
      wram_exec [hzs, r_zero]
      obtain ⟨z₂, hz₂, hs₂, hL₂, hF₂, hm₂, hr₂⟩ := round_exec z (L := L) (S := S) (lab := lab)
        (x := x) ((hr lb (by decide) (by decide) (by decide)).trans hlb) hzL
        (by
          rw [hr pS (by decide) (by decide) (by decide)]
          exact hS.mono_mem fun b hb => hzm b hb)
        ((hr px (by decide) (by decide) (by decide)).trans hpx) hzF
        ((hr saveR (by decide) (by decide) (by decide)).trans hsR)
        ((hr nn (by decide) (by decide) (by decide)).trans hnn)
        ((hr mp1 (by decide) (by decide) (by decide)).trans hmp) r_one r_zero hzs hfit
      refine WP.of_execWithin hz₂ ?_
      have z₂one : z₂.regs one = 1 := (hr₂ one (by decide) (by decide)).trans r_one
      have z₂kk : z₂.regs kk = k := (hr₂ kk (by decide) (by decide)).trans hk
      wram_exec [z₂one, z₂kk]
      cases hT : maxTest S x lab with
      | true =>
        have hsucc := stopIter_succ_of_test (p := maxTest S x) (g := maxStepD S x) (a₀ := id)
          hst hT
        refine ⟨⟨?_, ?_, by wram_simp [hF₂], fun b hb => ?_, fun j hj hn hkj => ?_⟩,
          by wram_simp⟩
        · wram_simp [hs₂, hT]; rw [hsucc]
        · rw [hsucc]
          have e := maxStepD_of_maxTest hT
          rw [e] at hL₂
          exact hL₂
        · wram_simp; rw [hm₂ b hb, hzm b hb]
        · wram_simp
          rw [hr₂ j hj hn, hr j hj hn hkj]
      | false =>
        have hsucc := stopIter_succ_of_not_test (p := maxTest S x) (g := maxStepD S x)
          (a₀ := id) hst hT
        refine ⟨⟨?_, ?_, by wram_simp [hF₂], fun b hb => ?_, fun j hj hn hkj => ?_⟩,
          by wram_simp⟩
        · wram_simp [hs₂, hT]; rw [hsucc]
        · rw [hsucc]; exact hL₂
        · wram_simp; rw [hm₂ b hb, hzm b hb]
        · wram_simp
          rw [hr₂ j hj hn, hr j hj hn hkj]
  have hP0 : P (z₀.regs kk) z₀ := by
    rw [hkk]
    exact ⟨hstp, hL, hF, fun b _ => rfl, fun j _ _ _ => rfl⟩
  obtain ⟨z, hz, ⟨-, hzL, hzF, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := nn) (body := iterBody) (N := M)
      (T := M * (candTime M S.length + 2) + M * 24 + 32) P
      (fun z hz => (hz.2.2.2.2 nn (by decide) (by decide) (by decide)).trans hnn) hstep
      (by rw [hkk]; exact Nat.zero_le _) hP0
  rw [hkk, Nat.sub_zero] at hz
  have e : M * (M * (candTime M S.length + 2) + M * 24 + 32 + 2) + 2 =
      M * (roundTime M S.length + 4) + 2 := by
    unfold roundTime; ring
  rw [e] at hz
  refine ⟨z, hz, ?_, hzF, hzm, hzr⟩
  rw [KL90.maxBlockLabels, maxLoop_eq_stopIter]
  exact hzL

set_option maxHeartbeats 8000000 in
/-- **A minimal block system on the word RAM.** With the generators `S` (`PermListAt`, degree `M`)
at `pS` below the frontier `f`, the point `x` in `px` and `M` in `nn`, the program writes the
labels `maxBlockLabels S x` (`FunAt`) at `f`, leaves `f` in `res` and ends with the frontier at
`f + 1 + M`, within `time M |S|` instructions, provided `f + alloc M |S|` fits a word. Memory below
`f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 96) {M f : ℕ} {S : List (Equiv.Perm (Fin M))} {p : Fin M}
    (hf : x.regs frontier = f) (hn : x.regs nn = M) (hpx : x.regs px = p)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc M S.length)) :
    ∃ y, ExecWithin w program x y (time M S.length) ∧ y.regs res = f ∧
      FunAt y.mem f (KL90.maxBlockLabels S p) (f + 1 + M) ∧ y.regs frontier = f + 1 + M ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs px = p ∧
      y.regs nn = M := by
  have hA : alloc M S.length = 4 * M + 4 + S.length * M := rfl
  rw [hA] at hfit
  have hpM := p.2
  have g0 : Fits w 1 := hfit.of_le (by omega)
  have g1 : Fits w (M + 1) := hfit.of_le (by omega)
  have g2 : Fits w (f + (M + 1)) := hfit.of_le (by omega)
  have g3 : Fits w 0 := hfit.of_le (by omega)
  unfold program
  wram_exec [hn, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem f M := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 96, j ≠ zero → j ≠ one → j ≠ mp1 → j ≠ lb → j ≠ ii →
      x₁.regs j = x.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅; subst hx₁; wram_simp
  obtain ⟨x₂, hx₂, hid₂, hm₂, hr₂⟩ := id_exec x₁ (L := f) (M := M)
    (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp [hn]) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (hfit.of_le (by omega))
  refine WP.of_execWithin hx₂ ?_
  have x₂lb : x₂.regs lb = f := by
    rw [hr₂ lb (by decide) (by decide)]; subst hx₁; wram_simp [hf]
  have x₂mp : x₂.regs mp1 = M + 1 := by
    rw [hr₂ mp1 (by decide) (by decide)]; subst hx₁; wram_simp [hn]
  have x₂zero : x₂.regs zero = 0 := by
    rw [hr₂ zero (by decide) (by decide)]; subst hx₁; wram_simp
  wram_exec [x₂lb, x₂mp, x₂zero]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have k₃ : ∀ j : Fin 96, j ≠ frontier → j ≠ saveR → j ≠ stp → j ≠ kk → j ≠ ad → j ≠ ii →
      x₃.regs j = x₁.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅ h₆; subst hx₃; wram_simp; exact hr₂ j h₅ h₆
  have hfM : x₃.mem f = M := by
    rw [em₃, hm₂ f (by omega), em₁, Function.update_self]
  obtain ⟨x₄, hx₄, hL₄, hF₄, hm₄, hr₄⟩ := iter_exec x₃ (L := f) (S := S) (x := p)
    (by rw [k₃ lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hx₁; wram_simp [hf])
    ⟨le_rfl, hfM, fun i => by rw [em₃]; exact hid₂ i i.2⟩
    (by
      rw [k₃ pS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ pS (by decide) (by decide) (by decide) (by decide) (by decide), em₃]
      exact hS.mono_mem fun b hb => by
        rw [hm₂ b (by omega), em₁, Function.update_of_ne (by omega)])
    (by rw [k₃ px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ px (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpx)
    (by subst hx₃; wram_simp [x₂lb, x₂mp]; omega)
    (by subst hx₃; wram_simp [x₂lb, x₂mp]; omega)
    (by rw [k₃ nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ nn (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn)
    (by rw [k₃ mp1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hx₁; wram_simp [hn])
    (by rw [k₃ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hx₁; wram_simp)
    (by rw [k₃ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        subst hx₁; wram_simp)
    (by subst hx₃; wram_simp [x₂zero]) (by subst hx₃; wram_simp [x₂zero])
    (hfit.of_le (by omega))
  refine WP.of_execWithin hx₄ ?_
  have x₄lb : x₄.regs lb = f := by
    rw [hr₄ lb (by decide) (by decide) (by decide),
      k₃ lb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp [hf]
  have keep : ∀ j : Fin 96, j.val < 32 → j ∉ roundRegs → j ≠ kk → j ≠ saveR → j ≠ zero →
      j ≠ one → j ≠ mp1 → j ≠ lb → x₄.regs j = x.regs j := by
    intro j hj hn' h₁ h₂ h₃ h₄ h₅ h₆
    have hn'' := hn'
    simp only [roundRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn''
    obtain ⟨h₇, -, -, -, -, h₈, -, -, -, -, -, -, -, -, -, -, h₉, h₁₀⟩ := hn''
    rw [hr₄ j hj hn' h₁, k₃ j h₁₀ h₂ h₉ h₁ h₇ h₈, k₁ j h₃ h₄ h₅ h₆ h₈]
  wram_exec [x₄lb]
  refine ⟨by unfold time; omega, by wram_simp [x₄lb], by wram_simp; exact hL₄,
    by wram_simp [hF₄], fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hm₄ a ha, em₃, hm₂ a (by omega), em₁, Function.update_of_ne (by omega)]
  · wram_simp
    exact keep pS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · wram_simp
    exact (keep px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hpx
  · wram_simp
    exact (keep nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hn

/-- `MaxBlockW.exec` on injectively renamed registers; the registers outside the image keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 96 → Fin r) (hg : g.Injective) (x : Data r) {M f : ℕ}
    {S : List (Equiv.Perm (Fin M))} {p : Fin M} (hf : x.regs (g frontier) = f)
    (hn : x.regs (g nn) = M) (hpx : x.regs (g px) = p)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hfit : Fits w (f + alloc M S.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M S.length) ∧ y.regs (g res) = f ∧
      FunAt y.mem f (KL90.maxBlockLabels S p) (f + 1 + M) ∧ y.regs (g frontier) = f + 1 + M ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧ y.regs (g px) = p ∧
      y.regs (g nn) = M ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hpx hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `candTime` is monotone in the number of points and of generators. -/
theorem candTime_mono {M M' l l' : ℕ} (hM : M ≤ M') (hl : l ≤ l') :
    candTime M l ≤ candTime M' l' := by
  unfold candTime BlockLabelsW.time PairLabelsW.time BlockLoopW.time BlockLoopW.iterTime
    FindViolationW.time MergeLW.time PermOne.time
  gcongr

/-- `roundTime` is monotone in the number of points and of generators. -/
theorem roundTime_mono {M M' l l' : ℕ} (hM : M ≤ M') (hl : l ≤ l') :
    roundTime M l ≤ roundTime M' l' := by
  have h := candTime_mono hM hl
  unfold roundTime
  gcongr

/-- `time` is monotone in the number of points and of generators. -/
theorem time_mono {M M' l l' : ℕ} (hM : M ≤ M') (hl : l ≤ l') : time M l ≤ time M' l' := by
  have h := roundTime_mono hM hl
  unfold time
  gcongr

/-- `alloc` is monotone in the number of points and of generators. -/
theorem alloc_mono {M M' l l' : ℕ} (hM : M ≤ M') (hl : l ≤ l') : alloc M l ≤ alloc M' l' := by
  unfold alloc
  gcongr

/-- The cells are within the instruction bound. -/
theorem alloc_le_time (M l : ℕ) : alloc M l ≤ time M l := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; unfold alloc time; omega
  · have a1 : l ≤ FindViolationW.time M l := by unfold FindViolationW.time; nlinarith
    have a2 : FindViolationW.time M l ≤ BlockLoopW.iterTime M l := by
      unfold BlockLoopW.iterTime; omega
    have a3 : BlockLoopW.iterTime M l ≤ BlockLoopW.time M l := by
      unfold BlockLoopW.time; nlinarith
    have a4 : BlockLoopW.time M l ≤ BlockLabelsW.time M l (M + 1) := by
      unfold BlockLabelsW.time; omega
    have a5 : BlockLabelsW.time M l (M + 1) ≤ candTime M l := by unfold candTime; omega
    have a6 : candTime M l ≤ roundTime M l := by unfold roundTime; nlinarith
    have hl : l ≤ roundTime M l := by omega
    unfold alloc time
    nlinarith

/-- The program does not depend on instance data. -/
theorem program_eq : program = ram[
    zero ← #0; one ← #1; mp1 ← nn + one;
    lb ← frontier; *lb ← nn; ii ← zero; ⟪idLoop⟫;
    frontier ← lb + mp1; saveR ← frontier;
    stp ← zero; kk ← zero; ⟪iterLoop⟫;
    res ← lb ] := rfl

end MaxBlockW

end ShortestVectorLIP.WordRAM.KL90W
