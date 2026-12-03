import ShortestVectorLIP.WordRAM.KL90.MaxBlockW

/-!
# [KL90] toolkit on the word RAM (stage W1): minimal block systems, part 2

The candidate loop of a round of `maxBlockLabels S x` (`Algorithm/KL90/Partition.lean`): for every
`y` (until one succeeds) outside the class of `x`, the enlargement `growCand S x lab y` by
`BlockLabelsW` (`WordRAM/KL90/PartitionW.lean`) and its properness by `propLoop`
(`WordRAM/KL90/MaxBlockW.lean`). No result of the paper is proved here.

## Main results

* `candFind S x lab j` (the first successful candidate among the first `j` points), `candFind_succ`.
* `candLoop`, `candTime M l = BlockLabelsW.time M l (M + 1) + 9 M + 27`, **`cand_exec`**: the loop
  sets `fnd` to whether `(List.finRange M).find? (candP S x lab)` succeeds and, if it finds `y₀`,
  leaves `growCand S x lab y₀` (`FunAt`) at the candidate frontier `Y` (in `nl`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm

section CandF

variable {M : ℕ}

/-- The first successful candidate among the first `j` points. -/
def candFind (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) (j : ℕ) :
    Option (Fin M) :=
  ((List.finRange M).take j).find? (candP S x lab)

/-- No candidate yet. -/
theorem candFind_zero (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) :
    candFind S x lab 0 = none := by
  simp [candFind]

/-- One more candidate. -/
theorem candFind_succ (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) {j : ℕ}
    (hj : j < M) :
    candFind S x lab (j + 1) =
      (candFind S x lab j).or (if candP S x lab ⟨j, hj⟩ then some ⟨j, hj⟩ else none) :=
  find?_take_succ_fin _ hj

/-- All candidates. -/
theorem candFind_self (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) :
    candFind S x lab M = (List.finRange M).find? (candP S x lab) := by
  unfold candFind
  rw [List.take_of_length_le (by simp)]

/-- `getD` of a replicated list. -/
theorem maxBlock_getD_replicate {n a d i : ℕ} (h : i < n) : (List.replicate n a).getD i d = a := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]

end CandF

namespace MaxBlockW

/-- `BlockLabelsW.time` is monotone in the number of pairs. -/
theorem blockLabelsTime_mono_pairs {M l q q' : ℕ} (h : q ≤ q') :
    BlockLabelsW.time M l q ≤ BlockLabelsW.time M l q' := by
  unfold BlockLabelsW.time PairLabelsW.time
  gcongr

/-- A register below `32` is not a register from `32` on. -/
theorem ne_of_val_lt32 {j i : Fin 96} (hj : j.val < 32) (hi : 32 ≤ i.val) : j ≠ i := by
  intro e; subst e; omega

/-- One candidate: unless a candidate succeeded, if `yy` is outside the class of `x`, the
enlargement (`BlockLabelsW` with the pairs `(x, b)` for `b` in the class and `(x, yy)`), then its
properness; a proper enlargement is kept (`fnd ← 1`), otherwise its cells are released. -/
def candBody : Code .standard 96 := ram[
  if fnd = zero then [
    ad ← lb + one; ad ← ad + yy; ty ← *ad;
    if ty = ux then [ t ← t ] else [
      ad ← pB + cnt; *ad ← yy;
      c0 ← pS; c1 ← pA; c2 ← pB; c3 ← np; c4 ← nn; c5 ← frontier;
      ⟪BlockLabelsW.program.rename bank⟫;
      nl ← c6; frontier ← c5;
      ad ← nl + one; ad ← ad + px; u ← *ad;
      prop ← zero; ii ← zero; ⟪propLoop⟫;
      if prop = zero then [ frontier ← saveY ] else [ fnd ← one ] ] ]
  else [ t ← t ];
  yy ← yy + one ]

/-- All candidates. -/
def candLoop : Code .standard 96 := .loop (.lt yy nn) candBody

/-- The instruction bound of one candidate, for `M` points and `l` generators. -/
def candTime (M l : ℕ) : ℕ := BlockLabelsW.time M l (M + 1) + M * 9 + 27

/-- The registers below `32` changed by the candidates. -/
abbrev candRegs : List (Fin 96) := [ad, ty, t, u, prop, ii, nl, frontier, fnd, yy]

set_option maxHeartbeats 8000000 in
/-- **The candidates.** With labels `lab` (`FunAt`) at `L` (in `lb`), the generators `S` below `L`,
`x` in `px`, the array of copies of `x` at `R = L + 1 + M` (in `pA`), the class of `x` at
`B = R + M + 1` (in `pB`, its size `c` in `cnt` and `c + 1` in `np`), the candidate frontier
`Y = B + M + 1` in `saveY` and `frontier`, the label of `x` in `ux`, `fnd = 0` and `yy = 0`, the
loop sets `fnd` to whether a candidate succeeds and, for the first successful candidate `y₀`,
leaves `growCand S x lab y₀` at `Y` (in `nl`). The memory below `Y` other than the cell `B + c`
and the registers below `32` outside `candRegs` are unchanged. -/
theorem cand_exec {w : ℕ} (z₀ : Data 96) {M L R B Y : ℕ} {S : List (Equiv.Perm (Fin M))}
    {lab : Fin M → Fin M} {x : Fin M} (hR : R = L + 1 + M) (hBd : B = R + (M + 1))
    (hYd : Y = B + (M + 1))
    (hlb : z₀.regs lb = L) (hL : FunAt z₀.mem L lab R)
    (hS : PermListAt w z₀.mem (z₀.regs pS) S L) (hpx : z₀.regs px = x)
    (hpA : z₀.regs pA = R) (hA : ∀ a < M + 1, z₀.mem (R + a) = x) (hpB : z₀.regs pB = B)
    (hB : ∀ i < (clsTake lab x M).length,
      z₀.mem (B + i) = ((clsTake lab x M).map Fin.val).getD i 0)
    (hcnt : z₀.regs cnt = (clsTake lab x M).length)
    (hnp : z₀.regs np = (clsTake lab x M).length + 1)
    (hsY : z₀.regs saveY = Y) (hF : z₀.regs frontier = Y) (hux : z₀.regs ux = lab x)
    (hnn : z₀.regs nn = M) (hone : z₀.regs one = 1) (hzero : z₀.regs zero = 0)
    (hfnd : z₀.regs fnd = 0) (hyy : z₀.regs yy = 0)
    (hfit : Fits w (Y + 1 + M + S.length * M)) :
    ∃ z, ExecWithin w candLoop z₀ z (M * (candTime M S.length + 2) + 2) ∧
      z.regs fnd = ((List.finRange M).find? (candP S x lab)).isSome.toNat ∧
      (∀ y₀, (List.finRange M).find? (candP S x lab) = some y₀ →
        z.regs nl = Y ∧ FunAt z.mem Y (KL90.growCand S x lab y₀) (Y + 1 + M)) ∧
      (∀ b < Y, b ≠ B + (clsTake lab x M).length → z.mem b = z₀.mem b) ∧
      ∀ j : Fin 96, j.val < 32 → j ∉ candRegs → z.regs j = z₀.regs j := by
  set c := (clsTake lab x M).length with hc
  have hcM : c ≤ M := by have := length_clsTake_le lab x M; omega
  have hLR := hL.1
  let Q : ℕ → Data 96 → Prop := fun j z =>
    z.regs fnd = (candFind S x lab j).isSome.toNat ∧
      (∀ y₀, candFind S x lab j = some y₀ → z.regs nl = Y ∧
        FunAt z.mem Y (KL90.growCand S x lab y₀) (Y + 1 + M) ∧ z.regs frontier = Y + 1 + M) ∧
      (candFind S x lab j = none → z.regs frontier = Y) ∧
      (∀ b < Y, b ≠ B + c → z.mem b = z₀.mem b) ∧
      ∀ j : Fin 96, j.val < 32 → j ∉ candRegs → z.regs j = z₀.regs j
  have hstep : ∀ z, Q (z.regs yy) z → z.regs yy < M →
      ∃ z', ExecWithin w candBody z z' (BlockLabelsW.time M S.length (M + 1) + M * 9 + 27) ∧
        Q (z.regs yy + 1) z' ∧
        z'.regs yy = z.regs yy + 1 := by
    intro z ⟨hzf, hzs, hzn, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs yy = k := ⟨_, rfl⟩
    rw [hk] at hzf hzs hzn hlt ⊢
    have hr : ∀ j : Fin 96, j.val < 32 → j ∉ candRegs → z.regs j = z₀.regs j := hzr
    have r_lb : z.regs lb = L := (hr lb (by decide) (by decide)).trans hlb
    have r_pS : z.regs pS = z₀.regs pS := hr pS (by decide) (by decide)
    have r_px : z.regs px = x := (hr px (by decide) (by decide)).trans hpx
    have r_pA : z.regs pA = R := (hr pA (by decide) (by decide)).trans hpA
    have r_pB : z.regs pB = B := (hr pB (by decide) (by decide)).trans hpB
    have r_cnt : z.regs cnt = c := (hr cnt (by decide) (by decide)).trans hcnt
    have r_np : z.regs np = c + 1 := (hr np (by decide) (by decide)).trans hnp
    have r_sY : z.regs saveY = Y := (hr saveY (by decide) (by decide)).trans hsY
    have r_ux : z.regs ux = lab x := (hr ux (by decide) (by decide)).trans hux
    have r_nn : z.regs nn = M := (hr nn (by decide) (by decide)).trans hnn
    have r_one : z.regs one = 1 := (hr one (by decide) (by decide)).trans hone
    have r_zero : z.regs zero = 0 := (hr zero (by decide) (by decide)).trans hzero
    have hsucc := candFind_succ S x lab hlt
    have g4 : Fits w (k + 1) := hfit.of_le (by omega)
    cases ho : candFind S x lab k with
    | some y₀ =>
      rw [ho] at hzf hsucc
      simp only [Option.isSome_some, Bool.toNat_true, Option.some_or] at hzf hsucc
      obtain ⟨hnl₀, hL₀, hfr₀⟩ := hzs y₀ ho
      unfold candBody
      wram_exec [hzf, r_zero, hk, r_one]
      refine ⟨⟨?_, fun y₁ hy₁ => ?_, fun hn => ?_, fun b hb hb' => ?_, fun j hj hn => ?_⟩,
        by wram_simp⟩
      · wram_simp [hzf, hsucc]; rfl
      · rw [hsucc] at hy₁
        cases hy₁
        refine ⟨by wram_simp [hnl₀], ?_, by wram_simp [hfr₀]⟩
        wram_simp
        exact hL₀
      · rw [hsucc] at hn; exact absurd hn (by simp)
      · wram_simp; exact hzm b hb hb'
      · have hn' := hn
        simp only [candRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
        obtain ⟨-, -, h₃, -, -, -, -, -, -, h₁₀⟩ := hn'
        wram_simp
        exact hr j hj hn
    | none =>
      rw [ho] at hzf hsucc
      simp only [Option.isSome_none, Bool.toNat_false, Option.none_or] at hzf hsucc
      have hfr₀ : z.regs frontier = Y := hzn ho
      have hreadL : z.mem (L + 1 + k) = lab ⟨k, hlt⟩ := by
        rw [hzm _ (by omega) (by omega)]; exact hL.2.2 ⟨k, hlt⟩
      have g0 : Fits w (L + 1) := hfit.of_le (by omega)
      have g1 : Fits w (L + 1 + k) := hfit.of_le (by omega)
      by_cases hlx : lab ⟨k, hlt⟩ = lab x
      · have hval : ((lab ⟨k, hlt⟩ : Fin M) : ℕ) = (lab x : ℕ) := by rw [hlx]
        have hp : candP S x lab ⟨k, hlt⟩ = false := by simp [candP, hlx]
        rw [hp] at hsucc
        simp only [Bool.false_eq_true, ite_false] at hsucc
        unfold candBody
        wram_exec [hzf, r_zero, r_lb, r_one, hk, hreadL, hval, r_ux]
        refine ⟨⟨?_, fun y₁ hy₁ => ?_, fun _ => ?_, fun b hb hb' => ?_, fun j hj hn => ?_⟩,
          by wram_simp⟩
        · wram_simp [hzf, hsucc]; rfl
        · rw [hsucc] at hy₁; exact absurd hy₁ (by simp)
        · wram_simp [hfr₀]
        · wram_simp; exact hzm b hb hb'
        · have hn' := hn
          simp only [candRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
          obtain ⟨h₁, h₂, h₃, -, -, -, -, -, -, h₁₀⟩ := hn'
          wram_simp
          exact hr j hj hn
      · have hval : ¬((lab ⟨k, hlt⟩ : Fin M) : ℕ) = (lab x : ℕ) := fun e => hlx (Fin.ext e)
        have g2 : Fits w (B + c) := hfit.of_le (by omega)
        unfold candBody
        wram_exec [hzf, r_zero, r_lb, r_one, hk, hreadL, hval, r_ux, r_pB, r_cnt]
        refine WP.name fun z₁ hz₁ => ?_
        have em₁ : z₁.mem = Function.update z.mem (B + c) k := by subst hz₁; rfl
        have k₁ : ∀ j : Fin 96, j.val < 32 → j ≠ ad → j ≠ ty → z₁.regs j = z.regs j := by
          intro j hj h₁ h₂
          have n0 : j ≠ c0 := ne_of_val_lt32 hj (by decide)
          have n1 : j ≠ c1 := ne_of_val_lt32 hj (by decide)
          have n2 : j ≠ c2 := ne_of_val_lt32 hj (by decide)
          have n3 : j ≠ c3 := ne_of_val_lt32 hj (by decide)
          have n4 : j ≠ c4 := ne_of_val_lt32 hj (by decide)
          have n5 : j ≠ c5 := ne_of_val_lt32 hj (by decide)
          subst hz₁
          wram_simp
        have hm₁ : ∀ b, b ≠ B + c → z₁.mem b = z.mem b := fun b hb => by
          rw [em₁, Function.update_of_ne hb]
        set ps := growPairs lab x ⟨k, hlt⟩ with hps
        have hpsl : ps.length = c + 1 := by
          have := congrArg List.length (growPairs_snd lab x ⟨k, hlt⟩)
          simpa [hps] using this
        obtain ⟨z₂, hz₂, hres₂, hL₂, hfr₂, hfr₂', hmem₂, -, -, -, -, -, hframe₂⟩ :=
          BlockLabelsW.exec_rename bank bank_injective z₁ (M := M) (f := Y) (S := S) (ps := ps)
            (by show z₁.regs c5 = Y; subst hz₁; wram_simp [hfr₀])
            (by show z₁.regs c4 = M; subst hz₁; wram_simp [r_nn])
            (by
              show PermListAt w z₁.mem (z₁.regs c0) S Y
              have e : z₁.regs c0 = z₀.regs pS := by subst hz₁; wram_simp [r_pS]
              rw [e]
              exact (hS.mono_mem fun a ha => by
                rw [hm₁ a (by omega), hzm a (by omega) (by omega)]).mono (by omega))
            (by
              show WordsAt z₁.mem (z₁.regs c1) _ Y
              have e : z₁.regs c1 = R := by subst hz₁; wram_simp [r_pA]
              rw [e, hps, growPairs_fst]
              refine ⟨by simp; omega, fun a ha => ?_⟩
              simp only [List.length_replicate] at ha
              rw [maxBlock_getD_replicate ha, hm₁ _ (by omega), hzm _ (by omega) (by omega)]
              exact hA a (by omega))
            (by
              show WordsAt z₁.mem (z₁.regs c2) _ Y
              have e : z₁.regs c2 = B := by subst hz₁; wram_simp [r_pB]
              rw [e, hps, growPairs_snd]
              refine ⟨by simp; omega, fun a ha => ?_⟩
              simp only [List.length_append, List.length_map, List.length_singleton] at ha
              rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | rfl
              · rw [hm₁ _ (by omega), hzm _ (by omega) (by omega), hB a ha',
                  List.getD_append _ _ _ _ (by simpa using ha')]
              · rw [em₁, Function.update_self, List.getD_append_right _ _ _ _ (by simp)]
                simp)
            (by show z₁.regs c3 = ps.length; subst hz₁; wram_simp [r_np, hpsl])
            (hfit.of_le (by omega))
        have hz₂' : ExecWithin w (BlockLabelsW.program.rename bank) z₁ z₂
            (BlockLabelsW.time M S.length (M + 1)) :=
          hz₂.mono (blockLabelsTime_mono_pairs (by omega))
        refine WP.of_execWithin hz₂' ?_
        have k₂ : ∀ j : Fin 96, j.val < 32 → z₂.regs j = z₁.regs j :=
          fun j hj => hframe₂ j fun l => bank_ne l j hj
        have e₂res : z₂.regs c6 = Y := hres₂
        have e₂fr : z₂.regs c5 = Y + 1 + M := by
          have h₁ : z₂.regs c5 ≤ Y + 1 + M := hfr₂
          have h₂ : Y + 1 + M ≤ z₂.regs c5 := hfr₂'
          omega
        have hL₂' : FunAt z₂.mem Y (KL90.growCand S x lab ⟨k, hlt⟩) (Y + 1 + M) := hL₂
        have hreadX : z₂.mem (Y + 1 + x) = KL90.growCand S x lab ⟨k, hlt⟩ x := hL₂'.2.2 x
        have g5 : Fits w (Y + 1) := hfit.of_le (by omega)
        have g6 : Fits w (Y + 1 + x) := hfit.of_le (by omega)
        have z₂one : z₂.regs one = 1 := by
          rw [k₂ one (by decide), k₁ one (by decide) (by decide) (by decide), r_one]
        have z₂zero : z₂.regs zero = 0 := by
          rw [k₂ zero (by decide), k₁ zero (by decide) (by decide) (by decide), r_zero]
        have z₂px : z₂.regs px = x := by
          rw [k₂ px (by decide), k₁ px (by decide) (by decide) (by decide), r_px]
        wram_exec [e₂res, e₂fr, z₂one, z₂px, hreadX, z₂zero]
        refine WP.name fun z₃ hz₃ => ?_
        have em₃ : z₃.mem = z₂.mem := by subst hz₃; rfl
        obtain ⟨z₄, hz₄, hp₄, hm₄, hr₄⟩ := prop_exec z₃ (NL := Y) (M := M) (F := Y + 1 + M)
          (lab' := KL90.growCand S x lab ⟨k, hlt⟩) (x := x)
          (by subst hz₃; wram_simp [e₂res]) (by rw [em₃]; exact hL₂')
          (by subst hz₃; wram_simp)
          (by subst hz₃; wram_simp; rw [k₂ nn (by decide), k₁ nn (by decide) (by decide)
            (by decide), r_nn])
          (by subst hz₃; wram_simp [z₂one]) (by subst hz₃; wram_simp)
          (by subst hz₃; wram_simp) (hfit.of_le (by omega))
        refine WP.of_execWithin hz₄ ?_
        have k₄ : ∀ j : Fin 96, j.val < 32 → j ∉ candRegs → z₄.regs j = z₀.regs j := by
          intro j hj hn
          have hn' := hn
          simp only [candRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, -⟩ := hn'
          rw [hr₄ j h₁ h₃ h₅ h₆]
          subst hz₃
          wram_simp
          rw [k₂ j hj, k₁ j hj h₁ h₂]
          exact hr j hj hn
        have z₄zero : z₄.regs zero = 0 := k₄ zero (by decide) (by decide) |>.trans hzero
        have z₄one : z₄.regs one = 1 := k₄ one (by decide) (by decide) |>.trans hone
        have z₄sY : z₄.regs saveY = Y := k₄ saveY (by decide) (by decide) |>.trans hsY
        have z₄yy : z₄.regs yy = k := by
          rw [hr₄ yy (by decide) (by decide) (by decide) (by decide)]
          subst hz₃; wram_simp
          rw [k₂ yy (by decide), k₁ yy (by decide) (by decide) (by decide), hk]
        have z₄nl : z₄.regs nl = Y := by
          rw [hr₄ nl (by decide) (by decide) (by decide) (by decide)]
          subst hz₃; wram_simp [e₂res]
        have z₄fr : z₄.regs frontier = Y + 1 + M := by
          rw [hr₄ frontier (by decide) (by decide) (by decide) (by decide)]
          subst hz₃; wram_simp [e₂fr]
        have hm₄' : ∀ b < Y, b ≠ B + c → z₄.mem b = z₀.mem b := fun b hb hb' => by
          rw [hm₄, em₃, hmem₂ b hb, hm₁ b hb', hzm b hb hb']
        have hp : candP S x lab ⟨k, hlt⟩ = KL90.properB (KL90.growCand S x lab ⟨k, hlt⟩) x := by
          simp [candP, hlx]
        rw [hp] at hsucc
        cases hpb : KL90.properB (KL90.growCand S x lab ⟨k, hlt⟩) x with
        | false =>
          rw [hpb] at hp₄ hsucc
          simp only [Bool.toNat_false] at hp₄
          simp only [Bool.false_eq_true, ite_false] at hsucc
          wram_exec [hp₄, z₄zero, z₄sY, z₄yy, z₄one]
          refine ⟨⟨?_, fun y₁ hy₁ => ?_, fun _ => ?_, fun b hb hb' => ?_, fun j hj hn => ?_⟩,
            by wram_simp⟩
          · wram_simp [hsucc]
            rw [hr₄ fnd (by decide) (by decide) (by decide) (by decide)]
            subst hz₃; wram_simp
            rw [k₂ fnd (by decide), k₁ fnd (by decide) (by decide) (by decide), hzf]
            rfl
          · rw [hsucc] at hy₁; exact absurd hy₁ (by simp)
          · wram_simp
          · wram_simp; exact hm₄' b hb hb'
          · have hn' := hn
            simp only [candRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
            obtain ⟨-, -, -, -, -, -, -, h₈, -, h₁₀⟩ := hn'
            wram_simp
            exact k₄ j hj hn
        | true =>
          rw [hpb] at hp₄ hsucc
          simp only [Bool.toNat_true] at hp₄
          simp only [ite_true] at hsucc
          wram_exec [hp₄, z₄zero, z₄yy, z₄one]
          refine ⟨⟨?_, fun y₁ hy₁ => ?_, fun hn => ?_, fun b hb hb' => ?_, fun j hj hn => ?_⟩,
            by wram_simp⟩
          · wram_simp [hsucc]; rfl
          · rw [hsucc] at hy₁
            cases hy₁
            refine ⟨by wram_simp [z₄nl], ?_, by wram_simp [z₄fr]⟩
            wram_simp
            rw [hm₄, em₃]
            exact hL₂'
          · rw [hsucc] at hn; exact absurd hn (by simp)
          · wram_simp; exact hm₄' b hb hb'
          · have hn' := hn
            simp only [candRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
            obtain ⟨-, -, -, -, -, -, -, -, h₉, h₁₀⟩ := hn'
            wram_simp
            exact k₄ j hj hn
  have hQ0 : Q (z₀.regs yy) z₀ := by
    rw [hyy]
    refine ⟨by rw [hfnd, candFind_zero]; rfl, fun y₁ hy₁ => ?_, fun _ => hF,
      fun b _ _ => rfl, fun j _ _ => rfl⟩
    rw [candFind_zero] at hy₁
    exact absurd hy₁ (by simp)
  obtain ⟨z, hz, ⟨hzf, hzs, -, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := yy) (limit := nn) (body := candBody) (N := M)
      (T := BlockLabelsW.time M S.length (M + 1) + M * 9 + 27) Q
      (fun z hz => (hz.2.2.2.2 nn (by decide) (by decide)).trans hnn) hstep
      (by rw [hyy]; exact Nat.zero_le _) hQ0
  rw [hyy, Nat.sub_zero] at hz
  rw [candFind_self] at hzf hzs
  exact ⟨z, hz, hzf, fun y₀ hy₀ => ⟨(hzs y₀ hy₀).1, (hzs y₀ hy₀).2.1⟩, hzm, hzr⟩

end MaxBlockW

end ShortestVectorLIP.WordRAM.KL90W
