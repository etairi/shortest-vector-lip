import ShortestVectorLIP.WordRAM.KL90.PartitionW

/-!
# [KL90] toolkit on the word RAM (stage W1): minimal block systems, part 1

Word-RAM (Level W) refinement of `maxBlockLabels S x` of `Algorithm/KL90/Partition.lean` (Luk87,
Lemma 1.1(2): a minimal block system by maximal blocks, Atkinson's method). This file has the
Level-F decomposition and the simple loops of the program `MaxBlockW`
(`WordRAM/KL90/MaxBlockW2.lean`). No result of the paper is proved here.

## Level F

* `maxTest`, `maxStepD`, **`maxLoop_eq_stopIter`**: `maxLoop S x K lab` is read off `K` iterations
  with a stop flag (`stopIter` of `LastDerivedW.lean`).
* `candP` (the test of a candidate `y`), `maxStep_eq`; `clsTake lab x j` (the class of `x` among
  the first `j` points), `clsTake_succ`; `growPairs` (the pairs of `growCand`), `growCand_eq`,
  `growPairs_fst`, `growPairs_snd`; `candP_find?_take_succ`, `any_take_succ_fin`.

## Loops (registers `Fin 96`: own registers below `32`, `BlockLabelsW` in a bank at `32`)

* `idLoop` (the discrete labels), `fillLoop` (an array of copies of `x`), `clsLoop` (the class
  of `x` as a word array), `propLoop` (`properB`), `copyLoop` (labels copied in place), each with
  its `_exec` lemma.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm

/-! ### Level F -/

section MaxBlockF

variable {M : ℕ}

/-- The stop test of `maxLoop`: no round succeeds. -/
def maxTest (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) : Bool :=
  (KL90.maxStep S x lab).isNone

/-- One round of `maxLoop`. -/
def maxStepD (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) : Fin M → Fin M :=
  (KL90.maxStep S x lab).getD lab

/-- **`maxLoop` is read off the iterations with a stop flag.** -/
theorem maxLoop_eq_stopIter (S : List (Equiv.Perm (Fin M))) (x : Fin M) (K : ℕ)
    (lab : Fin M → Fin M) :
    KL90.maxLoop S x K lab = (stopIter (maxTest S x) (maxStepD S x) lab K).2 :=
  loop_eq_stopIter (maxTest S x) (maxStepD S x) (KL90.maxLoop S x) (fun _ => rfl)
    (fun k lab => by
      cases h : KL90.maxStep S x lab with
      | none => rw [KL90.maxLoop_succ_none S h, maxTest, h]; rfl
      | some q => rw [KL90.maxLoop_succ_some S h, maxTest, maxStepD, h]; rfl)
    lab K

/-- The test of a candidate `y`: outside the class of `x`, with a proper enlargement. -/
def candP (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) (y : Fin M) : Bool :=
  decide (lab y ≠ lab x) && KL90.properB (KL90.growCand S x lab y) x

/-- `maxStep` through the candidate test. -/
theorem maxStep_eq (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) :
    KL90.maxStep S x lab =
      ((List.finRange M).find? (candP S x lab)).map (KL90.growCand S x lab) := rfl

/-- The class of `x` among the first `j` points. -/
def clsTake (lab : Fin M → Fin M) (x : Fin M) (j : ℕ) : List (Fin M) :=
  ((List.finRange M).take j).filter fun b => lab b = lab x

/-- One more point. -/
theorem clsTake_succ (lab : Fin M → Fin M) (x : Fin M) {j : ℕ} (hj : j < M) :
    clsTake lab x (j + 1) =
      clsTake lab x j ++ (if lab ⟨j, hj⟩ = lab x then [⟨j, hj⟩] else []) := by
  unfold clsTake
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.filter_append]
  congr 1
  have e : (List.finRange M)[j]'(by simpa using hj) = ⟨j, hj⟩ := by ext; simp
  rw [e]
  by_cases h : lab ⟨j, hj⟩ = lab x <;> simp [h]

/-- No point, empty class. -/
theorem clsTake_zero (lab : Fin M → Fin M) (x : Fin M) : clsTake lab x 0 = [] := by
  simp [clsTake]

/-- At most `j` points. -/
theorem length_clsTake_le (lab : Fin M → Fin M) (x : Fin M) (j : ℕ) :
    (clsTake lab x j).length ≤ j :=
  (List.length_filter_le _ _).trans (by simp)

/-- All points. -/
theorem clsTake_self (lab : Fin M → Fin M) (x : Fin M) :
    clsTake lab x M = (List.finRange M).filter fun b => lab b = lab x := by
  unfold clsTake
  rw [List.take_of_length_le (by simp)]

/-- The pairs of the candidate enlargement. -/
def growPairs (lab : Fin M → Fin M) (x y : Fin M) : List (Fin M × Fin M) :=
  (((List.finRange M).filter fun b => lab b = lab x).map fun b => (x, b)) ++ [(x, y)]

/-- `growCand` through its pairs. -/
theorem growCand_eq (S : List (Equiv.Perm (Fin M))) (x : Fin M) (lab : Fin M → Fin M) (y : Fin M) :
    KL90.growCand S x lab y = KL90.blockLabels S (growPairs lab x y) := rfl

/-- The first points of the pairs: copies of `x`. -/
theorem growPairs_fst (lab : Fin M → Fin M) (x y : Fin M) :
    (growPairs lab x y).map (fun p => (p.1 : ℕ)) =
      List.replicate ((clsTake lab x M).length + 1) (x : ℕ) := by
  rw [clsTake_self]
  simp [growPairs, Function.comp_def, List.map_const', List.replicate_succ']

/-- The second points of the pairs: the class of `x`, then `y`. -/
theorem growPairs_snd (lab : Fin M → Fin M) (x y : Fin M) :
    (growPairs lab x y).map (fun p => (p.2 : ℕ)) = (clsTake lab x M).map Fin.val ++ [(y : ℕ)] := by
  rw [clsTake_self]
  simp [growPairs, Function.comp_def]

/-- One more candidate in a `find?`. -/
theorem find?_take_succ_fin (p : Fin M → Bool) {j : ℕ} (hj : j < M) :
    ((List.finRange M).take (j + 1)).find? p =
      (((List.finRange M).take j).find? p).or (if p ⟨j, hj⟩ then some ⟨j, hj⟩ else none) := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.find?_append]
  have e : (List.finRange M)[j]'(by simpa using hj) = ⟨j, hj⟩ := by ext; simp
  rw [e]
  by_cases h : p ⟨j, hj⟩ <;> simp [h]

/-- One more point in an `any`. -/
theorem any_take_succ_fin (p : Fin M → Bool) {j : ℕ} (hj : j < M) :
    ((List.finRange M).take (j + 1)).any p = (((List.finRange M).take j).any p || p ⟨j, hj⟩) := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.any_append]
  have e : (List.finRange M)[j]'(by simpa using hj) = ⟨j, hj⟩ := by ext; simp
  rw [e]
  simp

end MaxBlockF

/-! ### Registers and loops -/

namespace MaxBlockW

/-- Input: the generators `S` (`PermListAt`, degree `M`; preserved). -/
abbrev pS : Fin 96 := 0
/-- Input: the point `x` (preserved). -/
abbrev px : Fin 96 := 1
/-- Input: the number `M` of points (preserved). -/
abbrev nn : Fin 96 := 2
/-- The frontier. -/
abbrev frontier : Fin 96 := 3
/-- Output: the address of the labels. -/
abbrev res : Fin 96 := 4
/-- The address `L` of the current labels. -/
abbrev lb : Fin 96 := 5
/-- The round counter. -/
abbrev kk : Fin 96 := 6
/-- The stop flag. -/
abbrev stp : Fin 96 := 7
/-- Constant one. -/
abbrev one : Fin 96 := 8
/-- Constant zero. -/
abbrev zero : Fin 96 := 9
/-- The label of `x`. -/
abbrev ux : Fin 96 := 10
/-- The size of the class of `x`. -/
abbrev cnt : Fin 96 := 11
/-- Loop index. -/
abbrev ii : Fin 96 := 12
/-- Address scratch. -/
abbrev ad : Fin 96 := 13
/-- Scratch. -/
abbrev t : Fin 96 := 14
/-- The label of `x` in a candidate. -/
abbrev u : Fin 96 := 15
/-- The array of first points. -/
abbrev pA : Fin 96 := 16
/-- The array of second points. -/
abbrev pB : Fin 96 := 17
/-- The frontier of a round (`L + 1 + M`). -/
abbrev saveR : Fin 96 := 18
/-- The frontier of a candidate. -/
abbrev saveY : Fin 96 := 19
/-- `1` once a candidate succeeds. -/
abbrev fnd : Fin 96 := 20
/-- The candidate index. -/
abbrev yy : Fin 96 := 21
/-- The address of the candidate labels. -/
abbrev nl : Fin 96 := 22
/-- `1` once a label differs from the label of `x`. -/
abbrev prop : Fin 96 := 23
/-- The number of pairs. -/
abbrev np : Fin 96 := 24
/-- `M + 1`. -/
abbrev mp1 : Fin 96 := 25
/-- The label of the candidate point. -/
abbrev ty : Fin 96 := 26
/-- Address scratch. -/
abbrev v : Fin 96 := 27
/-- Bank register `BlockLabelsW.pS`. -/
abbrev c0 : Fin 96 := 32
/-- Bank register `BlockLabelsW.pA`. -/
abbrev c1 : Fin 96 := 33
/-- Bank register `BlockLabelsW.pB`. -/
abbrev c2 : Fin 96 := 34
/-- Bank register `BlockLabelsW.np`. -/
abbrev c3 : Fin 96 := 35
/-- Bank register `BlockLabelsW.nn`. -/
abbrev c4 : Fin 96 := 36
/-- Bank register `BlockLabelsW.frontier`. -/
abbrev c5 : Fin 96 := 37
/-- Bank register `BlockLabelsW.res`. -/
abbrev c6 : Fin 96 := 38

/-- The bank of `BlockLabelsW`: register `j` is register `32 + j`. -/
def bank (j : Fin 64) : Fin 96 := ⟨32 + j.val, by omega⟩

theorem bank_injective : bank.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bank] at this; exact Fin.ext (by omega)

theorem bank_ne (j : Fin 64) (i : Fin 96) (hi : i.val < 32) : bank j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bank] at this; omega

/-- The discrete labels: the cell `lb + 1 + i` gets `i`. -/
def idBody : Code .standard 96 := ram[ ad ← lb + one; ad ← ad + ii; *ad ← ii; ii ← ii + one ]

/-- All points. -/
def idLoop : Code .standard 96 := .loop (.lt ii nn) idBody

/-- The array of first points: the cell `pA + i` gets `x`. -/
def fillBody : Code .standard 96 := ram[ ad ← pA + ii; *ad ← px; ii ← ii + one ]

/-- `M + 1` cells. -/
def fillLoop : Code .standard 96 := .loop (.lt ii mp1) fillBody

/-- The class of `x`: append `ii` to the array at `pB` if its label is the label of `x`. -/
def clsBody : Code .standard 96 := ram[
  ad ← lb + one; ad ← ad + ii; t ← *ad;
  if t = ux then [ ad ← pB + cnt; *ad ← ii; cnt ← cnt + one ] else [ t ← t ];
  ii ← ii + one ]

/-- All points. -/
def clsLoop : Code .standard 96 := .loop (.lt ii nn) clsBody

/-- Properness of the candidate labels at `nl`: `prop ← 1` if the label of `ii` is not `u`. -/
def propBody : Code .standard 96 := ram[
  ad ← nl + one; ad ← ad + ii; t ← *ad; if t = u then [ t ← t ] else [ prop ← one ];
  ii ← ii + one ]

/-- All points. -/
def propLoop : Code .standard 96 := .loop (.lt ii nn) propBody

/-- Copy the label cell `ii` of the candidate into the current labels. -/
def copyBody : Code .standard 96 := ram[
  ad ← nl + one; ad ← ad + ii; t ← *ad; v ← lb + one; v ← v + ii; *v ← t; ii ← ii + one ]

/-- All points. -/
def copyLoop : Code .standard 96 := .loop (.lt ii nn) copyBody

/-- **The discrete labels.** With `L` in `lb`, `M` in `nn`, `ii = 0`, the loop writes `i` to the
cells `L + 1 + i` (`i < M`); other memory and the registers other than `ad`, `ii` are unchanged. -/
theorem id_exec {w : ℕ} (y : Data 96) {L M : ℕ} (hlb : y.regs lb = L) (hnn : y.regs nn = M)
    (hone : y.regs one = 1) (hii : y.regs ii = 0) (hfit : Fits w (L + 1 + M)) :
    ∃ z, ExecWithin w idLoop y z (M * (4 + 2) + 2) ∧ (∀ i < M, z.mem (L + 1 + i) = i) ∧
      (∀ b, ¬(L + 1 ≤ b ∧ b < L + 1 + M) → z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ ii → z.regs j = y.regs j := by
  let P : ℕ → Data 96 → Prop := fun k z =>
    z.regs lb = L ∧ z.regs nn = M ∧ z.regs one = 1 ∧ (∀ i < k, z.mem (L + 1 + i) = i) ∧
      (∀ b, ¬(L + 1 ≤ b ∧ b < L + 1 + k) → z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ ii → z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs ii) z → z.regs ii < M →
      ∃ z', ExecWithin w idBody z z' 4 ∧ P (z.regs ii + 1) z' ∧ z'.regs ii = z.regs ii + 1 := by
    intro z ⟨hzl, hzn, hzo, hzd, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs ii = k := ⟨_, rfl⟩
    rw [hk] at hzd hzm hlt ⊢
    have g0 : Fits w (L + 1) := hfit.of_le (by omega)
    have g1 : Fits w (L + 1 + k) := hfit.of_le (by omega)
    have g2 : Fits w (k + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y.mem) (d := L + 1) (e := fun i => i) hzd hzm rfl
    unfold idBody
    wram_exec [hzl, hk, hzo]
    refine ⟨⟨by wram_simp [hzl], by wram_simp [hzn], by wram_simp [hzo], hc', hr',
      fun j h₁ h₂ => ?_⟩, by wram_simp⟩
    wram_simp
    exact hzr j h₁ h₂
  have hP0 : P (y.regs ii) y := by
    rw [hii]
    exact ⟨hlb, hnn, hone, fun a h => absurd h (Nat.not_lt_zero _), fun b _ => rfl,
      fun j _ _ => rfl⟩
  obtain ⟨z, hz, ⟨-, -, -, hzd, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := nn) (body := idBody) (N := M) (T := 4) P
      (fun z hz => hz.2.1) hstep (by rw [hii]; exact Nat.zero_le _) hP0
  rw [hii, Nat.sub_zero] at hz
  exact ⟨z, hz, hzd, hzm, hzr⟩

/-- **The array of first points.** With `A` in `pA`, `x` in `px`, `M + 1` in `mp1`, `ii = 0`, the
loop writes `x` to the cells `A + a` (`a ≤ M`); other memory and the registers other than `ad`,
`ii` are unchanged. -/
theorem fill_exec {w : ℕ} (y : Data 96) {A M x : ℕ} (hpA : y.regs pA = A) (hpx : y.regs px = x)
    (hmp : y.regs mp1 = M + 1) (hone : y.regs one = 1) (hii : y.regs ii = 0)
    (hfit : Fits w (A + M + 1)) :
    ∃ z, ExecWithin w fillLoop y z ((M + 1) * (3 + 2) + 2) ∧ (∀ a < M + 1, z.mem (A + a) = x) ∧
      (∀ b, ¬(A ≤ b ∧ b < A + (M + 1)) → z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ ii → z.regs j = y.regs j := by
  let P : ℕ → Data 96 → Prop := fun k z =>
    z.regs pA = A ∧ z.regs px = x ∧ z.regs mp1 = M + 1 ∧ z.regs one = 1 ∧
      (∀ a < k, z.mem (A + a) = x) ∧ (∀ b, ¬(A ≤ b ∧ b < A + k) → z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ ii → z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs ii) z → z.regs ii < M + 1 →
      ∃ z', ExecWithin w fillBody z z' 3 ∧ P (z.regs ii + 1) z' ∧ z'.regs ii = z.regs ii + 1 := by
    intro z ⟨hzA, hzx, hzp, hzo, hzd, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs ii = k := ⟨_, rfl⟩
    rw [hk] at hzd hzm hlt ⊢
    have g1 : Fits w (A + k) := hfit.of_le (by omega)
    have g2 : Fits w (k + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y.mem) (d := A) (e := fun _ => x) hzd hzm rfl
    unfold fillBody
    wram_exec [hzA, hk, hzo, hzx]
    refine ⟨⟨by wram_simp [hzA], by wram_simp [hzx], by wram_simp [hzp], by wram_simp [hzo], hc',
      hr', fun j h₁ h₂ => ?_⟩, by wram_simp⟩
    wram_simp
    exact hzr j h₁ h₂
  have hP0 : P (y.regs ii) y := by
    rw [hii]
    exact ⟨hpA, hpx, hmp, hone, fun a h => absurd h (Nat.not_lt_zero _), fun b _ => rfl,
      fun j _ _ => rfl⟩
  obtain ⟨z, hz, ⟨-, -, -, -, hzd, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := mp1) (body := fillBody) (N := M + 1) (T := 3) P
      (fun z hz => hz.2.2.1) hstep (by rw [hii]; exact Nat.zero_le _) hP0
  rw [hii, Nat.sub_zero] at hz
  exact ⟨z, hz, hzd, hzm, hzr⟩

set_option maxHeartbeats 2000000 in
/-- **The class of `x`.** With labels `lab` (`FunAt`) at `L` in `lb` below `B`, the label of `x` in
`ux`, `B` in `pB`, `M` in `nn`, `cnt = 0`, `ii = 0`, the loop writes the class of `x` (in the
order of the points) to the cells `B + i` and its size to `cnt`; the memory below `B` and the
registers other than `ad`, `t`, `cnt`, `ii` are unchanged. -/
theorem cls_exec {w : ℕ} (y : Data 96) {L B M : ℕ} {lab : Fin M → Fin M} {x : Fin M}
    (hlb : y.regs lb = L) (hL : FunAt y.mem L lab B) (hpB : y.regs pB = B)
    (hux : y.regs ux = lab x) (hnn : y.regs nn = M) (hone : y.regs one = 1)
    (hcnt : y.regs cnt = 0) (hii : y.regs ii = 0) (hfit : Fits w (B + M + 1)) :
    ∃ z, ExecWithin w clsLoop y z (M * (8 + 2) + 2) ∧
      z.regs cnt = (clsTake lab x M).length ∧
      (∀ i < (clsTake lab x M).length, z.mem (B + i) = ((clsTake lab x M).map Fin.val).getD i 0) ∧
      (∀ b < B, z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ cnt → j ≠ ii → z.regs j = y.regs j := by
  have hLB := hL.1
  let P : ℕ → Data 96 → Prop := fun k z =>
    z.regs cnt = (clsTake lab x k).length ∧
      (∀ i < (clsTake lab x k).length, z.mem (B + i) = ((clsTake lab x k).map Fin.val).getD i 0) ∧
      (∀ b < B, z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ cnt → j ≠ ii → z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs ii) z → z.regs ii < M →
      ∃ z', ExecWithin w clsBody z z' 8 ∧ P (z.regs ii + 1) z' ∧ z'.regs ii = z.regs ii + 1 := by
    intro z ⟨hzc, hzd, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs ii = k := ⟨_, rfl⟩
    rw [hk] at hzc hzd hlt ⊢
    have hck : (clsTake lab x k).length ≤ k := length_clsTake_le lab x k
    have r_lb : z.regs lb = L := (hzr lb (by decide) (by decide) (by decide) (by decide)).trans hlb
    have r_pB : z.regs pB = B := (hzr pB (by decide) (by decide) (by decide) (by decide)).trans hpB
    have r_ux : z.regs ux = lab x :=
      (hzr ux (by decide) (by decide) (by decide) (by decide)).trans hux
    have r_one : z.regs one = 1 :=
      (hzr one (by decide) (by decide) (by decide) (by decide)).trans hone
    have hread : z.mem (L + 1 + k) = lab ⟨k, hlt⟩ := by
      rw [hzm _ (by omega)]; exact hL.2.2 ⟨k, hlt⟩
    have g0 : Fits w (L + 1) := hfit.of_le (by omega)
    have g1 : Fits w (L + 1 + k) := hfit.of_le (by omega)
    have g2 : Fits w (B + (clsTake lab x k).length) := hfit.of_le (by omega)
    have g3 : Fits w ((clsTake lab x k).length + 1) := hfit.of_le (by omega)
    have g4 : Fits w (k + 1) := hfit.of_le (by omega)
    have hsucc := clsTake_succ lab x hlt
    unfold clsBody
    by_cases hlx : lab ⟨k, hlt⟩ = lab x
    · have hval : ((lab ⟨k, hlt⟩ : Fin M) : ℕ) = (lab x : ℕ) := by rw [hlx]
      have hK1 : clsTake lab x (k + 1) = clsTake lab x k ++ [⟨k, hlt⟩] := by
        rw [hsucc, ite_eq_left hlx]
      wram_exec [r_lb, r_one, hk, hread, hval, r_ux, r_pB, hzc]
      refine ⟨⟨?_, fun i hi => ?_, fun b hb => ?_, fun j h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
      · wram_simp [hzc]; rw [hK1]; simp
      · rw [hK1] at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        rw [List.map_append, List.map_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
        · wram_simp
          rw [hzd i hi', List.getD_append _ _ _ _ (by simpa using hi')]
        · wram_simp
          rw [List.getD_append_right _ _ _ _ (by simp)]
          simp
      · wram_simp
        exact hzm b hb
      · wram_simp
        exact hzr j h₁ h₂ h₃ h₄
    · have hval : ¬((lab ⟨k, hlt⟩ : Fin M) : ℕ) = (lab x : ℕ) := fun e => hlx (Fin.ext e)
      have hK1 : clsTake lab x (k + 1) = clsTake lab x k := by
        rw [hsucc, ite_eq_right hlx, List.append_nil]
      wram_exec [r_lb, r_one, hk, hread, hval, r_ux]
      refine ⟨⟨?_, fun i hi => ?_, fun b hb => ?_, fun j h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
      · wram_simp [hzc]; rw [hK1]
      · rw [hK1] at hi ⊢
        wram_simp
        exact hzd i hi
      · wram_simp
        exact hzm b hb
      · wram_simp
        exact hzr j h₁ h₂ h₃ h₄
  have hP0 : P (y.regs ii) y := by
    rw [hii]
    refine ⟨by rw [hcnt, clsTake_zero]; rfl, fun i hi => ?_, fun b _ => rfl,
      fun j _ _ _ _ => rfl⟩
    rw [clsTake_zero] at hi
    exact absurd hi (Nat.not_lt_zero _)
  obtain ⟨z, hz, ⟨hzc, hzd, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := nn) (body := clsBody) (N := M) (T := 8) P
      (fun z hz => (hz.2.2.2 nn (by decide) (by decide) (by decide) (by decide)).trans hnn)
      hstep (by rw [hii]; exact Nat.zero_le _) hP0
  rw [hii, Nat.sub_zero] at hz
  exact ⟨z, hz, hzc, hzd, hzm, hzr⟩

/-- **Properness of the candidate.** With labels `lab'` (`FunAt`) at `NL` in `nl`, the label of
`x` in `u`, `M` in `nn`, `prop = 0`, `ii = 0`, the loop sets `prop` to `properB lab' x`; memory and
the registers other than `ad`, `t`, `prop`, `ii` are unchanged. -/
theorem prop_exec {w : ℕ} (y : Data 96) {NL M F : ℕ} {lab' : Fin M → Fin M} {x : Fin M}
    (hnl : y.regs nl = NL) (hL : FunAt y.mem NL lab' F) (hu : y.regs u = lab' x)
    (hnn : y.regs nn = M) (hone : y.regs one = 1) (hprop : y.regs prop = 0) (hii : y.regs ii = 0)
    (hfit : Fits w F) :
    ∃ z, ExecWithin w propLoop y z (M * (7 + 2) + 2) ∧
      z.regs prop = (KL90.properB lab' x).toNat ∧ z.mem = y.mem ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ prop → j ≠ ii → z.regs j = y.regs j := by
  have hLF := hL.1
  let p : Fin M → Bool := fun a => decide (lab' a ≠ lab' x)
  let P : ℕ → Data 96 → Prop := fun k z =>
    z.regs prop = (((List.finRange M).take k).any p).toNat ∧ z.mem = y.mem ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ prop → j ≠ ii → z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs ii) z → z.regs ii < M →
      ∃ z', ExecWithin w propBody z z' 7 ∧ P (z.regs ii + 1) z' ∧ z'.regs ii = z.regs ii + 1 := by
    intro z ⟨hzp, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs ii = k := ⟨_, rfl⟩
    rw [hk] at hzp hlt ⊢
    have r_nl : z.regs nl = NL :=
      (hzr nl (by decide) (by decide) (by decide) (by decide)).trans hnl
    have r_u : z.regs u = lab' x := (hzr u (by decide) (by decide) (by decide) (by decide)).trans hu
    have r_one : z.regs one = 1 :=
      (hzr one (by decide) (by decide) (by decide) (by decide)).trans hone
    have hread : z.mem (NL + 1 + k) = lab' ⟨k, hlt⟩ := by rw [hzm]; exact hL.2.2 ⟨k, hlt⟩
    have g0 : Fits w (NL + 1) := hfit.of_le (by omega)
    have g1 : Fits w (NL + 1 + k) := hfit.of_le (by omega)
    have g4 : Fits w (k + 1) := hfit.of_le (by omega)
    have hsucc := any_take_succ_fin p hlt
    unfold propBody
    by_cases hlx : lab' ⟨k, hlt⟩ = lab' x
    · have hval : ((lab' ⟨k, hlt⟩ : Fin M) : ℕ) = (lab' x : ℕ) := by rw [hlx]
      have hpk : p ⟨k, hlt⟩ = false := by simp [p, hlx]
      rw [hpk, Bool.or_false] at hsucc
      wram_exec [r_nl, r_one, hk, hread, hval, r_u]
      refine ⟨⟨?_, by wram_simp [hzm], fun j h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
      · wram_simp [hzp, hsucc]
      · wram_simp
        exact hzr j h₁ h₂ h₃ h₄
    · have hval : ¬((lab' ⟨k, hlt⟩ : Fin M) : ℕ) = (lab' x : ℕ) := fun e => hlx (Fin.ext e)
      have hpk : p ⟨k, hlt⟩ = true := by simp [p, hlx]
      rw [hpk, Bool.or_true] at hsucc
      wram_exec [r_nl, r_one, hk, hread, hval, r_u]
      refine ⟨⟨?_, by wram_simp [hzm], fun j h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
      · wram_simp [hsucc]; rfl
      · wram_simp
        exact hzr j h₁ h₂ h₃ h₄
  have hP0 : P (y.regs ii) y := by
    rw [hii]
    exact ⟨by rw [hprop]; simp, rfl, fun j _ _ _ _ => rfl⟩
  obtain ⟨z, hz, ⟨hzp, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := nn) (body := propBody) (N := M) (T := 7) P
      (fun z hz => (hz.2.2 nn (by decide) (by decide) (by decide) (by decide)).trans hnn)
      hstep (by rw [hii]; exact Nat.zero_le _) hP0
  rw [hii, Nat.sub_zero] at hz
  refine ⟨z, hz, ?_, hzm, hzr⟩
  rw [hzp, List.take_of_length_le (by simp)]
  rfl

/-- **The copy.** With `NL` in `nl`, `L` in `lb`, `M` in `nn`, `ii = 0` and the ranges
`[L + 1, L + 1 + M)` and `[NL + 1, NL + 1 + M)` disjoint (`L + 1 + M ≤ NL`), the loop copies the
cells `NL + 1 + i` to `L + 1 + i`; other memory and the registers other than `ad`, `t`, `v`, `ii`
are unchanged. -/
theorem copy_exec {w : ℕ} (y : Data 96) {NL L M : ℕ} (hnl : y.regs nl = NL) (hlb : y.regs lb = L)
    (hnn : y.regs nn = M) (hone : y.regs one = 1) (hii : y.regs ii = 0) (hdisj : L + 1 + M ≤ NL)
    (hfit : Fits w (NL + 1 + M)) :
    ∃ z, ExecWithin w copyLoop y z (M * (7 + 2) + 2) ∧
      (∀ i < M, z.mem (L + 1 + i) = y.mem (NL + 1 + i)) ∧
      (∀ b, ¬(L + 1 ≤ b ∧ b < L + 1 + M) → z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ v → j ≠ ii → z.regs j = y.regs j := by
  let P : ℕ → Data 96 → Prop := fun k z =>
    (∀ i < k, z.mem (L + 1 + i) = y.mem (NL + 1 + i)) ∧
      (∀ b, ¬(L + 1 ≤ b ∧ b < L + 1 + k) → z.mem b = y.mem b) ∧
      ∀ j : Fin 96, j ≠ ad → j ≠ t → j ≠ v → j ≠ ii → z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs ii) z → z.regs ii < M →
      ∃ z', ExecWithin w copyBody z z' 7 ∧ P (z.regs ii + 1) z' ∧ z'.regs ii = z.regs ii + 1 := by
    intro z ⟨hzd, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs ii = k := ⟨_, rfl⟩
    rw [hk] at hzd hzm hlt ⊢
    have r_nl : z.regs nl = NL :=
      (hzr nl (by decide) (by decide) (by decide) (by decide)).trans hnl
    have r_lb : z.regs lb = L :=
      (hzr lb (by decide) (by decide) (by decide) (by decide)).trans hlb
    have r_one : z.regs one = 1 :=
      (hzr one (by decide) (by decide) (by decide) (by decide)).trans hone
    have hread : z.mem (NL + 1 + k) = y.mem (NL + 1 + k) := hzm _ (by omega)
    have g0 : Fits w (NL + 1) := hfit.of_le (by omega)
    have g1 : Fits w (NL + 1 + k) := hfit.of_le (by omega)
    have g2 : Fits w (L + 1) := hfit.of_le (by omega)
    have g3 : Fits w (L + 1 + k) := hfit.of_le (by omega)
    have g4 : Fits w (k + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y.mem) (d := L + 1)
      (e := fun i => y.mem (NL + 1 + i)) hzd hzm rfl
    unfold copyBody
    wram_exec [r_nl, r_one, hk, hread, r_lb]
    refine ⟨⟨hc', hr', fun j h₁ h₂ h₃ h₄ => ?_⟩, by wram_simp⟩
    wram_simp
    exact hzr j h₁ h₂ h₃ h₄
  have hP0 : P (y.regs ii) y := by
    rw [hii]
    exact ⟨fun a h => absurd h (Nat.not_lt_zero _), fun b _ => rfl, fun j _ _ _ _ => rfl⟩
  obtain ⟨z, hz, ⟨hzd, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := ii) (limit := nn) (body := copyBody) (N := M) (T := 7) P
      (fun z hz => (hz.2.2 nn (by decide) (by decide) (by decide) (by decide)).trans hnn)
      hstep (by rw [hii]; exact Nat.zero_le _) hP0
  rw [hii, Nat.sub_zero] at hz
  exact ⟨z, hz, hzd, hzm, hzr⟩

end MaxBlockW

end ShortestVectorLIP.WordRAM.KL90W
