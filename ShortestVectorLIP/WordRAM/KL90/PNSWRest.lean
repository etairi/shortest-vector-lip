import ShortestVectorLIP.WordRAM.KL90.PNSWRound
import ShortestVectorLIP.WordRAM.Groups.Order
import ShortestVectorLIP.WordRAM.CostMono

/-!
# [KL90] stage W4 on the word RAM: Steps 2–7 of a round of Luks's simplicity test

Steps 2–7 of a round (`Algorithm/KL90/PNSRound.lean`, `pnsRest O thr T`, Luk87, p. 95) on the
primitive domain `Fin k`: for `k < 2` the output is `simple`; otherwise Step 2 (`|⟨T⟩| = k` gives
`simple`), Step 3 (normal closures of `στ⁻¹`), and Steps 4–6 (loops of TEST_ACTION), each passing to
the next on `pass`, and Step 7 (`simple`). This file gives the word-RAM program of Steps 2–7 for a
membership code `C` (Step 2 by `OrderW C`) and codes of Steps 3–6 (`Step3CodeW O`, and
`StepCodeW O st` for the step functions `step4F`, `step5F`, `step6F`), and its instance of
`PnsRestCode O`. No result of the paper is proved here.

## Level F

* `step4F`, `step5F`, `step6F`: Steps 4–6 at the points `x = 0`, `y = 1` (and `pass` for `k < 2`);
  `pnsRest_of_lt`, `pnsRest_of_two_le`: the cases of `pnsRest`.
* `holds_eq_iff_cells`: a block holding `N` and a word `0 < k < radix w`: `N = k` iff the block is
  `[1, k]` (Step 2 compares the order with `k` by two cell reads).

## Code structures

* `Step3CodeW O`: `step3 O T` as a flag and a list;
* `StepCodeW O st`: a step `st thr T : TestOut k` (`TestOutAt`).

## The program (`PnsRestW.code C S3 S4 S5 S6`)

Registers `pT 0, nn 1, thr 2, beta 3, half 4, one 5, zero 6, frontier 7, tag 8, deg 9, res 10,
two 11, pO 12, d 13, fl 14, pN 15, tg 16, dg 17` and one bank at `24`. `k < 2` → tag `0`; `OrderW C`
and the test `[1, k]` → tag `0`; `part3` (Step 3, then `part4`); `partStep S next`: the step code
`S` and on `pass` the continuation `next` (generic lemma `partStep_exec`), for Steps 4, 5, 6 and the
final `simple`.

## Main results

* `PnsRestW.exec`: the program computes `pnsRest O thr T` (`RoundOutAt`) within `time C S3 S4 S5 S6 k |T|`.
* `PnsRestW.restCode C S3 S4 S5 S6 : PnsRestCode O`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable (O : MembershipOracle) {k : ℕ}

/-- Step 4 at the points `0`, `1` (`pass` on fewer than two points). -/
def step4F (thr : ℕ) (T : List (Equiv.Perm (Fin k))) : TestOut k :=
  if h : 2 ≤ k then step4 O thr T ⟨0, by omega⟩ ⟨1, by omega⟩ else .pass

/-- Step 5 at the point `0` (`pass` on fewer than two points). -/
def step5F (thr : ℕ) (T : List (Equiv.Perm (Fin k))) : TestOut k :=
  if h : 2 ≤ k then step5 O thr T ⟨0, by omega⟩ else .pass

/-- Step 6 at the point `0` (`pass` on fewer than two points). -/
def step6F (thr : ℕ) (T : List (Equiv.Perm (Fin k))) : TestOut k :=
  if h : 2 ≤ k then step6 O thr T ⟨0, by omega⟩ else .pass

variable {O}

theorem pnsRest_of_lt {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : ¬2 ≤ k) :
    pnsRest O thr T = .simple := by
  simp only [pnsRest, dite_eq_right h]

theorem pnsRest_of_two_le {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (h : 2 ≤ k) :
    pnsRest O thr T = if PermGroup.order O T = k then .simple else
      match step3 O T with
      | some N => .normal N
      | none => (step4F O thr T).toRound ((step5F O thr T).toRound
          ((step6F O thr T).toRound .simple)) := by
  simp only [pnsRest, dite_eq_left h, step4F, step5F, step6F]
  rfl

/-- A word `p` with `4 p² < 2^w` is below the radix. -/
theorem pnsw_lt_radix_of_fits {w p : ℕ} (h : Fits w (4 * p * p)) : p < radix w := by
  unfold Fits at h
  unfold radix
  by_contra hcon
  push Not at hcon
  have h1 : 2 ^ (w / 2) * 2 ^ (w / 2) ≤ p * p := Nat.mul_le_mul hcon hcon
  have h2 : 2 ^ w ≤ 4 * (2 ^ (w / 2) * 2 ^ (w / 2)) := by
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

/-- **Comparing a block with a word**: for `0 < k < radix w`, a block holding `N` holds `k` iff it
is `[1, k]`. -/
theorem holds_eq_iff_cells {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p N k : ℕ} (h : Holds w m p N)
    (hk0 : 0 < k) (hk : k < radix w) : N = k ↔ m p = 1 ∧ m (p + 1) = k := by
  have hd : digitsOf w k = [k] := Nat.digits_of_lt (radix w) k hk0.ne' hk
  constructor
  · rintro rfl
    obtain ⟨h1, h2⟩ := h
    have hl : digitLen w N = 1 := by rw [digitLen, hd]; rfl
    refine ⟨h1.trans hl, ?_⟩
    have := h2 0 (by rw [hl]; omega)
    rw [hd] at this
    simpa using this
  · rintro ⟨h1, h2⟩
    have hk' : Holds w m p (Nat.ofDigits (radix w) [k]) :=
      Holds.of_digits hw [k] (by simpa using hk) (by simpa using hk0.ne') (by simpa using h1)
        (by intro i hi; simp at hi; subst hi; simpa using h2)
    have := h.unique hk'
    simpa using this

end LevelF

/-! ### Code structures -/

/-- **Step 3 on the word RAM**: a program computing `step3 O T` as a flag and a list, within
`time k |T|` instructions. -/
structure Step3CodeW (O : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: the generators `T`. -/
  pT : Fin r
  /-- Input: the degree `k`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: `1` iff `step3 O T = some _`. -/
  flag : Fin r
  /-- Output: the list. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pT, nn, beta, half, frontier, flag, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {k k' s s' : ℕ}, k ≤ k' → s ≤ s' → time k s ≤ time k' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {k f : ℕ} {T : List (Equiv.Perm (Fin k))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = k →
    PermListAt w x.mem (x.regs pT) T f → Fits w (f + time k T.length) →
    CitedRun w code x frontier [pT, nn, beta, half] f (time k T.length) fun y =>
      match step3 O T with
      | none => y.regs flag = 0
      | some N => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) N (y.regs frontier)

/-- **A step of the round on the word RAM** (Steps 4–6): a program computing `st thr T` as
`TestOutAt`, within `time k |T|` instructions. -/
structure StepCodeW (O : MembershipOracle)
    (st : ∀ {k : ℕ}, ℕ → List (Equiv.Perm (Fin k)) → TestOut k) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: the generators `T`. -/
  pT : Fin r
  /-- Input: the degree `k`. -/
  nn : Fin r
  /-- Input: the threshold. -/
  thr : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: the tag. -/
  tag : Fin r
  /-- Output: the degree of a smaller action. -/
  deg : Fin r
  /-- Output: the list. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pT, nn, thr, beta, half, frontier, tag, deg, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {k k' s s' : ℕ}, k ≤ k' → s ≤ s' → time k s ≤ time k' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {k f h : ℕ} {T : List (Equiv.Perm (Fin k))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = k →
    x.regs thr = h → PermListAt w x.mem (x.regs pT) T f → Fits w (f + time k T.length) →
    CitedRun w code x frontier [pT, nn, thr, beta, half] f (time k T.length) fun y =>
      TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (st h T) (y.regs frontier)

/-- `Step3CodeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem Step3CodeW.exec_rename {O : MembershipOracle} (S : Step3CodeW O) {r' : ℕ}
    {g : Fin S.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {k f : ℕ}
    {T : List (Equiv.Perm (Fin k))} (hw : 2 ≤ w) (hbeta : x.regs (g S.beta) = radix w)
    (hhalf : x.regs (g S.half) = w / 2) (hf : x.regs (g S.frontier) = f)
    (hnn : x.regs (g S.nn) = k) (hT : PermListAt w x.mem (x.regs (g S.pT)) T f)
    (hfit : Fits w (f + S.time k T.length)) :
    CitedRunIn g w S.code x S.frontier [S.pT, S.nn, S.beta, S.half] f (S.time k T.length)
      fun y => match step3 O T with
        | none => y.regs S.flag = 0
        | some N => y.regs S.flag = 1 ∧ PermListAt w y.mem (y.regs S.res) N (y.regs S.frontier) :=
  (S.exec (x.comap g) hw hbeta hhalf hf hnn hT hfit).rename hg

/-- `StepCodeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem StepCodeW.exec_rename {O : MembershipOracle}
    {st : ∀ {k : ℕ}, ℕ → List (Equiv.Perm (Fin k)) → TestOut k} (S : StepCodeW O st) {r' : ℕ}
    {g : Fin S.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {k f h : ℕ}
    {T : List (Equiv.Perm (Fin k))} (hw : 2 ≤ w) (hbeta : x.regs (g S.beta) = radix w)
    (hhalf : x.regs (g S.half) = w / 2) (hf : x.regs (g S.frontier) = f)
    (hnn : x.regs (g S.nn) = k) (hthr : x.regs (g S.thr) = h)
    (hT : PermListAt w x.mem (x.regs (g S.pT)) T f) (hfit : Fits w (f + S.time k T.length)) :
    CitedRunIn g w S.code x S.frontier [S.pT, S.nn, S.thr, S.beta, S.half] f (S.time k T.length)
      fun y => TestOutAt w y.mem (y.regs S.tag) (y.regs S.deg) (y.regs S.res) (st h T)
        (y.regs S.frontier) :=
  (S.exec (x.comap g) hw hbeta hhalf hf hnn hthr hT hfit).rename hg

namespace PnsRestW

variable {O : MembershipOracle}

/-! ### Registers -/

section Regs

variable {M : ℕ}

/-- Input: the generators `T` (kept). -/
abbrev pT : Fin (24 + M) := ⟨0, by omega⟩
/-- Input: the degree `k` (kept). -/
abbrev nn : Fin (24 + M) := ⟨1, by omega⟩
/-- Input: the threshold (kept). -/
abbrev thr : Fin (24 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (kept). -/
abbrev beta : Fin (24 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (kept). -/
abbrev half : Fin (24 + M) := ⟨4, by omega⟩
/-- Constant one (kept after the setup). -/
abbrev one : Fin (24 + M) := ⟨5, by omega⟩
/-- Constant zero (kept after the setup). -/
abbrev zero : Fin (24 + M) := ⟨6, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (24 + M) := ⟨7, by omega⟩
/-- Output: the tag. -/
abbrev tag : Fin (24 + M) := ⟨8, by omega⟩
/-- Output: the degree of a smaller action. -/
abbrev deg : Fin (24 + M) := ⟨9, by omega⟩
/-- Output: the list. -/
abbrev res : Fin (24 + M) := ⟨10, by omega⟩
/-- Constant two. -/
abbrev two : Fin (24 + M) := ⟨11, by omega⟩
/-- The block of the order. -/
abbrev pO : Fin (24 + M) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev d : Fin (24 + M) := ⟨13, by omega⟩
/-- A flag. -/
abbrev fl : Fin (24 + M) := ⟨14, by omega⟩
/-- A list. -/
abbrev pN : Fin (24 + M) := ⟨15, by omega⟩
/-- A tag. -/
abbrev tg : Fin (24 + M) := ⟨16, by omega⟩
/-- A degree. -/
abbrev dg : Fin (24 + M) := ⟨17, by omega⟩

end Regs

/-- The bank at `24` for a code with `r ≤ M` registers. -/
def gB {M r : ℕ} (hr : r ≤ M) (j : Fin r) : Fin (24 + M) := ⟨24 + j.val, by have := j.2; omega⟩

theorem gB_injective {M r : ℕ} (hr : r ≤ M) : (gB hr).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [gB] at this; exact Fin.ext (by omega)

theorem gB_ne {M r : ℕ} (hr : r ≤ M) (j : Fin r) (i : Fin (24 + M)) (hi : i.val < 24) :
    gB hr j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [gB] at this; omega

/-! ### Entry and exit states of the parts -/

/-- The state at the entry of a part: the inputs, the constants, the frontier `F` and the list `T`
below it. -/
structure Entry {M : ℕ} (w : ℕ) {k : ℕ} (h : ℕ) (T : List (Equiv.Perm (Fin k))) (PT F : ℕ)
    (y : Data (24 + M)) : Prop where
  pT_eq : y.regs pT = PT
  nn_eq : y.regs nn = k
  thr_eq : y.regs thr = h
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  fr_eq : y.regs frontier = F
  list : PermListAt w y.mem PT T F

/-- The state at the exit of a part from `y`: the outcome `o` in registers, the frontier in
`[F, F + B]`, memory below `F` and the registers `0–6` as in `y`. -/
def Exit {M : ℕ} (w : ℕ) {k : ℕ} (y : Data (24 + M)) (o : RoundOut k) (F B : ℕ)
    (z : Data (24 + M)) : Prop :=
  RoundOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res) o (z.regs frontier) ∧
    F ≤ z.regs frontier ∧ z.regs frontier ≤ F + B ∧ (∀ a < F, z.mem a = y.mem a) ∧
    ∀ q : Fin (24 + M), q.val < 7 → z.regs q = y.regs q

/-! ### A step and its continuation -/

section Step

variable {st : ∀ {k : ℕ}, ℕ → List (Equiv.Perm (Fin k)) → TestOut k} {M : ℕ}

/-- The call of a step code `S` in the bank: inputs, the code, and the outputs in `tg`, `dg`,
`pN`, `frontier`. -/
def stepCall (S : StepCodeW O st) (hS : S.r ≤ M) : Code .standard (24 + M) :=
  .seq (.op (.copy (gB hS S.pT) pT)) <|
  .seq (.op (.copy (gB hS S.nn) nn)) <|
  .seq (.op (.copy (gB hS S.thr) thr)) <|
  .seq (.op (.copy (gB hS S.beta) beta)) <|
  .seq (.op (.copy (gB hS S.half) half)) <|
  .seq (.op (.copy (gB hS S.frontier) frontier)) <|
  .seq (S.code.rename (gB hS)) <|
  .seq (.op (.copy tg (gB hS S.tag))) <|
  .seq (.op (.copy dg (gB hS S.deg))) <|
  .seq (.op (.copy pN (gB hS S.res))) <|
  .op (.copy frontier (gB hS S.frontier))

/-- **A step and its continuation**: the step code `S`; on `pass` the continuation `next`,
otherwise the outcome copied. -/
def partStep (S : StepCodeW O st) (hS : S.r ≤ M) (next : Code .standard (24 + M)) :
    Code .standard (24 + M) := ram[
  ⟪stepCall S hS⟫; if tg = zero then [ ⟪next⟫ ] else [ tag ← tg; deg ← dg; res ← pN ] ]

/-- The register roles of a step code are distinct. -/
theorem stepCode_roles_ne (S : StepCodeW O st) :
    S.pT ≠ S.nn ∧ S.pT ≠ S.thr ∧ S.pT ≠ S.beta ∧ S.pT ≠ S.half ∧ S.pT ≠ S.frontier ∧
    S.nn ≠ S.thr ∧ S.nn ≠ S.beta ∧ S.nn ≠ S.half ∧ S.nn ≠ S.frontier ∧
    S.thr ≠ S.beta ∧ S.thr ≠ S.half ∧ S.thr ≠ S.frontier ∧ S.beta ≠ S.half ∧
    S.beta ≠ S.frontier ∧ S.half ≠ S.frontier := by
  have h := S.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 8000000 in
/-- **The call of a step code.** -/
theorem stepCall_exec (S : StepCodeW O st) (hS : S.r ≤ M) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (24 + M)) {k h PT F : ℕ} {T : List (Equiv.Perm (Fin k))}
    (hx : Entry w h T PT F x) (hfit : Fits w (F + S.time k T.length)) :
    ∃ y, ExecWithin w (stepCall S hS) x y (S.time k T.length + 10) ∧
      TestOutAt w y.mem (y.regs tg) (y.regs dg) (y.regs pN) (st h T) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + S.time k T.length ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (24 + M), q.val < 24 → q ≠ tg → q ≠ dg → q ≠ pN → q ≠ frontier →
        y.regs q = x.regs q := by
  obtain ⟨hpT, hnn, hthr, hbeta, hhalf, -, -, hfr, hT⟩ := hx
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ :=
    stepCode_roles_ne S
  have hi := gB_injective hS
  have l1 : gB hS S.pT ≠ gB hS S.nn := fun e => d1 (hi e)
  have l2 : gB hS S.pT ≠ gB hS S.thr := fun e => d2 (hi e)
  have l3 : gB hS S.pT ≠ gB hS S.beta := fun e => d3 (hi e)
  have l4 : gB hS S.pT ≠ gB hS S.half := fun e => d4 (hi e)
  have l5 : gB hS S.pT ≠ gB hS S.frontier := fun e => d5 (hi e)
  have l6 : gB hS S.nn ≠ gB hS S.thr := fun e => d6 (hi e)
  have l7 : gB hS S.nn ≠ gB hS S.beta := fun e => d7 (hi e)
  have l8 : gB hS S.nn ≠ gB hS S.half := fun e => d8 (hi e)
  have l9 : gB hS S.nn ≠ gB hS S.frontier := fun e => d9 (hi e)
  have l10 : gB hS S.thr ≠ gB hS S.beta := fun e => d10 (hi e)
  have l11 : gB hS S.thr ≠ gB hS S.half := fun e => d11 (hi e)
  have l12 : gB hS S.thr ≠ gB hS S.frontier := fun e => d12 (hi e)
  have l13 : gB hS S.beta ≠ gB hS S.half := fun e => d13 (hi e)
  have l14 : gB hS S.beta ≠ gB hS S.frontier := fun e => d14 (hi e)
  have l15 : gB hS S.half ≠ gB hS S.frontier := fun e => d15 (hi e)
  have o1 : ∀ j, gB hS j ≠ (pT : Fin (24 + M)) := fun j => gB_ne hS j _ (by simp)
  have o2 : ∀ j, gB hS j ≠ (nn : Fin (24 + M)) := fun j => gB_ne hS j _ (by simp)
  have o3 : ∀ j, gB hS j ≠ (thr : Fin (24 + M)) := fun j => gB_ne hS j _ (by simp)
  have o4 : ∀ j, gB hS j ≠ (beta : Fin (24 + M)) := fun j => gB_ne hS j _ (by simp)
  have o5 : ∀ j, gB hS j ≠ (half : Fin (24 + M)) := fun j => gB_ne hS j _ (by simp)
  have o6 : ∀ j, gB hS j ≠ (frontier : Fin (24 + M)) := fun j => gB_ne hS j _ (by simp)
  unfold stepCall
  refine WP.exists_execWithin ?_
  wram_exec [hpT, hnn, hthr, hbeta, hhalf, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin (24 + M), q.val < 24 → y₁.regs q = x.regs q := by
    intro q hq
    have : ∀ j, gB hS j ≠ q := fun j => gB_ne hS j q hq
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    S.exec_rename (gB_injective hS) y₁ hw (h := h)
      (by subst hy₁; wram_simp [hbeta])
      (by subst hy₁; wram_simp [hhalf])
      (by subst hy₁; wram_simp [hfr])
      (by subst hy₁; wram_simp [hnn])
      (by subst hy₁; wram_simp [hthr])
      (by rw [em₁]; subst hy₁; wram_simp [hpT]; exact hT)
      hfit
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨TG, hTG⟩ : ∃ v, y₂.regs (gB hS S.tag) = v := ⟨_, rfl⟩
  obtain ⟨DG, hDG⟩ : ∃ v, y₂.regs (gB hS S.deg) = v := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ v, y₂.regs (gB hS S.res) = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (gB hS S.frontier) = v := ⟨_, rfl⟩
  have hout₂' : TestOutAt w y₂.mem TG DG PN (st h T) F₂ := by
    rw [← hTG, ← hDG, ← hPN, ← hF₂]; exact hout₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + S.time k T.length := by rw [← hF₂]; exact hhi₂
  wram_exec [hTG, hDG, hPN, hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq e1 e2 e3 e4 => ?_⟩
  · wram_simp
    exact hout₂'
  · wram_simp
    rw [hmem₂ a ha, em₁]
  · wram_simp
    rw [hframe₂ q fun j => gB_ne hS j q hq, k₁ q hq]

set_option maxHeartbeats 8000000 in
/-- **A step and its continuation**: from an entry state, `partStep S next` computes
`(st h T).toRound c` when `next` computes `c` from every entry state. -/
theorem partStep_exec (S : StepCodeW O st) (hS : S.r ≤ M) (next : Code .standard (24 + M))
    {w : ℕ} (hw : 2 ≤ w) {k h PT : ℕ} {T : List (Equiv.Perm (Fin k))} {c : RoundOut k} {Bn : ℕ}
    (hnext : ∀ (y : Data (24 + M)) (F : ℕ), Entry w h T PT F y → Fits w (F + Bn) →
      ∃ z, ExecWithin w next y z Bn ∧ Exit w y c F Bn z)
    (x : Data (24 + M)) {F : ℕ} (hx : Entry w h T PT F x)
    (hfit : Fits w (F + (S.time k T.length + Bn + 16))) :
    ∃ z, ExecWithin w (partStep S hS next) x z (S.time k T.length + Bn + 16) ∧
      Exit w x ((st h T).toRound c) F (S.time k T.length + Bn + 16) z := by
  obtain ⟨y, hy, hout, hlo, hhi, hmem, hk⟩ :=
    stepCall_exec S hS hw x hx (hfit.of_le (by omega))
  obtain ⟨TG, hTG⟩ : ∃ v, y.regs tg = v := ⟨_, rfl⟩
  obtain ⟨DG, hDG⟩ : ∃ v, y.regs dg = v := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ v, y.regs pN = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  have hout' : TestOutAt w y.mem TG DG PN (st h T) F₁ := by
    rw [← hTG, ← hDG, ← hPN, ← hF₁]; exact hout
  have hlo' : F ≤ F₁ := by rw [← hF₁]; exact hlo
  have hhi' : F₁ ≤ F + S.time k T.length := by rw [← hF₁]; exact hhi
  have hyk : ∀ q : Fin (24 + M), q.val < 7 → y.regs q = x.regs q := fun q hq =>
    hk q (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have yzero : y.regs zero = 0 := (hyk zero (by simp)).trans hx.zero_eq
  unfold partStep
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hy ?_)
  cases hst : st h T with
  | pass =>
    rw [hst] at hout'
    have hTG0 : TG = 0 := hout'
    have hEy : Entry w h T PT F₁ y :=
      ⟨(hyk pT (by simp)).trans hx.pT_eq, (hyk nn (by simp)).trans hx.nn_eq,
        (hyk thr (by simp)).trans hx.thr_eq, (hyk beta (by simp)).trans hx.beta_eq,
        (hyk half (by simp)).trans hx.half_eq, (hyk one (by simp)).trans hx.one_eq, yzero, hF₁,
        (hx.list.mono_mem hmem).mono hlo'⟩
    obtain ⟨z, hz, hzout, hzlo, hzhi, hzmem, hzk⟩ := hnext y F₁ hEy (hfit.of_le (by omega))
    wram_exec [hTG, hTG0, yzero]
    refine WP.of_execWithin hz ⟨by omega, ?_, by omega, by omega, fun a ha => ?_, fun q hq => ?_⟩
    · exact hzout
    · rw [hzmem a (by omega), hmem a ha]
    · rw [hzk q hq, hyk q hq]
  | normal N =>
    rw [hst] at hout'
    obtain ⟨hTG1, hN⟩ := hout'
    wram_exec [hTG, hDG, hPN, hF₁, hTG1, yzero]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun q hq => ?_⟩
    · wram_simp
      rw [hF₁]
      exact ⟨rfl, hN⟩
    · wram_simp; exact hmem a ha
    · have e1 : q ≠ tag := Fin.ne_of_val_ne (by simp; omega)
      have e2 : q ≠ deg := Fin.ne_of_val_ne (by simp; omega)
      have e3 : q ≠ res := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact hyk q hq
  | smaller k' U =>
    rw [hst] at hout'
    obtain ⟨hTG2, hDGk, hU⟩ := hout'
    wram_exec [hTG, hDG, hPN, hF₁, hTG2, yzero]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun q hq => ?_⟩
    · wram_simp
      rw [hF₁]
      exact ⟨rfl, hDGk, hU⟩
    · wram_simp; exact hmem a ha
    · have e1 : q ≠ tag := Fin.ne_of_val_ne (by simp; omega)
      have e2 : q ≠ deg := Fin.ne_of_val_ne (by simp; omega)
      have e3 : q ≠ res := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact hyk q hq

end Step

/-! ### The program -/

section Prog

variable (C : MembershipCode O) (S3 : Step3CodeW O) (S4 : StepCodeW O (@step4F O))
  (S5 : StepCodeW O (@step5F O)) (S6 : StepCodeW O (@step6F O))

/-- The size of the shared bank. -/
abbrev KR : ℕ := max (96 + OrderW.bk C) (max S3.r (max S4.r (max S5.r S6.r)))

theorem le_KR_o : 96 + OrderW.bk C ≤ KR C S3 S4 S5 S6 := le_max_left _ _
theorem le_KR_3 : S3.r ≤ KR C S3 S4 S5 S6 := le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_KR_4 : S4.r ≤ KR C S3 S4 S5 S6 :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
theorem le_KR_5 : S5.r ≤ KR C S3 S4 S5 S6 :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _)))
theorem le_KR_6 : S6.r ≤ KR C S3 S4 S5 S6 :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _)))

/-- The bank of `OrderW`. -/
abbrev oB : Fin (96 + OrderW.bk C) → Fin (24 + KR C S3 S4 S5 S6) := gB (le_KR_o C S3 S4 S5 S6)
/-- The bank of the Step-3 code. -/
abbrev tB : Fin S3.r → Fin (24 + KR C S3 S4 S5 S6) := gB (le_KR_3 C S3 S4 S5 S6)

section BRegs

variable {C : MembershipCode O} {S3 : Step3CodeW O} {S4 : StepCodeW O (@step4F O)}
  {S5 : StepCodeW O (@step5F O)} {S6 : StepCodeW O (@step6F O)}

/-- Bank register `OrderW.pS`. -/
abbrev oS : Fin (24 + KR C S3 S4 S5 S6) := oB C S3 S4 S5 S6 OrderW.pS
/-- Bank register `OrderW.nn`. -/
abbrev oN : Fin (24 + KR C S3 S4 S5 S6) := oB C S3 S4 S5 S6 OrderW.nn
/-- Bank register `OrderW.beta`. -/
abbrev oBeta : Fin (24 + KR C S3 S4 S5 S6) := oB C S3 S4 S5 S6 OrderW.beta
/-- Bank register `OrderW.half`. -/
abbrev oHalf : Fin (24 + KR C S3 S4 S5 S6) := oB C S3 S4 S5 S6 OrderW.half
/-- Bank register `OrderW.frontier`. -/
abbrev oFr : Fin (24 + KR C S3 S4 S5 S6) := oB C S3 S4 S5 S6 OrderW.frontier
/-- Bank register `OrderW.res`. -/
abbrev oRes : Fin (24 + KR C S3 S4 S5 S6) := oB C S3 S4 S5 S6 OrderW.res
/-- Bank register `S3.pT`. -/
abbrev tT : Fin (24 + KR C S3 S4 S5 S6) := tB C S3 S4 S5 S6 S3.pT
/-- Bank register `S3.nn`. -/
abbrev tN : Fin (24 + KR C S3 S4 S5 S6) := tB C S3 S4 S5 S6 S3.nn
/-- Bank register `S3.beta`. -/
abbrev tBeta : Fin (24 + KR C S3 S4 S5 S6) := tB C S3 S4 S5 S6 S3.beta
/-- Bank register `S3.half`. -/
abbrev tHalf : Fin (24 + KR C S3 S4 S5 S6) := tB C S3 S4 S5 S6 S3.half
/-- Bank register `S3.frontier`. -/
abbrev tFr : Fin (24 + KR C S3 S4 S5 S6) := tB C S3 S4 S5 S6 S3.frontier
/-- Bank register `S3.flag`. -/
abbrev tFlag : Fin (24 + KR C S3 S4 S5 S6) := tB C S3 S4 S5 S6 S3.flag
/-- Bank register `S3.res`. -/
abbrev tRes : Fin (24 + KR C S3 S4 S5 S6) := tB C S3 S4 S5 S6 S3.res

end BRegs

/-- Step 7: `simple`. -/
def lastCode {M : ℕ} : Code .standard (24 + M) := ram[ tag ← zero ]

/-- Steps 4–7. -/
def part4 : Code .standard (24 + KR C S3 S4 S5 S6) :=
  partStep S4 (le_KR_4 C S3 S4 S5 S6) <| partStep S5 (le_KR_5 C S3 S4 S5 S6) <|
    partStep S6 (le_KR_6 C S3 S4 S5 S6) lastCode

/-- Steps 3–7. -/
def part3 : Code .standard (24 + KR C S3 S4 S5 S6) := ram[
  tT ← pT; tN ← nn; tBeta ← beta; tHalf ← half; tFr ← frontier;
  ⟪S3.code.rename (tB C S3 S4 S5 S6)⟫; fl ← tFlag; pN ← tRes; frontier ← tFr;
  if fl = one then [ tag ← one; res ← pN ] else [ ⟪part4 C S3 S4 S5 S6⟫ ] ]

/-- **Steps 2–7** (`pnsRest O thr T`). -/
def code : Code .standard (24 + KR C S3 S4 S5 S6) := ram[
  one ← #1; zero ← #0; two ← #2;
  if nn < two then [ tag ← zero ]
  else [
    oS ← pT; oN ← nn; oBeta ← beta; oHalf ← half; oFr ← frontier;
    ⟪(OrderW.program C).rename (oB C S3 S4 S5 S6)⟫; pO ← oRes; frontier ← oFr;
    fl ← zero; d ← *pO;
    if d = one then [ d ← pO + one; d ← *d; if d = nn then [ fl ← one ] else [ d ← d ] ]
    else [ d ← d ];
    if fl = one then [ tag ← zero ] else [ ⟪part3 C S3 S4 S5 S6⟫ ] ] ]

/-- The bound of Steps 4–7. -/
def time4 (k s : ℕ) : ℕ := S4.time k s + (S5.time k s + (S6.time k s + 1 + 16) + 16) + 16

/-- The bound of Steps 3–7. -/
def time3 (k s : ℕ) : ℕ := S3.time k s + time4 S4 S5 S6 k s + 20

/-- **The bound of Steps 2–7** for degree `k` and `s` generators. -/
def time (k s : ℕ) : ℕ :=
  4 * k * k + OrderW.time C k s + OrderW.alloc C k s + time3 S3 S4 S5 S6 k s + 40

theorem last_exec {M : ℕ} {w : ℕ} {k h PT : ℕ} {T : List (Equiv.Perm (Fin k))}
    (y : Data (24 + M)) (F : ℕ) (hy : Entry w h T PT F y) (_hfit : Fits w (F + 1)) :
    ∃ z, ExecWithin w lastCode y z 1 ∧ Exit w y (.simple : RoundOut k) F 1 z := by
  unfold lastCode
  refine WP.exists_execWithin ?_
  wram_exec [hy.zero_eq]
  refine ⟨by wram_simp; rfl, by wram_simp [hy.fr_eq]; rfl, by wram_simp [hy.fr_eq]; omega,
    fun a _ => by wram_simp, fun q hq => ?_⟩
  have : q ≠ tag := Fin.ne_of_val_ne (by simp; omega)
  wram_simp

/-- **Steps 4–7.** -/
theorem part4_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (24 + KR C S3 S4 S5 S6)) {k h PT F : ℕ}
    {T : List (Equiv.Perm (Fin k))} (hx : Entry w h T PT F x)
    (hfit : Fits w (F + time4 S4 S5 S6 k T.length)) :
    ∃ z, ExecWithin w (part4 C S3 S4 S5 S6) x z (time4 S4 S5 S6 k T.length) ∧
      Exit w x ((step4F O h T).toRound ((step5F O h T).toRound
        ((step6F O h T).toRound .simple))) F (time4 S4 S5 S6 k T.length) z :=
  partStep_exec S4 (le_KR_4 C S3 S4 S5 S6) _ hw
    (fun y₁ _ hy₁ hf₁ => partStep_exec S5 (le_KR_5 C S3 S4 S5 S6) _ hw
      (fun y₂ _ hy₂ hf₂ => partStep_exec S6 (le_KR_6 C S3 S4 S5 S6) _ hw
        (fun y₃ F₃ hy₃ hf₃ => last_exec y₃ F₃ hy₃ hf₃) y₂ hy₂ hf₂) y₁ hy₁ hf₁) x hx hfit

/-- The register roles of the Step-3 code are distinct. -/
theorem step3Code_roles_ne :
    S3.pT ≠ S3.nn ∧ S3.pT ≠ S3.beta ∧ S3.pT ≠ S3.half ∧ S3.pT ≠ S3.frontier ∧
    S3.nn ≠ S3.beta ∧ S3.nn ≠ S3.half ∧ S3.nn ≠ S3.frontier ∧ S3.beta ≠ S3.half ∧
    S3.beta ≠ S3.frontier ∧ S3.half ≠ S3.frontier := by
  have h := S3.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 8000000 in
/-- **Steps 3–7.** -/
theorem part3_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (24 + KR C S3 S4 S5 S6)) {k h PT F : ℕ}
    {T : List (Equiv.Perm (Fin k))} (hx : Entry w h T PT F x)
    (hfit : Fits w (F + time3 S3 S4 S5 S6 k T.length)) :
    ∃ z, ExecWithin w (part3 C S3 S4 S5 S6) x z (time3 S3 S4 S5 S6 k T.length) ∧
      Exit w x (match step3 O T with
        | some N => .normal N
        | none => (step4F O h T).toRound ((step5F O h T).toRound
            ((step6F O h T).toRound .simple))) F (time3 S3 S4 S5 S6 k T.length) z := by
  have ht3 : time3 S3 S4 S5 S6 k T.length = S3.time k T.length + time4 S4 S5 S6 k T.length + 20 :=
    rfl
  rw [ht3] at hfit ⊢
  obtain ⟨hpT, hnn, hthr, hbeta, hhalf, hone, hzero, hfr, hT⟩ := hx
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := step3Code_roles_ne S3
  have hi := gB_injective (le_KR_3 C S3 S4 S5 S6)
  have l1 : tT (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tN := fun e => d1 (hi e)
  have l2 : tT (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tBeta := fun e => d2 (hi e)
  have l3 : tT (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tHalf := fun e => d3 (hi e)
  have l4 : tT (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tFr := fun e => d4 (hi e)
  have l5 : tN (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tBeta := fun e => d5 (hi e)
  have l6 : tN (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tHalf := fun e => d6 (hi e)
  have l7 : tN (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tFr := fun e => d7 (hi e)
  have l8 : tBeta (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tHalf :=
    fun e => d8 (hi e)
  have l9 : tBeta (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tFr := fun e => d9 (hi e)
  have l10 : tHalf (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ tFr :=
    fun e => d10 (hi e)
  have o1 : ∀ j, tB C S3 S4 S5 S6 j ≠ pT := fun j => gB_ne _ j _ (by simp)
  have o2 : ∀ j, tB C S3 S4 S5 S6 j ≠ nn := fun j => gB_ne _ j _ (by simp)
  have o3 : ∀ j, tB C S3 S4 S5 S6 j ≠ beta := fun j => gB_ne _ j _ (by simp)
  have o4 : ∀ j, tB C S3 S4 S5 S6 j ≠ half := fun j => gB_ne _ j _ (by simp)
  have o5 : ∀ j, tB C S3 S4 S5 S6 j ≠ frontier := fun j => gB_ne _ j _ (by simp)
  unfold part3
  refine WP.exists_execWithin ?_
  wram_exec [hpT, hnn, hbeta, hhalf, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin (24 + KR C S3 S4 S5 S6), q.val < 24 → y₁.regs q = x.regs q := by
    intro q hq
    have : ∀ j, tB C S3 S4 S5 S6 j ≠ q := fun j => gB_ne _ j q hq
    subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    S3.exec_rename hi y₁ hw
      (by show y₁.regs tBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs tHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs tFr = F; subst hy₁; wram_simp [hfr])
      (by show y₁.regs tN = k; subst hy₁; wram_simp [hnn])
      (by show PermListAt w y₁.mem (y₁.regs tT) T F; rw [em₁]; subst hy₁; wram_simp [hpT]
          exact hT)
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have r₂ : ∀ q : Fin (24 + KR C S3 S4 S5 S6), q.val < 24 → y₂.regs q = x.regs q := fun q hq =>
    (hframe₂ q fun j => gB_ne _ j q hq).trans (k₁ q hq)
  obtain ⟨FL, hFL⟩ : ∃ v, y₂.regs tFlag = v := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ v, y₂.regs tRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs tFr = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + S3.time k T.length := by rw [← hF₂]; exact hhi₂
  have m₂ : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have y₂one : y₂.regs one = 1 := (r₂ one (by simp)).trans hone
  cases h3 : step3 O T with
  | some N =>
    have hout₂' : FL = 1 ∧ PermListAt w y₂.mem PN N F₂ := by
      rw [← hFL, ← hPN, ← hF₂]; rw [h3] at hout₂; exact hout₂
    obtain ⟨hFL1, hN⟩ := hout₂'
    wram_exec [hFL, hPN, hF₂, hFL1, y₂one]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact m₂ a ha,
      fun q hq => ?_⟩
    · wram_simp
      exact ⟨rfl, hN⟩
    · have e1 : q ≠ tag := Fin.ne_of_val_ne (by simp; omega)
      have e2 : q ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have e3 : q ≠ fl := Fin.ne_of_val_ne (by simp; omega)
      have e4 : q ≠ pN := Fin.ne_of_val_ne (by simp; omega)
      have e5 : q ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      exact r₂ q (by omega)
  | none =>
    have hFL0 : FL = 0 := by rw [← hFL]; rw [h3] at hout₂; exact hout₂
    wram_exec [hFL, hPN, hF₂, hFL0, y₂one]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have k₃ : ∀ q : Fin (24 + KR C S3 S4 S5 S6), q.val < 7 → y₃.regs q = x.regs q := by
      intro q hq
      have e3 : q ≠ fl := Fin.ne_of_val_ne (by simp; omega)
      have e4 : q ≠ pN := Fin.ne_of_val_ne (by simp; omega)
      have e5 : q ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      rw [← r₂ q (by omega)]
      subst hy₃; wram_simp
    have hE : Entry w h T PT F₂ y₃ :=
      ⟨(k₃ pT (by simp)).trans hpT, (k₃ nn (by simp)).trans hnn, (k₃ thr (by simp)).trans hthr,
        (k₃ beta (by simp)).trans hbeta, (k₃ half (by simp)).trans hhalf,
        (k₃ one (by simp)).trans hone, (k₃ zero (by simp)).trans hzero,
        by subst hy₃; wram_simp [hF₂], by rw [em₃]; exact (hT.mono_mem m₂).mono hlo₂'⟩
    obtain ⟨z, hz, hzout, hzlo, hzhi, hzmem, hzk⟩ :=
      part4_exec C S3 S4 S5 S6 hw y₃ hE (hfit.of_le (by omega))
    refine WP.of_execWithin hz ⟨by omega, hzout, by omega, by omega, fun a ha => ?_,
      fun q hq => ?_⟩
    · rw [hzmem a (by omega), em₃, m₂ a ha]
    · rw [hzk q hq, k₃ q hq]

theorem two_ne_nn {M : ℕ} : (two : Fin (24 + M)) ≠ nn := Fin.ne_of_val_ne (by simp)

set_option maxHeartbeats 16000000 in
/-- **Steps 2–7 on the word RAM.** With generators `T` (`PermListAt`, degree `k` in `nn`) at `pT`
below the frontier `f`, the threshold `h` in `thr`, `radix w` and `w / 2` in `beta`, `half`, the
program computes `pnsRest O h T` (`RoundOutAt`) within `time C S3 S4 S5 S6 k |T|` instructions, in
the shape of `PnsRestCode.exec`. -/
theorem exec {w : ℕ} (x : Data (24 + KR C S3 S4 S5 S6)) {k f h : ℕ}
    {T : List (Equiv.Perm (Fin k))} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hnn : x.regs nn = k)
    (hthr : x.regs thr = h) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + time C S3 S4 S5 S6 k T.length)) :
    CitedRun w (code C S3 S4 S5 S6) x frontier [pT, nn, thr, beta, half] f
      (time C S3 S4 S5 S6 k T.length) fun y =>
      RoundOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (pnsRest O h T)
        (y.regs frontier) := by
  have htime : time C S3 S4 S5 S6 k T.length = 4 * k * k + OrderW.time C k T.length +
      OrderW.alloc C k T.length + time3 S3 S4 S5 S6 k T.length + 40 := rfl
  rw [htime] at hfit ⊢
  have f0 : Fits w 2 := hfit.of_le (by omega)
  obtain ⟨PT, hPT⟩ : ∃ v, x.regs pT = v := ⟨_, rfl⟩
  rw [hPT] at hT
  unfold CitedRun code
  refine WP.exists_execWithin ?_
  by_cases hk2 : 2 ≤ k
  · have hi := gB_injective (le_KR_o C S3 S4 S5 S6)
    have hkr : k < radix w := pnsw_lt_radix_of_fits (hfit.of_le (by omega))
    have lne : ∀ i j : Fin (96 + OrderW.bk C), i.val ≠ j.val →
        oB C S3 S4 S5 S6 i ≠ oB C S3 S4 S5 S6 j := fun i j hij e => hij (congrArg Fin.val (hi e))
    have l1 : oS (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oN := lne _ _ (by simp)
    have l2 : oS (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oBeta := lne _ _ (by simp)
    have l3 : oS (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oHalf := lne _ _ (by simp)
    have l4 : oS (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oFr := lne _ _ (by simp)
    have l5 : oN (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oBeta := lne _ _ (by simp)
    have l6 : oN (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oHalf := lne _ _ (by simp)
    have l7 : oN (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oFr := lne _ _ (by simp)
    have l8 : oBeta (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oHalf :=
      lne _ _ (by simp)
    have l9 : oBeta (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oFr := lne _ _ (by simp)
    have l10 : oHalf (C := C) (S3 := S3) (S4 := S4) (S5 := S5) (S6 := S6) ≠ oFr :=
      lne _ _ (by simp)
    have o1 : ∀ j, oB C S3 S4 S5 S6 j ≠ pT := fun j => gB_ne _ j _ (by simp)
    have o2 : ∀ j, oB C S3 S4 S5 S6 j ≠ nn := fun j => gB_ne _ j _ (by simp)
    have o3 : ∀ j, oB C S3 S4 S5 S6 j ≠ beta := fun j => gB_ne _ j _ (by simp)
    have o4 : ∀ j, oB C S3 S4 S5 S6 j ≠ half := fun j => gB_ne _ j _ (by simp)
    have o5 : ∀ j, oB C S3 S4 S5 S6 j ≠ frontier := fun j => gB_ne _ j _ (by simp)
    have o6 : ∀ j, oB C S3 S4 S5 S6 j ≠ two := fun j => gB_ne _ j _ (by simp)
    have hnlt : ¬k < 2 := by omega
    wram_exec [hnn, hnlt, hPT, hbeta, hhalf, hf]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
    have k₁ : ∀ q : Fin (24 + KR C S3 S4 S5 S6), q.val < 24 → q ≠ one → q ≠ zero → q ≠ two →
        y₁.regs q = x.regs q := by
      intro q hq e1 e2 e3
      have : ∀ j, oB C S3 S4 S5 S6 j ≠ q := fun j => gB_ne _ j q hq
      subst hy₁; wram_simp
    have y₁one : y₁.regs one = 1 := by subst hy₁; wram_simp
    have y₁zero : y₁.regs zero = 0 := by subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, hH₂, hlo₂, hbe₂, hhi₂, hmem₂, -, -, -, -, hframe₂⟩ :=
      OrderW.exec_rename C (oB C S3 S4 S5 S6) hi hw y₁ (N := k) (f := f) (S := T)
        (by show y₁.regs oFr = f; subst hy₁; wram_simp [hf])
        (by show y₁.regs oN = k; subst hy₁; wram_simp [hnn])
        (by show y₁.regs oBeta = radix w; subst hy₁; wram_simp [hbeta])
        (by show y₁.regs oHalf = w / 2; subst hy₁; wram_simp [hhalf])
        (by show PermListAt w y₁.mem (y₁.regs oS) T f; rw [em₁]; subst hy₁; wram_simp [hPT]
            exact hT)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    have r₂ : ∀ q : Fin (24 + KR C S3 S4 S5 S6), q.val < 24 → y₂.regs q = y₁.regs q := fun q hq =>
      hframe₂ q fun j => gB_ne _ j q hq
    obtain ⟨PO, hPO⟩ : ∃ v, y₂.regs oRes = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs oFr = v := ⟨_, rfl⟩
    have hH₂' : Holds w y₂.mem PO (PermGroup.order O T) := by rw [← hPO]; exact hH₂
    have hbe₂' : blockEnd w PO (PermGroup.order O T) ≤ F₂ := by rw [← hPO, ← hF₂]; exact hbe₂
    have hlo₂' : f ≤ PO := by rw [← hPO]; exact hlo₂
    have hhi₂' : F₂ ≤ f + OrderW.alloc C k T.length := by rw [← hF₂]; exact hhi₂
    have hbe : PO + 1 ≤ F₂ := by unfold blockEnd at hbe₂'; omega
    have fPO : Fits w (PO + 1) := hfit.of_le (by omega)
    have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have y₂one : y₂.regs one = 1 := (r₂ one (by simp)).trans y₁one
    have y₂zero : y₂.regs zero = 0 := (r₂ zero (by simp)).trans y₁zero
    have y₂nn : y₂.regs nn = k := by rw [r₂ nn (by simp), k₁ nn (by simp) (by simp) (by simp)
      (by simp), hnn]
    have hiff := holds_eq_iff_cells hw hH₂' (by omega) hkr
    have y₂keep : ∀ q : Fin (24 + KR C S3 S4 S5 S6), q.val < 5 → y₂.regs q = x.regs q := by
      intro q hq
      rw [r₂ q (by omega)]
      exact k₁ q (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))
    have hT₂ : PermListAt w y₂.mem PT T F₂ := (hT.mono_mem m₂).mono (by omega)
    have hpns : pnsRest O h T = if PermGroup.order O T = k then .simple else
        match step3 O T with
        | some N => .normal N
        | none => (step4F O h T).toRound ((step5F O h T).toRound
            ((step6F O h T).toRound .simple)) := pnsRest_of_two_le hk2
    by_cases ho : PermGroup.order O T = k
    · obtain ⟨hc1, hc2⟩ := hiff.1 ho
      wram_exec [hPO, hF₂, y₂zero, hc1, y₂one, hc2, y₂nn]
      refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact m₂ a ha,
        fun q hq => ?_⟩
      · rw [hpns, ite_eq_left ho]
        wram_simp
        rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> wram_simp <;>
          exact y₂keep _ (by simp)
    · rw [hpns, ite_eq_right ho]
      have hpart : ∀ y₃ : Data (24 + KR C S3 S4 S5 S6), y₃.mem = y₂.mem → y₃.regs frontier = F₂ →
          (∀ q : Fin (24 + KR C S3 S4 S5 S6), q.val < 7 → y₃.regs q = y₂.regs q) →
          ∃ z, ExecWithin w (part3 C S3 S4 S5 S6) y₃ z (time3 S3 S4 S5 S6 k T.length) ∧
            Exit w y₃ (match step3 O T with
              | some N => .normal N
              | none => (step4F O h T).toRound ((step5F O h T).toRound
                  ((step6F O h T).toRound .simple))) F₂ (time3 S3 S4 S5 S6 k T.length) z := by
        intro y₃ em₃ hfr₃ hk₃
        refine part3_exec C S3 S4 S5 S6 hw y₃ ⟨(hk₃ pT (by simp)).trans
          ((y₂keep pT (by simp)).trans hPT), (hk₃ nn (by simp)).trans ((y₂keep nn (by simp)).trans hnn),
          (hk₃ thr (by simp)).trans ((y₂keep thr (by simp)).trans hthr),
          (hk₃ beta (by simp)).trans ((y₂keep beta (by simp)).trans hbeta),
          (hk₃ half (by simp)).trans ((y₂keep half (by simp)).trans hhalf),
          (hk₃ one (by simp)).trans y₂one, (hk₃ zero (by simp)).trans y₂zero, hfr₃,
          by rw [em₃]; exact hT₂⟩ (hfit.of_le (by omega))
      by_cases hc1 : y₂.mem PO = 1
      · have hc2 : y₂.mem (PO + 1) ≠ k := fun e => ho (hiff.2 ⟨hc1, e⟩)
        wram_exec [hPO, hF₂, y₂zero, hc1, y₂one, hc2, y₂nn]
        refine WP.name fun y₃ hy₃ => ?_
        obtain ⟨z, hz, hzout, hzlo, hzhi, hzmem, hzk⟩ := hpart y₃ (by subst hy₃; rfl)
          (by subst hy₃; wram_simp [hF₂])
          (fun q hq => by
            have e1 : q ≠ pO := Fin.ne_of_val_ne (by simp; omega)
            have e2 : q ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
            have e3 : q ≠ fl := Fin.ne_of_val_ne (by simp; omega)
            have e4 : q ≠ d := Fin.ne_of_val_ne (by simp; omega)
            subst hy₃; wram_simp)
        refine WP.of_execWithin hz ⟨by omega, hzout, by omega, by omega, fun a ha => ?_,
          fun q hq => ?_⟩
        · rw [hzmem a (by omega)]; subst hy₃; exact m₂ a ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> rw [hzk _ (by simp)] <;> subst hy₃ <;>
            wram_simp <;> exact y₂keep _ (by simp)
      · wram_exec [hPO, hF₂, y₂zero, hc1, y₂one]
        refine WP.name fun y₃ hy₃ => ?_
        obtain ⟨z, hz, hzout, hzlo, hzhi, hzmem, hzk⟩ := hpart y₃ (by subst hy₃; rfl)
          (by subst hy₃; wram_simp [hF₂])
          (fun q hq => by
            have e1 : q ≠ pO := Fin.ne_of_val_ne (by simp; omega)
            have e2 : q ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
            have e3 : q ≠ fl := Fin.ne_of_val_ne (by simp; omega)
            have e4 : q ≠ d := Fin.ne_of_val_ne (by simp; omega)
            subst hy₃; wram_simp)
        refine WP.of_execWithin hz ⟨by omega, hzout, by omega, by omega, fun a ha => ?_,
          fun q hq => ?_⟩
        · rw [hzmem a (by omega)]; subst hy₃; exact m₂ a ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> rw [hzk _ (by simp)] <;> subst hy₃ <;>
            wram_simp <;> exact y₂keep _ (by simp)
  · have hlt : k < 2 := by omega
    wram_exec [hnn, hlt]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun q hq => ?_⟩
    · rw [pnsRest_of_lt hk2]
      wram_simp
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-- The bound of Steps 2–7 is monotone. -/
theorem time_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') :
    time C S3 S4 S5 S6 k s ≤ time C S3 S4 S5 S6 k' s' := by
  have h3 := S3.time_mono hk hs
  have h4 := S4.time_mono hk hs
  have h5 := S5.time_mono hk hs
  have h6 := S6.time_mono hk hs
  have ho := OrderW.time_mono (C := C) hk hs
  have ha := OrderW.alloc_mono (C := C) hk hs
  have hkk : 4 * k * k ≤ 4 * k' * k' := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hk) hk
  unfold time time3 time4
  omega

/-- **Steps 2–7 as a `PnsRestCode`**: the program `code C S3 S4 S5 S6` with the contract `exec`. -/
def restCode : PnsRestCode O where
  r := 24 + KR C S3 S4 S5 S6
  code := code C S3 S4 S5 S6
  pT := pT
  nn := nn
  thr := thr
  beta := beta
  half := half
  frontier := frontier
  tag := tag
  deg := deg
  res := res
  roles_nodup := by simp
  time := time C S3 S4 S5 S6
  time_mono := time_mono C S3 S4 S5 S6
  exec := by
    intro w x k f h T hw hbeta hhalf hf hnn hthr hT hfit
    exact exec C S3 S4 S5 S6 x hw hbeta hhalf hf hnn hthr hT hfit

/-- The program of the code of Steps 2–7 reads only `C` and the codes of Steps 3–6. -/
theorem restCode_code : (restCode C S3 S4 S5 S6).code = code C S3 S4 S5 S6 := rfl

end Prog

end PnsRestW

end ShortestVectorLIP.WordRAM.KL90W
