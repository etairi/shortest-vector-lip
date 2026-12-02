import ShortestVectorLIP.WordRAM.SW19.KeysW3

/-!
# [SW19] on the word RAM: the greedy search for least labelings (M9, W2, part 4)

The least labeling `Keys.lexmin O (ρ, S)` and the canonical transversal elements
`Keys.canonRep O S i y` of stage F2 (`Algorithm/SW19/Keys.lean`) are greedy searches along the base
`0, …, N - 1` (`Keys.lexminFrom O S k π₀ = Keys.greedy O S ((List.finRange N).drop k) π₀`): at the
level `i`, the current labeling `π` is multiplied by the transversal element of the orbit point
with the least label (`Keys.greedyStep`, through `Keys.bestEntry`). This file runs the search on
the word RAM, reading the orbits and transversals from the table of the levels (`LevelTabAt`,
`WordRAM/SW19/KeysW3.lean`). It proves no numbered statement of [SW19] or of the paper.

## Programs (oracle-free)

* `BestW` (16 registers: `pp 0, po 1, bi 2, bt 3`): the index `bi` of `Keys.bestEntry π L₀ L` in
  an orbit list `L = L₀ :: L'` (`OrbitListAt`) and the pointer `bt` to its transversal
  permutation; `time n = 12 n + 17` for `|L| = n`; memory unchanged.
* `GreedyW` (40 registers; `PermMul` in the bank `0, …, 11`, `BestW` in `0, …, 15`; `tab 16,
  nn 17, kk 18, pp 19, frontier 20, res 21`): `Keys.lexminFrom O S k π₀` from the table of the
  levels, one `BestW` and one `PermMul` per level `k, …, N - 1`; the result is `π₀` itself or a
  fresh permutation above the initial frontier. `time N k = (N - k) (21 N + 40) + 6`,
  `alloc N k = (N - k) (N + 1)`.
* `FindPtW` (16 registers: `po 0, yy 1, idx 2`): `k + 1` for the entry `k` of an orbit list whose
  point is `y`, and `0` if `y` is not listed; `time n = 10 n + 7`; memory unchanged.

## Main results

* `bestEntry_eq_getD` (Level F, through `BestW.exec`), `greedy_greedySteps_succ`,
  `greedySteps_end`;
* `BestW.exec`, `GreedyW.exec`, `FindPtW.exec` (with `exec_rename`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

/-! ### Level F -/

section LevelF

variable {N : ℕ}

/-- One comparison of the search for the best entry (`Keys.bestEntry`). -/
def bestStep (π : Equiv.Perm (Fin N)) (b x : Fin N × SLP) : Fin N × SLP :=
  if π x.1 < π b.1 then x else b

/-- `Keys.bestEntry` is a fold of `bestStep`. -/
theorem bestEntry_eq_foldl (π : Equiv.Perm (Fin N)) (b : Fin N × SLP) (L : List (Fin N × SLP)) :
    Keys.bestEntry π b L = L.foldl (bestStep π) b :=
  rfl

/-- The first `i - k` levels of the greedy search from level `k`. -/
def greedySteps (N k i : ℕ) : List (Fin N) := ((List.finRange N).drop k).take (i - k)

/-- No level yet. -/
theorem greedySteps_self (N k : ℕ) : greedySteps N k k = [] := by
  simp [greedySteps]

/-- One more level. -/
theorem greedySteps_succ {k i : ℕ} (hki : k ≤ i) (hi : i < N) :
    greedySteps N k (i + 1) = greedySteps N k i ++ [⟨i, hi⟩] := by
  unfold greedySteps
  rw [show i + 1 - k = (i - k) + 1 by omega,
    List.take_succ_eq_append_getElem (by simp; omega)]
  congr 2
  rw [List.getElem_drop]
  ext
  simp
  omega

/-- All levels from `k`. -/
theorem greedySteps_end (k : ℕ) : greedySteps N k N = (List.finRange N).drop k := by
  unfold greedySteps
  exact List.take_of_length_le (by simp)

/-- **One more step of the greedy search.** -/
theorem greedy_greedySteps_succ (O : MembershipOracle) (S : List (Equiv.Perm (Fin N)))
    {k i : ℕ} (hki : k ≤ i) (hi : i < N) (π₀ : Equiv.Perm (Fin N)) :
    Keys.greedy O S (greedySteps N k (i + 1)) π₀ =
      Keys.greedyStep (Keys.levelGens O S i) ⟨i, hi⟩
        (Keys.greedy O S (greedySteps N k i) π₀) := by
  rw [greedySteps_succ hki hi, Keys.greedy, List.foldl_append]
  rfl

/-- The orbit list of a level has at most `N` entries. -/
theorem length_levelOrbit_le (O : MembershipOracle) (S : List (Equiv.Perm (Fin N))) (i : Fin N) :
    (Keys.levelOrbit O S i).length ≤ N := by
  have h := (PermGroup.nodup_orbitTransversal (Keys.levelGens O S i) i).length_le_card
  rwa [List.length_map, Fintype.card_fin] at h

end LevelF

/-! ### `BestW`: the best entry of an orbit list -/

namespace BestW

/-- Input: the address of `π` (preserved). -/
abbrev pp : Fin 16 := 0
/-- Input: the address of the orbit list `L` (preserved). -/
abbrev po : Fin 16 := 1
/-- Output: the index of the best entry. -/
abbrev bi : Fin 16 := 2
/-- Output: the address of the transversal permutation of the best entry. -/
abbrev bt : Fin 16 := 3
/-- The length of `L`. -/
abbrev len : Fin 16 := 4
/-- Loop index. -/
abbrev k : Fin 16 := 5
/-- The label of the best entry. -/
abbrev bv : Fin 16 := 6
/-- The label of the current entry. -/
abbrev v : Fin 16 := 7
/-- The point of the current entry. -/
abbrev pt : Fin 16 := 8
/-- Address scratch. -/
abbrev a : Fin 16 := 9
/-- Constant one. -/
abbrev one : Fin 16 := 10
/-- The address of the first entry of `π`. -/
abbrev p1 : Fin 16 := 11
/-- The address of the first record of `L`. -/
abbrev q1 : Fin 16 := 12

/-- Compare the label of the entry `k` with the best label so far. -/
def body : Code .standard 16 := ram[
  a ← k + k; a ← a + k; a ← q1 + a; pt ← *a; a ← p1 + pt; v ← *a;
  if v < bv then [ bi ← k; bv ← v ] else [ v ← v ];
  k ← k + one ]

/-- All entries. -/
def loop : Code .standard 16 := .loop (.lt k len) body

/-- **The best entry** of the orbit list at `po` under the labeling at `pp`. -/
def program : Code .standard 16 := ram[
  one ← #1; len ← *po; p1 ← pp + one; q1 ← po + one; pt ← *q1; a ← p1 + pt; bv ← *a;
  bi ← #0; k ← #0; ⟪loop⟫;
  a ← bi + bi; a ← a + bi; a ← q1 + a; a ← a + one; a ← a + one; bt ← *a ]

/-- The instruction bound, for `n` entries. -/
def time (n : ℕ) : ℕ := 12 * n + 17

/-- The invariant after the entries before `j`. -/
private def Inv {N : ℕ} (P Q : ℕ) (π : Equiv.Perm (Fin N)) (L : List (Fin N × SLP))
    (L₀ : Fin N × SLP) (m : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  y.regs pp = P ∧ y.regs po = Q ∧ y.regs len = L.length ∧ y.regs one = 1 ∧
    y.regs p1 = P + 1 ∧ y.regs q1 = Q + 1 ∧ y.mem = m ∧ y.regs bi < L.length ∧
    L.getD (y.regs bi) L₀ = (L.take j).foldl (bestStep π) L₀ ∧
    y.regs bv = (π (L.getD (y.regs bi) L₀).1 : ℕ)

private theorem body_step {w N P Q f : ℕ} {π : Equiv.Perm (Fin N)}
    {S : List (Equiv.Perm (Fin N))} {L : List (Fin N × SLP)} {L₀ : Fin N × SLP} {m : ℕ → ℕ}
    (hpp : PermAt w m P π f) (hpo : OrbitListAt w m Q S L f) (hfit : Fits w f) (y : Data 16)
    (hy : Inv P Q π L L₀ m (y.regs k) y) (hlt : y.regs k < L.length) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv P Q π L L₀ m (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hP, hQ, hlen, hone, hp1, hq1, hm, hbi, hfold, hbv⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hfold hlt ⊢
  have hQf := hpo.1
  have hPf := hpp.1
  obtain ⟨hpt, -, -⟩ := hpo.2.2 j hlt
  have hpt' : m (Q + 1 + (j + j + j)) = (L[j].1 : ℕ) := by
    rw [show Q + 1 + (j + j + j) = Q + 1 + 3 * j by omega]; exact hpt
  have hv : m (P + 1 + (L[j].1 : ℕ)) = (π L[j].1 : ℕ) := hpp.2.2 L[j].1
  have hjN := (L[j].1).2
  have f1 : Fits w (j + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + j + j) := hfit.of_le (by omega)
  have f3 : Fits w (Q + 1 + (j + j + j)) := hfit.of_le (by omega)
  have f4 : Fits w (P + 1 + (L[j].1 : ℕ)) := hfit.of_le (by omega)
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  have hstep : (L.take (j + 1)).foldl (bestStep π) L₀ =
      bestStep π ((L.take j).foldl (bestStep π) L₀) L[j] := by
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append]
    rfl
  unfold body
  by_cases hc : (π L[j].1 : ℕ) < (π (L.getD (y.regs bi) L₀).1 : ℕ)
  · wram_exec [hj, hq1, hp1, hm, hpt', hv, hbv, hc, hone]
    refine ⟨⟨by wram_simp [hP], by wram_simp [hQ], by wram_simp [hlen], by wram_simp [hone],
      by wram_simp [hp1], by wram_simp [hq1], by wram_simp [hm], by wram_simp; exact hlt, ?_, ?_⟩,
      by wram_simp [hj]⟩
    · wram_simp
      rw [hstep, ← hfold, bestStep, ite_eq_left (Fin.lt_def.2 hc), List.getD_eq_getElem _ _ hlt]
    · wram_simp
      rw [List.getD_eq_getElem _ _ hlt]
  · wram_exec [hj, hq1, hp1, hm, hpt', hv, hbv, hc, hone]
    refine ⟨⟨by wram_simp [hP], by wram_simp [hQ], by wram_simp [hlen], by wram_simp [hone],
      by wram_simp [hp1], by wram_simp [hq1], by wram_simp [hm], by wram_simp; exact hbi, ?_, ?_⟩,
      by wram_simp [hj]⟩
    · wram_simp
      rw [hstep, ← hfold, bestStep, ite_eq_right (fun h => hc (Fin.lt_def.1 h))]
    · wram_simp [hbv]

/-- **The best entry on the word RAM.** With a labeling `π` at `pp` and an orbit list
`L = L₀ :: L'` at `po` (`OrbitListAt` over `S`) below `f`, and `f` fitting a word, the program sets
`bi` to an index with `L.getD bi L₀ = Keys.bestEntry π L₀ L` and `bt` to the address of the
transversal permutation of that entry, within `12 |L| + 17` instructions. Memory and the
registers `pp`, `po` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {N : ℕ} {π : Equiv.Perm (Fin N)}
    {S : List (Equiv.Perm (Fin N))} {L L' : List (Fin N × SLP)} {L₀ : Fin N × SLP} {f : ℕ}
    (hpp : PermAt w x.mem (x.regs pp) π f) (hpo : OrbitListAt w x.mem (x.regs po) S L f)
    (hL : L = L₀ :: L') (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ y.regs bi < L.length ∧
      L.getD (y.regs bi) L₀ = Keys.bestEntry π L₀ L ∧
      PermAt w x.mem (y.regs bt) (SLP.eval S (Keys.bestEntry π L₀ L).2) f ∧
      y.mem = x.mem ∧ y.regs pp = x.regs pp ∧ y.regs po = x.regs po := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs pp = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs po = v := ⟨_, rfl⟩
  rw [hP] at hpp
  rw [hQ] at hpo
  have hQf := hpo.1
  have hPf := hpp.1
  have hlenL := hpo.2.1
  have hne : 0 < L.length := by rw [hL]; simp
  obtain ⟨hpt0, -, -⟩ := hpo.2.2 0 hne
  have hL0 : L[0] = L₀ := by subst hL; rfl
  have hpt0' : x.mem (Q + 1) = (L₀.1 : ℕ) := by rw [← hL0]; simpa using hpt0
  have hv0 : x.mem (P + 1 + (L₀.1 : ℕ)) = (π L₀.1 : ℕ) := hpp.2.2 L₀.1
  have hN0 := (L₀.1).2
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (P + 1) := hfit.of_le (by omega)
  have f3 : Fits w (Q + 1) := hfit.of_le (by omega)
  have f4 : Fits w (P + 1 + (L₀.1 : ℕ)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hQ, hP, hlenL, hpt0', hv0]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀k : y₀.regs k = 0 := by subst hy₀; wram_simp
  have hI : Inv P Q π L L₀ x.mem (y₀.regs k) y₀ := by
    rw [y₀k]
    subst hy₀
    refine ⟨by wram_simp [hP], by wram_simp [hQ], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, rfl, by wram_simp; exact hne, ?_, ?_⟩
    · wram_simp
      rw [List.take_zero, List.foldl_nil, List.getD_eq_getElem _ _ hne, hL0]
    · wram_simp
      rw [List.getD_eq_getElem _ _ hne, hL0]
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := k) (limit := len) (N := L.length)
    (T := 10) (body := body) (Inv P Q π L L₀ x.mem)
    (fun y hy => hy.2.2.1) (fun y hy hlt => body_step hpp hpo hfit y hy hlt) (by omega) hI
  rw [y₀k, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  obtain ⟨zP, zQ, -, zone, -, zq1, zm, zbi, zfold, -⟩ := hzI
  rw [List.take_length] at zfold
  obtain ⟨b, hb⟩ : ∃ b, z.regs bi = b := ⟨_, rfl⟩
  rw [hb] at zbi zfold
  obtain ⟨-, -, hperm⟩ := hpo.2.2 b zbi
  have hperm' : x.mem (Q + 1 + (b + b + b) + 1 + 1) = x.mem (Q + 3 + 3 * b) := by
    congr 1; omega
  have f5 : Fits w (b + b) := hfit.of_le (by omega)
  have f6 : Fits w (b + b + b) := hfit.of_le (by omega)
  have f7 : Fits w (Q + 1 + (b + b + b)) := hfit.of_le (by omega)
  have f8 : Fits w (Q + 1 + (b + b + b) + 1) := hfit.of_le (by omega)
  have f9 : Fits w (Q + 1 + (b + b + b) + 1 + 1) := hfit.of_le (by omega)
  have hbest : L.getD b L₀ = Keys.bestEntry π L₀ L := by rw [zfold, bestEntry_eq_foldl]
  wram_exec [hb, zq1, zone, zm]
  refine ⟨?_, by wram_simp [hb]; exact zbi, by wram_simp [hb]; exact hbest, ?_,
    by wram_simp [zm], by wram_simp [zP, hP], by wram_simp [zQ, hQ]⟩
  · unfold time; omega
  · wram_simp
    rw [hperm', ← hbest, List.getD_eq_getElem _ _ zbi]
    exact hperm

/-- **The best entry on renamed registers.** `BestW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {π : Equiv.Perm (Fin N)} {S : List (Equiv.Perm (Fin N))} {L L' : List (Fin N × SLP)}
    {L₀ : Fin N × SLP} {f : ℕ} (hpp : PermAt w x.mem (x.regs (g pp)) π f)
    (hpo : OrbitListAt w x.mem (x.regs (g po)) S L f) (hL : L = L₀ :: L') (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧ y.regs (g bi) < L.length ∧
      L.getD (y.regs (g bi)) L₀ = Keys.bestEntry π L₀ L ∧
      PermAt w x.mem (y.regs (g bt)) (SLP.eval S (Keys.bestEntry π L₀ L).2) f ∧
      y.mem = x.mem ∧ y.regs (g pp) = x.regs (g pp) ∧ y.regs (g po) = x.regs (g po) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpp hpo hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end BestW

/-! ### `FindPtW`: the entry of a point in an orbit list -/

namespace FindPtW

/-- Input: the address of the orbit list `L` (preserved). -/
abbrev po : Fin 16 := 0
/-- Input: the point `y` (preserved). -/
abbrev yy : Fin 16 := 1
/-- Output: `k + 1` for the entry `k` of `y`, `0` if `y` is not listed. -/
abbrev idx : Fin 16 := 2
/-- The length of `L`. -/
abbrev len : Fin 16 := 3
/-- Loop index. -/
abbrev k : Fin 16 := 4
/-- The point of the current entry. -/
abbrev pt : Fin 16 := 5
/-- Address scratch. -/
abbrev a : Fin 16 := 6
/-- Constant one. -/
abbrev one : Fin 16 := 7
/-- The address of the first record of `L`. -/
abbrev q1 : Fin 16 := 8

/-- Compare the point of the entry `k` with `y`. -/
def body : Code .standard 16 := ram[
  a ← k + k; a ← a + k; a ← q1 + a; pt ← *a;
  if pt = yy then [ idx ← k + one ] else [ pt ← pt ];
  k ← k + one ]

/-- All entries. -/
def loop : Code .standard 16 := .loop (.lt k len) body

/-- **The entry of the point `yy`** in the orbit list at `po`. -/
def program : Code .standard 16 := ram[
  one ← #1; len ← *po; q1 ← po + one; idx ← #0; k ← #0; ⟪loop⟫ ]

/-- The instruction bound, for `n` entries. -/
def time (n : ℕ) : ℕ := 10 * n + 7

/-- The outcome after the entries before `j`. -/
def Found {N : ℕ} (L : List (Fin N × SLP)) (Y j r : ℕ) : Prop :=
  (r = 0 ∧ ∀ i (hi : i < L.length), i < j → (L[i].1 : ℕ) ≠ Y) ∨
    ∃ i, ∃ hi : i < L.length, i < j ∧ r = i + 1 ∧ (L[i].1 : ℕ) = Y

/-- The invariant after the entries before `j`. -/
private def Inv {N : ℕ} (Q Y : ℕ) (L : List (Fin N × SLP)) (m : ℕ → ℕ) (j : ℕ) (y : Data 16) :
    Prop :=
  y.regs po = Q ∧ y.regs yy = Y ∧ y.regs len = L.length ∧ y.regs one = 1 ∧
    y.regs q1 = Q + 1 ∧ y.mem = m ∧ Found L Y j (y.regs idx)

private theorem body_step {w N Q Y f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (Fin N × SLP)} {m : ℕ → ℕ} (hpo : OrbitListAt w m Q S L f) (hfit : Fits w f)
    (y : Data 16) (hy : Inv Q Y L m (y.regs k) y) (hlt : y.regs k < L.length) :
    ∃ z, ExecWithin w body y z 8 ∧ Inv Q Y L m (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨hQ, hY, hlen, hone, hq1, hm, hfound⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs k = j := ⟨_, rfl⟩
  rw [hj] at hfound hlt ⊢
  have hQf := hpo.1
  obtain ⟨hpt, -, -⟩ := hpo.2.2 j hlt
  have hpt' : m (Q + 1 + (j + j + j)) = (L[j].1 : ℕ) := by
    rw [show Q + 1 + (j + j + j) = Q + 1 + 3 * j by omega]; exact hpt
  have f1 : Fits w (j + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + j + j) := hfit.of_le (by omega)
  have f3 : Fits w (Q + 1 + (j + j + j)) := hfit.of_le (by omega)
  have f5 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hc : (L[j].1 : ℕ) = Y
  · wram_exec [hj, hq1, hm, hpt', hY, hc, hone]
    refine ⟨⟨by wram_simp [hQ], by wram_simp [hY], by wram_simp [hlen], by wram_simp [hone],
      by wram_simp [hq1], by wram_simp [hm], ?_⟩, by wram_simp [hj]⟩
    wram_simp
    exact Or.inr ⟨j, hlt, by omega, rfl, hc⟩
  · wram_exec [hj, hq1, hm, hpt', hY, hc, hone]
    refine ⟨⟨by wram_simp [hQ], by wram_simp [hY], by wram_simp [hlen], by wram_simp [hone],
      by wram_simp [hq1], by wram_simp [hm], ?_⟩, by wram_simp [hj]⟩
    wram_simp
    rcases hfound with ⟨h0, hne⟩ | ⟨i, hi, hij, hr, hiY⟩
    · refine Or.inl ⟨h0, fun i hi hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · exact hne i hi hij
      · exact hc
    · exact Or.inr ⟨i, hi, by omega, hr, hiY⟩

/-- **The entry of a point on the word RAM.** With an orbit list `L` at `po` below `f`, a point
`Y` in `yy` and `f` fitting a word, the program leaves in `idx` either `0`, if no entry has the
point `Y`, or `i + 1` for an entry `i` with the point `Y`, within `10 |L| + 7` instructions. Memory
and the registers `po`, `yy` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (Fin N × SLP)} {f Y : ℕ} (hpo : OrbitListAt w x.mem (x.regs po) S L f)
    (hY : x.regs yy = Y) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ Found L Y L.length (y.regs idx) ∧
      y.mem = x.mem ∧ y.regs po = x.regs po ∧ y.regs yy = Y := by
  obtain ⟨Q, hQ⟩ : ∃ v, x.regs po = v := ⟨_, rfl⟩
  rw [hQ] at hpo
  have hQf := hpo.1
  have hlenL := hpo.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (Q + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hQ, hlenL]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀k : y₀.regs k = 0 := by subst hy₀; wram_simp
  have hI : Inv Q Y L x.mem (y₀.regs k) y₀ := by
    rw [y₀k]
    subst hy₀
    refine ⟨by wram_simp [hQ], by wram_simp [hY], by wram_simp, by wram_simp, by wram_simp, rfl,
      Or.inl ⟨by wram_simp, fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := k) (limit := len) (N := L.length)
    (T := 8) (body := body) (Inv Q Y L x.mem)
    (fun y hy => hy.2.2.1) (fun y hy hlt => body_step hpo hfit y hy hlt) (by omega) hI
  rw [y₀k, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ⟨by unfold time; omega, hzI.2.2.2.2.2.2, hzI.2.2.2.2.2.1,
    by rw [hzI.1, hQ], hzI.2.1⟩

/-- **The entry of a point on renamed registers.** `FindPtW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {S : List (Equiv.Perm (Fin N))} {L : List (Fin N × SLP)} {f Y : ℕ}
    (hpo : OrbitListAt w x.mem (x.regs (g po)) S L f) (hY : x.regs (g yy) = Y)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧ Found L Y L.length (y.regs (g idx)) ∧
      y.mem = x.mem ∧ y.regs (g po) = x.regs (g po) ∧ y.regs (g yy) = Y ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpo hY hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end FindPtW

/-! ### `GreedyW`: the greedy search from a level -/

namespace GreedyW

/-- Bank register: `BestW.pp`. -/
abbrev bPp : Fin 40 := 0
/-- Bank register: `BestW.po`. -/
abbrev bPo : Fin 40 := 1
/-- Bank register: `BestW.bt`. -/
abbrev bBt : Fin 40 := 3
/-- Bank register: `PermMul.pa`. -/
abbrev mPa : Fin 40 := 0
/-- Bank register: `PermMul.pb`. -/
abbrev mPb : Fin 40 := 1
/-- Bank register: `PermMul.frontier`. -/
abbrev mFr : Fin 40 := 2
/-- Bank register: `PermMul.res`. -/
abbrev mRes : Fin 40 := 3
/-- Input: the address of the table of the levels (`LevelTabAt`; preserved). -/
abbrev tab : Fin 40 := 16
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin 40 := 17
/-- Input: the first level `k` (preserved). -/
abbrev kk : Fin 40 := 18
/-- Input: the address of the starting labeling `π₀` (preserved). -/
abbrev pp : Fin 40 := 19
/-- The frontier. -/
abbrev frontier : Fin 40 := 20
/-- Output: the address of the result. -/
abbrev res : Fin 40 := 21
/-- The current level. -/
abbrev i : Fin 40 := 22
/-- The address of the current labeling. -/
abbrev cur : Fin 40 := 23
/-- The address of the orbit list of the current level. -/
abbrev po : Fin 40 := 24
/-- Address scratch. -/
abbrev a : Fin 40 := 25
/-- Constant one. -/
abbrev one : Fin 40 := 26

/-- One level: the best entry (`BestW`), then the product (`PermMul`). -/
def body : Code .standard 40 := ram[
  a ← tab + i; po ← *a; bPp ← cur; bPo ← po;
  ⟪BestW.program.rename (natBank (by norm_num))⟫;
  mPa ← cur; mPb ← bBt; mFr ← frontier;
  ⟪PermMul.program.rename (natBank (by norm_num))⟫;
  cur ← mRes; frontier ← mFr; i ← i + one ]

/-- The levels `k, …, N - 1`. -/
def loop : Code .standard 40 := .loop (.lt i nn) body

/-- **The greedy search** from the level in `kk` and the labeling at `pp`. -/
def program : Code .standard 40 := ram[ one ← #1; i ← kk; cur ← pp; ⟪loop⟫; res ← cur ]

/-- The instruction bound, for degree `N` and the first level `k`. -/
def time (N k : ℕ) : ℕ := (N - k) * (21 * N + 40) + 6

/-- The cells allocated, for degree `N` and the first level `k`. -/
def alloc (N k : ℕ) : ℕ := (N - k) * (N + 1)

/-- `time` is antitone in the first level. -/
theorem time_le_zero (N k : ℕ) : time N k ≤ time N 0 := by
  unfold time
  have : (N - k) * (21 * N + 40) ≤ (N - 0) * (21 * N + 40) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `alloc` is antitone in the first level. -/
theorem alloc_le_zero (N k : ℕ) : alloc N k ≤ alloc N 0 := by
  unfold alloc
  exact Nat.mul_le_mul_right _ (by omega)

/-- A register of the interface is not in the bank of the subroutines. -/
private theorem reg_ne {q : Fin 40} (hq : 16 ≤ q.val) {k : ℕ} (hk : k ≤ 16) (j : Fin k) :
    natBank (k := k) (n := 40) (by omega) j ≠ q :=
  natBank_ne _ (by omega) j

/-- The invariant after the levels `k, …, j - 1`. -/
private structure Inv (w : ℕ) (x₀ : Data 40) (O : MembershipOracle) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (π₀ : Equiv.Perm (Fin N)) (k f Pp j : ℕ) (y : Data 40) :
    Prop where
  keep : ∀ q : Fin 40, 16 ≤ q.val → q ≠ i → q ≠ cur → q ≠ po → q ≠ a → q ≠ frontier →
    y.regs q = x₀.regs q
  k_le : k ≤ j
  perm : PermAt w y.mem (y.regs cur) (Keys.greedy O S (greedySteps N k j) π₀) (y.regs frontier)
  cur_eq : y.regs cur = Pp ∨ f ≤ y.regs cur
  lo : f ≤ y.regs frontier
  hi : y.regs frontier ≤ f + (j - k) * (N + 1)
  mem_lt : ∀ c < f, y.mem c = x₀.mem c

private theorem body_step {w : ℕ} {x₀ : Data 40} {O : MembershipOracle} {N k f Pp T : ℕ}
    {S : List (Equiv.Perm (Fin N))} {π₀ : Equiv.Perm (Fin N)} (htab : x₀.regs tab = T)
    (hone : x₀.regs one = 1) (hT : LevelTabAt w x₀.mem T O S f)
    (hfit : Fits w (f + alloc N k)) (y : Data 40) (hy : Inv w x₀ O S π₀ k f Pp (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z (21 * N + 38) ∧ Inv w x₀ O S π₀ k f Pp (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hkeep, hkj, hperm, -, hlo, hhi, hmem⟩ := hy
  have ytab : y.regs tab = T := by
    rw [hkeep tab (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), htab]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  obtain ⟨Cu, hCu⟩ : ∃ v, y.regs cur = v := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hCu, hF] at hperm
  rw [hF] at hlo hhi
  have hTf := hT.1
  set L := Keys.levelOrbit O S ⟨j, hlt⟩ with hLdef
  have hO : OrbitListAt w y.mem (y.mem (T + j)) (Keys.levelGens O S j) L F := by
    rw [hmem _ (by omega)]
    exact ((hT.2 ⟨j, hlt⟩).mono_mem fun c hc => hmem c hc).mono hlo
  obtain ⟨Po, hPo⟩ : ∃ v, y.mem (T + j) = v := ⟨_, rfl⟩
  rw [hPo] at hO
  obtain ⟨L', hL'⟩ := PermGroup.orbitTransversal_eq_cons (Keys.levelGens O S j) ⟨j, hlt⟩
  have hLlen : L.length ≤ N := length_levelOrbit_le O S ⟨j, hlt⟩
  have hjA : (j - k) * (N + 1) + (N + 1) ≤ (N - k) * (N + 1) := by
    have := Nat.mul_le_mul_right (N + 1) (show j - k + 1 ≤ N - k by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hFf : Fits w F := hfit.of_le (by unfold alloc; omega)
  have f1 : Fits w (T + j) := hfit.of_le (by unfold alloc; omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by unfold alloc; omega)
  have f3 : Fits w (F + PermMul.alloc N) := hfit.of_le (by unfold alloc PermMul.alloc; omega)
  unfold body
  wram_exec [ytab, hj, hPo, hCu]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 40, 16 ≤ q.val → q ≠ a → q ≠ po → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ bPp := fun h => by subst h; simp at hq
    have n₂ : q ≠ bPo := fun h => by subst h; simp at hq
    subst hx₁; wram_simp
  have x₁po : x₁.regs po = Po := by subst hx₁; wram_simp
  wram_call (BestW.exec_rename (natBank (k := 16) (n := 40) (by norm_num)) (natBank_injective _)
      x₁ (π := Keys.greedy O S (greedySteps N k j) π₀) (S := Keys.levelGens O S j) (L := L)
      (L' := L') (L₀ := (⟨j, hlt⟩, [])) (f := F)
      (by show PermAt w x₁.mem (x₁.regs bPp) _ F; rw [em₁]; subst hx₁; wram_simp; exact hperm)
      (by show OrbitListAt w x₁.mem (x₁.regs bPo) _ L F; rw [em₁]; subst hx₁; wram_simp
          exact hO)
      hL' hFf)
    with y₂ ⟨-, -, hbt₂, hm₂, -, -, hout₂⟩
  have hbt₂' : PermAt w x₁.mem (y₂.regs bBt) (SLP.eval (Keys.levelGens O S j)
      (Keys.bestEntry (Keys.greedy O S (greedySteps N k j) π₀) (⟨j, hlt⟩, []) L).2) F := hbt₂
  have k₂ : ∀ q : Fin 40, 16 ≤ q.val → y₂.regs q = x₁.regs q :=
    fun q hq => hout₂ q (reg_ne hq (le_refl 16))
  have y₂cur : y₂.regs cur = Cu := by
    rw [k₂ cur (by decide), g₁ cur (by decide) (by decide) (by decide), hCu]
  have y₂fr : y₂.regs frontier = F := by
    rw [k₂ frontier (by decide), g₁ frontier (by decide) (by decide) (by decide), hF]
  have em₂ : y₂.mem = y.mem := by rw [hm₂, em₁]
  wram_exec [y₂cur, y₂fr]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y.mem := by subst hx₃; rw [← em₂]; rfl
  have g₃ : ∀ q : Fin 40, 16 ≤ q.val → x₃.regs q = y₂.regs q := by
    intro q hq
    have n₁ : q ≠ mPa := fun h => by subst h; simp at hq
    have n₂ : q ≠ mPb := fun h => by subst h; simp at hq
    have n₃ : q ≠ mFr := fun h => by subst h; simp at hq
    subst hx₃; wram_simp
  wram_call (PermMul.exec_rename (natBank (k := 12) (n := 40) (by norm_num)) (natBank_injective _)
      x₃ (σ := Keys.greedy O S (greedySteps N k j) π₀)
      (τ := SLP.eval (Keys.levelGens O S j)
        (Keys.bestEntry (Keys.greedy O S (greedySteps N k j) π₀) (⟨j, hlt⟩, []) L).2) (f := F)
      (by show x₃.regs mFr = F; subst hx₃; wram_simp [y₂fr])
      (by show PermAt w x₃.mem (x₃.regs mPa) _ F; rw [em₃]; subst hx₃; wram_simp [y₂cur]
          exact hperm)
      (by show PermAt w x₃.mem (x₃.regs mPb) _ F; rw [em₃]; subst hx₃; wram_simp
          rw [em₁] at hbt₂'; exact hbt₂')
      f3)
    with y₄ ⟨hres₄, hπ₄, hhi₄, hmem₄, -, -, hout₄⟩
  have hres₄' : y₄.regs mRes = F := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs mFr = v := ⟨_, rfl⟩
  have hπ₄' : PermAt w y₄.mem F (Keys.greedy O S (greedySteps N k (j + 1)) π₀) F₄ := by
    rw [greedy_greedySteps_succ O S hkj hlt, ← hF₄]
    exact hπ₄
  have hhi₄' : F₄ ≤ F + PermMul.alloc N := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ q : Fin 40, 16 ≤ q.val → y₄.regs q = x₃.regs q :=
    fun q hq => hout₄ q (reg_ne hq (by norm_num))
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide), g₃ one (by decide), k₂ one (by decide),
      g₁ one (by decide) (by decide) (by decide), yone]
  have y₄i : y₄.regs i = j := by
    rw [k₄ i (by decide), g₃ i (by decide), k₂ i (by decide),
      g₁ i (by decide) (by decide) (by decide), hj]
  wram_exec [hres₄', hF₄, y₄one, y₄i]
  refine ⟨?_, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ => ?_, by omega, ?_, Or.inr ?_, ?_, ?_, fun c hc => ?_⟩,
    by wram_simp [y₄i]⟩
  · unfold BestW.time PermMul.time
    omega
  · wram_simp
    rw [k₄ q hq, g₃ q hq, k₂ q hq, g₁ q hq h₄ h₃]
    exact hkeep q hq h₁ h₂ h₃ h₄ h₅
  · wram_simp
    exact hπ₄'
  · wram_simp; exact hlo
  · wram_simp; have := hπ₄'.1; omega
  · wram_simp
    unfold PermMul.alloc at hhi₄'
    rw [show j + 1 - k = (j - k) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  · wram_simp
    rw [hmem₄ c (by omega), em₃, hmem c hc]

/-- **The greedy search on the word RAM.** With the table of the levels of `⟨S⟩` at `tab`
(`LevelTabAt`, for the oracle `O`), a labeling `π₀` at `pp`, both below the frontier `f`, `N` in
`nn`, a level `k ≤ N` in `kk` and `f + alloc N k` fitting a word, the program leaves in `res` the
address of `Keys.lexminFrom O S k π₀` (`π₀` itself, or a fresh permutation at or above `f`), within
`time N k` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 40) {O : MembershipOracle} {N k f Pp T : ℕ}
    {S : List (Equiv.Perm (Fin N))} {π₀ : Equiv.Perm (Fin N)} (hf : x.regs frontier = f)
    (htab : x.regs tab = T) (hnn : x.regs nn = N) (hkk : x.regs kk = k) (hpp : x.regs pp = Pp)
    (hT : LevelTabAt w x.mem T O S f) (hπ : PermAt w x.mem Pp π₀ f) (hk : k ≤ N)
    (hfit : Fits w (f + alloc N k)) :
    ∃ y, ExecWithin w program x y (time N k) ∧
      PermAt w y.mem (y.regs res) (Keys.lexminFrom O S k π₀) (y.regs frontier) ∧
      (y.regs res = Pp ∨ f ≤ y.regs res) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc N k ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs tab = T ∧
      y.regs nn = N ∧ y.regs kk = k ∧ y.regs pp = Pp := by
  have hTf := hT.1
  have hπf := hπ.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hkk, hpp]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀i : y₀.regs i = k := by subst hy₀; wram_simp [hkk]
  have y₀tab : y₀.regs tab = T := by subst hy₀; wram_simp [htab]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀nn : y₀.regs nn = N := by subst hy₀; wram_simp [hnn]
  have em₀ : y₀.mem = x.mem := by subst hy₀; rfl
  have hT₀ : LevelTabAt w y₀.mem T O S f := by rw [em₀]; exact hT
  have hI : Inv w y₀ O S π₀ k f Pp (y₀.regs i) y₀ := by
    rw [y₀i]
    refine ⟨fun _ _ _ _ _ _ _ => rfl, le_rfl, ?_, Or.inl (by subst hy₀; wram_simp [hpp]),
      by subst hy₀; wram_simp [hf]; omega, by subst hy₀; wram_simp [hf]; omega, fun _ _ => rfl⟩
    rw [greedySteps_self]
    subst hy₀
    wram_simp [hpp, hf]
    exact hπ
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := i) (limit := nn) (N := N)
    (T := 21 * N + 38) (body := body) (Inv w y₀ O S π₀ k f Pp)
    (fun y hy => by
      rw [hy.keep nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        y₀nn])
    (fun y hy hlt => body_step y₀tab y₀one hT₀ hfit y hy hlt) (by omega) hI
  rw [y₀i] at hz
  refine WP.of_execWithin hz ?_
  obtain ⟨hkeep, -, hperm, hcur, hlo, hhi, hmem⟩ := hzI
  rw [greedySteps_end k] at hperm
  wram_exec
  refine ⟨?_, by wram_simp; exact hperm, by wram_simp; exact hcur, by wram_simp; exact hlo,
    by wram_simp; unfold alloc; exact hhi, fun c hc => by wram_simp; rw [hmem c hc, em₀], ?_,
    ?_, ?_, ?_⟩
  · unfold time
    have e : (N - k) * (21 * N + 38 + 2) = (N - k) * (21 * N + 40) := rfl
    omega
  · wram_simp
    rw [hkeep tab (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀tab]
  · wram_simp
    rw [hkeep nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀nn]
  · wram_simp
    rw [hkeep kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [hkk]
  · wram_simp
    rw [hkeep pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₀; wram_simp [hpp]

/-- **The greedy search on renamed registers.** `GreedyW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (x : Data r)
    {O : MembershipOracle} {N k f Pp T : ℕ} {S : List (Equiv.Perm (Fin N))}
    {π₀ : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f) (htab : x.regs (g tab) = T)
    (hnn : x.regs (g nn) = N) (hkk : x.regs (g kk) = k) (hpp : x.regs (g pp) = Pp)
    (hT : LevelTabAt w x.mem T O S f) (hπ : PermAt w x.mem Pp π₀ f) (hk : k ≤ N)
    (hfit : Fits w (f + alloc N k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N k) ∧
      PermAt w y.mem (y.regs (g res)) (Keys.lexminFrom O S k π₀) (y.regs (g frontier)) ∧
      (y.regs (g res) = Pp ∨ f ≤ y.regs (g res)) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc N k ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g tab) = T ∧ y.regs (g nn) = N ∧ y.regs (g kk) = k ∧ y.regs (g pp) = Pp ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf htab hnn hkk hpp hT hπ hk hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end GreedyW

end ShortestVectorLIP.WordRAM.SW19W
