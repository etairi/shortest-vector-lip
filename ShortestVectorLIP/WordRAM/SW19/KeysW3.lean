import ShortestVectorLIP.WordRAM.SW19.KeysW2
import ShortestVectorLIP.WordRAM.Groups.RadicalRemoval5

/-!
# [SW19] on the word RAM: the levels of the stabilizer chain (M9, W2, part 3)

The key `cosetKey O (ρ, S)` of stage F2 (`Algorithm/SW19/Keys.lean`) is computed from the pointwise
stabilizers `G^{(i)}` of `0, …, i - 1` in `G = ⟨S⟩` (`Keys.levelGens O S i`, the generators of the
stabilizer chain `PermGroup.pstabChain O S (Keys.basePts N i)`) and the orbits of `i` under
`G^{(i)}` with their transversals (`Keys.levelOrbit O S i = PermGroup.orbitTransversal
(Keys.levelGens O S i) i`). This file computes all of them once, on the word RAM, with the existing
routines `RadicalRemovalW.PStabW` (the chain through the first `i` points, exactly
`pstabChain O S (basePts N i)`, for the oracle `O` of the membership code) and
`OrbitTransversalW` (the orbit list with the transversal permutations). It proves no numbered
statement of [SW19] or of the paper.

## Layout

* `LevelTabAt w m T O S f`: the table of the levels: the cell `T + i` (`i < N`) holds a pointer to
  the orbit list of level `i` (`OrbitListAt` of `Keys.levelOrbit O S i` over the generators
  `Keys.levelGens O S i`, with the transversal permutations).

## Program

* `LevelsW C` (`24 + (16 + (110 + OrderW.bk C))` registers; `PStabW C` in the bank `24 + j`,
  `OrbitTransversalW` in the bank `24 + j`; interface `pS 0, nn 1, beta 2, half 3, frontier 4,
  res 5`): the array of the points `0, …, N - 1`; then, for `j < N`, `PStabW` on the first `j`
  points, `OrbitTransversalW` on its generators and the point `j`, and a cell of a linked list
  (written at the frontier, so that no cell is reserved across the oracle calls of `PStabW`);
  finally the table, read off the linked list. Times and cells:
  `time C N s = N (stepTime C N s + 2) + 8 N + 21` with
  `stepTime C N s = PStabW.time C N s N + OrbitTransversalW.time N (N²) + 23`, and
  `alloc C N s = 2 N + N (PStabW.alloc C N s N + OrbitTransversalW.alloc N + 2)`.

## Main results

* `LevelsW.exec`: the table of all levels, exactly, for the oracle of the membership code;
* `RadicalRemovalW.PStabW` monotonicity in the number of points (`pstab_time_mono_np`,
  `pstab_alloc_mono_np`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19 RadicalRemovalW

/-! ### The table of the levels -/

/-- **The table of the levels** of `G = ⟨S⟩` at `T`: the cell `T + i` holds a pointer to the orbit
list of `i` under `G^{(i)}` (`OrbitListAt` of `Keys.levelOrbit O S i` over `Keys.levelGens O S i`,
with the transversal permutations), all below `f`. -/
def LevelTabAt (w : ℕ) (m : ℕ → ℕ) (T : ℕ) (O : MembershipOracle) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (f : ℕ) : Prop :=
  T + N ≤ f ∧ ∀ i : Fin N,
    OrbitListAt w m (m (T + i)) (Keys.levelGens O S i) (Keys.levelOrbit O S i) f

section LevelTabFrame

variable {w : ℕ} {m m' : ℕ → ℕ} {T f : ℕ} {O : MembershipOracle} {N : ℕ}
  {S : List (Equiv.Perm (Fin N))}

/-- **Frame.** The table stays valid when memory below `f` is unchanged. -/
theorem LevelTabAt.mono_mem (h : LevelTabAt w m T O S f) (hm : ∀ a < f, m' a = m a) :
    LevelTabAt w m' T O S f := by
  refine ⟨h.1, fun i => ?_⟩
  rw [hm (T + i) (by have := h.1; have := i.2; omega)]
  exact (h.2 i).mono_mem hm

/-- Raising the bound keeps the table valid. -/
theorem LevelTabAt.mono (h : LevelTabAt w m T O S f) {f' : ℕ} (hf : f ≤ f') :
    LevelTabAt w m T O S f' :=
  ⟨h.1.trans hf, fun i => (h.2 i).mono hf⟩

end LevelTabFrame

/-- **The linked list of the levels** `j - 1, …, 0` at `h`: cells `[→orbit list of level j - 1,
→next]`. -/
def LevelChain (w : ℕ) (m : ℕ → ℕ) (O : MembershipOracle) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (f : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | j + 1, h => h + 1 < f ∧ (∃ hj : j < N,
      OrbitListAt w m (m h) (Keys.levelGens O S j) (Keys.levelOrbit O S ⟨j, hj⟩) f) ∧
      LevelChain w m O S f j (m (h + 1))

/-- **Frame.** The linked list stays valid when memory below `f` is unchanged. -/
theorem LevelChain.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {O : MembershipOracle} {N : ℕ}
    {S : List (Equiv.Perm (Fin N))} {f : ℕ} (hm : ∀ a < f, m' a = m a) :
    ∀ (j h : ℕ), LevelChain w m O S f j h → LevelChain w m' O S f j h
  | 0, _, _ => trivial
  | j + 1, h, ⟨hh, ⟨hj, hO⟩, hc⟩ => by
    refine ⟨hh, ⟨hj, ?_⟩, ?_⟩
    · rw [hm h (by omega)]
      exact hO.mono_mem hm
    · rw [hm (h + 1) hh]
      exact LevelChain.mono_mem hm j _ hc

/-- Raising the bound keeps the linked list valid. -/
theorem LevelChain.mono {w : ℕ} {m : ℕ → ℕ} {O : MembershipOracle} {N : ℕ}
    {S : List (Equiv.Perm (Fin N))} {f f' : ℕ} (hf : f ≤ f') :
    ∀ (j h : ℕ), LevelChain w m O S f j h → LevelChain w m O S f' j h
  | 0, _, _ => trivial
  | j + 1, h, ⟨hh, ⟨hj, hO⟩, hc⟩ => ⟨by omega, ⟨hj, hO.mono hf⟩, LevelChain.mono hf j _ hc⟩

/-! ### Level F: the points of the chain -/

/-- The first `j ≤ N` base points, as words, are `0, …, j - 1`. -/
theorem map_val_basePts {N j : ℕ} (hj : j ≤ N) :
    (Keys.basePts N j).map Fin.val = List.range j := by
  refine List.ext_getElem (by simp [Keys.basePts]; omega) fun k h₁ h₂ => ?_
  simp [Keys.basePts]

/-- The number of the first `j ≤ N` base points. -/
theorem length_basePts {N j : ℕ} (hj : j ≤ N) : (Keys.basePts N j).length = j := by
  simp [Keys.basePts]; omega

/-! ### Monotonicity of `PStabW` in the number of points -/

section PStabMono

variable {O : MembershipOracle}

/-- `PStabW.time` is monotone in the number of points. -/
theorem pstab_time_mono_np (C : MembershipCode O) (N s : ℕ) {np np' : ℕ} (h : np ≤ np') :
    PStabW.time C N s np ≤ PStabW.time C N s np' := by
  unfold PStabW.time PStabW.stepTime
  have hW : PStabW.wordBound N s np ≤ PStabW.wordBound N s np' := by
    unfold PStabW.wordBound
    have := Nat.mul_le_mul_right (N * (N * N) * (3 * (4 * N + 4))) h
    omega
  have h1 := PStabStepW.time_mono C N (le_refl (N * N)) hW
  have : np * (PStabStepW.time C N (N * N) (PStabW.wordBound N s np) + 14 + 2) ≤
      np' * (PStabStepW.time C N (N * N) (PStabW.wordBound N s np') + 14 + 2) :=
    Nat.mul_le_mul h (by omega)
  omega

/-- `PStabW.alloc` is monotone in the number of points. -/
theorem pstab_alloc_mono_np (C : MembershipCode O) (N s : ℕ) {np np' : ℕ} (h : np ≤ np') :
    PStabW.alloc C N s np ≤ PStabW.alloc C N s np' := by
  unfold PStabW.alloc
  have hW : PStabW.wordBound N s np ≤ PStabW.wordBound N s np' := by
    unfold PStabW.wordBound
    have := Nat.mul_le_mul_right (N * (N * N) * (3 * (4 * N + 4))) h
    omega
  have h1 := PStabStepW.alloc_mono C N (le_refl (N * N)) hW
  have : np * PStabStepW.alloc C N (N * N) (PStabW.wordBound N s np) ≤
      np' * PStabStepW.alloc C N (N * N) (PStabW.wordBound N s np') := Nat.mul_le_mul h h1
  omega

/-- `OrbitTransversalW.time` is monotone in the number of generators. -/
theorem orbit_time_mono (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    OrbitTransversalW.time N s ≤ OrbitTransversalW.time N s' := by
  unfold OrbitTransversalW.time
  have : N * s * (49 * N + 111) ≤ N * s' * (49 * N + 111) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  omega

end PStabMono

/-! ### `LevelsW`: all levels -/

namespace LevelsW

variable {O : MembershipOracle}

/-- The number of registers. -/
abbrev rL (C : MembershipCode O) : ℕ := 24 + (16 + (110 + OrderW.bk C))

/-- The bank of `PStabW C`: register `j` is register `24 + j`. -/
def pbank (C : MembershipCode O) : Fin (16 + (110 + OrderW.bk C)) → Fin (rL C) :=
  Fin.natAdd 24

/-- The bank of `PStabW C` is injective. -/
theorem pbank_injective (C : MembershipCode O) : (pbank C).Injective :=
  Fin.natAdd_injective _ 24

/-- The bank of `OrbitTransversalW`: register `j` is register `24 + j`. -/
def obank (C : MembershipCode O) (j : Fin 47) : Fin (rL C) :=
  ⟨24 + j.val, by have := j.2; unfold rL; omega⟩

/-- The bank of `OrbitTransversalW` is injective. -/
theorem obank_injective (C : MembershipCode O) : (obank C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [obank] at this
  exact Fin.ext (by omega)

/-- The banks avoid the own registers. -/
theorem pbank_ne (C : MembershipCode O) (j : Fin (16 + (110 + OrderW.bk C))) (i : Fin (rL C))
    (hi : i.val < 24) : pbank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [pbank, Fin.natAdd] at this
  omega

/-- The banks avoid the own registers. -/
theorem obank_ne (C : MembershipCode O) (j : Fin 47) (i : Fin (rL C)) (hi : i.val < 24) :
    obank C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [obank] at this
  omega

section Regs

variable {C : MembershipCode O}

/-- Input: the generators `S` (`PermListAt`; preserved). -/
abbrev pS : Fin (rL C) := ⟨0, by unfold rL; omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (rL C) := ⟨1, by unfold rL; omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (rL C) := ⟨2, by unfold rL; omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (rL C) := ⟨3, by unfold rL; omega⟩
/-- The frontier. -/
abbrev frontier : Fin (rL C) := ⟨4, by unfold rL; omega⟩
/-- Output: the address of the table. -/
abbrev res : Fin (rL C) := ⟨5, by unfold rL; omega⟩
/-- The address of the array of points. -/
abbrev pts : Fin (rL C) := ⟨6, by unfold rL; omega⟩
/-- Loop index. -/
abbrev j : Fin (rL C) := ⟨7, by unfold rL; omega⟩
/-- The head of the linked list. -/
abbrev head : Fin (rL C) := ⟨8, by unfold rL; omega⟩
/-- Address scratch. -/
abbrev a : Fin (rL C) := ⟨9, by unfold rL; omega⟩
/-- Value scratch. -/
abbrev v : Fin (rL C) := ⟨10, by unfold rL; omega⟩
/-- The countdown of the table. -/
abbrev t : Fin (rL C) := ⟨11, by unfold rL; omega⟩
/-- Constant one. -/
abbrev one : Fin (rL C) := ⟨12, by unfold rL; omega⟩
/-- Constant two. -/
abbrev two : Fin (rL C) := ⟨13, by unfold rL; omega⟩
/-- Constant zero. -/
abbrev zero : Fin (rL C) := ⟨14, by unfold rL; omega⟩
/-- The generators of the current level. -/
abbrev g : Fin (rL C) := ⟨15, by unfold rL; omega⟩
/-- The orbit list of the current level. -/
abbrev ol : Fin (rL C) := ⟨16, by unfold rL; omega⟩
/-- Bank register `PStabW.pS`. -/
abbrev bpS : Fin (rL C) := ⟨24, by unfold rL; omega⟩
/-- Bank register `PStabW.nn`. -/
abbrev bnn : Fin (rL C) := ⟨25, by unfold rL; omega⟩
/-- Bank register `PStabW.beta`. -/
abbrev bbeta : Fin (rL C) := ⟨26, by unfold rL; omega⟩
/-- Bank register `PStabW.half`. -/
abbrev bhalf : Fin (rL C) := ⟨27, by unfold rL; omega⟩
/-- Bank register `PStabW.frontier`. -/
abbrev bfr : Fin (rL C) := ⟨28, by unfold rL; omega⟩
/-- Bank register `PStabW.res`. -/
abbrev bres : Fin (rL C) := ⟨29, by unfold rL; omega⟩
/-- Bank register `PStabW.pts`. -/
abbrev bpts : Fin (rL C) := ⟨30, by unfold rL; omega⟩
/-- Bank register `PStabW.np`. -/
abbrev bnp : Fin (rL C) := ⟨31, by unfold rL; omega⟩
/-- Bank register `OrbitTransversalW.pg`. -/
abbrev opg : Fin (rL C) := ⟨44, by unfold rL; omega⟩
/-- Bank register `OrbitTransversalW.nn`. -/
abbrev onn : Fin (rL C) := ⟨45, by unfold rL; omega⟩
/-- Bank register `OrbitTransversalW.bp`. -/
abbrev obp : Fin (rL C) := ⟨46, by unfold rL; omega⟩
/-- Bank register `OrbitTransversalW.frontier`. -/
abbrev ofr : Fin (rL C) := ⟨47, by unfold rL; omega⟩
/-- Bank register `OrbitTransversalW.res`. -/
abbrev ores : Fin (rL C) := ⟨48, by unfold rL; omega⟩

end Regs

/-- Write the point `j` at `pts + j`. -/
def ptsBody (C : MembershipCode O) : Code .standard (rL C) := ram[
  a ← pts + j; *a ← j; j ← j + one ]

/-- The array of the points `0, …, N - 1`. -/
def ptsLoop (C : MembershipCode O) : Code .standard (rL C) := .loop (.lt j nn) (ptsBody C)

/-- One level: the chain through the first `j` points (`PStabW`), the orbit of `j` under its
generators (`OrbitTransversalW`), and a cell of the linked list. -/
def stepBody (C : MembershipCode O) : Code .standard (rL C) := ram[
  bpS ← pS; bnn ← nn; bbeta ← beta; bhalf ← half; bfr ← frontier; bpts ← pts; bnp ← j;
  ⟪(PStabW.program C).rename (pbank C)⟫;
  frontier ← bfr; a ← bres + one; g ← *a;
  opg ← g; onn ← nn; obp ← j; ofr ← frontier;
  ⟪OrbitTransversalW.program.rename (obank C)⟫;
  frontier ← ofr; ol ← ores;
  a ← frontier; *a ← ol; a ← a + one; *a ← head; head ← frontier; frontier ← frontier + two;
  j ← j + one ]

/-- All levels. -/
def stepLoop (C : MembershipCode O) : Code .standard (rL C) := .loop (.lt j nn) (stepBody C)

/-- Move one level from the linked list to the table. -/
def tabBody (C : MembershipCode O) : Code .standard (rL C) := ram[
  t ← t - one; a ← res + t; v ← *head; *a ← v; a ← head + one; head ← *a ]

/-- The table. -/
def tabLoop (C : MembershipCode O) : Code .standard (rL C) := .loop (.lt zero t) (tabBody C)

/-- **All levels of the stabilizer chain**, with the orbits and transversals. -/
def program (C : MembershipCode O) : Code .standard (rL C) := ram[
  one ← #1; two ← #2; zero ← #0; pts ← frontier; j ← #0; ⟪ptsLoop C⟫;
  frontier ← pts + nn; head ← #0; j ← #0; ⟪stepLoop C⟫;
  res ← frontier; frontier ← frontier + nn; t ← nn; ⟪tabLoop C⟫ ]

/-- The instruction bound of one level. -/
def stepTime (C : MembershipCode O) (N s : ℕ) : ℕ :=
  PStabW.time C N s N + OrbitTransversalW.time N (N * N) + 23

/-- The cells of one level. -/
def stepAlloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  PStabW.alloc C N s N + OrbitTransversalW.alloc N + 2

/-- **The instruction bound** for degree `N` and `s` generators. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ := N * (stepTime C N s + 2) + 13 * N + 21

/-- **The cells allocated** for degree `N` and `s` generators. -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ := 2 * N + N * stepAlloc C N s

/-- `stepTime` bounds the time of every level. -/
theorem stepTime_ge (C : MembershipCode O) {N s k ns : ℕ} (hk : k ≤ N) (hns : ns ≤ N * N) :
    PStabW.time C N s k + OrbitTransversalW.time N ns + 23 ≤ stepTime C N s := by
  unfold stepTime
  have := pstab_time_mono_np C N s hk
  have := orbit_time_mono N hns
  omega

/-! #### The array of points -/

/-- The invariant of the points loop after `k` points. -/
private def PtsInv (C : MembershipCode O) (x₀ : Data (rL C)) (P k : ℕ) (y : Data (rL C)) :
    Prop :=
  (∀ q : Fin (rL C), q ≠ j → q ≠ a → y.regs q = x₀.regs q) ∧
    (∀ c, ¬(P ≤ c ∧ c < P + k) → y.mem c = x₀.mem c) ∧ ∀ c < k, y.mem (P + c) = c

private theorem ptsBody_step (C : MembershipCode O) {w : ℕ} {x₀ : Data (rL C)} {P N : ℕ}
    (hP : x₀.regs pts = P) (hone : x₀.regs one = 1) (hfit : Fits w (P + N)) (y : Data (rL C))
    (hy : PtsInv C x₀ P (y.regs j) y) (hlt : y.regs j < N) :
    ∃ z, ExecWithin w (ptsBody C) y z 3 ∧ PtsInv C x₀ P (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hkeep, hout, hin⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hout hin hlt ⊢
  have yP : y.regs pts = P := by rw [hkeep pts (by simp) (by simp), hP]
  have yone : y.regs one = 1 := by rw [hkeep one (by simp) (by simp), hone]
  have f1 : Fits w (P + k) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  obtain ⟨hin', hout'⟩ := prefix_write_step (e := fun c => c) hin hout rfl
  unfold ptsBody
  wram_exec [yP, hk, yone]
  refine ⟨⟨fun q h₁ h₂ => ?_, fun c hc => ?_, fun c hc => ?_⟩, by wram_simp [hk]⟩
  · wram_simp
    exact hkeep q h₁ h₂
  · wram_simp
    exact hout c (by omega)
  · wram_simp
    exact hin' c hc

/-! #### One level -/

/-- The invariant of the levels loop after `k` levels. -/
private structure MainInv (C : MembershipCode O) (w : ℕ) (x₁ : Data (rL C)) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (F₀ k : ℕ) (y : Data (rL C)) : Prop where
  keep : ∀ q : Fin (rL C), q.val < 24 → q ≠ j → q ≠ head → q ≠ a → q ≠ v → q ≠ g → q ≠ ol →
    q ≠ frontier → y.regs q = x₁.regs q
  j_eq : y.regs j = k
  k_le : k ≤ N
  lo : F₀ ≤ y.regs frontier
  hi : y.regs frontier ≤ F₀ + k * stepAlloc C N S.length
  mem_lt : ∀ c < F₀, y.mem c = x₁.mem c
  chain : LevelChain w y.mem O S (y.regs frontier) k (y.regs head)

set_option maxHeartbeats 1600000 in
private theorem stepBody_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x₁ : Data (rL C)}
    {N f PS : ℕ} {S : List (Equiv.Perm (Fin N))} (hpS : x₁.regs pS = PS) (hnn : x₁.regs nn = N)
    (hbeta : x₁.regs beta = radix w) (hhalf : x₁.regs half = w / 2) (hpts : x₁.regs pts = f)
    (hone : x₁.regs one = 1) (htwo : x₁.regs two = 2)
    (hS : PermListAt w x₁.mem PS S f) (hptsm : ∀ c < N, x₁.mem (f + c) = c)
    (hfit : Fits w (f + alloc C N S.length)) (y : Data (rL C))
    (hy : MainInv C w x₁ S (f + N) (y.regs j) y) (hlt : y.regs j < N) :
    ∃ z, ExecWithin w (stepBody C) y z (stepTime C N S.length) ∧
      MainInv C w x₁ S (f + N) (y.regs j + 1) z ∧ z.regs j = y.regs j + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, -, hkle, hlo, hhi, hmem, hchain⟩ := hy
  have kp : ∀ q : Fin (rL C), q.val < 24 → q ≠ j → q ≠ head → q ≠ a → q ≠ v → q ≠ g → q ≠ ol →
      q ≠ frontier → y.regs q = x₁.regs q := hkeep
  have ypS : y.regs pS = PS := by
    rw [kp pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpS]
  have ynn : y.regs nn = N := by
    rw [kp nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hnn]
  have ybeta : y.regs beta = radix w := by
    rw [kp beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hbeta]
  have yhalf : y.regs half = w / 2 := by
    rw [kp half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hhalf]
  have ypts : y.regs pts = f := by
    rw [kp pts (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hpts]
  have yone : y.regs one = 1 := by
    rw [kp one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hone]
  have ytwo : y.regs two = 2 := by
    rw [kp two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      htwo]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ v, y.regs head = v := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  rw [hF, hH] at hchain
  -- sizes
  have hsA : k * stepAlloc C N S.length + stepAlloc C N S.length ≤ N * stepAlloc C N S.length := by
    have := Nat.mul_le_mul_right (stepAlloc C N S.length) hlt
    rw [Nat.succ_mul] at this
    exact this
  have hPA := pstab_alloc_mono_np C N S.length hkle
  have hal : f + N + N * stepAlloc C N S.length ≤ f + alloc C N S.length := by
    unfold alloc; omega
  -- inputs of `PStabW`
  have hSF : PermListAt w y.mem PS S F :=
    (hS.mono_mem fun c hc => hmem c (by omega)).mono (by omega)
  have hPF : WordsAt y.mem f ((Keys.basePts N k).map Fin.val) F := by
    rw [map_val_basePts hkle]
    refine ⟨by simp; omega, fun c hc => ?_⟩
    simp only [List.length_range] at hc
    rw [hmem _ (by omega), hptsm c (by omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_range]
  have hsAe : stepAlloc C N S.length =
      PStabW.alloc C N S.length N + OrbitTransversalW.alloc N + 2 := rfl
  have f1 : Fits w (F + PStabW.alloc C N S.length (Keys.basePts N k).length) := by
    rw [length_basePts hkle]
    refine hfit.of_le ?_
    omega
  unfold stepBody
  wram_exec [ypS, ynn, ybeta, yhalf, hF, ypts, hk]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ q : Fin (rL C), q.val < 24 → y₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ bpS := Fin.ne_of_val_ne (by show q.val ≠ 24; omega)
    have n₂ : q ≠ bnn := Fin.ne_of_val_ne (by show q.val ≠ 25; omega)
    have n₃ : q ≠ bbeta := Fin.ne_of_val_ne (by show q.val ≠ 26; omega)
    have n₄ : q ≠ bhalf := Fin.ne_of_val_ne (by show q.val ≠ 27; omega)
    have n₅ : q ≠ bfr := Fin.ne_of_val_ne (by show q.val ≠ 28; omega)
    have n₆ : q ≠ bpts := Fin.ne_of_val_ne (by show q.val ≠ 30; omega)
    have n₇ : q ≠ bnp := Fin.ne_of_val_ne (by show q.val ≠ 31; omega)
    subst hy₁; wram_simp
  wram_call (PStabW.exec C hw (y₁.comap (pbank C)) (N := N) (f := F) (P := f) (S := S)
      (βs := Keys.basePts N k)
      (by show y₁.regs bfr = F; subst hy₁; wram_simp)
      (by show y₁.regs bnn = N; subst hy₁; wram_simp)
      (by show y₁.regs bbeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs bhalf = w / 2; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs bpS) S F; rw [em₁]; subst hy₁; wram_simp; exact hSF)
      (by show y₁.regs bpts = f; subst hy₁; wram_simp)
      (by show y₁.regs bnp = (Keys.basePts N k).length; rw [length_basePts hkle]; subst hy₁
          wram_simp)
      (by show WordsAt y₁.mem f _ F; rw [em₁]; exact hPF) f1)
    renamed (pbank_injective C) with y₂ ⟨⟨hst₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hR⟩ : ∃ v, y₂.regs bres = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs bfr = v := ⟨_, rfl⟩
  have hst₂' : StabChainAt w y₂.mem R (PermGroup.pstabChain O S (Keys.basePts N k)) F₂ := by
    rw [← hR, ← hF₂]; exact hst₂
  have hlo₂' : F ≤ R := by rw [← hR]; exact hlo₂
  have hhi₂' : F₂ ≤ F + PStabW.alloc C N S.length (Keys.basePts N k).length := by
    rw [← hF₂]; exact hhi₂
  rw [length_basePts hkle] at hhi₂'
  have k₂ : ∀ q : Fin (rL C), q.val < 24 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun r => pbank_ne C r q hq
  obtain ⟨hRF, -, hgens, -, -⟩ := hst₂'
  obtain ⟨G, hG⟩ : ∃ v, y₂.mem (R + 1) = v := ⟨_, rfl⟩
  rw [hG] at hgens
  have hgens' : PermListAt w y₂.mem G (Keys.levelGens O S k) F₂ := hgens
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), g₁ one (by simp), yone]
  have y₂nn : y₂.regs nn = N := by rw [k₂ nn (by simp), g₁ nn (by simp), ynn]
  have y₂j : y₂.regs j = k := by rw [k₂ j (by simp), g₁ j (by simp), hk]
  have hgensN : (Keys.levelGens O S k).length ≤ N * N := Keys.length_levelGens_le O S k
  have f2 : Fits w (R + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F₂ + OrbitTransversalW.alloc N) := hfit.of_le (by omega)
  wram_exec [hF₂, hR, y₂one, hG, y₂nn, y₂j]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ q : Fin (rL C), q.val < 24 → q ≠ frontier → q ≠ a → q ≠ g →
      y₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ opg := Fin.ne_of_val_ne (by show q.val ≠ 44; omega)
    have n₂ : q ≠ onn := Fin.ne_of_val_ne (by show q.val ≠ 45; omega)
    have n₃ : q ≠ obp := Fin.ne_of_val_ne (by show q.val ≠ 46; omega)
    have n₄ : q ≠ ofr := Fin.ne_of_val_ne (by show q.val ≠ 47; omega)
    subst hy₃; wram_simp
  wram_call (OrbitTransversalW.exec_rename (obank C) (obank_injective C) y₃ (N := N)
      (S := Keys.levelGens O S k) (β := ⟨k, hlt⟩) (f := F₂)
      (by show y₃.regs ofr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs onn = N; subst hy₃; wram_simp)
      (by show y₃.regs obp = k; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs opg) _ F₂; rw [em₃]; subst hy₃; wram_simp
          exact hgens')
      f3)
    with y₄ ⟨hres₄, hol₄, -, -, hhi₄, hmem₄, -, -, -, hout₄⟩
  have hres₄' : y₄.regs ores = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs ofr = v := ⟨_, rfl⟩
  have hol₄' : OrbitListAt w y₄.mem F₂ (Keys.levelGens O S k) (Keys.levelOrbit O S ⟨k, hlt⟩)
      F₄ := by rw [← hF₄]; exact hol₄
  have hhi₄' : F₄ ≤ F₂ + OrbitTransversalW.alloc N := by rw [← hF₄]; exact hhi₄
  have hF₂₄ : F₂ ≤ F₄ := by have := hol₄'.1; omega
  have k₄ : ∀ q : Fin (rL C), q.val < 24 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun r => obank_ne C r q hq
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp), y₂one]
  have y₄two : y₄.regs two = 2 := by
    rw [k₄ two (by simp), g₃ two (by simp) (by simp) (by simp) (by simp), k₂ two (by simp),
      g₁ two (by simp), ytwo]
  have y₄head : y₄.regs head = H := by
    rw [k₄ head (by simp), g₃ head (by simp) (by simp) (by simp) (by simp), k₂ head (by simp),
      g₁ head (by simp), hH]
  have y₄j : y₄.regs j = k := by
    rw [k₄ j (by simp), g₃ j (by simp) (by simp) (by simp) (by simp), y₂j]
  have f4 : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have f5 : Fits w (F₄ + 2) := hfit.of_le (by omega)
  have f6 : Fits w (k + 1) := hfit.of_le (by unfold alloc; omega)
  -- memory below `F` is unchanged by the two calls
  have hmF : ∀ c < F, y₄.mem c = y.mem c := by
    intro c hc
    rw [hmem₄ c (by omega), em₃, hmem₂ c hc, em₁]
  have hST := stepTime_ge C (s := S.length) hkle hgensN
  wram_exec [hF₄, hres₄', y₄one, y₄two, y₄head, y₄j]
  refine ⟨?_, ⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp [y₄j], by omega, ?_, ?_,
    fun c hc => ?_, ?_⟩, by wram_simp [y₄j]⟩
  · rw [length_basePts hkle]
    omega
  · wram_simp
    rw [k₄ q hq, g₃ q hq h₇ h₃ h₅, k₂ q hq, g₁ q hq, kp q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  · wram_simp; omega
  · wram_simp
    rw [Nat.succ_mul]
    omega
  · wram_simp
    rw [hmF c (by omega), hmem c hc]
  · wram_simp
    refine ⟨by omega, ⟨hlt, ?_⟩, ?_⟩
    · rw [show Function.update (Function.update y₄.mem F₄ F₂) (F₄ + 1) H F₄ = F₂ by
        rw [Function.update_of_ne (by omega), Function.update_self]]
      exact (hol₄'.mono_mem fun c hc => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).mono (by omega)
    · rw [Function.update_self]
      refine LevelChain.mono (f := F) (f' := F₄ + 2) (by omega) k H ?_
      refine LevelChain.mono_mem (m := y.mem) (f := F) (fun c hc => ?_) k H hchain
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmF c hc]

/-! #### The table -/

/-- The invariant of the table loop after `r` levels. -/
private def TabInv (C : MembershipCode O) (w : ℕ) (x₂ : Data (rL C)) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (T : ℕ) (y : Data (rL C)) : Prop :=
  (∀ q : Fin (rL C), q.val < 24 → q ≠ t → q ≠ a → q ≠ v → q ≠ head → y.regs q = x₂.regs q) ∧
    y.regs t ≤ N ∧ LevelChain w y.mem O S T (y.regs t) (y.regs head) ∧
    (∀ c < T, y.mem c = x₂.mem c) ∧
    ∀ i (_ : y.regs t ≤ i) (hi₂ : i < N),
      OrbitListAt w y.mem (y.mem (T + i)) (Keys.levelGens O S i) (Keys.levelOrbit O S ⟨i, hi₂⟩) T

private theorem tabBody_step (C : MembershipCode O) {w : ℕ} {x₂ : Data (rL C)} {N T : ℕ}
    {S : List (Equiv.Perm (Fin N))} (hres : x₂.regs res = T) (hone : x₂.regs one = 1)
    (hzero : x₂.regs zero = 0) (hfit : Fits w (T + N)) (y : Data (rL C))
    (hy : TabInv C w x₂ S T y) (hc : (Cond.lt zero t).Holds y) :
    ∃ z, ExecWithin w (tabBody C) y z 6 ∧ TabInv C w x₂ S T z ∧ z.regs t < y.regs t := by
  obtain ⟨hkeep, htN, hchain, hlow, hcells⟩ := hy
  have yres : y.regs res = T := by
    rw [hkeep res (by simp) (by simp) (by simp) (by simp) (by simp), hres]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have yzero : y.regs zero = 0 := by
    rw [hkeep zero (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
  obtain ⟨u, hu⟩ : ∃ u, y.regs t = u + 1 := ⟨y.regs t - 1, by
    simp only [Cond.holds_lt, yzero] at hc; omega⟩
  rw [hu] at hchain htN hcells
  obtain ⟨H, hH⟩ : ∃ v, y.regs head = v := ⟨_, rfl⟩
  rw [hH] at hchain
  obtain ⟨hHT, ⟨hu', hol⟩, hrest⟩ := hchain
  obtain ⟨V, hV⟩ : ∃ v, y.mem H = v := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ v, y.mem (H + 1) = v := ⟨_, rfl⟩
  rw [hV] at hol
  rw [hH'] at hrest
  have f1 : Fits w (T + u) := hfit.of_le (by omega)
  have f2 : Fits w (H + 1) := hfit.of_le (by omega)
  unfold tabBody
  wram_exec [hu, yone, yres, hH, hV, hH']
  have hmw : ∀ c < T, (Function.update y.mem (T + u) V) c = y.mem c := fun c hc => by
    rw [Function.update_of_ne (by omega)]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp; omega, ?_, fun c hc => ?_,
    fun i hi₁ hi₂ => ?_⟩, by wram_simp [hu]; omega⟩
  · wram_simp
    exact hkeep q hq h₁ h₂ h₃ h₄
  · wram_simp
    exact LevelChain.mono_mem (fun c hc => hmw c hc) u H' hrest
  · wram_simp
    exact hlow c hc
  · wram_simp at hi₁ ⊢
    rcases Nat.lt_or_ge i (u + 1) with h | h
    · have hiu : i = u := by omega
      subst hiu
      rw [Data.write_mem_self]
      exact hol.mono_mem fun c hc => hmw c hc
    · rw [Data.write_mem_of_ne (by omega)]
      simp only [Data.set_mem]
      exact (hcells i h hi₂).mono_mem fun c hc => hmw c hc

/-! #### The program -/

/-- **All levels on the word RAM.** With generators `S` of degree `N` at `pS` (`PermListAt`) below
the frontier `f`, `N` in `nn`, `radix w` in `beta`, `w / 2` in `half`, `w ≥ 2` and
`f + alloc C N |S|` fitting a word, the program writes the table of the levels of `⟨S⟩`
(`LevelTabAt`, for the oracle `O` of the membership code `C`) at the address in `res`, at or above
`f`, within `time C N |S|` instructions, allocating at most `alloc C N |S|` cells. Memory below `f`
and the input registers are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (rL C)) {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f) (hnn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hfit : Fits w (f + alloc C N S.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N S.length) ∧ f ≤ y.regs res ∧
      LevelTabAt w y.mem (y.regs res) O S (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc C N S.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pS = x.regs pS ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PS, hPS⟩ : ∃ v, x.regs pS = v := ⟨_, rfl⟩
  rw [hPS] at hS
  have hSf := hS.1
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hfN : Fits w (f + N) := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have x₀j : x₀.regs j = 0 := by subst hx₀; wram_simp
  have x₀pts : x₀.regs pts = f := by subst hx₀; wram_simp [hf]
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀nn : x₀.regs nn = N := by subst hx₀; wram_simp [hnn]
  have hP₀ : PtsInv C x₀ f (x₀.regs j) x₀ := by
    rw [x₀j]
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun c hc => absurd hc (Nat.not_lt_zero c)⟩
  obtain ⟨x₁', hx₁', ⟨hk₁, hout₁, hin₁⟩, -⟩ := ExecWithin.loop_count (index := j) (limit := nn)
    (N := N) (T := 3) (body := ptsBody C) (PtsInv C x₀ f)
    (fun y hy => by rw [hy.1 nn (by simp) (by simp), x₀nn])
    (fun y hy hlt => ptsBody_step C x₀pts x₀one hfN y hy hlt) (by omega) hP₀
  rw [x₀j, Nat.sub_zero] at hx₁'
  refine WP.of_execWithin hx₁' ?_
  have x₁'pts : x₁'.regs pts = f := by rw [hk₁ pts (by simp) (by simp), x₀pts]
  have x₁'nn : x₁'.regs nn = N := by rw [hk₁ nn (by simp) (by simp), x₀nn]
  wram_exec [x₁'pts, x₁'nn]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x₁'.mem := by subst hx₁; rfl
  have x₁pS : x₁.regs pS = PS := by
    subst hx₁; wram_simp; rw [hk₁ pS (by simp) (by simp)]; subst hx₀; wram_simp [hPS]
  have x₁nn : x₁.regs nn = N := by subst hx₁; wram_simp [x₁'nn]
  have x₁beta : x₁.regs beta = radix w := by
    subst hx₁; wram_simp; rw [hk₁ beta (by simp) (by simp)]; subst hx₀; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by
    subst hx₁; wram_simp; rw [hk₁ half (by simp) (by simp)]; subst hx₀; wram_simp [hhalf]
  have x₁pts : x₁.regs pts = f := by subst hx₁; wram_simp [x₁'pts]
  have x₁one : x₁.regs one = 1 := by
    subst hx₁; wram_simp; rw [hk₁ one (by simp) (by simp), x₀one]
  have x₁two : x₁.regs two = 2 := by
    subst hx₁; wram_simp; rw [hk₁ two (by simp) (by simp)]; subst hx₀; wram_simp
  have x₁zero : x₁.regs zero = 0 := by
    subst hx₁; wram_simp; rw [hk₁ zero (by simp) (by simp)]; subst hx₀; wram_simp
  have x₁j : x₁.regs j = 0 := by subst hx₁; wram_simp
  have x₁head : x₁.regs head = 0 := by subst hx₁; wram_simp
  have x₁fr : x₁.regs frontier = f + N := by subst hx₁; wram_simp [x₁'pts, x₁'nn]
  have x₁low : ∀ c < f, x₁.mem c = x.mem c := by
    intro c hc
    rw [em₁, hout₁ c (by omega)]
    subst hx₀; wram_simp
  have x₁pts' : ∀ c < N, x₁.mem (f + c) = c := fun c hc => by rw [em₁, hin₁ c hc]
  have hS₁ : PermListAt w x₁.mem PS S f := hS.mono_mem x₁low
  have hM₀ : MainInv C w x₁ S (f + N) (x₁.regs j) x₁ := by
    rw [x₁j]
    exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, x₁j, Nat.zero_le _, by rw [x₁fr], by rw [x₁fr]; simp,
      fun _ _ => rfl, trivial⟩
  obtain ⟨x₂', hx₂', hM, -⟩ := ExecWithin.loop_count (index := j) (limit := nn) (N := N)
    (T := stepTime C N S.length) (body := stepBody C) (MainInv C w x₁ S (f + N))
    (fun y hy => by
      rw [hy.keep nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), x₁nn])
    (fun y hy hlt => stepBody_step C hw x₁pS x₁nn x₁beta x₁half x₁pts x₁one x₁two hS₁ x₁pts'
      hfit y hy hlt) (by omega) hM₀
  rw [x₁j, Nat.sub_zero] at hx₂'
  refine WP.of_execWithin hx₂' ?_
  obtain ⟨hkeep₂, -, -, hlo₂, hhi₂, hmem₂, hchain₂⟩ := hM
  obtain ⟨T, hT⟩ : ∃ v, x₂'.regs frontier = v := ⟨_, rfl⟩
  rw [hT] at hlo₂ hhi₂ hchain₂
  have x₂'nn : x₂'.regs nn = N := by
    rw [hkeep₂ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      x₁nn]
  have hTN : Fits w (T + N) := hfit.of_le (by unfold alloc; omega)
  wram_exec [hT, x₂'nn]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x₂'.mem := by subst hx₂; rfl
  have x₂res : x₂.regs res = T := by subst hx₂; wram_simp [hT]
  have x₂one : x₂.regs one = 1 := by
    subst hx₂; wram_simp
    rw [hkeep₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), x₁one]
  have x₂zero : x₂.regs zero = 0 := by
    subst hx₂; wram_simp
    rw [hkeep₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), x₁zero]
  have x₂t : x₂.regs t = N := by subst hx₂; wram_simp [x₂'nn]
  have hTI : TabInv C w x₂ S T x₂ := by
    refine ⟨fun _ _ _ _ _ _ => rfl, by rw [x₂t], ?_, fun _ _ => rfl,
      fun i hi₁ hi₂ => absurd hi₂ (by rw [x₂t] at hi₁; omega)⟩
    rw [x₂t, em₂]
    have hhead : x₂.regs head = x₂'.regs head := by subst hx₂; wram_simp
    rw [hhead]
    exact hchain₂
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (w := w) (cond := .lt zero t)
    (body := tabBody C) (TabInv C w x₂ S T) (fun y => y.regs t) (T := 6)
    (fun y hy hc => tabBody_step C x₂res x₂one x₂zero hTN y hy hc) hTI
  rw [x₂t] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hkeepy, -, -, hlowy, hcellsy⟩ := hyI
  have yzero : y.regs zero = 0 := by
    rw [hkeepy zero (by simp) (by simp) (by simp) (by simp) (by simp), x₂zero]
  have yt : y.regs t = 0 := by
    simp only [Cond.holds_lt, yzero, not_lt] at hyc; omega
  have yres : y.regs res = T := by
    rw [hkeepy res (by simp) (by simp) (by simp) (by simp) (by simp), x₂res]
  have yfr : y.regs frontier = T + N := by
    rw [hkeepy frontier (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hx₂; wram_simp [hT, x₂'nn]
  have hkx : ∀ q : Fin (rL C), q.val < 24 → q ≠ t → q ≠ a → q ≠ v → q ≠ head → q ≠ j →
      q ≠ g → q ≠ ol → q ≠ frontier → q ≠ res → y.regs q = x₁.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    rw [hkeepy q hq h₁ h₂ h₃ h₄]
    subst hx₂; wram_simp
    exact hkeep₂ q hq h₅ h₄ h₂ h₃ h₆ h₇ h₈
  have hal' : T + N ≤ f + alloc C N S.length := by unfold alloc; omega
  refine ⟨?_, by rw [yres]; omega, ⟨by rw [yres, yfr], fun i => ?_⟩, by rw [yfr]; exact hal',
    fun c hc => ?_, ?_, ?_, ?_, ?_⟩
  · unfold time
    omega
  · rw [yres, yfr]
    exact (hcellsy i (by rw [yt]; exact Nat.zero_le _) i.2).mono (by omega)
  · rw [hlowy c (by omega), em₂, hmem₂ c (by omega), x₁low c hc]
  · rw [hkx pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), x₁pS, hPS]
  · rw [hkx nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), x₁nn]
  · rw [hkx beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), x₁beta]
  · rw [hkx half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp), x₁half]

end LevelsW

end ShortestVectorLIP.WordRAM.SW19W
