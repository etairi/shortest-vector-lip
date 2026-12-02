import ShortestVectorLIP.WordRAM.SW19.KeysW5

/-!
# [SW19] on the word RAM: the canonical key of a labeling coset (M9, W2, part 6)

`CosetKeyW C` computes `cosetKey O (ρ, S)` of stage F2 (`Algorithm/SW19/Keys.lean`) exactly, for
the oracle `O` of the membership code `C`, from a labeling coset stored as an `LCosetAt` node; by
`cosetKey_oracle_indep` this is the key for every membership oracle (`exec_any`). It proves no
numbered statement of [SW19] or of the paper.

## The program

1. The table of the levels of `G = ⟨S⟩` (`LevelsW`, `WordRAM/SW19/KeysW3.lean`; the only phase
   with oracle calls).
2. The number `|canonSGS O S|` of canonical generators: the sizes of the orbits, added.
3. The output word list is reserved at the frontier (`N + 1 + N |canonSGS O S|` words, after the
   last oracle call): the code of the least labeling (`GreedyW` from the level `0` at `ρ`, then a
   copy), the number of canonical generators, and the codes of the canonical generators, level by
   level (`EmitLevelW`).

## Registers

`24 + LevelsW.rL C` registers: the interface `pc 0, beta 1, half 2, frontier 3, res 4`, internal
registers `5, …, 17`, and the bank `24 + j` for `LevelsW C`, `GreedyW`, `EmitLevelW` and
`ArrayCopy`.

## Main results

* `CosetKeyW.exec`: the output is `WordListAt` of `cosetKey O (ρ, S)`, within
  `time C N |S| = LevelsW.time C N |S| + GreedyW.time N 0 + N (EmitLevelW.time N + 10) + 14 N + 45`
  instructions and `alloc C N |S| = LevelsW.alloc C N |S| + N³ + N + 2 + GreedyW.alloc N 0 +
  N EmitLevelW.alloc N` cells;
* `CosetKeyW.exec_any`: the same output is `cosetKey O' (ρ, S)` for every membership oracle `O'`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

namespace CosetKeyW

variable {O : MembershipOracle}

/-- The number of registers. -/
abbrev rC (C : MembershipCode O) : ℕ := 24 + LevelsW.rL C

/-- The bank of `LevelsW C`: register `j` is register `24 + j`. -/
def cbank (C : MembershipCode O) : Fin (LevelsW.rL C) → Fin (rC C) := Fin.natAdd 24

/-- The bank of `LevelsW C` is injective. -/
theorem cbank_injective (C : MembershipCode O) : (cbank C).Injective :=
  Fin.natAdd_injective _ 24

/-- The bank of a routine with at most `64` registers: register `j` is register `24 + j`. -/
def sbank (C : MembershipCode O) {k : ℕ} (hk : k ≤ 64) (j : Fin k) : Fin (rC C) :=
  ⟨24 + j.val, by have := j.2; unfold rC LevelsW.rL; omega⟩

/-- The small banks are injective. -/
theorem sbank_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ 64) : (sbank C hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [sbank] at this
  exact Fin.ext (by omega)

/-- The banks avoid the own registers. -/
theorem cbank_ne (C : MembershipCode O) (j : Fin (LevelsW.rL C)) (q : Fin (rC C))
    (hq : q.val < 24) : cbank C j ≠ q := by
  intro e
  have := congrArg Fin.val e
  simp only [cbank, Fin.natAdd] at this
  omega

/-- The small banks avoid the own registers. -/
theorem sbank_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ 64) (j : Fin k) (q : Fin (rC C))
    (hq : q.val < 24) : sbank C hk j ≠ q := by
  intro e
  have := congrArg Fin.val e
  simp only [sbank] at this
  omega

section Regs

variable {C : MembershipCode O}

/-- Input: the address of the labeling coset `(ρ, S)` (`LCosetAt`; preserved). -/
abbrev pc : Fin (rC C) := ⟨0, by unfold rC LevelsW.rL; omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (rC C) := ⟨1, by unfold rC LevelsW.rL; omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (rC C) := ⟨2, by unfold rC LevelsW.rL; omega⟩
/-- The frontier. -/
abbrev frontier : Fin (rC C) := ⟨3, by unfold rC LevelsW.rL; omega⟩
/-- Output: the address of the key (`WordListAt`). -/
abbrev res : Fin (rC C) := ⟨4, by unfold rC LevelsW.rL; omega⟩
/-- The address of `ρ`. -/
abbrev pr : Fin (rC C) := ⟨5, by unfold rC LevelsW.rL; omega⟩
/-- The address of `S`. -/
abbrev pS : Fin (rC C) := ⟨6, by unfold rC LevelsW.rL; omega⟩
/-- The degree `N`. -/
abbrev nn : Fin (rC C) := ⟨7, by unfold rC LevelsW.rL; omega⟩
/-- The address of the table of the levels. -/
abbrev tab : Fin (rC C) := ⟨8, by unfold rC LevelsW.rL; omega⟩
/-- The number of canonical generators. -/
abbrev tot : Fin (rC C) := ⟨9, by unfold rC LevelsW.rL; omega⟩
/-- The length of the key. -/
abbrev lenK : Fin (rC C) := ⟨10, by unfold rC LevelsW.rL; omega⟩
/-- Loop index. -/
abbrev i : Fin (rC C) := ⟨11, by unfold rC LevelsW.rL; omega⟩
/-- Address scratch. -/
abbrev a : Fin (rC C) := ⟨12, by unfold rC LevelsW.rL; omega⟩
/-- Value scratch. -/
abbrev v : Fin (rC C) := ⟨13, by unfold rC LevelsW.rL; omega⟩
/-- Constant one. -/
abbrev one : Fin (rC C) := ⟨14, by unfold rC LevelsW.rL; omega⟩
/-- Constant zero. -/
abbrev zero : Fin (rC C) := ⟨15, by unfold rC LevelsW.rL; omega⟩
/-- The address of the least labeling. -/
abbrev u : Fin (rC C) := ⟨16, by unfold rC LevelsW.rL; omega⟩
/-- The next cell of the block of codes. -/
abbrev op : Fin (rC C) := ⟨17, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `LevelsW.pS`. -/
abbrev lpS : Fin (rC C) := ⟨24, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `LevelsW.nn`. -/
abbrev lnn : Fin (rC C) := ⟨25, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `LevelsW.beta`. -/
abbrev lbeta : Fin (rC C) := ⟨26, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `LevelsW.half`. -/
abbrev lhalf : Fin (rC C) := ⟨27, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `LevelsW.frontier`. -/
abbrev lfr : Fin (rC C) := ⟨28, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `LevelsW.res`. -/
abbrev lres : Fin (rC C) := ⟨29, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `GreedyW.tab`. -/
abbrev gtab : Fin (rC C) := ⟨40, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `GreedyW.nn`. -/
abbrev gnn : Fin (rC C) := ⟨41, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `GreedyW.kk`. -/
abbrev gkk : Fin (rC C) := ⟨42, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `GreedyW.pp`. -/
abbrev gpp : Fin (rC C) := ⟨43, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `GreedyW.frontier`. -/
abbrev gfr : Fin (rC C) := ⟨44, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `GreedyW.res`. -/
abbrev gres : Fin (rC C) := ⟨45, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `EmitLevelW.tab`. -/
abbrev etab : Fin (rC C) := ⟨64, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `EmitLevelW.nn`. -/
abbrev enn : Fin (rC C) := ⟨65, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `EmitLevelW.lv`. -/
abbrev elv : Fin (rC C) := ⟨66, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `EmitLevelW.op`. -/
abbrev eop : Fin (rC C) := ⟨67, by unfold rC LevelsW.rL; omega⟩
/-- Bank register `EmitLevelW.frontier`. -/
abbrev efr : Fin (rC C) := ⟨68, by unfold rC LevelsW.rL; omega⟩
/-- Bank register: the source of `ArrayCopy`. -/
abbrev csrc : Fin (rC C) := ⟨24, by unfold rC LevelsW.rL; omega⟩
/-- Bank register: the destination of `ArrayCopy`. -/
abbrev cdst : Fin (rC C) := ⟨25, by unfold rC LevelsW.rL; omega⟩
/-- Bank register: the length of `ArrayCopy`. -/
abbrev clen : Fin (rC C) := ⟨26, by unfold rC LevelsW.rL; omega⟩

end Regs

/-- Add the size of the orbit of the level `i`. -/
def countBody (C : MembershipCode O) : Code .standard (rC C) := ram[
  a ← tab + i; v ← *a; v ← *v; tot ← tot + v; i ← i + one ]

/-- The number of canonical generators. -/
def countLoop (C : MembershipCode O) : Code .standard (rC C) := .loop (.lt i nn) (countBody C)

/-- The codes of the level `i` (`EmitLevelW`). -/
def levelBody (C : MembershipCode O) : Code .standard (rC C) := ram[
  etab ← tab; enn ← nn; elv ← i; eop ← op; efr ← frontier;
  ⟪EmitLevelW.program.rename (sbank C (by norm_num))⟫;
  op ← eop; frontier ← efr; i ← i + one ]

/-- The codes of all levels. -/
def levelLoop (C : MembershipCode O) : Code .standard (rC C) := .loop (.lt i nn) (levelBody C)

/-- **The canonical key of the labeling coset at `pc`.** -/
def program (C : MembershipCode O) : Code .standard (rC C) := ram[
  one ← #1; zero ← #0; a ← pc + one; pr ← *a; a ← a + one; pS ← *a; nn ← *pr;
  lpS ← pS; lnn ← nn; lbeta ← beta; lhalf ← half; lfr ← frontier;
  ⟪(LevelsW.program C).rename (cbank C)⟫;
  tab ← lres; frontier ← lfr; tot ← #0; i ← #0; ⟪countLoop C⟫;
  lenK ← nn * tot; lenK ← lenK + nn; lenK ← lenK + one;
  res ← frontier; *res ← lenK; a ← res + one; frontier ← a + lenK;
  gtab ← tab; gnn ← nn; gkk ← zero; gpp ← pr; gfr ← frontier;
  ⟪GreedyW.program.rename (sbank C (by norm_num))⟫;
  u ← gres; frontier ← gfr;
  csrc ← u + one; cdst ← a; clen ← nn;
  ⟪ArrayCopy.program.rename (sbank C (by norm_num))⟫;
  a ← a + nn; *a ← tot; op ← a + one; i ← #0; ⟪levelLoop C⟫ ]

/-- **The instruction bound** for degree `N` and `s` generators. -/
def time (C : MembershipCode O) (N s : ℕ) : ℕ :=
  LevelsW.time C N s + GreedyW.time N 0 + N * (EmitLevelW.time N + 10) + 14 * N + 45

/-- **The cells allocated** for degree `N` and `s` generators. -/
def alloc (C : MembershipCode O) (N s : ℕ) : ℕ :=
  LevelsW.alloc C N s + (N * (N * N) + N + 2) + GreedyW.alloc N 0 + N * EmitLevelW.alloc N

/-! ### The count -/

/-- The invariant of the count after `k` levels. -/
private def CountInv (C : MembershipCode O) (x₁ : Data (rC C)) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (k : ℕ) (y : Data (rC C)) : Prop :=
  (∀ q : Fin (rC C), q.val < 24 → q ≠ i → q ≠ a → q ≠ v → q ≠ tot → y.regs q = x₁.regs q) ∧
    y.mem = x₁.mem ∧ y.regs tot = orbCount O S k

private theorem countBody_step (C : MembershipCode O) {w : ℕ} {x₁ : Data (rC C)} {N T F : ℕ}
    {S : List (Equiv.Perm (Fin N))} (htab : x₁.regs tab = T) (hone : x₁.regs one = 1)
    (hT : LevelTabAt w x₁.mem T O S F) (hfit : Fits w (F + N * N)) (y : Data (rC C))
    (hy : CountInv C x₁ S (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w (countBody C) y z 5 ∧ CountInv C x₁ S (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hkeep, hmem, htot⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at htot hlt ⊢
  have ytab : y.regs tab = T := by
    rw [hkeep tab (by simp) (by simp) (by simp) (by simp) (by simp), htab]
  have yone : y.regs one = 1 := by
    rw [hkeep one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have hTF := hT.1
  have hO := hT.2 ⟨k, hlt⟩
  have hlenO := hO.2.1
  obtain ⟨Po, hPo⟩ : ∃ v, x₁.mem (T + k) = v := ⟨_, rfl⟩
  have hPo' : x₁.mem (T + ((⟨k, hlt⟩ : Fin N) : ℕ)) = Po := hPo
  rw [hPo'] at hlenO
  have hS := orbCount_succ O S hlt
  have hle := orbCount_le_mul O S (k + 1)
  have hkN : (k + 1) * N ≤ N * N := Nat.mul_le_mul_right _ hlt
  have f1 : Fits w (T + k) := hfit.of_le (by omega)
  have f2 : Fits w (orbCount O S k + (Keys.levelOrbit O S ⟨k, hlt⟩).length) :=
    hfit.of_le (by omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold countBody
  wram_exec [ytab, hk, hmem, hPo, hlenO, htot, yone]
  refine ⟨⟨fun q hq h₁ h₂ h₃ h₄ => ?_, by wram_simp [hmem], ?_⟩, by wram_simp [hk]⟩
  · wram_simp
    exact hkeep q hq h₁ h₂ h₃ h₄
  · wram_simp
    rw [hS]

/-! ### The codes of the levels -/

/-- The invariant of the codes of the levels after `k` levels. -/
private structure LevelInv (C : MembershipCode O) (w : ℕ) (x₂ : Data (rC C)) {N : ℕ}
    (S : List (Equiv.Perm (Fin N))) (R FG k : ℕ) (y : Data (rC C)) : Prop where
  keep : ∀ q : Fin (rC C), q.val < 24 → q ≠ i → q ≠ op → q ≠ frontier → y.regs q = x₂.regs q
  k_le : k ≤ N
  op_eq : y.regs op = R + 2 + N + (levelsWords O S k).length
  words : ∀ c < (levelsWords O S k).length,
    y.mem (R + 2 + N + c) = (levelsWords O S k).getD c 0
  low : ∀ c < R + 2 + N, y.mem c = x₂.mem c
  lo : FG ≤ y.regs frontier
  hi : y.regs frontier ≤ FG + k * EmitLevelW.alloc N

set_option maxHeartbeats 800000 in
private theorem levelBody_step (C : MembershipCode O) {w : ℕ} {x₂ : Data (rC C)} {N T R FG : ℕ}
    {S : List (Equiv.Perm (Fin N))} (htab : x₂.regs tab = T) (hnn : x₂.regs nn = N)
    (hone : x₂.regs one = 1) (hT : LevelTabAt w x₂.mem T O S R)
    (hR : R + 2 + N + N * orbCount O S N ≤ FG)
    (hfit : Fits w (FG + N * EmitLevelW.alloc N)) (y : Data (rC C))
    (hy : LevelInv C w x₂ S R FG (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w (levelBody C) y z (EmitLevelW.time N + 8) ∧
      LevelInv C w x₂ S R FG (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, -, hop, hwords, hlow, hlo, hhi⟩ := hy
  have ytab : y.regs tab = T := by rw [hkeep tab (by simp) (by simp) (by simp) (by simp), htab]
  have ynn : y.regs nn = N := by rw [hkeep nn (by simp) (by simp) (by simp) (by simp), hnn]
  have yone : y.regs one = 1 := by rw [hkeep one (by simp) (by simp) (by simp) (by simp), hone]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  set Op := R + 2 + N + (levelsWords O S k).length with hOpdef
  have hTR := hT.1
  have hTy : LevelTabAt w y.mem T O S R := hT.mono_mem fun c hc => hlow c (by omega)
  have hW := levelsWords_succ O S hlt
  have hlen1 := length_levelsWords O S (k + 1)
  have hcnt := orbCount_le O S (show k + 1 ≤ N by omega)
  have hNc : N * orbCount O S (k + 1) ≤ N * orbCount O S N := Nat.mul_le_mul_left _ hcnt
  have hOpW : Op + (levelWords O S ⟨k, hlt⟩).length ≤ F := by
    rw [hW, List.length_append] at hlen1
    omega
  have hkA : k * EmitLevelW.alloc N + EmitLevelW.alloc N ≤ N * EmitLevelW.alloc N := by
    have := Nat.mul_le_mul_right (EmitLevelW.alloc N) hlt
    rwa [Nat.succ_mul] at this
  have f1 : Fits w (F + EmitLevelW.alloc N) := hfit.of_le (by omega)
  have f2 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold levelBody
  wram_exec [ytab, ynn, hk, hop, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (rC C), q.val < 24 → x₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ etab := Fin.ne_of_val_ne (by show q.val ≠ 64; omega)
    have n₂ : q ≠ enn := Fin.ne_of_val_ne (by show q.val ≠ 65; omega)
    have n₃ : q ≠ elv := Fin.ne_of_val_ne (by show q.val ≠ 66; omega)
    have n₄ : q ≠ eop := Fin.ne_of_val_ne (by show q.val ≠ 67; omega)
    have n₅ : q ≠ efr := Fin.ne_of_val_ne (by show q.val ≠ 68; omega)
    subst hx₁; wram_simp
  wram_call (EmitLevelW.exec_rename (sbank C (k := 64) (by norm_num)) (sbank_injective C _) x₁
      (O := O) (N := N) (f := F) (T := T) (B := R) (Op := Op) (i := k) (S := S) hlt
      (by show x₁.regs efr = F; subst hx₁; wram_simp)
      (by show x₁.regs etab = T; subst hx₁; wram_simp)
      (by show x₁.regs enn = N; subst hx₁; wram_simp)
      (by show x₁.regs elv = k; subst hx₁; wram_simp)
      (by show x₁.regs eop = Op; subst hx₁; wram_simp)
      (by rw [em₁]; exact hTy) (by omega) hOpW f1)
    with y₂ ⟨hop₂, hwords₂, hlow₂, -, hlo₂, hhi₂, -, -, -, hout₂⟩
  have hop₂' : y₂.regs eop = Op + (levelWords O S ⟨k, hlt⟩).length := hop₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs efr = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + EmitLevelW.alloc N := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin (rC C), q.val < 24 → y₂.regs q = x₁.regs q :=
    fun q hq => hout₂ q fun r => sbank_ne C _ r q hq
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), g₁ one (by simp), yone]
  have y₂i : y₂.regs i = k := by rw [k₂ i (by simp), g₁ i (by simp), hk]
  wram_exec [hop₂', hF₂, y₂one, y₂i]
  refine ⟨⟨fun q hq h₁ h₂ h₃ => ?_, by omega, ?_, fun c hc => ?_, fun c hc => ?_, ?_, ?_⟩,
    by wram_simp [y₂i]⟩
  · wram_simp
    rw [k₂ q hq, g₁ q hq, hkeep q hq h₁ h₂ h₃]
  · wram_simp
    rw [hW, List.length_append]
    omega
  · rw [hW, List.length_append] at hc
    wram_simp
    by_cases hcs : c < (levelsWords O S k).length
    · rw [hlow₂ _ (by omega), em₁, hwords c hcs, hW, getD_append_left' hcs]
    · have e : R + 2 + N + c = Op + (c - (levelsWords O S k).length) := by omega
      rw [e, hwords₂ _ (by omega), hW, getD_append_right' (by omega)]
  · wram_simp
    rw [hlow₂ c (by omega), em₁, hlow c hc]
  · wram_simp; omega
  · wram_simp
    rw [Nat.succ_mul]
    omega

/-! ### The program -/

set_option maxHeartbeats 16000000 in
/-- **The canonical key on the word RAM.** With a labeling coset `(ρ, S)` of degree `N` at `pc`
(`LCosetAt`) below the frontier `f`, `radix w` in `beta`, `w / 2` in `half`, `w ≥ 2` and
`f + alloc C N |S|` fitting a word, the program writes the word list `cosetKey O (ρ, S)` (for the
oracle `O` of the membership code `C`) at the address in `res`, at or above `f`, within
`time C N |S|` instructions, allocating at most `alloc C N |S|` cells. Memory below `f` and the
registers `pc`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (rC C)) {N f : ℕ}
    {Cs : LCoset N} (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hc : SW19W.LCosetAt w x.mem (x.regs pc) Cs f)
    (hfit : Fits w (f + alloc C N Cs.2.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N Cs.2.length) ∧
      WordListAt w y.mem (y.regs res) (cosetKey O Cs) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C N Cs.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pc = x.regs pc ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨ρ₀, S⟩ := Cs
  dsimp only at hfit ⊢
  obtain ⟨P, hP⟩ : ∃ v, x.regs pc = v := ⟨_, rfl⟩
  rw [hP] at hc
  obtain ⟨hPf, htag, hρ, hS⟩ := hc
  dsimp only at hρ hS
  obtain ⟨Pr, hPr⟩ : ∃ v, x.mem (P + 1) = v := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ v, x.mem (P + 2) = v := ⟨_, rfl⟩
  rw [hPr] at hρ
  rw [hPS] at hS
  have hρN := hρ.2.1
  have hρf := hρ.1
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w (P + 1) := hfit.of_le (by unfold alloc; omega)
  have f3 : Fits w (P + 1 + 1) := hfit.of_le (by unfold alloc; omega)
  have hP2 : P + 1 + 1 = P + 2 := by omega
  unfold program
  wram_exec [hP, hPr, hP2, hPS, hρN, hf, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (rC C), q.val < 24 → q ≠ one → q ≠ zero → q ≠ a → q ≠ pr → q ≠ pS →
      q ≠ nn → x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆
    have n₁ : q ≠ lpS := Fin.ne_of_val_ne (by show q.val ≠ 24; omega)
    have n₂ : q ≠ lnn := Fin.ne_of_val_ne (by show q.val ≠ 25; omega)
    have n₃ : q ≠ lbeta := Fin.ne_of_val_ne (by show q.val ≠ 26; omega)
    have n₄ : q ≠ lhalf := Fin.ne_of_val_ne (by show q.val ≠ 27; omega)
    have n₅ : q ≠ lfr := Fin.ne_of_val_ne (by show q.val ≠ 28; omega)
    subst hx₁; wram_simp
  have hfitL : Fits w (f + LevelsW.alloc C N S.length) := hfit.of_le (by unfold alloc; omega)
  wram_call (LevelsW.exec C hw (x₁.comap (cbank C)) (N := N) (f := f) (S := S)
      (by show x₁.regs lfr = f; subst hx₁; wram_simp [hf])
      (by show x₁.regs lnn = N; subst hx₁; wram_simp)
      (by show x₁.regs lbeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs lhalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show PermListAt w x₁.mem (x₁.regs lpS) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      hfitL)
    renamed (cbank_injective C) with y₂ ⟨⟨hlo₂, hT₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨T, hT⟩ : ∃ v, y₂.regs lres = v := ⟨_, rfl⟩
  obtain ⟨FA, hFA⟩ : ∃ v, y₂.regs lfr = v := ⟨_, rfl⟩
  have hT₂' : LevelTabAt w y₂.mem T O S FA := by rw [← hT, ← hFA]; exact hT₂
  have hhi₂' : FA ≤ f + LevelsW.alloc C N S.length := by rw [← hFA]; exact hhi₂
  have hlo₂' : f ≤ T := by rw [← hT]; exact hlo₂
  have k₂ : ∀ q : Fin (rC C), q.val < 24 → y₂.regs q = x₁.regs q :=
    fun q hq => hout₂ q fun r => cbank_ne C r q hq
  have y₂nn : y₂.regs nn = N := by rw [k₂ nn (by simp)]; subst hx₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hx₁; wram_simp
  have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp)]; subst hx₁; wram_simp
  have y₂pr : y₂.regs pr = Pr := by rw [k₂ pr (by simp)]; subst hx₁; wram_simp
  have hTF := hT₂'.1
  have hNN : N * N ≤ N * (N * N) + N + 2 := by nlinarith
  have hfitA : Fits w (FA + N * N) := hfit.of_le (by unfold alloc; omega)
  wram_exec [hT, hFA]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have y₃i : y₃.regs i = 0 := by subst hy₃; wram_simp
  have y₃tab : y₃.regs tab = T := by subst hy₃; wram_simp
  have y₃nn : y₃.regs nn = N := by subst hy₃; wram_simp [y₂nn]
  have y₃one : y₃.regs one = 1 := by subst hy₃; wram_simp [y₂one]
  have hT₃ : LevelTabAt w y₃.mem T O S FA := by rw [em₃]; exact hT₂'
  have hCI : CountInv C y₃ S (y₃.regs i) y₃ := by
    rw [y₃i]
    refine ⟨fun _ _ _ _ _ _ => rfl, rfl, ?_⟩
    subst hy₃; wram_simp; simp [orbCount]
  obtain ⟨y₄, hy₄, ⟨hk₄, hm₄, htot₄⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := nn)
    (N := N) (T := 5) (body := countBody C) (CountInv C y₃ S)
    (fun y hy => by rw [hy.1 nn (by simp) (by simp) (by simp) (by simp) (by simp), y₃nn])
    (fun y hy hlt => countBody_step C y₃tab y₃one hT₃ hfitA y hy hlt) (by omega) hCI
  rw [y₃i, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  rw [orbCount_end] at htot₄
  obtain ⟨tc, htc⟩ : ∃ v, (Keys.canonSGS O S).length = v := ⟨_, rfl⟩
  rw [htc] at htot₄
  have htcN : tc ≤ N * N := htc ▸ Keys.length_canonSGS_le O S
  have y₄nn : y₄.regs nn = N := by
    rw [hk₄ nn (by simp) (by simp) (by simp) (by simp) (by simp), y₃nn]
  have y₄one : y₄.regs one = 1 := by
    rw [hk₄ one (by simp) (by simp) (by simp) (by simp) (by simp), y₃one]
  have y₄fr : y₄.regs frontier = FA := by
    rw [hk₄ frontier (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp
  have y₄tab : y₄.regs tab = T := by
    rw [hk₄ tab (by simp) (by simp) (by simp) (by simp) (by simp), y₃tab]
  have y₄zero : y₄.regs zero = 0 := by
    rw [hk₄ zero (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp [y₂zero]
  have y₄pr : y₄.regs pr = Pr := by
    rw [hk₄ pr (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp [y₂pr]
  have hm₄' : y₄.mem = y₂.mem := by rw [hm₄, em₃]
  -- the key's length
  obtain ⟨lk, hlk⟩ : ∃ v, N * tc + N + 1 = v := ⟨_, rfl⟩
  have hNtc : N * tc ≤ N * (N * N) := Nat.mul_le_mul_left N htcN
  have hlkle : lk ≤ N * (N * N) + N + 1 := by omega
  have hkeylen : (cosetKey O (ρ₀, S)).length = lk := by
    rw [length_cosetKey]
    show N + 1 + N * (Keys.canonSGS O S).length = lk
    rw [htc, ← hlk]
    ring
  have f4 : Fits w (N * tc) := hfit.of_le (by unfold alloc; omega)
  have f5 : Fits w (N * tc + N) := hfit.of_le (by unfold alloc; omega)
  have f6 : Fits w (N * tc + N + 1) := hfit.of_le (by unfold alloc; omega)
  have f7 : Fits w (FA + 1) := hfit.of_le (by unfold alloc; omega)
  have f8 : Fits w (FA + 1 + (N * tc + N + 1)) := hfit.of_le (by unfold alloc; omega)
  wram_exec [y₄nn, htot₄, y₄fr, y₄tab, y₄zero, y₄pr, y₄one]
  refine WP.name fun y₅ hy₅ => ?_
  have y₅m : y₅.mem = Function.update y₂.mem FA lk := by
    subst hy₅; wram_simp [hm₄', y₄one, hlk]
  have g₅ : ∀ q : Fin (rC C), q.val < 24 → q ≠ lenK → q ≠ res → q ≠ a → q ≠ frontier →
      y₅.regs q = y₄.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ gtab := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
    have n₂ : q ≠ gnn := Fin.ne_of_val_ne (by show q.val ≠ 41; omega)
    have n₃ : q ≠ gkk := Fin.ne_of_val_ne (by show q.val ≠ 42; omega)
    have n₄ : q ≠ gpp := Fin.ne_of_val_ne (by show q.val ≠ 43; omega)
    have n₅ : q ≠ gfr := Fin.ne_of_val_ne (by show q.val ≠ 44; omega)
    subst hy₅; wram_simp
  have y₅res : y₅.regs res = FA := by subst hy₅; wram_simp [y₄fr]
  have y₅a : y₅.regs a = FA + 1 := by subst hy₅; wram_simp [y₄fr, y₄one]
  obtain ⟨FR, hFR⟩ : ∃ v, FA + 1 + lk = v := ⟨_, rfl⟩
  -- the table and `ρ` below `FR`
  have hlowFA : ∀ c < FA, y₅.mem c = y₂.mem c := fun c hc => by
    rw [y₅m, Function.update_of_ne (by omega)]
  have hT₅ : LevelTabAt w y₅.mem T O S FR := (hT₂'.mono_mem hlowFA).mono (by omega)
  have hρ₅ : PermAt w y₅.mem Pr ρ₀ FR := by
    refine (hρ.mono_mem fun c hc => ?_).mono (by omega)
    rw [hlowFA c (by omega), hmem₂ c hc, em₁]
  have hGA := GreedyW.alloc_le_zero N 0
  have f9 : Fits w (FR + GreedyW.alloc N 0) := hfit.of_le (by unfold alloc; omega)
  wram_call (GreedyW.exec_rename (sbank C (k := 40) (by norm_num)) (sbank_injective C _) y₅
      (O := O) (N := N) (k := 0) (f := FR) (Pp := Pr) (T := T) (S := S) (π₀ := ρ₀)
      (by show y₅.regs gfr = FR; subst hy₅; wram_simp [y₄fr, y₄one, hlk, hFR])
      (by show y₅.regs gtab = T; subst hy₅; wram_simp [y₄tab])
      (by show y₅.regs gnn = N; subst hy₅; wram_simp [y₄nn])
      (by show y₅.regs gkk = 0; subst hy₅; wram_simp [y₄zero])
      (by show y₅.regs gpp = Pr; subst hy₅; wram_simp [y₄pr])
      hT₅ hρ₅ (Nat.zero_le _) f9)
    with y₆ ⟨hπ₆, hcur₆, hlo₆, hhi₆, hmem₆, -, -, -, -, hout₆⟩
  obtain ⟨U, hU⟩ : ∃ v, y₆.regs gres = v := ⟨_, rfl⟩
  obtain ⟨FG, hFG⟩ : ∃ v, y₆.regs gfr = v := ⟨_, rfl⟩
  have hπ₆' : PermAt w y₆.mem U (Keys.lexmin O (ρ₀, S)) FG := by
    rw [← hU, ← hFG]; exact hπ₆
  have hcur₆' : U = Pr ∨ FR ≤ U := by rw [← hU]; exact hcur₆
  have hlo₆' : FR ≤ FG := by rw [← hFG]; exact hlo₆
  have hhi₆' : FG ≤ FR + GreedyW.alloc N 0 := by rw [← hFG]; exact hhi₆
  have k₆ : ∀ q : Fin (rC C), q.val < 24 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun r => sbank_ne C _ r q hq
  have y₆a : y₆.regs a = FA + 1 := by rw [k₆ a (by simp), y₅a]
  have y₆one : y₆.regs one = 1 := by
    rw [k₆ one (by simp), g₅ one (by simp) (by simp) (by simp) (by simp) (by simp), y₄one]
  have y₆nn : y₆.regs nn = N := by
    rw [k₆ nn (by simp), g₅ nn (by simp) (by simp) (by simp) (by simp) (by simp), y₄nn]
  have hUf := hπ₆'.1
  have hdisj : U + 1 + N ≤ FA + 1 ∨ FA + 1 + N ≤ U + 1 := by
    rcases hcur₆' with rfl | hU'
    · left; omega
    · right; omega
  have f10 : Fits w (U + 1 + N) := hfit.of_le (by unfold alloc; omega)
  have f11 : Fits w (FA + 1 + N) := hfit.of_le (by unfold alloc; omega)
  have f12 : Fits w (U + 1) := hfit.of_le (by unfold alloc; omega)
  wram_exec [hU, hFG, y₆a, y₆one, y₆nn]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have g₇ : ∀ q : Fin (rC C), q.val < 24 → q ≠ u → q ≠ frontier → y₇.regs q = y₆.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ csrc := Fin.ne_of_val_ne (by show q.val ≠ 24; omega)
    have n₂ : q ≠ cdst := Fin.ne_of_val_ne (by show q.val ≠ 25; omega)
    have n₃ : q ≠ clen := Fin.ne_of_val_ne (by show q.val ≠ 26; omega)
    subst hy₇; wram_simp
  wram_call (wordCopy_exec_rename (sbank C (k := 7) (by norm_num)) (sbank_injective C _) y₇
      (s := U + 1) (d := FA + 1) (k := N)
      (by show y₇.regs csrc = U + 1; subst hy₇; wram_simp [y₆one])
      (by show y₇.regs cdst = FA + 1; subst hy₇; wram_simp [y₆a])
      (by show y₇.regs clen = N; subst hy₇; wram_simp [y₆nn]) f1 f10 f11 hdisj)
    with y₈ ⟨hm₈, hk₈⟩
  have k₈ : ∀ q : Fin (rC C), q.val < 24 → q ≠ u → q ≠ frontier → y₈.regs q = y₆.regs q :=
    fun q hq h₁ h₂ => by rw [hk₈ q fun r => sbank_ne C _ r q hq, g₇ q hq h₁ h₂]
  have y₈a : y₈.regs a = FA + 1 := by rw [k₈ a (by simp) (by simp) (by simp), y₆a]
  have y₈nn : y₈.regs nn = N := by rw [k₈ nn (by simp) (by simp) (by simp), y₆nn]
  have y₈one : y₈.regs one = 1 := by rw [k₈ one (by simp) (by simp) (by simp), y₆one]
  have y₈tot : y₈.regs tot = tc := by
    rw [k₈ tot (by simp) (by simp) (by simp), k₆ tot (by simp),
      g₅ tot (by simp) (by simp) (by simp) (by simp) (by simp), htot₄]
  have y₈tab : y₈.regs tab = T := by
    rw [k₈ tab (by simp) (by simp) (by simp), k₆ tab (by simp),
      g₅ tab (by simp) (by simp) (by simp) (by simp) (by simp), y₄tab]
  have y₈fr : y₈.regs frontier = FG := by
    rw [hk₈ frontier fun r => sbank_ne C _ r _ (by simp)]
    subst hy₇; wram_simp [hFG]
  have y₈res : y₈.regs res = FA := by
    rw [k₈ res (by simp) (by simp) (by simp), k₆ res (by simp), y₅res]
  have f13 : Fits w (FA + 1 + N + 1) := hfit.of_le (by unfold alloc; omega)
  wram_exec [y₈a, y₈nn, y₈tot, y₈one]
  refine WP.name fun x₂ hx₂ => ?_
  have x₂m : x₂.mem = Function.update y₈.mem (FA + 1 + N) tc := by subst hx₂; wram_simp
  have x₂i : x₂.regs i = 0 := by subst hx₂; wram_simp
  have x₂op : x₂.regs op = FA + 1 + N + 1 := by subst hx₂; wram_simp [y₈a, y₈nn]
  have x₂tab : x₂.regs tab = T := by subst hx₂; wram_simp [y₈tab]
  have x₂nn : x₂.regs nn = N := by subst hx₂; wram_simp [y₈nn]
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp [y₈one]
  have x₂fr : x₂.regs frontier = FG := by subst hx₂; wram_simp [y₈fr]
  have x₂res : x₂.regs res = FA := by subst hx₂; wram_simp [y₈res]
  -- memory of `x₂` below `FR` (before the levels)
  have hx₂low : ∀ c < FA, x₂.mem c = y₂.mem c := by
    intro c hc
    rw [x₂m, Function.update_of_ne (by omega), hm₈, em₇, ArrayCopy.copyPrefix_outside (by omega),
      hmem₆ c (by omega), hlowFA c hc]
  have hx₂R : x₂.mem FA = lk := by
    rw [x₂m, Function.update_of_ne (by omega), hm₈, em₇, ArrayCopy.copyPrefix_outside (by omega),
      hmem₆ FA (by omega), y₅m, Function.update_self]
  have hx₂π : ∀ k (hk : k < N), x₂.mem (FA + 1 + k) = (Keys.lexmin O (ρ₀, S) ⟨k, hk⟩ : ℕ) := by
    intro k hk
    rw [x₂m, Function.update_of_ne (by omega), hm₈, em₇, ArrayCopy.copyPrefix_read hk]
    exact hπ₆'.2.2 ⟨k, hk⟩
  have hx₂tc : x₂.mem (FA + 1 + N) = tc := by rw [x₂m, Function.update_self]
  have hTx₂ : LevelTabAt w x₂.mem T O S FA := hT₂'.mono_mem hx₂low
  have hRFG : FA + 2 + N + N * orbCount O S N ≤ FG := by
    rw [orbCount_end, htc]; omega
  have f14 : Fits w (FG + N * EmitLevelW.alloc N) := hfit.of_le (by unfold alloc; omega)
  have hLI : LevelInv C w x₂ S FA FG (x₂.regs i) x₂ := by
    rw [x₂i]
    refine ⟨fun _ _ _ _ _ => rfl, Nat.zero_le _, ?_, fun c hc => ?_, fun _ _ => rfl,
      by rw [x₂fr], by rw [x₂fr]; simp⟩
    · rw [x₂op]; simp [levelsWords]; omega
    · simp [levelsWords] at hc
  obtain ⟨y₉, hy₉, hLI₉, -⟩ := ExecWithin.loop_count (index := i) (limit := nn) (N := N)
    (T := EmitLevelW.time N + 8) (body := levelBody C) (LevelInv C w x₂ S FA FG)
    (fun y hy => by rw [hy.keep nn (by simp) (by simp) (by simp) (by simp), x₂nn])
    (fun y hy hlt => levelBody_step C x₂tab x₂nn x₂one hTx₂ hRFG f14 y hy hlt) (by omega) hLI
  rw [x₂i, Nat.sub_zero] at hy₉
  refine WP.of_execWithin hy₉ ?_
  obtain ⟨hkeep₉, -, -, hwords₉, hlow₉, hlo₉, hhi₉⟩ := hLI₉
  rw [levelsWords_end] at hwords₉
  have y₉res : y₉.regs res = FA := by
    rw [hkeep₉ res (by simp) (by simp) (by simp) (by simp), x₂res]
  have hWlen : ((Keys.canonSGS O S).map Keys.permCode).flatten.length = N * tc := by
    rw [← levelsWords_end, length_levelsWords, orbCount_end, htc]
  refine ⟨?_, ?_, by rw [y₉res]; omega, ?_, fun c hc => ?_, ?_, ?_, ?_⟩
  · have hGT := GreedyW.time_le_zero N 0
    have eT : N * (EmitLevelW.time N + 8 + 2) = N * (EmitLevelW.time N + 10) := rfl
    clear * - hGT eT
    unfold time
    omega
  · have hcode : cosetKey O (ρ₀, S) = Keys.permCode (Keys.lexmin O (ρ₀, S)) ++
        (tc :: ((Keys.canonSGS O S).map Keys.permCode).flatten) := by
      rw [← htc]; rfl
    rw [y₉res, hcode]
    have hlen' : (Keys.permCode (Keys.lexmin O (ρ₀, S)) ++
        (tc :: ((Keys.canonSGS O S).map Keys.permCode).flatten)).length = lk := by
      rw [← hcode, hkeylen]
    refine ⟨by rw [hlen']; omega, by rw [hlen', hlow₉ FA (by omega), hx₂R], fun k hk => ?_⟩
    rw [hlen'] at hk
    by_cases hkN : k < N
    · rw [List.getElem_append_left (as := Keys.permCode (Keys.lexmin O (ρ₀, S)))
        (by rw [Keys.length_permCode]; exact hkN), Keys.getElem_permCode,
        hlow₉ _ (by omega), hx₂π k hkN]
    · rw [List.getElem_append_right (as := Keys.permCode (Keys.lexmin O (ρ₀, S)))
        (by rw [Keys.length_permCode]; omega)]
      by_cases hkN' : k = N
      · subst hkN'
        simp only [Keys.length_permCode, Nat.sub_self, List.getElem_cons_zero]
        rw [hlow₉ _ (by omega), hx₂tc]
      · have hpos : k - (Keys.permCode (Keys.lexmin O (ρ₀, S))).length = (k - N - 1) + 1 := by
          rw [Keys.length_permCode]; omega
        simp only [hpos, List.getElem_cons_succ]
        have hkW : k - N - 1 < ((Keys.canonSGS O S).map Keys.permCode).flatten.length := by
          rw [hWlen]; omega
        rw [show FA + 1 + k = FA + 2 + N + (k - N - 1) by omega, hwords₉ (k - N - 1) hkW,
          List.getD_eq_getElem ((Keys.canonSGS O S).map Keys.permCode).flatten 0 hkW]
  · clear * - hFR hlk hhi₂' hlkle hhi₉ hhi₆'
    unfold alloc
    omega
  · rw [hlow₉ c (by omega), hx₂low c (by omega), hmem₂ c hc, em₁]
  · rw [hkeep₉ pc (by simp) (by simp) (by simp) (by simp)]
    subst hx₂; wram_simp
    rw [k₈ pc (by simp) (by simp) (by simp), k₆ pc (by simp),
      g₅ pc (by simp) (by simp) (by simp) (by simp) (by simp),
      hk₄ pc (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp
    rw [k₂ pc (by simp), g₁ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hP]
  · rw [hkeep₉ beta (by simp) (by simp) (by simp) (by simp)]
    subst hx₂; wram_simp
    rw [k₈ beta (by simp) (by simp) (by simp), k₆ beta (by simp),
      g₅ beta (by simp) (by simp) (by simp) (by simp) (by simp),
      hk₄ beta (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp
    rw [k₂ beta (by simp), g₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hbeta]
  · rw [hkeep₉ half (by simp) (by simp) (by simp) (by simp)]
    subst hx₂; wram_simp
    rw [k₈ half (by simp) (by simp) (by simp), k₆ half (by simp),
      g₅ half (by simp) (by simp) (by simp) (by simp) (by simp),
      hk₄ half (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp
    rw [k₂ half (by simp), g₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hhalf]

/-- **The canonical key for every oracle.** The output of `CosetKeyW C` is `cosetKey O' (ρ, S)` for
every membership oracle `O'` (`cosetKey_oracle_indep`). -/
theorem exec_any (C : MembershipCode O) (O' : MembershipOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (rC C)) {N f : ℕ} {Cs : LCoset N} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hc : SW19W.LCosetAt w x.mem (x.regs pc) Cs f) (hfit : Fits w (f + alloc C N Cs.2.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N Cs.2.length) ∧
      WordListAt w y.mem (y.regs res) (cosetKey O' Cs) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc C N Cs.2.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pc = x.regs pc ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  rw [← cosetKey_oracle_indep O O' Cs]
  exact exec C hw x hf hbeta hhalf hc hfit

end CosetKeyW

end ShortestVectorLIP.WordRAM.SW19W
