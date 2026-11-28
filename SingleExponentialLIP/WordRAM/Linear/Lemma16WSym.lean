import SingleExponentialLIP.WordRAM.Linear.Lemma16W

/-!
# Lemma 16 on the word RAM: the symbol action

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) runs halving steps on states whose symbol
action is a chain of restrictions of Lemma 10's action `ρ` (`WordRAM/Linear/Lemma16W.lean`:
`symChain`, `rho0`). This file computes that action on the word RAM, exactly, on every matrix: no
multiplicativity or other validity is used. No numbered statement of the paper is proved here.

## Level F

* `halfList N b` (`lowList N` for `true`, `highList N` for `false`), `nodup_halfList`,
  `halfLo`, `getD_halfList` (the values of the half are `halfLo N b + c`), `halfLo_add_length`;
  `permAt_halfSym`: the permutation of a halved action is `Lemma10.restrictPerm` of the half.

## Programs

* `SymW` (`32 + kR CM CQ` registers, `kR` that of `RemoveRadicalW.RhoW`; roles `pg 0`, `pT 1`,
  `pR 2`, `pB 3`, `nB 4`, `beta 5`, `half 6`, `pbits 7`, `nbits 8`, `frontier 9`, `res 10`; the
  routines in the bank `32 + j`): `ρ g` by `RhoW`, then for each bit of the chain (`chainWords bs`)
  the half of the current degree `N` (read from the permutation; `N / 2` by division) as a word
  array (`RadicalRemovalW.IdFillW`) and its restriction (`RemoveRadicalW.RestrictPermW`).
  **`SymW.exec`**: the permutation `(symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2 g` (`PermAt`, fresh
  above the frontier). `time CM CQ d k Lg L m n = RhoW.time CM CQ d k Lg L + n (stepTime m + 2) + 20`,
  `alloc CM CQ d k L m n = RhoW.alloc CM CQ d k L + n stepAlloc m` with `stepTime m = 50 m + 100`,
  `stepAlloc m = 3 m + 1` for the degree `m` of `ρ` (`k` factors, digit bounds `Lg` on the matrix and
  `L` on the factor lists, `n` bits).
* `SymListW` (`32 + (32 + kR CM CQ)` registers; the same roles with `pl 0` for the matrices; `SymW`
  in the bank `32 + j`): **`SymListW.exec`**: `gens.map (symChain (rho0 …) bs).2` (`PermListAt` at the
  initial frontier: the length, one pointer per matrix, the permutations above), as
  `Lemma10W.PermsW` for the empty chain. `time … s = s (SymW.time … + 22) + 12`,
  `alloc … s = 1 + s + s SymW.alloc …` for `s` matrices.
* `RhoDataW` (the register file `64 + Lemma10W.bkSize K` of `Lemma10W.program K`): the empty list
  and `3^d`, then `Lemma10W.stage2`, `stage3`, `stage4`. **`RhoDataW.exec`**: `RhoDataAt` at
  `Lemma10W.pTs`, `pR`, `pB`, `nB`; every own register outside `RhoDataW.changed K` is kept
  (`keep_regs`: in particular Lemma 10's outputs), so it can run right after `Lemma10W.program K`.
  `time K S L = PowsW.time d + time2 + time3 + time4 + 20` and
  `alloc K S = 1 + (3^d + (3^d + 2^d)) + alloc2 + alloc3 + alloc4` (Lemma 10's stage bounds at the
  actual values).

All routines follow the allocation discipline of `docs/BIGNUM_BRIEF.md`. Hazard: cited codes are
called only inside `RhoW` and the stages of Lemma 10, which handle it; `SymW` writes memory only at
or above the frontier of the last call, after it returns; `SymListW` writes the pointer cells of its
output list after each call, outside the footprint of every permutation computed (as `PermsW`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.BalancedSplitF

/-! ### Level F: the halves of the symbols -/

section Halves

/-- The half of the symbols selected by a bit: `Ω₁ = lowList N` (`true`) or `Ω₂ = highList N`
(`false`). -/
def halfList (N : ℕ) : Bool → List (Fin N)
  | true => lowList N
  | false => highList N

/-- The halves have no repetition. -/
theorem nodup_halfList (N : ℕ) : ∀ b : Bool, (halfList N b).Nodup
  | true => nodup_lowList N
  | false => nodup_highList N

/-- The first symbol of a half. -/
def halfLo (N : ℕ) (b : Bool) : ℕ := if b then 0 else N / 2

/-- The number of symbols of a half. -/
theorem length_halfList (N : ℕ) (b : Bool) :
    (halfList N b).length = if b then N / 2 else N - N / 2 := by
  cases b
  · exact length_highList N
  · exact length_lowList N

/-- The symbols of a half are consecutive, from `halfLo N b`. -/
theorem getD_halfList (N : ℕ) (b : Bool) {c : ℕ} (hc : c < (halfList N b).length) :
    ((halfList N b).map Fin.val).getD c 0 = halfLo N b + c := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hc), List.getElem_map]
  cases b
  · simp only [halfList, highList, List.getElem_drop, List.getElem_finRange, Fin.val_cast,
      halfLo, Bool.false_eq_true, ite_false]
  · simp only [halfList, lowList, List.getElem_take, List.getElem_finRange, Fin.val_cast,
      halfLo, ite_true, Nat.zero_add]

/-- A half ends below the degree. -/
theorem halfLo_add_length (N : ℕ) (b : Bool) : halfLo N b + (halfList N b).length ≤ N := by
  rw [length_halfList]
  cases b
  · simp only [halfLo, Bool.false_eq_true, ite_false]; omega
  · simp only [halfLo, ite_true]; omega

/-- A half has at most `N` symbols. -/
theorem length_halfList_le (N : ℕ) (b : Bool) : (halfList N b).length ≤ N := by
  have := halfLo_add_length N b
  omega

variable {d : ℕ}

/-- **The permutation of a halved action** is the restriction of the permutation to the half. -/
theorem permAt_halfSym {w : ℕ} {m : ℕ → ℕ} {p F : ℕ} (s : SymAct d) (b : Bool)
    (g : GL (Fin d) ℤ)
    (h : PermAt w m p (Lemma10.restrictPerm (halfList s.1 b) (nodup_halfList s.1 b) (s.2 g)) F) :
    PermAt w m p ((halfSym s b).2 g) F := by
  cases b <;> exact h

end Halves

/-! ### `SymW`: the action of a chain on one matrix -/

namespace SymW

open RemoveRadicalW

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-- The number of registers of `RhoW`. -/
abbrev kR (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : ℕ :=
  32 + (32 + (96 + AltFactorsW.bk CM CQ))

/-- The bank of the routines: register `j` of a routine with `k ≤ kR CM CQ` registers is
register `32 + j`. -/
def bk (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {k : ℕ} (hk : k ≤ kR CM CQ)
    (j : Fin k) : Fin (32 + kR CM CQ) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem bk_injective (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {k : ℕ}
    (hk : k ≤ kR CM CQ) : (bk CM CQ hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bk] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem bk_ne (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {k : ℕ}
    (hk : k ≤ kR CM CQ) (j : Fin k) (i : Fin (32 + kR CM CQ)) (hi : i.val < 32) : bk CM CQ hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bk] at this
  omega

/-- `IdFillW` fits the bank. -/
theorem k7 (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : 7 ≤ kR CM CQ := by
  unfold kR; omega
/-- `RestrictPermW` fits the bank. -/
theorem k15 (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) : 15 ≤ kR CM CQ := by
  unfold kR; omega

section Regs

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- Input: the integer table of `g` (`IntMatTableAt`; preserved). -/
abbrev pg : Fin (32 + kR CM CQ) := ⟨0, by omega⟩
/-- Input: the factor generators `Ts` (`PermListListAt`; preserved). -/
abbrev pT : Fin (32 + kR CM CQ) := ⟨1, by omega⟩
/-- Input: the radical generators `gR` (`PermListAt`; preserved). -/
abbrev pR : Fin (32 + kR CM CQ) := ⟨2, by omega⟩
/-- Input: the indices `I_B` (a word array; preserved). -/
abbrev pB : Fin (32 + kR CM CQ) := ⟨3, by omega⟩
/-- Input: `|I_B|` (preserved). -/
abbrev nB : Fin (32 + kR CM CQ) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + kR CM CQ) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + kR CM CQ) := ⟨6, by omega⟩
/-- Input: the chain (`chainWords bs`, a word array; preserved). -/
abbrev pbits : Fin (32 + kR CM CQ) := ⟨7, by omega⟩
/-- Input: the length of the chain (preserved). -/
abbrev nbits : Fin (32 + kR CM CQ) := ⟨8, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + kR CM CQ) := ⟨9, by omega⟩
/-- Output: the address of the permutation (`PermAt`). -/
abbrev res : Fin (32 + kR CM CQ) := ⟨10, by omega⟩
/-- The index of the current bit. -/
abbrev ii : Fin (32 + kR CM CQ) := ⟨11, by omega⟩
/-- The address of the current permutation. -/
abbrev cur : Fin (32 + kR CM CQ) := ⟨12, by omega⟩
/-- The current degree. -/
abbrev nn : Fin (32 + kR CM CQ) := ⟨13, by omega⟩
/-- Constant two. -/
abbrev two : Fin (32 + kR CM CQ) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + kR CM CQ) := ⟨15, by omega⟩
/-- Half the current degree. -/
abbrev h2 : Fin (32 + kR CM CQ) := ⟨16, by omega⟩
/-- The first symbol of the half. -/
abbrev lo : Fin (32 + kR CM CQ) := ⟨17, by omega⟩
/-- The number of symbols of the half. -/
abbrev nl : Fin (32 + kR CM CQ) := ⟨18, by omega⟩
/-- The address of the word array of the half. -/
abbrev pl : Fin (32 + kR CM CQ) := ⟨19, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + kR CM CQ) := ⟨20, by omega⟩
/-- The current bit. -/
abbrev bb : Fin (32 + kR CM CQ) := ⟨21, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + kR CM CQ) := ⟨22, by omega⟩
/-- Bank register `RhoW.pg`. -/
abbrev qPg : Fin (32 + kR CM CQ) := ⟨32, by unfold kR; omega⟩
/-- Bank register `RhoW.pT`. -/
abbrev qT : Fin (32 + kR CM CQ) := ⟨33, by unfold kR; omega⟩
/-- Bank register `RhoW.pR`. -/
abbrev qR : Fin (32 + kR CM CQ) := ⟨34, by unfold kR; omega⟩
/-- Bank register `RhoW.pB`. -/
abbrev qB : Fin (32 + kR CM CQ) := ⟨35, by unfold kR; omega⟩
/-- Bank register `RhoW.nB`. -/
abbrev qNB : Fin (32 + kR CM CQ) := ⟨36, by unfold kR; omega⟩
/-- Bank register `RhoW.beta`. -/
abbrev qBeta : Fin (32 + kR CM CQ) := ⟨37, by unfold kR; omega⟩
/-- Bank register `RhoW.half`. -/
abbrev qHalf : Fin (32 + kR CM CQ) := ⟨38, by unfold kR; omega⟩
/-- Bank register `RhoW.frontier`. -/
abbrev qFr : Fin (32 + kR CM CQ) := ⟨39, by unfold kR; omega⟩
/-- Bank register `RhoW.res`. -/
abbrev qRes : Fin (32 + kR CM CQ) := ⟨40, by unfold kR; omega⟩
/-- Bank register `IdFillW.dst`. -/
abbrev iDst : Fin (32 + kR CM CQ) := ⟨32, by unfold kR; omega⟩
/-- Bank register `IdFillW.nn`. -/
abbrev iNn : Fin (32 + kR CM CQ) := ⟨33, by unfold kR; omega⟩
/-- Bank register `IdFillW.off`. -/
abbrev iOff : Fin (32 + kR CM CQ) := ⟨34, by unfold kR; omega⟩
/-- Bank register `RestrictPermW.pa`. -/
abbrev rPa : Fin (32 + kR CM CQ) := ⟨32, by unfold kR; omega⟩
/-- Bank register `RestrictPermW.pl`. -/
abbrev rPl : Fin (32 + kR CM CQ) := ⟨33, by unfold kR; omega⟩
/-- Bank register `RestrictPermW.nl`. -/
abbrev rNl : Fin (32 + kR CM CQ) := ⟨34, by unfold kR; omega⟩
/-- Bank register `RestrictPermW.frontier`. -/
abbrev rFr : Fin (32 + kR CM CQ) := ⟨35, by unfold kR; omega⟩
/-- Bank register `RestrictPermW.res`. -/
abbrev rRes : Fin (32 + kR CM CQ) := ⟨36, by unfold kR; omega⟩

end Regs

/-- Lemma 10's action `ρ g` (`RhoW`) at the frontier; its address in `cur`. -/
def rhoCode (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := ram[
  qPg ← pg; qT ← pT; qR ← pR; qB ← pB; qNB ← nB; qBeta ← beta; qHalf ← half; qFr ← frontier;
  ⟪(RhoW.program CM CQ).rename (bk CM CQ le_rfl)⟫; cur ← qRes; frontier ← qFr ]

/-- The half selected by the current bit: its first symbol in `lo`, its length in `nl`. -/
def head (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := ram[
  nn ← *cur; h2 ← nn / two; t ← pbits + ii; bb ← *t;
  if bb = one then [ lo ← zero; nl ← h2 ] else [ lo ← h2; nl ← nn - h2 ] ]

/-- The half as a word array at the frontier (`IdFillW`) and the restriction of the current
permutation to it (`RestrictPermW`); the next bit. -/
def tail (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := ram[
  pl ← frontier; iDst ← pl; iNn ← nl; iOff ← lo;
  ⟪RadicalRemovalW.IdFillW.program.rename (bk CM CQ (k7 CM CQ))⟫;
  frontier ← pl + nl; rPa ← cur; rPl ← pl; rNl ← nl; rFr ← frontier;
  ⟪RestrictPermW.program.rename (bk CM CQ (k15 CM CQ))⟫;
  cur ← rRes; frontier ← rFr; ii ← ii + one ]

/-- One bit of the chain. -/
def step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := ram[ ⟪head CM CQ⟫; ⟪tail CM CQ⟫ ]

/-- All bits of the chain. -/
def loop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := .loop (.lt ii nbits) (step CM CQ)

/-- **The action of a chain of halvings on a matrix** (refines
`(symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2 g`): `ρ g`, then one restriction per bit. -/
def program (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + kR CM CQ) := ram[
  one ← #1; two ← #2; zero ← #0; ⟪rhoCode CM CQ⟫; ii ← #0; ⟪loop CM CQ⟫; res ← cur ]

/-- The instruction bound of one bit, for a degree at most `m`. -/
def stepTime (m : ℕ) : ℕ := 50 * m + 100

/-- The cells allocated by one bit, for a degree at most `m`. -/
def stepAlloc (m : ℕ) : ℕ := 3 * m + 1

/-- **The instruction bound**, for dimension `d`, `k` factors whose lists `Tsᵢ ++ gR` have at
most `L` entries, a digit bound `Lg` on the entries of the matrix, the degree `m` of `ρ` and a
chain of `n` bits. -/
def time (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k Lg L m n : ℕ) : ℕ :=
  RhoW.time CM CQ d k Lg L + n * (stepTime m + 2) + 20

/-- **The cells allocated.** -/
def alloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k L m n : ℕ) : ℕ :=
  RhoW.alloc CM CQ d k L + n * stepAlloc m

/-! #### The half -/

set_option maxHeartbeats 4000000 in
/-- **The half selected by a bit.** -/
theorem head_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (y : Data (32 + kR CM CQ)) {C N P i : ℕ} {b : Bool} (hcur : y.regs cur = C) (hN : y.mem C = N)
    (hpb : y.regs pbits = P) (hii : y.regs ii = i) (hbit : y.mem (P + i) = if b then 1 else 0)
    (hone : y.regs one = 1) (htwo : y.regs two = 2) (hzero : y.regs zero = 0)
    (hfP : Fits w (P + i)) (hfN : Fits w N) :
    ∃ z, ExecWithin w (head CM CQ) y z 9 ∧ z.regs nn = N ∧ z.regs lo = halfLo N b ∧
      z.regs nl = (halfList N b).length ∧ z.mem = y.mem ∧
      ∀ r : Fin (32 + kR CM CQ), r ≠ nn → r ≠ h2 → r ≠ t → r ≠ bb → r ≠ lo → r ≠ nl →
        z.regs r = y.regs r := by
  have fh : Fits w (N / 2) := hfN.of_le (Nat.div_le_self _ _)
  have fs : Fits w (N - N / 2) := hfN.of_le (Nat.sub_le _ _)
  have f₀ : Fits w 0 := fits_zero w
  cases b
  · have hb : y.mem (P + i) = 0 := hbit
    unfold head
    wram_exec [hcur, hN, htwo, hpb, hii, hb, hone]
    refine ⟨by wram_simp, by wram_simp; rfl, ?_, by wram_simp, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    · wram_simp
      rw [length_halfList]
      rfl
    · wram_simp
  · have hb : y.mem (P + i) = 1 := hbit
    unfold head
    wram_exec [hcur, hN, htwo, hpb, hii, hb, hone, hzero]
    refine ⟨by wram_simp, by wram_simp; rfl, ?_, by wram_simp, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    · wram_simp
      rw [length_halfList]
      rfl
    · wram_simp

/-! #### The restriction to the half -/

/-- The instruction bound of `tail`, for a degree at most `N`. -/
def tailTime (N : ℕ) : ℕ := 44 * N + 60

set_option maxHeartbeats 8000000 in
/-- **The restriction to a half.** With the current permutation `σ` (degree `N`) at `cur` below the
frontier `F`, the first symbol and the length of the half `halfList N b` in `lo` and `nl`, and
`F + stepAlloc N` fitting a word, `tail` writes the half at `F` (`IdFillW`) and its restriction
`Lemma10.restrictPerm (halfList N b) … σ` at `F + |half| + N` (`RestrictPermW`, its address in
`cur`), and advances the bit index. Memory below `F` and the own registers other than `cur`,
`frontier`, `pl`, `ii` are unchanged. -/
theorem tail_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (y : Data (32 + kR CM CQ)) {N C F : ℕ} {σ : Equiv.Perm (Fin N)} (b : Bool)
    (hcur : y.regs cur = C) (hF : y.regs frontier = F) (hlo : y.regs lo = halfLo N b)
    (hnl : y.regs nl = (halfList N b).length) (hone : y.regs one = 1)
    (hP : PermAt w y.mem C σ F) (hfii : Fits w (y.regs ii + 1))
    (hfit : Fits w (F + stepAlloc N)) :
    ∃ z, ExecWithin w (tail CM CQ) y z (tailTime N) ∧
      z.regs cur = F + (halfList N b).length + N ∧
      PermAt w z.mem (F + (halfList N b).length + N)
        (Lemma10.restrictPerm (halfList N b) (nodup_halfList N b) σ) (z.regs frontier) ∧
      z.regs frontier = F + (halfList N b).length + RestrictPermW.alloc N (halfList N b).length ∧
      (∀ c < F, z.mem c = y.mem c) ∧ z.regs ii = y.regs ii + 1 ∧
      ∀ r : Fin (32 + kR CM CQ), r.val < 32 → r ≠ cur → r ≠ frontier → r ≠ pl → r ≠ ii →
        z.regs r = y.regs r := by
  have hlN : (halfList N b).length ≤ N := length_halfList_le N b
  have hlo' : halfLo N b + (halfList N b).length ≤ N := halfLo_add_length N b
  have hCF : C + 1 + N ≤ F := hP.1
  have hsa : stepAlloc N = 3 * N + 1 := rfl
  have fF : Fits w (F + (halfList N b).length) := hfit.of_le (by omega)
  obtain ⟨I, hI⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hI] at hfii ⊢
  unfold tail
  wram_exec [hF, hnl, hlo]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → r ≠ pl → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ iDst := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ iNn := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ iOff := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  have y₁pl : y₁.regs pl = F := by subst hy₁; wram_simp [hF]
  obtain ⟨y₂, hy₂, hfill₂, hout₂, -, -, -, hfr₂⟩ :=
    RadicalRemovalW.IdFillW.exec_rename (bk CM CQ (k7 CM CQ)) (bk_injective CM CQ (k7 CM CQ)) y₁
      (w := w) (DST := F) (n := (halfList N b).length) (OFF := halfLo N b)
      (F := F + (halfList N b).length + N)
      (by show y₁.regs iDst = F; subst hy₁; wram_simp [hF])
      (by show y₁.regs iNn = (halfList N b).length; subst hy₁; wram_simp [hnl])
      (by show y₁.regs iOff = halfLo N b; subst hy₁; wram_simp [hlo])
      (by omega) (by omega) (hfit.of_le (by omega))
  have k₂ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → y₂.regs r = y₁.regs r :=
    fun r hr => hfr₂ r fun q => bk_ne CM CQ (k7 CM CQ) q r hr
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hout₂ c (Or.inl hc), em₁]
  have y₂pl : y₂.regs pl = F := by rw [k₂ pl (by simp), y₁pl]
  have y₂nl : y₂.regs nl = (halfList N b).length := by
    rw [k₂ nl (by simp), g₁ nl (by simp) (by simp), hnl]
  have y₂cur : y₂.regs cur = C := by rw [k₂ cur (by simp), g₁ cur (by simp) (by simp), hcur]
  have y₂ii : y₂.regs ii = I := by rw [k₂ ii (by simp), g₁ ii (by simp) (by simp), hI]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), g₁ one (by simp) (by simp), hone]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂pl, y₂nl, y₂cur]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → r ≠ frontier → y₃.regs r = y₂.regs r := by
    intro r hr h₁
    have n₁ : r ≠ rPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ rPl := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ rNl := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ rFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₃
    wram_simp
  have hW : WordsAt y₃.mem F ((halfList N b).map Fin.val) (F + (halfList N b).length) := by
    refine ⟨by rw [List.length_map], fun a ha => ?_⟩
    rw [List.length_map] at ha
    rw [em₃, hfill₂ a ha, getD_halfList N b ha]
  have hP₃ : PermAt w y₃.mem C σ (F + (halfList N b).length) :=
    (hP.mono_mem fun c hc => by rw [em₃, m₂ c hc]).mono (by omega)
  obtain ⟨y₄, hy₄, hres₄, hP₄, hfr₄, hm₄, -, -, -, hout₄⟩ :=
    RestrictPermW.exec_rename (bk CM CQ (k15 CM CQ)) (bk_injective CM CQ (k15 CM CQ)) y₃
      (w := w) (N := N) (f := F + (halfList N b).length) (P := F) (σ := σ) (l := halfList N b)
      (nodup_halfList N b)
      (by show y₃.regs rFr = F + (halfList N b).length; subst hy₃; wram_simp [y₂pl, y₂nl])
      (by show PermAt w y₃.mem (y₃.regs rPa) σ (F + (halfList N b).length)
          rw [show y₃.regs rPa = C by subst hy₃; wram_simp [y₂cur]]; exact hP₃)
      (by show y₃.regs rPl = F; subst hy₃; wram_simp [y₂pl])
      (by show y₃.regs rNl = (halfList N b).length; subst hy₃; wram_simp [y₂nl])
      hW (hfit.of_le (by unfold RestrictPermW.alloc; omega))
  have k₄ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → y₄.regs r = y₃.regs r :=
    fun r hr => hout₄ r fun q => bk_ne CM CQ (k15 CM CQ) q r hr
  have hres₄' : y₄.regs rRes = F + (halfList N b).length + N := hres₄
  have hfr₄' : y₄.regs rFr = F + (halfList N b).length +
      RestrictPermW.alloc N (halfList N b).length := hfr₄
  have y₄ii : y₄.regs ii = I := by
    rw [k₄ ii (by simp), g₃ ii (by simp) (by simp), y₂ii]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by simp), g₃ one (by simp) (by simp), y₂one]
  refine WP.of_execWithin hy₄ ?_
  wram_exec [hres₄', hfr₄', y₄ii, y₄one]
  refine ⟨by unfold tailTime RadicalRemovalW.IdFillW.time RestrictPermW.time; omega,
    by wram_simp, ?_, by wram_simp, fun c hc => ?_, by wram_simp, fun r hr h₁ h₂ h₃ h₄ => ?_⟩
  · have hP₄' : PermAt w y₄.mem (F + (halfList N b).length + N)
        (Lemma10.restrictPerm (halfList N b) (nodup_halfList N b) σ) (y₄.regs rFr) := hP₄
    rw [hfr₄'] at hP₄'
    wram_simp
    exact hP₄'
  · wram_simp
    rw [hm₄ c (by omega), em₃, m₂ c hc]
  · wram_simp
    rw [k₄ r hr, g₃ r hr h₂, k₂ r hr, g₁ r hr h₃]

/-! #### Lemma 10's action -/

set_option maxHeartbeats 8000000 in
/-- **Lemma 10's action on the matrix** (`RhoW`): `ρ g = (rho0 …).2 g` at the address left in
`cur`, fresh above `f`. -/
theorem rhoCode_exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + kR CM CQ)) {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f Lg L : ℕ}
    {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hρ : RhoDataAt OM P16 O15 O11 O6 OQ w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hfit : Fits w (f + RhoW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L)) :
    ∃ y, ExecWithin w (rhoCode CM CQ) x y
        (RhoW.time CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length Lg L + 10) ∧
      PermAt w y.mem (y.regs cur) ((rho0 OM P16 O15 O11 O6 OQ S).2 g) (y.regs frontier) ∧
      f ≤ y.regs cur ∧
      y.regs frontier ≤ f + RhoW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (32 + kR CM CQ), r.val < 32 → r ≠ cur → r ≠ frontier → y.regs r = x.regs r := by
  obtain ⟨hTs, hR, hB, hnB⟩ := hρ
  unfold rhoCode
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ qPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ qT := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ qR := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ qB := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ qNB := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ qBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ qHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ qFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  obtain ⟨y₁, hy₁, hP₁, hlo₁, hhi₁, hm₁, -, hout₁⟩ :=
    RhoW.exec_rename CM CQ (bk CM CQ le_rfl) (bk_injective CM CQ le_rfl) hw x₁ (f := f) (Lg := Lg)
      (L := L) (PB := x.regs pB) (g := g) (Ts := Lemma10.factorsF P16 O15 O11 O6 S)
      (gR := RadicalRemoval.radicalPerms P16 S)
      (by show x₁.regs qFr = f; subst hx₁; wram_simp [hf])
      (by show x₁.regs qBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs qHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show IntMatTableAt w x₁.mem (x₁.regs qPg) g.1 f
          rw [em₁, show x₁.regs qPg = x.regs pg by subst hx₁; wram_simp]; exact hg)
      hLg
      (by show PermListListAt w x₁.mem (x₁.regs qT) (Lemma10.factorsF P16 O15 O11 O6 S) f
          rw [em₁, show x₁.regs qT = x.regs pT by subst hx₁; wram_simp]; exact hTs)
      (by show PermListAt w x₁.mem (x₁.regs qR) (RadicalRemoval.radicalPerms P16 S) f
          rw [em₁, show x₁.regs qR = x.regs pR by subst hx₁; wram_simp]; exact hR)
      hL
      (by show x₁.regs qB = x.regs pB; subst hx₁; wram_simp)
      (by show x₁.regs qNB = _; rw [show x₁.regs qNB = x.regs nB by subst hx₁; wram_simp]
          exact hnB)
      (by rw [em₁]; exact hB) hfit
  obtain ⟨Rr, hRr⟩ : ∃ p, y₁.regs qRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs qFr = v := ⟨_, rfl⟩
  have hP₁' : PermAt w y₁.mem Rr ((rho0 OM P16 O15 O11 O6 OQ S).2 g) F₁ := by
    rw [← hRr, ← hF₁]; exact hP₁
  have hlo₁' : f ≤ Rr := by rw [← hRr]; exact hlo₁
  have hhi₁' : F₁ ≤ f + RhoW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L := by
    rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin (32 + kR CM CQ), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => bk_ne CM CQ le_rfl q r hr
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hRr, hF₁]
  refine ⟨by wram_simp; exact hP₁', by wram_simp; exact hlo₁',
    by wram_simp; exact hhi₁', fun c hc => by wram_simp; rw [hm₁ c hc, em₁],
    fun r hr h₁ h₂ => ?_⟩
  wram_simp
  rw [k₁ r hr, g₁ r hr]

/-! #### The loop over the bits -/

/-- The invariant of the loop after `i` bits: the permutation of the prefix chain at `cur`. -/
def Inv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ)
    (x : Data (32 + kR CM CQ)) {d : ℕ} (s₀ : SymAct d) (g : GL (Fin d) ℤ) (bs : List Bool)
    (f F₁ : ℕ) (i : ℕ) (y : Data (32 + kR CM CQ)) : Prop :=
  (∀ r : Fin (32 + kR CM CQ), r.val < 9 → y.regs r = x.regs r) ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs zero = 0 ∧ f ≤ y.regs cur ∧
    PermAt w y.mem (y.regs cur) ((symChain s₀ (bs.take i)).2 g) (y.regs frontier) ∧
    y.regs frontier ≤ F₁ + i * stepAlloc s₀.1 ∧ (∀ c < f, y.mem c = x.mem c)

set_option maxHeartbeats 8000000 in
/-- **One bit.** -/
theorem body_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    {x : Data (32 + kR CM CQ)} {d : ℕ} {s₀ : SymAct d} {g : GL (Fin d) ℤ} {bs : List Bool}
    {f F₁ : ℕ} (hbits : WordsAt x.mem (x.regs pbits) (chainWords bs) f)
    (hfit : Fits w (F₁ + bs.length * stepAlloc s₀.1))
    (y : Data (32 + kR CM CQ)) (hy : Inv CM CQ w x s₀ g bs f F₁ (y.regs ii) y)
    (hlt : y.regs ii < bs.length) :
    ∃ z, ExecWithin w (step CM CQ) y z (stepTime s₀.1) ∧
      Inv CM CQ w x s₀ g bs f F₁ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hkeep, hone, htwo, hzero, hcurf, hperm, hfr, hmem⟩ := hy
  obtain ⟨C, hC⟩ : ∃ C, y.regs cur = C := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hC, hF] at hperm
  rw [hC] at hcurf
  rw [hF] at hfr
  have hNm : (symChain s₀ (bs.take i)).1 ≤ s₀.1 := symChain_fst_le s₀ _
  have hCF : C + 1 + (symChain s₀ (bs.take i)).1 ≤ F := hperm.1
  have hN : y.mem C = (symChain s₀ (bs.take i)).1 := hperm.2.1
  have hsa : stepAlloc s₀.1 = 3 * s₀.1 + 1 := rfl
  have hsa' : stepAlloc (symChain s₀ (bs.take i)).1 = 3 * (symChain s₀ (bs.take i)).1 + 1 := rfl
  have hmulA : (i + 1) * stepAlloc s₀.1 ≤ bs.length * stepAlloc s₀.1 :=
    Nat.mul_le_mul_right _ hlt
  have hmulA' : (i + 1) * stepAlloc s₀.1 = i * stepAlloc s₀.1 + stepAlloc s₀.1 := Nat.succ_mul _ _
  have fFa : Fits w (F + stepAlloc (symChain s₀ (bs.take i)).1) := hfit.of_le (by omega)
  have hpb : y.regs pbits = x.regs pbits := hkeep pbits (by simp)
  have hPf : x.regs pbits + bs.length ≤ f := by
    have := hbits.1
    rw [length_chainWords] at this
    exact this
  have hbit : y.mem (x.regs pbits + i) = if bs[i] then 1 else 0 := by
    rw [hmem _ (by omega), hbits.2 i (by rw [length_chainWords]; exact hlt), getD_chainWords hlt]
  have fP : Fits w (x.regs pbits + i) := fFa.of_le (by omega)
  have fN : Fits w (symChain s₀ (bs.take i)).1 := fFa.of_le (by omega)
  obtain ⟨y₁, hy₁, -, hlo₁, hnl₁, hm₁, hr₁⟩ :=
    head_exec CM CQ y (C := C) (N := (symChain s₀ (bs.take i)).1) (P := x.regs pbits) (i := i)
      (b := bs[i]) hC hN hpb hi hbit hone htwo hzero fP fN
  have y₁cur : y₁.regs cur = C := by
    rw [hr₁ cur (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hC]
  have y₁fr : y₁.regs frontier = F := by
    rw [hr₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hF]
  have y₁one : y₁.regs one = 1 := by
    rw [hr₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have y₁ii : y₁.regs ii = i := by
    rw [hr₁ ii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hi]
  have hP₁ : PermAt w y₁.mem C ((symChain s₀ (bs.take i)).2 g) F := by rw [hm₁]; exact hperm
  obtain ⟨y₂, hy₂, hcur₂, hP₂, hfr₂, hm₂, hii₂, hr₂⟩ :=
    tail_exec CM CQ y₁ (N := (symChain s₀ (bs.take i)).1) (C := C) (F := F)
      (σ := (symChain s₀ (bs.take i)).2 g) bs[i] y₁cur y₁fr hlo₁ hnl₁ y₁one hP₁
      (by rw [y₁ii]; exact fFa.of_le (by omega)) fFa
  have hlN := length_halfList_le (symChain s₀ (bs.take i)).1 bs[i]
  have hRA : RestrictPermW.alloc (symChain s₀ (bs.take i)).1
      (halfList (symChain s₀ (bs.take i)).1 bs[i]).length =
      (symChain s₀ (bs.take i)).1 + 1 + (halfList (symChain s₀ (bs.take i)).1 bs[i]).length :=
    rfl
  unfold step
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.of_execWithin hy₂ ?_
  refine ⟨by unfold stepTime tailTime; omega, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c hc => ?_⟩, by rw [hii₂, y₁ii]⟩
  · rw [hr₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      hr₁ r (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)), hkeep r hr]
  · rw [hr₂ one (by simp) (by simp) (by simp) (by simp) (by simp), y₁one]
  · rw [hr₂ two (by simp) (by simp) (by simp) (by simp) (by simp),
      hr₁ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htwo]
  · rw [hr₂ zero (by simp) (by simp) (by simp) (by simp) (by simp),
      hr₁ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
  · rw [hcur₂]; omega
  · rw [hcur₂, symChain_take_succ s₀ hlt]
    exact permAt_halfSym _ bs[i] g hP₂
  · rw [hfr₂, hRA]
    omega
  · rw [hm₂ c (by omega), hm₁]
    exact hmem c hc

set_option maxHeartbeats 8000000 in
/-- **The action of a chain of halvings on a matrix** (refines
`(symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2 g` exactly, for every matrix `g` and chain `bs`).
With the matrix `g` at `pg` (`IntMatTableAt`, entries of at most `Lg` digits), the data of Lemma
10's action at `pT`, `pR`, `pB`, `nB` (`RhoDataAt`; the lists `Tsᵢ ++ gR` of at most `L` entries),
the chain at `pbits` (`chainWords bs`, its length in `nbits`), all below the frontier `f`, the
radix in `beta`, `w / 2` in `half`, `w ≥ 2`, and `f + alloc …` fitting a word, the program computes
`ρ g` (`RhoW`, calling the membership code `CM` and the [LST26] code `CQ` as Lemma 10's `ρ` calls
the oracles) and restricts it to the half selected by each bit, and leaves the permutation at the
address in `res` (`PermAt`, fresh above `f`), within `time …` instructions. Memory below `f` and
the input registers are unchanged. -/
theorem exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + kR CM CQ)) {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f Lg L : ℕ}
    {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ} {bs : List Bool}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hg : IntMatTableAt w x.mem (x.regs pg) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hρ : RhoDataAt OM P16 O15 O11 O6 OQ w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hbits : WordsAt x.mem (x.regs pbits) (chainWords bs) f) (hnbits : x.regs nbits = bs.length)
    (hfit : Fits w (f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length)) :
    ∃ y, ExecWithin w (program CM CQ) x y (time CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length
        Lg L (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length) ∧
      PermAt w y.mem (y.regs res) ((symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2 g)
        (y.regs frontier) ∧
      f ≤ y.regs res ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
        (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + kR CM CQ), i.val < 9 → y.regs i = x.regs i := by
  set s₀ := rho0 OM P16 O15 O11 O6 OQ S with hs₀
  have hm₀ : s₀.1 = (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m := rfl
  set A := RhoW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L with hA
  have hal : alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length =
      A + bs.length * stepAlloc s₀.1 := rfl
  rw [hal] at hfit
  have f₁ : Fits w 1 := fits_one (by omega)
  have f₂ : Fits w 2 := (fits_self w).of_le hw
  have f₀ : Fits w 0 := fits_zero w
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + kR CM CQ), r ≠ one → r ≠ two → r ≠ zero → x₁.regs r = x.regs r := by
    intro r h₁ h₂ h₃
    subst hx₁
    wram_simp
  have x₁ρ : RhoDataAt OM P16 O15 O11 O6 OQ w x₁.mem S (x₁.regs pT) (x₁.regs pR) (x₁.regs pB)
      (x₁.regs nB) f := by
    rw [em₁, g₁ pT (by simp) (by simp) (by simp), g₁ pR (by simp) (by simp) (by simp),
      g₁ pB (by simp) (by simp) (by simp), g₁ nB (by simp) (by simp) (by simp)]
    exact hρ
  obtain ⟨y₁, hy₁, hP₁, hc₁, hhi₁, hm₁, hr₁⟩ :=
    rhoCode_exec CM CQ hw x₁ (Lg := Lg) (L := L) (S := S) (g := g)
      (by rw [g₁ frontier (by simp) (by simp) (by simp), hf])
      (by rw [g₁ beta (by simp) (by simp) (by simp), hbeta])
      (by rw [g₁ half (by simp) (by simp) (by simp), hhalf])
      (by rw [em₁, g₁ pg (by simp) (by simp) (by simp)]; exact hg) hLg x₁ρ hL
      (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hP₁ hhi₁
  have hfF₁ : f ≤ F₁ := by have := hP₁.1; omega
  refine WP.of_execWithin hy₁ ?_
  wram_exec
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have g₂ : ∀ r : Fin (32 + kR CM CQ), r ≠ ii → y₂.regs r = y₁.regs r := by
    intro r h₁
    subst hy₂
    wram_simp
  have hii₂ : y₂.regs ii = 0 := by subst hy₂; wram_simp
  have hI₂ : Inv CM CQ w x s₀ g bs f F₁ (y₂.regs ii) y₂ := by
    rw [hii₂]
    refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
    · rw [g₂ r (Fin.ne_of_val_ne (by simp; omega)), hr₁ r (by omega)
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
        g₁ r (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]
    · rw [g₂ one (by simp), hr₁ one (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
    · rw [g₂ two (by simp), hr₁ two (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
    · rw [g₂ zero (by simp), hr₁ zero (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
    · rw [g₂ cur (by simp)]; exact hc₁
    · rw [g₂ cur (by simp), g₂ frontier (by simp), hF₁, em₂]
      exact hP₁
    · rw [g₂ frontier (by simp), hF₁]; omega
    · rw [em₂, hm₁ c hc, em₁]
  have hnb : ∀ y, Inv CM CQ w x s₀ g bs f F₁ (y.regs ii) y → y.regs nbits = bs.length :=
    fun y hy => (hy.1 nbits (by simp)).trans hnbits
  obtain ⟨y₃, hy₃, hI₃, -⟩ := ExecWithin.loop_count (w := w) (index := ii) (limit := nbits)
    (body := step CM CQ) (N := bs.length)
    (T := stepTime (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m)
    (Inv CM CQ w x s₀ g bs f F₁) hnb
    (fun y hy hlt => body_step CM CQ hbits (hfit.of_le (by omega)) y hy hlt)
    (by rw [hii₂]; exact Nat.zero_le _) hI₂
  rw [hii₂, Nat.sub_zero] at hy₃
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨hkeep₃, -, -, -, hc₃, hP₃, hfr₃, hm₃⟩ := hI₃
  rw [List.take_length] at hP₃
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hP₃, by wram_simp; exact hc₃, ?_, ?_,
    fun c hc => by wram_simp; exact hm₃ c hc, fun i hi => ?_⟩
  · wram_simp
    have := hP₃.1
    omega
  · wram_simp
    rw [hal]
    omega
  · have n₁ : i ≠ res := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    exact hkeep₃ i hi

/-- **`SymW.exec` on renamed registers.** -/
theorem exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r w : ℕ}
    (gr : Fin (32 + kR CM CQ) → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r)
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f Lg L : ℕ}
    {S : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ} {bs : List Bool}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hg : IntMatTableAt w x.mem (x.regs (gr pg)) g.1 f)
    (hLg : ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hρ : RhoDataAt OM P16 O15 O11 O6 OQ w x.mem S (x.regs (gr pT)) (x.regs (gr pR))
      (x.regs (gr pB)) (x.regs (gr nB)) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hbits : WordsAt x.mem (x.regs (gr pbits)) (chainWords bs) f)
    (hnbits : x.regs (gr nbits) = bs.length)
    (hfit : Fits w (f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length)) :
    ∃ y, ExecWithin w ((program CM CQ).rename gr) x y
        (time CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length Lg L
          (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length) ∧
      PermAt w y.mem (y.regs (gr res)) ((symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2 g)
        (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
        (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (32 + kR CM CQ), i.val < 9 → y.regs (gr i) = x.regs (gr i)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec CM CQ hw (x.comap gr) hf hbeta hhalf hg hLg hρ hL hbits
      hnbits hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SymW

/-! ### `SymListW`: the action of a chain on a list of matrices -/

namespace SymListW

open RemoveRadicalW

variable {OM : MembershipOracle} {OQ : SimpleQuotientRepOracle}

/-- The bank of `SymW`: register `j` is register `32 + j`. -/
def sbk (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (j : Fin (32 + SymW.kR CM CQ)) :
    Fin (32 + (32 + SymW.kR CM CQ)) := ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem sbk_injective (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    (sbk CM CQ).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [sbk] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem sbk_ne (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ)
    (j : Fin (32 + SymW.kR CM CQ)) (i : Fin (32 + (32 + SymW.kR CM CQ))) (hi : i.val < 32) :
    sbk CM CQ j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [sbk] at this
  omega

section Regs

variable {CM : MembershipCode OM} {CQ : SimpleQuotientRepCode OQ}

/-- Input: the matrices (`GLListAt`; preserved). -/
abbrev pl : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨0, by omega⟩
/-- Input: the factor generators `Ts` (`PermListListAt`; preserved). -/
abbrev pT : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨1, by omega⟩
/-- Input: the radical generators `gR` (`PermListAt`; preserved). -/
abbrev pR : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨2, by omega⟩
/-- Input: the indices `I_B` (a word array; preserved). -/
abbrev pB : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨3, by omega⟩
/-- Input: `|I_B|` (preserved). -/
abbrev nB : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨4, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨5, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨6, by omega⟩
/-- Input: the chain (`chainWords bs`; preserved). -/
abbrev pbits : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨7, by omega⟩
/-- Input: the length of the chain (preserved). -/
abbrev nbits : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨8, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨9, by omega⟩
/-- Output: the address of the list of permutations, the initial frontier. -/
abbrev res : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨10, by omega⟩
/-- The number of matrices. -/
abbrev n : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨11, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨12, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨13, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨14, by omega⟩
/-- The address of the first pointer of the input list. -/
abbrev pl1 : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨15, by omega⟩
/-- The address of the first pointer of the output list. -/
abbrev res1 : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨16, by omega⟩
/-- Bank register `SymW.pg`. -/
abbrev wPg : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨32, by omega⟩
/-- Bank register `SymW.pT`. -/
abbrev wT : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨33, by omega⟩
/-- Bank register `SymW.pR`. -/
abbrev wR : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨34, by omega⟩
/-- Bank register `SymW.pB`. -/
abbrev wB : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨35, by omega⟩
/-- Bank register `SymW.nB`. -/
abbrev wNB : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨36, by omega⟩
/-- Bank register `SymW.beta`. -/
abbrev wBeta : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨37, by omega⟩
/-- Bank register `SymW.half`. -/
abbrev wHalf : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨38, by omega⟩
/-- Bank register `SymW.pbits`. -/
abbrev wBits : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨39, by omega⟩
/-- Bank register `SymW.nbits`. -/
abbrev wNbits : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨40, by omega⟩
/-- Bank register `SymW.frontier`. -/
abbrev wFr : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨41, by omega⟩
/-- Bank register `SymW.res`. -/
abbrev wRes : Fin (32 + (32 + SymW.kR CM CQ)) := ⟨42, by omega⟩

end Regs

/-- One matrix: its permutation by `SymW` at the frontier, and its pointer in the output. -/
def body (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (32 + SymW.kR CM CQ)) := ram[
  t ← pl1 + kk; t ← *t; wPg ← t; wT ← pT; wR ← pR; wB ← pB; wNB ← nB; wBeta ← beta;
  wHalf ← half; wBits ← pbits; wNbits ← nbits; wFr ← frontier;
  ⟪(SymW.program CM CQ).rename (sbk CM CQ)⟫;
  frontier ← wFr; t ← res1 + kk; *t ← wRes; kk ← kk + one ]

/-- All matrices. -/
def loop (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (32 + SymW.kR CM CQ)) := .loop (.lt kk n) (body CM CQ)

/-- **The action of a chain of halvings on a list of matrices** (refines
`gens.map (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2`): reserve the output list (the length and
one pointer per matrix) at the frontier, then write the permutations above it. -/
def program (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) :
    Code .standard (32 + (32 + SymW.kR CM CQ)) := ram[
  one ← #1; res ← frontier; n ← *pl; *res ← n; pl1 ← pl + one; res1 ← res + one;
  frontier ← res1 + n; kk ← #0; ⟪loop CM CQ⟫ ]

/-- The instruction bound of one matrix (`SymW.time`). -/
def bodyTime (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k Lg L m nb : ℕ) : ℕ :=
  SymW.time CM CQ d k Lg L m nb + 20

/-- **The instruction bound** for `s` matrices (dimension `d`, `k` factors, digit bounds `Lg` on
the matrices and `L` on the factor lists, degree `m` of `ρ`, a chain of `nb` bits). -/
def time (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k Lg L m nb s : ℕ) : ℕ :=
  s * (bodyTime CM CQ d k Lg L m nb + 2) + 12

/-- **The cells allocated**: the output list and the permutations with their scratch. -/
def alloc (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (d k L m nb s : ℕ) : ℕ :=
  1 + s + s * SymW.alloc CM CQ d k L m nb

/-- The invariant after `k` matrices, with `A` the allocation of one call of `SymW` and `σ` the
action. -/
def Inv (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) (w : ℕ)
    (x : Data (32 + (32 + SymW.kR CM CQ))) {d : ℕ} (σ : SymAct d) (gs : List (GL (Fin d) ℤ))
    (f A : ℕ) (k : ℕ) (y : Data (32 + (32 + SymW.kR CM CQ))) : Prop :=
  (∀ i : Fin (32 + (32 + SymW.kR CM CQ)), i.val < 9 → y.regs i = x.regs i) ∧ y.regs res = f ∧
    y.regs n = gs.length ∧ y.regs one = 1 ∧ y.regs pl1 = x.regs pl + 1 ∧
    y.regs res1 = f + 1 ∧ f + 1 + gs.length ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 1 + gs.length + k * A ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = gs.length ∧
    ∀ j (hj : j < gs.length), j < k →
      PermAt w y.mem (y.mem (f + 1 + j)) (σ.2 gs[j]) (y.regs frontier) ∧
        f + 1 + gs.length ≤ y.mem (f + 1 + j)

set_option maxHeartbeats 8000000 in
/-- **One matrix.** -/
theorem body_step (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ}
    (hw : 2 ≤ w) {x : Data (32 + (32 + SymW.kR CM CQ))} {P16 : QuotientSolvableRadicalOracle}
    {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
    {d f Lg L : ℕ} {S : List (GL (Fin d) ℤ)} {gs : List (GL (Fin d) ℤ)} {bs : List Bool}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hgs : GLListAt w x.mem (x.regs pl) gs f)
    (hLg : ∀ g ∈ gs, ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hρ : RhoDataAt OM P16 O15 O11 O6 OQ w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hbits : WordsAt x.mem (x.regs pbits) (chainWords bs) f) (hnbits : x.regs nbits = bs.length)
    (hfit : Fits w (f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gs.length))
    (y : Data (32 + (32 + SymW.kR CM CQ)))
    (hy : Inv CM CQ w x (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs) gs f
      (SymW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
        (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length) (y.regs kk) y)
    (hlt : y.regs kk < gs.length) :
    ∃ z, ExecWithin w (body CM CQ) y z (bodyTime CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length
        Lg L (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length) ∧
      Inv CM CQ w x (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs) gs f
        (SymW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
          (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hkeep, hres, hn, hone, hpl1, hres1, hlo, hhi, hmem, hlen, hperm⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hlo hhi hperm
  set A := SymW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
    (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length with hA
  have hal : alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gs.length =
      1 + gs.length + gs.length * A := rfl
  have hgsf := hgs.1
  have hkA : (k + 1) * A ≤ gs.length * A := Nat.mul_le_mul_right _ hlt
  have hkA' : k * A + A = (k + 1) * A := by ring
  have hfF : Fits w (F + A) := hfit.of_le (by omega)
  have hfpk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  have hffk : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hyk : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := hmem _ (by omega)
  have ypT : y.regs pT = x.regs pT := hkeep pT (by simp)
  have ypR : y.regs pR = x.regs pR := hkeep pR (by simp)
  have ypB : y.regs pB = x.regs pB := hkeep pB (by simp)
  have ynB : y.regs nB = x.regs nB := hkeep nB (by simp)
  have ybeta : y.regs beta = radix w := (hkeep beta (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 := (hkeep half (by simp)).trans hhalf
  have ybits : y.regs pbits = x.regs pbits := hkeep pbits (by simp)
  have ynbits : y.regs nbits = bs.length := (hkeep nbits (by simp)).trans hnbits
  have hgk : IntMatTableAt w y.mem (x.mem (x.regs pl + 1 + k)) gs[k].1 F :=
    ((hgs.2.2 k hlt).mono_mem hmem).mono (by omega)
  have hLk : ∀ i j, digitLen w (gs[k].1 i j).natAbs ≤ Lg := hLg _ (List.getElem_mem hlt)
  have hρF : RhoDataAt OM P16 O15 O11 O6 OQ w y.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) F := (hρ.mono_mem hmem).mono (by omega)
  have hbF : WordsAt y.mem (x.regs pbits) (chainWords bs) F :=
    (hbits.mono_mem hmem).mono (by omega)
  unfold body
  wram_exec [hpl1, hk, hyk, ypT, ypR, ypB, ynB, ybeta, yhalf, ybits, ynbits, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (32 + (32 + SymW.kR CM CQ)), r.val < 32 → r ≠ t → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ wPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ wT := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ wR := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ wB := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ wNB := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ wBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ wHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ wBits := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : r ≠ wNbits := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : r ≠ wFr := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  obtain ⟨y₂, hy₂, hP₂, hlo₂, -, hhi₂, hmem₂, -, hout₂⟩ :=
    SymW.exec_rename CM CQ (sbk CM CQ) (sbk_injective CM CQ) hw y₁ (f := F) (Lg := Lg) (L := L)
      (S := S) (g := gs[k]) (bs := bs)
      (by show y₁.regs wFr = F; subst hy₁; wram_simp)
      (by show y₁.regs wBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs wHalf = w / 2; subst hy₁; wram_simp)
      (by show IntMatTableAt w y₁.mem (y₁.regs wPg) gs[k].1 F
          rw [em₁]; subst hy₁; wram_simp; exact hgk)
      hLk
      (by show RhoDataAt OM P16 O15 O11 O6 OQ w y₁.mem S (y₁.regs wT) (y₁.regs wR) (y₁.regs wB)
            (y₁.regs wNB) F
          rw [em₁]; subst hy₁; wram_simp; exact hρF)
      hL
      (by show WordsAt y₁.mem (y₁.regs wBits) (chainWords bs) F
          rw [em₁]; subst hy₁; wram_simp; exact hbF)
      (by show y₁.regs wNbits = bs.length; subst hy₁; wram_simp)
      hfF
  obtain ⟨R, hRr⟩ : ∃ p, y₂.regs wRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs wFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem R ((symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2 gs[k]) F₂ := by
    rw [← hRr, ← hF₂]; exact hP₂
  have hlo₂' : F ≤ R := by rw [← hRr]; exact hlo₂
  have hhi₂' : F₂ ≤ F + A := by rw [← hF₂]; exact hhi₂
  have hRF := hP₂'.1
  have k₂ : ∀ r : Fin (32 + (32 + SymW.kR CM CQ)), r.val < 32 → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r fun j => sbk_ne CM CQ j r hr
  have y₂res1 : y₂.regs res1 = f + 1 := by
    rw [k₂ res1 (by simp), g₁ res1 (by simp) (by simp), hres1]
  have y₂kk : y₂.regs kk = k := by rw [k₂ kk (by simp), g₁ kk (by simp) (by simp), hk]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), g₁ one (by simp) (by simp), hone]
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have fR : Fits w F₂ := hfit.of_le (by omega)
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hRr, hF₂, y₂res1, y₂kk, y₂one]
  refine ⟨by unfold bodyTime; omega, ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c hc => ?_, ?_, fun j hj hjk => ?_⟩, by wram_simp [y₂kk]⟩
  · have n₁ : i ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    rw [k₂ i (by omega), g₁ i (by omega) n₂, hkeep i hi]
  · wram_simp
    rw [k₂ res (by simp), g₁ res (by simp) (by simp), hres]
  · wram_simp
    rw [k₂ n (by simp), g₁ n (by simp) (by simp), hn]
  · wram_simp [y₂one]
  · wram_simp
    rw [k₂ pl1 (by simp), g₁ pl1 (by simp) (by simp), hpl1]
  · wram_simp [y₂res1]
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [m₂ c (by omega)]
    exact hmem c hc
  · wram_simp
    rw [m₂ f (by omega)]
    exact hlen
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk' | hjk'
    · obtain ⟨hPj, hpj⟩ := hperm j hj hjk'
      have hpj' : y₂.mem (f + 1 + j) = y.mem (f + 1 + j) := m₂ _ (by omega)
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [hpj']
        refine ((hPj.mono_mem m₂).frame fun c hc₁ hc₂ => ?_).mono (by omega)
        rw [Function.update_of_ne (by omega)]
      · wram_simp
        rw [hpj']
        exact hpj
    · subst hjk'
      refine ⟨?_, ?_⟩
      · wram_simp
        exact hP₂'.frame fun c hc₁ hc₂ => by rw [Function.update_of_ne (by omega)]
      · wram_simp
        omega

set_option maxHeartbeats 8000000 in
/-- **The action of a chain of halvings on a list of matrices** (refines
`gens.map (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2` exactly). With the matrices `gens` at `pl`
(`GLListAt`, entries of at most `Lg` digits), the data of Lemma 10's action (`RhoDataAt`; the
lists `Tsᵢ ++ gR` of at most `L` entries) and the chain (`chainWords bs`, its length in `nbits`), all
below the frontier `f`, the radix in `beta`, `w / 2` in `half`, `w ≥ 2`, and `f + alloc …` fitting a
word, the program writes the list of the permutations at `f` (`PermListAt`: the length, then one
pointer per matrix, each permutation computed by `SymW` above the list), leaves `f` in `res`, within
`time …` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (32 + (32 + SymW.kR CM CQ))) {P16 : QuotientSolvableRadicalOracle}
    {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
    {d f Lg L : ℕ} {S : List (GL (Fin d) ℤ)} {gens : List (GL (Fin d) ℤ)} {bs : List Bool}
    (hf : x.regs frontier = f) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hgs : GLListAt w x.mem (x.regs pl) gens f)
    (hLg : ∀ g ∈ gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hρ : RhoDataAt OM P16 O15 O11 O6 OQ w x.mem S (x.regs pT) (x.regs pR) (x.regs pB)
      (x.regs nB) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hbits : WordsAt x.mem (x.regs pbits) (chainWords bs) f) (hnbits : x.regs nbits = bs.length)
    (hfit : Fits w (f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gens.length)) :
    ∃ y, ExecWithin w (program CM CQ) x y (time CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length
        Lg L (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gens.length) ∧
      y.regs res = f ∧
      PermListAt w y.mem f (gens.map (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2)
        (y.regs frontier) ∧
      f + 1 + gens.length ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
        (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ i : Fin (32 + (32 + SymW.kR CM CQ)), i.val < 9 → y.regs i = x.regs i := by
  set A := SymW.alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
    (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length with hA
  have hal : alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gens.length =
      1 + gens.length + gens.length * A := rfl
  have hgsf := hgs.1
  have hgslen := hgs.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + gens.length) := hfit.of_le (by omega)
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hgslen]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hfr₁ : y₁.regs frontier = f + 1 + gens.length := by subst hy₁; wram_simp [hf]
  have hI₁ : Inv CM CQ w x (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs) gens f A (y₁.regs kk) y₁ := by
    rw [hkk₁]
    refine ⟨fun i hi => ?_, by subst hy₁; wram_simp, by subst hy₁; wram_simp,
      by subst hy₁; wram_simp, by subst hy₁; wram_simp, by subst hy₁; wram_simp [hf],
      by rw [hfr₁], by rw [hfr₁]; omega, fun c hc => ?_, ?_,
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · have n₁ : i ≠ one := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : i ≠ res := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : i ≠ n := Fin.ne_of_val_ne (by simp; omega)
      have n₄ : i ≠ pl1 := Fin.ne_of_val_ne (by simp; omega)
      have n₅ : i ≠ res1 := Fin.ne_of_val_ne (by simp; omega)
      have n₆ : i ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
      have n₇ : i ≠ kk := Fin.ne_of_val_ne (by simp; omega)
      subst hy₁
      wram_simp
    · subst hy₁
      simp only [Data.set_mem_apply, Data.write_mem_of_ne (show c ≠ f by omega)]
    · subst hy₁
      simp only [Data.set_mem_apply, Data.write_mem_self]
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (w := w) (index := kk) (limit := n)
    (body := body CM CQ) (N := gens.length)
    (T := bodyTime CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length Lg L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length)
    (Inv CM CQ w x (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs) gens f A)
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => body_step CM CQ hw hbeta hhalf hgs hLg hρ hL hbits hnbits hfit y hy hlt)
    (by rw [hkk₁]; exact Nat.zero_le _) hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hkeep, hres, -, -, -, -, hlo, hhi, hmem, hlen, hperm⟩ := hI₂
  refine ⟨by unfold time; omega, hres, ⟨?_, ?_, fun k hk => ?_⟩, hlo, ?_, hmem, hkeep⟩
  · rw [List.length_map]; omega
  · rw [List.length_map]; exact hlen
  · rw [List.length_map] at hk
    rw [List.getElem_map]
    exact (hperm k hk hk).1
  · rw [hal]
    have := Nat.mul_le_mul_right A (le_refl gens.length)
    omega

/-- **`SymListW.exec` on renamed registers.** -/
theorem exec_rename (CM : MembershipCode OM) (CQ : SimpleQuotientRepCode OQ) {r w : ℕ}
    (gr : Fin (32 + (32 + SymW.kR CM CQ)) → Fin r) (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r)
    {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
    {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {d f Lg L : ℕ}
    {S : List (GL (Fin d) ℤ)} {gens : List (GL (Fin d) ℤ)} {bs : List Bool}
    (hf : x.regs (gr frontier) = f) (hbeta : x.regs (gr beta) = radix w)
    (hhalf : x.regs (gr half) = w / 2) (hgs : GLListAt w x.mem (x.regs (gr pl)) gens f)
    (hLg : ∀ g ∈ gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ Lg)
    (hρ : RhoDataAt OM P16 O15 O11 O6 OQ w x.mem S (x.regs (gr pT)) (x.regs (gr pR))
      (x.regs (gr pB)) (x.regs (gr nB)) f)
    (hL : ∀ T ∈ Lemma10.factorsF P16 O15 O11 O6 S,
      T.length + (RadicalRemoval.radicalPerms P16 S).length ≤ L)
    (hbits : WordsAt x.mem (x.regs (gr pbits)) (chainWords bs) f)
    (hnbits : x.regs (gr nbits) = bs.length)
    (hfit : Fits w (f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
      (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gens.length)) :
    ∃ y, ExecWithin w ((program CM CQ).rename gr) x y
        (time CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length Lg L
          (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gens.length) ∧
      y.regs (gr res) = f ∧
      PermListAt w y.mem f (gens.map (symChain (rho0 OM P16 O15 O11 O6 OQ S) bs).2)
        (y.regs (gr frontier)) ∧
      f + 1 + gens.length ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc CM CQ d (Lemma10.factorsF P16 O15 O11 O6 S).length L
        (Lemma10.lemma10F OM P16 O15 O11 O6 OQ S).m bs.length gens.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ i : Fin (32 + (32 + SymW.kR CM CQ)), i.val < 9 → y.regs (gr i) = x.regs (gr i)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec CM CQ hw (x.comap gr) hf hbeta hhalf hgs hLg hρ hL hbits
      hnbits hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SymListW

/-! ### `RhoDataW`: the data of Lemma 10's action -/

namespace RhoDataW

open Lemma10W TupleTransporterW

variable {M : MembershipOracle} {P16 : QuotientSolvableRadicalOracle} {O15 : QuotientSocleOracle}
  {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle} {OL : SimpleQuotientRepOracle}

/-- **The data of Lemma 10's action `ρ`** (the inputs of `RhoW` besides the matrix), in the
register file of `Lemma10W.program K`: the empty list and `3^d` (as in `Lemma10W.stage1`, without
Lemma 9), then `Lemma10W.stage2` (`S.map permOf3`, the radical generators by [KL90, P16(i)]),
`stage3` (the socle factors) and `stage4` (the indices `I_B`). -/
def program (K : Lemma10W.Codes M P16 O15 O11 O6 OL) :
    Code .standard (64 + Lemma10W.bkSize K) := ram[
  Lemma10W.one ← #1; Lemma10W.zero ← #0; Lemma10W.pE ← Lemma10W.frontier;
  *Lemma10W.pE ← Lemma10W.zero; Lemma10W.frontier ← Lemma10W.pE + Lemma10W.one;
  Lemma10W.wDd ← Lemma10W.dd;
  ⟪RemoveRadicalW.PowsW.program.rename (Lemma10W.bank K (Lemma10W.hPows K))⟫;
  Lemma10W.n3 ← Lemma10W.wN3;
  ⟪Lemma10W.stage2 K⟫; ⟪Lemma10W.stage3 K⟫; ⟪Lemma10W.stage4 K⟫ ]

/-- **The instruction bound** (the bounds of stages 2–4 of Lemma 10 at the actual values), for a
digit bound `L` on the entries of the generators. -/
def time (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) (L : ℕ) :
    ℕ :=
  RemoveRadicalW.PowsW.time d + Lemma10W.time2 K d S.length L + Lemma10W.time3 K S +
    Lemma10W.time4 K S + 20

/-- **The cells allocated** (with the slack `3^d + (3^d + 2^d)` of `PowsW`, as in
`Lemma10W.alloc1`). -/
def alloc (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {d : ℕ} (S : List (GL (Fin d) ℤ)) : ℕ :=
  1 + (3 ^ d + (3 ^ d + 2 ^ d)) + Lemma10W.alloc2 K d S.length + Lemma10W.alloc3 K S +
    Lemma10W.alloc4 K S

/-- The registers that `program` may change (all others among `0, …, 63` are kept). -/
abbrev changed (K : Lemma10W.Codes M P16 O15 O11 O6 OL) : List (Fin (64 + Lemma10W.bkSize K)) :=
  [Lemma10W.one, Lemma10W.zero, Lemma10W.pE, Lemma10W.frontier, Lemma10W.n3, Lemma10W.p3S,
    Lemma10W.pR, Lemma10W.frontier, Lemma10W.pTs, Lemma10W.frontier, Lemma10W.pB, Lemma10W.nB,
    Lemma10W.pIB, Lemma10W.frontier]

set_option maxHeartbeats 16000000 in
/-- **The data of Lemma 10's action on the word RAM.** For `w ≥ 2`, the generators `S` at `pS`
(`GLListAt`) below the frontier `F`, `d` in `dd`, `radix w` in `beta`, `w / 2` in `half`, a digit
bound `L` on the entries of the generators, and `F + alloc K S` fitting a word, the program leaves
the socle factors `Ts` at `pTs`, the radical generators `gR` at `pR`, the indices `I_B` at `pB` and
their number in `nB` (`RhoDataAt`), within `time K S L` instructions. Memory below `F` and the own
registers `0, …, 63` outside `changed K` (among them `pS`, `dd`, `beta`, `half`, Lemma 10's outputs
`resM`, `resG`, `resGP`, `resP`, `resT`, and `pq`, `ph`) are unchanged, so the program can run right
after `Lemma10W.program K`. -/
theorem exec (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (64 + Lemma10W.bkSize K)) {d L F : ℕ} {S : List (GL (Fin d) ℤ)}
    (hf : x.regs Lemma10W.frontier = F) (hdd : x.regs Lemma10W.dd = d)
    (hbeta : x.regs Lemma10W.beta = radix w) (hhalf : x.regs Lemma10W.half = w / 2)
    (hS : GLListAt w x.mem (x.regs Lemma10W.pS) S F)
    (hL : ∀ g ∈ S, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L)
    (hfit : Fits w (F + alloc K S)) :
    ∃ y, ExecWithin w (program K) x y (time K S L) ∧
      RhoDataAt M P16 O15 O11 O6 OL w y.mem S (y.regs Lemma10W.pTs) (y.regs Lemma10W.pR)
        (y.regs Lemma10W.pB) (y.regs Lemma10W.nB) (y.regs Lemma10W.frontier) ∧
      F ≤ y.regs Lemma10W.frontier ∧ y.regs Lemma10W.frontier ≤ F + alloc K S ∧
      (∀ c < F, y.mem c = x.mem c) ∧ Lemma10W.Keeps K x y (changed K) := by
  have hal : alloc K S = 1 + (3 ^ d + (3 ^ d + 2 ^ d)) + Lemma10W.alloc2 K d S.length +
      Lemma10W.alloc3 K S + Lemma10W.alloc4 K S := rfl
  have h3 : 0 < 3 ^ d := by positivity
  have h2 : 0 < 2 ^ d := by positivity
  have hfit' : Fits w (F + (1 + (3 ^ d + (3 ^ d + 2 ^ d)) + Lemma10W.alloc2 K d S.length +
      Lemma10W.alloc3 K S + Lemma10W.alloc4 K S)) := by rw [← hal]; exact hfit
  have hdeg : Fits w (3 ^ d + (3 ^ d + 2 ^ d)) := hfit'.of_le (by omega)
  have f1 : Fits w 1 := hfit'.of_le (by omega)
  have f0 : Fits w 0 := fits_zero w
  have ff1 : Fits w (F + 1) := hfit'.of_le (by omega)
  have hSf := hS.1
  unfold program
  wram_exec [hf, hdd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem F 0 := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (64 + Lemma10W.bkSize K), r.val < 64 → r ≠ Lemma10W.one →
      r ≠ Lemma10W.zero → r ≠ Lemma10W.pE → r ≠ Lemma10W.frontier → x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ Lemma10W.wDd := Fin.ne_of_val_ne (by show r.val ≠ 64; omega)
    subst hx₁
    wram_simp
  have x₁pE : x₁.regs Lemma10W.pE = F := by subst hx₁; wram_simp [hf]
  have x₁fr : x₁.regs Lemma10W.frontier = F + 1 := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, hn3₁, -, -, hm₁, -, hout₁⟩ :=
    RemoveRadicalW.PowsW.exec_rename (Lemma10W.bank K (Lemma10W.hPows K))
      (Lemma10W.bank_injective K (Lemma10W.hPows K)) x₁ (d := d) (w := w)
      (by show x₁.regs Lemma10W.wDd = d; subst hx₁; wram_simp [hdd]) hdeg
  have hn3₁' : y₁.regs Lemma10W.wN3 = 3 ^ d := hn3₁
  have k₁ : ∀ r : Fin (64 + Lemma10W.bkSize K), r.val < 64 → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r fun q => Lemma10W.bank_ne K (Lemma10W.hPows K) q r hr
  have m₁ : y₁.mem = Function.update x.mem F 0 := by rw [hm₁, em₁]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hn3₁']
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = Function.update x.mem F 0 := by rw [← m₁]; subst hx₂; rfl
  have g₂ : ∀ r : Fin (64 + Lemma10W.bkSize K), r.val < 64 → r ≠ Lemma10W.n3 →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁
    subst hx₂
    wram_simp
  have x₂n3 : x₂.regs Lemma10W.n3 = 3 ^ d := by subst hx₂; wram_simp
  have kx₂ : ∀ r : Fin (64 + Lemma10W.bkSize K), r.val < 64 → r ≠ Lemma10W.one →
      r ≠ Lemma10W.zero → r ≠ Lemma10W.pE → r ≠ Lemma10W.frontier → r ≠ Lemma10W.n3 →
      x₂.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ => by
    rw [g₂ r hr h₅, k₁ r hr, g₁ r hr h₁ h₂ h₃ h₄]
  have x₂fr : x₂.regs Lemma10W.frontier = F + 1 := by
    rw [g₂ _ (by simp) (by simp), k₁ _ (by simp), x₁fr]
  have x₂pE : x₂.regs Lemma10W.pE = F := by
    rw [g₂ _ (by simp) (by simp), k₁ _ (by simp), x₁pE]
  have mx₂ : ∀ c < F, x₂.mem c = x.mem c := fun c hc => by
    rw [em₂, Function.update_of_ne (by omega)]
  have hS₂ : GLListAt w x₂.mem (x₂.regs Lemma10W.pS) S (F + 1) := by
    rw [kx₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact (hS.mono_mem mx₂).mono (by omega)
  have hE₂ : PermListAt w x₂.mem (x₂.regs Lemma10W.pE)
      ([] : List (Equiv.Perm (Fin (3 ^ d)))) (F + 1) := by
    rw [x₂pE]
    refine ⟨by simp, ?_, fun k hk => absurd hk (by simp)⟩
    rw [em₂, Function.update_self]
    rfl
  obtain ⟨y₂, hy₂, p₂⟩ := Lemma10W.stage2_exec K hw x₂ (d := d) (L := L) (F := F + 1) (S := S)
    x₂fr
    (by rw [kx₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
    (by rw [kx₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
    hS₂ hL hE₂ (hfit'.of_le (by omega))
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs Lemma10W.frontier = v := ⟨_, rfl⟩
  have hlo₂ := p₂.lo
  have hhi₂ := p₂.hi
  rw [hF₂] at hlo₂ hhi₂
  have h3S₂ := p₂.h3S
  have hR₂ := p₂.hR
  rw [hF₂] at h3S₂ hR₂
  have k₂ := p₂.keep
  have y₂n3 : y₂.regs Lemma10W.n3 = 3 ^ d := by rw [k₂ _ (by simp) (by simp), x₂n3]
  have y₂beta : y₂.regs Lemma10W.beta = radix w := by
    rw [k₂ _ (by simp) (by simp), kx₂ _ (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hbeta]
  have y₂half : y₂.regs Lemma10W.half = w / 2 := by
    rw [k₂ _ (by simp) (by simp), kx₂ _ (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), hhalf]
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨y₃, hy₃, p₃⟩ := Lemma10W.stage3_exec K hw y₂ (d := d) (F := F₂) (S := S) hF₂ y₂n3 y₂beta
    y₂half h3S₂ hR₂ (hfit'.of_le (by omega))
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs Lemma10W.frontier = v := ⟨_, rfl⟩
  have hlo₃ := p₃.lo
  have hhi₃ := p₃.hi
  rw [hF₃] at hlo₃ hhi₃
  have hTs₃ := p₃.hTs
  rw [hF₃] at hTs₃
  have k₃ := p₃.keep
  have y₃n3 : y₃.regs Lemma10W.n3 = 3 ^ d := by rw [k₃ _ (by simp) (by simp), y₂n3]
  have y₃beta : y₃.regs Lemma10W.beta = radix w := by rw [k₃ _ (by simp) (by simp), y₂beta]
  have y₃half : y₃.regs Lemma10W.half = w / 2 := by rw [k₃ _ (by simp) (by simp), y₂half]
  have hR₃ : PermListAt w y₃.mem (y₃.regs Lemma10W.pR) (Lemma10W.gRF P16 S) F₃ := by
    rw [k₃ _ (by simp) (by simp)]
    exact (hR₂.mono_mem p₃.mem_lt).mono hlo₃
  refine WP.seq (WP.of_execWithin hy₃ ?_)
  obtain ⟨y₄, hy₄, p₄⟩ := Lemma10W.stage4_exec K hw y₃ (d := d) (F := F₃) (S := S) hF₃ y₃n3
    y₃beta y₃half hTs₃ hR₃ (hfit'.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  have hlo₄ := p₄.lo
  have hhi₄ := p₄.hi
  have k₄ := p₄.keep
  refine ⟨by unfold time; omega, ⟨?_, ?_, p₄.hB, p₄.nB_eq⟩, by omega, by rw [hal]; omega,
    fun c hc => ?_, fun i hi hW => ?_⟩
  · rw [k₄ _ (by simp) (by simp)]
    exact RemoveRadicalW.permListListAt_raise (hTs₃.mono_mem p₄.mem_lt) hlo₄
  · rw [k₄ _ (by simp) (by simp)]
    exact (hR₃.mono_mem p₄.mem_lt).mono hlo₄
  · rw [p₄.mem_lt c (by omega), p₃.mem_lt c (by omega), p₂.mem_lt c (by omega), mx₂ c hc]
  · simp only [changed, List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, -, h₉, -, h₁₁, h₁₂, h₁₃, -⟩ := hW
    have w₄ : i ∉ [Lemma10W.pB, Lemma10W.nB, Lemma10W.pIB, Lemma10W.frontier] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h₁₁, h₁₂, h₁₃, h₄⟩
    have w₃ : i ∉ [Lemma10W.pTs, Lemma10W.frontier] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h₉, h₄⟩
    have w₂ : i ∉ [Lemma10W.p3S, Lemma10W.pR, Lemma10W.frontier] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h₆, h₇, h₄⟩
    rw [k₄ i hi w₄, k₃ i hi w₃, k₂ i hi w₂, kx₂ i hi h₁ h₂ h₃ h₄ h₅]

/-- **The registers kept by `RhoDataW.program`**: the inputs `pS`, `dd`, `beta`, `half`, Lemma 10's
outputs `resM`, `resG`, `resGP`, `resP`, `resT`, and `pq`, `ph`. -/
theorem keep_regs {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {x y : Data (64 + Lemma10W.bkSize K)}
    (h : Lemma10W.Keeps K x y (changed K)) :
    ∀ i ∈ [Lemma10W.pS, Lemma10W.dd, Lemma10W.beta, Lemma10W.half, Lemma10W.resM,
      Lemma10W.resG, Lemma10W.resGP, Lemma10W.resP, Lemma10W.resT, Lemma10W.pq, Lemma10W.ph],
      y.regs i = x.regs i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact h _ (by simp) (by simp [changed])

end RhoDataW

end SingleExponentialLIP.WordRAM.Lemma16W
