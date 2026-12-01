import ShortestVectorLIP.WordRAM.IQS.Specs

/-!
# [IQS18] on the word RAM, VIII: data reduction

Data reduction ([IQS18] Lemma 2.1, [IQS17] Lemma 5.3; `ShrunkSubspace.dataReduce`) on the word RAM, generic in the test:
`DataReduceW.core test` runs `dataReduce tf ((List.range N).map g) a` on a vector of `q` words in memory, for any program
`test` of `320` registers (frontier in register `311`, result flag in register `312`, the layout of `TestSpec`) that
decides `tf`. It proves no numbered lemma of the paper.

The vector is mutated in place: for every coordinate `i < q` (outer loop), the words of the candidates `g 0, g 1, …`
are read from a table and written into the cell `i` one after the other, and the test is run on the vector; the first
candidate that passes stays (the counter jumps to `N`); if none passes, the original word is restored (inner loop).
Every test starts from the same frontier, so its scratch is reused. The representation of the vector is abstract
(`rep`, which may read memory below the vector, e.g. pointers to rationals), and so is what the test needs besides the
vector (`Env`), which must be stable under the core's own writes; the test is given by its contract (`htest`).

* `drScan_eq_of_none`, `drScan_eq_of_found`: the inner loop of `FormsFReg` (`drScan`) in terms of the first candidate
  that passes.
* **`DataReduceW.core_exec`**: the contract of the core, for an abstract test.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The inner scan of data reduction -/

section Scan

variable {α : Type*} {q : ℕ} (tf : (Fin q → α) → Bool) (g : ℕ → α) (c : Fin q → α) (i : Fin q)

/-- **No candidate passes**: the scan returns the vector unchanged. -/
theorem drScan_eq_of_none : ∀ (f k : ℕ), (∀ k', k ≤ k' → k' < k + f → tf (Function.update c i (g k')) = false) →
    drScan tf g c i f k = c
  | 0, _, _ => rfl
  | f + 1, k, h => by
    rw [drScan, ite_eq_right (by rw [h k le_rfl (by omega)]; exact Bool.false_ne_true)]
    exact drScan_eq_of_none f (k + 1) fun k' h₁ h₂ => h k' (by omega) (by omega)

/-- **The first candidate that passes** replaces the coordinate. -/
theorem drScan_eq_of_found : ∀ (f k k₀ : ℕ), k ≤ k₀ → k₀ < k + f →
    (∀ k', k ≤ k' → k' < k₀ → tf (Function.update c i (g k')) = false) →
    tf (Function.update c i (g k₀)) = true → drScan tf g c i f k = Function.update c i (g k₀)
  | 0, _, _, h₁, h₂, _, _ => by omega
  | f + 1, k, k₀, h₁, h₂, hb, ht => by
    rw [drScan]
    rcases Nat.eq_or_lt_of_le h₁ with rfl | hlt
    · rw [ite_eq_left ht]
    · rw [ite_eq_right (by rw [hb k le_rfl hlt]; exact Bool.false_ne_true)]
      exact drScan_eq_of_found f (k + 1) k₀ (by omega) (by omega) (fun k' h₃ h₄ => hb k' (by omega) h₄) ht

end Scan

namespace DataReduceW

/-! ### Registers -/

/-- Input: the base `V` of the vector cells. -/
abbrev dV : Fin 352 := 320
/-- Input: the length `q` of the vector. -/
abbrev dQ : Fin 352 := 321
/-- Input: the base `T` of the table of the candidate words. -/
abbrev dT : Fin 352 := 322
/-- Input: the number `N` of candidates. -/
abbrev dN : Fin 352 := 323
/-- Input: the frontier passed to every test. -/
abbrev dFr : Fin 352 := 324
/-- Constant one. -/
abbrev dOne : Fin 352 := 325
/-- The coordinate `i`. -/
abbrev dI : Fin 352 := 326
/-- The candidate index `k`. -/
abbrev dK : Fin 352 := 327
/-- The address `V + i` of the cell `i`. -/
abbrev dAddr : Fin 352 := 328
/-- The original word of the cell `i`. -/
abbrev dOrig : Fin 352 := 329
/-- Whether a candidate passed. -/
abbrev dFound : Fin 352 := 330
/-- The address `T + k` of the word of candidate `k`. -/
abbrev dTA : Fin 352 := 331
/-- The word of candidate `k`. -/
abbrev dW : Fin 352 := 332
/-- The frontier of the test (bank register `311`). -/
abbrev tFr : Fin 352 := 311
/-- The flag of the test (bank register `312`). -/
abbrev tFlag : Fin 352 := 312

/-! ### The program -/

/-- **One candidate** `k`: its word into the cell, the test, and on success the jump of the counter. -/
def inner (test : Code .standard 320) : Code .standard 352 := ram[
  dTA ← dT + dK; dW ← *dTA; *dAddr ← dW; tFr ← dFr;
  ⟪test.rename (natBank (by norm_num))⟫;
  if tFlag = dOne then [ dFound ← dOne; dK ← dN ] else [ dK ← dK + dOne ] ]

/-- **One coordinate** `i`: the candidates in order; if none passed, the original word is restored. -/
def outer (test : Code .standard 320) : Code .standard 352 := ram[
  dAddr ← dV + dI; dOrig ← *dAddr; dK ← #0; dFound ← #0;
  while dK < dN do [ ⟪inner test⟫ ];
  if dFound = dOne then [ dI ← dI + dOne ] else [ *dAddr ← dOrig; dI ← dI + dOne ] ]

/-- **Data reduction** on the vector cells `V, …, V + q − 1`. -/
def core (test : Code .standard 320) : Code .standard 352 := ram[
  dOne ← #1; dI ← #0;
  while dI < dQ do [ ⟪outer test⟫ ] ]

/-- The instruction bound of one coordinate, for tests within `Tt` instructions. -/
def outerTime (N Tt : ℕ) : ℕ := N * (Tt + 12) + 14

/-- The instruction bound of the core. -/
def time (q N Tt : ℕ) : ℕ := q * (outerTime N Tt + 2) + 4

/-! ### The inner loop -/

/-- The registers written by the inner loop (besides the test bank). -/
def innerRegs : List (Fin 352) := [dK, dFound, dTA, dW]

/-- **The invariant of the inner loop** at the coordinate `i` of the vector `c`, from the data `x₀` at its start: the
registers `≥ 320` outside `innerRegs` are those of `x₀`, the environment of the test holds, the memory below `Fr` is that
of `x₀` except at the cell `V + i`, the counter is at most `N`, and either no candidate passed so far, or the candidate
`k₀` passed (the first one), the counter jumped to `N`, and the cell holds its word. -/
def InvIn (x₀ : Data 352) {α : Type*} {q : ℕ} (tf : (Fin q → α) → Bool) (g : ℕ → α) (c : Fin q → α) (i : Fin q)
    (V T N Fr : ℕ) (Env : Data 352 → Prop) (y : Data 352) : Prop :=
  (∀ j : Fin 352, 320 ≤ j.val → j ∉ innerRegs → y.regs j = x₀.regs j) ∧ Env y ∧
    (∀ b, b < Fr → b ≠ V + i → y.mem b = x₀.mem b) ∧ y.regs dK ≤ N ∧
    ((y.regs dFound = 0 ∧ ∀ k' < y.regs dK, tf (Function.update c i (g k')) = false) ∨
      (y.regs dFound = 1 ∧ y.regs dK = N ∧ ∃ k₀ < N, (∀ k' < k₀, tf (Function.update c i (g k')) = false) ∧
        tf (Function.update c i (g k₀)) = true ∧ y.mem (V + i) = x₀.mem (T + k₀)))

/-- The memory frame of a test: below the frontier nothing changes. -/
def TestContract (test : Code .standard 320) (w : ℕ) {α : Type*} {q : ℕ} (tf : (Fin q → α) → Bool)
    (rep : (ℕ → ℕ) → Fin q → α → ℕ → Prop) (Ok : (Fin q → α) → Prop) (Env : Data 352 → Prop) (V Fr Tt : ℕ) :
    Prop :=
  ∀ (y : Data 352) (c : Fin q → α), Env y → y.regs tFr = Fr → Ok c →
    (∀ j : Fin q, rep y.mem j (c j) (y.mem (V + j))) →
    ∃ z, ExecWithin w (test.rename (natBank (by norm_num))) y z Tt ∧ z.regs tFlag = (tf c).toNat ∧
      (∀ b < Fr, z.mem b = y.mem b) ∧ Env z ∧ ∀ j : Fin 352, 320 ≤ j.val → z.regs j = y.regs j

/-- The environment of the test is stable under the writes of the core: registers `≥ 320` and the frontier of the test,
and the cells of the vector. -/
def EnvStable (Env : Data 352 → Prop) (V q : ℕ) : Prop :=
  ∀ y y' : Data 352, Env y → (∀ j : Fin 352, j.val < 320 → j ≠ tFr → y'.regs j = y.regs j) →
    (∀ b, ¬(V ≤ b ∧ b < V + q) → y'.mem b = y.mem b) → Env y'

set_option maxHeartbeats 4000000 in
/-- **One candidate.** -/
theorem inner_exec (test : Code .standard 320) {w : ℕ} (x₀ : Data 352) {α : Type*} {q N V T Fr Tt : ℕ}
    (tf : (Fin q → α) → Bool) (g : ℕ → α) (c : Fin q → α) (i : Fin q) (rep : (ℕ → ℕ) → Fin q → α → ℕ → Prop)
    (Ok : (Fin q → α) → Prop) (Env : Data 352 → Prop)
    (hT : x₀.regs dT = T) (hN : x₀.regs dN = N) (hFr : x₀.regs dFr = Fr) (hOne : x₀.regs dOne = 1)
    (hAddr : x₀.regs dAddr = V + i) (hTV : T + N ≤ V) (hVF : V + q ≤ Fr) (hfr : Fits w Fr)
    (hrep : ∀ (mem mem' : ℕ → ℕ) (j : Fin q) (z : α) (wd : ℕ), rep mem j z wd → (∀ b < V, mem' b = mem b) →
      rep mem' j z wd)
    (hcells : ∀ j : Fin q, j ≠ i → rep x₀.mem j (c j) (x₀.mem (V + j)))
    (htab : ∀ k < N, ∀ j : Fin q, rep x₀.mem j (g k) (x₀.mem (T + k)))
    (hOkc : Ok c) (hOk : ∀ (c' : Fin q → α) (j : Fin q) (k : ℕ), Ok c' → k < N → Ok (Function.update c' j (g k)))
    (hEnv : EnvStable Env V q) (htest : TestContract test w tf rep Ok Env V Fr Tt)
    (y : Data 352) (hy : InvIn x₀ tf g c i V T N Fr Env y) (hlt : (Cond.lt dK dN).Holds y) :
    ∃ z, ExecWithin w (inner test) y z (Tt + 7) ∧ InvIn x₀ tf g c i V T N Fr Env z ∧
      N - z.regs dK < N - y.regs dK := by
  obtain ⟨hregs, hEy, hmem, hKle, hfl⟩ := hy
  have ky : ∀ j : Fin 352, 320 ≤ j.val → j ∉ innerRegs → y.regs j = x₀.regs j := hregs
  have yN : y.regs dN = N := by rw [ky dN (by decide) (by decide), hN]
  rw [Cond.holds_lt, yN] at hlt
  obtain ⟨k, hk⟩ : ∃ k, y.regs dK = k := ⟨_, rfl⟩
  rw [hk] at hlt hKle hfl
  have hfl0 : y.regs dFound = 0 ∧ ∀ k' < k, tf (Function.update c i (g k')) = false := by
    rcases hfl with h0 | ⟨-, h1, -⟩
    · exact h0
    · omega
  have yT : y.regs dT = T := by rw [ky dT (by decide) (by decide), hT]
  have yFr : y.regs dFr = Fr := by rw [ky dFr (by decide) (by decide), hFr]
  have yOne : y.regs dOne = 1 := by rw [ky dOne (by decide) (by decide), hOne]
  have yAddr : y.regs dAddr = V + i := by rw [ky dAddr (by decide) (by decide), hAddr]
  have hiq := i.isLt
  have hTk : y.mem (T + k) = x₀.mem (T + k) := hmem _ (by omega) (by omega)
  have hfa : Fits w (T + k) := hfr.of_le (by omega)
  have hfb : Fits w (V + i) := hfr.of_le (by omega)
  have hfk : Fits w (k + 1) := hfr.of_le (by omega)
  have hfN : Fits w N := hfr.of_le (by omega)
  unfold inner
  wram_exec [yT, hk, yAddr, yFr, hTk]
  refine WP.name fun y₁ hy₁ => ?_
  -- the vector tested
  have hm₁ : ∀ b, b ≠ V + i → y₁.mem b = y.mem b := fun b hb => by subst hy₁; wram_simp
  have hm₁i : y₁.mem (V + i) = x₀.mem (T + k) := by subst hy₁; wram_simp
  have hE₁ : Env y₁ := hEnv y y₁ hEy (fun j hj hjt => by
      have n₁ : j ≠ dTA := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₂ : j ≠ dW := fun e => by rw [e] at hj; exact absurd hj (by decide)
      subst hy₁; wram_simp)
    (fun b hb => hm₁ b (fun e => hb ⟨by omega, by rw [e]; omega⟩))
  have hFr₁ : y₁.regs tFr = Fr := by subst hy₁; wram_simp [yFr]
  have hbelow : ∀ b < V, y₁.mem b = x₀.mem b := fun b hb => by
    rw [hm₁ b (by omega), hmem b (by omega) (by omega)]
  have hcells₁ : ∀ j : Fin q, rep y₁.mem j (Function.update c i (g k) j) (y₁.mem (V + j)) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, hm₁i]
      exact hrep _ _ _ _ _ (htab k hlt j) fun b hb => hbelow b hb
    · rw [Function.update_of_ne hji, hm₁ _ (fun e => hji (Fin.ext (by omega))),
        hmem _ (by have := j.isLt; omega) (fun e => hji (Fin.ext (by omega)))]
      exact hrep _ _ _ _ _ (hcells j hji) fun b hb => hbelow b hb
  wram_call (htest y₁ (Function.update c i (g k)) hE₁ hFr₁ (hOk c i k hOkc hlt) hcells₁)
    with z₁ ⟨hflag₁, hmz₁, hEz₁, hrz₁⟩
  have z₁One : z₁.regs dOne = 1 := by
    rw [hrz₁ dOne (by decide)]; subst hy₁; wram_simp [yOne]
  have z₁N : z₁.regs dN = N := by
    rw [hrz₁ dN (by decide)]; subst hy₁; wram_simp [yN]
  have z₁K : z₁.regs dK = k := by
    rw [hrz₁ dK (by decide)]; subst hy₁; wram_simp [hk]
  have hmz : ∀ b, b < Fr → b ≠ V + i → z₁.mem b = x₀.mem b := fun b hb hbi => by
    rw [hmz₁ b hb, hm₁ b hbi, hmem b hb hbi]
  have hrz : ∀ j : Fin 352, 320 ≤ j.val → j ∉ innerRegs → z₁.regs j = x₀.regs j := fun j hj hn => by
    have hn' := hn
    simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨-, -, n₃, n₄⟩ := hn'
    have n₅ : j ≠ tFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    rw [hrz₁ j hj]; subst hy₁; wram_simp; exact ky j hj hn
  by_cases htf : tf (Function.update c i (g k)) = true
  · have hflag₁' : z₁.regs tFlag = 1 := by rw [hflag₁, htf]; rfl
    wram_exec [hflag₁', z₁One, z₁N]
    refine ⟨⟨fun j hj hn => ?_, ?_, fun b hb hbi => by wram_simp; exact hmz b hb hbi, by wram_simp; omega,
      Or.inr ⟨by wram_simp, by wram_simp, k, hlt, hfl0.2, htf, ?_⟩⟩, by wram_simp; omega⟩
    · have hn' := hn
      simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, -, -⟩ := hn'
      wram_simp; exact hrz j hj hn
    · refine hEnv z₁ _ hEz₁ (fun j hj hjt => ?_) (fun b hb => by wram_simp)
      have n₁ : j ≠ dFound := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₂ : j ≠ dK := fun e => by rw [e] at hj; exact absurd hj (by decide)
      wram_simp
    · wram_simp; rw [hmz₁ _ (by omega), hm₁i]
  · have htf' : tf (Function.update c i (g k)) = false := Bool.eq_false_iff.mpr htf
    have hflag₁' : z₁.regs tFlag = 0 := by rw [hflag₁, htf']; rfl
    wram_exec [hflag₁', z₁One, z₁K]
    refine ⟨⟨fun j hj hn => ?_, ?_, fun b hb hbi => by wram_simp; exact hmz b hb hbi, by wram_simp; omega,
      Or.inl ⟨?_, fun k' hk' => ?_⟩⟩, by wram_simp; omega⟩
    · have hn' := hn
      simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, -, -, -⟩ := hn'
      wram_simp; exact hrz j hj hn
    · refine hEnv z₁ _ hEz₁ (fun j hj hjt => ?_) (fun b hb => by wram_simp)
      have n₂ : j ≠ dK := fun e => by rw [e] at hj; exact absurd hj (by decide)
      wram_simp
    · wram_simp
      rw [hrz₁ dFound (by decide)]; subst hy₁; wram_simp; exact hfl0.1
    · wram_simp at hk'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
      · exact hfl0.2 k' h'
      · exact htf'

/-! ### The outer loop -/

/-- The registers written by the outer loop (besides the test bank). -/
def outerRegs : List (Fin 352) := [dI, dK, dAddr, dOrig, dFound, dTA, dW]

/-- **The invariant of the outer loop** from the data `x₀` at its start: the registers `≥ 320` outside `outerRegs` are
those of `x₀`, the environment of the test holds, the memory below `Fr` outside the vector is that of `x₀`, the
coordinate is at most `q`, and the vector cells represent a vector `c` from which the rest of data reduction gives the
result. -/
def InvOut (x₀ : Data 352) {α : Type*} {q : ℕ} (tf : (Fin q → α) → Bool) (g : ℕ → α) (a : Fin q → α)
    (rep : (ℕ → ℕ) → Fin q → α → ℕ → Prop) (Ok : (Fin q → α) → Prop) (V N Fr : ℕ) (Env : Data 352 → Prop)
    (y : Data 352) : Prop :=
  (∀ j : Fin 352, 320 ≤ j.val → j ∉ outerRegs → y.regs j = x₀.regs j) ∧ Env y ∧
    (∀ b, b < Fr → ¬(V ≤ b ∧ b < V + q) → y.mem b = x₀.mem b) ∧ y.regs dI ≤ q ∧
    ∃ c : Fin q → α, Ok c ∧ (∀ j : Fin q, rep y.mem j (c j) (y.mem (V + j))) ∧
      drLoop tf ((List.range N).map g) (q - y.regs dI) (y.regs dI) c = dataReduce tf ((List.range N).map g) a

set_option maxHeartbeats 4000000 in
/-- **One coordinate.** -/
theorem outer_exec (test : Code .standard 320) {w : ℕ} (x₀ : Data 352) {α : Type*} {q N V T Fr Tt : ℕ}
    (tf : (Fin q → α) → Bool) (g : ℕ → α) (a : Fin q → α) (rep : (ℕ → ℕ) → Fin q → α → ℕ → Prop)
    (Ok : (Fin q → α) → Prop) (Env : Data 352 → Prop)
    (hV : x₀.regs dV = V) (hQ : x₀.regs dQ = q) (hT : x₀.regs dT = T) (hN : x₀.regs dN = N)
    (hFr : x₀.regs dFr = Fr) (hOne : x₀.regs dOne = 1) (hTV : T + N ≤ V) (hVF : V + q ≤ Fr) (hfr : Fits w Fr)
    (hrep : ∀ (mem mem' : ℕ → ℕ) (j : Fin q) (z : α) (wd : ℕ), rep mem j z wd → (∀ b < V, mem' b = mem b) →
      rep mem' j z wd)
    (htab : ∀ k < N, ∀ j : Fin q, rep x₀.mem j (g k) (x₀.mem (T + k)))
    (hOk : ∀ (c' : Fin q → α) (j : Fin q) (k : ℕ), Ok c' → k < N → Ok (Function.update c' j (g k)))
    (hEnv : EnvStable Env V q) (htest : TestContract test w tf rep Ok Env V Fr Tt)
    (y : Data 352) (hy : InvOut x₀ tf g a rep Ok V N Fr Env y) (hlt : (Cond.lt dI dQ).Holds y) :
    ∃ z, ExecWithin w (outer test) y z (outerTime N Tt) ∧ InvOut x₀ tf g a rep Ok V N Fr Env z ∧
      q - z.regs dI < q - y.regs dI := by
  obtain ⟨hregs, hEy, hmem, hIle, c, hOkc, hcells, hrel⟩ := hy
  have ky : ∀ j : Fin 352, 320 ≤ j.val → j ∉ outerRegs → y.regs j = x₀.regs j := hregs
  have yQ : y.regs dQ = q := by rw [ky dQ (by decide) (by decide), hQ]
  rw [Cond.holds_lt, yQ] at hlt
  obtain ⟨i, hi⟩ : ∃ i, y.regs dI = i := ⟨_, rfl⟩
  rw [hi] at hlt hIle hrel
  have yV : y.regs dV = V := by rw [ky dV (by decide) (by decide), hV]
  have yT : y.regs dT = T := by rw [ky dT (by decide) (by decide), hT]
  have yN : y.regs dN = N := by rw [ky dN (by decide) (by decide), hN]
  have yFr : y.regs dFr = Fr := by rw [ky dFr (by decide) (by decide), hFr]
  have yOne : y.regs dOne = 1 := by rw [ky dOne (by decide) (by decide), hOne]
  have hfa : Fits w (V + i) := hfr.of_le (by omega)
  have hfi : Fits w (i + 1) := hfr.of_le (by omega)
  obtain ⟨iF, hiFv⟩ : ∃ iF : Fin q, (iF : ℕ) = i := ⟨⟨i, hlt⟩, rfl⟩
  unfold outer
  wram_exec [yV, hi]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ j : Fin 352, j ≠ dAddr → j ≠ dOrig → j ≠ dK → j ≠ dFound → y₁.regs j = y.regs j := by
    intro j n₁ n₂ n₃ n₄; subst hy₁; wram_simp
  have y₁Addr : y₁.regs dAddr = V + iF := by rw [hiFv]; subst hy₁; wram_simp
  have y₁Orig : y₁.regs dOrig = y.mem (V + iF) := by rw [hiFv]; subst hy₁; wram_simp
  have y₁K : y₁.regs dK = 0 := by subst hy₁; wram_simp
  have y₁Found : y₁.regs dFound = 0 := by subst hy₁; wram_simp
  have y₁T : y₁.regs dT = T := by rw [k₁ dT (by decide) (by decide) (by decide) (by decide), yT]
  have y₁N : y₁.regs dN = N := by rw [k₁ dN (by decide) (by decide) (by decide) (by decide), yN]
  have y₁Fr : y₁.regs dFr = Fr := by rw [k₁ dFr (by decide) (by decide) (by decide) (by decide), yFr]
  have y₁One : y₁.regs dOne = 1 := by rw [k₁ dOne (by decide) (by decide) (by decide) (by decide), yOne]
  have hE₁ : Env y₁ := hEnv y y₁ hEy (fun j hj hjt => k₁ j (fun e => by rw [e] at hj; exact absurd hj (by decide))
      (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
      (fun e => by rw [e] at hj; exact absurd hj (by decide)))
    (fun b _ => by rw [em₁])
  have hbelow₁ : ∀ b < V, y₁.mem b = x₀.mem b := fun b hb => by
    rw [em₁, hmem b (by omega) (by omega)]
  have htab₁ : ∀ k < N, ∀ j : Fin q, rep y₁.mem j (g k) (y₁.mem (T + k)) := fun k hk j => by
    rw [hbelow₁ (T + k) (by omega)]
    exact hrep _ _ _ _ _ (htab k hk j) hbelow₁
  have hcells₁ : ∀ j : Fin q, j ≠ iF → rep y₁.mem j (c j) (y₁.mem (V + j)) := fun j _ => by
    rw [em₁]; exact hcells j
  obtain ⟨y₂, hrun, hI₂, hstop⟩ := ExecWithin.loop_invariant (cond := .lt dK dN) (body := inner test)
    (InvIn y₁ tf g c iF V T N Fr Env) (fun y' => N - y'.regs dK)
    (fun y' hy' hc => inner_exec test y₁ tf g c iF rep Ok Env y₁T y₁N y₁Fr y₁One y₁Addr hTV hVF hfr hrep
      hcells₁ htab₁ hOkc hOk hEnv htest y' hy' hc)
    ⟨fun _ _ _ => rfl, hE₁, fun _ _ _ => rfl, by rw [y₁K]; omega,
      Or.inl ⟨y₁Found, fun k' hk' => by rw [y₁K] at hk'; omega⟩⟩
  rw [y₁K, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hr₂, hE₂, hm₂, hK₂, hfl₂⟩ := hI₂
  have k₂ : ∀ j : Fin 352, 320 ≤ j.val → j ∉ innerRegs → y₂.regs j = y₁.regs j := hr₂
  have y₂N : y₂.regs dN = N := by rw [k₂ dN (by decide) (by decide), y₁N]
  have y₂One : y₂.regs dOne = 1 := by rw [k₂ dOne (by decide) (by decide), y₁One]
  have y₂Addr : y₂.regs dAddr = V + iF := by rw [k₂ dAddr (by decide) (by decide), y₁Addr]
  have y₂Orig : y₂.regs dOrig = y.mem (V + iF) := by rw [k₂ dOrig (by decide) (by decide), y₁Orig]
  have y₂I : y₂.regs dI = i := by
    rw [k₂ dI (by decide) (by decide), k₁ dI (by decide) (by decide) (by decide) (by decide), hi]
  rw [Cond.holds_lt, y₂N] at hstop
  have hK₂N : y₂.regs dK = N := by omega
  -- the frame of the coordinate
  have kz : ∀ j : Fin 352, 320 ≤ j.val → j ∉ outerRegs → y₂.regs j = x₀.regs j := by
    intro j hj hn
    have hn' := hn
    simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := hn'
    rw [k₂ j hj (by simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨n₂, n₅, n₆, n₇⟩),
      k₁ j n₃ n₄ n₂ n₅]
    exact ky j hj hn
  have hmz : ∀ b, b < Fr → b ≠ V + iF → y₂.mem b = y.mem b := fun b hb hbi => by
    rw [hm₂ b hb hbi, em₁]
  have hdrl : drLoop tf ((List.range N).map g) (q - i) i c =
      drLoop tf ((List.range N).map g) (q - (i + 1)) (i + 1) (dataReduceStep tf ((List.range N).map g) c iF) := by
    have e : (⟨i, hlt⟩ : Fin q) = iF := Fin.ext hiFv.symm
    rw [show q - i = q - (i + 1) + 1 by omega, drLoop, dite_eq_left hlt, e]
  have hbelowz : ∀ b < V, y₂.mem b = y.mem b := fun b hb => hmz b (by omega) (by omega)
  have hNT : N * (Tt + 7 + 2) ≤ N * (Tt + 12) := Nat.mul_le_mul_left N (by omega)
  rcases hfl₂ with ⟨hf0, hall⟩ | ⟨hf1, -, k₀, hk₀, hpre, hpass, hcell⟩
  · -- no candidate passed: the original word is restored
    have hstep : dataReduceStep tf ((List.range N).map g) c iF = c := by
      rw [dataReduceStep_range_map]
      exact drScan_eq_of_none tf g c iF N 0 fun k' _ hk' => hall k' (by rw [hK₂N]; omega)
    wram_exec [hf0, y₂One, y₂Addr, y₂Orig, y₂I]
    refine ⟨by unfold outerTime; omega,
      ⟨fun j hj hn => ?_, ?_, fun b hb hbV => ?_, by wram_simp; omega, c, hOkc, fun j => ?_, ?_⟩, by wram_simp; omega⟩
    · have hn' := hn
      simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, -, -, -, -, -, -⟩ := hn'
      wram_simp; exact kz j hj hn
    · refine hEnv y₂ _ hE₂ (fun j hj hjt => ?_) (fun b hb => ?_)
      · have n₁ : j ≠ dI := fun e => by rw [e] at hj; exact absurd hj (by decide)
        wram_simp
      · have hb' : b ≠ V + iF := fun e => hb ⟨by omega, by rw [e]; omega⟩
        wram_simp
    · have hb' : b ≠ V + iF := fun e => hbV ⟨by omega, by rw [e]; omega⟩
      wram_simp; rw [hmz b hb hb', hmem b hb hbV]
    · by_cases hji : j = iF
      · rw [hji]
        wram_simp
        exact hrep _ _ _ _ _ (hcells iF) fun b hb => by
          rw [Function.update_of_ne (show b ≠ V + ↑iF by omega)]; exact hbelowz b hb
      · have hj' : V + (j : ℕ) ≠ V + iF := fun e => hji (Fin.ext (by omega))
        wram_simp
        rw [hmz _ (by have := j.isLt; omega) hj']
        exact hrep _ _ _ _ _ (hcells j) fun b hb => by
          rw [Function.update_of_ne (show b ≠ V + ↑iF by omega)]; exact hbelowz b hb
    · wram_simp; rw [← hstep, ← hdrl]; exact hrel
  · -- the candidate `k₀` passed
    have hstep : dataReduceStep tf ((List.range N).map g) c iF = Function.update c iF (g k₀) := by
      rw [dataReduceStep_range_map]
      exact drScan_eq_of_found tf g c iF N 0 k₀ (Nat.zero_le _) (by omega) (fun k' _ hk' => hpre k' hk') hpass
    wram_exec [hf1, y₂One, y₂I]
    refine ⟨by unfold outerTime; omega, ⟨fun j hj hn => ?_, ?_, fun b hb hbV => ?_, by wram_simp; omega,
      Function.update c iF (g k₀), hOk c iF k₀ hOkc hk₀, fun j => ?_, ?_⟩, by wram_simp; omega⟩
    · have hn' := hn
      simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, -, -, -, -, -, -⟩ := hn'
      wram_simp; exact kz j hj hn
    · refine hEnv y₂ _ hE₂ (fun j hj hjt => ?_) (fun b hb => by wram_simp)
      have n₁ : j ≠ dI := fun e => by rw [e] at hj; exact absurd hj (by decide)
      wram_simp
    · have hb' : b ≠ V + iF := fun e => hbV ⟨by omega, by rw [e]; omega⟩
      wram_simp; rw [hmz b hb hb', hmem b hb hbV]
    · by_cases hji : j = iF
      · rw [hji, Function.update_self]
        wram_simp
        rw [hcell]
        exact hrep _ _ _ _ _ (htab₁ k₀ hk₀ iF) fun b hb => by rw [hbelowz b hb, em₁]
      · have hj' : V + (j : ℕ) ≠ V + iF := fun e => hji (Fin.ext (by omega))
        rw [Function.update_of_ne hji]
        wram_simp
        rw [hmz _ (by have := j.isLt; omega) hj']
        exact hrep _ _ _ _ _ (hcells j) fun b hb => hbelowz b hb
    · wram_simp; rw [← hstep, ← hdrl]; exact hrel

/-! ### The core -/

/-- The registers written by the core (besides the test bank). -/
def coreRegs : List (Fin 352) := dOne :: outerRegs

/-- **Data reduction on the word RAM**, for an abstract test. For the vector cells `V, …, V + q − 1` representing `a`
(`rep`), a table `T, …, T + N − 1` (below `V`) of words representing the candidates `g 0, …, g (N − 1)` at every
position, the frontier `Fr ≥ V + q` of the tests, an environment `Env` of the test that holds and is stable under the
writes of the core, and a test that decides `tf` on every vector with `Ok` (`TestContract`), the program leaves in the
vector cells the vector `dataReduce tf ((List.range N).map g) a`, within `time q N Tt` instructions. Memory below `Fr`
outside the vector, and the registers `≥ 320` outside `coreRegs`, are unchanged. -/
theorem core_exec (test : Code .standard 320) {w : ℕ} (hw : 2 ≤ w) (x : Data 352) {α : Type*} {q N V T Fr Tt : ℕ}
    (tf : (Fin q → α) → Bool) (g : ℕ → α) (a : Fin q → α) (rep : (ℕ → ℕ) → Fin q → α → ℕ → Prop)
    (Ok : (Fin q → α) → Prop) (Env : Data 352 → Prop)
    (hV : x.regs dV = V) (hQ : x.regs dQ = q) (hT : x.regs dT = T) (hN : x.regs dN = N) (hFr : x.regs dFr = Fr)
    (hTV : T + N ≤ V) (hVF : V + q ≤ Fr) (hfr : Fits w Fr)
    (hrep : ∀ (mem mem' : ℕ → ℕ) (j : Fin q) (z : α) (wd : ℕ), rep mem j z wd → (∀ b < V, mem' b = mem b) →
      rep mem' j z wd)
    (ha : ∀ j : Fin q, rep x.mem j (a j) (x.mem (V + j)))
    (htab : ∀ k < N, ∀ j : Fin q, rep x.mem j (g k) (x.mem (T + k)))
    (hOka : Ok a) (hOk : ∀ (c' : Fin q → α) (j : Fin q) (k : ℕ), Ok c' → k < N → Ok (Function.update c' j (g k)))
    (hEnv0 : Env x) (hEnv : EnvStable Env V q) (htest : TestContract test w tf rep Ok Env V Fr Tt) :
    ∃ y, ExecWithin w (core test) x y (time q N Tt) ∧
      (∀ j : Fin q, rep y.mem j (dataReduce tf ((List.range N).map g) a j) (y.mem (V + j))) ∧
      (∀ b, b < Fr → ¬(V ≤ b ∧ b < V + q) → y.mem b = x.mem b) ∧ Env y ∧
      ∀ j : Fin 352, 320 ≤ j.val → j ∉ coreRegs → y.regs j = x.regs j := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold core
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have k₀ : ∀ j : Fin 352, j ≠ dOne → j ≠ dI → x₀.regs j = x.regs j := by
    intro j n₁ n₂; subst hx₀; wram_simp
  have x₀V : x₀.regs dV = V := by rw [k₀ dV (by decide) (by decide), hV]
  have x₀Q : x₀.regs dQ = q := by rw [k₀ dQ (by decide) (by decide), hQ]
  have x₀T : x₀.regs dT = T := by rw [k₀ dT (by decide) (by decide), hT]
  have x₀N : x₀.regs dN = N := by rw [k₀ dN (by decide) (by decide), hN]
  have x₀Fr : x₀.regs dFr = Fr := by rw [k₀ dFr (by decide) (by decide), hFr]
  have x₀One : x₀.regs dOne = 1 := by subst hx₀; wram_simp
  have x₀I : x₀.regs dI = 0 := by subst hx₀; wram_simp
  have hE₀ : Env x₀ := hEnv x x₀ hEnv0
    (fun j hj _ => k₀ j (fun e => by rw [e] at hj; exact absurd hj (by decide))
      (fun e => by rw [e] at hj; exact absurd hj (by decide))) (fun b _ => by rw [em₀])
  have htab₀ : ∀ k < N, ∀ j : Fin q, rep x₀.mem j (g k) (x₀.mem (T + k)) := fun k hk j => by
    rw [em₀]; exact htab k hk j
  obtain ⟨y, hrun, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt dI dQ) (body := outer test)
    (InvOut x₀ tf g a rep Ok V N Fr Env) (fun y' => q - y'.regs dI)
    (fun y' hy' hc => outer_exec test x₀ tf g a rep Ok Env x₀V x₀Q x₀T x₀N x₀Fr x₀One hTV hVF hfr hrep htab₀
      hOk hEnv htest y' hy' hc)
    ⟨fun _ _ _ => rfl, hE₀, fun _ _ _ => rfl, by rw [x₀I]; omega, a, hOka, fun j => by rw [em₀]; exact ha j,
      by rw [x₀I, Nat.sub_zero, dataReduce_eq_drLoop]⟩
  rw [x₀I, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hry, hEy, hmy, hIle, c, -, hcells, hrel⟩ := hIy
  have yQ : y.regs dQ = q := by rw [hry dQ (by decide) (by decide), x₀Q]
  rw [Cond.holds_lt, yQ] at hstop
  have hIq : y.regs dI = q := by omega
  rw [hIq, Nat.sub_self] at hrel
  have hcq : c = dataReduce tf ((List.range N).map g) a := by rw [← hrel]; rfl
  refine ⟨by unfold time; omega, fun j => by rw [← hcq]; exact hcells j, fun b hb hbV => by rw [hmy b hb hbV, em₀],
    hEy, fun j hj hn => ?_⟩
  have hn' := hn
  simp only [coreRegs, List.mem_cons, not_or] at hn'
  rw [hry j hj hn'.2, k₀ j hn'.1 (fun e => hn'.2 (by rw [e]; simp [outerRegs]))]

end DataReduceW

end ShortestVectorLIP.WordRAM.IqsW
