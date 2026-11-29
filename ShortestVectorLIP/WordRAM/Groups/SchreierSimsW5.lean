import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW4

/-!
# Schreier–Sims on the word RAM, part 5: initialization

The Schreier–Sims algorithm ([Knu91, Sec. 2]; `Algorithm/SchreierSims.lean`) starts from the
state `SchreierSims.init S`: the program `gen 0, …, gen |S|`, the diagonal slots `σ_{kk} = 1`
(index `|S|`), `T(N - 1) = S` with the indices `0, …, |S| - 1`, and every other slot and list
empty. This file is its word-RAM (Level W) counterpart: it reads the degree `N` (from the element
`g`) and `s = |S|`, lays out the tables of `Groups/SchreierSimsW1.lean` at the frontier `f`, writes
the identity (`PermOne`) and fills the tables, reaching `StateAt … (init S)`. It proves no numbered
lemma of the paper.

## The program

`initCode`: `layoutCode` (the layout registers `Lay` and the identity at `permBase f N s`), then
five counted loops: the words of `gen 0, …, gen s` (`progLoop`), the cleared slot pointer table
(`clearLoop`), the diagonal slots (`diagLoop`), the empty lists `T(k)`, `k < N - 1` (`tzLoop`), and
the top list `T(N - 1)` copied from `S` (`topLoop`); finally `plen` and `pwr`.

## Main results

* `wordsAt_gens`: the words of `gen 0, …, gen (n - 1)`.
* `layoutCode_exec`, `progLoop_exec`, `clearLoop_exec`, `diagLoop_exec`, `tzLoop_exec`,
  `topLoop_exec`: the phases.
* `initCode_exec`: the program reaches `StateAt … (init S)` with the frontier
  `setupEnd f N s = permBase f N s + N + 1`, within `initTime N s` instructions; memory below `f`
  is unchanged.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace SchreierSimsW

open Algorithm Algorithm.SchreierSims

/-! ### The words of the initial program -/

/-- The words of `gen 0, …, gen (n - 1)`: two per instruction. -/
theorem length_slpWords_gens (n : ℕ) :
    (slpWords ((List.range n).map SLPInstr.gen)).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, slpWords_append, List.length_append, ih]
    rfl

/-- **The words of `gen 0, …, gen (n - 1)`** in memory: `0, t` at `p + (t + t)`. -/
theorem wordsAt_gens {m : ℕ → ℕ} {p X : ℕ} :
    ∀ (n : ℕ), (∀ t < n, m (p + (t + t)) = 0 ∧ m (p + (t + t) + 1) = t) → p + 2 * n ≤ X →
      WordsAt m p (slpWords ((List.range n).map SLPInstr.gen)) X
  | 0, _, h => ⟨by simp [slpWords_nil]; omega, fun a ha => by simp [slpWords_nil] at ha⟩
  | n + 1, hm, h => by
    rw [List.range_succ, List.map_append, slpWords_append]
    refine (wordsAt_gens n (fun t ht => hm t (by omega)) (by omega)).append ?_
    rw [length_slpWords_gens]
    obtain ⟨h1, h2⟩ := hm n (by omega)
    exact wordsAt_two (by omega) (by rw [show p + 2 * n = p + (n + n) by omega]; exact h1)
      (by rw [show p + 2 * n = p + (n + n) by omega]; exact h2)

/-! ### The layout -/

/-- The frontier after the initialization: past the identity. -/
def setupEnd (f N s : ℕ) : ℕ := permBase f N s + (N + 1)

/-- Read `N` (from `g`) and `s`, compute the addresses of the tables (`Lay`), and write the
identity at `permBase f N s` (`PermOne`). -/
def layoutCode : Code .standard 72 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; nn ← *pg; ns ← *pS; pb ← frontier;
  rt ← nn * nn; ru ← rt * nn; ru ← ru + rt; rv ← ru + ru; rv ← rv + ru; rv ← rv + ns;
  rv ← rv + one; rv ← rv + nn; ru ← rv + rv; ru ← ru + rv; slotP ← pb + one;
  slotP ← slotP + ru; slotI ← slotP + rt; tB ← slotI + rt; tSt ← rt + rt; tSt ← tSt + one;
  rk1 ← nn - one; ru ← rk1 * tSt; ru ← tB + ru; rv ← ns + ns; rv ← rv + one; idp ← ru + rv;
  bN ← nn; bFr ← idp; ⟪PermOne.program.rename bank⟫; frontier ← bFr ]

/-- The instruction bound of the layout. -/
def layoutTime (N : ℕ) : ℕ := 5 * N + 40

/-- The layout facts in closed form. -/
theorem layout_le (f N s : ℕ) :
    N * N * N ≤ cap N s ∧ 3 * cap N s + f + 1 = slotPA f N s ∧
      (N - 1) * tStr N + tBA f N s = tAd f N s (N - 1) ∧ setupEnd f N s = permBase f N s + (N + 1) :=
  ⟨by unfold cap; omega, by unfold slotPA; omega, by unfold tAd; omega, rfl⟩

/-- **The layout.** With `g` at `pg` and `S` at `pS` below the frontier `f`, and
`setupEnd f N |S|` fitting a word, the program sets the layout registers (`Lay`), writes the
identity at `permBase f N |S|` and moves the frontier to `setupEnd f N |S|`, within
`layoutTime N` instructions; memory below `permBase f N |S|` is unchanged. -/
theorem layoutCode_exec {w : ℕ} (x : Data 72) {N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {g : Equiv.Perm (Fin N)} {f : ℕ} (hf : x.regs frontier = f)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hg : PermAt w x.mem (x.regs pg) g f)
    (hfit : Fits w (setupEnd f N S.length)) :
    ∃ z, ExecWithin w layoutCode x z (layoutTime N) ∧ Lay x N S.length f z ∧
      z.regs frontier = setupEnd f N S.length ∧
      PermAt w z.mem (permBase f N S.length) (1 : Equiv.Perm (Fin N)) (z.regs frontier) ∧
      (∀ a < permBase f N S.length, z.mem a = x.mem a) := by
  obtain ⟨hl₁, hl₂, hl₃, hl₄⟩ := layout_le f N S.length
  have hlo := layout_order f N S.length
  have hcap : cap N S.length = S.length + 1 + 3 * (N * N * N + N * N) + N := rfl
  have hstr : tStr N = N * N + N * N + 1 := rfl
  have hsI : slotIA f N S.length = slotPA f N S.length + N * N := rfl
  have hsB : tBA f N S.length = slotIA f N S.length + N * N := rfl
  have hpB : permBase f N S.length = tAd f N S.length (N - 1) + (S.length + S.length + 1) := rfl
  have hN : x.mem (x.regs pg) = N := hg.2.1
  have hs : x.mem (x.regs pS) = S.length := hS.2.1
  have hNN : N ≤ N * N + 1 := by nlinarith
  have hf1 : Fits w (N * N * N + N * N) := hfit.of_le (by unfold setupEnd; omega)
  have hf2 : Fits w (3 * cap N S.length) := hfit.of_le (by unfold setupEnd; omega)
  have hf3 : Fits w ((N - 1) * tStr N) := hfit.of_le (by unfold setupEnd; omega)
  have hf4 : Fits w (permBase f N S.length) := hfit.of_le (by unfold setupEnd; omega)
  have h3c : cap N S.length + cap N S.length + cap N S.length = 3 * cap N S.length := by omega
  have hX : N * N * N + N * N + (N * N * N + N * N) + (N * N * N + N * N) + S.length + 1 + N =
      cap N S.length := by unfold cap; omega
  have hsP : f + 1 + 3 * cap N S.length = slotPA f N S.length := rfl
  have hsI' : slotPA f N S.length + N * N = slotIA f N S.length := rfl
  have hsB' : slotIA f N S.length + N * N = tBA f N S.length := rfl
  have htS : N * N + N * N + 1 = tStr N := rfl
  have htA : tBA f N S.length + (N - 1) * tStr N = tAd f N S.length (N - 1) := rfl
  have hpB' : tAd f N S.length (N - 1) + (S.length + S.length + 1) = permBase f N S.length := rfl
  unfold layoutCode
  wram_exec [hN, hs, hf, hX, h3c, hsP, hsI', hsB', htS, htA, hpB']
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bFr = permBase f N S.length := by subst hy₁; wram_simp
  have e₂ : y₁.regs bN = N := by subst hy₁; wram_simp
  have hfOne : Fits w (permBase f N S.length + PermOne.alloc N) :=
    hfit.of_le (by unfold setupEnd PermOne.alloc; omega)
  wram_call (PermOne.exec (y₁.comap bank) (N := N) (f := permBase f N S.length) e₁ e₂ hfOne)
    renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem (permBase f N S.length) (1 : Equiv.Perm (Fin N)) F₂ := by
    rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ permBase f N S.length + (N + 1) := by rw [← hF₂]; exact hhi₂
  have hlo₂ : permBase f N S.length + 1 + N ≤ F₂ := hP₂'.1
  have hF₂e : F₂ = setupEnd f N S.length := by unfold setupEnd; omega
  wram_exec [hF₂]
  refine ⟨by unfold layoutTime PermOne.time; omega, ?_, by wram_simp [hF₂e], ?_, fun a ha => ?_⟩
  · have hlay₁ : Lay x N S.length f y₁ := by
      subst hy₁
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
    have hlay₂ := hlay₁.bank hout₂
    lay_step
  · wram_simp; exact hP₂'
  · show y₂.mem a = x.mem a
    rw [hmem₂ a ha]
    subst hy₁
    rfl

/-! ### The words of the initial program -/

/-- The words `0, sl` of `gen sl` at `f + 1 + 2 sl`. -/
def progBody : Code .standard 72 := ram[
  ra ← sl + sl; ra ← pb + ra; ra ← ra + one; *ra ← zero; ra ← ra + one; *ra ← sl;
  sl ← sl + one ]

/-- The instructions `gen 0, …, gen s`. -/
def progLoop : Code .standard 72 := .loop (.lt sl lim) progBody

/-- The invariant of `progLoop` after `i` instructions, from the data `y₀`. -/
structure ProgInv (x : Data 72) (N s f : ℕ) (y₀ : Data 72) (i : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_lim : y.regs lim = s + 1
  done : ∀ t < i, y.mem (f + (t + t) + 1) = 0 ∧ y.mem (f + (t + t) + 1 + 1) = t
  rest : ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + (i + i)) → y.mem a = y₀.mem a

/-- One instruction `gen i`. -/
theorem progBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {y₀ : Data 72}
    (hfit : Fits w (slotPA f N s)) (y : Data 72) (hy : ProgInv x N s f y₀ (y.regs sl) y)
    (hlt : y.regs sl < s + 1) :
    ∃ z, ExecWithin w progBody y z 7 ∧ ProgInv x N s f y₀ (y.regs sl + 1) z ∧
      z.regs sl = y.regs sl + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs sl = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hc : cap N s = s + 1 + 3 * (N * N * N + N * N) + N := rfl
  have hsP : slotPA f N s = f + 1 + 3 * cap N s := rfl
  have hf1 : Fits w (f + (i + i) + 1 + 1) := hfit.of_le (by omega)
  have hlay := hy.lay
  unfold progBody
  wram_exec [hi, hlay.r_pb, hlay.r_one, hlay.r_zero]
  refine ⟨⟨by lay_step, by wram_simp [hy.r_lim], fun t ht => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · by_cases hti : t = i
    · subst hti
      wram_simp
    · obtain ⟨h1, h2⟩ := hy.done t (by omega)
      wram_simp
      exact ⟨h1, h2⟩
  · wram_simp
    exact hy.rest a (by omega)

/-- **The initial program**: the words of `gen 0, …, gen s` at `f + 1`; memory outside them is
unchanged. -/
theorem progLoop_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72) (hlay : Lay x N s f y)
    (hsl : y.regs sl = 0) (hlim : y.regs lim = s + 1) (hfit : Fits w (slotPA f N s)) :
    ∃ z, ExecWithin w progLoop y z ((s + 1) * 9 + 2) ∧ Lay x N s f z ∧
      WordsAt z.mem (f + 1) (slpWords ((List.range (s + 1)).map SLPInstr.gen)) (slotPA f N s) ∧
      (∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + 2 * (s + 1)) → z.mem a = y.mem a) := by
  have hc : cap N s = s + 1 + 3 * (N * N * N + N * N) + N := rfl
  have hsP : slotPA f N s = f + 1 + 3 * cap N s := rfl
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (x := y) (index := sl) (limit := lim) (body := progBody)
      (ProgInv x N s f y) (fun y' hy' => hy'.r_lim)
      (fun y' hy' hlt => progBody_step hfit y' hy' hlt) (by omega)
      (by rw [hsl]; exact ⟨hlay, hlim, fun t ht => absurd ht (Nat.not_lt_zero t), fun a _ => rfl⟩)
  rw [hsl, Nat.sub_zero] at hz
  refine ⟨z, hz, hzI.lay, ?_, fun a ha => hzI.rest a (by omega)⟩
  refine wordsAt_gens (s + 1) (fun t ht => ?_) (by omega)
  obtain ⟨h1, h2⟩ := hzI.done t ht
  exact ⟨by rw [show f + 1 + (t + t) = f + (t + t) + 1 by omega]; exact h1,
    by rw [show f + 1 + (t + t) + 1 = f + (t + t) + 1 + 1 by omega]; exact h2⟩

/-! ### The slot tables -/

/-- Clear the cell `sl` of the slot pointer table. -/
def clearBody : Code .standard 72 := ram[ ra ← slotP + sl; *ra ← zero; sl ← sl + one ]

/-- Clear the slot pointer table. -/
def clearLoop : Code .standard 72 := .loop (.lt sl lim) clearBody

/-- The invariant of `clearLoop` after `i` cells, from the data `y₀`. -/
structure ClearInv (x : Data 72) (N s f : ℕ) (y₀ : Data 72) (i : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_lim : y.regs lim = N * N
  done : ∀ c < i, y.mem (slotPA f N s + c) = 0
  rest : ∀ a, ¬(slotPA f N s ≤ a ∧ a < slotPA f N s + i) → y.mem a = y₀.mem a

/-- One cell. -/
theorem clearBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {y₀ : Data 72}
    (hfit : Fits w (slotIA f N s)) (y : Data 72) (hy : ClearInv x N s f y₀ (y.regs sl) y)
    (hlt : y.regs sl < N * N) :
    ∃ z, ExecWithin w clearBody y z 3 ∧ ClearInv x N s f y₀ (y.regs sl + 1) z ∧
      z.regs sl = y.regs sl + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs sl = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hsI : slotIA f N s = slotPA f N s + N * N := rfl
  have hf1 : Fits w (slotPA f N s + i) := hfit.of_le (by omega)
  have hf2 : Fits w (i + 1) := hfit.of_le (by omega)
  have hlay := hy.lay
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => 0)
    (z := Function.update y.mem (slotPA f N s + i) 0) hy.done hy.rest rfl
  unfold clearBody
  wram_exec [hlay.r_slotP, hi, hlay.r_zero, hlay.r_one]
  exact ⟨⟨by lay_step, by wram_simp [hy.r_lim], by wram_simp; exact hc', by wram_simp; exact hr'⟩,
    by wram_simp⟩

/-- **The cleared slot pointer table.** -/
theorem clearLoop_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72) (hlay : Lay x N s f y)
    (hsl : y.regs sl = 0) (hlim : y.regs lim = N * N) (hfit : Fits w (slotIA f N s)) :
    ∃ z, ExecWithin w clearLoop y z (N * N * 5 + 2) ∧ Lay x N s f z ∧
      (∀ c < N * N, z.mem (slotPA f N s + c) = 0) ∧
      (∀ a, ¬(slotPA f N s ≤ a ∧ a < slotPA f N s + N * N) → z.mem a = y.mem a) := by
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (x := y) (index := sl) (limit := lim) (body := clearBody)
      (ClearInv x N s f y) (fun y' hy' => hy'.r_lim)
      (fun y' hy' hlt => clearBody_step hfit y' hy' hlt) (by omega)
      (by rw [hsl]; exact ⟨hlay, hlim, fun t ht => absurd ht (Nat.not_lt_zero t), fun a _ => rfl⟩)
  rw [hsl, Nat.sub_zero] at hz
  exact ⟨z, hz, hzI.lay, hzI.done, hzI.rest⟩

/-- The diagonal slot `(sl, sl)`: the identity, index `s`. -/
def diagBody : Code .standard 72 := ram[
  ra ← sl * nn; ra ← ra + sl; rt ← slotP + ra; *rt ← idp; rt ← slotI + ra; *rt ← ns;
  sl ← sl + one ]

/-- The diagonal slots. -/
def diagLoop : Code .standard 72 := .loop (.lt sl nn) diagBody

/-- The invariant of `diagLoop` after `i` levels, from the data `y₀`. -/
structure DiagInv (x : Data 72) (N s f : ℕ) (y₀ : Data 72) (i : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  done : ∀ k < i, y.mem (slotPA f N s + (k * N + k)) = permBase f N s ∧
    y.mem (slotIA f N s + (k * N + k)) = s
  rest : ∀ a, (∀ k < i, a ≠ slotPA f N s + (k * N + k) ∧ a ≠ slotIA f N s + (k * N + k)) →
    y.mem a = y₀.mem a

/-- The diagonal cells increase with the level. -/
theorem diag_lt {N k i : ℕ} (h : k < i) : k * N + k < i * N + i := by
  have := Nat.mul_le_mul_right N h.le
  omega

/-- One level. -/
theorem diagBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {y₀ : Data 72}
    (hfit : Fits w (permBase f N s)) (y : Data 72) (hy : DiagInv x N s f y₀ (y.regs sl) y)
    (hlt : y.regs sl < N) :
    ∃ z, ExecWithin w diagBody y z 7 ∧ DiagInv x N s f y₀ (y.regs sl + 1) z ∧
      z.regs sl = y.regs sl + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs sl = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hlo := layout_order f N s
  have hcl := cell_lt hlt hlt
  have hcP := slotPA_cell_lt (f := f) (s := s) hlt hlt
  have hcI := slotIA_cell_lt (f := f) (s := s) hlt hlt
  have hB := tAd_lt_permBase (f := f) (s := s) (show N - 1 < N by omega)
  have hf1 : Fits w (slotIA f N s + (i * N + i)) := hfit.of_le (by omega)
  have hf2 : Fits w (i * N + i) := hfit.of_le (by omega)
  have hf3 : Fits w (i + 1) := hfit.of_le (by omega)
  have hlay := hy.lay
  unfold diagBody
  wram_exec [hi, hlay.r_nn, hlay.r_slotP, hlay.r_idp, hlay.r_slotI, hlay.r_ns, hlay.r_one]
  refine ⟨⟨by lay_step, fun k hk => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · by_cases hki : k = i
    · subst hki
      wram_simp
    · have hkl := diag_lt (N := N) (show k < i by omega)
      have hcl' := cell_lt (show k < N by omega) (show k < N by omega)
      obtain ⟨h1, h2⟩ := hy.done k (by omega)
      wram_simp
      exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := ha i (by omega)
    wram_simp
    exact hy.rest a fun k hk => ha k (by omega)

/-- **The diagonal slots**: the cells `(k, k)` of the slot tables hold the identity and the
index `s`; memory outside them is unchanged. -/
theorem diagLoop_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72) (hlay : Lay x N s f y)
    (hsl : y.regs sl = 0) (hfit : Fits w (permBase f N s)) :
    ∃ z, ExecWithin w diagLoop y z (N * 9 + 2) ∧ Lay x N s f z ∧
      (∀ k < N, z.mem (slotPA f N s + (k * N + k)) = permBase f N s ∧
        z.mem (slotIA f N s + (k * N + k)) = s) ∧
      (∀ a, (∀ k < N, a ≠ slotPA f N s + (k * N + k) ∧ a ≠ slotIA f N s + (k * N + k)) →
        z.mem a = y.mem a) := by
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (x := y) (index := sl) (limit := nn) (body := diagBody)
      (DiagInv x N s f y) (fun y' hy' => hy'.lay.r_nn)
      (fun y' hy' hlt => diagBody_step hfit y' hy' hlt) (by omega)
      (by rw [hsl]; exact ⟨hlay, fun t ht => absurd ht (Nat.not_lt_zero t), fun a _ => rfl⟩)
  rw [hsl, Nat.sub_zero] at hz
  exact ⟨z, hz, hzI.lay, hzI.done, hzI.rest⟩

/-! ### The lists `T(k)` -/

/-- The empty list `T(sl)`. -/
def tzBody : Code .standard 72 := ram[ ra ← sl * tSt; ra ← tB + ra; *ra ← zero; sl ← sl + one ]

/-- The empty lists below the top level. -/
def tzLoop : Code .standard 72 := .loop (.lt sl lim) tzBody

/-- The invariant of `tzLoop` after `i` lists, from the data `y₀`. -/
structure TzInv (x : Data 72) (N s f : ℕ) (y₀ : Data 72) (i : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_lim : y.regs lim = N - 1
  done : ∀ k < i, y.mem (tAd f N s k) = 0
  rest : ∀ a, (∀ k < i, a ≠ tAd f N s k) → y.mem a = y₀.mem a

/-- One list. -/
theorem tzBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {y₀ : Data 72}
    (hfit : Fits w (permBase f N s)) (y : Data 72) (hy : TzInv x N s f y₀ (y.regs sl) y)
    (hlt : y.regs sl < N - 1) :
    ∃ z, ExecWithin w tzBody y z 4 ∧ TzInv x N s f y₀ (y.regs sl + 1) z ∧
      z.regs sl = y.regs sl + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs sl = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hB := tAd_lt_permBase (f := f) (s := s) (show i < N by omega)
  have htAd : tBA f N s + i * tStr N = tAd f N s i := rfl
  have hf1 : Fits w (i * tStr N) := hfit.of_le (by unfold tAd at hB; omega)
  have hf2 : Fits w (tAd f N s i) := hfit.of_le (by omega)
  have hf3 : Fits w (i + 1) := hfit.of_le (by
    have : i ≤ i * tStr N := Nat.le_mul_of_pos_right i (by unfold tStr; omega)
    unfold tAd at hB
    omega)
  have hlay := hy.lay
  unfold tzBody
  wram_exec [hi, hlay.r_tSt, hlay.r_tB, htAd, hlay.r_zero, hlay.r_one]
  refine ⟨⟨by lay_step, by wram_simp [hy.r_lim], fun k hk => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · by_cases hki : k = i
    · subst hki
      wram_simp
    · have := tAd_mono f N s (show k + 1 ≤ i by omega)
      rw [tAd_succ] at this
      have hstr : tStr N = N * N + N * N + 1 := rfl
      wram_simp
      exact hy.done k (by omega)
  · have := ha i (by omega)
    wram_simp
    exact hy.rest a fun k hk => ha k (by omega)

/-- **The empty lists** `T(k)`, `k < N - 1`: their length cells hold `0`; memory outside them is
unchanged. -/
theorem tzLoop_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72) (hlay : Lay x N s f y)
    (hsl : y.regs sl = 0) (hlim : y.regs lim = N - 1) (hfit : Fits w (permBase f N s)) :
    ∃ z, ExecWithin w tzLoop y z (N * 6 + 2) ∧ Lay x N s f z ∧
      (∀ k < N - 1, z.mem (tAd f N s k) = 0) ∧
      (∀ a, (∀ k < N - 1, a ≠ tAd f N s k) → z.mem a = y.mem a) := by
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (x := y) (index := sl) (limit := lim) (body := tzBody)
      (TzInv x N s f y) (fun y' hy' => hy'.r_lim)
      (fun y' hy' hlt => tzBody_step hfit y' hy' hlt) (by omega)
      (by rw [hsl]; exact ⟨hlay, hlim, fun t ht => absurd ht (Nat.not_lt_zero t), fun a _ => rfl⟩)
  rw [hsl, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by have := Nat.mul_le_mul_right 6 (Nat.sub_le N 1); omega), hzI.lay,
    hzI.done, hzI.rest⟩

/-- The element `sl` of the top list: the pointer to `S[sl]` and the index `sl`. -/
def topBody : Code .standard 72 := ram[
  ra ← sl + sl; ra ← tAk + ra; ra ← ra + one; rt ← pS + one; rt ← rt + sl; rt ← *rt;
  *ra ← rt; ra ← ra + one; *ra ← sl; sl ← sl + one ]

/-- The elements of the top list. -/
def topLoop : Code .standard 72 := .loop (.lt sl ns) topBody

/-- The invariant of `topLoop` after `i` elements, from the data `y₀`. -/
structure TopInv (x : Data 72) (N s f : ℕ) (y₀ : Data 72) (i : ℕ) (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_tAk : y.regs tAk = tAd f N s (N - 1)
  done : ∀ t < i, y.mem (tAd f N s (N - 1) + (t + t) + 1) = y₀.mem (x.regs pS + 1 + t) ∧
    y.mem (tAd f N s (N - 1) + (t + t) + 1 + 1) = t
  rest : ∀ a, ¬(tAd f N s (N - 1) + 1 ≤ a ∧ a < tAd f N s (N - 1) + 1 + (i + i)) →
    y.mem a = y₀.mem a

/-- One element. -/
theorem topBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {y₀ : Data 72}
    (hP : x.regs pS + 1 + s ≤ f) (hfit : Fits w (permBase f N s)) (y : Data 72)
    (hy : TopInv x N s f y₀ (y.regs sl) y) (hlt : y.regs sl < s) :
    ∃ z, ExecWithin w topBody y z 10 ∧ TopInv x N s f y₀ (y.regs sl + 1) z ∧
      z.regs sl = y.regs sl + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs sl = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hlo := layout_order f N s
  have hpB : permBase f N s = tAd f N s (N - 1) + (s + s + 1) := rfl
  have hf1 : Fits w (tAd f N s (N - 1) + (i + i) + 1 + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (x.regs pS + 1 + i) := hfit.of_le (by omega)
  have hlay := hy.lay
  have hread : y.mem (x.regs pS + 1 + i) = y₀.mem (x.regs pS + 1 + i) :=
    hy.rest _ (by omega)
  unfold topBody
  wram_exec [hi, hy.r_tAk, hlay.r_one, hlay.r_pS, hread]
  refine ⟨⟨by lay_step, by wram_simp [hy.r_tAk], fun t ht => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · by_cases hti : t = i
    · subst hti
      wram_simp
    · obtain ⟨h1, h2⟩ := hy.done t (by omega)
      wram_simp
      exact ⟨h1, h2⟩
  · wram_simp
    exact hy.rest a (by omega)

/-- **The top list** `T(N - 1)`: the pointers to the elements of `S` and their indices; memory
outside them is unchanged. -/
theorem topLoop_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72) (hlay : Lay x N s f y)
    (hsl : y.regs sl = 0) (htAk : y.regs tAk = tAd f N s (N - 1))
    (hP : x.regs pS + 1 + s ≤ f) (hfit : Fits w (permBase f N s)) :
    ∃ z, ExecWithin w topLoop y z (s * 12 + 2) ∧ Lay x N s f z ∧
      (∀ t < s, z.mem (tAd f N s (N - 1) + (t + t) + 1) = y.mem (x.regs pS + 1 + t) ∧
        z.mem (tAd f N s (N - 1) + (t + t) + 1 + 1) = t) ∧
      (∀ a, ¬(tAd f N s (N - 1) + 1 ≤ a ∧ a < tAd f N s (N - 1) + 1 + (s + s)) →
        z.mem a = y.mem a) := by
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (x := y) (index := sl) (limit := ns) (body := topBody)
      (TopInv x N s f y) (fun y' hy' => hy'.lay.r_ns)
      (fun y' hy' hlt => topBody_step hP hfit y' hy' hlt) (by omega)
      (by rw [hsl]; exact ⟨hlay, htAk, fun t ht => absurd ht (Nat.not_lt_zero t), fun a _ => rfl⟩)
  rw [hsl, Nat.sub_zero] at hz
  exact ⟨z, hz, hzI.lay, hzI.done, hzI.rest⟩

/-! ### The initial state -/

/-- **The initial state in memory**, from the cells written by the initialization: the words of
`gen 0, …, gen s`, the identity at `permBase`, the diagonal slots and the other cleared slots, the
empty lists below the top level, and the top list copied from `S` (at `P`, below `f`). -/
theorem stateAt_init {w N f F P : ℕ} {S : List (Equiv.Perm (Fin N))} {m x₀ : ℕ → ℕ}
    (hS : PermListAt w x₀ P S f)
    (hprog : WordsAt m (f + 1) (slpWords ((List.range (S.length + 1)).map SLPInstr.gen))
      (slotPA f N S.length))
    (hid : PermAt w m (permBase f N S.length) (1 : Equiv.Perm (Fin N)) F)
    (hdiag : ∀ k < N, m (slotPA f N S.length + (k * N + k)) = permBase f N S.length ∧
      m (slotIA f N S.length + (k * N + k)) = S.length)
    (hoff : ∀ k < N, ∀ j < N, j ≠ k → m (slotPA f N S.length + (k * N + j)) = 0)
    (hlow : ∀ k < N - 1, m (tAd f N S.length k) = 0)
    (htopl : m (tAd f N S.length (N - 1)) = S.length)
    (htop : ∀ t < S.length, m (tAd f N S.length (N - 1) + (t + t) + 1) = x₀ (P + 1 + t) ∧
      m (tAd f N S.length (N - 1) + (t + t) + 1 + 1) = t)
    (hbelow : ∀ a < f, m a = x₀ a) :
    StateAt w m f S.length (init S) F := by
  have hlo := layout_order f N S.length
  have hF := hid.1
  have hSf := hS.1
  refine ⟨by rw [init_prog]; exact hprog, ⟨fun k hk j hj h => ?_, fun k hk j hj e h => ?_⟩,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, by omega⟩
  · rw [init_slot] at h
    have hjk : j ≠ k := fun hjk => by rw [ite_eq_left ⟨hk, hjk⟩] at h; cases h
    exact hoff k hk j hj hjk
  · rw [init_slot] at h
    split_ifs at h with hkj
    cases h
    obtain ⟨-, rfl⟩ := hkj
    obtain ⟨h1, h2⟩ := hdiag j hk
    rw [h1, h2]
    exact ⟨by omega, ⟨hid, Or.inr le_rfl⟩, rfl⟩
  · rw [init_gens]
    split_ifs with hkN
    · rw [hkN, htopl, length_topGens]
    · rw [hlow k (by omega)]
      rfl
  · rw [init_gens]
    split_ifs with hkN
    · subst hkN
      intro i hi
      have hi' : i < S.length := by rw [length_topGens] at hi; exact hi
      obtain ⟨h1, h2⟩ := htop i hi'
      have hget : (topGens S)[i] = (S.getD i 1, i) := by
        simp [topGens, List.getElem_map, List.getElem_range]
      rw [hget, List.getD_eq_getElem _ _ hi']
      refine ⟨?_, ?_⟩
      · rw [show tAd f N S.length (N - 1) + 1 + 2 * i =
          tAd f N S.length (N - 1) + (i + i) + 1 by omega, h1]
        have hPi := hS.2.2 i hi'
        have hb := hPi.1
        refine ⟨(hPi.mono_mem fun a ha => hbelow a ha).mono (by omega), Or.inl ?_⟩
        omega
      · rw [show tAd f N S.length (N - 1) + 2 + 2 * i =
          tAd f N S.length (N - 1) + (i + i) + 1 + 1 by omega, h2]
    · intro i hi
      simp at hi
  · rw [init_gens, ite_eq_right (by omega)]
    exact Nat.zero_le _
  · rw [init_gens, ite_eq_left (by omega), length_topGens]

/-! ### The initialization -/

/-- **The initialization**: the layout, the tables, and the registers `plen`, `pwr`. -/
def initCode : Code .standard 72 := ram[
  ⟪layoutCode⟫; lim ← ns + one; sl ← #0; ⟪progLoop⟫; lim ← nn * nn; sl ← #0; ⟪clearLoop⟫;
  sl ← #0; ⟪diagLoop⟫; lim ← nn - one; sl ← #0; ⟪tzLoop⟫;
  rk1 ← nn - one; tAk ← rk1 * tSt; tAk ← tB + tAk; *tAk ← ns; sl ← #0; ⟪topLoop⟫;
  plen ← ns + one; pwr ← plen + plen; pwr ← pb + pwr; pwr ← pwr + one ]

/-- The instruction bound of the initialization, for degree `N` and `s` generators. -/
def initTime (N s : ℕ) : ℕ :=
  layoutTime N + ((s + 1) * 9 + 2) + (N * N * 5 + 2) + (N * 9 + 2) + (N * 6 + 2) +
    (s * 12 + 2) + 20

/-- **The initialization** (refines `init`). With `S` at `pS` (`PermListAt`) and `g` at `pg`
(`PermAt`) below the frontier `f`, and `setupEnd f N |S|` fitting a word, the program sets the
layout registers (`Lay`), reaches the state `init S` (`StateAt`) with the frontier
`setupEnd f N |S|`, `plen = |S| + 1` and `pwr` after the words of the program, within
`initTime N |S|` instructions; memory below `f` is unchanged. -/
theorem initCode_exec {w : ℕ} (x : Data 72) {N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {g : Equiv.Perm (Fin N)} {f : ℕ} (hf : x.regs frontier = f)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hg : PermAt w x.mem (x.regs pg) g f)
    (hfit : Fits w (setupEnd f N S.length)) :
    ∃ z, ExecWithin w initCode x z (initTime N S.length) ∧ Lay x N S.length f z ∧
      StateAt w z.mem f S.length (init S) (z.regs frontier) ∧
      z.regs frontier = setupEnd f N S.length ∧ z.regs plen = (init S).prog.length ∧
      z.regs pwr = f + 1 + (slpWords (init S).prog).length ∧ (∀ a < f, z.mem a = x.mem a) := by
  have hlo := layout_order f N S.length
  have hP := hS.1
  have hse : setupEnd f N S.length = permBase f N S.length + (N + 1) := rfl
  have hfP : Fits w (permBase f N S.length) := hfit.of_le (by omega)
  have hpB₀ : permBase f N S.length = tAd f N S.length (N - 1) + (S.length + S.length + 1) := rfl
  have hfI : Fits w (slotIA f N S.length) := hfit.of_le (by omega)
  have hfS : Fits w (slotPA f N S.length) := hfit.of_le (by omega)
  have hc : cap N S.length = S.length + 1 + 3 * (N * N * N + N * N) + N := rfl
  have hsP : slotPA f N S.length = f + 1 + 3 * cap N S.length := rfl
  have hsI : slotIA f N S.length = slotPA f N S.length + N * N := rfl
  have hfs1 : Fits w (S.length + 1) := hfit.of_le (by omega)
  have hfNN : Fits w (N * N) := hfit.of_le (by omega)
  have hfT : Fits w (tAd f N S.length (N - 1)) := hfit.of_le (by omega)
  have hfT1 : Fits w ((N - 1) * tStr N) := hfit.of_le (by
    have htA₀ : tAd f N S.length (N - 1) = tBA f N S.length + (N - 1) * tStr N := rfl
    omega)
  have hfpw : Fits w (f + (S.length + 1 + (S.length + 1)) + 1) := hfit.of_le (by omega)
  obtain ⟨y₁, hy₁, hlay₁, hF₁, hid₁, hm₁⟩ := layoutCode_exec x hf hS hg hfit
  unfold initCode
  apply WP.exists_execWithin
  refine WP.seq ?_
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hlay₁.r_ns, hlay₁.r_one]
  refine WP.name fun y₂ hy₂ => ?_
  obtain ⟨y₃, hy₃, hlay₃, hpr₃, hm₃⟩ := progLoop_exec (x := x) y₂ (by subst hy₂; lay_step)
    (by subst hy₂; wram_simp) (by subst hy₂; wram_simp) hfS
  refine WP.of_execWithin hy₃ ?_
  wram_exec [hlay₃.r_nn]
  refine WP.name fun y₄ hy₄ => ?_
  obtain ⟨y₅, hy₅, hlay₅, hcl₅, hm₅⟩ := clearLoop_exec (x := x) y₄ (by subst hy₄; lay_step)
    (by subst hy₄; wram_simp) (by subst hy₄; wram_simp) hfI
  refine WP.of_execWithin hy₅ ?_
  wram_exec
  refine WP.name fun y₆ hy₆ => ?_
  obtain ⟨y₇, hy₇, hlay₇, hd₇, hm₇⟩ := diagLoop_exec (x := x) y₆ (by subst hy₆; lay_step)
    (by subst hy₆; wram_simp) hfP
  refine WP.of_execWithin hy₇ ?_
  wram_exec [hlay₇.r_nn, hlay₇.r_one]
  refine WP.name fun y₈ hy₈ => ?_
  obtain ⟨y₉, hy₉, hlay₉, hz₉, hm₉⟩ := tzLoop_exec (x := x) y₈ (by subst hy₈; lay_step)
    (by subst hy₈; wram_simp) (by subst hy₈; wram_simp) hfP
  refine WP.of_execWithin hy₉ ?_
  have htA : tBA f N S.length + (N - 1) * tStr N = tAd f N S.length (N - 1) := rfl
  wram_exec [hlay₉.r_nn, hlay₉.r_one, hlay₉.r_tSt, hlay₉.r_tB, htA, hlay₉.r_ns]
  refine WP.name fun y₁₀ hy₁₀ => ?_
  have hm₁₀ : y₁₀.mem = Function.update y₉.mem (tAd f N S.length (N - 1)) S.length := by
    subst hy₁₀; wram_simp
  obtain ⟨y₁₁, hy₁₁, hlay₁₁, ht₁₁, hm₁₁⟩ := topLoop_exec (x := x) y₁₀ (by subst hy₁₀; lay_step)
    (by subst hy₁₀; wram_simp) (by subst hy₁₀; wram_simp) (by have := hS.2.1; omega) hfP
  refine WP.of_execWithin hy₁₁ ?_
  wram_exec [hlay₁₁.r_ns, hlay₁₁.r_one, hlay₁₁.r_pb]
  -- the memory of each phase below `f`, and the cells of the tables
  have hpB : permBase f N S.length = tAd f N S.length (N - 1) + (S.length + S.length + 1) := rfl
  have hB0 : tAd f N S.length 0 = tBA f N S.length := by unfold tAd; omega
  have hTk : ∀ k < N - 1, tBA f N S.length ≤ tAd f N S.length k ∧
      tAd f N S.length k + 1 ≤ tAd f N S.length (N - 1) := by
    intro k hk
    have h1 := tAd_mono f N S.length (Nat.zero_le k)
    have h2 := tAd_mono f N S.length (show k + 1 ≤ N - 1 by omega)
    rw [tAd_succ] at h2
    exact ⟨by omega, by have hstr : tStr N = N * N + N * N + 1 := rfl; omega⟩
  have hTB : tBA f N S.length ≤ tAd f N S.length (N - 1) := by
    have := tAd_mono f N S.length (Nat.zero_le (N - 1)); omega
  -- memory after the slots, the lists and the top list, outside their cells
  have m11_10 : ∀ a, (a < tAd f N S.length (N - 1) + 1 ∨
      tAd f N S.length (N - 1) + 1 + (S.length + S.length) ≤ a) → y₁₁.mem a = y₁₀.mem a :=
    fun a ha => hm₁₁ a (by omega)
  have m10_9 : ∀ a, a ≠ tAd f N S.length (N - 1) → y₁₀.mem a = y₉.mem a := fun a ha => by
    rw [hm₁₀, Function.update_of_ne ha]
  have m9_7 : ∀ a, a < tBA f N S.length ∨ permBase f N S.length ≤ a → y₉.mem a = y₇.mem a := by
    intro a ha
    have hm := hm₉ a fun k hk => by have := hTk k hk; omega
    rw [hm]
    subst hy₈; rfl
  have m7_5 : ∀ a, (∀ k < N, a ≠ slotPA f N S.length + (k * N + k) ∧
      a ≠ slotIA f N S.length + (k * N + k)) → y₇.mem a = y₅.mem a := by
    intro a ha
    rw [hm₇ a ha]
    subst hy₆; rfl
  have m5_3 : ∀ a, (a < slotPA f N S.length ∨ slotPA f N S.length + N * N ≤ a) →
      y₅.mem a = y₃.mem a := by
    intro a ha
    rw [hm₅ a (by omega)]
    subst hy₄; rfl
  have m3_1 : ∀ a, (a < f + 1 ∨ f + 1 + 2 * (S.length + 1) ≤ a) → y₃.mem a = y₁.mem a := by
    intro a ha
    rw [hm₃ a (by omega)]
    subst hy₂; rfl
  have hdiagc : ∀ a, slotPA f N S.length ≤ a → a < tBA f N S.length →
      (a < slotPA f N S.length ∨ permBase f N S.length ≤ a) → False := fun a h1 h2 h3 => by
    omega
  -- below `slotPA`, after the program: all later phases write at or above `slotPA`
  have hlate : ∀ a, a < slotPA f N S.length → y₁₁.mem a = y₃.mem a := by
    intro a ha
    rw [m11_10 a (by omega), m10_9 a (by omega), m9_7 a (by omega)]
    rw [m7_5 a fun k hk => by
      have := cell_lt hk hk
      exact ⟨by omega, by omega⟩]
    exact m5_3 a (by omega)
  have hbelow : ∀ a < f, y₁₀.mem a = x.mem a := by
    intro a ha
    rw [m10_9 a (by omega), m9_7 a (by omega)]
    rw [m7_5 a fun k hk => by
      have := cell_lt hk hk
      exact ⟨by omega, by omega⟩]
    rw [m5_3 a (by omega), m3_1 a (by omega), hm₁ a (by omega)]
  have hfr₁₁ : y₁₁.regs frontier = setupEnd f N S.length := by
    rw [hy₁₁.regs_eq (by decide : topLoop.Preserves frontier)]
    subst hy₁₀; wram_simp
    rw [hy₉.regs_eq (by decide : tzLoop.Preserves frontier)]
    subst hy₈; wram_simp
    rw [hy₇.regs_eq (by decide : diagLoop.Preserves frontier)]
    subst hy₆; wram_simp
    rw [hy₅.regs_eq (by decide : clearLoop.Preserves frontier)]
    subst hy₄; wram_simp
    rw [hy₃.regs_eq (by decide : progLoop.Preserves frontier)]
    subst hy₂; wram_simp
    exact hF₁
  have hst : StateAt w y₁₁.mem f S.length (init S) (setupEnd f N S.length) := by
    refine stateAt_init (x₀ := x.mem) (P := x.regs pS) hS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hpr₃.frame fun c hc₁ hc₂ => hlate c hc₂
    · rw [hF₁] at hid₁
      refine hid₁.frame fun a ha₁ ha₂ => ?_
      rw [m11_10 a (by omega), m10_9 a (by omega), m9_7 a (by omega)]
      rw [m7_5 a fun k hk => by
        have := cell_lt hk hk
        exact ⟨by omega, by omega⟩]
      rw [m5_3 a (by omega), m3_1 a (by omega)]
    · intro k hk
      have hc := cell_lt hk hk
      rw [m11_10 _ (by omega), m10_9 _ (by omega), m9_7 _ (by omega),
        m11_10 (slotIA f N S.length + (k * N + k)) (by omega),
        m10_9 (slotIA f N S.length + (k * N + k)) (by omega),
        m9_7 (slotIA f N S.length + (k * N + k)) (by omega)]
      exact hd₇ k hk
    · intro k hk j hj hjk
      have hc := cell_lt hk hj
      rw [m11_10 _ (by omega), m10_9 _ (by omega), m9_7 _ (by omega)]
      rw [m7_5 _ fun k' hk' => by
        have := cell_lt hk' hk'
        refine ⟨fun e => hjk ?_, by omega⟩
        have := cell_inj (k := k) (k' := k') hj hk' (by omega)
        omega]
      exact hcl₅ _ hc
    · intro k hk
      have := hTk k hk
      rw [m11_10 _ (by omega), m10_9 _ (by omega)]
      exact hz₉ k hk
    · rw [m11_10 _ (by omega), hm₁₀, Function.update_self]
    · intro t ht
      obtain ⟨h1, h2⟩ := ht₁₁ t ht
      rw [h1, h2, hbelow _ (by have := hS.2.1; omega)]
      exact ⟨rfl, rfl⟩
    · intro a ha
      rw [m11_10 a (by omega), hbelow a ha]
  refine ⟨by unfold initTime layoutTime; omega, by lay_step, by wram_simp [hfr₁₁]; exact hst,
    by wram_simp [hfr₁₁], by wram_simp [init_prog]; simp,
    by wram_simp [init_prog, length_slpWords_gens]; omega, fun a ha => ?_⟩
  wram_simp
  rw [m11_10 a (by omega), hbelow a ha]

end SchreierSimsW

end ShortestVectorLIP.WordRAM
