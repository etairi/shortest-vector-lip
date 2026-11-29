import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW3

/-!
# Schreier–Sims on the word RAM, part 4: one step

A step of the Schreier–Sims algorithm ([Knu91, Sec. 2]; `Algorithm/SchreierSims.lean`), for the
pair `(τ, σ)` found at level `k`: with `π = τ * σ` and `j = π k`, append `mul iτ iσ` to the shared
program; fill an empty slot `σ_{kj}` with `π`, or else append `inv iσ_{kj}` and the `mul` of the two
new values, and add the residue `σ_{kj}⁻¹ * π` to `T(k - 1)` (`SchreierSims.step`,
`step_of_none`, `step_of_some`). This file is its word-RAM (Level W) counterpart, refining `step`
exactly on the representation `StateAt`. It proves no numbered lemma of the paper.

## The program

`stepCode` (in the register file of `Groups/SchreierSimsW1.lean`), from the result registers of
the search (`FoundAt`): `π` at the frontier (`PermMul`), the point `j = π k`, the words of the new
instructions at `pwr` in the program buffer, and either the slot cells (`π`, index `|prog|`) or
`σ_{kj}⁻¹` (`PermInv`), the residue (`PermMul`) and its cells in `T(k - 1)`. At most `3 (N + 1)`
cells are allocated.

## Main results

* `stateAt_step_none`, `stateAt_step_some`: the new state in memory, from the cells written.
* `stepCode_exec`: the program refines `step` within `stepTime N = 25 N + 88` instructions.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace SchreierSimsW

open Algorithm Algorithm.SchreierSims

/-! ### The new state in memory -/

/-- The room of the lists `T(k)` in a state satisfying the invariant: `N²` below the top level,
and `s = |S|` at the top. -/
theorem room_of_invariant {N s : ℕ} {S : List (Equiv.Perm (Fin N))}
    {st : SchreierSims.State N} (hinv : Invariant S st) (hS : S.length = s) :
    (∀ k, k + 1 < N → (st.gens k).length ≤ N * N) ∧
      (∀ k, k + 1 = N → (st.gens k).length ≤ s) := by
  refine ⟨fun k hk => length_gens_le hinv hk, fun k hk => ?_⟩
  have : k = N - 1 := by omega
  rw [this, hinv.gens_top, length_topGens, hS]

/-- A word array depends only on its own cells. -/
theorem wordsAt_frame_cells {m m' : ℕ → ℕ} {p X : ℕ} {l : List ℕ} (h : WordsAt m p l X)
    (hm : ∀ c, p ≤ c → c < p + l.length → m' c = m c) : WordsAt m' p l X :=
  ⟨h.1, fun a ha => by rw [hm (p + a) (by omega) (by omega), h.2 a ha]⟩

/-- **The state after a step that fills a slot**, from the cells written by the step: the words
`1, iτ, iσ` after the program, the slot cells (`π` at `F`, index `|prog|`), and memory below `F`
unchanged elsewhere. -/
theorem stateAt_step_none {w N s f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {st : SchreierSims.State N} {F F' : ℕ} {m mz : ℕ → ℕ} {k : ℕ}
    {τ σ : Equiv.Perm (Fin N) × ℕ} (hst : StateAt w m f s st F)
    (hinv' : Invariant S (step st k τ σ)) (hS : S.length = s) (hk : k < N)
    (hslot : st.slot k (app (τ.1 * σ.1) k) = none)
    (hcap : (step st k τ σ).prog.length ≤ cap N s) (hπ : PermAt w mz F (τ.1 * σ.1) F')
    (hw : WordsAt mz (f + 1 + (slpWords st.prog).length) [1, τ.2, σ.2] (slotPA f N s))
    (hc₀ : mz (slotPA f N s + (k * N + app (τ.1 * σ.1) k)) = F)
    (hc₁ : mz (slotIA f N s + (k * N + app (τ.1 * σ.1) k)) = st.prog.length)
    (hrest : ∀ a < F, (a < f + 1 + (slpWords st.prog).length ∨
        f + 1 + (slpWords st.prog).length + 3 ≤ a) →
      a ≠ slotPA f N s + (k * N + app (τ.1 * σ.1) k) →
      a ≠ slotIA f N s + (k * N + app (τ.1 * σ.1) k) → mz a = m a) :
    StateAt w mz f s (step st k τ σ) F' := by
  have hjN : app (τ.1 * σ.1) k < N := app_lt _ hk
  have hlo := layout_order f N s
  have hfr := hst.fr
  have hF' : F + 1 + N ≤ F' := hπ.1
  have hroom := room_of_invariant hinv' hS
  have hpwb : f + 1 + (slpWords st.prog).length + 3 ≤ slotPA f N s := by
    have h1 := length_slpWords_le (step st k τ σ).prog
    rw [step_of_none hslot] at h1 hcap
    simp only [slpWords_append, List.length_append, List.length_singleton] at h1 hcap
    have h2 : (slpWords [SLPInstr.mul τ.2 σ.2]).length = 3 := rfl
    unfold slotPA
    omega
  have hc0 := slotPA_cell_lt (f := f) (s := s) hk hjN
  have hc1 := slotIA_cell_lt (f := f) (s := s) hk hjN
  have hR : ∀ a < F, (a < f ∨ permBase f N s ≤ a) → mz a = m a := by
    intro a ha h
    apply hrest a ha
    · rcases h with h | h
      · left; omega
      · right; omega
    · rcases h with h | h <;> omega
    · rcases h with h | h <;> omega
  rw [step_of_none hslot] at hroom ⊢
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, hroom.1, hroom.2, by omega⟩
  · simp only
    rw [slpWords_append]
    refine (wordsAt_frame_cells hst.prog fun c hc₁ hc₂ => ?_).append hw
    have := hst.prog.1
    exact hrest c (by omega) (Or.inl hc₂) (by omega) (by omega)
  · intro k' hk' j' hj' h
    simp only [setSlot_apply] at h
    split_ifs at h with hkj
    have hcc := cell_lt hk' hj'
    have hne : slotPA f N s + (k' * N + j') ≠ slotPA f N s + (k * N + app (τ.1 * σ.1) k) := by
      intro e
      exact hkj (cell_inj hj' hjN (by omega))
    rw [hrest _ (by omega) (Or.inr (by omega)) hne (by omega)]
    exact hst.slots.none_cell k' hk' j' hj' h
  · intro k' hk' j' hj' e h
    simp only [setSlot_apply] at h
    split_ifs at h with hkj
    · obtain ⟨rfl, rfl⟩ := hkj
      cases h
      refine ⟨by rw [hc₀]; omega, ⟨by rw [hc₀]; exact hπ, Or.inr (by rw [hc₀]; omega)⟩,
        by rw [hc₁]⟩
    · have hcc := cell_lt hk' hj'
      have hne : slotPA f N s + (k' * N + j') ≠ slotPA f N s + (k * N + app (τ.1 * σ.1) k) := by
        intro e
        exact hkj (cell_inj hj' hjN (by omega))
      have hne' : slotIA f N s + (k' * N + j') ≠ slotIA f N s + (k * N + app (τ.1 * σ.1) k) := by
        intro e
        exact hkj (cell_inj hj' hjN (by omega))
      obtain ⟨e1, e2, e3⟩ := hst.slots.some_cell k' hk' j' hj' e h
      rw [hrest _ (by omega) (Or.inr (by omega)) hne (by omega),
        hrest (slotIA f N s + (k' * N + j')) (by omega) (Or.inr (by omega)) (by omega) hne']
      exact ⟨e1, (e2.frame hR).mono (by omega), e3⟩
  · intro k' hk'
    have := tAd_lt_permBase (f := f) (s := s) hk'
    have := tAd_mono f N s (Nat.zero_le k')
    have h0 : tAd f N s 0 = tBA f N s := by unfold tAd; omega
    rw [hrest _ (by omega) (Or.inr (by omega)) (by omega) (by omega)]
    exact hst.gens_len k' hk'
  · intro k' hk' i hi
    have hcl := hst.gens_cell_lt hk' hi
    have := tAd_mono f N s (Nat.zero_le k')
    have h0 : tAd f N s 0 = tBA f N s := by unfold tAd; omega
    obtain ⟨e1, e2⟩ := hst.gens_ent k' hk' i hi
    rw [hrest _ (by omega) (Or.inr (by omega)) (by omega) (by omega),
      hrest (tAd f N s k' + 2 + 2 * i) (by omega) (Or.inr (by omega)) (by omega) (by omega)]
    exact ⟨(e1.frame hR).mono (by omega), e2⟩

/-- **The state after a step with a filled slot**, from the cells written by the step: the words
`1, iτ, iσ, 2, iρ, 1, L + 1, L` after the program (`L = |prog|`), the residue at `Pr ≥ F` with its
cells in `T(k - 1)` (pointer, index `L + 2`, and the new length), and memory below `F` unchanged
elsewhere. -/
theorem stateAt_step_some {w N s f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {st : SchreierSims.State N} {F F' Pr : ℕ} {m mz : ℕ → ℕ} {k : ℕ}
    {τ σ ρ : Equiv.Perm (Fin N) × ℕ} (hst : StateAt w m f s st F)
    (hinv' : Invariant S (step st k τ σ)) (hS : S.length = s) (hk : k < N)
    (hslot : st.slot k (app (τ.1 * σ.1) k) = some ρ) (hlow : k - 1 + 1 < N)
    (hcap : (step st k τ σ).prog.length ≤ cap N s) (hFr : F ≤ Pr)
    (hr : PermAt w mz Pr (ρ.1⁻¹ * (τ.1 * σ.1)) F')
    (hw : WordsAt mz (f + 1 + (slpWords st.prog).length)
      [1, τ.2, σ.2, 2, ρ.2, 1, st.prog.length + 1, st.prog.length] (slotPA f N s))
    (hlen : mz (tAd f N s (k - 1)) = (st.gens (k - 1)).length + 1)
    (hptr : mz (tAd f N s (k - 1) + ((st.gens (k - 1)).length + (st.gens (k - 1)).length) + 1)
      = Pr)
    (hidx : mz (tAd f N s (k - 1) + ((st.gens (k - 1)).length + (st.gens (k - 1)).length) + 1
      + 1) = st.prog.length + 2)
    (hrest' : ∀ a < F, (a < f + 1 + (slpWords st.prog).length ∨
        f + 1 + (slpWords st.prog).length + 8 ≤ a) → a ≠ tAd f N s (k - 1) →
      a ≠ tAd f N s (k - 1) + ((st.gens (k - 1)).length + (st.gens (k - 1)).length) + 1 →
      a ≠ tAd f N s (k - 1) + ((st.gens (k - 1)).length + (st.gens (k - 1)).length) + 1 + 1 →
      mz a = m a) :
    StateAt w mz f s (step st k τ σ) F' := by
  have hrest : ∀ a < F, (a < f + 1 + (slpWords st.prog).length ∨
        f + 1 + (slpWords st.prog).length + 8 ≤ a) → a ≠ tAd f N s (k - 1) →
      a ≠ tAd f N s (k - 1) + 1 + 2 * (st.gens (k - 1)).length →
      a ≠ tAd f N s (k - 1) + 2 + 2 * (st.gens (k - 1)).length → mz a = m a :=
    fun a ha h1 h2 h3 h4 => hrest' a ha h1 h2 (by omega) (by omega)
  rw [show tAd f N s (k - 1) + ((st.gens (k - 1)).length + (st.gens (k - 1)).length) + 1 =
    tAd f N s (k - 1) + 1 + 2 * (st.gens (k - 1)).length by omega] at hptr
  rw [show tAd f N s (k - 1) + ((st.gens (k - 1)).length + (st.gens (k - 1)).length) + 1 + 1 =
    tAd f N s (k - 1) + 2 + 2 * (st.gens (k - 1)).length by omega] at hidx
  have hlo := layout_order f N s
  have hfr := hst.fr
  have hF' : Pr + 1 + N ≤ F' := hr.1
  have hroom := room_of_invariant hinv' hS
  have hroomk : (st.gens (k - 1)).length + 1 ≤ N * N := by
    have := hroom.1 (k - 1) hlow
    rw [step_of_some hslot] at this
    simp only [addGen_self, List.length_append, List.length_singleton] at this
    exact this
  have hpwb : f + 1 + (slpWords st.prog).length + 8 ≤ slotPA f N s := by
    have h1 := length_slpWords_le (step st k τ σ).prog
    rw [step_of_some hslot] at h1 hcap
    simp only [slpWords_append, List.length_append, List.length_cons, List.length_nil] at h1 hcap
    have h2 : (slpWords [SLPInstr.mul τ.2 σ.2, SLPInstr.inv ρ.2,
      SLPInstr.mul (st.prog.length + 1) st.prog.length]).length = 8 := rfl
    unfold slotPA
    omega
  -- the cells of `T(k - 1)`, inside its stride
  have hA := tAd_mono f N s (show k - 1 + 1 ≤ N - 1 by omega)
  rw [tAd_succ] at hA
  have hstr : tStr N = N * N + N * N + 1 := rfl
  have hB := tAd_mono f N s (Nat.zero_le (k - 1))
  have h0 : tAd f N s 0 = tBA f N s := by unfold tAd; omega
  have hR : ∀ a < F, (a < f ∨ permBase f N s ≤ a) → mz a = m a := by
    intro a ha h
    apply hrest a ha
    · rcases h with h | h
      · left; omega
      · right; omega
    · rcases h with h | h <;> omega
    · rcases h with h | h <;> omega
    · rcases h with h | h <;> omega
  -- a cell `c` of another list `T(k')` avoids the new cells
  have hsep : ∀ k' < N, k' ≠ k - 1 → ∀ c, tAd f N s k' ≤ c →
      c ≤ tAd f N s k' + 2 * (st.gens k').length → c < F ∧
        (c < f + 1 + (slpWords st.prog).length ∨ f + 1 + (slpWords st.prog).length + 8 ≤ c) ∧
        c ≠ tAd f N s (k - 1) ∧ c ≠ tAd f N s (k - 1) + 1 + 2 * (st.gens (k - 1)).length ∧
        c ≠ tAd f N s (k - 1) + 2 + 2 * (st.gens (k - 1)).length := by
    intro k' hk' hne c hc₁ hc₂
    have hB' := tAd_mono f N s (Nat.zero_le k')
    have hP' := tAd_lt_permBase (f := f) (s := s) hk'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hC := tAd_mono f N s (show k' + 1 ≤ k - 1 by omega)
      rw [tAd_succ] at hC
      have hl := hroom.1 k' (by omega)
      rw [step_of_some hslot] at hl
      simp only [addGen_of_ne _ _ hne] at hl
      refine ⟨by omega, Or.inr (by omega), by omega, by omega, by omega⟩
    · have hC := tAd_mono f N s (show k - 1 + 1 ≤ k' by omega)
      rw [tAd_succ] at hC
      by_cases hk'' : k' + 1 < N
      · have hl := hroom.1 k' hk''
        rw [step_of_some hslot] at hl
        simp only [addGen_of_ne _ _ hne] at hl
        have := tAd_mono f N s (show k' + 1 ≤ N - 1 by omega)
        rw [tAd_succ] at this
        refine ⟨by omega, Or.inr (by omega), by omega, by omega, by omega⟩
      · have hl := hroom.2 k' (by omega)
        rw [step_of_some hslot] at hl
        simp only [addGen_of_ne _ _ hne] at hl
        have hk1 : k' = N - 1 := by omega
        subst hk1
        unfold permBase at hfr
        refine ⟨by omega, Or.inr (by omega), by omega, by omega, by omega⟩
  rw [step_of_some hslot] at hroom ⊢
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, hroom.1, hroom.2, by omega⟩
  · simp only
    rw [slpWords_append]
    refine (wordsAt_frame_cells hst.prog fun c hc₁ hc₂ => ?_).append hw
    have := hst.prog.1
    exact hrest c (by omega) (Or.inl hc₂) (by omega) (by omega) (by omega)
  · intro k' hk' j' hj' h
    have hcc := cell_lt hk' hj'
    rw [hrest _ (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega)]
    exact hst.slots.none_cell k' hk' j' hj' h
  · intro k' hk' j' hj' e h
    have hcc := cell_lt hk' hj'
    obtain ⟨e1, e2, e3⟩ := hst.slots.some_cell k' hk' j' hj' e h
    rw [hrest _ (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega),
      hrest (slotIA f N s + (k' * N + j')) (by omega) (Or.inr (by omega)) (by omega) (by omega)
        (by omega)]
    exact ⟨e1, (e2.frame hR).mono (by omega), e3⟩
  · intro k' hk'
    simp only [addGen_apply]
    split_ifs with hkk
    · subst hkk
      rw [hlen, List.length_append, List.length_singleton]
    · obtain ⟨d1, d2, d3, d4, d5⟩ := hsep k' hk' hkk (tAd f N s k') le_rfl (by omega)
      rw [hrest _ d1 d2 d3 d4 d5]
      exact hst.gens_len k' hk'
  · intro k' hk'
    dsimp only
    by_cases hkk : k' = k - 1
    · subst hkk
      rw [addGen_self]
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hin : i < (st.gens (k - 1)).length
      · rw [List.getElem_append_left hin]
        have hcl := hst.gens_cell_lt hk' hin
        obtain ⟨e1, e2⟩ := hst.gens_ent (k - 1) hk' i hin
        rw [hrest _ (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega),
          hrest (tAd f N s (k - 1) + 2 + 2 * i) (by omega) (Or.inr (by omega)) (by omega)
            (by omega) (by omega)]
        exact ⟨(e1.frame hR).mono (by omega), e2⟩
      · have hi' : i = (st.gens (k - 1)).length := by omega
        subst hi'
        rw [List.getElem_concat_length rfl, hptr, hidx]
        exact ⟨⟨hr, Or.inr (by omega)⟩, rfl⟩
    · rw [addGen_of_ne _ _ hkk]
      intro i hi
      obtain ⟨d1, d2, d3, d4, d5⟩ :=
        hsep k' hk' hkk (tAd f N s k' + 1 + 2 * i) (by omega) (by omega)
      obtain ⟨d1', d2', d3', d4', d5'⟩ :=
        hsep k' hk' hkk (tAd f N s k' + 2 + 2 * i) (by omega) (by omega)
      obtain ⟨e1, e2⟩ := hst.gens_ent k' hk' i hi
      rw [hrest _ d1 d2 d3 d4 d5, hrest _ d1' d2' d3' d4' d5']
      exact ⟨(e1.frame hR).mono (by omega), e2⟩

/-! ### The program -/

/-- **One step**, for the pair recorded by the search (level `rk`, `τ` at `rtp` with index `rtx`,
`σ` at `rsp` with index `rsx`): `π = τ * σ` at the frontier (`PermMul`, address `pp`), the point
`j = π k`, the instruction `mul iτ iσ` (index `ru = |prog|`); then either the slot cells of
`(k, j)`, or the instructions `inv iρ` and `mul (ru + 1) ru`, the inverse `σ_{kj}⁻¹` (`PermInv`),
the residue (`PermMul`) and its cells in `T(k - 1)`. -/
def stepCode : Code .standard 72 := ram[
  bPa ← rtp; bPb ← rsp; bFr ← frontier; ⟪PermMul.program.rename bank⟫; frontier ← bFr;
  pp ← bRes; ra ← pp + one; ra ← ra + rk; rj ← *ra; ra ← rk * nn; ra ← ra + rj;
  ru ← plen; rt ← slotP + ra; rq ← *rt;
  if rq = zero then [
    *rt ← pp; rt ← slotI + ra; *rt ← ru;
    *pwr ← one; rt ← pwr + one; *rt ← rtx; rt ← pwr + two; *rt ← rsx; pwr ← pwr + three;
    plen ← plen + one ]
  else [
    rt ← slotI + ra; rv ← *rt;
    bPa ← rq; bFr ← frontier; ⟪PermInv.program.rename bank⟫; frontier ← bFr;
    bPa ← bRes; bPb ← pp; bFr ← frontier; ⟪PermMul.program.rename bank⟫; frontier ← bFr;
    *pwr ← one; rt ← pwr + one; *rt ← rtx; rt ← pwr + two; *rt ← rsx; pwr ← pwr + three;
    *pwr ← two; rt ← pwr + one; *rt ← rv; pwr ← pwr + two;
    rt ← ru + one; *pwr ← one; rv ← pwr + one; *rv ← rt; rv ← pwr + two; *rv ← ru;
    pwr ← pwr + three; plen ← plen + three;
    rk1 ← rk - one; ra ← rk1 * tSt; ra ← tB + ra; rt ← *ra; rv ← rt + rt; rv ← ra + rv;
    rv ← rv + one; *rv ← bRes; rv ← rv + one; rj ← ru + two; *rv ← rj; rt ← rt + one;
    *ra ← rt ] ]

/-- The instruction bound of a step, for degree `N`. -/
def stepTime (N : ℕ) : ℕ := 25 * N + 88

/-- A step appends at least one instruction. -/
theorem length_prog_le_step {N : ℕ} (st : SchreierSims.State N) (k : ℕ)
    (τ σ : Equiv.Perm (Fin N) × ℕ) : st.prog.length + 1 ≤ (step st k τ σ).prog.length := by
  cases h : st.slot k (app (τ.1 * σ.1) k) with
  | none => rw [step_of_none h]; simp
  | some ρ => rw [step_of_some h]; simp

set_option maxHeartbeats 800000 in
/-- **One step** (refines `step`). With a state `st` satisfying the invariant at `y` (`StateAt`,
below the frontier `F`), the pair `findPair st = some (k, τ, σ)` in the result registers
(`FoundAt`), the program length in `plen` and the next word address in `pwr`, room for the new
program in the buffer, and `F + 3 (N + 1)` fitting a word, the program reaches the state
`step st k τ σ` (`StateAt`, with `plen` and `pwr` updated) within `stepTime N` instructions; the
frontier ends in `[F, F + 3 (N + 1)]` and memory below `f` is unchanged. -/
theorem stepCode_exec {w : ℕ} {x : Data 72} {N s f : ℕ} (y : Data 72)
    {S : List (Equiv.Perm (Fin N))} {st : SchreierSims.State N} {F k : ℕ}
    {τ σ : Equiv.Perm (Fin N) × ℕ} (hlay : Lay x N s f y) (hst : StateAt w y.mem f s st F)
    (hinv : Invariant S st) (hS : S.length = s) (hfp : findPair st = some (k, τ, σ))
    (hfd : FoundAt w f s F (some (k, τ, σ)) y) (hplen : y.regs plen = st.prog.length)
    (hpwr : y.regs pwr = f + 1 + (slpWords st.prog).length) (hF : y.regs frontier = F)
    (hcap : (step st k τ σ).prog.length ≤ cap N s) (hfit : Fits w (F + 3 * (N + 1))) :
    ∃ z, ExecWithin w stepCode y z (stepTime N) ∧
      StateAt w z.mem f s (step st k τ σ) (z.regs frontier) ∧
      z.regs plen = (step st k τ σ).prog.length ∧
      z.regs pwr = f + 1 + (slpWords (step st k τ σ).prog).length ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + 3 * (N + 1) ∧
      (∀ c < f, z.mem c = y.mem c) := by
  have hk := (findPair_eq_some hfp).1
  obtain ⟨-, hrk, hτp, hτx, hσp, hσx⟩ := hfd.on_some k τ σ rfl
  have hinv' := (invariant_step hinv hfp).1
  have hfr := hst.fr
  have hlo := layout_order f N s
  have hcap1 := (length_prog_le_step st k τ σ).trans hcap
  have hwl := length_slpWords_le st.prog
  have hpw3 : f + 1 + (slpWords st.prog).length + 3 ≤ slotPA f N s := by unfold slotPA; omega
  obtain ⟨Tp, hTp⟩ : ∃ Tp, y.regs rtp = Tp := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ Sp, y.regs rsp = Sp := ⟨_, rfl⟩
  rw [hTp] at hτp
  rw [hSp] at hσp
  obtain ⟨pw, hpw⟩ : ∃ pw, f + 1 + (slpWords st.prog).length = pw := ⟨_, rfl⟩
  rw [hpw] at hpwr hpw3
  obtain ⟨L, hL⟩ : ∃ L, st.prog.length = L := ⟨_, rfl⟩
  rw [hL] at hplen hcap1
  unfold stepCode
  wram_exec [hTp, hSp, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bFr = F := by subst hy₁; wram_simp
  have hτA : PermAt w y₁.mem (y₁.regs bPa) τ.1 F := by subst hy₁; wram_simp; exact hτp.1
  have hσA : PermAt w y₁.mem (y₁.regs bPb) σ.1 F := by subst hy₁; wram_simp; exact hσp.1
  have hfMul : Fits w (F + PermMul.alloc N) := hfit.of_le (by unfold PermMul.alloc; omega)
  wram_call (PermMul.exec (y₁.comap bank) (f := F) (σ := τ.1) (τ := σ.1) e₁ hτA hσA hfMul)
    renamed bank_injective with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F (τ.1 * σ.1) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + (N + 1) := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 1 + N ≤ F₂ := hP₂'.1
  have g₂ : ∀ r : Fin 72, 12 ≤ r.val → y₂.regs r = y.regs r := by
    intro r hr
    rw [hout₂ r (bank_ne hr)]
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  have em₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc]; subst hy₁; rfl
  have hlay₂ : Lay x N s f y₂ := (by subst hy₁; lay_step : Lay x N s f y₁).bank hout₂
  have hrk₂ : y₂.regs rk = k := (g₂ rk (by decide)).trans hrk
  have hpw₂ : y₂.regs pwr = pw := (g₂ pwr (by decide)).trans hpwr
  have hrtx₂ : y₂.regs rtx = τ.2 := (g₂ rtx (by decide)).trans hτx
  have hrsx₂ : y₂.regs rsx = σ.2 := (g₂ rsx (by decide)).trans hσx
  have hpl₂ : y₂.regs plen = L := (g₂ plen (by decide)).trans hplen
  have hπk : y₂.mem (F + 1 + k) = ((τ.1 * σ.1) ⟨k, hk⟩ : ℕ) := hP₂'.2.2 ⟨k, hk⟩
  have hjN : ((τ.1 * σ.1) ⟨k, hk⟩ : ℕ) < N := ((τ.1 * σ.1) ⟨k, hk⟩).2
  have happ : app (τ.1 * σ.1) k = ((τ.1 * σ.1) ⟨k, hk⟩ : ℕ) := app_of_lt _ hk
  obtain ⟨j, hj⟩ : ∃ j, ((τ.1 * σ.1) ⟨k, hk⟩ : ℕ) = j := ⟨_, rfl⟩
  rw [hj] at hπk hjN happ
  have hcl := cell_lt hk hjN
  have hcP := slotPA_cell_lt (f := f) (s := s) hk hjN
  have hcI := slotIA_cell_lt (f := f) (s := s) hk hjN
  have hf1 : Fits w (F + 1 + k) := hfit.of_le (by omega)
  have hf2 : Fits w (k * N + j) := hfit.of_le (by omega)
  have hf3 : Fits w (pw + 3) := hfit.of_le (by omega)
  have hf4 : Fits w (L + 1) := hfit.of_le (by unfold slotPA at hlo; omega)
  have hf4' : Fits w (L + 3) := hfit.of_le (by unfold slotPA at hlo; omega)
  have hf5 : Fits w (slotPA f N s + (k * N + j)) := hfit.of_le (by omega)
  have hf6 : Fits w (slotIA f N s + (k * N + j)) := hfit.of_le (by omega)
  cases hs : st.slot k j with
  | none =>
    have hcell : y₂.mem (slotPA f N s + (k * N + j)) = 0 := by
      rw [em₂ _ (by omega)]; exact hst.slots.none_cell k hk j hjN hs
    wram_exec [r₂, hF₂, hπk, hrk₂, hlay₂.r_nn, hpw₂, hlay₂.r_one, hrtx₂, hrsx₂, hlay₂.r_two,
      hlay₂.r_three, hpl₂, hlay₂.r_slotP, hcell, hlay₂.r_zero, hlay₂.r_slotI]
    have hs' : st.slot k (app (τ.1 * σ.1) k) = none := by rw [happ]; exact hs
    have hpl' : (step st k τ σ).prog.length = L + 1 := by
      rw [step_of_none hs']; simp [hL]
    have hpw' : f + 1 + (slpWords (step st k τ σ).prog).length = pw + 3 := by
      rw [step_of_none hs', slpWords_append, List.length_append, ← Nat.add_assoc, hpw]; rfl
    refine ⟨by unfold stepTime PermMul.time; omega, ?_, by wram_simp [hpl'],
      by wram_simp [hpw'], by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩
    · wram_simp
      refine stateAt_step_none (m := y.mem) hst hinv' hS hk hs' hcap ?_ ?_ ?_ ?_ ?_
      · refine hP₂'.frame fun c hc₁ hc₂ => ?_
        simp (disch := omega) only [Function.update_of_ne]
      · rw [hpw]
        refine SLPMulW.wordsAt_three (by omega) ?_ ?_ ?_
        all_goals simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · rw [happ]; simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · rw [happ, hL]; simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · intro a ha h1 h2 h3
        rw [hpw] at h1
        rw [happ] at h2 h3
        simp (disch := omega) only [Function.update_of_ne]
        exact em₂ a ha
    · wram_simp
      exact em₂ c (by omega)
  | some ρ =>
    obtain ⟨hpos, hpe, hidx⟩ := hst.slots.some_cell k hk j hjN ρ hs
    obtain ⟨Pq, hPq⟩ : ∃ Pq, y.mem (slotPA f N s + (k * N + j)) = Pq := ⟨_, rfl⟩
    rw [hPq] at hpe hpos
    have hcell : y₂.mem (slotPA f N s + (k * N + j)) = Pq := by
      rw [em₂ _ (by omega)]; exact hPq
    have hne : Pq ≠ 0 := by omega
    have hidx₂ : y₂.mem (slotIA f N s + (k * N + j)) = ρ.2 := by
      rw [em₂ _ (by omega)]; exact hidx
    have hs' : st.slot k (app (τ.1 * σ.1) k) = some ρ := by rw [happ]; exact hs
    have hlow := step_some_level hinv hfp hs'
    have hroom := length_addGen_le hinv hfp hs'
    have hk1N : k - 1 < N := by omega
    have hB1 := tAd_mono f N s (Nat.zero_le (k - 1))
    have hB0 : tAd f N s 0 = tBA f N s := by unfold tAd; omega
    have hB2 := tAd_lt_permBase (f := f) (s := s) hk1N
    have htAd' : tBA f N s + (k - 1) * tStr N = tAd f N s (k - 1) := rfl
    have hroomA : tAd f N s (k - 1) + 2 + 2 * (st.gens (k - 1)).length < permBase f N s := by
      have hA := tAd_mono f N s (show k - 1 + 1 ≤ N - 1 by omega)
      rw [tAd_succ] at hA
      have hstr : tStr N = N * N + N * N + 1 := rfl
      unfold permBase
      omega
    have hTF : tAd f N s (k - 1) < F := by omega
    have hfT : Fits w (tAd f N s (k - 1) + 2 + 2 * (st.gens (k - 1)).length) :=
      hfit.of_le (by omega)
    have hfk1 : Fits w ((k - 1) * tStr N) := hfit.of_le (by unfold tAd at hB2; omega)
    have hf9 : Fits w (L + 2) := hfit.of_le (by unfold slotPA at hlo; omega)
    have hpw8 : pw + 8 ≤ slotPA f N s := by
      have h1 := length_slpWords_le st.prog
      have h2 := hcap
      rw [step_of_some hs'] at h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h2
      unfold slotPA
      omega
    have hf7 : Fits w (pw + 3 + 2 + 2) := hfit.of_le (by omega)
    wram_exec [r₂, hF₂, hπk, hrk₂, hlay₂.r_nn, hlay₂.r_one, hpl₂, hlay₂.r_slotP, hcell, hne,
      hlay₂.r_zero, hlay₂.r_slotI, hidx₂]
    refine WP.name fun y₃ hy₃ => ?_
    have e₃ : y₃.regs bFr = F₂ := by subst hy₃; wram_simp
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have hpq1 := hpe.1.1
    have hρA : PermAt w y₃.mem (y₃.regs bPa) ρ.1 F₂ := by
      have : y₃.regs bPa = Pq := by subst hy₃; wram_simp
      rw [this, em₃]
      exact (hpe.1.frame fun c hc₁ hc₂ => em₂ c (by omega)).mono (by omega)
    have hfInv : Fits w (F₂ + PermInv.alloc N) := hfit.of_le (by unfold PermInv.alloc; omega)
    wram_call (PermInv.exec (y₃.comap bank) (f := F₂) (σ := ρ.1) e₃ hρA hfInv)
      renamed bank_injective with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -⟩, hout₄⟩
    have r₄ : y₄.regs bRes = F₂ := hres₄
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFr = F' := ⟨_, rfl⟩
    have hP₄' : PermAt w y₄.mem F₂ ρ.1⁻¹ F₄ := by rw [← hF₄]; exact hP₄
    have hhi₄' : F₄ ≤ F₂ + (N + 1) := by rw [← hF₄]; exact hhi₄
    have hlo₄ : F₂ + 1 + N ≤ F₄ := hP₄'.1
    have pp₄ : y₄.regs pp = F := by
      rw [hout₄ pp (bank_ne (by decide))]; subst hy₃; wram_simp
    wram_exec [r₄, hF₄, pp₄]
    refine WP.name fun y₅ hy₅ => ?_
    have e₅ : y₅.regs bFr = F₄ := by subst hy₅; wram_simp
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    have hinvA : PermAt w y₅.mem (y₅.regs bPa) ρ.1⁻¹ F₄ := by
      have : y₅.regs bPa = F₂ := by subst hy₅; wram_simp
      rw [this, em₅]; exact hP₄'
    have hπA : PermAt w y₅.mem (y₅.regs bPb) (τ.1 * σ.1) F₄ := by
      have : y₅.regs bPb = F := by subst hy₅; wram_simp [pp₄]
      rw [this, em₅]
      refine (hP₂'.frame fun c hc₁ hc₂ => ?_).mono (by omega)
      rw [hmem₄ c (by omega), em₃]
    have hfMul2 : Fits w (F₄ + PermMul.alloc N) := hfit.of_le (by unfold PermMul.alloc; omega)
    wram_call (PermMul.exec (y₅.comap bank) (f := F₄) (σ := ρ.1⁻¹) (τ := τ.1 * σ.1) e₅ hinvA
        hπA hfMul2)
      renamed bank_injective with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
    have r₆ : y₆.regs bRes = F₄ := hres₆
    obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs bFr = F' := ⟨_, rfl⟩
    have hP₆' : PermAt w y₆.mem F₄ (ρ.1⁻¹ * (τ.1 * σ.1)) F₆ := by rw [← hF₆]; exact hP₆
    have hhi₆' : F₆ ≤ F₄ + (N + 1) := by rw [← hF₆]; exact hhi₆
    have hlo₆ : F₄ + 1 + N ≤ F₆ := hP₆'.1
    have g₆ : ∀ r : Fin 72, 12 ≤ r.val → r ≠ frontier → y₆.regs r = y₃.regs r := by
      intro r hr hrf
      rw [hout₆ r (bank_ne hr)]
      have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
      have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
      have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
      subst hy₅
      wram_simp
      exact hout₄ r (bank_ne hr)
    have m₆ : ∀ a < F, y₆.mem a = y.mem a := fun a ha => by
      rw [hmem₆ a (by omega), em₅, hmem₄ a (by omega), em₃, em₂ a ha]
    have hlay₆ : Lay x N s f y₆ := by
      refine Lay.of_regs (y := y₂) hlay₂ fun r hr => ?_
      have hr' : 12 ≤ r.val ∧ r ≠ frontier ∧ r ≠ pp ∧ r ≠ ra ∧ r ≠ rj ∧ r ≠ ru ∧ r ≠ rt ∧
          r ≠ rq ∧ r ≠ rv := by
        simp only [layRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> decide
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr'
      have n₁ : r ≠ bPa := fun h => by subst h; simp at h1
      have n₃ : r ≠ bFr := fun h => by subst h; simp at h1
      rw [g₆ r h1 h2]
      subst hy₃
      wram_simp
    have hpw₆ : y₆.regs pwr = pw := by
      rw [g₆ pwr (by decide) (by decide)]; subst hy₃; wram_simp [hpw₂]
    have hrtx₆ : y₆.regs rtx = τ.2 := by
      rw [g₆ rtx (by decide) (by decide)]; subst hy₃; wram_simp [hrtx₂]
    have hrsx₆ : y₆.regs rsx = σ.2 := by
      rw [g₆ rsx (by decide) (by decide)]; subst hy₃; wram_simp [hrsx₂]
    have hrv₆ : y₆.regs rv = ρ.2 := by
      rw [g₆ rv (by decide) (by decide)]; subst hy₃; wram_simp
    have hru₆ : y₆.regs ru = L := by
      rw [g₆ ru (by decide) (by decide)]; subst hy₃; wram_simp [hpl₂]
    have hpl₆ : y₆.regs plen = L := by
      rw [g₆ plen (by decide) (by decide)]; subst hy₃; wram_simp [hpl₂]
    have hrk₆ : y₆.regs rk = k := by
      rw [g₆ rk (by decide) (by decide)]; subst hy₃; wram_simp [hrk₂]
    have hn : y₆.mem (tAd f N s (k - 1)) = (st.gens (k - 1)).length := by
      rw [m₆ _ hTF]; exact hst.gens_len (k - 1) hk1N
    clear hy₃ hy₅ hout₄ hout₆ g₆ hP₄ hP₆ hP₂ hmem₄ hmem₆ hres₄ hres₆ hhi₄ hhi₆ hout₂ hmem₂ hres₂ hhi₂
    wram_exec [r₆, hF₆, hpw₆, hlay₆.r_one, hrtx₆, hlay₆.r_two, hrsx₆, hlay₆.r_three, hrv₆,
      hru₆, hpl₆, hrk₆, hlay₆.r_tSt, hlay₆.r_tB, htAd', hn]
    have hpl' : (step st k τ σ).prog.length = L + 3 := by
      rw [step_of_some hs']; simp [hL]
    have hpw' : f + 1 + (slpWords (step st k τ σ).prog).length = pw + 3 + 2 + 3 := by
      rw [step_of_some hs', slpWords_append, List.length_append, ← Nat.add_assoc, hpw]; rfl
    refine ⟨by unfold stepTime PermMul.time PermInv.time; omega, ?_, by wram_simp [hpl'],
      by wram_simp [hpw'], by wram_simp; omega, by wram_simp; omega, fun c hc => ?_⟩
    · wram_simp
      refine stateAt_step_some (m := y.mem) (Pr := F₄) hst hinv' hS hk hs' hlow hcap
        (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      · refine hP₆'.frame fun c hc₁ hc₂ => ?_
        simp (disch := omega) only [Function.update_of_ne]
      · rw [hpw, hL]
        refine ((SLPMulW.wordsAt_three (by omega) ?_ ?_ ?_).append
          (wordsAt_two (p := pw + 3) (by omega) ?_ ?_)).append
          (SLPMulW.wordsAt_three (p := pw + 3 + 2) (by omega) ?_ ?_ ?_)
        all_goals simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · simp only [Function.update_self]
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · rw [hL]; simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      · intro a ha h1 h2 h3 h4
        rw [hpw] at h1
        simp (disch := omega) only [Function.update_of_ne]
        exact m₆ a ha
    · wram_simp
      exact m₆ c (by omega)

end SchreierSimsW

end ShortestVectorLIP.WordRAM
