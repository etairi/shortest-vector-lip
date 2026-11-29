import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW5
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# Schreier–Sims on the word RAM, part 6: the loop, the query and the contract

This file completes the word-RAM (Level W) implementation of the constructive-membership oracle
`Algorithm.schreierSimsOracle` (`Algorithm/SchreierSims.lean`, the iterative Schreier–Sims
algorithm of [Knu91]). It proves the contract `MembershipCode schreierSimsOracle`
(`WordRAM/Groups/Orbit.lean`), which replaces the cited hypothesis "constructive membership"
([KL90, Secs. 3–4, 9]) by a verified program. It proves no numbered lemma of the paper.

## The program

`program` (72 registers, `Groups/SchreierSimsW1.lean`): the initialization (`initCode`,
`Groups/SchreierSimsW5.lean`), the main loop `mainLoop` (while `go = 1`: the search `findPairCode`,
then a step `stepCode` if a pair is found and `go = 0` otherwise), and the query `queryCode`: sift
`g` through all `N` levels; on success append the chain of `N` multiplications to the program
buffer (`chainLoop`), write its length and return it (`res`, `flag = 1`), and otherwise
`flag = 0`.

## Refinement

The main loop runs on the ghost state `i`, the number of iterations: the memory holds
`loopSt S i = loop i (init S)` (`MainInv`); while `go = 1` every iteration so far found a pair, so
`i ≤ N³ + N²` (`le_of_findPair_ne_none`), and the measure `N³ + N² + 1 - i` decreases
(`ExecWithin.loop_invariant_state`). When the loop stops, no pair is found, so the state is
`finalState S` (`loopSt_eq_finalState`). The query refines `SchreierSims.query`, hence the output is
exactly `SchreierSims.run S g = schreierSimsOracle.run S g`. There is no deviation from the Level-F
semantics.

## Costs

* `totalTime N s = initTime N s + 1 + ((N³ + N² + 1) (iterTime N s + 2) + 2) + queryTime N`, with
  `iterTime N s = findPairTime N s + stepTime N + 2`; `totalTime_le`: at most
  `2000 (N + s + 1)⁹`.
* `totalAlloc N s = setupEnd 0 N s + runAlloc N` cells above `f`; `totalAlloc_le`: at most
  `100 (N + s + 1)⁴`.
* Both are at most `citedPolyBound 10 (N + s) = (10 (N + s + 1))^10`, and so is the length of a
  returned program (`SchreierSims.length_run_le`).

## Main results

* `program_exec`: the program computes `SchreierSims.run S g` within `totalTime N |S|`
  instructions and `totalAlloc N |S|` cells.
* `schreierSimsCode : MembershipCode Algorithm.schreierSimsOracle`, with `c = 10`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace SchreierSimsW

open Algorithm Algorithm.SchreierSims

/-! ### The main loop -/

/-- One iteration: the search, then a step if a pair is found, and otherwise `go = 0`. -/
def iterBody : Code .standard 72 := ram[
  ⟪findPairCode⟫; if found = zero then [ go ← zero ] else [ ⟪stepCode⟫ ] ]

/-- The iterations, while `go = 1`. -/
def mainLoop : Code .standard 72 := .loop (.eq go one) iterBody

/-- The instruction bound of an iteration. -/
def iterTime (N s : ℕ) : ℕ := findPairTime N s + stepTime N + 2

/-- The cells used above the frontier of the initialization: three permutations per step for at
most `N³ + N² + 1` iterations, and the scratch of a search or a query. -/
def runAlloc (N : ℕ) : ℕ := 3 * (N + 1) * (N * N * N + N * N + 1) + pairAlloc N

/-- The registers that a step does not write. -/
theorem stepCode_preserves : ∀ r ∈ layRegs ++ [go], stepCode.Preserves r := by
  decide

/-- **The invariant of the main loop** after `i` iterations, for the input `x` (generators `S`,
`s = |S|`, initial frontier `f`): the layout, the state `loopSt S i` in memory with `plen` and
`pwr`, the frontier, memory below `f`, and the flag `go`: `1` if every iteration so far found a
pair, and `0` once no pair is found. -/
structure MainInv (w : ℕ) (x : Data 72) (N s f : ℕ) (S : List (Equiv.Perm (Fin N))) (i : ℕ)
    (y : Data 72) : Prop where
  lay : Lay x N s f y
  st : StateAt w y.mem f s (loopSt S i) (y.regs frontier)
  r_plen : y.regs plen = (loopSt S i).prog.length
  r_pwr : y.regs pwr = f + 1 + (slpWords (loopSt S i).prog).length
  fr_lo : setupEnd f N s ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ setupEnd f N s + 3 * (N + 1) * i
  bound : i ≤ N ^ 3 + N ^ 2 + 1
  mem : ∀ c < f, y.mem c = x.mem c
  r_go : y.regs go = 1 ∨ y.regs go = 0
  on_go : y.regs go = 1 → ∀ j < i, findPair (loopSt S j) ≠ none
  on_stop : y.regs go = 0 → findPair (loopSt S i) = none

/-- The cubes as products. -/
theorem pow_three_add_pow_two (N : ℕ) : N ^ 3 + N ^ 2 = N * N * N + N * N := by ring

/-- **One iteration.** -/
theorem iterBody_exec {w : ℕ} {x : Data 72} {N s f : ℕ} {S : List (Equiv.Perm (Fin N))}
    (hS : S.length = s) (hfit : Fits w (setupEnd f N s + runAlloc N)) {i : ℕ} (y : Data 72)
    (hy : MainInv w x N s f S i y) (hgo : y.regs go = 1) :
    ∃ z, ExecWithin w iterBody y z (iterTime N s) ∧ MainInv w x N s f S (i + 1) z := by
  have hi : i ≤ N ^ 3 + N ^ 2 := le_of_findPair_ne_none (hy.on_go hgo)
  have hpow := pow_three_add_pow_two N
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hF1 := hy.fr_lo
  have hF2 := hy.fr_hi
  rw [hFr] at hF1 hF2
  have hFi : 3 * (N + 1) * i ≤ 3 * (N + 1) * (N * N * N + N * N) :=
    Nat.mul_le_mul_left _ (by omega)
  have hFi' : 3 * (N + 1) * (i + 1) = 3 * (N + 1) * i + 3 * (N + 1) := Nat.mul_succ _ _
  have hra : runAlloc N = 3 * (N + 1) * (N * N * N + N * N + 1) + pairAlloc N := rfl
  have hra' : 3 * (N + 1) * (N * N * N + N * N + 1) =
      3 * (N + 1) * (N * N * N + N * N) + 3 * (N + 1) := Nat.mul_succ _ _
  have hfitP : Fits w (F + pairAlloc N) := hfit.of_le (by omega)
  have hfitS : Fits w (F + 3 * (N + 1)) := hfit.of_le (by omega)
  have hst : StateAt w y.mem f s (loopSt S i) F := hFr ▸ hy.st
  have hfr := hst.fr
  have hlo := layout_order f N s
  obtain ⟨z₁, hz₁, hzF, hzm, hzout⟩ := findPairCode_exec y hy.lay hst hFr hfitP
  have kpl : z₁.regs plen = y.regs plen :=
    hz₁.regs_eq (findPairCode_preserves plen (by decide))
  have kpw : z₁.regs pwr = y.regs pwr := hz₁.regs_eq (findPairCode_preserves pwr (by decide))
  have kgo : z₁.regs go = y.regs go := hz₁.regs_eq (findPairCode_preserves go (by decide))
  have hlay₁ : Lay x N s f z₁ :=
    hy.lay.exec hz₁ fun r hr => findPairCode_preserves r (List.mem_append_left _ hr)
  have hst₁ : StateAt w z₁.mem f s (loopSt S i) F := hst.mono_mem hzm
  have hm₁ : ∀ c < f, z₁.mem c = x.mem c := fun c hc => by
    rw [hzm c (by omega)]; exact hy.mem c hc
  unfold iterBody
  apply WP.exists_execWithin
  refine WP.seq ?_
  refine WP.of_execWithin hz₁ ?_
  cases hfp : findPair (loopSt S i) with
  | none =>
    have hfd : z₁.regs found = 0 := hzout.on_none hfp
    have hsucc := loopSt_succ_of_none hfp
    wram_exec [hfd, hlay₁.r_zero]
    refine ⟨by unfold iterTime; omega, ⟨by lay_step, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_,
      ?_⟩⟩
    · wram_simp [hzF]; rw [hsucc]; exact hst₁
    · wram_simp [kpl]; rw [hsucc]; exact hy.r_plen
    · wram_simp [kpw]; rw [hsucc]; exact hy.r_pwr
    · wram_simp [hzF]; omega
    · wram_simp [hzF]; omega
    · intro c hc; wram_simp; exact hm₁ c hc
    · right; wram_simp
    · intro h; wram_simp at h
    · intro _; rw [hsucc]; exact hfp
  | some p =>
    obtain ⟨k, τ, σ⟩ := p
    have hfd : z₁.regs found = 1 := (hzout.on_some k τ σ hfp).1
    have hinv := invariant_loopSt S i
    have hsucc := step_eq_loopSt_succ hfp
    have hcap : (step (loopSt S i) k τ σ).prog.length ≤ cap N s := by
      rw [hsucc]
      have := length_prog_loop_init_le S (i + 1)
      rw [hS] at this
      unfold loopSt cap
      omega
    have hfF : FoundAt w f s F (some (k, τ, σ)) z₁ := hfp ▸ hzout
    obtain ⟨z₂, hz₂, hst₂, hpl₂, hpw₂, hlo₂, hhi₂, hm₂⟩ := stepCode_exec z₁ hlay₁ hst₁ hinv hS
      hfp hfF (by rw [kpl]; exact hy.r_plen) (by rw [kpw]; exact hy.r_pwr) hzF hcap hfitS
    wram_exec [hfd, hlay₁.r_zero]
    refine WP.of_execWithin hz₂ ?_
    have hgo₂ : z₂.regs go = 1 := by
      rw [hz₂.regs_eq (stepCode_preserves go (by decide)), kgo, hgo]
    have hlay₂ : Lay x N s f z₂ :=
      hlay₁.exec hz₂ fun r hr => stepCode_preserves r (List.mem_append_left _ hr)
    refine ⟨by unfold iterTime; omega, ⟨hlay₂, ?_, ?_, ?_, ?_, ?_, by omega, ?_, Or.inl hgo₂, ?_,
      ?_⟩⟩
    · rw [← hsucc]; exact hst₂
    · rw [← hsucc]; exact hpl₂
    · rw [← hsucc]; exact hpw₂
    · omega
    · omega
    · intro c hc; rw [hm₂ c hc]; exact hm₁ c hc
    · intro _ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hy.on_go hgo j hj
      · rw [hfp]; exact Option.some_ne_none _
    · intro h; rw [hgo₂] at h; cases h

/-- **The main loop.** From the invariant after no iteration, the loop ends at a state of the run
where no pair is found, `finalState S`, within `(N³ + N² + 1) (iterTime N s + 2) + 2`
instructions. -/
theorem mainLoop_exec {w : ℕ} {x : Data 72} {N s f : ℕ} {S : List (Equiv.Perm (Fin N))}
    (hS : S.length = s) (hfit : Fits w (setupEnd f N s + runAlloc N)) (y : Data 72)
    (hy : MainInv w x N s f S 0 y) :
    ∃ z, ExecWithin w mainLoop y z ((N ^ 3 + N ^ 2 + 1) * (iterTime N s + 2) + 2) ∧
      ∃ i, MainInv w x N s f S i z ∧ loopSt S i = finalState S := by
  obtain ⟨i, z, hz, hzI, hzc⟩ :=
    ExecWithin.loop_invariant_state (cond := .eq go one) (body := iterBody) (T := iterTime N s)
      (fun i y => MainInv w x N s f S i y) (fun i => N ^ 3 + N ^ 2 + 1 - i)
      (fun i y hy hc => by
        have hgo : y.regs go = 1 := by
          rw [Cond.holds_eq, hy.lay.r_one] at hc; exact hc
        have hi : i ≤ N ^ 3 + N ^ 2 := le_of_findPair_ne_none (hy.on_go hgo)
        obtain ⟨z, hz, hzI⟩ := iterBody_exec hS hfit y hy hgo
        exact ⟨i + 1, z, hz, hzI, by omega⟩) (s := 0) hy
  rw [Nat.sub_zero] at hz
  refine ⟨z, hz, i, hzI, ?_⟩
  have hgo : z.regs go = 0 := by
    rcases hzI.r_go with h | h
    · exact absurd (by rw [Cond.holds_eq, h, hzI.lay.r_one]) hzc
    · exact h
  exact loopSt_eq_finalState (hzI.on_stop hgo)

/-! ### The query -/

/-- The instruction `mul i r` of level `sl`: `i` from the used array, `r` in `ru`; then `ru` is
the index of this instruction. -/
def chainBody : Code .standard 72 := ram[
  ra ← usedA + sl; rt ← *ra; *pwr ← one; ra ← pwr + one; *ra ← rt; ra ← pwr + two; *ra ← ru;
  pwr ← pwr + three; ru ← plen; plen ← plen + one; sl ← sl + one ]

/-- The chain of the `N` levels. -/
def chainLoop : Code .standard 72 := .loop (.lt sl nn) chainBody

/-- **The query**: sift `g` through all levels; on success, append the chain, write the length
of the program and return it. -/
def queryCode : Code .standard 72 := ram[
  cur ← pg; mlev ← nn; ⟪siftCode⟫;
  if ok = zero then [ flag ← zero ] else [
    ru ← ns; sl ← #0; ⟪chainLoop⟫; *pb ← plen; res ← pb; flag ← one ] ]

/-- The instruction bound of the query. -/
def queryTime (N : ℕ) : ℕ := siftTime N + 13 * N + 11

/-- A chain has three words per instruction. -/
theorem length_slpWords_chain : ∀ (L r : ℕ) (is : List ℕ),
    (slpWords (chain L r is)).length = 3 * is.length
  | _, _, [] => rfl
  | L, r, i :: is => by
    rw [chain, slpWords_cons, List.length_append, length_slpWords_chain (L + 1) L is,
      List.length_cons]
    simp only [slpInstrWords, List.length_cons, List.length_nil]
    omega

/-- **The invariant of the chain loop** after `t` levels, for the indices `is` of the slots used
(in the used array at `U`), the program length `L` and the next word address `pw`, from the data
`y₀`. -/
structure ChainInv (x : Data 72) (N s f : ℕ) (is : List ℕ) (U L pw : ℕ) (y₀ : Data 72) (t : ℕ)
    (y : Data 72) : Prop where
  lay : Lay x N s f y
  r_used : y.regs usedA = U
  r_plen : y.regs plen = L + t
  r_pwr : y.regs pwr = pw + 3 * t
  r_ru : y.regs ru = if t = 0 then s else L + t - 1
  words : WordsAt y.mem pw (slpWords (chain L s (is.take t))) (pw + 3 * N)
  rest : ∀ a, ¬(pw ≤ a ∧ a < pw + 3 * t) → y.mem a = y₀.mem a

/-- One level of the chain. -/
theorem chainBody_step {w : ℕ} {x : Data 72} {N s f : ℕ} {is : List ℕ} {U L pw : ℕ}
    {y₀ : Data 72} (his : is.length = N) (hU : pw + 3 * N ≤ U)
    (hused : ∀ lev < N, y₀.mem (U + lev) = is.getD lev 0) (hfit : Fits w (U + N))
    (hLU : L + N ≤ U) (y : Data 72) (hy : ChainInv x N s f is U L pw y₀ (y.regs sl) y)
    (hlt : y.regs sl < N) :
    ∃ z, ExecWithin w chainBody y z 11 ∧ ChainInv x N s f is U L pw y₀ (y.regs sl + 1) z ∧
      z.regs sl = y.regs sl + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, y.regs sl = t := ⟨_, rfl⟩
  rw [ht] at hy hlt ⊢
  have htl : t < is.length := by omega
  have hread : y.mem (U + t) = is[t] := by
    rw [hy.rest _ (by omega), hused t hlt, List.getD_eq_getElem _ _ htl]
  have hlay := hy.lay
  have hf1 : Fits w (U + t) := hfit.of_le (by omega)
  have hf2 : Fits w (pw + 3 * t + 3) := hfit.of_le (by omega)
  have hf3 : Fits w (L + t + 1) := hfit.of_le (by omega)
  have hf4 : Fits w (t + 1) := hfit.of_le (by omega)
  unfold chainBody
  wram_exec [hy.r_used, ht, hread, hy.r_pwr, hlay.r_one, hlay.r_two, hy.r_ru, hlay.r_three,
    hy.r_plen]
  refine ⟨⟨by lay_step, by wram_simp [hy.r_used], by wram_simp; omega,
    by wram_simp; omega, ?_, ?_, ?_⟩, by wram_simp⟩
  · wram_simp
    omega
  · wram_simp
    rw [chain_take_succ L s is htl, slpWords_append]
    have hwl : (slpWords (chain L s (is.take t))).length = 3 * t := by
      rw [length_slpWords_chain, List.length_take]; omega
    refine (wordsAt_frame_cells hy.words fun c hc₁ hc₂ => ?_).append ?_
    · rw [hwl] at hc₂
      simp (disch := omega) only [Function.update_of_ne]
    · rw [hwl]
      show WordsAt _ (pw + 3 * t) [1, is[t], if t = 0 then s else L + t - 1] (pw + 3 * N)
      refine SLPMulW.wordsAt_three (by omega) ?_ ?_ ?_
      all_goals simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  · intro a ha
    wram_simp
    exact hy.rest a (by omega)

/-- **The chain**: the words of `chain L s is` at `pw`, `plen = L + N`; memory outside them is
unchanged. -/
theorem chainLoop_exec {w : ℕ} {x : Data 72} {N s f : ℕ} {is : List ℕ} {U L pw : ℕ}
    (y : Data 72) (hlay : Lay x N s f y) (hsl : y.regs sl = 0) (hUr : y.regs usedA = U)
    (hplen : y.regs plen = L) (hpwr : y.regs pwr = pw) (hru : y.regs ru = s)
    (his : is.length = N) (hU : pw + 3 * N ≤ U)
    (hused : ∀ lev < N, y.mem (U + lev) = is.getD lev 0) (hfit : Fits w (U + N))
    (hLU : L + N ≤ U) :
    ∃ z, ExecWithin w chainLoop y z (N * 13 + 2) ∧ Lay x N s f z ∧ z.regs plen = L + N ∧
      WordsAt z.mem pw (slpWords (chain L s is)) (pw + 3 * N) ∧
      (∀ a, ¬(pw ≤ a ∧ a < pw + 3 * N) → z.mem a = y.mem a) := by
  obtain ⟨z, hz, hzI, -⟩ :=
    ExecWithin.loop_count (x := y) (index := sl) (limit := nn) (body := chainBody)
      (ChainInv x N s f is U L pw y) (fun y' hy' => hy'.lay.r_nn)
      (fun y' hy' hlt => chainBody_step his hU hused hfit hLU y' hy' hlt) (by omega)
      (by
        rw [hsl]
        exact ⟨hlay, hUr, by rw [hplen, Nat.add_zero], by rw [hpwr, Nat.mul_zero, Nat.add_zero],
          by rw [hru]; rfl,
          ⟨by simp [chain, slpWords_nil], fun a ha => by simp [chain, slpWords_nil] at ha⟩,
          fun a _ => rfl⟩)
  rw [hsl, Nat.sub_zero] at hz
  refine ⟨z, hz, hzI.lay, hzI.r_plen, ?_, hzI.rest⟩
  have h := hzI.words
  rwa [show is.take N = is by rw [← his, List.take_length]] at h

/-- **The query** (refines `SchreierSims.run`). With the final state `finalState S` at `y`
(`StateAt`, below the frontier `F`), `plen`, `pwr`, the element `g` at `pg` below `F`, and
`F + siftAlloc N` fitting a word, the program sets `flag` to `0` if `SchreierSims.run S g = none`,
and otherwise to `1` with the returned program at `res` (`SLPAt`), within `queryTime N`
instructions. The frontier ends in `[F, F + siftAlloc N]`; memory below `f` and the layout are
unchanged. -/
theorem queryCode_exec {w : ℕ} {x : Data 72} {N s f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {g : Equiv.Perm (Fin N)} (hS : S.length = s) (y : Data 72) (hlay : Lay x N s f y) {F : ℕ}
    (hst : StateAt w y.mem f s (finalState S) F) (hF : y.regs frontier = F)
    (hplen : y.regs plen = (finalState S).prog.length)
    (hpwr : y.regs pwr = f + 1 + (slpWords (finalState S).prog).length)
    (hg : PermAt w y.mem (x.regs pg) g F) (hfit : Fits w (F + siftAlloc N)) :
    ∃ z, ExecWithin w queryCode y z (queryTime N) ∧
      (match SchreierSims.run S g with
        | none => z.regs flag = 0
        | some P => z.regs flag = 1 ∧ SLPAt z.mem (z.regs res) P (z.regs frontier)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + siftAlloc N ∧ (∀ c < f, z.mem c = y.mem c) ∧
      Lay x N s f z := by
  have hfr := hst.fr
  have hlo := layout_order f N s
  have hpow := pow_three_add_pow_two N
  have hLc : (finalState S).prog.length ≤ s + 1 + 3 * (N * N * N + N * N) := by
    have := length_prog_finalState_le S
    rw [hS] at this
    omega
  have hwl := length_slpWords_le (finalState S).prog
  have hsa : siftAlloc N = N + 2 * (N + 1) * N := rfl
  have hcap : cap N s = s + 1 + 3 * (N * N * N + N * N) + N := rfl
  have hsP : slotPA f N s = f + 1 + 3 * cap N s := rfl
  unfold queryCode
  wram_exec [hlay.r_pg, hlay.r_nn]
  refine WP.name fun y₁ hy₁ => ?_
  have hlay₁ : Lay x N s f y₁ := by subst hy₁; lay_step
  obtain ⟨y₂, hy₂, hU₂, hlo₂, hhi₂, hm₂, hnone₂, hsome₂⟩ :=
    siftCode_exec y₁ (slot := (finalState S).slot) (π := g) (m := N) (F := F)
      (by subst hy₁; exact hst.slots) (by omega) (by subst hy₁; wram_simp; exact hg)
      (by subst hy₁; wram_simp) le_rfl (by subst hy₁; wram_simp [hF]) hlay₁.r_nn hlay₁.r_slotP
      hlay₁.r_slotI hlay₁.r_zero hlay₁.r_one hfit
  refine WP.of_execWithin hy₂ ?_
  have hlay₂ : Lay x N s f y₂ := hlay₁.exec hy₂ (by decide)
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hm₂' : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hm₂ c hc, em₁]
  have hfr₂ : y₂.regs frontier ≤ F + siftAlloc N := hhi₂
  cases hs : sift (finalState S).slot N g with
  | none =>
    have hok := hnone₂ hs
    have hrun : SchreierSims.run S g = none := by
      unfold SchreierSims.run query; rw [hs]
    simp only [hrun]
    wram_exec [hok, hlay₂.r_zero]
    refine ⟨by unfold queryTime; omega, by wram_simp, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hm₂' c (by omega), by lay_step⟩
  | some l =>
    obtain ⟨hok, hused⟩ := hsome₂ l hs
    have hlen : l.length = N := length_of_sift_eq_some hs
    have hrun : SchreierSims.run S g = some ((finalState S).prog ++
        chain (finalState S).prog.length S.length (l.map Prod.snd)) := by
      unfold SchreierSims.run query; rw [hs]
    simp only [hrun]
    rw [hS]
    wram_exec [hok, hlay₂.r_zero, hlay₂.r_ns]
    refine WP.name fun y₃ hy₃ => ?_
    have hlay₃ : Lay x N s f y₃ := by subst hy₃; lay_step
    have pl₃ : y₃.regs plen = (finalState S).prog.length := by
      subst hy₃; wram_simp
      rw [hy₂.regs_eq (show siftCode.Preserves plen by decide)]; subst hy₁; wram_simp [hplen]
    have pw₃ : y₃.regs pwr = f + 1 + (slpWords (finalState S).prog).length := by
      subst hy₃; wram_simp
      rw [hy₂.regs_eq (show siftCode.Preserves pwr by decide)]; subst hy₁; wram_simp [hpwr]
    have hfU : Fits w (F + N) := hfit.of_le (by omega)
    obtain ⟨y₄, hy₄, hlay₄, hpl₄, hw₄, hm₄⟩ := chainLoop_exec (is := l.map Prod.snd) (U := F)
      (L := (finalState S).prog.length) (pw := f + 1 + (slpWords (finalState S).prog).length) y₃
      hlay₃ (by subst hy₃; wram_simp) (by subst hy₃; wram_simp [hU₂]) pl₃ pw₃
      (by subst hy₃; wram_simp) (by rw [List.length_map, hlen])
      (by unfold slotPA at hlo; omega)
      (fun lev hlev => by
        have := hused lev (by omega)
        subst hy₃
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hlev),
          List.getElem_map]
        exact this)
      hfU (by unfold slotPA at hlo; omega)
    refine WP.of_execWithin hy₄ ?_
    have fr₄ : y₄.regs frontier = y₂.regs frontier := by
      rw [hy₄.regs_eq (show chainLoop.Preserves frontier by decide)]; subst hy₃; wram_simp
    wram_exec [hpl₄, hlay₄.r_pb, hlay₄.r_one]
    have hPl : ((finalState S).prog ++
        chain (finalState S).prog.length s (l.map Prod.snd)).length =
        (finalState S).prog.length + N := by
      rw [List.length_append, length_chain, List.length_map, hlen]
    refine ⟨by unfold queryTime; omega, ⟨by wram_simp, ?_⟩, by wram_simp [fr₄]; omega,
      by wram_simp [fr₄]; omega, fun c hc => ?_, by lay_step⟩
    · wram_simp [fr₄]
      refine ⟨by rw [Function.update_self, hPl], ?_⟩
      rw [slpWords_append]
      refine (WordsAt.append (f := slotPA f N s) ?_ ?_).mono (by omega)
      · refine wordsAt_frame_cells hst.prog fun c hc₁ hc₂ => ?_
        rw [Function.update_of_ne (by omega), hm₄ c (by omega)]
        subst hy₃
        exact hm₂' c (by omega)
      · refine (wordsAt_frame_cells hw₄ fun c hc₁ hc₂ => ?_).mono (by unfold slotPA at hlo; omega)
        rw [Function.update_of_ne (by omega)]
    · wram_simp
      rw [hm₄ c (by omega)]
      subst hy₃
      exact hm₂' c (by omega)

/-! ### The program -/

/-- **Constructive membership by the Schreier–Sims algorithm** on the word RAM: the
initialization, the main loop and the query. -/
def program : Code .standard 72 := ram[ ⟪initCode⟫; go ← one; ⟪mainLoop⟫; ⟪queryCode⟫ ]

/-- The instruction bound of the program, for degree `N` and `s` generators. -/
def totalTime (N s : ℕ) : ℕ :=
  initTime N s + 1 + ((N ^ 3 + N ^ 2 + 1) * (iterTime N s + 2) + 2) + queryTime N

/-- The cells used above the initial frontier. -/
def totalAlloc (N s : ℕ) : ℕ := setupEnd 0 N s + runAlloc N

/-- The layout is relative to the initial frontier. -/
theorem setupEnd_eq (f N s : ℕ) : setupEnd f N s = f + setupEnd 0 N s := by
  unfold setupEnd permBase tAd tBA slotIA slotPA
  omega

/-- **The program** (refines `SchreierSims.run`). With `S` at `pS` (`PermListAt`) and `g` at
`pg` (`PermAt`) below the frontier `f`, and `f + totalAlloc N |S|` fitting a word, the program sets
`flag` to `0` if `SchreierSims.run S g = none`, and otherwise to `1` with the returned program at
`res` (`SLPAt`), within `totalTime N |S|` instructions. The frontier ends in
`[f, f + totalAlloc N |S|]`; memory below `f` and the input registers are unchanged. -/
theorem program_exec {w : ℕ} (x : Data 72) {N f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {g : Equiv.Perm (Fin N)} (hf : x.regs frontier = f)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hg : PermAt w x.mem (x.regs pg) g f)
    (hfit : Fits w (f + totalAlloc N S.length)) :
    ∃ y, ExecWithin w program x y (totalTime N S.length) ∧
      (match SchreierSims.run S g with
        | none => y.regs flag = 0
        | some P => y.regs flag = 1 ∧ SLPAt y.mem (y.regs res) P (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + totalAlloc N S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Lay x N S.length f y := by
  have hse := setupEnd_eq f N S.length
  have hta : totalAlloc N S.length = setupEnd 0 N S.length + runAlloc N := rfl
  have hfit' : Fits w (setupEnd f N S.length + runAlloc N) := hfit.of_le (by omega)
  have hfitI : Fits w (setupEnd f N S.length) := hfit'.of_le (by omega)
  have hpow := pow_three_add_pow_two N
  obtain ⟨y₁, hy₁, hlay₁, hst₁, hF₁, hpl₁, hpw₁, hm₁⟩ := initCode_exec x hf hS hg hfitI
  unfold program
  apply WP.exists_execWithin
  refine WP.seq ?_
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hlay₁.r_one]
  refine WP.name fun y₂ hy₂ => ?_
  have hI₂ : MainInv w x N S.length f S 0 y₂ := by
    subst hy₂
    refine ⟨by lay_step, ?_, ?_, ?_, ?_, ?_, by omega, fun c hc => ?_, Or.inl (by wram_simp),
      fun _ j hj => absurd hj (Nat.not_lt_zero j), fun h => by wram_simp at h⟩
    · wram_simp; exact hst₁
    · wram_simp; exact hpl₁
    · wram_simp; exact hpw₁
    · wram_simp [hF₁]; omega
    · wram_simp [hF₁]; omega
    · wram_simp; exact hm₁ c hc
  obtain ⟨y₃, hy₃, i, hI₃, hfin⟩ := mainLoop_exec rfl hfit' y₂ hI₂
  refine WP.of_execWithin hy₃ ?_
  have hst₃ : StateAt w y₃.mem f S.length (finalState S) (y₃.regs frontier) := hfin ▸ hI₃.st
  have hF₃ := hI₃.fr_hi
  have hF₃' := hI₃.fr_lo
  have hb₃ := hI₃.bound
  have hFb : 3 * (N + 1) * i ≤ 3 * (N + 1) * (N * N * N + N * N + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hra : runAlloc N = 3 * (N + 1) * (N * N * N + N * N + 1) + pairAlloc N := rfl
  have hpa : pairAlloc N = N + 1 + siftAlloc N := rfl
  have hg₃ : PermAt w y₃.mem (x.regs pg) g (y₃.regs frontier) :=
    (hg.mono_mem fun a ha => hI₃.mem a ha).mono (by omega)
  have hfitQ : Fits w (y₃.regs frontier + siftAlloc N) := hfit'.of_le (by omega)
  obtain ⟨y₄, hy₄, hout, hlo₄, hhi₄, hm₄, hlay₄⟩ :=
    queryCode_exec rfl y₃ hI₃.lay hst₃ rfl (hfin ▸ hI₃.r_plen) (hfin ▸ hI₃.r_pwr) hg₃ hfitQ
  refine WP.of_execWithin hy₄ ?_
  refine ⟨by unfold totalTime; omega, hout, by omega, by omega, fun a ha => ?_, hlay₄⟩
  rw [hm₄ a ha]
  exact hI₃.mem a ha

/-! ### The bounds -/

/-- The instruction bound is monotone in the degree and the number of generators. -/
theorem totalTime_mono {N s X : ℕ} (hN : N ≤ X) (hs : s ≤ X) : totalTime N s ≤ totalTime X X := by
  unfold totalTime initTime queryTime iterTime layoutTime stepTime findPairTime levelBodyTime
    levelCodeTime slotBodyTime slotCodeTime tauBodyTime pairTime siftTime siftBodyTime
  gcongr

/-- The instruction bound at `N = s = X`, for `X ≥ 1`: at most `2000 X⁹`. -/
theorem totalTime_self_le {X : ℕ} (hX : 1 ≤ X) : totalTime X X ≤ 2000 * X ^ 9 := by
  have h0 : 1 ≤ X ^ 9 := Nat.one_le_pow _ _ hX
  have h1 : X ≤ X ^ 9 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have h2 : X ^ 2 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : X ^ 3 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have h4 : X ^ 4 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have h5 : X ^ 5 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have h6 : X ^ 6 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have h7 : X ^ 7 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have h8 : X ^ 8 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  unfold totalTime initTime queryTime iterTime layoutTime stepTime findPairTime levelBodyTime
    levelCodeTime slotBodyTime slotCodeTime tauBodyTime pairTime siftTime siftBodyTime
  ring_nf
  omega

/-- **The instruction bound**: at most `2000 (N + s + 1)⁹`. -/
theorem totalTime_le (N s : ℕ) : totalTime N s ≤ 2000 * (N + s + 1) ^ 9 :=
  (totalTime_mono (X := N + s + 1) (by omega) (by omega)).trans (totalTime_self_le (by omega))

/-- A subtraction-free bound on the cells: `N - 1` replaced by `N`. -/
def allocPoly (N s : ℕ) : ℕ :=
  1 + 3 * (s + 1 + 3 * (N * N * N + N * N) + N) + N * N + N * N + N * (N * N + N * N + 1) +
    (s + s + 1) + (N + 1) + (3 * (N + 1) * (N * N * N + N * N + 1) + (N + 1 + (N + 2 * (N + 1) * N)))

/-- The cells are within `allocPoly`. -/
theorem totalAlloc_le_poly (N s : ℕ) : totalAlloc N s ≤ allocPoly N s := by
  have h := Nat.mul_le_mul_right (N * N + N * N + 1) (Nat.sub_le N 1)
  unfold totalAlloc allocPoly setupEnd permBase tAd tBA slotIA slotPA cap tStr runAlloc pairAlloc
    siftAlloc
  omega

/-- **The cells**: at most `100 (N + s + 1)⁴`. -/
theorem totalAlloc_le (N s : ℕ) : totalAlloc N s ≤ 100 * (N + s + 1) ^ 4 := by
  refine (totalAlloc_le_poly N s).trans ?_
  have hX : 1 ≤ N + s + 1 := by omega
  have hmono : allocPoly N s ≤ allocPoly (N + s + 1) (N + s + 1) := by
    unfold allocPoly
    gcongr <;> omega
  refine hmono.trans ?_
  generalize N + s + 1 = X at hX ⊢
  have h0 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  have h1 : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have h2 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  unfold allocPoly
  ring_nf
  omega

/-- The size of a single list of permutations. -/
theorem permListsSize_single {N : ℕ} (S : List (Equiv.Perm (Fin N))) :
    permListsSize [S] = N + S.length := by
  simp [permListsSize]

/-- `2000 X⁹`, `100 X⁴` and `(3 X)³` are at most `(10 X)^10` for `X ≥ 1`. -/
theorem bounds_le_cited {X : ℕ} (hX : 1 ≤ X) :
    2000 * X ^ 9 ≤ (10 * X) ^ 10 ∧ 100 * X ^ 4 ≤ (10 * X) ^ 10 ∧ (3 * X) ^ 3 ≤ (10 * X) ^ 10 := by
  have h9 : X ^ 9 ≤ X ^ 10 := Nat.pow_le_pow_right hX (by norm_num)
  have h4 : X ^ 4 ≤ X ^ 10 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : X ^ 3 ≤ X ^ 10 := Nat.pow_le_pow_right hX (by norm_num)
  have e10 : (10 * X) ^ 10 = 10000000000 * X ^ 10 := by ring
  have e3 : (3 * X) ^ 3 = 27 * X ^ 3 := by ring
  rw [e10, e3]
  refine ⟨by omega, by omega, by omega⟩

end SchreierSimsW

open SchreierSimsW in
/-- **Constructive membership on the word RAM** ([KL90, Secs. 3–4, 9], the Schreier–Sims method,
here in the iterative form of [Knu91]): a program computing `Algorithm.schreierSimsOracle.run`
exactly, within `(10 (N + |S| + 1))^10` instructions and cells (`totalTime_le`, `totalAlloc_le`),
returning programs of length at most `(3 (N + |S| + 1))³`. This replaces the cited hypothesis
"constructive membership". -/
def schreierSimsCode : MembershipCode Algorithm.schreierSimsOracle where
  r := 72
  code := SchreierSimsW.program
  pS := SchreierSimsW.pS
  pg := SchreierSimsW.pg
  beta := SchreierSimsW.beta
  half := SchreierSimsW.half
  frontier := SchreierSimsW.frontier
  flag := SchreierSimsW.flag
  res := SchreierSimsW.res
  roles_nodup := by decide
  c := 10
  run_size := fun {N} S g P h => by
    have h1 := Algorithm.SchreierSims.length_run_le S g P h
    have h2 := (bounds_le_cited (X := N + S.length + 1) (by omega)).2.2
    unfold citedPolyBound
    rw [permListsSize_single]
    exact h1.trans h2
  exec := fun {w} x {N f} {S} {g} _ _ _ hf hS hg hfit => by
    have hX : 1 ≤ N + S.length + 1 := by omega
    obtain ⟨hT, hA, -⟩ := bounds_le_cited hX
    have hT' : totalTime N S.length ≤ citedPolyBound 10 (permListsSize [S]) := by
      unfold citedPolyBound; rw [permListsSize_single]
      exact (totalTime_le N S.length).trans hT
    have hA' : totalAlloc N S.length ≤ citedPolyBound 10 (permListsSize [S]) := by
      unfold citedPolyBound; rw [permListsSize_single]
      exact (totalAlloc_le N S.length).trans hA
    obtain ⟨y, hy, hout, hlo, hhi, hmem, hlay⟩ :=
      program_exec x hf hS hg (hfit.of_le (by omega))
    refine ⟨y, hy.mono hT', ?_, hlo, by omega, hmem, fun i hi => ?_⟩
    · cases h : Algorithm.SchreierSims.run S g with
      | none =>
        have h' : Algorithm.schreierSimsOracle.run S g = none := h
        simp only [h] at hout
        simp only [h']
        exact hout
      | some P =>
        have h' : Algorithm.schreierSimsOracle.run S g = some P := h
        simp only [h] at hout
        simp only [h']
        exact hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hlay.r_pS
    · exact hlay.r_pg
    · exact hlay.r_beta
    · exact hlay.r_half

/-- **One fixed program**: the code of `schreierSimsCode` is the closed term
`SchreierSimsW.program` on `72` registers, independent of the instance. -/
theorem schreierSimsCode_code :
    schreierSimsCode.r = 72 ∧ HEq schreierSimsCode.code SchreierSimsW.program :=
  ⟨rfl, HEq.rfl⟩

/-- The constant of the time bound of `schreierSimsCode`. -/
theorem schreierSimsCode_c : schreierSimsCode.c = 10 := rfl

end ShortestVectorLIP.WordRAM
