import ShortestVectorLIP.WordRAM.Groups.Orbit
import ShortestVectorLIP.Algorithm.SchreierSims

/-!
# Schreier–Sims on the word RAM, part 1: Level-F facts, registers and representation

This file starts the word-RAM (Level W) implementation of the constructive-membership oracle
`Algorithm.schreierSimsOracle` (`Algorithm/SchreierSims.lean`, the iterative Schreier–Sims
algorithm of [Knu91]), which replaces the cited hypothesis "constructive membership"
([KL90, Secs. 3–4, 9]) by a verified program. The full program and the contract
`MembershipCode schreierSimsOracle` are assembled in `Groups/SchreierSimsW6.lean`. It proves no
numbered lemma of the paper.

## Level F

* `siftStep`, `siftPart`: sifting one level at a time, from level `m - 1` down, with the slots used
  accumulated in front; `sift_eq_siftPart`: `sift slot m π` is the list part of `m` such levels.
* `findSome?_range_succ`, `findSome?_take_succ`: the searches of `findPair` and `findAt` over
  prefixes, one element at a time.
* `loopSt S i = loop i (init S)`, the state after `i` iterations: it is `finalState S` as soon as
  no pair is found (`loopSt_eq_finalState`), and at most `N³ + N²` iterations find a pair
  (`le_of_findPair_ne_none`). A step with a filled slot works below the top level
  (`step_some_level`), where `T(k - 1)` has room (`length_addGen_le`).
* `chain_take_succ`: the instructions of a query, one level at a time.

## Registers and layout

The program runs on `R = 72` registers: the bank `0–11` of `PermMul`, `PermInv` and `PermOne`
(`bank = natBank`), the roles `pS 12, pg 13, beta 14, half 15, frontier 16, flag 17, res 18`,
the layout registers, the state registers `plen, pwr` and the scratch registers of the phases.
From the initial frontier `f`, with `N` the degree and `s = |S|`:

* the program buffer at `f`: a length cell, then the words of the shared program, with room for
  `cap N s = s + 1 + 3 (N³ + N²) + N` instructions (`slotPA f N s = f + 1 + 3 cap`);
* the slot tables at `slotPA` and `slotIA = slotPA + N²`: the cell `k N + j` holds a pointer to
  `σ_{kj}` (`0` for an empty slot) and its index in the program;
* the lists `T(k)` at `tAd f N s k = tBA + k (2 N² + 1)`: a length cell, then a pointer and an
  index per element; `T(k)` has room for `N²` elements below the top level and for `s` at the top;
* the permutations from `permBase f N s` on: the identity, then those allocated by the steps.

## Representation

* `PermIn w m f R p π F`: a permutation below `F` that is an input permutation (below `f`) or lies
  at or above `R`; writes to the tables in `[f, R)` keep it (`PermIn.frame`).
* `SlotsAt`, `StateAt`: the slot tables, and a whole state of the Level-F algorithm (`State N`):
  the program words in the buffer, the slots and the lists `T(k)` for the levels `k < N`, with
  their cells inside the tables. Frames `StateAt.mono_mem`, `StateAt.mono`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace SchreierSimsW

open Algorithm Algorithm.SchreierSims

/-! ### Level F: sifting level by level -/

section LevelF

variable {N : ℕ}

/-- One level of sifting at level `lev`: with `j = ρ lev`, fail at an empty slot `σ_{lev j}`,
and otherwise continue with `σ_{lev j}⁻¹ * ρ`, the slot put in front of those used. -/
def siftStep (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (lev : ℕ) :
    Option (Equiv.Perm (Fin N) × List (Equiv.Perm (Fin N) × ℕ)) →
      Option (Equiv.Perm (Fin N) × List (Equiv.Perm (Fin N) × ℕ))
  | none => none
  | some (ρ, l) =>
    match slot lev (app ρ lev) with
    | none => none
    | some e => some (e.1⁻¹ * ρ, e :: l)

/-- The first `i` levels `m - 1, …, m - i` of sifting `π` through `m` levels: the residue and the
slots used (from level `m - i` up), or `none` after a failure. -/
def siftPart (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (m : ℕ)
    (π : Equiv.Perm (Fin N)) : ℕ → Option (Equiv.Perm (Fin N) × List (Equiv.Perm (Fin N) × ℕ))
  | 0 => some (π, [])
  | i + 1 => siftStep slot (m - 1 - i) (siftPart slot m π i)

/-- A failure stays a failure. -/
@[simp] theorem siftStep_none (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (lev : ℕ) :
    siftStep slot lev none = none := rfl

/-- A level with an empty slot fails. -/
theorem siftStep_some_of_none {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)} {lev : ℕ}
    {ρ : Equiv.Perm (Fin N)} {l : List (Equiv.Perm (Fin N) × ℕ)}
    (h : slot lev (app ρ lev) = none) : siftStep slot lev (some (ρ, l)) = none := by
  simp only [siftStep, h]

/-- A level with a filled slot continues. -/
theorem siftStep_some_of_some {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)} {lev : ℕ}
    {ρ : Equiv.Perm (Fin N)} {l : List (Equiv.Perm (Fin N) × ℕ)} {e : Equiv.Perm (Fin N) × ℕ}
    (h : slot lev (app ρ lev) = some e) :
    siftStep slot lev (some (ρ, l)) = some (e.1⁻¹ * ρ, e :: l) := by
  simp only [siftStep, h]

/-- After `i` levels, `i` slots are used. -/
theorem length_of_siftPart_eq_some {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)} {m : ℕ}
    {π : Equiv.Perm (Fin N)} :
    ∀ {i : ℕ} {ρ : Equiv.Perm (Fin N)} {l : List (Equiv.Perm (Fin N) × ℕ)},
      siftPart slot m π i = some (ρ, l) → l.length = i
  | 0, _, _, h => by
    simp only [siftPart, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  | i + 1, ρ, l, h => by
    simp only [siftPart] at h
    cases hp : siftPart slot m π i with
    | none => rw [hp, siftStep_none] at h; cases h
    | some p =>
      obtain ⟨ρ', l'⟩ := p
      rw [hp] at h
      have ih := length_of_siftPart_eq_some hp
      cases hs : slot (m - 1 - i) (app ρ' (m - 1 - i)) with
      | none => rw [siftStep_some_of_none hs] at h; cases h
      | some e =>
        rw [siftStep_some_of_some hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2, List.length_cons, ih]

/-- Sifting through `m` levels after `i ≤ m` of them: the remaining `m - i` levels from the
residue, their slots put in front of those used. -/
theorem sift_eq_bind_siftPart (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (m : ℕ)
    (π : Equiv.Perm (Fin N)) :
    ∀ i, i ≤ m → sift slot m π =
      (siftPart slot m π i).bind fun p => (sift slot (m - i) p.1).map fun l => l ++ p.2
  | 0, _ => by
    simp only [siftPart, Option.bind_some, Nat.sub_zero, List.append_nil, Option.map_id']
  | i + 1, hi => by
    rw [sift_eq_bind_siftPart slot m π i (by omega)]
    simp only [siftPart]
    cases hp : siftPart slot m π i with
    | none => rfl
    | some p =>
      obtain ⟨ρ, l⟩ := p
      simp only [Option.bind_some]
      have hm : m - i = (m - 1 - i) + 1 := by omega
      rw [hm]
      cases hs : slot (m - 1 - i) (app ρ (m - 1 - i)) with
      | none =>
        rw [sift_succ_of_none hs, siftStep_some_of_none hs]
        rfl
      | some e =>
        rw [sift_succ_of_some hs, siftStep_some_of_some hs, Option.bind_some, Option.map_map,
          show m - (i + 1) = m - 1 - i by omega]
        congr 1
        funext x
        simp

/-- **Sifting level by level**: `sift slot m π` is the list part of the `m` levels of
`siftPart`. -/
theorem sift_eq_siftPart (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (m : ℕ)
    (π : Equiv.Perm (Fin N)) : sift slot m π = (siftPart slot m π m).map Prod.snd := by
  rw [sift_eq_bind_siftPart slot m π m le_rfl, Nat.sub_self]
  cases siftPart slot m π m with
  | none => rfl
  | some p => simp

/-- The search over `0, …, n`: the search over `0, …, n - 1`, or else `f n`. -/
theorem findSome?_range_succ {β : Type*} (f : ℕ → Option β) (n : ℕ) :
    (List.range (n + 1)).findSome? f = ((List.range n).findSome? f).or (f n) := by
  rw [List.range_succ, List.findSome?_append, List.findSome?_singleton]

/-- The search over the first `t + 1` elements: the search over the first `t`, or else the
element `t`. -/
theorem findSome?_take_succ {α β : Type*} (f : α → Option β) (l : List α) {t : ℕ}
    (ht : t < l.length) :
    (l.take (t + 1)).findSome? f = ((l.take t).findSome? f).or (f l[t]) := by
  rw [List.take_succ_eq_append_getElem ht, List.findSome?_append, List.findSome?_singleton]

/-- The search over all the elements. -/
theorem findSome?_take_length {α β : Type*} (f : α → Option β) (l : List α) :
    (l.take l.length).findSome? f = l.findSome? f := by
  rw [List.take_length]

/-- The search over no element. -/
@[simp] theorem findSome?_take_zero {α β : Type*} (f : α → Option β) (l : List α) :
    (l.take 0).findSome? f = none := by
  rw [List.take_zero, List.findSome?_nil]

/-! ### Level F: the iterations of the loop -/

/-- The state after `i` iterations of the loop from the initial state. -/
def loopSt (S : List (Equiv.Perm (Fin N))) (i : ℕ) : SchreierSims.State N := loop i (init S)

/-- One more iteration. -/
theorem loopSt_succ (S : List (Equiv.Perm (Fin N))) (i : ℕ) :
    loopSt S (i + 1) = next (loopSt S i) :=
  loop_succ_eq_next i (init S)

/-- The states of the run satisfy the invariant. -/
theorem invariant_loopSt (S : List (Equiv.Perm (Fin N))) (i : ℕ) : Invariant S (loopSt S i) :=
  invariant_loop_init S i

/-- **The loop stops at the final state**: a state of the run where no pair is found is
`finalState S`. -/
theorem loopSt_eq_finalState {S : List (Equiv.Perm (Fin N))} {i : ℕ}
    (h : findPair (loopSt S i) = none) : loopSt S i = finalState S := by
  have hfix : ∀ {st : SchreierSims.State N}, findPair st = none → ∀ n, next^[n] st = st :=
    fun hst n => Function.iterate_fixed (next_of_none hst) n
  unfold loopSt at h ⊢
  unfold finalState
  rw [loop_eq_iterate] at h ⊢
  rw [loop_eq_iterate]
  by_cases hi : i ≤ fuel N
  · rw [show fuel N = (fuel N - i) + i by omega, Function.iterate_add_apply, hfix h]
  · have hF := findPair_finalState S
    unfold finalState at hF
    rw [loop_eq_iterate] at hF
    rw [show i = (i - fuel N) + fuel N by omega, Function.iterate_add_apply, hfix hF]

/-- A run of `i` iterations each finding a pair takes `i` steps. -/
theorem steps_eq_of_findPair_ne_none :
    ∀ (i : ℕ) (st : SchreierSims.State N), (∀ j < i, findPair (next^[j] st) ≠ none) → steps i st = i
  | 0, _, _ => rfl
  | i + 1, st, h => by
    have h0 := h 0 (by omega)
    rw [Function.iterate_zero_apply] at h0
    obtain ⟨⟨k, τ, σ⟩, hp⟩ := Option.ne_none_iff_exists'.1 h0
    rw [steps_succ_of_some hp, ← next_of_some hp]
    rw [steps_eq_of_findPair_ne_none i (next st) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this]

/-- **At most `N³ + N²` iterations find a pair.** -/
theorem le_of_findPair_ne_none {S : List (Equiv.Perm (Fin N))} {i : ℕ}
    (h : ∀ j < i, findPair (loopSt S j) ≠ none) : i ≤ N ^ 3 + N ^ 2 := by
  have hs := steps_eq_of_findPair_ne_none i (init S) fun j hj => by
    have := h j hj
    unfold loopSt at this
    rwa [loop_eq_iterate] at this
  have := steps_le i (invariant_init S)
  omega

/-- The state after a found pair is the state after one more iteration. -/
theorem step_eq_loopSt_succ {S : List (Equiv.Perm (Fin N))} {i k : ℕ}
    {τ σ : Equiv.Perm (Fin N) × ℕ} (h : findPair (loopSt S i) = some (k, τ, σ)) :
    step (loopSt S i) k τ σ = loopSt S (i + 1) := by
  rw [loopSt_succ, next_of_some h]

/-- Without a pair, the next iteration does not change the state. -/
theorem loopSt_succ_of_none {S : List (Equiv.Perm (Fin N))} {i : ℕ}
    (h : findPair (loopSt S i) = none) : loopSt S (i + 1) = loopSt S i := by
  rw [loopSt_succ, next_of_none h]

/-- **A step with a filled slot works below the top level**: the residue goes to `T(k - 1)`
with `k - 1 < N - 1` (`k = 0` is impossible, and `T(N - 1) = S` never grows). -/
theorem step_some_level {S : List (Equiv.Perm (Fin N))} {st : SchreierSims.State N} (hinv : Invariant S st)
    {k : ℕ} {τ σ ρ : Equiv.Perm (Fin N) × ℕ} (h : findPair st = some (k, τ, σ))
    (hs : st.slot k (app (τ.1 * σ.1) k) = some ρ) : k - 1 + 1 < N := by
  have hk := (findPair_eq_some h).1
  have hinv' := (invariant_step hinv h).1
  have htop := hinv'.gens_top
  rw [step_of_some hs] at htop
  have hne : k - 1 ≠ N - 1 := by
    intro he
    have h1 : (addGen st.gens (k - 1) (ρ.1⁻¹ * (τ.1 * σ.1), st.prog.length + 2) (N - 1)).length =
        (topGens S).length := by
      simp only at htop
      rw [htop]
    rw [← he, addGen_self, List.length_append, List.length_singleton, he, hinv.gens_top] at h1
    omega
  omega

/-- After a step with a filled slot, `T(k - 1)` still has at most `N²` elements. -/
theorem length_addGen_le {S : List (Equiv.Perm (Fin N))} {st : SchreierSims.State N} (hinv : Invariant S st)
    {k : ℕ} {τ σ ρ : Equiv.Perm (Fin N) × ℕ} (h : findPair st = some (k, τ, σ))
    (hs : st.slot k (app (τ.1 * σ.1) k) = some ρ) : (st.gens (k - 1)).length + 1 ≤ N * N := by
  have hinv' := (invariant_step hinv h).1
  have hl := length_gens_le hinv' (step_some_level hinv h hs)
  rw [step_of_some hs] at hl
  simp only at hl
  rw [addGen_self, List.length_append, List.length_singleton] at hl
  exact hl

/-! ### Level F: the instructions of a query -/

/-- The chain of multiplications, one level at a time: instruction `t` multiplies by the value
`r` (for `t = 0`) or by the previous instruction, at index `L + t - 1`. -/
theorem chain_take_succ : ∀ (L r : ℕ) (is : List ℕ) {t : ℕ} (ht : t < is.length),
    chain L r (is.take (t + 1)) =
      chain L r (is.take t) ++ [SLPInstr.mul is[t] (if t = 0 then r else L + t - 1)]
  | _, _, [], _, ht => absurd ht (Nat.not_lt_zero _)
  | L, r, i :: is, 0, _ => by simp [chain]
  | L, r, i :: is, t + 1, ht => by
    rw [List.take_succ_cons, List.take_succ_cons, chain, chain,
      chain_take_succ (L + 1) L is (t := t) (by simpa using ht)]
    have e : (if t = 0 then L else L + 1 + t - 1) = (if t + 1 = 0 then r else L + (t + 1) - 1) := by
      rw [ite_eq_right (Nat.succ_ne_zero t)]
      split_ifs <;> omega
    rw [e, List.getElem_cons_succ, List.cons_append]

end LevelF

/-! ### Registers -/

/-- Bank register: first operand of `PermMul` and `PermInv`. -/
abbrev bPa : Fin 72 := 0
/-- Bank register: second operand of `PermMul`. -/
abbrev bPb : Fin 72 := 1
/-- Bank register: frontier of the routines. -/
abbrev bFr : Fin 72 := 2
/-- Bank register: result of the routines. -/
abbrev bRes : Fin 72 := 3
/-- Bank register: degree for `PermOne`. -/
abbrev bN : Fin 72 := 4
/-- Input: the address of the generators `S` (`PermListAt`; preserved). -/
abbrev pS : Fin 72 := 12
/-- Input: the address of the element `g` (`PermAt`; preserved). -/
abbrev pg : Fin 72 := 13
/-- Holds `radix w` (preserved, unused). -/
abbrev beta : Fin 72 := 14
/-- Holds `w / 2` (preserved, unused). -/
abbrev half : Fin 72 := 15
/-- The frontier. -/
abbrev frontier : Fin 72 := 16
/-- Output: `1` for a member, `0` otherwise. -/
abbrev flag : Fin 72 := 17
/-- Output: the address of the returned program. -/
abbrev res : Fin 72 := 18
/-- The degree `N`. -/
abbrev nn : Fin 72 := 19
/-- The number `s` of generators. -/
abbrev ns : Fin 72 := 20
/-- The address of the program buffer (the initial frontier). -/
abbrev pb : Fin 72 := 21
/-- The address of the slot pointer table. -/
abbrev slotP : Fin 72 := 22
/-- The address of the slot index table. -/
abbrev slotI : Fin 72 := 23
/-- The address of the lists `T(k)`. -/
abbrev tB : Fin 72 := 24
/-- The stride `2 N² + 1` of the lists `T(k)`. -/
abbrev tSt : Fin 72 := 25
/-- The address of the identity, the start of the permutations allocated by the run. -/
abbrev idp : Fin 72 := 26
/-- Constant zero. -/
abbrev zero : Fin 72 := 27
/-- Constant one. -/
abbrev one : Fin 72 := 28
/-- Constant two. -/
abbrev two : Fin 72 := 29
/-- Constant three. -/
abbrev three : Fin 72 := 30
/-- The length of the shared program. -/
abbrev plen : Fin 72 := 31
/-- The address of the next word of the shared program. -/
abbrev pwr : Fin 72 := 32
/-- The search: the level `k`. -/
abbrev fk : Fin 72 := 33
/-- The search: the slot `j`. -/
abbrev fj : Fin 72 := 34
/-- The search: the position in `T(k)`. -/
abbrev ft : Fin 72 := 35
/-- The search: `1` once a pair is found. -/
abbrev found : Fin 72 := 36
/-- The search: the address of `T(k)`. -/
abbrev tAk : Fin 72 := 37
/-- The search: the length of `T(k)`. -/
abbrev tlen : Fin 72 := 38
/-- The search: the address of the slot `σ`. -/
abbrev sp : Fin 72 := 39
/-- The search: the index of the slot `σ`. -/
abbrev sx : Fin 72 := 40
/-- The search: the address of `τ`. -/
abbrev tp : Fin 72 := 41
/-- The search: the index of `τ`. -/
abbrev tx : Fin 72 := 42
/-- The search: the frontier saved around a test. -/
abbrev F0 : Fin 72 := 43
/-- The found pair: its level. -/
abbrev rk : Fin 72 := 44
/-- The found pair: the address of `τ`. -/
abbrev rtp : Fin 72 := 45
/-- The found pair: the index of `τ`. -/
abbrev rtx : Fin 72 := 46
/-- The found pair: the address of `σ`. -/
abbrev rsp : Fin 72 := 47
/-- The found pair: the index of `σ`. -/
abbrev rsx : Fin 72 := 48
/-- Sifting: the address of the residue. -/
abbrev cur : Fin 72 := 49
/-- Sifting: the number of levels. -/
abbrev mlev : Fin 72 := 50
/-- Sifting: `1` while no empty slot is met. -/
abbrev ok : Fin 72 := 51
/-- Loop index of the sifting, the chain and the setup. -/
abbrev sl : Fin 72 := 52
/-- Sifting: the current level. -/
abbrev rlev : Fin 72 := 53
/-- Sifting: the address of the array of the indices of the slots used. -/
abbrev usedA : Fin 72 := 54
/-- Address scratch. -/
abbrev ra : Fin 72 := 55
/-- Value scratch. -/
abbrev rt : Fin 72 := 56
/-- Value scratch: a point. -/
abbrev rj : Fin 72 := 57
/-- Address scratch: a slot pointer. -/
abbrev rq : Fin 72 := 58
/-- The main loop: `1` while pairs are found. -/
abbrev go : Fin 72 := 59
/-- A step: the address of `π = τ * σ`. -/
abbrev pp : Fin 72 := 60
/-- Value scratch: an index. -/
abbrev ru : Fin 72 := 61
/-- Value scratch. -/
abbrev rv : Fin 72 := 62
/-- Value scratch: a level. -/
abbrev rk1 : Fin 72 := 63
/-- Loop limit of the setup. -/
abbrev lim : Fin 72 := 64

/-- The bank of the permutation routines: the registers `0, …, 11`. -/
abbrev bank : Fin 12 → Fin 72 := natBank (by norm_num)

/-- The bank is injective. -/
theorem bank_injective : bank.Injective := natBank_injective _

/-- The registers at or above `12` lie outside the bank. -/
theorem bank_ne {r : Fin 72} (hr : 12 ≤ r.val) (i : Fin 12) : bank i ≠ r := natBank_ne _ hr i

/-! ### Layout -/

/-- The instruction capacity of the program buffer: the initial `s + 1` instructions, three per
step for at most `N³ + N²` steps, and `N` for the query. -/
def cap (N s : ℕ) : ℕ := s + 1 + 3 * (N * N * N + N * N) + N

/-- The address of the slot pointer table, after the program buffer. -/
def slotPA (f N s : ℕ) : ℕ := f + 1 + 3 * cap N s

/-- The address of the slot index table. -/
def slotIA (f N s : ℕ) : ℕ := slotPA f N s + N * N

/-- The address of the lists `T(k)`. -/
def tBA (f N s : ℕ) : ℕ := slotIA f N s + N * N

/-- The stride of the lists `T(k)`: a length cell and two cells for each of `N²` elements. -/
def tStr (N : ℕ) : ℕ := N * N + N * N + 1

/-- The address of the list `T(k)`. -/
def tAd (f N s k : ℕ) : ℕ := tBA f N s + k * tStr N

/-- The address of the identity, the start of the permutations allocated by the run, after the
top list `T(N - 1)` (room for `s` elements). -/
def permBase (f N s : ℕ) : ℕ := tAd f N s (N - 1) + (s + s + 1)

/-- The cell of the slot `(k, j)` in a table of `N²` cells. -/
theorem cell_lt {N k j : ℕ} (hk : k < N) (hj : j < N) : k * N + j < N * N := by
  have : (k + 1) * N ≤ N * N := Nat.mul_le_mul_right N hk
  rw [Nat.succ_mul] at this
  omega

/-- Distinct slots have distinct cells. -/
theorem cell_inj {N k j k' j' : ℕ} (hj : j < N) (hj' : j' < N) (h : k * N + j = k' * N + j') :
    k = k' ∧ j = j' := by
  have hN : 0 < N := by omega
  have h1 : (k * N + j) % N = (k' * N + j') % N := by rw [h]
  have h2 : (k * N + j) / N = (k' * N + j') / N := by rw [h]
  rw [Nat.mul_comm k, Nat.mul_comm k', Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt hj'] at h1
  rw [Nat.mul_comm k, Nat.mul_comm k', Nat.mul_add_div hN, Nat.mul_add_div hN,
    Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] at h2
  omega

/-- The next list. -/
theorem tAd_succ (f N s k : ℕ) : tAd f N s (k + 1) = tAd f N s k + tStr N := by
  unfold tAd
  rw [Nat.succ_mul]
  omega

/-- The lists come in order. -/
theorem tAd_mono (f N s : ℕ) {k k' : ℕ} (h : k ≤ k') : tAd f N s k ≤ tAd f N s k' := by
  unfold tAd
  have := Nat.mul_le_mul_right (tStr N) h
  omega

/-- The program buffer comes first. -/
theorem f_lt_slotPA (f N s : ℕ) : f + 1 + 3 * cap N s = slotPA f N s := rfl

/-- The cells of the slot pointer table. -/
theorem slotPA_cell_lt {f N s k j : ℕ} (hk : k < N) (hj : j < N) :
    slotPA f N s + (k * N + j) < slotIA f N s := by
  have := cell_lt hk hj
  unfold slotIA
  omega

/-- The cells of the slot index table. -/
theorem slotIA_cell_lt {f N s k j : ℕ} (hk : k < N) (hj : j < N) :
    slotIA f N s + (k * N + j) < tBA f N s := by
  have := cell_lt hk hj
  unfold tBA
  omega

/-- The lists `T(k)` lie below the permutations. -/
theorem tAd_lt_permBase {f N s k : ℕ} (hk : k < N) : tAd f N s k < permBase f N s := by
  have := tAd_mono f N s (show k ≤ N - 1 by omega)
  unfold permBase
  omega

/-- The cells of the element `i` of `T(k)`, for `i` within the room of the list. -/
theorem tAd_cell_lt {f N s k i : ℕ} (hk : k < N)
    (hi : (k + 1 < N → i < N * N) ∧ (k + 1 = N → i < s)) :
    tAd f N s k + 2 + 2 * i < permBase f N s := by
  by_cases hk' : k + 1 < N
  · have h1 := hi.1 hk'
    have h2 := tAd_mono f N s (show k + 1 ≤ N - 1 by omega)
    rw [tAd_succ] at h2
    unfold permBase
    unfold tStr at h2
    omega
  · have h1 := hi.2 (by omega)
    have hk1 : k = N - 1 := by omega
    rw [hk1]
    unfold permBase
    omega

/-- The tables come in order. -/
theorem layout_order (f N s : ℕ) :
    f + 1 ≤ slotPA f N s ∧ slotPA f N s + N * N = slotIA f N s ∧
      slotIA f N s + N * N = tBA f N s ∧ tBA f N s ≤ tAd f N s (N - 1) ∧
      tAd f N s (N - 1) + (s + s + 1) = permBase f N s := by
  refine ⟨by unfold slotPA; omega, rfl, rfl, by unfold tAd; omega, rfl⟩

/-! ### Representation -/

section Repr

variable {w : ℕ} {m m' : ℕ → ℕ} {f s R p F : ℕ} {N : ℕ} {π : Equiv.Perm (Fin N)}

/-- A permutation of the run at `p`: valid below `F`, and either an input permutation (below
`f`) or allocated at or above `R`. -/
def PermIn (w : ℕ) (m : ℕ → ℕ) (f R p : ℕ) {N : ℕ} (π : Equiv.Perm (Fin N)) (F : ℕ) : Prop :=
  PermAt w m p π F ∧ (p + 1 + N ≤ f ∨ R ≤ p)

/-- **Frame.** A permutation of the run stays valid when memory below `F` is unchanged outside
the tables `[f, R)`. -/
theorem PermIn.frame (h : PermIn w m f R p π F)
    (hm : ∀ a < F, (a < f ∨ R ≤ a) → m' a = m a) : PermIn w m' f R p π F := by
  refine ⟨h.1.frame fun a ha₁ ha₂ => hm a (by have := h.1.1; omega) ?_, h.2⟩
  rcases h.2 with h2 | h2
  · left; omega
  · right; omega

/-- **Frame.** A permutation of the run stays valid when memory below `F` is unchanged. -/
theorem PermIn.mono_mem (h : PermIn w m f R p π F) (hm : ∀ a < F, m' a = m a) :
    PermIn w m' f R p π F :=
  ⟨h.1.mono_mem hm, h.2⟩

/-- Raising the bound keeps a permutation of the run valid. -/
theorem PermIn.mono (h : PermIn w m f R p π F) {F' : ℕ} (hF : F ≤ F') :
    PermIn w m f R p π F' :=
  ⟨h.1.mono hF, h.2⟩

/-- **The slot tables** for the slots `slot`: for `k, j < N`, the cell `k N + j` of the pointer
table is `0` for an empty slot, and otherwise a nonzero pointer to the permutation of the slot,
with its index at the same cell of the index table. -/
structure SlotsAt (w : ℕ) (m : ℕ → ℕ) (f s : ℕ) {N : ℕ}
    (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (F : ℕ) : Prop where
  /-- An empty slot. -/
  none_cell : ∀ k < N, ∀ j < N, slot k j = none → m (slotPA f N s + (k * N + j)) = 0
  /-- A filled slot. -/
  some_cell : ∀ k < N, ∀ j < N, ∀ e, slot k j = some e →
    0 < m (slotPA f N s + (k * N + j)) ∧
      PermIn w m f (permBase f N s) (m (slotPA f N s + (k * N + j))) e.1 F ∧
      m (slotIA f N s + (k * N + j)) = e.2

/-- **A state of the algorithm** (`SchreierSims.State N`) in memory, for the initial frontier
`f` and `s` generators, with the permutations below `F`: the words of the shared program in the
buffer, the slot tables, and for each level `k < N` the list `T(k)` (its length, then a pointer
and an index per element), within its room. -/
structure StateAt (w : ℕ) (m : ℕ → ℕ) (f s : ℕ) {N : ℕ} (st : SchreierSims.State N) (F : ℕ) :
    Prop where
  /-- The words of the shared program, inside the buffer. -/
  prog : WordsAt m (f + 1) (slpWords st.prog) (slotPA f N s)
  /-- The slots. -/
  slots : SlotsAt w m f s st.slot F
  /-- The lengths of the lists `T(k)`. -/
  gens_len : ∀ k < N, m (tAd f N s k) = (st.gens k).length
  /-- The elements of the lists `T(k)`. -/
  gens_ent : ∀ k < N, ∀ i (hi : i < (st.gens k).length),
    PermIn w m f (permBase f N s) (m (tAd f N s k + 1 + 2 * i)) (st.gens k)[i].1 F ∧
      m (tAd f N s k + 2 + 2 * i) = (st.gens k)[i].2
  /-- The room of the lists below the top level. -/
  room_low : ∀ k, k + 1 < N → (st.gens k).length ≤ N * N
  /-- The room of the top list. -/
  room_top : ∀ k, k + 1 = N → (st.gens k).length ≤ s
  /-- The identity is allocated. -/
  fr : permBase f N s + (N + 1) ≤ F

variable {st : SchreierSims.State N}

/-- The cells of the elements of `T(k)` lie below the permutations. -/
theorem StateAt.gens_cell_lt (h : StateAt w m f s st F) {k i : ℕ} (hk : k < N)
    (hi : i < (st.gens k).length) : tAd f N s k + 2 + 2 * i < permBase f N s :=
  tAd_cell_lt hk ⟨fun h' => lt_of_lt_of_le hi (h.room_low k h'),
    fun h' => lt_of_lt_of_le hi (h.room_top k h')⟩

/-- **Frame.** The slot tables stay valid when memory below `F` is unchanged. -/
theorem SlotsAt.mono_mem {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)}
    (h : SlotsAt w m f s slot F) (hF : permBase f N s ≤ F) (hm : ∀ a < F, m' a = m a) :
    SlotsAt w m' f s slot F := by
  have hl := layout_order f N s
  refine ⟨fun k hk j hj he => ?_, fun k hk j hj e he => ?_⟩
  · have := slotPA_cell_lt (f := f) (s := s) hk hj
    have := tAd_lt_permBase (f := f) (s := s) (show N - 1 < N by omega)
    rw [hm _ (by omega)]
    exact h.none_cell k hk j hj he
  · have h1 := slotPA_cell_lt (f := f) (s := s) hk hj
    have h2 := slotIA_cell_lt (f := f) (s := s) hk hj
    have := tAd_lt_permBase (f := f) (s := s) (show N - 1 < N by omega)
    obtain ⟨e1, e2, e3⟩ := h.some_cell k hk j hj e he
    rw [hm _ (by omega)]
    exact ⟨e1, e2.mono_mem hm, by rw [hm _ (by omega)]; exact e3⟩

/-- Raising the bound keeps the slot tables valid. -/
theorem SlotsAt.mono {slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)}
    (h : SlotsAt w m f s slot F) {F' : ℕ} (hF : F ≤ F') : SlotsAt w m f s slot F' :=
  ⟨h.none_cell, fun k hk j hj e he => by
    obtain ⟨e1, e2, e3⟩ := h.some_cell k hk j hj e he
    exact ⟨e1, e2.mono hF, e3⟩⟩

/-- **Frame.** A state stays valid when memory below `F` is unchanged. -/
theorem StateAt.mono_mem (h : StateAt w m f s st F) (hm : ∀ a < F, m' a = m a) :
    StateAt w m' f s st F := by
  have hl := layout_order f N s
  have hfr := h.fr
  refine ⟨h.prog.frame fun c _ hc => hm c (by omega), h.slots.mono_mem (by omega) hm,
    fun k hk => ?_, fun k hk i hi => ?_, h.room_low, h.room_top, h.fr⟩
  · have := tAd_lt_permBase (f := f) (s := s) hk
    rw [hm _ (by omega)]
    exact h.gens_len k hk
  · have := h.gens_cell_lt hk hi
    obtain ⟨e1, e2⟩ := h.gens_ent k hk i hi
    rw [hm _ (by omega), hm _ (by omega)]
    exact ⟨e1.mono_mem hm, e2⟩

/-- Raising the bound keeps a state valid. -/
theorem StateAt.mono (h : StateAt w m f s st F) {F' : ℕ} (hF : F ≤ F') : StateAt w m f s st F' :=
  ⟨h.prog, h.slots.mono hF, h.gens_len,
    fun k hk i hi => ⟨(h.gens_ent k hk i hi).1.mono hF, (h.gens_ent k hk i hi).2⟩,
    h.room_low, h.room_top, by have := h.fr; omega⟩

end Repr

/-! ### The layout registers -/

/-- **The layout registers**, fixed after the setup, for the input `x`, the degree `N`, `s`
generators and the initial frontier `f`; the input registers keep their values. -/
structure Lay (x : Data 72) (N s f : ℕ) (y : Data 72) : Prop where
  r_pS : y.regs pS = x.regs pS
  r_pg : y.regs pg = x.regs pg
  r_beta : y.regs beta = x.regs beta
  r_half : y.regs half = x.regs half
  r_nn : y.regs nn = N
  r_ns : y.regs ns = s
  r_pb : y.regs pb = f
  r_slotP : y.regs slotP = slotPA f N s
  r_slotI : y.regs slotI = slotIA f N s
  r_tB : y.regs tB = tBA f N s
  r_tSt : y.regs tSt = tStr N
  r_idp : y.regs idp = permBase f N s
  r_zero : y.regs zero = 0
  r_one : y.regs one = 1
  r_two : y.regs two = 2
  r_three : y.regs three = 3

/-- The layout registers. -/
def layRegs : List (Fin 72) :=
  [pS, pg, beta, half, nn, ns, pb, slotP, slotI, tB, tSt, idp, zero, one, two, three]

/-- The layout registers of `z` agree with those of `y`. -/
theorem Lay.of_regs {x y z : Data 72} {N s f : ℕ} (h : Lay x N s f y)
    (hr : ∀ r ∈ layRegs, z.regs r = y.regs r) : Lay x N s f z := by
  simp only [layRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hr
  exact ⟨h1.trans h.r_pS, h2.trans h.r_pg, h3.trans h.r_beta, h4.trans h.r_half,
    h5.trans h.r_nn, h6.trans h.r_ns, h7.trans h.r_pb, h8.trans h.r_slotP, h9.trans h.r_slotI,
    h10.trans h.r_tB, h11.trans h.r_tSt, h12.trans h.r_idp, h13.trans h.r_zero,
    h14.trans h.r_one, h15.trans h.r_two, h16.trans h.r_three⟩

/-- The layout registers survive setting another register. -/
theorem Lay.set {x y : Data 72} {N s f : ℕ} (h : Lay x N s f y) {i : Fin 72} (hi : i ∉ layRegs)
    (v : ℕ) : Lay x N s f (y.set i v) :=
  h.of_regs fun r hr => Data.set_regs_of_ne (fun e => hi (by rw [← e]; exact hr)) v

/-- The layout registers survive a write to memory. -/
theorem Lay.write {x y : Data 72} {N s f : ℕ} (h : Lay x N s f y) (a v : ℕ) :
    Lay x N s f (y.write a v) :=
  h.of_regs fun _ _ => rfl

/-- The layout registers survive a routine run in the bank. -/
theorem Lay.bank {x y z : Data 72} {N s f : ℕ} (h : Lay x N s f y)
    (hout : ∀ i, (∀ j, bank j ≠ i) → z.regs i = y.regs i) : Lay x N s f z :=
  h.of_regs fun r hr => hout r (bank_ne (by
    simp only [layRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide))

/-- `lay_step` proves `Lay x N s f y'` for data `y'` reached from data with the layout in context
by setting registers outside the layout and writing memory. -/
syntax "lay_step" : tactic

macro_rules
  | `(tactic| lay_step) => `(tactic| first
    | assumption
    | (refine Lay.set ?_ (by decide) _; lay_step)
    | (refine Lay.write ?_ _ _; lay_step))

/-- **The layout registers survive a program that does not write them.** -/
theorem Lay.exec {w T : ℕ} {c : Code .standard 72} {x y z : Data 72} {N s f : ℕ}
    (h : Lay x N s f y) (he : ExecWithin w c y z T) (hc : ∀ r ∈ layRegs, c.Preserves r) :
    Lay x N s f z :=
  h.of_regs fun r hr => he.regs_eq (hc r hr)

end SchreierSimsW

end ShortestVectorLIP.WordRAM
