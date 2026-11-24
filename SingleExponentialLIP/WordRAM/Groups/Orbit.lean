import SingleExponentialLIP.WordRAM.Groups.Perm
import SingleExponentialLIP.WordRAM.OracleContracts
import SingleExponentialLIP.Algorithm.PermGroups

/-!
# Orbits, Schreier generators and pruning on the word RAM

Section 4 of the paper performs permutation-group computations on the `3^d` residue vectors of
`M/3M` ([KL90, Secs. 3–4, 9]): orbits with transversals, Schreier generators of point stabilizers,
and the pruning of generator lists through constructive membership. This file is the word-RAM
(Level W) counterpart of the Level-F functions of `Algorithm/PermGroups.lean` used there:
`SLP.gen`, `SLP.mul`, `SLP.inv`, `orbitTransversal`, `schreier`, `pruneBy` and `prune`. Every
routine computes the Level-F value exactly (same lists, same order, same programs). It proves no
numbered lemma of the paper.

All routines follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial
frontier `f` is written, new data lie in `[f, frontier)`, and every cell read is written first.
Each has a main theorem `exec` and a form `exec_rename` on injectively renamed registers.

## Representation

* Programs are `SLPAt` blocks (`Groups/Perm.lean`). The references of an instruction
  (`slpInstrRefs`) must fit a word after shifting, so the combinators assume `SLPRefsLe P |P|`
  (every reference at most the length), which `SLP.gen`, `SLP.mul`, `SLP.inv` preserve
  (`slpRefsLe_gen`, `slpRefsLe_mul`, `slpRefsLe_inv`) and the orbit programs satisfy
  (`slpRefsLe_orbitTransversal`).
* `OrbitListAt w m q S L f`: an orbit list `L : List (Fin N × SLP)`: the length at `q`, then for
  each entry three cells: the point, a pointer to its program (`SLPAt`) and a pointer to the value
  of the program over `S` (`PermAt`).
* `PermProgListAt w m q L f`: a list `L : List (Perm (Fin N) × SLP)`: the length at `q`, then for
  each entry a pointer to the permutation (`PermAt`) and a pointer to the program (`SLPAt`).

## Programs

* `SLPShiftW` (20 registers): copy the `n` instructions of a program, adding a shift to every
  reference; `time n = 20 n + 3`.
* `SLPGenW`, `SLPMulW`, `SLPInvW` (the same 20-register file, `pa 0, pb 1, frontier 2, res 3,
  gi 4`): write `SLP.gen i`, `SLP.mul p q`, `SLP.inv p` at `f`. `SLPGenW.time = 9`,
  `alloc = 3`; `SLPMulW.time lp lq = 20 (lp + lq) + 35`, `alloc lp lq = 3 (lp + lq) + 4`;
  `SLPInvW.time lp = 20 lp + 20`, `alloc lp = 3 lp + 3`.
* `OrbitTransversalW` (47 registers: bank `0–19`, `pg 20, nn 21, bp 22, frontier 23, res 24`): the
  orbit list `orbitTransversal S β` at `f` (`OrbitListAt`, with the transversal permutations) and
  the visited array at `f + 1 + 3N` (the cell of the point of entry `k` holds `k + 1`). The search
  runs the rounds of the Level-F `orbitIter` with its fuel, but each round processes only the
  entries not yet closed (`orbitRound_eq_drop`), so each entry is processed once, at cost
  `O(|S| N)`:
  `time N s = N s (49 N + 111) + 38 N + 42`, `alloc N = 7 N² + 16 N + 3` (`alloc_eq`).
* `SchreierW` (76 registers: bank `0–46` for `OrbitTransversalW`, `pg 47, nn 48, bp 49,
  frontier 50, res 51`): the orbit, then the list `schreier S β` (`PermProgListAt` at the address in
  `res`): for each entry and generator, the program `mul (mul (inv t) (gen i)) prog` and its value
  `σ_t⁻¹ * S[i] * σ` from the transversal permutations (`PermInv`, `PermMul`), the image found in
  `O(1)` through the visited array; `time N s = N s (234 N + 401) + 52 N + 67` (`time_eq`),
  `alloc N s = 7 N² + 16 N + 4 + N s (27 N + 34)` (`alloc_eq`).
* `MembershipCode O`: the word-RAM contract for constructive membership ([KL90]), a cited
  hypothesis, in the conventions of `WordRAM/OracleContracts.lean` (`CitedRun`, bound
  `citedPolyBound c (permListsSize [S]) = (c (N + |S| + 1))^c`, `run_size`).
* `PruneW` (`C.r + 16` registers: the oracle's registers `0, …, C.r - 1` through `Fin.castAdd`,
  then `pl, beta, half, frontier, res, …`): the kept permutations `prune O ps` (`PermListAt` at `f`)
  and the kept indices `pruneIdx O ps`, one oracle call per entry on the kept entries so far;
  `time C N m = m ((C.c (N + m + 1))^C.c + 20) + 16`, `alloc C N m = 2 + 2 m +
  (C.c (N + m + 1))^C.c`. For any list `L` and map `f`, `pruneBy O f L` keeps the entries of `L` at
  the indices `pruneIdx O (L.map f)` (`pruneBy_eq_map_pruneIdx`).

## Main results

* `SLPGenW.exec`, `SLPMulW.exec`, `SLPInvW.exec`: the written programs are `SLP.gen i`,
  `SLP.mul p q`, `SLP.inv p`.
* `OrbitTransversalW.exec`: the written orbit list is `orbitTransversal S β`.
* `SchreierW.exec`: the written list is `schreier S β`.
* `PruneW.exec`: the kept permutations are `prune O ps`, the kept indices `pruneIdx O ps`.
* Level F: `orbitRound_eq_drop`, `closed_orbitRound`, `slpRefsLe_orbitTransversal`,
  `pruneBy_map`, `pruneBy_congr`, `pruneBy_eq_map_pruneIdx`, `prune_eq_map_pruneIdx`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Words and references of straight-line programs -/

section SLPWordFacts

open Algorithm

/-- The references of an instruction: the indices of the earlier values it reads. -/
def slpInstrRefs : SLPInstr → List ℕ
  | .gen _ => []
  | .mul j k => [j, k]
  | .inv j => [j]

/-- All references of the program `P` are at most `n`. Programs built by `SLP.gen`, `SLP.mul`
and `SLP.inv` from such programs refer at most to their own length (`slpRefsLe_mul`, …), so the
shifted references fit a word whenever the program does. -/
def SLPRefsLe (P : SLP) (n : ℕ) : Prop := ∀ ins ∈ P, ∀ j ∈ slpInstrRefs ins, j ≤ n

/-- A bound on the references can be raised. -/
theorem SLPRefsLe.mono {P : SLP} {n n' : ℕ} (h : SLPRefsLe P n) (hn : n ≤ n') :
    SLPRefsLe P n' := fun ins hi j hj => (h ins hi j hj).trans hn

/-- The empty program has no references. -/
theorem slpRefsLe_nil (n : ℕ) : SLPRefsLe [] n := fun _ h => absurd h List.not_mem_nil

/-- References of a concatenation. -/
theorem SLPRefsLe.append {P Q : SLP} {n : ℕ} (hP : SLPRefsLe P n) (hQ : SLPRefsLe Q n) :
    SLPRefsLe (P ++ Q) n := by
  intro ins hi j hj
  rcases List.mem_append.1 hi with hi | hi
  · exact hP ins hi j hj
  · exact hQ ins hi j hj

/-- Shifting by `o` raises the bound on the references by `o`. -/
theorem slpRefsLe_shift {Q : SLP} {n : ℕ} (h : SLPRefsLe Q n) (o : ℕ) :
    SLPRefsLe (SLP.shift o Q) (o + n) := by
  intro ins hi j hj
  obtain ⟨ins', hi', rfl⟩ := List.mem_map.1 hi
  have h' := h ins' hi'
  cases ins' with
  | gen i => simp [SLP.shiftInstr, slpInstrRefs] at hj
  | mul j₁ j₂ =>
    simp only [SLP.shiftInstr, slpInstrRefs, List.mem_cons, List.not_mem_nil, or_false] at hj
    have h1 := h' j₁ (by simp [slpInstrRefs])
    have h2 := h' j₂ (by simp [slpInstrRefs])
    omega
  | inv j₁ =>
    simp only [SLP.shiftInstr, slpInstrRefs, List.mem_cons, List.not_mem_nil, or_false] at hj
    have h1 := h' j₁ (by simp [slpInstrRefs])
    omega

/-- `gen i` has no references. -/
theorem slpRefsLe_gen (i : ℕ) : SLPRefsLe (SLP.gen i) 0 := by
  intro ins hi j hj
  simp only [SLP.gen, List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi
  simp [slpInstrRefs] at hj

/-- `outIdx` is at most `m` when the program ends by `m + 1`. -/
theorem slpOutIdx_le (p : SLP) (o m : ℕ) (h : o + p.length ≤ m + 1) : SLP.outIdx p o m ≤ m := by
  unfold SLP.outIdx
  split_ifs <;> omega

/-- `SLP.mul` keeps references within the length. -/
theorem slpRefsLe_mul {p q : SLP} (hp : SLPRefsLe p p.length) (hq : SLPRefsLe q q.length) :
    SLPRefsLe (SLP.mul p q) (SLP.mul p q).length := by
  rw [SLP.length_mul]
  unfold SLP.mul
  refine ((hp.mono (by omega)).append ((slpRefsLe_shift hq _).mono (by omega))).append ?_
  intro ins hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi
  simp only [slpInstrRefs, List.mem_cons, List.not_mem_nil, or_false] at hj
  have h1 := slpOutIdx_le p 0 (p.length + q.length) (by omega)
  have h2 := slpOutIdx_le q p.length (p.length + q.length) (by omega)
  omega

/-- `SLP.inv` keeps references within the length. -/
theorem slpRefsLe_inv {p : SLP} (hp : SLPRefsLe p p.length) :
    SLPRefsLe (SLP.inv p) (SLP.inv p).length := by
  rw [SLP.length_inv]
  unfold SLP.inv
  refine (hp.mono (by omega)).append ?_
  intro ins hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi
  simp only [slpInstrRefs, List.mem_cons, List.not_mem_nil, or_false] at hj
  have := slpOutIdx_le p 0 p.length (by omega)
  omega

/-- The words of a program with one more instruction. -/
theorem slpWords_cons (ins : SLPInstr) (P : SLP) :
    slpWords (ins :: P) = slpInstrWords ins ++ slpWords P := by
  simp only [slpWords, List.flatMap_cons]

/-- Shifting keeps the number of words of an instruction. -/
theorem length_slpInstrWords_shiftInstr (o : ℕ) (ins : SLPInstr) :
    (slpInstrWords (SLP.shiftInstr o ins)).length = (slpInstrWords ins).length := by
  cases ins <;> rfl

/-- Shifting keeps the number of words. -/
theorem length_slpWords_shift (o : ℕ) (P : SLP) :
    (slpWords (SLP.shift o P)).length = (slpWords P).length := by
  induction P with
  | nil => rfl
  | cons ins P ih =>
    rw [show SLP.shift o (ins :: P) = SLP.shiftInstr o ins :: SLP.shift o P from rfl,
      slpWords_cons, slpWords_cons, List.length_append, List.length_append, ih,
      length_slpInstrWords_shiftInstr]

/-- An instruction has at most three words. -/
theorem length_slpInstrWords_le (ins : SLPInstr) : (slpInstrWords ins).length ≤ 3 := by
  cases ins <;> simp [slpInstrWords]

/-- An instruction has at least two words. -/
theorem two_le_length_slpInstrWords (ins : SLPInstr) : 2 ≤ (slpInstrWords ins).length := by
  cases ins <;> simp [slpInstrWords]

/-- A program has at most three words per instruction. -/
theorem length_slpWords_le (P : SLP) : (slpWords P).length ≤ 3 * P.length := by
  induction P with
  | nil => simp [slpWords_nil]
  | cons ins P ih =>
    rw [slpWords_cons, List.length_append, List.length_cons]
    have := length_slpInstrWords_le ins
    omega

/-- A program has at least two words per instruction. -/
theorem length_le_slpWords (P : SLP) : 2 * P.length ≤ (slpWords P).length := by
  induction P with
  | nil => simp [slpWords_nil]
  | cons ins P ih =>
    rw [slpWords_cons, List.length_append, List.length_cons]
    have := two_le_length_slpInstrWords ins
    omega

/-- Shifting by `0` changes nothing. -/
theorem slp_shift_zero (P : SLP) : SLP.shift 0 P = P := by
  unfold SLP.shift
  conv_rhs => rw [← List.map_id P]
  congr 1
  funext ins
  cases ins <;> simp [SLP.shiftInstr]

/-- The words of the shifted prefix of `k + 1` instructions. -/
theorem slpWords_shift_take_succ (o : ℕ) {P : SLP} {k : ℕ} (hk : k < P.length) :
    slpWords (SLP.shift o (P.take (k + 1))) =
      slpWords (SLP.shift o (P.take k)) ++ slpInstrWords (SLP.shiftInstr o P[k]) := by
  simp only [SLP.shift, List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons,
    List.map_nil, slpWords, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- The words of `SLP.mul p q`. -/
theorem slpWords_mul (p q : SLP) :
    slpWords (SLP.mul p q) = slpWords p ++ slpWords (SLP.shift p.length q) ++
      [1, SLP.outIdx p 0 (p.length + q.length),
        SLP.outIdx q p.length (p.length + q.length)] := by
  unfold SLP.mul
  rw [slpWords_append, slpWords_append]
  rfl

/-- The words of `SLP.inv p`. -/
theorem slpWords_inv (p : SLP) :
    slpWords (SLP.inv p) = slpWords p ++ [2, SLP.outIdx p 0 p.length] := by
  unfold SLP.inv
  rw [slpWords_append]
  rfl

/-- The words of `SLP.gen i`. -/
theorem slpWords_gen (i : ℕ) : slpWords (SLP.gen i) = [0, i] := rfl

end SLPWordFacts

/-- Extending a written prefix of a word array: after writing the words `V` right after the
words `W` at `D`, the words `W ++ V` are written, and the rest of memory is unchanged. -/
theorem words_prefix_extend {m₀ m m' : ℕ → ℕ} {D : ℕ} {W V : List ℕ}
    (hm : ∀ j < W.length, m (D + j) = W.getD j 0)
    (hrest : ∀ c, ¬(D ≤ c ∧ c < D + W.length) → m c = m₀ c)
    (hV : ∀ l < V.length, m' (D + W.length + l) = V.getD l 0)
    (hout : ∀ c, ¬(D + W.length ≤ c ∧ c < D + W.length + V.length) → m' c = m c) :
    (∀ j < (W ++ V).length, m' (D + j) = (W ++ V).getD j 0) ∧
      ∀ c, ¬(D ≤ c ∧ c < D + (W ++ V).length) → m' c = m₀ c := by
  rw [List.length_append]
  refine ⟨fun j hj => ?_, fun c hc => ?_⟩
  · by_cases hjW : j < W.length
    · rw [hout _ (by omega), hm j hjW, List.getD_append _ _ _ _ hjW]
    · have hl : j - W.length < V.length := by omega
      have := hV (j - W.length) hl
      rw [show D + W.length + (j - W.length) = D + j by omega] at this
      rw [this, List.getD_append_right _ _ _ _ (by omega)]
  · rw [hout c (by omega), hrest c (by omega)]

/-- A word array depends only on the cells in `[p, f)`. -/
theorem WordsAt.frame {m m' : ℕ → ℕ} {p f : ℕ} {l : List ℕ} (h : WordsAt m p l f)
    (hm : ∀ c, p ≤ c → c < f → m' c = m c) : WordsAt m' p l f :=
  ⟨h.1, fun c hc => by rw [hm (p + c) (by omega) (by have := h.1; omega), h.2 c hc]⟩

/-- A program at `p` depends only on the cells in `[p, f)`. -/
theorem SLPAt.frame {m m' : ℕ → ℕ} {p f : ℕ} {P : Algorithm.SLP} (h : SLPAt m p P f)
    (hm : ∀ c, p ≤ c → c < f → m' c = m c) : SLPAt m' p P f :=
  ⟨by rw [hm p le_rfl (by have := h.2.1; omega), h.1],
    h.2.frame fun c hc₁ hc₂ => hm c (by omega) hc₂⟩

/-- The block of a program at `p` lies below `f`. -/
theorem SLPAt.lt {m : ℕ → ℕ} {p f : ℕ} {P : Algorithm.SLP} (h : SLPAt m p P f) :
    p + 1 + (slpWords P).length ≤ f := h.2.1


/-! ### Appending the shifted words of a program -/

namespace SLPShiftW

open Algorithm

/-- The address of the first program `p` (preserved). -/
abbrev pa : Fin 20 := 0
/-- The address of the second program `q` (preserved). -/
abbrev pb : Fin 20 := 1
/-- The frontier. -/
abbrev frontier : Fin 20 := 2
/-- The result: the address of the new program. -/
abbrev res : Fin 20 := 3
/-- The generator index of `SLPGenW`. -/
abbrev gi : Fin 20 := 4
/-- The address of the next source word. -/
abbrev src : Fin 20 := 5
/-- The address of the next destination word. -/
abbrev dst : Fin 20 := 6
/-- Loop index: the number of instructions copied. -/
abbrev kk : Fin 20 := 7
/-- The number of instructions to copy. -/
abbrev len : Fin 20 := 8
/-- The shift added to every reference. -/
abbrev off : Fin 20 := 9
/-- The tag of the current instruction. -/
abbrev tag : Fin 20 := 10
/-- Value scratch. -/
abbrev t : Fin 20 := 11
/-- Address scratch. -/
abbrev a : Fin 20 := 12
/-- Constant zero. -/
abbrev zero : Fin 20 := 13
/-- Constant one. -/
abbrev one : Fin 20 := 14
/-- Constant two. -/
abbrev two : Fin 20 := 15
/-- Constant three. -/
abbrev three : Fin 20 := 16
/-- The length of `p`. -/
abbrev lp : Fin 20 := 17
/-- The length of `q`. -/
abbrev lq : Fin 20 := 18
/-- The sum of the lengths. -/
abbrev tot : Fin 20 := 19

/-- Copy one instruction from `src` to `dst`, adding `off` to its references. -/
def body : Code .standard 20 := ram[
  tag ← *src;
  if tag = zero then [
    *dst ← tag; t ← src + one; t ← *t; a ← dst + one; *a ← t; src ← src + two;
    dst ← dst + two ]
  else [
    if tag = one then [
      *dst ← tag; t ← src + one; t ← *t; t ← t + off; a ← dst + one; *a ← t;
      t ← src + two; t ← *t; t ← t + off; a ← dst + two; *a ← t; src ← src + three;
      dst ← dst + three ]
    else [
      *dst ← tag; t ← src + one; t ← *t; t ← t + off; a ← dst + one; *a ← t;
      src ← src + two; dst ← dst + two ] ];
  kk ← kk + one ]

/-- All instructions. -/
def loop : Code .standard 20 := .loop (.lt kk len) body

/-- Copy the `len` instructions at `src` to `dst`, adding `off` to every reference. -/
def program : Code .standard 20 := ram[ kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `n` instructions. -/
def time (n : ℕ) : ℕ := 20 * n + 3

/-- The loop invariant after `k` instructions: the source and destination pointers have advanced
past their words, the shifted words are written at `D`, and the rest of memory is `m₀`. -/
def Inv (m₀ : ℕ → ℕ) (P : SLP) (o S0 D : ℕ) (k : ℕ) (y : Data 20) : Prop :=
  y.regs src = S0 + (slpWords (P.take k)).length ∧
    y.regs dst = D + (slpWords (P.take k)).length ∧
    y.regs len = P.length ∧ y.regs off = o ∧
    y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧
    (∀ j < (slpWords (SLP.shift o (P.take k))).length,
      y.mem (D + j) = (slpWords (SLP.shift o (P.take k))).getD j 0) ∧
    ∀ c, ¬(D ≤ c ∧ c < D + (slpWords (SLP.shift o (P.take k))).length) → y.mem c = m₀ c

/-- The invariant after `k + 1` instructions, from the invariant after `k` instructions and the
effect of copying instruction `k`: its shifted words written right after the words so far, the
pointers advanced, the other cells and the constants unchanged. -/
theorem inv_succ {m₀ : ℕ → ℕ} {P : SLP} {o S0 D k n : ℕ} {ins : SLPInstr} {y z : Data 20}
    (hlt : k < P.length) (hins : P[k] = ins) (hn : (slpWords (P.take k)).length = n)
    (hy : Inv m₀ P o S0 D k y)
    (zsrc : z.regs src = S0 + n + (slpInstrWords ins).length)
    (zdst : z.regs dst = D + n + (slpInstrWords ins).length)
    (zlen : z.regs len = y.regs len) (zoff : z.regs off = y.regs off)
    (z0 : z.regs zero = y.regs zero) (z1 : z.regs one = y.regs one)
    (z2 : z.regs two = y.regs two) (z3 : z.regs three = y.regs three)
    (zV : ∀ l < (slpInstrWords ins).length,
      z.mem (D + n + l) = (slpInstrWords (SLP.shiftInstr o ins)).getD l 0)
    (zout : ∀ c, ¬(D + n ≤ c ∧ c < D + n + (slpInstrWords ins).length) → z.mem c = y.mem c) :
    Inv m₀ P o S0 D (k + 1) z := by
  obtain ⟨-, -, hyl, hyo, hy0, hy1, hy2, hy3, hpre, hrest⟩ := hy
  have hns : (slpWords (SLP.shift o (P.take k))).length = n := by
    rw [length_slpWords_shift, hn]
  have htake : slpWords (P.take (k + 1)) = slpWords (P.take k) ++ slpInstrWords ins := by
    rw [slpWords_take_succ hlt, hins]
  have htake' := slpWords_shift_take_succ o hlt
  rw [hins] at htake'
  have hlenV := length_slpInstrWords_shiftInstr o ins
  obtain ⟨h1, h2⟩ := words_prefix_extend (m₀ := m₀) (m := y.mem) (m' := z.mem) (D := D)
    (W := slpWords (SLP.shift o (P.take k))) (V := slpInstrWords (SLP.shiftInstr o ins))
    hpre hrest (by rw [hns]; intro l hl; rw [hlenV] at hl; exact zV l hl)
    (by rw [hns, hlenV]; exact zout)
  rw [← htake'] at h1 h2
  refine ⟨?_, ?_, by rw [zlen, hyl], by rw [zoff, hyo], by rw [z0, hy0], by rw [z1, hy1],
    by rw [z2, hy2], by rw [z3, hy3], h1, h2⟩
  · rw [zsrc, htake, List.length_append, hn]; omega
  · rw [zdst, htake, List.length_append, hn]; omega

/-- **One instruction.** From the invariant after `k < |P|` instructions, `body` reaches the
invariant after `k + 1` instructions within `18` instructions. -/
theorem body_step {w : ℕ} {m₀ : ℕ → ℕ} {P : SLP} {o S0 D nr : ℕ}
    (hwords : ∀ j < (slpWords P).length, m₀ (S0 + j) = (slpWords P).getD j 0)
    (hsep : S0 + (slpWords P).length ≤ D) (hrefs : SLPRefsLe P nr) (hfo : Fits w (o + nr))
    (hfit : Fits w (D + (slpWords P).length))
    (y : Data 20) (hy : Inv m₀ P o S0 D (y.regs kk) y) (hlt : y.regs kk < P.length) :
    ∃ z, ExecWithin w body y z 18 ∧ Inv m₀ P o S0 D (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hy₀ := hy
  obtain ⟨hys, hyd, hyl, hyo, hy0, hy1, hy2, hy3, hpre, hrest⟩ := hy
  have hwl := slpWords_take_add_le P hlt
  have hsplit : slpWords P =
      slpWords (P.take k) ++ slpInstrWords P[k] ++ slpWords (P.drop (k + 1)) := by
    rw [← slpWords_take_succ hlt, ← slpWords_append, List.take_append_drop]
  have hns : (slpWords (SLP.shift o (P.take k))).length = (slpWords (P.take k)).length :=
    length_slpWords_shift o _
  have hw : ∀ l < (slpInstrWords P[k]).length,
      y.mem (S0 + (slpWords (P.take k)).length + l) = (slpInstrWords P[k]).getD l 0 := by
    intro l hl
    rw [hrest _ (by omega), show S0 + (slpWords (P.take k)).length + l =
      S0 + ((slpWords (P.take k)).length + l) by omega, hwords _ (by omega), hsplit,
      List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hl]
  have hmem : P[k] ∈ P := List.getElem_mem hlt
  have hkP : k + 1 ≤ P.length := hlt
  have hPw := length_le_slpWords P
  have hk1 : Fits w (k + 1) := hfit.of_le (by omega)
  generalize hn : (slpWords (P.take k)).length = n at hys hyd hns hwl hw hpre hrest
  generalize hins : P[k] = ins at hw hmem hwl
  have hrins := hrefs ins hmem
  cases ins with
  | gen i =>
    have htag : y.mem (S0 + n) = 0 := by
      simpa [slpInstrWords] using hw 0 (by simp [slpInstrWords])
    have harg : y.mem (S0 + n + 1) = i := by
      simpa [slpInstrWords] using hw 1 (by simp [slpInstrWords])
    have hwl' : n + 2 ≤ (slpWords P).length := by simpa [slpInstrWords] using hwl
    have f1 : Fits w (S0 + n + 1) := hfit.of_le (by omega)
    have f2 : Fits w (S0 + n + 2) := hfit.of_le (by omega)
    have f3 : Fits w (D + n + 1) := hfit.of_le (by omega)
    have f4 : Fits w (D + n + 2) := hfit.of_le (by omega)
    unfold body
    wram_exec [hys, hyd, hy0, hy1, hy2, htag, harg]
    refine ⟨?_, by wram_simp [hk]⟩
    refine inv_succ hlt hins hn hy₀ (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (fun l hl => ?_) (fun c hc => ?_)
    · simp only [slpInstrWords, List.length_cons, List.length_nil] at hl
      interval_cases l <;> wram_simp <;> simp [slpInstrWords, SLP.shiftInstr]
    · simp only [slpInstrWords, List.length_cons, List.length_nil] at hc
      wram_simp
  | mul j l =>
    have htag : y.mem (S0 + n) = 1 := by
      simpa [slpInstrWords] using hw 0 (by simp [slpInstrWords])
    have harg₁ : y.mem (S0 + n + 1) = j := by
      simpa [slpInstrWords] using hw 1 (by simp [slpInstrWords])
    have harg₂ : y.mem (S0 + n + 2) = l := by
      simpa [slpInstrWords] using hw 2 (by simp [slpInstrWords])
    have hj : j ≤ nr := hrins j (by simp [slpInstrRefs])
    have hl : l ≤ nr := hrins l (by simp [slpInstrRefs])
    have hwl' : n + 3 ≤ (slpWords P).length := by simpa [slpInstrWords] using hwl
    have f1 : Fits w (S0 + n + 1) := hfit.of_le (by omega)
    have f2 : Fits w (S0 + n + 2) := hfit.of_le (by omega)
    have f2' : Fits w (S0 + n + 3) := hfit.of_le (by omega)
    have f3 : Fits w (D + n + 1) := hfit.of_le (by omega)
    have f4 : Fits w (D + n + 2) := hfit.of_le (by omega)
    have f4' : Fits w (D + n + 3) := hfit.of_le (by omega)
    have f5 : Fits w (j + o) := hfo.of_le (by omega)
    have f6 : Fits w (l + o) := hfo.of_le (by omega)
    unfold body
    wram_exec [hys, hyd, hy0, hy1, hy2, hy3, hyo, htag, harg₁, harg₂]
    refine ⟨?_, by wram_simp [hk]⟩
    refine inv_succ hlt hins hn hy₀ (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (fun l' hl' => ?_) (fun c hc => ?_)
    · simp only [slpInstrWords, List.length_cons, List.length_nil] at hl'
      interval_cases l' <;> wram_simp <;> simp [slpInstrWords, SLP.shiftInstr] <;> omega
    · simp only [slpInstrWords, List.length_cons, List.length_nil] at hc
      wram_simp
  | inv j =>
    have htag : y.mem (S0 + n) = 2 := by
      simpa [slpInstrWords] using hw 0 (by simp [slpInstrWords])
    have harg : y.mem (S0 + n + 1) = j := by
      simpa [slpInstrWords] using hw 1 (by simp [slpInstrWords])
    have hj : j ≤ nr := hrins j (by simp [slpInstrRefs])
    have hwl' : n + 2 ≤ (slpWords P).length := by simpa [slpInstrWords] using hwl
    have f1 : Fits w (S0 + n + 1) := hfit.of_le (by omega)
    have f2 : Fits w (S0 + n + 2) := hfit.of_le (by omega)
    have f3 : Fits w (D + n + 1) := hfit.of_le (by omega)
    have f4 : Fits w (D + n + 2) := hfit.of_le (by omega)
    have f5 : Fits w (j + o) := hfo.of_le (by omega)
    unfold body
    wram_exec [hys, hyd, hy0, hy1, hy2, hyo, htag, harg]
    refine ⟨?_, by wram_simp [hk]⟩
    refine inv_succ hlt hins hn hy₀ (by wram_simp; rfl) (by wram_simp; rfl) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (fun l hl => ?_) (fun c hc => ?_)
    · simp only [slpInstrWords, List.length_cons, List.length_nil] at hl
      interval_cases l <;> wram_simp <;> simp [slpInstrWords, SLP.shiftInstr]
      omega
    · simp only [slpInstrWords, List.length_cons, List.length_nil] at hc
      wram_simp

/-- The loop writes only the scratch registers, the pointers and the index. -/
theorem loop_preserves (r : Fin 20) (h₁ : r ≠ tag) (h₂ : r ≠ t) (h₃ : r ≠ a) (h₄ : r ≠ src)
    (h₅ : r ≠ dst) (h₆ : r ≠ kk) : loop.Preserves r := by
  have := h₁.symm
  have := h₂.symm
  have := h₃.symm
  have := h₄.symm
  have := h₅.symm
  have := h₆.symm
  simp only [loop, body, Code.Preserves, Op.dest_bin]
  simp_all [Op.dest]

/-- **Shifted copy.** With the `n = |P|` instructions of a program `P` as words at `S0` (below
`D`), `n` in `len`, `o` in `off` and the constants `0, …, 3` in their registers, the program writes
the words of `SLP.shift o P` (every reference moved up by `o`) at `D` and advances `src` and `dst`
past the words, within `20 n + 3` instructions. The references of `P` are at most `nr` with
`o + nr` fitting a word. Memory outside the written words and all registers except the scratch
registers, the pointers and the index are unchanged. -/
theorem exec {w : ℕ} (y : Data 20) {P : SLP} {o S0 D nr : ℕ}
    (hsrc : y.regs src = S0) (hdst : y.regs dst = D) (hlen : y.regs len = P.length)
    (hoff : y.regs off = o) (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hthree : y.regs three = 3)
    (hwords : ∀ j < (slpWords P).length, y.mem (S0 + j) = (slpWords P).getD j 0)
    (hsep : S0 + (slpWords P).length ≤ D) (hrefs : SLPRefsLe P nr) (hfo : Fits w (o + nr))
    (hfit : Fits w (D + (slpWords P).length)) :
    ∃ z, ExecWithin w program y z (time P.length) ∧
      z.regs src = S0 + (slpWords P).length ∧ z.regs dst = D + (slpWords P).length ∧
      (∀ j < (slpWords P).length, z.mem (D + j) = (slpWords (SLP.shift o P)).getD j 0) ∧
      (∀ c, ¬(D ≤ c ∧ c < D + (slpWords P).length) → z.mem c = y.mem c) ∧
      ∀ r : Fin 20, r ≠ tag → r ≠ t → r ≠ a → r ≠ src → r ≠ dst → r ≠ kk →
        z.regs r = y.regs r := by
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁kk : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hP : Inv y.mem P o S0 D (y₁.regs kk) y₁ := by
    rw [hy₁kk]
    subst hy₁
    refine ⟨by wram_simp [hsrc]; rfl, by wram_simp [hdst]; rfl, by wram_simp [hlen],
      by wram_simp [hoff],
      by wram_simp [hzero], by wram_simp [hone], by wram_simp [htwo], by wram_simp [hthree],
      fun j hj => absurd hj (by simp [slpWords_nil, SLP.shift]), fun c _ => rfl⟩
  obtain ⟨z, hz, ⟨hzs, hzd, -, -, -, -, -, -, hzpre, hzrest⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := len) (body := body)
      (Inv y.mem P o S0 D) (fun y hy => hy.2.2.1)
      (body_step hwords hsep hrefs hfo hfit) (by omega) hP
  have hzr : ∀ r : Fin 20, r ≠ tag → r ≠ t → r ≠ a → r ≠ src → r ≠ dst → r ≠ kk →
      z.regs r = y₁.regs r := fun r h₁ h₂ h₃ h₄ h₅ h₆ =>
    hz.regs_eq (loop_preserves r h₁ h₂ h₃ h₄ h₅ h₆)
  rw [hy₁kk] at hz
  rw [List.take_length] at hzs hzd hzpre hzrest
  rw [length_slpWords_shift] at hzpre hzrest
  subst hy₁
  refine WP.of_execWithin hz ⟨by omega, hzs, hzd, hzpre, hzrest, fun r h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  rw [hzr r h₁ h₂ h₃ h₄ h₅ h₆]
  wram_simp

end SLPShiftW


/-- A word array of a concatenation, from word arrays of the parts. -/
theorem WordsAt.append {m : ℕ → ℕ} {p f : ℕ} {l₁ l₂ : List ℕ} (h₁ : WordsAt m p l₁ f)
    (h₂ : WordsAt m (p + l₁.length) l₂ f) : WordsAt m p (l₁ ++ l₂) f := by
  refine ⟨by rw [List.length_append]; have := h₂.1; omega, fun c hc => ?_⟩
  rw [List.length_append] at hc
  by_cases hc₁ : c < l₁.length
  · rw [h₁.2 c hc₁, List.getD_append _ _ _ _ hc₁]
  · have := h₂.2 (c - l₁.length) (by omega)
    rw [show p + l₁.length + (c - l₁.length) = p + c by omega] at this
    rw [this, List.getD_append_right _ _ _ _ (by omega)]

/-! ### The program `gen i` -/

namespace SLPGenW

open Algorithm
open SLPShiftW (a zero one)

/-- The address of the first program (not used; preserved). -/
abbrev pa : Fin 20 := 0
/-- The address of the second program (not used; preserved). -/
abbrev pb : Fin 20 := 1
/-- The frontier. -/
abbrev frontier : Fin 20 := 2
/-- The result: the address of `gen i`, the initial frontier. -/
abbrev res : Fin 20 := 3
/-- The generator index `i` (preserved). -/
abbrev gi : Fin 20 := 4

/-- Write the program `[gen i]`: the length `1`, the tag `0` and `i`. -/
def program : Code .standard 20 := ram[
  zero ← #0; one ← #1; res ← frontier; *res ← one; a ← res + one; *a ← zero; a ← a + one;
  *a ← gi; frontier ← a + one ]

/-- The instruction bound. -/
def time : ℕ := 9

/-- The cells allocated at the frontier. -/
def alloc : ℕ := 3

/-- **`gen i`.** With `i` in `gi` and `f + 3` fitting a word, the program writes `SLP.gen i` at the
frontier `f`, leaves `f` in `res` and advances the frontier to `f + 3`, within `9` instructions.
Memory below `f` and the registers `pa`, `pb`, `gi` are unchanged. -/
theorem exec {w : ℕ} (x : Data 20) {f i : ℕ} (hf : x.regs frontier = f) (hi : x.regs gi = i)
    (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = f ∧
      SLPAt y.mem f (SLP.gen i) (y.regs frontier) ∧ y.regs frontier ≤ f + alloc ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs gi = i ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  unfold alloc at hfit ⊢
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hi]
  refine ⟨by wram_simp, ⟨?_, ?_, fun c hc => ?_⟩, by wram_simp; omega, fun c hc => ?_,
    by wram_simp [hi], by wram_simp, by wram_simp⟩
  · wram_simp
    rfl
  · wram_simp
    simp [slpWords_gen]
  · simp only [slpWords_gen, List.length_cons, List.length_nil] at hc
    interval_cases c <;> wram_simp <;> rfl
  · wram_simp

/-- **`gen i` on renamed registers.** `SLPGenW.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (x : Data r) {f i : ℕ}
    (hf : x.regs (g frontier) = f) (hi : x.regs (g gi) = i) (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = f ∧
      SLPAt y.mem f (SLP.gen i) (y.regs (g frontier)) ∧ y.regs (g frontier) ≤ f + alloc ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g gi) = i ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hi hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end SLPGenW


/-! ### The program `mul p q` -/

namespace SLPMulW

open Algorithm
open SLPShiftW (src dst kk len off tag t a zero one two three lp lq tot)

/-- The address of `p` (preserved). -/
abbrev pa : Fin 20 := 0
/-- The address of `q` (preserved). -/
abbrev pb : Fin 20 := 1
/-- The frontier. -/
abbrev frontier : Fin 20 := 2
/-- The result: the address of `mul p q`, the initial frontier. -/
abbrev res : Fin 20 := 3

/-- `t ← outIdx p 0 m`: `m` (in `tot`) if `|p| = 0`, and `|p| - 1` otherwise. -/
def selP : Code .standard 20 := ram[ if lp = zero then [ t ← tot ] else [ t ← lp - one ] ]

/-- `t ← outIdx q |p| m`: `m` (in `tot`) if `|q| = 0`, and `m - 1` otherwise. -/
def selQ : Code .standard 20 := ram[ if lq = zero then [ t ← tot ] else [ t ← tot - one ] ]

/-- `selP` sets `t` to `B` if `A = 0` and to `A - 1` otherwise. -/
theorem selP_exec {w : ℕ} (y : Data 20) {A B : ℕ} (hA : y.regs lp = A) (h0 : y.regs zero = 0)
    (h1 : y.regs one = 1) (hB : y.regs tot = B) (hfA : Fits w A) :
    ∃ z, ExecWithin w selP y z 3 ∧ z = y.set t (if A = 0 then B else A - 1) := by
  have hfA' : Fits w (A - 1) := hfA.of_le (by omega)
  unfold selP
  by_cases hA0 : A = 0
  · wram_exec [hA, h0, hB, hA0]
    rw [ite_eq_left hA0]
  · wram_exec [hA, h0, h1, hB]
    rw [ite_eq_right hA0]

/-- `selQ` sets `t` to `B` if `A = 0` and to `B - 1` otherwise. -/
theorem selQ_exec {w : ℕ} (y : Data 20) {A B : ℕ} (hA : y.regs lq = A) (h0 : y.regs zero = 0)
    (h1 : y.regs one = 1) (hB : y.regs tot = B) (hfB : Fits w B) :
    ∃ z, ExecWithin w selQ y z 3 ∧ z = y.set t (if A = 0 then B else B - 1) := by
  have hfB' : Fits w (B - 1) := hfB.of_le (by omega)
  unfold selQ
  by_cases hA0 : A = 0
  · wram_exec [hA, h0, hB, hA0]
    rw [ite_eq_left hA0]
  · wram_exec [hA, h0, h1, hB]
    rw [ite_eq_right hA0]

/-- A word array of three words. -/
theorem wordsAt_three {m : ℕ → ℕ} {p F u v z : ℕ} (hF : p + 3 ≤ F) (hu : m p = u)
    (hv : m (p + 1) = v) (hz : m (p + 2) = z) : WordsAt m p [u, v, z] F := by
  refine ⟨by simpa using hF, fun c hc => ?_⟩
  simp only [List.length_cons, List.length_nil] at hc
  interval_cases c
  · simpa using hu
  · simpa using hv
  · simpa using hz

/-- Write the length `|p| + |q| + 1`, the words of `p`, the words of `q` with references moved
up by `|p|`, and the final instruction `mul (outIdx p 0 m) (outIdx q |p| m)`, `m = |p| + |q|`. -/
def program : Code .standard 20 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; res ← frontier; lp ← *pa; lq ← *pb;
  tot ← lp + lq; t ← tot + one; *res ← t; dst ← res + one;
  src ← pa + one; len ← lp; off ← zero; ⟪SLPShiftW.program⟫;
  src ← pb + one; len ← lq; off ← lp; ⟪SLPShiftW.program⟫;
  *dst ← one; ⟪selP⟫; a ← dst + one; *a ← t; ⟪selQ⟫; a ← dst + two; *a ← t;
  frontier ← dst + three ]

/-- The instruction bound for programs of lengths `lp` and `lq`. -/
def time (lp lq : ℕ) : ℕ := 20 * (lp + lq) + 35

/-- The cells allocated at the frontier for programs of lengths `lp` and `lq` (at most three
words per instruction). -/
def alloc (lp lq : ℕ) : ℕ := 3 * (lp + lq) + 4

/-- Assembling `SLPAt … (SLP.mul p q)` from its parts. -/
theorem slpAt_mul {m : ℕ → ℕ} {p q : SLP} {f F : ℕ} (h0 : m f = p.length + q.length + 1)
    (hP : WordsAt m (f + 1) (slpWords p) F)
    (hQ : WordsAt m (f + 1 + (slpWords p).length) (slpWords (SLP.shift p.length q)) F)
    (hL : WordsAt m (f + 1 + (slpWords p).length + (slpWords q).length)
      [1, SLP.outIdx p 0 (p.length + q.length), SLP.outIdx q p.length (p.length + q.length)] F) :
    SLPAt m f (SLP.mul p q) F := by
  refine ⟨by rw [h0, SLP.length_mul], ?_⟩
  rw [slpWords_mul]
  refine (hP.append hQ).append ?_
  rw [List.length_append, length_slpWords_shift, ← Nat.add_assoc]
  exact hL

/-- **Product of programs** (refines `SLP.mul`). With programs `p` at `pa` and `q` at `pb` below
the frontier `f`, whose references are at most their lengths (`SLPRefsLe`), and
`f + 3 (|p| + |q|) + 4` fitting a word, the program writes `SLP.mul p q` at `f`, leaves `f` in
`res` and advances the frontier past it, within `20 (|p| + |q|) + 35` instructions. Memory below
`f` and the registers `pa`, `pb` are unchanged. -/
theorem exec {w : ℕ} (x : Data 20) {p q : SLP} {f : ℕ} (hf : x.regs frontier = f)
    (hpa : SLPAt x.mem (x.regs pa) p f) (hpb : SLPAt x.mem (x.regs pb) q f)
    (hpr : SLPRefsLe p p.length) (hqr : SLPRefsLe q q.length)
    (hfit : Fits w (f + alloc p.length q.length)) :
    ∃ y, ExecWithin w program x y (time p.length q.length) ∧ y.regs res = f ∧
      SLPAt y.mem f (SLP.mul p q) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc p.length q.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  unfold alloc at hfit ⊢
  obtain ⟨hpl, hpw⟩ := hpa
  obtain ⟨hql, hqw⟩ := hpb
  have hWp := length_slpWords_le p
  have hWq := length_slpWords_le q
  have hWp2 := length_le_slpWords p
  have hWq2 := length_le_slpWords q
  have hpwf := hpw.1
  have hqwf := hqw.1
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hfpq : Fits w (p.length + q.length) := hfit.of_le (by omega)
  have hfpq1 : Fits w (p.length + q.length + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfa1 : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hfb1 : Fits w (x.regs pb + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hpl, hql]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁m : ∀ c < f, y₁.mem c = x.mem c := by
    intro c hc
    subst hy₁
    wram_simp
  obtain ⟨z₁, hz₁, hz₁s, hz₁d, hz₁pre, hz₁rest, hz₁r⟩ :=
    SLPShiftW.exec (P := p) (o := 0) (S0 := x.regs pa + 1) (D := f + 1) (nr := p.length) y₁
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (fun j hj => by rw [hy₁m _ (by omega)]; exact hpw.2 j hj) (by omega) hpr
      (hfit.of_le (by omega)) (hfit.of_le (by omega))
  rw [slp_shift_zero] at hz₁pre
  refine WP.of_execWithin hz₁ ?_
  have k₁ : ∀ r : Fin 20, r ≠ tag → r ≠ t → r ≠ a → r ≠ src → r ≠ dst → r ≠ kk →
      z₁.regs r = y₁.regs r := hz₁r
  have z₁pa : z₁.regs pa = x.regs pa := by
    rw [k₁ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁pb : z₁.regs pb = x.regs pb := by
    rw [k₁ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁res : z₁.regs res = f := by
    rw [k₁ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hf]
  have z₁lp : z₁.regs lp = p.length := by
    rw [k₁ lp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁lq : z₁.regs lq = q.length := by
    rw [k₁ lq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁tot : z₁.regs tot = p.length + q.length := by
    rw [k₁ tot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁zero : z₁.regs zero = 0 := by
    rw [k₁ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁one : z₁.regs one = 1 := by
    rw [k₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁two : z₁.regs two = 2 := by
    rw [k₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁three : z₁.regs three = 3 := by
    rw [k₁ three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have hz₁m : ∀ c < f, z₁.mem c = x.mem c := by
    intro c hc
    rw [hz₁rest c (by omega), hy₁m c hc]
  have hz₁f : z₁.mem f = p.length + q.length + 1 := by
    rw [hz₁rest f (by omega)]
    subst hy₁; wram_simp
  wram_exec [z₁pb, z₁lq, z₁lp, z₁one]
  refine WP.name fun y₂ hy₂ => ?_
  obtain ⟨z₂, hz₂, hz₂s, hz₂d, hz₂pre, hz₂rest, hz₂r⟩ :=
    SLPShiftW.exec (P := q) (o := p.length) (S0 := x.regs pb + 1)
      (D := f + 1 + (slpWords p).length) (nr := q.length) y₂
      (by subst hy₂; wram_simp) (by subst hy₂; wram_simp [hz₁d]) (by subst hy₂; wram_simp)
      (by subst hy₂; wram_simp) (by subst hy₂; wram_simp [z₁zero])
      (by subst hy₂; wram_simp [z₁one]) (by subst hy₂; wram_simp [z₁two])
      (by subst hy₂; wram_simp [z₁three])
      (fun j hj => by subst hy₂; wram_simp; rw [hz₁m _ (by omega)]; exact hqw.2 j hj)
      (by omega) hqr (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine WP.of_execWithin hz₂ ?_
  have k₂ : ∀ r : Fin 20, r ≠ tag → r ≠ t → r ≠ a → r ≠ src → r ≠ dst → r ≠ kk →
      z₂.regs r = y₂.regs r := hz₂r
  have z₂pa : z₂.regs pa = x.regs pa := by
    rw [k₂ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁pa]
  have z₂pb : z₂.regs pb = x.regs pb := by
    rw [k₂ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁pb]
  have z₂res : z₂.regs res = f := by
    rw [k₂ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁res]
  have z₂lp : z₂.regs lp = p.length := by
    rw [k₂ lp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁lp]
  have z₂lq : z₂.regs lq = q.length := by
    rw [k₂ lq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁lq]
  have z₂tot : z₂.regs tot = p.length + q.length := by
    rw [k₂ tot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁tot]
  have z₂zero : z₂.regs zero = 0 := by
    rw [k₂ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁zero]
  have z₂one : z₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁one]
  have z₂two : z₂.regs two = 2 := by
    rw [k₂ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁two]
  have z₂three : z₂.regs three = 3 := by
    rw [k₂ three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₂; wram_simp [z₁three]
  have hz₂m : ∀ c, c < f + 1 + (slpWords p).length → z₂.mem c = z₁.mem c := by
    intro c hc
    rw [hz₂rest c (by omega)]
    subst hy₂; rfl
  have hfD : Fits w (f + 1 + (slpWords p).length + (slpWords q).length + 3) :=
    hfit.of_le (by omega)
  have hfD1 : Fits w (f + 1 + (slpWords p).length + (slpWords q).length + 1) :=
    hfit.of_le (by omega)
  have hfD2 : Fits w (f + 1 + (slpWords p).length + (slpWords q).length + 2) :=
    hfit.of_le (by omega)
  wram_exec [hz₂d, z₂one]
  refine WP.name fun y₃ hy₃ => ?_
  wram_call (selP_exec (w := w) (A := p.length) (B := p.length + q.length) y₃
    (by subst hy₃; wram_simp [z₂lp])
    (by subst hy₃; wram_simp [z₂zero]) (by subst hy₃; wram_simp [z₂one])
    (by subst hy₃; wram_simp [z₂tot]) (hfit.of_le (by omega))) with y₄ hy₄
  subst hy₄ hy₃
  wram_exec [hz₂d, z₂one]
  refine WP.name fun y₅ hy₅ => ?_
  wram_call (selQ_exec (w := w) (A := q.length) (B := p.length + q.length) y₅
    (by subst hy₅; wram_simp [z₂lq])
    (by subst hy₅; wram_simp [z₂zero]) (by subst hy₅; wram_simp [z₂one])
    (by subst hy₅; wram_simp [z₂tot]) hfpq) with y₆ hy₆
  subst hy₆ hy₅
  wram_exec [hz₂d, z₂two, z₂three]
  refine ⟨by unfold SLPShiftW.time; omega, by wram_simp [z₂res], slpAt_mul ?_ ?_ ?_ ?_,
    by wram_simp; omega, fun c hc => ?_, by wram_simp [z₂pa], by wram_simp [z₂pb]⟩
  · wram_simp
    rw [hz₂m f (by omega), hz₁f]
  · refine ⟨by wram_simp; omega, fun c hc => ?_⟩
    wram_simp
    rw [hz₂m _ (by omega)]
    exact hz₁pre c hc
  · refine ⟨by wram_simp; rw [length_slpWords_shift]; omega, fun c hc => ?_⟩
    rw [length_slpWords_shift] at hc
    wram_simp
    exact hz₂pre c hc
  · refine wordsAt_three (by wram_simp; omega) (by wram_simp) ?_ ?_
    · wram_simp
      simp only [SLP.outIdx, Nat.zero_add]
    · wram_simp
      simp only [SLP.outIdx]
  · wram_simp
    rw [hz₂m c (by omega), hz₁m c hc]

/-- **Product of programs on renamed registers.** `SLPMulW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (x : Data r) {p q : SLP}
    {f : ℕ} (hf : x.regs (g frontier) = f) (hpa : SLPAt x.mem (x.regs (g pa)) p f)
    (hpb : SLPAt x.mem (x.regs (g pb)) q f) (hpr : SLPRefsLe p p.length)
    (hqr : SLPRefsLe q q.length) (hfit : Fits w (f + alloc p.length q.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p.length q.length) ∧ y.regs (g res) = f ∧
      SLPAt y.mem f (SLP.mul p q) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc p.length q.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hpa hpb hpr hqr hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SLPMulW

/-- A word array of two words. -/
theorem wordsAt_two {m : ℕ → ℕ} {p F u v : ℕ} (hF : p + 2 ≤ F) (hu : m p = u)
    (hv : m (p + 1) = v) : WordsAt m p [u, v] F := by
  refine ⟨by simpa using hF, fun c hc => ?_⟩
  simp only [List.length_cons, List.length_nil] at hc
  interval_cases c
  · simpa using hu
  · simpa using hv

/-! ### The program `inv p` -/

namespace SLPInvW

open Algorithm
open SLPShiftW (src dst kk len off tag t a zero one two three lp)

/-- The address of `p` (preserved). -/
abbrev pa : Fin 20 := 0
/-- Not used (preserved). -/
abbrev pb : Fin 20 := 1
/-- The frontier. -/
abbrev frontier : Fin 20 := 2
/-- The result: the address of `inv p`, the initial frontier. -/
abbrev res : Fin 20 := 3

/-- Write the length `|p| + 1`, the words of `p` and the final instruction
`inv (outIdx p 0 |p|)`, where `outIdx p 0 |p| = |p| - 1` (truncated). -/
def program : Code .standard 20 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; res ← frontier; lp ← *pa; t ← lp + one;
  *res ← t; dst ← res + one; src ← pa + one; len ← lp; off ← zero; ⟪SLPShiftW.program⟫;
  *dst ← two; t ← lp - one; a ← dst + one; *a ← t; frontier ← dst + two ]

/-- The instruction bound for a program of length `lp`. -/
def time (lp : ℕ) : ℕ := 20 * lp + 20

/-- The cells allocated at the frontier for a program of length `lp`. -/
def alloc (lp : ℕ) : ℕ := 3 * lp + 3

/-- **Inverse of a program** (refines `SLP.inv`). With a program `p` at `pa` below the frontier
`f`, whose references are at most its length, and `f + 3 |p| + 3` fitting a word, the program
writes `SLP.inv p` at `f`, leaves `f` in `res` and advances the frontier past it, within
`20 |p| + 20` instructions. Memory below `f` and the registers `pa`, `pb` are unchanged. -/
theorem exec {w : ℕ} (x : Data 20) {p : SLP} {f : ℕ} (hf : x.regs frontier = f)
    (hpa : SLPAt x.mem (x.regs pa) p f) (hpr : SLPRefsLe p p.length)
    (hfit : Fits w (f + alloc p.length)) :
    ∃ y, ExecWithin w program x y (time p.length) ∧ y.regs res = f ∧
      SLPAt y.mem f (SLP.inv p) (y.regs frontier) ∧ y.regs frontier ≤ f + alloc p.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  unfold alloc at hfit ⊢
  obtain ⟨hpl, hpw⟩ := hpa
  have hWp := length_slpWords_le p
  have hWp2 := length_le_slpWords p
  have hpwf := hpw.1
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hfp1 : Fits w (p.length + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfa1 : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hpl]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁m : ∀ c < f, y₁.mem c = x.mem c := by
    intro c hc
    subst hy₁
    wram_simp
  obtain ⟨z₁, hz₁, hz₁s, hz₁d, hz₁pre, hz₁rest, hz₁r⟩ :=
    SLPShiftW.exec (P := p) (o := 0) (S0 := x.regs pa + 1) (D := f + 1) (nr := p.length) y₁
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (fun j hj => by rw [hy₁m _ (by omega)]; exact hpw.2 j hj) (by omega) hpr
      (hfit.of_le (by omega)) (hfit.of_le (by omega))
  rw [slp_shift_zero] at hz₁pre
  refine WP.of_execWithin hz₁ ?_
  have k₁ : ∀ r : Fin 20, r ≠ tag → r ≠ t → r ≠ a → r ≠ src → r ≠ dst → r ≠ kk →
      z₁.regs r = y₁.regs r := hz₁r
  have z₁pa : z₁.regs pa = x.regs pa := by
    rw [k₁ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁pb : z₁.regs pb = x.regs pb := by
    rw [k₁ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁res : z₁.regs res = f := by
    rw [k₁ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp [hf]
  have z₁lp : z₁.regs lp = p.length := by
    rw [k₁ lp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁one : z₁.regs one = 1 := by
    rw [k₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have z₁two : z₁.regs two = 2 := by
    rw [k₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy₁; wram_simp
  have hz₁m : ∀ c < f, z₁.mem c = x.mem c := by
    intro c hc
    rw [hz₁rest c (by omega), hy₁m c hc]
  have hz₁f : z₁.mem f = p.length + 1 := by
    rw [hz₁rest f (by omega)]
    subst hy₁; wram_simp
  have hfD : Fits w (f + 1 + (slpWords p).length + 2) := hfit.of_le (by omega)
  have hfD1 : Fits w (f + 1 + (slpWords p).length + 1) := hfit.of_le (by omega)
  have hfl : Fits w (p.length - 1) := hfit.of_le (by omega)
  wram_exec [hz₁d, z₁one, z₁two, z₁lp]
  refine ⟨by unfold SLPShiftW.time; omega, by wram_simp [z₁res], ⟨?_, ?_⟩,
    by wram_simp; omega, fun c hc => ?_, by wram_simp [z₁pa], by wram_simp [z₁pb]⟩
  · wram_simp
    rw [hz₁f, SLP.length_inv]
  · rw [slpWords_inv]
    refine WordsAt.append ⟨by wram_simp; omega, fun c hc => ?_⟩
      (wordsAt_two (by wram_simp; omega) (by wram_simp) ?_)
    · wram_simp
      exact hz₁pre c hc
    · wram_simp
      simp only [SLP.outIdx]
      split_ifs <;> omega
  · wram_simp
    exact hz₁m c hc

/-- **Inverse of a program on renamed registers.** `SLPInvW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (x : Data r) {p : SLP}
    {f : ℕ} (hf : x.regs (g frontier) = f) (hpa : SLPAt x.mem (x.regs (g pa)) p f)
    (hpr : SLPRefsLe p p.length) (hfit : Fits w (f + alloc p.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p.length) ∧ y.regs (g res) = f ∧
      SLPAt y.mem f (SLP.inv p) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc p.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hpa hpr hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SLPInvW


/-! ### The orbit search, entry by entry -/

section OrbitSearch

open Algorithm Algorithm.PermGroup

variable {N : ℕ}

/-- The tasks of one entry of the orbit search: the entry with every generator index. -/
def orbitEntryTasks (S : List (Equiv.Perm (Fin N))) (x : Fin N × SLP) :
    List ((Fin N × SLP) × ℕ) :=
  (List.range S.length).map fun i => (x, i)

/-- Processing one entry of the orbit search: one search step per generator. -/
def orbitEntryStep (S : List (Equiv.Perm (Fin N))) (acc : List (Fin N × SLP))
    (x : Fin N × SLP) : List (Fin N × SLP) :=
  (orbitEntryTasks S x).foldl (orbitStep S) acc

/-- A round of the orbit search processes the listed entries one after the other. -/
theorem orbitRound_eq_foldl_entryStep (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) :
    orbitRound S L = L.foldl (orbitEntryStep S) L := by
  unfold orbitRound orbitTasks orbitEntryStep orbitEntryTasks
  rw [List.foldl_flatMap]

/-- All images of the entry `x` under the generators are listed in `acc`. -/
def OrbitEntryClosed (S : List (Equiv.Perm (Fin N))) (acc : List (Fin N × SLP))
    (x : Fin N × SLP) : Prop :=
  ∀ i < S.length, (S.getD i 1) x.1 ∈ acc.map Prod.fst

/-- Closed entries stay closed when entries are appended. -/
theorem OrbitEntryClosed.append {S : List (Equiv.Perm (Fin N))} {acc : List (Fin N × SLP)}
    {x : Fin N × SLP} (h : OrbitEntryClosed S acc x) (l : List (Fin N × SLP)) :
    OrbitEntryClosed S (acc ++ l) x := fun i hi => by
  rw [List.map_append]
  exact List.mem_append_left _ (h i hi)

/-- Processing an entry only appends. -/
theorem orbitEntryStep_eq_append (S : List (Equiv.Perm (Fin N))) (acc : List (Fin N × SLP))
    (x : Fin N × SLP) : ∃ l, orbitEntryStep S acc x = acc ++ l :=
  foldl_eq_append _ (orbitStep_eq_append S) _ _

/-- Processing entries only appends. -/
theorem foldl_orbitEntryStep_eq_append (S : List (Equiv.Perm (Fin N)))
    (xs acc : List (Fin N × SLP)) : ∃ l, xs.foldl (orbitEntryStep S) acc = acc ++ l :=
  foldl_eq_append _ (orbitEntryStep_eq_append S) _ _

/-- Processing a closed entry changes nothing. -/
theorem orbitEntryStep_of_closed {S : List (Equiv.Perm (Fin N))} {acc : List (Fin N × SLP)}
    {x : Fin N × SLP} (h : OrbitEntryClosed S acc x) : orbitEntryStep S acc x = acc := by
  unfold orbitEntryStep orbitEntryTasks
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < S.length) →
      (l.map fun i => (x, i)).foldl (orbitStep S) acc = acc := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.foldl_cons]
      have hstep : orbitStep S acc (x, i) = acc := by
        unfold orbitStep
        exact ite_eq_left (h i (hl i List.mem_cons_self))
      rw [hstep]
      exact ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
  exact key _ fun i hi => List.mem_range.1 hi

/-- After processing an entry, all its images are listed. -/
theorem orbitEntryStep_closed (S : List (Equiv.Perm (Fin N))) (acc : List (Fin N × SLP))
    (x : Fin N × SLP) : OrbitEntryClosed S (orbitEntryStep S acc x) x := by
  unfold orbitEntryStep orbitEntryTasks
  have key : ∀ (l : List ℕ) (acc : List (Fin N × SLP)), ∀ i ∈ l,
      (S.getD i 1) x.1 ∈ ((l.map fun i => (x, i)).foldl (orbitStep S) acc).map Prod.fst := by
    intro l
    induction l with
    | nil => intro acc i hi; exact absurd hi List.not_mem_nil
    | cons j l ih =>
      intro acc i hi
      rw [List.map_cons, List.foldl_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · obtain ⟨l', hl'⟩ := foldl_eq_append _ (orbitStep_eq_append S)
          (l.map fun i => (x, i)) (orbitStep S acc (x, i))
        rw [hl', List.map_append]
        apply List.mem_append_left
        unfold orbitStep
        split_ifs with hmem
        · exact hmem
        · simp
      · exact ih _ i hi
  intro i hi
  exact key _ acc i (List.mem_range.2 hi)

/-- Processing entries that are all closed changes nothing. -/
theorem foldl_orbitEntryStep_of_closed {S : List (Equiv.Perm (Fin N))}
    {acc : List (Fin N × SLP)} :
    ∀ xs : List (Fin N × SLP), (∀ y ∈ xs, OrbitEntryClosed S acc y) →
      xs.foldl (orbitEntryStep S) acc = acc
  | [] => fun _ => rfl
  | y :: xs => fun h => by
    rw [List.foldl_cons, orbitEntryStep_of_closed (h y List.mem_cons_self)]
    exact foldl_orbitEntryStep_of_closed xs fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- After processing entries, each of them is closed. -/
theorem foldl_orbitEntryStep_closed (S : List (Equiv.Perm (Fin N))) :
    ∀ xs acc : List (Fin N × SLP), ∀ y ∈ xs,
      OrbitEntryClosed S (xs.foldl (orbitEntryStep S) acc) y
  | [], _ => fun y hy => absurd hy List.not_mem_nil
  | x :: xs, acc => fun y hy => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨l, hl⟩ := foldl_orbitEntryStep_eq_append S xs (orbitEntryStep S acc y)
      rw [hl]
      exact (orbitEntryStep_closed S acc y).append l
    · exact foldl_orbitEntryStep_closed S xs _ y hy

/-- **A round processes only the entries that are not yet closed.** If the first `d` entries of
`L` are closed in `L`, a round is the processing of the other entries. -/
theorem orbitRound_eq_drop {S : List (Equiv.Perm (Fin N))} {L : List (Fin N × SLP)} {d : ℕ}
    (h : ∀ y ∈ L.take d, OrbitEntryClosed S L y) :
    orbitRound S L = (L.drop d).foldl (orbitEntryStep S) L := by
  rw [orbitRound_eq_foldl_entryStep]
  have hsplit : L.foldl (orbitEntryStep S) L =
      (L.take d ++ L.drop d).foldl (orbitEntryStep S) L := by
    rw [List.take_append_drop]
  rw [hsplit, List.foldl_append, foldl_orbitEntryStep_of_closed _ h]

/-- After a round, every entry of the list is closed. -/
theorem closed_orbitRound (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) :
    ∀ y ∈ L, OrbitEntryClosed S (orbitRound S L) y := by
  rw [orbitRound_eq_foldl_entryStep]
  exact foldl_orbitEntryStep_closed S L L

/-- A search step keeps the references of all programs within their lengths. -/
theorem refs_orbitStep {S : List (Equiv.Perm (Fin N))} {acc : List (Fin N × SLP)}
    {t : (Fin N × SLP) × ℕ} (hacc : ∀ y ∈ acc, SLPRefsLe y.2 y.2.length)
    (ht : SLPRefsLe t.1.2 t.1.2.length) :
    ∀ y ∈ orbitStep S acc t, SLPRefsLe y.2 y.2.length := by
  unfold orbitStep
  split_ifs
  · exact hacc
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hacc y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact slpRefsLe_mul ((slpRefsLe_gen _).mono (Nat.zero_le _)) ht

/-- A round keeps the references of all programs within their lengths. -/
theorem refs_orbitRound {S : List (Equiv.Perm (Fin N))} {L : List (Fin N × SLP)}
    (hL : ∀ y ∈ L, SLPRefsLe y.2 y.2.length) :
    ∀ y ∈ orbitRound S L, SLPRefsLe y.2 y.2.length :=
  foldl_induction _ (fun acc : List (Fin N × SLP) => ∀ y ∈ acc, SLPRefsLe y.2 y.2.length) _ _
    hL fun _ _ ht hacc => refs_orbitStep hacc (hL _ (mem_orbitTasks.1 ht).1)

/-- The search keeps the references of all programs within their lengths. -/
theorem refs_orbitIter {S : List (Equiv.Perm (Fin N))} (n : ℕ) {L : List (Fin N × SLP)}
    (hL : ∀ y ∈ L, SLPRefsLe y.2 y.2.length) :
    ∀ y ∈ orbitIter S n L, SLPRefsLe y.2 y.2.length := by
  induction n generalizing L with
  | zero => exact hL
  | succ n ih =>
    simp only [orbitIter]
    split_ifs
    · exact hL
    · exact ih (refs_orbitRound hL)

/-- The programs of the orbit list refer at most to their own lengths. -/
theorem slpRefsLe_orbitTransversal (S : List (Equiv.Perm (Fin N))) (β : Fin N) :
    ∀ x ∈ orbitTransversal S β, SLPRefsLe x.2 x.2.length :=
  refs_orbitIter N fun y hy => by
    rw [List.mem_singleton] at hy
    subst hy
    exact slpRefsLe_nil _

end OrbitSearch


/-! ### Orbit lists in memory -/

section OrbitRepr

open Algorithm

variable {w : ℕ} {N : ℕ}

/-- An orbit list with transversal programs and permutations at `q`: the cell `q` holds the
length of `L`, and for each entry `k` the cells `q + 1 + 3k`, `q + 2 + 3k` and `q + 3 + 3k` hold
the point, a pointer to its program (`SLPAt`) and a pointer to the value of the program over the
generators `S` (`PermAt`), all below `f`. -/
def OrbitListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (S : List (Equiv.Perm (Fin N)))
    (L : List (Fin N × SLP)) (f : ℕ) : Prop :=
  q + 1 + 3 * L.length ≤ f ∧ m q = L.length ∧
    ∀ k (hk : k < L.length), m (q + 1 + 3 * k) = (L[k].1 : ℕ) ∧
      SLPAt m (m (q + 2 + 3 * k)) L[k].2 f ∧ PermAt w m (m (q + 3 + 3 * k)) (SLP.eval S L[k].2) f

/-- The records of an orbit list at `R` (without the length cell), with the program and
permutation blocks in `[D, F)`. -/
def OrbitRecs (w : ℕ) (m : ℕ → ℕ) (R D F : ℕ) (S : List (Equiv.Perm (Fin N)))
    (acc : List (Fin N × SLP)) : Prop :=
  ∀ k (hk : k < acc.length), m (R + 3 * k) = (acc[k].1 : ℕ) ∧
    D ≤ m (R + 3 * k + 1) ∧ SLPAt m (m (R + 3 * k + 1)) acc[k].2 F ∧
    D ≤ m (R + 3 * k + 2) ∧ PermAt w m (m (R + 3 * k + 2)) (SLP.eval S acc[k].2) F

/-- The visited array at `V`: the cell `V + p` holds `k + 1` for the point `p` of the entry `k`
and `0` for the points that are not listed. -/
def OrbitVis (m : ℕ → ℕ) (V : ℕ) (acc : List (Fin N × SLP)) : Prop :=
  (∀ k (hk : k < acc.length), m (V + (acc[k].1 : ℕ)) = k + 1) ∧
    ∀ p : Fin N, p ∉ acc.map Prod.fst → m (V + (p : ℕ)) = 0

/-- **Frame.** An orbit list below `f` stays valid when memory below `f` is unchanged. -/
theorem OrbitListAt.mono_mem {m m' : ℕ → ℕ} {q f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (Fin N × SLP)} (h : OrbitListAt w m q S L f) (hm : ∀ c < f, m' c = m c) :
    OrbitListAt w m' q S L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL k hk
  refine ⟨by rw [hm _ (by omega), h1], ?_, ?_⟩
  · rw [hm _ (by omega)]
    exact h2.mono_mem hm
  · rw [hm _ (by omega)]
    exact h3.mono_mem hm

/-- Raising the bound keeps an orbit list valid. -/
theorem OrbitListAt.mono {m : ℕ → ℕ} {q f f' : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (Fin N × SLP)} (h : OrbitListAt w m q S L f) (hf : f ≤ f') :
    OrbitListAt w m q S L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => ⟨(h.2.2 k hk).1, (h.2.2 k hk).2.1.mono hf,
    (h.2.2 k hk).2.2.mono hf⟩⟩

/-- **Frame for records.** The records stay valid when the record cells and the cells of the
blocks in `[D, F)` are unchanged, and the bound is raised. -/
theorem OrbitRecs.frame {m m' : ℕ → ℕ} {R D F F' : ℕ} {S : List (Equiv.Perm (Fin N))}
    {acc : List (Fin N × SLP)} (h : OrbitRecs w m R D F S acc) (hF : F ≤ F')
    (hrec : ∀ c, R ≤ c → c < R + 3 * acc.length → m' c = m c)
    (hdyn : ∀ c, D ≤ c → c < F → m' c = m c) : OrbitRecs w m' R D F' S acc := by
  intro k hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := h k hk
  have e1 : m' (R + 3 * k) = m (R + 3 * k) := hrec _ (by omega) (by omega)
  have e2 : m' (R + 3 * k + 1) = m (R + 3 * k + 1) := hrec _ (by omega) (by omega)
  have e3 : m' (R + 3 * k + 2) = m (R + 3 * k + 2) := hrec _ (by omega) (by omega)
  refine ⟨by rw [e1, h1], by rw [e2]; exact h2, ?_, by rw [e3]; exact h4, ?_⟩
  · rw [e2]
    exact (h3.frame fun c hc₁ hc₂ => hdyn c (by omega) hc₂).mono hF
  · rw [e3]
    exact (h5.frame fun c hc₁ hc₂ => hdyn c (by omega) (by have := h5.1; omega)).mono hF

/-- Appending a record. -/
theorem OrbitRecs.snoc {m : ℕ → ℕ} {R D F : ℕ} {S : List (Equiv.Perm (Fin N))}
    {acc : List (Fin N × SLP)} {p : Fin N} {P : SLP} (h : OrbitRecs w m R D F S acc)
    (h1 : m (R + 3 * acc.length) = (p : ℕ)) (h2 : D ≤ m (R + 3 * acc.length + 1))
    (h3 : SLPAt m (m (R + 3 * acc.length + 1)) P F) (h4 : D ≤ m (R + 3 * acc.length + 2))
    (h5 : PermAt w m (m (R + 3 * acc.length + 2)) (SLP.eval S P) F) :
    OrbitRecs w m R D F S (acc ++ [(p, P)]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hka : k < acc.length
  · rw [List.getElem_append_left hka]
    exact h k hka
  · have hk' : k = acc.length := by omega
    subst hk'
    rw [List.getElem_concat_length rfl]
    exact ⟨h1, h2, h3, h4, h5⟩

/-- **Frame for the visited array.** -/
theorem OrbitVis.frame {m m' : ℕ → ℕ} {V : ℕ} {acc : List (Fin N × SLP)} (h : OrbitVis m V acc)
    (hm : ∀ c, V ≤ c → c < V + N → m' c = m c) : OrbitVis m' V acc :=
  ⟨fun k hk => by rw [hm _ (by omega) (by have := acc[k].1.2; omega), h.1 k hk],
    fun p hp => by rw [hm _ (by omega) (by have := p.2; omega), h.2 p hp]⟩

/-- Marking a new point. -/
theorem OrbitVis.snoc {m : ℕ → ℕ} {V : ℕ} {acc : List (Fin N × SLP)} {p : Fin N} {P : SLP}
    (h : OrbitVis m V acc) (hp : p ∉ acc.map Prod.fst) :
    OrbitVis (Function.update m (V + (p : ℕ)) (acc.length + 1)) V (acc ++ [(p, P)]) := by
  refine ⟨fun k hk => ?_, fun q hq => ?_⟩
  · rw [List.length_append, List.length_singleton] at hk
    by_cases hka : k < acc.length
    · rw [List.getElem_append_left hka]
      have hne : (acc[k].1 : ℕ) ≠ (p : ℕ) := by
        intro he
        exact hp (List.mem_map.2 ⟨acc[k], List.getElem_mem hka, Fin.ext he⟩)
      rw [Function.update_of_ne (by omega), h.1 k hka]
    · have hk' : k = acc.length := by omega
      subst hk'
      rw [List.getElem_concat_length rfl, Function.update_self]
  · have hq' : q ∉ acc.map Prod.fst := fun hm => hq (by
      rw [List.map_append]; exact List.mem_append_left _ hm)
    have hqp : q ≠ p := fun he => hq (by subst he; simp)
    rw [Function.update_of_ne (by intro he; exact hqp (Fin.ext (by omega))), h.2 q hq']

/-- A point listed in `acc` has a nonzero mark. -/
theorem OrbitVis.ne_zero_of_mem {m : ℕ → ℕ} {V : ℕ} {acc : List (Fin N × SLP)} {p : Fin N}
    (h : OrbitVis m V acc) (hp : p ∈ acc.map Prod.fst) : m (V + (p : ℕ)) ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  rw [h.1 k hk]
  omega

/-- Marking a new point, from facts about the new memory. -/
theorem OrbitVis.snoc' {m m' : ℕ → ℕ} {V : ℕ} {acc : List (Fin N × SLP)} {p : Fin N}
    {P : SLP} (h : OrbitVis m V acc) (hp : p ∉ acc.map Prod.fst)
    (hpv : m' (V + (p : ℕ)) = acc.length + 1)
    (hm : ∀ c, V ≤ c → c < V + N → c ≠ V + (p : ℕ) → m' c = m c) :
    OrbitVis m' V (acc ++ [(p, P)]) := by
  refine ⟨fun k hk => ?_, fun q hq => ?_⟩
  · rw [List.length_append, List.length_singleton] at hk
    by_cases hka : k < acc.length
    · rw [List.getElem_append_left hka]
      have hne : (acc[k].1 : ℕ) ≠ (p : ℕ) := by
        intro he
        exact hp (List.mem_map.2 ⟨acc[k], List.getElem_mem hka, Fin.ext he⟩)
      rw [hm _ (by omega) (by have := acc[k].1.2; omega) (by omega), h.1 k hka]
    · have hk' : k = acc.length := by omega
      subst hk'
      rw [List.getElem_concat_length rfl]
      exact hpv
  · have hq' : q ∉ acc.map Prod.fst := fun hm => hq (by
      rw [List.map_append]; exact List.mem_append_left _ hm)
    have hqp : q ≠ p := fun he => hq (by subst he; simp)
    rw [hm _ (by omega) (by have := q.2; omega) (by intro he; exact hqp (Fin.ext (by omega))),
      h.2 q hq']

end OrbitRepr


/-! ### Orbits with transversals -/

namespace OrbitTransversalW

open Algorithm Algorithm.PermGroup

/-- Bank register: first operand of `SLPMulW` and `PermMul`. -/
abbrev bPa : Fin 47 := 0
/-- Bank register: second operand of `SLPMulW` and `PermMul`. -/
abbrev bPb : Fin 47 := 1
/-- Bank register: frontier of the routines. -/
abbrev bFrontier : Fin 47 := 2
/-- Bank register: result of the routines. -/
abbrev bRes : Fin 47 := 3
/-- Bank register: the generator index of `SLPGenW` and the degree of `PermOne`. -/
abbrev bGi : Fin 47 := 4
/-- The address of the generators `S` (`PermListAt`; preserved). -/
abbrev pg : Fin 47 := 20
/-- The degree `N` (preserved). -/
abbrev nn : Fin 47 := 21
/-- The base point `β` (preserved). -/
abbrev bp : Fin 47 := 22
/-- The frontier. -/
abbrev frontier : Fin 47 := 23
/-- The result: the address of the orbit list, the initial frontier. -/
abbrev res : Fin 47 := 24
/-- The number of generators. -/
abbrev ns : Fin 47 := 25
/-- The address of the first generator pointer. -/
abbrev pg1 : Fin 47 := 26
/-- The address of the first record. -/
abbrev R1 : Fin 47 := 27
/-- The address of the visited array. -/
abbrev V : Fin 47 := 28
/-- The number of entries found. -/
abbrev len : Fin 47 := 29
/-- The entries before `prev` are closed (all their images are listed). -/
abbrev prev : Fin 47 := 30
/-- The number of entries at the start of the round. -/
abbrev start : Fin 47 := 31
/-- The index of the current entry. -/
abbrev ei : Fin 47 := 32
/-- The index of the current generator. -/
abbrev si : Fin 47 := 33
/-- The remaining rounds. -/
abbrev fuel : Fin 47 := 34
/-- `1` while the search goes on. -/
abbrev go : Fin 47 := 35
/-- The point of the current entry. -/
abbrev pt : Fin 47 := 36
/-- The address of the program of the current entry. -/
abbrev pprog : Fin 47 := 37
/-- The address of the permutation of the current entry. -/
abbrev pperm : Fin 47 := 38
/-- The image of the current point under the current generator. -/
abbrev img : Fin 47 := 39
/-- The address of the current generator. -/
abbrev gp : Fin 47 := 40
/-- Address scratch. -/
abbrev a : Fin 47 := 41
/-- Value scratch. -/
abbrev t : Fin 47 := 42
/-- The address of a new program. -/
abbrev u : Fin 47 := 43
/-- The address of a new permutation. -/
abbrev v : Fin 47 := 44
/-- Constant zero. -/
abbrev zero : Fin 47 := 45
/-- Constant one. -/
abbrev one : Fin 47 := 46

/-- Clear the visited cell of the point `si`. -/
def visBody : Code .standard 47 := ram[ a ← V + si; *a ← zero; si ← si + one ]

/-- Clear the visited array. -/
def visLoop : Code .standard 47 := .loop (.lt si nn) visBody

/-- The record of a new point at index `len` (point `img`, program `u`, permutation `v`) and its
visited mark `len + 1`. -/
def newRec : Code .standard 47 := ram[
  a ← len + len; a ← a + len; a ← R1 + a; *a ← img; a ← a + one; *a ← u; a ← a + one;
  *a ← v; len ← len + one; a ← V + img; *a ← len ]

/-- A new point `img = S[si] pt`: its program `mul (gen si) prog` (`SLPGenW`, `SLPMulW`), its
permutation `S[si] * perm` (`PermMul`), its record at index `len`, and its visited mark
`len + 1`. -/
def newEntry : Code .standard 47 := ram[
  bGi ← si; bFrontier ← frontier; ⟪SLPGenW.program.rename (natBank (by norm_num))⟫;
  u ← bRes; frontier ← bFrontier;
  bPa ← u; bPb ← pprog; bFrontier ← frontier;
  ⟪SLPMulW.program.rename (natBank (by norm_num))⟫;
  u ← bRes; frontier ← bFrontier;
  bPa ← gp; bPb ← pperm; bFrontier ← frontier;
  ⟪PermMul.program.rename (natBank (by norm_num))⟫;
  v ← bRes; frontier ← bFrontier; ⟪newRec⟫ ]

/-- One task: the image of the current point under the generator `si`, appended if it is
new. -/
def genBody : Code .standard 47 := ram[
  gp ← pg1 + si; gp ← *gp; img ← gp + one; img ← img + pt; img ← *img; a ← V + img; t ← *a;
  if t = zero then [ ⟪newEntry⟫ ] else [ t ← t ];
  si ← si + one ]

/-- All tasks of the current entry. -/
def genLoop : Code .standard 47 := .loop (.lt si ns) genBody

/-- One entry: load its record and run its tasks. -/
def entryBody : Code .standard 47 := ram[
  a ← ei + ei; a ← a + ei; a ← R1 + a; pt ← *a; a ← a + one; pprog ← *a; a ← a + one;
  pperm ← *a; si ← #0; ⟪genLoop⟫; ei ← ei + one ]

/-- The entries of the round that are not yet closed. -/
def entryLoop : Code .standard 47 := .loop (.lt ei start) entryBody

/-- One round: process the entries found since the last round; stop if none is new or the
fuel is used up. -/
def roundBody : Code .standard 47 := ram[
  start ← len; ei ← prev; ⟪entryLoop⟫;
  if len = start then [ go ← zero ] else [ go ← one ];
  prev ← start; fuel ← fuel - one;
  if fuel = zero then [ go ← zero ] else [ go ← go ] ]

/-- The rounds. -/
def roundLoop : Code .standard 47 := .loop (.eq go one) roundBody

/-- Reserve the record array (`3N + 1` cells) and the visited array (`N` cells) at the frontier
and clear the visited array. -/
def init₁ : Code .standard 47 := ram[
  zero ← #0; one ← #1; res ← frontier; ns ← *pg; pg1 ← pg + one; R1 ← res + one;
  t ← nn + nn; t ← t + nn; V ← R1 + t; si ← #0; ⟪visLoop⟫; frontier ← V + nn ]

/-- Write the record of the first entry and its visited mark, and start the rounds. -/
def init₃ : Code .standard 47 := ram[
  *R1 ← bp; a ← R1 + one; *a ← pprog; a ← a + one; *a ← pperm; a ← V + bp; *a ← one;
  len ← one; prev ← zero; fuel ← nn; go ← one ]

/-- Write the identity and the empty program of the first entry `(β, [])`, then its record. -/
def init₂ : Code .standard 47 := ram[
  bGi ← nn; bFrontier ← frontier; ⟪PermOne.program.rename (natBank (by norm_num))⟫;
  pperm ← bRes; frontier ← bFrontier; *frontier ← zero; pprog ← frontier;
  frontier ← frontier + one; ⟪init₃⟫ ]

/-- Reserve and clear the arrays, write the first entry, run the rounds, and write the
length. -/
def program : Code .standard 47 := ram[ ⟪init₁⟫; ⟪init₂⟫; ⟪roundLoop⟫; *res ← len ]

/-- The cells allocated per new point: `gen k` (3), its product with a program of at most `2N`
instructions (`6 N + 7`) and a permutation (`N + 1`). -/
def entryAlloc (N : ℕ) : ℕ := 7 * N + 11

/-- The instruction bound of `newEntry`, for programs of at most `2N` instructions. -/
def newTime (N : ℕ) : ℕ := 49 * N + 100

/-- The cells allocated at the frontier for degree `N`: the record and visited arrays
(`4 N + 1`), the identity and the empty program (`N + 2`), and at most `N` new points. -/
def alloc (N : ℕ) : ℕ := 5 * N + 3 + N * entryAlloc N

/-- The allocation bound in closed form: `7 N² + 16 N + 3`. -/
theorem alloc_eq (N : ℕ) : alloc N = 7 * N * N + 16 * N + 3 := by
  unfold alloc entryAlloc
  ring

/-- The shared invariant of the search, for the input `x` (generators `S`, base point `β`,
frontier `f`) and the list `acc` found so far: the registers, memory below `f`, the record array
at `f + 1` and the visited array at `f + 1 + 3N` representing `acc` (`OrbitRecs`, `OrbitVis`), the
program and permutation blocks in `[f + 1 + 4N, frontier)`, the frontier bound, and the Level-F
facts on `acc`. -/
structure Frame (w : ℕ) (x : Data 47) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (β : Fin N)
    (f : ℕ) (acc : List (Fin N × SLP)) (y : Data 47) : Prop where
  r_pg : y.regs pg = x.regs pg
  r_nn : y.regs nn = N
  r_bp : y.regs bp = (β : ℕ)
  r_res : y.regs res = f
  r_ns : y.regs ns = S.length
  r_pg1 : y.regs pg1 = x.regs pg + 1
  r_R1 : y.regs R1 = f + 1
  r_V : y.regs V = f + 1 + 3 * N
  r_len : y.regs len = acc.length
  r_zero : y.regs zero = 0
  r_one : y.regs one = 1
  mem : ∀ c < f, y.mem c = x.mem c
  recs : OrbitRecs w y.mem (f + 1) (f + 1 + 4 * N) (y.regs frontier) S acc
  vis : OrbitVis y.mem (f + 1 + 3 * N) acc
  fr₁ : f + 1 + 4 * N + N + 2 ≤ y.regs frontier
  fr₂ : y.regs frontier ≤ f + 1 + 4 * N + N + 2 + (acc.length - 1) * entryAlloc N
  inv : OrbitInv S β acc
  ne : acc ≠ []
  refs : ∀ z ∈ acc, SLPRefsLe z.2 z.2.length

/-- A list of distinct points of `Fin N` missing a point has fewer than `N` entries. -/
theorem length_lt_of_not_mem {N : ℕ} {acc : List (Fin N × SLP)} (hnd : (acc.map Prod.fst).Nodup)
    {p : Fin N} (hp : p ∉ acc.map Prod.fst) : acc.length < N := by
  have h := (List.nodup_cons.2 ⟨hp, hnd⟩).length_le_card
  rw [List.length_cons, List.length_map, Fintype.card_fin] at h
  omega


/-- **Appending a point to the frame.** If `z` agrees with `y` on the registers of the frame,
`len` grows by one, the frontier grows by at most `entryAlloc N`, memory below the old frontier is
unchanged except for the new record and the visited mark of the new point `p`, and the program `P`
and its value are at new addresses at or above the old frontier, then `z` satisfies the frame for
`acc ++ [(p, P)]`. -/
theorem frame_snoc {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} {acc : List (Fin N × SLP)} {y z : Data 47} (hy : Frame w x S β f acc y)
    {p : Fin N} {P : SLP} {Pp Pm : ℕ} (hp : p ∉ acc.map Prod.fst)
    (hinv : OrbitInv S β (acc ++ [(p, P)])) (hrefs : SLPRefsLe P P.length)
    (zr : ∀ r ∈ [pg, nn, bp, res, ns, pg1, R1, V, zero, one], z.regs r = y.regs r)
    (zlen : z.regs len = acc.length + 1) (hF₁ : y.regs frontier ≤ z.regs frontier)
    (hF₂ : z.regs frontier ≤ y.regs frontier + entryAlloc N)
    (zmem : ∀ c < y.regs frontier, c ≠ f + 1 + 3 * acc.length →
      c ≠ f + 1 + 3 * acc.length + 1 → c ≠ f + 1 + 3 * acc.length + 2 →
      c ≠ f + 1 + 3 * N + (p : ℕ) → z.mem c = y.mem c)
    (z0 : z.mem (f + 1 + 3 * acc.length) = (p : ℕ))
    (z1 : z.mem (f + 1 + 3 * acc.length + 1) = Pp)
    (z2 : z.mem (f + 1 + 3 * acc.length + 2) = Pm)
    (zv : z.mem (f + 1 + 3 * N + (p : ℕ)) = acc.length + 1)
    (hPp : y.regs frontier ≤ Pp) (hPP : SLPAt z.mem Pp P (z.regs frontier))
    (hPm : y.regs frontier ≤ Pm) (hPM : PermAt w z.mem Pm (SLP.eval S P) (z.regs frontier)) :
    Frame w x S β f (acc ++ [(p, P)]) z := by
  have hlt : acc.length < N := length_lt_of_not_mem hy.inv.1 hp
  have hlen1 : 1 ≤ acc.length := List.length_pos_iff.2 hy.ne
  have hfr₁ := hy.fr₁
  have hfr₂ := hy.fr₂
  have hpN := p.2
  have hK : (acc.length - 1) * entryAlloc N + entryAlloc N = acc.length * entryAlloc N := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hlen1]
  have zreg : ∀ r ∈ [pg, nn, bp, res, ns, pg1, R1, V, zero, one], z.regs r = y.regs r := zr
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at zreg
  obtain ⟨z_pg, z_nn, z_bp, z_res, z_ns, z_pg1, z_R1, z_V, z_zero, z_one⟩ := zreg
  refine ⟨by rw [z_pg, hy.r_pg], by rw [z_nn, hy.r_nn], by rw [z_bp, hy.r_bp],
    by rw [z_res, hy.r_res], by rw [z_ns, hy.r_ns], by rw [z_pg1, hy.r_pg1], by rw [z_R1, hy.r_R1],
    by rw [z_V, hy.r_V], by rw [zlen, List.length_append, List.length_singleton],
    by rw [z_zero, hy.r_zero], by rw [z_one, hy.r_one], fun c hc => ?_, ?_, ?_, by omega, ?_,
    hinv, by simp, fun q hq => ?_⟩
  · rw [zmem c (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hy.mem c hc
  · refine (hy.recs.frame hF₁ (fun c hc₁ hc₂ => zmem c (by omega) (by omega) (by omega)
      (by omega) (by omega)) (fun c hc₁ hc₂ => zmem c hc₂ (by omega) (by omega) (by omega)
      (by omega))).snoc z0 (by rw [z1]; omega) (by rw [z1]; exact hPP) (by rw [z2]; omega)
      (by rw [z2]; exact hPM)
  · exact hy.vis.snoc' hp zv fun c hc₁ hc₂ hc₃ => zmem c (by omega) (by omega) (by omega)
      (by omega) hc₃
  · rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    omega
  · rcases List.mem_append.1 hq with hq | hq
    · exact hy.refs q hq
    · rw [List.mem_singleton] at hq
      subst hq
      exact hrefs

/-- **The record of a new point.** From the frame for `acc` at `y₀`, and a state `y` that agrees
with `y₀` on the registers above the bank other than `frontier`, `u`, `v` and on memory below the
frontier of `y₀`, with the program `P` of the new point `p` at `u` and its value at `v` (both at or
above the frontier of `y₀`), `newRec` reaches the frame for `acc ++ [(p, P)]`. -/
theorem newRec_exec {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} (hfit : Fits w (f + alloc N)) {acc : List (Fin N × SLP)} {y₀ : Data 47}
    (hy₀ : Frame w x S β f acc y₀) {p : Fin N} {P : SLP} (hp : p ∉ acc.map Prod.fst)
    (hinv : OrbitInv S β (acc ++ [(p, P)])) (hrefs : SLPRefsLe P P.length) (y : Data 47)
    {U W F' : ℕ}
    (hreg : ∀ r : Fin 47, 20 ≤ r.val → r ≠ frontier → r ≠ u → r ≠ v → y.regs r = y₀.regs r)
    (hu : y.regs u = U) (hv : y.regs v = W) (hfr : y.regs frontier = F')
    (himg : y.regs img = (p : ℕ)) (hF' : F' ≤ y₀.regs frontier + entryAlloc N)
    (hmem : ∀ c < y₀.regs frontier, y.mem c = y₀.mem c) (hU : y₀.regs frontier ≤ U)
    (hPP : SLPAt y.mem U P F') (hW : y₀.regs frontier ≤ W)
    (hPM : PermAt w y.mem W (SLP.eval S P) F') :
    ∃ z, ExecWithin w newRec y z 11 ∧ Frame w x S β f (acc ++ [(p, P)]) z ∧
      (∀ c, f + 1 ≤ c → c < f + 1 + 3 * acc.length → z.mem c = y₀.mem c) ∧
      ∀ r : Fin 47, 20 ≤ r.val → r ≠ frontier → r ≠ len → r ≠ a → r ≠ u → r ≠ v →
        z.regs r = y₀.regs r := by
  have hlt : acc.length < N := length_lt_of_not_mem hy₀.inv.1 hp
  have hfr₁ := hy₀.fr₁
  have hpN := p.2
  have hD : Fits w (f + 1 + 4 * N) := hfit.of_le (by unfold alloc; omega)
  have hfR : Fits w (f + 1 + 3 * acc.length + 2) := hD.of_le (by omega)
  have hfV : Fits w (f + 1 + 3 * N + (p : ℕ)) := hD.of_le (by omega)
  have hFU : U < F' := by have := hPP.2.1; omega
  have l₁ : y.regs len = acc.length :=
    (hreg len (by decide) (by decide) (by decide) (by decide)).trans hy₀.r_len
  have R₁ : y.regs R1 = f + 1 :=
    (hreg R1 (by decide) (by decide) (by decide) (by decide)).trans hy₀.r_R1
  have V₁ : y.regs V = f + 1 + 3 * N :=
    (hreg V (by decide) (by decide) (by decide) (by decide)).trans hy₀.r_V
  have o₁ : y.regs one = 1 :=
    (hreg one (by decide) (by decide) (by decide) (by decide)).trans hy₀.r_one
  have hD₀ : f + 1 + 3 * acc.length + 2 < f + 1 + 4 * N := by omega
  unfold newRec
  wram_exec [l₁, R₁, V₁, o₁, himg, hu, hv]
  refine ⟨frame_snoc (Pp := U) (Pm := W) hy₀ hp hinv hrefs ?_ (by wram_simp) (by wram_simp; omega)
      (by wram_simp; omega) (fun c hc h₁ h₂ h₃ h₄ => ?_) (by wram_simp) (by wram_simp)
      (by wram_simp) (by wram_simp) hU ?_ hW ?_, fun c hc₁ hc₂ => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · wram_simp
      exact hreg _ (by decide) (by decide) (by decide) (by decide)
  · wram_simp
    exact hmem c hc
  · wram_simp [hfr]
    refine hPP.frame ?_
    intro c hc₁ hc₂
    simp (disch := omega) only [Function.update_of_ne]
  · wram_simp [hfr]
    refine hPM.frame ?_
    intro c hc₁ hc₂
    simp (disch := omega) only [Function.update_of_ne]
  · wram_simp
    exact hmem c (by omega)
  · wram_simp
    exact hreg r hr h₁ h₄ h₅

/-- **A new point.** From the frame for `acc`, with the entry `xe ∈ acc` (program of at most `2N`
instructions, at `pprog`, its value at `pperm`), the generator index `k < |S|` in `si`, the address
of `S[k]` in `gp` and the image `S[k] xe.1 ∉ acc` in `img`, `newEntry` reaches the frame for
`acc ++ [(S[k] xe.1, mul (gen k) xe.2)]` within `newTime N` instructions. The old record cells and
the registers above the bank other than `frontier`, `len`, `a`, `u`, `v` are unchanged. -/
theorem newEntry_exec {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} (hS : PermListAt w x.mem (x.regs pg) S f) (hfit : Fits w (f + alloc N))
    {acc : List (Fin N × SLP)} (y : Data 47) (hy : Frame w x S β f acc y)
    {xe : Fin N × SLP} (hxe : xe ∈ acc) (hxl : xe.2.length ≤ 2 * N) {k : ℕ}
    (hk : k < S.length) (hsi : y.regs si = k) (hgp : y.regs gp = x.mem (x.regs pg + 1 + k))
    (hpp : SLPAt y.mem (y.regs pprog) xe.2 (y.regs frontier))
    (hpm : PermAt w y.mem (y.regs pperm) (SLP.eval S xe.2) (y.regs frontier))
    (himg : y.regs img = ((S.getD k 1) xe.1 : ℕ))
    (hnew : (S.getD k 1) xe.1 ∉ acc.map Prod.fst) :
    ∃ z, ExecWithin w newEntry y z (newTime N) ∧
      Frame w x S β f (acc ++ [((S.getD k 1) xe.1, SLP.mul (SLP.gen k) xe.2)]) z ∧
      (∀ c, f + 1 ≤ c → c < f + 1 + 3 * acc.length → z.mem c = y.mem c) ∧
      ∀ r : Fin 47, 20 ≤ r.val → r ≠ frontier → r ≠ len → r ≠ a → r ≠ u → r ≠ v →
        z.regs r = y.regs r := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hpp hpm
  have hfr₁ := hy.fr₁
  have hfr₂ := hy.fr₂
  rw [hF] at hfr₁ hfr₂
  have hlt : acc.length < N := length_lt_of_not_mem hy.inv.1 hnew
  have hlen1 : 1 ≤ acc.length := List.length_pos_iff.2 hy.ne
  have hK : (acc.length - 1) * entryAlloc N + entryAlloc N ≤ N * entryAlloc N := by
    have e : (acc.length - 1) * entryAlloc N + entryAlloc N = acc.length * entryAlloc N := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hlen1]
    rw [e]
    exact Nat.mul_le_mul_right _ hlt.le
  have hfK : Fits w (F + entryAlloc N) := hfit.of_le (by unfold alloc; omega)
  have hEK : entryAlloc N = 7 * N + 11 := rfl
  have hD : Fits w (f + 1 + 4 * N) := hfit.of_le (by unfold alloc; omega)
  have hmemS := hS.2.2 k hk
  have hSf := hS.1
  -- the generator `S[k]`, below `f`
  have hσ : PermAt w y.mem (x.mem (x.regs pg + 1 + k)) S[k] f := hmemS.mono_mem hy.mem
  have hgetD : S.getD k 1 = S[k] := List.getD_eq_getElem _ _ hk
  have hxinv := hy.inv.2 xe hxe
  have hxrefs := hy.refs xe hxe
  unfold newEntry
  wram_exec [hsi, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bFrontier = F := by subst hy₁; wram_simp
  have e₂ : y₁.regs bGi = k := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 47, 20 ≤ r.val → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ bGi := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFrontier := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  wram_call (SLPGenW.exec (y₁.comap (natBank (k := 20) (n := 47) (by norm_num))) (f := F)
      (i := k) e₁ e₂ (hfK.of_le (by unfold SLPGenW.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₂' : SLPAt y₂.mem F (SLP.gen k) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + 3 := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 3 ≤ F₂ := by have := hP₂'.2.1; simp [slpWords_gen] at this; omega
  have g₂ : ∀ r : Fin 47, 20 ≤ r.val → y₂.regs r = y.regs r := fun r hr =>
    (hout₂ r (natBank_ne _ hr)).trans (g₁ r hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have p₂ : y₂.regs pprog = y.regs pprog := g₂ pprog (by decide)
  wram_exec [r₂, hF₂, p₂]
  refine WP.name fun y₃ hy₃ => ?_
  have e₃ : y₃.regs bFrontier = F₂ := by subst hy₃; wram_simp
  have e₄ : y₃.regs bPa = F := by subst hy₃; wram_simp
  have e₅ : y₃.regs bPb = y.regs pprog := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 47, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFrontier := fun h => by subst h; simp at hr
    rw [← g₂ r hr]
    subst hy₃
    wram_simp
  have hpp₃ : SLPAt y₃.mem (y₃.regs bPb) xe.2 F₂ := by
    rw [e₅, em₃]
    exact (hpp.frame fun c _ hc => m₂ c hc).mono (by omega)
  have hmulA : SLPMulW.alloc (SLP.gen k).length xe.2.length ≤ 6 * N + 7 := by
    unfold SLPMulW.alloc
    simp only [SLP.length_gen]
    omega
  wram_call (SLPMulW.exec (y₃.comap (natBank (k := 20) (n := 47) (by norm_num))) (f := F₂)
      (p := SLP.gen k) (q := xe.2) e₃
      (by rw [Data.comap_regs, Data.comap_mem]; exact e₄ ▸ em₃ ▸ hP₂')
      hpp₃ ((slpRefsLe_gen k).mono (Nat.zero_le _)) hxrefs
      (hfK.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₄' : SLPAt y₄.mem F₂ (SLP.mul (SLP.gen k) xe.2) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + SLPMulW.alloc (SLP.gen k).length xe.2.length := by
    rw [← hF₄]; exact hhi₄
  have hlo₄ : F₂ < F₄ := by have := hP₄'.2.1; omega
  have g₄ : ∀ r : Fin 47, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₄.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₄ r (natBank_ne _ hr)).trans (g₃ r hr h₁ h₂)
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have p₄ : y₄.regs pperm = y.regs pperm := g₄ pperm (by decide) (by decide) (by decide)
  have q₄ : y₄.regs gp = x.mem (x.regs pg + 1 + k) :=
    (g₄ gp (by decide) (by decide) (by decide)).trans hgp
  wram_exec [r₄, hF₄, p₄, q₄]
  refine WP.name fun y₅ hy₅ => ?_
  have e₆ : y₅.regs bFrontier = F₄ := by subst hy₅; wram_simp
  have e₇ : y₅.regs bPa = x.mem (x.regs pg + 1 + k) := by subst hy₅; wram_simp
  have e₈ : y₅.regs bPb = y.regs pperm := by subst hy₅; wram_simp
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have g₅ : ∀ r : Fin 47, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₅.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFrontier := fun h => by subst h; simp at hr
    rw [← g₄ r hr h₁ h₂]
    subst hy₅
    wram_simp
  have u₅ : y₅.regs u = F₂ := by subst hy₅; wram_simp
  have m₅F : ∀ c < F, y₅.mem c = y.mem c := fun c hc => by
    rw [em₅, m₄ c (by omega), m₂ c hc]
  have hσ₅ : PermAt w y₅.mem (y₅.regs bPa) S[k] F₄ := by
    rw [e₇]
    exact (hσ.mono_mem fun c hc => m₅F c (by omega)).mono (by omega)
  have hτ₅ : PermAt w y₅.mem (y₅.regs bPb) (SLP.eval S xe.2) F₄ := by
    rw [e₈]
    exact (hpm.mono_mem m₅F).mono (by omega)
  wram_call (PermMul.exec (y₅.comap (natBank (k := 12) (n := 47) (by norm_num))) (f := F₄)
      (σ := S[k]) (τ := SLP.eval S xe.2) e₆ hσ₅ hτ₅
      (hfK.of_le (by unfold PermMul.alloc; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  have r₆ : y₆.regs bRes = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₆' : PermAt w y₆.mem F₄ (S[k] * SLP.eval S xe.2) F₆ := by rw [← hF₆]; exact hP₆
  have hhi₆' : F₆ ≤ F₄ + PermMul.alloc N := by rw [← hF₆]; exact hhi₆
  have hlo₆ : F₄ < F₆ := by have := hP₆'.1; omega
  have g₆ : ∀ r : Fin 47, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₆.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₆ r (natBank_ne _ (by omega))).trans (g₅ r hr h₁ h₂)
  have m₆ : ∀ c < F₄, y₆.mem c = y₄.mem c := fun c hc => by rw [hmem₆ c hc, em₅]
  have m₆F : ∀ c < F, y₆.mem c = y.mem c := fun c hc => by
    rw [m₆ c (by omega), m₄ c (by omega), m₂ c hc]
  have u₆ : y₆.regs u = F₂ := by
    rw [hout₆ u (natBank_ne _ (by decide)), u₅]
  have l₆ : y₆.regs len = acc.length := (g₆ len (by decide) (by decide) (by decide)).trans hy.r_len
  have R₆ : y₆.regs R1 = f + 1 := (g₆ R1 (by decide) (by decide) (by decide)).trans hy.r_R1
  have V₆ : y₆.regs V = f + 1 + 3 * N := (g₆ V (by decide) (by decide) (by decide)).trans hy.r_V
  have i₆ : y₆.regs img = ((S.getD k 1) xe.1 : ℕ) :=
    (g₆ img (by decide) (by decide) (by decide)).trans himg
  have o₆ : y₆.regs one = 1 := (g₆ one (by decide) (by decide) (by decide)).trans hy.r_one
  have himgN : ((S.getD k 1) xe.1 : ℕ) < N := ((S.getD k 1) xe.1).2
  have hfR : Fits w (f + 1 + 3 * acc.length + 2) := hD.of_le (by omega)
  have hfV : Fits w (f + 1 + 3 * N + ((S.getD k 1) xe.1 : ℕ)) := hD.of_le (by omega)
  have hmulP : SLP.eval S (SLP.mul (SLP.gen k) xe.2) = S[k] * SLP.eval S xe.2 := by
    rw [SLP.eval_mul, SLP.eval_gen, hgetD]
  have hstep : orbitStep S acc (xe, k) =
      acc ++ [((S.getD k 1) xe.1, SLP.mul (SLP.gen k) xe.2)] := by
    unfold orbitStep
    exact ite_eq_right hnew
  have hinv' := orbitInv_orbitStep (t := (xe, k)) hy.inv hxinv
  rw [hstep] at hinv'
  have hrefs' : SLPRefsLe (SLP.mul (SLP.gen k) xe.2) (SLP.mul (SLP.gen k) xe.2).length :=
    slpRefsLe_mul ((slpRefsLe_gen k).mono (Nat.zero_le _)) hxrefs
  wram_exec [r₆, hF₆]
  refine WP.name fun y₇ hy₇ => ?_
  have hreg₇ : ∀ r : Fin 47, 20 ≤ r.val → r ≠ frontier → r ≠ u → r ≠ v →
      y₇.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    rw [← g₆ r hr h₂ h₁]
    subst hy₇
    wram_simp
  wram_call (newRec_exec hfit hy hnew hinv' hrefs' y₇ (U := F₂) (W := F₄) (F' := F₆) hreg₇
      (by subst hy₇; wram_simp [u₆]) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
      (by rw [hreg₇ img (by decide) (by decide) (by decide) (by decide)]; exact himg)
      (by rw [hF]; unfold entryAlloc PermMul.alloc at *; omega)
      (fun c hc => by subst hy₇; wram_simp; exact m₆F c (by omega)) (by omega)
      (by subst hy₇; wram_simp
          exact (hP₄'.frame fun c hc₁ hc₂ => m₆ c hc₂).mono (by omega))
      (by omega)
      (by subst hy₇; wram_simp; rw [hmulP]; exact hP₆'))
    with z ⟨hzF, hzrec, hzreg⟩
  have htime : SLPMulW.time (SLP.gen k).length xe.2.length = 20 * (1 + xe.2.length) + 35 := by
    unfold SLPMulW.time; simp only [SLP.length_gen]
  exact ⟨by unfold newTime PermMul.time SLPGenW.time; rw [htime]; omega, hzF, hzrec,
    fun r hr h₁ h₂ h₃ h₄ h₅ => hzreg r hr h₁ h₂ h₃ h₄ h₅⟩

/-- The frame depends only on memory and on its registers. -/
theorem Frame.of_regs {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} {acc : List (Fin N × SLP)} {y z : Data 47} (hy : Frame w x S β f acc y)
    (hm : z.mem = y.mem)
    (hr : ∀ r ∈ [pg, nn, bp, res, ns, pg1, R1, V, len, zero, one, frontier],
      z.regs r = y.regs r) : Frame w x S β f acc z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨z_pg, z_nn, z_bp, z_res, z_ns, z_pg1, z_R1, z_V, z_len, z_zero, z_one, z_fr⟩ := hr
  exact ⟨by rw [z_pg, hy.r_pg], by rw [z_nn, hy.r_nn], by rw [z_bp, hy.r_bp],
    by rw [z_res, hy.r_res], by rw [z_ns, hy.r_ns], by rw [z_pg1, hy.r_pg1],
    by rw [z_R1, hy.r_R1], by rw [z_V, hy.r_V], by rw [z_len, hy.r_len],
    by rw [z_zero, hy.r_zero], by rw [z_one, hy.r_one], by rw [hm]; exact hy.mem,
    by rw [hm, z_fr]; exact hy.recs, by rw [hm]; exact hy.vis, by rw [z_fr]; exact hy.fr₁,
    by rw [z_fr]; exact hy.fr₂, hy.inv, hy.ne, hy.refs⟩

/-- The list after the first `j` tasks of the entry `xe`, from `acc₀`. -/
def curAcc {N : ℕ} (S : List (Equiv.Perm (Fin N))) (acc₀ : List (Fin N × SLP))
    (xe : Fin N × SLP) (j : ℕ) : List (Fin N × SLP) :=
  ((orbitEntryTasks S xe).take j).foldl (orbitStep S) acc₀

/-- One more task. -/
theorem curAcc_succ {N : ℕ} (S : List (Equiv.Perm (Fin N))) (acc₀ : List (Fin N × SLP))
    (xe : Fin N × SLP) {j : ℕ} (hj : j < S.length) :
    curAcc S acc₀ xe (j + 1) = orbitStep S (curAcc S acc₀ xe j) (xe, j) := by
  have hlen : j < (orbitEntryTasks S xe).length := by simp [orbitEntryTasks, hj]
  unfold curAcc
  rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 1
  simp [orbitEntryTasks]

/-- All tasks of an entry. -/
theorem curAcc_length {N : ℕ} (S : List (Equiv.Perm (Fin N))) (acc₀ : List (Fin N × SLP))
    (xe : Fin N × SLP) : curAcc S acc₀ xe S.length = orbitEntryStep S acc₀ xe := by
  unfold curAcc orbitEntryStep
  rw [List.take_of_length_le (by simp [orbitEntryTasks])]

/-- The tasks only append. -/
theorem curAcc_eq_append {N : ℕ} (S : List (Equiv.Perm (Fin N))) (acc₀ : List (Fin N × SLP))
    (xe : Fin N × SLP) (j : ℕ) : ∃ l, curAcc S acc₀ xe j = acc₀ ++ l :=
  foldl_eq_append _ (orbitStep_eq_append S) _ _

/-- The invariant of the task loop of the entry `xe` with index `e` of `acc₀`, after `j` tasks:
the frame for `curAcc S acc₀ xe j`, the entry and its record in `pt`, `pprog`, `pperm`. -/
def GenInv (w : ℕ) (x : Data 47) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (β : Fin N) (f : ℕ)
    (acc₀ : List (Fin N × SLP)) (e : ℕ) (xe : Fin N × SLP) (j : ℕ) (y : Data 47) : Prop :=
  Frame w x S β f (curAcc S acc₀ xe j) y ∧ acc₀[e]? = some xe ∧ xe.2.length ≤ 2 * N ∧
    y.regs pt = (xe.1 : ℕ) ∧ y.mem (f + 1 + 3 * e + 1) = y.regs pprog ∧
    y.mem (f + 1 + 3 * e + 2) = y.regs pperm

/-- The instruction bound of one task. -/
def taskTime (N : ℕ) : ℕ := newTime N + 9

/-- **One task.** The task `(xe, j)` for `j < |S|`: the frame moves from the list after `j`
tasks to the list after `j + 1` tasks, within `taskTime N` instructions. -/
theorem genBody_step {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} (hS : PermListAt w x.mem (x.regs pg) S f) (hfit : Fits w (f + alloc N))
    {acc₀ : List (Fin N × SLP)} {e : ℕ} {xe : Fin N × SLP} (y : Data 47)
    (hy : GenInv w x S β f acc₀ e xe (y.regs si) y) (hlt : y.regs si < S.length) :
    ∃ z, ExecWithin w genBody y z (taskTime N) ∧ GenInv w x S β f acc₀ e xe (y.regs si + 1) z ∧
      z.regs si = y.regs si + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs si = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hF, hxe, hxl, hpt, hpp, hpm⟩ := hy
  unfold GenInv
  rw [curAcc_succ S acc₀ xe hlt]
  set acc := curAcc S acc₀ xe j with hacc
  obtain ⟨l, hl⟩ := curAcc_eq_append S acc₀ xe j
  rw [← hacc] at hl
  have he : e < acc₀.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hxe
    cases hxe
  have hxe' : acc₀[e] = xe := by rw [List.getElem?_eq_getElem he] at hxe; exact Option.some.inj hxe
  have heacc : e < acc.length := by rw [hl, List.length_append]; omega
  have hacce : acc[e] = xe := by
    rw [← hxe']
    simp only [hl]
    exact List.getElem_append_left he
  have hxmem : xe ∈ acc := by rw [← hacce]; exact List.getElem_mem heacc
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := hF.recs e heacc
  rw [hacce] at hr0 hr2 hr4
  have hSf := hS.1
  have hσ := hS.2.2 j hlt
  have hσf := hσ.1
  have hgetD : S.getD j 1 = S[j] := List.getD_eq_getElem _ _ hlt
  have hGj : y.mem (x.regs pg + 1 + j) = x.mem (x.regs pg + 1 + j) := hF.mem _ (by omega)
  have himg : y.mem (x.mem (x.regs pg + 1 + j) + 1 + (xe.1 : ℕ)) = ((S[j] xe.1 : Fin N) : ℕ) := by
    rw [hF.mem _ (by have := xe.1.2; omega)]
    exact hσ.2.2 xe.1
  have hD : Fits w (f + 1 + 4 * N) := hfit.of_le (by unfold alloc; omega)
  have hfG : Fits w (x.mem (x.regs pg + 1 + j) + 1 + (xe.1 : ℕ)) :=
    hfit.of_le (by have := xe.1.2; omega)
  have hfpg : Fits w (x.regs pg + 1 + j) := hfit.of_le (by omega)
  have hfimg : Fits w (f + 1 + 3 * N + ((S[j] xe.1 : Fin N) : ℕ)) :=
    hD.of_le (by have := (S[j] xe.1).2; omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  have hpg1 := hF.r_pg1
  have hV := hF.r_V
  have hone := hF.r_one
  have hzero := hF.r_zero
  by_cases hin : (S.getD j 1) xe.1 ∈ acc.map Prod.fst
  · -- the image is listed: nothing changes
    have hvis : y.mem (f + 1 + 3 * N + ((S[j] xe.1 : Fin N) : ℕ)) ≠ 0 := by
      have := hF.vis.ne_zero_of_mem hin
      rwa [hgetD] at this
    have hstep : orbitStep S acc (xe, j) = acc := by
      unfold orbitStep
      exact ite_eq_left hin
    rw [hstep]
    unfold genBody
    wram_exec [hj, hpg1, hGj, hone, hpt, himg, hV, hzero]
    refine ⟨by unfold taskTime newTime; omega, ⟨Frame.of_regs hF (by wram_simp) ?_, hxe, hxl,
      by wram_simp [hpt], by wram_simp [hpp], by wram_simp [hpm]⟩, by wram_simp⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      wram_simp
  · -- a new point
    have hvis : y.mem (f + 1 + 3 * N + ((S[j] xe.1 : Fin N) : ℕ)) = 0 := by
      have := hF.vis.2 _ hin
      rwa [hgetD] at this
    have hstep : orbitStep S acc (xe, j) =
        acc ++ [((S.getD j 1) xe.1, SLP.mul (SLP.gen j) xe.2)] := by
      unfold orbitStep
      exact ite_eq_right hin
    rw [hstep]
    unfold genBody
    wram_exec [hj, hpg1, hGj, hone, hpt, himg, hV, hzero, hvis]
    refine WP.name fun y₁ hy₁ => ?_
    have hF₁ : Frame w x S β f acc y₁ := Frame.of_regs hF (by subst hy₁; wram_simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hy₁
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        wram_simp)
    have em₁ : y₁.mem = y.mem := by subst hy₁; wram_simp
    have pp₁ : y₁.regs pprog = y.regs pprog := by subst hy₁; wram_simp
    have pm₁ : y₁.regs pperm = y.regs pperm := by subst hy₁; wram_simp
    have pt₁ : y₁.regs pt = (xe.1 : ℕ) := by subst hy₁; wram_simp [hpt]
    have fr₁ : y₁.regs frontier = y.regs frontier := by subst hy₁; wram_simp
    obtain ⟨z₁, hz₁, hF₂, hrec₂, hreg₂⟩ := newEntry_exec hS hfit y₁ hF₁ hxmem hxl hlt
      (by subst hy₁; wram_simp [hj]) (by subst hy₁; wram_simp)
      (by rw [em₁, pp₁, ← hpp, fr₁]; exact hr2) (by rw [em₁, pm₁, ← hpm, fr₁]; exact hr4)
      (by subst hy₁; wram_simp [hgetD]) hin
    refine WP.of_execWithin hz₁ ?_
    have pt₂ : z₁.regs pt = (xe.1 : ℕ) := by
      rw [hreg₂ pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), pt₁]
    have pp₂ : z₁.regs pprog = y.regs pprog := by
      rw [hreg₂ pprog (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        pp₁]
    have pm₂ : z₁.regs pperm = y.regs pperm := by
      rw [hreg₂ pperm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        pm₁]
    have mp₂ : z₁.mem (f + 1 + 3 * e + 1) = y.mem (f + 1 + 3 * e + 1) := by
      rw [hrec₂ _ (by omega) (by omega), em₁]
    have mm₂ : z₁.mem (f + 1 + 3 * e + 2) = y.mem (f + 1 + 3 * e + 2) := by
      rw [hrec₂ _ (by omega) (by omega), em₁]
    have si₂ : z₁.regs si = j := by
      rw [hreg₂ si (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      subst hy₁; wram_simp [hj]
    have one₂ : z₁.regs one = 1 := hF₂.r_one
    wram_exec [si₂, one₂]
    refine ⟨by unfold taskTime; omega, ⟨Frame.of_regs hF₂ (by wram_simp) ?_, hxe, hxl,
      by wram_simp [pt₂], by wram_simp [mp₂, pp₂, hpp], by wram_simp [mm₂, pm₂, hpm]⟩,
      by wram_simp⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      wram_simp


/-- The list of a round after its entries `p₀, …, e - 1` (those of `L` from `p₀` on). -/
def roundAcc {N : ℕ} (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) (p₀ e : ℕ) :
    List (Fin N × SLP) :=
  ((L.drop p₀).take (e - p₀)).foldl (orbitEntryStep S) L

/-- One more entry. -/
theorem roundAcc_succ {N : ℕ} (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP))
    {p₀ e : ℕ} (hp : p₀ ≤ e) (he : e < L.length) :
    roundAcc S L p₀ (e + 1) = orbitEntryStep S (roundAcc S L p₀ e) L[e] := by
  have hlen : e - p₀ < (L.drop p₀).length := by rw [List.length_drop]; omega
  unfold roundAcc
  rw [show e + 1 - p₀ = e - p₀ + 1 by omega, List.take_succ_eq_append_getElem hlen,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_drop]
  congr 2
  omega

/-- The entries of a round only append. -/
theorem roundAcc_eq_append {N : ℕ} (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP))
    (p₀ e : ℕ) : ∃ l, roundAcc S L p₀ e = L ++ l :=
  foldl_orbitEntryStep_eq_append S _ L

/-- The invariant of the entry loop of a round with list `L` whose entries before `p₀` are
closed, after the entries before `e`. -/
def EntInv (w : ℕ) (x : Data 47) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (β : Fin N) (f : ℕ)
    (L : List (Fin N × SLP)) (p₀ e : ℕ) (y : Data 47) : Prop :=
  Frame w x S β f (roundAcc S L p₀ e) y ∧ p₀ ≤ e ∧ (∀ z ∈ L, z.2.length ≤ 2 * N) ∧
    y.regs start = L.length

/-- The instruction bound of one entry with `s` generators. -/
def entryTime (N s : ℕ) : ℕ := s * (taskTime N + 2) + 12

/-- The task loop does not write the registers of the rounds. -/
theorem genLoop_preserves : genLoop.Preserves ei ∧ genLoop.Preserves start ∧
    genLoop.Preserves prev ∧ genLoop.Preserves fuel ∧ genLoop.Preserves go := by
  decide

/-- **One entry.** -/
theorem entryBody_step {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} (hS : PermListAt w x.mem (x.regs pg) S f) (hfit : Fits w (f + alloc N))
    {L : List (Fin N × SLP)} {p₀ : ℕ} (y : Data 47) (hy : EntInv w x S β f L p₀ (y.regs ei) y)
    (hlt : y.regs ei < L.length) :
    ∃ z, ExecWithin w entryBody y z (entryTime N S.length) ∧
      EntInv w x S β f L p₀ (y.regs ei + 1) z ∧ z.regs ei = y.regs ei + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ei = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hF, hpe, hLb, hst⟩ := hy
  set acc := roundAcc S L p₀ e with hacc
  obtain ⟨l, hl⟩ := roundAcc_eq_append S L p₀ e
  rw [← hacc] at hl
  have heacc : e < acc.length := by rw [hl, List.length_append]; omega
  have hacce : acc[e] = L[e] := by
    simp only [hl]
    exact List.getElem_append_left hlt
  obtain ⟨hr0, -, -, -, -⟩ := hF.recs e heacc
  rw [hacce] at hr0
  have hD : Fits w (f + 1 + 4 * N) := hfit.of_le (by unfold alloc; omega)
  have hlenN : acc.length ≤ N := by
    have := hF.inv.1.length_le_card
    rwa [List.length_map, Fintype.card_fin] at this
  have hfa : Fits w (f + 1 + 3 * e + 2) := hD.of_le (by omega)
  have hR1 := hF.r_R1
  have hone := hF.r_one
  have h3e : f + 1 + (e + e + e) = f + 1 + 3 * e := by omega
  have hr0' : y.mem (f + 1 + (e + e + e)) = (L[e].1 : ℕ) := by rw [h3e]; exact hr0
  unfold entryBody
  wram_exec [he, hR1, hone, hr0']
  refine WP.name fun y₁ hy₁ => ?_
  have hsi₁ : y₁.regs si = 0 := by subst hy₁; wram_simp
  have hP : GenInv w x S β f acc e L[e] (y₁.regs si) y₁ := by
    rw [hsi₁]
    refine ⟨Frame.of_regs hF (by subst hy₁; wram_simp) ?_, ?_, hLb _ (List.getElem_mem hlt),
      by subst hy₁; wram_simp, by subst hy₁; wram_simp; rw [h3e],
      by subst hy₁; wram_simp; rw [h3e]⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hy₁
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        wram_simp
    · rw [List.getElem?_eq_getElem heacc, hacce]
  obtain ⟨z, hz, ⟨hzF, -, -, -, -, -⟩, -⟩ :=
    ExecWithin.loop_count (index := si) (limit := ns) (body := genBody)
      (GenInv w x S β f acc e L[e]) (fun y hy => hy.1.r_ns) (genBody_step hS hfit)
      (by rw [hsi₁]; exact Nat.zero_le _) hP
  have hz_ei : z.regs ei = y₁.regs ei := hz.regs_eq genLoop_preserves.1
  have hz_st : z.regs start = y₁.regs start := hz.regs_eq genLoop_preserves.2.1
  rw [hsi₁, Nat.sub_zero] at hz
  rw [curAcc_length] at hzF
  refine WP.of_execWithin hz ?_
  have ei₁ : z.regs ei = e := by rw [hz_ei]; subst hy₁; wram_simp [he]
  have one₁ : z.regs one = 1 := hzF.r_one
  wram_exec [ei₁, one₁]
  refine ⟨by unfold entryTime; omega, ⟨?_, by omega, hLb, ?_⟩, by wram_simp⟩
  · rw [roundAcc_succ S L hpe hlt, ← hacc]
    refine Frame.of_regs hzF (by wram_simp) ?_
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      wram_simp
  · wram_simp
    rw [hz_st]
    subst hy₁
    wram_simp [hst]


/-- The invariant of the rounds: the frame for the list `acc` found so far; while `go = 1`, the
orbit list is `orbitIter S fuel acc`, the programs are short and the entries before `prev` are
closed; once `go = 0`, the orbit list is `acc`. -/
def RoundInv (w : ℕ) (x : Data 47) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (β : Fin N) (f : ℕ)
    (y : Data 47) : Prop :=
  ∃ acc : List (Fin N × SLP), Frame w x S β f acc y ∧ y.regs prev ≤ acc.length ∧
    y.regs fuel ≤ N ∧
    ((y.regs go = 1 ∧ 1 ≤ y.regs fuel ∧ orbitTransversal S β = orbitIter S (y.regs fuel) acc ∧
        (∀ z ∈ acc, z.2.length ≤ 2 * (N - y.regs fuel)) ∧
        ∀ z ∈ acc.take (y.regs prev), OrbitEntryClosed S acc z) ∨
      (y.regs go = 0 ∧ orbitTransversal S β = acc))

/-- The potential of the rounds: `14` per remaining round and one entry cost per entry not yet
processed. -/
def potential (N s : ℕ) (y : Data 47) : ℕ :=
  y.regs fuel * 14 + (N - y.regs prev) * (entryTime N s + 2)

/-- The entry loop does not write the fuel and the flag. -/
theorem entryLoop_preserves : entryLoop.Preserves prev ∧ entryLoop.Preserves fuel ∧
    entryLoop.Preserves go ∧ entryLoop.Preserves start := by
  decide

/-- **One round.** -/
theorem roundBody_step {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} (hS : PermListAt w x.mem (x.regs pg) S f) (hfit : Fits w (f + alloc N))
    (y : Data 47) (hy : RoundInv w x S β f y) (hc : (Cond.eq go one).Holds y) :
    ∃ y' T, ExecWithin w roundBody y y' T ∧ RoundInv w x S β f y' ∧
      T + 2 + potential N S.length y' ≤ potential N S.length y := by
  obtain ⟨L, hF, hprev, hfuel, hcase⟩ := hy
  have hgo : y.regs go = 1 := by
    have := hc
    simp only [Cond.holds_eq] at this
    rw [this, hF.r_one]
  rcases hcase with ⟨-, hn1, hT, hLb, hcl⟩ | ⟨hg0, -⟩
  swap
  · rw [hgo] at hg0
    cases hg0
  obtain ⟨n, hn⟩ : ∃ n, y.regs fuel = n := ⟨_, rfl⟩
  obtain ⟨p₀, hp₀⟩ : ∃ p, y.regs prev = p := ⟨_, rfl⟩
  rw [hn] at hn1 hT hLb hfuel
  rw [hp₀] at hcl hprev
  have hLN : L.length ≤ N := by
    have := hF.inv.1.length_le_card
    rwa [List.length_map, Fintype.card_fin] at this
  have hlen := hF.r_len
  unfold roundBody
  wram_exec [hlen, hp₀]
  refine WP.name fun y₁ hy₁ => ?_
  have hP : EntInv w x S β f L p₀ (y₁.regs ei) y₁ := by
    have hei : y₁.regs ei = p₀ := by subst hy₁; wram_simp
    rw [hei]
    refine ⟨?_, le_rfl, fun z hz => (hLb z hz).trans (by omega), by subst hy₁; wram_simp⟩
    have hr : roundAcc S L p₀ p₀ = L := by simp [roundAcc]
    rw [hr]
    refine Frame.of_regs hF (by subst hy₁; wram_simp) ?_
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hy₁
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      wram_simp
  have hei₁ : y₁.regs ei = p₀ := by subst hy₁; wram_simp
  obtain ⟨z, hz, ⟨hzF, -, -, hzst⟩, -⟩ :=
    ExecWithin.loop_count (index := ei) (limit := start) (body := entryBody)
      (EntInv w x S β f L p₀) (fun y hy => hy.2.2.2) (entryBody_step hS hfit)
      (by rw [hei₁]; exact hprev) hP
  rw [hei₁] at hz
  have hround : roundAcc S L p₀ L.length = orbitRound S L := by
    rw [orbitRound_eq_drop hcl]
    unfold roundAcc
    rw [List.take_of_length_le (by rw [List.length_drop])]
  rw [hround] at hzF
  refine WP.of_execWithin hz ?_
  have hzpres := entryLoop_preserves
  have z_prev : z.regs prev = p₀ := by
    rw [hz.regs_eq hzpres.1]; subst hy₁; wram_simp [hp₀]
  have z_fuel : z.regs fuel = n := by
    rw [hz.regs_eq hzpres.2.1]; subst hy₁; wram_simp [hn]
  have z_go : z.regs go = 1 := by
    rw [hz.regs_eq hzpres.2.2.1]; subst hy₁; wram_simp [hgo]
  have z_len := hzF.r_len
  have z_zero := hzF.r_zero
  have z_one := hzF.r_one
  obtain ⟨l', hl'⟩ := orbitRound_eq_append S L
  have hL'N : (orbitRound S L).length ≤ N := by
    have := hzF.inv.1.length_le_card
    rwa [List.length_map, Fintype.card_fin] at this
  have hsplit : (N - p₀) * (entryTime N S.length + 2) =
      (N - L.length) * (entryTime N S.length + 2) +
        (L.length - p₀) * (entryTime N S.length + 2) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hfr : Fits w N := hfit.of_le (by unfold alloc; omega)
  have hfn : Fits w n := hfr.of_le hfuel
  have hcl' : ∀ z ∈ (orbitRound S L).take L.length, OrbitEntryClosed S (orbitRound S L) z := by
    intro z hz
    rw [hl', List.take_left] at hz
    exact closed_orbitRound S L z hz
  have hLle : L.length ≤ (orbitRound S L).length := by rw [hl', List.length_append]; omega
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  by_cases hL : (orbitRound S L).length = L.length
  · have hLL : orbitRound S L = L := by
      have hlen' := congrArg List.length hl'
      rw [List.length_append, hL] at hlen'
      have hl0 : l' = [] := List.length_eq_zero_iff.1 (by omega)
      rw [hl', hl0, List.append_nil]
    have hT' : orbitTransversal S β = orbitRound S L := by
      rw [hT, orbitIter, ite_eq_left hL, hLL]
    wram_exec [z_len, hzst, hL, z_zero, z_fuel, z_one]
    all_goals
      refine ⟨⟨orbitRound S L, Frame.of_regs hzF (by wram_simp) ?_, by wram_simp; omega,
        by wram_simp; omega, Or.inr ⟨by wram_simp, hT'⟩⟩, ?_⟩
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          wram_simp
      · unfold potential
        wram_simp [hn, hp₀]
        omega
  · have hT' : orbitTransversal S β = orbitIter S n' (orbitRound S L) := by
      rw [hT, orbitIter, ite_eq_right hL]
    have hLb' : ∀ z ∈ orbitRound S L, z.2.length ≤ 2 * (N - n') := by
      have := orbitRound_length (S := S) (L := L) (c := 2 * (N - (n' + 1))) hLb
      intro z hz
      have := this z hz
      omega
    by_cases hn0 : n' = 0
    · subst hn0
      wram_exec [z_len, hzst, hL, z_zero, z_fuel, z_one]
      refine ⟨⟨orbitRound S L, Frame.of_regs hzF (by wram_simp) ?_, by wram_simp; omega,
        by wram_simp; omega, Or.inr ⟨by wram_simp, by rw [hT']; rfl⟩⟩, ?_⟩
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          wram_simp
      · unfold potential
        wram_simp [hn, hp₀]
        omega
    · wram_exec [z_len, hzst, hL, z_zero, z_fuel, z_one, z_go, hn0]
      refine ⟨⟨orbitRound S L, Frame.of_regs hzF (by wram_simp) ?_, by wram_simp; omega,
        by wram_simp; omega, Or.inl ⟨by wram_simp, by wram_simp; omega, by wram_simp; exact hT',
        by wram_simp; exact hLb', by wram_simp; exact hcl'⟩⟩, ?_⟩
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          wram_simp
      · unfold potential
        wram_simp [hn, hp₀]
        omega


/-- The instruction bound for degree `N` and `s` generators:
`N s (49 N + 111) + 38 N + 42`. -/
def time (N s : ℕ) : ℕ := N * s * (49 * N + 111) + 38 * N + 42

/-- The invariant of the loop clearing the visited array at `V0`, after `j` cells. -/
def VisInv (V0 N : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 47) : Prop :=
  y.regs V = V0 ∧ y.regs nn = N ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
    (∀ p < j, y.mem (V0 + p) = 0) ∧ ∀ c, ¬(V0 ≤ c ∧ c < V0 + j) → y.mem c = m₀ c

/-- One cell of the visited array cleared. -/
theorem vis_step {w V0 N : ℕ} {m₀ : ℕ → ℕ} (hfit : Fits w (V0 + N)) (y : Data 47)
    (hy : VisInv V0 N m₀ (y.regs si) y) (hlt : y.regs si < N) :
    ∃ z, ExecWithin w visBody y z 3 ∧ VisInv V0 N m₀ (y.regs si + 1) z ∧
      z.regs si = y.regs si + 1 := by
  obtain ⟨hV, hN, h0, h1, hdone, hrest⟩ := hy
  have hf1 : Fits w (V0 + y.regs si) := hfit.of_le (by omega)
  have hf2 : Fits w (y.regs si + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => 0) hdone hrest rfl
  unfold visBody
  wram_exec [hV, h0, h1]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hV], by wram_simp [hN], by wram_simp [h0], by wram_simp [h1], hc', hr'⟩

/-- The visited-array loop writes only `a` and `si`. -/
theorem visLoop_preserves (r : Fin 47) (h₁ : r ≠ a) (h₂ : r ≠ si) : visLoop.Preserves r := by
  have := h₁.symm
  have := h₂.symm
  simp only [visLoop, visBody, Code.Preserves, Op.dest_bin]
  simp_all [Op.dest]

/-- The state after `init₁`: the registers, the cleared visited array, memory below the visited
array unchanged. -/
theorem init₁_exec {w : ℕ} (x : Data 47) {N f : ℕ} (hf : x.regs frontier = f)
    (hn : x.regs nn = N) {ls : ℕ} (hls : x.mem (x.regs pg) = ls)
    (hfit : Fits w (f + 1 + 4 * N + N + 2)) (hfpg : Fits w (x.regs pg + 1)) :
    ∃ y, ExecWithin w init₁ x y (5 * N + 13) ∧ y.regs frontier = f + 1 + 4 * N ∧
      y.regs res = f ∧ y.regs ns = ls ∧ y.regs pg1 = x.regs pg + 1 ∧ y.regs R1 = f + 1 ∧
      y.regs V = f + 1 + 3 * N ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      (∀ p < N, y.mem (f + 1 + 3 * N + p) = 0) ∧
      (∀ c, c < f + 1 + 3 * N → y.mem c = x.mem c) ∧
      ∀ r : Fin 47, 20 ≤ r.val → r ≠ frontier → r ≠ res → r ≠ ns → r ≠ pg1 → r ≠ R1 → r ≠ V →
        r ≠ zero → r ≠ one → r ≠ t → r ≠ a → r ≠ si → y.regs r = x.regs r := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold init₁
  wram_exec [hf, hn, hls]
  refine WP.name fun y₁ hy₁ => ?_
  have hsi₁ : y₁.regs si = 0 := by subst hy₁; wram_simp
  have hVI : VisInv (f + 1 + 3 * N) N x.mem (y₁.regs si) y₁ := by
    rw [hsi₁]
    subst hy₁
    refine ⟨by wram_simp; omega, by wram_simp [hn], by wram_simp, by wram_simp,
      fun p hp => absurd hp (Nat.not_lt_zero p), fun c _ => rfl⟩
  obtain ⟨z₁, hz₁, ⟨-, -, -, -, hzvis, hzrest⟩, -⟩ :=
    ExecWithin.loop_count (index := si) (limit := nn) (body := visBody)
      (VisInv (f + 1 + 3 * N) N x.mem) (fun y hy => hy.2.1)
      (vis_step (hfit.of_le (by omega))) (by rw [hsi₁]; exact Nat.zero_le _) hVI
  have k₁ : ∀ r : Fin 47, r ≠ a → r ≠ si → z₁.regs r = y₁.regs r := fun r h₁ h₂ =>
    hz₁.regs_eq (visLoop_preserves r h₁ h₂)
  rw [hsi₁, Nat.sub_zero] at hz₁
  refine WP.of_execWithin hz₁ ?_
  have z₁V : z₁.regs V = f + 1 + 3 * N := by
    rw [k₁ V (by decide) (by decide)]; subst hy₁; wram_simp; omega
  have z₁nn : z₁.regs nn = N := by rw [k₁ nn (by decide) (by decide)]; subst hy₁; wram_simp [hn]
  have hfD₀ : Fits w (f + 1 + 3 * N + N) := hfit.of_le (by omega)
  wram_exec [z₁V, z₁nn]
  refine ⟨by wram_simp; omega, ?_, ?_, ?_, ?_, by wram_simp [z₁V], ?_, ?_,
    fun p hp => by wram_simp; exact hzvis p hp, fun c hc => by wram_simp; rw [hzrest c (by omega)],
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_⟩
  · wram_simp; rw [k₁ res (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  · wram_simp; rw [k₁ ns (by decide) (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₁ pg1 (by decide) (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₁ R1 (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  · wram_simp; rw [k₁ zero (by decide) (by decide)]; subst hy₁; wram_simp
  · wram_simp; rw [k₁ one (by decide) (by decide)]; subst hy₁; wram_simp
  · wram_simp
    rw [k₁ r h₁₀ h₁₁]
    subst hy₁
    wram_simp

/-- The state after `init₃`: the invariant of the rounds for the list `[(β, [])]`, with fuel `N`
and no closed entry. -/
theorem init₃_exec {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f F₃ : ℕ} (hfit : Fits w (f + alloc N)) (y : Data 47) (hR1 : y.regs R1 = f + 1)
    (hbp : y.regs bp = (β : ℕ)) (hpp : y.regs pprog = F₃) (hone : y.regs one = 1)
    (hpm : y.regs pperm = f + 1 + 4 * N) (hV : y.regs V = f + 1 + 3 * N) (hnn : y.regs nn = N)
    (hzero : y.regs zero = 0) (hpg : y.regs pg = x.regs pg) (hres : y.regs res = f)
    (hns : y.regs ns = S.length) (hpg1 : y.regs pg1 = x.regs pg + 1)
    (hfr : y.regs frontier = F₃ + 1) (hlo : f + 1 + 4 * N + 1 + N ≤ F₃)
    (hhi : F₃ ≤ f + 1 + 4 * N + (N + 1)) (hF₃ : y.mem F₃ = 0)
    (hP : PermAt w y.mem (f + 1 + 4 * N) (1 : Equiv.Perm (Fin N)) F₃)
    (hvis : ∀ p < N, y.mem (f + 1 + 3 * N + p) = 0) (hmem : ∀ c < f, y.mem c = x.mem c) :
    ∃ z, ExecWithin w init₃ y z 11 ∧ RoundInv w x S β f z ∧ z.regs fuel = N ∧
      z.regs prev = 0 := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero fun h => by subst h; exact β.elim0
  have hβN := β.2
  have hD : Fits w (f + 1 + 4 * N + N + 2) := hfit.of_le (by unfold alloc; omega)
  have hfR : Fits w (f + 1 + 1 + 1) := hD.of_le (by omega)
  have hfVb : Fits w (f + 1 + 3 * N + (β : ℕ)) := hD.of_le (by omega)
  unfold init₃
  wram_exec [hR1, hbp, hpp, hone, hpm, hV, hnn, hzero]
  refine ⟨⟨[(β, [])], ⟨by wram_simp [hpg], by wram_simp [hnn], by wram_simp [hbp],
    by wram_simp [hres], by wram_simp [hns], by wram_simp [hpg1], by wram_simp [hR1],
    by wram_simp [hV], by wram_simp; rfl, by wram_simp [hzero], by wram_simp [hone], ?_, ?_, ?_,
    by wram_simp [hfr]; omega, by wram_simp [hfr]; omega, orbitInv_init S β, by simp, ?_⟩,
    by wram_simp; exact Nat.zero_le _, by wram_simp [hnn]; omega,
    Or.inl ⟨by wram_simp, by wram_simp [hnn]; omega, by wram_simp [hnn]; rfl, ?_, ?_⟩⟩,
    by wram_simp [hnn], by wram_simp⟩
  · intro c hc
    wram_simp
    exact hmem c hc
  · intro k hk
    simp only [List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    simp only [List.getElem_singleton]
    refine ⟨by wram_simp, by wram_simp; omega, ⟨by wram_simp [hF₃]; rfl,
      ⟨by wram_simp [hfr]; simp [slpWords_nil], fun c hc => by simp [slpWords_nil] at hc⟩⟩,
      by wram_simp; omega, ?_⟩
    wram_simp [hfr]
    refine (hP.frame ?_).mono (by omega)
    intro c hc₁ hc₂
    simp (disch := omega) only [Function.update_of_ne]
  · refine ⟨fun k hk => ?_, fun p hp => ?_⟩
    · simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simp only [List.getElem_singleton]
      wram_simp
    · have hpβ : (p : ℕ) ≠ (β : ℕ) := fun h => hp (by simp [Fin.ext h])
      have hpN := p.2
      wram_simp
      exact hvis p p.2
  · intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact slpRefsLe_nil _
  · intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    simp
  · wram_simp
    simp

/-- The state after `init₂`: the invariant of the rounds for the list `[(β, [])]`, with fuel `N`
and no closed entry. -/
theorem init₂_exec {w : ℕ} {x : Data 47} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {f : ℕ} (hfit : Fits w (f + alloc N)) (y : Data 47) (hfr : y.regs frontier = f + 1 + 4 * N)
    (hpg : y.regs pg = x.regs pg) (hnn : y.regs nn = N) (hbp : y.regs bp = (β : ℕ))
    (hres : y.regs res = f) (hns : y.regs ns = S.length) (hpg1 : y.regs pg1 = x.regs pg + 1)
    (hR1 : y.regs R1 = f + 1) (hV : y.regs V = f + 1 + 3 * N) (hzero : y.regs zero = 0)
    (hone : y.regs one = 1) (hvis : ∀ p < N, y.mem (f + 1 + 3 * N + p) = 0)
    (hmem : ∀ c < f, y.mem c = x.mem c) :
    ∃ z, ExecWithin w init₂ y z (5 * N + 26) ∧ RoundInv w x S β f z ∧ z.regs fuel = N ∧
      z.regs prev = 0 := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero fun h => by subst h; exact β.elim0
  have hD : Fits w (f + 1 + 4 * N + N + 2) := hfit.of_le (by unfold alloc; omega)
  unfold init₂
  wram_exec [hnn, hfr]
  refine WP.name fun y₂ hy₂ => ?_
  have e₁ : y₂.regs bFrontier = f + 1 + 4 * N := by subst hy₂; wram_simp
  have e₂ : y₂.regs bGi = N := by subst hy₂; wram_simp
  have em₂ : y₂.mem = y.mem := by subst hy₂; rfl
  have g₂ : ∀ r : Fin 47, 20 ≤ r.val → y₂.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ bGi := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFrontier := fun h => by subst h; simp at hr
    subst hy₂
    wram_simp
  wram_call (PermOne.exec (y₂.comap (natBank (k := 12) (n := 47) (by norm_num))) (N := N)
      (f := f + 1 + 4 * N) e₁ e₂ (hD.of_le (by unfold PermOne.alloc; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hP₃, hhi₃, hmem₃, -⟩, hout₃⟩
  have r₃ : y₃.regs bRes = f + 1 + 4 * N := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₃' : PermAt w y₃.mem (f + 1 + 4 * N) (1 : Equiv.Perm (Fin N)) F₃ := by
    rw [← hF₃]; exact hP₃
  have hhi₃' : F₃ ≤ f + 1 + 4 * N + PermOne.alloc N := by rw [← hF₃]; exact hhi₃
  have hlo₃ : f + 1 + 4 * N + 1 + N ≤ F₃ := hP₃'.1
  unfold PermOne.alloc at hhi₃'
  have g₃ : ∀ r : Fin 47, 20 ≤ r.val → y₃.regs r = y.regs r := fun r hr =>
    (hout₃ r (natBank_ne _ (by omega))).trans (g₂ r hr)
  have m₃ : ∀ c < f + 1 + 4 * N, y₃.mem c = y.mem c := fun c hc => by rw [hmem₃ c hc, em₂]
  have zero₃ : y₃.regs zero = 0 := (g₃ zero (by decide)).trans hzero
  have one₃ : y₃.regs one = 1 := (g₃ one (by decide)).trans hone
  have hfF₃ : Fits w (F₃ + 1) := hD.of_le (by omega)
  wram_exec [r₃, hF₃, zero₃, one₃]
  refine WP.name fun y₄ hy₄ => ?_
  have m₄ : ∀ c, c ≠ F₃ → y₄.mem c = y₃.mem c := fun c hc => by subst hy₄; wram_simp
  have reg₄ : ∀ r : Fin 47, 20 ≤ r.val → r ≠ pprog → r ≠ pperm → r ≠ frontier →
      y₄.regs r = y.regs r := fun r hr h₁ h₂ h₃ => by
    rw [← g₃ r hr]; subst hy₄; wram_simp
  wram_call (init₃_exec (S := S) (F₃ := F₃) hfit y₄
      ((reg₄ R1 (by decide) (by decide) (by decide) (by decide)).trans hR1)
      ((reg₄ bp (by decide) (by decide) (by decide) (by decide)).trans hbp)
      (by subst hy₄; wram_simp)
      ((reg₄ one (by decide) (by decide) (by decide) (by decide)).trans hone)
      (by subst hy₄; wram_simp [r₃])
      ((reg₄ V (by decide) (by decide) (by decide) (by decide)).trans hV)
      ((reg₄ nn (by decide) (by decide) (by decide) (by decide)).trans hnn)
      ((reg₄ zero (by decide) (by decide) (by decide) (by decide)).trans hzero)
      ((reg₄ pg (by decide) (by decide) (by decide) (by decide)).trans hpg)
      ((reg₄ res (by decide) (by decide) (by decide) (by decide)).trans hres)
      ((reg₄ ns (by decide) (by decide) (by decide) (by decide)).trans hns)
      ((reg₄ pg1 (by decide) (by decide) (by decide) (by decide)).trans hpg1)
      (by subst hy₄; wram_simp [one₃]) hlo₃ hhi₃' (by subst hy₄; wram_simp)
      (hP₃'.frame fun c hc₁ hc₂ => m₄ c (by omega))
      (fun p hp => by rw [m₄ _ (by omega), m₃ _ (by omega)]; exact hvis p hp)
      (fun c hc => by rw [m₄ c (by omega), m₃ c (by omega)]; exact hmem c hc))
    with z ⟨hIz, hfz, hpz⟩
  exact ⟨by unfold PermOne.time; omega, hIz, hfz, hpz⟩

/-- **Orbit with transversal** (refines `orbitTransversal`). With generators `S` of degree `N`
at `pg` (`PermListAt`) below the frontier `f`, `N` in `nn`, a point `β` in `bp`, and
`f + alloc N` fitting a word, the program writes at `f` the orbit list
`orbitTransversal S β` exactly (same order, same programs), each entry with the value of its
program over `S` (`OrbitListAt`), and leaves at `f + 1 + 3N` the visited array, which holds
`k + 1` at the point of the entry `k`, within `time N |S| = N |S| (49 N + 111) + 38 N + 42`
instructions; the frontier ends in `[f + 1 + 4N, f + alloc N]`. Memory below `f` and the registers
`pg`, `nn`, `bp` are unchanged. -/
theorem exec {w : ℕ} (x : Data 47) {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N} {f : ℕ}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hb : x.regs bp = (β : ℕ))
    (hS : PermListAt w x.mem (x.regs pg) S f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N S.length) ∧ y.regs res = f ∧
      OrbitListAt w y.mem f S (orbitTransversal S β) (y.regs frontier) ∧
      (∀ k (hk : k < (orbitTransversal S β).length),
        y.mem (f + 1 + 3 * N + ((orbitTransversal S β)[k].1 : ℕ)) = k + 1) ∧
      f + 1 + 4 * N ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pg = x.regs pg ∧ y.regs nn = N ∧ y.regs bp = (β : ℕ) := by
  have hal : alloc N = 5 * N + 3 + N * entryAlloc N := rfl
  have hEK : entryAlloc N = 7 * N + 11 := rfl
  have hNK : N ≤ N * entryAlloc N := by
    rw [hEK]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hSf := hS.1
  have hD : Fits w (f + 1 + 4 * N + N + 2) := hfit.of_le (by omega)
  have hfpg : Fits w (x.regs pg + 1) := hfit.of_le (by omega)
  obtain ⟨y₁, hy₁, h₁fr, h₁res, h₁ns, h₁pg1, h₁R1, h₁V, h₁zero, h₁one, h₁vis, h₁mem, h₁r⟩ :=
    init₁_exec x hf hn hS.2.1 hD hfpg
  have h₁pg : y₁.regs pg = x.regs pg := h₁r pg (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have h₁nn : y₁.regs nn = N := (h₁r nn (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hn
  have h₁bp : y₁.regs bp = (β : ℕ) := (h₁r bp (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hb
  obtain ⟨y₂, hy₂, hI₂, h₂fuel, h₂prev⟩ := init₂_exec (S := S) hfit y₁ h₁fr h₁pg h₁nn h₁bp h₁res
    h₁ns h₁pg1 h₁R1 h₁V h₁zero h₁one h₁vis fun c hc => h₁mem c (by omega)
  obtain ⟨y₃, hy₃, hI₃, hexit⟩ := ExecWithin.loop_potential (I := RoundInv w x S β f)
    (Φ := potential N S.length) (roundBody_step hS hfit) hI₂
  have hpot₂ : potential N S.length y₂ = N * 14 + N * (entryTime N S.length + 2) := by
    unfold potential
    rw [h₂fuel, h₂prev, Nat.sub_zero]
  unfold program
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ (WP.seq (WP.of_execWithin hy₂
    (WP.seq (WP.of_execWithin hy₃ ?_)))))
  obtain ⟨L, hF₃, -, -, hcase⟩ := hI₃
  have hL : orbitTransversal S β = L := by
    rcases hcase with ⟨hg, -⟩ | ⟨-, hT⟩
    · exfalso
      apply hexit
      simp only [Cond.holds_eq]
      rw [hg, hF₃.r_one]
    · exact hT
  rw [hL]
  have hLN : L.length ≤ N := by
    have := hF₃.inv.1.length_le_card
    rwa [List.length_map, Fintype.card_fin] at this
  have hL1 : 1 ≤ L.length := List.length_pos_iff.2 hF₃.ne
  have hfr₁ := hF₃.fr₁
  have hfr₂ := hF₃.fr₂
  have hKL : (L.length - 1) * entryAlloc N ≤ N * entryAlloc N :=
    Nat.mul_le_mul_right _ (by omega)
  have htime : N * (entryTime N S.length + 2) = N * S.length * (49 * N + 111) + 14 * N := by
    unfold entryTime taskTime newTime
    ring
  have hres₃ := hF₃.r_res
  have hlen₃ := hF₃.r_len
  wram_exec [hres₃, hlen₃]
  refine ⟨by unfold time; omega, by wram_simp [hres₃], ⟨by wram_simp; omega,
    by wram_simp, fun k hk => ?_⟩, fun k hk => ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_,
    by wram_simp [hF₃.r_pg], by wram_simp [hF₃.r_nn], by wram_simp [hF₃.r_bp]⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hF₃.recs k hk
    have e1 : f + 2 + 3 * k = f + 1 + 3 * k + 1 := by omega
    have e2 : f + 3 + 3 * k = f + 1 + 3 * k + 2 := by omega
    refine ⟨by wram_simp; exact h1, ?_, ?_⟩
    · wram_simp
      rw [e1]
      refine h3.frame fun c hc₁ hc₂ => ?_
      simp (disch := omega) only [Function.update_of_ne]
    · wram_simp
      rw [e2]
      refine h5.frame fun c hc₁ hc₂ => ?_
      simp (disch := omega) only [Function.update_of_ne]
  · have hpN := (L[k].1).2
    wram_simp
    exact hF₃.vis.1 k hk
  · wram_simp
    exact hF₃.mem c hc

/-- **Orbit with transversal on renamed registers.** `OrbitTransversalW.exec` for the program run
on the registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 47 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {S : List (Equiv.Perm (Fin N))} {β : Fin N} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hn : x.regs (g nn) = N) (hb : x.regs (g bp) = (β : ℕ))
    (hS : PermListAt w x.mem (x.regs (g pg)) S f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N S.length) ∧ y.regs (g res) = f ∧
      OrbitListAt w y.mem f S (orbitTransversal S β) (y.regs (g frontier)) ∧
      (∀ k (hk : k < (orbitTransversal S β).length),
        y.mem (f + 1 + 3 * N + ((orbitTransversal S β)[k].1 : ℕ)) = k + 1) ∧
      f + 1 + 4 * N ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc N ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g nn) = N ∧ y.regs (g bp) = (β : ℕ) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hb hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end OrbitTransversalW


/-! ### Schreier generators -/

section SchreierFacts

open Algorithm Algorithm.PermGroup

variable {N : ℕ}

/-- The Schreier generator of the entry `x` and the generator index `i`, with its program. -/
def schGen (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) (x : Fin N × SLP) (i : ℕ) :
    Equiv.Perm (Fin N) × SLP :=
  (SLP.eval S (schreierProg S L x i), schreierProg S L x i)

/-- The Schreier generators of the entries before `e`, then those of the entry `x` with the
generator indices below `i`. -/
def schOut (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) (e i : ℕ)
    (x : Fin N × SLP) : List (Equiv.Perm (Fin N) × SLP) :=
  (L.take e).flatMap (fun y => (List.range S.length).map (schGen S L y)) ++
    (List.range i).map (schGen S L x)

/-- One more generator. -/
theorem schOut_succ (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) (e i : ℕ)
    (x : Fin N × SLP) : schOut S L e (i + 1) x = schOut S L e i x ++ [schGen S L x i] := by
  unfold schOut
  rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]

/-- All generators of the entry `L[e]`. -/
theorem schOut_next (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) {e : ℕ}
    (he : e < L.length) (x' : Fin N × SLP) :
    schOut S L e S.length L[e] = schOut S L (e + 1) 0 x' := by
  unfold schOut
  rw [List.take_succ_eq_append_getElem he, List.flatMap_append, List.flatMap_singleton,
    List.range_zero, List.map_nil, List.append_nil]

/-- All entries. -/
theorem schOut_end (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) (x : Fin N × SLP) :
    schOut S L L.length 0 x = schreierGens S L := by
  unfold schOut schreierGens
  rw [List.take_length, List.range_zero, List.map_nil, List.append_nil]
  rfl

/-- The number of generators so far. -/
theorem length_schOut (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) {e : ℕ}
    (he : e ≤ L.length) (i : ℕ) (x : Fin N × SLP) :
    (schOut S L e i x).length = e * S.length + i := by
  have key : ∀ l : List (Fin N × SLP),
      (l.flatMap fun y => (List.range S.length).map (schGen S L y)).length =
        l.length * S.length := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
        List.length_cons, Nat.succ_mul]
      omega
  unfold schOut
  rw [List.length_append, key, List.length_take, List.length_map, List.length_range,
    Nat.min_eq_left he]

end SchreierFacts

section PermProgRepr

open Algorithm

variable {w N : ℕ}

/-- A list of permutations with programs at `q`: the cell `q` holds the length, and for each
entry `k` the cells `q + 1 + 2k` and `q + 2 + 2k` hold pointers to the permutation (`PermAt`) and
to the program (`SLPAt`), all below `f`. -/
def PermProgListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (L : List (Equiv.Perm (Fin N) × SLP)) (f : ℕ) :
    Prop :=
  q + 1 + 2 * L.length ≤ f ∧ m q = L.length ∧
    ∀ k (hk : k < L.length), PermAt w m (m (q + 1 + 2 * k)) L[k].1 f ∧
      SLPAt m (m (q + 2 + 2 * k)) L[k].2 f

/-- **Frame.** A list of permutations with programs below `f` stays valid when memory below `f`
is unchanged. -/
theorem PermProgListAt.mono_mem {m m' : ℕ → ℕ} {q f : ℕ} {L : List (Equiv.Perm (Fin N) × SLP)}
    (h : PermProgListAt w m q L f) (hm : ∀ c < f, m' c = m c) : PermProgListAt w m' q L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm _ (by omega), hm (q + 2 + 2 * k) (by omega)]
  exact ⟨(hL k hk).1.mono_mem hm, (hL k hk).2.mono_mem hm⟩

/-- Raising the bound keeps a list of permutations with programs valid. -/
theorem PermProgListAt.mono {m : ℕ → ℕ} {q f f' : ℕ} {L : List (Equiv.Perm (Fin N) × SLP)}
    (h : PermProgListAt w m q L f) (hf : f ≤ f') : PermProgListAt w m q L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => ⟨(h.2.2 k hk).1.mono hf, (h.2.2 k hk).2.mono hf⟩⟩

/-- The pairs written so far at `q`, with blocks in `[lo, F)`. -/
def PairsAt (w : ℕ) (m : ℕ → ℕ) (q lo F : ℕ) (out : List (Equiv.Perm (Fin N) × SLP)) : Prop :=
  ∀ k (hk : k < out.length), lo ≤ m (q + 2 * k) ∧ PermAt w m (m (q + 2 * k)) out[k].1 F ∧
    lo ≤ m (q + 2 * k + 1) ∧ SLPAt m (m (q + 2 * k + 1)) out[k].2 F

/-- **Frame for pairs.** -/
theorem PairsAt.frame {m m' : ℕ → ℕ} {q lo F F' : ℕ} {out : List (Equiv.Perm (Fin N) × SLP)}
    (h : PairsAt w m q lo F out) (hF : F ≤ F')
    (hcells : ∀ c, q ≤ c → c < q + 2 * out.length → m' c = m c)
    (hdyn : ∀ c, lo ≤ c → c < F → m' c = m c) : PairsAt w m' q lo F' out := by
  intro k hk
  obtain ⟨h1, h2, h3, h4⟩ := h k hk
  have e1 : m' (q + 2 * k) = m (q + 2 * k) := hcells _ (by omega) (by omega)
  have e2 : m' (q + 2 * k + 1) = m (q + 2 * k + 1) := hcells _ (by omega) (by omega)
  refine ⟨by rw [e1]; exact h1, ?_, by rw [e2]; exact h3, ?_⟩
  · rw [e1]
    exact (h2.frame fun c hc₁ hc₂ => hdyn c (by omega) (by have := h2.1; omega)).mono hF
  · rw [e2]
    exact (h4.frame fun c hc₁ hc₂ => hdyn c (by omega) hc₂).mono hF

/-- Appending a pair. -/
theorem PairsAt.snoc {m : ℕ → ℕ} {q lo F : ℕ} {out : List (Equiv.Perm (Fin N) × SLP)}
    {g : Equiv.Perm (Fin N)} {P : SLP} (h : PairsAt w m q lo F out)
    (h1 : lo ≤ m (q + 2 * out.length)) (h2 : PermAt w m (m (q + 2 * out.length)) g F)
    (h3 : lo ≤ m (q + 2 * out.length + 1)) (h4 : SLPAt m (m (q + 2 * out.length + 1)) P F) :
    PairsAt w m q lo F (out ++ [(g, P)]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hko : k < out.length
  · rw [List.getElem_append_left hko]
    exact h k hko
  · have hk' : k = out.length := by omega
    subst hk'
    rw [List.getElem_concat_length rfl]
    exact ⟨h1, h2, h3, h4⟩

end PermProgRepr


namespace SchreierW

open Algorithm Algorithm.PermGroup

/-- Bank register: first operand of the subroutines. -/
abbrev bPa : Fin 76 := 0
/-- Bank register: second operand. -/
abbrev bPb : Fin 76 := 1
/-- Bank register: frontier of the subroutines. -/
abbrev bFrontier : Fin 76 := 2
/-- Bank register: result of the subroutines. -/
abbrev bRes : Fin 76 := 3
/-- Bank register: generator index of `SLPGenW`. -/
abbrev bGi : Fin 76 := 4
/-- `OrbitTransversalW`'s generators register. -/
abbrev oPg : Fin 76 := 20
/-- `OrbitTransversalW`'s degree register. -/
abbrev oNn : Fin 76 := 21
/-- `OrbitTransversalW`'s base point register. -/
abbrev oBp : Fin 76 := 22
/-- `OrbitTransversalW`'s frontier register. -/
abbrev oFr : Fin 76 := 23
/-- The address of the generators `S` (`PermListAt`; preserved). -/
abbrev pg : Fin 76 := 47
/-- The degree `N` (preserved). -/
abbrev nn : Fin 76 := 48
/-- The base point `β` (preserved). -/
abbrev bp : Fin 76 := 49
/-- The frontier. -/
abbrev frontier : Fin 76 := 50
/-- The result: the address of the list of Schreier generators. -/
abbrev res : Fin 76 := 51
/-- The initial frontier, the address of the orbit list. -/
abbrev base : Fin 76 := 52
/-- The number of generators. -/
abbrev ns : Fin 76 := 53
/-- The address of the first generator pointer. -/
abbrev pg1 : Fin 76 := 54
/-- The address of the first orbit record. -/
abbrev R1 : Fin 76 := 55
/-- The address of the visited array of the orbit. -/
abbrev V : Fin 76 := 56
/-- The length of the orbit list. -/
abbrev len : Fin 76 := 57
/-- The address of the first output pair. -/
abbrev out1 : Fin 76 := 58
/-- The number of output pairs written. -/
abbrev cnt : Fin 76 := 59
/-- The index of the current entry. -/
abbrev ei : Fin 76 := 60
/-- The index of the current generator. -/
abbrev si : Fin 76 := 61
/-- The point of the current entry. -/
abbrev pt : Fin 76 := 62
/-- The address of the program of the current entry. -/
abbrev pprog : Fin 76 := 63
/-- The address of the permutation of the current entry. -/
abbrev pperm : Fin 76 := 64
/-- The address of the current generator. -/
abbrev gp : Fin 76 := 65
/-- The image of the current point. -/
abbrev img : Fin 76 := 66
/-- The address of the transversal program of the image. -/
abbrev tprog : Fin 76 := 67
/-- The address of the transversal permutation of the image. -/
abbrev tperm : Fin 76 := 68
/-- Address scratch. -/
abbrev a : Fin 76 := 69
/-- Value scratch. -/
abbrev t : Fin 76 := 70
/-- Intermediate result. -/
abbrev u : Fin 76 := 71
/-- Intermediate result. -/
abbrev v : Fin 76 := 72
/-- The address of the new program. -/
abbrev pnew : Fin 76 := 73
/-- Constant zero. -/
abbrev zero : Fin 76 := 74
/-- Constant one. -/
abbrev one : Fin 76 := 75

/-- The image `S[si] pt`, its index `k` in the orbit list (from the visited array), and the
addresses of its transversal program and permutation. -/
def lookup : Code .standard 76 := ram[
  gp ← pg1 + si; gp ← *gp; img ← gp + one; img ← img + pt; img ← *img;
  a ← V + img; a ← *a; a ← a - one; t ← a + a; t ← t + a; t ← R1 + t; t ← t + one;
  tprog ← *t; t ← t + one; tperm ← *t ]

/-- The program `mul (mul (inv t) (gen si)) prog` at `pnew`. -/
def progs : Code .standard 76 := ram[
  bPa ← tprog; bFrontier ← frontier; ⟪SLPInvW.program.rename (natBank (by norm_num))⟫;
  u ← bRes; frontier ← bFrontier;
  bGi ← si; bFrontier ← frontier; ⟪SLPGenW.program.rename (natBank (by norm_num))⟫;
  v ← bRes; frontier ← bFrontier;
  bPa ← u; bPb ← v; bFrontier ← frontier; ⟪SLPMulW.program.rename (natBank (by norm_num))⟫;
  u ← bRes; frontier ← bFrontier;
  bPa ← u; bPb ← pprog; bFrontier ← frontier;
  ⟪SLPMulW.program.rename (natBank (by norm_num))⟫;
  pnew ← bRes; frontier ← bFrontier ]

/-- The permutation `σ_t⁻¹ * S[si] * σ` at `u`. -/
def perms : Code .standard 76 := ram[
  bPa ← tperm; bFrontier ← frontier; ⟪PermInv.program.rename (natBank (by norm_num))⟫;
  u ← bRes; frontier ← bFrontier;
  bPa ← u; bPb ← gp; bFrontier ← frontier; ⟪PermMul.program.rename (natBank (by norm_num))⟫;
  u ← bRes; frontier ← bFrontier;
  bPa ← u; bPb ← pperm; bFrontier ← frontier;
  ⟪PermMul.program.rename (natBank (by norm_num))⟫;
  u ← bRes; frontier ← bFrontier ]

/-- Store the pair `(u, pnew)` and go to the next generator. -/
def output : Code .standard 76 := ram[
  a ← cnt + cnt; a ← out1 + a; *a ← u; a ← a + one; *a ← pnew; cnt ← cnt + one;
  si ← si + one ]

/-- One Schreier generator. -/
def genBody : Code .standard 76 := ram[ ⟪lookup⟫; ⟪progs⟫; ⟪perms⟫; ⟪output⟫ ]

/-- All generators of the current entry. -/
def genLoop : Code .standard 76 := .loop (.lt si ns) genBody

/-- One entry: load its record and run its generators. -/
def entryBody : Code .standard 76 := ram[
  a ← ei + ei; a ← a + ei; a ← R1 + a; pt ← *a; a ← a + one; pprog ← *a; a ← a + one;
  pperm ← *a; si ← #0; ⟪genLoop⟫; ei ← ei + one ]

/-- All entries of the orbit list. -/
def entryLoop : Code .standard 76 := .loop (.lt ei len) entryBody

/-- After the orbit: the registers and the output array of `|L| |S|` pairs at the frontier. -/
def setup : Code .standard 76 := ram[
  frontier ← oFr; zero ← #0; one ← #1; ns ← *pg; pg1 ← pg + one; R1 ← base + one;
  t ← nn + nn; t ← t + nn; V ← R1 + t; len ← *base; res ← frontier; t ← len * ns; *res ← t;
  out1 ← res + one; t ← t + t; frontier ← out1 + t; cnt ← #0; ei ← #0 ]

/-- The orbit with transversal (`OrbitTransversalW`), then the Schreier generators of all its
entries. -/
def program : Code .standard 76 := ram[
  base ← frontier; oPg ← pg; oNn ← nn; oBp ← bp; oFr ← frontier;
  ⟪OrbitTransversalW.program.rename (natBank (by norm_num))⟫; ⟪setup⟫; ⟪entryLoop⟫ ]

/-- The instruction bound of `progs`, for programs of at most `2N` instructions. -/
def progTime (N : ℕ) : ℕ := 160 * N + 220

/-- The instruction bound of `perms`. -/
def permTime (N : ℕ) : ℕ := 25 * N + 46

/-- The instruction bound of one generator. -/
def genTime (N : ℕ) : ℕ := progTime N + permTime N + 22

/-- The cells allocated per generator: the programs `inv t`, `gen i`, the two products, and three
permutations. -/
def genAlloc (N : ℕ) : ℕ := 27 * N + 32

/-- **Lookup.** -/
theorem lookup_exec {w : ℕ} (y : Data 76) {f N i P G k TP TM : ℕ} {pt₀ img₀ : ℕ}
    (hpg1 : y.regs pg1 = P + 1) (hsi : y.regs si = i) (hpt : y.regs pt = pt₀)
    (hone : y.regs one = 1) (hV : y.regs V = f + 1 + 3 * N) (hR1 : y.regs R1 = f + 1)
    (hG : y.mem (P + 1 + i) = G) (himg : y.mem (G + 1 + pt₀) = img₀)
    (hvis : y.mem (f + 1 + 3 * N + img₀) = k + 1) (htp : y.mem (f + 2 + 3 * k) = TP)
    (htm : y.mem (f + 3 + 3 * k) = TM) (hF : Fits w (P + 1 + i)) (hF₂ : Fits w (G + 1 + pt₀))
    (hF₃ : Fits w (f + 1 + 3 * N + img₀)) (hF₄ : Fits w (f + 3 + 3 * k)) :
    ∃ z, ExecWithin w lookup y z 15 ∧ z.mem = y.mem ∧ z.regs gp = G ∧ z.regs img = img₀ ∧
      z.regs tprog = TP ∧ z.regs tperm = TM ∧
      ∀ r : Fin 76, r ≠ gp → r ≠ img → r ≠ a → r ≠ t → r ≠ tprog → r ≠ tperm →
        z.regs r = y.regs r := by
  have e1 : f + 1 + (k + k + k) + 1 = f + 2 + 3 * k := by omega
  have e2 : f + 1 + (k + k + k) + 1 + 1 = f + 3 + 3 * k := by omega
  have htp' : y.mem (f + 1 + (k + k + k) + 1) = TP := by rw [e1]; exact htp
  have htm' : y.mem (f + 1 + (k + k + k) + 1 + 1) = TM := by rw [e2]; exact htm
  have hFa : Fits w (f + 1 + (k + k + k) + 1 + 1) := by rw [e2]; exact hF₄
  unfold lookup
  wram_exec [hpg1, hsi, hpt, hone, hV, hR1, hG, himg, hvis, htp', htm']
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun r h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp⟩


/-- The cells allocated by `progs`, for programs of at most `2N` instructions. -/
def progAlloc (N : ℕ) : ℕ := 24 * N + 29

/-- **The program of a Schreier generator.** With programs `tp` at `tprog` and `xp` at `pprog`
(references within their lengths, at most `2N` instructions) below the frontier `F` and the
generator index `i` in `si`, `progs` writes `mul (mul (inv tp) (gen i)) xp` at an address in
`pnew`, at or above `F`, within `progTime N` instructions. -/
theorem progs_exec {w : ℕ} (y : Data 76) {N F i TP XP : ℕ} {tp xp : SLP}
    (hfr : y.regs frontier = F) (htprog : y.regs tprog = TP) (hsi : y.regs si = i)
    (hpprog : y.regs pprog = XP) (htp : SLPAt y.mem TP tp F) (hxp : SLPAt y.mem XP xp F)
    (htr : SLPRefsLe tp tp.length) (hxr : SLPRefsLe xp xp.length) (htl : tp.length ≤ 2 * N)
    (hxl : xp.length ≤ 2 * N) (hfit : Fits w (F + progAlloc N)) :
    ∃ z, ExecWithin w progs y z (progTime N) ∧ F ≤ z.regs pnew ∧
      SLPAt z.mem (z.regs pnew) (SLP.mul (SLP.mul (SLP.inv tp) (SLP.gen i)) xp)
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + progAlloc N ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ r : Fin 76, 20 ≤ r.val → r ≠ frontier → r ≠ u → r ≠ v → r ≠ pnew →
        z.regs r = y.regs r := by
  unfold progAlloc at hfit ⊢
  unfold progs
  wram_exec [htprog, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bFrontier = F := by subst hy₁; wram_simp
  have e₂ : y₁.regs bPa = TP := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 76, 20 ≤ r.val → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFrontier := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  wram_call (SLPInvW.exec (y₁.comap (natBank (k := 20) (n := 76) (by norm_num))) (f := F)
      (p := tp) e₁ (by rw [Data.comap_regs, Data.comap_mem]; exact e₂ ▸ em₁ ▸ htp) htr
      (hfit.of_le (by unfold SLPInvW.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₂' : SLPAt y₂.mem F (SLP.inv tp) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + SLPInvW.alloc tp.length := by rw [← hF₂]; exact hhi₂
  unfold SLPInvW.alloc at hhi₂'
  have hlo₂ : F < F₂ := by have := hP₂'.2.1; omega
  have g₂ : ∀ r : Fin 76, 20 ≤ r.val → y₂.regs r = y.regs r := fun r hr =>
    (hout₂ r (natBank_ne _ hr)).trans (g₁ r hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have s₂ : y₂.regs si = i := (g₂ si (by decide)).trans hsi
  wram_exec [r₂, hF₂, s₂]
  refine WP.name fun y₃ hy₃ => ?_
  have e₃ : y₃.regs bFrontier = F₂ := by subst hy₃; wram_simp
  have e₄ : y₃.regs bGi = i := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bGi := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFrontier := fun h => by subst h; simp at hr
    rw [← g₂ r hr]
    subst hy₃
    wram_simp
  have u₃ : y₃.regs u = F := by subst hy₃; wram_simp
  wram_call (SLPGenW.exec (y₃.comap (natBank (k := 20) (n := 76) (by norm_num))) (f := F₂)
      (i := i) e₃ e₄ (hfit.of_le (by unfold SLPGenW.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₄' : SLPAt y₄.mem F₂ (SLP.gen i) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + SLPGenW.alloc := by rw [← hF₄]; exact hhi₄
  unfold SLPGenW.alloc at hhi₄'
  have hlo₄ : F₂ < F₄ := by have := hP₄'.2.1; omega
  have g₄ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₄.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₄ r (natBank_ne _ hr)).trans (g₃ r hr h₁ h₂)
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have u₄ : y₄.regs u = F := by rw [hout₄ u (natBank_ne _ (by decide)), u₃]
  wram_exec [r₄, hF₄, u₄]
  refine WP.name fun y₅ hy₅ => ?_
  have e₅ : y₅.regs bFrontier = F₄ := by subst hy₅; wram_simp
  have e₆ : y₅.regs bPa = F := by subst hy₅; wram_simp
  have e₇ : y₅.regs bPb = F₂ := by subst hy₅; wram_simp
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have g₅ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ v → r ≠ frontier →
      y₅.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFrontier := fun h => by subst h; simp at hr
    rw [← g₄ r hr h₁ h₃]
    subst hy₅
    wram_simp
  have hpa₅ : SLPAt y₅.mem (y₅.regs bPa) (SLP.inv tp) F₄ := by
    rw [e₆, em₅]
    refine (hP₂'.frame fun c hc₁ hc₂ => m₄ c hc₂).mono (by omega)
  have hpb₅ : SLPAt y₅.mem (y₅.regs bPb) (SLP.gen i) F₄ := by rw [e₇, em₅]; exact hP₄'
  wram_call (SLPMulW.exec (y₅.comap (natBank (k := 20) (n := 76) (by norm_num))) (f := F₄)
      (p := SLP.inv tp) (q := SLP.gen i) e₅ hpa₅ hpb₅ (slpRefsLe_inv htr)
      ((slpRefsLe_gen i).mono (Nat.zero_le _))
      (hfit.of_le (by unfold SLPMulW.alloc; simp only [SLP.length_inv, SLP.length_gen]; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  have r₆ : y₆.regs bRes = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₆' : SLPAt y₆.mem F₄ (SLP.mul (SLP.inv tp) (SLP.gen i)) F₆ := by rw [← hF₆]; exact hP₆
  have hhi₆' : F₆ ≤ F₄ + SLPMulW.alloc (SLP.inv tp).length (SLP.gen i).length := by
    rw [← hF₆]; exact hhi₆
  unfold SLPMulW.alloc at hhi₆'
  simp only [SLP.length_inv, SLP.length_gen] at hhi₆'
  have hlo₆ : F₄ < F₆ := by have := hP₆'.2.1; omega
  have g₆ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ v → r ≠ frontier → y₆.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => (hout₆ r (natBank_ne _ hr)).trans (g₅ r hr h₁ h₂ h₃)
  have m₆ : ∀ c < F₄, y₆.mem c = y₄.mem c := fun c hc => by rw [hmem₆ c hc, em₅]
  have p₆ : y₆.regs pprog = XP := (g₆ pprog (by decide) (by decide) (by decide) (by decide)).trans
    hpprog
  wram_exec [r₆, hF₆, p₆]
  refine WP.name fun y₇ hy₇ => ?_
  have e₈ : y₇.regs bFrontier = F₆ := by subst hy₇; wram_simp
  have e₉ : y₇.regs bPa = F₄ := by subst hy₇; wram_simp
  have e₁₀ : y₇.regs bPb = XP := by subst hy₇; wram_simp
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have g₇ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ v → r ≠ frontier →
      y₇.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFrontier := fun h => by subst h; simp at hr
    rw [← g₆ r hr h₁ h₂ h₃]
    subst hy₇
    wram_simp
  have m₇F : ∀ c < F, y₇.mem c = y.mem c := fun c hc => by
    rw [em₇, m₆ c (by omega), m₄ c (by omega), m₂ c hc]
  have hpa₇ : SLPAt y₇.mem (y₇.regs bPa) (SLP.mul (SLP.inv tp) (SLP.gen i)) F₆ := by
    rw [e₉, em₇]; exact hP₆'
  have hpb₇ : SLPAt y₇.mem (y₇.regs bPb) xp F₆ := by
    rw [e₁₀]
    exact (hxp.mono_mem m₇F).mono (by omega)
  wram_call (SLPMulW.exec (y₇.comap (natBank (k := 20) (n := 76) (by norm_num))) (f := F₆)
      (p := SLP.mul (SLP.inv tp) (SLP.gen i)) (q := xp) e₈ hpa₇ hpb₇
      (slpRefsLe_mul (slpRefsLe_inv htr) ((slpRefsLe_gen i).mono (Nat.zero_le _))) hxr
      (hfit.of_le (by unfold SLPMulW.alloc; simp only [SLP.length_mul, SLP.length_inv,
        SLP.length_gen]; omega)))
    renamed (natBank_injective _) with y₈ ⟨⟨hres₈, hP₈, hhi₈, hmem₈, -, -⟩, hout₈⟩
  have r₈ : y₈.regs bRes = F₆ := hres₈
  obtain ⟨F₈, hF₈⟩ : ∃ F', y₈.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₈' : SLPAt y₈.mem F₆ (SLP.mul (SLP.mul (SLP.inv tp) (SLP.gen i)) xp) F₈ := by
    rw [← hF₈]; exact hP₈
  have hhi₈' : F₈ ≤ F₆ + SLPMulW.alloc (SLP.mul (SLP.inv tp) (SLP.gen i)).length xp.length := by
    rw [← hF₈]; exact hhi₈
  unfold SLPMulW.alloc at hhi₈'
  simp only [SLP.length_mul, SLP.length_inv, SLP.length_gen] at hhi₈'
  have hlo₈ : F₆ < F₈ := by have := hP₈'.2.1; omega
  have g₈ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ v → r ≠ frontier → y₈.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => (hout₈ r (natBank_ne _ hr)).trans (g₇ r hr h₁ h₂ h₃)
  have m₈F : ∀ c < F, y₈.mem c = y.mem c := fun c hc => by
    rw [hmem₈ c (by omega), m₇F c hc]
  wram_exec [r₈, hF₈]
  refine ⟨by unfold progTime SLPInvW.time SLPGenW.time SLPMulW.time; simp only [SLP.length_mul,
      SLP.length_inv, SLP.length_gen]; omega, by wram_simp; omega, by wram_simp; exact hP₈',
    by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; exact m₈F c hc,
    fun r hr h₁ h₂ h₃ h₄ => by wram_simp; exact g₈ r hr h₂ h₃ h₁⟩


/-- The cells allocated by `perms`. -/
def permAlloc (N : ℕ) : ℕ := 3 * N + 3

/-- **The value of a Schreier generator.** With permutations `σt` at `tperm`, `σs` at `gp` and
`σx` at `pperm` below the frontier `F`, `perms` writes `σt⁻¹ * σs * σx` at an address in `u`, at
or above `F`, within `permTime N` instructions. -/
theorem perms_exec {w : ℕ} (y : Data 76) {N F TM GP XM : ℕ} {σt σs σx : Equiv.Perm (Fin N)}
    (hfr : y.regs frontier = F) (htperm : y.regs tperm = TM) (hgp : y.regs gp = GP)
    (hpperm : y.regs pperm = XM) (ht : PermAt w y.mem TM σt F) (hs : PermAt w y.mem GP σs F)
    (hx : PermAt w y.mem XM σx F) (hfit : Fits w (F + permAlloc N)) :
    ∃ z, ExecWithin w perms y z (permTime N) ∧ F ≤ z.regs u ∧
      PermAt w z.mem (z.regs u) (σt⁻¹ * σs * σx) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + permAlloc N ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ r : Fin 76, 20 ≤ r.val → r ≠ frontier → r ≠ u → z.regs r = y.regs r := by
  unfold permAlloc at hfit ⊢
  unfold perms
  wram_exec [htperm, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bFrontier = F := by subst hy₁; wram_simp
  have e₂ : y₁.regs bPa = TM := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 76, 20 ≤ r.val → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFrontier := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  wram_call (PermInv.exec (y₁.comap (natBank (k := 12) (n := 76) (by norm_num))) (f := F)
      (σ := σt) e₁ (by rw [Data.comap_regs, Data.comap_mem]; exact e₂ ▸ em₁ ▸ ht)
      (hfit.of_le (by unfold PermInv.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F σt⁻¹ F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + PermInv.alloc N := by rw [← hF₂]; exact hhi₂
  unfold PermInv.alloc at hhi₂'
  have hlo₂ : F < F₂ := by have := hP₂'.1; omega
  have g₂ : ∀ r : Fin 76, 20 ≤ r.val → y₂.regs r = y.regs r := fun r hr =>
    (hout₂ r (natBank_ne _ (by omega))).trans (g₁ r hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have gp₂ : y₂.regs gp = GP := (g₂ gp (by decide)).trans hgp
  wram_exec [r₂, hF₂, gp₂]
  refine WP.name fun y₃ hy₃ => ?_
  have e₃ : y₃.regs bFrontier = F₂ := by subst hy₃; wram_simp
  have e₄ : y₃.regs bPa = F := by subst hy₃; wram_simp
  have e₅ : y₃.regs bPb = GP := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFrontier := fun h => by subst h; simp at hr
    rw [← g₂ r hr]
    subst hy₃
    wram_simp
  have hpa₃ : PermAt w y₃.mem (y₃.regs bPa) σt⁻¹ F₂ := by rw [e₄, em₃]; exact hP₂'
  have hpb₃ : PermAt w y₃.mem (y₃.regs bPb) σs F₂ := by
    rw [e₅, em₃]
    exact (hs.mono_mem m₂).mono (by omega)
  wram_call (PermMul.exec (y₃.comap (natBank (k := 12) (n := 76) (by norm_num))) (f := F₂)
      (σ := σt⁻¹) (τ := σs) e₃ hpa₃ hpb₃ (hfit.of_le (by unfold PermMul.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₄' : PermAt w y₄.mem F₂ (σt⁻¹ * σs) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + PermMul.alloc N := by rw [← hF₄]; exact hhi₄
  unfold PermMul.alloc at hhi₄'
  have hlo₄ : F₂ < F₄ := by have := hP₄'.1; omega
  have g₄ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₄.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₄ r (natBank_ne _ (by omega))).trans (g₃ r hr h₁ h₂)
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have pm₄ : y₄.regs pperm = XM :=
    (g₄ pperm (by decide) (by decide) (by decide)).trans hpperm
  wram_exec [r₄, hF₄, pm₄]
  refine WP.name fun y₅ hy₅ => ?_
  have e₆ : y₅.regs bFrontier = F₄ := by subst hy₅; wram_simp
  have e₇ : y₅.regs bPa = F₂ := by subst hy₅; wram_simp
  have e₈ : y₅.regs bPb = XM := by subst hy₅; wram_simp
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have g₅ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₅.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFrontier := fun h => by subst h; simp at hr
    rw [← g₄ r hr h₁ h₂]
    subst hy₅
    wram_simp
  have m₅F : ∀ c < F, y₅.mem c = y.mem c := fun c hc => by
    rw [em₅, m₄ c (by omega), m₂ c hc]
  have hpa₅ : PermAt w y₅.mem (y₅.regs bPa) (σt⁻¹ * σs) F₄ := by rw [e₇, em₅]; exact hP₄'
  have hpb₅ : PermAt w y₅.mem (y₅.regs bPb) σx F₄ := by
    rw [e₈]
    exact (hx.mono_mem m₅F).mono (by omega)
  wram_call (PermMul.exec (y₅.comap (natBank (k := 12) (n := 76) (by norm_num))) (f := F₄)
      (σ := σt⁻¹ * σs) (τ := σx) e₆ hpa₅ hpb₅ (hfit.of_le (by unfold PermMul.alloc; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  have r₆ : y₆.regs bRes = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₆' : PermAt w y₆.mem F₄ (σt⁻¹ * σs * σx) F₆ := by rw [← hF₆]; exact hP₆
  have hhi₆' : F₆ ≤ F₄ + PermMul.alloc N := by rw [← hF₆]; exact hhi₆
  unfold PermMul.alloc at hhi₆'
  have hlo₆ : F₄ < F₆ := by have := hP₆'.1; omega
  have g₆ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ u → r ≠ frontier → y₆.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₆ r (natBank_ne _ (by omega))).trans (g₅ r hr h₁ h₂)
  have m₆F : ∀ c < F, y₆.mem c = y.mem c := fun c hc => by
    rw [hmem₆ c (by omega), m₅F c hc]
  wram_exec [r₆, hF₆]
  refine ⟨by unfold permTime PermInv.time PermMul.time; omega, by wram_simp; omega,
    by wram_simp; exact hP₆', by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; exact m₆F c hc, fun r hr h₁ h₂ => by wram_simp; exact g₆ r hr h₂ h₁⟩


/-- The facts about the orbit computed first: `L` is the orbit list, the memory `m₀` holds it at
`f` with its visited array, and the generators below `f`; the frontier after the orbit is `F₁`. -/
structure Ctx (w : ℕ) (x : Data 76) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (β : Fin N)
    (L : List (Fin N × SLP)) (f F₁ : ℕ) (m₀ : ℕ → ℕ) : Prop where
  hL : L = orbitTransversal S β
  orbit : OrbitListAt w m₀ f S L F₁
  vis : ∀ k (hk : k < L.length), m₀ (f + 1 + 3 * N + (L[k].1 : ℕ)) = k + 1
  gens : PermListAt w m₀ (x.regs pg) S f
  visF : f + 1 + 4 * N ≤ F₁

/-- The shared invariant of the generator loops, for the output list `out` written so far: the
registers, memory below `F₁` (the orbit) unchanged, the header and the pairs of the output array
at `F₁`, with the blocks in `[F₁ + 1 + 2 |L| |S|, frontier)`, and the frontier bound. -/
structure SFrame (w : ℕ) (x : Data 76) {N : ℕ} (S : List (Equiv.Perm (Fin N)))
    (L : List (Fin N × SLP)) (f F₁ : ℕ) (m₀ : ℕ → ℕ) (out : List (Equiv.Perm (Fin N) × SLP))
    (y : Data 76) : Prop where
  r_pg : y.regs pg = x.regs pg
  r_nn : y.regs nn = N
  r_base : y.regs base = f
  r_ns : y.regs ns = S.length
  r_pg1 : y.regs pg1 = x.regs pg + 1
  r_R1 : y.regs R1 = f + 1
  r_V : y.regs V = f + 1 + 3 * N
  r_len : y.regs len = L.length
  r_res : y.regs res = F₁
  r_out1 : y.regs out1 = F₁ + 1
  r_cnt : y.regs cnt = out.length
  r_zero : y.regs zero = 0
  r_one : y.regs one = 1
  mem : ∀ c < F₁, y.mem c = m₀ c
  hdr : y.mem F₁ = L.length * S.length
  pairs : PairsAt w y.mem (F₁ + 1) (F₁ + 1 + 2 * (L.length * S.length)) (y.regs frontier) out
  fr₁ : F₁ + 1 + 2 * (L.length * S.length) ≤ y.regs frontier
  fr₂ : y.regs frontier ≤ F₁ + 1 + 2 * (L.length * S.length) + out.length * genAlloc N

/-- **Appending a pair to the frame.** -/
theorem SFrame.snoc {w : ℕ} {x : Data 76} {N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (Fin N × SLP)} {f F₁ : ℕ} {m₀ : ℕ → ℕ} {out : List (Equiv.Perm (Fin N) × SLP)}
    {y z : Data 76} (hy : SFrame w x S L f F₁ m₀ out y) {g : Equiv.Perm (Fin N)} {P : SLP}
    {U PN : ℕ}
    (zr : ∀ r ∈ [pg, nn, base, ns, pg1, R1, V, len, res, out1, zero, one],
      z.regs r = y.regs r)
    (zcnt : z.regs cnt = out.length + 1) (hcap : out.length + 1 ≤ L.length * S.length)
    (hF₁ : y.regs frontier ≤ z.regs frontier)
    (hF₂ : z.regs frontier ≤ y.regs frontier + genAlloc N)
    (zmem : ∀ c < y.regs frontier, c ≠ F₁ + 1 + 2 * out.length →
      c ≠ F₁ + 1 + 2 * out.length + 1 → z.mem c = y.mem c)
    (z0 : z.mem (F₁ + 1 + 2 * out.length) = U) (z1 : z.mem (F₁ + 1 + 2 * out.length + 1) = PN)
    (hU : y.regs frontier ≤ U) (hUP : PermAt w z.mem U g (z.regs frontier))
    (hPN : y.regs frontier ≤ PN) (hPNP : SLPAt z.mem PN P (z.regs frontier)) :
    SFrame w x S L f F₁ m₀ (out ++ [(g, P)]) z := by
  have hfr₁ := hy.fr₁
  have hfr₂ := hy.fr₂
  have zreg := zr
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at zreg
  obtain ⟨z_pg, z_nn, z_base, z_ns, z_pg1, z_R1, z_V, z_len, z_res, z_out1, z_zero, z_one⟩ :=
    zreg
  have hK : (out ++ [(g, P)]).length * genAlloc N = out.length * genAlloc N + genAlloc N := by
    rw [List.length_append, List.length_singleton, Nat.succ_mul]
  refine ⟨by rw [z_pg, hy.r_pg], by rw [z_nn, hy.r_nn], by rw [z_base, hy.r_base],
    by rw [z_ns, hy.r_ns], by rw [z_pg1, hy.r_pg1], by rw [z_R1, hy.r_R1], by rw [z_V, hy.r_V],
    by rw [z_len, hy.r_len], by rw [z_res, hy.r_res], by rw [z_out1, hy.r_out1],
    by rw [zcnt, List.length_append, List.length_singleton], by rw [z_zero, hy.r_zero],
    by rw [z_one, hy.r_one], fun c hc => ?_, ?_, ?_, by omega, by rw [hK]; omega⟩
  · rw [zmem c (by omega) (by omega) (by omega)]
    exact hy.mem c hc
  · rw [zmem F₁ (by omega) (by omega) (by omega)]
    exact hy.hdr
  · refine (hy.pairs.frame hF₁ (fun c hc₁ hc₂ => zmem c (by omega) (by omega) (by omega))
      (fun c hc₁ hc₂ => zmem c hc₂ (by omega) (by omega))).snoc ?_ ?_ ?_ ?_
    · rw [z0]; omega
    · rw [z0]; exact hUP
    · rw [z1]; omega
    · rw [z1]; exact hPNP

/-- The invariant of the generator loop of the entry `e` after `i` generators. -/
def GenInv (w : ℕ) (x : Data 76) {N : ℕ} (S : List (Equiv.Perm (Fin N)))
    (L : List (Fin N × SLP)) (f F₁ : ℕ) (m₀ : ℕ → ℕ) (e i : ℕ) (y : Data 76) : Prop :=
  ∃ he : e < L.length, SFrame w x S L f F₁ m₀ (schOut S L e i L[e]) y ∧
    y.regs pt = (L[e].1 : ℕ) ∧ y.regs pprog = m₀ (f + 2 + 3 * e) ∧
    y.regs pperm = m₀ (f + 3 + 3 * e)

/-- The program of a Schreier generator, from the transversal entry of the image. -/
theorem schreierProg_eq {N : ℕ} {S : List (Equiv.Perm (Fin N))} {L : List (Fin N × SLP)}
    (hnd : (L.map Prod.fst).Nodup) {x : Fin N × SLP} {i k : ℕ} (hk : k < L.length)
    (hkx : L[k].1 = (S.getD i 1) x.1) :
    schreierProg S L x i = SLP.mul (SLP.mul (SLP.inv L[k].2) (SLP.gen i)) x.2 := by
  unfold schreierProg
  rw [← hkx, transProg_of_mem hnd (List.getElem_mem hk)]

/-- **One Schreier generator.** -/
theorem genBody_step {w : ℕ} {x : Data 76} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {L : List (Fin N × SLP)} {f F₁ : ℕ} {m₀ : ℕ → ℕ} (hC : Ctx w x S β L f F₁ m₀)
    (hfit : Fits w (F₁ + 1 + 2 * (L.length * S.length) + L.length * S.length * genAlloc N))
    {e : ℕ} (y : Data 76) (hy : GenInv w x S L f F₁ m₀ e (y.regs si) y)
    (hlt : y.regs si < S.length) :
    ∃ z, ExecWithin w genBody y z (genTime N) ∧ GenInv w x S L f F₁ m₀ e (y.regs si + 1) z ∧
      z.regs si = y.regs si + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs si = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨he, hF, hpt, hpp, hpm⟩ := hy
  have hLo := hC.hL
  have hnd : (L.map Prod.fst).Nodup := by rw [hLo]; exact nodup_orbitTransversal S β
  have hLN : L.length ≤ N := by rw [hLo]; exact length_orbitTransversal_le S β
  have hlen_out : (schOut S L e i L[e]).length = e * S.length + i :=
    length_schOut S L he.le i L[e]
  have hM : (schOut S L e i L[e]).length + 1 ≤ L.length * S.length := by
    have := Nat.mul_le_mul_right S.length (show e + 1 ≤ L.length from he)
    rw [Nat.succ_mul] at this
    omega
  have hMK : (schOut S L e i L[e]).length * genAlloc N + genAlloc N ≤
      L.length * S.length * genAlloc N := by
    have := Nat.mul_le_mul_right (genAlloc N) hM
    rwa [Nat.succ_mul] at this
  obtain ⟨hOq, hOlen, hOrec⟩ := hC.orbit
  have hgens := hC.gens
  have hσ := hgens.2.2 i hlt
  have hσf := hσ.1
  have hSf := hgens.1
  have hgetD : S.getD i 1 = S[i] := List.getD_eq_getElem _ _ hlt
  obtain ⟨hre1, hre2, hre3⟩ := hOrec e he
  have himgmem : (S.getD i 1) L[e].1 ∈ L.map Prod.fst := by
    have := closed_orbitTransversal S β
    rw [← hLo] at this
    exact this L[e] (List.getElem_mem he) i hlt
  obtain ⟨xk, hxk, hxk1⟩ := List.mem_map.1 himgmem
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hxk
  obtain ⟨hrk1, hrk2, hrk3⟩ := hOrec k hk
  have hvisk := hC.vis k hk
  rw [hxk1, hgetD] at hvisk
  have hFr₁ := hF.fr₁
  have hFr₂ := hF.fr₂
  obtain ⟨Fr, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hFr₁ hFr₂
  have hfF : Fits w (Fr + genAlloc N) := hfit.of_le (by omega)
  have hmemL : ∀ z ∈ L, z ∈ orbitTransversal S β := fun z hz => by rw [← hLo]; exact hz
  have htl : L[k].2.length ≤ 2 * N :=
    length_prog_orbitTransversal_le S β _ (hmemL _ (List.getElem_mem hk))
  have hxl : L[e].2.length ≤ 2 * N :=
    length_prog_orbitTransversal_le S β _ (hmemL _ (List.getElem_mem he))
  have htr := slpRefsLe_orbitTransversal S β _ (hmemL _ (List.getElem_mem hk))
  have hxr := slpRefsLe_orbitTransversal S β _ (hmemL _ (List.getElem_mem he))
  have hmF : ∀ c < F₁, y.mem c = m₀ c := hF.mem
  have hvisF := hC.visF
  have hG : y.mem (x.regs pg + 1 + i) = m₀ (x.regs pg + 1 + i) := hmF _ (by omega)
  have himg : y.mem (m₀ (x.regs pg + 1 + i) + 1 + (L[e].1 : ℕ)) =
      ((S[i] L[e].1 : Fin N) : ℕ) := by
    rw [hmF _ (by have := L[e].1.2; omega)]
    exact hσ.2.2 L[e].1
  have hvis' : y.mem (f + 1 + 3 * N + ((S[i] L[e].1 : Fin N) : ℕ)) = k + 1 := by
    rw [hmF _ (by have := (S[i] L[e].1).2; omega)]
    exact hvisk
  have htp : y.mem (f + 2 + 3 * k) = m₀ (f + 2 + 3 * k) := hmF _ (by omega)
  have htm : y.mem (f + 3 + 3 * k) = m₀ (f + 3 + 3 * k) := hmF _ (by omega)
  have hpg1 := hF.r_pg1
  have hone := hF.r_one
  have hV := hF.r_V
  have hR1 := hF.r_R1
  unfold genBody output
  wram_exec
  wram_call (lookup_exec (w := w) y (P := x.regs pg) (k := k) hpg1 hi hpt hone hV hR1 hG himg
      hvis' htp htm (hfit.of_le (by omega)) (hfit.of_le (by have := L[e].1.2; omega))
      (hfit.of_le (by have := (S[i] L[e].1).2; omega))
      (hfit.of_le (by omega))) with y₁ ⟨hm₁, hgp₁, himg₁, htp₁, htm₁, hr₁⟩
  have hfr₁ : y₁.regs frontier = Fr := by
    rw [hr₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hFr]
  have hsi₁ : y₁.regs si = i := by
    rw [hr₁ si (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hi]
  have hpp₁ : y₁.regs pprog = m₀ (f + 2 + 3 * e) := by
    rw [hr₁ pprog (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpp]
  have hpm₁ : y₁.regs pperm = m₀ (f + 3 + 3 * e) := by
    rw [hr₁ pperm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpm]
  have hm₁F : ∀ c < F₁, y₁.mem c = m₀ c := fun c hc => by rw [hm₁]; exact hmF c hc
  have hktp : SLPAt y₁.mem (m₀ (f + 2 + 3 * k)) L[k].2 Fr :=
    (hrk2.mono_mem hm₁F).mono (by omega)
  have hxtp : SLPAt y₁.mem (m₀ (f + 2 + 3 * e)) L[e].2 Fr :=
    (hre2.mono_mem hm₁F).mono (by omega)
  wram_exec
  wram_call (progs_exec (w := w) y₁ (N := N) hfr₁ htp₁ hsi₁ hpp₁ hktp hxtp htr hxr htl hxl
      (hfF.of_le (by unfold progAlloc genAlloc; omega)))
    with y₂ ⟨hpn₂, hP₂, hlo₂, hhi₂, hmem₂, hr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ p, y₂.regs pnew = p := ⟨_, rfl⟩
  rw [hF₂, hPN] at hP₂
  rw [hF₂] at hlo₂ hhi₂
  rw [hPN] at hpn₂
  have hm₂F : ∀ c < Fr, y₂.mem c = y₁.mem c := hmem₂
  have g₂ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ frontier → r ≠ u → r ≠ v → r ≠ pnew →
      y₂.regs r = y₁.regs r := hr₂
  have tm₂ : y₂.regs tperm = m₀ (f + 3 + 3 * k) :=
    (g₂ tperm (by decide) (by decide) (by decide) (by decide) (by decide)).trans htm₁
  have gp₂ : y₂.regs gp = m₀ (x.regs pg + 1 + i) :=
    (g₂ gp (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgp₁
  have pm₂ : y₂.regs pperm = m₀ (f + 3 + 3 * e) :=
    (g₂ pperm (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpm₁
  have hm₂m : ∀ c < F₁, y₂.mem c = m₀ c := fun c hc => by
    rw [hm₂F c (by omega)]; exact hm₁F c hc
  have hkt₂ : PermAt w y₂.mem (m₀ (f + 3 + 3 * k)) (SLP.eval S L[k].2) F₂ :=
    (hrk3.mono_mem hm₂m).mono (by omega)
  have hσ₂ : PermAt w y₂.mem (m₀ (x.regs pg + 1 + i)) S[i] F₂ :=
    (hσ.mono_mem fun c hc => hm₂m c (by omega)).mono (by omega)
  have hxt₂ : PermAt w y₂.mem (m₀ (f + 3 + 3 * e)) (SLP.eval S L[e].2) F₂ :=
    (hre3.mono_mem hm₂m).mono (by omega)
  wram_exec
  wram_call (perms_exec (w := w) y₂ hF₂ tm₂ gp₂ pm₂ hkt₂ hσ₂ hxt₂
      (hfF.of_le (by unfold progAlloc permAlloc genAlloc at *; omega)))
    with y₃ ⟨hu₃, hP₃, hlo₃, hhi₃, hmem₃, hr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ p, y₃.regs u = p := ⟨_, rfl⟩
  rw [hF₃, hU] at hP₃
  rw [hF₃] at hlo₃ hhi₃
  rw [hU] at hu₃
  have g₃ : ∀ r : Fin 76, 20 ≤ r.val → r ≠ frontier → r ≠ u → y₃.regs r = y₂.regs r := hr₃
  have hm₃F : ∀ c < F₂, y₃.mem c = y₂.mem c := hmem₃
  -- registers for the output step
  have gall : ∀ r : Fin 76, 20 ≤ r.val → r ≠ frontier → r ≠ u → r ≠ v → r ≠ pnew → r ≠ gp →
      r ≠ img → r ≠ a → r ≠ t → r ≠ tprog → r ≠ tperm → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [g₃ r hr h₁ h₂, g₂ r hr h₁ h₂ h₃ h₄, hr₁ r h₅ h₆ h₇ h₈ h₉ h₁₀]
  have cnt₃ : y₃.regs cnt = (schOut S L e i L[e]).length :=
    (gall cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF.r_cnt
  have out₃ : y₃.regs out1 = F₁ + 1 :=
    (gall out1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF.r_out1
  have one₃ : y₃.regs one = 1 :=
    (gall one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF.r_one
  have si₃ : y₃.regs si = i :=
    (gall si (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hi
  have pn₃ : y₃.regs pnew = PN := by
    rw [g₃ pnew (by decide) (by decide) (by decide), hPN]
  have hfo : Fits w (F₁ + 1 + 2 * (schOut S L e i L[e]).length + 1) := hfit.of_le (by omega)
  have hschP : schreierProg S L L[e] i = SLP.mul (SLP.mul (SLP.inv L[k].2) (SLP.gen i)) L[e].2 :=
    schreierProg_eq hnd hk hxk1
  have hschG : SLP.eval S (schreierProg S L L[e] i) =
      (SLP.eval S L[k].2)⁻¹ * S[i] * SLP.eval S L[e].2 := by
    rw [hschP, SLP.eval_mul, SLP.eval_mul, SLP.eval_inv, SLP.eval_gen, hgetD]
  have hcells : F₁ + 1 + 2 * (schOut S L e i L[e]).length + 1 <
      F₁ + 1 + 2 * (L.length * S.length) := by omega
  wram_exec [cnt₃, out₃, one₃, si₃, pn₃, hU]
  refine ⟨by unfold genTime; omega, ⟨he, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
  · rw [schOut_succ]
    refine SFrame.snoc (U := U) (PN := PN) hF ?_ (by wram_simp [cnt₃]) hM
      (by wram_simp; omega) (by wram_simp; unfold progAlloc permAlloc genAlloc at *; omega)
      (fun c hc h₁ h₂ => ?_) (by wram_simp) (by wram_simp) (by omega) ?_ (by omega) ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · wram_simp
        exact gall _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
    · wram_simp
      rw [hm₃F c (by omega), hm₂F c (by omega), hm₁]
    · wram_simp
      rw [hschG, hF₃]
      refine hP₃.frame fun c hc₁ hc₂ => ?_
      simp (disch := omega) only [Function.update_of_ne]
    · wram_simp
      rw [hschP, hF₃]
      refine (hP₂.frame fun c hc₁ hc₂ => ?_).mono (by omega)
      simp (disch := omega) only [Function.update_of_ne]
      exact hm₃F c hc₂
  · wram_simp
    rw [gall pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hpt
  · wram_simp
    rw [gall pprog (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hpp
  · wram_simp
    rw [gall pperm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hpm


/-- The output before an entry does not depend on the entry passed. -/
theorem schOut_zero {N : ℕ} (S : List (Equiv.Perm (Fin N))) (L : List (Fin N × SLP)) (e : ℕ)
    (x x' : Fin N × SLP) : schOut S L e 0 x = schOut S L e 0 x' := rfl

/-- The invariant of the entry loop after the entries before `e`. -/
def EntInv (w : ℕ) (x : Data 76) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (β : Fin N)
    (L : List (Fin N × SLP)) (f F₁ : ℕ) (m₀ : ℕ → ℕ) (e : ℕ) (y : Data 76) : Prop :=
  e ≤ L.length ∧ SFrame w x S L f F₁ m₀ (schOut S L e 0 (β, [])) y

/-- The instruction bound of one entry with `s` generators. -/
def entryTime (N s : ℕ) : ℕ := s * (genTime N + 2) + 12

/-- The generator loop does not write the entry index and the inputs. -/
theorem genLoop_preserves : genLoop.Preserves ei ∧ genLoop.Preserves bp := by
  decide

/-- **One entry.** -/
theorem entryBody_step {w : ℕ} {x : Data 76} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N}
    {L : List (Fin N × SLP)} {f F₁ : ℕ} {m₀ : ℕ → ℕ} (hC : Ctx w x S β L f F₁ m₀)
    (hfit : Fits w (F₁ + 1 + 2 * (L.length * S.length) + L.length * S.length * genAlloc N))
    (y : Data 76) (hy : EntInv w x S β L f F₁ m₀ (y.regs ei) y) (hlt : y.regs ei < L.length) :
    ∃ z, ExecWithin w entryBody y z (entryTime N S.length) ∧
      EntInv w x S β L f F₁ m₀ (y.regs ei + 1) z ∧ z.regs ei = y.regs ei + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ei = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨-, hF⟩ := hy
  obtain ⟨hOq, hOlen, hOrec⟩ := hC.orbit
  obtain ⟨hre1, hre2, hre3⟩ := hOrec e hlt
  have hmF := hF.mem
  have hLN : L.length ≤ N := by rw [hC.hL]; exact length_orbitTransversal_le S β
  have h3e : f + 1 + (e + e + e) = f + 1 + 3 * e := by omega
  have e0 : y.mem (f + 1 + (e + e + e)) = (L[e].1 : ℕ) := by
    rw [h3e, hmF _ (by omega)]; exact hre1
  have hfa : Fits w (f + 1 + (e + e + e) + 1 + 1) := hfit.of_le (by omega)
  have hR1 := hF.r_R1
  have hone := hF.r_one
  unfold entryBody
  wram_exec [he, hR1, hone, e0]
  refine WP.name fun y₁ hy₁ => ?_
  have hsi₁ : y₁.regs si = 0 := by subst hy₁; wram_simp
  have hP : GenInv w x S L f F₁ m₀ e (y₁.regs si) y₁ := by
    rw [hsi₁]
    refine ⟨hlt, ?_, by subst hy₁; wram_simp, ?_, ?_⟩
    · rw [schOut_zero S L e L[e] (β, [])]
      subst hy₁
      exact ⟨by wram_simp [hF.r_pg], by wram_simp [hF.r_nn], by wram_simp [hF.r_base],
        by wram_simp [hF.r_ns], by wram_simp [hF.r_pg1], by wram_simp [hF.r_R1],
        by wram_simp [hF.r_V], by wram_simp [hF.r_len], by wram_simp [hF.r_res],
        by wram_simp [hF.r_out1], by wram_simp [hF.r_cnt], by wram_simp [hF.r_zero],
        by wram_simp [hF.r_one], by wram_simp; exact hF.mem, by wram_simp; exact hF.hdr,
        by wram_simp; exact hF.pairs, by wram_simp; exact hF.fr₁, by wram_simp; exact hF.fr₂⟩
    · subst hy₁
      wram_simp
      rw [show f + 1 + (e + e + e) + 1 = f + 2 + 3 * e by omega, hmF _ (by omega)]
    · subst hy₁
      wram_simp
      rw [show f + 1 + (e + e + e) + 1 + 1 = f + 3 + 3 * e by omega, hmF _ (by omega)]
  obtain ⟨z, hz, hfin, -⟩ :=
    ExecWithin.loop_count (index := si) (limit := ns) (body := genBody)
      (GenInv w x S L f F₁ m₀ e) (fun y hy => hy.2.1.r_ns) (genBody_step hC hfit)
      (by rw [hsi₁]; exact Nat.zero_le _) hP
  unfold GenInv at hfin
  obtain ⟨he', hzF, -, -, -⟩ := hfin
  have hz_ei : z.regs ei = y₁.regs ei := hz.regs_eq genLoop_preserves.1
  rw [hsi₁, Nat.sub_zero] at hz
  rw [schOut_next S L hlt (β, [])] at hzF
  refine WP.of_execWithin hz ?_
  have ei₁ : z.regs ei = e := by rw [hz_ei]; subst hy₁; wram_simp [he]
  have one₁ : z.regs one = 1 := hzF.r_one
  wram_exec [ei₁, one₁]
  refine ⟨by unfold entryTime; omega, ⟨by omega, ?_⟩, by wram_simp⟩
  exact ⟨by wram_simp [hzF.r_pg], by wram_simp [hzF.r_nn], by wram_simp [hzF.r_base],
    by wram_simp [hzF.r_ns], by wram_simp [hzF.r_pg1], by wram_simp [hzF.r_R1],
    by wram_simp [hzF.r_V], by wram_simp [hzF.r_len], by wram_simp [hzF.r_res],
    by wram_simp [hzF.r_out1], by wram_simp [hzF.r_cnt], by wram_simp [hzF.r_zero],
    by wram_simp [hzF.r_one], by wram_simp; exact hzF.mem, by wram_simp; exact hzF.hdr,
    by wram_simp; exact hzF.pairs, by wram_simp; exact hzF.fr₁, by wram_simp; exact hzF.fr₂⟩

/-- The instruction bound for degree `N` and `s` generators. -/
def time (N s : ℕ) : ℕ := OrbitTransversalW.time N s + N * (entryTime N s + 2) + 25

/-- The cells allocated at the frontier for degree `N` and `s` generators: the orbit, the output
array of at most `N s` pairs, and `genAlloc N` cells per generator. -/
def alloc (N s : ℕ) : ℕ := OrbitTransversalW.alloc N + 1 + N * s * (2 + genAlloc N)

/-- The instruction bound in closed form: `N s (234 N + 401) + 52 N + 67`. -/
theorem time_eq (N s : ℕ) : time N s = N * s * (234 * N + 401) + 52 * N + 67 := by
  unfold time entryTime genTime progTime permTime OrbitTransversalW.time
  ring

/-- The allocation bound in closed form: `7 N² + 16 N + 4 + N s (27 N + 34)`. -/
theorem alloc_eq (N s : ℕ) : alloc N s = 7 * N * N + 16 * N + 4 + N * s * (27 * N + 34) := by
  unfold alloc genAlloc OrbitTransversalW.alloc OrbitTransversalW.entryAlloc
  ring


/-- The entry loop does not write the base point register. -/
theorem entryLoop_preserves : entryLoop.Preserves bp := by
  decide

/-- **Schreier generators** (refines `schreier`). With generators `S` of degree `N` at `pg`
(`PermListAt`) below the frontier `f`, `N` in `nn`, a point `β` in `bp`, and `f + alloc N |S|`
fitting a word, the program computes the orbit with transversal of `β` (`OrbitTransversalW`, at
`f`) and then writes, at the address left in `res`, the list `schreier S β` of the Schreier
generators `t_{sδ}⁻¹ s t_δ` with their programs over `S`, exactly and in the same order
(`PermProgListAt`; each permutation is computed with `PermInv` and `PermMul` from the
transversal permutations, each program with `SLPInvW`, `SLPGenW` and `SLPMulW`), within
`time N |S|` instructions. All new cells lie in `[f, f + alloc N |S|)`. Memory below `f` and the
registers `pg`, `nn`, `bp` are unchanged. -/
theorem exec {w : ℕ} (x : Data 76) {N : ℕ} {S : List (Equiv.Perm (Fin N))} {β : Fin N} {f : ℕ}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hb : x.regs bp = (β : ℕ))
    (hS : PermListAt w x.mem (x.regs pg) S f) (hfit : Fits w (f + alloc N S.length)) :
    ∃ y, ExecWithin w program x y (time N S.length) ∧
      PermProgListAt w y.mem (y.regs res) (schreier S β) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc N S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pg = x.regs pg ∧ y.regs nn = N ∧ y.regs bp = (β : ℕ) := by
  have hal : alloc N S.length =
      OrbitTransversalW.alloc N + 1 + N * S.length * (2 + genAlloc N) := rfl
  have hfOT : Fits w (f + OrbitTransversalW.alloc N) := hfit.of_le (by omega)
  have hSf := hS.1
  have hSlen := hS.2.1
  unfold program setup
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs oFr = f := by subst hy₁; wram_simp [hf]
  have e₂ : y₁.regs oNn = N := by subst hy₁; wram_simp [hn]
  have e₃ : y₁.regs oBp = (β : ℕ) := by subst hy₁; wram_simp [hb]
  have e₄ : y₁.regs oPg = x.regs pg := by subst hy₁; wram_simp
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 76, 47 ≤ r.val → r ≠ base → y₁.regs r = x.regs r := by
    intro r hr h₁
    have n₁ : r ≠ oPg := fun h => by subst h; simp at hr
    have n₂ : r ≠ oNn := fun h => by subst h; simp at hr
    have n₃ : r ≠ oBp := fun h => by subst h; simp at hr
    have n₄ : r ≠ oFr := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  have base₁ : y₁.regs base = f := by subst hy₁; wram_simp [hf]
  wram_call (OrbitTransversalW.exec (y₁.comap (natBank (k := 47) (n := 76) (by norm_num)))
      (f := f) (N := N) (S := S) (β := β) e₁ e₂ e₃
      (by show PermListAt w y₁.mem (y₁.regs oPg) S f; rw [e₄, em₁]; exact hS) hfOT)
    renamed (natBank_injective _) with y₂ ⟨⟨-, hO₂, hvis₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₂.regs oFr = F := ⟨_, rfl⟩
  have hO₂' : OrbitListAt w y₂.mem f S (orbitTransversal S β) F₁ := by rw [← hF₁]; exact hO₂
  have hlo₂' : f + 1 + 4 * N ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ f + OrbitTransversalW.alloc N := by rw [← hF₁]; exact hhi₂
  have g₂ : ∀ r : Fin 76, 47 ≤ r.val → r ≠ base → y₂.regs r = x.regs r := fun r hr h₁ =>
    (hout₂ r (natBank_ne _ hr)).trans (g₁ r hr h₁)
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  set L := orbitTransversal S β with hL
  have hLN : L.length ≤ N := length_orbitTransversal_le S β
  have hM : L.length * S.length ≤ N * S.length := Nat.mul_le_mul_right _ hLN
  have hMK : L.length * S.length * (2 + genAlloc N) ≤ N * S.length * (2 + genAlloc N) :=
    Nat.mul_le_mul_right _ hM
  have hMK' : L.length * S.length * (2 + genAlloc N) =
      2 * (L.length * S.length) + L.length * S.length * genAlloc N := by ring
  have pg₂ : y₂.regs pg = x.regs pg := g₂ pg (by decide) (by decide)
  have nn₂ : y₂.regs nn = N := (g₂ nn (by decide) (by decide)).trans hn
  have bs₂ : y₂.regs base = f := (hout₂ base (natBank_ne _ (by decide))).trans base₁
  have hns₂ : y₂.mem (x.regs pg) = S.length := by rw [m₂ _ (by omega), hSlen]
  have hlen₂ : y₂.mem f = L.length := hO₂'.2.1
  have hfM : Fits w (F₁ + 1 + 2 * (L.length * S.length)) := hfit.of_le (by omega)
  have hfN : Fits w (f + 1 + 3 * N) := hfit.of_le (by omega)
  have hfpg : Fits w (x.regs pg + 1) := hfit.of_le (by omega)
  wram_exec [hF₁, pg₂, nn₂, bs₂, hns₂, hlen₂]
  refine WP.name fun y₃ hy₃ => ?_
  have hC : Ctx w x S β L f F₁ y₂.mem :=
    ⟨hL, hO₂', hvis₂, hS.mono_mem m₂, hlo₂'⟩
  have hI₃ : EntInv w x S β L f F₁ y₂.mem (y₃.regs ei) y₃ := by
    have hei : y₃.regs ei = 0 := by subst hy₃; wram_simp
    rw [hei]
    subst hy₃
    exact ⟨Nat.zero_le _, by wram_simp [pg₂], by wram_simp [nn₂], by wram_simp [bs₂],
      by wram_simp [hns₂], by wram_simp [pg₂], by wram_simp [bs₂], by wram_simp [bs₂]; omega,
      by wram_simp [hlen₂], by wram_simp [hF₁], by wram_simp [hF₁], by wram_simp; rfl,
      by wram_simp, by wram_simp, fun c hc => by wram_simp, by wram_simp,
      fun k hk => by simp [schOut] at hk, by wram_simp; omega, by wram_simp; simp [schOut]; omega⟩
  obtain ⟨y₄, hy₄, ⟨-, hF₄⟩, -⟩ :=
    ExecWithin.loop_count (index := ei) (limit := len) (body := entryBody)
      (EntInv w x S β L f F₁ y₂.mem) (fun y hy => hy.2.r_len)
      (entryBody_step hC (hfit.of_le (by omega)))
      (by subst hy₃; wram_simp; omega) hI₃
  have hbp₄ : y₄.regs bp = y₃.regs bp := hy₄.regs_eq entryLoop_preserves
  have hei₃ : y₃.regs ei = 0 := by subst hy₃; wram_simp
  rw [hei₃, Nat.sub_zero] at hy₄
  rw [schOut_end] at hF₄
  have hsch : schreierGens S L = schreier S β := rfl
  rw [hsch] at hF₄
  have hlsch : (schreier S β).length = L.length * S.length := length_schreier S β
  have hLT : L.length * (entryTime N S.length + 2) ≤ N * (entryTime N S.length + 2) :=
    Nat.mul_le_mul_right _ hLN
  refine WP.of_execWithin hy₄ ⟨by unfold time; omega, ⟨?_, ?_, fun k hk => ?_⟩, ?_, ?_,
    fun c hc => ?_, hF₄.r_pg, hF₄.r_nn, ?_⟩
  · rw [hF₄.r_res, hlsch]
    exact hF₄.fr₁
  · rw [hF₄.r_res, hlsch]
    exact hF₄.hdr
  · rw [hF₄.r_res]
    obtain ⟨-, h2, -, h4⟩ := hF₄.pairs k hk
    exact ⟨h2, by rw [show F₁ + 2 + 2 * k = F₁ + 1 + 2 * k + 1 by omega]; exact h4⟩
  · rw [hF₄.r_res]
    omega
  · have := hF₄.fr₂
    rw [hlsch] at this
    omega
  · rw [hF₄.mem c (by omega)]
    exact m₂ c hc
  · rw [hbp₄]
    subst hy₃
    wram_simp
    rw [g₂ bp (by decide) (by decide)]
    exact hb

/-- **Schreier generators on renamed registers.** `SchreierW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` keep their
contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 76 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {S : List (Equiv.Perm (Fin N))} {β : Fin N} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hn : x.regs (g nn) = N) (hb : x.regs (g bp) = (β : ℕ))
    (hS : PermListAt w x.mem (x.regs (g pg)) S f) (hfit : Fits w (f + alloc N S.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N S.length) ∧
      PermProgListAt w y.mem (y.regs (g res)) (schreier S β) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ y.regs (g frontier) ≤ f + alloc N S.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g nn) = N ∧ y.regs (g bp) = (β : ℕ) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hb hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end SchreierW


/-! ### Pruning through a membership oracle -/

section PruneFacts

open Algorithm Algorithm.PermGroup

variable {N : ℕ}

/-- The indices kept by pruning the list `ps`: `pruneBy` on the indices `0, …, |ps| - 1`. -/
def pruneIdx (O : MembershipOracle) (ps : List (Equiv.Perm (Fin N))) : List ℕ :=
  pruneBy O (fun k => ps.getD k 1) (List.range ps.length)

/-- Pruning commutes with maps. -/
theorem pruneBy_map {α γ : Type*} (O : MembershipOracle) (f : γ → Equiv.Perm (Fin N))
    (g : α → γ) (l : List α) : pruneBy O f (l.map g) = (pruneBy O (f ∘ g) l).map g := by
  have key : ∀ (l acc : List α), (l.map g).foldl (pruneStep O f) (acc.map g) =
      (l.foldl (pruneStep O (f ∘ g)) acc).map g := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x l ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hstep : pruneStep O f (acc.map g) (g x) = (pruneStep O (f ∘ g) acc x).map g := by
        unfold pruneStep
        rw [List.map_map]
        show (if (O.run (acc.map (f ∘ g)) (f (g x))).isNone then acc.map g ++ [g x]
            else acc.map g) =
          (if (O.run (acc.map (f ∘ g)) (f (g x))).isNone then acc ++ [x] else acc).map g
        split_ifs <;> simp
      rw [hstep, ih]
  have := key l []
  simp only [List.map_nil] at this
  exact this

/-- Pruning depends only on the values of `f` on the list. -/
theorem pruneBy_congr {α : Type*} (O : MembershipOracle) {f₁ f₂ : α → Equiv.Perm (Fin N)}
    {l : List α} (h : ∀ x ∈ l, f₁ x = f₂ x) : pruneBy O f₁ l = pruneBy O f₂ l := by
  have key : ∀ (l' acc : List α), (∀ x ∈ l', f₁ x = f₂ x) → (∀ x ∈ acc, f₁ x = f₂ x) →
      l'.foldl (pruneStep O f₁) acc = l'.foldl (pruneStep O f₂) acc := by
    intro l'
    induction l' with
    | nil => intro acc _ _; rfl
    | cons x l' ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      have hmap : acc.map f₁ = acc.map f₂ := List.map_congr_left hacc
      have hx : f₁ x = f₂ x := hl x List.mem_cons_self
      have hstep : pruneStep O f₁ acc x = pruneStep O f₂ acc x := by
        unfold pruneStep
        rw [hmap, hx]
      rw [hstep]
      refine ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) fun y hy => ?_
      unfold pruneStep at hy
      split_ifs at hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact hacc y hy
        · rw [List.mem_singleton] at hy
          subst hy
          exact hx
      · exact hacc y hy
  exact key l [] h (by simp)

/-- A list is its entries at the indices `0, …, |l| - 1`. -/
private theorem map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun k => l.getD k d) = l := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]

/-- **Pruning by indices.** For any list `L` and map `f` to permutations, `pruneBy O f L` keeps
exactly the entries of `L` at the indices `pruneIdx O (L.map f)`. -/
theorem pruneBy_eq_map_pruneIdx {α : Type*} (O : MembershipOracle)
    (f : α → Equiv.Perm (Fin N)) (L : List α) (d : α) :
    pruneBy O f L = (pruneIdx O (L.map f)).map (fun k => L.getD k d) := by
  have h1 : pruneBy O f L = pruneBy O f ((List.range L.length).map (fun k => L.getD k d)) := by
    rw [map_getD_range]
  rw [h1, pruneBy_map]
  unfold pruneIdx
  rw [List.length_map]
  have h2 : pruneBy O (f ∘ fun k => L.getD k d) (List.range L.length) =
      pruneBy O (fun k => (L.map f).getD k 1) (List.range L.length) := by
    refine pruneBy_congr O fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk), List.getElem_map]
  rw [h2]

/-- `prune` keeps the permutations at the indices `pruneIdx`. -/
theorem prune_eq_map_pruneIdx (O : MembershipOracle) (ps : List (Equiv.Perm (Fin N))) :
    prune O ps = (pruneIdx O ps).map (fun k => ps.getD k 1) := by
  rw [prune, pruneBy_eq_map_pruneIdx O id ps 1, List.map_id]

/-- The indices kept from `0, …, n - 1` are below `n`. -/
theorem lt_of_mem_pruneBy_range (O : MembershipOracle) (h : ℕ → Equiv.Perm (Fin N)) {n k : ℕ}
    (hk : k ∈ pruneBy O h (List.range n)) : k < n :=
  List.mem_range.1 ((sublist_pruneBy O h _).subset hk)

/-- One more index. -/
theorem pruneBy_range_succ (O : MembershipOracle) (h : ℕ → Equiv.Perm (Fin N)) (n : ℕ) :
    pruneBy O h (List.range (n + 1)) = pruneStep O h (pruneBy O h (List.range n)) n := by
  rw [List.range_succ, pruneBy_append_singleton]

/-- The polynomial bound is monotone in the size. -/
theorem membership_citedPolyBound_le (c : ℕ) {s s' : ℕ} (h : s ≤ s') :
    citedPolyBound c s ≤ citedPolyBound c s' :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

end PruneFacts

/-- **Constructive membership on the word RAM** ([KL90, Secs. 3–4, 9], the cited Schreier–Sims
method, as a contract in the conventions of `WordRAM/OracleContracts.lean`): a program computing
`MembershipOracle.run` within `(c (s + 1))^c` instructions, `s = N + |S|` (`permListsSize`). On
generators `S` (`PermListAt` at `pS`) and an element `g` (`PermAt` at `pg`), it sets `flag` to `0`
if `O.run S g = none` (`g ∉ ⟨S⟩`), and to `1` with a program `O.run S g = some P` (`SLPAt`, possibly
sharing data below the frontier) at the address in `res` otherwise. -/
structure MembershipCode (O : Algorithm.MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `S` (`PermListAt`). -/
  pS : Fin r
  /-- Input: a pointer to the element `g` (`PermAt`). -/
  pg : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: `1` if `g ∈ ⟨S⟩` and `0` otherwise. -/
  flag : Fin r
  /-- Output: a pointer to the program `P` when `O.run S g = some P` (`SLPAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pS, pg, beta, half, frontier, flag, res].Nodup
  /-- The constant of the time bound. -/
  c : ℕ
  /-- The length of a returned program is within the bound. -/
  run_size : ∀ {N : ℕ} (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N))
    (P : Algorithm.SLP), O.run S g = some P → P.length ≤ citedPolyBound c (permListsSize [S])
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {g : Equiv.Perm (Fin N)}, 2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 →
    x.regs frontier = f → PermListAt w x.mem (x.regs pS) S f → PermAt w x.mem (x.regs pg) g f →
    Fits w (f + citedPolyBound c (permListsSize [S])) →
    CitedRun w code x frontier [pS, pg, beta, half] f (citedPolyBound c (permListsSize [S]))
      fun y => match O.run S g with
        | none => y.regs flag = 0
        | some P => y.regs flag = 1 ∧ SLPAt y.mem (y.regs res) P (y.regs frontier)

/-- `MembershipCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem MembershipCode.exec_rename {O : Algorithm.MembershipOracle} (C : MembershipCode O)
    {r' : ℕ} {g : Fin C.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} {σ : Equiv.Perm (Fin N)} (hw : 2 ≤ w)
    (hbeta : x.regs (g C.beta) = radix w) (hhalf : x.regs (g C.half) = w / 2)
    (hf : x.regs (g C.frontier) = f) (hS : PermListAt w x.mem (x.regs (g C.pS)) S f)
    (hσ : PermAt w x.mem (x.regs (g C.pg)) σ f)
    (hfit : Fits w (f + citedPolyBound C.c (permListsSize [S]))) :
    CitedRunIn g w C.code x C.frontier [C.pS, C.pg, C.beta, C.half] f
      (citedPolyBound C.c (permListsSize [S]))
      fun y => match O.run S σ with
        | none => y.regs C.flag = 0
        | some P => y.regs C.flag = 1 ∧ SLPAt y.mem (y.regs C.res) P (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hS hσ hfit).rename hg


namespace PruneW

open Algorithm Algorithm.PermGroup

variable {O : MembershipOracle} {C : MembershipCode O}

/-- The address of the list `ps` (`PermListAt`; preserved). -/
abbrev pl : Fin (C.r + 16) := ⟨C.r, by omega⟩
/-- Holds `radix w` (preserved; passed to the oracle). -/
abbrev beta : Fin (C.r + 16) := ⟨C.r + 1, by omega⟩
/-- Holds `w / 2` (preserved; passed to the oracle). -/
abbrev half : Fin (C.r + 16) := ⟨C.r + 2, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (C.r + 16) := ⟨C.r + 3, by omega⟩
/-- The result: the address of the kept permutations, the initial frontier. -/
abbrev res : Fin (C.r + 16) := ⟨C.r + 4, by omega⟩
/-- The length of `ps`. -/
abbrev n : Fin (C.r + 16) := ⟨C.r + 5, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (C.r + 16) := ⟨C.r + 6, by omega⟩
/-- The number of kept entries. -/
abbrev cnt : Fin (C.r + 16) := ⟨C.r + 7, by omega⟩
/-- The address of the length cell of the kept indices. -/
abbrev ip : Fin (C.r + 16) := ⟨C.r + 8, by omega⟩
/-- The frontier passed to the oracle (its scratch is reused by every call). -/
abbrev F0 : Fin (C.r + 16) := ⟨C.r + 9, by omega⟩
/-- The address of the current permutation. -/
abbrev a : Fin (C.r + 16) := ⟨C.r + 10, by omega⟩
/-- Scratch. -/
abbrev t : Fin (C.r + 16) := ⟨C.r + 11, by omega⟩
/-- Constant one. -/
abbrev one : Fin (C.r + 16) := ⟨C.r + 12, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (C.r + 16) := ⟨C.r + 13, by omega⟩
/-- The address of the first pointer of `ps`. -/
abbrev pl1 : Fin (C.r + 16) := ⟨C.r + 14, by omega⟩
/-- The oracle's generators register. -/
abbrev opS : Fin (C.r + 16) := Fin.castAdd 16 C.pS
/-- The oracle's element register. -/
abbrev opg : Fin (C.r + 16) := Fin.castAdd 16 C.pg
/-- The oracle's radix register. -/
abbrev obeta : Fin (C.r + 16) := Fin.castAdd 16 C.beta
/-- The oracle's half-width register. -/
abbrev ohalf : Fin (C.r + 16) := Fin.castAdd 16 C.half
/-- The oracle's frontier register. -/
abbrev ofr : Fin (C.r + 16) := Fin.castAdd 16 C.frontier
/-- The oracle's flag register. -/
abbrev oflag : Fin (C.r + 16) := Fin.castAdd 16 C.flag

/-- Keep the current entry: its pointer and its index. -/
def keep (C : MembershipCode O) : Code .standard (C.r + 16) := ram[
  t ← res + one; t ← t + cnt; *t ← a; t ← ip + one; t ← t + cnt; *t ← kk; cnt ← cnt + one;
  *res ← cnt ]

/-- One entry: ask the oracle whether it lies in the group generated by the kept entries. -/
def body (C : MembershipCode O) : Code .standard (C.r + 16) := ram[
  a ← pl1 + kk; a ← *a; opS ← res; opg ← a; obeta ← beta; ohalf ← half; ofr ← F0;
  ⟪C.code.rename (Fin.castAdd 16)⟫; t ← oflag;
  if t = zero then [ ⟪keep C⟫ ] else [ t ← t ]; kk ← kk + one ]

/-- All entries. -/
def loop (C : MembershipCode O) : Code .standard (C.r + 16) := .loop (.lt kk n) (body C)

/-- Reserve the kept pointers (`|ps| + 1` cells) and the kept indices (`|ps| + 1` cells) at the
frontier, run the oracle on each entry with the kept entries so far (its scratch above both
arrays), and write the lengths. -/
def program (C : MembershipCode O) : Code .standard (C.r + 16) := ram[
  one ← #1; zero ← #0; res ← frontier; n ← *pl; pl1 ← pl + one; *res ← zero;
  ip ← res + one; ip ← ip + n; t ← ip + one; F0 ← t + n; cnt ← #0; kk ← #0; ⟪loop C⟫;
  *ip ← cnt; frontier ← F0 ]

/-- The instruction bound of one entry, for degree `N` and `m` entries. -/
def bodyTime (C : MembershipCode O) (N m : ℕ) : ℕ := citedPolyBound C.c (N + m) + 18

/-- The instruction bound for degree `N` and `m` entries. -/
def time (C : MembershipCode O) (N m : ℕ) : ℕ := m * (bodyTime C N m + 2) + 16

/-- The cells used above the frontier for degree `N` and `m` entries: the two arrays and the
scratch of one oracle call. -/
def alloc (C : MembershipCode O) (N m : ℕ) : ℕ := 2 + 2 * m + citedPolyBound C.c (N + m)

/-- The invariant after `k` entries, with `K` the indices kept so far. -/
def Inv (C : MembershipCode O) (w : ℕ) (x : Data (C.r + 16)) {N : ℕ}
    (ps : List (Equiv.Perm (Fin N))) (f : ℕ) (k : ℕ) (y : Data (C.r + 16)) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧
    y.regs n = ps.length ∧
    y.regs cnt = (pruneBy O (fun j => ps.getD j 1) (List.range k)).length ∧
    y.regs ip = f + 1 + ps.length ∧ y.regs F0 = f + 2 + 2 * ps.length ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧ y.regs pl1 = x.regs pl + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = (pruneBy O (fun j => ps.getD j 1) (List.range k)).length ∧
    ∀ j (hj : j < (pruneBy O (fun j => ps.getD j 1) (List.range k)).length),
      y.mem (f + 1 + j) =
          x.mem (x.regs pl + 1 + (pruneBy O (fun j => ps.getD j 1) (List.range k))[j]) ∧
        y.mem (f + 2 + ps.length + j) = (pruneBy O (fun j => ps.getD j 1) (List.range k))[j]


/-- The size of a single list of permutations. -/
theorem permListsSize_singleton {N : ℕ} (S : List (Equiv.Perm (Fin N))) :
    permListsSize [S] = N + S.length := by
  simp [permListsSize]

/-- The registers above the oracle's bank are outside its image. -/
theorem castAdd_ne_own (C : MembershipCode O) {i : ℕ} (hi : C.r + i < C.r + 16)
    (k : Fin C.r) : Fin.castAdd 16 k ≠ ⟨C.r + i, hi⟩ := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd] at this
  omega

/-- The oracle's role registers are distinct in the bank. -/
theorem roles_ne (C : MembershipCode O) :
    opS (C := C) ≠ opg ∧ opS (C := C) ≠ obeta ∧ opS (C := C) ≠ ohalf ∧ opS (C := C) ≠ ofr ∧
      opS (C := C) ≠ oflag ∧ opg (C := C) ≠ obeta ∧ opg (C := C) ≠ ohalf ∧
      opg (C := C) ≠ ofr ∧ opg (C := C) ≠ oflag ∧ obeta (C := C) ≠ ohalf ∧
      obeta (C := C) ≠ ofr ∧ obeta (C := C) ≠ oflag ∧ ohalf (C := C) ≠ ofr ∧
      ohalf (C := C) ≠ oflag ∧ ofr (C := C) ≠ oflag := by
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, -⟩, ⟨n23, n24, n25, n26, -⟩, ⟨n34, n35, n36, -⟩,
    ⟨n45, n46, -⟩, ⟨n56, -⟩, -, -⟩ := hnd
  have inj := Fin.castAdd_injective C.r 16
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n23, inj.ne n24,
    inj.ne n25, inj.ne n26, inj.ne n34, inj.ne n35, inj.ne n36, inj.ne n45, inj.ne n46,
    inj.ne n56⟩

/-- **One entry.** -/
theorem body_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {x : Data (C.r + 16)} {N : ℕ}
    {ps : List (Equiv.Perm (Fin N))} {f : ℕ} (hps : PermListAt w x.mem (x.regs pl) ps f)
    (hfit : Fits w (f + alloc C N ps.length)) (y : Data (C.r + 16))
    (hy : Inv C w x ps f (y.regs kk) y) (hlt : y.regs kk < ps.length) :
    ∃ z, ExecWithin w (body C) y z (bodyTime C N ps.length) ∧
      Inv C w x ps f (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpl, hbeta, hhalf, hres, hn, hcnt, hip, hF0, hone, hzero, hpl1, hmem, hlen, hcells⟩ := hy
  have hKlt : ∀ j ∈ pruneBy O (fun j => ps.getD j 1) (List.range k), j < k :=
    fun j hj => lt_of_mem_pruneBy_range O _ hj
  have hKlen : (pruneBy O (fun j => ps.getD j 1) (List.range k)).length ≤ k := by
    have := (sublist_pruneBy O (fun j => ps.getD j 1) (List.range k)).length_le
    rwa [List.length_range] at this
  generalize hKdef : pruneBy O (fun j => ps.getD j 1) (List.range k) = K at *
  have hSf := hps.1
  have hSlen := hps.2.1
  have hal : alloc C N ps.length = 2 + 2 * ps.length + citedPolyBound C.c (N + ps.length) := rfl
  have hcpb : citedPolyBound C.c (N + K.length) ≤ citedPolyBound C.c (N + ps.length) :=
    membership_citedPolyBound_le C.c (by omega)
  -- the kept permutations
  have hkept : PermListAt w y.mem f (K.map fun j => ps.getD j 1) (f + 2 + 2 * ps.length) := by
    refine ⟨by rw [List.length_map]; omega, by rw [List.length_map]; exact hlen, fun j hj => ?_⟩
    rw [List.length_map] at hj
    have hKj : K[j] < ps.length := by have := hKlt K[j] (List.getElem_mem hj); omega
    rw [(hcells j hj).1, List.getElem_map, List.getD_eq_getElem _ _ hKj]
    exact ((hps.2.2 K[j] hKj).mono_mem hmem).mono (by omega)
  have hPk : PermAt w y.mem (x.mem (x.regs pl + 1 + k)) ps[k] (f + 2 + 2 * ps.length) :=
    ((hps.2.2 k hlt).mono_mem hmem).mono (by omega)
  have hyk : y.mem (x.regs pl + 1 + k) = x.mem (x.regs pl + 1 + k) := hmem _ (by omega)
  have hfpk : Fits w (x.regs pl + 1 + k) := hfit.of_le (by omega)
  unfold body
  wram_exec [hpl1, hk, hyk, hres, hbeta, hhalf, hF0]
  refine WP.name fun y₁ hy₁ => ?_
  have own₁ : ∀ i (hi : C.r + i < C.r + 16), 10 ≠ i →
      y₁.regs ⟨C.r + i, hi⟩ = y.regs ⟨C.r + i, hi⟩ := by
    intro i hi h₃
    subst hy₁
    have n₁ := castAdd_ne_own C hi C.pS
    have n₂ := castAdd_ne_own C hi C.pg
    have n₃ := castAdd_ne_own C hi C.beta
    have n₄ := castAdd_ne_own C hi C.half
    have n₅ := castAdd_ne_own C hi C.frontier
    have n₆ : (⟨C.r + i, hi⟩ : Fin (C.r + 16)) ≠ a := fun h => h₃ (by
      have := congrArg Fin.val h; simp at this; omega)
    wram_simp
  obtain ⟨d12, d13, d14, d15, d16, d23, d24, d25, d26, d34, d35, d36, d45, d46, d56⟩ := roles_ne C
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hS₁ : PermListAt w y₁.mem (y₁.regs (Fin.castAdd 16 C.pS))
      (K.map fun j => ps.getD j 1) (f + 2 + 2 * ps.length) := by
    have e : y₁.regs (Fin.castAdd 16 C.pS) = f := by
      subst hy₁; wram_simp [d12.symm, d13.symm, d14.symm, d15.symm]
    rw [e, em₁]
    exact hkept
  have hσ₁ : PermAt w y₁.mem (y₁.regs (Fin.castAdd 16 C.pg)) ps[k] (f + 2 + 2 * ps.length) := by
    have e : y₁.regs (Fin.castAdd 16 C.pg) = x.mem (x.regs pl + 1 + k) := by
      subst hy₁; wram_simp [d23.symm, d24.symm, d25.symm]
    rw [e, em₁]
    exact hPk
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, hkeep₂, hframe₂⟩ :=
    C.exec_rename (Fin.castAdd_injective C.r 16) y₁ hw
      (by subst hy₁; wram_simp [d34.symm, d35.symm])
      (by subst hy₁; wram_simp [d45.symm])
      (by subst hy₁; wram_simp) hS₁ hσ₁
      (hfit.of_le (by rw [hal, permListsSize_singleton, List.length_map]; omega))
  refine WP.of_execWithin hy₂ ?_
  have hown₂ : ∀ i (hi : C.r + i < C.r + 16), 10 ≠ i →
      y₂.regs ⟨C.r + i, hi⟩ = y.regs ⟨C.r + i, hi⟩ :=
    fun i hi h => (hframe₂ _ (castAdd_ne_own C hi)).trans (own₁ i hi h)
  have a₂ : y₂.regs a = x.mem (x.regs pl + 1 + k) := by
    rw [hframe₂ a (castAdd_ne_own C _)]
    subst hy₁
    wram_simp
  have res₂ : y₂.regs res = f := (hown₂ 4 _ (by decide)).trans hres
  have cnt₂ : y₂.regs cnt = K.length := (hown₂ 7 _ (by decide)).trans hcnt
  have ip₂ : y₂.regs ip = f + 1 + ps.length := (hown₂ 8 _ (by decide)).trans hip
  have one₂ : y₂.regs one = 1 := (hown₂ 12 _ (by decide)).trans hone
  have zero₂ : y₂.regs zero = 0 := (hown₂ 13 _ (by decide)).trans hzero
  have kk₂ : y₂.regs kk = k := (hown₂ 6 _ (by decide)).trans hk
  have m₂ : ∀ c < f + 2 + 2 * ps.length, y₂.mem c = y.mem c := fun c hc => by
    rw [hmem₂ c hc, em₁]
  have hTo : citedPolyBound C.c (permListsSize [K.map fun j => ps.getD j 1]) ≤
      citedPolyBound C.c (N + ps.length) := by
    rw [permListsSize_singleton, List.length_map]; exact hcpb
  have hgetk : ps.getD k 1 = ps[k] := List.getD_eq_getElem _ _ hlt
  have hfw : Fits w (f + 2 + ps.length + K.length) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold Inv
  rw [pruneBy_range_succ, hKdef]
  cases hrun : O.run (K.map fun j => ps.getD j 1) ps[k] with
  | none =>
    rw [hrun] at hout₂
    have hfl : y₂.regs oflag = 0 := hout₂
    have hK' : pruneStep O (fun j => ps.getD j 1) K k = K ++ [k] := by
      unfold pruneStep
      refine ite_eq_left ?_
      simp only [hgetk, hrun, Option.isNone_none]
    rw [hK']
    unfold keep
    wram_exec [hfl, zero₂, res₂, one₂, cnt₂, ip₂, a₂, kk₂]
    refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp [kk₂]⟩
    · wram_simp; exact (hown₂ 0 _ (by decide)).trans hpl
    · wram_simp; exact (hown₂ 1 _ (by decide)).trans hbeta
    · wram_simp; exact (hown₂ 2 _ (by decide)).trans hhalf
    · wram_simp [res₂]
    · wram_simp; exact (hown₂ 5 _ (by decide)).trans hn
    · wram_simp [cnt₂]; simp
    · wram_simp [ip₂]
    · wram_simp; exact (hown₂ 9 _ (by decide)).trans hF0
    · wram_simp [one₂]
    · wram_simp [zero₂]
    · wram_simp; exact (hown₂ 14 _ (by decide)).trans hpl1
    · intro c hc
      wram_simp
      rw [m₂ c (by omega)]
      exact hmem c hc
    · wram_simp; simp
    · intro j hj
      rw [List.length_append, List.length_singleton] at hj
      by_cases hjK : j < K.length
      · rw [List.getElem_append_left hjK]
        obtain ⟨h1, h2⟩ := hcells j hjK
        refine ⟨?_, ?_⟩
        · wram_simp
          rw [m₂ _ (by omega)]
          exact h1
        · wram_simp
          rw [m₂ _ (by omega)]
          exact h2
      · have hj' : j = K.length := by omega
        subst hj'
        rw [List.getElem_concat_length rfl]
        exact ⟨by wram_simp, by wram_simp⟩
  | some P =>
    rw [hrun] at hout₂
    have hfl : y₂.regs oflag = 1 := hout₂.1
    have hK' : pruneStep O (fun j => ps.getD j 1) K k = K := by
      unfold pruneStep
      refine ite_eq_right ?_
      simp only [hgetk, hrun, Option.isNone_some]
      decide
    rw [hK']
    wram_exec [hfl, zero₂, one₂, kk₂]
    refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp [kk₂]⟩
    · wram_simp; exact (hown₂ 0 _ (by decide)).trans hpl
    · wram_simp; exact (hown₂ 1 _ (by decide)).trans hbeta
    · wram_simp; exact (hown₂ 2 _ (by decide)).trans hhalf
    · wram_simp [res₂]
    · wram_simp; exact (hown₂ 5 _ (by decide)).trans hn
    · wram_simp [cnt₂]
    · wram_simp [ip₂]
    · wram_simp; exact (hown₂ 9 _ (by decide)).trans hF0
    · wram_simp [one₂]
    · wram_simp [zero₂]
    · wram_simp; exact (hown₂ 14 _ (by decide)).trans hpl1
    · intro c hc
      wram_simp
      rw [m₂ c (by omega)]
      exact hmem c hc
    · wram_simp
      rw [m₂ f (by omega)]
      exact hlen
    · intro j hj
      obtain ⟨h1, h2⟩ := hcells j hj
      refine ⟨?_, ?_⟩
      · wram_simp
        rw [m₂ _ (by omega)]
        exact h1
      · wram_simp
        rw [m₂ _ (by omega)]
        exact h2


/-- **Pruning through the membership oracle** (refines `prune`, and `pruneBy` through
`pruneBy_eq_map_pruneIdx`). With the word size `w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, a
list `ps` of permutations of degree `N` at `pl` (`PermListAt`) below the frontier `f`, and
`f + 2 + 2 |ps| + (C.c (N + |ps| + 1))^C.c` fitting a word, the program calls the oracle code `C`
once per entry, on the kept entries so far, and writes at `f` the kept permutations
`prune O ps` (`PermListAt`, pointers shared with the input) and at `f + 1 + |ps|` the length and
then the kept indices `pruneIdx O ps`, within
`time C N |ps| = |ps| ((C.c (N + |ps| + 1))^C.c + 20) + 16` instructions. The frontier ends at
`f + 2 + 2 |ps|` (the oracle's scratch above it is reused by every call). Memory below `f` and
the registers `pl`, `beta`, `half` are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 16)) {N : ℕ}
    {ps : List (Equiv.Perm (Fin N))} {f : ℕ} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hps : PermListAt w x.mem (x.regs pl) ps f) (hfit : Fits w (f + alloc C N ps.length)) :
    ∃ y, ExecWithin w (program C) x y (time C N ps.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (prune O ps) (y.regs frontier) ∧
      y.mem (f + 1 + ps.length) = (pruneIdx O ps).length ∧
      WordsAt y.mem (f + 2 + ps.length) (pruneIdx O ps) (y.regs frontier) ∧
      y.regs frontier = f + 2 + 2 * ps.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hal : alloc C N ps.length = 2 + 2 * ps.length + citedPolyBound C.c (N + ps.length) := rfl
  have hSf := hps.1
  have hSlen := hps.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hF0 : Fits w (f + 2 + 2 * ps.length) := hfit.of_le (by omega)
  have hfpl : Fits w (x.regs pl + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hSlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hkk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv C w x ps f (y₁.regs kk) y₁ := by
    rw [hkk₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf],
      by wram_simp, by wram_simp; rfl, by wram_simp [hf], by wram_simp [hf]; omega,
      by wram_simp, by wram_simp, by wram_simp, fun c hc => by wram_simp [hf], ?_,
      fun j hj => absurd hj (by simp [pruneBy])⟩
    wram_simp [hf]
    rfl
  obtain ⟨y₂, hy₂, ⟨hpl₂, hbeta₂, hhalf₂, hres₂, -, hcnt₂, hip₂, hF0₂, -, -, -, hmem₂, hlen₂,
    hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body C) (Inv C w x ps f)
      (fun y hy => hy.2.2.2.2.1) (body_step C hw hps hfit) (by rw [hkk₁]; exact Nat.zero_le _)
      hI₁
  rw [hkk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have hKdef : pruneBy O (fun j => ps.getD j 1) (List.range ps.length) = pruneIdx O ps := rfl
  rw [hKdef] at hcnt₂ hlen₂ hcells₂
  have hKlt : ∀ j ∈ pruneIdx O ps, j < ps.length := fun j hj => lt_of_mem_pruneBy_range O _ hj
  have hKlen : (pruneIdx O ps).length ≤ ps.length := by
    have := (sublist_pruneBy O (fun j => ps.getD j 1) (List.range ps.length)).length_le
    rwa [List.length_range] at this
  wram_exec [hip₂, hcnt₂, hF0₂]
  refine ⟨by unfold time; omega, by wram_simp [hres₂], ⟨?_, ?_, fun j hj => ?_⟩, by wram_simp,
    ⟨by wram_simp; omega, fun j hj => ?_⟩, by wram_simp, fun c hc => ?_, by wram_simp [hpl₂],
    by wram_simp [hbeta₂], by wram_simp [hhalf₂]⟩
  · wram_simp
    rw [prune_eq_map_pruneIdx, List.length_map]
    omega
  · wram_simp
    rw [prune_eq_map_pruneIdx, List.length_map]
    exact hlen₂
  · rw [prune_eq_map_pruneIdx, List.length_map] at hj
    have hKj : (pruneIdx O ps)[j] < ps.length := hKlt _ (List.getElem_mem hj)
    have hc1 := (hcells₂ j hj).1
    have hP := (hps.2.2 _ hKj).mono_mem hmem₂
    have hb := hP.1
    simp only [prune_eq_map_pruneIdx, List.getElem_map, List.getD_eq_getElem _ _ hKj]
    wram_simp
    rw [hc1]
    refine (hP.frame fun c hc₁ hc₂ => ?_).mono (by omega)
    simp (disch := omega) only [Function.update_of_ne]
  · have hc2 := (hcells₂ j hj).2
    wram_simp
    rw [List.getD_eq_getElem _ _ hj]
    exact hc2
  · wram_simp
    exact hmem₂ c hc


/-- **Pruning on renamed registers.** `PruneW.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename (C : MembershipCode O) {r' w : ℕ} (g : Fin (C.r + 16) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N : ℕ} {ps : List (Equiv.Perm (Fin N))}
    {f : ℕ} (hf : x.regs (g frontier) = f) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hps : PermListAt w x.mem (x.regs (g pl)) ps f)
    (hfit : Fits w (f + alloc C N ps.length)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C N ps.length) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (prune O ps) (y.regs (g frontier)) ∧
      y.mem (f + 1 + ps.length) = (pruneIdx O ps).length ∧
      WordsAt y.mem (f + 2 + ps.length) (pruneIdx O ps) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 + 2 * ps.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pl) = x.regs (g pl) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hf hbeta hhalf hps hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end PruneW

end SingleExponentialLIP.WordRAM
