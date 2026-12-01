import ShortestVectorLIP.WordRAM.IQS.WongWStep
import ShortestVectorLIP.WordRAM.IQS.PreSpan

/-!
# [IQS18] on the word RAM: the exit search of the second Wong sequence

The rank increment ([IQS18] Thm. 5.1; [IQS17] Algorithm 2, lines 1–6) searches the first index `ℓ ≤ rk A₀ + 1` with
`W_ℓ ⊄ im A₀`: `searchNat (wongExitTest F A₀ A) 0 (rk A₀ + 1)` (`incrementRank`, `ShrunkSubspace/IQS/RankIncrement.lean`).
Level F recomputes `wongGens k` from `0` in every test; the program form `wongExitLoop` (`WordRAM/IQS/FormsFInc.lean`)
keeps the current basis. This module runs the search on the word RAM, keeping every member `wongGens k` it computes in a
chain (`ChainOf`, `WongWChain.lean`), newest first: the backward selection reads them in that order, and the
certificate reads the last one. It proves no numbered lemma of the paper.

## The program (`ExitSearchW`, 203 registers)

The empty list `wongGens 0` and its record; then for `it = 0, …, rk A₀ + 1` (a counting loop with a flag `done`), while
not done: `SpanInRangeW` (bank `0, …, 151`) on the current member `wongGens k`, `k = it`; if it is not in `im A₀`, the
exit index is `k`; otherwise, if `k = rk A₀ + 1` there is none, else `WongStepW` (bank `0, …, 175`) gives `wongGens (k + 1)`
and a new record.

## Costs

For `B` of `p` matrices `m × n`, `A₀` of size `m d × n d`, `|wongGens k| ≤ m d` and every number of at most `K` bits:
`time p m n d K = (m d + 2) (SpanInRangeW.time (m d) (n d) (m d) K + WongStepW.time p m n d (m d) K + 40) + 60` and
`alloc p m n d K = (m d + 2) (SpanInRangeW.alloc (m d) (n d) (m d) K + WongStepW.alloc p m n d (m d) K + 2) + 4`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-! ### Level-F facts -/

section LevelF

variable {K' : Type} [Field K'] [DecidableEq K'] (F : MaxMinorFinder K') {ι m n : Type} [Fintype m] [Fintype n]
  [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] (A₀ : Matrix m n K') (A : ι → Matrix m n K')

omit [DecidableEq K'] in
/-- The members of the second Wong sequence have at most `card m` spanning vectors. -/
theorem length_wongGens_le : ∀ k, (wongGens F A₀ A k).length ≤ Fintype.card m
  | 0 => by simp [wongGens]
  | k + 1 => F.length_basisList_le _

end LevelF

/-- **The first index of a bounded search**: if `p j` fails for `j < i` and holds at `i`, with `k ≤ i ≤ k + f`, the
search returns `i`. -/
theorem searchNat_eq_some_of_first {p : ℕ → Bool} {i : ℕ} (hbefore : ∀ j < i, p j = false) (hi : p i = true) :
    ∀ {k f : ℕ}, k ≤ i → i ≤ k + f → searchNat p k f = some i
  | k, 0, h₁, h₂ => by
    have : i = k := by omega
    subst this
    simp only [searchNat, hi, ↓reduceIte]
  | k, f + 1, h₁, h₂ => by
    simp only [searchNat]
    by_cases hk : p k = true
    · have : k = i := by
        by_contra hne
        have := hbefore k (by omega)
        rw [hk] at this
        exact absurd this (by decide)
      subst this
      simp only [hk, ↓reduceIte]
    · have hk' : p k = false := by simpa using hk
      have hki : k ≠ i := fun h => by rw [h, hi] at hk'; exact absurd hk' (by decide)
      rw [hk']
      exact searchNat_eq_some_of_first hbefore hi (by omega) (by omega)

/-- **A failed bounded search**: if `p j` fails for every `j ∈ [k, k + f]`, the search returns `none`. -/
theorem searchNat_eq_none_of_all {p : ℕ → Bool} :
    ∀ {k f : ℕ}, (∀ j, k ≤ j → j ≤ k + f → p j = false) → searchNat p k f = none
  | k, 0, h => by simp only [searchNat, h k le_rfl (by omega)]; rfl
  | k, f + 1, h => by
    simp only [searchNat, h k le_rfl (by omega)]
    exact searchNat_eq_none_of_all fun j h₁ h₂ => h j (by omega) (by omega)

namespace ExitSearchW

/-! ### Registers and program -/

/-- `SpanInRangeW` input `pm` (bank register). -/
abbrev sPm : Fin 203 := 138
/-- `SpanInRangeW` input `pst` (bank register). -/
abbrev sPst : Fin 203 := 139
/-- `SpanInRangeW` input `pdelta` (bank register). -/
abbrev sPdelta : Fin 203 := 140
/-- `SpanInRangeW` input `padj` (bank register). -/
abbrev sPadj : Fin 203 := 141
/-- `SpanInRangeW` input `pl` (bank register). -/
abbrev sPl : Fin 203 := 142
/-- `SpanInRangeW` radix (bank register). -/
abbrev sBeta : Fin 203 := 143
/-- `SpanInRangeW` half width (bank register). -/
abbrev sHalf : Fin 203 := 144
/-- `SpanInRangeW` frontier (bank register). -/
abbrev sFrontier : Fin 203 := 145
/-- `SpanInRangeW` flag (bank register). -/
abbrev sFlag : Fin 203 := 146
/-- `WongStepW` input `pb` (bank register). -/
abbrev wPb : Fin 203 := 160
/-- `WongStepW` input `dd` (bank register). -/
abbrev wDd : Fin 203 := 161
/-- `WongStepW` input `pq` (bank register). -/
abbrev wPq : Fin 203 := 162
/-- `WongStepW` input `pl` (bank register). -/
abbrev wPl : Fin 203 := 163
/-- `WongStepW` radix (bank register). -/
abbrev wBeta : Fin 203 := 164
/-- `WongStepW` half width (bank register). -/
abbrev wHalf : Fin 203 := 165
/-- `WongStepW` frontier (bank register). -/
abbrev wFrontier : Fin 203 := 166
/-- `WongStepW` output (bank register). -/
abbrev wRes : Fin 203 := 167
/-- Input: the family `B` (`RatFamAt`; preserved). -/
abbrev pb : Fin 203 := 176
/-- Input: the blow-up size `d` (preserved). -/
abbrev dd : Fin 203 := 177
/-- Input: the matrix `A₀` (`FMatAt`; preserved). -/
abbrev pa : Fin 203 := 178
/-- Input: the record `A0DataAt` of `A₀` (preserved). -/
abbrev pq : Fin 203 := 179
/-- The radix (preserved). -/
abbrev beta : Fin 203 := 180
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 203 := 181
/-- The frontier. -/
abbrev frontier : Fin 203 := 182
/-- Output: `1` if an exit index was found, `0` otherwise. -/
abbrev found : Fin 203 := 183
/-- Output: the exit index, if found. -/
abbrev ell : Fin 203 := 184
/-- Output: the newest record of the chain of the members computed. -/
abbrev hd : Fin 203 := 185
/-- Output: the address of the last member computed. -/
abbrev cur : Fin 203 := 186
/-- Constant one. -/
abbrev one : Fin 203 := 187
/-- Constant two. -/
abbrev two : Fin 203 := 188
/-- Constant zero. -/
abbrev zero : Fin 203 := 189
/-- The length `m d` of the vectors. -/
abbrev md : Fin 203 := 190
/-- The address of the final Bareiss state of `A₀`. -/
abbrev cst : Fin 203 := 191
/-- The address of `δ`. -/
abbrev cd : Fin 203 := 192
/-- The address of `adj S`. -/
abbrev ca : Fin 203 := 193
/-- The rank `R = rk A₀`. -/
abbrev rr : Fin 203 := 194
/-- `R + 1`. -/
abbrev rr1 : Fin 203 := 195
/-- The number `R + 2` of rounds. -/
abbrev lim : Fin 203 := 196
/-- The round counter. -/
abbrev ii : Fin 203 := 197
/-- The index `k` of the current member. -/
abbrev kk : Fin 203 := 198
/-- `1` once the search has ended. -/
abbrev done : Fin 203 := 199
/-- Scratch. -/
abbrev t : Fin 203 := 200
/-- Scratch. -/
abbrev s : Fin 203 := 201
/-- The second cell of a new record. -/
abbrev rec : Fin 203 := 202

/-- The test of the current member: `SpanInRangeW`; its flag in `t`. -/
def testStep : Code .standard 203 := ram[
  sPm ← pa; sPst ← cst; sPdelta ← cd; sPadj ← ca; sPl ← cur; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SpanInRangeW.program.rename (natBank (by norm_num))⟫;
  frontier ← sFrontier; t ← sFlag ]

/-- The next member: `WongStepW`, and a new record. -/
def wongStep : Code .standard 203 := ram[
  wPb ← pb; wDd ← dd; wPq ← pq; wPl ← cur; wBeta ← beta; wHalf ← half; wFrontier ← frontier;
  ⟪WongStepW.program.rename (natBank (by norm_num))⟫;
  cur ← wRes; t ← wFrontier;
  *t ← cur; rec ← t + one; *rec ← hd; hd ← t; frontier ← rec + one; kk ← kk + one ]

/-- One round: if the search is still running, the test, then the exit, the end, or the next member. -/
def body : Code .standard 203 := ram[
  if done = zero then [
    ⟪testStep⟫;
    if t = zero then [ found ← one; ell ← kk; done ← one ]
    else [ if kk = rr1 then [ done ← one ] else [ ⟪wongStep⟫ ] ] ]
  else [ t ← t ];
  ii ← ii + one ]

/-- **The exit search on the word RAM**: the pointers of the data of `A₀` and its rank `R`, the empty member `wongGens 0`
and its record, then `R + 2` rounds. -/
def program : Code .standard 203 := ram[
  one ← #1; two ← #2; zero ← #0;
  t ← pb + one; md ← *t; md ← md * dd;
  cst ← *pq; t ← pq + one; cd ← *t; t ← t + one; ca ← *t;
  t ← cst + two; rr ← *t; rr1 ← rr + one; lim ← rr1 + one;
  cur ← frontier; *cur ← zero; t ← cur + one; *t ← md; rec ← cur + two;
  *rec ← cur; t ← rec + one; *t ← zero; hd ← rec; frontier ← t + one;
  kk ← #0; done ← #0; found ← #0; ell ← #0; ii ← #0;
  while ii < lim do [ ⟪body⟫ ] ]

/-! ### Costs -/

/-- The instruction bound of one round. -/
def roundTime (p m n d K : ℕ) : ℕ :=
  SpanInRangeW.time (m * d) (n * d) (m * d) K + WongStepW.time p m n d (m * d) K + 40

/-- The cells allocated by one round. -/
def roundAlloc (p m n d K : ℕ) : ℕ :=
  SpanInRangeW.alloc (m * d) (n * d) (m * d) K + WongStepW.alloc p m n d (m * d) K + 2

/-- The instruction bound, for `p` matrices `m × n`, blow-up size `d` and numbers of at most `K` bits. -/
def time (p m n d K : ℕ) : ℕ := (m * d + 2) * (roundTime p m n d K + 2) + 60

/-- The cells allocated at the frontier. -/
def alloc (p m n d K : ℕ) : ℕ := (m * d + 2) * roundAlloc p m n d K + 4

/-- `roundTime` is monotone. -/
theorem roundTime_mono {p p' m m' n n' d d' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hK : K ≤ K') : roundTime p m n d K ≤ roundTime p' m' n' d' K' := by
  unfold roundTime
  have hmd : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  have hnd : n * d ≤ n' * d' := Nat.mul_le_mul hn hd
  have h₁ := SpanInRangeW.time_mono hmd hnd hmd hK
  have h₂ := WongStepW.time_mono hp hm hn hd hmd hK
  omega

/-- `roundAlloc` is monotone. -/
theorem roundAlloc_mono {p p' m m' n n' d d' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hK : K ≤ K') : roundAlloc p m n d K ≤ roundAlloc p' m' n' d' K' := by
  unfold roundAlloc
  have hmd : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  have hnd : n * d ≤ n' * d' := Nat.mul_le_mul hn hd
  have h₁ := SpanInRangeW.alloc_mono hmd hnd hmd hK
  have h₂ := WongStepW.alloc_mono hp hm hn hd hmd hK
  omega

/-- `time` is monotone. -/
theorem time_mono {p p' m m' n n' d d' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hK : K ≤ K') : time p m n d K ≤ time p' m' n' d' K' := by
  unfold time
  have h₁ := roundTime_mono hp hm hn hd hK
  have h₂ := Nat.mul_le_mul (show m * d + 2 ≤ m' * d' + 2 by have := Nat.mul_le_mul hm hd; omega)
    (show roundTime p m n d K + 2 ≤ roundTime p' m' n' d' K' + 2 by omega)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {p p' m m' n n' d d' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hK : K ≤ K') : alloc p m n d K ≤ alloc p' m' n' d' K' := by
  unfold alloc
  have h₁ := roundAlloc_mono hp hm hn hd hK
  have h₂ := Nat.mul_le_mul (show m * d + 2 ≤ m' * d' + 2 by have := Nat.mul_le_mul hm hd; omega) h₁
  omega

/-! ### The rounds -/

variable {p m n d : ℕ}

/-- The answer of the exit search: `searchNat (wongExitTest …) 0 (rk A₀ + 1)`. -/
def exitRes (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) : Option ℕ :=
  searchNat (wongExitTest MaxMinorFinder.bareiss A₀ (blowup B d)) 0 (MaxMinorFinder.bareiss.rk A₀ + 1)

/-- The index of the last member computed: the exit index, or `rk A₀ + 1`. -/
def exitLast (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) : ℕ :=
  (exitRes B A₀).getD (MaxMinorFinder.bareiss.rk A₀ + 1)

/-- The members `wongGens k, …, wongGens 0`, newest first (the contents of the chain). -/
def wongChain (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (k : ℕ) :
    List (List (Fin m × Fin d → ℚ)) :=
  (List.range (k + 1)).reverse.map (wongGens MaxMinorFinder.bareiss A₀ (blowup B d))

/-- One more member in the chain. -/
theorem wongChain_succ (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ)
    (k : ℕ) : wongChain B A₀ (k + 1) = wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (k + 1) :: wongChain B A₀ k := by
  simp only [wongChain, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons]

/-- The invariant of the loop after `i` rounds, from the data `y₀` at its start (frontier `F₀`): the registers
`176, …` other than the outputs, the state and the scratch, the frontier, the memory below `F₀`, and either a running
search at member `i` (all earlier members in `im A₀`, the chain of `wongGens i, …, wongGens 0`) or a finished one (the
answer, the chain up to the last member computed). -/
def Inv (w : ℕ) (y₀ : Data 203) (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (F₀ A : ℕ) (i : ℕ) (y : Data 203) : Prop :=
  (∀ q : Fin 203, 176 ≤ q.val → q ≠ frontier → q ≠ found → q ≠ ell → q ≠ hd → q ≠ cur → q ≠ kk → q ≠ done →
      q ≠ ii → q ≠ t → q ≠ s → q ≠ rec → y.regs q = y₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * A ∧ (∀ a < F₀, y.mem a = y₀.mem a) ∧
    ((y.regs done = 0 ∧ y.regs kk = i ∧ i ≤ MaxMinorFinder.bareiss.rk A₀ + 1 ∧
        (∀ j < i, wongExitTest MaxMinorFinder.bareiss A₀ (blowup B d) j = false) ∧ y.regs found = 0 ∧
        ChainOf (FListP w) y.mem (y.regs hd) (wongChain B A₀ i) (y.regs frontier) ∧
        FVecListAt w y.mem (y.regs cur) (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i) (y.regs frontier)) ∨
      (y.regs done = 1 ∧ y.regs found = (exitRes B A₀).isSome.toNat ∧
        (∀ ℓ, exitRes B A₀ = some ℓ → y.regs ell = ℓ) ∧
        ChainOf (FListP w) y.mem (y.regs hd) (wongChain B A₀ (exitLast B A₀)) (y.regs frontier) ∧
        FVecListAt w y.mem (y.regs cur) (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (exitLast B A₀))
          (y.regs frontier)))

set_option maxHeartbeats 4000000 in
/-- **One round.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 203) {K F₀ PB PA PQ : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (r_pb : y₀.regs pb = PB) (r_dd : y₀.regs dd = d) (r_pa : y₀.regs pa = PA) (r_pq : y₀.regs pq = PQ)
    (r_beta : y₀.regs beta = radix w) (r_half : y₀.regs half = w / 2) (r_one : y₀.regs one = 1)
    (r_zero : y₀.regs zero = 0) (r_cst : y₀.regs cst = y₀.mem PQ) (r_cd : y₀.regs cd = y₀.mem (PQ + 1))
    (r_ca : y₀.regs ca = y₀.mem (PQ + 2)) (r_rr1 : y₀.regs rr1 = MaxMinorFinder.bareiss.rk A₀ + 1)
    (hB : RatFamAt w y₀.mem PB B F₀) (hA : FMatAt w y₀.mem PA A₀ F₀) (hQ : A0DataAt w y₀.mem PQ A₀ F₀)
    (hMb : ∀ i j, ratBits (A₀ i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K)
    (hWb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀ + 1, ∀ v ∈ wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k, ∀ j,
      ratBits (v j) ≤ K)
    (hUb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ u ∈ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k).map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (u j) ≤ K)
    (hSb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d)
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k), ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (F₀ + (MaxMinorFinder.bareiss.rk A₀ + 2) * roundAlloc p m n d K)) (y : Data 203)
    (hy : Inv w y₀ B A₀ F₀ (roundAlloc p m n d K) (y.regs ii) y)
    (hlt : y.regs ii < MaxMinorFinder.bareiss.rk A₀ + 2) :
    ∃ z, ExecWithin w body y z (roundTime p m n d K) ∧ Inv w y₀ B A₀ F₀ (roundAlloc p m n d K) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hmem, hcase⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 hcase
  set R := MaxMinorFinder.bareiss.rk A₀ with hR
  set A := roundAlloc p m n d K with hAeq
  have hA2 : 2 ≤ A := by rw [hAeq]; unfold roundAlloc; omega
  have hAt : F + A ≤ F₀ + (R + 2) * A := by
    have : (i + 1) * A ≤ (R + 2) * A := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  have g : ∀ q : Fin 203, 176 ≤ q.val → q ≠ frontier → q ≠ found → q ≠ ell → q ≠ hd → q ≠ cur → q ≠ kk →
      q ≠ done → q ≠ ii → q ≠ t → q ≠ s → q ≠ rec → y.regs q = y₀.regs q := hregs
  have s_pb : y.regs pb = PB := by rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pb]
  have s_dd : y.regs dd = d := by rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_dd]
  have s_pa : y.regs pa = PA := by rw [g pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pa]
  have s_pq : y.regs pq = PQ := by rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pq]
  have s_beta : y.regs beta = radix w := by rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by rw [g half (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_half]
  have s_one : y.regs one = 1 := by rw [g one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have s_zero : y.regs zero = 0 := by rw [g zero (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_zero]
  have s_cst : y.regs cst = y₀.mem PQ := by rw [g cst (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_cst]
  have s_cd : y.regs cd = y₀.mem (PQ + 1) := by rw [g cd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_cd]
  have s_ca : y.regs ca = y₀.mem (PQ + 2) := by rw [g ca (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_ca]
  have s_rr1 : y.regs rr1 = R + 1 := by rw [g rr1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_rr1]
  have hRA : R + 2 ≤ (R + 2) * A := Nat.le_mul_of_pos_right _ (by omega)
  have hf₁ : Fits w (i + 1) := hfit.of_le (by omega)
  have hmd₀ : Fintype.card (Fin m × Fin d) = m * d := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcα : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hcβ : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  rcases hcase with ⟨hdone, hkk, hiR, htests, hfound, hch, hcur⟩ |
    ⟨hdone, hfound, hell, hch, hcur⟩
  swap
  · -- the search has ended: nothing happens
    unfold body
    wram_exec [hdone, s_zero, hi, s_one]
    refine ⟨by unfold roundTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_, by wram_simp; omega, ?_,
      fun a ha => by wram_simp; exact hmem a ha, Or.inr ⟨by wram_simp [hdone], by wram_simp [hfound], fun ℓ hℓ => ?_,
        by wram_simp [hF]; exact hch, by wram_simp [hF]; exact hcur⟩⟩, by wram_simp⟩
    · wram_simp
      exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
    · wram_simp
      have : (i + 1) * A = i * A + A := Nat.succ_mul i A
      omega
    · wram_simp
      exact hell ℓ hℓ
  -- the search is running at member `i`
  have hlen : (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i).length ≤ m * d := by
    rw [← hmd₀]; exact length_wongGens_le _ _ _ i
  obtain ⟨hQf, hst, hδ, hadj, hker⟩ := hQ
  have hstF : BareissStateAt w y.mem (y₀.mem PQ) (MaxMinorFinder.bareissState A₀) F :=
    (hst.mono_mem hmem).mono hF0
  have hδF : RatAt w y.mem (y₀.mem (PQ + 1)) (MaxMinorFinder.bareiss.delta A₀) F := (hδ.mono_mem hmem).mono hF0
  have hadjF : MatAt w y.mem (y₀.mem (PQ + 2)) (A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate F := RatVec.matAt_mono (hadj.mono_mem hmem) hF0
  have hAF : FMatAt w y.mem PA A₀ F := (hA.mono_mem hmem).mono hF0
  obtain ⟨Cu, hCu⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hCu] at hcur
  have hsa : SpanInRangeW.alloc (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d))
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i).length K ≤
      SpanInRangeW.alloc (m * d) (n * d) (m * d) K := by
    rw [hcα, hcβ]; exact SpanInRangeW.alloc_mono le_rfl le_rfl hlen le_rfl
  have hst' : SpanInRangeW.time (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d))
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i).length K ≤
      SpanInRangeW.time (m * d) (n * d) (m * d) K := by
    rw [hcα, hcβ]; exact SpanInRangeW.time_mono le_rfl le_rfl hlen le_rfl
  have hwa : WongStepW.alloc p m n d (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i).length K ≤
      WongStepW.alloc p m n d (m * d) K := WongStepW.alloc_mono le_rfl le_rfl le_rfl le_rfl hlen le_rfl
  have hwt : WongStepW.time p m n d (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i).length K ≤
      WongStepW.time p m n d (m * d) K := WongStepW.time_mono le_rfl le_rfl le_rfl le_rfl hlen le_rfl
  have hAdef : A = SpanInRangeW.alloc (m * d) (n * d) (m * d) K + WongStepW.alloc p m n d (m * d) K + 2 := rfl
  unfold body testStep wongStep
  wram_exec [hdone, s_zero, s_pa, s_cst, s_cd, s_ca, hCu, s_beta, s_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (SpanInRangeW.exec hw (x₁.comap (natBank (k := 152) (n := 203) (by norm_num))) (M := A₀)
    (L := wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i) (K := K) (f := F)
    (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [s_beta])
    (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp [s_half])
    (by show x₁.regs sFrontier = F; subst hx₁; wram_simp [hF])
    (by show FMatAt w x₁.mem (x₁.regs sPm) A₀ F; rw [em₁]; subst hx₁; wram_simp [s_pa]; exact hAF)
    (by show BareissStateAt w x₁.mem (x₁.regs sPst) _ F; rw [em₁]; subst hx₁; wram_simp [s_cst]; exact hstF)
    (by show RatAt w x₁.mem (x₁.regs sPdelta) _ F; rw [em₁]; subst hx₁; wram_simp [s_cd]; exact hδF)
    (by show MatAt w x₁.mem (x₁.regs sPadj) _ F; rw [em₁]; subst hx₁; wram_simp [s_ca]; exact hadjF)
    (by show FVecListAt w x₁.mem (x₁.regs sPl) _ F; rw [em₁]; subst hx₁; wram_simp [hCu]; exact hcur)
    hMb hδb hadjb (hWb i hiR) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hfl₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs sFrontier = F' := ⟨_, rfl⟩
  have hfl₁' : y₁.regs sFlag = (MaxMinorFinder.bareiss.spanInRange A₀
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i)).toNat := hfl₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + SpanInRangeW.alloc (m * d) (n * d) (m * d) K := by
    have := hF₁ ▸ hhi₁; omega
  have k₁ : ∀ q : Fin 203, 176 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have kr : ∀ q : Fin 203, 176 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    rw [k₁ q hq]
    have m₁ : q ≠ sPm := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ sPst := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ sPdelta := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ sPadj := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ sPl := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ sBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₇ : q ≠ sHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₈ : q ≠ sFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have t_zero : y₁.regs zero = 0 := by rw [kr zero (by decide), s_zero]
  have t_one : y₁.regs one = 1 := by rw [kr one (by decide), s_one]
  have t_kk : y₁.regs kk = i := by rw [kr kk (by decide), hkk]
  have t_rr1 : y₁.regs rr1 = R + 1 := by rw [kr rr1 (by decide), s_rr1]
  have t_ii : y₁.regs ii = i := by rw [kr ii (by decide), hi]
  have t_cur : y₁.regs cur = Cu := by rw [kr cur (by decide), hCu]
  have hch₁ : ChainOf (FListP w) y₁.mem (y.regs hd) (wongChain B A₀ i) F₁ :=
    (hch.mono_mem_list hm₁).mono_list hlo₁'
  have hcur₁ : FVecListAt w y₁.mem Cu (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i) F₁ :=
    (hcur.mono_mem hm₁).mono hlo₁'
  have hmy₁ : ∀ a < F₀, y₁.mem a = y₀.mem a := fun a ha => by rw [hm₁ a (by omega), hmem a ha]
  have hregs₁ : ∀ q : Fin 203, 176 ≤ q.val → q ≠ frontier → q ≠ found → q ≠ ell → q ≠ hd → q ≠ cur → q ≠ kk →
      q ≠ done → q ≠ ii → q ≠ t → q ≠ s → q ≠ rec → y₁.regs q = y₀.regs q :=
    fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
      rw [kr q h₁]; exact g q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  have hiA : i * A + A = (i + 1) * A := (Nat.succ_mul i A).symm
  by_cases htest : MaxMinorFinder.bareiss.spanInRange A₀ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i) = true
  swap
  · -- the member is not in `im A₀`: the exit index is `i`
    have hfl0 : y₁.regs sFlag = 0 := by
      rw [hfl₁']; cases e : MaxMinorFinder.bareiss.spanInRange A₀ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i)
      · rfl
      · exact absurd e htest
    have hex : wongExitTest MaxMinorFinder.bareiss A₀ (blowup B d) i = true := by
      simp only [wongExitTest, Bool.not_eq_true'] at htest ⊢; simpa using htest
    have hres : exitRes B A₀ = some i := searchNat_eq_some_of_first htests hex (Nat.zero_le _) (by rw [← hR]; omega)
    have hlast : exitLast B A₀ = i := by rw [exitLast, hres, Option.getD_some]
    rw [← hlast, ← kr hd (by decide)] at hch₁
    rw [← hlast] at hcur₁
    wram_exec [hF₁, hfl0, t_zero, t_one, t_kk, t_ii]
    refine ⟨by unfold roundTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_, by wram_simp; omega,
      by wram_simp; omega,
      fun a ha => by wram_simp; exact hmy₁ a ha, Or.inr ⟨by wram_simp, by wram_simp [hres]; rfl, fun ℓ hℓ => ?_,
        by wram_simp; exact hch₁, by wram_simp [t_cur]; exact hcur₁⟩⟩, by wram_simp⟩
    · wram_simp
      exact hregs₁ q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
    · wram_simp
      rw [hres] at hℓ
      exact Option.some.inj hℓ
  -- the member is in `im A₀`
  have hfl1 : y₁.regs sFlag = 1 := by rw [hfl₁', htest]; rfl
  have hex : wongExitTest MaxMinorFinder.bareiss A₀ (blowup B d) i = false := by
    simp only [wongExitTest, htest, Bool.not_true]
  have htests' : ∀ j < i + 1, wongExitTest MaxMinorFinder.bareiss A₀ (blowup B d) j = false := fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact htests j h
    · rw [h]; exact hex
  by_cases hend : i = R + 1
  · -- the last member: no exit index
    have hres : exitRes B A₀ = none := searchNat_eq_none_of_all fun j _ hj => htests' j (by omega)
    have hlast : exitLast B A₀ = i := by rw [exitLast, hres, Option.getD_none]; exact hend.symm
    rw [← hlast, ← kr hd (by decide)] at hch₁
    rw [← hlast] at hcur₁
    have t_kk' : y₁.regs kk = R + 1 := by rw [t_kk, hend]
    wram_exec [hF₁, hfl1, t_zero, t_one, t_kk', t_rr1, t_ii]
    refine ⟨by unfold roundTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; exact hmy₁ a ha, Or.inr ⟨by wram_simp, ?_, ?_,
        by wram_simp; exact hch₁, by wram_simp [t_cur]; exact hcur₁⟩⟩, by wram_simp⟩
    · wram_simp
      exact hregs₁ q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
    · wram_simp
      rw [kr found (by decide), hfound, hres]; rfl
    · intro ℓ hℓ
      rw [hres] at hℓ
      cases hℓ
  -- the next member
  have hiR' : i ≤ R := by omega
  obtain ⟨H, hH⟩ : ∃ h, y.regs hd = h := ⟨_, rfl⟩
  rw [hH] at hch₁
  have t_hd : y₁.regs hd = H := by rw [kr hd (by decide), hH]
  have t_pb : y₁.regs pb = PB := by rw [kr pb (by decide), s_pb]
  have t_dd : y₁.regs dd = d := by rw [kr dd (by decide), s_dd]
  have t_pq : y₁.regs pq = PQ := by rw [kr pq (by decide), s_pq]
  have t_beta : y₁.regs beta = radix w := by rw [kr beta (by decide), s_beta]
  have t_half : y₁.regs half = w / 2 := by rw [kr half (by decide), s_half]
  have hBF₁ : RatFamAt w y₁.mem PB B F₁ :=
    (((hB.mono_mem hmem).mono hF0).mono_mem hm₁).mono hlo₁'
  have hQF₁ : A0DataAt w y₁.mem PQ A₀ F₁ :=
    ((((A0DataAt.mono_mem ⟨hQf, hst, hδ, hadj, hker⟩ hmem).mono hF0).mono_mem hm₁).mono hlo₁')
  have hne : i ≠ R + 1 := hend
  wram_exec [hF₁, hfl1, t_zero, t_kk, t_rr1, hne, t_pb, t_dd, t_pq, t_cur, t_beta, t_half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (WongStepW.exec hw (x₂.comap (natBank (k := 176) (n := 203) (by norm_num))) (K := K) (f := F₁) (B := B)
    (A₀ := A₀) (L := wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i)
    (by show x₂.regs wBeta = radix w; subst hx₂; wram_simp [t_beta])
    (by show x₂.regs wHalf = w / 2; subst hx₂; wram_simp [t_half])
    (by show x₂.regs wFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs wDd = d; subst hx₂; wram_simp [t_dd])
    (by show RatFamAt w x₂.mem (x₂.regs wPb) B F₁; rw [em₂]; subst hx₂; wram_simp [t_pb]; exact hBF₁)
    (by show A0DataAt w x₂.mem (x₂.regs wPq) A₀ F₁; rw [em₂]; subst hx₂; wram_simp [t_pq]; exact hQF₁)
    (by show FVecListAt w x₂.mem (x₂.regs wPl) _ F₁; rw [em₂]; subst hx₂; wram_simp [t_cur]; exact hcur₁)
    hδb hadjb hBb (hWb i hiR) (hUb i hiR') (hSb i hiR') (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hW₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs wFrontier = F' := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ q, y₂.regs wRes = q := ⟨_, rfl⟩
  have hW₂' : FVecListAt w y₂.mem P₂ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (i + 1)) F₂ := by
    rw [← hP₂, ← hF₂]; exact hW₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + WongStepW.alloc p m n d (m * d) K := by have := hF₂ ▸ hhi₂; omega
  have k₂ : ∀ q : Fin 203, 176 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have kr₂ : ∀ q : Fin 203, 176 ≤ q.val → q ≠ frontier → q ≠ t → y₂.regs q = y₁.regs q := fun q hq n₁ n₂ => by
    rw [k₂ q hq]
    have m₁ : q ≠ wPb := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ wDd := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ wPq := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ wPl := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ wBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ wHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₇ : q ≠ wFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have u_one : y₂.regs one = 1 := by rw [kr₂ one (by decide) (by decide) (by decide), t_one]
  have u_hd : y₂.regs hd = H := by rw [kr₂ hd (by decide) (by decide) (by decide), t_hd]
  have u_kk : y₂.regs kk = i := by rw [kr₂ kk (by decide) (by decide) (by decide), t_kk]
  have u_ii : y₂.regs ii = i := by rw [kr₂ ii (by decide) (by decide) (by decide), t_ii]
  have hch₂ : ChainOf (FListP w) y₂.mem H (wongChain B A₀ i) F₂ := (hch₁.mono_mem_list hm₂).mono_list hlo₂'
  have hpush := ChainOf.push_list (r := P₂) hch₂ hW₂'
  rw [← wongChain_succ] at hpush
  have hf₂ : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (F₂ + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hP₂, hF₂, u_one, u_hd, u_kk, u_ii]
  refine ⟨by unfold roundTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_, by wram_simp; omega,
    by wram_simp; omega,
    fun a ha => ?_, Or.inl ⟨by wram_simp [kr₂ done (by decide) (by decide) (by decide), kr done (by decide), hdone],
      by wram_simp, by omega, htests',
      by wram_simp [kr₂ found (by decide) (by decide) (by decide), kr found (by decide), hfound],
      by wram_simp; exact hpush, ?_⟩⟩, by wram_simp⟩
  · wram_simp
    rw [kr₂ q h₁ h₂ h₁₀]
    exact hregs₁ q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  · wram_simp
    rw [hm₂ a (by omega)]
    exact hmy₁ a ha
  · wram_simp
    exact (hW₂'.mono_mem fun a ha => by
      simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)

/-! ### The program -/

/-- The rank read off the Bareiss finder is at most the number `m d` of rows. -/
theorem bareiss_rk_le (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) : MaxMinorFinder.bareiss.rk A₀ ≤ m * d := by
  rw [MaxMinorFinder.rk_eq]
  have := Matrix.rank_le_card_height A₀
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this

set_option maxHeartbeats 4000000 in
/-- **The exit search of the second Wong sequence on the word RAM** ([IQS17] Algorithm 2, lines 1–6). For `w ≥ 2`, a
family `B` of `p` rational `m × n` matrices at `pb` (`RatFamAt`), a matrix `A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ`
at `pa` (`FMatAt`) and its record `A0DataAt` at `pq`, all below the frontier `f`, `d` in `dd`, the entries of `A₀`,
`δ`, `adj S` and `B` and the vectors of the members `wongGens k` (`k ≤ rk A₀ + 1`), of their preimage lists and of
their next spanning lists (`k ≤ rk A₀`) of at most `K` bits, the radix in `beta`, `w / 2` in `half`, and the largest
address `f + alloc p m n d K` fitting a word, the program leaves in `found` the flag of
`exitRes = searchNat (wongExitTest …) 0 (rk A₀ + 1)`, in `ell` its value, in `hd` a chain of the members
`wongGens k, …, wongGens 0` up to the last index computed `k = exitLast` (the exit index, or `rk A₀ + 1`), and in `cur`
the address of `wongGens exitLast`, within `time p m n d K` instructions; all new cells lie in
`[f, f + alloc p m n d K)`. Memory below `f`, the radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 203) {K f : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hB : RatFamAt w x.mem (x.regs pb) B f) (hA : FMatAt w x.mem (x.regs pa) A₀ f)
    (hQ : A0DataAt w x.mem (x.regs pq) A₀ f)
    (hMb : ∀ i j, ratBits (A₀ i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K)
    (hWb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀ + 1, ∀ v ∈ wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k, ∀ j,
      ratBits (v j) ≤ K)
    (hUb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ u ∈ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k).map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (u j) ≤ K)
    (hSb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d)
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k), ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc p m n d K)) :
    ∃ y, ExecWithin w program x y (time p m n d K) ∧
      y.regs found = (exitRes B A₀).isSome.toNat ∧ (∀ ℓ, exitRes B A₀ = some ℓ → y.regs ell = ℓ) ∧
      ChainOf (FListP w) y.mem (y.regs hd) (wongChain B A₀ (exitLast B A₀)) (y.regs frontier) ∧
      FVecListAt w y.mem (y.regs cur) (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (exitLast B A₀))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc p m n d K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pb = x.regs pb ∧ y.regs dd = d ∧
      y.regs pa = x.regs pa ∧ y.regs pq = x.regs pq := by
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  rw [hPB] at hB ⊢
  rw [hPA] at hA ⊢
  rw [hPQ] at hQ ⊢
  set R := MaxMinorFinder.bareiss.rk A₀ with hR
  have hRmd : R ≤ m * d := bareiss_rk_le A₀
  have hal : alloc p m n d K = (m * d + 2) * roundAlloc p m n d K + 4 := rfl
  rw [hal] at hfit ⊢
  have hA2 : 2 ≤ roundAlloc p m n d K := by unfold roundAlloc; omega
  have hRA : (R + 2) * roundAlloc p m n d K ≤ (m * d + 2) * roundAlloc p m n d K := Nat.mul_le_mul_right _ (by omega)
  have hmdA : m * d + 2 ≤ (m * d + 2) * roundAlloc p m n d K := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨hQf, hst, hδ, hadj, hker⟩ := hQ
  have hrk : x.mem (x.mem PQ + 2) = R := hst.2.2.2.1
  have hstf : x.mem PQ + 6 ≤ f := hst.1
  have hm : x.mem (PB + 1) = m := hB.2.2.1
  have hPBf : PB + 2 + p < f := hB.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (m * d) := hfit.of_le (by omega)
  have hf₃ : Fits w (PQ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (PQ + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (x.mem PQ + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (R + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (R + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPB, hm, hdd, hPQ, hrk, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀ii : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have y₀r : ∀ q : Fin 203, 176 ≤ q.val → q ≠ one → q ≠ two → q ≠ zero → q ≠ t → q ≠ md → q ≠ cst → q ≠ cd →
      q ≠ ca → q ≠ rr → q ≠ rr1 → q ≠ lim → q ≠ cur → q ≠ rec → q ≠ hd → q ≠ frontier → q ≠ kk → q ≠ done →
      q ≠ found → q ≠ ell → q ≠ ii → y₀.regs q = x.regs q := by
    intro q _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀; subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀zero : y₀.regs zero = 0 := by subst hy₀; wram_simp
  have y₀cst : y₀.regs cst = x.mem PQ := by subst hy₀; wram_simp [hPQ]
  have y₀cd : y₀.regs cd = x.mem (PQ + 1) := by subst hy₀; wram_simp [hPQ]
  have y₀ca : y₀.regs ca = x.mem (PQ + 2) := by subst hy₀; wram_simp [hPQ]
  have y₀rr1 : y₀.regs rr1 = R + 1 := by subst hy₀; wram_simp [hPQ, hrk]
  have y₀lim : y₀.regs lim = R + 2 := by subst hy₀; wram_simp [hPQ, hrk]
  have y₀fr : y₀.regs frontier = f + 4 := by subst hy₀; wram_simp [hf]
  have y₀hd : y₀.regs hd = f + 2 := by subst hy₀; wram_simp [hf]
  have y₀cur : y₀.regs cur = f := by subst hy₀; wram_simp [hf]
  have y₀kk : y₀.regs kk = 0 := by subst hy₀; wram_simp
  have y₀done : y₀.regs done = 0 := by subst hy₀; wram_simp
  have y₀found : y₀.regs found = 0 := by subst hy₀; wram_simp
  have y₀c0 : y₀.mem f = 0 := by subst hy₀; wram_simp [hf]
  have y₀c1 : y₀.mem (f + 1) = m * d := by subst hy₀; wram_simp [hf, hPB, hm, hdd]
  have y₀c2 : y₀.mem (f + 2) = f := by subst hy₀; wram_simp [hf]
  have y₀c3 : y₀.mem (f + 3) = 0 := by subst hy₀; wram_simp [hf]
  have y₀m : ∀ a < f, y₀.mem a = x.mem a := by intro a ha; subst hy₀; wram_simp
  have e_pb : y₀.regs pb = PB := by
    rw [y₀r pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPB]
  have e_dd : y₀.regs dd = d := by
    rw [y₀r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hdd]
  have e_pa : y₀.regs pa = PA := by
    rw [y₀r pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPA]
  have e_pq : y₀.regs pq = PQ := by
    rw [y₀r pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hPQ]
  have e_beta : y₀.regs beta = radix w := by
    rw [y₀r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hbeta]
  have e_half : y₀.regs half = w / 2 := by
    rw [y₀r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hhalf]
  -- the first member and its record
  have hcα : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hW0 : FVecListAt w y₀.mem f (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) 0) (f + 4) := by
    refine ⟨by simp [wongGens], by rw [y₀c0]; simp [wongGens], by rw [y₀c1, hcα], fun j => ?_⟩
    exact absurd j.2 (by simp [wongGens])
  have hC0 : ChainOf (FListP w) y₀.mem (f + 2) (wongChain B A₀ 0) (f + 4) := by
    refine ⟨by omega, ?_, trivial⟩
    rw [y₀c2]; exact hW0
  have hy₀m' : ∀ a < f, y₀.mem a = x.mem a := y₀m
  have hBF : RatFamAt w y₀.mem PB B (f + 4) := (hB.mono_mem y₀m).mono (by omega)
  have hAF : FMatAt w y₀.mem PA A₀ (f + 4) := (hA.mono_mem y₀m).mono (by omega)
  have hQF : A0DataAt w y₀.mem PQ A₀ (f + 4) :=
    (A0DataAt.mono_mem ⟨hQf, hst, hδ, hadj, hker⟩ y₀m).mono (by omega)
  have hI₀ : Inv w y₀ B A₀ (f + 4) (roundAlloc p m n d K) (y₀.regs ii) y₀ := by
    rw [y₀ii]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, by rw [y₀fr], by rw [y₀fr]; omega, fun _ _ => rfl,
      Or.inl ⟨y₀done, y₀kk, by omega, fun j hj => absurd hj (Nat.not_lt_zero _), y₀found, ?_, ?_⟩⟩
    · rw [y₀hd, y₀fr]; exact hC0
    · rw [y₀cur, y₀fr]; exact hW0
  obtain ⟨y, hrun, ⟨hregs, hF0, hF1, hmem, hcase⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := lim)
    (N := R + 2) (T := roundTime p m n d K) (body := body) (Inv w y₀ B A₀ (f + 4) (roundAlloc p m n d K))
    (fun z hz => by rw [hz.1 lim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀lim])
    (body_exec hw y₀ e_pb e_dd e_pa e_pq e_beta e_half y₀one y₀zero
      (by rw [y₀cst, y₀m _ (by omega)]) (by rw [y₀cd, y₀m _ (by omega)]) (by rw [y₀ca, y₀m _ (by omega)])
      y₀rr1 hBF hAF hQF hMb hδb hadjb hBb hWb hUb hSb (hfit.of_le (by
        have hRA' : (MaxMinorFinder.bareiss.rk A₀ + 2) * roundAlloc p m n d K ≤
            (m * d + 2) * roundAlloc p m n d K := hRA
        omega)))
    (by omega) hI₀
  rw [y₀ii, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have g : ∀ q : Fin 203, 176 ≤ q.val → q ≠ frontier → q ≠ found → q ≠ ell → q ≠ hd → q ≠ cur → q ≠ kk →
      q ≠ done → q ≠ ii → q ≠ t → q ≠ s → q ≠ rec → y.regs q = y₀.regs q := hregs
  rcases hcase with ⟨-, -, hbad, -⟩ | ⟨-, hfound, hell, hch, hcur⟩
  · omega
  have eT : (R + 2) * (roundTime p m n d K + 2) ≤ (m * d + 2) * (roundTime p m n d K + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨by unfold time; omega, hfound, hell, hch, hcur, by omega, by omega,
    fun a ha => by rw [hmem a (by omega), y₀m a ha], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_beta]
  · rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_half]
  · rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_pb]
  · rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_dd]
  · rw [g pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_pa]
  · rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), e_pq]

/-- **The exit search on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 203 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {K f : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hdd : x.regs (g dd) = d) (hB : RatFamAt w x.mem (x.regs (g pb)) B f)
    (hA : FMatAt w x.mem (x.regs (g pa)) A₀ f) (hQ : A0DataAt w x.mem (x.regs (g pq)) A₀ f)
    (hMb : ∀ i j, ratBits (A₀ i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K)
    (hWb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀ + 1, ∀ v ∈ wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k, ∀ j,
      ratBits (v j) ≤ K)
    (hUb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ u ∈ (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k).map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (u j) ≤ K)
    (hSb : ∀ k ≤ MaxMinorFinder.bareiss.rk A₀, ∀ v ∈ wongNextSpan MaxMinorFinder.bareiss A₀ (blowup B d)
      (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) k), ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc p m n d K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n d K) ∧
      y.regs (g found) = (exitRes B A₀).isSome.toNat ∧ (∀ ℓ, exitRes B A₀ = some ℓ → y.regs (g ell) = ℓ) ∧
      ChainOf (FListP w) y.mem (y.regs (g hd)) (wongChain B A₀ (exitLast B A₀)) (y.regs (g frontier)) ∧
      FVecListAt w y.mem (y.regs (g cur)) (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) (exitLast B A₀))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc p m n d K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pb) = x.regs (g pb) ∧ y.regs (g dd) = d ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pq) = x.regs (g pq) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hB hA hQ hMb hδb hadjb hBb hWb hUb hSb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

end ExitSearchW

end ShortestVectorLIP.WordRAM.IqsW
