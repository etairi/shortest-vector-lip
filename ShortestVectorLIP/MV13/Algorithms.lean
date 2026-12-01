import ShortestVectorLIP.MV13.IntLattice

/-!
# MV13.Algorithms

The algorithms of [MV13, §4] (D. Micciancio, P. Voulgaris, full version ECCC TR10-014 rev. 1) as
computable Lean functions on integer bases and integer targets, with the combinatorial facts that
need no geometry. Their correctness is proved in `MV13.CVPP` (Algorithm 1), `MV13.RankReduce`
(`RankReduce` of Algorithm 2) and `MV13.VoronoiCell` (`VRelevant`, Algorithm 3), by casting into
`Euclidean m` (`MV13.IntLattice`). New code; the loops follow the real-RAM programs of the
superlattice-svp formalization (`ExactCVP/CVPP.lean`, `ExactCVP/RankReduce.lean`).

Vectors are `Fin m → ℤ`; a basis of rank `k` is `B : Fin k → Fin m → ℤ` (rows). Rational numbers
appear only as the scan values `2⟨t, v⟩/‖v‖²` of Algorithm 1 and the Gram–Schmidt data of
`RankReduce` (`ShortestVectorLIP.LLL.gso` over `ℚ`). A Lean definition must terminate, so every
loop takes a fuel; `MV13.CVPP` and `MV13.RankReduce` prove that the fuel never runs out, so the
executed steps are MV13's, and the fuels are the explicit iteration bounds of `MV13.Bounds`.

## Algorithm 1 (CVPP)

> `CVPP2(t, V)`: `v = argmax_{v∈V} 2⟨t,v⟩/‖v‖²`; if `2⟨t,v⟩/‖v‖² ≤ 1` then return `t` else return
> `CVPP2(t − v, V)`. `CVPP(t, V)`: `α = 2 max_{v∈V} ⟨t,v⟩/‖v‖²`; if `α > 1` then
> `t' = CVPP2(t, ⌈α/2⌉V)`; return `CVPP(t', V)` else return `t`.

* `ratioZ t v = 2⟨t, v⟩/‖v‖²`; `argmaxZ t V`: one scan computing `max(0, max_v ratioZ t v)` and a
  maximizer (`argmaxZ_spec`). The value `0` for an empty or nonpositive scan only matters through
  the test `≤ 1`, which it passes.
* `cvpp2Z W f t` (fuel `f`), `cvppLoopZ V f₂ f t`, and `cvppZ r V t` with the fuels `2ʳ` for
  `CVPP2` (Lemma 4.1) and `⌈log₂⌈α₀⌉⌉ + 2` for `CVPP` (`depthZ`, Theorem 4.2's depth).

## Algorithm 2 (`RankReduce`, `VRelevant`)

> `RankReduce(t, B_n, cvp(·))`: `τ = ‖π⊥_{B_n}(t)‖`; `α = ⟨t, b*_n⟩/⟨b*_n, b*_n⟩`; `r ← t`;
> for `i ∈ ℤ` sorted by `|i + α|` do: `ℓᵢ² = ((i + α)‖b*_n‖)² + τ²`; if `ℓᵢ² < ‖r‖²` then
> `r' = cvp(t + i b_n)`; if `‖r'‖ < ‖r‖` then `r ← r'`; else return `r`.
> `VRelevant(B_n, V_{n−1})`: for `c ∈ {0,1}ⁿ` do `t_c = RankReduce(B_n c, B_n, CVPP(·, 2V_{n−1}))`;
> return `{t_c}`.

* `rrChooseQ`, `rrLoopZ`, `rankReduceZ`: the integers `i` are enumerated by `|i + α| = |i − a|`,
  `a = −α`, with two pointers `lo ≤ a ≤ hi` starting at `⌊a⌋, ⌊a⌋ + 1`, as in superlattice-svp.
  The fuel is `rrFuel B = ⌊√⌈Σᵢ ‖b*ᵢ‖² / ‖b*_n‖²⌉⌋ + 2` (ours): it exceeds MV13's bound
  `h = 1 + ⌊2μ(Λ_n)/‖b*_n‖⌋` on the number of calls, and it is at most `⌊2^{n/2}⌋ + 2` for an
  LLL-reduced basis.
* `vRelevantZ`: **with MV13's Algorithm 2 repaired**: `RankReduce` is called with the basis `2B_n`,
  not `B_n`. VRelevant must find a shortest vector of each coset `t + 2Λ_n`, and its oracle
  `CVPP(·, 2V_{n−1})` solves CVP in `2Λ_{n−1}`, the sublattice of `2B_n`; as printed (basis `B_n`)
  `RankReduce` searches the cosets `t + Λ_n` instead and, e.g., returns `{±e₁}` as the relevant
  vectors of `ℤ²` (the issue is recorded in the README of superlattice-svp). `bits01 n` lists
  `{0,1}ⁿ`.

## Algorithm 3 (`VFilter`, `VoronoiCell`)

> `VFilter(U)`: `V ← ∅`; for `u ∈ U \ {0}` sorted by `‖u‖` do: if `∀ v ∈ V. ‖2v − u‖ > ‖u‖` then
> `V ← V ∪ {u}`; return `V`. `VoronoiCell(B)`: `B ← Preprocess(B)` (LLL); `V₁ = {b₁, −b₁}`;
> for `k = 2 … n` do `U_k = VRelevant(B_k, V_{k−1})`; `V_k = VFilter(±U_k)`; return `V_n`.

* `vFilterZ`: the sort is `List.mergeSort` by squared norm; `V ∪ {u}` is `V ++ [u]` (the test
  itself rejects a second copy of `u`: `v = u` gives `‖2v − u‖ = ‖u‖`). `vFilter_spec` is the
  combinatorial core of Lemma 4.9: from MV13's two observations (as hypotheses) the output is
  exactly the relevant vectors of `U`, each once.
* `voronoiLevels B j` (`V_j` for the prefix `B_j`), `voronoiCellZ B` (with our `LLL.lllInt` as
  `Preprocess`), `linIndepTest`, and `mv13Run B`: the empty list unless the rows of `B` are
  linearly independent.
-/

namespace ShortestVectorLIP.MV13

open ShortestVectorLIP.LLL (toK vecK gso gsNormSq proj lllInt)

variable {m : ℕ}

/-! ## Algorithm 1: CVPP -/

/-- `2⟨t, v⟩/‖v‖²` for integer vectors (`0` for `v = 0`). -/
def ratioZ (t v : Fin m → ℤ) : ℚ := 2 * ((t ⬝ᵥ v : ℤ) : ℚ) / ((v ⬝ᵥ v : ℤ) : ℚ)

/-- One step of the scan: keep the larger value (ties keep the earlier vector). -/
def pickZ (t : Fin m → ℤ) (best : ℚ × (Fin m → ℤ)) (v : Fin m → ℤ) : ℚ × (Fin m → ℤ) :=
  if best.1 < ratioZ t v then (ratioZ t v, v) else best

/-- **The scan** `max(0, max_{v∈V} 2⟨t,v⟩/‖v‖²)` with a maximizer. -/
def argmaxZ (t : Fin m → ℤ) (V : List (Fin m → ℤ)) : ℚ × (Fin m → ℤ) :=
  V.foldl (pickZ t) (0, 0)

theorem foldl_pickZ_spec (t : Fin m → ℤ) (V : List (Fin m → ℤ)) (init : ℚ × (Fin m → ℤ)) :
    init.1 ≤ (V.foldl (pickZ t) init).1 ∧ (∀ v ∈ V, ratioZ t v ≤ (V.foldl (pickZ t) init).1) ∧
      (V.foldl (pickZ t) init = init ∨
        ((V.foldl (pickZ t) init).2 ∈ V ∧
          ratioZ t (V.foldl (pickZ t) init).2 = (V.foldl (pickZ t) init).1)) := by
  induction V generalizing init with
  | nil => simp
  | cons a V ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (pickZ t init a)
    have ha : ratioZ t a ≤ (pickZ t init a).1 ∧ init.1 ≤ (pickZ t init a).1 := by
      unfold pickZ; split_ifs with h
      · exact ⟨le_rfl, h.le⟩
      · exact ⟨not_lt.mp h, le_rfl⟩
    refine ⟨ha.2.trans h1, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ha.1.trans h1
      · exact h2 v hv
    · rcases h3 with h3 | h3
      · rw [h3]
        unfold pickZ
        split_ifs with h
        · exact Or.inr ⟨List.mem_cons_self, rfl⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨List.mem_cons_of_mem _ h3.1, h3.2⟩

/-- The scan returns `q = max(0, max ratios)`, and a maximizer in `V` when `q > 0`. -/
theorem argmaxZ_spec (t : Fin m → ℤ) (V : List (Fin m → ℤ)) :
    0 ≤ (argmaxZ t V).1 ∧ (∀ v ∈ V, ratioZ t v ≤ (argmaxZ t V).1) ∧
      (0 < (argmaxZ t V).1 → (argmaxZ t V).2 ∈ V ∧ ratioZ t (argmaxZ t V).2 = (argmaxZ t V).1) := by
  obtain ⟨h1, h2, h3⟩ := foldl_pickZ_spec t V (0, 0)
  refine ⟨h1, h2, fun hpos => ?_⟩
  rcases h3 with h3 | h3
  · unfold argmaxZ at hpos; rw [h3] at hpos; exact absurd hpos (lt_irrefl 0)
  · exact h3

/-- **`CVPP2`** of Algorithm 1 on the list `W` (MV13 calls it with `W = cV`), with fuel. -/
def cvpp2Z (W : List (Fin m → ℤ)) : ℕ → (Fin m → ℤ) → (Fin m → ℤ)
  | 0, t => t
  | f + 1, t => if (argmaxZ t W).1 ≤ 1 then t else cvpp2Z W f (t - (argmaxZ t W).2)

/-- The scale `⌈α/2⌉` of `CVPP`. -/
def scaleOf (α : ℚ) : ℕ := ⌈α / 2⌉₊

/-- **`CVPP`** of Algorithm 1 with fuel `f` (and fuel `f₂` for its calls to `CVPP2`). -/
def cvppLoopZ (V : List (Fin m → ℤ)) (f₂ : ℕ) : ℕ → (Fin m → ℤ) → (Fin m → ℤ)
  | 0, t => t
  | f + 1, t =>
    if (argmaxZ t V).1 ≤ 1 then t
    else cvppLoopZ V f₂ f (cvpp2Z (V.map (((scaleOf (argmaxZ t V).1 : ℕ) : ℤ) • ·)) f₂ t)

/-- The depth `κ = ⌈log₂ ⌈α⌉⌉` of `CVPP` for the scan maximum `α`. -/
def depthZ (α : ℚ) : ℕ := Nat.clog 2 ⌈α⌉₊

/-- **`CVPP`** (Algorithm 1) for a lattice of rank `r` with the list `V` of its relevant vectors:
the first scan gives the fuel `κ + 2`, and `CVPP2` gets `2ʳ`. -/
def cvppZ (r : ℕ) (V : List (Fin m → ℤ)) (t : Fin m → ℤ) : Fin m → ℤ :=
  cvppLoopZ V (2 ^ r) (depthZ (argmaxZ t V).1 + 2) t

/-! ## Algorithm 2: RankReduce -/

/-- The next layer index: the closer of `lo`, `hi` to `a` (ties to `hi`). -/
def rrChooseQ (a : ℚ) (lo hi : ℤ) : ℤ := if |(hi : ℚ) - a| ≤ |(lo : ℚ) - a| then hi else lo

/-- **The loop of `RankReduce`**, with fuel. `a = −α`, `g = ‖b*ₙ‖²`, `τ2 = τ²`; the integers
strictly between `lo` and `hi` have been visited, `x` is the current `r`. -/
def rrLoopZ (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) (a g τ2 : ℚ) :
    ℕ → ℤ → ℤ → (Fin m → ℤ) → (Fin m → ℤ)
  | 0, _, _, x => x
  | f + 1, lo, hi, x =>
    if ((rrChooseQ a lo hi : ℚ) - a) ^ 2 * g + τ2 < ((x ⬝ᵥ x : ℤ) : ℚ) then
      rrLoopZ cvp t bn a g τ2 f
        (if rrChooseQ a lo hi = hi then lo else lo - 1)
        (if rrChooseQ a lo hi = hi then hi + 1 else hi)
        (if cvp (t + rrChooseQ a lo hi • bn) ⬝ᵥ cvp (t + rrChooseQ a lo hi • bn) < x ⬝ᵥ x then
          cvp (t + rrChooseQ a lo hi • bn) else x)
    else x

/-- The fuel of `RankReduce`: `⌊√⌈Σᵢ ‖b*ᵢ‖² / ‖b*_n‖²⌉⌋ + 2` (ours). -/
def rrFuel {r : ℕ} (B : Fin (r + 1) → Fin m → ℤ) : ℕ :=
  Nat.sqrt ⌈(∑ i, gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) i) /
    gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r)⌉₊ + 2

/-- `−α = −⟨t, b*_n⟩/‖b*_n‖²` (the center `a` of the enumeration of the layers). -/
def rrCenter {r : ℕ} (B : Fin (r + 1) → Fin m → ℤ) (t : Fin m → ℤ) : ℚ :=
  -((vecK t ⬝ᵥ gso (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r)) /
    gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r))

/-- `τ² = ‖π⊥_{B_n}(t)‖²`. -/
def rrTau2 {r : ℕ} (B : Fin (r + 1) → Fin m → ℤ) (t : Fin m → ℤ) : ℚ :=
  proj (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) (vecK t) ⬝ᵥ
    proj (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) (vecK t)

/-- **`RankReduce`** of Algorithm 2: a shortest vector of `t + L(B_n)` from the oracle `cvp` for
`L(B_{n−1})` (`B_{n−1} = B ∘ Fin.castSucc`). -/
def rankReduceZ {r : ℕ} (B : Fin (r + 1) → Fin m → ℤ) (cvp : (Fin m → ℤ) → (Fin m → ℤ))
    (t : Fin m → ℤ) : Fin m → ℤ :=
  rrLoopZ cvp t (B (Fin.last r)) (rrCenter B t)
    (gsNormSq (toK B : Fin (r + 1) → Fin m → ℚ) (Fin.last r)) (rrTau2 B t) (rrFuel B)
    ⌊rrCenter B t⌋ (⌊rrCenter B t⌋ + 1) t

/-! ## Algorithm 2: VRelevant -/

/-- The list of all `c ∈ {0,1}ʲ`. -/
def bits01 : (j : ℕ) → List (Fin j → ℤ)
  | 0 => [fun _ => 0]
  | j + 1 => (bits01 j).flatMap fun c => [Fin.cons 0 c, Fin.cons 1 c]

theorem length_bits01 : ∀ j, (bits01 j).length = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    rw [bits01, List.length_flatMap]
    simp only [List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, length_bits01 j, pow_succ]
    simp [mul_comm]

theorem mem_bits01 : ∀ {j : ℕ} (c : Fin j → ℤ), c ∈ bits01 j ↔ ∀ i, c i = 0 ∨ c i = 1
  | 0, c => by
    simp only [bits01, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | j + 1, c => by
    simp only [bits01, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨d, hd, rfl | rfl⟩ <;> intro i <;> cases i using Fin.cases with
      | zero => simp
      | succ i' => simpa using (mem_bits01 d).mp hd i'
    · intro h
      refine ⟨Fin.tail c, (mem_bits01 _).mpr fun i => h i.succ, ?_⟩
      rcases h 0 with h0 | h0
      · left; rw [← h0, Fin.cons_self_tail]
      · right; rw [← h0, Fin.cons_self_tail]

/-- **`VRelevant`** of Algorithm 2, **with the basis `2B_n` in `RankReduce`** (MV13's misprint
repaired, see the module docstring): for each `c ∈ {0,1}ⁿ` a shortest vector of `B_n c + 2Λ_n`,
from the list `V` of relevant vectors of `Λ_{n−1}` (`n = j + 1`). -/
def vRelevantZ {j : ℕ} (B : Fin (j + 1) → Fin m → ℤ) (V : List (Fin m → ℤ)) :
    List (Fin m → ℤ) :=
  (bits01 (j + 1)).map fun c =>
    rankReduceZ (fun i => (2 : ℤ) • B i) (cvppZ j (V.map ((2 : ℤ) • ·))) (∑ i, c i • B i)

theorem length_vRelevantZ {j : ℕ} (B : Fin (j + 1) → Fin m → ℤ) (V : List (Fin m → ℤ)) :
    (vRelevantZ B V).length = 2 ^ (j + 1) := by
  rw [vRelevantZ, List.length_map, length_bits01]

/-! ## Algorithm 3: VFilter -/

/-- The test of `VFilter`: `‖2v − u‖ > ‖u‖` for every `v ∈ V`. -/
def vTest (V : List (Fin m → ℤ)) (u : Fin m → ℤ) : Bool :=
  V.all fun v => decide (u ⬝ᵥ u < ((2 : ℤ) • v - u) ⬝ᵥ ((2 : ℤ) • v - u))

/-- One step of `VFilter`. -/
def vFilterStep (V : List (Fin m → ℤ)) (u : Fin m → ℤ) : List (Fin m → ℤ) :=
  if vTest V u then V ++ [u] else V

/-- The order of `VFilter`: by squared norm. -/
def normLe (a b : Fin m → ℤ) : Bool := decide (a ⬝ᵥ a ≤ b ⬝ᵥ b)

/-- **`VFilter`** of Algorithm 3. -/
def vFilterZ (U : List (Fin m → ℤ)) : List (Fin m → ℤ) :=
  ((U.filter fun u => decide (u ≠ 0)).mergeSort normLe).foldl vFilterStep []

theorem sorted_normLe (U : List (Fin m → ℤ)) :
    (U.mergeSort normLe).Pairwise fun a b => a ⬝ᵥ a ≤ b ⬝ᵥ b := by
  have h := List.pairwise_mergeSort (le := normLe)
    (fun a b c hab hbc => by
      simp only [normLe, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b => by
      simp only [normLe, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) U
  exact h.imp fun hab => by simpa [normLe] using hab

theorem length_foldl_vFilterStep_le (S V : List (Fin m → ℤ)) :
    (S.foldl vFilterStep V).length ≤ V.length + S.length := by
  induction S generalizing V with
  | nil => simp
  | cons u S ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    unfold vFilterStep
    split_ifs <;> simp only [List.length_append, List.length_cons,
      List.length_nil] <;> omega

theorem length_vFilterZ_le (U : List (Fin m → ℤ)) : (vFilterZ U).length ≤ U.length := by
  refine (length_foldl_vFilterStep_le _ _).trans ?_
  simp only [List.length_nil, zero_add, List.length_mergeSort]
  exact List.length_filter_le _ _

/-- **The combinatorial core of [MV13, Lemma 4.9].** Let `R` (relevance) and `P` (lattice
membership) be predicates such that relevant vectors are nonzero, and MV13's two observations
hold: (1) for relevant `u`, every `v ∈ Λ \ {0, u}` has `‖2v − u‖ > ‖u‖`; (2) for nonzero
nonrelevant `u ∈ Λ`, some relevant `v` has `‖v‖ < ‖u‖` and `‖2v − u‖ ≤ ‖u‖`. Processing a list
`P' ++ S` sorted by norm that contains every relevant vector, from the state `V` holding exactly the
relevant vectors of `P'` (each once), gives exactly the relevant vectors of `P' ++ S`, each once. -/
theorem foldl_vFilterStep_spec {R P : (Fin m → ℤ) → Prop} (hR0 : ∀ u, R u → u ≠ 0)
    (hRP : ∀ u, R u → P u)
    (hobs1 : ∀ u v, R u → P v → v ≠ 0 → v ≠ u →
      u ⬝ᵥ u < ((2 : ℤ) • v - u) ⬝ᵥ ((2 : ℤ) • v - u))
    (hobs2 : ∀ u, P u → u ≠ 0 → ¬ R u → ∃ v, R v ∧ v ⬝ᵥ v < u ⬝ᵥ u ∧
      ((2 : ℤ) • v - u) ⬝ᵥ ((2 : ℤ) • v - u) ≤ u ⬝ᵥ u) :
    ∀ (S P' V : List (Fin m → ℤ)), (P' ++ S).Pairwise (fun a b => a ⬝ᵥ a ≤ b ⬝ᵥ b) →
      (∀ u ∈ P' ++ S, P u ∧ u ≠ 0) → (∀ v, R v → v ∈ P' ++ S) → V.Nodup →
      (∀ v, v ∈ V ↔ R v ∧ v ∈ P') →
      (S.foldl vFilterStep V).Nodup ∧ ∀ v, v ∈ S.foldl vFilterStep V ↔ R v ∧ v ∈ P' ++ S := by
  intro S
  induction S with
  | nil => intro P' V _ _ _ hV hVR; simpa using ⟨hV, hVR⟩
  | cons u S ih =>
    intro P' V hsort hPS hall hV hVR
    rw [List.foldl_cons]
    have hsort' : (P' ++ [u] ++ S).Pairwise (fun a b => a ⬝ᵥ a ≤ b ⬝ᵥ b) := by simpa using hsort
    have hPS' : ∀ w ∈ P' ++ [u] ++ S, P w ∧ w ≠ 0 := by simpa using hPS
    have hall' : ∀ v, R v → v ∈ P' ++ [u] ++ S := by simpa using hall
    have huP : P u ∧ u ≠ 0 := hPS u (by simp)
    rw [show P' ++ u :: S = P' ++ [u] ++ S by simp]
    -- the elements of `V` are relevant, in `Λ`, nonzero
    have hVmem : ∀ v ∈ V, R v ∧ P v ∧ v ≠ 0 := fun v hv =>
      ⟨((hVR v).mp hv).1, hRP v ((hVR v).mp hv).1, hR0 v ((hVR v).mp hv).1⟩
    by_cases hRu : R u
    · by_cases huV : u ∈ V
      · -- a second copy of `u` fails the test at `v = u`
        have htest : vTest V u = false := by
          simp only [vTest, List.all_eq_false]
          refine ⟨u, huV, ?_⟩
          have : (2 : ℤ) • u - u = u := by rw [two_smul]; abel
          rw [this]
          simp
        have hstep : vFilterStep V u = V := by simp [vFilterStep, htest]
        rw [hstep]
        refine ih (P' ++ [u]) V hsort' hPS' hall' hV fun v => ?_
        rw [hVR v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2]⟩
        · rintro ⟨h1, h2⟩
          rcases List.mem_append.mp h2 with h2 | h2
          · exact ⟨h1, h2⟩
          · rw [List.mem_singleton.mp h2]; exact ⟨hRu, ((hVR u).mp huV).2⟩
      · have htest : vTest V u = true := by
          simp only [vTest, List.all_eq_true, decide_eq_true_eq]
          intro v hv
          exact hobs1 u v hRu (hVmem v hv).2.1 (hVmem v hv).2.2 (fun h => huV (h ▸ hv))
        have hstep : vFilterStep V u = V ++ [u] := by simp [vFilterStep, htest]
        rw [hstep]
        refine ih (P' ++ [u]) (V ++ [u]) hsort' hPS' hall' ?_ fun v => ?_
        · exact List.nodup_append.mpr ⟨hV, List.nodup_singleton u, fun a ha b hb =>
            fun hab => huV (by rw [List.mem_singleton.mp hb] at hab; exact hab ▸ ha)⟩
        · simp only [List.mem_append, List.mem_singleton, hVR v]
          constructor
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨h1, Or.inl h2⟩
            · exact ⟨hRu, Or.inr rfl⟩
          · rintro ⟨h1, h2 | rfl⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr rfl
    · -- a nonrelevant `u` fails the test at a shorter relevant `v`, already in `V`
      obtain ⟨v, hRv, hvu, h2vu⟩ := hobs2 u huP.1 huP.2 hRu
      have hvP' : v ∈ P' := by
        have hv := hall v hRv
        rcases List.mem_append.mp hv with hv | hv
        · exact hv
        · exfalso
          rcases List.mem_cons.mp hv with rfl | hv
          · exact lt_irrefl _ hvu
          · have hpair := (List.pairwise_append.mp hsort).2.1
            have := (List.pairwise_cons.mp hpair).1 v hv
            exact absurd this (not_le.mpr hvu)
      have htest : vTest V u = false := by
        simp only [vTest, List.all_eq_false]
        exact ⟨v, (hVR v).mpr ⟨hRv, hvP'⟩, by simpa using h2vu⟩
      have hstep : vFilterStep V u = V := by simp [vFilterStep, htest]
      rw [hstep]
      refine ih (P' ++ [u]) V hsort' hPS' hall' hV fun w => ?_
      rw [hVR w]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2]⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_append.mp h2 with h2 | h2
        · exact ⟨h1, h2⟩
        · rw [List.mem_singleton.mp h2] at h1; exact absurd h1 hRu

/-- **[MV13, Lemma 4.9], combinatorial form**: under MV13's two observations (hypotheses as in
`foldl_vFilterStep_spec`), for a list `U ⊆ Λ` containing every relevant vector, `vFilterZ U` lists
exactly the relevant vectors, each once. -/
theorem vFilter_spec {R P : (Fin m → ℤ) → Prop} (hR0 : ∀ u, R u → u ≠ 0)
    (hRP : ∀ u, R u → P u)
    (hobs1 : ∀ u v, R u → P v → v ≠ 0 → v ≠ u →
      u ⬝ᵥ u < ((2 : ℤ) • v - u) ⬝ᵥ ((2 : ℤ) • v - u))
    (hobs2 : ∀ u, P u → u ≠ 0 → ¬ R u → ∃ v, R v ∧ v ⬝ᵥ v < u ⬝ᵥ u ∧
      ((2 : ℤ) • v - u) ⬝ᵥ ((2 : ℤ) • v - u) ≤ u ⬝ᵥ u)
    {U : List (Fin m → ℤ)} (hU : ∀ u ∈ U, P u) (hall : ∀ v, R v → v ∈ U) :
    (vFilterZ U).Nodup ∧ ∀ v, v ∈ vFilterZ U ↔ R v := by
  set S := (U.filter fun u => decide (u ≠ 0)).mergeSort normLe with hS
  have hmemS : ∀ u, u ∈ S ↔ u ∈ U ∧ u ≠ 0 := fun u => by
    simp [hS, List.mem_mergeSort, List.mem_filter]
  have h := foldl_vFilterStep_spec hR0 hRP hobs1 hobs2 S [] []
    (by simpa using sorted_normLe _) (fun u hu => by
      have := (hmemS u).mp (by simpa using hu); exact ⟨hU u this.1, this.2⟩)
    (fun v hv => by simpa [hmemS] using ⟨hall v hv, hR0 v hv⟩) List.nodup_nil (by simp)
  refine ⟨h.1, fun v => ?_⟩
  rw [vFilterZ, ← hS, h.2 v]
  simp only [List.nil_append, hmemS]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', hall v h', hR0 v h'⟩⟩

/-! ## Algorithm 3: VoronoiCell -/

/-- **The Voronoi cells of the prefixes** `Λ_j = L(B_j)` (Algorithm 3, the loop of
`VoronoiCell`): `V₀ = []`, `V₁ = [b₀, −b₀]`, `V_{j+1} = VFilter(±VRelevant(B_{j+1}, V_j))`. -/
def voronoiLevels {k : ℕ} (B : Fin k → Fin m → ℤ) : ℕ → List (Fin m → ℤ)
  | 0 => []
  | 1 => [prefixZ B 1 0, -prefixZ B 1 0]
  | j + 2 =>
    vFilterZ (vRelevantZ (prefixZ B (j + 2)) (voronoiLevels B (j + 1)) ++
      (vRelevantZ (prefixZ B (j + 2)) (voronoiLevels B (j + 1))).map Neg.neg)

/-- **`VoronoiCell`** of Algorithm 3: `Preprocess` (our LLL, `ShortestVectorLIP.LLL.lllInt`) and
the levels `1, …, k`. -/
def voronoiCellZ {k : ℕ} (B : Fin k → Fin m → ℤ) : List (Fin m → ℤ) :=
  voronoiLevels (lllInt B) k

/-- The test for linearly independent rows: all Gram–Schmidt vectors over `ℚ` are nonzero. -/
def linIndepTest {k : ℕ} (B : Fin k → Fin m → ℤ) : Bool :=
  decide (∀ i, gsNormSq (toK B : Fin k → Fin m → ℚ) i ≠ 0)

/-- **The [MV13] Voronoi cell algorithm** on an arbitrary integer matrix: `VoronoiCell(B)` when
the rows are linearly independent, the empty list otherwise. -/
def mv13Run {k : ℕ} (B : Fin k → Fin m → ℤ) : List (Fin m → ℤ) :=
  if linIndepTest B then voronoiCellZ B else []

end ShortestVectorLIP.MV13
