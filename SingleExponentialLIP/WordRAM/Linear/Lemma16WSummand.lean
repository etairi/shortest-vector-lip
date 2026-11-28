import SingleExponentialLIP.WordRAM.Linear.HalvingTools8

/-!
# Lemma 16 on the word RAM: the summand of a halving step (Level F, the dichotomy, the flags)

The halving step of Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors* (Lemma 14, Section 5.1; Level F in `Algorithm/BalancedSplitF.lean`) intersects
`T` with the ambient isotypic summands `E_j` of Lemma 15 and applies the dichotomy `pickF` to the
dimensions `dimsF`: a balanced selection `I` gives the basis of `T ∩ ⨆_{j ∈ I} E_j`, a large summand
`i` gives the equations of `T ∩ E_i`. This file isolates that part (`summandF`) and provides the
small word-RAM routines it needs; the routines computing it are in
`WordRAM/Linear/Lemma16WSummand2.lean`. No numbered statement of the paper is proved here.

## Level F

* `summandF FO d mats eqs : Bool × List (Vec d)`: `(true, eqsBasis (eqs ++ rowsOf (sumMat FO mats I)))`
  for a balanced selection `I`, `(false, eqs ++ rowsOf (sumMat FO mats [i]))` for a large summand
  `i`; `summandF_of_balanced`, `summandF_of_large`, `summandF_fst_iff`, and `match_pickF_eq` (the
  `match` on `pickF d (dimsF FO mats eqs)` of `halvingStepF`/`homStepF` as an `if` on `summandF`).
* `PickAt p kind lo hi`: the outcome of the dichotomy as words (`kind = 0`, `lo = i`, `hi = i + 1`
  for `.large i`; `kind = 1` and `I = List.range' lo (hi - lo)` for `.balanced I`).
* `firstIdx_append_singleton`, `find?_range_succ`: the loop steps of `firstIdx` and `prefixLen`.
* `flagsOf N lo hi` (the flags of an interval), `flagList_range'` (the flags `IsoSum.flagList` of
  the selection `List.range' lo (hi - lo)`).

## Programs

* `FlagsW` (10 registers): the word array `flagsOf N lo hi` at the frontier;
  `time N = 10 N + 12`, `alloc N = N`.
* `PickW` (16 registers): the outcome `PickAt (pickF d ds)` of the dichotomy from the word array
  `ds` (three scans: the first large entry, the first entry of at least a third, the shortest
  prefix of at least a third); no memory is written; `time n = 3 (16 n + 2) + 40`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF

/-! ### Level F: the summand -/

section LevelF

variable (FO : FactorOracle)

/-- **The summand of a halving step**: the dichotomy `pickF` on the dimensions of the
intersections of `T` (equations `eqs`) with the ambient summands of `mats`; for a balanced
selection `I`, the flag `true` and the basis of `T ∩ ⨆_{j ∈ I} E_j`; for a large summand `i`, the
flag `false` and the equations of `T ∩ E_i`. -/
def summandF (d : ℕ) (mats : List (Isotypic.Mat d)) (eqs : List (Vec d)) :
    Bool × List (Vec d) :=
  match pickF d (dimsF FO mats eqs) with
  | .balanced I => (true, eqsBasis (eqs ++ rowsOf (sumMat FO mats I)))
  | .large i => (false, eqs ++ rowsOf (sumMat FO mats [i]))

variable {FO}

/-- The summand for a balanced selection. -/
theorem summandF_of_balanced {d : ℕ} {mats : List (Isotypic.Mat d)} {eqs : List (Vec d)}
    {I : List ℕ} (h : pickF d (dimsF FO mats eqs) = .balanced I) :
    summandF FO d mats eqs = (true, eqsBasis (eqs ++ rowsOf (sumMat FO mats I))) := by
  unfold summandF
  rw [h]

/-- The summand for a large summand. -/
theorem summandF_of_large {d : ℕ} {mats : List (Isotypic.Mat d)} {eqs : List (Vec d)}
    {i : ℕ} (h : pickF d (dimsF FO mats eqs) = .large i) :
    summandF FO d mats eqs = (false, eqs ++ rowsOf (sumMat FO mats [i])) := by
  unfold summandF
  rw [h]

/-- The flag of the summand is the balanced case of the dichotomy. -/
theorem summandF_fst_iff {d : ℕ} (mats : List (Isotypic.Mat d)) (eqs : List (Vec d)) :
    (summandF FO d mats eqs).1 = true ↔ ∃ I, pickF d (dimsF FO mats eqs) = .balanced I := by
  rcases h : pickF d (dimsF FO mats eqs) with i | I
  · rw [summandF_of_large h]
    simp
  · rw [summandF_of_balanced h]
    simp

/-- **The dichotomy of the halving step through `summandF`**: the `match` on
`pickF d (dimsF FO mats eqs)` of `halvingStepF` and `homStepF` (after which only the computed
list is used) is an `if` on the flag of `summandF`. -/
theorem match_pickF_eq {d : ℕ} (mats : List (Isotypic.Mat d)) (eqs : List (Vec d)) {α : Sort*}
    (F G : List (Vec d) → α) :
    (match pickF d (dimsF FO mats eqs) with
      | .balanced I => F (eqsBasis (eqs ++ rowsOf (sumMat FO mats I)))
      | .large i => G (eqs ++ rowsOf (sumMat FO mats [i]))) =
      if (summandF FO d mats eqs).1 = true then F (summandF FO d mats eqs).2
      else G (summandF FO d mats eqs).2 := by
  rcases h : pickF d (dimsF FO mats eqs) with i | I
  · rw [summandF_of_large h]
    rfl
  · rw [summandF_of_balanced h]
    rfl

end LevelF

/-! ### Level F: the dichotomy as words -/

section Pick

/-- **The outcome of the dichotomy as words**: a large summand `i` is `kind = 0`, `lo = i`,
`hi = i + 1`; a balanced selection `I` is `kind = 1` with `I` the interval `[lo, hi)`. -/
def PickAt (p : Pick) (kind lo hi : ℕ) : Prop :=
  match p with
  | .large i => kind = 0 ∧ lo = i ∧ hi = i + 1
  | .balanced I => kind = 1 ∧ lo ≤ hi ∧ I = List.range' lo (hi - lo)

/-- **`firstIdx` on one more entry.** -/
theorem firstIdx_append_singleton (p : ℕ → Bool) :
    ∀ (l : List ℕ) (a : ℕ),
      firstIdx p (l ++ [a]) = (firstIdx p l).or (if p a = true then some l.length else none)
  | [], a => by
    by_cases ha : p a = true
    · simp [firstIdx, ha]
    · simp [firstIdx, ha]
  | b :: l, a => by
    have ih := firstIdx_append_singleton p l a
    by_cases hb : p b = true
    · simp [firstIdx, hb]
    · simp only [List.cons_append, firstIdx, hb, Bool.false_eq_true, ↓reduceIte, ih,
        List.length_cons]
      rcases firstIdx p l with _ | i
      · by_cases ha : p a = true
        · simp [ha]
        · simp [ha]
      · simp

/-- **`firstIdx` on the prefixes**: the prefix of length `j + 1`. -/
theorem firstIdx_take_succ (p : ℕ → Bool) {ds : List ℕ} {j : ℕ} (hj : j < ds.length) :
    firstIdx p (ds.take (j + 1)) =
      (firstIdx p (ds.take j)).or (if p ds[j] = true then some j else none) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    firstIdx_append_singleton, List.length_take, min_eq_left hj.le]

/-- **`find?` on the range, one more candidate.** -/
theorem find?_range_succ (q : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).find? q =
      ((List.range k).find? q).or (if q k = true then some k else none) := by
  rw [List.range_succ, List.find?_append]
  by_cases hk : q k = true
  · simp [hk]
  · simp [hk]

/-- The values of `find?` on the range are in the range. -/
theorem find?_range_lt {q : ℕ → Bool} {k i : ℕ} (h : (List.range k).find? q = some i) :
    i < k :=
  List.mem_range.1 (List.mem_of_find?_eq_some h)

/-- `prefixLen` through the candidates below the length. -/
theorem prefixLen_eq (d : ℕ) (ds : List ℕ) :
    prefixLen d ds =
      ((List.range ds.length).find? fun k => decide (d ≤ 3 * (ds.take k).sum)).getD ds.length := by
  unfold prefixLen
  rw [find?_range_succ]
  rcases (List.range ds.length).find? fun k => decide (d ≤ 3 * (ds.take k).sum) with _ | i
  · simp only [Option.none_or]
    split <;> rfl
  · simp

/-- `prefixLen` is at most the length. -/
theorem prefixLen_le (d : ℕ) (ds : List ℕ) : prefixLen d ds ≤ ds.length := by
  rw [prefixLen_eq]
  rcases h : (List.range ds.length).find? fun k => decide (d ≤ 3 * (ds.take k).sum) with _ | i
  · simp
  · exact (find?_range_lt h).le

/-- A returned index of `firstIdx` is in the list. -/
theorem firstIdx_lt {p : ℕ → Bool} {ds : List ℕ} {i : ℕ} (h : firstIdx p ds = some i) :
    i < ds.length :=
  (firstIdx_some h).1

end Pick

/-! ### Level F: flags of intervals -/

section Flags

/-- **The flags of an interval** `[lo, hi)` among `N` indices. -/
def flagsOf (N lo hi : ℕ) : List ℕ :=
  (List.range N).map fun i => if lo ≤ i ∧ i < hi then 1 else 0

/-- The length of the flags. -/
@[simp] theorem length_flagsOf (N lo hi : ℕ) : (flagsOf N lo hi).length = N := by
  simp [flagsOf]

/-- The flags of an interval, entry by entry. -/
theorem getD_flagsOf {N lo hi i : ℕ} (hi' : i < N) :
    (flagsOf N lo hi).getD i 0 = if lo ≤ i ∧ i < hi then 1 else 0 := by
  unfold flagsOf
  rw [List.getD_map_range _ _ hi']

/-- **The flags of the selection `List.range' lo (hi - lo)`** (`IsoSum.flagList`). -/
theorem flagList_range' (L : List (List ℤ)) {lo hi : ℕ} (h : lo ≤ hi) :
    IsoSum.flagList L (Finset.univ.filter fun j : Fin L.length => j.val ∈ List.range' lo (hi - lo)) =
      flagsOf L.length lo hi := by
  unfold IsoSum.flagList flagsOf
  refine List.map_congr_left fun i hi' => ?_
  have hiL : i < L.length := List.mem_range.1 hi'
  unfold IsoSum.flagAt
  rw [dite_eq_left hiL]
  have hmem : (⟨i, hiL⟩ : Fin L.length) ∈
      (Finset.univ.filter fun j : Fin L.length => j.val ∈ List.range' lo (hi - lo)) ↔
      lo ≤ i ∧ i < hi := by
    rw [Finset.mem_filter, List.mem_range'_1]
    simp only [Finset.mem_univ, true_and]
    omega
  by_cases hc : lo ≤ i ∧ i < hi
  · rw [ite_eq_left hc, ite_eq_left (decide_eq_true (hmem.2 hc))]
  · rw [ite_eq_right hc, ite_eq_right (by
      rw [decide_eq_true_iff]; exact fun h' => hc (hmem.1 h'))]

/-- The selection of a single index is an interval. -/
theorem range'_singleton (j : ℕ) : List.range' j (j + 1 - j) = [j] := by
  rw [Nat.add_sub_cancel_left]
  rfl

end Flags

/-! ### `FlagsW`: the flags of an interval -/

namespace FlagsW

/-- Input: the number `N` of indices (preserved). -/
abbrev n : Fin 10 := 0
/-- Input: the start `lo` of the interval (preserved). -/
abbrev lo : Fin 10 := 1
/-- Input: the end `hi` of the interval (preserved). -/
abbrev hi : Fin 10 := 2
/-- The frontier. -/
abbrev frontier : Fin 10 := 3
/-- Output: the address of the flags, the initial frontier. -/
abbrev res : Fin 10 := 4
/-- Loop index. -/
abbrev i : Fin 10 := 5
/-- Address scratch. -/
abbrev a : Fin 10 := 6
/-- Constant one. -/
abbrev one : Fin 10 := 7
/-- Constant zero. -/
abbrev zero : Fin 10 := 8
/-- Scratch. -/
abbrev t : Fin 10 := 9

/-- Index `i`: the flag of `lo ≤ i < hi`. -/
def body : Code .standard 10 := ram[
  a ← res + i;
  if i < lo then [ *a ← zero ] else [ if i < hi then [ *a ← one ] else [ *a ← zero ] ];
  i ← i + one ]

/-- **The flags of `[lo, hi)`** among `N` indices, at the frontier. -/
def program : Code .standard 10 := ram[
  one ← #1; zero ← #0; res ← frontier; t ← res + n; frontier ← t; i ← #0;
  while i < n do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := 10 * N + 12

/-- The cells allocated. -/
def alloc (N : ℕ) : ℕ := N

/-- The invariant after `i₀` indices. -/
def Inv (x : Data 10) (N LO HI f : ℕ) (i₀ : ℕ) (y : Data 10) : Prop :=
  y.regs n = N ∧ y.regs lo = LO ∧ y.regs hi = HI ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧ y.regs frontier = f + N ∧
    (∀ c, (c < f ∨ f + i₀ ≤ c) → y.mem c = x.mem c) ∧
    ∀ k < i₀, y.mem (f + k) = if LO ≤ k ∧ k < HI then 1 else 0

/-- **One index.** -/
theorem body_step {w : ℕ} {x : Data 10} {N LO HI f : ℕ} (hfit : Fits w (f + N)) (y : Data 10)
    (hy : Inv x N LO HI f (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 8 ∧ Inv x N LO HI f (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hi₀] at hy hlt ⊢
  obtain ⟨hn, hlo, hhi, hres, hone, hzero, hfr, hmem, hcells⟩ := hy
  have hf1 : Fits w (f + i₀) := hfit.of_le (by omega)
  have hf2 : Fits w (i₀ + 1) := hfit.of_le (by omega)
  unfold body
  by_cases h₁ : i₀ < LO
  · have hv : ¬(LO ≤ i₀ ∧ i₀ < HI) := fun h => by omega
    wram_exec [hres, hi₀, hlo, h₁, hzero, hone]
    refine ⟨⟨by wram_simp [hn], by wram_simp [hlo], by wram_simp [hhi], by wram_simp [hres],
      by wram_simp [hone], by wram_simp [hzero], by wram_simp [hfr], fun c hc => ?_,
      fun k hk => ?_⟩, by wram_simp⟩
    · have hne : c ≠ f + i₀ := by omega
      wram_simp [hne]
      exact hmem c (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · have hne : f + k ≠ f + i₀ := by omega
        wram_simp [hne]
        exact hcells k hk'
      · wram_simp
        rw [ite_eq_right hv]
  · by_cases h₂ : i₀ < HI
    · have hv : LO ≤ i₀ ∧ i₀ < HI := ⟨by omega, h₂⟩
      wram_exec [hres, hi₀, hlo, h₁, hhi, h₂, hzero, hone]
      refine ⟨⟨by wram_simp [hn], by wram_simp [hlo], by wram_simp [hhi], by wram_simp [hres],
        by wram_simp [hone], by wram_simp [hzero], by wram_simp [hfr], fun c hc => ?_,
        fun k hk => ?_⟩, by wram_simp⟩
      · have hne : c ≠ f + i₀ := by omega
        wram_simp [hne]
        exact hmem c (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
        · have hne : f + k ≠ f + i₀ := by omega
          wram_simp [hne]
          exact hcells k hk'
        · wram_simp
          rw [ite_eq_left hv]
    · have hv : ¬(LO ≤ i₀ ∧ i₀ < HI) := fun h => h₂ h.2
      wram_exec [hres, hi₀, hlo, h₁, hhi, h₂, hzero, hone]
      refine ⟨⟨by wram_simp [hn], by wram_simp [hlo], by wram_simp [hhi], by wram_simp [hres],
        by wram_simp [hone], by wram_simp [hzero], by wram_simp [hfr], fun c hc => ?_,
        fun k hk => ?_⟩, by wram_simp⟩
      · have hne : c ≠ f + i₀ := by omega
        wram_simp [hne]
        exact hmem c (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
        · have hne : f + k ≠ f + i₀ := by omega
          wram_simp [hne]
          exact hcells k hk'
        · wram_simp
          rw [ite_eq_right hv]

/-- **The flags of an interval on the word RAM.** With `N` in `n`, `lo`, `hi`, and
`f + N` fitting a word, the program writes `flagsOf N lo hi` at `f` (`WordsAt`), leaves `f` in
`res` and sets the frontier to `f + N`, within `time N` instructions. Memory below `f` and the
inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 10) {N LO HI f : ℕ} (hn : x.regs n = N)
    (hlo : x.regs lo = LO) (hhi : x.regs hi = HI) (hf : x.regs frontier = f)
    (hfit : Fits w (f + N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧
      WordsAt y.mem f (flagsOf N LO HI) (y.regs frontier) ∧ y.regs frontier = f + N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs n = N ∧ y.regs lo = LO ∧ y.regs hi = HI := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := fits_zero w
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hi₁ : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x N LO HI f (y₁.regs i) y₁ := by
    rw [hi₁]
    subst hy₁
    refine ⟨by wram_simp [hn], by wram_simp [hlo], by wram_simp [hhi], by wram_simp [hf],
      by wram_simp, by wram_simp, by wram_simp, fun c _ => by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, ⟨hn₂, hlo₂, hhi₂, hres₂, -, -, hfr₂, hmem₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body) (Inv x N LO HI f)
      (fun y hy => hy.1) (body_step hfit) (by rw [hi₁]; exact Nat.zero_le _) hI₁
  rw [hi₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ⟨by rw [hfr₂]; simp,
    fun k hk => ?_⟩, hfr₂, fun c hc => hmem₂ c (Or.inl hc), hn₂, hlo₂, hhi₂⟩
  rw [length_flagsOf] at hk
  rw [hcells₂ k hk, getD_flagsOf hk]

/-- **The flags of an interval on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {N LO HI f : ℕ} (hn : x.regs (g n) = N) (hlo : x.regs (g lo) = LO)
    (hhi : x.regs (g hi) = HI) (hf : x.regs (g frontier) = f) (hfit : Fits w (f + N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      WordsAt y.mem f (flagsOf N LO HI) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g n) = N ∧ y.regs (g lo) = LO ∧
      y.regs (g hi) = HI ∧ ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hn hlo hhi hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end FlagsW

/-! ### Level F: the scans of the dichotomy -/

section Scans

/-- **An optional index in two words**: `found = 0` and the default value for `none`, `found = 1`
and the index for `some`. -/
def OptAtD (o : Option ℕ) (found idx dflt : ℕ) : Prop :=
  match o with
  | none => found = 0 ∧ idx = dflt
  | some i => found = 1 ∧ idx = i

/-- The index of an optional index in words. -/
theorem OptAtD.idx_eq {o : Option ℕ} {found idx dflt : ℕ} (h : OptAtD o found idx dflt) :
    idx = o.getD dflt := by
  rcases o with _ | i
  · exact h.2
  · exact h.2

/-- The test of the first scan: an entry above `2d/3`. -/
abbrev pLarge (d : ℕ) : ℕ → Bool := fun x => decide (2 * d < 3 * x)

/-- The test of the second scan: an entry of at least `d/3`. -/
abbrev pThird (d : ℕ) : ℕ → Bool := fun x => decide (d ≤ 3 * x)

/-- The test of the third scan: a prefix of sum at least `d/3`. -/
abbrev qPrefix (d : ℕ) (ds : List ℕ) : ℕ → Bool := fun k => decide (d ≤ 3 * (ds.take k).sum)

/-- `pickF` with a large entry. -/
theorem pickF_of_large {d : ℕ} {ds : List ℕ} {i : ℕ} (h : firstIdx (pLarge d) ds = some i) :
    pickF d ds = .large i := by
  unfold pickF
  rw [h]

/-- `pickF` with an entry of at least a third. -/
theorem pickF_of_third {d : ℕ} {ds : List ℕ} {i : ℕ} (h₁ : firstIdx (pLarge d) ds = none)
    (h₂ : firstIdx (pThird d) ds = some i) : pickF d ds = .balanced [i] := by
  unfold pickF
  rw [h₁]
  simp only
  rw [h₂]

/-- `pickF` with a prefix. -/
theorem pickF_of_prefix {d : ℕ} {ds : List ℕ} (h₁ : firstIdx (pLarge d) ds = none)
    (h₂ : firstIdx (pThird d) ds = none) :
    pickF d ds = .balanced (List.range (prefixLen d ds)) := by
  unfold pickF
  rw [h₁]
  simp only
  rw [h₂]

/-- The step of a scan for the first index of an entry satisfying `p`. -/
theorem optAtD_firstIdx_step {p : ℕ → Bool} {ds : List ℕ} {j found idx dflt : ℕ}
    (hj : j < ds.length) (h : OptAtD (firstIdx p (ds.take j)) found idx dflt) :
    (p ds[j] = false → OptAtD (firstIdx p (ds.take (j + 1))) found idx dflt) ∧
      (p ds[j] = true → found = 1 → OptAtD (firstIdx p (ds.take (j + 1))) found idx dflt) ∧
      (p ds[j] = true → found = 0 → OptAtD (firstIdx p (ds.take (j + 1))) 1 j dflt) := by
  rw [firstIdx_take_succ p hj]
  rcases ho : firstIdx p (ds.take j) with _ | i
  · rw [ho] at h
    obtain ⟨hf, hi⟩ := h
    refine ⟨fun hp => ?_, fun _ h1 => absurd (hf.symm.trans h1) (by omega), fun hp _ => ?_⟩
    · rw [hp]; exact ⟨hf, hi⟩
    · rw [ite_eq_left hp]; exact ⟨rfl, rfl⟩
  · rw [ho] at h
    obtain ⟨hf, hi⟩ := h
    exact ⟨fun _ => ⟨hf, hi⟩, fun _ _ => ⟨hf, hi⟩, fun _ h0 => absurd (hf.symm.trans h0) (by omega)⟩

/-- The step of the prefix scan. -/
theorem optAtD_find?_step {q : ℕ → Bool} {j found idx dflt : ℕ}
    (h : OptAtD ((List.range j).find? q) found idx dflt) :
    (q j = false → OptAtD ((List.range (j + 1)).find? q) found idx dflt) ∧
      (q j = true → found = 1 → OptAtD ((List.range (j + 1)).find? q) found idx dflt) ∧
      (q j = true → found = 0 → OptAtD ((List.range (j + 1)).find? q) 1 j dflt) := by
  rw [find?_range_succ]
  rcases ho : (List.range j).find? q with _ | i
  · rw [ho] at h
    obtain ⟨hf, hi⟩ := h
    refine ⟨fun hp => ?_, fun _ h1 => absurd (hf.symm.trans h1) (by omega), fun hp _ => ?_⟩
    · rw [hp]; exact ⟨hf, hi⟩
    · rw [ite_eq_left hp]; exact ⟨rfl, rfl⟩
  · rw [ho] at h
    obtain ⟨hf, hi⟩ := h
    exact ⟨fun _ => ⟨hf, hi⟩, fun _ _ => ⟨hf, hi⟩, fun _ h0 => absurd (hf.symm.trans h0) (by omega)⟩

/-- The entries of a word array. -/
theorem wordsAt_getElem {m : ℕ → ℕ} {p f : ℕ} {ds : List ℕ} (h : WordsAt m p ds f) {j : ℕ}
    (hj : j < ds.length) : m (p + j) = ds[j] := by
  rw [h.2 j hj, List.getD_eq_getElem _ _ hj]

/-- An entry is at most the sum. -/
theorem le_sum_of_lt {ds : List ℕ} {j : ℕ} (hj : j < ds.length) : ds[j] ≤ ds.sum :=
  List.le_sum_of_mem (List.getElem_mem hj)

/-- A prefix sum is at most the sum. -/
theorem sum_take_le (ds : List ℕ) (j : ℕ) : (ds.take j).sum ≤ ds.sum := by
  have h := List.sum_take_add_sum_drop ds j
  omega

end Scans

/-! ### `PickW`: the dichotomy on the word RAM -/

namespace PickW

/-- Input: the address of the dimensions (`WordsAt`; preserved). -/
abbrev pd : Fin 16 := 0
/-- Input: the number of dimensions (preserved). -/
abbrev n : Fin 16 := 1
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 16 := 2
/-- Output: `0` for a large summand, `1` for a balanced selection. -/
abbrev kind : Fin 16 := 3
/-- Output: the large summand, or the start of the selection. -/
abbrev lo : Fin 16 := 4
/-- Output: the end of the selection (`lo + 1` for a single index). -/
abbrev hi : Fin 16 := 5
/-- Loop index. -/
abbrev j : Fin 16 := 6
/-- Whether an index was found. -/
abbrev found : Fin 16 := 7
/-- The entry read. -/
abbrev xv : Fin 16 := 8
/-- Address scratch. -/
abbrev a : Fin 16 := 9
/-- Scratch: three times the entry or the prefix sum. -/
abbrev t : Fin 16 := 10
/-- `2 d`. -/
abbrev c : Fin 16 := 11
/-- Constant one. -/
abbrev one : Fin 16 := 12
/-- Constant zero. -/
abbrev zero : Fin 16 := 13
/-- The prefix sum. -/
abbrev s : Fin 16 := 14

/-- First scan, one entry: the first entry above `2d/3`. -/
def body1 : Code .standard 16 := ram[
  a ← pd + j; xv ← *a; t ← xv + xv; t ← t + xv;
  if c < t then [ if found = zero then [ found ← one; lo ← j ] else [ found ← found ] ]
    else [ found ← found ];
  j ← j + one ]

/-- Second scan, one entry: the first entry of at least `d/3`. -/
def body2 : Code .standard 16 := ram[
  a ← pd + j; xv ← *a; t ← xv + xv; t ← t + xv;
  if t < dd then [ found ← found ]
    else [ if found = zero then [ found ← one; lo ← j ] else [ found ← found ] ];
  j ← j + one ]

/-- Third scan, one candidate: the shortest prefix of sum at least `d/3`. -/
def body3 : Code .standard 16 := ram[
  t ← s + s; t ← t + s;
  if t < dd then [ found ← found ]
    else [ if found = zero then [ found ← one; hi ← j ] else [ found ← found ] ];
  a ← pd + j; xv ← *a; s ← s + xv; j ← j + one ]

/-- The first scan. -/
def scan1 : Code .standard 16 := ram[
  c ← dd + dd; found ← #0; lo ← #0; j ← #0; while j < n do [ ⟪body1⟫ ] ]

/-- The second scan. -/
def scan2 : Code .standard 16 := ram[ found ← #0; j ← #0; while j < n do [ ⟪body2⟫ ] ]

/-- The third scan. -/
def scan3 : Code .standard 16 := ram[
  found ← #0; s ← #0; j ← #0; hi ← n; while j < n do [ ⟪body3⟫ ] ]

/-- **The dichotomy of Lemma 14** (`pickF`) on the word array of the dimensions. -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; ⟪scan1⟫;
  if found = one then [ kind ← #0; hi ← lo + one ]
  else [ ⟪scan2⟫;
    if found = one then [ kind ← #1; hi ← lo + one ]
    else [ ⟪scan3⟫; kind ← #1; lo ← #0 ] ] ]

/-- The instruction bound for `n` dimensions. -/
def time (n : ℕ) : ℕ := 3 * (16 * n + 2) + 40

/-- The registers written by a scan. -/
def scanRegs : List (Fin 16) := [c, found, lo, hi, j, a, xv, t, s]

/-- The invariant of the first scan after `j₀` entries. -/
def Inv1 (x : Data 16) {d : ℕ} (ds : List ℕ) (j₀ : ℕ) (y : Data 16) : Prop :=
  y.mem = x.mem ∧ y.regs c = d + d ∧
    (∀ r : Fin 16, r ∉ scanRegs → y.regs r = x.regs r) ∧
    OptAtD (firstIdx (pLarge d) (ds.take j₀)) (y.regs found) (y.regs lo) 0

set_option maxHeartbeats 4000000 in
/-- **First scan, one entry.** -/
theorem body1_step {w : ℕ} {x : Data 16} {d f : ℕ} {ds : List ℕ}
    (hpd : WordsAt x.mem (x.regs pd) ds f) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hfit : Fits w (f + 3 * (ds.sum + d))) (y : Data 16)
    (hy : Inv1 x (d := d) ds (y.regs j) y) (hlt : y.regs j < ds.length) :
    ∃ z, ExecWithin w body1 y z 12 ∧ Inv1 x (d := d) ds (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hj₀] at hy hlt ⊢
  obtain ⟨hm, hc, hk, hopt⟩ := hy
  have ypd : y.regs pd = x.regs pd := hk pd (by decide)
  have yone : y.regs one = 1 := by rw [hk one (by decide), hone]
  have yzero : y.regs zero = 0 := by rw [hk zero (by decide), hzero]
  have hX : y.mem (x.regs pd + j₀) = ds[j₀] := by rw [hm]; exact wordsAt_getElem hpd hlt
  have hXs := le_sum_of_lt hlt
  have hpf := hpd.1
  have f₁ : Fits w (x.regs pd + j₀) := hfit.of_le (by omega)
  have f₂ : Fits w (ds[j₀] + ds[j₀]) := hfit.of_le (by omega)
  have f₃ : Fits w (ds[j₀] + ds[j₀] + ds[j₀]) := hfit.of_le (by omega)
  have f₄ : Fits w (j₀ + 1) := hfit.of_le (by omega)
  obtain ⟨hnot, hyes1, hyes0⟩ := optAtD_firstIdx_step hlt hopt
  have hkeep : ∀ (z : Data 16), (∀ r : Fin 16, r ∉ scanRegs → z.regs r = y.regs r) →
      ∀ r : Fin 16, r ∉ scanRegs → z.regs r = x.regs r := fun z hz r hr => by
    rw [hz r hr, hk r hr]
  unfold body1
  by_cases hcmp : d + d < ds[j₀] + ds[j₀] + ds[j₀]
  · have hp : pLarge d ds[j₀] = true := by simp only [pLarge, decide_eq_true_eq]; omega
    rcases hopt' : firstIdx (pLarge d) (ds.take j₀) with _ | i
    · rw [hopt'] at hopt
      have hf0 : y.regs found = 0 := hopt.1
      have h0 := hyes0 hp (by rw [hf0])
      wram_exec [ypd, hj₀, hX, hc, hcmp, hf0, yzero, yone]
      refine ⟨⟨by wram_simp [hm], by wram_simp [hc], ?_, by wram_simp; exact h0⟩, by wram_simp⟩
      refine hkeep _ fun r hr => ?_
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      wram_simp
    · rw [hopt'] at hopt
      have hf1 : y.regs found = 1 := hopt.1
      have h1 := hyes1 hp hf1
      obtain ⟨L₀, hL₀⟩ : ∃ v, y.regs lo = v := ⟨_, rfl⟩
      rw [hf1, hL₀] at h1
      wram_exec [ypd, hj₀, hX, hc, hcmp, hf1, yzero, yone, hL₀]
      refine ⟨⟨by wram_simp [hm], by wram_simp [hc], ?_, by wram_simp [hL₀]; exact h1⟩,
        by wram_simp⟩
      refine hkeep _ fun r hr => ?_
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      wram_simp
  · have hp : pLarge d ds[j₀] = false := by simp only [pLarge, decide_eq_false_iff_not]; omega
    have h₀ := hnot hp
    obtain ⟨F₀, hF₀⟩ : ∃ v, y.regs found = v := ⟨_, rfl⟩
    obtain ⟨L₀, hL₀⟩ : ∃ v, y.regs lo = v := ⟨_, rfl⟩
    rw [hF₀, hL₀] at h₀
    wram_exec [ypd, hj₀, hX, hc, hcmp, yone, hF₀, hL₀]
    refine ⟨⟨by wram_simp [hm], by wram_simp [hc], ?_, by wram_simp [hF₀, hL₀]; exact h₀⟩,
      by wram_simp⟩
    refine hkeep _ fun r hr => ?_
    simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    wram_simp

/-- The invariant of the second scan after `j₀` entries. -/
def Inv2 (x : Data 16) {d : ℕ} (ds : List ℕ) (j₀ : ℕ) (y : Data 16) : Prop :=
  y.mem = x.mem ∧ (∀ r : Fin 16, r ∉ scanRegs → y.regs r = x.regs r) ∧
    OptAtD (firstIdx (pThird d) (ds.take j₀)) (y.regs found) (y.regs lo) 0

set_option maxHeartbeats 4000000 in
/-- **Second scan, one entry.** -/
theorem body2_step {w : ℕ} {x : Data 16} {d f : ℕ} {ds : List ℕ}
    (hpd : WordsAt x.mem (x.regs pd) ds f) (hdd : x.regs dd = d) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hfit : Fits w (f + 3 * (ds.sum + d))) (y : Data 16)
    (hy : Inv2 x (d := d) ds (y.regs j) y) (hlt : y.regs j < ds.length) :
    ∃ z, ExecWithin w body2 y z 12 ∧ Inv2 x (d := d) ds (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hj₀] at hy hlt ⊢
  obtain ⟨hm, hk, hopt⟩ := hy
  have ypd : y.regs pd = x.regs pd := hk pd (by decide)
  have ydd : y.regs dd = d := by rw [hk dd (by decide), hdd]
  have yone : y.regs one = 1 := by rw [hk one (by decide), hone]
  have yzero : y.regs zero = 0 := by rw [hk zero (by decide), hzero]
  have hX : y.mem (x.regs pd + j₀) = ds[j₀] := by rw [hm]; exact wordsAt_getElem hpd hlt
  have hXs := le_sum_of_lt hlt
  have hpf := hpd.1
  have f₁ : Fits w (x.regs pd + j₀) := hfit.of_le (by omega)
  have f₂ : Fits w (ds[j₀] + ds[j₀]) := hfit.of_le (by omega)
  have f₃ : Fits w (ds[j₀] + ds[j₀] + ds[j₀]) := hfit.of_le (by omega)
  have f₄ : Fits w (j₀ + 1) := hfit.of_le (by omega)
  obtain ⟨hnot, hyes1, hyes0⟩ := optAtD_firstIdx_step hlt hopt
  have hkeep : ∀ (z : Data 16), (∀ r : Fin 16, r ∉ scanRegs → z.regs r = y.regs r) →
      ∀ r : Fin 16, r ∉ scanRegs → z.regs r = x.regs r := fun z hz r hr => by
    rw [hz r hr, hk r hr]
  unfold body2
  by_cases hcmp : ds[j₀] + ds[j₀] + ds[j₀] < d
  · have hp : pThird d ds[j₀] = false := by simp only [pThird, decide_eq_false_iff_not]; omega
    have h₀ := hnot hp
    obtain ⟨F₀, hF₀⟩ : ∃ v, y.regs found = v := ⟨_, rfl⟩
    obtain ⟨L₀, hL₀⟩ : ∃ v, y.regs lo = v := ⟨_, rfl⟩
    rw [hF₀, hL₀] at h₀
    wram_exec [ypd, hj₀, hX, ydd, hcmp, yone, hF₀, hL₀]
    refine ⟨⟨by wram_simp [hm], ?_, by wram_simp [hF₀, hL₀]; exact h₀⟩, by wram_simp⟩
    refine hkeep _ fun r hr => ?_
    simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    wram_simp
  · have hp : pThird d ds[j₀] = true := by simp only [pThird, decide_eq_true_eq]; omega
    rcases hopt' : firstIdx (pThird d) (ds.take j₀) with _ | i
    · rw [hopt'] at hopt
      have hf0 : y.regs found = 0 := hopt.1
      have h0 := hyes0 hp (by rw [hf0])
      wram_exec [ypd, hj₀, hX, ydd, hcmp, hf0, yzero, yone]
      refine ⟨⟨by wram_simp [hm], ?_, by wram_simp; exact h0⟩, by wram_simp⟩
      refine hkeep _ fun r hr => ?_
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      wram_simp
    · rw [hopt'] at hopt
      have hf1 : y.regs found = 1 := hopt.1
      have h1 := hyes1 hp hf1
      obtain ⟨L₀, hL₀⟩ : ∃ v, y.regs lo = v := ⟨_, rfl⟩
      rw [hf1, hL₀] at h1
      wram_exec [ypd, hj₀, hX, ydd, hcmp, hf1, yzero, yone, hL₀]
      refine ⟨⟨by wram_simp [hm], ?_, by wram_simp [hL₀]; exact h1⟩, by wram_simp⟩
      refine hkeep _ fun r hr => ?_
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      wram_simp

/-- The invariant of the third scan after `j₀` candidates. -/
def Inv3 (x : Data 16) {d : ℕ} (ds : List ℕ) (j₀ : ℕ) (y : Data 16) : Prop :=
  y.mem = x.mem ∧ (∀ r : Fin 16, r ∉ scanRegs → y.regs r = x.regs r) ∧
    y.regs s = (ds.take j₀).sum ∧
    OptAtD ((List.range j₀).find? (qPrefix d ds)) (y.regs found) (y.regs hi) ds.length

set_option maxHeartbeats 4000000 in
/-- **Third scan, one candidate.** -/
theorem body3_step {w : ℕ} {x : Data 16} {d f : ℕ} {ds : List ℕ}
    (hpd : WordsAt x.mem (x.regs pd) ds f) (hdd : x.regs dd = d) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hfit : Fits w (f + 3 * (ds.sum + d))) (y : Data 16)
    (hy : Inv3 x (d := d) ds (y.regs j) y) (hlt : y.regs j < ds.length) :
    ∃ z, ExecWithin w body3 y z 14 ∧ Inv3 x (d := d) ds (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hj₀] at hy hlt ⊢
  obtain ⟨hm, hk, hs, hopt⟩ := hy
  have ypd : y.regs pd = x.regs pd := hk pd (by decide)
  have ydd : y.regs dd = d := by rw [hk dd (by decide), hdd]
  have yone : y.regs one = 1 := by rw [hk one (by decide), hone]
  have yzero : y.regs zero = 0 := by rw [hk zero (by decide), hzero]
  have hX : y.mem (x.regs pd + j₀) = ds[j₀] := by rw [hm]; exact wordsAt_getElem hpd hlt
  have hpf := hpd.1
  have hS₁ : (ds.take (j₀ + 1)).sum = (ds.take j₀).sum + ds[j₀] := List.sum_take_succ ds j₀ hlt
  have hS₂ := sum_take_le ds (j₀ + 1)
  have hS₃ := sum_take_le ds j₀
  have f₁ : Fits w (x.regs pd + j₀) := hfit.of_le (by omega)
  have f₂ : Fits w ((ds.take j₀).sum + (ds.take j₀).sum) := hfit.of_le (by omega)
  have f₃ : Fits w ((ds.take j₀).sum + (ds.take j₀).sum + (ds.take j₀).sum) :=
    hfit.of_le (by omega)
  have f₄ : Fits w (j₀ + 1) := hfit.of_le (by omega)
  have f₅ : Fits w ((ds.take j₀).sum + ds[j₀]) := hfit.of_le (by omega)
  obtain ⟨hnot, hyes1, hyes0⟩ := optAtD_find?_step (q := qPrefix d ds) (j := j₀) hopt
  have hkeep : ∀ (z : Data 16), (∀ r : Fin 16, r ∉ scanRegs → z.regs r = y.regs r) →
      ∀ r : Fin 16, r ∉ scanRegs → z.regs r = x.regs r := fun z hz r hr => by
    rw [hz r hr, hk r hr]
  unfold body3
  by_cases hcmp : (ds.take j₀).sum + (ds.take j₀).sum + (ds.take j₀).sum < d
  · have hp : qPrefix d ds j₀ = false := by
      simp only [qPrefix, decide_eq_false_iff_not]; omega
    have h₀ := hnot hp
    obtain ⟨F₀, hF₀⟩ : ∃ v, y.regs found = v := ⟨_, rfl⟩
    obtain ⟨H₀, hH₀⟩ : ∃ v, y.regs hi = v := ⟨_, rfl⟩
    rw [hF₀, hH₀] at h₀
    wram_exec [hs, ydd, hcmp, ypd, hj₀, hX, yone, hF₀, hH₀]
    refine ⟨⟨by wram_simp [hm], ?_, by wram_simp [hS₁], by wram_simp [hF₀, hH₀]; exact h₀⟩,
      by wram_simp⟩
    refine hkeep _ fun r hr => ?_
    simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    wram_simp
  · have hp : qPrefix d ds j₀ = true := by simp only [qPrefix, decide_eq_true_eq]; omega
    rcases hopt' : (List.range j₀).find? (qPrefix d ds) with _ | i
    · rw [hopt'] at hopt
      have hf0 : y.regs found = 0 := hopt.1
      have h0 := hyes0 hp (by rw [hf0])
      wram_exec [hs, ydd, hcmp, hf0, yzero, yone, ypd, hj₀, hX]
      refine ⟨⟨by wram_simp [hm], ?_, by wram_simp [hS₁], by wram_simp; exact h0⟩, by wram_simp⟩
      refine hkeep _ fun r hr => ?_
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      wram_simp
    · rw [hopt'] at hopt
      have hf1 : y.regs found = 1 := hopt.1
      have h1 := hyes1 hp hf1
      obtain ⟨H₀, hH₀⟩ : ∃ v, y.regs hi = v := ⟨_, rfl⟩
      rw [hf1, hH₀] at h1
      wram_exec [hs, ydd, hcmp, hf1, yzero, yone, ypd, hj₀, hX, hH₀]
      refine ⟨⟨by wram_simp [hm], ?_, by wram_simp [hS₁], by wram_simp [hH₀]; exact h1⟩,
        by wram_simp⟩
      refine hkeep _ fun r hr => ?_
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      wram_simp

/-- `scanRegs` membership, decided. -/
theorem not_mem_scanRegs {r : Fin 16} (h : r ∉ scanRegs) :
    r ≠ c ∧ r ≠ found ∧ r ≠ lo ∧ r ≠ hi ∧ r ≠ j ∧ r ≠ a ∧ r ≠ xv ∧ r ≠ t ∧ r ≠ s := by
  simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **The first scan.** -/
theorem scan1_exec {w : ℕ} {x : Data 16} {d f : ℕ} {ds : List ℕ}
    (hpd : WordsAt x.mem (x.regs pd) ds f) (hn : x.regs n = ds.length) (hdd : x.regs dd = d)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hfit : Fits w (f + 3 * (ds.sum + d))) :
    ∃ y, ExecWithin w scan1 x y (ds.length * 14 + 6) ∧ Inv1 x (d := d) ds ds.length y := by
  have f₀ : Fits w 0 := fits_zero w
  have f₁ : Fits w (d + d) := hfit.of_le (by omega)
  unfold scan1
  wram_exec [hdd]
  refine WP.name fun y₁ hy₁ => ?_
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv1 x (d := d) ds (y₁.regs j) y₁ := by
    rw [hj₁]
    refine ⟨by subst hy₁; rfl, by subst hy₁; wram_simp, fun r hr => ?_, ?_⟩
    · obtain ⟨n₁, n₂, n₃, -, n₅, -⟩ := not_mem_scanRegs hr
      subst hy₁
      wram_simp
    · show y₁.regs found = 0 ∧ y₁.regs lo = 0
      subst hy₁
      exact ⟨by wram_simp, by wram_simp⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := n) (body := body1) (N := ds.length) (T := 12)
      (Inv1 x (d := d) ds)
      (fun y hy => by rw [hy.2.2.1 n (by decide), hn])
      (body1_step hpd hone hzero hfit) (by rw [hj₁]; exact Nat.zero_le _) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  exact WP.of_execWithin hy₂ ⟨by omega, hI₂⟩

set_option maxHeartbeats 4000000 in
/-- **The second scan.** -/
theorem scan2_exec {w : ℕ} {x : Data 16} {d f : ℕ} {ds : List ℕ}
    (hpd : WordsAt x.mem (x.regs pd) ds f) (hn : x.regs n = ds.length) (hdd : x.regs dd = d)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hlo : x.regs lo = 0)
    (hfit : Fits w (f + 3 * (ds.sum + d))) :
    ∃ y, ExecWithin w scan2 x y (ds.length * 14 + 4) ∧ Inv2 x (d := d) ds ds.length y := by
  have f₀ : Fits w 0 := fits_zero w
  unfold scan2
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv2 x (d := d) ds (y₁.regs j) y₁ := by
    rw [hj₁]
    refine ⟨by subst hy₁; rfl, fun r hr => ?_, ?_⟩
    · obtain ⟨-, n₂, -, -, n₅, -⟩ := not_mem_scanRegs hr
      subst hy₁
      wram_simp
    · show y₁.regs found = 0 ∧ y₁.regs lo = 0
      subst hy₁
      exact ⟨by wram_simp, by wram_simp [hlo]⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := n) (body := body2) (N := ds.length) (T := 12)
      (Inv2 x (d := d) ds)
      (fun y hy => by rw [hy.2.1 n (by decide), hn])
      (body2_step hpd hdd hone hzero hfit) (by rw [hj₁]; exact Nat.zero_le _) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  exact WP.of_execWithin hy₂ ⟨by omega, hI₂⟩

set_option maxHeartbeats 4000000 in
/-- **The third scan.** -/
theorem scan3_exec {w : ℕ} {x : Data 16} {d f : ℕ} {ds : List ℕ}
    (hpd : WordsAt x.mem (x.regs pd) ds f) (hn : x.regs n = ds.length) (hdd : x.regs dd = d)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hfit : Fits w (f + 3 * (ds.sum + d))) :
    ∃ y, ExecWithin w scan3 x y (ds.length * 16 + 6) ∧ Inv3 x (d := d) ds ds.length y := by
  have f₀ : Fits w 0 := fits_zero w
  unfold scan3
  wram_exec [hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv3 x (d := d) ds (y₁.regs j) y₁ := by
    rw [hj₁]
    refine ⟨by subst hy₁; rfl, fun r hr => ?_, by subst hy₁; wram_simp; simp, ?_⟩
    · obtain ⟨-, n₂, -, n₄, n₅, -, -, -, n₉⟩ := not_mem_scanRegs hr
      subst hy₁
      wram_simp
    · show y₁.regs found = 0 ∧ y₁.regs hi = ds.length
      subst hy₁
      exact ⟨by wram_simp, by wram_simp⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := n) (body := body3) (N := ds.length) (T := 14)
      (Inv3 x (d := d) ds)
      (fun y hy => by rw [hy.2.1 n (by decide), hn])
      (body3_step hpd hdd hone hzero hfit) (by rw [hj₁]; exact Nat.zero_le _) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  exact WP.of_execWithin hy₂ ⟨by omega, hI₂⟩

set_option maxHeartbeats 8000000 in
/-- **The dichotomy of Lemma 14 on the word RAM** (refines `pickF d ds`). For the dimensions `ds`
at `pd` (`WordsAt`, below `f`), their number in `n`, `d` in `dd`, and `f + 3 (Σ ds + d)` fitting a
word, the program leaves the outcome `PickAt (pickF d ds)` in `kind`, `lo`, `hi` (with
`hi ≤ |ds|`), within `time |ds|` instructions, writing no memory; `pd`, `n`, `dd` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {d f : ℕ} {ds : List ℕ}
    (hpd : WordsAt x.mem (x.regs pd) ds f) (hn : x.regs n = ds.length) (hdd : x.regs dd = d)
    (hfit : Fits w (f + 3 * (ds.sum + d))) :
    ∃ y, ExecWithin w program x y (time ds.length) ∧
      PickAt (pickF d ds) (y.regs kind) (y.regs lo) (y.regs hi) ∧ y.regs hi ≤ ds.length ∧
      y.mem = x.mem ∧ y.regs pd = x.regs pd ∧ y.regs n = x.regs n ∧ y.regs dd = x.regs dd := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := fits_zero w
  have hpf := hpd.1
  unfold program
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.const h1 ?_)
  refine WP.seq (WP.const h0 ?_)
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁pd : x₁.regs pd = x.regs pd := by subst hx₁; wram_simp
  have x₁n : x₁.regs n = ds.length := by subst hx₁; wram_simp [hn]
  have x₁dd : x₁.regs dd = d := by subst hx₁; wram_simp [hdd]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have hpd₁ : WordsAt x₁.mem (x₁.regs pd) ds f := by rw [em₁, x₁pd]; exact hpd
  obtain ⟨y₁, hy₁, ⟨hm₁, -, hk₁, hopt₁⟩⟩ := scan1_exec hpd₁ x₁n x₁dd x₁one x₁zero hfit
  rw [List.take_length] at hopt₁
  have y₁one : y₁.regs one = 1 := by rw [hk₁ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [hk₁ zero (by decide), x₁zero]
  have y₁pd : y₁.regs pd = x.regs pd := by rw [hk₁ pd (by decide), x₁pd]
  have y₁n : y₁.regs n = ds.length := by rw [hk₁ n (by decide), x₁n]
  have y₁dd : y₁.regs dd = d := by rw [hk₁ dd (by decide), x₁dd]
  refine WP.seq ?_
  refine WP.of_execWithin hy₁ ?_
  rcases ho₁ : firstIdx (pLarge d) ds with _ | i
  · rw [ho₁] at hopt₁
    obtain ⟨hf₁, hl₁⟩ := hopt₁
    refine WP.branch_eq (a := 0) (b := 1) hf₁ y₁one (fun h => absurd h (by omega)) (fun _ => ?_)
    refine WP.seq ?_
    have hpd₂ : WordsAt y₁.mem (y₁.regs pd) ds f := by rw [hm₁, y₁pd, em₁]; exact hpd
    obtain ⟨y₂, hy₂, ⟨hm₂, hk₂, hopt₂⟩⟩ := scan2_exec hpd₂ y₁n y₁dd y₁one y₁zero hl₁ hfit
    rw [List.take_length] at hopt₂
    have y₂one : y₂.regs one = 1 := by rw [hk₂ one (by decide), y₁one]
    have y₂zero : y₂.regs zero = 0 := by rw [hk₂ zero (by decide), y₁zero]
    have y₂pd : y₂.regs pd = x.regs pd := by rw [hk₂ pd (by decide), y₁pd]
    have y₂n : y₂.regs n = ds.length := by rw [hk₂ n (by decide), y₁n]
    have y₂dd : y₂.regs dd = d := by rw [hk₂ dd (by decide), y₁dd]
    refine WP.of_execWithin hy₂ ?_
    rcases ho₂ : firstIdx (pThird d) ds with _ | i
    · rw [ho₂] at hopt₂
      obtain ⟨hf₂, -⟩ := hopt₂
      refine WP.branch_eq (a := 0) (b := 1) hf₂ y₂one (fun h => absurd h (by omega))
        (fun _ => ?_)
      refine WP.seq ?_
      have hpd₃ : WordsAt y₂.mem (y₂.regs pd) ds f := by rw [hm₂, y₂pd, ← y₁pd]; exact hpd₂
      obtain ⟨y₃, hy₃, ⟨hm₃, hk₃, -, hopt₃⟩⟩ := scan3_exec hpd₃ y₂n y₂dd y₂one y₂zero hfit
      have hhi₃ : y₃.regs hi = prefixLen d ds := by rw [hopt₃.idx_eq, prefixLen_eq]
      refine WP.of_execWithin hy₃ ?_
      wram_exec
      refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pickF_of_prefix ho₁ ho₂]
        refine ⟨by wram_simp, by wram_simp; omega, ?_⟩
        wram_simp
        simp [hhi₃, List.range_eq_range']
      · wram_simp
        rw [hhi₃]
        exact prefixLen_le d ds
      · wram_simp
        rw [hm₃, hm₂, hm₁, em₁]
      · wram_simp
        rw [hk₃ pd (by decide), y₂pd]
      · wram_simp
        rw [hk₃ n (by decide), y₂n, hn]
      · wram_simp
        rw [hk₃ dd (by decide), y₂dd, hdd]
    · rw [ho₂] at hopt₂
      obtain ⟨hf₂, hl₂⟩ := hopt₂
      have hil := firstIdx_lt ho₂
      have fi : Fits w (i + 1) := hfit.of_le (by omega)
      refine WP.branch_eq (a := 1) (b := 1) hf₂ y₂one (fun _ => ?_) (fun h => absurd rfl h)
      wram_exec [hl₂, y₂one]
      refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pickF_of_third ho₁ ho₂]
        refine ⟨by wram_simp, by wram_simp; omega, ?_⟩
        wram_simp
        rw [hl₂, range'_singleton]
      · wram_simp
        omega
      · wram_simp
        rw [hm₂, hm₁, em₁]
      · wram_simp
        exact y₂pd
      · wram_simp
        rw [y₂n, hn]
      · wram_simp
        rw [y₂dd, hdd]
  · rw [ho₁] at hopt₁
    obtain ⟨hf₁, hl₁⟩ := hopt₁
    have hil := firstIdx_lt ho₁
    have fi : Fits w (i + 1) := hfit.of_le (by omega)
    refine WP.branch_eq (a := 1) (b := 1) hf₁ y₁one (fun _ => ?_) (fun h => absurd rfl h)
    wram_exec [hl₁, y₁one]
    refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pickF_of_large ho₁]
      exact ⟨by wram_simp, by wram_simp [hl₁], by wram_simp [hl₁]⟩
    · wram_simp
      omega
    · wram_simp
      rw [hm₁, em₁]
    · wram_simp
      exact y₁pd
    · wram_simp
      rw [y₁n, hn]
    · wram_simp
      rw [y₁dd, hdd]

/-- **The dichotomy on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {d f : ℕ} {ds : List ℕ} (hpd : WordsAt x.mem (x.regs (g pd)) ds f)
    (hn : x.regs (g n) = ds.length) (hdd : x.regs (g dd) = d)
    (hfit : Fits w (f + 3 * (ds.sum + d))) :
    ∃ y, ExecWithin w (program.rename g) x y (time ds.length) ∧
      PickAt (pickF d ds) (y.regs (g kind)) (y.regs (g lo)) (y.regs (g hi)) ∧
      y.regs (g hi) ≤ ds.length ∧ y.mem = x.mem ∧ y.regs (g pd) = x.regs (g pd) ∧
      y.regs (g n) = x.regs (g n) ∧ y.regs (g dd) = x.regs (g dd) ∧
      ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hpd hn hdd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end PickW

end SingleExponentialLIP.WordRAM.Lemma16W
