import SingleExponentialLIP.Algorithm.Isotypic
import SingleExponentialLIP.WordRAM.LinAlg.RatSolve
import SingleExponentialLIP.WordRAM.LinAlg.GramRealize

/-!
# Kernel bases and ranks on the word RAM (for Lemma 15)

The Level-F computation of Lemma 15 (*isotypic summands*; `Algorithm/Isotypic.lean`) does all its
exact linear algebra with cslib-frontier's Bareiss–Jordan elimination: kernels by `kerOfFn`
(`ratKernelBasis`, the kernel basis of `rationalElim`, one vector per non-pivot column) and the
independence tests of `notInSpan` by `ratRank`. This file implements both on the word RAM, refining
them exactly (same vectors, same order), on top of `ClearDenomsW` and `BareissElimColsW`
(`LinAlg/RatSolve.lean`, `LinAlg/Bareiss.lean`). No numbered statement of the paper is proved here.

## Level F

* `IsoKer.entry st j c`: the entry `c` of the kernel vector of the column `j` built by cslib's
  `buildKernelVec` from the final state `st` of the elimination: `Rat.divInt (-e_pj) Δ` for the
  pivot pair `(p, c)`, `1` for `c = j` and `0` otherwise (`buildKernelVec_getD`).
* `IsoKer.vecs M`: the kernel vectors of `rationalElim M` as functions; `kerOfFn r c f` is
  `IsoKer.vecs` of the table of `f` (`kerOfFn_eq`, by definition), and
  `vecs_eq_tailVecs` writes it through the state `bareissElimCols (clearDenoms M) M.numCols`.

## Programs

* `IsoPivSearchW` (8 registers): the first index `a < k` of the pivot columns with `cols a = c`,
  or `k` (`7 k + 5` instructions, no memory written).
* `IsoKerVecW` (81 registers; `IntNeg`, `RatMake` and `IsoPivSearchW` in the bank): the kernel
  vector of a column `j` as a vector at the frontier, entry `c` by a pivot search:
  `Rat.divInt (-e_pj) Δ` by `RatMake` after moving the sign of `Δ` to the numerator (`IntNeg` if
  `Δ > 0`), or a fresh rational `1` (five cells) or `0` (six cells). Every entry lies above the
  vector with its two pointers above it (`VecAbove`), so the vector survives writes below it.
* `IsoKerTailW` (98 registers): the list of the kernel vectors of the non-pivot columns, in
  increasing order (`IsoKerVecW` per column), from the final elimination state.
* `IsoElimW` (120 registers): `ClearDenomsW` and `BareissElimColsW` over all columns, the state
  behind `rationalElim M` (`IsoKer.elimState`).
* `IsoKerW` (126 registers): `IsoElimW` then `IsoKerTailW`; `IsoKerW.exec` leaves the list
  `IsoKer.vecs M` (the vectors of `ratKernelBasis M`, `kerOfFn`) in `res`.
* `IsoRankW` (128 registers): `IsoElimW`, then `ratRank M` (the number of pivots) in `rk`.

## Costs

With `K = log₂ S + 1` for a bound `S` on the pivot determinant and the entries:
`IsoKerVecW.pivotTime K = IntNeg.time K + RatMake.time (2 K) (2 K) + 20`,
`colTime k K = 7 k + pivotTime K + 16`, `IsoKerVecW.time n k K = n (colTime k K + 2) + 24`,
`IsoKerVecW.alloc n K = n + 1 + n colAlloc K` with `colAlloc K = IntNeg.alloc K +
RatMake.alloc (2 K) (2 K) + 6`; `IsoKerTailW.time n K = n (7 n + IsoKerVecW.time n n K + 26) + 20`
and `IsoKerTailW.alloc n K = 2 + n + n IsoKerVecW.alloc n K`. For an `m × n` table with numerators
and denominators at most `2 ^ b`, `IsoKer.elimK m n b = log₂ (stageEntryBound m n (2 ^ ((n + 1)
b))) + 1`, `IsoElimW.time m n b = ClearDenomsW.time m n b + BareissElimColsW.time m n n (elimK m n
b) + 20` (`alloc` the sum of the two allocations), `IsoKerW.time m n b = IsoElimW.time m n b +
IsoKerTailW.time n (elimK m n b) + 20`, `IsoKerW.alloc m n b = IsoElimW.alloc m n b +
IsoKerTailW.alloc n (elimK m n b)`, `IsoRankW.time m n b = IsoElimW.time m n b + 10` and
`IsoRankW.alloc = IsoElimW.alloc`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-- `wram_simp`, then `omega` on what is left (for the closing goals of straight-line code). -/
macro "iso_simp_omega" : tactic =>
  `(tactic| first | (wram_simp; done) | (wram_simp; omega) | omega)

/-! ### Level F: the kernel basis of `rationalElim` -/

namespace IsoKer

/-- The entry `c` of the kernel vector of the column `j` (cslib's `buildKernelVec`):
`Rat.divInt (-e_pj) Δ` for the pivot pair `(p, c)`, `1` for `c = j`, and `0` otherwise. -/
def entry (st : BareissState) (j c : ℕ) : ℚ :=
  match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c) with
  | some (p, _) => Rat.divInt (-st.table.entry p j) st.pivotDet
  | none => if c = j then 1 else 0

/-- The entries of `buildKernelVec`. -/
theorem buildKernelVec_getD (st : BareissState) (j : ℕ) {c : ℕ} (hc : c < st.table.numCols) :
    (buildKernelVec st j).getD c 0 = entry st j c := by
  unfold buildKernelVec
  rw [List.getD_map_range _ _ hc]
  rfl

/-- The kernel vectors of `rationalElim M`, as functions on the columns. -/
def vecs (M : RatTable) : List (Fin M.numCols → ℚ) :=
  (ratKernelBasis M).map fun l j => l.getD j.val 0

/-- **`kerOfFn` is `IsoKer.vecs`** of the table of `f` (by definition). -/
theorem kerOfFn_eq (r c : ℕ) (f : Fin r → Fin c → ℚ) :
    Algorithm.Isotypic.kerOfFn r c f = vecs ⟨r, c, List.ofFn fun i => List.ofFn (f i)⟩ := rfl

/-- The kernel vectors read off a final state `st` with `n` columns: one per non-pivot column. -/
def tailVecs (st : BareissState) (n : ℕ) : List (Fin n → ℚ) :=
  (computeNonPivotCols n st.pivotCols).map fun j c => (buildKernelVec st j).getD c.val 0

/-- **The kernel vectors through the state of the elimination.** -/
theorem vecs_eq_tailVecs (M : RatTable) :
    vecs M = tailVecs (bareissElimCols (clearDenoms M) M.numCols) M.numCols := by
  unfold vecs tailVecs ratKernelBasis rationalElim
  rw [List.map_map]
  rfl

/-- The non-pivot columns below `j + 1`. -/
theorem computeNonPivotCols_succ (cols : List ℕ) (j : ℕ) :
    computeNonPivotCols (j + 1) cols =
      computeNonPivotCols j cols ++ (if cols.contains j then [] else [j]) := by
  unfold computeNonPivotCols
  rw [List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  cases cols.contains j <;> simp

/-- No index of `cols` holds `c` exactly when `c ∉ cols`. -/
theorem contains_eq_false_of_forall {cols : List ℕ} {c : ℕ}
    (h : ∀ a < cols.length, cols.getD a 0 ≠ c) : cols.contains c = false := by
  rw [Bool.eq_false_iff]
  intro hc
  rw [List.contains_iff_mem] at hc
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hc
  exact h a ha (by rw [List.getD_eq_getElem _ _ ha])

/-- An index of `cols` holding `c` makes `c ∈ cols`. -/
theorem contains_eq_true_of_getD {cols : List ℕ} {c a : ℕ} (ha : a < cols.length)
    (h : cols.getD a 0 = c) : cols.contains c = true := by
  rw [List.contains_iff_mem, ← h, List.getD_eq_getElem _ _ ha]
  exact List.getElem_mem _

end IsoKer

/-! ### Vectors above a bound -/

/-- A vector at `p` whose cells, entry rationals and their two pointer cells lie at or above `L`
(each entry pointing upward): it survives writes below `L`. -/
def VecAbove (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ} (v : Fin k → ℚ) (L f : ℕ) : Prop :=
  L ≤ p ∧ VecAt w m p v f ∧
    ∀ i : Fin k, L ≤ m (p + 1 + i) ∧ m (p + 1 + i) ≤ m (m (p + 1 + i)) ∧
      m (p + 1 + i) ≤ m (m (p + 1 + i) + 1)

namespace VecAbove

variable {w : ℕ} {m m' : ℕ → ℕ} {p k L f : ℕ} {v : Fin k → ℚ}

/-- A write below `L` keeps a vector above `L`. -/
theorem update_of_lt (h : VecAbove w m p v L f) {a u : ℕ} (ha : a < L) :
    VecAbove w (Function.update m a u) p v L f := by
  obtain ⟨hLp, ⟨hpk, hlen, hent⟩, hup⟩ := h
  have e : ∀ i : Fin k, Function.update m a u (p + 1 + i) = m (p + 1 + i) := fun i =>
    Function.update_of_ne (by omega) _ _
  refine ⟨hLp, ⟨hpk, by rw [Function.update_of_ne (by omega)]; exact hlen, fun i => ?_⟩,
    fun i => ?_⟩
  · rw [e i]
    obtain ⟨h₁, h₂, h₃⟩ := hup i
    exact RatVec.ratAt_update_of_lt (hent i) h₂ h₃ (by omega)
  · obtain ⟨h₁, h₂, h₃⟩ := hup i
    rw [e i, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ⟨h₁, h₂, h₃⟩

/-- **Frame.** -/
theorem mono_mem (h : VecAbove w m p v L f) (hm : ∀ a < f, m' a = m a) :
    VecAbove w m' p v L f := by
  obtain ⟨hLp, hv, hup⟩ := h
  have hv' := hv
  obtain ⟨hpk, -, hent⟩ := hv'
  refine ⟨hLp, hv.mono_mem hm, fun i => ?_⟩
  have hi : p + 1 + i < f := by have := i.2; omega
  have hr := (hent i).1
  rw [hm _ hi, hm _ (by omega), hm _ (by omega)]
  exact hup i

/-- Raising the bound keeps a vector above `L`. -/
theorem mono (h : VecAbove w m p v L f) {f' : ℕ} (hf : f ≤ f') : VecAbove w m p v L f' :=
  ⟨h.1, h.2.1.mono hf, h.2.2⟩

/-- Lowering `L` keeps a vector above `L`. -/
theorem anti (h : VecAbove w m p v L f) {L' : ℕ} (hL : L' ≤ L) : VecAbove w m p v L' f :=
  ⟨by have := h.1; omega, h.2.1, fun i => ⟨by have := (h.2.2 i).1; omega, (h.2.2 i).2⟩⟩

end VecAbove

/-! ### The pivot search -/

namespace IsoPivSearchW

/-- The address of the word array of the pivot columns (preserved). -/
abbrev pcol : Fin 8 := 0
/-- The number `k` of pivots (preserved). -/
abbrev kk : Fin 8 := 1
/-- The column `c` searched for (preserved). -/
abbrev cc : Fin 8 := 2
/-- The result: the first index `a` with `cols a = c`, or `k`. -/
abbrev fnd : Fin 8 := 3
/-- The index of the search. -/
abbrev aa : Fin 8 := 4
/-- Address scratch. -/
abbrev addr : Fin 8 := 5
/-- Scratch. -/
abbrev tmp : Fin 8 := 6
/-- Constant one. -/
abbrev one : Fin 8 := 7

/-- One index of the search. -/
def body : Code .standard 8 := ram[
  addr ← pcol + aa; tmp ← *addr;
  if tmp = cc then [ fnd ← aa; aa ← kk ] else [ aa ← aa + one ] ]

/-- The search: `fnd` is the first index `a < k` with `cols a = c`, or `k`. -/
def program : Code .standard 8 := ram[ one ← #1; aa ← #0; fnd ← kk; while aa < kk do [ ⟪body⟫ ] ]

/-- The instruction bound, for `k` pivots. -/
def time (k : ℕ) : ℕ := 7 * k + 5

/-- The invariant of the search, from the data `x₀` at its start. -/
def Inv (cols : List ℕ) (c k pC : ℕ) (x₀ y : Data 8) : Prop :=
  y.mem = x₀.mem ∧ y.regs pcol = pC ∧ y.regs kk = k ∧ y.regs cc = c ∧ y.regs one = 1 ∧
    y.regs aa ≤ k ∧
    ((y.regs fnd = k ∧ ∀ a' < y.regs aa, cols.getD a' 0 ≠ c) ∨
      (y.regs fnd < k ∧ y.regs aa = k ∧ cols.getD (y.regs fnd) 0 = c ∧
        ∀ a' < y.regs fnd, cols.getD a' 0 ≠ c))

/-- One index of the search. -/
theorem step {w : ℕ} {cols : List ℕ} {c k pC f : ℕ} {x₀ : Data 8}
    (hcols : WordsAt x₀.mem pC cols f) (hlen : cols.length = k) (hfit : Fits w (f + 1))
    (y : Data 8) (hy : Inv cols c k pC x₀ y) (hcond : (Cond.lt aa kk).Holds y) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv cols c k pC x₀ z ∧ k - z.regs aa < k - y.regs aa := by
  obtain ⟨hym, hypc, hyk, hycc, hyone, hya, hcase⟩ := hy
  obtain ⟨av, hav⟩ : ∃ v, y.regs aa = v := ⟨_, rfl⟩
  rw [Cond.holds_lt, hav, hyk] at hcond
  rw [hav] at hya hcase ⊢
  have hcase' : y.regs fnd = k ∧ ∀ a' < av, cols.getD a' 0 ≠ c := by
    rcases hcase with h | h
    · exact h
    · omega
  have hcl := hcols.1
  rw [hlen] at hcl
  have hrd : y.mem (pC + av) = cols.getD av 0 := by rw [hym]; exact hcols.2 av (by omega)
  have hf₁ : Fits w (pC + av) := hfit.of_le (by omega)
  have hf₂ : Fits w (av + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hm : cols.getD av 0 = c
  · wram_exec [hypc, hav, hrd, hycc, hm, hyk]
    refine ⟨⟨by wram_simp [hym], by wram_simp [hypc], by wram_simp [hyk], by wram_simp [hycc],
      by wram_simp [hyone], by wram_simp [hyk]; omega, Or.inr ⟨by wram_simp; omega,
      by wram_simp [hyk],
      by wram_simp; exact hm, by wram_simp; exact hcase'.2⟩⟩, by wram_simp [hyk]; omega⟩
  · wram_exec [hypc, hav, hrd, hycc, hm, hyone]
    refine ⟨⟨by wram_simp [hym], by wram_simp [hypc], by wram_simp [hyk], by wram_simp [hycc],
      by wram_simp [hyone], by wram_simp; omega,
      Or.inl ⟨by wram_simp; exact hcase'.1, fun a' ha' => ?_⟩⟩, by wram_simp; omega⟩
    rw [Data.set_regs, Function.update_self] at ha'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with h | rfl
    · exact hcase'.2 a' h
    · exact hm

/-- **The pivot search.** For a word array `cols` of length `k` at `pC` below `f`, the program
leaves in `fnd` the first index `a` with `cols a = c`, or `k` if there is none, within
`time k = 7 k + 5` instructions, without writing memory. -/
theorem exec {w : ℕ} (x : Data 8) {cols : List ℕ} {c k pC f : ℕ}
    (hk : x.regs kk = k) (hcc : x.regs cc = c) (hpcol : x.regs pcol = pC)
    (hcols : WordsAt x.mem pC cols f) (hlen : cols.length = k) (hfit : Fits w (f + 1)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.mem = x.mem ∧ y.regs pcol = pC ∧
      y.regs kk = k ∧ y.regs cc = c ∧
      ((y.regs fnd = k ∧ ∀ a' < k, cols.getD a' 0 ≠ c) ∨
        (y.regs fnd < k ∧ cols.getD (y.regs fnd) 0 = c ∧
          ∀ a' < y.regs fnd, cols.getD a' 0 ≠ c)) := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  wram_exec [hk]
  refine WP.name fun x₁ hx₁ => ?_
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have e₅ : x₁.regs aa = 0 := by subst hx₁; wram_simp
  have hI : Inv cols c k pC x₁ x₁ :=
    ⟨rfl, by subst hx₁; wram_simp [hpcol], by subst hx₁; wram_simp [hk],
      by subst hx₁; wram_simp [hcc], by subst hx₁; wram_simp, by rw [e₅]; omega,
      Or.inl ⟨by subst hx₁; wram_simp [hk], fun a' ha' => absurd ha' (by rw [e₅]; omega)⟩⟩
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (cond := .lt aa kk)
    (body := ram[ ⟪body⟫ ]) (Inv cols c k pC x₁) (fun y => k - y.regs aa)
    (fun y hy hcond => step (em ▸ hcols) hlen hfit y hy hcond) hI
  refine WP.of_execWithin hy ?_
  obtain ⟨hym, hypc, hyk, hycc, -, hya, hcase⟩ := hyI
  rw [Cond.holds_lt, hyk] at hyc
  refine ⟨by unfold time; rw [e₅]; omega, by rw [hym, em], hypc, hyk, hycc, ?_⟩
  rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, -, h₂, h₃⟩
  · exact Or.inl ⟨h₁, fun a' ha' => h₂ a' (by omega)⟩
  · exact Or.inr ⟨h₁, h₂, h₃⟩

/-- **The pivot search on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 8 → Fin r) (hg : g.Injective) (x : Data r)
    {cols : List ℕ} {c k pC f : ℕ}
    (hk : x.regs (g kk) = k) (hcc : x.regs (g cc) = c) (hpcol : x.regs (g pcol) = pC)
    (hcols : WordsAt x.mem pC cols f) (hlen : cols.length = k) (hfit : Fits w (f + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.mem = x.mem ∧
      y.regs (g pcol) = pC ∧ y.regs (g kk) = k ∧ y.regs (g cc) = c ∧
      ((y.regs (g fnd) = k ∧ ∀ a' < k, cols.getD a' 0 ≠ c) ∨
        (y.regs (g fnd) < k ∧ cols.getD (y.regs (g fnd)) 0 = c ∧
          ∀ a' < y.regs (g fnd), cols.getD a' 0 ≠ c)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hk hcc hpcol hcols hlen hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IsoPivSearchW

/-! ### The kernel vector of a column -/

namespace IsoKerVecW

/-- The search column array (bank register `IsoPivSearchW.pcol`). -/
abbrev srPcol : Fin 81 := 0
/-- The number of pivots of the search (bank register `IsoPivSearchW.kk`). -/
abbrev srKk : Fin 81 := 1
/-- The searched column (bank register `IsoPivSearchW.cc`). -/
abbrev srCc : Fin 81 := 2
/-- The result of the search (bank register `IsoPivSearchW.fnd`). -/
abbrev srFnd : Fin 81 := 3
/-- The integer of `IntNeg` (bank register `IntNeg.pa`). -/
abbrev negPa : Fin 81 := 11
/-- The radix of `IntNeg` (bank register `IntNeg.beta`). -/
abbrev negBeta : Fin 81 := 12
/-- The frontier of `IntNeg` (bank register `IntNeg.frontier`). -/
abbrev negFrontier : Fin 81 := 13
/-- The result of `IntNeg` (bank register `IntNeg.res`). -/
abbrev negRes : Fin 81 := 14
/-- The numerator of `RatMake` (bank register `RatMake.pa`). -/
abbrev mkPa : Fin 81 := 45
/-- The denominator of `RatMake` (bank register `RatMake.pb`). -/
abbrev mkPb : Fin 81 := 46
/-- The radix of `RatMake` (bank register `RatMake.beta`). -/
abbrev mkBeta : Fin 81 := 47
/-- The half width of `RatMake` (bank register `RatMake.half`). -/
abbrev mkHalf : Fin 81 := 48
/-- The frontier of `RatMake` (bank register `RatMake.frontier`). -/
abbrev mkFrontier : Fin 81 := 49
/-- The result of `RatMake` (bank register `RatMake.res`). -/
abbrev mkRes : Fin 81 := 50
/-- The address of the elimination state (preserved). -/
abbrev pst : Fin 81 := 57
/-- The column `j` (preserved). -/
abbrev jj : Fin 81 := 58
/-- The radix (preserved). -/
abbrev beta : Fin 81 := 59
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 81 := 60
/-- The frontier. -/
abbrev frontier : Fin 81 := 61
/-- The result: the address of the kernel vector, the initial frontier. -/
abbrev res : Fin 81 := 62
/-- Constant one. -/
abbrev one : Fin 81 := 63
/-- Constant zero. -/
abbrev zero : Fin 81 := 64
/-- Constant two. -/
abbrev two : Fin 81 := 65
/-- The address of the table of the state. -/
abbrev tp : Fin 81 := 66
/-- The address of the pivot determinant. -/
abbrev pdet : Fin 81 := 67
/-- The number of pivots. -/
abbrev kk : Fin 81 := 68
/-- The address of the pivot rows. -/
abbrev prow : Fin 81 := 69
/-- The address of the pivot columns. -/
abbrev pcol : Fin 81 := 70
/-- The number of columns `n`. -/
abbrev nc : Fin 81 := 71
/-- The address `tp + 2` of the entry pointers of the table. -/
abbrev tbase : Fin 81 := 72
/-- Address scratch. -/
abbrev addr : Fin 81 := 73
/-- The address of the current entry. -/
abbrev tmp : Fin 81 := 74
/-- The address `res + 1` of the entry pointers of the vector. -/
abbrev vbase : Fin 81 := 75
/-- The column index `c`. -/
abbrev cc : Fin 81 := 76
/-- The index of the pivot pair of column `c`, or `k`. -/
abbrev fnd : Fin 81 := 77
/-- The sign of the pivot determinant. -/
abbrev sgn : Fin 81 := 78
/-- The address of the block of `|Δ|`. -/
abbrev dpos : Fin 81 := 79
/-- Scratch: the numerator, or a cell value. -/
abbrev zp : Fin 81 := 80

/-- Load the fields of the state at `pst` and the number of columns of its table. -/
def loadState : Code .standard 81 := ram[
  one ← #1; zero ← #0; two ← #2;
  tp ← *pst; addr ← pst + one; pdet ← *addr;
  addr ← addr + one; kk ← *addr;
  addr ← addr + one; prow ← *addr;
  addr ← addr + one; pcol ← *addr;
  addr ← tp + one; nc ← *addr; tbase ← tp + two ]

/-- The vector at the frontier: its length and its `n` pointer cells; the sign of `Δ`. -/
def header : Code .standard 81 := ram[
  res ← frontier; *res ← nc; vbase ← res + one; frontier ← vbase + nc;
  sgn ← *pdet; dpos ← pdet + one; cc ← #0 ]

/-- The pivot search of column `c`. -/
def search : Code .standard 81 := ram[
  srPcol ← pcol; srKk ← kk; srCc ← cc;
  ⟪IsoPivSearchW.program.rename (natBank (by norm_num))⟫;
  fnd ← srFnd ]

/-- The entry of a pivot column: `Rat.divInt (-e_pj) Δ`, by `RatMake` on `± e_pj` (negated by
`IntNeg` when `Δ > 0`) and `|Δ|`. -/
def pivotEntry : Code .standard 81 := ram[
  addr ← prow + fnd; tmp ← *addr;
  addr ← tmp * nc; addr ← addr + jj; addr ← tbase + addr; zp ← *addr;
  if sgn = one then [ zp ← zp ] else [
    negPa ← zp; negBeta ← beta; negFrontier ← frontier;
    ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
    zp ← negRes; frontier ← negFrontier ];
  mkPa ← zp; mkPb ← dpos; mkBeta ← beta; mkHalf ← half; mkFrontier ← frontier;
  ⟪RatMake.program.rename (natBank (by norm_num))⟫;
  tmp ← mkRes; frontier ← mkFrontier ]

/-- A fresh rational `1` in the five cells `[F + 2, F + 3, 0, 1, 1]` at the frontier `F`. -/
def oneEntry : Code .standard 81 := ram[
  tmp ← frontier; addr ← tmp + two; *tmp ← addr;
  zp ← addr + one; addr ← tmp + one; *addr ← zp;
  addr ← tmp + two; *addr ← zero; addr ← addr + one; *addr ← one;
  addr ← addr + one; *addr ← one; frontier ← addr + one ]

/-- A fresh rational `0` in the six cells `[F + 2, F + 4, 0, 0, 1, 1]` at the frontier `F`. -/
def zeroEntry : Code .standard 81 := ram[
  tmp ← frontier; addr ← tmp + two; *tmp ← addr;
  zp ← addr + two; addr ← tmp + one; *addr ← zp;
  addr ← tmp + two; *addr ← zero; addr ← addr + one; *addr ← zero;
  addr ← addr + one; *addr ← one; addr ← addr + one; *addr ← one; frontier ← addr + one ]

/-- Store the entry in `tmp` as entry `c` and advance. -/
def store : Code .standard 81 := ram[ addr ← vbase + cc; *addr ← tmp; cc ← cc + one ]

/-- Entry `c` of the kernel vector. -/
def colBody : Code .standard 81 := ram[
  ⟪search⟫;
  if fnd < kk then [ ⟪pivotEntry⟫ ] else [ if cc = jj then [ ⟪oneEntry⟫ ] else [ ⟪zeroEntry⟫ ] ];
  ⟪store⟫ ]

/-- **The kernel vector of the column `j`** of the state at `pst` (`buildKernelVec`). -/
def program : Code .standard 81 := ram[ ⟪loadState⟫; ⟪header⟫; while cc < nc do [ ⟪colBody⟫ ] ]

/-! #### Costs -/

/-- The instruction bound of a pivot entry, for entries of bit length at most `K`. -/
def pivotTime (K : ℕ) : ℕ := IntNeg.time K + RatMake.time (2 * K) (2 * K) + 20

/-- The instruction bound of a column, for at most `k` pivots. -/
def colTime (k K : ℕ) : ℕ := 7 * k + pivotTime K + 16

/-- The cells allocated by a column. -/
def colAlloc (K : ℕ) : ℕ := IntNeg.alloc K + RatMake.alloc (2 * K) (2 * K) + 6

/-- The instruction bound, for `n` columns and at most `k` pivots. -/
def time (n k K : ℕ) : ℕ := n * (colTime k K + 2) + 24

/-- The cells allocated at the frontier: the vector and the entries. -/
def alloc (n K : ℕ) : ℕ := n + 1 + n * colAlloc K

/-! #### Registers -/

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 81} (hq : 57 ≤ q.val) :
    q ≠ srPcol ∧ q ≠ srKk ∧ q ≠ srCc ∧ q ≠ negPa ∧ q ≠ negBeta ∧ q ≠ negFrontier ∧ q ≠ mkPa ∧
      q ≠ mkPb ∧ q ≠ mkBeta ∧ q ≠ mkHalf ∧ q ≠ mkFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop over the columns. -/
def colRegs : List (Fin 81) := [addr, tmp, fnd, zp, frontier, cc]

/-- The registers at or above the bank, other than those of `colRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 81) : Prop :=
  ∀ q : Fin 81, 57 ≤ q.val → q ∉ colRegs → y.regs q = x₀.regs q

/-! #### The search -/

/-- **The pivot search of column `c`** in the bank. -/
theorem search_exec {w : ℕ} (y : Data 81) {cols : List ℕ} {c k pC f : ℕ}
    (hk : y.regs kk = k) (hcc : y.regs cc = c) (hpcol : y.regs pcol = pC)
    (hcols : WordsAt y.mem pC cols f) (hlen : cols.length = k) (hfit : Fits w (f + 1)) :
    ∃ z, ExecWithin w search y z (IsoPivSearchW.time k + 4) ∧ z.mem = y.mem ∧
      (∀ q : Fin 81, 57 ≤ q.val → q ≠ fnd → z.regs q = y.regs q) ∧
      ((z.regs fnd = k ∧ ∀ a' < k, cols.getD a' 0 ≠ c) ∨
        (z.regs fnd < k ∧ cols.getD (z.regs fnd) 0 = c ∧
          ∀ a' < z.regs fnd, cols.getD a' 0 ≠ c)) := by
  unfold search
  wram_exec [hk, hcc, hpcol]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IsoPivSearchW.exec (y₁.comap (natBank (k := 8) (n := 81) (by norm_num)))
    (cols := cols) (c := c) (k := k) (pC := pC) (f := f)
    (by show y₁.regs srKk = k; subst hy₁; wram_simp [hk])
    (by show y₁.regs srCc = c; subst hy₁; wram_simp [hcc])
    (by show y₁.regs srPcol = pC; subst hy₁; wram_simp [hpcol])
    (by show WordsAt y₁.mem pC cols f; rw [em₁]; exact hcols) hlen hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hm₂, -, -, -, hcase⟩, hout₂⟩
  have hm₂' : y₂.mem = y.mem := by rw [← em₁]; exact hm₂
  have g₂ : ∀ q : Fin 81, 8 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hf₂ : y₂.regs srFnd = (y₂.comap (natBank (k := 8) (n := 81) (by norm_num))).regs
    IsoPivSearchW.fnd := rfl
  wram_exec
  refine ⟨by wram_simp [hm₂'], fun q hq hq' => ?_, ?_⟩
  · obtain ⟨b₁, b₂, b₃, -⟩ := bank_ne hq
    wram_simp
    rw [g₂ q (by omega)]
    subst hy₁; wram_simp
  · wram_simp
    rw [hf₂]
    exact hcase

/-! #### The entries -/

/-- **A pivot entry.** For the pivot pair at index `a₀` of the pivot rows at `pR`, with pivot row
`p`, the integer `e_pj` of the table at `tA` and the pivot determinant `Δ ≠ 0` at `Pd`, below the
frontier `F`, the code writes the rational `Rat.divInt (-e_pj) Δ` at or above `F` (its address in
`tmp`, with its two pointers above it), within `pivotTime K` instructions and `colAlloc K` cells,
for `K = log₂ S + 1`. -/
theorem pivot_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 81) {st : BareissState}
    {n j tA Pd pR a₀ p F S : ℕ}
    (hprow : y.regs prow = pR) (hfnd : y.regs fnd = a₀) (hrowp : y.mem (pR + a₀) = p)
    (hpm : p < st.table.numRows) (hn : st.table.numCols = n) (hjn : j < n)
    (htbase : y.regs tbase = tA + 2) (hnc : y.regs nc = n) (hjj : y.regs jj = j)
    (htab : IntTableAt w y.mem tA st.table F)
    (hsgn : y.regs sgn = if st.pivotDet < 0 then 1 else 0) (hone : y.regs one = 1)
    (hdpos : y.regs dpos = Pd + 1) (hdet : IntAt w y.mem Pd st.pivotDet F)
    (hdet0 : st.pivotDet ≠ 0) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hF : y.regs frontier = F) (hpR : pR + a₀ < F)
    (hS : (st.table.entry p j).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hfit : Fits w (F + colAlloc (Nat.log 2 S + 1))) :
    ∃ z, ExecWithin w pivotEntry y z (pivotTime (Nat.log 2 S + 1)) ∧
      F ≤ z.regs tmp ∧ z.regs tmp + 2 ≤ z.mem (z.regs tmp) ∧
      z.regs tmp + 2 ≤ z.mem (z.regs tmp + 1) ∧
      RatAt w z.mem (z.regs tmp) (Rat.divInt (-st.table.entry p j) st.pivotDet)
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + colAlloc (Nat.log 2 S + 1) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 81, 57 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ zp → q ≠ frontier →
        z.regs q = y.regs q := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 S + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  obtain ⟨-, hsz, -, -, hcell⟩ := htab
  rw [hn] at hsz hcell
  have hidx : p * n + j < st.table.numRows * n := idx_lt hpm hjn
  have hint := hcell p hpm j hjn
  obtain ⟨Pz, hPz⟩ : ∃ P, y.mem (tA + 2 + (p * n + j)) = P := ⟨_, rfl⟩
  rw [hPz] at hint
  obtain ⟨hlz, hbz⟩ := RatSolveTail.sizes_le hw hS
  obtain ⟨hld, hbd⟩ := RatSolveTail.sizes_le hw hdetS
  rw [hK] at hlz hbz hld hbd
  have hd0 : 0 < st.pivotDet.natAbs := Int.natAbs_pos.mpr hdet0
  have hdN : NatAt w y.mem (Pd + 1) st.pivotDet.natAbs F := hdet.2
  have hPdF : Pd < F := hdet.lt
  have hmk := RatMake.alloc_mono (n := Nat.log 2 (st.table.entry p j).natAbs + 1 +
    (Nat.log 2 st.pivotDet.natAbs + 1)) (n' := 2 * K)
    (l := digitLen w (st.table.entry p j).natAbs + digitLen w st.pivotDet.natAbs) (l' := 2 * K)
    (by omega) (by omega)
  have hmt := RatMake.time_mono (n := Nat.log 2 (st.table.entry p j).natAbs + 1 +
    (Nat.log 2 st.pivotDet.natAbs + 1)) (n' := 2 * K)
    (l := digitLen w (st.table.entry p j).natAbs + digitLen w st.pivotDet.natAbs) (l' := 2 * K)
    (by omega) (by omega)
  have hcol : colAlloc K = K + 2 + RatMake.alloc (2 * K) (2 * K) + 6 := rfl
  have hpt : pivotTime K = 7 * K + 23 + RatMake.time (2 * K) (2 * K) + 20 := rfl
  have hf₁ : Fits w (pR + a₀) := hfit.of_le (by omega)
  have hf₂ : Fits w (p * n) := hfit.of_le (by omega)
  have hf₃ : Fits w (p * n + j) := hfit.of_le (by omega)
  have hf₄ : Fits w (tA + 2 + (p * n + j)) := hfit.of_le (by omega)
  unfold pivotEntry
  by_cases hneg : st.pivotDet < 0
  · -- `Δ < 0`: the numerator is `e_pj`
    rw [ite_eq_left hneg] at hsgn
    have hval : Rat.divInt (-st.table.entry p j) st.pivotDet =
        ((st.table.entry p j : ℤ) : ℚ) / ((st.pivotDet.natAbs : ℕ) : ℚ) := by
      rw [divInt_eq_signed, ite_eq_left hneg, neg_neg]
    wram_exec [hprow, hfnd, hrowp, hnc, hjj, htbase, hPz, hsgn, hone, hbeta, hhalf, hF, hdpos]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y.mem := by subst hy₃; rfl
    wram_call (RatMake.exec hw (y₃.comap (natBank (k := 57) (n := 81) (by norm_num)))
      (z := st.table.entry p j) (d := st.pivotDet.natAbs) (f := F)
      (by show y₃.regs mkBeta = radix w; subst hy₃; wram_simp [hbeta])
      (by show y₃.regs mkHalf = w / 2; subst hy₃; wram_simp [hhalf])
      (by show y₃.regs mkFrontier = F; subst hy₃; wram_simp [hF])
      (by show IntAt w y₃.mem (y₃.regs mkPa) _ F; rw [em₃]; subst hy₃; wram_simp; exact hint)
      (by show NatAt w y₃.mem (y₃.regs mkPb) _ F; rw [em₃]; subst hy₃; wram_simp [hdpos]
          exact hdN)
      hd0 (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hR₄, hlo₄, hlo₄', hhi₄, hmem₄, -, -, -, -⟩,
        hout₄⟩
    have hr₄ : y₄.regs mkRes = F := hres₄
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs mkFrontier = F' := ⟨_, rfl⟩
    have hR₄' : RatAt w y₄.mem F (((st.table.entry p j : ℤ) : ℚ) /
        ((st.pivotDet.natAbs : ℕ) : ℚ)) F₄ := hF₄ ▸ hR₄
    have hhi₄' : F₄ ≤ F + RatMake.alloc (Nat.log 2 (st.table.entry p j).natAbs + 1 +
        (Nat.log 2 st.pivotDet.natAbs + 1))
        (digitLen w (st.table.entry p j).natAbs + digitLen w st.pivotDet.natAbs) := hF₄ ▸ hhi₄
    have hFF₄ : F < F₄ := by have := hR₄'.1; omega
    have hm₄ : ∀ a < F, y₄.mem a = y₃.mem a := fun a ha => hmem₄ a ha
    have g₄ : ∀ q : Fin 81, 57 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
      hout₄ q (natBank_ne _ (by omega))
    wram_exec [hr₄, hF₄]
    refine ⟨by wram_simp; omega, by wram_simp; exact hlo₄, by wram_simp; exact hlo₄', ?_,
      by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun q hq b₁ b₂ b₃ b₄ => ?_⟩
    · wram_simp
      rw [hval]
      exact hR₄'
    · wram_simp
      rw [hm₄ a ha, em₃]
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁⟩ := bank_ne hq
      wram_simp
      rw [g₄ q hq]; subst hy₃; wram_simp
  · -- `Δ > 0`: negate `e_pj`
    rw [ite_eq_right hneg] at hsgn
    have hval : Rat.divInt (-st.table.entry p j) st.pivotDet =
        ((-(st.table.entry p j) : ℤ) : ℚ) / ((st.pivotDet.natAbs : ℕ) : ℚ) := by
      rw [divInt_eq_signed, ite_eq_right hneg]
    have hsgn1 : y.regs sgn ≠ 1 := by rw [hsgn]; omega
    wram_exec [hprow, hfnd, hrowp, hnc, hjj, htbase, hPz, hsgn, hone, hbeta, hF]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (IntNeg.exec hw (y₁.comap (natBank (k := 20) (n := 81) (by norm_num)))
      (z := st.table.entry p j) (f := F)
      (by show y₁.regs negBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs negFrontier = F; subst hy₁; wram_simp [hF])
      (by show IntAt w y₁.mem (y₁.regs negPa) _ F; rw [em₁]; subst hy₁; wram_simp; exact hint)
      (hfit.of_le (by unfold IntNeg.alloc; omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hI₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
    have hr₂ : y₂.regs negRes = F := hres₂
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs negFrontier = F' := ⟨_, rfl⟩
    have hI₂' : IntAt w y₂.mem F (-(st.table.entry p j)) F₂ := hF₂ ▸ hI₂
    have hhi₂' : F₂ ≤ F + IntNeg.alloc (digitLen w (st.table.entry p j).natAbs) := hF₂ ▸ hhi₂
    unfold IntNeg.alloc at hhi₂'
    have hFF₂ : F < F₂ := hI₂'.lt
    have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have g₂ : ∀ q : Fin 81, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
      hout₂ q (natBank_ne _ (by omega))
    have k₂d : y₂.regs dpos = Pd + 1 := by rw [g₂ dpos (by decide)]; subst hy₁; wram_simp [hdpos]
    have k₂b : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
    have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hy₁; wram_simp [hhalf]
    wram_exec [hr₂, hF₂, k₂d, k₂b, k₂h]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    rw [← Int.natAbs_neg (st.table.entry p j)] at hmk hmt
    wram_call (RatMake.exec hw (y₃.comap (natBank (k := 57) (n := 81) (by norm_num)))
      (z := -(st.table.entry p j)) (d := st.pivotDet.natAbs) (f := F₂)
      (by show y₃.regs mkBeta = radix w; subst hy₃; wram_simp [k₂b])
      (by show y₃.regs mkHalf = w / 2; subst hy₃; wram_simp [k₂h])
      (by show y₃.regs mkFrontier = F₂; subst hy₃; wram_simp [hF₂])
      (by show IntAt w y₃.mem (y₃.regs mkPa) _ F₂; rw [em₃]; subst hy₃; wram_simp [hr₂]
          exact hI₂')
      (by show NatAt w y₃.mem (y₃.regs mkPb) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂d]
          exact (hdN.mono_mem fun a ha => hm₂ a ha).mono hFF₂.le)
      hd0 (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hR₄, hlo₄, hlo₄', hhi₄, hmem₄, -, -, -, -⟩,
        hout₄⟩
    have hr₄ : y₄.regs mkRes = F₂ := hres₄
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs mkFrontier = F' := ⟨_, rfl⟩
    have hR₄' : RatAt w y₄.mem F₂ (((-(st.table.entry p j) : ℤ) : ℚ) /
        ((st.pivotDet.natAbs : ℕ) : ℚ)) F₄ := hF₄ ▸ hR₄
    have hhi₄' : F₄ ≤ F₂ + RatMake.alloc (Nat.log 2 (-(st.table.entry p j)).natAbs + 1 +
        (Nat.log 2 st.pivotDet.natAbs + 1))
        (digitLen w (-(st.table.entry p j)).natAbs + digitLen w st.pivotDet.natAbs) := hF₄ ▸ hhi₄
    have hm₄ : ∀ a < F₂, y₄.mem a = y₃.mem a := fun a ha => hmem₄ a ha
    have g₄ : ∀ q : Fin 81, 57 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
      hout₄ q (natBank_ne _ (by omega))
    have hneg_t : IntNeg.time (digitLen w (st.table.entry p j).natAbs) ≤ 7 * K + 23 := by
      unfold IntNeg.time; omega
    have hF₂F₄ : F₂ < F₄ := by have := hR₄'.1; omega
    wram_exec [hr₄, hF₄]
    refine ⟨by wram_simp; omega, by wram_simp; exact hlo₄, by wram_simp; exact hlo₄',
      ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun q hq b₁ b₂ b₃ b₄ => ?_⟩
    · wram_simp
      rw [hval]
      exact hR₄'
    · wram_simp
      rw [hm₄ a (by omega), em₃, hm₂ a ha]
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁⟩ := bank_ne hq
      wram_simp
      rw [g₄ q hq]; subst hy₃; wram_simp; rw [g₂ q hq]; subst hy₁; wram_simp


/-- **A fresh rational `1`** in the five cells at the frontier `F`. -/
theorem one_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 81) {F : ℕ} (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (htwo : y.regs two = 2)
    (hfit : Fits w (F + 5)) :
    ∃ z, ExecWithin w oneEntry y z 13 ∧ z.regs tmp = F ∧ z.regs frontier = F + 5 ∧
      F + 2 ≤ z.mem F ∧ F + 2 ≤ z.mem (F + 1) ∧ RatAt w z.mem F 1 (F + 5) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 81, q ≠ addr → q ≠ tmp → q ≠ zp → q ≠ frontier → z.regs q = y.regs q := by
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (F + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold oneEntry
  wram_exec [hF, hone, hzero, htwo]
  refine ⟨by iso_simp_omega, by iso_simp_omega, by iso_simp_omega, by iso_simp_omega, ?_,
    fun a ha => by iso_simp_omega, fun q h₁ h₂ h₃ h₄ => by wram_simp⟩
  refine GramRealizeW.ratAt_one hw ?_ ?_ ?_ ?_ ?_ (by omega) <;> iso_simp_omega

/-- **A fresh rational `0`** in the six cells at the frontier `F`. -/
theorem zero_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 81) {F : ℕ} (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (htwo : y.regs two = 2)
    (hfit : Fits w (F + 6)) :
    ∃ z, ExecWithin w zeroEntry y z 16 ∧ z.regs tmp = F ∧ z.regs frontier = F + 6 ∧
      F + 2 ≤ z.mem F ∧ F + 2 ≤ z.mem (F + 1) ∧ RatAt w z.mem F 0 (F + 6) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 81, q ≠ addr → q ≠ tmp → q ≠ zp → q ≠ frontier → z.regs q = y.regs q := by
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (F + 2 + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 2 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (F + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (F + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold zeroEntry
  wram_exec [hF, hone, hzero, htwo]
  refine ⟨by iso_simp_omega, by iso_simp_omega, by iso_simp_omega, by iso_simp_omega, ?_,
    fun a ha => by iso_simp_omega, fun q h₁ h₂ h₃ h₄ => by wram_simp⟩
  refine RatVec.ratAt_zero hw ?_ ?_ ?_ ?_ ?_ ?_ (by omega) <;> iso_simp_omega

/-! #### The loop over the columns -/

/-- The invariant of the loop over the columns, for the vector at `f`: the pointers of the columns
before `c` are written, to rationals above `f + n + 1` holding the entries of the kernel vector,
each with its two pointers above it; the frontier has advanced by at most `E` cells per column
from `f + n + 1`. -/
def Inv (w : ℕ) (st : BareissState) (j n f E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 81) (c : ℕ)
    (y : Data 81) : Prop :=
  Frozen x₀ y ∧ f + n + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + n + 1 + c * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = n ∧
    ∀ c' < c, f + n + 1 ≤ y.mem (f + 1 + c') ∧
      y.mem (f + 1 + c') + 2 ≤ y.mem (y.mem (f + 1 + c')) ∧
      y.mem (f + 1 + c') + 2 ≤ y.mem (y.mem (f + 1 + c') + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + c')) (IsoKer.entry st j c') (y.regs frontier)

/-- **Storing entry `c`.** The pointer `R` in `tmp`, to a rational above `f + n + 1` holding
entry `c` of the kernel vector, becomes entry `c` of the vector. -/
theorem store_exec {w : ℕ} {st : BareissState} {j n f E cv R : ℕ} {M₀ : ℕ → ℕ}
    {x₀ : Data 81} (y : Data 81) (hfz : Frozen x₀ y) (hvbase : y.regs vbase = f + 1)
    (hcc : y.regs cc = cv) (hone : y.regs one = 1) (htmp : y.regs tmp = R) (hc : cv < n)
    (hF₁ : f + n + 1 ≤ y.regs frontier) (hF₂ : y.regs frontier ≤ f + n + 1 + (cv + 1) * E)
    (hM : ∀ a < f, y.mem a = M₀ a) (hf : y.mem f = n)
    (hdone : ∀ c' < cv, f + n + 1 ≤ y.mem (f + 1 + c') ∧
      y.mem (f + 1 + c') + 2 ≤ y.mem (y.mem (f + 1 + c')) ∧
      y.mem (f + 1 + c') + 2 ≤ y.mem (y.mem (f + 1 + c') + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + c')) (IsoKer.entry st j c') (y.regs frontier))
    (hR₁ : f + n + 1 ≤ R) (hR₂ : R + 2 ≤ y.mem R) (hR₃ : R + 2 ≤ y.mem (R + 1))
    (hnew : RatAt w y.mem R (IsoKer.entry st j cv) (y.regs frontier))
    (hfit : Fits w (f + n + 1)) :
    ∃ z, ExecWithin w store y z 3 ∧ Inv w st j n f E M₀ x₀ (cv + 1) z ∧ z.regs cc = cv + 1 := by
  have hZ : f + 1 + cv < f + n + 1 := by omega
  have hf₁ : Fits w (f + 1 + cv) := hfit.of_le (by omega)
  have hf₂ : Fits w (cv + 1) := hfit.of_le (by omega)
  unfold store
  wram_exec [hvbase, hcc, hone, htmp]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_,
    fun c' hc' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    wram_simp
    exact hfz q hq hS
  · wram_simp
    exact hM a ha
  · wram_simp
    exact hf
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hdone c' hlt
      wram_simp
      exact ⟨h₁, h₂, h₃, RatVec.ratAt_update_of_lt h₄ (by omega) (by omega) (by omega)⟩
    · wram_simp
      exact ⟨hR₁, hR₂, hR₃, RatVec.ratAt_update_of_lt hnew (by omega) (by omega) (by omega)⟩

/-- **One column of the kernel vector.** -/
theorem col_step {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {m n j k f S tA Pd pR pC : ℕ}
    {M₀ : ℕ → ℕ} {x₀ : Data 81}
    (hT : IntTableAt w M₀ tA st.table f) (hdet : IntAt w M₀ Pd st.pivotDet f)
    (hR : WordsAt M₀ pR st.pivotRows f) (hC : WordsAt M₀ pC st.pivotCols f)
    (hlen : st.pivotCols.length = st.pivotRows.length) (hk : st.pivotRows.length ≤ k)
    (hrow : ∀ p ∈ st.pivotRows, p < m) (hm : st.table.numRows = m)
    (hn : st.table.numCols = n) (hjn : j < n) (hdet0 : st.pivotDet ≠ 0)
    (hS : ∀ i < m, (st.table.entry i j).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hx₀kk : x₀.regs kk = st.pivotRows.length) (hx₀pcol : x₀.regs pcol = pC)
    (hx₀prow : x₀.regs prow = pR) (hx₀tbase : x₀.regs tbase = tA + 2) (hx₀nc : x₀.regs nc = n)
    (hx₀jj : x₀.regs jj = j) (hx₀one : x₀.regs one = 1) (hx₀zero : x₀.regs zero = 0)
    (hx₀two : x₀.regs two = 2)
    (hx₀sgn : x₀.regs sgn = if st.pivotDet < 0 then 1 else 0)
    (hx₀dpos : x₀.regs dpos = Pd + 1) (hx₀vbase : x₀.regs vbase = f + 1)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hfit : Fits w (f + n + 1 + n * colAlloc (Nat.log 2 S + 1)))
    (y : Data 81) (hy : Inv w st j n f (colAlloc (Nat.log 2 S + 1)) M₀ x₀ (y.regs cc) y)
    (hc : y.regs cc < n) :
    ∃ z, ExecWithin w colBody y z (colTime k (Nat.log 2 S + 1)) ∧
      Inv w st j n f (colAlloc (Nat.log 2 S + 1)) M₀ x₀ (y.regs cc + 1) z ∧
      z.regs cc = y.regs cc + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyf, hdone⟩ := hy
  obtain ⟨cv, hcv⟩ : ∃ v, y.regs cc = v := ⟨_, rfl⟩
  rw [hcv] at hc hyF hdone ⊢
  have hykk : y.regs kk = st.pivotRows.length := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hypcol : y.regs pcol = pC := (hfz pcol (by decide) (by decide)).trans hx₀pcol
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hdone
  have hCy : WordsAt y.mem pC st.pivotCols f := hC.mono_mem fun a ha => hyM a ha
  have hfF : Fits w (f + 1) := hfit.of_le (by omega)
  have hstep : (cv + 1) * colAlloc (Nat.log 2 S + 1) =
      cv * colAlloc (Nat.log 2 S + 1) + colAlloc (Nat.log 2 S + 1) := Nat.succ_mul _ _
  have hle : (cv + 1) * colAlloc (Nat.log 2 S + 1) ≤ n * colAlloc (Nat.log 2 S + 1) :=
    Nat.mul_le_mul_right _ hc
  have hct : colTime k (Nat.log 2 S + 1) = 7 * k + pivotTime (Nat.log 2 S + 1) + 16 := rfl
  have hpt : 20 ≤ pivotTime (Nat.log 2 S + 1) := by unfold pivotTime; omega
  have hca : 6 ≤ colAlloc (Nat.log 2 S + 1) := by unfold colAlloc; omega
  have hst : IsoPivSearchW.time st.pivotRows.length ≤ 7 * k + 5 := by
    unfold IsoPivSearchW.time; omega
  unfold colBody
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (search_exec y (cols := st.pivotCols) (c := cv) (f := f) hykk hcv hypcol hCy hlen hfF)
    with y₁ ⟨hm₁, hr₁, hcase⟩
  have hfz₁ : Frozen x₀ y₁ := fun q hq hS => by
    have hS' := hS
    simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    rw [hr₁ q hq b₃]
    exact hfz q hq hS
  have k₁kk : y₁.regs kk = st.pivotRows.length := (hfz₁ kk (by decide) (by decide)).trans hx₀kk
  have k₁F : y₁.regs frontier = Fy := by rw [hr₁ _ (by decide) (by decide)]; exact hFy
  have k₁cc : y₁.regs cc = cv := by rw [hr₁ _ (by decide) (by decide)]; exact hcv
  have k₁jj : y₁.regs jj = j := (hfz₁ jj (by decide) (by decide)).trans hx₀jj
  have k₁one : y₁.regs one = 1 := (hfz₁ one (by decide) (by decide)).trans hx₀one
  have k₁zero : y₁.regs zero = 0 := (hfz₁ zero (by decide) (by decide)).trans hx₀zero
  have k₁two : y₁.regs two = 2 := (hfz₁ two (by decide) (by decide)).trans hx₀two
  have k₁vbase : y₁.regs vbase = f + 1 := (hfz₁ vbase (by decide) (by decide)).trans hx₀vbase
  have hm₁' : ∀ a, y₁.mem a = y.mem a := fun a => by rw [hm₁]
  rcases hcase with ⟨hf₁', hnone⟩ | ⟨hf₁', hcol, hbefore⟩
  · -- no pivot in column `c`: a fresh `1` or `0`
    have hfind : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == cv) = none :=
      find_zip_none hlen (fun a ha => hnone a (by omega))
    by_cases hcj : cv = j
    · have hent : IsoKer.entry st j cv = 1 := by
        unfold IsoKer.entry; rw [hfind]; exact ite_eq_left hcj
      have hcj' : y₁.regs cc = y₁.regs jj := by rw [k₁cc, k₁jj, hcj]
      wram_exec [hf₁', k₁kk, hcj']
      refine WP.name fun y₂ hy₂ => ?_
      have em₂ : y₂ = y₁ := by subst hy₂; rfl
      subst em₂
      wram_call (one_exec hw y₂ k₁F k₁one k₁zero k₁two (hfit.of_le (by omega)))
        with y₃ ⟨h₃tmp, h₃F, h₃a, h₃b, h₃R, h₃m, h₃r⟩
      have hfz₃ : Frozen x₀ y₃ := fun q hq hS => by
        have hS' := hS
        simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
        rw [h₃r q b₁ b₂ b₄ b₅]
        exact hfz₁ q hq hS
      wram_call (store_exec (st := st) (j := j) (E := colAlloc (Nat.log 2 S + 1)) (M₀ := M₀)
        y₃ hfz₃ (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide)]; exact k₁vbase)
        (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide)]; exact k₁cc)
        (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide)]; exact k₁one) h₃tmp hc
        (by rw [h₃F]; omega) (by rw [h₃F]; omega)
        (fun a ha => by rw [h₃m a (by omega), hm₁', hyM a ha])
        (by rw [h₃m f (by omega), hm₁', hyf])
        (fun c' hc' => by
          obtain ⟨d₁, d₂, d₃, d₄⟩ := hdone c' hc'
          have hP := d₄.1
          rw [h₃m _ (by omega), hm₁', h₃m _ (by omega), hm₁', h₃m _ (by omega), hm₁', h₃F]
          exact ⟨d₁, d₂, d₃, ((d₄.mono_mem fun a ha => by rw [h₃m a ha, hm₁']).mono (by omega))⟩)
        (by omega) (by omega) (by omega) (by rw [h₃F, hent]; exact h₃R)
        (hfit.of_le (by omega)))
        with z ⟨hz₁, hz₂⟩
      exact ⟨by omega, hz₁, hz₂⟩
    · have hent : IsoKer.entry st j cv = 0 := by
        unfold IsoKer.entry; rw [hfind]; exact ite_eq_right hcj
      have hcj' : y₁.regs cc ≠ y₁.regs jj := by rw [k₁cc, k₁jj]; exact hcj
      wram_exec [hf₁', k₁kk, hcj']
      refine WP.name fun y₂ hy₂ => ?_
      have em₂ : y₂ = y₁ := by subst hy₂; rfl
      subst em₂
      wram_call (zero_exec hw y₂ k₁F k₁one k₁zero k₁two (hfit.of_le (by omega)))
        with y₃ ⟨h₃tmp, h₃F, h₃a, h₃b, h₃R, h₃m, h₃r⟩
      have hfz₃ : Frozen x₀ y₃ := fun q hq hS => by
        have hS' := hS
        simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
        rw [h₃r q b₁ b₂ b₄ b₅]
        exact hfz₁ q hq hS
      wram_call (store_exec (st := st) (j := j) (E := colAlloc (Nat.log 2 S + 1)) (M₀ := M₀)
        y₃ hfz₃ (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide)]; exact k₁vbase)
        (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide)]; exact k₁cc)
        (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide)]; exact k₁one) h₃tmp hc
        (by rw [h₃F]; omega) (by rw [h₃F]; omega)
        (fun a ha => by rw [h₃m a (by omega), hm₁', hyM a ha])
        (by rw [h₃m f (by omega), hm₁', hyf])
        (fun c' hc' => by
          obtain ⟨d₁, d₂, d₃, d₄⟩ := hdone c' hc'
          have hP := d₄.1
          rw [h₃m _ (by omega), hm₁', h₃m _ (by omega), hm₁', h₃m _ (by omega), hm₁', h₃F]
          exact ⟨d₁, d₂, d₃, ((d₄.mono_mem fun a ha => by rw [h₃m a ha, hm₁']).mono (by omega))⟩)
        (by omega) (by omega) (by omega) (by rw [h₃F, hent]; exact h₃R)
        (hfit.of_le (by omega)))
        with z ⟨hz₁, hz₂⟩
      exact ⟨by omega, hz₁, hz₂⟩
  · -- the pivot pair at index `a₀`
    obtain ⟨a₀, ha₀⟩ : ∃ a, y₁.regs fnd = a := ⟨_, rfl⟩
    rw [ha₀] at hf₁' hcol hbefore
    have hfind := find_zip_some (rs := st.pivotRows) hlen (by omega) hcol hbefore
    have hent : IsoKer.entry st j cv =
        Rat.divInt (-st.table.entry (st.pivotRows.getD a₀ 0) j) st.pivotDet := by
      unfold IsoKer.entry; rw [hfind]
    have hpmem : st.pivotRows.getD a₀ 0 ∈ st.pivotRows := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hpm := hrow _ hpmem
    have hRl := hR.1
    have hrowp : y₁.mem (pR + a₀) = st.pivotRows.getD a₀ 0 := by
      rw [hm₁', hyM _ (by omega)]; exact hR.2 a₀ (by omega)
    have hy₁T : IntTableAt w y₁.mem tA st.table Fy :=
      (hT.mono_mem fun a ha => by rw [hm₁', hyM a ha]).mono (by omega)
    have hy₁d : IntAt w y₁.mem Pd st.pivotDet Fy :=
      (hdet.mono_mem fun a ha => by rw [hm₁', hyM a ha]).mono (by omega)
    have hlt : y₁.regs fnd < y₁.regs kk := by rw [ha₀, k₁kk]; exact hf₁'
    wram_exec [hlt]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂ = y₁ := by subst hy₂; rfl
    subst em₂
    wram_call (pivot_exec hw y₂ (st := st) (n := n) (j := j) (tA := tA) (Pd := Pd) (pR := pR)
      (a₀ := a₀) (p := st.pivotRows.getD a₀ 0) (F := Fy) (S := S)
      ((hfz₁ prow (by decide) (by decide)).trans hx₀prow) ha₀ hrowp (by rw [hm]; exact hpm) hn hjn
      ((hfz₁ tbase (by decide) (by decide)).trans hx₀tbase)
      ((hfz₁ nc (by decide) (by decide)).trans hx₀nc) k₁jj hy₁T
      ((hfz₁ sgn (by decide) (by decide)).trans hx₀sgn) k₁one
      ((hfz₁ dpos (by decide) (by decide)).trans hx₀dpos) hy₁d hdet0
      ((hfz₁ beta (by decide) (by decide)).trans hx₀beta)
      ((hfz₁ half (by decide) (by decide)).trans hx₀half) k₁F (by omega) (hS _ hpm) hdetS
      (hfit.of_le (by omega)))
      with y₃ ⟨h₃t₁, h₃t₂, h₃t₃, h₃R, h₃F₁, h₃F₂, h₃m, h₃r⟩
    obtain ⟨R, hRv⟩ : ∃ R, y₃.regs tmp = R := ⟨_, rfl⟩
    rw [hRv] at h₃t₁ h₃t₂ h₃t₃ h₃R
    have hfz₃ : Frozen x₀ y₃ := fun q hq hS => by
      have hS' := hS
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
      rw [h₃r q hq b₁ b₂ b₄ b₅]
      exact hfz₁ q hq hS
    wram_call (store_exec (st := st) (j := j) (E := colAlloc (Nat.log 2 S + 1)) (M₀ := M₀)
      y₃ hfz₃
      (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k₁vbase)
      (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k₁cc)
      (by rw [h₃r _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k₁one)
      hRv hc (by omega) (by omega)
      (fun a ha => by rw [h₃m a (by omega), hm₁', hyM a ha])
      (by rw [h₃m f (by omega), hm₁', hyf])
      (fun c' hc' => by
        obtain ⟨d₁, d₂, d₃, d₄⟩ := hdone c' hc'
        have hP := d₄.1
        rw [h₃m _ (by omega), hm₁', h₃m _ (by omega), hm₁', h₃m _ (by omega), hm₁']
        exact ⟨d₁, d₂, d₃, ((d₄.mono_mem fun a ha => by rw [h₃m a ha, hm₁']).mono (by omega))⟩)
      (by omega) h₃t₂ h₃t₃ (by rw [hent]; exact h₃R)
      (hfit.of_le (by omega)))
      with z ⟨hz₁, hz₂⟩
    exact ⟨by omega, hz₁, hz₂⟩

/-- **The kernel vector of a column on the word RAM.** Let `st` be a state of the elimination at
`pst` below the frontier `f`, with an `m × n` table, a nonzero pivot determinant, pivot rows below
`m`, at most `k` pivots, and the column `j < n` (in `jj`) and the pivot determinant bounded by `S`
in absolute value. With the radix in `beta` and `w / 2` in `half`, the program writes at `f` the
vector of the entries `IsoKer.entry st j c` (`buildKernelVec st j`), each entry above the vector
with its two pointers above it (`VecAbove`), within `time n k K` instructions and `alloc n K`
cells, `K = log₂ S + 1`. Memory below `f`, the radix, `half`, `pst` and `jj` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 81) {st : BareissState} {m n j k S f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hst : BareissStateAt w x.mem (x.regs pst) st f) (hjj : x.regs jj = j)
    (hm : st.table.numRows = m) (hn : st.table.numCols = n) (hjn : j < n)
    (hdet0 : st.pivotDet ≠ 0) (hrow : ∀ p ∈ st.pivotRows, p < m) (hk : st.pivotRows.length ≤ k)
    (hS : ∀ i < m, (st.table.entry i j).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hfit : Fits w (f + alloc n (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w program x y (time n k (Nat.log 2 S + 1)) ∧
      y.regs res = f ∧
      VecAbove w y.mem f (fun c : Fin n => IsoKer.entry st j c) f (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n (Nat.log 2 S + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pst = x.regs pst ∧
      y.regs jj = j := by
  obtain ⟨q, hq⟩ : ∃ q, x.regs pst = q := ⟨_, rfl⟩
  rw [hq] at hst ⊢
  obtain ⟨hq6, hT, hdet, hk', hlen, hR, hC, -⟩ := hst
  obtain ⟨tA, htA⟩ : ∃ a, x.mem q = a := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ a, x.mem (q + 1) = a := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ a, x.mem (q + 3) = a := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ a, x.mem (q + 4) = a := ⟨_, rfl⟩
  rw [htA] at hT
  rw [hPd] at hdet
  rw [hpR] at hR
  rw [hpC] at hC
  have hT' := hT
  obtain ⟨-, hsz, hTm, hTn, -⟩ := hT'
  rw [hm, hn] at hsz
  rw [hn] at hTn
  have hkq : x.mem (q + 1 + 1) = st.pivotRows.length := hk'
  have r₃ : x.mem (q + 1 + 1 + 1) = pR := hpR
  have r₄ : x.mem (q + 1 + 1 + 1 + 1) = pC := hpC
  have hPdf : Pd < f := hdet.lt
  have hsgnv : x.mem Pd = if st.pivotDet < 0 then 1 else 0 := hdet.1
  have hal : alloc n (Nat.log 2 S + 1) = n + 1 + n * colAlloc (Nat.log 2 S + 1) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfq₁ : Fits w (q + 1) := hfit.of_le (by omega)
  have hfq₂ : Fits w (q + 1 + 1) := hfit.of_le (by omega)
  have hfq₃ : Fits w (q + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfq₄ : Fits w (q + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hft₁ : Fits w (tA + 1) := hfit.of_le (by omega)
  have hft₂ : Fits w (tA + 2) := hfit.of_le (by omega)
  have hff₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hff₂ : Fits w (f + 1 + n) := hfit.of_le (by omega)
  have hfPd : Fits w (Pd + 1) := hfit.of_le (by omega)
  unfold program loadState header
  wram_exec [hq, htA, hPd, hkq, r₃, r₄, hTn, hf, hsgnv]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have hx₀f : x₀.mem f = n := by subst hx₀; wram_simp
  have e : x₀.regs kk = st.pivotRows.length ∧ x₀.regs pcol = pC ∧ x₀.regs prow = pR ∧
      x₀.regs tbase = tA + 2 ∧ x₀.regs nc = n ∧ x₀.regs jj = j ∧ x₀.regs one = 1 ∧
      x₀.regs zero = 0 ∧ x₀.regs two = 2 ∧
      x₀.regs sgn = (if st.pivotDet < 0 then 1 else 0) ∧ x₀.regs dpos = Pd + 1 ∧
      x₀.regs vbase = f + 1 ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs cc = 0 ∧ x₀.regs frontier = f + 1 + n ∧ x₀.regs res = f ∧ x₀.regs pst = q := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hq, htA, hPd, hkq, r₃, r₄, hTn, hf, hsgnv, hjj, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇, e₁₈⟩ := e
  have hI : Inv w st j n f (colAlloc (Nat.log 2 S + 1)) x.mem x₀ (x₀.regs cc) x₀ := by
    rw [e₁₅]
    refine ⟨fun _ _ _ => rfl, by rw [e₁₆]; omega, by rw [e₁₆]; omega, em₀, hx₀f,
      fun c' hc' => absurd hc' (by omega)⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := cc) (limit := nc) (N := n)
    (T := colTime k (Nat.log 2 S + 1)) (body := colBody)
    (fun c y => Inv w st j n f (colAlloc (Nat.log 2 S + 1)) x.mem x₀ c y)
    (fun y hy => (hy.1 nc (by decide) (by decide)).trans e₅)
    (fun y hy hc => col_step hw hT hdet hR hC hlen hk hrow hm hn hjn hdet0 hS hdetS e₁ e₂ e₃ e₄
      e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ (hfit.of_le (by omega)) y hy hc)
    (by rw [e₁₅]; omega) hI
  rw [e₁₅, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hfz, hF₁, hF₂, hM₂, hf₂', hdone⟩ := hI₂
  have hT : n * (colTime k (Nat.log 2 S + 1) + 2) + 2 + 22 = time n k (Nat.log 2 S + 1) := by
    unfold time; ring
  refine ⟨by omega, by rw [hfz res (by decide) (by decide)]; exact e₁₇,
    ⟨le_rfl, ⟨by omega, hf₂', fun c => (hdone c c.2).2.2.2⟩,
      fun c => ⟨by have := (hdone c c.2).1; omega, by have := (hdone c c.2).2.1; omega,
        by have := (hdone c c.2).2.2.1; omega⟩⟩,
    by omega, by omega, fun a ha => hM₂ a ha,
    by rw [hfz beta (by decide) (by decide)]; exact e₁₃,
    by rw [hfz half (by decide) (by decide)]; exact e₁₄,
    by rw [hfz pst (by decide) (by decide)]; exact e₁₈,
    by rw [hfz jj (by decide) (by decide)]; exact e₆⟩

/-- **The kernel vector of a column on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 81 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {st : BareissState} {m n j k S f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hst : BareissStateAt w x.mem (x.regs (g pst)) st f)
    (hjj : x.regs (g jj) = j) (hm : st.table.numRows = m) (hn : st.table.numCols = n)
    (hjn : j < n) (hdet0 : st.pivotDet ≠ 0) (hrow : ∀ p ∈ st.pivotRows, p < m)
    (hk : st.pivotRows.length ≤ k) (hS : ∀ i < m, (st.table.entry i j).natAbs ≤ S)
    (hdetS : st.pivotDet.natAbs ≤ S) (hfit : Fits w (f + alloc n (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time n k (Nat.log 2 S + 1)) ∧
      y.regs (g res) = f ∧
      VecAbove w y.mem f (fun c : Fin n => IsoKer.entry st j c) f (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n (Nat.log 2 S + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pst) = x.regs (g pst) ∧
      y.regs (g jj) = j ∧ ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hst hjj hm hn hjn hdet0 hrow hk
      hS hdetS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IsoKerVecW

/-! ### The kernel basis from the final state -/

namespace IsoKerTailW

/-- The search column array (bank register `IsoPivSearchW.pcol`). -/
abbrev srPcol : Fin 98 := 0
/-- The number of pivots of the search (bank register `IsoPivSearchW.kk`). -/
abbrev srKk : Fin 98 := 1
/-- The searched column (bank register `IsoPivSearchW.cc`). -/
abbrev srCc : Fin 98 := 2
/-- The result of the search (bank register `IsoPivSearchW.fnd`). -/
abbrev srFnd : Fin 98 := 3
/-- The state of `IsoKerVecW` (bank register `IsoKerVecW.pst`). -/
abbrev kvPst : Fin 98 := 57
/-- The column of `IsoKerVecW` (bank register `IsoKerVecW.jj`). -/
abbrev kvJj : Fin 98 := 58
/-- The radix of `IsoKerVecW` (bank register `IsoKerVecW.beta`). -/
abbrev kvBeta : Fin 98 := 59
/-- The half width of `IsoKerVecW` (bank register `IsoKerVecW.half`). -/
abbrev kvHalf : Fin 98 := 60
/-- The frontier of `IsoKerVecW` (bank register `IsoKerVecW.frontier`). -/
abbrev kvFrontier : Fin 98 := 61
/-- The result of `IsoKerVecW` (bank register `IsoKerVecW.res`). -/
abbrev kvRes : Fin 98 := 62
/-- The address of the elimination state (preserved). -/
abbrev pst : Fin 98 := 81
/-- The radix (preserved). -/
abbrev beta : Fin 98 := 82
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 98 := 83
/-- The frontier. -/
abbrev frontier : Fin 98 := 84
/-- The result: the address of the list of kernel vectors, the initial frontier. -/
abbrev res : Fin 98 := 85
/-- Constant one. -/
abbrev one : Fin 98 := 86
/-- Constant two. -/
abbrev two : Fin 98 := 87
/-- The number of pivots. -/
abbrev kk : Fin 98 := 88
/-- The address of the pivot columns. -/
abbrev pcol : Fin 98 := 89
/-- The address of the table of the state. -/
abbrev tp : Fin 98 := 90
/-- The number of columns `n`. -/
abbrev nc : Fin 98 := 91
/-- Address scratch. -/
abbrev addr : Fin 98 := 92
/-- The next pointer cell of the list. -/
abbrev slot : Fin 98 := 93
/-- The number of kernel vectors written. -/
abbrev cnt : Fin 98 := 94
/-- The column `j`. -/
abbrev jj : Fin 98 := 95
/-- The index of the pivot pair of column `j`, or `k`. -/
abbrev fnd : Fin 98 := 96
/-- The address of the new kernel vector. -/
abbrev tmp : Fin 98 := 97

/-- Load the number of pivots, the pivot columns and the number of columns of the table. -/
def loadState : Code .standard 98 := ram[
  one ← #1; two ← #2;
  tp ← *pst; addr ← pst + two; kk ← *addr;
  addr ← addr + two; pcol ← *addr;
  addr ← tp + one; nc ← *addr ]

/-- The list at the frontier: the length cell (written last), `n`, and `n` pointer cells. -/
def header : Code .standard 98 := ram[
  res ← frontier; addr ← res + one; *addr ← nc; slot ← res + two; frontier ← slot + nc;
  cnt ← #0; jj ← #0 ]

/-- The pivot search of column `j`. -/
def search : Code .standard 98 := ram[
  srPcol ← pcol; srKk ← kk; srCc ← jj;
  ⟪IsoPivSearchW.program.rename (natBank (by norm_num))⟫;
  fnd ← srFnd ]

/-- The kernel vector of the non-pivot column `j` (`IsoKerVecW`), stored in the next cell. -/
def vecCall : Code .standard 98 := ram[
  kvPst ← pst; kvJj ← jj; kvBeta ← beta; kvHalf ← half; kvFrontier ← frontier;
  ⟪IsoKerVecW.program.rename (natBank (by norm_num))⟫;
  tmp ← kvRes; frontier ← kvFrontier;
  *slot ← tmp; slot ← slot + one; cnt ← cnt + one ]

/-- Column `j`: nothing for a pivot column, the kernel vector otherwise. -/
def colBody : Code .standard 98 := ram[
  ⟪search⟫;
  if fnd < kk then [ jj ← jj + one ] else [ ⟪vecCall⟫; jj ← jj + one ] ]

/-- **The kernel vectors** of the final state at `pst` (`computeNonPivotCols`, `buildKernelVec`):
one per non-pivot column, in increasing order. -/
def program : Code .standard 98 := ram[
  ⟪loadState⟫; ⟪header⟫; while jj < nc do [ ⟪colBody⟫ ]; *res ← cnt ]

/-- The instruction bound of a column. -/
def colTime (n K : ℕ) : ℕ := 7 * n + IsoKerVecW.time n n K + 24

/-- The instruction bound, for `n` columns. -/
def time (n K : ℕ) : ℕ := n * (colTime n K + 2) + 20

/-- The cells allocated at the frontier: the list and the vectors. -/
def alloc (n K : ℕ) : ℕ := 2 + n + n * IsoKerVecW.alloc n K

/-- The registers written by the loop over the columns. -/
def colRegs : List (Fin 98) := [addr, slot, cnt, jj, fnd, tmp, frontier]

/-- The registers at or above the bank, other than those of `colRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 98) : Prop :=
  ∀ q : Fin 98, 81 ≤ q.val → q ∉ colRegs → y.regs q = x₀.regs q

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 98} (hq : 81 ≤ q.val) :
    q ≠ srPcol ∧ q ≠ srKk ∧ q ≠ srCc ∧ q ≠ kvPst ∧ q ≠ kvJj ∧ q ≠ kvBeta ∧ q ≠ kvHalf ∧
      q ≠ kvFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The number of non-pivot columns below `j` is at most `j`. -/
theorem length_computeNonPivotCols_le (cols : List ℕ) (j : ℕ) :
    (computeNonPivotCols j cols).length ≤ j := by
  unfold computeNonPivotCols
  exact (List.length_filter_le _ _).trans (by simp)

/-- The invariant of the loop over the columns, for the list at `f`. -/
def Inv (w : ℕ) (st : BareissState) (n f E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 98) (jv : ℕ)
    (y : Data 98) : Prop :=
  Frozen x₀ y ∧ y.regs cnt = (computeNonPivotCols jv st.pivotCols).length ∧
    y.regs slot = f + 2 + (computeNonPivotCols jv st.pivotCols).length ∧
    f + 2 + n ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + n + jv * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem (f + 1) = n ∧
    ∀ i < (computeNonPivotCols jv st.pivotCols).length,
      VecAbove w y.mem (y.mem (f + 2 + i))
        (fun c : Fin n => IsoKer.entry st ((computeNonPivotCols jv st.pivotCols).getD i 0) c)
        (f + 2 + n) (y.regs frontier)

/-- **One column of the kernel basis.** -/
theorem col_step {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {m n f S q pC : ℕ} {M₀ : ℕ → ℕ}
    {x₀ : Data 98} (hst : BareissStateAt w M₀ q st f) (hpC : M₀ (q + 4) = pC)
    (hm : st.table.numRows = m) (hn : st.table.numCols = n) (hdet0 : st.pivotDet ≠ 0)
    (hrow : ∀ p ∈ st.pivotRows, p < m) (hkn : st.pivotRows.length ≤ n)
    (hS : ∀ i < m, ∀ j < n, (st.table.entry i j).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hx₀kk : x₀.regs kk = st.pivotRows.length) (hx₀pcol : x₀.regs pcol = pC)
    (hx₀pst : x₀.regs pst = q) (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2)
    (hfit : Fits w (f + 2 + n + n * IsoKerVecW.alloc n (Nat.log 2 S + 1)))
    (y : Data 98) (hy : Inv w st n f (IsoKerVecW.alloc n (Nat.log 2 S + 1)) M₀ x₀ (y.regs jj) y)
    (hj : y.regs jj < n) :
    ∃ z, ExecWithin w colBody y z (colTime n (Nat.log 2 S + 1)) ∧
      Inv w st n f (IsoKerVecW.alloc n (Nat.log 2 S + 1)) M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hcnt, hslot, hF₀, hF₁, hyM, hyn, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hcnt hslot hF₁ hdone ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀ hF₁ hdone
  have hq6 := hst.1
  have hlen := hst.2.2.2.2.1
  have hC : WordsAt M₀ pC st.pivotCols f := hpC ▸ hst.2.2.2.2.2.2.1
  have hCy : WordsAt y.mem pC st.pivotCols f := hC.mono_mem fun a ha => hyM a ha
  have hykk : y.regs kk = st.pivotRows.length := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hypcol : y.regs pcol = pC := (hfz pcol (by decide) (by decide)).trans hx₀pcol
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hlnp := length_computeNonPivotCols_le st.pivotCols jv
  have hct : colTime n (Nat.log 2 S + 1) = 7 * n + IsoKerVecW.time n n (Nat.log 2 S + 1) + 24 :=
    rfl
  have hstime : IsoPivSearchW.time st.pivotRows.length ≤ 7 * n + 5 := by
    unfold IsoPivSearchW.time; omega
  have hstep : (jv + 1) * IsoKerVecW.alloc n (Nat.log 2 S + 1) =
      jv * IsoKerVecW.alloc n (Nat.log 2 S + 1) + IsoKerVecW.alloc n (Nat.log 2 S + 1) :=
    Nat.succ_mul _ _
  have hle : (jv + 1) * IsoKerVecW.alloc n (Nat.log 2 S + 1) ≤
      n * IsoKerVecW.alloc n (Nat.log 2 S + 1) := Nat.mul_le_mul_right _ hj
  have hfF : Fits w (f + 1) := hfit.of_le (by omega)
  have hfj : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold colBody search
  wram_exec [hypcol, hykk, hjv]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IsoPivSearchW.exec (y₁.comap (natBank (k := 8) (n := 98) (by norm_num)))
    (cols := st.pivotCols) (c := jv) (k := st.pivotRows.length) (pC := pC) (f := f)
    (by show y₁.regs srKk = _; subst hy₁; wram_simp [hykk])
    (by show y₁.regs srCc = jv; subst hy₁; wram_simp [hjv])
    (by show y₁.regs srPcol = pC; subst hy₁; wram_simp [hypcol])
    (by show WordsAt y₁.mem pC st.pivotCols f; rw [em₁]; exact hCy) hlen hfF)
    renamed (natBank_injective _) with y₂ ⟨⟨hm₂, -, -, -, hcase⟩, hout₂⟩
  have hm₂' : y₂.mem = y.mem := by rw [← em₁]; exact hm₂
  have g₂ : ∀ q' : Fin 98, 8 ≤ q'.val → y₂.regs q' = y₁.regs q' := fun q' hq' =>
    hout₂ q' (natBank_ne _ hq')
  have hfnd₂ : y₂.regs srFnd = (y₂.comap (natBank (k := 8) (n := 98) (by norm_num))).regs
    IsoPivSearchW.fnd := rfl
  have k₂ : ∀ q' : Fin 98, 81 ≤ q'.val → y₂.regs q' = y.regs q' := fun q' hq' => by
    obtain ⟨b₁, b₂, b₃, -⟩ := bank_ne hq'
    rw [g₂ q' (by omega)]; subst hy₁; wram_simp
  rcases hcase with ⟨hf₁', hnone⟩ | ⟨hf₁', hcol, -⟩
  · -- a non-pivot column: the kernel vector
    have hnc : st.pivotCols.contains jv = false :=
      IsoKer.contains_eq_false_of_forall fun a ha => hnone a (by omega)
    have hsucc : computeNonPivotCols (jv + 1) st.pivotCols =
        computeNonPivotCols jv st.pivotCols ++ [jv] := by
      rw [IsoKer.computeNonPivotCols_succ, hnc]; rfl
    have hfnd : y₂.regs srFnd = st.pivotRows.length := by rw [hfnd₂]; exact hf₁'
    have k₂kk : y₂.regs kk = st.pivotRows.length := by rw [k₂ kk (by decide)]; exact hykk
    unfold vecCall
    wram_exec [hfnd, k₂kk]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y.mem := by subst hy₃; wram_simp [hm₂']
    have k₃ : ∀ q' : Fin 98, 81 ≤ q'.val → q' ≠ fnd → y₃.regs q' = y.regs q' := fun q' hq' h =>
      by
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := bank_ne hq'
      subst hy₃; wram_simp; exact k₂ q' hq'
    have hpst₃ : y₃.regs kvPst = q := by
      subst hy₃; wram_simp; rw [k₂ pst (by decide)]
      exact (hfz pst (by decide) (by decide)).trans hx₀pst
    have hjj₃ : y₃.regs kvJj = jv := by subst hy₃; wram_simp; rw [k₂ jj (by decide), hjv]
    have hst₃ : BareissStateAt w y₃.mem q st Fy :=
      (BareissStateAt.mono_mem hst fun a ha => by rw [em₃, hyM a ha]).mono (by omega)
    wram_call (IsoKerVecW.exec hw (y₃.comap (natBank (k := 81) (n := 98) (by norm_num)))
      (st := st) (m := m) (n := n) (j := jv) (k := n) (S := S) (f := Fy)
      (by show y₃.regs kvBeta = radix w; subst hy₃; wram_simp; rw [k₂ beta (by decide)]
          exact (hfz beta (by decide) (by decide)).trans hx₀beta)
      (by show y₃.regs kvHalf = w / 2; subst hy₃; wram_simp; rw [k₂ half (by decide)]
          exact (hfz half (by decide) (by decide)).trans hx₀half)
      (by show y₃.regs kvFrontier = Fy; subst hy₃; wram_simp; rw [k₂ frontier (by decide)]
          exact hFy)
      (by show BareissStateAt w y₃.mem (y₃.regs kvPst) st Fy; rw [hpst₃]; exact hst₃)
      hjj₃ hm hn hj hdet0 hrow hkn (fun i hi => hS i hi jv hj) hdetS
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hV₄, hlo₄, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
    have hr₄ : y₄.regs kvRes = Fy := hres₄
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs kvFrontier = F' := ⟨_, rfl⟩
    have hV₄' : VecAbove w y₄.mem Fy (fun c : Fin n => IsoKer.entry st jv c) Fy F₄ := hF₄ ▸ hV₄
    have hlo₄' : Fy ≤ F₄ := hF₄ ▸ hlo₄
    have hhi₄' : F₄ ≤ Fy + IsoKerVecW.alloc n (Nat.log 2 S + 1) := hF₄ ▸ hhi₄
    have hm₄ : ∀ a < Fy, y₄.mem a = y.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
    have g₄ : ∀ q' : Fin 98, 81 ≤ q'.val → y₄.regs q' = y₃.regs q' := fun q' hq' =>
      hout₄ q' (natBank_ne _ hq')
    have k₄slot : y₄.regs slot = f + 2 + (computeNonPivotCols jv st.pivotCols).length := by
      rw [g₄ slot (by decide), k₃ slot (by decide) (by decide), hslot]
    have k₄cnt : y₄.regs cnt = (computeNonPivotCols jv st.pivotCols).length := by
      rw [g₄ cnt (by decide), k₃ cnt (by decide) (by decide), hcnt]
    have k₄one : y₄.regs one = 1 := by rw [g₄ one (by decide), k₃ one (by decide) (by decide), hyone]
    have k₄jj : y₄.regs jj = jv := by rw [g₄ jj (by decide), k₃ jj (by decide) (by decide), hjv]
    have hfs : Fits w (f + 2 + (computeNonPivotCols jv st.pivotCols).length) :=
      hfit.of_le (by omega)
    have hfc : Fits w ((computeNonPivotCols jv st.pivotCols).length + 1) := hfit.of_le (by omega)
    wram_exec [hr₄, hF₄, k₄slot, k₄cnt, k₄one, k₄jj]
    refine ⟨⟨fun q' hq' hS' => ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, fun i hi => ?_⟩, ?_⟩
    · have hS'' := hS'
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS''
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS''
      wram_simp
      rw [g₄ q' hq', k₃ q' hq' b₅]
      exact hfz q' hq' hS'
    · wram_simp; rw [hsucc, List.length_append, List.length_singleton]
    · wram_simp; rw [hsucc, List.length_append, List.length_singleton]; omega
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; rw [hm₄ a (by omega), hyM a ha]
    · wram_simp; rw [hm₄ _ (by omega), hyn]
    · rw [hsucc] at hi ⊢
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · rw [List.getD_append _ _ _ _ hi']
        have hV := hdone i hi'
        have hcell : f + 2 + i < f + 2 + n := by omega
        wram_simp
        rw [hm₄ _ (by omega)]
        exact ((hV.mono_mem fun a ha => hm₄ a (by omega)).mono hlo₄').update_of_lt (by omega)
      · subst hi'
        rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
        simp only [List.getD_cons_zero]
        wram_simp
        exact (hV₄'.anti (by omega)).update_of_lt (by omega)
    · wram_simp
  · -- a pivot column: nothing
    have hc : st.pivotCols.contains jv = true :=
      IsoKer.contains_eq_true_of_getD (by omega) hcol
    have hsucc : computeNonPivotCols (jv + 1) st.pivotCols =
        computeNonPivotCols jv st.pivotCols := by
      rw [IsoKer.computeNonPivotCols_succ, hc]; simp
    obtain ⟨a₀, ha₀⟩ : ∃ a, y₂.regs srFnd = a := ⟨_, rfl⟩
    have ha₀' : a₀ < st.pivotRows.length := by rw [← ha₀, hfnd₂]; exact hf₁'
    have k₂kk : y₂.regs kk = st.pivotRows.length := by rw [k₂ kk (by decide)]; exact hykk
    have k₂jj : y₂.regs jj = jv := by rw [k₂ jj (by decide)]; exact hjv
    have k₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; exact hyone
    wram_exec [ha₀, k₂kk, k₂jj, ha₀', k₂one]
    refine ⟨⟨fun q' hq' hS' => ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, fun i hi => ?_⟩, ?_⟩
    · have hS'' := hS'
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS''
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS''
      wram_simp
      rw [k₂ q' hq']
      exact hfz q' hq' hS'
    · wram_simp; rw [hsucc, k₂ cnt (by decide), hcnt]
    · wram_simp; rw [hsucc, k₂ slot (by decide), hslot]
    · wram_simp; rw [k₂ frontier (by decide), hFy]; omega
    · wram_simp; rw [k₂ frontier (by decide), hFy]; omega
    · wram_simp; rw [hm₂', hyM a ha]
    · wram_simp; rw [hm₂', hyn]
    · rw [hsucc] at hi ⊢
      wram_simp
      rw [hm₂', k₂ frontier (by decide), hFy]
      exact hdone i hi
    · wram_simp

/-- The vectors of `tailVecs`, entrywise. -/
theorem tailVecs_get (st : BareissState) {n : ℕ} (hn : st.table.numCols = n) (i : ℕ)
    (hi : i < (IsoKer.tailVecs st n).length) :
    (IsoKer.tailVecs st n).get ⟨i, hi⟩ =
      fun c : Fin n => IsoKer.entry st ((computeNonPivotCols n st.pivotCols).getD i 0) c := by
  have hi' : i < (computeNonPivotCols n st.pivotCols).length := by
    simpa [IsoKer.tailVecs] using hi
  funext c
  simp only [IsoKer.tailVecs, List.get_eq_getElem, List.getElem_map]
  rw [List.getD_eq_getElem _ _ hi']
  exact IsoKer.buildKernelVec_getD st _ (by rw [hn]; exact c.2)

/-- **The kernel basis from a final state on the word RAM.** Let `st` be a state of the
elimination at `pst` below the frontier `f`, with an `m × n` table, a nonzero pivot determinant,
pivot rows below `m`, at most `n` pivots, and all entries and the pivot determinant bounded by `S`
in absolute value. With the radix in `beta` and `w / 2` in `half`, the program writes at `f` the
list `IsoKer.tailVecs st n` of the kernel vectors (one per non-pivot column, `VecListAt`), within
`time n K` instructions and `alloc n K` cells, `K = log₂ S + 1`. Memory below `f`, the radix,
`half` and `pst` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 98) {st : BareissState} {m n S f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hst : BareissStateAt w x.mem (x.regs pst) st f)
    (hm : st.table.numRows = m) (hn : st.table.numCols = n)
    (hdet0 : st.pivotDet ≠ 0) (hrow : ∀ p ∈ st.pivotRows, p < m) (hkn : st.pivotRows.length ≤ n)
    (hS : ∀ i < m, ∀ j < n, (st.table.entry i j).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hfit : Fits w (f + alloc n (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w program x y (time n (Nat.log 2 S + 1)) ∧
      y.regs res = f ∧ VecListAt w y.mem f (IsoKer.tailVecs st n).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n (Nat.log 2 S + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pst = x.regs pst := by
  obtain ⟨q, hq⟩ : ∃ q, x.regs pst = q := ⟨_, rfl⟩
  rw [hq] at hst ⊢
  have hst' := hst
  obtain ⟨hq6, hT, -, hk', hlen, -, hC, -⟩ := hst'
  obtain ⟨tA, htA⟩ : ∃ a, x.mem q = a := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ a, x.mem (q + 4) = a := ⟨_, rfl⟩
  rw [htA] at hT
  have hTn : x.mem (tA + 1) = n := by rw [hT.2.2.2.1, hn]
  have htA1 : tA + 1 < f := by have := hT.2.1; omega
  have hkq : x.mem (q + 2) = st.pivotRows.length := hk'
  have r₄ : x.mem (q + 2 + 2) = pC := hpC
  have hal : alloc n (Nat.log 2 S + 1) = 2 + n + n * IsoKerVecW.alloc n (Nat.log 2 S + 1) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfq₂ : Fits w (q + 2) := hfit.of_le (by omega)
  have hfq₄ : Fits w (q + 2 + 2) := hfit.of_le (by omega)
  have hft₁ : Fits w (tA + 1) := hfit.of_le (by omega)
  have hff₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hff₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hff₃ : Fits w (f + 2 + n) := hfit.of_le (by omega)
  unfold program loadState header
  wram_exec [hq, htA, hkq, r₄, hTn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have hx₀n : x₀.mem (f + 1) = n := by subst hx₀; wram_simp
  have e : x₀.regs kk = st.pivotRows.length ∧ x₀.regs pcol = pC ∧ x₀.regs pst = q ∧
      x₀.regs one = 1 ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧ x₀.regs nc = n ∧
      x₀.regs jj = 0 ∧ x₀.regs cnt = 0 ∧ x₀.regs slot = f + 2 ∧
      x₀.regs frontier = f + 2 + n ∧ x₀.regs res = f := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hq, htA, hkq, r₄, hTn, hf, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have hI : Inv w st n f (IsoKerVecW.alloc n (Nat.log 2 S + 1)) x.mem x₀ (x₀.regs jj) x₀ := by
    rw [e₈]
    refine ⟨fun _ _ _ => rfl, by rw [e₉]; rfl, by rw [e₁₀]; rfl, by rw [e₁₁], by rw [e₁₁]; omega,
      em₀, hx₀n, fun i hi => absurd hi (by simp [computeNonPivotCols])⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := nc) (N := n)
    (T := colTime n (Nat.log 2 S + 1)) (body := colBody)
    (fun j y => Inv w st n f (IsoKerVecW.alloc n (Nat.log 2 S + 1)) x.mem x₀ j y)
    (fun y hy => (hy.1 nc (by decide) (by decide)).trans e₇)
    (fun y hy hj => col_step hw hst hpC hm hn hdet0 hrow hkn hS hdetS e₁ e₂ e₃ e₄ e₅ e₆
      (hfit.of_le (by omega)) y hy hj)
    (by rw [e₈]; omega) hI
  rw [e₈, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hfz, hcnt, hslot, hF₁, hF₂, hM₂, hn₂, hdone⟩ := hI₂
  have hres₂ : y₂.regs res = f := (hfz res (by decide) (by decide)).trans e₁₂
  have hlnp := length_computeNonPivotCols_le st.pivotCols n
  have hT : n * (colTime n (Nat.log 2 S + 1) + 2) + 2 + 16 + 1 ≤ time n (Nat.log 2 S + 1) := by
    unfold time; omega
  have hle : n * IsoKerVecW.alloc n (Nat.log 2 S + 1) ≤ n * IsoKerVecW.alloc n (Nat.log 2 S + 1) :=
    le_rfl
  wram_exec [hres₂, hcnt]
  refine ⟨by wram_simp [hres₂], ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp; rw [(hfz beta (by decide) (by decide)), e₅],
    by wram_simp; rw [(hfz half (by decide) (by decide)), e₆],
    by wram_simp; rw [(hfz pst (by decide) (by decide)), e₃]⟩
  · have hlenT : (IsoKer.tailVecs st n).length = (computeNonPivotCols n st.pivotCols).length := by
      simp [IsoKer.tailVecs]
    refine ⟨by wram_simp; rw [hlenT]; omega, by wram_simp; rw [hlenT], by wram_simp; exact hn₂,
      fun i => ?_⟩
    have hi : (i : ℕ) < (computeNonPivotCols n st.pivotCols).length := lt_of_lt_of_eq i.2 hlenT
    have hV := hdone i hi
    rw [tailVecs_get st hn i i.2]
    wram_simp
    exact (hV.update_of_lt (by omega)).2.1
  · wram_simp; exact hM₂ a ha

/-- **The kernel basis from a final state on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 98 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {st : BareissState} {m n S f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hst : BareissStateAt w x.mem (x.regs (g pst)) st f)
    (hm : st.table.numRows = m) (hn : st.table.numCols = n)
    (hdet0 : st.pivotDet ≠ 0) (hrow : ∀ p ∈ st.pivotRows, p < m) (hkn : st.pivotRows.length ≤ n)
    (hS : ∀ i < m, ∀ j < n, (st.table.entry i j).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hfit : Fits w (f + alloc n (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time n (Nat.log 2 S + 1)) ∧
      y.regs (g res) = f ∧
      VecListAt w y.mem f (IsoKer.tailVecs st n).get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n (Nat.log 2 S + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pst) = x.regs (g pst) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hst hm hn hdet0 hrow hkn hS
      hdetS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end IsoKerTailW

/-! ### Level F: the state of the full elimination -/

namespace IsoKer

/-- The final state of Bareiss–Jordan elimination over all columns of the cleared table of `M`
(the state behind `rationalElim M`, `ratRank M` and `ratKernelBasis M`). -/
def elimState (M : RatTable) : BareissState := bareissElimCols (clearDenoms M) M.numCols

/-- The bit-length parameter of the elimination of an `m × n` table with numerators and
denominators at most `2 ^ b`. -/
def elimK (m n b : ℕ) : ℕ := Nat.log 2 (stageEntryBound m n (2 ^ ((n + 1) * b))) + 1

/-- The invariant of the full elimination. -/
theorem elimState_inv (M : RatTable) :
    BareissInv (clearDenoms M) M.numCols (elimState M) :=
  bareissElimCols_inv (clearDenoms_wellFormed M) (le_refl _)

/-- `ratRank` is the number of pivots of the final state. -/
theorem ratRank_eq (M : RatTable) : ratRank M = (elimState M).pivotRows.length := rfl

/-- The kernel vectors through the final state. -/
theorem vecs_eq (M : RatTable) : vecs M = tailVecs (elimState M) M.numCols := vecs_eq_tailVecs M

/-- The cleared table is bounded by `2 ^ ((n + 1) b)`. -/
theorem clearDenoms_bound (M : RatTable) {b : ℕ}
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b) :
    ∀ i : Fin (clearDenoms M).numRows, ∀ j : Fin (clearDenoms M).numCols,
      |(clearDenoms M).toMatrix i j| ≤ ((2 ^ ((M.numCols + 1) * b) : ℕ) : ℤ) :=
  clearDenoms_abs_le M fun i j => hb i i.2 j j.2

/-- The facts on the final state used by the kernel tail. -/
theorem elimState_facts (M : RatTable) {b : ℕ}
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b) :
    (elimState M).table.numRows = M.numRows ∧ (elimState M).table.numCols = M.numCols ∧
      (elimState M).pivotDet ≠ 0 ∧ (∀ p ∈ (elimState M).pivotRows, p < M.numRows) ∧
      (elimState M).pivotRows.length ≤ M.numCols ∧
      (∀ i < M.numRows, ∀ j < M.numCols, ((elimState M).table.entry i j).natAbs ≤
        stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b))) ∧
      (elimState M).pivotDet.natAbs ≤
        stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b)) := by
  have hinv := elimState_inv M
  have hB := clearDenoms_bound M hb
  refine ⟨hinv.dims.1, hinv.dims.2, hinv.pivotDet_ne_zero, hinv.row_lt,
    (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _),
    fun i hi j hj => natAbs_entry_le hinv hB hi hj, natAbs_pivotDet_le hinv hB⟩

end IsoKer

/-! ### The elimination front -/

namespace IsoElimW

/-- The rational table of `ClearDenomsW` (bank register `ClearDenomsW.pm`). -/
abbrev cdPm : Fin 120 := 36
/-- The radix of `ClearDenomsW` (bank register `ClearDenomsW.beta`). -/
abbrev cdBeta : Fin 120 := 37
/-- The half width of `ClearDenomsW` (bank register `ClearDenomsW.half`). -/
abbrev cdHalf : Fin 120 := 38
/-- The frontier of `ClearDenomsW` (bank register `ClearDenomsW.frontier`). -/
abbrev cdFrontier : Fin 120 := 39
/-- The result of `ClearDenomsW` (bank register `ClearDenomsW.res`). -/
abbrev cdRes : Fin 120 := 40
/-- The integer table of `BareissElimColsW` (bank register `BareissElimColsW.ptab`). -/
abbrev bePtab : Fin 120 := 95
/-- The number of columns to eliminate (bank register `BareissElimColsW.lim`). -/
abbrev beLim : Fin 120 := 96
/-- The radix of `BareissElimColsW` (bank register `BareissElimColsW.beta`). -/
abbrev beBeta : Fin 120 := 97
/-- The half width of `BareissElimColsW` (bank register `BareissElimColsW.half`). -/
abbrev beHalf : Fin 120 := 98
/-- The frontier of `BareissElimColsW` (bank register `BareissElimColsW.frontier`). -/
abbrev beFrontier : Fin 120 := 99
/-- The final state of `BareissElimColsW` (bank register `BareissElimColsW.res`). -/
abbrev beRes : Fin 120 := 100
/-- The address of the rational table (preserved). -/
abbrev pm : Fin 120 := 111
/-- The radix (preserved). -/
abbrev beta : Fin 120 := 112
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 120 := 113
/-- The frontier. -/
abbrev frontier : Fin 120 := 114
/-- The result: the address of the final state of the elimination. -/
abbrev res : Fin 120 := 115
/-- The address of the integer table. -/
abbrev tint : Fin 120 := 116
/-- Constant one. -/
abbrev one : Fin 120 := 117
/-- Address scratch. -/
abbrev addr : Fin 120 := 118
/-- The number of columns. -/
abbrev ncols : Fin 120 := 119

/-- **The full elimination** of a rational table: its denominators cleared (`ClearDenomsW`), then
Bareiss–Jordan elimination over all its columns (`BareissElimColsW`), both in the bank
`0, …, 110`. -/
def program : Code .standard 120 := ram[
  cdPm ← pm; cdBeta ← beta; cdHalf ← half; cdFrontier ← frontier;
  ⟪ClearDenomsW.program.rename (natBank (by norm_num))⟫;
  tint ← cdRes; frontier ← cdFrontier;
  one ← #1; addr ← pm + one; ncols ← *addr;
  bePtab ← tint; beLim ← ncols; beBeta ← beta; beHalf ← half; beFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  res ← beRes; frontier ← beFrontier ]

/-- The instruction bound, for an `m × n` table with numerators and denominators at most
`2 ^ b`. -/
def time (m n b : ℕ) : ℕ :=
  ClearDenomsW.time m n b + BareissElimColsW.time m n n (IsoKer.elimK m n b) + 20

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ :=
  ClearDenomsW.alloc m n b + BareissElimColsW.alloc m n n (IsoKer.elimK m n b)

/-- **The full elimination on the word RAM.** For a rational table `M` at `pm` below the frontier
`f` with numerators and denominators at most `2 ^ b`, the radix in `beta` and `w / 2` in `half`,
the program leaves in `res` the address of the final state `IsoKer.elimState M` of Bareiss–Jordan
elimination over all columns of `clearDenoms M`, within `time m n b` instructions and
`alloc m n b` cells. Memory below `f`, the radix, `half` and `pm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {M : RatTable} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : RatTableAt w x.mem (x.regs pm) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w program x y (time M.numRows M.numCols b) ∧
      BareissStateAt w y.mem (y.regs res) (IsoKer.elimState M) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  have hB := IsoKer.clearDenoms_bound M hb
  have hcn : x.mem (pM + 1) = M.numCols := hM.2.2.2.1
  have hpM1 : pM + 1 < f := hM.lt
  have eT : BareissElimColsW.time (clearDenoms M).numRows (clearDenoms M).numCols M.numCols
      (Nat.log 2 (stageEntryBound (clearDenoms M).numRows (clearDenoms M).numCols
        (2 ^ ((M.numCols + 1) * b))) + 1) =
      BareissElimColsW.time M.numRows M.numCols M.numCols (IsoKer.elimK M.numRows M.numCols b) :=
    rfl
  have eA : BareissElimColsW.alloc (clearDenoms M).numRows (clearDenoms M).numCols M.numCols
      (Nat.log 2 (stageEntryBound (clearDenoms M).numRows (clearDenoms M).numCols
        (2 ^ ((M.numCols + 1) * b))) + 1) =
      BareissElimColsW.alloc M.numRows M.numCols M.numCols (IsoKer.elimK M.numRows M.numCols b) :=
    rfl
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfA : Fits w (pM + 1) := hfit.of_le (by omega)
  unfold program
  -- clearing the denominators
  wram_exec [hpM, hbeta, hhalf, hf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x.mem := by subst hx₂; rfl
  wram_call (ClearDenomsW.exec hw (x₂.comap (natBank (k := 58) (n := 120) (by norm_num)))
    (M := M) (b := b) (f := f)
    (by show x₂.regs cdBeta = radix w; subst hx₂; wram_simp [hbeta])
    (by show x₂.regs cdHalf = w / 2; subst hx₂; wram_simp [hhalf])
    (by show x₂.regs cdFrontier = f; subst hx₂; wram_simp [hf])
    (by show RatTableAt w x₂.mem (x₂.regs cdPm) _ f; rw [em₂]; subst hx₂; wram_simp [hpM]
        exact hM)
    hb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hT₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs cdRes = f := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs cdFrontier = F := ⟨_, rfl⟩
  have hT₂' : IntTableAt w y₂.mem f (clearDenoms M) F₂ := hF₂ ▸ hT₂
  have hlo₂' : f ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ f + ClearDenomsW.alloc M.numRows M.numCols b := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 120, 111 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hx₂; wram_simp [hbeta]
  have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hx₂; wram_simp [hhalf]
  have k₂a : y₂.regs pm = pM := by rw [g₂ pm (by decide)]; subst hx₂; wram_simp [hpM]
  have k₂n : y₂.mem (pM + 1) = M.numCols := by rw [hm₂ _ hpM1, hcn]
  -- the elimination
  wram_exec [hr₂, hF₂, k₂β, k₂h, k₂a, k₂n]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (BareissElimColsW.exec hw (x₃.comap (natBank (k := 111) (n := 120) (by norm_num)))
    (T := clearDenoms M) (colLimit := M.numCols) (B := 2 ^ ((M.numCols + 1) * b)) (f := F₂)
    (le_refl _) hB
    (by show x₃.regs beBeta = radix w; subst hx₃; wram_simp [k₂β])
    (by show x₃.regs beHalf = w / 2; subst hx₃; wram_simp [k₂h])
    (by show x₃.regs beFrontier = F₂; subst hx₃; wram_simp [hF₂])
    (by show x₃.regs beLim = M.numCols; subst hx₃; wram_simp [k₂n])
    (by show IntTableAt w x₃.mem (x₃.regs bePtab) _ F₂; rw [em₃]; subst hx₃; wram_simp [hr₂]
        exact hT₂')
    (by rw [eA]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hst₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨Q₃, hQ₃⟩ : ∃ q, y₃.regs beRes = q := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs beFrontier = F := ⟨_, rfl⟩
  have hst₃' : BareissStateAt w y₃.mem Q₃ (IsoKer.elimState M) F₃ := hQ₃ ▸ hF₃ ▸ hst₃
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + BareissElimColsW.alloc M.numRows M.numCols M.numCols
      (IsoKer.elimK M.numRows M.numCols b) := by rw [← eA]; exact hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 120, 111 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ (by omega))
  have k₃β : y₃.regs beta = radix w := by rw [g₃ beta (by decide)]; subst hx₃; wram_simp [k₂β]
  have k₃h : y₃.regs half = w / 2 := by rw [g₃ half (by decide)]; subst hx₃; wram_simp [k₂h]
  have k₃a : y₃.regs pm = pM := by rw [g₃ pm (by decide)]; subst hx₃; wram_simp [k₂a]
  have htB : BareissElimColsW.time (clearDenoms M).numRows (clearDenoms M).numCols M.numCols
      (Nat.log 2 (stageEntryBound (clearDenoms M).numRows (clearDenoms M).numCols
        (2 ^ ((M.numCols + 1) * b))) + 1) =
      BareissElimColsW.time M.numRows M.numCols M.numCols (IsoKer.elimK M.numRows M.numCols b) :=
    eT
  wram_exec [hQ₃, hF₃]
  refine ⟨by wram_simp; exact hst₃', by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, by wram_simp [k₃β], by wram_simp [k₃h], by wram_simp [k₃a]⟩
  wram_simp
  rw [hm₃ a (by omega), hm₂ a ha]

/-- **The full elimination on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 120 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : RatTable} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hM : RatTableAt w x.mem (x.regs (g pm)) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M.numRows M.numCols b) ∧
      BareissStateAt w y.mem (y.regs (g res)) (IsoKer.elimState M) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end IsoElimW

/-! ### The kernel basis of a rational table -/

namespace IsoKerW

/-- The table of `IsoElimW` (bank register `IsoElimW.pm`). -/
abbrev elPm : Fin 126 := 111
/-- The radix of `IsoElimW` (bank register `IsoElimW.beta`). -/
abbrev elBeta : Fin 126 := 112
/-- The half width of `IsoElimW` (bank register `IsoElimW.half`). -/
abbrev elHalf : Fin 126 := 113
/-- The frontier of `IsoElimW` (bank register `IsoElimW.frontier`). -/
abbrev elFrontier : Fin 126 := 114
/-- The state of `IsoElimW` (bank register `IsoElimW.res`). -/
abbrev elRes : Fin 126 := 115
/-- The state of `IsoKerTailW` (bank register `IsoKerTailW.pst`). -/
abbrev tlPst : Fin 126 := 81
/-- The radix of `IsoKerTailW` (bank register `IsoKerTailW.beta`). -/
abbrev tlBeta : Fin 126 := 82
/-- The half width of `IsoKerTailW` (bank register `IsoKerTailW.half`). -/
abbrev tlHalf : Fin 126 := 83
/-- The frontier of `IsoKerTailW` (bank register `IsoKerTailW.frontier`). -/
abbrev tlFrontier : Fin 126 := 84
/-- The result of `IsoKerTailW` (bank register `IsoKerTailW.res`). -/
abbrev tlRes : Fin 126 := 85
/-- The address of the rational table (preserved). -/
abbrev pm : Fin 126 := 120
/-- The radix (preserved). -/
abbrev beta : Fin 126 := 121
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 126 := 122
/-- The frontier. -/
abbrev frontier : Fin 126 := 123
/-- The result: the address of the list of kernel vectors. -/
abbrev res : Fin 126 := 124
/-- The address of the final state of the elimination. -/
abbrev qst : Fin 126 := 125

/-- **The kernel basis** of a rational table (`ratKernelBasis`, `kerOfFn`): the full elimination
(`IsoElimW`), then the kernel vectors of the final state (`IsoKerTailW`), in the bank
`0, …, 119`. -/
def program : Code .standard 126 := ram[
  elPm ← pm; elBeta ← beta; elHalf ← half; elFrontier ← frontier;
  ⟪IsoElimW.program.rename (natBank (by norm_num))⟫;
  qst ← elRes; frontier ← elFrontier;
  tlPst ← qst; tlBeta ← beta; tlHalf ← half; tlFrontier ← frontier;
  ⟪IsoKerTailW.program.rename (natBank (by norm_num))⟫;
  res ← tlRes; frontier ← tlFrontier ]

/-- The instruction bound, for an `m × n` table with numerators and denominators at most
`2 ^ b`. -/
def time (m n b : ℕ) : ℕ :=
  IsoElimW.time m n b + IsoKerTailW.time n (IsoKer.elimK m n b) + 20

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ :=
  IsoElimW.alloc m n b + IsoKerTailW.alloc n (IsoKer.elimK m n b)

/-- **The kernel basis of a rational table on the word RAM.** For a rational table `M` at `pm`
below the frontier `f` with numerators and denominators at most `2 ^ b`, the radix in `beta` and
`w / 2` in `half`, the program writes the list `IsoKer.vecs M` of the kernel vectors of
`rationalElim M` (`VecListAt`; `kerOfFn r c f = IsoKer.vecs` of the table of `f`) at the address in
`res`, at or above `f`, within `time m n b` instructions and `alloc m n b` cells. Memory below `f`,
the radix, `half` and `pm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 126) {M : RatTable} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : RatTableAt w x.mem (x.regs pm) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w program x y (time M.numRows M.numCols b) ∧
      f ≤ y.regs res ∧ VecListAt w y.mem (y.regs res) (IsoKer.vecs M).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  obtain ⟨hR, hC, hdet0, hrow, hkn, hS, hdetS⟩ := IsoKer.elimState_facts M hb
  have hK : Nat.log 2 (stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b))) + 1 =
      IsoKer.elimK M.numRows M.numCols b := rfl
  unfold alloc at hfit ⊢
  unfold time
  unfold program
  wram_exec [hpM, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoElimW.exec hw (x₁.comap (natBank (k := 120) (n := 126) (by norm_num)))
    (M := M) (b := b) (f := f)
    (by show x₁.regs elBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs elHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs elFrontier = f; subst hx₁; wram_simp [hf])
    (by show RatTableAt w x₁.mem (x₁.regs elPm) _ f; rw [em₁]; subst hx₁; wram_simp [hpM]
        exact hM)
    hb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₁.regs elRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs elFrontier = F := ⟨_, rfl⟩
  have hst₁' : BareissStateAt w y₁.mem Q (IsoKer.elimState M) F₁ := hQ ▸ hF₁ ▸ hst₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + IsoElimW.alloc M.numRows M.numCols b := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 126, 120 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁β : y₁.regs beta = radix w := by rw [g₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by rw [g₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have k₁a : y₁.regs pm = pM := by rw [g₁ pm (by decide)]; subst hx₁; wram_simp [hpM]
  wram_exec [hQ, hF₁, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoKerTailW.exec hw (x₂.comap (natBank (k := 98) (n := 126) (by norm_num)))
    (st := IsoKer.elimState M) (m := M.numRows) (n := M.numCols)
    (S := stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b))) (f := F₁)
    (by show x₂.regs tlBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs tlHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs tlFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show BareissStateAt w x₂.mem (x₂.regs tlPst) _ F₁; rw [em₂]; subst hx₂; wram_simp [hQ]
        exact hst₁')
    hR hC hdet0 hrow hkn hS hdetS (by rw [hK]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs tlRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs tlFrontier = F := ⟨_, rfl⟩
  have hV₂' : VecListAt w y₂.mem F₁ (IsoKer.vecs M).get F₂ := by
    rw [IsoKer.vecs_eq]; exact hF₂ ▸ hV₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoKerTailW.alloc M.numCols (IsoKer.elimK M.numRows M.numCols b) := by
    rw [← hK]; exact hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 126, 98 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hx₂; wram_simp [k₁h]
  have k₂a : y₂.regs pm = pM := by rw [g₂ pm (by decide)]; subst hx₂; wram_simp [k₁a]
  have htT : IsoKerTailW.time M.numCols
      (Nat.log 2 (stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b))) + 1) =
      IsoKerTailW.time M.numCols (IsoKer.elimK M.numRows M.numCols b) := rfl
  wram_exec [hr₂, hF₂]
  refine ⟨by wram_simp; omega, by wram_simp; exact hV₂', by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, by wram_simp [k₂β], by wram_simp [k₂h],
    by wram_simp [k₂a]⟩
  wram_simp
  rw [hm₂ a (by omega), hm₁ a ha]

/-- **The kernel basis of a rational table on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 126 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : RatTable} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hM : RatTableAt w x.mem (x.regs (g pm)) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M.numRows M.numCols b) ∧
      f ≤ y.regs (g res) ∧
      VecListAt w y.mem (y.regs (g res)) (IsoKer.vecs M).get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end IsoKerW

/-! ### The rank of a rational table -/

namespace IsoRankW

/-- The table of `IsoElimW` (bank register `IsoElimW.pm`). -/
abbrev elPm : Fin 128 := 111
/-- The radix of `IsoElimW` (bank register `IsoElimW.beta`). -/
abbrev elBeta : Fin 128 := 112
/-- The half width of `IsoElimW` (bank register `IsoElimW.half`). -/
abbrev elHalf : Fin 128 := 113
/-- The frontier of `IsoElimW` (bank register `IsoElimW.frontier`). -/
abbrev elFrontier : Fin 128 := 114
/-- The state of `IsoElimW` (bank register `IsoElimW.res`). -/
abbrev elRes : Fin 128 := 115
/-- The address of the rational table (preserved). -/
abbrev pm : Fin 128 := 120
/-- The radix (preserved). -/
abbrev beta : Fin 128 := 121
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 128 := 122
/-- The frontier. -/
abbrev frontier : Fin 128 := 123
/-- The result: the rank. -/
abbrev rk : Fin 128 := 124
/-- The address of the final state of the elimination. -/
abbrev qst : Fin 128 := 125
/-- Address scratch. -/
abbrev addr : Fin 128 := 126
/-- Constant two. -/
abbrev two : Fin 128 := 127

/-- **The rank** of a rational table (`ratRank`): the full elimination (`IsoElimW`, in the bank
`0, …, 119`), then the number of pivots of the final state. -/
def program : Code .standard 128 := ram[
  elPm ← pm; elBeta ← beta; elHalf ← half; elFrontier ← frontier;
  ⟪IsoElimW.program.rename (natBank (by norm_num))⟫;
  qst ← elRes; frontier ← elFrontier;
  two ← #2; addr ← qst + two; rk ← *addr ]

/-- The instruction bound, for an `m × n` table with numerators and denominators at most
`2 ^ b`. -/
def time (m n b : ℕ) : ℕ := IsoElimW.time m n b + 10

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ := IsoElimW.alloc m n b

/-- **The rank of a rational table on the word RAM.** For a rational table `M` at `pm` below the
frontier `f` with numerators and denominators at most `2 ^ b`, the radix in `beta` and `w / 2` in
`half`, the program leaves `ratRank M` in `rk`, within `time m n b` instructions and `alloc m n b`
cells. Memory below `f`, the radix, `half` and `pm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {M : RatTable} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : RatTableAt w x.mem (x.regs pm) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w program x y (time M.numRows M.numCols b) ∧ y.regs rk = ratRank M ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  unfold alloc at hfit ⊢
  unfold time
  unfold program
  wram_exec [hpM, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoElimW.exec hw (x₁.comap (natBank (k := 120) (n := 128) (by norm_num)))
    (M := M) (b := b) (f := f)
    (by show x₁.regs elBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs elHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs elFrontier = f; subst hx₁; wram_simp [hf])
    (by show RatTableAt w x₁.mem (x₁.regs elPm) _ f; rw [em₁]; subst hx₁; wram_simp [hpM]
        exact hM)
    hb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₁.regs elRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs elFrontier = F := ⟨_, rfl⟩
  have hst₁' : BareissStateAt w y₁.mem Q (IsoKer.elimState M) F₁ := hQ ▸ hF₁ ▸ hst₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + IsoElimW.alloc M.numRows M.numCols b := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 128, 120 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁β : y₁.regs beta = radix w := by rw [g₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by rw [g₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have k₁a : y₁.regs pm = pM := by rw [g₁ pm (by decide)]; subst hx₁; wram_simp [hpM]
  have hk : y₁.mem (Q + 2) = (IsoKer.elimState M).pivotRows.length := hst₁'.2.2.2.1
  have hQ6 : Q + 6 ≤ F₁ := hst₁'.1
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfQ : Fits w (Q + 2) := hfit.of_le (by omega)
  wram_exec [hQ, hF₁, hk]
  refine ⟨by wram_simp [IsoKer.ratRank_eq], by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hm₁ a ha, by wram_simp [k₁β], by wram_simp [k₁h],
    by wram_simp [k₁a]⟩

/-- **The rank of a rational table on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 128 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : RatTable} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hM : RatTableAt w x.mem (x.regs (g pm)) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M.numRows M.numCols b) ∧
      y.regs (g rk) = ratRank M ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end IsoRankW

end SingleExponentialLIP.WordRAM
