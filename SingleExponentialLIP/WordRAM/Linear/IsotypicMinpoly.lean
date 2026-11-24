import SingleExponentialLIP.WordRAM.Linear.IsotypicCenter
import SingleExponentialLIP.WordRAM.Groups.CosetRelGL

/-!
# The minimal polynomial of Lemma 15 on the word RAM

Lemma 15 of the paper (*isotypic summands*) computes minimal polynomials of central elements. At
Level F (`Algorithm/Isotypic.lean`) the minimal polynomial of `z : Mat d` is read off the first
linear dependence among `1, z, z², …`: `powSolve z k` solves `Σ_{i<k} xᵢ zⁱ = z^k` with
cslib-frontier's `ratSolve` (flattened coordinates), `minpolyDeg z` is the first `k ≤ d` where it
succeeds, and `minpolyCoeffs z = (-x) ++ [1]` for the solution `x`. This file implements them on
the word RAM, refining Level F exactly. No numbered statement of the paper is proved here.

## Level F

* `IsoMinpoly.powSolve_eq`, `powSolve_sys`: `powSolve z k` is `ratSolve` on the column table of
  the flattened powers `z^0, …, z^{k-1}` (`cosetColTable`, `IsoMinpoly.sys`) and the right-hand
  side `z^k` (by definition).
* `IsoMinpoly.minpolyDeg_le`, `powSolve_eq_none_of_lt`, `exists_powSolve_minpolyDeg`,
  `minpolyDeg_eq_of_some`, `lt_minpolyDeg_of_none`, `minpolyCoeffs_eq`, `minpolyCoeffs_getD`:
  the structure of `minpolyDeg` and `minpolyCoeffs` (from `minpolyDeg_spec`).
* `IsoMinpoly.isWord_pow`: `z^i` is a word of length `i` in `[z]`, so `IsoAlg` bounds its heights.
* `IsoMinpoly.sol_bound`: the solutions of the systems up to `d` have numerators and
  denominators at most `relSolBound (d²) d b` (`ratSolve_entry_bounds`).

## Programs

* `IsoAppendW.exec_snoc`: the append routine on lists given as functions (`Fin.snoc`).
* `IsoMinpolyW`: the candidates `k = 0, 1, …` (`ColTableW`, `RatSolveW`; on failure
  `IsoAppendW` and `IsoMatMulW` for the next power) until the first solution, then the vector
  `(-x) ++ [1]` (`RatNeg` and a fresh `1`). `IsoMinpolyW.exec` leaves `minpolyDeg z` in `deg` and
  the vector of `minpolyCoeffs z` in `res`; `exec_scaled` for `IsoAlg.Scaled z D N`;
  `exec_rename`.

## Costs

`IsoMinpolyW.time d b = IsoIdW.time d + (d + 1) (bodyTime d b + 2) + d (RatNeg.time (solBits d b)
+ 14) + 70` and `IsoMinpolyW.alloc d b = IsoIdW.alloc d + 2 + (d + 1) bodyAlloc d b + (d + 2 +
d RatNeg.alloc (solBits d b) + 5)`, where a candidate costs at most the `k = d` costs of
`ColTableW`, `RatSolveW` (with `K = relK (d²) d b`), `IsoAppendW` and `IsoMatMulW` (entries of
at most `2 (b + 1)` bits and digits), and `solBits d b = 2 (log₂ (relSolBound (d²) d b) + 2)`
bounds the digits of the solution (`IsoComm.ratBits_le_of_le`). The monotonicity of the
`RatSolveW` costs in the number of unknowns is proved here (`IsoMono.ratSolve_time_le`, …)
rather than imported from `CostMono`, to keep the imports of this module low (`CostMono` imports
the shell modules).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm.Isotypic

/-! ### Level F: powers and minimal polynomials -/

namespace IsoMinpoly

variable {d : ℕ}

/-- **`powSolve` through the column table of the powers** (by definition). -/
theorem powSolve_eq (z : Mat d) (k : ℕ) :
    powSolve z k = (ratSolve ⟨Algorithm.cosetColTable
      (fun i : Fin k => flatEquiv d (z ^ (i : ℕ))), List.ofFn (flatEquiv d (z ^ k))⟩).solution :=
  rfl

/-- Appending `z^k` to the powers below `k`. -/
theorem snoc_pows (z : Mat d) (k : ℕ) :
    Fin.snoc (α := fun _ => Fin (d * d) → ℚ) (fun i : Fin k => flatEquiv d (z ^ (i : ℕ)))
      (flatEquiv d (z ^ k)) = fun i : Fin (k + 1) => flatEquiv d (z ^ (i : ℕ)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

/-- `z^i` is a word of length `i` in `[z]`. -/
theorem isWord_pow (z : Mat d) (i : ℕ) : IsoAlg.IsWord [z] i (z ^ i) :=
  ⟨List.replicate i z, by simp, fun g hg => by
    rw [List.eq_of_mem_replicate hg]; exact List.mem_singleton_self z, by
    simp [List.prod_replicate]⟩

/-- `minpolyDeg z ≤ d`. -/
theorem minpolyDeg_le (z : Mat d) : minpolyDeg z ≤ d := by
  unfold minpolyDeg
  rcases h : (List.range (d + 1)).find? (fun k => (powSolve z k).isSome) with _ | k
  · rfl
  · have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

/-- Below the degree of the minimal polynomial, the system has no solution. -/
theorem powSolve_eq_none_of_lt (z : Mat d) {k : ℕ} (hk : k < minpolyDeg z) :
    powSolve z k = none := by
  have := (minpolyDeg_spec z).2 k hk
  simpa using this

/-- At the degree of the minimal polynomial, the system has a solution of that length. -/
theorem exists_powSolve_minpolyDeg (z : Mat d) :
    ∃ x, powSolve z (minpolyDeg z) = some x ∧ x.length = minpolyDeg z := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (minpolyDeg_spec z).1
  exact ⟨x, hx, (sum_powSolve hx).1⟩

/-- The coefficients of the minimal polynomial from the solution. -/
theorem minpolyCoeffs_eq (z : Mat d) {x : List ℚ} (hx : powSolve z (minpolyDeg z) = some x) :
    minpolyCoeffs z = x.map (fun q => -q) ++ [1] := by
  rw [minpolyCoeffs, hx]
  rfl

/-- The entries of the coefficient list. -/
theorem minpolyCoeffs_getD (z : Mat d) {x : List ℚ} (hx : powSolve z (minpolyDeg z) = some x)
    (hlen : x.length = minpolyDeg z) (i : ℕ) (hi : i < minpolyDeg z + 1) :
    (minpolyCoeffs z).getD i 0 = if i < minpolyDeg z then -(x.getD i 0) else 1 := by
  rw [minpolyCoeffs_eq z hx]
  by_cases h : i < minpolyDeg z
  · rw [ite_eq_left h, List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
    simp
  · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by simp; omega)]
    have : i - (x.map fun q => -q).length = 0 := by simp; omega
    rw [this]
    rfl

/-- The length of the coefficient list. -/
theorem length_minpolyCoeffs' (z : Mat d) : (minpolyCoeffs z).length = minpolyDeg z + 1 := by
  obtain ⟨x, hx, hlen⟩ := exists_powSolve_minpolyDeg z
  rw [minpolyCoeffs_eq z hx]
  simp [hlen]

end IsoMinpoly

/-! ### Appending to a list given as a function -/

namespace IsoAppendW

/-- **Appending a vector to a list given as a function.** `exec` for the list `V` of `n`
vectors and the vector `v`: the result is the list `Fin.snoc V v`. -/
theorem exec_snoc {w : ℕ} (x : Data 14) {n k : ℕ} {V : Fin n → Fin k → ℚ} {v : Fin k → ℚ} {f : ℕ}
    (hf : x.regs frontier = f) (hL : VecListAt w x.mem (x.regs pl) V f)
    (hv : VecAt w x.mem (x.regs pv) v f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      VecListAt w y.mem f (Fin.snoc (α := fun _ => Fin k → ℚ) V v) (y.regs frontier) ∧
      y.regs frontier = f + alloc n ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pl = x.regs pl ∧ y.regs pv = x.regs pv := by
  have hL' : VecListAt w x.mem (x.regs pl) (List.ofFn V).get f := by
    have hV : (List.ofFn V).get = V ∘ Fin.cast (List.length_ofFn) := by
      funext i; simp [List.get_eq_getElem]; rfl
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hL
    refine ⟨by simpa using h₁, by simpa using h₂, h₃, fun j => ?_⟩
    rw [hV]
    simpa using h₄ (Fin.cast List.length_ofFn j)
  have hlen : (List.ofFn V).length = n := List.length_ofFn
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exec x hf hL' hv (by rw [hlen]; exact hfit)
  rw [hlen] at hy h₃
  refine ⟨y, hy, h₁, ?_, h₃, h₄, h₅, h₆⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h₂
  refine ⟨by simpa using e₁, by simpa using e₂, e₃, fun j => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hj : n < (List.ofFn V ++ [v]).length := by simp
    have := e₄ ⟨n, hj⟩
    simp only [Fin.snoc_last, Fin.val_last]
    have hget : (List.ofFn V ++ [v]).get ⟨n, hj⟩ = v := by simp [List.get_eq_getElem]
    rw [hget] at this
    exact this
  · have hj : (i : ℕ) < (List.ofFn V ++ [v]).length := by simp
    have := e₄ ⟨i, hj⟩
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    have hget : (List.ofFn V ++ [v]).get ⟨i, hj⟩ = V i := by
      simp [List.get_eq_getElem, List.getElem_append_left]
    rw [hget] at this
    exact this

end IsoAppendW

/-! ### Monotonicity of the solver costs -/

namespace IsoMono

/-- `relSolBound` grows with the number of unknowns. -/
theorem relSolBound_le_cols {m k n b : ℕ} (h : k ≤ n) : relSolBound m k b ≤ relSolBound m n b := by
  unfold relSolBound
  have hB : 2 ^ ((k + 2) * b) ≤ 2 ^ ((n + 2) * b) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  refine (stageEntryBound_mono_left (m := m) (B := 2 ^ ((k + 2) * b))
    (by omega : k + 1 ≤ n + 1)).trans ?_
  unfold stageEntryBound
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (Nat.add_le_add_right hB 1) _)

/-- `relK` grows with the number of unknowns. -/
theorem relK_le_cols {m k n b : ℕ} (h : k ≤ n) : relK m k b ≤ relK m n b :=
  Nat.succ_le_succ (Nat.log_mono_right (relSolBound_le_cols h))

/-- `RatSolveW.time` is monotone in the number of unknowns and in `K`. -/
theorem ratSolve_time_le {m n n' b K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    RatSolveW.time m n b K ≤ RatSolveW.time m n' b K' := by
  unfold RatSolveW.time AugmentW.time ClearDenomsW.time ClearDenomsW.prodTime
    ClearDenomsW.entryTime ClearDenomsW.size BareissElimColsW.time BareissStepW.time
    BareissEntry.time RatSolveTail.time RatSolveTail.colTime RatSolveTail.pivotTime RatMake.time
  gcongr

/-- `RatSolveW.alloc` is monotone in the number of unknowns and in `K`. -/
theorem ratSolve_alloc_le {m n n' b K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    RatSolveW.alloc m n b K ≤ RatSolveW.alloc m n' b K' := by
  unfold RatSolveW.alloc AugmentW.alloc ClearDenomsW.alloc ClearDenomsW.rowAlloc
    ClearDenomsW.prodAlloc ClearDenomsW.entryAlloc ClearDenomsW.size BareissElimColsW.alloc
    BareissStepW.alloc BareissEntry.alloc RatSolveTail.alloc RatSolveTail.colAlloc RatMake.alloc
  gcongr

end IsoMono

/-! ### Level F: the systems of the powers -/

namespace IsoMinpoly

variable {d : ℕ}

/-- The first `k` with a solution is the degree of the minimal polynomial. -/
theorem minpolyDeg_eq_of_some (z : Mat d) {k : ℕ} (hbefore : ∀ j < k, powSolve z j = none)
    (hk : (powSolve z k).isSome) : minpolyDeg z = k := by
  obtain ⟨hs, hlt⟩ := minpolyDeg_spec z
  rcases lt_trichotomy (minpolyDeg z) k with h | h | h
  · rw [hbefore _ h] at hs; exact absurd hs (by simp)
  · exact h
  · exact absurd hk (hlt k h)

/-- Without a solution up to `k`, the degree exceeds `k`. -/
theorem lt_minpolyDeg_of_none (z : Mat d) {k : ℕ} (hbefore : ∀ j < k, powSolve z j = none)
    (hk : powSolve z k = none) : k < minpolyDeg z := by
  obtain ⟨hs, -⟩ := minpolyDeg_spec z
  by_contra h
  rcases Nat.lt_or_eq_of_le (not_lt.1 h) with h' | h'
  · rw [hbefore _ h'] at hs; exact absurd hs (by simp)
  · rw [h', hk] at hs; exact absurd hs (by simp)

/-- The flattened powers `z^0, …, z^{k-1}`. -/
abbrev pows (z : Mat d) (k : ℕ) : Fin k → Fin (d * d) → ℚ :=
  fun i => flatEquiv d (z ^ (i : ℕ))

/-- Appending `z^k` to the powers below `k`, in terms of `pows`. -/
theorem snoc_pows' (z : Mat d) (k : ℕ) :
    Fin.snoc (α := fun _ => Fin (d * d) → ℚ) (pows z k) (flatEquiv d (z ^ k)) = pows z (k + 1) :=
  snoc_pows z k

/-- The system of `powSolve z k`. -/
abbrev sys (z : Mat d) (k : ℕ) : LinearSystemInput :=
  ⟨Algorithm.cosetColTable (pows z k), List.ofFn (flatEquiv d (z ^ k))⟩

/-- `powSolve` is `ratSolve` on `sys` (by definition). -/
theorem powSolve_sys (z : Mat d) (k : ℕ) : powSolve z k = (ratSolve (sys z k)).solution := rfl

/-- The right-hand side of `sys` read with `getD`. -/
theorem sys_rhs (z : Mat d) (k : ℕ) :
    (fun i : Fin (sys z k).matrix.numRows => (sys z k).rhs.getD i.val 0) = flatEquiv d (z ^ k) :=
  funext fun i => List.getD_ofFn _ i 0

/-- The entries of `sys` are bounded by the bound on the powers. -/
theorem sys_bounds (z : Mat d) {k b : ℕ} (hk : k ≤ d)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b) :
    (∀ i : Fin (sys z k).matrix.numRows, ∀ j : Fin (sys z k).matrix.numCols,
      ((sys z k).matrix.toMatrix i j).num.natAbs ≤ 2 ^ b ∧
        ((sys z k).matrix.toMatrix i j).den ≤ 2 ^ b) ∧
    (∀ i : Fin (sys z k).matrix.numRows,
      ((sys z k).rhs.getD i.val 0).num.natAbs ≤ 2 ^ b ∧
        ((sys z k).rhs.getD i.val 0).den ≤ 2 ^ b) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have e : (sys z k).matrix.toMatrix i j = flatEquiv d (z ^ (j : ℕ)) i :=
      Algorithm.colTable_toMatrix_apply _ i j
    rw [e, flatEquiv_apply]
    exact hbits j (by have : (j : ℕ) < k := j.2; omega) _ _
  · have e : (sys z k).rhs.getD i.val 0 = flatEquiv d (z ^ k) i := List.getD_ofFn _ i 0
    rw [e, flatEquiv_apply]
    exact hbits k hk _ _

/-- **The solutions are bounded** by `relSolBound (d²) d b` (`ratSolve_entry_bounds`). -/
theorem sol_bound (z : Mat d) {k b : ℕ} (hk : k ≤ d)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    {x : List ℚ} (hx : powSolve z k = some x) (c : ℕ) :
    (x.getD c 0).num.natAbs ≤ relSolBound (d * d) d b ∧
      (x.getD c 0).den ≤ relSolBound (d * d) d b := by
  obtain ⟨hA, hR⟩ := sys_bounds z hk hbits
  have hS := ratSolve_entry_bounds (sys z k) hA hR x hx
  have hle : relSolBound (d * d) k b ≤ relSolBound (d * d) d b := IsoMono.relSolBound_le_cols hk
  by_cases hc : c < x.length
  · rw [List.getD_eq_getElem _ _ hc]
    obtain ⟨h₁, h₂⟩ := hS _ (List.getElem_mem _)
    exact ⟨h₁.trans hle, h₂.trans hle⟩
  · rw [List.getD_eq_default _ _ (not_lt.1 hc)]
    have := one_le_stageEntryBound (d * d) (d + 1) (2 ^ ((d + 2) * b))
    exact ⟨by simp, by simpa [relSolBound] using this⟩

/-- The empty list of vectors. -/
theorem vecListAt_nil {w : ℕ} {m : ℕ → ℕ} {p k F : ℕ} {V : Fin 0 → Fin k → ℚ} (h₀ : m p = 0)
    (h₁ : m (p + 1) = k) (hF : p + 1 < F) : VecListAt w m p V F :=
  ⟨by simpa using hF, h₀, h₁, fun j => j.elim0⟩

end IsoMinpoly

/-! ### The minimal polynomial -/

namespace IsoMinpolyW

/-- The dimension of `IsoIdW` (bank register `IsoIdW.dd`). -/
abbrev idDd : Fin 144 := 0
/-- The frontier of `IsoIdW` (bank register `IsoIdW.frontier`). -/
abbrev idFrontier : Fin 144 := 1
/-- The result of `IsoIdW` (bank register `IsoIdW.res`). -/
abbrev idRes : Fin 144 := 2
/-- The family of `ColTableW` (bank register `ColTableW.pv`). -/
abbrev ctPv : Fin 144 := 0
/-- The frontier of `ColTableW` (bank register `ColTableW.frontier`). -/
abbrev ctFrontier : Fin 144 := 1
/-- The result of `ColTableW` (bank register `ColTableW.res`). -/
abbrev ctRes : Fin 144 := 2
/-- The matrix of `RatSolveW` (bank register `RatSolveW.pa`). -/
abbrev rsPa : Fin 144 := 111
/-- The right-hand side of `RatSolveW` (bank register `RatSolveW.pb`). -/
abbrev rsPb : Fin 144 := 112
/-- The radix of `RatSolveW` (bank register `RatSolveW.beta`). -/
abbrev rsBeta : Fin 144 := 113
/-- The half width of `RatSolveW` (bank register `RatSolveW.half`). -/
abbrev rsHalf : Fin 144 := 114
/-- The frontier of `RatSolveW` (bank register `RatSolveW.frontier`). -/
abbrev rsFrontier : Fin 144 := 115
/-- The solution of `RatSolveW` (bank register `RatSolveW.res`). -/
abbrev rsRes : Fin 144 := 116
/-- The flag of `RatSolveW` (bank register `RatSolveW.flag`). -/
abbrev rsFlag : Fin 144 := 117
/-- The list of `IsoAppendW` (bank register `IsoAppendW.pl`). -/
abbrev apPl : Fin 144 := 0
/-- The vector of `IsoAppendW` (bank register `IsoAppendW.pv`). -/
abbrev apPv : Fin 144 := 1
/-- The frontier of `IsoAppendW` (bank register `IsoAppendW.frontier`). -/
abbrev apFrontier : Fin 144 := 2
/-- The result of `IsoAppendW` (bank register `IsoAppendW.res`). -/
abbrev apRes : Fin 144 := 3
/-- The first matrix of `IsoMatMulW` (bank register `IsoMatMulW.pa`). -/
abbrev mmPa : Fin 144 := 90
/-- The second matrix of `IsoMatMulW` (bank register `IsoMatMulW.pb`). -/
abbrev mmPb : Fin 144 := 91
/-- The dimension of `IsoMatMulW` (bank register `IsoMatMulW.dd`). -/
abbrev mmDd : Fin 144 := 92
/-- The radix of `IsoMatMulW` (bank register `IsoMatMulW.beta`). -/
abbrev mmBeta : Fin 144 := 93
/-- The half width of `IsoMatMulW` (bank register `IsoMatMulW.half`). -/
abbrev mmHalf : Fin 144 := 94
/-- The frontier of `IsoMatMulW` (bank register `IsoMatMulW.frontier`). -/
abbrev mmFrontier : Fin 144 := 95
/-- The result of `IsoMatMulW` (bank register `IsoMatMulW.res`). -/
abbrev mmRes : Fin 144 := 96
/-- The rational of `RatNeg` (bank register `RatArith.pa`). -/
abbrev ngPa : Fin 144 := 57
/-- The radix of `RatNeg` (bank register `RatArith.beta`). -/
abbrev ngBeta : Fin 144 := 59
/-- The frontier of `RatNeg` (bank register `RatArith.frontier`). -/
abbrev ngFrontier : Fin 144 := 61
/-- The result of `RatNeg` (bank register `RatArith.res`). -/
abbrev ngRes : Fin 144 := 62
/-- The address of the matrix `z`, flattened (preserved). -/
abbrev pz : Fin 144 := 124
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 144 := 125
/-- The radix (preserved). -/
abbrev beta : Fin 144 := 126
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 144 := 127
/-- The frontier. -/
abbrev frontier : Fin 144 := 128
/-- The result: the address of the coefficient vector. -/
abbrev res : Fin 144 := 129
/-- The degree of the minimal polynomial. -/
abbrev deg : Fin 144 := 130
/-- The candidate degree `k`. -/
abbrev kk : Fin 144 := 131
/-- `d + 1`. -/
abbrev dp1 : Fin 144 := 132
/-- The address of the list of the powers `z^0, …, z^{k-1}`. -/
abbrev plist : Fin 144 := 133
/-- The address of `z^k`. -/
abbrev pcur : Fin 144 := 134
/-- The address of the solution. -/
abbrev sol : Fin 144 := 135
/-- Constant one. -/
abbrev one : Fin 144 := 136
/-- Constant zero. -/
abbrev zero : Fin 144 := 137
/-- Constant two. -/
abbrev two : Fin 144 := 138
/-- Scratch. -/
abbrev t : Fin 144 := 139
/-- Scratch. -/
abbrev s : Fin 144 := 140
/-- The index of the negation loop. -/
abbrev i : Fin 144 := 141
/-- The address of the pointer cells of the coefficient vector. -/
abbrev out : Fin 144 := 142
/-- The address of the column table. -/
abbrev tbl : Fin 144 := 143

/-- The identity `z^0`, the empty list of powers, and the counters. -/
def init : Code .standard 144 := ram[
  one ← #1; zero ← #0; two ← #2;
  idDd ← dd; idFrontier ← frontier;
  ⟪IsoIdW.program.rename (natBank (by norm_num))⟫;
  pcur ← idRes; frontier ← idFrontier;
  plist ← frontier; *plist ← zero; t ← plist + one; s ← dd * dd; *t ← s; t ← t + one;
  frontier ← t; dp1 ← dd + one; kk ← #0; deg ← #0; sol ← #0 ]

/-- Candidate `k`: the column table of `z^0, …, z^{k-1}` (`ColTableW`) and `RatSolveW` on it with
the right-hand side `z^k`. -/
def solve : Code .standard 144 := ram[
  ctPv ← plist; ctFrontier ← frontier;
  ⟪ColTableW.program.rename (natBank (by norm_num))⟫;
  tbl ← ctRes; frontier ← ctFrontier;
  rsPa ← tbl; rsPb ← pcur; rsBeta ← beta; rsHalf ← half; rsFrontier ← frontier;
  ⟪RatSolveW.program.rename (natBank (by norm_num))⟫;
  frontier ← rsFrontier ]

/-- No dependence at `k`: append `z^k` to the powers and compute `z^{k+1}`. -/
def grow : Code .standard 144 := ram[
  apPl ← plist; apPv ← pcur; apFrontier ← frontier;
  ⟪IsoAppendW.program.rename (natBank (by norm_num))⟫;
  plist ← apRes; frontier ← apFrontier;
  mmPa ← pcur; mmPb ← pz; mmDd ← dd; mmBeta ← beta; mmHalf ← half; mmFrontier ← frontier;
  ⟪IsoMatMulW.program.rename (natBank (by norm_num))⟫;
  pcur ← mmRes; frontier ← mmFrontier; kk ← kk + one ]

/-- One candidate; stop on success (the degree, the solution, and `k ← d + 1`). -/
def body : Code .standard 144 := ram[
  ⟪solve⟫; if rsFlag = one then [ deg ← kk; sol ← rsRes; kk ← dp1 ] else [ ⟪grow⟫ ] ]

/-- Coefficient `i < deg`: `-xᵢ` (`RatNeg`), and its pointer. -/
def negBody : Code .standard 144 := ram[
  t ← sol + one; t ← t + i; t ← *t;
  ngPa ← t; ngBeta ← beta; ngFrontier ← frontier;
  ⟪RatNeg.program.rename (natBank (by norm_num))⟫;
  t ← ngRes; frontier ← ngFrontier; s ← out + i; *s ← t; i ← i + one ]

/-- All negated coefficients. -/
def negLoop : Code .standard 144 := .loop (.lt i deg) negBody

/-- A fresh rational `1` at the frontier (`GramRealizeW.ratAt_one`) and its pointer in the last
cell of the coefficient vector. -/
def postTail : Code .standard 144 := ram[
  t ← frontier; s ← t + two; *t ← s; i ← t + one; s ← s + one; *i ← s;
  i ← t + two; *i ← zero; i ← i + one; *i ← one; i ← i + one; *i ← one;
  frontier ← i + one; s ← out + deg; *s ← t ]

/-- The coefficient vector `minpolyCoeffs z`: the header, the negated solution, and a fresh
rational `1`. -/
def post : Code .standard 144 := ram[
  res ← frontier; t ← deg + one; *res ← t; out ← res + one; frontier ← out + t; i ← #0;
  ⟪negLoop⟫; ⟪postTail⟫ ]

/-- **The minimal polynomial** of `z` (`minpolyDeg z`, `minpolyCoeffs z`). -/
def program : Code .standard 144 := ram[ ⟪init⟫; while kk < dp1 do [ ⟪body⟫ ]; ⟪post⟫ ]

/-- The instruction bound of a candidate, for powers with numerators and denominators at most
`2 ^ b`. -/
def bodyTime (d b : ℕ) : ℕ :=
  ColTableW.time (d * d) d + RatSolveW.time (d * d) d b (relK (d * d) d b) +
    IsoAppendW.time d + IsoMatMulW.time d (2 * (b + 1)) (2 * (b + 1)) + 40

/-- The cells allocated by a candidate. -/
def bodyAlloc (d b : ℕ) : ℕ :=
  ColTableW.alloc (d * d) d + RatSolveW.alloc (d * d) d b (relK (d * d) d b) +
    IsoAppendW.alloc d + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1))

/-- The bound on the bits and digits of the solution entries. -/
def solBits (d b : ℕ) : ℕ := 2 * (Nat.log 2 (relSolBound (d * d) d b) + 2)

/-- The instruction bound. -/
def time (d b : ℕ) : ℕ :=
  IsoIdW.time d + (d + 1) * (bodyTime d b + 2) + d * (RatNeg.time (solBits d b) + 14) + 70

/-- The cells allocated at the frontier. -/
def alloc (d b : ℕ) : ℕ :=
  IsoIdW.alloc d + 2 + (d + 1) * bodyAlloc d b + (d + 2 + d * RatNeg.alloc (solBits d b) + 5)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 144} (hq : 124 ≤ q.val) :
    q ≠ idDd ∧ q ≠ idFrontier ∧ q ≠ ctPv ∧ q ≠ ctFrontier ∧ q ≠ apPl ∧ q ≠ apPv ∧
      q ≠ apFrontier ∧ q ≠ rsPa ∧ q ≠ rsPb ∧ q ≠ rsBeta ∧ q ≠ rsHalf ∧ q ≠ rsFrontier ∧
      q ≠ mmPa ∧ q ≠ mmPb ∧ q ≠ mmDd ∧ q ≠ mmBeta ∧ q ≠ mmHalf ∧ q ≠ mmFrontier ∧ q ≠ ngPa ∧
      q ≠ ngBeta ∧ q ≠ ngFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by `init`. -/
def initRegs : List (Fin 144) := [one, zero, two, pcur, frontier, plist, t, s, dp1, kk, deg, sol]

set_option maxHeartbeats 1000000 in
/-- **The start**: `z^0 = 1` (`IsoIdW`), the empty list of powers, and the counters. -/
theorem init_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 144) {d f : ℕ} {z : Mat d}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hfit : Fits w (f + (IsoIdW.alloc d + 2))) :
    ∃ y, ExecWithin w init x y (IsoIdW.time d + 30) ∧
      VecListAt w y.mem (y.regs plist) (IsoMinpoly.pows z 0) (y.regs frontier) ∧
      VecAt w y.mem (y.regs pcur) (flatEquiv d (z ^ 0)) (y.regs frontier) ∧
      y.regs frontier = f + (IsoIdW.alloc d + 2) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs kk = 0 ∧ y.regs dp1 = d + 1 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧
      ∀ q : Fin 144, 124 ≤ q.val → q ∉ initRegs → y.regs q = x.regs q := by
  have hal : IsoIdW.alloc d = d * d + 12 := rfl
  have hdsq := Nat.le_mul_self d
  have h1f : Fits w 1 := hfit.of_le (by omega)
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hdd1 : Fits w (d + 1) := hfit.of_le (by omega)
  unfold init
  wram_exec [hdd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoIdW.exec hw (x₁.comap (natBank (k := 14) (n := 144) (by norm_num))) (d := d)
    (F := f) (by show x₁.regs idDd = d; subst hx₁; wram_simp [hdd])
    (by show x₁.regs idFrontier = f; subst hx₁; wram_simp [hf]) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hr₁ : y₁.regs idRes = f + 11 := hres₁
  have hF₁ : y₁.regs idFrontier = f + (d * d + 12) := by rw [← hal]; exact hfr₁
  have hV₁' : VecAbove w y₁.mem (f + 11) (flatEquiv d (1 : Mat d)) f (f + (d * d + 12)) :=
    hF₁ ▸ hV₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 144, 14 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ one → q ≠ zero → q ≠ two → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ => by
      obtain ⟨c₁, c₂, -⟩ := bank_ne hq
      rw [g₁ q (by omega)]; subst hx₁; wram_simp
  have k₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp
  have k₁zero : y₁.regs zero = 0 := by rw [g₁ zero (by decide)]; subst hx₁; wram_simp
  have k₁two : y₁.regs two = 2 := by rw [g₁ two (by decide)]; subst hx₁; wram_simp
  have k₁dd : y₁.regs dd = d := by
    rw [k₁ dd (by decide) (by decide) (by decide) (by decide), hdd]
  set E₀ := f + (d * d + 12) with hE₀
  have hfE₁ : Fits w (E₀ + 1) := hfit.of_le (by omega)
  have hfE₂ : Fits w (E₀ + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hr₁, hF₁, k₁one, k₁zero, k₁dd]
  refine ⟨?_, ?_, by wram_simp; omega, fun a ha => by wram_simp; exact hm₁ a ha, by wram_simp,
    by wram_simp, by wram_simp [k₁one], by wram_simp [k₁zero], by wram_simp [k₁two],
    fun q hq hS => ?_⟩
  · wram_simp
    exact IsoMinpoly.vecListAt_nil
      (by rw [Function.update_of_ne (by omega), Function.update_self])
      (by rw [Function.update_self]) (by omega)
  · wram_simp
    rw [pow_zero]
    exact (hV₁'.2.1.mono_mem fun a ha => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).mono (by omega)
  · have hS' := hS
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hS'
    wram_simp; exact k₁ q hq b₁ b₂ b₃

set_option maxHeartbeats 2000000 in
/-- **A candidate `k`**: the column table of the powers below `k` (`ColTableW`) and `RatSolveW` on
it with the right-hand side `z^k`. The flag in `rsFlag` says whether `powSolve z k` succeeds, and
then `rsRes` holds the solution. -/
theorem solve_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 144) {d : ℕ} {z : Mat d} {k b F : ℕ}
    (hk : k ≤ d) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hF : y.regs frontier = F)
    (hL : VecListAt w y.mem (y.regs plist) (IsoMinpoly.pows z k) F)
    (hc : VecAt w y.mem (y.regs pcur) (flatEquiv d (z ^ k)) F)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (F + (ColTableW.alloc (d * d) k +
      RatSolveW.alloc (d * d) k b (relK (d * d) k b)))) :
    ∃ y', ExecWithin w solve y y'
        (ColTableW.time (d * d) k + RatSolveW.time (d * d) k b (relK (d * d) k b) + 16) ∧
      y'.regs rsFlag = (if (powSolve z k).isSome then 1 else 0) ∧
      (∀ x, powSolve z k = some x → x.length = k ∧ F ≤ y'.regs rsRes ∧
        VecAt w y'.mem (y'.regs rsRes) (fun j : Fin k => x.getD j.val 0) (y'.regs frontier)) ∧
      F ≤ y'.regs frontier ∧
      y'.regs frontier ≤ F + (ColTableW.alloc (d * d) k +
        RatSolveW.alloc (d * d) k b (relK (d * d) k b)) ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin 144, 124 ≤ q.val → q ≠ frontier → q ≠ tbl → y'.regs q = y.regs q := by
  obtain ⟨PL, hPL⟩ : ∃ p, y.regs plist = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y.regs pcur = p := ⟨_, rfl⟩
  rw [hPL] at hL
  rw [hPC] at hc
  have hRA : RatSolveW.alloc (IsoMinpoly.sys z k).matrix.numRows
      (IsoMinpoly.sys z k).matrix.numCols b
      (Nat.log 2 (stageEntryBound (IsoMinpoly.sys z k).matrix.numRows
        ((IsoMinpoly.sys z k).matrix.numCols + 1)
        (2 ^ (((IsoMinpoly.sys z k).matrix.numCols + 2) * b))) + 1) =
      RatSolveW.alloc (d * d) k b (relK (d * d) k b) := rfl
  have hRT : RatSolveW.time (IsoMinpoly.sys z k).matrix.numRows
      (IsoMinpoly.sys z k).matrix.numCols b
      (Nat.log 2 (stageEntryBound (IsoMinpoly.sys z k).matrix.numRows
        ((IsoMinpoly.sys z k).matrix.numCols + 1)
        (2 ^ (((IsoMinpoly.sys z k).matrix.numCols + 2) * b))) + 1) =
      RatSolveW.time (d * d) k b (relK (d * d) k b) := rfl
  unfold solve
  wram_exec [hPL, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (ColTableW.exec (x₁.comap (natBank (k := 16) (n := 144) (by norm_num)))
    (B := IsoMinpoly.pows z k) (f := F)
    (by show x₁.regs ctFrontier = F; subst hx₁; wram_simp [hF])
    (by show VecListAt w x₁.mem (x₁.regs ctPv) _ F; rw [em₁]; subst hx₁; wram_simp [hPL]
        exact hL)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hr₁ : y₁.regs ctRes = F := hres₁
  have hF₁ : y₁.regs ctFrontier = F + ColTableW.alloc (d * d) k := hfr₁
  have hT₁' : RatTableAt w y₁.mem F (IsoMinpoly.sys z k).matrix
      (F + ColTableW.alloc (d * d) k) := hF₁ ▸ hT₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 144, 16 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ tbl → q ≠ frontier → y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨c₁, c₂, c₃, c₄, -⟩ := bank_ne hq
      rw [g₁ q (by omega)]; subst hx₁; wram_simp
  set F₁ := F + ColTableW.alloc (d * d) k with hF₁def
  wram_exec [hr₁, hF₁, k₁ pcur (by decide) (by decide) (by decide), hPC,
    k₁ beta (by decide) (by decide) (by decide), hbeta,
    k₁ half (by decide) (by decide) (by decide), hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  obtain ⟨hbA, hbR⟩ := IsoMinpoly.sys_bounds z hk hbits
  wram_call (RatSolveW.exec hw (x₂.comap (natBank (k := 124) (n := 144) (by norm_num)))
    (sys := IsoMinpoly.sys z k) (b := b) (f := F₁)
    (by show x₂.regs rsBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs rsHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs rsFrontier = F₁; subst hx₂; wram_simp)
    (by show RatTableAt w x₂.mem (x₂.regs rsPa) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact hT₁')
    (by show VecAt w x₂.mem (x₂.regs rsPb) _ F₁; rw [em₂, IsoMinpoly.sys_rhs]; subst hx₂
        wram_simp
        exact (hc.mono_mem fun a ha => hm₁ a ha).mono (by omega))
    hbA hbR (by rw [hRA]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hsol₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  rw [hRA] at hhi₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rsFrontier = F' := ⟨_, rfl⟩
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 144, 124 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ tbl → q ≠ frontier → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, -, -, c₈, c₉, c₁₀, c₁₁, c₁₂, -⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq h₁ h₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + RatSolveW.alloc (d * d) k b (relK (d * d) k b) := hF₂ ▸ hhi₂
  have hfl₂' : y₂.regs rsFlag = if (powSolve z k).isSome then 1 else 0 := hfl₂
  wram_exec [hF₂]
  refine ⟨by wram_simp; exact hfl₂', fun x hx => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha], fun q hq h₁ h₂ => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hsol₂ x hx
    have h₃' : VecAt w y₂.mem (y₂.regs rsRes) (fun j : Fin k => x.getD j.val 0) F₂ := hF₂ ▸ h₃
    have h₂' : F₁ ≤ y₂.regs rsRes := h₂
    exact ⟨h₁, by wram_simp; omega, by wram_simp; exact h₃'⟩
  · wram_simp; exact k₂ q hq h₂ h₁

set_option maxHeartbeats 2000000 in
/-- **No dependence at `k`**: append `z^k` to the powers (`IsoAppendW`) and compute `z^{k+1}`
(`IsoMatMulW`). -/
theorem grow_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 144) {d : ℕ} {z : Mat d} {k b F : ℕ}
    (hk : k < d) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hdd : y.regs dd = d) (hF : y.regs frontier = F) (hone : y.regs one = 1)
    (hkk : y.regs kk = k)
    (hL : VecListAt w y.mem (y.regs plist) (IsoMinpoly.pows z k) F)
    (hc : VecAt w y.mem (y.regs pcur) (flatEquiv d (z ^ k)) F)
    (hz : VecAt w y.mem (y.regs pz) (flatEquiv d z) F)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (F + (IsoAppendW.alloc k + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)))))
    (hkfit : Fits w (k + 1)) :
    ∃ y', ExecWithin w grow y y'
        (IsoAppendW.time k + IsoMatMulW.time d (2 * (b + 1)) (2 * (b + 1)) + 16) ∧
      VecListAt w y'.mem (y'.regs plist) (IsoMinpoly.pows z (k + 1)) (y'.regs frontier) ∧
      VecAt w y'.mem (y'.regs pcur) (flatEquiv d (z ^ (k + 1))) (y'.regs frontier) ∧
      y'.regs kk = k + 1 ∧ F ≤ y'.regs frontier ∧
      y'.regs frontier ≤ F + (IsoAppendW.alloc k +
        IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1))) ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin 144, 124 ≤ q.val → q ≠ frontier → q ≠ plist → q ≠ pcur → q ≠ kk →
        y'.regs q = y.regs q := by
  obtain ⟨PL, hPL⟩ : ∃ p, y.regs plist = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y.regs pcur = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y.regs pz = p := ⟨_, rfl⟩
  rw [hPL] at hL
  rw [hPC] at hc
  rw [hPZ] at hz
  unfold grow
  wram_exec [hPL, hPC, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IsoAppendW.exec_snoc (x₁.comap (natBank (k := 14) (n := 144) (by norm_num)))
    (V := IsoMinpoly.pows z k) (v := flatEquiv d (z ^ k)) (f := F)
    (by show x₁.regs apFrontier = F; subst hx₁; wram_simp [hF])
    (by show VecListAt w x₁.mem (x₁.regs apPl) _ F; rw [em₁]; subst hx₁; wram_simp [hPL]
        exact hL)
    (by show VecAt w x₁.mem (x₁.regs apPv) _ F; rw [em₁]; subst hx₁; wram_simp [hPC]
        exact hc)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs apRes = F := hres₁
  have hF₁ : y₁.regs apFrontier = F + IsoAppendW.alloc k := hfr₁
  have hL₁' : VecListAt w y₁.mem F (IsoMinpoly.pows z (k + 1)) (F + IsoAppendW.alloc k) := by
    have := hF₁ ▸ hL₁
    rw [IsoMinpoly.snoc_pows'] at this
    exact this
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 144, 14 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 144, 124 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    obtain ⟨-, -, -, -, c₅, c₆, c₇, -⟩ := bank_ne hq
    rw [g₁ q (by omega)]; subst hx₁; wram_simp
  set F₁ := F + IsoAppendW.alloc k with hF₁def
  wram_exec [hr₁, hF₁, k₁ pcur (by decide), hPC, k₁ pz (by decide), hPZ, k₁ dd (by decide), hdd,
    k₁ beta (by decide), hbeta, k₁ half (by decide), hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hAb := fun r s => IsoAlg.ratBits_le_of_two_pow hw (hbits k hk.le r s)
  have hBb : ∀ r s, ratBits (z r s) ≤ 2 * (b + 1) ∧ ratDigits w (z r s) ≤ 2 * (b + 1) :=
    fun r s => IsoAlg.ratBits_le_of_two_pow hw (by simpa using hbits 1 (by omega) r s)
  wram_call (IsoMatMulW.exec hw (x₂.comap (natBank (k := 107) (n := 144) (by norm_num)))
    (A := z ^ k) (B := z) (f := F₁) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₂.regs mmBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mmHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs mmFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs mmDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs mmPa) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hc.mono_mem fun a ha => hm₁ a ha).mono (by omega))
    (by show VecAt w x₂.mem (x₂.regs mmPb) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hz.mono_mem fun a ha => hm₁ a ha).mono (by omega))
    (fun r s => (hAb r s).1) (fun r s => (hAb r s).2) (fun r s => (hBb r s).1)
    (fun r s => (hBb r s).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mmRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mmFrontier = F' := ⟨_, rfl⟩
  have hV₂' : VecAbove w y₂.mem F₁ (flatEquiv d (z ^ (k + 1))) F₁ F₂ := by
    rw [pow_succ]; exact hF₂ ▸ hV₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 144, 107 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ plist → q ≠ frontier → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈, -⟩ := bank_ne hq
      rw [g₂ q (by omega)]; subst hx₂; wram_simp; exact k₁ q hq
  have k₂pl : y₂.regs plist = F := by rw [g₂ plist (by decide)]; subst hx₂; wram_simp [hr₁]
  have k₂kk : y₂.regs kk = k := (k₂ kk (by decide) (by decide) (by decide)).trans hkk
  have k₂one : y₂.regs one = 1 := (k₂ one (by decide) (by decide) (by decide)).trans hone
  wram_exec [hr₂, hF₂, k₂kk, k₂one]
  refine ⟨?_, ?_, by wram_simp, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha], fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp [k₂pl]
    exact Proj.vecListAt_mono (hL₁'.mono_mem fun a ha => hm₂ a ha) (by omega)
  · wram_simp; exact hV₂'.2.1
  · wram_simp; exact k₂ q hq h₂ h₁

/-- The registers written by the main loop. -/
def loopRegs : List (Fin 144) := [frontier, deg, kk, plist, pcur, sol, tbl]

/-- The invariant of the main loop: either no dependence below the candidate `k ≤ d` yet, with the
powers below `k` and `z^k` in memory, or the degree found (`kk = d + 1`), with the solution. -/
def Inv (w : ℕ) {d : ℕ} (z : Mat d) (F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 144) (y : Data 144) :
    Prop :=
  (∀ q : Fin 144, 124 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ (∀ a < F₀, y.mem a = M₀ a) ∧
    ((∃ k, y.regs kk = k ∧ k ≤ d ∧ (∀ j < k, powSolve z j = none) ∧
        VecListAt w y.mem (y.regs plist) (IsoMinpoly.pows z k) (y.regs frontier) ∧
        VecAt w y.mem (y.regs pcur) (flatEquiv d (z ^ k)) (y.regs frontier) ∧
        y.regs frontier ≤ F₀ + k * E) ∨
      (y.regs kk = d + 1 ∧ y.regs deg = minpolyDeg z ∧
        ∃ x, powSolve z (minpolyDeg z) = some x ∧ x.length = minpolyDeg z ∧
          VecAt w y.mem (y.regs sol) (fun j : Fin (minpolyDeg z) => x.getD j.val 0)
            (y.regs frontier) ∧
          y.regs frontier ≤ F₀ + (minpolyDeg z + 1) * E))

set_option maxHeartbeats 4000000 in
/-- **One candidate of the main loop.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {z : Mat d} {b F₀ pZ : ℕ} {M₀ : ℕ → ℕ}
    {x₀ : Data 144} (hz : VecAt w M₀ pZ (flatEquiv d z) F₀)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hx₀pz : x₀.regs pz = pZ) (hx₀dd : x₀.regs dd = d) (hx₀β : x₀.regs beta = radix w)
    (hx₀h : x₀.regs half = w / 2) (hx₀dp1 : x₀.regs dp1 = d + 1) (hx₀one : x₀.regs one = 1)
    (hfit : Fits w (F₀ + (d + 1) * bodyAlloc d b)) (hdfit : Fits w (d + 1))
    (y : Data 144) (hy : Inv w z F₀ (bodyAlloc d b) M₀ x₀ y)
    (hcond : (Cond.lt kk dp1).Holds y) :
    ∃ y', ExecWithin w body y y' (bodyTime d b) ∧ Inv w z F₀ (bodyAlloc d b) M₀ x₀ y' ∧
      d + 1 - y'.regs kk < d + 1 - y.regs kk := by
  obtain ⟨hfz, hF₀, hM, hmode⟩ := hy
  have k : ∀ q : Fin 144, 124 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfz
  have r_dp1 : y.regs dp1 = d + 1 := (k dp1 (by decide) (by decide)).trans hx₀dp1
  rw [Cond.holds_lt, r_dp1] at hcond
  rcases hmode with ⟨kv, hkv, hkd, hbefore, hL, hc, hFk⟩ | ⟨hkk, -⟩
  swap
  · omega
  obtain ⟨F, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hL hc hFk hF₀
  have r_pz : y.regs pz = pZ := (k pz (by decide) (by decide)).trans hx₀pz
  have r_dd : y.regs dd = d := (k dd (by decide) (by decide)).trans hx₀dd
  have r_β : y.regs beta = radix w := (k beta (by decide) (by decide)).trans hx₀β
  have r_h : y.regs half = w / 2 := (k half (by decide) (by decide)).trans hx₀h
  have r_one : y.regs one = 1 := (k one (by decide) (by decide)).trans hx₀one
  have hz' : VecAt w y.mem pZ (flatEquiv d z) F := (hz.mono_mem fun a ha => hM a ha).mono hF₀
  -- the costs at `k ≤ d`
  have hCT : ColTableW.time (d * d) kv ≤ ColTableW.time (d * d) d := by
    unfold ColTableW.time; have := Nat.mul_le_mul_left (d * d) hkd; omega
  have hCA : ColTableW.alloc (d * d) kv ≤ ColTableW.alloc (d * d) d := by
    unfold ColTableW.alloc; have := Nat.mul_le_mul_left (d * d) hkd; omega
  have hRT : RatSolveW.time (d * d) kv b (relK (d * d) kv b) ≤
      RatSolveW.time (d * d) d b (relK (d * d) d b) :=
    IsoMono.ratSolve_time_le hkd (IsoMono.relK_le_cols hkd)
  have hRA : RatSolveW.alloc (d * d) kv b (relK (d * d) kv b) ≤
      RatSolveW.alloc (d * d) d b (relK (d * d) d b) :=
    IsoMono.ratSolve_alloc_le hkd (IsoMono.relK_le_cols hkd)
  have hAT : IsoAppendW.time kv ≤ IsoAppendW.time d := by unfold IsoAppendW.time; omega
  have hAA : IsoAppendW.alloc kv ≤ IsoAppendW.alloc d := by unfold IsoAppendW.alloc; omega
  have hE : bodyAlloc d b = ColTableW.alloc (d * d) d +
      RatSolveW.alloc (d * d) d b (relK (d * d) d b) + IsoAppendW.alloc d +
      IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) := rfl
  have hBT : bodyTime d b = ColTableW.time (d * d) d +
      RatSolveW.time (d * d) d b (relK (d * d) d b) + IsoAppendW.time d +
      IsoMatMulW.time d (2 * (b + 1)) (2 * (b + 1)) + 40 := rfl
  have hstep : (kv + 1) * bodyAlloc d b = kv * bodyAlloc d b + bodyAlloc d b := Nat.succ_mul _ _
  have hle : (kv + 1) * bodyAlloc d b ≤ (d + 1) * bodyAlloc d b :=
    Nat.mul_le_mul_right _ (by omega)
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (solve_exec hw y (z := z) (k := kv) (b := b) (F := F) hkd r_β r_h hFy hL hc hbits
    (hfit.of_le (by omega))) with y₁ ⟨hfl₁, hsol₁, hlo₁, hhi₁, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hlo₁ hhi₁ hsol₁
  have k₁ : ∀ q : Fin 144, 124 ≤ q.val → q ∉ loopRegs → y₁.regs q = x₀.regs q :=
    fun q hq hS => by
      have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      rw [hk₁ q hq hS'.1 hS'.2.2.2.2.2.2]; exact k q hq hS
  have k₁one : y₁.regs one = 1 := (k₁ one (by decide) (by decide)).trans hx₀one
  have k₁kk : y₁.regs kk = kv := (hk₁ kk (by decide) (by decide) (by decide)).trans hkv
  have k₁dp1 : y₁.regs dp1 = d + 1 := (k₁ dp1 (by decide) (by decide)).trans hx₀dp1
  have hmall₁ : ∀ a < F₀, y₁.mem a = M₀ a := fun a ha => by rw [hm₁ a (by omega), hM a ha]
  rcases hps : powSolve z kv with _ | xs
  · -- no dependence: grow
    have hfl : y₁.regs rsFlag ≠ 1 := by rw [hfl₁, hps]; simp
    have hlt : kv < minpolyDeg z := IsoMinpoly.lt_minpolyDeg_of_none z hbefore hps
    have hdeg := IsoMinpoly.minpolyDeg_le z
    have hkd' : kv < d := by omega
    wram_exec [hfl, k₁one]
    wram_call (grow_exec hw y₁ (z := z) (k := kv) (b := b) (F := F₁) hkd'
      ((k₁ beta (by decide) (by decide)).trans hx₀β) ((k₁ half (by decide) (by decide)).trans hx₀h)
      ((k₁ dd (by decide) (by decide)).trans hx₀dd) hF₁ k₁one k₁kk
      (by rw [hk₁ plist (by decide) (by decide) (by decide)]
          exact Proj.vecListAt_mono (hL.mono_mem fun a ha => hm₁ a ha) hlo₁)
      (by rw [hk₁ pcur (by decide) (by decide) (by decide)]
          exact VecAt.mono (hc.mono_mem fun a ha => hm₁ a ha) hlo₁)
      (by rw [k₁ pz (by decide) (by decide), hx₀pz]
          exact VecAt.mono (hz'.mono_mem fun a ha => hm₁ a ha) hlo₁)
      hbits (hfit.of_le (by omega)) (hdfit.of_le (by omega)))
      with y₂ ⟨hL₂, hc₂, hkk₂, hlo₂, hhi₂, hm₂, hk₂⟩
    refine ⟨by omega, ⟨fun q hq hS => ?_, by omega,
      fun a ha => by rw [hm₂ a (by omega), hmall₁ a ha],
      Or.inl ⟨kv + 1, hkk₂, by omega, fun j hj => ?_, hL₂, hc₂, by omega⟩⟩, by omega⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      rw [hk₂ q hq hS'.1 hS'.2.2.2.1 hS'.2.2.2.2.1 hS'.2.2.1]; exact k₁ q hq hS
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
      · exact hbefore j hj'
      · rw [hj']; exact hps
  · -- the dependence: stop
    have hfl : y₁.regs rsFlag = 1 := by rw [hfl₁, hps]; rfl
    have hdeg : minpolyDeg z = kv :=
      IsoMinpoly.minpolyDeg_eq_of_some z hbefore (by rw [hps]; rfl)
    obtain ⟨hlen, hres, hV⟩ := hsol₁ xs hps
    wram_exec [hfl, k₁one, k₁kk, k₁dp1]
    refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, fun a ha => by wram_simp; exact hmall₁ a ha,
      Or.inr ⟨by wram_simp, by wram_simp; exact hdeg.symm, xs, ?_⟩⟩, by wram_simp; omega⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
      wram_simp; exact k₁ q hq hS
    · rw [hdeg]
      refine ⟨hps, hlen, by wram_simp; rw [hF₁]; exact hV, by wram_simp; omega⟩

/-- The registers written by the negation loop. -/
def negRegs : List (Fin 144) := [frontier, t, s, i]

/-- The invariant of the negation loop, after the coefficients below `y.regs i`: their pointers
at `R + 1 + j`, each at or above `R + n + 2` and pointing to `-xⱼ` with its two pointers above
it. -/
def NegInv (w : ℕ) (n R E : ℕ) (xs : List ℚ) (MR : ℕ → ℕ) (x₀ : Data 144) (y : Data 144) :
    Prop :=
  (∀ q : Fin 144, 124 ≤ q.val → q ∉ negRegs → y.regs q = x₀.regs q) ∧
    y.regs i ≤ n ∧ (∀ a < R + 1, y.mem a = MR a) ∧
    R + n + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ R + n + 2 + y.regs i * E ∧
    ∀ j < y.regs i, R + n + 2 ≤ y.mem (R + 1 + j) ∧
      y.mem (R + 1 + j) ≤ y.mem (y.mem (R + 1 + j)) ∧
      y.mem (R + 1 + j) ≤ y.mem (y.mem (R + 1 + j) + 1) ∧
      RatAt w y.mem (y.mem (R + 1 + j)) (-(xs.getD j 0)) (y.regs frontier)

/-- The pointer write of coefficient `j` keeps the earlier coefficients and adds the new one. -/
theorem neg_entries {w : ℕ} {m m' : ℕ → ℕ} {R n j Fc F₁ : ℕ} {xs : List ℚ}
    (hent : ∀ j' < j, R + n + 2 ≤ m (R + 1 + j') ∧ m (R + 1 + j') ≤ m (m (R + 1 + j')) ∧
      m (R + 1 + j') ≤ m (m (R + 1 + j') + 1) ∧
      RatAt w m (m (R + 1 + j')) (-(xs.getD j' 0)) Fc)
    (hm' : ∀ a < Fc, m' a = m a) (hjn : j < n) (hFc : R + n + 2 ≤ Fc)
    (hnew : RatAt w m' Fc (-(xs.getD j 0)) F₁) (hp₀ : Fc + 2 ≤ m' Fc)
    (hp₁ : Fc + 2 ≤ m' (Fc + 1)) :
    ∀ j' < j + 1, R + n + 2 ≤ Function.update m' (R + 1 + j) Fc (R + 1 + j') ∧
      Function.update m' (R + 1 + j) Fc (R + 1 + j') ≤
        Function.update m' (R + 1 + j) Fc (Function.update m' (R + 1 + j) Fc (R + 1 + j')) ∧
      Function.update m' (R + 1 + j) Fc (R + 1 + j') ≤
        Function.update m' (R + 1 + j) Fc
          (Function.update m' (R + 1 + j) Fc (R + 1 + j') + 1) ∧
      RatAt w (Function.update m' (R + 1 + j) Fc)
        (Function.update m' (R + 1 + j) Fc (R + 1 + j')) (-(xs.getD j' 0)) F₁ := by
  have hF₁ : Fc ≤ F₁ := by have := hnew.1; omega
  intro j' hj'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hent j' hlt
    have he1 : m (R + 1 + j') + 1 < Fc := h₄.1
    have hc : Function.update m' (R + 1 + j) Fc (R + 1 + j') = m (R + 1 + j') := by
      rw [Function.update_of_ne (by omega), hm' _ (by omega)]
    have hc₀ : Function.update m' (R + 1 + j) Fc (m (R + 1 + j')) = m (m (R + 1 + j')) := by
      rw [Function.update_of_ne (by omega), hm' _ (by omega)]
    have hc₁ : Function.update m' (R + 1 + j) Fc (m (R + 1 + j') + 1) =
        m (m (R + 1 + j') + 1) := by
      rw [Function.update_of_ne (by omega), hm' _ (by omega)]
    rw [hc, hc₀, hc₁]
    refine ⟨h₁, h₂, h₃, ?_⟩
    have h₄' : RatAt w m' (m (R + 1 + j')) (-(xs.getD j' 0)) Fc :=
      h₄.mono_mem fun a ha => hm' a ha
    exact (RatVec.ratAt_update_of_lt h₄' (by rw [hm' _ (by omega)]; exact h₂)
      (by rw [hm' _ (by omega)]; exact h₃) (by omega)).mono hF₁
  · rw [heq, Function.update_self, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact ⟨hFc, by omega, by omega,
      RatVec.ratAt_update_of_lt hnew (by omega) (by omega) (by omega)⟩

set_option maxHeartbeats 2000000 in
/-- **One coefficient** `-xⱼ` (`RatNeg`) and its pointer. -/
theorem neg_step {w : ℕ} (hw : 2 ≤ w) {n R L SOL : ℕ} {xs : List ℚ} {MR : ℕ → ℕ}
    {x₀ : Data 144} (hsol : VecAt w MR SOL (fun j : Fin n => xs.getD j.val 0) R)
    (hdig : ∀ j, ratDigits w (xs.getD j 0) ≤ L)
    (hx₀sol : x₀.regs sol = SOL) (hx₀out : x₀.regs out = R + 1)
    (hx₀β : x₀.regs beta = radix w) (hx₀one : x₀.regs one = 1) (hx₀deg : x₀.regs deg = n)
    (hfit : Fits w (R + n + 2 + n * RatNeg.alloc L))
    (y : Data 144) (hy : NegInv w n R (RatNeg.alloc L) xs MR x₀ y)
    (hcond : (Cond.lt i deg).Holds y) :
    ∃ y', ExecWithin w negBody y y' (RatNeg.time L + 12) ∧
      NegInv w n R (RatNeg.alloc L) xs MR x₀ y' ∧ n - y'.regs i < n - y.regs i := by
  obtain ⟨hfz, hin, hMR, hF₁, hF₂, hent⟩ := hy
  obtain ⟨j, hjv⟩ : ∃ j, y.regs i = j := ⟨_, rfl⟩
  have k : ∀ q : Fin 144, 124 ≤ q.val → q ∉ negRegs → y.regs q = x₀.regs q := hfz
  have r_deg : y.regs deg = n := (k deg (by decide) (by decide)).trans hx₀deg
  rw [Cond.holds_lt, r_deg, hjv] at hcond
  rw [hjv] at hin hF₂ hent
  obtain ⟨Fc, hFc⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFc] at hF₁ hF₂ hent
  have r_sol : y.regs sol = SOL := (k sol (by decide) (by decide)).trans hx₀sol
  have r_out : y.regs out = R + 1 := (k out (by decide) (by decide)).trans hx₀out
  have r_β : y.regs beta = radix w := (k beta (by decide) (by decide)).trans hx₀β
  have r_one : y.regs one = 1 := (k one (by decide) (by decide)).trans hx₀one
  obtain ⟨hsn, hslen, hsent⟩ := hsol
  have hye : y.mem (SOL + 1 + j) = MR (SOL + 1 + j) := hMR _ (by omega)
  have hRj : RatAt w y.mem (MR (SOL + 1 + j)) (xs.getD j 0) Fc := by
    have := hsent ⟨j, hcond⟩
    exact (this.mono_mem fun a ha => hMR a (by omega)).mono (by omega)
  have hstep : (j + 1) * RatNeg.alloc L = j * RatNeg.alloc L + RatNeg.alloc L := Nat.succ_mul _ _
  have hle : (j + 1) * RatNeg.alloc L ≤ n * RatNeg.alloc L := Nat.mul_le_mul_right _ (by omega)
  have hA : RatNeg.alloc (ratDigits w (xs.getD j 0)) ≤ RatNeg.alloc L := by
    unfold RatNeg.alloc; have := hdig j; omega
  have hT : RatNeg.time (ratDigits w (xs.getD j 0)) ≤ RatNeg.time L := by
    unfold RatNeg.time; have := hdig j; omega
  have hf1 : Fits w (SOL + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (SOL + 1 + j) := hfit.of_le (by omega)
  unfold negBody
  wram_exec [r_sol, r_one, hjv, hye, r_β, hFc]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (RatNeg.exec hw (x₁.comap (natBank (k := 77) (n := 144) (by norm_num)))
    (q := xs.getD j 0) (f := Fc)
    (by show x₁.regs ngBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs ngFrontier = Fc; subst hx₁; wram_simp)
    (by show RatAt w x₁.mem (x₁.regs ngPa) _ Fc; rw [em₁]; subst hx₁; wram_simp; exact hRj)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hN₁, hp₀, hp₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs ngRes = Fc := hres₁
  obtain ⟨F₁, hF₁def⟩ : ∃ F, y₁.regs ngFrontier = F := ⟨_, rfl⟩
  have hN₁' : RatAt w y₁.mem Fc (-(xs.getD j 0)) F₁ := hF₁def ▸ hN₁
  have hhi₁' : F₁ ≤ Fc + RatNeg.alloc (ratDigits w (xs.getD j 0)) := hF₁def ▸ hhi₁
  have hlo₁' : Fc + 1 < F₁ := hN₁'.1
  have hm₁ : ∀ a < Fc, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 144, 77 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h₁ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁₉, c₂₀, c₂₁⟩ := bank_ne hq
    rw [g₁ q (by omega)]; subst hx₁; wram_simp
  have k₁out : y₁.regs out = R + 1 := (k₁ out (by decide) (by decide)).trans r_out
  have k₁i : y₁.regs i = j := (k₁ i (by decide) (by decide)).trans hjv
  have k₁one : y₁.regs one = 1 := (k₁ one (by decide) (by decide)).trans r_one
  have hfj : Fits w (R + 1 + j) := hfit.of_le (by omega)
  have hfj1 : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hr₁, hF₁def, k₁out, k₁i, k₁one]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, fun a ha => ?_, by wram_simp; omega,
    by wram_simp; omega, ?_⟩, by wram_simp; omega⟩
  · have hS' := hS
    simp only [negRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hS'
    wram_simp; rw [k₁ q hq b₂]; exact k q hq hS
  · wram_simp; rw [hm₁ a (by omega)]; exact hMR a ha
  · wram_simp
    exact neg_entries hent hm₁ hcond hF₁ hN₁' hp₀ hp₁

/-- The last part of the coefficient vector: a fresh `1` and its pointer. -/
theorem tail_exec {w : ℕ} (y : Data 144) {T R n : ℕ} (hF : y.regs frontier = T)
    (hout : y.regs out = R + 1) (hdeg : y.regs deg = n) (hone : y.regs one = 1)
    (hzero : y.regs zero = 0) (htwo : y.regs two = 2) (hRT : R + 1 + n < T)
    (hfit : Fits w (T + 5)) :
    ∃ y', ExecWithin w postTail y y' 15 ∧ y'.regs frontier = T + 5 ∧
      y'.mem T = T + 2 ∧ y'.mem (T + 1) = T + 3 ∧ y'.mem (T + 2) = 0 ∧ y'.mem (T + 3) = 1 ∧
      y'.mem (T + 4) = 1 ∧ y'.mem (R + 1 + n) = T ∧
      (∀ a < T, a ≠ R + 1 + n → y'.mem a = y.mem a) ∧
      ∀ q : Fin 144, q ≠ frontier → q ≠ t → q ≠ s → q ≠ i → y'.regs q = y.regs q := by
  have h1 : Fits w (T + 1) := hfit.of_le (by omega)
  have h2 : Fits w (T + 2) := hfit.of_le (by omega)
  have h3 : Fits w (T + 2 + 1) := hfit.of_le (by omega)
  have h4 : Fits w (T + 2 + 1 + 1) := hfit.of_le (by omega)
  have h5 : Fits w (T + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have h6 : Fits w (R + 1 + n) := hfit.of_le (by omega)
  unfold postTail
  wram_exec [hF, htwo, hone, hzero, hout, hdeg]
  refine ⟨by iso_simp_omega, by iso_simp_omega, by iso_simp_omega, by iso_simp_omega,
    by iso_simp_omega, by iso_simp_omega, by iso_simp_omega, fun a ha hne => by iso_simp_omega,
    fun q h₁ h₂ h₃ h₄ => by wram_simp⟩

/-- **The coefficient vector** from the negated coefficients, the `1` and the pointer cells. -/
theorem post_vecAt {w : ℕ} (hw : 2 ≤ w) {m M : ℕ → ℕ} {R n T : ℕ} {xs : List ℚ}
    (hR : M R = n + 1) (hT : R + n + 2 ≤ T)
    (hent : ∀ j < n, R + n + 2 ≤ m (R + 1 + j) ∧ m (R + 1 + j) ≤ m (m (R + 1 + j)) ∧
      m (R + 1 + j) ≤ m (m (R + 1 + j) + 1) ∧ RatAt w m (m (R + 1 + j)) (-(xs.getD j 0)) T)
    (hMm : ∀ a < T, a ≠ R + 1 + n → M a = m a) (hMp : M (R + 1 + n) = T)
    (h₀ : M T = T + 2) (h₁ : M (T + 1) = T + 3) (h₂ : M (T + 2) = 0) (h₃ : M (T + 3) = 1)
    (h₄ : M (T + 4) = 1) :
    VecAt w M R (fun j : Fin (n + 1) => if (j : ℕ) < n then -(xs.getD j 0) else 1) (T + 5) := by
  refine ⟨by omega, hR, fun j => ?_⟩
  by_cases hj : (j : ℕ) < n
  · simp only [hj, ite_true]
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hent j hj
    have hc : M (R + 1 + j) = m (R + 1 + j) := hMm _ (by omega) (by omega)
    rw [hc]
    have he1 : m (R + 1 + j) + 1 < T := e₄.1
    have hu : RatAt w (Function.update m (R + 1 + n) T) (m (R + 1 + j)) (-(xs.getD j 0)) T :=
      RatVec.ratAt_update_of_lt e₄ e₂ e₃ (by omega)
    refine (hu.mono_mem fun a ha => ?_).mono (by omega)
    by_cases ha' : a = R + 1 + n
    · rw [ha', hMp, Function.update_self]
    · rw [hMm a ha ha', Function.update_of_ne ha']
  · simp only [hj, ite_false]
    have hjn : (j : ℕ) = n := by have := j.2; omega
    rw [hjn, hMp]
    exact GramRealizeW.ratAt_one hw h₀ h₁ h₂ h₃ h₄ le_rfl

set_option maxHeartbeats 2000000 in
/-- **The coefficient vector on the word RAM**: `(-x) ++ [1]` for the solution `x` with `n`
entries at `sol` below the frontier `R`, at `R`. -/
theorem post_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 144) {n L R SOL : ℕ} {xs : List ℚ}
    (hbeta : y.regs beta = radix w) (hF : y.regs frontier = R) (hdeg : y.regs deg = n)
    (hsolr : y.regs sol = SOL) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (htwo : y.regs two = 2)
    (hsol : VecAt w y.mem SOL (fun j : Fin n => xs.getD j.val 0) R)
    (hdig : ∀ j, ratDigits w (xs.getD j 0) ≤ L)
    (hfit : Fits w (R + (n + 2 + n * RatNeg.alloc L + 5))) :
    ∃ y', ExecWithin w post y y' (n * (RatNeg.time L + 14) + 30) ∧
      y'.regs res = R ∧
      VecAt w y'.mem R (fun j : Fin (n + 1) => if (j : ℕ) < n then -(xs.getD j 0) else 1)
        (y'.regs frontier) ∧
      R ≤ y'.regs frontier ∧ y'.regs frontier ≤ R + (n + 2 + n * RatNeg.alloc L + 5) ∧
      (∀ a < R, y'.mem a = y.mem a) ∧
      ∀ q : Fin 144, 124 ≤ q.val → q ≠ frontier → q ≠ res → q ≠ out → q ≠ t → q ≠ s →
        q ≠ i → y'.regs q = y.regs q := by
  have hn1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hR1 : Fits w (R + 1) := hfit.of_le (by omega)
  have hRn : Fits w (R + 1 + (n + 1)) := hfit.of_le (by omega)
  unfold post
  wram_exec [hF, hdeg, hone]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀R : x₀.mem R = n + 1 := by subst hx₀; iso_simp_omega
  have hx₀m : ∀ a < R, x₀.mem a = y.mem a := fun a ha => by subst hx₀; iso_simp_omega
  have hx₀i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have hx₀fr : x₀.regs frontier = R + 1 + (n + 1) := by subst hx₀; wram_simp
  have hx₀out : x₀.regs out = R + 1 := by subst hx₀; wram_simp
  have hx₀res : x₀.regs res = R := by subst hx₀; wram_simp
  have hx₀k : ∀ q : Fin 144, q ≠ frontier → q ≠ res → q ≠ out → q ≠ t → q ≠ i →
      x₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hx₀; wram_simp
  have hI : NegInv w n R (RatNeg.alloc L) xs x₀.mem x₀ x₀ :=
    ⟨fun _ _ _ => rfl, by rw [hx₀i]; omega, fun _ _ => rfl, by rw [hx₀fr]; omega,
      by rw [hx₀fr, hx₀i]; omega, fun j hj => absurd hj (by rw [hx₀i]; omega)⟩
  have hsol₀ : VecAt w x₀.mem SOL (fun j : Fin n => xs.getD j.val 0) R :=
    hsol.mono_mem fun a ha => hx₀m a ha
  obtain ⟨y₁, hy₁, hI₁, hstop⟩ := ExecWithin.loop_invariant (cond := .lt i deg) (body := negBody)
    (NegInv w n R (RatNeg.alloc L) xs x₀.mem x₀) (fun y => n - y.regs i)
    (fun y hy hc => neg_step hw hsol₀ hdig
      ((hx₀k sol (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsolr)
      hx₀out ((hx₀k beta (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbeta)
      ((hx₀k one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone)
      ((hx₀k deg (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdeg)
      (hfit.of_le (by omega)) y hy hc) hI
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hfz, hin, hMR, hF₁, hF₂, hent⟩ := hI₁
  have k₁ : ∀ q : Fin 144, 124 ≤ q.val → q ∉ negRegs → y₁.regs q = x₀.regs q := hfz
  have r_deg : y₁.regs deg = n := (k₁ deg (by decide) (by decide)).trans
    ((hx₀k deg (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdeg)
  rw [Cond.holds_lt, r_deg] at hstop
  have hi : y₁.regs i = n := by omega
  rw [hi] at hF₂ hent
  obtain ⟨T, hT⟩ : ∃ T, y₁.regs frontier = T := ⟨_, rfl⟩
  rw [hT] at hF₁ hF₂ hent
  have hstepT : T + 5 ≤ R + (n + 2 + n * RatNeg.alloc L + 5) := by omega
  wram_call (tail_exec y₁ (T := T) (R := R) (n := n) hT
    ((k₁ out (by decide) (by decide)).trans hx₀out) r_deg
    ((k₁ one (by decide) (by decide)).trans
      ((hx₀k one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone))
    ((k₁ zero (by decide) (by decide)).trans
      ((hx₀k zero (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero))
    ((k₁ two (by decide) (by decide)).trans
      ((hx₀k two (by decide) (by decide) (by decide) (by decide) (by decide)).trans htwo))
    (by omega) (hfit.of_le hstepT))
    with y₂ ⟨hF₂', c₀, c₁, c₂, c₃, c₄, cp, hMm, hk₂⟩
  have hR₂ : y₂.mem R = n + 1 := by
    rw [hMm R (by omega) (by omega), hMR R (by omega), hx₀R]
  have hTm : (n - x₀.regs i) * (RatNeg.time L + 12 + 2) = n * (RatNeg.time L + 14) := by
    rw [hx₀i, Nat.sub_zero]
  refine ⟨by omega, ?_, ?_, by rw [hF₂']; omega, by rw [hF₂']; omega, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · rw [hk₂ res (by decide) (by decide) (by decide) (by decide),
      k₁ res (by decide) (by decide), hx₀res]
  · rw [hF₂']
    exact post_vecAt hw hR₂ hF₁ hent hMm cp c₀ c₁ c₂ c₃ c₄
  · rw [hMm a (by omega) (by omega), hMR a (by omega), hx₀m a ha]
  · have hS : q ∉ negRegs := by
      simp only [negRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h₁, h₄, h₅, h₆⟩
    rw [hk₂ q h₁ h₄ h₅ h₆, k₁ q hq hS, hx₀k q h₁ h₂ h₃ h₄ h₆]

set_option maxHeartbeats 4000000 in
/-- **The minimal polynomial on the word RAM (Lemma 15, minimal polynomials).** For a `d × d`
rational matrix `z`, flattened (`flatEquiv`) as a vector at `pz` below the frontier `f`, `d` in
`dd`, the radix in `beta` and `w / 2` in `half`, and a bound `2 ^ b` on the numerators and
denominators of the entries of `z^0, …, z^d`, the program leaves `minpolyDeg z` in `deg` and in
`res` the address of the vector of `minpolyCoeffs z` (`minpolyDeg z + 1` entries, read with
`getD`), at or above `f`, within `time d b` instructions and `alloc d b` cells. Memory below
`f`, the radix, `half`, `pz` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 144) {d : ℕ} {z : Mat d} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w program x y (time d b) ∧ y.regs deg = minpolyDeg z ∧ f ≤ y.regs res ∧
      VecAt w y.mem (y.regs res)
        (fun j : Fin (minpolyDeg z + 1) => (minpolyCoeffs z).getD j.val 0) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pz = x.regs pz ∧ y.regs dd = d := by
  obtain ⟨pZ, hpZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hpZ] at hz ⊢
  have hal : alloc d b = IsoIdW.alloc d + 2 + (d + 1) * bodyAlloc d b +
      (d + 2 + d * RatNeg.alloc (solBits d b) + 5) := rfl
  have hti : time d b = IsoIdW.time d + (d + 1) * (bodyTime d b + 2) +
      d * (RatNeg.time (solBits d b) + 14) + 70 := rfl
  have hnd := IsoMinpoly.minpolyDeg_le z
  have hnA : minpolyDeg z * RatNeg.alloc (solBits d b) ≤ d * RatNeg.alloc (solBits d b) :=
    Nat.mul_le_mul_right _ hnd
  have hnT : minpolyDeg z * (RatNeg.time (solBits d b) + 14) ≤
      d * (RatNeg.time (solBits d b) + 14) := Nat.mul_le_mul_right _ hnd
  have hnE : (minpolyDeg z + 1) * bodyAlloc d b ≤ (d + 1) * bodyAlloc d b :=
    Nat.mul_le_mul_right _ (by omega)
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (init_exec hw x (z := z) hf hdd (hfit.of_le (by omega)))
    with x₀ ⟨hL₀, hc₀, hF₀, hm₀, hkk₀, hdp1₀, hone₀, hzero₀, htwo₀, hr₀⟩
  set F₀ := f + (IsoIdW.alloc d + 2) with hF₀def
  have r : ∀ q : Fin 144, 124 ≤ q.val → q ∉ initRegs → x₀.regs q = x.regs q := hr₀
  have hI : Inv w z F₀ (bodyAlloc d b) x₀.mem x₀ x₀ :=
    ⟨fun _ _ _ => rfl, by rw [hF₀], fun _ _ => rfl,
      Or.inl ⟨0, hkk₀, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _),
        hL₀, hc₀, by rw [hF₀]; omega⟩⟩
  have hfit' : Fits w (F₀ + (d + 1) * bodyAlloc d b) := hfit.of_le (by omega)
  have hdfit : Fits w (d + 1) := hfit.of_le (by omega)
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt kk dp1)
    (body := ram[ ⟪body⟫ ]) (Inv w z F₀ (bodyAlloc d b) x₀.mem x₀)
    (fun y => d + 1 - y.regs kk)
    (fun y hy hc => body_step hw (pZ := pZ) (M₀ := x₀.mem) (x₀ := x₀)
      ((hz.mono_mem fun a ha => hm₀ a ha).mono (by omega)) hbits
      (by rw [r pz (by decide) (by decide), hpZ]) (by rw [r dd (by decide) (by decide), hdd])
      (by rw [r beta (by decide) (by decide), hbeta])
      (by rw [r half (by decide) (by decide), hhalf]) hdp1₀ hone₀ hfit' hdfit y hy hc) hI
  refine WP.seq (WP.of_execWithin hy ?_)
  obtain ⟨hfz, hFy₀, hMy, hmode⟩ := hIy
  have hydp1 : y.regs dp1 = d + 1 := (hfz dp1 (by decide) (by decide)).trans hdp1₀
  rw [Cond.holds_lt, hydp1] at hstop
  rcases hmode with ⟨kv, hkv, hkd, -, -, -, -⟩ | ⟨hkk, hdeg, xs, hxs, hlen, hV, hFy⟩
  · omega
  obtain ⟨R, hR⟩ : ∃ R, y.regs frontier = R := ⟨_, rfl⟩
  rw [hR] at hV hFy hFy₀
  have hdig : ∀ j, ratDigits w (xs.getD j 0) ≤ solBits d b := fun j =>
    (IsoComm.ratBits_le_of_le hw (IsoMinpoly.sol_bound z hnd hbits hxs j)).2
  have ry : ∀ q : Fin 144, 124 ≤ q.val → q ∉ loopRegs → q ∉ initRegs → y.regs q = x.regs q :=
    fun q hq h₁ h₂ => (hfz q hq h₁).trans (r q hq h₂)
  have hTl : (d + 1 - x₀.regs kk) * (bodyTime d b + 2) = (d + 1) * (bodyTime d b + 2) := by
    rw [hkk₀, Nat.sub_zero]
  wram_call (post_exec hw y (n := minpolyDeg z) (L := solBits d b) (R := R) (SOL := y.regs sol)
    (xs := xs) (by rw [ry beta (by decide) (by decide) (by decide), hbeta]) hR hdeg rfl
    ((hfz one (by decide) (by decide)).trans hone₀)
    ((hfz zero (by decide) (by decide)).trans hzero₀)
    ((hfz two (by decide) (by decide)).trans htwo₀) hV hdig (hfit.of_le (by omega)))
    with y₂ ⟨hres₂, hV₂, hlo₂, hhi₂, hm₂, hk₂⟩
  have hfun : (fun j : Fin (minpolyDeg z + 1) => (minpolyCoeffs z).getD j.val 0) =
      fun j : Fin (minpolyDeg z + 1) => if (j : ℕ) < minpolyDeg z then -(xs.getD j 0) else 1 :=
    funext fun j => IsoMinpoly.minpolyCoeffs_getD z hxs hlen j j.2
  refine ⟨by omega, ?_, by rw [hres₂]; omega, by rw [hres₂, hfun]; exact hV₂, by omega, by omega,
    fun a ha => by rw [hm₂ a (by omega), hMy a (by omega), hm₀ a ha], ?_, ?_, ?_, ?_⟩
  · rw [hk₂ deg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hdeg]
  · rw [hk₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ry beta (by decide) (by decide) (by decide), hbeta]
  · rw [hk₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ry half (by decide) (by decide) (by decide), hhalf]
  · rw [hk₂ pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ry pz (by decide) (by decide) (by decide), hpZ]
  · rw [hk₂ dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), ry dd (by decide) (by decide) (by decide), hdd]

/-- **The minimal polynomial for a matrix of bounded height.** If `D • z` is an integer matrix
with entries at most `N` (`IsoAlg.Scaled z D N`, `D ≥ 1`), the hypothesis of `exec` holds with
`b = wordBits d D N d`, since `z^i` is a word of length `i ≤ d` in `[z]`
(`IsoAlg.IsWord.num_den_le_two_pow`). -/
theorem exec_scaled {w : ℕ} (hw : 2 ≤ w) (x : Data 144) {d : ℕ} {z : Mat d} {D N f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hD : 0 < D) (hzs : IsoAlg.Scaled z D N)
    (hfit : Fits w (f + alloc d (IsoAlg.wordBits d D N d))) :
    ∃ y, ExecWithin w program x y (time d (IsoAlg.wordBits d D N d)) ∧
      y.regs deg = minpolyDeg z ∧ f ≤ y.regs res ∧
      VecAt w y.mem (y.regs res)
        (fun j : Fin (minpolyDeg z + 1) => (minpolyCoeffs z).getD j.val 0) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d (IsoAlg.wordBits d D N d) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pz = x.regs pz ∧ y.regs dd = d :=
  exec hw x hbeta hhalf hf hdd hz
    (fun i hi r s => ((IsoMinpoly.isWord_pow z i).mono hi).num_den_le_two_pow hD
      (fun g hg => by rw [List.mem_singleton.1 hg]; exact hzs) r s) hfit

/-- **The minimal polynomial on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 144 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {z : Mat d} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d z) f)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d b) ∧ y.regs (g deg) = minpolyDeg z ∧
      f ≤ y.regs (g res) ∧
      VecAt w y.mem (y.regs (g res))
        (fun j : Fin (minpolyDeg z + 1) => (minpolyCoeffs z).getD j.val 0)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pz) = x.regs (g pz) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hz hbits hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IsoMinpolyW

end SingleExponentialLIP.WordRAM
