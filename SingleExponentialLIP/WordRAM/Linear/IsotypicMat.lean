import SingleExponentialLIP.WordRAM.Linear.IsotypicKer

/-!
# Flattened rational matrices on the word RAM (for Lemma 15)

The Level-F computation of Lemma 15 (`Algorithm/Isotypic.lean`) works with square rational
matrices `Mat d`, flattened row-major by `flatEquiv d` into vectors of length `d * d` for the rank
tests and the linear systems. This file fixes their word-RAM representation and implements the
basic operations, refining Level F exactly. No numbered statement of the paper is proved here.

## Representation

* A matrix `A : Mat d` is the vector `flatEquiv d A` (`VecAt`: the length `d * d`, then pointers
  to the entries `A i j` at the index `i * d + j`, `flat_apply`).
* `IsoMat.MatListAt w m p B f`: a list `B` of matrices as the list of their flattened vectors
  (`VecListAt` of `(B.map (flatEquiv d)).get`).

## Programs

* `IsoMatMulW` (107 registers; `RatDot.core` in the bank `0, …, 89`): the product `A * B`. Entry
  `e = i d + j` is the dot product of the row `i` of `A` (a pointer array inside the vector of `A`,
  `ptrsAt_flat_row`) with the column `j` of `B`, whose `d` pointers are gathered at the frontier.
* `IsoIdW` (14 registers): the identity matrix, pointing to one rational `0` and one rational `1`.
* `IsoRowTabW` (15 registers): the rational table whose rows are the vectors of a list
  (`IsoMat.tab`; for a list of flattened matrices it is the `rowTable` of `notInSpan`).
* `IsoAppendW` (14 registers): the list `L ++ [v]` at the frontier (a copy of the pointers of `L`
  and the pointer of `v`).

All outputs are fresh blocks at or above the initial frontier, and the outputs of `IsoMatMulW`
and `IsoIdW` lie entirely above it (`VecAbove`), so they survive writes below it.

## Costs

* `IsoMatMulW.time d β ℓ = d² (bodyTime d β ℓ + 2) + 10` with
  `bodyTime d β ℓ = 11 d + RatDot.coreTime d β ℓ + 20`, `IsoMatMulW.alloc d β ℓ =
  d² + 1 + d² (d + 1 + RatDot.alloc d β ℓ)`, for entries of at most `β` bits and `ℓ` digits.
* `IsoIdW.time d = 10 d² + 40`, `IsoIdW.alloc d = d² + 12`.
* `IsoRowTabW.time n k = 12 n k + 16`, `IsoRowTabW.alloc n k = n k + 2`.
* `IsoAppendW.time n = 8 n + 20`, `IsoAppendW.alloc n = n + 3`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm.Isotypic

/-! ### Level F: flattened matrices -/

namespace IsoMat

/-- Row-major indices: `(a D + b) / D = a` and `(a D + b) % D = b` for `b < D`. -/
theorem div_mod_idx {D a b : ℕ} (hb : b < D) : (a * D + b) / D = a ∧ (a * D + b) % D = b := by
  have hD : 0 < D := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The row-major index of an entry is below `d * d`. -/
theorem idx_lt_sq {d : ℕ} (i k : Fin d) : (i : ℕ) * d + k < d * d := by
  have hi := i.2
  have hk := k.2
  have : (i : ℕ) * d + k < (i + 1) * d := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi)

/-- **The entries of a flattened matrix.** The entry `i * d + k` of `flatEquiv d A` is
`A i k`. -/
theorem flat_apply {d : ℕ} (A : Mat d) (i k : Fin d) :
    flatEquiv d A ⟨i * d + k, idx_lt_sq i k⟩ = A i k := by
  rw [flatEquiv_apply]
  obtain ⟨h₁, h₂⟩ := div_mod_idx (D := d) (a := i) k.2
  congr 1 <;> apply Fin.ext
  · rw [finProdFinEquiv_symm_apply, Fin.coe_divNat]; exact h₁
  · rw [finProdFinEquiv_symm_apply, Fin.coe_modNat]; exact h₂

/-- The entry `e` of a flattened matrix is the entry `(e / d, e % d)`. -/
theorem flat_apply' {d : ℕ} (A : Mat d) (e : Fin (d * d)) :
    flatEquiv d A e = A e.divNat e.modNat := by
  rw [flatEquiv_apply, finProdFinEquiv_symm_apply]

/-- **The entries of a flattened product**: the entry `e` of `A * B` is the dot product of the
row `e / d` of `A` with the column `e % d` of `B`. -/
theorem flat_mul_apply {d : ℕ} (A B : Mat d) (e : Fin (d * d)) :
    flatEquiv d (A * B) e = (fun k => A e.divNat k) ⬝ᵥ (fun k => B k e.modNat) := by
  rw [flat_apply', Matrix.mul_apply]
  rfl

/-- The entries of the flattened identity. -/
theorem flat_one_apply {d : ℕ} (e : Fin (d * d)) :
    flatEquiv d (1 : Mat d) e = if (e : ℕ) / d = (e : ℕ) % d then 1 else 0 := by
  rw [flat_apply', Matrix.one_apply]
  by_cases h : (e : ℕ) / d = (e : ℕ) % d
  · rw [ite_eq_left (Fin.ext (by rw [Fin.coe_divNat, Fin.coe_modNat]; exact h)), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (by rw [← Fin.coe_divNat, ← Fin.coe_modNat, h'])),
      ite_eq_right h]

/-- A list `B` of `d × d` matrices at `p`: the list of the flattened vectors
`flatEquiv d (B.get i)` (`VecListAt`; the vector length is `d * d`). -/
def MatListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {d : ℕ} (B : List (Mat d)) (f : ℕ) : Prop :=
  VecListAt w m p (B.map (flatEquiv d)).get f

/-- The rational table whose rows are the vectors `V i` (for the flattened matrices of a list,
the `rowTable` of `notInSpan`). -/
def tab {n k : ℕ} (V : Fin n → Fin k → ℚ) : RatTable :=
  ⟨n, k, List.ofFn fun i => List.ofFn (V i)⟩

/-- The entries of `tab V`. -/
theorem tab_entry {n k : ℕ} (V : Fin n → Fin k → ℚ) {i j : ℕ} (hi : i < n) (hj : j < k) :
    (tab V).entry i j = V ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [tab, RatTable.entry, hi, hj]

/-- `tab V` is rectangular. -/
theorem wellFormed_tab {n k : ℕ} (V : Fin n → Fin k → ℚ) : (tab V).WellFormed := by
  refine ⟨by simp [tab], fun r hr => ?_⟩
  simp only [tab, List.mem_ofFn] at hr
  obtain ⟨l, rfl⟩ := hr
  simp [tab]

/-- **`notInSpanMat` through the tables of the flattened lists.** -/
theorem notInSpanMat_eq {d : ℕ} (B : List (Mat d)) (c : Mat d) :
    notInSpanMat B c = decide (ratRank (tab (B.map (flatEquiv d)).get) <
      ratRank (tab (B.map (flatEquiv d) ++ [flatEquiv d c]).get)) := rfl

end IsoMat

/-! ### Pointer arrays inside flattened matrices -/

/-- The row `i` of a flattened matrix at `p` is the pointer array at `p + i * d`. -/
theorem ptrsAt_flat_row {w : ℕ} {m : ℕ → ℕ} {p d f : ℕ} {A : Mat d}
    (h : VecAt w m p (flatEquiv d A) f) (i : Fin d) :
    RatVec.PtrsAt w m (p + i * d) (fun k : Fin d => A i k) f := by
  obtain ⟨hp, -, hA⟩ := h
  have hi : (i : ℕ) * d + d ≤ d * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.2)
    rwa [Nat.succ_mul] at this
  refine ⟨by omega, fun k => ?_⟩
  have e : p + i * d + 1 + k = p + 1 + ((i : ℕ) * d + k) := by omega
  rw [e]
  have := hA ⟨i * d + k, IsoMat.idx_lt_sq i k⟩
  rwa [IsoMat.flat_apply] at this

/-! ### The product of two matrices -/

namespace IsoMatMulW

open RatVec

/-- The first array of `RatDot.core` (bank register `RatDot.pa`). -/
abbrev dPa : Fin 107 := 77
/-- The second array of `RatDot.core` (bank register `RatDot.pb`). -/
abbrev dPb : Fin 107 := 78
/-- The length of `RatDot.core` (bank register `RatDot.len`). -/
abbrev dLen : Fin 107 := 79
/-- The radix of `RatDot.core` (bank register `RatDot.beta`). -/
abbrev dBeta : Fin 107 := 80
/-- The half width of `RatDot.core` (bank register `RatDot.half`). -/
abbrev dHalf : Fin 107 := 81
/-- The frontier of `RatDot.core` (bank register `RatDot.frontier`). -/
abbrev dFrontier : Fin 107 := 82
/-- The result of `RatDot.core` (bank register `RatDot.res`). -/
abbrev dRes : Fin 107 := 83
/-- The address of the first matrix `A` (preserved). -/
abbrev pa : Fin 107 := 90
/-- The address of the second matrix `B` (preserved). -/
abbrev pb : Fin 107 := 91
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 107 := 92
/-- The radix (preserved). -/
abbrev beta : Fin 107 := 93
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 107 := 94
/-- The frontier. -/
abbrev frontier : Fin 107 := 95
/-- The result: the address of the product, the initial frontier. -/
abbrev res : Fin 107 := 96
/-- Constant one. -/
abbrev one : Fin 107 := 97
/-- The number `d * d` of entries. -/
abbrev len : Fin 107 := 98
/-- The entry `e`. -/
abbrev e : Fin 107 := 99
/-- The row `i = e / d`. -/
abbrev ii : Fin 107 := 100
/-- The column `j = e % d`. -/
abbrev jj : Fin 107 := 101
/-- The base of the gathered column. -/
abbrev col : Fin 107 := 102
/-- The index of the gathering loop. -/
abbrev kk : Fin 107 := 103
/-- Scratch. -/
abbrev t : Fin 107 := 104
/-- Scratch. -/
abbrev s : Fin 107 := 105
/-- The address `f + 1` of the pointer cells of the product. -/
abbrev out : Fin 107 := 106

/-- Gather one pointer of the column `j` of `B`: the pointer to `B k j` into the cell
`col + 1 + k`. -/
def gather : Code .standard 107 := ram[
  t ← kk * dd; t ← t + jj; t ← pb + t; t ← t + one; t ← *t;
  s ← col + one; s ← s + kk; *s ← t; kk ← kk + one ]

/-- The column `j` of `B` as a pointer array at the frontier (`d + 1` cells). -/
def column : Code .standard 107 := ram[
  col ← frontier; t ← dd + one; frontier ← frontier + t; kk ← #0;
  while kk < dd do [ ⟪gather⟫ ] ]

/-- Entry `e = i d + j`: the column `j` of `B`, the dot product of the row `i` of `A` with it
(`RatDot.core`), and its pointer into the cell `f + 1 + e`. -/
def body : Code .standard 107 := ram[
  ii ← e / dd; jj ← e % dd; ⟪column⟫;
  t ← ii * dd; dPa ← pa + t; dPb ← col; dLen ← dd; dBeta ← beta; dHalf ← half;
  dFrontier ← frontier;
  ⟪RatDot.core.rename (natBank (by norm_num))⟫;
  t ← dRes; s ← out + e; *s ← t; frontier ← dFrontier; e ← e + one ]

/-- **The product `A * B`** of two flattened `d × d` matrices: the length cell and the `d * d`
pointer cells at the frontier, then `body` for every entry. -/
def program : Code .standard 107 := ram[
  one ← #1; len ← dd * dd; res ← frontier; *res ← len; t ← len + one; frontier ← frontier + t;
  out ← res + one; e ← #0;
  while e < len do [ ⟪body⟫ ] ]

/-- The instruction bound of an entry, for entries of at most `β` bits and `ℓ` digits. -/
def bodyTime (d β ℓ : ℕ) : ℕ := 11 * d + RatDot.coreTime d β ℓ + 20

/-- The cells allocated by an entry: the gathered column and a dot product. -/
def bodyAlloc (d β ℓ : ℕ) : ℕ := d + 1 + RatDot.alloc d β ℓ

/-- The instruction bound, for `d × d` matrices with entries of at most `β` bits and `ℓ`
digits. -/
def time (d β ℓ : ℕ) : ℕ := d * d * (bodyTime d β ℓ + 2) + 10

/-- The cells allocated at the frontier: the product and the entries. -/
def alloc (d β ℓ : ℕ) : ℕ := d * d + 1 + d * d * bodyAlloc d β ℓ

/-- The invariant of the gathering loop after `k` rounds, for the data `y₀` at its start and the
pointers `ptr` to gather into the cells after `C`. -/
def GInv (y₀ : Data 107) (C : ℕ) (ptr : ℕ → ℕ) (k : ℕ) (y : Data 107) : Prop :=
  (∀ r : Fin 107, 90 ≤ r.val → r ≠ t → r ≠ s → r ≠ kk → y.regs r = y₀.regs r) ∧
    (∀ k' < k, y.mem (C + 1 + k') = ptr k') ∧
    (∀ a, ¬(C + 1 ≤ a ∧ a < C + 1 + k) → y.mem a = y₀.mem a)

/-- **Gathering one pointer.** -/
theorem gather_exec {w : ℕ} (y₀ : Data 107) {m₀ : ℕ → ℕ} {pB C j d f : ℕ}
    (hpb : y₀.regs pb = pB) (hone : y₀.regs one = 1) (hjj : y₀.regs jj = j)
    (hcol : y₀.regs col = C) (hdd : y₀.regs dd = d)
    (hm₀ : ∀ a < f, y₀.mem a = m₀ a) (hfC : f ≤ C)
    (hadr : ∀ k < d, pB + (k * d + j) + 1 < f)
    (hfit : Fits w (C + 1 + d)) (y : Data 107)
    (hy : GInv y₀ C (fun k => m₀ (pB + (k * d + j) + 1)) (y.regs kk) y)
    (hlt : y.regs kk < d) :
    ∃ z, ExecWithin w gather y z 9 ∧
      GInv y₀ C (fun k => m₀ (pB + (k * d + j) + 1)) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have ha := hadr k hlt
  have r_pb : y.regs pb = pB := by
    rw [hregs pb (by decide) (by decide) (by decide) (by decide), hpb]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r_jj : y.regs jj = j := by
    rw [hregs jj (by decide) (by decide) (by decide) (by decide), hjj]
  have r_col : y.regs col = C := by
    rw [hregs col (by decide) (by decide) (by decide) (by decide), hcol]
  have r_dd : y.regs dd = d := by
    rw [hregs dd (by decide) (by decide) (by decide) (by decide), hdd]
  have c₁ : y.mem (pB + (k * d + j) + 1) = m₀ (pB + (k * d + j) + 1) := by
    rw [hrest _ (by omega), hm₀ _ ha]
  have hf₁ : Fits w f := hfit.of_le (by omega)
  have hf₂ : Fits w (k * d) := hf₁.of_le (by omega)
  have hf₃ : Fits w (k * d + j) := hf₁.of_le (by omega)
  have hf₄ : Fits w (pB + (k * d + j)) := hf₁.of_le (by omega)
  have hf₅ : Fits w (C + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (C + 1 + k) := hfit.of_le (by omega)
  have hf₇ : Fits w (k + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => m₀ (pB + (k * d + j) + 1)) hpre hrest rfl
  unfold gather
  wram_exec [hk, r_dd, r_jj, r_pb, r_one, c₁, r_col]
  refine ⟨⟨fun r hr h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs r hr h₁ h₂ h₃

/-- **The column `j` of `B`** as a pointer array at the frontier `F`. -/
theorem column_exec {w : ℕ} (y : Data 107) {d : ℕ} {B : Mat d} {pB F f j : ℕ} (hj : j < d)
    (hpb : VecAt w y.mem pB (flatEquiv d B) f) (hfF : f ≤ F)
    (r_pb : y.regs pb = pB) (r_one : y.regs one = 1) (r_jj : y.regs jj = j)
    (r_dd : y.regs dd = d) (r_fr : y.regs frontier = F) (hfit : Fits w (F + (d + 1))) :
    ∃ z, ExecWithin w column y z (11 * d + 6) ∧ z.regs col = F ∧
      z.regs frontier = F + (d + 1) ∧
      PtrsAt w z.mem F (fun k : Fin d => B k ⟨j, hj⟩) (F + (d + 1)) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 107, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ s → r ≠ frontier → r ≠ kk →
        z.regs r = y.regs r := by
  have hpbn : pB + d * d < f := hpb.1
  have hd1 : Fits w (d + 1) := hfit.of_le (by omega)
  unfold column
  wram_exec [r_fr, r_dd, r_one]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀kk : y₀.regs kk = 0 := by subst hy₀; wram_simp
  have y₀col : y₀.regs col = F := by subst hy₀; wram_simp
  have y₀fr : y₀.regs frontier = F + (d + 1) := by subst hy₀; wram_simp
  have y₀m : y₀.mem = y.mem := by subst hy₀; rfl
  have y₀r : ∀ r : Fin 107, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ frontier → r ≠ kk →
      y₀.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄; subst hy₀; wram_simp
  have y₀pb : y₀.regs pb = pB := by
    rw [y₀r pb (by decide) (by decide) (by decide) (by decide) (by decide), r_pb]
  have y₀one : y₀.regs one = 1 := by
    rw [y₀r one (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have y₀jj : y₀.regs jj = j := by
    rw [y₀r jj (by decide) (by decide) (by decide) (by decide) (by decide), r_jj]
  have y₀dd : y₀.regs dd = d := by
    rw [y₀r dd (by decide) (by decide) (by decide) (by decide) (by decide), r_dd]
  have hm₀ : ∀ a < f, y₀.mem a = y.mem a := fun a _ => by rw [y₀m]
  have hadr : ∀ k < d, pB + (k * d + j) + 1 < f := by
    intro k hk
    have := IsoMat.idx_lt_sq (d := d) ⟨k, hk⟩ ⟨j, hj⟩
    simp only at this
    omega
  have hQ₀ : GInv y₀ F (fun k => y.mem (pB + (k * d + j) + 1)) (y₀.regs kk) y₀ :=
    ⟨fun r _ _ _ _ => rfl, fun k hk => by rw [y₀kk] at hk; omega, fun a _ => rfl⟩
  obtain ⟨y₁, hrun₁, ⟨q_regs, q_pre, q_out⟩, -⟩ := ExecWithin.loop_count (index := kk)
    (limit := dd) (N := d) (body := gather)
    (GInv y₀ F (fun k => y.mem (pB + (k * d + j) + 1)))
    (fun z hz => by rw [hz.1 dd (by decide) (by decide) (by decide) (by decide), y₀dd])
    (gather_exec y₀ y₀pb y₀one y₀jj y₀col y₀dd hm₀ hfF hadr (hfit.of_le (by omega)))
    (by omega) hQ₀
  rw [y₀kk, Nat.sub_zero] at hrun₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by
    rw [q_out a (by omega), y₀m]
  have hT : d * (9 + 2) + 2 + 4 = 11 * d + 6 := by ring
  refine WP.of_execWithin hrun₁ ⟨by omega, ?_, ?_, ?_, hm₁, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · rw [q_regs col (by decide) (by decide) (by decide) (by decide), y₀col]
  · rw [q_regs frontier (by decide) (by decide) (by decide) (by decide), y₀fr]
  · refine ⟨by omega, fun k => ?_⟩
    rw [q_pre k k.2]
    have e₁ : pB + ((k : ℕ) * d + j) + 1 = pB + 1 + ((k : ℕ) * d + j) := by omega
    beta_reduce
    rw [e₁]
    have hR := hpb.2.2 ⟨(k : ℕ) * d + ((⟨j, hj⟩ : Fin d) : ℕ), IsoMat.idx_lt_sq k ⟨j, hj⟩⟩
    rw [IsoMat.flat_apply] at hR
    exact (hR.mono_mem fun a ha => hm₁ a (by omega)).mono (by omega)
  · rw [q_regs r hr h₂ h₃ h₅, y₀r r hr h₁ h₂ h₄ h₅]

/-- The invariant of the outer loop after `e₀` entries. -/
def Inv (w : ℕ) (x : Data 107) {d : ℕ} (A B : Mat d) (f E e₀ : ℕ) (y : Data 107) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs dd = d ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs len = d * d ∧
    y.regs out = f + 1 ∧
    f + d * d + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + d * d + 1 + e₀ * E ∧
    y.mem f = d * d ∧
    (∀ e' : Fin (d * d), (e' : ℕ) < e₀ → f + d * d + 1 ≤ y.mem (f + 1 + e') ∧
      y.mem (f + 1 + e') + 2 ≤ y.mem (y.mem (f + 1 + e')) ∧
      y.mem (f + 1 + e') + 2 ≤ y.mem (y.mem (f + 1 + e') + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + e')) (flatEquiv d (A * B) e') (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One entry of the product.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 107) {d : ℕ} {A B : Mat d} {f β ℓ : ℕ}
    (hpa : VecAt w x.mem (x.regs pa) (flatEquiv d A) f)
    (hpb : VecAt w x.mem (x.regs pb) (flatEquiv d B) f)
    (hAb : ∀ i j, ratBits (A i j) ≤ β) (hAd : ∀ i j, ratDigits w (A i j) ≤ ℓ)
    (hBb : ∀ i j, ratBits (B i j) ≤ β) (hBd : ∀ i j, ratDigits w (B i j) ≤ ℓ)
    (hfit : Fits w (f + alloc d β ℓ)) (y : Data 107)
    (hy : Inv w x A B f (bodyAlloc d β ℓ) (y.regs e) y) (hlt : y.regs e < d * d) :
    ∃ z, ExecWithin w body y z (bodyTime d β ℓ) ∧
      Inv w x A B f (bodyAlloc d β ℓ) (y.regs e + 1) z ∧ z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pa, g_pb, g_dd, g_beta, g_half, g_res, g_one, g_len, g_out, hF0, hF, hk,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa g_pa
  rw [hpB] at hpb g_pb
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hlt; omega
    · exact h0
  have hi : e₀ / d < d := by rw [Nat.div_lt_iff_lt_mul hdpos]; exact hlt
  have hj : e₀ % d < d := Nat.mod_lt _ hdpos
  have hal : alloc d β ℓ = d * d + 1 + d * d * bodyAlloc d β ℓ := rfl
  have hba : bodyAlloc d β ℓ = d + 1 + RatDot.alloc d β ℓ := rfl
  have hbt : bodyTime d β ℓ = 11 * d + RatDot.coreTime d β ℓ + 20 := rfl
  have hiA : (e₀ + 1) * bodyAlloc d β ℓ ≤ d * d * bodyAlloc d β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (e₀ + 1) * bodyAlloc d β ℓ = e₀ * bodyAlloc d β ℓ + bodyAlloc d β ℓ :=
    Nat.succ_mul _ _
  have hpan : pA + d * d < f := hpa.1
  have hf₁ : Fits w (e₀ / d) := hfit.of_le (by omega)
  have hf₂ : Fits w (e₀ % d) := hfit.of_le (by omega)
  have hidx : e₀ / d * d ≤ e₀ := Nat.div_mul_le_self e₀ d
  have hf₃ : Fits w (e₀ / d * d) := hfit.of_le (by omega)
  have hf₄ : Fits w (pA + e₀ / d * d) := hfit.of_le (by omega)
  unfold body
  wram_exec [he, g_dd]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = y.mem := by subst hy₀; rfl
  have y₀ii : y₀.regs ii = e₀ / d := by subst hy₀; wram_simp
  have y₀jj : y₀.regs jj = e₀ % d := by subst hy₀; wram_simp
  have y₀r : ∀ r : Fin 107, 90 ≤ r.val → r ≠ ii → r ≠ jj → y₀.regs r = y.regs r := by
    intro r hr h₁ h₂; subst hy₀; wram_simp
  have y₀pb : y₀.regs pb = pB := by rw [y₀r pb (by decide) (by decide) (by decide), g_pb]
  have y₀one : y₀.regs one = 1 := by rw [y₀r one (by decide) (by decide) (by decide), g_one]
  have y₀dd : y₀.regs dd = d := by rw [y₀r dd (by decide) (by decide) (by decide), g_dd]
  have y₀fr : y₀.regs frontier = F := by
    rw [y₀r frontier (by decide) (by decide) (by decide), hFr]
  wram_call (column_exec y₀ (B := B) (pB := pB) (F := F) (f := f) hj
    (by rw [em₀]; exact hpb.mono_mem hmem) (by omega) y₀pb y₀one y₀jj y₀dd y₀fr
    (hfit.of_le (by omega)))
    with y₁ ⟨y₁col, y₁fr, hcolV, hm₁, y₁r⟩
  have hrow : PtrsAt w y₁.mem (pA + e₀ / d * d) (fun k : Fin d => A ⟨e₀ / d, hi⟩ k)
      (F + (d + 1)) :=
    (ptrsAt_flat_row (hpa.mono_mem fun a ha => by rw [hm₁ a (by omega), em₀, hmem a ha])
      ⟨e₀ / d, hi⟩).mono (by omega)
  have kr : ∀ r : Fin 107, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ s → r ≠ frontier → r ≠ kk →
      r ≠ ii → r ≠ jj → y₁.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [y₁r r hr h₁ h₂ h₃ h₄ h₅, y₀r r hr h₆ h₇]
  have y₁pa : y₁.regs pa = pA := by
    rw [kr pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pa]
  have y₁ii : y₁.regs ii = e₀ / d := by
    rw [y₁r ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₀ii]
  have y₁dd : y₁.regs dd = d := by
    rw [kr dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_dd]
  have y₁beta : y₁.regs beta = radix w := by
    rw [kr beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_beta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [kr half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_half]
  wram_exec [y₁ii, y₁dd, y₁pa, y₁col, y₁beta, y₁half, y₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 107, 90 ≤ r.val → r ≠ t → x₂.regs r = y₁.regs r := by
    intro r hr h₁
    have n₁ : r ≠ dPa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ dPb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ dLen := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ dBeta := fin_ne_of_lt hr (by decide)
    have n₅ : r ≠ dHalf := fin_ne_of_lt hr (by decide)
    have n₆ : r ≠ dFrontier := fin_ne_of_lt hr (by decide)
    subst hx₂; wram_simp
  wram_call (RatDot.core_exec hw (x₂.comap (natBank (k := 90) (n := 107) (by norm_num)))
    (k := d) (u := fun k : Fin d => A ⟨e₀ / d, hi⟩ k) (v := fun k : Fin d => B k ⟨e₀ % d, hj⟩)
    (f := F + (d + 1)) (β := β) (ℓ := ℓ)
    (by show x₂.regs dBeta = radix w; subst hx₂; wram_simp [y₁beta])
    (by show x₂.regs dHalf = w / 2; subst hx₂; wram_simp [y₁half])
    (by show x₂.regs dFrontier = F + (d + 1); subst hx₂; wram_simp [y₁fr])
    (by show x₂.regs dLen = d; subst hx₂; wram_simp [y₁dd])
    (by show PtrsAt w x₂.mem (x₂.regs dPa) _ _; rw [em₂]; subst hx₂; wram_simp [y₁pa]
        exact hrow)
    (by show PtrsAt w x₂.mem (x₂.regs dPb) _ _; rw [em₂]; subst hx₂; wram_simp [y₁col]
        exact hcolV)
    (fun k => hAb _ _) (fun k => hAd _ _) (fun k => hBb _ _) (fun k => hBd _ _)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hR₂, hp₂, hq₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs dRes = F + (d + 1) := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem (F + (d + 1)) (flatEquiv d (A * B) ⟨e₀, hlt⟩) F₂ := by
    rw [IsoMat.flat_mul_apply]
    have hdn : (⟨e₀, hlt⟩ : Fin (d * d)).divNat = ⟨e₀ / d, hi⟩ := Fin.ext (Fin.coe_divNat _)
    have hmd : (⟨e₀, hlt⟩ : Fin (d * d)).modNat = ⟨e₀ % d, hj⟩ := Fin.ext (Fin.coe_modNat _)
    rw [hdn, hmd]
    exact hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F + (d + 1) + RatDot.alloc d β ℓ := hF₂ ▸ hhi₂
  have hFF₂ : F + (d + 1) + 1 < F₂ := hR₂'.1
  have k₂ : ∀ r : Fin 107, 90 ≤ r.val → r ≠ t → y₂.regs r = y₁.regs r :=
    fun r hr h => by rw [hout₂ r (natBank_ne _ hr), g₂ r hr h]
  have kz : ∀ r : Fin 107, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ s → r ≠ frontier → r ≠ kk →
      r ≠ ii → r ≠ jj → y₂.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [k₂ r hr h₂, kr r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  have y₂out : y₂.regs out = f + 1 := by
    rw [kz out (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_out]
  have y₂one : y₂.regs one = 1 := by
    rw [kz one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_one]
  have y₂e : y₂.regs e = e₀ := by
    rw [kz e (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), he]
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hm₁ a ha, em₀]
  have hfo : Fits w (f + 1 + e₀) := hfit.of_le (by omega)
  have hfe : Fits w (e₀ + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', y₂out, hF₂, y₂one, y₂e]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp
    rw [kz pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pa, hpA]
  · wram_simp
    rw [kz pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pb, hpB]
  · wram_simp
    rw [kz dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_dd]
  · wram_simp
    rw [kz beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_beta]
  · wram_simp
    rw [kz half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_half]
  · wram_simp
    rw [kz res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_res]
  · wram_simp
    exact y₂one
  · wram_simp
    rw [kz len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_len]
  · wram_simp
    exact y₂out
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₂ f (by omega), hk]
  · by_cases hij : (e' : ℕ) = e₀
    · have he'' : e' = ⟨e₀, hlt⟩ := Fin.ext hij
      subst he''
      wram_simp
      refine ⟨by omega, hp₂, hq₂, ?_⟩
      exact ratAt_update_of_lt hR₂' (by omega) (by omega) (by omega)
    · have he'' : (e' : ℕ) < e₀ := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent e' he''
      have hP := h₄.1
      have r₀ : y₂.mem (f + 1 + e') = y.mem (f + 1 + e') := hm₂ _ (by omega)
      have r₁ : y₂.mem (y.mem (f + 1 + e')) = y.mem (y.mem (f + 1 + e')) := hm₂ _ (by omega)
      have r₂ : y₂.mem (y.mem (f + 1 + e') + 1) = y.mem (y.mem (f + 1 + e') + 1) :=
        hm₂ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      refine ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₂ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₂ a (by omega), hmem a ha]

/-- **The product of two matrices on the word RAM.** For `w ≥ 2`, flattened `d × d` matrices `A`
and `B` at `pa` and `pb` below the frontier `f` (`VecAt` of `flatEquiv d A`, `flatEquiv d B`), `d`
in `dd`, the radix in `beta`, `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and
`f + alloc d β ℓ` fitting a word, the program writes the flattened product `A * B` at `f`, entirely
at or above `f` (`VecAbove`), within `time d β ℓ` instructions. Memory below `f`, the radix,
`half`, `pa`, `pb` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 107) {d : ℕ} {A B : Mat d} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (hpa : VecAt w x.mem (x.regs pa) (flatEquiv d A) f)
    (hpb : VecAt w x.mem (x.regs pb) (flatEquiv d B) f)
    (hAb : ∀ i j, ratBits (A i j) ≤ β) (hAd : ∀ i j, ratDigits w (A i j) ≤ ℓ)
    (hBb : ∀ i j, ratBits (B i j) ≤ β) (hBd : ∀ i j, ratDigits w (B i j) ≤ ℓ)
    (hfit : Fits w (f + alloc d β ℓ)) :
    ∃ y, ExecWithin w program x y (time d β ℓ) ∧ y.regs res = f ∧
      VecAbove w y.mem f (flatEquiv d (A * B)) f (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb ∧ y.regs dd = d := by
  have hal : alloc d β ℓ = d * d + 1 + d * d * bodyAlloc d β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hdd1 : Fits w (d * d + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfk : Fits w (f + (d * d + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hdd, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀e : x₀.regs e = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x A B f (bodyAlloc d β ℓ) (x₀.regs e) x₀ := by
    rw [hx₀e]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hdd],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, fun e' he' => absurd he' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := e) (limit := len) (N := d * d)
    (body := body) (Inv w x A B f (bodyAlloc d β ℓ)) (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_exec hw x hpa hpb hAb hAd hBb hBd hfit) (by omega) hx₀P
  rw [hx₀e, Nat.sub_zero] at hrun
  obtain ⟨g_pa, g_pb, g_dd, g_beta, g_half, g_res, -, -, -, hF0, hF, hyk, hent, hmem⟩ := hPy
  have hT : d * d * (bodyTime d β ℓ + 2) + 2 + 8 = time d β ℓ := by unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res,
    ⟨le_rfl, ⟨by omega, hyk, fun e' => (hent e' e'.2).2.2.2⟩,
      fun e' => ⟨by have := (hent e' e'.2).1; omega, by have := (hent e' e'.2).2.1; omega,
        by have := (hent e' e'.2).2.2.1; omega⟩⟩,
    by omega, by omega, hmem, g_beta, g_half, g_pa, g_pb, g_dd⟩

/-- **The product of two matrices on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 107 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {A B : Mat d} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hpa : VecAt w x.mem (x.regs (g pa)) (flatEquiv d A) f)
    (hpb : VecAt w x.mem (x.regs (g pb)) (flatEquiv d B) f)
    (hAb : ∀ i j, ratBits (A i j) ≤ β) (hAd : ∀ i j, ratDigits w (A i j) ≤ ℓ)
    (hBb : ∀ i j, ratBits (B i j) ≤ β) (hBd : ∀ i j, ratDigits w (B i j) ≤ ℓ)
    (hfit : Fits w (f + alloc d β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d β ℓ) ∧ y.regs (g res) = f ∧
      VecAbove w y.mem f (flatEquiv d (A * B)) f (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d β ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hpa hpb hAb hAd hBb hBd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IsoMatMulW

/-! ### The identity matrix -/

namespace IsoIdW

/-- The dimension `d` (preserved). -/
abbrev dd : Fin 14 := 0
/-- The frontier. -/
abbrev frontier : Fin 14 := 1
/-- The result: the address of the flattened identity. -/
abbrev res : Fin 14 := 2
/-- Constant one. -/
abbrev one : Fin 14 := 3
/-- Constant zero. -/
abbrev zero : Fin 14 := 4
/-- Constant two. -/
abbrev two : Fin 14 := 5
/-- The number `d * d` of entries. -/
abbrev len : Fin 14 := 6
/-- The entry `e`. -/
abbrev e : Fin 14 := 7
/-- The row `e / d`. -/
abbrev ii : Fin 14 := 8
/-- The column `e % d`. -/
abbrev jj : Fin 14 := 9
/-- Scratch. -/
abbrev t : Fin 14 := 10
/-- Scratch. -/
abbrev s : Fin 14 := 11
/-- The address of the rational `0`. -/
abbrev zr : Fin 14 := 12
/-- The address of the rational `1`. -/
abbrev on : Fin 14 := 13

/-- Entry `e`: a pointer to `1` on the diagonal and to `0` elsewhere. -/
def body : Code .standard 14 := ram[
  ii ← e / dd; jj ← e % dd; s ← res + one; s ← s + e;
  if ii = jj then [ *s ← on ] else [ *s ← zr ];
  e ← e + one ]

/-- **The identity matrix**: the rational `0` (six cells) and the rational `1` (five cells) at the
frontier `F`, then the flattened vector at `F + 11`. -/
def program : Code .standard 14 := ram[
  one ← #1; zero ← #0; two ← #2;
  zr ← frontier; t ← zr + two; *zr ← t; s ← t + two; t ← zr + one; *t ← s;
  t ← zr + two; *t ← zero; t ← t + one; *t ← zero; t ← t + one; *t ← one; t ← t + one;
  *t ← one;
  on ← t + one; t ← on + two; *on ← t; s ← t + one; t ← on + one; *t ← s;
  t ← on + two; *t ← zero; t ← t + one; *t ← one; t ← t + one; *t ← one;
  res ← t + one; len ← dd * dd; *res ← len; t ← len + one; frontier ← res + t; e ← #0;
  while e < len do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (d : ℕ) : ℕ := 10 * (d * d) + 40

/-- The cells allocated at the frontier. -/
def alloc (d : ℕ) : ℕ := d * d + 12

/-- The invariant of the loop after `e₀` entries, for the frontier `F` at the start. -/
def Inv (d F : ℕ) (x₀ : Data 14) (e₀ : ℕ) (y : Data 14) : Prop :=
  (∀ r : Fin 14, r ≠ e → r ≠ ii → r ≠ jj → r ≠ s → y.regs r = x₀.regs r) ∧
    (∀ a, ¬(F + 12 ≤ a ∧ a < F + 12 + e₀) → y.mem a = x₀.mem a) ∧
    ∀ e' < e₀, y.mem (F + 12 + e') = if e' / d = e' % d then F + 6 else F

/-- **One entry of the identity.** -/
theorem body_exec {w : ℕ} {d F : ℕ} {x₀ : Data 14} (hdd : x₀.regs dd = d)
    (hres : x₀.regs res = F + 11) (hone : x₀.regs one = 1) (hon : x₀.regs on = F + 6)
    (hzr : x₀.regs zr = F) (hfit : Fits w (F + 12 + d * d)) (y : Data 14)
    (hy : Inv d F x₀ (y.regs e) y) (hlt : y.regs e < d * d) :
    ∃ z, ExecWithin w body y z 8 ∧ Inv d F x₀ (y.regs e + 1) z ∧ z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hrest, hcells⟩ := hy
  have r_dd : y.regs dd = d := (hregs dd (by decide) (by decide) (by decide) (by decide)).trans hdd
  have r_res : y.regs res = F + 11 :=
    (hregs res (by decide) (by decide) (by decide) (by decide)).trans hres
  have r_one : y.regs one = 1 :=
    (hregs one (by decide) (by decide) (by decide) (by decide)).trans hone
  have r_on : y.regs on = F + 6 := (hregs on (by decide) (by decide) (by decide) (by decide)).trans hon
  have r_zr : y.regs zr = F := (hregs zr (by decide) (by decide) (by decide) (by decide)).trans hzr
  have hf₁ : Fits w (e₀ / d) := hfit.of_le (by have := Nat.div_le_self e₀ d; omega)
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hlt; omega
    · exact h0
  have hdd' : d ≤ d * d := Nat.le_mul_self d
  have hf₂ : Fits w (e₀ % d) := hfit.of_le (by have := Nat.mod_lt e₀ hdpos; omega)
  have hf₃ : Fits w (F + 11 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 11 + 1 + e₀) := hfit.of_le (by omega)
  have hf₅ : Fits w (e₀ + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hd : e₀ / d = e₀ % d
  · obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := x₀.mem) (m := y.mem) (d := F + 12) (j := e₀)
      (e := fun e' => if e' / d = e' % d then F + 6 else F) hcells hrest
      (z := Function.update y.mem (F + 11 + 1 + e₀) (F + 6)) (by
        rw [show F + 11 + 1 + e₀ = F + 12 + e₀ by omega, ite_eq_left hd])
    wram_exec [he, r_dd, r_res, r_one, hd, r_on]
    refine ⟨⟨fun r h₁ h₂ h₃ h₄ => ?_, fun a ha => ?_, fun e' he' => ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs r h₁ h₂ h₃ h₄
    · wram_simp; have h := hr' a ha; rwa [Function.update_of_ne (by omega)] at h
    · wram_simp; exact hc' e' he'
  · obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := x₀.mem) (m := y.mem) (d := F + 12) (j := e₀)
      (e := fun e' => if e' / d = e' % d then F + 6 else F) hcells hrest
      (z := Function.update y.mem (F + 11 + 1 + e₀) F) (by
        rw [show F + 11 + 1 + e₀ = F + 12 + e₀ by omega, ite_eq_right hd])
    wram_exec [he, r_dd, r_res, r_one, hd, r_zr]
    refine ⟨⟨fun r h₁ h₂ h₃ h₄ => ?_, fun a ha => ?_, fun e' he' => ?_⟩, by wram_simp⟩
    · wram_simp; exact hregs r h₁ h₂ h₃ h₄
    · wram_simp; have h := hr' a ha; rwa [Function.update_of_ne (by omega)] at h
    · wram_simp; exact hc' e' he'

/-- **The identity matrix on the word RAM.** With `d` in `dd`, the frontier `F` and
`F + alloc d` fitting a word, the program writes the rationals `0` and `1` and the flattened
identity `flatEquiv d 1` (pointing to them) at or above `F` (`VecAbove`), leaves its address
`F + 11` in `res` and the frontier at `F + alloc d`, within `time d` instructions. Memory below `F`
and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 14) {d F : ℕ} (hdd : x.regs dd = d)
    (hF : x.regs frontier = F) (hfit : Fits w (F + alloc d)) :
    ∃ y, ExecWithin w program x y (time d) ∧ y.regs res = F + 11 ∧
      VecAbove w y.mem (F + 11) (flatEquiv d (1 : Mat d)) F (y.regs frontier) ∧
      y.regs frontier = F + alloc d ∧ (∀ a < F, y.mem a = x.mem a) ∧ y.regs dd = d := by
  have hal : alloc d = d * d + 12 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf : ∀ c ≤ 12, Fits w (F + c) := fun c hc => hfit.of_le (by omega)
  have hf₁ := hf 1 (by omega)
  have hf₂ := hf 2 (by omega)
  have hf₃ : Fits w (F + 2 + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 2 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (F + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (F + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (F + 2 + 1 + 1 + 1 + 1 + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (F + 2 + 1 + 1 + 1 + 1 + 2 + 1) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (F + 2 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (F + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (F + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hdd1 : Fits w (d * d + 1) := hfit.of_le (by omega)
  have hfe : Fits w (F + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + (d * d + 1)) :=
    hfit.of_le (by omega)
  unfold program
  wram_exec [hdd, hF]
  refine WP.name fun x₀ hx₀ => ?_
  have hc : x₀.mem F = F + 2 ∧ x₀.mem (F + 1) = F + 4 ∧ x₀.mem (F + 2) = 0 ∧
      x₀.mem (F + 3) = 0 ∧ x₀.mem (F + 4) = 1 ∧ x₀.mem (F + 5) = 1 ∧ x₀.mem (F + 6) = F + 8 ∧
      x₀.mem (F + 7) = F + 9 ∧ x₀.mem (F + 8) = 0 ∧ x₀.mem (F + 9) = 1 ∧ x₀.mem (F + 10) = 1 ∧
      x₀.mem (F + 11) = d * d := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> iso_simp_omega
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁⟩ := hc
  have hm₀ : ∀ a < F, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have e₁ : x₀.regs dd = d ∧ x₀.regs res = F + 11 ∧ x₀.regs one = 1 ∧ x₀.regs on = F + 6 ∧
      x₀.regs zr = F ∧ x₀.regs e = 0 ∧ x₀.regs len = d * d ∧
      x₀.regs frontier = F + 12 + d * d := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> iso_simp_omega
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := e₁
  have hI : Inv d F x₀ (x₀.regs e) x₀ :=
    ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun e' he' => by rw [k₆] at he'; omega⟩
  obtain ⟨y, hy, ⟨hregs, hrest, hcells⟩, -⟩ := ExecWithin.loop_count (index := e) (limit := len)
    (N := d * d) (body := body) (Inv d F x₀)
    (fun y hy => (hy.1 len (by decide) (by decide) (by decide) (by decide)).trans k₇)
    (body_exec k₁ k₂ k₃ k₄ k₅ (hfit.of_le (by omega))) (by omega) hI
  rw [k₆, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  have hmy : ∀ a, a < F + 12 → y.mem a = x₀.mem a := fun a ha => hrest a (by omega)
  have hFy : y.regs frontier = F + 12 + d * d :=
    (hregs frontier (by decide) (by decide) (by decide) (by decide)).trans k₈
  refine ⟨by unfold time; omega,
    (hregs res (by decide) (by decide) (by decide) (by decide)).trans k₂, ?_, by rw [hFy, hal]; omega,
    fun a ha => by rw [hmy a (by omega), hm₀ a ha],
    (hregs dd (by decide) (by decide) (by decide) (by decide)).trans k₁⟩
  rw [hFy]
  have hzero : RatAt w y.mem F 0 (F + 12 + d * d) :=
    RatVec.ratAt_zero hw (by rw [hmy F (by omega), c₀]) (by rw [hmy _ (by omega), c₁])
      (by rw [hmy _ (by omega), c₂]) (by rw [hmy _ (by omega), c₃])
      (by rw [hmy _ (by omega), c₄]) (by rw [hmy _ (by omega), c₅]) (by omega)
  have hone' : RatAt w y.mem (F + 6) 1 (F + 12 + d * d) :=
    GramRealizeW.ratAt_one hw (by rw [hmy _ (by omega), c₆])
      (by rw [show F + 6 + 1 = F + 7 by omega, hmy _ (by omega), c₇])
      (by rw [show F + 6 + 2 = F + 8 by omega, hmy _ (by omega), c₈])
      (by rw [show F + 6 + 3 = F + 9 by omega, hmy _ (by omega), c₉])
      (by rw [show F + 6 + 4 = F + 10 by omega, hmy _ (by omega), c₁₀]) (by omega)
  refine ⟨by omega, ⟨by omega, by rw [hmy _ (by omega), c₁₁], fun e' => ?_⟩, fun e' => ?_⟩
  · rw [show F + 11 + 1 + (e' : ℕ) = F + 12 + e' by omega, hcells e' e'.2,
      IsoMat.flat_one_apply]
    by_cases h : (e' : ℕ) / d = (e' : ℕ) % d
    · rw [ite_eq_left h, ite_eq_left h]; exact hone'
    · rw [ite_eq_right h, ite_eq_right h]; exact hzero
  · rw [show F + 11 + 1 + (e' : ℕ) = F + 12 + e' by omega, hcells e' e'.2]
    by_cases h : (e' : ℕ) / d = (e' : ℕ) % d
    · rw [ite_eq_left h, hmy _ (by omega), c₆, show F + 6 + 1 = F + 7 by omega,
        hmy _ (by omega), c₇]
      omega
    · rw [ite_eq_right h, hmy _ (by omega), c₀, hmy _ (by omega), c₁]
      omega

/-- **The identity matrix on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d F : ℕ} (hdd : x.regs (g dd) = d) (hF : x.regs (g frontier) = F)
    (hfit : Fits w (F + alloc d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d) ∧ y.regs (g res) = F + 11 ∧
      VecAbove w y.mem (F + 11) (flatEquiv d (1 : Mat d)) F (y.regs (g frontier)) ∧
      y.regs (g frontier) = F + alloc d ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs (g dd) = d ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hdd hF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IsoIdW

/-! ### The row table of a list of vectors -/

namespace IsoRowTabW

/-- The address of the list (`VecListAt`; preserved). -/
abbrev pv : Fin 15 := 0
/-- The frontier. -/
abbrev frontier : Fin 15 := 1
/-- The result: the address of the table, the initial frontier. -/
abbrev res : Fin 15 := 2
/-- The number `n` of vectors (the number of rows). -/
abbrev nn : Fin 15 := 3
/-- The length `k` of the vectors (the number of columns). -/
abbrev kk : Fin 15 := 4
/-- `n k`. -/
abbrev nk : Fin 15 := 5
/-- Loop index: the entry `e = i k + j`. -/
abbrev e : Fin 15 := 6
/-- The row `i = e / k`. -/
abbrev i : Fin 15 := 7
/-- The column `j = e % k`. -/
abbrev j : Fin 15 := 8
/-- Scratch address. -/
abbrev a : Fin 15 := 9
/-- Scratch address. -/
abbrev c : Fin 15 := 10
/-- Constant one. -/
abbrev one : Fin 15 := 11
/-- Constant two. -/
abbrev two : Fin 15 := 12
/-- `pv + 2`: the address of the first vector pointer. -/
abbrev pv2 : Fin 15 := 13
/-- `res + 2`: the address of the first entry pointer. -/
abbrev t2 : Fin 15 := 14

/-- The entry `(i, j)`: the pointer to `V i j`. -/
def body : Code .standard 15 := ram[
  i ← e / kk; j ← e % kk; a ← pv2 + i; a ← *a; a ← a + one; a ← a + j; a ← *a; c ← t2 + e;
  *c ← a; e ← e + one ]

/-- The header `n, k` at the frontier, then the `n k` entry pointers in row-major order. -/
def program : Code .standard 15 := ram[
  one ← #1; two ← #2; res ← frontier; nn ← *pv; a ← pv + one; kk ← *a; *res ← nn;
  a ← res + one; *a ← kk; nk ← nn * kk; pv2 ← pv + two; t2 ← res + two; frontier ← t2 + nk;
  e ← #0; while e < nk do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (n k : ℕ) : ℕ := 12 * (n * k) + 16

/-- The cells allocated: the header and the entry pointers. -/
def alloc (n k : ℕ) : ℕ := 2 + n * k

/-- The invariant after `e₀` entries. -/
def Inv (x : Data 15) (n k f : ℕ) (e₀ : ℕ) (y : Data 15) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs res = f ∧ y.regs nn = n ∧ y.regs kk = k ∧ y.regs nk = n * k ∧
    y.regs one = 1 ∧ y.regs pv2 = x.regs pv + 2 ∧ y.regs t2 = f + 2 ∧
    y.regs frontier = f + 2 + n * k ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = n ∧
    y.mem (f + 1) = k ∧
    ∀ e' < e₀, y.mem (f + 2 + e') = x.mem (x.mem (x.regs pv + 2 + e' / k) + 1 + e' % k)

/-- **One entry.** -/
theorem body_step {w : ℕ} {x : Data 15} {n k : ℕ} {V : Fin n → Fin k → ℚ} {f : ℕ}
    (hV : VecListAt w x.mem (x.regs pv) V f) (hfit : Fits w (f + alloc n k)) (y : Data 15)
    (hy : Inv x n k f (y.regs e) y) (hlt : y.regs e < n * k) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv x n k f (y.regs e + 1) z ∧
      z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hpv, hres, hn, hk, hnk, hone, hpv2, ht2, hfr, hmem, hm0, hk0, hcells⟩ := hy
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hik : e₀ / k < n := by rw [Nat.div_lt_iff_lt_mul hkpos]; exact hlt
  have hjk : e₀ % k < k := Nat.mod_lt _ hkpos
  obtain ⟨hp1, hpn, hpk, hVV⟩ := hV
  have hVi := hVV ⟨e₀ / k, hik⟩
  simp only at hVi
  have hVb := hVi.1
  have hal : alloc n k = 2 + n * k := rfl
  have hf1 : Fits w (x.regs pv + 2 + e₀ / k) := hfit.of_le (by omega)
  have hf2 : Fits w (x.mem (x.regs pv + 2 + e₀ / k) + 1 + e₀ % k) := hfit.of_le (by omega)
  have hf2' : Fits w (x.mem (x.regs pv + 2 + e₀ / k) + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + e₀) := hfit.of_le (by omega)
  have hf4 : Fits w (e₀ + 1) := hfit.of_le (by omega)
  have hf5 : Fits w (e₀ / k) := hfit.of_le (by have := Nat.div_le_self e₀ k; omega)
  have hf6 : Fits w (e₀ % k) := hfit.of_le (by omega)
  have hrd1 : y.mem (x.regs pv + 2 + e₀ / k) = x.mem (x.regs pv + 2 + e₀ / k) :=
    hmem _ (by omega)
  have hrd2 : y.mem (x.mem (x.regs pv + 2 + e₀ / k) + 1 + e₀ % k) =
      x.mem (x.mem (x.regs pv + 2 + e₀ / k) + 1 + e₀ % k) := hmem _ (by omega)
  unfold body
  wram_exec [he, hk, hpv2, hrd1, hone, ht2, hrd2]
  refine ⟨⟨by wram_simp [hpv], by wram_simp [hres], by wram_simp [hn], by wram_simp [hk],
    by wram_simp [hnk], by wram_simp [hone], by wram_simp [hpv2], by wram_simp [ht2],
    by wram_simp [hfr], fun c hc => ?_, ?_, ?_, fun e' he' => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hmem c hc
  · wram_simp
    exact hm0
  · wram_simp
    exact hk0
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · wram_simp
      exact hcells e' he''
    · subst he''
      wram_simp

/-- **The row table of a list of vectors.** With a list `V` of `n` vectors of length `k` at `pv`
(`VecListAt`) below the frontier `f` and `f + alloc n k` fitting a word, the program writes the
table `IsoMat.tab V` (`RatTableAt`: row `i` is `V i`; the rationals are shared with `V`) at `f`,
leaves `f` in `res` and sets the frontier to `f + alloc n k`, within `time n k` instructions.
Memory below `f` and `pv` are unchanged. -/
theorem exec {w : ℕ} (x : Data 15) {n k : ℕ} {V : Fin n → Fin k → ℚ} {f : ℕ}
    (hf : x.regs frontier = f) (hV : VecListAt w x.mem (x.regs pv) V f)
    (hfit : Fits w (f + alloc n k)) :
    ∃ y, ExecWithin w program x y (time n k) ∧ y.regs res = f ∧
      RatTableAt w y.mem f (IsoMat.tab V) (y.regs frontier) ∧
      y.regs frontier = f + alloc n k ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pv = x.regs pv := by
  have hal : alloc n k = 2 + n * k := rfl
  obtain ⟨hp1, hpn, hpk, hVV⟩ := hV
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfnk : Fits w (f + 2 + n * k) := hfit.of_le (by omega)
  have hpv1 : Fits w (x.regs pv + 2) := hfit.of_le (by omega)
  have hnk : Fits w (n * k) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpn, hpk]
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x n k f (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp [hf], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hf], by wram_simp [hf], fun c hc => ?_, ?_, ?_,
      fun e' he' => absurd he' (by omega)⟩
    · wram_simp [hf]
    · wram_simp [hf]
    · wram_simp [hf]
  obtain ⟨y₂, hy₂, ⟨hpv₂, hres₂, -, -, -, -, -, -, hfr₂, hmem₂, hm₂, hk₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := e) (limit := nk) (body := body) (Inv x n k f)
      (fun y hy => hy.2.2.2.2.1) (body_step ⟨hp1, hpn, hpk, hVV⟩ hfit)
      (by rw [he₁]; exact Nat.zero_le _) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ?_, by rw [hfr₂, hal]; omega,
    hmem₂, hpv₂⟩
  rw [hfr₂]
  refine ⟨IsoMat.wellFormed_tab V, by simp [IsoMat.tab], by simpa [IsoMat.tab] using hm₂,
    by simpa [IsoMat.tab] using hk₂, fun i' hi j' hj => ?_⟩
  simp only [IsoMat.tab] at hi hj
  have hij : i' * k + j' < n * k := by
    have : i' * k + j' < (i' + 1) * k := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi)
  obtain ⟨hdiv, hmod⟩ := IsoMat.div_mod_idx (a := i') hj
  rw [show (IsoMat.tab V).numCols = k from rfl, hcells₂ _ hij, hmod, hdiv,
    IsoMat.tab_entry V hi hj]
  have hVj := (hVV ⟨i', hi⟩).2.2 ⟨j', hj⟩
  simp only at hVj
  exact (hVj.mono_mem fun c hc => (hmem₂ c hc).symm ▸ rfl).mono (by omega)

/-- **The row table on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 15 → Fin r) (hg : g.Injective) (x : Data r) {n k : ℕ}
    {V : Fin n → Fin k → ℚ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hV : VecListAt w x.mem (x.regs (g pv)) V f) (hfit : Fits w (f + alloc n k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n k) ∧ y.regs (g res) = f ∧
      RatTableAt w y.mem f (IsoMat.tab V) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc n k ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hV hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IsoRowTabW

/-! ### Appending a vector to a list -/

namespace IsoAppendW

/-- The address of the list (`VecListAt`; preserved). -/
abbrev pl : Fin 14 := 0
/-- The address of the vector to append (preserved). -/
abbrev pv : Fin 14 := 1
/-- The frontier. -/
abbrev frontier : Fin 14 := 2
/-- The result: the address of the new list, the initial frontier. -/
abbrev res : Fin 14 := 3
/-- Constant one. -/
abbrev one : Fin 14 := 4
/-- Constant two. -/
abbrev two : Fin 14 := 5
/-- The number `n` of vectors of the list. -/
abbrev nn : Fin 14 := 6
/-- The length `k` of the vectors. -/
abbrev kk : Fin 14 := 7
/-- The index of the copy. -/
abbrev e : Fin 14 := 8
/-- Scratch. -/
abbrev a : Fin 14 := 9
/-- Scratch. -/
abbrev c : Fin 14 := 10
/-- `n + 1`. -/
abbrev n1 : Fin 14 := 11
/-- `pl + 2`. -/
abbrev src : Fin 14 := 12
/-- `res + 2`. -/
abbrev dst : Fin 14 := 13

/-- Copy the pointer `e`. -/
def body : Code .standard 14 := ram[ a ← src + e; a ← *a; c ← dst + e; *c ← a; e ← e + one ]

/-- **The list `L ++ [v]`** at the frontier: the header `n + 1, k`, a copy of the `n` pointers of
`L`, and the pointer of `v`. -/
def program : Code .standard 14 := ram[
  one ← #1; two ← #2; res ← frontier; nn ← *pl; a ← pl + one; kk ← *a; n1 ← nn + one;
  *res ← n1; a ← res + one; *a ← kk; src ← pl + two; dst ← res + two; e ← #0;
  while e < nn do [ ⟪body⟫ ];
  a ← dst + nn; *a ← pv; a ← a + one; frontier ← a ]

/-- The instruction bound, for a list of `n` vectors. -/
def time (n : ℕ) : ℕ := 8 * n + 20

/-- The cells allocated at the frontier. -/
def alloc (n : ℕ) : ℕ := n + 3

/-- The invariant of the copy after `e₀` pointers. -/
def Inv (x : Data 14) (pL n k f : ℕ) (e₀ : ℕ) (y : Data 14) : Prop :=
  y.regs pl = pL ∧ y.regs pv = x.regs pv ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs nn = n ∧
    y.regs src = pL + 2 ∧ y.regs dst = f + 2 ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = n + 1 ∧ y.mem (f + 1) = k ∧ ∀ e' < e₀, y.mem (f + 2 + e') = x.mem (pL + 2 + e')

/-- **One pointer.** -/
theorem body_step {w : ℕ} {x : Data 14} {pL n k f : ℕ} (hpl : pL + 2 + n ≤ f)
    (hfit : Fits w (f + alloc n)) (y : Data 14)
    (hy : Inv x pL n k f (y.regs e) y) (hlt : y.regs e < n) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv x pL n k f (y.regs e + 1) z ∧
      z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hpl', hpv, hres, hone, hn, hsrc, hdst, hmem, hm0, hm1, hcells⟩ := hy
  have hal : alloc n = n + 3 := rfl
  have hf1 : Fits w (pL + 2 + e₀) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2 + e₀) := hfit.of_le (by omega)
  have hf3 : Fits w (e₀ + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pL + 2 + e₀) = x.mem (pL + 2 + e₀) := hmem _ (by omega)
  unfold body
  wram_exec [he, hsrc, hrd, hdst, hone]
  refine ⟨⟨by wram_simp [hpl'], by wram_simp [hpv], by wram_simp [hres], by wram_simp [hone],
    by wram_simp [hn], by wram_simp [hsrc], by wram_simp [hdst], fun c hc => ?_, ?_, ?_,
    fun e' he' => ?_⟩, by wram_simp⟩
  · wram_simp; exact hmem c hc
  · wram_simp; exact hm0
  · wram_simp; exact hm1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · wram_simp; exact hcells e' he''
    · subst he''; wram_simp

/-- **Appending a vector to a list on the word RAM.** For a list `L` of vectors of length `k` at
`pl` (`VecListAt`) and a vector `v` of length `k` at `pv`, below the frontier `f`, with
`f + alloc n` fitting a word (`n = L.length`), the program writes the list `L ++ [v]` at `f`
(sharing the vectors), leaves `f` in `res` and sets the frontier to `f + alloc n`, within
`time n` instructions. Memory below `f`, `pl` and `pv` are unchanged. -/
theorem exec {w : ℕ} (x : Data 14) {k : ℕ} {L : List (Fin k → ℚ)} {v : Fin k → ℚ} {f : ℕ}
    (hf : x.regs frontier = f) (hL : VecListAt w x.mem (x.regs pl) L.get f)
    (hv : VecAt w x.mem (x.regs pv) v f) (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ y.regs res = f ∧
      VecListAt w y.mem f (L ++ [v]).get (y.regs frontier) ∧
      y.regs frontier = f + alloc L.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pl = x.regs pl ∧ y.regs pv = x.regs pv := by
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hpL] at hL ⊢
  obtain ⟨hp1, hpn, hpk, hVV⟩ := hL
  have hal : alloc L.length = L.length + 3 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfn : Fits w (L.length + 1) := hfit.of_le (by omega)
  have hpl1 : Fits w (pL + 1) := hfit.of_le (by omega)
  have hpl2 : Fits w (pL + 2) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpL, hpn, hpk]
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x pL L.length k f (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    refine ⟨by wram_simp [hpL], by wram_simp, by wram_simp [hf], by wram_simp, by wram_simp,
      by wram_simp [hpL], by wram_simp [hf], fun c hc => ?_, ?_, ?_,
      fun e' he' => absurd he' (by omega)⟩
    · wram_simp [hf]
    · wram_simp [hf]
    · wram_simp [hf]
  obtain ⟨y₂, hy₂, ⟨hpl₂, hpv₂, hres₂, hone₂, hn₂, -, hdst₂, hmem₂, hm₂, hk₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := e) (limit := nn) (body := body)
      (Inv x pL L.length k f) (fun y hy => hy.2.2.2.2.1) (body_step (by omega) hfit)
      (by rw [he₁]; exact Nat.zero_le _) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have hfd : Fits w (f + 2 + L.length) := hfit.of_le (by omega)
  have hfd1 : Fits w (f + 2 + L.length + 1) := hfit.of_le (by omega)
  wram_exec [hdst₂, hn₂, hone₂]
  refine ⟨by unfold time; omega, by wram_simp [hres₂], ?_, by wram_simp; omega, fun c hc => ?_,
    by wram_simp [hpl₂], by wram_simp [hpv₂]⟩
  · refine ⟨by wram_simp; simp; omega, by wram_simp; simp [hm₂], by wram_simp; exact hk₂,
      fun j => ?_⟩
    have hjl : (j : ℕ) < L.length + 1 := by simpa using j.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjl with hj' | hj'
    · have hget : (L ++ [v]).get j = L.get ⟨j, hj'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hj']
      rw [hget]
      wram_simp
      rw [hcells₂ j hj']
      have hV := hVV ⟨j, hj'⟩
      simp only at hV
      exact (hV.mono_mem fun c hc => by
        rw [Function.update_of_ne (by omega), hmem₂ c hc]).mono (by omega)
    · have hget : (L ++ [v]).get j = v := by
        simp [List.get_eq_getElem, hj']
      rw [hget]
      wram_simp
      rw [hpv₂]
      exact (hv.mono_mem fun c hc => by
        rw [Function.update_of_ne (by omega), hmem₂ c hc]).mono (by omega)
  · wram_simp
    exact hmem₂ c hc

/-- **Appending a vector to a list on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (x : Data r) {k : ℕ}
    {L : List (Fin k → ℚ)} {v : Fin k → ℚ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hL : VecListAt w x.mem (x.regs (g pl)) L.get f) (hv : VecAt w x.mem (x.regs (g pv)) v f)
    (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (L ++ [v]).get (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc L.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pl) = x.regs (g pl) ∧ y.regs (g pv) = x.regs (g pv) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hL hv hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end IsoAppendW

end SingleExponentialLIP.WordRAM
