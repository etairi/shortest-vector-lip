import ShortestVectorLIP.WordRAM.IQS.AdjSub

/-!
# [IQS18] on the word RAM: the adjugate of the Bareiss minor, II (`AdjW`)

The program `AdjW.program` of `AdjSub.lean` computes the adjugate `adj S` of the Bareiss minor `S = M[I, J]` (the
`MatAt` of the `A0DataAt` layout): column `k` is `δ x` for the solution `x` of `S x = e_k` returned by `RatSolveW`
(CV3, `adjugate_apply_eq_det_mul_ratSolve_minorTable`). This module proves its contract `AdjW.exec`: the solves and the
scaling (`scale_step`, `col_step`), and the composition with the table of `S` and the gathering of the columns. No
numbered lemma of the paper is proved.

## Main results

* `AdjW.exec`, `AdjW.exec_rename`: `adj S` at `res` (`MatAt`), within `AdjW.time m n b` instructions and
  `AdjW.alloc m n b` cells.
* `ratBits_adjugate_bareissMinor_le`: the entries of `adj S` have at most `AdjW.mulBits m n b` bits.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-- The entries of the list of a unit vector are `0` or `1`. -/
theorem iqsUnitList_getD_cases (r : ℕ) (k : Fin r) (j : ℕ) :
    (iqsUnitList r k).getD j 0 = 0 ∨ (iqsUnitList r k).getD j 0 = 1 := by
  unfold iqsUnitList
  by_cases hj : j < r
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]
    split_ifs
    · right; rfl
    · left; rfl
  · left
    exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)

namespace AdjW

section Sizes

variable {α β : Type} [FinEnum α] [FinEnum β]

/-- The Bareiss minor `S = M[I, J]`. -/
abbrev minor (M : Matrix α β ℚ) :
    Matrix (Fin (MaxMinorFinder.bareissMinor M).size) (Fin (MaxMinorFinder.bareissMinor M).size) ℚ :=
  M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols

/-- The entries of the minor have height at most `2 ^ b`. -/
theorem minor_height (M : Matrix α β ℚ) {b : ℕ} (hb : ∀ i j, RatHeightLE b (M i j)) (a c) :
    RatHeightLE b (minor M a c) := hb _ _

/-- The minor is nonsingular. -/
theorem minor_det_ne_zero (M : Matrix α β ℚ) : (minor M).det ≠ 0 := MaxMinorFinder.bareissMinor_det_ne_zero M

/-- The system `S x = e_k` of column `k`. -/
def sys (M : Matrix α β ℚ) (k : Fin (MaxMinorFinder.bareissMinor M).size) : LinearSystemInput :=
  ⟨iqsMinorTable (minor M), iqsUnitList _ k⟩

/-- The solution of `S x = e_k`. -/
theorem sys_solution (M : Matrix α β ℚ) (k : Fin (MaxMinorFinder.bareissMinor M).size) :
    (ratSolve (sys M k)).solution = some (List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ k).getD i 0) j) :=
  ratSolve_solution_eq_of_det_ne_zero (minor_det_ne_zero M) (iqsMinorTable_numRows _) (iqsMinorTable_numCols _)
    (iqsMinorTable_entry _) _

/-- The entries of the solution of `S x = e_k` have at most `2 bareissBits r (r + 1) b` bits. -/
theorem ratBits_sys_le (M : Matrix α β ℚ) {b : ℕ} (hb : ∀ i j, RatHeightLE b (M i j))
    (k : Fin (MaxMinorFinder.bareissMinor M).size) {x : List ℚ} (hx : (ratSolve (sys M k)).solution = some x)
    {q : ℚ} (hq : q ∈ x) :
    ratBits q ≤ 2 * bareissBits (MaxMinorFinder.bareissMinor M).size ((MaxMinorFinder.bareissMinor M).size + 1) b := by
  have hbA : ∀ i : Fin (sys M k).matrix.numRows, ∀ j : Fin (sys M k).matrix.numCols,
      ((sys M k).matrix.toMatrix i j).num.natAbs ≤ 2 ^ b ∧ ((sys M k).matrix.toMatrix i j).den ≤ 2 ^ b := by
    intro i j
    rw [RatTable.toMatrix_apply]
    exact (iqsMinorTable_entry (minor M) i j) ▸ hb _ _
  have hbr : ∀ i : Fin (sys M k).matrix.numRows,
      ((sys M k).rhs.getD i.val 0).num.natAbs ≤ 2 ^ b ∧ ((sys M k).rhs.getD i.val 0).den ≤ 2 ^ b := by
    intro i
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    change ((iqsUnitList _ k).getD i.val 0).num.natAbs ≤ 2 ^ b ∧ ((iqsUnitList _ k).getD i.val 0).den ≤ 2 ^ b
    rcases iqsUnitList_getD_cases _ k i.val with h | h <;> rw [h] <;> simp [h1]
  have hent := ratSolve_entry_bounds (sys M k) hbA hbr x hx q hq
  have h₁ : q.num.natAbs ≤ stageEntryBound (MaxMinorFinder.bareissMinor M).size
      ((MaxMinorFinder.bareissMinor M).size + 1) (2 ^ (((MaxMinorFinder.bareissMinor M).size + 2) * b)) := hent.1
  have h₂ : q.den ≤ stageEntryBound (MaxMinorFinder.bareissMinor M).size
      ((MaxMinorFinder.bareissMinor M).size + 1) (2 ^ (((MaxMinorFinder.bareissMinor M).size + 2) * b)) := hent.2
  have hB : Nat.log 2 (stageEntryBound (MaxMinorFinder.bareissMinor M).size ((MaxMinorFinder.bareissMinor M).size + 1)
      (2 ^ (((MaxMinorFinder.bareissMinor M).size + 2) * b))) + 1 ≤
      bareissBits (MaxMinorFinder.bareissMinor M).size ((MaxMinorFinder.bareissMinor M).size + 1) b :=
    log_bareissEntryBound_add_one_le _ _ _
  have e₁ := Nat.log_mono_right (b := 2) h₁
  have e₂ := Nat.log_mono_right (b := 2) h₂
  unfold ratBits
  omega

end Sizes

/-- The entries of `adj S` have at most `mulBits m n b` bits. -/
theorem ratBits_adjugate_bareissMinor_le {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    (M : Matrix α β ℚ) {b : ℕ} (hb : ∀ i j, RatHeightLE b (M i j)) (j k : Fin (MaxMinorFinder.bareissMinor M).size) :
    ratBits ((minor M).adjugate j k) ≤ mulBits (FinEnum.card α) (FinEnum.card β) b := by
  have hsol := sys_solution M k
  rw [adjugate_apply_eq_det_mul_ratSolve_minorTable (minor_det_ne_zero M) k j]
  change ratBits ((minor M).det * ((ratSolve (sys M k)).solution.getD []).getD j 0) ≤ _
  rw [hsol, Option.getD_some]
  have hmem : (List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ k).getD i 0) j).getD j 0 ∈
      List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ k).getD i 0) j := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt)]
    exact List.getElem_mem _
  have h₁ := ratBits_sys_le M hb k hsol hmem
  have h₂ : ratBits (minor M).det ≤ deltaMakeBits (FinEnum.card α) (FinEnum.card β) b :=
    ratBits_bareiss_delta_le M hb
  have h₃ := (sizes_rat_mul (w := 2) le_rfl (minor M).det
    ((List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ k).getD i 0) j).getD j 0)).1
  have h₄ : bareissBits (MaxMinorFinder.bareissMinor M).size ((MaxMinorFinder.bareissMinor M).size + 1) b ≤
      solveBits (FinEnum.card β) b :=
    solveBits_mono (bareiss_pivotRows_length_le_card M) le_rfl
  unfold mulBits
  omega

/-! ### The frames of the loops with calls -/

/-- The registers at or above the banks, other than those of `L`, are those of `x₀`. -/
def Frozen (L : List (Fin 155)) (x₀ y : Data 155) : Prop :=
  ∀ q : Fin 155, 124 ≤ q.val → q ∉ L → y.regs q = x₀.regs q

/-- The registers written by `scaleLoop`. -/
def scaleRegs : List (Fin 155) := [addr, tmp, jr, frontier]

/-- The registers written by `colLoop`. -/
def colRegs : List (Fin 155) := [kc, jr, ev, cell, xs, ca, addr, tmp, frontier]

/-- A register at or above the banks is none of the bank registers. -/
theorem bank_ne {q : Fin 155} (hq : 124 ≤ q.val) :
    q ≠ rsPa ∧ q ≠ rsPb ∧ q ≠ rsBeta ∧ q ≠ rsHalf ∧ q ≠ rsFrontier ∧ q ≠ mlPa ∧ q ≠ mlPb ∧ q ≠ mlBeta ∧
      q ≠ mlHalf ∧ q ≠ mlFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### The scaling of a column -/

section Scale

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]

/-- The entry `(j, k)` of `adj S`, for natural indices (`0` out of range). -/
def adjEntry (M : Matrix α β ℚ) (j k : ℕ) : ℚ :=
  if h : j < (MaxMinorFinder.bareissMinor M).size ∧ k < (MaxMinorFinder.bareissMinor M).size then
    (minor M).adjugate ⟨j, h.1⟩ ⟨k, h.2⟩
  else 0

omit [Fintype α] [Fintype β] in
/-- `adjEntry` in range. -/
theorem adjEntry_eq (M : Matrix α β ℚ) (j k : Fin (MaxMinorFinder.bareissMinor M).size) :
    adjEntry M j k = (minor M).adjugate j k := by
  rw [adjEntry, dite_eq_left ⟨j.isLt, k.isLt⟩]

/-- The invariant of the loop over the entries of column `k` after `j` rounds: the cell `Ca + j'` points to the
rational `adj S j' k`, above `Ca + r`. -/
def ScaleInv (w : ℕ) (M : Matrix α β ℚ) (k : ℕ) (y₀ : Data 155) (Ca E : ℕ) (j : ℕ) (y : Data 155) : Prop :=
  Frozen scaleRegs y₀ y ∧ (∀ a < Ca, y.mem a = y₀.mem a) ∧
    Ca + (MaxMinorFinder.bareissMinor M).size ≤ y.regs frontier ∧
    y.regs frontier ≤ Ca + (MaxMinorFinder.bareissMinor M).size + j * E ∧
    ∀ j' < j, RatAbove w y.mem (y.mem (Ca + j')) (adjEntry M j' k) (Ca + (MaxMinorFinder.bareissMinor M).size)
      (y.regs frontier)

/-- The instruction bound of one entry of a column. -/
def scaleTime (m n b : ℕ) : ℕ := RatMul.time (mulBits m n b) (mulBits m n b) + 13

/-- **One entry of a column**: `δ x_j` (`RatMul`) into the column array. -/
private theorem scale_step {w : ℕ} (hw : 2 ≤ w) {M : Matrix α β ℚ} {b Ca X D Fs k : ℕ}
    (hk : k < (MaxMinorFinder.bareissMinor M).size) {y₀ : Data 155}
    (hX : VecAt w y₀.mem X (fun j : Fin (MaxMinorFinder.bareissMinor M).size =>
      (List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ ⟨k, hk⟩).getD i 0) j).getD j 0) Fs)
    (hδ : RatAt w y₀.mem D (MaxMinorFinder.bareiss.delta M) Fs) (hFs : Fs ≤ Ca)
    (hxs : y₀.regs xs = X) (hca : y₀.regs ca = Ca) (hpd : y₀.regs pdelta = D)
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hone : y₀.regs one = 1)
    (hb : ∀ i j, RatHeightLE b (M i j))
    (hfit : Fits w (Ca + (MaxMinorFinder.bareissMinor M).size + (MaxMinorFinder.bareissMinor M).size *
      RatMul.alloc (mulBits (FinEnum.card α) (FinEnum.card β) b) (mulBits (FinEnum.card α) (FinEnum.card β) b)))
    (y : Data 155)
    (hy : ScaleInv w M k y₀ Ca (RatMul.alloc (mulBits (FinEnum.card α) (FinEnum.card β) b)
      (mulBits (FinEnum.card α) (FinEnum.card β) b)) (y.regs jr) y)
    (hj : y.regs jr < (MaxMinorFinder.bareissMinor M).size) :
    ∃ z, ExecWithin w scaleBody y z (scaleTime (FinEnum.card α) (FinEnum.card β) b) ∧
      ScaleInv w M k y₀ Ca (RatMul.alloc (mulBits (FinEnum.card α) (FinEnum.card β) b)
        (mulBits (FinEnum.card α) (FinEnum.card β) b)) (y.regs jr + 1) z ∧ z.regs jr = y.regs jr + 1 := by
  set E := RatMul.alloc (mulBits (FinEnum.card α) (FinEnum.card β) b) (mulBits (FinEnum.card α) (FinEnum.card β) b)
    with hE
  obtain ⟨hfz, hmem, hF₀, hF₁, hcells⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jr = v := ⟨_, rfl⟩
  rw [hjv] at hj hF₁ hcells ⊢
  have r_xs : y.regs xs = X := (hfz xs (by decide) (by decide)).trans hxs
  have r_ca : y.regs ca = Ca := (hfz ca (by decide) (by decide)).trans hca
  have r_pd : y.regs pdelta = D := (hfz pdelta (by decide) (by decide)).trans hpd
  have r_beta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hbeta
  have r_half : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hhalf
  have r_one : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hone
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀ hF₁ hcells
  -- the solution entry
  have hXlen : X + (MaxMinorFinder.bareissMinor M).size < Fs := hX.1
  obtain ⟨P, hP⟩ : ∃ P, y₀.mem (X + 1 + jv) = P := ⟨_, rfl⟩
  have hxP : RatAt w y₀.mem P
      ((List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ ⟨k, hk⟩).getD i 0) j).getD jv 0) Fs := by
    have := hX.2.2 ⟨jv, hj⟩
    rw [hP] at this
    exact this
  obtain ⟨xj, hxj⟩ : ∃ q,
      (List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ ⟨k, hk⟩).getD i 0) j).getD jv 0 = q := ⟨_, rfl⟩
  rw [hxj] at hxP
  have hrd : y.mem (X + 1 + jv) = P := by rw [hmem _ (by omega), hP]
  have hxP' : RatAt w y.mem P xj Fy := (hxP.mono_mem fun a ha => hmem a (by omega)).mono (by omega)
  have hδ' : RatAt w y.mem D (MaxMinorFinder.bareiss.delta M) Fy :=
    (hδ.mono_mem fun a ha => hmem a (by omega)).mono (by omega)
  -- sizes
  have hsol := sys_solution M ⟨k, hk⟩
  have hxmem : xj ∈ List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ ⟨k, hk⟩).getD i 0) j := by
    rw [← hxj, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj)]
    exact List.getElem_mem _
  have hbx := ratBits_sys_le M hb ⟨k, hk⟩ hsol hxmem
  have hbd : ratBits (MaxMinorFinder.bareiss.delta M) ≤ deltaMakeBits (FinEnum.card α) (FinEnum.card β) b :=
    ratBits_bareiss_delta_le M hb
  have hsb : bareissBits (MaxMinorFinder.bareissMinor M).size ((MaxMinorFinder.bareissMinor M).size + 1) b ≤
      solveBits (FinEnum.card β) b :=
    solveBits_mono (bareiss_pivotRows_length_le_card M) le_rfl
  have hn₁ : ratBits (MaxMinorFinder.bareiss.delta M) + ratBits xj ≤ mulBits (FinEnum.card α) (FinEnum.card β) b := by
    unfold mulBits; omega
  have hd₁ := iqs_ratDigits_le_ratBits hw (MaxMinorFinder.bareiss.delta M)
  have hd₂ := iqs_ratDigits_le_ratBits hw xj
  have hl₁ : ratDigits w (MaxMinorFinder.bareiss.delta M) + ratDigits w xj ≤
      mulBits (FinEnum.card α) (FinEnum.card β) b := by omega
  have hAl : RatMul.alloc (ratBits (MaxMinorFinder.bareiss.delta M) + ratBits xj)
      (ratDigits w (MaxMinorFinder.bareiss.delta M) + ratDigits w xj) ≤ E := by
    rw [hE]; exact ratMulAlloc_mono hn₁ hl₁
  have hstep : (jv + 1) * E = jv * E + E := Nat.succ_mul _ _
  have hle : (jv + 1) * E ≤ (MaxMinorFinder.bareissMinor M).size * E := Nat.mul_le_mul_right _ hj
  have hf₁ : Fits w (X + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (X + 1 + jv) := hfit.of_le (by omega)
  have hf₃ : Fits w (Ca + jv) := hfit.of_le (by omega)
  have hf₄ : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold scaleBody
  wram_exec [r_xs, r_one, hjv, hrd, r_pd, r_beta, r_half, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (RatMul.exec hw (y₁.comap (natBank (k := 77) (n := 155) (by norm_num)))
    (q₁ := MaxMinorFinder.bareiss.delta M) (q₂ := xj) (f := Fy)
    (by show y₁.regs mlBeta = radix w; subst hy₁; wram_simp [r_beta])
    (by show y₁.regs mlHalf = w / 2; subst hy₁; wram_simp [r_half])
    (by show y₁.regs mlFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show RatAt w y₁.mem (y₁.regs mlPa) _ Fy; rw [em]; subst hy₁; wram_simp [r_pd]; exact hδ')
    (by show RatAt w y₁.mem (y₁.regs mlPb) _ Fy; rw [em]; subst hy₁; wram_simp; exact hxP')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hR₂a, hR₂b, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mlRes = Fy := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mlFrontier = F := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem Fy (MaxMinorFinder.bareiss.delta M * xj) F₂ := hF₂ ▸ hR₂
  have hFyF₂ : Fy < F₂ := by have := hR₂'.1; omega
  have hhi₂' : F₂ ≤ Fy + E := le_trans (hF₂ ▸ hhi₂) (by omega)
  have g : ∀ q : Fin 155, 124 ≤ q.val → q ≠ addr → q ≠ tmp → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂
    obtain ⟨-, -, -, -, -, c₁, c₂, c₃, c₄, c₅⟩ := bank_ne hq
    rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁; wram_simp
  have k₁ : y₂.regs jr = jv := by rw [g jr (by decide) (by decide) (by decide), hjv]
  have k₂ : y₂.regs one = 1 := by rw [g one (by decide) (by decide) (by decide), r_one]
  have k₃ : y₂.regs ca = Ca := by rw [g ca (by decide) (by decide) (by decide), r_ca]
  -- the new entry: `δ x_j = adj S j k`
  have hval : MaxMinorFinder.bareiss.delta M * xj = adjEntry M jv k := by
    rw [adjEntry_eq M ⟨jv, hj⟩ ⟨k, hk⟩,
      adjugate_apply_eq_det_mul_ratSolve_minorTable (minor_det_ne_zero M) ⟨k, hk⟩ ⟨jv, hj⟩]
    change (minor M).det * xj = (minor M).det * ((ratSolve (sys M ⟨k, hk⟩)).solution.getD []).getD jv 0
    rw [hsol, Option.getD_some, hxj]
  have hnew : RatAbove w y₂.mem Fy (adjEntry M jv k) (Ca + (MaxMinorFinder.bareissMinor M).size) F₂ := by
    rw [← hval]
    exact ⟨by omega, by omega, by omega, hR₂'⟩
  wram_exec [hr₂, hF₂, k₁, k₂, k₃]
  have hTm := ratMulTime_mono hn₁ hl₁
  refine ⟨by unfold scaleTime; omega, ⟨fun q hq hS => ?_, fun a ha => ?_, ?_, ?_, fun j' hj' => ?_⟩,
    by wram_simp⟩
  · have hS' := hS
    simp only [scaleRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hS'
    wram_simp
    rw [g q hq b₁ b₂]
    exact hfz q hq hS
  · wram_simp
    rw [hmem₂ a (by omega), em, hmem a ha]
  · wram_simp; omega
  · wram_simp; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'' | rfl
    · have hold := hcells j' hj''
      have hcell2 : y₂.mem (Ca + j') = y.mem (Ca + j') := by rw [hmem₂ _ (by omega), em]
      wram_simp
      rw [hcell2]
      exact ((hold.mono_mem fun a ha => by rw [hmem₂ a ha, em]).mono (by omega)).update_of_lt (by omega)
    · wram_simp
      exact hnew.update_of_lt (by omega)

end Scale

/-! ### One column -/

section Col

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]

/-- The invariant of the loop over the columns after `k` rounds, from the data `x₀` at its start: the column table at
`Cb` holds, for every `k' < k`, the address of a column array whose `r` cells point to the rationals `adj S j k'`,
above `Cb + r`. -/
def ColInv (w : ℕ) (M : Matrix α β ℚ) (x₀ : Data 155) (Cb Ec : ℕ) (k : ℕ) (y : Data 155) : Prop :=
  Frozen colRegs x₀ y ∧ (∀ a < Cb, y.mem a = x₀.mem a) ∧
    Cb + (MaxMinorFinder.bareissMinor M).size ≤ y.regs frontier ∧
    y.regs frontier ≤ Cb + (MaxMinorFinder.bareissMinor M).size + k * Ec ∧
    ∀ k' < k, Cb + (MaxMinorFinder.bareissMinor M).size ≤ y.mem (Cb + k') ∧
      y.mem (Cb + k') + (MaxMinorFinder.bareissMinor M).size ≤ y.regs frontier ∧
      ∀ j < (MaxMinorFinder.bareissMinor M).size,
        RatAbove w y.mem (y.mem (y.mem (Cb + k') + j)) (adjEntry M j k') (Cb + (MaxMinorFinder.bareissMinor M).size)
          (y.regs frontier)

set_option maxHeartbeats 1000000 in
/-- **One column of `adj S`**: `e_k`, the solve, the scaling, and the column table entry. -/
private theorem col_step {w : ℕ} (hw : 2 ≤ w) {M : Matrix α β ℚ} {b Sb Zp Op Cb D : ℕ} {x₀ : Data 155}
    (hT : RatTableAt w x₀.mem Sb (iqsMinorTable (minor M)) Cb) (hZ : RatAt w x₀.mem Zp 0 Cb)
    (hO : RatAt w x₀.mem Op 1 Cb) (hδ : RatAt w x₀.mem D (MaxMinorFinder.bareiss.delta M) Cb)
    (hx₀kk : x₀.regs kk = (MaxMinorFinder.bareissMinor M).size) (hx₀stab : x₀.regs stab = Sb)
    (hx₀zp : x₀.regs zp = Zp) (hx₀op : x₀.regs op = Op) (hx₀ctab : x₀.regs ctab = Cb) (hx₀pd : x₀.regs pdelta = D)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1)
    (hb : ∀ i j, RatHeightLE b (M i j))
    (hfit : Fits w (Cb + (MaxMinorFinder.bareissMinor M).size +
      (MaxMinorFinder.bareissMinor M).size * colAlloc (FinEnum.card α) (FinEnum.card β) b))
    (y : Data 155) (hy : ColInv w M x₀ Cb (colAlloc (FinEnum.card α) (FinEnum.card β) b) (y.regs kc) y)
    (hk : y.regs kc < (MaxMinorFinder.bareissMinor M).size) :
    ∃ z, ExecWithin w colBody y z (colTime (FinEnum.card α) (FinEnum.card β) b) ∧
      ColInv w M x₀ Cb (colAlloc (FinEnum.card α) (FinEnum.card β) b) (y.regs kc + 1) z ∧
      z.regs kc = y.regs kc + 1 := by
  obtain ⟨hfz, hmem, hF₀, hF₁, hcols⟩ := hy
  obtain ⟨kv, hkv⟩ : ∃ v, y.regs kc = v := ⟨_, rfl⟩
  rw [hkv] at hk hF₁ hcols ⊢
  have r_kk : y.regs kk = (MaxMinorFinder.bareissMinor M).size := (hfz kk (by decide) (by decide)).trans hx₀kk
  have r_stab : y.regs stab = Sb := (hfz stab (by decide) (by decide)).trans hx₀stab
  have r_zp : y.regs zp = Zp := (hfz zp (by decide) (by decide)).trans hx₀zp
  have r_op : y.regs op = Op := (hfz op (by decide) (by decide)).trans hx₀op
  have r_ctab : y.regs ctab = Cb := (hfz ctab (by decide) (by decide)).trans hx₀ctab
  have r_pd : y.regs pdelta = D := (hfz pdelta (by decide) (by decide)).trans hx₀pd
  have r_beta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have r_half : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have r_one : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fk, hFk⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFk] at hF₀ hF₁ hcols
  set r := (MaxMinorFinder.bareissMinor M).size with hr
  have hrn : r ≤ FinEnum.card β := bareiss_pivotRows_length_le_card M
  set Ec := colAlloc (FinEnum.card α) (FinEnum.card β) b with hEc
  set E := RatMul.alloc (mulBits (FinEnum.card α) (FinEnum.card β) b) (mulBits (FinEnum.card α) (FinEnum.card β) b)
    with hE
  set RA := RatSolveW.alloc (FinEnum.card β) (FinEnum.card β) b (solveBits (FinEnum.card β) b) with hRA
  have hEc' : Ec = RA + FinEnum.card β * E + 2 * FinEnum.card β + 1 := by rw [hEc, hRA, hE]; rfl
  have hrE : r * E ≤ FinEnum.card β * E := Nat.mul_le_mul_right _ hrn
  have hstep : (kv + 1) * Ec = kv * Ec + Ec := Nat.succ_mul _ _
  have hle : (kv + 1) * Ec ≤ r * Ec := Nat.mul_le_mul_right _ hk
  have hfit' : Fits w (Fk + Ec) := hfit.of_le (by omega)
  -- the inputs, below `Cb`
  have hTy : RatTableAt w y.mem Sb (iqsMinorTable (minor M)) Cb := hT.mono_mem fun a ha => hmem a ha
  have hZy : RatAt w y.mem Zp 0 Cb := hZ.mono_mem fun a ha => hmem a ha
  have hOy : RatAt w y.mem Op 1 Cb := hO.mono_mem fun a ha => hmem a ha
  have hδy : RatAt w y.mem D (MaxMinorFinder.bareiss.delta M) Cb := hδ.mono_mem fun a ha => hmem a ha
  have hCbr : Cb + r ≤ Fk := hF₀
  have hf₁ : Fits w (Fk + 1) := hfit'.of_le (by omega)
  have hf₂ : Fits w (Fk + 1 + r) := hfit'.of_le (by omega)
  -- the unit vector
  unfold colBody
  wram_exec [hFk, r_kk, r_one]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs jr = 0 ∧ y₁.regs cell = Fk + 1 ∧ y₁.regs kc = kv ∧ y₁.regs op = Op ∧ y₁.regs zp = Zp ∧
      y₁.regs one = 1 ∧ y₁.regs kk = r ∧ y₁.regs ev = Fk ∧ y₁.regs frontier = Fk + 1 + r := by
    subst hy₁; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hFk, hkv, r_op, r_zp, r_one, r_kk]
  obtain ⟨e₁a, e₁b, e₁c, e₁d, e₁e, e₁f, e₁g, e₁h, e₁i⟩ := e₁
  have hm₁ : ∀ a, a ≠ Fk → y₁.mem a = y.mem a := fun a ha => by subst hy₁; wram_simp
  have hm₁k : y₁.mem Fk = r := by subst hy₁; wram_simp [hFk, r_kk]
  have hI₁ : UnitInv y₁ (Fk + 1) kv Op Zp (y₁.regs jr) y₁ := by
    rw [e₁a]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jr) (limit := kk) (N := r) (T := 5) (body := unitBody)
    (fun j y' => UnitInv y₁ (Fk + 1) kv Op Zp j y')
    (fun y' hy' => (hy'.1 kk (by decide)).trans e₁g)
    (fun y' hy' hj => unit_step y₁ e₁b e₁c e₁d e₁e e₁f hf₂ y' hy' hj) (by rw [e₁a]; omega) hI₁
  rw [e₁a, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hreg₂, hmem₂, hcell₂⟩ := hI₂
  have g₂ : ∀ q : Fin 155, q ≠ addr → q ≠ jr → y₂.regs q = y₁.regs q := fun q b₁ b₂ =>
    hreg₂ q (by simp only [unitRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨b₁, b₂⟩)
  have hm₂ : ∀ a < Fk + 1, y₂.mem a = y₁.mem a := hmem₂
  -- the unit vector `e_k` and the table of `S`, below `Fk + 1 + r`
  have hk' : kv < (MaxMinorFinder.bareissMinor M).size := hk
  have hvec : VecAt w y₂.mem Fk (fun i : Fin (sys M ⟨kv, hk'⟩).matrix.numRows =>
      (sys M ⟨kv, hk'⟩).rhs.getD i.val 0) (Fk + 1 + r) := by
    refine ⟨show Fk + r < Fk + 1 + r by omega, show y₂.mem Fk = r by rw [hm₂ _ (by omega), hm₁k],
      fun i => ?_⟩
    have hi : (i : ℕ) < r := i.isLt
    rw [hcell₂ i hi]
    change RatAt w y₂.mem _ ((iqsUnitList r ⟨kv, hk'⟩).getD i.val 0) _
    have hgd : (iqsUnitList r ⟨kv, hk'⟩).getD i.val 0 = if (i : ℕ) = kv then 1 else 0 := by
      have := getD_iqsUnitList (r := r) ⟨kv, hk'⟩ ⟨i, hi⟩
      rw [this]
      by_cases h : (i : ℕ) = kv
      · rw [ite_eq_left (Fin.ext h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (congrArg Fin.val h')), ite_eq_right h]
    rw [hgd]
    by_cases h : (i : ℕ) = kv
    · rw [ite_eq_left h, ite_eq_left h]
      exact ((hOy.mono_mem fun a ha => by rw [hm₂ a (by omega), hm₁ a (by omega)]).mono (by omega))
    · rw [ite_eq_right h, ite_eq_right h]
      exact ((hZy.mono_mem fun a ha => by rw [hm₂ a (by omega), hm₁ a (by omega)]).mono (by omega))
  have hTab : RatTableAt w y₂.mem Sb (sys M ⟨kv, hk'⟩).matrix (Fk + 1 + r) :=
    (hTy.mono_mem fun a ha => by rw [hm₂ a (by omega), hm₁ a (by omega)]).mono (by omega)
  have hbA : ∀ i : Fin (sys M ⟨kv, hk'⟩).matrix.numRows, ∀ j : Fin (sys M ⟨kv, hk'⟩).matrix.numCols,
      ((sys M ⟨kv, hk'⟩).matrix.toMatrix i j).num.natAbs ≤ 2 ^ b ∧
        ((sys M ⟨kv, hk'⟩).matrix.toMatrix i j).den ≤ 2 ^ b := by
    intro i j
    rw [RatTable.toMatrix_apply]
    exact (iqsMinorTable_entry (minor M) i j) ▸ hb _ _
  have hbr : ∀ i : Fin (sys M ⟨kv, hk'⟩).matrix.numRows,
      ((sys M ⟨kv, hk'⟩).rhs.getD i.val 0).num.natAbs ≤ 2 ^ b ∧ ((sys M ⟨kv, hk'⟩).rhs.getD i.val 0).den ≤ 2 ^ b := by
    intro i
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    change ((iqsUnitList _ ⟨kv, hk'⟩).getD i.val 0).num.natAbs ≤ 2 ^ b ∧
      ((iqsUnitList _ ⟨kv, hk'⟩).getD i.val 0).den ≤ 2 ^ b
    rcases iqsUnitList_getD_cases _ ⟨kv, hk'⟩ i.val with h | h <;> rw [h] <;> simp [h1]
  -- the solve
  obtain ⟨K₀, hK₀⟩ : ∃ K, Nat.log 2 (stageEntryBound (sys M ⟨kv, hk'⟩).matrix.numRows
      ((sys M ⟨kv, hk'⟩).matrix.numCols + 1) (2 ^ (((sys M ⟨kv, hk'⟩).matrix.numCols + 2) * b))) + 1 = K := ⟨_, rfl⟩
  have hK₀le : K₀ ≤ solveBits (FinEnum.card β) b := by
    rw [← hK₀]
    have := log_bareissEntryBound_add_one_le r (r + 1) b
    exact this.trans (solveBits_mono hrn le_rfl)
  have hRA₀ : RatSolveW.alloc r r b K₀ ≤ RA := by rw [hRA]; exact ratSolveAlloc_mono hrn hrn le_rfl hK₀le
  have eA : RatSolveW.alloc (sys M ⟨kv, hk'⟩).matrix.numRows (sys M ⟨kv, hk'⟩).matrix.numCols b K₀ =
      RatSolveW.alloc r r b K₀ := rfl
  have hf₃ : Fits w (Fk + 1 + r + RatSolveW.alloc r r b K₀) := hfit'.of_le (by omega)
  have g₂' : y₂.regs stab = Sb ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs ev = Fk ∧
      y₂.regs frontier = Fk + 1 + r := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide)]
    · subst hy₁; wram_simp [r_stab]
    · subst hy₁; wram_simp [r_beta]
    · subst hy₁; wram_simp [r_half]
    · exact e₁h
    · exact e₁i
  obtain ⟨k₂s, k₂β, k₂h, k₂e, k₂f⟩ := g₂'
  wram_exec [k₂s, k₂β, k₂h, k₂e, k₂f]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (RatSolveW.exec hw (x₃.comap (natBank (k := 124) (n := 155) (by norm_num)))
    (sys := sys M ⟨kv, hk'⟩) (b := b) (f := Fk + 1 + r)
    (by show x₃.regs rsBeta = radix w; subst hx₃; wram_simp [k₂β])
    (by show x₃.regs rsHalf = w / 2; subst hx₃; wram_simp [k₂h])
    (by show x₃.regs rsFrontier = Fk + 1 + r; subst hx₃; wram_simp [k₂f])
    (by show RatTableAt w x₃.mem (x₃.regs rsPa) _ _; rw [em₃]; subst hx₃; wram_simp [k₂s]; exact hTab)
    (by show VecAt w x₃.mem (x₃.regs rsPb) _ _; rw [em₃]; subst hx₃; wram_simp [k₂e]; exact hvec)
    hbA hbr (by rw [hK₀, eA]; exact hf₃))
    renamed (natBank_injective _) with y₃ ⟨⟨-, hsol₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  rw [hK₀, eA] at hhi₃
  obtain ⟨X, hX⟩ : ∃ X, y₃.regs rsRes = X := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs rsFrontier = F := ⟨_, rfl⟩
  obtain ⟨-, hXlo₀, hXvec₀⟩ := hsol₃ _ (sys_solution M ⟨kv, hk'⟩)
  have hXvec : VecAt w y₃.mem X (fun j : Fin (sys M ⟨kv, hk'⟩).matrix.numCols =>
      (List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ ⟨kv, hk'⟩).getD i 0) j).getD j.val 0) F₃ := by
    rw [← hX, ← hF₃]; exact hXvec₀
  have hXlo : Fk + 1 + r ≤ X := by rw [← hX]; exact hXlo₀
  have hlo₃' : Fk + 1 + r ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ Fk + 1 + r + RatSolveW.alloc r r b K₀ := by rw [← hF₃]; exact hhi₃
  have hm₃ : ∀ a < Fk + 1 + r, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 155, 124 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ (by omega))
  have k₃ : y₃.regs kk = r ∧ y₃.regs one = 1 ∧ y₃.regs pdelta = D ∧ y₃.regs beta = radix w ∧
      y₃.regs half = w / 2 ∧ y₃.regs ctab = Cb ∧ y₃.regs kc = kv := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;> wram_simp <;>
      rw [g₂ _ (by decide) (by decide)] <;> subst hy₁ <;> wram_simp [r_kk, r_one, r_pd, r_beta, r_half, r_ctab, hkv]
  obtain ⟨k₃k, k₃o, k₃d, k₃β, k₃h, k₃c, k₃kc⟩ := k₃
  have hf₄ : Fits w (F₃ + r) := hfit'.of_le (by omega)
  -- the scaling
  wram_exec [hX, hF₃, k₃k]
  refine WP.name fun y₄ hy₄ => ?_
  have e₄ : y₄.regs jr = 0 ∧ y₄.regs xs = X ∧ y₄.regs ca = F₃ ∧ y₄.regs pdelta = D ∧ y₄.regs beta = radix w ∧
      y₄.regs half = w / 2 ∧ y₄.regs one = 1 ∧ y₄.regs kk = r ∧ y₄.regs frontier = F₃ + r := by
    subst hy₄; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hX, hF₃, k₃d, k₃β, k₃h, k₃o, k₃k]
  obtain ⟨e₄a, e₄b, e₄c, e₄d, e₄e, e₄f, e₄g, e₄h, e₄i⟩ := e₄
  have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
  have hXvec' : VecAt w y₄.mem X (fun j : Fin (MaxMinorFinder.bareissMinor M).size =>
      (List.ofFn fun j => ((minor M)⁻¹ *ᵥ fun i => (iqsUnitList _ ⟨kv, hk'⟩).getD i 0) j).getD j 0) F₃ := by
    rw [em₄]; exact hXvec
  have hδ₄ : RatAt w y₄.mem D (MaxMinorFinder.bareiss.delta M) F₃ := by
    rw [em₄]
    exact (hδy.mono_mem fun a ha => by rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a (by omega)]).mono (by omega)
  have hscale : F₃ + r + r * E ≤ Fk + Ec := by omega
  have hI₄ : ScaleInv w M kv y₄ F₃ E (y₄.regs jr) y₄ := by
    rw [e₄a]
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, by rw [e₄i], by rw [e₄i]; omega,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  obtain ⟨y₅, hy₅, hI₅, -⟩ := ExecWithin.loop_count (index := jr) (limit := kk) (N := r)
    (T := scaleTime (FinEnum.card α) (FinEnum.card β) b) (body := scaleBody)
    (fun j y' => ScaleInv w M kv y₄ F₃ E j y')
    (fun y' hy' => (hy'.1 kk (by decide) (by decide)).trans e₄h)
    (fun y' hy' hj => scale_step hw hk' hXvec' hδ₄ le_rfl e₄b e₄c e₄d e₄e e₄f e₄g hb (hfit'.of_le hscale)
      y' hy' hj)
    (by rw [e₄a]; omega) hI₄
  rw [e₄a, Nat.sub_zero] at hy₅
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨hfz₅, hm₅, hF₅lo, hF₅hi, hcell₅⟩ := hI₅
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
  rw [hF₅] at hF₅lo hF₅hi hcell₅
  have k₅ : y₅.regs ctab = Cb ∧ y₅.regs kc = kv ∧ y₅.regs ca = F₃ ∧ y₅.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hfz₅ _ (by decide) (by decide)]
    · subst hy₄; wram_simp [k₃c]
    · subst hy₄; wram_simp [k₃kc]
    · exact e₄c
    · exact e₄g
  obtain ⟨k₅c, k₅k, k₅a, k₅o⟩ := k₅
  -- memory below `Fk` is unchanged up to `y₅`
  have hm₅' : ∀ a < Fk, y₅.mem a = y.mem a := fun a ha => by
    rw [hm₅ a (by omega), em₄, hm₃ a (by omega), hm₂ a (by omega), hm₁ a (by omega)]
  have hf₅ : Fits w (Cb + kv) := hfit.of_le (by omega)
  have hf₆ : Fits w (kv + 1) := hfit.of_le (by omega)
  have hkr : kv < r := hk'
  wram_exec [k₅c, k₅k, k₅a, k₅o]
  have hT₁ : r * (5 + 2) ≤ FinEnum.card β * 7 := Nat.mul_le_mul hrn le_rfl
  have hT₂ : r * (scaleTime (FinEnum.card α) (FinEnum.card β) b + 2) ≤
      FinEnum.card β * (RatMul.time (mulBits (FinEnum.card α) (FinEnum.card β) b)
        (mulBits (FinEnum.card α) (FinEnum.card β) b) + 15) := by
    unfold scaleTime
    exact Nat.mul_le_mul hrn (by omega)
  have hT₃ : RatSolveW.time (sys M ⟨kv, hk'⟩).matrix.numRows (sys M ⟨kv, hk'⟩).matrix.numCols b
      (Nat.log 2 (stageEntryBound (sys M ⟨kv, hk'⟩).matrix.numRows ((sys M ⟨kv, hk'⟩).matrix.numCols + 1)
        (2 ^ (((sys M ⟨kv, hk'⟩).matrix.numCols + 2) * b))) + 1) ≤
      RatSolveW.time (FinEnum.card β) (FinEnum.card β) b (solveBits (FinEnum.card β) b) := by
    rw [hK₀]; exact ratSolveTime_mono hrn hrn le_rfl hK₀le
  refine ⟨by unfold colTime; omega, ⟨fun q hq hS => ?_, fun a ha => ?_, ?_, ?_, fun k' hk'' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, c₅, -, -, -, -, -⟩ := bank_ne hq
    wram_simp
    rw [hfz₅ q hq (by simp only [scaleRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨b₇, b₈, b₂, b₉⟩)]
    subst hy₄; wram_simp
    rw [g₃ q hq]; subst hx₃; wram_simp
    rw [g₂ q b₇ b₂]; subst hy₁; wram_simp
    exact hfz q hq hS
  · wram_simp
    rw [hm₅' a (by omega), hmem a ha]
  · wram_simp; omega
  · wram_simp; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk'' with hk₁ | rfl
    · obtain ⟨c₁, c₂, c₃⟩ := hcols k' hk₁
      have hc : y₅.mem (Cb + k') = y.mem (Cb + k') := hm₅' _ (by omega)
      wram_simp
      rw [hc]
      refine ⟨c₁, by omega, fun j hj => ?_⟩
      have hc' : y₅.mem (y.mem (Cb + k') + j) = y.mem (y.mem (Cb + k') + j) := hm₅' _ (by omega)
      rw [hc']
      exact (((c₃ j hj).mono_mem fun a ha => hm₅' a ha).mono (by omega)).update_of_lt (by omega)
    · wram_simp
      refine ⟨by omega, by omega, fun j hj => ?_⟩
      have hlt : Cb + k' < Cb + r := by omega
      rw [hF₅]
      exact ((hcell₅ j hj).anti (L' := Cb + r) (by omega)).update_of_lt hlt

end Col

/-! ### The table of `S` and the constants -/

set_option maxHeartbeats 1000000 in
/-- **The head of the program**: the table of `S` at `f` and the rationals `0`, `1` and the column table after it. -/
private theorem head_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 155) {α β : Type} [FinEnum α] [FinEnum β]
    {M : Matrix α β ℚ} {f pM pS pD F₀ Cb : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpm : x.regs pm = pM) (hps : x.regs pst = pS) (hpd : x.regs pdelta = pD)
    (hM : FMatAt w x.mem pM M f) (hst : BareissStateAt w x.mem pS (MaxMinorFinder.bareissState M) f)
    (hF₀ : f + 2 + (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size = F₀)
    (hCb : F₀ + 11 = Cb) (hfit : Fits w (Cb + (MaxMinorFinder.bareissMinor M).size)) :
    ∃ y, ExecWithin w head x y
        (15 * ((MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size) + 52) ∧
      RatTableAt w y.mem f (iqsMinorTable (minor M)) Cb ∧ RatAt w y.mem F₀ 0 Cb ∧ RatAt w y.mem (F₀ + 6) 1 Cb ∧
      y.regs zp = F₀ ∧ y.regs op = F₀ + 6 ∧ y.regs ctab = Cb ∧
      y.regs frontier = Cb + (MaxMinorFinder.bareissMinor M).size ∧ y.regs kc = 0 ∧
      y.regs kk = (MaxMinorFinder.bareissMinor M).size ∧ y.regs stab = f ∧ y.regs pdelta = pD ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs one = 1 ∧
      y.regs rsq = (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size ∧ y.regs two = 2 ∧
      y.regs pm = pM ∧ y.regs pst = pS ∧ (∀ a < f, y.mem a = x.mem a) := by
  have hT : RatTableAt w x.mem pM (MaxMinorFinder.bareissTable M) f := (FMatAt.iff_ratTableAt M).1 hM
  have hcn : x.mem (pM + 1) = FinEnum.card β := hT.2.2.2.1
  have hMsz : pM + 2 + FinEnum.card α * FinEnum.card β ≤ f := hT.2.1
  have hS6 : pS + 6 ≤ f := hst.1
  have hkk : x.mem (pS + 2) = (MaxMinorFinder.bareissMinor M).size := hst.2.2.2.1
  have hrows := hst.2.2.2.2.2.1
  have hcols := hst.2.2.2.2.2.2.1
  obtain ⟨P, hP⟩ : ∃ P, x.mem (pS + 3) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, x.mem (pS + 4) = Q := ⟨_, rfl⟩
  rw [hP] at hrows
  rw [hQ] at hcols
  have hPr : P + (MaxMinorFinder.bareissMinor M).size ≤ f := hrows.1
  have hQr : Q + (MaxMinorFinder.bareissMinor M).size ≤ f := by
    have := hcols.1; rw [bareiss_pivotCols_length] at this; exact this
  set r := (MaxMinorFinder.bareissMinor M).size with hr
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (pS + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (pS + 2 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (pS + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (pM + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (pM + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (r * r) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + r * r) := hfit.of_le (by omega)
  have hP3 : x.mem (pS + 2 + 1) = P := by rw [show pS + 2 + 1 = pS + 3 by omega, hP]
  have hQ4 : x.mem (pS + 2 + 1 + 1) = Q := by rw [show pS + 2 + 1 + 1 = pS + 4 by omega, hQ]
  -- the table of `S`
  unfold head init consts
  wram_exec [hps, hpm, hkk, hP3, hQ4, hcn, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs ix = 0 ∧ x₁.regs kk = r ∧ x₁.regs nc = FinEnum.card β ∧ x₁.regs prow = P ∧
      x₁.regs pcol = Q ∧ x₁.regs src = pM + 2 ∧ x₁.regs cell = f + 2 ∧ x₁.regs one = 1 ∧ x₁.regs rsq = r * r ∧
      x₁.regs stab = f ∧ x₁.regs frontier = f + 2 + r * r ∧ x₁.regs two = 2 ∧ x₁.regs zero = 0 ∧
      x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧ x₁.regs pm = pM ∧ x₁.regs pst = pS ∧ x₁.regs pdelta = pD := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hps, hpm, hpd, hkk, hP3, hQ4, hcn, hf, hbeta, hhalf]
  obtain ⟨e₁ix, e₁kk, e₁nc, e₁pr, e₁pc, e₁src, e₁cell, e₁one, e₁rsq, e₁stab, e₁fr, e₁two, e₁zero, e₁β, e₁h, e₁pm,
    e₁ps, e₁pd⟩ := e₁
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hm₁f : x₁.mem f = r ∧ x₁.mem (f + 1) = r := by
    subst hx₁; constructor <;> wram_simp [hkk, hf]
  have hrow₁ : ∀ a < r, x₁.mem (P + a) < FinEnum.card α := fun a ha => by
    rw [hm₁ _ (by omega), hrows.2 a ha, List.getD_eq_getElem]; exact bareiss_pivotRow_lt M ha
  have hcol₁ : ∀ c < r, x₁.mem (Q + c) < FinEnum.card β := fun c hc => by
    have hc' : c < (MaxMinorFinder.bareissState M).pivotCols.length := by rw [bareiss_pivotCols_length]; exact hc
    rw [hm₁ _ (by omega), hcols.2 c hc', List.getD_eq_getElem]; exact bareiss_pivotCol_lt M hc'
  have hI₁ : SubInv x₁ (f + 2) pM (FinEnum.card β) r P Q (x₁.regs ix) x₁ := by
    rw [e₁ix]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun e' he' => absurd he' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁', -⟩ := ExecWithin.loop_count (index := ix) (limit := rsq) (N := r * r) (T := 13)
    (body := subBody) (fun e y' => SubInv x₁ (f + 2) pM (FinEnum.card β) r P Q e y')
    (fun y' hy' => (hy'.1 rsq (by decide)).trans e₁rsq)
    (fun y' hy' he => sub_step x₁ e₁kk e₁nc e₁pr e₁pc e₁src e₁cell e₁one (by omega) (by omega) (by omega) hrow₁
      hcol₁ (hfit.of_le (by omega)) y' hy' he)
    (by rw [e₁ix]; omega) hI₁
  rw [e₁ix, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hreg₁, hmem₁, hcell₁⟩ := hI₁'
  have g₁ : ∀ q : Fin 155, q ≠ ra → q ≠ cb → q ≠ addr → q ≠ ix → q ≠ tmp → y₁.regs q = x₁.regs q :=
    fun q b₁ b₂ b₃ b₄ b₅ => hreg₁ q (by
      simp only [subRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨b₁, b₂, b₃, b₄, b₅⟩)
  -- the table of `S` is valid below `f + 2 + r²`
  have hent : ∀ i (hi : i < r) j (hj : j < r), (iqsMinorTable (minor M)).entry i j =
      (MaxMinorFinder.bareissTable M).entry (MaxMinorFinder.bareissState M).pivotRows[i]
        ((MaxMinorFinder.bareissState M).pivotCols[j]'(by rw [bareiss_pivotCols_length]; exact hj)) :=
    fun i hi j hj => (iqsMinorTable_entry (minor M) ⟨i, hi⟩ ⟨j, hj⟩).trans (bareissMinor_entry_eq M ⟨i, hi⟩ ⟨j, hj⟩)
  have hTab : RatTableAt w y₁.mem f (iqsMinorTable (minor M)) (f + 2 + r * r) := by
    refine ⟨iqsMinorTable_wellFormed _, show f + 2 + r * r ≤ f + 2 + r * r from le_rfl,
      show y₁.mem f = r by rw [hmem₁ _ (by omega), hm₁f.1],
      show y₁.mem (f + 1) = r by rw [hmem₁ _ (by omega), hm₁f.2], fun i hi j hj => ?_⟩
    have hi' : i < r := hi
    have hj' : j < r := hj
    have hij : i * r + j < r * r := idx_lt hi' hj'
    have hdiv : (i * r + j) / r = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj', Nat.zero_add]
    have hmod : (i * r + j) % r = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
    have hjc : j < (MaxMinorFinder.bareissState M).pivotCols.length := by rw [bareiss_pivotCols_length]; exact hj'
    have hc := hcell₁ (i * r + j) hij
    have hpi := bareiss_pivotRow_lt M hi'
    have hpj := bareiss_pivotCol_lt M hjc
    have hidx := idx_lt hpi hpj
    have e₁' : x₁.mem (P + i) = (MaxMinorFinder.bareissState M).pivotRows[i] := by
      rw [hm₁ _ (by omega), hrows.2 i hi', List.getD_eq_getElem _ _ hi']
    have e₂' : x₁.mem (Q + j) = (MaxMinorFinder.bareissState M).pivotCols[j] := by
      rw [hm₁ _ (by omega), hcols.2 j hjc, List.getD_eq_getElem _ _ hjc]
    rw [hdiv, hmod, e₁', e₂', hm₁ _ (by omega)] at hc
    change RatAt w y₁.mem (y₁.mem (f + 2 + (i * r + j))) ((iqsMinorTable (minor M)).entry i j) (f + 2 + r * r)
    rw [hc, hent i hi' j hj']
    have := hT.2.2.2.2 _ hpi _ hpj
    exact (this.mono_mem fun a ha => by rw [hmem₁ a (by omega), hm₁ a ha]).mono (by omega)
  -- the constants
  rw [hF₀] at hTab
  have k₁ : y₁.regs frontier = F₀ ∧ y₁.regs two = 2 ∧ y₁.regs zero = 0 ∧ y₁.regs one = 1 ∧ y₁.regs kk = r ∧
      y₁.regs stab = f ∧ y₁.regs pdelta = pD ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧
      y₁.regs rsq = r * r ∧ y₁.regs pm = pM ∧ y₁.regs pst = pS := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [g₁ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [e₁fr, hF₀]
    · exact e₁two
    · exact e₁zero
    · exact e₁one
    · exact e₁kk
    · exact e₁stab
    · exact e₁pd
    · exact e₁β
    · exact e₁h
    · exact e₁rsq
    · exact e₁pm
    · exact e₁ps
  obtain ⟨k₁f, k₁t, k₁z, k₁o, k₁k, k₁s, k₁d, k₁β, k₁h, k₁r, k₁m, k₁p⟩ := k₁
  have hc₁ : Fits w (F₀ + 1) := hfit.of_le (by omega)
  have hc₂ : Fits w (F₀ + 2) := hfit.of_le (by omega)
  have hc₃ : Fits w (F₀ + 2 + 2) := hfit.of_le (by omega)
  have hc₄ : Fits w (F₀ + 2 + 1) := hfit.of_le (by omega)
  have hc₅ : Fits w (F₀ + 2 + 1 + 1) := hfit.of_le (by omega)
  have hc₆ : Fits w (F₀ + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hc₇ : Fits w (F₀ + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hc₈ : Fits w (F₀ + 2 + 1 + 1 + 1 + 1 + 2) := hfit.of_le (by omega)
  have hc₉ : Fits w (F₀ + 2 + 1 + 1 + 1 + 1 + 2 + 1) := hfit.of_le (by omega)
  have hc₁₀ : Fits w (F₀ + 2 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hc₁₁ : Fits w (F₀ + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1) := hfit.of_le (by omega)
  have hc₁₂ : Fits w (F₀ + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hc₁₃ : Fits w (F₀ + 2 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + r) := hfit.of_le (by omega)
  wram_exec [k₁f, k₁t, k₁z, k₁o, k₁k]
  have hrs : r * r = (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · exact (hTab.mono_mem fun a ha => by wram_simp).mono (by omega)
  · refine RatVec.ratAt_zero hw ?_ ?_ ?_ ?_ ?_ ?_ (by omega) <;> wram_simp [k₁f, k₁t, k₁z, k₁o]
  · refine iqs_ratAt_one hw ?_ ?_ ?_ ?_ ?_ (by omega) <;> wram_simp [k₁f, k₁t, k₁z, k₁o]
  all_goals first
    | (wram_simp [k₁f, k₁t, k₁z, k₁o, k₁k, k₁s, k₁d, k₁β, k₁h, k₁r, k₁m, k₁p]; done)
    | (wram_simp [k₁f, k₁t, k₁z, k₁o, k₁k, k₁s, k₁d, k₁β, k₁h, k₁r, k₁m, k₁p]; omega)
    | (intro a ha; wram_simp; rw [hmem₁ a (by omega), hm₁ a ha])

/-! ### The gathering -/

set_option maxHeartbeats 1000000 in
/-- **The tail of the program**: `adj S` from the column table at `Cb`. -/
private theorem tail_exec {w : ℕ} (y : Data 155) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    {M : Matrix α β ℚ} {Cb Fg : ℕ} (hkk : y.regs kk = (MaxMinorFinder.bareissMinor M).size) (hone : y.regs one = 1)
    (htwo : y.regs two = 2)
    (hrsq : y.regs rsq = (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size)
    (hctab : y.regs ctab = Cb) (hfr : y.regs frontier = Fg) (hCbFg : Cb + (MaxMinorFinder.bareissMinor M).size ≤ Fg)
    (hcols : ∀ k' < (MaxMinorFinder.bareissMinor M).size, Cb + (MaxMinorFinder.bareissMinor M).size ≤ y.mem (Cb + k') ∧
      y.mem (Cb + k') + (MaxMinorFinder.bareissMinor M).size ≤ Fg ∧
      ∀ j < (MaxMinorFinder.bareissMinor M).size,
        RatAbove w y.mem (y.mem (y.mem (Cb + k') + j)) (adjEntry M j k') (Cb + (MaxMinorFinder.bareissMinor M).size)
          Fg)
    (hfit : Fits w (Fg + 2 + (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size)) :
    ∃ z, ExecWithin w tail y z
        (11 * ((MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size) + 9) ∧
      MatAt w z.mem Fg (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate
        (Fg + 2 + (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size) ∧
      z.regs res = Fg ∧
      z.regs frontier = Fg + 2 + (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size ∧
      (∀ a < Fg, z.mem a = y.mem a) ∧
      ∀ q : Fin 155, q ≠ res → q ≠ addr → q ≠ cell → q ≠ frontier → q ≠ ix → q ≠ ra → q ≠ cb → q ≠ tmp →
        z.regs q = y.regs q := by
  set r := (MaxMinorFinder.bareissMinor M).size with hr
  have hg₁ : Fits w (Fg + 1) := hfit.of_le (by omega)
  have hg₂ : Fits w (Fg + 2) := hfit.of_le (by omega)
  unfold tail gatherInit
  wram_exec [hfr, hkk, hone, htwo, hrsq]
  refine WP.name fun x₃ hx₃ => ?_
  have e₃ : x₃.regs ix = 0 ∧ x₃.regs kk = r ∧ x₃.regs ctab = Cb ∧ x₃.regs cell = Fg + 2 ∧ x₃.regs one = 1 ∧
      x₃.regs rsq = r * r ∧ x₃.regs res = Fg ∧ x₃.regs frontier = Fg + 2 + r * r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> subst hx₃ <;> wram_simp [hfr, hkk, hone, htwo, hrsq, hctab]
  obtain ⟨e₃ix, e₃kk, e₃c, e₃cell, e₃one, e₃rsq, e₃res, e₃fr⟩ := e₃
  have hm₃ : ∀ a < Fg, x₃.mem a = y.mem a := fun a ha => by subst hx₃; wram_simp
  have hm₃f : x₃.mem Fg = r ∧ x₃.mem (Fg + 1) = r := by
    subst hx₃; constructor <;> wram_simp [hfr, hkk, hone]
  have hr₃ : ∀ q : Fin 155, q ≠ res → q ≠ addr → q ≠ cell → q ≠ frontier → q ≠ ix → x₃.regs q = y.regs q := by
    intro q b₁ b₂ b₃ b₄ b₅; subst hx₃; wram_simp
  have hcolg : ∀ c < r, x₃.mem (Cb + c) + r ≤ Fg + 2 := fun c hc => by
    rw [hm₃ _ (by omega)]; have := (hcols c hc).2.1; omega
  have hTg : Cb + r ≤ Fg + 2 := by omega
  have hI₃ : GatherInv x₃ (Fg + 2) Cb r (x₃.regs ix) x₃ := by
    rw [e₃ix]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun e' he' => absurd he' (Nat.not_lt_zero _)⟩
  obtain ⟨y₃, hy₃, hI₃', -⟩ := ExecWithin.loop_count (index := ix) (limit := rsq) (N := r * r) (T := 9)
    (body := gatherBody) (fun e y' => GatherInv x₃ (Fg + 2) Cb r e y')
    (fun y' hy' => (hy'.1 rsq (by decide)).trans e₃rsq)
    (fun y' hy' he => gather_step x₃ e₃kk e₃c e₃cell e₃one hTg hcolg hfit y' hy' he)
    (by rw [e₃ix]; omega) hI₃
  rw [e₃ix, Nat.sub_zero] at hy₃
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨hreg₃, hmem₃, hcell₃⟩ := hI₃'
  have g₃ : ∀ q : Fin 155, q ≠ ra → q ≠ cb → q ≠ addr → q ≠ ix → q ≠ tmp → y₃.regs q = x₃.regs q :=
    fun q b₁ b₂ b₃ b₄ b₅ => hreg₃ q (by
      simp only [subRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨b₁, b₂, b₃, b₄, b₅⟩)
  have hrs : r * r = (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size := rfl
  refine ⟨by omega, ?_, by rw [g₃ res (by decide) (by decide) (by decide) (by decide) (by decide), e₃res],
    by rw [g₃ frontier (by decide) (by decide) (by decide) (by decide) (by decide), e₃fr],
    fun a ha => by rw [hmem₃ a (by omega), hm₃ a ha],
    fun q b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ => by rw [g₃ q b₆ b₇ b₂ b₅ b₈, hr₃ q b₁ b₂ b₃ b₄ b₅]⟩
  refine ⟨by omega, by rw [hmem₃ _ (by omega), hm₃f.1], by rw [hmem₃ _ (by omega), hm₃f.2], fun i j => ?_⟩
  have hi : (i : ℕ) < r := i.isLt
  have hj : (j : ℕ) < r := j.isLt
  have hij : (i : ℕ) * r + j < r * r := idx_lt hi hj
  have hdiv : ((i : ℕ) * r + j) / r = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : ((i : ℕ) * r + j) % r = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hc := hcell₃ _ hij
  rw [hdiv, hmod] at hc
  obtain ⟨c₁, c₂, c₃⟩ := hcols j hj
  have hCj : x₃.mem (Cb + j) = y.mem (Cb + j) := hm₃ _ (by omega)
  rw [hCj, hm₃ _ (by omega)] at hc
  change RatAt w y₃.mem (y₃.mem (Fg + 2 + (i * r + j))) _ _
  rw [hc, ← adjEntry_eq M i j]
  exact ((c₃ i hi).2.2.2.mono_mem fun a ha => by rw [hmem₃ a (by omega), hm₃ a ha]).mono (by omega)

/-! ### The program -/

set_option maxHeartbeats 1000000 in
/-- **The adjugate of the Bareiss minor on the word RAM** (CV3). For `w ≥ 2`, a matrix `M : Matrix α β ℚ` at `pm`
(`FMatAt`) with entries of height at most `2 ^ b`, the final state `bareissState M` of the Bareiss finder at `pst`
(`BareissStateAt`) and `δ = MaxMinorFinder.bareiss.delta M` at `pdelta` (`RatAt`), all below the frontier `f`, the radix
in `beta` and `w / 2` in `half`, and the largest address `f + alloc m n b` fitting a word (`m = card α`, `n = card β`),
the program writes the adjugate `adj S` of the Bareiss minor `S = M[I, J]` (`MatAt`, `r × r`) at the address in `res`,
at or above `f`, within `time m n b` instructions; all new cells lie in `[f, f + alloc m n b)`. Memory below `f`, the
radix, `half`, `pm`, `pst` and `pdelta` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 155) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    {M : Matrix α β ℚ} {b f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hM : FMatAt w x.mem (x.regs pm) M f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs pdelta) (MaxMinorFinder.bareiss.delta M) f)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      MatAt w y.mem (y.regs res)
        (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate
        (y.regs frontier) ∧
      f ≤ y.regs res ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm ∧ y.regs pst = x.regs pst ∧ y.regs pdelta = x.regs pdelta := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ p, x.regs pdelta = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  rw [hpS] at hst ⊢
  rw [hpD] at hδ ⊢
  have hrn : (MaxMinorFinder.bareissMinor M).size ≤ FinEnum.card β := bareiss_pivotRows_length_le_card M
  obtain ⟨F₀, hF₀⟩ : ∃ F, f + 2 + (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size = F :=
    ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ C, F₀ + 11 = C := ⟨_, rfl⟩
  set r := (MaxMinorFinder.bareissMinor M).size with hr
  set Ec := colAlloc (FinEnum.card α) (FinEnum.card β) b with hEc
  have hrr : r * r ≤ FinEnum.card β * FinEnum.card β := Nat.mul_le_mul hrn hrn
  have hrE : r * Ec ≤ FinEnum.card β * Ec := Nat.mul_le_mul_right _ hrn
  have hrc : r * (colTime (FinEnum.card α) (FinEnum.card β) b + 2) ≤
      FinEnum.card β * (colTime (FinEnum.card α) (FinEnum.card β) b + 2) := Nat.mul_le_mul_right _ hrn
  unfold alloc at hfit ⊢
  unfold time
  rw [← hEc] at hfit ⊢
  have hheadfit : Cb + r ≤ f + (2 * (FinEnum.card β * FinEnum.card β) + FinEnum.card β + 15 +
      FinEnum.card β * Ec) := by omega
  have hcolfit : Cb + r + r * Ec ≤ f + (2 * (FinEnum.card β * FinEnum.card β) + FinEnum.card β + 15 +
      FinEnum.card β * Ec) := by omega
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (head_exec hw x hbeta hhalf hf hpM hpS hpD hM hst hF₀ hCb (hfit.of_le hheadfit))
    with x₂ ⟨hT₂, hZ, hO, e₂z, e₂o, e₂c, e₂f, e₂kc, e₂kk, e₂s, e₂d, e₂β, e₂h, e₂one, e₂rsq, e₂two, e₂pm, e₂ps,
      hm₂⟩
  have hδ₂ : RatAt w x₂.mem pD (MaxMinorFinder.bareiss.delta M) Cb :=
    (hδ.mono_mem fun a ha => hm₂ a ha).mono (by omega)
  -- the columns
  have hI₂ : ColInv w M x₂ Cb Ec (x₂.regs kc) x₂ := by
    rw [e₂kc]
    exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, by rw [e₂f], by rw [e₂f]; omega,
      fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, hI₂', -⟩ := ExecWithin.loop_count (index := kc) (limit := kk) (N := r)
    (T := colTime (FinEnum.card α) (FinEnum.card β) b) (body := colBody) (fun k y' => ColInv w M x₂ Cb Ec k y')
    (fun y' hy' => (hy'.1 kk (by decide) (by decide)).trans e₂kk)
    (fun y' hy' hk => col_step hw hT₂ hZ hO hδ₂ e₂kk e₂s e₂z e₂o e₂c e₂d e₂β e₂h e₂one hb (hfit.of_le hcolfit)
      y' hy' hk)
    (by rw [e₂kc]; omega) hI₂
  rw [e₂kc, Nat.sub_zero] at hy₂
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  obtain ⟨hfz₂, hmem₂, hF₂lo, hF₂hi, hcol₂⟩ := hI₂'
  obtain ⟨Fg, hFg⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hFg] at hF₂lo hF₂hi hcol₂
  have k₂ : y₂.regs kk = r ∧ y₂.regs one = 1 ∧ y₂.regs two = 2 ∧ y₂.regs rsq = r * r ∧ y₂.regs ctab = Cb ∧
      y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs pm = pM ∧ y₂.regs pst = pS ∧ y₂.regs pdelta = pD := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hfz₂ _ (by decide) (by decide)]
    · exact e₂kk
    · exact e₂one
    · exact e₂two
    · exact e₂rsq
    · exact e₂c
    · exact e₂β
    · exact e₂h
    · exact e₂pm
    · exact e₂ps
    · exact e₂d
  obtain ⟨k₂k, k₂o, k₂t, k₂r, k₂c, k₂β, k₂h, k₂m, k₂p, k₂d⟩ := k₂
  have htailfit : Fg + 2 + r * r ≤ f + (2 * (FinEnum.card β * FinEnum.card β) + FinEnum.card β + 15 +
      FinEnum.card β * Ec) := by omega
  -- the gathering
  wram_call (tail_exec y₂ k₂k k₂o k₂t k₂r k₂c hFg hF₂lo hcol₂ (hfit.of_le htailfit))
    with z ⟨hmat, hzres, hzfr, hzmem, hzregs⟩
  have hmem : ∀ a < f, z.mem a = x.mem a := fun a ha => by
    rw [hzmem a (by omega), hmem₂ a (by omega), hm₂ a ha]
  have hrs : r * r = (MaxMinorFinder.bareissMinor M).size * (MaxMinorFinder.bareissMinor M).size := rfl
  refine ⟨by omega, by rw [hzres, hzfr]; exact hmat, by rw [hzres]; omega, by rw [hzfr]; omega,
    by rw [hzfr]; omega, hmem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hzregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₂β]
  · rw [hzregs half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₂h]
  · rw [hzregs pm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₂m]
  · rw [hzregs pst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₂p]
  · rw [hzregs pdelta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), k₂d]

/-- **The adjugate on renamed registers.** `AdjW.exec` for the program run on the registers chosen by an injective
`g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 155 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] {M : Matrix α β ℚ} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hM : FMatAt w x.mem (x.regs (g pm)) M f)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs (g pdelta)) (MaxMinorFinder.bareiss.delta M) f)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      MatAt w y.mem (y.regs (g res))
        (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g pst) = x.regs (g pst) ∧ y.regs (g pdelta) = x.regs (g pdelta) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hst hδ hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-! ### Closed forms -/

/-- `solveBits n b + 1 ≤ 28 (n + 1)² (b + 1)`. -/
theorem solveBits_succ_le (n b : ℕ) : solveBits n b + 1 ≤ 28 * (n + 1) ^ 2 * (b + 1) := by
  unfold solveBits
  have h := FinderW.bits_succ_le n (n + 1) b
  have h2 : (n + 1 + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
    calc (n + 1 + 1) ^ 2 ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (n + 1) ^ 2 := by ring
  have h3 : 7 * (n + 1 + 1) ^ 2 * (b + 1) ≤ 28 * (n + 1) ^ 2 * (b + 1) := by
    calc 7 * (n + 1 + 1) ^ 2 * (b + 1) ≤ 7 * (4 * (n + 1) ^ 2) * (b + 1) := by gcongr
      _ = 28 * (n + 1) ^ 2 * (b + 1) := by ring
  omega

/-- `mulBits m n b + 1 ≤ 65 (n + 1)² (b + 1)`. -/
theorem mulBits_succ_le (m n b : ℕ) : mulBits m n b + 1 ≤ 65 * (n + 1) ^ 2 * (b + 1) := by
  unfold mulBits
  have h₁ := DeltaW.makeBits_succ_le m n b
  have h₂ := solveBits_succ_le n b
  have e : 65 * (n + 1) ^ 2 * (b + 1) = 9 * (n + 1) ^ 2 * (b + 1) + 2 * (28 * (n + 1) ^ 2 * (b + 1)) := by ring
  omega

/-- `RatMul.time X X ≤ 1000 (X + 1)²`. -/
theorem ratMulTime_sq_le (X : ℕ) : RatMul.time X X ≤ 1000 * (X + 1) ^ 2 := by
  unfold RatMul.time; nlinarith

/-- `RatMul.alloc X X ≤ 25 (X + 1)²`. -/
theorem ratMulAlloc_sq_le (X : ℕ) : RatMul.alloc X X ≤ 25 * (X + 1) ^ 2 := by
  unfold RatMul.alloc; nlinarith

/-- `RatMake.time a a ≤ 1000 (a + 1)²`. -/
theorem ratMakeTime_sq_le (a : ℕ) : RatMake.time a a ≤ 1000 * (a + 1) ^ 2 := by
  unfold RatMake.time; nlinarith

/-- `RatMake.alloc a a ≤ 20 (a + 1)²`. -/
theorem ratMakeAlloc_sq_le (a : ℕ) : RatMake.alloc a a ≤ 20 * (a + 1) ^ 2 := by
  unfold RatMake.alloc; nlinarith

/-- **Closed form of one solve**: `RatSolveW.time n n b (solveBits n b) ≤ 4 · 10⁶ (n + 1)⁷ (b + 1)²`. -/
theorem ratSolveTime_le (n b : ℕ) :
    RatSolveW.time n n b (solveBits n b) ≤ 4000000 * (n + 1) ^ 7 * (b + 1) ^ 2 := by
  unfold RatSolveW.time
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 4 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK := solveBits_succ_le n b
  obtain ⟨K, hKd⟩ : ∃ K, solveBits n b = K := ⟨_, rfl⟩
  rw [hKd] at hK ⊢
  have hK2 : (K + 1) ^ 2 ≤ 784 * Y := by
    rw [← hY]
    calc (K + 1) ^ 2 ≤ (28 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 784 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hKY : K ≤ 28 * Y := by
    have h28 : 28 * (n + 1) ^ 2 * (b + 1) ≤ 28 * Y := by
      rw [← hY]
      calc 28 * (n + 1) ^ 2 * (b + 1) ≤ 28 * ((n + 1) ^ 2 * (b + 1) * ((n + 1) ^ 2 * (b + 1))) := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
        _ = 28 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
    omega
  have hnY : n + 1 ≤ Y := by
    rw [← hY]
    calc n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ (n + 1) ^ 4 * (b + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  -- the augmented table and clearing the denominators
  have hA : AugmentW.time n n ≤ 45 * ((n + 1) * Y) := by
    unfold AugmentW.time
    have : 1 ≤ (n + 1) * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hC : ClearDenomsW.time n (n + 1) b ≤ 6696 * Y := by
    have h := FinderW.clearTime_le n (n + 1) b
    have e : 6696 * Y = 837 * (n + 1) * (2 * (n + 1)) ^ 3 * (b + 1) ^ 2 := by rw [← hY]; ring
    rw [e]
    calc _ ≤ 837 * (n + 1) * (n + 1 + 1) ^ 3 * (b + 1) ^ 2 := h
      _ ≤ 837 * (n + 1) * (2 * (n + 1)) ^ 3 * (b + 1) ^ 2 := by gcongr; omega
  -- the elimination
  have hE : BareissElimColsW.time n (n + 1) n K ≤ 549100 * ((n + 1) ^ 3 * Y) := by
    unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
    have h₁ : 700 * (K + 1) ^ 2 + 22 ≤ 548822 * Y := by omega
    have h₂ : n * (n + 1) * (700 * (K + 1) ^ 2 + 22) ≤ (n + 1) * (n + 1) * (548822 * Y) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) h₁
    obtain ⟨Z, hZ⟩ : ∃ Z, (n + 1) * (n + 1) * Y = Z := ⟨_, rfl⟩
    have hZ1 : n + 1 ≤ Z := by rw [← hZ]; nlinarith
    have h₃ : n * (n + 1) * (700 * (K + 1) ^ 2 + 22) + 50 * n + 100 ≤ 549000 * Z := by
      have e : (n + 1) * (n + 1) * (548822 * Y) = 548822 * Z := by rw [← hZ]; ring
      omega
    have h₄ : n * (n * (n + 1) * (700 * (K + 1) ^ 2 + 22) + 50 * n + 100 + 10) ≤ (n + 1) * (549000 * Z + 10) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e : (n + 1) ^ 3 * Y = (n + 1) * Z := by rw [← hZ]; ring
    rw [e]
    have h₅ : n + 1 ≤ (n + 1) * Z := Nat.le_mul_of_pos_right _ (by omega)
    have e₂ : (n + 1) * (549000 * Z + 10) = 549000 * ((n + 1) * Z) + 10 * (n + 1) := by ring
    omega
  -- the consistency test and the solution
  have hT : RatSolveTail.time n n K ≤ 3136400 * ((n + 1) * Y) := by
    unfold RatSolveTail.time RatSolveTail.colTime RatSolveTail.pivotTime
    have h₁ := ratMakeTime_sq_le (2 * K)
    have h₂ : (2 * K + 1) ^ 2 ≤ 4 * (K + 1) ^ 2 := by nlinarith
    have h₃ : RatMake.time (2 * K) (2 * K) + 7 * K + 42 ≤ 3136300 * Y := by omega
    have h₄ : 7 * n + (RatMake.time (2 * K) (2 * K) + 7 * K + 42) + 10 + 2 ≤ 3136319 * Y := by omega
    have h₅ : n * (7 * n + (RatMake.time (2 * K) (2 * K) + 7 * K + 42) + 10 + 2) ≤ n * (3136319 * Y) :=
      Nat.mul_le_mul_left _ h₄
    have e : n * (3136319 * Y) + 3136319 * Y = 3136319 * ((n + 1) * Y) := by ring
    have h₆ : Y ≤ (n + 1) * Y := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hYs : (n + 1) * Y ≤ (n + 1) ^ 3 * Y := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have hYs' : 1 ≤ (n + 1) * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hYk : Y ≤ (n + 1) * Y := Nat.le_mul_of_pos_left _ (by omega)
  have e : 4000000 * (n + 1) ^ 7 * (b + 1) ^ 2 = 4000000 * ((n + 1) ^ 3 * Y) := by rw [← hY]; ring
  rw [e]
  omega

/-- **Closed form of the cells of one solve**: `RatSolveW.alloc n n b (solveBits n b) ≤ 90000 (n + 1)⁷ (b + 1)²`. -/
theorem ratSolveAlloc_le (n b : ℕ) :
    RatSolveW.alloc n n b (solveBits n b) ≤ 90000 * (n + 1) ^ 7 * (b + 1) ^ 2 := by
  unfold RatSolveW.alloc
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 4 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK := solveBits_succ_le n b
  obtain ⟨K, hKd⟩ : ∃ K, solveBits n b = K := ⟨_, rfl⟩
  rw [hKd] at hK ⊢
  have hK2 : (K + 1) ^ 2 ≤ 784 * Y := by
    rw [← hY]
    calc (K + 1) ^ 2 ≤ (28 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 784 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hKY : K ≤ 28 * Y := by
    have h28 : 28 * (n + 1) ^ 2 * (b + 1) ≤ 28 * Y := by
      rw [← hY]
      calc 28 * (n + 1) ^ 2 * (b + 1) ≤ 28 * ((n + 1) ^ 2 * (b + 1) * ((n + 1) ^ 2 * (b + 1))) := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
        _ = 28 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
    omega
  have hA : AugmentW.alloc n n ≤ 3 * ((n + 1) * Y) := by
    unfold AugmentW.alloc
    have : (n + 1) * (n + 1) ≤ (n + 1) * Y := by
      have : n + 1 ≤ Y := by
        rw [← hY]
        calc n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
          _ ≤ (n + 1) ^ 4 * (b + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      exact Nat.mul_le_mul_left _ this
    nlinarith
  have hC : ClearDenomsW.alloc n (n + 1) b ≤ 304 * Y := by
    have h := FinderW.clearAlloc_le n (n + 1) b
    have e : 304 * Y = 38 * (n + 1) * (2 * (n + 1)) ^ 3 * (b + 1) ^ 2 := by rw [← hY]; ring
    rw [e]
    calc _ ≤ 38 * (n + 1) * (n + 1 + 1) ^ 3 * (b + 1) ^ 2 := h
      _ ≤ 38 * (n + 1) * (2 * (n + 1)) ^ 3 * (b + 1) ^ 2 := by gcongr; omega
  have hE : BareissElimColsW.alloc n (n + 1) n K ≤ 19624 * ((n + 1) ^ 3 * Y) := by
    unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
    have h₁ : 25 * (K + 1) ^ 2 + 1 ≤ 19601 * Y := by omega
    have h₂ : n * (n + 1) * (25 * (K + 1) ^ 2 + 1) ≤ (n + 1) * (n + 1) * (19601 * Y) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) h₁
    obtain ⟨Z, hZ⟩ : ∃ Z, (n + 1) * (n + 1) * Y = Z := ⟨_, rfl⟩
    have hZ1 : n + 1 ≤ Z := by rw [← hZ]; nlinarith
    have h₃ : n * (n + 1) * (25 * (K + 1) ^ 2 + 1) + 3 * n + 10 ≤ 19614 * Z := by
      have e : (n + 1) * (n + 1) * (19601 * Y) = 19601 * Z := by rw [← hZ]; ring
      omega
    have h₄ : n * (n * (n + 1) * (25 * (K + 1) ^ 2 + 1) + 3 * n + 10) ≤ (n + 1) * (19614 * Z) :=
      Nat.mul_le_mul (by omega) h₃
    have e : (n + 1) ^ 3 * Y = (n + 1) * Z := by rw [← hZ]; ring
    rw [e]
    have h₅ : n + 1 ≤ (n + 1) * Z := Nat.le_mul_of_pos_right _ (by omega)
    have e₂ : (n + 1) * (19614 * Z) = 19614 * ((n + 1) * Z) := by ring
    omega
  have hT : RatSolveTail.alloc n K ≤ 62760 * ((n + 1) * Y) := by
    unfold RatSolveTail.alloc RatSolveTail.colAlloc
    have h₁ := ratMakeAlloc_sq_le (2 * K)
    have h₂ : (2 * K + 1) ^ 2 ≤ 4 * (K + 1) ^ 2 := by nlinarith
    have h₃ : K + 2 + RatMake.alloc (2 * K) (2 * K) ≤ 62750 * Y := by omega
    have h₄ : n * (K + 2 + RatMake.alloc (2 * K) (2 * K)) ≤ n * (62750 * Y) := Nat.mul_le_mul_left _ h₃
    have e : n * (62750 * Y) + 62750 * Y = 62750 * ((n + 1) * Y) := by ring
    have h₆ : Y ≤ (n + 1) * Y := Nat.le_mul_of_pos_left _ (by omega)
    have h₇ : n + 1 ≤ (n + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hYs : (n + 1) * Y ≤ (n + 1) ^ 3 * Y := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have hYk : Y ≤ (n + 1) * Y := Nat.le_mul_of_pos_left _ (by omega)
  have e : 90000 * (n + 1) ^ 7 * (b + 1) ^ 2 = 90000 * ((n + 1) ^ 3 * Y) := by rw [← hY]; ring
  rw [e]
  omega

/-- **Closed form of one column**: `AdjW.colTime m n b ≤ 9 · 10⁶ (n + 1)⁷ (b + 1)²`. -/
theorem colTime_le (m n b : ℕ) : colTime m n b ≤ 9000000 * (n + 1) ^ 7 * (b + 1) ^ 2 := by
  unfold colTime
  have h₁ := ratSolveTime_le n b
  have hX := mulBits_succ_le m n b
  have h₂ := ratMulTime_sq_le (mulBits m n b)
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 4 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hX2 : (mulBits m n b + 1) ^ 2 ≤ 4225 * Y := by
    rw [← hY]
    calc (mulBits m n b + 1) ^ 2 ≤ (65 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hX 2
      _ = 4225 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have h₃ : RatMul.time (mulBits m n b) (mulBits m n b) + 15 ≤ 4225015 * Y := by omega
  have h₄ : n * (RatMul.time (mulBits m n b) (mulBits m n b) + 15) ≤ (n + 1) * (4225015 * Y) :=
    Nat.mul_le_mul (by omega) h₃
  have hYs : (n + 1) * Y ≤ (n + 1) ^ 3 * Y := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have hY7 : 4000000 * (n + 1) ^ 7 * (b + 1) ^ 2 = 4000000 * ((n + 1) ^ 3 * Y) := by rw [← hY]; ring
  have hY9 : 9000000 * (n + 1) ^ 7 * (b + 1) ^ 2 = 9000000 * ((n + 1) ^ 3 * Y) := by rw [← hY]; ring
  have hnY : n + 1 ≤ (n + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e : (n + 1) * (4225015 * Y) = 4225015 * ((n + 1) * Y) := by ring
  rw [hY7] at h₁
  rw [hY9]
  omega

/-- **Closed form of `time`.** `AdjW.time m n b ≤ 10⁷ (n + 1)⁸ (b + 1)²`. -/
theorem time_le (m n b : ℕ) : time m n b ≤ 10000000 * (n + 1) ^ 8 * (b + 1) ^ 2 := by
  unfold time
  have h₁ := colTime_le m n b
  obtain ⟨Z, hZ⟩ : ∃ Z, (n + 1) ^ 7 * (b + 1) ^ 2 = Z := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : 9000000 * (n + 1) ^ 7 * (b + 1) ^ 2 = 9000000 * Z := by rw [← hZ]; ring
  rw [e₁] at h₁
  have h₂ : n * (colTime m n b + 2) ≤ (n + 1) * (9000002 * Z) := Nat.mul_le_mul (by omega) (by omega)
  have hnn : n * n ≤ (n + 1) * Z := by
    rw [← hZ]
    calc n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (n + 1) * ((n + 1) ^ 7 * (b + 1) ^ 2) := by
          refine Nat.mul_le_mul_left _ ?_
          calc n + 1 ≤ (n + 1) ^ 7 := Nat.le_self_pow (by norm_num) _
            _ ≤ (n + 1) ^ 7 * (b + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hnZ : 1 ≤ (n + 1) * Z := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₂ : 10000000 * (n + 1) ^ 8 * (b + 1) ^ 2 = 10000000 * ((n + 1) * Z) := by rw [← hZ]; ring
  have e₃ : (n + 1) * (9000002 * Z) = 9000002 * ((n + 1) * Z) := by ring
  rw [e₂]
  omega

/-- **Closed form of `alloc`.** `AdjW.alloc m n b ≤ 210000 (n + 1)⁸ (b + 1)²`. -/
theorem alloc_le (m n b : ℕ) : alloc m n b ≤ 210000 * (n + 1) ^ 8 * (b + 1) ^ 2 := by
  unfold alloc colAlloc
  have h₁ := ratSolveAlloc_le n b
  have hX := mulBits_succ_le m n b
  have h₂ := ratMulAlloc_sq_le (mulBits m n b)
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 4 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hX2 : (mulBits m n b + 1) ^ 2 ≤ 4225 * Y := by
    rw [← hY]
    calc (mulBits m n b + 1) ^ 2 ≤ (65 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hX 2
      _ = 4225 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨Z, hZ⟩ : ∃ Z, (n + 1) ^ 3 * Y = Z := ⟨_, rfl⟩
  have hYZ : (n + 1) * Y ≤ Z := by rw [← hZ]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : 90000 * (n + 1) ^ 7 * (b + 1) ^ 2 = 90000 * Z := by rw [← hZ, ← hY]; ring
  rw [e₁] at h₁
  have h₃ : n * RatMul.alloc (mulBits m n b) (mulBits m n b) ≤ (n + 1) * (105625 * Y) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e₂ : (n + 1) * (105625 * Y) = 105625 * ((n + 1) * Y) := by ring
  have hnZ : n + 1 ≤ Z := by
    have : n + 1 ≤ (n + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hcol : RatSolveW.alloc n n b (solveBits n b) + n * RatMul.alloc (mulBits m n b) (mulBits m n b) + 2 * n + 1 ≤
      195630 * Z := by omega
  have h₄ : n * (RatSolveW.alloc n n b (solveBits n b) + n * RatMul.alloc (mulBits m n b) (mulBits m n b) +
      2 * n + 1) ≤ (n + 1) * (195630 * Z) := Nat.mul_le_mul (by omega) hcol
  have hnn : n * n ≤ (n + 1) * Z := Nat.mul_le_mul (by omega) (by omega)
  have hnZ' : 1 ≤ (n + 1) * Z := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hZn : Z ≤ (n + 1) * Z := Nat.le_mul_of_pos_left _ (by omega)
  have e₃ : 210000 * (n + 1) ^ 8 * (b + 1) ^ 2 = 210000 * ((n + 1) * Z) := by rw [← hZ, ← hY]; ring
  have e₄ : (n + 1) * (195630 * Z) = 195630 * ((n + 1) * Z) := by ring
  rw [e₃]
  omega

end AdjW

end ShortestVectorLIP.WordRAM.IqsW
