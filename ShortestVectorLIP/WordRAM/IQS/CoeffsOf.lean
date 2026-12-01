import ShortestVectorLIP.WordRAM.IQS.ReduceCoeffs
import ShortestVectorLIP.WordRAM.IQS.BlowupCoeff
import ShortestVectorLIP.WordRAM.IQS.FormsFInc

/-!
# [IQS18] on the word RAM, XVI: the coefficients of the increment

Step 2 of a round of the main loop ([IQS18] proof of Thm. 1.5, `ShrunkSubspace/IQS/MainLoop.lean`): the coefficients
`roundCoeffs MaxMinorFinder.bareiss B d r A''` of the increment `A''` of the rank increment in `ℬ^{d(r+1)}`. By
`roundCoeffs_apply` (`FormsFInc.lean`) they are one preimage `pre (blowupCoeffMatrix B D) u`, `D = d (r + 1)`, of the
vector `u` of the reindexed increment, read in the order of `blowupFlatIdx`. It proves no numbered lemma of the paper.

* `PreSpec` (**new contract**, `192` registers): the preimage `MaxMinorFinder.bareiss.pre M u` of a vector `u` under a
  matrix `M` over enumerated types (`FMatAt`, `FVecAt`), for entries of `M` of height at most `2 ^ b` and entries of `u`
  of at most `K` bits. It is the composition of `FinderW`, `DeltaW`, `AdjW` and `PreW`
  (`WordRAM/IQS/{FinderW,DeltaW,AdjW,PreW}.lean`; `A0DataW` would also compute the kernel list, which is not needed).
* `MatVecW` (`16` registers): the pointer cells of a matrix copied behind a length cell, a vector (no number is copied);
  for the increment it is the vector `u = incVec A''` (`fvecAt_incVec`: the reindexing `(ℬ^{d})^{r+1} ≅ ℬ^{d(r+1)}`
  does not move any entry of the row-major flattening).
* `CoeffsOfW` (`256` registers): `CoeffMatW` (`blowupCoeffMatrix B D`), `MatVecW`, `PreSpec` and `PtrFamW` on the
  pointer cells of the preimage (`blowupFlatIdx` is the order of `FinEnum` on `Fin p × Fin D × Fin D`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open SelMatW (famAlloc famTime famAlloc_mono famTime_mono)

/-! ### The contract of the preimage -/

/-- `Pre` input: the matrix `M` (`FMatAt`). -/
abbrev prPm : Fin 192 := 176
/-- `Pre` input: the vector `u` (`FVecAt`). -/
abbrev prPu : Fin 192 := 177
/-- `Pre`: the radix. -/
abbrev prBeta : Fin 192 := 178
/-- `Pre`: `w / 2`. -/
abbrev prHalf : Fin 192 := 179
/-- `Pre`: the frontier. -/
abbrev prFrontier : Fin 192 := 180
/-- `Pre` output: the preimage `MaxMinorFinder.bareiss.pre M u` (`FVecAt`). -/
abbrev prRes : Fin 192 := 181

/-- **The contract of the preimage through the Bareiss minor** (`MaxMinorFinder.bareiss.pre M u = δ⁻¹ M♯ u`) on the
word RAM: a program of `192` registers that writes `pre M u` (`FVecAt`) within `time m n b K` instructions (also the cell
bound), `m = card α`, `n = card β`, for entries of `M` of height at most `2 ^ b` and entries of `u` of at most `K` bits.
An implementation runs `FinderW`, `DeltaW`, `AdjW` and `PreW`; the sizes of `δ` and of the adjugate of the Bareiss
minor follow from `b` (`ratBits_bareiss_delta_le`, `AdjW.ratBits_adjugate_bareissMinor_le`, as in `A0DataW`). -/
structure PreSpec where
  /-- The program. -/
  program : Code .standard 192
  /-- The instruction bound, in `m, n, b, K`. -/
  time : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {m n b K m' n' b' K' : ℕ}, m ≤ m' → n ≤ n' → b ≤ b' → K ≤ K' → time m n b K ≤ time m' n' b' K'
  /-- The constant of the closed form. -/
  C : ℕ
  /-- The exponent of `m`. -/
  eM : ℕ
  /-- The exponent of `n`. -/
  eN : ℕ
  /-- The exponent of `b`. -/
  eB : ℕ
  /-- The exponent of `K`. -/
  eK : ℕ
  /-- The closed form. -/
  time_le : ∀ m n b K : ℕ, time m n b K ≤ C * (m + 1) ^ eM * (n + 1) ^ eN * (b + 1) ^ eB * (K + 1) ^ eK
  /-- The contract. -/
  exec : ∀ {w : ℕ} (_ : 2 ≤ w) (x : Data 192) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    [DecidableEq α] [DecidableEq β] {M : Matrix α β ℚ} {u : α → ℚ} {b K F PM PU : ℕ},
    x.regs prBeta = radix w → x.regs prHalf = w / 2 → x.regs prFrontier = F →
    x.regs prPm = PM → x.regs prPu = PU →
    FMatAt w x.mem PM M F → FVecAt w x.mem PU u F → (∀ i j, RatHeightLE b (M i j)) →
    (∀ i, ratBits (u i) ≤ K) →
    Fits w (F + time (FinEnum.card α) (FinEnum.card β) b K) →
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b K) ∧
      FVecAt w y.mem (y.regs prRes) (MaxMinorFinder.bareiss.pre M u) (y.regs prFrontier) ∧
      F ≤ y.regs prFrontier ∧ y.regs prFrontier ≤ F + time (FinEnum.card α) (FinEnum.card β) b K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs prBeta = radix w ∧ y.regs prHalf = w / 2 ∧
      y.regs prPm = PM ∧ y.regs prPu = PU

/-- `PreSpec.exec` on renamed registers. -/
theorem PreSpec.exec_rename (S : PreSpec) {r w : ℕ} (g : Fin 192 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]
    {M : Matrix α β ℚ} {u : α → ℚ} {b K F PM PU : ℕ}
    (hbeta : x.regs (g prBeta) = radix w) (hhalf : x.regs (g prHalf) = w / 2) (hf : x.regs (g prFrontier) = F)
    (hpm : x.regs (g prPm) = PM) (hpu : x.regs (g prPu) = PU)
    (hM : FMatAt w x.mem PM M F) (hu : FVecAt w x.mem PU u F) (hb : ∀ i j, RatHeightLE b (M i j))
    (hub : ∀ i, ratBits (u i) ≤ K) (hfit : Fits w (F + S.time (FinEnum.card α) (FinEnum.card β) b K)) :
    ∃ y, ExecWithin w (S.program.rename g) x y (S.time (FinEnum.card α) (FinEnum.card β) b K) ∧
      FVecAt w y.mem (y.regs (g prRes)) (MaxMinorFinder.bareiss.pre M u) (y.regs (g prFrontier)) ∧
      F ≤ y.regs (g prFrontier) ∧ y.regs (g prFrontier) ≤ F + S.time (FinEnum.card α) (FinEnum.card β) b K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g prBeta) = radix w ∧ y.regs (g prHalf) = w / 2 ∧
      y.regs (g prPm) = PM ∧ y.regs (g prPu) = PU ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (S.exec hw (x.comap g) hbeta hhalf hf hpm hpu hM hu hb hub hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-! ### The vector of a matrix -/

namespace MatVecW

/-- Input: the matrix `A` (preserved). -/
abbrev mPa : Fin 16 := 0
/-- Input: the base `F` of the vector (preserved). -/
abbrev mF : Fin 16 := 1
/-- Input: the number `L` of entries (preserved). -/
abbrev mL : Fin 16 := 2
/-- Constant one. -/
abbrev mOne : Fin 16 := 3
/-- The counter. -/
abbrev mI : Fin 16 := 4
/-- The source address. -/
abbrev mS : Fin 16 := 5
/-- The target address. -/
abbrev mT : Fin 16 := 6
/-- The pointer. -/
abbrev mW : Fin 16 := 7

/-- One entry: the pointer cell `A + 2 + e` into the cell `F + 1 + e`. -/
def body : Code .standard 16 := ram[ mW ← *mS; *mT ← mW; mS ← mS + mOne; mT ← mT + mOne; mI ← mI + mOne ]

/-- **The vector of a matrix**: the length `L` at `F` and the pointer cells `A + 2, …, A + 1 + L` behind it. -/
def program : Code .standard 16 := ram[
  mOne ← #1; *mF ← mL; mS ← #2; mS ← mPa + mS; mT ← mF + mOne; mI ← #0;
  while mI < mL do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (L : ℕ) : ℕ := 7 * L + 8

/-- `time` is monotone. -/
theorem time_mono {L L' : ℕ} (h : L ≤ L') : time L ≤ time L' := by unfold time; omega

/-- The invariant after `i` entries, from the data `x₀` at the start of the loop. -/
def P (x₀ : Data 16) (PA F L i : ℕ) (y : Data 16) : Prop :=
  y.regs mL = L ∧ y.regs mOne = 1 ∧ y.regs mS = PA + 2 + i ∧ y.regs mT = F + 1 + i ∧
    (∀ e < i, y.mem (F + 1 + e) = x₀.mem (PA + 2 + e)) ∧ ∀ c, ¬(F + 1 ≤ c ∧ c < F + 1 + i) → y.mem c = x₀.mem c

/-- **One entry.** -/
theorem body_exec {w : ℕ} (x₀ : Data 16) {PA F L : ℕ} (hPA : PA + 2 + L ≤ F) (hfit : Fits w (F + 1 + L))
    (y : Data 16) (hy : P x₀ PA F L (y.regs mI) y) (hlt : y.regs mI < L) :
    ∃ z, ExecWithin w body y z 5 ∧ P x₀ PA F L (y.regs mI + 1) z ∧ z.regs mI = y.regs mI + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs mI = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hL, hO, hS, hT, hcells, hrest⟩ := hy
  have hsrc : y.mem (PA + 2 + i) = x₀.mem (PA + 2 + i) := hrest _ (by omega)
  have hf₁ : Fits w (PA + 2 + i + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F + 1 + i + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (i + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hL, hO, hS, hT, hi, hsrc]
  refine ⟨⟨by wram_simp [hL], by wram_simp [hO], by wram_simp; omega, by wram_simp; omega, fun e he => ?_,
    fun c hc => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he with he' | rfl
    · have n : F + 1 + e ≠ F + 1 + i := by omega
      wram_simp
      exact hcells e he'
    · wram_simp
  · have n : c ≠ F + 1 + i := by omega
    wram_simp
    exact hrest c (by omega)

/-- **The vector of a matrix.** For the pointer cells `A + 2, …, A + 1 + L` below `F`, the program writes `L` into the
cell `F` and copies the cells into `F + 1, …, F + L`, within `time L` instructions; memory below `F` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {PA F L : ℕ} (hpa : x.regs mPa = PA) (hf : x.regs mF = F)
    (hl : x.regs mL = L) (hPA : PA + 2 + L ≤ F) (hfit : Fits w (F + 1 + L)) :
    ∃ y, ExecWithin w program x y (time L) ∧ y.mem F = L ∧ (∀ e < L, y.mem (F + 1 + e) = x.mem (PA + 2 + e)) ∧
      ∀ c < F, y.mem c = x.mem c := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfF : Fits w (F + 1) := hfit.of_le (by omega)
  have hfP : Fits w (PA + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpa, hf, hl]
  refine WP.name fun x₀ hx₀ => ?_
  have x₀F : x₀.mem F = L := by subst hx₀; wram_simp [hf, hl]
  have x₀m : ∀ c < F, x₀.mem c = x.mem c := fun c hc => by
    have n : c ≠ F := by omega
    subst hx₀; wram_simp [hf]
  have x₀I : x₀.regs mI = 0 := by subst hx₀; wram_simp
  have hP₀ : P x₀ PA F L 0 x₀ := by
    refine ⟨by subst hx₀; wram_simp [hl], by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpa],
      by subst hx₀; wram_simp [hf], fun e he => absurd he (by omega), fun c _ => rfl⟩
  have hP₀' : P x₀ PA F L (x₀.regs mI) x₀ := by rw [x₀I]; exact hP₀
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := mI) (limit := mL) (N := L) (T := 5) (body := body)
    (P x₀ PA F L) (fun y hy => hy.1) (fun y hy hlt => body_exec x₀ hPA hfit y hy hlt) (by rw [x₀I]; omega) hP₀'
  rw [x₀I, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨-, -, -, -, hcells, hrest⟩ := hPy
  refine ⟨by unfold time; omega, by rw [hrest F (by omega), x₀F], fun e he => by rw [hcells e he, x₀m _ (by omega)],
    fun c hc => by rw [hrest c (by omega), x₀m c hc]⟩

/-- `MatVecW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {PA F L : ℕ}
    (hpa : x.regs (g mPa) = PA) (hf : x.regs (g mF) = F) (hl : x.regs (g mL) = L) (hPA : PA + 2 + L ≤ F)
    (hfit : Fits w (F + 1 + L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L) ∧ y.mem F = L ∧
      (∀ e < L, y.mem (F + 1 + e) = x.mem (PA + 2 + e)) ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃⟩, hframe⟩ := ExecWithin.rename_post hg (exec hw (x.comap g) hpa hf hl hPA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, hframe⟩

end MatVecW

/-! ### The vector of the increment -/

/-- **The right-hand side of `coeffsOf` in `roundCoeffs`**: the vector of the reindexed increment. -/
def incVec {n d r : ℕ} (A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ) :
    (Fin n × Fin (d * (r + 1))) × (Fin n × Fin (d * (r + 1))) → ℚ :=
  fun ab => Matrix.reindex (blowupAssoc (Fin n) d (r + 1)) (blowupAssoc (Fin n) d (r + 1)) A'' ab.1 ab.2

/-- The size of the flattened increment: `card ((Fin n × Fin d) × Fin (r + 1)) = n (d (r + 1))`. -/
theorem card_inc (n d r : ℕ) : FinEnum.card ((Fin n × Fin d) × Fin (r + 1)) = n * (d * (r + 1)) := by
  rw [finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin]
  ring

/-- **The vector of the increment is a copy of the pointer cells of the stored increment**: if the cells
`F + 1, …, F + L` (`L = (n D)²`, `D = d (r + 1)`) are those of `FMatAt A''` behind the length cell `L`, they store
`incVec A''` (`FVecAt`). -/
theorem fvecAt_incVec {w : ℕ} {mem : ℕ → ℕ} {n d r PA F f f' : ℕ}
    {A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ}
    (hA : FMatAt w mem PA A'' f) (hF : mem F = n * (d * (r + 1)) * (n * (d * (r + 1))))
    (hcells : ∀ e < n * (d * (r + 1)) * (n * (d * (r + 1))), mem (F + 1 + e) = mem (PA + 2 + e))
    (hFf : F + n * (d * (r + 1)) * (n * (d * (r + 1))) < f') (hf : f ≤ f') :
    FVecAt w mem F (incVec A'') f' := by
  have hc := card_inc n d r
  have hc' : FinEnum.card (Fin n × Fin (d * (r + 1))) = n * (d * (r + 1)) := finEnum_card_fin_prod n _
  have hcard : FinEnum.card ((Fin n × Fin (d * (r + 1))) × (Fin n × Fin (d * (r + 1)))) =
      n * (d * (r + 1)) * (n * (d * (r + 1))) := by rw [finEnum_card_prod, hc']
  obtain ⟨-, -, -, hent⟩ := hA
  refine ⟨by rw [hcard]; exact hFf, by rw [hF, hcard], fun t => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, n * (d * (r + 1)) = L := ⟨_, rfl⟩
  rw [hL] at hc hc' hcard hcells
  have ht : (t : ℕ) < L * L := hcard ▸ t.isLt
  have hL0 : 0 < L := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ht; omega
  have hi : (t : ℕ) / L < FinEnum.card ((Fin n × Fin d) × Fin (r + 1)) := by
    rw [hc]; exact Nat.div_lt_of_lt_mul ht
  have hj : (t : ℕ) % L < FinEnum.card ((Fin n × Fin d) × Fin (r + 1)) := by rw [hc]; exact Nat.mod_lt _ hL0
  have e1 := hent ⟨(t : ℕ) / L, hi⟩ ⟨(t : ℕ) % L, hj⟩
  have e2 : (t : ℕ) / L * FinEnum.card ((Fin n × Fin d) × Fin (r + 1)) + (t : ℕ) % L = t := by
    rw [hc]; exact Nat.div_add_mod' _ _
  simp only at e1
  rw [e2] at e1
  have e3 : incVec A'' (FinEnum.equiv.symm t) = flatEntry A'' ((t : ℕ) / L) ((t : ℕ) % L) := by
    have h1 := vec_equiv_symm (Matrix.reindex (blowupAssoc (Fin n) d (r + 1)) (blowupAssoc (Fin n) d (r + 1)) A'') t
    rw [flatEntry_reindex_blowupAssoc, hc'] at h1
    exact h1
  have e4 : flatEntry A'' ((t : ℕ) / L) ((t : ℕ) % L) =
      A''.submatrix FinEnum.equiv.symm FinEnum.equiv.symm ⟨(t : ℕ) / L, hi⟩ ⟨(t : ℕ) % L, hj⟩ := by
    rw [flatEntry, dite_eq_left ⟨hi, hj⟩]
    rfl
  show RatAt w mem (mem (F + 1 + t)) (incVec A'' (FinEnum.equiv.symm t)) f'
  rw [hcells t ht, e3, e4]
  exact e1.mono hf

/-- **The coefficients of the increment as the family of the preimage**: entry `(i, j, k)` of `roundCoeffs` is entry
`blowupFlatIdx (i, j, k)` of `pre (blowupCoeffMatrix B D) (incVec A'')` in the order of `FinEnum`. -/
theorem roundCoeffs_eq_unflat {p n d r : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ)
    (A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ)
    (h : p * (d * (r + 1) * (d * (r + 1))) = FinEnum.card (Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1)))) :
    roundCoeffs MaxMinorFinder.bareiss B d r A'' = unflatCoeffs fun t =>
      MaxMinorFinder.bareiss.pre (blowupCoeffMatrix B (d * (r + 1))) (incVec A'')
        (FinEnum.equiv.symm (Fin.cast h t)) := by
  funext i
  ext j k
  rw [roundCoeffs_apply]
  simp only [unflatCoeffs, Matrix.of_apply]
  have e : Fin.cast h (blowupFlatIdx p (d * (r + 1)) (i, j, k)) = FinEnum.equiv (i, j, k) :=
    Fin.ext (by rw [← blowupFlatIdx_val_eq_finEnum]; rfl)
  rw [e, Equiv.symm_apply_apply]
  rfl

/-! ### The coefficients of the increment -/

/-- **The size hypothesis of the coefficients of the increment** (the hypotheses of `PreSpec` for
`M = blowupCoeffMatrix B D`, `D = d (r + 1)`, and `u = incVec A''`): the entries of `blowupCoeffMatrix B D` (entries of
`B` or `0`) have height at most `2 ^ b`, and those of the increment at most `K` bits. -/
def CoeffsOfHyp {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (d r : ℕ)
    (A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ) (b K : ℕ) : Prop :=
  (∀ i j, RatHeightLE b (blowupCoeffMatrix B (d * (r + 1)) i j)) ∧ ∀ ab, ratBits (incVec A'' ab) ≤ K

namespace CoeffsOfW

/-- Role: the family `B` (`RatFamAt`). -/
abbrev coPb : Fin 256 := 240
/-- Role: the blow-up size `d`. -/
abbrev coD : Fin 256 := 241
/-- Role: `r` (the increment lies in `ℬ^{d(r+1)}`). -/
abbrev coR : Fin 256 := 242
/-- Role: the increment `A''` (`FMatAt`). -/
abbrev coPa : Fin 256 := 243
/-- Role: the radix. -/
abbrev coBeta : Fin 256 := 244
/-- Role: `w / 2`. -/
abbrev coHalf : Fin 256 := 245
/-- Role: the frontier. -/
abbrev coFrontier : Fin 256 := 246
/-- Role (output): the coefficients `roundCoeffs MaxMinorFinder.bareiss B d r A''` (`RatFamAt`). -/
abbrev coRes : Fin 256 := 247
/-- `CoeffMatW` bank: the frontier. -/
abbrev cmFr : Fin 256 := 0
/-- `CoeffMatW` bank: the matrix. -/
abbrev cmRes : Fin 256 := 1
/-- `CoeffMatW` bank: the family. -/
abbrev cmPb : Fin 256 := 23
/-- `CoeffMatW` bank: `D`. -/
abbrev cmDd : Fin 256 := 28
/-- `MatVecW` bank: the matrix. -/
abbrev mvPa : Fin 256 := 0
/-- `MatVecW` bank: the base of the vector. -/
abbrev mvF : Fin 256 := 1
/-- `MatVecW` bank: the length. -/
abbrev mvL : Fin 256 := 2
/-- `Pre` bank: the matrix. -/
abbrev bPm : Fin 256 := 176
/-- `Pre` bank: the vector. -/
abbrev bPu : Fin 256 := 177
/-- `Pre` bank: the radix. -/
abbrev bBeta : Fin 256 := 178
/-- `Pre` bank: `w / 2`. -/
abbrev bHalf : Fin 256 := 179
/-- `Pre` bank: the frontier. -/
abbrev bFr : Fin 256 := 180
/-- `Pre` bank: the preimage. -/
abbrev bRes : Fin 256 := 181
/-- `PtrFamW` bank: the frontier. -/
abbrev pfFr : Fin 256 := 0
/-- `PtrFamW` bank: the family. -/
abbrev pfRes : Fin 256 := 1
/-- `PtrFamW` bank: the rows. -/
abbrev pfNr : Fin 256 := 4
/-- `PtrFamW` bank: the columns. -/
abbrev pfNc : Fin 256 := 5
/-- `PtrFamW` bank: `p`. -/
abbrev pfNp : Fin 256 := 15
/-- `PtrFamW` bank: the vector of pointers. -/
abbrev pfV : Fin 256 := 23
/-- Constant one. -/
abbrev uOne : Fin 256 := 192
/-- `D = d (r + 1)`. -/
abbrev uDD : Fin 256 := 193
/-- Scratch. -/
abbrev uS : Fin 256 := 194
/-- `n`. -/
abbrev uN : Fin 256 := 195
/-- `n D`. -/
abbrev uL : Fin 256 := 196
/-- `L = n D · n D`. -/
abbrev uLL : Fin 256 := 197
/-- `p`. -/
abbrev uP : Fin 256 := 198
/-- The matrix `blowupCoeffMatrix B D`. -/
abbrev uM : Fin 256 := 199
/-- The vector `incVec A''` (after the matrix). -/
abbrev uF1 : Fin 256 := 200
/-- The frontier after the vector. -/
abbrev uF2 : Fin 256 := 201
/-- The preimage. -/
abbrev uPv : Fin 256 := 202
/-- The frontier after the preimage. -/
abbrev uF3 : Fin 256 := 203

/-- The bank of `MatVecW`. -/
theorem h16 : 16 ≤ 256 := by norm_num
/-- The bank of `CoeffMatW` and `PtrFamW`. -/
theorem h40 : 40 ≤ 256 := by norm_num
/-- The bank of `PreSpec`. -/
theorem h192 : 192 ≤ 256 := by norm_num

/-- **The coefficients of the increment on the word RAM**, for the code `S` of `PreSpec`. -/
def program (S : PreSpec) : Code .standard 256 := ram[
  uOne ← #1; uDD ← coR + uOne; uDD ← coD * uDD; uS ← coPb + uOne; uN ← *uS; uL ← uN * uDD; uLL ← uL * uL;
  uP ← *coPb;
  cmFr ← coFrontier; cmPb ← coPb; cmDd ← uDD;
  ⟪CoeffMatW.program.rename (natBank h40)⟫;
  uM ← cmRes; uF1 ← cmFr;
  mvPa ← coPa; mvF ← uF1; mvL ← uLL;
  ⟪MatVecW.program.rename (natBank h16)⟫;
  uF2 ← uF1 + uLL; uF2 ← uF2 + uOne;
  bPm ← uM; bPu ← uF1; bBeta ← coBeta; bHalf ← coHalf; bFr ← uF2;
  ⟪S.program.rename (natBank h192)⟫;
  uPv ← bRes; uF3 ← bFr;
  pfFr ← uF3; pfNp ← uP; pfNr ← uDD; pfNc ← uDD; pfV ← uPv + uOne;
  ⟪PtrFamW.program.rename (natBank h40)⟫;
  coRes ← pfRes; coFrontier ← pfFr ]

/-- The number `L = n D · n D` of entries of the increment, `D = d (r + 1)`. -/
abbrev lenInc (n d r : ℕ) : ℕ := n * (d * (r + 1)) * (n * (d * (r + 1)))

/-- **The instruction bound of `CoeffsOfW`** (also the cell bound), `D = d (r + 1)`. -/
def time (S : PreSpec) (p n d r b K : ℕ) : ℕ :=
  CoeffMatW.time p n n (d * (r + 1)) + CoeffMatW.alloc p n n (d * (r + 1)) + MatVecW.time (lenInc n d r) +
    lenInc n d r + S.time (lenInc n d r) (p * (d * (r + 1) * (d * (r + 1)))) b K + PtrFamW.time p (d * (r + 1)) +
    famAlloc p (d * (r + 1)) (d * (r + 1)) + r + d + 40

/-- `time` is monotone. -/
theorem time_mono (S : PreSpec) {p n d r b K p' n' d' r' b' K' : ℕ} (hp : p ≤ p') (hn : n ≤ n') (hd : d ≤ d')
    (hr : r ≤ r') (hb : b ≤ b') (hK : K ≤ K') : time S p n d r b K ≤ time S p' n' d' r' b' K' := by
  have hD : d * (r + 1) ≤ d' * (r' + 1) := Nat.mul_le_mul hd (by omega)
  have hL : lenInc n d r ≤ lenInc n' d' r' := Nat.mul_le_mul (Nat.mul_le_mul hn hD) (Nat.mul_le_mul hn hD)
  have hq : p * (d * (r + 1) * (d * (r + 1))) ≤ p' * (d' * (r' + 1) * (d' * (r' + 1))) :=
    Nat.mul_le_mul hp (Nat.mul_le_mul hD hD)
  unfold time
  have h1 := CoeffMatW.time_mono hp hn hn hD
  have h2 := CoeffMatW.alloc_mono hp hn hn hD
  have h3 := MatVecW.time_mono hL
  have h4 := S.time_mono hL hq hb hK
  have h5 := ReduceCoeffsW.ptrFam_time_mono hp hD
  have h6 := famAlloc_mono hp hD hD
  omega

set_option maxHeartbeats 16000000 in
/-- **The coefficients of the increment on the word RAM** (`roundCoeffs_apply`). For the family `B` of `p` rational
`n × n` matrices (`RatFamAt`) and the increment `A''` (`FMatAt`) below the frontier `F`, `d` and `r` in `coD`, `coR`, and
the size hypothesis `CoeffsOfHyp B d r A'' b K`, the program writes `roundCoeffs MaxMinorFinder.bareiss B d r A''`
(`RatFamAt`) within `time S p n d r b K` instructions and cells; memory below `F` and the input registers are
unchanged. -/
theorem exec (S : PreSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 256) {p n d r b K F PB PA : ℕ}
    {B : Fin p → Matrix (Fin n) (Fin n) ℚ}
    {A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ}
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFrontier = F)
    (hpb : x.regs coPb = PB) (hd : x.regs coD = d) (hr : x.regs coR = r) (hpa : x.regs coPa = PA)
    (hB : RatFamAt w x.mem PB B F) (hA : FMatAt w x.mem PA A'' F) (hyp : CoeffsOfHyp B d r A'' b K)
    (hfit : Fits w (F + time S p n d r b K)) :
    ∃ y, ExecWithin w (program S) x y (time S p n d r b K) ∧
      RatFamAt w y.mem (y.regs coRes) (roundCoeffs MaxMinorFinder.bareiss B d r A'') (y.regs coFrontier) ∧
      F ≤ y.regs coFrontier ∧ y.regs coFrontier ≤ F + time S p n d r b K ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs coBeta = radix w ∧ y.regs coHalf = w / 2 ∧ y.regs coPb = PB ∧ y.regs coD = d ∧ y.regs coR = r ∧
      y.regs coPa = PA := by
  obtain ⟨D, hDdef⟩ : ∃ D, d * (r + 1) = D := ⟨_, rfl⟩
  have hT : time S p n d r b K = CoeffMatW.time p n n D + CoeffMatW.alloc p n n D + MatVecW.time (n * D * (n * D)) +
      n * D * (n * D) + S.time (n * D * (n * D)) (p * (D * D)) b K + PtrFamW.time p D + famAlloc p D D + r + d + 40 := by
    rw [← hDdef]; rfl
  rw [hT] at hfit ⊢
  have hal : CoeffMatW.alloc p n n D = n * D * (n * D) * (p * (D * D)) + n * D * (n * D) + p * (D * D) + n * D +
      D * D + n * D + 8 := rfl
  have hcm : n * D * (n * D) ≤ CoeffMatW.alloc p n n D := by rw [hal]; omega
  have hcmD : D * D ≤ CoeffMatW.alloc p n n D := by rw [hal]; omega
  have hcmnD : n * D ≤ CoeffMatW.alloc p n n D := by rw [hal]; omega
  have hDD : D ≤ D * D := Nat.le_mul_self D
  have hpPB : x.mem PB = p := hB.2.1
  have hnPB : x.mem (PB + 1) = n := hB.2.2.1
  have hPBF : PB + 2 + p < F := hB.1
  have hAF : PA + 1 + FinEnum.card ((Fin n × Fin d) × Fin (r + 1)) * FinEnum.card ((Fin n × Fin d) × Fin (r + 1)) < F :=
    hA.1
  rw [card_inc, hDdef] at hAF
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (r + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (d * (r + 1)) := hfit.of_le (by rw [hDdef]; omega)
  have hf₂' : Fits w D := hfit.of_le (by omega)
  have hf₃ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (n * D) := hfit.of_le (by omega)
  have hf₅ : Fits w (n * D * (n * D)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hr, hd, hpb, hnPB, hpPB, hf, hDdef]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 256, 40 ≤ j.val → j ≠ uOne → j ≠ uDD → j ≠ uS → j ≠ uN → j ≠ uL → j ≠ uLL → j ≠ uP →
      x₁.regs j = x.regs j := fun j hj n₁ n₂ n₃ n₄ n₅ n₆ n₇ => by
    have n₈ : j ≠ cmFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ cmPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₀ : j ≠ cmDd := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have x₁One : x₁.regs uOne = 1 := by subst hx₁; wram_simp
  have x₁DD : x₁.regs uDD = D := by subst hx₁; wram_simp [hr, hd, hDdef]
  have x₁LL : x₁.regs uLL = n * D * (n * D) := by subst hx₁; wram_simp [hr, hd, hpb, hnPB, hDdef]
  have x₁P : x₁.regs uP = p := by subst hx₁; wram_simp [hpb, hpPB]
  have e₁ : x₁.regs cmFr = F := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs cmPb = PB := by subst hx₁; wram_simp [hpb]
  have e₃ : x₁.regs cmDd = D := by subst hx₁; wram_simp [hr, hd, hDdef]
  have hB₁ : RatFamAt w x₁.mem PB B F := by rw [hm₁]; exact hB
  wram_call (CoeffMatW.exec_rename (natBank h40) (natBank_injective _) hw x₁ (B := B) (D := D) (f := F)
    e₁ e₂ e₃ hB₁ (hfit.of_le (by omega))) with y₁ ⟨hM₁, hlo₁, hhi₁, hmem₁, -, -, hout₁⟩
  obtain ⟨PM, hPM⟩ : ∃ v, y₁.regs (natBank h40 SelMatW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (natBank h40 SelMatW.frontier) = v := ⟨_, rfl⟩
  have hM : FMatAt w y₁.mem PM (blowupCoeffMatrix B D) F₁ := by rw [← hPM, ← hF₁]; exact hM₁
  have hlo : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi : F₁ ≤ F + CoeffMatW.alloc p n n D := by rw [← hF₁]; exact hhi₁
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 256, 40 ≤ j.val → j ≠ uOne → j ≠ uDD → j ≠ uS → j ≠ uN → j ≠ uL → j ≠ uLL → j ≠ uP →
      y₁.regs j = x.regs j := fun j hj n₁ n₂ n₃ n₄ n₅ n₆ n₇ => by
    rw [hout₁ j fun i => natBank_ne _ hj i, k₁ j hj n₁ n₂ n₃ n₄ n₅ n₆ n₇]
  have y₁One : y₁.regs uOne = 1 := by rw [hout₁ uOne fun i => natBank_ne _ (by decide) i, x₁One]
  have y₁DD : y₁.regs uDD = D := by rw [hout₁ uDD fun i => natBank_ne _ (by decide) i, x₁DD]
  have y₁LL : y₁.regs uLL = n * D * (n * D) := by rw [hout₁ uLL fun i => natBank_ne _ (by decide) i, x₁LL]
  have y₁P : y₁.regs uP = p := by rw [hout₁ uP fun i => natBank_ne _ (by decide) i, x₁P]
  have y₁pa : y₁.regs coPa = PA := by
    rw [k₁' coPa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpa]
  have hPM' : y₁.regs cmRes = PM := hPM
  have hF₁' : y₁.regs cmFr = F₁ := hF₁
  wram_exec [hPM', hF₁', y₁pa, y₁LL]
  refine WP.name fun x₂ hx₂ => ?_
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : ∀ j : Fin 256, 16 ≤ j.val → j ≠ uM → j ≠ uF1 → x₂.regs j = y₁.regs j := fun j hj n₄ n₅ => by
    have n₁ : j ≠ mvPa := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ mvF := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ mvL := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have x₂M : x₂.regs uM = PM := by subst hx₂; wram_simp [hPM']
  have x₂F1 : x₂.regs uF1 = F₁ := by subst hx₂; wram_simp [hF₁']
  have g₁ : x₂.regs mvPa = PA := by subst hx₂; wram_simp [y₁pa]
  have g₂ : x₂.regs mvF = F₁ := by subst hx₂; wram_simp [hF₁']
  have g₃ : x₂.regs mvL = n * D * (n * D) := by subst hx₂; wram_simp [y₁LL]
  wram_call (MatVecW.exec_rename (natBank h16) (natBank_injective _) hw x₂ (PA := PA) (F := F₁)
    (L := n * D * (n * D)) g₁ g₂ g₃ (by omega) (hfit.of_le (by omega)))
    with y₂ ⟨hlen₂, hcells₂, hmem₂, hout₂⟩
  have hm₂' : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, hm₂]
  have k₂' : ∀ j : Fin 256, 16 ≤ j.val → j ≠ uM → j ≠ uF1 → y₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    rw [hout₂ j fun i => natBank_ne _ hj i, k₂ j hj n₁ n₂]
  have y₂F1 : y₂.regs uF1 = F₁ := by rw [hout₂ uF1 fun i => natBank_ne _ (by decide) i, x₂F1]
  have y₂M : y₂.regs uM = PM := by rw [hout₂ uM fun i => natBank_ne _ (by decide) i, x₂M]
  have y₂LL : y₂.regs uLL = n * D * (n * D) := by rw [k₂' uLL (by decide) (by decide) (by decide), y₁LL]
  have y₂One : y₂.regs uOne = 1 := by rw [k₂' uOne (by decide) (by decide) (by decide), y₁One]
  have y₂β : y₂.regs coBeta = radix w := by
    rw [k₂' coBeta (by decide) (by decide) (by decide),
      k₁' coBeta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have y₂h : y₂.regs coHalf = w / 2 := by
    rw [k₂' coHalf (by decide) (by decide) (by decide),
      k₁' coHalf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  have hf₆ : Fits w (F₁ + n * D * (n * D)) := hfit.of_le (by omega)
  have hf₇ : Fits w (F₁ + n * D * (n * D) + 1) := hfit.of_le (by omega)
  -- the vector and the matrix below `F₂ = F₁ + L + 1`
  have hvec : FVecAt w y₂.mem F₁ (incVec A'') (F₁ + n * D * (n * D) + 1) := by
    have hA₂ : FMatAt w y₂.mem PA A'' F := (hA.mono_mem fun a ha => by rw [hm₂' a (by omega), hm₁' a ha])
    refine fvecAt_incVec (r := r) hA₂ (by rw [hlen₂, hDdef]) (fun e he => ?_) (by rw [hDdef]; omega) (by omega)
    rw [hDdef] at he
    rw [hcells₂ e he, hm₂, hm₂' (PA + 2 + e) (by omega)]
  have hM₂ : FMatAt w y₂.mem PM (blowupCoeffMatrix B D) (F₁ + n * D * (n * D) + 1) :=
    (hM.mono_mem fun a ha => hm₂' a ha).mono (by omega)
  wram_exec [y₂F1, y₂LL, y₂One, y₂M, y₂β, y₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have k₃ : ∀ j : Fin 256, 192 ≤ j.val → j ≠ uF2 → x₃.regs j = y₂.regs j := fun j hj n₆ => by
    have n₁ : j ≠ bPm := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bPu := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₃; wram_simp
  have hcR : FinEnum.card ((Fin n × Fin D) × (Fin n × Fin D)) = n * D * (n * D) := CoeffMatW.card_rows n n D
  have hcC : FinEnum.card (Fin p × Fin D × Fin D) = p * (D * D) := CoeffMatW.card_cols p D
  have hST : S.time (FinEnum.card ((Fin n × Fin D) × (Fin n × Fin D))) (FinEnum.card (Fin p × Fin D × Fin D)) b K =
      S.time (n * D * (n * D)) (p * (D * D)) b K := by rw [hcR, hcC]
  subst hDdef
  obtain ⟨hHb, hub⟩ := hyp
  wram_call (S.exec_rename (natBank h192) (natBank_injective _) hw x₃ (M := blowupCoeffMatrix B (d * (r + 1)))
    (u := incVec A'') (b := b) (K := K) (F := F₁ + n * (d * (r + 1)) * (n * (d * (r + 1))) + 1) (PM := PM) (PU := F₁)
    (by subst hx₃; wram_simp [y₂β]) (by subst hx₃; wram_simp [y₂h]) (by subst hx₃; wram_simp [y₂F1, y₂LL, y₂One])
    (by subst hx₃; wram_simp [y₂M]) (by subst hx₃; wram_simp [y₂F1]) (by rw [hm₃]; exact hM₂)
    (by rw [hm₃]; exact hvec) hHb hub (by rw [hST]; exact hfit.of_le (by omega)))
    with y₃ ⟨hpre₃, hlo₃, hhi₃, hmem₃, -, -, -, -, hout₃⟩
  obtain ⟨Pv, hPv⟩ : ∃ v, y₃.regs (natBank h192 prRes) = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs (natBank h192 prFrontier) = v := ⟨_, rfl⟩
  have hpre : FVecAt w y₃.mem Pv (MaxMinorFinder.bareiss.pre (blowupCoeffMatrix B (d * (r + 1))) (incVec A'')) F₃ := by
    rw [← hPv, ← hF₃]; exact hpre₃
  have hlo₃' : F₁ + n * (d * (r + 1)) * (n * (d * (r + 1))) + 1 ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₁ + n * (d * (r + 1)) * (n * (d * (r + 1))) + 1 +
      S.time (n * (d * (r + 1)) * (n * (d * (r + 1)))) (p * (d * (r + 1) * (d * (r + 1)))) b K := by
    rw [← hF₃, ← hST]; exact hhi₃
  have k₃' : ∀ j : Fin 256, 192 ≤ j.val → j ≠ uF2 → y₃.regs j = y₂.regs j := fun j hj n₁ => by
    rw [hout₃ j fun i => natBank_ne _ hj i, k₃ j hj n₁]
  have y₃One : y₃.regs uOne = 1 := by rw [k₃' uOne (by decide) (by decide), y₂One]
  have y₃P : y₃.regs uP = p := by
    rw [k₃' uP (by decide) (by decide), k₂' uP (by decide) (by decide) (by decide), y₁P]
  have y₃DD : y₃.regs uDD = d * (r + 1) := by
    rw [k₃' uDD (by decide) (by decide), k₂' uDD (by decide) (by decide) (by decide), y₁DD]
  have hPv' : y₃.regs bRes = Pv := hPv
  have hF₃' : y₃.regs bFr = F₃ := hF₃
  have hpv1 : Pv + FinEnum.card (Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1))) < F₃ := hpre.1
  rw [hcC] at hpv1
  have hf₈ : Fits w (Pv + 1) := hfit.of_le (by omega)
  wram_exec [hPv', hF₃', y₃P, y₃DD, y₃One]
  refine WP.name fun x₄ hx₄ => ?_
  have hm₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have f₁ : x₄.regs pfFr = F₃ := by subst hx₄; wram_simp [hF₃']
  have f₂ : x₄.regs pfNp = p := by subst hx₄; wram_simp [y₃P]
  have f₃ : x₄.regs pfNr = d * (r + 1) := by subst hx₄; wram_simp [y₃DD]
  have f₄ : x₄.regs pfNc = d * (r + 1) := by subst hx₄; wram_simp [y₃DD]
  have f₅ : x₄.regs pfV = Pv + 1 := by subst hx₄; wram_simp [hPv', y₃One]
  have k₄ : ∀ j : Fin 256, 192 ≤ j.val → j ≠ uPv → j ≠ uF3 → x₄.regs j = y₃.regs j := fun j hj n₆ n₇ => by
    have n₁ : j ≠ pfFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ pfNp := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ pfNr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ pfNc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ pfV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₄; wram_simp
  have hc₄ : ∀ t : Fin (p * (d * (r + 1) * (d * (r + 1)))), RatAt w x₄.mem (x₄.mem (Pv + 1 + t))
      (MaxMinorFinder.bareiss.pre (blowupCoeffMatrix B (d * (r + 1))) (incVec A'')
        (FinEnum.equiv.symm (Fin.cast hcC.symm t))) F₃ := fun t => by
    rw [hm₄]
    exact hpre.2.2 (Fin.cast hcC.symm t)
  wram_call (PtrFamW.exec (x₄.comap (natBank h40)) (F := F₃) (p := p) (D := d * (r + 1)) (V := Pv + 1)
    (c := fun t => MaxMinorFinder.bareiss.pre (blowupCoeffMatrix B (d * (r + 1))) (incVec A'')
      (FinEnum.equiv.symm (Fin.cast hcC.symm t))) f₁ f₂ f₃ f₄ f₅ (by omega) hc₄ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hfam₄, hlo₄, hhi₄, hmem₄⟩, hout₄⟩
  obtain ⟨PR, hPR⟩ : ∃ v, y₄.regs pfRes = v := ⟨_, rfl⟩
  obtain ⟨Ff, hFf⟩ : ∃ v, y₄.regs pfFr = v := ⟨_, rfl⟩
  have hfam : RatFamAt w y₄.mem PR (roundCoeffs MaxMinorFinder.bareiss B d r A'') Ff := by
    rw [roundCoeffs_eq_unflat B A'' hcC.symm, ← hPR, ← hFf]; exact hfam₄
  have hlo₄' : F₃ ≤ Ff := by rw [← hFf]; exact hlo₄
  have hhi₄' : Ff ≤ F₃ + famAlloc p (d * (r + 1)) (d * (r + 1)) := by rw [← hFf]; exact hhi₄
  have k₄' : ∀ j : Fin 256, 192 ≤ j.val → j ≠ uPv → j ≠ uF3 → y₄.regs j = y₃.regs j := fun j hj n₁ n₂ => by
    rw [hout₄ j (natBank_ne _ (by omega)), k₄ j hj n₁ n₂]
  have kall : ∀ j : Fin 256, 240 ≤ j.val → y₄.regs j = x.regs j := fun j hj => by
    rw [k₄' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₃' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₂' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₁' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)) (fun e => by rw [e] at hj; exact absurd hj (by decide))]
  have hmem : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), hm₄, hmem₃ a (by omega), hm₃, hm₂' a (by omega), hm₁' a ha]
  wram_exec [hPR, hFf]
  refine ⟨by wram_simp; exact hfam, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hmem a ha,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [kall coBeta (by decide), hbeta]
  · wram_simp; rw [kall coHalf (by decide), hhalf]
  · wram_simp; rw [kall coPb (by decide), hpb]
  · wram_simp; rw [kall coD (by decide), hd]
  · wram_simp; rw [kall coR (by decide), hr]
  · wram_simp; rw [kall coPa (by decide), hpa]

/-- `CoeffsOfW.exec` on renamed registers. -/
theorem exec_rename (S : PreSpec) {r' w : ℕ} (g : Fin 256 → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {p n d r b K F PB PA : ℕ} {B : Fin p → Matrix (Fin n) (Fin n) ℚ}
    {A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ}
    (hbeta : x.regs (g coBeta) = radix w) (hhalf : x.regs (g coHalf) = w / 2) (hf : x.regs (g coFrontier) = F)
    (hpb : x.regs (g coPb) = PB) (hd : x.regs (g coD) = d) (hr : x.regs (g coR) = r) (hpa : x.regs (g coPa) = PA)
    (hB : RatFamAt w x.mem PB B F) (hA : FMatAt w x.mem PA A'' F) (hyp : CoeffsOfHyp B d r A'' b K)
    (hfit : Fits w (F + time S p n d r b K)) :
    ∃ y, ExecWithin w ((program S).rename g) x y (time S p n d r b K) ∧
      RatFamAt w y.mem (y.regs (g coRes)) (roundCoeffs MaxMinorFinder.bareiss B d r A'') (y.regs (g coFrontier)) ∧
      F ≤ y.regs (g coFrontier) ∧ y.regs (g coFrontier) ≤ F + time S p n d r b K ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs (g coBeta) = radix w ∧ y.regs (g coHalf) = w / 2 ∧ y.regs (g coPb) = PB ∧ y.regs (g coD) = d ∧
      y.regs (g coR) = r ∧ y.regs (g coPa) = PA ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec S hw (x.comap g) hbeta hhalf hf hpb hd hr hpa hB hA hyp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end CoeffsOfW

end ShortestVectorLIP.WordRAM.IqsW
