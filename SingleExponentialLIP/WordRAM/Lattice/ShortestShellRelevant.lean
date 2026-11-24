import SingleExponentialLIP.WordRAM.Lattice.ShortestShellRealize
import SingleExponentialLIP.Algorithm.ShellChainF
import SingleExponentialLIP.Cost.RelevantBounds

/-!
# The relevant vectors of a lattice on the word RAM

`RelevantW` refines `Algorithm.relevantF O G B (gramRealize (gramOf G B)).M` (Lemma 2 and the
proof of Theorem 2): for a positive definite Gram matrix `G` and a linearly independent list `B`,
it computes the Gram table of `B` (`GramTableW`), read as the matrix `gramOf G B`; the integer
realization `M` of that matrix (`GramRealizeW`); the cited [MV13] program `C.code` of a
`VoronoiCode O` on `M` (by renaming, as `CitedRunIn`); and for every returned vector `v`, in the
order of `O.run M`, the coefficients `coeffF M v` from the normal equations (`RowGramW`, `IntRowW`,
`MatVec`, `RatSolveW`) and the vector `combF B (coeffF M v)` (`LinComb`), in `RelLoopW`.

The instruction bound is the contract's bound `citedExpPolyBound C.c r (intMatSize M)` at the actual
call argument plus the explicit polynomial `RelevantW.polyTime n r N K H` in the dimension `n`, the
rank `r`, the number `N` of columns of `M`, the number `K` of relevant vectors and the height bound
`H` of the inputs (through `SingleExponentialLIP.Cost.RelevantBounds`); `RelevantW.time_le_bound`
replaces `N` and `K` by `NB r (HQ n H)` and `2 (2^r - 1)`.

Under the `CitedRun` convention the cited output may use any cell below the call's frontier, so
every array written after the call is allocated after it.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### The Gram table of the rows of an integer matrix -/

namespace RowGramW

open RatVec Algorithm

/-- The table `rowGramTable M` is well formed. -/
theorem rowGramTable_wellFormed {r N : ℕ} (M : Matrix (Fin r) (Fin N) ℤ) :
    (rowGramTable M).WellFormed := by
  refine ⟨by simp, fun row hrow => ?_⟩
  simp only [List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  simp

/-- The entries of `rowGramTable M`: the dot products of the rows, cast to `ℚ`, which are the dot
products of the rows of `M.map Int.cast`. -/
theorem rowGramTable_entry {r N : ℕ} (M : Matrix (Fin r) (Fin N) ℤ) (i j : Fin r) :
    (rowGramTable M).entry i j =
      (M.map (Int.cast : ℤ → ℚ)) i ⬝ᵥ (M.map (Int.cast : ℤ → ℚ)) j := by
  rw [← RatTable.toMatrix_apply (rowGramTable M) i j, rowGramTable_toMatrix, Matrix.map_apply,
    Matrix.mul_apply']
  simp only [dotProduct, Matrix.map_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]

/-- The bank register of `RatDot.core`: the first pointer array. -/
abbrev cPa : Fin 103 := 77
/-- The second pointer array of `RatDot.core`. -/
abbrev cPb : Fin 103 := 78
/-- The length of `RatDot.core`. -/
abbrev cLen : Fin 103 := 79
/-- The radix of `RatDot.core`. -/
abbrev cBeta : Fin 103 := 80
/-- The half width of `RatDot.core`. -/
abbrev cHalf : Fin 103 := 81
/-- The frontier of `RatDot.core`. -/
abbrev cFrontier : Fin 103 := 82
/-- The result of `RatDot.core`. -/
abbrev cRes : Fin 103 := 83
/-- The address of the rational matrix (preserved). -/
abbrev pm : Fin 103 := 90
/-- The radix (preserved). -/
abbrev beta : Fin 103 := 91
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 103 := 92
/-- The frontier. -/
abbrev frontier : Fin 103 := 93
/-- The result: the address of the table, the initial frontier. -/
abbrev res : Fin 103 := 94
/-- Constant one. -/
abbrev one : Fin 103 := 95
/-- Constant two. -/
abbrev two : Fin 103 := 96
/-- The number `r` of rows. -/
abbrev rows : Fin 103 := 97
/-- The number `N` of columns. -/
abbrev cols : Fin 103 := 98
/-- The number `r²` of entries. -/
abbrev cnt : Fin 103 := 99
/-- The index `e = i r + j` of the entry `(i, j)`. -/
abbrev idx : Fin 103 := 100
/-- Scratch. -/
abbrev t : Fin 103 := 101
/-- Scratch. -/
abbrev s : Fin 103 := 102

/-- The entry `e = i r + j`: the dot product of the rows `i = e / r` and `j = e % r`
(`RatDot.core` on the two row views), whose address goes into the cell `f + 2 + e`. -/
def body : Code .standard 103 := ram[
  t ← idx / rows; t ← t * cols; t ← t + pm; t ← t + one; cPa ← t;
  s ← idx % rows; s ← s * cols; s ← s + pm; s ← s + one; cPb ← s;
  cLen ← cols; cBeta ← beta; cHalf ← half; cFrontier ← frontier;
  ⟪RatDot.core.rename (natBank (by norm_num))⟫;
  t ← cRes; s ← res + two; s ← s + idx; *s ← t; frontier ← cFrontier; idx ← idx + one ]

/-- **The Gram table of the rows** of a rational `r × N` matrix: the header `r, r` and the `r²`
entry pointers at the frontier `f`, then `body` for `e = 0, …, r² - 1`. -/
def program : Code .standard 103 := ram[
  one ← #1; two ← #2; rows ← *pm; t ← pm + one; cols ← *t;
  res ← frontier; *res ← rows; t ← res + one; *t ← rows;
  cnt ← rows * rows; t ← res + two; frontier ← t + cnt; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound, for an `r × N` matrix with entries of at most `β` bits and `ℓ`
digits. -/
def time (r N β ℓ : ℕ) : ℕ := r * r * (RatDot.coreTime N β ℓ + 23) + 16

/-- The cells allocated at the frontier. -/
def alloc (r N β ℓ : ℕ) : ℕ := r * r + 2 + r * r * RatDot.alloc N β ℓ

/-- The invariant of the loop after `e` entries. -/
def Inv (w : ℕ) (x : Data 103) {r N : ℕ} (M : Matrix (Fin r) (Fin N) ℤ) (f A e : ℕ)
    (y : Data 103) : Prop :=
  y.regs pm = x.regs pm ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
    y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs rows = r ∧ y.regs cols = N ∧
    y.regs cnt = r * r ∧ f + 2 + r * r ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 2 + r * r + e * A ∧ y.mem f = r ∧ y.mem (f + 1) = r ∧
    (∀ e' < e, f + 2 + r * r ≤ y.mem (f + 2 + e') ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e')) ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e') + 1) ∧
      RatAt w y.mem (y.mem (f + 2 + e')) ((rowGramTable M).entry (e' / r) (e' % r))
        (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 1000000 in
/-- One round of the loop: one entry of the Gram table of the rows. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 103) {r N : ℕ} {M : Matrix (Fin r) (Fin N) ℤ}
    {f β ℓ : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hpm : MatAt w x.mem (x.regs pm) (M.map (Int.cast : ℤ → ℚ)) f)
    (hMb : ∀ i j, ratBits ((M i j : ℤ) : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w ((M i j : ℤ) : ℚ) ≤ ℓ)
    (hfit : Fits w (f + alloc r N β ℓ)) (y : Data 103)
    (hy : Inv w x M f (RatDot.alloc N β ℓ) (y.regs idx) y) (hlt : y.regs idx < r * r) :
    ∃ z, ExecWithin w body y z (RatDot.coreTime N β ℓ + 21) ∧
      Inv w x M f (RatDot.alloc N β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pm, g_beta, g_half, g_res, g_one, g_two, g_rows, g_cols, g_cnt, hF0, hF, hk0, hk1,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hpm g_pm
  have hrpos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
  obtain ⟨i, hi⟩ : ∃ i, e / r = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, e % r = j := ⟨_, rfl⟩
  have hir : i < r := hi ▸ Nat.div_lt_of_lt_mul hlt
  have hjr : j < r := hj ▸ Nat.mod_lt _ hrpos
  have hal : alloc r N β ℓ = r * r + 2 + r * r * RatDot.alloc N β ℓ := rfl
  have heA : (e + 1) * RatDot.alloc N β ℓ ≤ r * r * RatDot.alloc N β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * RatDot.alloc N β ℓ = e * RatDot.alloc N β ℓ + RatDot.alloc N β ℓ :=
    Nat.succ_mul _ _
  have hpmk : pM + 1 + r * N < f := hpm.1
  have hiN : i * N + N ≤ r * N := by
    have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hir); rwa [Nat.succ_mul] at this
  have hjN : j * N + N ≤ r * N := by
    have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hjr); rwa [Nat.succ_mul] at this
  -- the operands
  have hM' : MatAt w y.mem pM (M.map (Int.cast : ℤ → ℚ)) F := matAt_mono (hpm.mono_mem hmem)
    (by omega)
  have hRi := ptrsAt_row hM' ⟨i, hir⟩
  have hRj := ptrsAt_row hM' ⟨j, hjr⟩
  have hfits : ∀ v, v ≤ f + alloc r N β ℓ → Fits w v := fun v hv => hfit.of_le hv
  have h₁ : Fits w (e / r) := hfits _ (by have := Nat.div_le_self e r; omega)
  have h₂ : Fits w (e % r) := hfits _ (by have := Nat.mod_le e r; omega)
  have h₃ : Fits w (i * N) := hfits _ (by omega)
  have h₄ : Fits w (i * N + pM) := hfits _ (by omega)
  have h₅ : Fits w (i * N + pM + 1) := hfits _ (by omega)
  have h₆ : Fits w (j * N) := hfits _ (by omega)
  have h₇ : Fits w (j * N + pM) := hfits _ (by omega)
  have h₈ : Fits w (j * N + pM + 1) := hfits _ (by omega)
  unfold body
  wram_exec [he, g_rows, hi, hj, g_cols, g_pm, g_one, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs cPa = i * N + pM + 1 := by subst hx₁; wram_simp
  have e₂ : x₁.regs cPb = j * N + pM + 1 := by subst hx₁; wram_simp
  have e₃ : x₁.regs cLen = N := by subst hx₁; wram_simp
  have e₄ : x₁.regs cBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₅ : x₁.regs cHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₆ : x₁.regs cFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 103, 90 ≤ q.val → q ≠ t → q ≠ s → x₁.regs q = y.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ cPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cLen := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ cBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ cHalf := fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ cFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (RatDot.core_exec hw (x₁.comap (natBank (k := 90) (n := 103) (by norm_num)))
    (u := (M.map (Int.cast : ℤ → ℚ)) ⟨i, hir⟩) (v := (M.map (Int.cast : ℤ → ℚ)) ⟨j, hjr⟩)
    (f := F) (β := β) (ℓ := ℓ) e₄ e₅ e₆ e₃
    (by show PtrsAt w x₁.mem (x₁.regs cPa) _ F; rw [e₁, em₁]
        rw [show i * N + pM + 1 = pM + 1 + ↑(⟨i, hir⟩ : Fin r) * N by simp; ring]; exact hRi)
    (by show PtrsAt w x₁.mem (x₁.regs cPb) _ F; rw [e₂, em₁]
        rw [show j * N + pM + 1 = pM + 1 + ↑(⟨j, hjr⟩ : Fin r) * N by simp; ring]; exact hRj)
    (fun n => hMb _ _) (fun n => hMd _ _) (fun n => hMb _ _) (fun n => hMd _ _)
    (hfits _ (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs cFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F
      ((M.map (Int.cast : ℤ → ℚ)) ⟨i, hir⟩ ⬝ᵥ (M.map (Int.cast : ℤ → ℚ)) ⟨j, hjr⟩) F₁ :=
    hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatDot.alloc N β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ q : Fin 103, 90 ≤ q.val → q ≠ t → q ≠ s → y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁ h₂]
  have y₁res : y₁.regs res = f := by rw [k₂ res (by decide) (by decide) (by decide), g_res]
  have y₁two : y₁.regs two = 2 := by rw [k₂ two (by decide) (by decide) (by decide), g_two]
  have y₁idx : y₁.regs idx = e := by rw [k₂ idx (by decide) (by decide) (by decide), he]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff : Fits w (f + 2) := hfits _ (by omega)
  have hff' : Fits w (f + 2 + e) := hfits _ (by omega)
  have hfe : Fits w (e + 1) := hfits _ (by omega)
  wram_exec [hres₁', y₁res, y₁two, y₁idx, hF₁, y₁one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pm (by decide) (by decide) (by decide), g_pm, hpM]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; exact y₁two
  · wram_simp; rw [k₂ rows (by decide) (by decide) (by decide), g_rows]
  · wram_simp; rw [k₂ cols (by decide) (by decide) (by decide), g_cols]
  · wram_simp; rw [k₂ cnt (by decide) (by decide) (by decide), g_cnt]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · wram_simp; rw [hm₁ (f + 1) (by omega), hk1]
  · by_cases hee : e' = e
    · rw [hee, hi, hj]
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      rw [rowGramTable_entry M ⟨i, hir⟩ ⟨j, hjr⟩]
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have he'' : e' < e := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent e' he''
      have hP := h₄.1
      have r₀ : y₁.mem (f + 2 + e') = y.mem (f + 2 + e') := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 2 + e')) = y.mem (y.mem (f + 2 + e')) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 2 + e') + 1) = y.mem (y.mem (f + 2 + e') + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The Gram table of the rows.** For `w ≥ 2`, the rational matrix `M.map Int.cast` of an
integer `r × N` matrix `M` at `pm` below the frontier `f` (`MatAt`), entries of at most `β` bits
and `ℓ` digits, the radix in `beta`, the half width `w / 2` in `half`, and the largest address
`f + alloc r N β ℓ` fitting a word, the program writes the rational table `rowGramTable M`
(entries `M i ⬝ᵥ M j`) at `f` (`RatTableAt`), leaves `f` in `res` and advances the frontier past
it, at most to `f + alloc r N β ℓ`, within `time r N β ℓ` instructions. Memory below `f`, the
radix, `half` and `pm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 103) {r N : ℕ} {M : Matrix (Fin r) (Fin N) ℤ}
    {f β ℓ : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpm : MatAt w x.mem (x.regs pm) (M.map (Int.cast : ℤ → ℚ)) f)
    (hMb : ∀ i j, ratBits ((M i j : ℤ) : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w ((M i j : ℤ) : ℚ) ≤ ℓ)
    (hfit : Fits w (f + alloc r N β ℓ)) :
    ∃ y, ExecWithin w program x y (time r N β ℓ) ∧
      y.regs res = f ∧ RatTableAt w y.mem f (rowGramTable M) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc r N β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  have hpm' := hpm
  rw [hpM] at hpm'
  obtain ⟨hpn, hr, hN, -⟩ := hpm'
  have hal : alloc r N β ℓ = r * r + 2 + r * r * RatDot.alloc N β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hrr : Fits w (r * r) := hfit.of_le (by omega)
  have hf2r : Fits w (f + 2 + r * r) := hfit.of_le (by omega)
  have hpm1 : Fits w (pM + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpM, hr, hN, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x M f (RatDot.alloc N β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp [hpM], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, fun e' he' => absurd he' (Nat.not_lt_zero _),
      fun a _ => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt) (N := r * r)
    (body := body) (Inv w x M f (RatDot.alloc N β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hbeta hhalf hpm hMb hMd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pm, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hk0, hk1, hent, hmem⟩ := hPy
  have hT : r * r * (RatDot.coreTime N β ℓ + 21 + 2) = r * r * (RatDot.coreTime N β ℓ + 23) := by
    ring
  refine WP.of_execWithin hrun ⟨by unfold time; omega, g_res, ?_, by omega, hmem,
    by rw [g_beta, hbeta], by rw [g_half, hhalf], g_pm⟩
  refine ⟨rowGramTable_wellFormed M, hF0, hk0, hk1, fun i hi j hj => ?_⟩
  have hi' : i < r := hi
  have hj' : j < r := hj
  have hij : i * r + j < r * r := by
    have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hi'); rw [Nat.succ_mul] at this; omega
  obtain ⟨hd, hm⟩ := GramTableW.rowMajor_div_mod (i := i) hj'
  have h := (hent (i * r + j) hij).2.2.2
  rw [hd, hm] at h
  exact h

/-- `RowGramW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 103 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {r N : ℕ} {M : Matrix (Fin r) (Fin N) ℤ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpm : MatAt w x.mem (x.regs (g pm)) (M.map (Int.cast : ℤ → ℚ)) f)
    (hMb : ∀ i j, ratBits ((M i j : ℤ) : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w ((M i j : ℤ) : ℚ) ≤ ℓ)
    (hfit : Fits w (f + alloc r N β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r N β ℓ) ∧
      y.regs (g res) = f ∧ RatTableAt w y.mem f (rowGramTable M) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc r N β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpm hMb hMd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RowGramW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Integer rows as rational vectors -/

namespace IntRowW

/-- The address of the first pointer cell of the row (preserved). -/
abbrev pr : Fin 14 := 0
/-- The length `N` of the row (preserved). -/
abbrev len : Fin 14 := 1
/-- The address of the block of `1` (preserved). -/
abbrev pOne : Fin 14 := 2
/-- The frontier. -/
abbrev frontier : Fin 14 := 3
/-- The result: the address of the vector, the initial frontier. -/
abbrev res : Fin 14 := 4
/-- Constant one. -/
abbrev one : Fin 14 := 5
/-- The address `f + 1` of the pointer cells. -/
abbrev base : Fin 14 := 6
/-- The address `f + 1 + N` of the pairs of pointers. -/
abbrev pairs : Fin 14 := 7
/-- The index `n`. -/
abbrev idx : Fin 14 := 8
/-- Scratch. -/
abbrev t : Fin 14 := 9
/-- Scratch. -/
abbrev s : Fin 14 := 10

/-- The entry `n`: the pair at `f + 1 + N + 2 n` (pointers to the integer and to the block of
`1`) and the pointer to it in the cell `f + 1 + n`. -/
def body : Code .standard 14 := ram[
  t ← idx + idx; t ← pairs + t; s ← base + idx; *s ← t;
  s ← pr + idx; s ← *s; *t ← s; t ← t + one; *t ← pOne; idx ← idx + one ]

/-- **An integer row as a rational vector**: the length cell, the `N` pointer cells and `N` pairs
of pointers at the frontier, sharing the integers of the row and one block of `1`. -/
def program : Code .standard 14 := ram[
  one ← #1; res ← frontier; *res ← len; base ← res + one; pairs ← base + len;
  t ← len + len; frontier ← pairs + t; idx ← #0;
  while idx < len do [ ⟪body⟫ ] ]

/-- The invariant of the loop after `j` entries. -/
def Inv (f N : ℕ) (M₀ : ℕ → ℕ) (P₁ : ℕ) (x₀ : Data 14) (j : ℕ) (y : Data 14) : Prop :=
  (∀ q : Fin 14, q ≠ t → q ≠ s → q ≠ idx → y.regs q = x₀.regs q) ∧
    (∀ n < j, y.mem (f + 1 + n) = f + 1 + N + 2 * n ∧
      y.mem (f + 1 + N + 2 * n) = M₀ (x₀.regs pr + n) ∧ y.mem (f + 1 + N + 2 * n + 1) = P₁) ∧
    (∀ a, (a < f + 1 ∨ f + 1 + N + 2 * j ≤ a) → ¬(f + 1 ≤ a ∧ a < f + 1 + j) →
      y.mem a = x₀.mem a)

/-- One round of the loop: one coordinate as a rational. -/
theorem body_exec {w : ℕ} (x₀ : Data 14) {f N P₁ : ℕ} {M₀ : ℕ → ℕ}
    (hbase : x₀.regs base = f + 1) (hpairs : x₀.regs pairs = f + 1 + N)
    (hone : x₀.regs one = 1) (hP₁ : x₀.regs pOne = P₁) (hprf : x₀.regs pr + N ≤ f)
    (hM₀ : ∀ n < N, x₀.mem (x₀.regs pr + n) = M₀ (x₀.regs pr + n))
    (hfit : Fits w (f + 3 * N + 1)) (y : Data 14)
    (hy : Inv f N M₀ P₁ x₀ (y.regs idx) y) (hlt : y.regs idx < N) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv f N M₀ P₁ x₀ (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hdone, hrest⟩ := hy
  have r_base : y.regs base = f + 1 := by
    rw [hregs base (by decide) (by decide) (by decide), hbase]
  have r_pairs : y.regs pairs = f + 1 + N := by
    rw [hregs pairs (by decide) (by decide) (by decide), hpairs]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have r_P₁ : y.regs pOne = P₁ := by rw [hregs pOne (by decide) (by decide) (by decide), hP₁]
  have r_pr : y.regs pr = x₀.regs pr := hregs pr (by decide) (by decide) (by decide)
  obtain ⟨PR, hPR⟩ : ∃ p, x₀.regs pr = p := ⟨_, rfl⟩
  rw [hPR] at r_pr hprf hM₀
  have hcell : y.mem (PR + j) = M₀ (PR + j) := by
    rw [hrest _ (Or.inl (by omega)) (by omega), hM₀ j hlt]
  have h₁ : Fits w (j + j) := hfit.of_le (by omega)
  have h₂ : Fits w (f + 1 + N + (j + j)) := hfit.of_le (by omega)
  have h₃ : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have h₄ : Fits w (PR + j) := hfit.of_le (by omega)
  have h₅ : Fits w (f + 1 + N + (j + j) + 1) := hfit.of_le (by omega)
  have h₆ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hj, r_pairs, r_base, r_pr, hcell, r_one, r_P₁]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, fun n hn => ?_, fun a ha hb => ?_⟩, by wram_simp⟩
  · wram_simp; exact hregs q h₁ h₂ h₃
  · by_cases hnj : n = j
    · subst hnj
      refine ⟨?_, ?_, ?_⟩
      · wram_simp; ring
      · wram_simp; rw [hPR]
      · wram_simp
    · have := hdone n (by omega)
      refine ⟨?_, ?_, ?_⟩
      · wram_simp; exact this.1
      · wram_simp; exact this.2.1
      · wram_simp; exact this.2.2
  · wram_simp
    exact hrest a (by omega) (by omega)

/-- **An integer row as a rational vector.** For `N` integers `v n` given by the pointer cells
`pr, …, pr + N - 1` below the frontier `f` (`IntAt`) and the block of `1` at `pOne` below `f`, the
program writes the vector of the rationals `v n` at `f` (`VecAt`: the length cell, the pointer
cells, then `N` pairs of pointers, sharing the integers and the block of `1`), leaves `f` in `res`
and the frontier at `f + 3 N + 1`, within `10 N + 12` instructions. Memory below `f` and the
registers `pr`, `len`, `pOne` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 14) {N f : ℕ} {v : Fin N → ℤ}
    (hf : x.regs frontier = f) (hlen : x.regs len = N)
    (hpr : ∀ n : Fin N, IntAt w x.mem (x.mem (x.regs pr + n)) (v n) f)
    (hprf : x.regs pr + N ≤ f) (hone : NatAt w x.mem (x.regs pOne) 1 f)
    (hfit : Fits w (f + 3 * N + 1)) :
    ∃ y, ExecWithin w program x y (12 * N + 12) ∧ y.regs res = f ∧
      VecAt w y.mem f (fun n => ((v n : ℤ) : ℚ)) (y.regs frontier) ∧
      (∀ n : Fin N, f + N + 1 ≤ y.mem (f + 1 + n)) ∧
      y.regs frontier = f + 3 * N + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pr = x.regs pr ∧ y.regs len = N ∧ y.regs pOne = x.regs pOne := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf1N : Fits w (f + 1 + N) := hfit.of_le (by omega)
  have hNN : Fits w (N + N) := hfit.of_le (by omega)
  have hfe : Fits w (f + 1 + N + (N + N)) := hfit.of_le (by omega)
  obtain ⟨P₁, hP₁⟩ : ∃ p, x.regs pOne = p := ⟨_, rfl⟩
  rw [hP₁] at hone
  unfold program
  wram_exec [hf, hlen, hP₁]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀b : x₀.regs base = f + 1 := by subst hx₀; wram_simp
  have hx₀p : x₀.regs pairs = f + 1 + N := by subst hx₀; wram_simp
  have hx₀o : x₀.regs one = 1 := by subst hx₀; wram_simp
  have hx₀P₁ : x₀.regs pOne = P₁ := by subst hx₀; wram_simp [hP₁]
  have hx₀pr : x₀.regs pr = x.regs pr := by subst hx₀; wram_simp
  have hx₀len : x₀.regs len = N := by subst hx₀; wram_simp [hlen]
  have hx₀m : ∀ a, a ≠ f → x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have hx₀f : x₀.mem f = N := by subst hx₀; wram_simp
  obtain ⟨y, hrun, ⟨hregs, hdone, hrest⟩, -⟩ := ExecWithin.loop_count (index := idx) (limit := len)
    (N := N) (T := 10) (body := body) (Inv f N x.mem P₁ x₀)
    (fun y hy => by rw [hy.1 len (by decide) (by decide) (by decide), hx₀len])
    (body_exec x₀ hx₀b hx₀p hx₀o hx₀P₁ (by rw [hx₀pr]; exact hprf)
      (fun n hn => by rw [hx₀m _ (by rw [hx₀pr]; omega)]) hfit) (by omega)
    ⟨fun _ _ _ _ => rfl, fun n hn => by rw [hx₀i] at hn; omega, fun _ _ _ => rfl⟩
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have y_fr : y.regs frontier = f + 1 + N + (N + N) := by
    rw [hregs frontier (by decide) (by decide) (by decide)]; subst hx₀; wram_simp
  have hTN : N * (10 + 2) + 2 + 8 ≤ 12 * N + 12 := by omega
  refine ⟨by omega, by rw [hregs res (by decide) (by decide) (by decide)]; subst hx₀; wram_simp,
    ⟨by rw [y_fr]; omega, by rw [hrest f (Or.inl (by omega)) (by omega), hx₀f], fun n => ?_⟩,
    fun n => ?_, by rw [y_fr]; ring, fun a ha => ?_,
    by rw [hregs pr (by decide) (by decide) (by decide), hx₀pr],
    by rw [hregs len (by decide) (by decide) (by decide), hx₀len],
    by rw [hregs pOne (by decide) (by decide) (by decide), hx₀P₁, hP₁]⟩
  · obtain ⟨hc₁, hc₂, hc₃⟩ := hdone n n.2
    rw [hc₁, hx₀pr] at *
    refine ⟨by rw [y_fr]; omega, ?_, ?_⟩
    · rw [hc₂, Rat.num_intCast, hx₀pr]
      exact ((hpr n).mono_mem fun a ha => hrest a (Or.inl (by omega)) (by omega) ▸
        (hx₀m a (by omega)).symm ▸ rfl).mono (by rw [y_fr]; omega)
    · rw [show f + 1 + N + 2 * (n : ℕ) + 1 = f + 1 + N + 2 * ↑n + 1 from rfl, hc₃,
        Rat.den_intCast]
      exact (hone.mono_mem fun a ha => by
        rw [hrest a (Or.inl (by omega)) (by omega), hx₀m a (by omega)]).mono
        (by rw [y_fr]; omega)
  · rw [(hdone n n.2).1]; omega
  · rw [hrest a (Or.inl (by omega)) (by omega), hx₀m a (by omega)]

end IntRowW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

namespace RelevantW

open Algorithm

/-! ### The coefficients of the relevant vectors -/

/-- **The normal equations of a vector of the row lattice**: for linearly independent rows, the
solver returns a solution, whose entries are the recovered integer coefficients `coeffF M v`. -/
theorem ratSolve_rowGram {r N : ℕ} {M : Matrix (Fin r) (Fin N) ℤ} (hM : LinearIndependent ℤ M)
    {v : Fin N → ℤ} (hv : InRowLattice M v) :
    ∃ sol, (ratSolve ⟨rowGramTable M, rowRhs M v⟩).solution = some sol ∧
      ∀ j : Fin r, sol.getD j 0 = (coeffF M v j : ℚ) := by
  obtain ⟨c, rfl⟩ := hv
  set cq : Fin r → ℚ := fun i => (c i : ℚ)
  have hsol : (rowGramTable M).toMatrix *ᵥ cq = fun j => (rowRhs M (c ᵥ* M)).getD j.val 0 := by
    funext j
    have e1 : (M * Mᵀ) *ᵥ c = M *ᵥ (c ᵥ* M) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [rowRhs_getD, ← e1, rowGramTable_toMatrix]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, cq]
  have huniq : ∀ y : Fin r → ℚ, (rowGramTable M).toMatrix *ᵥ y = (rowGramTable M).toMatrix *ᵥ cq →
      y = cq := by
    intro y hy
    set Mq : Matrix (Fin r) (Fin N) ℚ := M.map (Int.cast : ℤ → ℚ)
    have hA : (rowGramTable M).toMatrix = Mq * Mqᵀ := by
      rw [rowGramTable_toMatrix, map_intCast_mul_transpose]
    have hz : (rowGramTable M).toMatrix *ᵥ (y - cq) = 0 := by
      rw [Matrix.mulVec_sub, hy, sub_self]
    have hdot : (y - cq) ⬝ᵥ ((rowGramTable M).toMatrix *ᵥ (y - cq)) =
        ((y - cq) ᵥ* Mq) ⬝ᵥ ((y - cq) ᵥ* Mq) := by
      rw [hA, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [hz, dotProduct_zero] at hdot
    have hinj : Function.Injective fun z : Fin r → ℚ => z ᵥ* Mq :=
      Matrix.vecMul_injective_iff.2 (linearIndependent_rat_of_int hM)
    have h0 : (y - cq) ᵥ* Mq = 0 ᵥ* Mq := by
      rw [Matrix.zero_vecMul]
      exact dotProduct_self_eq_zero.1 hdot.symm
    exact sub_eq_zero.1 (hinj h0)
  obtain ⟨hspec1, hspec2⟩ := ratSolve_spec ⟨rowGramTable M, rowRhs M (c ᵥ* M)⟩
  obtain ⟨x, hx⟩ : ∃ x, (ratSolve ⟨rowGramTable M, rowRhs M (c ᵥ* M)⟩).solution = some x := by
    rcases h : (ratSolve ⟨rowGramTable M, rowRhs M (c ᵥ* M)⟩).solution with _ | x
    · exact absurd (hspec2.1 h) (not_not.2 ⟨cq, hsol⟩)
    · exact ⟨x, rfl⟩
  obtain ⟨-, hxsol⟩ := hspec1 x hx
  have hxc : (fun j : Fin r => x.getD j.val 0) = cq := huniq _ (hxsol.trans hsol.symm)
  refine ⟨x, hx, fun j => ?_⟩
  rw [coeffF_vecMul hM]
  exact congrFun hxc j

/-- The rational right-hand side of the normal equations is the product of the rational matrix
with the rational vector. -/
theorem rowRhs_eq_mulVec {r N : ℕ} (M : Matrix (Fin r) (Fin N) ℤ) (v : Fin N → ℤ) :
    (fun i : Fin r => (rowRhs M v).getD i.val 0) =
      M.map (Int.cast : ℤ → ℚ) *ᵥ fun n => ((v n : ℤ) : ℚ) := by
  funext i
  rw [rowRhs_getD]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

/-- The combination computed by `LinComb` is `combF`. -/
theorem sum_smul_eq_combF {n : ℕ} (B : List (Vec n)) (c : Fin B.length → ℤ) :
    ∑ j, (c j : ℚ) • B.get j = combF B c := rfl

/-- **An integer matrix in a table, cell by cell.** -/
theorem intMatTableAt_cells {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {k l : ℕ}
    {M : Matrix (Fin k) (Fin l) ℤ} {f : ℕ} (h : IntMatTableAt w m p M f) :
    p + 2 + k * l ≤ f ∧ m p = k ∧ m (p + 1) = l ∧
      ∀ (i : Fin k) (j : Fin l), IntAt w m (m (p + 2 + (i * l + j))) (M i j) f := by
  obtain ⟨T, ⟨-, hsz, hr, hc, hent⟩, hk, hl, hM⟩ := h
  subst hk hl
  refine ⟨hsz, hr, hc, fun i j => ?_⟩
  rw [← hM]
  exact hent i i.2 j j.2

end RelevantW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### The relevant vectors in the lattice coordinates -/

namespace RelLoopW

open RatVec Algorithm GramRealizeW RelevantW

/-- The row of `IntRowW` (bank register `IntRowW.pr`). -/
abbrev iPr : Fin 144 := 0
/-- The length of `IntRowW`. -/
abbrev iLen : Fin 144 := 1
/-- The block of `1` of `IntRowW`. -/
abbrev iOne : Fin 144 := 2
/-- The frontier of `IntRowW`. -/
abbrev iFrontier : Fin 144 := 3
/-- The vector of `IntRowW`. -/
abbrev iRes : Fin 144 := 4
/-- The matrix of `MatVec` (bank register `MatVec.pm`). -/
abbrev mPm : Fin 144 := 90
/-- The vector of `MatVec`. -/
abbrev mPx : Fin 144 := 91
/-- The radix of `MatVec`. -/
abbrev mBeta : Fin 144 := 92
/-- The half width of `MatVec`. -/
abbrev mHalf : Fin 144 := 93
/-- The frontier of `MatVec`. -/
abbrev mFrontier : Fin 144 := 94
/-- The product of `MatVec`. -/
abbrev mRes : Fin 144 := 95
/-- The table of `RatSolveW` (bank register `RatSolveW.pa`). -/
abbrev sPa : Fin 144 := 111
/-- The right-hand side of `RatSolveW`. -/
abbrev sPb : Fin 144 := 112
/-- The radix of `RatSolveW`. -/
abbrev sBeta : Fin 144 := 113
/-- The half width of `RatSolveW`. -/
abbrev sHalf : Fin 144 := 114
/-- The frontier of `RatSolveW`. -/
abbrev sFrontier : Fin 144 := 115
/-- The solution of `RatSolveW`. -/
abbrev sRes : Fin 144 := 116
/-- The vectors of `LinComb` (bank register `LinComb.pv`). -/
abbrev lPv : Fin 144 := 90
/-- The coefficients of `LinComb`. -/
abbrev lPc : Fin 144 := 91
/-- The radix of `LinComb`. -/
abbrev lBeta : Fin 144 := 92
/-- The half width of `LinComb`. -/
abbrev lHalf : Fin 144 := 93
/-- The frontier of `LinComb`. -/
abbrev lFrontier : Fin 144 := 94
/-- The combination of `LinComb`. -/
abbrev lRes : Fin 144 := 95
/-- The address of the table of the oracle's vectors (preserved). -/
abbrev pv : Fin 144 := 124
/-- The address of the rational matrix `M` (preserved). -/
abbrev pq : Fin 144 := 125
/-- The address of the Gram table of the rows of `M` (preserved). -/
abbrev pg : Fin 144 := 126
/-- The address of the list `B` (preserved). -/
abbrev pb : Fin 144 := 127
/-- The address of the block of `1` (preserved). -/
abbrev pOne : Fin 144 := 128
/-- The radix (preserved). -/
abbrev beta : Fin 144 := 129
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 144 := 130
/-- The frontier. -/
abbrev frontier : Fin 144 := 131
/-- The result: the address of the list of vectors, the initial frontier. -/
abbrev res : Fin 144 := 132
/-- Constant one. -/
abbrev one : Fin 144 := 133
/-- Constant two. -/
abbrev two : Fin 144 := 134
/-- The number `K` of vectors. -/
abbrev kk : Fin 144 := 135
/-- The number `N` of coordinates. -/
abbrev nn : Fin 144 := 136
/-- The length `n` of the vectors of `B`. -/
abbrev dim : Fin 144 := 137
/-- The index `t`. -/
abbrev idx : Fin 144 := 138
/-- The address of the rational vector `v`. -/
abbrev pvq : Fin 144 := 139
/-- The address of the right-hand side. -/
abbrev prhs : Fin 144 := 140
/-- The address of the solution. -/
abbrev psol : Fin 144 := 141
/-- Scratch. -/
abbrev t : Fin 144 := 142
/-- Scratch. -/
abbrev s : Fin 144 := 143

/-- The vector `t` of the oracle's output `v`: `v` as a rational vector (`IntRowW`), the
right-hand side `M v` (`MatVec`), the solution of the normal equations (`RatSolveW`), the
combination `Σⱼ cⱼ B[j]` (`LinComb`), and its address into the cell `t` of the result. -/
def body : Code .standard 144 := ram[
  s ← idx * nn; s ← s + pv; s ← s + two; iPr ← s; iLen ← nn; iOne ← pOne; iFrontier ← frontier;
  ⟪IntRowW.program.rename (natBank (by norm_num))⟫;
  pvq ← iRes; frontier ← iFrontier;
  mPm ← pq; mPx ← pvq; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MatVec.program.rename (natBank (by norm_num))⟫;
  prhs ← mRes; frontier ← mFrontier;
  sPa ← pg; sPb ← prhs; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪RatSolveW.program.rename (natBank (by norm_num))⟫;
  psol ← sRes; frontier ← sFrontier;
  lPv ← pb; lPc ← psol; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  t ← lRes; frontier ← lFrontier; s ← res + two; s ← s + idx; *s ← t; idx ← idx + one ]

/-- **The relevant vectors in the lattice coordinates**: the header `K, n` and the `K` pointer
cells of the result at the frontier, then `body` for the oracle's vectors `t = 0, …, K - 1`. -/
def program : Code .standard 144 := ram[
  one ← #1; two ← #2; kk ← *pv; t ← pv + one; nn ← *t; t ← pb + one; dim ← *t;
  res ← frontier; *res ← kk; t ← res + one; *t ← dim; t ← res + two; frontier ← t + kk;
  idx ← #0;
  while idx < kk do [ ⟪body⟫ ] ]

/-- The bit-length parameter of `RatSolveW` for `r × r` systems with entries at most `2 ^ b`. -/
def solK (r b : ℕ) : ℕ := Nat.log 2 (stageEntryBound r (r + 1) (2 ^ ((r + 2) * b))) + 1

/-- The instruction bound of a vector. -/
def bodyTime (r N n β ℓ b β' ℓ' : ℕ) : ℕ :=
  (12 * N + 12) + MatVec.time r N β ℓ + RatSolveW.time r r b (solK r b) +
    LinComb.time n r β' ℓ' + 40

/-- The cells allocated by a vector. -/
def bodyAlloc (r N n β ℓ b β' ℓ' : ℕ) : ℕ :=
  (3 * N + 1) + MatVec.alloc r N β ℓ + RatSolveW.alloc r r b (solK r b) +
    LinComb.alloc n r β' ℓ'

/-- The instruction bound, for `K` vectors. -/
def time (K r N n β ℓ b β' ℓ' : ℕ) : ℕ := K * (bodyTime r N n β ℓ b β' ℓ' + 2) + 20

/-- The cells allocated at the frontier. -/
def alloc (K r N n β ℓ b β' ℓ' : ℕ) : ℕ := K + 2 + K * bodyAlloc r N n β ℓ b β' ℓ'

/-- The vectors of the result: the combinations of `B` with the recovered coefficients. -/
def relVec {n N : ℕ} (B : List (Vec n)) (M : Matrix (Fin B.length) (Fin N) ℤ)
    (V : List (Fin N → ℤ)) (t : Fin V.length) : Vec n :=
  combF B (coeffF M V[t])

/-- The invariant of the loop after `t` vectors. -/
def Inv (w : ℕ) (x : Data 144) {n N : ℕ} (B : List (Vec n)) (M : Matrix (Fin B.length) (Fin N) ℤ)
    (V : List (Fin N → ℤ)) (f A j : ℕ) (y : Data 144) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs pq = x.regs pq ∧ y.regs pg = x.regs pg ∧
    y.regs pb = x.regs pb ∧ y.regs pOne = x.regs pOne ∧ y.regs beta = x.regs beta ∧
    y.regs half = x.regs half ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs kk = V.length ∧ y.regs nn = N ∧ y.regs dim = n ∧
    f + 2 + V.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + V.length + j * A ∧
    y.mem f = V.length ∧ y.mem (f + 1) = n ∧
    (∀ t' (_ht : t' < j) (hK : t' < V.length), GramRealizeW.VecAbove w y.mem (y.mem (f + 2 + t'))
      (relVec B M V ⟨t', hK⟩) (f + 2 + V.length) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

set_option maxHeartbeats 4000000 in
/-- One round of the loop: the vector `combF B (coeffF M V[t])` for the next index `t`. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 144) {n N : ℕ} {B : List (Vec n)}
    {M : Matrix (Fin B.length) (Fin N) ℤ} {V : List (Fin N → ℤ)} {f β ℓ b β' ℓ' : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hpv : IntVecListAt w x.mem (x.regs pv) V f)
    (hpq : MatAt w x.mem (x.regs pq) (M.map (Int.cast : ℤ → ℚ)) f)
    (hpg : RatTableAt w x.mem (x.regs pg) (rowGramTable M) f)
    (hpb : VecListAt w x.mem (x.regs pb) B.get f) (hone : NatAt w x.mem (x.regs pOne) 1 f)
    (hMli : LinearIndependent ℤ M) (hV : ∀ v ∈ V, InRowLattice M v)
    (hMb : ∀ i j, ratBits ((M i j : ℤ) : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w ((M i j : ℤ) : ℚ) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ j, ratBits ((v j : ℤ) : ℚ) ≤ β)
    (hVd : ∀ v ∈ V, ∀ j, ratDigits w ((v j : ℤ) : ℚ) ≤ ℓ)
    (hGb : ∀ i j, ((rowGramTable M).toMatrix i j).num.natAbs ≤ 2 ^ b ∧
      ((rowGramTable M).toMatrix i j).den ≤ 2 ^ b)
    (hRb : ∀ v ∈ V, ∀ i : Fin B.length, ((rowRhs M v).getD i 0).num.natAbs ≤ 2 ^ b ∧
      ((rowRhs M v).getD i 0).den ≤ 2 ^ b)
    (hBb : ∀ j i, ratBits (B.get j i) ≤ β') (hBd : ∀ j i, ratDigits w (B.get j i) ≤ ℓ')
    (hCb : ∀ v ∈ V, ∀ j, ratBits ((coeffF M v j : ℤ) : ℚ) ≤ β')
    (hCd : ∀ v ∈ V, ∀ j, ratDigits w ((coeffF M v j : ℤ) : ℚ) ≤ ℓ')
    (hfit : Fits w (f + alloc V.length B.length N n β ℓ b β' ℓ')) (y : Data 144)
    (hy : Inv w x B M V f (bodyAlloc B.length N n β ℓ b β' ℓ') (y.regs idx) y)
    (hlt : y.regs idx < V.length) :
    ∃ z, ExecWithin w body y z (bodyTime B.length N n β ℓ b β' ℓ') ∧
      Inv w x B M V f (bodyAlloc B.length N n β ℓ b β' ℓ') (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pv, g_pq, g_pg, g_pb, g_one₁, g_beta, g_half, g_res, g_one, g_two, g_kk, g_nn, g_dim,
    hF0, hF, hm0, hm1, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ p, x.regs pOne = p := ⟨_, rfl⟩
  rw [hPV] at hpv g_pv
  rw [hPQ] at hpq g_pq
  rw [hPG] at hpg g_pg
  rw [hPB] at hpb g_pb
  rw [hP₁] at hone g_one₁
  obtain ⟨hpvsz, -, -, hcells⟩ := intMatTableAt_cells hpv
  set K := V.length with hK
  set A := bodyAlloc B.length N n β ℓ b β' ℓ' with hA
  have hal : alloc K B.length N n β ℓ b β' ℓ' = K + 2 + K * A := rfl
  have hjA : (j + 1) * A ≤ K * A := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have hfits : ∀ v, v ≤ f + alloc K B.length N n β ℓ b β' ℓ' → Fits w v :=
    fun v hv => hfit.of_le hv
  have hjN : j * N + N ≤ K * N := by
    have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hlt); rwa [Nat.succ_mul] at this
  have hvt : V[j] ∈ V := List.getElem_mem hlt
  -- 1. `v = V[j]` as a rational vector at `F`
  have hrow : ∀ m : Fin N, IntAt w y.mem (y.mem (j * N + PV + 2 + m)) (V[j] m) F := by
    intro m
    have h := hcells ⟨j, hlt⟩ m
    rw [show PV + 2 + (↑(⟨j, hlt⟩ : Fin V.length) * N + ↑m) = j * N + PV + 2 + m by simp; ring,
      Matrix.of_apply] at h
    rw [hmem _ (by omega)]
    exact (h.mono_mem hmem).mono (by omega)
  have hoy : NatAt w y.mem P₁ 1 F := (hone.mono_mem hmem).mono (by omega)
  have h₁ : Fits w (j * N) := hfits _ (by omega)
  have h₂ : Fits w (j * N + PV) := hfits _ (by omega)
  have h₃ : Fits w (j * N + PV + 2) := hfits _ (by omega)
  unfold body
  wram_exec [hj, g_nn, g_pv, g_two, g_one₁, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank (k := 14) (n := 144) (by norm_num) IntRowW.pr) = j * N + PV + 2 := by
    subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank (k := 14) (n := 144) (by norm_num) IntRowW.len) = N := by
    subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank (k := 14) (n := 144) (by norm_num) IntRowW.pOne) = P₁ := by
    subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank (k := 14) (n := 144) (by norm_num) IntRowW.frontier) = F := by
    subst hx₁; wram_simp
  wram_call (IntRowW.exec hw (x₁.comap (natBank (k := 14) (n := 144) (by norm_num)))
    (N := N) (f := F) (v := V[j]) e₄ e₂
    (fun m => by
      show IntAt w x₁.mem (x₁.mem (x₁.regs (natBank _ IntRowW.pr) + m)) _ F
      rw [e₁, em₁]; exact hrow m)
    (by show x₁.regs (natBank _ IntRowW.pr) + N ≤ F; rw [e₁]; omega)
    (by show NatAt w x₁.mem (x₁.regs (natBank _ IntRowW.pOne)) 1 F; rw [e₃, em₁]; exact hoy)
    (hfits _ (by unfold bodyAlloc at hA; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hvq₁, -, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs iRes = F := hres₁
  have hF₁' : y₁.regs iFrontier = F + 3 * N + 1 := hF₁
  rw [hF₁] at hvq₁
  have k₁ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ s → y₁.regs q = y.regs q := by
    intro q hq h₁
    rw [hout₁ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ iPr := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ iLen := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ iOne := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ iFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have y₁pq : y₁.regs pq = PQ := by rw [k₁ pq (by decide) (by decide), g_pq]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), g_beta, hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide) (by decide), g_half, hhalf]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hres₁', hF₁', y₁pq, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the right-hand side `M v` at `F + 3 N + 1`
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs (natBank (k := 103) (n := 144) (by norm_num) MatVec.pm) = PQ := by
    subst hx₂; wram_simp
  have f₂ : x₂.regs (natBank (k := 103) (n := 144) (by norm_num) MatVec.px) = F := by
    subst hx₂; wram_simp
  have f₃ : x₂.regs (natBank (k := 103) (n := 144) (by norm_num) MatVec.beta) = radix w := by
    subst hx₂; wram_simp
  have f₄ : x₂.regs (natBank (k := 103) (n := 144) (by norm_num) MatVec.half) = w / 2 := by
    subst hx₂; wram_simp
  have f₅ : x₂.regs (natBank (k := 103) (n := 144) (by norm_num) MatVec.frontier) =
      F + 3 * N + 1 := by subst hx₂; wram_simp
  have hMQ₂ : MatAt w x₂.mem PQ (M.map (Int.cast : ℤ → ℚ)) (F + 3 * N + 1) := by
    rw [em₂]
    exact RatVec.matAt_mono ((hpq.mono_mem hmem).mono_mem fun a ha => hm₁ a (by omega))
      (by omega)
  wram_call (MatVec.exec hw (x₂.comap (natBank (k := 103) (n := 144) (by norm_num)))
    (M := M.map (Int.cast : ℤ → ℚ)) (v := fun m => ((V[j] m : ℤ) : ℚ)) (f := F + 3 * N + 1)
    (β := β) (ℓ := ℓ) f₃ f₄ f₅
    (by show MatAt w x₂.mem (x₂.regs (natBank _ MatVec.pm)) _ _; rw [f₁]; exact hMQ₂)
    (by show VecAt w x₂.mem (x₂.regs (natBank _ MatVec.px)) _ _; rw [f₂, em₂]; exact hvq₁)
    (fun i m => by rw [Matrix.map_apply]; exact hMb i m)
    (fun i m => by rw [Matrix.map_apply]; exact hMd i m)
    (fun m => hVb _ hvt m) (fun m => hVd _ hvt m)
    (hfits _ (by unfold bodyAlloc at hA; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hrhs₂, -, hF₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = F + 3 * N + 1 := hres₂
  obtain ⟨F₂, hF₂r⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have hF₂r' : y₂.regs (natBank (k := 103) (n := 144) (by norm_num) MatVec.frontier) = F₂ := hF₂r
  rw [hF₂r'] at hrhs₂ hF₂
  have hF₁F₂ : F + 3 * N + 1 + B.length < F₂ := hrhs₂.1
  have k₂ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ s → q ≠ pvq → q ≠ frontier →
      y₂.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    rw [hout₂ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ mPm := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [show x₂.regs q = y₁.regs q by subst hx₂; wram_simp]
    exact k₁ q hq h₁
  have y₂pg : y₂.regs pg = PG := by
    rw [k₂ pg (by decide) (by decide) (by decide) (by decide), g_pg]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide) (by decide) (by decide) (by decide), g_beta, hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide) (by decide) (by decide) (by decide), g_half, hhalf]
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  wram_exec [hres₂', hF₂r, y₂pg, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  -- 3. the normal equations
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₁ : x₃.regs (natBank (k := 124) (n := 144) (by norm_num) RatSolveW.pa) = PG := by
    subst hx₃; wram_simp
  have g₂ : x₃.regs (natBank (k := 124) (n := 144) (by norm_num) RatSolveW.pb) =
      F + 3 * N + 1 := by subst hx₃; wram_simp
  have g₃ : x₃.regs (natBank (k := 124) (n := 144) (by norm_num) RatSolveW.beta) = radix w := by
    subst hx₃; wram_simp
  have g₄ : x₃.regs (natBank (k := 124) (n := 144) (by norm_num) RatSolveW.half) = w / 2 := by
    subst hx₃; wram_simp
  have g₅ : x₃.regs (natBank (k := 124) (n := 144) (by norm_num) RatSolveW.frontier) = F₂ := by
    subst hx₃; wram_simp
  have hG₃ : RatTableAt w x₃.mem PG (rowGramTable M) F₂ := by
    rw [em₃]
    exact ((hpg.mono_mem hmem).mono_mem fun a ha => hm₂ a (by omega)).mono (by omega)
  have hb₃ : VecAt w x₃.mem (F + 3 * N + 1)
      (fun i : Fin (rowGramTable M).numRows => (rowRhs M V[j]).getD i.val 0) F₂ := by
    rw [em₃]
    have e := rowRhs_eq_mulVec M V[j]
    exact e ▸ hrhs₂
  obtain ⟨sol, hsol, hsolv⟩ := ratSolve_rowGram hMli (hV _ hvt)
  wram_call (RatSolveW.exec hw (x₃.comap (natBank (k := 124) (n := 144) (by norm_num)))
    (sys := ⟨rowGramTable M, rowRhs M V[j]⟩) (b := b) (f := F₂) g₃ g₄ g₅
    (by show RatTableAt w x₃.mem (x₃.regs (natBank _ RatSolveW.pa)) _ F₂; rw [g₁]; exact hG₃)
    (by show VecAt w x₃.mem (x₃.regs (natBank _ RatSolveW.pb)) _ F₂; rw [g₂]; exact hb₃)
    hGb (fun i => hRb _ hvt i) (hfits _ (by
      show F₂ + RatSolveW.alloc B.length B.length b (solK B.length b) ≤ _
      unfold bodyAlloc at hA; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨-, hsol₃, hF0₃, hF₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨-, hS₃, hvec₃⟩ := hsol₃ sol hsol
  obtain ⟨S, hSr⟩ : ∃ p, y₃.regs sRes = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃r⟩ : ∃ F', y₃.regs sFrontier = F' := ⟨_, rfl⟩
  have hSr' : y₃.regs (natBank (k := 124) (n := 144) (by norm_num) RatSolveW.res) = S := hSr
  have hF₃r' : y₃.regs (natBank (k := 124) (n := 144) (by norm_num) RatSolveW.frontier) = F₃ :=
    hF₃r
  rw [hSr', hF₃r'] at hvec₃
  rw [hSr'] at hS₃
  rw [hF₃r'] at hF0₃ hF₃
  have hF₃a : F₃ ≤ F₂ + RatSolveW.alloc B.length B.length b (solK B.length b) := hF₃
  have hcoef : (fun i : Fin (rowGramTable M).numCols => sol.getD i.val 0) =
      fun i : Fin B.length => ((coeffF M V[j] i : ℤ) : ℚ) := funext hsolv
  rw [hcoef] at hvec₃
  have k₃ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ s → q ≠ pvq → q ≠ prhs → q ≠ frontier →
      y₃.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    rw [hout₃ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ sPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ sPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ sBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ sHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ sFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [show x₃.regs q = y₂.regs q by subst hx₃; wram_simp]
    exact k₂ q hq h₁ h₂ h₄
  have y₃pb : y₃.regs pb = PB := by
    rw [k₃ pb (by decide) (by decide) (by decide) (by decide) (by decide), g_pb]
  have y₃beta : y₃.regs beta = radix w := by
    rw [k₃ beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta, hbeta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [k₃ half (by decide) (by decide) (by decide) (by decide) (by decide), g_half, hhalf]
  have hm₃ : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hmem₃ a (by omega), em₃, hm₂ a ha]
  wram_exec [hSr, hF₃r, y₃pb, y₃beta, y₃half]
  refine WP.name fun x₄ hx₄ => ?_
  -- 4. the combination `Σⱼ cⱼ B[j]` at `F₃`
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have l₁ : x₄.regs (natBank (k := 106) (n := 144) (by norm_num) LinComb.pv) = PB := by
    subst hx₄; wram_simp
  have l₂ : x₄.regs (natBank (k := 106) (n := 144) (by norm_num) LinComb.pc) = S := by
    subst hx₄; wram_simp
  have l₃ : x₄.regs (natBank (k := 106) (n := 144) (by norm_num) LinComb.beta) = radix w := by
    subst hx₄; wram_simp
  have l₄ : x₄.regs (natBank (k := 106) (n := 144) (by norm_num) LinComb.half) = w / 2 := by
    subst hx₄; wram_simp
  have l₅ : x₄.regs (natBank (k := 106) (n := 144) (by norm_num) LinComb.frontier) = F₃ := by
    subst hx₄; wram_simp
  have hB₄ : VecListAt w x₄.mem PB B.get F₃ := by
    rw [em₄]
    have h := (hpb.mono_mem hmem).mono_mem fun a ha => hm₃ a (by omega)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    exact ⟨by omega, h₂, h₃, fun i => RatVec.vecAt_mono (h₄ i) (by omega)⟩
  wram_call (LinComb.exec hw (x₄.comap (natBank (k := 106) (n := 144) (by norm_num)))
    (V := B.get) (c := fun i : Fin B.length => ((coeffF M V[j] i : ℤ) : ℚ)) (f := F₃)
    (β := β') (ℓ := ℓ') l₃ l₄ l₅
    (by show VecListAt w x₄.mem (x₄.regs (natBank _ LinComb.pv)) _ F₃; rw [l₁]; exact hB₄)
    (by show VecAt w x₄.mem (x₄.regs (natBank _ LinComb.pc)) _ F₃; rw [l₂, em₄]; exact hvec₃)
    hBb hBd (fun i => hCb _ hvt i) (fun i => hCd _ hvt i)
    (hfits _ (by unfold bodyAlloc at hA; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hR₄, habove₄, hF₄, hmem₄, -, -, -, -⟩, hout₄⟩
  have hres₄' : y₄.regs lRes = F₃ := hres₄
  obtain ⟨F₄, hF₄r⟩ : ∃ F', y₄.regs lFrontier = F' := ⟨_, rfl⟩
  have hF₄r' : y₄.regs (natBank (k := 106) (n := 144) (by norm_num) LinComb.frontier) = F₄ :=
    hF₄r
  rw [hF₄r'] at hR₄ hF₄
  rw [sum_smul_eq_combF] at hR₄
  have hF₃F₄ : F₃ + n < F₄ := hR₄.1
  have k₄ : ∀ q : Fin 144, 124 ≤ q.val → q ≠ s → q ≠ pvq → q ≠ prhs → q ≠ psol →
      q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅
    rw [hout₄ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ lPv := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ lPc := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ lBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ lHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ lFrontier := RatVec.fin_ne_of_lt hq (by decide)
    rw [show x₄.regs q = y₃.regs q by subst hx₄; wram_simp]
    exact k₃ q hq h₁ h₂ h₃ h₅
  have y₄res : y₄.regs res = f := by
    rw [k₄ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  have y₄two : y₄.regs two = 2 := by
    rw [k₄ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  have y₄idx : y₄.regs idx = j := by
    rw [k₄ idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hj]
  have y₄one : y₄.regs one = 1 := by
    rw [k₄ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have hm₄ : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by
    rw [hmem₄ a (by omega), em₄, hm₃ a ha]
  have hVA : GramRealizeW.VecAbove w y₄.mem F₃ (relVec B M V ⟨j, hlt⟩) (f + 2 + K) F₄ := by
    refine ⟨by omega, hR₄, fun i => ?_⟩
    obtain ⟨a₁, a₂, a₃⟩ := habove₄ i
    exact ⟨by omega, by omega, by omega, hR₄.2.2 i⟩
  have hf2 : Fits w (f + 2) := hfits _ (by omega)
  have hf2j : Fits w (f + 2 + j) := hfits _ (by omega)
  have hfj : Fits w (j + 1) := hfits _ (by omega)
  wram_exec [hres₄', hF₄r, y₄res, y₄two, y₄idx, y₄one]
  have hTr : RatSolveW.time B.length B.length b
      (Nat.log 2 (stageEntryBound B.length (B.length + 1) (2 ^ ((B.length + 2) * b))) + 1) =
      RatSolveW.time B.length B.length b (solK B.length b) := rfl
  refine ⟨by unfold bodyTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, fun t' ht' hK' => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₄ pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_pv, hPV]
  · wram_simp; rw [k₄ pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_pq, hPQ]
  · wram_simp; rw [k₄ pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_pg, hPG]
  · wram_simp; rw [k₄ pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_pb, hPB]
  · wram_simp; rw [k₄ pOne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_one₁, hP₁]
  · wram_simp; rw [k₄ beta (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_beta]
  · wram_simp; rw [k₄ half (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_half]
  · wram_simp; exact y₄res
  · wram_simp; exact y₄one
  · wram_simp; exact y₄two
  · wram_simp; rw [k₄ kk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_kk]
  · wram_simp; rw [k₄ nn (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_nn]
  · wram_simp; rw [k₄ dim (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_dim]
  · wram_simp; omega
  · wram_simp; unfold bodyAlloc at hA; omega
  · wram_simp; rw [hm₄ f (by omega), hm0]
  · wram_simp; rw [hm₄ (f + 1) (by omega), hm1]
  · by_cases htj : t' = j
    · subst htj
      wram_simp
      exact hVA.update_of_lt (by omega)
    · wram_simp
      rw [hm₄ _ (by omega)]
      exact (((hent t' (by omega) hK').mono_mem hm₄).mono (by omega)).update_of_lt (by omega)
  · wram_simp
    rw [hm₄ a (by omega), hmem a ha]

/-- **The relevant vectors in the lattice coordinates.** For `w ≥ 2`, the list `V` of the oracle's
vectors at `pv` (`IntVecListAt`, `N` coordinates), the rational matrix of `M` at `pq` (`MatAt`), the
Gram table of its rows at `pg` (`RatTableAt`), the list `B` at `pb` (`VecListAt`) and the block of
`1` at `pOne`, all below the frontier `f`, with `M` of independent rows and every vector of `V` in
its row lattice, the size bounds of the four routines, the radix in `beta`, the half width `w / 2`
in `half`, and the largest address `f + alloc …` fitting a word, the program writes at `f` the list
of the vectors `combF B (coeffF M V[t])` (`VecListAt`), within `time …` instructions. Memory below
`f`, the radix, `half` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 144) {n N : ℕ} {B : List (Vec n)}
    {M : Matrix (Fin B.length) (Fin N) ℤ} {V : List (Fin N → ℤ)} {f β ℓ b β' ℓ' : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpv : IntVecListAt w x.mem (x.regs pv) V f)
    (hpq : MatAt w x.mem (x.regs pq) (M.map (Int.cast : ℤ → ℚ)) f)
    (hpg : RatTableAt w x.mem (x.regs pg) (rowGramTable M) f)
    (hpb : VecListAt w x.mem (x.regs pb) B.get f) (hone : NatAt w x.mem (x.regs pOne) 1 f)
    (hMli : LinearIndependent ℤ M) (hV : ∀ v ∈ V, InRowLattice M v)
    (hMb : ∀ i j, ratBits ((M i j : ℤ) : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w ((M i j : ℤ) : ℚ) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ j, ratBits ((v j : ℤ) : ℚ) ≤ β)
    (hVd : ∀ v ∈ V, ∀ j, ratDigits w ((v j : ℤ) : ℚ) ≤ ℓ)
    (hGb : ∀ i j, ((rowGramTable M).toMatrix i j).num.natAbs ≤ 2 ^ b ∧
      ((rowGramTable M).toMatrix i j).den ≤ 2 ^ b)
    (hRb : ∀ v ∈ V, ∀ i : Fin B.length, ((rowRhs M v).getD i 0).num.natAbs ≤ 2 ^ b ∧
      ((rowRhs M v).getD i 0).den ≤ 2 ^ b)
    (hBb : ∀ j i, ratBits (B.get j i) ≤ β') (hBd : ∀ j i, ratDigits w (B.get j i) ≤ ℓ')
    (hCb : ∀ v ∈ V, ∀ j, ratBits ((coeffF M v j : ℤ) : ℚ) ≤ β')
    (hCd : ∀ v ∈ V, ∀ j, ratDigits w ((coeffF M v j : ℤ) : ℚ) ≤ ℓ')
    (hfit : Fits w (f + alloc V.length B.length N n β ℓ b β' ℓ')) :
    ∃ y, ExecWithin w program x y (time V.length B.length N n β ℓ b β' ℓ') ∧
      y.regs res = f ∧ VecListAt w y.mem f (relVec B M V) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc V.length B.length N n β ℓ b β' ℓ' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pv = x.regs pv ∧ y.regs pq = x.regs pq ∧ y.regs pg = x.regs pg ∧
      y.regs pb = x.regs pb ∧ y.regs pOne = x.regs pOne := by
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hPV] at hpv'
  obtain ⟨hpvsz, hK, hN, -⟩ := intMatTableAt_cells hpv'
  have hpb' := hpb
  rw [hPB] at hpb'
  obtain ⟨hpbsz, -, hn, -⟩ := hpb'
  have hal : alloc V.length B.length N n β ℓ b β' ℓ' =
      V.length + 2 + V.length * bodyAlloc B.length N n β ℓ b β' ℓ' := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hfK : Fits w (f + 2 + V.length) := hfit.of_le (by omega)
  have hpv1 : Fits w (PV + 1) := hfit.of_le (by omega)
  have hpb1 : Fits w (PB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPV, hK, hN, hPB, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x B M V f (bodyAlloc B.length N n β ℓ b β' ℓ') (x₀.regs idx) x₀ := by
    rw [hx₀i]
    refine ⟨by subst hx₀; wram_simp [hPV], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hPB], by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun t' ht' _ => absurd ht' (Nat.not_lt_zero _), fun a _ => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := kk)
    (N := V.length) (body := body) (Inv w x B M V f (bodyAlloc B.length N n β ℓ b β' ℓ'))
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hbeta hhalf hpv hpq hpg hpb hone hMli hV hMb hMd hVb hVd hGb hRb hBb hBd
      hCb hCd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pv, g_pq, g_pg, g_pb, g_one, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hm0, hm1,
    hent, hmem⟩ := hPy
  have hT : V.length * (bodyTime B.length N n β ℓ b β' ℓ' + 2) + 2 + 15 ≤
      time V.length B.length N n β ℓ b β' ℓ' := by unfold time; omega
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hm0, hm1, fun t => ?_⟩, by omega,
    hmem, by rw [g_beta, hbeta], by rw [g_half, hhalf], g_pv, g_pq, g_pg, g_pb, g_one⟩
  exact (hent t t.2 t.2).2.1

/-- `RelLoopW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 144 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {n N : ℕ} {B : List (Vec n)}
    {M : Matrix (Fin B.length) (Fin N) ℤ} {V : List (Fin N → ℤ)} {f β ℓ b β' ℓ' : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpv : IntVecListAt w x.mem (x.regs (g pv)) V f)
    (hpq : MatAt w x.mem (x.regs (g pq)) (M.map (Int.cast : ℤ → ℚ)) f)
    (hpg : RatTableAt w x.mem (x.regs (g pg)) (rowGramTable M) f)
    (hpb : VecListAt w x.mem (x.regs (g pb)) B.get f)
    (hone : NatAt w x.mem (x.regs (g pOne)) 1 f)
    (hMli : LinearIndependent ℤ M) (hV : ∀ v ∈ V, InRowLattice M v)
    (hMb : ∀ i j, ratBits ((M i j : ℤ) : ℚ) ≤ β) (hMd : ∀ i j, ratDigits w ((M i j : ℤ) : ℚ) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ j, ratBits ((v j : ℤ) : ℚ) ≤ β)
    (hVd : ∀ v ∈ V, ∀ j, ratDigits w ((v j : ℤ) : ℚ) ≤ ℓ)
    (hGb : ∀ i j, ((rowGramTable M).toMatrix i j).num.natAbs ≤ 2 ^ b ∧
      ((rowGramTable M).toMatrix i j).den ≤ 2 ^ b)
    (hRb : ∀ v ∈ V, ∀ i : Fin B.length, ((rowRhs M v).getD i 0).num.natAbs ≤ 2 ^ b ∧
      ((rowRhs M v).getD i 0).den ≤ 2 ^ b)
    (hBb : ∀ j i, ratBits (B.get j i) ≤ β') (hBd : ∀ j i, ratDigits w (B.get j i) ≤ ℓ')
    (hCb : ∀ v ∈ V, ∀ j, ratBits ((coeffF M v j : ℤ) : ℚ) ≤ β')
    (hCd : ∀ v ∈ V, ∀ j, ratDigits w ((coeffF M v j : ℤ) : ℚ) ≤ ℓ')
    (hfit : Fits w (f + alloc V.length B.length N n β ℓ b β' ℓ')) :
    ∃ y, ExecWithin w (program.rename g) x y (time V.length B.length N n β ℓ b β' ℓ') ∧
      y.regs (g res) = f ∧ VecListAt w y.mem f (relVec B M V) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc V.length B.length N n β ℓ b β' ℓ' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g pb) = x.regs (g pb) ∧
      y.regs (g pOne) = x.regs (g pOne) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpv hpq hpg hpb hone hMli hV
      hMb hMd hVb hVd hGb hRb hBb hBd hCb hCd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end RelLoopW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix RealInnerProductSpace

namespace RelevantW

open Algorithm GramRealizeW

/-! ### The Gram matrix of the basis -/

/-- The Gram table of a list is its Gram matrix, as a stored matrix. -/
theorem matAt_gramOf {w : ℕ} {m : ℕ → ℕ} {p f n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B : List (Vec n)} (h : RatTableAt w m p (gramTable G B) f) : MatAt w m p (gramOf G B) f := by
  obtain ⟨-, hsz, hr, hc, hent⟩ := h
  refine ⟨by simp at hsz; omega, hr, hc, fun i j => ?_⟩
  have := hent i i.2 j j.2
  rwa [gramTable_entry G B i.2 j.2] at this

/-- A linearly independent list has at most `n` vectors. -/
theorem length_le_of_linearIndependent {n : ℕ} {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) : B.length ≤ n := by
  have := hB.fintype_card_le_finrank
  simpa using this

/-- For positive definite `G`, the Gram matrix of a linearly independent list is positive
definite (realized by `srcVec G 0`). -/
theorem posDef_gramOf_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) : (gramOf G B).PosDef :=
  posDef_gramOf (b := srcVec G 0) (fun i j => inner_srcVec hG i j) (linearIndependent_srcVec hG)
    hB

/-! ### Height bounds -/

/-- The height bound of the entries of `gramOf G B`. -/
abbrev HQ (n H : ℕ) : ℕ := n * n * (3 * H + 1) + 2

/-- The height bound of the entries of the realization `M`. -/
abbrev hMB (r n H : ℕ) : ℕ := (r + r * r) * hB r (HQ n H) + HQ n H + 3

/-- The height bound of the recovered coefficients. -/
abbrev hCB (n H : ℕ) : ℕ := 14 * (n * n) ^ 4 * (H + 1)

/-- The height bound of the coordinates of the oracle's vectors. -/
abbrev hVB (r n H : ℕ) : ℕ := r + hCB n H + hMB r n H + 2

/-- The exponent bound of the entries of the normal equations. -/
abbrev bSB (r n H : ℕ) : ℕ := NB r (HQ n H) + 2 * hMB r n H + hVB r n H + 2

/-- The entries of `gramOf G B` have height at most `HQ n H`. -/
theorem ht_gramOf_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)} {H : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i j : Fin B.length) :
    ht (gramOf G B i j) ≤ HQ n H := by
  rw [gramOf_apply]
  exact ht_form_le hGH (hBH _ (List.getElem_mem _)) (hBH _ (List.getElem_mem _))

/-- The entries of the realization of `gramOf G B` have height at most `hMB r n H`. -/
theorem ht_M_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)} {H : ℕ}
    (hQ : (gramOf G B).PosDef) (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (i : Fin B.length) (j : Fin (gramRealize (gramOf G B)).N) :
    ht (((gramRealize (gramOf G B)).M i j : ℤ) : ℚ) ≤ hMB B.length n H :=
  ht_gramRealize_M_le hQ (ht_gramOf_le hGH hBH) i j

/-- An integer of height at most `h` has absolute value at most `2 ^ h`. -/
theorem natAbs_le_of_ht {z : ℤ} {h : ℕ} (hz : ht (z : ℚ) ≤ h) : z.natAbs ≤ 2 ^ h :=
  natAbs_le_two_pow_of_ht_le hz

/-- A dot product of integer vectors with entries at most `2 ^ a` and `2 ^ c`. -/
theorem natAbs_dotProduct_le {N : ℕ} {u v : Fin N → ℤ} {a c : ℕ}
    (hu : ∀ k, (u k).natAbs ≤ 2 ^ a) (hv : ∀ k, (v k).natAbs ≤ 2 ^ c) :
    (u ⬝ᵥ v).natAbs ≤ 2 ^ (N + a + c) := by
  calc (u ⬝ᵥ v).natAbs ≤ ∑ k, (u k * v k).natAbs := by
        unfold dotProduct; exact Int.natAbs_sum_le _ _
    _ ≤ ∑ _k : Fin N, 2 ^ a * 2 ^ c := Finset.sum_le_sum fun k _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hu k) (hv k)
    _ = N * (2 ^ a * 2 ^ c) := by simp
    _ ≤ 2 ^ N * (2 ^ a * 2 ^ c) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (N + a + c) := by rw [pow_add, pow_add, Nat.mul_assoc]

/-- The coordinates of a vector `c ᵥ* M`. -/
theorem natAbs_vecMul_le {r N : ℕ} {c : Fin r → ℤ} {M : Matrix (Fin r) (Fin N) ℤ} {a e : ℕ}
    (hc : ∀ i, (c i).natAbs ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ e) (j : Fin N) :
    ((c ᵥ* M) j).natAbs ≤ 2 ^ (r + a + e) := by
  rw [Matrix.vecMul]
  exact natAbs_dotProduct_le hc fun i => hM i j

/-- The bits of an integer of height at most `h`. -/
theorem ratBits_intCast_le {z : ℤ} {h : ℕ} (hz : ht (z : ℚ) ≤ h) : ratBits (z : ℚ) ≤ 2 * h :=
  (ratBits_le_two_mul_ht _).trans (by omega)

/-- **The oracle's vectors on the realization** (Theorem 2's coordinate bounds, `RelevantBounds`):
for positive definite `G` and a linearly independent list `B` with entries of height at most `H`,
every vector `v` returned by the Voronoi oracle on `M = (gramRealize (gramOf G B)).M` lies in the
row lattice of `M`, its recovered coefficients have height at most `hCB n H`, and its coordinates
height at most `hVB r n H`. -/
theorem relevant_facts {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {H : ℕ} (hGH : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (O : VoronoiOracle)
    {v : Fin (gramRealize (gramOf G B)).N → ℤ} (hv : v ∈ O.run (gramRealize (gramOf G B)).M) :
    InRowLattice (gramRealize (gramOf G B)).M v ∧
      (∀ i, ht ((coeffF (gramRealize (gramOf G B)).M v i : ℤ) : ℚ) ≤ hCB n H) ∧
      ∀ j, ht ((v j : ℤ) : ℚ) ≤ hVB B.length n H := by
  have hQ := posDef_gramOf_of_posDef hG hB
  obtain ⟨hs, hMeq, hMli⟩ := gramRealize_spec hQ
  have hrel := (O.mem_iff _ hMli v).1 hv
  have hrow : InRowLattice (gramRealize (gramOf G B)).M v := hrel.1
  have hBn := length_le_of_linearIndependent hB
  have hC : ∀ i, ht ((coeffF (gramRealize (gramOf G B)).M v i : ℤ) : ℚ) ≤ hCB n H :=
    fun i => ht_coeffF_le_of_mem_run_poly O (b := srcVec G 0) (fun i j => inner_srcVec hG i j)
      (linearIndependent_srcVec hG) hB (s := ((gramRealize (gramOf G B)).s : ℚ))
      (by exact_mod_cast hs) hMeq le_rfl (Nat.mul_le_mul_right n hBn) hGH hBH hv i
  refine ⟨hrow, hC, fun j => ?_⟩
  rw [← vecMul_coeffF hMli hrow]
  refine ht_intCast_le_of_natAbs_le ((natAbs_vecMul_le (a := hCB n H) (e := hMB B.length n H)
    (fun i => natAbs_le_of_ht (hC i)) (fun i j => natAbs_le_of_ht (ht_M_le hQ hGH hBH i j))
    j).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Counting** (`length_relevantF_le_of_linearIndependent`): the oracle returns at most
`2 (2^r - 1)` vectors on the realization, `r = B.length`. -/
theorem length_run_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) (O : VoronoiOracle) :
    (O.run (gramRealize (gramOf G B)).M).length ≤ 2 * (2 ^ B.length - 1) := by
  have hMli := (gramRealize_spec (posDef_gramOf_of_posDef hG hB)).2.2
  have := length_relevantF_le_of_linearIndependent O G B hMli
  rwa [relevantF, List.length_map] at this

/-- The entries of the normal equations of the oracle's vectors are bounded by `2 ^ bSB r n H`. -/
theorem normal_bounds {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) {H : ℕ} (hGH : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (O : VoronoiOracle) :
    (∀ i j, ((rowGramTable (gramRealize (gramOf G B)).M).toMatrix i j).num.natAbs ≤
        2 ^ bSB B.length n H ∧
      ((rowGramTable (gramRealize (gramOf G B)).M).toMatrix i j).den ≤ 2 ^ bSB B.length n H) ∧
    ∀ v ∈ O.run (gramRealize (gramOf G B)).M, ∀ i : Fin B.length,
      ((rowRhs (gramRealize (gramOf G B)).M v).getD i 0).num.natAbs ≤ 2 ^ bSB B.length n H ∧
      ((rowRhs (gramRealize (gramOf G B)).M v).getD i 0).den ≤ 2 ^ bSB B.length n H := by
  have hQ := posDef_gramOf_of_posDef hG hB
  have hN : (gramRealize (gramOf G B)).N ≤ NB B.length (HQ n H) :=
    gramRealize_N_le_mul hQ (ht_gramOf_le hGH hBH)
  have hMa : ∀ i j, ((gramRealize (gramOf G B)).M i j).natAbs ≤ 2 ^ hMB B.length n H :=
    fun i j => natAbs_le_of_ht (ht_M_le hQ hGH hBH i j)
  have hone : 1 ≤ 2 ^ bSB B.length n H := Nat.one_le_two_pow
  refine ⟨fun i j => ?_, fun v hv i => ?_⟩
  · rw [rowGramTable_toMatrix, Matrix.map_apply, Rat.num_intCast, Rat.den_intCast]
    refine ⟨?_, hone⟩
    rw [Matrix.mul_apply']
    refine (natAbs_dotProduct_le (fun k => hMa i k) (fun k => by
      rw [Matrix.transpose_apply]; exact hMa j k)).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold bSB; omega))
  · obtain ⟨-, -, hV⟩ := relevant_facts hG hB hGH hBH O hv
    rw [rowRhs_getD, Rat.num_intCast, Rat.den_intCast]
    refine ⟨?_, hone⟩
    exact (natAbs_dotProduct_le (fun k => hMa i k) (fun k => natAbs_le_of_ht (hV k))).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold bSB; omega))

end RelevantW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

namespace RelevantW

open Algorithm GramRealizeW

variable {O : VoronoiOracle}

/-- The bank of the cited program `C.code` (registers `0, …, C.r - 1`). -/
def gC (C : VoronoiCode O) : Fin C.r → Fin (C.r + 160) := Fin.castLE (by omega)
/-- The bank of `GramTableW` (registers `0, …, 126`). -/
def gT (C : VoronoiCode O) : Fin 127 → Fin (C.r + 160) := Fin.castLE (by omega)
/-- The bank of `GramRealizeW` (registers `0, …, 138`). -/
def gR (C : VoronoiCode O) : Fin 139 → Fin (C.r + 160) := Fin.castLE (by omega)
/-- The bank of `RowGramW` (registers `0, …, 102`). -/
def gG (C : VoronoiCode O) : Fin 103 → Fin (C.r + 160) := Fin.castLE (by omega)
/-- The bank of `RelLoopW` (registers `0, …, 143`). -/
def gL (C : VoronoiCode O) : Fin 144 → Fin (C.r + 160) := Fin.castLE (by omega)
/-- Input: the address of the Gram matrix `G` (preserved). -/
def pg (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 144, by omega⟩
/-- Input: the address of the list `B` (preserved). -/
def pb (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 145, by omega⟩
/-- The radix (preserved). -/
def beta (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 146, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 147, by omega⟩
/-- The frontier. -/
def frontier (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 148, by omega⟩
/-- Output: the address of the list of relevant vectors. -/
def res (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 149, by omega⟩
/-- The address of the Gram table of `B`. -/
def pGT (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 150, by omega⟩
/-- The address of the integer table of the realization `M`. -/
def pM (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 151, by omega⟩
/-- The address of the rational table of `M`. -/
def pMQ (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 152, by omega⟩
/-- The address of the oracle's output. -/
def pV (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 153, by omega⟩
/-- The address of the Gram table of the rows of `M`. -/
def pRG (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 154, by omega⟩
/-- The address of the block of `1`. -/
def pOne (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 155, by omega⟩
/-- Constant one. -/
def one (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 156, by omega⟩
/-- Constant two. -/
def two (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 157, by omega⟩
/-- Scratch. -/
def t (C : VoronoiCode O) : Fin (C.r + 160) := ⟨C.r + 158, by omega⟩

/-- The bank of the cited program is injective. -/
theorem gC_injective (C : VoronoiCode O) : (gC C).Injective := Fin.castLE_injective _
/-- The bank of `GramTableW` is injective. -/
theorem gT_injective (C : VoronoiCode O) : (gT C).Injective := Fin.castLE_injective _
/-- The bank of `GramRealizeW` is injective. -/
theorem gR_injective (C : VoronoiCode O) : (gR C).Injective := Fin.castLE_injective _
/-- The bank of `RowGramW` is injective. -/
theorem gG_injective (C : VoronoiCode O) : (gG C).Injective := Fin.castLE_injective _
/-- The bank of `RelLoopW` is injective. -/
theorem gL_injective (C : VoronoiCode O) : (gL C).Injective := Fin.castLE_injective _

/-- **The relevant vectors of a lattice** (Lemma 2, `relevantF`): the Gram table of `B`
(`GramTableW`), its integer realization (`GramRealizeW`), the cited program `C.code` of [MV13] on
it, the Gram table of the rows of the realization (`RowGramW`), the block of `1`, and the
coefficient recovery and combination for every returned vector (`RelLoopW`). -/
def program (C : VoronoiCode O) : Code .standard (C.r + 160) :=
  .seq (.op (.copy (gT C GramTableW.pg) (pg C))) <|
  .seq (.op (.copy (gT C GramTableW.pv) (pb C))) <|
  .seq (.op (.copy (gT C GramTableW.beta) (beta C))) <|
  .seq (.op (.copy (gT C GramTableW.half) (half C))) <|
  .seq (.op (.copy (gT C GramTableW.frontier) (frontier C))) <|
  .seq (GramTableW.program.rename (gT C)) <|
  .seq (.op (.copy (pGT C) (gT C GramTableW.res))) <|
  .seq (.op (.copy (frontier C) (gT C GramTableW.frontier))) <|
  .seq (.op (.copy (gR C GramRealizeW.pq) (pGT C))) <|
  .seq (.op (.copy (gR C GramRealizeW.beta) (beta C))) <|
  .seq (.op (.copy (gR C GramRealizeW.half) (half C))) <|
  .seq (.op (.copy (gR C GramRealizeW.frontier) (frontier C))) <|
  .seq (GramRealizeW.program.rename (gR C)) <|
  .seq (.op (.copy (pM C) (gR C GramRealizeW.resM))) <|
  .seq (.op (.copy (pMQ C) (gR C GramRealizeW.resQ))) <|
  .seq (.op (.copy (frontier C) (gR C GramRealizeW.frontier))) <|
  .seq (.op (.copy (gC C C.pa) (pM C))) <|
  .seq (.op (.copy (gC C C.beta) (beta C))) <|
  .seq (.op (.copy (gC C C.half) (half C))) <|
  .seq (.op (.copy (gC C C.frontier) (frontier C))) <|
  .seq (C.code.rename (gC C)) <|
  .seq (.op (.copy (pV C) (gC C C.res))) <|
  .seq (.op (.copy (frontier C) (gC C C.frontier))) <|
  .seq (.op (.copy (gG C RowGramW.pm) (pMQ C))) <|
  .seq (.op (.copy (gG C RowGramW.beta) (beta C))) <|
  .seq (.op (.copy (gG C RowGramW.half) (half C))) <|
  .seq (.op (.copy (gG C RowGramW.frontier) (frontier C))) <|
  .seq (RowGramW.program.rename (gG C)) <|
  .seq (.op (.copy (pRG C) (gG C RowGramW.res))) <|
  .seq (.op (.copy (frontier C) (gG C RowGramW.frontier))) <|
  .seq (.op (.const (one C) 1)) <|
  .seq (.op (.const (two C) 2)) <|
  .seq (.op (.copy (pOne C) (frontier C))) <|
  .seq (.op (.store (pOne C) (one C))) <|
  .seq (.op (.bin .add (t C) (pOne C) (one C))) <|
  .seq (.op (.store (t C) (one C))) <|
  .seq (.op (.bin .add (frontier C) (frontier C) (two C))) <|
  .seq (.op (.copy (gL C RelLoopW.pv) (pV C))) <|
  .seq (.op (.copy (gL C RelLoopW.pq) (pMQ C))) <|
  .seq (.op (.copy (gL C RelLoopW.pg) (pRG C))) <|
  .seq (.op (.copy (gL C RelLoopW.pb) (pb C))) <|
  .seq (.op (.copy (gL C RelLoopW.pOne) (pOne C))) <|
  .seq (.op (.copy (gL C RelLoopW.beta) (beta C))) <|
  .seq (.op (.copy (gL C RelLoopW.half) (half C))) <|
  .seq (.op (.copy (gL C RelLoopW.frontier) (frontier C))) <|
  .seq (RelLoopW.program.rename (gL C)) <|
  .seq (.op (.copy (res C) (gL C RelLoopW.res))) <|
  .op (.copy (frontier C) (gL C RelLoopW.frontier))

/-- The bound on the bits of the entries of `M` and of the oracle's vectors. -/
abbrev βV (r n H : ℕ) : ℕ := 2 * hVB r n H

/-- The bound on the bits of the entries of `B` and of the recovered coefficients. -/
abbrev βC (n H : ℕ) : ℕ := 2 * (H + hCB n H)

/-- The polynomial part of the instruction bound, for `n × n` Gram matrices, `r` basis vectors,
`N` coordinates of the realization, `K` relevant vectors and input heights at most `H`. -/
def polyTime (n r N K H : ℕ) : ℕ :=
  GramTableW.time n r (2 * H) (2 * H) + GramRealizeW.time r (HQ n H) +
    RowGramW.time r N (βV r n H) (βV r n H) +
    RelLoopW.time K r N n (βV r n H) (βV r n H) (bSB r n H) (βC n H) (βC n H) + 60

/-- The polynomial part of the allocation. -/
def polyAlloc (n r N K H : ℕ) : ℕ :=
  GramTableW.alloc n r (2 * H) (2 * H) + GramRealizeW.alloc r (HQ n H) +
    RowGramW.alloc r N (βV r n H) (βV r n H) + 2 +
    RelLoopW.alloc K r N n (βV r n H) (βV r n H) (bSB r n H) (βC n H) (βC n H)

/-- The contract's bound at the actual call argument: the integer realization of `gramOf G B`. -/
def callBound (C : VoronoiCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) : ℕ :=
  citedExpPolyBound C.c B.length (intMatSize (gramRealize (gramOf G B)).M)

/-- The instruction bound: the contract's bound at the actual call argument plus the polynomial
part, with `N` the number of coordinates of the realization and `K ≤ 2 (2^r − 1)` the number of
relevant vectors. -/
def time (C : VoronoiCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) (H : ℕ) :
    ℕ :=
  callBound C G B + polyTime n B.length (gramRealize (gramOf G B)).N
    (O.run (gramRealize (gramOf G B)).M).length H

/-- The cells allocated at the frontier. -/
def alloc (C : VoronoiCode O) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) (H : ℕ) :
    ℕ :=
  callBound C G B + polyAlloc n B.length (gramRealize (gramOf G B)).N
    (O.run (gramRealize (gramOf G B)).M).length H

/-- `polyTime` is monotone in the number of columns and in the number of relevant vectors. -/
theorem polyTime_mono {n r N N' K K' H : ℕ} (hN : N ≤ N') (hK : K ≤ K') :
    polyTime n r N K H ≤ polyTime n r N' K' H := by
  unfold polyTime RowGramW.time RelLoopW.time RelLoopW.bodyTime MatVec.time RatDot.coreTime
    RatDot.bodyTime RatAdd.time
  gcongr

/-- `polyAlloc` is monotone in the number of columns and in the number of relevant vectors. -/
theorem polyAlloc_mono {n r N N' K K' H : ℕ} (hN : N ≤ N') (hK : K ≤ K') :
    polyAlloc n r N K H ≤ polyAlloc n r N' K' H := by
  unfold polyAlloc RowGramW.alloc RelLoopW.alloc RelLoopW.bodyAlloc MatVec.alloc RatDot.alloc
    RatDot.bodyAlloc RatAdd.alloc
  gcongr

/-- **The closed-form instruction bound**: the contract's bound at the actual call argument plus
`polyTime` at `N = NB r (HQ n H)` columns and `K = 2 (2^r - 1)` relevant vectors, an explicit
polynomial in `n`, `r = B.length`, `2^r` and `H`. -/
theorem time_le_bound (C : VoronoiCode O) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ} (hGH : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    time C G B H ≤
      callBound C G B + polyTime n B.length (NB B.length (HQ n H)) (2 * (2 ^ B.length - 1)) H :=
  Nat.add_le_add_left (polyTime_mono (gramRealize_N_le_mul (posDef_gramOf_of_posDef hG hB)
    (ht_gramOf_le hGH hBH)) (length_run_le hG hB O)) _

/-- **The closed-form allocation bound**, as `time_le_bound`. -/
theorem alloc_le_bound (C : VoronoiCode O) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    (hG : G.PosDef) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    alloc C G B H ≤
      callBound C G B + polyAlloc n B.length (NB B.length (HQ n H)) (2 * (2 ^ B.length - 1)) H :=
  Nat.add_le_add_left (polyAlloc_mono (gramRealize_N_le_mul (posDef_gramOf_of_posDef hG hB)
    (ht_gramOf_le hGH hBH)) (length_run_le hG hB O)) _

/-- The bank of the cited program lies below `C.r`. -/
theorem gC_val (C : VoronoiCode O) (i : Fin C.r) : (gC C i : ℕ) < C.r := i.2
/-- The bank of `GramTableW` lies below `127`. -/
theorem gT_val (C : VoronoiCode O) (i : Fin 127) : (gT C i : ℕ) < 127 := i.2
/-- The bank of `GramRealizeW` lies below `139`. -/
theorem gR_val (C : VoronoiCode O) (i : Fin 139) : (gR C i : ℕ) < 139 := i.2
/-- The bank of `RowGramW` lies below `103`. -/
theorem gG_val (C : VoronoiCode O) (i : Fin 103) : (gG C i : ℕ) < 103 := i.2
/-- The bank of `RelLoopW` lies below `144`. -/
theorem gL_val (C : VoronoiCode O) (i : Fin 144) : (gL C i : ℕ) < 144 := i.2

/-- The relevant vectors from the loop are those of `relevantF`. -/
theorem relVec_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) {N : ℕ}
    (M : Matrix (Fin B.length) (Fin N) ℤ) (t : Fin (O.run M).length) :
    RelLoopW.relVec B M (O.run M) t =
      (relevantF O G B M)[t.1]'(by rw [relevantF, List.length_map]; exact t.2) := by
  simp [RelLoopW.relVec, relevantF]

/-- A stored list of vectors, indexed by a number equal to the length of a list, is that list. -/
theorem vecListAt_get {w : ℕ} {m : ℕ → ℕ} {p f n K : ℕ} {L : List (Vec n)} (hK : K = L.length)
    (h : VecListAt w m p (fun t : Fin K => L[t.1]'(hK ▸ t.2)) f) : VecListAt w m p L.get f := by
  subst hK
  exact h

set_option maxHeartbeats 8000000 in
/-- **The relevant vectors on the word RAM** (Lemma 2 and the proof of Theorem 2, `relevantF`). For
the cited program `C` of [MV13] (`VoronoiCode O`), a positive definite Gram matrix
`G : Matrix (Fin n) (Fin n) ℚ` at `pg` (`MatAt`) and a linearly independent list `B` at `pb`
(`VecListAt`), below the frontier `f`, all entries of height at most `H`, the radix in `beta`,
`w / 2` in `half`, and the largest address `f + alloc C G B H` fitting a word, the program leaves in
`res` the address of the list `relevantF O G B M` (`VecListAt`, the same vectors in the same
order), for `M = (gramRealize (gramOf G B)).M`, within `time C G B H` instructions: the contract's
bound at the actual call argument `M` plus the polynomial `polyTime`. Memory below `f`, the radix,
`half`, `pg` and `pb` are unchanged. -/
theorem exec (C : VoronoiCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 160)) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)} {H f : ℕ} (hG : G.PosDef)
    (hB : LinearIndependent ℚ B.get) (hGH : ∀ i j, ht (G i j) ≤ H)
    (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (hbeta : x.regs (beta C) = radix w)
    (hhalf : x.regs (half C) = w / 2) (hf : x.regs (frontier C) = f)
    (hpg : MatAt w x.mem (x.regs (pg C)) G f) (hpb : VecListAt w x.mem (x.regs (pb C)) B.get f)
    (hfit : Fits w (f + alloc C G B H)) :
    ∃ y, ExecWithin w (program C) x y (time C G B H) ∧
      VecListAt w y.mem (y.regs (res C)) (relevantF O G B (gramRealize (gramOf G B)).M).get
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C G B H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pb C) = x.regs (pb C) := by
  -- the mathematics
  have hQ := posDef_gramOf_of_posDef hG hB
  obtain ⟨hs, hMeq, hMli⟩ := gramRealize_spec hQ
  have hQH : ∀ i j, ht (gramOf G B i j) ≤ HQ n H := ht_gramOf_le hGH hBH
  have hMb : ∀ i j, ratBits (((gramRealize (gramOf G B)).M i j : ℤ) : ℚ) ≤ βV B.length n H :=
    fun i j => (ratBits_intCast_le (ht_M_le hQ hGH hBH i j)).trans (by unfold βV hVB; omega)
  have hMd : ∀ i j, ratDigits w (((gramRealize (gramOf G B)).M i j : ℤ) : ℚ) ≤ βV B.length n H :=
    fun i j => (ratDigits_le_ratBits hw _).trans (hMb i j)
  have hVb : ∀ v ∈ O.run (gramRealize (gramOf G B)).M, ∀ j,
      ratBits ((v j : ℤ) : ℚ) ≤ βV B.length n H := fun v hv j =>
    ratBits_intCast_le ((relevant_facts hG hB hGH hBH O hv).2.2 j)
  have hVd : ∀ v ∈ O.run (gramRealize (gramOf G B)).M, ∀ j,
      ratDigits w ((v j : ℤ) : ℚ) ≤ βV B.length n H := fun v hv j =>
    (ratDigits_le_ratBits hw _).trans (hVb v hv j)
  obtain ⟨hGb, hRb⟩ := normal_bounds hG hB hGH hBH O
  have hBb : ∀ j i, ratBits (B.get j i) ≤ βC n H := fun j i =>
    (ratBits_le_two_mul_ht _).trans (by
      have := hBH _ (List.get_mem B j) i; unfold βC; omega)
  have hBd : ∀ j i, ratDigits w (B.get j i) ≤ βC n H := fun j i =>
    (ratDigits_le_ratBits hw _).trans (hBb j i)
  have hCb : ∀ v ∈ O.run (gramRealize (gramOf G B)).M, ∀ j,
      ratBits ((coeffF (gramRealize (gramOf G B)).M v j : ℤ) : ℚ) ≤ βC n H := fun v hv j =>
    (ratBits_intCast_le ((relevant_facts hG hB hGH hBH O hv).2.1 j)).trans (by unfold βC; omega)
  have hCd : ∀ v ∈ O.run (gramRealize (gramOf G B)).M, ∀ j,
      ratDigits w ((coeffF (gramRealize (gramOf G B)).M v j : ℤ) : ℚ) ≤ βC n H := fun v hv j =>
    (ratDigits_le_ratBits hw _).trans (hCb v hv j)
  have hGHb : ∀ i j, ratBits (G i j) ≤ 2 * H := fun i j =>
    (ratBits_le_two_mul_ht _).trans (by have := hGH i j; omega)
  have hGHd : ∀ i j, ratDigits w (G i j) ≤ 2 * H := fun i j =>
    (ratDigits_le_ratBits hw _).trans (hGHb i j)
  have hBHb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ 2 * H := fun v hv i =>
    (ratBits_le_two_mul_ht _).trans (by have := hBH v hv i; omega)
  have hBHd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ 2 * H := fun v hv i =>
    (ratDigits_le_ratBits hw _).trans (hBHb v hv i)
  have hVrow : ∀ v ∈ O.run (gramRealize (gramOf G B)).M,
      InRowLattice (gramRealize (gramOf G B)).M v := fun v hv =>
    (relevant_facts hG hB hGH hBH O hv).1
  -- the registers
  have hfits : ∀ v, v ≤ f + alloc C G B H → Fits w v := fun v hv => hfit.of_le hv
  have hpa : alloc C G B H = callBound C G B + (GramTableW.alloc n B.length (2 * H) (2 * H) +
      GramRealizeW.alloc B.length (HQ n H) +
      RowGramW.alloc B.length (gramRealize (gramOf G B)).N (βV B.length n H) (βV B.length n H) +
      2 + RelLoopW.alloc (O.run (gramRealize (gramOf G B)).M).length B.length
        (gramRealize (gramOf G B)).N n (βV B.length n H) (βV B.length n H) (bSB B.length n H)
        (βC n H) (βC n H)) := rfl
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs (pb C) = p := ⟨_, rfl⟩
  rw [hPG] at hpg ⊢
  rw [hPB] at hpb ⊢
  have hinjT := gT_injective C
  have hinjR := gR_injective C
  have hinjG := gG_injective C
  have hinjL := gL_injective C
  have hinjC := gC_injective C
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n₁, n₂, n₃, n₄⟩, ⟨n₅, n₆, n₇⟩, ⟨n₈, n₉⟩, n₁₀, -⟩ := hnd
  have sT : ∀ (i : Fin 127) (q : Fin (C.r + 160)), C.r + 144 ≤ (q : ℕ) → gT C i ≠ q :=
    fun i q hq h => by have := gT_val C i; rw [h] at this; omega
  have sR : ∀ (i : Fin 139) (q : Fin (C.r + 160)), C.r + 144 ≤ (q : ℕ) → gR C i ≠ q :=
    fun i q hq h => by have := gR_val C i; rw [h] at this; omega
  have sG : ∀ (i : Fin 103) (q : Fin (C.r + 160)), C.r + 144 ≤ (q : ℕ) → gG C i ≠ q :=
    fun i q hq h => by have := gG_val C i; rw [h] at this; omega
  have sL : ∀ (i : Fin 144) (q : Fin (C.r + 160)), C.r + 144 ≤ (q : ℕ) → gL C i ≠ q :=
    fun i q hq h => by have := gL_val C i; rw [h] at this; omega
  have sC : ∀ (i : Fin C.r) (q : Fin (C.r + 160)), C.r + 144 ≤ (q : ℕ) → gC C i ≠ q :=
    fun i q hq h => by have := gC_val C i; rw [h] at this; omega
  have sTg := fun i => sT i (pg C) (le_refl _)
  have sTb := fun i => sT i (pb C) (by simp [pb])
  have sTbeta := fun i => sT i (beta C) (by simp [beta])
  have sThalf := fun i => sT i (half C) (by simp [half])
  have sTfr := fun i => sT i (frontier C) (by simp [frontier])
  have sTres := fun i => sT i (res C) (by simp [res])
  have sTGT := fun i => sT i (pGT C) (by simp [pGT])
  have sTM := fun i => sT i (pM C) (by simp [pM])
  have sTMQ := fun i => sT i (pMQ C) (by simp [pMQ])
  have sTV := fun i => sT i (pV C) (by simp [pV])
  have sTRG := fun i => sT i (pRG C) (by simp [pRG])
  have sTOne := fun i => sT i (pOne C) (by simp [pOne])
  have sTone := fun i => sT i (one C) (by simp [one])
  have sTtwo := fun i => sT i (two C) (by simp [two])
  have sTt := fun i => sT i (t C) (by simp [t])
  have hcb : callBound C G B =
      citedExpPolyBound C.c B.length (intMatSize (gramRealize (gramOf G B)).M) := rfl
  have hti : time C G B H = callBound C G B + polyTime n B.length (gramRealize (gramOf G B)).N
      (O.run (gramRealize (gramOf G B)).M).length H := rfl
  rw [hti, hcb]
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec [hPG, hPB, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the Gram table of `B`
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gT C GramTableW.pg) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (gT C GramTableW.pv) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (gT C GramTableW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (gT C GramTableW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (gT C GramTableW.frontier) = f := by subst hx₁; wram_simp
  wram_call (GramTableW.exec hw (x₁.comap (gT C)) (G := G) (V := B) (f := f) (β := 2 * H)
    (ℓ := 2 * H) a₃ a₄ a₅
    (by show MatAt w x₁.mem (x₁.regs (gT C GramTableW.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show VecListAt w x₁.mem (x₁.regs (gT C GramTableW.pv)) B.get f; rw [a₂, em₁]; exact hpb)
    hGHb hGHd hBHb hBHd (hfits _ (by rw [hpa]; omega)))
    renamed hinjT with y₁ ⟨⟨hres₁, hGT₁, hF₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F', y₁.regs (gT C GramTableW.frontier) = F' := ⟨_, rfl⟩
  rw [hF₁r] at hGT₁ hF₁
  have hfr₁ : ∀ q : Fin (C.r + 160), C.r + 144 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sT j q hq
  have k₁beta : y₁.regs (beta C) = radix w := by
    rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by
    rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  have k₁pg : y₁.regs (pg C) = PG := by
    rw [hfr₁ _ (le_refl _)]; subst hx₁; wram_simp [hPG]
  have k₁pb : y₁.regs (pb C) = PB := by
    rw [hfr₁ _ (by simp [pb])]; subst hx₁; wram_simp [hPB]
  have hQ₁ := matAt_gramOf hGT₁
  have hfF₁ : f + 1 + B.length * B.length < F₁ := hQ₁.1
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hres₁' : y₁.regs (gT C GramTableW.res) = f := hres₁
  wram_exec [hres₁', hF₁r, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the integer realization
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gR C GramRealizeW.pq) = f := by subst hx₂; wram_simp
  have b₂ : x₂.regs (gR C GramRealizeW.beta) = radix w := by subst hx₂; wram_simp
  have b₃ : x₂.regs (gR C GramRealizeW.half) = w / 2 := by subst hx₂; wram_simp
  have b₄ : x₂.regs (gR C GramRealizeW.frontier) = F₁ := by subst hx₂; wram_simp
  wram_call (GramRealizeW.exec hw (x₂.comap (gR C)) hQ hQH b₂ b₃ b₄
    (by show MatAt w x₂.mem (x₂.regs (gR C GramRealizeW.pq)) _ F₁; rw [b₁, em₂]; exact hQ₁)
    (hfits _ (by rw [hpa]; omega)))
    renamed hinjR with y₂ ⟨⟨hM₂, hMQ₂, -, hfM₂, hF0₂, hF₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂r⟩ : ∃ F', y₂.regs (gR C GramRealizeW.frontier) = F' := ⟨_, rfl⟩
  obtain ⟨PM, hPMr⟩ : ∃ p, y₂.regs (gR C GramRealizeW.resM) = p := ⟨_, rfl⟩
  obtain ⟨PMQ, hPMQr⟩ : ∃ p, y₂.regs (gR C GramRealizeW.resQ) = p := ⟨_, rfl⟩
  rw [hF₂r, hPMr] at hM₂
  rw [hF₂r, hPMQr] at hMQ₂
  rw [hF₂r] at hF0₂ hF₂
  rw [hPMr] at hfM₂
  have hfr₂ : ∀ q : Fin (C.r + 160), C.r + 144 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sR j q hq
  have k₂beta : y₂.regs (beta C) = radix w := by
    rw [hfr₂ _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
  have k₂half : y₂.regs (half C) = w / 2 := by
    rw [hfr₂ _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
  have k₂pg : y₂.regs (pg C) = PG := by
    rw [hfr₂ _ (le_refl _)]; subst hx₂; wram_simp [k₁pg]
  have k₂pb : y₂.regs (pb C) = PB := by
    rw [hfr₂ _ (by simp [pb])]; subst hx₂; wram_simp [k₁pb]
  have hmx₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hmx₁ a ha]
  wram_exec [hF₂r, hPMr, hPMQr, k₂beta, k₂half]
  refine WP.name fun x₃ hx₃ => ?_
  -- 3. the cited program of [MV13] on the realization
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hfC : Fits w (F₂ + citedExpPolyBound C.c B.length
      (intMatSize (gramRealize (gramOf G B)).M)) := hfits _ (by rw [hpa, hcb]; omega)
  have c₁ : x₃.regs (gC C C.beta) = radix w := by subst hx₃; wram_simp [k₂beta]
  have c₂ : x₃.regs (gC C C.half) = w / 2 := by subst hx₃; wram_simp [k₂half]
  have c₃ : x₃.regs (gC C C.frontier) = F₂ := by subst hx₃; wram_simp [hF₂r]
  have c₄ : IntMatTableAt w x₃.mem (x₃.regs (gC C C.pa)) (gramRealize (gramOf G B)).M F₂ := by
    have e : x₃.regs (gC C C.pa) = PM := by subst hx₃; wram_simp [hPMr]
    rw [em₃, e]; exact hM₂
  have hspec := C.exec_rename hinjC x₃ hw c₁ c₂ c₃ c₄ hfC
  unfold CitedRunIn at hspec
  wram_call hspec with y₃ ⟨hout₃, hF₃₁, hF₃₂, hm₃, -, hfr₃⟩
  obtain ⟨PV, hPVr⟩ : ∃ p, y₃.regs (gC C C.res) = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃r⟩ : ∃ F, y₃.regs (gC C C.frontier) = F := ⟨_, rfl⟩
  rw [hPVr, hF₃r] at hout₃
  rw [hF₃r] at hF₃₁ hF₃₂
  have hfr₃' : ∀ q : Fin (C.r + 160), C.r + 144 ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hfr₃ q fun j => sC j q hq
  have k₃beta : y₃.regs (beta C) = radix w := by
    rw [hfr₃' _ (by simp [beta])]; subst hx₃; wram_simp [k₂beta]
  have k₃half : y₃.regs (half C) = w / 2 := by
    rw [hfr₃' _ (by simp [half])]; subst hx₃; wram_simp [k₂half]
  have k₃pg : y₃.regs (pg C) = PG := by
    rw [hfr₃' _ (le_refl _)]; subst hx₃; wram_simp [k₂pg]
  have k₃pb : y₃.regs (pb C) = PB := by
    rw [hfr₃' _ (by simp [pb])]; subst hx₃; wram_simp [k₂pb]
  have k₃MQ : y₃.regs (pMQ C) = PMQ := by
    rw [hfr₃' _ (by simp [pMQ])]; subst hx₃; wram_simp [hPMQr]
  have hmx₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), em₃, hmx₂ a ha]
  have hMQ₃ : MatAt w y₃.mem PMQ ((gramRealize (gramOf G B)).M.map (Int.cast : ℤ → ℚ)) F₃ :=
    RatVec.matAt_mono (hMQ₂.mono_mem fun a ha => by rw [hm₃ a ha, em₃]) hF₃₁
  wram_exec [hPVr, hF₃r, k₃MQ, k₃beta, k₃half]
  refine WP.name fun x₄ hx₄ => ?_
  -- 4. the Gram table of the rows of the realization
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs (gG C RowGramW.beta) = radix w := by subst hx₄; wram_simp [k₃beta]
  have d₂ : x₄.regs (gG C RowGramW.half) = w / 2 := by subst hx₄; wram_simp [k₃half]
  have d₃ : x₄.regs (gG C RowGramW.frontier) = F₃ := by subst hx₄; wram_simp [hF₃r]
  have d₄ : x₄.regs (gG C RowGramW.pm) = PMQ := by subst hx₄; wram_simp [k₃MQ]
  wram_call (RowGramW.exec hw (x₄.comap (gG C)) (M := (gramRealize (gramOf G B)).M)
    (β := βV B.length n H) (ℓ := βV B.length n H) d₁ d₂ d₃
    (by show MatAt w x₄.mem (x₄.regs (gG C RowGramW.pm)) _ F₃; rw [d₄, em₄]; exact hMQ₃)
    hMb hMd (hfits _ (by rw [hpa, hcb]; omega)))
    renamed hinjG with y₄ ⟨⟨hres₄, hRG₄, hF₄, hm₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄r⟩ : ∃ F', y₄.regs (gG C RowGramW.frontier) = F' := ⟨_, rfl⟩
  rw [hF₄r] at hRG₄ hF₄
  have hres₄' : y₄.regs (gG C RowGramW.res) = F₃ := hres₄
  have hF₃F₄ : F₃ + 2 ≤ F₄ := by have := hRG₄.2.1; omega
  have hfr₄ : ∀ q : Fin (C.r + 160), C.r + 144 ≤ (q : ℕ) → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => sG j q hq
  have k₄beta : y₄.regs (beta C) = radix w := by
    rw [hfr₄ _ (by simp [beta])]; subst hx₄; wram_simp [k₃beta]
  have k₄half : y₄.regs (half C) = w / 2 := by
    rw [hfr₄ _ (by simp [half])]; subst hx₄; wram_simp [k₃half]
  have k₄pg : y₄.regs (pg C) = PG := by
    rw [hfr₄ _ (le_refl _)]; subst hx₄; wram_simp [k₃pg]
  have k₄pb : y₄.regs (pb C) = PB := by
    rw [hfr₄ _ (by simp [pb])]; subst hx₄; wram_simp [k₃pb]
  have k₄MQ : y₄.regs (pMQ C) = PMQ := by
    rw [hfr₄ _ (by simp [pMQ])]; subst hx₄; wram_simp [k₃MQ]
  have k₄V : y₄.regs (pV C) = PV := by
    rw [hfr₄ _ (by simp [pV])]; subst hx₄; wram_simp [hPVr]
  -- 5. the block of `1`
  have hF4a : Fits w (F₄ + 1) := hfits _ (by rw [hpa, hcb]; omega)
  have hF4b : Fits w (F₄ + 2) := hfits _ (by rw [hpa, hcb]; omega)
  wram_exec [hres₄', hF₄r, k₄V, k₄MQ, k₄pb, k₄beta, k₄half]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = Function.update (Function.update y₄.mem F₄ 1) (F₄ + 1) 1 := by
    subst hx₅; simp only [Data.write_mem, Data.set_mem]
  have hm₅ : ∀ a < F₄, x₅.mem a = y₄.mem a := fun a ha => by
    rw [em₅, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hone₅ : NatAt w x₅.mem F₄ 1 (F₄ + 2) := by
    refine ⟨NatAddBit.holds_one hw ?_ ?_, ?_⟩
    · rw [em₅, Function.update_of_ne (by omega), Function.update_self]
    · rw [em₅, Function.update_self]
    · unfold blockEnd; rw [NatAddBit.digitLen_one hw]
  have hm₅x : ∀ a < f, x₅.mem a = x.mem a := fun a ha => by
    rw [hm₅ a (by omega), hm₄ a (by omega), em₄, hmx₃ a ha]
  -- 6. the coefficients and the combinations
  have e₁ : x₅.regs (gL C RelLoopW.beta) = radix w := by subst hx₅; wram_simp [k₄beta]
  have e₂ : x₅.regs (gL C RelLoopW.half) = w / 2 := by subst hx₅; wram_simp [k₄half]
  have e₃ : x₅.regs (gL C RelLoopW.frontier) = F₄ + 2 := by subst hx₅; wram_simp [hF₄r]
  have e₄ : x₅.regs (gL C RelLoopW.pv) = PV := by subst hx₅; wram_simp [k₄V]
  have e₅ : x₅.regs (gL C RelLoopW.pq) = PMQ := by subst hx₅; wram_simp [k₄MQ]
  have e₆ : x₅.regs (gL C RelLoopW.pg) = F₃ := by subst hx₅; wram_simp [hres₄']
  have e₇ : x₅.regs (gL C RelLoopW.pb) = PB := by subst hx₅; wram_simp [k₄pb]
  have e₈ : x₅.regs (gL C RelLoopW.pOne) = F₄ := by subst hx₅; wram_simp [hF₄r]
  have hpv₅ : IntVecListAt w x₅.mem PV (O.run (gramRealize (gramOf G B)).M) (F₄ + 2) := by
    refine IntMatTableAt.mono (IntVecListAt.mono_mem hout₃ fun a ha => ?_) (by omega)
    rw [hm₅ a (by omega), hm₄ a ha, em₄]
  have hpq₅ : MatAt w x₅.mem PMQ ((gramRealize (gramOf G B)).M.map (Int.cast : ℤ → ℚ))
      (F₄ + 2) :=
    RatVec.matAt_mono (hMQ₃.mono_mem fun a ha => by rw [hm₅ a (by omega), hm₄ a ha, em₄])
      (by omega)
  have hpg₅ : RatTableAt w x₅.mem F₃ (rowGramTable (gramRealize (gramOf G B)).M) (F₄ + 2) :=
    (hRG₄.mono_mem fun a ha => hm₅ a ha).mono (by omega)
  have hpb₅ : VecListAt w x₅.mem PB B.get (F₄ + 2) :=
    Proj.vecListAt_mono (hpb.mono_mem fun a ha => hm₅x a ha) (by omega)
  wram_call (RelLoopW.exec hw (x₅.comap (gL C)) (B := B) (M := (gramRealize (gramOf G B)).M)
    (V := O.run (gramRealize (gramOf G B)).M) (b := bSB B.length n H) e₁ e₂ e₃
    (by show IntVecListAt w x₅.mem (x₅.regs (gL C RelLoopW.pv)) _ _; rw [e₄]; exact hpv₅)
    (by show MatAt w x₅.mem (x₅.regs (gL C RelLoopW.pq)) _ _; rw [e₅]; exact hpq₅)
    (by show RatTableAt w x₅.mem (x₅.regs (gL C RelLoopW.pg)) _ _; rw [e₆]; exact hpg₅)
    (by show VecListAt w x₅.mem (x₅.regs (gL C RelLoopW.pb)) _ _; rw [e₇]; exact hpb₅)
    (by show NatAt w x₅.mem (x₅.regs (gL C RelLoopW.pOne)) 1 _; rw [e₈]; exact hone₅)
    hMli hVrow hMb hMd hVb hVd hGb hRb hBb hBd hCb hCd (hfits _ (by rw [hpa, hcb]; omega)))
    renamed hinjL with y₆ ⟨⟨hres₆, hVL₆, hF₆, hm₆, -, -, -, -, -, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆r⟩ : ∃ F', y₆.regs (gL C RelLoopW.frontier) = F' := ⟨_, rfl⟩
  rw [hF₆r] at hVL₆ hF₆
  have hres₆' : y₆.regs (gL C RelLoopW.res) = F₄ + 2 := hres₆
  have hF₄F₆ : F₄ + 2 < F₆ := by have := hVL₆.1; omega
  have hfr₆ : ∀ q : Fin (C.r + 160), C.r + 144 ≤ (q : ℕ) → y₆.regs q = x₅.regs q :=
    fun q hq => hout₆ q fun j => sL j q hq
  have k₆beta : y₆.regs (beta C) = radix w := by
    rw [hfr₆ _ (by simp [beta])]; subst hx₅; wram_simp [k₄beta]
  have k₆half : y₆.regs (half C) = w / 2 := by
    rw [hfr₆ _ (by simp [half])]; subst hx₅; wram_simp [k₄half]
  have k₆pg : y₆.regs (pg C) = PG := by
    rw [hfr₆ _ (le_refl _)]; subst hx₅; wram_simp [k₄pg]
  have k₆pb : y₆.regs (pb C) = PB := by
    rw [hfr₆ _ (by simp [pb])]; subst hx₅; wram_simp [k₄pb]
  have hrel := funext (relVec_eq (O := O) G B (gramRealize (gramOf G B)).M)
  rw [hrel] at hVL₆
  wram_exec [hres₆', hF₆r]
  refine ⟨by unfold polyTime; omega, ?_, by wram_simp; omega,
    by wram_simp; rw [hpa, hcb]; omega, fun a ha => ?_, by wram_simp [k₆beta],
    by wram_simp [k₆half], by wram_simp [k₆pg], by wram_simp [k₆pb]⟩
  · wram_simp
    exact vecListAt_get (by rw [relevantF, List.length_map]) hVL₆
  · wram_simp
    rw [hm₆ a (by omega), hm₅x a ha]

/-- `RelevantW.exec` on renamed registers. -/
theorem exec_rename (C : VoronoiCode O) {rr w : ℕ} (g : Fin (C.r + 160) → Fin rr)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data rr) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B : List (Vec n)} {H f : ℕ} (hG : G.PosDef) (hB : LinearIndependent ℚ B.get)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hpg : MatAt w x.mem (x.regs (g (pg C))) G f)
    (hpb : VecListAt w x.mem (x.regs (g (pb C))) B.get f) (hfit : Fits w (f + alloc C G B H)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C G B H) ∧
      VecListAt w y.mem (y.regs (g (res C)))
        (relevantF O G B (gramRealize (gramOf G B)).M).get (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C G B H ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (pb C)) = x.regs (g (pb C)) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hG hB hGH hBH hbeta hhalf hf hpg hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RelevantW

end SingleExponentialLIP.WordRAM
