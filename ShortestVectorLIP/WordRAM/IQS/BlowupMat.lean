import ShortestVectorLIP.WordRAM.IQS.Data

/-!
# [IQS18] on the word RAM, VII: the blow-up matrix

The blow-up matrix `blowupMatrix B X = Σᵢ Bᵢ ⊗ Xᵢ ∈ ℬ^{D}` of a family `B` of `p` rational `m × n` matrices and
coefficients `X : Fin p → Matrix (Fin D) (Fin D) ℚ` is the matrix on which the [IQS18]-based shrunk-subspace oracle
(`Algorithm.iqsShrunkRun`) computes ranks and maximal minors (`mainRound`, `iqsWindowLoop`, `reduceCoeffs`). This
module writes it (`FMatAt`, the representation of the tables of the Bareiss finder). It proves no numbered lemma of the
paper.

## Layout

Rows `(a, j) : Fin m × Fin D` and columns `(b, k) : Fin n × Fin D` are enumerated lexicographically (`Layout.lean`):
row `r` is `(r / D, r % D)` and column `c` is `(c / D, c % D)`. The entry is the dot product
`Σᵢ Bᵢ[a, b] Xᵢ[j, k]` (`blowupMatrix_apply_dot`), of the vectors `(Bᵢ[a, b])ᵢ` and `(Xᵢ[j, k])ᵢ`.

## Programs (120 registers; `RatDot.program` in the bank `0, …, 89`)

* `BlowupMatW.gatherFam`: the vector `(Yᵢ[a, b])ᵢ` of the entries at one position of the matrices of a family `Y`
  (`RatFamAt`), at the frontier: its length cell and `p` pointers to the entries of `Y` (no number is copied);
  `11 p + 7` instructions, `p + 1` cells.
* `BlowupMatW.program`: the header `m D, n D` and `m D · n D` entry pointer cells at the frontier `f`, then for every
  entry `e` (row `e / (n D)`, column `e % (n D)`) the two gathered vectors, their dot product (`RatDot.program`) and
  its address in the entry pointer cell `f + 2 + e`.

## Costs

For entries of `B` and `X` with at most `β` bits and `ℓ` digits: one entry costs
`entryTime p β ℓ = RatDot.time p β ℓ + 22 p + 40` instructions and `entryAlloc p β ℓ = 2 p + 2 + RatDot.alloc p β ℓ`
cells; the program `time p m n D β ℓ = m D · n D (entryTime p β ℓ + 2) + 30` and
`alloc p m n D β ℓ = m D · n D (entryAlloc p β ℓ + 1) + m D + n D + 2` (an upper bound).

## Main results

* `blowupMatrix_apply_dot`, `fMatAt_blowupMatrix_iff`: the entries and the layout.
* `BlowupMatW.gatherFam_exec`, `BlowupMatW.exec`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-! ### The entries -/

section Entries

variable {p m n D : ℕ}

/-- **The entries of the blow-up matrix**: `(Σᵢ Bᵢ ⊗ Xᵢ)[(a, j), (b, k)] = Σᵢ Bᵢ[a, b] Xᵢ[j, k]`. -/
theorem blowupMatrix_apply_dot (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (X : Fin p → Matrix (Fin D) (Fin D) ℚ)
    (a : Fin m) (j : Fin D) (b : Fin n) (k : Fin D) :
    blowupMatrix B X (a, j) (b, k) = (fun i => B i a b) ⬝ᵥ (fun i => X i j k) := by
  simp only [blowupMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, dotProduct]

/-- `r / D < m` for `r < m D`. -/
theorem div_lt_of_lt_mul' {r m D : ℕ} (h : r < m * D) : r / D < m := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  exact (Nat.div_lt_iff_lt_mul hD).2 h

/-- `r % D < D` for `r < m D`. -/
theorem mod_lt_of_lt_mul' {r m D : ℕ} (h : r < m * D) : r % D < D := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  exact Nat.mod_lt _ hD

/-- The blow-up matrix with rows and columns flattened to `Fin (m D)` and `Fin (n D)`: entry `(r, c)` is the entry
`((r / D, r % D), (c / D, c % D))`. -/
def blowFlat (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (X : Fin p → Matrix (Fin D) (Fin D) ℚ) :
    Matrix (Fin (m * D)) (Fin (n * D)) ℚ :=
  fun r c => blowupMatrix B X (⟨r / D, div_lt_of_lt_mul' r.2⟩, ⟨r % D, mod_lt_of_lt_mul' r.2⟩)
    (⟨c / D, div_lt_of_lt_mul' c.2⟩, ⟨c % D, mod_lt_of_lt_mul' c.2⟩)

/-- **The layout of the blow-up matrix**: `FMatAt (blowupMatrix B X)` is the flattened matrix `blowFlat B X`. -/
theorem fMatAt_blowupMatrix_iff {w : ℕ} {mem : ℕ → ℕ} {q f : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (X : Fin p → Matrix (Fin D) (Fin D) ℚ) :
    FMatAt w mem q (blowupMatrix B X) f ↔ MatAt w mem q (blowFlat B X) f :=
  matAt_congr_dims (finEnum_card_fin_prod m D) (finEnum_card_fin_prod n D) fun r c => by
    obtain ⟨r₁, r₂⟩ := finEnum_equiv_symm_fin_prod_val (n := m) (d := D) r
    obtain ⟨c₁, c₂⟩ := finEnum_equiv_symm_fin_prod_val (n := n) (d := D) c
    simp only [Matrix.submatrix_apply, blowFlat]
    congr 1
    · exact Prod.ext (Fin.ext r₁) (Fin.ext r₂)
    · exact Prod.ext (Fin.ext c₁) (Fin.ext c₂)

end Entries

namespace BlowupMatW

/-! ### Registers -/

/-- The first vector of `RatDot.program` (bank register `RatDot.pa`). -/
abbrev dPa : Fin 120 := 77
/-- The second vector of `RatDot.program` (bank register `RatDot.pb`). -/
abbrev dPb : Fin 120 := 78
/-- The radix of `RatDot.program` (bank register `RatDot.beta`). -/
abbrev dBeta : Fin 120 := 80
/-- The half width of `RatDot.program` (bank register `RatDot.half`). -/
abbrev dHalf : Fin 120 := 81
/-- The frontier of `RatDot.program` (bank register `RatDot.frontier`). -/
abbrev dFrontier : Fin 120 := 82
/-- The result of `RatDot.program` (bank register `RatDot.res`). -/
abbrev dRes : Fin 120 := 83
/-- Input: the family `B` (preserved). -/
abbrev pB : Fin 120 := 90
/-- Input: the coefficients `X` (preserved). -/
abbrev pX : Fin 120 := 91
/-- The radix (preserved). -/
abbrev beta : Fin 120 := 92
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 120 := 93
/-- The frontier. -/
abbrev frontier : Fin 120 := 94
/-- Output: the matrix, at the initial frontier. -/
abbrev res : Fin 120 := 95
/-- Constant one. -/
abbrev one : Fin 120 := 96
/-- Constant two. -/
abbrev two : Fin 120 := 97
/-- Constant three. -/
abbrev three : Fin 120 := 98
/-- The number `p` of matrices. -/
abbrev np : Fin 120 := 99
/-- The number `n` of columns of `B`. -/
abbrev nb : Fin 120 := 100
/-- The size `D` of the coefficients. -/
abbrev dd : Fin 120 := 101
/-- `n D`. -/
abbrev nL : Fin 120 := 102
/-- The number `m D · n D` of entries. -/
abbrev cnt : Fin 120 := 103
/-- The entry index `e`. -/
abbrev idx : Fin 120 := 104
/-- The entry pointer cells, at `f + 2`. -/
abbrev base : Fin 120 := 105
/-- Gather: the family. -/
abbrev pf : Fin 120 := 106
/-- Gather: the offset `a n' + b + 2` of the entry in the matrices of the family. -/
abbrev off : Fin 120 := 107
/-- Gather: the address of the gathered vector. -/
abbrev col : Fin 120 := 108
/-- Gather: the index `i`. -/
abbrev jdx : Fin 120 := 109
/-- The first gathered vector. -/
abbrev cu : Fin 120 := 110
/-- The row `e / (n D)`. -/
abbrev rr : Fin 120 := 111
/-- The column `e % (n D)`. -/
abbrev cc : Fin 120 := 112
/-- Scratch. -/
abbrev ta : Fin 120 := 113
/-- Scratch. -/
abbrev tb : Fin 120 := 114
/-- Scratch. -/
abbrev t : Fin 120 := 115
/-- Scratch. -/
abbrev s : Fin 120 := 116
/-- `m D`. -/
abbrev nK : Fin 120 := 117
/-- The number `m` of rows of `B`. -/
abbrev nm : Fin 120 := 118

/-! ### Gathering the entries at one position of a family -/

/-- Gather one pointer: the pointer of `Yᵢ[a, b]` (the cell `off` of the matrix `i`) goes into the cell
`col + 1 + i`. -/
def gatherBody : Code .standard 120 := ram[
  t ← pf + three; t ← t + jdx; t ← *t; t ← t + off; t ← *t;
  s ← col + one; s ← s + jdx; *s ← t; jdx ← jdx + one ]

/-- The vector `(Yᵢ[a, b])ᵢ` at the frontier: its length cell, then `gatherBody` for `i = 0, …, p - 1`. -/
def gatherFam : Code .standard 120 := ram[
  col ← frontier; *col ← np; t ← np + one; frontier ← frontier + t; jdx ← #0;
  while jdx < np do [ ⟪gatherBody⟫ ] ]

/-- The invariant of the gathering loop after `j` rounds, for the data `y₀` at its start and the pointers `ptr` to
gather into the cells after `C`. -/
def GInv (y₀ : Data 120) (C : ℕ) (ptr : ℕ → ℕ) (j : ℕ) (y : Data 120) : Prop :=
  (∀ r : Fin 120, 90 ≤ r.val → r ≠ t → r ≠ s → r ≠ jdx → y.regs r = y₀.regs r) ∧
    (∀ j' < j, y.mem (C + 1 + j') = ptr j') ∧ (∀ a, ¬(C + 1 ≤ a ∧ a < C + 1 + j) → y.mem a = y₀.mem a)

/-- **Gathering one pointer.** -/
theorem gatherBody_exec {w : ℕ} (y₀ : Data 120) {m₀ : ℕ → ℕ} {PF O C p f : ℕ}
    (hpf : y₀.regs pf = PF) (hoff : y₀.regs off = O) (hthree : y₀.regs three = 3) (hone : y₀.regs one = 1)
    (hcol : y₀.regs col = C) (hm₀ : ∀ a < f, y₀.mem a = m₀ a) (hfC : f ≤ C)
    (hadr : ∀ j < p, PF + 3 + j < f ∧ m₀ (PF + 3 + j) + O < f) (hfit : Fits w (C + 1 + p)) (y : Data 120)
    (hy : GInv y₀ C (fun j => m₀ (m₀ (PF + 3 + j) + O)) (y.regs jdx) y) (hlt : y.regs jdx < p) :
    ∃ z, ExecWithin w gatherBody y z 9 ∧ GInv y₀ C (fun j => m₀ (m₀ (PF + 3 + j) + O)) (y.regs jdx + 1) z ∧
      z.regs jdx = y.regs jdx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jdx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  obtain ⟨ha₁, ha₂⟩ := hadr j hlt
  have r_pf : y.regs pf = PF := by rw [hregs pf (by decide) (by decide) (by decide) (by decide), hpf]
  have r_off : y.regs off = O := by rw [hregs off (by decide) (by decide) (by decide) (by decide), hoff]
  have r_three : y.regs three = 3 := by
    rw [hregs three (by decide) (by decide) (by decide) (by decide), hthree]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide), hone]
  have r_col : y.regs col = C := by rw [hregs col (by decide) (by decide) (by decide) (by decide), hcol]
  have c₁ : y.mem (PF + 3 + j) = m₀ (PF + 3 + j) := by rw [hrest _ (by omega), hm₀ _ ha₁]
  have c₂ : y.mem (m₀ (PF + 3 + j) + O) = m₀ (m₀ (PF + 3 + j) + O) := by rw [hrest _ (by omega), hm₀ _ ha₂]
  have hf₁ : Fits w f := hfit.of_le (by omega)
  have hf₂ : Fits w (PF + 3) := hf₁.of_le (by omega)
  have hf₃ : Fits w (PF + 3 + j) := hf₁.of_le (by omega)
  have hf₄ : Fits w (m₀ (PF + 3 + j) + O) := hf₁.of_le (by omega)
  have hf₅ : Fits w (C + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (C + 1 + j) := hfit.of_le (by omega)
  have hf₇ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun j => m₀ (m₀ (PF + 3 + j) + O)) hpre hrest rfl
  unfold gatherBody
  wram_exec [r_pf, r_three, hj, c₁, r_off, c₂, r_col, r_one]
  refine ⟨⟨fun r hr h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs r hr h₁ h₂ h₃

/-- **The gathered vector.** For a family `Y` of `p` rational `m' × n'` matrices at `PF` (`RatFamAt`) below `f ≤ F`,
the frontier `F`, `p` in `np` and the offset `a n' + b + 2` of a position `(a, b)` in `off`, `gatherFam` writes the
vector `(Yᵢ[a, b])ᵢ` at `F` (`VecAt`, whose entries are those of `Y`) and advances the frontier to `F + (p + 1)`,
within `11 p + 7` instructions. Memory below `F` and the registers `≥ 90` other than `col`, `t`, `s`, the frontier and
`jdx` are unchanged. -/
theorem gatherFam_exec {w : ℕ} (y : Data 120) {PF F f p m' n' : ℕ} {Y : Fin p → Matrix (Fin m') (Fin n') ℚ}
    (a : Fin m') (b : Fin n') (hY : RatFamAt w y.mem PF Y f) (hfF : f ≤ F) (r_pf : y.regs pf = PF)
    (r_off : y.regs off = (a : ℕ) * n' + b + 2) (r_three : y.regs three = 3) (r_one : y.regs one = 1)
    (r_np : y.regs np = p) (r_fr : y.regs frontier = F) (hfit : Fits w (F + (p + 1))) :
    ∃ z, ExecWithin w gatherFam y z (11 * p + 7) ∧ z.regs col = F ∧ z.regs frontier = F + (p + 1) ∧
      VecAt w z.mem F (fun i => Y i a b) (F + (p + 1)) ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ r : Fin 120, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ s → r ≠ frontier → r ≠ jdx → z.regs r = y.regs r := by
  have hp1 : Fits w (p + 1) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold gatherFam
  wram_exec [r_fr, r_np, r_one]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀jdx : y₀.regs jdx = 0 := by subst hy₀; wram_simp
  have y₀col : y₀.regs col = F := by subst hy₀; wram_simp
  have y₀fr : y₀.regs frontier = F + (p + 1) := by subst hy₀; wram_simp
  have y₀F : y₀.mem F = p := by subst hy₀; wram_simp
  have y₀m : ∀ c, c ≠ F → y₀.mem c = y.mem c := by intro c hc; subst hy₀; wram_simp
  have y₀r : ∀ r : Fin 120, 90 ≤ r.val → r ≠ col → r ≠ t → r ≠ frontier → r ≠ jdx →
      y₀.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄; subst hy₀; wram_simp
  have y₀pf : y₀.regs pf = PF := by rw [y₀r pf (by decide) (by decide) (by decide) (by decide) (by decide), r_pf]
  have y₀off : y₀.regs off = (a : ℕ) * n' + b + 2 := by
    rw [y₀r off (by decide) (by decide) (by decide) (by decide) (by decide), r_off]
  have y₀three : y₀.regs three = 3 := by
    rw [y₀r three (by decide) (by decide) (by decide) (by decide) (by decide), r_three]
  have y₀one : y₀.regs one = 1 := by
    rw [y₀r one (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have y₀np : y₀.regs np = p := by rw [y₀r np (by decide) (by decide) (by decide) (by decide) (by decide), r_np]
  have hm₀ : ∀ c < f, y₀.mem c = y.mem c := fun c hc => y₀m c (by omega)
  have hadr : ∀ j < p, PF + 3 + j < f ∧ y.mem (PF + 3 + j) + ((a : ℕ) * n' + b + 2) < f := by
    intro j hj
    have hM := (hY.matAt ⟨j, hj⟩).1
    have hidx := idx_lt a.2 b.2
    exact ⟨by have := hY.1; omega, by simp only at hM; omega⟩
  have hQ₀ : GInv y₀ F (fun j => y.mem (y.mem (PF + 3 + j) + ((a : ℕ) * n' + b + 2))) (y₀.regs jdx) y₀ :=
    ⟨fun r _ _ _ _ => rfl, fun j hj => by rw [y₀jdx] at hj; omega, fun c _ => rfl⟩
  obtain ⟨y₁, hrun₁, ⟨q_regs, q_pre, q_out⟩, -⟩ := ExecWithin.loop_count (index := jdx)
    (limit := np) (N := p) (body := gatherBody)
    (GInv y₀ F (fun j => y.mem (y.mem (PF + 3 + j) + ((a : ℕ) * n' + b + 2))))
    (fun z hz => by rw [hz.1 np (by decide) (by decide) (by decide) (by decide), y₀np])
    (gatherBody_exec y₀ y₀pf y₀off y₀three y₀one y₀col hm₀ hfF hadr (hfit.of_le (by omega)))
    (by omega) hQ₀
  rw [y₀jdx, Nat.sub_zero] at hrun₁
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [q_out c (by omega), y₀m c (by omega)]
  refine WP.of_execWithin hrun₁ ⟨by omega, ?_, ?_, ?_, hm₁, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · rw [q_regs col (by decide) (by decide) (by decide) (by decide), y₀col]
  · rw [q_regs frontier (by decide) (by decide) (by decide) (by decide), y₀fr]
  · refine ⟨by omega, by rw [q_out F (by omega), y₀F], fun j => ?_⟩
    rw [q_pre j j.2]
    beta_reduce
    have hM := hY.matAt j
    have e : y.mem (PF + 3 + j) + ((a : ℕ) * n' + b + 2) = y.mem (PF + 3 + j) + 2 + (a * n' + b) := by omega
    rw [e]
    exact (hM.2.2.2 a b).mono_mem (fun c hc => hm₁ c (by omega)) |>.mono (by omega)
  · rw [q_regs r hr h₂ h₃ h₅, y₀r r hr h₁ h₂ h₄ h₅]

/-! ### One entry -/

/-- One entry `e`: row `r = e / (n D)` and column `c = e % (n D)`, the vectors `(Bᵢ[r / D, c / D])ᵢ` and
`(Xᵢ[r % D, c % D])ᵢ` (`gatherFam`), their dot product (`RatDot.program`), and its address in the entry pointer cell
`f + 2 + e`. -/
def entryBody : Code .standard 120 := ram[
  rr ← idx / nL; cc ← idx % nL; ta ← rr / dd; tb ← cc / dd;
  pf ← pB; off ← ta * nb; off ← off + tb; off ← off + two;
  ⟪gatherFam⟫;
  cu ← col; ta ← rr % dd; tb ← cc % dd;
  pf ← pX; off ← ta * dd; off ← off + tb; off ← off + two;
  ⟪gatherFam⟫;
  dPa ← cu; dPb ← col; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪RatDot.program.rename (natBank (by norm_num))⟫;
  t ← dRes; s ← base + idx; *s ← t; frontier ← dFrontier; idx ← idx + one ]

/-- The instruction bound of one entry, for entries of `B` and `X` of at most `β` bits and `ℓ` digits. -/
def entryTime (p β ℓ : ℕ) : ℕ := RatDot.time p β ℓ + 22 * p + 40

/-- The cells allocated by one entry: the two gathered vectors and a dot product. -/
def entryAlloc (p β ℓ : ℕ) : ℕ := 2 * p + 2 + RatDot.alloc p β ℓ

/-- The number `m D · n D` of entries. -/
def ents (m n D : ℕ) : ℕ := m * D * (n * D)

/-- The invariant of the loop over the entries after `e` rounds, for the initial data `x`, the initial frontier `f`
and the cells `A` allocated by an entry: the registers, the header, the entries `(r, c)` with `r (n D) + c < e` (each
at or above `f + 2 + m D · n D`, with its two pointers above it), the frontier and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 120) {p m n D : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (f A e : ℕ) (y : Data 120) : Prop :=
  y.regs pB = x.regs pB ∧ y.regs pX = x.regs pX ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs np = p ∧ y.regs nb = n ∧
    y.regs dd = D ∧ y.regs nL = n * D ∧ y.regs cnt = ents m n D ∧ y.regs base = f + 2 ∧
    f + 2 + ents m n D ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + ents m n D + e * A ∧
    y.mem f = m * D ∧ y.mem (f + 1) = n * D ∧
    (∀ (r : Fin (m * D)) (c : Fin (n * D)), (r : ℕ) * (n * D) + c < e →
      f + 2 + ents m n D ≤ y.mem (f + 2 + (r * (n * D) + c)) ∧
      y.mem (f + 2 + (r * (n * D) + c)) + 2 ≤ y.mem (y.mem (f + 2 + (r * (n * D) + c))) ∧
      y.mem (f + 2 + (r * (n * D) + c)) + 2 ≤ y.mem (y.mem (f + 2 + (r * (n * D) + c)) + 1) ∧
      RatAt w y.mem (y.mem (f + 2 + (r * (n * D) + c))) (blowFlat B X r c) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- `(a L + j) / L = a` and `(a L + j) % L = j` for `j < L`. -/
theorem rowMajor_div_mod_bm {a j L : ℕ} (hj : j < L) : (a * L + j) / L = a ∧ (a * L + j) % L = j :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < L), Nat.div_eq_of_lt hj, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩

/-- A write below a rational whose two pointers point at or above it keeps it valid
(`RatVec.ratAt_update_of_lt`). -/
theorem ratAt_update_of_lt' {w : ℕ} {mem : ℕ → ℕ} {p f a v : ℕ} {q : ℚ} (h : RatAt w mem p q f)
    (h₀ : p ≤ mem p) (h₁ : p ≤ mem (p + 1)) (ha : a < p) : RatAt w (Function.update mem a v) p q f :=
  RatVec.ratAt_update_of_lt h h₀ h₁ ha

/-- Two registers with values on either side of `c` differ. -/
theorem fin_ne_of_lt' {k c : ℕ} {j i : Fin k} (hj : c ≤ j.val) (hi : i.val < c) : j ≠ i :=
  fun h => by rw [h] at hj; omega

set_option maxHeartbeats 2000000 in
/-- **One entry.** -/
theorem entryBody_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {p m n D : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {f β ℓ : ℕ}
    (hB : RatFamAt w x.mem (x.regs pB) B f) (hX : RatFamAt w x.mem (x.regs pX) X f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ β) (hBd : ∀ i a b, ratDigits w (B i a b) ≤ ℓ)
    (hXb : ∀ i a b, ratBits (X i a b) ≤ β) (hXd : ∀ i a b, ratDigits w (X i a b) ≤ ℓ)
    (hfit : Fits w (f + 2 + ents m n D + ents m n D * entryAlloc p β ℓ)) (y : Data 120)
    (hy : Inv w x B X f (entryAlloc p β ℓ) (y.regs idx) y) (hlt : y.regs idx < ents m n D) :
    ∃ z, ExecWithin w entryBody y z (entryTime p β ℓ) ∧
      Inv w x B X f (entryAlloc p β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pB, g_pX, g_beta, g_half, g_res, g_one, g_two, g_three, g_np, g_nb, g_dd, g_nL, g_cnt, g_base,
    hF0, hF, hk0, hk1, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨KL, hKL⟩ : ∃ v, ents m n D = v := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ v, entryAlloc p β ℓ = v := ⟨_, rfl⟩
  obtain ⟨RA, hRA⟩ : ∃ v, RatDot.alloc p β ℓ = v := ⟨_, rfl⟩
  have hKLdef : m * D * (n * D) = KL := hKL
  have hal : A = 2 * p + 2 + RA := by rw [← hA, ← hRA]; rfl
  rw [hKL, hA] at hfit
  rw [hKL] at hlt hF0 g_cnt hent
  rw [hKL, hA] at hF
  obtain ⟨PB, hPB⟩ : ∃ q, x.regs pB = q := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ q, x.regs pX = q := ⟨_, rfl⟩
  rw [hPB] at hB g_pB
  rw [hPX] at hX g_pX
  -- the row and the column
  have hnD : 0 < n * D := by
    rcases Nat.eq_zero_or_pos (n * D) with h0 | h0
    · rw [← hKLdef, h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hD : 0 < D := Nat.pos_of_mul_pos_left hnD
  obtain ⟨r, hr⟩ : ∃ r, e / (n * D) = r := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, e % (n * D) = c := ⟨_, rfl⟩
  have hrK : r < m * D := hr ▸ (Nat.div_lt_iff_lt_mul hnD).2 (by rw [hKLdef]; exact hlt)
  have hcL : c < n * D := hc ▸ Nat.mod_lt _ hnD
  have hrc : e = r * (n * D) + c := by rw [← hr, ← hc, Nat.mul_comm]; exact (Nat.div_add_mod e (n * D)).symm
  have hra : r / D < m := div_lt_of_lt_mul' hrK
  have hcb : c / D < n := div_lt_of_lt_mul' hcL
  have hrj : r % D < D := Nat.mod_lt _ hD
  have hck : c % D < D := Nat.mod_lt _ hD
  -- sizes
  have heA : (e + 1) * A ≤ KL * A := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * A = e * A + A := Nat.succ_mul _ _
  have hdivs : r ≤ e ∧ c ≤ e ∧ r / D ≤ r ∧ c / D ≤ c ∧ r % D ≤ r ∧ c % D ≤ c :=
    ⟨hr ▸ Nat.div_le_self _ _, hc ▸ Nat.mod_le _ _, Nat.div_le_self _ _, Nat.div_le_self _ _, Nat.mod_le _ _,
      Nat.mod_le _ _⟩
  have hidx₁ := idx_lt hra hcb
  have hidx₂ := idx_lt hrj hck
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.zero_mul] at hrK; omega
    · exact h0
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.zero_mul] at hcL; omega
    · exact h0
  have hmn : m * n ≤ KL := hKLdef ▸ Nat.mul_le_mul (Nat.le_mul_of_pos_right m hD) (Nat.le_mul_of_pos_right n hD)
  have hDD : D * D ≤ KL :=
    hKLdef ▸ Nat.mul_le_mul (Nat.le_mul_of_pos_left D hmpos) (Nat.le_mul_of_pos_left D hnpos)
  have hFA : F + A ≤ f + 2 + KL + KL * A := by omega
  have hFfit : Fits w (F + 2 * (p + 1) + RatDot.alloc p β ℓ) := hfit.of_le (by rw [hRA]; omega)
  have hf₁ : Fits w r := hfit.of_le (by omega)
  have hf₂ : Fits w c := hfit.of_le (by omega)
  have hf₃ : Fits w (r / D) := hfit.of_le (by omega)
  have hf₄ : Fits w (c / D) := hfit.of_le (by omega)
  have hf₅ : Fits w (r / D * n) :=
    hfit.of_le (le_trans (Nat.le_add_right _ _) (le_trans hidx₁.le (le_trans hmn (by omega))))
  have hf₆ : Fits w (r / D * n + c / D) := hfit.of_le (by omega)
  have hf₇ : Fits w (r / D * n + c / D + 2) := hfit.of_le (by omega)
  have hf₈ : Fits w (r % D) := hfit.of_le (by omega)
  have hf₉ : Fits w (c % D) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (r % D * D) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (r % D * D + c % D) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (r % D * D + c % D + 2) := hfit.of_le (by omega)
  have hrr : e / (n * D) = r := hr
  have hcc : e % (n * D) = c := hc
  unfold entryBody
  wram_exec [he, g_nL, g_dd, g_pB, g_nb, g_two, hrr, hcc]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs pf = PB := by subst hx₁; wram_simp
  have e₂ : x₁.regs off = (⟨r / D, hra⟩ : Fin m) * n + (⟨c / D, hcb⟩ : Fin n) + 2 := by subst hx₁; wram_simp
  have e₃ : x₁.regs rr = r := by subst hx₁; wram_simp
  have e₄ : x₁.regs cc = c := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 120, 90 ≤ q.val → q ≠ rr → q ≠ cc → q ≠ ta → q ≠ tb → q ≠ pf → q ≠ off →
      x₁.regs q = y.regs q := by
    intro q _ h₁ h₂ h₃ h₄ h₅ h₆; subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by
    rw [g₁ three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_three]
  have x₁one : x₁.regs one = 1 := by
    rw [g₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have x₁np : x₁.regs np = p := by
    rw [g₁ np (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_np]
  have x₁fr : x₁.regs frontier = F := by
    rw [g₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hFr]
  have hB₁ : RatFamAt w x₁.mem PB B f := by rw [em₁]; exact hB.mono_mem hmem
  wram_call (gatherFam_exec x₁ (Y := B) ⟨r / D, hra⟩ ⟨c / D, hcb⟩ hB₁ (by omega) e₁ e₂ x₁three x₁one x₁np x₁fr
    (hFfit.of_le (by omega))) with y₁ ⟨k₁, k₂, hU, hm₁, k₅⟩
  have y₁r : ∀ q : Fin 120, 90 ≤ q.val → q ≠ col → q ≠ t → q ≠ s → q ≠ frontier → q ≠ jdx → q ≠ rr →
      q ≠ cc → q ≠ ta → q ≠ tb → q ≠ pf → q ≠ off → y₁.regs q = y.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => by rw [k₅ q hq h₁ h₂ h₃ h₄ h₅, g₁ q hq h₆ h₇ h₈ h₉ h₁₀ h₁₁]
  have y₁rr : y₁.regs rr = r := by
    rw [k₅ rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e₃]
  have y₁cc : y₁.regs cc = c := by
    rw [k₅ cc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e₄]
  have y₁dd : y₁.regs dd = D := by
    rw [y₁r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_dd]
  have y₁pX : y₁.regs pX = PX := by
    rw [y₁r pX (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_pX]
  have y₁two : y₁.regs two = 2 := by
    rw [y₁r two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g_two]
  wram_exec [k₁, y₁rr, y₁cc, y₁dd, y₁pX, y₁two]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs pf = PX := by subst hx₂; wram_simp [y₁pX]
  have f₂ : x₂.regs off = (⟨r % D, hrj⟩ : Fin D) * D + (⟨c % D, hck⟩ : Fin D) + 2 := by
    subst hx₂; wram_simp [y₁rr, y₁cc, y₁dd, y₁two]
  have f₃ : x₂.regs cu = F := by subst hx₂; wram_simp [k₁]
  have g₂ : ∀ q : Fin 120, 90 ≤ q.val → q ≠ cu → q ≠ ta → q ≠ tb → q ≠ pf → q ≠ off → x₂.regs q = y₁.regs q := by
    intro q _ h₁ h₂ h₃ h₄ h₅; subst hx₂; wram_simp
  have x₂three : x₂.regs three = 3 := by
    rw [g₂ three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₅ three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁three]
  have x₂one : x₂.regs one = 1 := by
    rw [g₂ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₅ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁one]
  have x₂np : x₂.regs np = p := by
    rw [g₂ np (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k₅ np (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁np]
  have x₂fr : x₂.regs frontier = F + (p + 1) := by
    rw [g₂ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₂]
  have hX₂ : RatFamAt w x₂.mem PX X f := by
    rw [em₂]; exact hX.mono_mem fun a ha => by rw [hm₁ a (by omega), em₁, hmem a ha]
  wram_call (gatherFam_exec x₂ (Y := X) ⟨r % D, hrj⟩ ⟨c % D, hck⟩ hX₂ (by omega) f₁ f₂ x₂three x₂one x₂np x₂fr
    (hFfit.of_le (by omega))) with y₂ ⟨l₁, l₂, hV, hm₂, l₅⟩
  have y₂r : ∀ q : Fin 120, 90 ≤ q.val → q ≠ col → q ≠ t → q ≠ s → q ≠ frontier → q ≠ jdx → q ≠ cu →
      q ≠ ta → q ≠ tb → q ≠ pf → q ≠ off → y₂.regs q = y₁.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => by rw [l₅ q hq h₁ h₂ h₃ h₄ h₅, g₂ q hq h₆ h₇ h₈ h₉ h₁₀]
  have y₂cu : y₂.regs cu = F := by
    rw [l₅ cu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), f₃]
  have y₂beta : y₂.regs beta = radix w := by
    rw [y₂r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), y₁r beta (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [y₂r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), y₁r half (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_half]
  wram_exec [y₂cu, l₁, y₂beta, y₂half, l₂]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have d₁ : x₃.regs dPa = F := by subst hx₃; wram_simp [y₂cu]
  have d₂ : x₃.regs dPb = F + (p + 1) := by subst hx₃; wram_simp [l₁]
  have d₃ : x₃.regs dBeta = radix w := by subst hx₃; wram_simp [y₂beta]
  have d₄ : x₃.regs dHalf = w / 2 := by subst hx₃; wram_simp [y₂half]
  have d₅ : x₃.regs dFrontier = F + (p + 1) + (p + 1) := by subst hx₃; wram_simp [l₂]
  have g₃ : ∀ q : Fin 120, 90 ≤ q.val → x₃.regs q = y₂.regs q := by
    intro q hq
    have n₁ : q ≠ dPa := fin_ne_of_lt' hq (by decide)
    have n₂ : q ≠ dPb := fin_ne_of_lt' hq (by decide)
    have n₃ : q ≠ dBeta := fin_ne_of_lt' hq (by decide)
    have n₄ : q ≠ dHalf := fin_ne_of_lt' hq (by decide)
    have n₅ : q ≠ dFrontier := fin_ne_of_lt' hq (by decide)
    subst hx₃; wram_simp
  have hU₃ : VecAt w x₃.mem F (fun i => B i ⟨r / D, hra⟩ ⟨c / D, hcb⟩) (F + (p + 1) + (p + 1)) := by
    rw [em₃]
    exact (hU.mono_mem fun a ha => by rw [hm₂ a ha, em₂]).mono (by omega)
  have hV₃ : VecAt w x₃.mem (F + (p + 1)) (fun i => X i ⟨r % D, hrj⟩ ⟨c % D, hck⟩) (F + (p + 1) + (p + 1)) := by
    rw [em₃]; exact hV
  wram_call (RatDot.exec hw (x₃.comap (natBank (k := 90) (n := 120) (by norm_num)))
    (u := fun i => B i ⟨r / D, hra⟩ ⟨c / D, hcb⟩) (v := fun i => X i ⟨r % D, hrj⟩ ⟨c % D, hck⟩)
    (f := F + (p + 1) + (p + 1)) (β := β) (ℓ := ℓ) d₃ d₄ d₅
    (by show VecAt w x₃.mem (x₃.regs dPa) _ _; rw [d₁]; exact hU₃)
    (by show VecAt w x₃.mem (x₃.regs dPb) _ _; rw [d₂]; exact hV₃)
    (fun i => hBb _ _ _) (fun i => hBd _ _ _) (fun i => hXb _ _ _) (fun i => hXd _ _ _)
    (hFfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hR₃, hp₃, hq₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  have hres₃' : y₃.regs dRes = F + (p + 1) + (p + 1) := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs dFrontier = F' := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, blowFlat B X ⟨r, hrK⟩ ⟨c, hcL⟩ = v := ⟨_, rfl⟩
  have hR₃' : RatAt w y₃.mem (F + (p + 1) + (p + 1)) v F₃ := by
    rw [← hv, show blowFlat B X ⟨r, hrK⟩ ⟨c, hcL⟩ = _ from blowupMatrix_apply_dot B X _ _ _ _]
    exact hF₃ ▸ hR₃
  clear hR₃
  have hhi₃' : F₃ ≤ F + (p + 1) + (p + 1) + RA := by rw [← hRA]; exact hF₃ ▸ hhi₃
  have hFF₃ : F + (p + 1) + (p + 1) + 1 < F₃ := hR₃'.1
  have k₃ : ∀ q : Fin 120, 90 ≤ q.val → y₃.regs q = y₂.regs q :=
    fun q hq => by rw [hout₃ q (natBank_ne _ hq), g₃ q hq]
  have kz : ∀ q : Fin 120, 90 ≤ q.val → q ≠ col → q ≠ t → q ≠ s → q ≠ frontier → q ≠ jdx → q ≠ cu →
      q ≠ ta → q ≠ tb → q ≠ pf → q ≠ off → q ≠ rr → q ≠ cc → y₃.regs q = y.regs q :=
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
      rw [k₃ q hq, y₂r q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀, y₁r q hq h₁ h₂ h₃ h₄ h₅ h₁₁ h₁₂ h₇ h₈ h₉ h₁₀]
  have y₃base : y₃.regs base = f + 2 := by
    rw [kz base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_base]
  have y₃one : y₃.regs one = 1 := by
    rw [kz one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have y₃idx : y₃.regs idx = e := by
    rw [kz idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), he]
  have hle₁ : F ≤ F + (p + 1) + (p + 1) := by rw [Nat.add_assoc]; exact Nat.le_add_right _ _
  have hle₂ : F ≤ F + (p + 1) := Nat.le_add_right _ _
  have hm₃ : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hmem₃ a (lt_of_lt_of_le ha hle₁), em₃, hm₂ a (lt_of_lt_of_le ha hle₂), em₂, hm₁ a ha, em₁]
  have hfo : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hfo1 : Fits w (e + 1) := hfit.of_le (by omega)
  have y₃reg : ∀ q : Fin 120, 90 ≤ q.val → q ∉ [col, t, s, frontier, jdx, cu, ta, tb, pf, off, rr, cc] →
      y₃.regs q = y.regs q := by
    intro q hq hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := hc
    exact kz q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  have het : entryTime p β ℓ = RatDot.time p β ℓ + 22 * p + 40 := rfl
  clear hres₃ hhi₃ hmem₃ hout₃ hU hV hU₃ hV₃ hB₁ hX₂ hB hX k₃ kz g₃ y₂r y₁r g₂ g₁ k₅ l₅ d₁ d₂ d₃ d₄ d₅ f₁ f₂ f₃
    e₁ e₂ e₃ e₄ em₁ em₂ em₃ hm₁ hm₂ hFfit hf₁ hf₂ hf₃ hf₄ hf₅ hf₆ hf₇ hf₈ hf₉ hf₁₀ hf₁₁ hf₁₂
  wram_exec [hres₃', y₃base, y₃idx, hF₃, y₃one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r' c' hrc' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [y₃reg pB (by decide) (by decide), g_pB, hPB]
  · wram_simp; rw [y₃reg pX (by decide) (by decide), g_pX, hPX]
  · wram_simp; rw [y₃reg beta (by decide) (by decide), g_beta]
  · wram_simp; rw [y₃reg half (by decide) (by decide), g_half]
  · wram_simp; rw [y₃reg res (by decide) (by decide), g_res]
  · wram_simp; exact y₃one
  · wram_simp; rw [y₃reg two (by decide) (by decide), g_two]
  · wram_simp; rw [y₃reg three (by decide) (by decide), g_three]
  · wram_simp; rw [y₃reg np (by decide) (by decide), g_np]
  · wram_simp; rw [y₃reg nb (by decide) (by decide), g_nb]
  · wram_simp; rw [y₃reg dd (by decide) (by decide), g_dd]
  · wram_simp; rw [y₃reg nL (by decide) (by decide), g_nL]
  · wram_simp; rw [y₃reg cnt (by decide) (by decide), g_cnt, hKL]
  · wram_simp; exact y₃base
  · wram_simp; rw [hKL]; omega
  · wram_simp; rw [hKL, hA]; omega
  · wram_simp; rw [hm₃ f (by omega), hk0]
  · wram_simp; rw [hm₃ (f + 1) (by omega), hk1]
  · rw [hKL]
    by_cases hEq : (r' : ℕ) * (n * D) + c' = e
    · obtain ⟨q₁, q₂⟩ := rowMajor_div_mod_bm (a := (r' : ℕ)) c'.2
      rw [hEq, hr] at q₁
      rw [hEq, hc] at q₂
      have hr'' : r' = ⟨r, hrK⟩ := Fin.ext q₁.symm
      have hc'' : c' = ⟨c, hcL⟩ := Fin.ext q₂.symm
      subst hr'' hc''
      have hidx' : f + 2 + (r * (n * D) + c) = f + 2 + e := by rw [hrc]
      rw [hidx', hv]
      wram_simp
      refine ⟨by omega, hp₃, hq₃, ?_⟩
      exact ratAt_update_of_lt' hR₃' (by omega) (by omega) (by omega)
    · have hlt' : (r' : ℕ) * (n * D) + c' < e := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent r' c' hlt'
      generalize blowFlat B X r' c' = v' at h₄ ⊢
      have hP := h₄.1
      have r₀ : y₃.mem (f + 2 + (r' * (n * D) + c')) = y.mem (f + 2 + (r' * (n * D) + c')) :=
        hm₃ _ (by omega)
      have r₁ : y₃.mem (y.mem (f + 2 + (r' * (n * D) + c'))) = y.mem (y.mem (f + 2 + (r' * (n * D) + c'))) :=
        hm₃ _ (by omega)
      have r₂ : y₃.mem (y.mem (f + 2 + (r' * (n * D) + c')) + 1) =
          y.mem (y.mem (f + 2 + (r' * (n * D) + c')) + 1) := hm₃ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt' ((h₄.mono_mem fun a ha => hm₃ a ha).mono (by omega)) (by omega) (by omega)
        (by omega)
  · wram_simp
    rw [hm₃ a (by omega), hmem a ha]

/-! ### The program -/

/-- **The blow-up matrix** `blowupMatrix B X`, for the family `B` at `pB` and the coefficients `X` at `pX`: the header
`m D, n D` and the entry pointer cells at the frontier, then `entryBody` for every entry. -/
def program : Code .standard 120 := ram[
  one ← #1; two ← #2; three ← #3;
  np ← *pB; t ← pB + one; nm ← *t; t ← t + one; nb ← *t; t ← pX + one; dd ← *t;
  nK ← nm * dd; nL ← nb * dd; cnt ← nK * nL;
  res ← frontier; *res ← nK; t ← res + one; *t ← nL; base ← res + two; frontier ← base + cnt; idx ← #0;
  while idx < cnt do [ ⟪entryBody⟫ ] ]

/-- The instruction bound, for entries of `B` and `X` of at most `β` bits and `ℓ` digits. -/
def time (p m n D β ℓ : ℕ) : ℕ := ents m n D * (entryTime p β ℓ + 2) + 30

/-- The cells allocated at the frontier (an upper bound). -/
def alloc (p m n D β ℓ : ℕ) : ℕ := ents m n D * (entryAlloc p β ℓ + 1) + m * D + n * D + 2

/-- **The blow-up matrix on the word RAM.** For a family `B` of `p` rational `m × n` matrices at `pB` and coefficients
`X : Fin p → Matrix (Fin D) (Fin D) ℚ` at `pX` (`RatFamAt`), all below the frontier `f`, with entries of at most `β` bits
and `ℓ` digits, the radix in `beta` and `w / 2` in `half`, the program writes `blowupMatrix B X = Σᵢ Bᵢ ⊗ Xᵢ`
(`FMatAt`) at `f` and leaves `f` in `res`, within `time p m n D β ℓ` instructions and `alloc p m n D β ℓ` cells.
Memory below `f`, `pB`, `pX`, the radix and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {p m n D : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {f β ℓ : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hB : RatFamAt w x.mem (x.regs pB) B f)
    (hX : RatFamAt w x.mem (x.regs pX) X f) (hBb : ∀ i a b, ratBits (B i a b) ≤ β)
    (hBd : ∀ i a b, ratDigits w (B i a b) ≤ ℓ) (hXb : ∀ i a b, ratBits (X i a b) ≤ β)
    (hXd : ∀ i a b, ratDigits w (X i a b) ≤ ℓ) (hfit : Fits w (f + alloc p m n D β ℓ)) :
    ∃ y, ExecWithin w program x y (time p m n D β ℓ) ∧
      FMatAt w y.mem (y.regs res) (blowupMatrix B X) (y.regs frontier) ∧ y.regs res = f ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc p m n D β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pB = x.regs pB ∧ y.regs pX = x.regs pX ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨PB, hPB⟩ : ∃ q, x.regs pB = q := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ q, x.regs pX = q := ⟨_, rfl⟩
  rw [hPB] at hB
  rw [hPX] at hX
  have hB' := hB
  have hX' := hX
  obtain ⟨hPBf, hmp, hmm, hmn, -⟩ := hB'
  obtain ⟨hPXf, -, hmD, -, -⟩ := hX'
  obtain ⟨KL, hKL⟩ : ∃ v, ents m n D = v := ⟨_, rfl⟩
  have hKLdef : m * D * (n * D) = KL := hKL
  have hal : alloc p m n D β ℓ = KL * (entryAlloc p β ℓ + 1) + m * D + n * D + 2 := by rw [alloc, hKL]
  rw [hal] at hfit
  have hKA : KL ≤ KL * (entryAlloc p β ℓ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hf₁ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PB + 1 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (PX + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (m * D) := hfit.of_le (by omega)
  have hf₅ : Fits w (n * D) := hfit.of_le (by omega)
  have hf₆ : Fits w KL := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + KL) := hfit.of_le (by omega)
  have hmm' : x.mem (PB + 1) = m := hmm
  have hmn' : x.mem (PB + 1 + 1) = n := hmn
  unfold program
  wram_exec [hf, hPB, hPX, hmp, hmm', hmn', hmD, hKLdef]
  refine WP.name fun x₁ hx₁ => ?_
  have hI : Inv w x B X f (entryAlloc p β ℓ) (x₁.regs idx) x₁ := by
    have i₀ : x₁.regs idx = 0 := by subst hx₁; wram_simp
    rw [i₀]
    have hfr₁ : f + 2 + ents m n D ≤ x₁.regs frontier := by
      rw [hKL]; subst hx₁; wram_simp [hf, hPB, hmm', hmn', hPX, hmD, hKLdef]; exact le_rfl
    unfold Inv
    refine ⟨by subst hx₁; wram_simp, by subst hx₁; wram_simp, by subst hx₁; wram_simp [hbeta],
      by subst hx₁; wram_simp [hhalf], by subst hx₁; wram_simp [hf], by subst hx₁; wram_simp,
      by subst hx₁; wram_simp, by subst hx₁; wram_simp, by subst hx₁; wram_simp [hPB, hmp],
      by subst hx₁; wram_simp [hPB, hmn'], by subst hx₁; wram_simp [hPX, hmD],
      by subst hx₁; wram_simp [hPB, hmn', hPX, hmD], by rw [hKL]; subst hx₁; wram_simp [hPB, hmm', hmn', hPX, hmD,
        hKLdef], by subst hx₁; wram_simp [hf], hfr₁,
      by rw [hKL]; subst hx₁; wram_simp [hf, hPB, hmm', hmn', hPX, hmD, hKLdef]; omega,
      by subst hx₁; wram_simp [hf, hPB, hmm', hPX, hmD], by subst hx₁; wram_simp [hf, hPB, hmn', hPX, hmD],
      fun r c hrc => by omega, fun a ha => by subst hx₁; wram_simp⟩
  obtain ⟨y, hrun, ⟨hy₁, hy₂, hy₃, hy₄, hy₅, -, -, -, -, -, -, -, -, -, hy₁₅, hy₁₆, hy₁₇, hy₁₈, hy₁₉, hy₂₀⟩, -⟩ :=
    ExecWithin.loop_count (index := idx) (limit := cnt) (N := KL) (T := entryTime p β ℓ) (body := entryBody)
    (Inv w x B X f (entryAlloc p β ℓ)) (fun y' hy' => by rw [hy'.2.2.2.2.2.2.2.2.2.2.2.2.1, hKL])
    (fun y' hy' hlt' => entryBody_exec hw x (by rw [hPB]; exact hB) (by rw [hPX]; exact hX) hBb hBd hXb hXd
      (hfit.of_le (by rw [hKL]; nlinarith)) y' hy' (by rw [hKL]; exact hlt'))
    (by have : x₁.regs idx = 0 := by subst hx₁; wram_simp
        omega) hI
  have i₀ : x₁.regs idx = 0 := by subst hx₁; wram_simp
  rw [i₀, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  rw [hKL] at hy₁₅ hy₁₆ hy₁₉
  have hKA' : KL * (entryAlloc p β ℓ + 1) = KL * entryAlloc p β ℓ + KL := by ring
  refine ⟨by unfold time; rw [hKL]; omega, ?_, hy₅, by omega, by rw [hal]; omega, hy₂₀, by rw [hy₁, hPB],
    by rw [hy₂, hPX], hy₃, hy₄⟩
  rw [hy₅, fMatAt_blowupMatrix_iff]
  refine ⟨by rw [hKLdef]; omega, hy₁₇, hy₁₈, fun r c => ?_⟩
  have hrc : (r : ℕ) * (n * D) + c < KL := hKLdef ▸ idx_lt r.2 c.2
  exact (hy₁₉ r c hrc).2.2.2

/-- **The blow-up matrix on renamed registers.** `BlowupMatW.exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 120 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {p m n D : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hB : RatFamAt w x.mem (x.regs (g pB)) B f) (hX : RatFamAt w x.mem (x.regs (g pX)) X f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ β) (hBd : ∀ i a b, ratDigits w (B i a b) ≤ ℓ)
    (hXb : ∀ i a b, ratBits (X i a b) ≤ β) (hXd : ∀ i a b, ratDigits w (X i a b) ≤ ℓ)
    (hfit : Fits w (f + alloc p m n D β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n D β ℓ) ∧
      FMatAt w y.mem (y.regs (g res)) (blowupMatrix B X) (y.regs (g frontier)) ∧ y.regs (g res) = f ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc p m n D β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g pX) = x.regs (g pX) ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hB hX hBb hBd hXb hXd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end BlowupMatW

end ShortestVectorLIP.WordRAM.IqsW
