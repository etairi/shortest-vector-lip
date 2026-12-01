import ShortestVectorLIP.WordRAM.IQS.BlowupPencil

/-!
# [IQS18] on the word RAM, XI: a member of a blow-up family times a vector

The rank increment of the [IQS18]-based shrunk-subspace oracle (`wongGens`, `pathMapGens`) multiplies vectors by the
members `Bᵢ ⊗ E_{jk}` of a blow-up family `blowup B d`, which is never stored. This module computes
`blowup B d z *ᵥ v` (`FVecAt`) directly from the family `B` (`RatFamAt`), the vector `v` (`FVecAt`) and the index word
of `z = (i, j, k)` (`FinEnum.equiv z = i d² + j d + k`, the format of `CsListAt`). It proves no numbered lemma of the
paper.

## The entries

`((Bᵢ ⊗ E_{jk}) v)(a, j') = [j' = j] Σ_b Bᵢ[a, b] v(b, k)` (`blowup_mulVec_apply`): the entries with `j' = j` are the
dot products of the rows of `Bᵢ` with the vector `u = (v(b, k))_b`, the others vanish. In the flattened layout entry `e`
is `(e / d, e % d)` (`BlowupMulVecW.flatVal_apply`).

## The program

`BlowupMulVecW.program` (128 registers; `MatVec.program` in the bank `0, …, 102`):

* decode `z`: `i = K / d²`, `j = K % d² / d`, `k = K % d` for the index word `K` (`csIdx_decode`);
* the rational `0` in six cells at the frontier `f`;
* `gather`: the vector `u = (v(b, k))_b` at `f + 6`, as its length cell and pointers to the entries of `v` (cell
  `b d + k`), with no number copied;
* `MatVec.program` on `Bᵢ` and `u`: the vector `Bᵢ u`;
* the output vector: its length cell `m d`, then `spread`, which points cell `e` to the entry `e / d` of `Bᵢ u` if
  `e % d = j` and to the rational `0` otherwise.

## Costs

For entries of `Bᵢ` and `v` of at most `β` bits and `ℓ` digits: `time m n d β ℓ = MatVec.time m n β ℓ + 11 n +
11 m d + 52` instructions and `alloc m n d β ℓ = MatVec.alloc m n β ℓ + n + m d + d² + 8` cells; closed forms
`time ≤ 40074 (m + 1)(n + 1)³(d + 1)(β + 1)(ℓ + 1)²` and `alloc ≤ 1011 (m + 1)(n + 1)³(d + 1)²(β + 1)(ℓ + 1)`.

## Main results

* `blowup_mulVec_apply`, `BlowupMulVecW.fVecAt_iff_flatVal`: the entries and the layout.
* `BlowupMulVecW.exec`, `BlowupMulVecW.exec_rename`, `time_mono`, `alloc_mono`, `time_le`, `alloc_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.ShrunkSubspace
open scoped Matrix Kronecker

/-! ### The entries -/

/-- **A member of a blow-up family times a vector**: `((Bᵢ ⊗ E_{jk}) v)(a, j') = [j' = j] Σ_b Bᵢ[a, b] v(b, k)`. -/
theorem blowup_mulVec_apply {p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (z : Fin p × Fin d × Fin d)
    (v : Fin n × Fin d → ℚ) (a : Fin m) (j' : Fin d) :
    (blowup B d z *ᵥ v) (a, j') = if j' = z.2.1 then B z.1 a ⬝ᵥ (fun b => v (b, z.2.2)) else 0 := by
  simp only [Matrix.mulVec, dotProduct, blowup, Matrix.kroneckerMap_apply, Matrix.single_apply,
    Fintype.sum_prod_type]
  by_cases h : j' = z.2.1
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single z.2.2
      (fun k' _ hk' => by rw [ite_eq_right (fun h' => hk' h'.2.symm), mul_zero, zero_mul])
      (fun h' => absurd (Finset.mem_univ _) h'), ite_eq_left ⟨h.symm, rfl⟩, mul_one]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k' _ => ?_
    rw [ite_eq_right (fun h' => h h'.1.symm), mul_zero, zero_mul]

namespace BlowupMulVecW

/-! ### The layout -/

/-- `blowup B d z *ᵥ v` flattened to `Fin (m d)`: entry `e` is the entry `(e / d, e % d)`. -/
def flatVal {p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (z : Fin p × Fin d × Fin d)
    (v : Fin n × Fin d → ℚ) : Fin (m * d) → ℚ :=
  fun e => (blowup B d z *ᵥ v) (FinEnum.equiv.symm (Fin.cast (finEnum_card_fin_prod m d).symm e))

/-- `FVecAt (blowup B d z *ᵥ v)` is the flattened vector `flatVal B z v`. -/
theorem fVecAt_iff_flatVal {w : ℕ} {mem : ℕ → ℕ} {q f p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (z : Fin p × Fin d × Fin d) (v : Fin n × Fin d → ℚ) :
    FVecAt w mem q (blowup B d z *ᵥ v) f ↔ VecAt w mem q (flatVal B z v) f :=
  vecAt_congr_dim (finEnum_card_fin_prod m d) fun i => by
    simp only [Function.comp_apply, flatVal, Fin.cast_cast, Fin.cast_eq_self]

/-- **The flattened entries**: entry `e` of `blowup B d (i, j, k) *ᵥ v` is `Bᵢ[e / d] ⬝ (v(b, k))_b` if `e % d = j`,
and `0` otherwise. -/
theorem flatVal_apply {p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (z : Fin p × Fin d × Fin d)
    (v : Fin n × Fin d → ℚ) (e : ℕ) (he : e < m * d) :
    flatVal B z v ⟨e, he⟩ =
      if e % d = (z.2.1 : ℕ) then B z.1 ⟨e / d, div_lt_of_lt_mul' he⟩ ⬝ᵥ (fun b => v (b, z.2.2)) else 0 := by
  obtain ⟨h₁, h₂⟩ := finEnum_equiv_symm_fin_prod_val (n := m) (d := d)
    (Fin.cast (finEnum_card_fin_prod m d).symm ⟨e, he⟩)
  have hx : (FinEnum.equiv.symm (Fin.cast (finEnum_card_fin_prod m d).symm ⟨e, he⟩) : Fin m × Fin d) =
      (⟨e / d, div_lt_of_lt_mul' he⟩, ⟨e % d, mod_lt_of_lt_mul' he⟩) := Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  simp only [flatVal]
  rw [hx, blowup_mulVec_apply]
  by_cases h : e % d = (z.2.1 : ℕ)
  · rw [ite_eq_left (Fin.ext h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (congrArg Fin.val h')), ite_eq_right h]

/-! ### Registers -/

/-- The matrix of `MatVec.program` (bank register `MatVec.pm`). -/
abbrev mPm : Fin 128 := 90
/-- The vector of `MatVec.program` (bank register `MatVec.px`). -/
abbrev mPx : Fin 128 := 91
/-- The radix of `MatVec.program` (bank register `MatVec.beta`). -/
abbrev mBeta : Fin 128 := 92
/-- The half width of `MatVec.program` (bank register `MatVec.half`). -/
abbrev mHalf : Fin 128 := 93
/-- The frontier of `MatVec.program` (bank register `MatVec.frontier`). -/
abbrev mFrontier : Fin 128 := 94
/-- The result of `MatVec.program` (bank register `MatVec.res`). -/
abbrev mRes : Fin 128 := 95
/-- Input: the family `B` (preserved). -/
abbrev pB : Fin 128 := 103
/-- Input: the vector `v` (preserved). -/
abbrev pV : Fin 128 := 104
/-- Input: the index word `i d² + j d + k` of `z = (i, j, k)` (preserved). -/
abbrev cz : Fin 128 := 105
/-- Input: `d` (preserved). -/
abbrev dd : Fin 128 := 106
/-- The radix (preserved). -/
abbrev beta : Fin 128 := 107
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 128 := 108
/-- The frontier. -/
abbrev frontier : Fin 128 := 109
/-- Output: the vector. -/
abbrev res : Fin 128 := 110
/-- Constant one. -/
abbrev one : Fin 128 := 111
/-- Constant two. -/
abbrev two : Fin 128 := 112
/-- Constant three. -/
abbrev three : Fin 128 := 113
/-- The number `m` of rows of `B`. -/
abbrev nm : Fin 128 := 114
/-- The number `n` of columns of `B`. -/
abbrev nn : Fin 128 := 115
/-- `d²`. -/
abbrev dd2 : Fin 128 := 116
/-- `i`. -/
abbrev ci : Fin 128 := 117
/-- `j`. -/
abbrev cj : Fin 128 := 118
/-- `k`. -/
abbrev ck : Fin 128 := 119
/-- The rational `0`. -/
abbrev zp : Fin 128 := 120
/-- `m d`. -/
abbrev md : Fin 128 := 121
/-- The pointer cells of the output vector. -/
abbrev base : Fin 128 := 122
/-- The loop index. -/
abbrev idx : Fin 128 := 123
/-- The gathered vector `u`. -/
abbrev col : Fin 128 := 124
/-- Scratch. -/
abbrev t : Fin 128 := 125
/-- Scratch. -/
abbrev s : Fin 128 := 126
/-- The vector `Bᵢ u`. -/
abbrev wv : Fin 128 := 127

/-! ### Gathering `u = (v(b, k))_b` -/

/-- One pointer of `u`: the pointer cell `b d + k` of `v` goes into the cell `col + 1 + b`. -/
def gatherBody : Code .standard 128 := ram[
  s ← pV + one; t ← idx * dd; t ← t + ck; t ← s + t; t ← *t; s ← col + one; s ← s + idx; *s ← t;
  idx ← idx + one ]

/-- The vector `u = (v(b, k))_b` at the frontier: its length cell, then `gatherBody` for `b < n`. -/
def gather : Code .standard 128 := ram[
  col ← frontier; *col ← nn; t ← nn + one; frontier ← frontier + t; idx ← #0;
  while idx < nn do [ ⟪gatherBody⟫ ] ]

/-- The invariant of the gathering loop after `j` rounds, for the data `y₀` at its start and the pointers `ptr` to
gather into the cells after `C`. -/
def GInv (y₀ : Data 128) (C : ℕ) (ptr : ℕ → ℕ) (j : ℕ) (y : Data 128) : Prop :=
  (∀ q : Fin 128, q ≠ t → q ≠ s → q ≠ idx → y.regs q = y₀.regs q) ∧
    (∀ j' < j, y.mem (C + 1 + j') = ptr j') ∧ (∀ a, ¬(C + 1 ≤ a ∧ a < C + 1 + j) → y.mem a = y₀.mem a)

/-- **One pointer of `u`.** -/
theorem gatherBody_exec {w : ℕ} (y₀ : Data 128) {PV C K n d : ℕ} (hpV : y₀.regs pV = PV)
    (hdd : y₀.regs dd = d) (hck : y₀.regs ck = K) (hone : y₀.regs one = 1) (hcol : y₀.regs col = C)
    (hK : K < d) (hadr : PV + 1 + n * d ≤ C) (hfit : Fits w (C + 1 + n)) (y : Data 128)
    (hy : GInv y₀ C (fun j => y₀.mem (PV + 1 + (j * d + K))) (y.regs idx) y) (hlt : y.regs idx < n) :
    ∃ z, ExecWithin w gatherBody y z 9 ∧ GInv y₀ C (fun j => y₀.mem (PV + 1 + (j * d + K))) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pV : y.regs pV = PV := by rw [hregs pV (by decide) (by decide) (by decide), hpV]
  have r_dd : y.regs dd = d := by rw [hregs dd (by decide) (by decide) (by decide), hdd]
  have r_ck : y.regs ck = K := by rw [hregs ck (by decide) (by decide) (by decide), hck]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have r_col : y.regs col = C := by rw [hregs col (by decide) (by decide) (by decide), hcol]
  have hjd : j * d + K < n * d := by
    have := Nat.mul_le_mul_right d hlt
    rw [Nat.succ_mul] at this
    omega
  have c₁ : y.mem (PV + 1 + (j * d + K)) = y₀.mem (PV + 1 + (j * d + K)) := hrest _ (by omega)
  have hf₁ : Fits w (PV + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (j * d) := hfit.of_le (by omega)
  have hf₃ : Fits w (j * d + K) := hfit.of_le (by omega)
  have hf₄ : Fits w (PV + 1 + (j * d + K)) := hfit.of_le (by omega)
  have hf₅ : Fits w (C + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (C + 1 + j) := hfit.of_le (by omega)
  have hf₇ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun j => y₀.mem (PV + 1 + (j * d + K))) hpre hrest rfl
  unfold gatherBody
  wram_exec [r_pV, r_one, hj, r_dd, r_ck, c₁, r_col]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂ h₃

/-- **The gathered vector.** For a vector `v : Fin n × Fin d → ℚ` at `PV` (`FVecAt`) below `f ≤ F`, the frontier `F`,
`n`, `d` and `k < d` in `nn`, `dd`, `ck`, `gather` writes `u = (v(b, k))_b` at `F` (`VecAt`, whose entries are those of
`v`) and advances the frontier to `F + (n + 1)`, within `11 n + 7` instructions. Memory below `F` and the registers
other than `col`, `t`, `s`, the frontier and `idx` are unchanged. -/
theorem gather_exec {w : ℕ} (y : Data 128) {PV F f n d : ℕ} {v : Fin n × Fin d → ℚ} (k : Fin d)
    (hV : FVecAt w y.mem PV v f) (hfF : f ≤ F) (r_pV : y.regs pV = PV) (r_nn : y.regs nn = n)
    (r_dd : y.regs dd = d) (r_ck : y.regs ck = k) (r_one : y.regs one = 1) (r_fr : y.regs frontier = F)
    (hfit : Fits w (F + (n + 1))) :
    ∃ z, ExecWithin w gather y z (11 * n + 7) ∧ z.regs col = F ∧ z.regs frontier = F + (n + 1) ∧
      VecAt w z.mem F (fun b => v (b, k)) (F + (n + 1)) ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ q : Fin 128, q ≠ col → q ≠ t → q ≠ s → q ≠ frontier → q ≠ idx → z.regs q = y.regs q := by
  have hVf : PV + n * d < f := by
    have := hV.1
    rw [finEnum_card_fin_prod] at this
    exact this
  have hp1 : Fits w (n + 1) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold gather
  wram_exec [r_fr, r_nn, r_one]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀idx : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have y₀col : y₀.regs col = F := by subst hy₀; wram_simp
  have y₀fr : y₀.regs frontier = F + (n + 1) := by subst hy₀; wram_simp
  have y₀F : y₀.mem F = n := by subst hy₀; wram_simp
  have y₀m : ∀ c, c ≠ F → y₀.mem c = y.mem c := by intro c hc; subst hy₀; wram_simp
  have y₀r : ∀ q : Fin 128, q ≠ col → q ≠ t → q ≠ frontier → q ≠ idx → y₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄; subst hy₀; wram_simp
  have y₀pV : y₀.regs pV = PV := by rw [y₀r pV (by decide) (by decide) (by decide) (by decide), r_pV]
  have y₀dd : y₀.regs dd = d := by rw [y₀r dd (by decide) (by decide) (by decide) (by decide), r_dd]
  have y₀ck : y₀.regs ck = k := by rw [y₀r ck (by decide) (by decide) (by decide) (by decide), r_ck]
  have y₀one : y₀.regs one = 1 := by rw [y₀r one (by decide) (by decide) (by decide) (by decide), r_one]
  have y₀nn : y₀.regs nn = n := by rw [y₀r nn (by decide) (by decide) (by decide) (by decide), r_nn]
  have hQ₀ : GInv y₀ F (fun j => y₀.mem (PV + 1 + (j * d + k))) (y₀.regs idx) y₀ :=
    ⟨fun _ _ _ _ => rfl, fun j hj => by rw [y₀idx] at hj; omega, fun c _ => rfl⟩
  obtain ⟨y₁, hrun₁, ⟨q_regs, q_pre, q_out⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := nn) (N := n) (body := gatherBody)
    (GInv y₀ F (fun j => y₀.mem (PV + 1 + (j * d + k))))
    (fun z hz => by rw [hz.1 nn (by decide) (by decide) (by decide), y₀nn])
    (gatherBody_exec y₀ y₀pV y₀dd y₀ck y₀one y₀col k.2 (by omega) (hfit.of_le (by omega)))
    (by omega) hQ₀
  rw [y₀idx, Nat.sub_zero] at hrun₁
  have hm₁ : ∀ c < F, y₁.mem c = y.mem c := fun c hc => by rw [q_out c (by omega), y₀m c (by omega)]
  refine WP.of_execWithin hrun₁ ⟨by omega, ?_, ?_, ?_, hm₁, fun q h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · rw [q_regs col (by decide) (by decide) (by decide), y₀col]
  · rw [q_regs frontier (by decide) (by decide) (by decide), y₀fr]
  · refine ⟨by omega, by rw [q_out F (by omega), y₀F], fun b => ?_⟩
    rw [q_pre b b.2]
    beta_reduce
    have hb' : (b : ℕ) * d + k < n * d := by
      have := Nat.mul_le_mul_right d b.2
      rw [Nat.succ_mul] at this
      have := k.2
      omega
    have hb : (b : ℕ) * d + k < FinEnum.card (Fin n × Fin d) := by rw [finEnum_card_fin_prod]; exact hb'
    have e₁ : y₀.mem (PV + 1 + (b * d + k)) = y.mem (PV + 1 + (b * d + k)) := y₀m _ (by omega)
    have e₂ := hV.2.2 ⟨b * d + k, hb⟩
    rw [Function.comp_apply, finEnum_equiv_symm_fin_prod b k hb] at e₂
    rw [e₁]
    exact (e₂.mono_mem fun c hc => hm₁ c (by omega)).mono (by omega)
  · rw [q_regs q h₂ h₃ h₅, y₀r q h₁ h₂ h₄ h₅]

/-! ### Spreading `Bᵢ u` over the rows `(a, j)` -/

/-- Cell `e` of the output vector: the pointer of entry `e / d` of `Bᵢ u` if `e % d = j`, the rational `0`
otherwise. -/
def spreadBody : Code .standard 128 := ram[
  s ← idx % dd;
  if s = cj then [ s ← wv + one; t ← idx / dd; s ← s + t; t ← *s ] else [ t ← zp ];
  s ← base + idx; *s ← t; idx ← idx + one ]

/-- The pointer cells of the output vector: `spreadBody` for `e < m d`. -/
def spread : Code .standard 128 := ram[ idx ← #0; while idx < md do [ ⟪spreadBody⟫ ] ]

/-- The invariant of the spreading loop after `e` rounds, for the data `y₀` at its start, the pointer cells at `B₀`
and the values `val` to write. -/
def SInv (y₀ : Data 128) (B₀ : ℕ) (val : ℕ → ℕ) (e : ℕ) (y : Data 128) : Prop :=
  (∀ q : Fin 128, q ≠ s → q ≠ t → q ≠ idx → y.regs q = y₀.regs q) ∧
    (∀ e' < e, y.mem (B₀ + e') = val e') ∧ (∀ a, ¬(B₀ ≤ a ∧ a < B₀ + e) → y.mem a = y₀.mem a)

/-- **One cell of the output vector.** -/
theorem spreadBody_exec {w : ℕ} (y₀ : Data 128) {B₀ W Z J d m : ℕ} (hbase : y₀.regs base = B₀)
    (hwv : y₀.regs wv = W) (hzp : y₀.regs zp = Z) (hcj : y₀.regs cj = J) (hdd : y₀.regs dd = d)
    (hone : y₀.regs one = 1) (hd : 0 < d) (hW : W + 1 + m ≤ B₀) (hfit : Fits w (B₀ + m * d)) (y : Data 128)
    (hy : SInv y₀ B₀ (fun e => if e % d = J then y₀.mem (W + 1 + e / d) else Z) (y.regs idx) y)
    (hlt : y.regs idx < m * d) :
    ∃ z, ExecWithin w spreadBody y z 9 ∧
      SInv y₀ B₀ (fun e => if e % d = J then y₀.mem (W + 1 + e / d) else Z) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_base : y.regs base = B₀ := by rw [hregs base (by decide) (by decide) (by decide), hbase]
  have r_wv : y.regs wv = W := by rw [hregs wv (by decide) (by decide) (by decide), hwv]
  have r_zp : y.regs zp = Z := by rw [hregs zp (by decide) (by decide) (by decide), hzp]
  have r_cj : y.regs cj = J := by rw [hregs cj (by decide) (by decide) (by decide), hcj]
  have r_dd : y.regs dd = d := by rw [hregs dd (by decide) (by decide) (by decide), hdd]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  obtain ⟨eq, heq⟩ : ∃ v, e / d = v := ⟨_, rfl⟩
  obtain ⟨em, hem⟩ : ∃ v, e % d = v := ⟨_, rfl⟩
  have hqm : eq < m := heq ▸ (Nat.div_lt_iff_lt_mul hd).2 hlt
  have heqe : eq ≤ e := heq ▸ Nat.div_le_self e d
  have heme : em ≤ e := hem ▸ Nat.mod_le e d
  have hf₁ : Fits w em := hfit.of_le (by omega)
  have hf₂ : Fits w (B₀ + e) := hfit.of_le (by omega)
  have hf₃ : Fits w (e + 1) := hfit.of_le (by omega)
  unfold spreadBody
  by_cases h : em = J
  · have hf₄ : Fits w (W + 1) := hfit.of_le (by omega)
    have hf₅ : Fits w eq := hfit.of_le (by omega)
    have hf₆ : Fits w (W + 1 + eq) := hfit.of_le (by omega)
    have m₁ : y.mem (W + 1 + eq) = y₀.mem (W + 1 + eq) := hrest _ (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun e => if e % d = J then y₀.mem (W + 1 + e / d) else Z)
      (z := Function.update y.mem (B₀ + e) (y₀.mem (W + 1 + eq))) hpre hrest
      (by rw [hem, heq, ite_eq_left h])
    wram_exec [he, r_dd, hem, r_cj, h, r_wv, r_one, heq, m₁, r_base]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
    wram_simp
    exact hregs q h₁ h₂ h₃
  · obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun e => if e % d = J then y₀.mem (W + 1 + e / d) else Z)
      (z := Function.update y.mem (B₀ + e) Z) hpre hrest (by rw [hem, ite_eq_right h])
    wram_exec [he, r_dd, hem, r_cj, h, r_zp, r_base, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
    wram_simp
    exact hregs q h₁ h₂ h₃

/-- **The pointer cells of the output vector.** For `base = B₀`, `wv = W`, `zp = Z`, `cj = J`, `dd = d > 0` and
`md = m d` with `W + 1 + m ≤ B₀`, `spread` writes in cell `B₀ + e` (`e < m d`) the value of cell `W + 1 + e / d` if
`e % d = J` and `Z` otherwise, within `11 m d + 3` instructions; all other memory and the registers other than `s`,
`t`, `idx` are unchanged. -/
theorem spread_exec {w : ℕ} (y : Data 128) {B₀ W Z J d m : ℕ} (hbase : y.regs base = B₀) (hwv : y.regs wv = W)
    (hzp : y.regs zp = Z) (hcj : y.regs cj = J) (hdd : y.regs dd = d) (hone : y.regs one = 1)
    (hmd : y.regs md = m * d) (hd : 0 < d) (hW : W + 1 + m ≤ B₀) (hfit : Fits w (B₀ + m * d)) :
    ∃ z, ExecWithin w spread y z (11 * (m * d) + 3) ∧
      (∀ e < m * d, z.mem (B₀ + e) = if e % d = J then y.mem (W + 1 + e / d) else Z) ∧
      (∀ a, ¬(B₀ ≤ a ∧ a < B₀ + m * d) → z.mem a = y.mem a) ∧
      ∀ q : Fin 128, q ≠ s → q ≠ t → q ≠ idx → z.regs q = y.regs q := by
  unfold spread
  wram_exec
  refine WP.name fun y₀ hy₀ => ?_
  have y₀idx : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have y₀m : y₀.mem = y.mem := by subst hy₀; rfl
  have y₀r : ∀ q : Fin 128, q ≠ idx → y₀.regs q = y.regs q := by intro q h; subst hy₀; wram_simp
  obtain ⟨y₁, hrun, ⟨q_regs, q_pre, q_out⟩, -⟩ := ExecWithin.loop_count (index := idx) (limit := md)
    (N := m * d) (body := spreadBody)
    (SInv y₀ B₀ (fun e => if e % d = J then y₀.mem (W + 1 + e / d) else Z))
    (fun z hz => by rw [hz.1 md (by decide) (by decide) (by decide), y₀r md (by decide), hmd])
    (spreadBody_exec y₀ (by rw [y₀r base (by decide), hbase]) (by rw [y₀r wv (by decide), hwv])
      (by rw [y₀r zp (by decide), hzp]) (by rw [y₀r cj (by decide), hcj]) (by rw [y₀r dd (by decide), hdd])
      (by rw [y₀r one (by decide), hone]) hd hW hfit)
    (by omega) ⟨fun _ _ _ _ => rfl, fun e he => by rw [y₀idx] at he; omega, fun _ _ => rfl⟩
  rw [y₀idx, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by omega, fun e he => ?_, fun a ha => ?_, fun q h₁ h₂ h₃ => ?_⟩
  · rw [q_pre e he, y₀m]
  · rw [q_out a ha, y₀m]
  · by_cases hq : q = idx
    · subst hq; exact absurd rfl h₃
    · rw [q_regs q h₁ h₂ h₃, y₀r q hq]

/-! ### The program -/

/-- **A member of a blow-up family times a vector**: `blowup B d z *ᵥ v`, for the family `B` at `pB`, the vector `v` at
`pV`, the index word of `z` in `cz` and `d` in `dd`. -/
def program : Code .standard 128 := ram[
  one ← #1; two ← #2; three ← #3;
  t ← pB + one; nm ← *t; t ← t + one; nn ← *t;
  dd2 ← dd * dd; ci ← cz / dd2; cj ← cz % dd2; cj ← cj / dd; ck ← cz % dd;
  zp ← frontier; t ← zp + two; *zp ← t; s ← t + two; t ← zp + one; *t ← s;
  s ← #0; t ← zp + two; *t ← s; t ← t + one; *t ← s; t ← t + one; *t ← one; t ← t + one; *t ← one;
  frontier ← t + one;
  ⟪gather⟫;
  t ← pB + three; t ← t + ci; mPm ← *t; mPx ← col; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MatVec.program.rename (natBank (by norm_num))⟫;
  wv ← mRes; frontier ← mFrontier;
  res ← frontier; md ← nm * dd; *res ← md; base ← res + one; frontier ← base + md;
  ⟪spread⟫ ]

/-- The instruction bound, for entries of `Bᵢ` and `v` of at most `β` bits and `ℓ` digits. -/
def time (m n d β ℓ : ℕ) : ℕ := MatVec.time m n β ℓ + 11 * n + 11 * (m * d) + 52

/-- The cells allocated at the frontier (an upper bound). -/
def alloc (m n d β ℓ : ℕ) : ℕ := MatVec.alloc m n β ℓ + n + m * d + d * d + 8

set_option maxHeartbeats 4000000 in
/-- **A member of a blow-up family times a vector on the word RAM.** For a family `B` of `p` rational `m × n` matrices
at `pB` (`RatFamAt`), a vector `v : Fin n × Fin d → ℚ` at `pV` (`FVecAt`), both below the frontier `f`, the index word
`FinEnum.equiv z = i d² + j d + k` of `z = (i, j, k)` in `cz`, `d` in `dd`, entries of `Bᵢ` and `v` of at most `β` bits
and `ℓ` digits, the radix in `beta` and `w / 2` in `half`, the program writes `blowup B d z *ᵥ v` (`FVecAt`) and leaves
its address in `res`, within `time m n d β ℓ` instructions and `alloc m n d β ℓ` cells. Memory below `f`, `pB`, `pV`,
`cz`, `dd`, the radix and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {PB PV f p m n d β ℓ : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {z : Fin p × Fin d × Fin d} {v : Fin n × Fin d → ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpB : x.regs pB = PB) (hpV : x.regs pV = PV) (hcz : x.regs cz = FinEnum.equiv z) (hdd : x.regs dd = d)
    (hB : RatFamAt w x.mem PB B f) (hV : FVecAt w x.mem PV v f)
    (hBb : ∀ a b, ratBits (B z.1 a b) ≤ β) (hBd : ∀ a b, ratDigits w (B z.1 a b) ≤ ℓ)
    (hvb : ∀ y, ratBits (v y) ≤ β) (hvd : ∀ y, ratDigits w (v y) ≤ ℓ)
    (hfit : Fits w (f + alloc m n d β ℓ)) :
    ∃ y, ExecWithin w program x y (time m n d β ℓ) ∧
      FVecAt w y.mem (y.regs res) (blowup B d z *ᵥ v) (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc m n d β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pB = PB ∧ y.regs pV = PV ∧ y.regs cz = FinEnum.equiv z ∧ y.regs dd = d ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  -- the decoded index and the input data
  obtain ⟨K, hK⟩ : ∃ K, (FinEnum.equiv z : ℕ) = K := ⟨_, rfl⟩
  rw [hK] at hcz
  obtain ⟨z₁, z₂, z₃⟩ := csIdx_decode z
  rw [hK] at z₁ z₂ z₃
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 z.2.1
  have hDD : 0 < d * d := Nat.mul_pos hdpos hdpos
  have hB' := hB
  obtain ⟨hPf, -, hmm, hmn, -⟩ := hB'
  have hMi := hB.matAt z.1
  have hzp : (z.1 : ℕ) < p := z.1.2
  obtain ⟨MV, hMV⟩ : ∃ v, MatVec.alloc m n β ℓ = v := ⟨_, rfl⟩
  have hal : alloc m n d β ℓ = MV + n + m * d + d * d + 8 := by rw [alloc, hMV]
  rw [hal] at hfit
  have hjd : (z.2.1 : ℕ) < d := z.2.1.2
  have hkd : (z.2.2 : ℕ) < d := z.2.2.2
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hf₁ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PB + 1 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (d * d) := hfit.of_le (by omega)
  have hf₄ : Fits w (K / (d * d)) := hfit.of_le (by omega)
  have hf₅ : Fits w (K % (d * d)) := hfit.of_le (by have := Nat.mod_lt K hDD; omega)
  have hf₆ : Fits w (K % (d * d) / d) :=
    hfit.of_le (by have := Nat.mod_lt K hDD; have := Nat.div_le_self (K % (d * d)) d; omega)
  have hf₇ : Fits w (K % d) := hfit.of_le (by have := Nat.mod_lt K hdpos; have := Nat.le_mul_self d; omega)
  have hf₈ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 2 + 2) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₃ : Fits w (f + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₄ : Fits w (f + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hmm' : x.mem (PB + 1) = m := hmm
  have hmn' : x.mem (PB + 1 + 1) = n := hmn
  unfold program
  wram_exec [hpB, hmm', hmn', hdd, hcz, hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- the data after the decoding and the rational `0`
  have g₁ : ∀ q : Fin 128, 103 ≤ q.val → q ≠ one → q ≠ two → q ≠ three → q ≠ t → q ≠ nm → q ≠ nn →
      q ≠ dd2 → q ≠ ci → q ≠ cj → q ≠ ck → q ≠ zp → q ≠ s → q ≠ frontier → x₁.regs q = x.regs q := by
    intro q _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃; subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have x₁nm : x₁.regs nm = m := by subst hx₁; wram_simp [hpB, hmm']
  have x₁nn : x₁.regs nn = n := by subst hx₁; wram_simp [hpB, hmn']
  have x₁ci : x₁.regs ci = K / (d * d) := by subst hx₁; wram_simp [hcz, hdd]
  have x₁cj : x₁.regs cj = K % (d * d) / d := by subst hx₁; wram_simp [hcz, hdd]
  have x₁ck : x₁.regs ck = K % d := by subst hx₁; wram_simp [hcz, hdd]
  have x₁zp : x₁.regs zp = f := by subst hx₁; wram_simp [hf]
  have x₁fr : x₁.regs frontier = f + 6 := by subst hx₁; wram_simp [hf]
  have x₁mem : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have x₁z : RatAt w x₁.mem f 0 (f + 6) := by
    refine RatVec.ratAt_zero hw ?_ ?_ ?_ ?_ ?_ ?_ (by omega) <;> (subst hx₁; wram_simp [hf])
  have x₁pV : x₁.regs pV = PV := by
    rw [g₁ pV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpV]
  have x₁pB : x₁.regs pB = PB := by
    rw [g₁ pB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpB]
  have x₁dd : x₁.regs dd = d := by
    rw [g₁ dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hdd]
  -- the gathered vector `u` at `f + 6`
  have hck : x₁.regs ck = (z.2.2 : ℕ) := by rw [x₁ck, z₃]
  have hV₁ : FVecAt w x₁.mem PV v f := hV.mono_mem fun a ha => x₁mem a ha
  wram_call (gather_exec x₁ z.2.2 hV₁ (by omega) x₁pV x₁nn x₁dd hck x₁one x₁fr (hfit.of_le (by omega)))
    with y₁ ⟨k₁, k₂, hU, hm₁, k₅⟩
  have y₁r : ∀ q : Fin 128, q ≠ col → q ≠ t → q ≠ s → q ≠ frontier → q ≠ idx → y₁.regs q = x₁.regs q := k₅
  have y₁pB : y₁.regs pB = PB := by rw [y₁r pB (by decide) (by decide) (by decide) (by decide) (by decide), x₁pB]
  have y₁three : y₁.regs three = 3 := by
    rw [y₁r three (by decide) (by decide) (by decide) (by decide) (by decide), x₁three]
  have y₁ci : y₁.regs ci = K / (d * d) := by
    rw [y₁r ci (by decide) (by decide) (by decide) (by decide) (by decide), x₁ci]
  have y₁beta : y₁.regs beta = radix w := by
    rw [y₁r beta (by decide) (by decide) (by decide) (by decide) (by decide),
      g₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by
    rw [y₁r half (by decide) (by decide) (by decide) (by decide) (by decide),
      g₁ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  -- the matrix `Bᵢ`
  rw [z₁] at hMi hzp
  have hPBi : PB + 3 + K / (d * d) < f := by omega
  obtain ⟨Mi, hMiv⟩ : ∃ v, x.mem (PB + 3 + K / (d * d)) = v := ⟨_, rfl⟩
  have m_Mi : y₁.mem (PB + 3 + K / (d * d)) = Mi := by rw [hm₁ _ (by omega), x₁mem _ hPBi, hMiv]
  have hf₁₅ : Fits w (PB + 3) := hfit.of_le (by omega)
  have hf₁₆ : Fits w (PB + 3 + K / (d * d)) := hfit.of_le (by omega)
  wram_exec [y₁pB, y₁three, y₁ci, m_Mi, k₁, y₁beta, y₁half, k₂]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₁ : x₂.regs mPm = Mi := by subst hx₂; wram_simp
  have e₂ : x₂.regs mPx = f + 6 := by subst hx₂; wram_simp
  have e₃ : x₂.regs mBeta = radix w := by subst hx₂; wram_simp
  have e₄ : x₂.regs mHalf = w / 2 := by subst hx₂; wram_simp
  have e₅ : x₂.regs mFrontier = f + 6 + (n + 1) := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 128, 103 ≤ q.val → q ≠ t → x₂.regs q = y₁.regs q := by
    intro q hq h₁
    have n₁ : q ≠ mPm := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  -- `Bᵢ u` by `MatVec`
  have hMi₂ : MatAt w x₂.mem Mi (B z.1) (f + 6 + (n + 1)) := by
    rw [em₂, ← hMiv]
    exact RatVec.matAt_mono (hMi.mono_mem (m' := y₁.mem) fun a ha => by rw [hm₁ a (by omega), x₁mem a ha])
      (by omega)
  have hU₂ : VecAt w x₂.mem (f + 6) (fun b => v (b, z.2.2)) (f + 6 + (n + 1)) := by rw [em₂]; exact hU
  wram_call (MatVec.exec hw (x₂.comap (natBank (k := 103) (n := 128) (by norm_num)))
    (M := B z.1) (v := fun b => v (b, z.2.2)) (f := f + 6 + (n + 1)) (β := β) (ℓ := ℓ) e₃ e₄ e₅
    (by show MatAt w x₂.mem (x₂.regs mPm) _ _; rw [e₁]; exact hMi₂)
    (by show VecAt w x₂.mem (x₂.regs mPx) _ _; rw [e₂]; exact hU₂)
    hBb hBd (fun b => hvb _) (fun b => hvd _) (hfit.of_le (by rw [hMV]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hW₂, hptr₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs mRes = f + 6 + (n + 1) := hres₂
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have hW₂' : VecAt w y₂.mem (f + 6 + (n + 1)) (B z.1 *ᵥ fun b => v (b, z.2.2)) F₃ := hF₃ ▸ hW₂
  have hhi₂' : F₃ ≤ f + 6 + (n + 1) + MV := by rw [← hMV]; exact hF₃ ▸ hhi₂
  have hWF : f + 6 + (n + 1) + m < F₃ := hW₂'.1
  clear hW₂ hhi₂
  have k₂' : ∀ q : Fin 128, 103 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have y₂r : ∀ q : Fin 128, 103 ≤ q.val → q ≠ t → q ≠ col → q ≠ s → q ≠ frontier → q ≠ idx →
      y₂.regs q = x₁.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [k₂' q hq, g₂ q hq h₁, y₁r q h₂ h₁ h₃ h₄ h₅]
  have y₂nm : y₂.regs nm = m := by
    rw [y₂r nm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁nm]
  have y₂dd : y₂.regs dd = d := by
    rw [y₂r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁dd]
  have y₂one : y₂.regs one = 1 := by
    rw [y₂r one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁one]
  have hf₁₇ : Fits w (m * d) := hfit.of_le (by omega)
  have hf₁₈ : Fits w (F₃ + 1) := hfit.of_le (by omega)
  have hf₁₉ : Fits w (F₃ + 1 + m * d) := hfit.of_le (by omega)
  -- the output vector
  wram_exec [hres₂', hF₃, y₂nm, y₂dd, y₂one]
  refine WP.name fun x₃ hx₃ => ?_
  have x₃r : ∀ q : Fin 128, q ≠ wv → q ≠ frontier → q ≠ res → q ≠ md → q ≠ base → x₃.regs q = y₂.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hx₃; wram_simp
  have x₃base : x₃.regs base = F₃ + 1 := by subst hx₃; wram_simp
  have x₃wv : x₃.regs wv = f + 6 + (n + 1) := by subst hx₃; wram_simp
  have x₃md : x₃.regs md = m * d := by subst hx₃; wram_simp
  have x₃res : x₃.regs res = F₃ := by subst hx₃; wram_simp
  have x₃fr : x₃.regs frontier = F₃ + 1 + m * d := by subst hx₃; wram_simp
  have x₃F : x₃.mem F₃ = m * d := by subst hx₃; wram_simp
  have x₃m : ∀ a, a ≠ F₃ → x₃.mem a = y₂.mem a := by intro a ha; subst hx₃; wram_simp
  have x₃zp : x₃.regs zp = f := by
    rw [x₃r zp (by decide) (by decide) (by decide) (by decide) (by decide),
      y₂r zp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁zp]
  have x₃cj : x₃.regs cj = (z.2.1 : ℕ) := by
    rw [x₃r cj (by decide) (by decide) (by decide) (by decide) (by decide),
      y₂r cj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁cj, z₂]
  have x₃dd : x₃.regs dd = d := by
    rw [x₃r dd (by decide) (by decide) (by decide) (by decide) (by decide), y₂dd]
  have x₃one : x₃.regs one = 1 := by
    rw [x₃r one (by decide) (by decide) (by decide) (by decide) (by decide), y₂one]
  wram_call (spread_exec x₃ x₃base x₃wv x₃zp x₃cj x₃dd x₃one x₃md hdpos (by omega)
    (hfit.of_le (by omega))) with y ⟨l₁, l₂, l₃⟩
  -- the result
  have hyfr : y.regs frontier = F₃ + 1 + m * d := by rw [l₃ frontier (by decide) (by decide) (by decide), x₃fr]
  have hmy : ∀ a < F₃, y.mem a = y₂.mem a := fun a ha => by rw [l₂ a (by omega), x₃m a (by omega)]
  have hmyf : ∀ a < f, y.mem a = x.mem a := fun a ha => by
    rw [hmy a (by omega), hmem₂ a (by omega), em₂, hm₁ a (by omega), x₁mem a ha]
  have hyz : RatAt w y.mem f 0 (F₃ + 1 + m * d) :=
    (x₁z.mono_mem fun a ha => by rw [hmy a (by omega), hmem₂ a (by omega), em₂, hm₁ a (by omega)]).mono
      (by omega)
  have hyW : ∀ i : Fin m, RatAt w y.mem (y₂.mem (f + 6 + (n + 1) + 1 + i))
      ((B z.1 *ᵥ fun b => v (b, z.2.2)) i) (F₃ + 1 + m * d) := fun i =>
    ((hW₂'.2.2 i).mono_mem fun a ha => hmy a ha).mono (by omega)
  refine ⟨by unfold time; omega, ?_, by omega, by rw [hal]; omega, hmyf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l₃ res (by decide) (by decide) (by decide), x₃res, hyfr]
    refine (fVecAt_iff_flatVal B z v).2 ⟨by omega, by rw [l₂ F₃ (by omega), x₃F], fun e => ?_⟩
    have hed : (e : ℕ) / d < m := div_lt_of_lt_mul' e.2
    have hcell : y.mem (F₃ + 1 + e) = if (e : ℕ) % d = (z.2.1 : ℕ) then
        y₂.mem (f + 6 + (n + 1) + 1 + e / d) else f := by
      rw [l₁ e e.2, x₃m _ (by omega)]
    rw [hcell, show e = ⟨(e : ℕ), e.2⟩ from rfl, flatVal_apply B z v e e.2]
    by_cases h : (e : ℕ) % d = (z.2.1 : ℕ)
    · rw [ite_eq_left h, ite_eq_left h]
      exact hyW ⟨e / d, div_lt_of_lt_mul' e.2⟩
    · rw [ite_eq_right h, ite_eq_right h]
      exact hyz
  · rw [l₃ pB (by decide) (by decide) (by decide), x₃r pB (by decide) (by decide) (by decide) (by decide)
      (by decide), y₂r pB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁pB]
  · rw [l₃ pV (by decide) (by decide) (by decide), x₃r pV (by decide) (by decide) (by decide) (by decide)
      (by decide), y₂r pV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁pV]
  · rw [l₃ cz (by decide) (by decide) (by decide), x₃r cz (by decide) (by decide) (by decide) (by decide)
      (by decide), y₂r cz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g₁ cz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcz, hK]
  · rw [l₃ dd (by decide) (by decide) (by decide), x₃dd]
  · rw [l₃ beta (by decide) (by decide) (by decide), x₃r beta (by decide) (by decide) (by decide) (by decide)
      (by decide), y₂r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · rw [l₃ half (by decide) (by decide) (by decide), x₃r half (by decide) (by decide) (by decide) (by decide)
      (by decide), y₂r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g₁ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]

/-- `BlowupMulVecW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 128 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {PB PV f p m n d β ℓ : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {z : Fin p × Fin d × Fin d}
    {v : Fin n × Fin d → ℚ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpB : x.regs (g pB) = PB) (hpV : x.regs (g pV) = PV)
    (hcz : x.regs (g cz) = FinEnum.equiv z) (hdd : x.regs (g dd) = d) (hB : RatFamAt w x.mem PB B f)
    (hV : FVecAt w x.mem PV v f) (hBb : ∀ a b, ratBits (B z.1 a b) ≤ β)
    (hBd : ∀ a b, ratDigits w (B z.1 a b) ≤ ℓ) (hvb : ∀ y, ratBits (v y) ≤ β)
    (hvd : ∀ y, ratDigits w (v y) ≤ ℓ) (hfit : Fits w (f + alloc m n d β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n d β ℓ) ∧
      FVecAt w y.mem (y.regs (g res)) (blowup B d z *ᵥ v) (y.regs (g frontier)) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc m n d β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pB) = PB ∧ y.regs (g pV) = PV ∧ y.regs (g cz) = FinEnum.equiv z ∧ y.regs (g dd) = d ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpB hpV hcz hdd hB hV hBb hBd hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-! ### Costs -/

/-- `RatDot.bodyTime` is monotone. -/
theorem dotBodyTime_mono {k k' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    RatDot.bodyTime k β ℓ ≤ RatDot.bodyTime k' β' ℓ' := by
  unfold RatDot.bodyTime
  have h₁ := RatVec.ratMul_time_mono (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hβ 1))
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hℓ 1))
  have h₂ := RatVec.ratAdd_time_mono
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hβ 1)) (Nat.add_le_add_right hk 1))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hℓ 1)) (Nat.add_le_add_right hk 1))
  omega

/-- `RatDot.bodyAlloc` is monotone. -/
theorem dotBodyAlloc_mono {k k' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    RatDot.bodyAlloc k β ℓ ≤ RatDot.bodyAlloc k' β' ℓ' := by
  unfold RatDot.bodyAlloc
  have h₁ := RatVec.ratMul_alloc_mono (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hβ 1))
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hℓ 1))
  have h₂ := RatVec.ratAdd_alloc_mono
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hβ 1)) (Nat.add_le_add_right hk 1))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hℓ 1)) (Nat.add_le_add_right hk 1))
  omega

/-- `MatVec.time` is monotone. -/
theorem matVecTime_mono {k k' l l' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hl : l ≤ l') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    MatVec.time k l β ℓ ≤ MatVec.time k' l' β' ℓ' := by
  unfold MatVec.time RatDot.coreTime
  have h₁ := Nat.mul_le_mul hl (Nat.add_le_add_right (dotBodyTime_mono hl hβ hℓ) 2)
  have h₂ := Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.add_le_add_right h₁ 28) 14)
  omega

/-- `MatVec.alloc` is monotone. -/
theorem matVecAlloc_mono {k k' l l' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hl : l ≤ l') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    MatVec.alloc k l β ℓ ≤ MatVec.alloc k' l' β' ℓ' := by
  unfold MatVec.alloc RatDot.alloc
  have h₁ := Nat.mul_le_mul hl (dotBodyAlloc_mono hl hβ hℓ)
  have h₂ := Nat.mul_le_mul hk (Nat.add_le_add_right h₁ 8)
  omega

/-- **`time` is monotone** in all its arguments. -/
theorem time_mono {m m' n n' d d' β β' ℓ ℓ' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') : time m n d β ℓ ≤ time m' n' d' β' ℓ' := by
  unfold time
  have h₁ := matVecTime_mono hm hn hβ hℓ
  have h₂ : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  omega

/-- **`alloc` is monotone** in all its arguments. -/
theorem alloc_mono {m m' n n' d d' β β' ℓ ℓ' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') : alloc m n d β ℓ ≤ alloc m' n' d' β' ℓ' := by
  unfold alloc
  have h₁ := matVecAlloc_mono hm hn hβ hℓ
  have h₂ : m * d ≤ m' * d' := Nat.mul_le_mul hm hd
  have h₃ : d * d ≤ d' * d' := Nat.mul_le_mul hd hd
  omega

/-- **Closed form of `time`**: `time m n d β ℓ ≤ 40074 (m + 1)(n + 1)³(d + 1)(β + 1)(ℓ + 1)²`. -/
theorem time_le (m n d β ℓ : ℕ) :
    time m n d β ℓ ≤ 40074 * ((m + 1) * (n + 1) ^ 3 * (d + 1) * (β + 1) * (ℓ + 1) ^ 2) := by
  obtain ⟨X, hX⟩ : ∃ X, (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 = X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hMV : MatVec.time m n β ℓ ≤ 40000 * X := by
    have := MatVec.time_le m n β ℓ
    rw [← hX]
    have e : 40000 * (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 =
        40000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2) := by ring
    omega
  have hY : (m + 1) * (n + 1) ^ 3 * (d + 1) * (β + 1) * (ℓ + 1) ^ 2 = X * (d + 1) := by rw [← hX]; ring
  have hXY : X ≤ X * (d + 1) := Nat.le_mul_of_pos_right X (by omega)
  have hn : n ≤ X := by
    rw [← hX]
    have : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h1 : 1 ≤ (m + 1) * (β + 1) * (ℓ + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 = (n + 1) ^ 3 * ((m + 1) * (β + 1) * (ℓ + 1) ^ 2) := by
      ring
    rw [e]
    nlinarith
  have hmd : m * d ≤ X * (d + 1) := by
    have hm : m ≤ X := by
      rw [← hX]
      have h1 : 1 ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have e : (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2 = (m + 1) * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1) ^ 2) := by
        ring
      rw [e]
      nlinarith
    exact Nat.mul_le_mul hm (by omega)
  have h₄ : 40074 * (X * (d + 1)) = 40000 * (X * (d + 1)) + 74 * (X * (d + 1)) := by ring
  have h₅ : 40000 * X ≤ 40000 * (X * (d + 1)) := Nat.mul_le_mul_left _ hXY
  unfold time
  rw [hY]
  omega

/-- **Closed form of `alloc`**: `alloc m n d β ℓ ≤ 1011 (m + 1)(n + 1)³(d + 1)²(β + 1)(ℓ + 1)`. -/
theorem alloc_le (m n d β ℓ : ℕ) :
    alloc m n d β ℓ ≤ 1011 * ((m + 1) * (n + 1) ^ 3 * (d + 1) ^ 2 * (β + 1) * (ℓ + 1)) := by
  obtain ⟨X, hX⟩ : ∃ X, (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) = X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hMV : MatVec.alloc m n β ℓ ≤ 1000 * X := by
    have := MatVec.alloc_le m n β ℓ
    rw [← hX]
    have e : 1000 * (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) = 1000 * ((m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1)) := by
      ring
    omega
  have hY : (m + 1) * (n + 1) ^ 3 * (d + 1) ^ 2 * (β + 1) * (ℓ + 1) = X * ((d + 1) * (d + 1)) := by
    rw [← hX]; ring
  have hDD : 1 ≤ (d + 1) * (d + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hXY : X ≤ X * ((d + 1) * (d + 1)) := Nat.le_mul_of_pos_right X (by omega)
  have hm : m ≤ X := by
    rw [← hX]
    have h1 : 1 ≤ (n + 1) ^ 3 * (β + 1) * (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) = (m + 1) * ((n + 1) ^ 3 * (β + 1) * (ℓ + 1)) := by ring
    rw [e]
    nlinarith
  have hn : n ≤ X := by
    rw [← hX]
    have : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h1 : 1 ≤ (m + 1) * (β + 1) * (ℓ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : (m + 1) * (n + 1) ^ 3 * (β + 1) * (ℓ + 1) = (n + 1) ^ 3 * ((m + 1) * (β + 1) * (ℓ + 1)) := by ring
    rw [e]
    nlinarith
  have hmd : m * d ≤ X * ((d + 1) * (d + 1)) :=
    Nat.mul_le_mul hm (by nlinarith)
  have hdd : d * d ≤ X * ((d + 1) * (d + 1)) :=
    (Nat.mul_le_mul (by omega : d ≤ d + 1) (by omega : d ≤ d + 1)).trans (by nlinarith)
  have h₄ : 1011 * (X * ((d + 1) * (d + 1))) =
      1000 * (X * ((d + 1) * (d + 1))) + 11 * (X * ((d + 1) * (d + 1))) := by ring
  have h₅ : 1000 * X ≤ 1000 * (X * ((d + 1) * (d + 1))) := Nat.mul_le_mul_left _ hXY
  unfold alloc
  rw [hY]
  omega

end BlowupMulVecW

end ShortestVectorLIP.WordRAM.IqsW
