import ShortestVectorLIP.WordRAM.IQS.BlowupView

/-!
# [IQS18] on the word RAM, VI: the matrix of the members of a blow-up family

The coefficients of a matrix of the blow-up `ℬ^{D}` are found by solving a linear system whose columns are the flattened
members `Bᵢ ⊗ E_{jk}` of the blow-up family (`ShrunkSubspace.coeffsOf`, through `blowupCoeffMatrix B D`). This module
writes `blowupCoeffMatrix B D` (`FMatAt`, the representation of the tables of the Bareiss finder) with the selection
program `SelMatW.core` of `BlowupSel.lean`: every entry is an entry of `B` or `0`. It proves no numbered lemma of the
paper.

## Layout

The rows of `blowupCoeffMatrix B D` are indexed by `(Fin m × Fin D) × (Fin n × Fin D)` and its columns by
`Fin p × Fin D × Fin D`, both enumerated lexicographically (`Layout.lean`): row `r` is `((a, j₁), (b, k₁))` with
`a = r / (n D) / D`, `j₁ = r / (n D) % D`, `b = r % (n D) / D`, `k₁ = r % (n D) % D` (`coeffRow_decode`), and column `c`
is `(i, j, k)` with `i = c / D²`, `j = c % D² / D`, `k = c % D` (`coeffCol_decode`). The entry is `B i a b` if
`j₁ = j` and `k₁ = k`, and `0` otherwise (`blowupCoeffMatrix_apply_flat`).

## The program

`CoeffMatW.program` (40 registers): the rational `0`, the dimensions `n D`, `D²`, `K = m D · n D`, `L = p D²` from the
header of `B` and `D` in `dd`, then `SelMatW.core coeffSel`. The selector `coeffSel` decodes `r` and `c` with seven
divisions and remainders, compares `j₁ = j` and `k₁ = k`, and loads the pointer of `B i a b`, within `21`
instructions.

## Costs

`CoeffMatW.time p m n D = coreTime K L 21 + 28` instructions; `CoeffMatW.alloc p m n D = K L + K + L + n D + D² +
m D + 8` cells (an upper bound: the frontier advances by `K L + 8`; the other terms keep the products of the prologue
below the bound).

## Main results

* `coeffRow_decode`, `coeffCol_decode`, `blowupCoeffMatrix_apply_flat`: the layout.
* `CoeffMatW.exec`: `FMatAt (blowupCoeffMatrix B D)`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### The layout -/

section Decode

/-- `(a D + j) / D = a` and `(a D + j) % D = j` for `j < D`. -/
theorem rowMajor_div_mod' {a j D : ℕ} (hj : j < D) : (a * D + j) / D = a ∧ (a * D + j) % D = j :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < D), Nat.div_eq_of_lt hj, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩

/-- **The rows of `blowupCoeffMatrix`**: row `r` of `(Fin m × Fin D) × (Fin n × Fin D)` is
`((r / (n D) / D, r / (n D) % D), (r % (n D) / D, r % (n D) % D))`. -/
theorem coeffRow_decode {m n D : ℕ} (r : ℕ) (hr : r < FinEnum.card ((Fin m × Fin D) × (Fin n × Fin D))) :
    ((FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin D) × (Fin n × Fin D)).1.1 : ℕ) = r / (n * D) / D ∧
      ((FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin D) × (Fin n × Fin D)).1.2 : ℕ) = r / (n * D) % D ∧
      ((FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin D) × (Fin n × Fin D)).2.1 : ℕ) = r % (n * D) / D ∧
      ((FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin D) × (Fin n × Fin D)).2.2 : ℕ) = r % (n * D) % D := by
  obtain ⟨x, hx⟩ : ∃ x : (Fin m × Fin D) × (Fin n × Fin D), FinEnum.equiv.symm ⟨r, hr⟩ = x := ⟨_, rfl⟩
  rw [hx]
  have h0 : (FinEnum.equiv x : ℕ) = r := by rw [← hx, Equiv.apply_symm_apply]
  have h1 : r = (FinEnum.equiv x.1 : ℕ) * (n * D) + FinEnum.equiv x.2 := by
    have := finEnum_equiv_prod_val x.1 x.2
    rw [Prod.mk.eta, h0] at this
    rw [this]
    exact congrArg (fun c => (FinEnum.equiv x.1 : ℕ) * c + FinEnum.equiv x.2) (finEnum_card_fin_prod n D)
  have h2 := finEnum_equiv_fin_prod_val x.1.1 x.1.2
  have h3 := finEnum_equiv_fin_prod_val x.2.1 x.2.2
  rw [Prod.mk.eta] at h2 h3
  have hlt : (FinEnum.equiv x.2 : ℕ) < n * D := lt_of_lt_of_eq (FinEnum.equiv x.2).2 (finEnum_card_fin_prod n D)
  obtain ⟨q₁, q₂⟩ := rowMajor_div_mod' (a := (FinEnum.equiv x.1 : ℕ)) hlt
  rw [← h1] at q₁ q₂
  obtain ⟨a₁, a₂⟩ := rowMajor_div_mod' (a := (x.1.1 : ℕ)) x.1.2.2
  obtain ⟨b₁, b₂⟩ := rowMajor_div_mod' (a := (x.2.1 : ℕ)) x.2.2.2
  rw [← h2, ← q₁] at a₁ a₂
  rw [← h3, ← q₂] at b₁ b₂
  exact ⟨a₁.symm, a₂.symm, b₁.symm, b₂.symm⟩

/-- **The columns of `blowupCoeffMatrix`**: column `c` of `Fin p × Fin D × Fin D` is `(c / D², c % D² / D, c % D)`. -/
theorem coeffCol_decode {p D : ℕ} (c : ℕ) (hc : c < FinEnum.card (Fin p × Fin D × Fin D)) :
    ((FinEnum.equiv.symm ⟨c, hc⟩ : Fin p × Fin D × Fin D).1 : ℕ) = c / (D * D) ∧
      ((FinEnum.equiv.symm ⟨c, hc⟩ : Fin p × Fin D × Fin D).2.1 : ℕ) = c % (D * D) / D ∧
      ((FinEnum.equiv.symm ⟨c, hc⟩ : Fin p × Fin D × Fin D).2.2 : ℕ) = c % D := by
  obtain ⟨y, hy⟩ : ∃ y : Fin p × Fin D × Fin D, FinEnum.equiv.symm ⟨c, hc⟩ = y := ⟨_, rfl⟩
  rw [hy]
  have h0 : (FinEnum.equiv y : ℕ) = c := by rw [← hy, Equiv.apply_symm_apply]
  have h1 := finEnum_equiv_fin_prod3_val y.1 y.2.1 y.2.2
  simp only [Prod.mk.eta] at h1
  rw [h0] at h1
  have hk := y.2.2.2
  have hj := y.2.1.2
  have hjk : (y.2.1 : ℕ) * D + y.2.2 < D * D := by
    have := Nat.mul_le_mul_right D hj
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨c₁, c₂⟩ := rowMajor_div_mod' (a := (y.1 : ℕ)) hjk
  obtain ⟨d₁, d₂⟩ := rowMajor_div_mod' (a := (y.2.1 : ℕ)) hk
  rw [← h1] at c₁ c₂
  have e : c % D = c % (D * D) % D := (Nat.mod_mod_of_dvd c (Dvd.intro_left D rfl)).symm
  refine ⟨c₁.symm, ?_, ?_⟩
  · rw [c₂, d₁]
  · rw [e, c₂, d₂]

/-- The entries of `blowupCoeffMatrix B D`: `B i a b` if `j₁ = j` and `k₁ = k`, and `0` otherwise. -/
theorem blowupCoeffMatrix_apply' {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ) (a : Fin m)
    (j₁ : Fin D) (b : Fin n) (k₁ : Fin D) (i : Fin p) (j k : Fin D) :
    blowupCoeffMatrix B D ((a, j₁), (b, k₁)) (i, j, k) = if (j₁ : ℕ) = j ∧ (k₁ : ℕ) = k then B i a b else 0 := by
  simp only [blowupCoeffMatrix, blowup, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases h : (j₁ : ℕ) = j ∧ (k₁ : ℕ) = k
  · rw [ite_eq_left h, ite_eq_left ⟨Fin.ext h.1.symm, Fin.ext h.2.symm⟩, mul_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨congrArg Fin.val h'.1.symm, congrArg Fin.val h'.2.symm⟩),
      mul_zero]

/-- **The entries of `blowupCoeffMatrix B D` in the flattened layout.** -/
theorem blowupCoeffMatrix_apply_flat {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ) (r c : ℕ)
    (hr : r < FinEnum.card ((Fin m × Fin D) × (Fin n × Fin D))) (hc : c < FinEnum.card (Fin p × Fin D × Fin D)) :
    blowupCoeffMatrix B D (FinEnum.equiv.symm ⟨r, hr⟩) (FinEnum.equiv.symm ⟨c, hc⟩) =
      if r / (n * D) % D = c % (D * D) / D ∧ r % (n * D) % D = c % D then
        B (FinEnum.equiv.symm ⟨c, hc⟩ : Fin p × Fin D × Fin D).1
          (FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin D) × (Fin n × Fin D)).1.1
          (FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin D) × (Fin n × Fin D)).2.1
      else 0 := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := coeffRow_decode (m := m) (n := n) (D := D) r hr
  obtain ⟨c₁, c₂, c₃⟩ := coeffCol_decode (p := p) (D := D) c hc
  set x := (FinEnum.equiv.symm ⟨r, hr⟩ : (Fin m × Fin D) × (Fin n × Fin D))
  set y := (FinEnum.equiv.symm ⟨c, hc⟩ : Fin p × Fin D × Fin D)
  have := blowupCoeffMatrix_apply' B D x.1.1 x.1.2 x.2.1 x.2.2 y.1 y.2.1 y.2.2
  simp only [Prod.mk.eta] at this
  rw [this, r₂, r₄, c₂, c₃]

end Decode

/-! ### The program -/

namespace CoeffMatW

open SelMatW

/-- Input: `D`. -/
abbrev dd : Fin 40 := 28
/-- `n D`. -/
abbrev nD : Fin 40 := 29
/-- `D²`. -/
abbrev dd2 : Fin 40 := 30
/-- Selector scratch. -/
abbrev s4 : Fin 40 := 36
/-- Selector scratch. -/
abbrev s5 : Fin 40 := 37
/-- Selector scratch. -/
abbrev s6 : Fin 40 := 38
/-- Selector scratch. -/
abbrev s7 : Fin 40 := 39

/-- The selector of `blowupCoeffMatrix B D`: decode row `r` and column `c`, compare `j₁ = j` and `k₁ = k`, and load
the pointer of `B i a b`, or select the rational `0`. -/
def coeffSel : Code .standard 40 := ram[
  s0 ← ii / nD; s1 ← ii % nD; s2 ← s0 % dd; s3 ← s1 % dd; s4 ← jj % dd2; s4 ← s4 / dd; s5 ← jj % dd;
  if s2 = s4 then [
    if s3 = s5 then [
      s0 ← s0 / dd; s1 ← s1 / dd; s6 ← jj / dd2; s7 ← #3; s7 ← pb + s7; s7 ← s7 + s6; s7 ← *s7;
      s0 ← s0 * nb; s0 ← s0 + s1; s0 ← s0 + two; s0 ← s7 + s0; ptr ← *s0 ]
    else [ ptr ← zp ] ]
  else [ ptr ← zp ] ]

/-- **The matrix `blowupCoeffMatrix B D`**, for the family `B` at `pb` and `D` in `dd`. -/
def program : Code .standard 40 := ram[
  ⟪zeroInit⟫;
  t ← pb + one; s0 ← *t; t ← pb + two; nb ← *t; s1 ← *pb;
  nD ← nb * dd; dd2 ← dd * dd; nr ← s0 * dd; nr ← nr * nD; nc ← s1 * dd2;
  ⟪core coeffSel⟫ ]

/-- The number of rows `m D · n D`. -/
abbrev rows (m n D : ℕ) : ℕ := m * D * (n * D)

/-- The number of columns `p D²`. -/
abbrev cols (p D : ℕ) : ℕ := p * (D * D)

/-- The instruction bound. -/
def time (p m n D : ℕ) : ℕ := coreTime (rows m n D) (cols p D) 21 + 28

/-- The cells allocated at the frontier (an upper bound). -/
def alloc (p m n D : ℕ) : ℕ :=
  rows m n D * cols p D + rows m n D + cols p D + n * D + D * D + m * D + 8

/-- `time` is monotone. -/
theorem time_mono {p p' m m' n n' D D' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hD : D ≤ D') :
    time p m n D ≤ time p' m' n' D' := by
  unfold time
  have h1 : rows m n D ≤ rows m' n' D' :=
    Nat.mul_le_mul (Nat.mul_le_mul hm hD) (Nat.mul_le_mul hn hD)
  have h2 : cols p D ≤ cols p' D' := Nat.mul_le_mul hp (Nat.mul_le_mul hD hD)
  have := coreTime_mono h1 h2 (le_refl 21)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {p p' m m' n n' D D' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hD : D ≤ D') :
    alloc p m n D ≤ alloc p' m' n' D' := by
  unfold alloc
  have h1 : rows m n D ≤ rows m' n' D' :=
    Nat.mul_le_mul (Nat.mul_le_mul hm hD) (Nat.mul_le_mul hn hD)
  have h2 : cols p D ≤ cols p' D' := Nat.mul_le_mul hp (Nat.mul_le_mul hD hD)
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : n * D ≤ n' * D' := Nat.mul_le_mul hn hD
  have h5 : D * D ≤ D' * D' := Nat.mul_le_mul hD hD
  have h6 : m * D ≤ m' * D' := Nat.mul_le_mul hm hD
  omega

/-- The rows of the table, as natural numbers. -/
theorem card_rows (m n D : ℕ) : FinEnum.card ((Fin m × Fin D) × (Fin n × Fin D)) = rows m n D := by
  rw [finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin_prod]

/-- The columns of the table, as natural numbers. -/
theorem card_cols (p D : ℕ) : FinEnum.card (Fin p × Fin D × Fin D) = cols p D := by
  rw [finEnum_card_prod, finEnum_card_fin, finEnum_card_fin_prod]

/-- The table of `blowupCoeffMatrix B D` indexed by natural numbers. -/
def flatVal {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ) :
    Matrix (Fin (rows m n D)) (Fin (cols p D)) ℚ :=
  fun r c => blowupCoeffMatrix B D (FinEnum.equiv.symm (Fin.cast (card_rows m n D).symm r))
    (FinEnum.equiv.symm (Fin.cast (card_cols p D).symm c))

/-- `FMatAt (blowupCoeffMatrix B D)` is the table `flatVal B D`. -/
theorem fMatAt_iff_flatVal {w : ℕ} {mem : ℕ → ℕ} {q f p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (D : ℕ) : FMatAt w mem q (blowupCoeffMatrix B D) f ↔ MatAt w mem q (flatVal B D) f :=
  matAt_congr_dims (card_rows m n D) (card_cols p D) fun i j => by
    simp only [Matrix.submatrix_apply, flatVal, Fin.cast_cast, Fin.cast_eq_self]

/-- **The contract of the selector.** -/
theorem coeffSel_spec {w : ℕ} (x : Data 40) {M₀ : ℕ → ℕ} {PB Z f p m n D : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} (hpb : x.regs pb = PB) (hzp : x.regs zp = Z) (htwo : x.regs two = 2)
    (hnb : x.regs nb = n) (hdd : x.regs dd = D) (hnD : x.regs nD = n * D) (hdd2 : x.regs dd2 = D * D)
    (hB : RatFamAt w M₀ PB B f) (hZ : RatAt w M₀ Z 0 f) (hfit : Fits w (f + rows m n D + cols p D)) :
    SelSpec w coeffSel x M₀ f (rows m n D) (cols p D) 21 (flatVal B D) := by
  intro y r c hr hc hii hjj hy hmem
  have rr : ∀ q : Fin 40, q.val < 32 → q ∉ coreRegs → y.regs q = x.regs q := hy
  have r_pb : y.regs pb = PB := by rw [rr pb (by decide) (by decide), hpb]
  have r_zp : y.regs zp = Z := by rw [rr zp (by decide) (by decide), hzp]
  have r_two : y.regs two = 2 := by rw [rr two (by decide) (by decide), htwo]
  have r_nb : y.regs nb = n := by rw [rr nb (by decide) (by decide), hnb]
  have r_dd : y.regs dd = D := by rw [rr dd (by decide) (by decide), hdd]
  have r_nD : y.regs nD = n * D := by rw [rr nD (by decide) (by decide), hnD]
  have r_dd2 : y.regs dd2 = D * D := by rw [rr dd2 (by decide) (by decide), hdd2]
  have hnDpos : 0 < n * D := by
    rcases Nat.eq_zero_or_pos (n * D) with h0 | h0
    · simp only [rows, h0, Nat.mul_zero] at hr; omega
    · exact h0
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.mul_zero] at hnDpos; omega
    · exact h0
  have hDD : 0 < D * D := Nat.mul_pos hDpos hDpos
  -- the decoded indices
  have hr' : r < FinEnum.card ((Fin m × Fin D) × (Fin n × Fin D)) := by rw [card_rows]; exact hr
  have hc' : c < FinEnum.card (Fin p × Fin D × Fin D) := by rw [card_cols]; exact hc
  obtain ⟨r₁, -, r₃, -⟩ := coeffRow_decode (m := m) (n := n) (D := D) r hr'
  obtain ⟨c₁, -, -⟩ := coeffCol_decode (p := p) (D := D) c hc'
  set xr := (FinEnum.equiv.symm ⟨r, hr'⟩ : (Fin m × Fin D) × (Fin n × Fin D)) with hxr
  set yc := (FinEnum.equiv.symm ⟨c, hc'⟩ : Fin p × Fin D × Fin D) with hyc
  have hval : flatVal B D ⟨r, hr⟩ ⟨c, hc⟩ = if r / (n * D) % D = c % (D * D) / D ∧ r % (n * D) % D = c % D then
      B yc.1 xr.1.1 xr.2.1 else 0 := by
    have := blowupCoeffMatrix_apply_flat B D r c hr' hc'
    simp only [flatVal, Fin.cast_mk]
    exact this
  have hdivs : r / (n * D) ≤ r ∧ r % (n * D) ≤ r ∧ r / (n * D) % D ≤ r ∧ r % (n * D) % D ≤ r ∧
      c % (D * D) ≤ c ∧ c % (D * D) / D ≤ c ∧ c % D ≤ c ∧ r / (n * D) / D ≤ r ∧ r % (n * D) / D ≤ r ∧
      c / (D * D) ≤ c := by
    refine ⟨Nat.div_le_self _ _, Nat.mod_le _ _, (Nat.mod_le _ _).trans (Nat.div_le_self _ _),
      (Nat.mod_le _ _).trans (Nat.mod_le _ _), Nat.mod_le _ _, (Nat.div_le_self _ _).trans (Nat.mod_le _ _),
      Nat.mod_le _ _, (Nat.div_le_self _ _).trans (Nat.div_le_self _ _),
      (Nat.div_le_self _ _).trans (Nat.mod_le _ _), Nat.div_le_self _ _⟩
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩ := hdivs
  have hf₁ : Fits w (r / (n * D)) := hfit.of_le (by omega)
  have hf₂ : Fits w (r % (n * D)) := hfit.of_le (by omega)
  have hf₃ : Fits w (r / (n * D) % D) := hfit.of_le (by omega)
  have hf₄ : Fits w (r % (n * D) % D) := hfit.of_le (by omega)
  have hf₅ : Fits w (c % (D * D)) := hfit.of_le (by omega)
  have hf₆ : Fits w (c % (D * D) / D) := hfit.of_le (by omega)
  have hf₇ : Fits w (c % D) := hfit.of_le (by omega)
  unfold coeffSel
  by_cases hin : r / (n * D) % D = c % (D * D) / D ∧ r % (n * D) % D = c % D
  · obtain ⟨h₁, h₂⟩ := hin
    rw [hval, ite_eq_left ⟨h₁, h₂⟩]
    obtain ⟨e₁, e₂', e₃'⟩ := famEntry hB yc.1 xr.1.1 xr.2.1
    rw [c₁] at e₁ e₂' e₃'
    rw [r₁, r₃] at e₂' e₃'
    have m₁ : y.mem (PB + 3 + c / (D * D)) = M₀ (PB + 3 + c / (D * D)) := hmem _ e₁
    have m₂ : y.mem (M₀ (PB + 3 + c / (D * D)) + (r / (n * D) / D * n + r % (n * D) / D + 2)) =
        M₀ (M₀ (PB + 3 + c / (D * D)) + (r / (n * D) / D * n + r % (n * D) / D + 2)) := hmem _ e₂'
    have hf₈ : Fits w (r / (n * D) / D) := hfit.of_le (by omega)
    have hf₉ : Fits w (r % (n * D) / D) := hfit.of_le (by omega)
    have hf₁₀ : Fits w (c / (D * D)) := hfit.of_le (by omega)
    have hf₁₁ : Fits w 3 := hfit.of_le (by omega)
    have hf₁₂ : Fits w (PB + 3) := hfit.of_le (by omega)
    have hf₁₃ : Fits w (PB + 3 + c / (D * D)) := hfit.of_le (by omega)
    have hf₁₄ : Fits w (r / (n * D) / D * n) := hfit.of_le (by omega)
    have hf₁₅ : Fits w (r / (n * D) / D * n + r % (n * D) / D) := hfit.of_le (by omega)
    have hf₁₆ : Fits w (r / (n * D) / D * n + r % (n * D) / D + 2) := hfit.of_le (by omega)
    have hf₁₇ : Fits w (M₀ (PB + 3 + c / (D * D)) + (r / (n * D) / D * n + r % (n * D) / D + 2)) :=
      hfit.of_le (by omega)
    wram_exec [hii, hjj, r_nD, r_dd, r_dd2, h₁, h₂, r_pb, r_nb, r_two, m₁, m₂]
    refine ⟨rfl, fun q hq hp => ?_, ?_⟩
    · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 ∧ q ≠ s4 ∧ q ≠ s5 ∧ q ≠ s6 ∧ q ≠ s7 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hq'
      wram_simp
    · wram_simp
      exact e₃'
  · rw [hval, ite_eq_right hin]
    by_cases h₁ : r / (n * D) % D = c % (D * D) / D
    · have h₂ : ¬ r % (n * D) % D = c % D := fun h₂ => hin ⟨h₁, h₂⟩
      wram_exec [hii, hjj, r_nD, r_dd, r_dd2, h₁, h₂, r_zp]
      refine ⟨rfl, fun q hq hp => ?_, ?_⟩
      · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 ∧ q ≠ s4 ∧ q ≠ s5 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
        obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hq'
        wram_simp
      · wram_simp
        exact hZ
    · wram_exec [hii, hjj, r_nD, r_dd, r_dd2, h₁, r_zp]
      refine ⟨rfl, fun q hq hp => ?_, ?_⟩
      · have hq' : q ≠ s0 ∧ q ≠ s1 ∧ q ≠ s2 ∧ q ≠ s3 ∧ q ≠ s4 ∧ q ≠ s5 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hq)
        obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hq'
        wram_simp
      · wram_simp
        exact hZ

/-- **The matrix of the members of a blow-up family on the word RAM.** For a family `B` of `p` rational `m × n`
matrices at `pb` (`RatFamAt`) below the frontier `f` and `D` in `dd`, the program writes `blowupCoeffMatrix B D`
(`FMatAt`), whose entries point to entries of `B` or to one rational `0`, and leaves its address in `res`, within
`time p m n D` instructions and `alloc p m n D` cells. Memory below `f`, `pb` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {PB f p m n D : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    (hf : x.regs frontier = f) (hpb : x.regs pb = PB) (hdd : x.regs dd = D) (hB : RatFamAt w x.mem PB B f)
    (hfit : Fits w (f + alloc p m n D)) :
    ∃ y, ExecWithin w program x y (time p m n D) ∧
      FMatAt w y.mem (y.regs res) (blowupCoeffMatrix B D) (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc p m n D ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pb = PB ∧
      y.regs dd = D := by
  unfold alloc at hfit
  have hB' := hB
  obtain ⟨hPf, hmp, hmm, hmn, -⟩ := hB'
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (zeroInit_exec hw x hf (hfit.of_le (by omega))) with y₁ ⟨c₁, c₂, c₃, c₄, hz, hm₁, hr₁⟩
  have r_pb : y₁.regs pb = PB := by rw [hr₁ pb (by decide), hpb]
  have r_dd : y₁.regs dd = D := by rw [hr₁ dd (by decide), hdd]
  have hf₁ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PB + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (n * D) := hfit.of_le (by omega)
  have hf₄ : Fits w (D * D) := hfit.of_le (by omega)
  have hf₅ : Fits w (m * D) := hfit.of_le (by omega)
  have hf₆ : Fits w (rows m n D) := hfit.of_le (by omega)
  have hf₇ : Fits w (cols p D) := hfit.of_le (by omega)
  have m₁ : y₁.mem PB = p := by rw [hm₁ _ (by omega), hmp]
  have m₂ : y₁.mem (PB + 1) = m := by rw [hm₁ _ (by omega), hmm]
  have m₃ : y₁.mem (PB + 2) = n := by rw [hm₁ _ (by omega), hmn]
  wram_exec [r_pb, c₁, c₂, m₁, m₂, m₃, r_dd]
  refine WP.name fun y₂ hy₂ => ?_
  have d₁ : ∀ q : Fin 40, q ≠ t → q ≠ s0 → q ≠ nb → q ≠ s1 → q ≠ nD → q ≠ dd2 → q ≠ nr → q ≠ nc →
      y₂.regs q = y₁.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by subst hy₂; wram_simp
  have d₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have d₃ : y₂.regs nr = rows m n D := by subst hy₂; wram_simp [r_pb, c₁, m₂, m₃, r_dd]
  have d₄ : y₂.regs nc = cols p D := by subst hy₂; wram_simp [r_pb, m₁, r_dd]
  have d₅ : y₂.regs nb = n := by subst hy₂; wram_simp [r_pb, c₂, m₃]
  have d₆ : y₂.regs nD = n * D := by subst hy₂; wram_simp [r_pb, c₂, m₃, r_dd]
  have d₇ : y₂.regs dd2 = D * D := by subst hy₂; wram_simp [r_dd]
  have k : ∀ q : Fin 40, q ≠ t → q ≠ s0 → q ≠ nb → q ≠ s1 → q ≠ nD → q ≠ dd2 → q ≠ nr → q ≠ nc →
      q ∉ zeroRegs → y₂.regs q = x.regs q := fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by
    rw [d₁ q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, hr₁ q h₉]
  have k_pb : y₂.regs pb = PB := by
    rw [k pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpb]
  have k_dd : y₂.regs dd = D := by
    rw [k dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hdd]
  have k_zp : y₂.regs zp = f := by
    rw [d₁ zp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), c₃]
  have k_one : y₂.regs one = 1 := by
    rw [d₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), c₁]
  have k_two : y₂.regs two = 2 := by
    rw [d₁ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), c₂]
  have k_fr : y₂.regs frontier = f + 6 := by
    rw [d₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), c₄]
  have hB₂ : RatFamAt w y₂.mem PB B (f + 6) := by
    rw [d₂]; exact (hB.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hz₂ : RatAt w y₂.mem f 0 (f + 6) := by rw [d₂]; exact hz
  wram_call (core_exec coeffSel y₂ (M₀ := y₂.mem) (f := f + 6) k_fr le_rfl d₃ d₄ k_one k_two
    (fun _ _ => rfl) (coeffSel_spec y₂ k_pb k_zp k_two d₅ k_dd d₆ d₇ hB₂ hz₂ (hfit.of_le (by omega)))
    (hfit.of_le (by omega))) with y ⟨k₁, k₂, k₃, k₄, k₅⟩
  refine ⟨by unfold time; omega, by rw [k₁]; exact (fMatAt_iff_flatVal B D).2 k₂, by omega,
    by unfold alloc; omega, fun a ha => by rw [k₄ a (by omega), d₂, hm₁ a ha], ?_, ?_⟩
  · rw [k₅ pb (by decide) (by decide), k_pb]
  · rw [k₅ dd (by decide) (by decide), k_dd]

/-- `CoeffMatW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {PB f p m n D : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} (hf : x.regs (g frontier) = f)
    (hpb : x.regs (g pb) = PB) (hdd : x.regs (g dd) = D) (hB : RatFamAt w x.mem PB B f)
    (hfit : Fits w (f + alloc p m n D)) :
    ∃ y, ExecWithin w (program.rename g) x y (time p m n D) ∧
      FMatAt w y.mem (y.regs (g res)) (blowupCoeffMatrix B D) (y.regs (g frontier)) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc p m n D ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pb) = PB ∧
      y.regs (g dd) = D ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hpb hdd hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end CoeffMatW

end ShortestVectorLIP.WordRAM.IqsW
