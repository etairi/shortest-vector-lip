import ShortestVectorLIP.WordRAM.IQS.EvSum

/-!
# [IQS18] on the word RAM: the entries of the evaluated matrices as sums of terms

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The word-RAM program computes every entry of the matrix
of a code vector at a grid point `(a, b)` (`iqsEvAt`) as one sum `Σ_t (F₁ F₂ F₃ F₄)(t) • ζ_d^{row t}` (`SumProdW`).
This module defines the terms and proves the equalities with the Level-F values. It proves no numbered lemma of the
paper.

For the entry `e` of the flat matrix (`evFlat`), with `x = evX e`, `y = evY e` and `h = x₂ − y₂` in `Fin d`:

* **line 5** (`iqsEv1`), `t = (i d + q₁) d + j'` over `Fin (p d d)`, `j = iqsIdx⁻¹ (i, q₁, h)`: `F₁ = Bᵢ[x₁, y₁]`,
  `F₂ = a^{q₁}` or `a^{q₁} b`, and for an input code `F₃ = a^{d−1−q₁}` or `a^{d−1−q₁} b`, `F₄ = Yᵢ[j', j' − h]`,
  row `((d−1) q₁ j' mod d + q₁ x₂ mod d) mod d`; for the candidate `k`, `F₃ = k`, `F₄ = d a^{d−1} b` at `j' = 0` and
  `0` elsewhere, row `q₁ x₂ mod d` (`iqsEv1_eq_terms`);
* **line 8** (`iqsEv2`), `t = i d + g` over `Fin (p d)`, `j = iqsIdx⁻¹ (i, x₂, y₂)`: `F₁ = Bᵢ[x₁, y₁]`, `F₄ = 1`, and
  for an input code `F₂ = Yᵢ[g, h]`, `F₃ = a^g` or `a^g b`, row `g x₂ mod d`; for the candidate `k`, `F₂ = k`,
  `F₃ = 1` at `g = 0` and `0` elsewhere, row `0` (`iqsEv2_eq_terms`).

The first factors of line 5 collapse the sum over the codes to the codes with `q₂ = h`, those of line 8 to the codes
with `(q₁, q₂) = (x₂, y₂)`, so the sums have `p d²` and `p d` terms.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open ShortestVectorLIP.ShrunkSubspace Matrix

/-! ### Rotations -/

section Rot

variable {d : ℕ}

/-- `cycRot` is additive. -/
theorem cycRot_sum {ι : Type*} (s : Finset ι) (f : ι → CycVec d) (t : ℕ) :
    cycRot (∑ j ∈ s, f j) t = ∑ j ∈ s, cycRot (f j) t := by
  simp only [cycRot, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- `cycRot` is homogeneous. -/
theorem cycRot_smul (q : ℚ) (v : CycVec d) (t : ℕ) : cycRot (q • v) t = q • cycRot v t := by
  simp only [cycRot, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

variable [NeZero d]

/-- The rotation of a power of `ζ_d`. -/
theorem cycRot_cycZetaPow (e t : ℕ) : cycRot (cycZetaPow d e) t = cycZetaPow d ((e + t) % d) := by
  apply toCyc_injective d
  rw [toCyc_cycRot, toCyc_cycZetaPow, ← cycZetaPow_mod, toCyc_cycZetaPow, pow_add]

/-- A rational number is its multiple of `ζ_d^0`. -/
theorem cycOfRat_eq_smul_cycZetaPow (q : ℚ) : (cycOfRat q : CycVec d) = q • cycZetaPow d 0 := by
  apply toCyc_injective d
  rw [toCyc_smul, toCyc_cycOfRat, toCyc_cycZetaPow, pow_zero, Algebra.smul_def, mul_one]

/-- The rotation of a rational number. -/
theorem cycRot_cycOfRat (q : ℚ) (t : ℕ) : cycRot (cycOfRat q : CycVec d) t = q • cycZetaPow d (t % d) := by
  rw [cycOfRat_eq_smul_cycZetaPow, cycRot_smul, cycRot_cycZetaPow, Nat.zero_add]

end Rot

/-! ### Flat indices -/

section Flat

/-- `(finProdFinEquiv (u, v)).divNat = u`. -/
theorem finProdFinEquiv_divNat {a b : ℕ} (u : Fin a) (v : Fin b) : (finProdFinEquiv (u, v)).divNat = u := by
  have := finProdFinEquiv.symm_apply_apply (u, v)
  rw [finProdFinEquiv_symm_apply] at this
  exact congrArg Prod.fst this

/-- `(finProdFinEquiv (u, v)).modNat = v`. -/
theorem finProdFinEquiv_modNat {a b : ℕ} (u : Fin a) (v : Fin b) : (finProdFinEquiv (u, v)).modNat = v := by
  have := finProdFinEquiv.symm_apply_apply (u, v)
  rw [finProdFinEquiv_symm_apply] at this
  exact congrArg Prod.snd this

/-- A sum over `Fin (a b)` as a double sum. -/
theorem sum_finMul {M : Type*} [AddCommMonoid M] {a b : ℕ} (G : Fin (a * b) → M) :
    ∑ t, G t = ∑ u : Fin a, ∑ v : Fin b, G (finProdFinEquiv (u, v)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

/-- The row `x = (r / d, r mod d)` of the entry `e = r (n d) + s` of the flat matrix. -/
def evX {m d n : ℕ} (e : Fin (m * d * (n * d))) : Fin m × Fin d := (e.divNat.divNat, e.divNat.modNat)

/-- The column `y = (s / d, s mod d)` of the entry `e = r (n d) + s` of the flat matrix. -/
def evY {m d n : ℕ} (e : Fin (m * d * (n * d))) : Fin n × Fin d := (e.modNat.divNat, e.modNat.modNat)

/-- The shift `h = x₂ − y₂` in `Fin d`. -/
def evH {m d n : ℕ} (e : Fin (m * d * (n * d))) : Fin d := (evX e).2 - (evY e).2

/-- **The flat matrix is the matrix of its entries at the flat indices.** -/
theorem tabMat_evXY {m d n : ℕ} (M : Matrix (Fin m × Fin d) (Fin n × Fin d) (CycVec d)) :
    TabW.tabMat (fun e : Fin (m * d * (n * d)) => M (evX e) (evY e)) = evFlat M := by
  funext r s
  have he : (⟨r * (n * d) + s, flat_index_lt r s⟩ : Fin (m * d * (n * d))) = finProdFinEquiv (r, s) :=
    Fin.ext (by simp [finProdFinEquiv]; ring)
  simp only [TabW.tabMat, evFlat_apply, he, evX, evY, finProdFinEquiv_divNat, finProdFinEquiv_modNat]

end Flat

/-! ### Line 5 -/

section Line5

variable {p m n d : ℕ}

/-- The code `j = iqsIdx⁻¹ (i, q₁, h)` of the term `t = (i d + q₁) d + j'`. -/
def ev1Code (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)) : Fin (p * (d * d)) :=
  (iqsIdx p d).symm (t.divNat.divNat, t.divNat.modNat, evH e)

/-- The first factor of line 5: `Bᵢ[x₁, y₁]`. -/
def ev1F1 (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)) : ℚ :=
  B t.divNat.divNat (evX e).1 (evY e).1

/-- The second factor of line 5: `a^{q₁}` if `h + y₂ < d`, otherwise `a^{q₁} b`. -/
def ev1F2 (a b : ℚ) (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)) : ℚ :=
  if (evH e : ℕ) + ((evY e).2 : ℕ) < d then a ^ (t.divNat.modNat : ℕ) else a ^ (t.divNat.modNat : ℕ) * b

/-- The third factor of line 5: `a^{d−1−q₁} b` or `a^{d−1−q₁}` for an input code, the candidate `k` otherwise. -/
def ev1F3 (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (a b : ℚ) (e : Fin (m * d * (n * d)))
    (t : Fin (p * d * d)) : ℚ :=
  if (c (ev1Code e t)).isLeft then
    (if (evH e : ℕ) ≤ t.modNat then a ^ (d - 1 - (t.divNat.modNat : ℕ)) * b
      else a ^ (d - 1 - (t.divNat.modNat : ℕ)))
  else iqsCodeVal (c (ev1Code e t))

/-- The fourth factor of line 5: `Yᵢ[j', j' − h]` for an input code, `d a^{d−1} b` at `j' = 0` and `0` elsewhere for a
candidate. -/
def ev1F4 (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (a b : ℚ)
    (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)) : ℚ :=
  if (c (ev1Code e t)).isLeft then Y t.divNat.divNat t.modNat (t.modNat - evH e)
  else if (t.modNat : ℕ) = 0 then (d : ℚ) * (a ^ (d - 1) * b) else 0

/-- The row of the table of the term of line 5. -/
def ev1Row (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)) : ℕ :=
  if (c (ev1Code e t)).isLeft then
    (((d - 1) * ((t.divNat.modNat : ℕ) * t.modNat)) % d + ((t.divNat.modNat : ℕ) * (evX e).2) % d) % d
  else ((t.divNat.modNat : ℕ) * (evX e).2) % d

/-- **The entries of the matrix of line 5 at a rational point as sums of terms.** -/
theorem iqsEv1_eq_terms [NeZero d] (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (Y : Fin p → Matrix (Fin d) (Fin d) ℚ)
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {N₀ : ℕ} (hc : IqsCodesOK N₀ c) {pt : Fin 2 → CycVec d}
    {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) (e : Fin (m * d * (n * d))) :
    iqsEv1 B d Y c pt (evX e) (evY e) = ∑ t, (ev1F1 B e t * ev1F2 a b e t * ev1F3 c a b e t *
      ev1F4 Y c a b e t) • cycZetaPow d (ev1Row c e t) := by
  rw [iqsEv1_apply_lin B Y c h0 h1 (evX e) (evY e), ← (iqsIdx p d).symm.sum_comp, Fintype.sum_prod_type,
    sum_finMul (a := p * d) (b := d), sum_finMul (a := p) (b := d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (evH e)]
  · have hcond : (evX e).2 = evH e + (evY e).2 := by rw [evH, sub_add_cancel]
    rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    simp only [ev1F1, ev1F2, ev1F3, ev1F4, ev1Row, ev1Code, finProdFinEquiv_divNat, finProdFinEquiv_modNat]
    set j := (iqsIdx p d).symm (i, q₁, evH e) with hj
    have hidx : iqsIdx p d j = (i, q₁, evH e) := by rw [hj, Equiv.apply_symm_apply]
    rcases hc j with hcj | ⟨k, -, hcj⟩
    · rw [hcj, iqsVal1_inl_lin Y j h0 h1, cycRot_sum, Finset.smul_sum]
      simp only [hidx, Sum.isLeft_inl, ite_true]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [cycRot_smul, cycRot_cycZetaPow, smul_smul]
      congr 1
      split_ifs <;> ring
    · rw [hcj, iqsVal1_inr_eq Y (k : ℚ) h0 h1, cycRot_cycOfRat, smul_smul]
      simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, iqsCodeVal]
      rw [Finset.sum_eq_single ⟨0, NeZero.pos d⟩]
      · simp only [ite_true, Nat.mod_mod]
        congr 1
        split_ifs <;> ring
      · intro j' _ hj'
        have : (j' : ℕ) ≠ 0 := fun h => hj' (Fin.ext h)
        simp [this]
      · simp
  · intro q₂ _ hq₂
    have hne : ¬ (evX e).2 = q₂ + (evY e).2 := fun h => hq₂ (by rw [evH, h, add_sub_cancel_right])
    rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_smul]
  · simp

end Line5

/-! ### Line 8 -/

section Line8

variable {p m n d : ℕ}

/-- The code `j = iqsIdx⁻¹ (i, x₂, y₂)` of the term `t = i d + g`. -/
def ev2Code (e : Fin (m * d * (n * d))) (t : Fin (p * d)) : Fin (p * (d * d)) :=
  (iqsIdx p d).symm (t.divNat, (evX e).2, (evY e).2)

/-- The first factor of line 8: `Bᵢ[x₁, y₁]`. -/
def ev2F1 (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (e : Fin (m * d * (n * d))) (t : Fin (p * d)) : ℚ :=
  B t.divNat (evX e).1 (evY e).1

/-- The second factor of line 8: `Yᵢ[g, h]` for an input code, the candidate `k` otherwise. -/
def ev2F2 (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d)))
    (e : Fin (m * d * (n * d))) (t : Fin (p * d)) : ℚ :=
  if (c (ev2Code e t)).isLeft then Y t.divNat t.modNat (evH e) else iqsCodeVal (c (ev2Code e t))

/-- The third factor of line 8: `a^g` or `a^g b` for an input code, `1` at `g = 0` and `0` elsewhere for a
candidate. -/
def ev2F3 (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (a b : ℚ) (e : Fin (m * d * (n * d)))
    (t : Fin (p * d)) : ℚ :=
  if (c (ev2Code e t)).isLeft then
    (if (evH e : ℕ) + ((evY e).2 : ℕ) < d then a ^ (t.modNat : ℕ) else a ^ (t.modNat : ℕ) * b)
  else if (t.modNat : ℕ) = 0 then 1 else 0

/-- The row of the table of the term of line 8. -/
def ev2Row (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (e : Fin (m * d * (n * d))) (t : Fin (p * d)) : ℕ :=
  if (c (ev2Code e t)).isLeft then ((t.modNat : ℕ) * (evX e).2) % d else 0

/-- **The entries of the matrix of line 8 at a rational point as sums of terms.** -/
theorem iqsEv2_eq_terms [NeZero d] (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (Y : Fin p → Matrix (Fin d) (Fin d) ℚ)
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {N₀ : ℕ} (hc : IqsCodesOK N₀ c) {pt : Fin 2 → CycVec d}
    {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) (e : Fin (m * d * (n * d))) :
    iqsEv2 B d (iqsFamCoeff Y) c pt (evX e) (evY e) = ∑ t, (ev2F1 B e t * ev2F2 Y c e t * ev2F3 c a b e t * 1) •
      cycZetaPow d (ev2Row c e t) := by
  rw [iqsEv2_apply_eq, ← (iqsIdx p d).symm.sum_comp, Fintype.sum_prod_type, sum_finMul (a := p) (b := d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [iqsFam2_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (evX e).2]
  · rw [Finset.sum_eq_single (evY e).2]
    · rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h]
      simp only [ev2F1, ev2F2, ev2F3, ev2Row, ev2Code, finProdFinEquiv_divNat, finProdFinEquiv_modNat]
      set j := (iqsIdx p d).symm (i, (evX e).2, (evY e).2) with hj
      have hidx : iqsIdx p d j = (i, (evX e).2, (evY e).2) := by rw [hj, Equiv.apply_symm_apply]
      rcases hc j with hcj | ⟨k, -, hcj⟩
      · rw [hcj, iqsVal2_inl_cycOfRat (iqsFamCoeff Y) j h0 h1, Finset.smul_sum, Fintype.sum_prod_type]
        simp only [hidx, Sum.isLeft_inl, ite_true]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (evH e)]
        · have hcond : (evX e).2 = evH e + (evY e).2 := by rw [evH, sub_add_cancel]
          rw [ite_eq_left_iff.mpr fun h => absurd hcond h, smul_smul]
          congr 1
          simp only [iqsFamCoeff]
          split_ifs <;> ring
        · intro q₂ _ hq₂
          have hne : ¬ (evX e).2 = q₂ + (evY e).2 := fun h => hq₂ (by rw [evH, h, add_sub_cancel_right])
          rw [ite_eq_right_iff.mpr fun h => absurd h hne, smul_zero]
        · simp
      · rw [hcj, iqsVal2_inr, cycOfRat_eq_smul_cycZetaPow, smul_smul]
        simp only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, iqsCodeVal]
        rw [Finset.sum_eq_single ⟨0, NeZero.pos d⟩]
        · simp
        · intro g _ hg
          have : (g : ℕ) ≠ 0 := fun h => hg (Fin.ext h)
          simp [this]
        · simp
    · intro q₂ _ hq₂
      rw [ite_eq_right_iff.mpr fun h => absurd h.2 hq₂, zero_smul]
    · simp
  · intro q₁ _ hq₁
    refine Finset.sum_eq_zero fun q₂ _ => ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h.1 hq₁, zero_smul]
  · simp

end Line8

end ShortestVectorLIP.WordRAM.IqsW
