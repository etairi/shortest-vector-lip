import ShortestVectorLIP.WordRAM.IQS.CycRegRep
import ShortestVectorLIP.WordRAM.IQS.CanonEval
import ShortestVectorLIP.WordRAM.IQS.Data
import ShortestVectorLIP.WordRAM.IQS.FormsFReg

/-!
# [IQS18] on the word RAM: the evaluations at a grid point as linear combinations

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The rank tests of [IQS17] Algorithm 1 evaluate the
matrices `iqsEv1`/`iqsEv2` at a grid point `(a, b)` (`iqsEvAt`, `IQS/FormsFReg.lean`) and pass the block regular
representation `iqsEvMat` to the finder. This module restates these Level-F values in the form in which the word-RAM
program computes them: every value is one linear combination (`LinComb`) of rows of the table of the powers of `ζ_d`
or of rotations, with coefficients that are products of the inputs (`IQS/CanonEval.lean`). It proves no numbered lemma
of the paper.

* `iqsVal1_inl_lin`: the value of an input code of line 5 is `Σ_{j'} cⱼ' • Z[((d − 1) q₁ j') mod d]` with
  `cⱼ' = (a^{d−1−q₁} b or a^{d−1−q₁}) · Yᵢ[j', j' − q₂]`.
* `iqsVal2_inl_lin`: the value of an input code of line 8 is a linear combination over the flat indices
  `t = q₁ d + q₂` of `Fin d × Fin d` of the rows `Z[(q₁ j) mod d]`.
* `iqsEv1_apply_lin`, `iqsEv2_apply_eq`: an entry of the matrix of line 5 (line 8) is the linear combination over the
  codes of the rotations `cycRot Vⱼ ((q₁ x₂) mod d)` (of the values `Vⱼ`).
* `evFlat`, `fmatAt_blockRegRep_iff`: the matrix over `ℚ(ζ_d)` with its rows and columns flattened (`r = x₁ d + x₂`),
  and the representation of the block regular representation through the enumerations as the flat block regular
  representation of the flat matrix (`flatRegRep`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace Matrix

section Values

variable {d : ℕ} [NeZero d]

/-- **The value of an input code of line 5 as one linear combination** of rows of the table: for `(i, q) = iqsIdx j`,
`Σ_{j'} ((a^{d−1−q₁} b or a^{d−1−q₁}) · Yᵢ[j', j' − q₂]) • Z[((d − 1) q₁ j') mod d]`. -/
theorem iqsVal1_inl_lin {p : ℕ} (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (j : Fin (p * (d * d)))
    {pt : Fin 2 → CycVec d} {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) :
    iqsVal1 d Y (.inl j) pt = ∑ j' : Fin d,
      ((if ((iqsIdx p d j).2.2 : ℕ) ≤ j' then a ^ (d - 1 - ((iqsIdx p d j).2.1 : ℕ)) * b
          else a ^ (d - 1 - ((iqsIdx p d j).2.1 : ℕ))) * Y (iqsIdx p d j).1 j' (j' - (iqsIdx p d j).2.2)) •
        cycZetaPow d (((d - 1) * (((iqsIdx p d j).2.1 : ℕ) * j')) % d) := by
  rw [iqsVal1_inl_cycOfRat Y j h0 h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [smul_smul]
  congr 1
  split_ifs <;> ring

/-- **The value of a candidate code of line 5**: `d s a^{d−1} b` as a coordinate vector. -/
theorem iqsVal1_inr_eq {p : ℕ} (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (s : ℚ) {pt : Fin 2 → CycVec d} {a b : ℚ}
    (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) :
    iqsVal1 d Y (.inr s) pt = cycOfRat ((d : ℚ) * s * (a ^ (d - 1) * b)) :=
  iqsVal1_inr_cycOfRat Y s h0 h1

/-- **The value of an input code of line 8 as one linear combination** over the flat indices `t = q₁ d + q₂`: for
`(i, j, k) = iqsIdx x`, the coefficient of `Z[(q₁ j) mod d]` is `vᵢ(q) · ((1 or b) a^{q₁})` if `j = q₂ + k`, and `0`
otherwise. -/
theorem iqsVal2_inl_lin {p : ℕ} (v : Fin p → Fin d × Fin d → ℚ) (x : Fin (p * (d * d))) {pt : Fin 2 → CycVec d}
    {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) :
    iqsVal2 d v (.inl x) pt = ∑ t : Fin (d * d),
      (if (iqsIdx p d x).2.1 = t.modNat + (iqsIdx p d x).2.2 then
        v (iqsIdx p d x).1 (t.divNat, t.modNat) *
          ((if (t.modNat : ℕ) + (iqsIdx p d x).2.2 < d then 1 else b) * a ^ (t.divNat : ℕ))
        else 0) • cycZetaPow d (((t.divNat : ℕ) * (iqsIdx p d x).2.1) % d) := by
  rw [iqsVal2_inl_cycOfRat v x h0 h1, ← (finProdFinEquiv (m := d) (n := d)).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : (finProdFinEquiv q).divNat = q.1 := by
    have := finProdFinEquiv.symm_apply_apply q
    rw [finProdFinEquiv_symm_apply] at this
    exact congrArg Prod.fst this
  have e2 : (finProdFinEquiv q).modNat = q.2 := by
    have := finProdFinEquiv.symm_apply_apply q
    rw [finProdFinEquiv_symm_apply] at this
    exact congrArg Prod.snd this
  rw [e1, e2]
  split_ifs <;> simp

end Values

section Entries

variable {d : ℕ} [NeZero d]

/-- **An entry of the matrix of line 5 as one linear combination** over the codes `j` of the rotations
`cycRot (iqsVal1 d Y (c j) pt) ((q₁ x₂) mod d)`, with the coefficient `Bᵢ[x₁, y₁] (1 or b) a^{q₁}` if `x₂ = q₂ + y₂`,
and `0` otherwise. -/
theorem iqsEv1_apply_lin {m n p : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) {pt : Fin 2 → CycVec d}
    {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) (x : Fin m × Fin d) (y : Fin n × Fin d) :
    iqsEv1 B d Y c pt x y = ∑ j,
      (if x.2 = (iqsIdx p d j).2.2 + y.2 then
        B (iqsIdx p d j).1 x.1 y.1 * ((if ((iqsIdx p d j).2.2 : ℕ) + y.2 < d then 1 else b) *
          a ^ ((iqsIdx p d j).2.1 : ℕ))
        else 0) • cycRot (iqsVal1 d Y (c j) pt) ((((iqsIdx p d j).2.1 : ℕ) * x.2) % d) := by
  rw [iqsEv1_apply_cycOfRat B Y c h0 h1 x y]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

end Entries

/-! ### Flattening the evaluated matrix -/

section Flat

/-- The matrix over `ℚ(ζ_d)` with the rows `x : Fin m × Fin d` and the columns `y : Fin n × Fin d` flattened to
`x₁ d + x₂` and `y₁ d + y₂` (`finProdFinEquiv`). -/
def evFlat {d m n : ℕ} (M : Matrix (Fin m × Fin d) (Fin n × Fin d) (CycVec d)) :
    Matrix (Fin (m * d)) (Fin (n * d)) (CycVec d) :=
  fun r s => M (r.divNat, r.modNat) (s.divNat, s.modNat)

/-- The entries of the flat matrix. -/
theorem evFlat_apply {d m n : ℕ} (M : Matrix (Fin m × Fin d) (Fin n × Fin d) (CycVec d)) (r : Fin (m * d))
    (s : Fin (n * d)) : evFlat M r s = M (r.divNat, r.modNat) (s.divNat, s.modNat) :=
  rfl

variable {w : ℕ} {mem : ℕ → ℕ} {q f : ℕ}

/-- `FinEnum.card ((Fin m × Fin d) × Fin φ) = m d φ`. -/
theorem finEnum_card_blocks (m d φ : ℕ) : FinEnum.card ((Fin m × Fin d) × Fin φ) = m * d * φ := by
  rw [finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin]

/-- The index `t` of `(Fin m × Fin d) × Fin φ`: the block row `(t / φ / d, t / φ mod d)` and the coordinate
`t mod φ`. -/
theorem finEnum_equiv_symm_blocks {m d φ : ℕ} (t : Fin (FinEnum.card ((Fin m × Fin d) × Fin φ))) :
    ((FinEnum.equiv.symm t : (Fin m × Fin d) × Fin φ).1.1 : ℕ) = t / φ / d ∧
      ((FinEnum.equiv.symm t : (Fin m × Fin d) × Fin φ).1.2 : ℕ) = t / φ % d ∧
      ((FinEnum.equiv.symm t : (Fin m × Fin d) × Fin φ).2 : ℕ) = t % φ := by
  have h1 := finEnum_equiv_symm_prod_fst_val (α := Fin m × Fin d) (β := Fin φ) t
  have h2 := finEnum_equiv_symm_prod_snd_val (α := Fin m × Fin d) (β := Fin φ) t
  rw [finEnum_card_fin] at h1
  set u := (FinEnum.equiv.symm t : (Fin m × Fin d) × Fin φ) with hu
  have h3 := finEnum_equiv_symm_fin_prod_val (n := m) (d := d)
    (FinEnum.equiv (u.1 : Fin m × Fin d))
  rw [Equiv.symm_apply_apply] at h3
  rw [h1] at h3
  refine ⟨h3.1, h3.2, ?_⟩
  calc ((u.2 : Fin φ) : ℕ) = (FinEnum.equiv (u.2 : Fin φ) : ℕ) := (finEnum_equiv_fin_val u.2).symm
    _ = t % FinEnum.card (Fin φ) := h2
    _ = t % φ := by rw [finEnum_card_fin]

/-- **The block regular representation through the enumerations is the flat block regular representation of the
flat matrix**: `FMatAt (blockRegRep M) ↔ MatAt (flatRegRep (evFlat M))`. -/
theorem fmatAt_blockRegRep_iff {d m n : ℕ} [NeZero d] (M : Matrix (Fin m × Fin d) (Fin n × Fin d) (CycVec d)) :
    FMatAt w mem q (blockRegRep M) f ↔ MatAt w mem q (flatRegRep (evFlat M)) f := by
  unfold FMatAt
  refine matAt_congr_dims (finEnum_card_blocks m d d.totient) (finEnum_card_blocks n d d.totient) fun i j => ?_
  rw [Matrix.submatrix_apply, blockRegRep_apply, flatRegRep_apply, evFlat_apply]
  obtain ⟨i1, i2, i3⟩ := finEnum_equiv_symm_blocks i
  obtain ⟨j1, j2, j3⟩ := finEnum_equiv_symm_blocks j
  have ei : (FinEnum.equiv.symm i : (Fin m × Fin d) × Fin d.totient).1 =
      ((Fin.cast (finEnum_card_blocks m d d.totient) i).divNat.divNat,
        (Fin.cast (finEnum_card_blocks m d d.totient) i).divNat.modNat) := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [i1, Fin.coe_divNat, Fin.coe_divNat, Fin.val_cast]
    · rw [i2, Fin.coe_modNat, Fin.coe_divNat, Fin.val_cast]
  have ej : (FinEnum.equiv.symm j : (Fin n × Fin d) × Fin d.totient).1 =
      ((Fin.cast (finEnum_card_blocks n d d.totient) j).divNat.divNat,
        (Fin.cast (finEnum_card_blocks n d d.totient) j).divNat.modNat) := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [j1, Fin.coe_divNat, Fin.coe_divNat, Fin.val_cast]
    · rw [j2, Fin.coe_modNat, Fin.coe_divNat, Fin.val_cast]
  have ei2 : (FinEnum.equiv.symm i : (Fin m × Fin d) × Fin d.totient).2 =
      (Fin.cast (finEnum_card_blocks m d d.totient) i).modNat :=
    Fin.ext (by rw [i3, Fin.coe_modNat, Fin.val_cast])
  have ej2 : ((FinEnum.equiv.symm j : (Fin n × Fin d) × Fin d.totient).2 : ℕ) =
      ((Fin.cast (finEnum_card_blocks n d d.totient) j).modNat : ℕ) := by
    rw [j3, Fin.coe_modNat, Fin.val_cast]
  rw [ei, ej, ei2, ej2]

end Flat

end ShortestVectorLIP.WordRAM.IqsW
