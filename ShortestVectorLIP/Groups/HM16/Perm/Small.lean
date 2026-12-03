import Mathlib

/-!
# Rigid colourings of small affine spaces (M5, workstream WS4)

For `(d, p) ∈ {(1, 5), (3, 2), (2, 3), (4, 2)}` (degrees `5, 8, 9, 16`) this file gives a
colouring `c₀ : 𝔽_p^d → Fin 4` such that the only map `v ↦ f v + b` with `f` additive and
`c₀ (f v + b) = c₀ v` for all `v` is the identity (`AffRigid`). In particular no element of
`AGL(d, p)` other than `1` preserves `c₀`, so every subgroup of `AGL(d, p)` has the
distinguishing colouring `c₀`; no classification of the solvable subgroups is needed. These
are the degrees where the counting argument for primitive solvable groups
(`Groups/HM16/Perm/Primitive.lean`) does not apply; [Ser96, proof of Theorem 1.2] treats the
corresponding exceptions of Gluck's theorem with GAP.

The tables were found by a computer search. Each is certified in the kernel: an additive map is
determined by the images `a_j` of the unit vectors, and `smXYCheck` enumerates `b` and then
`a₀, a₁, …` (keeping only choices with `c₀ (a_j + b) = c₀ (e_j)`), checks the colouring on all
vectors, and accepts only `b = 0`, `a_j = e_j`; `decide +kernel` evaluates it.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (proof of Theorem 1.2).
-/

namespace ShortestVectorLIP.HM16

/-- **Rigidity** of a colouring `c₀` of `𝔽_p^d`: the identity is the only map `v ↦ f v + b`
(`f` additive) preserving `c₀`. -/
def AffRigid (d p : ℕ) (c₀ : (Fin d → ZMod p) → Fin 4) : Prop :=
  ∀ f : (Fin d → ZMod p) →+ (Fin d → ZMod p), ∀ b : Fin d → ZMod p,
    (∀ v, c₀ (f v + b) = c₀ v) → ∀ v, f v + b = v

/-- `∀ i < n, q i` as a `Bool`. -/
def smAll (n : ℕ) (q : Fin n → Bool) : Bool := (List.finRange n).all q

/-- `∃ i < n, q i` as a `Bool`. -/
def smAny (n : ℕ) (q : Fin n → Bool) : Bool := (List.finRange n).any q

theorem smAll_iff {n : ℕ} {q : Fin n → Bool} : smAll n q = true ↔ ∀ i, q i = true := by
  simp [smAll, List.all_eq_true, List.mem_finRange]

theorem smAny_iff {n : ℕ} {q : Fin n → Bool} : smAny n q = true ↔ ∃ i, q i = true := by
  simp [smAny, List.any_eq_true, List.mem_finRange]

/-- An additive map of `𝔽_p^d` is determined by the images of the unit vectors. -/
theorem sm_apply_eq_sum {p d : ℕ} (f : (Fin d → ZMod p) →+ (Fin d → ZMod p))
    (v : Fin d → ZMod p) : f v = ∑ i, v i • f (fun j => if i = j then 1 else 0) :=
  LinearMap.pi_apply_eq_sum_univ (f.toZModLinearMap p) v

/-- The final step: `b = 0` and `f` fixing the unit vectors give the identity. -/
theorem sm_finish {p d : ℕ} (f : (Fin d → ZMod p) →+ (Fin d → ZMod p)) {b : Fin d → ZMod p}
    (hb : b = 0)
    (he : ∀ i, f (fun j => if i = j then 1 else 0) = fun j => if i = j then (1 : ZMod p) else 0)
    (v : Fin d → ZMod p) : f v + b = v := by
  rw [hb, add_zero, sm_apply_eq_sum]
  simp only [he]
  exact (pi_eq_sum_univ v).symm


/-! ## `𝔽_5^1` -/

/-- The vector of `𝔽_5^1` with base-`5` digits `i`. -/
def sm51Vec (i : Fin 5) : Fin 1 → ZMod 5 := fun j => ((i.val / 5 ^ j.val) % 5 : ℕ)

/-- The colour table (found by computer search). -/
def sm51Tbl : List (Fin 4) := [0, 1, 2, 3, 3]

/-- The rigid colouring of `𝔽_5^1`. -/
def sm51Col (v : Fin 1 → ZMod 5) : Fin 4 :=
  sm51Tbl.getD ((v 0).val) 0

/-- The affine map `v ↦ b + Σ_j v_j a_j`. -/
def sm51Aff (b a0 v : Fin 1 → ZMod 5) : Fin 1 → ZMod 5 :=
  b + v 0 • a0

/-- The search for affine maps preserving `sm51Col`, pruned column by column. -/
def sm51Check : Bool :=
  smAll 5 fun ib => sm51Col (sm51Vec ib) != sm51Col (sm51Vec 0) ||
  smAll 5 fun i0 => sm51Col (sm51Vec i0 + sm51Vec ib) != sm51Col (sm51Vec 1) ||
  (smAny 5 (fun iv => sm51Col (sm51Aff (sm51Vec ib)
    (sm51Vec i0)
    (sm51Vec iv)) != sm51Col (sm51Vec iv)) ||
  (ib == 0 && (i0 == 1)))

theorem sm51Check_eq : sm51Check = true := by
  decide +kernel

theorem sm51_surj : ∀ w : Fin 1 → ZMod 5, ∃ i : Fin 5, sm51Vec i = w := by
  decide +kernel

/-- The search, as a statement. -/
theorem sm51_prop : ∀ ib : Fin 5, sm51Col (sm51Vec ib) = sm51Col (sm51Vec 0) →
    ∀ i0 : Fin 5, sm51Col (sm51Vec i0 + sm51Vec ib) = sm51Col (sm51Vec 1) →
    (∀ iv : Fin 5, sm51Col (sm51Aff (sm51Vec ib)
      (sm51Vec i0) (sm51Vec iv)) = sm51Col (sm51Vec iv)) →
    ib = 0 ∧ i0 = 1 := by
  simpa only [sm51Check, smAll_iff, smAny_iff, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.and_eq_true, beq_iff_eq, or_iff_not_imp_left, not_not, not_exists] using
    sm51Check_eq

/-- **`sm51Col` is rigid**: only the identity among the maps `v ↦ f v + b` preserves it. -/
theorem sm51_rigid : AffRigid 1 5 sm51Col := by
  intro f b hf
  have he : ∀ i : Fin 1, (fun j => if i = j then (1 : ZMod 5) else 0) =
      sm51Vec ⟨5 ^ i.val, Nat.pow_lt_pow_right (by norm_num) i.isLt⟩ := by decide +kernel
  have hlin : ∀ w : Fin 1 → ZMod 5, f w =
      w 0 • f (sm51Vec 1) := by
    intro w
    rw [sm_apply_eq_sum, Fin.sum_univ_one]
    simp only [he]
    rfl
  have h0 : sm51Vec 0 = 0 := by decide
  obtain ⟨ib, rfl⟩ := sm51_surj b
  obtain ⟨i0, hi0⟩ := sm51_surj (f (sm51Vec 1))
  have hall := sm51_prop ib (by simpa [h0] using hf 0)
    i0 (by rw [hi0]; exact hf (sm51Vec 1))
    (fun iv => by
      rw [← hf (sm51Vec iv), hlin, ← hi0]
      simp only [sm51Aff]
      abel_nf)
  obtain ⟨hb, hj0⟩ := hall
  subst hb hj0
  refine sm_finish f h0 fun i => ?_
  rw [he]
  fin_cases i
  · exact hi0.symm

/-! ## `𝔽_2^3` -/

/-- The vector of `𝔽_2^3` with base-`2` digits `i`. -/
def sm32Vec (i : Fin 8) : Fin 3 → ZMod 2 := fun j => ((i.val / 2 ^ j.val) % 2 : ℕ)

/-- The colour table (found by computer search). -/
def sm32Tbl : List (Fin 4) := [3, 0, 0, 2, 2, 3, 1, 1]

/-- The rigid colouring of `𝔽_2^3`. -/
def sm32Col (v : Fin 3 → ZMod 2) : Fin 4 :=
  sm32Tbl.getD ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) 0

/-- The affine map `v ↦ b + Σ_j v_j a_j`. -/
def sm32Aff (b a0 a1 a2 v : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  b + v 0 • a0 + v 1 • a1 + v 2 • a2

/-- The search for affine maps preserving `sm32Col`, pruned column by column. -/
def sm32Check : Bool :=
  smAll 8 fun ib => sm32Col (sm32Vec ib) != sm32Col (sm32Vec 0) ||
  smAll 8 fun i0 => sm32Col (sm32Vec i0 + sm32Vec ib) != sm32Col (sm32Vec 1) ||
  smAll 8 fun i1 => sm32Col (sm32Vec i1 + sm32Vec ib) != sm32Col (sm32Vec 2) ||
  smAll 8 fun i2 => sm32Col (sm32Vec i2 + sm32Vec ib) != sm32Col (sm32Vec 4) ||
  (smAny 8 (fun iv => sm32Col (sm32Aff (sm32Vec ib)
    (sm32Vec i0) (sm32Vec i1) (sm32Vec i2)
    (sm32Vec iv)) != sm32Col (sm32Vec iv)) ||
  (ib == 0 && (i0 == 1 && (i1 == 2 && (i2 == 4)))))

theorem sm32Check_eq : sm32Check = true := by
  decide +kernel

theorem sm32_surj : ∀ w : Fin 3 → ZMod 2, ∃ i : Fin 8, sm32Vec i = w := by
  decide +kernel

/-- The search, as a statement. -/
theorem sm32_prop : ∀ ib : Fin 8, sm32Col (sm32Vec ib) = sm32Col (sm32Vec 0) →
    ∀ i0 : Fin 8, sm32Col (sm32Vec i0 + sm32Vec ib) = sm32Col (sm32Vec 1) →
    ∀ i1 : Fin 8, sm32Col (sm32Vec i1 + sm32Vec ib) = sm32Col (sm32Vec 2) →
    ∀ i2 : Fin 8, sm32Col (sm32Vec i2 + sm32Vec ib) = sm32Col (sm32Vec 4) →
    (∀ iv : Fin 8, sm32Col (sm32Aff (sm32Vec ib)
      (sm32Vec i0) (sm32Vec i1) (sm32Vec i2) (sm32Vec iv)) = sm32Col (sm32Vec iv)) →
    ib = 0 ∧ i0 = 1 ∧ i1 = 2 ∧ i2 = 4 := by
  simpa only [sm32Check, smAll_iff, smAny_iff, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.and_eq_true, beq_iff_eq, or_iff_not_imp_left, not_not, not_exists] using
    sm32Check_eq

/-- **`sm32Col` is rigid**: only the identity among the maps `v ↦ f v + b` preserves it. -/
theorem sm32_rigid : AffRigid 3 2 sm32Col := by
  intro f b hf
  have he : ∀ i : Fin 3, (fun j => if i = j then (1 : ZMod 2) else 0) =
      sm32Vec ⟨2 ^ i.val, Nat.pow_lt_pow_right (by norm_num) i.isLt⟩ := by decide +kernel
  have hlin : ∀ w : Fin 3 → ZMod 2, f w =
      w 0 • f (sm32Vec 1) + w 1 • f (sm32Vec 2) + w 2 • f (sm32Vec 4) := by
    intro w
    rw [sm_apply_eq_sum, Fin.sum_univ_three]
    simp only [he]
    rfl
  have h0 : sm32Vec 0 = 0 := by decide
  obtain ⟨ib, rfl⟩ := sm32_surj b
  obtain ⟨i0, hi0⟩ := sm32_surj (f (sm32Vec 1))
  obtain ⟨i1, hi1⟩ := sm32_surj (f (sm32Vec 2))
  obtain ⟨i2, hi2⟩ := sm32_surj (f (sm32Vec 4))
  have hall := sm32_prop ib (by simpa [h0] using hf 0)
    i0 (by rw [hi0]; exact hf (sm32Vec 1))
    i1 (by rw [hi1]; exact hf (sm32Vec 2))
    i2 (by rw [hi2]; exact hf (sm32Vec 4))
    (fun iv => by
      rw [← hf (sm32Vec iv), hlin, ← hi0, ← hi1, ← hi2]
      simp only [sm32Aff]
      abel_nf)
  obtain ⟨hb, hj0, hj1, hj2⟩ := hall
  subst hb hj0 hj1 hj2
  refine sm_finish f h0 fun i => ?_
  rw [he]
  fin_cases i
  · exact hi0.symm
  · exact hi1.symm
  · exact hi2.symm

/-! ## `𝔽_3^2` -/

/-- The vector of `𝔽_3^2` with base-`3` digits `i`. -/
def sm23Vec (i : Fin 9) : Fin 2 → ZMod 3 := fun j => ((i.val / 3 ^ j.val) % 3 : ℕ)

/-- The colour table (found by computer search). -/
def sm23Tbl : List (Fin 4) := [2, 3, 0, 1, 3, 0, 0, 0, 3]

/-- The rigid colouring of `𝔽_3^2`. -/
def sm23Col (v : Fin 2 → ZMod 3) : Fin 4 :=
  sm23Tbl.getD ((v 0).val + 3 * (v 1).val) 0

/-- The affine map `v ↦ b + Σ_j v_j a_j`. -/
def sm23Aff (b a0 a1 v : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  b + v 0 • a0 + v 1 • a1

/-- The search for affine maps preserving `sm23Col`, pruned column by column. -/
def sm23Check : Bool :=
  smAll 9 fun ib => sm23Col (sm23Vec ib) != sm23Col (sm23Vec 0) ||
  smAll 9 fun i0 => sm23Col (sm23Vec i0 + sm23Vec ib) != sm23Col (sm23Vec 1) ||
  smAll 9 fun i1 => sm23Col (sm23Vec i1 + sm23Vec ib) != sm23Col (sm23Vec 3) ||
  (smAny 9 (fun iv => sm23Col (sm23Aff (sm23Vec ib)
    (sm23Vec i0) (sm23Vec i1)
    (sm23Vec iv)) != sm23Col (sm23Vec iv)) ||
  (ib == 0 && (i0 == 1 && (i1 == 3))))

theorem sm23Check_eq : sm23Check = true := by
  decide +kernel

theorem sm23_surj : ∀ w : Fin 2 → ZMod 3, ∃ i : Fin 9, sm23Vec i = w := by
  decide +kernel

/-- The search, as a statement. -/
theorem sm23_prop : ∀ ib : Fin 9, sm23Col (sm23Vec ib) = sm23Col (sm23Vec 0) →
    ∀ i0 : Fin 9, sm23Col (sm23Vec i0 + sm23Vec ib) = sm23Col (sm23Vec 1) →
    ∀ i1 : Fin 9, sm23Col (sm23Vec i1 + sm23Vec ib) = sm23Col (sm23Vec 3) →
    (∀ iv : Fin 9, sm23Col (sm23Aff (sm23Vec ib)
      (sm23Vec i0) (sm23Vec i1) (sm23Vec iv)) = sm23Col (sm23Vec iv)) →
    ib = 0 ∧ i0 = 1 ∧ i1 = 3 := by
  simpa only [sm23Check, smAll_iff, smAny_iff, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.and_eq_true, beq_iff_eq, or_iff_not_imp_left, not_not, not_exists] using
    sm23Check_eq

/-- **`sm23Col` is rigid**: only the identity among the maps `v ↦ f v + b` preserves it. -/
theorem sm23_rigid : AffRigid 2 3 sm23Col := by
  intro f b hf
  have he : ∀ i : Fin 2, (fun j => if i = j then (1 : ZMod 3) else 0) =
      sm23Vec ⟨3 ^ i.val, Nat.pow_lt_pow_right (by norm_num) i.isLt⟩ := by decide +kernel
  have hlin : ∀ w : Fin 2 → ZMod 3, f w =
      w 0 • f (sm23Vec 1) + w 1 • f (sm23Vec 3) := by
    intro w
    rw [sm_apply_eq_sum, Fin.sum_univ_two]
    simp only [he]
    rfl
  have h0 : sm23Vec 0 = 0 := by decide
  obtain ⟨ib, rfl⟩ := sm23_surj b
  obtain ⟨i0, hi0⟩ := sm23_surj (f (sm23Vec 1))
  obtain ⟨i1, hi1⟩ := sm23_surj (f (sm23Vec 3))
  have hall := sm23_prop ib (by simpa [h0] using hf 0)
    i0 (by rw [hi0]; exact hf (sm23Vec 1))
    i1 (by rw [hi1]; exact hf (sm23Vec 3))
    (fun iv => by
      rw [← hf (sm23Vec iv), hlin, ← hi0, ← hi1]
      simp only [sm23Aff]
      abel_nf)
  obtain ⟨hb, hj0, hj1⟩ := hall
  subst hb hj0 hj1
  refine sm_finish f h0 fun i => ?_
  rw [he]
  fin_cases i
  · exact hi0.symm
  · exact hi1.symm

/-! ## `𝔽_2^4` -/

/-- The vector of `𝔽_2^4` with base-`2` digits `i`. -/
def sm42Vec (i : Fin 16) : Fin 4 → ZMod 2 := fun j => ((i.val / 2 ^ j.val) % 2 : ℕ)

/-- The colour table (found by computer search). -/
def sm42Tbl : List (Fin 4) := [0, 3, 0, 2, 0, 0, 1, 1, 3, 1, 3, 1, 2, 1, 1, 3]

/-- The rigid colouring of `𝔽_2^4`. -/
def sm42Col (v : Fin 4 → ZMod 2) : Fin 4 :=
  sm42Tbl.getD ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val) 0

/-- The affine map `v ↦ b + Σ_j v_j a_j`. -/
def sm42Aff (b a0 a1 a2 a3 v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  b + v 0 • a0 + v 1 • a1 + v 2 • a2 + v 3 • a3

/-- The search for affine maps preserving `sm42Col`, pruned column by column. -/
def sm42Check : Bool :=
  smAll 16 fun ib => sm42Col (sm42Vec ib) != sm42Col (sm42Vec 0) ||
  smAll 16 fun i0 => sm42Col (sm42Vec i0 + sm42Vec ib) != sm42Col (sm42Vec 1) ||
  smAll 16 fun i1 => sm42Col (sm42Vec i1 + sm42Vec ib) != sm42Col (sm42Vec 2) ||
  smAll 16 fun i2 => sm42Col (sm42Vec i2 + sm42Vec ib) != sm42Col (sm42Vec 4) ||
  smAll 16 fun i3 => sm42Col (sm42Vec i3 + sm42Vec ib) != sm42Col (sm42Vec 8) ||
  (smAny 16 (fun iv => sm42Col (sm42Aff (sm42Vec ib)
    (sm42Vec i0) (sm42Vec i1) (sm42Vec i2) (sm42Vec i3)
    (sm42Vec iv)) != sm42Col (sm42Vec iv)) ||
  (ib == 0 && (i0 == 1 && (i1 == 2 && (i2 == 4 && (i3 == 8))))))

theorem sm42Check_eq : sm42Check = true := by
  decide +kernel

theorem sm42_surj : ∀ w : Fin 4 → ZMod 2, ∃ i : Fin 16, sm42Vec i = w := by
  decide +kernel

/-- The search, as a statement. -/
theorem sm42_prop : ∀ ib : Fin 16, sm42Col (sm42Vec ib) = sm42Col (sm42Vec 0) →
    ∀ i0 : Fin 16, sm42Col (sm42Vec i0 + sm42Vec ib) = sm42Col (sm42Vec 1) →
    ∀ i1 : Fin 16, sm42Col (sm42Vec i1 + sm42Vec ib) = sm42Col (sm42Vec 2) →
    ∀ i2 : Fin 16, sm42Col (sm42Vec i2 + sm42Vec ib) = sm42Col (sm42Vec 4) →
    ∀ i3 : Fin 16, sm42Col (sm42Vec i3 + sm42Vec ib) = sm42Col (sm42Vec 8) →
    (∀ iv : Fin 16, sm42Col (sm42Aff (sm42Vec ib)
      (sm42Vec i0) (sm42Vec i1) (sm42Vec i2) (sm42Vec i3) (sm42Vec iv)) = sm42Col (sm42Vec iv)) →
    ib = 0 ∧ i0 = 1 ∧ i1 = 2 ∧ i2 = 4 ∧ i3 = 8 := by
  simpa only [sm42Check, smAll_iff, smAny_iff, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.and_eq_true, beq_iff_eq, or_iff_not_imp_left, not_not, not_exists] using
    sm42Check_eq

/-- **`sm42Col` is rigid**: only the identity among the maps `v ↦ f v + b` preserves it. -/
theorem sm42_rigid : AffRigid 4 2 sm42Col := by
  intro f b hf
  have he : ∀ i : Fin 4, (fun j => if i = j then (1 : ZMod 2) else 0) =
      sm42Vec ⟨2 ^ i.val, Nat.pow_lt_pow_right (by norm_num) i.isLt⟩ := by decide +kernel
  have hlin : ∀ w : Fin 4 → ZMod 2, f w =
      w 0 • f (sm42Vec 1) + w 1 • f (sm42Vec 2) + w 2 • f (sm42Vec 4) + w 3 • f (sm42Vec 8) := by
    intro w
    rw [sm_apply_eq_sum, Fin.sum_univ_four]
    simp only [he]
    rfl
  have h0 : sm42Vec 0 = 0 := by decide
  obtain ⟨ib, rfl⟩ := sm42_surj b
  obtain ⟨i0, hi0⟩ := sm42_surj (f (sm42Vec 1))
  obtain ⟨i1, hi1⟩ := sm42_surj (f (sm42Vec 2))
  obtain ⟨i2, hi2⟩ := sm42_surj (f (sm42Vec 4))
  obtain ⟨i3, hi3⟩ := sm42_surj (f (sm42Vec 8))
  have hall := sm42_prop ib (by simpa [h0] using hf 0)
    i0 (by rw [hi0]; exact hf (sm42Vec 1))
    i1 (by rw [hi1]; exact hf (sm42Vec 2))
    i2 (by rw [hi2]; exact hf (sm42Vec 4))
    i3 (by rw [hi3]; exact hf (sm42Vec 8))
    (fun iv => by
      rw [← hf (sm42Vec iv), hlin, ← hi0, ← hi1, ← hi2, ← hi3]
      simp only [sm42Aff]
      abel_nf)
  obtain ⟨hb, hj0, hj1, hj2, hj3⟩ := hall
  subst hb hj0 hj1 hj2 hj3
  refine sm_finish f h0 fun i => ?_
  rw [he]
  fin_cases i
  · exact hi0.symm
  · exact hi1.symm
  · exact hi2.symm
  · exact hi3.symm

end ShortestVectorLIP.HM16
