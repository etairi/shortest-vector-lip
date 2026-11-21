import Mathlib

/-!
# Integral and permutation representations (Lemma 8)

Let `G ≤ GL_d(ℤ) ∩ O(Q)` be a group of integral isometries of a positive definite rational form
`Q`. Lemma 8 (Integral and permutation representations) of the paper states:

* the action of `G` on `M/3M = (ℤ/3)^d` is faithful;
* the action of `G` on `M/2M = (ℤ/2)^d` is faithful on every odd-order subgroup of `G`;
* every `g ∈ G` satisfies `g_ij² ≤ (Q⁻¹)_ii Q_jj` (Eq. (20)).

The first two items are consequences of a theorem of Minkowski type for single integer matrices
(`eq_one_of_isOfFinOrder_of_modEq_three`, `eq_one_of_odd_orderOf_of_modEq_two`). The third is the
Cauchy–Schwarz inequality for the form `Q` (`sq_entry_le`).

## The congruence statements

The paper writes a kernel element of prime order `ℓ` as `I + p^e A` and compares `p`-adic
valuations of the terms of `g^ℓ - I`. We use an equivalent determinant argument, which avoids
valuations:

* `eq_one_of_pow_eq_one_of_not_dvd`: if `g ≡ I (mod p)` for a prime `p` and `g^m = I` with
  `p ∤ m`, then `(g - I) S = g^m - I = 0` for `S = ∑_{k<m} g^k`. As `S ≡ m I (mod p)`, its
  determinant is `≡ m^d ≢ 0 (mod p)`, so `det S ≠ 0` and `g = I`. This replaces the paper's case
  `ℓ ≠ p`.
* `eq_one_of_pow_three_eq_one`: if `g = I + 3A` and `g^3 = I`, then
  `0 = g^3 - I = 9 A (I + 3A + 3A²)`. The second factor is `≡ I (mod 3)`, so it has nonzero
  determinant and `A = 0`. This replaces the paper's case `ℓ = p = 3`.

For `p = 3` and `g` of finite order `m`: if `3 ∣ m`, then `h = g^(m/3)` satisfies `h ≠ I` (as
`0 < m/3 < m`), `h ≡ I (mod 3)` and `h^3 = I`, contradicting the second item; otherwise the first
item applies. For `p = 2` and odd `m` the first item applies directly.

## Finiteness

The group statements `injective_map_zmod_three` and `injective_map_zmod_two` assume that `G` is
finite. The paper derives finiteness from the compactness of the real orthogonal group of `Q`.
Here it follows from Eq. (20) instead, since the entries of an integral isometry of `Q` are
bounded (`finite_of_forall_transpose_mul_mul_eq`). The statements of Lemma 8 for
`G ≤ GL_d(ℤ) ∩ O(Q)` without a finiteness hypothesis are
`injective_map_zmod_three_of_forall_transpose_mul_mul_eq` and
`injective_map_zmod_two_of_forall_transpose_mul_mul_eq`.

## Main results

* `SingleExponentialLIP.eq_one_of_isOfFinOrder_of_modEq_three`: Lemma 8 modulo 3, for matrices.
* `SingleExponentialLIP.eq_one_of_odd_orderOf_of_modEq_two`: Lemma 8 modulo 2, for matrices.
* `SingleExponentialLIP.injective_map_zmod_three`: a finite subgroup of `GL_d(ℤ)` acts
  faithfully on `(ℤ/3)^d`.
* `SingleExponentialLIP.injective_map_zmod_two`: a finite subgroup of `GL_d(ℤ)` of odd order acts
  faithfully on `(ℤ/2)^d`.
* `SingleExponentialLIP.sq_entry_le`: Eq. (20).
* `SingleExponentialLIP.finite_of_forall_transpose_mul_mul_eq`: a subgroup of `GL_d(ℤ)`
  preserving a positive definite rational form is finite.
-/

namespace SingleExponentialLIP

open Matrix

section Congruence

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- An integer matrix congruent to the identity modulo `p`, in terms of entries. -/
theorem map_intCast_eq_one_iff {p : ℕ} {g : Matrix n n ℤ} :
    g.map (Int.castRingHom (ZMod p)) = 1 ↔ ∀ i j, g i j ≡ (1 : Matrix n n ℤ) i j [ZMOD p] := by
  rw [← Matrix.map_one (Int.castRingHom (ZMod p)) (map_zero _) (map_one _)]
  constructor
  · intro h i j
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg (fun M => M i j) h)
  · intro h
    ext i j
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i j)

/-- If `X * U = 0` for integer matrices and `det U` is nonzero modulo `p`, then `X = 0`. -/
theorem eq_zero_of_mul_eq_zero_of_det_map_ne_zero {p : ℕ} {X U : Matrix n n ℤ}
    (hXU : X * U = 0) (hU : (U.map (Int.castRingHom (ZMod p))).det ≠ 0) : X = 0 := by
  have hdet : U.det ≠ 0 := by
    intro h
    apply hU
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have hX : U.det • X = 0 := by
    calc U.det • X = X * (U * U.adjugate) := by rw [mul_adjugate, Matrix.mul_smul, mul_one]
      _ = 0 := by rw [← mul_assoc, hXU, zero_mul]
  ext i j
  have h : (U.det • X) i j = 0 := by rw [hX]; rfl
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hdet

/-- **Minkowski, coprime case.** Let `p` be a prime and `g` an integer matrix congruent to the
identity modulo `p`. If `g ^ m = 1` for some `m` not divisible by `p`, then `g = 1`. -/
theorem eq_one_of_pow_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {g : Matrix n n ℤ}
    (hg : g.map (Int.castRingHom (ZMod p)) = 1) {m : ℕ} (hm : g ^ m = 1) (hpm : ¬p ∣ m) :
    g = 1 := by
  have hS : (∑ k ∈ Finset.range m, g ^ k).map (Int.castRingHom (ZMod p)) =
      (m : ZMod p) • (1 : Matrix n n (ZMod p)) := by
    rw [← RingHom.mapMatrix_apply, map_sum]
    simp only [map_pow, RingHom.mapMatrix_apply, hg, one_pow, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
  have h0 : (g - 1) * ∑ k ∈ Finset.range m, g ^ k = 0 := by
    rw [mul_geom_sum, hm, sub_self]
  refine sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_det_map_ne_zero (p := p) h0 ?_)
  rw [hS, det_smul, det_one, mul_one]
  exact pow_ne_zero _ (by rwa [Ne, ZMod.natCast_eq_zero_iff])

/-- **Minkowski, order three.** An integer matrix congruent to the identity modulo `3` whose cube
is the identity is the identity. -/
theorem eq_one_of_pow_three_eq_one {g : Matrix n n ℤ}
    (hg : g.map (Int.castRingHom (ZMod 3)) = 1) (h3 : g ^ 3 = 1) : g = 1 := by
  have hdvd : ∀ i j, ∃ c : ℤ, g i j - (1 : Matrix n n ℤ) i j = 3 * c := fun i j =>
    ((map_intCast_eq_one_iff.mp hg) i j).symm.dvd
  choose c hc using hdvd
  set A : Matrix n n ℤ := Matrix.of c with hA
  have hgA : g = 1 + (3 : ℤ) • A := by
    ext i j
    have := hc i j
    rw [Matrix.add_apply, Matrix.smul_apply, hA, of_apply, smul_eq_mul]
    omega
  set U : Matrix n n ℤ := 1 + (3 : ℤ) • A + (3 : ℤ) • A ^ 2 with hU
  have key : (9 : ℤ) • (A * U) = 0 := by
    rw [hgA] at h3
    calc (9 : ℤ) • (A * U) = (1 + (3 : ℤ) • A) ^ 3 - 1 := by rw [hU]; noncomm_ring
      _ = 0 := by rw [h3, sub_self]
  have hAU : A * U = 0 := by
    ext i j
    have h : ((9 : ℤ) • (A * U)) i j = 0 := by rw [key]; rfl
    rw [Matrix.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hUmap : U.map (Int.castRingHom (ZMod 3)) = 1 := by
    have h30 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    rw [hU, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_zsmul, map_zsmul,
      ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3), h30, zero_smul,
      zero_smul, add_zero, add_zero]
  have hA0 : A = 0 := eq_zero_of_mul_eq_zero_of_det_map_ne_zero (p := 3) hAU
    (by rw [hUmap, det_one]; exact one_ne_zero)
  rw [hgA, hA0, smul_zero, add_zero]

/-- Matrix version of Lemma 8 modulo 3, stated with reduction maps. -/
theorem eq_one_of_isOfFinOrder_of_map_three {g : Matrix n n ℤ} (hg : IsOfFinOrder g)
    (h3 : g.map (Int.castRingHom (ZMod 3)) = 1) : g = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hdvd : 3 ∣ orderOf g
  · exfalso
    obtain ⟨k, hk⟩ := hdvd
    have hpos := hg.orderOf_pos
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hlt : k < orderOf g := by omega
    apply pow_ne_one_of_lt_orderOf hk0 hlt
    apply eq_one_of_pow_three_eq_one
    · rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, h3, one_pow]
    · rw [← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one]
  · exact eq_one_of_pow_eq_one_of_not_dvd h3 (pow_orderOf_eq_one g) hdvd

/-- Matrix version of Lemma 8 modulo 2, stated with reduction maps. -/
theorem eq_one_of_odd_orderOf_of_map_two {g : Matrix n n ℤ} (hodd : Odd (orderOf g))
    (h2 : g.map (Int.castRingHom (ZMod 2)) = 1) : g = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine eq_one_of_pow_eq_one_of_not_dvd h2 (pow_orderOf_eq_one g) ?_
  obtain ⟨k, hk⟩ := hodd
  omega

end Congruence

/-- **Lemma 8 (modulo 3).** An integer matrix of finite order that is congruent to the identity
modulo 3 is the identity (Minkowski). -/
theorem eq_one_of_isOfFinOrder_of_modEq_three {d : ℕ} {g : Matrix (Fin d) (Fin d) ℤ}
    (hg : IsOfFinOrder g) (h3 : ∀ i j, g i j ≡ (1 : Matrix (Fin d) (Fin d) ℤ) i j [ZMOD 3]) :
    g = 1 :=
  eq_one_of_isOfFinOrder_of_map_three hg (map_intCast_eq_one_iff.mpr h3)

/-- **Lemma 8 (modulo 2).** An integer matrix of odd order that is congruent to the identity
modulo 2 is the identity. Finite order is implied by `Odd (orderOf g)`, since `orderOf g = 0`
for `g` of infinite order. -/
theorem eq_one_of_odd_orderOf_of_modEq_two {d : ℕ} {g : Matrix (Fin d) (Fin d) ℤ}
    (hodd : Odd (orderOf g))
    (h2 : ∀ i j, g i j ≡ (1 : Matrix (Fin d) (Fin d) ℤ) i j [ZMOD 2]) : g = 1 :=
  eq_one_of_odd_orderOf_of_map_two hodd (map_intCast_eq_one_iff.mpr h2)

section Groups

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Reduction modulo `p` of the elements of a subgroup of `GL_n(ℤ)`, as a monoid homomorphism. -/
def reductionHom (G : Subgroup (GL n ℤ)) (p : ℕ) : G →* Matrix n n (ZMod p) :=
  (RingHom.toMonoidHom
      ((Int.castRingHom (ZMod p)).mapMatrix : Matrix n n ℤ →+* Matrix n n (ZMod p))).comp
    ((Units.coeHom (Matrix n n ℤ)).comp G.subtype)

/-- `reductionHom G p` reduces the entries of the underlying integer matrix modulo `p`. -/
theorem reductionHom_apply (G : Subgroup (GL n ℤ)) (p : ℕ) (g : G) :
    reductionHom G p g = (g : GL n ℤ).1.map (Int.castRingHom (ZMod p)) :=
  rfl

/-- The underlying integer matrix of an element of a finite subgroup of `GL_n(ℤ)` has finite
order. -/
theorem isOfFinOrder_val {G : Subgroup (GL n ℤ)} [Finite G] (g : G) :
    IsOfFinOrder (g : GL n ℤ).1 :=
  ((Units.coeHom (Matrix n n ℤ)).comp G.subtype).isOfFinOrder (isOfFinOrder_of_finite g)

/-- The order of the underlying integer matrix of an element of a finite subgroup of `GL_n(ℤ)`
divides the order of the subgroup. -/
theorem orderOf_val_dvd_natCard {G : Subgroup (GL n ℤ)} [Finite G] (g : G) :
    orderOf (g : GL n ℤ).1 ∣ Nat.card G :=
  (orderOf_map_dvd ((Units.coeHom (Matrix n n ℤ)).comp G.subtype) g).trans
    (orderOf_dvd_natCard g)

end Groups

/-- **Lemma 8**: a finite subgroup of `GL_d(ℤ)` acts faithfully on `(ℤ/3)^d`. -/
theorem injective_map_zmod_three {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G] :
    Function.Injective (fun g : G => (g : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod 3))) := by
  change Function.Injective (reductionHom G 3)
  rw [injective_iff_map_eq_one]
  intro g hg
  exact Subtype.ext (Units.ext (eq_one_of_isOfFinOrder_of_map_three (isOfFinOrder_val g) hg))

/-- **Lemma 8**: a finite subgroup of `GL_d(ℤ)` of odd order acts faithfully on `(ℤ/2)^d`. -/
theorem injective_map_zmod_two {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G]
    (hodd : Odd (Nat.card G)) :
    Function.Injective (fun g : G => (g : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod 2))) := by
  change Function.Injective (reductionHom G 2)
  rw [injective_iff_map_eq_one]
  intro g hg
  exact Subtype.ext (Units.ext (eq_one_of_odd_orderOf_of_map_two
    (hodd.of_dvd_nat (orderOf_val_dvd_natCard g)) hg))

section Form

variable {n : Type*} [Fintype n] {R : Type*} [CommRing R]

/-- Transport of the bilinear form `u ⬝ᵥ Q *ᵥ v` along matrices. -/
theorem mulVec_dotProduct_mulVec_mulVec (A C Q : Matrix n n R) (u v : n → R) :
    (A *ᵥ u) ⬝ᵥ (Q *ᵥ (C *ᵥ v)) = u ⬝ᵥ ((Aᵀ * Q * C) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose]

/-- The bilinear form of a symmetric matrix is symmetric. -/
theorem dotProduct_mulVec_comm {Q : Matrix n n R} (hQ : Qᵀ = Q) (u v : n → R) :
    u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  calc u ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ (Qᵀ *ᵥ v) := by rw [hQ]
    _ = v ⬝ᵥ (Q *ᵥ u) := dotProduct_transpose_mulVec Q u v

/-- Expansion of the quadratic form of a symmetric matrix at `a • u - b • v`. -/
theorem dotProduct_mulVec_smul_sub_smul {Q : Matrix n n R} (hQ : Qᵀ = Q) (a b : R)
    (u v : n → R) :
    (a • u - b • v) ⬝ᵥ (Q *ᵥ (a • u - b • v)) =
      a ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) - 2 * a * b * (u ⬝ᵥ (Q *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (Q *ᵥ v)) := by
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_comm hQ v u]
  ring

end Form

/-- **Lemma 8, Eq. (20).** An integer matrix preserving a positive definite rational form `Q`
has entries with `g_ij² ≤ (Q⁻¹)_ii Q_jj`. -/
theorem sq_entry_le {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {g : Matrix (Fin d) (Fin d) ℤ}
    (hg : (g.map (Int.cast : ℤ → ℚ))ᵀ * Q * g.map (Int.cast : ℤ → ℚ) = Q) (i j : Fin d) :
    ((g i j : ℚ)) ^ 2 ≤ Q⁻¹ i i * Q j j := by
  have hQt : Qᵀ = Q := by
    have h := hQ.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hQiQ : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hdet
  have hQit : Q⁻¹ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQt]
  -- `x = g e_j` and `y = Q⁻¹ e_i`.
  have hxx : (g.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single j 1) ⬝ᵥ
      (Q *ᵥ (g.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single j 1)) = Q j j := by
    rw [mulVec_dotProduct_mulVec_mulVec, hg, mulVec_single_one, single_one_dotProduct]
    rfl
  have hyy : (Q⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ (Q *ᵥ (Q⁻¹ *ᵥ Pi.single i 1)) = Q⁻¹ i i := by
    rw [mulVec_dotProduct_mulVec_mulVec, hQit, hQiQ, one_mul, mulVec_single_one,
      single_one_dotProduct]
    rfl
  have hyx : (Q⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ (Q *ᵥ (g.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single j 1)) =
      (g i j : ℚ) := by
    rw [mulVec_dotProduct_mulVec_mulVec, hQit, hQiQ, one_mul, mulVec_single_one,
      single_one_dotProduct]
    rfl
  have hz := hQ.posSemidef.dotProduct_mulVec_nonneg
    (Q j j • (Q⁻¹ *ᵥ Pi.single i 1) - (g i j : ℚ) • (g.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single j 1))
  rw [star_trivial, dotProduct_mulVec_smul_sub_smul hQt, hyy, hyx, hxx] at hz
  have hpos : 0 < Q j j := hQ.diag_pos
  have h1 : 0 ≤ Q j j * (Q⁻¹ i i * Q j j - (g i j : ℚ) ^ 2) := by
    have e : Q j j * (Q⁻¹ i i * Q j j - (g i j : ℚ) ^ 2) =
        Q j j ^ 2 * Q⁻¹ i i - 2 * Q j j * (g i j : ℚ) * (g i j : ℚ) + (g i j : ℚ) ^ 2 * Q j j := by
      ring
    rw [e]
    exact hz
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp h1)

/-! ### Finiteness

The paper deduces that `G ≤ GL(M) ∩ O(Q)` is finite from the compactness of the real orthogonal
group. Eq. (20) gives this directly: the entries of an integral isometry of `Q` are bounded. -/

/-- The entries of an integral isometry of a positive definite rational form `Q` satisfy
`|g_ij| ≤ ⌈(Q⁻¹)_ii Q_jj⌉`. -/
theorem abs_entry_le_ceil {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {g : Matrix (Fin d) (Fin d) ℤ}
    (hg : (g.map (Int.cast : ℤ → ℚ))ᵀ * Q * g.map (Int.cast : ℤ → ℚ) = Q) (i j : Fin d) :
    |g i j| ≤ ⌈Q⁻¹ i i * Q j j⌉ := by
  have h1 : |g i j| ≤ g i j ^ 2 := by
    rw [← Int.natCast_natAbs]
    exact Int.natAbs_le_self_sq _
  have h2 : ((g i j ^ 2 : ℤ) : ℚ) ≤ ⌈Q⁻¹ i i * Q j j⌉ := by
    push_cast
    exact (sq_entry_le hQ hg i j).trans (Int.le_ceil _)
  exact h1.trans (Int.cast_le.mp h2)

/-- The integral isometries of a positive definite rational form form a finite set. -/
theorem finite_setOf_transpose_mul_mul_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) :
    {g : Matrix (Fin d) (Fin d) ℤ |
      (g.map (Int.cast : ℤ → ℚ))ᵀ * Q * g.map (Int.cast : ℤ → ℚ) = Q}.Finite := by
  let N : Fin d → Fin d → ℤ := fun i j => ⌈Q⁻¹ i i * Q j j⌉
  have hbox : (Set.univ.pi fun i => Set.univ.pi fun j => Set.Icc (-N i j) (N i j) :
      Set (Fin d → Fin d → ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hbox.subset fun g hg => ?_
  rw [Set.mem_univ_pi]
  intro i
  rw [Set.mem_univ_pi]
  intro j
  exact abs_le.mp (abs_entry_le_ceil hQ hg i j)

/-- A subgroup of `GL_d(ℤ)` preserving a positive definite rational form is finite. -/
theorem finite_of_forall_transpose_mul_mul_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) (G : Subgroup (GL (Fin d) ℤ))
    (hG : ∀ g ∈ G, (g.1.map (Int.cast : ℤ → ℚ))ᵀ * Q * g.1.map (Int.cast : ℤ → ℚ) = Q) :
    Finite G := by
  have := (finite_setOf_transpose_mul_mul_eq hQ).to_subtype
  exact Finite.of_injective
    (fun g : G => (⟨(g : GL (Fin d) ℤ).1, hG g g.2⟩ : {g : Matrix (Fin d) (Fin d) ℤ |
      (g.map (Int.cast : ℤ → ℚ))ᵀ * Q * g.map (Int.cast : ℤ → ℚ) = Q}))
    fun a b hab => Subtype.ext (Units.ext (congrArg Subtype.val hab))

/-- **Lemma 8**, as stated in the paper: a subgroup `G ≤ GL_d(ℤ) ∩ O(Q)` for a positive definite
rational form `Q` acts faithfully on `(ℤ/3)^d`. No finiteness assumption is needed. -/
theorem injective_map_zmod_three_of_forall_transpose_mul_mul_eq {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (G : Subgroup (GL (Fin d) ℤ))
    (hG : ∀ g ∈ G, (g.1.map (Int.cast : ℤ → ℚ))ᵀ * Q * g.1.map (Int.cast : ℤ → ℚ) = Q) :
    Function.Injective (fun g : G => (g : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod 3))) :=
  have := finite_of_forall_transpose_mul_mul_eq hQ G hG
  injective_map_zmod_three G

/-- **Lemma 8**, as stated in the paper: an odd-order subgroup `H ≤ GL_d(ℤ) ∩ O(Q)` for a positive
definite rational form `Q` acts faithfully on `(ℤ/2)^d`. -/
theorem injective_map_zmod_two_of_forall_transpose_mul_mul_eq {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (H : Subgroup (GL (Fin d) ℤ))
    (hH : ∀ g ∈ H, (g.1.map (Int.cast : ℤ → ℚ))ᵀ * Q * g.1.map (Int.cast : ℤ → ℚ) = Q)
    (hodd : Odd (Nat.card H)) :
    Function.Injective (fun g : H => (g : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod 2))) :=
  have := finite_of_forall_transpose_mul_mul_eq hQ H hH
  injective_map_zmod_two H hodd

end SingleExponentialLIP
