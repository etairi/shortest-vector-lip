import ShortestVectorLIP.ShrunkSubspace.Defs

/-!
# The denominator bound of [FSG23] Theorem 3.14: arithmetic

The proof of [FSG23] Theorem 3.14 (p. 38) chains three estimates.

* A small-entry maximum-rank matrix in the blow-up of size `d` (Theorem 6.7).
* Entry bounds for a basis of the smallest shrunk subspace (Lemma 6.4).
* The projector bound of Theorem A.2.

Write `S = n + m + 1`, `Q = (M + 1) S` and `L = ⌊log₂ Q⌋`. This file turns the resulting estimates into the form of
`Algorithm.ShrunkSubspaceOracle.den`: denominators are at most `2 ^ (c * S ^ 5 * (L + 1))`. The estimates are:

* the entry bound `H ≤ X ^ (C N²)` with `X ≤ Q⁶` and `N ≤ S²`;
* the projector bound `D ≤ k! (n' H²)ᵏ` with `k, n' ≤ S`.

The constant is `c = 12 C + 2`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

/-- `x ≤ Q` gives `xᵉ ≤ 2 ^ (e (⌊log₂ Q⌋ + 1))`. -/
theorem pow_le_two_pow_log_of_le {x Q : ℕ} (hx : x ≤ Q) (e : ℕ) :
    x ^ e ≤ 2 ^ (e * (Nat.log 2 Q + 1)) := by
  have hQ : Q < 2 ^ (Nat.log 2 Q + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q
  calc x ^ e ≤ Q ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ (Nat.log 2 Q + 1)) ^ e := Nat.pow_le_pow_left hQ.le e
    _ = 2 ^ (e * (Nat.log 2 Q + 1)) := by rw [← pow_mul, mul_comm]

/-- **Arithmetic of [FSG23] Theorem 3.14.** Let `S ≥ 1` and `Q = (M + 1) S`. Suppose the basis entries are bounded
by `H ≤ X ^ (C N²)` with `X ≤ Q⁶` and `N ≤ S²` ([FSG23] Lemma 6.4 and Theorem 6.7), and the projector denominator by
`D ≤ k! (n H²)ᵏ` with `k, n ≤ S` (Theorem A.2). Then `D ≤ 2 ^ ((12 C + 2) S⁵ (⌊log₂ ((M + 1) S)⌋ + 1))`. -/
theorem den_le_two_pow_of_bounds {C S M N X H D k n : ℕ} (hS : 1 ≤ S) (hN : N ≤ S ^ 2)
    (hX : X ≤ ((M + 1) * S) ^ 6) (hH : H ≤ X ^ (C * N ^ 2)) (hk : k ≤ S) (hn : n ≤ S)
    (hD : D ≤ k.factorial * (n * H ^ 2) ^ k) :
    D ≤ 2 ^ ((12 * C + 2) * S ^ 5 * (Nat.log 2 ((M + 1) * S) + 1)) := by
  set Q := (M + 1) * S with hQdef
  set L := Nat.log 2 Q with hLdef
  have hSQ : S ≤ Q := by
    calc S = 1 * S := (one_mul S).symm
      _ ≤ (M + 1) * S := Nat.mul_le_mul_right S (by omega)
  have hQpos : 1 ≤ Q := le_trans hS hSQ
  -- the entry bound in powers of two
  have hH' : H ≤ 2 ^ (6 * C * S ^ 4 * (L + 1)) := by
    have h1 : X ^ (C * N ^ 2) ≤ (Q ^ 6) ^ (C * N ^ 2) := Nat.pow_le_pow_left hX _
    have h2 : (Q ^ 6) ^ (C * N ^ 2) ≤ (Q ^ 6) ^ (C * S ^ 4) := by
      apply Nat.pow_le_pow_right (Nat.one_le_pow _ _ hQpos)
      have : N ^ 2 ≤ (S ^ 2) ^ 2 := Nat.pow_le_pow_left hN 2
      calc C * N ^ 2 ≤ C * (S ^ 2) ^ 2 := Nat.mul_le_mul_left C this
        _ = C * S ^ 4 := by ring
    have h3 : (Q ^ 6) ^ (C * S ^ 4) = Q ^ (6 * C * S ^ 4) := by rw [← pow_mul]; ring_nf
    calc H ≤ X ^ (C * N ^ 2) := hH
      _ ≤ Q ^ (6 * C * S ^ 4) := h3 ▸ h1.trans h2
      _ ≤ 2 ^ (6 * C * S ^ 4 * (L + 1)) := pow_le_two_pow_log_of_le le_rfl _
  -- the factorial
  have hfact : k.factorial ≤ 2 ^ (S * (L + 1)) := by
    calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      _ ≤ S ^ k := Nat.pow_le_pow_left hk k
      _ ≤ S ^ S := Nat.pow_le_pow_right hS hk
      _ ≤ 2 ^ (S * (L + 1)) := pow_le_two_pow_log_of_le hSQ S
  -- the power
  set E := (L + 1) * (1 + 12 * C * S ^ 4) with hE
  have hbase : max 1 (n * H ^ 2) ≤ 2 ^ E := by
    have hnH : n * H ^ 2 ≤ 2 ^ E := by
      have hn2 : n ≤ 2 ^ (L + 1) := by
        have := pow_le_two_pow_log_of_le (le_trans hn hSQ) 1
        simpa using this
      have hH2 : H ^ 2 ≤ 2 ^ (12 * C * S ^ 4 * (L + 1)) := by
        calc H ^ 2 ≤ (2 ^ (6 * C * S ^ 4 * (L + 1))) ^ 2 := Nat.pow_le_pow_left hH' 2
          _ = 2 ^ (12 * C * S ^ 4 * (L + 1)) := by rw [← pow_mul]; ring_nf
      calc n * H ^ 2 ≤ 2 ^ (L + 1) * 2 ^ (12 * C * S ^ 4 * (L + 1)) := Nat.mul_le_mul hn2 hH2
        _ = 2 ^ E := by rw [← pow_add, hE]; ring_nf
    exact max_le (Nat.one_le_two_pow) hnH
  have hpow : (n * H ^ 2) ^ k ≤ 2 ^ (S * E) := by
    calc (n * H ^ 2) ^ k ≤ (max 1 (n * H ^ 2)) ^ k := Nat.pow_le_pow_left (le_max_right _ _) k
      _ ≤ (max 1 (n * H ^ 2)) ^ S :=
          Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hk
      _ ≤ (2 ^ E) ^ S := Nat.pow_le_pow_left hbase S
      _ = 2 ^ (S * E) := by rw [← pow_mul, mul_comm]
  -- combine
  have hexp : S * (L + 1) + S * E ≤ (12 * C + 2) * S ^ 5 * (L + 1) := by
    have hS5 : S ≤ S ^ 5 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 5 := Nat.pow_le_pow_right hS (by norm_num)
    have : S * (L + 1) + S * E = (L + 1) * (2 * S + 12 * C * S ^ 5) := by rw [hE]; ring
    rw [this]
    have h2 : 2 * S + 12 * C * S ^ 5 ≤ (12 * C + 2) * S ^ 5 := by nlinarith
    calc (L + 1) * (2 * S + 12 * C * S ^ 5) ≤ (L + 1) * ((12 * C + 2) * S ^ 5) :=
          Nat.mul_le_mul_left _ h2
      _ = (12 * C + 2) * S ^ 5 * (L + 1) := by ring
  calc D ≤ k.factorial * (n * H ^ 2) ^ k := hD
    _ ≤ 2 ^ (S * (L + 1)) * 2 ^ (S * E) := Nat.mul_le_mul hfact hpow
    _ = 2 ^ (S * (L + 1) + S * E) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((12 * C + 2) * S ^ 5 * (L + 1)) := Nat.pow_le_pow_right (by norm_num) hexp

section Subfamily

open Matrix Module
open scoped Kronecker

variable {K : Type*} [Field K] {m n : Type*}

/-- A blow-up matrix of a family is a blow-up matrix of any family whose span contains it: if every `Aᵍ` is a
combination `Σⱼ c_{gj} Bⱼ`, then `Σ_g Aᵍ ⊗ Xᵍ = Σⱼ Bⱼ ⊗ (Σ_g c_{gj} Xᵍ)`. -/
theorem exists_blowupMatrix_eq_of_mem_span [Fintype m] [Fintype n] {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → Matrix m n K)
    (B : κ → Matrix m n K) (hAB : ∀ g, A g ∈ Submodule.span K (Set.range B)) {d : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) K) :
    ∃ Y : κ → Matrix (Fin d) (Fin d) K, blowupMatrix B Y = blowupMatrix A X := by
  choose c hc using fun g => (Submodule.mem_span_range_iff_exists_fun K).1 (hAB g)
  refine ⟨fun j => ∑ g, c g j • X g, ?_⟩
  ext ⟨i, k⟩ ⟨i', l⟩
  simp only [blowupMatrix, ← hc, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A linearly independent subfamily with the same span has at most `|m| |n|` members. This is how the bound of
[FSG23] Theorem 3.14 avoids the number of matrices: the matrix space, and so the smallest shrunk subspace, depends
only on the span. -/
theorem exists_linearIndependent_subfamily [Fintype m] [Fintype n] {ι : Type} (A : ι → Matrix m n K) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ι), Function.Injective a ∧
      Fintype.card κ ≤ Fintype.card m * Fintype.card n ∧
      Submodule.span K (Set.range (A ∘ a)) = Submodule.span K (Set.range A) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A
  have : Finite κ := hli.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, a, ha, ?_, hspan⟩
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at h
  exact h

/-- Casting commutes with Kronecker products. -/
theorem map_kronecker_intCast {l m' n' p' : Type*} (A : Matrix l m' ℤ) (B : Matrix n' p' ℤ) :
    (A ⊗ₖ B).map (Int.cast : ℤ → K) = A.map (Int.cast : ℤ → K) ⊗ₖ B.map (Int.cast : ℤ → K) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply]

/-- The blow-up family over `ℤ`; its cast is `blowup` of the cast family. -/
def blowupInt {ι : Type*} (A : ι → Matrix m n ℤ) (d : ℕ) :
    ι × Fin d × Fin d → Matrix (m × Fin d) (n × Fin d) ℤ :=
  fun x => A x.1 ⊗ₖ Matrix.single x.2.1 x.2.2 (1 : ℤ)

theorem blowupInt_map [Fintype m] [Fintype n] {ι : Type*} (A : ι → Matrix m n ℤ) (d : ℕ) (x : ι × Fin d × Fin d) :
    (blowupInt A d x).map (Int.cast : ℤ → K) = blowup (fun g => (A g).map (Int.cast : ℤ → K)) d x := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blowupInt, blowup, Matrix.map_apply, Matrix.kroneckerMap_apply, Int.cast_mul,
    Matrix.single_apply]
  split_ifs <;> simp

/-- Entries of the integer blow-up family are entries of the family, or zero. -/
theorem abs_blowupInt_le {ι : Type*} (A : ι → Matrix m n ℤ) (d : ℕ) {M : ℕ}
    (hA : ∀ g i j, |A g i j| ≤ M) (x : ι × Fin d × Fin d) (i : m × Fin d) (j : n × Fin d) :
    |blowupInt A d x i j| ≤ M := by
  simp only [blowupInt, Matrix.kroneckerMap_apply, abs_mul, Matrix.single_apply]
  split_ifs
  · rw [abs_one, mul_one]; exact hA _ _ _
  · rw [abs_zero, mul_zero]; exact Int.natCast_nonneg M

/-- The integer blow-up matrix `Σᵢ Aᵢ ⊗ Xᵢ` with natural-number coefficient matrices. -/
def blowupMatrixInt {ι : Type*} [Fintype ι] (A : ι → Matrix m n ℤ) {d : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) ℕ) : Matrix (m × Fin d) (n × Fin d) ℤ :=
  ∑ i, A i ⊗ₖ (X i).map (Nat.cast : ℕ → ℤ)

theorem blowupMatrixInt_map {ι : Type*} [Fintype ι] (A : ι → Matrix m n ℤ) {d : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) ℕ) :
    (blowupMatrixInt A X).map (Int.cast : ℤ → K) =
      blowupMatrix (fun g => (A g).map (Int.cast : ℤ → K)) (fun g => (X g).map (Nat.cast : ℕ → K)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [blowupMatrixInt, blowupMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- Entry bound for the integer blow-up matrix: `|Σᵢ Aᵢ ⊗ Xᵢ| ≤ |ι| M R`. -/
theorem abs_blowupMatrixInt_le {ι : Type*} [Fintype ι] (A : ι → Matrix m n ℤ) {d : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) ℕ) {M R : ℕ} (hA : ∀ g i j, |A g i j| ≤ M)
    (hX : ∀ g a b, X g a b ≤ R) (i : m × Fin d) (j : n × Fin d) :
    |blowupMatrixInt A X i j| ≤ Fintype.card ι * M * R := by
  simp only [blowupMatrixInt, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  calc |∑ g, A g i.1 j.1 * ((X g i.2 j.2 : ℕ) : ℤ)| ≤ ∑ g, |A g i.1 j.1 * ((X g i.2 j.2 : ℕ) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : ι, ((M * R : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun g _ => ?_
        rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
        exact mul_le_mul (hA g _ _) (by exact_mod_cast hX g _ _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _)
    _ = ((Fintype.card ι * M * R : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

end Subfamily

end ShortestVectorLIP.ShrunkSubspace
