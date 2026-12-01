import ShortestVectorLIP.ShrunkSubspace.Transfer
import ShortestVectorLIP.ShrunkSubspace.DenominatorBound
import ShortestVectorLIP.ShrunkSubspace.SmallCertificate
import ShortestVectorLIP.ShrunkSubspace.WongBounds
import ShortestVectorLIP.ShrunkSubspace.Projector

/-!
# The smallest shrunk subspace from a Wong certificate

Input: an integer family `A₁, …, A_p` of `m × n` matrices, and a rational certificate in a blow-up, i.e. coefficient
matrices `X` with `W∞ ⊆ im(Σ Aᵢ ⊗ Xᵢ)` for the second Wong sequence. [IQS18, Thm. 1.5] constructs such a certificate
in blow-up size `d ≤ n + m + 1`.

From such a certificate this file derives what `Algorithm.ShrunkSubspaceOracle` asks of its output.

* **`spec`**: a rational matrix whose columns span the smallest shrunk subspace over `ℚ` spans the smallest shrunk
  subspace over `ℂ` ([FSG23] Lemmas 6.3 and 6.6, transferred with [IKQS15] p. 7).
* **`den`** ([FSG23] Theorem 3.14, proved as in [FSG23] pp. 37–38): a symmetric idempotent rational matrix with that
  column span has entries with a common denominator at most
  `2 ^ (86 (n + m + 1)⁵ (⌊log₂ ((M + 1)(n + m + 1))⌋ + 1))`, for entries bounded by `M`. This is the form of
  `Algorithm.ShrunkSubspaceOracle.den`, with `c = 86`.

The proof of `den` follows [FSG23]. A linearly independent subfamily with the same span removes the number of
matrices (§6.2). Schwartz–Zippel gives a small-entry maximum-rank matrix in the same blow-up (Theorem 6.7).
`WongBounds` gives integer spanning vectors (Lemma 6.4). Their slices span the smallest shrunk subspace
(Lemmas 6.5–6.6). The projector bound is Theorem A.2 (`Projector`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

variable {p m n : ℕ}

/-- The rational family of an integer family. -/
abbrev castQ (A : Fin p → Matrix (Fin m) (Fin n) ℤ) : Fin p → Matrix (Fin m) (Fin n) ℚ :=
  fun g => (A g).map (Int.cast : ℤ → ℚ)

/-- **`spec` over `ℂ` from a rational certificate.** Let `X` be a certificate over `ℚ` in a blow-up of positive size,
and let the columns of a rational matrix `P` span the smallest shrunk subspace of the family over `ℚ`. Then the same
columns span the smallest shrunk subspace over `ℂ`.

The `ℚ`-subspace is the slice of `A₀⁻¹ W∞` ([FSG23] Lemmas 6.3 and 6.6; uniqueness). Over `ℂ` the smallest shrunk
subspace is the extension of that slice. -/
theorem isSmallestShrunk_complex_of_certificate (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (hd : 0 < d) (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (hc : IsWongCertificate (blowupMatrix (castQ A) X) (blowup (castQ A) d)) {k : Type*}
    (P : Matrix (Fin n) k ℚ)
    (hP : IsSmallestShrunk (castQ A) (Submodule.span ℚ (Set.range fun j => fun i => P i j))) :
    IsSmallestShrunk (fun g => (A g).map (Int.cast : ℤ → ℂ))
      (Submodule.span ℂ (Set.range fun j => fun i => ((P i j : ℚ) : ℂ))) := by
  have hQ := isSmallestShrunk_slice_of_certificate hd X hc
  have heq := hP.unique hQ
  have hC := isSmallestShrunk_extendField_slice_of_certificate (L := ℂ) hd X hc
  rw [← heq, ← span_range_map_eq_extendField] at hC
  have hA : (fun g => (A g).map (Int.cast : ℤ → ℂ)) =
      fun g => (castQ A g).map (algebraMap ℚ ℂ) := by
    funext g
    ext i j
    simp [castQ, map_intCast]
  have hcols : (Set.range fun j => fun i => ((P i j : ℚ) : ℂ)) =
      Set.range fun j => fun i => algebraMap ℚ ℂ (P i j) := by
    simp only [eq_ratCast]
  rw [hA, hcols]
  exact hC

section General

variable {K : Type*} [Field K] {ι m' n' : Type*} [Fintype m'] [Fintype n']

/-- **A matrix of at least the rank of a certificate is a certificate.** Let `A₁` and `A₀` lie in the span of the
family, with `W∞ ⊆ im A₁` and `rank A₁ ≤ rank A₀`. Weak duality bounds the shrinkage `dim ker A₁` of `A₁⁻¹ W∞` by
`dim ker A₀ ≤ dim ker A₁`. So `A₀⁻¹ W∞` attains `dim ker A₀`, and [IKQS15] Lemma 9 (⇒) gives `W∞ ⊆ im A₀`. -/
theorem isWongCertificate_of_rank_le {A : ι → Matrix m' n' K} {A₀ A₁ : Matrix m' n' K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (hA₁ : A₁ ∈ Submodule.span K (Set.range A))
    (hc : IsWongCertificate A₁ A) (hr : A₁.rank ≤ A₀.rank) : IsWongCertificate A₀ A := by
  set U := (wongLimit A₁ A).comap A₁.mulVecLin
  have hU : shrinkage A U = finrank K (LinearMap.ker A₁.mulVecLin) := shrinkage_comap_wongLimit hA₁ hc
  have hle : shrinkage A U ≤ finrank K (LinearMap.ker A₀.mulVecLin) := shrinkage_le_finrank_ker hA₀ U
  have h0 := A₀.mulVecLin.finrank_range_add_finrank_ker
  have h1 := A₁.mulVecLin.finrank_range_add_finrank_ker
  have hr' : finrank K (LinearMap.range A₁.mulVecLin) ≤ finrank K (LinearMap.range A₀.mulVecLin) := hr
  have hker : finrank K (LinearMap.ker A₀.mulVecLin) ≤ finrank K (LinearMap.ker A₁.mulVecLin) := by omega
  refine isWongCertificate_of_shrinkage_eq hA₀ (U := U) ?_
  rw [hU] at hle ⊢
  exact le_antisymm hle (by exact_mod_cast hker)

end General

section Den

open scoped Kronecker

/-- Dimension count for the blow-up: `|m × d| + |n × d| + 1 ≤ (n + m + 1)²` when `d ≤ n + m + 1`. -/
theorem card_blowup_le_sq {m n d : ℕ} (hd : d ≤ n + m + 1) :
    Fintype.card (Fin m × Fin d) + Fintype.card (Fin n × Fin d) + 1 ≤ (n + m + 1) ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

/-- Entry count: `N (M₀ + 1)(M + 1) ≤ ((M + 1) S)⁶` when `N ≤ S²` and `M₀ ≤ S⁴ M`. -/
theorem blowup_entry_le_pow {S M M₀ N : ℕ} (hS : 1 ≤ S) (hN : N ≤ S ^ 2) (hM₀ : M₀ ≤ S ^ 4 * M) :
    N * (M₀ + 1) * (M + 1) ≤ ((M + 1) * S) ^ 6 := by
  have h4 : 1 ≤ S ^ 4 := Nat.one_le_pow _ _ hS
  have h1 : M₀ + 1 ≤ S ^ 4 * (M + 1) := by nlinarith
  have h2 : (M + 1) ^ 2 ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos M) (by norm_num)
  calc N * (M₀ + 1) * (M + 1) ≤ S ^ 2 * (S ^ 4 * (M + 1)) * (M + 1) := by gcongr
    _ = S ^ 6 * (M + 1) ^ 2 := by ring
    _ ≤ S ^ 6 * (M + 1) ^ 6 := Nat.mul_le_mul_left _ h2
    _ = ((M + 1) * S) ^ 6 := by ring

/-- **[FSG23] Theorem 3.14, from a certificate in blow-up size `d ≤ n + m + 1`.** Let `A` be an integer family with
entries bounded by `M`, and `X` a rational Wong certificate in the blow-up of size `d`, `0 < d ≤ n + m + 1`. [IQS18]
Thm. 1.5 provides such a certificate. Let `P` be a symmetric idempotent rational matrix whose columns span the smallest
shrunk subspace over `ℚ`. Then the entries of `P` have a common denominator
`D ≤ 2 ^ (86 (n + m + 1)⁵ (⌊log₂ ((M + 1)(n + m + 1))⌋ + 1))`, which is `e^{O(n⁵ log(Mn))}` as in [FSG23]. -/
theorem exists_den_of_certificate (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {M : ℕ}
    (hM : ∀ g i j, |A g i j| ≤ M) {d : ℕ} (hd : 0 < d) (hdS : d ≤ n + m + 1)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (hc : IsWongCertificate (blowupMatrix (castQ A) X) (blowup (castQ A) d))
    (P : Matrix (Fin n) (Fin n) ℚ) (hPs : Pᵀ = P) (hPi : P * P = P)
    (hP : IsSmallestShrunk (castQ A) (Submodule.span ℚ (Set.range fun j => fun i => P i j))) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (86 * (n + m + 1) ^ 5 * (Nat.log 2 ((M + 1) * (n + m + 1)) + 1)) ∧
      ∀ i j, (P i j).den ∣ D := by
  classical
  set Aq := castQ A with hAq
  set S := n + m + 1 with hSdef
  have hS : 1 ≤ S := by omega
  -- a linearly independent subfamily with the same span ([FSG23] Thm 6.7 with `p ≤ mn`)
  obtain ⟨κ, hκfin, a, -, hκ, hspan⟩ := exists_linearIndependent_subfamily Aq
  obtain ⟨Y, hY⟩ := exists_blowupMatrix_eq_of_mem_span Aq (Aq ∘ a)
    (fun g => hspan ▸ Submodule.subset_span (Set.mem_range_self g)) X
  -- Schwartz–Zippel: a small-entry matrix of at least the same rank ([FSG23] Thm 6.7)
  obtain ⟨X', hX'le, hrank⟩ := exists_small_blowupMatrix_rank (Aq ∘ a) Y
  set R := (blowupMatrix (Aq ∘ a) Y).rank with hR
  set A₀ := blowupMatrixInt (A ∘ a) X' with hA₀def
  have hA₀q : A₀.map (Int.cast : ℤ → ℚ) =
      blowupMatrix (Aq ∘ a) (fun g => (X' g).map (Nat.cast : ℕ → ℚ)) :=
    blowupMatrixInt_map (A ∘ a) X'
  have hspan_sub : Submodule.span ℚ (Set.range (blowup (Aq ∘ a) d)) ≤
      Submodule.span ℚ (Set.range (blowup Aq d)) := by
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨(a x.1, x.2), rfl⟩
  have hA₀span : A₀.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range (blowup Aq d)) := by
    rw [hA₀q]; exact hspan_sub (blowupMatrix_mem_span (Aq ∘ a) _)
  have hcsmall : IsWongCertificate (A₀.map (Int.cast : ℤ → ℚ)) (blowup Aq d) := by
    refine isWongCertificate_of_rank_le hA₀span (blowupMatrix_mem_span Aq X) hc ?_
    rw [hA₀q, ← hY]; exact hrank
  -- integer spanning vectors of `A₀⁻¹ W∞` ([FSG23] Lemma 6.4)
  have hfam : (fun x => (blowupInt A d x).map (Int.cast : ℤ → ℚ)) = blowup Aq d :=
    funext (blowupInt_map A d)
  have hcint : IsWongCertificate (A₀.map (Int.cast : ℤ → ℚ))
      (fun x => (blowupInt A d x).map (Int.cast : ℤ → ℚ)) := by
    rw [hfam]; exact hcsmall
  set M₀ := Fintype.card κ * M * R with hM₀def
  have hA₀bd : ∀ i j, |A₀ i j| ≤ (M₀ : ℤ) :=
    abs_blowupMatrixInt_le (A ∘ a) X' (fun g i j => hM (a g) i j) hX'le
  obtain ⟨s, hsbd, hsspan⟩ :=
    exists_int_span_comap_wongLimit A₀ (blowupInt A d) hA₀bd (abs_blowupInt_le A d hM) hcint
  rw [hfam] at hsspan
  set N := Fintype.card (Fin m × Fin d) + Fintype.card (Fin n × Fin d) + 1 with hNdef
  set H := (N * (M₀ + 1) * (M + 1)) ^ (7 * N ^ 2) with hHdef
  -- the smallest shrunk subspace is the slice of `A₀⁻¹ W∞` ([FSG23] Lemmas 6.3, 6.5, 6.6)
  set Sb := (wongLimit (A₀.map (Int.cast : ℤ → ℚ)) (blowup Aq d)).comap
    (A₀.map (Int.cast : ℤ → ℚ)).mulVecLin with hSbdef
  have hSb : IsSmallestShrunk (blowup Aq d) Sb := isSmallestShrunk_comap_wongLimit hA₀span hcsmall
  have hU0 : IsSmallestShrunk Aq (slice Sb) := hSb.of_blowup hd
  set k0 : Fin d := ⟨0, hd⟩
  have hU0eq : slice Sb = Sb.map (sliceMap k0) := by
    conv_rhs => rw [hSb.eq_tensorUp_slice]
    rw [map_sliceMap_tensorUp]
  have hPU : Submodule.span ℚ (Set.range fun j => fun i => P i j) = slice Sb := hP.unique hU0
  -- integer spanning vectors of the slice
  set s' : Finset (Fin n → ℤ) := s.image (fun v i => v (i, k0)) with hs'def
  have hs'span : Submodule.span ℚ ((fun v : Fin n → ℤ => fun j => (v j : ℚ)) '' (s' : Set (Fin n → ℤ))) =
      slice Sb := by
    rw [hU0eq, ← hsspan, Submodule.map_span, hs'def, Finset.coe_image, Set.image_image, Set.image_image]
    rfl
  have hs'bd : ∀ v ∈ s', ∀ j, |v j| ≤ (H : ℤ) := by
    intro v hv j
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact hsbd w hw (j, k0)
  -- a basis among them
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℚ
    ((fun v : Fin n → ℤ => fun j => (v j : ℚ)) '' (s' : Set (Fin n → ℤ)))
  have hbfin : b.Finite := ((s'.finite_toSet).image _).subset hbsub
  let _ : Fintype b := hbfin.fintype
  set k := Fintype.card b with hkdef
  let e : b ≃ Fin k := Fintype.equivFin b
  choose w hw using fun x : b => hbsub x.2
  let B' : Matrix (Fin n) (Fin k) ℤ := fun i j => w (e.symm j) i
  have hcol : (B'.map (Int.cast : ℤ → ℚ)).col = Subtype.val ∘ e.symm := by
    funext j i
    exact congrFun (hw (e.symm j)).2 i
  have hBli : LinearIndependent ℚ (B'.map (Int.cast : ℤ → ℚ)).col := by
    rw [hcol]; exact hbli.comp e.symm e.symm.injective
  have hBspan : Submodule.span ℚ (Set.range (B'.map (Int.cast : ℤ → ℚ)).col) = slice Sb := by
    rw [hcol, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe, hbspan, hs'span]
  have hB'bd : ∀ i j, |B' i j| ≤ (H : ℤ) := fun i j => hs'bd _ (hw (e.symm j)).1 i
  have hkn : k ≤ n := by
    have := hBli.fintype_card_le_finrank
    simpa using this
  -- the projector ([FSG23] Thm A.2)
  have hPeq : P = projMatrix (B'.map (Int.cast : ℤ → ℚ)) := by
    refine eq_projMatrix_of_symm_idem hBli P hPs hPi ?_
    rw [hBspan, ← hPU]
    rfl
  obtain ⟨D, hDpos, hDle, hDdvd⟩ := exists_den_projMatrix_fin B' hBli hB'bd
  refine ⟨D, hDpos, ?_, fun i j => hPeq ▸ hDdvd i j⟩
  -- arithmetic ([FSG23] proof of Thm 3.14)
  have hN : N ≤ S ^ 2 := card_blowup_le_sq hdS
  have hκR : Fintype.card κ * R ≤ S ^ 4 := by
    have h1 : Fintype.card κ ≤ S * S := by
      have := hκ; simp only [Fintype.card_fin] at this
      calc Fintype.card κ ≤ m * n := this
        _ ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    have h2 : R ≤ S * S := by
      have := Matrix.rank_le_card_width (blowupMatrix (Aq ∘ a) Y)
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      calc R ≤ n * d := this
        _ ≤ S * S := Nat.mul_le_mul (by omega) hdS
    calc Fintype.card κ * R ≤ (S * S) * (S * S) := Nat.mul_le_mul h1 h2
      _ = S ^ 4 := by ring
  have hM₀ : M₀ ≤ S ^ 4 * M := by
    calc M₀ = (Fintype.card κ * R) * M := by rw [hM₀def]; ring
      _ ≤ S ^ 4 * M := Nat.mul_le_mul_right M hκR
  have hX : N * (M₀ + 1) * (M + 1) ≤ ((M + 1) * S) ^ 6 := blowup_entry_le_pow hS hN hM₀
  have hDle' : D ≤ k.factorial * (n * H ^ 2) ^ k := by simpa using hDle
  have := den_le_two_pow_of_bounds (C := 7) hS hN hX le_rfl (le_trans hkn (by omega)) (by omega) hDle'
  simpa [hSdef] using this

end Den

end ShortestVectorLIP.ShrunkSubspace
