import ShortestVectorLIP.Groups.Degree.Weights

/-!
# The rank lemma (M10 data plan, toolkit T3)

An elementary abelian subgroup `E ≅ (ℤ/r)^k` of a perfect finite group `L` acting faithfully on a
finite-dimensional space `W` over an algebraically closed field of characteristic zero forces
`dim W ≥ k + 1` (`docs/notes/M10-data-plan.md`, §2, item T3).

The proof counts instead of using character groups. `E` is diagonal in a basis `b₁, …, b_d` of
common eigenvectors (`exists_basis_forall_eigen`), with eigenvalues `c i a`, `r`-th roots of unity.
Since `L` is perfect, `det ρ a = ∏ i c i a = 1`, so `c d a` is determined by
`c 1 a, …, c (d-1) a`, and `a ↦ (c 1 a, …, c (d-1) a)` is injective (`ρ` is injective on `E`).
Hence `|E| ≤ r ^ (d - 1)` (`natCard_le_pow_finrank_sub_one`; at most `r` roots of `X^r - 1`), and
`r ^ k ≤ r ^ (d - 1)` gives `k + 1 ≤ d` (`add_one_le_finrank_of_elementary`).

## Main results

* `det_eq_prod_of_basis_eigen`: the determinant of an endomorphism that is diagonal in a basis.
* `natCard_le_pow_finrank_sub_one`: a set `E` of pairwise commuting elements with `a ^ r = 1`
  and `det ρ a = 1`, on which `ρ` is injective, has at most `r ^ (dim W - 1)` elements.
* `det_eq_one_of_isPerfect`: every element of a perfect group acts with determinant `1`.
* `add_one_le_finrank_of_elementary`: **the rank lemma**.

## References

* `docs/notes/M10-data-plan.md`, §2 (T3), §5 (U₄(2), A₅, A₆, B₂(2^f)).
-/

namespace ShortestVectorLIP.Degree

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]

/-- The determinant of an endomorphism `f` with `f (b k) = c k • b k` for a basis `b` is
`∏ k, c k`. -/
theorem det_eq_prod_of_basis_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K W)
    (f : Module.End K W) (c : ι → K) (hf : ∀ k, f (b k) = c k • b k) :
    LinearMap.det f = ∏ k, c k := by
  rw [← LinearMap.det_toMatrix b f]
  have h : LinearMap.toMatrix b b f = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, hf, map_smul, Basis.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [h, Matrix.det_diagonal]

/-- **Counting lemma for the rank bound.** Let `E ⊆ L` consist of pairwise commuting elements
with `a ^ r = 1` (`r > 0`) acting with determinant `1` on a finite-dimensional space over an
algebraically closed field of characteristic zero, and let `ρ` be injective on `E`. Then
`|E| ≤ r ^ (dim W - 1)`. -/
theorem natCard_le_pow_finrank_sub_one [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    (ρ : L →* (W ≃ₗ[K] W)) (E : Set L) (hE : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) {r : ℕ}
    (hr : 0 < r) (hEr : ∀ a ∈ E, a ^ r = 1)
    (hdet : ∀ a ∈ E, LinearMap.det (ρ a : W →ₗ[K] W) = 1) (hinj : Set.InjOn ρ E) :
    Nat.card E ≤ r ^ (finrank K W - 1) := by
  classical
  rcases Nat.eq_zero_or_pos (finrank K W) with hd | hd
  · -- `W = 0`: all `ρ a` agree, so `E` has at most one element
    have : Subsingleton W := Module.finrank_zero_iff.mp hd
    rw [hd, Nat.zero_sub, pow_zero]
    have hsub : Subsingleton E := ⟨fun a a' => Subtype.ext (hinj a.2 a'.2
      (LinearEquiv.ext fun w => Subsingleton.elim _ _))⟩
    have : Finite E := Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  obtain ⟨d', hd'⟩ : ∃ d', finrank K W = d' + 1 := ⟨finrank K W - 1, by omega⟩
  let f : E → Module.End K W := fun a => repEnd ρ a
  have hcomm : ∀ a b, Commute (f a) (f b) := fun a b => by
    change repEnd ρ a * repEnd ρ b = repEnd ρ b * repEnd ρ a
    rw [← map_mul, ← map_mul, hE a a.2 b b.2]
  have hfin : ∀ a, ∃ n, 0 < n ∧ f a ^ n = 1 := fun a =>
    ⟨r, hr, by change repEnd ρ a ^ r = 1; rw [← map_pow, hEr a a.2, map_one]⟩
  obtain ⟨b₀, c₀, hbc₀⟩ := exists_basis_forall_eigen f hcomm hfin
  let b := b₀.reindex (finCongr hd')
  let c : Fin (d' + 1) → E → K := fun k => c₀ ((finCongr hd').symm k)
  have hbc : ∀ k a, f a (b k) = c k a • b k := fun k a => by
    simp only [b, c, Basis.reindex_apply]
    exact hbc₀ _ a
  -- the eigenvalues are `r`-th roots of unity, and their product is `1`
  have hpowb : ∀ k a (m : ℕ), (f a ^ m) (b k) = c k a ^ m • b k := by
    intro k a m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, hbc, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hroot : ∀ k a, c k a ^ r = 1 := by
    intro k a
    have h1 := hpowb k a r
    have h2 : (f a ^ r) (b k) = b k := by
      change (repEnd ρ a ^ r) (b k) = b k
      rw [← map_pow, hEr a a.2, map_one, one_apply_eq_self]
    rw [h2] at h1
    have := smul_left_injective K (b.ne_zero k) (h1.symm.trans (one_smul K (b k)).symm)
    exact this
  have hprod : ∀ a, ∏ k, c k a = 1 := fun a => by
    rw [← det_eq_prod_of_basis_eigen b (f a) (fun k => c k a) (fun k => hbc k a)]
    exact hdet a a.2
  -- the injective map to `(r`-th roots of unity`)^(d - 1)`
  let R := Polynomial.nthRootsFinset r (1 : K)
  have hmemR : ∀ k a, c k a ∈ R := fun k a =>
    (Polynomial.mem_nthRootsFinset hr 1).mpr (hroot k a)
  let Φ : E → (Fin d' → R) := fun a i => ⟨c i.castSucc a, hmemR _ a⟩
  have hΦ : Function.Injective Φ := by
    intro a a' haa'
    have hinit : ∀ i : Fin d', c i.castSucc a = c i.castSucc a' := fun i =>
      congrArg Subtype.val (congrFun haa' i)
    have hlast : c (Fin.last d') a = c (Fin.last d') a' := by
      have h1 := hprod a
      have h2 := hprod a'
      rw [Fin.prod_univ_castSucc] at h1 h2
      simp only [hinit] at h1
      have hP : ∏ i : Fin d', c i.castSucc a' ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        exact zero_ne_one h2
      exact mul_left_cancel₀ hP (h1.trans h2.symm)
    have hall : ∀ k, c k a = c k a' := fun k => by
      induction k using Fin.lastCases with
      | last => exact hlast
      | cast i => exact hinit i
    have hf : f a = f a' := b.ext fun k => by rw [hbc, hbc, hall]
    apply Subtype.ext
    refine hinj a.2 a'.2 (LinearEquiv.ext fun w => ?_)
    have := LinearMap.congr_fun hf w
    rwa [repEnd_apply, repEnd_apply] at this
  have hR : R.card ≤ r := by
    calc R.card ≤ (Polynomial.nthRoots r (1 : K)).card := Multiset.toFinset_card_le _
      _ ≤ r := Polynomial.card_nthRoots r 1
  calc Nat.card E ≤ Nat.card (Fin d' → R) := Nat.card_le_card_of_injective Φ hΦ
    _ = R.card ^ d' := by rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe,
        Nat.card_fin]
    _ ≤ r ^ d' := Nat.pow_le_pow_left hR d'
    _ = r ^ (finrank K W - 1) := by rw [hd', Nat.add_sub_cancel]

/-- Every element of a perfect group acts with determinant `1` (`det ∘ ρ` is a homomorphism to an
abelian group). -/
theorem det_eq_one_of_isPerfect [Group.IsPerfect L] (ρ : L →* (W ≃ₗ[K] W)) (g : L) :
    LinearMap.det (ρ g : W →ₗ[K] W) = 1 := by
  have hker := Group.Abelianization.commutator_le_ker (LinearEquiv.det.comp ρ)
  rw [Group.IsPerfect.commutator_eq_top] at hker
  have h1 : (LinearEquiv.det.comp ρ) g = 1 := hker (Subgroup.mem_top g)
  rw [← LinearEquiv.coe_det]
  rw [MonoidHom.comp_apply] at h1
  rw [h1, Units.val_one]

/-- **The rank lemma** (toolkit T3). Let `L` be a perfect group acting faithfully on a
finite-dimensional space over an algebraically closed field of characteristic zero, and let
`E ≤ L` be an elementary abelian subgroup of order `r ^ k` (`r ≥ 2`, `a ^ r = 1` on `E`) with
`k > 0`. Then `k + 1 ≤ dim W`. -/
theorem add_one_le_finrank_of_elementary [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    [Group.IsPerfect L] (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) (E : Subgroup L)
    (hE : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) {r k : ℕ} (hr : 2 ≤ r) (hEr : ∀ a ∈ E, a ^ r = 1)
    (hcard : Nat.card E = r ^ k) (hk : 0 < k) : k + 1 ≤ finrank K W := by
  have h := natCard_le_pow_finrank_sub_one ρ (E : Set L) hE (by omega) hEr
    (fun a _ => det_eq_one_of_isPerfect ρ a) hρ.injOn
  rw [SetLike.coe_sort_coe, hcard] at h
  have h2 := (Nat.pow_le_pow_iff_right hr).mp h
  omega

end ShortestVectorLIP.Degree
