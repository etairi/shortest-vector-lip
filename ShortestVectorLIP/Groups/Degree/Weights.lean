import Mathlib

/-!
# Degree bounds from weights: the weight-orbit lemma (M10 data plan, toolkit T1)

Classification-free linear algebra for lower bounds on the dimension of a representation
`ρ : L →* (W ≃ₗ[K] W)` of a group `L` (`docs/notes/M10-data-plan.md`, §2, item T1). A *weight* of
a set `U ⊆ L` on `W` is a function `χ : L → K` together with a common eigenvector `v ≠ 0`:
`ρ u v = χ u • v` for all `u ∈ U`. Only the values of `χ` on `U` matter.

## Main results

* `linearIndependent_of_forall_eigen`: common eigenvectors of an arbitrary family of
  endomorphisms (commuting or not) with pairwise distinct eigenvalue functions are linearly
  independent.
* `isSemisimple_of_pow_eq_one`: an endomorphism of finite order is semisimple in characteristic
  zero.
* `iSup_iInf_eigenspace_eq_top`, `exists_basis_forall_eigen`: a commuting family of endomorphisms
  of finite order of a finite-dimensional space over an algebraically closed field of
  characteristic zero is simultaneously diagonalizable.
* `exists_eigen_ne_one`, `exists_weight_ne_one`: **a nontrivial element has a weight different
  from `1`**: if `U` consists of pairwise commuting elements of finite order and `ρ u₀ ≠ 1` for
  some `u₀ ∈ U`, then `U` has a weight `χ` on `W` with `χ u₀ ≠ 1`.
* `card_le_finrank_of_conj_weight` (and `card_le_finrank_of_conj_weight_finset`): **the
  weight-orbit lemma**. If `χ` is a weight of `U` on `W` and the elements `s i` satisfy
  `(s i)⁻¹ U (s i) ⊆ U` and give pairwise distinct conjugate weights `u ↦ χ ((s i)⁻¹ * u * s i)`
  on `U`, then the number of the `s i` is at most `dim W`. (The vector `ρ (s i) v` is a common
  eigenvector of `U` with the conjugate weight.) No commutativity of `U` is needed here.
* `weight_mul`, `weight_one`, `weight_inv_mul`, `weight_ne_zero`: a weight is multiplicative
  where defined.

## References

* `docs/notes/M10-data-plan.md`, §2 (T1); the pattern of the proof is that of Landazuri–Seitz,
  as in AxiomMath/CFSG `CFSG.RankThree.PartTwo.KFacts.LandazuriSeitzProof`.
-/

namespace ShortestVectorLIP.Degree

open Module

/-! ## Linear algebra -/

section Linear

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **Common eigenvectors with distinct eigenvalue functions are linearly independent.** Let
`f : A → End(W)` be any family of endomorphisms (commuting or not) and let `w i ≠ 0` satisfy
`f a (w i) = χ i a • w i` with `χ` injective. Then the `w i` are linearly independent. -/
theorem linearIndependent_of_forall_eigen {A ι : Type*} (f : A → Module.End K W) (w : ι → W)
    (χ : ι → A → K) (hχ : Function.Injective χ) (hw0 : ∀ i, w i ≠ 0)
    (hw : ∀ i a, f a (w i) = χ i a • w i) : LinearIndependent K w := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro g _ i hi; exact absurd hi (Finset.notMem_empty i)
  | insert a s has ih =>
    intro g hg
    have hs : ∀ k ∈ s, g k = 0 := by
      intro k hk
      have hka : k ≠ a := fun h => has (h ▸ hk)
      obtain ⟨x, hx⟩ : ∃ x, χ k x ≠ χ a x := by
        by_contra h
        push Not at h
        exact hka (hχ (funext h))
      have h1 : ∑ j ∈ insert a s, (g j * (χ j x - χ a x)) • w j = 0 := by
        have e : ∀ j, (g j * (χ j x - χ a x)) • w j =
            f x (g j • w j) - χ a x • (g j • w j) := by
          intro j
          rw [map_smul, hw, smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
        simp only [e]
        rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, hg, map_zero, smul_zero,
          sub_zero]
      rw [Finset.sum_insert has, sub_self, mul_zero, zero_smul, zero_add] at h1
      have h2 := ih (fun j => g j * (χ j x - χ a x)) h1 k hk
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hx)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert has, Finset.sum_eq_zero (fun k hk => by rw [hs k hk, zero_smul]),
        add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right (hw0 _)
    · exact hs i hi

/-- A finite linearly independent family has at most `dim W` members. -/
theorem natCard_le_finrank_of_linearIndependent [FiniteDimensional K W] {ι : Type*} [Finite ι]
    {w : ι → W} (h : LinearIndependent K w) : Nat.card ι ≤ finrank K W := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact h.fintype_card_le_finrank

/-- **Finite order implies semisimple in characteristic zero**: `f ^ n = 1` with `n > 0`. -/
theorem isSemisimple_of_pow_eq_one [CharZero K] {f : Module.End K W} {n : ℕ} (hn : 0 < n)
    (hf : f ^ n = 1) : f.IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ n - Polynomial.C 1) ?_ ?_
  · exact (Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn.ne')
      one_ne_zero).squarefree
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, hf, sub_self]

/-- For an endomorphism of finite order (characteristic zero), the maximal generalized
eigenspaces are the eigenspaces. -/
theorem maxGenEigenspace_eq_eigenspace_of_pow_eq_one [CharZero K] {f : Module.End K W} {n : ℕ}
    (hn : 0 < n) (hf : f ^ n = 1) (μ : K) : f.maxGenEigenspace μ = f.eigenspace μ :=
  (isSemisimple_of_pow_eq_one hn hf).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ

variable [FiniteDimensional K W]

/-- **Simultaneous diagonalization**: for a commuting family of endomorphisms of finite order of a
finite-dimensional space over an algebraically closed field of characteristic zero, the
simultaneous eigenspaces span the space. -/
theorem iSup_iInf_eigenspace_eq_top [IsAlgClosed K] [CharZero K] {ι : Type*}
    (f : ι → Module.End K W) (hcomm : ∀ i j, Commute (f i) (f j))
    (hfin : ∀ i, ∃ n, 0 < n ∧ f i ^ n = 1) :
    ⨆ χ : ι → K, ⨅ i, (f i).eigenspace (χ i) = ⊤ := by
  have hss : ∀ i μ, (f i).maxGenEigenspace μ = (f i).eigenspace μ := fun i μ => by
    obtain ⟨n, hn, hfn⟩ := hfin i
    exact maxGenEigenspace_eq_eigenspace_of_pow_eq_one hn hfn μ
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f (fun i j _ => hcomm i j) (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
  simpa only [hss] using h

/-- **A basis of common eigenvectors**: a commuting family of endomorphisms of finite order of a
finite-dimensional space over an algebraically closed field of characteristic zero has a basis
`b` of common eigenvectors, `f i (b k) = c k i • b k`. -/
theorem exists_basis_forall_eigen [IsAlgClosed K] [CharZero K] {ι : Type*}
    (f : ι → Module.End K W) (hcomm : ∀ i j, Commute (f i) (f j))
    (hfin : ∀ i, ∃ n, 0 < n ∧ f i ^ n = 1) :
    ∃ (b : Basis (Fin (finrank K W)) K W) (c : Fin (finrank K W) → ι → K),
      ∀ k i, f i (b k) = c k i • b k := by
  classical
  have hss : ∀ i μ, (f i).maxGenEigenspace μ = (f i).eigenspace μ := fun i μ => by
    obtain ⟨n, hn, hfn⟩ := hfin i
    exact maxGenEigenspace_eq_eigenspace_of_pow_eq_one hn hfn μ
  set E : (ι → K) → Submodule K W := fun χ => ⨅ i, (f i).eigenspace (χ i) with hE
  have hind : iSupIndep E := by
    have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
    simpa only [hss] using h
  have htop : iSup E = ⊤ := iSup_iInf_eigenspace_eq_top f hcomm hfin
  have hint : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let v : ∀ χ, Basis (Fin (finrank K (E χ))) K (E χ) := fun χ => Module.finBasis K (E χ)
  let b₀ := hint.collectedBasis v
  let e := b₀.indexEquiv (Module.finBasis K W)
  refine ⟨b₀.reindex e, fun k => (e.symm k).1, fun k i => ?_⟩
  rw [Basis.reindex_apply]
  have hmem := hint.collectedBasis_mem v (e.symm k)
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hmem i)

/-- **A nontrivial member of a commuting family of finite order has an eigenvalue `≠ 1` at a
common eigenvector.** -/
theorem exists_eigen_ne_one [IsAlgClosed K] [CharZero K] {ι : Type*}
    (f : ι → Module.End K W) (hcomm : ∀ i j, Commute (f i) (f j))
    (hfin : ∀ i, ∃ n, 0 < n ∧ f i ^ n = 1) {i₀ : ι} (hi₀ : f i₀ ≠ 1) :
    ∃ (v : W) (c : ι → K), v ≠ 0 ∧ (∀ i, f i v = c i • v) ∧ c i₀ ≠ 1 := by
  obtain ⟨b, c, hbc⟩ := exists_basis_forall_eigen f hcomm hfin
  by_contra hcon
  push Not at hcon
  apply hi₀
  refine b.ext fun k => ?_
  rw [hbc, hcon (b k) (c k) (b.ne_zero k) (hbc k), one_smul, one_apply_eq_self]

/-- **Independent subspaces**: the dimensions of finitely many independent subspaces add up to
at most `dim W`. -/
theorem sum_finrank_le_of_iSupIndep {ι : Type*} {p : ι → Submodule K W} (hp : iSupIndep p)
    (s : Finset ι) : ∑ j ∈ s, finrank K (p j) ≤ finrank K W := by
  classical
  suffices h : ∀ s : Finset ι, finrank K ↥(⨆ j ∈ s, p j) = ∑ j ∈ s, finrank K (p j) by
    rw [← h s]
    exact Submodule.finrank_le _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, ← ih, Finset.iSup_insert]
    have hd : Disjoint (p a) (⨆ j ∈ s, p j) := by
      have := hp.disjoint_biSup (y := (s : Set ι)) (x := a) (by simpa using has)
      simpa using this
    have := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ j ∈ s, p j)
    rw [hd.eq_bot, finrank_bot, add_zero] at this
    exact this

end Linear

/-! ## Weights of a group acting linearly -/

section Group

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]

/-- The product of linear automorphisms acts as the composition. -/
theorem rep_apply_apply (ρ : L →* (W ≃ₗ[K] W)) (g h : L) (w : W) :
    ρ g (ρ h w) = ρ (g * h) w := by
  rw [map_mul]
  rfl

/-- The endomorphisms `ρ g` of a representation, as a monoid homomorphism to `End(W)`. -/
def repEnd (ρ : L →* (W ≃ₗ[K] W)) : L →* Module.End K W :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ

theorem repEnd_apply (ρ : L →* (W ≃ₗ[K] W)) (g : L) (w : W) : repEnd ρ g w = ρ g w :=
  rfl

/-- An element of finite order acts by an endomorphism of finite order. -/
theorem exists_repEnd_pow_eq_one (ρ : L →* (W ≃ₗ[K] W)) {g : L} (hg : IsOfFinOrder g) :
    ∃ n, 0 < n ∧ repEnd ρ g ^ n = 1 := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  exact ⟨n, hn, by rw [← map_pow, hgn, map_one]⟩

theorem repEnd_ne_one (ρ : L →* (W ≃ₗ[K] W)) {g : L} (hg : ρ g ≠ 1) : repEnd ρ g ≠ 1 := by
  intro h
  apply hg
  refine LinearEquiv.ext fun w => ?_
  have := LinearMap.congr_fun h w
  rwa [repEnd_apply] at this

/-- A weight is multiplicative where it is defined. -/
theorem weight_mul (ρ : L →* (W ≃ₗ[K] W)) {χ : L → K} {v : W} (hv0 : v ≠ 0) {a b : L}
    (ha : ρ a v = χ a • v) (hb : ρ b v = χ b • v) (hab : ρ (a * b) v = χ (a * b) • v) :
    χ (a * b) = χ a * χ b := by
  apply smul_left_injective K hv0
  change χ (a * b) • v = (χ a * χ b) • v
  rw [← hab, ← rep_apply_apply, hb, map_smul, ha, smul_smul, mul_comm]

theorem weight_one (ρ : L →* (W ≃ₗ[K] W)) {χ : L → K} {v : W} (hv0 : v ≠ 0)
    (h1 : ρ 1 v = χ 1 • v) : χ 1 = 1 := by
  apply smul_left_injective K hv0
  change χ 1 • v = (1 : K) • v
  rw [← h1, map_one, one_smul]
  rfl

theorem weight_ne_zero (ρ : L →* (W ≃ₗ[K] W)) {χ : L → K} {v : W} (hv0 : v ≠ 0) {a : L}
    (ha : ρ a v = χ a • v) : χ a ≠ 0 := by
  intro h0
  rw [h0, zero_smul, LinearEquiv.map_eq_zero_iff] at ha
  exact hv0 ha

theorem weight_inv_mul (ρ : L →* (W ≃ₗ[K] W)) {χ : L → K} {v : W} (hv0 : v ≠ 0) {a : L}
    (ha : ρ a v = χ a • v) (hai : ρ a⁻¹ v = χ a⁻¹ • v) (h1 : ρ 1 v = χ 1 • v) :
    χ a⁻¹ * χ a = 1 := by
  rw [← weight_mul ρ hv0 hai ha (by rw [inv_mul_cancel]; exact h1), inv_mul_cancel,
    weight_one ρ hv0 h1]

/-- **Conjugate weights**: if `v` is a common eigenvector of `U` with weight `χ`, and
`s⁻¹ u s ∈ U` for `u ∈ U`, then `ρ s v` is a common eigenvector of `U` with the weight
`u ↦ χ (s⁻¹ * u * s)`. -/
theorem rep_apply_conj_eigen (ρ : L →* (W ≃ₗ[K] W)) {U : Set L} {χ : L → K} {v : W}
    (hv : ∀ u ∈ U, ρ u v = χ u • v) {s u : L} (hsu : s⁻¹ * u * s ∈ U) :
    ρ u (ρ s v) = χ (s⁻¹ * u * s) • ρ s v := by
  rw [rep_apply_apply, show u * s = s * (s⁻¹ * u * s) by group, ← rep_apply_apply,
    hv _ hsu, map_smul]

/-- **A nontrivial element has a weight different from `1`.** Let `U ⊆ L` consist of pairwise
commuting elements of finite order, acting on a finite-dimensional space over an algebraically
closed field of characteristic zero (for example `ℂ`). If `ρ u₀ ≠ 1` for some `u₀ ∈ U`, then there
are `χ` and `v ≠ 0` with `ρ u v = χ u • v` for all `u ∈ U`, and `χ u₀ ≠ 1`. -/
theorem exists_weight_ne_one [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    (ρ : L →* (W ≃ₗ[K] W)) {U : Set L} (hU : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (hfin : ∀ u ∈ U, IsOfFinOrder u) {u₀ : L} (hu₀ : u₀ ∈ U) (hne : ρ u₀ ≠ 1) :
    ∃ (χ : L → K) (v : W), v ≠ 0 ∧ (∀ u ∈ U, ρ u v = χ u • v) ∧ χ u₀ ≠ 1 := by
  classical
  let f : U → Module.End K W := fun u => repEnd ρ u
  have hcomm : ∀ i j, Commute (f i) (f j) := fun i j => by
    change repEnd ρ i * repEnd ρ j = repEnd ρ j * repEnd ρ i
    rw [← map_mul, ← map_mul, hU i i.2 j j.2]
  obtain ⟨v, c, hv0, hv, hc⟩ := exists_eigen_ne_one f hcomm
    (fun u => exists_repEnd_pow_eq_one ρ (hfin u u.2)) (i₀ := ⟨u₀, hu₀⟩) (repEnd_ne_one ρ hne)
  refine ⟨fun g => if h : g ∈ U then c ⟨g, h⟩ else 1, v, hv0, fun u hu => ?_, ?_⟩
  · show ρ u v = (if h : u ∈ U then c ⟨u, h⟩ else 1) • v
    rw [dite_eq_left hu]
    exact hv ⟨u, hu⟩
  · show (if h : u₀ ∈ U then c ⟨u₀, h⟩ else 1) ≠ 1
    rwa [dite_eq_left hu₀]

/-- **The weight-orbit lemma** (toolkit T1). Let `χ` be a weight of `U ⊆ L` on `W`, with common
eigenvector `v ≠ 0`. Let `s : ι → L` (`ι` finite) satisfy `(s i)⁻¹ * u * s i ∈ U` for `u ∈ U`,
and suppose the conjugate weights `u ↦ χ ((s i)⁻¹ * u * s i)` are pairwise distinct on `U`. Then
`|ι| ≤ dim W`. -/
theorem card_le_finrank_of_conj_weight [FiniteDimensional K W] (ρ : L →* (W ≃ₗ[K] W))
    {U : Set L} {χ : L → K} {v : W} (hv0 : v ≠ 0) (hv : ∀ u ∈ U, ρ u v = χ u • v)
    {ι : Type*} [Finite ι] (s : ι → L) (hs : ∀ i, ∀ u ∈ U, (s i)⁻¹ * u * s i ∈ U)
    (hinj : ∀ i j, (∀ u ∈ U, χ ((s i)⁻¹ * u * s i) = χ ((s j)⁻¹ * u * s j)) → i = j) :
    Nat.card ι ≤ finrank K W := by
  refine natCard_le_finrank_of_linearIndependent
    (linearIndependent_of_forall_eigen (fun u : U => repEnd ρ u) (fun i => ρ (s i) v)
      (fun i u => χ ((s i)⁻¹ * u * s i)) ?_ ?_ ?_)
  · intro i j hij
    exact hinj i j fun u hu => congrFun hij ⟨u, hu⟩
  · intro i h0
    exact hv0 ((LinearEquiv.map_eq_zero_iff (ρ (s i))).mp h0)
  · intro i u
    exact rep_apply_conj_eigen ρ hv (hs i u u.2)

/-- **The weight-orbit lemma, finset form**: if the elements of `S` satisfy `s⁻¹ U s ⊆ U` and
give pairwise distinct conjugate weights, then `|S| ≤ dim W`. -/
theorem card_le_finrank_of_conj_weight_finset [FiniteDimensional K W] (ρ : L →* (W ≃ₗ[K] W))
    {U : Set L} {χ : L → K} {v : W} (hv0 : v ≠ 0) (hv : ∀ u ∈ U, ρ u v = χ u • v)
    (S : Finset L) (hS : ∀ s ∈ S, ∀ u ∈ U, s⁻¹ * u * s ∈ U)
    (hinj : ∀ s ∈ S, ∀ s' ∈ S, (∀ u ∈ U, χ (s⁻¹ * u * s) = χ (s'⁻¹ * u * s')) → s = s') :
    S.card ≤ finrank K W := by
  have h := card_le_finrank_of_conj_weight ρ hv0 hv (ι := S) (fun s => s)
    (fun s u hu => hS s s.2 u hu) (fun s s' h => Subtype.ext (hinj s s.2 s' s'.2 h))
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h

end Group

end ShortestVectorLIP.Degree
