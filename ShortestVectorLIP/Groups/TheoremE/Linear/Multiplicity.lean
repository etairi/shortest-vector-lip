import ShortestVectorLIP.Groups.TheoremE.Linear.Basic

/-!
# Theorem E: multiplicity spaces (M10, work package B, fact (P3))

For a subgroup `N ≤ GL(V)` and an irreducible `N`-subspace `W ≤ V`, the **multiplicity space**
`Hom_N(W, V)` (`multSpace N W`) consists of the linear maps `φ : W → V` with `φ(x w) = x φ(w)`
for `x ∈ N`. A group commuting with `N` acts on it by composition (`multAct`). Over an
algebraically closed field this gives fact (P3) of `docs/notes/M10-study.md`, §5.2: "for
`N ◁ G`, `V|_N ≅ W^{⊕e}` with `W` irreducible, and `C_G(N) ↪ End_N(V)^× ≅ GL_e(ℂ)`".

## Main results

* `finrank_mul_finrank_multSpace_le`: `dim W · dim Hom_N(W, V) ≤ dim V` when `N` is completely
  reducible (decompose `V = ⊕ Dᵢ` into irreducible `N`-subspaces; `Hom_N(W, V)` embeds into
  `⊕ Hom_N(W, Dᵢ)`, and each `Hom_N(W, Dᵢ)` has dimension at most one, and is zero unless
  `dim Dᵢ ≥ dim W`, by Schur's lemma);
* `finrank_mul_finrank_multSpace_eq`: equality when every irreducible `N`-subspace is
  `N`-isomorphic to `W` (`V` is `N`-homogeneous);
* `multAct_injective`: in the homogeneous case a group acting faithfully on `V` and commuting
  with `N` acts faithfully on `Hom_N(W, V)` (`V` is the sum of the images of the maps in it);
* (P3) `multSpace_of_isPrimitiveLin` and `exists_multiplicitySpace_of_isPrimitiveLin`: for a
  primitive `G ≤ GL(V)` and `N ◁ G`, with `N' = N` viewed in `GL(V)` and `W` an irreducible
  `N'`-subspace, `dim Hom_{N'}(W, V) · dim W = dim V` and `C_G(N)` acts faithfully on
  `Hom_{N'}(W, V)`.

Auxiliary: `finrank_eq_sum_of_iSupIndep` (`dim V = Σ dim Dᵢ` for an independent spanning
family), `exists_projections` (equivariant projections onto the summands of a decomposition),
`eq_zero_of_mem_multSpace`, `injective_of_mem_multSpace`, `exists_smul_eq_of_mem_multSpace`
(Schur's lemma for the multiplicity space).
-/

namespace ShortestVectorLIP.TheoremE

open Module HM16

/-! ## The multiplicity space and the action on it -/

section MultSpace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {N : Subgroup (V ≃ₗ[F] V)}
  {W : Submodule F V}

variable (N W) in
/-- **The multiplicity space** `Hom_N(W, V)`: the linear maps `φ : W → V` with
`φ(x w) = x φ(w)` for every `x ∈ N` and `w ∈ W` with `x w ∈ W` (for an `N`-invariant `W`, the
`N`-equivariant maps). -/
def multSpace : Submodule F (W →ₗ[F] V) where
  carrier := {φ | ∀ x ∈ N, ∀ w w' : W, (w' : V) = x w → φ w' = x (φ w)}
  add_mem' := by
    intro φ ψ hφ hψ x hx w w' h
    rw [LinearMap.add_apply, LinearMap.add_apply, hφ x hx w w' h, hψ x hx w w' h, map_add]
  zero_mem' := by
    intro x hx w w' h
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  smul_mem' := by
    intro c φ hφ x hx w w' h
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hφ x hx w w' h, map_smul]

theorem mem_multSpace {φ : W →ₗ[F] V} :
    φ ∈ multSpace N W ↔ ∀ x ∈ N, ∀ w w' : W, (w' : V) = x w → φ w' = x (φ w) :=
  Iff.rfl

/-- An `N`-equivariant endomorphism of `V`, restricted to `W`, lies in the multiplicity space. -/
theorem comp_subtype_mem_multSpace {f : Module.End F V} (hf : IsEquivariantEnd N f) :
    f ∘ₗ W.subtype ∈ multSpace N W := by
  refine mem_multSpace.mpr fun x hx w w' h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.subtype_apply, h]
  exact hf x hx w

/-- The multiplicity space is stable under composition with `N`-equivariant endomorphisms. -/
theorem comp_mem_multSpace {f : Module.End F V} (hf : IsEquivariantEnd N f) {φ : W →ₗ[F] V}
    (hφ : φ ∈ multSpace N W) : f ∘ₗ φ ∈ multSpace N W := by
  refine mem_multSpace.mpr fun x hx w w' h => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_multSpace.mp hφ x hx w w' h, hf x hx]

variable (W) in
/-- Composition with an `N`-equivariant endomorphism `f` of `V`, on the multiplicity space. -/
noncomputable def multSpaceCompLeft (f : Module.End F V) (hf : IsEquivariantEnd N f) :
    multSpace N W →ₗ[F] multSpace N W :=
  (LinearMap.llcomp F W V V f).restrict fun _ hφ => comp_mem_multSpace hf hφ

@[simp]
theorem multSpaceCompLeft_apply (f : Module.End F V) (hf : IsEquivariantEnd N f)
    (φ : multSpace N W) (w : W) :
    ((multSpaceCompLeft W f hf φ : multSpace N W) : W →ₗ[F] V) w = f ((φ : W →ₗ[F] V) w) :=
  rfl

theorem apply_apply_inv {C : Type*} [Group C] (σ : C →* (V ≃ₗ[F] V)) (c : C) (v : V) :
    σ c (σ c⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem apply_inv_apply {C : Type*} [Group C] (σ : C →* (V ≃ₗ[F] V)) (c : C) (v : V) :
    σ c⁻¹ (σ c v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
  rfl

variable (W) in
/-- **The action on the multiplicity space** of a group `C` acting on `V` through `σ` and
commuting with `N`: `c · φ = σ(c) ∘ φ`. -/
noncomputable def multAct {C : Type*} [Group C] (σ : C →* (V ≃ₗ[F] V))
    (hσ : ∀ c, ∀ x ∈ N, σ c * x = x * σ c) : C →* (multSpace N W ≃ₗ[F] multSpace N W) where
  toFun c := LinearEquiv.ofLinearMap
    (multSpaceCompLeft W (σ c : Module.End F V) (isEquivariantEnd_of_commute (hσ c)))
    (multSpaceCompLeft W (σ c⁻¹ : Module.End F V) (isEquivariantEnd_of_commute (hσ c⁻¹)))
    (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => apply_apply_inv σ c _))
    (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => apply_inv_apply σ c _))
  map_one' := LinearEquiv.ext fun φ => Subtype.ext (LinearMap.ext fun w => by
    change σ 1 _ = _
    rw [map_one]
    rfl)
  map_mul' c d := LinearEquiv.ext fun φ => Subtype.ext (LinearMap.ext fun w => by
    change σ (c * d) _ = _
    rw [map_mul]
    rfl)

theorem multAct_apply_apply {C : Type*} [Group C] (σ : C →* (V ≃ₗ[F] V))
    (hσ : ∀ c, ∀ x ∈ N, σ c * x = x * σ c) (c : C) (φ : multSpace N W) (w : W) :
    ((multAct W σ hσ c φ : multSpace N W) : W →ₗ[F] V) w = σ c ((φ : W →ₗ[F] V) w) :=
  rfl

/-- **Faithfulness on the multiplicity space**: if `N` is completely reducible and every
irreducible `N`-subspace is `N`-isomorphic to `W`, a group acting faithfully on `V` and commuting
with `N` acts faithfully on `Hom_N(W, V)`. -/
theorem multAct_injective [FiniteDimensional F V] (hcr : IsCompletelyReducibleLin N)
    (hhom : ∀ U, IsIrreducibleSubspace N U → IsNIso N W U) {C : Type*} [Group C]
    (σ : C →* (V ≃ₗ[F] V)) (hσ : ∀ c, ∀ x ∈ N, σ c * x = x * σ c)
    (hσi : Function.Injective σ) : Function.Injective (multAct W σ hσ) := by
  refine (injective_iff_map_eq_one _).mpr fun c hc => hσi ?_
  rw [map_one]
  obtain ⟨k, D, hD, -, hsup⟩ := hcr.exists_decomposition
  refine LinearEquiv.ext fun v => ?_
  have hv : v ∈ ⨆ j, D j := hsup ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => σ c v = (1 : V ≃ₗ[F] V) v) hv
    (fun j d hd => ?_) (by rw [map_zero, map_zero]) fun a b ha hb => by
      rw [map_add, map_add, ha, hb]
  obtain ⟨f, hf, hfW, -⟩ := hhom (D j) (hD j)
  rw [← hfW] at hd
  obtain ⟨w, hw, rfl⟩ := hd
  have h := congrArg (fun e : multSpace N W ≃ₗ[F] multSpace N W =>
    ((e ⟨f ∘ₗ W.subtype, comp_subtype_mem_multSpace hf⟩ : multSpace N W) : W →ₗ[F] V)
      ⟨w, hw⟩) hc
  exact h

end MultSpace

/-! ## Decompositions -/

section Decomposition

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {N : Subgroup (V ≃ₗ[F] V)}

/-- A supremum of `N`-invariant subspaces is `N`-invariant. -/
theorem isInvariantLin_iSup {ι : Sort*} {D : ι → Submodule F V}
    (hD : ∀ i, IsInvariantLin N (D i)) : IsInvariantLin N (⨆ i, D i) := by
  intro x hx v hv
  refine Submodule.iSup_induction _ (motive := fun v => x v ∈ ⨆ i, D i) hv
    (fun i v hv => Submodule.mem_iSup_of_mem i (hD i x hx v hv)) ?_ fun a b ha hb => ?_
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem ha hb

/-- `dim V = Σ dim Dᵢ` for an independent family of subspaces spanning `V`. -/
theorem finrank_eq_sum_of_iSupIndep [FiniteDimensional F V] {ι : Type*} [Fintype ι]
    {D : ι → Submodule F V} (hind : iSupIndep D) (hsup : ⨆ i, D i = ⊤) :
    finrank F V = ∑ i, finrank F (D i) := by
  classical
  have key : ∀ s : Finset ι, finrank F ↥(⨆ i ∈ s, D i) = ∑ i ∈ s, finrank F (D i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ i ∈ (∅ : Finset ι), D i) = ⊥ by simp, finrank_bot, Finset.sum_empty]
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
      have hdisj : Disjoint (D a) (⨆ i ∈ s, D i) :=
        hind.disjoint_biSup (y := (s : Set ι)) (by simpa using ha)
      rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero]
  have h := key Finset.univ
  rw [show (⨆ i ∈ (Finset.univ : Finset ι), D i) = ⨆ i, D i by simp, hsup, finrank_top] at h
  exact h

/-- `dim (Σ Sᵢ) ≤ Σ dim Sᵢ` for finitely many subspaces. -/
theorem finrank_iSup_le_sum {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    {ι : Type*} [Fintype ι] (S : ι → Submodule F M) :
    finrank F ↥(⨆ i, S i) ≤ ∑ i, finrank F (S i) := by
  classical
  have key : ∀ s : Finset ι, finrank F ↥(⨆ i ∈ s, S i) ≤ ∑ i ∈ s, finrank F (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ i ∈ (∅ : Finset ι), S i) = ⊥ by simp, finrank_bot]
      exact Nat.zero_le _
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
  have h := key Finset.univ
  rwa [show (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i, S i by simp] at h

/-- **Equivariant projections** onto the summands of a decomposition `V = ⊕ Dᵢ` into
`N`-invariant subspaces: `πᵢ` is `N`-equivariant with image in `Dᵢ`, it is the identity on `Dᵢ`
and zero on `Dⱼ` for `j ≠ i`, and `Σ πᵢ = 1`. -/
theorem exists_projections {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Submodule F V}
    (hD : ∀ i, IsInvariantLin N (D i)) (hind : iSupIndep D) (hsup : ⨆ i, D i = ⊤) :
    ∃ π : ι → Module.End F V, (∀ i, IsEquivariantEnd N (π i)) ∧ (∀ i v, π i v ∈ D i) ∧
      (∀ v, ∑ i, π i v = v) ∧ (∀ i j v, v ∈ D j → i ≠ j → π i v = 0) ∧
      (∀ i v, v ∈ D i → π i v = v) := by
  let C : ι → Submodule F V := fun i => ⨆ (j) (_ : j ≠ i), D j
  have hC : ∀ i, IsInvariantLin N (C i) := fun i =>
    isInvariantLin_iSup fun j => isInvariantLin_iSup fun _ => hD j
  have hc : ∀ i, IsCompl (D i) (C i) := fun i => by
    refine ⟨iSupIndep_def.mp hind i, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    rw [← hsup]
    refine iSup_le fun j => ?_
    by_cases hji : j = i
    · rw [hji]
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le j hji le_rfl)
  have hzero : ∀ i j v, v ∈ D j → i ≠ j → (D i).projection (C i) (hc i) v = 0 :=
    fun i j v hv hij => (Submodule.projection_apply_eq_zero_iff (hc i)).mpr
      (show v ∈ ⨆ (l) (_ : l ≠ i), D l from
        Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Ne.symm hij) hv))
  refine ⟨fun i => (D i).projection (C i) (hc i), fun i => isEquivariantEnd_projection (hD i)
    (hC i) (hc i), fun i v => Submodule.projection_apply_mem (hc i) v, fun v => ?_, hzero,
    fun i v hv => Submodule.projection_apply_of_mem_left (hc i) hv⟩
  have hv : v ∈ ⨆ j, D j := hsup ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => ∑ i, (D i).projection (C i) (hc i) v = v)
    hv (fun j d hd => ?_) (by simp) fun a b ha hb => ?_
  · rw [Finset.sum_eq_single j (fun i _ hij => hzero i j d hd hij)
      (fun h => absurd (Finset.mem_univ j) h)]
    exact Submodule.projection_apply_of_mem_left (hc j) hd
  · simp only [map_add, Finset.sum_add_distrib, ha, hb]

end Decomposition

/-! ## Dimension of the multiplicity space -/

section Dimension

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {N : Subgroup (V ≃ₗ[F] V)} {W : Submodule F V}

omit [FiniteDimensional F V] in
/-- **Schur's lemma, first part**: a map in the multiplicity space of an irreducible `W` that
vanishes at a nonzero vector is zero (its kernel is `N`-invariant). -/
theorem eq_zero_of_mem_multSpace (hW : IsIrreducibleSubspace N W) {φ : W →ₗ[F] V}
    (hφ : φ ∈ multSpace N W) {w₀ : W} (hw₀ : w₀ ≠ 0) (h0 : φ w₀ = 0) : φ = 0 := by
  set K : Submodule F V := (LinearMap.ker φ).map W.subtype
  have hKinv : IsInvariantLin N K := by
    intro x hx v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨⟨x w, hW.1 x hx w w.2⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker] at hw ⊢
    rw [mem_multSpace.mp hφ x hx w ⟨x w, hW.1 x hx w w.2⟩ rfl, hw, map_zero]
  rcases hW.2.2 K hKinv (Submodule.map_subtype_le _ _) with h | h
  · exfalso
    have hmem : (w₀ : V) ∈ K := Submodule.mem_map.mpr ⟨w₀, LinearMap.mem_ker.mpr h0, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hw₀ (Subtype.ext hmem)
  · refine LinearMap.ext fun w => ?_
    have hmem : (w : V) ∈ K := by
      rw [h]
      exact w.2
    obtain ⟨w', hw', hww'⟩ := Submodule.mem_map.mp hmem
    have : w' = w := Subtype.ext hww'
    rw [LinearMap.zero_apply, ← this]
    exact LinearMap.mem_ker.mp hw'

omit [FiniteDimensional F V] in
/-- A nonzero map in the multiplicity space of an irreducible `W` is injective. -/
theorem injective_of_mem_multSpace (hW : IsIrreducibleSubspace N W) {φ : W →ₗ[F] V}
    (hφ : φ ∈ multSpace N W) (hne : φ ≠ 0) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).mpr fun w hw => ?_
  by_contra hw0
  exact hne (eq_zero_of_mem_multSpace hW hφ hw0 hw)

/-- **Schur's lemma for the multiplicity space** (algebraically closed field): two maps in the
multiplicity space of an irreducible `W` with values in an irreducible `N`-subspace `D`, the
first nonzero, are proportional. -/
theorem exists_smul_eq_of_mem_multSpace [IsAlgClosed F] (hW : IsIrreducibleSubspace N W)
    {D : Submodule F V} (hD : IsIrreducibleSubspace N D) {φ ψ : W →ₗ[F] V}
    (hφ : φ ∈ multSpace N W) (hψ : ψ ∈ multSpace N W) (hφD : ∀ w, φ w ∈ D)
    (hψD : ∀ w, ψ w ∈ D) (hne : φ ≠ 0) : ∃ c : F, c • φ = ψ := by
  have hinj := injective_of_mem_multSpace hW hφ hne
  have hrange : LinearMap.range φ = D := by
    have hinv : IsInvariantLin N (LinearMap.range φ) := by
      rintro x hx _ ⟨w, rfl⟩
      exact ⟨⟨x w, hW.1 x hx w w.2⟩, mem_multSpace.mp hφ x hx w _ rfl⟩
    have hle : LinearMap.range φ ≤ D := by
      rintro _ ⟨w, rfl⟩
      exact hφD w
    rcases hD.2.2 _ hinv hle with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hne
    · exact h
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.2.1
  let e : W ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  let ψ' : W →ₗ[F] LinearMap.range φ :=
    ψ.codRestrict (LinearMap.range φ) fun w => by
      rw [hrange]
      exact hψD w
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((e.symm : LinearMap.range φ →ₗ[F] W) ∘ₗ ψ')
  obtain ⟨w₀, hw₀⟩ := hc.exists_hasEigenvector
  have h1 : ψ w₀ = c • φ w₀ := by
    have h2 : ψ' w₀ = c • e w₀ := by
      have h3 := congrArg e hw₀.apply_eq_smul
      rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        map_smul] at h3
    have h4 := congrArg Subtype.val h2
    rwa [LinearMap.codRestrict_apply, Submodule.coe_smul, LinearEquiv.ofInjective_apply] at h4
  refine ⟨c, (sub_eq_zero.mp ?_).symm⟩
  exact eq_zero_of_mem_multSpace hW (sub_mem hψ (Submodule.smul_mem _ c hφ)) hw₀.2 (by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, h1, sub_self])

/-- **One summand**: a subspace `S` of the multiplicity space of an irreducible `W`, all of whose
maps take values in an irreducible `N`-subspace `D`, has `dim S · dim W ≤ dim D` (`dim S ≤ 1` by
Schur's lemma, and `dim W ≤ dim D` if `S ≠ 0`). -/
theorem finrank_mul_finrank_le_of_forall_mem [IsAlgClosed F] (hW : IsIrreducibleSubspace N W)
    {D : Submodule F V} (hD : IsIrreducibleSubspace N D) (S : Submodule F (multSpace N W))
    (hS : ∀ φ ∈ S, ∀ w, ((φ : multSpace N W) : W →ₗ[F] V) w ∈ D) :
    finrank F S * finrank F W ≤ finrank F D := by
  by_cases hS0 : S = ⊥
  · rw [hS0, finrank_bot, zero_mul]
    exact Nat.zero_le _
  obtain ⟨φ, hφS, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  have hφ0' : (φ : W →ₗ[F] V) ≠ 0 := fun h0 => hφ0 (Subtype.ext h0)
  have hinj := injective_of_mem_multSpace hW φ.2 hφ0'
  have h1 : finrank F S ≤ 1 := by
    refine finrank_le_one ⟨φ, hφS⟩ fun ψ => ?_
    obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_multSpace hW hD φ.2 (ψ : multSpace N W).2
      (hS φ hφS) (hS ψ ψ.2) hφ0'
    exact ⟨c, Subtype.ext (Subtype.ext hc)⟩
  have h2 : finrank F W ≤ finrank F D :=
    LinearMap.finrank_le_finrank_of_injective (f := (φ : W →ₗ[F] V).codRestrict D (hS φ hφS))
      fun a b hab => hinj (congrArg Subtype.val hab)
  calc finrank F S * finrank F W ≤ 1 * finrank F D := Nat.mul_le_mul h1 h2
    _ = finrank F D := one_mul _

/-- **(P3), dimension bound**: if `N` is completely reducible and `W` is an irreducible
`N`-subspace, then `dim W · dim Hom_N(W, V) ≤ dim V` (algebraically closed field). -/
theorem finrank_mul_finrank_multSpace_le [IsAlgClosed F] (hcr : IsCompletelyReducibleLin N)
    (hW : IsIrreducibleSubspace N W) :
    finrank F W * finrank F (multSpace N W) ≤ finrank F V := by
  classical
  obtain ⟨k, D, hD, hind, hsup⟩ := hcr.exists_decomposition
  obtain ⟨π, hπe, hπD, hπsum, -, -⟩ := exists_projections (fun i => (hD i).1) hind hsup
  let P : Fin k → (multSpace N W →ₗ[F] multSpace N W) := fun i =>
    multSpaceCompLeft W (π i) (hπe i)
  have htop : (⊤ : Submodule F (multSpace N W)) ≤ ⨆ i, LinearMap.range (P i) := by
    intro φ _
    have hφ : φ = ∑ i, P i φ := by
      refine Subtype.ext (LinearMap.ext fun w => ?_)
      rw [Submodule.coe_sum, LinearMap.sum_apply]
      exact (hπsum _).symm
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)
  have hle : finrank F (multSpace N W) ≤ ∑ i, finrank F (LinearMap.range (P i)) :=
    calc finrank F (multSpace N W) = finrank F ↥(⊤ : Submodule F (multSpace N W)) := by
          rw [finrank_top]
      _ ≤ finrank F ↥(⨆ i, LinearMap.range (P i)) := Submodule.finrank_mono htop
      _ ≤ _ := finrank_iSup_le_sum _
  calc finrank F W * finrank F (multSpace N W)
      ≤ finrank F W * ∑ i, finrank F (LinearMap.range (P i)) := Nat.mul_le_mul_left _ hle
    _ = ∑ i, finrank F (LinearMap.range (P i)) * finrank F W := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ ∑ i, finrank F (D i) := Finset.sum_le_sum fun i _ =>
        finrank_mul_finrank_le_of_forall_mem hW (hD i) _ (by
          rintro _ ⟨φ, rfl⟩ w
          exact hπD i _)
    _ = finrank F V := (finrank_eq_sum_of_iSupIndep hind hsup).symm

/-- **(P3), homogeneous case**: if `N` is completely reducible and every irreducible
`N`-subspace is `N`-isomorphic to `W`, then `dim W · dim Hom_N(W, V) = dim V` (`V ≅ W^{⊕e}`,
`e = dim Hom_N(W, V)`). -/
theorem finrank_mul_finrank_multSpace_eq [IsAlgClosed F] (hcr : IsCompletelyReducibleLin N)
    (hW : IsIrreducibleSubspace N W) (hhom : ∀ U, IsIrreducibleSubspace N U → IsNIso N W U) :
    finrank F W * finrank F (multSpace N W) = finrank F V := by
  refine le_antisymm (finrank_mul_finrank_multSpace_le hcr hW) ?_
  obtain ⟨k, D, hD, hind, hsup⟩ := hcr.exists_decomposition
  have hθ : ∀ i, ∃ θ : W →ₗ[F] V, θ ∈ multSpace N W ∧ Function.Injective θ ∧
      LinearMap.range θ = D i := by
    intro i
    obtain ⟨f, hf, hfW, hfi⟩ := hhom (D i) (hD i)
    refine ⟨f ∘ₗ W.subtype, comp_subtype_mem_multSpace hf, fun a b hab => ?_, ?_⟩
    · have hab' : f ((a : V) - b) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hab
      exact Subtype.ext (sub_eq_zero.mp (hfi _ (W.sub_mem a.2 b.2) hab'))
    · rw [LinearMap.range_comp, Submodule.range_subtype, hfW]
  choose θ hθE hθi hθr using hθ
  have hdim : ∀ i, finrank F (D i) = finrank F W := fun i => by
    rw [← hθr i, LinearMap.finrank_range_of_inj (hθi i)]
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.2.1
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let Θ : Fin k → multSpace N W := fun i => ⟨θ i, hθE i⟩
  let ev : multSpace N W →ₗ[F] V :=
    { toFun := fun φ => (φ : W →ₗ[F] V) w₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hli : LinearIndependent F Θ := by
    refine LinearIndependent.of_comp ev (hind.linearIndependent _ (fun i => ?_) fun i => ?_)
    · change θ i w₀ ∈ D i
      rw [← hθr i]
      exact LinearMap.mem_range_self _ _
    · change θ i w₀ ≠ 0
      intro h0
      exact hw₀ (hθi i (h0.trans (map_zero (θ i)).symm))
  have hk : k ≤ finrank F (multSpace N W) := by
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  calc finrank F V = ∑ i, finrank F (D i) := finrank_eq_sum_of_iSupIndep hind hsup
    _ = k * finrank F W := by simp [hdim]
    _ ≤ finrank F (multSpace N W) * finrank F W := Nat.mul_le_mul_right _ hk
    _ = finrank F W * finrank F (multSpace N W) := mul_comm _ _

end Dimension

/-! ## (P3) for primitive groups -/

section Primitive

variable {F : Type*} [Field F] {V : Type} [AddCommGroup V] [Module F V]
  {G : Subgroup (V ≃ₗ[F] V)}

/-- A normal subgroup of `G`, viewed in `GL(V)`, is normalized by `G`. -/
theorem conj_mem_map_subtype_of_normal (N : Subgroup G) [N.Normal] :
    ∀ g ∈ G, ∀ x ∈ N.map G.subtype, g * x * g⁻¹ ∈ N.map G.subtype := by
  rintro g hg _ ⟨x, hx, rfl⟩
  exact ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹, (inferInstance : N.Normal).conj_mem x hx ⟨g, hg⟩, rfl⟩

/-- The centralizer `C_G(N)` acting on `V` commutes with `N` (viewed in `GL(V)`). -/
theorem centralizer_subtype_commute (N : Subgroup G) (c : Subgroup.centralizer (N : Set G)) :
    ∀ x ∈ N.map G.subtype,
      (G.subtype.comp (Subgroup.centralizer (N : Set G)).subtype) c * x =
        x * (G.subtype.comp (Subgroup.centralizer (N : Set G)).subtype) c := by
  rintro _ ⟨x, hx, rfl⟩
  have h := (Subgroup.mem_centralizer_iff.mp c.2 x hx).symm
  exact congrArg Subtype.val h

variable [IsAlgClosed F] [FiniteDimensional F V]

/-- **(P3)** for a primitive group `G ≤ GL(V)` over an algebraically closed field and `N ◁ G`
(`N' = N` viewed in `GL(V)`): for an irreducible `N'`-subspace `W`, `V|_{N'} ≅ W^{⊕e}` with
`e = dim Hom_{N'}(W, V)`, that is `e · dim W = dim V`, and `C_G(N)` acts faithfully on
`Hom_{N'}(W, V)`, so `C_G(N) ↪ GL_e`. -/
theorem multSpace_of_isPrimitiveLin (hprim : IsPrimitiveLin G) (N : Subgroup G) [N.Normal]
    {W : Submodule F V} (hW : IsIrreducibleSubspace (N.map G.subtype) W) :
    finrank F (multSpace (N.map G.subtype) W) * finrank F W = finrank F V ∧
      Function.Injective (multAct W (G.subtype.comp (Subgroup.centralizer (N : Set G)).subtype)
        (centralizer_subtype_commute N)) := by
  have hnorm := conj_mem_map_subtype_of_normal N
  have hcr := isCompletelyReducibleLin_of_normal hprim.1 hnorm
  have hhom : ∀ U, IsIrreducibleSubspace (N.map G.subtype) U → IsNIso (N.map G.subtype) W U :=
    fun U hU => isNIso_of_isPrimitiveLin_anyField hprim hnorm hW hU
  refine ⟨?_, multAct_injective hcr hhom _ _
    (G.subtype_injective.comp (Subgroup.centralizer (N : Set G)).subtype_injective)⟩
  rw [mul_comm]
  exact finrank_mul_finrank_multSpace_eq hcr hW hhom

/-- **(P3), existential form**: for a primitive `G ≤ GL(V)` over an algebraically closed field
(for example `ℂ`) and `N ◁ G`, there are a nonzero `N`-invariant subspace `W` (an irreducible
constituent of `V|_N`) and a space `U` of dimension `e` with `e · dim W = dim V` on which
`C_G(N)` acts faithfully. -/
theorem exists_multiplicitySpace_of_isPrimitiveLin (hprim : IsPrimitiveLin G) (N : Subgroup G)
    [N.Normal] :
    ∃ (W : Submodule F V) (e : ℕ), W ≠ ⊥ ∧ (∀ x ∈ N, ∀ w ∈ W, (x : V ≃ₗ[F] V) w ∈ W) ∧
      e * finrank F W = finrank F V ∧
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module F U) (_ : FiniteDimensional F U),
        finrank F U = e ∧
          ∃ ρ : Subgroup.centralizer (N : Set G) →* (U ≃ₗ[F] U), Function.Injective ρ := by
  have : Nontrivial V := hprim.1.1
  obtain ⟨W, hW, -⟩ := exists_isIrreducibleSubspace_le (G := N.map G.subtype)
    (isInvariantLin_top _) (top_ne_bot (α := Submodule F V))
  obtain ⟨hdim, hinj⟩ := multSpace_of_isPrimitiveLin hprim N hW
  exact ⟨W, _, hW.2.1, fun x hx w hw => hW.1 _ ⟨x, hx, rfl⟩ w hw, hdim,
    multSpace (N.map G.subtype) W, inferInstance, inferInstance, inferInstance, rfl, _, hinj⟩

end Primitive

end ShortestVectorLIP.TheoremE
