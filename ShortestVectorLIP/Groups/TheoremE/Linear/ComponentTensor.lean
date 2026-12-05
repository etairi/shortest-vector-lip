import Mathlib
import ShortestVectorLIP.Groups.HM16.Defs

/-!
# Theorem E, components case: dimensions of commuting constituents

For the case "primitive, `F(G) = Z(G) < G`" of Theorem E (`docs/notes/M10-study.md`, §5.2) we
need `e ∏ dᵢ ≤ n`, where `dᵢ` is the dimension of the irreducible constituent of the component
`Lᵢ` on `V` and `e` that of `C_G(E)`. The study derives it by iterating the multiplicity-space
decomposition `V ≅ W₁ ⊗ Hom_{L₁}(W₁, V)`. This file proves the inequality in the following
general form, over any algebraically closed field `F`, in the language of invariant subspaces of
`Groups/HM16/Defs.lean`:

* `prod_le_finrank_of_commute`: if `H₁, …, H_m ≤ GL(U)` commute elementwise pairwise
  (`xy = yx` for `x ∈ Hᵢ`, `y ∈ Hⱼ`, `i ≠ j`), `U ≠ 0` is finite-dimensional, and every
  irreducible `Hᵢ`-subspace of `U` has dimension `dᵢ`, then `∏ dᵢ ≤ dim U`.

No finiteness of the groups is needed. The proof is by induction on `m`:

* `exists_eq_smul_of_isIrreducibleSubspace` (**Schur's lemma** over an algebraically closed
  field): an `H`-equivariant endomorphism of an irreducible `H`-subspace is a scalar.
* `multSpace H S hS = Hom_H(S, U)`, the multiplicity space of an irreducible `H`-subspace `S`.
  `injective_sumMap`: for linearly independent `φ₁, …, φ_k ∈ Hom_H(S, U)` the map
  `S^k → U`, `(sᵢ) ↦ Σ φᵢ(sᵢ)` is injective (otherwise Schur writes one `φᵢ` as a combination of
  the others), so `dim S · dim Hom_H(S, U) ≤ dim U` (`finrank_mul_finrank_multSpace_le`).
* `multAct`: a subgroup `H'` commuting with `H` acts on `Hom_H(S, U)` by post-composition;
  evaluation at a nonzero `s ∈ S` embeds `Hom_H(S, U)` into `U`, `H'`-equivariantly, so the
  irreducible subspaces of `Hom_H(S, U)` for (the image of) `H'` are isomorphic to irreducible
  `H'`-subspaces of `U` (`isIrreducibleSubspace_map_evalMap`, `finrank_map_evalMap`).

`mul_prod_le_finrank_of_commute` is the form used in the components case: a subgroup `C`
commuting with all of the `Hᵢ`, with irreducible subspaces of dimension `e`, gives
`e ∏ dᵢ ≤ dim U`.
-/

namespace ShortestVectorLIP.TheoremE.ComponentCase

open Module HM16

universe u v

/-- A submodule maps to `⊥` under an injective linear map iff it is `⊥`. -/
private theorem map_eq_bot_iff_of_injective' {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f)
    {p : Submodule R M} : p.map f = ⊥ ↔ p = ⊥ := by
  rw [← Submodule.map_bot f]
  exact (Submodule.map_injective_of_injective hf).eq_iff

section Schur

variable {F : Type v} [Field F] {U : Type u} [AddCommGroup U] [Module F U]

/-- **Schur's lemma over an algebraically closed field.** An `H`-equivariant endomorphism `f` of
an irreducible `H`-subspace `S` of a finite-dimensional space is a scalar: an eigenspace of `f`
is a nonzero `H`-invariant subspace of `S`, hence all of `S`. -/
theorem exists_eq_smul_of_isIrreducibleSubspace [IsAlgClosed F] [FiniteDimensional F U]
    {H : Subgroup (U ≃ₗ[F] U)} {S : Submodule F U} (hS : IsIrreducibleSubspace H S)
    (f : S →ₗ[F] S)
    (hf : ∀ (h : H) (s : S), f (restrictHom H S hS.1 h s) = restrictHom H S hS.1 h (f s)) :
    ∃ c : F, ∀ s, f s = c • s := by
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS.2.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  have hinv : IsInvariantLin H ((Module.End.eigenspace f c).map S.subtype) := by
    rintro h hh _ ⟨x, hx, rfl⟩
    have hx' : f x = c • x := Module.End.mem_eigenspace_iff.1 hx
    refine ⟨restrictHom H S hS.1 ⟨h, hh⟩ x, ?_, by simp⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hf, hx', map_smul]
  rcases hS.2.2 _ hinv (Submodule.map_subtype_le S _) with h0 | h1
  · exact absurd ((map_eq_bot_iff_of_injective' S.injective_subtype).1 h0)
      (Module.End.hasEigenvalue_iff.1 hc)
  · refine ⟨c, fun s => ?_⟩
    have hs : (s : U) ∈ (Module.End.eigenspace f c).map S.subtype := by
      rw [h1]
      exact s.2
    obtain ⟨x, hx, hxs⟩ := hs
    rw [show x = s from Subtype.ext hxs] at hx
    exact Module.End.mem_eigenspace_iff.1 hx

end Schur

section Mult

variable {F : Type v} [Field F] {U : Type u} [AddCommGroup U] [Module F U]

/-- **The multiplicity space** `Hom_H(S, U)` of an `H`-invariant subspace `S`: the linear maps
`S → U` commuting with `H`. -/
def multSpace (H : Subgroup (U ≃ₗ[F] U)) (S : Submodule F U) (hS : IsInvariantLin H S) :
    Submodule F (S →ₗ[F] U) where
  carrier := {φ | ∀ (h : H) (s : S), φ (restrictHom H S hS h s) = (h : U ≃ₗ[F] U) (φ s)}
  add_mem' {φ ψ} hφ hψ h s := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hφ h s, hψ h s, map_add]
  zero_mem' h s := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  smul_mem' c φ hφ h s := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hφ h s, map_smul]

variable {H : Subgroup (U ≃ₗ[F] U)} {S : Submodule F U}

/-- Membership in `Hom_H(S, U)`: `φ (h s) = h (φ s)` for `h ∈ H`, `s ∈ S`. -/
theorem mem_multSpace {hS : IsInvariantLin H S} {φ : S →ₗ[F] U} :
    φ ∈ multSpace H S hS ↔
      ∀ (h : H) (s : S), φ (restrictHom H S hS h s) = (h : U ≃ₗ[F] U) (φ s) :=
  Iff.rfl

/-- The inclusion `S → U` lies in the multiplicity space. -/
theorem subtype_mem_multSpace (hS : IsInvariantLin H S) : S.subtype ∈ multSpace H S hS :=
  fun h s => by simp

/-- **A nonzero `H`-map from an irreducible `S` is injective**: its kernel is an invariant
subspace of `S`. -/
theorem eq_zero_of_apply_eq_zero (hS : IsIrreducibleSubspace H S) {φ : S →ₗ[F] U}
    (hφ : φ ∈ multSpace H S hS.1) {s : S} (hs : s ≠ 0) (h0 : φ s = 0) : φ = 0 := by
  have hinv : IsInvariantLin H ((LinearMap.ker φ).map S.subtype) := by
    rintro h hh _ ⟨x, hx, rfl⟩
    have hx' : φ x = 0 := hx
    refine ⟨restrictHom H S hS.1 ⟨h, hh⟩ x, ?_, by simp⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hx', map_zero]
  rcases hS.2.2 _ hinv (Submodule.map_subtype_le S _) with h1 | h1
  · rw [map_eq_bot_iff_of_injective' S.injective_subtype] at h1
    have : s ∈ LinearMap.ker φ := h0
    rw [h1, Submodule.mem_bot] at this
    exact absurd this hs
  · ext x
    have hx : (x : U) ∈ (LinearMap.ker φ).map S.subtype := by
      rw [h1]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    rw [show y = x from Subtype.ext hyx] at hy
    exact hy

/-- The evaluation of `S^k → U`, `(sᵢ) ↦ Σ φᵢ(sᵢ)`. -/
def sumMap (S : Submodule F U) {k : ℕ} (φ : Fin k → (S →ₗ[F] U)) : (Fin k → S) →ₗ[F] U :=
  ∑ i, (φ i).comp (LinearMap.proj i)

/-- `sumMap S φ x = Σ φᵢ (xᵢ)`. -/
theorem sumMap_apply (S : Submodule F U) {k : ℕ} (φ : Fin k → (S →ₗ[F] U)) (x : Fin k → S) :
    sumMap S φ x = ∑ i, φ i (x i) := by
  simp [sumMap]

/-- `sumMap` is equivariant for the componentwise action. -/
theorem sumMap_restrictHom (hS : IsInvariantLin H S) {k : ℕ} {φ : Fin k → (S →ₗ[F] U)}
    (hφ : ∀ i, φ i ∈ multSpace H S hS) (h : H) (x : Fin k → S) :
    sumMap S φ (fun i => restrictHom H S hS h (x i)) = (h : U ≃ₗ[F] U) (sumMap S φ x) := by
  rw [sumMap_apply, sumMap_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => hφ i h (x i)

variable [IsAlgClosed F] [FiniteDimensional F U]

/-- **Linearly independent `H`-maps from an irreducible `S` have independent images**: the map
`S^k → U`, `(sᵢ) ↦ Σ φᵢ(sᵢ)`, is injective. If `φ₀(S)` meets the image of the others, it lies in
it (irreducibility), and Schur's lemma writes `φ₀` as a linear combination of the others. -/
theorem injective_sumMap (hS : IsIrreducibleSubspace H S) :
    ∀ {k : ℕ} (φ : Fin k → (S →ₗ[F] U)), (∀ i, φ i ∈ multSpace H S hS.1) →
      LinearIndependent F φ → Function.Injective (sumMap S φ)
  | 0, φ, _, _ => fun x y _ => funext fun i => i.elim0
  | k + 1, φ, hφ, hli => by
    rw [linearIndependent_finSucc] at hli
    obtain ⟨hli', hnot⟩ := hli
    have hφ' : ∀ i, Fin.tail φ i ∈ multSpace H S hS.1 := fun i => hφ i.succ
    have ih := injective_sumMap hS (Fin.tail φ) hφ' hli'
    have hsplit : ∀ x : Fin (k + 1) → S,
        sumMap S φ x = φ 0 (x 0) + sumMap S (Fin.tail φ) (Fin.tail x) := by
      intro x
      rw [sumMap_apply, sumMap_apply, Fin.sum_univ_succ]
      rfl
    set Y := LinearMap.range (sumMap S (Fin.tail φ)) with hYdef
    set X : Submodule F S := Y.comap (φ 0) with hXdef
    have hXinv : IsInvariantLin H (X.map S.subtype) := by
      rintro h hh _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := hx
      refine ⟨restrictHom H S hS.1 ⟨h, hh⟩ x, ?_, by simp⟩
      refine ⟨fun i => restrictHom H S hS.1 ⟨h, hh⟩ (y i), ?_⟩
      rw [sumMap_restrictHom hS.1 hφ', hy, hφ 0]
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hsplit] at hx
    rw [Submodule.mem_bot]
    rcases hS.2.2 _ hXinv (Submodule.map_subtype_le S _) with h0 | h1
    · -- `φ₀(S)` meets the image of the others trivially
      rw [map_eq_bot_iff_of_injective' S.injective_subtype] at h0
      have hx0 : x 0 ∈ X := by
        refine ⟨-Fin.tail x, ?_⟩
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left hx).symm
      rw [h0, Submodule.mem_bot] at hx0
      have htail : Fin.tail x = 0 := by
        apply ih
        rw [map_zero]
        rw [hx0, map_zero, zero_add] at hx
        exact hx
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hx0
      · exact congrFun htail j
    · -- `φ₀(S)` lies in the image of the others: `φ₀` is a combination of them
      exfalso
      apply hnot
      have hmem : ∀ s : S, φ 0 s ∈ Y := fun s => by
        have : (s : U) ∈ X.map S.subtype := by
          rw [h1]
          exact s.2
        obtain ⟨y, hy, hys⟩ := this
        rw [show y = s from Subtype.ext hys] at hy
        exact hy
      let e : (Fin k → S) ≃ₗ[F] Y := LinearEquiv.ofInjective _ ih
      let ψ : S →ₗ[F] (Fin k → S) :=
        (e.symm : Y →ₗ[F] (Fin k → S)).comp ((φ 0).codRestrict Y hmem)
      have hψ : ∀ s, sumMap S (Fin.tail φ) (ψ s) = φ 0 s := by
        intro s
        have := congrArg Subtype.val (e.apply_symm_apply ⟨φ 0 s, hmem s⟩)
        exact this
      have hψeq : ∀ (h : H) (s : S),
          ψ (restrictHom H S hS.1 h s) = fun i => restrictHom H S hS.1 h (ψ s i) := by
        intro h s
        apply ih
        rw [hψ, sumMap_restrictHom hS.1 hφ', hψ, hφ 0]
      have hc : ∀ i, ∃ c : F, ∀ s, (LinearMap.proj i ∘ₗ ψ) s = c • s := by
        intro i
        refine exists_eq_smul_of_isIrreducibleSubspace hS _ fun h s => ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
          Function.eval]
        rw [hψeq]
      choose c hc using hc
      have hφ0 : φ 0 = ∑ i, c i • Fin.tail φ i := by
        ext s
        rw [← hψ s, sumMap_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hc i s
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
          Function.eval] at this
        rw [this, map_smul, LinearMap.smul_apply]
      rw [hφ0]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **`dim S · dim Hom_H(S, U) ≤ dim U`** for an irreducible `H`-subspace `S`. -/
theorem finrank_mul_finrank_multSpace_le (hS : IsIrreducibleSubspace H S) :
    finrank F S * finrank F (multSpace H S hS.1) ≤ finrank F U := by
  set k := finrank F (multSpace H S hS.1)
  let b := Module.finBasis F (multSpace H S hS.1)
  let φ : Fin k → (S →ₗ[F] U) := fun i => (b i : S →ₗ[F] U)
  have hli : LinearIndependent F φ :=
    b.linearIndependent.map' (multSpace H S hS.1).subtype (Submodule.ker_subtype _)
  have hinj := injective_sumMap hS φ (fun i => (b i).2) hli
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  rw [mul_comm]
  exact hle

end Mult

section Act

variable {F : Type v} [Field F] {U : Type u} [AddCommGroup U] [Module F U]
  {H : Subgroup (U ≃ₗ[F] U)} {S : Submodule F U}

/-- Post-composition with an element `y` commuting with `H`, on `Hom_H(S, U)`. -/
def multActLin (hS : IsInvariantLin H S) (y : U ≃ₗ[F] U) (hy : ∀ x ∈ H, x * y = y * x) :
    multSpace H S hS →ₗ[F] multSpace H S hS where
  toFun φ := ⟨(y : U →ₗ[F] U) ∘ₗ (φ : S →ₗ[F] U), fun h s => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [φ.2 h s]
    exact (DFunLike.congr_fun (hy h h.2) ((φ : S →ₗ[F] U) s)).symm⟩
  map_add' φ ψ := by
    ext s
    simp
  map_smul' c φ := by
    ext s
    simp

/-- `multActLin` is post-composition with `y`. -/
theorem multActLin_apply (hS : IsInvariantLin H S) (y : U ≃ₗ[F] U)
    (hy : ∀ x ∈ H, x * y = y * x) (φ : multSpace H S hS) (s : S) :
    (multActLin hS y hy φ : S →ₗ[F] U) s = y ((φ : S →ₗ[F] U) s) :=
  rfl

/-- **A subgroup `H'` commuting with `H` acts on `Hom_H(S, U)`** by post-composition. -/
def multAct (hS : IsInvariantLin H S) (H' : Subgroup (U ≃ₗ[F] U))
    (hcomm : ∀ x ∈ H, ∀ y ∈ H', x * y = y * x) :
    H' →* (multSpace H S hS ≃ₗ[F] multSpace H S hS) where
  toFun y := LinearEquiv.ofLinearMap (multActLin hS y fun x hx => hcomm x hx y y.2)
    (multActLin hS (y⁻¹ : H') fun x hx => hcomm x hx _ (y⁻¹).2)
    (by
      ext φ s
      change (y : U ≃ₗ[F] U) (((y⁻¹ : H') : U ≃ₗ[F] U) _) = _
      rw [InvMemClass.coe_inv]
      exact (y : U ≃ₗ[F] U).apply_symm_apply _)
    (by
      ext φ s
      change (((y⁻¹ : H') : U ≃ₗ[F] U)) ((y : U ≃ₗ[F] U) _) = _
      rw [InvMemClass.coe_inv]
      exact (y : U ≃ₗ[F] U).symm_apply_apply _)
  map_one' := by
    ext φ s
    rfl
  map_mul' y z := by
    ext φ s
    rfl

/-- `multAct` is post-composition with `y`. -/
theorem multAct_apply (hS : IsInvariantLin H S) (H' : Subgroup (U ≃ₗ[F] U))
    (hcomm : ∀ x ∈ H, ∀ y ∈ H', x * y = y * x) (y : H') (φ : multSpace H S hS) (s : S) :
    (multAct hS H' hcomm y φ : S →ₗ[F] U) s = (y : U ≃ₗ[F] U) ((φ : S →ₗ[F] U) s) :=
  rfl

/-- Evaluation at `s`, `Hom_H(S, U) → U`. -/
def evalMap (hS : IsInvariantLin H S) (s : S) : multSpace H S hS →ₗ[F] U :=
  LinearMap.applyₗ s ∘ₗ (multSpace H S hS).subtype

/-- `evalMap hS s φ = φ s`. -/
theorem evalMap_apply (hS : IsInvariantLin H S) (s : S) (φ : multSpace H S hS) :
    evalMap hS s φ = (φ : S →ₗ[F] U) s :=
  rfl

/-- Evaluation at a nonzero vector of an irreducible `S` is injective on `Hom_H(S, U)`. -/
theorem evalMap_injective (hS : IsIrreducibleSubspace H S) {s : S} (hs : s ≠ 0) :
    Function.Injective (evalMap hS.1 s) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  exact Subtype.ext (eq_zero_of_apply_eq_zero hS φ.2 hs hφ)

/-- **Irreducible subspaces of `Hom_H(S, U)` embed into `U`.** If `T` is irreducible for the
image of `H'` in `GL(Hom_H(S, U))`, its image under evaluation at `s ≠ 0` is an irreducible
`H'`-subspace of `U`. -/
theorem isIrreducibleSubspace_map_evalMap (hS : IsIrreducibleSubspace H S)
    {H' : Subgroup (U ≃ₗ[F] U)} (hcomm : ∀ x ∈ H, ∀ y ∈ H', x * y = y * x) {s : S} (hs : s ≠ 0)
    {T : Submodule F (multSpace H S hS.1)}
    (hT : IsIrreducibleSubspace (multAct hS.1 H' hcomm).range T) :
    IsIrreducibleSubspace H' (T.map (evalMap hS.1 s)) := by
  have hinj := evalMap_injective hS hs
  refine ⟨?_, ?_, fun Y hY hYT => ?_⟩
  · rintro y hy _ ⟨φ, hφ, rfl⟩
    exact ⟨multAct hS.1 H' hcomm ⟨y, hy⟩ φ, hT.1 _ ⟨⟨y, hy⟩, rfl⟩ φ hφ, rfl⟩
  · rw [Ne, map_eq_bot_iff_of_injective' hinj]
    exact hT.2.1
  · have hY' : IsInvariantLin (multAct hS.1 H' hcomm).range (Y.comap (evalMap hS.1 s) ⊓ T) := by
      rintro _ ⟨y, rfl⟩ φ ⟨hφY, hφT⟩
      refine ⟨?_, hT.1 _ ⟨y, rfl⟩ φ hφT⟩
      change evalMap hS.1 s (multAct hS.1 H' hcomm y φ) ∈ Y
      rw [evalMap_apply, multAct_apply]
      exact hY y y.2 _ hφY
    rcases hT.2.2 _ hY' inf_le_right with h0 | h1
    · refine Or.inl (eq_bot_iff.2 fun u hu => ?_)
      obtain ⟨φ, hφT, rfl⟩ := hYT hu
      have : φ ∈ Y.comap (evalMap hS.1 s) ⊓ T := ⟨hu, hφT⟩
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero, Submodule.mem_bot]
    · refine Or.inr (le_antisymm hYT ?_)
      rintro _ ⟨φ, hφT, rfl⟩
      have : φ ∈ Y.comap (evalMap hS.1 s) ⊓ T := by
        rw [h1]
        exact hφT
      exact this.1

/-- Evaluation preserves the dimension of a subspace of `Hom_H(S, U)`. -/
theorem finrank_map_evalMap (hS : IsIrreducibleSubspace H S) {s : S} (hs : s ≠ 0)
    (T : Submodule F (multSpace H S hS.1)) :
    finrank F (T.map (evalMap hS.1 s)) = finrank F T :=
  (Submodule.equivMapOfInjective _ (evalMap_injective hS hs) T).finrank_eq.symm

end Act

section Product

variable {F : Type v} [Field F] [IsAlgClosed F]

/-- **The product of the dimensions of commuting constituents is at most the dimension.** Let
`H₁, …, H_m ≤ GL(U)` commute elementwise pairwise, `U ≠ 0` finite-dimensional over an
algebraically closed field, and suppose every irreducible `Hᵢ`-subspace of `U` has dimension
`dᵢ`. Then `∏ dᵢ ≤ dim U`. (Induction on `m`: pass to the multiplicity space of an irreducible
`H₁`-subspace, on which `H₂, …, H_m` act.) -/
theorem prod_le_finrank_of_commute (m : ℕ) :
    ∀ (U : Type u) [AddCommGroup U] [Module F U] [FiniteDimensional F U] [Nontrivial U]
      (H : Fin m → Subgroup (U ≃ₗ[F] U)) (d : Fin m → ℕ),
      (∀ i j, i ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, x * y = y * x) →
      (∀ i (W : Submodule F U), IsIrreducibleSubspace (H i) W → finrank F W = d i) →
      ∏ i, d i ≤ finrank F U := by
  induction m with
  | zero =>
    intro U _ _ _ _ H d _ _
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact Module.finrank_pos
  | succ m ih =>
    intro U _ _ _ _ H d hcomm hdim
    obtain ⟨S, hS, -⟩ := exists_isIrreducibleSubspace_le (isInvariantLin_top (H 0))
      (top_ne_bot (α := Submodule F U))
    have hc0 : ∀ j : Fin m, ∀ x ∈ H 0, ∀ y ∈ H j.succ, x * y = y * x := fun j =>
      hcomm 0 j.succ (Fin.succ_ne_zero j).symm
    let H' : Fin m → Subgroup (multSpace (H 0) S hS.1 ≃ₗ[F] multSpace (H 0) S hS.1) :=
      fun j => (multAct hS.1 (H j.succ) (hc0 j)).range
    have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS.2.1
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    have : Nontrivial (multSpace (H 0) S hS.1) := by
      refine ⟨⟨⟨S.subtype, subtype_mem_multSpace hS.1⟩, 0, fun h => hs ?_⟩⟩
      have := congrArg (fun φ : multSpace (H 0) S hS.1 => (φ : S →ₗ[F] U) s) h
      exact Subtype.ext this
    have hcomm' : ∀ i j, i ≠ j → ∀ x ∈ H' i, ∀ y ∈ H' j, x * y = y * x := by
      rintro i j hij _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      ext φ t
      change (x : U ≃ₗ[F] U) ((y : U ≃ₗ[F] U) _) = (y : U ≃ₗ[F] U) ((x : U ≃ₗ[F] U) _)
      exact DFunLike.congr_fun (hcomm i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
        x x.2 y y.2) _
    have hdim' : ∀ j (W : Submodule F (multSpace (H 0) S hS.1)),
        IsIrreducibleSubspace (H' j) W → finrank F W = d j.succ := by
      intro j W hW
      rw [← finrank_map_evalMap hS hs W]
      exact hdim j.succ _ (isIrreducibleSubspace_map_evalMap hS (hc0 j) hs hW)
    have hle := ih (multSpace (H 0) S hS.1) H' (fun j => d j.succ) hcomm' hdim'
    rw [Fin.prod_univ_succ, ← hdim 0 S hS]
    calc finrank F S * ∏ j : Fin m, d j.succ
        ≤ finrank F S * finrank F (multSpace (H 0) S hS.1) := Nat.mul_le_mul_left _ hle
      _ ≤ finrank F U := finrank_mul_finrank_multSpace_le hS

/-- **The form used in the components case**: a subgroup `C` commuting with each of the pairwise
commuting `H₁, …, H_t`, whose irreducible subspaces all have dimension `e`, gives
`e ∏ dᵢ ≤ dim U`. -/
theorem mul_prod_le_finrank_of_commute {U : Type u} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [Nontrivial U] {t : ℕ} (C : Subgroup (U ≃ₗ[F] U))
    (H : Fin t → Subgroup (U ≃ₗ[F] U)) (e : ℕ) (d : Fin t → ℕ)
    (hHH : ∀ i j, i ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, x * y = y * x)
    (hCH : ∀ i, ∀ x ∈ C, ∀ y ∈ H i, x * y = y * x)
    (hC : ∀ W : Submodule F U, IsIrreducibleSubspace C W → finrank F W = e)
    (hH : ∀ i (W : Submodule F U), IsIrreducibleSubspace (H i) W → finrank F W = d i) :
    e * ∏ i, d i ≤ finrank F U := by
  have key := prod_le_finrank_of_commute (F := F) (t + 1) U (Fin.cons C H) (Fin.cons e d)
    (by
      intro i j hij
      refine Fin.cases (fun hij => ?_) (fun i' hij => ?_) i hij <;>
        refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j hij
      · exact absurd rfl hij
      · intro x hx y hy
        exact hCH j' x hx y hy
      · intro x hx y hy
        exact (hCH i' y hy x hx).symm
      · intro x hx y hy
        exact hHH i' j' (fun h => hij (by rw [h])) x hx y hy)
    (by
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact hC
      · exact hH i')
  rwa [Fin.prod_univ_succ, Fin.cons_zero] at key

end Product

end ShortestVectorLIP.TheoremE.ComponentCase
