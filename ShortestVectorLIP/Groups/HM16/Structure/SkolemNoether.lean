import Mathlib

/-!
# Skolem–Noether for finite simple rings (M5, workstream WS1)

**Theorem.** Let `R` be a finite simple ring and `φ` a ring automorphism of `R` fixing the centre
pointwise. Then `φ` is inner: `φ x = u x u⁻¹` for a unit `u`.

This is the case needed in [Sup76, Lemma 20.3] ("any automorphism of a simple algebra that leaves
the elements of its center fixed is inner", van der Waerden), for the finite algebra spanned by
the normal subgroup `B` of a maximal solvable primitive group. Mathlib has no Skolem–Noether
theorem; the proof here uses only uniqueness of simple modules over simple Artinian rings, Schur's
lemma, Wedderburn's little theorem and the Jacobson density theorem:

* `W = R ⧸ I` for a maximal left ideal `I` is a simple, faithful `R`-module;
* `W` twisted by `φ` is again simple, hence isomorphic to `W`: this gives a `φ`-semilinear
  bijection `T : W → W`;
* `End_R W` is a finite division ring, hence commutative, so by density each of its elements is the
  action of a central element of `R`; therefore `T` and `T⁻¹` commute with `End_R W`, and by
  density they are the actions of elements `u`, `u'` of `R` with `u u' = u' u = 1` and
  `φ x u = u x`.

## Main results

* `TwistedModule`: a module with scalars twisted by a ring automorphism.
* `exists_unit_conj_eq_of_finite`: the theorem above.
-/

namespace ShortestVectorLIP.HM16

/-- `W` with scalar multiplication twisted by `φ`: `r • w := φ r • w`. -/
def TwistedModule {R : Type*} [Ring R] (_φ : R →+* R) (W : Type*) := W

namespace TwistedModule

variable {R : Type*} [Ring R] (φ : R →+* R) (W : Type*) [AddCommGroup W] [Module R W]

instance : AddCommGroup (TwistedModule φ W) := inferInstanceAs (AddCommGroup W)

instance : Module R (TwistedModule φ W) := Module.compHom W φ

/-- The identity, as an additive equivalence to the untwisted module. -/
def equiv : TwistedModule φ W ≃+ W := AddEquiv.refl W

theorem equiv_smul (r : R) (w : TwistedModule φ W) : equiv φ W (r • w) = φ r • equiv φ W w := rfl

theorem equiv_symm_smul (r : R) (w : W) :
    (equiv φ W).symm (φ r • w) = r • (equiv φ W).symm w := rfl

/-- Twisting by a surjective ring endomorphism does not change the submodules. -/
def submoduleOrderIso (hφ : Function.Surjective φ) :
    Submodule R W ≃o Submodule R (TwistedModule φ W) where
  toFun p :=
    { carrier := (p : Set W)
      add_mem' := p.add_mem
      zero_mem' := p.zero_mem
      smul_mem' := fun r _ hx => p.smul_mem (φ r) hx }
  invFun q :=
    { carrier := (q : Set (TwistedModule φ W))
      add_mem' := q.add_mem
      zero_mem' := q.zero_mem
      smul_mem' := fun r x hx => by
        obtain ⟨r', rfl⟩ := hφ r
        exact q.smul_mem r' hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem isSimpleModule (hφ : Function.Surjective φ) [IsSimpleModule R W] :
    IsSimpleModule R (TwistedModule φ W) :=
  { toIsSimpleOrder := (submoduleOrderIso φ W hφ).symm.isSimpleOrder }

end TwistedModule

/-- **Skolem–Noether for finite simple rings.** A ring automorphism of a finite simple ring fixing
the centre pointwise is inner. -/
theorem exists_unit_conj_eq_of_finite {R : Type*} [Ring R] [Finite R] [IsSimpleRing R]
    (φ : R ≃+* R) (hφ : ∀ z : R, (∀ x : R, z * x = x * z) → φ z = z) :
    ∃ u : Rˣ, ∀ x : R, φ x = u * x * ↑u⁻¹ := by
  have : Nontrivial R := IsSimpleRing.instNontrivial
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  -- the simple module `W = R ⧸ I`
  let W := R ⧸ I
  have hWs : IsSimpleModule R W := isSimpleModule_iff_isCoatom.mpr hI.out
  have hWfin : Finite W := Finite.of_surjective _ (Submodule.mkQ_surjective I)
  have hWnt : Nontrivial W := IsSimpleModule.nontrivial R W
  -- faithfulness
  have hfaith : ∀ r : R, (∀ w : W, r • w = 0) → r = 0 := by
    intro r hr
    have : Nontrivial (AddMonoid.End W) := by
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      exact ⟨⟨0, 1, fun h => hw (by simpa using (DFunLike.congr_fun h w).symm)⟩⟩
    have hinj := (Module.toAddMonoidEnd R W).injective
    refine hinj ?_
    rw [map_zero]
    ext w
    exact hr w
  have hfaith' : ∀ r s : R, (∀ w : W, r • w = s • w) → r = s := by
    intro r s h
    exact sub_eq_zero.mp (hfaith _ fun w => by rw [sub_smul, h w, sub_self])
  -- `End_R W` is commutative
  have hEfin : Finite (Module.End R W) :=
    Finite.of_injective (fun f : Module.End R W => (f : W → W)) DFunLike.coe_injective
  have hEcomm : ∀ d₁ d₂ : Module.End R W, d₁ * d₂ = d₂ * d₁ :=
    (Finite.isDomain_to_isField (Module.End R W)).mul_comm
  have hfinE : Module.Finite (Module.End R W) W := Module.Finite.of_finite
  have hdense := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := W)
  -- an additive map commuting with `End_R W` is the action of an element of `R`
  have hact : ∀ f : W →+ W, (∀ d : Module.End R W, ∀ w, f (d w) = d (f w)) →
      ∃ r : R, ∀ w, r • w = f w := by
    intro f hf
    let f' : Module.End (Module.End R W) W :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun d w => hf d w }
    obtain ⟨r, hr⟩ := hdense f'
    exact ⟨r, fun w => congrArg (fun g : Module.End (Module.End R W) W => g w) hr⟩
  -- every element of `End_R W` is the action of a central element of `R`
  have hcentral : ∀ d : Module.End R W, ∃ r : R, (∀ x : R, r * x = x * r) ∧ ∀ w, r • w = d w := by
    intro d
    obtain ⟨r, hr⟩ := hact d.toAddMonoidHom fun d' w => by
      change d (d' w) = d' (d w)
      rw [← mul_apply_eq_comp, hEcomm, mul_apply_eq_comp]
    have hr' : ∀ w, r • w = d w := hr
    refine ⟨r, fun x => hfaith' _ _ fun w => ?_, hr'⟩
    rw [mul_smul, mul_smul, hr', hr', d.map_smul]
  -- the `φ`-semilinear bijection
  have hWs' : IsSimpleModule R (TwistedModule (φ : R →+* R) W) :=
    TwistedModule.isSimpleModule (φ : R →+* R) W φ.surjective
  obtain ⟨T⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule R W
    (TwistedModule (φ : R →+* R) W)
  let E := TwistedModule.equiv (φ : R →+* R) W
  have hT : ∀ (x : R) (w : W), E (T (x • w)) = φ x • E (T w) := fun x w => by
    rw [T.map_smul, TwistedModule.equiv_smul]
    rfl
  have hTs : ∀ (x : R) (w : W), T.symm (E.symm (φ x • w)) = x • T.symm (E.symm w) := fun x w =>
    (congrArg T.symm (TwistedModule.equiv_symm_smul (φ : R →+* R) W x w)).trans
      (T.symm.map_smul x _)
  obtain ⟨u₀, hu₀⟩ := hact
    { toFun := fun w => E (T w)
      map_zero' := by simp
      map_add' := fun w w' => by simp } fun d w => by
    obtain ⟨r, hrc, hr⟩ := hcentral d
    change E (T (d w)) = d (E (T w))
    rw [← hr, ← hr, hT]
    exact congrArg (· • E (T w)) (hφ r hrc)
  obtain ⟨u₁, hu₁⟩ := hact
    { toFun := fun w => T.symm (E.symm w)
      map_zero' := by simp
      map_add' := fun w w' => by simp } fun d w => by
    obtain ⟨r, hrc, hr⟩ := hcentral d
    change T.symm (E.symm (d w)) = d (T.symm (E.symm w))
    rw [← hr, ← hr, ← hTs]
    exact congrArg (fun y => T.symm (E.symm (y • w))) (hφ r hrc).symm
  have hu₀' : ∀ w, u₀ • w = E (T w) := hu₀
  have hu₁' : ∀ w, u₁ • w = T.symm (E.symm w) := hu₁
  have h01 : u₀ * u₁ = 1 := hfaith' _ _ fun w => by
    rw [mul_smul, hu₁', hu₀', one_smul, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have h10 : u₁ * u₀ = 1 := hfaith' _ _ fun w => by
    rw [mul_smul, hu₀', hu₁', one_smul, AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨⟨u₀, u₁, h01, h10⟩, fun x => ?_⟩
  have hcomm : φ x * u₀ = u₀ * x := hfaith' _ _ fun w => by
    rw [mul_smul, mul_smul, hu₀', hu₀', hT]
  change φ x = u₀ * x * u₁
  rw [← hcomm, mul_assoc, h01, mul_one]

end ShortestVectorLIP.HM16
