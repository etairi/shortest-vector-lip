import ShortestVectorLIP.Groups.HM16.Defs

/-!
# Double centralizers and Schur's lemma for linear groups (M5, workstream WS1)

Over a finite field `F`, for a finite-dimensional `V`:

* `mem_of_commute_centralizer`: (Jacobson density) if `V` has no invariant subspaces under a
  subalgebra `R₀ ⊆ End V` other than `0`, `V`, then every endomorphism commuting with the
  centralizer of `R₀` lies in `R₀`;
* `isField_centralizer_endSet`: (Schur, Wedderburn) the centralizer `Σ = End_G V` of an
  irreducible linear group `G` is a field;
* `mem_adjoin_endSet_of_commute`: for irreducible `G`, an endomorphism commuting with `Σ` lies in
  the `F`-span of `G` ([Sup76, Thm 14.7]: `[G] = End_Σ V`);
* `exists_natCard_centralizer`: if a subalgebra `L ⊆ End V` is a field, then `|V| = |L|^m` and the
  centralizer of `L` (the `L`-linear maps) has `|V|^m` elements.

These are the ingredients of the dimension count of [Sup76, Thm 20.1] (`C` is absolutely
irreducible over `K`).
-/

namespace ShortestVectorLIP.HM16

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The linear group `G` as a set of endomorphisms. -/
def endSet (G : Subgroup (V ≃ₗ[F] V)) : Set (Module.End F V) :=
  (fun g : V ≃ₗ[F] V => (g : Module.End F V)) '' (G : Set (V ≃ₗ[F] V))

theorem mem_endSet {G : Subgroup (V ≃ₗ[F] V)} {x : Module.End F V} :
    x ∈ endSet G ↔ ∃ g ∈ G, (g : Module.End F V) = x := Iff.rfl

/-- **Double centralizer for irreducible subalgebras** (Jacobson density). -/
theorem mem_of_commute_centralizer [Finite F] [FiniteDimensional F V] [Nontrivial V]
    (R₀ : Subalgebra F (Module.End F V))
    (hirr : ∀ W : Submodule F V, (∀ x ∈ R₀, ∀ v ∈ W, x v ∈ W) → W = ⊥ ∨ W = ⊤)
    {f : Module.End F V}
    (hf : ∀ y : Module.End F V, (∀ x ∈ R₀, x * y = y * x) → f * y = y * f) : f ∈ R₀ := by
  have hVfin : Finite V := Module.finite_of_finite F
  have hsimple : IsSimpleModule R₀ V := by
    refine { toIsSimpleOrder := ⟨fun p => ?_⟩ }
    rcases hirr (p.restrictScalars F) (fun x hx v hv => p.smul_mem ⟨x, hx⟩ hv) with h | h
    · exact Or.inl (Submodule.restrictScalars_injective F _ _
        (h.trans (Submodule.restrictScalars_bot F R₀ V).symm))
    · exact Or.inr (Submodule.restrictScalars_injective F _ _
        (h.trans (Submodule.restrictScalars_top F R₀ V).symm))
  have hfinE : Module.Finite (Module.End R₀ V) V := Module.Finite.of_finite
  let f' : Module.End (Module.End R₀ V) V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun d v => by
        let y : Module.End F V := d.restrictScalars F
        have hy : ∀ x ∈ R₀, x * y = y * x := fun x hx => LinearMap.ext fun w =>
          (d.map_smul ⟨x, hx⟩ w).symm
        exact LinearMap.congr_fun (hf y hy) v }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R₀) (M := V) f'
  have : (r : Module.End F V) = f :=
    LinearMap.ext fun v => congrArg (fun g : Module.End (Module.End R₀ V) V => g v) hr
  rw [← this]
  exact r.2

/-- **Schur.** The centralizer of an irreducible linear group over a finite field is a field. -/
theorem isField_centralizer_endSet [Finite F] [FiniteDimensional F V]
    {G : Subgroup (V ≃ₗ[F] V)} (hG : IsIrreducibleLin G) :
    IsField (Subalgebra.centralizer F (endSet G)) := by
  have hV : Nontrivial V := hG.1
  have hfinE : Finite (Module.End F V) := Module.finite_of_finite F
  set Sg := Subalgebra.centralizer F (endSet G)
  have hnzd : NoZeroDivisors Sg := by
    refine ⟨fun {y z} hyz => ?_⟩
    by_cases hy : y = 0
    · exact Or.inl hy
    right
    have hker : IsInvariantLin G (LinearMap.ker (y : Module.End F V)) := by
      intro g hg v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have hc := (Subalgebra.mem_centralizer_iff F).mp y.2 _ ⟨g, hg, rfl⟩
      rw [show (y : Module.End F V) (g v) = (g : Module.End F V) ((y : Module.End F V) v) from
        (LinearMap.congr_fun hc v).symm, hv, map_zero]
    rcases hG.2 _ hker with h0 | htop
    · refine Subtype.ext (LinearMap.ext fun v => ?_)
      have h1 : (y : Module.End F V) ((z : Module.End F V) v) = 0 := by
        have := LinearMap.congr_fun (congrArg Subtype.val hyz) v
        simpa using this
      have : (z : Module.End F V) v ∈ LinearMap.ker (y : Module.End F V) := h1
      rw [h0] at this
      simpa using this
    · exfalso
      apply hy
      refine Subtype.ext (LinearMap.ext fun v => ?_)
      have : v ∈ LinearMap.ker (y : Module.End F V) := htop ▸ Submodule.mem_top
      simpa using this
  have : IsDomain Sg := NoZeroDivisors.to_isDomain _
  exact Finite.isDomain_to_isField Sg

/-- Invariant subspaces of `G` are invariant under the `F`-span of `G`. -/
theorem mem_of_mem_adjoin_endSet {G : Subgroup (V ≃ₗ[F] V)} {W : Submodule F V}
    (hW : IsInvariantLin G W) {x : Module.End F V} (hx : x ∈ Algebra.adjoin F (endSet G)) :
    ∀ v ∈ W, x v ∈ W := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact hW g hg
  | algebraMap c => intro v hv; exact W.smul_mem c hv
  | add x y _ _ hx hy => intro v hv; exact W.add_mem (hx v hv) (hy v hv)
  | mul x y _ _ hx hy => intro v hv; exact hx _ (hy v hv)

/-- **[Sup76, Thm 14.7]** (density): for irreducible `G` over a finite field, an endomorphism
commuting with the centralizer `Σ` of `G` lies in the `F`-span of `G`. -/
theorem mem_adjoin_endSet_of_commute [Finite F] [FiniteDimensional F V]
    {G : Subgroup (V ≃ₗ[F] V)} (hG : IsIrreducibleLin G) {f : Module.End F V}
    (hf : ∀ y ∈ Subalgebra.centralizer F (endSet G), f * y = y * f) :
    f ∈ Algebra.adjoin F (endSet G) := by
  have hV : Nontrivial V := hG.1
  refine mem_of_commute_centralizer _ (fun W hW => hG.2 W fun g hg v hv => ?_) fun y hy => ?_
  · exact hW _ (Algebra.subset_adjoin ⟨g, hg, rfl⟩) v hv
  · refine hf y ((Subalgebra.mem_centralizer_iff F).mpr fun x hx => ?_)
    exact hy x (Algebra.subset_adjoin hx)

/-- **Centralizers of fields.** If a subalgebra `L ⊆ End V` is a field, then `|V| = |L|^m` for
some `m`, and the endomorphisms commuting with `L` (the `L`-linear maps) number `|V|^m`. -/
theorem exists_natCard_centralizer [Finite F] [FiniteDimensional F V]
    (L : Subalgebra F (Module.End F V)) (hL : IsField L) :
    ∃ m : ℕ, Nat.card V = Nat.card L ^ m ∧
      Nat.card (Subalgebra.centralizer F (L : Set (Module.End F V))) = Nat.card V ^ m := by
  let _ : Field L := hL.toField
  have hVfin : Finite V := Module.finite_of_finite F
  have hfinE : Finite (Module.End F V) := Module.finite_of_finite F
  have hLV : Module.Finite L V := Module.Finite.of_finite
  set m := Module.finrank L V
  refine ⟨m, Module.natCard_eq_pow_finrank, ?_⟩
  let b := Module.finBasis L V
  -- centralizer ≃ L-linear maps
  let e : Subalgebra.centralizer F (L : Set (Module.End F V)) ≃ (V →ₗ[L] V) :=
    { toFun := fun f =>
        { toFun := (f : Module.End F V)
          map_add' := (f : Module.End F V).map_add
          map_smul' := fun l v => by
            have := (Subalgebra.mem_centralizer_iff F).mp f.2 l l.2
            exact (LinearMap.congr_fun this v).symm }
      invFun := fun g => ⟨g.restrictScalars F, (Subalgebra.mem_centralizer_iff F).mpr
        fun l hl => LinearMap.ext fun v => (g.map_smul ⟨l, hl⟩ v).symm⟩
      left_inv := fun f => rfl
      right_inv := fun g => rfl }
  rw [Nat.card_congr (e.trans (b.constr L).symm.toEquiv), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]

end ShortestVectorLIP.HM16
