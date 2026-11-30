import ShortestVectorLIP.Groups.KovacsPraeger.Basic

/-!
# Kovács–Praeger [KP89]: transitive constituents and permutation isomorphism

This module sets up the permutation-group notions used in [KP89] (§1, p. 283, and §3):

> Recall that a constituent of a permutation group is the restriction of the group to some union
> of orbits, the restrictions to single orbits being the transitive constituents.

## Definitions

* `KP89.support G`: the points moved by the permutation group `G ≤ Sym(Ω)`.
* `KP89.IsInvariant G S` and `KP89.restr G S hS : G →* Sym(S)`: the restriction of `G` to a
  `G`-invariant set `S` (a constituent when `S` is a union of orbits).
* `KP89.constituent G x`: the transitive constituent of `G` on the orbit of `x`, a subgroup of
  `Sym(xG)`.
* `KP89.IsDirectProductOfConstituents G`: `G` is the direct product of its transitive
  constituents, i.e. the product of the restriction maps to the orbits
  `G → ∏_{ω} (constituent on ω)` is surjective (it is always injective). It is equivalent to the
  patching property `KP89.HasPatching` (`isDirectProductOfConstituents_iff_hasPatching`).
* `KP89.IsPermIso T S`: the permutation groups `T ≤ Sym(X)` and `S ≤ Sym(Y)` are permutation
  isomorphic: some bijection `X ≃ Y` transports `T` onto `S`.
* `KP89.translations X`: the regular representation `{x ↦ x + a}` of an additive commutative
  group `X` (for `X = ZMod p`, `ZMod 4`, `ZMod 2 × ZMod 2`: the groups `C_p`, `C₄`, `C₂ × C₂` of
  degrees `p`, `4`, `4` in the list (i)–(ii) of [KP89, Theorem]).
* `KP89.squareDihedral`: the dihedral group `D₈` of order 8 acting on the four vertices
  `ZMod 4` of a square (`r i : x ↦ x + i`, `s r i : x ↦ -(x + i)`).

## Main results

* `KP89.hasPatching_iff_split`: for a `G`-invariant set `O`, `G` is the direct product of its
  transitive constituents iff `G = A × B` for its constituents `A` on `O` and `B` on `Oᶜ` and both
  `A` and `B` are direct products of their transitive constituents.
* `KP89.isPermIso_constituent_restr`: the transitive constituents of a constituent `B` of `G` are
  those of `G` on the orbits it contains.
* `KP89.isPermIso_translations_of_regular`: a regular permutation group isomorphic to
  `Multiplicative X` is permutation isomorphic to `translations X`.
* `KP89.card_abelianization_squareDihedral`: `|D₈/D₈′| = 4`.

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), no. 2, 283–292.
-/

namespace ShortestVectorLIP

namespace KP89

open Equiv MulAction Function

open scoped commutatorElement

/-! ### Restrictions and transitive constituents -/

section Restriction

variable {Ω : Type*}

/-- The points moved by the permutation group `G`. -/
def support (G : Subgroup (Perm Ω)) : Set Ω := {x | ∃ g ∈ G, g x ≠ x}

/-- The set `S` is invariant under the permutation group `G`. -/
def IsInvariant (G : Subgroup (Perm Ω)) (S : Set Ω) : Prop :=
  ∀ g : G, ∀ x : Ω, (g : Perm Ω) x ∈ S ↔ x ∈ S

theorem IsInvariant.compl {G : Subgroup (Perm Ω)} {S : Set Ω} (hS : IsInvariant G S) :
    IsInvariant G Sᶜ := fun g x => not_congr (hS g x)

theorem isInvariant_orbit (G : Subgroup (Perm Ω)) (x : Ω) : IsInvariant G (orbit G x) := by
  intro g y
  change g • y ∈ orbit G x ↔ y ∈ orbit G x
  rw [← MulAction.orbit_eq_iff, MulAction.orbit_smul, MulAction.orbit_eq_iff]

theorem isInvariant_orbitRel (G : Subgroup (Perm Ω)) (ω : orbitRel.Quotient G Ω) :
    IsInvariant G ω.orbit := by
  rw [orbitRel.Quotient.orbit_eq_orbit_out ω Quotient.out_eq']
  exact isInvariant_orbit G _

/-- The restriction of the permutation group `G` to a `G`-invariant set `S`. -/
def restr (G : Subgroup (Perm Ω)) (S : Set Ω) (hS : IsInvariant G S) : G →* Perm S where
  toFun g := (g : Perm Ω).subtypePerm (hS g)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem restr_apply (G : Subgroup (Perm Ω)) (S : Set Ω) (hS : IsInvariant G S) (g : G)
    (x : S) : ((restr G S hS g x : S) : Ω) = (g : Perm Ω) x := rfl

/-- The transitive constituent of `G` on the orbit of `x`. -/
def constituent (G : Subgroup (Perm Ω)) (x : Ω) : Subgroup (Perm (orbit G x)) :=
  (restr G (orbit G x) (isInvariant_orbit G x)).range

/-- **[KP89, §1]** `G` is the direct product of its transitive constituents: the product of the
restriction maps to the orbits, `G → ∏_ω (constituent of G on ω)`, is surjective. -/
def IsDirectProductOfConstituents (G : Subgroup (Perm Ω)) : Prop :=
  Surjective (MonoidHom.pi fun ω : orbitRel.Quotient G Ω =>
    (restr G ω.orbit (isInvariant_orbitRel G ω)).rangeRestrict)

/-- The patching property: for every choice of an element `c x ∈ G` for each point `x`, constant
on the orbits, some element of `G` acts on each orbit as the chosen one. -/
def HasPatching (G : Subgroup (Perm Ω)) : Prop :=
  ∀ c : Ω → G, (∀ (g : G) (x : Ω), c ((g : Perm Ω) x) = c x) →
    ∃ g : G, ∀ x, (g : Perm Ω) x = (c x : Perm Ω) x

theorem mem_orbit_out (G : Subgroup (Perm Ω)) (x : Ω) :
    (Quotient.mk'' x : orbitRel.Quotient G Ω).out ∈ orbit G x :=
  orbitRel_apply.mp (Quotient.mk_out' x)

/-- Being the direct product of the transitive constituents is the patching property. -/
theorem isDirectProductOfConstituents_iff_hasPatching (G : Subgroup (Perm Ω)) :
    IsDirectProductOfConstituents G ↔ HasPatching G := by
  constructor
  · intro h c hc
    obtain ⟨g, hg⟩ := h fun ω =>
      (restr G ω.orbit (isInvariant_orbitRel G ω)).rangeRestrict (c ω.out)
    refine ⟨g, fun x => ?_⟩
    set ω : orbitRel.Quotient G Ω := Quotient.mk'' x with hω
    have hx : x ∈ ω.orbit := orbitRel.Quotient.mem_orbit.mpr rfl
    have h1 := congrArg (fun t : (restr G ω.orbit (isInvariant_orbitRel G ω)).range =>
      (((t : Perm ω.orbit) ⟨x, hx⟩ : ω.orbit) : Ω)) (congrFun hg ω)
    simp only [MonoidHom.pi_apply, MonoidHom.coe_rangeRestrict, restr_apply] at h1
    rw [h1]
    obtain ⟨k, hk⟩ := mem_orbit_out G x
    rw [← hk]
    exact congrArg (fun u : G => (u : Perm Ω) x) (hc k x)
  · intro h t
    choose s hs using fun ω : orbitRel.Quotient G Ω =>
      (restr G ω.orbit (isInvariant_orbitRel G ω)).rangeRestrict_surjective (t ω)
    obtain ⟨g, hg⟩ := h (fun x => s (Quotient.mk'' x)) fun g x => by
      congr 1
      exact Quotient.eq''.mpr (orbitRel_apply.mpr (mem_orbit x g))
    refine ⟨g, funext fun ω => Subtype.ext (Perm.ext fun y => Subtype.ext ?_)⟩
    have hy : Quotient.mk'' (y : Ω) = ω := orbitRel.Quotient.mem_orbit.mp y.2
    have h1 := congrArg (fun u : (restr G ω.orbit (isInvariant_orbitRel G ω)).range =>
      (((u : Perm ω.orbit) y : ω.orbit) : Ω)) (hs ω)
    simp only [MonoidHom.coe_rangeRestrict, restr_apply] at h1
    simp only [MonoidHom.pi_apply, MonoidHom.coe_rangeRestrict, restr_apply]
    rw [hg, hy, h1]

/-- A transitive group has the patching property. -/
theorem hasPatching_of_pretransitive (G : Subgroup (Perm Ω)) [IsPretransitive G Ω] :
    HasPatching G := by
  intro c hc
  by_cases hΩ : Nonempty Ω
  · obtain ⟨x₀⟩ := hΩ
    refine ⟨c x₀, fun x => ?_⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G x₀ x
    exact congrArg (fun u : G => (u : Perm Ω) (g • x₀)) (hc g x₀).symm
  · exact ⟨1, fun x => (hΩ ⟨x⟩).elim⟩

/-- An element of `G` is determined by its restrictions to an invariant set and its
complement. -/
theorem restr_ker_inf_ker (G : Subgroup (Perm Ω)) (O : Set Ω) (hO : IsInvariant G O) :
    (restr G O hO).rangeRestrict.ker ⊓ (restr G Oᶜ hO.compl).rangeRestrict.ker = ⊥ := by
  rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_rangeRestrict, eq_bot_iff]
  intro g hg
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hg
  rw [MonoidHom.mem_ker] at h1 h2
  rw [Subgroup.mem_bot]
  refine Subtype.ext (Perm.ext fun x => ?_)
  by_cases hx : x ∈ O
  · exact congrArg Subtype.val (Perm.ext_iff.mp h1 ⟨x, hx⟩)
  · exact congrArg Subtype.val (Perm.ext_iff.mp h2 ⟨x, hx⟩)

/-- Every element of the constituent of `G` on `S` is the restriction of an element of `G`. -/
theorem exists_restr_eq {G : Subgroup (Perm Ω)} {S : Set Ω} {hS : IsInvariant G S}
    (a : (restr G S hS).range) : ∃ g : G, restr G S hS g = a :=
  MonoidHom.mem_range.mp a.2

/-- The patching property passes to constituents. -/
theorem HasPatching.range_restr {G : Subgroup (Perm Ω)} (h : HasPatching G) (S : Set Ω)
    (hS : IsInvariant G S) : HasPatching (restr G S hS).range := by
  classical
  intro cA hcA
  choose s hs using fun a : (restr G S hS).range => exists_restr_eq a
  obtain ⟨g, hg⟩ := h (fun x => if hx : x ∈ S then s (cA ⟨x, hx⟩) else 1) fun g x => by
    by_cases hx : x ∈ S
    · have hgx : (g : Perm Ω) x ∈ S := (hS g x).mpr hx
      rw [dite_eq_left hgx, dite_eq_left hx]
      have := hcA ((restr G S hS).rangeRestrict g) ⟨x, hx⟩
      rw [MonoidHom.coe_rangeRestrict] at this
      exact congrArg s this
    · have hgx : (g : Perm Ω) x ∉ S := fun h' => hx ((hS g x).mp h')
      rw [dite_eq_right hgx, dite_eq_right hx]
  refine ⟨(restr G S hS).rangeRestrict g, fun y => Subtype.ext ?_⟩
  rw [MonoidHom.coe_rangeRestrict, restr_apply, hg, dite_eq_left y.2]
  have h1 := congrArg (fun u : Perm S => ((u y : S) : Ω)) (hs (cA y))
  simp only [restr_apply] at h1
  exact h1

/-- The patching property makes `G` the direct product of its constituents on `O` and `Oᶜ`. -/
theorem HasPatching.surjective_prod {G : Subgroup (Perm Ω)} (h : HasPatching G) (O : Set Ω)
    (hO : IsInvariant G O) :
    Surjective ((restr G O hO).rangeRestrict.prod (restr G Oᶜ hO.compl).rangeRestrict) := by
  classical
  rintro ⟨a, b⟩
  obtain ⟨g₁, hg₁⟩ := exists_restr_eq a
  obtain ⟨g₂, hg₂⟩ := exists_restr_eq b
  obtain ⟨g, hg⟩ := h (fun x => if x ∈ O then g₁ else g₂) fun g x => by
    by_cases hx : x ∈ O
    · rw [ite_eq_left ((hO g x).mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (fun h' => hx ((hO g x).mp h')), ite_eq_right hx]
  refine ⟨g, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · refine Perm.ext fun y => Subtype.ext ?_
    simp only [MonoidHom.prod_apply, MonoidHom.coe_rangeRestrict, restr_apply]
    rw [hg, ite_eq_left y.2, ← hg₁, restr_apply]
  · refine Perm.ext fun y => Subtype.ext ?_
    simp only [MonoidHom.prod_apply, MonoidHom.coe_rangeRestrict, restr_apply]
    rw [hg, ite_eq_right y.2, ← hg₂, restr_apply]

/-- If the constituent of `G` on `S` has the patching property, then a choice `c` constant on
the `G`-orbits is realized on `S` by an element of that constituent. -/
theorem HasPatching.exists_of_restr {G : Subgroup (Perm Ω)} {S : Set Ω} {hS : IsInvariant G S}
    (h : HasPatching (restr G S hS).range) (c : Ω → G)
    (hc : ∀ (g : G) (x : Ω), c ((g : Perm Ω) x) = c x) :
    ∃ a : (restr G S hS).range, ∀ y : S, ((a : Perm S) y : Ω) = (c y : Perm Ω) y := by
  obtain ⟨a, ha⟩ := h (fun y => (restr G S hS).rangeRestrict (c y)) fun a y => by
    obtain ⟨g, hg⟩ := exists_restr_eq a
    have hay : (((a : Perm S) y : S) : Ω) = (g : Perm Ω) y := by rw [← hg]; rfl
    rw [hay, hc]
  refine ⟨a, fun y => ?_⟩
  rw [ha y, MonoidHom.coe_rangeRestrict, restr_apply]

/-- If `G = A × B` for its constituents `A` on `O` and `B` on `Oᶜ`, and both have the patching
property, so does `G`. -/
theorem hasPatching_of_split {G : Subgroup (Perm Ω)} (O : Set Ω) (hO : IsInvariant G O)
    (hsurj : Surjective ((restr G O hO).rangeRestrict.prod (restr G Oᶜ hO.compl).rangeRestrict))
    (hA : HasPatching (restr G O hO).range) (hB : HasPatching (restr G Oᶜ hO.compl).range) :
    HasPatching G := by
  intro c hc
  obtain ⟨a, ha⟩ := hA.exists_of_restr c hc
  obtain ⟨b, hb⟩ := hB.exists_of_restr c hc
  obtain ⟨g, hg⟩ := hsurj (a, b)
  rw [MonoidHom.prod_apply, Prod.ext_iff] at hg
  refine ⟨g, fun x => ?_⟩
  by_cases hx : x ∈ O
  · have h1 := congrArg (fun u : (restr G O hO).range => (((u : Perm O) ⟨x, hx⟩ : O) : Ω)) hg.1
    simp only [MonoidHom.coe_rangeRestrict, restr_apply] at h1
    rw [h1, ha]
  · have h1 := congrArg (fun u : (restr G Oᶜ hO.compl).range =>
      (((u : Perm (Oᶜ : Set Ω)) ⟨x, hx⟩ : (Oᶜ : Set Ω)) : Ω)) hg.2
    simp only [MonoidHom.coe_rangeRestrict, restr_apply] at h1
    rw [h1, hb]

/-- **Splitting off an invariant set.** `G` is the direct product of its transitive constituents
iff `G = A × B` for its constituents `A` on `O` and `B` on `Oᶜ`, and `A` and `B` are direct
products of their transitive constituents (patching form). -/
theorem hasPatching_iff_split (G : Subgroup (Perm Ω)) (O : Set Ω) (hO : IsInvariant G O) :
    HasPatching G ↔
      Surjective ((restr G O hO).rangeRestrict.prod (restr G Oᶜ hO.compl).rangeRestrict) ∧
        HasPatching (restr G O hO).range ∧ HasPatching (restr G Oᶜ hO.compl).range :=
  ⟨fun h => ⟨h.surjective_prod O hO, h.range_restr O hO, h.range_restr Oᶜ hO.compl⟩,
    fun ⟨hs, hA, hB⟩ => hasPatching_of_split O hO hs hA hB⟩

end Restriction

/-! ### Permutation isomorphism -/

section PermIso

variable {X Y Z : Type*}

/-- The permutation groups `T ≤ Sym(X)` and `S ≤ Sym(Y)` are permutation isomorphic: some
bijection `e : X ≃ Y` transports `T` onto `S` (`t ↦ e ∘ t ∘ e⁻¹`). -/
def IsPermIso (T : Subgroup (Perm X)) (S : Subgroup (Perm Y)) : Prop :=
  ∃ e : X ≃ Y, T.map (e.permCongrHom : Perm X →* Perm Y) = S

theorem IsPermIso.refl (T : Subgroup (Perm X)) : IsPermIso T T := by
  refine ⟨Equiv.refl X, ?_⟩
  have : ((Equiv.refl X).permCongrHom : Perm X →* Perm X) = MonoidHom.id _ := by
    ext σ x
    rfl
  rw [this, Subgroup.map_id]

theorem IsPermIso.symm {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)} (h : IsPermIso T S) :
    IsPermIso S T := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [Subgroup.map_map]
  have : (e.symm.permCongrHom : Perm Y →* Perm X).comp (e.permCongrHom : Perm X →* Perm Y) =
      MonoidHom.id _ := by
    ext σ x
    simp [Equiv.permCongr_apply]
  rw [this, Subgroup.map_id]

theorem IsPermIso.trans {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)} {R : Subgroup (Perm Z)}
    (h₁ : IsPermIso T S) (h₂ : IsPermIso S R) : IsPermIso T R := by
  obtain ⟨e, rfl⟩ := h₁
  obtain ⟨f, rfl⟩ := h₂
  refine ⟨e.trans f, ?_⟩
  rw [Subgroup.map_map]
  congr 1

/-- Permutation isomorphic groups are isomorphic. -/
theorem IsPermIso.nonempty_mulEquiv {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)}
    (h : IsPermIso T S) : Nonempty (T ≃* S) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨T.equivMapOfInjective _ e.permCongrHom.injective⟩

theorem IsPermIso.card_eq {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)} (h : IsPermIso T S) :
    Nat.card T = Nat.card S :=
  let ⟨φ⟩ := h.nonempty_mulEquiv
  Nat.card_congr φ.toEquiv

theorem IsPermIso.card_abelianization_eq {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)}
    (h : IsPermIso T S) :
    Nat.card (Group.Abelianization T) = Nat.card (Group.Abelianization S) :=
  let ⟨φ⟩ := h.nonempty_mulEquiv
  Nat.card_congr φ.abelianizationCongr.toEquiv

theorem IsPermIso.card_commutator_eq {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)}
    (h : IsPermIso T S) : Nat.card (commutator T) = Nat.card (commutator S) := by
  obtain ⟨φ⟩ := h.nonempty_mulEquiv
  rw [← map_commutator_of_surjective (f := (φ : T →* S)) φ.surjective]
  exact Nat.card_congr ((commutator T).equivMapOfInjective _ φ.injective).toEquiv

theorem IsPermIso.isPGroup {p : ℕ} {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)}
    (h : IsPermIso T S) (hT : IsPGroup p T) : IsPGroup p S :=
  let ⟨φ⟩ := h.nonempty_mulEquiv
  hT.of_equiv φ

theorem IsPermIso.card_eq_card {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)}
    (h : IsPermIso T S) : Nat.card X = Nat.card Y :=
  let ⟨e, _⟩ := h
  Nat.card_congr e

theorem IsPermIso.isPretransitive {T : Subgroup (Perm X)} {S : Subgroup (Perm Y)}
    (h : IsPermIso T S) [IsPretransitive T X] : IsPretransitive S Y := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨fun y₁ y₂ => ?_⟩
  obtain ⟨t, ht⟩ := exists_smul_eq T (e.symm y₁) (e.symm y₂)
  refine ⟨⟨e.permCongrHom t, ⟨t, t.2, rfl⟩⟩, ?_⟩
  change e.permCongr (t : Perm X) y₁ = y₂
  rw [Equiv.permCongr_apply]
  rw [show (t : Perm X) (e.symm y₁) = t • e.symm y₁ from rfl, ht, Equiv.apply_symm_apply]

end PermIso

/-! ### Transport of constituents -/

section Transport

variable {Ω : Type*}

/-- The constituent of `G` on `orbit G x₀` is transitive. -/
instance isPretransitive_restr_orbit (G : Subgroup (Perm Ω)) (x₀ : Ω) :
    IsPretransitive (restr G (orbit G x₀) (isInvariant_orbit G x₀)).range (orbit G x₀) := by
  refine ⟨fun y z => ?_⟩
  obtain ⟨g₁, hg₁⟩ := y.2
  obtain ⟨g₂, hg₂⟩ := z.2
  refine ⟨(restr G _ (isInvariant_orbit G x₀)).rangeRestrict (g₂ * g₁⁻¹), Subtype.ext ?_⟩
  change ((g₂ * g₁⁻¹ : G) : Perm Ω) y = z
  rw [← hg₁, ← hg₂]
  change (g₂ * g₁⁻¹) • g₁ • x₀ = g₂ • x₀
  rw [smul_smul, inv_mul_cancel_right]

instance isPretransitive_constituent (G : Subgroup (Perm Ω)) (x : Ω) :
    IsPretransitive (constituent G x) (orbit G x) :=
  isPretransitive_restr_orbit G x

/-- **(T1)** For a transitive group `T`, its transitive constituent on the (only) orbit is
permutation isomorphic to `T`. -/
theorem isPermIso_constituent_of_pretransitive {X : Type*} (T : Subgroup (Perm X))
    [IsPretransitive T X] (x : X) : IsPermIso (constituent T x) T := by
  let e : orbit T x ≃ X :=
    Equiv.subtypeUnivEquiv fun y => by rw [MulAction.orbit_eq_univ]; trivial
  refine ⟨e, ?_⟩
  rw [constituent, MonoidHom.map_range]
  have : (e.permCongrHom : Perm (orbit T x) →* Perm X).comp
      (restr T (orbit T x) (isInvariant_orbit T x)) = T.subtype := by
    ext t y
    rfl
  rw [this, Subgroup.range_subtype]

/-- **(T2)** For a `G`-invariant set `R` and `r ∈ R`, the transitive constituent of `G` on the
orbit of `r` is permutation isomorphic to that of the constituent `B` of `G` on `R`. -/
theorem isPermIso_constituent_restr (G : Subgroup (Perm Ω)) (R : Set Ω) (hR : IsInvariant G R)
    (r : Ω) (hr : r ∈ R) :
    IsPermIso (constituent G r) (constituent (restr G R hR).range ⟨r, hr⟩) := by
  set B := (restr G R hR).range
  have hmemR : ∀ y ∈ orbit G r, y ∈ R := by
    rintro y ⟨g, rfl⟩
    exact (hR g r).mpr hr
  let e : orbit G r ≃ orbit B (⟨r, hr⟩ : R) :=
    { toFun := fun y => ⟨⟨y, hmemR y y.2⟩, by
        obtain ⟨g, hg⟩ := y.2
        refine ⟨(restr G R hR).rangeRestrict g, Subtype.ext ?_⟩
        exact hg⟩
      invFun := fun z => ⟨(z : R), by
        obtain ⟨b, hb⟩ := z.2
        obtain ⟨g, hg⟩ := exists_restr_eq b
        refine ⟨g, ?_⟩
        rw [← hb]
        change (g : Perm Ω) r = (((b : Perm R) ⟨r, hr⟩ : R) : Ω)
        rw [← hg, restr_apply]⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl }
  refine ⟨e, ?_⟩
  rw [constituent, constituent, MonoidHom.map_range]
  have : (e.permCongrHom : Perm (orbit G r) →* Perm (orbit B (⟨r, hr⟩ : R))).comp
      (restr G (orbit G r) (isInvariant_orbit G r)) =
      (restr B (orbit B (⟨r, hr⟩ : R)) (isInvariant_orbit B _)).comp
        (restr G R hR).rangeRestrict := by
    ext g y
    rfl
  rw [this, MonoidHom.range_comp, MonoidHom.range_eq_top_of_surjective _
    (restr G R hR).rangeRestrict_surjective, ← MonoidHom.range_eq_map]

/-- For `x` in the orbit `O = orbit G x₀`, the transitive constituent of `G` on the orbit of `x`
is permutation isomorphic to the constituent of `G` on `O`. -/
theorem isPermIso_constituent_restr_orbit (G : Subgroup (Perm Ω)) (x₀ x : Ω)
    (hx : x ∈ orbit G x₀) :
    IsPermIso (constituent G x) (restr G (orbit G x₀) (isInvariant_orbit G x₀)).range :=
  (isPermIso_constituent_restr G _ (isInvariant_orbit G x₀) x hx).trans
    (isPermIso_constituent_of_pretransitive _ _)

end Transport

/-! ### The standard groups `C_p`, `C₄`, `C₂ × C₂` and `D₈` -/

section Standard

/-- The translation `x ↦ x + a` of an additive commutative group, as a homomorphism from
`Multiplicative X`. -/
def addRightHom (X : Type*) [AddCommGroup X] : Multiplicative X →* Perm X where
  toFun a := Equiv.addRight a.toAdd
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp only [toAdd_mul, Perm.coe_mul, comp_apply, coe_addRight]
    abel

theorem addRightHom_apply (X : Type*) [AddCommGroup X] (a : Multiplicative X) (x : X) :
    addRightHom X a x = x + a.toAdd := rfl

theorem addRightHom_injective (X : Type*) [AddCommGroup X] : Injective (addRightHom X) := by
  intro a b h
  have h0 := congrArg (fun σ : Perm X => σ 0) h
  simp only [addRightHom_apply, zero_add] at h0
  exact Multiplicative.toAdd.injective h0

/-- The regular representation `{x ↦ x + a}` of an additive commutative group `X` on itself:
for `X = ZMod p`, `ZMod 4`, `ZMod 2 × ZMod 2` these are the groups `C_p`, `C₄`, `C₂ × C₂` of
[KP89, Theorem, (i)–(ii)] in their regular actions. -/
def translations (X : Type*) [AddCommGroup X] : Subgroup (Perm X) := (addRightHom X).range

theorem card_translations (X : Type*) [AddCommGroup X] :
    Nat.card (translations X) = Nat.card X :=
  (Nat.card_congr (MonoidHom.ofInjective (addRightHom_injective X)).toEquiv).symm.trans
    (Nat.card_congr Multiplicative.toAdd)

instance isPretransitive_translations (X : Type*) [AddCommGroup X] :
    IsPretransitive (translations X) X :=
  ⟨fun x y => ⟨⟨addRightHom X (Multiplicative.ofAdd (y - x)), ⟨_, rfl⟩⟩, by
    change addRightHom X (Multiplicative.ofAdd (y - x)) x = y
    rw [addRightHom_apply, toAdd_ofAdd, add_sub_cancel]⟩⟩

theorem card_abelianization_translations (X : Type*) [AddCommGroup X] :
    Nat.card (Group.Abelianization (translations X)) = Nat.card X := by
  let φ : Multiplicative X ≃* translations X := MonoidHom.ofInjective (addRightHom_injective X)
  rw [← Nat.card_congr φ.abelianizationCongr.toEquiv,
    ← Nat.card_congr (Group.Abelianization.equivOfComm (H := Multiplicative X)).toEquiv]
  exact Nat.card_congr Multiplicative.toAdd

/-- A group whose elements commute has trivial commutator subgroup. -/
theorem commutator_eq_bot_of_comm {G : Type*} [Group G] (h : ∀ a b : G, a * b = b * a) :
    commutator G = ⊥ := by
  rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact h a b

theorem translations_mul_comm (X : Type*) [AddCommGroup X] (a b : translations X) :
    a * b = b * a := by
  obtain ⟨u, hu⟩ := a.2
  obtain ⟨v, hv⟩ := b.2
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hu, ← hv, ← map_mul, ← map_mul, mul_comm]

theorem commutator_translations (X : Type*) [AddCommGroup X] :
    commutator (translations X) = ⊥ :=
  commutator_eq_bot_of_comm (translations_mul_comm X)

/-- A regular permutation group `T` with an isomorphism `T ≃* Multiplicative X` is
permutation isomorphic to `translations X`. -/
theorem isPermIso_translations_of_regular {Ω : Type*} [Finite Ω] (T : Subgroup (Perm Ω))
    [IsPretransitive T Ω] (hcard : Nat.card T = Nat.card Ω) {X : Type*} [AddCommGroup X]
    (φ : T ≃* Multiplicative X) : IsPermIso T (translations X) := by
  have hpos : 0 < Nat.card Ω := hcard ▸ Nat.card_pos
  obtain ⟨α⟩ := (Nat.card_pos_iff.mp hpos).1
  let o : T → Ω := fun t => t • α
  have hs : Surjective o := fun x => exists_smul_eq T α x
  have ho : Bijective o := hs.bijective_of_nat_card_le hcard.le
  let oe : T ≃ Ω := Equiv.ofBijective o ho
  let e : Ω ≃ X := oe.symm.trans (φ.toEquiv.trans Multiplicative.toAdd)
  refine ⟨e, ?_⟩
  have he : ∀ u : T, e (o u) = (φ u).toAdd := fun u => by
    change Multiplicative.toAdd (φ (oe.symm (oe u))) = _
    rw [Equiv.symm_apply_apply]
  have hts : ∀ t s : T, (t : Perm Ω) (o s) = o (t * s) := fun t s => by
    change (t : Perm Ω) (s • α) = (t * s) • α
    rw [mul_smul]
    rfl
  have key : (e.permCongrHom : Perm Ω →* Perm X).comp T.subtype =
      (addRightHom X).comp (φ : T →* Multiplicative X) := by
    ext t z
    change e ((t : Perm Ω) (e.symm z)) = z + (φ t).toAdd
    obtain ⟨s, rfl⟩ : ∃ s : T, e (o s) = z := ⟨oe.symm (e.symm z), by
      change e (oe (oe.symm (e.symm z))) = z
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
    rw [Equiv.symm_apply_apply, hts, he, he, map_mul, toAdd_mul, add_comm]
  conv_lhs => rw [← Subgroup.range_subtype T]
  rw [MonoidHom.map_range, key, MonoidHom.range_comp,
    MonoidHom.range_eq_top_of_surjective _ φ.surjective, ← MonoidHom.range_eq_map]
  rfl

/-- The dihedral group of order `2n` acting on the vertices `ZMod n` of a regular `n`-gon:
`r i : x ↦ x + i` and `s r i : x ↦ -(x + i)`. -/
def dihedralHom (n : ℕ) : DihedralGroup n →* Perm (ZMod n) where
  toFun g := match g with
    | .r i => Equiv.addRight i
    | .sr i => (Equiv.addRight i).trans (Equiv.neg (ZMod n))
  map_one' := by
    rw [DihedralGroup.one_def]
    ext x
    simp
  map_mul' := by
    rintro (i | i) (j | j) <;> ext x <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;> ring

theorem dihedralHom_r (n : ℕ) (i x : ZMod n) : dihedralHom n (.r i) x = x + i := rfl

theorem dihedralHom_sr (n : ℕ) (i x : ZMod n) : dihedralHom n (.sr i) x = -(x + i) := rfl

theorem dihedralHom_four_injective : Injective (dihedralHom 4) := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · have h0 := congrArg (fun σ : Perm (ZMod 4) => σ 0) h
    simp only [dihedralHom_r, zero_add, Perm.coe_one, id_eq] at h0
    rw [h0, ← DihedralGroup.one_def]
  · have h0 := congrArg (fun σ : Perm (ZMod 4) => σ 0) h
    have h1 := congrArg (fun σ : Perm (ZMod 4) => σ 1) h
    simp only [dihedralHom_sr, Perm.coe_one, id_eq] at h0 h1
    revert h0 h1
    revert i
    decide

/-- **[KP89, Theorem, (ii)]** The dihedral group `D₈` of degree 4: `D₈` acting on the vertices
`ZMod 4` of a square. -/
def squareDihedral : Subgroup (Perm (ZMod 4)) := (dihedralHom 4).range

/-- `squareDihedral ≃* DihedralGroup 4`. -/
noncomputable def squareDihedralEquiv : DihedralGroup 4 ≃* squareDihedral :=
  MonoidHom.ofInjective dihedralHom_four_injective

theorem card_squareDihedral : Nat.card squareDihedral = 8 := by
  rw [← Nat.card_congr squareDihedralEquiv.toEquiv, DihedralGroup.nat_card]

instance isPretransitive_squareDihedral : IsPretransitive squareDihedral (ZMod 4) :=
  ⟨fun x y => ⟨⟨dihedralHom 4 (.r (y - x)), ⟨_, rfl⟩⟩, by
    change dihedralHom 4 (.r (y - x)) x = y
    rw [dihedralHom_r, add_sub_cancel]⟩⟩

theorem dihedralGroup_four_commutatorElement :
    ∀ a b : DihedralGroup 4, ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = DihedralGroup.r 2 := by
  decide

/-- The commutator subgroup of the dihedral group of order 8 is its centre `{1, r²}`. -/
theorem commutator_dihedralGroup_four :
    commutator (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rcases dihedralGroup_four_commutatorElement a b with h | h <;> rw [h]
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  · rw [Subgroup.zpowers_le]
    have h : (DihedralGroup.r 2 : DihedralGroup 4) =
        ⁅(DihedralGroup.r 1 : DihedralGroup 4), DihedralGroup.sr 0⁆ := by decide
    rw [h, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem card_commutator_dihedralGroup_four : Nat.card (commutator (DihedralGroup 4)) = 2 := by
  rw [commutator_dihedralGroup_four, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

theorem card_abelianization_dihedralGroup_four :
    Nat.card (Group.Abelianization (DihedralGroup 4)) = 4 := by
  have h := Subgroup.card_mul_index (commutator (DihedralGroup 4))
  rw [card_commutator_dihedralGroup_four, DihedralGroup.nat_card] at h
  change (commutator (DihedralGroup 4)).index = 4
  omega

/-- `|D₈/D₈′| = 4`. -/
theorem card_abelianization_squareDihedral :
    Nat.card (Group.Abelianization squareDihedral) = 4 := by
  rw [← Nat.card_congr squareDihedralEquiv.abelianizationCongr.toEquiv,
    card_abelianization_dihedralGroup_four]

theorem card_commutator_squareDihedral : Nat.card (commutator squareDihedral) = 2 := by
  rw [← map_commutator_of_surjective (f := (squareDihedralEquiv : DihedralGroup 4 →* _))
    squareDihedralEquiv.surjective, ← card_commutator_dihedralGroup_four]
  exact (Nat.card_congr ((commutator (DihedralGroup 4)).equivMapOfInjective _
    squareDihedralEquiv.injective).toEquiv).symm

/-! ### Small transitive `p`-groups -/

/-- A `p`-power dividing `p!` divides `p`. -/
theorem le_one_of_pow_dvd_factorial {p k : ℕ} (hp : p.Prime) (h : p ^ k ∣ p.factorial) :
    k ≤ 1 := by
  by_contra hk
  have h2 : p ^ 2 ∣ p.factorial := (pow_dvd_pow p (by omega)).trans h
  have hfac : p.factorial = p * (p - 1).factorial := by
    conv_lhs => rw [show p = (p - 1) + 1 by have := hp.one_lt; omega]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hp.one_lt.le]
  rw [hfac, pow_two] at h2
  have h3 : p ∣ (p - 1).factorial := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
  have h4 := (Nat.Prime.dvd_factorial hp).mp h3
  have h5 := hp.one_lt
  omega

/-- The degree of a transitive group divides its order. -/
theorem card_dvd_card_of_pretransitive {Ω : Type*} [Finite Ω] (T : Subgroup (Perm Ω))
    [IsPretransitive T Ω] [Nonempty Ω] : Nat.card Ω ∣ Nat.card T := by
  obtain ⟨α⟩ := (inferInstance : Nonempty Ω)
  rw [← MulAction.index_stabilizer_of_transitive T α]
  exact (MulAction.stabilizer T α).index_dvd_card

/-- A transitive `p`-group of degree `p` has order `p`. -/
theorem card_eq_prime_of_pretransitive {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Finite Ω]
    (T : Subgroup (Perm Ω)) (hT : IsPGroup p T) [IsPretransitive T Ω] (hΩ : Nat.card Ω = p) :
    Nat.card T = p := by
  have : Nonempty Ω := (Nat.card_pos_iff.mp (hΩ ▸ hp.out.pos)).1
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hT
  have h1 : p ∣ p ^ k := by
    have := card_dvd_card_of_pretransitive T
    rwa [hΩ, hk] at this
  have h2 : p ^ k ∣ p.factorial := by
    rw [← hk, ← hΩ, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card T
  have hk1 := le_one_of_pow_dvd_factorial hp.out h2
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp h1)
  rw [hk, show k = 1 by omega, pow_one]

/-- A transitive `2`-group of degree 4 has order 4 or 8. -/
theorem card_of_pretransitive_four {Ω : Type*} [Finite Ω] (T : Subgroup (Perm Ω))
    (hT : IsPGroup 2 T) [IsPretransitive T Ω] (hΩ : Nat.card Ω = 4) :
    Nat.card T = 4 ∨ Nat.card T = 8 := by
  have : Nonempty Ω := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hT
  have h1 : 4 ∣ 2 ^ k := by
    have := card_dvd_card_of_pretransitive T
    rwa [hΩ, hk] at this
  have h2 : 2 ^ k ∣ 24 := by
    rw [← hk, show (24 : ℕ) = Nat.factorial 4 from rfl, ← hΩ, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card T
  have hk4 : k < 4 := by
    by_contra h
    have := (pow_dvd_pow 2 (not_lt.mp h)).trans h2
    norm_num at this
  rw [hk]
  interval_cases k <;> simp_all

/-- A regular group of prime order `p` is permutation isomorphic to `C_p = translations (ZMod p)`
(item (i) of [KP89, Theorem]). -/
theorem isPermIso_translations_zmod_of_card {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Finite Ω]
    (T : Subgroup (Perm Ω)) [IsPretransitive T Ω] (hT : Nat.card T = p) (hΩ : Nat.card Ω = p) :
    IsPermIso T (translations (ZMod p)) := by
  have hcyc : IsCyclic T := isCyclic_of_prime_card hT
  have key : ∀ n, Nat.card T = n → Nonempty (T ≃* Multiplicative (ZMod n)) := by
    rintro n rfl
    exact ⟨(zmodCyclicMulEquiv hcyc).symm⟩
  obtain ⟨φ⟩ := key p hT
  exact isPermIso_translations_of_regular T (hT.trans hΩ.symm) φ

/-- A regular group of order 4 is permutation isomorphic to `C₄` or `C₂ × C₂` in their regular
actions. -/
theorem isPermIso_of_card_four {Ω : Type*} [Finite Ω] (T : Subgroup (Perm Ω))
    [IsPretransitive T Ω] (hT : Nat.card T = 4) (hΩ : Nat.card Ω = 4) :
    IsPermIso T (translations (ZMod 4)) ∨ IsPermIso T (translations (ZMod 2 × ZMod 2)) := by
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  by_cases h4 : ∃ t : T, orderOf t = 4
  · left
    obtain ⟨t, ht⟩ := h4
    have hcyc : IsCyclic T := isCyclic_of_orderOf_eq_card t (ht.trans hT.symm)
    have key : ∀ n, Nat.card T = n → Nonempty (T ≃* Multiplicative (ZMod n)) := by
      rintro n rfl
      exact ⟨(zmodCyclicMulEquiv hcyc).symm⟩
    obtain ⟨φ⟩ := key 4 hT
    exact isPermIso_translations_of_regular T (hT.trans hΩ.symm) φ
  · right
    push Not at h4
    have hsq : ∀ t : T, t ^ 2 = 1 := by
      intro t
      have hdvd : orderOf t ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard t
        rw [hT] at this
        norm_num
        exact this
      obtain ⟨j, hj, hjt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hj' : j ≤ 1 := by
        by_contra hj1
        exact h4 t (by rw [hjt, show j = 2 by omega]; norm_num)
      rw [← orderOf_dvd_iff_pow_eq_one, hjt]
      exact pow_dvd_pow 2 hj'
    have hexp : Monoid.exponent T = 2 := by
      have hdvd : Monoid.exponent T ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
      · exfalso
        have hall : ∀ t : T, t = 1 := fun t => by
          have := Monoid.pow_exponent_eq_one t
          rwa [h, pow_one] at this
        have : Nat.card T = 1 := Nat.card_eq_one_iff_unique.mpr
          ⟨⟨fun a b => (hall a).trans (hall b).symm⟩, inferInstance⟩
        omega
      · exact h
    have : IsKleinFour T := ⟨hT, hexp⟩
    obtain ⟨φ⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := T)
      (G₂ := Multiplicative (ZMod 2 × ZMod 2))
    exact isPermIso_translations_of_regular T (hT.trans hΩ.symm) φ

/-- A subgroup of order 8 of `Sym(Ω)`, `|Ω| = 4`, is permutation isomorphic to `D₈` acting on
the vertices of a square (it is a Sylow 2-subgroup). -/
theorem isPermIso_squareDihedral_of_card {Ω : Type*} [Finite Ω] (T : Subgroup (Perm Ω))
    (hΩ : Nat.card Ω = 4) (hT : Nat.card T = 8) : IsPermIso T squareDihedral := by
  let e₀ : Ω ≃ ZMod 4 := Finite.equivFinOfCardEq hΩ
  set T₀ := T.map (e₀.permCongrHom : Perm Ω →* Perm (ZMod 4)) with hT₀def
  have h₀ : IsPermIso T T₀ := ⟨e₀, rfl⟩
  have hT₀ : Nat.card T₀ = 8 := h₀.card_eq ▸ hT
  have hperm : Nat.card (Perm (ZMod 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_zmod]
    rfl
  -- a 2-subgroup of `Sym(4)` containing a subgroup of order 8 has order 8
  have hsyl : ∀ (H : Subgroup (Perm (ZMod 4))) (P : Sylow 2 (Perm (ZMod 4))), H ≤ P →
      Nat.card H = 8 → H = P := by
    intro H P hHP hH
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    have h1 : 2 ^ k ∣ 24 := by
      have := Subgroup.card_subgroup_dvd_card (P : Subgroup (Perm (ZMod 4)))
      rwa [hk, hperm] at this
    have h2 : 8 ≤ 2 ^ k := by
      have := Subgroup.card_le_of_le hHP
      rwa [hk, hH] at this
    have hk4 : k < 4 := by
      by_contra h
      have := (pow_dvd_pow 2 (not_lt.mp h)).trans h1
      norm_num at this
    refine Subgroup.eq_of_le_of_card_ge hHP ?_
    rw [hk, hH]
    interval_cases k <;> simp_all
  obtain ⟨P, hP⟩ := (IsPGroup.of_card (p := 2) (n := 3) hT₀).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (p := 2) (n := 3) card_squareDihedral).exists_le_sylow
  have hTP := hsyl _ P hP hT₀
  have hDQ := hsyl _ Q hQ card_squareDihedral
  obtain ⟨σ, hσ⟩ := exists_smul_eq (Perm (ZMod 4)) P Q
  refine h₀.trans ⟨σ, ?_⟩
  have hconj : ((σ : ZMod 4 ≃ ZMod 4).permCongrHom : Perm (ZMod 4) →* Perm (ZMod 4)) =
      MulDistribMulAction.toMonoidEnd (MulAut (Perm (ZMod 4))) (Perm (ZMod 4))
        (MulAut.conj σ) := by
    ext τ x
    rfl
  rw [hTP, hDQ, ← hσ, Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def,
    hconj]

end Standard

end KP89

end ShortestVectorLIP
