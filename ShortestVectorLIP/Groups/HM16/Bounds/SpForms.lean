import ShortestVectorLIP.Groups.HM16.Bounds.Sp43

/-!
# [HM16] for solvable groups: radicals of invariant subspaces (M5, workstream WS2)

Tools for [Ser96, Lemma 2.11] ("any irreducible subspace of `G` must be totally isotropic or
nonsingular, since the radical would be invariant"), for a group `G` of isometries of a
nondegenerate alternating form `ω`:

* `radSub ω U`, the radical of `ω` on `U`; it is `G`-invariant with `U`
  (`isInvariantLin_radSub`), totally isotropic, and `ω|_U` is nondegenerate when it is `⊥`
  (`nondegenerate_restrict_of_radSub_eq_bot`);
* alternating forms in dimension `1` and `3` are degenerate (`radSub_eq_self_of_finrank_one`,
  `radSub_ne_bot_of_finrank_three`);
* restriction to two invariant subspaces with `U ⊔ U' = ⊤` is injective
  (`restrictPairHom_injective`), and so is restriction to an invariant complement of a totally
  isotropic invariant subspace (`restrictHom_injective_of_isotropic`);
* a fixed vector `v ≠ 0` with an invariant complement `I'` of `⟨v⟩` gives the invariant
  nonsingular subspace `X = I' ∩ v^⊥` of codimension `2`, and restriction to `X` is injective
  (`exists_nonsingular_of_fixed`);
* two blocks of a system of imprimitivity of an irreducible `G` are both totally isotropic or
  both nonsingular (`two_blocks_isotropic_or_nonsingular`).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemmas 2.10, 2.11).
-/

namespace ShortestVectorLIP.HM16

open Module

section Forms

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The radical `U ∩ U^⊥` of `ω` on `U`. -/
def radSub (ω : LinearMap.BilinForm F V) (U : Submodule F V) : Submodule F V where
  carrier := {u | u ∈ U ∧ ∀ u' ∈ U, ω u u' = 0}
  add_mem' ha hb := ⟨U.add_mem ha.1 hb.1, fun u' hu' => by
    rw [map_add, LinearMap.add_apply, ha.2 u' hu', hb.2 u' hu', add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun u' _ => by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' c x hx := ⟨U.smul_mem c hx.1, fun u' hu' => by
    rw [map_smul, LinearMap.smul_apply, hx.2 u' hu', smul_zero]⟩

variable {ω : LinearMap.BilinForm F V}

theorem mem_radSub {U : Submodule F V} {u : V} :
    u ∈ radSub ω U ↔ u ∈ U ∧ ∀ u' ∈ U, ω u u' = 0 := Iff.rfl

theorem radSub_le (U : Submodule F V) : radSub ω U ≤ U := fun _ h => h.1

theorem radSub_isotropic (U : Submodule F V) :
    ∀ x ∈ radSub ω U, ∀ y ∈ radSub ω U, ω x y = 0 := fun _ hx _ hy => hx.2 _ hy.1

/-- An isometry mapping `U` onto `U'` maps the radical of `U` into the radical of `U'`. -/
theorem mem_radSub_of_map {g : V ≃ₗ[F] V} (hiso : ∀ x y, ω (g x) (g y) = ω x y)
    {U U' : Submodule F V} (h : U.map (g : V →ₗ[F] V) = U') {u : V} (hu : u ∈ radSub ω U) :
    g u ∈ radSub ω U' := by
  refine ⟨h ▸ ⟨u, hu.1, rfl⟩, fun w hw => ?_⟩
  rw [← h] at hw
  obtain ⟨u', hu', rfl⟩ := hw
  change ω (g u) (g u') = 0
  rw [hiso]
  exact hu.2 u' hu'

theorem isInvariantLin_radSub {G : Subgroup (V ≃ₗ[F] V)}
    (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) {U : Submodule F V}
    (hU : IsInvariantLin G U) : IsInvariantLin G (radSub ω U) :=
  fun g hg _ hu => mem_radSub_of_map (hiso g hg) (hU.map_eq hg) hu

theorem nondegenerate_restrict_of_radSub_eq_bot (halt : ω.IsAlt) {U : Submodule F V}
    (h : radSub ω U = ⊥) : (ω.restrict U).Nondegenerate := by
  have key : ∀ x : U, (∀ y : U, ω x y = 0) → x = 0 := fun x hx => by
    have : (x : V) ∈ radSub ω U := ⟨x.2, fun u' hu' => hx ⟨u', hu'⟩⟩
    rw [h] at this
    exact Subtype.ext ((Submodule.mem_bot F).mp this)
  refine ⟨fun x hx => key x hx, fun y hy => key y fun x => ?_⟩
  have := hy x
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at this ⊢
  rw [← halt.neg_eq, this, neg_zero]

/-- In dimension `1`, an alternating form vanishes. -/
theorem bilinForm_eq_zero_of_finrank_one {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (h1 : finrank F U = 1) (β : LinearMap.BilinForm F U)
    (hβ : β.IsAlt) (x y : U) : β x y = 0 := by
  let b := Module.finBasisOfFinrankEq F U h1
  have hz : ∀ z, z = b.repr z 0 • b 0 := fun z => by
    conv_lhs => rw [← b.sum_repr z]
    rw [Fin.sum_univ_one]
  rw [hz x, hz y, map_smul, map_smul, LinearMap.smul_apply, hβ.self_eq_zero, smul_zero,
    smul_zero]

/-- **In dimension `3`, an alternating form is degenerate**: with `a = β(b₀,b₁)`,
`c = β(b₀,b₂)`, `d = β(b₁,b₂)`, the vector `d b₀ - c b₁ + a b₂` is in the radical. -/
theorem exists_radical_of_finrank_three {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (h3 : finrank F U = 3) (β : LinearMap.BilinForm F U)
    (hβ : β.IsAlt) : ∃ z : U, z ≠ 0 ∧ ∀ y, β z y = 0 := by
  let b := Module.finBasisOfFinrankEq F U h3
  have hz : ∀ z, (∀ i, β z (b i) = 0) → ∀ y, β z y = 0 := fun z hz y => by
    have : β z = 0 := b.ext fun i => by rw [hz i, LinearMap.zero_apply]
    rw [this, LinearMap.zero_apply]
  have e10 : β (b 1) (b 0) = -β (b 0) (b 1) := (hβ.neg_eq _ _).symm
  have e20 : β (b 2) (b 0) = -β (b 0) (b 2) := (hβ.neg_eq _ _).symm
  have e21 : β (b 2) (b 1) = -β (b 1) (b 2) := (hβ.neg_eq _ _).symm
  by_cases h0 : β (b 0) (b 1) = 0 ∧ β (b 0) (b 2) = 0 ∧ β (b 1) (b 2) = 0
  · refine ⟨b 0, b.ne_zero 0, hz _ fun i => ?_⟩
    fin_cases i
    · exact hβ.self_eq_zero _
    · exact h0.1
    · exact h0.2.1
  · refine ⟨β (b 1) (b 2) • b 0 - β (b 0) (b 2) • b 1 + β (b 0) (b 1) • b 2, ?_,
      hz _ fun i => ?_⟩
    · intro h
      apply h0
      have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
        ![β (b 1) (b 2), -β (b 0) (b 2), β (b 0) (b 1)] (by
          rw [Fin.sum_univ_three, ← h]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, neg_smul]
          abel)
      refine ⟨by simpa using hli 2, by simpa using hli 1, by simpa using hli 0⟩
    · have key : ∀ i : Fin 3, β (β (b 1) (b 2) • b 0 - β (b 0) (b 2) • b 1 +
          β (b 0) (b 1) • b 2) (b i) = β (b 1) (b 2) * β (b 0) (b i) -
          β (b 0) (b 2) * β (b 1) (b i) + β (b 0) (b 1) * β (b 2) (b i) := fun i => by
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul]
      rw [key]
      fin_cases i
      · change β (b 1) (b 2) * β (b 0) (b 0) - β (b 0) (b 2) * β (b 1) (b 0) +
          β (b 0) (b 1) * β (b 2) (b 0) = 0
        rw [hβ.self_eq_zero, e10, e20]; ring
      · change β (b 1) (b 2) * β (b 0) (b 1) - β (b 0) (b 2) * β (b 1) (b 1) +
          β (b 0) (b 1) * β (b 2) (b 1) = 0
        rw [hβ.self_eq_zero, e21]; ring
      · change β (b 1) (b 2) * β (b 0) (b 2) - β (b 0) (b 2) * β (b 1) (b 2) +
          β (b 0) (b 1) * β (b 2) (b 2) = 0
        rw [hβ.self_eq_zero]; ring

theorem radSub_eq_self_of_finrank_one (halt : ω.IsAlt) {U : Submodule F V}
    [FiniteDimensional F U] (h1 : finrank F U = 1) : radSub ω U = U :=
  le_antisymm (radSub_le U) fun u hu => ⟨hu, fun u' hu' =>
    bilinForm_eq_zero_of_finrank_one h1 (ω.restrict U) (fun x => halt.self_eq_zero (x : V))
      ⟨u, hu⟩ ⟨u', hu'⟩⟩

theorem radSub_ne_bot_of_finrank_three (halt : ω.IsAlt) {U : Submodule F V}
    [FiniteDimensional F U] (h3 : finrank F U = 3) : radSub ω U ≠ ⊥ := by
  obtain ⟨z, hz, hzy⟩ := exists_radical_of_finrank_three h3 (ω.restrict U)
    (fun x => halt.self_eq_zero (x : V))
  intro h
  have : (z : V) ∈ radSub ω U := ⟨z.2, fun u' hu' => hzy ⟨u', hu'⟩⟩
  rw [h] at this
  exact hz (Subtype.ext ((Submodule.mem_bot F).mp this))

/-! ### Injective restrictions -/

/-- Restriction to two invariant subspaces. -/
noncomputable def restrictPairHom (G : Subgroup (V ≃ₗ[F] V)) {U U' : Submodule F V}
    (hU : IsInvariantLin G U) (hU' : IsInvariantLin G U') :
    G →* restrictGroup G U hU × restrictGroup G U' hU' :=
  MonoidHom.prod (restrictHom G U hU).rangeRestrict (restrictHom G U' hU').rangeRestrict

theorem eq_one_of_fix_sup {g : V ≃ₗ[F] V} {U U' : Submodule F V} (hsup : U ⊔ U' = ⊤)
    (h1 : ∀ u ∈ U, g u = u) (h2 : ∀ u ∈ U', g u = u) : g = 1 := by
  have htop : (⊤ : Submodule F V) ≤ LinearMap.eqLocus (g : V →ₗ[F] V) LinearMap.id := by
    rw [← hsup]
    exact sup_le (fun u hu => LinearMap.mem_eqLocus.mpr (h1 u hu))
      (fun u hu => LinearMap.mem_eqLocus.mpr (h2 u hu))
  exact LinearEquiv.ext fun v => LinearMap.mem_eqLocus.mp (htop Submodule.mem_top)

theorem restrictPairHom_injective {G : Subgroup (V ≃ₗ[F] V)} {U U' : Submodule F V}
    (hU : IsInvariantLin G U) (hU' : IsInvariantLin G U') (hsup : U ⊔ U' = ⊤) :
    Function.Injective (restrictPairHom G hU hU') := by
  refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
  have h1 : restrictHom G U hU g = 1 :=
    congrArg (fun x => ((x.1 : restrictGroup G U hU) : U ≃ₗ[F] U)) hg
  have h2 : restrictHom G U' hU' g = 1 :=
    congrArg (fun x => ((x.2 : restrictGroup G U' hU') : U' ≃ₗ[F] U')) hg
  rw [restrictHom_eq_one_iff] at h1 h2
  exact Subtype.ext (eq_one_of_fix_sup hsup h1 h2)

/-- **Restriction to an invariant complement of a totally isotropic invariant subspace is
injective** ([Ser96, proof of Lemma 2.10]: "the pointwise stabilizer of `U` fixes `V`"). -/
theorem restrictHom_injective_of_isotropic (hnd : ω.Nondegenerate)
    {G : Subgroup (V ≃ₗ[F] V)} (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y)
    {I I' : Submodule F V} (hI : IsInvariantLin G I) (hI' : IsInvariantLin G I')
    (hsup : I' ⊔ I = ⊤) (hiso0 : ∀ x ∈ I, ∀ y ∈ I, ω x y = 0) :
    Function.Injective (restrictHom G I' hI') := by
  refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
  rw [restrictHom_eq_one_iff] at hg
  exact Subtype.ext (eq_one_of_isotropic_compl_ws2b ω hnd hsup hiso0 _ (hiso _ g.2)
    (fun v hv => hI _ g.2 v hv) hg)

/-! ### A fixed vector -/

/-- **A fixed vector `v ≠ 0`** with an invariant complement `I'` of `⟨v⟩`: the subspace
`X = I' ∩ ker ω(v, ·)` is invariant, `ω|_X` is nondegenerate, `dim X = dim I' - 1`, and
restriction to `X` is injective. -/
theorem exists_nonsingular_of_fixed (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    {G : Subgroup (V ≃ₗ[F] V)} (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) {v : V}
    (hv : v ≠ 0) (hfix : ∀ g ∈ G, g v = v) {I' : Submodule F V} (hI' : IsInvariantLin G I')
    (hc : IsCompl (Submodule.span F {v}) I') :
    ∃ (X : Submodule F V) (hX : IsInvariantLin G X), radSub ω X = ⊥ ∧
      Function.Injective (restrictHom G X hX) ∧
      (∀ [FiniteDimensional F V], finrank F X + 1 = finrank F I') := by
  set X : Submodule F V := I' ⊓ LinearMap.ker (ω v) with hXdef
  have hvI' : v ∉ I' := fun h => hv ((Submodule.disjoint_def.mp hc.disjoint) v
    (Submodule.mem_span_singleton_self v) h)
  -- a vector `y ∈ I'` with `ω v y = 1`
  obtain ⟨y, hyI', hy⟩ : ∃ y ∈ I', ω v y = 1 := by
    by_contra hno
    push Not at hno
    have hall : ∀ w ∈ I', ω v w = 0 := by
      intro w hw
      by_contra hw0
      apply hno ((ω v w)⁻¹ • w) (I'.smul_mem _ hw)
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw0]
    apply hv
    refine hnd.1 v fun w => ?_
    have hw : w ∈ Submodule.span F {v} ⊔ I' := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, i, hi, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [map_add, map_smul, halt.self_eq_zero, smul_zero, zero_add, hall i hi]
  -- decomposition `w = a v + x + t y`
  have hdec : ∀ w, ∃ (a t : F) (x : V), x ∈ X ∧ w = a • v + x + t • y := by
    intro w
    have hw : w ∈ Submodule.span F {v} ⊔ I' := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a', ha, i, hi, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
    refine ⟨a, ω v i, i - ω v i • y, ⟨I'.sub_mem hi (I'.smul_mem _ hyI'), ?_⟩, by abel⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hy, smul_eq_mul, mul_one,
      sub_self]
  have hvx : ∀ x ∈ X, ω x v = 0 := fun x hx => by
    rw [← halt.neg_eq, (LinearMap.mem_ker.mp hx.2), neg_zero]
  -- `X` is nonsingular
  have hrad : radSub ω X = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [Submodule.mem_bot]
    have hxv : ω v x = 0 := LinearMap.mem_ker.mp (radSub_le X hx).2
    set c := ω x y with hcdef
    have hzero : x - c • v = 0 := by
      refine hnd.1 _ fun w => ?_
      obtain ⟨a, t, x', hx', rfl⟩ := hdec w
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hvx x (radSub_le X hx), hx.2 x' hx',
        halt.self_eq_zero, LinearMap.mem_ker.mp hx'.2, hy, ← hcdef]
      ring
    have hxI' : x ∈ I' := (radSub_le X hx).1
    have hcv : c • v ∈ I' := (sub_eq_zero.mp hzero) ▸ hxI'
    have hc0 : c = 0 := by
      by_contra h
      exact hvI' (by simpa [h] using I'.smul_mem c⁻¹ hcv)
    rw [sub_eq_zero.mp hzero, hc0, zero_smul]
  have hXinv : IsInvariantLin G X := by
    intro g hg x hx
    refine ⟨hI' g hg x hx.1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hfix g hg, hiso g hg]
    exact hx.2
  refine ⟨X, hXinv, hrad, ?_, ?_⟩
  · refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
    rw [restrictHom_eq_one_iff] at hg
    have hgy : (g : V ≃ₗ[F] V) y = y := by
      have hd : (g : V ≃ₗ[F] V) y - y ∈ X := by
        refine ⟨I'.sub_mem (hI' g g.2 y hyI') hyI', ?_⟩
        have hvg : ω v ((g : V ≃ₗ[F] V) y) = ω v y := by
          conv_lhs => rw [← hfix g g.2]
          exact hiso g g.2 v y
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hvg, sub_self]
      have : (g : V ≃ₗ[F] V) y - y ∈ radSub ω X := by
        refine ⟨hd, fun x hx => ?_⟩
        have hxg : ω x ((g : V ≃ₗ[F] V) y) = ω x y := by
          conv_lhs => rw [← hg x hx]
          exact hiso g g.2 x y
        rw [← halt.neg_eq, map_sub, hxg, sub_self, neg_zero]
      rw [hrad, Submodule.mem_bot, sub_eq_zero] at this
      exact this
    refine Subtype.ext (LinearEquiv.ext fun w => ?_)
    obtain ⟨a, t, x, hx, rfl⟩ := hdec w
    rw [map_add, map_add, map_smul, map_smul, hfix g g.2, hg x hx, hgy]
    rfl
  · intro _
    let f : I' →ₗ[F] F := (ω v).domRestrict I'
    have hsurj : Function.Surjective f := fun c => ⟨⟨c • y, I'.smul_mem c hyI'⟩, by
      simp [f, hy]⟩
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
    have hker : finrank F (LinearMap.ker f) = finrank F X := by
      refine LinearEquiv.finrank_eq
        { toFun := fun x => ⟨x.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    omega

end Forms

/-! ### Two blocks -/

section TwoBlocksForm

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {ω : LinearMap.BilinForm F V}

/-- **Two blocks** of a system of imprimitivity of an irreducible isometry group are both
totally isotropic or both nonsingular ([Ser96, proof of Lemma 2.11]: "since
`⟨rad(U), rad(V)⟩` is an invariant subspace"). -/
theorem two_blocks_isotropic_or_nonsingular {G : Subgroup (V ≃ₗ[F] V)}
    (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) (hirr : IsIrreducibleLin G)
    {W : Fin 2 → Submodule F V} (hB : IsBlockFamily G W) :
    (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, ω x y = 0) ∨ (∀ i, radSub ω (W i) = ⊥) := by
  have hinv : IsInvariantLin G (radSub ω (W 0) ⊔ radSub ω (W 1)) := by
    intro g hg x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have hmem : ∀ i, ∀ u ∈ radSub ω (W i), g u ∈ radSub ω (W 0) ⊔ radSub ω (W 1) := by
      intro i u hu
      have := mem_radSub_of_map (hiso g hg) (hB.map_eq_blockPerm ⟨g, hg⟩ i) hu
      rcases (by omega : (hB.blockPerm ⟨g, hg⟩ i : ℕ) = 0 ∨
          (hB.blockPerm ⟨g, hg⟩ i : ℕ) = 1) with h | h
      · have h' : hB.blockPerm ⟨g, hg⟩ i = 0 := Fin.ext h
        rw [h'] at this
        exact Submodule.mem_sup_left this
      · have h' : hB.blockPerm ⟨g, hg⟩ i = 1 := Fin.ext h
        rw [h'] at this
        exact Submodule.mem_sup_right this
    rw [map_add]
    exact Submodule.add_mem _ (hmem 0 a ha) (hmem 1 b hb)
  rcases hirr.2 _ hinv with h | h
  · right
    intro i
    refine eq_bot_iff.mpr ?_
    rw [← h]
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  · left
    have hd : Disjoint (W 0) (W 1) := hB.indep.pairwiseDisjoint (by decide)
    have hfull : ∀ i, W i ≤ radSub ω (W i) := by
      intro i w hw
      have hw' : w ∈ radSub ω (W 0) ⊔ radSub ω (W 1) := h ▸ Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw'
      have ha' := radSub_le _ ha
      have hb' := radSub_le _ hb
      fin_cases i
      · have : b = 0 := (Submodule.disjoint_def.mp hd) b
          (by simpa using (W 0).sub_mem hw ha') hb'
        rw [this, add_zero]; exact ha
      · have : a = 0 := (Submodule.disjoint_def.mp hd) a ha'
          (by simpa using (W 1).sub_mem hw hb')
        rw [this, zero_add]; exact hb
    intro i x hx y hy
    exact (hfull i hx).2 y hy

end TwoBlocksForm

end ShortestVectorLIP.HM16
