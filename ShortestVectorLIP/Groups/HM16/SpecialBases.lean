import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# [HM16, §3] for `q = 3`: special bases and strong bases (M5, workstream WS4)

This file proves two interfaces of `Groups/HM16/Interfaces.lean`:

* `hm16Thm31Q3_of : MaxPrimitiveStructure → HM16Thm31Q3`, [HM16, Theorem 3.1(2)] for `q = 3`.
  The source checks the primitive case with GAP; here it is proved by hand
  (`docs/notes/M5-plan.md`, §3.6). If `K ≤ GL(3, 3)` fixes a line, (a) holds with that line
  last; if it fixes a plane, (b) holds; a system of imprimitivity in dimension `3` either has a
  block that is the only one of its dimension (hence an invariant line or plane) or consists of
  three lines, which give (a). Otherwise `K` is primitive. Then a maximal solvable primitive
  overgroup `M` carries `SeressData` with `a = 3`, `e = 1` (since `q ∣ e` forces
  `q ∣ 3^a - 1`), so `A = B = C` and `|M / C| ∣ 3`. An element `g ∈ M` fixing two independent
  lines has `g²` fixing a plane pointwise, so `g² ∈ C` by the fixed-point bound `|C_V(h)|² ≤ |V|`
  for `h ∉ C`; with `g³ ∈ C` this gives `g ∈ C = A = K^×`, and an element of the field `K`
  with an eigenvector in `𝔽₃` is a scalar. So every basis satisfies (a).
* `hm16StrongBaseQ3_of : HM16Thm31Q3 → HM16StrongBaseQ3`, [HM16, Corollaries 3.2(2) and 3.3]
  for `q = 3`. In dimension at most `2` a frame `e₁, e₂, e₁ + e₂` is a strong base. Otherwise
  a base of size `3` is enlarged to three independent vectors spanning `U` (still a base), the
  stabilizer `N_G(U)` is restricted to `U`, and Theorem 3.1(2) gives a basis `x, y, z` of `U`
  with (a) or (b); then `x, y, x + y + z`, respectively `x, y + x, z + x`, is a strong base.

## References

* [HM16] Z. Halasi and A. Maróti, *The minimal base size for a p-solvable linear group*, Proc.
  Amer. Math. Soc. 144 (2016), 3231–3242; arXiv:1310.5454v3 (Theorem 3.1(2), Corollaries 3.2,
  3.3).
* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemmas 2.2, 2.3).
-/

namespace ShortestVectorLIP.HM16

open Module Submodule

/-! ## Linear algebra helpers -/

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Three independent vectors: a vanishing combination has zero coefficients. -/
theorem sb_coeffs_eq_zero {x y z : V} (h : LinearIndependent F ![x, y, z]) {a b c : F}
    (habc : a • x + b • y + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have := Fintype.linearIndependent_iff.mp h ![a, b, c] (by
    rw [Fin.sum_univ_three]
    simpa using habc)
  exact ⟨this 0, this 1, this 2⟩

/-- Two independent vectors: a vanishing combination has zero coefficients. -/
theorem sb_coeffs_eq_zero_two {x y : V} (h : LinearIndependent F ![x, y]) {a b : F}
    (hab : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have := Fintype.linearIndependent_iff.mp h ![a, b] (by
    rw [Fin.sum_univ_two]
    simpa using hab)
  exact ⟨this 0, this 1⟩

/-- Adding a vector outside the span keeps a family independent; such a vector exists below
the dimension. -/
theorem sb_exists_finCons [FiniteDimensional F V] {m : ℕ} {u : Fin m → V}
    (hu : LinearIndependent F u) (hm : m < finrank F V) :
    ∃ x : V, LinearIndependent F (Fin.cons x u : Fin (m + 1) → V) := by
  have hne : span F (Set.range u) ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_eq_card hu
    rw [htop, finrank_top, Fintype.card_fin] at h1
    omega
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  exact ⟨x, hu.finCons hx⟩

/-- An independent family extends to an independent family of any size up to the dimension
whose span contains the original span. -/
theorem sb_exists_extend [FiniteDimensional F V] {m : ℕ} {u : Fin m → V}
    (hu : LinearIndependent F u) :
    ∀ k : ℕ, m + k ≤ finrank F V → ∃ u' : Fin (m + k) → V, LinearIndependent F u' ∧
      span F (Set.range u) ≤ span F (Set.range u')
  | 0, _ => ⟨u, hu, le_rfl⟩
  | k + 1, hk => by
    obtain ⟨u', hu', hle⟩ := sb_exists_extend hu k (by omega)
    obtain ⟨x, hx⟩ := sb_exists_finCons hu' (by omega)
    refine ⟨Fin.cons x u', hx, hle.trans (span_mono ?_)⟩
    rw [Fin.range_cons]
    exact Set.subset_insert _ _

/-- Three vectors lie in the span of three independent vectors (in dimension at least `3`). -/
theorem sb_exists_independent_three [FiniteDimensional F V] (h3 : 3 ≤ finrank F V)
    (v : Fin 3 → V) :
    ∃ u : Fin 3 → V, LinearIndependent F u ∧ ∀ i, v i ∈ span F (Set.range u) := by
  set S := span F (Set.range v)
  have hS : finrank F S ≤ 3 := (finrank_range_le_card v).trans (by simp)
  let b := finBasisOfFinrankEq F S rfl
  have hb : LinearIndependent F (S.subtype ∘ b) :=
    b.linearIndependent.map' S.subtype S.ker_subtype
  obtain ⟨u', hu', hle⟩ := sb_exists_extend hb (3 - finrank F S) (by omega)
  have hspan : span F (Set.range (S.subtype ∘ b)) = S := by
    rw [Set.range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]
  have e : finrank F S + (3 - finrank F S) = 3 := by omega
  refine ⟨fun i => u' (Fin.cast e.symm i), ?_, fun i => ?_⟩
  · exact hu'.comp _ (Fin.cast_injective _)
  · have hv : v i ∈ span F (Set.range (S.subtype ∘ b)) := by
      rw [hspan]
      exact subset_span ⟨i, rfl⟩
    refine span_mono ?_ (hle hv)
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.cast e j, by simp⟩

/-- A linear automorphism mapping a finite-dimensional subspace into itself stabilizes it. -/
theorem sb_mem_submoduleStabilizer [FiniteDimensional F V] {U : Submodule F V}
    {g : V ≃ₗ[F] V} (h : ∀ v ∈ U, g v ∈ U) : g ∈ submoduleStabilizer U := by
  intro v
  refine ⟨fun hv => ?_, h v⟩
  let f : U →ₗ[F] U := (g : V →ₗ[F] V).restrict h
  have hinj : Function.Injective f := fun a b hab => by
    have := congrArg Subtype.val hab
    exact Subtype.ext (g.injective this)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨g v, hv⟩
  have : g u = g v := congrArg Subtype.val hu
  rw [← g.injective this]
  exact u.2

/-- The scalar `c • id` lies in `scalarSubgroup`. -/
theorem sb_smulOfNeZero_mem (c : F) (hc : c ≠ 0) :
    LinearEquiv.smulOfNeZero F V c hc ∈ scalarSubgroup F V :=
  ⟨c, fun _ => rfl⟩

/-- In a group containing the scalars, an element acting as the scalar `c ≠ 0` on the entries
of a base is the scalar `c`. -/
theorem sb_eq_smul_of_isBaseLin {G : Subgroup (V ≃ₗ[F] V)} (hZ : scalarSubgroup F V ≤ G)
    {k : ℕ} {w : Fin k → V} (hw : IsBaseLin G w) {g : V ≃ₗ[F] V} (hg : g ∈ G) {c : F}
    (hc : c ≠ 0) (hgw : ∀ i, g (w i) = c • w i) : ∀ x, g x = c • x := by
  set s := LinearEquiv.smulOfNeZero F V c⁻¹ (inv_ne_zero hc)
  have hs : s ∈ G := hZ (sb_smulOfNeZero_mem _ _)
  have h1 : s * g = 1 := hw _ (G.mul_mem hs hg) fun i => by
    change c⁻¹ • g (w i) = w i
    rw [hgw i, smul_smul, inv_mul_cancel₀ hc, one_smul]
  intro x
  have hx := congrArg (fun f : V ≃ₗ[F] V => f x) h1
  change c⁻¹ • g x = x at hx
  calc g x = c • (c⁻¹ • g x) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • x := by rw [hx]

/-- An eigenvalue on a nonzero vector of a linear automorphism is nonzero. -/
theorem sb_ne_zero_of_eigen {g : V ≃ₗ[F] V} {x : V} (hx : x ≠ 0) {c : F} (h : g x = c • x) :
    c ≠ 0 := by
  rintro rfl
  rw [zero_smul] at h
  exact hx (g.injective (h.trans (map_zero g).symm))

end Helpers

/-! ## A frame in dimension at most two -/

section Frame

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **In dimension at most `2`**, some triple (a frame) is a strong base of `GL(V)`. -/
theorem sb_exists_frame (h : finrank F V ≤ 2) :
    ∃ w : Fin 3 → V, ∀ g : V ≃ₗ[F] V, (∀ i, ∃ c : F, g (w i) = c • w i) →
      ∃ c : F, ∀ x, g x = c • x := by
  obtain ⟨r, hr⟩ : ∃ r, finrank F V = r := ⟨_, rfl⟩
  let b := finBasisOfFinrankEq F V hr
  rw [hr] at h
  interval_cases r
  · refine ⟨0, fun g _ => ⟨0, fun x => ?_⟩⟩
    have hx : x = 0 := by
      rw [← b.sum_repr x]
      simp
    rw [hx, map_zero, smul_zero]
  · refine ⟨fun _ => b 0, fun g hg => ?_⟩
    obtain ⟨c, hc⟩ := hg 0
    refine ⟨c, fun x => ?_⟩
    rw [← b.sum_repr x, Fin.sum_univ_one, map_smul, hc, smul_comm]
  · refine ⟨![b 0, b 1, b 0 + b 1], fun g hg => ?_⟩
    obtain ⟨c0, hc0⟩ := hg 0
    obtain ⟨c1, hc1⟩ := hg 1
    obtain ⟨c2, hc2⟩ := hg 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hc0 hc1 hc2
    have hli : LinearIndependent F ![b 0, b 1] := by
      have : ![b 0, b 1] = b := by
        funext i
        fin_cases i <;> rfl
      rw [this]
      exact b.linearIndependent
    rw [map_add, hc0, hc1] at hc2
    have h0 : (c0 - c2) • b 0 + (c1 - c2) • b 1 = 0 := by
      calc (c0 - c2) • b 0 + (c1 - c2) • b 1 = c0 • b 0 + c1 • b 1 - c2 • (b 0 + b 1) := by
            module
        _ = 0 := sub_eq_zero.mpr hc2
    obtain ⟨h02, h12⟩ := sb_coeffs_eq_zero_two hli h0
    rw [sub_eq_zero] at h02 h12
    refine ⟨c2, fun x => ?_⟩
    rw [← b.sum_repr x, Fin.sum_univ_two, map_add, map_smul, map_smul, hc0, hc1, h02, h12,
      smul_add, smul_comm c2, smul_comm c2]

end Frame

/-! ## [HM16, Corollary 3.3] for `q = 3` from Theorem 3.1(2) -/

section StrongBase

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **[HM16, Corollary 3.3], case (2/a)**: if `x, y, z` is a base of `G ≥ Z` and every element
of `N_G(U) ∩ N_G(⟨x⟩) ∩ N_G(⟨y⟩)` fixes `⟨z⟩` (`U = ⟨x, y, z⟩`), then `x, y, x + y + z` is a
strong base. -/
theorem sb_isStrongBaseLin_a {G : Subgroup (V ≃ₗ[F] V)} (hZ : scalarSubgroup F V ≤ G)
    {x y z : V} (hli : LinearIndependent F ![x, y, z]) (hbase : IsBaseLin G ![x, y, z])
    (ha : ∀ g ∈ G, (∀ v ∈ span F (Set.range ![x, y, z]), g v ∈ span F (Set.range ![x, y, z])) →
      (∃ a : F, g x = a • x) → (∃ b : F, g y = b • y) → ∃ d : F, g z = d • z) :
    IsStrongBaseLin G ![x, y, x + y + z] := by
  intro g hg hlines
  obtain ⟨a, hga⟩ := hlines 0
  obtain ⟨b, hgb⟩ := hlines 1
  obtain ⟨c, hgc⟩ := hlines 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hga hgb hgc
  have hgz : g z = c • (x + y + z) - a • x - b • y := by
    rw [← hgc, ← hga, ← hgb, map_add, map_add]
    abel
  set U := span F (Set.range ![x, y, z])
  have hxU : x ∈ U := subset_span ⟨0, rfl⟩
  have hyU : y ∈ U := subset_span ⟨1, rfl⟩
  have hzU : z ∈ U := subset_span ⟨2, rfl⟩
  have hmaps : ∀ v ∈ U, g v ∈ U := by
    intro v hv
    have hle : U ≤ U.comap (g : V →ₗ[F] V) := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change g x ∈ U
        rw [hga]
        exact U.smul_mem a hxU
      · change g y ∈ U
        rw [hgb]
        exact U.smul_mem b hyU
      · change g z ∈ U
        rw [hgz]
        exact U.sub_mem (U.sub_mem (U.smul_mem c (U.add_mem (U.add_mem hxU hyU) hzU))
          (U.smul_mem a hxU)) (U.smul_mem b hyU)
    exact hle hv
  obtain ⟨d, hgd⟩ := ha g hg hmaps ⟨a, hga⟩ ⟨b, hgb⟩
  have h0 : (c - a) • x + (c - b) • y + (c - d) • z = 0 := by
    have : c • (x + y + z) - a • x - b • y = d • z := hgz.symm.trans hgd
    calc (c - a) • x + (c - b) • y + (c - d) • z = c • (x + y + z) - a • x - b • y - d • z := by
          module
      _ = 0 := sub_eq_zero.mpr this
  obtain ⟨h1, h2, h3⟩ := sb_coeffs_eq_zero hli h0
  rw [sub_eq_zero] at h1 h2 h3
  have hx0 : x ≠ 0 := hli.ne_zero 0
  have hc : c ≠ 0 := by
    rw [h1]
    exact sb_ne_zero_of_eigen hx0 hga
  refine ⟨c, sb_eq_smul_of_isBaseLin hZ hbase hg hc fun i => ?_⟩
  fin_cases i
  · simpa [h1] using hga
  · simpa [h2] using hgb
  · simpa [h3] using hgd

/-- **[HM16, Corollary 3.3], case (2/b)**: if `x, y, z` is a base of `G ≥ Z` and every element
of `N_G(U)` (`U = ⟨x, y, z⟩`) stabilizes `⟨y, z⟩`, then `x, y + x, z + x` is a strong base. -/
theorem sb_isStrongBaseLin_b {G : Subgroup (V ≃ₗ[F] V)} (hZ : scalarSubgroup F V ≤ G)
    {x y z : V} (hli : LinearIndependent F ![x, y, z]) (hbase : IsBaseLin G ![x, y, z])
    (hb : ∀ g ∈ G, (∀ v ∈ span F (Set.range ![x, y, z]), g v ∈ span F (Set.range ![x, y, z])) →
      ∀ v ∈ span F {y, z}, g v ∈ span F {y, z}) :
    IsStrongBaseLin G ![x, y + x, z + x] := by
  intro g hg hlines
  obtain ⟨a, hga⟩ := hlines 0
  obtain ⟨b, hgb⟩ := hlines 1
  obtain ⟨c, hgc⟩ := hlines 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hga hgb hgc
  have hgy : g y = b • y + (b - a) • x := by
    have : g y = g (y + x) - g x := by rw [map_add]; abel
    rw [this, hgb, hga]
    module
  have hgz : g z = c • z + (c - a) • x := by
    have : g z = g (z + x) - g x := by rw [map_add]; abel
    rw [this, hgc, hga]
    module
  set U := span F (Set.range ![x, y, z])
  have hxU : x ∈ U := subset_span ⟨0, rfl⟩
  have hyU : y ∈ U := subset_span ⟨1, rfl⟩
  have hzU : z ∈ U := subset_span ⟨2, rfl⟩
  have hmaps : ∀ v ∈ U, g v ∈ U := by
    intro v hv
    have hle : U ≤ U.comap (g : V →ₗ[F] V) := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change g x ∈ U
        rw [hga]
        exact U.smul_mem a hxU
      · change g y ∈ U
        rw [hgy]
        exact U.add_mem (U.smul_mem b hyU) (U.smul_mem _ hxU)
      · change g z ∈ U
        rw [hgz]
        exact U.add_mem (U.smul_mem c hzU) (U.smul_mem _ hxU)
    exact hle hv
  have hyS : g y ∈ span F {y, z} := hb g hg hmaps y (subset_span (by simp))
  have hzS : g z ∈ span F {y, z} := hb g hg hmaps z (subset_span (by simp))
  obtain ⟨s, t, hst⟩ := mem_span_pair.mp hyS
  obtain ⟨s', t', hst'⟩ := mem_span_pair.mp hzS
  have e1 : (b - a) • x + (b - s) • y + (0 - t) • z = 0 := by
    rw [hgy] at hst
    calc (b - a) • x + (b - s) • y + (0 - t) • z = b • y + (b - a) • x - (s • y + t • z) := by
          module
      _ = 0 := sub_eq_zero.mpr hst.symm
  have e2 : (c - a) • x + (0 - s') • y + (c - t') • z = 0 := by
    rw [hgz] at hst'
    calc (c - a) • x + (0 - s') • y + (c - t') • z = c • z + (c - a) • x - (s' • y + t' • z) := by
          module
      _ = 0 := sub_eq_zero.mpr hst'.symm
  obtain ⟨hab, -, -⟩ := sb_coeffs_eq_zero hli e1
  obtain ⟨hac, -, -⟩ := sb_coeffs_eq_zero hli e2
  rw [sub_eq_zero] at hab hac
  have hx0 : x ≠ 0 := hli.ne_zero 0
  have ha0 : a ≠ 0 := sb_ne_zero_of_eigen hx0 hga
  refine ⟨a, sb_eq_smul_of_isBaseLin hZ hbase hg ha0 fun i => ?_⟩
  fin_cases i
  · simpa using hga
  · simpa [hab] using hgy
  · simpa [hac] using hgz


/-- **[HM16, Corollary 3.3] for `q = 3`** (`HM16StrongBaseQ3`), from [HM16, Theorem 3.1(2)] for
`q = 3` (`HM16Thm31Q3`), through [HM16, Corollary 3.2(2)]. -/
theorem hm16StrongBaseQ3_of (h31 : HM16Thm31Q3) : HM16StrongBaseQ3 := by
  intro V _ _ _ G hG hZ ⟨v, hv⟩
  by_cases hd : finrank (ZMod 3) V ≤ 2
  · obtain ⟨w, hw⟩ := sb_exists_frame hd
    exact ⟨w, fun g _ hg => hw g hg⟩
  rw [not_le] at hd
  -- Three independent vectors whose span `U` contains the base: their span is fixed only by `1`.
  obtain ⟨u, hu, hvu⟩ := sb_exists_independent_three (F := ZMod 3) (by omega) v
  set U := span (ZMod 3) (Set.range u) with hUdef
  have hbaseU : ∀ g ∈ G, (∀ x ∈ U, g x = x) → g = 1 := fun g hg hfix =>
    hv g hg fun i => hfix _ (hvu i)
  have hUdim : finrank (ZMod 3) U = 3 := by rw [finrank_span_eq_card hu, Fintype.card_fin]
  -- The restriction `K` of `N_G(U)` to `U`.
  set G' := G ⊓ submoduleStabilizer U with hG'def
  have hU : IsInvariantLin G' U := fun g hg x hx => (hg.2 x).2 hx
  have : Group.IsSolvable G' :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective inf_le_left)
  set K := restrictGroup G' U hU with hKdef
  have hK : Group.IsSolvable K := isSolvable_restrictGroup hU
  have hu0 : (⟨u 0, subset_span ⟨0, rfl⟩⟩ : U) ≠ 0 := fun h0 =>
    hu.ne_zero 0 (congrArg Subtype.val h0)
  have hZK : scalarSubgroup (ZMod 3) U ≤ K := by
    rintro z ⟨c, hc⟩
    have hc0 : c ≠ 0 := sb_ne_zero_of_eigen hu0 (hc _)
    refine ⟨⟨LinearEquiv.smulOfNeZero _ V c hc0, hZ (sb_smulOfNeZero_mem c hc0), fun x => ?_⟩, ?_⟩
    · exact U.smul_mem_iff hc0
    · refine LinearEquiv.ext fun x => Subtype.ext ?_
      rw [restrictHom_apply, hc]
      rfl
  -- Membership in `N_G(U)` and the restricted element.
  have hstab : ∀ g ∈ G, (∀ x ∈ U, g x ∈ U) → g ∈ G' := fun g hg hmaps =>
    ⟨hg, sb_mem_submoduleStabilizer hmaps⟩
  rcases h31 U hUdim K hK hZK with ⟨w, hw, ha⟩ | ⟨w, hw, hb⟩ <;>
  · have hli : LinearIndependent (ZMod 3) ![(w 0 : V), (w 1 : V), (w 2 : V)] := by
      have h1 := hw.map' U.subtype U.ker_subtype
      have : ![(w 0 : V), (w 1 : V), (w 2 : V)] = U.subtype ∘ w := by
        funext i
        fin_cases i <;> rfl
      rw [this]
      exact h1
    have hspan : span (ZMod 3) (Set.range ![(w 0 : V), (w 1 : V), (w 2 : V)]) = U := by
      have htop : span (ZMod 3) (Set.range w) = ⊤ :=
        hw.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hUdim])
      have : ![(w 0 : V), (w 1 : V), (w 2 : V)] = U.subtype ∘ w := by
        funext i
        fin_cases i <;> rfl
      rw [this, Set.range_comp, ← map_span, htop, Submodule.map_top, range_subtype]
    have hbase : IsBaseLin G ![(w 0 : V), (w 1 : V), (w 2 : V)] := by
      intro g hg hfix
      refine hbaseU g hg fun x hx => ?_
      rw [← hspan] at hx
      have hle : span (ZMod 3) (Set.range ![(w 0 : V), (w 1 : V), (w 2 : V)]) ≤
          fixedSpace g := by
        refine span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact mem_fixedSpace.mpr (hfix i)
      exact mem_fixedSpace.mp (hle hx)
    first
    | refine ⟨_, sb_isStrongBaseLin_a hZ hli hbase fun g hg hmaps ⟨a, hga⟩ ⟨b, hgb⟩ => ?_⟩
      rw [hspan] at hmaps
      have hg' := hstab g hg hmaps
      obtain ⟨d, hd⟩ := ha (restrictHom G' U hU ⟨g, hg'⟩) ⟨⟨g, hg'⟩, rfl⟩
        ⟨a, Subtype.ext (by rw [restrictHom_apply]; exact hga)⟩
        ⟨b, Subtype.ext (by rw [restrictHom_apply]; exact hgb)⟩
      refine ⟨d, ?_⟩
      have := congrArg Subtype.val hd
      rwa [restrictHom_apply] at this
    | refine ⟨_, sb_isStrongBaseLin_b hZ hli hbase fun g hg hmaps => ?_⟩
      rw [hspan] at hmaps
      have hg' := hstab g hg hmaps
      have hpair : span (ZMod 3) {(w 1 : V), (w 2 : V)} =
          (span (ZMod 3) {w 1, w 2}).map U.subtype := by
        rw [map_span, Set.image_pair]
        rfl
      intro x hx
      rw [hpair] at hx ⊢
      obtain ⟨p, hp, rfl⟩ := hx
      refine ⟨restrictHom G' U hU ⟨g, hg'⟩ p, hb _ ⟨⟨g, hg'⟩, rfl⟩ p hp, ?_⟩
      rw [subtype_apply, restrictHom_apply]
      rfl

end StrongBase

/-! ## [HM16, Theorem 3.1(2)] for `q = 3` -/

section Thm31

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

/-- A line: a nonzero vector of which every element is a multiple. -/
theorem sb_exists_gen_of_finrank_eq_one {W : Submodule (ZMod 3) V}
    (hW : finrank (ZMod 3) W = 1) : ∃ w ∈ W, w ≠ 0 ∧ ∀ p ∈ W, ∃ c : ZMod 3, p = c • w := by
  let b := finBasisOfFinrankEq (ZMod 3) W hW
  refine ⟨b 0, (b 0).2, fun h0 => b.ne_zero 0 (Subtype.ext h0), fun p hp => ?_⟩
  refine ⟨b.repr ⟨p, hp⟩ 0, ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)
  rw [Fin.sum_univ_one] at this
  exact this.symm

omit [FiniteDimensional (ZMod 3) V] in
/-- Disjoint blocks: an element mapping a nonzero vector of block `i` into block `j` maps the
whole block `i` onto block `j`. -/
theorem sb_map_block_eq {K : Subgroup (V ≃ₗ[ZMod 3] V)} {k : ℕ} {W : Fin k → Submodule (ZMod 3) V}
    (hW : IsImprimitivitySystem K W) {g : V ≃ₗ[ZMod 3] V} (hg : g ∈ K) {i j : Fin k} {v : V}
    (hv : v ∈ W i) (hv0 : v ≠ 0) (hgv : g v ∈ W j) : (W i).map (g : V →ₗ[ZMod 3] V) = W j := by
  obtain ⟨j', hj'⟩ := hW.perm g hg i
  have hmem : g v ∈ W j' := hj' ▸ mem_map_of_mem hv
  by_cases h : j' = j
  · rw [hj', h]
  · exfalso
    have hd := hW.indep.pairwiseDisjoint h
    have : g v ∈ W j' ⊓ W j := ⟨hmem, hgv⟩
    rw [hd.eq_bot, mem_bot] at this
    exact hv0 (g.injective (this.trans (map_zero g).symm))

/-- `finrank (A ⊔ B) = finrank A + finrank B` for disjoint subspaces. -/
theorem sb_finrank_sup_of_disjoint {A B : Submodule (ZMod 3) V} (h : Disjoint A B) :
    finrank (ZMod 3) ↥(A ⊔ B) = finrank (ZMod 3) A + finrank (ZMod 3) B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h.eq_bot, finrank_bot, add_zero] at this
  exact this

/-- **The imprimitive case of [HM16, Theorem 3.1(2)] for `q = 3`**: if `K ≤ GL(3, 3)` has a
system of imprimitivity but no invariant plane, the blocks are three lines, which give (a). (A
block of dimension `2` would be the only one of its dimension, hence invariant.) -/
theorem sb_thm31_imprimitive (hdim : finrank (ZMod 3) V = 3) {K : Subgroup (V ≃ₗ[ZMod 3] V)}
    (h2 : ¬ ∃ W : Submodule (ZMod 3) V, IsInvariantLin K W ∧ finrank (ZMod 3) W = 2)
    {k : ℕ} {W : Fin k → Submodule (ZMod 3) V} (hW : IsImprimitivitySystem K W) :
    ∃ v : Fin 3 → V, LinearIndependent (ZMod 3) v ∧ ∀ g ∈ K,
      (∃ c : ZMod 3, g (v 0) = c • v 0) → (∃ c : ZMod 3, g (v 1) = c • v 1) →
        ∃ c : ZMod 3, g (v 2) = c • v 2 := by
  have hpos : ∀ i, 1 ≤ finrank (ZMod 3) (W i) := fun i => by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact hW.ne_bot i
  have hsum : ∀ i j, i ≠ j → finrank (ZMod 3) (W i) + finrank (ZMod 3) (W j) ≤ 3 := by
    intro i j hij
    rw [← sb_finrank_sup_of_disjoint (hW.indep.pairwiseDisjoint hij)]
    exact (Submodule.finrank_le _).trans hdim.le
  have hk3 : k ≤ 3 := by
    have := hW.indep.subtype_ne_bot_le_finrank
    rw [hdim, Fintype.card_subtype, Finset.filter_true_of_mem fun i _ => hW.ne_bot i,
      Finset.card_univ, Fintype.card_fin] at this
    exact this
  -- No block has dimension `≥ 2`: it would be the only one, hence invariant.
  have hle1 : ∀ i, finrank (ZMod 3) (W i) ≤ 1 := by
    intro i
    by_contra hi
    rw [not_le] at hi
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
      by_contra hne
      push Not at hne
      have : Fintype.card (Fin k) ≤ 1 := Fintype.card_le_one_iff.mpr fun a b =>
        (hne a).trans (hne b).symm
      rw [Fintype.card_fin] at this
      exact absurd hW.two_le (by omega)
    have hinv : IsInvariantLin K (W i) := by
      intro g hg v hv
      obtain ⟨j', hj'⟩ := hW.perm g hg i
      have hj'i : j' = i := by
        by_contra hne
        have h1' := hsum i j' (Ne.symm hne)
        have h2' : finrank (ZMod 3) (W j') = finrank (ZMod 3) (W i) := by
          rw [← hj', LinearEquiv.finrank_map_eq]
        omega
      rw [← hj'i, ← hj']
      exact mem_map_of_mem hv
    exact h2 ⟨W i, hinv, by have := hsum i j (Ne.symm hj); have := hpos j; omega⟩
  -- Hence all blocks are lines, and there are three of them.
  have hk : k = 3 := by
    refine le_antisymm hk3 ?_
    by_contra hk2
    have hk2' : k = 2 := by have := hW.two_le; omega
    subst hk2'
    have htop : (⊤ : Submodule (ZMod 3) V) ≤ W 0 ⊔ W 1 := by
      rw [← hW.sup_eq]
      refine iSup_le fun i => ?_
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    have := (Submodule.finrank_mono htop).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rw [finrank_top, hdim] at this
    have := hle1 0
    have := hle1 1
    omega
  subst hk
  have hline : ∀ i, ∃ w ∈ W i, w ≠ 0 ∧ ∀ p ∈ W i, ∃ c : ZMod 3, p = c • w := fun i =>
    sb_exists_gen_of_finrank_eq_one (le_antisymm (hle1 i) (hpos i))
  choose w hwW hw0 hwgen using hline
  refine ⟨w, hW.indep.linearIndependent W hwW hw0, fun g hg ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  have hg0 : (W 0).map (g : V →ₗ[ZMod 3] V) = W 0 :=
    sb_map_block_eq hW hg (hwW 0) (hw0 0) (ha ▸ (W 0).smul_mem a (hwW 0))
  have hg1 : (W 1).map (g : V →ₗ[ZMod 3] V) = W 1 :=
    sb_map_block_eq hW hg (hwW 1) (hw0 1) (hb ▸ (W 1).smul_mem b (hwW 1))
  obtain ⟨j, hj⟩ := hW.perm g hg 2
  have hinj := map_injective_of_injective (f := (g : V →ₗ[ZMod 3] V)) g.injective
  have hne : ∀ i, i ≠ (2 : Fin 3) → (W 2).map (g : V →ₗ[ZMod 3] V) ≠ (W i).map
      (g : V →ₗ[ZMod 3] V) := fun i hi h => by
    have hd : Disjoint (W 2) (W i) := hW.indep.pairwiseDisjoint hi.symm
    rw [hinj h] at hd
    exact hW.ne_bot i (disjoint_self.mp hd)
  have hj2 : j = 2 := by
    fin_cases j
    · exact absurd (hj.trans hg0.symm) (hne 0 (by decide))
    · exact absurd (hj.trans hg1.symm) (hne 1 (by decide))
    · rfl
  subst hj2
  obtain ⟨d, hd⟩ := hwgen 2 (g (w 2)) (hj ▸ mem_map_of_mem (hwW 2))
  exact ⟨d, hd⟩

end Thm31

section Thm31Primitive

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

/-- Nonzero elements of `𝔽₃` square to `1`. -/
theorem sb_sq_eq_one_zmod3 : ∀ a : ZMod 3, a ≠ 0 → a ^ 2 = 1 := by decide

/-- **The primitive case of [HM16, Theorem 3.1(2)] for `q = 3`**: in a maximal solvable primitive
`M ≤ GL(3, 3)`, an element fixing two independent lines is a scalar. -/
theorem sb_thm31_primitive_core (hS : MaxPrimitiveStructure) (hdim : finrank (ZMod 3) V = 3)
    {M : Subgroup (V ≃ₗ[ZMod 3] V)} (hM : IsMaxSolvablePrimitive M) {g : V ≃ₗ[ZMod 3] V}
    (hg : g ∈ M) {x y : V} (hxy : LinearIndependent (ZMod 3) ![x, y]) {a b : ZMod 3}
    (ha : g x = a • x) (hb : g y = b • y) : ∀ v, g v = a • v := by
  have : Finite V := Module.finite_of_finite (ZMod 3)
  obtain ⟨D, hCB, hFP⟩ := hS 3 V M hM
  -- `a = 3`, `e = 1`.
  have hae : D.a * D.e = 3 := D.finrank_eq ▸ hdim
  have he : D.e = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (Dvd.intro_left _ hae) with h | h
    · exact h
    · exfalso
      have ha1 : D.a = 1 := by rw [h] at hae; omega
      have := D.prime_dvd 3 Nat.prime_three (by simp [h])
      rw [ha1] at this
      norm_num at this
  have hA3 : D.a = 3 := by rw [he, mul_one] at hae; exact hae
  -- `A = B = C`.
  have hAB : D.A = D.B :=
    Subgroup.eq_of_le_of_card_ge D.A_le_B (by rw [D.card_B, he]; simp)
  have hBC : D.B = D.C := by
    refine Subgroup.eq_of_le_of_card_ge D.B_le_C ?_
    have := hCB (fun _ => 0) (by intro q hq; rw [he, Nat.primeFactors_one] at hq; simp at hq)
    rwa [he, Nat.primeFactors_one, Finset.prod_empty, one_mul] at this
  -- `g³ ∈ C` for `g ∈ M`, since `|M / C| ∣ 3`.
  have hcube : ∀ h ∈ M, h ^ 3 ∈ D.C := by
    intro h hh
    let C' : Subgroup M := D.C.subgroupOf M
    have hC'n : C'.Normal := ⟨fun n hn m => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact D.C_normal m m.2 n hn⟩
    have hcard : Nat.card C' = Nat.card D.C :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.C_le_G).toEquiv
    have hQ : Nat.card (M ⧸ C') ∣ 3 := by
      have h1 := D.index_dvd
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup C', hcard, hA3] at h1
      exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos h1
    obtain ⟨m, hm⟩ := hQ
    have h3 : ((⟨h, hh⟩ : M) : M ⧸ C') ^ 3 = 1 := by
      rw [congrArg (((⟨h, hh⟩ : M) : M ⧸ C') ^ ·) hm, pow_mul, pow_card_eq_one', one_pow]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h3
    exact h3
  -- `g²` fixes the plane `⟨x, y⟩` pointwise, so `g² ∈ C`.
  have hx0 : x ≠ 0 := hxy.ne_zero 0
  have hy0 : y ≠ 0 := hxy.ne_zero 1
  have ha0 : a ≠ 0 := sb_ne_zero_of_eigen hx0 ha
  have hb0 : b ≠ 0 := sb_ne_zero_of_eigen hy0 hb
  have hsq : ∀ z : V, ∀ c : ZMod 3, c ≠ 0 → g z = c • z → (g ^ 2) z = z := by
    intro z c hc hz
    rw [pow_two]
    change g (g z) = z
    rw [hz, map_smul, hz, smul_smul, ← pow_two, sb_sq_eq_one_zmod3 c hc, one_smul]
  have hspan : span (ZMod 3) (Set.range ![x, y]) ≤ fixedSpace (g ^ 2) := by
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact mem_fixedSpace.mpr (hsq x a ha0 ha)
    · exact mem_fixedSpace.mpr (hsq y b hb0 hb)
  have hcardV : Nat.card V = 27 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod, hdim]; norm_num
  have hcardS : Nat.card (span (ZMod 3) (Set.range ![x, y])) = 9 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod, finrank_span_eq_card hxy,
      Fintype.card_fin]; norm_num
  have hg2C : g ^ 2 ∈ D.C := by
    by_contra hnot
    have h1 := hFP.2.2.1 (g ^ 2) (M.pow_mem hg 2) hnot
    have h2 : 9 ≤ Nat.card (fixedSpace (g ^ 2)) := by
      rw [← hcardS]
      exact Nat.card_le_card_of_injective (inclusion hspan) (inclusion_injective hspan)
    rw [hcardV] at h1
    nlinarith
  -- Hence `g ∈ C = A`, and `a⁻¹ g ∈ A` fixes `x ≠ 0`, so `a⁻¹ g = 1`.
  have hgC : g ∈ D.C := by
    have : g = g ^ 3 * (g ^ 2)⁻¹ := by group
    rw [this]
    exact D.C.mul_mem (hcube g hg) (D.C.inv_mem hg2C)
  have hgA : g ∈ D.A := by rw [hAB, hBC]; exact hgC
  set s := LinearEquiv.smulOfNeZero (ZMod 3) V a⁻¹ (inv_ne_zero ha0)
  have hsA : s ∈ D.A := by
    rw [D.mem_A]
    have : (s : Module.End (ZMod 3) V) = algebraMap (ZMod 3) (Module.End (ZMod 3) V) a⁻¹ := by
      ext v
      rfl
    rw [this]
    exact D.K.algebraMap_mem _
  have hsg : s * g = 1 := by
    by_contra hne
    have hbot := D.fixedSpace_eq_bot_of_mem_A (D.A.mul_mem hsA hgA) hne
    have : x ∈ fixedSpace (s * g) := by
      rw [mem_fixedSpace]
      change a⁻¹ • g x = x
      rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [hbot, mem_bot] at this
    exact hx0 this
  intro v
  have hv := congrArg (fun f : V ≃ₗ[ZMod 3] V => f v) hsg
  change a⁻¹ • g v = v at hv
  calc g v = a • (a⁻¹ • g v) := by rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
    _ = a • v := by rw [hv]

/-- **[HM16, Theorem 3.1(2)] for `q = 3`** (`HM16Thm31Q3`), from the structure of maximal
solvable primitive groups (`MaxPrimitiveStructure`), without GAP. -/
theorem hm16Thm31Q3_of (hS : MaxPrimitiveStructure) : HM16Thm31Q3 := by
  intro V _ _ _ hdim K hK hZ
  -- An invariant line gives (a).
  by_cases h1 : ∃ W : Submodule (ZMod 3) V, IsInvariantLin K W ∧ finrank (ZMod 3) W = 1
  · obtain ⟨W, hW, hW1⟩ := h1
    obtain ⟨w, hwW, hw0, hwgen⟩ := sb_exists_gen_of_finrank_eq_one hW1
    have hw : LinearIndependent (ZMod 3) ![w] := linearIndependent_unique_iff.mpr hw0
    obtain ⟨y, hy⟩ := sb_exists_finCons hw (by omega)
    obtain ⟨x, hx⟩ := sb_exists_finCons hy (by omega)
    refine Or.inl ⟨_, hx, fun g hg _ _ => ?_⟩
    exact hwgen _ (hW g hg w hwW)
  -- An invariant plane gives (b).
  by_cases h2 : ∃ W : Submodule (ZMod 3) V, IsInvariantLin K W ∧ finrank (ZMod 3) W = 2
  · obtain ⟨W, hW, hW2⟩ := h2
    let b := finBasisOfFinrankEq (ZMod 3) W hW2
    have hyz : LinearIndependent (ZMod 3) ![(b 0 : V), (b 1 : V)] := by
      have : ![(b 0 : V), (b 1 : V)] = W.subtype ∘ b := by
        funext i
        fin_cases i <;> rfl
      rw [this]
      exact b.linearIndependent.map' W.subtype W.ker_subtype
    obtain ⟨x, hx⟩ := sb_exists_finCons hyz (by omega)
    refine Or.inr ⟨_, hx, ?_⟩
    have hspan : span (ZMod 3) {(b 0 : V), (b 1 : V)} = W := by
      refine le_antisymm (span_le.mpr ?_) fun p hp => ?_
      · rintro _ (rfl | rfl)
        · exact (b 0).2
        · exact (b 1).2
      · have := congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)
        rw [Fin.sum_univ_two] at this
        rw [mem_span_pair]
        exact ⟨_, _, this⟩
    change IsInvariantLin K (span (ZMod 3) {(b 0 : V), (b 1 : V)})
    rw [hspan]
    exact hW
  -- A system of imprimitivity gives (a).
  by_cases h3 : ∃ (k : ℕ) (W : Fin k → Submodule (ZMod 3) V), IsImprimitivitySystem K W
  · obtain ⟨k, W, hW⟩ := h3
    exact Or.inl (sb_thm31_imprimitive hdim h2 hW)
  -- Otherwise `K` is primitive, and every basis gives (a).
  have hprim : IsPrimitiveLin K := by
    refine ⟨⟨Module.nontrivial_of_finrank_pos (R := ZMod 3) (by omega), fun W hW => ?_⟩,
      fun k W hW => h3 ⟨k, W, hW⟩⟩
    have hle : finrank (ZMod 3) W ≤ 3 := (Submodule.finrank_le W).trans hdim.le
    obtain h0 | h1' | h2' | h3' : finrank (ZMod 3) W = 0 ∨ finrank (ZMod 3) W = 1 ∨
        finrank (ZMod 3) W = 2 ∨ finrank (ZMod 3) W = 3 := by omega
    · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
    · exact absurd ⟨W, hW, h1'⟩ h1
    · exact absurd ⟨W, hW, h2'⟩ h2
    · exact Or.inr (Submodule.eq_top_of_finrank_eq (h3'.trans hdim.symm))
  obtain ⟨M, hKM, hM⟩ := exists_isMaxSolvablePrimitive_le K hK hprim
  let b := finBasisOfFinrankEq (ZMod 3) V hdim
  have h01 : LinearIndependent (ZMod 3) ![b 0, b 1] := by
    have : ![b 0, b 1] = b ∘ ![0, 1] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact b.linearIndependent.comp _ (by decide)
  refine Or.inl ⟨b, b.linearIndependent, fun g hg ⟨a, ha⟩ ⟨c, hc⟩ => ?_⟩
  exact ⟨a, sb_thm31_primitive_core hS hdim hM (hKM hg) h01 ha hc _⟩

end Thm31Primitive

end ShortestVectorLIP.HM16
