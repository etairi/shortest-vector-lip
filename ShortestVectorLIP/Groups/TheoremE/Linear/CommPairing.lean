import ShortestVectorLIP.Groups.HM16.Structure.GroupLemmas

/-!
# Theorem E: commutator characters with central values (M10, work package D)

Group theory for the primitive case with `F(G) > Z(G)` of statement (A) of Theorem E
(`docs/notes/M10-study.md`, §5.2). Throughout, `Z` is a central subgroup of a group `Γ` and
`j : Z →* L` is an injective homomorphism into a field (in the application, `Z = Z(G)` and `j`
sends a central element of a primitive linear group to its scalar). If `⁅g, y⁆ ∈ Z` for all `y`
in a subgroup `Y`, then `y ↦ j ⁅g, y⁆` is a character of `Y` (`centralCommChar`). Dedekind's
bound on the number of characters of a finite group into a field (`HM16.natCard_monoidHom_le`)
turns this into index inequalities, the group-theoretic form of the non-degenerate commutator
form on `M / Z` of the study.

## Main results

* `relIndex_le_relIndex_of_commutator_mem`: if `⁅X, Y⁆ ⊆ Z`, `X` centralizes a normal subgroup
  `K` of `Y`, and `X ∩ C(Y) ≤ H`, then `[X : X ∩ H] ≤ [Y : Y ∩ K]`.
* `exists_mem_commute_of_commutator_mem` (the kernel claim of §5.2): if `⁅M, M⁆ ⊆ Z ≤ M`,
  `Z(M) ≤ Z` and `M` is finite, then every `g` with `⁅g, M⁆ ⊆ Z` is `y c` with `y ∈ M` and `c`
  centralizing `M` (the character `x ↦ j ⁅g, x⁆` of `M / Z` is `x ↦ j ⁅y, x⁆` for some `y`);
  `mem_sup_centralizer_of_commutator_mem` is the form `g ∈ M ⊔ C(M)`.
* `exists_maximal_commute` and `relIndex_eq_of_maximal_commute`: a maximal abelian subgroup `A`
  with `Z ≤ A ≤ M` has `[M : A] = [A : Z]` (the two inequalities of
  `relIndex_le_relIndex_of_commutator_mem`), so `[M : Z] = [M : A]²`
  (`relIndex_eq_sq_of_maximal_commute`). In the study this is "a Lagrangian subspace has abelian
  preimage of index `q^m`" and makes the order of `M / Z` a square.

## References

* `docs/notes/M10-study.md`, §5.2 (primitive case, `F(G) > Z(G)`).
* The counting argument follows `HM16.SupData.mem_B_of_commutator_mem`
  (`Groups/HM16/Structure/MaxAbelian.lean`, [Sup76, Thm 19.3]).
-/

namespace ShortestVectorLIP.TheoremE

open scoped commutatorElement

section CommutatorCharacter

variable {Γ : Type*} [Group Γ] {Z : Subgroup Γ} {L : Type*} [Field L]

/-- A subgroup of the center is normal. -/
theorem normal_of_le_center (hZ : Z ≤ Subgroup.center Γ) : Z.Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (hZ hn) g, mul_inv_cancel_right]
    exact hn⟩

/-- A central subgroup is normal in every subgroup. -/
theorem normal_subgroupOf_of_le_center (hZ : Z ≤ Subgroup.center Γ) (Y : Subgroup Γ) :
    (Z.subgroupOf Y).Normal :=
  haveI := normal_of_le_center hZ
  inferInstance

/-- If `⁅g, y⁆` is central, then `⁅g, x y⁆ = ⁅g, x⁆ ⁅g, y⁆`. -/
theorem commutator_mul_right_of_mem_center (hZ : Z ≤ Subgroup.center Γ) {g x y : Γ}
    (hy : ⁅g, y⁆ ∈ Z) : ⁅g, x * y⁆ = ⁅g, x⁆ * ⁅g, y⁆ := by
  rw [HM16.commutator_mul_right_eq, mul_assoc ⁅g, x⁆ x, Subgroup.mem_center_iff.mp (hZ hy) x,
    ← mul_assoc, mul_inv_cancel_right]

/-- **The commutator character** `y K ↦ j ⁅g, y⁆` of `Y ⧸ K`, for `g` with `⁅g, Y⁆ ⊆ Z` (`Z`
central) commuting with every element of `K`. -/
noncomputable def centralCommChar (hZ : Z ≤ Subgroup.center Γ) (j : Z →* L) (g : Γ)
    (Y K : Subgroup Γ) [(K.subgroupOf Y).Normal] (hgY : ∀ y ∈ Y, ⁅g, y⁆ ∈ Z)
    (hgK : ∀ k ∈ K, g * k = k * g) : Y ⧸ K.subgroupOf Y →* L :=
  QuotientGroup.lift (K.subgroupOf Y)
    { toFun := fun y => j ⟨⁅g, (y : Γ)⁆, hgY y y.2⟩
      map_one' := by
        rw [← map_one j]
        congr 1
        exact Subtype.ext (by simp)
      map_mul' := fun x y => by
        rw [← map_mul j]
        congr 1
        refine Subtype.ext ?_
        simp only [Subgroup.coe_mul]
        exact commutator_mul_right_of_mem_center hZ (hgY y y.2) }
    (fun k hk => by
      simp only [MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← map_one j]
      congr 1
      refine Subtype.ext ?_
      simp only [OneMemClass.coe_one]
      rw [commutatorElement_def, hgK _ (Subgroup.mem_subgroupOf.mp hk)]
      group)

/-- The value of `centralCommChar` on a coset. -/
theorem centralCommChar_mk (hZ : Z ≤ Subgroup.center Γ) (j : Z →* L) (g : Γ)
    (Y K : Subgroup Γ) [(K.subgroupOf Y).Normal] (hgY : ∀ y ∈ Y, ⁅g, y⁆ ∈ Z)
    (hgK : ∀ k ∈ K, g * k = k * g) (y : Y) :
    centralCommChar hZ j g Y K hgY hgK (QuotientGroup.mk y) = j ⟨⁅g, (y : Γ)⁆, hgY y y.2⟩ :=
  rfl

/-- Two elements with the same commutator character on `Y` differ by an element centralizing
`Y`. -/
theorem commute_of_centralCommChar_eq (hZ : Z ≤ Subgroup.center Γ) {j : Z →* L}
    (hj : Function.Injective j) {g g' : Γ} {Y K : Subgroup Γ} [(K.subgroupOf Y).Normal]
    {hgY : ∀ y ∈ Y, ⁅g, y⁆ ∈ Z} {hgK : ∀ k ∈ K, g * k = k * g}
    {hg'Y : ∀ y ∈ Y, ⁅g', y⁆ ∈ Z} {hg'K : ∀ k ∈ K, g' * k = k * g'}
    (h : centralCommChar hZ j g Y K hgY hgK = centralCommChar hZ j g' Y K hg'Y hg'K) :
    ∀ y ∈ Y, g⁻¹ * g' * y = y * (g⁻¹ * g') := by
  intro y hy
  have h1 := congrArg (fun χ : Y ⧸ K.subgroupOf Y →* L => χ (QuotientGroup.mk ⟨y, hy⟩)) h
  simp only [centralCommChar_mk] at h1
  have h2 : ⁅g, y⁆ = ⁅g', y⁆ := congrArg Subtype.val (hj h1)
  simp only [commutatorElement_def] at h2
  calc g⁻¹ * g' * y = g⁻¹ * (g' * y * g'⁻¹ * y⁻¹) * y * g' := by group
    _ = g⁻¹ * (g * y * g⁻¹ * y⁻¹) * y * g' := by rw [h2]
    _ = y * (g⁻¹ * g') := by group

/-- The characters of a finite group `P` into a field form a finite set. -/
theorem finite_monoidHom_field (P : Type*) [Group P] [Finite P] : Finite (P →* L) := by
  have : Fintype P := Fintype.ofFinite P
  exact Cardinal.lt_aleph0_iff_finite.mp (linearIndependent_monoidHom P L).lt_aleph0_of_finite

/-- **The index inequality.** Let `⁅X, Y⁆ ⊆ Z` (`Z` central, `j : Z →* L` injective), let `K` be
a normal subgroup of `Y` centralized by `X`, and let `H` contain every element of `X`
centralizing `Y`. Then `[X : X ∩ H] ≤ [Y : Y ∩ K]`: `x ↦ (y ↦ j ⁅x, y⁆)` maps the cosets of
`X ∩ H` injectively to characters of `Y / K`, which number at most `|Y / K|`. -/
theorem relIndex_le_relIndex_of_commutator_mem (hZ : Z ≤ Subgroup.center Γ) {j : Z →* L}
    (hj : Function.Injective j) {X Y K H : Subgroup Γ} [(K.subgroupOf Y).Normal] [Finite Y]
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, ⁅x, y⁆ ∈ Z) (hXK : ∀ x ∈ X, ∀ k ∈ K, x * k = k * x)
    (hH : ∀ x ∈ X, (∀ y ∈ Y, x * y = y * x) → x ∈ H) : H.relIndex X ≤ K.relIndex Y := by
  have := finite_monoidHom_field (L := L) (Y ⧸ K.subgroupOf Y)
  let Φ : X ⧸ H.subgroupOf X → (Y ⧸ K.subgroupOf Y →* L) := fun c =>
    centralCommChar hZ j ((Quotient.out c : X) : Γ) Y K (hXY _ (Quotient.out c).2)
      (hXK _ (Quotient.out c).2)
  have hΦ : Function.Injective Φ := by
    intro c c' h
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq,
      Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact hH _ (X.mul_mem (X.inv_mem (Quotient.out c).2) (Quotient.out c').2)
      (commute_of_centralCommChar_eq hZ hj h)
  calc H.relIndex X = Nat.card (X ⧸ H.subgroupOf X) := rfl
    _ ≤ Nat.card (Y ⧸ K.subgroupOf Y →* L) := Nat.card_le_card_of_injective Φ hΦ
    _ ≤ Nat.card (Y ⧸ K.subgroupOf Y) := HM16.natCard_monoidHom_le _ _
    _ = K.relIndex Y := rfl

/-- **The kernel claim** (§5.2: "if `g` acts trivially on `M/Z(G)`, then `x ↦ x⁻¹(gxg⁻¹)` is a
linear form on `M/Z(G)`, equal to `[·, y]` for some `y`, so `y⁻¹g ∈ C_G(M)`"). Let `M` be finite
with `⁅M, M⁆ ⊆ Z` and `Z(M) ≤ Z`. If `⁅g, M⁆ ⊆ Z`, then some `y ∈ M` has `y⁻¹ g` centralizing
`M`: the characters `x ↦ j ⁅y, x⁆`, `y ∈ M / Z`, are pairwise distinct, so they are all
`|M / Z|` characters of `M / Z`. -/
theorem exists_mem_commute_of_commutator_mem (hZ : Z ≤ Subgroup.center Γ) {j : Z →* L}
    (hj : Function.Injective j) {M : Subgroup Γ} [Finite M]
    (hM : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Z) (hcen : ∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → x ∈ Z)
    {g : Γ} (hg : ∀ x ∈ M, ⁅g, x⁆ ∈ Z) : ∃ y ∈ M, ∀ x ∈ M, y⁻¹ * g * x = x * (y⁻¹ * g) := by
  have := normal_subgroupOf_of_le_center hZ M
  have hcomm : ∀ g' : Γ, ∀ k ∈ Z, g' * k = k * g' := fun g' k hk =>
    Subgroup.mem_center_iff.mp (hZ hk) g'
  have := finite_monoidHom_field (L := L) (M ⧸ Z.subgroupOf M)
  let Φ : M ⧸ Z.subgroupOf M → (M ⧸ Z.subgroupOf M →* L) := fun c =>
    centralCommChar hZ j ((Quotient.out c : M) : Γ) M Z (hM _ (Quotient.out c).2)
      (hcomm _)
  have hΦ : Function.Injective Φ := by
    intro c c' h
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq,
      Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact hcen _ (M.mul_mem (M.inv_mem (Quotient.out c).2) (Quotient.out c').2)
      (commute_of_centralCommChar_eq hZ hj h)
  obtain ⟨c, hc⟩ := (hΦ.bijective_of_nat_card_le (HM16.natCard_monoidHom_le _ _)).2
    (centralCommChar hZ j g M Z hg (hcomm g))
  exact ⟨_, (Quotient.out c).2, commute_of_centralCommChar_eq hZ hj hc⟩

/-- The kernel claim in the form `g ∈ M ⊔ C(M)`. -/
theorem mem_sup_centralizer_of_commutator_mem (hZ : Z ≤ Subgroup.center Γ) {j : Z →* L}
    (hj : Function.Injective j) {M : Subgroup Γ} [Finite M]
    (hM : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Z) (hcen : ∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → x ∈ Z)
    {g : Γ} (hg : ∀ x ∈ M, ⁅g, x⁆ ∈ Z) : g ∈ M ⊔ Subgroup.centralizer (M : Set Γ) := by
  obtain ⟨y, hy, hyg⟩ := exists_mem_commute_of_commutator_mem hZ hj hM hcen hg
  have hc : y⁻¹ * g ∈ Subgroup.centralizer (M : Set Γ) :=
    Subgroup.mem_centralizer_iff.mpr fun x hx => (hyg x hx).symm
  have : g = y * (y⁻¹ * g) := by group
  rw [this]
  exact Subgroup.mul_mem_sup hy hc

end CommutatorCharacter

/-! ### Maximal abelian subgroups -/

section MaximalAbelian

variable {Γ : Type*} [Group Γ] {Z : Subgroup Γ} {L : Type*} [Field L]

/-- A subgroup `A` with `Z ≤ A ≤ M` and `⁅M, M⁆ ⊆ Z` is normal in `M`. -/
theorem normal_subgroupOf_of_commutator_mem {A M : Subgroup Γ} (hZA : Z ≤ A)
    (hAM : A ≤ M) (hM : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Z) : (A.subgroupOf M).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have h := hZA (hM _ g.2 _ (hAM hn))
    have : ((g * n * g⁻¹ : M) : Γ) = ⁅(g : Γ), (n : Γ)⁆ * n := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
      group
    rw [this]
    exact A.mul_mem h hn⟩

/-- **Maximal abelian subgroups.** In a finite group, if `Z ≤ M` is central, then some abelian
`A` with `Z ≤ A ≤ M` contains every element of `M` commuting with all of `A`. -/
theorem exists_maximal_commute [Finite Γ] {M : Subgroup Γ} (hZM : Z ≤ M)
    (hZ : Z ≤ Subgroup.center Γ) :
    ∃ A : Subgroup Γ, Z ≤ A ∧ A ≤ M ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∀ x ∈ M, (∀ a ∈ A, x * a = a * x) → x ∈ A := by
  classical
  have : Finite (Subgroup Γ) :=
    Finite.of_injective (fun H : Subgroup Γ => (H : Set Γ)) SetLike.coe_injective
  let S : Set (Subgroup Γ) := {A | Z ≤ A ∧ A ≤ M ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}
  have hS : S.Nonempty :=
    ⟨Z, le_rfl, hZM, fun a ha b _ => (Subgroup.mem_center_iff.mp (hZ ha) b).symm⟩
  obtain ⟨A, hAmax⟩ := (Set.toFinite S).exists_maximal hS
  obtain ⟨hZA, hAM, hAc⟩ := hAmax.prop
  refine ⟨A, hZA, hAM, hAc, fun x hx hxA => ?_⟩
  set T : Set Γ := insert x (A : Set Γ) with hT
  have hsub : T ⊆ Subgroup.centralizer T := by
    intro y hy
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rcases hy with rfl | hy <;> rcases hh with rfl | hh
    · rfl
    · exact (hxA h hh).symm
    · exact hxA y hy
    · exact hAc h hh y hy
  have hB : Subgroup.closure T ≤ Subgroup.centralizer T := (Subgroup.closure_le _).mpr hsub
  have hBc : ∀ a ∈ Subgroup.closure T, ∀ b ∈ Subgroup.closure T, a * b = b * a := by
    intro a ha b hb
    have hb' : b ∈ Subgroup.centralizer (Subgroup.closure T : Set Γ) := by
      rw [Subgroup.centralizer_closure]
      exact hB hb
    exact Subgroup.mem_centralizer_iff.mp hb' a ha
  have hAB : A ≤ Subgroup.closure T := fun a ha =>
    Subgroup.subset_closure (Set.mem_insert_of_mem x ha)
  have hBM : Subgroup.closure T ≤ M := by
    rw [Subgroup.closure_le]
    rintro y (rfl | hy)
    · exact hx
    · exact hAM hy
  have hBS : Subgroup.closure T ∈ S := ⟨hZA.trans hAB, hBM, hBc⟩
  exact hAmax.2 hBS hAB (Subgroup.subset_closure (Set.mem_insert x _))

/-- **`[M : A] = [A : Z]`** for a maximal abelian `A` with `Z ≤ A ≤ M`, when `⁅M, M⁆ ⊆ Z`,
`Z(M) ≤ Z` and `Z` is central with an injective character `j` into a field: by
`relIndex_le_relIndex_of_commutator_mem` for `(X, Y) = (M, A)` and for `(X, Y) = (A, M)`. -/
theorem relIndex_eq_of_maximal_commute [Finite Γ] (hZ : Z ≤ Subgroup.center Γ) {j : Z →* L}
    (hj : Function.Injective j) {M A : Subgroup Γ} (hM : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Z)
    (hcen : ∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → x ∈ Z) (hZA : Z ≤ A) (hAM : A ≤ M)
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAmax : ∀ x ∈ M, (∀ a ∈ A, x * a = a * x) → x ∈ A) : A.relIndex M = Z.relIndex A := by
  apply le_antisymm
  · have := normal_subgroupOf_of_le_center hZ A
    exact relIndex_le_relIndex_of_commutator_mem hZ hj
      (fun x hx y hy => hM x hx y (hAM hy))
      (fun x _ k hk => Subgroup.mem_center_iff.mp (hZ hk) x) hAmax
  · have := normal_subgroupOf_of_commutator_mem hZA hAM hM
    exact relIndex_le_relIndex_of_commutator_mem hZ hj
      (fun x hx y hy => hM x (hAM hx) y hy) hAc
      (fun x hx hxM => hcen x (hAM hx) hxM)

/-- **`[M : Z] = [M : A]²`** for a maximal abelian `A` with `Z ≤ A ≤ M` (hypotheses of
`relIndex_eq_of_maximal_commute`). -/
theorem relIndex_eq_sq_of_maximal_commute [Finite Γ] (hZ : Z ≤ Subgroup.center Γ) {j : Z →* L}
    (hj : Function.Injective j) {M A : Subgroup Γ} (hM : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Z)
    (hcen : ∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → x ∈ Z) (hZA : Z ≤ A) (hAM : A ≤ M)
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAmax : ∀ x ∈ M, (∀ a ∈ A, x * a = a * x) → x ∈ A) :
    Z.relIndex M = A.relIndex M ^ 2 := by
  rw [← Subgroup.relIndex_mul_relIndex Z A M hZA hAM,
    ← relIndex_eq_of_maximal_commute hZ hj hM hcen hZA hAM hAc hAmax, sq]

end MaximalAbelian

end ShortestVectorLIP.TheoremE
