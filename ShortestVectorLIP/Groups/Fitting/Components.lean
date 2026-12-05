import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.IsSubnormal
import ShortestVectorLIP.Groups.Fitting.Quasisimple
import ShortestVectorLIP.Groups.ONanScott.SimpleFactors

/-!
# Components: central products of quasisimple groups over a central subgroup

The component step of the induction of `docs/notes/M10-study.md`, §5.2 (last case), needs the
following classification-free structure theorem (work package A, item 2). Let `Z ≤ Z(G)` and let
`M ◁ G` contain `Z` with `M ⧸ Z` a nonabelian minimal normal subgroup of `G ⧸ Z`, so that
`M ⧸ Z = T₁ × ⋯ × T_t` with `Tᵢ ≅ X` nonabelian simple (`ONanScott.exists_simple_factors`). Then
`E = ⁅M, M⁆` is perfect, `M = E Z`, and `E` is the central product of the pairwise commuting
quasisimple subgroups `Lᵢ = ⁅Mᵢ, Mᵢ⁆` (`Mᵢ` the preimage of `Tᵢ`), with `Lᵢ ⧸ Z(Lᵢ) ≅ Tᵢ ≅ X`,
permuted by conjugation in `G`.

## Main definitions

* `componentLift Z T`: for `T ≤ G ⧸ Z`, the commutator subgroup of the preimage of `T`.
* `IsComponentFamily Z M L`: `L : ι → Subgroup G` is the family of components of `⁅M, M⁆` over
  `Z` (quasisimple, pairwise commuting, generating `⁅M, M⁆`, meeting each other's join inside `Z`,
  with `Lᵢ ∩ Z = Z(Lᵢ)`, permuted by conjugation, and `⁅M, M⁆` perfect with `⁅M, M⁆ Z = M`).

## Main results

* One factor (`Z ≤ Z(G)`, `T` perfect): `map_componentLift_of_commutator_eq` (`π(L_T) = T`),
  `comap_eq_componentLift_sup` (preimage of `T` is `L_T Z`), `commutator_componentLift_self`
  (`L_T` is perfect), `componentLift_inf_eq_center` (`L_T ∩ Z = Z(L_T)` if `Z(T) = 1`),
  `nonempty_componentLift_quotient_center_mulEquiv` (`L_T ⧸ Z(L_T) ≅ T`) and
  `isQuasisimple_componentLift` (`L_T` is quasisimple for nonabelian simple `T`).
* Families: `componentLift_commute` (components over commuting subgroups commute, by the three
  subgroups lemma), `inf_iSup_ne_eq_bot_of_simple` (pairwise commuting nonabelian simple subgroups
  are independent), `iSup_componentLift`, `commutator_iSup_componentLift`,
  `componentLift_inf_iSup_le`, `map_conj_componentLift` (conjugation), and
  `isComponentFamily_componentLift` (all of it).
* `exists_isComponentFamily`: **the structure theorem** from a nonabelian minimal normal subgroup
  `M ⧸ Z` of `G ⧸ Z`, with `G` finite and `Z ≤ Z(G)`; the components are moreover all conjugate.
* Consequences: `IsComponentFamily.isPerfect`, `.le_commutator`, `.normal_subgroupOf` (each `Lᵢ`
  is normal in `⁅M, M⁆`), `.isSubnormal` (each `Lᵢ` is subnormal in `G`), `.centralizer_eq`
  (`C_G(⁅M, M⁆) = ⋂ C_G(Lᵢ)`), `.exists_perm` (a homomorphism `σ : G → Sym(ι)` with
  `g Lᵢ g⁻¹ = L_{σ(g) i}`, from the general `exists_conjPerm`), and
  `nonempty_quotient_center_mulEquiv_of_map_conj` (conjugate components have isomorphic central
  quotients).
-/

namespace ShortestVectorLIP

open Subgroup

variable {G : Type*} [Group G]

section Lift

variable (Z : Subgroup G) [Z.Normal]

/-- **The component over `T ≤ G ⧸ Z`**: the commutator subgroup `⁅M_T, M_T⁆` of the preimage
`M_T` of `T` in `G`. -/
def componentLift (T : Subgroup (G ⧸ Z)) : Subgroup G :=
  ⁅T.comap (QuotientGroup.mk' Z), T.comap (QuotientGroup.mk' Z)⁆

variable {Z}

/-- The component over `T` lies in the preimage of `T`. -/
theorem componentLift_le_comap (T : Subgroup (G ⧸ Z)) :
    componentLift Z T ≤ T.comap (QuotientGroup.mk' Z) :=
  commutator_le_self _

/-- The image of the component over `T` in `G ⧸ Z` is `⁅T, T⁆`. -/
theorem map_componentLift (T : Subgroup (G ⧸ Z)) :
    (componentLift Z T).map (QuotientGroup.mk' Z) = ⁅T, T⁆ := by
  rw [componentLift, map_commutator,
    map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z)]

/-- For perfect `T`, the image of the component over `T` is `T`. -/
theorem map_componentLift_of_commutator_eq {T : Subgroup (G ⧸ Z)} (hT : ⁅T, T⁆ = T) :
    (componentLift Z T).map (QuotientGroup.mk' Z) = T := by
  rw [map_componentLift, hT]

/-- For perfect `T`, the preimage of `T` is `L_T Z`. -/
theorem comap_eq_componentLift_sup {T : Subgroup (G ⧸ Z)} (hT : ⁅T, T⁆ = T) :
    T.comap (QuotientGroup.mk' Z) = componentLift Z T ⊔ Z := by
  have h := comap_map_eq (QuotientGroup.mk' Z) (componentLift Z T)
  rw [map_componentLift_of_commutator_eq hT, QuotientGroup.ker_mk'] at h
  exact h

/-- For central `Z` and perfect `T`, the component `L_T` is perfect: `⁅L_T, L_T⁆ = L_T`. -/
theorem commutator_componentLift_self (hZ : Z ≤ center G) {T : Subgroup (G ⧸ Z)}
    (hT : ⁅T, T⁆ = T) : ⁅componentLift Z T, componentLift Z T⁆ = componentLift Z T := by
  calc ⁅componentLift Z T, componentLift Z T⁆
      = ⁅componentLift Z T ⊔ Z, componentLift Z T ⊔ Z⁆ := by
        rw [commutator_sup_left_of_le_center hZ, commutator_sup_right_of_le_center hZ]
    _ = componentLift Z T := by
        rw [← comap_eq_componentLift_sup hT]
        rfl

/-- **`L_T ∩ Z = Z(L_T)`** for central `Z` and perfect `T` with trivial center. -/
theorem componentLift_inf_eq_center (hZ : Z ≤ center G) {T : Subgroup (G ⧸ Z)}
    (hT : ⁅T, T⁆ = T) (hTc : center T = ⊥) :
    componentLift Z T ⊓ Z = (center (componentLift Z T)).map (componentLift Z T).subtype := by
  have hmap := map_componentLift_of_commutator_eq hT
  apply le_antisymm
  · intro x hx
    obtain ⟨hxL, hxZ⟩ := mem_inf.1 hx
    refine mem_map.2 ⟨⟨x, hxL⟩, ?_, rfl⟩
    rw [mem_center_iff]
    intro g
    exact Subtype.ext (mem_center_iff.1 (hZ hxZ) g)
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨c.2, ?_⟩
    have hπc : QuotientGroup.mk' Z (c : G) ∈ T := by
      have h := mem_map_of_mem (QuotientGroup.mk' Z) c.2
      rwa [hmap] at h
    have hcen : (⟨_, hπc⟩ : T) ∈ center T := by
      rw [mem_center_iff]
      intro t
      have ht : (t : G ⧸ Z) ∈ (componentLift Z T).map (QuotientGroup.mk' Z) := by
        rw [hmap]
        exact t.2
      obtain ⟨y, hy, hyt⟩ := mem_map.1 ht
      have hyc : y * c = c * y := congrArg Subtype.val (mem_center_iff.1 hc ⟨y, hy⟩)
      apply Subtype.ext
      change (t : G ⧸ Z) * QuotientGroup.mk' Z c = QuotientGroup.mk' Z c * t
      rw [← hyt, ← map_mul, ← map_mul, hyc]
    rw [hTc, mem_bot] at hcen
    have h1 : QuotientGroup.mk' Z (c : G) = 1 := congrArg Subtype.val hcen
    exact (QuotientGroup.eq_one_iff (c : G)).1 h1

/-- **`L_T ⧸ Z(L_T) ≅ T`** for central `Z` and perfect `T` with trivial center. -/
theorem nonempty_componentLift_quotient_center_mulEquiv (hZ : Z ≤ center G)
    {T : Subgroup (G ⧸ Z)} (hT : ⁅T, T⁆ = T) (hTc : center T = ⊥) :
    Nonempty (componentLift Z T ⧸ center (componentLift Z T) ≃* T) := by
  have hmap := map_componentLift_of_commutator_eq hT
  let ψ : componentLift Z T →* T :=
    ((QuotientGroup.mk' Z).comp (componentLift Z T).subtype).codRestrict T fun x => by
      have h := mem_map_of_mem (QuotientGroup.mk' Z) x.2
      rwa [hmap] at h
  have hψ : Function.Surjective ψ := by
    intro t
    have ht : (t : G ⧸ Z) ∈ (componentLift Z T).map (QuotientGroup.mk' Z) := by
      rw [hmap]
      exact t.2
    obtain ⟨y, hy, hyt⟩ := mem_map.1 ht
    exact ⟨⟨y, hy⟩, Subtype.ext hyt⟩
  have hker : center (componentLift Z T) = ψ.ker := by
    ext x
    rw [MonoidHom.mem_ker]
    have hiff : x ∈ center (componentLift Z T) ↔ (x : G) ∈ Z := by
      have h := SetLike.ext_iff.1 (componentLift_inf_eq_center hZ hT hTc) (x : G)
      rw [mem_inf, mem_map] at h
      constructor
      · intro hx
        exact (h.2 ⟨x, hx, rfl⟩).2
      · intro hx
        obtain ⟨y, hy, hyx⟩ := h.1 ⟨x.2, hx⟩
        rwa [Subtype.ext hyx] at hy
    rw [hiff, ← QuotientGroup.eq_one_iff]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg Subtype.val h
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)⟩

/-- A subgroup that is not commutative has two noncommuting elements. -/
theorem exists_mul_ne_of_not_isMulCommutative {Q : Type*} [Group Q] {T : Subgroup Q}
    (h : ¬ IsMulCommutative T) : ∃ a b : T, a * b ≠ b * a := by
  by_contra hc
  apply h
  refine isMulCommutative_iff.2 fun a b => ?_
  by_contra hab
  exact hc ⟨a, b, hab⟩

/-- **The component over a nonabelian simple `T ≤ G ⧸ Z` is quasisimple** (for central `Z`). -/
theorem isQuasisimple_componentLift (hZ : Z ≤ center G) {T : Subgroup (G ⧸ Z)}
    [IsSimpleGroup T] (hnab : ¬ IsMulCommutative T) : IsQuasisimple (componentLift Z T) := by
  have hX := exists_mul_ne_of_not_isMulCommutative hnab
  have : Group.IsPerfect T := isPerfect_of_isSimpleGroup hX
  have hT : ⁅T, T⁆ = T := commutator_eq_self
  refine ⟨Subgroup.isPerfect_iff.2 (commutator_componentLift_self hZ hT), ?_⟩
  obtain ⟨e⟩ :=
    nonempty_componentLift_quotient_center_mulEquiv hZ hT (center_eq_bot_of_isSimpleGroup hX)
  exact e.isSimpleGroup

/-- Membership in a conjugate subgroup: `x ∈ g T g⁻¹ ↔ g⁻¹ x g ∈ T`. -/
theorem mem_map_conj_iff {Q : Type*} [Group Q] (g : Q) (T : Subgroup Q) (x : Q) :
    x ∈ T.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ T :=
  ONanScott.mem_cj

/-- Conjugation commutes with taking preimages in `G` of subgroups of `G ⧸ Z`. -/
theorem map_conj_comap_mk' (g : G) (T : Subgroup (G ⧸ Z)) :
    (T.comap (QuotientGroup.mk' Z)).map (MulAut.conj g).toMonoidHom =
      (T.map (MulAut.conj (g : G ⧸ Z)).toMonoidHom).comap (QuotientGroup.mk' Z) := by
  ext x
  rw [mem_comap, mem_map_conj_iff, mem_map_conj_iff, mem_comap, map_mul, map_mul, map_inv]
  rfl

/-- **Conjugation permutes components**: `g L_T g⁻¹ = L_{π(g) T π(g)⁻¹}`. -/
theorem map_conj_componentLift (g : G) (T : Subgroup (G ⧸ Z)) :
    (componentLift Z T).map (MulAut.conj g).toMonoidHom =
      componentLift Z (T.map (MulAut.conj (g : G ⧸ Z)).toMonoidHom) := by
  rw [componentLift, map_commutator, map_conj_comap_mk', componentLift]

/-- **Components over commuting subgroups commute.** If `T₁, T₂ ≤ G ⧸ Z` commute elementwise and
`Z` is central, then `⁅M₁, M₂⁆ ≤ Z` for the preimages, and the three subgroups lemma gives
`⁅⁅M₁, M₁⁆, M₂⁆ = 1`. -/
theorem componentLift_commute (hZ : Z ≤ center G) {T₁ T₂ : Subgroup (G ⧸ Z)}
    (hcomm : ∀ a ∈ T₁, ∀ b ∈ T₂, a * b = b * a) :
    ∀ a ∈ componentLift Z T₁, ∀ b ∈ componentLift Z T₂, a * b = b * a := by
  have h12 : ⁅T₁.comap (QuotientGroup.mk' Z), T₂.comap (QuotientGroup.mk' Z)⁆ ≤ Z := by
    have hb : ⁅T₁.comap (QuotientGroup.mk' Z), T₂.comap (QuotientGroup.mk' Z)⁆.map
        (QuotientGroup.mk' Z) = ⊥ := by
      rw [map_commutator, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z),
        map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z),
        commutator_eq_bot_iff_le_centralizer]
      intro a ha
      rw [mem_centralizer_iff]
      intro b hb
      exact (hcomm a ha b hb).symm
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hb
  have hc : ∀ K : Subgroup G,
      ⁅⁅T₁.comap (QuotientGroup.mk' Z), T₂.comap (QuotientGroup.mk' Z)⁆, K⁆ = ⊥ :=
    fun K => commutator_eq_bot_of_le_center (h12.trans hZ) K
  have h : ⁅componentLift Z T₁, T₂.comap (QuotientGroup.mk' Z)⁆ = ⊥ := by
    apply commutator_commutator_eq_bot_of_rotate
    · exact hc _
    · rw [commutator_comm (T₂.comap (QuotientGroup.mk' Z))]
      exact hc _
  have h' : ⁅componentLift Z T₁, componentLift Z T₂⁆ = ⊥ :=
    le_bot_iff.1 ((commutator_mono le_rfl (componentLift_le_comap T₂)).trans h.le)
  intro a ha b hb
  have hcen := commutator_eq_bot_iff_le_centralizer.1 h' ha
  exact (mem_centralizer_iff.1 hcen b hb).symm

end Lift

section Independent

/-- **Pairwise commuting nonabelian simple subgroups are independent**: each meets the join of
the others trivially (the intersection is normal in the simple group `Tᵢ`, and it is not all of
`Tᵢ`, since `Tᵢ` is not commutative). -/
theorem inf_iSup_ne_eq_bot_of_simple {Q : Type*} [Group Q] {ι : Type*} {T : ι → Subgroup Q}
    (hsimple : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) (i : ι) :
    T i ⊓ (⨆ (j) (_ : j ≠ i), T j) = ⊥ := by
  have hcX : ∀ a ∈ T i, ∀ b ∈ ⨆ (j) (_ : j ≠ i), T j, a * b = b * a := by
    intro a ha b hb
    refine ONanScott.comm_iSup_right (fun j => ⨆ (_ : j ≠ i), T j) a (fun j => ?_) b hb
    exact ONanScott.comm_iSup_right (fun _ : j ≠ i => T j) a
      (fun hji c hc => hcomm i j (Ne.symm hji) a ha c hc)
  have hK : ((T i ⊓ ⨆ (j) (_ : j ≠ i), T j).subgroupOf (T i)).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [mem_subgroupOf] at hn ⊢
    have hgn : (g : Q) * n * (g : Q)⁻¹ = n := by
      rw [hcX g g.2 n hn.2, mul_inv_cancel_right]
    change (g : Q) * n * (g : Q)⁻¹ ∈ _
    rw [hgn]
    exact hn
  have := hsimple i
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
    ((T i ⊓ ⨆ (j) (_ : j ≠ i), T j).subgroupOf (T i)) with h | h
  · have hd := subgroupOf_eq_bot.1 h
    rw [disjoint_iff, inf_of_le_left inf_le_left] at hd
    exact hd
  · exfalso
    apply hnab i
    have hle : T i ≤ ⨆ (j) (_ : j ≠ i), T j := (subgroupOf_eq_top.1 h).trans inf_le_right
    exact isMulCommutative_iff.2 fun a b => Subtype.ext (hcX a a.2 b (hle b.2))

end Independent

section Family

variable {Z : Subgroup G} [Z.Normal] {ι : Type*} {T : ι → Subgroup (G ⧸ Z)}

/-- **The components generate `⁅M, M⁆`** for `M` the preimage of `⨆ Tᵢ` (central `Z`, perfect
`Tᵢ`): `⨆ L_{Tᵢ} = ⁅M, M⁆`. -/
theorem iSup_componentLift (hZ : Z ≤ center G) (hT : ∀ i, ⁅T i, T i⁆ = T i) :
    ⨆ i, componentLift Z (T i) =
      ⁅(⨆ i, T i).comap (QuotientGroup.mk' Z), (⨆ i, T i).comap (QuotientGroup.mk' Z)⁆ := by
  have hM : (⨆ i, T i).comap (QuotientGroup.mk' Z) = (⨆ i, componentLift Z (T i)) ⊔ Z := by
    have h := comap_map_eq (QuotientGroup.mk' Z) (⨆ i, componentLift Z (T i))
    simp only [Subgroup.map_iSup, map_componentLift, hT, QuotientGroup.ker_mk'] at h
    exact h
  apply le_antisymm
  · exact iSup_le fun i =>
      commutator_mono (comap_mono (le_iSup T i)) (comap_mono (le_iSup T i))
  · rw [hM, commutator_sup_left_of_le_center hZ, commutator_sup_right_of_le_center hZ]
    exact commutator_le_self _

/-- The preimage of `⨆ Tᵢ` is `⁅M, M⁆ Z`. -/
theorem commutator_comap_iSup_sup (hZ : Z ≤ center G) (hT : ∀ i, ⁅T i, T i⁆ = T i) :
    ⁅(⨆ i, T i).comap (QuotientGroup.mk' Z), (⨆ i, T i).comap (QuotientGroup.mk' Z)⁆ ⊔ Z =
      (⨆ i, T i).comap (QuotientGroup.mk' Z) := by
  rw [← iSup_componentLift hZ hT]
  have h := comap_map_eq (QuotientGroup.mk' Z) (⨆ i, componentLift Z (T i))
  simp only [Subgroup.map_iSup, map_componentLift, hT, QuotientGroup.ker_mk'] at h
  exact h.symm

/-- **`⨆ L_{Tᵢ}` is perfect.** -/
theorem commutator_iSup_componentLift (hZ : Z ≤ center G) (hT : ∀ i, ⁅T i, T i⁆ = T i) :
    ⁅⨆ i, componentLift Z (T i), ⨆ i, componentLift Z (T i)⁆ = ⨆ i, componentLift Z (T i) := by
  refine le_antisymm (commutator_le_self _) (iSup_le fun i => ?_)
  rw [← commutator_componentLift_self hZ (hT i)]
  exact commutator_mono (le_iSup (fun j => componentLift Z (T j)) i)
    (le_iSup (fun j => componentLift Z (T j)) i)

/-- **Each component meets the join of the others inside `Z`.** -/
theorem componentLift_inf_iSup_le (hsimple : ∀ i, IsSimpleGroup (T i))
    (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hT : ∀ i, ⁅T i, T i⁆ = T i) (i : ι) :
    componentLift Z (T i) ⊓ (⨆ (j) (_ : j ≠ i), componentLift Z (T j)) ≤ Z := by
  intro x hx
  have hπ : QuotientGroup.mk' Z x ∈ T i ⊓ ⨆ (j) (_ : j ≠ i), T j := by
    have h1 := map_inf_le _ _ (QuotientGroup.mk' Z) (mem_map_of_mem (QuotientGroup.mk' Z) hx)
    simp only [Subgroup.map_iSup, map_componentLift, hT] at h1
    exact h1
  rw [inf_iSup_ne_eq_bot_of_simple hsimple hnab hcomm i, mem_bot] at hπ
  exact (QuotientGroup.eq_one_iff x).1 hπ

/-- **The components are pairwise distinct.** -/
theorem componentLift_injective (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hT : ∀ i, ⁅T i, T i⁆ = T i) : Function.Injective fun i => componentLift Z (T i) := by
  intro i j hij
  by_contra hne
  have hTij : T i = T j := by
    rw [← map_componentLift_of_commutator_eq (hT i), ← map_componentLift_of_commutator_eq (hT j)]
    exact congrArg (fun L => L.map (QuotientGroup.mk' Z)) hij
  apply hnab i
  refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
  exact hcomm i j hne a a.2 b (hTij ▸ b.2)

end Family

section ComponentFamily

/-- **Components of `M` over a central subgroup `Z`.** `L : ι → Subgroup G` is a family of
pairwise distinct, pairwise commuting quasisimple subgroups generating `E = ⁅M, M⁆`, each meeting
the join of the others inside `Z`, with `Lᵢ ∩ Z = Z(Lᵢ)`, permuted by conjugation in `G`; moreover
`E` is perfect and `E Z = M`. So `E` is the central product of the `Lᵢ`. -/
structure IsComponentFamily (Z M : Subgroup G) {ι : Type*} (L : ι → Subgroup G) : Prop where
  /-- Each `Lᵢ` is quasisimple. -/
  isQuasisimple : ∀ i, IsQuasisimple (L i)
  /-- The `Lᵢ` are pairwise distinct. -/
  injective : Function.Injective L
  /-- The `Lᵢ` commute pairwise. -/
  commute : ∀ i j, i ≠ j → ∀ a ∈ L i, ∀ b ∈ L j, a * b = b * a
  /-- The `Lᵢ` generate `⁅M, M⁆`. -/
  iSup_eq : ⨆ i, L i = ⁅M, M⁆
  /-- `⁅M, M⁆` is perfect. -/
  commutator_commutator_eq : ⁅⁅M, M⁆, ⁅M, M⁆⁆ = ⁅M, M⁆
  /-- `⁅M, M⁆ Z = M`. -/
  commutator_sup_eq : ⁅M, M⁆ ⊔ Z = M
  /-- `Lᵢ ∩ Z = Z(Lᵢ)`. -/
  inf_eq_center : ∀ i, L i ⊓ Z = (center (L i)).map (L i).subtype
  /-- Each `Lᵢ` meets the join of the others inside `Z` (central product). -/
  inf_iSup_le : ∀ i, L i ⊓ (⨆ (j) (_ : j ≠ i), L j) ≤ Z
  /-- Conjugation by `G` permutes the `Lᵢ`. -/
  map_conj : ∀ (g : G) (i : ι), ∃ j, (L i).map (MulAut.conj g).toMonoidHom = L j

/-- **The components over a family of pairwise commuting nonabelian simple subgroups `Tᵢ` of
`G ⧸ Z`** (`Z` central, the family closed under conjugation) form a component family of the
preimage of `⨆ Tᵢ`. -/
theorem isComponentFamily_componentLift {Z : Subgroup G} [Z.Normal] (hZ : Z ≤ center G)
    {ι : Type*} {T : ι → Subgroup (G ⧸ Z)} (hsimple : ∀ i, IsSimpleGroup (T i))
    (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hconj : ∀ (g : G ⧸ Z) (i : ι), ∃ j, (T i).map (MulAut.conj g).toMonoidHom = T j) :
    IsComponentFamily Z ((⨆ i, T i).comap (QuotientGroup.mk' Z))
      (fun i => componentLift Z (T i)) := by
  have hX : ∀ i, ∃ a b : T i, a * b ≠ b * a := fun i =>
    exists_mul_ne_of_not_isMulCommutative (hnab i)
  have hT : ∀ i, ⁅T i, T i⁆ = T i := fun i => by
    have := hsimple i
    have : Group.IsPerfect (T i) := isPerfect_of_isSimpleGroup (hX i)
    exact commutator_eq_self
  refine
    { isQuasisimple := fun i => ?_
      injective := componentLift_injective hnab hcomm hT
      commute := fun i j hij => componentLift_commute hZ (hcomm i j hij)
      iSup_eq := iSup_componentLift hZ hT
      commutator_commutator_eq := ?_
      commutator_sup_eq := commutator_comap_iSup_sup hZ hT
      inf_eq_center := fun i => ?_
      inf_iSup_le := componentLift_inf_iSup_le hsimple hnab hcomm hT
      map_conj := fun g i => ?_ }
  · have := hsimple i
    exact isQuasisimple_componentLift hZ (hnab i)
  · rw [← iSup_componentLift hZ hT]
    exact commutator_iSup_componentLift hZ hT
  · have := hsimple i
    exact componentLift_inf_eq_center hZ (hT i) (center_eq_bot_of_isSimpleGroup (hX i))
  · obtain ⟨j, hj⟩ := hconj (g : G ⧸ Z) i
    exact ⟨j, by rw [map_conj_componentLift, hj]⟩

namespace IsComponentFamily

variable {Z M : Subgroup G} {ι : Type*} {L : ι → Subgroup G}

/-- `⁅M, M⁆` is perfect. -/
theorem isPerfect (h : IsComponentFamily Z M L) : Group.IsPerfect (⁅M, M⁆ : Subgroup G) :=
  Subgroup.isPerfect_iff.2 h.commutator_commutator_eq

/-- Each component lies in `⁅M, M⁆`. -/
theorem le_commutator (h : IsComponentFamily Z M L) (i : ι) : L i ≤ ⁅M, M⁆ :=
  h.iSup_eq ▸ le_iSup L i

/-- **Each component is normal in `⁅M, M⁆`**: it is normalized by itself and centralized by the
other components. -/
theorem normal_subgroupOf (h : IsComponentFamily Z M L) (i : ι) :
    ((L i).subgroupOf ⁅M, M⁆).Normal := by
  rw [normal_subgroupOf_iff_le_normalizer (h.le_commutator i), ← h.iSup_eq]
  refine iSup_le fun j => ?_
  by_cases hji : j = i
  · subst hji
    exact le_normalizer
  · intro y hy
    refine ONanScott.mem_normalizer_of_conj (S := L j) (fun a ha x hx => ?_) hy
    rw [h.commute j i hji a ha x hx, mul_inv_cancel_right]
    exact hx

/-- **Each component is subnormal in `G`** (when `M ◁ G`): `Lᵢ ◁ ⁅M, M⁆ ◁ G`. -/
theorem isSubnormal [M.Normal] (h : IsComponentFamily Z M L) (i : ι) : (L i).IsSubnormal := by
  have := h.normal_subgroupOf i
  exact IsSubnormal.trans (h.le_commutator i) (Normal.isSubnormal inferInstance)
    (Normal.isSubnormal (commutator_normal M M))

/-- **The centralizer of `⁅M, M⁆` is the intersection of the centralizers of the components.** -/
theorem centralizer_eq (h : IsComponentFamily Z M L) :
    centralizer ((⁅M, M⁆ : Subgroup G) : Set G) = ⨅ i, centralizer (L i : Set G) := by
  apply le_antisymm
  · exact le_iInf fun i => centralizer_le (h.le_commutator i)
  · intro g hg
    rw [mem_centralizer_iff]
    intro x hx
    rw [← h.iSup_eq] at hx
    have hg' : ∀ i, ∀ y ∈ L i, y * g = g * y := fun i y hy =>
      mem_centralizer_iff.1 (mem_iInf.1 hg i) y hy
    exact (ONanScott.comm_iSup_right L g (fun i y hy => (hg' i y hy).symm) x hx).symm

end IsComponentFamily

/-- **A conjugation-invariant injective family of subgroups is permuted by `G`**: there is a
homomorphism `σ : G → Sym(ι)` with `g Lᵢ g⁻¹ = L_{σ(g) i}`; `σ(g) = 1` iff `g` normalizes every
`Lᵢ`. -/
theorem exists_conjPerm {ι : Type*} (L : ι → Subgroup G) (hinj : Function.Injective L)
    (hconj : ∀ (g : G) (i : ι), ∃ j, (L i).map (MulAut.conj g).toMonoidHom = L j) :
    ∃ σ : G →* Equiv.Perm ι, (∀ g i, (L i).map (MulAut.conj g).toMonoidHom = L (σ g i)) ∧
      ∀ g, σ g = 1 ↔ ∀ i, (L i).map (MulAut.conj g).toMonoidHom = L i := by
  choose f hf using hconj
  have hmul : ∀ g h i, f (g * h) i = f g (f h i) := by
    intro g h i
    apply hinj
    rw [← hf (g * h) i, ← hf g (f h i), ← hf h i]
    exact (ONanScott.cj_cj g h (L i)).symm
  have hone : ∀ i, f 1 i = i := by
    intro i
    apply hinj
    rw [← hf 1 i]
    exact ONanScott.cj_one (L i)
  let σ : G →* Equiv.Perm ι :=
    { toFun := fun g =>
        { toFun := f g
          invFun := f g⁻¹
          left_inv := fun i => by rw [← hmul, inv_mul_cancel, hone]
          right_inv := fun i => by rw [← hmul, mul_inv_cancel, hone] }
      map_one' := Equiv.ext hone
      map_mul' := fun g h => Equiv.ext (hmul g h) }
  refine ⟨σ, hf, fun g => ?_⟩
  constructor
  · intro hg i
    rw [hf g i]
    exact congrArg L (Equiv.ext_iff.1 hg i)
  · intro hg
    exact Equiv.ext fun i => hinj ((hf g i).symm.trans (hg i))

/-- **Conjugation by `G` gives a permutation representation on the components.** -/
theorem IsComponentFamily.exists_perm {Z M : Subgroup G} {ι : Type*} {L : ι → Subgroup G}
    (h : IsComponentFamily Z M L) :
    ∃ σ : G →* Equiv.Perm ι, (∀ g i, (L i).map (MulAut.conj g).toMonoidHom = L (σ g i)) ∧
      ∀ g, σ g = 1 ↔ ∀ i, (L i).map (MulAut.conj g).toMonoidHom = L i :=
  exists_conjPerm L h.injective h.map_conj

/-- **Conjugate subgroups have isomorphic central quotients.** -/
theorem nonempty_quotient_center_mulEquiv_of_map_conj {A B : Subgroup G} (g : G)
    (h : A.map (MulAut.conj g).toMonoidHom = B) :
    Nonempty (A ⧸ center A ≃* B ⧸ center B) :=
  ⟨quotientCenterCongr (((MulAut.conj g).subgroupMap A).trans (MulEquiv.subgroupCongr h))⟩

end ComponentFamily

section Existence

/-- **The structure theorem for components.** Let `G` be finite, `Z ≤ Z(G)`, and `M ◁ G` with
`Z < M` such that `M ⧸ Z` is a minimal normal subgroup of `G ⧸ Z` (no normal subgroup of `G`
lies strictly between `Z` and `M`) and is nonabelian (`⁅M, M⁆ ≰ Z`). Then `⁅M, M⁆` is the central
product of `t ≥ 1` pairwise commuting quasisimple subgroups `L₁, …, L_t`, which are permuted by
conjugation in `G` and are all conjugate in `G` (so all `Lᵢ ⧸ Z(Lᵢ)` are isomorphic, to the simple
factor `X` of `M ⧸ Z ≅ X^t`). -/
theorem exists_isComponentFamily [Finite G] {Z M : Subgroup G} (hZ : Z ≤ center G) [M.Normal]
    (hZM : Z ≤ M) (hMZ : M ≠ Z)
    (hmin : ∀ N : Subgroup G, N.Normal → Z ≤ N → N ≤ M → N = Z ∨ N = M)
    (hnab : ¬ ⁅M, M⁆ ≤ Z) :
    ∃ (t : ℕ) (L : Fin t → Subgroup G), 0 < t ∧ IsComponentFamily Z M L ∧
      ∀ i j, ∃ g : G, (L i).map (MulAut.conj g).toMonoidHom = L j := by
  have : Z.Normal := normal_of_le_center hZ
  have hsurj := QuotientGroup.mk'_surjective Z
  have hNn : (M.map (QuotientGroup.mk' Z)).Normal := Normal.map inferInstance _ hsurj
  have hcomapN : (M.map (QuotientGroup.mk' Z)).comap (QuotientGroup.mk' Z) = M := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hZM]
  have hN : M.map (QuotientGroup.mk' Z) ≠ ⊥ := by
    intro h
    apply hMZ
    rw [← hcomapN, h, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  have hminN : ∀ K : Subgroup (G ⧸ Z), K.Normal → K ≤ M.map (QuotientGroup.mk' Z) →
      K = ⊥ ∨ K = M.map (QuotientGroup.mk' Z) := by
    intro K hK hKN
    have hZK : Z ≤ K.comap (QuotientGroup.mk' Z) := by
      intro z hz
      show (z : G ⧸ Z) ∈ K
      rw [(QuotientGroup.eq_one_iff z).2 hz]
      exact one_mem K
    have hKM : K.comap (QuotientGroup.mk' Z) ≤ M := hcomapN ▸ comap_mono hKN
    rcases hmin _ (hK.comap _) hZK hKM with h | h
    · left
      rw [← map_comap_eq_self_of_surjective hsurj K, h]
      exact (Subgroup.map_eq_bot_iff Z).2 (le_of_eq (QuotientGroup.ker_mk' Z).symm)
    · right
      rw [← map_comap_eq_self_of_surjective hsurj K, h]
  have hnabN : ¬ IsMulCommutative (M.map (QuotientGroup.mk' Z)) := by
    intro hc
    apply hnab
    have hb : ⁅M, M⁆.map (QuotientGroup.mk' Z) = ⊥ := by
      rw [map_commutator, commutator_eq_bot_iff_le_centralizer]
      intro a ha
      rw [mem_centralizer_iff]
      intro b hb
      exact congrArg Subtype.val ((isMulCommutative_iff.1 hc) ⟨b, hb⟩ ⟨a, ha⟩)
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hb
  obtain ⟨t, T, -, hsimple, hnabT, hcommT, hsup, -, hconjT, htrans⟩ :=
    ONanScott.exists_simple_factors (M.map (QuotientGroup.mk' Z)) hN hminN hnabN
  have hfam := isComponentFamily_componentLift hZ hsimple hnabT hcommT hconjT
  rw [hsup, hcomapN] at hfam
  refine ⟨t, fun i => componentLift Z (T i), ?_, hfam, fun i j => ?_⟩
  · rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      exfalso
      apply hN
      rw [← hsup]
      exact iSup_of_empty _
    · exact ht
  · obtain ⟨g, hg⟩ := htrans i j
    obtain ⟨g', rfl⟩ := hsurj g
    exact ⟨g', by rw [map_conj_componentLift]; exact congrArg (componentLift Z) hg⟩

end Existence

end ShortestVectorLIP
