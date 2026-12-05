import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.NoncommProd
import ShortestVectorLIP.Groups.Fitting.CompositionFactors

/-!
# Components from `M ⧸ Z ≅ X^ι`

The structure theorem for components (`ShortestVectorLIP.Groups.Fitting.Components`) in the
literal form of work package A, item 2 (`docs/notes/M10-study.md`, §5.2, last case): if `Z ≤ Z(G)`,
`M ◁ G` contains `Z` and `M ⧸ Z ≅ X^ι` for a nonabelian simple group `X` and a finite index type
`ι`, then `⁅M, M⁆` is the central product of quasisimple components `Lᵢ` (`i ∈ ι`) with
`Lᵢ ⧸ Z(Lᵢ) ≅ X`, permuted by conjugation in `G`. No minimality of `M ⧸ Z` is needed here, and `G`
need not be finite.

The conjugation step rests on an intrinsic description of the factors:
`exists_eq_of_isSimpleGroup_of_le_iSup` shows that a nonabelian simple subgroup of `⨆ Tᵢ`
normalized by `⨆ Tᵢ` (the `Tᵢ` pairwise commuting and simple) is one of the `Tᵢ`, so conjugation
by any element normalizing `⨆ Tᵢ` permutes the `Tᵢ` (`exists_map_conj_eq_of_normal`).

## Main results

* `le_normalizer_of_commute`, `iSup_le_normalizer_of_commute`.
* `exists_eq_of_isSimpleGroup_of_le_iSup`, `exists_map_conj_eq_of_normal`.
* `exists_isComponentFamily_of_mulEquiv_pi`: the structure theorem from `M ⧸ Z ≅ X^ι`.
* `CompositionFactorsSatisfy.of_quotient_mulEquiv_pi`: if the composition factors of `G` satisfy
  an isomorphism-invariant `P` and `M ⧸ Z ≅ X^ι` (`M ◁ G`, `X` simple, `ι` nonempty), then
  `P X` (here `Z` need not be central).
-/

namespace ShortestVectorLIP

open Subgroup

section Factors

variable {Q : Type*} [Group Q] {ι : Type*} {T : ι → Subgroup Q}

/-- In a family of pairwise commuting subgroups, every member normalizes every member. -/
theorem le_normalizer_of_commute (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (i j : ι) : T j ≤ normalizer (T i : Set Q) := by
  by_cases hji : j = i
  · subst hji
    exact le_normalizer
  · intro y hy
    refine ONanScott.mem_normalizer_of_conj (S := T j) (fun a ha x hx => ?_) hy
    rw [hcomm j i hji a ha x hx, mul_inv_cancel_right]
    exact hx

/-- In a family of pairwise commuting subgroups, the join normalizes every member. -/
theorem iSup_le_normalizer_of_commute
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) (i : ι) :
    ⨆ j, T j ≤ normalizer (T i : Set Q) :=
  iSup_le fun j => le_normalizer_of_commute hcomm i j

/-- **The factors are intrinsic.** Let the `Tᵢ` be pairwise commuting simple subgroups. A
nonabelian simple subgroup `S ≤ ⨆ Tᵢ` normalized by `⨆ Tᵢ` is one of the `Tᵢ`: some `Tⱼ` does not
commute with `S`, so `S ∩ Tⱼ ≠ 1` contains a commutator, and `S ∩ Tⱼ` is normal in both simple
groups `S` and `Tⱼ`. -/
theorem exists_eq_of_isSimpleGroup_of_le_iSup (hsimple : ∀ i, IsSimpleGroup (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    {S : Subgroup Q} [IsSimpleGroup S] (hSnab : ¬ IsMulCommutative S)
    (hSle : S ≤ ⨆ i, T i) (hnorm : ⨆ i, T i ≤ normalizer (S : Set Q)) :
    ∃ j, S = T j := by
  have hex : ∃ j, ∃ s ∈ S, ∃ t ∈ T j, s * t ≠ t * s := by
    by_contra hno
    apply hSnab
    refine isMulCommutative_iff.2 fun a b => Subtype.ext ?_
    refine ONanScott.comm_iSup_right T (a : Q) (fun j t ht => ?_) b (hSle b.2)
    by_contra hat
    exact hno ⟨j, a, a.2, t, ht, hat⟩
  obtain ⟨j, s, hs, t, ht, hst⟩ := hex
  have hTjn : S ≤ normalizer (T j : Set Q) :=
    hSle.trans (iSup_le_normalizer_of_commute hcomm j)
  have hSn : T j ≤ normalizer (S : Set Q) := (le_iSup T j).trans hnorm
  have hcS : s * t * s⁻¹ * t⁻¹ ∈ S := by
    have h1 : t * s⁻¹ * t⁻¹ ∈ S := (mem_normalizer_iff.1 (hSn ht) s⁻¹).1 (S.inv_mem hs)
    have h2 := S.mul_mem hs h1
    simpa only [mul_assoc] using h2
  have hcT : s * t * s⁻¹ * t⁻¹ ∈ T j := by
    have h1 : s * t * s⁻¹ ∈ T j := (mem_normalizer_iff.1 (hTjn hs) t).1 ht
    exact (T j).mul_mem h1 ((T j).inv_mem ht)
  have hc1 : s * t * s⁻¹ * t⁻¹ ≠ 1 := by
    intro h
    apply hst
    calc s * t = s * t * s⁻¹ * t⁻¹ * (t * s) := by group
      _ = t * s := by rw [h, one_mul]
  have hne : S ⊓ T j ≠ ⊥ := by
    intro h
    have hmem : s * t * s⁻¹ * t⁻¹ ∈ S ⊓ T j := ⟨hcS, hcT⟩
    rw [h, mem_bot] at hmem
    exact hc1 hmem
  have hK1 : ((S ⊓ T j).subgroupOf S).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [mem_subgroupOf] at hn ⊢
    exact ⟨S.mul_mem (S.mul_mem g.2 hn.1) (S.inv_mem g.2),
      (mem_normalizer_iff.1 (hTjn g.2) n).1 hn.2⟩
  have hK2 : ((S ⊓ T j).subgroupOf (T j)).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [mem_subgroupOf] at hn ⊢
    exact ⟨(mem_normalizer_iff.1 (hSn g.2) n).1 hn.1,
      (T j).mul_mem ((T j).mul_mem g.2 hn.2) ((T j).inv_mem g.2)⟩
  have hbot : ∀ (K : Subgroup Q), (S ⊓ T j).subgroupOf K = ⊥ → S ⊓ T j ≤ K → False := by
    intro K hK hle
    apply hne
    have hd := subgroupOf_eq_bot.1 hK
    rwa [disjoint_iff, inf_of_le_left hle] at hd
  have := hsimple j
  refine ⟨j, le_antisymm ?_ ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((S ⊓ T j).subgroupOf S) with h1 | h1
    · exact (hbot S h1 inf_le_left).elim
    · exact (subgroupOf_eq_top.1 h1).trans inf_le_right
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((S ⊓ T j).subgroupOf (T j)) with h1 | h1
    · exact (hbot (T j) h1 inf_le_right).elim
    · exact (subgroupOf_eq_top.1 h1).trans inf_le_left

/-- **Conjugation permutes the factors.** If the `Tᵢ` are pairwise commuting nonabelian simple
subgroups and `⨆ Tᵢ` is normal, then every conjugate of a `Tᵢ` is some `Tⱼ`. -/
theorem exists_map_conj_eq_of_normal (hsimple : ∀ i, IsSimpleGroup (T i))
    (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hN : (⨆ i, T i).Normal) (q : Q) (i : ι) :
    ∃ j, (T i).map (MulAut.conj q).toMonoidHom = T j := by
  let e : T i ≃* (T i).map (MulAut.conj q).toMonoidHom := (MulAut.conj q).subgroupMap (T i)
  have := hsimple i
  have : IsSimpleGroup ((T i).map (MulAut.conj q).toMonoidHom) := e.symm.isSimpleGroup
  have hSnab : ¬ IsMulCommutative ((T i).map (MulAut.conj q).toMonoidHom) := by
    intro hc
    apply hnab i
    refine isMulCommutative_iff.2 fun a b => e.injective ?_
    rw [map_mul, map_mul]
    exact (isMulCommutative_iff.1 hc) _ _
  have hSle : (T i).map (MulAut.conj q).toMonoidHom ≤ ⨆ j, T j := by
    rintro _ ⟨x, hx, rfl⟩
    exact hN.conj_mem x (le_iSup T i hx) q
  have hnorm : ⨆ j, T j ≤ normalizer (((T i).map (MulAut.conj q).toMonoidHom : Subgroup Q) :
      Set Q) := by
    intro n hn
    refine ONanScott.mem_normalizer_of_conj (S := ⨆ j, T j) (fun a ha x hx => ?_) hn
    obtain ⟨y, hy, rfl⟩ := hx
    have ha' : q⁻¹ * a * q ∈ ⨆ j, T j := by
      have := hN.conj_mem a ha q⁻¹
      rwa [inv_inv] at this
    have hy' : (q⁻¹ * a * q) * y * (q⁻¹ * a * q)⁻¹ ∈ T i :=
      (mem_normalizer_iff.1 (iSup_le_normalizer_of_commute hcomm i ha') y).1 hy
    refine ⟨_, hy', ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
    group
  exact exists_eq_of_isSimpleGroup_of_le_iSup hsimple hcomm hSnab hSle hnorm

end Factors

section Pi

variable {G : Type*} [Group G]

/-- The factor subgroups `Xᵢ = {x : xⱼ = 1 for j ≠ i}` of a finite direct power generate it. -/
theorem iSup_range_mulSingle {ι : Type*} [Finite ι] [DecidableEq ι] {X : Type*} [Group X] :
    ⨆ i, (MonoidHom.mulSingle (fun _ : ι => X) i).range = ⊤ := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [eq_top_iff]
  intro x _
  rw [← Finset.noncommProd_mulSingle x]
  exact Subgroup.noncommProd_mem _ _ fun i _ => mem_iSup_of_mem i ⟨x i, rfl⟩

/-- **The structure theorem for components from `M ⧸ Z ≅ X^ι`.** Let `Z ≤ Z(G)`, `M ◁ G` with
`Z ≤ M`, and `M ⧸ Z ≅ X^ι` for a nonabelian simple group `X` and a finite type `ι`. Then the
components `Lᵢ` (the commutator subgroups of the preimages of the factors) form a component
family of `M` over `Z` (`⁅M, M⁆` is perfect, `⁅M, M⁆ Z = M`, and `⁅M, M⁆` is the central product
of the pairwise commuting quasisimple `Lᵢ`, permuted by conjugation in `G`), and
`Lᵢ ⧸ Z(Lᵢ) ≅ X`. -/
theorem exists_isComponentFamily_of_mulEquiv_pi {Z M : Subgroup G} [Z.Normal]
    (hZ : Z ≤ center G) [M.Normal] (hZM : Z ≤ M) {ι : Type*} [Finite ι] {X : Type*} [Group X]
    [IsSimpleGroup X] (hX : ∃ a b : X, a * b ≠ b * a) (e : M ⧸ Z.subgroupOf M ≃* (ι → X)) :
    ∃ L : ι → Subgroup G, IsComponentFamily Z M L ∧ ∀ i, Nonempty (L i ⧸ center (L i) ≃* X) := by
  classical
  let θ : M ⧸ Z.subgroupOf M →* G ⧸ Z := QuotientGroup.map (Z.subgroupOf M) Z M.subtype le_rfl
  have hθ : Function.Injective θ := (QuotientGroup.map_injective_iff _ _ _ _).2 le_rfl
  let κ : (ι → X) →* G ⧸ Z := θ.comp (e.symm : (ι → X) →* M ⧸ Z.subgroupOf M)
  have hκ : Function.Injective κ := hθ.comp e.symm.injective
  have hrange : κ.range = M.map (QuotientGroup.mk' Z) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective (e.symm x)
      refine ⟨m, m.2, ?_⟩
      change QuotientGroup.mk' Z (m : G) = θ (e.symm x)
      rw [← hm]
      rfl
    · rintro ⟨m, hm, rfl⟩
      refine ⟨e (QuotientGroup.mk (⟨m, hm⟩ : M)), ?_⟩
      change θ (e.symm (e _)) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
  let F : ι → Subgroup (ι → X) := fun i => (MonoidHom.mulSingle (fun _ : ι => X) i).range
  let T : ι → Subgroup (G ⧸ Z) := fun i => (F i).map κ
  let eX : ∀ i, X ≃* T i := fun i =>
    (MonoidHom.ofInjective (Pi.mulSingle_injective (M := fun _ : ι => X) i)).trans
      ((F i).equivMapOfInjective κ hκ)
  have hsimple : ∀ i, IsSimpleGroup (T i) := fun i => (eX i).symm.isSimpleGroup
  have hnab : ∀ i, ¬ IsMulCommutative (T i) := by
    intro i hc
    obtain ⟨a, b, hab⟩ := hX
    apply hab
    apply (eX i).injective
    rw [map_mul, map_mul]
    exact (isMulCommutative_iff.1 hc) _ _
  have hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a := by
    rintro i j hij _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    exact (Pi.mulSingle_commute (f := fun _ : ι => X) hij x y).eq
  have hsup : ⨆ i, T i = M.map (QuotientGroup.mk' Z) := by
    rw [← hrange, MonoidHom.range_eq_map, ← iSup_range_mulSingle, Subgroup.map_iSup]
  have hNn : (⨆ i, T i).Normal := by
    rw [hsup]
    exact Normal.map inferInstance _ (QuotientGroup.mk'_surjective Z)
  have hconj : ∀ (g : G ⧸ Z) (i : ι), ∃ j, (T i).map (MulAut.conj g).toMonoidHom = T j :=
    exists_map_conj_eq_of_normal hsimple hnab hcomm hNn
  have hfam := isComponentFamily_componentLift hZ hsimple hnab hcomm hconj
  have hM : (⨆ i, T i).comap (QuotientGroup.mk' Z) = M := by
    rw [hsup, comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hZM]
  rw [hM] at hfam
  refine ⟨fun i => componentLift Z (T i), hfam, fun i => ?_⟩
  have hXi : ∃ a b : T i, a * b ≠ b * a := exists_mul_ne_of_not_isMulCommutative (hnab i)
  have := hsimple i
  have : Group.IsPerfect (T i) := isPerfect_of_isSimpleGroup hXi
  obtain ⟨f⟩ := nonempty_componentLift_quotient_center_mulEquiv hZ (commutator_eq_self)
    (center_eq_bot_of_isSimpleGroup hXi)
  exact ⟨f.trans (eX i).symm⟩

end Pi

namespace CompositionFactorsSatisfy

universe u

variable {G : Type u} [Group G] {P : ∀ (Q : Type u) [Group Q], Prop}

/-- **The simple factor of `M ⧸ Z ≅ X^ι` satisfies `P`.** If every composition factor of `G`
satisfies the isomorphism-invariant property `P`, `M ◁ G`, `Z ◁ G`, and `M ⧸ Z ≅ X^ι` with `X`
simple and `ι` nonempty, then `P X`: a factor `X ≅ Xᵢ ◁ X^ι` is a composition factor of `M ⧸ Z`. -/
theorem of_quotient_mulEquiv_pi (h : CompositionFactorsSatisfy G P)
    (hP : ∀ (Q Q' : Type u) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q')
    {Z M : Subgroup G} [Z.Normal] [M.Normal] {ι : Type*} [Nonempty ι] {X : Type u} [Group X]
    [IsSimpleGroup X] (e : M ⧸ Z.subgroupOf M ≃* (ι → X)) : P X := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hQ : CompositionFactorsSatisfy (M ⧸ Z.subgroupOf M) P :=
    (h.normal hP M).quotient hP (Z.subgroupOf M)
  let F : Subgroup (ι → X) := (MonoidHom.mulSingle (fun _ : ι => X) i).range
  have hF : F.Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨x, rfl⟩ := hn
    refine ⟨g i * x * (g i)⁻¹, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  let F' : Subgroup (M ⧸ Z.subgroupOf M) := F.map (e.symm : (ι → X) →* M ⧸ Z.subgroupOf M)
  have hF' : F'.Normal := Normal.map hF _ e.symm.surjective
  let eF : X ≃* F' :=
    (MonoidHom.ofInjective (Pi.mulSingle_injective (M := fun _ : ι => X) i)).trans
      (F.equivMapOfInjective _ e.symm.injective)
  let eQ : F' ⧸ (⊥ : Subgroup F') ≃* X := QuotientGroup.quotientBot.trans eF.symm
  exact hP _ _ eQ (hQ F' ⊥ (Normal.isSubnormal hF') eQ.isSimpleGroup)

end CompositionFactorsSatisfy

end ShortestVectorLIP
