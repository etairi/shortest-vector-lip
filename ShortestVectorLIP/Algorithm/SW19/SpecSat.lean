import ShortestVectorLIP.Algorithm.SW19.Spec

/-!
# [SW19]: the frozen specifications are satisfiable (M9, F0)

A specification that no function meets would make the stage that implements it impossible. This
file exhibits a witness for every specification of `Algorithm/SW19/Spec.lean`. The witnesses are
not the algorithms: they are mostly noncomputable (they list all elements of a subgroup, or pick
an orbit representative by choice) and carry no running-time bound.

* Procedures: `exists_pointSpec`, `exists_diagStepSpec`, `exists_intStepSpec`,
  `exists_hyperStepSpec`, `exists_setStepSpec`, `exists_objStepSpec` (each from `exists_isCL`,
  with the constant measure `0`).
* Toolkit: `mergeSpec_mergeW` (a computable merge: the first representative, all generators and
  the quotients of representatives), `branchesSpec_branchesW`, `halfSpec_halfW` (computable: the
  `⌊|A|/2⌋` smallest labels of `ρ(A)`), `minOrbitSpec_minOrbitW` (the orbit of the preimage of the
  smallest label of `ρ(A)`), `liftLabelSpec_liftLabelW`, `liftRestrSpec_liftRestrW`,
  `restrEqTestSpec_restrEqTestW`, `doubleSpec_doubleW`.
* Keys: `cosetKeySpec_cosetKeyW` (the sorted codes of all labelings), `serSpec_serW` (an injective
  encoding of a representative of the class under `HFObj.IsoBy 1`, `encObj_injective`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

/-! ### Procedures -/

theorem exists_pointSpec : ∃ point : ∀ N : ℕ, PointFn N, PointSpec point := by
  choose f hf using fun N : ℕ => exists_isCL (pointEmb (N := N)) pointValid
  exact ⟨f, hf⟩

theorem exists_diagStepSpec : ∃ (diag : ∀ n : ℕ, PointFn (n + n) → DiagFn n → DiagFn n)
    (μ : ∀ n : ℕ, Finset (Fin n) → LCoset (n + n) → ℕ), DiagStepSpec diag μ := by
  choose f hf using fun n : ℕ => exists_isCL (diagEmb (n := n)) diagValid
  exact ⟨fun n _ _ => f n, fun _ _ _ => 0, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun n _ _ _ _ _ => (hf n).mono fun _ _ h => h.1⟩

theorem exists_intStepSpec : ∃ int : ∀ N : ℕ, DiagFn N → IntFn N, IntStepSpec int := by
  choose f hf using fun N : ℕ => exists_isCL (intEmb (N := N)) intValid
  exact ⟨fun N _ => f N, fun N _ _ => hf N⟩

theorem exists_hyperStepSpec : ∃ (hyper : ∀ N : ℕ, IntFn N → HyperFn N → HyperFn N)
    (μ : ∀ N : ℕ, HyperInst N → LCoset N → ℕ), HyperStepSpec hyper μ := by
  choose f hf using fun N : ℕ => exists_isCL (hyperEmb (N := N)) hyperValid
  exact ⟨fun N _ _ => f N, fun _ _ _ => 0, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun N _ _ _ _ _ => (hf N).mono fun _ _ h => h.1⟩

theorem exists_setStepSpec : ∃ (set : ∀ N : ℕ, IntFn N → HyperFn N → SetFn N → SetFn N)
    (μ : ∀ N : ℕ, SetInst N → LCoset N → ℕ), SetStepSpec set μ := by
  choose f hf using fun N : ℕ => exists_isCL (setEmb (N := N)) setValid
  exact ⟨fun N _ _ _ => f N, fun _ _ _ => 0, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun N _ _ _ _ _ _ _ => (hf N).mono fun _ _ h => h.1⟩

theorem exists_objStepSpec :
    ∃ (obj : ∀ N : ℕ, PointFn N → IntFn N → SetFn N → ObjFn N → ObjFn N)
      (μ : ∀ N : ℕ, HFObj N → LCoset N → ℕ), ObjStepSpec obj μ := by
  choose f hf using fun N : ℕ => exists_isCL (objEmb (N := N)) objValid
  exact ⟨fun N _ _ _ _ => f N, fun _ _ _ => 0, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun N _ _ _ _ _ _ _ _ _ => (hf N).mono fun _ _ h => h.1⟩

/-! ### Toolkit -/

section Toolkit

variable {N : ℕ}

/-- A merge: the first representative, all generators, and the quotients `ρ₁⁻¹ ρᵢ`. -/
def mergeW : List (LCoset N) → LCoset N
  | [] => (1, [])
  | c :: rest => (c.1, c.2 ++ rest.flatMap fun d => d.2 ++ [c.1⁻¹ * d.1])

theorem mergeSpec_mergeW : MergeSpec mergeW := by
  intro N l hl
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hl
  dsimp only
  have hcar : ∀ ℓ, ℓ ∈ (mergeW (c :: rest)).carrier ↔ c.1⁻¹ * ℓ ∈ (mergeW (c :: rest)).group :=
    fun ℓ => Iff.rfl
  have hgen : ∀ s ∈ c.2 ++ rest.flatMap (fun d => d.2 ++ [c.1⁻¹ * d.1]),
      s ∈ (mergeW (c :: rest)).group := fun s hs => Subgroup.subset_closure hs
  refine ⟨fun e he ℓ hℓ => ?_, fun E hE ℓ hℓ => ?_⟩
  · rw [hcar]
    rcases List.mem_cons.1 he with rfl | he'
    · have hle : e.group ≤ (mergeW (e :: rest)).group :=
        (Subgroup.closure_le _).2 fun s hs => hgen s (List.mem_append_left _ hs)
      exact hle hℓ
    · have hle : e.group ≤ (mergeW (c :: rest)).group :=
        (Subgroup.closure_le _).2 fun s hs =>
          hgen s (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he', List.mem_append_left _ hs⟩))
      have h₁ : c.1⁻¹ * e.1 ∈ (mergeW (c :: rest)).group :=
        hgen _ (List.mem_append_right _ (List.mem_flatMap.2
          ⟨e, he', List.mem_append_right _ (List.mem_singleton_self _)⟩))
      have := (mergeW (c :: rest)).group.mul_mem h₁ (hle hℓ)
      rwa [mul_assoc, mul_inv_cancel_left] at this
  · have hc : c.1 ∈ E.carrier := hE c List.mem_cons_self (LCoset.rep_mem c)
    have hGE : (mergeW (c :: rest)).group ≤ E.group := by
      refine (Subgroup.closure_le _).2 fun s hs => ?_
      rcases List.mem_append.1 hs with hs | hs
      · have h₂ : c.1 * s ∈ E.carrier := hE c List.mem_cons_self
          (LCoset.mul_mem_carrier (LCoset.rep_mem c) (Subgroup.subset_closure hs))
        have := LCoset.inv_mul_mem_group hc h₂
        rwa [inv_mul_cancel_left] at this
      · obtain ⟨d, hd, hs⟩ := List.mem_flatMap.1 hs
        have hdE : d.1 ∈ E.carrier := hE d (List.mem_cons_of_mem _ hd) (LCoset.rep_mem d)
        rcases List.mem_append.1 hs with hs | hs
        · have h₂ : d.1 * s ∈ E.carrier := hE d (List.mem_cons_of_mem _ hd)
            (LCoset.mul_mem_carrier (LCoset.rep_mem d) (Subgroup.subset_closure hs))
          have := LCoset.inv_mul_mem_group hdE h₂
          rwa [inv_mul_cancel_left] at this
        · rw [List.mem_singleton] at hs
          subst hs
          exact LCoset.inv_mul_mem_group hc hdE
    have := LCoset.mul_mem_carrier hc (hGE ((hcar ℓ).1 hℓ))
    rwa [mul_inv_cancel_left] at this

/-- The setwise stabilizer of `Y` in `G`. -/
def stabIn (G : Subgroup (Perm (Fin N))) (Y : Finset (Fin N)) : Subgroup (Perm (Fin N)) where
  carrier := {σ | σ ∈ G ∧ Y.map σ.toEmbedding = Y}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσY⟩ ⟨hτ, hτY⟩
    exact ⟨G.mul_mem hσ hτ, by rw [map_perm_mul, hτY, hσY]⟩
  one_mem' := ⟨G.one_mem, map_perm_one Y⟩
  inv_mem' := by
    rintro σ ⟨hσ, hσY⟩
    exact ⟨G.inv_mem hσ, map_perm_inv_of_map_eq hσY⟩

theorem mem_stabIn {G : Subgroup (Perm (Fin N))} {Y : Finset (Fin N)} {σ : Perm (Fin N)} :
    σ ∈ stabIn G Y ↔ σ ∈ G ∧ Y.map σ.toEmbedding = Y :=
  Iff.rfl

open Classical in
/-- A labeling of `D` pulling `B` back to `Y`, if there is one. -/
noncomputable def pickW (D : LCoset N) (B Y : Finset (Fin N)) : Perm (Fin N) :=
  if h : ∃ ℓ, ℓ ∈ D.carrier ∧ B.map ℓ⁻¹.toEmbedding = Y then h.choose else D.1

open Classical in
/-- Branches: one coset `ℓ_Y · Stab_Δ(Y)` for each preimage `Y = ℓ⁻¹(B)`, `ℓ ∈ D`. -/
noncomputable def branchesW (D : LCoset N) (B : Finset (Fin N)) : List (LCoset N) :=
  ((Finset.univ.filter (· ∈ D.carrier)).image fun ℓ : Perm (Fin N) =>
    B.map ℓ⁻¹.toEmbedding).toList.map fun Y =>
      (pickW D B Y, (Finset.univ.filter (· ∈ stabIn D.group Y)).toList)

theorem branchesSpec_branchesW : BranchesSpec branchesW := by
  classical
  intro N D B
  dsimp only
  rw [branchesW]
  set 𝒴 := (Finset.univ.filter (· ∈ D.carrier)).image fun ℓ : Perm (Fin N) =>
    B.map ℓ⁻¹.toEmbedding with h𝒴
  have hpick : ∀ Y ∈ 𝒴, pickW D B Y ∈ D.carrier ∧ B.map (pickW D B Y)⁻¹.toEmbedding = Y := by
    intro Y hY
    have h : ∃ ℓ, ℓ ∈ D.carrier ∧ B.map ℓ⁻¹.toEmbedding = Y := by
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hY
      exact ⟨ℓ, (Finset.mem_filter.1 hℓ).2, rfl⟩
    rw [pickW, dite_eq_left h]
    exact h.choose_spec
  -- the carrier of the branch of `Y`
  have hcar : ∀ Y ∈ 𝒴, ∀ ℓ, ℓ ∈ LCoset.carrier (pickW D B Y,
      (Finset.univ.filter (· ∈ stabIn D.group Y)).toList) ↔
        ℓ ∈ D.carrier ∧ B.map ℓ⁻¹.toEmbedding = Y := by
    intro Y hY ℓ
    obtain ⟨hpD, hpY⟩ := hpick Y hY
    simp only [LCoset.carrier, labelingCoset, Set.mem_ofPred_eq, closureList_toList_filter_mem]
    rw [mem_stabIn]
    constructor
    · rintro ⟨hσ, hσY⟩
      have hℓ : ℓ ∈ D.carrier := by
        have := LCoset.mul_mem_carrier hpD hσ
        rwa [mul_inv_cancel_left] at this
      refine ⟨hℓ, ?_⟩
      have e : ℓ⁻¹ = ((pickW D B Y)⁻¹ * ℓ)⁻¹ * (pickW D B Y)⁻¹ := by group
      rw [e, map_perm_mul, hpY, map_perm_inv_of_map_eq hσY]
    · rintro ⟨hℓ, hℓY⟩
      refine ⟨LCoset.inv_mul_mem_group hpD hℓ, ?_⟩
      have hY' : Y.map ℓ.toEmbedding = B := by
        rw [← hℓY, ← map_perm_mul, mul_inv_cancel, map_perm_one]
      rw [map_perm_mul, hY', hpY]
  refine ⟨fun c hc => ?_, fun ℓ hℓ => ?_, ?_⟩
  · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hc
    rw [Finset.mem_toList] at hY
    refine ⟨(hpick Y hY).1, fun ℓ => ?_⟩
    rw [hcar Y hY ℓ, (hpick Y hY).2]
  · have hY : B.map ℓ⁻¹.toEmbedding ∈ 𝒴 :=
      Finset.mem_image.2 ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓ⟩, rfl⟩
    refine ⟨_, List.mem_map.2 ⟨_, Finset.mem_toList.2 hY, rfl⟩, ?_⟩
    exact (hcar _ hY ℓ).2 ⟨hℓ, rfl⟩
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList 𝒴).imp_of_mem fun {Y Y'} hY hY' hne => ?_
    rw [Finset.mem_toList] at hY hY'
    simp only
    rw [(hpick Y hY).2, (hpick Y' hY').2]
    exact hne

/-- The canonical half: the `⌊|A|/2⌋` smallest labels of `ρ(A)`. -/
def halfW (D : LCoset N) (A : Finset (Fin N)) : Finset (Fin N) :=
  (((A.map D.1.toEmbedding).sort (· ≤ ·)).take (A.card / 2)).toFinset

/-- Relabeling `(A, Δρ)` does not change `A^Can = ρ(A)` when `Δ` stabilizes `A`. -/
theorem map_rep_eq_of_isoBy {D D' : LCoset N} {A : Finset (Fin N)} {φ : Perm (Fin N)}
    (hA : Stabilizes D.group A) (h : HFObj.IsoBy φ D.obj D'.obj) :
    (A.map φ.toEmbedding).map D'.1.toEmbedding = A.map D.1.toEmbedding := by
  have hD : D'.1 * φ ∈ D.carrier := (LCoset.isoBy_obj_iff.1 h D'.1).1 (LCoset.rep_mem D')
  have hδ : D.1⁻¹ * (D'.1 * φ) ∈ D.group := hD
  have e : D'.1 * φ = D.1 * (D.1⁻¹ * (D'.1 * φ)) := by group
  rw [← map_perm_mul, e, map_perm_mul, hA.map_eq hδ]

theorem halfSpec_halfW : HalfSpec halfW := by
  intro N D A hA
  dsimp only
  have hnd : ((A.map D.1.toEmbedding).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  refine ⟨fun v hv => ?_, ?_, fun φ D' h => ?_⟩
  · rw [halfW, List.mem_toFinset] at hv
    exact (Finset.mem_sort _).1 (List.mem_of_mem_take hv)
  · rw [halfW, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)),
      List.length_take, Finset.length_sort, Finset.card_map]
    exact min_eq_left (Nat.div_le_self _ _)
  · rw [halfW, halfW, map_rep_eq_of_isoBy hA h, Finset.card_map]

open Classical in
/-- The orbit of `a` under `G`. -/
noncomputable def orbitW (G : Subgroup (Perm (Fin N))) (a : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∃ σ ∈ G, σ a = v

theorem mem_orbitW {G : Subgroup (Perm (Fin N))} {a v : Fin N} :
    v ∈ orbitW G a ↔ ∃ σ ∈ G, σ a = v := by
  classical
  simp [orbitW]

/-- The orbit of `ρ⁻¹(m)`, where `m` is the smallest label of `ρ(A)`. -/
noncomputable def minOrbitW (D : LCoset N) (A : Finset (Fin N)) : Finset (Fin N) :=
  if h : A.Nonempty then orbitW D.group (D.1⁻¹ ((A.map D.1.toEmbedding).min' (h.map))) else ∅

theorem min'_congr_eq {s t : Finset (Fin N)} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst h
  rfl

theorem minOrbitSpec_minOrbitW : MinOrbitSpec minOrbitW := by
  intro N D A hA hstab
  dsimp only
  refine ⟨⟨D.1⁻¹ ((A.map D.1.toEmbedding).min' (hA.map)), ?_, fun v => ?_⟩, fun φ D' h => ?_⟩
  · have := Finset.min'_mem (A.map D.1.toEmbedding) hA.map
    rwa [mem_map_perm] at this
  · rw [minOrbitW, dite_eq_left hA, mem_orbitW]
  · have hA' : (A.map φ.toEmbedding).Nonempty := hA.map
    rw [minOrbitW, minOrbitW, dite_eq_left hA', dite_eq_left hA,
      min'_congr_eq (map_rep_eq_of_isoBy hstab h) _ hA.map]
    have hD : D'.1 * φ ∈ D.carrier := (LCoset.isoBy_obj_iff.1 h D'.1).1 (LCoset.rep_mem D')
    have hδ : D.1⁻¹ * (D'.1 * φ) ∈ D.group := hD
    have hrep : D'.1 = D.1 * (D.1⁻¹ * (D'.1 * φ)) * φ⁻¹ := by group
    generalize D.1⁻¹ * (D'.1 * φ) = δ at hδ hrep
    generalize (A.map D.1.toEmbedding).min' hA.map = m
    ext v
    rw [mem_orbitW, mem_map_perm, mem_orbitW]
    constructor
    · rintro ⟨σ', hσ', hv⟩
      have hσ'' : φ⁻¹ * σ' * φ ∈ D.group := (LCoset.mem_group_of_isoBy h).1 hσ'
      refine ⟨φ⁻¹ * σ' * φ * δ⁻¹, D.group.mul_mem hσ'' (D.group.inv_mem hδ), ?_⟩
      rw [← hv, hrep]
      simp only [Perm.mul_apply, mul_inv_rev, inv_inv]
    · rintro ⟨σ, hσ, hv⟩
      refine ⟨φ * σ * δ * φ⁻¹, (LCoset.mem_group_of_isoBy h).2 ?_, ?_⟩
      · have e : φ⁻¹ * (φ * σ * δ * φ⁻¹) * φ = σ * δ := by group
        rw [e]
        exact D.group.mul_mem hσ hδ
      · rw [hrep]
        simp only [Perm.mul_apply, mul_inv_rev, inv_inv, perm_inv_apply_apply,
          perm_apply_inv_apply]
        rw [hv, perm_apply_inv_apply]

/-- A bijection from `S` onto the labels `0, …, |S| - 1`. -/
noncomputable def liftEquivW (S : Finset (Fin N)) :
    {v // v ∈ S} ≃ {v : Fin N // (v : ℕ) < S.card} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_fin_lt_of_le]
    simpa using Finset.card_le_univ S)

/-- A labeling mapping `S` onto the labels `0, …, |S| - 1`. -/
noncomputable def liftRepW (S : Finset (Fin N)) : Perm (Fin N) :=
  (liftEquivW S).extendSubtype

theorem liftRepW_lt_iff (S : Finset (Fin N)) (v : Fin N) :
    ((liftRepW S v : Fin N) : ℕ) < S.card ↔ v ∈ S := by
  constructor
  · intro h
    by_contra hv
    exact Equiv.extendSubtype_not_mem (liftEquivW S) v hv h
  · intro hv
    exact Equiv.extendSubtype_mem (liftEquivW S) v hv

open Classical in
/-- `Label(S)↑V`: the representative `liftRepW S` and all of `Stab(S)`. -/
noncomputable def liftLabelW (S : Finset (Fin N)) : LCoset N :=
  (liftRepW S, (Finset.univ.filter (· ∈ stabIn ⊤ S)).toList)

theorem liftLabelSpec_liftLabelW : LiftLabelSpec liftLabelW := by
  classical
  intro N S γ
  simp only [liftLabelW, LCoset.carrier, labelingCoset, Set.mem_ofPred_eq,
    closureList_toList_filter_mem]
  rw [mem_stabIn]
  simp only [Subgroup.mem_top, true_and]
  constructor
  · intro hσ v
    have hv : v ∈ S ↔ ((liftRepW S)⁻¹ * γ) v ∈ S := by
      have := mem_map_perm (Y := S) (σ := (liftRepW S)⁻¹ * γ) (v := ((liftRepW S)⁻¹ * γ) v)
      rw [hσ] at this
      rw [this, perm_inv_apply_apply]
    rw [hv, ← liftRepW_lt_iff S, Perm.mul_apply, perm_apply_inv_apply]
  · intro h
    have hstep : ∀ w ∈ S, ((liftRepW S)⁻¹ * γ) w ∈ S := by
      intro w hw
      rw [← liftRepW_lt_iff S, Perm.mul_apply, perm_apply_inv_apply]
      exact (h w).1 hw
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [Finset.card_map])
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    exact hstep u hu

/-- The subgroup `{σ | σ|_B ∈ Θ|_B}`, for `Θ ≤ Stab(B)`. -/
def restrSub (G : Subgroup (Perm (Fin N))) (B : Finset (Fin N)) (h : Stabilizes G B) :
    Subgroup (Perm (Fin N)) where
  carrier := {σ | ∃ θ ∈ G, ∀ b ∈ B, σ b = θ b}
  mul_mem' := by
    rintro σ₁ σ₂ ⟨θ₁, hθ₁, h₁⟩ ⟨θ₂, hθ₂, h₂⟩
    refine ⟨θ₁ * θ₂, G.mul_mem hθ₁ hθ₂, fun b hb => ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, h₂ b hb, h₁ _ (h θ₂ hθ₂ b hb)]
  one_mem' := ⟨1, G.one_mem, fun _ _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨θ, hθ, hσ⟩
    refine ⟨θ⁻¹, G.inv_mem hθ, fun b hb => ?_⟩
    have hb' : θ⁻¹ b ∈ B := h θ⁻¹ (G.inv_mem hθ) b hb
    have := hσ _ hb'
    rw [perm_apply_inv_apply] at this
    exact Perm.inv_eq_iff_eq.2 this.symm

open Classical in
/-- `{γ | γ|_B ∈ Θτ|_B}`: the representative `τ` and all of the closure of
`{σ | σ|_B ∈ Θ|_B}`. -/
noncomputable def liftRestrW (C : LCoset N) (B : Finset (Fin N)) : LCoset N :=
  (C.1, (Finset.univ.filter (· ∈ Subgroup.closure
    {σ : Perm (Fin N) | ∃ θ ∈ C.group, ∀ b ∈ B, σ b = θ b})).toList)

theorem liftRestrSpec_liftRestrW : LiftRestrSpec liftRestrW := by
  classical
  intro N C B hB γ
  have hcl : Subgroup.closure {σ : Perm (Fin N) | ∃ θ ∈ C.group, ∀ b ∈ B, σ b = θ b} =
      restrSub C.group B hB :=
    Subgroup.closure_eq (restrSub C.group B hB)
  simp only [liftRestrW, LCoset.carrier, labelingCoset, Set.mem_ofPred_eq,
    closureList_toList_filter_mem, hcl]
  change (∃ θ ∈ C.group, ∀ b ∈ B, (C.1⁻¹ * γ) b = θ b) ↔ _
  constructor
  · rintro ⟨θ, hθ, hγ⟩
    refine ⟨C.1 * θ, LCoset.mul_mem_carrier (LCoset.rep_mem C) hθ, fun b hb => ?_⟩
    rw [Perm.mul_apply, ← hγ b hb, Perm.mul_apply, perm_apply_inv_apply]
  · rintro ⟨ℓ, hℓ, hγ⟩
    refine ⟨C.1⁻¹ * ℓ, hℓ, fun b hb => ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, hγ b hb]

open Classical in
/-- A decision of `RestrEq` by choice. -/
noncomputable def restrEqTestW (C C' : LCoset N) (B : Finset (Fin N)) : Bool :=
  decide (RestrEq C C' B)

theorem restrEqTestSpec_restrEqTestW : RestrEqTestSpec restrEqTestW := by
  intro N C C' B _ _
  classical
  simp [restrEqTestW]

open Classical in
/-- Lemma 8's doubled coset: representative `sumPerm (ρ, τ)` and all of `sumPerm (Δ × Θ)`. -/
noncomputable def doubleW (T D : LCoset N) : LCoset (N + N) :=
  (PermGroup.sumPerm N N (D.1, T.1), (Finset.univ.filter
    (· ∈ (D.group.prod T.group).map (PermGroup.sumPerm N N))).toList)

theorem doubleSpec_doubleW : DoubleSpec doubleW := by
  classical
  intro N T D u
  simp only [doubleW, LCoset.carrier, labelingCoset, Set.mem_ofPred_eq,
    closureList_toList_filter_mem]
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨⟨δ, θ⟩, ⟨hδ, hθ⟩, hx⟩
    refine ⟨D.1 * δ, LCoset.mul_mem_carrier (LCoset.rep_mem D) hδ, T.1 * θ,
      LCoset.mul_mem_carrier (LCoset.rep_mem T) hθ, ?_⟩
    have e : ((D.1 * δ, T.1 * θ) : Perm (Fin N) × Perm (Fin N)) = (D.1, T.1) * (δ, θ) := rfl
    rw [e, map_mul, hx, mul_inv_cancel_left]
  · rintro ⟨ℓ, hℓ, γ, hγ, rfl⟩
    refine ⟨(D.1⁻¹ * ℓ, T.1⁻¹ * γ), ⟨hℓ, hγ⟩, ?_⟩
    have e : ((D.1⁻¹ * ℓ, T.1⁻¹ * γ) : Perm (Fin N) × Perm (Fin N)) =
        (D.1, T.1)⁻¹ * (ℓ, γ) := rfl
    rw [e, map_mul, map_inv]

end Toolkit

/-! ### Canonical keys -/

section Keys

variable {N : ℕ}

open Classical in
/-- A key of a labeling coset: the sorted codes of all its labelings. -/
noncomputable def cosetKeyW (C : LCoset N) : List ℕ :=
  ((Finset.univ.filter (· ∈ C.carrier)).map
    ((Fintype.equivFin (Perm (Fin N))).toEmbedding.trans Fin.valEmbedding)).sort (· ≤ ·)

theorem cosetKeySpec_cosetKeyW : CosetKeySpec cosetKeyW := by
  classical
  intro N C C'
  constructor
  · intro h
    have h' := congrArg List.toFinset h
    simp only [cosetKeyW, Finset.sort_toFinset, Finset.map_inj] at h'
    ext ℓ
    have := congrArg (ℓ ∈ ·) h'
    simpa using this
  · intro h
    simp only [cosetKeyW, h]

/-- A labeling as the list of its values. -/
def permCode (π : Perm (Fin N)) : List ℕ :=
  (List.finRange N).map fun i => (π i : ℕ)

theorem permCode_injective : Function.Injective (permCode (N := N)) := fun _ _ h =>
  Equiv.ext fun i => Fin.ext (List.map_inj_left.1 h i (List.mem_finRange i))

mutual

/-- An injective encoding of encoded objects (mutual with `encList`). -/
def encObj : HFObj N → ℕ
  | .vertex v => Nat.pair 0 v
  | .coset ρ S => Nat.pair 1 (Encodable.encode (permCode ρ :: S.map permCode))
  | .tuple l => Nat.pair 2 (Encodable.encode (encList l))
  | .set l => Nat.pair 3 (Encodable.encode (encList l))

/-- `encObj` on each entry of a list. -/
def encList : List (HFObj N) → List ℕ
  | [] => []
  | x :: l => encObj x :: encList l

end

theorem encList_eq_map (l : List (HFObj N)) : encList l = l.map encObj := by
  induction l with
  | nil => rw [encList, List.map_nil]
  | cons x l ih => rw [encList, ih, List.map_cons]

theorem eq_of_map_encObj_eq {l : List (HFObj N)}
    (ih : ∀ x ∈ l, ∀ y, encObj x = encObj y → x = y) {l' : List (HFObj N)}
    (h : l.map encObj = l'.map encObj) : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y l' => simp at h
  | cons x l ihl =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      rw [ih x List.mem_cons_self y h.1,
        ihl (fun z hz => ih z (List.mem_cons_of_mem x hz)) h.2]

theorem encObj_injective : Function.Injective (encObj (N := N)) := by
  intro X
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    intro Y h
    cases Y with
    | vertex w =>
      simp only [encObj, Nat.pair_eq_pair, true_and] at h
      rw [Fin.ext h]
    | coset => simp [encObj, Nat.pair_eq_pair] at h
    | tuple => simp [encObj, Nat.pair_eq_pair] at h
    | set => simp [encObj, Nat.pair_eq_pair] at h
  | coset ρ S =>
    intro Y h
    cases Y with
    | coset ρ' S' =>
      simp only [encObj, Nat.pair_eq_pair, true_and] at h
      have h' := Encodable.encode_injective h
      rw [List.cons.injEq] at h'
      rw [permCode_injective h'.1,
        List.map_injective_iff.2 permCode_injective h'.2]
    | vertex => simp [encObj, Nat.pair_eq_pair] at h
    | tuple => simp [encObj, Nat.pair_eq_pair] at h
    | set => simp [encObj, Nat.pair_eq_pair] at h
  | tuple l ih =>
    intro Y h
    cases Y with
    | tuple l' =>
      simp only [encObj, Nat.pair_eq_pair, true_and] at h
      have h' := Encodable.encode_injective h
      rw [encList_eq_map, encList_eq_map] at h'
      rw [eq_of_map_encObj_eq ih h']
    | vertex => simp [encObj, Nat.pair_eq_pair] at h
    | coset => simp [encObj, Nat.pair_eq_pair] at h
    | set => simp [encObj, Nat.pair_eq_pair] at h
  | set l ih =>
    intro Y h
    cases Y with
    | set l' =>
      simp only [encObj, Nat.pair_eq_pair, true_and] at h
      have h' := Encodable.encode_injective h
      rw [encList_eq_map, encList_eq_map] at h'
      rw [eq_of_map_encObj_eq ih h']
    | vertex => simp [encObj, Nat.pair_eq_pair] at h
    | coset => simp [encObj, Nat.pair_eq_pair] at h
    | tuple => simp [encObj, Nat.pair_eq_pair] at h

/-- Equality of encoded objects, `HFObj.IsoBy 1`, as a setoid. -/
def isoOneSetoid (N : ℕ) : Setoid (HFObj N) where
  r X Y := HFObj.IsoBy 1 X Y
  iseqv := ⟨HFObj.isoBy_one, fun h => by simpa using h.symm, fun h h' => by
    simpa using h.trans h'⟩

/-- A serialization: the code of a chosen representative of the class under `HFObj.IsoBy 1`. -/
noncomputable def serW (X : HFObj N) : List ℕ :=
  [encObj (Quotient.mk (isoOneSetoid N) X).out]

theorem serSpec_serW : SerSpec serW := by
  intro N X Y
  simp only [serW, List.cons.injEq, and_true]
  exact (encObj_injective.eq_iff.trans Quotient.out_inj).trans Quotient.eq

end Keys

end ShortestVectorLIP.Algorithm.SW19
