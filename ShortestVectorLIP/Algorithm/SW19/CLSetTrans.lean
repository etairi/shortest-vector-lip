import ShortestVectorLIP.Algorithm.SW19.CLSetCore

/-!
# [SW19, Lemma 15] CL_Set: the transitive case (M9, F6b)

The case of CL_Set (arXiv:1806.07466v2, pp. 20–21) where Condition (D) holds and the groups `Θᵢ`
are transitive on the focus `A`. With `Θ^Can`, `A^Can`, `C^Can` the common canonical data,
`A₁^Can ⊆ A^Can` the canonical half (`half`), and `Ψ^Can = Stab_{Θ^Can}(A₁^Can, A₂^Can)`, every
`Θⱼτⱼ` is split into the branches `τⱼ θ_ℓ^Can Ψ^Can` (`branches`, Lean: the labelings `ℓ` of
`Θⱼτⱼ` with a given `ℓ⁻¹(A₁^Can)`). The pairs `(Δⱼρⱼ, τⱼθ_ℓΨ)` are grouped by their restrictions
to `C` (the classes `Γ₁, …, Γ_r` of `N`; `transBundles`), CL_Set is called on each group `Lᵢ`
with the same `A`, `C`, the answers `Πᵢηᵢ` with minimal canonical form `(L, A, C, Δρ)^{ηᵢ}` are
kept and merged: `Λ = ⟨Π₁η₁, …, Π_qη_q⟩` (`transStep`).

## Main results

* `isCL_transStep`: correctness, by the branch lemma at the level of answer lists
  (`branch_isoBy`, `branch_aut`). The two facts [SW19] uses: `Aut(Lᵢ) ⊆ Aut(L)`
  (`aut_transInst_le`, via `exists_branch_in_bundle`: by (C), every pair has a branch in every
  class), and (CL1) of the step (`transStep_isoBy`: the branches, the classes and the answers
  correspond).
* Validity of the recursive calls (`transInst_valid`): (C) by construction, (AC) because the
  branches are disjoint on `A ∪ C` (`pairwise_transBr`, [SW19]'s "(C and AC.)").
* **Progress** (`transInst_lt`, p. 22's transitive step): `|Lᵢ| ≤ 2^{|A|} |L|`
  (`length_transBr_le`) while the largest orbit in the focus at least halves:
  `orbMax (Lᵢ, A, C) ≤ ⌈|A|/2⌉` (`orbMax_transInst_le`, the halving of plan §6, E8) and
  `orbMax (L, A, C) = |A|` (`orbMax_eq_card`); the potential
  `2^{14 a} (|A| + 1) (|L| + 1)³` then decreases for `|A| ≥ 2` (`pot_halving_lt`:
  `2^{14⌈a/2⌉} (2^a t + 1)³ ≤ 2^{10a+7} (t + 1)³ < 2^{14a} (t + 1)³`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLSet

/-! ### Definitions -/

section Defs

variable {N : ℕ}

/-- The canonical half `A₁^Can` of `A^Can`. -/
def transB (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (x : SetInst N) :
    Finset (Fin N) :=
  half (setHd x).2 x.A

/-- All pairs `(Δⱼρⱼ, τⱼθ_ℓΨ)`: each `Θⱼτⱼ` split into its branches. -/
def transBr (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (B : Finset (Fin N)) (x : SetInst N) : List (LCoset N × LCoset N) :=
  x.L.flatMap fun p => (branches p.2 B).map fun c => (p.1, c)

/-- The class of a pair: the restriction of its second coset to `C`. -/
def transKey (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) (e : LCoset N × LCoset N) : List ℕ :=
  restrKey ser liftRestr x.C e.2

/-- The groups `L₁, …, L_r` (one per restriction class `Γᵢ ∈ N`). -/
def transBundles (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) : List (List (LCoset N × LCoset N)) :=
  bundles (transKey liftRestr ser x) (transBr branches (transB half x) x)

/-- The instance `(Lᵢ, A, C)`. -/
def transInst (x : SetInst N) (b : List (LCoset N × LCoset N)) : SetInst N :=
  ⟨b, x.A, x.C⟩

/-- The instances `(L₁, A, C), …, (L_r, A, C)` of the transitive case. -/
def transInsts (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) : List (SetInst N) :=
  (transBundles branches half liftRestr ser x).map (transInst x)

/-- **The transitive case** of CL_Set: `⟨Π₁η₁, …, Π_qη_q⟩` for the answers
`Πᵢηᵢ = CL_Set(Lᵢ, A, C, Δρ)` of minimal canonical form `(L, A, C, Δρ)^{ηᵢ}`. -/
def transStep (merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N)
    (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N)
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (setF : SetFn N) (x : SetInst N) (D : LCoset N) :
    LCoset N :=
  merge (minSel (cform ser (HFObj.pair (setEmb x) D.1 D.2))
    ((transInsts branches half liftRestr ser x).map fun y => setF y D))

end Defs

/-! ### The transitive situation -/

section Situation

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The hypotheses of the transitive case: a valid instance with `L ≠ ∅`, `|A| ≥ 2`, Condition (D),
and `Θ` transitive on `A` (the canonical orbit is all of `A`). -/
structure TransSit (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (x : SetInst N) (D : LCoset N) : Prop where
  valid : setValid x D
  ne : x.L ≠ []
  two : 2 ≤ x.A.card
  condD : CondD x
  transitive : minOrbit (setHd x).2 x.A = x.A

variable {x : SetInst N} {D : LCoset N}

namespace TransSit

theorem hd_mem (h : TransSit minOrbit x D) : setHd x ∈ x.L :=
  firstPair_mem h.ne

theorem nonempty (h : TransSit minOrbit x D) : x.A.Nonempty :=
  Finset.card_pos.1 (by have := h.two; omega)

theorem stab (h : TransSit minOrbit x D) {p : LCoset N × LCoset N} (hp : p ∈ x.L) :
    Stabilizes p.2.group x.A ∧ Stabilizes p.2.group x.C :=
  setValid_stab h.valid hp

/-- The half does not depend on the pair (Condition (D)). -/
theorem half_eq (hhalf : HalfSpec half) (h : TransSit minOrbit x D) {p : LCoset N × LCoset N}
    (hp : p ∈ x.L) : half p.2 x.A = transB half x :=
  half_eq_of_condD hhalf h.condD h.valid h.hd_mem hp

theorem transB_subset (hhalf : HalfSpec half) (h : TransSit minOrbit x D)
    {p : LCoset N × LCoset N} (hp : p ∈ x.L) : transB half x ⊆ x.A.map p.2.1.toEmbedding := by
  rw [← h.half_eq hhalf hp]
  exact half_subset hhalf (h.stab hp).1

theorem card_transB (hhalf : HalfSpec half) (h : TransSit minOrbit x D) :
    (transB half x).card = x.A.card / 2 :=
  card_half hhalf (h.stab h.hd_mem).1

/-- **Transitivity**: the largest orbit in the focus is the focus. -/
theorem card_le_orbMax (hmo : MinOrbitSpec minOrbit) (h : TransSit minOrbit x D) :
    x.A.card ≤ orbMax x := by
  obtain ⟨a, haA, ha⟩ := minOrbit_spec hmo h.nonempty (h.stab h.hd_mem).1
  have hsub : x.A ⊆ orbitSet (setHd x).2.group a := by
    intro v hv
    have e : minOrbit (setHd x).2 x.A = x.A := h.transitive
    rw [← e] at hv
    exact mem_orbitSet.2 ((ha v).1 hv)
  exact (Finset.card_le_card hsub).trans ((card_orbitSet_le_maxOrbit haA).trans
    (maxOrbit_le_orbMax h.hd_mem))

/-- In the transitive case `|A*| = |A|`. -/
theorem orbMax_eq_card (hmo : MinOrbitSpec minOrbit) (h : TransSit minOrbit x D) :
    orbMax x = x.A.card :=
  le_antisymm (orbMax_le fun _ hp => maxOrbit_le_card (h.stab hp).1) (h.card_le_orbMax hmo)

end TransSit

/-! ### Branches -/

theorem mem_transBr {B : Finset (Fin N)} {e : LCoset N × LCoset N} :
    e ∈ transBr branches B x ↔ ∃ p ∈ x.L, ∃ c ∈ branches p.2 B, e = (p.1, c) := by
  rw [transBr, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact ⟨p, hp, c, hc, rfl⟩
  · rintro ⟨p, hp, c, hc, rfl⟩
    exact ⟨p, hp, List.mem_map.2 ⟨c, hc, rfl⟩⟩

theorem branch_rep_mem (hbr : BranchesSpec branches) {P : LCoset N} {B : Finset (Fin N)}
    {c : LCoset N} (hc : c ∈ branches P B) : c.1 ∈ P.carrier :=
  ((hbr N P B).1 c hc).1

theorem mem_branch_iff (hbr : BranchesSpec branches) {P : LCoset N} {B : Finset (Fin N)}
    {c : LCoset N} (hc : c ∈ branches P B) {ℓ : Perm (Fin N)} :
    ℓ ∈ c.carrier ↔ ℓ ∈ P.carrier ∧ B.map ℓ⁻¹.toEmbedding = B.map c.1⁻¹.toEmbedding :=
  ((hbr N P B).1 c hc).2 ℓ

theorem branch_group_le (hbr : BranchesSpec branches) {P : LCoset N} {B : Finset (Fin N)}
    {c : LCoset N} (hc : c ∈ branches P B) : c.group ≤ P.group :=
  LCoset.group_le_of_carrier_subset (carrier_subset_of_mem_branches hbr hc)

/-- The group of labels of a branch: `Ψ^Can = Stab_{Θ^Can}(B)`. -/
theorem mem_lgroup_branch (hbr : BranchesSpec branches) {P : LCoset N} {B : Finset (Fin N)}
    {c : LCoset N} (hc : c ∈ branches P B) {g : Perm (Fin N)} :
    g ∈ lgroup c ↔ g ∈ lgroup P ∧ B.map g.toEmbedding = B := by
  have hc₁ := branch_rep_mem hbr hc
  rw [mem_lgroup, mem_branch_iff hbr hc]
  refine and_congr ⟨fun h => ?_, fun h => mul_mem_of_mem_lgroup h hc₁⟩ ?_
  · have := mul_inv_mem_lgroup hc₁ h
    rwa [mul_inv_cancel_right] at this
  · rw [mul_inv_rev, map_perm_mul, Finset.map_inj]
    exact ⟨fun h => by simpa using map_perm_inv_of_map_eq h, map_perm_inv_of_map_eq⟩

/-- Labelings of `Θτ` agreeing on `A` pull back `B ⊆ A^Can` to the same set. -/
theorem map_inv_eq_of_agree {P : LCoset N} {A B : Finset (Fin N)} (hA : Stabilizes P.group A)
    (hB : B ⊆ A.map P.1.toEmbedding) {ℓ ℓ' : Perm (Fin N)} (hℓ : ℓ ∈ P.carrier)
    (hℓ' : ℓ' ∈ P.carrier) (hag : ∀ a ∈ A, ℓ a = ℓ' a) :
    B.map ℓ⁻¹.toEmbedding = B.map ℓ'⁻¹.toEmbedding := by
  have key : ∀ {m : Perm (Fin N)}, m ∈ P.carrier → ∀ v, v ∈ B.map m⁻¹.toEmbedding → v ∈ A := by
    intro m hm v hv
    rw [mem_map_perm, inv_inv] at hv
    have := hB hv
    rw [← map_of_mem hA hm, mem_map_perm, perm_inv_apply_apply] at this
    exact this
  ext v
  constructor
  · intro hv
    have hvA := key hℓ v hv
    rw [mem_map_perm, inv_inv] at hv ⊢
    rwa [← hag v hvA]
  · intro hv
    have hvA := key hℓ' v hv
    rw [mem_map_perm, inv_inv] at hv ⊢
    rwa [hag v hvA]

theorem stab_of_mem_transBr (hbr : BranchesSpec branches) (h : TransSit minOrbit x D)
    {B : Finset (Fin N)} {e : LCoset N × LCoset N} (he : e ∈ transBr branches B x) :
    Stabilizes e.2.group x.A ∧ Stabilizes e.2.group x.C := by
  obtain ⟨p, hp, c, hc, rfl⟩ := mem_transBr.1 he
  exact ⟨(h.stab hp).1.mono (branch_group_le hbr hc), (h.stab hp).2.mono (branch_group_le hbr hc)⟩

/-- **The branches are disjoint on `A ∪ C`** ([SW19]'s "(C and AC.)" for the transitive case). -/
theorem pairwise_transBr (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (h : TransSit minOrbit x D) :
    (transBr branches (transB half x) x).Pairwise fun e e' => ¬RestrEq e.2 e'.2 (x.A ∪ x.C) := by
  rw [transBr, List.pairwise_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine ((hbr N p.2 (transB half x)).2.2).imp_of_mem fun {c c'} hc hc' hne hr => hne ?_
    obtain ⟨ℓ', hℓ', e⟩ := hr.1 c.1 (LCoset.rep_mem c)
    have h₁ := map_inv_eq_of_agree (h.stab hp).1 (h.transB_subset hhalf hp)
      (branch_rep_mem hbr hc) (carrier_subset_of_mem_branches hbr hc' hℓ')
      fun a ha => e a (Finset.mem_union_left _ ha)
    rw [h₁]
    exact ((mem_branch_iff hbr hc').1 hℓ').2
  · refine (setValid_pairwise h.valid).imp_of_mem fun {p q} hp hq hpq => ?_
    intro e he e' he' hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 he'
    obtain ⟨ℓ', hℓ', hag⟩ := hr.1 c.1 (LCoset.rep_mem c)
    exact hpq (restrEq_of_agree (h.condD p hp q hq).2.2 (branch_rep_mem hbr hc)
      (carrier_subset_of_mem_branches hbr hc' hℓ') hag)

/-- **Every pair has a branch in every class** (by (C); [SW19]'s
`{(τⱼθ_ℓΨ)|_C | ℓ ∈ [s]} = {Γ₁, …, Γ_r}`). -/
theorem exists_branch_in_bundle (hbr : BranchesSpec branches) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : TransSit minOrbit x D)
    {b : List (LCoset N × LCoset N)} (hb : b ∈ transBundles branches half liftRestr ser x)
    {p : LCoset N × LCoset N} (hp : p ∈ x.L) :
    ∃ c ∈ branches p.2 (transB half x), (p.1, c) ∈ b := by
  obtain ⟨e₀, he₀, rfl⟩ := mem_bundles_iff.1 hb
  obtain ⟨p₀, hp₀, c₀, hc₀, rfl⟩ := mem_transBr.1 he₀
  obtain ⟨ℓ, hℓ, hag⟩ := (setValid_condC h.valid hp₀ hp).1 c₀.1 (branch_rep_mem hbr hc₀)
  obtain ⟨c, hc, hℓc⟩ := (hbr N p.2 (transB half x)).2.1 ℓ hℓ
  have hlg : lgroup c = lgroup c₀ := by
    ext g
    rw [mem_lgroup_branch hbr hc, mem_lgroup_branch hbr hc₀, (h.condD p hp p₀ hp₀).2.2]
  have hr : RestrEq c c₀ x.C := restrEq_of_agree hlg hℓc (LCoset.rep_mem c₀)
    fun v hv => (hag v hv).symm
  have hmem : (p.1, c) ∈ transBr branches (transB half x) x := mem_transBr.2 ⟨p, hp, c, hc, rfl⟩
  refine ⟨c, hc, List.mem_filter.2 ⟨hmem, decide_eq_true ?_⟩⟩
  exact (restrKey_eq_iff hser hlr (stab_of_mem_transBr hbr h hmem).2
    (stab_of_mem_transBr hbr h he₀).2).2 hr

theorem sublist_transBundles {b : List (LCoset N × LCoset N)}
    (hb : b ∈ transBundles branches half liftRestr ser x) :
    b.Sublist (transBr branches (transB half x) x) :=
  sublist_of_mem_bundles hb

/-- **`Aut(Lᵢ) ⊆ Aut(L)`** ([SW19]'s "(CL1.)" for the transitive case), with the parameters. -/
theorem aut_transInst_le (hbr : BranchesSpec branches) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) (h : TransSit minOrbit x D)
    {b : List (LCoset N × LCoset N)} (hb : b ∈ transBundles branches half liftRestr ser x)
    {D₀ : LCoset N} {σ : Perm (Fin N)}
    (hσ : σ ∈ HFObj.aut (HFObj.pair (setEmb (transInst x b)) D₀.1 D₀.2)) :
    σ ∈ HFObj.aut (HFObj.pair (setEmb x) D₀.1 D₀.2) := by
  obtain ⟨hσb, hσA, hσC, hσD⟩ := mem_aut_pair_setEmb_iff.1 hσ
  obtain ⟨h₁, h₂⟩ := isoBy_set_map_iff.1 hσb
  have hsub := sublist_transBundles hb
  refine mem_aut_pair_setEmb_iff.2 ⟨isoBy_set_map_iff.2 ⟨fun p hp => ?_, fun q hq => ?_⟩,
    hσA, hσC, hσD⟩
  · obtain ⟨c, hc, hpc⟩ := exists_branch_in_bundle hbr hser hlr h hb hp
    obtain ⟨e', he', hee'⟩ := h₁ _ hpc
    obtain ⟨q, hq, c', hc', rfl⟩ := mem_transBr.1 (hsub.subset he')
    obtain ⟨hp₁, hcc'⟩ := isoBy_setPair_iff.1 hee'
    refine ⟨q, hq, isoBy_setPair_iff.2 ⟨hp₁, ?_⟩⟩
    exact isoBy_obj_of_isoBy_of_mem (h.condD.isoBy hp hq)
      (branch_rep_mem hbr hc')
      (carrier_subset_of_mem_branches hbr hc ((mem_of_isoBy hcc').1 (LCoset.rep_mem c')))
  · obtain ⟨c', hc', hqc'⟩ := exists_branch_in_bundle hbr hser hlr h hb hq
    obtain ⟨e, he, hee'⟩ := h₂ _ hqc'
    obtain ⟨p, hp, c, hc, rfl⟩ := mem_transBr.1 (hsub.subset he)
    obtain ⟨hp₁, hcc'⟩ := isoBy_setPair_iff.1 hee'
    refine ⟨p, hp, isoBy_setPair_iff.2 ⟨hp₁, ?_⟩⟩
    exact isoBy_obj_of_isoBy_of_mem (h.condD.isoBy hp hq)
      (branch_rep_mem hbr hc')
      (carrier_subset_of_mem_branches hbr hc ((mem_of_isoBy hcc').1 (LCoset.rep_mem c')))

end Situation

/-! ### Validity and progress of the recursive calls -/

section Progress

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ} {x : SetInst N} {D : LCoset N}

theorem sum_map_le_mul {α : Type*} {f : α → ℕ} {c : ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_map_le_mul (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    omega

/-- **The size of the split instance**: `|⋃ Lᵢ| = s |L| ≤ 2^{|A|} |L|` ([SW19, p. 22]). -/
theorem length_transBr_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (h : TransSit minOrbit x D) :
    (transBr branches (transB half x) x).length ≤ x.L.length * 2 ^ x.A.card := by
  rw [transBr, List.length_flatMap]
  refine sum_map_le_mul fun p hp => ?_
  simp only [List.length_map]
  exact length_branches_le hbr (h.stab hp).1 (h.transB_subset hhalf hp)

/-- The number of recursive calls of the transitive case: at most `2^{|A|} |L|`. -/
theorem length_transInsts_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (h : TransSit minOrbit x D) :
    (transInsts branches half liftRestr ser x).length ≤ x.L.length * 2 ^ x.A.card := by
  rw [transInsts, List.length_map, transBundles]
  exact (length_bundles_le _ _).trans (length_transBr_le hbr hhalf h)

/-- Every instance `(Lᵢ, A, C)` has at most `2^{|A|} |L|` pairs. -/
theorem transInst_length_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (h : TransSit minOrbit x D) {b : List (LCoset N × LCoset N)}
    (hb : b ∈ transBundles branches half liftRestr ser x) :
    (transInst x b).L.length ≤ x.L.length * 2 ^ x.A.card :=
  (sublist_transBundles hb).length_le.trans (length_transBr_le hbr hhalf h)

/-- **The halving of plan §6, E8**: the orbits of a branch group `Stab_Θ(Y)`, `Y = ℓ⁻¹(A₁^Can)`,
within `A` lie in `Y` or in `A ∖ Y`, so they have at most `⌈|A|/2⌉` points. -/
theorem maxOrbit_branch_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (h : TransSit minOrbit x D) {p : LCoset N × LCoset N} (hp : p ∈ x.L) {c : LCoset N}
    (hc : c ∈ branches p.2 (transB half x)) : maxOrbit c.group x.A ≤ (x.A.card + 1) / 2 := by
  have hc₁ := branch_rep_mem hbr hc
  have hsA : Stabilizes c.group x.A := (h.stab hp).1.mono (branch_group_le hbr hc)
  have hYA : (transB half x).map c.1⁻¹.toEmbedding ⊆ x.A := by
    intro v hv
    rw [mem_map_perm, inv_inv] at hv
    have := h.transB_subset hhalf hp hv
    rw [← map_of_mem (h.stab hp).1 hc₁, mem_map_perm, perm_inv_apply_apply] at this
    exact this
  have hYcard : ((transB half x).map c.1⁻¹.toEmbedding).card = x.A.card / 2 := by
    rw [card_map_perm, h.card_transB hhalf]
  have hsY : Stabilizes c.group ((transB half x).map c.1⁻¹.toEmbedding) := by
    refine stabilizes_iff_map_eq.2 fun σ hσ => ?_
    have h₁ : c.1 * σ ∈ c.carrier := LCoset.mul_mem_carrier (LCoset.rep_mem c) hσ
    have h₂ := ((mem_branch_iff hbr hc).1 h₁).2
    rw [mul_inv_rev, map_perm_mul] at h₂
    have h₃ := map_perm_inv_of_map_eq h₂
    rwa [inv_inv] at h₃
  generalize (transB half x).map c.1⁻¹.toEmbedding = Y at hYA hYcard hsY
  refine maxOrbit_le fun v hv => ?_
  by_cases hvY : v ∈ Y
  · have := Finset.card_le_card (orbitSet_subset hsY hvY)
    omega
  · have hvAY : v ∈ x.A \ Y := Finset.mem_sdiff.2 ⟨hv, hvY⟩
    have h₁ := Finset.card_le_card (orbitSet_subset (stabilizes_sdiff hsA hsY) hvAY)
    have h₂ := Finset.card_sdiff_add_card_eq_card hYA
    omega

/-- The largest orbit in the focus of a split instance is at most `⌈|A|/2⌉`. -/
theorem orbMax_transInst_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (h : TransSit minOrbit x D) {b : List (LCoset N × LCoset N)}
    (hb : b ∈ transBundles branches half liftRestr ser x) :
    orbMax (transInst x b) ≤ (x.A.card + 1) / 2 := by
  refine orbMax_le fun e he => ?_
  obtain ⟨p, hp, c, hc, rfl⟩ := mem_transBr.1 ((sublist_transBundles hb).subset he)
  exact maxOrbit_branch_le hbr hhalf h hp hc

/-- The arithmetic of p. 22: `2^{14⌈a/2⌉} c (2^a t + 1)³ < 2^{14a} c (t + 1)³` for `a ≥ 2`
(with `a ≤ O`, `o ≤ ⌈a/2⌉`, `k ≤ 2^a t`). -/
theorem pot_halving_lt {a t k o O c : ℕ} (ha : 2 ≤ a) (hk : k ≤ t * 2 ^ a)
    (ho : o ≤ (a + 1) / 2) (hO : a ≤ O) (hc : 0 < c) :
    2 ^ (14 * o) * c * (k + 1) ^ 3 < 2 ^ (14 * O) * c * (t + 1) ^ 3 := by
  have hP : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h1 : k + 1 ≤ 2 ^ a * (t + 1) := by
    calc k + 1 ≤ t * 2 ^ a + 2 ^ a := by omega
      _ = 2 ^ a * (t + 1) := by ring
  have h2 : (k + 1) ^ 3 ≤ 2 ^ (3 * a) * (t + 1) ^ 3 := by
    calc (k + 1) ^ 3 ≤ (2 ^ a * (t + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = 2 ^ (3 * a) * (t + 1) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm a 3]
  have h3 : 2 ^ (14 * o) ≤ 2 ^ (7 * a + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (7 * a + 7) * 2 ^ (3 * a) < 2 ^ (14 * O) := by
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < c * (t + 1) ^ 3 := by positivity
  generalize 2 ^ (14 * o) = X at h3 ⊢
  generalize 2 ^ (7 * a + 7) = Y at h3 h4
  generalize 2 ^ (3 * a) = Z at h2 h4
  generalize 2 ^ (14 * O) = W at h4 ⊢
  generalize (k + 1) ^ 3 = K at h2 ⊢
  generalize (t + 1) ^ 3 = T at h2 hpos ⊢
  calc X * c * K ≤ Y * c * (Z * T) := Nat.mul_le_mul (Nat.mul_le_mul_right c h3) h2
    _ = Y * Z * (c * T) := by ring
    _ < W * (c * T) := Nat.mul_lt_mul_of_pos_right h4 hpos
    _ = W * c * T := by ring

/-- **The instances `(Lᵢ, A, C)` are valid**: (C) by construction, (AC) by `pairwise_transBr`. -/
theorem transInst_valid (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hser : SerSpec ser) (hlr : LiftRestrSpec liftRestr) (h : TransSit minOrbit x D)
    {b : List (LCoset N × LCoset N)} (hb : b ∈ transBundles branches half liftRestr ser x)
    (D' : LCoset N) : setValid (transInst x b) D' := by
  have hsub := sublist_transBundles hb
  rw [setValid_iff]
  refine ⟨fun e he => stab_of_mem_transBr hbr h (hsub.subset he), fun e he e' he' => ?_,
    (pairwise_transBr hbr hhalf h).sublist hsub⟩
  exact (restrKey_eq_iff hser hlr (stab_of_mem_transBr hbr h (hsub.subset he)).2
    (stab_of_mem_transBr hbr h (hsub.subset he')).2).1
      (key_eq_of_mem_bundles (key := transKey liftRestr ser x) hb he he')

/-- **Progress of the transitive case** (p. 22): every instance `(Lᵢ, A, C)` is smaller in the
measure, although it may have more pairs than `L`. -/
theorem transInst_lt (hmo : MinOrbitSpec minOrbit) (hbr : BranchesSpec branches)
    (hhalf : HalfSpec half) (h : TransSit minOrbit x D) {b : List (LCoset N × LCoset N)}
    (hb : b ∈ transBundles branches half liftRestr ser x) (D₀ D' : LCoset N) :
    clSetMeasure N (transInst x b) D' < clSetMeasure N x D₀ := by
  unfold clSetMeasure
  exact pot_halving_lt h.two (transInst_length_le hbr hhalf h hb) (orbMax_transInst_le hbr hhalf h hb)
    (h.card_le_orbMax hmo) (Nat.succ_pos _)

end Progress

/-! ### Correctness -/

section Correct

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The domain of the transitive case. -/
def TransDom (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)) (m : ℕ)
    (x : SetInst N) (D : LCoset N) : Prop :=
  TransSit minOrbit x D ∧ clSetMeasure N x D ≤ m

/-- The canonical half is canonical. -/
theorem transB_isoBy (hhalf : HalfSpec half) {x y : SetInst N} {D D' : LCoset N}
    {φ : Perm (Fin N)} (hx : TransSit minOrbit x D) (hy : TransSit minOrbit y D')
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    transB half y = transB half x := by
  obtain ⟨hL, hA, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  obtain ⟨q, hq, -, hpq⟩ := (corr_of_isoBy_set hL).1 _ hx.hd_mem
  have h₁ := half_isoBy hhalf (hx.stab hx.hd_mem).1 hpq
  rw [hA] at h₁
  calc transB half y = half q.2 y.A := (hy.half_eq hhalf hq).symm
    _ = half (setHd x).2 x.A := h₁
    _ = transB half x := rfl

/-- The split pairs correspond. -/
theorem transBr_corr (hbr : BranchesSpec branches) {x y : SetInst N} {B : Finset (Fin N)}
    {φ : Perm (Fin N)} (hL : HFObj.IsoBy φ (.set (x.L.map setPair)) (.set (y.L.map setPair))) :
    HFObj.IsoBy φ (.set ((transBr branches B x).map setPair))
      (.set ((transBr branches B y).map setPair)) := by
  obtain ⟨h₁, h₂⟩ := corr_of_isoBy_set hL
  refine isoBy_set_map_iff.2 ⟨fun e he => ?_, fun e' he' => ?_⟩
  · obtain ⟨p, hp, c, hc, rfl⟩ := mem_transBr.1 he
    obtain ⟨q, hq, hp₁, hp₂⟩ := h₁ p hp
    obtain ⟨c', hc', hcc'⟩ := (branches_corr (B := B) hbr hp₂).1 c hc
    exact ⟨(q.1, c'), mem_transBr.2 ⟨q, hq, c', hc', rfl⟩, isoBy_setPair_iff.2 ⟨hp₁, hcc'⟩⟩
  · obtain ⟨q, hq, c', hc', rfl⟩ := mem_transBr.1 he'
    obtain ⟨p, hp, hp₁, hp₂⟩ := h₂ q hq
    obtain ⟨c, hc, hcc'⟩ := (branches_corr (B := B) hbr hp₂).2 c' hc'
    exact ⟨(p.1, c), mem_transBr.2 ⟨p, hp, c, hc, rfl⟩, isoBy_setPair_iff.2 ⟨hp₁, hcc'⟩⟩

/-- The groups `Lᵢ` of corresponding instances correspond. -/
theorem transBundles_corr (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hser : SerSpec ser) (hlr : LiftRestrSpec liftRestr) {x y : SetInst N} {D D' : LCoset N}
    {φ : Perm (Fin N)} (hx : TransSit minOrbit x D) (hy : TransSit minOrbit y D')
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    (∀ b ∈ transBundles branches half liftRestr ser x,
        ∃ b' ∈ transBundles branches half liftRestr ser y,
          HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair))) ∧
      ∀ b' ∈ transBundles branches half liftRestr ser y,
        ∃ b ∈ transBundles branches half liftRestr ser x,
          HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair)) := by
  obtain ⟨hL, -, hC, -⟩ := isoBy_pair_setEmb_iff.1 h
  have hB := transB_isoBy hhalf hx hy h
  have hbr' := transBr_corr (B := transB half x) hbr hL
  unfold transBundles
  rw [hB]
  exact corr_bundles hbr' fun e₁ he₁ e₂ he₂ e₁' he₁' e₂' he₂' h₁ h₂ =>
    restrKey_rel hser hlr hC (stab_of_mem_transBr hbr hx he₁).2 (stab_of_mem_transBr hbr hx he₂).2
      (stab_of_mem_transBr hbr hy he₁').2 (stab_of_mem_transBr hbr hy he₂').2 h₁ h₂

theorem transInsts_ne_nil (hbr : BranchesSpec branches) {x : SetInst N} {D : LCoset N}
    (h : TransSit minOrbit x D) :
    transInsts branches half liftRestr ser x ≠ [] := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (branches_ne_nil hbr (setHd x).2 (transB half x))
  have hmem : ((setHd x).1, c) ∈ transBr branches (transB half x) x :=
    mem_transBr.2 ⟨setHd x, h.hd_mem, c, hc, rfl⟩
  obtain ⟨b, hb, -⟩ := exists_mem_bundles (key := transKey liftRestr ser x) hmem
  rw [transInsts, ← List.length_pos_iff, List.length_map]
  exact List.length_pos_iff.2 (List.ne_nil_of_mem hb)

/-- **(CL1) of the transitive case.** -/
theorem transStep_isoBy (hmo : MinOrbitSpec minOrbit) (hmerge : MergeSpec merge)
    (hbr : BranchesSpec branches) (hhalf : HalfSpec half) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {setF : SetFn N} {m : ℕ}
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF)
    {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)} (hx : TransDom minOrbit m x D)
    (hy : TransDom minOrbit m y D')
    (h : HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2)) :
    HFObj.IsoBy φ (transStep merge branches half liftRestr ser setF x D).obj
      (transStep merge branches half liftRestr ser setF y D').obj := by
  obtain ⟨-, hA, hC, hD⟩ := isoBy_pair_setEmb_iff.1 h
  have hv : ∀ {z : SetInst N} {E : LCoset N}, TransDom minOrbit m z E →
      ∀ b ∈ transBundles branches half liftRestr ser z,
        setValid (transInst z b) E ∧ clSetMeasure N (transInst z b) E < m :=
    fun hz b hb => ⟨transInst_valid hbr hhalf hser hlr hz.1 hb _,
      lt_of_lt_of_le (transInst_lt hmo hbr hhalf hz.1 hb _ _) hz.2⟩
  obtain ⟨hb₁, hb₂⟩ := transBundles_corr hbr hhalf hser hlr hx.1 hy.1 h
  have hans : ∀ b ∈ transBundles branches half liftRestr ser x,
      ∀ b' ∈ transBundles branches half liftRestr ser y,
      HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair)) →
      HFObj.IsoBy φ (setF (transInst x b) D).obj (setF (transInst y b') D').obj :=
    fun b hb b' hb' e => hset.isoBy_coset_of_isoBy (hv hx b hb) (hv hy b' hb')
      (isoBy_setEmb_iff.2 ⟨e, hA, hC⟩) hD
  unfold transStep
  refine branch_isoBy hmerge hser h (fun Λ hΛ => ?_) (fun Λ' hΛ' => ?_) (fun Λ hΛ => ?_)
    (by rw [Ne, List.map_eq_nil_iff]; exact transInsts_ne_nil hbr hx.1)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hΛ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b', hb', e⟩ := hb₁ b hb
    exact ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨b', hb', rfl⟩, rfl⟩, hans b hb b' hb' e⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hΛ'
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, hb, e⟩ := hb₂ b' hb'
    exact ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩, hans b hb b' hb' e⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hΛ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    intro ℓ hℓ ℓ' hℓ'
    exact aut_transInst_le hbr hser hlr hx.1 hb (hset.inv_mul_mem_aut (hv hx b hb) hℓ hℓ')

/-- **Correctness of the transitive case.** -/
theorem isCL_transStep (hmo : MinOrbitSpec minOrbit) (hmerge : MergeSpec merge)
    (hbr : BranchesSpec branches) (hhalf : HalfSpec half) (hser : SerSpec ser)
    (hlr : LiftRestrSpec liftRestr) {setF : SetFn N} {m : ℕ}
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF) :
    IsCL setEmb (TransDom minOrbit m) (transStep merge branches half liftRestr ser setF) := by
  refine ⟨fun φ x y D D' hx hy h => LCoset.isoBy_obj_iff'.1
    (transStep_isoBy hmo hmerge hbr hhalf hser hlr hset hx hy h), fun x D hx => ?_⟩
  have hv : ∀ b ∈ transBundles branches half liftRestr ser x,
      setValid (transInst x b) D ∧ clSetMeasure N (transInst x b) D < m :=
    fun b hb => ⟨transInst_valid hbr hhalf hser hlr hx.1 hb _,
      lt_of_lt_of_le (transInst_lt hmo hbr hhalf hx.1 hb _ _) hx.2⟩
  refine branch_aut hmerge hser (fun Λ hΛ => ?_)
    (by rw [Ne, List.map_eq_nil_iff]; exact transInsts_ne_nil hbr hx.1)
    fun σ hσ => transStep_isoBy hmo hmerge hbr hhalf hser hlr hset hx hx (HFObj.mem_aut.1 hσ)
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hΛ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
  intro ℓ hℓ ℓ' hℓ'
  exact aut_transInst_le hbr hser hlr hx.1 hb (hset.inv_mul_mem_aut (hv b hb) hℓ hℓ')

end Correct

end CLSet

end ShortestVectorLIP.Algorithm.SW19
