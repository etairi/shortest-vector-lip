import ShortestVectorLIP.Algorithm.SW19.CLSetCore

/-!
# [SW19, Lemma 15] CL_Set: the cases `|L| = 0`, `|A| ≤ 1`, and unequal canonical triples (M9, F6a)

The first three cases of the algorithm CL_Set (arXiv:1806.07466v2, p. 19), as functions of CL_Int
and of CL_Set on smaller instances, with their correctness:

* `nilStep`: if `|L| = 0`, return `CL_Int(Label(A)↑V, Label(C)↑V; Δρ)` (an iterated instance);
  `isCL_nilStep`. The automorphism group of `((∅, A, C), Δρ)` is `Stab_Δ(A, C)` (plan §6, E6).
* `smallStep`: if `|A| ≤ 1`, sort `L` by `A^{τᵢ}` and return
  `CL_Int(Δ₁ρ₁, …, Δ_tρ_t, Θ₁τ₁, …, Θ_tτ_t; Δρ)`; `isCL_smallStep`. The order is strict
  (`nodup_smallKey`, [SW19]'s "(Correctness.)": for `A = {a}`, `Θᵢτᵢ|_{A∪C}` is determined by
  `τᵢ(a)` and `Θᵢτᵢ|_C`, which is common by (C); for `A = ∅`, (C) and (AC) give `|L| ≤ 1`).
* `tripleStep`: if the canonical triples `(A^{τᵢ}, C^{τᵢ}, Θᵢ^Can)` are not all equal, order `L` by
  them and return `CL_Set((L₁, A, C), …, (L_s, A, C); Δρ)`; `isCL_tripleStep`. Each class is a
  proper part of `L` (`tripleInsts_lt`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLSet

/-! ### `|L| = 0` -/

section Nil

variable {N : ℕ} {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}

/-- **Case `|L| = 0`** of CL_Set: `CL_Int(Label(A)↑V, Label(C)↑V; Δρ)`. -/
def nilStep (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N) (intF : IntFn N) (x : SetInst N)
    (D : LCoset N) : LCoset N :=
  iterCL intF [liftLabel x.A, liftLabel x.C] D

/-- **Correctness of the case `|L| = 0`.** -/
theorem isCL_nilStep (hll : LiftLabelSpec liftLabel) {intF : IntFn N}
    (hint : IsCL intEmb intValid intF) :
    IsCL setEmb (fun x D => setValid x D ∧ x.L = []) (nilStep liftLabel intF) := by
  have hit := isCL_iterCL hint fun _ _ _ _ _ => trivial
  refine hit.transfer (fun (x : SetInst N) _ => [liftLabel x.A, liftLabel x.C])
    (fun _ _ _ _ _ => trivial) ?_ ?_
  · intro φ x y D D' _ _ h
    obtain ⟨-, hA, hC, hD⟩ := isoBy_pair_setEmb_iff.1 h
    refine isoBy_pair_iff.2 ⟨?_, hD⟩
    rw [isoBy_tuple_map_iff]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · rw [← hA]
      exact liftLabel_isoBy hll x.A φ
    · rw [← hC]
      exact liftLabel_isoBy hll x.C φ
  · intro x D hx σ hσ
    rw [mem_aut_pair_iff, isoBy_tuple_map_iff, List.forall₂_cons, List.forall₂_cons] at hσ
    obtain ⟨⟨h₁, h₂, -⟩, hσD⟩ := hσ
    rw [mem_aut_pair_setEmb_iff, hx.2, List.map_nil]
    exact ⟨isoBy_set_nil σ, map_eq_of_isoBy_liftLabel hll h₁, map_eq_of_isoBy_liftLabel hll h₂, hσD⟩

end Nil

/-! ### `|A| ≤ 1` -/

section Small

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The sort key of the case `|A| ≤ 1`: the image `A^τ`. -/
def smallKey (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (A : Finset (Fin N))
    (p : LCoset N × LCoset N) : List ℕ :=
  ser (vsetObj (A.map p.2.1.toEmbedding))

/-- The pairs of `L` in increasing order of `A^{τᵢ}`. -/
def smallSorted (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) : List (LCoset N × LCoset N) :=
  (ordClasses (smallKey ser x.A) x.L).flatten

/-- The cosets `Δ₁ρ₁, …, Δ_tρ_t, Θ₁τ₁, …, Θ_tτ_t` of the case `|A| ≤ 1`. -/
def smallList (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) : List (LCoset N) :=
  (smallSorted ser x).map Prod.fst ++ (smallSorted ser x).map Prod.snd

/-- **Case `|A| ≤ 1`** of CL_Set: `CL_Int(Δ₁ρ₁, …, Δ_tρ_t, Θ₁τ₁, …, Θ_tτ_t; Δρ)` with
`A^{τ₁} ≺ … ≺ A^{τ_t}`. -/
def smallStep (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (intF : IntFn N) (x : SetInst N)
    (D : LCoset N) : LCoset N :=
  iterCL intF (smallList ser x) D

/-- With `|A| ≤ 1` and `Θ ≤ Stab(A)`, every labeling of `Θτ` agrees with `τ` on `A`. -/
theorem apply_eq_rep_of_card_le_one {P : LCoset N} {A : Finset (Fin N)} (hA : Stabilizes P.group A)
    (hcard : A.card ≤ 1) {ℓ : Perm (Fin N)} (hℓ : ℓ ∈ P.carrier) {a : Fin N} (ha : a ∈ A) :
    ℓ a = P.1 a := by
  have hδ : P.1⁻¹ * ℓ ∈ P.group := hℓ
  have h₁ : (P.1⁻¹ * ℓ) a = a := Finset.card_le_one.1 hcard _ (hA _ hδ a ha) a ha
  have e : ℓ = P.1 * (P.1⁻¹ * ℓ) := by group
  rw [e, Perm.mul_apply, h₁]

/-- **The order of the case `|A| ≤ 1` is strict** ([SW19], "(Correctness.)"). -/
theorem nodup_smallKey (hser : SerSpec ser) {x : SetInst N} {D : LCoset N} (hv : setValid x D)
    (hcard : x.A.card ≤ 1) : (x.L.map (smallKey ser x.A)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine (setValid_pairwise hv).imp_of_mem fun {p q} hp hq hpq hkey => hpq ?_
  have h := hser N (vsetObj (x.A.map p.2.1.toEmbedding)) (vsetObj (x.A.map q.2.1.toEmbedding))
  dsimp only at h
  rw [smallKey, smallKey, h, isoBy_vsetObj_iff, map_perm_one] at hkey
  have hagree : ∀ a ∈ x.A, p.2.1 a = q.2.1 a := by
    intro a ha
    have : p.2.1 a ∈ x.A.map q.2.1.toEmbedding := hkey ▸ Finset.mem_map_of_mem _ ha
    obtain ⟨b, hb, e⟩ := Finset.mem_map.1 this
    rw [← e, Finset.card_le_one.1 hcard b hb a ha]
    rfl
  have hC := setValid_condC hv hp hq
  have hsp := setValid_stab hv hp
  have hsq := setValid_stab hv hq
  refine ⟨fun ℓ hℓ => ?_, fun ℓ' hℓ' => ?_⟩
  · obtain ⟨ℓ', hℓ', e⟩ := hC.1 ℓ hℓ
    refine ⟨ℓ', hℓ', fun b hb => ?_⟩
    rcases Finset.mem_union.1 hb with hb | hb
    · rw [apply_eq_rep_of_card_le_one hsp.1 hcard hℓ hb,
        apply_eq_rep_of_card_le_one hsq.1 hcard hℓ' hb, hagree b hb]
    · exact e b hb
  · obtain ⟨ℓ, hℓ, e⟩ := hC.2 ℓ' hℓ'
    refine ⟨ℓ, hℓ, fun b hb => ?_⟩
    rcases Finset.mem_union.1 hb with hb | hb
    · rw [apply_eq_rep_of_card_le_one hsp.1 hcard hℓ hb,
        apply_eq_rep_of_card_le_one hsq.1 hcard hℓ' hb, hagree b hb]
    · exact e b hb

/-- With distinct keys, the classes of an ordered partition are singletons. -/
theorem singleton_of_mem_ordClasses {α : Type*} {key : α → List ℕ} {l : List α}
    (hnd : (l.map key).Nodup) {c : List α} (hc : c ∈ ordClasses key l) : ∃ a, c = [a] := by
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hc
  have hne := ne_nil_of_mem_ordClasses hc
  have hsub : ((l.filter fun x => decide (key x = k)).map key) ⊆ [k] := by
    intro k' hk'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk'
    exact List.mem_singleton.2 (of_decide_eq_true (List.mem_filter.1 hy).2)
  have hnd' := hnd.sublist
    (List.Sublist.map key (List.filter_sublist (p := fun x => decide (key x = k)) (l := l)))
  have hle := hnd'.length_le_of_subset hsub
  rw [List.length_map, List.length_singleton] at hle
  have hpos := List.length_pos_iff.2 hne
  exact List.length_eq_one_iff.1 (by omega)

theorem mem_smallSorted {x : SetInst N} {p : LCoset N × LCoset N} :
    p ∈ smallSorted ser x ↔ p ∈ x.L := by
  rw [smallSorted, List.mem_flatten]
  exact ⟨fun ⟨c, hc, hp⟩ => mem_of_mem_ordClasses hc hp, fun hp => exists_mem_ordClasses hp⟩

/-- **Correctness of the case `|A| ≤ 1`.** -/
theorem isCL_smallStep (hser : SerSpec ser) {intF : IntFn N} (hint : IsCL intEmb intValid intF) :
    IsCL setEmb (fun x D => setValid x D ∧ x.L ≠ [] ∧ x.A.card ≤ 1) (smallStep ser intF) := by
  have hit := isCL_iterCL hint fun _ _ _ _ _ => trivial
  refine hit.transfer (fun (x : SetInst N) _ => smallList ser x) (fun _ _ _ _ _ => trivial) ?_ ?_
  · intro φ x y D D' hx hy h
    obtain ⟨hL, hA, -, hD⟩ := isoBy_pair_setEmb_iff.1 h
    refine isoBy_pair_iff.2 ⟨?_, hD⟩
    obtain ⟨h₁, h₂⟩ := isoBy_set_map_iff.1 hL
    have hcl := isoBy_ordClasses (key := smallKey ser x.A) (key' := smallKey ser y.A) h₁ h₂
      fun p hp q _ hpq => by
        rw [smallKey, smallKey, ← hA, map_rep_of_isoBy (setValid_stab hx.1 hp).1
          (isoBy_setPair_iff.1 hpq).2]
    rw [isoBy_tuple_map_iff (e := fun c : List (LCoset N × LCoset N) => HFObj.set (c.map setPair))
      (e' := fun c : List (LCoset N × LCoset N) => HFObj.set (c.map setPair))] at hcl
    have hs : List.Forall₂ (fun p q => HFObj.IsoBy φ (setPair p) (setPair q)) (smallSorted ser x)
        (smallSorted ser y) :=
      forall₂_flatten_singletons hcl
        (fun c hc => singleton_of_mem_ordClasses (nodup_smallKey hser hx.1 hx.2.2) hc)
        (fun c hc => singleton_of_mem_ordClasses (nodup_smallKey hser hy.1 hy.2.2) hc)
        fun a b hab => by
          obtain ⟨b', hb', e⟩ := (isoBy_set_map_iff.1 hab).1 a List.mem_cons_self
          rwa [List.mem_singleton.1 hb'] at e
    rw [isoBy_tuple_map_iff, smallList, smallList]
    refine forall₂_append ?_ ?_
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hs.imp fun _ _ e => (isoBy_setPair_iff.1 e).1
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hs.imp fun _ _ e => (isoBy_setPair_iff.1 e).2
  · intro x D hx σ hσ
    rw [mem_aut_pair_iff, isoBy_tuple_map_iff, List.forall₂_same] at hσ
    obtain ⟨hσ₁, hσD⟩ := hσ
    have hfix : ∀ p ∈ x.L, HFObj.IsoBy σ (setPair p) (setPair p) := by
      intro p hp
      have hp' := (mem_smallSorted (ser := ser)).2 hp
      refine isoBy_setPair_iff.2 ⟨hσ₁ p.1 ?_, hσ₁ p.2 ?_⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem hp')
      · exact List.mem_append_right _ (List.mem_map_of_mem hp')
    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil _ hx.2.1
    have hσ₀ : σ ∈ p₀.2.group := LCoset.isoBy_obj_self_iff.1 (isoBy_setPair_iff.1 (hfix p₀ hp₀)).2
    obtain ⟨hsA, hsC⟩ := setValid_stab hx.1 hp₀
    rw [mem_aut_pair_setEmb_iff]
    refine ⟨isoBy_set_map_iff.2 ⟨fun p hp => ⟨p, hp, hfix p hp⟩, fun p hp => ⟨p, hp, hfix p hp⟩⟩,
      hsA.map_eq hσ₀, hsC.map_eq hσ₀, hσD⟩

end Small

/-! ### Unequal canonical triples -/

section Triple

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The instances `(L₁, A, C), …, (L_s, A, C)` of the ordered partition of `L` by the canonical
triples `(A^{τᵢ}, C^{τᵢ}, Θᵢ^Can)`. -/
def tripleInsts (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (x : SetInst N) : List (SetInst N) :=
  (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).map fun c => ⟨c, x.A, x.C⟩

/-- **Case "(D) fails"** of CL_Set: `CL_Set((L₁, A, C), …, (L_s, A, C); Δρ)`. -/
def tripleStep (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (setF : SetFn N) (x : SetInst N)
    (D : LCoset N) : LCoset N :=
  iterCL setF (tripleInsts ser x) D

/-- The instances of the case "(D) fails" are valid, and smaller when there are two classes. -/
theorem tripleInsts_valid {x : SetInst N} {D : LCoset N} (hv : setValid x D) {y : SetInst N}
    (hy : y ∈ tripleInsts ser x) (D' : LCoset N) :
    setValid y D' ∧ y.A = x.A ∧ y.C = x.C ∧ y.L.Sublist x.L := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hc
  exact ⟨setValid_sublist hv List.filter_sublist, rfl, rfl, List.filter_sublist⟩

/-- **Progress in the case "(D) fails"**: every class is smaller in the measure. -/
theorem tripleInsts_lt {x : SetInst N} {y : SetInst N}
    (h2 : 2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length)
    (hy : y ∈ tripleInsts ser x) (D D' : LCoset N) : clSetMeasure N y D' < clSetMeasure N x D := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  have hsub : c.Sublist x.L := by
    obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hc
    exact List.filter_sublist
  exact clSetMeasure_lt (orbMax_sublist hsub) le_rfl hsub.length_le
    (Or.inr (length_lt_of_mem_ordClasses h2 hc))

theorem length_tripleInsts_le (x : SetInst N) : (tripleInsts ser x).length ≤ x.L.length := by
  rw [tripleInsts, List.length_map]
  exact length_ordClasses_le _ _

/-- **Correctness of the case "(D) fails".** -/
theorem isCL_tripleStep (hser : SerSpec ser) {setF : SetFn N} {m : ℕ}
    (hset : IsCL setEmb (fun x D => setValid x D ∧ clSetMeasure N x D < m) setF) :
    IsCL setEmb (fun x D => (setValid x D ∧ clSetMeasure N x D ≤ m) ∧
      2 ≤ (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length) (tripleStep ser setF) := by
  have hit := isCL_iterCL hset fun _ D D' h _ => ⟨setValid_congr h.1, h.2⟩
  refine hit.transfer (fun (x : SetInst N) _ => tripleInsts ser x) ?_ ?_ ?_
  · intro x D hx y hy
    exact ⟨(tripleInsts_valid hx.1.1 hy D).1, lt_of_lt_of_le (tripleInsts_lt hx.2 hy D D) hx.1.2⟩
  · intro φ x y D D' hx hy h
    obtain ⟨hL, hA, hC, hD⟩ := isoBy_pair_setEmb_iff.1 h
    refine isoBy_pair_iff.2 ⟨?_, hD⟩
    obtain ⟨h₁, h₂⟩ := isoBy_set_map_iff.1 hL
    have hcl := isoBy_ordClasses (key := fun p => ser (tripleObj x.A x.C p))
      (key' := fun p => ser (tripleObj y.A y.C p)) h₁ h₂ fun p hp q _ hpq => by
        rw [← hA, ← hC]
        exact tripleKey_isoBy hser (setValid_stab hx.1.1 hp).1 (setValid_stab hx.1.1 hp).2
          (isoBy_setPair_iff.1 hpq).2
    rw [isoBy_tuple_map_iff (e := fun c : List (LCoset N × LCoset N) => HFObj.set (c.map setPair))
      (e' := fun c : List (LCoset N × LCoset N) => HFObj.set (c.map setPair))] at hcl
    rw [isoBy_tuple_map_iff, tripleInsts, tripleInsts, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact hcl.imp fun c c' e =>
      (isoBy_setEmb_iff (x := ⟨c, x.A, x.C⟩) (y := ⟨c', y.A, y.C⟩)).2 ⟨e, hA, hC⟩
  · intro x D hx σ hσ
    rw [mem_aut_pair_iff, isoBy_tuple_map_iff, List.forall₂_same] at hσ
    obtain ⟨hσ₁, hσD⟩ := hσ
    have hcls : ∀ c ∈ ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L,
        HFObj.IsoBy σ (.set (c.map setPair)) (.set (c.map setPair)) ∧
          x.A.map σ.toEmbedding = x.A ∧ x.C.map σ.toEmbedding = x.C := fun c hc =>
      isoBy_setEmb_iff.1 (hσ₁ ⟨c, x.A, x.C⟩ (List.mem_map_of_mem hc))
    obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _
      (List.ne_nil_of_length_pos (lt_of_lt_of_le (by norm_num) hx.2))
    rw [mem_aut_pair_setEmb_iff]
    exact ⟨isoBy_set_of_classes (fun p hp => exists_mem_ordClasses hp)
      (fun c hc p hp => mem_of_mem_ordClasses hc hp) fun c hc => (hcls c hc).1,
      (hcls c₀ hc₀).2.1, (hcls c₀ hc₀).2.2, hσD⟩

end Triple

end CLSet

end ShortestVectorLIP.Algorithm.SW19
