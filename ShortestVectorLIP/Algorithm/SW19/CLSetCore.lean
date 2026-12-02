import ShortestVectorLIP.Algorithm.SW19.Branch
import ShortestVectorLIP.Algorithm.SW19.Classes

/-!
# [SW19, Lemma 15] CL_Set: common definitions and lemmas (M9, F6)

Lemma 15 of [SW19] (arXiv:1806.07466v2, pp. 18–22) canonizes sets `L = {(Δᵢρᵢ, Θᵢτᵢ)}` of pairs
of labeling cosets with parameters `A` (the focus) and `C`, under the conditions `Θᵢ ≤ Stab(A, C)`,
(C) `Θᵢτᵢ|_C = Θⱼτⱼ|_C` and (AC) `Θᵢτᵢ|_{A∪C} ≠ Θⱼτⱼ|_{A∪C}` for `i ≠ j` (`setValid`). This file
collects what the five cases of the algorithm share (`Algorithm/SW19/CLSetBase.lean`,
`CLSetIntr.lean`, `CLSetTrans.lean`, assembled in `CLSet.lean`).

## Main definitions

* `CondD x`: Condition (D), all canonical triples `(A^{τᵢ}, C^{τᵢ}, Θᵢ^Can)` agree; `tripleObj`
  is the triple as an object, compared by `ser` (`tripleKey_eq_iff`).
* `lgroup P`: the group `Θ^Can = (Θτ)^τ` of labels of a labeling coset `P = Θτ` (Lean:
  `{g | g τ ∈ Θτ}`); `Θτ = Θ^Can ℓ` for every `ℓ ∈ Θτ` (`mul_mem_of_mem_lgroup`,
  `mul_inv_mem_lgroup`).
* `restrKey ser liftRestr B P = ser (liftRestr P B)`: a key of the restriction `P|_B`
  (`restrKey_eq_iff`).
* `orbitSet`, `maxOrbit`, `orbMax x` (the largest `Θᵢ`-orbit meeting the focus, over all `i`), and
  the measure `clSetMeasure N x D = 2^{14 a} (|A| + 1) (|L| + 1)³` with `a = orbMax x`, the
  potential `T` of [SW19, p. 22] (plan, D7) with `|A| + 1`, `|L| + 1` (plan §6, E4).

## Main results

* `setValid_iff`: (AC) as a pairwise condition on the list `L`; `setValid_sublist`.
* `isCL_ite`: canonical labelings glue along an isomorphism-invariant case distinction.
* `clSetMeasure_inv`: the measure is isomorphism invariant on valid instances (`|L|` is, since
  (AC) excludes repeated entries: `length_eq_of_isoBy`).
* Condition (D): `CondD.isoBy` (`τⱼ⁻¹ τᵢ` relabels `Θᵢτᵢ` to `Θⱼτⱼ` and fixes `A` and `C`), and
  the canonicity of the toolkit's choices under (D) (`half_eq_of_condD`, `minOrbit_eq_of_condD`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLSet

/-! ### Lists -/

section Lists

variable {α β : Type*}

/-- The maximum of a list of natural numbers (`0` for the empty list). -/
def lmax : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (lmax l)

theorem le_lmax {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ lmax l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem lmax_le {l : List ℕ} {M : ℕ} (h : ∀ a ∈ l, a ≤ M) : lmax l ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem forall₂_append {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- Corresponding entries of a list of singletons. -/
theorem forall₂_flatten_singletons {R : α → β → Prop} {S : List α → List β → Prop}
    {cs : List (List α)} {ds : List (List β)} (h : List.Forall₂ S cs ds)
    (hc : ∀ c ∈ cs, ∃ a, c = [a]) (hd : ∀ d ∈ ds, ∃ b, d = [b])
    (hS : ∀ a b, S [a] [b] → R a b) : List.Forall₂ R cs.flatten ds.flatten := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons c d cs ds hcd _ ih =>
    obtain ⟨a, rfl⟩ := hc c List.mem_cons_self
    obtain ⟨b, rfl⟩ := hd d List.mem_cons_self
    exact List.Forall₂.cons (hS a b hcd)
      (ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
        fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))

variable [DecidableEq β]

/-- Distinct bundles have distinct keys. -/
theorem pairwise_bundles (key : α → β) (l : List α) :
    (bundles key l).Pairwise fun b b' => ∀ x ∈ b, ∀ y ∈ b', key x ≠ key y := by
  rw [bundles, List.pairwise_map]
  refine (List.nodup_dedup (l.map key)).imp fun {k k'} hne x hx y hy => ?_
  rw [of_decide_eq_true (List.mem_filter.1 hx).2, of_decide_eq_true (List.mem_filter.1 hy).2]
  exact hne

/-- The bundles are sublists. -/
theorem sublist_of_mem_bundles {key : α → β} {l b : List α} (hb : b ∈ bundles key l) :
    b.Sublist l := by
  obtain ⟨x, -, rfl⟩ := mem_bundles_iff.1 hb
  exact List.filter_sublist

theorem length_bundles_eq_iff (key : α → β) (l : List α) :
    (bundles key l).length = l.length ↔ (l.map key).Nodup := by
  rw [bundles, List.length_map, ← List.dedup_eq_self]
  constructor
  · intro h
    exact (List.dedup_sublist _).eq_of_length (by rw [h, List.length_map])
  · intro h
    rw [h, List.length_map]

theorem length_bundles_eq_one_iff (key : α → β) {l : List α} (hl : l ≠ []) :
    (bundles key l).length = 1 ↔ ∀ x ∈ l, ∀ y ∈ l, key x = key y := by
  rw [bundles, List.length_map]
  constructor
  · intro h x hx y hy
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.1 h
    have hx' : key x ∈ (l.map key).dedup := List.mem_dedup.2 (List.mem_map_of_mem hx)
    have hy' : key y ∈ (l.map key).dedup := List.mem_dedup.2 (List.mem_map_of_mem hy)
    rw [hk, List.mem_singleton] at hx' hy'
    rw [hx', hy']
  · intro h
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil l hl
    have hsub : (l.map key).dedup ⊆ [key x₀] := by
      intro k hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hk)
      exact List.mem_singleton.2 (h y hy x₀ hx₀)
    have hle := (List.nodup_dedup (l.map key)).length_le_of_subset hsub
    have hpos : 0 < (l.map key).dedup.length :=
      List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_dedup.2 (List.mem_map_of_mem hx₀)))
    simp only [List.length_singleton] at hle
    omega

end Lists

/-! ### Restrictions -/

section Restr

variable {N : ℕ}

theorem restrEq_symm {C C' : LCoset N} {B : Finset (Fin N)} (h : RestrEq C C' B) :
    RestrEq C' C B := by
  refine ⟨fun ℓ' hℓ' => ?_, fun ℓ hℓ => ?_⟩
  · obtain ⟨ℓ, hℓ, e⟩ := h.2 ℓ' hℓ'
    exact ⟨ℓ, hℓ, fun b hb => (e b hb).symm⟩
  · obtain ⟨ℓ', hℓ', e⟩ := h.1 ℓ hℓ
    exact ⟨ℓ', hℓ', fun b hb => (e b hb).symm⟩

theorem restrEq_of_carrier_eq {C C' : LCoset N} (h : C.carrier = C'.carrier) (B : Finset (Fin N)) :
    RestrEq C C' B :=
  ⟨fun ℓ hℓ => ⟨ℓ, h ▸ hℓ, fun _ _ => rfl⟩, fun ℓ hℓ => ⟨ℓ, h ▸ hℓ, fun _ _ => rfl⟩⟩

theorem restrEq_refl (C : LCoset N) (B : Finset (Fin N)) : RestrEq C C B :=
  restrEq_of_carrier_eq rfl B

theorem restrEq_trans {C C' C'' : LCoset N} {B : Finset (Fin N)} (h : RestrEq C C' B)
    (h' : RestrEq C' C'' B) : RestrEq C C'' B := by
  refine ⟨fun ℓ hℓ => ?_, fun ℓ'' hℓ'' => ?_⟩
  · obtain ⟨ℓ', hℓ', e⟩ := h.1 ℓ hℓ
    obtain ⟨ℓ'', hℓ'', e'⟩ := h'.1 ℓ' hℓ'
    exact ⟨ℓ'', hℓ'', fun b hb => (e b hb).trans (e' b hb)⟩
  · obtain ⟨ℓ', hℓ', e'⟩ := h'.2 ℓ'' hℓ''
    obtain ⟨ℓ, hℓ, e⟩ := h.2 ℓ' hℓ'
    exact ⟨ℓ, hℓ, fun b hb => (e b hb).trans (e' b hb)⟩

theorem restrEq_mono {C C' : LCoset N} {B B' : Finset (Fin N)} (h : RestrEq C C' B)
    (hB : B' ⊆ B) : RestrEq C C' B' :=
  ⟨fun ℓ hℓ => let ⟨ℓ', hℓ', e⟩ := h.1 ℓ hℓ; ⟨ℓ', hℓ', fun b hb => e b (hB hb)⟩,
    fun ℓ' hℓ' => let ⟨ℓ, hℓ, e⟩ := h.2 ℓ' hℓ'; ⟨ℓ, hℓ, fun b hb => e b (hB hb)⟩⟩

/-- Restrictions are equivariant (one direction). -/
theorem restrEq_isoBy_of {C C' E E' : LCoset N} {φ : Perm (Fin N)} {B : Finset (Fin N)}
    (hC : HFObj.IsoBy φ C.obj E.obj) (hC' : HFObj.IsoBy φ C'.obj E'.obj) (h : RestrEq C C' B) :
    RestrEq E E' (B.map φ.toEmbedding) := by
  rw [LCoset.isoBy_obj_iff] at hC hC'
  refine ⟨fun ℓ hℓ => ?_, fun ℓ' hℓ' => ?_⟩
  · obtain ⟨m, hm, e⟩ := h.1 (ℓ * φ) ((hC ℓ).1 hℓ)
    refine ⟨m * φ⁻¹, (hC' _).2 (by rwa [inv_mul_cancel_right]), fun b hb => ?_⟩
    rw [mem_map_perm] at hb
    have := e _ hb
    simp only [Perm.mul_apply, perm_apply_inv_apply] at this ⊢
    exact this
  · obtain ⟨m, hm, e⟩ := h.2 (ℓ' * φ) ((hC' ℓ').1 hℓ')
    refine ⟨m * φ⁻¹, (hC _).2 (by rwa [inv_mul_cancel_right]), fun b hb => ?_⟩
    rw [mem_map_perm] at hb
    have := e _ hb
    simp only [Perm.mul_apply, perm_apply_inv_apply] at this ⊢
    exact this

/-- **Restrictions are equivariant**: `(Θτ)^φ|_{φ(B)} = (Θ'τ')^φ|_{φ(B)}` iff `Θτ|_B = Θ'τ'|_B`. -/
theorem restrEq_isoBy {C C' E E' : LCoset N} {φ : Perm (Fin N)} {B : Finset (Fin N)}
    (hC : HFObj.IsoBy φ C.obj E.obj) (hC' : HFObj.IsoBy φ C'.obj E'.obj) :
    RestrEq C C' B ↔ RestrEq E E' (B.map φ.toEmbedding) := by
  refine ⟨restrEq_isoBy_of hC hC', fun h => ?_⟩
  have := restrEq_isoBy_of hC.symm hC'.symm h
  rwa [← map_perm_mul, inv_mul_cancel, map_perm_one] at this

end Restr

/-! ### Labeling cosets -/

section Cosets

variable {N : ℕ}

theorem mem_of_isoBy {P Q : LCoset N} {φ : Perm (Fin N)} (h : HFObj.IsoBy φ P.obj Q.obj)
    {ℓ : Perm (Fin N)} : ℓ ∈ Q.carrier ↔ ℓ * φ ∈ P.carrier :=
  LCoset.isoBy_obj_iff.1 h ℓ

/-- If `ψ` relates `P` to `Q` and some labeling `ℓ₀` of `Q` has `ℓ₀ σ ∈ P`, then `σ` relates
`P` to `Q` as well (the cosets are cosets of the same group of labels). -/
theorem isoBy_obj_of_isoBy_of_mem {P Q : LCoset N} {ψ σ ℓ₀ : Perm (Fin N)}
    (hψ : HFObj.IsoBy ψ P.obj Q.obj) (hℓ₀ : ℓ₀ ∈ Q.carrier) (hσ : ℓ₀ * σ ∈ P.carrier) :
    HFObj.IsoBy σ P.obj Q.obj := by
  rw [LCoset.isoBy_obj_iff] at hψ ⊢
  have h₁ : ℓ₀ * ψ ∈ P.carrier := (hψ ℓ₀).1 hℓ₀
  have hδ : ψ⁻¹ * σ ∈ P.group := by
    have := LCoset.inv_mul_mem_group h₁ hσ
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
  intro ℓ
  rw [hψ ℓ]
  constructor
  · intro h
    have := LCoset.mul_mem_carrier h hδ
    rwa [mul_assoc, mul_inv_cancel_left] at this
  · intro h
    have := LCoset.mul_mem_carrier h (P.group.inv_mem hδ)
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this

/-- A group stabilizing `B` is conjugated to one stabilizing `φ(B)`. -/
theorem stabilizes_of_isoBy {P Q : LCoset N} {φ : Perm (Fin N)} (h : HFObj.IsoBy φ P.obj Q.obj)
    {B : Finset (Fin N)} (hB : Stabilizes P.group B) :
    Stabilizes Q.group (B.map φ.toEmbedding) := by
  intro σ hσ b hb
  have hσ' : φ⁻¹ * σ * φ ∈ P.group := (LCoset.mem_group_of_isoBy h).1 hσ
  rw [mem_map_perm] at hb ⊢
  have := hB _ hσ' _ hb
  simpa only [Perm.mul_apply, perm_apply_inv_apply] using this

/-- `A^Can = ρ(A)` does not depend on the labeling of `Δρ` chosen, for `Δ ≤ Stab(A)`. -/
theorem map_of_mem {P : LCoset N} {A : Finset (Fin N)} (hA : Stabilizes P.group A)
    {ℓ : Perm (Fin N)} (hℓ : ℓ ∈ P.carrier) : A.map ℓ.toEmbedding = A.map P.1.toEmbedding := by
  have hδ : P.1⁻¹ * ℓ ∈ P.group := hℓ
  have e : ℓ = P.1 * (P.1⁻¹ * ℓ) := by group
  rw [e, map_perm_mul, hA.map_eq hδ]

/-- `A^Can` is invariant under relabeling (for `Δ ≤ Stab(A)`). -/
theorem map_rep_of_isoBy {P Q : LCoset N} {A : Finset (Fin N)} {φ : Perm (Fin N)}
    (hA : Stabilizes P.group A) (h : HFObj.IsoBy φ P.obj Q.obj) :
    (A.map φ.toEmbedding).map Q.1.toEmbedding = A.map P.1.toEmbedding := by
  rw [← map_perm_mul]
  exact map_of_mem hA ((mem_of_isoBy h).1 (LCoset.rep_mem Q))

/-- **The group of labels** `Θ^Can = (Θτ)^τ` of a labeling coset `Θτ` (Lean: the labelings `g`
with `g τ ∈ Θτ`, the group `τ Θ τ⁻¹`). -/
abbrev lgroup (P : LCoset N) : Set (Perm (Fin N)) :=
  (P.relabel P.1).carrier

theorem mem_lgroup {P : LCoset N} {g : Perm (Fin N)} : g ∈ lgroup P ↔ g * P.1 ∈ P.carrier :=
  LCoset.mem_carrier_relabel

/-- `Θτ = Θ^Can ℓ`: left multiplication by labels of `Θ^Can`. -/
theorem mul_mem_of_mem_lgroup {P : LCoset N} {g ℓ : Perm (Fin N)} (hg : g ∈ lgroup P)
    (hℓ : ℓ ∈ P.carrier) : g * ℓ ∈ P.carrier := by
  rw [mem_lgroup] at hg
  have hδ : P.1⁻¹ * ℓ ∈ P.group := hℓ
  have := LCoset.mul_mem_carrier hg hδ
  rwa [mul_assoc, mul_inv_cancel_left] at this

/-- Two labelings of `Θτ` differ by a label of `Θ^Can`. -/
theorem mul_inv_mem_lgroup {P : LCoset N} {ℓ ℓ' : Perm (Fin N)} (hℓ : ℓ ∈ P.carrier)
    (hℓ' : ℓ' ∈ P.carrier) : ℓ' * ℓ⁻¹ ∈ lgroup P := by
  rw [mem_lgroup]
  have hδ : P.1⁻¹ * ℓ ∈ P.group := hℓ
  have := LCoset.mul_mem_carrier hℓ' (P.group.inv_mem hδ)
  rwa [mul_inv_rev, inv_inv, ← mul_assoc] at this

theorem inv_mem_lgroup {P : LCoset N} {g : Perm (Fin N)} (hg : g ∈ lgroup P) : g⁻¹ ∈ lgroup P := by
  have h₁ : g * P.1 ∈ P.carrier := mem_lgroup.1 hg
  have := mul_inv_mem_lgroup h₁ (LCoset.rep_mem P)
  rwa [mul_inv_rev, mul_inv_cancel_left] at this

/-- Cosets with the same group of labels are related by `τ_Q⁻¹ τ_P`. -/
theorem isoBy_of_lgroup_eq {P Q : LCoset N} (h : lgroup P = lgroup Q) :
    HFObj.IsoBy (Q.1⁻¹ * P.1) P.obj Q.obj := by
  rw [LCoset.isoBy_obj_iff]
  intro ℓ
  have e1 : ℓ ∈ Q.carrier ↔ ℓ * Q.1⁻¹ ∈ lgroup Q := by rw [mem_lgroup, inv_mul_cancel_right]
  rw [e1, ← h, mem_lgroup, mul_assoc]

/-- The group of labels is invariant under relabeling. -/
theorem lgroup_eq_of_isoBy {P Q : LCoset N} {φ : Perm (Fin N)} (h : HFObj.IsoBy φ P.obj Q.obj) :
    lgroup Q = lgroup P := by
  ext g
  rw [mem_lgroup, mem_lgroup, mem_of_isoBy h]
  have hδ : P.1⁻¹ * (Q.1 * φ) ∈ P.group := (mem_of_isoBy h).1 (LCoset.rep_mem Q)
  constructor
  · intro hg
    have := LCoset.mul_mem_carrier hg (P.group.inv_mem hδ)
    have e : g * Q.1 * φ * (P.1⁻¹ * (Q.1 * φ))⁻¹ = g * P.1 := by group
    rwa [e] at this
  · intro hg
    have := LCoset.mul_mem_carrier hg hδ
    have e : g * P.1 * (P.1⁻¹ * (Q.1 * φ)) = g * Q.1 * φ := by group
    rwa [e] at this

/-- **Restrictions of cosets of the same group of labels**: if some labelings `ℓ ∈ P` and
`ℓ' ∈ Q` agree on `E`, then `P|_E = Q|_E`. -/
theorem restrEq_of_agree {P Q : LCoset N} (hlg : lgroup P = lgroup Q) {E : Finset (Fin N)}
    {ℓ ℓ' : Perm (Fin N)} (hℓ : ℓ ∈ P.carrier) (hℓ' : ℓ' ∈ Q.carrier)
    (hag : ∀ v ∈ E, ℓ v = ℓ' v) : RestrEq P Q E := by
  refine ⟨fun m hm => ?_, fun m' hm' => ?_⟩
  · have hg : m * ℓ⁻¹ ∈ lgroup Q := hlg ▸ mul_inv_mem_lgroup hℓ hm
    refine ⟨m * ℓ⁻¹ * ℓ', mul_mem_of_mem_lgroup hg hℓ', fun v hv => ?_⟩
    simp only [Perm.mul_apply, ← hag v hv, perm_inv_apply_apply]
  · have hg : m' * ℓ'⁻¹ ∈ lgroup P := hlg ▸ mul_inv_mem_lgroup hℓ' hm'
    refine ⟨m' * ℓ'⁻¹ * ℓ, mul_mem_of_mem_lgroup hg hℓ, fun v hv => ?_⟩
    simp only [Perm.mul_apply, hag v hv, perm_inv_apply_apply]

end Cosets

/-! ### Validity -/

section Validity

variable {N : ℕ}

/-- Condition (AC) in pairwise form. -/
theorem ac_iff_pairwise {l : List (LCoset N × LCoset N)} {E : Finset (Fin N)} :
    (∀ i j : Fin l.length, i ≠ j → ¬RestrEq l[i].2 l[j].2 E) ↔
      l.Pairwise fun p q => ¬RestrEq p.2 q.2 E := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    exact h ⟨i, hi⟩ ⟨j, hj⟩ fun e => by
      rw [Fin.ext_iff] at e
      exact absurd e (Nat.ne_of_lt hij)
  · intro h i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact h i j i.2 j.2 hlt
    · exact fun hr => h j i j.2 i.2 hlt (restrEq_symm hr)

/-- **Validity of CL_Set**, with (AC) as a pairwise condition on `L`. -/
theorem setValid_iff {x : SetInst N} {D : LCoset N} :
    setValid x D ↔ (∀ p ∈ x.L, Stabilizes p.2.group x.A ∧ Stabilizes p.2.group x.C) ∧
      (∀ p ∈ x.L, ∀ q ∈ x.L, RestrEq p.2 q.2 x.C) ∧
      x.L.Pairwise fun p q => ¬RestrEq p.2 q.2 (x.A ∪ x.C) := by
  rw [setValid, ac_iff_pairwise]

/-- Validity does not involve the allowed labelings. -/
theorem setValid_congr {x : SetInst N} {D D' : LCoset N} (h : setValid x D) : setValid x D' :=
  h

/-- Validity passes to sublists (with the same parameters). -/
theorem setValid_sublist {x : SetInst N} {D D' : LCoset N} (h : setValid x D)
    {l : List (LCoset N × LCoset N)} (hl : l.Sublist x.L) : setValid ⟨l, x.A, x.C⟩ D' := by
  rw [setValid_iff] at h ⊢
  exact ⟨fun p hp => h.1 p (hl.subset hp), fun p hp q hq => h.2.1 p (hl.subset hp) q (hl.subset hq),
    h.2.2.sublist hl⟩

theorem setValid_stab {x : SetInst N} {D : LCoset N} (h : setValid x D) {p : LCoset N × LCoset N}
    (hp : p ∈ x.L) : Stabilizes p.2.group x.A ∧ Stabilizes p.2.group x.C :=
  h.1 p hp

theorem setValid_condC {x : SetInst N} {D : LCoset N} (h : setValid x D)
    {p q : LCoset N × LCoset N} (hp : p ∈ x.L) (hq : q ∈ x.L) : RestrEq p.2 q.2 x.C :=
  h.2.1 p hp q hq

theorem setValid_pairwise {x : SetInst N} {D : LCoset N} (h : setValid x D) :
    x.L.Pairwise fun p q => ¬RestrEq p.2 q.2 (x.A ∪ x.C) :=
  (setValid_iff.1 h).2.2

end Validity

/-! ### The objects `(L, A, C)` -/

section Objects

variable {N : ℕ}

theorem isoBy_setEmb_iff {x y : SetInst N} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ (setEmb x) (setEmb y) ↔
      HFObj.IsoBy φ (.set (x.L.map setPair)) (.set (y.L.map setPair)) ∧
        x.A.map φ.toEmbedding = y.A ∧ x.C.map φ.toEmbedding = y.C := by
  rw [setEmb, setEmb, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff,
    isoBy_vsetObj_iff, isoBy_vsetObj_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, isoBy_tuple_nil φ⟩⟩

theorem isoBy_pair_setEmb_iff {x y : SetInst N} {D D' : LCoset N} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ (HFObj.pair (setEmb x) D.1 D.2) (HFObj.pair (setEmb y) D'.1 D'.2) ↔
      HFObj.IsoBy φ (.set (x.L.map setPair)) (.set (y.L.map setPair)) ∧
        x.A.map φ.toEmbedding = y.A ∧ x.C.map φ.toEmbedding = y.C ∧
          HFObj.IsoBy φ D.obj D'.obj := by
  rw [isoBy_pair_iff, isoBy_setEmb_iff, and_assoc, and_assoc]

theorem mem_aut_pair_setEmb_iff {x : SetInst N} {D : LCoset N} {σ : Perm (Fin N)} :
    σ ∈ HFObj.aut (HFObj.pair (setEmb x) D.1 D.2) ↔
      HFObj.IsoBy σ (.set (x.L.map setPair)) (.set (x.L.map setPair)) ∧
        x.A.map σ.toEmbedding = x.A ∧ x.C.map σ.toEmbedding = x.C ∧ σ ∈ D.group := by
  rw [HFObj.mem_aut, isoBy_pair_setEmb_iff, LCoset.isoBy_obj_self_iff]

/-- The pairs of two sets correspond (both directions). -/
theorem corr_of_isoBy_set {l l' : List (LCoset N × LCoset N)} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (.set (l.map setPair)) (.set (l'.map setPair))) :
    (∀ p ∈ l, ∃ q ∈ l', HFObj.IsoBy φ p.1.obj q.1.obj ∧ HFObj.IsoBy φ p.2.obj q.2.obj) ∧
      ∀ q ∈ l', ∃ p ∈ l, HFObj.IsoBy φ p.1.obj q.1.obj ∧ HFObj.IsoBy φ p.2.obj q.2.obj := by
  obtain ⟨h₁, h₂⟩ := isoBy_set_map_iff.1 h
  exact ⟨fun p hp => let ⟨q, hq, e⟩ := h₁ p hp; ⟨q, hq, isoBy_setPair_iff.1 e⟩,
    fun q hq => let ⟨p, hp, e⟩ := h₂ q hq; ⟨p, hp, isoBy_setPair_iff.1 e⟩⟩

theorem isoBy_tuple_map_iff {α β : Type*} {e : α → HFObj N} {e' : β → HFObj N} {l : List α}
    {l' : List β} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ (.tuple (l.map e)) (.tuple (l'.map e')) ↔
      List.Forall₂ (fun a b => HFObj.IsoBy φ (e a) (e' b)) l l' := by
  rw [CanonTransporter.isoBy_tuple_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]

/-- A relabeling fixing every class of a covering of `l` (as a set) fixes `l` as a set. -/
theorem isoBy_set_of_classes {α : Type*} {e : α → HFObj N} {l : List α} {cs : List (List α)}
    {σ : Perm (Fin N)} (hcov : ∀ a ∈ l, ∃ c ∈ cs, a ∈ c) (hsub : ∀ c ∈ cs, ∀ a ∈ c, a ∈ l)
    (h : ∀ c ∈ cs, HFObj.IsoBy σ (.set (c.map e)) (.set (c.map e))) :
    HFObj.IsoBy σ (.set (l.map e)) (.set (l.map e)) := by
  rw [isoBy_set_map_iff]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, hac⟩ := hcov a ha
    obtain ⟨b, hb, hab⟩ := (isoBy_set_map_iff.1 (h c hc)).1 a hac
    exact ⟨b, hsub c hc b hb, hab⟩
  · obtain ⟨c, hc, hbc⟩ := hcov b hb
    obtain ⟨a, ha, hab⟩ := (isoBy_set_map_iff.1 (h c hc)).2 b hbc
    exact ⟨a, hsub c hc a ha, hab⟩

end Objects

/-! ### Ordered partitions and bundles of pairs -/

section Partitions

variable {N : ℕ}

/-- The first pair of a list (a default pair for the empty list). -/
def firstPair (l : List (LCoset N × LCoset N)) : LCoset N × LCoset N :=
  l.headD ((1, []), (1, []))

theorem firstPair_mem {l : List (LCoset N × LCoset N)} (h : l ≠ []) : firstPair l ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons p l => exact List.mem_cons_self

/-- The first pair of `L`. -/
abbrev setHd (x : SetInst N) : LCoset N × LCoset N :=
  firstPair x.L

/-- **Ordered partitions are isomorphism invariant**, relative to a correspondence `R` of the
entries (`isoBy_ordClasses` asks the keys to agree on all related entries, here only on the
entries related by `R`). -/
theorem isoBy_ordClasses_rel {α β : Type*} {e : α → HFObj N} {e' : β → HFObj N}
    {key : α → List ℕ} {key' : β → List ℕ} {l : List α} {l' : List β} {φ : Perm (Fin N)}
    (R : α → β → Prop) (h₁ : ∀ x ∈ l, ∃ y ∈ l', R x y) (h₂ : ∀ y ∈ l', ∃ x ∈ l, R x y)
    (hR : ∀ x ∈ l, ∀ y ∈ l', R x y → HFObj.IsoBy φ (e x) (e' y))
    (hkey : ∀ x ∈ l, ∀ y ∈ l', R x y → key x = key' y) :
    HFObj.IsoBy φ (.tuple ((ordClasses key l).map fun c => .set (c.map e)))
      (.tuple ((ordClasses key' l').map fun c => .set (c.map e'))) := by
  have hks : keyList key l = keyList key' l' := by
    refine keyList_eq fun k => ⟨fun ⟨x, hx, hk⟩ => ?_, fun ⟨y, hy, hk⟩ => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := h₁ x hx
      exact ⟨y, hy, (hkey x hx y hy hxy).symm.trans hk⟩
    · obtain ⟨x, hx, hxy⟩ := h₂ y hy
      exact ⟨x, hx, (hkey x hx y hy hxy).trans hk⟩
  rw [ordClasses, ordClasses, hks, List.map_map, List.map_map, CanonTransporter.isoBy_tuple_iff,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro k _
  simp only [Function.comp_apply]
  rw [isoBy_set_map_iff]
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨hxl, hxk⟩ := List.mem_filter.1 hx
    obtain ⟨y, hy, hxy⟩ := h₁ x hxl
    refine ⟨y, List.mem_filter.2 ⟨hy, decide_eq_true ?_⟩, hR x hxl y hy hxy⟩
    rw [← hkey x hxl y hy hxy]
    exact of_decide_eq_true hxk
  · obtain ⟨hyl, hyk⟩ := List.mem_filter.1 hy
    obtain ⟨x, hx, hxy⟩ := h₂ y hyl
    refine ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true ?_⟩, hR x hx y hyl hxy⟩
    rw [hkey x hx y hyl hxy]
    exact of_decide_eq_true hyk

theorem sublist_of_mem_ordClasses {α : Type*} {key : α → List ℕ} {l c : List α}
    (hc : c ∈ ordClasses key l) : c.Sublist l := by
  obtain ⟨k, -, rfl⟩ := mem_ordClasses_iff.1 hc
  exact List.filter_sublist

/-- **Bundles of pairs correspond** under a relabeling preserving equality of keys. -/
theorem corr_bundles {γ : Type*} [DecidableEq γ] {key key' : LCoset N × LCoset N → γ}
    {l l' : List (LCoset N × LCoset N)} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (.set (l.map setPair)) (.set (l'.map setPair)))
    (hrel : ∀ p₁ ∈ l, ∀ p₂ ∈ l, ∀ q₁ ∈ l', ∀ q₂ ∈ l', HFObj.IsoBy φ (setPair p₁) (setPair q₁) →
      HFObj.IsoBy φ (setPair p₂) (setPair q₂) → (key p₁ = key p₂ ↔ key' q₁ = key' q₂)) :
    (∀ b ∈ bundles key l, ∃ b' ∈ bundles key' l',
        HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair))) ∧
      ∀ b' ∈ bundles key' l', ∃ b ∈ bundles key l,
        HFObj.IsoBy φ (.set (b.map setPair)) (.set (b'.map setPair)) := by
  obtain ⟨h₁, h₂⟩ := isoBy_set_map_iff.1 h
  exact isoBy_set_map_iff.1 (isoBy_bundles h₁ h₂ hrel)

/-- A relabeling permuting the bundles of `l` (as sets) fixes `l` as a set. -/
theorem isoBy_set_of_bundles {γ : Type*} [DecidableEq γ] {key : LCoset N × LCoset N → γ}
    {l : List (LCoset N × LCoset N)} {σ : Perm (Fin N)}
    (h₁ : ∀ b ∈ bundles key l, ∃ b' ∈ bundles key l,
      HFObj.IsoBy σ (.set (b.map setPair)) (.set (b'.map setPair)))
    (h₂ : ∀ b' ∈ bundles key l, ∃ b ∈ bundles key l,
      HFObj.IsoBy σ (.set (b.map setPair)) (.set (b'.map setPair))) :
    HFObj.IsoBy σ (.set (l.map setPair)) (.set (l.map setPair)) := by
  have h := isoBy_of_isoBy_bundles (e := setPair) (e' := setPair) (key := key) (key' := key)
    (l := l) (l' := l) (isoBy_set_map_iff.2 ⟨h₁, h₂⟩)
  exact isoBy_set_map_iff.2 h

variable {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **Object replacement for bundles, backward direction** ([SW19, Lemma 9] relative to `Δρ`, the
step "`Λ` canonizes `(J₁, …, J_r, Δρ)`" of p. 21): if `σ` permutes the canonical labelings of the
bundles within each class of equal canonical forms, it permutes the bundle instances. -/
theorem isoBy_insts_of_answers (hser : SerSpec ser) {V : SetInst N → LCoset N → Prop}
    {setF : SetFn N} (hset : IsCL setEmb V setF) {bs : List (List (LCoset N × LCoset N))}
    {inst : List (LCoset N × LCoset N) → SetInst N} {D : LCoset N} {σ : Perm (Fin N)}
    (hv : ∀ b ∈ bs, V (inst b) D)
    (hcl : ∀ cl ∈ ordClasses (fun b => cform ser (setEmb (inst b)) (setF (inst b) D)) bs,
      (∀ b ∈ cl, ∃ b' ∈ cl, HFObj.IsoBy σ (setF (inst b) D).obj (setF (inst b') D).obj) ∧
        ∀ b' ∈ cl, ∃ b ∈ cl, HFObj.IsoBy σ (setF (inst b) D).obj (setF (inst b') D).obj) :
    (∀ b ∈ bs, ∃ b' ∈ bs, HFObj.IsoBy σ (setEmb (inst b)) (setEmb (inst b'))) ∧
      ∀ b' ∈ bs, ∃ b ∈ bs, HFObj.IsoBy σ (setEmb (inst b)) (setEmb (inst b')) := by
  have key : ∀ cl ∈ ordClasses (fun b => cform ser (setEmb (inst b)) (setF (inst b) D)) bs,
      ∀ b ∈ cl, ∀ b' ∈ cl, HFObj.IsoBy σ (setF (inst b) D).obj (setF (inst b') D).obj →
        HFObj.IsoBy σ (setEmb (inst b)) (setEmb (inst b')) := by
    intro cl hcl' b hb b' hb' h
    have hbs := mem_of_mem_ordClasses hcl' hb
    have hbs' := mem_of_mem_ordClasses hcl' hb'
    have hs := (hset.sameForm_iff_cform_eq hser (hv b hbs) (hv b' hbs')).2
      (key_eq_of_mem_ordClasses hcl' hb hb')
    exact hset.isoBy_of_isoBy_coset (hv b hbs) hs h
  refine ⟨fun b hb => ?_, fun b' hb' => ?_⟩
  · obtain ⟨cl, hcl', hbc⟩ := exists_mem_ordClasses
      (key := fun b => cform ser (setEmb (inst b)) (setF (inst b) D)) hb
    obtain ⟨b', hb', h⟩ := (hcl cl hcl').1 b hbc
    exact ⟨b', mem_of_mem_ordClasses hcl' hb', key cl hcl' b hbc b' hb' h⟩
  · obtain ⟨cl, hcl', hbc⟩ := exists_mem_ordClasses
      (key := fun b => cform ser (setEmb (inst b)) (setF (inst b) D)) hb'
    obtain ⟨b, hb, h⟩ := (hcl cl hcl').2 b' hbc
    exact ⟨b, mem_of_mem_ordClasses hcl' hb, key cl hcl' b hb b' hbc h⟩

end Partitions

/-! ### More on labeling cosets and sets of vertices -/

section More

variable {N : ℕ}

theorem isoBy_obj_of_carrier_eq {P Q Q' : LCoset N} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ P.obj Q.obj) (e : Q.carrier = Q'.carrier) : HFObj.IsoBy φ P.obj Q'.obj := by
  rw [LCoset.isoBy_obj_iff] at h ⊢
  intro ℓ
  rw [← e]
  exact h ℓ

theorem stabilizes_union {G : Subgroup (Perm (Fin N))} {B B' : Finset (Fin N)}
    (h : Stabilizes G B) (h' : Stabilizes G B') : Stabilizes G (B ∪ B') := by
  intro σ hσ b hb
  rcases Finset.mem_union.1 hb with hb | hb
  · exact Finset.mem_union_left _ (h σ hσ b hb)
  · exact Finset.mem_union_right _ (h' σ hσ b hb)

theorem stabilizes_sdiff {G : Subgroup (Perm (Fin N))} {B B' : Finset (Fin N)}
    (h : Stabilizes G B) (h' : Stabilizes G B') : Stabilizes G (B \ B') := by
  intro σ hσ b hb
  rw [Finset.mem_sdiff] at hb ⊢
  refine ⟨h σ hσ b hb.1, fun hb' => hb.2 ?_⟩
  have := h' σ⁻¹ (G.inv_mem hσ) _ hb'
  rwa [perm_inv_apply_apply] at this

theorem stabilizes_univ (G : Subgroup (Perm (Fin N))) : Stabilizes G Finset.univ :=
  fun _ _ _ _ => Finset.mem_univ _

theorem map_perm_univ (σ : Perm (Fin N)) :
    (Finset.univ : Finset (Fin N)).map σ.toEmbedding = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => mem_map_perm.2 (Finset.mem_univ _)

end More

/-! ### Gluing along cases -/

section Glue

variable {N : ℕ} {I : Type*} {emb : I → HFObj N}

/-- **Canonical labelings glue along an isomorphism-invariant case distinction.** -/
theorem isCL_ite {Valid : I → LCoset N → Prop} (P : I → Prop) [DecidablePred P]
    {f g : I → LCoset N → LCoset N}
    (hP : ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Valid x D → Valid y D' →
      HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) → (P x ↔ P y))
    (hf : IsCL emb (fun x D => Valid x D ∧ P x) f)
    (hg : IsCL emb (fun x D => Valid x D ∧ ¬P x) g) :
    IsCL emb Valid fun x D => if P x then f x D else g x D := by
  refine ⟨fun φ x y D D' hx hy hxy ℓ => ?_, fun x D hx => ?_⟩
  · by_cases hPx : P x
    · have hPy : P y := (hP φ x y D D' hx hy hxy).1 hPx
      simp only [hPx, hPy, ite_true]
      exact hf.iso_invariant φ x y D D' ⟨hx, hPx⟩ ⟨hy, hPy⟩ hxy ℓ
    · have hPy : ¬P y := fun h => hPx ((hP φ x y D D' hx hy hxy).2 h)
      simp only [hPx, hPy, ite_false]
      exact hg.iso_invariant φ x y D D' ⟨hx, hPx⟩ ⟨hy, hPy⟩ hxy ℓ
  · by_cases hPx : P x
    · simp only [hPx, ite_true]
      exact hf.aut_coset x D ⟨hx, hPx⟩
    · simp only [hPx, ite_false]
      exact hg.aut_coset x D ⟨hx, hPx⟩

end Glue

/-! ### The toolkit, through its specifications -/

section Toolkit

variable {N : ℕ}

section LiftLabel

variable {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N}

theorem mem_liftLabel (hll : LiftLabelSpec liftLabel) {S : Finset (Fin N)} {γ : Perm (Fin N)} :
    γ ∈ (liftLabel S).carrier ↔ ∀ v, v ∈ S ↔ (γ v : ℕ) < S.card :=
  hll N S γ

/-- `Label(S)↑V` is equivariant: `(Label(S)↑V)^φ = Label(φ(S))↑V`. -/
theorem liftLabel_isoBy (hll : LiftLabelSpec liftLabel) (S : Finset (Fin N)) (φ : Perm (Fin N)) :
    HFObj.IsoBy φ (liftLabel S).obj (liftLabel (S.map φ.toEmbedding)).obj := by
  rw [LCoset.isoBy_obj_iff]
  intro ℓ
  rw [mem_liftLabel hll, mem_liftLabel hll, Finset.card_map]
  constructor
  · intro h v
    rw [Perm.mul_apply, ← h (φ v), mem_map_perm, perm_inv_apply_apply]
  · intro h w
    have := h (φ⁻¹ w)
    rw [Perm.mul_apply, perm_apply_inv_apply] at this
    rw [mem_map_perm, this]

/-- The automorphisms of `Label(S)↑V` stabilize `S`. -/
theorem map_eq_of_isoBy_liftLabel (hll : LiftLabelSpec liftLabel) {S : Finset (Fin N)}
    {σ : Perm (Fin N)} (h : HFObj.IsoBy σ (liftLabel S).obj (liftLabel S).obj) :
    S.map σ.toEmbedding = S := by
  have h₀ := LCoset.rep_mem (liftLabel S)
  have h₁ : (liftLabel S).1 * σ ∈ (liftLabel S).carrier := (mem_of_isoBy h).1 h₀
  rw [mem_liftLabel hll] at h₀ h₁
  ext w
  rw [mem_map_perm, h₀ w]
  have := h₁ (σ⁻¹ w)
  rw [Perm.mul_apply, perm_apply_inv_apply] at this
  exact this

end LiftLabel

section LiftRestr

variable {liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N}

theorem mem_liftRestr (hlr : LiftRestrSpec liftRestr) {P : LCoset N} {B : Finset (Fin N)}
    (hP : Stabilizes P.group B) {γ : Perm (Fin N)} :
    γ ∈ (liftRestr P B).carrier ↔ ∃ ℓ ∈ P.carrier, ∀ b ∈ B, γ b = ℓ b :=
  hlr N P B hP γ

/-- `Γ|_B = Θτ|_B` for the lifted restriction `Γ = {γ | γ|_B ∈ Θτ|_B}`. -/
theorem restrEq_liftRestr (hlr : LiftRestrSpec liftRestr) {P : LCoset N} {B : Finset (Fin N)}
    (hP : Stabilizes P.group B) : RestrEq (liftRestr P B) P B :=
  ⟨fun _ hγ => (mem_liftRestr hlr hP).1 hγ,
    fun ℓ hℓ => ⟨ℓ, (mem_liftRestr hlr hP).2 ⟨ℓ, hℓ, fun _ _ => rfl⟩, fun _ _ => rfl⟩⟩

/-- Lifted restrictions are equal iff the restrictions are. -/
theorem liftRestr_carrier_eq_iff (hlr : LiftRestrSpec liftRestr) {P Q : LCoset N}
    {B : Finset (Fin N)} (hP : Stabilizes P.group B) (hQ : Stabilizes Q.group B) :
    (liftRestr P B).carrier = (liftRestr Q B).carrier ↔ RestrEq P Q B := by
  constructor
  · intro h
    exact restrEq_trans (restrEq_symm (restrEq_liftRestr hlr hP))
      (restrEq_trans (restrEq_of_carrier_eq h B) (restrEq_liftRestr hlr hQ))
  · intro h
    ext γ
    rw [mem_liftRestr hlr hP, mem_liftRestr hlr hQ]
    constructor
    · rintro ⟨ℓ, hℓ, e⟩
      obtain ⟨ℓ', hℓ', e'⟩ := h.1 ℓ hℓ
      exact ⟨ℓ', hℓ', fun b hb => (e b hb).trans (e' b hb)⟩
    · rintro ⟨ℓ', hℓ', e'⟩
      obtain ⟨ℓ, hℓ, e⟩ := h.2 ℓ' hℓ'
      exact ⟨ℓ, hℓ, fun b hb => (e' b hb).trans (e b hb).symm⟩

/-- **The group of a lifted restriction** (for `Θ ≤ Stab(B)`): `{σ | σ|_B ∈ Θ|_B}`. -/
theorem mem_group_liftRestr (hlr : LiftRestrSpec liftRestr) {P : LCoset N} {B : Finset (Fin N)}
    (hP : Stabilizes P.group B) {σ : Perm (Fin N)} :
    σ ∈ (liftRestr P B).group ↔ ∃ θ ∈ P.group, ∀ b ∈ B, σ b = θ b := by
  set Γ := liftRestr P B
  have hσ : σ ∈ Γ.group ↔ Γ.1 * σ ∈ Γ.carrier := by
    rw [LCoset.mem_carrier_iff_of_mem (LCoset.rep_mem Γ), inv_mul_cancel_left]
  obtain ⟨ℓ₁, hℓ₁, e₁⟩ := (mem_liftRestr hlr hP).1 (LCoset.rep_mem Γ)
  rw [hσ, mem_liftRestr hlr hP]
  constructor
  · rintro ⟨ℓ₂, hℓ₂, e₂⟩
    have hθ : ℓ₁⁻¹ * ℓ₂ ∈ P.group := LCoset.inv_mul_mem_group hℓ₁ hℓ₂
    refine ⟨ℓ₁⁻¹ * ℓ₂, hθ, fun b hb => ?_⟩
    have hθb : (ℓ₁⁻¹ * ℓ₂) b ∈ B := hP _ hθ b hb
    apply Γ.1.injective
    rw [e₁ _ hθb]
    have := e₂ b hb
    simp only [Perm.mul_apply, perm_apply_inv_apply] at this ⊢
    exact this
  · rintro ⟨θ, hθ, e⟩
    refine ⟨ℓ₁ * θ, LCoset.mul_mem_carrier hℓ₁ hθ, fun b hb => ?_⟩
    rw [Perm.mul_apply, e b hb, e₁ _ (hP θ hθ b hb), Perm.mul_apply]

/-- The lifted restriction is equivariant. -/
theorem liftRestr_isoBy (hlr : LiftRestrSpec liftRestr) {P Q : LCoset N} {B : Finset (Fin N)}
    {φ : Perm (Fin N)} (hP : Stabilizes P.group B) (h : HFObj.IsoBy φ P.obj Q.obj) :
    HFObj.IsoBy φ (liftRestr P B).obj (liftRestr Q (B.map φ.toEmbedding)).obj := by
  have hQ := stabilizes_of_isoBy h hP
  rw [LCoset.isoBy_obj_iff]
  intro γ
  rw [mem_liftRestr hlr hQ, mem_liftRestr hlr hP]
  constructor
  · rintro ⟨m, hm, e⟩
    refine ⟨m * φ, (mem_of_isoBy h).1 hm, fun b hb => ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply]
    exact e _ (Finset.mem_map_of_mem _ hb)
  · rintro ⟨ℓ, hℓ, e⟩
    refine ⟨ℓ * φ⁻¹, (mem_of_isoBy h).2 (by rwa [inv_mul_cancel_right]), fun b hb => ?_⟩
    rw [mem_map_perm] at hb
    have := e _ hb
    simp only [Perm.mul_apply, perm_apply_inv_apply] at this ⊢
    exact this

variable {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- A key of the restriction `P|_B`: the serialized lifted restriction. -/
def restrKey (ser : ∀ {N : ℕ}, HFObj N → List ℕ)
    (liftRestr : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → LCoset N) (B : Finset (Fin N))
    (P : LCoset N) : List ℕ :=
  ser (liftRestr P B).obj

theorem ser_obj_eq_iff (hser : SerSpec ser) {P Q : LCoset N} :
    ser P.obj = ser Q.obj ↔ P.carrier = Q.carrier := by
  have h := hser N P.obj Q.obj
  dsimp only at h
  rw [h, LCoset.isoBy_obj_iff]
  constructor
  · intro h'
    ext ℓ
    rw [h' ℓ, mul_one]
  · intro h' ℓ
    rw [h', mul_one]

/-- Keys of restrictions are equal iff the restrictions are. -/
theorem restrKey_eq_iff (hser : SerSpec ser) (hlr : LiftRestrSpec liftRestr) {P Q : LCoset N}
    {B : Finset (Fin N)} (hP : Stabilizes P.group B) (hQ : Stabilizes Q.group B) :
    restrKey ser liftRestr B P = restrKey ser liftRestr B Q ↔ RestrEq P Q B := by
  rw [restrKey, restrKey, ser_obj_eq_iff hser, liftRestr_carrier_eq_iff hlr hP hQ]

/-- Keys of restrictions are equivariant. -/
theorem restrKey_rel (hser : SerSpec ser) (hlr : LiftRestrSpec liftRestr) {E E' : Finset (Fin N)}
    {φ : Perm (Fin N)} (hE : E.map φ.toEmbedding = E') {p₁ p₂ q₁ q₂ : LCoset N × LCoset N}
    (hp₁ : Stabilizes p₁.2.group E) (hp₂ : Stabilizes p₂.2.group E)
    (hq₁ : Stabilizes q₁.2.group E') (hq₂ : Stabilizes q₂.2.group E')
    (e₁ : HFObj.IsoBy φ (setPair p₁) (setPair q₁)) (e₂ : HFObj.IsoBy φ (setPair p₂) (setPair q₂)) :
    restrKey ser liftRestr E p₁.2 = restrKey ser liftRestr E p₂.2 ↔
      restrKey ser liftRestr E' q₁.2 = restrKey ser liftRestr E' q₂.2 := by
  rw [restrKey_eq_iff hser hlr hp₁ hp₂, restrKey_eq_iff hser hlr hq₁ hq₂, ← hE]
  exact restrEq_isoBy (isoBy_setPair_iff.1 e₁).2 (isoBy_setPair_iff.1 e₂).2

end LiftRestr

section HalfOrbit

variable {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}

theorem half_isoBy (hhalf : HalfSpec half) {P Q : LCoset N} {A : Finset (Fin N)}
    {φ : Perm (Fin N)} (hA : Stabilizes P.group A) (h : HFObj.IsoBy φ P.obj Q.obj) :
    half Q (A.map φ.toEmbedding) = half P A :=
  (hhalf N P A hA).2.2 φ Q h

theorem half_subset (hhalf : HalfSpec half) {P : LCoset N} {A : Finset (Fin N)}
    (hA : Stabilizes P.group A) : half P A ⊆ A.map P.1.toEmbedding :=
  (hhalf N P A hA).1

theorem card_half (hhalf : HalfSpec half) {P : LCoset N} {A : Finset (Fin N)}
    (hA : Stabilizes P.group A) : (half P A).card = A.card / 2 :=
  (hhalf N P A hA).2.1

theorem minOrbit_spec (hmo : MinOrbitSpec minOrbit) {P : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hs : Stabilizes P.group A) :
    ∃ a ∈ A, ∀ v, v ∈ minOrbit P A ↔ ∃ σ ∈ P.group, σ a = v :=
  (hmo N P A hA hs).1

theorem minOrbit_isoBy (hmo : MinOrbitSpec minOrbit) {P Q : LCoset N} {A : Finset (Fin N)}
    {φ : Perm (Fin N)} (hA : A.Nonempty) (hs : Stabilizes P.group A)
    (h : HFObj.IsoBy φ P.obj Q.obj) :
    minOrbit Q (A.map φ.toEmbedding) = (minOrbit P A).map φ.toEmbedding :=
  (hmo N P A hA hs).2 φ Q h

theorem minOrbit_subset' (hmo : MinOrbitSpec minOrbit) {P : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hs : Stabilizes P.group A) : minOrbit P A ⊆ A := by
  obtain ⟨a, haA, ha⟩ := minOrbit_spec hmo hA hs
  intro v hv
  obtain ⟨σ, hσ, rfl⟩ := (ha v).1 hv
  exact hs σ hσ a haA

theorem minOrbit_nonempty' (hmo : MinOrbitSpec minOrbit) {P : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hs : Stabilizes P.group A) : (minOrbit P A).Nonempty := by
  obtain ⟨a, -, ha⟩ := minOrbit_spec hmo hA hs
  exact ⟨a, (ha a).2 ⟨1, P.group.one_mem, rfl⟩⟩

theorem stabilizes_minOrbit' (hmo : MinOrbitSpec minOrbit) {P : LCoset N} {A : Finset (Fin N)}
    (hA : A.Nonempty) (hs : Stabilizes P.group A) : Stabilizes P.group (minOrbit P A) := by
  obtain ⟨a, -, ha⟩ := minOrbit_spec hmo hA hs
  intro τ hτ v hv
  obtain ⟨σ, hσ, rfl⟩ := (ha v).1 hv
  exact (ha _).2 ⟨τ * σ, P.group.mul_mem hτ hσ, rfl⟩

end HalfOrbit

end Toolkit

/-! ### Condition (D) -/

section CondD

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **Condition (D)** of Lemma 15: the canonical triples `(A^{τᵢ}, C^{τᵢ}, Θᵢ^Can)` of all pairs
agree. -/
def CondD (x : SetInst N) : Prop :=
  ∀ p ∈ x.L, ∀ q ∈ x.L, x.A.map p.2.1.toEmbedding = x.A.map q.2.1.toEmbedding ∧
    x.C.map p.2.1.toEmbedding = x.C.map q.2.1.toEmbedding ∧ lgroup p.2 = lgroup q.2

/-- The canonical triple `(A^τ, C^τ, Θ^Can)` of a pair, as an object. -/
def tripleObj (A C : Finset (Fin N)) (p : LCoset N × LCoset N) : HFObj N :=
  .tuple [vsetObj (A.map p.2.1.toEmbedding), vsetObj (C.map p.2.1.toEmbedding),
    (p.2.relabel p.2.1).obj]

theorem tripleKey_eq_iff (hser : SerSpec ser) {A C : Finset (Fin N)}
    {p q : LCoset N × LCoset N} :
    ser (tripleObj A C p) = ser (tripleObj A C q) ↔
      A.map p.2.1.toEmbedding = A.map q.2.1.toEmbedding ∧
        C.map p.2.1.toEmbedding = C.map q.2.1.toEmbedding ∧ lgroup p.2 = lgroup q.2 := by
  have h := hser N (tripleObj A C p) (tripleObj A C q)
  dsimp only at h
  rw [h, tripleObj, tripleObj, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff,
    isoBy_vsetObj_iff, isoBy_vsetObj_iff, map_perm_one, map_perm_one, LCoset.isoBy_obj_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, -⟩
    refine ⟨h₁, h₂, ?_⟩
    ext g
    rw [h₃ g, mul_one]
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun g => ?_, isoBy_tuple_nil 1⟩
    rw [mul_one]
    exact (Set.ext_iff.1 h₃ g).symm

/-- The canonical triple is invariant under relabeling. -/
theorem tripleObj_isoBy {A C : Finset (Fin N)} {p q : LCoset N × LCoset N} {φ : Perm (Fin N)}
    (hA : Stabilizes p.2.group A) (hC : Stabilizes p.2.group C)
    (h : HFObj.IsoBy φ p.2.obj q.2.obj) :
    HFObj.IsoBy 1 (tripleObj A C p) (tripleObj (A.map φ.toEmbedding) (C.map φ.toEmbedding) q) := by
  have hl : (q.2.relabel q.2.1).carrier = (p.2.relabel p.2.1).carrier := lgroup_eq_of_isoBy h
  rw [tripleObj, tripleObj, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff,
    isoBy_vsetObj_iff, isoBy_vsetObj_iff, map_perm_one, map_perm_one, map_rep_of_isoBy hA h,
    map_rep_of_isoBy hC h, LCoset.isoBy_obj_iff, hl]
  exact ⟨rfl, rfl, fun g => by rw [mul_one], isoBy_tuple_nil 1⟩

theorem tripleKey_isoBy (hser : SerSpec ser) {A C : Finset (Fin N)} {p q : LCoset N × LCoset N}
    {φ : Perm (Fin N)} (hA : Stabilizes p.2.group A) (hC : Stabilizes p.2.group C)
    (h : HFObj.IsoBy φ p.2.obj q.2.obj) :
    ser (tripleObj A C p) = ser (tripleObj (A.map φ.toEmbedding) (C.map φ.toEmbedding) q) := by
  have h' := hser N (tripleObj A C p) (tripleObj (A.map φ.toEmbedding) (C.map φ.toEmbedding) q)
  dsimp only at h'
  exact h'.2 (tripleObj_isoBy hA hC h)

theorem condD_iff (hser : SerSpec ser) {x : SetInst N} :
    CondD x ↔ ∀ p ∈ x.L, ∀ q ∈ x.L, ser (tripleObj x.A x.C p) = ser (tripleObj x.A x.C q) := by
  simp only [CondD, tripleKey_eq_iff hser]

/-- **(D) from the ordered partition by canonical triples**: one class only. -/
theorem condD_of_length_ordClasses (hser : SerSpec ser) {x : SetInst N}
    (h : (ordClasses (fun p => ser (tripleObj x.A x.C p)) x.L).length ≤ 1) : CondD x := by
  rw [condD_iff hser]
  intro p hp q hq
  have hpk := (mem_keyList (key := fun p => ser (tripleObj x.A x.C p))).2 ⟨p, hp, rfl⟩
  have hqk := (mem_keyList (key := fun p => ser (tripleObj x.A x.C p))).2 ⟨q, hq, rfl⟩
  rw [ordClasses, List.length_map] at h
  obtain ⟨k, hk⟩ | hk : (∃ k, keyList (fun p => ser (tripleObj x.A x.C p)) x.L = [k]) ∨
      keyList (fun p => ser (tripleObj x.A x.C p)) x.L = [] := by
    rcases hl : keyList (fun p => ser (tripleObj x.A x.C p)) x.L with _ | ⟨k, _ | ⟨k', l⟩⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨k, rfl⟩
    · rw [hl] at h
      simp at h
  · rw [hk, List.mem_singleton] at hpk hqk
    exact hpk.trans hqk.symm
  · rw [hk] at hpk
    exact absurd hpk List.not_mem_nil

variable {x : SetInst N}

/-- Under (D), `τ_q⁻¹ τ_p` relabels `Θ_p τ_p` to `Θ_q τ_q`. -/
theorem CondD.isoBy (hD : CondD x) {p q : LCoset N × LCoset N} (hp : p ∈ x.L) (hq : q ∈ x.L) :
    HFObj.IsoBy (q.2.1⁻¹ * p.2.1) p.2.obj q.2.obj :=
  isoBy_of_lgroup_eq (hD p hp q hq).2.2

/-- Under (D), `τ_q⁻¹ τ_p` fixes `A`. -/
theorem CondD.map_A (hD : CondD x) {p q : LCoset N × LCoset N} (hp : p ∈ x.L) (hq : q ∈ x.L) :
    x.A.map (q.2.1⁻¹ * p.2.1).toEmbedding = x.A := by
  rw [map_perm_mul, (hD p hp q hq).1, ← map_perm_mul, inv_mul_cancel, map_perm_one]

/-- Under (D), `τ_q⁻¹ τ_p` fixes `C`. -/
theorem CondD.map_C (hD : CondD x) {p q : LCoset N × LCoset N} (hp : p ∈ x.L) (hq : q ∈ x.L) :
    x.C.map (q.2.1⁻¹ * p.2.1).toEmbedding = x.C := by
  rw [map_perm_mul, (hD p hp q hq).2.1, ← map_perm_mul, inv_mul_cancel, map_perm_one]

theorem CondD.sublist (hD : CondD x) {l : List (LCoset N × LCoset N)} (hl : l.Sublist x.L) :
    CondD ⟨l, x.A, x.C⟩ :=
  fun p hp q hq => hD p (hl.subset hp) q (hl.subset hq)

/-- Under (D) the canonical half does not depend on the pair. -/
theorem half_eq_of_condD {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
    (hhalf : HalfSpec half) {D : LCoset N} (hD : CondD x) (hv : setValid x D)
    {p q : LCoset N × LCoset N} (hp : p ∈ x.L) (hq : q ∈ x.L) : half q.2 x.A = half p.2 x.A := by
  have := half_isoBy hhalf (setValid_stab hv hp).1 (hD.isoBy hp hq)
  rwa [hD.map_A hp hq] at this

/-- Under (D) the canonical orbits of the pairs correspond under `τ_q⁻¹ τ_p`. -/
theorem minOrbit_eq_of_condD {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
    (hmo : MinOrbitSpec minOrbit) {D : LCoset N} (hD : CondD x) (hv : setValid x D)
    (hA : x.A.Nonempty) {p q : LCoset N × LCoset N} (hp : p ∈ x.L) (hq : q ∈ x.L) :
    minOrbit q.2 x.A = (minOrbit p.2 x.A).map (q.2.1⁻¹ * p.2.1).toEmbedding := by
  have := minOrbit_isoBy hmo hA (setValid_stab hv hp).1 (hD.isoBy hp hq)
  rwa [hD.map_A hp hq] at this

end CondD

/-! ### Orbits and the measure -/

section Measure

variable {N : ℕ}

open scoped Classical in
/-- The orbit of `v` under `G`. -/
noncomputable def orbitSet (G : Subgroup (Perm (Fin N))) (v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun w => ∃ σ ∈ G, σ v = w

theorem mem_orbitSet {G : Subgroup (Perm (Fin N))} {v w : Fin N} :
    w ∈ orbitSet G v ↔ ∃ σ ∈ G, σ v = w := by
  simp [orbitSet]

/-- The size of the largest orbit of `G` meeting `A`. -/
noncomputable def maxOrbit (G : Subgroup (Perm (Fin N))) (A : Finset (Fin N)) : ℕ :=
  A.sup fun v => (orbitSet G v).card

/-- The size `|A*|` of the largest orbit of the groups `Θᵢ` meeting the focus `A`
([SW19, p. 22]). -/
noncomputable def orbMax (x : SetInst N) : ℕ :=
  lmax (x.L.map fun p => maxOrbit p.2.group x.A)

theorem card_orbitSet_le_maxOrbit {G : Subgroup (Perm (Fin N))} {A : Finset (Fin N)} {v : Fin N}
    (hv : v ∈ A) : (orbitSet G v).card ≤ maxOrbit G A :=
  Finset.le_sup (f := fun v => (orbitSet G v).card) hv

theorem maxOrbit_le {G : Subgroup (Perm (Fin N))} {A : Finset (Fin N)} {M : ℕ}
    (h : ∀ v ∈ A, (orbitSet G v).card ≤ M) : maxOrbit G A ≤ M :=
  Finset.sup_le h

theorem maxOrbit_mono {G : Subgroup (Perm (Fin N))} {A A' : Finset (Fin N)} (h : A' ⊆ A) :
    maxOrbit G A' ≤ maxOrbit G A :=
  Finset.sup_mono h

theorem maxOrbit_le_orbMax {x : SetInst N} {p : LCoset N × LCoset N} (hp : p ∈ x.L) :
    maxOrbit p.2.group x.A ≤ orbMax x :=
  le_lmax (List.mem_map_of_mem hp)

theorem orbMax_le {x : SetInst N} {M : ℕ} (h : ∀ p ∈ x.L, maxOrbit p.2.group x.A ≤ M) :
    orbMax x ≤ M :=
  lmax_le fun _ ha => let ⟨p, hp, e⟩ := List.mem_map.1 ha; e ▸ h p hp

/-- The orbits within a stabilized set lie in it. -/
theorem orbitSet_subset {G : Subgroup (Perm (Fin N))} {A : Finset (Fin N)} (hA : Stabilizes G A)
    {v : Fin N} (hv : v ∈ A) : orbitSet G v ⊆ A := by
  intro w hw
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitSet.1 hw
  exact hA σ hσ v hv

theorem maxOrbit_le_card {G : Subgroup (Perm (Fin N))} {A : Finset (Fin N)}
    (hA : Stabilizes G A) : maxOrbit G A ≤ A.card :=
  maxOrbit_le fun _ hv => Finset.card_le_card (orbitSet_subset hA hv)

/-- Orbits are equivariant. -/
theorem orbitSet_isoBy {P Q : LCoset N} {φ : Perm (Fin N)} (h : HFObj.IsoBy φ P.obj Q.obj)
    (v : Fin N) : orbitSet Q.group (φ v) = (orbitSet P.group v).map φ.toEmbedding := by
  ext w
  rw [mem_orbitSet, mem_map_perm, mem_orbitSet]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨φ⁻¹ * σ * φ, (LCoset.mem_group_of_isoBy h).1 hσ, ?_⟩
    simp only [Perm.mul_apply]
  · rintro ⟨σ, hσ, e⟩
    refine ⟨φ * σ * φ⁻¹, (LCoset.mem_group_of_isoBy h).2 (by group; exact hσ), ?_⟩
    simp only [Perm.mul_apply, perm_inv_apply_apply, e, perm_apply_inv_apply]

theorem maxOrbit_isoBy {P Q : LCoset N} {φ : Perm (Fin N)} (h : HFObj.IsoBy φ P.obj Q.obj)
    (A : Finset (Fin N)) : maxOrbit Q.group (A.map φ.toEmbedding) = maxOrbit P.group A := by
  rw [maxOrbit, maxOrbit, Finset.sup_map]
  congr 1
  funext v
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, orbitSet_isoBy h v, Finset.card_map]

/-- **The measure of CL_Set**: [SW19]'s potential `2^{14 |A*|} |A| |L|³` (p. 22; plan, D7), with
`|A| + 1` and `|L| + 1` (plan §6, E4). It does not depend on the allowed labelings. -/
noncomputable def clSetMeasure (N : ℕ) (x : SetInst N) (_D : LCoset N) : ℕ :=
  2 ^ (14 * orbMax x) * (x.A.card + 1) * (x.L.length + 1) ^ 3

/-- The measure decreases if no parameter grows and the focus or the set shrinks. -/
theorem clSetMeasure_lt {x y : SetInst N} {D D' : LCoset N} (ho : orbMax y ≤ orbMax x)
    (hA : y.A.card ≤ x.A.card) (hL : y.L.length ≤ x.L.length)
    (hlt : y.A.card < x.A.card ∨ y.L.length < x.L.length) :
    clSetMeasure N y D' < clSetMeasure N x D := by
  unfold clSetMeasure
  have h₁ : 2 ^ (14 * orbMax y) ≤ 2 ^ (14 * orbMax x) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₀ : 0 < 2 ^ (14 * orbMax y) := by positivity
  rcases hlt with hlt | hlt
  · have h₂ : (y.L.length + 1) ^ 3 ≤ (x.L.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc 2 ^ (14 * orbMax y) * (y.A.card + 1) * (y.L.length + 1) ^ 3
        < 2 ^ (14 * orbMax y) * (x.A.card + 1) * (y.L.length + 1) ^ 3 := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          exact Nat.mul_lt_mul_of_pos_left (by omega) h₀
      _ ≤ 2 ^ (14 * orbMax x) * (x.A.card + 1) * (x.L.length + 1) ^ 3 := by
          gcongr
  · have h₂ : (y.L.length + 1) ^ 3 < (x.L.length + 1) ^ 3 :=
      Nat.pow_lt_pow_left (by omega) (by norm_num)
    calc 2 ^ (14 * orbMax y) * (y.A.card + 1) * (y.L.length + 1) ^ 3
        < 2 ^ (14 * orbMax y) * (y.A.card + 1) * (x.L.length + 1) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left h₂ (by positivity)
      _ ≤ 2 ^ (14 * orbMax x) * (x.A.card + 1) * (x.L.length + 1) ^ 3 := by
          gcongr

/-- `orbMax` does not grow on sublists (same focus). -/
theorem orbMax_sublist {x : SetInst N} {l : List (LCoset N × LCoset N)} (hl : l.Sublist x.L) :
    orbMax ⟨l, x.A, x.C⟩ ≤ orbMax x :=
  orbMax_le fun _ hp => maxOrbit_le_orbMax (hl.subset hp)

/-- `orbMax` does not grow when the focus shrinks (same pairs). -/
theorem orbMax_focus {x : SetInst N} {A' C' : Finset (Fin N)} (hA : A' ⊆ x.A) :
    orbMax ⟨x.L, A', C'⟩ ≤ orbMax x :=
  orbMax_le fun _ hp => (maxOrbit_mono hA).trans (maxOrbit_le_orbMax hp)

/-- The length of a valid list is determined by the set it encodes ((AC) excludes repeated
entries). -/
theorem length_eq_of_isoBy {l l' : List (LCoset N × LCoset N)} {E E' : Finset (Fin N)}
    {φ : Perm (Fin N)} (hl : l.Pairwise fun p q => ¬RestrEq p.2 q.2 E)
    (hl' : l'.Pairwise fun p q => ¬RestrEq p.2 q.2 E')
    (h : HFObj.IsoBy φ (.set (l.map setPair)) (.set (l'.map setPair))) : l.length = l'.length := by
  classical
  let sk : LCoset N × LCoset N → Set (Perm (Fin N)) := fun p => p.2.carrier
  let rl : Set (Perm (Fin N)) → Set (Perm (Fin N)) := fun S => (fun ℓ => ℓ * φ) ⁻¹' S
  have hrl : Function.Injective rl := by
    intro S T hST
    ext ℓ
    have := Set.ext_iff.1 hST (ℓ * φ⁻¹)
    simpa [rl] using this
  have hnd : ∀ {m : List (LCoset N × LCoset N)} {F : Finset (Fin N)},
      (m.Pairwise fun p q => ¬RestrEq p.2 q.2 F) → (m.map sk).Nodup := fun hm => by
    rw [List.Nodup, List.pairwise_map]
    exact hm.imp fun h e => h (restrEq_of_carrier_eq e _)
  obtain ⟨h₁, h₂⟩ := corr_of_isoBy_set h
  have hsk : ∀ {p q : LCoset N × LCoset N}, HFObj.IsoBy φ p.2.obj q.2.obj → sk q = rl (sk p) := by
    intro p q hpq
    ext ℓ
    exact mem_of_isoBy hpq
  have himg : (l'.map sk).toFinset = (l.map sk).toFinset.image rl := by
    ext S
    simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, -, hpq⟩ := h₂ q hq
      exact ⟨sk p, ⟨p, hp, rfl⟩, (hsk hpq).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨q, hq, -, hpq⟩ := h₁ p hp
      exact ⟨q, hq, hsk hpq⟩
  calc l.length = (l.map sk).length := (List.length_map _).symm
    _ = (l.map sk).toFinset.card := (List.toFinset_card_of_nodup (hnd hl)).symm
    _ = ((l.map sk).toFinset.image rl).card := (Finset.card_image_of_injective _ hrl).symm
    _ = (l'.map sk).toFinset.card := by rw [himg]
    _ = (l'.map sk).length := List.toFinset_card_of_nodup (hnd hl')
    _ = l'.length := List.length_map _

/-- `orbMax` is invariant under relabeling. -/
theorem orbMax_eq_of_isoBy {x y : SetInst N} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (.set (x.L.map setPair)) (.set (y.L.map setPair)))
    (hA : x.A.map φ.toEmbedding = y.A) : orbMax x = orbMax y := by
  obtain ⟨h₁, h₂⟩ := corr_of_isoBy_set h
  refine le_antisymm (orbMax_le fun p hp => ?_) (orbMax_le fun q hq => ?_)
  · obtain ⟨q, hq, -, hpq⟩ := h₁ p hp
    rw [← maxOrbit_isoBy hpq, hA]
    exact maxOrbit_le_orbMax hq
  · obtain ⟨p, hp, -, hpq⟩ := h₂ q hq
    rw [← hA, maxOrbit_isoBy hpq]
    exact maxOrbit_le_orbMax hp

/-- **The measure is isomorphism invariant** on valid instances. -/
theorem clSetMeasure_inv (N : ℕ) : MeasureInv setEmb setValid (clSetMeasure N) := by
  intro φ x y D D' hx hy h
  obtain ⟨hL, hA, -, -⟩ := isoBy_pair_setEmb_iff.1 h
  unfold clSetMeasure
  rw [orbMax_eq_of_isoBy hL hA, ← hA, Finset.card_map,
    length_eq_of_isoBy (setValid_pairwise hx) (setValid_pairwise hy) hL]

end Measure

end CLSet

end ShortestVectorLIP.Algorithm.SW19
