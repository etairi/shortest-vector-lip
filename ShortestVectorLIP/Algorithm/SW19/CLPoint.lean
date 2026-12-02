import ShortestVectorLIP.Algorithm.SW19.Spec

/-!
# [SW19, Lemma 3]: CL_Point (M9, F4)

The canonical labeling of a pair `(v, Δρ)` of a vertex and a labeling coset ([SW19],
arXiv:1806.07466v2, Problem 2 and Lemma 3, p. 8):

"Choose (arbitrarily) `ρ* ∈ Δρ` such that `v^{ρ*} ∈ ℕ` is minimal. Set `v^Can := v^{ρ*}`.
Set `Δ^Can := (Δρ)^{ρ*}`. Return `Λ := ρ* Stab_{Δ^Can}(v^Can)`."

In Lean's notation (`Algorithm/SW19/Basic.lean`) the output is `ρ* · Stab_Δ(v)`, the coset with
representative `ρ* = ρ δ` and the point stabilizer of `v` in `Δ = ⟨S⟩` as its group
(`ρ* Stab_{Δ^Can}(v^Can) = Stab_Δ(v) ρ*` in [SW19]'s notation, as the proof of (CL2) there says).

## Main definitions

* `pointBest D v`: the minimal image. The orbit `v^Δ` is listed with a transversal by
  `PermGroup.orbitTransversal`; the entry `(w, p)` with the smallest label `ρ(w)` is kept (the
  points of the list are distinct and `ρ` is injective, so it is unique), and `δ = eval p` maps `v`
  to `w`.
* `clPoint O N`: CL_Point on `Fin N`, `(v, (ρ, S)) ↦ (ρ δ, gens of Stab_{⟨S⟩}(v))`, the point
  stabilizer computed by `PermGroup.pstab` with the membership oracle `O` (pruned, plan §6, E7). It
  makes no recursive call.

## Main results

* `mem_clPoint_iff`: the output is the set of labelings `ℓ ∈ Δρ` whose image `ℓ(v)` is minimal
  among all labelings of `Δρ`. This semantic description depends only on `(v, Δρ)`, which gives
  (CL1) at once.
* `mem_group_clPoint_iff`: the group of the output is `Stab_Δ(v) = Aut((v, Δρ))`.
* `pointSpec_clPoint`: **Lemma 3**, `PointSpec (clPoint O)` for every membership oracle `O`.

## Notes

[SW19] obtains (CL1) by tracking the choice of `ρ*` under relabeling ("the choices for `ρ*` vary up
to elements in `Stab_{Δ^Can}(v^Can)`"). Here (CL1) follows from `mem_clPoint_iff`, which shows that
the output does not depend on the choice at all. The order on labels is the order of `Fin N`, i.e.
of the natural numbers, as in [SW19].
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

section CLPoint

variable {N : ℕ}

/-! ### The minimal image -/

/-- One step of the scan for the minimal image: keep the entry whose point has the smaller label
under `ρ` (the earlier entry on ties). -/
def pointMinStep (ρ : Perm (Fin N)) (best x : Fin N × SLP) : Fin N × SLP :=
  if ρ x.1 < ρ best.1 then x else best

/-- The kept entry has a label at most that of the previous best entry. -/
theorem pointMinStep_le_left (ρ : Perm (Fin N)) (best x : Fin N × SLP) :
    ρ (pointMinStep ρ best x).1 ≤ ρ best.1 := by
  unfold pointMinStep
  split
  · exact le_of_lt ‹_›
  · exact le_rfl

/-- The kept entry has a label at most that of the new entry. -/
theorem pointMinStep_le_right (ρ : Perm (Fin N)) (best x : Fin N × SLP) :
    ρ (pointMinStep ρ best x).1 ≤ ρ x.1 := by
  unfold pointMinStep
  split
  · exact le_rfl
  · exact not_lt.1 ‹_›

/-- The scan keeps one of the two entries. -/
theorem pointMinStep_eq_or (ρ : Perm (Fin N)) (best x : Fin N × SLP) :
    pointMinStep ρ best x = best ∨ pointMinStep ρ best x = x := by
  unfold pointMinStep
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The scan returns its start or an entry of the list, and its label is at most the labels of the
start and of all entries. -/
theorem foldl_pointMinStep (ρ : Perm (Fin N)) :
    ∀ (l : List (Fin N × SLP)) (b : Fin N × SLP),
      (l.foldl (pointMinStep ρ) b = b ∨ l.foldl (pointMinStep ρ) b ∈ l) ∧
        ρ (l.foldl (pointMinStep ρ) b).1 ≤ ρ b.1 ∧
          ∀ x ∈ l, ρ (l.foldl (pointMinStep ρ) b).1 ≤ ρ x.1
  | [], _ => ⟨Or.inl rfl, le_rfl, fun _ hx => absurd hx List.not_mem_nil⟩
  | y :: l, b => by
    rw [List.foldl_cons]
    obtain ⟨h₁, h₂, h₃⟩ := foldl_pointMinStep ρ l (pointMinStep ρ b y)
    refine ⟨?_, h₂.trans (pointMinStep_le_left ρ b y), fun x hx => ?_⟩
    · rcases h₁ with h | h
      · rcases pointMinStep_eq_or ρ b y with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (by rw [h, h']; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h₂.trans (pointMinStep_le_right ρ b x)
      · exact h₃ x hx

/-- **The minimal image** of `v` under `Δρ` ([SW19, Lemma 3]: "`ρ* ∈ Δρ` such that `v^{ρ*}` is
minimal"): the entry `(w, p)` of the orbit list of `v` under `⟨S⟩` with the smallest label `ρ(w)`;
the program `p` maps `v` to `w`. -/
def pointBest (D : LCoset N) (v : Fin N) : Fin N × SLP :=
  (PermGroup.orbitTransversal D.2 v).foldl (pointMinStep D.1) (v, [])

/-- The minimal image is an entry of the orbit list. -/
theorem pointBest_mem (D : LCoset N) (v : Fin N) :
    pointBest D v ∈ PermGroup.orbitTransversal D.2 v := by
  obtain ⟨l, hl⟩ := PermGroup.orbitTransversal_eq_cons D.2 v
  rcases (foldl_pointMinStep D.1 (PermGroup.orbitTransversal D.2 v) (v, [])).1 with h | h
  · rw [pointBest, h, hl]
    exact List.mem_cons_self
  · exact h

/-- The minimal image has the smallest label among the entries of the orbit list. -/
theorem pointBest_le (D : LCoset N) (v : Fin N) :
    ∀ x ∈ PermGroup.orbitTransversal D.2 v, D.1 (pointBest D v).1 ≤ D.1 x.1 :=
  (foldl_pointMinStep D.1 _ (v, [])).2.2

/-- The program of the minimal image maps `v` to it. -/
theorem eval_pointBest_apply (D : LCoset N) (v : Fin N) :
    SLP.eval D.2 (pointBest D v).2 v = (pointBest D v).1 :=
  PermGroup.eval_orbitTransversal D.2 v _ (pointBest_mem D v)

/-- The program of the minimal image evaluates to an element of `Δ`. -/
theorem eval_pointBest_mem (D : LCoset N) (v : Fin N) :
    SLP.eval D.2 (pointBest D v).2 ∈ D.group :=
  SLP.eval_mem_closure D.2 _

/-! ### CL_Point -/

/-- **CL_Point** ([SW19, Lemma 3]) on `Fin N`: the representative `ρ* = ρ δ` of the minimal image
(`δ` maps `v` to the orbit point of smallest label) and the generators of the point stabilizer
`Stab_{⟨S⟩}(v)`, computed with the membership oracle `O` and pruned (`PermGroup.pstab`). -/
def clPoint (O : MembershipOracle) (N : ℕ) : PointFn N := fun v D =>
  (D.1 * SLP.eval D.2 (pointBest D v).2, (PermGroup.pstab O D.2 [v]).map Prod.fst)

variable (O : MembershipOracle)

/-- The representative of CL_Point is a labeling of `Δρ`. -/
theorem clPoint_rep_mem (v : Fin N) (D : LCoset N) : (clPoint O N v D).1 ∈ D.carrier := by
  show D.1⁻¹ * (D.1 * SLP.eval D.2 (pointBest D v).2) ∈ D.group
  rw [inv_mul_cancel_left]
  exact eval_pointBest_mem D v

/-- The representative maps `v` to its minimal image. -/
theorem clPoint_rep_apply (v : Fin N) (D : LCoset N) :
    (clPoint O N v D).1 v = D.1 (pointBest D v).1 := by
  show (D.1 * SLP.eval D.2 (pointBest D v).2) v = _
  rw [Perm.mul_apply, eval_pointBest_apply]

/-- **The image under the representative is minimal**: `ρ*(v) ≤ ℓ(v)` for every `ℓ ∈ Δρ`. -/
theorem clPoint_rep_apply_le (v : Fin N) {D : LCoset N} {ℓ : Perm (Fin N)}
    (hℓ : ℓ ∈ D.carrier) : (clPoint O N v D).1 v ≤ ℓ v := by
  rw [clPoint_rep_apply]
  have hτ : D.1⁻¹ * ℓ ∈ D.group := hℓ
  have horb : (D.1⁻¹ * ℓ) v ∈ (PermGroup.orbitTransversal D.2 v).map Prod.fst := by
    rw [PermGroup.mem_orbitTransversal_iff]
    exact MulAction.mem_orbit v (⟨D.1⁻¹ * ℓ, hτ⟩ : Subgroup.closure {x | x ∈ D.2})
  obtain ⟨x, hx, hxv⟩ := List.mem_map.1 horb
  have h := pointBest_le D v x hx
  rwa [hxv, Perm.mul_apply, perm_apply_inv_apply] at h

/-- The group of CL_Point is the point stabilizer `Stab_Δ(v)`. -/
theorem mem_group_clPoint_iff (v : Fin N) (D : LCoset N) (σ : Perm (Fin N)) :
    σ ∈ (clPoint O N v D).group ↔ σ ∈ D.group ∧ σ v = v := by
  show σ ∈ Subgroup.closure {x | x ∈ (PermGroup.pstab O D.2 [v]).map Prod.fst} ↔ _
  rw [PermGroup.closure_pstab, Subgroup.mem_inf, PermGroup.mem_iInf_stabilizer]
  simp only [List.mem_singleton, forall_eq]
  rfl

/-- **The output of CL_Point, semantically**: the labelings `ℓ ∈ Δρ` for which `ℓ(v)` is minimal
among the images of `v` under `Δρ`. -/
theorem mem_clPoint_iff (v : Fin N) (D : LCoset N) (ℓ : Perm (Fin N)) :
    ℓ ∈ (clPoint O N v D).carrier ↔ ℓ ∈ D.carrier ∧ ∀ ℓ' ∈ D.carrier, ℓ v ≤ ℓ' v := by
  have hπ := clPoint_rep_mem O v D
  rw [LCoset.mem_carrier, mem_group_clPoint_iff]
  constructor
  · rintro ⟨hg, hfix⟩
    have hℓ : ℓ ∈ D.carrier := by
      have := LCoset.mul_mem_carrier hπ hg
      rwa [mul_inv_cancel_left] at this
    refine ⟨hℓ, fun ℓ' hℓ' => ?_⟩
    have e : ℓ v = (clPoint O N v D).1 v := by
      have := congrArg (clPoint O N v D).1 hfix
      rwa [Perm.mul_apply, perm_apply_inv_apply] at this
    rw [e]
    exact clPoint_rep_apply_le O v hℓ'
  · rintro ⟨hℓ, hmin⟩
    refine ⟨LCoset.inv_mul_mem_group hπ hℓ, ?_⟩
    have e : ℓ v = (clPoint O N v D).1 v :=
      le_antisymm (hmin _ hπ) (clPoint_rep_apply_le O v hℓ)
    rw [Perm.mul_apply, e, perm_inv_apply_apply]

/-- **The generators of CL_Point** (for stage F8): at most `log₂ |Stab_Δ(v)| ≤ N²` of them
(`PermGroup.length_pstab_le`). -/
theorem length_clPoint_gens_le (v : Fin N) (D : LCoset N) : (clPoint O N v D).2.length ≤ N * N := by
  show ((PermGroup.pstab O D.2 [v]).map Prod.fst).length ≤ N * N
  rw [List.length_map]
  exact (PermGroup.length_pstab_le O D.2 [v]).trans (PermGroup.log_card_le _)

/-- The output of CL_Point is a subset of the allowed labelings. -/
theorem clPoint_carrier_subset (v : Fin N) (D : LCoset N) :
    (clPoint O N v D).carrier ⊆ D.carrier :=
  fun ℓ hℓ => ((mem_clPoint_iff O v D ℓ).1 hℓ).1

/-- **[SW19, Lemma 3]**: CL_Point is a canonical labeling function for the pairs `(v, Δρ)`, for
every membership oracle `O`. -/
theorem pointSpec_clPoint : PointSpec (clPoint O) := by
  intro N
  refine ⟨fun φ v w D D' _ _ h ℓ => ?_, fun v D _ => ?_⟩
  · obtain ⟨hv, hD⟩ := isoBy_pair_iff.1 h
    rw [pointEmb, pointEmb, CanonTransporter.isoBy_vertex_iff] at hv
    rw [LCoset.isoBy_obj_iff] at hD
    rw [mem_clPoint_iff, mem_clPoint_iff, hD, inv_mul_cancel_right, ← hv, Perm.mul_apply,
      perm_inv_apply_apply]
    refine and_congr Iff.rfl ⟨fun hmin ℓ' hℓ' => ?_, fun hmin ℓ' hℓ' => ?_⟩
    · have := hmin _ ((hD ℓ').1 hℓ')
      rwa [Perm.mul_apply] at this
    · have := hmin (ℓ' * φ⁻¹) (by rwa [hD, inv_mul_cancel_right])
      rwa [Perm.mul_apply, perm_inv_apply_apply] at this
  · refine ⟨(clPoint O N v D).1, LCoset.rep_mem _, fun ℓ => ?_⟩
    rw [LCoset.mem_carrier, mem_group_clPoint_iff, mem_aut_pair_iff, pointEmb,
      CanonTransporter.isoBy_vertex_iff]
    exact and_comm

end CLPoint

end ShortestVectorLIP.Algorithm.SW19
