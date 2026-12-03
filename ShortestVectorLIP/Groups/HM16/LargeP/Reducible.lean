import ShortestVectorLIP.Groups.HM16.LargeP.GL2Primitive

/-!
# [HM16, §4] for `q ≥ 5`: the induction frame and the reducible case (M5, WS5)

The `p ≥ 5` clause of [HM16, Theorem 1.1] for solvable groups is proved by strong induction on
the dimension, over all finite fields of characteristic `≥ 5` at once (the field changes in
[HM16, §6]). The statement of the induction (review `docs/notes/M5-WS5-review.md`, §A.0) is

  (★) a solvable completely reducible `G ≤ GL(V)` has a base of size two (`BaseTwoChar5`),

and `BaseTwoBelow d` is (★) in dimension `< d`, the induction hypothesis of each step.

This file proves the step for reducible groups ([HM16, §4]):
`exists_isBaseLin_two_of_not_isIrreducibleLin`. If `V = W ⊕ W'` with `W, W'` invariant and
proper, the restrictions of `G` to `W` and `W'` are solvable and completely reducible of smaller
dimension, and the sums of their bases form a base of `G` (`IsBaseLin.add_of_isCompl`).
-/

namespace ShortestVectorLIP.HM16

open Module

/-- **(★)** ([HM16, Theorem 1.1] for `q ≥ 5`, base form; review §A.0): over every finite field of
characteristic `≥ 5`, a solvable completely reducible linear group has a base of size two. -/
def BaseTwoChar5 : Prop :=
  ∀ (F : Type) [Field F] [Finite F], 5 ≤ ringChar F →
    ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (G : Subgroup (V ≃ₗ[F] V)), Group.IsSolvable G → IsCompletelyReducibleLin G →
        ∃ v : Fin 2 → V, IsBaseLin G v

/-- **(★) below dimension `d`**: the induction hypothesis. -/
def BaseTwoBelow (d : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Finite F], 5 ≤ ringChar F →
    ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V], finrank F V < d →
      ∀ (G : Subgroup (V ≃ₗ[F] V)), Group.IsSolvable G → IsCompletelyReducibleLin G →
        ∃ v : Fin 2 → V, IsBaseLin G v

theorem BaseTwoBelow.mono {d d' : ℕ} (h : BaseTwoBelow d) (hd : d' ≤ d) : BaseTwoBelow d' :=
  fun F _ _ hp V _ _ _ hV => h F hp V (lt_of_lt_of_le hV hd)

theorem baseTwoChar5_of_forall_baseTwoBelow (h : ∀ d, BaseTwoBelow d) : BaseTwoChar5 :=
  fun F _ _ hp V _ _ _ => h (finrank F V + 1) F hp V (Nat.lt_succ_self _)

section Reducible

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}

/-- **[HM16, §4]**: if `V = W ⊕ W'` with `W, W'` invariant, the entrywise sums of bases of the
restrictions of `G` to `W` and `W'` form a base of `G`. -/
theorem IsBaseLin.add_of_isCompl {W W' : Submodule F V} (hW : IsInvariantLin G W)
    (hW' : IsInvariantLin G W') (hc : IsCompl W W') {k : ℕ} {x : Fin k → W}
    (hx : IsBaseLin (restrictGroup G W hW) x) {y : Fin k → W'}
    (hy : IsBaseLin (restrictGroup G W' hW') y) : IsBaseLin G fun i => (x i : V) + y i := by
  intro g hg hfix
  have hxy : ∀ i, g (x i) = x i ∧ g (y i) = y i := by
    intro i
    have hi : g (x i) + g (y i) = (x i : V) + y i := by rw [← map_add]; exact hfix i
    have h1 : g (x i) - x i ∈ W := W.sub_mem (hW g hg _ (x i).2) (x i).2
    have h2 : g (x i) - x i ∈ W' := by
      rw [sub_eq_sub_iff_add_eq_add.mpr (by rw [hi, add_comm] :
        g (x i) + g (y i) = (y i : V) + x i)]
      exact W'.sub_mem (y i).2 (hW' g hg _ (y i).2)
    have h0 : g (x i) - x i = 0 := by
      have := Submodule.mem_inf.mpr ⟨h1, h2⟩
      rwa [hc.inf_eq_bot, Submodule.mem_bot] at this
    have hgx : g (x i) = x i := sub_eq_zero.mp h0
    refine ⟨hgx, ?_⟩
    rw [hgx] at hi
    exact add_left_cancel hi
  have hWfix := (restrictHom_eq_one_iff hW ⟨g, hg⟩).mp
    (hx _ ⟨⟨g, hg⟩, rfl⟩ fun i => Subtype.ext (by rw [restrictHom_apply]; exact (hxy i).1))
  have hW'fix := (restrictHom_eq_one_iff hW' ⟨g, hg⟩).mp
    (hy _ ⟨⟨g, hg⟩, rfl⟩ fun i => Subtype.ext (by rw [restrictHom_apply]; exact (hxy i).2))
  refine LinearEquiv.ext fun v => ?_
  have hv : v ∈ W ⊔ W' := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hv
  change g (w + w') = w + w'
  rw [map_add, hWfix w hw, hW'fix w' hw']

/-- On a zero space every tuple is a base. -/
theorem isBaseLin_of_subsingleton [Subsingleton V] {k : ℕ} (v : Fin k → V) : IsBaseLin G v :=
  fun _ _ _ => LinearEquiv.ext fun _ => Subsingleton.elim _ _

/-- A reducible nonzero space has an invariant subspace other than `0` and `V`. -/
theorem exists_isInvariantLin_ne_of_not_isIrreducibleLin [Nontrivial V]
    (hirr : ¬ IsIrreducibleLin G) : ∃ W : Submodule F V, IsInvariantLin G W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  by_contra h
  push Not at h
  exact hirr ⟨inferInstance, fun W hW => by
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · exact Or.inr (h W hW hb)⟩

end Reducible

section ReducibleStep

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {G : Subgroup (V ≃ₗ[F] V)}

/-- **[HM16, §4], the reducible step**: under (★) in smaller dimension, a solvable completely
reducible group that is not irreducible has a base of size two. -/
theorem exists_isBaseLin_two_of_not_isIrreducibleLin (ih : BaseTwoBelow (finrank F V))
    (hp : 5 ≤ ringChar F) (hG : Group.IsSolvable G) (hcr : IsCompletelyReducibleLin G)
    (hirr : ¬ IsIrreducibleLin G) : ∃ v : Fin 2 → V, IsBaseLin G v := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, isBaseLin_of_subsingleton _⟩
  obtain ⟨W, hW, hW0, hWt⟩ := exists_isInvariantLin_ne_of_not_isIrreducibleLin hirr
  obtain ⟨W', hW', hc⟩ := hcr W hW
  have hW'0 : W' ≠ ⊥ := fun h => hWt (by rw [← hc.sup_eq_top, h, sup_bot_eq])
  have hW't : W' ≠ ⊤ := fun h => hW0 (by rw [← hc.inf_eq_bot, h, inf_top_eq])
  have hlt : ∀ U : Submodule F V, U ≠ ⊤ → finrank F U < finrank F V := fun U hU =>
    Submodule.finrank_lt hU
  obtain ⟨x, hx⟩ := ih F hp W (hlt W hWt) (restrictGroup G W hW) (isSolvable_restrictGroup hW)
    (hcr.restrict hW)
  obtain ⟨y, hy⟩ := ih F hp W' (hlt W' hW't) (restrictGroup G W' hW')
    (isSolvable_restrictGroup hW') (hcr.restrict hW')
  exact ⟨_, IsBaseLin.add_of_isCompl hW hW' hc hx hy⟩

end ReducibleStep

end ShortestVectorLIP.HM16
