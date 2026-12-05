import ShortestVectorLIP.Groups.TheoremE.Collins.MonomialBlocks
import ShortestVectorLIP.Groups.TheoremE.Linear.Basic
import ShortestVectorLIP.Groups.TheoremE.Interfaces

/-!
# The monomial step (M10, work package J)

This file proves `MonomialStep` (`Groups/TheoremE/Interfaces.lean`): a finite nilpotent subgroup
`G` of `GL(V)`, `V` a finite-dimensional complex vector space, has an abelian subgroup of index at
most `(dim V)!` (`monomialStep`).

The proof is the standard argument that finite nilpotent linear groups are monomial, by strong
induction on `dim V` (`monomialBound`). If `G` is abelian there is nothing to prove. Otherwise
`G` has a system of imprimitivity (`exists_isImprimitivitySystem_of_isNilpotent`):

* if `G` is reducible, Maschke's theorem (`isCompletelyReducibleLin_of_charZero`) splits
  `V = U ⊕ U'` into nonzero invariant summands, a system of imprimitivity with two blocks that
  `G` does not permute;
* if `G` is irreducible, it is not primitive: every abelian normal subgroup of a primitive group
  is central ((P1), `le_center_of_isPrimitiveLin`), while a nilpotent group that is not abelian
  has a non-central abelian normal subgroup, `⟨Z(G), x⟩` for `x` in the second centre but not in
  the centre (`exists_normal_isMulCommutative_not_le_center`).

For a system of imprimitivity with `k` blocks `Wᵢ`, the kernel of the action on the blocks has
index at most `k!`, the induction hypothesis on the blocks gives an abelian subgroup of the kernel
of index at most `∏ (dim Wᵢ)!`, and `k! ∏ (dim Wᵢ)! ≤ (dim V)!`
(`exists_isMulCommutative_index_le_of_isImprimitivitySystem`, `Collins/MonomialBlocks.lean`).

## Main results

* `exists_mem_upperCentralSeries_two_not_mem_center`,
  `exists_normal_isMulCommutative_not_le_center`: a nilpotent group that is not commutative has
  a non-central abelian normal subgroup.
* `exists_isImprimitivitySystem_of_isNilpotent`: a finite nilpotent linear group over `ℂ` that is
  not commutative has a system of imprimitivity.
* `monomialBound n`: the monomial step in dimension `n`; `monomialStep : MonomialStep`.

## References

* `docs/notes/M10-study.md`, §5.5 ("A nilpotent finite linear group is monomial (a nonabelian
  nilpotent group has a non-central abelian normal subgroup `⟨Z, x⟩`, `x ∈ Z₂ ∖ Z`; with (P1) and
  induction through imprimitivity systems)").
-/

open Module

namespace ShortestVectorLIP.TheoremE

/-! ## Nilpotent groups -/

section Nilpotent

variable {G : Type*} [Group G]

/-- In a nilpotent group that is not commutative, some element of the second centre `Z₂(G)` is
not central (otherwise the upper central series would stop at `Z(G) ≠ G`). -/
theorem exists_mem_upperCentralSeries_two_not_mem_center [Group.IsNilpotent G]
    (hG : ¬ ∀ a b : G, a * b = b * a) :
    ∃ x ∈ Subgroup.upperCentralSeries G 2, x ∉ Subgroup.center G := by
  by_contra! h
  have hle : ∀ m, Subgroup.upperCentralSeries G m ≤ Subgroup.center G := by
    intro m
    induction m with
    | zero =>
      rw [Subgroup.upperCentralSeries_zero]
      exact bot_le
    | succ m ih =>
      intro x hx
      refine h x (Subgroup.mem_upperCentralSeries_succ_iff.mpr fun y => ?_)
      rw [Subgroup.upperCentralSeries_one]
      exact ih (Subgroup.mem_upperCentralSeries_succ_iff.mp hx y)
  obtain ⟨m, hm⟩ := Group.IsNilpotent.nilpotent' (G := G)
  refine hG fun a b => Subgroup.mem_center_iff.mp (hle m ?_) a
  rw [hm]
  exact Subgroup.mem_top b

/-- **A non-central abelian normal subgroup.** A nilpotent group that is not commutative has an
abelian normal subgroup that is not central: `⟨Z(G), x⟩` for `x ∈ Z₂(G) ∖ Z(G)`. It is abelian
as `x` commutes with `Z(G)`, and normal as `g x g⁻¹ x⁻¹ ∈ Z(G)` for every `g`. -/
theorem exists_normal_isMulCommutative_not_le_center [Group.IsNilpotent G]
    (hG : ¬ ∀ a b : G, a * b = b * a) :
    ∃ N : Subgroup G, N.Normal ∧ IsMulCommutative N ∧ ¬ N ≤ Subgroup.center G := by
  obtain ⟨x, hx2, hx⟩ := exists_mem_upperCentralSeries_two_not_mem_center hG
  have hxc : ∀ g : G, g * x * g⁻¹ * x⁻¹ ∈ Subgroup.center G := by
    intro g
    have h1 := Subgroup.mem_upperCentralSeries_succ_iff.mp hx2 g⁻¹
    rw [Subgroup.upperCentralSeries_one, commutatorElement_def, inv_inv] at h1
    rw [show g * x * g⁻¹ * x⁻¹ = g * (x * g⁻¹ * x⁻¹ * g) * g⁻¹ by group,
      Subgroup.mem_center_iff.mp h1 g, mul_inv_cancel_right]
    exact h1
  have hcomm : (insert x (Subgroup.center G : Set G)).Pairwise Commute := by
    rintro a ha b hb -
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact Commute.refl _
      · exact Subgroup.mem_center_iff.mp hb _
    · exact (Subgroup.mem_center_iff.mp ha b).symm
  refine ⟨Subgroup.closure (insert x (Subgroup.center G : Set G)), ⟨fun n hn g => ?_⟩,
    Subgroup.isMulCommutative_closure hcomm,
    fun h => hx (h (Subgroup.subset_closure (Set.mem_insert x _)))⟩
  induction hn using Subgroup.closure_induction with
  | mem a ha =>
    rcases ha with ha | ha
    · rw [ha, show g * x * g⁻¹ = g * x * g⁻¹ * x⁻¹ * x by group]
      exact mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem x (hxc g)))
        (Subgroup.subset_closure (Set.mem_insert x _))
    · rw [Subgroup.mem_center_iff.mp ha g, mul_inv_cancel_right]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem x ha)
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [show g * (a * b) * g⁻¹ = g * a * g⁻¹ * (g * b * g⁻¹) by group]
    exact mul_mem iha ihb
  | inv a _ iha =>
    rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
    exact inv_mem iha

end Nilpotent

/-! ## Systems of imprimitivity -/

section System

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **A finite nilpotent linear group that is not commutative has a system of imprimitivity.**
If `G` is reducible, Maschke's theorem gives `V = U ⊕ U'` with nonzero invariant summands, a
system of imprimitivity with two blocks. If `G` is irreducible, it is not primitive: the abelian
normal subgroups of a primitive group are central ((P1)), while `⟨Z(G), x⟩` is not. -/
theorem exists_isImprimitivitySystem_of_isNilpotent {G : Subgroup (V ≃ₗ[ℂ] V)} [Finite G]
    [Group.IsNilpotent G] (hG : ¬ ∀ a b : G, a * b = b * a) :
    ∃ (k : ℕ) (W : Fin k → Submodule ℂ V), HM16.IsImprimitivitySystem G W := by
  by_cases hirr : HM16.IsIrreducibleLin G
  · by_contra! hno
    obtain ⟨N, hN, hNc, hNz⟩ := exists_normal_isMulCommutative_not_le_center hG
    exact hNz (le_center_of_isPrimitiveLin ⟨hirr, hno⟩ N)
  · have hV : Nontrivial V := by
      by_contra hV
      rw [not_nontrivial_iff_subsingleton] at hV
      exact hG fun a b => Subtype.ext (LinearEquiv.ext fun v => Subsingleton.elim _ _)
    obtain ⟨U, hU, hU0, hUt⟩ :
        ∃ U : Submodule ℂ V, HM16.IsInvariantLin G U ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
      by_contra! h
      exact hirr ⟨hV, fun U hU => or_iff_not_imp_left.mpr (h U hU)⟩
    obtain ⟨U', hU', hc⟩ := isCompletelyReducibleLin_of_charZero G U hU
    have hU'0 : U' ≠ ⊥ := by
      rintro rfl
      exact hUt (by simpa using hc.sup_eq_top)
    have hinv : ∀ i, HM16.IsInvariantLin G (![U, U'] i) := fun i => by
      fin_cases i
      exacts [hU, hU']
    refine ⟨2, ![U, U'], le_rfl, fun i => ?_, ?_, ?_, fun g hg i => ⟨i, (hinv i).map_eq hg⟩⟩
    · fin_cases i
      exacts [hU0, hU'0]
    · refine (iSupIndep_pair (i := (0 : Fin 2)) (j := 1) (by decide) fun i => ?_).mpr hc.disjoint
      fin_cases i <;> simp
    · refine eq_top_iff.mpr ?_
      rw [← hc.sup_eq_top]
      exact sup_le (le_iSup (fun i => ![U, U'] i) 0) (le_iSup (fun i => ![U, U'] i) 1)

end System

/-! ## The monomial step -/

/-- **The monomial step in dimension `n`** (`MonomialBound n`), by strong induction on `n`: an
abelian `G` is its own abelian subgroup of index `1`; otherwise `G` has a system of
imprimitivity (`exists_isImprimitivitySystem_of_isNilpotent`), and
`exists_isMulCommutative_index_le_of_isImprimitivitySystem` applies with the induction
hypothesis in the dimensions of the blocks. -/
theorem monomialBound (n : ℕ) : MonomialBound n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hV G _ hG
  by_cases hc : ∀ a b : G, a * b = b * a
  · refine ⟨⊤, isMulCommutative_iff.2 fun a b => Subtype.ext (hc a b), ?_⟩
    rw [Subgroup.index_top]
    exact Nat.factorial_pos n
  · obtain ⟨k, W, hW⟩ := exists_isImprimitivitySystem_of_isNilpotent hc
    subst hV
    exact exists_isMulCommutative_index_le_of_isImprimitivitySystem hW fun m hm => (ih m hm).rep

/-- **`MonomialStep`** (`Groups/TheoremE/Interfaces.lean`): a finite nilpotent subgroup of
`GL(V)`, `V` a finite-dimensional complex vector space, has an abelian subgroup of index at most
`(dim V)!`. -/
theorem monomialStep : MonomialStep := by
  intro V _ _ _ G _ hG
  exact monomialBound _ V rfl G hG

end ShortestVectorLIP.TheoremE
