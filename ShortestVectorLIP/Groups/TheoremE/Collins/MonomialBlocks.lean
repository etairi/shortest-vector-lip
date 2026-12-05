import ShortestVectorLIP.Groups.HM16.LargeP.Imprimitive

/-!
# The monomial step: decompositions and blocks (M10, work package J)

The inductive step of `MonomialStep` (`Groups/TheoremE/Interfaces.lean`; the proof is in
`Groups/TheoremE/Collins/Monomial.lean`) for a finite nilpotent `G ≤ GL(V)` with a system of
imprimitivity `V = W₀ ⊕ ⋯ ⊕ W_{k-1}` (`HM16.IsImprimitivitySystem`, `k ≥ 2` nonzero blocks
permuted by `G`; a decomposition into two invariant summands is the case of a trivial
permutation):

* the kernel `K` of the action of `G` on the blocks has index at most `k!`;
* `K` fixes every block, the group it induces on `Wᵢ` is nilpotent, and the induction hypothesis
  in dimension `dim Wᵢ < dim V` gives a subgroup `Aᵢ ≤ K` of index at most `(dim Wᵢ)!` whose
  elements commute on `Wᵢ`;
* `⋂ Aᵢ` is abelian (its elements commute on every block, and the blocks span `V`), of index at
  most `∏ (dim Wᵢ)!` in `K`;
* `k! ∏ (dim Wᵢ)! ≤ (∑ dim Wᵢ)! = (dim V)!` (`factorial_card_mul_prod_factorial_le`).

## Main results

* `factorial_card_mul_prod_factorial_le`: `t! ∏ aᵢ! ≤ (∑ aᵢ)!` for `t` numbers `aᵢ ≥ 1`.
* `sum_finrank_eq_finrank_of_iSupIndep`: the dimensions of an independent spanning family of
  subspaces add up to `dim V`.
* `restrictRep`: the restriction of a representation `H →* GL(V)` to an invariant subspace.
* `exists_index_le_prod_commute_of_iSup_eq_top`: subgroups commuting on the summands of a
  spanning family give a subgroup with commuting image, of index at most the product.
* `MonomialBound n` (the statement of `MonomialStep` in dimension `n`), its representation form
  `MonomialRepBound n`, and `MonomialBound.rep`.
* `exists_isMulCommutative_index_le_of_isImprimitivitySystem`: the inductive step for a group
  with a system of imprimitivity.

## References

* `docs/notes/M10-study.md`, §5.5 ("A nilpotent finite linear group is monomial … with (P1) and
  induction through imprimitivity systems").
-/

open Module

namespace ShortestVectorLIP.TheoremE

/-! ## Arithmetic -/

section Arith

/-- `t! ∏ aᵢ! ≤ (∑ aᵢ)!` for a finset of `t` indices with `aᵢ ≥ 1`: the multinomial coefficient
`(∑ aᵢ)! / ∏ aᵢ!` is at least `t!`. -/
theorem factorial_card_mul_prod_factorial_le {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 1 ≤ a i) :
    s.card.factorial * ∏ i ∈ s, (a i).factorial ≤ (∑ i ∈ s, a i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have haj : 1 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hcS : s.card ≤ ∑ i ∈ s, a i := by
      have := Finset.card_nsmul_le_sum s a 1 fun i hi => ha i (Finset.mem_insert_of_mem hi)
      simpa using this
    set S := ∑ i ∈ s, a i
    set c := s.card
    set P := ∏ i ∈ s, (a i).factorial
    have hch : c + 1 ≤ (S + a j).choose (a j) := by
      rw [← Nat.choose_symm_add]
      calc c + 1 ≤ S + 1 := by omega
        _ = (S + 1).choose S := (Nat.choose_succ_self_right S).symm
        _ ≤ (S + a j).choose S := Nat.choose_le_choose S (by omega)
    calc (c + 1).factorial * ((a j).factorial * P)
        = (c + 1) * (a j).factorial * (c.factorial * P) := by rw [Nat.factorial_succ]; ring
      _ ≤ (c + 1) * (a j).factorial * S.factorial := by gcongr
      _ ≤ (S + a j).choose (a j) * (a j).factorial * S.factorial := by gcongr
      _ = (a j + S).factorial := by
        rw [add_comm (a j) S, ← Nat.add_choose_mul_factorial_mul_factorial S (a j)]
        ring

/-- The dimensions of an independent family of subspaces spanning `V` add up to `dim V`. -/
theorem sum_finrank_eq_finrank_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] {W : ι → Submodule K V}
    (hind : iSupIndep W) (hsup : ⨆ i, W i = ⊤) : ∑ i, finrank K (W i) = finrank K V := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup
  rw [finrank_eq_card_basis (hint.collectedBasis fun i => finBasis K (W i)),
    Fintype.card_sigma]
  simp only [Fintype.card_fin]

end Arith

/-! ## Restriction to an invariant subspace and products -/

section Restrict

variable {F V H : Type*} [Field F] [AddCommGroup V] [Module F V] [Group H]

/-- A subspace invariant under every `ρ h` is invariant under the image of `ρ`. -/
theorem isInvariantLin_range_of_forall (ρ : H →* (V ≃ₗ[F] V)) {W : Submodule F V}
    (hW : ∀ h, ∀ v ∈ W, ρ h v ∈ W) : HM16.IsInvariantLin ρ.range W := by
  rintro _ ⟨h, rfl⟩ v hv
  exact hW h v hv

/-- The restriction of a representation `ρ : H →* GL(V)` to a subspace `W` invariant under
every `ρ h`. -/
noncomputable def restrictRep (ρ : H →* (V ≃ₗ[F] V)) (W : Submodule F V)
    (hW : ∀ h, ∀ v ∈ W, ρ h v ∈ W) : H →* (W ≃ₗ[F] W) :=
  (HM16.restrictHom ρ.range W (isInvariantLin_range_of_forall ρ hW)).comp ρ.rangeRestrict

@[simp]
theorem restrictRep_apply (ρ : H →* (V ≃ₗ[F] V)) (W : Submodule F V)
    (hW : ∀ h, ∀ v ∈ W, ρ h v ∈ W) (h : H) (x : W) :
    ((restrictRep ρ W hW h x : W) : V) = ρ h x :=
  HM16.restrictHom_apply (isInvariantLin_range_of_forall ρ hW) _ x

/-- **Commuting on the summands.** Let `W i` be subspaces spanning `V`, and `A i ≤ H` subgroups
of index at most `m i` whose elements commute on `W i` (through `ρ`). Then `⋂ A i` has index at
most `∏ m i`, and the images of its elements commute. -/
theorem exists_index_le_prod_commute_of_iSup_eq_top {ι : Type*} [Fintype ι]
    (ρ : H →* (V ≃ₗ[F] V)) (W : ι → Submodule F V) (hsup : ⨆ i, W i = ⊤) (m : ι → ℕ)
    (hA : ∀ i, ∃ A : Subgroup H, A.index ≤ m i ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ v ∈ W i, ρ a (ρ b v) = ρ b (ρ a v)) :
    ∃ A : Subgroup H, A.index ≤ ∏ i, m i ∧ ∀ a ∈ A, ∀ b ∈ A, ρ a * ρ b = ρ b * ρ a := by
  choose A hAi hAc using hA
  refine ⟨⨅ i, A i, (Subgroup.index_iInf_le A).trans (Finset.prod_le_prod fun i _ => hAi i),
    fun a ha b hb => ?_⟩
  have ha' := Subgroup.mem_iInf.mp ha
  have hb' := Subgroup.mem_iInf.mp hb
  refine LinearEquiv.ext fun v => ?_
  show ρ a (ρ b v) = ρ b (ρ a v)
  have hv : v ∈ ⨆ i, W i := hsup ▸ Submodule.mem_top
  refine Submodule.iSup_induction W (motive := fun v => ρ a (ρ b v) = ρ b (ρ a v)) hv
    (fun i w hw => hAc i a (ha' i) b (hb' i) w hw) (by simp) fun x y hx hy => ?_
  simp only [map_add, hx, hy]

end Restrict

/-! ## The statement in one dimension -/

section Bound

/-- **The monomial step in dimension `n`**: every finite nilpotent subgroup of `GL(U)`,
`dim U = n`, has an abelian subgroup of index at most `n!`. `MonomialStep` is this statement
for every `n`. -/
def MonomialBound (n : ℕ) : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U], finrank ℂ U = n →
    ∀ (G : Subgroup (U ≃ₗ[ℂ] U)) [Finite G], Group.IsNilpotent G →
      ∃ A : Subgroup G, IsMulCommutative A ∧ A.index ≤ n.factorial

/-- **The monomial step in dimension `n`, representation form**: for every representation
`σ : H →* GL(U)` of a finite nilpotent group, `dim U = n`, some subgroup of `H` of index at most
`n!` has commuting image. The induction hypothesis is used in this form for the groups induced
on the blocks, which need not act faithfully. -/
def MonomialRepBound (n : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], Group.IsNilpotent H →
    ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U], finrank ℂ U = n →
      ∀ σ : H →* (U ≃ₗ[ℂ] U),
        ∃ A : Subgroup H, A.index ≤ n.factorial ∧ ∀ a ∈ A, ∀ b ∈ A, σ a * σ b = σ b * σ a

/-- The subgroup form gives the representation form: apply it to the image of `σ`. -/
theorem MonomialBound.rep {n : ℕ} (h : MonomialBound n) : MonomialRepBound n := by
  intro H _ _ hH U _ _ _ hU σ
  have : Finite σ.range := Finite.of_surjective _ σ.rangeRestrict_surjective
  have : Group.IsNilpotent σ.range := Group.nilpotent_of_surjective _ σ.rangeRestrict_surjective
  obtain ⟨A, hAc, hAi⟩ := h U hU σ.range this
  refine ⟨A.comap σ.rangeRestrict,
    (Subgroup.index_comap_of_surjective (H := A) σ.rangeRestrict_surjective).trans_le hAi,
    fun a ha b hb => ?_⟩
  have hab := mul_comm' (⟨_, Subgroup.mem_comap.mp ha⟩ : A) ⟨_, Subgroup.mem_comap.mp hb⟩
  exact congrArg (fun x : A => ((x : σ.range) : U ≃ₗ[ℂ] U)) hab

end Bound

/-! ## Systems of imprimitivity -/

section Blocks

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The inductive step for a system of imprimitivity.** Let `G ≤ GL(V)` be finite and
nilpotent with a system of imprimitivity `W₀, …, W_{k-1}`, and assume the monomial step in every
dimension below `dim V`. Then `G` has an abelian subgroup of index at most `(dim V)!`: the
kernel `K` of the action on the blocks has index at most `k!`, the induction hypothesis on each
block gives a subgroup of `K` of index at most `(dim Wᵢ)!` commuting on `Wᵢ`, their
intersection is abelian, and `k! ∏ (dim Wᵢ)! ≤ (dim V)!`. -/
theorem exists_isMulCommutative_index_le_of_isImprimitivitySystem
    {G : Subgroup (V ≃ₗ[ℂ] V)} [Finite G] [Group.IsNilpotent G] {k : ℕ}
    {W : Fin k → Submodule ℂ V} (hW : HM16.IsImprimitivitySystem G W)
    (ih : ∀ m < finrank ℂ V, MonomialRepBound m) :
    ∃ A : Subgroup G, IsMulCommutative A ∧ A.index ≤ (finrank ℂ V).factorial := by
  set K := hW.blockPerm.ker with hK
  have hKfix : ∀ g ∈ K, ∀ i, hW.blockIdx g i = i := fun g hg i => by
    rw [← hW.blockPerm_apply, MonoidHom.mem_ker.mp hg, Equiv.Perm.one_apply]
  let ρ : K →* (V ≃ₗ[ℂ] V) := G.subtype.comp K.subtype
  have hinv : ∀ i, ∀ g : K, ∀ v ∈ W i, ρ g v ∈ W i := fun i g v hv => by
    have := hW.apply_mem_blockIdx (g : G) hv
    rwa [hKfix g g.2 i] at this
  -- dimensions of the blocks
  have hpos : ∀ i, 1 ≤ finrank ℂ (W i) := fun i => Submodule.one_le_finrank_iff.mpr (hW.ne_bot i)
  have hsum : ∑ i, finrank ℂ (W i) = finrank ℂ V :=
    sum_finrank_eq_finrank_of_iSupIndep hW.indep hW.sup_eq
  have hlt : ∀ i, finrank ℂ (W i) < finrank ℂ V := by
    intro i
    refine Submodule.finrank_lt fun htop => ?_
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hW.two_le
    obtain ⟨j, hj⟩ := exists_ne i
    have hd : Disjoint (W j) (W i) := hW.indep.pairwiseDisjoint hj
    rw [htop, disjoint_top] at hd
    exact hW.ne_bot j hd
  -- the induction hypothesis on each block
  have hA : ∀ i, ∃ A : Subgroup K, A.index ≤ (finrank ℂ (W i)).factorial ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ v ∈ W i, ρ a (ρ b v) = ρ b (ρ a v) := by
    intro i
    obtain ⟨σ, hσ⟩ : ∃ σ : K →* (W i ≃ₗ[ℂ] W i), ∀ g x, ((σ g x : W i) : V) = ρ g x :=
      ⟨restrictRep ρ (W i) (hinv i), restrictRep_apply ρ (W i) (hinv i)⟩
    obtain ⟨A, hAi, hAc⟩ := ih _ (hlt i) K inferInstance (W i) rfl σ
    refine ⟨A, hAi, fun a ha b hb v hv => ?_⟩
    calc ρ a (ρ b v) = ((σ a (σ b ⟨v, hv⟩) : W i) : V) := by rw [hσ, hσ]
      _ = (((σ a * σ b) ⟨v, hv⟩ : W i) : V) := rfl
      _ = (((σ b * σ a) ⟨v, hv⟩ : W i) : V) := by rw [hAc a ha b hb]
      _ = ((σ b (σ a ⟨v, hv⟩) : W i) : V) := rfl
      _ = ρ b (ρ a v) := by rw [hσ, hσ]
  obtain ⟨B, hBi, hBc⟩ := exists_index_le_prod_commute_of_iSup_eq_top ρ W hW.sup_eq _ hA
  refine ⟨B.map K.subtype, ?_, ?_⟩
  · refine isMulCommutative_iff.2 ?_
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    exact Subtype.ext (Subtype.ext (hBc a ha b hb))
  · have hKi : K.index ≤ k.factorial := by
      rw [hK, Subgroup.index_ker]
      calc Nat.card hW.blockPerm.range ≤ Nat.card (Equiv.Perm (Fin k)) :=
            Subgroup.card_le_card_group _
        _ = k.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    have harith := factorial_card_mul_prod_factorial_le Finset.univ
      (fun i => finrank ℂ (W i)) fun i _ => hpos i
    simp only [Finset.card_univ, Fintype.card_fin, hsum] at harith
    rw [Subgroup.index_map_subtype]
    calc B.index * K.index ≤ (∏ i, (finrank ℂ (W i)).factorial) * k.factorial :=
          Nat.mul_le_mul hBi hKi
      _ = k.factorial * ∏ i, (finrank ℂ (W i)).factorial := mul_comm _ _
      _ ≤ (finrank ℂ V).factorial := harith

end Blocks

end ShortestVectorLIP.TheoremE
