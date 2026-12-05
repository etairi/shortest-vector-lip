import ShortestVectorLIP.Groups.TheoremE.Defs
import ShortestVectorLIP.Groups.Fitting.Basic
import ShortestVectorLIP.Groups.Fitting.Components
import ShortestVectorLIP.Groups.Fitting.CompositionFactors

/-!
# Theorem E, primitive case with `F(G) = Z(G) < G`: the group theory

The group-theoretic half of the case "primitive, `F(G) = Z(G) < G`" of Theorem E
(`docs/notes/M10-study.md`, §5.2; the interface `LinearPrimitiveComponentCase` of
`Groups/TheoremE/Interfaces.lean`). Nothing here mentions representations: the linear
algebra enters only through the hypotheses of `hasNilpotentNormalOfIndexLE_of_components`.

Let `Γ` be a finite group whose nilpotent normal subgroups are all central and which is not
nilpotent.

* `isNilpotent_of_commutator_le_center`: a subgroup `M` with `⁅M, M⁆ ≤ Z(Γ)` is nilpotent.
* `exists_minimal_normal_over_center`: there is `M ◁ Γ` with `Z(Γ) < M`, `M ⧸ Z(Γ)` minimal
  normal in `Γ ⧸ Z(Γ)` and nonabelian (§5.2: "`M/Z(G)` minimal normal is nonabelian (else `M`
  nilpotent)"). With `exists_isComponentFamily` (`Groups/Fitting/Components.lean`) this gives
  the components `L₁, …, L_t` of `E = ⁅M, M⁆` (`exists_components`).
* `hasNilpotentNormalOfIndexLE_of_components`: **the index count.** With
  `K = ⋂ N_Γ(Lᵢ)` (the kernel of the permutation action on the components) and
  `C = C_Γ(E)`, the chain `Z(Γ) ≤ C ≤ K ≤ Γ` gives
  `[Γ : Z(Γ)] = [Γ : K] [K : C] [C : Z(Γ)]`, where
  * `[Γ : K] ≤ kB`, from (B) for `Γ ⧸ K ↪ Sym(t)`;
  * `[K : C] ≤ ∏ kSᵢ`: `K → ∏ Aut(Lᵢ)` (conjugation, Mathlib's
    `Subgroup.normalizerMonoidHom`) has kernel `C` (`IsComponentFamily.centralizer_eq`), and its
    image lies in a product of subgroups `Rᵢ ≤ Aut(Lᵢ)` with `|Rᵢ| ≤ kSᵢ` (in the application,
    `Rᵢ` is the stabilizer of the faithful irreducible constituent of `Lᵢ`, bounded by (CF));
  * `[C : Z(Γ)] ≤ kC` whenever `C` has a nilpotent normal subgroup of index `≤ kC`: it lies in
    `F(C) = F(Γ) ∩ C ≤ Z(Γ)`.

So `Z(Γ)` is a nilpotent normal subgroup of index at most `kB * ∏ kSᵢ * kC`.

## References

* `docs/notes/M10-study.md`, §5.2, case "Primitive, `F(G) = Z(G) < G`".
-/

namespace ShortestVectorLIP.TheoremE.ComponentCase

open Subgroup

section Minimal

variable {Γ : Type*} [Group Γ]

/-- **A subgroup whose commutator subgroup is central is nilpotent** (of class at most `2`):
the kernel `⁅M, M⁆` of `M → M^{ab}` lies in `Z(M)`. -/
theorem isNilpotent_of_commutator_le_center {M : Subgroup Γ} (h : ⁅M, M⁆ ≤ center Γ) :
    Group.IsNilpotent M := by
  have hker : (Group.Abelianization.of : M →* Group.Abelianization M).ker ≤ center M := by
    rw [Group.Abelianization.ker_of]
    intro x hx
    have hx' : (x : Γ) ∈ ⁅M, M⁆ := by
      have hmap := mem_map_of_mem M.subtype hx
      rwa [_root_.commutator_def, map_commutator, ← MonoidHom.range_eq_map, range_subtype]
        at hmap
    rw [mem_center_iff]
    intro y
    exact Subtype.ext (mem_center_iff.1 (h hx') y)
  exact isNilpotent_of_ker_le_center _ hker

/-- A group whose center is everything is nilpotent. -/
theorem isNilpotent_of_center_eq_top (h : center Γ = ⊤) : Group.IsNilpotent Γ :=
  isNilpotent_of_ker_le_center (1 : Γ →* Unit) (by rw [MonoidHom.ker_one, h])

/-- **A minimal normal subgroup over the center.** If `Γ` is finite, not nilpotent, and every
nilpotent normal subgroup of `Γ` is central, then there is `M ◁ Γ` with `Z(Γ) < M`, such that
no normal subgroup lies strictly between `Z(Γ)` and `M`, and `M ⧸ Z(Γ)` is nonabelian
(`⁅M, M⁆ ≰ Z(Γ)`): otherwise `M` would be a nilpotent normal subgroup, hence central. -/
theorem exists_minimal_normal_over_center [Finite Γ]
    (hcen : ∀ N : Subgroup Γ, N.Normal → Group.IsNilpotent N → N ≤ center Γ)
    (hnil : ¬ Group.IsNilpotent Γ) :
    ∃ M : Subgroup Γ, M.Normal ∧ center Γ ≤ M ∧ M ≠ center Γ ∧
      (∀ N : Subgroup Γ, N.Normal → center Γ ≤ N → N ≤ M → N = center Γ ∨ N = M) ∧
      ¬ ⁅M, M⁆ ≤ center Γ := by
  have : Finite (Subgroup Γ) :=
    Finite.of_injective (fun H : Subgroup Γ => (H : Set Γ)) SetLike.coe_injective
  have htop : (⊤ : Subgroup Γ).Normal ∧ center Γ < ⊤ :=
    ⟨inferInstance, lt_top_iff_ne_top.2 fun h => hnil (isNilpotent_of_center_eq_top h)⟩
  obtain ⟨M, ⟨hMn, hZM⟩, hmin⟩ :=
    exists_minimal_of_wellFoundedLT (fun N : Subgroup Γ => N.Normal ∧ center Γ < N) ⟨⊤, htop⟩
  refine ⟨M, hMn, hZM.le, hZM.ne', fun N hN hZN hNM => ?_, fun hc => ?_⟩
  · rcases eq_or_ne N (center Γ) with h | h
    · exact Or.inl h
    · exact Or.inr (le_antisymm hNM (hmin ⟨hN, lt_of_le_of_ne hZN (Ne.symm h)⟩ hNM))
  · have := isNilpotent_of_commutator_le_center hc
    exact hZM.not_ge (hcen M hMn this)

/-- **The components** (§5.2): under the hypotheses of `exists_minimal_normal_over_center`, there
are `M ◁ Γ` and a component family `L : Fin t → Subgroup Γ` of `M` over `Z(Γ)`, `t ≥ 1`
(`⁅M, M⁆` is the central product of the quasisimple `Lᵢ`, permuted by conjugation). -/
theorem exists_components [Finite Γ]
    (hcen : ∀ N : Subgroup Γ, N.Normal → Group.IsNilpotent N → N ≤ center Γ)
    (hnil : ¬ Group.IsNilpotent Γ) :
    ∃ (M : Subgroup Γ) (_ : M.Normal) (t : ℕ) (L : Fin t → Subgroup Γ), 0 < t ∧
      IsComponentFamily (center Γ) M L := by
  obtain ⟨M, hMn, hZM, hMZ, hmin, hnab⟩ := exists_minimal_normal_over_center hcen hnil
  obtain ⟨t, L, ht, hL, -⟩ := exists_isComponentFamily le_rfl hZM hMZ hmin hnab
  exact ⟨M, hMn, t, L, ht, hL⟩

end Minimal

section Count

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- The automorphism group of a finite group is finite. -/
theorem finite_mulAut (L : Type*) [Group L] [Finite L] : Finite (MulAut L) :=
  Finite.of_injective (fun α : MulAut L => (α : L → L)) DFunLike.coe_injective

/-- **The index count of the components case** (§5.2). Let `Γ` be finite in the class
`CompositionFactorsSatisfy · P`, with every nilpotent normal subgroup central, and let
`L : Fin t → Subgroup Γ` be a component family of `M ◁ Γ` over `Z(Γ)`. Assume

* (B) for degree `t` with bound `kB` (it bounds `Γ ⧸ K ↪ Sym(t)`, `K = ⋂ N_Γ(Lᵢ)`);
* subgroups `Rᵢ ≤ Aut(Lᵢ)` with `|Rᵢ| ≤ kSᵢ` containing the automorphism of `Lᵢ` induced by
  every element of `N_Γ(Lᵢ)`;
* a nilpotent normal subgroup of index at most `kC` in `C = C_Γ(⁅M, M⁆)`.

Then the center `Z(Γ)` is a nilpotent normal subgroup of index at most `kB * ∏ kSᵢ * kC`. -/
theorem hasNilpotentNormalOfIndexLE_of_components {P : ∀ (Q : Type) [Group Q], Prop}
    (hP : IsIsoInvariant P) (hΓ : CompositionFactorsSatisfy Γ P)
    (hcen : ∀ N : Subgroup Γ, N.Normal → Group.IsNilpotent N → N ≤ center Γ)
    {M : Subgroup Γ} [M.Normal] {t : ℕ} {L : Fin t → Subgroup Γ}
    (hL : IsComponentFamily (center Γ) M L) {kB kC : ℕ} {kS : Fin t → ℕ}
    (hB : PermBound P t kB) (R : ∀ i, Subgroup (MulAut (L i)))
    (hR : ∀ i, Nat.card (R i) ≤ kS i)
    (hRmem : ∀ i (g : normalizer (L i : Set Γ)), (L i).normalizerMonoidHom g ∈ R i)
    (hC : HasNilpotentNormalOfIndexLE (centralizer ((⁅M, M⁆ : Subgroup Γ) : Set Γ)) kC) :
    HasNilpotentNormalOfIndexLE Γ (kB * (∏ i, kS i) * kC) := by
  classical
  obtain ⟨σ, -, hσ1⟩ := hL.exists_perm
  set C := centralizer ((⁅M, M⁆ : Subgroup Γ) : Set Γ) with hCdef
  -- `K = ker σ` normalizes every component
  have hKN : ∀ i, σ.ker ≤ normalizer (L i : Set Γ) := by
    intro i g hg
    rw [mem_normalizer_iff_map_conj_eq]
    exact (hσ1 g).1 hg i
  -- `Z(Γ) ≤ C ≤ K`
  have hZC : center Γ ≤ C := center_le_centralizer _
  have hCK : C ≤ σ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker, hσ1 g]
    intro i
    have hgi : g ∈ normalizer (L i : Set Γ) :=
      centralizer_le_normalizer _ (centralizer_le (hL.le_commutator i) hg)
    exact mem_normalizer_iff_map_conj_eq.1 hgi
  -- `[Γ : K] ≤ kB`
  have hK : σ.ker.index ≤ kB := by
    rw [index_ker]
    exact hB.card_le_of_fin σ.range
      (hΓ.of_surjective hP σ.rangeRestrict σ.rangeRestrict_surjective)
  -- `[K : C] ≤ ∏ kSᵢ`
  have hfin : ∀ i, Finite (R i) := fun i => by
    have := finite_mulAut (L i)
    infer_instance
  let τ : σ.ker →* ∀ i, R i := MonoidHom.pi fun i =>
    ((L i).normalizerMonoidHom.comp (inclusion (hKN i))).codRestrict (R i)
      (fun k => hRmem i _)
  have hτker : τ.ker = C.subgroupOf σ.ker := by
    ext k
    rw [MonoidHom.mem_ker, mem_subgroupOf, hCdef, hL.centralizer_eq, mem_iInf]
    constructor
    · intro hk i
      have h1 : (L i).normalizerMonoidHom (inclusion (hKN i) k) = 1 :=
        congrArg Subtype.val (congrFun hk i)
      have h2 := (MonoidHom.mem_ker).2 h1
      rw [normalizerMonoidHom_ker, mem_subgroupOf] at h2
      exact h2
    · intro hk
      funext i
      apply Subtype.ext
      have h2 : inclusion (hKN i) k ∈ (L i).normalizerMonoidHom.ker := by
        rw [normalizerMonoidHom_ker, mem_subgroupOf]
        exact hk i
      exact h2
  have hCKi : C.relIndex σ.ker ≤ ∏ i, kS i := by
    rw [relIndex, ← hτker, index_ker]
    calc Nat.card τ.range ≤ Nat.card (∀ i, R i) := card_le_card_group τ.range
      _ = ∏ i, Nat.card (R i) := Nat.card_pi
      _ ≤ ∏ i, kS i := Finset.prod_le_prod fun i _ => hR i
  -- `[C : Z(Γ)] ≤ kC`
  have hZCi : (center Γ).relIndex C ≤ kC := by
    obtain ⟨N, hNn, hNnil, hNk⟩ := hC
    refine le_trans (index_antitone fun x hx => ?_) hNk
    have hxF : x ∈ fittingSubgroup C := le_fittingSubgroup N hx
    have hxF' : (x : Γ) ∈ fittingSubgroup Γ ⊓ C := by
      rw [← map_subtype_fittingSubgroup C]
      exact mem_map_of_mem C.subtype hxF
    rw [mem_subgroupOf]
    exact hcen _ inferInstance inferInstance hxF'.1
  refine ⟨center Γ, inferInstance, inferInstance, ?_⟩
  rw [← relIndex_mul_index (hZC.trans hCK), ← relIndex_mul_relIndex _ _ _ hZC hCK]
  calc (center Γ).relIndex C * C.relIndex σ.ker * σ.ker.index
      ≤ kC * (∏ i, kS i) * kB := Nat.mul_le_mul (Nat.mul_le_mul hZCi hCKi) hK
    _ = kB * (∏ i, kS i) * kC := by ring

end Count

end ShortestVectorLIP.TheoremE.ComponentCase
