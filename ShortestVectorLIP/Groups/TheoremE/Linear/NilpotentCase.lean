import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.TheoremE.Linear.Multiplicity
import ShortestVectorLIP.Groups.TheoremE.Linear.ElemSection
import ShortestVectorLIP.Groups.TheoremE.Linear.TraceBound
import ShortestVectorLIP.Groups.Fitting.CompositionFactors

/-!
# Theorem E: the primitive case with `F(G) > Z(G)` (M10, work package D)

Proof of the case interface `LinearPrimitiveNilpotentCase` (`Groups/TheoremE/Interfaces.lean`;
`docs/notes/M10-study.md`, §5.2): for a finite primitive `G ≤ GL(V)`, `dim V = n ≥ 2`, in the
class `CompositionFactorsSatisfy · P`, with a nilpotent normal subgroup that is not central, there
are a prime `q`, `m ≥ 1` and `f ≥ 1` with `q^m f ≤ n` and a nilpotent normal subgroup of `G` of
index at most `|GL_{2m}(q)| · b(f)`, given (A) below `n` with bound `b`.

## Proof

Write `Z = Z(G)`.

1. (`exists_elemSection`) There is a prime `q` and a nilpotent normal `M` with `Z ≤ M`, `M ⊄ Z`,
   `⁅M, M⁆ ⊆ Z` and `x^q ∈ Z` for `x ∈ M`.
2. (P1, `le_center_of_isPrimitiveLin`) `Z(M) ≤ Z`: `Z(M)` is an abelian normal subgroup of the
   primitive group `G`. Central elements of `G` are scalars
   (`exists_smul_of_mem_center_of_isPrimitiveLin`), which gives an injective character
   `j : Z →* ℂ` (`exists_injective_scalar_hom`).
3. (`relIndex_eq_sq_of_maximal_commute`) A maximal abelian `A` with `Z ≤ A ≤ M` has
   `[M : Z] = [M : A]²`; as `M / Z` has exponent `q`, `[M : A] = q^m` and `[M : Z] = q^{2m}`,
   with `m ≥ 1` since `M ⊄ Z`.
4. (`exists_index_sup_centralizer_le_GL`) `[G : M C] ≤ |GL_{2m}(q)|` for `C = C_G(M)`.
5. (P3, `exists_multiplicitySpace_of_isPrimitiveLin`) `V|_M ≅ W^{⊕f}` with `W ≠ 0`
   `M`-invariant, `f · dim W = n`, and `C` acts faithfully on an `f`-dimensional space. By the
   trace argument (`natCard_quotient_le_finrank_sq`), `q^{2m} = [M : Z] ≤ (dim W)²`, so
   `q^m ≤ dim W`, `q^m f ≤ n`, and `f < n`.
6. (A) in dimension `f` for `C` (a normal subgroup, so in the class) gives `[C : F(C)] ≤ b(f)`.
   Since `M ⊔ (F(G) ∩ C) ≤ F(G)` and `F(G) ∩ C = F(C)`,
   `[G : F(G)] ≤ [G : M C] [C : F(C)] ≤ |GL_{2m}(q)| b(f)`.

## Main results

* `linearPrimitiveNilpotentCase_holds : LinearPrimitiveNilpotentCase`.
* `exists_injective_scalar_hom`: a group of scalar transformations of a nonzero space embeds
  into `ℂ`.

## References

* `docs/notes/M10-study.md`, §5.2 (primitive case, `F(G) > Z(G)`).
-/

namespace ShortestVectorLIP.TheoremE

open scoped commutatorElement
open Matrix

/-- **Scalars as a character.** If every element of a subgroup `Z` of `G ≤ GL(V)`, `V ≠ 0`, acts
as a scalar, then `z ↦ (its scalar)` is an injective homomorphism `Z →* ℂ`. -/
theorem exists_injective_scalar_hom {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {G : Subgroup (V ≃ₗ[ℂ] V)} (Z : Subgroup G)
    (hscal : ∀ z ∈ Z, ∃ c : ℂ, ∀ v, (z : V ≃ₗ[ℂ] V) v = c • v) :
    ∃ j : Z →* ℂ, Function.Injective j ∧
      ∀ (z : Z) (v : V), ((z : G) : V ≃ₗ[ℂ] V) v = j z • v := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have huniq : ∀ c c' : ℂ, c • v₀ = c' • v₀ → c = c' := fun c c' h =>
    smul_left_injective ℂ hv₀ h
  choose c hc using fun z : Z => hscal z z.2
  refine ⟨{ toFun := c, map_one' := ?_, map_mul' := ?_ }, ?_, hc⟩
  · apply huniq
    rw [← hc 1, one_smul]
    rfl
  · intro x y
    apply huniq
    rw [← hc (x * y), mul_comm, mul_smul, ← hc x, ← LinearEquiv.map_smul, ← hc y]
    rfl
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    refine LinearEquiv.ext fun v => ?_
    change ((x : G) : V ≃ₗ[ℂ] V) v = ((y : G) : V ≃ₗ[ℂ] V) v
    have h' : c x = c y := h
    rw [hc x, hc y, h']

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **`Z(M) ≤ Z(G)`** for a normal subgroup `M` of a primitive group (P1): `M ∩ C_G(M)` is an
abelian normal subgroup. -/
theorem mem_center_of_commute_of_isPrimitiveLin {G : Subgroup (V ≃ₗ[ℂ] V)}
    (hprim : HM16.IsPrimitiveLin G) {M : Subgroup G} (hM : M.Normal) {x : G} (hx : x ∈ M)
    (hxM : ∀ y ∈ M, x * y = y * x) : x ∈ Subgroup.center G := by
  let K : Subgroup G := M ⊓ Subgroup.centralizer (M : Set G)
  have : K.Normal := Subgroup.normal_inf_normal M _
  have : IsMulCommutative K :=
    ⟨⟨fun a b => Subtype.ext (Subgroup.mem_centralizer_iff.mp b.2.2 a a.2.1)⟩⟩
  exact le_center_of_isPrimitiveLin hprim K
    ⟨hx, Subgroup.mem_centralizer_iff.mpr fun y hy => (hxM y hy).symm⟩

/-- **The index bound.** For normal subgroups `M ≤ F` and `C` of a finite group,
`[G : F] ≤ [G : M C] · [C : F ∩ C]`: `M (F ∩ C) ≤ F` has index `[G : M C] [M C : M (F ∩ C)]`,
and `[M C : M (F ∩ C)] = [C : C ∩ M (F ∩ C)] ≤ [C : F ∩ C]`. -/
theorem index_le_index_sup_mul_relIndex {Γ : Type*} [Group Γ] [Finite Γ] (M C F : Subgroup Γ)
    [M.Normal] [C.Normal] [F.Normal] (hMF : M ≤ F) :
    F.index ≤ (M ⊔ C).index * F.relIndex C := by
  set H₁ : Subgroup Γ := M ⊔ (F ⊓ C) with hH₁
  have hH₁F : H₁ ≤ F := sup_le hMF inf_le_left
  have hH₁le : H₁ ≤ M ⊔ C := sup_le le_sup_left (inf_le_right.trans le_sup_right)
  have hsup : H₁ ⊔ C = M ⊔ C := by
    apply le_antisymm (sup_le hH₁le le_sup_right)
    exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have : H₁.Normal := Subgroup.sup_normal _ _
  have hrel : H₁.relIndex (M ⊔ C) ≤ F.relIndex C := by
    rw [← hsup, Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right F C]
    exact Subgroup.relIndex_le_of_le_left le_sup_right Subgroup.index_ne_zero_of_finite
  calc F.index ≤ H₁.index := Subgroup.index_antitone hH₁F
    _ = H₁.relIndex (M ⊔ C) * (M ⊔ C).index := (Subgroup.relIndex_mul_index hH₁le).symm
    _ ≤ F.relIndex C * (M ⊔ C).index := Nat.mul_le_mul_right _ hrel
    _ = (M ⊔ C).index * F.relIndex C := mul_comm _ _

/-- **(A), primitive case with `F(G) > Z(G)`** (`docs/notes/M10-study.md`, §5.2): the case
interface `LinearPrimitiveNilpotentCase` holds. -/
theorem linearPrimitiveNilpotentCase_holds : LinearPrimitiveNilpotentCase := by
  intro P hP n b hn ih V _ _ _ hV G _ hG hprim hN
  obtain ⟨N, hNn, hNnil, hNc⟩ := hN
  have : Nontrivial V := hprim.1.1
  -- Step 1: the section `M`.
  obtain ⟨q, M, hq, hMn, hMnil, hZM, hMZ, hMcomm, hMexp⟩ := exists_elemSection hNc
  -- Step 2: `Z(M) ≤ Z(G)` and the scalar character of `Z(G)`.
  have hcen : ∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → x ∈ Subgroup.center G :=
    fun x hx hxM => mem_center_of_commute_of_isPrimitiveLin hprim hMn hx hxM
  obtain ⟨j, hj, hjv⟩ := exists_injective_scalar_hom (Subgroup.center G)
    fun z hz => exists_smul_of_mem_center_of_isPrimitiveLin hprim hz
  -- Step 3: a maximal abelian subgroup, `[M : Z] = [M : A]²`.
  obtain ⟨A, hZA, hAM, hAc, hAmax⟩ := exists_maximal_commute hZM le_rfl
  have hsq : (Subgroup.center G).relIndex M = A.relIndex M ^ 2 :=
    relIndex_eq_sq_of_maximal_commute le_rfl hj hMcomm hcen hZA hAM hAc hAmax
  -- Step 4: `[G : M C] ≤ |GL_d(q)|` with `q^d = [M : Z]`.
  obtain ⟨d, hd, hGL⟩ := exists_index_sup_centralizer_le_GL le_rfl hj hMcomm hcen hq hMexp
  have hdvd : A.relIndex M ∣ q ^ d :=
    ⟨(Subgroup.center G).relIndex A, by
      rw [← hd, ← Subgroup.relIndex_mul_relIndex _ A M hZA hAM, mul_comm]⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hq).1 hdvd
  have hd2 : d = 2 * m := by
    have h1 : q ^ d = q ^ (2 * m) := by rw [← hd, hsq, hm, ← pow_mul, mul_comm]
    exact Nat.pow_right_injective hq.two_le h1
  have hm1 : 1 ≤ m := by
    by_contra h0
    have h1 : (Subgroup.center G).relIndex M = 1 := by
      rw [hsq, hm, show m = 0 by omega, pow_zero, one_pow]
    exact hMZ (Subgroup.relIndex_eq_one.mp h1)
  -- Step 5: the multiplicity space and the trace bound.
  obtain ⟨W, f, hW0, hWinv, hWf, U, _, _, _, hUf, ρ, hρ⟩ :=
    exists_multiplicitySpace_of_isPrimitiveLin hprim M
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
  let ρW : M →* Module.End ℂ W :=
    { toFun := fun x => (((x : G) : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V).restrict (hWinv (x : G) x.2)
      map_one' := LinearMap.ext fun w => Subtype.ext rfl
      map_mul' := fun x y => LinearMap.ext fun w => Subtype.ext rfl }
  have htrace : (Subgroup.center G).relIndex M ≤ Module.finrank ℂ W ^ 2 := by
    refine natCard_quotient_le_finrank_sq ρW ((Subgroup.center G).subgroupOf M) ?_ ?_
    · intro x y hxy
      have hz : ((⁅x, y⁆ : M) : G) ∈ Subgroup.center G := by
        rw [show ((⁅x, y⁆ : M) : G) = ⁅(x : G), (y : G)⁆ from map_commutatorElement M.subtype x y]
        exact hMcomm _ x.2 _ y.2
      refine ⟨j ⟨_, hz⟩, fun h1 => hxy ?_, ?_⟩
      · apply Subtype.ext
        apply Subtype.ext
        refine LinearEquiv.ext fun v => ?_
        rw [hjv ⟨_, hz⟩ v, h1, one_smul]
        rfl
      · refine LinearMap.ext fun w => Subtype.ext ?_
        change (((⁅x, y⁆ : M) : G) : V ≃ₗ[ℂ] V) w = j ⟨_, hz⟩ • (w : V)
        exact hjv ⟨_, hz⟩ w
    · intro t ht
      rw [Subgroup.mem_subgroupOf]
      refine hcen _ t.2 fun y hy => ?_
      have := ht ⟨y, hy⟩
      exact (congrArg Subtype.val this).symm
  have hqW : q ^ m ≤ Module.finrank ℂ W := by
    by_contra h
    push Not at h
    have h1 := Nat.pow_lt_pow_left h (two_ne_zero)
    rw [← hm, ← hsq] at h1
    omega
  have hq2 : 2 ≤ q ^ m := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, zero_mul, hV] at hWf
      omega
    · exact h0
  have hfW : Module.finrank ℂ V = f * Module.finrank ℂ W := hWf.symm
  have hqmf : q ^ m * f ≤ n := by
    rw [← hV, hfW, mul_comm f]
    exact Nat.mul_le_mul_right f hqW
  have hfn : f < n := by
    have : 2 * f ≤ n := le_trans (Nat.mul_le_mul_right f hq2) hqmf
    omega
  -- Step 6: (A) for the centralizer `C` and the index computation.
  have : M.Normal := hMn
  have hCcl : CompositionFactorsSatisfy (Subgroup.centralizer (M : Set G)) P :=
    hG.normal hP _
  have hCb : HasNilpotentNormalOfIndexLE (Subgroup.centralizer (M : Set G)) (b f) :=
    ih f hfn _ hCcl U hUf ρ hρ
  have hFC : (fittingSubgroup (Subgroup.centralizer (M : Set G))).index ≤ b f :=
    index_fittingSubgroup_le_iff.mpr hCb
  have : Group.IsNilpotent M := hMnil
  have hMF : M ≤ fittingSubgroup G := le_fittingSubgroup M
  refine ⟨q, m, f, hq, hm1, hf1, hqmf, fittingSubgroup G, inferInstance, inferInstance, ?_⟩
  calc (fittingSubgroup G).index
      ≤ (M ⊔ Subgroup.centralizer (M : Set G)).index *
          (fittingSubgroup G).relIndex (Subgroup.centralizer (M : Set G)) :=
        index_le_index_sup_mul_relIndex M _ (fittingSubgroup G) hMF
    _ = (M ⊔ Subgroup.centralizer (M : Set G)).index *
          (fittingSubgroup (Subgroup.centralizer (M : Set G))).index := by
        rw [Subgroup.relIndex, subgroupOf_fittingSubgroup]
    _ ≤ Nat.card (GL (Fin (2 * m)) (ZMod q)) * b f := by
        rw [← hd2]
        exact Nat.mul_le_mul hGL hFC

end ShortestVectorLIP.TheoremE
