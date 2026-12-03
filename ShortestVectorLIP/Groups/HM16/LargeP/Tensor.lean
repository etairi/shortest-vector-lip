import ShortestVectorLIP.Groups.HM16.LargeP.Clifford

/-!
# [HM16, §7] for `q ≥ 5`: tensor decompositions (M5, WS5)

We work in the model `V = Fin k → W` of `V ≅ W ⊗ 𝔽^k` (review `docs/notes/M5-WS5-review.md`,
§A.6). A subgroup `N_W ≤ GL(W)` acts diagonally (`diagHom`), and `B ⊗ C` is
`(B ⊗ C) v i = Σ_j C_{ij} B (v j)` (`tensorLin`, `tensorHom`).

* `exists_tensorLin_of_twist` (**[KL90, Lemma 4.4.3(ii)], reproved**): if `End_{𝔽 N_W}(W) = 𝔽`
  and `g` normalizes the diagonal `N_W`, inducing on it the same automorphism as some `B ∈ GL(W)`,
  then `g = B ⊗ C`. No Skolem–Noether: `c = g · diag(B)⁻¹` commutes with the diagonal `N_W`, so
  its blocks are scalars by Schur.
* `exists_twist_of_isNIso`: such a `B` exists when `g V₀ ≅ V₀` for the first copy `V₀` of `W`
  (homogeneity, `isNIso_of_isPrimitiveLin`).
* `exists_isBaseLin_two_of_tensor` ([HM16, §7], with **[LS02, Lemma 3.3(ii)] reproved**): if
  every `g ∈ G` is some `B ⊗ C`, then `G₁ = {B}` and `G₂ = {C}` are solvable (images of
  `P = {(B, C) | B ⊗ C ∈ G}`, an extension of `G` by the abelian group of pairs of scalars;
  review finding 7: `G` is only a subdirect product) and irreducible, contain the scalars, and
  have smaller dimension when `1 < k < dim V`; strong bases `x₁, x₂` of `G₁` and `y₁, y₂` of
  `G₂` give the base `x₁ ⊗ y₁, x₂ ⊗ y₂` of `G` (pure tensors, `exists_smul_of_tensor_eq`).

## References

* [HM16] Z. Halasi, A. Maróti, arXiv:1310.5454v3, §7.
* [KL90] P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups*,
  Cambridge Univ. Press, 1990, Lemma 4.4.3(ii).
* [LS02] M. W. Liebeck, A. Shalev, *Bases of primitive linear groups*, J. Algebra 252 (2002),
  95–113, Lemma 3.3(ii).
-/

namespace ShortestVectorLIP.HM16

open Module

section TensorModel

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {k : ℕ}

variable (k) in
/-- The diagonal action `a ↦ a ⊗ 1` on `Fin k → W`. -/
def diagHom : (W ≃ₗ[F] W) →* ((Fin k → W) ≃ₗ[F] (Fin k → W)) where
  toFun a := LinearEquiv.piCongrRight fun _ => a
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem diagHom_apply (a : W ≃ₗ[F] W) (v : Fin k → W) (i : Fin k) :
    diagHom k a v i = a (v i) :=
  rfl

/-- `B ⊗ C` on `Fin k → W`: `(B ⊗ C) v i = Σ_j C_{ij} B (v j)`. -/
def tensorLin (B : Module.End F W) (C : Module.End F (Fin k → F)) :
    Module.End F (Fin k → W) :=
  LinearMap.pi fun i => ∑ j, LinearMap.toMatrix' C i j • (B ∘ₗ LinearMap.proj j)

theorem tensorLin_apply (B : Module.End F W) (C : Module.End F (Fin k → F)) (v : Fin k → W)
    (i : Fin k) : tensorLin B C v i = ∑ j, LinearMap.toMatrix' C i j • B (v j) := by
  simp only [tensorLin, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

theorem tensorLin_mul (B₁ B₂ : Module.End F W) (C₁ C₂ : Module.End F (Fin k → F)) :
    tensorLin B₁ C₁ * tensorLin B₂ C₂ = tensorLin (B₁ * B₂) (C₁ * C₂) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [mul_apply_eq_comp, tensorLin_apply, map_sum, map_smul, LinearMap.toMatrix'_mul,
    Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem tensorLin_one : tensorLin (1 : Module.End F W) (1 : Module.End F (Fin k → F)) = 1 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [tensorLin_apply, LinearMap.toMatrix'_one]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, one_apply_eq_self,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `(B ⊗ C)(x ⊗ y) = B x ⊗ C y`. -/
theorem tensorLin_pure (B : Module.End F W) (C : Module.End F (Fin k → F)) (x : W)
    (y : Fin k → F) : tensorLin B C (fun j => y j • x) = fun i => C y i • B x := by
  funext i
  rw [tensorLin_apply]
  simp only [map_smul, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [← LinearMap.toMatrix'_mulVec C y]
  rfl

/-- `(B, C) ↦ B ⊗ C` as a group homomorphism. -/
def tensorHom : (W ≃ₗ[F] W) × ((Fin k → F) ≃ₗ[F] (Fin k → F)) →*
    ((Fin k → W) ≃ₗ[F] (Fin k → W)) where
  toFun p := LinearEquiv.ofLinearMap (tensorLin (p.1 : Module.End F W) (p.2 : Module.End F _))
    (tensorLin ((p.1⁻¹ : W ≃ₗ[F] W) : Module.End F W)
      ((p.2⁻¹ : (Fin k → F) ≃ₗ[F] (Fin k → F)) : Module.End F _))
    (by
      rw [← Module.End.mul_eq_comp, tensorLin_mul, coe_mul_coe_inv_eq_one,
        coe_mul_coe_inv_eq_one, tensorLin_one]
      rfl)
    (by
      rw [← Module.End.mul_eq_comp, tensorLin_mul, coe_inv_mul_coe_eq_one,
        coe_inv_mul_coe_eq_one, tensorLin_one]
      rfl)
  map_one' := LinearEquiv.ext fun v => by
    change tensorLin ((1 : W ≃ₗ[F] W) : Module.End F W)
      ((1 : (Fin k → F) ≃ₗ[F] (Fin k → F)) : Module.End F _) v = v
    rw [LinearEquiv.coe_toLinearMap_one, LinearEquiv.coe_toLinearMap_one, ← Module.End.one_eq_id,
      ← Module.End.one_eq_id, tensorLin_one]
    rfl
  map_mul' p q := LinearEquiv.ext fun v => by
    change tensorLin ((p.1 * q.1 : W ≃ₗ[F] W) : Module.End F W)
      ((p.2 * q.2 : (Fin k → F) ≃ₗ[F] (Fin k → F)) : Module.End F (Fin k → F)) v =
      (tensorLin (p.1 : Module.End F W) (p.2 : Module.End F (Fin k → F)) *
        tensorLin (q.1 : Module.End F W) (q.2 : Module.End F (Fin k → F)) :
          Module.End F (Fin k → W)) v
    rw [tensorLin_mul, LinearEquiv.coe_toLinearMap_mul, LinearEquiv.coe_toLinearMap_mul]

theorem tensorHom_apply (p : (W ≃ₗ[F] W) × ((Fin k → F) ≃ₗ[F] (Fin k → F))) (v : Fin k → W) :
    tensorHom p v = tensorLin (p.1 : Module.End F W) (p.2 : Module.End F _) v :=
  rfl

/-- **Pure tensors** ([LS02, Lemma 3.3(ii)]): if `(B ⊗ C)(x ⊗ y) = x ⊗ y` with `x, y ≠ 0`, then
`B` fixes the line `⟨x⟩` and `C` the line `⟨y⟩`. -/
theorem exists_smul_of_tensor_eq {B : Module.End F W} {C : Module.End F (Fin k → F)} {x : W}
    {y : Fin k → F} (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ i, C y i • B x = y i • x) :
    (∃ c : F, B x = c • x) ∧ ∃ d : F, C y = d • y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (funext hall)
  have hCi : C y i ≠ 0 := by
    intro h0
    have := h i
    rw [h0, zero_smul] at this
    exact hi (smul_eq_zero.mp this.symm |>.resolve_right hx)
  set c := (C y i)⁻¹ * y i with hc
  have hBx : B x = c • x := by
    rw [hc, mul_smul, ← h i, smul_smul, inv_mul_cancel₀ hCi, one_smul]
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero hCi) hi
  refine ⟨⟨c, hBx⟩, c⁻¹, funext fun j => ?_⟩
  have := h j
  rw [hBx, smul_smul] at this
  have e : C y j * c = y j := by
    have h2 : (C y j * c - y j) • x = 0 := by rw [sub_smul, this, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hx)
  change C y j = c⁻¹ * y j
  calc C y j = C y j * c * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc0, mul_one]
    _ = c⁻¹ * y j := by rw [e, mul_comm]

/-- **[KL90, Lemma 4.4.3(ii)], reproved**: if `End_{𝔽 N_W}(W) = 𝔽` and `g` normalizes the
diagonal `N_W`, inducing on it the automorphism `a ↦ a'` with `B a' = a B`, then `g = B ⊗ C`. -/
theorem exists_tensorLin_of_twist {NW : Subgroup (W ≃ₗ[F] W)}
    (hEnd : ∀ f : Module.End F W, (∀ a ∈ NW, ∀ w, f (a w) = a (f w)) → ∃ c : F, ∀ w, f w = c • w)
    {g : (Fin k → W) ≃ₗ[F] (Fin k → W)} {B : W ≃ₗ[F] W}
    (hgB : ∀ a ∈ NW, ∃ a' ∈ NW, (∀ v, g (diagHom k a' v) = diagHom k a (g v)) ∧
      ∀ w, B (a' w) = a (B w)) :
    ∃ C : Module.End F (Fin k → F), ∀ v, g v = tensorLin (B : Module.End F W) C v := by
  classical
  -- `c = g · diag(B)⁻¹` commutes with the diagonal `N_W`
  set c : (Fin k → W) ≃ₗ[F] (Fin k → W) := g * diagHom k B⁻¹ with hc
  have hcomm : ∀ a ∈ NW, ∀ v, c (diagHom k a v) = diagHom k a (c v) := by
    intro a ha v
    obtain ⟨a', ha', hga, hBa⟩ := hgB a ha
    have hBinv : ∀ w, B.symm (a w) = a' (B.symm w) := fun w => by
      apply B.injective
      rw [LinearEquiv.apply_symm_apply, hBa, LinearEquiv.apply_symm_apply]
    have e : diagHom k B⁻¹ (diagHom k a v) = diagHom k a' (diagHom k B⁻¹ v) :=
      funext fun j => hBinv (v j)
    change g (diagHom k B⁻¹ (diagHom k a v)) = diagHom k a (g (diagHom k B⁻¹ v))
    rw [e, hga]
  -- the blocks of `c` are scalars
  let blk : Fin k → Fin k → Module.End F W := fun i j =>
    LinearMap.proj i ∘ₗ (c : Module.End F (Fin k → W)) ∘ₗ LinearMap.single F (fun _ => W) j
  have hblk : ∀ i j w, blk i j w = c (Pi.single j w) i := fun _ _ _ => rfl
  have hdiag_single : ∀ a : W ≃ₗ[F] W, ∀ j w, diagHom k a (Pi.single j w) = Pi.single j (a w) :=
    fun a j w => funext fun l => by
      rw [diagHom_apply]
      by_cases hl : l = j
      · subst hl
        simp
      · simp [Pi.single_eq_of_ne hl]
  have hΓ : ∀ i j, ∃ γ : F, ∀ w, blk i j w = γ • w := fun i j => hEnd _ fun a ha w => by
    rw [hblk, hblk, ← hdiag_single, hcomm a ha, diagHom_apply]
  choose Γ hΓ using hΓ
  refine ⟨Matrix.toLin' (Matrix.of Γ), fun v => funext fun i => ?_⟩
  rw [tensorLin_apply, LinearMap.toMatrix'_toLin']
  have hg : g v = c (diagHom k B v) := by
    change g v = g (diagHom k B⁻¹ (diagHom k B v))
    congr 1
    funext j
    change v j = B.symm (B (v j))
    rw [LinearEquiv.symm_apply_apply]
  rw [hg]
  have hu : diagHom k B v = ∑ j, Pi.single j (diagHom k B v j) := (Finset.univ_sum_single _).symm
  rw [hu, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hblk, hΓ, Matrix.of_apply, diagHom_apply]
  rfl

theorem diagHom_single (a : W ≃ₗ[F] W) (j : Fin k) (w : W) :
    diagHom k a (Pi.single j w) = Pi.single j (a w) :=
  funext fun l => by
    rw [diagHom_apply]
    by_cases hl : l = j
    · subst hl
      simp
    · simp [Pi.single_eq_of_ne hl]

/-- `(B ⊗ 1)` is the diagonal action of `B`. -/
theorem tensorLin_one_right (B : Module.End F W) (v : Fin k → W) (i : Fin k) :
    tensorLin B (1 : Module.End F (Fin k → F)) v i = B (v i) := by
  rw [tensorLin_apply, LinearMap.toMatrix'_one]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- `(B ⊗ C) v = β γ v` for scalars `B = β`, `C = γ`. -/
theorem tensorLin_smul_smul (β γ : F) (v : Fin k → W) :
    tensorLin (β • (1 : Module.End F W)) (γ • (1 : Module.End F (Fin k → F))) v = (γ * β) • v := by
  funext i
  rw [tensorLin_apply, map_smul, LinearMap.toMatrix'_one,
    Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp [smul_smul]

variable (F) in
/-- The first copy `W ⊗ e_{i₀}` of `W` in `Fin k → W`. -/
def firstCopy (i₀ : Fin k) : Submodule F (Fin k → W) :=
  LinearMap.range (LinearMap.single F (fun _ => W) i₀)

theorem eq_single_of_mem_firstCopy {i₀ : Fin k} {u : Fin k → W} (hu : u ∈ firstCopy F i₀) :
    u = Pi.single i₀ (u i₀) := by
  obtain ⟨w, rfl⟩ := hu
  simp

/-- **The twist `B`** ([HM16, §7], via homogeneity): if `g V₀ ≅ V₀` as `𝔽 N`-modules for the first
copy `V₀` of `W`, then some `B ∈ GL(W)` satisfies `B a' = a B` whenever `g (a' ⊗ 1) = (a ⊗ 1) g`. -/
theorem exists_twist_of_isNIso [FiniteDimensional F W] {NW : Subgroup (W ≃ₗ[F] W)} (i₀ : Fin k)
    {g : (Fin k → W) ≃ₗ[F] (Fin k → W)}
    (hiso : IsNIso (NW.map (diagHom k)) ((firstCopy F i₀).map (g : Module.End F (Fin k → W)))
      (firstCopy F i₀)) :
    ∃ B : W ≃ₗ[F] W, ∀ a ∈ NW, ∀ a' : W ≃ₗ[F] W,
      (∀ v, g (diagHom k a' v) = diagHom k a (g v)) → ∀ w, B (a' w) = a (B w) := by
  obtain ⟨f, hf, hfmap, hfinj⟩ := hiso
  let Bl : Module.End F W := LinearMap.proj i₀ ∘ₗ f ∘ₗ (g : Module.End F (Fin k → W)) ∘ₗ
    LinearMap.single F (fun _ => W) i₀
  have hBl : ∀ w, Bl w = f (g (Pi.single i₀ w)) i₀ := fun _ => rfl
  have hgmem : ∀ w, g (Pi.single i₀ w) ∈ (firstCopy F i₀).map (g : Module.End F (Fin k → W)) :=
    fun w => ⟨Pi.single i₀ w, ⟨w, rfl⟩, rfl⟩
  have hfmem : ∀ w, f (g (Pi.single i₀ w)) ∈ firstCopy F i₀ := fun w => by
    rw [← hfmap]
    exact Submodule.mem_map_of_mem (hgmem w)
  have hinj : Function.Injective Bl := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, hBl] at hw
    have h0 : f (g (Pi.single i₀ w)) = 0 := by
      rw [eq_single_of_mem_firstCopy (hfmem w), hw, Pi.single_zero]
    have := hfinj _ (hgmem w) h0
    rw [g.map_eq_zero_iff] at this
    simpa using congrFun this i₀
  refine ⟨LinearEquiv.ofInjectiveEndo Bl hinj, fun a ha a' hga w => ?_⟩
  change Bl (a' w) = a (Bl w)
  rw [hBl, hBl, ← diagHom_single, hga, hf _ (Subgroup.mem_map_of_mem _ ha), diagHom_apply]

end TensorModel

section TensorBase

variable {F W : Type} [Field F] [Finite F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  {k : ℕ}

/-- A strong base may be chosen with nonzero entries. -/
theorem exists_isStrongBaseLin_ne_zero {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Nontrivial U] {H : Subgroup (U ≃ₗ[K] U)} {v : Fin 2 → U} (hv : IsStrongBaseLin H v) :
    ∃ w : Fin 2 → U, IsStrongBaseLin H w ∧ ∀ i, w i ≠ 0 := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  refine ⟨fun i => if v i = 0 then u₀ else v i, fun g hg hl => hv g hg fun i => ?_, fun i => ?_⟩
  · by_cases h : v i = 0
    · exact ⟨0, by rw [h, map_zero, zero_smul]⟩
    · have := hl i
      simp only [h, ite_false] at this
      exact this
  · by_cases h : v i = 0
    · simp only [h, ite_true]
      exact hu₀
    · simp only [h, ite_false]
      exact h

/-- **[HM16, §7] for `q ≥ 5`** (review §A.6): if every element of `G` is a tensor `B ⊗ C` on
`Fin k → W` (`1 < k`, `1 < dim W`), the diagonal `N_W ≤ G` is irreducible on `W`, and `G` is
solvable, irreducible and contains the scalars, then `G` has a base of size two. -/
theorem exists_isBaseLin_two_of_tensor (ih : BaseTwoBelow (finrank F (Fin k → W)))
    (hp : 5 ≤ ringChar F) {NW : Subgroup (W ≃ₗ[F] W)} (hirrW : IsIrreducibleLin NW)
    (hk : 2 ≤ k) (hW : 2 ≤ finrank F W) {G : Subgroup ((Fin k → W) ≃ₗ[F] (Fin k → W))}
    (hG : Group.IsSolvable G) (hZ : scalarSubgroup F (Fin k → W) ≤ G)
    (hNG : NW.map (diagHom k) ≤ G) (hirrG : IsIrreducibleLin G)
    (hdec : ∀ g ∈ G, ∃ B : W ≃ₗ[F] W, ∃ C : Module.End F (Fin k → F),
      ∀ v, g v = tensorLin (B : Module.End F W) C v) :
    ∃ v : Fin 2 → (Fin k → W), IsBaseLin G v := by
  classical
  have : Nontrivial W := hirrW.1
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  -- every element of `G` is `B ⊗ C` with `C` invertible
  have hrange : ∀ g ∈ G, ∃ p, tensorHom p = g := by
    intro g hg
    obtain ⟨B, C, hBC⟩ := hdec g hg
    have hCinj : Function.Injective C := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      by_contra hy0
      have h1 : g (fun j => y j • B.symm w₀) = 0 := by
        rw [hBC, tensorLin_pure, LinearMap.mem_ker.mp hy]
        funext i
        simp
      rw [g.map_eq_zero_iff] at h1
      obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
        by_contra h
        push Not at h
        exact hy0 (funext h)
      have := congrFun h1 j
      rcases smul_eq_zero.mp this with h | h
      · exact hj h
      · exact hw₀ (by simpa using congrArg B h)
    refine ⟨(B, LinearEquiv.ofInjectiveEndo C hCinj), LinearEquiv.ext fun v => ?_⟩
    rw [tensorHom_apply, hBC v]
    rfl
  -- kernel elements of `tensorHom` are pairs of scalars
  have hker : ∀ p : (W ≃ₗ[F] W) × ((Fin k → F) ≃ₗ[F] (Fin k → F)), tensorHom p = 1 →
      p.1 ∈ scalarSubgroup F W ∧ p.2 ∈ scalarSubgroup F (Fin k → F) := by
    intro p hp1
    have hpure : ∀ (x : W) (y : Fin k → F) i, p.2 y i • p.1 x = y i • x := fun x y i => by
      have := congrFun (LinearEquiv.congr_fun hp1 (fun j => y j • x)) i
      rw [tensorHom_apply, tensorLin_pure] at this
      exact this
    obtain ⟨j₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hy₀ : (Pi.single j₀ 1 : Fin k → F) ≠ 0 := fun h => by
      simpa using congrFun h j₀
    obtain ⟨β, hβ⟩ : ∃ β : F, (p.1 : Module.End F W) = β • 1 := by
      refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun x hli => ?_
      have hx : x ≠ 0 := by simpa using hli.ne_zero 0
      obtain ⟨⟨c, hc⟩, -⟩ := exists_smul_of_tensor_eq hx hy₀ (hpure x _)
      rw [LinearIndependent.pair_iff] at hli
      have := hli c (-1) (by rw [hc]; module)
      exact one_ne_zero (neg_eq_zero.mp this.2)
    have hβ' : ∀ w, p.1 w = β • w := fun w => by
      simpa using LinearMap.congr_fun hβ w
    have hβ0 : β ≠ 0 := by
      rintro rfl
      have := hβ' w₀
      rw [zero_smul, p.1.map_eq_zero_iff] at this
      exact hw₀ this
    refine ⟨⟨β, hβ'⟩, β⁻¹, fun y => funext fun i => ?_⟩
    have h1 := hpure w₀ y i
    rw [hβ', smul_smul] at h1
    have h2 : (p.2 y i * β - y i) • w₀ = 0 := by rw [sub_smul, h1, sub_self]
    have h3 := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hw₀)
    change p.2 y i = β⁻¹ * y i
    calc p.2 y i = p.2 y i * β * β⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
      _ = β⁻¹ * y i := by rw [h3, mul_comm]
  -- `P = {(B, C) | B ⊗ C ∈ G}` is solvable
  let P : Subgroup ((W ≃ₗ[F] W) × ((Fin k → F) ≃ₗ[F] (Fin k → F))) := G.comap tensorHom
  let φ : P →* G := (tensorHom.comp P.subtype).codRestrict G fun p => p.2
  have hKs : Group.IsSolvable φ.ker := by
    refine Group.isSolvable_of_comm fun a b => ?_
    have ha := hker _ (congrArg Subtype.val a.2 : _)
    have hb := hker _ (congrArg Subtype.val b.2 : _)
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact (commute_of_mem_scalarSubgroup ha.1 _).eq.symm
    · exact (commute_of_mem_scalarSubgroup ha.2 _).eq.symm
  have hPs : Group.IsSolvable P :=
    Group.isSolvable_of_ker_le_range φ.ker.subtype φ (by rw [Subgroup.range_subtype])
  -- `G₁` and `G₂`
  let G₁ : Subgroup (W ≃ₗ[F] W) := ((MonoidHom.fst _ _).comp P.subtype).range
  let G₂ : Subgroup ((Fin k → F) ≃ₗ[F] (Fin k → F)) := ((MonoidHom.snd _ _).comp P.subtype).range
  have hG₁s : Group.IsSolvable G₁ :=
    Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)
  have hG₂s : Group.IsSolvable G₂ :=
    Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)
  have hmemP : ∀ p, tensorHom p ∈ G → p ∈ P := fun _ h => h
  have hZ₁ : scalarSubgroup F W ≤ G₁ := by
    rintro s ⟨c, hc⟩
    refine ⟨⟨(s, 1), hmemP _ (hZ ⟨c, fun v => funext fun i => ?_⟩)⟩, rfl⟩
    rw [tensorHom_apply, LinearEquiv.coe_toLinearMap_one, ← Module.End.one_eq_id,
      tensorLin_one_right, Pi.smul_apply]
    exact hc (v i)
  have hZ₂ : scalarSubgroup F (Fin k → F) ≤ G₂ := by
    rintro s ⟨c, hc⟩
    refine ⟨⟨(1, s), hmemP _ (hZ ⟨c, fun v => ?_⟩)⟩, rfl⟩
    have hs : (s : Module.End F (Fin k → F)) = c • 1 :=
      LinearMap.ext fun y => by simpa using hc y
    rw [tensorHom_apply, hs, LinearEquiv.coe_toLinearMap_one, ← Module.End.one_eq_id,
      ← one_smul F (1 : Module.End F W), tensorLin_smul_smul, mul_one]
  have hirr₁ : IsIrreducibleLin G₁ := by
    refine hirrW.mono fun a ha => ⟨⟨(a, 1), hmemP _ (hNG ?_)⟩, rfl⟩
    have : tensorHom (a, 1) = diagHom k a := LinearEquiv.ext fun v => funext fun i => by
      rw [tensorHom_apply, LinearEquiv.coe_toLinearMap_one, ← Module.End.one_eq_id,
        tensorLin_one_right, diagHom_apply]
      rfl
    rw [this]
    exact Subgroup.mem_map_of_mem _ ha
  have hirr₂ : IsIrreducibleLin G₂ := by
    have : Nontrivial (Fin k → F) := by
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      infer_instance
    refine ⟨this, fun U hU => ?_⟩
    let X : Submodule F (Fin k → W) :=
      { carrier := {v | ∀ ψ : Module.Dual F W, (fun i => ψ (v i)) ∈ U}
        add_mem' := fun {a b} ha hb ψ => by
          have := U.add_mem (ha ψ) (hb ψ)
          convert this using 1
          funext i
          simp
        zero_mem' := fun ψ => by
          convert U.zero_mem using 1
          funext i
          simp
        smul_mem' := fun c v hv ψ => by
          have := U.smul_mem c (hv ψ)
          convert this using 1
          funext i
          simp }
    have hXinv : IsInvariantLin G X := by
      intro g hg v hv ψ
      obtain ⟨p, rfl⟩ := hrange g hg
      have hp2 : p.2 ∈ G₂ := ⟨⟨p, hmemP _ hg⟩, rfl⟩
      have := hU _ hp2 _ (hv (ψ ∘ₗ (p.1 : Module.End F W)))
      convert this using 1
      funext i
      rw [tensorHom_apply, tensorLin_apply, map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      change _ = (p.2 : Module.End F (Fin k → F)) (fun i => ψ (p.1 (v i))) i
      rw [← LinearMap.toMatrix'_mulVec]
      rfl
    obtain ⟨ψ₀, hψ₀⟩ := Module.Projective.exists_dual_eq_one F hw₀
    rcases hirrG.2 X hXinv with h0 | htop
    · left
      refine eq_bot_iff.mpr fun u hu => ?_
      have hv : (fun i => u i • w₀) ∈ X := fun ψ => by
        have := U.smul_mem (ψ w₀) hu
        convert this using 1
        funext i
        simp [mul_comm]
      rw [h0, Submodule.mem_bot] at hv
      refine (Submodule.mem_bot F).mpr (funext fun i => ?_)
      have := congrFun hv i
      simpa [hw₀] using this
    · right
      refine eq_top_iff.mpr fun y _ => ?_
      have hv : (fun i => y i • w₀) ∈ X := htop ▸ Submodule.mem_top
      have := hv ψ₀
      simpa [hψ₀] using this
  -- dimensions
  have hdimV : finrank F (Fin k → W) = k * finrank F W := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hlt₁ : finrank F W < finrank F (Fin k → W) := by rw [hdimV]; nlinarith
  have hlt₂ : finrank F (Fin k → F) < finrank F (Fin k → W) := by
    rw [hdimV, Module.finrank_fin_fun]; nlinarith
  -- strong bases of `G₁` and `G₂`
  obtain ⟨b₁, hb₁⟩ := ih F hp W hlt₁ G₁ hG₁s hirr₁.isCompletelyReducibleLin
  obtain ⟨x', hx'⟩ := exists_isStrongBaseLin_of_isBaseLin hp hG₁s hZ₁ hb₁
  obtain ⟨x, hx, hx0⟩ := exists_isStrongBaseLin_ne_zero hx'
  have : Nontrivial (Fin k → F) := hirr₂.1
  obtain ⟨b₂, hb₂⟩ := ih F hp (Fin k → F) hlt₂ G₂ hG₂s hirr₂.isCompletelyReducibleLin
  obtain ⟨y', hy'⟩ := exists_isStrongBaseLin_of_isBaseLin hp hG₂s hZ₂ hb₂
  obtain ⟨y, hy, hy0⟩ := exists_isStrongBaseLin_ne_zero hy'
  -- the base `x₁ ⊗ y₁, x₂ ⊗ y₂`
  refine ⟨fun a i => y a i • x a, fun g hg hfix => ?_⟩
  obtain ⟨p, rfl⟩ := hrange g hg
  have hpP : p ∈ P := hg
  have hlines : ∀ a, (∃ c : F, p.1 (x a) = c • x a) ∧ ∃ d : F, p.2 (y a) = d • y a := by
    intro a
    have := hfix a
    rw [tensorHom_apply, tensorLin_pure] at this
    exact exists_smul_of_tensor_eq (hx0 a) (hy0 a) fun i => congrFun this i
  obtain ⟨β, hβ⟩ := hx p.1 ⟨⟨p, hpP⟩, rfl⟩ fun a => (hlines a).1
  obtain ⟨γ, hγ⟩ := hy p.2 ⟨⟨p, hpP⟩, rfl⟩ fun a => (hlines a).2
  have hB : (p.1 : Module.End F W) = β • 1 := LinearMap.ext fun w => by simpa using hβ w
  have hC : (p.2 : Module.End F (Fin k → F)) = γ • 1 :=
    LinearMap.ext fun y => by simpa using hγ y
  have hscal : ∀ v, tensorHom p v = (γ * β) • v := fun v => by
    rw [tensorHom_apply, hB, hC, tensorLin_smul_smul]
  have h1 : γ * β = 1 := by
    have := hfix 0
    rw [hscal] at this
    have h2 : (γ * β - 1) • (fun i => y 0 i • x 0) = 0 := by rw [sub_smul, this, one_smul, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      obtain ⟨i, hi⟩ : ∃ i, y 0 i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hy0 0 (funext hall)
      have := congrFun h i
      exact hi ((smul_eq_zero.mp this).resolve_right (hx0 0))
  refine LinearEquiv.ext fun v => ?_
  rw [hscal, h1, one_smul]
  rfl

end TensorBase

end ShortestVectorLIP.HM16
