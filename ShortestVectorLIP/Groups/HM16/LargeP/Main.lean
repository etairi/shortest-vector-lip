import ShortestVectorLIP.Groups.HM16.LargeP.Tensor
import ShortestVectorLIP.Groups.HM16.LargeP.Imprimitive
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Interface

/-!
# [HM16, Theorem 1.1] for solvable groups and `p ≥ 5` (M5, WS5)

The assembly of the `p ≥ 5` clause (review `docs/notes/M5-WS5-review.md`, §A.0):

* `exists_isBaseLin_two_of_tensorCase`: the glue from a primitive group to the tensor model
  `Fin k → W` of `Tensor.lean` (decomposition of `V` under `N` into copies of `W`, `End_N W = 𝔽`
  from the scalar centre of the commutant via little Wedderburn, the twist `B` from
  homogeneity);
* `exists_isBaseLin_two_of_primitive`: [HM16, §§6–8] for a primitive group containing the
  scalars: with `N` minimal among normal subgroups properly containing `Z`, the centre `T` of
  `End_{𝔽N}(V)` is a field; `T ≠ 𝔽` is the field reduction, `End_{𝔽N}(V) ≠ 𝔽 = T` the tensor
  case, and `End_{𝔽N}(V) = 𝔽` the symplectic case (`SymplecticBaseTwo`, WS5c);
* `baseTwoChar5_of`: (★) by strong induction on the dimension;
* `hm16LargeP_of`: `HM16LargeP` (strong bases of size two in `GL(n, p)`, `p ≥ 5`), via
  [HM16, Corollary 3.3] for `G Z`.

The interfaces taken as hypotheses: `SeressDistinguishing5` ([Ser96, Theorem 1.2], WS4) and
`SymplecticBaseTwo` ([HP16, §5] with the repairs of review §B, WS5c).
-/

namespace ShortestVectorLIP.HM16

open Module

section TensorCase

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Finite F] in
/-- The block decomposition of an endomorphism of `Fin k → W`. -/
theorem apply_eq_sum_blocks {W : Type*} [AddCommGroup W] [Module F W] {k : ℕ}
    (f : Module.End F (Fin k → W)) (v : Fin k → W) (i : Fin k) :
    f v i = ∑ j, f (Pi.single j (v j)) i := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]

/-- **The tensor case** of [HM16, §7]: `G` primitive containing the scalars, `N` normal in `G`
and not scalar, the centre of `End_{𝔽N}(V)` scalar, but `End_{𝔽N}(V)` not scalar. -/
theorem exists_isBaseLin_two_of_tensorCase (ih : BaseTwoBelow (finrank F V))
    (hp : 5 ≤ ringChar F) {G N : Subgroup (V ≃ₗ[F] V)} (hG : Group.IsSolvable G)
    (hprim : IsPrimitiveLin G) (hZ : scalarSubgroup F V ≤ G) (hNG : N ≤ G)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) (hNZ : ¬ N ≤ scalarSubgroup F V)
    (hT : ∀ t ∈ commutantCentre N, ∃ c : F, t = c • 1)
    (hC : ∃ f, IsEquivariantEnd N f ∧ ∀ c : F, f ≠ c • 1) : ∃ v : Fin 2 → V, IsBaseLin G v := by
  classical
  have : Nontrivial V := hprim.1.1
  have hcrN := isCompletelyReducibleLin_of_normal hprim.1 hnorm
  have hg : ∀ g ∈ G, ∀ x ∈ N, g⁻¹ * x * g ∈ N := fun g hg x hx => by
    have := hnorm g⁻¹ (G.inv_mem hg) x hx
    rwa [inv_inv] at this
  obtain ⟨k, D, hD, hind, hsup⟩ := hcrN.exists_decomposition
  have hk0 : 0 < k := by
    by_contra h0
    have hk : k = 0 := by omega
    subst hk
    have : (⨆ i : Fin 0, D i) = ⊥ := iSup_of_empty _
    exact bot_ne_top (this.symm.trans hsup)
  set i₀ : Fin k := ⟨0, hk0⟩
  set W : Submodule F V := D i₀
  -- isomorphisms `D i₀ ≅ D i`, the identity for `i = i₀`
  have hiso : ∀ i, ∃ f : Module.End F V, IsEquivariantEnd N f ∧ W.map f = D i ∧
      (∀ u ∈ W, f u = 0 → u = 0) ∧ (i = i₀ → f = 1) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      exact ⟨1, fun _ _ _ => rfl, Submodule.map_id _, fun _ _ h => h, fun _ => rfl⟩
    · obtain ⟨f, hf, hfmap, hfinj⟩ := isNIso_of_isPrimitiveLin hprim hnorm (hD i₀) (hD i)
      exact ⟨f, hf, hfmap, hfinj, fun h => absurd h hi⟩
  choose f hf hfmap hfinj hf1 using hiso
  have hfmem : ∀ i, ∀ w : W, f i w ∈ D i := fun i w => hfmap i ▸ Submodule.mem_map_of_mem w.2
  -- the model `e : (Fin k → W) ≃ V`, `e v = Σ f_i (v i)`
  let el : (Fin k → W) →ₗ[F] V := ∑ i, f i ∘ₗ W.subtype ∘ₗ LinearMap.proj i
  have hel : ∀ v, el v = ∑ i, f i (v i) := fun v => by
    simp only [el, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply]
  have hel_single : ∀ i (w : W), el (Pi.single i w) = f i w := fun i w => by
    rw [hel, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
      (by simp), Pi.single_eq_same]
  have hbij : Function.Bijective el := by
    refine ⟨fun v v' hvv' => ?_, fun x => ?_⟩
    · have h := (iSupIndep_iff_finsetSum_eq_imp_eq D).mp hind Finset.univ
        (fun i => f i (v i)) (fun i => f i (v' i)) (fun i _ => ⟨hfmem i _, hfmem i _⟩)
        (by rw [← hel, ← hel, hvv'])
      funext i
      have := h i (Finset.mem_univ i)
      have h0 : f i ((v i : V) - v' i) = 0 := by rw [map_sub, this, sub_self]
      exact Subtype.ext (sub_eq_zero.mp (hfinj i _ (W.sub_mem (v i).2 (v' i).2) h0))
    · have hx : x ∈ LinearMap.range el := by
        have hle : (⨆ i, D i) ≤ LinearMap.range el := iSup_le fun i => by
          rw [← hfmap i]
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨Pi.single i ⟨w, hw⟩, hel_single i ⟨w, hw⟩⟩
        rw [hsup] at hle
        exact hle Submodule.mem_top
      exact hx
  let e : (Fin k → W) ≃ₗ[F] V := LinearEquiv.ofBijective el hbij
  have he : ∀ v, e v = ∑ i, f i (v i) := hel
  -- the group `N_W` on `W` and the diagonal action
  have hWinv : IsInvariantLin N W := (hD i₀).1
  set NW := restrictGroup N W hWinv
  have hdiag : ∀ x (hx : x ∈ N) v,
      x (e v) = e (diagHom k (restrictHom N W hWinv ⟨x, hx⟩) v) := by
    intro x hx v
    rw [he, he, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diagHom_apply, restrictHom_apply, hf i x hx]
  let c : (V ≃ₗ[F] V) ≃* ((Fin k → W) ≃ₗ[F] (Fin k → W)) := conjEquiv e.symm
  have hc : ∀ g v, c g v = e.symm (g (e v)) := fun _ _ => rfl
  have hcN : ∀ x (hx : x ∈ N), c x = diagHom k (restrictHom N W hWinv ⟨x, hx⟩) :=
    fun x hx => LinearEquiv.ext fun v => by rw [hc, hdiag x hx, LinearEquiv.symm_apply_apply]
  -- `End_{N_W}(W)` is a field
  have hcomm_end : ∀ d₁ ∈ commutant NW, ∀ d₂ ∈ commutant NW, d₁ * d₂ = d₂ * d₁ := by
    have hirrW := (hD i₀).isIrreducibleLin_restrictGroup
    have : Nontrivial (commutant NW) := ⟨⟨0, 1, fun h => by
      have h1 := congrArg (fun t : commutant NW => (t : Module.End F W)) h
      simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one] at h1
      have : Nontrivial W := hirrW.1
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      exact hw (by simpa using (LinearMap.congr_fun h1 w).symm)⟩⟩
    have : NoZeroDivisors (commutant NW) := ⟨fun {a b} hab => by
      by_cases hb : b = 0
      · exact Or.inr hb
      left
      have hker : LinearMap.ker (b : Module.End F W) = ⊥ := by
        rcases hirrW.2 _ (b.2.isInvariantLin_ker) with h | h
        · exact h
        · exfalso
          apply hb
          refine Subtype.ext (LinearMap.ext fun w => ?_)
          have : w ∈ LinearMap.ker (b : Module.End F W) := h ▸ Submodule.mem_top
          exact this
      have hsurj : Function.Surjective (b : Module.End F W) :=
        LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hker)
      refine Subtype.ext (LinearMap.ext fun w => ?_)
      obtain ⟨u, rfl⟩ := hsurj w
      have := LinearMap.congr_fun (congrArg Subtype.val hab) u
      simpa only [Subalgebra.coe_mul, mul_apply_eq_comp, ZeroMemClass.coe_zero,
        LinearMap.zero_apply] using this⟩
    have : IsDomain (commutant NW) := NoZeroDivisors.to_isDomain (commutant NW)
    have : Finite (commutant NW) := Module.finite_of_finite F
    have hfield := Finite.isDomain_to_isField (commutant NW)
    intro d₁ hd₁ d₂ hd₂
    exact congrArg Subtype.val (hfield.mul_comm ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩)
  -- blocks of `e⁻¹ f e` for `N`-equivariant `f` lie in `End_{N_W}(W)`
  have hblock : ∀ φ : Module.End F V, IsEquivariantEnd N φ → ∀ i j,
      (LinearMap.proj i ∘ₗ ((e.symm : V →ₗ[F] (Fin k → W)) ∘ₗ φ ∘ₗ (e : (Fin k → W) →ₗ[F] V)) ∘ₗ
        LinearMap.single F (fun _ => W) j) ∈ commutant NW := by
    rintro φ hφ i j _ ⟨⟨x, hx⟩, rfl⟩ w
    have h1 : e (Pi.single j ((restrictHom N W hWinv ⟨x, hx⟩) w)) = x (e (Pi.single j w)) := by
      rw [hdiag x hx, diagHom_single]
    have h2 : e.symm (x (φ (e (Pi.single j w)))) = diagHom k (restrictHom N W hWinv ⟨x, hx⟩)
        (e.symm (φ (e (Pi.single j w)))) := by
      rw [← LinearEquiv.apply_symm_apply e (φ (e (Pi.single j w))), hdiag x hx,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    change e.symm (φ (e (Pi.single j (restrictHom N W hWinv ⟨x, hx⟩ w)))) i =
      restrictHom N W hWinv ⟨x, hx⟩ (e.symm (φ (e (Pi.single j w))) i)
    rw [h1, hφ x hx, h2, diagHom_apply]
  -- `End_{N_W}(W) = 𝔽`
  have hEnd : ∀ d : Module.End F W, (∀ a ∈ NW, ∀ w, d (a w) = a (d w)) →
      ∃ γ : F, ∀ w, d w = γ • w := by
    intro d hd
    let dV : Module.End F V := (e : (Fin k → W) →ₗ[F] V) ∘ₗ
      (LinearMap.pi fun i => d ∘ₗ LinearMap.proj i) ∘ₗ (e.symm : V →ₗ[F] (Fin k → W))
    have hdV : ∀ v, dV v = e (fun i => d (e.symm v i)) := fun _ => rfl
    have hdVT : dV ∈ commutantCentre N := by
      refine ⟨fun x hx v => ?_, fun φ hφ => LinearMap.ext fun v => ?_⟩
      · rw [hdV, hdV, ← LinearEquiv.apply_symm_apply e v, hdiag x hx,
          LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hdiag x hx]
        congr 1
        funext i
        rw [diagHom_apply, diagHom_apply]
        exact hd _ ⟨_, rfl⟩ _
      · simp only [mul_apply_eq_comp]
        set ψ : Module.End F (Fin k → W) := (e.symm : V →ₗ[F] (Fin k → W)) ∘ₗ φ ∘ₗ
          (e : (Fin k → W) →ₗ[F] V) with hψdef
        have hψ : ∀ y, e.symm (φ (e y)) = ψ y := fun _ => rfl
        set u := e.symm v
        have hv : v = e u := (e.apply_symm_apply v).symm
        rw [hdV, hdV, hv, LinearEquiv.symm_apply_apply]
        apply e.symm.injective
        rw [LinearEquiv.symm_apply_apply]
        funext i
        rw [hψ, hψ, apply_eq_sum_blocks ψ u i, apply_eq_sum_blocks ψ _ i, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (LinearMap.congr_fun (hcomm_end _ (hblock φ hφ i j) d hd) (u j)).symm
    obtain ⟨γ, hγ⟩ := hT dV hdVT
    refine ⟨γ, fun w => ?_⟩
    have := congrFun (congrArg e.symm (LinearMap.congr_fun hγ (e (Pi.single i₀ w)))) i₀
    rw [hdV, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
    simpa using this
  -- `k ≥ 2`
  have hk : 2 ≤ k := by
    by_contra hk1
    have hk' : k = 1 := by omega
    obtain ⟨φ, hφ, hφne⟩ := hC
    obtain ⟨γ, hγ⟩ := hEnd _ (hblock φ hφ i₀ i₀)
    have hall : ∀ j : Fin k, j = i₀ := fun j => Fin.ext (by have := j.2; omega)
    refine hφne γ (LinearMap.ext fun x => e.symm.injective (funext fun i => ?_))
    rw [hall i, LinearMap.smul_apply, one_apply_eq_self, map_smul, Pi.smul_apply]
    have hx := (e.apply_symm_apply x).symm
    conv_lhs => rw [hx]
    have := apply_eq_sum_blocks ((e.symm : V →ₗ[F] (Fin k → W)) ∘ₗ φ ∘ₗ
      (e : (Fin k → W) →ₗ[F] V)) (e.symm x) i₀
    rw [Finset.sum_eq_single i₀ (fun j _ hj => absurd (hall j) hj) (by simp)] at this
    exact this.trans (hγ (e.symm x i₀))
  -- `dim W ≥ 2`
  have hW : 2 ≤ finrank F W := by
    by_contra hW1
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (hD i₀).2.1
    have h1 : finrank F W = 1 := by have := Module.finrank_pos (R := F) (M := W); omega
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    refine hNZ fun x hx => ?_
    obtain ⟨γ, hγ⟩ := (finrank_eq_one_iff_of_ne_zero' w₀ hw₀).mp h1
      ((restrictHom N W hWinv ⟨x, hx⟩) w₀)
    have hscal : ∀ w : W, restrictHom N W hWinv ⟨x, hx⟩ w = γ • w := fun w => by
      obtain ⟨δ, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' w₀ hw₀).mp h1 w
      rw [map_smul, ← hγ, smul_comm]
    refine ⟨γ, fun v => ?_⟩
    rw [← LinearEquiv.apply_symm_apply e v, hdiag x hx, ← map_smul]
    congr 1
    funext i
    rw [diagHom_apply, hscal, Pi.smul_apply]
  -- the transported group `G'`
  set G' : Subgroup ((Fin k → W) ≃ₗ[F] (Fin k → W)) := G.map c.toMonoidHom
  have hmemG' : ∀ g ∈ G, c g ∈ G' := fun g hg => Subgroup.mem_map_of_mem _ hg
  have hG' : Group.IsSolvable G' := by
    have := hG
    rw [show G' = (c.toMonoidHom.comp G.subtype).range by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]]
    exact Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)
  have hZ' : scalarSubgroup F (Fin k → W) ≤ G' := by
    rintro s ⟨γ, hγ⟩
    have hs : c.symm s ∈ G := hZ ⟨γ, fun x => by
      change e (s (e.symm x)) = γ • x
      rw [hγ, map_smul, LinearEquiv.apply_symm_apply]⟩
    have := hmemG' _ hs
    rwa [MulEquiv.apply_symm_apply] at this
  have hNG' : NW.map (diagHom k) ≤ G' := by
    rintro _ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    rw [← hcN x hx]
    exact hmemG' x (hNG hx)
  have hirrG' : IsIrreducibleLin G' := by
    have : Nonempty (Fin k) := ⟨i₀⟩
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (hD i₀).2.1
    refine ⟨inferInstance, fun U' hU' => ?_⟩
    have hU : IsInvariantLin G (U'.map (e : (Fin k → W) →ₗ[F] V)) := by
      rintro g hg _ ⟨u, hu, rfl⟩
      refine ⟨c g u, hU' _ (hmemG' g hg) u hu, ?_⟩
      change e (e.symm (g (e u))) = g (e u)
      rw [LinearEquiv.apply_symm_apply]
    have hinj := Submodule.map_injective_of_injective e.injective
    rcases hprim.1.2 _ hU with h | h
    · exact Or.inl (hinj (h.trans (Submodule.map_bot _).symm))
    · refine Or.inr (hinj (h.trans ?_))
      rw [Submodule.map_top, LinearEquiv.range]
  -- every element of `G'` is a tensor
  have hdec : ∀ g' ∈ G', ∃ B : W ≃ₗ[F] W, ∃ C : Module.End F (Fin k → F),
      ∀ v, g' v = tensorLin (B : Module.End F W) C v := by
    rintro _ ⟨g, hgG, rfl⟩
    -- the twist `B` from `g W ≅ W`
    have hgW := (hD i₀).map_of_conj_mem (hg g hgG) (hnorm g hgG)
    obtain ⟨φ, hφ, hφmap, hφinj⟩ := isNIso_of_isPrimitiveLin hprim hnorm hgW (hD i₀)
    have hφmem : ∀ w : W, φ (g w) ∈ W := fun w => by
      have : φ (g w) ∈ (W.map (g : Module.End F V)).map φ :=
        Submodule.mem_map_of_mem (Submodule.mem_map_of_mem w.2)
      rwa [hφmap] at this
    let Bl : Module.End F W :=
      { toFun := fun w => ⟨φ (g w), hφmem w⟩
        map_add' := fun a b => Subtype.ext (by simp)
        map_smul' := fun a b => Subtype.ext (by simp) }
    have hBinj : Function.Injective Bl := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have h0 : φ (g w) = 0 := congrArg Subtype.val hw
      have := hφinj _ ⟨w, w.2, rfl⟩ h0
      rw [LinearEquiv.coe_coe, g.map_eq_zero_iff] at this
      exact Subtype.ext this
    let B : W ≃ₗ[F] W := LinearEquiv.ofInjectiveEndo Bl hBinj
    refine ⟨B, exists_tensorLin_of_twist (g := c g) (B := B) hEnd fun a ha => ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := ha
    refine ⟨restrictHom N W hWinv ⟨g⁻¹ * x * g, hg g hgG x hx⟩, ⟨_, rfl⟩, fun v => ?_,
      fun w => Subtype.ext ?_⟩
    · rw [← hcN, ← hcN]
      change (c g * c (g⁻¹ * x * g)) v = (c x * c g) v
      rw [← map_mul, ← map_mul]
      congr 2
      group
    · change φ (g (g.symm (x (g w)))) = x (φ (g w))
      rw [LinearEquiv.apply_symm_apply, hφ x hx]
  obtain ⟨v', hv'⟩ := exists_isBaseLin_two_of_tensor (ih.mono (by rw [LinearEquiv.finrank_eq e]))
    hp ((hD i₀).isIrreducibleLin_restrictGroup) hk hW hG' hZ' hNG' hirrG' hdec
  refine ⟨fun a => e (v' a), fun g hg hfix => ?_⟩
  have h1 := hv' _ (hmemG' g hg) fun a => by
    rw [hc, hfix a, LinearEquiv.symm_apply_apply]
  have : g = c.symm (c g) := (c.symm_apply_apply g).symm
  rw [this, h1, map_one]

end TensorCase

section Assembly

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **[HM16, §§6–8] for `q ≥ 5`**: a solvable primitive group containing the scalars, in dimension
`≥ 2`, has a base of size two. `N` is minimal among the normal subgroups properly containing `Z`;
`T` is the centre of `End_{𝔽N}(V)`. -/
theorem exists_isBaseLin_two_of_primitive (hSymp : SymplecticBaseTwo)
    (ih : BaseTwoBelow (finrank F V)) (hp : 5 ≤ ringChar F) {G : Subgroup (V ≃ₗ[F] V)}
    (hG : Group.IsSolvable G) (hprim : IsPrimitiveLin G) (hZ : scalarSubgroup F V ≤ G)
    (hn : 2 ≤ finrank F V) : ∃ v : Fin 2 → V, IsBaseLin G v := by
  classical
  have : Nontrivial V := hprim.1.1
  -- `G ≠ Z`
  have hGZ : G ≠ scalarSubgroup F V := by
    intro hGZ
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hinv : IsInvariantLin G (Submodule.span F {v}) := by
      rw [hGZ]
      exact isInvariantLin_scalarSubgroup _
    rcases hprim.1.2 _ hinv with h | h
    · exact hv (Submodule.span_singleton_eq_bot.mp h)
    · have h1 : finrank F (Submodule.span F {v}) = 1 := finrank_span_singleton hv
      rw [h, finrank_top] at h1
      omega
  -- `N` minimal among the normal subgroups properly containing `Z`
  obtain ⟨N, ⟨hZN, hNG, hnorm, hNZ⟩, hmin⟩ :=
    (measure fun M : Subgroup (V ≃ₗ[F] V) => Nat.card M).wf.has_min
      {M | scalarSubgroup F V ≤ M ∧ M ≤ G ∧ (∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M) ∧
        M ≠ scalarSubgroup F V}
      ⟨G, hZ, le_rfl, fun g hg x hx => G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg), hGZ⟩
  have hNnZ : ¬ N ≤ scalarSubgroup F V := fun h => hNZ (le_antisymm h hZN)
  have hminN : ∀ M : Subgroup (V ≃ₗ[F] V), scalarSubgroup F V ≤ M → M ≤ N →
      (∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M) → M = scalarSubgroup F V ∨ M = N := by
    intro M hZM hMN hMnorm
    by_contra h
    push Not at h
    refine hmin M ⟨hZM, hMN.trans hNG, hMnorm, h.1⟩ ?_
    exact lt_of_le_of_ne (Subgroup.card_le_of_le hMN)
      fun hc => h.2 (Subgroup.eq_of_le_of_card_ge hMN hc.ge)
  have hg : ∀ g ∈ G, ∀ x ∈ N, g⁻¹ * x * g ∈ N := fun g hgG x hx => by
    have := hnorm g⁻¹ (G.inv_mem hgG) x hx
    rwa [inv_inv] at this
  have hTfield := isField_commutantCentre hprim hnorm
  have hGT : ∀ g ∈ G, ∀ t ∈ commutantCentre N, conjEnd g t ∈ commutantCentre N :=
    fun g hgG t ht => conjEnd_mem_commutantCentre (hg g hgG) (hnorm g hgG) ht
  -- `T ≠ 𝔽`: the field reduction
  by_cases hTF : ∃ t ∈ commutantCentre N, ∀ c : F, t ≠ c • 1
  · exact exists_isBaseLin_two_of_field ih hp hG hprim.1 _ hTfield hTF hGT
  push Not at hTF
  -- `End_{𝔽N}(V) ≠ 𝔽 = T`: the tensor case
  by_cases hCF : ∃ f, IsEquivariantEnd N f ∧ ∀ c : F, f ≠ c • 1
  · exact exists_isBaseLin_two_of_tensorCase ih hp hG hprim hZ hNG hnorm hNnZ hTF hCF
  push Not at hCF
  -- `End_{𝔽N}(V) = 𝔽`: the symplectic case
  have hcrN := isCompletelyReducibleLin_of_normal hprim.1 hnorm
  have hirrN : IsIrreducibleLin N := by
    refine ⟨inferInstance, fun W hW => ?_⟩
    obtain ⟨W', hW', hc⟩ := hcrN W hW
    obtain ⟨γ, hγ⟩ := hCF _ (isEquivariantEnd_projection hW hW' hc)
    by_cases hW0 : W = ⊥
    · exact Or.inl hW0
    right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    have h1 : γ = 1 := by
      have := LinearMap.congr_fun hγ w
      rw [Submodule.projection_apply_of_mem_left hc hw, LinearMap.smul_apply,
        one_apply_eq_self] at this
      have h2 : (γ - 1) • w = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hw0)
    refine eq_top_iff.mpr fun v _ => ?_
    have := LinearMap.congr_fun hγ v
    rw [h1, one_smul, one_apply_eq_self] at this
    rw [← this]
    exact Submodule.projection_apply_mem hc v
  have : Fintype F := Fintype.ofFinite F
  exact hSymp F hp V G N hG hNG hZN hnorm hminN hirrN fun f hf => by
    obtain ⟨γ, hγ⟩ := hCF f hf
    exact ⟨γ, fun v => by simpa using LinearMap.congr_fun hγ v⟩

/-- **The induction step of (★)**: under (★) in smaller dimension, a solvable completely reducible
group has a base of size two ([HM16, §§4–8]). -/
theorem exists_isBaseLin_two_step (h5 : SeressDistinguishing5) (hSymp : SymplecticBaseTwo)
    (ih : BaseTwoBelow (finrank F V)) (hp : 5 ≤ ringChar F) {G : Subgroup (V ≃ₗ[F] V)}
    (hG : Group.IsSolvable G) (hcr : IsCompletelyReducibleLin G) :
    ∃ v : Fin 2 → V, IsBaseLin G v := by
  set G' := G ⊔ scalarSubgroup F V
  have hG' : Group.IsSolvable G' := isSolvable_sup_scalarSubgroup (hG := hG)
  have hcr' : IsCompletelyReducibleLin G' :=
    isCompletelyReducibleLin_sup_scalarSubgroup_iff.mpr hcr
  suffices h : ∃ v : Fin 2 → V, IsBaseLin G' v by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv.mono le_sup_left⟩
  by_cases hirr : IsIrreducibleLin G'
  swap
  · exact exists_isBaseLin_two_of_not_isIrreducibleLin ih hp hG' hcr' hirr
  by_cases himp : ∃ (k : ℕ) (W : Fin k → Submodule F V), IsImprimitivitySystem G' W
  · obtain ⟨k, W, hW⟩ := himp
    exact exists_isBaseLin_two_of_imprimitive h5 ih hp hG' hirr hW
  push Not at himp
  have hprim : IsPrimitiveLin G' := ⟨hirr, himp⟩
  have : Nontrivial V := hirr.1
  by_cases hn : 2 ≤ finrank F V
  · exact exists_isBaseLin_two_of_primitive hSymp ih hp hG' hprim le_sup_right hn
  -- dimension one
  have h1 : finrank F V = 1 := by
    have := Module.finrank_pos (R := F) (M := V)
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨![v, v], fun g _ hfix => LinearEquiv.ext fun w => ?_⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp h1 w
  have hgv : g v = v := hfix 0
  rw [map_smul, hgv]
  rfl

end Assembly

/-- (★) below every dimension, by strong induction. -/
theorem baseTwoBelow_of (h5 : SeressDistinguishing5) (hSymp : SymplecticBaseTwo) (d : ℕ) :
    BaseTwoBelow d := by
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro F _ _ hp V _ _ _ hV G hG hcr
    exact exists_isBaseLin_two_step h5 hSymp (IH _ hV) hp hG hcr

/-- **(★)** ([HM16, Theorem 1.1] for solvable groups and `q ≥ 5`, base form; review §A.0), from
[Ser96, Theorem 1.2] and the symplectic case [HP16, §5]. -/
theorem baseTwoChar5_of (h5 : SeressDistinguishing5) (hSymp : SymplecticBaseTwo) :
    BaseTwoChar5 :=
  baseTwoChar5_of_forall_baseTwoBelow (baseTwoBelow_of h5 hSymp)

/-- **`HM16LargeP`**: for `p ≥ 5`, a solvable completely reducible subgroup of `GL(n, 𝔽_p)` has a
strong base of size two ([HM16, Theorem 1.1] for solvable groups, via [HM16, Corollary 3.3] for
`G Z`). -/
theorem hm16LargeP_of (h5 : SeressDistinguishing5) (hSymp : SymplecticBaseTwo) : HM16LargeP := by
  intro p hp hp5 n G hG hcr
  have : Fact p.Prime := ⟨hp⟩
  have hchar : 5 ≤ ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; exact hp5
  rw [isSolvable_mapGL_iff] at hG
  rw [isCompletelyReducibleGL_iff] at hcr
  set G' := mapGL G ⊔ scalarSubgroup (ZMod p) (Fin n → ZMod p)
  have hG' : Group.IsSolvable G' := isSolvable_sup_scalarSubgroup (hG := hG)
  have hcr' : IsCompletelyReducibleLin G' :=
    isCompletelyReducibleLin_sup_scalarSubgroup_iff.mpr hcr
  obtain ⟨v, hv⟩ := baseTwoChar5_of h5 hSymp (ZMod p) hchar (Fin n → ZMod p) G' hG' hcr'
  obtain ⟨w, hw⟩ := exists_isStrongBaseLin_of_isBaseLin hchar hG' le_sup_right hv
  exact ⟨w, (isStrongBaseGL_iff_isStrongBaseLin G w).mpr (hw.mono le_sup_left)⟩

end ShortestVectorLIP.HM16
