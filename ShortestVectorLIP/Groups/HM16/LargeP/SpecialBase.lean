import ShortestVectorLIP.Groups.HM16.Defs

/-!
# [HM16, Corollaries 3.2(1) and 3.3]: special bases and strong bases for `q ≥ 5` (M5, WS5)

For a linear group `Z ≤ G ≤ GL(V)` with a base of size two, [HM16, Corollary 3.2(1)(a)] finds a
base `x, y` such that every element of `G` fixing the line `⟨x⟩` and the plane `⟨x, y⟩` also
fixes the line `⟨y⟩` (a *special base*, `IsSpecialBase`), and [HM16, Corollary 3.3] turns it
into the strong base `x, x + y`. Case (b) of Corollary 3.2(1) arises only in characteristic `2`
and is not needed here (WS5 treats characteristic `≥ 5`).

The two-dimensional input, [HM16, Theorem 3.1(1)(a)], is the hypothesis `HasGoodBasis` for the
restriction of the plane stabilizer to a plane; it is proved for solvable groups in
characteristic `≥ 5` in `LargeP/GL2.lean`.

## Main results

* `IsSpecialBase.isStrongBaseLin`: [HM16, Corollary 3.3] (for a special base; linear
  independence of `x, y` is not needed).
* `exists_isSpecialBase`: [HM16, Corollary 3.2(1)] from `HasGoodBasis` in dimension `2`.

See `docs/notes/M5-WS5-review.md`, §A.2.

* [HM16] Z. Halasi, A. Maróti, *The minimal base size for a p-solvable linear group*,
  Proc. Amer. Math. Soc. 144 (2016), 3231–3242; arXiv:1310.5454v3.
-/

namespace ShortestVectorLIP.HM16

section SpecialBase

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}

/-- A **special base** ([HM16, Corollary 3.2(1)(a)]): `x, y` is a base for `G`, `x ≠ 0`, and every
element of `G` fixing the line `⟨x⟩` and mapping `y` into the plane `⟨x, y⟩` fixes the line
`⟨y⟩`. -/
def IsSpecialBase (G : Subgroup (V ≃ₗ[F] V)) (x y : V) : Prop :=
  IsBaseLin G ![x, y] ∧ x ≠ 0 ∧
    ∀ g ∈ G, (∃ c : F, g x = c • x) → g y ∈ Submodule.span F {x, y} → ∃ c : F, g y = c • y

/-- **[HM16, Theorem 3.1(1)(a)] as a property of `K ≤ GL(U)`**: vectors `x, y` spanning `U`, with
`x ≠ 0`, such that every element of `K` fixing the line `⟨x⟩` fixes the line `⟨y⟩`. -/
def HasGoodBasis {U : Type*} [AddCommGroup U] [Module F U] (K : Subgroup (U ≃ₗ[F] U)) : Prop :=
  ∃ x y : U, Submodule.span F {x, y} = ⊤ ∧ x ≠ 0 ∧
    ∀ g ∈ K, (∃ c : F, g x = c • x) → ∃ c : F, g y = c • y

/-- A nonzero vector is not mapped to a zero multiple of itself. -/
theorem specialBase_coeff_ne_zero {g : V ≃ₗ[F] V} {x : V} (hx : x ≠ 0) {c : F}
    (hc : g x = c • x) : c ≠ 0 := by
  rintro rfl
  rw [zero_smul] at hc
  exact hx (g.injective (hc.trans (map_zero g).symm))

/-- **[HM16, Corollary 3.3]**: if `G` contains the scalars and `x, y` is a special base, then
`x, x + y` is a strong base. -/
theorem IsSpecialBase.isStrongBaseLin {x y : V} (h : IsSpecialBase G x y)
    (hZ : scalarSubgroup F V ≤ G) : IsStrongBaseLin G ![x, x + y] := by
  obtain ⟨hb, hx, hs⟩ := h
  intro g hg hl
  obtain ⟨l, hl0⟩ := hl 0
  obtain ⟨m, hm⟩ := hl 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hl0 hm
  have hgy : g y = m • (x + y) - l • x := by
    rw [← hm, map_add, hl0]
    abel
  have hxs : x ∈ Submodule.span F {x, y} := Submodule.subset_span (by simp)
  have hys : y ∈ Submodule.span F {x, y} := Submodule.subset_span (by simp)
  obtain ⟨n, hn⟩ := hs g hg ⟨l, hl0⟩ (by
    rw [hgy]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hxs hys))
      (Submodule.smul_mem _ _ hxs))
  have key : (l - m) • x = (m - n) • y := by
    have h2 : n • y = m • (x + y) - l • x := hn.symm.trans hgy
    rw [sub_smul, sub_smul, smul_add] at *
    rw [h2]
    abel
  have hly : g y = l • y := by
    by_cases hmn : m = n
    · subst hmn
      rw [sub_self, zero_smul] at key
      have hlm : l - m = 0 := (smul_eq_zero.mp key).resolve_right hx
      rw [hn, sub_eq_zero.mp hlm]
    · have hy : y = ((m - n)⁻¹ * (l - m)) • x := by
        rw [mul_smul, key, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hmn), one_smul]
      rw [hy, map_smul, hl0, smul_comm]
  have hl0' : l ≠ 0 := specialBase_coeff_ne_zero hx hl0
  set s : V ≃ₗ[F] V := LinearEquiv.smulOfNeZero F V l⁻¹ (inv_ne_zero hl0') with hs_def
  have hs_apply : ∀ v, s v = l⁻¹ • v := fun v => rfl
  have hs_mem : s ∈ G := hZ ⟨l⁻¹, hs_apply⟩
  have h1 : s * g = 1 := by
    refine hb (s * g) (G.mul_mem hs_mem hg) fun i => ?_
    fin_cases i
    · change s (g x) = x
      rw [hl0, hs_apply, smul_smul, inv_mul_cancel₀ hl0', one_smul]
    · change s (g y) = y
      rw [hly, hs_apply, smul_smul, inv_mul_cancel₀ hl0', one_smul]
  refine ⟨l, fun v => ?_⟩
  have hv : s (g v) = v := by
    have := congrArg (fun f : V ≃ₗ[F] V => f v) h1
    simpa using this
  rw [hs_apply] at hv
  calc g v = l • (l⁻¹ • g v) := by rw [smul_smul, mul_inv_cancel₀ hl0', one_smul]
    _ = l • v := by rw [hv]

/-- A linear automorphism mapping a finite-dimensional subspace into itself lies in its
stabilizer. -/
theorem mem_submoduleStabilizer_of_forall_mem {W : Submodule F V} [FiniteDimensional F W]
    {g : V ≃ₗ[F] V} (h : ∀ w ∈ W, g w ∈ W) : g ∈ submoduleStabilizer W := by
  have hle : W.map (g : V →ₗ[F] V) ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  have heq : W.map (g : V →ₗ[F] V) = W :=
    Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq g W)
  intro v
  refine ⟨fun hv => ?_, h v⟩
  rw [← heq] at hv
  obtain ⟨w, hw, hgw⟩ := hv
  rwa [← g.injective hgw]

/-- Vectors fixed by `g` on a spanning set are fixed on the span. -/
theorem fixed_of_mem_span {g : V ≃ₗ[F] V} {s : Set V} (hs : ∀ v ∈ s, g v = v) {w : V}
    (hw : w ∈ Submodule.span F s) : g w = w := by
  have : Submodule.span F s ≤ fixedSpace g :=
    Submodule.span_le.mpr fun v hv => mem_fixedSpace.mpr (hs v hv)
  exact mem_fixedSpace.mp (this hw)

/-- Two vectors lie in the span of two linearly independent vectors (in dimension `≥ 2`). -/
theorem exists_linearIndependent_pair_of_two_le_finrank [FiniteDimensional F V]
    (hV : 2 ≤ Module.finrank F V) (v : Fin 2 → V) :
    ∃ x y : V, LinearIndependent F ![x, y] ∧ ∀ i, v i ∈ Submodule.span F {x, y} := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  by_cases hli : LinearIndependent F v
  · refine ⟨v 0, v 1, ?_, fun i => Submodule.subset_span ?_⟩
    · convert hli using 1
      ext i
      fin_cases i <;> rfl
    · fin_cases i <;> simp
  -- otherwise both entries lie on one line `⟨x⟩` with `x ≠ 0`
  have hline : ∃ x : V, x ≠ 0 ∧ ∀ i, v i ∈ Submodule.span F {x} := by
    rw [linearIndependent_fin2] at hli
    push Not at hli
    by_cases h1 : v 1 = 0
    · by_cases h0 : v 0 = 0
      · obtain ⟨x, hx⟩ := exists_ne (0 : V)
        refine ⟨x, hx, fun i => ?_⟩
        fin_cases i
        · simp [h0]
        · simp [h1]
      · refine ⟨v 0, h0, fun i => ?_⟩
        fin_cases i
        · exact Submodule.mem_span_singleton_self _
        · simp [h1]
    · obtain ⟨a, ha⟩ := hli h1
      refine ⟨v 1, h1, fun i => ?_⟩
      fin_cases i
      · exact Submodule.mem_span_singleton.mpr ⟨a, ha⟩
      · exact Submodule.mem_span_singleton_self _
  obtain ⟨x, hx, hvx⟩ := hline
  have hne : Submodule.span F {x} ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank F (Submodule.span F {x}) = 1 := finrank_span_singleton hx
    rw [htop, finrank_top] at h1
    omega
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Submodule.span F {x} := by
    by_contra hall
    push Not at hall
    exact hne (Submodule.eq_top_iff'.mpr hall)
  refine ⟨x, y, ?_, fun i => ?_⟩
  · rw [linearIndependent_fin2]
    refine ⟨fun h0 => hy ?_, fun a ha => hy ?_⟩
    · have hy0 : y = 0 := h0
      rw [hy0]
      exact Submodule.zero_mem _
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at ha
    rw [Submodule.mem_span_singleton]
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha
      exact absurd ha.symm hx
    · exact ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
  · exact Submodule.span_mono (by simp) (hvx i)

/-- **[HM16, Corollary 3.2(1)]**: if `G` is solvable and has a base of size two, and the image of
every plane stabilizer acting on its plane has a good basis ([HM16, Theorem 3.1(1)(a)]), then
`G` has a special base. -/
theorem exists_isSpecialBase [FiniteDimensional F V] [Nontrivial V]
    (hGL2 : ∀ W : Submodule F V, Module.finrank F W = 2 → ∀ K : Subgroup (W ≃ₗ[F] W),
      Group.IsSolvable K → HasGoodBasis K)
    (hG : Group.IsSolvable G) {v : Fin 2 → V} (hb : IsBaseLin G v) :
    ∃ x y : V, IsSpecialBase G x y := by
  rcases Nat.lt_or_ge (Module.finrank F V) 2 with hV | hV
  · -- dimension one: any nonzero `x`, with `y = x`
    have h1 : Module.finrank F V = 1 := by
      have := Module.finrank_pos (R := F) (M := V)
      omega
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hspan : ∀ w : V, ∃ c : F, c • x = w := (finrank_eq_one_iff_of_ne_zero' x hx).mp h1
    refine ⟨x, x, fun g _ hfix => ?_, hx, fun g _ hc _ => hc⟩
    have hgx : g x = x := hfix 0
    refine LinearEquiv.ext fun w => ?_
    obtain ⟨c, rfl⟩ := hspan w
    rw [map_smul, hgx]
    rfl
  obtain ⟨x₀, y₀, hli, hv⟩ := exists_linearIndependent_pair_of_two_le_finrank hV v
  set W : Submodule F V := Submodule.span F {x₀, y₀} with hW_def
  have hWrank : Module.finrank F W = 2 := by
    have := finrank_span_eq_card hli
    have hr : Set.range ![x₀, y₀] = {x₀, y₀} := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    rw [hW_def, ← hr]
    exact this
  set H : Subgroup (V ≃ₗ[F] V) := G ⊓ submoduleStabilizer W with hH_def
  have hHW : IsInvariantLin H W := fun g hg w hw => (hg.2 w).mpr hw
  have hHsolv : Group.IsSolvable H :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective (inf_le_left : H ≤ G))
  set K := restrictGroup H W hHW
  have hKsolv : Group.IsSolvable K := isSolvable_restrictGroup hHW
  obtain ⟨x', y', hspan', hx', hgood⟩ := hGL2 W hWrank K hKsolv
  -- the span of `x, y` in `V` is `W`
  have hspanW : Submodule.span F {(x' : V), (y' : V)} = W := by
    have := congrArg (Submodule.map W.subtype) hspan'
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_pair] at this
    exact this
  have hxW : (x' : V) ∈ W := x'.2
  refine ⟨x', y', fun g hg hfix => ?_, fun h0 => hx' (Subtype.ext h0), ?_⟩
  · -- a base: `g` fixes `W` pointwise, hence `v 0` and `v 1`
    have hfixW : ∀ w ∈ W, g w = w := by
      intro w hw
      rw [← hspanW] at hw
      refine fixed_of_mem_span (fun u hu => ?_) hw
      rcases hu with rfl | hu
      · exact hfix 0
      · rw [Set.mem_singleton_iff] at hu
        rw [hu]
        exact hfix 1
    exact hb g hg fun i => hfixW _ (hv i)
  · intro g hg ⟨c, hc⟩ hy
    have hgW : ∀ w ∈ W, g w ∈ W := by
      intro w hw
      rw [← hspanW] at hw ⊢
      refine Submodule.span_induction (fun u hu => ?_) ?_ (fun a b _ _ ha hb => ?_)
        (fun a b _ hb => ?_) hw
      · rcases hu with rfl | hu
        · rw [hc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · rw [Set.mem_singleton_iff] at hu
          rw [hu]
          exact hy
      · rw [map_zero]
        exact Submodule.zero_mem _
      · rw [map_add]
        exact Submodule.add_mem _ ha hb
      · rw [map_smul]
        exact Submodule.smul_mem _ _ hb
    have hgH : g ∈ H := ⟨hg, mem_submoduleStabilizer_of_forall_mem hgW⟩
    obtain ⟨d, hd⟩ := hgood (restrictHom H W hHW ⟨g, hgH⟩) ⟨⟨g, hgH⟩, rfl⟩
      ⟨c, Subtype.ext (by rw [restrictHom_apply]; exact hc)⟩
    refine ⟨d, ?_⟩
    have := congrArg Subtype.val hd
    rwa [restrictHom_apply] at this

end SpecialBase

end ShortestVectorLIP.HM16
