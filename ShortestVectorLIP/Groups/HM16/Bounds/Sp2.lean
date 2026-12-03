import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# [HM16] for solvable groups: isometries of a symplectic plane (M5, workstream WS2)

The field `sp2` of `SmallSpBounds`: on a `2`-dimensional space over `𝔽_q` with a nondegenerate
alternating form `ω`, every group of isometries has order at most `q³ - q = |Sp(2, q)|`. This is
the bound "with the full orders `|Sp(2, q)|`" of [Ser96, Lemma 2.8] (plan `M5-plan.md`, §0,
finding 7); it is also the exact bound used for `(p^a, e) = (3, 2)` in the proof of Pálfy–Wolf.

The proof counts: if `ω x y = 1`, then `x, y` is a basis, so `g ↦ (g x, g y)` is injective on
isometries, with image in `{(u, v) | ω u v = 1}`. For `u ≠ 0` the functional `ω u` is onto, so
its fibre over `1` is a coset of a line and has `q` elements; hence that set has
`(q² - 1) q = q³ - q` elements. No solvability or complete reducibility is needed.

## Main results

* `card_le_of_isometry_finrank_two`: the bound for any finite field.
* `solvableSpBound_two`: `∀ q, SolvableSpBound q 2 (q ^ 3 - q)`.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.8).
-/

namespace ShortestVectorLIP.HM16

open Module

section SymplecticPlane

variable {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W]

/-- The fibre of a linear functional over `1` is a translate of its kernel. -/
def sp2FiberEquivKer (f : W →ₗ[F] F) (v₁ : W) (h₁ : f v₁ = 1) :
    {v // f v = 1} ≃ LinearMap.ker f where
  toFun v := ⟨v.1 - v₁, by rw [LinearMap.mem_ker, map_sub, v.2, h₁, sub_self]⟩
  invFun k := ⟨k.1 + v₁, by
    rw [map_add, LinearMap.mem_ker.mp k.2, h₁, zero_add]⟩
  left_inv v := Subtype.ext (sub_add_cancel v.1 v₁)
  right_inv k := Subtype.ext (add_sub_cancel_right k.1 v₁)

variable [FiniteDimensional F W]

/-- A nonzero functional on a plane has exactly `|F|` vectors with value `1`. -/
theorem sp2_card_fiber (hdim : finrank F W = 2) (f : W →ₗ[F] F) (hf : f ≠ 0) :
    Nat.card {v // f v = 1} = Fintype.card F := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, f v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have hsurj : Function.Surjective f := fun c =>
    ⟨(c / f v₀) • v₀, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hv₀]⟩
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [Nat.card_congr (sp2FiberEquivKer f v₁ hv₁)]
  have hrange : finrank F (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hker : finrank F (LinearMap.ker f) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker f
    omega
  have : Finite W := Module.finite_of_finite F
  let := Fintype.ofFinite (LinearMap.ker f)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hker, pow_one]

/-- The set `{(u, v) | ω u v = 1}` on a symplectic plane has `q³ - q` elements. -/
theorem sp2_card_pairs (hdim : finrank F W = 2) (ω : LinearMap.BilinForm F W)
    (hnd : ω.Nondegenerate) :
    Nat.card {p : W × W // ω p.1 p.2 = 1} = Fintype.card F ^ 3 - Fintype.card F := by
  classical
  have : Finite W := Module.finite_of_finite F
  let : Fintype W := Fintype.ofFinite W
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun u v => ω u v = 1),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ u : W, Fintype.card {v // ω u v = 1} =
      if u = 0 then 0 else Fintype.card F := by
    intro u
    split_ifs with hu
    · subst hu
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun v => ?_⟩
      have h0 : ω 0 v.1 = 1 := v.2
      exact zero_ne_one ((LinearMap.map_zero₂ ω v.1).symm.trans h0)
    · rw [← Nat.card_eq_fintype_card]
      refine sp2_card_fiber hdim (ω u) fun h => hu (hnd.1 u fun y => ?_)
      rw [h, LinearMap.zero_apply]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    Finset.filter_ne' Finset.univ (0 : W), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Module.card_eq_pow_finrank (K := F), hdim, Nat.sub_mul, one_mul,
    ← pow_succ]

/-- **Isometries of a symplectic plane**: on a `2`-dimensional space over a finite field `F`
with a nondegenerate alternating form, a group of isometries has order at most
`|F|³ - |F| = |Sp(2, F)|`. -/
theorem card_le_of_isometry_finrank_two (hdim : finrank F W = 2)
    (ω : LinearMap.BilinForm F W) (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (G : Subgroup (W ≃ₗ[F] W)) (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) :
    Nat.card G ≤ Fintype.card F ^ 3 - Fintype.card F := by
  -- a hyperbolic pair `x, y`
  have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank F W)
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, ω x y₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (hnd.1 x h)
  set y := (ω x y₀)⁻¹ • y₀ with hy
  have hxy : ω x y = 1 := by rw [hy, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
  -- `x, y` is a basis
  have hli : LinearIndependent F ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (ω x) hst
    rw [map_add, map_smul, map_smul, halt.self_eq_zero, hxy, map_zero] at h1
    have h2 := congrArg (fun z => ω z y) hst
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hxy,
      halt.self_eq_zero, map_zero, LinearMap.zero_apply] at h2
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h2
    exact ⟨h2, h1⟩
  let b : Basis (Fin 2) F W := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = x := by simp [b]
  have hb1 : b 1 = y := by simp [b]
  -- the injection
  let φ : G → {p : W × W // ω p.1 p.2 = 1} := fun g =>
    ⟨((g : W ≃ₗ[F] W) x, (g : W ≃ₗ[F] W) y), by
      change ω ((g : W ≃ₗ[F] W) x) ((g : W ≃ₗ[F] W) y) = 1
      rw [hiso _ g.2, hxy]⟩
  have hφ : Function.Injective φ := by
    intro g h hgh
    have h1 := congrArg (fun p => p.1.1) hgh
    have h2 := congrArg (fun p => p.1.2) hgh
    simp only [φ] at h1 h2
    refine Subtype.ext (b.ext' fun i => ?_)
    fin_cases i
    · simpa [hb0] using h1
    · simpa [hb1] using h2
  have : Finite W := Module.finite_of_finite F
  calc Nat.card G ≤ Nat.card {p : W × W // ω p.1 p.2 = 1} :=
        Nat.card_le_card_of_injective φ hφ
    _ = Fintype.card F ^ 3 - Fintype.card F := sp2_card_pairs hdim ω hnd

end SymplecticPlane

/-- **`sp2` of `SmallSpBounds`**: for every `q`, isometry groups of a nondegenerate alternating
form on `𝔽_q²` have order at most `q³ - q` ([Ser96, Lemma 2.8] with the full orders
`|Sp(2, q)|`). Solvability and complete reducibility are not used. -/
theorem solvableSpBound_two (q : ℕ) : SolvableSpBound q 2 (q ^ 3 - q) := by
  intro hq W _ _ _ hdim ω halt hnd G hiso _ _
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have h := card_le_of_isometry_finrank_two hdim ω halt hnd G hiso
  rwa [ZMod.card] at h

end ShortestVectorLIP.HM16
