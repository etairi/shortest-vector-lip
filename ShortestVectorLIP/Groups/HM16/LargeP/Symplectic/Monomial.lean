import ShortestVectorLIP.Groups.HM16.Defs

/-!
# [HP16, §5]: the monomial model of a group of symplectic type (M5, WS5)

For a finite abelian group `W` and a field `F`, the space `W → F` has the standard basis
`e_w = Pi.single w 1`. The **monomial model** `monoN F W` is the group of maps
`f ↦ (w ↦ c χ(w) f(w - a))` with `c ∈ Fˣ`, `χ` an additive character of `W` and `a ∈ W`; it maps
`e_v` to `c χ(v + a) e_{v + a}`. For `W = 𝔽_r^k` and `r ∣ q - 1` it is the group
`N = Z · D₁ · S` of [HP16, Theorem 5.4]: `Z` the scalars, `D₁` the diagonal maps `diag(χ)`, `S`
the translations. A group of symplectic type with monomial `N` is conjugate to it
(`LargeP/Symplectic/Setup.lean`).

This file proves [HP16, Theorem 5.5] for every linear map `g` normalizing `monoN F W` and fixing
`e₀`: `g` is monomial, `g e_w = δ(w) e_{σ w}` with `σ` an automorphism of `W`
(`exists_monomial_of_normalizes`); the diagonal part satisfies `δ(w) = c ψ(w) δ(w - a)` for
every `a` (`[δ, S] ⊆ D`, `exists_char_of_normalizes`); and if `δ ≠ 1` then at most `3/4` of the
entries of `δ` equal `1` (`eq_one_of_card_ones`, the "¾-lemma").

## Main results

* `monoN`: the monomial model as a subgroup of `GL(W → F)`.
* `card_ones_le_of_ne`: an element `c χ ≠ 1` of `D` has at most `|W|/2` entries equal to `1`.
* `exists_monomial_of_normalizes`: [HP16, Theorem 5.5(1)].
* `exists_char_of_normalizes`: [HP16, Theorem 5.5(3)].
* `eq_one_of_card_ones`: [HP16, Theorem 5.5(4)].

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

section MonoModel

variable (F : Type*) [Field F] (W : Type*) [AddCommGroup W]

/-- **The monomial model** ([HP16, Theorem 5.4]): the maps `f ↦ (w ↦ c χ(w) f(w - a))` of
`W → F`, with `c ≠ 0`, `χ` an additive character of `W` and `a ∈ W`. -/
def monoN : Subgroup ((W → F) ≃ₗ[F] (W → F)) where
  carrier := {g | ∃ c : F, c ≠ 0 ∧ ∃ χ : AddChar W F, ∃ a : W,
    ∀ f w, g f w = c * χ w * f (w - a)}
  one_mem' := ⟨1, one_ne_zero, 1, 0, fun f w => by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, hc₁, χ₁, a₁, h₁⟩ ⟨c₂, hc₂, χ₂, a₂, h₂⟩
    refine ⟨c₁ * c₂ * χ₂ (-a₁), ?_, χ₁ * χ₂, a₁ + a₂, fun f w => ?_⟩
    · exact mul_ne_zero (mul_ne_zero hc₁ hc₂) (AddChar.val_isUnit χ₂ _).ne_zero
    · change g₁ (g₂ f) w = _
      rw [h₁, h₂, mul_apply, sub_sub, sub_eq_add_neg w a₁, AddChar.map_add_eq_mul]
      ring
  inv_mem' := by
    rintro g ⟨c, hc, χ, a, h⟩
    refine ⟨c⁻¹ * χ (-a), mul_ne_zero (inv_ne_zero hc) (AddChar.val_isUnit χ _).ne_zero,
      χ⁻¹, -a, fun f w => ?_⟩
    have key : g (fun v => c⁻¹ * χ (-a) * χ⁻¹ v * f (v - -a)) = f := by
      funext v
      rw [h]
      have h1 : χ v * (χ (-a) * χ (-(v - a))) = 1 := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          show v + (-a + -(v - a)) = 0 by abel, AddChar.map_zero_eq_one]
      simp only [AddChar.inv_apply, sub_neg_eq_add, sub_add_cancel]
      calc c * χ v * (c⁻¹ * χ (-a) * χ (-(v - a)) * f v)
          = (c * c⁻¹) * (χ v * (χ (-a) * χ (-(v - a)))) * f v := by ring
        _ = f v := by rw [h1, mul_inv_cancel₀ hc, one_mul, one_mul]
    have h2 : g⁻¹ f = fun v => c⁻¹ * χ (-a) * χ⁻¹ v * f (v - -a) := by
      conv_lhs => rw [← key]
      exact g.symm_apply_apply _
    exact congrFun h2 w

variable {F W}

theorem mem_monoN {g : (W → F) ≃ₗ[F] (W → F)} :
    g ∈ monoN F W ↔ ∃ c : F, c ≠ 0 ∧ ∃ χ : AddChar W F, ∃ a : W,
      ∀ f w, g f w = c * χ w * f (w - a) :=
  Iff.rfl

/-- The diagonal map `diag(χ) : f ↦ (w ↦ χ(w) f(w))`, an element of `monoN`. -/
def monoDiag (χ : AddChar W F) : (W → F) ≃ₗ[F] (W → F) where
  toFun f w := χ w * f w
  invFun f w := χ (-w) * f w
  map_add' f f' := by funext w; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv f := by
    funext w
    change χ (-w) * (χ w * f w) = f w
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
  right_inv f := by
    funext w
    change χ w * (χ (-w) * f w) = f w
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

/-- The translation `τ_a : f ↦ (w ↦ f(w - a))`, mapping `e_v` to `e_{v + a}`; an element of
`monoN`. -/
def monoTrans (a : W) : (W → F) ≃ₗ[F] (W → F) where
  toFun f w := f (w - a)
  invFun f w := f (w + a)
  map_add' f f' := rfl
  map_smul' c f := rfl
  left_inv f := by funext w; change f (w + a - a) = f w; rw [add_sub_cancel_right]
  right_inv f := by funext w; change f (w - a + a) = f w; rw [sub_add_cancel]

theorem monoDiag_apply (χ : AddChar W F) (f : W → F) (w : W) : monoDiag χ f w = χ w * f w :=
  rfl

theorem monoTrans_apply (a : W) (f : W → F) (w : W) : monoTrans a f w = f (w - a) :=
  rfl

theorem monoDiag_mem (χ : AddChar W F) : monoDiag χ ∈ monoN F W :=
  ⟨1, one_ne_zero, χ, 0, fun f w => by rw [monoDiag_apply, sub_zero, one_mul]⟩

theorem monoTrans_mem (a : W) : (monoTrans a : (W → F) ≃ₗ[F] (W → F)) ∈ monoN F W :=
  ⟨1, one_ne_zero, 1, a, fun f w => by rw [monoTrans_apply, one_apply, one_mul, one_mul]⟩

end MonoModel

section Stabilizer

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [DecidableEq W]

/-- An element of `monoN` maps `x e_v` to `c χ(v + a) x e_{v + a}`. -/
theorem monoN_apply_single {g : (W → F) ≃ₗ[F] (W → F)} {c : F} {χ : AddChar W F} {a : W}
    (h : ∀ f w, g f w = c * χ w * f (w - a)) (v : W) (x : F) :
    g (Pi.single v x) = Pi.single (v + a) (c * χ (v + a) * x) := by
  funext w
  rw [h]
  by_cases hw : w = v + a
  · subst hw
    simp
  · have hw' : w - a ≠ v := fun h' => hw (by rw [← h', sub_add_cancel])
    simp [hw, hw']

/-- An element of `monoN` fixing `e₀` is a diagonal map `diag(χ)`. -/
theorem monoN_diag_of_fix {g : (W → F) ≃ₗ[F] (W → F)} {c : F} {χ : AddChar W F} {a : W}
    (h : ∀ f w, g f w = c * χ w * f (w - a)) (h0 : g (Pi.single 0 1) = Pi.single 0 1) :
    ∀ f w, g f w = χ w * f w := by
  have h1 := congrFun ((monoN_apply_single h 0 1).symm.trans h0) 0
  have ha : a = 0 := by
    by_contra ha
    rw [zero_add, Pi.single_eq_same, Pi.single_apply, ite_eq_right (Ne.symm ha)] at h1
    exact one_ne_zero h1.symm
  subst ha
  rw [zero_add, Pi.single_eq_same, Pi.single_eq_same, AddChar.map_zero_eq_one, mul_one,
    mul_one] at h1
  intro f w
  rw [h, h1, one_mul, sub_zero]

/-- In a finite subgroup, `g H g⁻¹ ⊆ H` implies `g⁻¹ H g ⊆ H`. -/
theorem mono_inv_conj_mem {Γ : Type*} [Group Γ] {H : Subgroup Γ} [Finite H] {g : Γ}
    (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) {h : Γ} (hh : h ∈ H) : g⁻¹ * h * g ∈ H := by
  let φ : H → H := fun x => ⟨g * x * g⁻¹, hg x x.2⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext (by simpa [φ] using this)
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨h, hh⟩
  have hx' : g * (x : Γ) * g⁻¹ = h := congrArg Subtype.val hx
  have : (x : Γ) = g⁻¹ * h * g := by rw [← hx']; group
  exact this ▸ x.2

/-- **The monomial form of an element of the stabilizer of `e₀`** ([HP16, Theorem 5.5]):
`g e_w = δ(w) e_{σ w}` (in the form `(g f)(σ w) = δ(w) f(w)`) with `σ` an automorphism of `W`,
`δ(0) = 1`, and `δ(w) = c ψ(w) δ(w - a)` for every `a ∈ W` (that is, `[δ, τ_a] ∈ D`). -/
structure IsMonoFix (g : (W → F) ≃ₗ[F] (W → F)) (σ : W ≃+ W) (δ : W → F) : Prop where
  ne_zero : ∀ w, δ w ≠ 0
  zero : δ 0 = 1
  apply : ∀ f w, g f (σ w) = δ w * f w
  char : ∀ a, ∃ c : F, c ≠ 0 ∧ ∃ ψ : AddChar W F, ∀ w, δ w = c * ψ w * δ (w - a)

/-- **[HP16, Theorem 5.5(1), (3)]**: a linear map normalizing `monoN F W` and fixing `e₀` is
monomial, `g e_w = δ(w) e_{σ w}` with `σ ∈ Aut(W)`, and its diagonal part satisfies
`δ(w) = c ψ(w) δ(w - a)` for all `a`. The hypothesis `hsep` (characters separate the points of
`W`) holds for `W = 𝔽_r^k` when `F` contains a primitive `r`-th root of unity. -/
theorem exists_isMonoFix [Fintype W] [Finite F]
    (hsep : ∀ w : W, w ≠ 0 → ∃ χ : AddChar W F, χ w ≠ 1)
    {g : (W → F) ≃ₗ[F] (W → F)} (hg : ∀ h ∈ monoN F W, g * h * g⁻¹ ∈ monoN F W)
    (h0 : g (Pi.single 0 1) = Pi.single 0 1) :
    ∃ σ : W ≃+ W, ∃ δ : W → F, IsMonoFix g σ δ := by
  have hginv : g⁻¹ (Pi.single 0 1) = Pi.single 0 1 := by
    conv_lhs => rw [← h0]
    exact g.symm_apply_apply _
  -- the support of `g e_w` is a single point
  have hsupp : ∀ w v₁ v₂, g (Pi.single w 1) v₁ ≠ 0 → g (Pi.single w 1) v₂ ≠ 0 → v₁ = v₂ := by
    intro w v₁ v₂ h₁ h₂
    have key : ∀ χ' : AddChar W F, χ' v₁ = χ' v₂ := by
      intro χ'
      obtain ⟨c, hc, ψ, a, hh⟩ := mono_inv_conj_mem hg (monoDiag_mem χ')
      have hD0 : monoDiag χ' (Pi.single 0 (1 : F)) = Pi.single 0 1 := by
        funext u
        rw [monoDiag_apply]
        by_cases hu : u = 0
        · subst hu
          simp
        · simp [hu]
      have hfix : (g⁻¹ * monoDiag χ' * g) (Pi.single 0 1) = Pi.single 0 1 := by
        change g⁻¹ (monoDiag χ' (g (Pi.single 0 1))) = _
        rw [h0, hD0, hginv]
      have hd := monoN_diag_of_fix hh hfix
      have hw : (g⁻¹ * monoDiag χ' * g) (Pi.single w 1) = ψ w • Pi.single w 1 := by
        funext u
        rw [hd, Pi.smul_apply, smul_eq_mul]
        by_cases hu : u = w
        · subst hu
          simp
        · simp [hu]
      have hc' : g ((g⁻¹ * monoDiag χ' * g) (Pi.single w 1)) =
          monoDiag χ' (g (Pi.single w 1)) := g.apply_symm_apply _
      rw [hw, map_smul] at hc'
      have e₁ := congrFun hc' v₁
      have e₂ := congrFun hc' v₂
      simp only [Pi.smul_apply, smul_eq_mul, monoDiag_apply] at e₁ e₂
      exact (mul_right_cancel₀ h₁ e₁).symm.trans (mul_right_cancel₀ h₂ e₂)
    by_contra hne
    obtain ⟨χ, hχ⟩ := hsep (v₁ - v₂) (sub_ne_zero.mpr hne)
    apply hχ
    rw [AddChar.map_sub_eq_div, key χ, div_self (AddChar.val_isUnit χ v₂).ne_zero]
  have hex : ∀ w, ∃ v, g (Pi.single w 1) v ≠ 0 := by
    intro w
    by_contra h
    push Not at h
    have h1 : Pi.single w (1 : F) = 0 := g.injective (by rw [map_zero]; exact funext h)
    have := congrFun h1 w
    simp at this
  choose σ hσ using hex
  set δ : W → F := fun w => g (Pi.single w 1) (σ w) with hδdef
  have hsingle : ∀ w, g (Pi.single w 1) = Pi.single (σ w) (δ w) := by
    intro w
    funext v
    by_cases hv : v = σ w
    · subst hv
      simp [hδdef]
    · have : g (Pi.single w 1) v = 0 := by
        by_contra h
        exact hv (hsupp w v (σ w) h (hσ w))
      simp [hv, this]
  have hinj : Function.Injective σ := by
    intro w₁ w₂ h
    by_contra hne
    have e : g (δ w₂ • Pi.single w₁ 1) = g (δ w₁ • Pi.single w₂ 1) := by
      rw [map_smul, map_smul, hsingle, hsingle, h]
      funext u
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> ring
    have := congrFun (g.injective e) w₁
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.single_apply,
      ite_eq_right hne, mul_zero] at this
    exact hσ w₂ this
  have happly : ∀ f w, g f (σ w) = δ w * f w := by
    intro f w
    have hf : f = ∑ v, f v • Pi.single v (1 : F) := by
      funext u
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hf]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
    · rw [map_smul, hsingle, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_comm]
    · intro v _ hv
      rw [map_smul, hsingle, Pi.smul_apply, Pi.single_apply,
        ite_eq_right (fun h => hv (hinj h.symm)), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ w) h
  have hσ0 : σ 0 = 0 := by
    have := congrFun ((hsingle 0).symm.trans h0) (σ 0)
    rw [Pi.single_eq_same] at this
    by_contra hne
    rw [Pi.single_apply, ite_eq_right hne] at this
    exact hσ 0 this
  have hδ0 : δ 0 = 1 := by
    have := congrFun ((hsingle 0).symm.trans h0) 0
    rwa [hσ0, Pi.single_eq_same, Pi.single_eq_same] at this
  have htrans : ∀ a, ∃ c : F, c ≠ 0 ∧ ∃ χ' : AddChar W F, ∃ b : W,
      ∀ w, σ w - b = σ (w - a) ∧ δ w = c * χ' (σ w) * δ (w - a) := by
    intro a
    obtain ⟨c, hc, χ', b, hh⟩ := hg _ (monoTrans_mem a)
    refine ⟨c, hc, χ', b, fun w => ?_⟩
    have hcomm : ∀ f, (g * (monoTrans a : (W → F) ≃ₗ[F] (W → F)) * g⁻¹) (g f) =
        g (monoTrans a f) := by
      intro f
      change g (monoTrans a (g.symm (g f))) = _
      rw [g.symm_apply_apply]
    have e := congrFun (hcomm (Pi.single (w - a) 1)) (σ w)
    rw [hh, happly, monoTrans_apply, Pi.single_eq_same, mul_one, hsingle, Pi.single_apply] at e
    by_cases hb : σ w - b = σ (w - a)
    · rw [ite_eq_left hb] at e
      exact ⟨hb, e.symm⟩
    · rw [ite_eq_right hb, mul_zero] at e
      exact absurd e.symm (hσ w)
  have hsub : ∀ w a, σ (w - a) = σ w - σ a := by
    intro w a
    obtain ⟨c, -, χ', b, h⟩ := htrans a
    have hb : b = σ a := by
      have := (h a).1
      rw [sub_self, hσ0, sub_eq_zero] at this
      exact this.symm
    rw [← (h w).1, hb]
  have hadd : ∀ x y, σ (x + y) = σ x + σ y := by
    intro x y
    have := hsub (x + y) y
    rw [add_sub_cancel_right] at this
    rw [this, sub_add_cancel]
  have hbij : Function.Bijective σ := hinj.bijective_of_finite
  let σe : W ≃+ W := AddEquiv.mk' (Equiv.ofBijective σ hbij) hadd
  refine ⟨σe, δ, ⟨fun w => hσ w, hδ0, happly, fun a => ?_⟩⟩
  obtain ⟨c, hc, χ', b, h⟩ := htrans a
  exact ⟨c, hc, χ'.compAddMonoidHom σe.toAddMonoidHom, fun w => (h w).2⟩

omit [DecidableEq W] in
/-- A vector `x` is fixed by a monomial `g` iff `x(σ w) = δ(w) x(w)` for all `w`. -/
theorem IsMonoFix.fix_iff {g : (W → F) ≃ₗ[F] (W → F)} {σ : W ≃+ W} {δ : W → F}
    (hg : IsMonoFix g σ δ) (x : W → F) : g x = x ↔ ∀ w, x (σ w) = δ w * x w := by
  constructor
  · intro h w
    rw [← hg.apply x w, h]
  · intro h
    funext v
    obtain ⟨w, rfl⟩ := σ.surjective v
    rw [hg.apply, h]

end Stabilizer

section Counting

variable {F : Type*} [Field F] [DecidableEq F] {W : Type*} [AddCommGroup W] [Fintype W]
  [DecidableEq W]

/-- A nontrivial character takes the value `1` on at most half of `W`. -/
theorem two_mul_card_ker_le {ψ : AddChar W F} {w₁ : W} (hw₁ : ψ w₁ ≠ 1) :
    2 * (Finset.univ.filter fun w => ψ w = 1).card ≤ Fintype.card W := by
  set K := Finset.univ.filter fun w => ψ w = 1
  set K' := K.map (Equiv.addRight w₁).toEmbedding
  have hdisj : Disjoint K K' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨k, hk, hkx⟩ := Finset.mem_map.mp hx'
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight] at hkx
    have h1 : ψ x = 1 := (Finset.mem_filter.mp hx).2
    have h2 : ψ k = 1 := (Finset.mem_filter.mp hk).2
    apply hw₁
    rw [show w₁ = x - k by rw [← hkx]; abel, AddChar.map_sub_eq_div, h1, h2, div_one]
  have h := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (K ∪ K')
  rw [Finset.card_map] at h
  omega

/-- **Elements of `D ∖ {1}` have at most `|W|/2` ones** ([HP16, Theorem 5.4(3)]): if
`c ψ(w) = 1` for more than half of the `w ∈ W`, then `c = 1` and `ψ = 1`. -/
theorem eq_one_of_card_ones_char {c : F} (ψ : AddChar W F)
    (h : Fintype.card W < 2 * (Finset.univ.filter fun w => c * ψ w = 1).card) :
    c = 1 ∧ ∀ w, ψ w = 1 := by
  set Y := Finset.univ.filter fun w => c * ψ w = 1
  have hY : Y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hY
    rw [hY, Finset.card_empty] at h
    omega
  obtain ⟨y₀, hy₀⟩ := hY
  have hy₀' : c * ψ y₀ = 1 := (Finset.mem_filter.mp hy₀).2
  have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one hy₀'
  have hψ : ∀ w, ψ w = 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨w₁, hw₁⟩ := hne
    have hYK : Y.card ≤ (Finset.univ.filter fun w => ψ w = 1).card := by
      refine Finset.card_le_card_of_injOn (fun w => w - y₀) ?_ ?_
      · intro w hw
        have hw' : c * ψ w = 1 := (Finset.mem_filter.mp hw).2
        have he : ψ w = ψ y₀ := mul_left_cancel₀ hc (hw'.trans hy₀'.symm)
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [AddChar.map_sub_eq_div, he, div_self (AddChar.val_isUnit ψ y₀).ne_zero]
      · intro a _ b _ hab
        exact sub_left_injective hab
    have := two_mul_card_ker_le hw₁
    omega
  refine ⟨?_, hψ⟩
  rwa [hψ, mul_one] at hy₀'

/-- **The ¾-lemma** ([HP16, Theorem 5.5(4)]): if `δ` satisfies `δ(w) = c ψ(w) δ(w - a)` for
every `a` (that is, `[δ, S] ⊆ D`) and more than `3/4` of its entries equal `1`, then `δ = 1`. -/
theorem eq_one_of_card_ones {δ : W → F}
    (hδ : ∀ a, ∃ c : F, c ≠ 0 ∧ ∃ ψ : AddChar W F, ∀ w, δ w = c * ψ w * δ (w - a))
    (h : 3 * Fintype.card W < 4 * (Finset.univ.filter fun w => δ w = 1).card) :
    ∀ w, δ w = 1 := by
  set X := Finset.univ.filter fun w => δ w = 1
  have hconst : ∀ a w, δ w = δ (w - a) := by
    intro a
    obtain ⟨c, -, ψ, hψ⟩ := hδ a
    set X' := X.map (Equiv.addRight a).toEmbedding
    have hsub : X ∩ X' ⊆ Finset.univ.filter fun w => c * ψ w = 1 := by
      intro w hw
      obtain ⟨hwX, hwX'⟩ := Finset.mem_inter.mp hw
      obtain ⟨x, hx, hxw⟩ := Finset.mem_map.mp hwX'
      simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight] at hxw
      have h1 : δ w = 1 := (Finset.mem_filter.mp hwX).2
      have h2 : δ (w - a) = 1 := by
        rw [← hxw, add_sub_cancel_right]
        exact (Finset.mem_filter.mp hx).2
      have := hψ w
      rw [h1, h2, mul_one] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.symm⟩
    have hcard : Fintype.card W < 2 * (X ∩ X').card := by
      have h1 := Finset.card_union_add_card_inter X X'
      have h2 := Finset.card_le_univ (X ∪ X')
      rw [Finset.card_map] at h1
      omega
    obtain ⟨hc1, hψ1⟩ := eq_one_of_card_ones_char ψ
      (lt_of_lt_of_le hcard (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)))
    intro w
    rw [hψ w, hc1, hψ1, one_mul, one_mul]
  have hX : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hX
    rw [hX, Finset.card_empty] at h
    omega
  obtain ⟨x, hx⟩ := hX
  intro w
  rw [hconst (w - x) w, sub_sub_cancel]
  exact (Finset.mem_filter.mp hx).2

end Counting

section Separating

variable {F : Type*} [Field F]

/-- The characters of `𝔽_r^k` with values in `F` separate points when `F` contains a primitive
`r`-th root of unity. -/
theorem exists_addChar_ne_one_pi {r k : ℕ} [NeZero r] {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    {w : Fin k → ZMod r} (hw : w ≠ 0) : ∃ χ : AddChar (Fin k → ZMod r) F, χ w ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  refine ⟨(AddChar.zmodChar r hζ.pow_eq_one).compAddMonoidHom
    (Pi.evalAddMonoidHom (fun _ => ZMod r) i), ?_⟩
  rw [AddChar.compAddMonoidHom_apply, Pi.evalAddMonoidHom_apply, AddChar.zmodChar_apply]
  exact hζ.pow_ne_one_of_pos_of_lt (by rwa [Ne, ZMod.val_eq_zero]) (ZMod.val_lt _)

end Separating

end ShortestVectorLIP.HM16
