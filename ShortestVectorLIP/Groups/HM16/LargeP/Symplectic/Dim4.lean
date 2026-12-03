import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.OddR

/-!
# [HP16, Theorem 5.8]: `n = 4`, `q ≠ 5` (M5, WS5)

For `r = 2` (`W` of exponent `2`) every entry of the diagonal part `δ` of an element fixing `e₀`
is a fourth root of unity (`delta_pow_four_eq_one`): the relation `δ(w) = c ψ(w) δ(w - a)` at
`w = 0` and `w = a` gives `δ(a)² = ψ(a) = ±1`. For `W = 𝔽₂²` and the vector
`y = e_{e₀} + α e_{e₁} + α⁻¹ e_{e₀+e₁}` (HP16's `y₀ = u₂ + α u₃ + α⁻¹ u₄`) with `α⁸ ≠ 1`, the
entries `1, α, α⁻¹` have distinct fourth powers, so `g y = y` forces `σ = 1`, `δ = 1`
(`monoBaseTwo_dim4`). For characteristic `≥ 5` such `α` exists unless `q = 5`
([HP16, Theorem 5.9(3)] treats `q = 5`). This replaces HP16's enumeration of `δ` (review §B.4).

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

section Dim4

variable {F : Type*} [Field F]

/-- In exponent `2`, the entries of `δ` are fourth roots of unity. -/
theorem delta_pow_four_eq_one {W : Type*} [AddCommGroup W] (h2 : ∀ w : W, w + w = 0)
    {δ : W → F} (hd : MonoFixData δ) (a : W) : δ a ^ 4 = 1 := by
  obtain ⟨c, -, ψ, hψ⟩ := hd.2.2 a
  have hneg : -a = a := neg_eq_of_add_eq_zero_left (h2 a)
  have e0 := hψ 0
  have ea := hψ a
  rw [zero_sub, hneg, AddChar.map_zero_eq_one, mul_one, hd.2.1] at e0
  rw [sub_self, hd.2.1, mul_one] at ea
  have hψ2 : ψ a * ψ a = 1 := by rw [← AddChar.map_add_eq_mul, h2, AddChar.map_zero_eq_one]
  have hsq : δ a * δ a = ψ a := by
    calc δ a * δ a = (c * δ a) * ψ a := by rw [ea]; ring
      _ = ψ a := by rw [← e0, one_mul]
  calc δ a ^ 4 = (δ a * δ a) * (δ a * δ a) := by ring
    _ = 1 := by rw [hsq, hψ2]

/-- The vector `y₀ = e_{e₀} + α e_{e₁} + α⁻¹ e_{e₀+e₁}` of [HP16, Theorem 5.8]. -/
def dim4Y (α : F) (w : Fin 2 → ZMod 2) : F :=
  if w = 0 then 0 else if w = sympE 2 0 then 1 else if w = sympE 2 1 then α else α⁻¹

theorem symp_fin2_zmod2 (w : Fin 2 → ZMod 2) :
    w = 0 ∨ w = sympE 2 0 ∨ w = sympE 2 1 ∨ w = sympE 2 0 + sympE 2 1 := by
  revert w
  decide

theorem dim4Y_zero (α : F) : dim4Y α 0 = 0 := by simp [dim4Y]

theorem dim4Y_e0 (α : F) : dim4Y α (sympE 2 0) = 1 := by
  have h : sympE 2 (0 : Fin 2) ≠ 0 := by decide
  simp [dim4Y, h]

theorem dim4Y_e1 (α : F) : dim4Y α (sympE 2 1) = α := by
  have h : sympE 2 (1 : Fin 2) ≠ 0 := by decide
  have h' : sympE 2 (1 : Fin 2) ≠ sympE 2 0 := by decide
  simp [dim4Y, h, h']

theorem dim4Y_e01 (α : F) : dim4Y α (sympE 2 0 + sympE 2 1) = α⁻¹ := by
  have h : sympE 2 (0 : Fin 2) + sympE 2 1 ≠ 0 := by decide
  have h' : sympE 2 (0 : Fin 2) + sympE 2 1 ≠ sympE 2 0 := by decide
  have h'' : sympE 2 (0 : Fin 2) + sympE 2 1 ≠ sympE 2 1 := by decide
  simp only [dim4Y]
  rw [ite_eq_right h, ite_eq_right h', ite_eq_right h'']

/-- **[HP16, Theorem 5.8]**: if `α⁸ ≠ 1`, then `x = e₀`, `y = dim4Y α` force `σ = 1`, `δ = 1`. -/
theorem dim4_fix {α : F} (hα0 : α ≠ 0) (hα8 : α ^ 8 ≠ 1)
    (σ : (Fin 2 → ZMod 2) ≃+ (Fin 2 → ZMod 2)) (δ : (Fin 2 → ZMod 2) → F) (hd : MonoFixData δ)
    (hy : ∀ w, dim4Y α (σ w) = δ w * dim4Y α w) : (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  have hα4 : α ^ 4 ≠ 1 := fun h => hα8 (by rw [show 8 = 4 * 2 by rfl, pow_mul, h, one_pow])
  have hα1 : α ≠ 1 := fun h => hα4 (by rw [h, one_pow])
  have hα2 : α ^ 2 ≠ 1 := fun h => hα4 (by rw [show 4 = 2 * 2 by rfl, pow_mul, h, one_pow])
  have hai : α⁻¹ ^ 4 ≠ 1 := by rw [inv_pow]; exact fun h => hα4 (inv_eq_one.mp h)
  have hai1 : α⁻¹ ≠ 1 := fun h => hα1 (inv_eq_one.mp h)
  have haai : α ≠ α⁻¹ := fun h => hα2 (by
    rw [pow_two]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hα0)
  have h8' : α⁻¹ ^ 4 ≠ α ^ 4 := by
    intro h
    apply hα8
    have h' : (α ^ 4)⁻¹ = α ^ 4 := by rw [← inv_pow]; exact h
    calc α ^ 8 = α ^ 4 * α ^ 4 := by ring
      _ = (α ^ 4)⁻¹ * α ^ 4 := by rw [h']
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 4 hα0)
  have h2 : ∀ w : Fin 2 → ZMod 2, w + w = 0 := by decide
  have hd4 := delta_pow_four_eq_one h2 hd
  have hval : ∀ w, w ≠ 0 → dim4Y α w = 1 ∨ dim4Y α w = α ∨ dim4Y α w = α⁻¹ := by
    intro w hw
    rcases symp_fin2_zmod2 w with rfl | rfl | rfl | rfl
    · exact absurd rfl hw
    · exact Or.inl (dim4Y_e0 α)
    · exact Or.inr (Or.inl (dim4Y_e1 α))
    · exact Or.inr (Or.inr (dim4Y_e01 α))
  have hinj4 : ∀ u v : F, (u = 1 ∨ u = α ∨ u = α⁻¹) → (v = 1 ∨ v = α ∨ v = α⁻¹) →
      u ^ 4 = v ^ 4 → u = v := by
    rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) h <;> (try rw [one_pow] at h) <;> first
      | rfl
      | exact absurd h.symm hα4 | exact absurd h hα4
      | exact absurd h.symm hai | exact absurd h hai
      | exact absurd h h8' | exact absurd h.symm h8'
  have hyinj : ∀ v w, v ≠ 0 → w ≠ 0 → dim4Y α v = dim4Y α w → v = w := by
    have h1a : (1 : F) ≠ α := Ne.symm hα1
    have h1i : (1 : F) ≠ α⁻¹ := Ne.symm hai1
    have hia : α⁻¹ ≠ α := Ne.symm haai
    intro v w hv hw h
    rcases symp_fin2_zmod2 v with rfl | rfl | rfl | rfl <;>
      rcases symp_fin2_zmod2 w with rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd rfl hv
        | exact absurd rfl hw
        | (exfalso; simp only [dim4Y_e0, dim4Y_e1, dim4Y_e01] at h; exact absurd h ‹_›)
  have hfix : ∀ w, w ≠ 0 → σ w = w ∧ δ w = 1 := by
    intro w hw
    have hσw : σ w ≠ 0 := fun h => hw (σ.injective (h.trans (map_zero σ).symm))
    have hyw : dim4Y α w ≠ 0 := by
      rcases hval w hw with h | h | h <;> rw [h]
      · exact one_ne_zero
      · exact hα0
      · exact inv_ne_zero hα0
    have h4 : dim4Y α (σ w) ^ 4 = dim4Y α w ^ 4 := by rw [hy, mul_pow, hd4, one_mul]
    have heq := hinj4 _ _ (hval _ hσw) (hval w hw) h4
    refine ⟨hyinj _ _ hσw hw heq, ?_⟩
    have := hy w
    rw [heq] at this
    exact (mul_eq_right₀ hyw).mp this.symm
  refine ⟨fun w => ?_, fun w => ?_⟩
  · by_cases hw : w = 0
    · rw [hw, map_zero]
    · exact (hfix w hw).1
  · by_cases hw : w = 0
    · rw [hw]
      exact hd.2.1
    · exact (hfix w hw).2

/-- **[HP16, Theorem 5.8] (`n = 4`)**: for `char F ≥ 5` and `|F| ≠ 5`, the normalizer of
`monoN F 𝔽₂²` has a base of size two. -/
theorem monoBaseTwo_dim4 [Fintype F] [DecidableEq F] (h5 : 5 ≤ ringChar F)
    (hq : Fintype.card F ≠ 5) : MonoBaseTwo F (Fin 2 → ZMod 2) := by
  have hc2 : ringChar F ≠ 2 := by omega
  have hchar := ringChar.charP F
  have hζ : IsPrimitiveRoot (-1 : F) 2 := IsPrimitiveRoot.neg_one (ringChar F) hc2
  have hsep : ∀ w : Fin 2 → ZMod 2, w ≠ 0 → ∃ χ : AddChar (Fin 2 → ZMod 2) F, χ w ≠ 1 :=
    fun w hw => exists_addChar_ne_one_pi hζ hw
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  have hcardU : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  -- `q - 1 ∤ 8`
  obtain ⟨n, hp, hqn⟩ := FiniteField.card F (ringChar F)
  have hpq : ringChar F ∣ Fintype.card F := by
    rw [hqn]
    exact dvd_pow_self _ n.ne_zero
  have hq5 : 5 ≤ Fintype.card F := le_trans h5 (Nat.le_of_dvd Fintype.card_pos hpq)
  have hα8 : (g : F) ^ 8 ≠ 1 := by
    intro h
    have h8 : g ^ 8 = 1 := Units.ext (by simpa using h)
    have hdvd := orderOf_dvd_of_pow_eq_one h8
    rw [hord, hcardU] at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    -- `q - 1 ∣ 8` with `q ≥ 5`, `q ≠ 5`: `q = 9`, characteristic `3`
    have hq10 : Fintype.card F ≤ 9 := by omega
    have hq9 : Fintype.card F = 9 := by
      interval_cases hc : Fintype.card F <;> first | rfl | exact absurd rfl hq | norm_num at hdvd
    rw [hq9, show (9 : ℕ) = 3 ^ 2 by norm_num] at hpq
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hpq)
    omega
  exact monoBaseTwo_of_fix hsep (dim4Y (g : F)) fun σ δ hd hy =>
    dim4_fix g.ne_zero hα8 σ δ hd hy

end Dim4

end ShortestVectorLIP.HM16
