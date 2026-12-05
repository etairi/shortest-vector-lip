import ShortestVectorLIP.Groups.Degree.Weights

/-!
# Degree bounds from a normalizing element (M10 data plan, toolkit T5)

Two specializations of the weight-orbit lemma (`card_le_finrank_of_conj_weight`,
`Groups/Degree/Weights.lean`) for a finite group `L` acting on a finite-dimensional space `W` over
an algebraically closed field of characteristic zero (`docs/notes/M10-data-plan.md`, §2, item T5,
"PN / SR").

## Main results

* `le_finrank_of_semiregular` (**SR**): let `E ≤ L` be abelian, acting nontrivially on `W`, and let
  `h` normalize `E` so that no power `h ^ j`, `0 < j < e`, centralizes a nontrivial element of `E`.
  Then `dim W ≥ e`. (A weight `χ` of `E` with `χ ≠ 1` has `e` distinct conjugates under
  `⟨h⟩`: if `χ` were fixed by `α = h ^ m · h ^ (-m)`, then `χ` would be trivial on the image of
  `y ↦ α(y) y⁻¹`, which is all of `E` because this map is injective.)
* `le_finrank_of_conj_eq_pow` (**PN**): if `g` has prime order `p`, acts nontrivially on `W`, and
  `h * g * h⁻¹ = g ^ k`, then `dim W ≥ orderOf (k : ZMod p)`. With `ρ` faithful:
  `le_finrank_of_conj_eq_pow_of_injective`.

## References

* `docs/notes/M10-data-plan.md`, §2 (T5), §5, §6 (the PN and SR certificates).
-/

namespace ShortestVectorLIP.Degree

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]

/-- In a finite group, an element mapping a subgroup into itself by conjugation normalizes it:
every `y ∈ E` is `h * x * h⁻¹` for some `x ∈ E`. -/
theorem exists_conj_eq_of_forall_conj_mem [Finite L] {E : Subgroup L} {h : L}
    (hh : ∀ x ∈ E, h * x * h⁻¹ ∈ E) {y : L} (hy : y ∈ E) : ∃ x ∈ E, h * x * h⁻¹ = y := by
  let c : E → E := fun x => ⟨h * x * h⁻¹, hh x x.2⟩
  have hc : Function.Injective c := fun x x' hxx' => Subtype.ext (by
    have h1 := congrArg Subtype.val hxx'
    simpa [c] using h1)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hc ⟨y, hy⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

theorem conj_pow_mem_of_forall_conj_mem {E : Subgroup L} {h : L}
    (hh : ∀ x ∈ E, h * x * h⁻¹ ∈ E) (j : ℕ) {x : L} (hx : x ∈ E) :
    h ^ j * x * (h ^ j)⁻¹ ∈ E := by
  induction j generalizing x with
  | zero => simpa using hx
  | succ j ih =>
    have e : h ^ (j + 1) * x * (h ^ (j + 1))⁻¹ = h ^ j * (h * x * h⁻¹) * (h ^ j)⁻¹ := by
      rw [pow_succ]
      group
    rw [e]
    exact ih (hh x hx)

/-- **SR: a semiregular normalizing element** (toolkit T5). Let `E ≤ L` be an abelian subgroup of
a finite group with `ρ x₀ ≠ 1` for some `x₀ ∈ E`, and let `h` normalize `E`
(`h * x * h⁻¹ ∈ E` for `x ∈ E`) such that for `0 < j < e` no nontrivial element of `E` commutes with
`h ^ j`. Then `e ≤ dim W`. -/
theorem le_finrank_of_semiregular [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    [Finite L] (ρ : L →* (W ≃ₗ[K] W)) (E : Subgroup L) (hE : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    {x₀ : L} (hx₀ : x₀ ∈ E) (hρx₀ : ρ x₀ ≠ 1) {h : L} (hh : ∀ x ∈ E, h * x * h⁻¹ ∈ E) {e : ℕ}
    (hsr : ∀ j : ℕ, 0 < j → j < e → ∀ x ∈ E, h ^ j * x = x * h ^ j → x = 1) :
    e ≤ finrank K W := by
  obtain ⟨χ, v, hv0, hv, hχx₀⟩ := exists_weight_ne_one ρ (U := (E : Set L))
    (fun a ha b hb => hE a ha b hb) (fun u _ => isOfFinOrder_of_finite u) hx₀ hρx₀
  have hv' : ∀ u ∈ E, ρ u v = χ u • v := hv
  have hmul : ∀ a ∈ E, ∀ b ∈ E, χ (a * b) = χ a * χ b := fun a ha b hb =>
    weight_mul ρ hv0 (hv' a ha) (hv' b hb) (hv' _ (E.mul_mem ha hb))
  have hinv : ∀ a ∈ E, χ a * χ a⁻¹ = 1 := fun a ha => by
    rw [← hmul a ha _ (E.inv_mem ha), mul_inv_cancel]
    exact weight_one ρ hv0 (hv' 1 E.one_mem)
  -- two powers of `h` giving the same conjugate weight
  have key : ∀ i j : ℕ, i < j → j < e →
      (∀ u ∈ E, χ (h ^ i * u * (h ^ i)⁻¹) = χ (h ^ j * u * (h ^ j)⁻¹)) → False := by
    intro i j hij hje hχ
    obtain ⟨m, rfl⟩ : ∃ m, j = m + i := ⟨j - i, by omega⟩
    have hm0 : 0 < m := by omega
    have hfix : ∀ y ∈ E, χ (h ^ m * y * (h ^ m)⁻¹) = χ y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := exists_conj_eq_of_forall_conj_mem (h := h ^ i)
        (fun x hx => conj_pow_mem_of_forall_conj_mem hh i hx) hy
      rw [hχ x hx]
      congr 1
      rw [pow_add]
      group
    let φ : E → E := fun y => ⟨h ^ m * y * (h ^ m)⁻¹ * (y : L)⁻¹,
      E.mul_mem (conj_pow_mem_of_forall_conj_mem hh m y.2) (E.inv_mem y.2)⟩
    have hφ : Function.Injective φ := by
      intro y y' hyy'
      have h1 : h ^ m * (y : L) * (h ^ m)⁻¹ * (y : L)⁻¹ =
          h ^ m * (y' : L) * (h ^ m)⁻¹ * (y' : L)⁻¹ := congrArg Subtype.val hyy'
      have h2 : h ^ m * ((y' : L)⁻¹ * y) = ((y' : L)⁻¹ * y) * h ^ m := by
        calc h ^ m * ((y' : L)⁻¹ * y)
            = h ^ m * (y' : L)⁻¹ * (h ^ m)⁻¹ * (h ^ m * (y : L) * (h ^ m)⁻¹ * (y : L)⁻¹) *
                y * h ^ m := by group
          _ = h ^ m * (y' : L)⁻¹ * (h ^ m)⁻¹ * (h ^ m * (y' : L) * (h ^ m)⁻¹ * (y' : L)⁻¹) *
                y * h ^ m := by rw [h1]
          _ = ((y' : L)⁻¹ * y) * h ^ m := by group
      have h3 := hsr m hm0 (by omega) _ (E.mul_mem (E.inv_mem y'.2) y.2) h2
      exact Subtype.ext (inv_mul_eq_one.mp h3).symm
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hφ ⟨x₀, hx₀⟩
    have hy' : h ^ m * (y : L) * (h ^ m)⁻¹ * (y : L)⁻¹ = x₀ := congrArg Subtype.val hy
    apply hχx₀
    rw [← hy', hmul _ (conj_pow_mem_of_forall_conj_mem hh m y.2) _ (E.inv_mem y.2),
      hfix y y.2, hinv y y.2]
  have hcard := card_le_finrank_of_conj_weight ρ hv0 hv (ι := Fin e)
    (fun j => (h ^ (j : ℕ))⁻¹)
    (fun j u hu => by rw [inv_inv]; exact conj_pow_mem_of_forall_conj_mem hh j hu) ?_
  · simpa using hcard
  intro i j hij
  simp only [inv_inv] at hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
  · exact key i j h1 j.2 hij
  · exact key j i h1 i.2 fun u hu => (hij u hu).symm

/-- `h ^ j * g * (h ^ j)⁻¹ = g ^ (k ^ j)` when `h * g * h⁻¹ = g ^ k`. -/
theorem conj_pow_eq_pow_pow {g h : L} {k : ℕ} (hk : h * g * h⁻¹ = g ^ k) (j : ℕ) :
    h ^ j * g * (h ^ j)⁻¹ = g ^ (k ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : h ^ (j + 1) * g * (h ^ (j + 1))⁻¹ = h ^ j * (h * g * h⁻¹) * (h ^ j)⁻¹ := by
      rw [pow_succ]
      group
    rw [e, hk, ← conj_pow, ih, ← pow_mul, pow_succ, mul_comm (k ^ j) k]

/-- **PN: an element of prime order and a normalizing element** (toolkit T5). Let `g` have prime
order `p` in a finite group, with `ρ g ≠ 1`, and let `h * g * h⁻¹ = g ^ k`. Then
`orderOf (k : ZMod p) ≤ dim W`. -/
theorem le_finrank_of_conj_eq_pow [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    [Finite L] (ρ : L →* (W ≃ₗ[K] W)) {p : ℕ} [hp : Fact p.Prime] {g : L} (hg : orderOf g = p)
    (hρg : ρ g ≠ 1) {h : L} {k : ℕ} (hk : h * g * h⁻¹ = g ^ k) :
    orderOf (k : ZMod p) ≤ finrank K W := by
  have hgfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  refine le_finrank_of_semiregular ρ (Subgroup.zpowers g) ?_ (Subgroup.mem_zpowers g) hρg
    (h := h) ?_ ?_
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ((Commute.refl g).zpow_zpow i j).eq
  · intro x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← conj_zpow, hk, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers g _
  · intro j hj0 hje x hx hcomm
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, g ^ m = x := by
      have := (hgfin.mem_powers_iff_mem_zpowers).mpr hx
      exact Submonoid.mem_powers_iff _ _ |>.mp this
    have h1 : h ^ j * g ^ m * (h ^ j)⁻¹ = g ^ m := by
      rw [hcomm, mul_inv_cancel_right]
    rw [← conj_pow, conj_pow_eq_pow_pow hk j, ← pow_mul, pow_eq_pow_iff_modEq, hg] at h1
    have h2 : ((k : ZMod p) ^ j - 1) * (m : ZMod p) = 0 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h1
      push_cast at this
      linear_combination this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3) (pow_ne_one_of_lt_orderOf hj0.ne' hje)
    · rw [ZMod.natCast_eq_zero_iff, ← hg] at h3
      exact orderOf_dvd_iff_pow_eq_one.mp h3

/-- **PN for a faithful representation**: if `g` has prime order `p`, `ρ` is injective and
`h * g * h⁻¹ = g ^ k`, then `orderOf (k : ZMod p) ≤ dim W`. -/
theorem le_finrank_of_conj_eq_pow_of_injective [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Finite L] (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {p : ℕ} [hp : Fact p.Prime] {g : L} (hg : orderOf g = p) {h : L} {k : ℕ}
    (hk : h * g * h⁻¹ = g ^ k) : orderOf (k : ZMod p) ≤ finrank K W := by
  refine le_finrank_of_conj_eq_pow ρ hg (fun h1 => ?_) hk
  have hg1 : g = 1 := hρ (h1.trans (map_one ρ).symm)
  rw [hg1, orderOf_one] at hg
  exact hp.out.one_lt.ne hg

end ShortestVectorLIP.Degree
