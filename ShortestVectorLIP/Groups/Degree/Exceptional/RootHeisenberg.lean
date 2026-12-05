import ShortestVectorLIP.Groups.Degree.HeisenbergCover

/-!
# The Heisenberg radical of the highest-root parabolic, from root data (M10 data plan §4)

The uniform argument of `docs/notes/M10-data-plan.md`, §4, for the groups of Lie type, stated for
abstract root data so that it applies to any Steinberg system (for instance
`CFSGCorollary.SteinbergData`, whose conditions (S0) and (S2) are the hypotheses `hadd` and `hcomm`
below, verbatim). Let `x : V → F → X` be root elements, indexed by a set `Φ` of roots in a lattice
`V`, over a finite field `F` of characteristic `p`, with

* (S0) `t ↦ x γ t` additive for `γ ∈ Φ`;
* (S2) `x α s` and `x β t` commute when `α + β ≠ 0` and no positive combination `a • α + b • β`
  (`a, b ≥ 1`) is a root.

Let `f : V →+ ℤ` be a *level* functional (in the applications `f γ = ⟨γ, α̃^∨⟩`, a coordinate in
the basis of simple roots) such that every root has level at most `2` and the only root of level
`2` is the highest root `α₀`. Then the roots of level `1` come in pairs `{γ, α₀ - γ}`, two roots
of positive level commute unless they sum to `α₀`, and `X_{α₀}` is central in the group generated
by the roots of positive level. Choosing one root `γ i` from each of `m` pairs whose commutator
constants `c i` (`[x (α₀ - γ i) s, x (γ i) t] = x α₀ (c i * s * t)`) are nonzero gives the
Heisenberg configuration of the toolkit (T2): `z = x α₀`, the half `x (γ i)` and the partners
`x (α₀ - γ i)`. All root elements are `p`-elements (additivity in characteristic `p`), so they
lift to every central extension whose kernel has order prime to `p` (toolkit T0). Hence:

* `card_mul_pow_le_finrank_of_rootData_of_cover`: with torus elements `h l` scaling `X_{α₀}` by
  distinct nonzero scalars `e l` and normalizing each `X_{γ i}`, every faithful representation of
  every such central extension has dimension at least `|Λ| · |F|^m`;
* `pow_le_finrank_of_rootData_of_cover`: without torus, `|F|^m`;
* `pow_le_finrank_of_rootData_unit_of_cover`: the same, with the commutator constants supplied
  in the form of `CFSGCorollary.SteinbergData.HasUnitCommutatorConstants` (unit constants for
  every pair whose only positive combination that is a root is the sum).

These give the bounds `q^10`, `q^16`, `q^28`, `q^4` and `q(q − 1)` of plan §4 for `E₆`, `E₇`, `E₈`,
`F₄` (four long pairs) and `G₂` (the long pair and a torus); the root-system checks and the
library's Steinberg systems are in `ShortestVectorLIPWithCFSG/Degree/Exceptional/`.

## Main results

* `isPElement_of_additive_charP`: an additive family over a field of characteristic `p` consists
  of `p`-elements.
* `eq_one_and_add_eq_of_level_le_two`: a positive combination `a • α + b • β` of roots of
  positive level that is a root has `a = b = 1` and `α + β = α₀`.
* `card_mul_pow_le_finrank_of_rootData_of_cover`, `pow_le_finrank_of_rootData_of_cover`,
  `pow_le_finrank_of_rootData_unit_of_cover`: the bounds above.

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T2), §4.
-/

namespace ShortestVectorLIP.Degree

open Module

section RootData

/-- **Root elements are `p`-elements in characteristic `p`**: for an additive family
`x : F → X` over a field of characteristic `p`, `x t ^ p = x (p * t) = x 0 = 1`. -/
theorem isPElement_of_additive_charP {X F : Type*} [Group X] [Field F] {p : ℕ} [CharP F p]
    {x : F → X} (hx : ∀ s t, x (s + t) = x s * x t) (t : F) : IsPElement p (x t) := by
  have h0 : x 0 = 1 := by
    have h := hx 0 0
    rw [add_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have hpow : ∀ n : ℕ, x t ^ n = x ((n : F) * t) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, h0]
    | succ n ih => rw [pow_succ, ih, ← hx, Nat.cast_succ, add_mul, one_mul]
  exact ⟨1, by rw [pow_one, hpow, CharP.cast_eq_zero, zero_mul, h0]⟩

variable {V : Type*} [AddCommGroup V]

/-- **Positive combinations of roots of positive level**: if every root has level at most `2`
and `α₀` is the only root of level `2`, then a combination `a • α + b • β` (`a, b ≥ 1`) of two
vectors of level at least `1` that is a root has `a = b = 1` and `α + β = α₀`. -/
theorem eq_one_and_add_eq_of_level_le_two (f : V →+ ℤ) {Φ : Set V} {α₀ : V}
    (hΦ : ∀ β ∈ Φ, f β ≤ 2 ∧ (f β = 2 → β = α₀)) {α β : V} (hα : 1 ≤ f α) (hβ : 1 ≤ f β)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a • α + b • β ∈ Φ) :
    a = 1 ∧ b = 1 ∧ α + β = α₀ := by
  have hf := (hΦ _ h).1
  rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hf
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have h1 : (a : ℤ) + f α - 1 ≤ a * f α := by nlinarith
  have h2 : (b : ℤ) + f β - 1 ≤ b * f β := by nlinarith
  have ha1 : a = 1 := by omega
  have hb1 : b = 1 := by omega
  have hfα : f α = 1 := by omega
  have hfβ : f β = 1 := by omega
  subst ha1 hb1
  rw [one_nsmul, one_nsmul] at h
  refine ⟨rfl, rfl, (hΦ _ h).2 ?_⟩
  rw [map_add, hfα, hfβ]
  norm_num

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The Heisenberg radical of the highest-root parabolic, with a torus, on covers** (plan §4;
toolkit T0 + T2). Let `π : L →* X` be a central extension of a finite group whose kernel has
order prime to `p`, `ρ` a faithful representation of `L` over an algebraically closed field of
characteristic zero, and `x : V → F → X` root elements over a finite field `F` of characteristic
`p` satisfying (S0) (`hadd`) and (S2) (`hcomm`) on the root set `Φ`. Let `f` be a level
functional (every root has level `≤ 2`, only `α₀` has level `2`), `γ : Fin m → V` an injective
family of roots of level `1` with `α₀ - γ i ∈ Φ` and no `γ i + γ j` equal to `α₀`, with nonzero
commutator constants `[x (α₀ - γ i) s, x (γ i) t] = x α₀ (c * s * t)`, and let `h l` (`l ∈ Λ`)
scale `X_{α₀}` by distinct nonzero scalars `e l` and normalize each `X_{γ i}`. If
`x α₀ t₀ ≠ 1`, then `|Λ| · |F|^m ≤ dim W`. -/
theorem card_mul_pow_le_finrank_of_rootData_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {F Λ : Type*} [Field F] [Finite F] [CharP F p] [Finite Λ] {Φ : Set V} {x : V → F → X}
    (hadd : ∀ γ ∈ Φ, ∀ s t : F, x γ (s + t) = x γ s * x γ t)
    (hcomm : ∀ α ∈ Φ, ∀ β ∈ Φ, α + β ≠ 0 →
      (∀ a b : ℕ, 0 < a → 0 < b → a • α + b • β ∉ Φ) → ∀ s t : F, Commute (x α s) (x β t))
    (f : V →+ ℤ) {α₀ : V} (hα₀ : α₀ ∈ Φ) (hf₀ : f α₀ = 2)
    (hΦ : ∀ β ∈ Φ, f β ≤ 2 ∧ (f β = 2 → β = α₀))
    {m : ℕ} (γ : Fin m → V) (hγ : ∀ i, γ i ∈ Φ) (hδ : ∀ i, α₀ - γ i ∈ Φ)
    (hfγ : ∀ i, f (γ i) = 1) (hinj : Function.Injective γ) (hhalf : ∀ i j, γ i + γ j ≠ α₀)
    (hconst : ∀ i, ∃ c : F, c ≠ 0 ∧ ∀ s t : F,
      x (α₀ - γ i) s * x (γ i) t * (x (α₀ - γ i) s)⁻¹ * (x (γ i) t)⁻¹ = x α₀ (c * s * t))
    (h : Λ → X) (e : Λ → F) (he : Function.Injective e) (he0 : ∀ l, e l ≠ 0)
    (hhz : ∀ l t, h l * x α₀ t * (h l)⁻¹ = x α₀ (e l * t))
    (hhx : ∀ l i a, ∃ a', h l * x (γ i) a * (h l)⁻¹ = x (γ i) a')
    {t₀ : F} (hz₀ : x α₀ t₀ ≠ 1) :
    Nat.card Λ * Nat.card F ^ m ≤ finrank K W := by
  choose c hc0 hc using hconst
  have hfδ : ∀ i, f (α₀ - γ i) = 1 := fun i => by rw [map_sub, hf₀, hfγ]; norm_num
  -- two roots of positive level commute unless they sum to `α₀`
  have key : ∀ α ∈ Φ, ∀ β ∈ Φ, 1 ≤ f α → 1 ≤ f β → α + β ≠ α₀ →
      ∀ s t : F, Commute (x α s) (x β t) := by
    intro α hα β hβ hfα hfβ hne s t
    refine hcomm α hα β hβ (fun h0 => ?_) (fun a b ha hb hmem => ?_) s t
    · have h1 := congrArg f h0
      rw [map_add, map_zero] at h1
      omega
    · exact hne (eq_one_and_add_eq_of_level_le_two f hΦ hfα hfβ ha hb hmem).2.2
  have hzx : ∀ t i a, x α₀ t * x (γ i) a = x (γ i) a * x α₀ t := fun t i a =>
    (key α₀ hα₀ (γ i) (hγ i) (by omega) (hfγ i).ge (fun h1 => by
      have h2 := congrArg f h1
      rw [map_add, hfγ] at h2
      omega) t a).eq
  have hxx : ∀ i j a a', x (γ i) a * x (γ j) a' = x (γ j) a' * x (γ i) a := fun i j a a' =>
    (key (γ i) (hγ i) (γ j) (hγ j) (hfγ i).ge (hfγ j).ge (hhalf i j) a a').eq
  have hyz : ∀ i b t, x (α₀ - γ i) b * x α₀ t = x α₀ t * x (α₀ - γ i) b := fun i b t =>
    (key (α₀ - γ i) (hδ i) α₀ hα₀ (hfδ i).ge (by omega) (fun h1 => by
      have h2 := congrArg f h1
      rw [map_add, hfδ] at h2
      omega) b t).eq
  have hyx : ∀ i j b a, j ≠ i → x (α₀ - γ j) b * x (γ i) a = x (γ i) a * x (α₀ - γ j) b := by
    intro i j b a hji
    refine (key (α₀ - γ j) (hδ j) (γ i) (hγ i) (hfδ j).ge (hfγ i).ge (fun h1 => ?_) b a).eq
    have h2 : γ i - γ j = 0 := by
      calc γ i - γ j = (α₀ - γ j + γ i) - α₀ := by abel
        _ = 0 := by rw [h1, sub_self]
    exact hji (hinj (sub_eq_zero.mp h2)).symm
  have hyxi : ∀ i b a, x (α₀ - γ i) b * x (γ i) a * (x (α₀ - γ i) b)⁻¹ =
      x (γ i) a * x α₀ (AddMonoidHom.mulLeft (c i * a) b) := by
    intro i b a
    have h1 := hc i b a
    rw [mul_inv_eq_iff_eq_mul] at h1
    rw [h1, hzx, AddMonoidHom.coe_mulLeft, mul_right_comm (c i) b a]
  have hβ : ∀ i (b : F), b ≠ 0 →
      Function.Surjective fun a : F => AddMonoidHom.mulLeft (c i * a) b := by
    intro i b hb t
    refine ⟨t * (c i * b)⁻¹, ?_⟩
    simp only [AddMonoidHom.coe_mulLeft]
    field_simp [hc0 i, hb]
  have key2 := card_mul_prod_card_le_finrank_of_heisenberg_torus_of_cover hπ ρ hρ
    (n := m) (M := fun _ => F) (N := fun _ => F) (x α₀) (fun i a => x (γ i) a)
    (fun i b => x (α₀ - γ i) b) (fun i a => AddMonoidHom.mulLeft (c i * a)) (fun l => (h l)⁻¹)
    e (fun t => isPElement_of_additive_charP (hadd α₀ hα₀) t)
    (fun i a => isPElement_of_additive_charP (hadd (γ i) (hγ i)) a)
    (fun i b => isPElement_of_additive_charP (hadd (α₀ - γ i) (hδ i)) b)
    (hadd α₀ hα₀) hzx hxx hyz hyx hyxi hβ he he0
    (fun l t => by rw [inv_inv]; exact hhz l t)
    (fun l i a => by simp only [inv_inv]; exact hhx l i a) hz₀
  simpa only [Fin.prod_const] using key2

/-- **The Heisenberg radical of the highest-root parabolic, on covers** (plan §4, configuration
(H)): `card_mul_pow_le_finrank_of_rootData_of_cover` without torus, `|F|^m ≤ dim W`. -/
theorem pow_le_finrank_of_rootData_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {F : Type*} [Field F] [Finite F] [CharP F p] {Φ : Set V} {x : V → F → X}
    (hadd : ∀ γ ∈ Φ, ∀ s t : F, x γ (s + t) = x γ s * x γ t)
    (hcomm : ∀ α ∈ Φ, ∀ β ∈ Φ, α + β ≠ 0 →
      (∀ a b : ℕ, 0 < a → 0 < b → a • α + b • β ∉ Φ) → ∀ s t : F, Commute (x α s) (x β t))
    (f : V →+ ℤ) {α₀ : V} (hα₀ : α₀ ∈ Φ) (hf₀ : f α₀ = 2)
    (hΦ : ∀ β ∈ Φ, f β ≤ 2 ∧ (f β = 2 → β = α₀))
    {m : ℕ} (γ : Fin m → V) (hγ : ∀ i, γ i ∈ Φ) (hδ : ∀ i, α₀ - γ i ∈ Φ)
    (hfγ : ∀ i, f (γ i) = 1) (hinj : Function.Injective γ) (hhalf : ∀ i j, γ i + γ j ≠ α₀)
    (hconst : ∀ i, ∃ c : F, c ≠ 0 ∧ ∀ s t : F,
      x (α₀ - γ i) s * x (γ i) t * (x (α₀ - γ i) s)⁻¹ * (x (γ i) t)⁻¹ = x α₀ (c * s * t))
    {t₀ : F} (hz₀ : x α₀ t₀ ≠ 1) :
    Nat.card F ^ m ≤ finrank K W := by
  have key := card_mul_pow_le_finrank_of_rootData_of_cover hπ ρ hρ hadd hcomm f hα₀ hf₀ hΦ γ
    hγ hδ hfγ hinj hhalf hconst (fun _ : Unit => (1 : X)) (fun _ => (1 : F))
    (fun a b _ => Subsingleton.elim a b) (fun _ => one_ne_zero) (fun _ t => by simp)
    (fun _ i a => ⟨a, by simp⟩) hz₀
  simpa using key

/-- **The Heisenberg bound with unit commutator constants** (the form of
`CFSGCorollary.SteinbergData.HasUnitCommutatorConstants`): if for all roots `α, β` with `α + β`
the only positive combination that is a root, `[x α s, x β t] = x (α + β) (c * s * t)` with a
unit `c`, then `pow_le_finrank_of_rootData_of_cover` applies to every half `γ` of level `1`. -/
theorem pow_le_finrank_of_rootData_unit_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {F : Type*} [Field F] [Finite F] [CharP F p] {Φ : Set V} {x : V → F → X}
    (hadd : ∀ γ ∈ Φ, ∀ s t : F, x γ (s + t) = x γ s * x γ t)
    (hcomm : ∀ α ∈ Φ, ∀ β ∈ Φ, α + β ≠ 0 →
      (∀ a b : ℕ, 0 < a → 0 < b → a • α + b • β ∉ Φ) → ∀ s t : F, Commute (x α s) (x β t))
    (hunit : ∀ α ∈ Φ, ∀ β ∈ Φ, α + β ∈ Φ →
      (∀ a b : ℕ, 0 < a → 0 < b → a • α + b • β ∈ Φ → a = 1 ∧ b = 1) →
      ∃ c : Fˣ, ∀ s t : F, x α s * x β t * (x α s)⁻¹ * (x β t)⁻¹ = x (α + β) (c * s * t))
    (f : V →+ ℤ) {α₀ : V} (hα₀ : α₀ ∈ Φ) (hf₀ : f α₀ = 2)
    (hΦ : ∀ β ∈ Φ, f β ≤ 2 ∧ (f β = 2 → β = α₀))
    {m : ℕ} (γ : Fin m → V) (hγ : ∀ i, γ i ∈ Φ) (hδ : ∀ i, α₀ - γ i ∈ Φ)
    (hfγ : ∀ i, f (γ i) = 1) (hinj : Function.Injective γ) (hhalf : ∀ i j, γ i + γ j ≠ α₀)
    {t₀ : F} (hz₀ : x α₀ t₀ ≠ 1) :
    Nat.card F ^ m ≤ finrank K W := by
  refine pow_le_finrank_of_rootData_of_cover hπ ρ hρ hadd hcomm f hα₀ hf₀ hΦ γ hγ hδ hfγ hinj
    hhalf (fun i => ?_) hz₀
  have hfδ : f (α₀ - γ i) = 1 := by rw [map_sub, hf₀, hfγ]; norm_num
  have hsum : α₀ - γ i + γ i = α₀ := sub_add_cancel α₀ (γ i)
  obtain ⟨c, hc⟩ := hunit (α₀ - γ i) (hδ i) (γ i) (hγ i) (by rw [hsum]; exact hα₀)
    (fun a b ha hb hmem => by
      obtain ⟨h1, h2, -⟩ := eq_one_and_add_eq_of_level_le_two f hΦ hfδ.ge (hfγ i).ge ha hb
        hmem
      exact ⟨h1, h2⟩)
  refine ⟨c, c.ne_zero, fun s t => ?_⟩
  rw [hc s t, hsum]

end RootData

end ShortestVectorLIP.Degree
