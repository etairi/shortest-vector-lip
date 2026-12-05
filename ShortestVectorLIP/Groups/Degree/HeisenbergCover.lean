import ShortestVectorLIP.Groups.Degree.Heisenberg
import ShortestVectorLIP.Groups.Degree.Lifting

/-!
# The Heisenberg lemma on covers (M10 data plan, toolkit T0 + T2)

The Heisenberg lemma with the torus option (`card_mul_prod_card_le_finrank_of_heisenberg_torus`,
`Groups/Degree/Heisenberg.lean`) for data given in a quotient: let `π : L →* X` be a central
extension whose kernel has order prime to `p` (`IsCoprimeCentralExt π p`), and let the families
`z`, `x i`, `y i` of the Heisenberg lemma be families of `p`-elements of `X`, with torus elements
`h l ∈ X`. Then every faithful representation of `L` has dimension at least `|Λ| · ∏ |N i|`
(`card_mul_prod_card_le_finrank_of_heisenberg_torus_of_cover`).

This is how the bound for a group of Lie type in characteristic `p` reaches all its perfect
central extensions whose center has order prime to `p` (`docs/notes/M10-data-plan.md`, §4, "T0
lifts everything to covers whose center is prime to `p`"): the root elements are `p`-elements,
their unique `p`-element lifts (`pLift`, toolkit T0) satisfy the same relations, and the torus
elements are lifted arbitrarily (conjugation by a lift does not depend on the choice, since the
kernel is central).

The case without pairs (`n = 0`) is the root-group-and-torus bound (R) of the plan
(`card_le_finrank_of_root_torus_of_cover`): `|Λ| ≤ dim W`.

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T2), §4.
-/

namespace ShortestVectorLIP.Degree

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Conjugating the `p`-element lift of `w` by a lift `g` of `h`:
`g⁻¹ * pLift w * g = pLift (h⁻¹ * w * h)`. -/
theorem inv_mul_pLift_mul_eq {L X : Type*} [Group L] [Group X] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) {w : X} (hw : IsPElement p w) {g : L} {h : X}
    (hg : π g = h) : g⁻¹ * pLift π p w * g = pLift π p (h⁻¹ * w * h) := by
  have h1 := pLift_conj hπ hw g⁻¹
  simp only [map_inv, hg, inv_inv] at h1
  exact h1.symm

/-- **The Heisenberg lemma with the torus option, on covers** (toolkit T0 + T2). Let
`π : L →* X` be a central extension with kernel of order prime to `p`, and let `ρ` be a faithful
representation of `L`. Data in `X`: an additive family `z : F → X` over a field `F`, families
`x i : M i → X`, `y i : N i → X` (`i : Fin n`, `N i` finite additive groups) of `p`-elements, with
`z` and all `x i` pairwise commuting, `y i` commuting with `z` and with `x j` for `j ≠ i`, and
`y i b * x i a * (y i b)⁻¹ = x i a * z (β i a b)` with `a ↦ β i a b` surjective for `b ≠ 0`;
torus elements `h l` with `(h l)⁻¹ * z t * h l = z (c l * t)` (`c` injective, nonzero) mapping
each `x i a` to some `x i a'`. If `z t₀ ≠ 1`, then `|Λ| · ∏ |N i| ≤ dim W`. -/
theorem card_mul_prod_card_le_finrank_of_heisenberg_torus_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {F Λ : Type*} [Field F] [Finite Λ] {n : ℕ} {M N : Fin n → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Finite (N i)]
    (z : F → X) (x : ∀ i, M i → X) (y : ∀ i, N i → X) (β : ∀ i, M i → N i →+ F)
    (h : Λ → X) (c : Λ → F)
    (hzp : ∀ t, IsPElement p (z t)) (hxp : ∀ i a, IsPElement p (x i a))
    (hyp : ∀ i b, IsPElement p (y i b))
    (hz : ∀ s t, z (s + t) = z s * z t)
    (hzx : ∀ t i a, z t * x i a = x i a * z t)
    (hxx : ∀ i j a a', x i a * x j a' = x j a' * x i a)
    (hyz : ∀ i b t, y i b * z t = z t * y i b)
    (hyx : ∀ i j b a, j ≠ i → y j b * x i a = x i a * y j b)
    (hyxi : ∀ i b a, y i b * x i a * (y i b)⁻¹ = x i a * z (β i a b))
    (hβ : ∀ i b, b ≠ 0 → Function.Surjective fun a => β i a b)
    (hc : Function.Injective c) (hc0 : ∀ l, c l ≠ 0)
    (hhz : ∀ l t, (h l)⁻¹ * z t * h l = z (c l * t))
    (hhx : ∀ l i a, ∃ a', (h l)⁻¹ * x i a * h l = x i a')
    {t₀ : F} (hz₀ : z t₀ ≠ 1) :
    Nat.card Λ * ∏ i, Nat.card (N i) ≤ finrank K W := by
  choose g hg using fun l => hπ.surjective (h l)
  refine card_mul_prod_card_le_finrank_of_heisenberg_torus ρ (fun t => pLift π p (z t))
    (fun i a => pLift π p (x i a)) (fun i b => pLift π p (y i b)) β g c
    (fun s t => pLift_add hπ z hz hzp s t)
    (fun t i a => (commute_pLift hπ (hzp t) (hxp i a) (hzx t i a)).eq)
    (fun i j a a' => (commute_pLift hπ (hxp i a) (hxp j a') (hxx i j a a')).eq)
    (fun i b t => (commute_pLift hπ (hyp i b) (hzp t) (hyz i b t)).eq)
    (fun i j b a hji => (commute_pLift hπ (hyp j b) (hxp i a) (hyx i j b a hji)).eq)
    (fun i b a => (pLift_conj_eq_mul hπ (hxp i a) (hyp i b) (hyxi i b a)
      (hzx (β i a b) i a).symm).2)
    hβ hc hc0 (fun l t => ?_) (fun l i a => ?_) (t₀ := t₀) ?_
  · rw [inv_mul_pLift_mul_eq hπ (hzp t) (hg l), hhz]
  · obtain ⟨a', ha'⟩ := hhx l i a
    rw [inv_mul_pLift_mul_eq hπ (hxp i a) (hg l), ha']
    exact Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, a', rfl⟩))
  · intro h1
    exact pLift_ne_one hπ (hzp t₀) hz₀ (hρ (h1.trans (map_one ρ).symm))

/-- **The root-group-and-torus bound on covers** (plan §4, "(R)"; toolkit T0 + T1): for a
central extension `π : L →* X` with kernel of order prime to `p`, an additive family
`z : F → X` of `p`-elements with `z t₀ ≠ 1`, and elements `h l ∈ X` (`l ∈ Λ`) with
`(h l)⁻¹ * z t * h l = z (c l * t)`, `c` injective with nonzero values, every faithful
representation of `L` has dimension at least `|Λ|`. -/
theorem card_le_finrank_of_root_torus_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {F Λ : Type*} [Field F] [Finite Λ] (z : F → X) (h : Λ → X) (c : Λ → F)
    (hzp : ∀ t, IsPElement p (z t)) (hz : ∀ s t, z (s + t) = z s * z t)
    (hc : Function.Injective c) (hc0 : ∀ l, c l ≠ 0)
    (hhz : ∀ l t, (h l)⁻¹ * z t * h l = z (c l * t)) {t₀ : F} (hz₀ : z t₀ ≠ 1) :
    Nat.card Λ ≤ finrank K W := by
  have key := card_mul_prod_card_le_finrank_of_heisenberg_torus_of_cover hπ ρ hρ
    (n := 0) (M := fun _ => Unit) (N := fun _ => Unit) z (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ => 0) h c hzp (fun i => i.elim0) (fun i => i.elim0) hz (fun _ i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) hc hc0 hhz (fun _ i => i.elim0) hz₀
  simpa using key

end ShortestVectorLIP.Degree
