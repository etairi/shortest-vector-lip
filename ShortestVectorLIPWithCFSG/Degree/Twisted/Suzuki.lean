import CFSGCorollary.LieType.Twisted.Suzuki.TwoGenerated
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Torus
import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIP.Groups.Degree.Twisted.Torus
import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# Degree bounds for the Suzuki groups `²B₂(q) = Sz(q)` (M10 data plan §4, row `²B₂`)

`DegreeBound` for TauCeti's catalog groups `suzuki m = Sz(q)`, `q = 2^(2m+1)`, with the bound
`q − 1` (`degSuzuki q`, `Groups/Degree/Arith/Formulas.lean`), configuration (R) of the plan: the
center `{u(0, t)}` of the Suzuki `2`-group (TauCeti's `TauCeti.Suzuki.unipotent m 0 t` in
`TauCeti.suzukiGroup m ≤ GL₄(F)`, `F = GF(2^(2m+1))`) is an additive family of involutions, and
the torus element `h(κ)` (`TauCeti.Suzuki.torus m κ`) conjugates `u(0, t)` to `u(0, κ^(-θ) t)`,
`θ = 2^(m+1)` (`TauCeti.Suzuki.torus_mul_unipotent_mul_torus_inv`). Since `κ ↦ κ^θ` is injective,
the conjugates of a nontrivial weight are indexed by `Fˣ`, and toolkit T0 + T1
(`card_le_finrank_of_root_torus_of_cover`) gives `q − 1` for every central extension of order
prime to `2`.

The catalog group is isomorphic to `TauCeti.suzukiGroup m`
(`CFSGCorollary.Suzuki.lieTypeGroupEquivSuzukiGroup`), and its Schur multiplier is trivial except
for `Sz(8)` (`2²`; `coprime_natCard_hopfMultiplier_suzuki`).

## Main results

* `sub_one_le_finrank_suzuki_of_cover`: the bound on `TauCeti.suzukiGroup m` for central
  extensions of odd order.
* `degreeBound_suzuki_all` (`m ≠ 1`):
  `DegreeBound (CFSGIndex.lie ⟨suzuki m, hv⟩).Group (degSuzuki (2 ^ (2 * m + 1)))`.
* `le_finrank_suzuki_of_coprime_ker`: the same bound for every central extension of the catalog
  group whose kernel has odd order, for every `m` (for `Sz(8)` this covers the trivial cover only;
  the covers with even center are left to the special-group package, plan §5).

## References

* `docs/notes/M10-data-plan.md`, §4 (row `²B₂`), §5 (row `Sz(8)`).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti
open TauCeti.Suzuki (unipotent torus)

variable (m : ℕ)

/-- The center of the Suzuki `2`-group: `t ↦ u(0, t)`. -/
noncomputable def suzukiZ (t : GaloisField 2 (2 * m + 1)) : ↥(TauCeti.suzukiGroup m) :=
  ⟨unipotent m 0 t, TauCeti.Suzuki.unipotent_mem_suzukiGroup 0 t⟩

/-- The torus element `h(κ)`. -/
noncomputable def suzukiH (κ : (GaloisField 2 (2 * m + 1))ˣ) : ↥(TauCeti.suzukiGroup m) :=
  ⟨torus m κ, TauCeti.Suzuki.torus_mem_suzukiGroup m κ⟩

theorem suzukiZ_add (s t : GaloisField 2 (2 * m + 1)) :
    suzukiZ m (s + t) = suzukiZ m s * suzukiZ m t := by
  apply Subtype.ext
  change unipotent m 0 (s + t) = unipotent m 0 s * unipotent m 0 t
  rw [TauCeti.Suzuki.unipotent_mul_unipotent, zero_add, zero_mul, add_zero]

theorem isPElement_suzukiZ (t : GaloisField 2 (2 * m + 1)) : IsPElement 2 (suzukiZ m t) := by
  refine ⟨1, ?_⟩
  rw [pow_one, sq, ← suzukiZ_add, CharTwo.add_self_eq_zero]
  apply Subtype.ext
  exact TauCeti.Suzuki.unipotent_zero_zero m

theorem suzukiZ_one_ne_one : suzukiZ m 1 ≠ 1 := by
  intro h
  have h' : unipotent m 0 (1 : GaloisField 2 (2 * m + 1)) = 1 := congrArg Subtype.val h
  rw [TauCeti.Suzuki.unipotent_eq_one_iff] at h'
  exact one_ne_zero h'.2

/-- The torus scales the center: `h(κ)⁻¹ u(0, t) h(κ) = u(0, κ^θ t)`, `θ = 2^(m+1)`. -/
theorem suzukiH_inv_mul_suzukiZ_mul_suzukiH (κ : (GaloisField 2 (2 * m + 1))ˣ)
    (t : GaloisField 2 (2 * m + 1)) :
    (suzukiH m κ)⁻¹ * suzukiZ m t * suzukiH m κ =
      suzukiZ m ((κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1) * t) := by
  apply Subtype.ext
  change (torus m κ)⁻¹ * unipotent m 0 t * torus m κ = unipotent m 0 _
  have h := TauCeti.Suzuki.torus_mul_unipotent_mul_torus_inv m κ⁻¹ 0 t
  rw [map_inv, inv_inv] at h
  rw [h]
  congr 1
  · ring
  · rw [Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul]
    ring

/-- **The degree bound for the central extensions of odd order of `Sz(2^(2m+1))`** (plan §4,
row `²B₂`, configuration (R)): every faithful representation has dimension at least `q − 1`. -/
theorem sub_one_le_finrank_suzuki_of_cover {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [IsAlgClosed K] [CharZero K] [FiniteDimensional K W] {L : Type*} [Group L]
    [Finite L] {π : L →* ↥(TauCeti.suzukiGroup m)} (hπ : IsCoprimeCentralExt π 2)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) :
    2 ^ (2 * m + 1) - 1 ≤ finrank K W := by
  have hinj : Function.Injective fun κ : (GaloisField 2 (2 * m + 1))ˣ =>
      (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1) := by
    intro κ μ h
    have h' : iterateFrobenius (GaloisField 2 (2 * m + 1)) 2 (m + 1) κ =
        iterateFrobenius (GaloisField 2 (2 * m + 1)) 2 (m + 1) μ := by
      rw [iterateFrobenius_def, iterateFrobenius_def]
      exact h
    exact Units.ext ((iterateFrobenius (GaloisField 2 (2 * m + 1)) 2 (m + 1)).injective h')
  have key := card_le_finrank_of_root_torus_of_cover hπ ρ hρ (suzukiZ m) (suzukiH m)
    (fun κ => (κ : GaloisField 2 (2 * m + 1)) ^ 2 ^ (m + 1)) (isPElement_suzukiZ m)
    (suzukiZ_add m) hinj (fun κ => pow_ne_zero _ κ.ne_zero)
    (suzukiH_inv_mul_suzukiZ_mul_suzukiH m) (suzukiZ_one_ne_one m)
  rwa [Nat.card_units, GaloisField.card 2 (2 * m + 1) (by omega)] at key

/-- **`DegreeBound` for the Suzuki groups `Sz(2^(2m+1))`, `m ≠ 1`** (plan §4, row `²B₂`): every
faithful irreducible complex representation of every finite perfect central extension of the
catalog group has dimension at least `q − 1 = degSuzuki q`. -/
theorem degreeBound_suzuki_all (hv : (LieTypeIndex.suzuki m).Valid) (h1 : m ≠ 1) :
    DegreeBound (CFSGIndex.lie ⟨.suzuki m, hv⟩).Group (degSuzuki (2 ^ (2 * m + 1))) :=
  degreeBound_of_coprime_hopfMultiplier_of_mulEquiv
    (coprime_natCard_hopfMultiplier_suzuki m hv h1)
    (CFSGCorollary.Suzuki.lieTypeGroupEquivSuzukiGroup hv)
    fun _ _ _ _ hπ _ _ _ _ ρ hρ => sub_one_le_finrank_suzuki_of_cover m hπ ρ hρ

/-- **`Sz(2^(2m+1))`, central extensions with kernel of odd order** (for `Sz(8)`, plan §5): every
faithful complex representation of a finite central extension of the catalog group whose kernel
has odd order has dimension at least `degSuzuki q = q − 1`. -/
theorem le_finrank_suzuki_of_coprime_ker (hv : (LieTypeIndex.suzuki m).Valid) {L : Type}
    [Group L] [Finite L] (π : L →* (CFSGIndex.lie ⟨.suzuki m, hv⟩).Group)
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    (hcop : Nat.Coprime 2 (Nat.card π.ker)) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    degSuzuki (2 ^ (2 * m + 1)) ≤ finrank ℂ W :=
  sub_one_le_finrank_suzuki_of_cover m
    ((⟨hπ, hker, hcop⟩ : IsCoprimeCentralExt π 2).comp_mulEquiv
      (CFSGCorollary.Suzuki.lieTypeGroupEquivSuzukiGroup hv)) ρ hρ

end ShortestVectorLIP.Degree
