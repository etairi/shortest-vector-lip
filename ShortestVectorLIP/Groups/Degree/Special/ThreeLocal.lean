import ShortestVectorLIP.Groups.Degree.Frobenius
import ShortestVectorLIP.Groups.Degree.Extraspecial
import ShortestVectorLIP.Groups.Degree.Lifting
import ShortestVectorLIP.Groups.Degree.Transport

/-!
# Degree bounds from a `3`-local configuration `3³:13` and `3^{1+4}` (M10 data plan §5, D5)

Two configurations of `3`-elements in a group `X` bound the degrees of the faithful irreducible
complex representations of all finite perfect central extensions `π : L →* X`, with no
information on the Schur multiplier of `X`:

* **`3³:13`** (`IsCubeThirteen e h A`): `e₀, e₁, e₂` commute, have order dividing `3` and
  generate an elementary abelian group `E` of order `27` (the products
  `cubeElt e v = e₀^{v₀} e₁^{v₁} e₂^{v₂}` are `≠ 1` for `v ≠ 0`), and `h` with `h¹³ = 1`
  normalizes `E`, acting by the matrix `A` (`h eᵢ h⁻¹ = cubeElt e (A i)`) without fixed points.
  The affine Frobenius lemma (toolkit T7, `orderOf (3 : ZMod 13) = 3`) gives `13 ≤ dim W` for
  every cover (`IsCubeThirteen.thirteen_le_finrank`, `IsCubeThirteen.degreeBound`).
* **`3^{1+4}` with an element inverting the center** (`IsExtraspecialThree q z t M`): `qᵢ` and
  `z` of order dividing `3`, `z ≠ 1` central in `⟨q⟩`, commutators `qᵢ⁻¹ qⱼ⁻¹ qᵢ qⱼ = z^{Mᵢⱼ}`
  with `M` invertible over `𝔽₃`, and `t z t⁻¹ = z²`. For covers whose kernel has order prime to
  `3` the configuration lifts (toolkit T0) and the extraspecial bound (toolkit T6) gives
  `2 · 3² = 18 ≤ dim W` (`IsExtraspecialThree.eighteen_le_finrank_of_cover`).
* **Both together** (`degreeBound_fifteen_of_threeLocal`): `DegreeBound X 15`. If `3` divides
  `|ker π|`, the center lemma (toolkit T4) gives `3 ∣ dim W`, and `13 ≤ dim W` forces
  `15 ≤ dim W`; otherwise `18 ≤ dim W`.

This is the certificate for `²E₆(2)` (needed degree `15`) and, with the first part only, for
`F₄(2)` (needed degree `10`); the elements live in `F₄(2) ≤ ²E₆(2)`: the non-toral `3³` with
normalizer `3³:SL₃(3)` (inside `L₄(3) ≤ F₄(2)`), and in that normalizer `3^{1+4} = 3³:3²`
(the transvections with a common center).

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T4, T6, T7), §5 (rows `F₄(2)`, `²E₆(2)`);
  `docs/notes/M10-phase0b.md`, item 3; `docs/notes/CF-special-c-handoff.md`.
-/

namespace ShortestVectorLIP.Degree

open Module

section Cube

variable {X : Type*} [Group X]

/-- The element `e₀^{v₀} e₁^{v₁} e₂^{v₂}` with coordinates `v ∈ 𝔽₃³`. -/
def cubeElt (e : Fin 3 → X) (v : Fin 3 → ZMod 3) : X :=
  e 0 ^ (v 0).val * e 1 ^ (v 1).val * e 2 ^ (v 2).val

/-- The vector `v₀ • A₀ + v₁ • A₁ + v₂ • A₂` (the image of `v` under the linear map with
`eᵢ ↦ Aᵢ`). -/
def cubeLin (A : Fin 3 → Fin 3 → ZMod 3) (v : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  v 0 • A 0 + v 1 • A 1 + v 2 • A 2

theorem pow_eq_pow_mod_three {x : X} (hx : x ^ 3 = 1) (n : ℕ) : x ^ n = x ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hx, one_pow, mul_one]

theorem pow_val_add_zmod_three {x : X} (hx : x ^ 3 = 1) (a b : ZMod 3) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod_three hx, pow_add]

theorem cubeElt_zero (e : Fin 3 → X) : cubeElt e 0 = 1 := by
  simp [cubeElt]

/-- `cubeElt` is additive when the `eᵢ` commute and have order dividing `3`. -/
theorem cubeElt_add {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) (v w : Fin 3 → ZMod 3) :
    cubeElt e (v + w) = cubeElt e v * cubeElt e w := by
  have hcp : ∀ i j (m n : ℕ), Commute (e i ^ m) (e j ^ n) :=
    fun i j m n => Commute.pow_pow (hc i j) m n
  simp only [cubeElt, Pi.add_apply, pow_val_add_zmod_three (h3 _)]
  set a₀ := e 0 ^ (v 0).val
  set a₁ := e 1 ^ (v 1).val
  set a₂ := e 2 ^ (v 2).val
  set b₀ := e 0 ^ (w 0).val
  set b₁ := e 1 ^ (w 1).val
  set b₂ := e 2 ^ (w 2).val
  have h20 : Commute a₂ b₀ := hcp 2 0 _ _
  have h10 : Commute a₁ b₀ := hcp 1 0 _ _
  have h21 : Commute a₂ b₁ := hcp 2 1 _ _
  calc a₀ * b₀ * (a₁ * b₁) * (a₂ * b₂) = a₀ * (b₀ * a₁) * b₁ * a₂ * b₂ := by group
    _ = a₀ * (a₁ * b₀) * b₁ * a₂ * b₂ := by rw [h10.eq]
    _ = a₀ * a₁ * b₀ * (b₁ * a₂) * b₂ := by group
    _ = a₀ * a₁ * b₀ * (a₂ * b₁) * b₂ := by rw [h21.eq]
    _ = a₀ * a₁ * (b₀ * a₂) * b₁ * b₂ := by group
    _ = a₀ * a₁ * (a₂ * b₀) * b₁ * b₂ := by rw [h20.eq]
    _ = a₀ * a₁ * a₂ * (b₀ * b₁ * b₂) := by group

theorem cubeElt_nsmul {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) (v : Fin 3 → ZMod 3) (n : ℕ) :
    cubeElt e (n • v) = cubeElt e v ^ n := by
  induction n with
  | zero => rw [zero_smul, cubeElt_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, cubeElt_add hc h3, ih, pow_succ]

theorem cubeElt_smul {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) (a : ZMod 3) (v : Fin 3 → ZMod 3) :
    cubeElt e (a • v) = cubeElt e v ^ a.val := by
  rw [← cubeElt_nsmul hc h3, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]

theorem cubeElt_neg {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) (v : Fin 3 → ZMod 3) :
    cubeElt e (-v) = (cubeElt e v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← cubeElt_add hc h3, neg_add_cancel, cubeElt_zero]

theorem cubeElt_pow_three {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) (v : Fin 3 → ZMod 3) : cubeElt e v ^ 3 = 1 := by
  rw [← cubeElt_nsmul hc h3, show (3 • v : Fin 3 → ZMod 3) = 0 by
    funext i; simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    exact mul_eq_zero_of_left rfl _, cubeElt_zero]

/-- Conjugation by `h` acts on `cubeElt e` through `cubeLin A` when `h eᵢ h⁻¹ = cubeElt e (A i)`. -/
theorem conj_cubeElt {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) {h : X} {A : Fin 3 → Fin 3 → ZMod 3}
    (hA : ∀ i, h * e i * h⁻¹ = cubeElt e (A i)) (v : Fin 3 → ZMod 3) :
    h * cubeElt e v * h⁻¹ = cubeElt e (cubeLin A v) := by
  rw [cubeLin, cubeElt_add hc h3, cubeElt_add hc h3, cubeElt_smul hc h3, cubeElt_smul hc h3,
    cubeElt_smul hc h3, ← hA, ← hA, ← hA, conj_pow, conj_pow, conj_pow, cubeElt]
  group

theorem cubeElt_injective {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) (hinj : ∀ v, cubeElt e v = 1 → v = 0) :
    Function.Injective (cubeElt e) := by
  intro v w hvw
  have h1 : cubeElt e (v - w) = 1 := by
    rw [sub_eq_add_neg, cubeElt_add hc h3, cubeElt_neg hc h3, hvw, mul_inv_cancel]
  exact sub_eq_zero.mp (hinj _ h1)

/-- The subgroup `{cubeElt e v}` generated by commuting `e₀, e₁, e₂` of order dividing `3`. -/
def cubeSubgroup {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) : Subgroup X where
  carrier := Set.range (cubeElt e)
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, cubeElt_add hc h3 v w⟩
  one_mem' := ⟨0, cubeElt_zero e⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨-v, cubeElt_neg hc h3 v⟩

theorem mem_cubeSubgroup {e : Fin 3 → X} {hc : ∀ i j, e i * e j = e j * e i}
    {h3 : ∀ i, e i ^ 3 = 1} {x : X} : x ∈ cubeSubgroup hc h3 ↔ ∃ v, cubeElt e v = x :=
  Iff.rfl

theorem natCard_cubeSubgroup {e : Fin 3 → X} (hc : ∀ i j, e i * e j = e j * e i)
    (h3 : ∀ i, e i ^ 3 = 1) (hinj : ∀ v, cubeElt e v = 1 → v = 0) :
    Nat.card (cubeSubgroup hc h3) = 3 ^ 3 := by
  change Nat.card (Set.range (cubeElt e)) = 3 ^ 3
  rw [← Nat.card_congr (Equiv.ofInjective _ (cubeElt_injective hc h3 hinj)),
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **The `3³:13` configuration**: commuting `e₀, e₁, e₂` of order dividing `3` generating a
group of order `27`, normalized by `h` with `h¹³ = 1` acting by `A` without fixed points. -/
structure IsCubeThirteen (e : Fin 3 → X) (h : X) (A : Fin 3 → Fin 3 → ZMod 3) : Prop where
  comm : ∀ i j, e i * e j = e j * e i
  cube : ∀ i, e i ^ 3 = 1
  inj : ∀ v, cubeElt e v = 1 → v = 0
  conj : ∀ i, h * e i * h⁻¹ = cubeElt e (A i)
  fix : ∀ v, cubeLin A v = v → v = 0
  pow_thirteen : h ^ 13 = 1

theorem map_cubeElt {Y : Type*} [Group Y] (f : X →* Y) (e : Fin 3 → X) (v : Fin 3 → ZMod 3) :
    f (cubeElt e v) = cubeElt (fun i => f (e i)) v := by
  simp [cubeElt]

/-- `IsCubeThirteen` is preserved by injective homomorphisms. -/
theorem IsCubeThirteen.map {Y : Type*} [Group Y] {e : Fin 3 → X} {h : X}
    {A : Fin 3 → Fin 3 → ZMod 3} (hC : IsCubeThirteen e h A) (f : X →* Y)
    (hf : Function.Injective f) : IsCubeThirteen (fun i => f (e i)) (f h) A where
  comm i j := by rw [← map_mul, ← map_mul, hC.comm]
  cube i := by rw [← map_pow, hC.cube, map_one]
  inj v hv := hC.inj v (hf (by rw [map_cubeElt, hv, map_one]))
  conj i := by rw [← map_inv, ← map_mul, ← map_mul, hC.conj, map_cubeElt]
  fix := hC.fix
  pow_thirteen := by rw [← map_pow, hC.pow_thirteen, map_one]

/-- `IsCubeThirteen` can be checked on the image under an injective homomorphism. -/
theorem IsCubeThirteen.of_map {Y : Type*} [Group Y] {e : Fin 3 → X} {h : X}
    {A : Fin 3 → Fin 3 → ZMod 3} (f : X →* Y) (hf : Function.Injective f)
    (hC : IsCubeThirteen (fun i => f (e i)) (f h) A) : IsCubeThirteen e h A where
  comm i j := hf (by rw [map_mul, map_mul, hC.comm])
  cube i := hf (by rw [map_pow, hC.cube, map_one])
  inj v hv := hC.inj v (by rw [← map_cubeElt, hv, map_one])
  conj i := hf (by rw [map_mul, map_mul, map_inv, hC.conj, map_cubeElt])
  fix := hC.fix
  pow_thirteen := hf (by rw [map_pow, hC.pow_thirteen, map_one])

theorem orderOf_three_zmod_thirteen : orderOf (3 : ZMod 13) = 3 :=
  orderOf_eq_prime (by decide) (by decide)

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]

/-- **`3³:13` bounds every cover by `13`** (toolkit T7): for a surjective `π : L →* X` with
central kernel and a faithful irreducible representation of the finite group `L`. -/
theorem IsCubeThirteen.thirteen_le_finrank [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    [Finite L] {e : Fin 3 → X} {h : X} {A : Fin 3 → Fin 3 → ZMod 3}
    (hC : IsCubeThirteen e h A) {π : L →* X} (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    (hirr : HM16.IsIrreducibleLin ρ.range) : 13 ≤ finrank K W := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  set E := cubeSubgroup hC.comm hC.cube
  refine le_finrank_of_affineFrobenius_of_orderOf hπ hker ρ hρ hirr E ?_ (r := 3) (k := 3)
    ?_ (natCard_cubeSubgroup hC.comm hC.cube hC.inj) (by decide) (h := h) ?_ ?_
    hC.pow_thirteen orderOf_three_zmod_thirteen
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [← cubeElt_add hC.comm hC.cube, ← cubeElt_add hC.comm hC.cube, add_comm]
  · rintro _ ⟨v, rfl⟩
    exact cubeElt_pow_three hC.comm hC.cube v
  · rintro _ ⟨v, rfl⟩
    exact ⟨cubeLin A v, (conj_cubeElt hC.comm hC.cube hC.conj v).symm⟩
  · rintro _ ⟨v, rfl⟩ hv
    have h1 : h * cubeElt e v * h⁻¹ = cubeElt e v := by rw [hv, mul_inv_cancel_right]
    rw [conj_cubeElt hC.comm hC.cube hC.conj] at h1
    rw [hC.fix v (cubeElt_injective hC.comm hC.cube hC.inj h1), cubeElt_zero]

/-- **`DegreeBound X 13` from `3³:13`** (toolkit T7), for every cover, with no information on the
Schur multiplier of `X`. -/
theorem IsCubeThirteen.degreeBound {e : Fin 3 → X} {h : X} {A : Fin 3 → Fin 3 → ZMod 3}
    (hC : IsCubeThirteen e h A) : DegreeBound X 13 :=
  fun _ _ _ _ _ hπ hker _ _ _ _ ρ hρ hirr => hC.thirteen_le_finrank hπ hker ρ hρ hirr

end Cube

section Extraspecial

variable {X : Type*} [Group X]

/-- **`3^{1+4}` with an element inverting its center**: `q₀, …, q₃` and `z ≠ 1` of order dividing
`3`, `z` commuting with every `qᵢ`, `qᵢ⁻¹ qⱼ⁻¹ qᵢ qⱼ = z^{Mᵢⱼ}` with `M` invertible, and
`t z t⁻¹ = z²`. -/
structure IsExtraspecialThree (q : Fin 4 → X) (z t : X) (M : Matrix (Fin 4) (Fin 4) (ZMod 3)) :
    Prop where
  q_cube : ∀ i, q i ^ 3 = 1
  z_cube : z ^ 3 = 1
  z_ne_one : z ≠ 1
  comm_z : ∀ i, q i * z = z * q i
  comm : ∀ i j, (q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ (M i j).val
  det : IsUnit M.det
  inv : t * z * t⁻¹ = z ^ 2

/-- `IsExtraspecialThree` is preserved by injective homomorphisms. -/
theorem IsExtraspecialThree.map {Y : Type*} [Group Y] {q : Fin 4 → X} {z t : X}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (hQ : IsExtraspecialThree q z t M) (f : X →* Y)
    (hf : Function.Injective f) : IsExtraspecialThree (fun i => f (q i)) (f z) (f t) M where
  q_cube i := by rw [← map_pow, hQ.q_cube, map_one]
  z_cube := by rw [← map_pow, hQ.z_cube, map_one]
  z_ne_one hz := hQ.z_ne_one (hf (by rw [hz, map_one]))
  comm_z i := by rw [← map_mul, ← map_mul, hQ.comm_z]
  comm i j := by
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, hQ.comm, map_pow]
  det := hQ.det
  inv := by rw [← map_inv, ← map_mul, ← map_mul, hQ.inv, map_pow]

/-- `IsExtraspecialThree` can be checked on the image under an injective homomorphism. -/
theorem IsExtraspecialThree.of_map {Y : Type*} [Group Y] {q : Fin 4 → X} {z t : X}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (f : X →* Y) (hf : Function.Injective f)
    (hQ : IsExtraspecialThree (fun i => f (q i)) (f z) (f t) M) :
    IsExtraspecialThree q z t M where
  q_cube i := hf (by rw [map_pow, hQ.q_cube, map_one])
  z_cube := hf (by rw [map_pow, hQ.z_cube, map_one])
  z_ne_one hz := hQ.z_ne_one (by rw [hz, map_one])
  comm_z i := hf (by rw [map_mul, map_mul, hQ.comm_z])
  comm i j := hf (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hQ.comm, map_pow])
  det := hQ.det
  inv := hf (by rw [map_mul, map_mul, map_inv, hQ.inv, map_pow])

theorem isPElement_three_of_pow {x : X} (hx : x ^ 3 = 1) : IsPElement 3 x :=
  ⟨1, by rw [pow_one, hx]⟩

variable {L : Type*} [Group L] {π : L →* X}

/-- The lift of an element of order dividing `3` inverts like the element itself. -/
theorem pLift_inv_of_pow_three (hπ : IsCoprimeCentralExt π 3) {x : X} (hx : x ^ 3 = 1) :
    pLift π 3 x⁻¹ = (pLift π 3 x)⁻¹ := by
  have hxp : IsPElement 3 x := isPElement_three_of_pow hx
  have hp1 : pLift π 3 x ^ 3 = 1 := by rw [← pLift_pow hπ hxp, hx, pLift_one hπ]
  have e : x⁻¹ = x ^ 2 := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ]
    exact hx
  have e' : (pLift π 3 x)⁻¹ = pLift π 3 x ^ 2 := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ]
    exact hp1
  rw [e, e', pLift_pow hπ hxp]

theorem orderOf_two_zmod_three : orderOf (2 : ZMod 3) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

/-- **`3^{1+4}` with an inverting element bounds the covers of order prime to `3` by `18`**
(toolkits T0 and T6): the configuration lifts to `L`, and the extraspecial bound gives
`orderOf (2 : ZMod 3) · 3² = 18 ≤ dim W`. -/
theorem IsExtraspecialThree.eighteen_le_finrank_of_cover [Finite L] {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {q : Fin 4 → X} {z t : X}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (hQ : IsExtraspecialThree q z t M)
    (hπ : IsCoprimeCentralExt π 3) (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    18 ≤ finrank ℂ W := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hqp : ∀ i, IsPElement 3 (q i) := fun i => isPElement_three_of_pow (hQ.q_cube i)
  have hzp : IsPElement 3 z := isPElement_three_of_pow hQ.z_cube
  set q' : Fin (2 * 2) → L := fun i => pLift π 3 (q i)
  set z' : L := pLift π 3 z
  obtain ⟨t', ht'⟩ := hπ.surjective t
  have hz : orderOf z' = 3 := by
    rw [orderOf_pLift hπ hzp]
    exact orderOf_eq_prime hQ.z_cube hQ.z_ne_one
  have hzq : ∀ i, q' i * z' = z' * q' i := fun i =>
    commute_pLift hπ (hqp i) hzp (hQ.comm_z i)
  have hq : ∀ i j, (q' i)⁻¹ * (q' j)⁻¹ * q' i * q' j = z' ^ (M i j).val := by
    intro i j
    have hinvp : ∀ k, IsPElement 3 (q k)⁻¹ := fun k => (hqp k).inv
    have hyw : Commute (q j)⁻¹ (z ^ (M i j).val) :=
      ((Commute.inv_left (hQ.comm_z j)).pow_right _)
    obtain ⟨-, hl⟩ := pLift_commutatorElement hπ (hinvp i) (hinvp j)
      (by rw [inv_inv, inv_inv]; exact hQ.comm i j) hyw
    simp only [q', z']
    rw [← pLift_pow hπ hzp, ← hl, pLift_inv_of_pow_three hπ (hQ.q_cube i),
      pLift_inv_of_pow_three hπ (hQ.q_cube j), inv_inv, inv_inv]
  have hρz : ρ z' ≠ 1 := by
    intro h1
    exact pLift_ne_one hπ hzp hQ.z_ne_one (hρ (h1.trans (map_one ρ).symm))
  have hk : t' * z' * t'⁻¹ = z' ^ 2 := by
    have h1 := pLift_conj hπ hzp t'
    rw [ht', hQ.inv, pLift_pow hπ hzp] at h1
    exact h1.symm
  have key := mul_pow_le_finrank_of_commMatrix ρ (m := 2) (r := 3) (q := q') hz hzq
    (M := M) hq hQ.det hρz (h := t') (k := 2) hk
  have h2 : orderOf ((2 : ℕ) : ZMod 3) = 2 := orderOf_two_zmod_three
  rw [h2] at key
  simpa using key

end Extraspecial

section Combined

variable {X : Type*} [Group X]

/-- **`DegreeBound X 15` from `3³:13` and `3^{1+4}` with an inverting element**, for every cover:
if `3` divides the kernel, the center lemma (T4) gives `3 ∣ dim W` and T7 gives `13 ≤ dim W`;
otherwise T0 + T6 give `18 ≤ dim W`. No information on the Schur multiplier is needed. -/
theorem degreeBound_fifteen_of_threeLocal {e : Fin 3 → X} {h : X}
    {A : Fin 3 → Fin 3 → ZMod 3} (hC : IsCubeThirteen e h A) {q : Fin 4 → X} {z t : X}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 3)} (hQ : IsExtraspecialThree q z t M) :
    DegreeBound X 15 := by
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ hirr
  by_cases hc : Nat.Coprime 3 (Nat.card π.ker)
  · exact (by norm_num : 15 ≤ 18).trans (hQ.eighteen_le_finrank_of_cover ⟨hπ, hker, hc⟩ ρ hρ)
  · have h13 := hC.thirteen_le_finrank hπ hker ρ hρ hirr
    have hdvd : 3 ∣ Nat.card π.ker := (Nat.Prime.dvd_iff_not_coprime Nat.prime_three).mpr hc
    have h3 : 3 ∣ finrank ℂ W :=
      hdvd.trans ((Subgroup.card_dvd_of_le hker).trans (natCard_center_dvd_finrank ρ hρ hirr))
    obtain ⟨c, hcW⟩ := h3
    omega

end Combined

end ShortestVectorLIP.Degree
