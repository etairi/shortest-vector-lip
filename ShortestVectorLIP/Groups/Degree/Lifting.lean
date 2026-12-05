import Mathlib

/-!
# Lifting `p`-elements through a central extension of order prime to `p` (toolkit T0)

Let `π : L → X` be a surjective homomorphism of groups whose kernel is central and has finite
order prime to `p` (`IsCoprimeCentralExt π p`; for a cover `L` of a simple group `X` of Lie type in
characteristic `p`, the generic part of the multiplier is prime to `p`). Every `p`-element `x` of
`X` (`IsPElement p x`: `x ^ p ^ n = 1` for some `n`) has a unique `p`-element preimage
`pLift π p x` (`docs/notes/M10-data-plan.md`, §2, item T0), and all relations among `p`-elements
that the group-theoretic arguments use lift:

* `pLift_conj`: `pLift (π h * x * (π h)⁻¹) = h * pLift x * h⁻¹` for every `h : L`;
* `commute_pLift`: commuting `p`-elements have commuting lifts;
* `pLift_mul`: `pLift (x * y) = pLift x * pLift y` for commuting `p`-elements;
* `pLift_conj_eq_mul`: `y * x * y⁻¹ = x * w` with `w` commuting with `x` lifts to
  `ỹ * x̃ * ỹ⁻¹ = x̃ * w̃` (the Heisenberg relations of `Groups/Degree/Heisenberg.lean`);
* `pLift_commutatorElement`: `x * y * x⁻¹ * y⁻¹ = w` with `w` commuting with `y` lifts;
* `pLift_add`: an additive family `t ↦ x t` of `p`-elements lifts to an additive family;
* `pLift_pow`: `pLift (x ^ k) = pLift x ^ k`;
* `orderOf_pLift`: orders are preserved, so an element of order `p` lifts to one of order `p`.

The lift of `x` is `g ^ (N * B)` for any preimage `g`, where `N = |ker π|` and
`p ^ a * A + N * B = 1` (Bezout); uniqueness holds because a `p`-element of `ker π` is trivial.

## References

* `docs/notes/M10-data-plan.md`, §2 (T0), §4 (covers with center prime to `p`).
-/

namespace ShortestVectorLIP.Degree

/-- `g` is a `p`-element: `g ^ p ^ n = 1` for some `n`. -/
def IsPElement (p : ℕ) {G : Type*} [Monoid G] (g : G) : Prop :=
  ∃ n : ℕ, g ^ p ^ n = 1

section PElement

variable {G H : Type*} [Group G] [Group H] {p : ℕ}

theorem isPElement_one : IsPElement p (1 : G) := ⟨0, one_pow _⟩

theorem IsPElement.map {g : G} (hg : IsPElement p g) (f : G →* H) : IsPElement p (f g) := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, by rw [← map_pow, hn, map_one]⟩

theorem IsPElement.inv {g : G} (hg : IsPElement p g) : IsPElement p g⁻¹ := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

theorem IsPElement.pow {g : G} (hg : IsPElement p g) (k : ℕ) : IsPElement p (g ^ k) := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]⟩

theorem IsPElement.conj {g : G} (hg : IsPElement p g) (h : G) : IsPElement p (h * g * h⁻¹) := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, by rw [conj_pow, hn, mul_one, mul_inv_cancel]⟩

theorem pow_prime_pow_add_eq_one {g : G} {n : ℕ} (hn : g ^ p ^ n = 1) (m : ℕ) :
    g ^ p ^ (n + m) = 1 := by
  rw [_root_.pow_add, pow_mul, hn, one_pow]

/-- A product of two commuting `p`-elements is a `p`-element. -/
theorem IsPElement.mul_of_commute {g h : G} (hg : IsPElement p g) (hh : IsPElement p h)
    (hc : Commute g h) : IsPElement p (g * h) := by
  obtain ⟨m, hm⟩ := hg
  obtain ⟨n, hn⟩ := hh
  refine ⟨m + n, ?_⟩
  rw [hc.mul_pow, pow_prime_pow_add_eq_one hm n, add_comm, pow_prime_pow_add_eq_one hn m,
    one_mul]

/-- A `p`-element whose order also divides a number prime to `p` is trivial. -/
theorem IsPElement.eq_one_of_pow_eq_one {g : G} (hg : IsPElement p g) {N : ℕ}
    (hN : g ^ N = 1) (hcop : Nat.Coprime p N) : g = 1 := by
  obtain ⟨n, hn⟩ := hg
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one hN)
  rw [(Nat.Coprime.pow_left n hcop).gcd_eq_one] at h1
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)

end PElement

variable {L X : Type*} [Group L] [Group X]

/-- **A central extension of order prime to `p`**: `π` is surjective, its kernel is central and
has order prime to `p`. -/
structure IsCoprimeCentralExt (π : L →* X) (p : ℕ) : Prop where
  surjective : Function.Surjective π
  ker_le_center : π.ker ≤ Subgroup.center L
  coprime : Nat.Coprime p (Nat.card π.ker)

variable {π : L →* X} {p : ℕ}

/-- Elements of the kernel satisfy `k ^ |ker π| = 1`. -/
theorem pow_natCard_ker_eq_one {k : L} (hk : k ∈ π.ker) : k ^ Nat.card π.ker = 1 := by
  have h := pow_card_eq_one' (G := π.ker) (x := ⟨k, hk⟩)
  exact congrArg Subtype.val h

/-- **Uniqueness of `p`-element lifts.** -/
theorem eq_of_isPElement_of_map_eq (hπ : IsCoprimeCentralExt π p) {g₁ g₂ : L}
    (h₁ : IsPElement p g₁) (h₂ : IsPElement p g₂) (h : π g₁ = π g₂) : g₁ = g₂ := by
  have hc : g₁⁻¹ * g₂ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have hcen := Subgroup.mem_center_iff.mp (hπ.ker_le_center hc)
  have hcomm : Commute g₁⁻¹ g₂ := by
    have e : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
    change g₁⁻¹ * g₂ = g₂ * g₁⁻¹
    conv_rhs => rw [e]
    rw [mul_assoc, ← hcen g₁⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have h1 := (h₁.inv.mul_of_commute h₂ hcomm).eq_one_of_pow_eq_one
    (pow_natCard_ker_eq_one hc) hπ.coprime
  exact (inv_mul_eq_one.mp h1)

/-- **Existence of `p`-element lifts.** -/
theorem exists_isPElement_lift (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x) :
    ∃ g : L, π g = x ∧ IsPElement p g := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨g, rfl⟩ := hπ.surjective x
  set N := Nat.card π.ker with hN
  have hcop : Nat.Coprime (p ^ a) N := Nat.Coprime.pow_left a hπ.coprime
  have hbez := Nat.gcd_eq_gcd_ab (p ^ a) N
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set A := Nat.gcdA (p ^ a) N
  set B := Nat.gcdB (p ^ a) N
  have hk : g ^ (p ^ a) ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow, ha]
  have hkN : (g ^ (p ^ a)) ^ N = 1 := pow_natCard_ker_eq_one hk
  refine ⟨g ^ ((N : ℤ) * B), ?_, a, ?_⟩
  · have e : (N : ℤ) * B = 1 - ((p ^ a : ℕ) : ℤ) * A := by linarith
    rw [map_zpow, e, zpow_sub, zpow_one, zpow_mul, zpow_natCast, ha, one_zpow, inv_one, mul_one]
  · have e : (N : ℤ) * B * ((p ^ a : ℕ) : ℤ) = ((p ^ a * N : ℕ) : ℤ) * B := by
      push_cast
      ring
    rw [← zpow_natCast, ← zpow_mul, e, zpow_mul, zpow_natCast, pow_mul, hkN, one_zpow]

open Classical in
/-- **The `p`-element lift** of `x`: the unique `p`-element of `L` mapping to `x` if `x` is a
`p`-element (and `1` otherwise). -/
noncomputable def pLift (π : L →* X) (p : ℕ) (x : X) : L :=
  if h : ∃ g : L, π g = x ∧ IsPElement p g then h.choose else 1

theorem pLift_spec (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x) :
    π (pLift π p x) = x ∧ IsPElement p (pLift π p x) := by
  have h := exists_isPElement_lift hπ hx
  rw [pLift, dite_eq_left h]
  exact h.choose_spec

theorem map_pLift (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x) :
    π (pLift π p x) = x :=
  (pLift_spec hπ hx).1

theorem isPElement_pLift (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x) :
    IsPElement p (pLift π p x) :=
  (pLift_spec hπ hx).2

/-- Any `p`-element preimage of `x` is `pLift π p x`. -/
theorem eq_pLift (hπ : IsCoprimeCentralExt π p) {g : L} (hg : IsPElement p g) :
    g = pLift π p (π g) :=
  eq_of_isPElement_of_map_eq hπ hg (isPElement_pLift hπ (hg.map π))
    (map_pLift hπ (hg.map π)).symm

theorem pLift_one (hπ : IsCoprimeCentralExt π p) : pLift π p (1 : X) = 1 := by
  have := eq_pLift hπ (isPElement_one (G := L))
  rw [map_one] at this
  exact this.symm

theorem pLift_ne_one (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x)
    (hx1 : x ≠ 1) : pLift π p x ≠ 1 := by
  intro h
  apply hx1
  rw [← map_pLift hπ hx, h, map_one]

/-- **Conjugation lifts**: `pLift (π h * x * (π h)⁻¹) = h * pLift x * h⁻¹` for every `h : L`. -/
theorem pLift_conj (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x) (h : L) :
    pLift π p (π h * x * (π h)⁻¹) = h * pLift π p x * h⁻¹ := by
  have h1 := eq_pLift hπ ((isPElement_pLift hπ hx).conj h)
  rw [map_mul, map_mul, map_inv, map_pLift hπ hx] at h1
  exact h1.symm

/-- **Commuting `p`-elements have commuting lifts.** -/
theorem commute_pLift (hπ : IsCoprimeCentralExt π p) {x y : X} (hx : IsPElement p x)
    (hy : IsPElement p y) (hxy : Commute x y) : Commute (pLift π p x) (pLift π p y) := by
  have h1 := pLift_conj hπ hy (pLift π p x)
  rw [map_pLift hπ hx, show x * y * x⁻¹ = y by rw [hxy.eq, mul_inv_cancel_right]] at h1
  change pLift π p x * pLift π p y = pLift π p y * pLift π p x
  calc pLift π p x * pLift π p y = (pLift π p x * pLift π p y * (pLift π p x)⁻¹) * pLift π p x :=
        by group
    _ = pLift π p y * pLift π p x := by rw [← h1]

/-- **Products of commuting `p`-elements lift.** -/
theorem pLift_mul (hπ : IsCoprimeCentralExt π p) {x y : X} (hx : IsPElement p x)
    (hy : IsPElement p y) (hxy : Commute x y) :
    pLift π p (x * y) = pLift π p x * pLift π p y := by
  have h1 := eq_pLift hπ ((isPElement_pLift hπ hx).mul_of_commute (isPElement_pLift hπ hy)
    (commute_pLift hπ hx hy hxy))
  rw [map_mul, map_pLift hπ hx, map_pLift hπ hy] at h1
  exact h1.symm

/-- **The Heisenberg relation lifts**: if `x`, `y` are `p`-elements with `y * x * y⁻¹ = x * w` and
`w` commutes with `x`, then `w` is a `p`-element and
`pLift y * pLift x * (pLift y)⁻¹ = pLift x * pLift w`. -/
theorem pLift_conj_eq_mul (hπ : IsCoprimeCentralExt π p) {x y w : X} (hx : IsPElement p x)
    (hy : IsPElement p y) (hyx : y * x * y⁻¹ = x * w) (hxw : Commute x w) :
    IsPElement p w ∧
      pLift π p y * pLift π p x * (pLift π p y)⁻¹ = pLift π p x * pLift π p w := by
  have hw : IsPElement p w := by
    have e : w = x⁻¹ * (y * x * y⁻¹) := by rw [hyx, inv_mul_cancel_left]
    rw [e]
    refine hx.inv.mul_of_commute (hx.conj y) ?_
    rw [hyx]
    exact (Commute.refl x).inv_left.mul_right hxw.inv_left
  refine ⟨hw, ?_⟩
  have h1 := pLift_conj hπ hx (pLift π p y)
  rw [map_pLift hπ hy, hyx, pLift_mul hπ hx hw hxw] at h1
  exact h1.symm

/-- **The commutator relation lifts**: if `x`, `y` are `p`-elements with
`x * y * x⁻¹ * y⁻¹ = w` and `w` commutes with `y`, then `w` is a `p`-element and the lifts satisfy
`x̃ * ỹ * x̃⁻¹ * ỹ⁻¹ = w̃`. -/
theorem pLift_commutatorElement (hπ : IsCoprimeCentralExt π p) {x y w : X}
    (hx : IsPElement p x) (hy : IsPElement p y) (hxy : x * y * x⁻¹ * y⁻¹ = w)
    (hyw : Commute y w) :
    IsPElement p w ∧ pLift π p x * pLift π p y * (pLift π p x)⁻¹ * (pLift π p y)⁻¹ =
      pLift π p w := by
  have hconj : x * y * x⁻¹ = w * y := by rw [← hxy, inv_mul_cancel_right]
  have hw : IsPElement p w := by
    have e : w = (x * y * x⁻¹) * y⁻¹ := hxy.symm
    rw [e]
    refine (hy.conj x).mul_of_commute hy.inv ?_
    rw [hconj]
    exact hyw.symm.mul_left (Commute.refl y) |>.inv_right
  refine ⟨hw, ?_⟩
  have h1 := pLift_conj hπ hy (pLift π p x)
  rw [map_pLift hπ hx, hconj, pLift_mul hπ hw hy hyw.symm] at h1
  rw [← h1, mul_inv_cancel_right]

/-- **Powers lift**: `pLift (x ^ k) = pLift x ^ k` for a `p`-element `x`. -/
theorem pLift_pow (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x) (k : ℕ) :
    pLift π p (x ^ k) = pLift π p x ^ k := by
  have h1 := eq_pLift hπ ((isPElement_pLift hπ hx).pow k)
  rw [map_pow, map_pLift hπ hx] at h1
  exact h1.symm

/-- **Additive families of `p`-elements lift to additive families.** -/
theorem pLift_add (hπ : IsCoprimeCentralExt π p) {F : Type*} [AddCommMagma F] (x : F → X)
    (hadd : ∀ s t, x (s + t) = x s * x t) (hp : ∀ t, IsPElement p (x t)) (s t : F) :
    pLift π p (x (s + t)) = pLift π p (x s) * pLift π p (x t) := by
  have hc : Commute (x s) (x t) := by
    change x s * x t = x t * x s
    rw [← hadd, ← hadd, add_comm]
  rw [hadd, pLift_mul hπ (hp s) (hp t) hc]

/-- **Orders are preserved**: `orderOf (pLift x) = orderOf x` for a `p`-element `x`. -/
theorem orderOf_pLift (hπ : IsCoprimeCentralExt π p) {x : X} (hx : IsPElement p x) :
    orderOf (pLift π p x) = orderOf x := by
  have h1 : orderOf x ∣ orderOf (pLift π p x) := by
    have := orderOf_map_dvd π (pLift π p x)
    rwa [map_pLift hπ hx] at this
  refine Nat.dvd_antisymm ?_ h1
  apply orderOf_dvd_of_pow_eq_one
  have hk : pLift π p x ^ orderOf x ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow, map_pLift hπ hx, pow_orderOf_eq_one]
  obtain ⟨n, hn⟩ := isPElement_pLift hπ hx
  refine IsPElement.eq_one_of_pow_eq_one ⟨n, ?_⟩ (pow_natCard_ker_eq_one hk) hπ.coprime
  rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]

end ShortestVectorLIP.Degree
