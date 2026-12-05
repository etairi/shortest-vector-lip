import ShortestVectorLIP.Groups.Degree.Weights
import ShortestVectorLIP.Groups.Degree.Lifting

/-!
# Three commuting root groups with independent torus weights (M10 data plan §5, D5)

A weight argument (toolkit T1) for three pairwise commuting root groups `x i : (F, +) → L`
(`i : Fin 3`, `F` a finite field with `q ≥ 4` elements) and torus elements `t s` acting on them
by scalars, `t s · x i a · (t s)⁻¹ = x i (w i s · a)`, whose weights are pairwise independent
(`s ↦ (w i s, w j s)` is onto `Fˣ × Fˣ` for `i ≠ j`). For a faithful representation over an
algebraically closed field of characteristic zero, take for each `i` a common eigenvector of the
root elements whose weight is nontrivial on the `i`-th root group. If one of these weights is
nontrivial on two root groups, its torus conjugates give `(q − 1)²` distinct weights; otherwise
the three torus orbits are disjoint and give `3 (q − 1)` distinct weights. Either way

  `3 (q − 1) ≤ dim W`  (`three_mul_card_sub_one_le_finrank_of_rootTorus`),

and the same holds for every central extension of order prime to the characteristic, by lifting
the root elements (toolkit T0, `three_mul_card_sub_one_le_finrank_of_rootTorus_of_cover`).

This is the certificate for `²F₄(8)` (`q = 8`, `3 · 7 = 21 ≥ 15 = R₆₀`), where one root group
with its torus gives only `q − 1 = 7` (plan §4, row `²F₄`); the three root groups are
`X_β = {x_β(c) x_{β*}(c²)}` for the long roots `β = (1,0,0,0), (1,1,2,2), (2,3,4,2)` of `F₄`.

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T1), §5 (row `²F₄(8)`);
  `docs/notes/CF-special-c-handoff.md`.
-/

namespace ShortestVectorLIP.Degree

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]
  {F : Type*} [Field F]

/-- **Scaling separates a nontrivial additive character**: if `ψ : F → K` is nowhere zero,
`ψ (a + b) = ψ a * ψ b`, `ψ c ≠ 1`, and `ψ (l * a) = ψ (m * a)` for all `a`, then `l = m`. -/
theorem eq_of_forall_addChar_mul_eq {ψ : F → K} (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b)
    (hψ0 : ∀ a, ψ a ≠ 0) {c : F} (hc : ψ c ≠ 1) {l m : F} (h : ∀ a, ψ (l * a) = ψ (m * a)) :
    l = m := by
  by_contra hlm
  have hsub : ∀ a, ψ ((l - m) * a) = 1 := by
    intro a
    have h1 := hψ ((l - m) * a) (m * a)
    rw [← add_mul, sub_add_cancel, h] at h1
    exact (mul_eq_right₀ (hψ0 (m * a))).mp h1.symm
  apply hc
  have := hsub ((l - m)⁻¹ * c)
  rwa [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hlm), one_mul] at this

/-- **Independence from trivial joint kernels**: if `f, g : A →* B` are homomorphisms of finite
groups with `|A| = |B|²` and `f s = g s = 1` only for `s = 1`, then `s ↦ (f s, g s)` is onto. -/
theorem exists_map_eq_of_ker_eq_one {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hcard : Nat.card A = Nat.card B * Nat.card B) (f g : A →* B)
    (hk : ∀ s, f s = 1 → g s = 1 → s = 1) (l m : B) : ∃ s, f s = l ∧ g s = m := by
  have hinj : Function.Injective (f.prod g) := by
    rw [injective_iff_map_eq_one]
    intro s hs
    exact hk s (congrArg Prod.fst hs) (congrArg Prod.snd hs)
  have hbij := hinj.bijective_of_nat_card_le (by rw [Nat.card_prod, hcard])
  obtain ⟨s, hs⟩ := hbij.2 (l, m)
  exact ⟨s, congrArg Prod.fst hs, congrArg Prod.snd hs⟩

/-- **Three root groups with independent torus weights** (toolkit T1): for a faithful
representation of `L`, `3 (q − 1) ≤ dim W`. -/
theorem three_mul_card_sub_one_le_finrank_of_rootTorus [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Fintype F] (hq : 4 ≤ Fintype.card F) (ρ : L →* (W ≃ₗ[K] W))
    (hρ : Function.Injective ρ) (x : Fin 3 → F → L)
    (hadd : ∀ i a b, x i (a + b) = x i a * x i b)
    (hcomm : ∀ i j a b, x i a * x j b = x j b * x i a) (hne : ∀ i, x i 1 ≠ 1)
    {T : Type*} (t : T → L) (w : Fin 3 → T → Fˣ)
    (ht : ∀ s i a, t s * x i a * (t s)⁻¹ = x i ((w i s : F) * a))
    (hind : ∀ i j, i ≠ j → ∀ l m : Fˣ, ∃ s, w i s = l ∧ w j s = m) :
    3 * (Fintype.card F - 1) ≤ finrank K W := by
  classical
  set U : Set L := {u | ∃ i a, x i a = u} with hUdef
  have hx0 : ∀ i, x i 0 = 1 := fun i => by
    have h := hadd i 0 0
    rw [add_zero] at h
    exact left_eq_mul.mp h
  have hU : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a := by
    rintro _ ⟨i, a, rfl⟩ _ ⟨j, b, rfl⟩
    exact hcomm i j a b
  have hpow : ∀ i a (n : ℕ), x i a ^ n = x i ((n : F) * a) := by
    intro i a n
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hx0]
    | succ n ih => rw [pow_succ, ih, ← hadd, Nat.cast_succ, add_one_mul]
  have hfin : ∀ u ∈ U, IsOfFinOrder u := by
    rintro _ ⟨i, a, rfl⟩
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card F, Fintype.card_pos, ?_⟩
    rw [hpow, FiniteField.cast_card_eq_zero, zero_mul, hx0]
  have htinv : ∀ s i a, (t s)⁻¹ * x i a * t s = x i ((w i s : F)⁻¹ * a) := by
    intro s i a
    have h := ht s i ((w i s : F)⁻¹ * a)
    rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul] at h
    rw [← h]
    group
  have hsU : ∀ s, ∀ u ∈ U, (t s)⁻¹ * u * t s ∈ U := by
    rintro s _ ⟨i, a, rfl⟩
    exact ⟨i, _, (htinv s i a).symm⟩
  -- a weight nontrivial on the `i`-th root group, for each `i`
  have hweight : ∀ i, ∃ (χ : L → K) (v : W), v ≠ 0 ∧ (∀ u ∈ U, ρ u v = χ u • v) ∧
      χ (x i 1) ≠ 1 := fun i =>
    exists_weight_ne_one ρ hU hfin ⟨i, 1, rfl⟩
      (fun h1 => hne i (hρ (h1.trans (map_one ρ).symm)))
  choose χ v hv0 hv hχ using hweight
  -- additivity and nonvanishing of the characters `a ↦ χ m (x i a)`
  have hψ : ∀ m i a b, χ m (x i (a + b)) = χ m (x i a) * χ m (x i b) := by
    intro m i a b
    rw [hadd]
    exact weight_mul ρ (hv0 m) (hv m _ ⟨i, a, rfl⟩) (hv m _ ⟨i, b, rfl⟩)
      (by rw [← hadd]; exact hv m _ ⟨i, a + b, rfl⟩)
  have hψ0 : ∀ m i a, χ m (x i a) ≠ 0 := fun m i a =>
    weight_ne_zero ρ (hv0 m) (hv m _ ⟨i, a, rfl⟩)
  -- the conjugate weights on a root group
  have hconj : ∀ m s i a, χ m ((t s)⁻¹ * x i a * t s) = χ m (x i ((w i s : F)⁻¹ * a)) :=
    fun m s i a => by rw [htinv]
  -- scaling by distinct units gives distinct conjugate weights
  have hsep : ∀ m i (c : F), χ m (x i c) ≠ 1 → ∀ s s' : T,
      (∀ a, χ m ((t s)⁻¹ * x i a * t s) = χ m ((t s')⁻¹ * x i a * t s')) → w i s = w i s' := by
    intro m i c hc s s' h
    have h' : ((w i s : F))⁻¹ = ((w i s' : F))⁻¹ := by
      refine eq_of_forall_addChar_mul_eq (hψ m i) (hψ0 m i) hc fun a => ?_
      rw [← hconj, ← hconj]
      exact h a
    exact Units.ext (inv_injective h')
  have hq1 : 3 ≤ Fintype.card F - 1 := by omega
  by_cases hA : ∃ m j, m ≠ j ∧ ∃ c, χ m (x j c) ≠ 1
  · -- a weight nontrivial on two root groups: `(q − 1)²` conjugates
    obtain ⟨m, j, hmj, c, hc⟩ := hA
    choose s hs using hind m j hmj
    have key := card_le_finrank_of_conj_weight ρ (hv0 m) (hv m) (ι := Fˣ × Fˣ)
      (fun p => t (s p.1 p.2)) (fun p => hsU _) (by
        rintro ⟨l, n⟩ ⟨l', n'⟩ h
        have h1 := hsep m m 1 (hχ m) (s l n) (s l' n') fun a => h _ ⟨m, a, rfl⟩
        have h2 := hsep m j c hc (s l n) (s l' n') fun a => h _ ⟨j, a, rfl⟩
        rw [(hs l n).1, (hs l' n').1] at h1
        rw [(hs l n).2, (hs l' n').2] at h2
        rw [h1, h2])
    rw [Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card] at key
    calc 3 * (Fintype.card F - 1) ≤ (Fintype.card F - 1) * (Fintype.card F - 1) :=
          Nat.mul_le_mul_right _ hq1
      _ ≤ finrank K W := key
  · -- three disjoint torus orbits of size `q − 1`
    push Not at hA
    have hind' : ∀ m (l : Fˣ), ∃ s, w m s = l := fun m l => by
      obtain ⟨s, hs, -⟩ := hind m (m + 1) (by fin_cases m <;> decide) l 1
      exact ⟨s, hs⟩
    choose s hs using hind'
    let φ : Fin 3 × Fˣ → U → K := fun p u => χ p.1 ((t (s p.1 p.2))⁻¹ * u * t (s p.1 p.2))
    have hφ : Function.Injective φ := by
      rintro ⟨m, l⟩ ⟨m', l'⟩ h
      have hpt : ∀ i a, φ (m, l) ⟨x i a, ⟨i, a, rfl⟩⟩ = φ (m', l') ⟨x i a, ⟨i, a, rfl⟩⟩ :=
        fun i a => congrFun h _
      by_cases hmm : m = m'
      · subst hmm
        have h1 := hsep m m 1 (hχ m) (s m l) (s m l') fun a => hpt m a
        rw [hs, hs] at h1
        rw [h1]
      · exfalso
        have hL : φ (m, l) ⟨x m l, ⟨m, l, rfl⟩⟩ = χ m (x m 1) := by
          simp only [φ]
          rw [hconj, hs, inv_mul_cancel₀ (Units.ne_zero l)]
        have hR : φ (m', l') ⟨x m l, ⟨m, l, rfl⟩⟩ = 1 := by
          simp only [φ]
          rw [hconj]
          exact hA m' m (Ne.symm hmm) _
        exact hχ m (hL.symm.trans ((hpt m l).trans hR))
    have hli := linearIndependent_of_forall_eigen (fun u : U => repEnd ρ u)
      (fun p : Fin 3 × Fˣ => ρ (t (s p.1 p.2)) (v p.1)) φ hφ
      (fun p h0 => hv0 p.1 ((LinearEquiv.map_eq_zero_iff (ρ _)).mp h0))
      (fun p u => rep_apply_conj_eigen ρ (hv p.1) (hsU _ u u.2))
    have key := natCard_le_finrank_of_linearIndependent hli
    rwa [Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin] at key

/-- **Three root groups with independent torus weights, for covers** (toolkits T0, T1): if
`π : L →* X` is a central extension of order prime to the characteristic `p` of `F`, the
configuration in `X` gives `3 (q − 1) ≤ dim W` for every faithful representation of `L`. -/
theorem three_mul_card_sub_one_le_finrank_of_rootTorus_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] [Fintype F] {p : ℕ} [CharP F p] (hq : 4 ≤ Fintype.card F)
    {X : Type*} [Group X] {π : L →* X} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) (x : Fin 3 → F → X)
    (hadd : ∀ i a b, x i (a + b) = x i a * x i b)
    (hcomm : ∀ i j a b, x i a * x j b = x j b * x i a) (hne : ∀ i, x i 1 ≠ 1)
    {T : Type*} (t : T → X) (w : Fin 3 → T → Fˣ)
    (ht : ∀ s i a, t s * x i a * (t s)⁻¹ = x i ((w i s : F) * a))
    (hind : ∀ i j, i ≠ j → ∀ l m : Fˣ, ∃ s, w i s = l ∧ w j s = m) :
    3 * (Fintype.card F - 1) ≤ finrank K W := by
  have hx0 : ∀ i, x i 0 = 1 := fun i => by
    have h := hadd i 0 0
    rw [add_zero] at h
    exact left_eq_mul.mp h
  have hxp : ∀ i a, IsPElement p (x i a) := by
    intro i a
    refine ⟨1, ?_⟩
    have hpow : ∀ n : ℕ, x i a ^ n = x i ((n : F) * a) := by
      intro n
      induction n with
      | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hx0]
      | succ n ih => rw [pow_succ, ih, ← hadd, Nat.cast_succ, add_one_mul]
    rw [pow_one, hpow, CharP.cast_eq_zero, zero_mul, hx0]
  choose t' ht' using fun s => hπ.surjective (t s)
  refine three_mul_card_sub_one_le_finrank_of_rootTorus hq ρ hρ
    (fun i a => pLift π p (x i a)) (fun i a b => ?_) (fun i j a b => ?_) (fun i => ?_) t' w
    (fun s i a => ?_) hind
  · rw [hadd, pLift_mul hπ (hxp i a) (hxp i b) (hcomm i i a b)]
  · exact commute_pLift hπ (hxp i a) (hxp j b) (hcomm i j a b)
  · exact pLift_ne_one hπ (hxp i 1) (hne i)
  · rw [← pLift_conj hπ (hxp i a), ht', ht]
