import ShortestVectorLIP.Groups.Degree.PrimeOrder
import ShortestVectorLIP.Groups.TheoremE.Linear.TraceBound

/-!
# Degree bounds from extraspecial-type subgroups (M10 data plan, toolkit T6)

Let `ρ : L →* (W ≃ₗ[ℂ] W)` be a representation of a finite group on a finite-dimensional complex
space, `Q ≤ L` a subgroup and `z` an element of prime order `r` commuting with `Q` such that every
commutator of two elements of `Q` is a power of `z` (`docs/notes/M10-data-plan.md`, §2, item T6,
"HPN"; for an extraspecial group `r^{1+2m}` with center `⟨z⟩`, `[Q : Z(Q)] = r^{2m}`).

## Main results

* `natCard_quotient_center_le_finrank_eigenspace_sq`: on every eigenspace `W_c` of `ρ z` with
  eigenvalue `c ≠ 1`, `[Q : Z(Q)] ≤ (dim W_c)²` (`TheoremE.natCard_quotient_le_finrank_sq`, the
  trace argument, applied to `Q` acting on `W_c`: a nontrivial commutator `z^m` acts as the scalar
  `c^m ≠ 1`).
* `natCard_quotient_center_le_finrank_sq`: if `ρ z ≠ 1`, then `[Q : Z(Q)] ≤ (dim W)²`; so
  `dim W ≥ r^m` when `[Q : Z(Q)] = r^{2m}` (`pow_le_finrank_of_extraspecial`).
* `sq_mul_natCard_quotient_center_le_finrank_sq`: with a further element `h`,
  `h * z * h⁻¹ = z ^ k`, and `e = orderOf (k : ZMod r)`, `e² · [Q : Z(Q)] ≤ (dim W)²`: the
  eigenspaces of `ρ z` for the eigenvalues `c^(k^j)`, `j < e`, are distinct, independent and at
  least as large as `W_c` (`ρ (h^j)⁻¹` maps `W_c` into the `c^(k^j)`-eigenspace). Hence
  `dim W ≥ e · r^m` (`mul_pow_le_finrank_of_extraspecial`).
* **Generators with a nondegenerate commutator matrix**: if `q : Fin n → L` commute with `z` and
  `(q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ (M i j).val` (the convention of CFSG's `CommData`) with
  `M` invertible over `ZMod r`, then for `Q = ⟨q i⟩` every commutator lies in `⟨z⟩`
  (`commutatorElement_mem_zpowers_of_closure`) and `[Q : Z(Q)] ≥ r ^ n`
  (`pow_le_natCard_quotient_center_of_commMatrix`); hence `r ^ m ≤ dim W` for `n = 2m`
  (`pow_le_finrank_of_commMatrix`) and `e · r ^ m ≤ dim W` with a normalizing element
  (`mul_pow_le_finrank_of_commMatrix`). The order `|Q| = r^{n+1}` is not needed.

## References

* `docs/notes/M10-data-plan.md`, §2 (T6), §6 (McL, HN, Co₁, B, M).
-/

namespace ShortestVectorLIP.Degree

open Module
open scoped commutatorElement

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {L : Type*} [Group L]

/-- An eigenvalue `c ≠ 1` of `ρ z`, with `z` of prime order `r`, has multiplicative order `r`. -/
theorem orderOf_eigenvalue_eq (ρ : L →* (W ≃ₗ[ℂ] W)) {z : L} {r : ℕ} [hr : Fact r.Prime]
    (hz : orderOf z = r) {c : ℂ} (hc : c ≠ 1) (hcW : (repEnd ρ z).eigenspace c ≠ ⊥) :
    orderOf c = r := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcW
  rw [Module.End.mem_eigenspace_iff] at hw
  have hpow : ∀ m : ℕ, ρ (z ^ m) w = c ^ m • w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← rep_apply_apply, show ρ z w = c • w from hw, map_smul, ih, smul_smul,
        pow_succ, mul_comm]
  refine orderOf_eq_prime ?_ hc
  have h1 := hpow r
  rw [← hz, pow_orderOf_eq_one, map_one, hz] at h1
  apply smul_left_injective ℂ hw0
  change c ^ r • w = (1 : ℂ) • w
  rw [← h1, one_smul]
  rfl

/-- **The class-two trace bound on one eigenspace** (toolkit T6). Let `Q ≤ L` (`L` finite), `z` of
prime order `r` commuting with `Q`, every commutator `x * y * x⁻¹ * y⁻¹` of elements of `Q` a power
of `z`, and `c ≠ 1` an eigenvalue of `ρ z`. Then `[Q : Z(Q)] ≤ (dim W_c)²`, `W_c` the
eigenspace. -/
theorem natCard_quotient_center_le_finrank_eigenspace_sq [Finite L] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (Q : Subgroup L) {z : L} {r : ℕ} [hr : Fact r.Prime]
    (hz : orderOf z = r) (hzQ : ∀ x ∈ Q, z * x = x * z)
    (hcomm : ∀ x ∈ Q, ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z)
    {c : ℂ} (hc : c ≠ 1) (hcW : (repEnd ρ z).eigenspace c ≠ ⊥) :
    Nat.card (Q ⧸ Subgroup.center Q) ≤ finrank ℂ ((repEnd ρ z).eigenspace c) ^ 2 := by
  set Wc := (repEnd ρ z).eigenspace c with hWc
  have : Nontrivial Wc := Submodule.nontrivial_iff_ne_bot.mpr hcW
  have hoc := orderOf_eigenvalue_eq ρ hz hc hcW
  have hinv : ∀ x ∈ Q, ∀ w ∈ Wc, repEnd ρ x w ∈ Wc := by
    intro x hx w hw
    rw [hWc, Module.End.mem_eigenspace_iff, repEnd_apply] at hw ⊢
    rw [repEnd_apply, rep_apply_apply, hzQ x hx, ← rep_apply_apply, hw, map_smul]
  have hpowW : ∀ m : ℕ, ∀ w ∈ Wc, ρ (z ^ m) w = c ^ m • w := by
    intro m w hw
    rw [hWc, Module.End.mem_eigenspace_iff, repEnd_apply] at hw
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← rep_apply_apply, hw, map_smul, ih, smul_smul, pow_succ, mul_comm]
  let σ : Q →* Module.End ℂ Wc :=
    { toFun := fun x => (repEnd ρ x).restrict (fun w hw => hinv x x.2 w hw)
      map_one' := by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        rw [LinearMap.restrict_apply]
        simp
      map_mul' := fun x y => by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        rw [LinearMap.restrict_apply, mul_apply_eq_comp, LinearMap.restrict_apply,
          LinearMap.restrict_apply]
        simp only [repEnd_apply, Subgroup.coe_mul]
        rw [← rep_apply_apply] }
  have hσ : ∀ (x : Q) (w : Wc), (σ x w : W) = ρ x w := fun x w => rfl
  refine TheoremE.natCard_quotient_le_finrank_sq σ (Subgroup.center Q) ?_ ?_
  · intro x y hxy
    have hmem : ((⁅x, y⁆ : Q) : L) ∈ Subgroup.zpowers z := by
      rw [commutatorElement_def]
      exact hcomm x x.2 y y.2
    obtain ⟨m, hm⟩ : ∃ m : ℕ, z ^ m = ((⁅x, y⁆ : Q) : L) := by
      have := ((isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers).mpr hmem
      exact (Submonoid.mem_powers_iff _ _).mp this
    refine ⟨c ^ m, fun hcm => hxy ?_, ?_⟩
    · have h1 : r ∣ m := hoc ▸ orderOf_dvd_of_pow_eq_one hcm
      apply Subtype.ext
      rw [← hm, OneMemClass.coe_one]
      exact orderOf_dvd_iff_pow_eq_one.mp (hz ▸ h1)
    · apply LinearMap.ext
      intro w
      apply Subtype.ext
      rw [hσ, ← hm, hpowW m w w.2, LinearMap.smul_apply, one_apply_eq_self]
      rfl
  · intro t ht
    exact Subgroup.mem_center_iff.mpr ht

/-- An element `z` with `ρ z ≠ 1` and finite order has an eigenvalue `c ≠ 1`. -/
theorem exists_eigenspace_ne_bot_of_ne_one [FiniteDimensional ℂ W] [Finite L]
    (ρ : L →* (W ≃ₗ[ℂ] W)) {z : L} (hρz : ρ z ≠ 1) :
    ∃ c : ℂ, c ≠ 1 ∧ (repEnd ρ z).eigenspace c ≠ ⊥ := by
  obtain ⟨χ, v, hv0, hv, hχ⟩ := exists_weight_ne_one ρ (U := {z})
    (fun a ha b hb => by rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb])
    (fun u _ => isOfFinOrder_of_finite u) (Set.mem_singleton z) hρz
  refine ⟨χ z, hχ, fun hbot => hv0 ?_⟩
  have hmem : v ∈ (repEnd ρ z).eigenspace (χ z) := by
    rw [Module.End.mem_eigenspace_iff, repEnd_apply]
    exact hv z (Set.mem_singleton z)
  rw [hbot] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

/-- **The class-two trace bound** (toolkit T6): with `Q`, `z` as in
`natCard_quotient_center_le_finrank_eigenspace_sq` and `ρ z ≠ 1`, `[Q : Z(Q)] ≤ (dim W)²`. -/
theorem natCard_quotient_center_le_finrank_sq [Finite L] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (Q : Subgroup L) {z : L} {r : ℕ} [hr : Fact r.Prime]
    (hz : orderOf z = r) (hzQ : ∀ x ∈ Q, z * x = x * z)
    (hcomm : ∀ x ∈ Q, ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z) (hρz : ρ z ≠ 1) :
    Nat.card (Q ⧸ Subgroup.center Q) ≤ finrank ℂ W ^ 2 := by
  obtain ⟨c, hc, hcW⟩ := exists_eigenspace_ne_bot_of_ne_one ρ hρz
  exact (natCard_quotient_center_le_finrank_eigenspace_sq ρ Q hz hzQ hcomm hc hcW).trans
    (Nat.pow_le_pow_left (Submodule.finrank_le _) 2)

/-- **Extraspecial bound** (toolkit T6): if moreover `[Q : Z(Q)] = r ^ (2 * m)` (an extraspecial
group `r^{1+2m}`), then `r ^ m ≤ dim W`. -/
theorem pow_le_finrank_of_extraspecial [Finite L] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (Q : Subgroup L) {z : L} {r m : ℕ} [hr : Fact r.Prime]
    (hz : orderOf z = r) (hzQ : ∀ x ∈ Q, z * x = x * z)
    (hcomm : ∀ x ∈ Q, ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z) (hρz : ρ z ≠ 1)
    (hQ : Nat.card (Q ⧸ Subgroup.center Q) = r ^ (2 * m)) :
    r ^ m ≤ finrank ℂ W := by
  have h := natCard_quotient_center_le_finrank_sq ρ Q hz hzQ hcomm hρz
  rw [hQ, pow_mul', ] at h
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h

/-- **Extraspecial bound with a normalizing element** (toolkit T6, HPN): with `Q`, `z` as in
`natCard_quotient_center_le_finrank_sq`, `ρ z ≠ 1`, and `h * z * h⁻¹ = z ^ k`,
`orderOf (k : ZMod r) ^ 2 * [Q : Z(Q)] ≤ (dim W)²`. -/
theorem sq_mul_natCard_quotient_center_le_finrank_sq [Finite L] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (Q : Subgroup L) {z : L} {r : ℕ} [hr : Fact r.Prime]
    (hz : orderOf z = r) (hzQ : ∀ x ∈ Q, z * x = x * z)
    (hcomm : ∀ x ∈ Q, ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z) (hρz : ρ z ≠ 1)
    {h : L} {k : ℕ} (hk : h * z * h⁻¹ = z ^ k) :
    orderOf (k : ZMod r) ^ 2 * Nat.card (Q ⧸ Subgroup.center Q) ≤ finrank ℂ W ^ 2 := by
  classical
  obtain ⟨c, hc, hcW⟩ := exists_eigenspace_ne_bot_of_ne_one ρ hρz
  have hoc := orderOf_eigenvalue_eq ρ hz hc hcW
  set e := orderOf (k : ZMod r) with he
  set Wc := (repEnd ρ z).eigenspace c with hWc
  have hQ := natCard_quotient_center_le_finrank_eigenspace_sq ρ Q hz hzQ hcomm hc hcW
  -- the eigenvalues `c ^ (k ^ j)` for `j < e`
  let μ : Fin e → ℂ := fun j => c ^ (k ^ (j : ℕ))
  have hμ : Function.Injective μ := by
    intro i j hij
    change c ^ (k ^ (i : ℕ)) = c ^ (k ^ (j : ℕ)) at hij
    have h1 : k ^ (i : ℕ) ≡ k ^ (j : ℕ) [MOD r] := by
      have hr0 : 0 < orderOf c := hoc ▸ hr.out.pos
      have h0 := pow_injOn_Iio_orderOf (x := c) (Set.mem_Iio.mpr (Nat.mod_lt (k ^ (i : ℕ)) hr0))
        (Set.mem_Iio.mpr (Nat.mod_lt (k ^ (j : ℕ)) hr0)) (by simp only [pow_mod_orderOf]; exact hij)
      rw [hoc] at h0
      exact h0
    have h2 : (k : ZMod r) ^ (i : ℕ) = (k : ZMod r) ^ (j : ℕ) := by
      have := (ZMod.natCast_eq_natCast_iff _ _ r).mpr h1
      push_cast at this
      exact this
    exact Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.mpr i.2) (Set.mem_Iio.mpr j.2) h2)
  -- each eigenspace `W_{μ j}` is at least as large as `W_c`
  have hge : ∀ j : Fin e, finrank ℂ Wc ≤ finrank ℂ ((repEnd ρ z).eigenspace (μ j)) := by
    intro j
    have hle : Wc.map ((ρ (h ^ (j : ℕ))⁻¹ : W ≃ₗ[ℂ] W) : W →ₗ[ℂ] W) ≤
        (repEnd ρ z).eigenspace (μ j) := by
      rintro _ ⟨w, hw₀, rfl⟩
      have hw : ρ z w = c • w := Module.End.mem_eigenspace_iff.mp hw₀
      rw [Module.End.mem_eigenspace_iff, repEnd_apply]
      change ρ z (ρ (h ^ (j : ℕ))⁻¹ w) = μ j • ρ (h ^ (j : ℕ))⁻¹ w
      rw [rep_apply_apply, show z * (h ^ (j : ℕ))⁻¹ =
        (h ^ (j : ℕ))⁻¹ * (h ^ (j : ℕ) * z * (h ^ (j : ℕ))⁻¹) by group,
        conj_pow_eq_pow_pow hk, ← rep_apply_apply]
      have hpw : ∀ m : ℕ, ρ (z ^ m) w = c ^ m • w := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ← rep_apply_apply, hw, map_smul, ih, smul_smul, pow_succ, mul_comm]
      rw [hpw, map_smul]
    calc finrank ℂ Wc = finrank ℂ (Wc.map ((ρ (h ^ (j : ℕ))⁻¹ : W ≃ₗ[ℂ] W) : W →ₗ[ℂ] W)) :=
          (LinearEquiv.finrank_map_eq _ _).symm
      _ ≤ _ := Submodule.finrank_mono hle
  have hsum := sum_finrank_le_of_iSupIndep
    ((Module.End.eigenspaces_iSupIndep (repEnd ρ z)).comp hμ) Finset.univ
  have hed : e * finrank ℂ Wc ≤ finrank ℂ W := by
    calc e * finrank ℂ Wc = ∑ _j : Fin e, finrank ℂ Wc := by simp
      _ ≤ ∑ j : Fin e, finrank ℂ ((repEnd ρ z).eigenspace (μ j)) :=
          Finset.sum_le_sum fun j _ => hge j
      _ ≤ finrank ℂ W := hsum
  calc e ^ 2 * Nat.card (Q ⧸ Subgroup.center Q) ≤ e ^ 2 * finrank ℂ Wc ^ 2 :=
        Nat.mul_le_mul_left _ hQ
    _ = (e * finrank ℂ Wc) ^ 2 := by ring
    _ ≤ finrank ℂ W ^ 2 := Nat.pow_le_pow_left hed 2

/-- **Extraspecial bound with a normalizing element** (toolkit T6, HPN): if moreover
`[Q : Z(Q)] = r ^ (2 * m)`, then `orderOf (k : ZMod r) * r ^ m ≤ dim W`. -/
theorem mul_pow_le_finrank_of_extraspecial [Finite L] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (Q : Subgroup L) {z : L} {r m : ℕ} [hr : Fact r.Prime]
    (hz : orderOf z = r) (hzQ : ∀ x ∈ Q, z * x = x * z)
    (hcomm : ∀ x ∈ Q, ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z) (hρz : ρ z ≠ 1)
    (hQ : Nat.card (Q ⧸ Subgroup.center Q) = r ^ (2 * m)) {h : L} {k : ℕ}
    (hk : h * z * h⁻¹ = z ^ k) :
    orderOf (k : ZMod r) * r ^ m ≤ finrank ℂ W := by
  have h1 := sq_mul_natCard_quotient_center_le_finrank_sq ρ Q hz hzQ hcomm hρz hk
  rw [hQ, pow_mul', ← mul_pow] at h1
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h1

/-! ## Generators with a nondegenerate commutator matrix -/

section CommMatrix

open scoped Matrix

/-- `(List.ofFn fun i => z ^ f i).prod = z ^ ∑ i, f i`. -/
theorem list_prod_ofFn_pow_eq (z : L) : ∀ {n : ℕ} (f : Fin n → ℕ),
    (List.ofFn fun i => z ^ f i).prod = z ^ ∑ i, f i := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Fin.sum_univ_succ, pow_add]

variable {n : ℕ} {q : Fin n → L} {z : L}

/-- Elements of the subgroup generated by the `q i` commute with the powers of `z` if each `q i`
commutes with `z`. -/
theorem commute_of_mem_closure_of_mem_zpowers (hzq : ∀ i, q i * z = z * q i) {g c : L}
    (hg : g ∈ Subgroup.closure (Set.range q)) (hc : c ∈ Subgroup.zpowers z) : g * c = c * g := by
  have hle : Subgroup.closure (Set.range q) ≤ Subgroup.centralizer {z} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hzq i)
  have hgz : Commute g z := Subgroup.mem_centralizer_singleton_iff.mp (hle hg)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  exact (hgz.zpow_right m).eq

/-- If `a⁻¹ * k⁻¹ * a * k` is a power of `z` for every generator `a = q i` (and the `q i` commute
with `z`), the same holds for every `a` in the generated subgroup. -/
theorem commutator'_mem_zpowers_of_closure (hzq : ∀ i, q i * z = z * q i) {k : L}
    (hk : ∀ i, (q i)⁻¹ * k⁻¹ * q i * k ∈ Subgroup.zpowers z) {g : L}
    (hg : g ∈ Subgroup.closure (Set.range q)) : g⁻¹ * k⁻¹ * g * k ∈ Subgroup.zpowers z := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hk i
  | one =>
    rw [inv_one, one_mul, mul_one, inv_mul_cancel]
    exact Subgroup.one_mem _
  | mul x y hx hy ihx ihy =>
    have e : (x * y)⁻¹ * k⁻¹ * (x * y) * k =
        y⁻¹ * (x⁻¹ * k⁻¹ * x * k) * y * (y⁻¹ * k⁻¹ * y * k) := by group
    have e2 : y⁻¹ * (x⁻¹ * k⁻¹ * x * k) * y = x⁻¹ * k⁻¹ * x * k := by
      rw [mul_assoc, ← commute_of_mem_closure_of_mem_zpowers hzq hy ihx, inv_mul_cancel_left]
    rw [e, e2]
    exact Subgroup.mul_mem _ ihx ihy
  | inv x hx ihx =>
    have e : x⁻¹⁻¹ * k⁻¹ * x⁻¹ * k = x * (x⁻¹ * k⁻¹ * x * k)⁻¹ * x⁻¹ := by group
    rw [e, commute_of_mem_closure_of_mem_zpowers hzq hx (Subgroup.inv_mem _ ihx),
      mul_inv_cancel_right]
    exact Subgroup.inv_mem _ ihx

/-- **Commutators in the generated subgroup**: if the `q i` commute with `z` and
`(q i)⁻¹ * (q j)⁻¹ * q i * q j` is a power of `z`, every commutator `x * y * x⁻¹ * y⁻¹` of elements
of `⟨q i⟩` is a power of `z`. -/
theorem commutatorElement_mem_zpowers_of_closure (hzq : ∀ i, q i * z = z * q i)
    (hq : ∀ i j, (q i)⁻¹ * (q j)⁻¹ * q i * q j ∈ Subgroup.zpowers z) :
    ∀ x ∈ Subgroup.closure (Set.range q), ∀ y ∈ Subgroup.closure (Set.range q),
      x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers z := by
  have h1 : ∀ j, ∀ g ∈ Subgroup.closure (Set.range q),
      g⁻¹ * (q j)⁻¹ * g * q j ∈ Subgroup.zpowers z := fun j g hg =>
    commutator'_mem_zpowers_of_closure hzq (fun i => hq i j) hg
  have h2 : ∀ k ∈ Subgroup.closure (Set.range q), ∀ g ∈ Subgroup.closure (Set.range q),
      g⁻¹ * k⁻¹ * g * k ∈ Subgroup.zpowers z := by
    intro k hk g hg
    refine commutator'_mem_zpowers_of_closure hzq (fun i => ?_) hg
    have e : (q i)⁻¹ * k⁻¹ * q i * k = (k⁻¹ * (q i)⁻¹ * k * q i)⁻¹ := by group
    rw [e]
    exact Subgroup.inv_mem _ (h1 i k hk)
  intro x hx y hy
  have := h2 y⁻¹ (Subgroup.inv_mem _ hy) x⁻¹ (Subgroup.inv_mem _ hx)
  rwa [inv_inv, inv_inv] at this

/-- **Index of the center for a nondegenerate commutator matrix** (toolkit T6): let the `q i`
(`i : Fin n`) commute with `z` of prime order `r`, with `(q i)⁻¹ * (q j)⁻¹ * q i * q j =
z ^ (M i j).val` (the convention of CFSG's `CommData`) and `M` invertible over `ZMod r`. Then the
subgroup `Q = ⟨q i⟩` has `[Q : Z(Q)] ≥ r ^ n`: the elements `∏ q i ^ a i`, `a ∈ (ZMod r)^n`, lie in
distinct cosets of `Z(Q)`, since `a ᵥ* M` is read off from their commutators with the `q j`. -/
theorem pow_le_natCard_quotient_center_of_commMatrix [Finite L] {r : ℕ} [hr : Fact r.Prime]
    (hz : orderOf z = r) (hzq : ∀ i, q i * z = z * q i) {M : Matrix (Fin n) (Fin n) (ZMod r)}
    (hq : ∀ i j, (q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ (M i j).val) (hM : IsUnit M.det) :
    r ^ n ≤ Nat.card (Subgroup.closure (Set.range q) ⧸
      Subgroup.center (Subgroup.closure (Set.range q))) := by
  classical
  have : NeZero r := ⟨hr.out.ne_zero⟩
  set Q := Subgroup.closure (Set.range q) with hQ
  have hqQ : ∀ i, q i ∈ Q := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hbcQ : ∀ j, ∀ g ∈ Q, g⁻¹ * (q j)⁻¹ * g * q j ∈ Subgroup.zpowers z := fun j g hg =>
    commutator'_mem_zpowers_of_closure hzq
      (fun i => by rw [hq]; exact Subgroup.npow_mem_zpowers z _) hg
  -- `g ↦ g⁻¹ * (q j)⁻¹ * g * q j` is a homomorphism on `Q`
  let φ : Fin n → Q →* L := fun j => MonoidHom.mk' (fun g => (g : L)⁻¹ * (q j)⁻¹ * g * q j)
    (fun g g' => by
      change ((g : L) * g')⁻¹ * (q j)⁻¹ * ((g : L) * g') * q j =
        ((g : L)⁻¹ * (q j)⁻¹ * g * q j) * ((g' : L)⁻¹ * (q j)⁻¹ * g' * q j)
      have e : ((g : L) * g')⁻¹ * (q j)⁻¹ * ((g : L) * g') * q j =
          (g' : L)⁻¹ * ((g : L)⁻¹ * (q j)⁻¹ * g * q j) * g' *
            ((g' : L)⁻¹ * (q j)⁻¹ * g' * q j) := by group
      rw [e, mul_assoc (g' : L)⁻¹,
        ← commute_of_mem_closure_of_mem_zpowers hzq g'.2 (hbcQ j g g.2), inv_mul_cancel_left])
  have hφ : ∀ j (g : Q), φ j g = (g : L)⁻¹ * (q j)⁻¹ * g * q j := fun j g => rfl
  let qa : (Fin n → ZMod r) → Q := fun a => (List.ofFn fun i => (⟨q i, hqQ i⟩ : Q) ^ (a i).val).prod
  have hφa : ∀ a j, φ j (qa a) = z ^ ∑ i, (M i j).val * (a i).val := by
    intro a j
    simp only [qa]
    rw [map_list_prod, List.map_ofFn]
    have e : (⇑(φ j) ∘ fun i => (⟨q i, hqQ i⟩ : Q) ^ (a i).val) =
        fun i => z ^ ((M i j).val * (a i).val) := by
      funext i
      rw [Function.comp_apply, map_pow, hφ, hq, pow_mul]
    rw [e, list_prod_ofFn_pow_eq]
  have hφc : ∀ j, ∀ c ∈ Subgroup.center Q, φ j c = 1 := by
    intro j c hc
    have h1 : q j * c = c * q j :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hc ⟨q j, hqQ j⟩)
    rw [hφ, mul_assoc _ (c : L), ← h1]
    group
  let Ψ : (Fin n → ZMod r) → Q ⧸ Subgroup.center Q := fun a => (qa a : Q ⧸ Subgroup.center Q)
  have hΨ : Function.Injective Ψ := by
    intro a b hab
    have hmem := QuotientGroup.eq.mp hab
    have hj : ∀ j, (a ᵥ* M) j = (b ᵥ* M) j := by
      intro j
      have h1 := hφc j _ hmem
      rw [map_mul, map_inv, inv_mul_eq_one, hφa, hφa, pow_eq_pow_iff_modEq, hz] at h1
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ r).mpr h1
      push_cast at h2
      simp only [ZMod.natCast_zmod_val] at h2
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_congr rfl fun i _ => mul_comm (a i) (M i j),
        Finset.sum_congr rfl fun i _ => mul_comm (b i) (M i j)]
      exact h2
    have h3 : a ᵥ* M = b ᵥ* M := funext hj
    have h4 := congrArg (fun v => v ᵥ* M⁻¹) h3
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM, Matrix.vecMul_one] using h4
  calc r ^ n = Nat.card (Fin n → ZMod r) := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    _ ≤ Nat.card (Q ⧸ Subgroup.center Q) := Nat.card_le_card_of_injective Ψ hΨ

/-- **Extraspecial bound from generators** (toolkit T6): with `q : Fin (2 * m) → L`, `z`, `M` as
in `pow_le_natCard_quotient_center_of_commMatrix` and `ρ z ≠ 1`, `r ^ m ≤ dim W`. -/
theorem pow_le_finrank_of_commMatrix [Finite L] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) {m r : ℕ} [hr : Fact r.Prime] {q : Fin (2 * m) → L} {z : L}
    (hz : orderOf z = r) (hzq : ∀ i, q i * z = z * q i)
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod r)}
    (hq : ∀ i j, (q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ (M i j).val) (hM : IsUnit M.det)
    (hρz : ρ z ≠ 1) : r ^ m ≤ finrank ℂ W := by
  have h1 := pow_le_natCard_quotient_center_of_commMatrix hz hzq hq hM
  have h2 := natCard_quotient_center_le_finrank_sq ρ (Subgroup.closure (Set.range q)) hz
    (fun x hx => (commute_of_mem_closure_of_mem_zpowers hzq hx (Subgroup.mem_zpowers z)).symm)
    (commutatorElement_mem_zpowers_of_closure hzq
      (fun i j => by rw [hq]; exact Subgroup.npow_mem_zpowers z _)) hρz
  have h3 := h1.trans h2
  rw [pow_mul'] at h3
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h3

/-- **Extraspecial bound from generators, with a normalizing element** (toolkit T6, HPN): with
`q`, `z`, `M` as in `pow_le_finrank_of_commMatrix`, `ρ z ≠ 1` and `h * z * h⁻¹ = z ^ k`,
`orderOf (k : ZMod r) * r ^ m ≤ dim W`. -/
theorem mul_pow_le_finrank_of_commMatrix [Finite L] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) {m r : ℕ} [hr : Fact r.Prime] {q : Fin (2 * m) → L} {z : L}
    (hz : orderOf z = r) (hzq : ∀ i, q i * z = z * q i)
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod r)}
    (hq : ∀ i j, (q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ (M i j).val) (hM : IsUnit M.det)
    (hρz : ρ z ≠ 1) {h : L} {k : ℕ} (hk : h * z * h⁻¹ = z ^ k) :
    orderOf (k : ZMod r) * r ^ m ≤ finrank ℂ W := by
  have h1 := pow_le_natCard_quotient_center_of_commMatrix hz hzq hq hM
  have h2 := sq_mul_natCard_quotient_center_le_finrank_sq ρ (Subgroup.closure (Set.range q)) hz
    (fun x hx => (commute_of_mem_closure_of_mem_zpowers hzq hx (Subgroup.mem_zpowers z)).symm)
    (commutatorElement_mem_zpowers_of_closure hzq
      (fun i j => by rw [hq]; exact Subgroup.npow_mem_zpowers z _)) hρz hk
  have h3 := (Nat.mul_le_mul_left (orderOf (k : ZMod r) ^ 2) h1).trans h2
  rw [pow_mul', ← mul_pow] at h3
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h3

end CommMatrix

end ShortestVectorLIP.Degree
