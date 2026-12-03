import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# [HM16] for solvable groups: primitive solvable permutation groups are affine (M5, WS2)

A finite solvable group `G` acting faithfully and primitively on a set `X` with at least two
points has the affine structure used in [MW93, Corollary 3.6] (and in the comments after
[MW93, Theorem 2.1]): a minimal normal subgroup `M` of `G` is an elementary abelian `r`-group
acting regularly on `X`, and the point stabilizer `G_x` acts faithfully and irreducibly on `M` by
conjugation. Hence `|G| = |X| · |G_x|` with `G_x` a solvable irreducible subgroup of `GL(M)`,
`M ≅ 𝔽_r^d`, `|M| = |X|` (`exists_affine_of_isPreprimitive`).

From this and Pálfy–Wolf for spaces of size `|X|`, the permutation bound needed for imprimitive
linear groups follows: `|G|³ ≤ 24^{|X| - 1}` (`card_pow_three_le_of_isPreprimitive`), i.e.
`|G| ≤ 24^{(n - 1)/3}` ([MW93, proof of Theorem 3.5, Step 2]: `|G/N| ≤ λ^{m-1}`). For `n ≤ 4`
this is `n! ≤ 24^{(n-1)/3}`; for `n ≥ 5` it follows from `|G| = n |G_x|`,
`24⁴ |G_x|¹² ≤ n²⁷` and `n³⁹ ≤ 24^{4n}`.

## Main results

* `exists_minimal_normal_ws2`, `minimalNormal_comm_ws2`: a minimal normal subgroup exists and
  is abelian in a solvable group.
* `exists_regular_normal_ws2`: a minimal normal subgroup is elementary abelian and regular.
* `exists_affine_of_isPreprimitive`: the affine structure.
* `card_pow_three_le_of_isPreprimitive`: the permutation bound, from Pálfy–Wolf in size `|X|`.

## References

* [MW93] O. Manz and T. R. Wolf, *Representations of Solvable Groups*, LMS Lecture Note Series
  185, Cambridge University Press, 1993 (Theorem 2.1 and the comments after it, Theorem 3.5,
  Corollary 3.6).
-/

namespace ShortestVectorLIP.HM16

open MulAction

attribute [local instance] IsMulCommutative.instCommGroup

/-! ## Minimal normal subgroups -/

section MinimalNormal

variable {G : Type*} [Group G]

/-- A nontrivial finite group has a minimal normal subgroup. -/
theorem exists_minimal_normal_ws2 [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≤ M → N = M := by
  obtain ⟨M, ⟨hMn, hMne⟩, hmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
    {N : Subgroup G | N.Normal ∧ N ≠ ⊥} ⟨⊤, inferInstance, top_ne_bot⟩
  exact ⟨M, hMn, hMne, fun N hN hNe hNM =>
    by_contra fun h => hmin N ⟨hN, hNe⟩ (lt_of_le_of_ne hNM h)⟩

/-- A minimal normal subgroup of a solvable group is abelian. -/
theorem minimalNormal_comm_ws2 [Group.IsSolvable G] {M : Subgroup G} [M.Normal] (hne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≤ M → N = M) {a b : G} (ha : a ∈ M)
    (hb : b ∈ M) : a * b = b * a := by
  have hC : ⁅M, M⁆ = ⊥ := by
    by_contra hC
    have hCM : ⁅M, M⁆ = M :=
      hmin _ (Subgroup.commutator_normal M M) hC (Subgroup.commutator_le_left M M)
    have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hne
    have : Group.IsSolvable M :=
      Group.isSolvable_of_isSolvable_injective (f := M.subtype) M.subtype_injective
    have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial M
    apply hlt.ne
    apply Subgroup.map_injective M.subtype_injective
    rw [Subgroup.map_subtype_commutator, hCM, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hC ha
  exact (Subgroup.mem_centralizer_iff.mp this b hb).symm

end MinimalNormal

/-! ## Conjugation on an abelian normal subgroup, as linear maps -/

section ConjLin

variable {G : Type*} [Group G] (M : Subgroup G) [hMn : M.Normal]

/-- Conjugation by `g` on the additive copy of the normal subgroup `M`. -/
def conjAddWS2 (g : G) : Additive M →+ Additive M where
  toFun a := Additive.ofMul ⟨g * (Additive.toMul a : M) * g⁻¹,
    hMn.conj_mem _ (Additive.toMul a).2 g⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp
  map_add' a b := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp [mul_assoc]

theorem conjAddWS2_apply (g : G) (a : Additive M) :
    ((Additive.toMul (conjAddWS2 M g a) : M) : G) = g * (Additive.toMul a : M) * g⁻¹ :=
  rfl

variable [IsMulCommutative M] (r : ℕ) [Module (ZMod r) (Additive M)]

/-- Conjugation by `g`, as an `𝔽_r`-linear map. -/
noncomputable def conjLinMapWS2 (g : G) : Additive M →ₗ[ZMod r] Additive M :=
  AddMonoidHom.toZModLinearMap r (conjAddWS2 M g)

theorem conjLinMapWS2_apply (g : G) (a : Additive M) :
    ((Additive.toMul (conjLinMapWS2 M r g a) : M) : G) = g * (Additive.toMul a : M) * g⁻¹ :=
  rfl

theorem conjLinMapWS2_mul (g h : G) (a : Additive M) :
    conjLinMapWS2 M r (g * h) a = conjLinMapWS2 M r g (conjLinMapWS2 M r h a) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [conjLinMapWS2_apply, conjLinMapWS2_apply, conjLinMapWS2_apply, mul_inv_rev]
  simp only [mul_assoc]

theorem conjLinMapWS2_one (a : Additive M) : conjLinMapWS2 M r 1 a = a := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [conjLinMapWS2_apply, one_mul, inv_one, mul_one]

/-- **Conjugation action** of `G` on the abelian normal subgroup `M`, as a homomorphism into
`GL(M)`. -/
noncomputable def conjLinWS2 : G →* (Additive M ≃ₗ[ZMod r] Additive M) where
  toFun g := LinearEquiv.ofLinearMap (conjLinMapWS2 M r g) (conjLinMapWS2 M r g⁻¹)
    (LinearMap.ext fun a => by
      rw [LinearMap.comp_apply, ← conjLinMapWS2_mul, mul_inv_cancel, conjLinMapWS2_one]; rfl)
    (LinearMap.ext fun a => by
      rw [LinearMap.comp_apply, ← conjLinMapWS2_mul, inv_mul_cancel, conjLinMapWS2_one]; rfl)
  map_one' := LinearEquiv.ext fun a => conjLinMapWS2_one M r a
  map_mul' g h := LinearEquiv.ext fun a => conjLinMapWS2_mul M r g h a

theorem conjLinWS2_apply (g : G) (a : Additive M) :
    ((Additive.toMul (conjLinWS2 M r g a) : M) : G) = g * (Additive.toMul a : M) * g⁻¹ :=
  rfl

end ConjLin

/-! ## The affine structure -/

section Affine

variable {G X : Type} [Group G] [Finite G] [MulAction G X] [Finite X] [FaithfulSMul G X]

/-- **The regular normal subgroup** of a primitive solvable group ([MW93, comments after
Theorem 2.1]): a finite solvable group acting faithfully and primitively on `X`, `|X| ≥ 2`, has a
minimal normal subgroup `M` which is elementary abelian of prime exponent `r` and acts regularly
on `X` (transitively and freely, so `|M| = |X|`). -/
theorem exists_regular_normal_ws2 [Group.IsSolvable G] [IsPreprimitive G X] [Nontrivial X] :
    ∃ r : ℕ, r.Prime ∧ ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≤ M → N = M) ∧
      (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ (∀ m ∈ M, m ^ r = 1) ∧ IsPretransitive M X ∧
      (∀ m ∈ M, ∀ x : X, m • x = x → m = 1) ∧ Nat.card M = Nat.card X := by
  classical
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne X
  -- `G` is nontrivial
  have hGnt : Nontrivial G := by
    obtain ⟨g, hg⟩ := exists_smul_eq G x₀ y₀
    refine ⟨⟨g, 1, fun h => hxy ?_⟩⟩
    rw [← hg, h, one_smul]
  obtain ⟨M, hMn, hMne, hmin⟩ := exists_minimal_normal_ws2 (G := G)
  have hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := fun a ha b hb =>
    minimalNormal_comm_ws2 hMne hmin ha hb
  -- `M` is transitive
  have hMtr : IsPretransitive M X := by
    refine IsQuasiPreprimitive.isPretransitive_of_normal fun hfix => hMne ?_
    refine eq_bot_iff.mpr fun m hm => (Subgroup.mem_bot).mpr ?_
    refine eq_of_smul_eq_smul (α := X) fun x => ?_
    have hx : x ∈ fixedPoints M X := by rw [hfix]; exact Set.mem_univ x
    rw [one_smul]
    exact hx ⟨m, hm⟩
  -- `M` acts freely
  have hfree : ∀ m ∈ M, ∀ x : X, m • x = x → m = 1 := by
    intro m hm x hx
    refine eq_of_smul_eq_smul (α := X) fun y => ?_
    obtain ⟨m', hm'⟩ := exists_smul_eq M x y
    rw [one_smul, ← hm', Subgroup.smul_def, smul_smul, hcomm m hm _ m'.2, ← smul_smul, hx]
  -- `|M| = |X|`
  have hcardM : Nat.card M = Nat.card X := by
    refine Nat.card_congr (Equiv.ofBijective (fun m : M => m • x₀) ⟨fun m m' h => ?_,
      fun y => exists_smul_eq M x₀ y⟩)
    have h' : ((m' : G)⁻¹ * m) • x₀ = x₀ := by
      simp only [Subgroup.smul_def] at h
      rw [mul_smul, h, inv_smul_smul]
    have := hfree _ (M.mul_mem (M.inv_mem m'.2) m.2) x₀ h'
    exact Subtype.ext (inv_mul_eq_one.mp this).symm
  -- a prime `r` with `M` of exponent `r`
  have hX1 : Nat.card X ≠ 1 := fun h =>
    hxy (Finite.card_le_one_iff_subsingleton.mp h.le |>.elim x₀ y₀)
  obtain ⟨r, hr, hrM⟩ := Nat.exists_prime_and_dvd (hcardM ▸ hX1)
  have hrF : Fact r.Prime := ⟨hr⟩
  have hexp : ∀ m ∈ M, m ^ r = 1 := by
    let Mr : Subgroup G :=
      { carrier := {g | g ∈ M ∧ g ^ r = 1}
        mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1, by
          rw [(Commute.mul_pow (hcomm a ha.1 b hb.1) r), ha.2, hb.2, one_mul]⟩
        one_mem' := ⟨M.one_mem, one_pow r⟩
        inv_mem' := fun {a} ha => ⟨M.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have hMrn : Mr.Normal := ⟨fun n hn g => ⟨hMn.conj_mem n hn.1 g, by
      rw [conj_pow, hn.2, mul_one, mul_inv_cancel]⟩⟩
    have hMrne : Mr ≠ ⊥ := by
      obtain ⟨m, hm⟩ := exists_prime_orderOf_dvd_card' r hrM
      intro h
      have hmem : (m : G) ∈ Mr := ⟨m.2, by
        rw [← Subgroup.coe_pow, ← hm, pow_orderOf_eq_one, Subgroup.coe_one]⟩
      rw [h, Subgroup.mem_bot] at hmem
      have : m = 1 := Subtype.ext hmem
      rw [this, orderOf_one] at hm
      exact hr.one_lt.ne hm
    have hMrM := hmin Mr hMrn hMrne fun g hg => hg.1
    intro m hm
    rw [← hMrM] at hm
    exact hm.2
  exact ⟨r, hr, M, hMn, hMne, hmin, hcomm, hexp, hMtr, hfree, hcardM⟩

/-- **Primitive solvable groups are affine** ([MW93, comments after Theorem 2.1]): a finite
solvable group acting faithfully and primitively on `X`, `|X| ≥ 2`, has order `|X| · |H|`, where
`H` is a solvable irreducible linear group on an `𝔽_r`-space `A` with `|A| = |X|` (`A` is a
minimal normal subgroup, `H` the image of a point stabilizer acting by conjugation). -/
theorem exists_affine_of_isPreprimitive [Group.IsSolvable G] [IsPreprimitive G X]
    [Nontrivial X] :
    ∃ (r : ℕ) (_ : Fact r.Prime) (A : Type) (_ : AddCommGroup A) (_ : Module (ZMod r) A)
      (H : Subgroup (A ≃ₗ[ZMod r] A)), Nat.card A = Nat.card X ∧ Group.IsSolvable H ∧
        IsIrreducibleLin H ∧ Nat.card G = Nat.card X * Nat.card H := by
  classical
  obtain ⟨r, hr, M, hMn, hMne, hmin, hcomm, hexp, hMtr, hfree, hcardM⟩ :=
    exists_regular_normal_ws2 (G := G) (X := X)
  have hrF : Fact r.Prime := ⟨hr⟩
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  -- the module structure
  have : IsMulCommutative M := ⟨⟨fun a b => Subtype.ext (hcomm a a.2 b b.2)⟩⟩
  have hmod : Module (ZMod r) (Additive M) := AddCommGroup.zmodModule (n := r) fun a => by
    apply Additive.toMul.injective
    apply Subtype.ext
    change ((Additive.toMul a : M) : G) ^ r = 1
    exact hexp _ (Additive.toMul a).2
  -- the point stabilizer acting by conjugation
  let S := stabilizer G x₀
  let ρ : S →* (Additive M ≃ₗ[ZMod r] Additive M) := (conjLinWS2 M r).comp S.subtype
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro h hh
    have hc : ∀ m ∈ M, (h : G) * m * (h : G)⁻¹ = m := by
      intro m hm
      have := congrArg (fun a : Additive M => ((Additive.toMul a : M) : G))
        (LinearEquiv.congr_fun hh (Additive.ofMul ⟨m, hm⟩))
      exact this
    refine Subtype.ext (eq_of_smul_eq_smul (α := X) fun y => ?_)
    obtain ⟨m, rfl⟩ := exists_smul_eq M x₀ y
    have hfix : (h : G) • x₀ = x₀ := h.2
    rw [Subgroup.coe_one, one_smul, Subgroup.smul_def]
    calc (h : G) • (m : G) • x₀ = ((h : G) * m * (h : G)⁻¹) • (h : G) • x₀ := by
          rw [smul_smul, smul_smul, inv_mul_cancel_right]
      _ = (m : G) • x₀ := by rw [hc m m.2, hfix]
  let H := ρ.range
  refine ⟨r, hrF, Additive M, inferInstance, hmod, H, ?_, ?_, ?_, ?_⟩
  · exact hcardM
  · exact Group.isSolvable_of_surjective ρ.rangeRestrict_surjective
  · -- irreducibility
    have hnt : Nontrivial (Additive M) := by
      have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hMne
      exact Additive.instNontrivial
    refine ⟨hnt, fun U hU => ?_⟩
    let N : Subgroup G :=
      { carrier := {g | ∃ hg : g ∈ M, Additive.ofMul (⟨g, hg⟩ : M) ∈ U}
        mul_mem' := fun {a b} ⟨ha, hau⟩ ⟨hb, hbu⟩ => ⟨M.mul_mem ha hb, by
          have := U.add_mem hau hbu
          exact this⟩
        one_mem' := ⟨M.one_mem, U.zero_mem⟩
        inv_mem' := fun {a} ⟨ha, hau⟩ => ⟨M.inv_mem ha, by
          have := U.neg_mem hau
          exact this⟩ }
    have hNM : N ≤ M := fun g hg => hg.1
    have hNn : N.Normal := by
      refine ⟨fun n ⟨hn, hnU⟩ g => ?_⟩
      obtain ⟨m, hm⟩ := exists_smul_eq M x₀ (g • x₀)
      have hs : (m : G)⁻¹ * g ∈ S := by
        change ((m : G)⁻¹ * g) • x₀ = x₀
        rw [mul_smul, ← hm, Subgroup.smul_def, inv_smul_smul]
      have hconj : g * n * g⁻¹ = ((m : G)⁻¹ * g) * n * ((m : G)⁻¹ * g)⁻¹ := by
        have hmem : ((m : G)⁻¹ * g) * n * ((m : G)⁻¹ * g)⁻¹ ∈ M :=
          hMn.conj_mem n hn _
        have h1 := hcomm _ (M.inv_mem m.2) _ hmem
        calc g * n * g⁻¹ = (m : G) * (((m : G)⁻¹ * g) * n * ((m : G)⁻¹ * g)⁻¹) * (m : G)⁻¹ := by
              group
          _ = ((m : G)⁻¹ * g) * n * ((m : G)⁻¹ * g)⁻¹ := by
              rw [mul_assoc, ← h1, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hconj]
      refine ⟨hMn.conj_mem n hn _, ?_⟩
      have := hU (ρ ⟨_, hs⟩) ⟨⟨_, hs⟩, rfl⟩ _ hnU
      exact this
    by_cases hN : N = ⊥
    · refine Or.inl ((Submodule.eq_bot_iff U).mpr fun a ha => ?_)
      have : ((Additive.toMul a : M) : G) ∈ N := ⟨(Additive.toMul a).2, ha⟩
      rw [hN, Subgroup.mem_bot] at this
      apply Additive.toMul.injective
      exact Subtype.ext this
    · have hNM' := hmin N hNn hN hNM
      refine Or.inr (Submodule.eq_top_iff'.mpr fun a => ?_)
      have : ((Additive.toMul a : M) : G) ∈ N := by rw [hNM']; exact (Additive.toMul a).2
      obtain ⟨_, ha⟩ := this
      exact ha
  · -- `|G| = |X| |G_x|`
    have hcardH : Nat.card H = Nat.card S :=
      (Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv).symm
    rw [hcardH, ← Subgroup.card_mul_index S, index_stabilizer, orbit_eq_univ, Set.ncard_univ,
      mul_comm]

end Affine

/-! ## The permutation bound -/

/-- `n³⁹ ≤ 24^{4n}` for `n ≥ 5`. -/
theorem pow_thirtynine_le_ws2 {n : ℕ} (hn : 5 ≤ n) : n ^ 39 ≤ 24 ^ (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 5 ^ 39 * (n + 1) ^ 39 ≤ 6 ^ 39 * n ^ 39 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 39
    have h2 : 6 ^ 39 * n ^ 39 ≤ 5 ^ 39 * (24 ^ 4 * n ^ 39) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by norm_num)
    have h3 : (n + 1) ^ 39 ≤ 24 ^ 4 * n ^ 39 := Nat.le_of_mul_le_mul_left (h1.trans h2)
      (by norm_num)
    calc (n + 1) ^ 39 ≤ 24 ^ 4 * n ^ 39 := h3
      _ ≤ 24 ^ 4 * 24 ^ (4 * n) := Nat.mul_le_mul_left _ ih
      _ = 24 ^ (4 * (n + 1)) := by rw [← pow_add]; ring_nf

/-- **The permutation bound** ([MW93, proof of Theorem 3.5, Step 2], [MW93, Corollary 3.6]):
a primitive solvable permutation group of degree `n` has order at most `24^{(n-1)/3}`, given
Pálfy–Wolf for solvable irreducible linear groups on spaces of size `n`. -/
theorem card_pow_three_le_of_isPreprimitive {X : Type} [Finite X]
    (hPW : ∀ (r : ℕ) [Fact r.Prime] (A : Type) [AddCommGroup A] [Module (ZMod r) A]
      [FiniteDimensional (ZMod r) A] [Nontrivial A] (H : Subgroup (A ≃ₗ[ZMod r] A)),
      Nat.card A = Nat.card X → Group.IsSolvable H → IsIrreducibleLin H →
        24 ^ 4 * Nat.card H ^ 12 ≤ Nat.card A ^ 27)
    (S : Subgroup (Equiv.Perm X)) [Group.IsSolvable S] [IsPreprimitive S X] :
    Nat.card S ^ 3 ≤ 24 ^ (Nat.card X - 1) := by
  set n := Nat.card X with hn
  by_cases hn5 : n ≤ 4
  · have hS : Nat.card S ≤ n.factorial := by
      rw [hn, ← Nat.card_perm]
      exact Subgroup.card_le_card_group S
    calc Nat.card S ^ 3 ≤ n.factorial ^ 3 := Nat.pow_le_pow_left hS 3
      _ ≤ 24 ^ (n - 1) := by interval_cases n <;> norm_num [Nat.factorial]
  push Not at hn5
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hrF, A, hA, hmod, H, hcardA, hHsolv, hHirr, hcardS⟩ :=
    exists_affine_of_isPreprimitive (G := S) (X := X)
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have : FiniteDimensional (ZMod r) A := Module.Finite.of_finite
  have hntA : Nontrivial A := hHirr.1
  have hH := hPW r A H hcardA hHsolv hHirr
  rw [hcardA] at hH
  have h12 : (Nat.card S ^ 3) ^ 4 ≤ (24 ^ (n - 1)) ^ 4 := by
    have hkey : 24 ^ 4 * Nat.card S ^ 12 ≤ 24 ^ 4 * 24 ^ (4 * (n - 1)) := by
      calc 24 ^ 4 * Nat.card S ^ 12 = n ^ 12 * (24 ^ 4 * Nat.card H ^ 12) := by
            rw [hcardS]; ring
        _ ≤ n ^ 12 * n ^ 27 := Nat.mul_le_mul_left _ hH
        _ = n ^ 39 := by ring
        _ ≤ 24 ^ (4 * n) := pow_thirtynine_le_ws2 hn5
        _ = 24 ^ 4 * 24 ^ (4 * (n - 1)) := by
            rw [← pow_add]; congr 1; omega
    have := Nat.le_of_mul_le_mul_left hkey (by norm_num)
    rw [← pow_mul, ← pow_mul, mul_comm (n - 1) 4]
    simpa using this
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h12

end ShortestVectorLIP.HM16
