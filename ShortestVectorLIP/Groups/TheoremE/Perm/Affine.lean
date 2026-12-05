import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.HM16.Bounds.PermPrimitive

/-!
# Theorem E, (B): the primitive affine case (M10, work package C)

This file proves `permAffineCase_holds : PermAffineCase`, the case of (B) in
`docs/notes/M10-study.md`, §5.2: "primitive with an abelian minimal normal subgroup `N`: `N`
regular elementary abelian, `t = q^m`, `H = N ⋊ H_x`, `H_x ↪ GL_m(q)`; `|H| ≤ q^m |GL_m(q)|`".

Let `H ≤ Sym(X)` be primitive with a nontrivial abelian normal subgroup `N`. A minimal normal
subgroup `M` of `H` inside `N` is abelian. It is transitive (a nontrivial normal subgroup of a
primitive group), hence regular (an abelian transitive group acts freely), so `|M| = |X| = t`, and
it is elementary abelian of prime exponent `q` (its `q`-torsion is a nontrivial normal subgroup).
This is the argument of `HM16.exists_regular_normal_ws2`, which obtains an abelian minimal normal
subgroup from solvability instead (`exists_prime_regular_of_minimal_abelian`). So `M` is an
`m`-dimensional `𝔽_q`-space with `q ^ m = t`, `m ≥ 1`, and a point stabilizer `H_x` acts
faithfully on it by conjugation (`HM16.conjLinWS2`), so `|H_x| ≤ |GL_m(q)|`. With
`|H| = t |H_x|` (orbit–stabilizer) this gives the bound.

## Main results

* `exists_prime_regular_of_minimal_abelian`: an abelian minimal normal subgroup of a primitive
  group is regular and elementary abelian.
* `permAffineCase_holds`: the interface `PermAffineCase`.
-/

namespace ShortestVectorLIP.TheoremE

open MulAction

attribute [local instance] IsMulCommutative.instCommGroup

/-- **An abelian minimal normal subgroup of a primitive group is regular and elementary
abelian.** Let a finite group `G` act faithfully and primitively on `X`, `|X| ≥ 2`, and let `M` be a
minimal normal subgroup of `G` that is abelian. Then `M` has prime exponent `r`, acts transitively
and freely on `X`, and `|M| = |X|`. (The argument of `HM16.exists_regular_normal_ws2`, where `G`
is solvable.) -/
theorem exists_prime_regular_of_minimal_abelian {G X : Type} [Group G] [Finite G]
    [MulAction G X] [Finite X] [FaithfulSMul G X] [IsPreprimitive G X] [Nontrivial X]
    (M : Subgroup G) [hMn : M.Normal] (hMne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≤ M → N = M)
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) :
    ∃ r : ℕ, r.Prime ∧ (∀ u ∈ M, u ^ r = 1) ∧ IsPretransitive M X ∧
      (∀ u ∈ M, ∀ x : X, u • x = x → u = 1) ∧ Nat.card M = Nat.card X := by
  classical
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne X
  -- `M` is transitive
  have hMtr : IsPretransitive M X := by
    refine IsQuasiPreprimitive.isPretransitive_of_normal fun hfix => hMne ?_
    refine eq_bot_iff.mpr fun u hu => (Subgroup.mem_bot).mpr ?_
    refine eq_of_smul_eq_smul (α := X) fun x => ?_
    have hx : x ∈ fixedPoints M X := by rw [hfix]; exact Set.mem_univ x
    rw [one_smul]
    exact hx ⟨u, hu⟩
  -- `M` acts freely
  have hfree : ∀ u ∈ M, ∀ x : X, u • x = x → u = 1 := by
    intro u hu x hx
    refine eq_of_smul_eq_smul (α := X) fun y => ?_
    obtain ⟨u', hu'⟩ := exists_smul_eq M x y
    rw [one_smul, ← hu', Subgroup.smul_def, smul_smul, hcomm u hu _ u'.2, ← smul_smul, hx]
  -- `|M| = |X|`
  have hcardM : Nat.card M = Nat.card X := by
    refine Nat.card_congr (Equiv.ofBijective (fun u : M => u • x₀) ⟨fun u u' h => ?_,
      fun y => exists_smul_eq M x₀ y⟩)
    have h' : ((u' : G)⁻¹ * u) • x₀ = x₀ := by
      simp only [Subgroup.smul_def] at h
      rw [mul_smul, h, inv_smul_smul]
    have := hfree _ (M.mul_mem (M.inv_mem u'.2) u.2) x₀ h'
    exact Subtype.ext (inv_mul_eq_one.mp this).symm
  -- a prime `r` with `M` of exponent `r`
  have hX1 : Nat.card X ≠ 1 := fun h =>
    hxy (Finite.card_le_one_iff_subsingleton.mp h.le |>.elim x₀ y₀)
  obtain ⟨r, hr, hrM⟩ := Nat.exists_prime_and_dvd (hcardM ▸ hX1)
  have hrF : Fact r.Prime := ⟨hr⟩
  have hexp : ∀ u ∈ M, u ^ r = 1 := by
    let Mr : Subgroup G :=
      { carrier := {g | g ∈ M ∧ g ^ r = 1}
        mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1, by
          rw [(Commute.mul_pow (hcomm a ha.1 b hb.1) r), ha.2, hb.2, one_mul]⟩
        one_mem' := ⟨M.one_mem, one_pow r⟩
        inv_mem' := fun {a} ha => ⟨M.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have hMrn : Mr.Normal := ⟨fun n hn g => ⟨hMn.conj_mem n hn.1 g, by
      rw [conj_pow, hn.2, mul_one, mul_inv_cancel]⟩⟩
    have hMrne : Mr ≠ ⊥ := by
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' r hrM
      intro h
      have hmem : (u : G) ∈ Mr := ⟨u.2, by
        rw [← Subgroup.coe_pow, ← hu, pow_orderOf_eq_one, Subgroup.coe_one]⟩
      rw [h, Subgroup.mem_bot] at hmem
      have : u = 1 := Subtype.ext hmem
      rw [this, orderOf_one] at hu
      exact hr.one_lt.ne hu
    have hMrM := hmin Mr hMrn hMrne fun g hg => hg.1
    intro u hu
    rw [← hMrM] at hu
    exact hu.2
  exact ⟨r, hr, hexp, hMtr, hfree, hcardM⟩

/-- **(B), primitive affine case** (`docs/notes/M10-study.md`, §5.2). A primitive `H ≤ Sym(X)`,
`|X| = t ≥ 2`, with a nontrivial abelian normal subgroup has a regular elementary abelian normal
subgroup `M`, so `t = q ^ m` for a prime `q` and `m ≥ 1`; a point stabilizer embeds into
`GL_m(q)` by conjugation on `M`, so `|H| ≤ q ^ m |GL_m(q)|`. -/
theorem permAffineCase_holds : PermAffineCase := by
  intro t ht X _ hX H hpr hN
  obtain ⟨N, hNn, hNne, hNab⟩ := hN
  classical
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have := hpr
  -- a minimal normal subgroup inside `N`
  obtain ⟨M, ⟨hMn, hMne, hMN⟩, hmin⟩ := (wellFounded_lt (α := Subgroup H)).has_min
    {M : Subgroup H | M.Normal ∧ M ≠ ⊥ ∧ M ≤ N} ⟨N, hNn, hNne, le_rfl⟩
  have hmin' : ∀ L : Subgroup H, L.Normal → L ≠ ⊥ → L ≤ M → L = M := fun L hL hLne hLM =>
    by_contra fun h => hmin L ⟨hL, hLne, hLM.trans hMN⟩ (lt_of_le_of_ne hLM h)
  have hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := by
    intro a ha b hb
    have := hNab.is_comm.comm ⟨a, hMN ha⟩ ⟨b, hMN hb⟩
    exact congrArg Subtype.val this
  have := hMn
  obtain ⟨q, hq, hexp, hMtr, hfree, hcardM⟩ :=
    exists_prime_regular_of_minimal_abelian (X := X) M hMne hmin' hcomm
  -- `M` as an `𝔽_q`-space of dimension `m`, `q ^ m = t`
  have hqF : Fact q.Prime := ⟨hq⟩
  have : IsMulCommutative M := ⟨⟨fun a b => Subtype.ext (hcomm a a.2 b b.2)⟩⟩
  have hmod : Module (ZMod q) (Additive M) := AddCommGroup.zmodModule (n := q) fun a => by
    apply Additive.toMul.injective
    apply Subtype.ext
    change ((Additive.toMul a : M) : H) ^ q = 1
    exact hexp _ (Additive.toMul a).2
  have : Finite (Additive M) := inferInstanceAs (Finite M)
  have : FiniteDimensional (ZMod q) (Additive M) := Module.Finite.of_finite
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank (ZMod q) (Additive M) = m := ⟨_, rfl⟩
  let e : Additive M ≃ₗ[ZMod q] (Fin m → ZMod q) :=
    LinearEquiv.ofFinrankEq (R := ZMod q) (Additive M) (Fin m → ZMod q)
      (by rw [hm, Module.finrank_fin_fun])
  have hqm : q ^ m = t := by
    have h := Nat.card_congr e.toEquiv
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin]
      at h
    rw [← hX, ← hcardM, ← h]
    rfl
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero] at hqm
      omega
    · exact h0
  -- a point stabilizer acts faithfully on `M` by conjugation
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let S := stabilizer H x₀
  let ρ : S →* (Additive M ≃ₗ[ZMod q] Additive M) := (HM16.conjLinWS2 M q).comp S.subtype
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro h hh
    have hc : ∀ u ∈ M, (h : H) * u * (h : H)⁻¹ = u := by
      intro u hu
      have := congrArg (fun a : Additive M => ((Additive.toMul a : M) : H))
        (LinearEquiv.congr_fun hh (Additive.ofMul ⟨u, hu⟩))
      exact this
    refine Subtype.ext (eq_of_smul_eq_smul (α := X) fun y => ?_)
    obtain ⟨u, rfl⟩ := exists_smul_eq M x₀ y
    have hfix : (h : H) • x₀ = x₀ := h.2
    rw [Subgroup.coe_one, one_smul, Subgroup.smul_def]
    calc (h : H) • (u : H) • x₀ = ((h : H) * u * (h : H)⁻¹) • (h : H) • x₀ := by
          rw [smul_smul, smul_smul, inv_mul_cancel_right]
      _ = (u : H) • x₀ := by rw [hc u u.2, hfix]
  -- `GL(M) ≅ GL_m(q)`
  let φ : (Additive M ≃ₗ[ZMod q] Additive M) ≃* GL (Fin m) (ZMod q) :=
    (HM16.conjEquiv e).trans (HM16.glEquiv (Fin m) (ZMod q)).symm
  have hS : Nat.card S ≤ Nat.card (GL (Fin m) (ZMod q)) :=
    Nat.card_le_card_of_injective (φ ∘ ρ) (φ.injective.comp hρ)
  -- `|H| = |X| |H_x|`
  have hHcard : Nat.card H = Nat.card X * Nat.card S := by
    rw [← Subgroup.card_mul_index S, index_stabilizer, orbit_eq_univ, Set.ncard_univ, mul_comm]
  refine ⟨q, m, hq, hm1, hqm, ?_⟩
  rw [hHcard, hX, ← hqm]
  exact Nat.mul_le_mul_left _ hS

end ShortestVectorLIP.TheoremE
