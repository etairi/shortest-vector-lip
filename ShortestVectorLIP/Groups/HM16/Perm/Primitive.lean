import ShortestVectorLIP.Groups.HM16.Bounds.PermPrimitive
import ShortestVectorLIP.Groups.HM16.Perm.Count
import ShortestVectorLIP.Groups.HM16.Perm.Small

/-!
# Distinguishing 4-colourings of primitive solvable permutation groups (M5, workstream WS4)

This file proves `primitiveDistinguishing4_of : PalfyWolf → PrimitiveDistinguishing4`: a
primitive solvable permutation group `G` on a finite set `X` preserves only trivially some
colouring of `X` with `4` colours. This is the input of [Ser96, proof of Theorem 1.2] (there
taken from Gluck's theorem, with the exceptional degrees checked in GAP).

Let `n = |X|`. For `n ≤ 4` an injective colouring works. Otherwise `G` has a regular normal
elementary abelian `r`-subgroup `M` (`exists_regular_normal_ws2`, WS2), so `n = r^d`, and
`G = M ⋊ G_x` with `G_x` acting faithfully and irreducibly on `M`.

* **Fixed points** (`pd_card_fixedBy_le`): for `g ≠ 1` fixing a point `y`, the fixed points of
  `g` are the `m y` with `m ∈ C_M(g)`, a proper subgroup of `M`; so `|C_X(g)| ≤ n/r`. Hence `g`
  has at most `(n + n/r)/2` cycles (`cnt_two_mul_cycles_le`).
* **Counting** (`cnt_exists_distinguishing`): it suffices that `|G| 4^{(n + n/r)/2} ≤ 4^n`. For
  `d = 1` and `r ≥ 7`, `|G| ≤ r (r - 1)`. For `d ≥ 2` and `n ≥ 25`, `|G| = n |G_x|` with
  `24⁴ |G_x|¹² ≤ n²⁷` (Pálfy–Wolf), and `n³⁹ ≤ 24⁴ 4^{12(n - ⌊3n/4⌋)}` (true for `n = 25, 27` and
  `n ≥ 29`; the prime powers `≥ 25` avoid `26` and `28`).
* **Degrees `5, 8, 9, 16`**: `X ≅ 𝔽_r^d` with `G` acting by affine maps (conjugation on `M`
  plus a translation, `pd_of_rigid`), and the rigid colourings of `Groups/HM16/Perm/Small.lean`
  are preserved by no affine map other than the identity.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (proof of Theorem 1.2).
* [MW93] O. Manz and T. R. Wolf, *Representations of Solvable Groups*, LMS Lecture Note Series
  185, Cambridge University Press, 1993 (Theorem 3.5, Corollary 3.6, §5).
-/

namespace ShortestVectorLIP.HM16

open MulAction

attribute [local instance] IsMulCommutative.instCommGroup

section Regular

variable {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X] {M : Subgroup G}

/-- **Fixed points in a group with a regular normal subgroup** of order `r^d`: an element
`g ≠ 1` fixes at most `r^d / r` points. -/
theorem pd_card_fixedBy_le [Finite G] [Finite X] [M.Normal] {r d : ℕ} (hr : r.Prime)
    (htr : IsPretransitive M X) (hfree : ∀ m ∈ M, ∀ x : X, m • x = x → m = 1)
    (hcard : Nat.card M = r ^ d) {g : G} (hg : g ≠ 1) :
    Nat.card (fixedBy X g) ≤ r ^ d / r := by
  classical
  by_cases hy : ∃ y : X, g • y = y
  swap
  · push Not at hy
    have : fixedBy X g = ∅ := Set.eq_empty_of_forall_notMem fun y hy' => hy y hy'
    rw [this]
    simp
  obtain ⟨y, hy⟩ := hy
  let C : Subgroup G := M ⊓ Subgroup.centralizer {g}
  have hmg : ∀ m : C, g * (m : G) = m * g := fun m =>
    (Subgroup.mem_centralizer_singleton_iff.mp m.2.2).symm
  -- `m ↦ m y` maps `C_M(g)` onto the fixed points of `g`.
  have hsurj : Function.Surjective fun m : C => (⟨(m : G) • y, by
      rw [mem_fixedBy, smul_smul, hmg m, mul_smul, hy]⟩ : fixedBy X g) := by
    rintro ⟨z, hz⟩
    obtain ⟨⟨m, hm⟩, rfl⟩ := exists_smul_eq M y z
    have hconj : g * m * g⁻¹ ∈ M := (inferInstance : M.Normal).conj_mem m hm g
    have hfix : (m⁻¹ * (g * m * g⁻¹)) • y = y := by
      have hz' : g • (m • y) = m • y := hz
      have hgi : g⁻¹ • y = y := by
        conv_lhs => rw [← hy]
        rw [inv_smul_smul]
      simp only [mul_smul, hgi, hz', inv_smul_smul]
    have h1 := hfree _ (M.mul_mem (M.inv_mem hm) hconj) y hfix
    have hcomm : g * m = m * g := by
      have : g * m * g⁻¹ = m := (inv_mul_eq_one.mp h1).symm
      calc g * m = g * m * g⁻¹ * g := by group
        _ = m * g := by rw [this]
    exact ⟨⟨m, hm, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm⟩, rfl⟩
  have h1 : Nat.card (fixedBy X g) ≤ Nat.card C := Nat.card_le_card_of_surjective _ hsurj
  -- `C_M(g)` is a proper subgroup of `M`.
  have hCM : C ≤ M := inf_le_left
  have hCne : Nat.card C ≠ Nat.card M := by
    intro he
    have hCeq : C = M := Subgroup.eq_of_le_of_card_ge hCM he.symm.le
    apply hg
    refine eq_of_smul_eq_smul (α := X) fun x => ?_
    obtain ⟨⟨m, hm⟩, rfl⟩ := exists_smul_eq M y x
    have hmC : m ∈ C := hCeq ▸ hm
    have hc : g * m = m * g := (Subgroup.mem_centralizer_singleton_iff.mp hmC.2).symm
    rw [one_smul, Subgroup.mk_smul, smul_smul, hc, ← smul_smul, hy]
  have hdvd : Nat.card C ∣ r ^ d := hcard ▸ Subgroup.card_dvd_of_le hCM
  obtain ⟨k, hk, hCk⟩ := (Nat.dvd_prime_pow hr).mp hdvd
  have hkd : k < d := by
    rcases lt_or_eq_of_le hk with h | h
    · exact h
    · exact absurd (hCk.trans (h ▸ hcard.symm)) hCne
  calc Nat.card (fixedBy X g) ≤ r ^ k := hCk ▸ h1
    _ ≤ r ^ (d - 1) := Nat.pow_le_pow_right hr.pos (by omega)
    _ = r ^ d / r := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ, Nat.mul_div_cancel _ hr.pos, Nat.add_sub_cancel]

/-- **Affine actions and rigid colourings**: if `X ≅ V` with `V` an `r^d`-element `𝔽_r`-space
and every `g` acts by an affine map `v ↦ φ_g v + τ_g`, a rigid colouring of `𝔽_r^d` gives a
colouring of `X` preserved only by the identity. -/
theorem pd_of_affine {V : Type} [AddCommGroup V] {r d : ℕ} [Fact r.Prime] [Module (ZMod r) V]
    [Module.Finite (ZMod r) V] (hdim : Module.finrank (ZMod r) V = d) (ι : V ≃ X)
    (φ : G → V →+ V) (τ : G → V) (hact : ∀ g v, g • ι v = ι (φ g v + τ g))
    {c₀ : (Fin d → ZMod r) → Fin 4} (hrig : AffRigid d r c₀) :
    ∃ c : X → Fin 4, ∀ g : G, (∀ x, c (g • x) = c x) → g = 1 := by
  let E := (Module.finBasisOfFinrankEq (ZMod r) V hdim).equivFun
  refine ⟨fun x => c₀ (E (ι.symm x)), fun g hg => ?_⟩
  let F : (Fin d → ZMod r) →+ (Fin d → ZMod r) :=
    E.toLinearMap.toAddMonoidHom.comp ((φ g).comp E.symm.toLinearMap.toAddMonoidHom)
  have hFv : ∀ v, F v + E (τ g) = E (φ g (E.symm v) + τ g) := fun v => by
    rw [map_add]
    rfl
  have hF : ∀ v, c₀ (F v + E (τ g)) = c₀ v := by
    intro v
    have h1 := hg (ι (E.symm v))
    simp only [hact, Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at h1
    rw [hFv]
    exact h1
  have hid := hrig F (E (τ g)) hF
  refine eq_of_smul_eq_smul (α := X) fun x => ?_
  rw [one_smul, ← ι.apply_symm_apply x, hact]
  congr 1
  apply E.injective
  have := hid (E (ι.symm x))
  rwa [hFv, LinearEquiv.symm_apply_apply] at this

/-- **The affine identification** ([MW93, comments after Theorem 2.1]): if `M` is a regular
normal elementary abelian subgroup of order `r^d`, `X ≅ 𝔽_r^d` with `G` acting by affine maps
(conjugation on `M` plus a translation), so a rigid colouring of `𝔽_r^d` (`AffRigid`) gives a
distinguishing colouring of `X`. -/
theorem pd_of_rigid [Finite G] [Nonempty X] [hMn : M.Normal] {r d : ℕ} [hr : Fact r.Prime]
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) (hexp : ∀ m ∈ M, m ^ r = 1)
    (htr : IsPretransitive M X) (hfree : ∀ m ∈ M, ∀ x : X, m • x = x → m = 1)
    (hcard : Nat.card M = r ^ d) {c₀ : (Fin d → ZMod r) → Fin 4} (hrig : AffRigid d r c₀) :
    ∃ c : X → Fin 4, ∀ g : G, (∀ x, c (g • x) = c x) → g = 1 := by
  have : IsMulCommutative M := ⟨⟨fun a b => Subtype.ext (hcomm a a.2 b b.2)⟩⟩
  let hmod : Module (ZMod r) (Additive M) := AddCommGroup.zmodModule (n := r) fun a => by
    apply Additive.toMul.injective
    apply Subtype.ext
    change ((Additive.toMul a : M) : G) ^ r = 1
    exact hexp _ (Additive.toMul a).2
  have hfin : Module.Finite (ZMod r) (Additive M) := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod r) (Additive M) = d := by
    have h1 : Nat.card (Additive M) = Nat.card (ZMod r) ^ Module.finrank (ZMod r) (Additive M) :=
      @Module.natCard_eq_pow_finrank (ZMod r) (Additive M) _ _ hmod hfin
    rw [Nat.card_zmod] at h1
    have h2 : Nat.card (Additive M) = r ^ d := hcard
    exact Nat.pow_right_injective hr.out.two_le (h1.symm.trans h2)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  choose μ hμ using fun x : X => exists_smul_eq M x₀ x
  have hμuniq : ∀ (m : M) (x : X), m • x₀ = x → μ x = m := by
    intro m x hmx
    have h1 : ((m : G)⁻¹ * (μ x : G)) • x₀ = x₀ := by
      rw [mul_smul, ← Subgroup.smul_def, hμ x, ← hmx, Subgroup.smul_def, inv_smul_smul]
    have := hfree _ (M.mul_mem (M.inv_mem m.2) (μ x).2) x₀ h1
    exact Subtype.ext (inv_mul_eq_one.mp this).symm
  let ι : Additive M ≃ X :=
    { toFun := fun w => Additive.toMul w • x₀
      invFun := fun x => Additive.ofMul (μ x)
      left_inv := fun w => by
        change Additive.ofMul (μ (Additive.toMul w • x₀)) = w
        rw [hμuniq _ _ rfl, ofMul_toMul]
      right_inv := fun x => hμ x }
  refine @pd_of_affine G X _ _ _ (Additive M) _ r d _ hmod hfin hdim ι (fun g => conjAddWS2 M g)
    (fun g => Additive.ofMul (μ (g • x₀))) (fun g w => ?_) c₀ hrig
  change g • (Additive.toMul w • x₀) = Additive.toMul (conjAddWS2 M g w +
    Additive.ofMul (μ (g • x₀))) • x₀
  rw [toMul_add, Subgroup.smul_def, Subgroup.smul_def, Subgroup.coe_mul, mul_smul, toMul_ofMul,
    ← Subgroup.smul_def (μ (g • x₀)), hμ (g • x₀), conjAddWS2_apply, smul_smul, smul_smul,
    inv_mul_cancel_right]

end Regular

/-! ## Arithmetic -/

/-- `(2t + 1) 2t ≤ 4^t` for `t ≥ 3`. -/
theorem pd_arith_prime {t : ℕ} (ht : 3 ≤ t) : (2 * t + 1) * (2 * t) ≤ 4 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith

/-- `n³⁹ ≤ 24⁴ 2^{6n}` for `n ≥ 29`. -/
theorem pd_arith_big {n : ℕ} (hn : 29 ≤ n) : n ^ 39 ≤ 24 ^ 4 * 2 ^ (6 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 29 ^ 39 * (n + 1) ^ 39 ≤ 30 ^ 39 * n ^ 39 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 39
    have h2 : 30 ^ 39 * n ^ 39 ≤ 29 ^ 39 * (64 * n ^ 39) := by
      calc 30 ^ 39 * n ^ 39 ≤ (64 * 29 ^ 39) * n ^ 39 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 29 ^ 39 * (64 * n ^ 39) := by ring
    have h3 : (n + 1) ^ 39 ≤ 64 * n ^ 39 :=
      Nat.le_of_mul_le_mul_left (h1.trans h2) (by positivity)
    calc (n + 1) ^ 39 ≤ 64 * n ^ 39 := h3
      _ ≤ 64 * (24 ^ 4 * 2 ^ (6 * n)) := Nat.mul_le_mul_left _ ih
      _ = 24 ^ 4 * 2 ^ (6 * (n + 1)) := by ring

/-- **The Pálfy–Wolf count**: if `24⁴ h¹² ≤ n²⁷` and `n ∈ {25, 27}` or `n ≥ 29`, then
`n h ≤ 4^{n - ⌊3n/4⌋}`. -/
theorem pd_arith_main {n h : ℕ} (hn : n = 25 ∨ n = 27 ∨ 29 ≤ n)
    (hPW : 24 ^ 4 * h ^ 12 ≤ n ^ 27) : n * h ≤ 4 ^ (n - 3 * n / 4) := by
  have key : n ^ 39 ≤ 24 ^ 4 * (4 ^ (n - 3 * n / 4)) ^ 12 := by
    rcases hn with rfl | rfl | hn
    · norm_num
    · norm_num
    · have h2 : 2 ^ (6 * n) ≤ (4 ^ (n - 3 * n / 4)) ^ 12 := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (pd_arith_big hn).trans (Nat.mul_le_mul_left _ h2)
  have h1 : 24 ^ 4 * (n * h) ^ 12 ≤ 24 ^ 4 * (4 ^ (n - 3 * n / 4)) ^ 12 := by
    calc 24 ^ 4 * (n * h) ^ 12 = n ^ 12 * (24 ^ 4 * h ^ 12) := by ring
      _ ≤ n ^ 12 * n ^ 27 := Nat.mul_le_mul_left _ hPW
      _ = n ^ 39 := by ring
      _ ≤ _ := key
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp (Nat.le_of_mul_le_mul_left h1 (by norm_num))

/-! ## Linear groups on a space of prime order -/

/-- A linear group on a space of prime order `q` has order at most `q - 1`. -/
theorem pd_card_le_of_prime_card {s : ℕ} {A : Type} [AddCommGroup A] [Module (ZMod s) A]
    (H : Subgroup (A ≃ₗ[ZMod s] A)) (hA : (Nat.card A).Prime) : Nat.card H ≤ Nat.card A - 1 := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero hA.ne_zero
  have : Fact (Nat.card A).Prime := ⟨hA⟩
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp hA.one_lt
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have htop : AddSubgroup.zmultiples a = ⊤ := by
    refine (AddSubgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left fun h => ha ?_
    have := AddSubgroup.mem_zmultiples a
    rwa [h, AddSubgroup.mem_bot] at this
  let φ : H → {x : A // x ≠ 0} := fun h =>
    ⟨(h : A ≃ₗ[ZMod s] A) a, (LinearEquiv.map_ne_zero_iff _).mpr ha⟩
  have hinj : Function.Injective φ := by
    intro h₁ h₂ he
    have he' : (h₁ : A ≃ₗ[ZMod s] A) a = (h₂ : A ≃ₗ[ZMod s] A) a := congrArg Subtype.val he
    refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    have hx : x ∈ AddSubgroup.zmultiples a := htop ▸ AddSubgroup.mem_top x
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [map_zsmul, map_zsmul, he']
  have := Fintype.ofFinite A
  calc Nat.card H ≤ Nat.card {x : A // x ≠ 0} := Nat.card_le_card_of_injective φ hinj
    _ = Nat.card A - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]

/-! ## The main theorem -/

/-- Prime powers: `r^d = q^k` with `r, q` prime and `d ≥ 1` forces `r = q`, `d = k`. -/
theorem pd_prime_pow_eq {r q d k : ℕ} (hr : r.Prime) (hq : q.Prime) (hd : 1 ≤ d)
    (h : r ^ d = q ^ k) : r = q ∧ d = k := by
  have hrq : r = q := by
    have : r ∣ q ^ k := h ▸ dvd_pow_self r (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow this)
  subst hrq
  exact ⟨rfl, Nat.pow_right_injective hr.two_le h⟩

/-- **Distinguishing `4`-colourings of primitive solvable groups**, for an abstract faithful
action. -/
theorem pd_main (hPW : PalfyWolf) {G X : Type} [Group G] [Finite G] [MulAction G X] [Finite X]
    [FaithfulSMul G X] [Group.IsSolvable G] [IsPreprimitive G X] :
    ∃ c : X → Fin 4, ∀ g : G, (∀ x, c (g • x) = c x) → g = 1 := by
  classical
  by_cases hn4 : Nat.card X ≤ 4
  · have := Fintype.ofFinite X
    obtain ⟨e⟩ : Nonempty (X ↪ Fin 4) := Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hn4)
    exact ⟨e, fun g hg => eq_of_smul_eq_smul fun x => by rw [one_smul]; exact e.injective (hg x)⟩
  push Not at hn4
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr, M, hMn, -, -, hcomm, hexp, htr, hfree, hcardM⟩ :=
    exists_regular_normal_ws2 (G := G) (X := X)
  have hrF : Fact r.Prime := ⟨hr⟩
  have hP : IsPGroup r M := fun m =>
    ⟨1, Subtype.ext (by rw [pow_one, Subgroup.coe_pow]; exact hexp _ m.2)⟩
  obtain ⟨d, hd⟩ := hP.exists_card_eq
  set n := Nat.card X with hn
  have hnd : n = r ^ d := hcardM.symm.trans hd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, pow_zero] at hnd
      omega
    · exact h
  -- The degrees `5, 8, 9, 16`: rigid colourings.
  by_cases hsmall : n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 16
  · rcases hsmall with h | h | h | h
    · obtain ⟨rfl, rfl⟩ := pd_prime_pow_eq hr (by norm_num) hd1 (hnd ▸ h : r ^ d = 5 ^ 1)
      exact pd_of_rigid hcomm hexp htr hfree hd sm51_rigid
    · obtain ⟨rfl, rfl⟩ := pd_prime_pow_eq hr (by norm_num) hd1 (hnd ▸ h : r ^ d = 2 ^ 3)
      exact pd_of_rigid hcomm hexp htr hfree hd sm32_rigid
    · obtain ⟨rfl, rfl⟩ := pd_prime_pow_eq hr (by norm_num) hd1 (hnd ▸ h : r ^ d = 3 ^ 2)
      exact pd_of_rigid hcomm hexp htr hfree hd sm23_rigid
    · obtain ⟨rfl, rfl⟩ := pd_prime_pow_eq hr (by norm_num) hd1 (hnd ▸ h : r ^ d = 2 ^ 4)
      exact pd_of_rigid hcomm hexp htr hfree hd sm42_rigid
  -- Otherwise: counting.
  have hfix : ∀ g : G, g ≠ 1 → Nat.card (fixedBy X g) ≤ n / r := fun g hg => by
    rw [hnd]
    exact pd_card_fixedBy_le hr htr hfree hd hg
  have hcyc : ∀ g : G, g ≠ 1 → cntCycles X g ≤ (n + n / r) / 2 := fun g hg => by
    have h1 := cnt_two_mul_cycles_le (X := X) g
    have h2 := hfix g hg
    omega
  refine cnt_exists_distinguishing _ hcyc ?_
  obtain ⟨r', hr', A, hA, hmod, H, hcardA, hHs, hHirr, hcardG⟩ :=
    exists_affine_of_isPreprimitive (G := G) (X := X)
  rw [hcardG]
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · -- `d = 1`: `|G_x| ≤ r - 1`.
    have hd1' : d = 1 := by omega
    subst hd1'
    rw [pow_one] at hnd
    have hH : Nat.card H ≤ n - 1 := by
      have := pd_card_le_of_prime_card H (by rw [hcardA, ← hn, hnd]; exact hr)
      rwa [hcardA, ← hn] at this
    have hr7 : 7 ≤ r := by
      by_contra h
      push Not at h
      have h5 : 5 ≤ r := by omega
      interval_cases r
      · exact hsmall (Or.inl hnd)
      · norm_num at hr
    obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := by
      have := hr.eq_one_or_self_of_dvd 2
      exact ⟨r / 2, by
        rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
        · exfalso
          have h2 := this ⟨k, by omega⟩
          omega
        · omega⟩
    have hm : (n + n / (2 * t + 1)) / 2 = t + 1 := by
      rw [hnd, Nat.div_self (by omega)]
      omega
    rw [hm]
    calc n * Nat.card H * 4 ^ (t + 1) ≤ ((2 * t + 1) * (2 * t)) * 4 ^ (t + 1) := by
          apply Nat.mul_le_mul_right
          rw [hnd]
          exact Nat.mul_le_mul_left _ (by rw [hnd] at hH; omega)
      _ ≤ 4 ^ t * 4 ^ (t + 1) := Nat.mul_le_mul_right _ (pd_arith_prime (by omega))
      _ = 4 ^ n := by rw [← pow_add, hnd]; congr 1; omega
  · -- `d ≥ 2`, `n ≥ 25`: Pálfy–Wolf.
    have hbig : n = 25 ∨ n = 27 ∨ 29 ≤ n := by
      by_contra hne
      push Not at hne
      have hr5 : r ≤ 5 := by
        have : r ^ 2 ≤ r ^ d := Nat.pow_le_pow_right hr.pos hd2
        nlinarith
      have hd4 : d ≤ 4 := by
        by_contra hd5
        have : 2 ^ 5 ≤ r ^ d :=
          (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hr.two_le d)
        omega
      have hr2 := hr.two_le
      interval_cases r <;> interval_cases d <;> simp_all
    have : Finite A := Nat.finite_of_card_ne_zero (by omega)
    have : FiniteDimensional (ZMod r') A := Module.Finite.of_finite
    have : Nontrivial A := hHirr.1
    have hpw := hPW r' A H hHs hHirr.isCompletelyReducibleLin
    rw [hcardA] at hpw
    have hmain := pd_arith_main hbig hpw
    have hm : (n + n / r) / 2 ≤ 3 * n / 4 := by
      have : n / r ≤ n / 2 := Nat.div_le_div_left hr.two_le (by norm_num)
      omega
    calc n * Nat.card H * 4 ^ ((n + n / r) / 2) ≤ 4 ^ (n - 3 * n / 4) * 4 ^ (3 * n / 4) :=
          Nat.mul_le_mul hmain (Nat.pow_le_pow_right (by norm_num) hm)
      _ = 4 ^ n := by rw [← pow_add]; congr 1; omega

/-- **Distinguishing `4`-colourings of primitive solvable permutation groups**
(`PrimitiveDistinguishing4`), from Pálfy–Wolf (`PalfyWolf`). -/
theorem primitiveDistinguishing4_of (hPW : PalfyWolf) : PrimitiveDistinguishing4 := by
  intro X _ G hG hprim
  obtain ⟨c, hc⟩ := pd_main hPW (G := G) (X := X)
  exact ⟨c, fun g hg h => congrArg Subtype.val (hc ⟨g, hg⟩ h)⟩


end ShortestVectorLIP.HM16
