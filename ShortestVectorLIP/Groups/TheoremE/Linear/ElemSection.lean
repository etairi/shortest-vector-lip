import ShortestVectorLIP.Groups.TheoremE.Linear.QuotAut
import ShortestVectorLIP.Groups.Fitting.Basic

/-!
# Theorem E: an elementary abelian section `M / Z(G)` (M10, work package D)

The first step of the primitive case with `F(G) > Z(G)` of statement (A) of Theorem E
(`docs/notes/M10-study.md`, §5.2: "`M/Z(G)` minimal normal in `G/Z(G)` inside `F(G)/Z(G)`, so
elementary abelian of order `q^{2m}`; `[M, M] ≤ Ω₁(Z(G))`"). Minimality is not needed: from a
nilpotent normal subgroup `N ⊄ Z(Γ)` of a finite group `Γ` we construct a normal subgroup `M`
with `Z(Γ) < M ≤ N Z(Γ)`, `⁅M, M⁆ ⊆ Z(Γ)` and `x^q ∈ Z(Γ)` for `x ∈ M`, for a prime `q`
(`exists_elemSection`).

## Construction

* `exists_mem_not_mem_commutator_mem`: some `x ∈ N`, `x ∉ Z`, has `⁅x, N⁆ ⊆ Z` (take `x` in
  the first term of the upper central series of `N` not contained in `Z`).
* `q` is a prime divisor of the order `k` of `x Z` in `Γ / Z`, and `x^{k/q}` has order `q`
  modulo `Z`.
* `elemSection Z N q = {g ∈ N Z | ⁅g, N⁆ ⊆ Z, g^q ∈ Z}`, a normal subgroup containing `Z` and
  `x^{k/q}`; it is nilpotent since it lies in `N Z` (Fitting's theorem, `isNilpotent_sup`).

## References

* `docs/notes/M10-study.md`, §5.2 (primitive case, `F(G) > Z(G)`).
-/

namespace ShortestVectorLIP.TheoremE

open scoped commutatorElement

variable {Γ : Type*} [Group Γ]

/-- **In a nilpotent subgroup `N ⊄ Z`, some `x ∈ N`, `x ∉ Z`, has `⁅x, N⁆ ⊆ Z`**: take `x` in
the first term of the upper central series of `N` that is not contained in `Z`. -/
theorem exists_mem_not_mem_commutator_mem {N Z : Subgroup Γ} [Group.IsNilpotent N]
    (hN : ¬ N ≤ Z) : ∃ x ∈ N, x ∉ Z ∧ ∀ y ∈ N, ⁅x, y⁆ ∈ Z := by
  classical
  have hex : ∃ k, ¬ (Subgroup.upperCentralSeries N k).map N.subtype ≤ Z := by
    refine ⟨Group.nilpotencyClass N, ?_⟩
    rw [Subgroup.upperCentralSeries_nilpotencyClass, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
    exact hN
  obtain ⟨k, hk, hmin⟩ : ∃ k, ¬ (Subgroup.upperCentralSeries N k).map N.subtype ≤ Z ∧
      ∀ j < k, (Subgroup.upperCentralSeries N j).map N.subtype ≤ Z :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_not.mp (Nat.find_min hex hj)⟩
  cases k with
  | zero =>
    exact absurd (by rw [Subgroup.upperCentralSeries_zero, Subgroup.map_bot]; exact bot_le) hk
  | succ k =>
    obtain ⟨y₀, hy₀, hy₀Z⟩ :
        ∃ y₀ ∈ (Subgroup.upperCentralSeries N (k + 1)).map N.subtype, y₀ ∉ Z := by
      by_contra h
      push Not at h
      exact hk h
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy₀
    refine ⟨x, x.2, hy₀Z, fun y hy => ?_⟩
    have h1 := Subgroup.mem_upperCentralSeries_succ_iff.mp hx ⟨y, hy⟩
    have h2 := hmin k (Nat.lt_succ_self k) (Subgroup.mem_map_of_mem N.subtype h1)
    have h3 : N.subtype ⁅x, ⟨y, hy⟩⁆ = ⁅(x : Γ), y⁆ := by
      rw [map_commutatorElement]
      rfl
    rwa [h3] at h2

variable {Z : Subgroup Γ} [Z.Normal]

/-- **`{y | ⁅g, y⁆ ∈ Z}`** is a subgroup when `Z` is normal. -/
def commModRight (Z : Subgroup Γ) [Z.Normal] (g : Γ) : Subgroup Γ where
  carrier := {y | ⁅g, y⁆ ∈ Z}
  mul_mem' := by
    intro a b ha hb
    have : ⁅g, a * b⁆ = ⁅g, a⁆ * (a * ⁅g, b⁆ * a⁻¹) := by
      rw [HM16.commutator_mul_right_eq]
      group
    change ⁅g, a * b⁆ ∈ Z
    rw [this]
    exact Z.mul_mem ha (‹Z.Normal›.conj_mem _ hb a)
  one_mem' := by
    change ⁅g, 1⁆ ∈ Z
    rw [commutatorElement_one_right]
    exact Z.one_mem
  inv_mem' := by
    intro a ha
    change ⁅g, a⁻¹⁆ ∈ Z
    rw [HM16.commutator_inv_right_eq]
    have := ‹Z.Normal›.conj_mem _ (Z.inv_mem ha) a⁻¹
    rwa [inv_inv] at this

/-- If `⁅g, N⁆ ⊆ Z`, then `⁅g, N Z⁆ ⊆ Z`. -/
theorem commutator_mem_of_mem_sup_of_normal {N : Subgroup Γ} {g : Γ}
    (hg : ∀ y ∈ N, ⁅g, y⁆ ∈ Z) {y : Γ} (hy : y ∈ N ⊔ Z) : ⁅g, y⁆ ∈ Z := by
  have hZ : Z ≤ commModRight Z g := by
    intro z hz
    change ⁅g, z⁆ ∈ Z
    rw [commutatorElement_def]
    exact Z.mul_mem (‹Z.Normal›.conj_mem _ hz g) (Z.inv_mem hz)
  exact (sup_le (fun y hy => hg y hy) hZ : N ⊔ Z ≤ commModRight Z g) hy

/-- **The section** `{g ∈ N Z | ⁅g, N⁆ ⊆ Z, g^q ∈ Z}`, a subgroup when `Z` is normal (its
elements commute modulo `Z`). -/
def elemSection (Z N : Subgroup Γ) [Z.Normal] (q : ℕ) : Subgroup Γ where
  carrier := {g | g ∈ N ⊔ Z ∧ g ∈ commModSubgroup Z N ∧ g ^ q ∈ Z}
  mul_mem' := by
    rintro a b ⟨haN, haC, haq⟩ ⟨hbN, hbC, hbq⟩
    refine ⟨(N ⊔ Z).mul_mem haN hbN, (commModSubgroup Z N).mul_mem haC hbC, ?_⟩
    have hab : ⁅a, b⁆ ∈ Z := commutator_mem_of_mem_sup_of_normal haC hbN
    have hc : Commute (a : Γ ⧸ Z) (b : Γ ⧸ Z) := by
      have h1 : ⁅(a : Γ ⧸ Z), (b : Γ ⧸ Z)⁆ = 1 := by
        have := map_commutatorElement (QuotientGroup.mk' Z) a b
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply] at this
        rw [← this, QuotientGroup.eq_one_iff]
        exact hab
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul, hc.mul_pow,
      ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).mpr haq,
      (QuotientGroup.eq_one_iff _).mpr hbq, one_mul]
  one_mem' := ⟨(N ⊔ Z).one_mem, (commModSubgroup Z N).one_mem, by rw [one_pow]; exact Z.one_mem⟩
  inv_mem' := by
    rintro a ⟨haN, haC, haq⟩
    exact ⟨(N ⊔ Z).inv_mem haN, (commModSubgroup Z N).inv_mem haC, by
      rw [inv_pow]; exact Z.inv_mem haq⟩

/-- Membership in `elemSection Z N q`. -/
theorem mem_elemSection {N : Subgroup Γ} {q : ℕ} {g : Γ} :
    g ∈ elemSection Z N q ↔ g ∈ N ⊔ Z ∧ (∀ y ∈ N, ⁅g, y⁆ ∈ Z) ∧ g ^ q ∈ Z :=
  Iff.rfl

/-- `elemSection Z N q ≤ N Z`. -/
theorem elemSection_le_sup (N : Subgroup Γ) (q : ℕ) : elemSection Z N q ≤ N ⊔ Z :=
  fun _ hg => hg.1

/-- `Z ≤ elemSection Z N q`. -/
theorem le_elemSection (N : Subgroup Γ) (q : ℕ) : Z ≤ elemSection Z N q := by
  intro z hz
  refine ⟨(le_sup_right : Z ≤ N ⊔ Z) hz, fun y _ => ?_, Z.pow_mem hz q⟩
  rw [commutatorElement_def, mul_assoc, mul_assoc]
  exact Z.mul_mem hz (by rw [← mul_assoc]; exact ‹Z.Normal›.conj_mem _ (Z.inv_mem hz) y)

/-- `⁅M, M⁆ ⊆ Z` for `M = elemSection Z N q`. -/
theorem commutator_mem_of_mem_elemSection {N : Subgroup Γ} {q : ℕ} {x y : Γ}
    (hx : x ∈ elemSection Z N q) (hy : y ∈ elemSection Z N q) : ⁅x, y⁆ ∈ Z :=
  commutator_mem_of_mem_sup_of_normal hx.2.1 hy.1

/-- `elemSection Z N q` is normal when `N` is. -/
theorem normal_elemSection (N : Subgroup Γ) [N.Normal] (q : ℕ) : (elemSection Z N q).Normal := by
  refine ⟨fun g hg h => ⟨(Subgroup.sup_normal N Z).conj_mem _ hg.1 h, fun y hy => ?_, ?_⟩⟩
  · have hy' : h⁻¹ * y * h⁻¹⁻¹ ∈ N := ‹N.Normal›.conj_mem _ hy h⁻¹
    have : ⁅h * g * h⁻¹, y⁆ = h * ⁅g, h⁻¹ * y * h⁻¹⁻¹⁆ * h⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [this]
    exact ‹Z.Normal›.conj_mem _ (hg.2.1 _ hy') h
  · rw [conj_pow]
    exact ‹Z.Normal›.conj_mem _ hg.2.2 h

/-- **An elementary abelian section.** If a finite group `Γ` has a nilpotent normal subgroup
`N ⊄ Z(Γ)`, then for some prime `q` it has a nilpotent normal subgroup `M` with
`Z(Γ) ≤ M`, `M ⊄ Z(Γ)`, `⁅M, M⁆ ⊆ Z(Γ)` and `x^q ∈ Z(Γ)` for all `x ∈ M`. -/
theorem exists_elemSection [Finite Γ] {N : Subgroup Γ} [N.Normal] [Group.IsNilpotent N]
    (hN : ¬ N ≤ Subgroup.center Γ) :
    ∃ (q : ℕ) (M : Subgroup Γ), q.Prime ∧ M.Normal ∧ Group.IsNilpotent M ∧
      Subgroup.center Γ ≤ M ∧ ¬ M ≤ Subgroup.center Γ ∧
      (∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ Subgroup.center Γ) ∧
      (∀ x ∈ M, x ^ q ∈ Subgroup.center Γ) := by
  obtain ⟨x, hxN, hxZ, hx⟩ := exists_mem_not_mem_commutator_mem hN
  set k := orderOf (x : Γ ⧸ Subgroup.center Γ) with hk
  have hk1 : k ≠ 1 := by
    rw [hk, Ne, orderOf_eq_one_iff, QuotientGroup.eq_one_iff]
    exact hxZ
  have hk0 : 0 < k := orderOf_pos _
  have hq : k.minFac.Prime := Nat.minFac_prime hk1
  have hqk : k.minFac ∣ k := Nat.minFac_dvd k
  have hqle : k.minFac ≤ k := Nat.le_of_dvd hk0 hqk
  have hnil : Group.IsNilpotent (N ⊔ Subgroup.center Γ : Subgroup Γ) := isNilpotent_sup _ _
  refine ⟨k.minFac, elemSection (Subgroup.center Γ) N k.minFac, hq, normal_elemSection N _,
    isNilpotent_of_le_isNilpotent (elemSection_le_sup N _), le_elemSection N _, ?_,
    fun x hx y hy => commutator_mem_of_mem_elemSection hx hy, fun x hx => hx.2.2⟩
  intro hle
  have hmem : x ^ (k / k.minFac) ∈ elemSection (Subgroup.center Γ) N k.minFac := by
    refine ⟨(N ⊔ Subgroup.center Γ).pow_mem ((le_sup_left : N ≤ N ⊔ _) hxN) _,
      (commModSubgroup (Subgroup.center Γ) N).pow_mem hx _, ?_⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_pow, ← pow_mul,
      Nat.div_mul_cancel hqk]
    exact pow_orderOf_eq_one _
  have h1 := hle hmem
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow] at h1
  exact pow_ne_one_of_lt_orderOf (Nat.div_pos hqle hq.pos).ne' (Nat.div_lt_self hk0 hq.one_lt) h1

end ShortestVectorLIP.TheoremE
