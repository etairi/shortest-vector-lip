import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Setup
import ShortestVectorLIP.Groups.HM16.Defs

/-!
# [HM16, §8]: from the hypotheses to the symplectic setting; the θ-argument (M5, WS5)

Let `Z ≤ N ≤ G ≤ GL(V)` be as in `SymplecticBaseTwo` (`Z` the scalars, `G` solvable, `N/Z`
minimal normal in `G/Z`, scalar commutant of `N`) with `N ≠ Z`. Then (`sympSetting_of_hyps`):
the commutators of `N` lie in `Z` (the derived-series step `exists_abelian_mod` and minimality),
`x^r ∈ Z` for some prime `r` and all `x ∈ N` (minimality), and the center of `N` is `Z`.

**The θ-argument** (`docs/notes/M5-WS5-review.md`, §B.1, repairing [HP16, §5] where
`N = R ⋆ Z` with `R` extraspecial is asserted without proof): `M = {x ∈ N | x^r ∈ Z^r}` is a
subgroup normalized by `G` when `r` is odd or `-1` is a square
(`(xy)^r = x^r y^r ⁅y,x⁆^(r choose 2)`), and `M = Z` would make `N` abelian (`Z ≅ 𝔽_q^×` is cyclic). So `M = N`: every coset `xZ`
contains an element of order dividing `r` (`exists_pow_eq_one_of_theta`). For `r = 2` and `-1`
not a square, every coset contains an element with `x² = ±1` (`exists_sq_eq_one_or_neg`).

## Main results

* `symp_mul_pow`: `(x y)^n = x^n y^n ⁅y, x⁆^(n choose 2)` for central `⁅y, x⁆`.
* `scalarHom`: the scalar of an element of `scalarSubgroup F V`, an injective homomorphism.
* `sympSetting_of_hyps`.
* `exists_pow_eq_one_of_theta`, `exists_sq_eq_one_or_neg`.

## References

* [HM16] Z. Halasi, A. Maróti, *The minimal base size for a p-solvable linear group*,
  Proc. Amer. Math. Soc. 144 (2016), 3231–3242; arXiv:1310.5454v3, §8.
* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

section Power

variable {Γ : Type*} [Group Γ]

/-- If `⁅y, x⁆` is central, then `(x y)^n = x^n y^n ⁅y, x⁆^(n choose 2)`. -/
theorem symp_mul_pow {x y : Γ} (hc : ∀ g : Γ, g * ⁅y, x⁆ = ⁅y, x⁆ * g) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n.choose 2) := by
  have hcn : ∀ g : Γ, ∀ m : ℕ, g * ⁅y, x⁆ ^ m = ⁅y, x⁆ ^ m * g := fun g m =>
    (Commute.pow_right (hc g) m).eq
  induction n with
  | zero => simp
  | succ n ih =>
    have hyn : y ^ n * x = ⁅y, x⁆ ^ n * x * y ^ n := by
      rw [← commutator_pow_left_eq (hc y) n, commutatorElement_def]
      group
    rw [pow_succ (x * y) n, ih, Nat.choose_succ_succ', Nat.choose_one_right, pow_add ⁅y, x⁆,
      pow_succ x n, pow_succ y n]
    calc x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 * (x * y)
        = x ^ n * (y ^ n * x) * y * ⁅y, x⁆ ^ n.choose 2 := by
          rw [mul_assoc _ (⁅y, x⁆ ^ n.choose 2), ← hcn (x * y)]
          simp only [mul_assoc]
      _ = (x ^ n * ⁅y, x⁆ ^ n) * x * y ^ n * y * ⁅y, x⁆ ^ n.choose 2 := by
          rw [hyn]
          simp only [mul_assoc]
      _ = x ^ n * x * (y ^ n * y) * (⁅y, x⁆ ^ n * ⁅y, x⁆ ^ n.choose 2) := by
          rw [hcn (x ^ n) n]
          rw [show ⁅y, x⁆ ^ n * x ^ n * x * y ^ n * y * ⁅y, x⁆ ^ n.choose 2 =
            ⁅y, x⁆ ^ n * (x ^ n * x * (y ^ n * y)) * ⁅y, x⁆ ^ n.choose 2 by simp only [mul_assoc]]
          rw [← hcn (x ^ n * x * (y ^ n * y)) n]
          simp only [mul_assoc]

/-- In a finite cyclic group, for `a, b` and a prime `r`: `a` is an `r`-th power, or so is
`a^i b` for some `i`. -/
theorem symp_cyclic_pow {C : Type*} [Group C] [IsCyclic C] [Finite C] {r : ℕ} (hr : r.Prime)
    (a b : C) : (∃ w, a = w ^ r) ∨ ∃ i : ℕ, ∃ w, a ^ i * b = w ^ r := by
  have := Fact.mk hr
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := C)
  obtain ⟨α, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg a)
  obtain ⟨β, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg b)
  by_cases hα : r ∣ α
  · obtain ⟨k, rfl⟩ := hα
    exact Or.inl ⟨g ^ k, by rw [← pow_mul, mul_comm]⟩
  · right
    have hα' : (α : ZMod r) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    set i := ((-(β : ZMod r)) * (α : ZMod r)⁻¹).val
    have hdvd : r ∣ α * i + β := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id', id, mul_comm (-(β : ZMod r)), ← mul_assoc,
        mul_inv_cancel₀ hα']
      ring
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨i, g ^ k, by rw [← pow_mul, ← pow_add, ← pow_mul, hk, mul_comm]⟩

end Power

section Scalars

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem symp_scalar_unique [Nontrivial V] {c c' : F} {g : V ≃ₗ[F] V} (h : ∀ v, g v = c • v)
    (h' : ∀ v, g v = c' • v) : c = c' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact smul_left_injective F hv ((h v).symm.trans (h' v))

/-- **The scalar of an element of `Z = scalarSubgroup F V`**, an injective homomorphism into
`F` (for `V ≠ 0`). -/
noncomputable def scalarHom [Nontrivial V] : scalarSubgroup F V →* F where
  toFun z := Classical.choose z.2
  map_one' := symp_scalar_unique (Classical.choose_spec (scalarSubgroup F V).one_mem)
    fun v => (one_smul F v).symm
  map_mul' z w := by
    refine symp_scalar_unique (Classical.choose_spec (z * w).2) fun v => ?_
    change (z : V ≃ₗ[F] V) ((w : V ≃ₗ[F] V) v) = _
    rw [Classical.choose_spec w.2, map_smul, Classical.choose_spec z.2, smul_smul, mul_comm]

theorem scalarHom_spec [Nontrivial V] (z : scalarSubgroup F V) (v : V) :
    (z : V ≃ₗ[F] V) v = scalarHom z • v :=
  Classical.choose_spec z.2 v

theorem scalarHom_eq [Nontrivial V] {z : scalarSubgroup F V} {c : F}
    (h : ∀ v, (z : V ≃ₗ[F] V) v = c • v) : scalarHom z = c :=
  symp_scalar_unique (scalarHom_spec z) h

theorem scalarHom_injective [Nontrivial V] :
    Function.Injective (scalarHom : scalarSubgroup F V →* F) := by
  intro z w h
  apply Subtype.ext
  refine LinearEquiv.ext fun v => ?_
  rw [scalarHom_spec, scalarHom_spec, h]

/-- The scalar map `c • id` (`c ≠ 0`) as an element of `Z`. -/
noncomputable def symp_smulEquiv (c : F) (hc : c ≠ 0) : V ≃ₗ[F] V :=
  LinearEquiv.smulOfNeZero F V c hc

theorem symp_smulEquiv_apply {c : F} (hc : c ≠ 0) (v : V) : symp_smulEquiv c hc v = c • v :=
  rfl

theorem symp_smulEquiv_mem {c : F} (hc : c ≠ 0) : symp_smulEquiv c hc ∈ scalarSubgroup F V :=
  ⟨c, fun _ => rfl⟩

/-- An element of `Z` with `z² = 1` is `±1`. -/
theorem symp_sq_eq_one [Nontrivial V] {z : V ≃ₗ[F] V} (hz : z ∈ scalarSubgroup F V)
    (h : z ^ 2 = 1) : z = 1 ∨ ∀ v, z v = -v := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hc2 : c * c = 1 := by
    have := congrArg (fun g : V ≃ₗ[F] V => g v₀) h
    simp only [pow_two] at this
    change z (z v₀) = v₀ at this
    rw [hc (z v₀), hc v₀, smul_smul] at this
    exact smul_left_injective F hv₀ (this.trans (one_smul F v₀).symm)
  rcases mul_self_eq_one_iff.mp hc2 with h1 | h1
  · left
    exact LinearEquiv.ext fun v => by rw [hc, h1, one_smul]; rfl
  · right
    intro v
    rw [hc, h1, neg_one_smul]

end Scalars

section Hyps

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- **From the hypotheses of `SymplecticBaseTwo` to the symplectic setting**: if `N ≠ Z`, then
the commutators of `N` lie in `Z`, the center of `N` is `Z`, and `x^r ∈ Z` for a prime `r` and
all `x ∈ N`. -/
theorem sympSetting_of_hyps {G N : Subgroup (V ≃ₗ[F] V)} (hG : Group.IsSolvable G)
    (hNG : N ≤ G) (hZN : scalarSubgroup F V ≤ N) (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (hmin : ∀ M : Subgroup (V ≃ₗ[F] V), scalarSubgroup F V ≤ M → M ≤ N →
      (∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M) → M = scalarSubgroup F V ∨ M = N)
    (hcomm : ∀ f : V →ₗ[F] V, (∀ x ∈ N, ∀ v, f (x v) = x (f v)) → ∃ c : F, ∀ v, f v = c • v)
    (hne : N ≠ scalarSubgroup F V) :
    ∃ r, SympSetting (scalarSubgroup F V) N r := by
  set Z := scalarSubgroup F V with hZdef
  have hcentral : ∀ z ∈ Z, ∀ g : V ≃ₗ[F] V, g * z = z * g := fun z hz g =>
    (commute_of_mem_scalarSubgroup hz g).eq
  have hZG : ∀ g ∈ G, ∀ z ∈ Z, g * z * g⁻¹ ∈ Z := fun g _ z hz => by
    rw [hcentral z hz g, mul_inv_cancel_right]
    exact hz
  have hNZ : ¬ N ≤ Z := fun h => hne (le_antisymm h hZN)
  obtain ⟨Y, hZY, hYN, hYZ, hYG, hYc⟩ := exists_abelian_mod hG hNG hnorm hZG hZN
    (fun a ha y _ => (hcentral a ha y).symm) hNZ
  have hYeq : Y = N := (hmin Y hZY hYN hYG).resolve_left fun h => hYZ h.le
  subst hYeq
  have hcenter : ∀ x ∈ Y, (∀ y ∈ Y, x * y = y * x) → x ∈ Z := by
    intro x _ hxy
    obtain ⟨c, hc⟩ := hcomm (x : V →ₗ[F] V) fun y hy v =>
      congrArg (fun g : V ≃ₗ[F] V => g v) (hxy y hy)
    exact ⟨c, hc⟩
  obtain ⟨x₀, hx₀N, hx₀Z⟩ : ∃ x ∈ Y, x ∉ Z := Set.not_subset.mp hNZ
  have hex : ∃ m, 0 < m ∧ x₀ ^ m ∈ Z :=
    ⟨orderOf x₀, orderOf_pos x₀, by rw [pow_orderOf_eq_one]; exact Z.one_mem⟩
  classical
  obtain ⟨hm0, hmZ⟩ := Nat.find_spec hex
  set m := Nat.find hex with hmdef
  have hm1 : m ≠ 1 := fun h => hx₀Z (by rw [h, pow_one] at hmZ; exact hmZ)
  have hr : m.minFac.Prime := Nat.minFac_prime hm1
  have hrm : m.minFac ∣ m := Nat.minFac_dvd m
  set r := m.minFac
  have hyZ : x₀ ^ (m / r) ∉ Z := by
    intro h
    have hlt : m / r < m := Nat.div_lt_self hm0 hr.one_lt
    have hpos : 0 < m / r := Nat.div_pos (Nat.le_of_dvd hm0 hrm) hr.pos
    exact Nat.find_min hex hlt ⟨hpos, h⟩
  have hyr : (x₀ ^ (m / r)) ^ r = x₀ ^ m := by rw [← pow_mul, Nat.div_mul_cancel hrm]
  let M : Subgroup (V ≃ₗ[F] V) :=
    { carrier := {x | x ∈ Y ∧ x ^ r ∈ Z}
      mul_mem' := by
        rintro x y ⟨hx, hxr⟩ ⟨hy, hyr⟩
        refine ⟨Y.mul_mem hx hy, ?_⟩
        rw [symp_mul_pow (fun g => hcentral _ (hYc y hy x hx) g)]
        exact Z.mul_mem (Z.mul_mem hxr hyr) (Z.pow_mem (hYc y hy x hx) _)
      one_mem' := ⟨Y.one_mem, by rw [one_pow]; exact Z.one_mem⟩
      inv_mem' := by
        rintro x ⟨hx, hxr⟩
        exact ⟨Y.inv_mem hx, by rw [inv_pow]; exact Z.inv_mem hxr⟩ }
  have hMG : ∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M := by
    rintro g hg x ⟨hx, hxr⟩
    exact ⟨hnorm g hg x hx, by rw [conj_pow]; exact hZG g hg _ hxr⟩
  have hZM : Z ≤ M := fun z hz => ⟨hZN hz, Z.pow_mem hz r⟩
  rcases hmin M hZM (fun x hx => hx.1) hMG with hM | hM
  · exact absurd (hM ▸ (⟨Y.pow_mem hx₀N _, hyr ▸ hmZ⟩ : x₀ ^ (m / r) ∈ M)) hyZ
  · exact ⟨r, ⟨hcentral, hZN, hYc, hcenter, hr, fun x hx => (hM ▸ hx : x ∈ M).2⟩⟩

theorem symp_isCyclic_scalar [Nontrivial V] : IsCyclic (scalarSubgroup F V) :=
  isCyclic_of_injective_ringHom scalarHom scalarHom_injective

omit [Fintype F] [FiniteDimensional F V] in
/-- The commutator factor of `symp_mul_pow` is an `r`-th power in `Z`, when `r` is odd or
`-1` is a square. -/
theorem symp_comm_choose_pow [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)} {r : ℕ}
    (hset : SympSetting (scalarSubgroup F V) N r) (hsq : r ≠ 2 ∨ ∃ μ : F, μ ^ 2 = -1)
    {x y : V ≃ₗ[F] V} (hx : x ∈ N) (hy : y ∈ N) :
    ∃ v ∈ scalarSubgroup F V, ⁅y, x⁆ ^ (r.choose 2) = v ^ r := by
  have hc := hset.comm y hy x hx
  have hcr : ⁅y, x⁆ ^ r = 1 := by
    rw [← commutator_pow_left_eq (hset.central _ hc y) r, commutatorElement_def,
      ← hset.central _ (hset.pow y hy) x]
    group
  rcases hsq with hr2 | ⟨μ, hμ⟩
  · have hr3 : 2 < r := lt_of_le_of_ne hset.prime.two_le (Ne.symm hr2)
    obtain ⟨k, hk⟩ := hset.prime.dvd_choose_self (by norm_num : 2 ≠ 0) hr3
    exact ⟨1, (scalarSubgroup F V).one_mem, by rw [hk, pow_mul, hcr, one_pow, one_pow]⟩
  · by_cases hr : r = 2
    · subst hr
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        have : (0 : F) = -1 := by rw [← hμ]; ring
        exact one_ne_zero (neg_eq_zero.mp this.symm)
      rw [show (2 : ℕ).choose 2 = 1 by rfl, pow_one]
      rcases symp_sq_eq_one hc hcr with h1 | h1
      · exact ⟨1, (scalarSubgroup F V).one_mem, by rw [h1, one_pow]⟩
      · refine ⟨symp_smulEquiv μ hμ0, symp_smulEquiv_mem hμ0, LinearEquiv.ext fun v => ?_⟩
        rw [h1, pow_two]
        change -v = symp_smulEquiv μ hμ0 (symp_smulEquiv μ hμ0 v)
        rw [symp_smulEquiv_apply, symp_smulEquiv_apply, smul_smul, ← pow_two, hμ, neg_one_smul]
    · have hr3 : 2 < r := lt_of_le_of_ne hset.prime.two_le (Ne.symm hr)
      obtain ⟨k, hk⟩ := hset.prime.dvd_choose_self (by norm_num : 2 ≠ 0) hr3
      exact ⟨1, (scalarSubgroup F V).one_mem, by rw [hk, pow_mul, hcr, one_pow, one_pow]⟩

/-- **The θ-argument** (review §B.1): if `r` is odd or `-1` is a square, `N` is nonabelian and
`N / Z` is minimal normal in `G / Z`, then every coset `xZ` (`x ∈ N`) contains an element of
order dividing `r`. -/
theorem exists_pow_eq_one_of_theta [Nontrivial V] {G N : Subgroup (V ≃ₗ[F] V)} {r : ℕ}
    (hset : SympSetting (scalarSubgroup F V) N r)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (hmin : ∀ M : Subgroup (V ≃ₗ[F] V), scalarSubgroup F V ≤ M → M ≤ N →
      (∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M) → M = scalarSubgroup F V ∨ M = N)
    (hnab : ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x) (hsq : r ≠ 2 ∨ ∃ μ : F, μ ^ 2 = -1) :
    ∀ x ∈ N, ∃ z ∈ scalarSubgroup F V, (z * x) ^ r = 1 := by
  set Z := scalarSubgroup F V with hZdef
  have hcomm_mul : ∀ a ∈ Z, ∀ b : V ≃ₗ[F] V, Commute a b := fun a ha b =>
    (hset.central a ha b).symm
  let M : Subgroup (V ≃ₗ[F] V) :=
    { carrier := {x | x ∈ N ∧ ∃ z ∈ Z, x ^ r = z ^ r}
      mul_mem' := by
        rintro x y ⟨hx, z, hz, hxz⟩ ⟨hy, w, hw, hyw⟩
        refine ⟨N.mul_mem hx hy, ?_⟩
        obtain ⟨v, hv, hcv⟩ := symp_comm_choose_pow hset hsq hx hy
        refine ⟨z * w * v, Z.mul_mem (Z.mul_mem hz hw) hv, ?_⟩
        rw [symp_mul_pow (fun g => hset.central _ (hset.comm y hy x hx) g), hxz, hyw, hcv,
          (hcomm_mul _ (Z.mul_mem hz hw) v).mul_pow, (hcomm_mul z hz w).mul_pow]
      one_mem' := ⟨N.one_mem, 1, Z.one_mem, rfl⟩
      inv_mem' := by
        rintro x ⟨hx, z, hz, hxz⟩
        exact ⟨N.inv_mem hx, z⁻¹, Z.inv_mem hz, by rw [inv_pow, inv_pow, hxz]⟩ }
  have hMG : ∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M := by
    rintro g hg x ⟨hx, z, hz, hxz⟩
    refine ⟨hnorm g hg x hx, z, hz, ?_⟩
    rw [conj_pow, hxz, hset.central _ (Z.pow_mem hz r) g, mul_inv_cancel_right]
  have hZM : Z ≤ M := fun z hz => ⟨hset.le hz, z, hz, rfl⟩
  rcases hmin M hZM (fun x hx => hx.1) hMG with hM | hM
  · exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := hnab
    have hMZ : ∀ u, u ∈ M → ∀ g : V ≃ₗ[F] V, g * u = u * g := fun u hu g =>
      hset.central u (hM ▸ hu) g
    have := symp_isCyclic_scalar (F := F) (V := V)
    rcases symp_cyclic_pow hset.prime (⟨x ^ r, hset.pow x hx⟩ : Z) ⟨y ^ r, hset.pow y hy⟩ with
      ⟨w, hw⟩ | ⟨i, w, hw⟩
    · apply hxy
      refine (hMZ x ⟨hx, w, w.2, ?_⟩ y).symm
      exact congrArg Subtype.val hw
    · have hxi : x ^ i ∈ N := N.pow_mem hx i
      obtain ⟨v, hv, hcv⟩ := symp_comm_choose_pow hset hsq hxi hy
      have hw' : (x ^ r) ^ i * y ^ r = (w : V ≃ₗ[F] V) ^ r := by
        have := congrArg Subtype.val hw
        simpa using this
      have hmem : x ^ i * y ∈ M := by
        refine ⟨N.mul_mem hxi hy, w * v, Z.mul_mem w.2 hv, ?_⟩
        rw [symp_mul_pow (fun g => hset.central _ (hset.comm y hy _ hxi) g), ← pow_mul,
          mul_comm i r, pow_mul, hw', hcv, (hcomm_mul _ w.2 v).mul_pow]
      apply hxy
      have h1 := hMZ _ hmem x
      -- `x (x^i y) = (x^i y) x` gives `x y = y x`
      have h2 : x * (x ^ i * y) = x ^ i * (x * y) := by
        rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc]
      rw [h2, mul_assoc] at h1
      exact mul_left_cancel h1
  · intro x hx
    obtain ⟨-, z, hz, hxz⟩ := (hM ▸ hx : x ∈ M)
    refine ⟨z⁻¹, Z.inv_mem hz, ?_⟩
    rw [(hcomm_mul _ (Z.inv_mem hz) x).mul_pow, hxz, inv_pow, inv_mul_cancel]

omit [FiniteDimensional F V] in
/-- For `r = 2` with `-1` not a square in `F`, every coset `xZ` contains an element with
`x² = 1` or `x² = -1`. -/
theorem exists_sq_eq_one_or_neg [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)}
    (hset : SympSetting (scalarSubgroup F V) N 2) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1) {x : V ≃ₗ[F] V}
    (hx : x ∈ N) : ∃ z ∈ scalarSubgroup F V, (z * x) ^ 2 = 1 ∨ ∀ v, ((z * x) ^ 2) v = -v := by
  obtain ⟨c, hc⟩ := hset.pow x hx
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := hc ((x ^ 2).symm v₀)
    rw [LinearEquiv.apply_symm_apply, zero_smul] at this
    exact hv₀ (by simpa using this)
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hcomm_mul : ∀ a ∈ scalarSubgroup F V, ∀ b : V ≃ₗ[F] V, Commute a b := fun a ha b =>
    (hset.central a ha b).symm
  obtain ⟨l, hl0, ε, hε, hcl⟩ : ∃ l : F, l ≠ 0 ∧ ∃ ε : F, (ε = 1 ∨ ε = -1) ∧ c = ε * l ^ 2 := by
    rcases symp_cyclic_pow Nat.prime_two (Units.mk0 (-1 : F) hneg) (Units.mk0 c hc0) with
      ⟨w, hw⟩ | ⟨i, w, hw⟩
    · refine absurd ⟨(w : F), ?_⟩ hsq
      have := congrArg Units.val hw
      simp only [Units.val_mk0, Units.val_pow_eq_pow_val] at this
      exact this.symm
    · have hw' : (-1 : F) ^ i * c = (w : F) ^ 2 := by
        have := congrArg Units.val hw
        simpa using this
      rcases Nat.even_or_odd i with he | ho
      · refine ⟨w, w.ne_zero, 1, Or.inl rfl, ?_⟩
        rw [he.neg_one_pow, one_mul] at hw'
        rw [hw', one_mul]
      · refine ⟨w, w.ne_zero, -1, Or.inr rfl, ?_⟩
        rw [ho.neg_one_pow] at hw'
        linear_combination -hw'
  refine ⟨symp_smulEquiv l⁻¹ (inv_ne_zero hl0), symp_smulEquiv_mem _, ?_⟩
  have hsqz : ∀ v, (((symp_smulEquiv l⁻¹ (inv_ne_zero hl0) : V ≃ₗ[F] V) * x) ^ 2) v = ε • v := by
    intro v
    rw [(hcomm_mul _ (symp_smulEquiv_mem _) x).mul_pow, pow_two (symp_smulEquiv _ _)]
    change symp_smulEquiv l⁻¹ _ (symp_smulEquiv l⁻¹ _ ((x ^ 2) v)) = ε • v
    rw [hc, symp_smulEquiv_apply, symp_smulEquiv_apply, smul_smul, smul_smul, hcl]
    congr 1
    field_simp
  rcases hε with rfl | rfl
  · left
    exact LinearEquiv.ext fun v => by rw [hsqz, one_smul]; rfl
  · right
    intro v
    rw [hsqz, neg_one_smul]

end Hyps

end ShortestVectorLIP.HM16
