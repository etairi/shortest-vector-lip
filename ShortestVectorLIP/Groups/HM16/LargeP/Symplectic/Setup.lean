import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Pairing

/-!
# [HP16, §5] setup: isotropic subgroups of a group of symplectic type (M5, WS5)

Let `Z` be a central subgroup of a finite group `Γ` with an injective homomorphism into a finite
field, and `Z ≤ N ≤ Γ` such that all commutators of `N` lie in `Z`, the center of `N` is `Z`, and
`x^r ∈ Z` for all `x ∈ N` (`r` prime): `N / Z` is a nondegenerate symplectic `𝔽_r`-space under
the commutator pairing. This file constructs, by maximality and the counting of
`LargeP/Symplectic/Pairing.lean` (no symplectic linear algebra):

* a maximal subgroup `S₀ ≤ N` with `S₀ ∩ Z = 1` (an isotropic subspace made of elements of order
  `r`); if every coset `xZ` commuting with `S₀` contains an element of order dividing `r`, then
  `A = S₀ Z` is a self-centralizing abelian subgroup (a Lagrangian), `symp_selfCentralizing`;
* a complement `S` of a Lagrangian `A`: `S ∩ A = 1`, `|S| |A| = |N|`
  (`symp_exists_complement`), given that elements commuting with `S` outside `SA` can be adjusted
  to elements of order dividing `r` (always possible when every coset of `Z` contains such an
  element; for `r = 2`, `q ≡ 3 mod 4` this uses `symp_exists_noncomm`).

These are the subgroups `D = Z × D₁` and `S` of [HP16, Theorem 5.4]; see
`docs/notes/M5-WS5-review.md`, §B.1–B.2.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

section Prod

variable {Γ : Type*} [Group Γ]

/-- The product `S A` of two subgroups, `A` normalized by `S`. -/
def sympProd (S A : Subgroup Γ) (h : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A) : Subgroup Γ where
  carrier := {x | ∃ s ∈ S, ∃ a ∈ A, x = s * a}
  mul_mem' := by
    rintro _ _ ⟨s, hs, a, ha, rfl⟩ ⟨s', hs', a', ha', rfl⟩
    refine ⟨s * s', S.mul_mem hs hs', s'⁻¹ * a * s' * a', A.mul_mem ?_ ha', by group⟩
    simpa using h s'⁻¹ (S.inv_mem hs') a ha
  one_mem' := ⟨1, S.one_mem, 1, A.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨s, hs, a, ha, rfl⟩
    exact ⟨s⁻¹, S.inv_mem hs, s * a⁻¹ * s⁻¹, h s hs _ (A.inv_mem ha), by group⟩

theorem mem_sympProd {S A : Subgroup Γ} {h : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A} {x : Γ} :
    x ∈ sympProd S A h ↔ ∃ s ∈ S, ∃ a ∈ A, x = s * a :=
  Iff.rfl

theorem le_sympProd_left {S A : Subgroup Γ} (h : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A) :
    S ≤ sympProd S A h :=
  fun s hs => ⟨s, hs, 1, A.one_mem, (mul_one s).symm⟩

theorem le_sympProd_right {S A : Subgroup Γ} (h : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A) :
    A ≤ sympProd S A h :=
  fun a ha => ⟨1, S.one_mem, a, ha, (one_mul a).symm⟩

theorem sympProd_le {S A N : Subgroup Γ} {h : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A}
    (hS : S ≤ N) (hA : A ≤ N) : sympProd S A h ≤ N := by
  rintro _ ⟨s, hs, a, ha, rfl⟩
  exact N.mul_mem (hS hs) (hA ha)

/-- If `S ∩ A = 1`, the product map `S × A → Γ` is injective. -/
theorem symp_mul_injective {S A : Subgroup Γ} (hSA : S ⊓ A = ⊥) {s s' a a' : Γ} (hs : s ∈ S)
    (hs' : s' ∈ S) (ha : a ∈ A) (ha' : a' ∈ A) (h : s * a = s' * a') : s = s' ∧ a = a' := by
  have h1 : s'⁻¹ * s = a' * a⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have h2 : s'⁻¹ * s ∈ S ⊓ A := ⟨S.mul_mem (S.inv_mem hs') hs, h1 ▸ A.mul_mem ha' (A.inv_mem ha)⟩
  rw [hSA, Subgroup.mem_bot] at h2
  have hss : s = s' := by rw [← inv_mul_eq_one.mp h2]
  subst hss
  exact ⟨rfl, mul_left_cancel h⟩

variable [Finite Γ]

/-- `|S| |A| ≤ |N|` for subgroups `S, A ≤ N` with `S ∩ A = 1`. -/
theorem symp_card_mul_le {S A N : Subgroup Γ} (hS : S ≤ N) (hA : A ≤ N) (hSA : S ⊓ A = ⊥) :
    Nat.card S * Nat.card A ≤ Nat.card N := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun p => ⟨p.1 * p.2, N.mul_mem (hS p.1.2) (hA p.2.2)⟩) ?_
  rintro ⟨s, a⟩ ⟨s', a'⟩ h
  have h' : (s : Γ) * a = s' * a' := congrArg Subtype.val h
  obtain ⟨h1, h2⟩ := symp_mul_injective hSA s.2 s'.2 a.2 a'.2 h'
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- `|S A| = |S| |A|` when `S ∩ A = 1`. -/
theorem card_sympProd {S A : Subgroup Γ} {h : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A}
    (hSA : S ⊓ A = ⊥) : Nat.card (sympProd S A h) = Nat.card S * Nat.card A := by
  refine le_antisymm ?_ (symp_card_mul_le (le_sympProd_left h) (le_sympProd_right h) hSA)
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_surjective
    (fun p : S × A => (⟨p.1 * p.2, ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩⟩ : sympProd S A h)) ?_
  rintro ⟨x, s, hs, a, ha, rfl⟩
  exact ⟨(⟨s, hs⟩, ⟨a, ha⟩), rfl⟩

/-- If `S, A ≤ N`, `S ∩ A = 1` and `|S| |A| = |N|`, every element of `N` is a product `s a`. -/
theorem symp_exists_mul_of_card {S A N : Subgroup Γ} (hS : S ≤ N) (hA : A ≤ N) (hSA : S ⊓ A = ⊥)
    (hcard : Nat.card S * Nat.card A = Nat.card N) {x : Γ} (hx : x ∈ N) :
    ∃ s ∈ S, ∃ a ∈ A, x = s * a := by
  let f : S × A → N := fun p => ⟨p.1 * p.2, N.mul_mem (hS p.1.2) (hA p.2.2)⟩
  have hinj : Function.Injective f := by
    rintro ⟨s, a⟩ ⟨s', a'⟩ h
    have h' : (s : Γ) * a = s' * a' := congrArg Subtype.val h
    obtain ⟨h1, h2⟩ := symp_mul_injective hSA s.2 s'.2 a.2 a'.2 h'
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hbij : Function.Bijective f :=
    hinj.bijective_of_nat_card_le (by rw [Nat.card_prod, hcard])
  obtain ⟨⟨s, a⟩, hsa⟩ := hbij.2 ⟨x, hx⟩
  exact ⟨s, s.2, a, a.2, (congrArg Subtype.val hsa).symm⟩

/-- A subgroup with property `P` of maximal order exists if `P ⊥`. -/
theorem symp_exists_card_max (P : Subgroup Γ → Prop) (h : P ⊥) :
    ∃ S, P S ∧ ∀ T, P T → Nat.card T ≤ Nat.card S := by
  classical
  have : Fintype (Subgroup Γ) := Fintype.ofFinite _
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P)
    (fun T => Nat.card T) ⟨⊥, by simp [h]⟩
  exact ⟨S, (Finset.mem_filter.mp hS).2,
    fun T hT => hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩

/-- **Extending an isotropic subgroup.** If `S ∩ A = 1`, `A` is normalized by `S`, and `y`
commutes with `S`, has `y^r = 1` (`r` prime) and is not in `S A`, then
`T = {s y^j}` is a subgroup with `S < T` and `T ∩ A = 1`. -/
theorem symp_extend {r : ℕ} (hr : r.Prime) {S A : Subgroup Γ} {y : Γ} (hSA : S ⊓ A = ⊥)
    (hnorm : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A) (hyS : ∀ s ∈ S, s * y = y * s)
    (hy : y ^ r = 1) (hyA : ∀ s ∈ S, ∀ a ∈ A, y ≠ s * a) :
    ∃ T : Subgroup Γ, S ≤ T ∧ (∀ t ∈ T, ∃ s ∈ S, ∃ j : ℕ, t = s * y ^ j) ∧
      T ⊓ A = ⊥ ∧ Nat.card S < Nat.card T := by
  have hyj : ∀ s ∈ S, ∀ j : ℕ, s * y ^ j = y ^ j * s := fun s hs j =>
    (Commute.pow_right (hyS s hs) j).eq
  have hinv : ∀ j : ℕ, (y ^ j)⁻¹ = y ^ ((r - 1) * j) := by
    intro j
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_add, ← add_one_mul, Nat.sub_add_cancel hr.one_le,
      pow_mul, hy, one_pow]
  let T : Subgroup Γ :=
    { carrier := {t | ∃ s ∈ S, ∃ j : ℕ, t = s * y ^ j}
      mul_mem' := by
        rintro _ _ ⟨s, hs, i, rfl⟩ ⟨s', hs', j, rfl⟩
        refine ⟨s * s', S.mul_mem hs hs', i + j, ?_⟩
        rw [pow_add, mul_assoc s, ← mul_assoc (y ^ i), ← hyj s' hs' i]
        group
      one_mem' := ⟨1, S.one_mem, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨s, hs, j, rfl⟩
        refine ⟨s⁻¹, S.inv_mem hs, (r - 1) * j, ?_⟩
        rw [mul_inv_rev, hinv, hyj s⁻¹ (S.inv_mem hs)] }
  have hST : S ≤ T := fun s hs => ⟨s, hs, 0, by simp⟩
  have hyT : y ∈ T := ⟨1, S.one_mem, 1, by simp⟩
  have hyS' : y ∉ S := fun h => hyA y h 1 A.one_mem (mul_one y).symm
  refine ⟨T, hST, fun t ht => ht, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro t ⟨⟨s, hs, j, rfl⟩, ht⟩
    rw [Subgroup.mem_bot]
    have hj : y ^ j = y ^ (j % r) := pow_eq_pow_mod j hy
    by_cases h0 : j % r = 0
    · rw [hj, h0, pow_zero, mul_one] at ht ⊢
      have : s ∈ S ⊓ A := ⟨hs, ht⟩
      rwa [hSA, Subgroup.mem_bot] at this
    · exfalso
      have hcop : Nat.Coprime (j % r) r :=
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr
          (fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ hr.pos)))))
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hr.one_lt
      have hmem : s⁻¹ * (s * y ^ j) ∈ sympProd S A hnorm := ⟨s⁻¹, S.inv_mem hs, _, ht, rfl⟩
      obtain ⟨s', hs', a', ha', he⟩ := (sympProd S A hnorm).pow_mem hmem m
      apply hyA s' hs' a' ha'
      rw [← he, inv_mul_cancel_left, hj, ← pow_mul, pow_eq_pow_mod _ hy, hm, pow_one]
  · refine lt_of_not_ge fun hle => hyS' ?_
    rw [Subgroup.eq_of_le_of_card_ge hST hle]
    exact hyT

end Prod

section Setting

variable {Γ : Type*} [Group Γ]

/-- **The symplectic setting** ([HP16, Definition 5.1]) in an abstract group: `Z` is central,
`Z ≤ N`, the commutators of `N` lie in `Z`, the center of `N` is `Z`, and `x^r ∈ Z` for all
`x ∈ N`, with `r` prime. -/
structure SympSetting (Z N : Subgroup Γ) (r : ℕ) : Prop where
  central : ∀ z ∈ Z, ∀ g : Γ, g * z = z * g
  le : Z ≤ N
  comm : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ Z
  center : ∀ x ∈ N, (∀ y ∈ N, x * y = y * x) → x ∈ Z
  prime : r.Prime
  pow : ∀ x ∈ N, x ^ r ∈ Z

variable {Z N : Subgroup Γ} {r : ℕ}

/-- Subgroups between `Z` and `N` are normalized by `N`. -/
theorem SympSetting.conj_mem (h : SympSetting Z N r) {A : Subgroup Γ} (hZA : Z ≤ A)
    (hAN : A ≤ N) {n a : Γ} (hn : n ∈ N) (ha : a ∈ A) : n * a * n⁻¹ ∈ A := by
  have e : n * a * n⁻¹ = ⁅n, a⁆ * a := by rw [commutatorElement_def, inv_mul_cancel_right]
  rw [e]
  exact A.mul_mem (hZA (h.comm n hn a (hAN ha))) ha

/-- A subgroup `S ≤ N` with `S ∩ Z = 1` is abelian. -/
theorem SympSetting.comm_of_inf_eq_bot (h : SympSetting Z N r) {S : Subgroup Γ} (hSN : S ≤ N)
    (hSZ : S ⊓ Z = ⊥) {s t : Γ} (hs : s ∈ S) (ht : t ∈ S) : s * t = t * s := by
  have hc : ⁅s, t⁆ ∈ S ⊓ Z := by
    refine ⟨?_, h.comm s (hSN hs) t (hSN ht)⟩
    rw [commutatorElement_def]
    exact S.mul_mem (S.mul_mem (S.mul_mem hs ht) (S.inv_mem hs)) (S.inv_mem ht)
  rw [hSZ, Subgroup.mem_bot] at hc
  exact commutatorElement_eq_one_iff_mul_comm.mp hc

/-- A subgroup `S ≤ N` with `S ∩ Z = 1` has exponent dividing `r`. -/
theorem SympSetting.pow_eq_one_of_inf_eq_bot (h : SympSetting Z N r) {S : Subgroup Γ}
    (hSN : S ≤ N) (hSZ : S ⊓ Z = ⊥) {s : Γ} (hs : s ∈ S) : s ^ r = 1 := by
  have hc : s ^ r ∈ S ⊓ Z := ⟨S.pow_mem hs r, h.pow s (hSN hs)⟩
  rwa [hSZ, Subgroup.mem_bot] at hc

/-- The centralizer of `S Z` in `N` is the centralizer of `S`. -/
theorem SympSetting.centralizer_sympProd (h : SympSetting Z N r) (S : Subgroup Γ)
    (hn : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) :
    N ⊓ Subgroup.centralizer ((sympProd S Z hn : Subgroup Γ) : Set Γ) =
      N ⊓ Subgroup.centralizer (S : Set Γ) := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  refine and_congr_right fun _ => ⟨fun hx s hs => hx s (le_sympProd_left hn hs), ?_⟩
  rintro hx _ ⟨s, hs, z, hz, rfl⟩
  rw [mul_assoc, ← h.central z hz x, ← mul_assoc, hx s hs, mul_assoc]

variable [Finite Γ] {L : Type*} [Field L] [Finite L] {ι : Z →* L}

/-- **A maximal isotropic subgroup gives a Lagrangian** ([HP16, Theorem 5.4]; review §B.1):
if `S₀ ≤ N` has maximal order among the subgroups of `N` meeting `Z` trivially, then every
`x ∈ N` commuting with `S₀` whose coset `xZ` contains an element of order dividing `r` lies in
`S₀ Z`. -/
theorem SympSetting.mem_of_max (h : SympSetting Z N r) {S₀ : Subgroup Γ} (hS₀N : S₀ ≤ N)
    (hS₀Z : S₀ ⊓ Z = ⊥)
    (hmax : ∀ T : Subgroup Γ, T ≤ N → T ⊓ Z = ⊥ → Nat.card T ≤ Nat.card S₀)
    (hn : ∀ s ∈ S₀, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) {x : Γ} (hx : x ∈ N)
    (hxS : ∀ s ∈ S₀, s * x = x * s) (hgood : ∃ z ∈ Z, (z * x) ^ r = 1) :
    x ∈ sympProd S₀ Z hn := by
  obtain ⟨z, hz, hzx⟩ := hgood
  by_contra hxA
  have hyS : ∀ s ∈ S₀, s * (z * x) = (z * x) * s := by
    intro s hs
    rw [← mul_assoc, h.central z hz s, mul_assoc, hxS s hs, mul_assoc]
  have hyA : ∀ s ∈ S₀, ∀ z' ∈ Z, z * x ≠ s * z' := by
    intro s hs z' hz' he
    apply hxA
    refine ⟨s, hs, z⁻¹ * z', Z.mul_mem (Z.inv_mem hz) hz', ?_⟩
    rw [← mul_assoc, h.central z⁻¹ (Z.inv_mem hz) s, mul_assoc, ← he, inv_mul_cancel_left]
  obtain ⟨T, -, hTform, hTZ, hlt⟩ := symp_extend h.prime hS₀Z hn hyS hzx hyA
  have hTN : T ≤ N := by
    intro t ht
    obtain ⟨s, hs, j, rfl⟩ := hTform t ht
    exact N.mul_mem (hS₀N hs) (N.pow_mem (N.mul_mem (h.le hz) hx) j)
  exact absurd (hmax T hTN hTZ) (not_le.mpr hlt)

/-- **Complements of Lagrangians** ([HP16, Theorem 5.4]): let `Z ≤ A ≤ N` be abelian and
self-centralizing in `N`, and assume `hadj`: for every `S ≤ N` with `S ∩ A = 1`, an element of
`N` commuting with `S` and outside `S A` can be replaced by one of order dividing `r` with the
same properties. Then some `S ≤ N` has `S ∩ A = 1` and `|S| |A| = |N|`. -/
theorem SympSetting.exists_complement (h : SympSetting Z N r) (hι : Function.Injective ι)
    {A : Subgroup Γ} (hZA : Z ≤ A) (hAN : A ≤ N)
    (hself : ∀ x ∈ N, (∀ a ∈ A, a * x = x * a) → x ∈ A)
    (hadj : ∀ S : Subgroup Γ, S ≤ N → S ⊓ A = ⊥ → ∀ x ∈ N, (∀ s ∈ S, s * x = x * s) →
      (∀ s ∈ S, ∀ a ∈ A, x ≠ s * a) → ∃ y ∈ N, (∀ s ∈ S, s * y = y * s) ∧
        (∀ s ∈ S, ∀ a ∈ A, y ≠ s * a) ∧ y ^ r = 1) :
    ∃ S : Subgroup Γ, S ≤ N ∧ S ⊓ A = ⊥ ∧ Nat.card S * Nat.card A = Nat.card N := by
  obtain ⟨S, ⟨hSN, hSA⟩, hmax⟩ := symp_exists_card_max (fun T => T ≤ N ∧ T ⊓ A = ⊥)
    ⟨bot_le, bot_inf_eq _⟩
  refine ⟨S, hSN, hSA, ?_⟩
  have hSZ : S ⊓ Z = ⊥ := eq_bot_iff.mpr fun x hx => by
    rw [← hSA]
    exact ⟨hx.1, hZA hx.2⟩
  have hnorm : ∀ s ∈ S, ∀ a ∈ A, s * a * s⁻¹ ∈ A := fun s hs a ha =>
    h.conj_mem hZA hAN (hSN hs) ha
  refine le_antisymm (symp_card_mul_le hSN hAN hSA) (not_lt.mp fun hlt => ?_)
  -- an element of `N` commuting with `S`, outside `S A`
  obtain ⟨x, hxN, hxS, hxA⟩ : ∃ x ∈ N, (∀ s ∈ S, s * x = x * s) ∧
      ∀ s ∈ S, ∀ a ∈ A, x ≠ s * a := by
    by_contra hcon
    push Not at hcon
    set C := N ⊓ Subgroup.centralizer (S : Set Γ)
    set CA := A ⊓ Subgroup.centralizer (S : Set Γ)
    have hn : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z := fun s _ z hz => by
      rw [h.central z hz s, mul_inv_cancel_right]
      exact hz
    -- `|S| |C| = |N|`
    have hperp := perp_card_eq h.central hι h.comm h.center (le_sympProd_right hn)
      (sympProd_le (h := hn) hSN h.le)
    rw [h.centralizer_sympProd S hn, card_sympProd hSZ] at hperp
    have hSC : Nat.card S * Nat.card C = Nat.card N := by
      have hZpos : 0 < Nat.card Z := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hZpos
      rw [← hperp]
      ring
    -- `|C| ≤ |S| |C_A(S)|`
    have hC : Nat.card C ≤ Nat.card S * Nat.card CA := by
      rw [← Nat.card_prod]
      refine Nat.card_le_card_of_surjective (fun p : S × CA => (⟨p.1 * p.2, ?_⟩ : C)) ?_
      · refine ⟨N.mul_mem (hSN p.1.2) (hAN p.2.2.1), Subgroup.mem_centralizer_iff.mpr ?_⟩
        intro t ht
        have h1 := h.comm_of_inf_eq_bot hSN hSZ ht p.1.2
        have h2 := Subgroup.mem_centralizer_iff.mp p.2.2.2 t ht
        rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
      · rintro ⟨c, hcN, hcS⟩
        obtain ⟨s, hs, a, ha, rfl⟩ := hcon c hcN fun t ht =>
          Subgroup.mem_centralizer_iff.mp hcS t ht
        refine ⟨(⟨s, hs⟩, ⟨a, ha, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩), rfl⟩
        have h1 := Subgroup.mem_centralizer_iff.mp hcS t ht
        have h2 := h.comm_of_inf_eq_bot hSN hSZ ht hs
        have : s * (t * a) = s * (a * t) := by
          rw [← mul_assoc, ← h2, mul_assoc, h1, mul_assoc]
        exact mul_left_cancel this
    -- `|S| |C_A(S)| ≤ |A|`
    have hpair := pairing_card_le h.central hι (A := S) (B := A) fun s hs a ha =>
      h.comm s (hSN hs) a (hAN ha)
    have hSCA : S ⊓ Subgroup.centralizer (A : Set Γ) = ⊥ := eq_bot_iff.mpr fun x hx => by
      rw [← hSA]
      exact ⟨hx.1, hself x (hSN hx.1) fun a ha =>
        Subgroup.mem_centralizer_iff.mp hx.2 a ha⟩
    rw [hSCA, Subgroup.card_bot, mul_one] at hpair
    have : Nat.card N ≤ Nat.card S * Nat.card A := by
      rw [← hSC]
      calc Nat.card S * Nat.card C ≤ Nat.card S * (Nat.card S * Nat.card CA) :=
            Nat.mul_le_mul_left _ hC
        _ ≤ Nat.card S * Nat.card A := Nat.mul_le_mul_left _ hpair
    omega
  obtain ⟨y, hyN, hyS, hyA, hy⟩ := hadj S hSN hSA x hxN hxS hxA
  obtain ⟨T, -, hTform, hTA, hlt'⟩ := symp_extend h.prime hSA hnorm hyS hy hyA
  have hTN : T ≤ N := by
    intro t ht
    obtain ⟨s, hs, j, rfl⟩ := hTform t ht
    exact N.mul_mem (hSN hs) (N.pow_mem hyN j)
  exact absurd (hmax T ⟨hTN, hTA⟩) (not_le.mpr hlt')

end Setting

end ShortestVectorLIP.HM16
