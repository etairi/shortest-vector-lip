import ShortestVectorLIP.Groups.Degree.Transport
import ShortestVectorLIP.Groups.Degree.Center
import ShortestVectorLIP.Groups.Degree.Rank

/-!
# Degree bounds for all covers without the Schur multiplier (M10 data plan §5, D5)

For the special groups of `docs/notes/M10-data-plan.md`, §5, most certificates are statements
about `p`-elements of the simple group `X` (a PN certificate `h * g * h⁻¹ = g ^ k`, an elementary
abelian `p`-subgroup). They lift to every perfect central extension `π : L →* X` whose kernel has
order prime to `p` (toolkit T0). When `p` divides the kernel, the center lemma (toolkit T4: the
order of `Z(L) ⊇ ker π` divides the degree of a faithful irreducible representation) gives
`p ≤ dim W` instead. Combining the two cases gives `DegreeBound` statements for **all** covers,
with no information on the Schur multiplier of `X`:

* `dvd_finrank_of_dvd_natCard_ker`, `le_finrank_of_dvd_natCard_ker`: a divisor of `|ker π|`
  divides `dim W` and is at most `dim W`.
* `orderOf_natCast_zmod_lt`: `orderOf (k : ZMod p) < p`.
* `degreeBound_of_pn` (**PN**): `g` of prime order `p` and `h * g * h⁻¹ = g ^ k` in `X` give
  `DegreeBound X (orderOf (k : ZMod p))`.
* `degreeBound_of_commute_pair` (**rank lemma** T3 for `r²`): commuting `a`, `b` of prime order
  `r` generating a subgroup of order `r²` give `DegreeBound X (min 3 r)`.
* `degreeBound_quotient_of_pn`: PN for a quotient `H ⧸ N` (the projective matrix groups of
  AxiomMath/CFSG are `H ⧸ (scalars).subgroupOf H`), from elements of `H` outside `N`;
  `not_mem_of_offDiag_ne_zero` (a matrix with a nonzero off-diagonal entry is not scalar).

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T3, T4, T5), §5.
-/

namespace ShortestVectorLIP.Degree

open Module

/-- **A divisor of the kernel divides the degree** (toolkit T4): for a faithful irreducible
complex representation of a finite perfect group `L` and a homomorphism `π` with central kernel,
every divisor of `|ker π|` divides `dim W` (`ker π ≤ Z(L)`, and `|Z(L)|` divides `dim W`). -/
theorem dvd_finrank_of_dvd_natCard_ker {L X : Type*} [Group L] [Finite L] [Group.IsPerfect L]
    [Group X] {π : L →* X} (hker : π.ker ≤ Subgroup.center L) {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ)
    (hirr : HM16.IsIrreducibleLin ρ.range) {n : ℕ} (hn : n ∣ Nat.card π.ker) :
    n ∣ finrank ℂ W :=
  hn.trans ((Subgroup.card_dvd_of_le hker).trans (natCard_center_dvd_finrank ρ hρ hirr))

/-- **A divisor of the kernel bounds the degree** (toolkit T4): as
`dvd_finrank_of_dvd_natCard_ker`, and `dim W > 0`. -/
theorem le_finrank_of_dvd_natCard_ker {L X : Type*} [Group L] [Finite L] [Group.IsPerfect L]
    [Group X] {π : L →* X} (hker : π.ker ≤ Subgroup.center L) {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ)
    (hirr : HM16.IsIrreducibleLin ρ.range) {n : ℕ} (hn : n ∣ Nat.card π.ker) :
    n ≤ finrank ℂ W := by
  have : Nontrivial W := hirr.1
  exact Nat.le_of_dvd Module.finrank_pos (dvd_finrank_of_dvd_natCard_ker hker ρ hρ hirr hn)

/-- The multiplicative order of a residue modulo a prime `p` is less than `p` (it is `0` for the
zero residue). -/
theorem orderOf_natCast_zmod_lt {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    orderOf (k : ZMod p) < p := by
  by_cases h0 : (k : ZMod p) = 0
  · rw [h0, orderOf_eq_zero_iff'.mpr fun n hn => by rw [zero_pow hn.ne']; exact zero_ne_one]
    exact hp.out.pos
  · have h1 := ZMod.orderOf_dvd_card_sub_one h0
    have h2 := Nat.le_of_dvd (by have := hp.out.two_le; omega) h1
    have := hp.out.two_le
    omega

/-- **A PN certificate bounds every cover** (toolkits T0, T4, T5): if `g ∈ X` has prime order
`p` and `h * g * h⁻¹ = g ^ k`, then every faithful irreducible complex representation of every
finite perfect central extension of `X` has dimension at least `orderOf (k : ZMod p)`. For a
kernel of order prime to `p` this is the lifted PN bound; otherwise `p` divides the kernel, and
the center lemma gives `p ≤ dim W`. No information on the Schur multiplier is needed. -/
theorem degreeBound_of_pn {X : Type*} [Group X] {p : ℕ} [hp : Fact p.Prime] {g h : X}
    (hg : orderOf g = p) {k : ℕ} (hk : h * g * h⁻¹ = g ^ k) :
    DegreeBound X (orderOf (k : ZMod p)) := by
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ hirr
  by_cases hc : Nat.Coprime p (Nat.card π.ker)
  · exact le_finrank_of_conj_eq_pow_of_cover ⟨hπ, hker, hc⟩ ρ hρ hg hk
  · have hdvd : p ∣ Nat.card π.ker := (Nat.Prime.dvd_iff_not_coprime hp.out).mpr hc
    exact (orderOf_natCast_zmod_lt k).le.trans
      (le_finrank_of_dvd_natCard_ker hker ρ hρ hirr hdvd)

/-- **The rank lemma for a commuting pair bounds every cover** (toolkits T0, T3, T4): let
`a, b ∈ X` commute, satisfy `a ^ r = b ^ r = 1` for a prime `r`, and let the `r²` products
`a ^ i * b ^ j` (`i, j < r`) be distinct. Then every faithful irreducible complex representation
of every finite perfect central extension of `X` has dimension at least `min 3 r`. -/
theorem degreeBound_of_commute_pair {X : Type*} [Group X] {r : ℕ} [hr : Fact r.Prime]
    {a b : X} (hab : a * b = b * a) (ha : a ^ r = 1) (hb : b ^ r = 1)
    (hinj : ∀ i j i' j' : Fin r, a ^ (i : ℕ) * b ^ (j : ℕ) = a ^ (i' : ℕ) * b ^ (j' : ℕ) →
      i = i' ∧ j = j') :
    DegreeBound X (min 3 r) := by
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ hirr
  by_cases hc : Nat.Coprime r (Nat.card π.ker)
  · have hπ' : IsCoprimeCentralExt π r := ⟨hπ, hker, hc⟩
    have hap : IsPElement r a := ⟨1, by rw [pow_one, ha]⟩
    have hbp : IsPElement r b := ⟨1, by rw [pow_one, hb]⟩
    have hAB : Commute (pLift π r a) (pLift π r b) := commute_pLift hπ' hap hbp hab
    have hA : pLift π r a ^ r = 1 := by rw [← pLift_pow hπ' hap, ha, pLift_one hπ']
    have hB : pLift π r b ^ r = 1 := by rw [← pLift_pow hπ' hbp, hb, pLift_one hπ']
    let f : Fin r × Fin r → L := fun ij => pLift π r a ^ (ij.1 : ℕ) * pLift π r b ^ (ij.2 : ℕ)
    have hf : Function.Injective f := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ hij
      have h1 := congrArg π hij
      simp only [f, map_mul, map_pow, map_pLift hπ' hap, map_pLift hπ' hbp] at h1
      obtain ⟨rfl, rfl⟩ := hinj i j i' j' h1
      rfl
    have hcard : Nat.card (Set.range f) = r ^ 2 := by
      rw [← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_prod, Nat.card_eq_fintype_card,
        Fintype.card_fin, sq]
    have hcomm : ∀ x ∈ Set.range f, ∀ y ∈ Set.range f, x * y = y * x := by
      rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
      have hc1 : Commute (pLift π r a ^ (i : ℕ) * pLift π r b ^ (j : ℕ))
          (pLift π r a ^ (i' : ℕ) * pLift π r b ^ (j' : ℕ)) :=
        (((Commute.refl _).pow_pow _ _).mul_right (hAB.pow_pow _ _)).mul_left
          ((hAB.symm.pow_pow _ _).mul_right ((Commute.refl _).pow_pow _ _))
      exact hc1.eq
    have hpow : ∀ x ∈ Set.range f, x ^ r = 1 := by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [f]
      rw [(hAB.pow_pow (i : ℕ) (j : ℕ)).mul_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ),
        mul_comm (j : ℕ), pow_mul, pow_mul, hA, hB, one_pow, one_pow, one_mul]
    have key := natCard_le_pow_finrank_sub_one ρ (Set.range f) hcomm hr.out.pos hpow
      (fun x _ => det_eq_one_of_isPerfect ρ x) hρ.injOn
    rw [hcard] at key
    have h2 := (Nat.pow_le_pow_iff_right hr.out.two_le).mp key
    exact (min_le_left _ _).trans (by omega)
  · have hdvd : r ∣ Nat.card π.ker := (Nat.Prime.dvd_iff_not_coprime hr.out).mpr hc
    exact (min_le_right _ _).trans (le_finrank_of_dvd_natCard_ker hker ρ hρ hirr hdvd)

/-- **PN in a quotient `H ⧸ N`** (for the projective matrix groups): if `x, y ∈ H`, `x ^ p = 1`
for a prime `p`, `x ∉ N` and `y * x * y⁻¹ = x ^ k`, then
`DegreeBound (H ⧸ N.subgroupOf H) (orderOf (k : ZMod p))`. -/
theorem degreeBound_quotient_of_pn {G : Type*} [Group G] (H N : Subgroup G)
    [(N.subgroupOf H).Normal] {x y : G} (hx : x ∈ H) (hy : y ∈ H) {p : ℕ} [hp : Fact p.Prime]
    (hxp : x ^ p = 1) (hxN : x ∉ N) {k : ℕ} (hk : y * x * y⁻¹ = x ^ k) :
    DegreeBound (H ⧸ N.subgroupOf H) (orderOf (k : ZMod p)) := by
  set g : H ⧸ N.subgroupOf H := ((⟨x, hx⟩ : H) : H ⧸ N.subgroupOf H)
  set h : H ⧸ N.subgroupOf H := ((⟨y, hy⟩ : H) : H ⧸ N.subgroupOf H)
  have hg : orderOf g = p := by
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow, show (⟨x, hx⟩ : H) ^ p = 1 from Subtype.ext (by simpa using hxp),
        QuotientGroup.mk_one]
    · intro h1
      apply hxN
      have h2 := (QuotientGroup.eq_one_iff (⟨x, hx⟩ : H)).mp h1
      rwa [Subgroup.mem_subgroupOf] at h2
  have hk' : h * g * h⁻¹ = g ^ k := by
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_pow]
    congr 1
    exact Subtype.ext (by simpa using hk)
  exact degreeBound_of_pn hg hk'

/-- An invertible matrix with a nonzero off-diagonal entry is not in a subgroup all of whose
elements have that entry zero (e.g. the scalar matrices). -/
theorem not_mem_of_offDiag_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    {N : Subgroup (GL ι K)} {i j : ι} (hN : ∀ z ∈ N, (z : Matrix ι ι K) i j = 0) {x : GL ι K}
    (hx : (x : Matrix ι ι K) i j ≠ 0) : x ∉ N :=
  fun hxN => hx (hN x hxN)

/-- The scalar matrices have zero off-diagonal entries. -/
theorem scalar_range_offDiag {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] {i j : ι}
    (hij : i ≠ j) : ∀ z ∈ (Matrix.GeneralLinearGroup.scalar ι : Kˣ →* GL ι K).range,
      (z : Matrix ι ι K) i j = 0 := by
  rintro _ ⟨c, rfl⟩
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]

end ShortestVectorLIP.Degree
