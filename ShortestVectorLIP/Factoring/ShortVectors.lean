import ShortestVectorLIP.Factoring.Lattice
import ShortestVectorLIP.LLL.Reduced

/-!
# Short vectors of `L` and the factor `h₀` ([LLL82, (2.13)–(2.19)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §2, pp. 528–529.

Notation as in `ShortestVectorLIP.Factoring.Lattice`: `p` is prime, `k ≥ 1`, `f ∈ ℤ[X]` has degree
`n > 0`, `h` satisfies (2.1)–(2.4) (`LLLHyp p k f h`), `l = deg h`, `h₀` is the irreducible factor
of `f` of (2.5) (`IsH0 p f h h₀`), `m ≥ l`, and `L` is the lattice of (2.6) (`latL p k h m` in the
coordinates `(a_0, …, a_m)`, `latLPoly p k h m` as a set of polynomials). A basis of `L` is a family
`b : Fin (m + 1) → Fin (m + 1) → ℤ`; `vecPoly (b j)` is the polynomial of `b j`. Indexing is from
`0`: LLL82's `b_j` is `b (j − 1)`, in particular LLL82's `b₁` is `b 0`.

## Statements of [LLL82]

* **Proposition (2.13).** "Let `p, k, f, n, h, l` be as at the beginning of this section, `h₀` as in
  (2.5), and `m, L` as in (2.6). Suppose that `b₁, b₂, …, b_{m+1}` is a reduced basis for `L` (see
  (1.4) and (1.5)), and that
  (2.14) `p^{kl} > 2^{mn/2} (2m choose m)^{n/2} |f|^{m+n}`.
  Then we have `deg(h₀) ≤ m` if and only if
  (2.15) `|b₁| < (p^{kl}/|f|^m)^{1/n}`."
* **Proposition (2.16).** "Let the notation and the hypotheses be the same as in (2.13), and assume
  in addition that there exists an index `j ∈ {1, 2, …, m + 1}` for which
  (2.17) `|b_j| < (p^{kl}/|f|^m)^{1/n}`.
  Let `t` be the largest such `j`. Then we have `deg(h₀) = m + 1 − t`, `h₀ = gcd(b₁, b₂, …, b_t)`,
  and (2.17) holds for all `j` with `1 ≤ j ≤ t`."

## Proposition (2.7) enters as a hypothesis

Both proofs use [LLL82, Proposition (2.7)]: "Let `b ∈ L` satisfy (2.8) `p^{kl} > |f|^m·|b|^n`. Then
`b` is divisible by `h₀` in `ℤ[X]`, and in particular `gcd(f, b) ≠ 1`." Its proof is formalized
separately; here its conclusion is the hypothesis `H27 : Prop27Concl p k f h h₀ m` (with (2.8) in
the integer form `|f|^{2m}|b|^{2n} < (p^k)^{2l}` of `cond_2_8_iff`). Discharging `H27` by (2.7)
gives (2.13) and (2.16) outright.

## Main results

* `prop_2_13_of`: (2.13), with (2.14) and (2.15) in integer form (`F = |f|²`, `B = |b₁|²`):
  `2^{mn} C(2m, m)^n F^{m+n} < (p^k)^{2l}` and `F^m B^n < (p^k)^{2l}` (equivalent to the real forms
  by `cond_2_14_iff`, `cond_2_15_iff`). `prop_2_13_real_of`: the same with LLL82's real (2.14),
  (2.15).
* `prop_2_16_of`: (2.16) in integer form, 0-indexed: `deg h₀ = m + 1 − t`, (2.17) holds for
  `b j` with `j < t`, `h₀` divides `b j` for `j < t`, and every common divisor of these `b j`
  divides `h₀` (so `h₀` is a gcd of LLL82's `b₁, …, b_t`). `prop_2_16_gcd_of`: `h₀` is associated
  to `gcd(b₁, …, b_t)` (Mathlib's `Finset.gcd` in `ℤ[X]`); `prop_2_16_gcd_eq_of`:
  `h₀ = ± gcd(b₁, …, b_t)`. `prop_2_16_real_of`: (2.16) as LLL82 states it, with the real (2.14) and
  (2.17).

## The proofs

They are LLL82's.
* (2.13): "The 'if'-part is immediate from (2.7), since `deg(b₁) ≤ m`. To prove the 'only if'-part,
  assume that `deg(h₀) ≤ m`. Then `h₀ ∈ L` by (2.5), and `|h₀| ≤ (2m choose m)^{1/2}·|f|` by a
  result of Mignotte [10; cf. 7, Exercise 4.6.2.20]. Applying (1.11) to `x = h₀` we find that
  `|b₁| ≤ 2^{m/2}·|h₀| ≤ 2^{m/2}·(2m choose m)^{1/2}·|f|`. By (2.14) this implies (2.15)." Here
  `LLLHyp.dvd_h0` (last sentence of (2.5)), `polyNormSq_le_of_dvd` (Mignotte),
  `LLL.IsLLLReduced.dot_first_le` (1.11) and `sv_cond_of_le` (the last sentence, squared).
* (2.16): "Let `J = {j ∈ {1, 2, …, m + 1} : (2.17) holds}`. From (2.7) we know that `h₀` divides
  `b_j` for every `j ∈ J`. Hence if we put `h₁ = gcd({b_j : j ∈ J})` then `h₀` divides `h₁`. Each
  `b_j`, `j ∈ J`, is divisible by `h₁` and has degree `≤ m`, so belongs to
  `ℤ·h₁ + ℤ·h₁X + … + ℤ·h₁X^{m−deg(h₁)}`. Since the `b_j` are linearly independent this implies
  that (2.18) `#J ≤ m + 1 − deg(h₁)`." This is `sv_card_le_2_18` (for any nonzero common divisor).
  "By the result of Mignotte used in the proof of (2.13) we have
  `|h₀X^i| = |h₀| ≤ (2m choose m)^{1/2}·|f|` for all `i ≥ 0`. For `i = 0, 1, …, m − deg(h₀)` we
  have `h₀X^i ∈ L`, so from (1.12) we obtain `|b_j| ≤ 2^{m/2}·(2m choose m)^{1/2}·|f|` for
  `1 ≤ j ≤ m + 1 − deg(h₀)`. By (2.14), this implies that (2.19) `{1, 2, …, m + 1 − deg(h₀)} ⊂ J`."
  This is `sv_cond_2_19`, with (1.12) `LLL.IsLLLReduced.exists_dot_le`. "From (2.18), (2.19) and
  the fact that `h₀` divides `h₁` we now see that equality must hold in (2.18) and (2.19), and that
  `deg(h₀) = deg(h₁) = m + 1 − t`, `J = {1, 2, …, t}`. It remains to prove that `h₀` is equal to
  `h₁`, up to sign, and for this it suffices to check that `h₁` is primitive. Choose `j ∈ J`, and
  let `d_j` be the content of `b_j`. Then `b_j/d_j` is divisible by `h₀`, and `h₀ ∈ L`, so
  `b_j/d_j ∈ L`. But `b_j` belongs to a basis for `L`, so `d_j = 1` and `b_j` is primitive, and the
  same is true for the factor `h₁` of `b_j`." The primitivity of `b_j` is
  `sv_isPrimitive_of_h0_dvd`; the whole argument is `sv_prop_2_16_core`.

## Deviations from [LLL82]

* Indexing from `0`. LLL82's `t` (the largest `j ∈ {1, …, m + 1}` with (2.17)) is described by `ht`
  (some `j` with `j + 1 = t` satisfies (2.17)) and `hmax` (every `j` satisfying (2.17) has `j < t`);
  "for all `j` with `1 ≤ j ≤ t`" becomes `j < t`, and `gcd(b₁, …, b_t)` is the gcd over
  `{j : j < t}`.
* "`b₁, …, b_{m+1}` is a reduced basis for `L`" is: the family viewed over `ℚ` (`LLL.toK b`)
  satisfies (1.4)–(1.5) (`hred`) and is linearly independent (`hli`), and `b` spans `L` over `ℤ`
  (`hspan`).
* The conditions (2.14), (2.15), (2.17) are used in exact integer form; the real forms are the
  corollaries `prop_2_13_real_of`, `prop_2_16_real_of`.
* "`h₀ = gcd(b₁, …, b_t)`" is proved up to sign, as in LLL82's proof ("`h₀` is equal to `h₁`, up to
  sign"): `Associated` in `ℤ[X]` (`prop_2_16_gcd_of`), equivalently `h₀ = ± gcd`
  (`prop_2_16_gcd_eq_of`); `prop_2_16_of` states the gcd property directly. `IsH0` fixes `h₀` only
  up to sign, while `Finset.gcd` is normalized.
* Details LLL82 leaves implicit, made explicit: (2.18) is the dimension count "the quotients
  `b_j/h₁` are linearly independent over `ℚ` and have degree `< m + 1 − deg(h₁)`"; the hypothesis of
  (1.12) that `h₀, h₀X, …, h₀X^{m−deg(h₀)}` are linearly independent is
  `sv_linearIndependent_mul_X_pow`; `deg(h₀) ≤ m`, needed for Mignotte's bound in (2.16), holds
  since `h₀` divides `b_j` for `j ∈ J ≠ ∅`. For the primitivity of `b_j`, any constant `r` with
  `r ∣ b_j` (the definition of `IsPrimitive`) is used in place of the content `d_j`, by the same
  argument.
* The hypothesis `hm : l ≤ m` (LLL82's standing assumption `m ≥ l` of (2.6)) is part of the
  statements but is not needed by the proofs.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-- The conclusion of Proposition (2.7), used as a hypothesis: every `b ∈ L` satisfying (2.8)
(integer form) is divisible by `h₀`. -/
def Prop27Concl (p k : ℕ) (f h h₀ : ℤ[X]) (m : ℕ) : Prop :=
  ∀ b ∈ latLPoly p k h m,
    polyNormSq f ^ m * polyNormSq b ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) → h₀ ∣ b

/-! ### Integer vectors viewed over `ℚ` -/

/-- An integer combination of the vectors `toK b i` is `vecK` of the integer combination of the
`b i`. -/
theorem sv_sum_smul_toK {r s : ℕ} (b : Fin r → Fin s → ℤ) (g : Fin r → ℤ) :
    ∑ i, (g i : ℚ) • (LLL.toK b i : Fin s → ℚ) = LLL.vecK (∑ i, g i • b i) := by
  ext c
  simp [LLL.toK, LLL.vecK, Finset.sum_apply]

/-- The `ℤ`-span of an integral family maps into the `ℤ`-span of the family viewed over `ℚ`. -/
theorem sv_vecK_mem_span {r s : ℕ} {b : Fin r → Fin s → ℤ} {v : Fin s → ℤ}
    (hv : v ∈ Submodule.span ℤ (Set.range b)) :
    (LLL.vecK v : Fin s → ℚ) ∈ Submodule.span ℤ (Set.range (LLL.toK b : Fin r → Fin s → ℚ)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, ?_⟩
  rw [← sv_sum_smul_toK]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Int.cast_smul_eq_zsmul ℚ (c i) _).symm

/-- `(v, v) = |v|²` for an integer vector `v` viewed over `ℚ`. -/
theorem sv_vecK_dot_self {s : ℕ} (v : Fin s → ℤ) :
    (LLL.vecK v ⬝ᵥ LLL.vecK v : ℚ) = (vecNormSq v : ℚ) := by
  rw [LLL.vecK_dot, ← vecNormSq_eq_dot, Int.cast_natCast]

/-- A nonzero integer vector is nonzero over `ℚ`. -/
theorem sv_vecK_ne_zero {s : ℕ} {v : Fin s → ℤ} (hv : v ≠ 0) : (LLL.vecK v : Fin s → ℚ) ≠ 0 := by
  intro h0
  apply hv
  funext c
  have := congrFun h0 c
  simpa [LLL.vecK] using this

/-- The members of a family that is linearly independent over `ℚ` are nonzero. -/
theorem sv_b_ne_zero {r s : ℕ} {b : Fin r → Fin s → ℤ}
    (hli : LinearIndependent ℚ (LLL.toK b : Fin r → Fin s → ℚ)) (j : Fin r) : b j ≠ 0 := by
  intro h0
  apply hli.ne_zero j
  rw [LLL.toK_apply, h0]
  funext c
  simp [LLL.vecK]

/-- The polynomials of the members of a family that is linearly independent over `ℚ` are
nonzero. -/
theorem sv_vecPoly_ne_zero {r s : ℕ} {b : Fin r → Fin s → ℤ}
    (hli : LinearIndependent ℚ (LLL.toK b : Fin r → Fin s → ℚ)) (j : Fin r) :
    vecPoly (b j) ≠ 0 := by
  intro h0
  apply sv_b_ne_zero hli j
  apply vecPoly_injective
  rw [h0]
  simp [vecPoly]

/-- `|(a_0, …, a_m)|² = |∑ a_i X^i|²` for the coefficient vector of a polynomial of degree `≤ m`. -/
theorem sv_vecNormSq_coeffVec {m : ℕ} {P : ℤ[X]} (hP : P.natDegree ≤ m) :
    vecNormSq (coeffVec m P) = polyNormSq P := by
  rw [← polyNormSq_vecPoly, vecPoly_coeffVec hP]

/-! ### Membership in `L` and the use of (2.7) -/

/-- A polynomial of degree `≤ m` divisible by `h₀` lies in `L` (since `(h mod p^k)` divides
`(h₀ mod p^k)`, the last sentence of (2.5)), hence in the span of a basis of `L`. -/
theorem sv_coeffVec_mem_span {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]}
    (H : LLLHyp p k f h) (h0 : IsH0 p f h h₀) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    {P : ℤ[X]} (hP : P.natDegree ≤ m) (hdvd : h₀ ∣ P) :
    coeffVec m P ∈ Submodule.span ℤ (Set.range b) := by
  have hL : coeffVec m P ∈ latL p k h m := by
    rw [coeffVec_mem_latL_iff hP]
    refine ⟨hP, (H.dvd_h0 h0).trans ?_⟩
    obtain ⟨e, rfl⟩ := hdvd
    rw [polyMod_mul]
    exact dvd_mul_right _ _
  rw [← hspan] at hL
  exact hL

/-- **The use of (2.7)**: a basis vector `b_j` of `L` satisfying (2.8) (integer form) is divisible
by `h₀`. -/
theorem sv_h0_dvd_of_cond {p k m : ℕ} {f h h₀ : ℤ[X]} (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    {j : Fin (m + 1)}
    (hj : polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree)) :
    h₀ ∣ vecPoly (b j) := by
  have hL : b j ∈ latL p k h m := by
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  exact H27 _ ((mem_latL_iff _).1 hL) (by rwa [polyNormSq_vecPoly])

/-! ### Mignotte's bound and (2.14) -/

/-- **The last step of the proofs of (2.13) and (2.19)**, squared: if
`|b|² ≤ 2^m·(2m choose m)·|f|²` (`B ≤ 2^m C F`), then (2.14) (integer form) implies (2.15) (integer
form): `F^m B^n ≤ F^m (2^m C F)^n = 2^{mn} C^n F^{m+n} < (p^k)^{2l}`. -/
theorem sv_cond_of_le {m n F B C P : ℕ} (hB : B ≤ 2 ^ m * (C * F))
    (h214 : 2 ^ (m * n) * C ^ n * F ^ (m + n) < P) : F ^ m * B ^ n < P := by
  calc F ^ m * B ^ n ≤ F ^ m * (2 ^ m * (C * F)) ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB n)
    _ = 2 ^ (m * n) * C ^ n * F ^ (m + n) := by ring
    _ < P := h214

/-! ### Proposition (2.13) -/

/-- **Proposition (2.13)**, given (2.7) (as the hypothesis `H27`). Let `b_0, …, b_m` (LLL82's
`b₁, …, b_{m+1}`) be a reduced basis of `L` and assume (2.14) in integer form,
`2^{mn} C(2m, m)^n |f|^{2(m+n)} < (p^k)^{2l}`. Then `deg(h₀) ≤ m` if and only if (2.15) holds in
integer form, `|f|^{2m} |b_0|^{2n} < (p^k)^{2l}` (`cond_2_15_iff`). The hypothesis `hm` (`m ≥ l`)
is not needed by the proof. -/
theorem prop_2_13_of {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree * polyNormSq f ^ (m + f.natDegree)
      < (p ^ k) ^ (2 * h.natDegree)) :
    h₀.natDegree ≤ m ↔
      polyNormSq f ^ m * vecNormSq (b 0) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) := by
  -- `hm` (LLL82's `m ≥ l`) is not used
  have _ := hm
  constructor
  · -- "only if": `h₀ ∈ L` by (2.5), Mignotte, and (1.11) applied to `x = h₀`
    intro hdeg
    have hx := sv_vecK_mem_span (sv_coeffVec_mem_span H h0 hspan hdeg dvd_rfl)
    have hx0 : (LLL.vecK (coeffVec m h₀) : Fin (m + 1) → ℚ) ≠ 0 := by
      refine sv_vecK_ne_zero fun hc => h0.1.ne_zero ?_
      rw [← vecPoly_coeffVec hdeg, hc]
      simp [vecPoly]
    have h111 := hred.dot_first_le (Nat.succ_pos m) hx hx0
    rw [LLL.toK_apply, sv_vecK_dot_self, sv_vecK_dot_self, sv_vecNormSq_coeffVec hdeg,
      Nat.add_sub_cancel] at h111
    have hB : vecNormSq (b 0) ≤ 2 ^ m * polyNormSq h₀ := by exact_mod_cast h111
    exact sv_cond_of_le (hB.trans (Nat.mul_le_mul_left _
      (polyNormSq_le_of_dvd H.f_ne_zero h0.2.1 hdeg))) h214
  · -- "if": by (2.7), `h₀` divides `b₁ ≠ 0`, of degree `≤ m`
    intro hcond
    exact (natDegree_le_of_dvd (sv_h0_dvd_of_cond H27 hspan hcond)
      (sv_vecPoly_ne_zero hli 0)).trans (natDegree_vecPoly_le _)

/-! ### (2.18) and (2.19) -/

/-- **(2.18)**: if `d ≠ 0` divides the polynomials `b_j`, `j ∈ S`, of a family of vectors of
`ℤ^{m+1}` that is linearly independent over `ℚ`, then `#S ≤ m + 1 − deg(d)`. LLL82: "Each `b_j`,
`j ∈ J`, is divisible by `h₁` and has degree `≤ m`, so belongs to
`ℤ·h₁ + ℤ·h₁X + … + ℤ·h₁X^{m−deg(h₁)}`. Since the `b_j` are linearly independent this implies that
(2.18) `#J ≤ m + 1 − deg(h₁)`." Here: the quotients `b_j/d` are linearly independent over `ℚ`
(multiplying by `d` and taking coefficients maps them to the `b_j`) and lie in the
`(m + 1 − deg d)`-dimensional space of polynomials of degree `< m + 1 − deg d`. -/
theorem sv_card_le_2_18 {m : ℕ} {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    {d : ℤ[X]} (hd : d ≠ 0) (S : Finset (Fin (m + 1)))
    (hdvd : ∀ j ∈ S, d ∣ vecPoly (b j)) :
    S.card ≤ m + 1 - d.natDegree := by
  set N := m + 1 - d.natDegree with hN
  have hq : ∀ j : S, ∃ q : ℤ[X], vecPoly (b j) = d * q := fun j => hdvd j j.2
  choose q hq using hq
  have hφi : Function.Injective (Int.castRingHom ℚ) := (Int.castRingHom ℚ).injective_int
  -- the quotients have degree `< N`
  have hQdeg : ∀ j, (q j).map (Int.castRingHom ℚ) ∈ degreeLT ℚ N := by
    intro j
    rw [mem_degreeLT]
    have hne : vecPoly (b j) ≠ 0 := sv_vecPoly_ne_zero hli j
    have hq0 : q j ≠ 0 := by
      intro h0
      rw [hq j, h0, mul_zero] at hne
      exact hne rfl
    have h1 : d.natDegree + (q j).natDegree ≤ m := by
      rw [← natDegree_mul hd hq0, ← hq j]
      exact natDegree_vecPoly_le _
    have h2 : ((q j).map (Int.castRingHom ℚ)).natDegree < N := by
      rw [natDegree_map_eq_of_injective hφi]
      omega
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast h2)
  -- their coefficient vectors in `ℚ^N`, and the linear map `ℚ^N → ℚ^{m+1}` (multiplication by `d`)
  -- sending them to the `b_j`
  let W : S → (Fin N → ℚ) := fun j => degreeLTEquiv ℚ N ⟨(q j).map (Int.castRingHom ℚ), hQdeg j⟩
  let Ψ : ℚ[X] →ₗ[ℚ] (Fin (m + 1) → ℚ) := LinearMap.pi fun i => lcoeff ℚ (i : ℕ)
  let Θ : (Fin N → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) :=
    Ψ ∘ₗ LinearMap.mulLeft ℚ (d.map (Int.castRingHom ℚ)) ∘ₗ (degreeLT ℚ N).subtype ∘ₗ
      (degreeLTEquiv ℚ N).symm.toLinearMap
  have hΘW : Θ ∘ W =
      (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ) ∘ fun j : S => (j : Fin (m + 1)) := by
    funext j i
    simp only [Function.comp_apply, Θ, W, Ψ, LinearMap.coe_comp, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply,
      LinearMap.pi_apply, lcoeff_apply, ← Polynomial.map_mul, ← hq j, coeff_map,
      coeff_vecPoly_fin]
    simp [LLL.toK]
  have hliW : LinearIndependent ℚ W := by
    apply LinearIndependent.of_comp Θ
    rw [hΘW]
    exact hli.comp _ Subtype.val_injective
  have := hliW.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fin_fun] at this

/-- The coefficient vectors of `g, gX, …, gX^{N−1}` are linearly independent over `ℚ` (for `g ≠ 0`
and `deg g + N ≤ m + 1`): the hypothesis of (1.12) in the proof of (2.19). -/
theorem sv_linearIndependent_mul_X_pow {m N : ℕ} {g : ℤ[X]} (hg : g ≠ 0)
    (hN : g.natDegree + N ≤ m + 1) :
    LinearIndependent ℚ
      (fun i : Fin N => (LLL.vecK (coeffVec m (g * X ^ (i : ℕ))) : Fin (m + 1) → ℚ)) := by
  have hφi : Function.Injective (Int.castRingHom ℚ) := (Int.castRingHom ℚ).injective_int
  have hG0 : g.map (Int.castRingHom ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff hφi).2 hg
  have h1 : LinearIndependent ℚ (fun i : Fin N => (X ^ (i : ℕ) : ℚ[X])) := by
    have := (Polynomial.basisMonomials ℚ).linearIndependent.comp (fun i : Fin N => (i : ℕ))
      Fin.val_injective
    convert this using 1
    funext i
    simp [Polynomial.coe_basisMonomials, X_pow_eq_monomial]
  have h2 : LinearIndependent ℚ (fun i : Fin N => g.map (Int.castRingHom ℚ) * X ^ (i : ℕ)) :=
    h1.map' (LinearMap.mulLeft ℚ _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hG0))
  have hmem : ∀ i : Fin N, g.map (Int.castRingHom ℚ) * X ^ (i : ℕ) ∈ degreeLT ℚ (m + 1) := by
    intro i
    rw [mem_degreeLT]
    have : (g.map (Int.castRingHom ℚ) * X ^ (i : ℕ)).natDegree < m + 1 := by
      rw [natDegree_mul_X_pow _ hG0, natDegree_map_eq_of_injective hφi]
      omega
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast this)
  have h3 : LinearIndependent ℚ (fun i : Fin N =>
      (⟨g.map (Int.castRingHom ℚ) * X ^ (i : ℕ), hmem i⟩ : degreeLT ℚ (m + 1))) :=
    LinearIndependent.of_comp (degreeLT ℚ (m + 1)).subtype h2
  have h4 := h3.map' (degreeLTEquiv ℚ (m + 1)).toLinearMap (degreeLTEquiv ℚ (m + 1)).ker
  convert h4 using 1
  funext i j
  simp only [Function.comp_apply, degreeLTEquiv, LinearMap.coe_mk, AddHom.coe_mk, LLL.vecK,
    coeffVec]
  rw [← Polynomial.map_X (Int.castRingHom ℚ), ← Polynomial.map_pow, ← Polynomial.map_mul,
    coeff_map, eq_intCast]

/-- **(2.19)**: `{1, 2, …, m + 1 − deg(h₀)} ⊂ J`, i.e. (0-indexed) every `b_j` with
`j < m + 1 − deg(h₀)` satisfies (2.17) (integer form). LLL82: "`|h₀X^i| = |h₀| ≤
(2m choose m)^{1/2}·|f|` for all `i ≥ 0`. For `i = 0, 1, …, m − deg(h₀)` we have `h₀X^i ∈ L`, so
from (1.12) we obtain `|b_j| ≤ 2^{m/2}·(2m choose m)^{1/2}·|f|` for `1 ≤ j ≤ m + 1 − deg(h₀)`. By
(2.14), this implies that (2.19)". -/
theorem sv_cond_2_19 {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hdeg : h₀.natDegree ≤ m) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree *
      polyNormSq f ^ (m + f.natDegree) < (p ^ k) ^ (2 * h.natDegree))
    {j : Fin (m + 1)} (hj : (j : ℕ) < m + 1 - h₀.natDegree) :
    polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) := by
  have hdegi : ∀ i : Fin (m + 1 - h₀.natDegree), (h₀ * X ^ (i : ℕ)).natDegree ≤ m := by
    intro i
    rw [natDegree_mul_X_pow _ h0.1.ne_zero]
    omega
  -- `h₀X^i ∈ L` for `i ≤ m − deg(h₀)`
  have hxL : ∀ i : Fin (m + 1 - h₀.natDegree),
      (LLL.vecK (coeffVec m (h₀ * X ^ (i : ℕ))) : Fin (m + 1) → ℚ) ∈
        Submodule.span ℤ (Set.range (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ)) :=
    fun i => sv_vecK_mem_span (sv_coeffVec_mem_span H h0 hspan (hdegi i) (dvd_mul_right _ _))
  -- (1.12)
  obtain ⟨i, hi⟩ := hred.exists_dot_le _ hxL
    (sv_linearIndependent_mul_X_pow h0.1.ne_zero (by omega)) j hj
  rw [LLL.toK_apply, sv_vecK_dot_self, sv_vecK_dot_self, sv_vecNormSq_coeffVec (hdegi i),
    polyNormSq_mul_X_pow, Nat.add_sub_cancel] at hi
  have hB : vecNormSq (b j) ≤ 2 ^ m * polyNormSq h₀ := by exact_mod_cast hi
  -- Mignotte and (2.14)
  exact sv_cond_of_le (hB.trans (Nat.mul_le_mul_left _
    (polyNormSq_le_of_dvd H.f_ne_zero h0.2.1 hdeg))) h214

/-! ### Proposition (2.16) -/

/-- [LLL82, end of the proof of (2.16)]: a basis vector `b_j` of `L` divisible by `h₀` is
primitive. "Choose `j ∈ J`, and let `d_j` be the content of `b_j`. Then `b_j/d_j` is divisible by
`h₀`, and `h₀ ∈ L`, so `b_j/d_j ∈ L`. But `b_j` belongs to a basis for `L`, so `d_j = 1` and `b_j`
is primitive". Here `r` with `C r ∣ b_j` plays the role of `d_j`: `b_j/r ∈ L` is an integer
combination `∑ c_i b_i`, so `b_j = ∑ r c_i b_i` and `r c_j = 1` by linear independence. -/
theorem sv_isPrimitive_of_h0_dvd {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]}
    (H : LLLHyp p k f h) (h0 : IsH0 p f h h₀) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    {j : Fin (m + 1)} (hj : h₀ ∣ vecPoly (b j)) : (vecPoly (b j)).IsPrimitive := by
  rintro r ⟨B', hB'⟩
  have hne := sv_vecPoly_ne_zero hli j
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hB'
    exact hne hB'
  -- `h₀ ∣ b_j/r`: `h₀` is prime and does not divide the constant `r`
  have hh0B' : h₀ ∣ B' := by
    rw [hB'] at hj
    rcases h0.1.prime.dvd_or_dvd hj with h1 | h1
    · exfalso
      have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 hr0)
      rw [natDegree_C] at h2
      have := H.natDegree_h0_pos h0
      omega
    · exact h1
  have hB'deg : B'.natDegree ≤ m := by
    have := natDegree_vecPoly_le (b j)
    rwa [hB', natDegree_C_mul hr0] at this
  -- `b_j/r ∈ L`
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
    (sv_coeffVec_mem_span H h0 hspan hB'deg hh0B')
  have hbj : b j = r • coeffVec m B' := by
    rw [← coeffVec_vecPoly (b j), hB']
    funext i
    simp [coeffVec]
  -- `b_j` belongs to a basis: `∑_i (r c_i − δ_ij) b_i = 0`
  have hsum : ∑ i, (r * c i - if i = j then 1 else 0) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hc, ite_smul,
      one_smul, zero_smul]
    simp [hbj]
  have key := Fintype.linearIndependent_iff.1 hli
    (fun i => ((r * c i - if i = j then 1 else 0 : ℤ) : ℚ))
    (by rw [sv_sum_smul_toK, hsum]; funext c; simp [LLL.vecK]) j
  have h1 : (r : ℚ) * c j - 1 = 0 := by simpa using key
  have h2 : r * c j - 1 = 0 := by exact_mod_cast h1
  exact IsUnit.of_mul_eq_one (c j) (sub_eq_zero.1 h2)

/-- **The proof of Proposition (2.16)**, given (2.7) (as `H27`), with LLL82's
`h₁ = gcd({b_j : j ∈ J})`: `deg(h₀) = m + 1 − t`, (2.17) holds for `j < t`, `h₀ ∣ b_j` for `j < t`,
and `h₀` is associated to `gcd(b_0, …, b_{t−1})` (0-indexed). -/
theorem sv_prop_2_16_core {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree * polyNormSq f ^ (m + f.natDegree)
      < (p ^ k) ^ (2 * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree))
    (hmax : ∀ j : Fin (m + 1),
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) → (j : ℕ) < t) :
    h₀.natDegree = m + 1 - t ∧
      (∀ j : Fin (m + 1), (j : ℕ) < t →
        polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree)) ∧
      (∀ j : Fin (m + 1), (j : ℕ) < t → h₀ ∣ vecPoly (b j)) ∧
      Associated h₀ ((Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t).gcd
        fun j => vecPoly (b j)) := by
  obtain ⟨j₀, hj₀t, hj₀⟩ := ht
  -- `J = {j : (2.17) holds}`; by (2.7), `h₀ ∣ b_j` for `j ∈ J`
  set J := Finset.univ.filter fun j : Fin (m + 1) =>
    polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) with hJ
  have h27 : ∀ j ∈ J, h₀ ∣ vecPoly (b j) := fun j hj =>
    sv_h0_dvd_of_cond H27 hspan (Finset.mem_filter.1 hj).2
  have hj₀J : j₀ ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩
  -- `h₁ = gcd({b_j : j ∈ J})`; `h₀ ∣ h₁`
  set h₁ := J.gcd fun j => vecPoly (b j) with hh₁
  have h01 : h₀ ∣ h₁ := Finset.dvd_gcd h27
  have h1dvd : ∀ j ∈ J, h₁ ∣ vecPoly (b j) := fun j hj => Finset.gcd_dvd hj
  have h10 : h₁ ≠ 0 := by
    intro h1z
    have := h1dvd j₀ hj₀J
    rw [h1z, zero_dvd_iff] at this
    exact sv_vecPoly_ne_zero hli j₀ this
  -- (2.18)
  have h218 : J.card ≤ m + 1 - h₁.natDegree := sv_card_le_2_18 hli h10 J h1dvd
  have hdeg01 : h₀.natDegree ≤ h₁.natDegree := natDegree_le_of_dvd h01 h10
  have hdeg1 : h₁.natDegree ≤ m := (natDegree_le_of_dvd (h1dvd j₀ hj₀J)
    (sv_vecPoly_ne_zero hli j₀)).trans (natDegree_vecPoly_le _)
  -- (2.19)
  set T := Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < m + 1 - h₀.natDegree with hT
  have h219 : T ⊆ J := fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _,
    sv_cond_2_19 H h0 (hdeg01.trans hdeg1) hred hspan h214 (Finset.mem_filter.1 hj).2⟩
  have hTcard : T.card = m + 1 - h₀.natDegree := by
    rw [hT, Fin.card_filter_val_lt]
    omega
  -- equality in (2.18) and (2.19): `deg(h₀) = deg(h₁)`, `J = {1, …, m + 1 − deg(h₀)}`
  have hcardJ := Finset.card_le_card h219
  have hdeg10 : h₁.natDegree = h₀.natDegree := by omega
  have hTJ : T = J := Finset.eq_of_subset_of_card_le h219 (by omega)
  -- `t = m + 1 − deg(h₀)` and `J = {1, …, t}`
  have hpos := H.natDegree_h0_pos h0
  have htN : t = m + 1 - h₀.natDegree := by
    have h1 : j₀ ∈ T := by
      rw [hTJ]
      exact hj₀J
    have h2 : m - h₀.natDegree < t := hmax ⟨m - h₀.natDegree, by omega⟩
      (Finset.mem_filter.1 (h219 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (show m - h₀.natDegree < m + 1 - h₀.natDegree by omega)⟩))).2
    have h3 := (Finset.mem_filter.1 h1).2
    omega
  have hJt : J = Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t := by
    rw [← hTJ, hT, htN]
  have hcond : ∀ j : Fin (m + 1), (j : ℕ) < t →
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) := by
    intro j hj
    have : j ∈ J := by
      rw [hJt]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    exact (Finset.mem_filter.1 this).2
  refine ⟨by omega, hcond, fun j hj =>
    h27 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcond j hj⟩), ?_⟩
  -- `h₁` is primitive (it divides the primitive `b_{j₀}`), so `h₀ = ± h₁`
  have hprim : h₁.IsPrimitive := Polynomial.isPrimitive_of_dvd
    (sv_isPrimitive_of_h0_dvd H h0 hli hspan (h27 j₀ hj₀J)) (h1dvd j₀ hj₀J)
  obtain ⟨e, he⟩ := h01
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at he
    exact h10 he
  have hedeg : e.natDegree = 0 := by
    have := congrArg natDegree he
    rw [natDegree_mul h0.1.ne_zero he0] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hedeg] at he
  have hu : IsUnit (e.coeff 0) := hprim _ ⟨h₀, by rw [he, mul_comm]⟩
  have hassoc : Associated h₀ h₁ := by
    rw [he]
    exact associated_mul_unit_right _ _ (isUnit_C.2 hu)
  rw [← hJt]
  exact hassoc

/-- **Proposition (2.16)**, given (2.7). `t` is LLL82's `t` (1-indexed: the largest
`j ∈ {1,…,m+1}` with (2.17)); here: some 0-indexed `j` with `j + 1 = t` satisfies (2.17), and
every `j` satisfying (2.17) has `j < t`. Conclusions: `deg(h₀) = m + 1 − t`; (2.17) holds for all
`j < t` (LLL82's `1 ≤ j ≤ t`); `h₀` divides `b_j` for `j < t`, and every common divisor of these
`b_j` divides `h₀`, i.e. `h₀ = gcd(b₁, …, b_t)` up to sign (see also `prop_2_16_gcd_of`). (2.14)
and (2.17) are in integer form. The hypothesis `hm` (`m ≥ l`) is not needed by the proof. -/
theorem prop_2_16_of {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree * polyNormSq f ^ (m + f.natDegree)
      < (p ^ k) ^ (2 * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree))
    (hmax : ∀ j : Fin (m + 1),
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) → (j : ℕ) < t) :
    h₀.natDegree = m + 1 - t ∧
      (∀ j : Fin (m + 1), (j : ℕ) < t →
        polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree)) ∧
      (∀ j : Fin (m + 1), (j : ℕ) < t → h₀ ∣ vecPoly (b j)) ∧
      (∀ d : ℤ[X], (∀ j : Fin (m + 1), (j : ℕ) < t → d ∣ vecPoly (b j)) → d ∣ h₀) := by
  -- `hm` (LLL82's `m ≥ l`) is not used
  have _ := hm
  obtain ⟨h1, h2, h3, h4⟩ := sv_prop_2_16_core H h0 H27 hred hli hspan h214 ht hmax
  exact ⟨h1, h2, h3, fun d hd =>
    h4.dvd_iff_dvd_right.2 (Finset.dvd_gcd fun j hj => hd j (Finset.mem_filter.1 hj).2)⟩

/-- **Proposition (2.16), "`h₀ = gcd(b₁, b₂, …, b_t)`"**, given (2.7): `h₀` is associated (equal up
to sign) to the gcd in `ℤ[X]` of `b_0, …, b_{t−1}` (0-indexed), under the hypotheses of
`prop_2_16_of`. -/
theorem prop_2_16_gcd_of {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree * polyNormSq f ^ (m + f.natDegree)
      < (p ^ k) ^ (2 * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree))
    (hmax : ∀ j : Fin (m + 1),
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) → (j : ℕ) < t) :
    Associated h₀ ((Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t).gcd
      fun j => vecPoly (b j)) := by
  -- `hm` (LLL82's `m ≥ l`) is not used
  have _ := hm
  exact (sv_prop_2_16_core H h0 H27 hred hli hspan h214 ht hmax).2.2.2

/-- **Proposition (2.16), `h₀ = ± gcd(b₁, b₂, …, b_t)`**, given (2.7), under the hypotheses of
`prop_2_16_of` (LLL82's proof: "`h₀` is equal to `h₁`, up to sign"). -/
theorem prop_2_16_gcd_eq_of {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree * polyNormSq f ^ (m + f.natDegree)
      < (p ^ k) ^ (2 * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree))
    (hmax : ∀ j : Fin (m + 1),
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) → (j : ℕ) < t) :
    h₀ = (Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t).gcd (fun j => vecPoly (b j)) ∨
      h₀ = -(Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t).gcd
        (fun j => vecPoly (b j)) := by
  obtain ⟨u, hu⟩ := prop_2_16_gcd_of H h0 hm H27 hred hli hspan h214 ht hmax
  obtain ⟨r, hr, hrC⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rcases Int.isUnit_iff.1 hr with rfl | rfl
  · left
    rw [← hu, ← hrC, C_1, mul_one]
  · right
    rw [← hu, ← hrC, C_neg, C_1, mul_neg_one, neg_neg]

/-! ### The real forms -/

/-- **Proposition (2.13)** with LLL82's real conditions, given (2.7): under (2.14)
`p^{kl} > 2^{mn/2} (2m choose m)^{n/2} |f|^{m+n}`, `deg(h₀) ≤ m` if and only if (2.15)
`|b₁| < (p^{kl}/|f|^m)^{1/n}` (LLL82's `b₁` is `b 0`). -/
theorem prop_2_13_real_of {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : (2 : ℝ) ^ ((m * f.natDegree : ℝ) / 2) *
      ((2 * m).choose m : ℝ) ^ ((f.natDegree : ℝ) / 2) *
      √(polyNormSq f : ℝ) ^ (m + f.natDegree) < (p : ℝ) ^ (k * h.natDegree)) :
    h₀.natDegree ≤ m ↔ √(vecNormSq (b 0) : ℝ) <
      ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)) := by
  rw [cond_2_14_iff] at h214
  rw [cond_2_15_iff H.natDegree_pos (one_le_polyNormSq H.f_ne_zero)]
  exact prop_2_13_of H h0 hm H27 hred hli hspan h214

/-- **Proposition (2.16)** with LLL82's real conditions, given (2.7): under (2.14), if `t` is the
largest index (1-indexed) with (2.17) `|b_t| < (p^{kl}/|f|^m)^{1/n}`, then `deg(h₀) = m + 1 − t`,
`h₀ = gcd(b₁, b₂, …, b_t)` up to sign, and (2.17) holds for all `j` with `1 ≤ j ≤ t` (0-indexed:
`j < t`). -/
theorem prop_2_16_real_of {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) (H27 : Prop27Concl p k f h h₀ m)
    {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : (2 : ℝ) ^ ((m * f.natDegree : ℝ) / 2) *
      ((2 * m).choose m : ℝ) ^ ((f.natDegree : ℝ) / 2) *
      √(polyNormSq f : ℝ) ^ (m + f.natDegree) < (p : ℝ) ^ (k * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧ √(vecNormSq (b j) : ℝ) <
      ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)))
    (hmax : ∀ j : Fin (m + 1), √(vecNormSq (b j) : ℝ) <
      ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)) →
        (j : ℕ) < t) :
    h₀.natDegree = m + 1 - t ∧
      Associated h₀ ((Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t).gcd
        fun j => vecPoly (b j)) ∧
      ∀ j : Fin (m + 1), (j : ℕ) < t → √(vecNormSq (b j) : ℝ) <
        ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)) := by
  rw [cond_2_14_iff] at h214
  simp only [cond_2_15_iff H.natDegree_pos (one_le_polyNormSq H.f_ne_zero)] at ht hmax ⊢
  obtain ⟨h1, h2, -, -⟩ := prop_2_16_of H h0 hm H27 hred hli hspan h214 ht hmax
  exact ⟨h1, prop_2_16_gcd_of H h0 hm H27 hred hli hspan h214 ht hmax, h2⟩

end ShortestVectorLIP.Factoring
