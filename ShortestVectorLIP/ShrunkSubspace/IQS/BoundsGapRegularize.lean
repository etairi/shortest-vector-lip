import ShortestVectorLIP.ShrunkSubspace.IQS.RoundUpBounds
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChainLoop

/-!
# The regularity calls of the main loop in the input size (stage S5.9a, part 3)

Track A (S3.9, `BoundsChainLoop`) bounds every number of a round of the main loop of [IQS18] Thm. 1.5 on `squarePad A`
outside the regularity lemma, and Track B (`RoundUpBounds`) bounds the finder calls of the regularity lemma
`iqsRegularize` ([IQS18] Lemma 4.1) in terms of fraction bounds `IsFracLE` on its inputs: `iqsRegularizeExp p d r a_B c_B
a_X c_X`. This file joins the two (plan §7.3, item 3): it converts Track A's common-denominator bounds (`HasCommonDen`)
into Track B's fraction bounds (`exists_isFracLE_of_hasCommonDen`) and states **the two regimes in which the main loop
calls the regularity lemma** as two instantiations of `iqsRegularizeExp`, each bounded by a polynomial in
`s = intMatFamilySize A`:

1. **The first call of a round**, `RU.run (squarePad A) D (r + 1) X₁` in `roundFinish`, on the coefficients
   `X₁ = roundCoeffs (squarePad A) d r A''` of the increment (`D = d (r + 1)`), which have large common denominators:
   `iqsFirstRegExp s p (m + n) D (r + 1) N = iqsRegularizeExp p D (r + 1) s 0 (iqsCoeffNumExp …) (iqsCoeffDenExp …)`,
   at most `iqsFirstRegBound s = 128 (s + 1)¹⁰` (`iqsFirstRegExp_le`; the plan's estimate `a_X, c_X ≈ S¹⁰`).
2. **The later calls**, `RU.run W D₀ k X` in the blow-up reduction (`reduceBlowup`), on an integer family `W` (the window
   family `(Bᵢ[I, J])ᵢ`) and natural-number coefficients at most `G ≤ (s + 1)³` (Track A's `roundFinish_bounds`,
   `reduceBlowup_step_bounds` with `iqs_g_le`): `iqsNatRegExp s p D₀ k G = iqsRegularizeExp p D₀ k s 0 (size G) 0`, at
   most `64 (s + 1)⁵` (`iqsNatRegExp_le`).

## Main results

* `isFracLE_squarePad`, `isFracLE_roundCoeffs_of_increment`: the inputs in Track B's form.
* `roundUpCallCount_le_poly`: `roundUpCallCount p d r ≤ 83 S¹⁸` for `p, r ≤ S` and `d ≤ S²`.
* `iqsRegularize_first_calls`: in the first regime, `iqsRegularize F' (squarePad A) D (r + 1) X₁` (for every finder
  `F'`, in particular `RU = iqsRoundUpOpt F'`) makes at most `iqsRegCallBound s = 256 (s + 1)¹⁹` finder calls, whose
  entries have height at most `2 ^ iqsFirstRegExp …` and bit size at most `2 iqsFirstRegBound s + 2`, and on which
  every number stored by the Bareiss finder has bit length at most `iqsRegBareissBound s = 1024 (s + 1)²⁰`.
* `iqsRegularize_nat_calls`: the same in the second regime, with the exponent `iqsNatRegExp …`.
* `iqsRegularize_window_calls`: the second regime for the window families `((squarePad A)ᵢ[I, J])ᵢ` of the blow-up
  reduction of a round.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra WordRAM

/-! ### The exponents -/

section Exponents

/-- The numerator exponent `size (N + 2) + c + ((n D)² + minorExp (p D²) c)`, `c = iqsEntryExp s`, of the coefficients
of the increment of a round on `squarePad A` (Track A's `hasCommonDen_roundCoeffs_of_increment`, `n = m + n` the size of
the padded square matrices, `D = d (r + 1)`). -/
def iqsCoeffNumExp (s p n D N : ℕ) : ℕ :=
  Nat.size (N + 2) + iqsEntryExp s + (n * D * (n * D) + minorExp (p * (D * D)) (iqsEntryExp s))

/-- The denominator exponent `minorExp (p D²) c`, `c = iqsEntryExp s`, of the coefficients of the increment. -/
def iqsCoeffDenExp (s p D : ℕ) : ℕ := minorExp (p * (D * D)) (iqsEntryExp s)

/-- **The exponent of the first regularity call of a round**: Track B's `iqsRegularizeExp` for the family `squarePad A`
(integers at most `2 ^ s`: `a_B = s`, `c_B = 0`) and the coefficients of the increment (`a_X = iqsCoeffNumExp`,
`c_X = iqsCoeffDenExp`). -/
def iqsFirstRegExp (s p n D r N : ℕ) : ℕ :=
  iqsRegularizeExp p D r s 0 (iqsCoeffNumExp s p n D N) (iqsCoeffDenExp s p D)

/-- **The exponent of the later regularity calls**: Track B's `iqsRegularizeExp` for a family of integers at most `2 ^ s`
and natural-number coefficients at most `G` (`a_X = size G`, `c_X = 0`). -/
def iqsNatRegExp (s p D r G : ℕ) : ℕ := iqsRegularizeExp p D r s 0 (Nat.size G) 0

/-- The polynomial `128 (s + 1)¹⁰` bounding the exponents of the regularity calls. -/
def iqsFirstRegBound (s : ℕ) : ℕ := 128 * (s + 1) ^ 10

/-- The polynomial `256 (s + 1)¹⁹` bounding the number of finder calls of one regularity call. -/
def iqsRegCallBound (s : ℕ) : ℕ := 256 * (s + 1) ^ 19

/-- The polynomial `1024 (s + 1)²⁰` bounding the bit length of every number stored by the Bareiss finder in the
regularity calls. -/
def iqsRegBareissBound (s : ℕ) : ℕ := 1024 * (s + 1) ^ 20

/-- `size ((r + 1)(d + 1)) ≤ 4 S³` for `r ≤ S` and `d ≤ S²`. -/
theorem size_succ_mul_succ_le {r d S : ℕ} (hS : 1 ≤ S) (hr : r ≤ S) (hd : d ≤ S ^ 2) :
    Nat.size ((r + 1) * (d + 1)) ≤ 4 * S ^ 3 := by
  refine (Nat.size_le_self _).trans ?_
  have h1 : (r + 1) * (d + 1) ≤ (S + 1) * (S ^ 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS (by norm_num)
  have h4 : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ hS
  calc (r + 1) * (d + 1) ≤ (S + 1) * (S ^ 2 + 1) := h1
    _ = S ^ 3 + S ^ 2 + S + 1 := by ring
    _ ≤ 4 * S ^ 3 := by omega

/-- **The exponent of a regularity call for a family of integers at most `2 ^ s`**: for `p ≤ s`, `d ≤ (s + 1)²` and
`r ≤ s + 1`, `iqsRegularizeExp p d r s 0 a c ≤ 16 (s + 1)⁵ + 7 (s + 1)⁴ + 8 (s + 1)³ + 16 (s + 1)² + 2 (s + 1) + 1 + a
+ c`. -/
theorem iqsRegularizeExp_le_of_int {p d r s a c : ℕ} (hp : p ≤ s) (hd : d ≤ (s + 1) ^ 2) (hr : r ≤ s + 1) :
    iqsRegularizeExp p d r s 0 a c ≤
      16 * (s + 1) ^ 5 + 7 * (s + 1) ^ 4 + 8 * (s + 1) ^ 3 + 16 * (s + 1) ^ 2 + 2 * (s + 1) + 1 + a + c := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hsz := size_succ_mul_succ_le hS hr hd
  have hp' : Nat.size p ≤ s + 1 := (Nat.size_le_self p).trans (by omega)
  have hd2 : d ^ 2 ≤ (s + 1) ^ 4 := by
    calc d ^ 2 ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hd 2
      _ = (s + 1) ^ 4 := by ring
  have hdsz : 4 * d * Nat.size ((r + 1) * (d + 1)) ≤ 16 * (s + 1) ^ 5 := by
    calc 4 * d * Nat.size ((r + 1) * (d + 1)) ≤ 4 * (s + 1) ^ 2 * (4 * (s + 1) ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd) hsz
      _ = 16 * (s + 1) ^ 5 := by ring
  unfold iqsRegularizeExp roundUpExp
  omega

private theorem gapReg_poly_first_le (s : ℕ) :
    16 * (s + 1) ^ 5 + 7 * (s + 1) ^ 4 + 8 * (s + 1) ^ 3 + 16 * (s + 1) ^ 2 + 2 * (s + 1) + 1 +
      ((s + 1) ^ 3 + 2 + 4 * (s + 1) + ((s + 1) ^ 6 + 8 * (s + 1) ^ 10)) + 8 * (s + 1) ^ 10 ≤ 128 * (s + 1) ^ 10 := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h6 : (s + 1) ^ 6 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  have h5 : (s + 1) ^ 5 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  have h4 : (s + 1) ^ 4 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  have h3 : (s + 1) ^ 3 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  have h2 : (s + 1) ^ 2 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  have h1 : s + 1 ≤ (s + 1) ^ 10 := Nat.le_self_pow (by norm_num) _
  have h0 : 1 ≤ (s + 1) ^ 10 := Nat.one_le_pow _ _ hS
  omega

/-- **The exponent of the first regularity call is polynomial**: for `p, n ≤ s`, `D ≤ (s + 1)²`, `r ≤ s + 1` and
`N ≤ (s + 1)³`, `iqsFirstRegExp s p n D r N ≤ 128 (s + 1)¹⁰`. -/
theorem iqsFirstRegExp_le {s p n D r N : ℕ} (hp : p ≤ s) (hn : n ≤ s) (hD : D ≤ (s + 1) ^ 2) (hr : r ≤ s + 1)
    (hN : N ≤ (s + 1) ^ 3) : iqsFirstRegExp s p n D r N ≤ iqsFirstRegBound s := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h1 := iqsRegularizeExp_le_of_int (a := iqsCoeffNumExp s p n D N) (c := iqsCoeffDenExp s p D) hp hD hr
  have hpD : p * (D * D) ≤ (s + 1) ^ 5 := by
    calc p * (D * D) ≤ (s + 1) * ((s + 1) ^ 2 * (s + 1) ^ 2) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hD hD)
      _ = (s + 1) ^ 5 := by ring
  have hμ : minorExp (p * (D * D)) (iqsEntryExp s) ≤ 8 * (s + 1) ^ 10 := by
    have := minorExp_le_poly hS (k := 5) (by norm_num) hpD (c := iqsEntryExp s) le_rfl
    norm_num at this
    exact this
  have hnD : n * D * (n * D) ≤ (s + 1) ^ 6 := by
    have e : n * D ≤ (s + 1) ^ 3 := by
      calc n * D ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) hD
        _ = (s + 1) ^ 3 := by ring
    calc n * D * (n * D) ≤ (s + 1) ^ 3 * (s + 1) ^ 3 := Nat.mul_le_mul e e
      _ = (s + 1) ^ 6 := by ring
  have hN2 : Nat.size (N + 2) ≤ (s + 1) ^ 3 + 2 := (Nat.size_le_self _).trans (by omega)
  have hnum : iqsCoeffNumExp s p n D N ≤ (s + 1) ^ 3 + 2 + 4 * (s + 1) + ((s + 1) ^ 6 + 8 * (s + 1) ^ 10) := by
    unfold iqsCoeffNumExp iqsEntryExp
    unfold iqsEntryExp at hμ
    omega
  have hden : iqsCoeffDenExp s p D ≤ 8 * (s + 1) ^ 10 := hμ
  unfold iqsFirstRegExp iqsFirstRegBound
  exact h1.trans ((Nat.add_le_add (Nat.add_le_add_left hnum _) hden).trans (gapReg_poly_first_le s))

/-- **The exponent of the later regularity calls is polynomial**: for `p ≤ s`, `D ≤ (s + 1)²`, `r ≤ s + 1` and
`G ≤ (s + 1)³`, `iqsNatRegExp s p D r G ≤ 64 (s + 1)⁵ ≤ iqsFirstRegBound s`. -/
theorem iqsNatRegExp_le {s p D r G : ℕ} (hp : p ≤ s) (hD : D ≤ (s + 1) ^ 2) (hr : r ≤ s + 1)
    (hG : G ≤ (s + 1) ^ 3) : iqsNatRegExp s p D r G ≤ 64 * (s + 1) ^ 5 ∧ 64 * (s + 1) ^ 5 ≤ iqsFirstRegBound s := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h1 := iqsRegularizeExp_le_of_int (a := Nat.size G) (c := 0) hp hD hr
  have hG' : Nat.size G ≤ (s + 1) ^ 3 := (Nat.size_le_self G).trans hG
  have h4 : (s + 1) ^ 4 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right hS (by norm_num)
  have h3 : (s + 1) ^ 3 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right hS (by norm_num)
  have h2 : (s + 1) ^ 2 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right hS (by norm_num)
  have h1' : s + 1 ≤ (s + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h0 : 1 ≤ (s + 1) ^ 5 := Nat.one_le_pow _ _ hS
  have h510 : (s + 1) ^ 5 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold iqsNatRegExp
    omega
  · unfold iqsFirstRegBound
    omega

/-- **The number of finder calls of `roundUpRank`, polynomially**: `roundUpCallCount p d r ≤ 83 S¹⁸` for `p, r ≤ S`,
`d ≤ S²` and `1 ≤ S`. -/
theorem roundUpCallCount_le_poly {p d r S : ℕ} (hS : 1 ≤ S) (hp : p ≤ S) (hd : d ≤ S ^ 2) (hr : r ≤ S) :
    roundUpCallCount p d r ≤ 83 * S ^ 18 := by
  unfold roundUpCallCount
  have hrd : r * d ≤ S ^ 3 := by
    calc r * d ≤ S * S ^ 2 := Nat.mul_le_mul hr hd
      _ = S ^ 3 := by ring
  have hr1d : (r - 1) * d ≤ S ^ 3 := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hrd
  have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ hS
  have hS5 : 1 ≤ S ^ 5 := Nat.one_le_pow _ _ hS
  have e1 : (r - 1) * d + 1 + 1 ≤ 3 * S ^ 3 := by omega
  have e2 : ((r - 1) * d + 1) * (2 * d) + 1 ≤ 5 * S ^ 5 := by
    have h1 : (r - 1) * d + 1 ≤ 2 * S ^ 3 := by omega
    have h2 : 2 * d ≤ 2 * S ^ 2 := Nat.mul_le_mul_left 2 hd
    calc ((r - 1) * d + 1) * (2 * d) + 1 ≤ 2 * S ^ 3 * (2 * S ^ 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
      _ = 4 * S ^ 5 + 1 := by ring
      _ ≤ 5 * S ^ 5 := by omega
  have e3 : r * d + 1 ≤ 2 * S ^ 3 := by omega
  have e4 : r * d * d + 1 ≤ 2 * S ^ 5 := by
    calc r * d * d + 1 ≤ S ^ 3 * S ^ 2 + 1 := Nat.add_le_add_right (Nat.mul_le_mul hrd hd) 1
      _ = S ^ 5 + 1 := by ring
      _ ≤ 2 * S ^ 5 := by omega
  have e5 : p * (d * d) ≤ S ^ 5 := by
    calc p * (d * d) ≤ S * (S ^ 2 * S ^ 2) := Nat.mul_le_mul hp (Nat.mul_le_mul hd hd)
      _ = S ^ 5 := by ring
  calc p * (d * d) * (((r - 1) * d + 1 + 1) * (((r - 1) * d + 1) * (2 * d) + 1) ^ 2 +
        (r * d + 1) * (r * d * d + 1) ^ 2)
      ≤ S ^ 5 * ((3 * S ^ 3) * (5 * S ^ 5) ^ 2 + (2 * S ^ 3) * (2 * S ^ 5) ^ 2) := by
        gcongr
    _ = 83 * S ^ 18 := by ring

/-- The number of finder calls of `iqsRegularize` on an `m × n` family, `(m + n + 1)(roundUpCallCount p d r + 2)`, is at
most `256 (s + 1)¹⁹` for `p ≤ s`, `m + n + 1 ≤ 3 (s + 1)`, `d ≤ (s + 1)²` and `r ≤ s + 1`. -/
theorem iqsRegularize_callCount_le {p m n d r s : ℕ} (hp : p ≤ s) (hmn : m + n + 1 ≤ 3 * (s + 1))
    (hd : d ≤ (s + 1) ^ 2) (hr : r ≤ s + 1) : (m + n + 1) * (roundUpCallCount p d r + 2) ≤ iqsRegCallBound s := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h1 := roundUpCallCount_le_poly hS (by omega : p ≤ s + 1) hd hr
  have h18 : 1 ≤ (s + 1) ^ 18 := Nat.one_le_pow _ _ hS
  calc (m + n + 1) * (roundUpCallCount p d r + 2) ≤ (3 * (s + 1)) * (85 * (s + 1) ^ 18) :=
        Nat.mul_le_mul hmn (by omega)
    _ = 255 * (s + 1) ^ 19 := by ring
    _ ≤ iqsRegCallBound s := by unfold iqsRegCallBound; omega

/-- **Bareiss data of the regularity calls**: on a matrix with at most `(s + 1)⁵` rows and columns whose entries have
height at most `2 ^ e`, `e ≤ 128 (s + 1)¹⁰`, every number stored by the Bareiss finder has bit length at most
`iqsRegBareissBound s = 1024 (s + 1)²⁰`. -/
theorem bareissBits_le_iqsRegBareissBound {k l e s : ℕ} (hk : k ≤ (s + 1) ^ 5) (hl : l ≤ (s + 1) ^ 5)
    (he : e ≤ iqsFirstRegBound s) : bareissBits k l e ≤ iqsRegBareissBound s := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  refine (bareissBits_le ((min_le_left _ _).trans hk) hl he).trans ?_
  have h5 : 1 ≤ (s + 1) ^ 5 := Nat.one_le_pow _ _ hS
  have h15 : (s + 1) ^ 5 ≤ (s + 1) ^ 15 := Nat.pow_le_pow_right hS (by norm_num)
  have h0 : 1 ≤ (s + 1) ^ 15 := Nat.one_le_pow _ _ hS
  have h20 : 1 ≤ (s + 1) ^ 20 := Nat.one_le_pow _ _ hS
  have e1 : ((s + 1) ^ 5 + 1) * (128 * (s + 1) ^ 10) ≤ 256 * (s + 1) ^ 15 := by
    calc ((s + 1) ^ 5 + 1) * (128 * (s + 1) ^ 10) ≤ (2 * (s + 1) ^ 5) * (128 * (s + 1) ^ 10) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 256 * (s + 1) ^ 15 := by ring
  have e2 : (s + 1) ^ 5 + ((s + 1) ^ 5 + 1) * (128 * (s + 1) ^ 10) + 3 ≤ 260 * (s + 1) ^ 15 := by omega
  unfold iqsFirstRegBound iqsRegBareissBound
  calc ((s + 1) ^ 5 + 1) * ((s + 1) ^ 5 + ((s + 1) ^ 5 + 1) * (128 * (s + 1) ^ 10) + 3) + 2
      ≤ (2 * (s + 1) ^ 5) * (260 * (s + 1) ^ 15) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) e2) 2
    _ = 520 * (s + 1) ^ 20 + 2 := by ring
    _ ≤ 1024 * (s + 1) ^ 20 := by omega

end Exponents

/-! ### The inputs in Track B's form -/

section Inputs

variable {p m n : ℕ}

/-- The family `squarePad A` consists of integers at most `2 ^ s`: fractions over `1` with numerators at most `2 ^ s`,
`s = intMatFamilySize A`. -/
theorem isFracLE_squarePad (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (i : Fin p) (x y : Fin (m + n)) :
    IsFracLE 1 (2 ^ intMatFamilySize A) (squarePad A i x y) :=
  (isIntLE_squarePad_of_intMatFamilySize A i x y).isFracLE

/-- **The coefficients of the increment in Track B's form** (plan §7.3, item 3): for a state `(d, X)` satisfying the
round invariant on `squarePad A`, any finder `F` and the increment `A''` returned by the rank increment with
`S = natScalars N`, the coefficients `X₁ = roundCoeffs (squarePad A) d r A''` are fractions over one denominator
`0 < e ≤ 2 ^ iqsCoeffDenExp …` with numerators at most `2 ^ iqsCoeffNumExp …` (Track A's
`hasCommonDen_roundCoeffs_of_increment` through `exists_isFracLE_of_hasCommonDen`), `D = d (r + 1)`. -/
theorem isFracLE_roundCoeffs_of_increment (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1) (natScalars N) =
      .increment A'') :
    ∃ e, 0 < e ∧ e ≤ 2 ^ iqsCoeffDenExp (intMatFamilySize A) p (d * (r + 1)) ∧
      ∀ i j k, IsFracLE e (2 ^ iqsCoeffNumExp (intMatFamilySize A) p (m + n) (d * (r + 1)) N)
        (roundCoeffs F (squarePad A) d r A'' i j k) := by
  obtain ⟨hB, hA₀, -⟩ := isIntLE_round A hI
  obtain ⟨e, he, heE, hXf⟩ := exists_isFracLE_of_hasCommonDen (hasCommonDen_roundCoeffs_of_increment F (squarePad A)
    hB hA₀ hA)
  exact ⟨e, he, heE, fun i j k => hXf (i, j, k)⟩

end Inputs

/-! ### The two regimes -/

section Regimes

variable {p m n : ℕ}

/-- **The first regularity call of a round** (plan §7.3, item 3): for a state `(d, X)` satisfying the round invariant on
`squarePad A`, any finder `F`, `r d ≤ rk A₀`, `N ≤ (r + 1) rk A₀` (in a round `r = ⌊rk A₀ / d⌋` and
`N = (r + 1) rk A₀`), the increment `A''` and `X₁ = roundCoeffs (squarePad A) d r A''` in `ℬ^{D}`, `D = d (r + 1)`, the
regularity procedure `iqsRegularize F' (squarePad A) D (r + 1) X₁` (with any finder `F'`; `RU.run` for
`RU = iqsRoundUpOpt F'`) makes at most `iqsRegCallBound s = 256 (s + 1)¹⁹` finder calls; the entries of the matrices of
its rank tests, of its blow-up matrices and of their restrictions have height at most
`2 ^ iqsFirstRegExp s p (m + n) D (r + 1) N`, an exponent at most `iqsFirstRegBound s = 128 (s + 1)¹⁰`, hence bit size at
most `2 iqsFirstRegBound s + 2`; and every number stored by the Bareiss finder on these matrices has bit length at most
`iqsRegBareissBound s = 1024 (s + 1)²⁰`. -/
theorem iqsRegularize_first_calls (F F' : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ F.rk (blowupMatrix (squarePad A) X)) (hN : N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1) (natScalars N) =
      .increment A'') :
    iqsFirstRegExp (intMatFamilySize A) p (m + n) (d * (r + 1)) (r + 1) N ≤ iqsFirstRegBound (intMatFamilySize A) ∧
    (iqsRegularizeRankCalls F' (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A'')).length +
        (iqsRegularizeMinorCalls F' (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A'')).length +
        (iqsRegularizeSubCalls F' (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A'')).length ≤
      iqsRegCallBound (intMatFamilySize A) ∧
    (∀ M ∈ iqsRegularizeRankCalls F' (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A''),
      (∀ u v, RatHeightLE (iqsFirstRegExp (intMatFamilySize A) p (m + n) (d * (r + 1)) (r + 1) N) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound (intMatFamilySize A) + 2) ∧
      BareissBitsLE M (iqsRegBareissBound (intMatFamilySize A))) ∧
    (∀ M ∈ iqsRegularizeMinorCalls F' (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A''),
      (∀ u v, RatHeightLE (iqsFirstRegExp (intMatFamilySize A) p (m + n) (d * (r + 1)) (r + 1) N) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound (intMatFamilySize A) + 2) ∧
      BareissBitsLE M (iqsRegBareissBound (intMatFamilySize A))) ∧
    ∀ M ∈ iqsRegularizeSubCalls F' (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A''),
      (∀ u v, RatHeightLE (iqsFirstRegExp (intMatFamilySize A) p (m + n) (d * (r + 1)) (r + 1) N) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound (intMatFamilySize A) + 2) ∧
      BareissBitsLE M (iqsRegBareissBound (intMatFamilySize A)) := by
  obtain ⟨hd, hdn, hMs, hrk, -⟩ := round_params_le F A hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hD : d * (r + 1) ≤ (s + 1) ^ 2 := by
    calc d * (r + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (s + 1) ^ 2 := (pow_two _).symm
  have hN3 : N ≤ (s + 1) ^ 3 := by
    calc N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X) := hN
      _ ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) (hrk.trans hMs)
      _ = (s + 1) ^ 3 := by ring
  have hexp := iqsFirstRegExp_le (p := p) (n := m + n) (by omega) (by omega) hD (by omega : r + 1 ≤ s + 1) hN3
  obtain ⟨eX, heX, heX', hXf⟩ := isFracLE_roundCoeffs_of_increment F A hI hA
  have hBf := isFracLE_squarePad A
  -- the heights
  have hrank : ∀ M ∈ iqsRegularizeRankCalls F' (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A''),
      ∀ u v, RatHeightLE (iqsFirstRegExp s p (m + n) (d * (r + 1)) (r + 1) N) (M u v) := fun M hM u v =>
    ratHeightLE_of_mem_iqsRegularizeRankCalls (aB := s) (cB := 0) F' Nat.one_pos heX hBf hXf le_rfl (by norm_num)
      le_rfl heX' hM u v
  have hminor : ∀ M ∈ iqsRegularizeMinorCalls F' (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs F (squarePad A) d r A''),
      ∀ u v, RatHeightLE (iqsFirstRegExp s p (m + n) (d * (r + 1)) (r + 1) N) (M u v) := fun M hM u v =>
    ratHeightLE_of_mem_iqsRegularizeMinorCalls (aB := s) (cB := 0) (aX := iqsCoeffNumExp s p (m + n) (d * (r + 1)) N)
      (cX := iqsCoeffDenExp s p (d * (r + 1))) F' Nat.one_pos hBf le_rfl (by norm_num) hM u v
  have hsub : ∀ M ∈ iqsRegularizeSubCalls F' (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs F (squarePad A) d r A''),
      ∀ u v, RatHeightLE (iqsFirstRegExp s p (m + n) (d * (r + 1)) (r + 1) N) (M u v) := fun M hM u v =>
    ratHeightLE_of_mem_iqsRegularizeSubCalls (aB := s) (cB := 0) (aX := iqsCoeffNumExp s p (m + n) (d * (r + 1)) N)
      (cX := iqsCoeffDenExp s p (d * (r + 1))) F' Nat.one_pos hBf le_rfl (by norm_num) hM u v
  have hbits : ∀ {q : ℚ}, RatHeightLE (iqsFirstRegExp s p (m + n) (d * (r + 1)) (r + 1) N) q →
      ratBits q ≤ 2 * iqsFirstRegBound s + 2 := fun hq => (ratBits_le_of_ratHeightLE hq).trans (by omega)
  -- the dimensions
  have hφ : (d * (r + 1)).totient ≤ (s + 1) ^ 2 := (Nat.totient_le _).trans hD
  have hdim3 : (m + n) * (d * (r + 1)) ≤ (s + 1) ^ 3 := by
    calc (m + n) * (d * (r + 1)) ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) hD
      _ = (s + 1) ^ 3 := by ring
  have h35 : (s + 1) ^ 3 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right hS (by norm_num)
  have hdim5 : (m + n) * (d * (r + 1)) * (d * (r + 1)).totient ≤ (s + 1) ^ 5 := by
    calc (m + n) * (d * (r + 1)) * (d * (r + 1)).totient ≤ (s + 1) ^ 3 * (s + 1) ^ 2 := Nat.mul_le_mul hdim3 hφ
      _ = (s + 1) ^ 5 := by ring
  have hsub3 : (r + 1) * (d * (r + 1)) ≤ (s + 1) ^ 3 := by
    calc (r + 1) * (d * (r + 1)) ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) hD
      _ = (s + 1) ^ 3 := by ring
  refine ⟨hexp, ?_, fun M hM => ⟨hrank M hM, fun u v => hbits (hrank M hM u v), ?_⟩,
    fun M hM => ⟨hminor M hM, fun u v => hbits (hminor M hM u v), ?_⟩,
    fun M hM => ⟨hsub M hM, fun u v => hbits (hsub M hM u v), ?_⟩⟩
  · exact (length_iqsRegularizeCalls_add_le F' (squarePad A) (d * (r + 1)) (r + 1) _).trans
      (iqsRegularize_callCount_le (by omega) (by omega) hD (by omega))
  · refine (bareissBitsLE_of_ratHeightLE M (hrank M hM)).mono ?_
    simp only [finEnum_card_fin_prod_prod]
    exact bareissBits_le_iqsRegBareissBound hdim5 hdim5 hexp
  · refine (bareissBitsLE_of_ratHeightLE M (hminor M hM)).mono ?_
    simp only [finEnum_card_fin_prod]
    exact bareissBits_le_iqsRegBareissBound (hdim3.trans h35) (hdim3.trans h35) hexp
  · refine (bareissBitsLE_of_ratHeightLE M (hsub M hM)).mono ?_
    simp only [FinEnum.card_fin, finEnum_card_fin_prod]
    exact bareissBits_le_iqsRegBareissBound (hsub3.trans h35) (hdim3.trans h35) hexp

/-- **The later regularity calls** (plan §7.3, item 3): for a family `W` of `k × k` integer matrices with entries at most
`2 ^ s`, `p ≤ s`, `k ≤ s + 1`, `D ≤ (s + 1)²` and coefficients `X` that are natural numbers at most `G ≤ (s + 1)³`, the
regularity procedure `iqsRegularize F W D k X` (with any finder `F`) makes at most `iqsRegCallBound s` finder calls; the
entries of their matrices have height at most `2 ^ iqsNatRegExp s p D k G`, an exponent at most `64 (s + 1)⁵`, hence bit
size at most `2 iqsFirstRegBound s + 2`; and every number stored by the Bareiss finder on them has bit length at most
`iqsRegBareissBound s`. -/
theorem iqsRegularize_nat_calls (F : MaxMinorFinder ℚ) {p k : ℕ} (W : Fin p → Matrix (Fin k) (Fin k) ℚ) {s : ℕ}
    (hW : ∀ i x y, IsIntLE (2 ^ s) (W i x y)) (hp : p ≤ s) (hk : k ≤ s + 1) {D : ℕ} (hD : D ≤ (s + 1) ^ 2) {G : ℕ}
    (hG : G ≤ (s + 1) ^ 3) (X : Fin p → Matrix (Fin D) (Fin D) ℚ) (hX : ∀ i j l, ∃ t : ℕ, t ≤ G ∧ X i j l = t) :
    iqsNatRegExp s p D k G ≤ 64 * (s + 1) ^ 5 ∧
    (iqsRegularizeRankCalls F W D k X).length + (iqsRegularizeMinorCalls F W D k X).length +
        (iqsRegularizeSubCalls F W D k X).length ≤ iqsRegCallBound s ∧
    (∀ M ∈ iqsRegularizeRankCalls F W D k X, (∀ u v, RatHeightLE (iqsNatRegExp s p D k G) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound s + 2) ∧ BareissBitsLE M (iqsRegBareissBound s)) ∧
    (∀ M ∈ iqsRegularizeMinorCalls F W D k X, (∀ u v, RatHeightLE (iqsNatRegExp s p D k G) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound s + 2) ∧ BareissBitsLE M (iqsRegBareissBound s)) ∧
    ∀ M ∈ iqsRegularizeSubCalls F W D k X, (∀ u v, RatHeightLE (iqsNatRegExp s p D k G) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound s + 2) ∧ BareissBitsLE M (iqsRegBareissBound s) := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  obtain ⟨hexp, hexp'⟩ := iqsNatRegExp_le hp hD hk hG
  have hexp2 := hexp.trans hexp'
  have hWf : ∀ i x y, IsFracLE 1 (2 ^ s) (W i x y) := fun i x y => (hW i x y).isFracLE
  have hXf : ∀ i j l, IsFracLE 1 G (X i j l) := fun i j l => by
    obtain ⟨t, ht, he⟩ := hX i j l
    rw [he]
    exact isFracLE_natCast ht
  have hG' : G ≤ 2 ^ Nat.size G := (Nat.lt_size_self G).le
  have hrank : ∀ M ∈ iqsRegularizeRankCalls F W D k X, ∀ u v, RatHeightLE (iqsNatRegExp s p D k G) (M u v) :=
    fun M hM u v => ratHeightLE_of_mem_iqsRegularizeRankCalls (aB := s) (cB := 0) (aX := Nat.size G) (cX := 0) F
      Nat.one_pos Nat.one_pos hWf hXf le_rfl (by norm_num) hG' (by norm_num) hM u v
  have hminor : ∀ M ∈ iqsRegularizeMinorCalls F W D k X, ∀ u v, RatHeightLE (iqsNatRegExp s p D k G) (M u v) :=
    fun M hM u v => ratHeightLE_of_mem_iqsRegularizeMinorCalls (aB := s) (cB := 0) (aX := Nat.size G) (cX := 0) F
      Nat.one_pos hWf le_rfl (by norm_num) hM u v
  have hsub : ∀ M ∈ iqsRegularizeSubCalls F W D k X, ∀ u v, RatHeightLE (iqsNatRegExp s p D k G) (M u v) :=
    fun M hM u v => ratHeightLE_of_mem_iqsRegularizeSubCalls (aB := s) (cB := 0) (aX := Nat.size G) (cX := 0) F
      Nat.one_pos hWf le_rfl (by norm_num) hM u v
  have hbits : ∀ {q : ℚ}, RatHeightLE (iqsNatRegExp s p D k G) q → ratBits q ≤ 2 * iqsFirstRegBound s + 2 :=
    fun hq => (ratBits_le_of_ratHeightLE hq).trans (by omega)
  have hφ : D.totient ≤ (s + 1) ^ 2 := (Nat.totient_le _).trans hD
  have hdim3 : k * D ≤ (s + 1) ^ 3 := by
    calc k * D ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul hk hD
      _ = (s + 1) ^ 3 := by ring
  have h35 : (s + 1) ^ 3 ≤ (s + 1) ^ 5 := Nat.pow_le_pow_right hS (by norm_num)
  have hdim5 : k * D * D.totient ≤ (s + 1) ^ 5 := by
    calc k * D * D.totient ≤ (s + 1) ^ 3 * (s + 1) ^ 2 := Nat.mul_le_mul hdim3 hφ
      _ = (s + 1) ^ 5 := by ring
  refine ⟨hexp, ?_, fun M hM => ⟨hrank M hM, fun u v => hbits (hrank M hM u v), ?_⟩,
    fun M hM => ⟨hminor M hM, fun u v => hbits (hminor M hM u v), ?_⟩,
    fun M hM => ⟨hsub M hM, fun u v => hbits (hsub M hM u v), ?_⟩⟩
  · exact (length_iqsRegularizeCalls_add_le F W D k X).trans (iqsRegularize_callCount_le hp (by omega) hD hk)
  · refine (bareissBitsLE_of_ratHeightLE M (hrank M hM)).mono ?_
    simp only [finEnum_card_fin_prod_prod]
    exact bareissBits_le_iqsRegBareissBound hdim5 hdim5 hexp2
  · refine (bareissBitsLE_of_ratHeightLE M (hminor M hM)).mono ?_
    simp only [finEnum_card_fin_prod]
    exact bareissBits_le_iqsRegBareissBound (hdim3.trans h35) (hdim3.trans h35) hexp2
  · refine (bareissBitsLE_of_ratHeightLE M (hsub M hM)).mono ?_
    simp only [FinEnum.card_fin, finEnum_card_fin_prod]
    have hkD : k * D ≤ (s + 1) ^ 5 := hdim3.trans h35
    exact bareissBits_le_iqsRegBareissBound hkD hkD hexp2

/-- **The regularity calls of the blow-up reduction of a round** (plan §7.3, item 3): on the window family
`W = ((squarePad A)ᵢ[I, J])ᵢ` of an `(r + 1) × (r + 1)` window with `r ≤ m + n`, in blow-up size `D₀ ≤ (m + n + 1)²`, with
natural-number coefficients at most `(s + 1)³` (the coefficients of every state of the blow-up reduction:
`roundFinish_bounds`, `reduceBlowup_step_bounds` with `g n d r = r d` and `iqs_g_le`), `iqsRegularize F W D₀ (r + 1) X`
satisfies every bound of `iqsRegularize_nat_calls` with `s = intMatFamilySize A`. -/
theorem iqsRegularize_window_calls (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {r : ℕ}
    (hr : r ≤ m + n) (I J : Fin (r + 1) → Fin (m + n)) {D₀ : ℕ} (hD₀ : D₀ ≤ (m + n + 1) ^ 2)
    (X : Fin p → Matrix (Fin D₀) (Fin D₀) ℚ)
    (hX : ∀ i j l, ∃ t : ℕ, t ≤ (intMatFamilySize A + 1) ^ 3 ∧ X i j l = t) :
    iqsNatRegExp (intMatFamilySize A) p D₀ (r + 1) ((intMatFamilySize A + 1) ^ 3) ≤
      64 * (intMatFamilySize A + 1) ^ 5 ∧
    (iqsRegularizeRankCalls F (fun i => (squarePad A i).submatrix I J) D₀ (r + 1) X).length +
        (iqsRegularizeMinorCalls F (fun i => (squarePad A i).submatrix I J) D₀ (r + 1) X).length +
        (iqsRegularizeSubCalls F (fun i => (squarePad A i).submatrix I J) D₀ (r + 1) X).length ≤
      iqsRegCallBound (intMatFamilySize A) ∧
    (∀ M ∈ iqsRegularizeRankCalls F (fun i => (squarePad A i).submatrix I J) D₀ (r + 1) X,
      (∀ u v, RatHeightLE (iqsNatRegExp (intMatFamilySize A) p D₀ (r + 1) ((intMatFamilySize A + 1) ^ 3)) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound (intMatFamilySize A) + 2) ∧
      BareissBitsLE M (iqsRegBareissBound (intMatFamilySize A))) ∧
    (∀ M ∈ iqsRegularizeMinorCalls F (fun i => (squarePad A i).submatrix I J) D₀ (r + 1) X,
      (∀ u v, RatHeightLE (iqsNatRegExp (intMatFamilySize A) p D₀ (r + 1) ((intMatFamilySize A + 1) ^ 3)) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound (intMatFamilySize A) + 2) ∧
      BareissBitsLE M (iqsRegBareissBound (intMatFamilySize A))) ∧
    ∀ M ∈ iqsRegularizeSubCalls F (fun i => (squarePad A i).submatrix I J) D₀ (r + 1) X,
      (∀ u v, RatHeightLE (iqsNatRegExp (intMatFamilySize A) p D₀ (r + 1) ((intMatFamilySize A + 1) ^ 3)) (M u v)) ∧
      (∀ u v, ratBits (M u v) ≤ 2 * iqsFirstRegBound (intMatFamilySize A) + 2) ∧
      BareissBitsLE M (iqsRegBareissBound (intMatFamilySize A)) := by
  have hs := add_le_intMatFamilySize A
  have hW : ∀ i x y, IsIntLE (2 ^ intMatFamilySize A) ((fun i => (squarePad A i).submatrix I J) i x y) :=
    fun i x y => isIntLE_squarePad_of_intMatFamilySize A i (I x) (J y)
  have hD : D₀ ≤ (intMatFamilySize A + 1) ^ 2 := hD₀.trans (Nat.pow_le_pow_left (by omega) 2)
  exact iqsRegularize_nat_calls F _ hW (by omega) (by omega) hD le_rfl X hX

end Regimes

/-! ### The size hypotheses of the word-RAM contract `RegularizeSpec` -/

section SpecSizes

variable {p m n : ℕ}

/-- The numerator exponent of the coefficients of the increment is polynomial: `iqsCoeffNumExp s p n D N ≤ 16 (s + 1)¹⁰`
for `p, n ≤ s`, `D ≤ (s + 1)²` and `N ≤ (s + 1)³`; it dominates `s` and the denominator exponent `iqsCoeffDenExp s p D`. -/
theorem iqsCoeffNumExp_le {s p n D N : ℕ} (hp : p ≤ s) (hn : n ≤ s) (hD : D ≤ (s + 1) ^ 2) (hN : N ≤ (s + 1) ^ 3) :
    iqsCoeffNumExp s p n D N ≤ 16 * (s + 1) ^ 10 ∧ s ≤ iqsCoeffNumExp s p n D N ∧
      iqsCoeffDenExp s p D ≤ iqsCoeffNumExp s p n D N := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hpD : p * (D * D) ≤ (s + 1) ^ 5 := by
    calc p * (D * D) ≤ (s + 1) * ((s + 1) ^ 2 * (s + 1) ^ 2) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hD hD)
      _ = (s + 1) ^ 5 := by ring
  have hμ : minorExp (p * (D * D)) (iqsEntryExp s) ≤ 8 * (s + 1) ^ 10 := by
    have := minorExp_le_poly hS (k := 5) (by norm_num) hpD (c := iqsEntryExp s) le_rfl
    norm_num at this
    exact this
  have hnD : n * D * (n * D) ≤ (s + 1) ^ 6 := by
    have e : n * D ≤ (s + 1) ^ 3 := by
      calc n * D ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) hD
        _ = (s + 1) ^ 3 := by ring
    calc n * D * (n * D) ≤ (s + 1) ^ 3 * (s + 1) ^ 3 := Nat.mul_le_mul e e
      _ = (s + 1) ^ 6 := by ring
  have hN2 : Nat.size (N + 2) ≤ (s + 1) ^ 3 + 2 := (Nat.size_le_self _).trans (by omega)
  have h6 : (s + 1) ^ 6 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  have h3 : (s + 1) ^ 3 ≤ (s + 1) ^ 10 := Nat.pow_le_pow_right hS (by norm_num)
  have h1 : s + 1 ≤ (s + 1) ^ 10 := Nat.le_self_pow (by norm_num) _
  have h0 : 1 ≤ (s + 1) ^ 10 := Nat.one_le_pow _ _ hS
  unfold iqsCoeffNumExp iqsCoeffDenExp iqsEntryExp
  unfold iqsEntryExp at hμ
  refine ⟨by omega, by omega, by omega⟩

/-- **The size hypotheses of the first regularity call of a round** (plan §7.3, item 3), in the form of the word-RAM
contract `RegularizeSpec` (`IqsW.IqsFracBound B h ∧ IqsW.IqsFracBound X h`, `WordRAM/IQS/Specs.lean`): for a state `(d, X)`
satisfying the round invariant on `squarePad A`, `r d ≤ rk A₀`, `N ≤ (r + 1) rk A₀` and the increment `A''`, the family
`squarePad A` and the coefficients `X₁ = roundCoeffs (squarePad A) d r A''` are fractions over one denominator
`0 < e ≤ 2 ^ h` with numerators at most `2 ^ h`, for `h = iqsCoeffNumExp s p (m + n) D N ≤ 16 (s + 1)¹⁰`,
`D = d (r + 1)`. -/
theorem iqsFirstReg_fracBound (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ F.rk (blowupMatrix (squarePad A) X)) (hN : N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1) (natScalars N) =
      .increment A'') :
    (∃ e K : ℕ, 0 < e ∧ e ≤ 2 ^ iqsCoeffNumExp (intMatFamilySize A) p (m + n) (d * (r + 1)) N ∧
      K ≤ 2 ^ iqsCoeffNumExp (intMatFamilySize A) p (m + n) (d * (r + 1)) N ∧
      ∀ i x y, IsFracLE e K (squarePad A i x y)) ∧
    (∃ e K : ℕ, 0 < e ∧ e ≤ 2 ^ iqsCoeffNumExp (intMatFamilySize A) p (m + n) (d * (r + 1)) N ∧
      K ≤ 2 ^ iqsCoeffNumExp (intMatFamilySize A) p (m + n) (d * (r + 1)) N ∧
      ∀ i x y, IsFracLE e K (roundCoeffs F (squarePad A) d r A'' i x y)) ∧
    iqsCoeffNumExp (intMatFamilySize A) p (m + n) (d * (r + 1)) N ≤ 16 * (intMatFamilySize A + 1) ^ 10 := by
  obtain ⟨hd, hdn, hMs, hrk, -⟩ := round_params_le F A hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hD : d * (r + 1) ≤ (s + 1) ^ 2 := by
    calc d * (r + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (s + 1) ^ 2 := (pow_two _).symm
  have hN3 : N ≤ (s + 1) ^ 3 := by
    calc N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X) := hN
      _ ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) (hrk.trans hMs)
      _ = (s + 1) ^ 3 := by ring
  obtain ⟨h1, h2, h3⟩ := iqsCoeffNumExp_le (p := p) (n := m + n) (by omega) (by omega) hD hN3
  obtain ⟨e, he, heE, hXf⟩ := isFracLE_roundCoeffs_of_increment F A hI hA
  refine ⟨⟨1, 2 ^ s, Nat.one_pos, Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) h2, isFracLE_squarePad A⟩,
    ⟨e, _, he, heE.trans (Nat.pow_le_pow_right (by norm_num) h3), le_rfl, hXf⟩, h1⟩

/-- **The size hypotheses of the later regularity calls** (plan §7.3, item 3), in the form of the word-RAM contract
`RegularizeSpec`: a family `W` of integers at most `2 ^ s` (the window family of the blow-up reduction) and coefficients
that are natural numbers at most `(s + 1)³` are fractions over one denominator `0 < e ≤ 2 ^ h` with numerators at most
`2 ^ h`, for `h = iqsEntryExp s = 4 (s + 1)`. -/
theorem iqsNatReg_fracBound {k : ℕ} (W : Fin p → Matrix (Fin k) (Fin k) ℚ) {s : ℕ}
    (hW : ∀ i x y, IsIntLE (2 ^ s) (W i x y)) {D : ℕ} (X : Fin p → Matrix (Fin D) (Fin D) ℚ)
    (hX : ∀ i j l, ∃ t : ℕ, t ≤ (s + 1) ^ 3 ∧ X i j l = t) :
    (∃ e K : ℕ, 0 < e ∧ e ≤ 2 ^ iqsEntryExp s ∧ K ≤ 2 ^ iqsEntryExp s ∧ ∀ i x y, IsFracLE e K (W i x y)) ∧
    (∃ e K : ℕ, 0 < e ∧ e ≤ 2 ^ iqsEntryExp s ∧ K ≤ 2 ^ iqsEntryExp s ∧ ∀ i x y, IsFracLE e K (X i x y)) := by
  have hle : s ≤ iqsEntryExp s := by
    unfold iqsEntryExp
    omega
  have hcube : (s + 1) ^ 3 ≤ 2 ^ iqsEntryExp s := by
    have h1 : (s + 1) ^ 3 ≤ (2 ^ (s + 1)) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
    have h2 : (2 ^ (s + 1)) ^ 3 = 2 ^ (3 * (s + 1)) := by rw [← pow_mul, mul_comm]
    have h3 : 2 ^ (3 * (s + 1)) ≤ 2 ^ iqsEntryExp s := Nat.pow_le_pow_right (by norm_num) (by unfold iqsEntryExp; omega)
    omega
  refine ⟨⟨1, 2 ^ s, Nat.one_pos, Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) hle,
    fun i x y => (hW i x y).isFracLE⟩, ⟨1, (s + 1) ^ 3, Nat.one_pos, Nat.one_le_two_pow, hcube, fun i j l => ?_⟩⟩
  obtain ⟨t, ht, he⟩ := hX i j l
  rw [he]
  exact isFracLE_natCast ht

end SpecSizes

end ShortestVectorLIP.ShrunkSubspace
