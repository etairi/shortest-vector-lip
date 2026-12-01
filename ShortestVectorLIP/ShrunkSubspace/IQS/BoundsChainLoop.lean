import Mathlib
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChainInc
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBaseBits
import ShortestVectorLIP.ShrunkSubspace.IQS.Regularity

/-!
# Bit-length bounds for the main loop of the IQS algorithm (stage S3.9b, part 2)

The combined bounds for the main loop of [IQS18] Thm. 1.5 (`MainLoop`) on the zero-padded family `squarePad A` of an
integer family `A : Fin p → Matrix (Fin m) (Fin n) ℤ` of size `s = intMatFamilySize A` (`s ≥ p + m + n`). Every round
runs on a state `(d, X)` satisfying the round invariant `MainLoopInv` (part 1: `mainLoopInv_init`, `mainLoopInv_next`,
`mainLoopInv_of_mainLoopState`, `ncCertificate_mainLoopInv`), and everything below is stated under it.

**Explicit polynomials.** `iqsRoundBits s = 256 (s + 1)¹³` and `iqsFinishBits s G = 64 (s + 1)⁶ (size G + 1)`.

* `iqsRound_wong_bits`: the Wong phase of the rank increment (all vectors of `wongGens`, `wongSpanList`,
  `pathMapGens`, the preimages and kernel vectors, the numbers of the membership tests, `δ`, `A₀♯` and the certificate
  list): bit size (`ratBits`) at most `iqsRoundBits s`. The input is `A₀ = Σᵢ Bᵢ ⊗ Xᵢ` and the family `ℬ^{d}`.
* `iqsRound_increment_bits`: the pencils `A₀ ⊗ I + c C'` (`c ∈ natScalars N`), `C'`, the increment `A''`, the
  coefficients `roundCoeffs` and the vectors formed by `coeffsOf`: bit size at most `iqsRoundBits s`.
* `iqsRound_bareiss_bits`: every number stored by the Bareiss finder on every matrix whose rank or maximal minor the
  round computes before the regularity lemma (`A₀`, `colMatrix (wongSpanList k)`, `C'`, the pencils, the coefficient
  matrix of `coeffsOf`): bit length at most `iqsRoundBits s` (`BareissBitsLE`).

These three theorems do not depend on the regularity lemma (any `RoundUpOpt`). The remaining steps of a round
(`roundFinish`: the regularity lemma, the blow-up reduction and the coefficient reduction) depend on it only through the
size hypothesis `RoundUpSizeBound RU g` of part 1:

* `roundFinish_bounds`: for any family, under `RoundUpSizeBound RU g`, the coefficients returned by `RU.run` and by the
  blow-up reduction (`iqsRoundReduced`) are natural numbers at most `G`, the new blow-up size is at most `r + 2`, and the
  matrices tested by the coefficient reduction are integer matrices with entries at most `p β max((r + 1)(r + 2), G)`.
* `iqsRoundFinish_bits`: hence, on `squarePad A`, bit size at most `iqsFinishBits s G` for all of these numbers and for
  every number stored by the Bareiss finder on the tested matrices, for every `G` bounding `g k D r` on
  `k, r ≤ m + n + 1`, `D ≤ (m + n + 1)²`.
* `reduceBlowup_step_bounds`: every intermediate state of the blow-up reduction is the output of `RU.run` under its
  precondition, so its coefficients are at most `G` as well.
* `iqsRound_entry_bits`, `iqsMainLoop_state_bits`, `iqsNcCertificate_bits`: the data of a round, and every state
  reached by the loop from the start `⟨1, 0⟩` (in particular the output of `ncCertificate`), which satisfies the
  invariant, has `d ≤ m + n + 1` and coefficients of bit size at most `iqsRoundBits s`. `rank_roundCoeffs_gt`: the
  precondition of the regularity lemma holds in every round that reaches it.

**The concrete regularity lemma.** `roundUpSizeBound_iqsRoundUpOpt`: `iqsRoundUpOpt F` satisfies the size hypothesis
with `g n d r = r d` (`iqsRegularize_entry`), so `G = (s + 1)³` works and `iqsFinishBits s ((s + 1)³) ≤ iqsRoundBits s`
(`iqsRoundFinish_bits_iqs`). With `F = MaxMinorFinder.bareiss` and `RU = iqsRoundUpOpt MaxMinorFinder.bareiss`, every
number listed above, in every round of `ncCertificate` on `squarePad A`, has bit size at most `256 (s + 1)¹³`. The
numbers formed inside `RU.run` itself (the procedure `iqsRegularize` of [IQS18] Lemma 4.1) are not covered here.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra WordRAM
open scoped Kronecker

/-! ### Polynomial arithmetic -/

section Poly

/-- `bareissBits k l b ≤ (K + 1) (K + (L + 1) B + 3) + 2` for `min k l ≤ K`, `l ≤ L` and `b ≤ B`. -/
theorem bareissBits_le {k l b K L B : ℕ} (hK : min k l ≤ K) (hL : l ≤ L) (hB : b ≤ B) :
    bareissBits k l b ≤ (K + 1) * (K + (L + 1) * B + 3) + 2 := by
  unfold bareissBits
  gcongr

/-- `wongStepExp` is monotone. -/
theorem wongStepExp_mono {m m' n n' c c' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hc : c ≤ c') :
    wongStepExp m n c ≤ wongStepExp m' n' c' := by
  unfold wongStepExp
  have := minorExp_mono hn hc
  omega

/-- `minorExp R c ≤ 8 S^{2k}` for `R ≤ S^k`, `c ≤ 4 S`, `1 ≤ S` and `1 ≤ k`. -/
theorem minorExp_le_poly {R c S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) (hR : R ≤ S ^ k) (hc : c ≤ 4 * S) :
    minorExp R c ≤ 8 * S ^ (2 * k) := by
  have h1 : S ≤ S ^ k := Nat.le_self_pow (by omega) S
  have h2 : 1 ≤ S ^ k := Nat.one_le_pow _ _ (by omega)
  calc minorExp R c ≤ minorExp (S ^ k) (4 * S) := minorExp_mono hR hc
    _ = S ^ k * (S ^ k + 4 * S + 3) := rfl
    _ ≤ S ^ k * (8 * S ^ k) := Nat.mul_le_mul_left _ (by linarith)
    _ = 8 * S ^ (2 * k) := by rw [two_mul, pow_add]; ring

/-- `wongStepExp M M c ≤ 18 S⁴` for `M ≤ S²` and `c ≤ 4 S`. -/
theorem wongStepExp_le_poly {M c S : ℕ} (hS : 1 ≤ S) (hM : M ≤ S ^ 2) (hc : c ≤ 4 * S) :
    wongStepExp M M c ≤ 18 * S ^ 4 := by
  have h1 : minorExp M c ≤ 8 * S ^ (2 * 2) := minorExp_le_poly hS (by norm_num) hM hc
  have h2 : S ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S
  have h3 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS (by norm_num)
  norm_num at h1
  unfold wongStepExp
  linarith

/-- `wongPhaseExp M M c ≤ 54 S⁶` for `M ≤ S²` and `c ≤ 4 S`. -/
theorem wongPhaseExp_le_poly {M c S : ℕ} (hS : 1 ≤ S) (hM : M ≤ S ^ 2) (hc : c ≤ 4 * S) :
    wongPhaseExp M M c ≤ 54 * S ^ 6 := by
  have h1 := wongStepExp_le_poly hS hM hc
  have h2 : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc wongPhaseExp M M c = (M + 2) * wongStepExp M M c := rfl
    _ ≤ (3 * S ^ 2) * (18 * S ^ 4) := Nat.mul_le_mul (by linarith) h1
    _ = 54 * S ^ 6 := by ring

private theorem iqs_poly_colMatrix_le {S : ℕ} (hS : 1 ≤ S) :
    (S ^ 2 + 1) * (S ^ 2 + (2 * S ^ 5 + 1) * (36 * S ^ 6) + 3) + 2 ≤ 256 * S ^ 13 := by
  have h11 : S ^ 11 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h8 : S ^ 8 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h6 : S ^ 6 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h4 : S ^ 4 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h2 : S ^ 2 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h0 : 1 ≤ S ^ 13 := Nat.one_le_pow _ _ (by omega)
  calc (S ^ 2 + 1) * (S ^ 2 + (2 * S ^ 5 + 1) * (36 * S ^ 6) + 3) + 2
      = 72 * S ^ 13 + 72 * S ^ 11 + 36 * S ^ 8 + 36 * S ^ 6 + S ^ 4 + 4 * S ^ 2 + 5 := by ring
    _ ≤ 256 * S ^ 13 := by linarith

private theorem iqs_poly_cube_le {S : ℕ} (hS : 1 ≤ S) :
    (S ^ 3 + 1) * (S ^ 3 + (S ^ 3 + 1) * (8 * S ^ 3) + 3) + 2 ≤ 256 * S ^ 13 := by
  have h9 : S ^ 9 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h6 : S ^ 6 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h3 : S ^ 3 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h0 : 1 ≤ S ^ 13 := Nat.one_le_pow _ _ (by omega)
  calc (S ^ 3 + 1) * (S ^ 3 + (S ^ 3 + 1) * (8 * S ^ 3) + 3) + 2
      = 8 * S ^ 9 + 17 * S ^ 6 + 12 * S ^ 3 + 5 := by ring
    _ ≤ 256 * S ^ 13 := by linarith

private theorem iqs_poly_coeff_le {S : ℕ} (hS : 1 ≤ S) :
    (S ^ 5 + 1) * (S ^ 5 + (S ^ 5 + 1) * (5 * S) + 3) + 2 ≤ 256 * S ^ 13 := by
  have h11 : S ^ 11 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h10 : S ^ 10 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h6 : S ^ 6 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h5 : S ^ 5 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h1 : S ≤ S ^ 13 := Nat.le_self_pow (by norm_num) S
  have h0 : 1 ≤ S ^ 13 := Nat.one_le_pow _ _ (by omega)
  calc (S ^ 5 + 1) * (S ^ 5 + (S ^ 5 + 1) * (5 * S) + 3) + 2
      = 5 * S ^ 11 + S ^ 10 + 10 * S ^ 6 + 4 * S ^ 5 + 5 * S + 5 := by ring
    _ ≤ 256 * S ^ 13 := by linarith

private theorem iqs_poly_finish_le {T g : ℕ} (hT : 1 ≤ T) :
    (2 * T + 1) * (2 * T + (2 * T + 1) * (4 * T + g) + 3) + 2 ≤ 64 * T ^ 3 * (g + 1) := by
  have h1 : T ≤ T ^ 3 := Nat.le_self_pow (by norm_num) T
  have h2 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT (by norm_num)
  have h3 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hpoly : 4 * T ^ 2 + 4 * T + 1 ≤ 64 * T ^ 3 := by linarith
  have hg : (4 * T ^ 2 + 4 * T + 1) * g ≤ 64 * T ^ 3 * g := Nat.mul_le_mul_right g hpoly
  have hc : 16 * T ^ 3 + 20 * T ^ 2 + 12 * T + 5 ≤ 64 * T ^ 3 := by linarith
  calc (2 * T + 1) * (2 * T + (2 * T + 1) * (4 * T + g) + 3) + 2
      = (16 * T ^ 3 + 20 * T ^ 2 + 12 * T + 5) + (4 * T ^ 2 + 4 * T + 1) * g := by ring
    _ ≤ 64 * T ^ 3 + 64 * T ^ 3 * g := Nat.add_le_add hc hg
    _ = 64 * T ^ 3 * (g + 1) := by ring

/-- The bit length of a maximum: `size (max a b) ≤ size a + size b`. -/
theorem size_max_le (a b : ℕ) : Nat.size (max a b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le]
  have ha : a < 2 ^ (Nat.size a + Nat.size b) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
  have hb : b < 2 ^ (Nat.size a + Nat.size b) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  exact max_lt ha hb

/-- `size (p (N + 1)(N + 2)) ≤ p + 2 N + 3`. -/
theorem size_mul_succ_mul_le (p N : ℕ) : Nat.size (p * ((N + 1) * (N + 2))) ≤ p + 2 * N + 3 := by
  have h1 := Nat.size_mul_le p ((N + 1) * (N + 2))
  have h2 := Nat.size_mul_le (N + 1) (N + 2)
  have h3 := Nat.size_le_self p
  have h4 := Nat.size_le_self (N + 1)
  have h5 := Nat.size_le_self (N + 2)
  omega

end Poly

/-! ### The explicit polynomials and the parameters of a round -/

section Params

variable {p m n : ℕ}

/-- The entry exponent `4 (s + 1)` of a round of the main loop on `squarePad A`, `s = intMatFamilySize A`. -/
def iqsEntryExp (s : ℕ) : ℕ := 4 * (s + 1)

/-- **The explicit polynomial `256 (s + 1)¹³`**: the bit size of every number stored in a round of the main loop on
`squarePad A` outside the regularity lemma, `s = intMatFamilySize A`. -/
def iqsRoundBits (s : ℕ) : ℕ := 256 * (s + 1) ^ 13

/-- The size of an integer family dominates its numbers of matrices, rows and columns: `p + (m + n) ≤ s`. -/
theorem add_le_intMatFamilySize (A : Fin p → Matrix (Fin m) (Fin n) ℤ) : p + (m + n) ≤ intMatFamilySize A := by
  unfold intMatFamilySize
  omega

/-- Under the round invariant `0 < d ≤ n + 1` (`d ≤ ⌊rk / d⌋ + 1` and `rk ≤ n d`). -/
theorem pos_and_le_of_mainLoopInv {K : Type} [Field K] {B : Fin p → Matrix (Fin n) (Fin n) K} {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) K} (hI : MainLoopInv B d X) : 0 < d ∧ d ≤ n + 1 := by
  obtain ⟨hd, hinv, -⟩ := hI
  have h1 := Matrix.rank_le_card_width (blowupMatrix B X)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : (blowupMatrix B X).rank / d ≤ n := Nat.div_le_of_le_mul (by linarith)
  exact ⟨hd, by omega⟩

/-- **The parameters of a round** on `squarePad A` under the round invariant, `s = intMatFamilySize A`: `0 < d`,
`d ≤ m + n + 1 ≤ s + 1`, `(m + n) d ≤ (s + 1)²`, `rk A₀ ≤ (m + n) d` and `p d² ≤ (s + 1)³`. -/
theorem round_params_le (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    0 < d ∧ d ≤ m + n + 1 ∧ (m + n) * d ≤ (intMatFamilySize A + 1) ^ 2 ∧
      F.rk (blowupMatrix (squarePad A) X) ≤ (m + n) * d ∧ p * (d * d) ≤ (intMatFamilySize A + 1) ^ 3 := by
  obtain ⟨hd, hdn⟩ := pos_and_le_of_mainLoopInv hI
  have hs := add_le_intMatFamilySize A
  have hrk : F.rk (blowupMatrix (squarePad A) X) ≤ Fintype.card (Fin (m + n) × Fin d) :=
    F.size_find_le_card_width _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrk
  refine ⟨hd, hdn, ?_, hrk, ?_⟩
  · calc (m + n) * d ≤ (intMatFamilySize A + 1) * (intMatFamilySize A + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (intMatFamilySize A + 1) ^ 2 := (pow_two _).symm
  · calc p * (d * d) ≤ (intMatFamilySize A + 1) * ((intMatFamilySize A + 1) * (intMatFamilySize A + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (intMatFamilySize A + 1) ^ 3 := by ring

/-- **The entries of a round** on `squarePad A` under the round invariant: the family, the matrix
`A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` and the members of the blow-up family `ℬ^{d}` are integers at most
`2 ^ (4 (s + 1))` in absolute value (part 1: `isIntLE_blowupMatrix_squarePad_of_mainLoopInv`). -/
theorem isIntLE_round (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) :
    (∀ i a a', IsIntLE (2 ^ iqsEntryExp (intMatFamilySize A)) (squarePad A i a a')) ∧
      (∀ x y, IsIntLE (2 ^ iqsEntryExp (intMatFamilySize A)) (blowupMatrix (squarePad A) X x y)) ∧
      ∀ z x y, IsIntLE (2 ^ iqsEntryExp (intMatFamilySize A)) (blowup (squarePad A) d z x y) := by
  have hs := add_le_intMatFamilySize A
  have hle : intMatFamilySize A ≤ iqsEntryExp (intMatFamilySize A) := by
    unfold iqsEntryExp
    omega
  have hB : ∀ i a a', IsIntLE (2 ^ iqsEntryExp (intMatFamilySize A)) (squarePad A i a a') := fun i a a' =>
    (isIntLE_squarePad_of_intMatFamilySize A i a a').mono (Nat.pow_le_pow_right (by norm_num) hle)
  refine ⟨hB, fun x y => ?_, fun z x y => isIntLE_blowup hB d z x y⟩
  refine (isIntLE_blowupMatrix_squarePad_of_mainLoopInv A hI x y).mono (Nat.pow_le_pow_right (by norm_num) ?_)
  have h1 := size_mul_succ_mul_le p (m + n)
  unfold iqsEntryExp
  omega

/-- A rational of height at most `2 ^ h` with `h ≤ 127 (s + 1)¹³` has bit size at most `iqsRoundBits s`. -/
theorem ratBits_le_iqsRoundBits_of_ratHeightLE {q : ℚ} {h s : ℕ} (hq : RatHeightLE h q)
    (hh : h ≤ 127 * (s + 1) ^ 13) : ratBits q ≤ iqsRoundBits s := by
  have h1 := ratBits_le_of_ratHeightLE hq
  have h2 : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ (Nat.succ_pos s)
  unfold iqsRoundBits
  linarith

/-- The entries of a vector with common-denominator bounds `2 ^ a, 2 ^ e`, `a, e ≤ 127 (s + 1)¹³`, have bit size at
most `iqsRoundBits s`. -/
theorem ratBits_le_iqsRoundBits_of_hasCommonDen {ι : Type*} {v : ι → ℚ} {a e s : ℕ}
    (hv : HasCommonDen v (2 ^ a) (2 ^ e)) (ha : a ≤ 127 * (s + 1) ^ 13) (he : e ≤ 127 * (s + 1) ^ 13) (i : ι) :
    ratBits (v i) ≤ iqsRoundBits s :=
  ratBits_le_iqsRoundBits_of_ratHeightLE (hv.ratHeightLE i) (max_le ha he)

/-- An integer of absolute value at most `γ`, `size γ ≤ 127 (s + 1)¹³`, has bit size at most `iqsRoundBits s`. -/
theorem ratBits_le_iqsRoundBits_of_isIntLE {x : ℚ} {γ s : ℕ} (hx : IsIntLE γ x) (hγ : Nat.size γ ≤ 127 * (s + 1) ^ 13) :
    ratBits x ≤ iqsRoundBits s :=
  ratBits_le_iqsRoundBits_of_ratHeightLE hx.ratHeightLE hγ

/-- A rational with numerator at most `2 ^ h` and denominator at most `1` has height at most `2 ^ h`. -/
theorem ratHeightLE_of_num_den_le_one {q : ℚ} {h : ℕ} (hq : q.num.natAbs ≤ 2 ^ h ∧ q.den ≤ 1) : RatHeightLE h q :=
  ⟨hq.1, hq.2.trans Nat.one_le_two_pow⟩

private theorem phase_exps_le {M c s : ℕ} (hM : M ≤ (s + 1) ^ 2) (hc : c ≤ 4 * (s + 1)) :
    wongPhaseExp M M c ≤ 127 * (s + 1) ^ 13 ∧ (M + 2) * minorExp M c ≤ 127 * (s + 1) ^ 13 := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h1 := wongPhaseExp_le_poly hS hM hc
  have h2 : (M + 2) * minorExp M c ≤ wongPhaseExp M M c := by
    unfold wongPhaseExp
    exact Nat.mul_le_mul_left _ (minorExp_le_wongStepExp M M c)
  have h3 : (s + 1) ^ 6 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  constructor <;> linarith

end Params

/-! ### The rounds of the main loop, before the regularity lemma -/

section RoundBits

variable {p m n : ℕ}

/-- **The data of a round**: for a state `(d, X)` of the main loop on `squarePad A` satisfying the round invariant, the
entries of `squarePad A`, the coefficients `X`, the entries of `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` and of the members of
`ℬ^{d}` have bit size at most `iqsRoundBits s`, `s = intMatFamilySize A`. -/
theorem iqsRound_entry_bits (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) :
    (∀ i a a', ratBits (squarePad A i a a') ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ i j k, ratBits (X i j k) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ x y, ratBits (blowupMatrix (squarePad A) X x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ z x y, ratBits (blowup (squarePad A) d z x y) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨hB, hA₀, h𝒜⟩ := isIntLE_round A hI
  have hs := add_le_intMatFamilySize A
  have hS : 1 ≤ intMatFamilySize A + 1 := Nat.succ_pos _
  have h1 : intMatFamilySize A + 1 ≤ (intMatFamilySize A + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
  have h2 : (intMatFamilySize A + 1) ^ 2 ≤ (intMatFamilySize A + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have hsize : Nat.size (2 ^ iqsEntryExp (intMatFamilySize A)) ≤ 127 * (intMatFamilySize A + 1) ^ 13 := by
    rw [Nat.size_pow]
    unfold iqsEntryExp
    linarith
  refine ⟨fun i a a' => ratBits_le_iqsRoundBits_of_isIntLE (hB i a a') hsize, fun i j k => ?_,
    fun x y => ratBits_le_iqsRoundBits_of_isIntLE (hA₀ x y) hsize,
    fun z x y => ratBits_le_iqsRoundBits_of_isIntLE (h𝒜 z x y) hsize⟩
  obtain ⟨t, ht, he⟩ := hI.2.2 i j k
  rw [he]
  refine ratBits_le_iqsRoundBits_of_isIntLE (isIntLE_natCast ht) ?_
  have h3 : (m + n + 1) * (m + n + 2) ≤ (intMatFamilySize A + 1) * (intMatFamilySize A + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (intMatFamilySize A + 1) * (intMatFamilySize A + 2) ≤ 2 * (intMatFamilySize A + 1) ^ 2 := by nlinarith
  exact (Nat.size_le_self _).trans (by linarith)

/-- **The Wong phase of a round** (stage S3.9b, item 1, on the main loop): for a state `(d, X)` of the main loop on
`squarePad A` satisfying the round invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` and the family `ℬ^{d}`, and any finder
`F`, every number formed by the Wong phase of the rank increment has bit size at most `iqsRoundBits s`,
`s = intMatFamilySize A`:

1. the vectors `w` of the lists `pathMapGens cs (wongGens i)` with `i + |cs| ≤ rk A₀ + 1` (these include the lists
   `wongGens i = pathMapGens [] (wongGens i)` of the exit search, the lists tested by the backward selection and their
   intermediate lists), and the vectors `A₀♯ w`, `A₀ (A₀♯ w)` and `δ w` of the membership tests on them;
2. the preimages of these vectors and the kernel vectors of `A₀`, and their products with the family members;
3. the vectors of the lists `wongSpanList k`, `k ≤ rk A₀`, whose bases are the `wongGens (k + 1)`;
4. `δ` and the entries of `A₀♯`;
5. the vectors of the certificate list. -/
theorem iqsRound_wong_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ F.rk (blowupMatrix (squarePad A) X) + 1 →
      ∀ w ∈ pathMapGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) cs
        (wongGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) i),
      (∀ j, ratBits (w j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ j, ratBits ((F.pinv (blowupMatrix (squarePad A) X) *ᵥ w) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ j, ratBits ((blowupMatrix (squarePad A) X *ᵥ (F.pinv (blowupMatrix (squarePad A) X) *ᵥ w)) j) ≤
        iqsRoundBits (intMatFamilySize A)) ∧
      ∀ j, ratBits ((F.delta (blowupMatrix (squarePad A) X) • w) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ F.rk (blowupMatrix (squarePad A) X) + 1 →
      ∀ u ∈ (pathMapGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) cs
          (wongGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) i)).map
            (F.pre (blowupMatrix (squarePad A) X)) ++ F.kerList (blowupMatrix (squarePad A) X),
      (∀ j, ratBits (u j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      ∀ z j, ratBits ((blowup (squarePad A) d z *ᵥ u) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k ≤ F.rk (blowupMatrix (squarePad A) X),
      ∀ v ∈ wongSpanList F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) k,
      ∀ j, ratBits (v j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ratBits (F.delta (blowupMatrix (squarePad A) X)) ≤ iqsRoundBits (intMatFamilySize A) ∧
    (∀ j i, ratBits (F.pinv (blowupMatrix (squarePad A) X) j i) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ (d' : ℕ) (S : List ℚ) (gens : List (Fin (m + n) × Fin d → ℚ)),
      incrementRank F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) d' S = .certificate gens →
      ∀ v ∈ gens, ∀ j, ratBits (v j) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨-, -, hMs, -, -⟩ := round_params_le F A hI
  obtain ⟨-, hA₀, h𝒜⟩ := isIntLE_round A hI
  have hA₀' := isRowScaledInt_of_isIntLE hA₀
  have h𝒜' : ∀ z, IsRowScaledInt (blowup (squarePad A) d z) (2 ^ iqsEntryExp (intMatFamilySize A)) 1 :=
    fun z => isRowScaledInt_of_isIntLE (h𝒜 z)
  have hM : Fintype.card (Fin (m + n) × Fin d) ≤ (intMatFamilySize A + 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hMs
  have hrk : F.rk (blowupMatrix (squarePad A) X) ≤ Fintype.card (Fin (m + n) × Fin d) :=
    F.size_find_le_card_width _
  obtain ⟨hP1, hP2⟩ := phase_exps_le hM (c := iqsEntryExp (intMatFamilySize A)) le_rfl
  -- the exponents of the lists of the Wong phase
  have hlist : ∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ F.rk (blowupMatrix (squarePad A) X) + 1 →
      (i + cs.length) * wongStepExp (Fintype.card (Fin (m + n) × Fin d)) (Fintype.card (Fin (m + n) × Fin d))
          (iqsEntryExp (intMatFamilySize A)) ≤
        (Fintype.card (Fin (m + n) × Fin d) + 1) * wongStepExp (Fintype.card (Fin (m + n) × Fin d))
          (Fintype.card (Fin (m + n) × Fin d)) (iqsEntryExp (intMatFamilySize A)) ∧
      (i + cs.length) * minorExp (Fintype.card (Fin (m + n) × Fin d)) (iqsEntryExp (intMatFamilySize A)) ≤
        (Fintype.card (Fin (m + n) × Fin d) + 1) *
          minorExp (Fintype.card (Fin (m + n) × Fin d)) (iqsEntryExp (intMatFamilySize A)) := fun i cs hk =>
    ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩
  have hden : (Fintype.card (Fin (m + n) × Fin d) + 1) *
      minorExp (Fintype.card (Fin (m + n) × Fin d)) (iqsEntryExp (intMatFamilySize A)) ≤
      127 * (intMatFamilySize A + 1) ^ 13 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hP2
  refine ⟨fun i cs hk w hw => ?_, fun i cs hk u hu => ?_, fun k hk v hv j => ?_, ?_, fun j i => ?_,
    fun d' S gens h v hv j => ?_⟩
  · have hw' := hasCommonDen_of_mem_pathMapGens_wongGens F _ _ hA₀' h𝒜' cs i hw
    obtain ⟨h1, h2, h3⟩ := hasCommonDen_inRange_le_phase F _ hA₀' hw' (hlist i cs hk).1
    have he := (hlist i cs hk).2.trans hden
    refine ⟨fun j => ratBits_le_iqsRoundBits_of_hasCommonDen
        (hasCommonDen_pathMapGens_le_phase F _ _ hA₀' h𝒜' hk hw) hP1 hP2 j,
      fun j => ratBits_le_iqsRoundBits_of_hasCommonDen h1 hP1 he j,
      fun j => ratBits_le_iqsRoundBits_of_hasCommonDen h2 hP1 he j, fun j => ?_⟩
    obtain ⟨h4, h5⟩ := h3 j
    exact ratBits_le_iqsRoundBits_of_ratHeightLE
      ⟨h4.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)),
        h5.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))⟩ (max_le hP1 he)
  · obtain ⟨h1, h2⟩ := hasCommonDen_preKer_le_phase F _ _ hA₀' h𝒜'
      (fun w hw => hasCommonDen_of_mem_pathMapGens_wongGens F _ _ hA₀' h𝒜' cs i hw) (hlist i cs hk).1
      (hlist i cs hk).2 hu
    exact ⟨fun j => ratBits_le_iqsRoundBits_of_hasCommonDen h1 hP1 hP2 j,
      fun z j => ratBits_le_iqsRoundBits_of_hasCommonDen (h2 z) hP1 hP2 j⟩
  · have h := hasCommonDen_of_mem_wongSpanList F _ _ hA₀' h𝒜' k hv
    refine ratBits_le_iqsRoundBits_of_hasCommonDen h (le_trans (Nat.mul_le_mul_right _ ?_) hP1)
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hP2) j
    omega
  · have h := num_den_delta_le_int F _ hA₀'
    exact ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_of_num_den_le_one h)
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hP2)
  · have h := num_den_pinv_le_int F _ hA₀' j i
    exact ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_of_num_den_le_one h)
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hP2)
  · exact ratBits_le_iqsRoundBits_of_hasCommonDen
      (hasCommonDen_of_incrementRank_eq_certificate F _ _ hA₀' h𝒜' h hv) hP1 hP2 j

/-- **The increment of a round** (stage S3.9b, item 2, on the main loop): for a state `(d, X)` satisfying the round
invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ`, any finder `F`, `r d ≤ rk A₀` and `N ≤ (r + 1) rk A₀` (in a round
`r = ⌊rk A₀ / d⌋` and `N = (r + 1) rk A₀`), the following numbers have bit size at most `iqsRoundBits s`: the entries of
`C' = pathPencil ℬ^{d} cs (r + 1)` and of the pencils `A₀ ⊗ I + c C'`, `c ∈ natScalars N` (every pencil tested by the
search for `λ`); and if the rank increment returns `A''`, the entries of `A''`, the coefficients
`X₁ = roundCoeffs A''`, the vector `M♯ w` formed by `coeffsOf` (`M` the coefficient matrix, `w` the flattened `A''`),
`δ` and the entries of `M♯`. -/
theorem iqsRound_increment_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ F.rk (blowupMatrix (squarePad A) X)) (hN : N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X)) :
    (∀ (cs : List (Fin p × Fin d × Fin d)) x y,
      ratBits (pathPencil (blowup (squarePad A) d) cs (r + 1) x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ natScalars N → ∀ x y,
      ratBits ((blowupMatrix (squarePad A) X ⊗ₖ (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) +
        c • pathPencil (blowup (squarePad A) d) cs (r + 1)) x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ,
      incrementRank F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1) (natScalars N) =
        .increment A'' →
      (∀ x y, ratBits (A'' x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ i j k, ratBits (roundCoeffs F (squarePad A) d r A'' i j k) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ x, ratBits ((F.pinv (blowupCoeffMatrix (squarePad A) (d * (r + 1))) *ᵥ
        (fun ab : (Fin (m + n) × Fin (d * (r + 1))) × (Fin (m + n) × Fin (d * (r + 1))) =>
          Matrix.reindex (blowupAssoc (Fin (m + n)) d (r + 1)) (blowupAssoc (Fin (m + n)) d (r + 1)) A''
            ab.1 ab.2)) x) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      ratBits (F.delta (blowupCoeffMatrix (squarePad A) (d * (r + 1)))) ≤ iqsRoundBits (intMatFamilySize A) ∧
      ∀ x y, ratBits (F.pinv (blowupCoeffMatrix (squarePad A) (d * (r + 1))) x y) ≤
        iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨hd, hdn, hMs, hrk, hpd⟩ := round_params_le F A hI
  obtain ⟨hB, hA₀, h𝒜⟩ := isIntLE_round A hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  -- the parameters
  have hN3 : N ≤ (s + 1) ^ 3 := by
    calc N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X) := hN
      _ ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) (hrk.trans hMs)
      _ = (s + 1) ^ 3 := by ring
  have h3 : (s + 1) ^ 3 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h1 : s + 1 ≤ (s + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
  have hsize : Nat.size ((N + 2) * 2 ^ iqsEntryExp s) ≤ (s + 1) ^ 3 + 4 * (s + 1) + 3 := by
    have e1 := Nat.size_mul_le (N + 2) (2 ^ iqsEntryExp s)
    have e2 := Nat.size_le_self (N + 2)
    have e3 : iqsEntryExp s = 4 * (s + 1) := rfl
    rw [Nat.size_pow] at e1
    omega
  have hsize' : Nat.size ((N + 2) * 2 ^ iqsEntryExp s) ≤ 127 * (s + 1) ^ 13 := by linarith
  refine ⟨fun cs x y => ?_, fun cs c hc x y => ?_, fun A'' h => ?_⟩
  · refine ratBits_le_iqsRoundBits_of_isIntLE ((isIntLE_pathPencil h𝒜 cs (r + 1) x y).mono ?_) hsize'
    exact Nat.le_mul_of_pos_left _ (by omega)
  · exact ratBits_le_iqsRoundBits_of_isIntLE (isIntLE_pencil hA₀ h𝒜 cs (r + 1) hc x y) hsize'
  -- the increment and its coefficients
  have hD : d * (r + 1) ≤ (s + 1) ^ 2 := by
    calc d * (r + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (s + 1) ^ 2 := (pow_two _).symm
  have hrows : (m + n) * (d * (r + 1)) ≤ (s + 1) ^ 3 := by
    calc (m + n) * (d * (r + 1)) ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) hD
      _ = (s + 1) ^ 3 := by ring
  have hcols : p * (d * (r + 1) * (d * (r + 1))) ≤ (s + 1) ^ 5 := by
    calc p * (d * (r + 1) * (d * (r + 1))) ≤ (s + 1) * ((s + 1) ^ 2 * (s + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hD hD)
      _ = (s + 1) ^ 5 := by ring
  have hmu : minorExp (p * (d * (r + 1) * (d * (r + 1)))) (iqsEntryExp s) ≤ 8 * (s + 1) ^ 10 := by
    have := minorExp_le_poly hS (by norm_num) hcols (c := iqsEntryExp s) le_rfl
    norm_num at this
    exact this
  have h6 : (m + n) * (d * (r + 1)) * ((m + n) * (d * (r + 1))) ≤ (s + 1) ^ 6 := by
    calc (m + n) * (d * (r + 1)) * ((m + n) * (d * (r + 1))) ≤ (s + 1) ^ 3 * (s + 1) ^ 3 :=
          Nat.mul_le_mul hrows hrows
      _ = (s + 1) ^ 6 := by ring
  have h10 : (s + 1) ^ 10 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h6' : (s + 1) ^ 6 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have hN2 : Nat.size (N + 2) ≤ (s + 1) ^ 3 + 2 := (Nat.size_le_self _).trans (by omega)
  have hnum : Nat.size (N + 2) + iqsEntryExp s + ((m + n) * (d * (r + 1)) * ((m + n) * (d * (r + 1))) +
      minorExp (p * (d * (r + 1) * (d * (r + 1)))) (iqsEntryExp s)) ≤ 127 * (s + 1) ^ 13 := by
    unfold iqsEntryExp at hmu ⊢
    linarith
  have hden : minorExp (p * (d * (r + 1) * (d * (r + 1)))) (iqsEntryExp s) ≤ 127 * (s + 1) ^ 13 := by linarith
  have hX₁ := hasCommonDen_roundCoeffs_of_increment F (squarePad A) hB hA₀ h
  -- the coefficient matrix and the target of `coeffsOf`
  have hM' : IsRowScaledInt (blowupCoeffMatrix (squarePad A) (d * (r + 1))) (2 ^ iqsEntryExp s) 1 :=
    isRowScaledInt_blowupCoeffMatrix hB _
  have hw : HasCommonDen (fun ab : (Fin (m + n) × Fin (d * (r + 1))) × (Fin (m + n) × Fin (d * (r + 1))) =>
      Matrix.reindex (blowupAssoc (Fin (m + n)) d (r + 1)) (blowupAssoc (Fin (m + n)) d (r + 1)) A'' ab.1 ab.2)
      (2 ^ (Nat.size (N + 2) + iqsEntryExp s)) (2 ^ 0) := by
    rw [pow_zero]
    refine hasCommonDen_of_isIntLE fun ab => ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    refine (isIntLE_of_incrementRank_eq_increment F hA₀ (isIntLE_blowup hB d) h _ _).mono ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_size_self (N + 2)).le
  have hcard : Fintype.card ((Fin (m + n) × Fin (d * (r + 1))) × (Fin (m + n) × Fin (d * (r + 1)))) =
      (m + n) * (d * (r + 1)) * ((m + n) * (d * (r + 1))) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have hcard' : Fintype.card (Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1))) =
      p * (d * (r + 1) * (d * (r + 1))) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  refine ⟨fun x y => ratBits_le_iqsRoundBits_of_isIntLE
      (isIntLE_of_incrementRank_eq_increment F hA₀ (isIntLE_blowup hB d) h x y) hsize',
    fun i j k => ratBits_le_iqsRoundBits_of_hasCommonDen hX₁ hnum hden (i, j, k), fun x => ?_, ?_, fun x y => ?_⟩
  · have h2 := hasCommonDen_pinv_mulVec_pow F _ hM' hw
    rw [hcard, hcard'] at h2
    exact ratBits_le_iqsRoundBits_of_hasCommonDen h2 (by unfold iqsEntryExp at hmu ⊢; linarith) (Nat.zero_le _) x
  · have h2 := num_den_delta_le_int F _ hM'
    rw [hcard'] at h2
    exact ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_of_num_den_le_one h2) hden
  · have h2 := num_den_pinv_le_int F _ hM' x y
    rw [hcard'] at h2
    exact ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_of_num_den_le_one h2) hden

/-- **The Bareiss finder in a round** (stage S3.9b, items 1–2, on the main loop): for a state `(d, X)` satisfying the
round invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ`, any finder `F` (the Wong lists are those computed with `F`; with
`F = MaxMinorFinder.bareiss` these are exactly the matrices on which the round runs the Bareiss finder before the
regularity lemma), `r d ≤ rk A₀` and `N ≤ (r + 1) rk A₀`: every number stored by the Bareiss finder on `A₀`, on
`colMatrix (wongSpanList k)` for `k ≤ rk A₀` (the basis selections of the Wong sequence), on `C'`, on the pencils
`A₀ ⊗ I + c C'`, `c ∈ natScalars N`, and on the coefficient matrix of `coeffsOf` in `ℬ^{d(r+1)}` has bit length at most
`iqsRoundBits s`. -/
theorem iqsRound_bareiss_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ F.rk (blowupMatrix (squarePad A) X)) (hN : N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X)) :
    BareissBitsLE (blowupMatrix (squarePad A) X) (iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k ≤ F.rk (blowupMatrix (squarePad A) X),
      BareissBitsLE (MaxMinorFinder.colMatrix (wongSpanList F (blowupMatrix (squarePad A) X)
        (blowup (squarePad A) d) k)) (iqsRoundBits (intMatFamilySize A))) ∧
    (∀ cs : List (Fin p × Fin d × Fin d),
      BareissBitsLE (pathPencil (blowup (squarePad A) d) cs (r + 1)) (iqsRoundBits (intMatFamilySize A))) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ natScalars N →
      BareissBitsLE (blowupMatrix (squarePad A) X ⊗ₖ (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) +
        c • pathPencil (blowup (squarePad A) d) cs (r + 1)) (iqsRoundBits (intMatFamilySize A))) ∧
    BareissBitsLE (blowupCoeffMatrix (squarePad A) (d * (r + 1))) (iqsRoundBits (intMatFamilySize A)) := by
  obtain ⟨hd, hdn, hMs, hrk, hpd⟩ := round_params_le F A hI
  obtain ⟨hB, hA₀, h𝒜⟩ := isIntLE_round A hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hcard : Fintype.card (Fin (m + n) × Fin d) = (m + n) * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hecard : FinEnum.card (Fin (m + n) × Fin d) = (m + n) * d := by
    rw [FinEnum.card_eq_fintypeCard, hcard]
  have h2s : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_right hS (by norm_num)
  have h1s : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hMd : (m + n) * d * (r + 1) ≤ (s + 1) ^ 3 := by
    calc (m + n) * d * (r + 1) ≤ (s + 1) ^ 2 * (s + 1) := Nat.mul_le_mul hMs (by omega)
      _ = (s + 1) ^ 3 := by ring
  have hN3 : N ≤ (s + 1) ^ 3 := by
    calc N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X) := hN
      _ ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) (hrk.trans hMs)
      _ = (s + 1) ^ 3 := by ring
  have hsizeN : Nat.size ((N + 2) * 2 ^ iqsEntryExp s) ≤ 8 * (s + 1) ^ 3 := by
    have e1 := Nat.size_mul_le (N + 2) (2 ^ iqsEntryExp s)
    have e2 := Nat.size_le_self (N + 2)
    have e3 : iqsEntryExp s = 4 * (s + 1) := rfl
    rw [Nat.size_pow] at e1
    linarith
  have hsize0 : Nat.size (2 ^ iqsEntryExp s) ≤ 8 * (s + 1) ^ 3 := by
    rw [Nat.size_pow]
    unfold iqsEntryExp
    linarith
  -- the square matrices of size at most `(s + 1)³` with entries of bit length at most `8 (s + 1)³`
  have hcube : ∀ {k : ℕ} {b : ℕ}, k ≤ (s + 1) ^ 3 → b ≤ 8 * (s + 1) ^ 3 →
      bareissBits k k b ≤ iqsRoundBits s := fun hk hb =>
    (bareissBits_le ((min_le_left _ _).trans hk) hk hb).trans (iqs_poly_cube_le hS)
  refine ⟨?_, fun k hk => ?_, fun cs => ?_, fun cs c hc => ?_, ?_⟩
  · refine (bareissBitsLE_A₀ hA₀).mono (hcube ?_ hsize0)
    rw [hcard]
    exact hMs.trans h2s
  · refine (bareissBitsLE_colMatrix_wongSpanList F _ _ (isRowScaledInt_of_isIntLE hA₀)
      (fun z => isRowScaledInt_of_isIntLE (h𝒜 z)) k).mono ?_
    have hecard' : FinEnum.card (Fin p × Fin d × Fin d) = p * (d * d) := by
      rw [FinEnum.card_eq_fintypeCard]
      simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hecard, hecard', hcard]
    have hW := wongStepExp_le_poly hS (hcard ▸ hMs : Fintype.card (Fin (m + n) × Fin d) ≤ (s + 1) ^ 2)
      (c := iqsEntryExp s) le_rfl
    rw [hcard] at hW
    have hk' : k + 1 ≤ (s + 1) ^ 2 + 1 := by
      have : F.rk (blowupMatrix (squarePad A) X) ≤ (s + 1) ^ 2 := hrk.trans hMs
      omega
    have hb : (k + 1) * wongStepExp ((m + n) * d) ((m + n) * d) (iqsEntryExp s) ≤ 36 * (s + 1) ^ 6 := by
      have h1 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ hS
      calc (k + 1) * wongStepExp ((m + n) * d) ((m + n) * d) (iqsEntryExp s)
          ≤ (2 * (s + 1) ^ 2) * (18 * (s + 1) ^ 4) := Nat.mul_le_mul (by omega) hW
        _ = 36 * (s + 1) ^ 6 := by ring
    have hl : p * (d * d) * ((m + n) * d + (m + n) * d) ≤ 2 * (s + 1) ^ 5 := by
      calc p * (d * d) * ((m + n) * d + (m + n) * d) ≤ (s + 1) ^ 3 * ((s + 1) ^ 2 + (s + 1) ^ 2) :=
            Nat.mul_le_mul hpd (Nat.add_le_add hMs hMs)
        _ = 2 * (s + 1) ^ 5 := by ring
    exact (bareissBits_le ((min_le_left _ _).trans hMs) hl hb).trans (iqs_poly_colMatrix_le hS)
  · refine (bareissBitsLE_pathPencil h𝒜 cs (r + 1)).mono (hcube ?_ hsize0)
    rw [hcard]
    exact hMd
  · refine (bareissBitsLE_pencil hA₀ h𝒜 cs (r + 1) hc).mono (hcube ?_ hsizeN)
    rw [hcard]
    exact hMd
  · refine (bareissBitsLE_blowupCoeffMatrix hB (d * (r + 1))).mono ?_
    have hD : d * (r + 1) ≤ (s + 1) ^ 2 := by
      calc d * (r + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (s + 1) ^ 2 := (pow_two _).symm
    have hcols : p * (d * (r + 1) * (d * (r + 1))) ≤ (s + 1) ^ 5 := by
      calc p * (d * (r + 1) * (d * (r + 1))) ≤ (s + 1) * ((s + 1) ^ 2 * (s + 1) ^ 2) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul hD hD)
        _ = (s + 1) ^ 5 := by ring
    have hb : Nat.size (2 ^ iqsEntryExp s) ≤ 5 * (s + 1) := by
      rw [Nat.size_pow]
      unfold iqsEntryExp
      omega
    exact (bareissBits_le (min_le_right _ _ |>.trans hcols) hcols hb).trans (iqs_poly_coeff_le hS)

end RoundBits

/-! ### The steps of a round after the increment, under the size hypothesis -/

section Finish

/-- The output `(D', X')` of the blow-up reduction of a round on the window space `⟨Bᵢ[I, J]⟩`, started from the output
of the regularity lemma on `X₁` in `ℬ^{D}`: the input of the coefficient reduction (`roundFinish_eq_of_window`). -/
def iqsRoundReduced (RU : RoundUpOpt ℚ) {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (D r : ℕ)
    (X₁ : Fin p → Matrix (Fin D) (Fin D) ℚ) (I J : Fin (r + 1) → Fin n) :
    Σ D', (Fin p → Matrix (Fin D') (Fin D') ℚ) :=
  reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1

/-- **The rank after the increment**: if the rank increment on `A₀ = Σᵢ Bᵢ ⊗ Xᵢ` with `d' = r + 1` and `r d ≤ rk A₀`
returns `A''`, its coefficients `X₁ = roundCoeffs A''` in `ℬ^{d(r+1)}` satisfy `rk (Σᵢ Bᵢ ⊗ X₁ᵢ) > r d (r + 1)`: the
precondition of the regularity lemma in `roundFinish`. -/
theorem rank_roundCoeffs_gt {K : Type} [Field K] [DecidableEq K] (F : MaxMinorFinder K) {p n : ℕ}
    (B : Fin p → Matrix (Fin n) (Fin n) K) {d r : ℕ} {S : List K} {X : Fin p → Matrix (Fin d) (Fin d) K}
    (hr : r * d ≤ F.rk (blowupMatrix B X))
    {A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) K}
    (hA : incrementRank F (blowupMatrix B X) (blowup B d) (r + 1) S = .increment A'') :
    r * (d * (r + 1)) < (blowupMatrix B (roundCoeffs F B d r A'')).rank := by
  have hrk0 := F.rk_eq (blowupMatrix B X)
  obtain ⟨hmem, hrk⟩ := incrementRank_increment F _ _ (blowupMatrix_mem_span B X) hA
  have hmem' := (mem_span_blowup_blowup_iff B d (r + 1) A'').1 hmem
  have hX₁ := blowupMatrix_coeffsOf F B (d * (r + 1)) hmem'
  rw [roundCoeffs, hX₁, Matrix.rank_reindex]
  rw [← hrk0] at hrk
  calc r * (d * (r + 1)) = (r + 1) * (r * d) := by ring
    _ ≤ (r + 1) * F.rk (blowupMatrix B X) := Nat.mul_le_mul_left _ hr
    _ < A''.rank := hrk

/-- **Steps 3–5 of a round under the size hypothesis** (stage S3.9b, item 3): for a family `B` whose entries are
integers at most `β`, `0 < D`, `r D < rk (Σᵢ Bᵢ ⊗ X₁ᵢ)` and the window `(I, J)` returned by the regularity lemma, under
`RoundUpSizeBound RU g` with `g n D (r + 1) ≤ G` and `g (r + 1) D₀ (r + 1) ≤ G` for `D₀ < D`: `roundFinish` is the
coefficient reduction of `(D', X') = iqsRoundReduced`; the coefficients returned by `RU.run` and the coefficients `X'`
are natural numbers at most `G`; `0 < D' ≤ r + 2`; and every matrix tested by the coefficient reduction is an integer
matrix with entries at most `p β max((r + 1)(r + 2), G)`. -/
theorem roundFinish_bounds (F : MaxMinorFinder ℚ) {RU : RoundUpOpt ℚ} {g : ℕ → ℕ → ℕ → ℕ}
    (hRU : RoundUpSizeBound RU g) {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) {β : ℕ}
    (hB : ∀ i a a', IsIntLE β (B i a a')) {D : ℕ} (hD : 0 < D) (r : ℕ) (X₁ : Fin p → Matrix (Fin D) (Fin D) ℚ)
    (h : r * D < (blowupMatrix B X₁).rank) {I J : Fin (r + 1) → Fin n}
    (hIJ : (RU.run B D (r + 1) X₁).2 = some (I, J)) {G : ℕ} (hG₁ : g n D (r + 1) ≤ G)
    (hG₂ : ∀ D₀, D₀ < D → g (r + 1) D₀ (r + 1) ≤ G) :
    roundFinish F RU B r X₁ = ⟨(iqsRoundReduced RU B D r X₁ I J).1,
      reduceCoeffs F B ((r + 1) * (iqsRoundReduced RU B D r X₁ I J).1) (iqsRoundReduced RU B D r X₁ I J).2⟩ ∧
    (∀ i j l, ∃ t : ℕ, t ≤ G ∧ (RU.run B D (r + 1) X₁).1 i j l = t) ∧
    (∀ i j l, ∃ t : ℕ, t ≤ G ∧ (iqsRoundReduced RU B D r X₁ I J).2 i j l = t) ∧
    0 < (iqsRoundReduced RU B D r X₁ I J).1 ∧ (iqsRoundReduced RU B D r X₁ I J).1 ≤ r + 2 ∧
    ∀ c ∈ reduceCoeffsTrace F B ((r + 1) * (iqsRoundReduced RU B D r X₁ I J).1) (iqsRoundReduced RU B D r X₁ I J).2,
      ∀ x y, IsIntLE (p * (β * max ((r + 1) * (r + 2)) G)) (blowupMatrix B (unflatCoeffs c) x y) := by
  have hpre : (r + 1 - 1) * D < (blowupMatrix B X₁).rank := by simpa using h
  obtain ⟨I', J', hIJ', hw⟩ := RU.rank_window B D (r + 1) X₁ hpre
  rw [hIJ] at hIJ'
  obtain ⟨rfl, rfl⟩ : I = I' ∧ J = J' := by simpa using hIJ'
  obtain ⟨h1, -, -, h4⟩ := reduceBlowup_spec RU (Nat.succ_pos r) (fun i => (B i).submatrix I J) D D _ hD hw
  have hD' : (iqsRoundReduced RU B D r X₁ I J).1 ≤ r + 2 := h4 le_rfl
  have hX' := roundFinish_reduceBlowup_isNat_le hRU B hD r X₁ h hIJ hG₁ hG₂
  refine ⟨roundFinish_eq_of_window F RU B r X₁ hIJ, fun i j l => ?_, hX', h1, hD', fun c hc x y => ?_⟩
  · obtain ⟨t, ht, he⟩ := hRU B D (r + 1) X₁ hpre i j l
    exact ⟨t, ht.trans hG₁, he⟩
  · refine (isIntLE_blowupMatrix_of_mem_reduceCoeffsTrace (β := β) (ξ := G) hB (fun i j k => ?_) hc x y).mono ?_
    · obtain ⟨t, ht, he⟩ := hX' i j k
      have he' : (iqsRoundReduced RU B D r X₁ I J).2 i j k = t := he
      rw [he']
      exact isIntLE_natCast ht
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (max_le_max (Nat.mul_le_mul_left _ hD') le_rfl))

/-- **One step of the blow-up reduction under the size hypothesis**: on the `k × k` window space `W`, from a nonsingular
`Σᵢ Wᵢ ⊗ Xᵢ` in `W^{D₀ + 1}` (rank `k (D₀ + 1)`) with `k + 1 < D₀ + 1`, `reduceBlowup` continues with the state
`(D₀, X')`, `X' = (RU.run W D₀ k X|).1` (`X|` the restriction to `W^{D₀}`), which is again nonsingular and has
coefficients natural numbers at most `g k D₀ k`. By induction, every state visited by the blow-up reduction of a round
has coefficients at most `G` (`roundFinish_bounds` bounds the last one); for `k + 1 ≥ D₀ + 1` the reduction stops. -/
theorem reduceBlowup_step_bounds {K : Type} [Field K] {RU : RoundUpOpt K} {g : ℕ → ℕ → ℕ → ℕ}
    (hRU : RoundUpSizeBound RU g) {p k : ℕ} (hk : 0 < k) (W : Fin p → Matrix (Fin k) (Fin k) K) (fuel D₀ : ℕ)
    (X : Fin p → Matrix (Fin (D₀ + 1)) (Fin (D₀ + 1)) K) (hX : (blowupMatrix W X).rank = k * (D₀ + 1))
    (hlt : k + 1 < D₀ + 1) :
    reduceBlowup RU W (fuel + 1) (D₀ + 1) X =
        reduceBlowup RU W fuel D₀ (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1 ∧
      (blowupMatrix W (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1).rank = k * D₀ ∧
      ∀ i j l, ∃ t : ℕ, t ≤ g k D₀ k ∧
        (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1 i j l = t := by
  have heq : reduceBlowup RU W (fuel + 1) (D₀ + 1) X =
      reduceBlowup RU W fuel D₀ (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1 := by
    rw [reduceBlowup]
    exact ite_eq_left hlt
  have hrest : (k - 1) * D₀ < (blowupMatrix W fun i => (X i).submatrix Fin.castSucc Fin.castSucc).rank := by
    have h1 := rank_le_rank_restrict_add (blowupMatrix W X)
    rw [blowupMatrix_submatrix, show (fun i => (W i).submatrix id id) = W from
      funext fun i => Matrix.submatrix_id_id (W i)] at h1
    simp only [Fintype.card_fin, hX] at h1
    rw [Nat.sub_one_mul]
    have : k * (D₀ + 1) = k * D₀ + k := by ring
    have hkD : D₀ ≤ k * D₀ := Nat.le_mul_of_pos_left D₀ hk
    omega
  have hres := RU.le_rank W D₀ k _ hrest
  have hup := Matrix.rank_le_card_height
    (blowupMatrix W (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hup
  exact ⟨heq, le_antisymm hup hres, hRU W D₀ k _ hrest⟩

variable {p m n : ℕ}

/-- **The explicit polynomial `64 (s + 1)⁶ (size G + 1)`**: the bit size of every number of the steps of a round after
the increment, on `squarePad A`, when the regularity lemma returns coefficients at most `G`. -/
def iqsFinishBits (s G : ℕ) : ℕ := 64 * (s + 1) ^ 6 * (Nat.size G + 1)

/-- **The steps of a round after the increment, on `squarePad A`** (stage S3.9b, item 3): for a state `(d, X)`
satisfying the round invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ`, `r d ≤ rk A₀`, the increment `A''` returned by the rank
increment and the window `(I, J)` returned by the regularity lemma on `X₁ = roundCoeffs A''` in `ℬ^{d(r+1)}`, under
`RoundUpSizeBound RU g` and `g k D r' ≤ G` for `k, r' ≤ m + n + 1`, `D ≤ (m + n + 1)²`: the coefficients returned by
`RU.run`, the coefficients `X'` returned by the blow-up reduction (`iqsRoundReduced`), the entries of every matrix tested
by the coefficient reduction, and every number stored by the Bareiss finder on these matrices have bit size at most
`iqsFinishBits s G = 64 (s + 1)⁶ (size G + 1)`, `s = intMatFamilySize A`. (The output of the round is the result of the
coefficient reduction: its coefficients are natural numbers at most `(m + n + 1)(m + n + 2)`, part 1's
`mainRound_next_isNat_le`.) -/
theorem iqsRoundFinish_bits (F : MaxMinorFinder ℚ) {RU : RoundUpOpt ℚ} {g : ℕ → ℕ → ℕ → ℕ}
    (hRU : RoundUpSizeBound RU g) {G : ℕ}
    (hG : ∀ k D r', k ≤ m + n + 1 → D ≤ (m + n + 1) ^ 2 → r' ≤ m + n + 1 → g k D r' ≤ G)
    (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) {r N : ℕ} (hr : r * d ≤ F.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1) (natScalars N) =
      .increment A'')
    {I J : Fin (r + 1) → Fin (m + n)}
    (hIJ : (RU.run (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A'')).2 = some (I, J)) :
    (∀ i j l, ratBits ((RU.run (squarePad A) (d * (r + 1)) (r + 1) (roundCoeffs F (squarePad A) d r A'')).1 i j l) ≤
      iqsFinishBits (intMatFamilySize A) G) ∧
    (∀ i j l, ratBits ((iqsRoundReduced RU (squarePad A) (d * (r + 1)) r (roundCoeffs F (squarePad A) d r A'') I J).2
      i j l) ≤ iqsFinishBits (intMatFamilySize A) G) ∧
    ∀ c ∈ reduceCoeffsTrace F (squarePad A)
        ((r + 1) * (iqsRoundReduced RU (squarePad A) (d * (r + 1)) r (roundCoeffs F (squarePad A) d r A'') I J).1)
        (iqsRoundReduced RU (squarePad A) (d * (r + 1)) r (roundCoeffs F (squarePad A) d r A'') I J).2,
      (∀ x y, ratBits (blowupMatrix (squarePad A) (unflatCoeffs c) x y) ≤ iqsFinishBits (intMatFamilySize A) G) ∧
      BareissBitsLE (blowupMatrix (squarePad A) (unflatCoeffs c)) (iqsFinishBits (intMatFamilySize A) G) := by
  obtain ⟨hd, hdn, hMs, hrk, -⟩ := round_params_le F A hI
  have hs := add_le_intMatFamilySize A
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hD : 0 < d * (r + 1) := Nat.mul_pos hd (Nat.succ_pos r)
  have hDle : d * (r + 1) ≤ (m + n + 1) ^ 2 := by
    calc d * (r + 1) ≤ (m + n + 1) * (m + n + 1) := Nat.mul_le_mul hdn (by omega)
      _ = (m + n + 1) ^ 2 := (pow_two _).symm
  obtain ⟨-, hrun, hX', -, hD', htest⟩ := roundFinish_bounds F hRU (squarePad A)
    (isIntLE_squarePad_of_intMatFamilySize A) hD r _ (rank_roundCoeffs_gt F (squarePad A) hr hA) hIJ
    (hG _ _ _ (by omega) hDle (by omega)) (fun D₀ hD₀ => hG _ _ _ (by omega) (by omega) (by omega))
  set s := intMatFamilySize A with hsdef
  have hS6 : 1 ≤ (s + 1) ^ 6 := Nat.one_le_pow _ _ (Nat.succ_pos s)
  -- natural numbers at most `G`
  have hnat : ∀ {x : ℚ}, (∃ t : ℕ, t ≤ G ∧ x = t) → ratBits x ≤ iqsFinishBits s G := by
    rintro x ⟨t, ht, rfl⟩
    have h1 := ratBits_le_of_ratHeightLE (isIntLE_natCast ht).ratHeightLE
    calc ratBits (t : ℚ) ≤ 2 * Nat.size G + 2 := h1
      _ = 2 * (Nat.size G + 1) := by ring
      _ ≤ 64 * (s + 1) ^ 6 * (Nat.size G + 1) := Nat.mul_le_mul_right _ (by linarith)
  -- the entries of the tested matrices
  have hsz : Nat.size (p * (2 ^ s * max ((r + 1) * (r + 2)) G)) ≤ 4 * (s + 1) ^ 2 + Nat.size G := by
    have e1 := Nat.size_mul_le p (2 ^ s * max ((r + 1) * (r + 2)) G)
    have e2 := Nat.size_mul_le (2 ^ s) (max ((r + 1) * (r + 2)) G)
    have e3 := size_max_le ((r + 1) * (r + 2)) G
    have e4 := Nat.size_le_self p
    have e5 := Nat.size_le_self ((r + 1) * (r + 2))
    have e6 : (r + 1) * (r + 2) ≤ (s + 1) * (s + 2) := Nat.mul_le_mul (by omega) (by omega)
    have e7 : (s + 1) * (s + 2) + 2 * s + 1 ≤ 4 * (s + 1) ^ 2 := by nlinarith
    rw [Nat.size_pow] at e2
    omega
  have hT : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos s)
  have hfin : 64 * ((s + 1) ^ 2) ^ 3 * (Nat.size G + 1) = iqsFinishBits s G := by
    unfold iqsFinishBits
    ring
  refine ⟨fun i j l => hnat (hrun i j l), fun i j l => hnat (hX' i j l), fun c hc => ⟨fun x y => ?_, ?_⟩⟩
  · have h1 := ratBits_le_of_ratHeightLE (htest c hc x y).ratHeightLE
    have h2 : 1 ≤ (s + 1) ^ 2 * Nat.size G + 1 := by omega
    calc ratBits (blowupMatrix (squarePad A) (unflatCoeffs c) x y)
        ≤ 2 * (4 * (s + 1) ^ 2 + Nat.size G) + 2 := h1.trans (by omega)
      _ ≤ 64 * ((s + 1) ^ 2) ^ 3 * (Nat.size G + 1) := by
          have h3 : (s + 1) ^ 2 ≤ ((s + 1) ^ 2) ^ 3 := Nat.le_self_pow (by norm_num) _
          have h4 : 1 ≤ ((s + 1) ^ 2) ^ 3 := Nat.one_le_pow _ _ hT
          have h5 : Nat.size G ≤ ((s + 1) ^ 2) ^ 3 * Nat.size G := Nat.le_mul_of_pos_left _ h4
          nlinarith
      _ = iqsFinishBits s G := hfin
  · have hrows : FinEnum.card (Fin (m + n) ×
        Fin (iqsRoundReduced RU (squarePad A) (d * (r + 1)) r (roundCoeffs F (squarePad A) d r A'') I J).1) ≤
        2 * (s + 1) ^ 2 := by
      rw [finEnum_card_prod_fin, Fintype.card_fin]
      calc (m + n) * (iqsRoundReduced RU (squarePad A) (d * (r + 1)) r (roundCoeffs F (squarePad A) d r A'') I J).1
          ≤ s * (s + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2 * (s + 1) ^ 2 := by nlinarith
    refine (bareissBitsLE_of_isIntLE _ (htest c hc)).mono ?_
    rw [← hfin]
    exact (bareissBits_le ((min_le_left _ _).trans hrows) hrows hsz).trans (iqs_poly_finish_le hT)

/-- **The states of the main loop** (stage S3.9b, item 3): every state reached from the start `⟨1, 0⟩` of
`ncCertificate` on `squarePad A` after `k` rounds that returned a next state satisfies the round invariant, so the
theorems of this file apply to the round run on it; moreover its blow-up size is at most `m + n + 1` and its
coefficients have bit size at most `iqsRoundBits s` (they are natural numbers at most `(m + n + 1)(m + n + 2)`). -/
theorem iqsMainLoop_state_bits (F : MaxMinorFinder ℚ) (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ)
    {k : ℕ} {st : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)} (h : mainLoopState F RU (squarePad A) k 1 0 = some st) :
    MainLoopInv (squarePad A) st.1 st.2 ∧ st.1 ≤ m + n + 1 ∧
      ∀ i j l, ratBits (st.2 i j l) ≤ iqsRoundBits (intMatFamilySize A) := by
  have hI := mainLoopInv_of_mainLoopState F RU (squarePad A) k 1 0 st (mainLoopInv_init _) h
  have hs := add_le_intMatFamilySize A
  refine ⟨hI, (pos_and_le_of_mainLoopInv hI).2, fun i j l => ?_⟩
  obtain ⟨t, ht, he⟩ := hI.2.2 i j l
  rw [he]
  refine ratBits_le_iqsRoundBits_of_isIntLE (isIntLE_natCast ht) ?_
  have hS : 1 ≤ intMatFamilySize A + 1 := Nat.succ_pos _
  have h1 : (m + n + 1) * (m + n + 2) ≤ (intMatFamilySize A + 1) * (intMatFamilySize A + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (intMatFamilySize A + 1) ^ 2 ≤ (intMatFamilySize A + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h3 : (intMatFamilySize A + 1) * (intMatFamilySize A + 2) ≤ 2 * (intMatFamilySize A + 1) ^ 2 := by nlinarith
  exact (Nat.size_le_self _).trans (by linarith)

/-- **The output of `ncCertificate`** on `squarePad A` is a state of the main loop: it satisfies the round invariant,
its blow-up size is at most `m + n + 1` and its coefficients have bit size at most `iqsRoundBits s`. -/
theorem iqsNcCertificate_bits (F : MaxMinorFinder ℚ) (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ)
    {st : Σ d, (Fin p → Matrix (Fin d) (Fin d) ℚ)} (h : ncCertificate F RU (squarePad A) = some st) :
    MainLoopInv (squarePad A) st.1 st.2 ∧ st.1 ≤ m + n + 1 ∧
      ∀ i j l, ratBits (st.2 i j l) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨k, -, hk, -⟩ := exists_mainLoopState_of_mainLoop_eq_some F RU (squarePad A) (m + n + 1) 1 0 st h
  exact iqsMainLoop_state_bits F RU A hk

end Finish

/-! ### The concrete regularity lemma -/

section Concrete

variable {p m n : ℕ}

/-- **The concrete regularity lemma satisfies the size hypothesis** with `g n d r = r d`: the coefficients returned by
`iqsRegularize` ([IQS18] Lemma 4.1, `iqsRoundUpOpt F`) are natural numbers at most `r d` (`iqsRegularize_entry`), even
without the rank precondition. -/
theorem roundUpSizeBound_iqsRoundUpOpt (F : MaxMinorFinder ℚ) :
    RoundUpSizeBound (iqsRoundUpOpt F) (fun _ d r => r * d) :=
  fun B d r X _ i j k => iqsRegularize_entry F B d r X i j k

/-- With `g n d r = r d`, `G = (s + 1)³` bounds `g k D r'` on `k, r' ≤ m + n + 1`, `D ≤ (m + n + 1)²`. -/
theorem iqs_g_le (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    ∀ k D r', k ≤ m + n + 1 → D ≤ (m + n + 1) ^ 2 → r' ≤ m + n + 1 →
      (fun _ d r => r * d : ℕ → ℕ → ℕ → ℕ) k D r' ≤ (intMatFamilySize A + 1) ^ 3 := by
  intro k D r' _ hD hr'
  have hs := add_le_intMatFamilySize A
  show r' * D ≤ (intMatFamilySize A + 1) ^ 3
  calc r' * D ≤ (intMatFamilySize A + 1) * (intMatFamilySize A + 1) ^ 2 :=
        Nat.mul_le_mul (by omega) (hD.trans (Nat.pow_le_pow_left (by omega) 2))
    _ = (intMatFamilySize A + 1) ^ 3 := by ring

/-- For `G = (s + 1)³`: `iqsFinishBits s G ≤ iqsRoundBits s`. -/
theorem iqsFinishBits_cube_le (s : ℕ) : iqsFinishBits s ((s + 1) ^ 3) ≤ iqsRoundBits s := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h1 := Nat.size_le_self ((s + 1) ^ 3)
  have h9 : (s + 1) ^ 9 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h6 : (s + 1) ^ 6 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h0 : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ hS
  unfold iqsFinishBits iqsRoundBits
  calc 64 * (s + 1) ^ 6 * (Nat.size ((s + 1) ^ 3) + 1) ≤ 64 * (s + 1) ^ 6 * ((s + 1) ^ 3 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 64 * (s + 1) ^ 9 + 64 * (s + 1) ^ 6 := by ring
    _ ≤ 256 * (s + 1) ^ 13 := by linarith

/-- **The steps of a round after the increment, with the concrete regularity lemma** (stage S3.9b, item 3): with
`F = MaxMinorFinder.bareiss` and `RU = iqsRoundUpOpt MaxMinorFinder.bareiss` ([IQS18] Lemma 4.1 over `ℚ`), every number
of `iqsRoundFinish_bits` has bit size at most `iqsRoundBits s = 256 (s + 1)¹³`. Together with `iqsRound_wong_bits`,
`iqsRound_increment_bits`, `iqsRound_bareiss_bits` (with `r = ⌊rk A₀ / d⌋` and `N = (r + 1) rk A₀`, the values used by
`mainRound`) and `iqsMainLoop_state_bits`, this bounds by `256 (s + 1)¹³` every number stored in every round of
`ncCertificate MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A)` outside `iqsRegularize`. -/
theorem iqsRoundFinish_bits_iqs (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1)
      (natScalars N) = .increment A'')
    {I J : Fin (r + 1) → Fin (m + n)}
    (hIJ : ((iqsRoundUpOpt MaxMinorFinder.bareiss).run (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).2 = some (I, J)) :
    (∀ i j l, ratBits (((iqsRoundUpOpt MaxMinorFinder.bareiss).run (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).1 i j l) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ i j l, ratBits ((iqsRoundReduced (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A) (d * (r + 1)) r
      (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'') I J).2 i j l) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ c ∈ reduceCoeffsTrace MaxMinorFinder.bareiss (squarePad A)
        ((r + 1) * (iqsRoundReduced (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A) (d * (r + 1)) r
          (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'') I J).1)
        (iqsRoundReduced (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A) (d * (r + 1)) r
          (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'') I J).2,
      (∀ x y, ratBits (blowupMatrix (squarePad A) (unflatCoeffs c) x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      BareissBitsLE (blowupMatrix (squarePad A) (unflatCoeffs c)) (iqsRoundBits (intMatFamilySize A)) := by
  obtain ⟨h1, h2, h3⟩ := iqsRoundFinish_bits MaxMinorFinder.bareiss (roundUpSizeBound_iqsRoundUpOpt _) (iqs_g_le A) A
    hI hr hA hIJ
  have hle := iqsFinishBits_cube_le (intMatFamilySize A)
  exact ⟨fun i j l => (h1 i j l).trans hle, fun i j l => (h2 i j l).trans hle,
    fun c hc => ⟨fun x y => ((h3 c hc).1 x y).trans hle, (h3 c hc).2.mono hle⟩⟩

end Concrete

end ShortestVectorLIP.ShrunkSubspace
