import ShortestVectorLIP.WordRAM.FactorLLL82.Uniform

/-!
# Level-F facts for the word-RAM algorithms (3.1) and (3.3) of [LLL82]

The word-RAM programs of algorithms (3.1) and (3.3) of Lenstra–Lenstra–Lovász [LLL82]
(`WordRAM/FactorLLL82/Alg31.lean`, `Alg33.lean`) compute `Factoring.alg31` and `Factoring.alg33`
step by step. This file collects the facts about these Level-F functions that the programs and
their costs use:

* the reduction: the basis of `L` is linearly independent (the hypothesis of `LLLIntW.exec`), the
  bit length `⌊log₂ maxNormSq z⌋ + 1` of its input is at most `lllBits n λ`, and the entries of the
  reduced basis are below `2^{lllBits n λ}` (from the recorded call `LLLCall.lll`);
* the sizes of `|f₂|² = listNormSq f₂` and of `(p^k)^{2l}`;
* the sequence of values of `m` in (3.3) (`mSeq`): its entries by index, and the first success of
  `List.findSome?` along a prefix;
* `⌊log₂ q⌋` by repeated halving.

No numbered statement of the paper is proved here.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open ShortestVectorLIP.Factoring Polynomial

namespace FacAlg

/-! ### The reduction of the basis of `L` -/

/-- **The basis of `L` is linearly independent** under (2.1) for `deg H ≤ m`. -/
theorem latBasis_li {p k : ℕ} [Fact p.Prime] {H : List ℤ} {m : ℕ} (hmono : (toPoly H).Monic)
    (hm : deg H ≤ m) : LinearIndependent ℤ (latBasis ((p : ℤ) ^ k) H (deg H) m) :=
  linearIndependent_latBasis hmono (deg_eq H).symm (by omega)

/-- The entries of the basis of `L` are at most `p^k`. -/
theorem latBasis_natAbs_le {p k : ℕ} {H : List ℤ} (hHb : ∀ i, 0 ≤ H.getD i 0 ∧ H.getD i 0 < (p : ℤ) ^ k)
    (m : ℕ) (i j : Fin (m + 1)) : (latBasis ((p : ℤ) ^ k) H (deg H) m i j).natAbs ≤ p ^ k := by
  have := sz_latBasis_natAbs_le hHb (deg H) m i j
  rwa [Int.natAbs_pow, Int.natAbs_natCast] at this

/-- **The bit length of the input of the reduction**: `⌊log₂ maxNormSq z⌋ + 1 ≤ lllBits n λ` for
the basis `z` of `L` ([LLL82, (3.2)]). -/
theorem lll_bits_le {n lam p k m : ℕ} [Fact p.Prime] {H : List ℤ} (hmn : m + 1 ≤ n)
    (hHb : ∀ i, 0 ≤ H.getD i 0 ∧ H.getD i 0 < (p : ℤ) ^ k)
    (hpk : Nat.log 2 (p ^ k) ≤ pkBits n lam) :
    Nat.log 2 (LLL.maxNormSq (latBasis ((p : ℤ) ^ k) H (deg H) m)) + 1 ≤ lllBits n lam := by
  have hP1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hbits := sz_lllBits hmn (sz_maxNormSq_le _ _ hP1 (latBasis_natAbs_le hHb m)) hpk
  have h4 : Nat.log 2 (LLL.maxNormSq (latBasis ((p : ℤ) ^ k) H (deg H) m)) + 1 ≤
      4 * (m + 1) * (Nat.log 2 (LLL.maxNormSq (latBasis ((p : ℤ) ^ k) H (deg H) m)) + 1) := by
    have : 1 ≤ 4 * (m + 1) := by omega
    exact Nat.le_mul_of_pos_left _ this
  omega

/-- **The entries of the reduced basis** are below `2^{lllBits n λ}`, by the bounds of the recorded
call of the reduction. -/
theorem lllInt_natAbs_lt {n lam L m : ℕ} {z : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hcb : CallBound n lam L (LLLCall.lll m z)) (i j : Fin (m + 1)) :
    (LLL.lllInt z i j).natAbs < 2 ^ lllBits n lam :=
  (hcb.2.2 (LLL.lllFuel (m + 1) (LLL.maxNormSq z))).2.2 i j

/-! ### Sizes of `|f₂|²` and `(p^k)^{2l}` -/

/-- **`|f₂|² < 2^{2 coeffBits n λ + 2}`** for a divisor `f₂` of `f` (`sz_listNormSq_le`). -/
theorem listNormSq_lt {f f₂ : List ℤ} (hf0 : toPoly f ≠ 0) (hf₂ : toPoly f₂ ∣ toPoly f) :
    listNormSq f₂ < 2 ^ (2 * coeffBits (deg f) (Nat.log 2 (normOne f)) + 2) := by
  have h1 := sz_listNormSq_le hf0 hf₂
  have h2 : normOne f < 2 ^ (Nat.log 2 (normOne f) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : normOne f ^ 2 < (2 ^ (Nat.log 2 (normOne f) + 1)) ^ 2 :=
    Nat.pow_lt_pow_left h2 (by norm_num)
  have h4 : 4 ^ deg f * normOne f ^ 2 < 4 ^ deg f * (2 ^ (Nat.log 2 (normOne f) + 1)) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left h3 (by positivity)
  have h5 : 4 ^ deg f * (2 ^ (Nat.log 2 (normOne f) + 1)) ^ 2 =
      2 ^ (2 * coeffBits (deg f) (Nat.log 2 (normOne f)) + 2) := by
    unfold coeffBits
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    ring_nf
  omega

/-- **`(p^k)^{2l} ≤ 2^{(⌊log₂ p^k⌋ + 1) 2l}`.** -/
theorem pow_pow_le {p k l : ℕ} : (p ^ k) ^ (2 * l) ≤ 2 ^ ((Nat.log 2 (p ^ k) + 1) * (2 * l)) := by
  have h1 : p ^ k < 2 ^ (Nat.log 2 (p ^ k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  calc (p ^ k) ^ (2 * l) ≤ (2 ^ (Nat.log 2 (p ^ k) + 1)) ^ (2 * l) := Nat.pow_le_pow_left h1.le _
    _ = 2 ^ ((Nat.log 2 (p ^ k) + 1) * (2 * l)) := by rw [← pow_mul]

/-! ### The sequence of values of `m` -/

/-- The number of values of `m`: `u + 1` with `u = ⌊log₂ ⌊(n − 1)/l⌋⌋`. -/
theorem length_mSeq (n l : ℕ) : (mSeq n l).length = Nat.log 2 ((n - 1) / l) + 1 := by
  simp [mSeq]

/-- **The `j`-th value of `m`**: `⌊(n − 1)/2^{u − j}⌋`. -/
theorem getElem_mSeq (n l : ℕ) {j : ℕ} (hj : j < (mSeq n l).length) :
    (mSeq n l)[j] = (n - 1) / 2 ^ (Nat.log 2 ((n - 1) / l) - j) := by
  rw [length_mSeq] at hj
  simp only [mSeq, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  rw [show Nat.log 2 ((n - 1) / l) + 1 - 1 - j = Nat.log 2 ((n - 1) / l) - j by omega]

/-- **The first success along a prefix**: if `g` fails on the first `j` entries of a list, the
first success on the list is the first success on the remaining entries. -/
theorem findSome?_eq_drop {α β : Type*} (g : α → Option β) :
    ∀ (l : List α) (j : ℕ), (∀ i (hi : i < l.length), i < j → g l[i] = none) →
      l.findSome? g = (l.drop j).findSome? g
  | [], j, _ => by simp
  | a :: l, 0, _ => by simp
  | a :: l, j + 1, h => by
    have ha : g a = none := h 0 (by simp) (by omega)
    rw [List.findSome?_cons, ha, List.drop_succ_cons]
    exact findSome?_eq_drop g l j fun i hi hij => h (i + 1) (by simp; omega) (by omega)

/-- The first success on `l.drop j` when the `j`-th entry succeeds. -/
theorem findSome?_drop_of_some {α β : Type*} (g : α → Option β) (l : List α) {j : ℕ}
    (hj : j < l.length) {b : β} (hb : g l[j] = some b) : (l.drop j).findSome? g = some b := by
  rw [List.drop_eq_getElem_cons hj, List.findSome?_cons, hb]

/-- The first success on `l.drop j` when the `j`-th entry fails. -/
theorem findSome?_drop_of_none {α β : Type*} (g : α → Option β) (l : List α) {j : ℕ}
    (hj : j < l.length) (hb : g l[j] = none) :
    (l.drop j).findSome? g = (l.drop (j + 1)).findSome? g := by
  rw [List.drop_eq_getElem_cons hj, List.findSome?_cons, hb]

/-! ### `⌊log₂ q⌋` by halving -/

/-- `⌊log₂ q⌋ = ⌊log₂ (q / 2)⌋ + 1` for `q ≥ 2`. -/
theorem log_two_div_two {q : ℕ} (hq : 2 ≤ q) : Nat.log 2 q = Nat.log 2 (q / 2) + 1 := by
  have := Nat.log_div_base 2 q
  have hpos : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq)
  omega

end FacAlg

end ShortestVectorLIP.WordRAM
