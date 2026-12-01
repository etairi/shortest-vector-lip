import ShortestVectorLIP.WordRAM.OracleContracts
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBaseLoop

/-!
# Heights and the word-RAM size measures (stage S3.9a, part 1)

Bridges between the height bounds of `BoundsBase` and `BoundsBaseLoop` and the bit-length size measures of the word-RAM
contracts (`WordRAM/OracleContracts.lean`, `WordRAM/Bignum/Rat.lean`): `ratBits`, `intBitSize`, `ratMatSize` and
`intMatFamilySize`. They express the bounds of the IQS algorithm in the size of its input.

* `ratHeightLE_of_ratBits_le`, `ratBits_le_of_ratHeightLE`: `ratBits q ≤ h` gives height at most `2 ^ h`, and height
  at most `2 ^ h` gives `ratBits q ≤ 2 h + 2`.
* `ratHeightLE_of_ratMatSize`: the entries of a rational matrix `A` have height at most `2 ^ ratMatSize A`.
* `abs_le_two_pow_intMatFamilySize`, `isIntLE_squarePad_of_intMatFamilySize`: the entries of an integer family `A` and
  of its zero padding `squarePad A` (the family on which the main loop runs, `ncCertificate_castQ`) are at most
  `2 ^ intMatFamilySize A` in absolute value.
* `isIntLE_blowupMatrix_squarePad_of_mainLoopInv`: under the round invariant, the matrix `Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` at
  the start of every round of the main loop is an integer matrix with entries at most
  `2 ^ (intMatFamilySize A + size (p (m + n + 1)(m + n + 2)))`, a bit length linear in the input size.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open WordRAM

/-- A rational with `ratBits q ≤ h` has height at most `2 ^ h`. -/
theorem ratHeightLE_of_ratBits_le {q : ℚ} {h : ℕ} (hq : ratBits q ≤ h) : RatHeightLE h q := by
  unfold ratBits at hq
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.num.natAbs
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.den
  exact ⟨h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
    h2.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- A rational of height at most `2 ^ h` has `ratBits q ≤ 2 h + 2`. -/
theorem ratBits_le_of_ratHeightLE {q : ℚ} {h : ℕ} (hq : RatHeightLE h q) : ratBits q ≤ 2 * h + 2 := by
  unfold ratBits
  have h1 : Nat.log 2 q.num.natAbs ≤ h :=
    (Nat.log_mono_right hq.1).trans_eq (Nat.log_pow (by norm_num) h)
  have h2 : Nat.log 2 q.den ≤ h := (Nat.log_mono_right hq.2).trans_eq (Nat.log_pow (by norm_num) h)
  omega

/-- The entries of a rational matrix `A` have height at most `2 ^ ratMatSize A`. -/
theorem ratHeightLE_of_ratMatSize {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℚ) (i : Fin k) (j : Fin l) :
    RatHeightLE (ratMatSize A) (A i j) := by
  refine ratHeightLE_of_ratBits_le ?_
  have h1 : ratBits (A i j) ≤ ∑ j', ratBits (A i j') :=
    Finset.single_le_sum (f := fun j' => ratBits (A i j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j', ratBits (A i j') ≤ ∑ i', ∑ j', ratBits (A i' j') :=
    Finset.single_le_sum (f := fun i' => ∑ j', ratBits (A i' j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold ratMatSize
  omega

/-- An integer is less than `2 ^ intBitSize z` in absolute value. -/
theorem natAbs_lt_two_pow_intBitSize (z : ℤ) : z.natAbs < 2 ^ intBitSize z :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- The bit length of an entry of an integer family is at most the size of the family. -/
theorem intBitSize_le_intMatFamilySize {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (g : Fin p) (i : Fin m)
    (j : Fin n) : intBitSize (A g i j) ≤ intMatFamilySize A := by
  have h1 : intBitSize (A g i j) ≤ ∑ j', intBitSize (A g i j') :=
    Finset.single_le_sum (f := fun j' => intBitSize (A g i j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : ∑ j', intBitSize (A g i j') ≤ ∑ i', ∑ j', intBitSize (A g i' j') :=
    Finset.single_le_sum (f := fun i' => ∑ j', intBitSize (A g i' j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h3 : ∑ i', ∑ j', intBitSize (A g i' j') ≤ ∑ g', ∑ i', ∑ j', intBitSize (A g' i' j') :=
    Finset.single_le_sum (f := fun g' => ∑ i', ∑ j', intBitSize (A g' i' j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ g)
  unfold intMatFamilySize
  omega

/-- The entries of an integer family `A` are at most `2 ^ intMatFamilySize A` in absolute value. -/
theorem abs_le_two_pow_intMatFamilySize {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (g : Fin p) (i : Fin m)
    (j : Fin n) : |A g i j| ≤ ((2 ^ intMatFamilySize A : ℕ) : ℤ) := by
  have h1 : (A g i j).natAbs ≤ 2 ^ intMatFamilySize A :=
    (natAbs_lt_two_pow_intBitSize _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (intBitSize_le_intMatFamilySize A g i j))
  rw [← Int.natCast_natAbs]
  exact_mod_cast h1

/-- The zero-padded family `squarePad A` on which the main loop runs is an integer family with entries at most
`2 ^ intMatFamilySize A`. -/
theorem isIntLE_squarePad_of_intMatFamilySize {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (g : Fin p)
    (x y : Fin (m + n)) : IsIntLE (2 ^ intMatFamilySize A) (squarePad A g x y) :=
  isIntLE_squarePad A (abs_le_two_pow_intMatFamilySize A) g x y

/-- **The blow-up matrices of the main loop in the input size**: under the round invariant, the matrix
`Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` at the start of every round of the main loop on `squarePad A` is an integer matrix with entries
at most `2 ^ (intMatFamilySize A + size (p (m + n + 1)(m + n + 2)))` in absolute value. -/
theorem isIntLE_blowupMatrix_squarePad_of_mainLoopInv {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) (x y : Fin (m + n) × Fin d) :
    IsIntLE (2 ^ (intMatFamilySize A + Nat.size (p * ((m + n + 1) * (m + n + 2)))))
      (blowupMatrix (squarePad A) X x y) := by
  refine (isIntLE_blowupMatrix_of_mainLoopInv (squarePad A) (isIntLE_squarePad_of_intMatFamilySize A) hI x y).mono ?_
  have h1 := (Nat.lt_size_self (p * ((m + n + 1) * (m + n + 2)))).le
  calc p * (2 ^ intMatFamilySize A * ((m + n + 1) * (m + n + 2)))
      = 2 ^ intMatFamilySize A * (p * ((m + n + 1) * (m + n + 2))) := by ring
    _ ≤ 2 ^ intMatFamilySize A * 2 ^ Nat.size (p * ((m + n + 1) * (m + n + 2))) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (intMatFamilySize A + Nat.size (p * ((m + n + 1) * (m + n + 2)))) := (pow_add _ _ _).symm

end ShortestVectorLIP.ShrunkSubspace
