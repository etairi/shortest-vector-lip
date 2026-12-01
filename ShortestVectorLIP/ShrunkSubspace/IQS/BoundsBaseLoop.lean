import Mathlib
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBase
import ShortestVectorLIP.ShrunkSubspace.IQS.MainLoop

/-!
# Bit-length bounds for the main loop of the IQS algorithm (stage S3.9a, part 1)

This file bounds the numbers formed by the coefficient manipulations of [IQS18] Thm. 1.5 (`MainLoop`): data reduction
([IQS18] Lemma 2.1 = [IQS17] Lemma 5.3), the coefficients `coeffsOf` of a blow-up matrix, and the coefficients carried
from round to round. The bounds on the linear algebra itself (`MaxMinorFinder`, `MaxMinorFinder.bareiss`) are in
`BoundsBase`; the link with the word-RAM size measures is in `BoundsBaseBits`.

**Arithmetic.** `IsIntLE β x`: `x` is an integer of absolute value at most `β`. Heights of sums and products
(`RatHeightLE.add`, `RatHeightLE.mul`, `ratHeightLE_sum`) and the entries of blow-up matrices with integer or rational
data (`isIntLE_blowupMatrix`, `ratHeightLE_blowupMatrix`).

**Data reduction tests only reduced or original coefficients** ([IQS17] Lemma 5.3: "rank computations for matrices
of the form `Σ a''ᵢ Bᵢ` where `a''ᵢ ∈ {a'₁, …, a'_m} ∪ S`"). `dataReduceTrace test S a` lists the vectors on which
`dataReduce test S a` evaluates `test`, in order: every coordinate of each lies in `S` or is the original coordinate
(`mem_dataReduceTrace`), there are at most `p |S|` of them (`length_dataReduceTrace_le`), and the run depends only on
the values of `test` on them (`dataReduce_congr_of_trace`). Hence the tested matrices `Σⱼ cⱼ Bⱼ` have entries of height
at most `2 ^ (p (hc + hB + 1))` (`ratHeightLE_sum_smul_of_mem_dataReduceTrace`), or are integer matrices with entries at
most `p γ β` (`isIntLE_sum_smul_of_mem_dataReduceTrace`). For the coefficient reduction `reduceCoeffs F B N X` of the
main loop, every tested matrix is `Σᵢ Bᵢ ⊗ Yᵢ` with each coefficient a natural number `≤ N` or the original one
(`mem_reduceCoeffsTrace`, at most `p D² (N + 1)` tests by `length_reduceCoeffsTrace_le`), hence an integer matrix with
entries at most `p β max(N, ξ)` for an integer family with entries at most `β` and original coefficients at most `ξ`
(`isIntLE_blowupMatrix_of_mem_reduceCoeffsTrace`); everything the Bareiss finder stores on an integer matrix with
entries at most `γ` has bit length at most `bareissBits |m| |n| (size γ)` (`bareissElimCols_size_le_of_isIntLE`).

**Coefficients of blow-up matrices.** `coeffsOf F B D M` is a preimage under the matrix of the flattened family
`Bᵢ ⊗ E_{jk}`, whose entries are entries of `B` or `0` (`isRowScaledInt_blowupCoeffMatrix`,
`ratHeightLE_blowupCoeffMatrix`); by `MaxMinorFinder.hasCommonDen_pre` its coefficients have a common denominator with
explicit bounds (`hasCommonDen_coeffsOf`, `hasCommonDen_coeffsOf_pow`, `hasCommonDen_coeffsOf_of_isIntLE`,
`hasCommonDen_coeffsOf_of_ratHeightLE`), in particular those of a round (`hasCommonDen_roundCoeffs_of_isIntLE`).

**The size hypothesis on the regularity lemma** (`RoundUpSizeBound RU g`): whenever its precondition holds, the
procedure `RU.run B d r X` returns coefficients that are natural numbers at most `g n d r`, independently of `X` and
`B`. This is [IQS17] Algorithm 1, line 8, which reduces the output coefficients into a fixed set `S` of size
`(n d)^{O(1)}` by data reduction; data reduction only guarantees this when its rank hypothesis holds, so the hypothesis
is conditional on the precondition of `RU.run`. A bound in terms of the size of `X` would not suffice: the blow-up
reduction `reduceBlowup` feeds each output of `RU.run` back into `RU.run`, up to `D ≤ (n + 1)²` times per round, so a
bound `size(out) ≤ f(size X)` would only give `f^D(size X)` after one round, exponential in `D` already for
`f(s) = 2 s`. With the hypothesis, the output of `reduceBlowup` has coefficients at most `max_{D₀ < D} g k D₀ k`
whatever the size of its input (`reduceBlowup_isNat_le`), and so has the input of the coefficient reduction of a round
(`roundFinish_reduceBlowup_isNat_le`).

**The round invariant** (`MainLoopInv B d X`): `0 < d ≤ ⌊rk A / d⌋ + 1` and every coefficient is a natural number at
most `(n + 1)(n + 2)`. It holds at the start `⟨1, 0⟩` (`mainLoopInv_init`) and after every round that returns a next
state (`mainLoopInv_next`): the coefficients are reset by `reduceCoeffs` with `N = (r + 1) D'`, `D' ≤ r + 2` and
`r = ⌊rk A / d⌋ ≤ n` (`roundFinish_isNat_le`, `mainRound_next_isNat_le`). No hypothesis on the size of the outputs of
`RU.run` is needed here. Hence every state reached by the loop (`mainLoopState`, `mainLoopInv_of_mainLoopState`;
`exists_mainLoopState_of_mainLoop_eq_some`: the rounds of `mainLoop` run on reached states), including the output of
`ncCertificate` (`ncCertificate_mainLoopInv`), satisfies it. For an integer family `B` with entries at most `β`, the
matrix `Σᵢ Bᵢ ⊗ Xᵢ` at the start of every round is then an integer matrix with entries at most `p β (n + 1)(n + 2)`
(`isIntLE_blowupMatrix_of_mainLoopInv`; `ratHeightLE_blowupMatrix_of_mainLoopInv` for a rational family), and
everything the Bareiss finder stores while testing its rank has bit length at most
`bareissBits (n d) (n d) (size (p β (n + 1)(n + 2)))` (`bareissElimCols_size_le_of_mainLoopInv`). The zero-padded
integer family `squarePad A` is an integer family with the entry bound of `A` (`isIntLE_squarePad`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra

/-! ### Integers, heights of sums and products, and entries of blow-up matrices -/

section Arith

/-- `x` is an integer of absolute value at most `β`. -/
def IsIntLE (β : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x = z ∧ |z| ≤ β

/-- An integer bound can be weakened. -/
theorem IsIntLE.mono {β β' : ℕ} {x : ℚ} (hx : IsIntLE β x) (h : β ≤ β') : IsIntLE β' x := by
  obtain ⟨z, rfl, hz⟩ := hx
  exact ⟨z, rfl, hz.trans (by exact_mod_cast h)⟩

/-- A natural number `t ≤ N` is an integer of absolute value at most `N`. -/
theorem isIntLE_natCast {N t : ℕ} (ht : t ≤ N) : IsIntLE N (t : ℚ) :=
  ⟨t, by rw [Int.cast_natCast], by rw [Int.abs_natCast]; exact_mod_cast ht⟩

/-- An integer of absolute value at most `β` has height at most `2 ^ size β`. -/
theorem IsIntLE.ratHeightLE {β : ℕ} {x : ℚ} (hx : IsIntLE β x) : RatHeightLE (Nat.size β) x := by
  obtain ⟨z, rfl, hz⟩ := hx
  refine ratHeightLE_intCast ((?_ : z.natAbs ≤ β).trans (Nat.lt_size_self β).le)
  have h1 : (z.natAbs : ℤ) ≤ β := by rw [Int.natCast_natAbs]; exact hz
  exact_mod_cast h1

/-- The height of a sum: `h(x + y) ≤ h(x) + h(y) + 1` in bits (cslib-frontier's `Rat.natAbs_num_add_le`,
`Rat.den_add_le`). -/
theorem RatHeightLE.add {h₁ h₂ : ℕ} {x y : ℚ} (hx : RatHeightLE h₁ x) (hy : RatHeightLE h₂ y) :
    RatHeightLE (h₁ + h₂ + 1) (x + y) := by
  refine ⟨(Rat.natAbs_num_add_le x y).trans ?_, (Rat.den_add_le x y).trans ?_⟩
  · calc x.num.natAbs * y.den + y.num.natAbs * x.den ≤ 2 ^ h₁ * 2 ^ h₂ + 2 ^ h₂ * 2 ^ h₁ :=
          Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hy.1 hx.2)
      _ = 2 ^ (h₁ + h₂ + 1) := by rw [pow_succ, pow_add]; ring
  · calc x.den * y.den ≤ 2 ^ h₁ * 2 ^ h₂ := Nat.mul_le_mul hx.2 hy.2
      _ ≤ 2 ^ (h₁ + h₂ + 1) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The height of a product: `h(x y) ≤ h(x) + h(y)` in bits (cslib-frontier's `Rat.natAbs_num_mul_le`,
`Rat.den_mul_le`). -/
theorem RatHeightLE.mul {h₁ h₂ : ℕ} {x y : ℚ} (hx : RatHeightLE h₁ x) (hy : RatHeightLE h₂ y) :
    RatHeightLE (h₁ + h₂) (x * y) := by
  refine ⟨(Rat.natAbs_num_mul_le x y).trans ?_, (Rat.den_mul_le x y).trans ?_⟩ <;> rw [pow_add]
  · exact Nat.mul_le_mul hx.1 hy.1
  · exact Nat.mul_le_mul hx.2 hy.2

/-- The height of a sum of `k` rationals of height at most `2 ^ h` is at most `2 ^ (k (h + 1))`. -/
theorem ratHeightLE_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {h : ℕ} (hf : ∀ i ∈ s, RatHeightLE h (f i)) :
    RatHeightLE (s.card * (h + 1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact ratHeightLE_natCast (t := 0) (Nat.zero_le _)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact h1.mono (le_of_eq (by ring))

variable {K : Type*} [Field K] {p m n D : ℕ}

/-- The entries of `Σᵢ Bᵢ ⊗ Xᵢ`: `(Σᵢ Bᵢ ⊗ Xᵢ)((a, b), (a', b')) = Σᵢ Bᵢ(a, a') Xᵢ(b, b')`. -/
theorem blowupMatrix_apply_eq_sum (B : Fin p → Matrix (Fin m) (Fin n) K) (X : Fin p → Matrix (Fin D) (Fin D) K)
    (a : Fin m) (b : Fin D) (a' : Fin n) (b' : Fin D) :
    blowupMatrix B X (a, b) (a', b') = ∑ i, B i a a' * X i b b' := by
  rw [blowupMatrix, Matrix.sum_apply]
  rfl

/-- **Entries of a blow-up matrix with integer data**: if the family `B` and the coefficients `X` are integers of
absolute value at most `β` and `ξ`, then `Σᵢ Bᵢ ⊗ Xᵢ` is an integer matrix with entries at most `p β ξ`. -/
theorem isIntLE_blowupMatrix (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (X : Fin p → Matrix (Fin D) (Fin D) ℚ)
    {β ξ : ℕ} (hB : ∀ i a a', IsIntLE β (B i a a')) (hX : ∀ i b b', IsIntLE ξ (X i b b'))
    (x : Fin m × Fin D) (y : Fin n × Fin D) : IsIntLE (p * (β * ξ)) (blowupMatrix B X x y) := by
  choose zB hzB hzBb using hB
  choose zX hzX hzXb using hX
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  refine ⟨∑ i, zB i a a' * zX i b b', ?_, ?_⟩
  · rw [blowupMatrix_apply_eq_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hzB, hzX]
  · calc |∑ i, zB i a a' * zX i b b'| ≤ ∑ i, |zB i a a' * zX i b b'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin p, ((β : ℤ) * ξ) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hzBb i a a') (hzXb i b b') (abs_nonneg _) (by positivity)
      _ = ((p * (β * ξ) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

/-- **Entries of a blow-up matrix with rational data**: if the entries of `B` and the coefficients have heights at
most `2 ^ hB` and `2 ^ hX`, the entries of `Σᵢ Bᵢ ⊗ Xᵢ` have height at most `2 ^ (p (hB + hX + 1))`. -/
theorem ratHeightLE_blowupMatrix (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (X : Fin p → Matrix (Fin D) (Fin D) ℚ)
    {hB hX : ℕ} (hBh : ∀ i a a', RatHeightLE hB (B i a a')) (hXh : ∀ i b b', RatHeightLE hX (X i b b'))
    (x : Fin m × Fin D) (y : Fin n × Fin D) : RatHeightLE (p * (hB + hX + 1)) (blowupMatrix B X x y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  rw [blowupMatrix_apply_eq_sum]
  have h := ratHeightLE_sum Finset.univ (fun i => B i a a' * X i b b') (h := hB + hX)
    fun i _ => (hBh i a a').mul (hXh i b b')
  rwa [Finset.card_univ, Fintype.card_fin] at h

end Arith

/-! ### The vectors tested by data reduction -/

section Trace

variable {α : Type*} {p : ℕ}

/-- The elements of `S` on which `List.find? q S` evaluates `q`, in order: all of them up to the first success. -/
def findTested (q : α → Bool) : List α → List α
  | [] => []
  | s :: S => match q s with
    | true => [s]
    | false => s :: findTested q S

/-- `List.find? q S` evaluates `q` exactly `findTestCount q S` times. -/
theorem length_findTested (q : α → Bool) (S : List α) : (findTested q S).length = findTestCount q S := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    rw [findTested, findTestCount]
    cases q s
    · rw [List.length_cons, ih]
    · rfl

/-- The elements evaluated by `List.find?` are elements of the list. -/
theorem mem_of_mem_findTested {q : α → Bool} {S : List α} {s : α} (h : s ∈ findTested q S) : s ∈ S := by
  induction S with
  | nil => exact absurd h List.not_mem_nil
  | cons s' S ih =>
    revert h
    rw [findTested]
    cases q s'
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · intro h
      rw [List.mem_singleton.mp h]
      exact List.mem_cons_self

/-- `List.find?` only depends on the values of the test on `findTested`. -/
theorem find?_eq_and_findTested_eq_of_congr {q q' : α → Bool} :
    ∀ {S : List α}, (∀ s ∈ findTested q S, q s = q' s) → S.find? q = S.find? q' ∧ findTested q S = findTested q' S
  | [], _ => ⟨rfl, rfl⟩
  | s :: S, h => by
    have hs : q s = q' s := by
      apply h
      rw [findTested]
      cases q s
      · exact List.mem_cons_self
      · exact List.mem_singleton_self s
    cases hq : q s
    · have hq' : q' s = false := hs ▸ hq
      have hS : ∀ s' ∈ findTested q S, q s' = q' s' := fun s' hs' => h s' (by
        rw [findTested, hq]
        exact List.mem_cons_of_mem _ hs')
      obtain ⟨h1, h2⟩ := find?_eq_and_findTested_eq_of_congr hS
      refine ⟨?_, ?_⟩
      · rw [List.find?_cons_of_neg (by simp [hq]), List.find?_cons_of_neg (by simp [hq']), h1]
      · rw [findTested, findTested, hq, hq', h2]
    · have hq' : q' s = true := hs ▸ hq
      refine ⟨?_, ?_⟩
      · rw [List.find?_cons_of_pos hq, List.find?_cons_of_pos hq']
      · rw [findTested, findTested, hq, hq']

/-- One step of `dataReduceTrace`: the step of `dataReduce` at coordinate `i`, and the vectors it tests appended. -/
def dataReduceTraceStep (test : (Fin p → α) → Bool) (S : List α) (st : (Fin p → α) × List (Fin p → α))
    (i : Fin p) : (Fin p → α) × List (Fin p → α) :=
  (dataReduceStep test S st.1 i,
    st.2 ++ (findTested (fun s => test (Function.update st.1 i s)) S).map (Function.update st.1 i))

/-- **The vectors tested by data reduction**: the vectors on which `dataReduce test S a` evaluates `test`, in order
(`dataReduceRun` counts them). -/
def dataReduceTrace (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) : List (Fin p → α) :=
  ((List.finRange p).foldl (dataReduceTraceStep test S) (a, [])).2

/-- A step of data reduction keeps every coordinate in `S` or equal to the original one. -/
theorem dataReduceStep_mem_or_eq {test : (Fin p → α) → Bool} {S : List α} {a c : Fin p → α}
    (hc : ∀ j, c j ∈ S ∨ c j = a j) (i j : Fin p) :
    dataReduceStep test S c i j ∈ S ∨ dataReduceStep test S c i j = a j := by
  rcases hf : S.find? (fun s => test (Function.update c i s)) with _ | s
  · have h1 : dataReduceStep test S c i = c := by rw [dataReduceStep, hf]
    rw [h1]
    exact hc j
  · rw [dataReduceStep_of_find?_eq_some hf]
    rcases eq_or_ne j i with rfl | hji
    · left
      rw [Function.update_self]
      exact List.mem_of_find?_eq_some hf
    · rw [Function.update_of_ne hji]
      exact hc j

private theorem dataReduceTrace_foldl (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) :
    ∀ (L : List (Fin p)) (c : Fin p → α) (T : List (Fin p → α)), (∀ j, c j ∈ S ∨ c j = a j) →
      (∀ x ∈ T, ∀ j, x j ∈ S ∨ x j = a j) →
      (L.foldl (dataReduceTraceStep test S) (c, T)).1 = L.foldl (dataReduceStep test S) c ∧
      (∀ x ∈ (L.foldl (dataReduceTraceStep test S) (c, T)).2, ∀ j, x j ∈ S ∨ x j = a j) ∧
      (L.foldl (dataReduceTraceStep test S) (c, T)).2.length ≤ T.length + L.length * S.length
  | [], c, T, _, hT => ⟨rfl, hT, by simp⟩
  | i :: L, c, T, hc, hT => by
    rw [List.foldl_cons, List.foldl_cons]
    have hnew : ∀ x ∈ (dataReduceTraceStep test S (c, T) i).2, ∀ j, x j ∈ S ∨ x j = a j := by
      intro x hx j
      rcases List.mem_append.mp hx with hx | hx
      · exact hT x hx j
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        rcases eq_or_ne j i with rfl | hji
        · left
          rw [Function.update_self]
          exact mem_of_mem_findTested hs
        · rw [Function.update_of_ne hji]
          exact hc j
    obtain ⟨h1, h2, h3⟩ := dataReduceTrace_foldl test S a L (dataReduceStep test S c i)
      (dataReduceTraceStep test S (c, T) i).2 (dataReduceStep_mem_or_eq hc i) hnew
    refine ⟨h1, h2, h3.trans ?_⟩
    have h4 : (dataReduceTraceStep test S (c, T) i).2.length ≤ T.length + S.length := by
      rw [dataReduceTraceStep, List.length_append, List.length_map, length_findTested]
      exact Nat.add_le_add_left (findTestCount_le_length _ _) _
    rw [List.length_cons, add_one_mul]
    omega

/-- **Data reduction tests only reduced or original coefficients** ([IQS17] Lemma 5.3): every coordinate of every vector
on which `dataReduce test S a` evaluates `test` lies in `S` or is the original coordinate. -/
theorem mem_dataReduceTrace {test : (Fin p → α) → Bool} {S : List α} {a c : Fin p → α}
    (hc : c ∈ dataReduceTrace test S a) (j : Fin p) : c j ∈ S ∨ c j = a j :=
  (dataReduceTrace_foldl test S a (List.finRange p) a [] (fun _ => Or.inr rfl) (fun _ h => absurd h List.not_mem_nil)).2.1
    c hc j

/-- Data reduction evaluates the test at most `p |S|` times. -/
theorem length_dataReduceTrace_le (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) :
    (dataReduceTrace test S a).length ≤ p * S.length := by
  have h := (dataReduceTrace_foldl test S a (List.finRange p) a [] (fun _ => Or.inr rfl)
    (fun _ h => absurd h List.not_mem_nil)).2.2
  rwa [List.length_nil, zero_add, List.length_finRange] at h

/-- Every coordinate of the output of data reduction lies in `S` or is the original coordinate (with no hypothesis on
the test; under the hypotheses of `dataReduce_spec` it lies in `S`). -/
theorem dataReduce_apply_mem_or_eq (test : (Fin p → α) → Bool) (S : List α) (a : Fin p → α) (j : Fin p) :
    dataReduce test S a j ∈ S ∨ dataReduce test S a j = a j := by
  have h := (dataReduceTrace_foldl test S a (List.finRange p) a [] (fun _ => Or.inr rfl)
    (fun _ h => absurd h List.not_mem_nil)).1
  have h2 : ∀ (L : List (Fin p)) (c : Fin p → α), (∀ j, c j ∈ S ∨ c j = a j) →
      ∀ j, L.foldl (dataReduceStep test S) c j ∈ S ∨ L.foldl (dataReduceStep test S) c j = a j := by
    intro L
    induction L with
    | nil => exact fun c hc => hc
    | cons i L ih => exact fun c hc => ih _ (dataReduceStep_mem_or_eq hc i)
  exact h2 (List.finRange p) a (fun _ => Or.inr rfl) j

private theorem dataReduceTraceStep_snd (test : (Fin p → α) → Bool) (S : List α) :
    ∀ (L : List (Fin p)) (st : (Fin p → α) × List (Fin p → α)),
      ∃ R, (L.foldl (dataReduceTraceStep test S) st).2 = st.2 ++ R
  | [], st => ⟨[], (List.append_nil _).symm⟩
  | i :: L, st => by
    obtain ⟨R, hR⟩ := dataReduceTraceStep_snd test S L (dataReduceTraceStep test S st i)
    rw [List.foldl_cons, hR, dataReduceTraceStep, List.append_assoc]
    exact ⟨_, rfl⟩

private theorem dataReduceTrace_congr_foldl {test test' : (Fin p → α) → Bool} (S : List α) :
    ∀ (L : List (Fin p)) (st : (Fin p → α) × List (Fin p → α)),
      (∀ x ∈ (L.foldl (dataReduceTraceStep test S) st).2, test x = test' x) →
      L.foldl (dataReduceTraceStep test S) st = L.foldl (dataReduceTraceStep test' S) st
  | [], _, _ => rfl
  | i :: L, st, h => by
    rw [List.foldl_cons, List.foldl_cons] at *
    have hstep : dataReduceTraceStep test S st i = dataReduceTraceStep test' S st i := by
      obtain ⟨R, hR⟩ := dataReduceTraceStep_snd test S L (dataReduceTraceStep test S st i)
      have hcong : ∀ s ∈ findTested (fun s => test (Function.update st.1 i s)) S,
          test (Function.update st.1 i s) = test' (Function.update st.1 i s) := by
        intro s hs
        apply h
        rw [hR, dataReduceTraceStep]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs))
      obtain ⟨h1, h2⟩ := find?_eq_and_findTested_eq_of_congr hcong
      simp only [dataReduceTraceStep, dataReduceStep]
      rw [h1, h2]
    rw [hstep] at h ⊢
    exact dataReduceTrace_congr_foldl S L _ h

/-- **Data reduction only depends on the tests of `dataReduceTrace`**: two tests that agree on the vectors of the trace
give the same output and the same trace. -/
theorem dataReduce_congr_of_trace {test test' : (Fin p → α) → Bool} {S : List α} {a : Fin p → α}
    (h : ∀ x ∈ dataReduceTrace test S a, test x = test' x) :
    dataReduce test S a = dataReduce test' S a ∧ dataReduceTrace test S a = dataReduceTrace test' S a := by
  have hfold := dataReduceTrace_congr_foldl S (List.finRange p) (a, []) h
  have e1 := (dataReduceTrace_foldl test S a (List.finRange p) a [] (fun _ => Or.inr rfl)
    (fun _ h => absurd h List.not_mem_nil)).1
  have e2 := (dataReduceTrace_foldl test' S a (List.finRange p) a [] (fun _ => Or.inr rfl)
    (fun _ h => absurd h List.not_mem_nil)).1
  refine ⟨?_, congrArg Prod.snd hfold⟩
  rw [dataReduce, dataReduce, ← e1, ← e2, hfold]

/-- **Entries of the matrices tested by data reduction** over `ℚ`: if the codes in `S` and the original coefficients
interpret to rationals of height at most `2 ^ hc` and the entries of the family have height at most `2 ^ hB`, every
matrix `Σⱼ interp (cⱼ) Bⱼ` tested by `dataReduce test S a` has entries of height at most `2 ^ (p (hc + hB + 1))`. -/
theorem ratHeightLE_sum_smul_of_mem_dataReduceTrace {k l : Type*} {test : (Fin p → α) → Bool} {S : List α}
    {a : Fin p → α} (interp : α → ℚ) (B : Fin p → Matrix k l ℚ) {hc hB : ℕ}
    (hS : ∀ s ∈ S, RatHeightLE hc (interp s)) (ha : ∀ j, RatHeightLE hc (interp (a j)))
    (hBh : ∀ j x y, RatHeightLE hB (B j x y)) {c : Fin p → α} (hct : c ∈ dataReduceTrace test S a) (x : k) (y : l) :
    RatHeightLE (p * (hc + hB + 1)) ((∑ j, interp (c j) • B j) x y) := by
  rw [Matrix.sum_apply]
  have h := ratHeightLE_sum Finset.univ (fun j => (interp (c j) • B j) x y) (h := hc + hB) fun j _ => by
    rw [Matrix.smul_apply, smul_eq_mul]
    refine RatHeightLE.mul ?_ (hBh j x y)
    rcases mem_dataReduceTrace hct j with h1 | h1
    · exact hS _ h1
    · rw [h1]
      exact ha j
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- **Entries of the matrices tested by data reduction, integer data**: if the codes in `S` and the original
coefficients interpret to integers of absolute value at most `γ` and the family is an integer family with entries at
most `β`, every matrix `Σⱼ interp (cⱼ) Bⱼ` tested by `dataReduce test S a` is an integer matrix with entries at most
`p γ β`. -/
theorem isIntLE_sum_smul_of_mem_dataReduceTrace {k l : Type*} {test : (Fin p → α) → Bool} {S : List α}
    {a : Fin p → α} (interp : α → ℚ) (B : Fin p → Matrix k l ℚ) {γ β : ℕ}
    (hS : ∀ s ∈ S, IsIntLE γ (interp s)) (ha : ∀ j, IsIntLE γ (interp (a j)))
    (hB : ∀ j x y, IsIntLE β (B j x y)) {c : Fin p → α} (hct : c ∈ dataReduceTrace test S a) (x : k) (y : l) :
    IsIntLE (p * (γ * β)) ((∑ j, interp (c j) • B j) x y) := by
  have hc : ∀ j, IsIntLE γ (interp (c j)) := fun j => by
    rcases mem_dataReduceTrace hct j with h1 | h1
    · exact hS _ h1
    · rw [h1]
      exact ha j
  choose zc hzc hzcb using hc
  choose zB hzB hzBb using hB
  refine ⟨∑ j, zc j * zB j x y, ?_, ?_⟩
  · rw [Matrix.sum_apply]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul, hzc, hzB]
  · calc |∑ j, zc j * zB j x y| ≤ ∑ j, |zc j * zB j x y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin p, ((γ : ℤ) * β) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hzcb j) (hzBb j x y) (abs_nonneg _) (by positivity)
      _ = ((p * (γ * β) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

end Trace

/-! ### The matrices tested by the coefficient reduction -/

section CoeffReductionTrace

variable {K : Type} [Field K] {p m n : ℕ}

/-- The flattened coefficient vectors on which `reduceCoeffs F B N X` runs its rank test, in order; the test of `c` is
`N ≤ F.rk (Σᵢ Bᵢ ⊗ (unflatCoeffs c)ᵢ)`. -/
def reduceCoeffsTrace (F : MaxMinorFinder K) (B : Fin p → Matrix (Fin m) (Fin n) K) {D : ℕ} (N : ℕ)
    (X : Fin p → Matrix (Fin D) (Fin D) K) : List (Fin (p * (D * D)) → K) :=
  dataReduceTrace (fun c => decide (N ≤ F.rk (blowupMatrix B (unflatCoeffs c))))
    ((List.range (N + 1)).map (Nat.cast : ℕ → K)) (flatCoeffs X)

/-- `reduceCoeffs` is the data reduction whose tests are listed by `reduceCoeffsTrace`. -/
theorem reduceCoeffs_eq_unflatCoeffs_dataReduce (F : MaxMinorFinder K) (B : Fin p → Matrix (Fin m) (Fin n) K)
    {D : ℕ} (N : ℕ) (X : Fin p → Matrix (Fin D) (Fin D) K) :
    reduceCoeffs F B N X = unflatCoeffs (dataReduce (fun c => decide (N ≤ F.rk (blowupMatrix B (unflatCoeffs c))))
      ((List.range (N + 1)).map (Nat.cast : ℕ → K)) (flatCoeffs X)) := rfl

/-- **The matrices tested by the coefficient reduction**: every rank test of `reduceCoeffs F B N X` is
`N ≤ F.rk (Σᵢ Bᵢ ⊗ Yᵢ)` for coefficients `Y` each of which is a natural number at most `N` or the original
coefficient. -/
theorem mem_reduceCoeffsTrace {F : MaxMinorFinder K} {B : Fin p → Matrix (Fin m) (Fin n) K} {D N : ℕ}
    {X : Fin p → Matrix (Fin D) (Fin D) K} {c : Fin (p * (D * D)) → K} (hc : c ∈ reduceCoeffsTrace F B N X)
    (i : Fin p) (j k : Fin D) :
    (∃ t : ℕ, t ≤ N ∧ unflatCoeffs c i j k = t) ∨ unflatCoeffs c i j k = X i j k := by
  rcases mem_dataReduceTrace hc (blowupFlatIdx p D (i, j, k)) with h | h
  · left
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    exact ⟨t, Nat.lt_succ_iff.mp (List.mem_range.mp ht), he.symm⟩
  · right
    change c (blowupFlatIdx p D (i, j, k)) = X i j k
    rw [h]
    simp [flatCoeffs]

/-- The coefficient reduction runs at most `p D² (N + 1)` rank tests. -/
theorem length_reduceCoeffsTrace_le (F : MaxMinorFinder K) (B : Fin p → Matrix (Fin m) (Fin n) K) {D : ℕ} (N : ℕ)
    (X : Fin p → Matrix (Fin D) (Fin D) K) : (reduceCoeffsTrace F B N X).length ≤ p * (D * D) * (N + 1) := by
  have h := length_dataReduceTrace_le (fun c => decide (N ≤ F.rk (blowupMatrix B (unflatCoeffs c))))
    ((List.range (N + 1)).map (Nat.cast : ℕ → K)) (flatCoeffs X)
  rwa [List.length_map, List.length_range] at h

/-- **Entries of the matrices tested by the coefficient reduction** over `ℚ`: for an integer family with entries at
most `β` and integer original coefficients at most `ξ`, every tested matrix is an integer matrix with entries at most
`p β max(N, ξ)`. -/
theorem isIntLE_blowupMatrix_of_mem_reduceCoeffsTrace {F : MaxMinorFinder ℚ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {D N : ℕ} {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {β ξ : ℕ} (hB : ∀ i a a', IsIntLE β (B i a a'))
    (hX : ∀ i j k, IsIntLE ξ (X i j k)) {c : Fin (p * (D * D)) → ℚ} (hc : c ∈ reduceCoeffsTrace F B N X)
    (x : Fin m × Fin D) (y : Fin n × Fin D) :
    IsIntLE (p * (β * max N ξ)) (blowupMatrix B (unflatCoeffs c) x y) := by
  refine isIntLE_blowupMatrix B _ hB (fun i j k => ?_) x y
  rcases mem_reduceCoeffsTrace hc i j k with ⟨t, ht, he⟩ | he
  · rw [he]
    exact isIntLE_natCast (ht.trans (le_max_left _ _))
  · rw [he]
    exact (hX i j k).mono (le_max_right _ _)

end CoeffReductionTrace

/-! ### Everything the Bareiss finder stores on an integer matrix -/

section BareissInt

variable {m n : Type} [FinEnum m] [FinEnum n]

/-- **The Bareiss finder on an integer matrix** with entries at most `γ` in absolute value: every number it stores
(entries and pivot determinants of every intermediate state, the cleared table, the row multipliers) has bit length at
most `bareissBits |m| |n| (size γ)` (`bareissElimCols_size_le` with `b = size γ`). -/
theorem bareissElimCols_size_le_of_isIntLE (M : Matrix m n ℚ) {γ : ℕ} (hM : ∀ i j, IsIntLE γ (M i j)) {k : ℕ}
    (hk : k ≤ FinEnum.card n) :
    (∀ (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i j).natAbs.size ≤
        bareissBits (FinEnum.card m) (FinEnum.card n) (Nat.size γ)) ∧
      (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).pivotDet.natAbs.size ≤
        bareissBits (FinEnum.card m) (FinEnum.card n) (Nat.size γ) ∧
      (∀ (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)),
        ((clearDenoms (MaxMinorFinder.bareissTable M)).toMatrix i j).natAbs.size ≤
          bareissBits (FinEnum.card m) (FinEnum.card n) (Nat.size γ)) ∧
      ∀ i : Fin (FinEnum.card m), (rowMultiplier (MaxMinorFinder.bareissTable M) i).size ≤
        bareissBits (FinEnum.card m) (FinEnum.card n) (Nat.size γ) :=
  bareissElimCols_size_le M (fun i j => (hM i j).ratHeightLE) hk

/-- The enumeration of `Fin a × Fin b` has `a b` elements. -/
theorem finEnum_card_fin_prod (a b : ℕ) : FinEnum.card (Fin a × Fin b) = a * b := by
  rw [FinEnum.card_eq_fintypeCard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end BareissInt

/-! ### The coefficients of blow-up matrices -/

section CoeffsOf

variable {p m n : ℕ}

/-- `coeffsOf` is a preimage under the coefficient matrix of the flattened target. -/
theorem coeffsOf_apply (F : MaxMinorFinder ℚ) (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ)
    (M : Matrix (Fin m × Fin D) (Fin n × Fin D) ℚ) (i : Fin p) (j k : Fin D) :
    coeffsOf F B D M i j k = F.pre (blowupCoeffMatrix B D) (fun ab => M ab.1 ab.2) (i, j, k) := rfl

/-- The entries of the coefficient matrix: `(Bᵢ ⊗ E_{jk})((a, b), (a', b')) = Bᵢ(a, a') E_{jk}(b, b')`. -/
theorem blowupCoeffMatrix_apply (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ) (a : Fin m) (b : Fin D) (a' : Fin n)
    (b' : Fin D) (x : Fin p × Fin D × Fin D) :
    blowupCoeffMatrix B D ((a, b), (a', b')) x = B x.1 a a' * Matrix.single x.2.1 x.2.2 (1 : ℚ) b b' := rfl

/-- The coefficient matrix of an integer family with entries at most `β` is an integer matrix with entries at most `β`
(its entries are entries of the family or `0`). -/
theorem isRowScaledInt_blowupCoeffMatrix {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {β : ℕ}
    (hB : ∀ i a a', IsIntLE β (B i a a')) (D : ℕ) : IsRowScaledInt (blowupCoeffMatrix B D) β 1 := by
  refine isRowScaledInt_of_int fun ab x => ?_
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := ab
  obtain ⟨z, hz, hzb⟩ := hB x.1 a a'
  rw [blowupCoeffMatrix_apply, Matrix.single_apply]
  split_ifs
  · exact ⟨z, by rw [mul_one, hz], hzb⟩
  · exact ⟨0, by rw [mul_zero, Int.cast_zero], by rw [abs_zero]; positivity⟩

/-- The entries of the coefficient matrix of a family with entries of height at most `2 ^ h` have height at most
`2 ^ h`. -/
theorem ratHeightLE_blowupCoeffMatrix {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {h : ℕ}
    (hB : ∀ i a a', RatHeightLE h (B i a a')) (D : ℕ) (ab : (Fin m × Fin D) × (Fin n × Fin D))
    (x : Fin p × Fin D × Fin D) : RatHeightLE h (blowupCoeffMatrix B D ab x) := by
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := ab
  rw [blowupCoeffMatrix_apply, Matrix.single_apply]
  split_ifs
  · rw [mul_one]
    exact hB x.1 a a'
  · rw [mul_zero]
    exact ratHeightLE_natCast (t := 0) (Nat.zero_le _)

/-- An integer vector with entries at most `U` has common denominator `1`. -/
theorem hasCommonDen_of_isIntLE {ι : Type*} {v : ι → ℚ} {U : ℕ} (hv : ∀ i, IsIntLE U (v i)) : HasCommonDen v U 1 := by
  choose z hz hzU using hv
  exact ⟨z, 1, one_pos, le_rfl, hzU, fun i => by rw [hz, Nat.cast_one, div_one]⟩

/-- **The coefficients returned by `coeffsOf`**: if the coefficient matrix of `B` is row-scaled integral with bounds
`X, Dd` and the flattened target `M` has bounds `U, E`, then the coefficients have an integer numerator vector bounded
by `|m| D |n| D · minorPinvBound r X · Dd · U` over a common denominator at most `minorDetBound r X · E`, where `r` is
the size of the minor found (at most `p D²`). -/
theorem hasCommonDen_coeffsOf (F : MaxMinorFinder ℚ) (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ)
    (M : Matrix (Fin m × Fin D) (Fin n × Fin D) ℚ) {X Dd U E : ℕ} (hB : IsRowScaledInt (blowupCoeffMatrix B D) X Dd)
    (hM : HasCommonDen (fun ab : (Fin m × Fin D) × (Fin n × Fin D) => M ab.1 ab.2) U E) :
    HasCommonDen (fun x : Fin p × Fin D × Fin D => coeffsOf F B D M x.1 x.2.1 x.2.2)
      (m * D * (n * D) * (minorPinvBound (F.find (blowupCoeffMatrix B D)).size X * Dd * U))
      (minorDetBound (F.find (blowupCoeffMatrix B D)).size X * E) := by
  have h := F.hasCommonDen_pre (blowupCoeffMatrix B D) hB hM
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact h

/-- **The coefficients returned by `coeffsOf`, in bits**: if the coefficient matrix of `B` is row-scaled integral with
bounds `2 ^ c, 2 ^ c'` and the flattened target has bounds `2 ^ a, 2 ^ e`, the coefficients have bounds
`2 ^ (a + |m| D |n| D + c' + minorExp (p D²) c)` and `2 ^ (e + minorExp (p D²) c)`. -/
theorem hasCommonDen_coeffsOf_pow (F : MaxMinorFinder ℚ) (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ)
    (M : Matrix (Fin m × Fin D) (Fin n × Fin D) ℚ) {c c' a e : ℕ}
    (hB : IsRowScaledInt (blowupCoeffMatrix B D) (2 ^ c) (2 ^ c'))
    (hM : HasCommonDen (fun ab : (Fin m × Fin D) × (Fin n × Fin D) => M ab.1 ab.2) (2 ^ a) (2 ^ e)) :
    HasCommonDen (fun x : Fin p × Fin D × Fin D => coeffsOf F B D M x.1 x.2.1 x.2.2)
      (2 ^ (a + (m * D * (n * D) + c' + minorExp (p * (D * D)) c))) (2 ^ (e + minorExp (p * (D * D)) c)) := by
  have h := F.hasCommonDen_pre_pow (blowupCoeffMatrix B D) hB hM
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact h

/-- **`coeffsOf` for integer data**: for an integer family with entries at most `2 ^ c` and an integer target with
entries at most `2 ^ a`, the coefficients have an integer numerator vector bounded by
`2 ^ (a + |m| D |n| D + minorExp (p D²) c)` over a common denominator at most `2 ^ minorExp (p D²) c`. -/
theorem hasCommonDen_coeffsOf_of_isIntLE (F : MaxMinorFinder ℚ) (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ)
    (M : Matrix (Fin m × Fin D) (Fin n × Fin D) ℚ) {c a : ℕ} (hB : ∀ i a a', IsIntLE (2 ^ c) (B i a a'))
    (hM : ∀ x y, IsIntLE (2 ^ a) (M x y)) :
    HasCommonDen (fun x : Fin p × Fin D × Fin D => coeffsOf F B D M x.1 x.2.1 x.2.2)
      (2 ^ (a + (m * D * (n * D) + minorExp (p * (D * D)) c))) (2 ^ minorExp (p * (D * D)) c) := by
  have hB' : IsRowScaledInt (blowupCoeffMatrix B D) (2 ^ c) (2 ^ 0) := by
    rw [pow_zero]
    exact isRowScaledInt_blowupCoeffMatrix hB D
  have hM' : HasCommonDen (fun ab : (Fin m × Fin D) × (Fin n × Fin D) => M ab.1 ab.2) (2 ^ a) (2 ^ 0) := by
    rw [pow_zero]
    exact hasCommonDen_of_isIntLE fun ab => hM ab.1 ab.2
  have h := hasCommonDen_coeffsOf_pow F B D M hB' hM'
  rwa [add_zero, zero_add] at h

/-- **`coeffsOf` for a rational family**: for a family with entries of height at most `2 ^ h` (row-cleared as in
`isRowScaledInt_of_ratHeightLE`) and a target with bounds `2 ^ a, 2 ^ e`, the coefficients have bounds
`2 ^ (a + |m| D |n| D + p D² h + minorExp (p D²) ((p D² + 1) h))` and `2 ^ (e + minorExp (p D²) ((p D² + 1) h))`. -/
theorem hasCommonDen_coeffsOf_of_ratHeightLE (F : MaxMinorFinder ℚ) (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (D : ℕ)
    (M : Matrix (Fin m × Fin D) (Fin n × Fin D) ℚ) {h a e : ℕ} (hB : ∀ i a a', RatHeightLE h (B i a a'))
    (hM : HasCommonDen (fun ab : (Fin m × Fin D) × (Fin n × Fin D) => M ab.1 ab.2) (2 ^ a) (2 ^ e)) :
    HasCommonDen (fun x : Fin p × Fin D × Fin D => coeffsOf F B D M x.1 x.2.1 x.2.2)
      (2 ^ (a + (m * D * (n * D) + p * (D * D) * h + minorExp (p * (D * D)) ((p * (D * D) + 1) * h))))
      (2 ^ (e + minorExp (p * (D * D)) ((p * (D * D) + 1) * h))) := by
  have hB' := isRowScaledInt_of_ratHeightLE (ratHeightLE_blowupCoeffMatrix hB D)
  simp only [Fintype.card_prod, Fintype.card_fin] at hB'
  exact hasCommonDen_coeffsOf_pow F B D M hB' hM

/-- **The coefficients of a round** (`roundCoeffs`, the coefficients of the increment `A''` in `ℬ^{d(r+1)}`): for an
integer family with entries at most `2 ^ c` and an integer increment with entries at most `2 ^ a`, they have an
integer numerator vector bounded by `2 ^ (a + (n D)² + minorExp (p D²) c)` over a common denominator at most
`2 ^ minorExp (p D²) c`, where `D = d (r + 1)`. -/
theorem hasCommonDen_roundCoeffs_of_isIntLE (F : MaxMinorFinder ℚ)
    (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (d r : ℕ)
    (A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ) {c a : ℕ}
    (hB : ∀ i a a', IsIntLE (2 ^ c) (B i a a')) (hA : ∀ x y, IsIntLE (2 ^ a) (A'' x y)) :
    HasCommonDen (fun x : Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1)) => roundCoeffs F B d r A'' x.1 x.2.1 x.2.2)
      (2 ^ (a + (n * (d * (r + 1)) * (n * (d * (r + 1))) + minorExp (p * (d * (r + 1) * (d * (r + 1)))) c)))
      (2 ^ minorExp (p * (d * (r + 1) * (d * (r + 1)))) c) :=
  hasCommonDen_coeffsOf_of_isIntLE F B (d * (r + 1)) _ hB fun x y => by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hA _ _

end CoeffsOf

/-! ### The size hypothesis on the constructive regularity lemma -/

section RoundUpSize

variable {K : Type} [Field K]

/-- **The size hypothesis on the constructive regularity lemma** ([IQS17] Algorithm 1, line 8, which reduces the
output coefficients into a fixed set `S` of `(n d)^{O(1)}` scalars by data reduction): whenever the precondition
`rk (Σᵢ Bᵢ ⊗ Xᵢ) > (r − 1) d` of `RU.run B d r X` holds, every output coefficient is a natural number at most
`g n d r`, a bound independent of the input coefficients `X` (and of the family `B`). It is conditional because data
reduction only guarantees membership in `S` under its rank hypothesis (`dataReduce_spec`). A bound depending on the
size of `X` would compound: `reduceBlowup` feeds every output of `RU.run` back into `RU.run`, up to `D` times, so a
bound `size(out) ≤ f(size X)` gives only `f^D(size X)` (exponential in `D` for `f(s) = 2 s`); see
`reduceBlowup_isNat_le` for the bound that this hypothesis gives. -/
def RoundUpSizeBound (RU : RoundUpOpt K) (g : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) K) (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K),
    (r - 1) * d < (blowupMatrix B X).rank → ∀ i j k, ∃ t : ℕ, t ≤ g n d r ∧ (RU.run B d r X).1 i j k = t

/-- **The blow-up reduction under the size hypothesis**: on the `k × k` window space `W`, starting from a nonsingular
`Σᵢ Wᵢ ⊗ Xᵢ` (rank `k D`) whose coefficients are natural numbers at most `G`, with `g k D₀ k ≤ G` for all `D₀ < D`,
the output of `reduceBlowup` has coefficients that are natural numbers at most `G`: each iteration resets them, so
their size does not depend on the number of iterations. -/
theorem reduceBlowup_isNat_le {RU : RoundUpOpt K} {g : ℕ → ℕ → ℕ → ℕ} (hRU : RoundUpSizeBound RU g) {p k : ℕ}
    (hk : 0 < k) (W : Fin p → Matrix (Fin k) (Fin k) K) {G : ℕ} :
    ∀ (fuel D : ℕ) (X : Fin p → Matrix (Fin D) (Fin D) K), 0 < D → (blowupMatrix W X).rank = k * D →
      (∀ D₀, D₀ < D → g k D₀ k ≤ G) → (∀ i j l, ∃ t : ℕ, t ≤ G ∧ X i j l = t) →
      ∀ i j l, ∃ t : ℕ, t ≤ G ∧ (reduceBlowup RU W fuel D X).2 i j l = t
  | 0, _, _, _, _, _, hXc => hXc
  | _ + 1, 0, _, hD, _, _, _ => absurd hD (lt_irrefl 0)
  | fuel + 1, D₀ + 1, X, hD, hX, hg, hXc => by
    by_cases hlt : k + 1 < D₀ + 1
    · have heq : reduceBlowup RU W (fuel + 1) (D₀ + 1) X =
          reduceBlowup RU W fuel D₀ (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1 := by
        rw [reduceBlowup]
        exact ite_eq_left hlt
      rw [heq]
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
      refine reduceBlowup_isNat_le hRU hk W fuel D₀ _ (by omega) (le_antisymm hup hres)
        (fun D₁ h => hg D₁ (by omega)) fun i j l => ?_
      obtain ⟨t, ht, he⟩ := hRU W D₀ k _ hrest i j l
      exact ⟨t, ht.trans (hg D₀ (by omega)), he⟩
    · have heq : reduceBlowup RU W (fuel + 1) (D₀ + 1) X = ⟨D₀ + 1, X⟩ := by
        rw [reduceBlowup]
        exact ite_eq_right hlt
      rw [heq]
      exact hXc

/-- **The input of the coefficient reduction of a round, under the size hypothesis**: from rank `> r D` in `ℬ^{D}`, the
coefficients that `roundFinish` passes to `reduceCoeffs` (the output of `reduceBlowup` on the window space, started from
the output of `RU.run`) are natural numbers at most every `G` with `g n D (r + 1) ≤ G` and `g (r + 1) D₀ (r + 1) ≤ G`
for `D₀ < D`. -/
theorem roundFinish_reduceBlowup_isNat_le {RU : RoundUpOpt K} {g : ℕ → ℕ → ℕ → ℕ} (hRU : RoundUpSizeBound RU g)
    {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) K) {D : ℕ} (hD : 0 < D) (r : ℕ)
    (X₁ : Fin p → Matrix (Fin D) (Fin D) K) (h : r * D < (blowupMatrix B X₁).rank) {I J : Fin (r + 1) → Fin n}
    (hIJ : (RU.run B D (r + 1) X₁).2 = some (I, J)) {G : ℕ}
    (hG₁ : g n D (r + 1) ≤ G) (hG₂ : ∀ D₀, D₀ < D → g (r + 1) D₀ (r + 1) ≤ G) :
    ∀ i j l, ∃ t : ℕ, t ≤ G ∧
      (reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).2 i j l = t := by
  have hpre : (r + 1 - 1) * D < (blowupMatrix B X₁).rank := by simpa using h
  obtain ⟨I', J', hIJ', hw⟩ := RU.rank_window B D (r + 1) X₁ hpre
  rw [hIJ] at hIJ'
  obtain ⟨rfl, rfl⟩ : I = I' ∧ J = J' := by simpa using hIJ'
  refine reduceBlowup_isNat_le hRU (Nat.succ_pos r) _ D D _ hD hw hG₂ fun i j l => ?_
  obtain ⟨t, ht, he⟩ := hRU B D (r + 1) X₁ hpre i j l
  exact ⟨t, ht.trans hG₁, he⟩

end RoundUpSize

/-! ### The round invariant of the main loop -/

section RoundInvariant

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (F : MaxMinorFinder K) (RU : RoundUpOpt K) {p n : ℕ}

/-- **Steps 3–5 of a round reset the coefficients**: from rank `> r D` in `ℬ^{D}`, the coefficients returned by
`roundFinish` are natural numbers at most `(r + 1) D'`, where `D'` is the new blow-up size (`reduceCoeffs` with
`N = (r + 1) D'`). -/
theorem roundFinish_isNat_le (B : Fin p → Matrix (Fin n) (Fin n) K) {D : ℕ} (hD : 0 < D) (r : ℕ)
    (X₁ : Fin p → Matrix (Fin D) (Fin D) K) (h : r * D < (blowupMatrix B X₁).rank) :
    ∀ i j k, ∃ t : ℕ, t ≤ (r + 1) * (roundFinish F RU B r X₁).1 ∧ (roundFinish F RU B r X₁).2 i j k = t := by
  obtain ⟨I, J, hIJ, hw⟩ := RU.rank_window B D (r + 1) X₁ (by simpa using h)
  rw [roundFinish_eq_of_window F RU B r X₁ hIJ]
  obtain ⟨-, -, h3, -⟩ := reduceBlowup_spec RU (Nat.succ_pos r) (fun i => (B i).submatrix I J) D D _ hD hw
  have hlift : (r + 1) * (reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).1 ≤
      (blowupMatrix B (reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).2).rank := by
    rw [← h3, ← RoundUpOpt.window_eq]
    exact Matrix.rank_submatrix_le _ _ _
  exact (reduceCoeffs_spec F B _ hlift).2

/-- **A round resets the coefficients**: for `0 < d`, if a round returns the next state `(d', X')`, every coefficient
of `X'` is a natural number at most `(n + 1)(n + 2)` (it is at most `(r + 1) d'` with `r = ⌊rk A / d⌋ ≤ n` and
`d' ≤ r + 2`). -/
theorem mainRound_next_isNat_le (B : Fin p → Matrix (Fin n) (Fin n) K) {d : ℕ} (X : Fin p → Matrix (Fin d) (Fin d) K)
    (hd : 0 < d) {d' : ℕ} {X' : Fin p → Matrix (Fin d') (Fin d') K}
    (h : mainRound F RU B d X = .next d' X') : ∀ i j k, ∃ t : ℕ, t ≤ (n + 1) * (n + 2) ∧ X' i j k = t := by
  have hrk0 := F.rk_eq (blowupMatrix B X)
  have hRn : (blowupMatrix B X).rank / d ≤ n := by
    have h1 := Matrix.rank_le_card_width (blowupMatrix B X)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    exact Nat.div_le_of_le_mul (by linarith)
  unfold mainRound at h
  set R := F.rk (blowupMatrix B X) with hRdef
  rw [← hrk0] at hRn
  have hrd : R / d * d ≤ R := Nat.div_mul_le_self R d
  split at h
  · cases h
  · cases h
  · rename_i A'' hA
    cases h
    obtain ⟨hmem, hrk⟩ := incrementRank_increment F _ _ (blowupMatrix_mem_span B X) hA
    rw [← hrk0] at hrk
    have hmem' := (mem_span_blowup_blowup_iff B d (R / d + 1) A'').1 hmem
    have hX₁ := blowupMatrix_coeffsOf F B (d * (R / d + 1)) hmem'
    have hrank : R / d * (d * (R / d + 1)) < (blowupMatrix B (roundCoeffs F B d (R / d) A'')).rank := by
      rw [roundCoeffs, hX₁, Matrix.rank_reindex]
      calc R / d * (d * (R / d + 1)) = (R / d + 1) * (R / d * d) := by ring
        _ ≤ (R / d + 1) * R := Nat.mul_le_mul_left _ hrd
        _ < A''.rank := hrk
    obtain ⟨-, h2, -⟩ := roundFinish_spec F RU B (Nat.mul_pos hd (Nat.succ_pos _)) (R / d) _ hrank
    have hc := roundFinish_isNat_le F RU B (Nat.mul_pos hd (Nat.succ_pos _)) (R / d) _ hrank
    intro i j k
    obtain ⟨t, ht, he⟩ := hc i j k
    exact ⟨t, ht.trans (Nat.mul_le_mul (by omega) (by omega)), he⟩

omit [DecidableEq K] [CharZero K] in
/-- **The round invariant of the main loop**: `0 < d ≤ ⌊rk A / d⌋ + 1` for `A = Σᵢ Bᵢ ⊗ Xᵢ` (the invariant of
`mainRound_spec`), and every coefficient is a natural number at most `(n + 1)(n + 2)`. -/
def MainLoopInv (B : Fin p → Matrix (Fin n) (Fin n) K) (d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K) : Prop :=
  0 < d ∧ d ≤ (blowupMatrix B X).rank / d + 1 ∧ ∀ i j k, ∃ t : ℕ, t ≤ (n + 1) * (n + 2) ∧ X i j k = t

omit [DecidableEq K] [CharZero K] in
/-- The round invariant holds at the start `⟨1, 0⟩` of `ncCertificate`. -/
theorem mainLoopInv_init (B : Fin p → Matrix (Fin n) (Fin n) K) : MainLoopInv B 1 0 :=
  ⟨Nat.one_pos, by rw [Nat.div_one]; omega, fun _ _ _ => ⟨0, Nat.zero_le _, by rw [Nat.cast_zero]; rfl⟩⟩

/-- The round invariant is preserved by every round that returns a next state. -/
theorem mainLoopInv_next (B : Fin p → Matrix (Fin n) (Fin n) K) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) K}
    (hI : MainLoopInv B d X) {d' : ℕ} {X' : Fin p → Matrix (Fin d') (Fin d') K}
    (h : mainRound F RU B d X = .next d' X') : MainLoopInv B d' X' := by
  obtain ⟨hd, hinv, -⟩ := hI
  obtain ⟨-, -, hnext⟩ := mainRound_spec F RU B X hd hinv
  obtain ⟨h1, h2, -⟩ := hnext d' X' h
  exact ⟨h1, h2, mainRound_next_isNat_le F RU B X hd h⟩

omit [CharZero K] in
/-- The state of the main loop after `k` rounds that all returned a next state (`none` if a round before returned
`done` or `fail`). -/
def mainLoopState (B : Fin p → Matrix (Fin n) (Fin n) K) :
    ℕ → (d : ℕ) → (Fin p → Matrix (Fin d) (Fin d) K) → Option (Σ d, (Fin p → Matrix (Fin d) (Fin d) K))
  | 0, d, X => some ⟨d, X⟩
  | k + 1, d, X =>
    match mainRound F RU B d X with
    | .next d' X' => mainLoopState B k d' X'
    | _ => none

/-- **Every reached state satisfies the round invariant.** -/
theorem mainLoopInv_of_mainLoopState (B : Fin p → Matrix (Fin n) (Fin n) K) :
    ∀ (k d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K) (s : Σ d, (Fin p → Matrix (Fin d) (Fin d) K)),
      MainLoopInv B d X → mainLoopState F RU B k d X = some s → MainLoopInv B s.1 s.2
  | 0, d, X, s, hI, h => by
    rw [mainLoopState, Option.some.injEq] at h
    subst h
    exact hI
  | k + 1, d, X, s, hI, h => by
    rw [mainLoopState] at h
    split at h
    · rename_i d' X' hr
      exact mainLoopInv_of_mainLoopState B k d' X' s (mainLoopInv_next F RU B hI hr) h
    · cases h

/-- **Every state reached from the start of `ncCertificate`** (`⟨1, 0⟩`, after `k` rounds) has coefficients that are
natural numbers at most `(n + 1)(n + 2)`. -/
theorem isNat_le_of_mainLoopState (B : Fin p → Matrix (Fin n) (Fin n) K) {k : ℕ}
    {s : Σ d, (Fin p → Matrix (Fin d) (Fin d) K)} (h : mainLoopState F RU B k 1 0 = some s) :
    ∀ i j l, ∃ t : ℕ, t ≤ (n + 1) * (n + 2) ∧ s.2 i j l = t :=
  (mainLoopInv_of_mainLoopState F RU B k 1 0 s (mainLoopInv_init B) h).2.2

omit [CharZero K] in
/-- **The rounds of the main loop run on reached states**: if `mainLoop B fuel d X` returns `s`, then `s` is the state
reached after some `k < fuel` rounds, and the round on `s` returned `done`. -/
theorem exists_mainLoopState_of_mainLoop_eq_some (B : Fin p → Matrix (Fin n) (Fin n) K) :
    ∀ (fuel d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K) (s : Σ d, (Fin p → Matrix (Fin d) (Fin d) K)),
      mainLoop F RU B fuel d X = some s →
        ∃ k < fuel, mainLoopState F RU B k d X = some s ∧ mainRound F RU B s.1 s.2 = .done
  | 0, _, _, _, h => by cases h
  | fuel + 1, d, X, s, h => by
    rw [mainLoop] at h
    split at h
    · rename_i hr
      rw [Option.some.injEq] at h
      subst h
      exact ⟨0, Nat.succ_pos _, rfl, hr⟩
    · rename_i d' X' hr
      obtain ⟨k, hk, h1, h2⟩ := exists_mainLoopState_of_mainLoop_eq_some B fuel d' X' s h
      refine ⟨k + 1, by omega, ?_, h2⟩
      rw [mainLoopState, hr]
      exact h1
    · cases h

/-- **The output of `ncCertificate` satisfies the round invariant**: its coefficients are natural numbers at most
`(n + 1)(n + 2)`. -/
theorem ncCertificate_mainLoopInv (B : Fin p → Matrix (Fin n) (Fin n) K)
    {s : Σ d, (Fin p → Matrix (Fin d) (Fin d) K)} (h : ncCertificate F RU B = some s) : MainLoopInv B s.1 s.2 := by
  obtain ⟨k, -, hk, -⟩ := exists_mainLoopState_of_mainLoop_eq_some F RU B (n + 1) 1 0 s h
  exact mainLoopInv_of_mainLoopState F RU B k 1 0 s (mainLoopInv_init B) hk

end RoundInvariant

/-! ### Entries of the blow-up matrices of the main loop over `ℚ` -/

section LoopEntries

variable {p n : ℕ}

/-- **The blow-up matrix at the start of a round**: for an integer family with entries at most `β`, under the round
invariant, `Σᵢ Bᵢ ⊗ Xᵢ` is an integer matrix with entries at most `p β (n + 1)(n + 2)`. -/
theorem isIntLE_blowupMatrix_of_mainLoopInv (B : Fin p → Matrix (Fin n) (Fin n) ℚ) {β : ℕ}
    (hB : ∀ i a a', IsIntLE β (B i a a')) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv B d X)
    (x y : Fin n × Fin d) : IsIntLE (p * (β * ((n + 1) * (n + 2)))) (blowupMatrix B X x y) := by
  refine isIntLE_blowupMatrix B X hB (fun i j k => ?_) x y
  obtain ⟨t, ht, he⟩ := hI.2.2 i j k
  rw [he]
  exact isIntLE_natCast ht

/-- **The blow-up matrix at the start of a round, rational family**: for a family with entries of height at most
`2 ^ h`, under the round invariant, the entries of `Σᵢ Bᵢ ⊗ Xᵢ` have height at most
`2 ^ (p (h + size ((n + 1)(n + 2)) + 1))`. -/
theorem ratHeightLE_blowupMatrix_of_mainLoopInv (B : Fin p → Matrix (Fin n) (Fin n) ℚ) {h : ℕ}
    (hB : ∀ i a a', RatHeightLE h (B i a a')) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv B d X) (x y : Fin n × Fin d) :
    RatHeightLE (p * (h + Nat.size ((n + 1) * (n + 2)) + 1)) (blowupMatrix B X x y) := by
  refine ratHeightLE_blowupMatrix B X hB (fun i j k => ?_) x y
  obtain ⟨t, ht, he⟩ := hI.2.2 i j k
  rw [he]
  exact (isIntLE_natCast ht).ratHeightLE

/-- **Everything the Bareiss finder stores while testing the rank at the start of a round**: for an integer family
with entries at most `β`, under the round invariant, every number stored by `MaxMinorFinder.bareiss` on
`Σᵢ Bᵢ ⊗ Xᵢ` has bit length at most `bareissBits (n d) (n d) (size (p β (n + 1)(n + 2)))`
(`finEnum_card_fin_prod`: `FinEnum.card (Fin n × Fin d) = n d`). -/
theorem bareissElimCols_size_le_of_mainLoopInv (B : Fin p → Matrix (Fin n) (Fin n) ℚ) {β : ℕ}
    (hB : ∀ i a a', IsIntLE β (B i a a')) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv B d X)
    {k : ℕ} (hk : k ≤ n * d) :
    (∀ (i j : Fin (n * d)),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable (blowupMatrix B X))) k).table.entry i j).natAbs.size ≤
        bareissBits (n * d) (n * d) (Nat.size (p * (β * ((n + 1) * (n + 2)))))) ∧
      (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable (blowupMatrix B X))) k).pivotDet.natAbs.size ≤
        bareissBits (n * d) (n * d) (Nat.size (p * (β * ((n + 1) * (n + 2))))) := by
  obtain ⟨h1, h2, -, -⟩ := bareissElimCols_size_le_of_isIntLE (blowupMatrix B X)
    (isIntLE_blowupMatrix_of_mainLoopInv B hB hI) (k := k) (by rw [finEnum_card_fin_prod]; exact hk)
  rw [finEnum_card_fin_prod] at h1 h2
  exact ⟨h1, h2⟩

/-- **The zero-padded integer family** `squarePad A` on which the main loop runs for a rectangular integer family `A`
with entries at most `β` is an integer family with entries at most `β`. -/
theorem isIntLE_squarePad {m n' : ℕ} (A : Fin p → Matrix (Fin m) (Fin n') ℤ) {β : ℕ} (hA : ∀ g i j, |A g i j| ≤ β)
    (g : Fin p) (x y : Fin (m + n')) : IsIntLE β (squarePad A g x y) := by
  rw [squarePad, Matrix.reindex_apply, Matrix.submatrix_apply, padMatrix]
  rcases (finSumFinEquiv.symm x : Fin m ⊕ Fin n') with i | i <;>
    rcases ((finSumFinEquiv.trans (finCongr (Nat.add_comm n' m))).symm y : Fin n' ⊕ Fin m) with j | j
  · exact ⟨A g i j, by rw [Matrix.fromBlocks_apply₁₁, castQ, Matrix.map_apply], hA g i j⟩
  · exact ⟨0, by rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Int.cast_zero], by rw [abs_zero]; positivity⟩
  · exact ⟨0, by rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Int.cast_zero], by rw [abs_zero]; positivity⟩
  · exact ⟨0, by rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Int.cast_zero], by rw [abs_zero]; positivity⟩

end LoopEntries

end ShortestVectorLIP.ShrunkSubspace
