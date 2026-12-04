import ShortestVectorLIP.Final
import ShortestVectorLIP.Cost.ShellStepClosed

/-!
# The cost bound of the final theorem from a bound on the executed transitions

`Final.lean` reduces Theorem 1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry
of Shortest Vectors* on the word RAM (`CompactLatticeIsomorphismTheorem`) to `RemainingCodes h`,
whose cost part `CostBound h K c k` asks, on every instance with `n = n'` and positive definite
Gram matrices and at every width `w ≥ k (n + ⌊log₂ b⌋ + 1)`, for `2 ≤ w`, `Fits w lipAlloc` and
`lipTime ≤ 2^{c n} (b + 1)^c` (Theorem 1's running time `2^{O(n)} poly(b)`). This file reduces
`CostBound` to **one hypothesis on the executed transitions** of the driver (Theorem 3):
`TransitionBound h K a w B` (every start and every resume transition of the executed recursion of
`lipF` costs at most `B` in `TopLevelW.lipCode … (K.subCodes a)`) with
`B = 2^{E (n + 1)} (b + 1)^E`. Everything else in `lipTime` and `lipAlloc` is bounded here.

## The terms of `lipTime` and `lipAlloc`

* **The input** (`TopW.frontTime`, `TopW.frontAlloc`, `fuelBound`): `Instance.n_le_bits`,
  `Instance.n'_le_bits` (one framed row per index of each matrix), so the front costs at most
  `300 (b + 1)²` instructions and `40 (b + 1)²` cells, and the fuel `6 n + 2 ≤ 8 (b + 1)`.
* **The size measure.** The uniform bounds of Lemma 20 and Theorem 3 (`Cost/LatticeStepBounds`,
  `Cost/ShellStepBounds`, `Cost/LatticeStepClosed`) are stated for a bound `b₀ ≥ 2` of the heights
  `ht` of the entries of `G`, `G'`, in the form `2^{E₀ (n + n' + c + 1)} (b₀ + 1)^{E₀}`. An entry's
  height is at most the length of its encoding (`Instance.ht_G_le_bits`,
  `Instance.ht_G'_le_bits`); the instance with `n = n' = 0` has `b = 1`, so the height bound used is
  `Instance.entryHt a = b + 1 ≥ 2`. The conversion of the delivered form into
  `2^{E (n + 1)} (b + 1)^E` with `E = E₀ (c + 2)` (for `n = n'`) is
  `FinalCost.entryHtForm_le_expPolyBound` and `TransitionBound.of_entryHt`.
* **The driver** (`MachineDriver.time`, `MachineDriver.alloc` at the gas
  `lipGas n = 2 · 2^{2^199 n}` and the initial configuration `initCfg` of `lipTime`, which are
  those of `TopLevelW.time_lipCode_le`, `alloc_lipCode_le` and of
  `ShellStepBounds.time_lipCode_le_of_pointFilterTimeLeAll`): `2 · 2^{2^199 n} (B + 34) + 10`
  instructions and `2 · 2^{2^199 n} (B + 3)` cells (`FinalCost.driverTime_le`,
  `FinalCost.driverAlloc_le`).
* **The answer conversion** (`ToAnswerW.time` on the answer `lipAns` of the top-level call): the
  answer is that of the root of the executed recursion, so Lemma 20 for answers applies
  (`lipAnswerBounds_of_lipExecCall` at `Machine.ExecCall.root`): rank `n`, at most `2 n²`
  generators, and every entry of height at most `2^22 ((n + n') 2^n)^32 (lipCallHt c n n' b₀ + 1)
  ≤ 2^{(2000 (c + 2) + 88) (n + 1)} (b + 1)^{…}` (`lipCallHt_add_one_le`). The rebasing onto the
  standard basis (`RebaseW`) is charged at these heights (`ratBits ≤ 2 ht`) through
  `RebaseW.time_mono`, `RebaseW.alloc_mono` and a closed form `rebase_closedForm`
  (`RebaseW.time x … x + RebaseW.alloc x … x ≤ A (x + 1)^e`, from the growth lemmas
  `RebaseW.time_polyB`, `RebaseW.alloc_polyB` of `Cost/PolyB/ShellCosets.lean`):
  `FinalCost.toAnswerTime_le`.
* **The printer** (`PrintAnswer.time L = 64 L + 80`, `PrintAnswer.alloc L = 2 L + 4`): the answer
  is correct (`CitedResults.isCompactIso_lipF`), so `U ∈ Iso(G, G')` and the generators lie in
  `Aut(G)`; the entries of such isometries satisfy `M_kj² ≤ (Q⁻¹)_kk P_jj` (Cauchy–Schwarz against
  the dual basis, `answerHt_sq_apply_le`) and Cramer's bound, so `|M_kj| ≤ 2^{cramerExp m b₀ + b₀}`
  (`FinalCost.natAbs_le_of_transpose_mul_mul`); with at most `2 n²` generators
  (`FinalCost.length_of_toAnswerF_eq_some`), the output has at most `200 (b + 1)^8` bits
  (`FinalCost.length_encAnswer_le`).

## The width

`Fits w v` is `v < 2^w`. A bound `2^{e (n + 1)} (b + 1)^e` (`FinalCost.expPolyBound e n b`) is
below `2^{(2 e + 1) n} (b + 1)^{2 e + 1}` for `b ≥ 1` (`FinalCost.expPolyBound_lt`), which is at
most `2^w` at every `w ≥ logWidth (2 e + 1) (2ⁿ b)` (`FinalCost.two_pow_mul_succ_pow_le_two_pow`,
using `⌊log₂ (2ⁿ b)⌋ ≥ n + ⌊log₂ b⌋`; `Instance.succ_bits_pow_le_two_pow` alone does not give the
factor `2^{k n}`). The same width gives `2 ≤ w`.

## Main results

* `TransitionBound h K a w B`, `TransitionBound.mono`, `TransitionBound.of_cases` (from the four
  kinds of transitions: lattice and shell starts, lattice and shell resumes),
  `TransitionBound.of_entryHt`, and `TransitionBound.of_pointFilterTimeLeAll` (the bound of
  `Cost/ShellStepClosed.lean`: `2^{E (n + n' + c + 1)} (b₀ + 1)^E + (n + 1) PB + 2 B4 + 2 B5` under
  `PointFilterTimeLeAll` and `SubTimeLe`).
* **`costBound_of_transitionBound h K E hB : CostBound h K (2 M) (2 M + 1)`** with
  `M = FinalCost.finalExp h.SO.c E = 2^199 + E + FinalCost.toAnswerExp h.SO.c + 30`, for
  `hB : ∀ a, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w, 2 ≤ w →
  TransitionBound h K a w (2^{E (n + 1)} (b + 1)^E)`.
* `costBound_of_entryHtBound` (the same from bounds `2^{E₀ (n + n' + c + 1)} (b₀ + 1)^{E₀}` at
  `b₀ = b + 1`), **`costBound_of_pointFilterTimeLeAll`** (the same from the hypotheses of
  `ShellStepBounds.time_lipCode_le_closedForm`: a point filter bound `PB` and bounds `B4`, `B5` for
  Steps 4 and 5 with `(n + 1) PB + 2 B4 + 2 B5 ≤ 2^{E₁ (n + n' + c + 1)} (b₀ + 1)^{E₁}`),
  `RemainingCodes.ofTransitionBound`, `compactLatticeIsomorphismTheorem_of_transitionBound`.
* `FinalCost.lipTime_le`, `FinalCost.lipAlloc_le`: `lipTime`, `lipAlloc` at most
  `expPolyBound (finalExp c E) n b` under the hypothesis.

## Notes

* The exponent depends on `E`, on the constant `c = h.SO.c` of the [FSG23] code (through the
  heights of the answer) and on the constants `rebaseConst`, `rebaseExp` of the closed form of the
  rebasing (read off the proof of the existential statement `rebase_closedForm` by
  `extract_witness`, `Tools/ExtractWitness.lean`, so that they are computable); the summand `2^199` comes from the node bound `2^{2^199 n}` of the
  executed call tree (`Cost/MachineGas.lean`).
* No existing file is changed.
-/

namespace ShortestVectorLIP

open Turing.MultiTapeTM

/-! ### The size of an instance -/

namespace FinalCost

/-- A list has at most as many elements as its encoding has bits. -/
theorem length_le_length_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The encoding of an element of a list is at most as long as that of the list. -/
theorem length_le_length_encList_of_mem {α : Type*} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · omega
    · have := ih h
      omega

/-- The height of a rational is at most the length of its encoding
(`(encRat q).length = 2 size |p| + size q + 3` for `q = p / q'` in lowest terms). -/
theorem ht_le_length_encRat (q : ℚ) : ht q ≤ (encRat q).length := by
  rw [length_encRat, ht_le_iff]
  set s₁ := q.num.natAbs.size
  set s₂ := q.den.size
  have h1 : q.num.natAbs < 2 ^ s₁ := Nat.lt_size_self _
  have h2 : q.den < 2 ^ s₂ := Nat.lt_size_self _
  have h1' : 2 ^ s₁ ≤ 2 ^ (s₁ + s₂) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2' : 2 ^ s₂ ≤ 2 ^ (s₁ + s₂) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (s₁ + s₂ + 1) ≤ 2 ^ (2 * s₁ + s₂ + 3) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (s₁ + s₂ + 1) = 2 * 2 ^ (s₁ + s₂) := by rw [pow_succ]; ring
  have h5 : 1 ≤ 2 ^ (s₁ + s₂) := Nat.one_le_two_pow
  have hm : max q.num.natAbs q.den < 2 ^ (s₁ + s₂) := max_lt (by omega) (by omega)
  omega

/-- The dimension of a square matrix is at most the length of its encoding (one framed row per
index). -/
theorem dim_le_length_encSquareRat (m : ℕ) (M : Matrix (Fin m) (Fin m) ℚ) :
    m ≤ (encSquareRat ⟨m, M⟩).length := by
  have h := length_le_length_encList (encList encRat) (matrixRows M)
  have hlen : (matrixRows M).length = m := by simp [matrixRows]
  rw [hlen] at h
  exact h

/-- The height of an entry of a square matrix is at most the length of its encoding. -/
theorem ht_le_length_encSquareRat (m : ℕ) (M : Matrix (Fin m) (Fin m) ℚ) (i j : Fin m) :
    ht (M i j) ≤ (encSquareRat ⟨m, M⟩).length := by
  have hrow : List.ofFn (M i) ∈ matrixRows M := by
    simp only [matrixRows, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hent : M i j ∈ List.ofFn (M i) := by simp
  calc ht (M i j) ≤ (encRat (M i j)).length := ht_le_length_encRat _
    _ ≤ (encList encRat (List.ofFn (M i))).length := length_le_length_encList_of_mem _ hent
    _ ≤ (encList (encList encRat) (matrixRows M)).length := length_le_length_encList_of_mem _ hrow

end FinalCost

/-- **The source rank is at most the input length**: `n ≤ b`. -/
theorem Instance.n_le_bits (a : Instance) : a.n ≤ a.bits :=
  (FinalCost.dim_le_length_encSquareRat a.n a.G).trans
    (length_le_encPair_left encSquareRat encSquareRat (⟨a.n, a.G⟩, ⟨a.n', a.G'⟩))

/-- **The target rank is at most the input length**: `n' ≤ b`. -/
theorem Instance.n'_le_bits (a : Instance) : a.n' ≤ a.bits :=
  (FinalCost.dim_le_length_encSquareRat a.n' a.G').trans
    (length_le_encPair_right encSquareRat encSquareRat (⟨a.n, a.G⟩, ⟨a.n', a.G'⟩))

/-- **The entries of `G` have height at most the input length**: `ht (G i j) ≤ b`. -/
theorem Instance.ht_G_le_bits (a : Instance) (i j : Fin a.n) : ht (a.G i j) ≤ a.bits :=
  (FinalCost.ht_le_length_encSquareRat a.n a.G i j).trans
    (length_le_encPair_left encSquareRat encSquareRat (⟨a.n, a.G⟩, ⟨a.n', a.G'⟩))

/-- **The entries of `G'` have height at most the input length**: `ht (G' i j) ≤ b`. -/
theorem Instance.ht_G'_le_bits (a : Instance) (i j : Fin a.n') : ht (a.G' i j) ≤ a.bits :=
  (FinalCost.ht_le_length_encSquareRat a.n' a.G' i j).trans
    (length_le_encPair_right encSquareRat encSquareRat (⟨a.n, a.G⟩, ⟨a.n', a.G'⟩))

/-- **The entry height bound of an instance** used to apply the uniform bounds of Lemma 20 and
Theorem 3 (stated for `b₀ ≥ 2` bounding the heights of the entries of `G`, `G'`): `b + 1`. -/
def Instance.entryHt (a : Instance) : ℕ := a.bits + 1

/-- `2 ≤ b + 1` (`b ≥ 1`, `Instance.bits_pos`). -/
theorem Instance.two_le_entryHt (a : Instance) : 2 ≤ a.entryHt := by
  have := a.bits_pos
  unfold Instance.entryHt
  omega

/-- The entries of `G` have height at most `b + 1`. -/
theorem Instance.ht_G_le_entryHt (a : Instance) (i j : Fin a.n) : ht (a.G i j) ≤ a.entryHt :=
  (a.ht_G_le_bits i j).trans (Nat.le_succ _)

/-- The entries of `G'` have height at most `b + 1`. -/
theorem Instance.ht_G'_le_entryHt (a : Instance) (i j : Fin a.n') : ht (a.G' i j) ≤ a.entryHt :=
  (a.ht_G'_le_bits i j).trans (Nat.le_succ _)

/-! ### The single-exponential form `2^{e (n + 1)} (b + 1)^e` -/

namespace FinalCost

/-- **The single-exponential form** of the cost bounds: `2^{e (n + 1)} (b + 1)^e`. -/
def expPolyBound (e n b : ℕ) : ℕ := 2 ^ (e * (n + 1)) * (b + 1) ^ e

/-- `expPolyBound` is positive. -/
theorem expPolyBound_pos (e n b : ℕ) : 0 < expPolyBound e n b :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _))

/-- `1 ≤ expPolyBound e n b`. -/
theorem one_le_expPolyBound (e n b : ℕ) : 1 ≤ expPolyBound e n b :=
  expPolyBound_pos e n b

/-- `expPolyBound` grows with the exponent. -/
theorem expPolyBound_mono {e e' : ℕ} (h : e ≤ e') (n b : ℕ) :
    expPolyBound e n b ≤ expPolyBound e' n b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h))
    (Nat.pow_le_pow_right (Nat.succ_pos _) h)

/-- `expPolyBound` is multiplicative in the exponent. -/
theorem expPolyBound_add (e e' n b : ℕ) :
    expPolyBound (e + e') n b = expPolyBound e n b * expPolyBound e' n b := by
  unfold expPolyBound
  rw [add_mul, pow_add, pow_add]
  ring

/-- `2^e ≤ expPolyBound e n b`. -/
theorem two_pow_le_expPolyBound (e n b : ℕ) : 2 ^ e ≤ expPolyBound e n b :=
  calc 2 ^ e ≤ 2 ^ (e * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _
        (Nat.succ_pos _))
    _ ≤ expPolyBound e n b := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

/-- `2^x ≤ expPolyBound e n b` for `x ≤ e (n + 1)`. -/
theorem two_pow_le_expPolyBound_of_le {x e n b : ℕ} (h : x ≤ e * (n + 1)) :
    2 ^ x ≤ expPolyBound e n b :=
  (Nat.pow_le_pow_right (by norm_num) h).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))

/-- `2 ≤ expPolyBound 1 n b`. -/
theorem two_le_expPolyBound_one (n b : ℕ) : 2 ≤ expPolyBound 1 n b := by
  have := two_pow_le_expPolyBound 1 n b
  rwa [pow_one] at this

/-- A constant `A` is at most `expPolyBound A n b`. -/
theorem le_expPolyBound (A n b : ℕ) : A ≤ expPolyBound A n b :=
  Nat.lt_two_pow_self.le.trans (two_pow_le_expPolyBound A n b)

/-- `b + 1 ≤ expPolyBound 1 n b`. -/
theorem succ_le_expPolyBound_one (n b : ℕ) : b + 1 ≤ expPolyBound 1 n b := by
  unfold expPolyBound
  rw [one_mul, pow_one]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- `2^{n + 1} ≤ expPolyBound 1 n b`. -/
theorem two_pow_le_expPolyBound_one (n b : ℕ) : 2 ^ (n + 1) ≤ expPolyBound 1 n b := by
  unfold expPolyBound
  rw [one_mul, pow_one]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Products: `x y ≤ expPolyBound (e + e') n b`. -/
theorem mul_le_expPolyBound {x y e e' n b : ℕ} (hx : x ≤ expPolyBound e n b)
    (hy : y ≤ expPolyBound e' n b) : x * y ≤ expPolyBound (e + e') n b := by
  rw [expPolyBound_add]
  exact Nat.mul_le_mul hx hy

/-- Sums: `x + y ≤ expPolyBound (e + 1) n b`. -/
theorem add_le_expPolyBound {x y e n b : ℕ} (hx : x ≤ expPolyBound e n b)
    (hy : y ≤ expPolyBound e n b) : x + y ≤ expPolyBound (e + 1) n b := by
  have h2 : 2 ≤ expPolyBound 1 n b := by
    have := two_pow_le_expPolyBound 1 n b
    rw [pow_one] at this
    exact this
  rw [expPolyBound_add]
  calc x + y ≤ expPolyBound e n b * 2 := by omega
    _ ≤ expPolyBound e n b * expPolyBound 1 n b := Nat.mul_le_mul_left _ h2

/-- Constant multiples: `A x ≤ expPolyBound (e + A) n b`. -/
theorem const_mul_le_expPolyBound {x e : ℕ} (A : ℕ) {n b : ℕ} (hx : x ≤ expPolyBound e n b) :
    A * x ≤ expPolyBound (e + A) n b := by
  rw [mul_comm]
  exact mul_le_expPolyBound hx (le_expPolyBound A n b)

/-- Polynomials: `A (b + 1)^k ≤ expPolyBound e n b` for `A ≤ 2^e` and `k ≤ e`. -/
theorem const_mul_pow_le_expPolyBound {A k e n b : ℕ} (hA : A ≤ 2 ^ e) (hk : k ≤ e) :
    A * (b + 1) ^ k ≤ expPolyBound e n b :=
  calc A * (b + 1) ^ k ≤ 2 ^ (e * (n + 1)) * (b + 1) ^ e :=
        Nat.mul_le_mul (hA.trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
    _ = expPolyBound e n b := rfl

/-- Powers: `x^k ≤ expPolyBound (e k) n b`. -/
theorem pow_le_expPolyBound {x e n b : ℕ} (hx : x ≤ expPolyBound e n b) (k : ℕ) :
    x ^ k ≤ expPolyBound (e * k) n b := by
  induction k with
  | zero => simpa using one_le_expPolyBound 0 n b
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_le_expPolyBound ih hx

/-- **The form of `CostBound`**: for `b ≥ 1`, `expPolyBound e n b ≤ 2^{2 e n} (b + 1)^{2 e}`. -/
theorem expPolyBound_le_costForm {e n b : ℕ} (hb : 1 ≤ b) :
    expPolyBound e n b ≤ 2 ^ (2 * e * n) * (b + 1) ^ (2 * e) := by
  unfold expPolyBound
  have h1 : 2 ^ e ≤ (b + 1) ^ e := Nat.pow_le_pow_left (by omega) e
  calc 2 ^ (e * (n + 1)) * (b + 1) ^ e = 2 ^ (e * n) * 2 ^ e * (b + 1) ^ e := by
        rw [Nat.mul_succ, pow_add]
    _ ≤ 2 ^ (e * n) * (b + 1) ^ e * (b + 1) ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = 2 ^ (e * n) * (b + 1) ^ (2 * e) := by rw [mul_assoc, ← pow_add, two_mul]
    _ ≤ 2 ^ (2 * e * n) * (b + 1) ^ (2 * e) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-- **Strictly below the word size**: for `b ≥ 1`,
`expPolyBound e n b < 2^{(2 e + 1) n} (b + 1)^{2 e + 1}`. -/
theorem expPolyBound_lt {e n b : ℕ} (hb : 1 ≤ b) :
    expPolyBound e n b < 2 ^ ((2 * e + 1) * n) * (b + 1) ^ (2 * e + 1) := by
  have h1 := expPolyBound_le_costForm (e := e) (n := n) hb
  have h2 : 2 ^ (2 * e * n) ≤ 2 ^ ((2 * e + 1) * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have h3 : (b + 1) ^ (2 * e) < (b + 1) ^ (2 * e + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  calc expPolyBound e n b ≤ 2 ^ (2 * e * n) * (b + 1) ^ (2 * e) := h1
    _ < 2 ^ ((2 * e + 1) * n) * (b + 1) ^ (2 * e + 1) :=
        Nat.mul_lt_mul_of_le_of_lt h2 h3 (Nat.two_pow_pos _)

/-- **The word size**: at every width `w ≥ logWidth k (2ⁿ b)` with `b ≥ 1`,
`2^{k n} (b + 1)^k ≤ 2^w`. -/
theorem two_pow_mul_succ_pow_le_two_pow {k n b w : ℕ} (hb : 1 ≤ b)
    (hw : Cslib.WordRAM.logWidth k (2 ^ n * b) ≤ w) : 2 ^ (k * n) * (b + 1) ^ k ≤ 2 ^ w := by
  have hlog : n + Nat.log 2 b ≤ Nat.log 2 (2 ^ n * b) := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have hb1 : b + 1 ≤ 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  calc 2 ^ (k * n) * (b + 1) ^ k ≤ 2 ^ (k * n) * (2 ^ (Nat.log 2 b + 1)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb1 k)
    _ = 2 ^ (k * (n + Nat.log 2 b + 1)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (k * (Nat.log 2 (2 ^ n * b) + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 2 ^ w := by
        unfold Cslib.WordRAM.logWidth at hw
        exact Nat.pow_le_pow_right (by norm_num) hw

end FinalCost

/-! ### The rebasing of the answer conversion in closed form

The answer conversion `ToAnswerW` rebases the answer of the top-level call onto the standard basis
(`RebaseW`). Its cost functions are polynomial in all parameters (`RebaseW.time_polyB`,
`RebaseW.alloc_polyB` of `Cost/PolyB/ShellCosets.lean`). -/

namespace FinalCost

open WordRAM

/-- **The rebasing in closed form**: there are `A`, `e` with
`RebaseW.time x … x + RebaseW.alloc x … x ≤ A (x + 1)^e` for all `x` (all seven parameters equal to
`x`; the cost functions are monotone in each, `RebaseW.time_mono`, `RebaseW.alloc_mono`). -/
theorem rebase_closedForm : ∃ A e : ℕ, ∀ x : ℕ,
    RebaseW.time x x x x x x x + RebaseW.alloc x x x x x x x ≤ A * (x + 1) ^ e := by
  have hx : PolyB (id : SizeFun ℕ) (fun x => x) := PolyB.of_le_size fun _ => le_rfl
  have h : PolyB (id : SizeFun ℕ)
      (fun x => RebaseW.time x x x x x x x + RebaseW.alloc x x x x x x x) :=
    PolyB.add (RebaseW.time_polyB hx hx hx hx hx hx hx) (RebaseW.alloc_polyB hx hx hx hx hx hx hx)
  obtain ⟨A, e, hA⟩ := h
  exact ⟨A, e, fun x => hA x⟩

/-- The constant `A` of the closed form of the rebasing: the first witness of `rebase_closedForm`,
read off its proof by `extract_witness` (a computable term); `rebaseConst_spec` is the rest of the
statement. -/
extract_witness rebaseConst := rebase_closedForm

/-- The exponent `e` of the closed form of the rebasing: the witness of `rebaseConst_spec`, read off
its proof by `extract_witness` (a computable term); `rebaseExp_spec` is the bound. -/
extract_witness rebaseExp := rebaseConst_spec

/-- The rebasing in closed form, with the named constants. -/
theorem rebase_le (x : ℕ) :
    RebaseW.time x x x x x x x + RebaseW.alloc x x x x x x x ≤ rebaseConst * (x + 1) ^ rebaseExp :=
  rebaseExp_spec x

end FinalCost

/-! ### The input side -/

namespace FinalCost

open WordRAM WordRAM.TopLevelW

/-- **The front of the top-level program** (parsing, environment, input bases, request):
`frontTime a ≤ 300 (b + 1)²`. -/
theorem frontTime_le (a : Instance) : TopW.frontTime a ≤ 300 * (a.bits + 1) ^ 2 := by
  have hn := a.n_le_bits
  have hn' := a.n'_le_bits
  have h1 : a.n * a.n ≤ a.bits * a.bits := Nat.mul_le_mul hn hn
  have h2 : a.n' * a.n' ≤ a.bits * a.bits := Nat.mul_le_mul hn' hn'
  unfold TopW.frontTime ParseInstance.time UnitBasisW.time GLOneW.time ColsOfIntW.time
  nlinarith

/-- **The cells of the front**: `frontAlloc a ≤ 40 (b + 1)²`. -/
theorem frontAlloc_le (a : Instance) : TopW.frontAlloc a ≤ 40 * (a.bits + 1) ^ 2 := by
  have hn := a.n_le_bits
  have hn' := a.n'_le_bits
  have h1 : a.n * a.n ≤ a.bits * a.bits := Nat.mul_le_mul hn hn
  have h2 : a.n' * a.n' ≤ a.bits * a.bits := Nat.mul_le_mul hn' hn'
  unfold TopW.frontAlloc ParseInstance.alloc UnitBasisW.alloc GLOneW.alloc ColsOfIntW.alloc
  nlinarith

/-- **The fuel of the top-level request**: `fuelBound n = 6 n + 2 ≤ 8 (b + 1)`. -/
theorem fuelBound_le (a : Instance) : fuelBound a.n ≤ 8 * (a.bits + 1) := by
  have hn := a.n_le_bits
  unfold fuelBound
  omega

/-- `frontTime a ≤ expPolyBound 9 n b` (`300 ≤ 2⁹`). -/
theorem frontTime_le_expPolyBound (a : Instance) :
    TopW.frontTime a ≤ expPolyBound 9 a.n a.bits :=
  (frontTime_le a).trans (const_mul_pow_le_expPolyBound (by norm_num) (by norm_num))

/-- `frontAlloc a ≤ expPolyBound 6 n b` (`40 ≤ 2⁶`). -/
theorem frontAlloc_le_expPolyBound (a : Instance) :
    TopW.frontAlloc a ≤ expPolyBound 6 a.n a.bits :=
  (frontAlloc_le a).trans (const_mul_pow_le_expPolyBound (by norm_num) (by norm_num))

/-- `fuelBound n ≤ expPolyBound 4 n b` (`8 ≤ 2⁴`). -/
theorem fuelBound_le_expPolyBound (a : Instance) :
    fuelBound a.n ≤ expPolyBound 4 a.n a.bits := by
  refine (fuelBound_le a).trans ?_
  have h := const_mul_pow_le_expPolyBound (n := a.n) (b := a.bits) (A := 8) (k := 1) (e := 4)
    (by norm_num) (by norm_num)
  rw [pow_one] at h
  exact h

end FinalCost

/-! ### The hypothesis on the executed transitions -/

section Transitions

open WordRAM Algorithm

/-- **A bound `B` on every executed transition** of the final code on the instance `a` at the
width `w`: in `TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)` (the transition
code of `lipF` with the codes `K` of Steps 4 and 5), every start transition `startTime w r'` of a
started request (`LipExecStart … r'`) and every resume transition `resumeTime w s a'` of a resume
triple (`LipExecResume … r'' s a'`) of the executed recursion of `lipF` costs at most `B`
instructions. These are the hypotheses of `TopLevelW.time_lipCode_le`. -/
def TransitionBound (h : CitedResults) (K : StepCodes h) (a : Instance) (w B : ℕ) : Prop :=
  (∀ r', LipExecStart h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' r' →
    (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)).startTime w r' ≤ B) ∧
  (∀ r'' s a', LipExecResume h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G'
      r'' s a' →
    (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)).resumeTime w s a' ≤ B)

variable {h : CitedResults} {K : StepCodes h} {a : Instance} {w B : ℕ}

/-- `TransitionBound` is monotone in the bound. -/
theorem TransitionBound.mono {B' : ℕ} (hB : TransitionBound h K a w B) (hBB : B ≤ B') :
    TransitionBound h K a w B' :=
  ⟨fun r' hr => (hB.1 r' hr).trans hBB, fun r'' s a' hr => (hB.2 r'' s a' hr).trans hBB⟩

/-- **`TransitionBound` from the four kinds of transitions**: the starts of lattice requests and of
shell requests, and the resumes of suspended lattice steps (`Sum.inl s`) and of suspended shell
steps (`Sum.inr st`), the forms in which `Cost/LatticeStepClosed.lean` and
`Cost/ShellStepBounds2.lean` deliver their bounds. -/
theorem TransitionBound.of_cases
    (hsl : ∀ (C : List (Vec a.n)) (C' : List (Vec a.n')),
      LipExecStart h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G'
        (.lattice C C') →
      (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)).startTime w
        (.lattice C C') ≤ B)
    (hss : ∀ (D : ℕ) (X : List (Vec a.n)) (ρ : ℚ) (X' : List (Vec a.n')) (ρ' : ℚ),
      LipExecStart h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G'
        (.shell D X ρ X' ρ') →
      (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)).startTime w
        (.shell D X ρ X' ρ') ≤ B)
    (hrl : ∀ (r'' : Req a.n a.n') (s : LatticeCoState a.n a.n') (a' : Ans a.n a.n'),
      LipExecResume h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' r''
        (Sum.inl s) a' →
      (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)).resumeTime w
        (Sum.inl s) a' ≤ B)
    (hrs : ∀ (r'' : Req a.n a.n')
      (st : Step3CoState a.n a.n' ⊕ (step4Co h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O) a.G a.G').σ ⊕
        (step5Co h.PF h.MO (LatticeCoW.hermiteOf h.O) a.G a.G').σ) (a' : Ans a.n a.n'),
      LipExecResume h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' r''
        (Sum.inr st) a' →
      (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)).resumeTime w
        (Sum.inr st) a' ≤ B) :
    TransitionBound h K a w B := by
  refine ⟨fun r' hr => ?_, fun r'' s a' hr => ?_⟩
  · cases r' with
    | lattice C C' => exact hsl C C' hr
    | shell D X ρ X' ρ' => exact hss D X ρ X' ρ' hr
  · rcases s with s | st
    · exact hrl r'' s a' hr
    · exact hrs r'' st a' hr

/-- **The conversion of the delivered bounds** (arithmetic): with `b₀ = b + 1`,
`2^{E₀ (n + n + c + 1)} (b₀ + 1)^{E₀} ≤ 2^{E₀ (c + 2) (n + 1)} (b + 1)^{E₀ (c + 2)}`. -/
theorem FinalCost.entryHt_form_le (E₀ c n b : ℕ) :
    2 ^ (E₀ * (n + n + c + 1)) * (b + 1 + 1) ^ E₀ ≤
      2 ^ (E₀ * (c + 2) * (n + 1)) * (b + 1) ^ (E₀ * (c + 2)) := by
  have h1 : (b + 1 + 1) ^ E₀ ≤ 2 ^ E₀ * (b + 1) ^ E₀ := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) E₀
  have h2 : E₀ * (n + n + c + 1) + E₀ ≤ E₀ * (c + 2) * (n + 1) := by
    have : n + n + c + 1 + 1 ≤ (c + 2) * (n + 1) := by nlinarith
    calc E₀ * (n + n + c + 1) + E₀ = E₀ * (n + n + c + 1 + 1) := by ring
      _ ≤ E₀ * ((c + 2) * (n + 1)) := Nat.mul_le_mul_left _ this
      _ = E₀ * (c + 2) * (n + 1) := by ring
  have h3 : (b + 1) ^ E₀ ≤ (b + 1) ^ (E₀ * (c + 2)) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_right _ (by omega))
  calc 2 ^ (E₀ * (n + n + c + 1)) * (b + 1 + 1) ^ E₀
      ≤ 2 ^ (E₀ * (n + n + c + 1)) * (2 ^ E₀ * (b + 1) ^ E₀) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (E₀ * (n + n + c + 1) + E₀) * (b + 1) ^ E₀ := by rw [pow_add]; ring
    _ ≤ 2 ^ (E₀ * (c + 2) * (n + 1)) * (b + 1) ^ (E₀ * (c + 2)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h2) h3

/-- **The conversion of one delivered bound**: for `n = n'`, a bound
`2^{E₀ (n + n' + c + 1)} (b₀ + 1)^{E₀}` at `b₀ = a.entryHt = b + 1` is at most
`expPolyBound (E₀ (c + 2)) n b = 2^{E₀ (c + 2) (n + 1)} (b + 1)^{E₀ (c + 2)}`. -/
theorem FinalCost.entryHtForm_le_expPolyBound (hnn : a.n = a.n') (E₀ c : ℕ) :
    2 ^ (E₀ * (a.n + a.n' + c + 1)) * (a.entryHt + 1) ^ E₀ ≤
      FinalCost.expPolyBound (E₀ * (c + 2)) a.n a.bits := by
  rw [← hnn]
  exact FinalCost.entryHt_form_le E₀ c a.n a.bits

/-- **The conversion of the delivered bounds**: the uniform bounds of Theorem 3 are stated for a
height bound `b₀ ≥ 2` of the entries of `G`, `G'`, in the form
`2^{E₀ (n + n' + c + 1)} (b₀ + 1)^{E₀}` (`c` a code constant, e.g. `SO.c`;
`WordRAM.LatticeStepBounds.lipCode_startTime_lattice_le_closedForm`). At `b₀ = a.entryHt = b + 1`
(`Instance.two_le_entryHt`, `Instance.ht_G_le_entryHt`, `Instance.ht_G'_le_entryHt`) and `n = n'`,
such a bound is a bound `2^{E (n + 1)} (b + 1)^E` with `E = E₀ (c + 2)`. -/
theorem TransitionBound.of_entryHt (hnn : a.n = a.n') {E₀ c : ℕ}
    (hB : TransitionBound h K a w (2 ^ (E₀ * (a.n + a.n' + c + 1)) * (a.entryHt + 1) ^ E₀)) :
    TransitionBound h K a w (2 ^ (E₀ * (c + 2) * (a.n + 1)) * (a.bits + 1) ^ (E₀ * (c + 2))) :=
  hB.mono (FinalCost.entryHtForm_le_expPolyBound hnn E₀ c)

/-- **The transitions of the final code at the uniform bound of Theorem 3**
(`WordRAM.ShellStepBounds.lipCode_transition_le` at the entry height `b₀ = a.entryHt = b + 1`, for
the guarded point filter `h.PF`, whose outputs are valid and pruned, `h.PF_validOut`,
`h.PF_pruned`, with the closed form `lipStepBound_le_closedForm`): if the point filter costs at
most `PB` on the arguments of `PointFilterTimeLeAll` and the codes of Steps 4 and 5 meet
`SubTimeLe` with `B4`, `B5`, every executed transition costs at most
`2^{E (n + n' + c + 1)} (b₀ + 1)^E + (n + 1) PB + 2 B4 + 2 B5`, with `c = SO.c` and
`E = lipStepExp CG.c CV.c CH.c CS.c SO.c`. -/
theorem TransitionBound.of_pointFilterTimeLeAll (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    {PB B4 B5 : ℕ}
    (hPB : ShellStepBounds.PointFilterTimeLeAll h.P w a.G a.G' h.SO.c a.entryHt PB)
    (hsub : ShellStepBounds.SubTimeLe (K.subCodes a) h.VO h.GO w B4 B5) :
    TransitionBound h K a w
      (2 ^ (ShellStepBounds.lipStepExp h.CG.c h.CV.c h.CH.c h.CS.c h.SO.c *
          (a.n + a.n' + h.SO.c + 1)) *
        (a.entryHt + 1) ^ ShellStepBounds.lipStepExp h.CG.c h.CV.c h.CH.c h.CS.c h.SO.c +
        (a.n + 1) * PB + 2 * B4 + 2 * B5) := by
  obtain ⟨hs, hr⟩ := ShellStepBounds.lipCode_transition_le (CV := h.CV) (CH := h.CH) (CS := h.CS)
    (CG := h.CG) h.P (K.subCodes a) h.PF_validOut h.PF_pruned hG hG' a.two_le_entryHt
    a.ht_G_le_entryHt a.ht_G'_le_entryHt w hPB.lattice hPB.shell hsub
  exact TransitionBound.mono ⟨hs, hr⟩ (ShellStepBounds.lipStepBound_le_closedForm h.CG h.CV.c
    h.CH.c h.CS.c h.SO.c a.n a.n' a.entryHt PB B4 B5)

/-! ### The driver -/

/-- **The driver of the final code at the gas of `lipTime`** (`TopLevelW.time_lipCode_le`; the gas
`lipGas n = 2 · 2^{2^199 n}` and the initial configuration `initCfg` of `TopLevelW.lipTime` are
those of `time_lipCode_le`): under `TransitionBound h K a w B`, at most
`2 · 2^{2^199 n} (B + 34) + 10` instructions. -/
theorem FinalCost.driverTime_le (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    (hB : TransitionBound h K a w B) :
    MachineDriver.time (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)) w
        (TopLevelW.lipGas a.n) (TopLevelW.TopW.initCfg _ a.n a.n') ≤
      TopLevelW.lipGas a.n * (B + 34) + 10 :=
  TopLevelW.time_lipCode_le h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a) hG hG' w hB.1 hB.2

/-- **The cells of the driver at the gas of `lipAlloc`** (`TopLevelW.alloc_lipCode_le`): under
`TransitionBound h K a w B`, at most `2 · 2^{2^199 n} (B + 3)`. -/
theorem FinalCost.driverAlloc_le (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    (hB : TransitionBound h K a w B) :
    MachineDriver.alloc (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)) w
        (TopLevelW.lipGas a.n) (TopLevelW.TopW.initCfg _ a.n a.n') ≤
      TopLevelW.lipGas a.n * (B + 3) :=
  TopLevelW.alloc_lipCode_le h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a) hG hG' w hB.1 hB.2

end Transitions

/-! ### The output side -/

namespace FinalCost

open WordRAM WordRAM.TopLevelW Algorithm
open scoped Matrix

/-- `famHt` under an entrywise bound. -/
theorem famHt_le {d k : ℕ} {V : Fin d → Fin k → ℚ} {B : ℕ} (h : ∀ i j, ratBits (V i j) ≤ B) :
    famHt V ≤ B :=
  Finset.sup_le fun p _ => h p.1 p.2

/-- `gensHt` under an entrywise bound. -/
theorem gensHt_le {d : ℕ} {l : List (GL (Fin d) ℤ)} {B : ℕ}
    (h : ∀ g ∈ l, ∀ i j, ratBits (g.1 i j : ℚ) ≤ B) : gensHt l ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons g l ih =>
    have hg : glHt g ≤ B :=
      Finset.sup_le fun p _ => h g (List.mem_cons.2 (Or.inl rfl)) p.1 p.2
    have hl : gensHt l ≤ B := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    show max (glHt g) (gensHt l) ≤ B
    exact max_le hg hl

variable (h : CitedResults)

/-- **Lemma 20 for the answer of the top-level call** (`lipAnswerBounds_of_lipExecCall` at the
root of the executed recursion, `Machine.ExecCall.root`, with the entry height `b + 1`). -/
theorem lipAns_answerBounds (a : Instance) (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    {C : CosetF a.n a.n'} (hC : lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a = some C) :
    LipAnswerBounds h.O.toHNFOracle h.VO a.G (lipCallHt h.SO.c a.n a.n' a.entryHt)
      (.lattice (inputBasisF a.n) (inputBasisF a.n')) C :=
  lipAnswerBounds_of_lipExecCall h.PF h.BS h.MO h.VO h.GO h.SO h.O.toHNFOracle h.PF_pruned hG hG'
    a.two_le_entryHt a.ht_G_le_entryHt a.ht_G'_le_entryHt Machine.ExecCall.root hC

/-- **The rank and the generators of the answer of the top-level call**: `C.d = n` and at most
`2 n²` generators. -/
theorem lipAns_d_gens (a : Instance) (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    {C : CosetF a.n a.n'} (hC : lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a = some C) :
    C.d = a.n ∧ C.gens.length ≤ 2 * (a.n * a.n) := by
  obtain ⟨-, -, hd, -, -, -, hlen⟩ := lipAns_answerBounds h a hG hG' hC
  rw [length_inputBasisF] at hd hlen
  exact ⟨hd, hlen⟩

/-- The exponent of the height bound of the answer of the top-level call. -/
def ansExp (c : ℕ) : ℕ := 2000 * (c + 2) + 88

/-- The height bound of `htCoset_le_of_lipAnswerBounds` at `n = n'` and `b₀ = b + 1`, in the
single-exponential form: `2^22 ((n + n) 2^n)^32 (lipCallHt c n n (b + 1) + 1) ≤
expPolyBound (ansExp c) n b`. -/
theorem ansHt_le (c n b : ℕ) :
    2 ^ 22 * ((n + n) * 2 ^ n) ^ 32 * (lipCallHt c n n (b + 1) + 1) ≤
      expPolyBound (ansExp c) n b := by
  have h1 : 2 ^ 22 ≤ expPolyBound 22 n b := two_pow_le_expPolyBound 22 n b
  have hn2 : n + n ≤ 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n)
    rw [pow_succ]
    omega
  have h2a : n + n ≤ expPolyBound 1 n b := hn2.trans (two_pow_le_expPolyBound_one n b)
  have h2b : 2 ^ n ≤ expPolyBound 1 n b :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)).trans (two_pow_le_expPolyBound_one n b)
  have h2 : ((n + n) * 2 ^ n) ^ 32 ≤ expPolyBound 64 n b :=
    pow_le_expPolyBound (mul_le_expPolyBound h2a h2b) 32
  have h3 := lipCallHt_add_one_le c n n (b + 1)
  have h4 : 2 ^ (2000 * (n + n + c + 1)) ≤ expPolyBound (2000 * (c + 2)) n b :=
    two_pow_le_expPolyBound_of_le (by nlinarith)
  have h5 : b + 1 + 1 ≤ expPolyBound 2 n b := by
    have := mul_le_expPolyBound (two_le_expPolyBound_one n b) (succ_le_expPolyBound_one n b)
    exact le_trans (by omega) this
  calc 2 ^ 22 * ((n + n) * 2 ^ n) ^ 32 * (lipCallHt c n n (b + 1) + 1)
      ≤ 2 ^ 22 * ((n + n) * 2 ^ n) ^ 32 * (2 ^ (2000 * (n + n + c + 1)) * (b + 1 + 1)) :=
        Nat.mul_le_mul_left _ h3
    _ ≤ expPolyBound 22 n b * expPolyBound 64 n b *
          (expPolyBound (2000 * (c + 2)) n b * expPolyBound 2 n b) := by gcongr
    _ = expPolyBound (22 + 64 + (2000 * (c + 2) + 2)) n b := by
        rw [← expPolyBound_add, ← expPolyBound_add, ← expPolyBound_add]
    _ = expPolyBound (ansExp c) n b := by
        have e : 22 + 64 + (2000 * (c + 2) + 2) = ansExp c := by
          unfold ansExp
          ring
        rw [e]

/-- **The heights of the answer of the top-level call** (Lemma 20, `htCoset_le_of_lipAnswerBounds`
and `lipCallHt_add_one_le`): for `n = n'`, `htCoset C ≤ expPolyBound (ansExp c) n b`, `c = SO.c`. -/
theorem lipAns_htCoset_le (a : Instance) (hnn : a.n = a.n') (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    {C : CosetF a.n a.n'} (hC : lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a = some C) :
    htCoset C ≤ expPolyBound (ansExp h.SO.c) a.n a.bits := by
  have hb := lipAns_answerBounds h a hG hG' hC
  rcases Nat.eq_zero_or_pos a.n with h0 | hpos
  · obtain ⟨hd, hlen⟩ := lipAns_d_gens h a hG hG' hC
    have h00 : 2 * (a.n * a.n) = 0 := by rw [h0]
    have hgens : C.gens = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine htCoset_le_iff.2 ⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega),
      fun g hg => ?_⟩
    rw [hgens] at hg
    exact absurd hg List.not_mem_nil
  · have h1 := htCoset_le_of_lipAnswerBounds hb hpos
    have h2 : 2 ^ 22 * ((a.n + a.n') * 2 ^ a.n) ^ 32 * (lipCallHt h.SO.c a.n a.n' a.entryHt + 1) =
        2 ^ 22 * ((a.n + a.n) * 2 ^ a.n) ^ 32 * (lipCallHt h.SO.c a.n a.n a.entryHt + 1) := by
      rw [← hnn]
    exact h1.trans (h2.le.trans (ansHt_le h.SO.c a.n a.bits))

/-- The exponent of the answer conversion: the rebasing (`rebaseConst`, `rebaseExp`) at the
heights of the answer (`ansExp`), and the standard basis and the table. -/
def toAnswerExp (c : ℕ) : ℕ := (ansExp c + 3) * rebaseExp + rebaseConst + 9

/-- **The answer conversion of the top-level program** (`ToAnswerW.time` on the answer of the
top-level call): for `n = n'`, at most `expPolyBound (toAnswerExp c) n b`, `c = SO.c`. The rebasing
onto the standard basis (`RebaseW`) is charged at the heights of the answer (`lipAns_htCoset_le`,
`ratBits ≤ 2 ht`) and its `≤ 2 n²` generators (`lipAns_d_gens`), through the monotonicity
`RebaseW.time_mono`, `RebaseW.alloc_mono` and the closed form `rebase_le`. -/
theorem toAnswerTime_le (a : Instance) (hnn : a.n = a.n') (hG : a.G.PosDef) (hG' : a.G'.PosDef) :
    ToAnswerW.time a.n a.n' (lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a) ≤
      expPolyBound (toAnswerExp h.SO.c) a.n a.bits := by
  rcases hC : lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a with _ | C
  · exact ((show (20 : ℕ) ≤ 2 ^ 5 by norm_num).trans (two_pow_le_expPolyBound 5 a.n a.bits)).trans
      (expPolyBound_mono (by unfold toAnswerExp; omega) _ _)
  · obtain ⟨hd, hgl⟩ := lipAns_d_gens h a hG hG' hC
    have hht := lipAns_htCoset_le h a hnn hG hG' hC
    set H := expPolyBound (ansExp h.SO.c) a.n a.bits with hH
    obtain ⟨hsrc, hrep, hgen⟩ := htCoset_le_iff.1 hht
    have hb : famHt C.src ≤ 2 * H := famHt_le fun i j =>
      (GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 (hsrc i j))
    have hβg : gensHt C.gens ≤ 2 * H := gensHt_le fun g hg i j =>
      (GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 (hgen g hg i j))
    have hβr : famHt C.rep ≤ 2 * H := famHt_le fun i j =>
      (GramRealizeW.ratBits_le_two_mul_ht _).trans (Nat.mul_le_mul_left 2 (hrep i j))
    have hn := a.n_le_bits
    have hn' := a.n'_le_bits
    have hnn2 : a.n * a.n ≤ a.bits * a.bits := Nat.mul_le_mul hn hn
    set X := 2 * H + a.bits + 2 * (a.bits * a.bits) with hX
    have hRt : RebaseW.time a.n a.n' C.d (famHt C.src) (gensHt C.gens) (famHt C.rep)
        C.gens.length ≤ RebaseW.time X X X X X X X :=
      RebaseW.time_mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    have hRa : RebaseW.alloc a.n a.n' C.d (famHt C.src) (gensHt C.gens) (famHt C.rep)
        C.gens.length ≤ RebaseW.alloc X X X X X X X :=
      RebaseW.alloc_mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    have hRC := rebase_le X
    -- `X + 1` in the single-exponential form
    have hX1 : X + 1 ≤ expPolyBound (ansExp h.SO.c + 3) a.n a.bits := by
      have h2H : 2 * H ≤ expPolyBound (ansExp h.SO.c + 2) a.n a.bits :=
        const_mul_le_expPolyBound 2 le_rfl
      have hpol : a.bits + 2 * (a.bits * a.bits) + 1 ≤ 3 * (a.bits + 1) ^ 2 := by nlinarith
      have hpol' : 3 * (a.bits + 1) ^ 2 ≤ expPolyBound (ansExp h.SO.c + 2) a.n a.bits :=
        (const_mul_pow_le_expPolyBound (e := 2) (by norm_num) (by norm_num)).trans
          (expPolyBound_mono (by unfold ansExp; omega) _ _)
      have := add_le_expPolyBound h2H (hpol.trans hpol')
      rw [show ansExp h.SO.c + 2 + 1 = ansExp h.SO.c + 3 by ring] at this
      rw [hX]
      omega
    have hR : rebaseConst * (X + 1) ^ rebaseExp ≤
        expPolyBound ((ansExp h.SO.c + 3) * rebaseExp + rebaseConst) a.n a.bits :=
      const_mul_le_expPolyBound _ (pow_le_expPolyBound hX1 _)
    -- the standard basis and the table
    have hP : UnitBasisW.time a.n + UnitBasisW.alloc a.n + ToAnswerW.tabTime a.n a.n' +
        RepTabW.alloc a.n' a.n + 80 ≤ 200 * (a.bits + 1) ^ 2 := by
      have hnn' : a.n' * a.n ≤ a.bits * a.bits := Nat.mul_le_mul hn' hn
      have hb1 := a.bits_pos
      unfold UnitBasisW.time UnitBasisW.alloc ToAnswerW.tabTime RepTabW.time RepTabW.alloc
        GLOneW.time GLOneW.alloc ColsOfIntW.time ColsOfIntW.alloc
      nlinarith
    have hP' : 200 * (a.bits + 1) ^ 2 ≤ expPolyBound 8 a.n a.bits :=
      const_mul_pow_le_expPolyBound (by norm_num) (by norm_num)
    set eR := (ansExp h.SO.c + 3) * rebaseExp + rebaseConst with heR
    have hsum := add_le_expPolyBound (n := a.n) (b := a.bits)
      (hR.trans (expPolyBound_mono (show eR ≤ eR + 8 by omega) _ _))
      (hP'.trans (expPolyBound_mono (show 8 ≤ eR + 8 by omega) _ _))
    have he : toAnswerExp h.SO.c = eR + 8 + 1 := by
      unfold toAnswerExp
      rw [heR]
    show ToAnswerW.convTime a.n a.n' C + 30 ≤ _
    unfold ToAnswerW.convTime
    rw [he]
    omega

/-! #### The output length -/

/-- **The entries of an isometry are bounded** (Cauchy–Schwarz against the dual basis, as in the
proof of Theorem 2, `answerHt_sq_apply_le`, with Cramer's bound `abs_inv_apply_le_two_pow`): for a
positive definite `Q` and an integer matrix `M` with `Mᵀ Q M = P`, all entries of `Q` and `P` of
height at most `b₀`, `|M_kj| ≤ 2^{cramerExp m b₀ + b₀}` (`M_kj² ≤ (Q⁻¹)_kk P_jj`). -/
theorem natAbs_le_of_transpose_mul_mul {m d : ℕ} {Q : Matrix (Fin m) (Fin m) ℚ}
    {P : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {b₀ : ℕ} (hQb : ∀ i j, ht (Q i j) ≤ b₀)
    (hPb : ∀ i j, ht (P i j) ≤ b₀) {M : Matrix (Fin m) (Fin d) ℤ}
    (hM : (ratMat M)ᵀ * Q * ratMat M = P) (k : Fin m) (j : Fin d) :
    (M k j).natAbs ≤ 2 ^ (cramerExp m b₀ + b₀) := by
  set y : Vec m := fun i => (M i j : ℚ) with hy
  obtain ⟨hdet, hsq⟩ := answerHt_sq_apply_le (inner_tgtVec (n := 0) hQ)
    (linearIndependent_tgtVec (n := 0) hQ) y k
  have hform : form Q y y = P j j := by
    rw [← hM, Matrix.mul_mul_apply]
    rfl
  have hinv : |Q⁻¹ k k| ≤ 2 ^ cramerExp m b₀ := abs_inv_apply_le_two_pow hdet hQb k k
  have hP : |P j j| ≤ 2 ^ b₀ :=
    (abs_le_two_pow_ht _).trans (pow_le_pow_right₀ (by norm_num) (hPb j j))
  have hy2 : y k ^ 2 ≤ 2 ^ (cramerExp m b₀ + b₀) := by
    calc y k ^ 2 ≤ Q⁻¹ k k * form Q y y := hsq
      _ ≤ |Q⁻¹ k k * form Q y y| := le_abs_self _
      _ = |Q⁻¹ k k| * |P j j| := by rw [abs_mul, hform]
      _ ≤ 2 ^ cramerExp m b₀ * 2 ^ b₀ := mul_le_mul hinv hP (abs_nonneg _) (by positivity)
      _ = 2 ^ (cramerExp m b₀ + b₀) := by rw [pow_add]
  have hyk : y k = ((M k j : ℤ) : ℚ) := rfl
  have habs : ((M k j).natAbs : ℚ) = |((M k j : ℤ) : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h1 : ((M k j).natAbs : ℚ) ≤ ((M k j).natAbs : ℚ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (M k j).natAbs with h0 | hpos
    · rw [h0]
      norm_num
    · have : (1 : ℚ) ≤ (M k j).natAbs := by exact_mod_cast hpos
      nlinarith
  have h2 : ((M k j).natAbs : ℚ) ^ 2 = y k ^ 2 := by rw [habs, hyk, sq_abs]
  have h3 : ((M k j).natAbs : ℚ) ≤ 2 ^ (cramerExp m b₀ + b₀) := by linarith
  exact_mod_cast h3

/-- `cramerExp` grows with the dimension. -/
theorem cramerExp_mono {d d' : ℕ} (hd : d ≤ d') (H : ℕ) : cramerExp d H ≤ cramerExp d' H := by
  unfold cramerExp
  gcongr

/-- The code of an integer of magnitude at most `2^E` has at most `E + 2` bits. -/
theorem length_encIntBin_le {z : ℤ} {E : ℕ} (hz : z.natAbs ≤ 2 ^ E) :
    (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have : z.natAbs.size ≤ E + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hz (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self E)))
  omega

/-- The encoding of a list whose elements have codes of at most `β` bits has at most
`|l| (2 β + 1)` bits. -/
theorem length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool) {l : List α} {β : ℕ}
    (h : ∀ x ∈ l, (enc x).length ≤ β) : (encList enc l).length ≤ l.length * (2 * β + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (List.mem_cons.2 (Or.inl rfl))
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [show (l.length + 1) * (2 * β + 1) = l.length * (2 * β + 1) + (2 * β + 1) by ring]
    omega

/-- The encoding of an `m × k` integer matrix whose entries have codes of at most `β` bits has at
most `m (2 k (2 β + 1) + 1)` bits. -/
theorem length_encIntMatrix_le {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) {β : ℕ}
    (h : ∀ i j, (encIntBin (M i j)).length ≤ β) :
    (encIntMatrix m k M).length ≤ m * (2 * (k * (2 * β + 1)) + 1) := by
  have hrows : (matrixRows M).length = m := by simp [matrixRows]
  have hrow : ∀ r ∈ matrixRows M, (encList encIntBin r).length ≤ k * (2 * β + 1) := by
    intro r hr
    simp only [matrixRows, List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    have := length_encList_le_of_forall encIntBin (l := List.ofFn (M i)) (β := β) fun z hz => by
      simp only [List.mem_ofFn] at hz
      obtain ⟨j, rfl⟩ := hz
      exact h i j
    simpa using this
  have := length_encList_le_of_forall (encList encIntBin) hrow
  rw [hrows] at this
  exact this

/-- The generators of the answer read off a coset (`toAnswerF`) are as many as those of the
coset (the rebasing keeps them, `answerHt_length_gens_rebase`). -/
theorem length_of_toAnswerF_eq_some {n n' : ℕ} {C : CosetF n n'} {U : Matrix (Fin n') (Fin n) ℤ}
    {S : List (Matrix (Fin n) (Fin n) ℤ)} (h : toAnswerF (some C) = some (U, S)) :
    S.length = C.gens.length := by
  by_cases hd : C.d = n
  · cases hr : C.rebase (castBasisF hd) with
    | none =>
      have h' : toAnswerF (some C) = none := by
        show (if h : C.d = n then (C.rebase (castBasisF h)).bind readAnswerF else none) = none
        rw [dite_eq_left hd, hr]
        rfl
      rw [h'] at h
      exact absurd h (by simp)
    | some D =>
      rw [toAnswerF_some_of_rebase_eq_some hd hr] at h
      by_cases hD : D.d = n
      · rw [readAnswerF_of_eq D hD] at h
        obtain ⟨U', -, hU'⟩ := Option.map_eq_some_iff.1 h
        have hS : D.gens.map (fun g => Matrix.of fun i j => g.1 (Fin.cast hD.symm i)
            (Fin.cast hD.symm j)) = S := congrArg Prod.snd hU'
        rw [← hS, List.length_map]
        exact answerHt_length_gens_rebase hr
      · have h' : readAnswerF D = none := by
          rw [readAnswerF, dite_eq_right hD]
        rw [h'] at h
        exact absurd h (by simp)
  · have h' : toAnswerF (some C) = none := by
      show (if h : C.d = n then (C.rebase (castBasisF h)).bind readAnswerF else none) = none
      rw [dite_eq_right hd]
    rw [h'] at h
    exact absurd h (by simp)

/-- **The output of the top-level program** (`encAnswer` of `lipF`): at most `200 (b + 1)^8`
bits. The answer is correct (`CitedResults.isCompactIso_lipF`), so `U ∈ Iso(G, G')` and the
generators lie in `Aut(G)`: their entries are bounded through the Gram matrices
(`natAbs_le_of_transpose_mul_mul`, polynomial in `n` and `b`), and there are at most `2 n²`
generators (`lipAns_d_gens`, `length_of_toAnswerF_eq_some`). -/
theorem length_encAnswer_le (a : Instance) (hG : a.G.PosDef) (hG' : a.G'.PosDef) :
    (encAnswer a.n a.n'
        (lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G')).length ≤
      200 * (a.bits + 1) ^ 8 := by
  have hiso := h.isCompactIso_lipF hG hG'
  have hcount : ∀ U S, lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' =
      some (U, S) → S.length ≤ 2 * (a.n * a.n) := by
    intro U S hl
    have e : lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' =
        toAnswerF (lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a) := rfl
    rw [e] at hl
    rcases hC : lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a with _ | C
    · rw [hC, toAnswerF_none] at hl
      exact absurd hl (by simp)
    · rw [hC] at hl
      rw [length_of_toAnswerF_eq_some hl]
      exact (lipAns_d_gens h a hG hG' hC).2
  rcases hl : lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' with
    _ | ⟨U, S⟩
  · simp [encAnswer]
  · rw [hl] at hiso
    obtain ⟨hU, ⟨T, hT, hcl⟩, -⟩ := hiso
    have hS := hcount U S hl
    have hn := a.n_le_bits
    have hn' := a.n'_le_bits
    set β := cramerExp a.bits a.entryHt + a.entryHt + 2 with hβ
    have hUe : ∀ i j, (encIntBin (U i j)).length ≤ β := fun i j =>
      (length_encIntBin_le ((natAbs_le_of_transpose_mul_mul hG' a.ht_G'_le_entryHt
        a.ht_G_le_entryHt hU.2 i j).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (cramerExp_mono hn' _) _)))).trans le_rfl
    have hSe : ∀ M ∈ S, ∀ i j, (encIntBin (M i j)).length ≤ β := by
      intro M hM i j
      rw [← hT] at hM
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
      have hga : g ∈ aut a.G := hcl ▸ Subgroup.subset_closure hg
      have hgaut : (ratMat g.1)ᵀ * a.G * ratMat g.1 = a.G := hga
      exact length_encIntBin_le ((natAbs_le_of_transpose_mul_mul hG a.ht_G_le_entryHt
        a.ht_G_le_entryHt hgaut i j).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (cramerExp_mono hn _) _)))
    have hUl := length_encIntMatrix_le U hUe
    have hSl := length_encList_le_of_forall (encIntMatrix a.n a.n)
      (fun M hM => length_encIntMatrix_le M (hSe M hM))
    have hL : (encAnswer a.n a.n' (some (U, S))).length =
        2 * (encIntMatrix a.n' a.n U).length + 1 +
          (encList (encIntMatrix a.n a.n) S).length + 1 := by
      simp [encAnswer]
    rw [hL]
    set Y := a.bits + 1 with hY
    have hY1 : 1 ≤ Y := by omega
    have hβY : β ≤ 6 * Y ^ 4 := by
      rw [hβ]
      unfold cramerExp Instance.entryHt
      rw [hY]
      nlinarith
    have hnY : a.n ≤ Y := by omega
    have hn'Y : a.n' ≤ Y := by omega
    have hSY : S.length ≤ 2 * (Y * Y) := hS.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hnY hnY))
    have hA : (encIntMatrix a.n' a.n U).length ≤ Y * (2 * (Y * (2 * (6 * Y ^ 4) + 1)) + 1) :=
      hUl.trans (by gcongr)
    have hB : (encList (encIntMatrix a.n a.n) S).length ≤
        2 * (Y * Y) * (2 * (Y * (2 * (Y * (2 * (6 * Y ^ 4) + 1)) + 1)) + 1) :=
      hSl.trans (by gcongr)
    have hpoly : 2 * (Y * (2 * (Y * (2 * (6 * Y ^ 4) + 1)) + 1)) + 1 +
        2 * (Y * Y) * (2 * (Y * (2 * (Y * (2 * (6 * Y ^ 4) + 1)) + 1)) + 1) + 1 ≤
          200 * Y ^ 8 := by
      have h8 : ∀ k ≤ 8, Y ^ k ≤ Y ^ 8 := fun k hk => Nat.pow_le_pow_right hY1 hk
      have e1 := h8 0 (by norm_num)
      have e2 := h8 1 (by norm_num)
      have e3 := h8 2 (by norm_num)
      have e4 := h8 3 (by norm_num)
      have e5 := h8 4 (by norm_num)
      have e6 := h8 6 (by norm_num)
      ring_nf
      ring_nf at e1 e2 e3 e4 e5 e6
      omega
    omega

/-- **The printer of the top-level program**: `PrintAnswer.time L ≤ expPolyBound 14 n b` for the
output length `L`. -/
theorem printTime_le (a : Instance) (hG : a.G.PosDef) (hG' : a.G'.PosDef) :
    PrintAnswer.time (encAnswer a.n a.n'
        (lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G')).length ≤
      expPolyBound 14 a.n a.bits := by
  have hL := length_encAnswer_le h a hG hG'
  have h1 : 1 ≤ (a.bits + 1) ^ 8 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine le_trans ?_ (const_mul_pow_le_expPolyBound (A := 2 ^ 14) (k := 8) le_rfl (by norm_num))
  unfold PrintAnswer.time
  omega

/-- **The cells of the printer**: `PrintAnswer.alloc L ≤ expPolyBound 9 n b`. -/
theorem printAlloc_le (a : Instance) (hG : a.G.PosDef) (hG' : a.G'.PosDef) :
    PrintAnswer.alloc (encAnswer a.n a.n'
        (lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G')).length ≤
      expPolyBound 9 a.n a.bits := by
  have hL := length_encAnswer_le h a hG hG'
  have h1 : 1 ≤ (a.bits + 1) ^ 8 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine le_trans ?_ (const_mul_pow_le_expPolyBound (A := 2 ^ 9) (k := 8) le_rfl (by norm_num))
  unfold PrintAnswer.alloc
  omega

end FinalCost

/-! ### The assembly -/

namespace FinalCost

open WordRAM WordRAM.TopLevelW Algorithm

/-- **The exponent of the final cost bound** for the constant `c` of the shrunk-subspace code
(`h.SO.c`) and the exponent `E` of the transition bound `2^{E (n + 1)} (b + 1)^E`: the driver
(`2^199 + E`, from the gas `2 · 2^{2^199 n}`), the answer conversion (`toAnswerExp c`) and the
remaining polynomial terms. -/
def finalExp (c E : ℕ) : ℕ := 2 ^ 199 + E + toAnswerExp c + 30

/-- The gas of the driver: `lipGas n = 2 · 2^{2^199 n} ≤ expPolyBound (2^199 + 1) n b`. -/
theorem lipGas_le (n b : ℕ) : lipGas n ≤ expPolyBound (2 ^ 199 + 1) n b := by
  show 2 * 2 ^ (2 ^ 199 * n) ≤ _
  rw [← pow_succ']
  exact two_pow_le_expPolyBound_of_le (by nlinarith)

/-- `B + 34 ≤ expPolyBound (E + 7) n b` for `B = expPolyBound E n b`. -/
theorem expPolyBound_add_34_le (E n b : ℕ) :
    expPolyBound E n b + 34 ≤ expPolyBound (E + 7) n b := by
  have h34 : 34 ≤ expPolyBound (E + 6) n b :=
    ((show (34 : ℕ) ≤ 2 ^ 6 by norm_num).trans (two_pow_le_expPolyBound 6 n b)).trans
      (expPolyBound_mono (by omega) _ _)
  exact add_le_expPolyBound (expPolyBound_mono (by omega) _ _) h34

variable {h : CitedResults} {K : StepCodes h} {a : Instance} {w E : ℕ}

/-- **The driver term of `lipTime`** under the transition bound `expPolyBound E n b`: at most
`expPolyBound (2^199 + E + 9) n b`. -/
theorem driverTime_le_expPolyBound (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    (hB : TransitionBound h K a w (expPolyBound E a.n a.bits)) :
    MachineDriver.time (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)) w
        (TopLevelW.lipGas a.n) (TopLevelW.TopW.initCfg _ a.n a.n') ≤
      expPolyBound (2 ^ 199 + E + 9) a.n a.bits := by
  have h1 := driverTime_le hG hG' hB
  have h4 : lipGas a.n * (expPolyBound E a.n a.bits + 34) ≤
      expPolyBound (2 ^ 199 + 1 + (E + 7)) a.n a.bits :=
    mul_le_expPolyBound (lipGas_le a.n a.bits) (expPolyBound_add_34_le E a.n a.bits)
  have h5 : 10 ≤ expPolyBound (2 ^ 199 + 1 + (E + 7)) a.n a.bits :=
    ((show (10 : ℕ) ≤ 2 ^ 4 by norm_num).trans (two_pow_le_expPolyBound 4 a.n a.bits)).trans
      (expPolyBound_mono (by omega) _ _)
  have h6 := add_le_expPolyBound h4 h5
  rw [show 2 ^ 199 + 1 + (E + 7) + 1 = 2 ^ 199 + E + 9 by ring] at h6
  omega

/-- **The driver term of `lipAlloc`** under the transition bound `expPolyBound E n b`: at most
`expPolyBound (2^199 + E + 8) n b`. -/
theorem driverAlloc_le_expPolyBound (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    (hB : TransitionBound h K a w (expPolyBound E a.n a.bits)) :
    MachineDriver.alloc (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)) w
        (TopLevelW.lipGas a.n) (TopLevelW.TopW.initCfg _ a.n a.n') ≤
      expPolyBound (2 ^ 199 + E + 8) a.n a.bits := by
  have h1 := driverAlloc_le hG hG' hB
  have h4 : lipGas a.n * (expPolyBound E a.n a.bits + 3) ≤
      expPolyBound (2 ^ 199 + 1 + (E + 7)) a.n a.bits :=
    mul_le_expPolyBound (lipGas_le a.n a.bits)
      ((Nat.add_le_add_left (by norm_num) _).trans (expPolyBound_add_34_le E a.n a.bits))
  rw [show 2 ^ 199 + 1 + (E + 7) = 2 ^ 199 + E + 8 by ring] at h4
  omega

/-- **`lipTime` in single-exponential form**: for `n = n'`, positive definite `G`, `G'` and every
executed transition bounded by `expPolyBound E n b`, `lipTime ≤ expPolyBound (finalExp c E) n b`
(`c = SO.c`): the front (`frontTime_le_expPolyBound`), the driver
(`driverTime_le_expPolyBound`), the answer conversion (`toAnswerTime_le`) and the printer
(`printTime_le`). -/
theorem lipTime_le (hnn : a.n = a.n') (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    (hB : TransitionBound h K a w (expPolyBound E a.n a.bits)) :
    TopLevelW.lipTime h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w ≤
      expPolyBound (finalExp h.SO.c E) a.n a.bits := by
  have e : TopLevelW.lipTime h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w =
      TopW.frontTime a +
        (MachineDriver.time (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)) w
          (TopLevelW.lipGas a.n) (TopLevelW.TopW.initCfg _ a.n a.n') + 20) +
        (ToAnswerW.time a.n a.n' (lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a) + 20) +
        PrintAnswer.time (encAnswer a.n a.n'
          (lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G')).length + 1 :=
    rfl
  have hF := frontTime_le_expPolyBound a
  have hD := driverTime_le_expPolyBound hG hG' hB
  have hT := toAnswerTime_le h a hnn hG hG'
  have hP := printTime_le h a hG hG'
  set M₀ := 2 ^ 199 + E + toAnswerExp h.SO.c + 14 with hM₀
  have h20 : 20 ≤ expPolyBound 5 a.n a.bits :=
    (show (20 : ℕ) ≤ 2 ^ 5 by norm_num).trans (two_pow_le_expPolyBound 5 a.n a.bits)
  have hta5 : 5 ≤ toAnswerExp h.SO.c := by unfold toAnswerExp; omega
  have m1 := expPolyBound_mono (show 9 ≤ M₀ by omega) a.n a.bits
  have m2 : MachineDriver.time (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a))
      w (TopLevelW.lipGas a.n) (TopLevelW.TopW.initCfg _ a.n a.n') + 20 ≤
        expPolyBound M₀ a.n a.bits :=
    (add_le_expPolyBound hD (h20.trans (expPolyBound_mono (by omega) _ _))).trans
      (expPolyBound_mono (by omega) _ _)
  have m3 : ToAnswerW.time a.n a.n' (lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a) + 20 ≤
      expPolyBound M₀ a.n a.bits :=
    (add_le_expPolyBound hT (h20.trans (expPolyBound_mono hta5 _ _))).trans
      (expPolyBound_mono (by omega) _ _)
  have m4 := expPolyBound_mono (show 14 ≤ M₀ by omega) a.n a.bits
  have m5 := one_le_expPolyBound M₀ a.n a.bits
  have hsum : TopLevelW.lipTime h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w ≤
      5 * expPolyBound M₀ a.n a.bits := by
    rw [e]
    omega
  exact hsum.trans ((const_mul_le_expPolyBound 5 le_rfl).trans
    (expPolyBound_mono (by unfold finalExp; omega) _ _))

/-- **`lipAlloc` in single-exponential form**: under the hypotheses of `lipTime_le`,
`lipAlloc ≤ expPolyBound (finalExp c E) n b`. -/
theorem lipAlloc_le (hnn : a.n = a.n') (hG : a.G.PosDef) (hG' : a.G'.PosDef)
    (hB : TransitionBound h K a w (expPolyBound E a.n a.bits)) :
    TopLevelW.lipAlloc h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w ≤
      expPolyBound (finalExp h.SO.c E) a.n a.bits := by
  have e : TopLevelW.lipAlloc h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w =
      TopW.frontAlloc a + fuelBound a.n +
        MachineDriver.alloc (TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)) w
          (TopLevelW.lipGas a.n) (TopLevelW.TopW.initCfg _ a.n a.n') +
        ToAnswerW.time a.n a.n' (lipAns h.PF h.BS h.MO h.O h.VO h.GO h.SO a) +
        PrintAnswer.alloc (encAnswer a.n a.n'
          (lipF h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G')).length :=
    rfl
  have hF := frontAlloc_le_expPolyBound a
  have hfu := fuelBound_le_expPolyBound a
  have hD := driverAlloc_le_expPolyBound hG hG' hB
  have hT := toAnswerTime_le h a hnn hG hG'
  have hP := printAlloc_le h a hG hG'
  set M₀ := 2 ^ 199 + E + toAnswerExp h.SO.c + 14 with hM₀
  have m1 := expPolyBound_mono (show 6 ≤ M₀ by omega) a.n a.bits
  have m2 := expPolyBound_mono (show 4 ≤ M₀ by omega) a.n a.bits
  have m3 := expPolyBound_mono (show 2 ^ 199 + E + 8 ≤ M₀ by omega) a.n a.bits
  have m4 := expPolyBound_mono (show toAnswerExp h.SO.c ≤ M₀ by omega) a.n a.bits
  have m5 := expPolyBound_mono (show 9 ≤ M₀ by omega) a.n a.bits
  have hsum : TopLevelW.lipAlloc h.BS h.MO h.CV h.CH h.CS h.CG h.P a (K.subCodes a) w ≤
      5 * expPolyBound M₀ a.n a.bits := by
    rw [e]
    omega
  exact hsum.trans ((const_mul_le_expPolyBound 5 le_rfl).trans
    (expPolyBound_mono (by unfold finalExp; omega) _ _))

end FinalCost

open WordRAM Algorithm in
/-- **The cost bound from a bound on the executed transitions** (Theorem 1's running time on the
word RAM, given Theorem 3's transition bounds). Let every executed transition of the final code
`TopLevelW.lipCode h.BS h.MO h.CV h.CH h.CS h.CG h.P (K.subCodes a)` (every `startTime w r'` of a
started request, `LipExecStart … r'`, and every `resumeTime w s a'` of a resume triple,
`LipExecResume … r'' s a'`) cost at most `2^{E (n + 1)} (b + 1)^E` instructions, on every instance
with `n = n'` and positive definite Gram matrices, at every width `w ≥ 2`. Then `CostBound` holds
with the time exponent `c = 2 M` and the width constant `k = 2 M + 1`, where
`M = FinalCost.finalExp h.SO.c E = 2^199 + E + toAnswerExp (SO.c) + 30`. The constant `k` makes
`2 ≤ w` and `lipAlloc < 2^w` at every `w ≥ k (n + ⌊log₂ b⌋ + 1)`. -/
theorem costBound_of_transitionBound (h : CitedResults) (K : StepCodes h) (E : ℕ)
    (hB : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      TransitionBound h K a w (2 ^ (E * (a.n + 1)) * (a.bits + 1) ^ E)) :
    CostBound h K (2 * FinalCost.finalExp h.SO.c E) (2 * FinalCost.finalExp h.SO.c E + 1) := by
  intro a hnn hG hG' w hw
  set M := FinalCost.finalExp h.SO.c E with hM
  have hb1 : 1 ≤ a.bits := a.bits_pos
  have hM1 : 1 ≤ M := by
    rw [hM]
    unfold FinalCost.finalExp
    omega
  have hw2 : 2 ≤ w := by
    have : 2 * M + 1 ≤ Cslib.WordRAM.logWidth (2 * M + 1) (2 ^ a.n * a.bits) := by
      unfold Cslib.WordRAM.logWidth
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hT : TransitionBound h K a w (FinalCost.expPolyBound E a.n a.bits) := hB a hnn hG hG' w hw2
  refine ⟨hw2, ?_, ?_⟩
  · show _ < 2 ^ w
    calc _ ≤ FinalCost.expPolyBound M a.n a.bits := FinalCost.lipAlloc_le hnn hG hG' hT
      _ < 2 ^ ((2 * M + 1) * a.n) * (a.bits + 1) ^ (2 * M + 1) := FinalCost.expPolyBound_lt hb1
      _ ≤ 2 ^ w := FinalCost.two_pow_mul_succ_pow_le_two_pow hb1 hw
  · exact (FinalCost.lipTime_le hnn hG hG' hT).trans (FinalCost.expPolyBound_le_costForm hb1)

/-- **The cost bound from the transition bounds as Theorem 3 delivers them**: in terms of an entry
height bound `b₀ ≥ 2` of `G`, `G'` and both dimensions, `2^{E₀ (n + n' + c + 1)} (b₀ + 1)^{E₀}` at
`b₀ = a.entryHt = b + 1` (the instance satisfies the hypotheses of the uniform bounds at this
height: `Instance.two_le_entryHt`, `Instance.ht_G_le_entryHt`, `Instance.ht_G'_le_entryHt`).
Then `CostBound` holds with `E = E₀ (c + 2)` in `costBound_of_transitionBound`
(`TransitionBound.of_entryHt`). -/
theorem costBound_of_entryHtBound (h : CitedResults) (K : StepCodes h) (c E₀ : ℕ)
    (hB : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      TransitionBound h K a w (2 ^ (E₀ * (a.n + a.n' + c + 1)) * (a.entryHt + 1) ^ E₀)) :
    CostBound h K (2 * FinalCost.finalExp h.SO.c (E₀ * (c + 2)))
      (2 * FinalCost.finalExp h.SO.c (E₀ * (c + 2)) + 1) :=
  costBound_of_transitionBound h K (E₀ * (c + 2)) fun a hnn hG hG' w hw =>
    (hB a hnn hG hG' w hw).of_entryHt hnn

open WordRAM in
/-- **The cost bound from the remaining hypotheses of Theorem 3's closed form**
(`TransitionBound.of_pointFilterTimeLeAll` and `costBound_of_entryHtBound`): suppose that on every
instance with `n = n'` and positive definite Gram matrices, at every width `w ≥ 2`, the point filter
`h.P` costs at most `PB` on the arguments of `ShellStepBounds.PointFilterTimeLeAll` and the codes of
Steps 4 and 5 meet `ShellStepBounds.SubTimeLe` with `B4`, `B5` (at the entry height `b₀ = b + 1`),
where `(n + 1) PB + 2 B4 + 2 B5 ≤ 2^{E₁ (n + n' + c + 1)} (b₀ + 1)^{E₁}`, `c = SO.c`. Then
`CostBound` holds, with `E₀ = lipStepExp CG.c CV.c CH.c CS.c SO.c + E₁ + 1` in
`costBound_of_entryHtBound`. -/
theorem costBound_of_pointFilterTimeLeAll (h : CitedResults) (K : StepCodes h) (E₁ : ℕ)
    (hB : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      ∃ PB B4 B5 : ℕ,
        ShellStepBounds.PointFilterTimeLeAll h.P w a.G a.G' h.SO.c a.entryHt PB ∧
        ShellStepBounds.SubTimeLe (K.subCodes a) h.VO h.GO w B4 B5 ∧
        (a.n + 1) * PB + 2 * B4 + 2 * B5 ≤
          2 ^ (E₁ * (a.n + a.n' + h.SO.c + 1)) * (a.entryHt + 1) ^ E₁) :
    CostBound h K
      (2 * FinalCost.finalExp h.SO.c
        ((ShellStepBounds.lipStepExp h.CG.c h.CV.c h.CH.c h.CS.c h.SO.c + E₁ + 1) * (h.SO.c + 2)))
      (2 * FinalCost.finalExp h.SO.c
        ((ShellStepBounds.lipStepExp h.CG.c h.CV.c h.CH.c h.CS.c h.SO.c + E₁ + 1) * (h.SO.c + 2)) +
          1) := by
  refine costBound_of_entryHtBound h K h.SO.c _ fun a hnn hG hG' w hw => ?_
  obtain ⟨PB, B4, B5, hPB, hsub, hle⟩ := hB a hnn hG hG' w hw
  refine (TransitionBound.of_pointFilterTimeLeAll hG hG' hPB hsub).mono ?_
  have hsum := ShellStepBounds.shellStepClosed_two_pow_add_le
    (E₁ := ShellStepBounds.lipStepExp h.CG.c h.CV.c h.CH.c h.CS.c h.SO.c) (E₂ := E₁)
    (b := a.entryHt) (by omega : 1 ≤ a.n + a.n' + h.SO.c + 1)
  omega

/-- **The remaining codes from bounded transitions**: codes `K` of Steps 4 and 5 whose executed
transitions meet the hypothesis of `costBound_of_transitionBound` give `RemainingCodes h`. -/
def RemainingCodes.ofTransitionBound {h : CitedResults} (K : StepCodes h) (E : ℕ)
    (hB : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      TransitionBound h K a w (2 ^ (E * (a.n + 1)) * (a.bits + 1) ^ E)) : RemainingCodes h :=
  ⟨K, _, _, costBound_of_transitionBound h K E hB⟩

/-- **Theorem 1 on the word RAM from the cited results, the codes of Steps 4 and 5 and a bound on
their executed transitions** (`compactLatticeIsomorphismTheorem_of_cited` with
`RemainingCodes.ofTransitionBound`). -/
theorem compactLatticeIsomorphismTheorem_of_transitionBound (h : CitedResults) (K : StepCodes h)
    (E : ℕ)
    (hB : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ, 2 ≤ w →
      TransitionBound h K a w (2 ^ (E * (a.n + 1)) * (a.bits + 1) ^ E)) :
    CompactLatticeIsomorphismTheorem :=
  compactLatticeIsomorphismTheorem_of_cited h (RemainingCodes.ofTransitionBound K E hB)

end ShortestVectorLIP
