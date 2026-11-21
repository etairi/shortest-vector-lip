import SingleExponentialLIP.WordRAM.LinAlg.RatSolve
import SingleExponentialLIP.WordRAM.LinAlg.RatVec

/-!
# Orthogonal projections on the word RAM

Word-RAM implementations of the Level-F projections of `Algorithm/Ambient.lean`: the Gram table
`gramTable G V` and the right-hand side `rhsList G V u` of the normal equations of a list `V` of `k`
coordinate vectors of length `n`, the projection
`projF G V u = Σᵢ (projCoeffs G V u).getD i 0 • V.get i` of `u` onto the span of `V`, and the
projection away from it, `projAwayF G V u = u - projF G V u`. They are built from `Form` and
`LinComb` (`LinAlg/RatVec.lean`), `RatSolveW` (`LinAlg/RatSolve.lean`, which refines
cslib-frontier's `ratSolve`), `RatSub` (`Bignum/Rat.lean`) and cslib-frontier's `ArrayCopy`, run in
banks of low registers through `Code.rename` and used through their `exec` specifications
(`wram_call … renamed`); no arithmetic is re-implemented. Lemma 1 (coordinate bounds) of the paper
asserts that rational orthogonal projections are computable in polynomial bit time; this file
implements the projection of a vector onto the span of a list of vectors on the word RAM, with
explicit polynomial instruction and memory bounds and polynomial bounds on the sizes of the
results. It proves no numbered statement of the paper.

## Programs

* `GramTableW` (127 registers; `Form` in the bank `0, …, 112`): the rational table
  `gramTable G V` at the frontier `f` (`RatTableAt`): the header `k, k` and `k²` entry pointers in
  row-major order, the entry `e = j k + i` being the form `V[j]ᵀ G V[i]`, with `j = e / k` and
  `i = e % k` (`GramTableW.rowMajor_div_mod`).
* `RhsW` (127 registers; `Form` in the bank `0, …, 112`): the vector of
  `(rhsList G V u).getD j 0 = V[j]ᵀ G u` at `f`, the right-hand side in the form `RatSolveW` takes.
* `ZeroVecW` (10 registers): the zero vector of length `k` at `f`, whose `k` pointers share one
  rational `0` (`RatVec.ratAt_zero`).
* `VecSubW` (89 registers; `RatSub` in the bank `0, …, 76`): the difference `u - v` at `f`, entry by
  entry.
* `ProjW` (143 registers; the routines in the bank `0, …, 126`): `front` reserves the length cell
  and the `n` pointer cells of the result at `f` and runs `GramTableW`, `RhsW` and `RatSolveW`;
  `coeffs` keeps the solution if the flag of the solver is `1` and writes the zero vector
  (`ZeroVecW`) otherwise, which is `projCoeffs`' default `getD []`, so the coefficients are
  `(projCoeffs G V u).getD j 0` in both cases; `back` runs `LinComb` on `V` and the coefficients
  and copies the `n` pointers of the result into the reserved cells (`ArrayCopy`). The result is
  exactly `projF G V u`.
* `ProjAwayW` (155 registers; the routines in the bank `0, …, 142`): the reserved result cells,
  `ProjW`, `VecSubW` on `u` and the projection, and the copy of the pointers.

## Sizes

With `β` and `ℓ` bounding `ratBits` and `ratDigits` of all entries of `G`, `u` and the vectors of
`V`:

* `Proj.sizes_form`: a value `form G v v'` has at most `formBits n β = 4 (Form.bits n β) n + 3` bits
  and `formDigits n ℓ = (4 (Form.digits n ℓ) + 1) n + 2` digits (`Form.sizes_mulVec`,
  `RatVec.sizes_dotPrefix`);
* `Proj.num_den_le_two_pow`, `Proj.normal_bounds`: `ratBits q ≤ b` gives `|num q|, den q ≤ 2 ^ b`,
  so the normal equations satisfy the hypotheses of `RatSolveW.exec` and of cslib's
  `ratSolve_entry_bounds` with `b = formBits n β`;
* `Proj.log_stageEntryBound_le`: the bit length
  `K = log₂ (stageEntryBound k (k + 1) (2 ^ ((k + 2) b))) + 1` of `RatSolveW` is at most
  `solBits k b = (k + 1) ((k + 2) b + k + 3) + 2` (from cslib's `size_stageEntryBound_le`), and
  `RatSolveW.time`, `RatSolveW.alloc` are monotone in `K` (`Proj.ratSolveW_time_mono`,
  `Proj.ratSolveW_alloc_mono`);
* `Proj.sizes_projCoeffs`: every coefficient (numerator and denominator at most `stageEntryBound …`
  by `ratSolve_entry_bounds`, or the default `0`) has at most `coeffBits n k β =
  2 solBits k (formBits n β)` bits and digits;
* `Proj.sizes_projF`: every entry of `projF G V u` (a dot product of the coefficients with a column
  of `V`) has at most `projBits n k β = 4 (β + coeffBits n k β) k + 3` bits and
  `projDigits n k β ℓ = (4 (ℓ + coeffBits n k β) + 1) k + 2` digits.

## Costs

The costs are explicit compositions of the cost polynomials of the routines, at the sizes above:

* `GramTableW.time n k β ℓ = k² (Form.time n β ℓ + 20) + 13`,
  `GramTableW.alloc n k β ℓ = k² + 2 + k² Form.alloc n β ℓ`;
* `RhsW.time n k β ℓ = k (Form.time n β ℓ + 16) + 11`,
  `RhsW.alloc n k β ℓ = k + 1 + k Form.alloc n β ℓ`;
* `ZeroVecW.time k = 5 k + 23`, `ZeroVecW.alloc k = k + 7`;
* `VecSubW.time n β ℓ = n (RatSub.time (2 β) (2 ℓ) + 18) + 10`,
  `VecSubW.alloc n β ℓ = n + 1 + n RatSub.alloc (2 β) (2 ℓ)`;
* `ProjW.time n k β ℓ = GramTableW.time n k β ℓ + RhsW.time n k β ℓ +
  RatSolveW.time k k b (solBits k b) + ZeroVecW.time k + LinComb.time n k β' ℓ' + 7 n + 60` and
  `ProjW.alloc n k β ℓ = n + 1 + GramTableW.alloc n k β ℓ + RhsW.alloc n k β ℓ +
  RatSolveW.alloc k k b (solBits k b) + ZeroVecW.alloc k + LinComb.alloc n k β' ℓ'`, for
  `b = formBits n β`, `β' = β + coeffBits n k β` and `ℓ' = ℓ + coeffBits n k β`;
* `ProjAwayW.time n k β ℓ = ProjW.time n k β ℓ + VecSubW.time n β'' ℓ'' + 7 n + 30` and
  `ProjAwayW.alloc n k β ℓ = n + 1 + ProjW.alloc n k β ℓ + VecSubW.alloc n β'' ℓ''`, for
  `β'' = β + projBits n k β` and `ℓ'' = ℓ + projDigits n k β ℓ`.

Every named cost is a polynomial with natural coefficients in its arguments and every size
parameter is a polynomial in `n, k, β, ℓ`, so these are polynomials in `n, k, β, ℓ`; no closed-form
monomial bound is proved here. The word size enters only through `2 ≤ w` and the single `Fits`
hypothesis on the largest address.

## Main results

* `GramTableW.exec`, `RhsW.exec`, `ZeroVecW.exec`, `VecSubW.exec`, `ProjW.exec`,
  `ProjAwayW.exec`, and their `exec_rename` forms on injectively renamed registers. `ProjW.exec`
  gives `VecAt … f (projF G V u) …` and `ProjAwayW.exec` gives `VecAt … f (projAwayF G V u) …`.
* `Proj.sizes_form`, `Proj.normal_bounds`, `Proj.sizes_projCoeffs`, `Proj.sizes_projF`: the sizes.

## Implementation notes

Every routine follows the allocation discipline: its result starts at the initial frontier `f`
(`res = f`), all writes are at or above `f`, and memory below `f` is unchanged. The vectors of
`VecSubW`, `ProjW` and `ProjAwayW` have their entries above their pointer cells, each with its two
pointers above it (stated in their `exec` theorems); the loops of `GramTableW` and `RhsW` keep the
same facts in their invariants. Later writes below such entries keep them valid
(`RatVec.ratAt_update_of_lt`). For `ProjW`
and `ProjAwayW` the result is computed at a higher frontier and its pointer array is moved down to
`f` by `ArrayCopy`, which only writes the cells `f + 1, …, f + n` below all entries
(`Proj.ratAt_of_eq_above`, `Proj.vecAt_of_copy`). The proof of `ProjW.exec` is split along the
program into `ProjW.front_exec`, `ProjW.coeffs_exec` and `ProjW.back_exec`, which keeps the
contexts of the arithmetic side conditions small.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### Sizes -/

namespace Proj

open RatVec

/-- The bound `4 (Form.bits n β) n + 3` on the bits of a value `uᵀ G v` of the form. -/
def formBits (n β : ℕ) : ℕ := 4 * Form.bits n β * n + 3

/-- The bound `(4 (Form.digits n ℓ) + 1) n + 2` on the digits of a value `uᵀ G v` of the
form. -/
def formDigits (n ℓ : ℕ) : ℕ := (4 * Form.digits n ℓ + 1) * n + 2

/-- **Sizes of the form.** If the entries of `G`, `u` and `v` have at most `β` bits and `ℓ` digits,
then `form G u v` has at most `formBits n β` bits and `formDigits n ℓ` digits. -/
theorem sizes_form {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {u v : Fin n → ℚ} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ) :
    ratBits (Algorithm.form G u v) ≤ formBits n β ∧
      ratDigits w (Algorithm.form G u v) ≤ formDigits n ℓ := by
  have e : Algorithm.form G u v = dotPrefix u (G *ᵥ v) n := by
    rw [dotPrefix_full]; rfl
  rw [e]
  exact sizes_dotPrefix hw (le_refl n) (fun i => (hub i).trans (Form.le_bits n β))
    (fun i => (hud i).trans (Form.le_digits n ℓ))
    (fun i => (Form.sizes_mulVec hw hGb hGd hvb hvd i).1)
    (fun i => (Form.sizes_mulVec hw hGb hGd hvb hvd i).2)

/-- A bound on the bits bounds the numerator and the denominator: `ratBits q ≤ b` gives
`|num q| ≤ 2 ^ b` and `den q ≤ 2 ^ b`. -/
theorem num_den_le_two_pow {q : ℚ} {b : ℕ} (h : ratBits q ≤ b) :
    q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b := by
  have h₁ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.num.natAbs
  have h₂ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.den
  unfold ratBits at h
  constructor
  · exact h₁.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact h₂.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Numerator and denominator at most `B` give at most `2 (log₂ B + 1)` bits and digits. -/
theorem sizes_of_le {w : ℕ} (hw : 2 ≤ w) {q : ℚ} {B : ℕ} (hn : q.num.natAbs ≤ B)
    (hd : q.den ≤ B) :
    ratBits q ≤ 2 * (Nat.log 2 B + 1) ∧ ratDigits w q ≤ 2 * (Nat.log 2 B + 1) := by
  have h₁ := Nat.log_mono_right (b := 2) hn
  have h₂ := Nat.log_mono_right (b := 2) hd
  have h₃ := digitLen_le_log hw q.num.natAbs
  have h₄ := digitLen_le_log hw q.den
  unfold ratBits ratDigits
  omega

/-- The rational `0` has `2` bits and `1` digit. -/
theorem sizes_zero {w : ℕ} (hw : 2 ≤ w) : ratBits (0 : ℚ) = 2 ∧ ratDigits w (0 : ℚ) = 1 := by
  unfold ratBits ratDigits
  rw [Rat.num_zero, Rat.den_zero, Int.natAbs_zero, digitLen_zero, NatAddBit.digitLen_one hw]
  simp

/-- The bound `(k + 1) ((k + 2) b + k + 3) + 2` on the bit length
`log₂ (stageEntryBound k (k + 1) (2 ^ ((k + 2) b))) + 1` of the entries of a solution of a
`k × k` system whose numerators and denominators are at most `2 ^ b`. -/
def solBits (k b : ℕ) : ℕ := (k + 1) * ((k + 2) * b + k + 3) + 2

/-- **The bit length of `stageEntryBound`.** -/
theorem log_stageEntryBound_le (k b : ℕ) :
    Nat.log 2 (stageEntryBound k (k + 1) (2 ^ ((k + 2) * b))) + 1 ≤ solBits k b := by
  have hS1 : 1 ≤ stageEntryBound k (k + 1) (2 ^ ((k + 2) * b)) := one_le_stageEntryBound _ _ _
  have h₁ : Nat.log 2 (stageEntryBound k (k + 1) (2 ^ ((k + 2) * b))) <
      (stageEntryBound k (k + 1) (2 ^ ((k + 2) * b))).size :=
    Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self _)
  have h₂ := size_stageEntryBound_le k (k + 1) (2 ^ ((k + 2) * b))
  have hmin : min k (k + 1) = k := min_eq_left (by omega)
  rw [hmin] at h₂
  have h₃ : (k + 1).size ≤ k + 1 := Nat.size_le.2 Nat.lt_two_pow_self
  have h₄ : (2 ^ ((k + 2) * b) + 1).size ≤ (k + 2) * b + 2 := by
    apply Nat.size_le.2
    have : 1 ≤ 2 ^ ((k + 2) * b) := Nat.one_le_two_pow
    rw [show (k + 2) * b + 2 = (k + 2) * b + 1 + 1 by ring, pow_succ, pow_succ]
    omega
  have h₅ : (k + 1) * ((k + 1).size + (2 ^ ((k + 2) * b) + 1).size) ≤
      (k + 1) * (k + 1 + ((k + 2) * b + 2)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h₆ : (k + 1) * (k + 1 + ((k + 2) * b + 2)) = (k + 1) * ((k + 2) * b + k + 3) := by ring
  unfold solBits
  omega

/-- The bound `2 solBits k (formBits n β)` on the bits and the digits of the coefficients of the
projection. -/
def coeffBits (n k β : ℕ) : ℕ := 2 * solBits k (formBits n β)

/-- **The normal equations are bounded.** The numerators and denominators of the Gram table and
of the right-hand side are at most `2 ^ formBits n β`. -/
theorem normal_bounds {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ) :
    (∀ i j : Fin V.length,
      ((Algorithm.gramTable G V).toMatrix i j).num.natAbs ≤ 2 ^ formBits n β ∧
        ((Algorithm.gramTable G V).toMatrix i j).den ≤ 2 ^ formBits n β) ∧
    (∀ i : Fin V.length,
      ((Algorithm.rhsList G V u).getD i.val 0).num.natAbs ≤ 2 ^ formBits n β ∧
        ((Algorithm.rhsList G V u).getD i.val 0).den ≤ 2 ^ formBits n β) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Algorithm.gramTable_toMatrix_apply]
    exact num_den_le_two_pow (sizes_form hw hGb hGd (hVb _ (List.get_mem V i))
      (hVd _ (List.get_mem V i)) (hVb _ (List.get_mem V j)) (hVd _ (List.get_mem V j))).1
  · rw [Algorithm.rhsList_getD]
    exact num_den_le_two_pow (sizes_form hw hGb hGd (hVb _ (List.get_mem V i))
      (hVd _ (List.get_mem V i)) hub hud).1

/-- **Sizes of the coefficients of the projection.** Every entry of `projCoeffs G V u` (and the
default `0`) has at most `coeffBits n k β` bits and digits, by `ratSolve_entry_bounds`. -/
theorem sizes_projCoeffs {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ) (j : ℕ) :
    ratBits ((Algorithm.projCoeffs G V u).getD j 0) ≤ coeffBits n V.length β ∧
      ratDigits w ((Algorithm.projCoeffs G V u).getD j 0) ≤ coeffBits n V.length β := by
  obtain ⟨hbA, hbr⟩ := normal_bounds hw hGb hGd hVb hVd hub hud
  have hK := log_stageEntryBound_le V.length (formBits n β)
  have hz : ratBits (0 : ℚ) ≤ coeffBits n V.length β ∧
      ratDigits w (0 : ℚ) ≤ coeffBits n V.length β := by
    obtain ⟨h₁, h₂⟩ := sizes_zero (w := w) hw
    unfold coeffBits solBits
    omega
  unfold Algorithm.projCoeffs
  rcases hsol : (ratSolve ⟨Algorithm.gramTable G V, Algorithm.rhsList G V u⟩).solution with
    _ | sol
  · simpa using hz
  · simp only [Option.getD_some]
    rcases lt_or_ge j sol.length with hj | hj
    · rw [List.getD_eq_getElem _ _ hj]
      obtain ⟨hn, hd⟩ := ratSolve_entry_bounds _ hbA hbr sol hsol _ (List.getElem_mem hj)
      have hn' : sol[j].num.natAbs ≤
          stageEntryBound V.length (V.length + 1) (2 ^ ((V.length + 2) * formBits n β)) := hn
      have hd' : sol[j].den ≤
          stageEntryBound V.length (V.length + 1) (2 ^ ((V.length + 2) * formBits n β)) := hd
      obtain ⟨h₁, h₂⟩ := sizes_of_le hw hn' hd'
      unfold coeffBits
      constructor <;> omega
    · rw [List.getD_eq_default _ _ hj]
      exact hz

/-- The bound `4 (β + coeffBits n k β) k + 3` on the bits of the entries of the projection. -/
def projBits (n k β : ℕ) : ℕ := 4 * (β + coeffBits n k β) * k + 3

/-- The bound `(4 (ℓ + coeffBits n k β) + 1) k + 2` on the digits of the entries of the
projection. -/
def projDigits (n k β ℓ : ℕ) : ℕ := (4 * (ℓ + coeffBits n k β) + 1) * k + 2

/-- **Sizes of the projection.** Every entry of `projF G V u` has at most `projBits n k β` bits and
`projDigits n k β ℓ` digits, for `k = V.length`. -/
theorem sizes_projF {w : ℕ} (hw : 2 ≤ w) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n} {β ℓ : ℕ}
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ) (i : Fin n) :
    ratBits (Algorithm.projF G V u i) ≤ projBits n V.length β ∧
      ratDigits w (Algorithm.projF G V u i) ≤ projDigits n V.length β ℓ := by
  have e : Algorithm.projF G V u i =
      dotPrefix (fun j : Fin V.length => (Algorithm.projCoeffs G V u).getD j 0)
        (fun j => V.get j i) V.length := by
    rw [dotPrefix_full, ← LinComb.sum_smul_apply]; rfl
  rw [e]
  have hc := sizes_projCoeffs hw hGb hGd hVb hVd hub hud
  exact sizes_dotPrefix hw le_rfl (fun j => (hc j).1.trans (Nat.le_add_left _ _))
    (fun j => (hc j).2.trans (Nat.le_add_left _ _))
    (fun j => (hVb _ (List.get_mem V j) i).trans (Nat.le_add_right _ _))
    (fun j => (hVd _ (List.get_mem V j) i).trans (Nat.le_add_right _ _))

/-! ### Frames and copies -/

/-- **Frame above a bound.** A rational at `p` whose two pointer cells and whose numerator and
denominator lie at or above `L` stays valid when memory is unchanged on `[L, f)`. -/
theorem ratAt_of_eq_above {w : ℕ} {m m' : ℕ → ℕ} {p f L : ℕ} {q : ℚ} (h : RatAt w m p q f)
    (hp : L ≤ p) (h₀ : L ≤ m p) (h₁ : L ≤ m (p + 1))
    (hm : ∀ a, L ≤ a → a < f → m' a = m a) : RatAt w m' p q f := by
  obtain ⟨hpf, ⟨hs, hn⟩, hd⟩ := h
  have e₀ : m' p = m p := hm p hp (by omega)
  have e₁ : m' (p + 1) = m (p + 1) := hm (p + 1) (by omega) hpf
  have hnl := hn.lt
  refine ⟨hpf, ⟨?_, ?_⟩, ?_⟩
  · rw [e₀, hm (m p) h₀ (by omega), hs]
  · rw [e₀]
    exact ⟨hn.1.of_eqOn fun a ha hb => hm a (by omega) (lt_of_lt_of_le hb hn.2), hn.2⟩
  · rw [e₁]
    exact ⟨hd.1.of_eqOn fun a ha hb => hm a (by omega) (lt_of_lt_of_le hb hd.2), hd.2⟩

/-- **Copying words down** with cslib-frontier's `ArrayCopy` in the bank `0, …, 6` of a larger
register file: `k` words from `s` to `d`, for `d + k ≤ s`. The registers outside the bank are
unchanged. -/
theorem copy_exec {r w : ℕ} (h : 7 ≤ r) (x : Data r) {s d k : ℕ}
    (hs : x.regs (natBank h ArrayCopy.src) = s) (hd : x.regs (natBank h ArrayCopy.dst) = d)
    (hk : x.regs (natBank h ArrayCopy.len) = k) (h1 : Fits w 1) (hfs : Fits w (s + k))
    (hfd : Fits w (d + k)) (hdisj : d + k ≤ s) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename (natBank h)) x y (7 * k + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d k ∧
      ∀ q : Fin r, 7 ≤ q.val → y.regs q = x.regs q := by
  have hs' : (x.comap (natBank h)).regs ArrayCopy.src = s := hs
  have hd' : (x.comap (natBank h)).regs ArrayCopy.dst = d := hd
  have hk' : (x.comap (natBank h)).regs ArrayCopy.len = k := hk
  obtain ⟨y, hy, ⟨hm, -, -, -⟩, hout⟩ := ExecWithin.rename_post (natBank_injective h)
    (ArrayCopy.exec_of_separated_or_eq (x.comap (natBank h)) h1
      (by rw [hs', hk']; exact hfs) (by rw [hd', hk']; exact hfd)
      (by rw [hs', hd', hk']; exact Or.inr (Or.inl hdisj)))
  refine ⟨y, by rw [hk'] at hy; exact hy, ?_, fun q hq => hout q (natBank_ne h hq)⟩
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk'] at hm
  exact hm

/-- **Moving a vector down.** If the pointer array of a vector at `s` (its entries and their cells
at or above `f + k + 1`) is copied to `f + 1`, below `s`, and the cell `f` holds `k`, then the
vector is at `f`. -/
theorem vecAt_of_copy {w : ℕ} {m : ℕ → ℕ} {f s k F : ℕ} {v : Fin k → ℚ}
    (hv : VecAt w m s v F) (hfs : f + k + 1 ≤ s) (hk : m f = k)
    (hab : ∀ i : Fin k, f + k + 1 ≤ m (s + 1 + i) ∧ m (s + 1 + i) + 2 ≤ m (m (s + 1 + i)) ∧
      m (s + 1 + i) + 2 ≤ m (m (s + 1 + i) + 1)) :
    VecAt w (ArrayCopy.copyPrefix m (s + 1) (f + 1) k) f v F ∧
      ∀ i : Fin k, f + k + 1 ≤ ArrayCopy.copyPrefix m (s + 1) (f + 1) k (f + 1 + i) ∧
        ArrayCopy.copyPrefix m (s + 1) (f + 1) k (f + 1 + i) + 2 ≤
          ArrayCopy.copyPrefix m (s + 1) (f + 1) k
            (ArrayCopy.copyPrefix m (s + 1) (f + 1) k (f + 1 + i)) ∧
        ArrayCopy.copyPrefix m (s + 1) (f + 1) k (f + 1 + i) + 2 ≤
          ArrayCopy.copyPrefix m (s + 1) (f + 1) k
            (ArrayCopy.copyPrefix m (s + 1) (f + 1) k (f + 1 + i) + 1) := by
  have hrd : ∀ i : Fin k, ArrayCopy.copyPrefix m (s + 1) (f + 1) k (f + 1 + i) =
      m (s + 1 + i) := fun i => ArrayCopy.copyPrefix_read i.2
  have hout : ∀ a, f + k + 1 ≤ a → ArrayCopy.copyPrefix m (s + 1) (f + 1) k a = m a :=
    fun a ha => ArrayCopy.copyPrefix_outside (by omega)
  obtain ⟨hsF, -, hent⟩ := hv
  refine ⟨⟨by omega, by rw [ArrayCopy.copyPrefix_outside (by omega), hk], fun i => ?_⟩,
    fun i => ?_⟩
  · rw [hrd i]
    obtain ⟨h₁, h₂, h₃⟩ := hab i
    exact ratAt_of_eq_above (hent i) h₁ (by omega) (by omega) fun a ha _ => hout a ha
  · obtain ⟨h₁, h₂, h₃⟩ := hab i
    rw [hrd i, hout _ h₁, hout _ (by omega)]
    exact ⟨h₁, h₂, h₃⟩

/-- Raising the bound keeps a list of vectors valid. -/
theorem vecListAt_mono {w : ℕ} {m : ℕ → ℕ} {p n k f f' : ℕ} {V : Fin n → Fin k → ℚ}
    (h : VecListAt w m p V f) (hf : f ≤ f') : VecListAt w m p V f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun j => vecAt_mono (h.2.2.2 j) hf⟩

/-- The normal equations `(V jᵀ G V i)_{j i} c = (V jᵀ G u)_j` of the projection of `u` onto the
span of `V`, as the input of `ratSolve`. -/
abbrev normalSystem {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Algorithm.Vec n))
    (u : Algorithm.Vec n) : LinearSystemInput :=
  ⟨Algorithm.gramTable G V, Algorithm.rhsList G V u⟩

/-- `RatSolveW.time` is monotone in the bit length `K`. -/
theorem ratSolveW_time_mono {m n b K K' : ℕ} (h : K ≤ K') :
    RatSolveW.time m n b K ≤ RatSolveW.time m n b K' := by
  unfold RatSolveW.time BareissElimColsW.time BareissStepW.time BareissEntry.time
    RatSolveTail.time RatSolveTail.colTime RatSolveTail.pivotTime RatMake.time
  gcongr

/-- `RatSolveW.alloc` is monotone in the bit length `K`. -/
theorem ratSolveW_alloc_mono {m n b K K' : ℕ} (h : K ≤ K') :
    RatSolveW.alloc m n b K ≤ RatSolveW.alloc m n b K' := by
  unfold RatSolveW.alloc BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
    RatSolveTail.alloc RatSolveTail.colAlloc RatMake.alloc
  gcongr

end Proj

/-! ### The zero vector -/

namespace ZeroVecW

/-- The length `k` (preserved). -/
abbrev len : Fin 10 := 0
/-- The frontier. -/
abbrev frontier : Fin 10 := 1
/-- The result: the address of the vector, the initial frontier. -/
abbrev res : Fin 10 := 2
/-- Constant one. -/
abbrev one : Fin 10 := 3
/-- Constant two. -/
abbrev two : Fin 10 := 4
/-- The address `f + k + 1` of the rational `0`. -/
abbrev zr : Fin 10 := 5
/-- The address `f + 1` of the pointer cells. -/
abbrev vb : Fin 10 := 6
/-- The loop index. -/
abbrev idx : Fin 10 := 7
/-- Scratch. -/
abbrev t : Fin 10 := 8
/-- Scratch. -/
abbrev s : Fin 10 := 9

/-- One pointer cell: the pointer to the rational `0`. -/
def body : Code .standard 10 := ram[ t ← vb + idx; *t ← zr; idx ← idx + one ]

/-- **The zero vector** of length `k` at the frontier `f`: the length cell, `k` pointer cells, all
pointing to one rational `0` in the six cells after them (`RatVec.ratAt_zero`). -/
def program : Code .standard 10 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← len; vb ← res + one; zr ← vb + len;
  t ← zr + two; *zr ← t; s ← #0; *t ← s; t ← t + one; *t ← s;
  t ← t + one; s ← zr + one; *s ← t; *t ← one; t ← t + one; *t ← one;
  t ← t + one; frontier ← t; idx ← #0;
  while idx < len do [ ⟪body⟫ ] ]

/-- The instruction bound, for length `k`. -/
def time (k : ℕ) : ℕ := 5 * k + 23

/-- The cells allocated at the frontier: the vector and the rational `0`. -/
def alloc (k : ℕ) : ℕ := k + 7

/-- The invariant of the loop after `j` rounds, from the data `y₀` at its start: the registers
other than `t` and `idx`, the cells `d + i` (`i < j`) pointing to `Z`, and the other cells. -/
def Inv (y₀ : Data 10) (d Z j : ℕ) (y : Data 10) : Prop :=
  (∀ q : Fin 10, q ≠ t → q ≠ idx → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (d + i) = Z) ∧ (∀ a, ¬(d ≤ a ∧ a < d + j) → y.mem a = y₀.mem a)

/-- **One pointer cell.** -/
theorem body_exec {w : ℕ} (y₀ : Data 10) {d Z k : ℕ} (hvb : y₀.regs vb = d)
    (hzr : y₀.regs zr = Z) (hone : y₀.regs one = 1) (hfit : Fits w (d + k)) (y : Data 10)
    (hy : Inv y₀ d Z (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z 3 ∧ Inv y₀ d Z (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_vb : y.regs vb = d := by rw [hregs vb (by decide) (by decide), hvb]
  have r_zr : y.regs zr = Z := by rw [hregs zr (by decide) (by decide), hzr]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (d + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => Z) hpre hrest rfl
  unfold body
  wram_exec [r_vb, hj, r_zr, r_one]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-- **The zero vector.** For the length `k` in `len`, the frontier `f` and the largest address
`f + alloc k` fitting a word, the program writes the vector `0 : Fin k → ℚ` at `f` (`VecAt`), leaves
`f` in `res` and advances the frontier to `f + alloc k`, within `time k` instructions. Memory below
`f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 10) {k f : ℕ} (hlen : x.regs len = k)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc k)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.regs res = f ∧
      VecAt w y.mem f (fun _ : Fin k => (0 : ℚ)) (y.regs frontier) ∧
      y.regs frontier = f + alloc k ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs len = k := by
  have hal : alloc k = k + 7 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 1 + k + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 1 + k + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 1 + k + 2 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 1 + k + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 1 + k + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 1 + k + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hlen]
  refine WP.name fun y₀ hy₀ => ?_
  have e₀ : y₀.regs vb = f + 1 := by subst hy₀; wram_simp
  have e₁ : y₀.regs zr = f + 1 + k := by subst hy₀; wram_simp
  have e₂ : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e₃ : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have e₄ : y₀.regs len = k := by subst hy₀; wram_simp [hlen]
  have e₅ : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have e₆ : y₀.regs frontier = f + 1 + k + 6 := by subst hy₀; wram_simp
  have c₀ : y₀.mem (f + 1 + k) = f + 1 + k + 2 := by subst hy₀; wram_simp
  have c₁ : y₀.mem (f + 1 + k + 1) = f + 1 + k + 4 := by subst hy₀; wram_simp
  have c₂ : y₀.mem (f + 1 + k + 2) = 0 := by subst hy₀; wram_simp
  have c₃ : y₀.mem (f + 1 + k + 3) = 0 := by subst hy₀; wram_simp
  have c₄ : y₀.mem (f + 1 + k + 4) = 1 := by subst hy₀; wram_simp
  have c₅ : y₀.mem (f + 1 + k + 5) = 1 := by subst hy₀; wram_simp
  have cf : y₀.mem f = k := by subst hy₀; wram_simp [hlen]
  have cm : ∀ a < f, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := idx) (limit := len)
    (N := k) (T := 3) (body := body) (Inv y₀ (f + 1) (f + 1 + k))
    (fun y hy => by rw [hy.1 len (by decide) (by decide), e₄])
    (body_exec y₀ e₀ e₁ e₂ (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ => rfl, fun i hi => by rw [e₃] at hi; omega, fun a _ => rfl⟩
  rw [e₃, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hfr : y.regs frontier = f + 1 + k + 6 := by
    rw [hregs frontier (by decide) (by decide), e₆]
  refine ⟨by unfold time; omega, by rw [hregs res (by decide) (by decide), e₅], ?_,
    by rw [hfr]; omega, fun a ha => by rw [hrest a (by omega), cm a ha],
    by rw [hregs len (by decide) (by decide), e₄]⟩
  rw [hfr]
  refine ⟨by omega, by rw [hrest f (by omega), cf], fun i => ?_⟩
  rw [hpre i i.2]
  exact RatVec.ratAt_zero hw (by rw [hrest _ (by omega)]; exact c₀)
    (by rw [hrest _ (by omega)]; exact c₁) (by rw [hrest _ (by omega)]; exact c₂)
    (by rw [hrest _ (by omega)]; exact c₃) (by rw [hrest _ (by omega)]; exact c₄)
    (by rw [hrest _ (by omega)]; exact c₅) (by omega)

/-- **The zero vector on renamed registers.** `ZeroVecW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k f : ℕ} (hlen : x.regs (g len) = k) (hf : x.regs (g frontier) = f)
    (hfit : Fits w (f + alloc k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.regs (g res) = f ∧
      VecAt w y.mem f (fun _ : Fin k => (0 : ℚ)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc k ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g len) = k ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hlen hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end ZeroVecW


/-! ### The Gram table -/

namespace GramTableW

open RatVec

/-- The Gram matrix of `Form.program` (bank register `Form.pg`). -/
abbrev fPg : Fin 127 := 103
/-- The left vector of `Form.program` (bank register `Form.px`). -/
abbrev fPx : Fin 127 := 104
/-- The right vector of `Form.program` (bank register `Form.py`). -/
abbrev fPy : Fin 127 := 105
/-- The radix of `Form.program` (bank register `Form.beta`). -/
abbrev fBeta : Fin 127 := 106
/-- The half width of `Form.program` (bank register `Form.half`). -/
abbrev fHalf : Fin 127 := 107
/-- The frontier of `Form.program` (bank register `Form.frontier`). -/
abbrev fFrontier : Fin 127 := 108
/-- The result of `Form.program` (bank register `Form.res`). -/
abbrev fRes : Fin 127 := 109
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 127 := 113
/-- Address of the list of vectors `V` (preserved). -/
abbrev pv : Fin 127 := 114
/-- The radix (preserved). -/
abbrev beta : Fin 127 := 115
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 127 := 116
/-- The frontier. -/
abbrev frontier : Fin 127 := 117
/-- The result: the address of the table, the initial frontier. -/
abbrev res : Fin 127 := 118
/-- Constant one. -/
abbrev one : Fin 127 := 119
/-- Constant two. -/
abbrev two : Fin 127 := 120
/-- The number `k` of vectors. -/
abbrev dim : Fin 127 := 121
/-- The number `k²` of entries. -/
abbrev cnt : Fin 127 := 122
/-- The index `j k + i` of the entry `(j, i)`. -/
abbrev idx : Fin 127 := 123
/-- The address `f + 2` of the entry pointers. -/
abbrev base : Fin 127 := 124
/-- Scratch. -/
abbrev t : Fin 127 := 125
/-- Scratch. -/
abbrev s : Fin 127 := 126

/-- The entry of index `e = j k + i`: the pointers to `V j` (`j = e / k`) and `V i` (`i = e % k`),
the form `V jᵀ G V i` (`Form`), whose address goes into the cell `f + 2 + e`. -/
def body : Code .standard 127 := ram[
  t ← idx / dim; s ← pv + two; t ← s + t; t ← *t; fPx ← t;
  t ← idx % dim; t ← s + t; t ← *t; fPy ← t;
  fPg ← pg; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫;
  t ← fRes; s ← base + idx; *s ← t; frontier ← fFrontier; idx ← idx + one ]

/-- **The Gram table** of the list `V`: the header `k, k` and `k²` entry pointers at the frontier
`f`, then `body` for the entries `e = 0, …, k² - 1` in row-major order. -/
def program : Code .standard 127 := ram[
  one ← #1; two ← #2; dim ← *pv;
  res ← frontier; *res ← dim; t ← res + one; *t ← dim;
  cnt ← dim * dim; base ← res + two; frontier ← base + cnt; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound, for dimension `n`, `k` vectors and entries of at most `β` bits and `ℓ`
digits. -/
def time (n k β ℓ : ℕ) : ℕ := k * k * (Form.time n β ℓ + 20) + 13

/-- The cells allocated at the frontier: the header, the `k²` pointers and `k²` forms. -/
def alloc (n k β ℓ : ℕ) : ℕ := k * k + 2 + k * k * Form.alloc n β ℓ

/-- The invariant of the loop after `e` entries, for the initial data `x`, the initial frontier
`f` and the cells `A` allocated by an entry: the registers, the header, the entries `e' < e` (each
at or above `f + 2 + k²`, with its two pointers above it), the frontier and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 127) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (V : List (Algorithm.Vec n)) (k f A e : ℕ) (y : Data 127) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pv = x.regs pv ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs dim = k ∧ y.regs cnt = k * k ∧ y.regs base = f + 2 ∧
    f + 2 + k * k ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + k * k + e * A ∧
    y.mem f = k ∧ y.mem (f + 1) = k ∧
    (∀ e' < e, f + 2 + k * k ≤ y.mem (f + 2 + e') ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e')) ∧
      y.mem (f + 2 + e') + 2 ≤ y.mem (y.mem (f + 2 + e') + 1) ∧
      RatAt w y.mem (y.mem (f + 2 + e'))
        ((Algorithm.gramTable G V).entry (e' / k) (e' % k)) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- Row-major indices: `(i k + j) / k = i` and `(i k + j) % k = j` for `j < k`. -/
theorem rowMajor_div_mod {i j k : ℕ} (hj : j < k) : (i * k + j) / k = i ∧ (i * k + j) % k = j :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]⟩

/-- **One entry.** From the invariant after `e < k²` entries, `body` reaches the invariant after
`e + 1` entries within `Form.time n β ℓ + 18` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {n k : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Algorithm.Vec n)} {f β ℓ : ℕ} (hk : V.length = k)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) V.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n k β ℓ)) (y : Data 127)
    (hy : Inv w x G V k f (Form.alloc n β ℓ) (y.regs idx) y) (hlt : y.regs idx < k * k) :
    ∃ z, ExecWithin w body y z (Form.time n β ℓ + 18) ∧
      Inv w x G V k f (Form.alloc n β ℓ) (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pg, g_pv, g_beta, g_half, g_res, g_one, g_two, g_dim, g_cnt, g_base, hF0, hF, hk0,
    hk1, hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpG] at hpg g_pg
  rw [hpV] at hpv g_pv
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
  have hkk : k ≤ k * k := Nat.le_mul_self k
  obtain ⟨q, hq⟩ : ∃ q, j / k = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, j % k = r := ⟨_, rfl⟩
  have hqk : q < k := hq ▸ Nat.div_lt_of_lt_mul hlt
  have hrk : r < k := hr ▸ Nat.mod_lt _ hkpos
  have hqV : q < V.length := hk ▸ hqk
  have hrV : r < V.length := hk ▸ hrk
  have hal : alloc n k β ℓ = k * k + 2 + k * k * Form.alloc n β ℓ := rfl
  have hjA : (j + 1) * Form.alloc n β ℓ ≤ k * k * Form.alloc n β ℓ :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * Form.alloc n β ℓ = j * Form.alloc n β ℓ + Form.alloc n β ℓ :=
    Nat.succ_mul _ _
  have hpvk : pV + 1 + V.length < f := hpv.1
  -- the operands
  have hG' : MatAt w y.mem pG G F := matAt_mono (hpg.mono_mem hmem) (by omega)
  have hVq : VecAt w y.mem (y.mem (pV + 2 + q)) V[q] F :=
    vecAt_mono ((hpv.mono_mem hmem).2.2.2 ⟨q, hqV⟩) (by omega)
  have hVr : VecAt w y.mem (y.mem (pV + 2 + r)) V[r] F :=
    vecAt_mono ((hpv.mono_mem hmem).2.2.2 ⟨r, hrV⟩) (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfq : Fits w q := hfit.of_le (by omega)
  have hfjq : Fits w (j / k) := hq ▸ hfq
  have hfr : Fits w r := hfit.of_le (by omega)
  have hfjr : Fits w (j % k) := hr ▸ hfr
  have hfp2 : Fits w (pV + 2) := hfit.of_le (by omega)
  have hfpq : Fits w (pV + 2 + q) := hfit.of_le (by omega)
  have hfpr : Fits w (pV + 2 + r) := hfit.of_le (by omega)
  unfold body
  wram_exec [hj, g_dim, hq, hr, g_pv, g_two, g_pg, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the form `V qᵀ G V r` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs fPx = y.mem (pV + 2 + q) := by subst hx₁; wram_simp
  have e₂ : x₁.regs fPy = y.mem (pV + 2 + r) := by subst hx₁; wram_simp
  have e₃ : x₁.regs fPg = pG := by subst hx₁; wram_simp
  have e₄ : x₁.regs fBeta = radix w := by subst hx₁; wram_simp
  have e₅ : x₁.regs fHalf = w / 2 := by subst hx₁; wram_simp
  have e₆ : x₁.regs fFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 127, 113 ≤ r'.val → r' ≠ t → r' ≠ s → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ fPx := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ fPy := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ fPg := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ fBeta := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ fHalf := fin_ne_of_lt hr' (by decide)
    have n₆ : r' ≠ fFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (Form.exec hw (x₁.comap (natBank (k := 113) (n := 127) (by norm_num)))
    (G := G) (u := V[q]) (v := V[r]) (f := F) (β := β) (ℓ := ℓ) e₄ e₅ e₆
    (by show MatAt w x₁.mem (x₁.regs fPg) G F; rw [e₃, em₁]; exact hG')
    (by show VecAt w x₁.mem (x₁.regs fPx) _ F; rw [e₁, em₁]; exact hVq)
    (by show VecAt w x₁.mem (x₁.regs fPy) _ F; rw [e₂, em₁]; exact hVr)
    hGb hGd (hVb _ (List.getElem_mem hqV)) (hVd _ (List.getElem_mem hqV))
    (hVb _ (List.getElem_mem hrV)) (hVd _ (List.getElem_mem hrV)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs fRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs fFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (Algorithm.form G V[q] V[r]) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + Form.alloc n β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₁ : ∀ r' : Fin 127, 113 ≤ r'.val → y₁.regs r' = y.regs r' ∨ r' = t ∨ r' = s := by
    intro r' hr'
    by_cases h₁ : r' = t
    · exact Or.inr (Or.inl h₁)
    by_cases h₂ : r' = s
    · exact Or.inr (Or.inr h₂)
    exact Or.inl (by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂])
  have k₂ : ∀ r' : Fin 127, 113 ≤ r'.val → r' ≠ t → r' ≠ s → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂]
  have y₁base : y₁.regs base = f + 2 := by
    rw [k₂ base (by decide) (by decide) (by decide), g_base]
  have y₁idx : y₁.regs idx = j := by rw [k₂ idx (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff : Fits w (f + 2 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁base, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pg (by decide) (by decide) (by decide), g_pg, hpG]
  · wram_simp; rw [k₂ pv (by decide) (by decide) (by decide), g_pv, hpV]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [k₂ res (by decide) (by decide) (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₂ two (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [k₂ dim (by decide) (by decide) (by decide), g_dim]
  · wram_simp; rw [k₂ cnt (by decide) (by decide) (by decide), g_cnt]
  · wram_simp; exact y₁base
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · wram_simp; rw [hm₁ (f + 1) (by omega), hk1]
  · by_cases hej : e' = j
    · rw [hej, hq, hr, Algorithm.gramTable_entry G V hqV hrV]
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have he'' : e' < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent e' he''
      have hP := h₄.1
      have r₀ : y₁.mem (f + 2 + e') = y.mem (f + 2 + e') := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 2 + e')) = y.mem (y.mem (f + 2 + e')) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 2 + e') + 1) = y.mem (y.mem (f + 2 + e') + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The Gram table.** For `w ≥ 2`, a Gram matrix `G : Matrix (Fin n) (Fin n) ℚ` at `pg`
(`MatAt`) and a list `V` of `k` vectors of length `n` at `pv` (`VecListAt`) below the frontier `f`,
the radix in `beta`, the half width `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits,
and the largest address `f + alloc n k β ℓ` fitting a word, the program writes the rational table
`gramTable G V` (entries `form G V[j] V[i]`, `Form`) at `f` (`RatTableAt`), leaves `f` in `res` and
advances the frontier past it, at most to `f + alloc n k β ℓ`, within `time n k β ℓ` instructions.
Memory below `f`, the radix, `half`, `pg` and `pv` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) V.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n V.length β ℓ) ∧
      y.regs res = f ∧ RatTableAt w y.mem f (Algorithm.gramTable G V) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hpV] at hpv'
  obtain ⟨hpn, hn, -, -⟩ := hpv'
  have hal : alloc n V.length β ℓ =
      V.length * V.length + 2 + V.length * V.length * Form.alloc n β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hkk : Fits w (V.length * V.length) := hfit.of_le (by omega)
  have hf2k : Fits w (f + 2 + V.length * V.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G V V.length f (Form.alloc n β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpV],
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, fun e' he' => absurd he' (Nat.not_lt_zero _),
      fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt)
    (N := V.length * V.length) (body := body) (Inv w x G V V.length f (Form.alloc n β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x rfl hpg hpv hGb hGd hVb hVd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pg, g_pv, g_beta, g_half, g_res, -, -, -, -, -, hF0, hF, hyk0, hyk1, hent,
    hmem⟩ := hPy
  have hT : V.length * V.length * (Form.time n β ℓ + 18 + 2) + 2 + 11 = time n V.length β ℓ := by
    unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ?_, by omega, hmem, g_beta, g_half, g_pg, g_pv⟩
  refine ⟨⟨by simp, fun row hrow => ?_⟩, hF0, hyk0, hyk1, fun i hi j hj => ?_⟩
  · simp only [List.mem_map] at hrow
    obtain ⟨v, -, rfl⟩ := hrow
    simp
  · have hi' : i < V.length := hi
    have hj' : j < V.length := hj
    have hij : i * V.length + j < V.length * V.length := by nlinarith
    obtain ⟨hd, hm⟩ := rowMajor_div_mod (i := i) hj'
    have h := (hent (i * V.length + j) hij).2.2.2
    rw [hd, hm] at h
    exact h

/-- **The Gram table on renamed registers.** `GramTableW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 127 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Algorithm.Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) V.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n V.length β ℓ) ∧
      y.regs (g res) = f ∧
      RatTableAt w y.mem f (Algorithm.gramTable G V) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpg hpv hGb hGd hVb hVd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end GramTableW


/-! ### The right-hand side of the normal equations -/

namespace RhsW

open RatVec

/-- The Gram matrix of `Form.program` (bank register `Form.pg`). -/
abbrev fPg : Fin 127 := 103
/-- The left vector of `Form.program` (bank register `Form.px`). -/
abbrev fPx : Fin 127 := 104
/-- The right vector of `Form.program` (bank register `Form.py`). -/
abbrev fPy : Fin 127 := 105
/-- The radix of `Form.program` (bank register `Form.beta`). -/
abbrev fBeta : Fin 127 := 106
/-- The half width of `Form.program` (bank register `Form.half`). -/
abbrev fHalf : Fin 127 := 107
/-- The frontier of `Form.program` (bank register `Form.frontier`). -/
abbrev fFrontier : Fin 127 := 108
/-- The result of `Form.program` (bank register `Form.res`). -/
abbrev fRes : Fin 127 := 109
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 127 := 113
/-- Address of the list of vectors `V` (preserved). -/
abbrev pv : Fin 127 := 114
/-- Address of the vector `u` (preserved). -/
abbrev px : Fin 127 := 115
/-- The radix (preserved). -/
abbrev beta : Fin 127 := 116
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 127 := 117
/-- The frontier. -/
abbrev frontier : Fin 127 := 118
/-- The result: the address of the vector, the initial frontier. -/
abbrev res : Fin 127 := 119
/-- Constant one. -/
abbrev one : Fin 127 := 120
/-- Constant two. -/
abbrev two : Fin 127 := 121
/-- The number `k` of vectors. -/
abbrev dim : Fin 127 := 122
/-- The loop index `j`. -/
abbrev idx : Fin 127 := 123
/-- The address `f + 1` of the pointer cells of the result. -/
abbrev out : Fin 127 := 124
/-- Scratch. -/
abbrev t : Fin 127 := 125
/-- Scratch. -/
abbrev s : Fin 127 := 126

/-- The entry `j`: the form `V jᵀ G u` (`Form`), whose address goes into the cell `f + 1 + j`. -/
def body : Code .standard 127 := ram[
  s ← pv + two; t ← s + idx; t ← *t; fPx ← t; fPy ← px;
  fPg ← pg; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪Form.program.rename (natBank (by norm_num))⟫;
  t ← fRes; s ← out + idx; *s ← t; frontier ← fFrontier; idx ← idx + one ]

/-- **The right-hand side** `(V jᵀ G u)_j` of the normal equations: the length cell and the `k`
pointer cells at the frontier `f`, then `body` for `j = 0, …, k - 1`. -/
def program : Code .standard 127 := ram[
  one ← #1; two ← #2; dim ← *pv;
  res ← frontier; *res ← dim; t ← dim + one; frontier ← frontier + t;
  out ← res + one; idx ← #0;
  while idx < dim do [ ⟪body⟫ ] ]

/-- The instruction bound, for dimension `n`, `k` vectors and entries of at most `β` bits and `ℓ`
digits. -/
def time (n k β ℓ : ℕ) : ℕ := k * (Form.time n β ℓ + 16) + 11

/-- The cells allocated at the frontier: the vector and `k` forms. -/
def alloc (n k β ℓ : ℕ) : ℕ := k + 1 + k * Form.alloc n β ℓ

/-- The invariant of the loop after `j` rounds, for the initial data `x`, the initial frontier `f`
and the cells `A` allocated by a round. -/
def Inv (w : ℕ) (x : Data 127) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (V : List (Algorithm.Vec n)) (u : Algorithm.Vec n) (k f A j : ℕ) (y : Data 127) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pv = x.regs pv ∧ y.regs px = x.regs px ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs dim = k ∧ y.regs out = f + 1 ∧
    f + k + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + k + 1 + j * A ∧ y.mem f = k ∧
    (∀ i < j, f + k + 1 ≤ y.mem (f + 1 + i) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + i)) ((Algorithm.rhsList G V u).getD i 0)
        (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One entry.** From the invariant after `j < k` rounds, `body` reaches the invariant after
`j + 1` rounds within `Form.time n β ℓ + 14` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {n k : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n}
    {f β ℓ : ℕ} (hk : V.length = k)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) V.get f)
    (hpx : VecAt w x.mem (x.regs px) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + alloc n k β ℓ)) (y : Data 127)
    (hy : Inv w x G V u k f (Form.alloc n β ℓ) (y.regs idx) y) (hlt : y.regs idx < k) :
    ∃ z, ExecWithin w body y z (Form.time n β ℓ + 14) ∧
      Inv w x G V u k f (Form.alloc n β ℓ) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pg, g_pv, g_px, g_beta, g_half, g_res, g_one, g_two, g_dim, g_out, hF0, hF, hk0,
    hent, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hpG] at hpg g_pg
  rw [hpV] at hpv g_pv
  rw [hpX] at hpx g_px
  have hjV : j < V.length := hk ▸ hlt
  have hal : alloc n k β ℓ = k + 1 + k * Form.alloc n β ℓ := rfl
  have hjA : (j + 1) * Form.alloc n β ℓ ≤ k * Form.alloc n β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * Form.alloc n β ℓ = j * Form.alloc n β ℓ + Form.alloc n β ℓ :=
    Nat.succ_mul _ _
  have hpvk : pV + 1 + V.length < f := hpv.1
  -- the operands
  have hG' : MatAt w y.mem pG G F := matAt_mono (hpg.mono_mem hmem) (by omega)
  have hVj : VecAt w y.mem (y.mem (pV + 2 + j)) V[j] F :=
    vecAt_mono ((hpv.mono_mem hmem).2.2.2 ⟨j, hjV⟩) (by omega)
  have hU : VecAt w y.mem pX u F := vecAt_mono (hpx.mono_mem hmem) (by omega)
  have hfp2 : Fits w (pV + 2) := hfit.of_le (by omega)
  have hfpj : Fits w (pV + 2 + j) := hfit.of_le (by omega)
  unfold body
  wram_exec [hj, g_pv, g_two, g_px, g_pg, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the form `V jᵀ G u` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs fPx = y.mem (pV + 2 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs fPy = pX := by subst hx₁; wram_simp
  have e₃ : x₁.regs fPg = pG := by subst hx₁; wram_simp
  have e₄ : x₁.regs fBeta = radix w := by subst hx₁; wram_simp
  have e₅ : x₁.regs fHalf = w / 2 := by subst hx₁; wram_simp
  have e₆ : x₁.regs fFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 127, 113 ≤ r'.val → r' ≠ t → r' ≠ s → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ fPx := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ fPy := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ fPg := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ fBeta := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ fHalf := fin_ne_of_lt hr' (by decide)
    have n₆ : r' ≠ fFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (Form.exec hw (x₁.comap (natBank (k := 113) (n := 127) (by norm_num)))
    (G := G) (u := V[j]) (v := u) (f := F) (β := β) (ℓ := ℓ) e₄ e₅ e₆
    (by show MatAt w x₁.mem (x₁.regs fPg) G F; rw [e₃, em₁]; exact hG')
    (by show VecAt w x₁.mem (x₁.regs fPx) _ F; rw [e₁, em₁]; exact hVj)
    (by show VecAt w x₁.mem (x₁.regs fPy) _ F; rw [e₂, em₁]; exact hU)
    hGb hGd (hVb _ (List.getElem_mem hjV)) (hVd _ (List.getElem_mem hjV)) hub hud
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs fRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs fFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (Algorithm.form G V[j] u) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + Form.alloc n β ℓ := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ r' : Fin 127, 113 ≤ r'.val → r' ≠ t → r' ≠ s → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂]
  have y₁out : y₁.regs out = f + 1 := by
    rw [k₂ out (by decide) (by decide) (by decide), g_out]
  have y₁idx : y₁.regs idx = j := by rw [k₂ idx (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfo : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁out, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pg (by decide) (by decide) (by decide), g_pg, hpG]
  · wram_simp; rw [k₂ pv (by decide) (by decide) (by decide), g_pv, hpV]
  · wram_simp; rw [k₂ px (by decide) (by decide) (by decide), g_px, hpX]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [k₂ res (by decide) (by decide) (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₂ two (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [k₂ dim (by decide) (by decide) (by decide), g_dim]
  · wram_simp; exact y₁out
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · by_cases hij : i = j
    · rw [hij, show (Algorithm.rhsList G V u).getD j 0 = Algorithm.form G V[j] u from
        Algorithm.rhsList_getD G V u ⟨j, hjV⟩]
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have hi' : i < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i hi'
      have hP := h₄.1
      have r₀ : y₁.mem (f + 1 + i) = y.mem (f + 1 + i) := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 1 + i)) = y.mem (y.mem (f + 1 + i)) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 1 + i) + 1) = y.mem (y.mem (f + 1 + i) + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The right-hand side.** For `w ≥ 2`, a Gram matrix `G` at `pg` (`MatAt`), a list `V` of `k`
vectors at `pv` (`VecListAt`) and a vector `u` at `px` (`VecAt`) below the frontier `f`, the radix
in `beta`, the half width `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and the
largest address `f + alloc n k β ℓ` fitting a word, the program writes the vector of
`(rhsList G V u).getD j 0 = V jᵀ G u` (the right-hand side of the normal equations, as `RatSolveW`
takes it) at `f` (`VecAt`), leaves `f` in `res` and advances the frontier past it, at most to
`f + alloc n k β ℓ`, within `time n k β ℓ` instructions. Memory below `f`, the radix, `half`, `pg`,
`pv` and `px` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) V.get f)
    (hpx : VecAt w x.mem (x.regs px) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n V.length β ℓ) ∧
      y.regs res = f ∧
      VecAt w y.mem f (fun i : Fin V.length => (Algorithm.rhsList G V u).getD i 0)
        (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv ∧ y.regs px = x.regs px := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hpV] at hpv'
  obtain ⟨hpn, hn, -, -⟩ := hpv'
  have hal : alloc n V.length β ℓ = V.length + 1 + V.length * Form.alloc n β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hk1 : Fits w (V.length + 1) := hfit.of_le (by omega)
  have hfk : Fits w (f + (V.length + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G V u V.length f (Form.alloc n β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpV], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := dim)
    (N := V.length) (body := body) (Inv w x G V u V.length f (Form.alloc n β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x rfl hpg hpv hpx hGb hGd hVb hVd hub hud hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pg, g_pv, g_px, g_beta, g_half, g_res, -, -, -, -, hF0, hF, hyk, hent, hmem⟩ := hPy
  have hT : V.length * (Form.time n β ℓ + 14 + 2) + 2 + 9 = time n V.length β ℓ := by
    unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk, fun i => ?_⟩, by omega, hmem,
    g_beta, g_half, g_pg, g_pv, g_px⟩
  exact (hent i i.2).2.2.2

/-- **The right-hand side on renamed registers.** `RhsW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 127 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Algorithm.Vec n)}
    {u : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) V.get f)
    (hpx : VecAt w x.mem (x.regs (g px)) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n V.length β ℓ) ∧
      y.regs (g res) = f ∧
      VecAt w y.mem f (fun i : Fin V.length => (Algorithm.rhsList G V u).getD i 0)
        (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g px) = x.regs (g px) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpv hpx hGb hGd hVb hVd hub hud hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end RhsW


/-! ### Differences of vectors -/

namespace VecSubW

open RatVec

/-- `RatSub.time` is monotone. -/
theorem ratSub_time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatSub.time n l ≤ RatSub.time n' l' := by
  unfold RatSub.time
  gcongr

/-- `RatSub.alloc` is monotone. -/
theorem ratSub_alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatSub.alloc n l ≤ RatSub.alloc n' l' := by
  unfold RatSub.alloc
  gcongr

/-- The first operand of `RatSub` (bank register `RatArith.pa`). -/
abbrev rPa : Fin 89 := 57
/-- The second operand of `RatSub` (bank register `RatArith.pb`). -/
abbrev rPb : Fin 89 := 58
/-- The radix of `RatSub` (bank register `RatArith.beta`). -/
abbrev rBeta : Fin 89 := 59
/-- The half width of `RatSub` (bank register `RatArith.half`). -/
abbrev rHalf : Fin 89 := 60
/-- The frontier of `RatSub` (bank register `RatArith.frontier`). -/
abbrev rFrontier : Fin 89 := 61
/-- The result of `RatSub` (bank register `RatArith.res`). -/
abbrev rRes : Fin 89 := 62
/-- Address of the first vector `u` (preserved). -/
abbrev pa : Fin 89 := 77
/-- Address of the second vector `v` (preserved). -/
abbrev pb : Fin 89 := 78
/-- The radix (preserved). -/
abbrev beta : Fin 89 := 79
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 89 := 80
/-- The frontier. -/
abbrev frontier : Fin 89 := 81
/-- The result: the address of the vector `u - v`, the initial frontier. -/
abbrev res : Fin 89 := 82
/-- Constant one. -/
abbrev one : Fin 89 := 83
/-- The length `n`. -/
abbrev len : Fin 89 := 84
/-- The loop index `i`. -/
abbrev idx : Fin 89 := 85
/-- The address `f + 1` of the pointer cells of the result. -/
abbrev out : Fin 89 := 86
/-- Scratch. -/
abbrev t : Fin 89 := 87
/-- Scratch. -/
abbrev s : Fin 89 := 88

/-- The entry `i`: the pointers to `u i` and `v i`, the difference `u i - v i` (`RatSub`), whose
address goes into the cell `f + 1 + i`. -/
def body : Code .standard 89 := ram[
  t ← pa + one; t ← t + idx; t ← *t; rPa ← t;
  s ← pb + one; s ← s + idx; s ← *s; rPb ← s;
  rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatSub.program.rename (natBank (by norm_num))⟫;
  t ← rRes; s ← out + idx; *s ← t; frontier ← rFrontier; idx ← idx + one ]

/-- **The difference** `u - v` of two vectors of length `n`: the length cell and the `n` pointer
cells at the frontier `f`, then `body` for `i = 0, …, n - 1`. -/
def program : Code .standard 89 := ram[
  one ← #1; len ← *pa; res ← frontier; *res ← len; t ← len + one; frontier ← frontier + t;
  out ← res + one; idx ← #0;
  while idx < len do [ ⟪body⟫ ] ]

/-- The instruction bound, for length `n` and entries of at most `β` bits and `ℓ` digits. -/
def time (n β ℓ : ℕ) : ℕ := n * (RatSub.time (2 * β) (2 * ℓ) + 18) + 10

/-- The cells allocated at the frontier: the vector and `n` differences. -/
def alloc (n β ℓ : ℕ) : ℕ := n + 1 + n * RatSub.alloc (2 * β) (2 * ℓ)

/-- The invariant of the loop after `j` rounds, for the initial data `x`, the initial frontier `f`
and the cells `A` allocated by a round. -/
def Inv (w : ℕ) (x : Data 89) {n : ℕ} (u v : Fin n → ℚ) (f A j : ℕ) (y : Data 89) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs len = n ∧
    y.regs out = f + 1 ∧
    f + n + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + n + 1 + j * A ∧ y.mem f = n ∧
    (∀ i : Fin n, (i : ℕ) < j → f + n + 1 ≤ y.mem (f + 1 + i) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
      y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1) ∧
      RatAt w y.mem (y.mem (f + 1 + i)) (u i - v i) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One entry.** From the invariant after `j < n` rounds, `body` reaches the invariant after
`j + 1` rounds within `RatSub.time (2 β) (2 ℓ) + 16` instructions. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 89) {n : ℕ} {u v : Fin n → ℚ} {f β ℓ : ℕ}
    (hpa : VecAt w x.mem (x.regs pa) u f) (hpb : VecAt w x.mem (x.regs pb) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n β ℓ)) (y : Data 89)
    (hy : Inv w x u v f (RatSub.alloc (2 * β) (2 * ℓ)) (y.regs idx) y) (hlt : y.regs idx < n) :
    ∃ z, ExecWithin w body y z (RatSub.time (2 * β) (2 * ℓ) + 16) ∧
      Inv w x u v f (RatSub.alloc (2 * β) (2 * ℓ)) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pa, g_pb, g_beta, g_half, g_res, g_one, g_len, g_out, hF0, hF, hk0, hent,
    hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa g_pa
  rw [hpB] at hpb g_pb
  have hal : alloc n β ℓ = n + 1 + n * RatSub.alloc (2 * β) (2 * ℓ) := rfl
  have hjA : (j + 1) * RatSub.alloc (2 * β) (2 * ℓ) ≤ n * RatSub.alloc (2 * β) (2 * ℓ) :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (j + 1) * RatSub.alloc (2 * β) (2 * ℓ) =
      j * RatSub.alloc (2 * β) (2 * ℓ) + RatSub.alloc (2 * β) (2 * ℓ) := Nat.succ_mul _ _
  have hpk : pA + n < f := hpa.1
  have hpk' : pB + n < f := hpb.1
  -- the operands
  have hRu : RatAt w y.mem (y.mem (pA + 1 + j)) (u ⟨j, hlt⟩) F :=
    (vecAt_mono (hpa.mono_mem hmem) (show f ≤ F by omega)).2.2 ⟨j, hlt⟩
  have hRv : RatAt w y.mem (y.mem (pB + 1 + j)) (v ⟨j, hlt⟩) F :=
    (vecAt_mono (hpb.mono_mem hmem) (show f ≤ F by omega)).2.2 ⟨j, hlt⟩
  -- the sizes
  have hub' := hub ⟨j, hlt⟩
  have hud' := hud ⟨j, hlt⟩
  have hvb' := hvb ⟨j, hlt⟩
  have hvd' := hvd ⟨j, hlt⟩
  have htm := ratSub_time_mono
    (show ratBits (u ⟨j, hlt⟩) + ratBits (v ⟨j, hlt⟩) ≤ 2 * β by omega)
    (show ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩) ≤ 2 * ℓ by omega)
  have ham := ratSub_alloc_mono
    (show ratBits (u ⟨j, hlt⟩) + ratBits (v ⟨j, hlt⟩) ≤ 2 * β by omega)
    (show ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩) ≤ 2 * ℓ by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa : Fits w (pA + 1 + j) := hfit.of_le (by omega)
  have hfb : Fits w (pB + 1 + j) := hfit.of_le (by omega)
  have hfa1 : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfb1 : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pa, g_pb, g_one, hj, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  -- the difference `u j - v j` at `F`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs rPa = y.mem (pA + 1 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs rPb = y.mem (pB + 1 + j) := by subst hx₁; wram_simp
  have e₃ : x₁.regs rBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs rFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 89, 77 ≤ r'.val → r' ≠ t → r' ≠ s → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ rPa := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ rPb := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ rBeta := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ rHalf := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ rFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (RatSub.exec hw (x₁.comap (natBank (k := 77) (n := 89) (by norm_num)))
    (q₁ := u ⟨j, hlt⟩) (q₂ := v ⟨j, hlt⟩) (f := F) e₃ e₄ e₅
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [e₁, em₁]; exact hRu)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [e₂, em₁]; exact hRv)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hR₁, hp₁, hq₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hR₁' : RatAt w y₁.mem F (u ⟨j, hlt⟩ - v ⟨j, hlt⟩) F₁ := hF₁ ▸ hR₁
  have hhi₁' : F₁ ≤ F + RatSub.alloc (ratBits (u ⟨j, hlt⟩) + ratBits (v ⟨j, hlt⟩))
      (ratDigits w (u ⟨j, hlt⟩) + ratDigits w (v ⟨j, hlt⟩)) := hF₁ ▸ hhi₁
  have hFF₁ : F + 1 < F₁ := hR₁'.1
  have k₂ : ∀ r' : Fin 89, 77 ≤ r'.val → r' ≠ t → r' ≠ s → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₁ r' (natBank_ne _ hr'), g₁ r' hr' h₁ h₂]
  have y₁out : y₁.regs out = f + 1 := by
    rw [k₂ out (by decide) (by decide) (by decide), g_out]
  have y₁idx : y₁.regs idx = j := by rw [k₂ idx (by decide) (by decide) (by decide), hj]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfo : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁out, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun a ha => ?_⟩,
    by wram_simp⟩
  · wram_simp; rw [k₂ pa (by decide) (by decide) (by decide), g_pa, hpA]
  · wram_simp; rw [k₂ pb (by decide) (by decide) (by decide), g_pb, hpB]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [k₂ res (by decide) (by decide) (by decide), g_res]
  · wram_simp; exact y₁one
  · wram_simp; rw [k₂ len (by decide) (by decide) (by decide), g_len]
  · wram_simp; exact y₁out
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · by_cases hij : (i : ℕ) = j
    · have hi' : i = ⟨j, hlt⟩ := Fin.ext hij
      subst hi'
      wram_simp
      refine ⟨by omega, hp₁, hq₁, ?_⟩
      exact ratAt_update_of_lt hR₁' (by omega) (by omega) (by omega)
    · have hi' : (i : ℕ) < j := by omega
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hent i hi'
      have hP := h₄.1
      have r₀ : y₁.mem (f + 1 + i) = y.mem (f + 1 + i) := hm₁ _ (by omega)
      have r₁ : y₁.mem (y.mem (f + 1 + i)) = y.mem (y.mem (f + 1 + i)) := hm₁ _ (by omega)
      have r₂ : y₁.mem (y.mem (f + 1 + i) + 1) = y.mem (y.mem (f + 1 + i) + 1) :=
        hm₁ _ (by omega)
      wram_simp [r₀, r₁, r₂]
      refine ⟨h₁, h₂, h₃, ?_⟩
      exact ratAt_update_of_lt ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega))
        (by omega) (by omega) (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The difference of two vectors.** For `w ≥ 2`, vectors `u, v : Fin n → ℚ` at `pa` and `pb`
below the frontier `f` (`VecAt`), the radix in `beta`, the half width `w / 2` in `half`, entries of
at most `β` bits and `ℓ` digits, and the largest address `f + alloc n β ℓ` fitting a word, the
program writes the vector `u - v` at `f` (`VecAt`: the length cell `f`, the pointer cells
`f + 1 + i`, and the entries at or above `f + n + 1`, each with its two pointers above it), leaves
`f` in `res` and advances the frontier past it, at most to `f + alloc n β ℓ`, within `time n β ℓ`
instructions. Memory below `f`, the radix, `half`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 89) {n : ℕ} {u v : Fin n → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : VecAt w x.mem (x.regs pa) u f) (hpb : VecAt w x.mem (x.regs pb) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n β ℓ)) :
    ∃ y, ExecWithin w program x y (time n β ℓ) ∧
      y.regs res = f ∧ VecAt w y.mem f (u - v) (y.regs frontier) ∧
      (∀ i : Fin n, f + n + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs frontier ≤ f + alloc n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  have hpa' := hpa
  rw [hpA] at hpa'
  obtain ⟨hpn, hn, -⟩ := hpa'
  have hal : alloc n β ℓ = n + 1 + n * RatSub.alloc (2 * β) (2 * ℓ) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hk1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hfk : Fits w (f + (n + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, hn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x u v f (RatSub.alloc (2 * β) (2 * ℓ)) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hpA], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := len) (N := n)
    (body := body) (Inv w x u v f (RatSub.alloc (2 * β) (2 * ℓ)))
    (fun y hy => hy.2.2.2.2.2.2.1)
    (body_exec hw x hpa hpb hub hud hvb hvd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pa, g_pb, g_beta, g_half, g_res, -, -, -, hF0, hF, hyk, hent, hmem⟩ := hPy
  have hT : n * (RatSub.time (2 * β) (2 * ℓ) + 16 + 2) + 2 + 8 = time n β ℓ := by
    unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk, fun i => ?_⟩,
    fun i => ?_, by omega, hmem, g_beta, g_half, g_pa, g_pb⟩
  · exact (hent i i.2).2.2.2
  · exact ⟨(hent i i.2).1, (hent i i.2).2.1, (hent i i.2).2.2.1⟩

/-- **The difference on renamed registers.** `VecSubW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 89 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {u v : Fin n → ℚ} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpa : VecAt w x.mem (x.regs (g pa)) u f) (hpb : VecAt w x.mem (x.regs (g pb)) v f)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hvb : ∀ i, ratBits (v i) ≤ β) (hvd : ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n β ℓ) ∧
      y.regs (g res) = f ∧ VecAt w y.mem f (u - v) (y.regs (g frontier)) ∧
      (∀ i : Fin n, f + n + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs (g frontier) ≤ f + alloc n β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpb hub hud hvb hvd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end VecSubW


/-! ### The projection onto the span of a list of vectors -/

namespace ProjW

open RatVec

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 143 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 143 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 143 := 2
/-- The length of `ZeroVecW` (bank register `ZeroVecW.len`). -/
abbrev zLen : Fin 143 := 0
/-- The frontier of `ZeroVecW` (bank register `ZeroVecW.frontier`). -/
abbrev zFrontier : Fin 143 := 1
/-- The result of `ZeroVecW` (bank register `ZeroVecW.res`). -/
abbrev zRes : Fin 143 := 2
/-- The list of vectors of `LinComb` (bank register `LinComb.pv`). -/
abbrev lPv : Fin 143 := 90
/-- The coefficients of `LinComb` (bank register `LinComb.pc`). -/
abbrev lPc : Fin 143 := 91
/-- The radix of `LinComb` (bank register `LinComb.beta`). -/
abbrev lBeta : Fin 143 := 92
/-- The half width of `LinComb` (bank register `LinComb.half`). -/
abbrev lHalf : Fin 143 := 93
/-- The frontier of `LinComb` (bank register `LinComb.frontier`). -/
abbrev lFrontier : Fin 143 := 94
/-- The result of `LinComb` (bank register `LinComb.res`). -/
abbrev lRes : Fin 143 := 95
/-- The table of `RatSolveW` (bank register `RatSolveW.pa`). -/
abbrev sPa : Fin 143 := 111
/-- The right-hand side of `RatSolveW` (bank register `RatSolveW.pb`). -/
abbrev sPb : Fin 143 := 112
/-- The radix of `RatSolveW` (bank register `RatSolveW.beta`). -/
abbrev sBeta : Fin 143 := 113
/-- The half width of `RatSolveW` (bank register `RatSolveW.half`). -/
abbrev sHalf : Fin 143 := 114
/-- The frontier of `RatSolveW` (bank register `RatSolveW.frontier`). -/
abbrev sFrontier : Fin 143 := 115
/-- The solution of `RatSolveW` (bank register `RatSolveW.res`). -/
abbrev sRes : Fin 143 := 116
/-- The flag of `RatSolveW` (bank register `RatSolveW.flag`). -/
abbrev sFlag : Fin 143 := 117
/-- The Gram matrix of `GramTableW` (bank register `GramTableW.pg`). -/
abbrev gPg : Fin 143 := 113
/-- The list of vectors of `GramTableW` (bank register `GramTableW.pv`). -/
abbrev gPv : Fin 143 := 114
/-- The radix of `GramTableW` (bank register `GramTableW.beta`). -/
abbrev gBeta : Fin 143 := 115
/-- The half width of `GramTableW` (bank register `GramTableW.half`). -/
abbrev gHalf : Fin 143 := 116
/-- The frontier of `GramTableW` (bank register `GramTableW.frontier`). -/
abbrev gFrontier : Fin 143 := 117
/-- The result of `GramTableW` (bank register `GramTableW.res`). -/
abbrev gRes : Fin 143 := 118
/-- The Gram matrix of `RhsW` (bank register `RhsW.pg`). -/
abbrev hPg : Fin 143 := 113
/-- The list of vectors of `RhsW` (bank register `RhsW.pv`). -/
abbrev hPv : Fin 143 := 114
/-- The vector of `RhsW` (bank register `RhsW.px`). -/
abbrev hPx : Fin 143 := 115
/-- The radix of `RhsW` (bank register `RhsW.beta`). -/
abbrev hBeta : Fin 143 := 116
/-- The half width of `RhsW` (bank register `RhsW.half`). -/
abbrev hHalf : Fin 143 := 117
/-- The frontier of `RhsW` (bank register `RhsW.frontier`). -/
abbrev hFrontier : Fin 143 := 118
/-- The result of `RhsW` (bank register `RhsW.res`). -/
abbrev hRes : Fin 143 := 119
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 143 := 127
/-- Address of the list of vectors `V` (preserved). -/
abbrev pv : Fin 143 := 128
/-- Address of the vector `u` (preserved). -/
abbrev px : Fin 143 := 129
/-- The radix (preserved). -/
abbrev beta : Fin 143 := 130
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 143 := 131
/-- The frontier. -/
abbrev frontier : Fin 143 := 132
/-- The result: the address of the projection, the initial frontier. -/
abbrev res : Fin 143 := 133
/-- Constant one. -/
abbrev one : Fin 143 := 134
/-- The dimension `n`. -/
abbrev dim : Fin 143 := 135
/-- The flag of the solver. -/
abbrev fl : Fin 143 := 136
/-- The address of the vector of coefficients. -/
abbrev cv : Fin 143 := 137
/-- The address of the Gram table. -/
abbrev tg : Fin 143 := 138
/-- The address of the right-hand side. -/
abbrev tr : Fin 143 := 139
/-- The address of the linear combination. -/
abbrev tl : Fin 143 := 140
/-- The number `k` of vectors. -/
abbrev kk : Fin 143 := 141
/-- Scratch. -/
abbrev t : Fin 143 := 142

/-- The coefficients: the solution of the normal equations if the solver found one (`fl = 1`),
and otherwise the zero vector of length `k` (`ZeroVecW`). -/
def coeffs : Code .standard 143 := ram[
  if fl = one then [ cv ← cv ] else [
    kk ← *pv; zLen ← kk; zFrontier ← frontier;
    ⟪ZeroVecW.program.rename (natBank (by norm_num))⟫;
    cv ← zRes; frontier ← zFrontier ] ]

/-- **The coefficients.** With the flag of the solver in `fl` for the result `os` of the solver,
and on success the solution vector at `cv` below the frontier `F`, `coeffs` leaves at `cv` the
vector of `(os.getD []).getD j 0` (the solution, or `0`) below the frontier, within
`ZeroVecW.time k + 8` instructions and `ZeroVecW.alloc k` cells. -/
theorem coeffs_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 143) {k F pV : ℕ} {os : Option (List ℚ)}
    (hone : x.regs one = 1) (hpv : x.regs pv = pV) (hk : x.mem pV = k)
    (hF : x.regs frontier = F) (hfl : x.regs fl = if os.isSome then 1 else 0)
    (hsol : ∀ sol, os = some sol →
      VecAt w x.mem (x.regs cv) (fun j : Fin k => sol.getD j 0) F)
    (hfit : Fits w (F + ZeroVecW.alloc k)) :
    ∃ y, ExecWithin w coeffs x y (ZeroVecW.time k + 8) ∧
      VecAt w y.mem (y.regs cv) (fun j : Fin k => (os.getD []).getD j 0) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + ZeroVecW.alloc k ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 143, 127 ≤ q.val → q ≠ cv → q ≠ frontier → q ≠ kk → y.regs q = x.regs q := by
  unfold coeffs
  rcases os with _ | sol
  · -- no solution: the zero vector at `F`
    have hfl0 : x.regs fl = 0 := hfl
    wram_exec [hfl0, hone, hpv, hk, hF]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (ZeroVecW.exec hw (x₁.comap (natBank (k := 10) (n := 143) (by norm_num)))
      (k := k) (f := F) (by show x₁.regs zLen = k; subst hx₁; wram_simp)
      (by show x₁.regs zFrontier = F; subst hx₁; wram_simp) hfit)
      renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
    have hres₁' : y₁.regs zRes = F := hres₁
    have hfr₁' : y₁.regs zFrontier = F + ZeroVecW.alloc k := hfr₁
    have hV₁' : VecAt w y₁.mem F (fun _ : Fin k => (0 : ℚ)) (F + ZeroVecW.alloc k) := hfr₁ ▸ hV₁
    wram_exec [hres₁', hfr₁']
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq h₁ h₂ h₃ => ?_⟩
    · wram_simp [Option.getD_none, List.getD_nil]
      exact hV₁'
    · wram_simp
      rw [hmem₁ a ha, em₁]
    · have n₁ : q ≠ zLen := fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ zFrontier := fin_ne_of_lt hq (by decide)
      wram_simp
      rw [hout₁ q (natBank_ne _ (by omega))]
      subst hx₁; wram_simp
  · -- the solution
    have hfl1 : x.regs fl = 1 := hfl
    wram_exec [hfl1, hone]
    refine ⟨?_, by wram_simp [hF]; omega, by wram_simp [hF]; omega, fun a ha => by wram_simp,
      fun q hq h₁ h₂ h₃ => by wram_simp⟩
    wram_simp [hF, Option.getD_some]
    exact hsol sol rfl


/-- The first part of the projection: the length cell and the `n` pointer cells of the result
reserved at the frontier `f`, the Gram table (`GramTableW`) and the right-hand side (`RhsW`) of the
normal equations, and their solution (`RatSolveW`), whose flag goes to `fl` and whose solution
vector to `cv`. -/
def front : Code .standard 143 := ram[
  one ← #1; dim ← *px; res ← frontier; *res ← dim; t ← dim + one; frontier ← frontier + t;
  gPg ← pg; gPv ← pv; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪GramTableW.program.rename (natBank (by norm_num))⟫;
  tg ← gRes; frontier ← gFrontier;
  hPg ← pg; hPv ← pv; hPx ← px; hBeta ← beta; hHalf ← half; hFrontier ← frontier;
  ⟪RhsW.program.rename (natBank (by norm_num))⟫;
  tr ← hRes; frontier ← hFrontier;
  sPa ← tg; sPb ← tr; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪RatSolveW.program.rename (natBank (by norm_num))⟫;
  fl ← sFlag; cv ← sRes; frontier ← sFrontier ]

/-- The last part of the projection: the linear combination of `V` with the coefficients at `cv`
(`LinComb`), and its `n` pointers copied into the cells `f + 1 + i` (`ArrayCopy`). -/
def back : Code .standard 143 := ram[
  lPv ← pv; lPc ← cv; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  tl ← lRes; frontier ← lFrontier;
  cSrc ← tl + one; cDst ← res + one; cLen ← dim;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫ ]

/-- **The projection** `projF G V u` of `u` onto the span of the list `V`: the length cell and
the `n` pointer cells of the result reserved at the frontier `f`; the Gram table (`GramTableW`) and
the right-hand side (`RhsW`) of the normal equations; their solution (`RatSolveW`); the
coefficients (`coeffs`: the solution, or `0` if there is none); the linear combination of `V`
with the coefficients (`LinComb`); and its `n` pointers copied into the reserved cells
(`ArrayCopy`). -/
def program : Code .standard 143 := ram[ ⟪front⟫; ⟪coeffs⟫; ⟪back⟫ ]

/-- The instruction bound of `front`. -/
def frontTime (n k β ℓ : ℕ) : ℕ :=
  GramTableW.time n k β ℓ + RhsW.time n k β ℓ +
    RatSolveW.time k k (Proj.formBits n β) (Proj.solBits k (Proj.formBits n β)) + 30

/-- The cells allocated by `front`. -/
def frontAlloc (n k β ℓ : ℕ) : ℕ :=
  n + 1 + GramTableW.alloc n k β ℓ + RhsW.alloc n k β ℓ +
    RatSolveW.alloc k k (Proj.formBits n β) (Proj.solBits k (Proj.formBits n β))

/-- The instruction bound, for dimension `n`, `k` vectors and entries of at most `β` bits and `ℓ`
digits: the Gram table and the right-hand side at `(β, ℓ)`, the solver at the bit bound
`formBits n β` of the normal equations and the bit length `solBits k (formBits n β)` of its
entries, the zero vector, and the linear combination at the sizes `(β + coeffBits n k β,
ℓ + coeffBits n k β)` of the vectors and the coefficients. -/
def time (n k β ℓ : ℕ) : ℕ :=
  GramTableW.time n k β ℓ + RhsW.time n k β ℓ +
    RatSolveW.time k k (Proj.formBits n β) (Proj.solBits k (Proj.formBits n β)) +
    ZeroVecW.time k + LinComb.time n k (β + Proj.coeffBits n k β) (ℓ + Proj.coeffBits n k β) +
    7 * n + 60

/-- The cells allocated at the frontier: the vector, then the allocations of the routines, with
the sizes of `time`. -/
def alloc (n k β ℓ : ℕ) : ℕ :=
  n + 1 + GramTableW.alloc n k β ℓ + RhsW.alloc n k β ℓ +
    RatSolveW.alloc k k (Proj.formBits n β) (Proj.solBits k (Proj.formBits n β)) +
    ZeroVecW.alloc k + LinComb.alloc n k (β + Proj.coeffBits n k β) (ℓ + Proj.coeffBits n k β)

/-- **The first part.** `front` reserves the header of the result at `f`, and leaves in `fl` the
flag of the solver on the normal equations and in `cv` its solution (if any) below the frontier,
within `frontTime` instructions and `frontAlloc` cells. -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 143) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) V.get f)
    (hpx : VecAt w x.mem (x.regs px) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + frontAlloc n V.length β ℓ)) :
    ∃ y, ExecWithin w front x y (frontTime n V.length β ℓ) ∧
      y.regs fl = (if (ratSolve (Proj.normalSystem G V u)).solution.isSome then 1 else 0) ∧
      (∀ sol, (ratSolve (Proj.normalSystem G V u)).solution = some sol →
        VecAt w y.mem (y.regs cv) (fun j : Fin V.length => sol.getD j 0) (y.regs frontier)) ∧
      f + n + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + frontAlloc n V.length β ℓ ∧
      y.mem f = n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pg = x.regs pg ∧ y.regs pv = x.regs pv ∧ y.regs px = x.regs px ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧
      y.regs dim = n := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hpG] at hpg ⊢
  rw [hpV] at hpv ⊢
  rw [hpX] at hpx ⊢
  have hpx' := hpx
  obtain ⟨hpxn, hxn, -⟩ := hpx'
  have hpv' := hpv
  obtain ⟨hpvn, hvk, -, -⟩ := hpv'
  obtain ⟨hbA, hbr⟩ := Proj.normal_bounds hw hGb hGd hVb hVd hub hud
  have hAm := Proj.ratSolveW_alloc_mono (m := V.length) (n := V.length)
    (b := Proj.formBits n β) (Proj.log_stageEntryBound_le V.length (Proj.formBits n β))
  have hal : frontAlloc n V.length β ℓ = n + 1 + GramTableW.alloc n V.length β ℓ +
      RhsW.alloc n V.length β ℓ + RatSolveW.alloc V.length V.length (Proj.formBits n β)
        (Proj.solBits V.length (Proj.formBits n β)) := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hn1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hfn : Fits w (f + (n + 1)) := hfit.of_le (by omega)
  unfold front
  -- 1. the header and the Gram table at `f + (n + 1)`
  wram_exec [hpX, hxn, hf, hpG, hpV, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have hM₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hM₁f : x₁.mem f = n := by subst hx₁; wram_simp
  wram_call (GramTableW.exec hw (x₁.comap (natBank (k := 127) (n := 143) (by norm_num)))
    (G := G) (V := V) (f := f + (n + 1)) (β := β) (ℓ := ℓ)
    (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs gHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs gFrontier = f + (n + 1); subst hx₁; wram_simp)
    (by show MatAt w x₁.mem (x₁.regs gPg) G (f + (n + 1))
        rw [show x₁.regs gPg = pG by subst hx₁; wram_simp]
        exact matAt_mono (hpg.mono_mem hM₁) (by omega))
    (by show VecListAt w x₁.mem (x₁.regs gPv) V.get (f + (n + 1))
        rw [show x₁.regs gPv = pV by subst hx₁; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hM₁) (by omega))
    hGb hGd hVb hVd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs gRes = f + (n + 1) := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs gFrontier = F := ⟨_, rfl⟩
  have hT₁' : RatTableAt w y₁.mem (f + (n + 1)) (Algorithm.gramTable G V) F₁ := hF₁ ▸ hT₁
  have hhi₁' : F₁ ≤ f + (n + 1) + GramTableW.alloc n V.length β ℓ := hF₁ ▸ hhi₁
  have hlo₁ : f + (n + 1) + 1 < F₁ := hT₁'.lt
  have hM₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a (by omega), hM₁ a ha]
  have hM₂f : y₁.mem f = n := by rw [hmem₁ f (by omega), hM₁f]
  have g₁ : ∀ q : Fin 143, 127 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs pg = pG ∧ y₁.regs pv = pV ∧ y₁.regs px = pX ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs res = f ∧ y₁.regs one = 1 ∧ y₁.regs dim = n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hpG, hpV, hpX, hbeta, hhalf]
  obtain ⟨k₁g, k₁v, k₁x, k₁b, k₁h, k₁r, k₁o, k₁d⟩ := k₁
  clear hx₁ hM₁ hM₁f g₁ hout₁ hmem₁ hres₁ hT₁ hhi₁
  -- 2. the right-hand side at `F₁`
  wram_exec [hres₁', hF₁, k₁g, k₁v, k₁x, k₁b, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (RhsW.exec hw (x₂.comap (natBank (k := 127) (n := 143) (by norm_num)))
    (G := G) (V := V) (u := u) (f := F₁) (β := β) (ℓ := ℓ)
    (by show x₂.regs hBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs hHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs hFrontier = F₁; subst hx₂; wram_simp)
    (by show MatAt w x₂.mem (x₂.regs hPg) G F₁
        rw [em₂, show x₂.regs hPg = pG by subst hx₂; wram_simp]
        exact matAt_mono (hpg.mono_mem hM₂) (by omega))
    (by show VecListAt w x₂.mem (x₂.regs hPv) V.get F₁
        rw [em₂, show x₂.regs hPv = pV by subst hx₂; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hM₂) (by omega))
    (by show VecAt w x₂.mem (x₂.regs hPx) u F₁
        rw [em₂, show x₂.regs hPx = pX by subst hx₂; wram_simp]
        exact vecAt_mono (hpx.mono_mem hM₂) (by omega))
    hGb hGd hVb hVd hub hud (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs hRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs hFrontier = F := ⟨_, rfl⟩
  have hR₂' : VecAt w y₂.mem F₁ (fun i : Fin V.length => (Algorithm.rhsList G V u).getD i 0)
      F₂ := hF₂ ▸ hR₂
  have hhi₂' : F₂ ≤ F₁ + RhsW.alloc n V.length β ℓ := hF₂ ▸ hhi₂
  have hlo₂ : F₁ + V.length < F₂ := hR₂'.1
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hT₂ : RatTableAt w y₂.mem (f + (n + 1)) (Algorithm.gramTable G V) F₂ :=
    (hT₁'.mono_mem hm₂).mono (by omega)
  have hM₃ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hM₂ a ha]
  have hM₃f : y₂.mem f = n := by rw [hm₂ f (by omega), hM₂f]
  have g₂ : ∀ q : Fin 143, 127 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs pg = pG ∧ y₂.regs pv = pV ∧ y₂.regs px = pX ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs res = f ∧ y₂.regs one = 1 ∧ y₂.regs dim = n ∧
      y₂.regs tg = f + (n + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁g, k₁v, k₁x, k₁b, k₁h, k₁r, k₁o, k₁d]
  obtain ⟨k₂g, k₂v, k₂x, k₂b, k₂h, k₂r, k₂o, k₂d, k₂t⟩ := k₂
  clear hx₂ em₂ g₂ hout₂ hmem₂ hres₂ hR₂ hhi₂ hm₂ hT₁' hM₂ hM₂f k₁g k₁v k₁x k₁b k₁h k₁r k₁o
    k₁d hres₁' hF₁
  -- 3. the solution of the normal equations at `F₂`
  wram_exec [hres₂', hF₂, k₂t, k₂b, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (RatSolveW.exec hw (x₃.comap (natBank (k := 124) (n := 143) (by norm_num)))
    (sys := Proj.normalSystem G V u) (b := Proj.formBits n β) (f := F₂)
    (by show x₃.regs sBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs sHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs sFrontier = F₂; subst hx₃; wram_simp)
    (by show RatTableAt w x₃.mem (x₃.regs sPa) (Algorithm.gramTable G V) F₂
        rw [em₃, show x₃.regs sPa = f + (n + 1) by subst hx₃; wram_simp]
        exact hT₂)
    (by show VecAt w x₃.mem (x₃.regs sPb)
          (fun i : Fin V.length => (Algorithm.rhsList G V u).getD i 0) F₂
        rw [em₃, show x₃.regs sPb = F₁ by subst hx₃; wram_simp]
        exact hR₂')
    hbA hbr
    (hfit.of_le (show F₂ + RatSolveW.alloc V.length V.length (Proj.formBits n β)
      (Nat.log 2 (stageEntryBound V.length (V.length + 1)
        (2 ^ ((V.length + 2) * Proj.formBits n β))) + 1) ≤ f + frontAlloc n V.length β ℓ by
      omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hfl₃, hsol₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs sFrontier = F := ⟨_, rfl⟩
  have hfl₃' : y₃.regs sFlag =
      if (ratSolve (Proj.normalSystem G V u)).solution.isSome then 1 else 0 := hfl₃
  have hsol₃' : ∀ sol, (ratSolve (Proj.normalSystem G V u)).solution = some sol →
      VecAt w y₃.mem (y₃.regs sRes) (fun j : Fin V.length => sol.getD j 0) F₃ :=
    fun sol h => hF₃ ▸ (hsol₃ sol h).2.2
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + RatSolveW.alloc V.length V.length (Proj.formBits n β)
      (Nat.log 2 (stageEntryBound V.length (V.length + 1)
        (2 ^ ((V.length + 2) * Proj.formBits n β))) + 1) := hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 143, 127 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have k₃ : y₃.regs pg = pG ∧ y₃.regs pv = pV ∧ y₃.regs px = pX ∧ y₃.regs beta = radix w ∧
      y₃.regs half = w / 2 ∧ y₃.regs res = f ∧ y₃.regs one = 1 ∧ y₃.regs dim = n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;>
      wram_simp [k₂g, k₂v, k₂x, k₂b, k₂h, k₂r, k₂o, k₂d]
  obtain ⟨k₃g, k₃v, k₃x, k₃b, k₃h, k₃r, k₃o, k₃d⟩ := k₃
  clear hx₃ em₃ g₃ hout₃ hmem₃ hsol₃ hlo₃ hhi₃ hfl₃ k₂g k₂v k₂x k₂b k₂h k₂r k₂o k₂d k₂t hT₂ hR₂'
    hbA hbr
  have hTm := Proj.ratSolveW_time_mono (m := V.length) (n := V.length)
    (b := Proj.formBits n β) (Proj.log_stageEntryBound_le V.length (Proj.formBits n β))
  have hTm' : RatSolveW.time (Proj.normalSystem G V u).matrix.numRows
      (Proj.normalSystem G V u).matrix.numCols (Proj.formBits n β)
      (Nat.log 2 (stageEntryBound (Proj.normalSystem G V u).matrix.numRows
        ((Proj.normalSystem G V u).matrix.numCols + 1)
        (2 ^ (((Proj.normalSystem G V u).matrix.numCols + 2) * Proj.formBits n β))) + 1) ≤
      RatSolveW.time V.length V.length (Proj.formBits n β)
        (Proj.solBits V.length (Proj.formBits n β)) := hTm
  have hT : frontTime n V.length β ℓ = GramTableW.time n V.length β ℓ +
      RhsW.time n V.length β ℓ + RatSolveW.time V.length V.length (Proj.formBits n β)
        (Proj.solBits V.length (Proj.formBits n β)) + 30 := rfl
  wram_exec [hF₃]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; exact hfl₃'
  · intro sol h
    wram_simp
    exact hsol₃' sol h
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₃ f (by omega), hM₃f]
  · wram_simp; rw [hm₃ a (by omega), hM₃ a ha]
  · wram_simp; exact k₃g
  · wram_simp; exact k₃v
  · wram_simp; exact k₃x
  · wram_simp; exact k₃b
  · wram_simp; exact k₃h
  · wram_simp; exact k₃r
  · wram_simp; exact k₃o
  · wram_simp; exact k₃d

/-- **The last part.** From the coefficients `c` at `cv` and the list `V` at `pv`, below the
frontier `F ≥ f + n + 1`, and the header cell `f` holding `n`, `back` writes the vector
`Σⱼ cⱼ • Vⱼ` at `f` (`VecAt`, with the pointer facts of `LinComb`), within
`LinComb.time n k β' ℓ' + 7 n + 14` instructions and `LinComb.alloc n k β' ℓ'` cells. -/
theorem back_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 143) {n : ℕ} {V : List (Algorithm.Vec n)}
    {c : Fin V.length → ℚ} {f F pV C β' ℓ' : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hres : x.regs res = f) (hone : x.regs one = 1) (hdim : x.regs dim = n)
    (hpvr : x.regs pv = pV) (hcv : x.regs cv = C)
    (hpv : VecListAt w x.mem pV V.get F) (hpc : VecAt w x.mem C c F)
    (hVb : ∀ j i, ratBits (V.get j i) ≤ β') (hVd : ∀ j i, ratDigits w (V.get j i) ≤ ℓ')
    (hcb : ∀ j, ratBits (c j) ≤ β') (hcd : ∀ j, ratDigits w (c j) ≤ ℓ')
    (hfF : f + n + 1 ≤ F) (hmf : x.mem f = n)
    (hfit : Fits w (F + LinComb.alloc n V.length β' ℓ')) :
    ∃ y, ExecWithin w back x y (LinComb.time n V.length β' ℓ' + 7 * n + 14) ∧
      VecAt w y.mem f (∑ j, c j • V.get j) (y.regs frontier) ∧
      (∀ i : Fin n, f + n + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LinComb.alloc n V.length β' ℓ' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 143, 127 ≤ q.val → q ≠ frontier → q ≠ tl → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold back
  wram_exec [hpvr, hcv, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (LinComb.exec hw (x₁.comap (natBank (k := 106) (n := 143) (by norm_num)))
    (V := V.get) (c := c) (f := F) (β := β') (ℓ := ℓ')
    (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs lHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs lFrontier = F; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs lPv) V.get F
        rw [em₁, show x₁.regs lPv = pV by subst hx₁; wram_simp]
        exact hpv)
    (by show VecAt w x₁.mem (x₁.regs lPc) c F
        rw [em₁, show x₁.regs lPc = C by subst hx₁; wram_simp]
        exact hpc)
    hVb hVd hcb hcd hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hab₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs lFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem F (∑ j, c j • V.get j) F₁ := hF₁ ▸ hV₁
  have hhi₁' : F₁ ≤ F + LinComb.alloc n V.length β' ℓ' := hF₁ ▸ hhi₁
  have hlo₁ : F + n < F₁ := hV₁'.1
  have hm₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 143, 127 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have y₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp [hone]
  have y₁res : y₁.regs res = f := by rw [g₁ res (by decide)]; subst hx₁; wram_simp [hres]
  have y₁dim : y₁.regs dim = n := by rw [g₁ dim (by decide)]; subst hx₁; wram_simp [hdim]
  have hfc₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hfc₂ : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [hres₁', hF₁, y₁one, y₁res, y₁dim]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (Proj.copy_exec (r := 143) (w := w) (by norm_num) x₂ (s := F + 1) (d := f + 1)
    (k := n) (by show x₂.regs cSrc = F + 1; subst hx₂; wram_simp)
    (by show x₂.regs cDst = f + 1; subst hx₂; wram_simp)
    (by show x₂.regs cLen = n; subst hx₂; wram_simp)
    h1 (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)) with y₂ ⟨hm₂, hr₂⟩
  have hfin := Proj.vecAt_of_copy (m := x₂.mem) (f := f) (s := F) (k := n) (F := F₁)
    (by rw [em₂]; exact hV₁') hfF (by rw [em₂, hm₁ f (by omega)]; exact hmf)
    (fun i => by
      rw [em₂]
      exact ⟨by have := (hab₁ i).1; omega, (hab₁ i).2.1, (hab₁ i).2.2⟩)
  rw [← hm₂] at hfin
  have k₂ : ∀ q : Fin 143, 127 ≤ q.val → q ≠ frontier → q ≠ tl → y₂.regs q = x.regs q := by
    intro q hq h₁ h₂
    rw [hr₂ q (by omega)]
    have n₁ : q ≠ cSrc := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cDst := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cLen := fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
    rw [g₁ q hq]
    have m₁ : q ≠ lPv := fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ lPc := fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ lBeta := fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ lHalf := fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ lFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hfr₂ : y₂.regs frontier = F₁ := by
    rw [hr₂ frontier (by decide)]; subst hx₂; wram_simp
  refine ⟨by omega, ?_, hfin.2, by rw [hfr₂]; omega, by rw [hfr₂]; exact hhi₁',
    fun a ha => ?_, k₂⟩
  · rw [hfr₂]; exact hfin.1
  · rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₂, hm₁ a (by omega)]

/-- **The projection onto the span of a list of vectors.** For `w ≥ 2`, a Gram matrix
`G : Matrix (Fin n) (Fin n) ℚ` at `pg` (`MatAt`), a list `V` of `k` vectors of length `n` at `pv`
(`VecListAt`) and a vector `u` at `px` (`VecAt`), all below the frontier `f`, the radix in `beta`,
the half width `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and the largest
address `f + alloc n k β ℓ` fitting a word, the program writes the vector `projF G V u` (Level F's
projection, through the normal equations and cslib-frontier's `ratSolve`; the zero vector if the
solver finds no solution) at `f` (`VecAt`: the length cell `f`, the pointer cells `f + 1 + i`, and
the entries at or above `f + n + 1`, each with its two pointers above it), leaves `f` in `res` and
advances the frontier past it, at most to `f + alloc n k β ℓ`, within `time n k β ℓ`
instructions. Memory below `f`, the radix, `half`, `pg`, `pv` and `px` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 143) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) V.get f)
    (hpx : VecAt w x.mem (x.regs px) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n V.length β ℓ) ∧
      y.regs res = f ∧ VecAt w y.mem f (Algorithm.projF G V u) (y.regs frontier) ∧
      (∀ i : Fin n, f + n + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs frontier ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv ∧ y.regs px = x.regs px := by
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hpV] at hpv'
  have hvk : x.mem pV = V.length := hpv'.2.1
  have hpvn : pV + 1 + V.length < f := hpv'.1
  have hc := Proj.sizes_projCoeffs hw hGb hGd hVb hVd hub hud
  have hal : alloc n V.length β ℓ = frontAlloc n V.length β ℓ + ZeroVecW.alloc V.length +
      LinComb.alloc n V.length (β + Proj.coeffBits n V.length β)
        (ℓ + Proj.coeffBits n V.length β) := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (front_exec hw x hbeta hhalf hf hpg hpv hpx hGb hGd hVb hVd hub hud
    (hfit.of_le (by omega))) with y₁
      ⟨hfl₁, hsol₁, hlo₁, hhi₁, hmf₁, hmem₁, hpg₁, hpv₁, hpx₁, hb₁, hh₁, hr₁, ho₁, hd₁⟩
  refine WP.seq ?_
  wram_call (coeffs_exec hw y₁ (k := V.length) (F := y₁.regs frontier) (pV := pV)
    (os := (ratSolve (Proj.normalSystem G V u)).solution) ho₁ (by rw [hpv₁, hpV])
    (by rw [hmem₁ pV (by omega), hvk]) rfl hfl₁ hsol₁
    (hfit.of_le (by omega))) with y₂ ⟨hc₂, hlo₂, hhi₂, hmem₂, hr₂⟩
  have hpc : (ratSolve (Proj.normalSystem G V u)).solution.getD [] =
      Algorithm.projCoeffs G V u := rfl
  rw [hpc] at hc₂
  clear hfl₁ hsol₁
  obtain ⟨F, hF⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, y₂.regs cv = C := ⟨_, rfl⟩
  rw [hF, hC] at hc₂
  rw [hF] at hlo₂ hhi₂
  have hM : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), hmem₁ a ha]
  have hTT : frontTime n V.length β ℓ + ZeroVecW.time V.length +
      LinComb.time n V.length (β + Proj.coeffBits n V.length β)
        (ℓ + Proj.coeffBits n V.length β) + 7 * n + 30 = time n V.length β ℓ := by
    unfold time frontTime; omega
  wram_call (back_exec hw y₂ (V := V)
    (c := fun j : Fin V.length => (Algorithm.projCoeffs G V u).getD j 0)
    (f := f) (F := F) (pV := pV) (C := C) (β' := β + Proj.coeffBits n V.length β)
    (ℓ' := ℓ + Proj.coeffBits n V.length β)
    (by rw [hr₂ beta (by decide) (by decide) (by decide) (by decide), hb₁])
    (by rw [hr₂ half (by decide) (by decide) (by decide) (by decide), hh₁]) hF
    (by rw [hr₂ res (by decide) (by decide) (by decide) (by decide), hr₁])
    (by rw [hr₂ one (by decide) (by decide) (by decide) (by decide), ho₁])
    (by rw [hr₂ dim (by decide) (by decide) (by decide) (by decide), hd₁])
    (by rw [hr₂ pv (by decide) (by decide) (by decide) (by decide), hpv₁, hpV]) hC
    (Proj.vecListAt_mono (hpv'.mono_mem hM) (by omega)) hc₂
    (fun j i => (hVb _ (List.get_mem V j) i).trans (Nat.le_add_right _ _))
    (fun j i => (hVd _ (List.get_mem V j) i).trans (Nat.le_add_right _ _))
    (fun j => (hc j).1.trans (Nat.le_add_left _ _))
    (fun j => (hc j).2.trans (Nat.le_add_left _ _))
    (by omega) (by rw [hmem₂ f (by omega), hmf₁])
    (hfit.of_le (by omega))) with y₃ ⟨hV₃, hab₃, hlo₃, hhi₃, hmem₃, hr₃⟩
  have e : ∀ q : Fin 143, 127 ≤ q.val → q ≠ cv → q ≠ frontier → q ≠ kk → q ≠ tl →
      y₃.regs q = y₁.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [hr₃ q hq h₂ h₄, hr₂ q hq h₁ h₂ h₃]
  refine ⟨by omega, ?_, hV₃, hab₃, by omega, fun a ha => by rw [hmem₃ a ha, hM a ha], ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [e res (by decide) (by decide) (by decide) (by decide) (by decide), hr₁]
  · rw [e beta (by decide) (by decide) (by decide) (by decide) (by decide), hb₁]
  · rw [e half (by decide) (by decide) (by decide) (by decide) (by decide), hh₁]
  · rw [e pg (by decide) (by decide) (by decide) (by decide) (by decide), hpg₁]
  · rw [e pv (by decide) (by decide) (by decide) (by decide) (by decide), hpv₁]
  · rw [e px (by decide) (by decide) (by decide) (by decide) (by decide), hpx₁]

/-- **The projection on renamed registers.** `ProjW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 143 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Algorithm.Vec n)}
    {u : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) V.get f)
    (hpx : VecAt w x.mem (x.regs (g px)) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n V.length β ℓ) ∧
      y.regs (g res) = f ∧ VecAt w y.mem f (Algorithm.projF G V u) (y.regs (g frontier)) ∧
      (∀ i : Fin n, f + n + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs (g frontier) ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g px) = x.regs (g px) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpv hpx hGb hGd hVb hVd hub hud hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end ProjW

/-! ### The projection away from the span of a list of vectors -/

namespace ProjAwayW

open RatVec

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 155 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 155 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 155 := 2
/-- The first vector of `VecSubW` (bank register `VecSubW.pa`). -/
abbrev dPa : Fin 155 := 77
/-- The second vector of `VecSubW` (bank register `VecSubW.pb`). -/
abbrev dPb : Fin 155 := 78
/-- The radix of `VecSubW` (bank register `VecSubW.beta`). -/
abbrev dBeta : Fin 155 := 79
/-- The half width of `VecSubW` (bank register `VecSubW.half`). -/
abbrev dHalf : Fin 155 := 80
/-- The frontier of `VecSubW` (bank register `VecSubW.frontier`). -/
abbrev dFrontier : Fin 155 := 81
/-- The result of `VecSubW` (bank register `VecSubW.res`). -/
abbrev dRes : Fin 155 := 82
/-- The Gram matrix of `ProjW` (bank register `ProjW.pg`). -/
abbrev pPg : Fin 155 := 127
/-- The list of vectors of `ProjW` (bank register `ProjW.pv`). -/
abbrev pPv : Fin 155 := 128
/-- The vector of `ProjW` (bank register `ProjW.px`). -/
abbrev pPx : Fin 155 := 129
/-- The radix of `ProjW` (bank register `ProjW.beta`). -/
abbrev pBeta : Fin 155 := 130
/-- The half width of `ProjW` (bank register `ProjW.half`). -/
abbrev pHalf : Fin 155 := 131
/-- The frontier of `ProjW` (bank register `ProjW.frontier`). -/
abbrev pFrontier : Fin 155 := 132
/-- The result of `ProjW` (bank register `ProjW.res`). -/
abbrev pRes : Fin 155 := 133
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 155 := 143
/-- Address of the list of vectors `V` (preserved). -/
abbrev pv : Fin 155 := 144
/-- Address of the vector `u` (preserved). -/
abbrev px : Fin 155 := 145
/-- The radix (preserved). -/
abbrev beta : Fin 155 := 146
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 155 := 147
/-- The frontier. -/
abbrev frontier : Fin 155 := 148
/-- The result: the address of `u - projF G V u`, the initial frontier. -/
abbrev res : Fin 155 := 149
/-- Constant one. -/
abbrev one : Fin 155 := 150
/-- The dimension `n`. -/
abbrev dim : Fin 155 := 151
/-- The address of the projection. -/
abbrev tp : Fin 155 := 152
/-- The address of the difference. -/
abbrev td : Fin 155 := 153
/-- Scratch. -/
abbrev t : Fin 155 := 154

/-- **The projection away from the span** `projAwayF G V u = u - projF G V u`: the length cell and
the `n` pointer cells of the result reserved at the frontier `f`, the projection (`ProjW`), the
difference (`VecSubW`), and its `n` pointers copied into the reserved cells (`ArrayCopy`). -/
def program : Code .standard 155 := ram[
  one ← #1; dim ← *px; res ← frontier; *res ← dim; t ← dim + one; frontier ← frontier + t;
  pPg ← pg; pPv ← pv; pPx ← px; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪ProjW.program.rename (natBank (by norm_num))⟫;
  tp ← pRes; frontier ← pFrontier;
  dPa ← px; dPb ← tp; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪VecSubW.program.rename (natBank (by norm_num))⟫;
  td ← dRes; frontier ← dFrontier;
  cSrc ← td + one; cDst ← res + one; cLen ← dim;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫ ]

/-- The instruction bound, for dimension `n`, `k` vectors and entries of at most `β` bits and `ℓ`
digits: the projection, and the difference at the sizes `(β + projBits n k β,
ℓ + projDigits n k β ℓ)` of `u` and of the projection (`Proj.sizes_projF`). -/
def time (n k β ℓ : ℕ) : ℕ :=
  ProjW.time n k β ℓ + VecSubW.time n (β + Proj.projBits n k β) (ℓ + Proj.projDigits n k β ℓ) +
    7 * n + 30

/-- The cells allocated at the frontier: the vector, the projection and the difference. -/
def alloc (n k β ℓ : ℕ) : ℕ :=
  n + 1 + ProjW.alloc n k β ℓ +
    VecSubW.alloc n (β + Proj.projBits n k β) (ℓ + Proj.projDigits n k β ℓ)

/-- **The projection away from the span of a list of vectors.** For `w ≥ 2`, a Gram matrix
`G : Matrix (Fin n) (Fin n) ℚ` at `pg` (`MatAt`), a list `V` of `k` vectors of length `n` at `pv`
(`VecListAt`) and a vector `u` at `px` (`VecAt`), all below the frontier `f`, the radix in `beta`,
the half width `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and the largest
address `f + alloc n k β ℓ` fitting a word, the program writes the vector
`projAwayF G V u = u - projF G V u` at `f` (`VecAt`: the length cell `f`, the pointer cells
`f + 1 + i`, and the entries at or above `f + n + 1`, each with its two pointers above it), leaves
`f` in `res` and advances the frontier past it, at most to `f + alloc n k β ℓ`, within
`time n k β ℓ` instructions. Memory below `f`, the radix, `half`, `pg`, `pv` and `px` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 155) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {V : List (Algorithm.Vec n)} {u : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpv : VecListAt w x.mem (x.regs pv) V.get f)
    (hpx : VecAt w x.mem (x.regs px) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n V.length β ℓ) ∧
      y.regs res = f ∧ VecAt w y.mem f (Algorithm.projAwayF G V u) (y.regs frontier) ∧
      (∀ i : Fin n, f + n + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs frontier ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pv = x.regs pv ∧ y.regs px = x.regs px := by
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hpG] at hpg ⊢
  rw [hpV] at hpv ⊢
  rw [hpX] at hpx ⊢
  have hpx' := hpx
  obtain ⟨hpxn, hxn, -⟩ := hpx'
  have hsP := Proj.sizes_projF hw hGb hGd hVb hVd hub hud
  have hal : alloc n V.length β ℓ = n + 1 + ProjW.alloc n V.length β ℓ +
      VecSubW.alloc n (β + Proj.projBits n V.length β) (ℓ + Proj.projDigits n V.length β ℓ) :=
    rfl
  have hT : time n V.length β ℓ = ProjW.time n V.length β ℓ +
      VecSubW.time n (β + Proj.projBits n V.length β) (ℓ + Proj.projDigits n V.length β ℓ) +
      7 * n + 30 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hn1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hfn : Fits w (f + (n + 1)) := hfit.of_le (by omega)
  unfold program
  -- 1. the header and the projection at `f + (n + 1)`
  wram_exec [hpX, hxn, hf, hpG, hpV, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have hM₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hM₁f : x₁.mem f = n := by subst hx₁; wram_simp
  wram_call (ProjW.exec hw (x₁.comap (natBank (k := 143) (n := 155) (by norm_num)))
    (G := G) (V := V) (u := u) (f := f + (n + 1)) (β := β) (ℓ := ℓ)
    (by show x₁.regs pBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs pHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs pFrontier = f + (n + 1); subst hx₁; wram_simp)
    (by show MatAt w x₁.mem (x₁.regs pPg) G (f + (n + 1))
        rw [show x₁.regs pPg = pG by subst hx₁; wram_simp]
        exact matAt_mono (hpg.mono_mem hM₁) (by omega))
    (by show VecListAt w x₁.mem (x₁.regs pPv) V.get (f + (n + 1))
        rw [show x₁.regs pPv = pV by subst hx₁; wram_simp]
        exact Proj.vecListAt_mono (hpv.mono_mem hM₁) (by omega))
    (by show VecAt w x₁.mem (x₁.regs pPx) u (f + (n + 1))
        rw [show x₁.regs pPx = pX by subst hx₁; wram_simp]
        exact vecAt_mono (hpx.mono_mem hM₁) (by omega))
    hGb hGd hVb hVd hub hud (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hP₁, -, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs pRes = f + (n + 1) := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs pFrontier = F := ⟨_, rfl⟩
  have hP₁' : VecAt w y₁.mem (f + (n + 1)) (Algorithm.projF G V u) F₁ := hF₁ ▸ hP₁
  have hhi₁' : F₁ ≤ f + (n + 1) + ProjW.alloc n V.length β ℓ := hF₁ ▸ hhi₁
  have hlo₁ : f + (n + 1) + n < F₁ := hP₁'.1
  have hM₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a (by omega), hM₁ a ha]
  have hM₂f : y₁.mem f = n := by rw [hmem₁ f (by omega), hM₁f]
  have g₁ : ∀ q : Fin 155, 143 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs pg = pG ∧ y₁.regs pv = pV ∧ y₁.regs px = pX ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs res = f ∧ y₁.regs one = 1 ∧ y₁.regs dim = n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hpG, hpV, hpX, hbeta, hhalf]
  obtain ⟨k₁g, k₁v, k₁x, k₁b, k₁h, k₁r, k₁o, k₁d⟩ := k₁
  clear hx₁ hM₁ hM₁f g₁ hout₁ hmem₁ hres₁ hP₁ hhi₁
  -- 2. the difference `u - projF G V u` at `F₁`
  wram_exec [hres₁', hF₁, k₁x, k₁b, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (VecSubW.exec hw (x₂.comap (natBank (k := 89) (n := 155) (by norm_num)))
    (u := u) (v := Algorithm.projF G V u) (f := F₁) (β := β + Proj.projBits n V.length β)
    (ℓ := ℓ + Proj.projDigits n V.length β ℓ)
    (by show x₂.regs dBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs dHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs dFrontier = F₁; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs dPa) u F₁
        rw [em₂, show x₂.regs dPa = pX by subst hx₂; wram_simp]
        exact vecAt_mono (hpx.mono_mem hM₂) (by omega))
    (by show VecAt w x₂.mem (x₂.regs dPb) (Algorithm.projF G V u) F₁
        rw [em₂, show x₂.regs dPb = f + (n + 1) by subst hx₂; wram_simp]
        exact hP₁')
    (fun i => (hub i).trans (Nat.le_add_right _ _))
    (fun i => (hud i).trans (Nat.le_add_right _ _))
    (fun i => (hsP i).1.trans (Nat.le_add_left _ _))
    (fun i => (hsP i).2.trans (Nat.le_add_left _ _))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hD₂, hab₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs dRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs dFrontier = F := ⟨_, rfl⟩
  have hD₂' : VecAt w y₂.mem F₁ (u - Algorithm.projF G V u) F₂ := hF₂ ▸ hD₂
  have hhi₂' : F₂ ≤ F₁ + VecSubW.alloc n (β + Proj.projBits n V.length β)
      (ℓ + Proj.projDigits n V.length β ℓ) := hF₂ ▸ hhi₂
  have hlo₂ : F₁ + n < F₂ := hD₂'.1
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hM₃ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hM₂ a ha]
  have hM₃f : y₂.mem f = n := by rw [hm₂ f (by omega), hM₂f]
  have g₂ : ∀ q : Fin 155, 143 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have k₂ : y₂.regs pg = pG ∧ y₂.regs pv = pV ∧ y₂.regs px = pX ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs res = f ∧ y₂.regs one = 1 ∧ y₂.regs dim = n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁g, k₁v, k₁x, k₁b, k₁h, k₁r, k₁o, k₁d]
  obtain ⟨k₂g, k₂v, k₂x, k₂b, k₂h, k₂r, k₂o, k₂d⟩ := k₂
  clear hx₂ em₂ g₂ hout₂ hmem₂ hres₂ hD₂ hhi₂ hm₂ hM₂ hM₂f k₁g k₁v k₁x k₁b k₁h k₁r k₁o k₁d
    hres₁' hF₁ hP₁'
  -- 3. the pointers of the result, copied into the cells `f + 1 + i`
  have hfc₁ : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hfc₂ : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [hres₂', hF₂, k₂o, k₂r, k₂d]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (Proj.copy_exec (r := 155) (w := w) (by norm_num) x₃ (s := F₁ + 1) (d := f + 1)
    (k := n) (by show x₃.regs cSrc = F₁ + 1; subst hx₃; wram_simp)
    (by show x₃.regs cDst = f + 1; subst hx₃; wram_simp)
    (by show x₃.regs cLen = n; subst hx₃; wram_simp)
    h1 (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)) with y₃ ⟨hm₃, hr₃⟩
  have hfin := Proj.vecAt_of_copy (m := x₃.mem) (f := f) (s := F₁) (k := n) (F := F₂)
    (by rw [em₃]; exact hD₂') (by omega) (by rw [em₃]; exact hM₃f)
    (fun i => by
      rw [em₃]
      exact ⟨by have := (hab₂ i).1; omega, (hab₂ i).2.1, (hab₂ i).2.2⟩)
  rw [← hm₃] at hfin
  have k₃ : ∀ q : Fin 155, 143 ≤ q.val → q ≠ frontier → q ≠ td → y₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂
    rw [hr₃ q (by omega)]
    have n₁ : q ≠ cSrc := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cDst := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cLen := fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have hfr₃ : y₃.regs frontier = F₂ := by
    rw [hr₃ frontier (by decide)]; subst hx₃; wram_simp
  refine ⟨by omega, by rw [k₃ res (by decide) (by decide) (by decide), k₂r], ?_, hfin.2, ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr₃]; exact hfin.1
  · rw [hfr₃]; omega
  · rw [hm₃, ArrayCopy.copyPrefix_outside (by omega), em₃, hM₃ a ha]
  · rw [k₃ beta (by decide) (by decide) (by decide), k₂b]
  · rw [k₃ half (by decide) (by decide) (by decide), k₂h]
  · rw [k₃ pg (by decide) (by decide) (by decide), k₂g]
  · rw [k₃ pv (by decide) (by decide) (by decide), k₂v]
  · rw [k₃ px (by decide) (by decide) (by decide), k₂x]

/-- **The projection away from the span on renamed registers.** `ProjAwayW.exec` for the program
run on the registers chosen by an injective `g`; the registers outside the image of `g` are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 155 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Algorithm.Vec n)}
    {u : Algorithm.Vec n} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpv : VecListAt w x.mem (x.regs (g pv)) V.get f)
    (hpx : VecAt w x.mem (x.regs (g px)) u f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hVb : ∀ v ∈ V, ∀ i, ratBits (v i) ≤ β) (hVd : ∀ v ∈ V, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hub : ∀ i, ratBits (u i) ≤ β) (hud : ∀ i, ratDigits w (u i) ≤ ℓ)
    (hfit : Fits w (f + alloc n V.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n V.length β ℓ) ∧
      y.regs (g res) = f ∧
      VecAt w y.mem f (Algorithm.projAwayF G V u) (y.regs (g frontier)) ∧
      (∀ i : Fin n, f + n + 1 ≤ y.mem (f + 1 + i) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i)) ∧
        y.mem (f + 1 + i) + 2 ≤ y.mem (y.mem (f + 1 + i) + 1)) ∧
      y.regs (g frontier) ≤ f + alloc n V.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g px) = x.regs (g px) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpv hpx hGb hGd hVb hVd hub hud hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end ProjAwayW

end SingleExponentialLIP.WordRAM
