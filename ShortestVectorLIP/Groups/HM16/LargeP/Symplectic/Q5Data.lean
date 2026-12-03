import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Q5Enum

/-!
# [HP16, Theorem 5.9(3)]: certificate data for `N_{GL(4,5)}(N)` (M5, WS5)

Explicit data over `𝔽₅`, coordinates indexed by `t ∈ Fin 4 ↔ w = (t mod 2, t / 2) ∈ 𝔽₂²`, so the
basis vector `e_t` is `e_w` of the monomial model `monoN (ZMod 5) 𝔽₂²` (`Symplectic/Monomial.lean`):

* `q5EData`: generators of `N = monoN`: `diag(χ₁)`, `τ_{e₀}`, `diag(χ₂)`, `τ_{e₁}`, `2`
  (`χ_j(w) = (-1)^{w_j}`), with inverses;
* `q5L`: the 64 elements of `N` (closure checked by `q5Closed_check`);
* `q5Span`: the matrix units `E_{0t}` as combinations of words (span certificate, Schur);
* `q5Cert`: the orbit-product certificate for the base `x₀ = (1, 2, 1, 0)`, `y₀ = (0, 1, 1, 2)`
  (HP16's `u₁ + u₂ + 2u₃`, `u₂ + u₃ + 2u₄`): orbit of `x₀` of size `384` under `N_{GL}(N)`, orbit
  of `y₀` of size `120` under the stabilizer of `x₀`, and `384 · 120 = 46080 = |N_{GL}(N)|`;
* `q5NormData`: the certificate's matrices with conjugation words (normalizer membership).

All checks run in the kernel (`decide +kernel`). The data was produced with SageMath 10.9 / GAP
(`Normalizer`, `SmallGeneratingSet`, `Stabilizer`); the scripts are recorded in
`docs/notes/M5-WS5e-handoff.md`. Lean does not rely on them.
-/

namespace ShortestVectorLIP.HM16

/-- Generators of `N = monoN (ZMod 5) 𝔽₂²`: pairs (matrix, inverse), acting on columns. -/
def q5EData : List (List (List ℕ) × List (List ℕ)) := [
  ([[1, 0, 0, 0], [0, 4, 0, 0], [0, 0, 1, 0], [0, 0, 0, 4]],
   [[1, 0, 0, 0], [0, 4, 0, 0], [0, 0, 1, 0], [0, 0, 0, 4]]),
  ([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
   [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]),
  ([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]],
   [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]]),
  ([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
   [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]),
  ([[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
   [[3, 0, 0, 0], [0, 3, 0, 0], [0, 0, 3, 0], [0, 0, 0, 3]])]

/-- The identity matrix of `M₄(𝔽₅)`. -/
def q5Imat : List (List ℕ) := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

/-- The matrix `-1` of `M₄(𝔽₅)`. -/
def q5NegI : List (List ℕ) := [[4, 0, 0, 0], [0, 4, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]]

/-- The 64 elements of `N`. -/
def q5L : List (List (List ℕ)) := [
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
  [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]],
  [[0, 0, 0, 1], [0, 0, 1, 0], [0, 4, 0, 0], [4, 0, 0, 0]],
  [[0, 0, 0, 1], [0, 0, 4, 0], [0, 1, 0, 0], [4, 0, 0, 0]],
  [[0, 0, 0, 1], [0, 0, 4, 0], [0, 4, 0, 0], [1, 0, 0, 0]],
  [[0, 0, 0, 2], [0, 0, 2, 0], [0, 2, 0, 0], [2, 0, 0, 0]],
  [[0, 0, 0, 2], [0, 0, 2, 0], [0, 3, 0, 0], [3, 0, 0, 0]],
  [[0, 0, 0, 2], [0, 0, 3, 0], [0, 2, 0, 0], [3, 0, 0, 0]],
  [[0, 0, 0, 2], [0, 0, 3, 0], [0, 3, 0, 0], [2, 0, 0, 0]],
  [[0, 0, 0, 3], [0, 0, 2, 0], [0, 2, 0, 0], [3, 0, 0, 0]],
  [[0, 0, 0, 3], [0, 0, 2, 0], [0, 3, 0, 0], [2, 0, 0, 0]],
  [[0, 0, 0, 3], [0, 0, 3, 0], [0, 2, 0, 0], [2, 0, 0, 0]],
  [[0, 0, 0, 3], [0, 0, 3, 0], [0, 3, 0, 0], [3, 0, 0, 0]],
  [[0, 0, 0, 4], [0, 0, 1, 0], [0, 1, 0, 0], [4, 0, 0, 0]],
  [[0, 0, 0, 4], [0, 0, 1, 0], [0, 4, 0, 0], [1, 0, 0, 0]],
  [[0, 0, 0, 4], [0, 0, 4, 0], [0, 1, 0, 0], [1, 0, 0, 0]],
  [[0, 0, 0, 4], [0, 0, 4, 0], [0, 4, 0, 0], [4, 0, 0, 0]],
  [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
  [[0, 0, 1, 0], [0, 0, 0, 1], [4, 0, 0, 0], [0, 4, 0, 0]],
  [[0, 0, 1, 0], [0, 0, 0, 4], [1, 0, 0, 0], [0, 4, 0, 0]],
  [[0, 0, 1, 0], [0, 0, 0, 4], [4, 0, 0, 0], [0, 1, 0, 0]],
  [[0, 0, 2, 0], [0, 0, 0, 2], [2, 0, 0, 0], [0, 2, 0, 0]],
  [[0, 0, 2, 0], [0, 0, 0, 2], [3, 0, 0, 0], [0, 3, 0, 0]],
  [[0, 0, 2, 0], [0, 0, 0, 3], [2, 0, 0, 0], [0, 3, 0, 0]],
  [[0, 0, 2, 0], [0, 0, 0, 3], [3, 0, 0, 0], [0, 2, 0, 0]],
  [[0, 0, 3, 0], [0, 0, 0, 2], [2, 0, 0, 0], [0, 3, 0, 0]],
  [[0, 0, 3, 0], [0, 0, 0, 2], [3, 0, 0, 0], [0, 2, 0, 0]],
  [[0, 0, 3, 0], [0, 0, 0, 3], [2, 0, 0, 0], [0, 2, 0, 0]],
  [[0, 0, 3, 0], [0, 0, 0, 3], [3, 0, 0, 0], [0, 3, 0, 0]],
  [[0, 0, 4, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 4, 0, 0]],
  [[0, 0, 4, 0], [0, 0, 0, 1], [4, 0, 0, 0], [0, 1, 0, 0]],
  [[0, 0, 4, 0], [0, 0, 0, 4], [1, 0, 0, 0], [0, 1, 0, 0]],
  [[0, 0, 4, 0], [0, 0, 0, 4], [4, 0, 0, 0], [0, 4, 0, 0]],
  [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
  [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 4], [0, 0, 4, 0]],
  [[0, 1, 0, 0], [4, 0, 0, 0], [0, 0, 0, 1], [0, 0, 4, 0]],
  [[0, 1, 0, 0], [4, 0, 0, 0], [0, 0, 0, 4], [0, 0, 1, 0]],
  [[0, 2, 0, 0], [2, 0, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]],
  [[0, 2, 0, 0], [2, 0, 0, 0], [0, 0, 0, 3], [0, 0, 3, 0]],
  [[0, 2, 0, 0], [3, 0, 0, 0], [0, 0, 0, 2], [0, 0, 3, 0]],
  [[0, 2, 0, 0], [3, 0, 0, 0], [0, 0, 0, 3], [0, 0, 2, 0]],
  [[0, 3, 0, 0], [2, 0, 0, 0], [0, 0, 0, 2], [0, 0, 3, 0]],
  [[0, 3, 0, 0], [2, 0, 0, 0], [0, 0, 0, 3], [0, 0, 2, 0]],
  [[0, 3, 0, 0], [3, 0, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]],
  [[0, 3, 0, 0], [3, 0, 0, 0], [0, 0, 0, 3], [0, 0, 3, 0]],
  [[0, 4, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 4, 0]],
  [[0, 4, 0, 0], [1, 0, 0, 0], [0, 0, 0, 4], [0, 0, 1, 0]],
  [[0, 4, 0, 0], [4, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]],
  [[0, 4, 0, 0], [4, 0, 0, 0], [0, 0, 0, 4], [0, 0, 4, 0]],
  [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]],
  [[1, 0, 0, 0], [0, 4, 0, 0], [0, 0, 1, 0], [0, 0, 0, 4]],
  [[1, 0, 0, 0], [0, 4, 0, 0], [0, 0, 4, 0], [0, 0, 0, 1]],
  [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
  [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 3]],
  [[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, 2, 0], [0, 0, 0, 3]],
  [[2, 0, 0, 0], [0, 3, 0, 0], [0, 0, 3, 0], [0, 0, 0, 2]],
  [[3, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 3]],
  [[3, 0, 0, 0], [0, 2, 0, 0], [0, 0, 3, 0], [0, 0, 0, 2]],
  [[3, 0, 0, 0], [0, 3, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
  [[3, 0, 0, 0], [0, 3, 0, 0], [0, 0, 3, 0], [0, 0, 0, 3]],
  [[4, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 4]],
  [[4, 0, 0, 0], [0, 1, 0, 0], [0, 0, 4, 0], [0, 0, 0, 1]],
  [[4, 0, 0, 0], [0, 4, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
  [[4, 0, 0, 0], [0, 4, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]]]

/-- Matrix units `E_{0t}` as combinations (coefficient, word) of words in `q5EData`. -/
def q5Span : List (List (ℕ × List ℕ)) := [
  [(4, []), (4, [0]), (4, [2]), (4, [0, 2])],
  [(4, [1]), (4, [0, 1]), (4, [2, 1]), (4, [0, 2, 1])],
  [(4, [3]), (4, [0, 3]), (4, [2, 3]), (4, [0, 2, 3])],
  [(4, [1, 3]), (4, [0, 1, 3]), (4, [2, 1, 3]), (4, [0, 2, 1, 3])]]

/-- The signs `b_k b_l = ε_{kl} b_l b_k` of the chain points `d₁, s₁, d₂, s₂`. -/
def q5Eps (k l : ℕ) : Bool := (k == 1 && l == 0) || (k == 3 && l == 2)

/-- The size-2 orbit-product certificate for `N_{GL(4,5)}(N)`. -/
def q5Cert : CertData2 where
  gens₁ := [
      [[0, 1, 3, 0], [0, 1, 2, 0], [3, 0, 0, 1], [2, 0, 0, 1]],
      [[4, 4, 4, 1], [1, 4, 4, 4], [3, 2, 3, 3], [2, 2, 3, 2]]]
  gens₂ := [
      [[4, 2, 3, 4], [1, 2, 2, 4], [2, 4, 1, 2], [3, 4, 4, 2]],
      [[4, 2, 3, 4], [1, 2, 2, 4], [2, 4, 1, 2], [2, 1, 1, 3]],
      [[2, 4, 1, 2], [1, 2, 2, 4], [4, 2, 3, 4], [2, 1, 1, 3]]]
  v₁ := 36
  v₂ := 280
  n₁ := 384
  n₂ := 120

/-- Elements of `N(N)`: triples (matrix, inverse, words of the conjugates of the generators). -/
def q5NormData : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) := [
  ([[0, 1, 3, 0], [0, 1, 2, 0], [3, 0, 0, 1], [2, 0, 0, 1]],
   [[0, 0, 1, 4], [3, 3, 0, 0], [1, 4, 0, 0], [0, 0, 3, 3]],
   [[0, 1, 0], [1, 0, 3, 4], [1, 2], [3], [4]]),
  ([[4, 4, 4, 1], [1, 4, 4, 4], [3, 2, 3, 3], [2, 2, 3, 2]],
   [[1, 4, 3, 2], [1, 1, 2, 2], [1, 1, 3, 3], [4, 1, 3, 2]],
   [[3, 2, 4], [0, 1, 3, 4], [1, 2, 3, 4], [0, 3, 2, 4], [4]]),
  ([[4, 2, 3, 4], [1, 2, 2, 4], [2, 4, 1, 2], [3, 4, 4, 2]],
   [[1, 4, 2, 3], [2, 2, 1, 1], [3, 2, 4, 1], [1, 1, 2, 2]],
   [[0, 1, 0], [0, 1, 2, 4], [1, 3, 2, 4], [1, 3], [4]]),
  ([[4, 2, 3, 4], [1, 2, 2, 4], [2, 4, 1, 2], [2, 1, 1, 3]],
   [[1, 4, 2, 2], [2, 2, 1, 4], [3, 2, 4, 4], [1, 1, 2, 3]],
   [[0, 1, 0, 2], [0, 1, 4], [0, 1, 3, 4], [0, 1, 3, 2], [4]]),
  ([[2, 4, 1, 2], [1, 2, 2, 4], [4, 2, 3, 4], [2, 1, 1, 3]],
   [[2, 4, 1, 2], [1, 2, 2, 4], [4, 2, 3, 4], [2, 1, 1, 3]],
   [[0, 1, 2, 3], [0, 1, 3, 4], [0, 1, 4], [1, 2], [4]])]

/-- `q5L` is closed under the generators (kernel evaluation). -/
theorem q5Closed_check : certClosedCheck 5 4 q5EData q5L q5Imat = true := by decide +kernel

/-- The chain points satisfy their own chain conditions (kernel evaluation). -/
theorem q5Rel_check : ∀ k < 4,
    certChainCond 5 4 q5EData q5Imat q5NegI q5Eps k (q5EData.getD k ([], [])).1 = true := by
  decide +kernel

/-- The chain sets have `30, 16, 6, 4` elements, product `11520` (kernel evaluation). -/
theorem q5Prod_check : ∏ k ∈ Finset.range 4,
    (q5L.filter (certChainCond 5 4 q5EData q5Imat q5NegI q5Eps k)).length = 11520 := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  decide +kernel

/-- The fifth generator is the scalar `2`. -/
theorem q5Two_mat : certMat 5 4 (q5EData.getD 4 ([], [])).1 = (2 : ZMod 5) • 1 := by decide

/-- The span certificate (kernel evaluation). -/
theorem q5Span_check : certSpanCheck 5 4 q5EData q5Span = true := by decide +kernel

/-- The orbit-product certificate passes the checker (kernel evaluation). -/
theorem q5Cert_check : CertData2.check 5 4 q5Cert = true := by decide +kernel

/-- The certificate's matrices lie in `N(N)` (kernel evaluation). -/
theorem q5Norm_check :
    certNormCheck 5 4 q5EData q5NormData (q5Cert.gens₁ ++ q5Cert.gens₂) = true := by
  decide +kernel

theorem q5Imat_shape : certShape 4 q5Imat = true := by decide

theorem q5NegI_shape : certShape 4 q5NegI = true := by decide

theorem q5Imat_mat : certMat 5 4 q5Imat = 1 := by decide

theorem q5NegI_mat : certMat 5 4 q5NegI = -1 := by decide

end ShortestVectorLIP.HM16
