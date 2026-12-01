import ShortestVectorLIP.Factoring.Algorithm

/-!
# The component calls of algorithm (3.5), and the size bounds to be proved for them

The word-RAM implementation of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82,
§3] will be costed by the inputs of the components it calls. This module lists those calls and
fixes the explicit bounds that `ShortestVectorLIP.Factoring.Sizes` proves for them.

## The calls

`LLLCall` records one call of a component with its input: `discrResAbs` (the resultant
`|R(f, f′)|`, `Resultant.lean`), `smallPrime`, `berlekamp`, `henselLift`, the reduction algorithm
`LLL.lllInt`, cslib-frontier's fraction-free Bareiss–Jordan elimination `bareissElim` (the gcds of
(3.1) and of the first step of (3.5): `gcdRow`) and `divExactZ`. `calls35 f` is the list of calls
made by `factor35 f`, in order, defined from the algorithm's own intermediate values:

* `calls31 p k f h m`: the reduction of the basis of `L` (`latBasis`), then, if (2.15) holds, one
  elimination `bareissElim` of the integer matrix `gcdTable [b_1, …, b_t]` of the gcd;
* `calls33 p f h`: if `l < n`, the Hensel lift, then `calls31` for the values of `m` tried, up to
  and including the first success (`calls31Seq`, the same stopping rule as `List.findSome?` in
  `alg33`);
* `calls35Step p s`: for a pass of the third step of (3.5) that does not stop, `calls33` and the
  exact division `f₂ / h₀`;
* `callsSqf f`: the resultant, the prime, Berlekamp's algorithm, and the `deg f` passes;
* `callsTrial F g`: the trial divisions (`dvdZTest` divides exactly once; each successful test
  divides again for the next cofactor);
* `calls35 f`: the resultant of `f`, then either `callsSqf f`, or the first step `sqfDecomp f`
  (the elimination of the gcd matrix `gcdTable [f, f′]` and the exact division `f / g` by
  `g = gcdPrim [f, f′]`), `callsSqf f₀` and the trial divisions of `g`.

Other work of the algorithm (the tests (2.15)/(2.17), the search for `k`, the sequence of `m`,
the Hensel cofactor and the divisibility tests modulo `p`, the derivative `f′`, the choice of the
row of the last pivot in the final table and the primitive part in `gcdPrim`, list bookkeeping) is
linear algebra or arithmetic on the same data and is not recorded.

## The bounds

With `n = deg f`, `λ = ⌊log₂ ‖f‖₁⌋` (`‖f‖₁ = normOne f`) and `L` the length of the input list,
`CallBound n λ L c` states, for each kind of call, bounds on the dimensions and on the bit lengths
`⌊log₂ |x|⌋` of all integers in the input:
* divisors of `f` (inputs of `discrResAbs`, `berlekamp`, `henselLift`, `divExactZ`): coefficients
  `≤ 2^n ‖f‖₁` (Mignotte), `coeffBits n λ = n + λ`;
* the prime: `p ≤ pBound n λ = 291 + 10n² + 4nλ + 4n` ([LLL82, (3.9)]); the argument of
  `smallPrime`: `⌊log₂ |R(f₀, f₀′)|⌋ ≤ primeArgBits n λ = 5n² + 2nλ + 2n`;
* the exponent `k ≤ kBound n λ = 7n² + 4nλ + 4n + 1` and `⌊log₂ p^k⌋ ≤ pkBits n λ`
  (`O(n² + n log ‖f‖₁)`, as in the proof of [LLL82, (3.4)]); entries of the lattice basis are at
  most `p^k`, its dimension at most `n`;
* the input of `bareissElim`: the integer matrix `gcdTable [b_1, …, b_t]` (rectangular,
  `gcdTable_wellFormed`) has `t m′` rows and `2m′` columns (`gcdTable_numRows`,
  `gcdTable_numCols`), with `t ≤ m + 1 ≤ n` and `m′ = max(1, max_j deg b_j) ≤ max(1, m) ≤ n`, so
  at most `n²` rows and `2n` columns; its entries are entries of the rows `b_1, …, b_t`, integers
  below `p^k` (by (2.16) and (2.17)), so of absolute value at most
  `bareissEntryBound n λ = 2^{pkBits n λ + 1} − 1`. For the first step, `gcdTable [f, f′]` has
  `2n ≤ n²` rows (`n ≥ 2` when `R(f, f′) = 0`) and `2n` columns, and its entries, coefficients of
  `f` and `f′`, are at most `n ‖f‖₁ < 2^{n + λ + 1}`, within the same bound. Every entry and the pivot determinant of
  every intermediate table of the elimination (after each column; the gcd row is a row of the
  final table) are at most `S = stageEntryBound R C (bareissEntryBound n λ)`, cslib-frontier's
  Hadamard/factorial bound, and `⌊log₂ S⌋ + 1 ≤ bareissBits n λ`, so `S < 2^{bareissBits n λ}`,
  with `bareissBits n λ = (2n + 1)(2n + pkBits n λ + 3) + 1`. The entry bound
  `bareissEntryBound n λ` and the digit count `⌊log₂ S⌋ + 1` are the parameters of the word-RAM
  elimination `BareissElimColsW.exec` (`WordRAM/LinAlg/Bareiss.lean`);
* the integers stored by the reduction algorithm (`lllBits n λ`), from [LLL82, (1.26)]
  (`LLL.natAbs_lt_of_storedBound`): `O(n³ + n² log ‖f‖₁)` bits, the shape of [LLL82, (3.4),
  (3.6)].

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-- A call of a component made by algorithm (3.5), with its input. -/
inductive LLLCall where
  /-- `discrResAbs f`, `|R(f, f′)|`. -/
  | resultant (f : List ℤ)
  /-- `smallPrime N`. -/
  | prime (N : ℕ)
  /-- `berlekamp p (toZMod p f)`. -/
  | berl (p : ℕ) (f : List ℤ)
  /-- `henselLift p f h g k`. -/
  | hensel (p : ℕ) (f h g : List ℤ) (k : ℕ)
  /-- `LLL.lllInt z` on an `(m + 1) × (m + 1)` integer basis. -/
  | lll (m : ℕ) (z : Fin (m + 1) → Fin (m + 1) → ℤ)
  /-- cslib-frontier's fraction-free Bareiss–Jordan elimination `bareissElim T` of an integer
  table (the gcds of (3.1) and of the first step of (3.5), `gcdRow`). -/
  | bareiss (T : Cslib.LinearAlgebra.IntTable)
  /-- `divExactZ f g`. -/
  | divExact (f g : List ℤ)

/-! ### The calls -/

/-- The calls made by `alg31 p k f h m`: the reduction of the basis of `L`, and, if the test (2.15)
succeeds, the elimination `bareissElim` of the gcd matrix of the rows `b_1, …, b_t`. -/
def calls31 (p k : ℕ) (f h : List ℤ) (m : ℕ) : List LLLCall :=
  LLLCall.lll m (latBasis ((p : ℤ) ^ k) h (deg h) m) ::
    if test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
        (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)) 0 then
      [LLLCall.bareiss (gcdTable (firstRows (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m))
        (lastIdx (test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
          (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m))) (m + 1))))]
    else []

/-- The calls of algorithm (3.1) for a sequence of values of `m`, up to and including the first
success (the stopping rule of `List.findSome?` in `alg33`). -/
def calls31Seq (p k : ℕ) (f H : List ℤ) : List ℕ → List LLLCall
  | [] => []
  | m :: ms =>
    calls31 p k f H m ++ if (alg31 p k f H m).isSome then [] else calls31Seq p k f H ms

/-- The calls made by `alg33 p f h`: none if `l = n`; otherwise the Hensel lift, then (3.1) for the
values of `m` tried. -/
def calls33 (p : ℕ) [Fact p.Prime] (f h : List ℤ) : List LLLCall :=
  if deg h = deg f then []
  else
    LLLCall.hensel p f h (henselCofactor p f h) (leastK p (deg h) (bound33 (deg f) (listNormSq f)))
      :: calls31Seq p (leastK p (deg h) (bound33 (deg f) (listNormSq f))) f
        (henselLift p f h (henselCofactor p f h)
          (leastK p (deg h) (bound33 (deg f) (listNormSq f)))).1 (mSeq (deg f) (deg h))

/-- The calls of one pass `step35 p s` of the third step of (3.5): none if it stops, otherwise
algorithm (3.3) and the exact division `f₂ / h₀`. -/
def calls35Step (p : ℕ) [Fact p.Prime] (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    List LLLCall :=
  if deg s.2.1 = 0 then []
  else
    match s.2.2 with
    | [] => []
    | hb :: _ =>
      calls33 p s.2.1 (ofZMod hb) ++ [LLLCall.divExact s.2.1 (alg33 p s.2.1 (ofZMod hb))]

/-- The calls made by `factorSqf f`: the resultant `|R(f, f′)|` and the prime `p`, Berlekamp's
algorithm, and the `deg f` passes of the third step. -/
def callsSqf (f : List ℤ) : List LLLCall :=
  LLLCall.resultant f :: LLLCall.prime (discrResAbs f) ::
    if hp : primeTest (smallPrime (discrResAbs f)) = true then
      haveI : Fact (smallPrime (discrResAbs f)).Prime := ⟨(primeTest_iff _).1 hp⟩
      LLLCall.berl (smallPrime (discrResAbs f)) f ::
        (List.range (deg f)).flatMap fun i => calls35Step (smallPrime (discrResAbs f))
          ((step35 (smallPrime (discrResAbs f)))^[i]
            ([], f, berlekamp (smallPrime (discrResAbs f)) (toZMod (smallPrime (discrResAbs f)) f)))
    else []

/-- The calls of `trialDivOne q fuel g`: each test `dvdZTest q g` divides exactly once, and a
successful test divides again (the cofactor `divExactZ g q`). -/
def callsTrialOne (q : List ℤ) : ℕ → List ℤ → List LLLCall
  | 0, _ => []
  | fuel + 1, g =>
    LLLCall.divExact g q ::
      if dvdZTest q g then LLLCall.divExact g q :: callsTrialOne q fuel (divExactZ g q) else []

/-- The calls of `trialDiv F g`, along the same fold. -/
def callsTrial (F : List (List ℤ)) (g : List ℤ) : List LLLCall :=
  (F.foldl (fun acc q =>
    ((acc.1.1 ++ (trialDivOne q (deg acc.1.2) acc.1.2).1, (trialDivOne q (deg acc.1.2) acc.1.2).2),
      acc.2 ++ callsTrialOne q (deg acc.1.2) acc.1.2))
    ((([] : List (List ℤ)), g), ([] : List LLLCall))).2

/-- **The calls made by algorithm (3.5)**, in order: the resultant `|R(f, f′)|`; then, if it is
nonzero, `callsSqf f`; otherwise the first step `sqfDecomp f = (f₀, g)`, that is, the elimination
`bareissElim` of the gcd matrix `gcdTable [f, f′]` (`g = gcdPrim [f, f′]`) and the exact division
`f / g`, then `callsSqf f₀` and the trial divisions of `g`. -/
def calls35 (f : List ℤ) : List LLLCall :=
  LLLCall.resultant f ::
    if discrResAbs f = 0 then
      LLLCall.bareiss (gcdTable [f, derivL f]) :: LLLCall.divExact f (gcdPrim [f, derivL f]) ::
        (callsSqf (sqfDecomp f).1 ++ callsTrial (factorSqf (sqfDecomp f).1) (sqfDecomp f).2)
    else callsSqf f

/-! ### The explicit bounds -/

/-- Bit lengths of the coefficients of divisors of `f`: `n + λ`. -/
def coeffBits (n lam : ℕ) : ℕ := n + lam

/-- Bit length of the argument `|R(f₀, f₀′)|` of `smallPrime`: `5n² + 2nλ + 2n`. -/
def primeArgBits (n lam : ℕ) : ℕ := 5 * n ^ 2 + 2 * n * lam + 2 * n

/-- The bound on the prime `p` ([LLL82, (3.9)]): `291 + 10n² + 4nλ + 4n`. -/
def pBound (n lam : ℕ) : ℕ := 291 + 10 * n ^ 2 + 4 * n * lam + 4 * n

/-- The bound on the exponent `k` of (3.3): `7n² + 4nλ + 4n + 1`. -/
def kBound (n lam : ℕ) : ℕ := 7 * n ^ 2 + 4 * n * lam + 4 * n + 1

/-- The bound on `⌊log₂ p^k⌋`: `⌊log₂ pBound⌋ + 7n² + 4nλ + 4n + 1`. -/
def pkBits (n lam : ℕ) : ℕ := Nat.log 2 (pBound n lam) + 7 * n ^ 2 + 4 * n * lam + 4 * n + 1

/-- The bound on the absolute values of the entries of the gcd matrix: `2^{pkBits + 1} − 1` (its
entries are below `p^k`, and `⌊log₂ p^k⌋ ≤ pkBits`). -/
def bareissEntryBound (n lam : ℕ) : ℕ := 2 ^ (pkBits n lam + 1) - 1

/-- The bound on the bit lengths of the integers of the elimination `bareissElim` of the gcd matrix
(the entries and pivot determinants of every intermediate table): `(2n + 1)(2n + pkBits + 3) + 1`,
from `stageEntryBound` with at most `2n` columns and entries of absolute value at most
`bareissEntryBound`. -/
def bareissBits (n lam : ℕ) : ℕ := (2 * n + 1) * (2 * n + pkBits n lam + 3) + 1

/-- The bound on the bit lengths of the integers stored by the reduction algorithm on a basis of
`L` ([LLL82, (1.26)]): `4n(⌊log₂ n⌋ + 2 pkBits + 3)`. -/
def lllBits (n lam : ℕ) : ℕ := 4 * n * (Nat.log 2 n + 2 * pkBits n lam + 3)

/-- **The bounds on the input of one call**, for an input `f` with `n = deg f`,
`λ = ⌊log₂ ‖f‖₁⌋` and `L` entries: dimensions and bit lengths `⌊log₂ |x|⌋` of all integers. -/
def CallBound (n lam L : ℕ) : LLLCall → Prop
  | .resultant g => g.length ≤ L ∧ ∀ a ∈ g, Nat.log 2 a.natAbs ≤ coeffBits n lam
  | .prime N => Nat.log 2 N ≤ primeArgBits n lam
  | .berl p g => p ≤ pBound n lam ∧ g.length ≤ L ∧ ∀ a ∈ g, Nat.log 2 a.natAbs ≤ coeffBits n lam
  | .hensel p F H G k => p ≤ pBound n lam ∧ k ≤ kBound n lam ∧ Nat.log 2 (p ^ k) ≤ pkBits n lam ∧
      F.length ≤ L ∧ H.length ≤ n + 1 ∧ G.length ≤ L ∧
      (∀ a ∈ F, Nat.log 2 a.natAbs ≤ coeffBits n lam) ∧ (∀ a ∈ H, 0 ≤ a ∧ a < p) ∧
      (∀ a ∈ G, 0 ≤ a ∧ a < p)
  | .lll m z => m + 1 ≤ n ∧ (∀ i j, Nat.log 2 (z i j).natAbs ≤ pkBits n lam) ∧
      ∀ F : ℕ, (∀ l ≤ m + 1, ((LLL.iRun F (LLL.iInit z)).d l).natAbs < 2 ^ lllBits n lam) ∧
        (∀ i j : Fin (m + 1), j < i → ((LLL.iRun F (LLL.iInit z)).lam i j).natAbs <
          2 ^ lllBits n lam) ∧
        (∀ i c, ((LLL.iRun F (LLL.iInit z)).b i c).natAbs < 2 ^ lllBits n lam)
  | .bareiss T => T.WellFormed ∧ T.numRows ≤ n ^ 2 ∧ T.numCols ≤ 2 * n ∧
      (∀ i : Fin T.numRows, ∀ j : Fin T.numCols,
        |T.toMatrix i j| ≤ (bareissEntryBound n lam : ℤ)) ∧
      Nat.log 2 (Cslib.LinearAlgebra.stageEntryBound T.numRows T.numCols
        (bareissEntryBound n lam)) + 1 ≤ bareissBits n lam ∧
      Cslib.LinearAlgebra.stageEntryBound T.numRows T.numCols (bareissEntryBound n lam) <
        2 ^ bareissBits n lam ∧
      ∀ c ≤ T.numCols,
        (∀ i : Fin T.numRows, ∀ j : Fin T.numCols,
          ((Cslib.LinearAlgebra.bareissElimCols T c).table.entry i j).natAbs ≤
            Cslib.LinearAlgebra.stageEntryBound T.numRows T.numCols (bareissEntryBound n lam)) ∧
        ((Cslib.LinearAlgebra.bareissElimCols T c).pivotDet).natAbs ≤
          Cslib.LinearAlgebra.stageEntryBound T.numRows T.numCols (bareissEntryBound n lam)
  | .divExact F G => F.length ≤ L ∧ G.length ≤ L ∧
      (∀ a ∈ F, Nat.log 2 a.natAbs ≤ coeffBits n lam) ∧
      (∀ a ∈ G, Nat.log 2 a.natAbs ≤ coeffBits n lam)

end ShortestVectorLIP.Factoring
