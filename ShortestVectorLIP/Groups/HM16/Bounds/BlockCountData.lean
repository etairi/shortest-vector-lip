import Mathlib

/-!
# [HM16] for solvable groups: counts in `S₃ ≀ S_k`, `k ≤ 4` (M5, workstream WS2)

Kernel computations for [Ser96, Lemma 2.11]: the number of solutions of `x² = 1` and `x³ = 1`
among the block-respecting permutations of `k` blocks of size `3` (that is, in `S₃ ≀ S_k`), for
`k ≤ 4`. A block-respecting permutation is coded by the list `π` of its block images and the
lists `fs` of its permutations inside the blocks; point `(i, j)` is the number `3 i + j`.

| `k` | `x² = 1` | `x³ = 1` |
|---|---|---|
| 1 | 4 | 3 |
| 2 | 22 | 9 |
| 3 | 136 | 99 |
| 4 | 940 | 945 |

For `k = 4` these are [Ser96]'s "`S₃ ≀ S₄` has `939` elements of order `2` and `944` elements of
order `3`" (plus the identity). Evaluated by `decide +kernel`; the soundness (that these lists
contain the codes of all block-respecting permutations with `x^r = 1`) is
`Bounds/BlockCount.lean`.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.11).
-/

namespace ShortestVectorLIP.HM16

/-- The permutations of `{0, 1, 2}`, as lists of images. -/
def bcPerm3 : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- The permutations of `{0, …, k - 1}` for `1 ≤ k ≤ 4`, as lists of images. -/
def bcPermL : ℕ → List (List ℕ)
  | 1 => [[0]]
  | 2 => [[0, 1], [1, 0]]
  | 3 => bcPerm3
  | 4 => [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
          [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
          [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
          [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]
  | _ => []

/-- All `k`-tuples of permutations of `{0, 1, 2}`. -/
def bcTuples : ℕ → List (List (List ℕ))
  | 0 => [[]]
  | n + 1 => bcPerm3.flatMap fun a => (bcTuples n).map (a :: ·)

/-- The point map of the block-respecting permutation with data `π`, `fs`. -/
def bcTau (π : List ℕ) (fs : List (List ℕ)) (x : ℕ) : ℕ :=
  3 * π.getD (x / 3) 0 + (fs.getD (x / 3) []).getD (x % 3) 0

/-- The `r`-th power of the point map fixes all `3 k` points. -/
def bcCond (k r : ℕ) (π : List ℕ) (fs : List (List ℕ)) : Bool :=
  (List.range (3 * k)).all fun x => (bcTau π fs)^[r] x == x

/-- The data `(π, fs)` with `(π, fs)^r = 1`. -/
def bcList (k r : ℕ) : List (List ℕ × List (List ℕ)) :=
  (bcPermL k).flatMap fun π => ((bcTuples k).filter (bcCond k r π)).map (π, ·)

theorem bcList_one_two : (bcList 1 2).length ≤ 4 := by decide +kernel
theorem bcList_one_three : (bcList 1 3).length ≤ 3 := by decide +kernel
theorem bcList_two_two : (bcList 2 2).length ≤ 22 := by decide +kernel
theorem bcList_two_three : (bcList 2 3).length ≤ 9 := by decide +kernel
theorem bcList_three_two : (bcList 3 2).length ≤ 136 := by decide +kernel
theorem bcList_three_three : (bcList 3 3).length ≤ 99 := by decide +kernel
theorem bcList_four_two : (bcList 4 2).length ≤ 940 := by decide +kernel
theorem bcList_four_three : (bcList 4 3).length ≤ 945 := by decide +kernel

end ShortestVectorLIP.HM16
