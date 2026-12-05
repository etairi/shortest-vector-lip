# Findings in the cited sources

No flaw was found in the paper's mathematics. While formalizing it, a close reading of some of the
sources it cites, and of the works they rest on, found the errors and gaps below. Each is repaired or
avoided in the formalization, and none changes a statement that the paper uses.

One note on the paper itself: the height claim in the last sentence of Lemma 16 (for its output
basis) is not part of the balanced-split interface, so it is proved separately
(`CitedResults.bsBounded_BS`).

## Seress 1996 (bases of primitive solvable groups; used for [HM16] when p ∈ {2, 3})

- The proof of Lemma 2.4 for `e ≥ 5` treats `p^a ≥ 9`, `7` and `5` and skips `p^a ∈ {3, 4, 8}`. At
  `(p^a, e) = (3, 8)` its inequality (3) is false (`10080 > 6560`). That pair is one of the computer
  cases; the formalization replaces (3) by a count over the cosets of `A` in `B`, which covers every
  other case.
- Theorem 3.1 needs the second clause of Theorem 2.1 (at least five non-equivalent bases of size 3
  when no base of size 2 exists). Among the computer cases the text checks it only for `e = 8`; the
  kernel-checked certificates also prove it in `GL(4, 3)` and `GL(6, 2)`.
- In the proof of Lemma 2.10, the reason "`D∘D` contains elements of determinant −1" is false: in its
  4-dimensional representation over `𝔽₃` every element of `D∘D` has determinant 1. The formalization
  proves and uses the weaker bound 2304 instead of 1152, which avoids that step.
- In inequality (5) of Lemma 2.5 the exponent can be read as `⌊e/4⌋` or as `⌈e/4⌉`. The proof gives
  the ceiling, which the formalization uses; with the floor, (5) fails at `(p^a, e) = (4, 9)`.
- The fact that `Sp(4, 2) ≅ S₆` has no element of order 15, which bounds `|ΓL(1, 16) ∩ Sp(4, 2)|` by
  20, is replaced by the weaker bound 50, proved directly from the symplectic form; it suffices.

## Halasi–Podoski 2016, §5 (groups of symplectic type; used for [HM16] when p ≥ 5)

- Theorem 5.13 (the non-monomial case `r = 2`, `q ≡ 3 mod 4`) has no proof ("Omitted."), and
  Theorem 5.14, which rests on it, is only sketched. Both are proved here. Two of its sub-claims are
  inaccurate as stated (2(c) depends on the choice of basis, 3(c) fails in dimension 4) and are not
  needed.
- §5 asserts without proof that `N = R ∘ Z` with `R` extraspecial. This does not follow from the
  assumptions of §5 (a counterexample has `q = 19`, `r = 3`). It holds when `N/Z` is a minimal normal
  subgroup of `G/Z`, which [HM16] §8 supplies, and the formalization proves it from that.
- [HM16] relies on Remark 5.15 (§5 uses coprimality only for `q = 4`, `n = 3` and for `q = 3`,
  `n = 2^k`), which the source leaves to the reader. The formalization proves what [HM16] uses of §5
  for every finite field of characteristic at least 5, without coprimality.

## Halasi–Maróti 2016 [HM16]

- Theorem 3.1(1) uses Hering's theorem; for solvable groups in characteristic at least 5 an
  elementary argument replaces it (a primitive solvable subgroup of `GL(2, q)` has order prime to
  `p`). §5 uses Theorem 2.3 of Halasi–Podoski, which rests on lists of primitive groups obtained with
  the classification and GAP; Seress's Theorem 1.2 replaces it.
- In §6, Theorem 6.1 applies Corollary 3.2 to a subgroup `H` without showing that `H` contains the
  scalars `T^×`, which Corollary 3.2 assumes, or that `H` is completely reducible over `T`, and writes
  `p^d` for `q^d` in its count. The formalization proves Corollary 3.2(1) without the scalars, proves
  the complete reducibility by Clifford's argument over `T`, and replaces the count by a union bound.
- §7 writes `G/Z ≅ (G₁/Z) × (G₂/Z)`, but `G` is only a subdirect product; the argument needs only that
  `G₁` and `G₂` are solvable and irreducible, which holds.

## Kovács–Praeger 1989 [KP89]

- The written proof of the first sentence of the Corollary skips a step: a quotient of a group with
  the prime-divisor property need not have it. The formalization inducts on a bound that quotients
  preserve.

## Luks 1993 and Kantor 1985 (the [KL90] quotient-group algorithms)

- Luks's `p`-NORM (Lemma 9.4) need not terminate: for `G = C₆` and `p = 2` its second recursive call
  is on `G` again. The formalization uses SOL-NORM, which targets the solvable radical directly.
- Kantor's overgroup argument in his §7 is not followed: its Case 1 claim is false for `k ≥ 2`.
  `Groups/AltRecognition/` proves the completeness of the search after his Lemma 6.1 instead.

## Micciancio–Voulgaris 2013 [MV13]

- The printed Algorithm 2 needs an additional call on `2B_n`; the formalization includes it.

## Robinson 2024 [Rob24] and Collins 2007/2008 [Col07], [Col08]

The formalization does not follow these proofs: it derives the cited statements from Theorem E and
degree bounds for the finite simple groups. Reading the sources found:

- [Rob24] Theorem 1.2(i): the bound on `γ` (abelian normal subgroups, the form of Corollary 1.7) is
  not proved in full. The reduction to primitive groups in Lemma 2.1 is only asserted, and Remark 8.4
  says the arguments would have to be repeated. The paper uses only the bound on `α` (the Fitting
  subgroup), which Proposition 8.3 proves.
- [Rob24] Proposition 7.1: the lower bound `q^{n−1} + 1` for the minimal degree of `PSL_n(q)` is false
  for `(n, q) = (3, 2), (3, 4), (4, 2)` (for example `6.L₃(4)` has a faithful representation of degree
  6), and the unitary bound fails for `U₄(2)` and `U₄(3)`. `L₃(4)` and `U₄(3)` are not treated
  elsewhere, although the conclusion holds for them. The factor `|Out(X)|^{1/(d−1)}` is called
  negligible without a bound.
- [Rob24] §6: "`9 < mpr(Suz) < 9.1`" is false (`mpr(Suz) ≥ |Suz|^{1/11} ≈ 11.46`); Proposition 6.2
  still holds.
- [Col08], p. 770: the table's bound `|Aut(²F₄(2)′)| ≤ 2²⁵` is false
  (`|Aut(²F₄(2)′)| = 35,942,400 > 2²⁵`); this is harmless there.
