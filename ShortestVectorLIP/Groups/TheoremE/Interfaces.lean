import ShortestVectorLIP.Groups.TheoremE.Defs

/-!
# Theorem E: the case interfaces (M10, workstream WS0)

The contracts between the work packages of milestone M10 (`docs/notes/M10-study.md`, §§5.2,
6.4). Each interface is a `Prop`, in the style of the cited results of `Cited/Structural.lean`:
a work package proves its interface, and `Groups/TheoremE/Assembly.lean` proves Theorem E and the
two targets (`RobinsonBoundDeg6`, `CollinsUniformBound 42`) from the interfaces.

A case interface takes the induction hypothesis as an explicit hypothesis, with an arbitrary
bound function (`b` for (A), `c` for (B), `s` for (CF)), so that its proof needs only the
induction hypothesis and the assumptions of its case. It concludes with a structural bound (a
product of values of the bound functions, or `|GL_m(q)|`); the assembly instantiates the bound
functions with `k ↦ β k ^ (k - 1)` and does the arithmetic. The case interfaces are stated for
every isomorphism-invariant property `P` (one proof serves both targets), for linear groups
`G : Subgroup (V ≃ₗ[ℂ] V)` on an arbitrary finite-dimensional complex space and for permutation
groups `H : Subgroup (Equiv.Perm X)` on an arbitrary finite set.

## The statements

* `StatementA P n k`, `StatementB P t k`: (A) and (B) in the matrix forms of `RobinsonBound`
  (subgroups of `GL (Fin n) ℂ` and of `Equiv.Perm (Fin t)`), from the representation forms
  `FittingBound`, `PermBound` of `Defs.lean` by `FittingBound.statementA`, `PermBound.statementB`.

## Case interfaces, one per case of §5.2

(B), for `H ≤ Sym(X)` in the class, `|X| = t ≥ 2` (work package C):
* `PermIntransitiveCase`: `|H| ≤ c t₁ * c t₂`, `t₁ + t₂ = t`;
* `PermImprimitiveCase`: `|H| ≤ c b * c a ^ b` for `b` blocks of size `a`;
* `PermAffineCase`: `|H| ≤ q^m |GL_m(q)|`, `t = q^m` (no induction hypothesis);
* `PermNonAffineCase`: `|H| ≤ k` from (A) in dimension `t - 1` with bound `k`.

(A), for finite `G ≤ GL(V)` in the class, `dim V = n ≥ 2`:
* `LinearReducibleCase` (work package B): index `≤ b n₁ * b n₂`, `n₁ + n₂ = n`;
* `LinearImprimitiveCase` (B): index `≤ c t * b a ^ t` for `t` blocks of dimension `a`;
* `LinearPrimitiveNilpotentCase` (D), `F(G) > Z(G)`: index `≤ |GL_{2m}(q)| * b f`,
  `q^m f ≤ n`;
* `LinearPrimitiveComponentCase` (E), `F(G) = Z(G) < G`: index `≤ c t * ∏ s(dᵢ) * b e`,
  `e ∏ dᵢ ≤ n`, from (CF) with bound `s`.

Arithmetic (work package D): `ArithA1`, `ArithA2`. The ten classification-free inputs are
bundled as `TheoremEInputs`.

## The inputs of the two targets

* `CFQ6`: (CF_{Q₆,60}), the only classification-dependent input (work packages G/H, CFSG mode).
* `AlternatingStep`, `MonomialStep`, `ChermakDelgadoStep` (work package J), for the uniform
  Jordan bound.

## What the proofs of the case interfaces may use

The class `CompositionFactorsSatisfy · P` is closed under subnormal subgroups and quotients
(`ShortestVectorLIP.Groups.Fitting.CompositionFactors`, work package A, which needs the
isomorphism invariance `IsIsoInvariant P` given to each interface). The Fitting subgroup
`fittingSubgroup` (characteristic, nilpotent for finite groups, containing every nilpotent normal
subgroup) is in `ShortestVectorLIP.Groups.Fitting.Basic`. The induction hypotheses apply to
groups with faithful representations or actions (`FittingBound`, `PermBound`), so they apply
directly to the groups induced on invariant subspaces, blocks and multiplicity spaces.

## References

* `docs/notes/M10-study.md`, §5.2 (the cases, quoted in the docstrings below), §6.4 (work
  packages).
* [CD89] A. Chermak and A. Delgado, *A measuring argument for finite groups*, Proc. Amer. Math.
  Soc. 107 (1989), no. 4, 907–914.
* [GH09] A. Goren and M. Herzog, *A general measuring argument for finite permutation groups*,
  Proc. Amer. Math. Soc. 137 (2009), no. 10, 3197–3205.
-/

open Matrix

namespace ShortestVectorLIP.TheoremE

/-! ## The statements (A) and (B) in matrix form -/

section Statements

/-- **Statement (A)** of Theorem E (`docs/notes/M10-study.md`, §5.1) at dimension `n` with
bound `k`, in the matrix form of `RobinsonBound`: every finite `G ≤ GL(n, ℂ)` in the class
`CompositionFactorsSatisfy · P` has a nilpotent normal subgroup of index at most `k`. Theorem E
gives it with `k = β n ^ (n - 1)` (`theoremE_statementA`). -/
def StatementA (P : ∀ (Q : Type) [Group Q], Prop) (n k : ℕ) : Prop :=
  ∀ G : Subgroup (GL (Fin n) ℂ), Finite G → CompositionFactorsSatisfy G P →
    HasNilpotentNormalOfIndexLE G k

/-- **Statement (B)** of Theorem E at degree `t` with bound `k`: every `H ≤ Sym(t)` in the class
`CompositionFactorsSatisfy · P` has at most `k` elements. Theorem E gives it with
`k = β t ^ (t - 1)` (`theoremE_statementB`). -/
def StatementB (P : ∀ (Q : Type) [Group Q], Prop) (t k : ℕ) : Prop :=
  ∀ H : Subgroup (Equiv.Perm (Fin t)), CompositionFactorsSatisfy H P → Nat.card H ≤ k

variable {P : ∀ (Q : Type) [Group Q], Prop}

/-- The representation form of (A) gives the matrix form. -/
theorem FittingBound.statementA {n k : ℕ} (h : FittingBound P n k) : StatementA P n k :=
  fun G _ hG => h.exists_of_gl G hG

/-- The action form of (B) gives the matrix form. -/
theorem PermBound.statementB {t k : ℕ} (h : PermBound P t k) : StatementB P t k :=
  fun H hH => h.card_le_of_fin H hH

end Statements

/-! ## (B): the cases for permutation groups -/

/-- **(B), intransitive case** (§5.2: "intransitive (`t = t₁ + t₂`): `H ↪ H^{Ω₁} × H^{Ω₂}`
(quotients)"). If `H ≤ Sym(X)` in the class is not transitive, then `X` splits into two nonempty
`H`-invariant parts of sizes `t₁ + t₂ = t`; `H` embeds into the product of the groups it induces
on the parts, which are quotients of `H` acting faithfully on `t₁ < t` and `t₂ < t` points, so
`|H| ≤ c t₁ * c t₂` by (B) below `t` with bound `c`. -/
def PermIntransitiveCase : Prop :=
  ∀ (P : ∀ (Q : Type) [Group Q], Prop), IsIsoInvariant P → ∀ (t : ℕ) (c : ℕ → ℕ), 2 ≤ t →
    (∀ s < t, PermBound P s (c s)) →
    ∀ (X : Type) [Finite X], Nat.card X = t → ∀ H : Subgroup (Equiv.Perm X),
      CompositionFactorsSatisfy H P → ¬ MulAction.IsPretransitive H X →
        ∃ t₁ t₂ : ℕ, 1 ≤ t₁ ∧ 1 ≤ t₂ ∧ t₁ + t₂ = t ∧ Nat.card H ≤ c t₁ * c t₂

/-- **(B), transitive imprimitive case** (§5.2: "transitive imprimitive (`b` blocks of size
`a`): kernel `K`, `|H| ≤ |H/K| ∏|K^{Bᵢ}| ≤ β(b)^{b−1} β(a)^{b(a−1)}`"). If `H` is transitive but
not primitive, a nontrivial block system has `b ≥ 2` blocks of size `a ≥ 2`, `a * b = t`. With
`K` the kernel of the action on the blocks, `H ⧸ K` acts faithfully on `b` points, and `K` (a
normal subgroup, so in the class) embeds into the product of the groups it induces on the `b`
blocks (quotients of `K` acting on `a` points). So `|H| ≤ c b * c a ^ b` by (B) below `t`. -/
def PermImprimitiveCase : Prop :=
  ∀ (P : ∀ (Q : Type) [Group Q], Prop), IsIsoInvariant P → ∀ (t : ℕ) (c : ℕ → ℕ), 2 ≤ t →
    (∀ s < t, PermBound P s (c s)) →
    ∀ (X : Type) [Finite X], Nat.card X = t → ∀ H : Subgroup (Equiv.Perm X),
      CompositionFactorsSatisfy H P → MulAction.IsPretransitive H X →
      ¬ MulAction.IsPreprimitive H X →
        ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = t ∧ Nat.card H ≤ c b * c a ^ b

/-- **(B), primitive affine case** (§5.2: "primitive with an abelian minimal normal subgroup
`N`: `N` regular elementary abelian, `t = q^m`, `H = N ⋊ H_x`, `H_x ↪ GL_m(q)`;
`|H| ≤ q^m |GL_m(q)|`"). A minimal normal subgroup of `H` inside a nontrivial abelian normal
subgroup is transitive (`H` is primitive), hence regular, of order `t = q^m`, and elementary
abelian; a point stabilizer acts faithfully on it by conjugation. Neither an induction hypothesis
nor the class is needed. The assembly concludes with `ArithA1`. -/
def PermAffineCase : Prop :=
  ∀ (t : ℕ), 2 ≤ t → ∀ (X : Type) [Finite X], Nat.card X = t →
    ∀ H : Subgroup (Equiv.Perm X), MulAction.IsPreprimitive H X →
    (∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N) →
      ∃ q m : ℕ, q.Prime ∧ 1 ≤ m ∧ q ^ m = t ∧
        Nat.card H ≤ q ^ m * Nat.card (GL (Fin m) (ZMod q))

/-- **(B), primitive non-affine case** (§5.2: "primitive otherwise: `F(H) = 1` …; the deleted
permutation module embeds `H ↪ GL_{t−1}(ℂ)`; (A) for `t − 1`"). If `H` has no nontrivial
abelian normal subgroup, it acts faithfully on the deleted permutation module
`{v : X → ℂ | ∑ₓ v x = 0}` of dimension `t - 1`. (A) in dimension `t - 1` with bound `k` gives a
nilpotent normal subgroup of index at most `k`; it is trivial, because the center of a
nontrivial nilpotent normal subgroup is a nontrivial abelian normal subgroup of `H`. So
`|H| ≤ k`. (Primitivity is not needed for this argument; the assembly has it, so it is a
hypothesis.) -/
def PermNonAffineCase : Prop :=
  ∀ (P : ∀ (Q : Type) [Group Q], Prop), IsIsoInvariant P → ∀ (t k : ℕ), 2 ≤ t →
    FittingBound P (t - 1) k →
    ∀ (X : Type) [Finite X], Nat.card X = t → ∀ H : Subgroup (Equiv.Perm X),
      CompositionFactorsSatisfy H P → MulAction.IsPreprimitive H X →
      (∀ N : Subgroup H, N.Normal → IsMulCommutative N → N = ⊥) → Nat.card H ≤ k

/-! ## (A): the cases for linear groups -/

/-- **(A), reducible case** (§5.2: "`V = V₁ ⊕ V₂` (Maschke); `N = G ∩ (F(G₁) × F(G₂))` is
nilpotent normal"). If `G` is reducible, `V = V₁ ⊕ V₂` with nonzero invariant summands
(Maschke). The groups `Gᵢ` induced on `Vᵢ` are quotients of `G` with faithful representations of
dimension `nᵢ < n`, so (A) below `n` with bound `b` gives nilpotent normal subgroups `Nᵢ ≤ Gᵢ` of
index at most `b nᵢ`. The intersection of their preimages in `G` is normal, nilpotent (it embeds
into `N₁ × N₂`) and of index at most `b n₁ * b n₂`. -/
def LinearReducibleCase : Prop :=
  ∀ (P : ∀ (Q : Type) [Group Q], Prop), IsIsoInvariant P → ∀ (n : ℕ) (b : ℕ → ℕ), 2 ≤ n →
    (∀ k < n, FittingBound P k (b k)) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G],
      CompositionFactorsSatisfy G P → ¬ HM16.IsIrreducibleLin G →
        ∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ n₁ + n₂ = n ∧
          HasNilpotentNormalOfIndexLE G (b n₁ * b n₂)

/-- **(A), irreducible imprimitive case** (§5.2: "blocks `V₁, …, V_t`; kernel `K`;
`|G/K| ≤ β(t)^{t−1}` by (B) (`t ≤ n`); `[K : F(K)] ≤ ∏ [Kᵢ : F(Kᵢ)]`; `F(K)` is characteristic in
`K`, so `F(K) ≤ F(G)`"). If `G` is irreducible but not primitive, a system of imprimitivity has
`t ≥ 2` blocks, permuted transitively, all of the same dimension `a`, `a * t = n`. With `K` the
kernel of the action on the blocks, `G ⧸ K` acts faithfully on `t ≤ n` points (bound `c t` from
(B)); each group `Kᵢ` induced by `K` on a block has a nilpotent normal subgroup of index at most
`b a` ((A) in dimension `a < n`), so `[K : F(K)] ≤ b a ^ t`. As `F(K)` is characteristic in `K`,
it is a nilpotent normal subgroup of `G` of index at most `c t * b a ^ t`. -/
def LinearImprimitiveCase : Prop :=
  ∀ (P : ∀ (Q : Type) [Group Q], Prop), IsIsoInvariant P → ∀ (n : ℕ) (b c : ℕ → ℕ), 2 ≤ n →
    (∀ k < n, FittingBound P k (b k)) → (∀ s ≤ n, PermBound P s (c s)) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G],
      CompositionFactorsSatisfy G P → HM16.IsIrreducibleLin G → ¬ HM16.IsPrimitiveLin G →
        ∃ a t : ℕ, 1 ≤ a ∧ 2 ≤ t ∧ a * t = n ∧ HasNilpotentNormalOfIndexLE G (c t * b a ^ t)

/-- **(A), primitive case with `F(G) > Z(G)`** (§5.2: "`M/Z(G)` minimal normal in `G/Z(G)`
inside `F(G)/Z(G)`, so elementary abelian of order `q^{2m}`; `[M, M] ≤ Ω₁(Z(G)) ≅ C_q`; the
commutator form on `M/Z(G)` is alternating and non-degenerate … the kernel of
`G → GL(M/Z(G))` is `M C_G(M)` … `dim W ≥ q^m`. With `f = n / dim W` and
`C = C_G(M) ↪ GL_f(ℂ)` (P3): `M F(C)` is nilpotent normal and
`[G : F(G)] ≤ [G : MC][C : F(C)] ≤ |GL_{2m}(q)| β(f)^{f−1}`"). Here `G` is primitive and some
nilpotent normal subgroup is not central. `W` is an irreducible constituent of `V|_M`
(`V|_M ≅ W^{⊕f}`), so `q^m * f ≤ n`, and `C` acts faithfully on the `f`-dimensional
multiplicity space, so (A) in dimension `f < n` with bound `b` gives `[C : F(C)] ≤ b f`. The
assembly concludes with `ArithA2`. -/
def LinearPrimitiveNilpotentCase : Prop :=
  ∀ (P : ∀ (Q : Type) [Group Q], Prop), IsIsoInvariant P → ∀ (n : ℕ) (b : ℕ → ℕ), 2 ≤ n →
    (∀ k < n, FittingBound P k (b k)) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G],
      CompositionFactorsSatisfy G P → HM16.IsPrimitiveLin G →
      (∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ ¬ N ≤ Subgroup.center G) →
        ∃ q m f : ℕ, q.Prime ∧ 1 ≤ m ∧ 1 ≤ f ∧ q ^ m * f ≤ n ∧
          HasNilpotentNormalOfIndexLE G (Nat.card (GL (Fin (2 * m)) (ZMod q)) * b f)

/-- **(A), primitive case with `F(G) = Z(G) < G`** (§5.2: "`M/Z(G)` minimal normal is
nonabelian (else `M` nilpotent), so `M/Z(G) ≅ X^t` …, `X ∈ Q`. `E = [M, M]` is perfect,
`M = EZ(G)`, and `E = L₁ ⋯ L_t`, `Lᵢ` quasisimple, `Lᵢ/Z(Lᵢ) ≅ X`, pairwise commuting.
`V|_E ≅ W^{⊕e}` (P3), `W` faithful irreducible; `W|_{Lᵢ}` is homogeneous with faithful
constituent `Wᵢ` of dimension `dᵢ ≥ 2`, and `dim W ≥ ∏ dᵢ` … `K = ∩ N_G(Lᵢ) ◁ G`,
`|G/K| ≤ β(t)^{t−1}` (B). `K → ∏ Aut(Lᵢ)` has kernel `C_G(E)`, and its image lies in
`∏ Stab_{Aut(Lᵢ)}(Wᵢ)` …, so `[K : C_G(E)] ≤ ∏ β(dᵢ)^{dᵢ−1}` by (CF). `C_G(E) ↪ GL_e(ℂ)`, `e < n`,
`F(C_G(E)) = Z(G)`: `[C_G(E) : Z(G)] ≤ β(e)^{e−1}`"). Here `G` is primitive and not nilpotent,
and every nilpotent normal subgroup is central. The conclusion is witnessed by `Z(G)`:
`[G : Z(G)] ≤ c t * ∏ s(dᵢ) * b e` with `e * ∏ dᵢ ≤ n`, from (B) in degree `t ≤ n` with bound
`c`, (CF) with bound `s` (through `CFInput.card_repStabilizer_le_of_linear`), and (A) in
dimension `e < n` with bound `b`. -/
def LinearPrimitiveComponentCase : Prop :=
  ∀ (P : ∀ (Q : Type) [Group Q], Prop), IsIsoInvariant P → ∀ (n : ℕ) (b c s : ℕ → ℕ), 2 ≤ n →
    (∀ k < n, FittingBound P k (b k)) → (∀ r ≤ n, PermBound P r (c r)) → CFInput P s →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G],
      CompositionFactorsSatisfy G P → HM16.IsPrimitiveLin G → ¬ Group.IsNilpotent G →
      (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ Subgroup.center G) →
        ∃ (t : ℕ) (d : Fin t → ℕ) (e : ℕ), 1 ≤ t ∧ (∀ i, 2 ≤ d i) ∧ 1 ≤ e ∧
          e * ∏ i, d i ≤ n ∧ HasNilpotentNormalOfIndexLE G (c t * (∏ i, s (d i)) * b e)

/-! ## Arithmetic -/

/-- **(A1)** (§5.2): `q^m |GL_m(q)| ≤ 60^{q^m − 1}` for every prime `q` and `m ≥ 1`. Used in the
primitive affine case of (B). The study checked it numerically for primes `q < 400` with
`q^m ≤ 3001` (evidence, not a proof); a proof can start from `|GL_m(q)| < q^{m²}`. -/
def ArithA1 : Prop :=
  ∀ q m : ℕ, q.Prime → 1 ≤ m → q ^ m * Nat.card (GL (Fin m) (ZMod q)) ≤ 60 ^ (q ^ m - 1)

/-- **(A2)** (§5.2): `|GL_{2m}(q)| ≤ 60^{q^m − 1}` for every prime `q` and `m ≥ 1`. Used in the
primitive case with `F(G) > Z(G)` of (A). Checked numerically in the same range as (A1). -/
def ArithA2 : Prop :=
  ∀ q m : ℕ, q.Prime → 1 ≤ m → Nat.card (GL (Fin (2 * m)) (ZMod q)) ≤ 60 ^ (q ^ m - 1)

/-- **The classification-free inputs of Theorem E**: the eight case interfaces of §5.2 and the
arithmetic facts (A1), (A2). Theorem E (`theoremE`) assumes these and (CF). -/
structure TheoremEInputs : Prop where
  /-- (B), intransitive case. -/
  permIntransitive : PermIntransitiveCase
  /-- (B), transitive imprimitive case. -/
  permImprimitive : PermImprimitiveCase
  /-- (B), primitive affine case. -/
  permAffine : PermAffineCase
  /-- (B), primitive non-affine case. -/
  permNonAffine : PermNonAffineCase
  /-- (A), reducible case. -/
  linearReducible : LinearReducibleCase
  /-- (A), irreducible imprimitive case. -/
  linearImprimitive : LinearImprimitiveCase
  /-- (A), primitive case with `F(G) > Z(G)`. -/
  linearPrimitiveNilpotent : LinearPrimitiveNilpotentCase
  /-- (A), primitive case with `F(G) = Z(G) < G`. -/
  linearPrimitiveComponent : LinearPrimitiveComponentCase
  /-- (A1). -/
  arithA1 : ArithA1
  /-- (A2). -/
  arithA2 : ArithA2

/-! ## The inputs of the two targets -/

/-- **(CF_{Q₆,60})** (§5.4): the input (CF) for the class of groups with no alternating
composition factor of degree greater than `6` and `β ≡ 60`. For every finite quasisimple `L`
whose central quotient is not `Alt_m` for any `m ≥ 7`, and every faithful irreducible
`ρ : L →* GL (Fin d) ℂ`, at most `60^{d−1}` automorphisms `α` of `L` have `ρ ∘ α` conjugate to
`ρ`. Note that `A₅` and `A₆` lie in `Q₆` and are covered here.

This is the only classification-dependent input of both targets. It is to be proved in the CFSG
build mode (work packages G/H) from the classification, two-generation (`|Aut X| ≤ |X|²`, with
`Aut(L) ↪ Aut(L/Z(L))` for perfect `L`), lower bounds for the degrees of nontrivial projective
representations and orders of the simple groups, and the small-group facts (S4 of §6.2: `A₅`
through `SL₂(5)` and `S₅ ⊄ PGL₂(ℂ)`, and `|Aut X|` for `A₆`, `L₂(7)`, `PSp₄(3)`, `U₄(3)`,
`J₂`, `Sp₆(2)`, `Ω⁺₈(2)`, `Suz`). -/
def CFQ6 : Prop :=
  CFInput (NotAlternatingAbove 6) fun d => 60 ^ (d - 1)

/-- **The alternating step** (§5.5): the input (CF) for the quasisimple groups whose central
quotient is `Alt_m` with `m ≥ 7`, with the bound `β(d)^{d−1}` for `β(d) = (2d)^{20}`. Sketch
from the study (§5.5, checked by hand only): `Alt_m` contains `F₂^{2k}`, `k = ⌊m/4⌋`, so every
faithful irreducible representation of a quasisimple `L` over `Alt_m` has degree `d ≥ k + 1`; with
`|Aut(Alt_m)| ≤ (m!)²` (two-generation), `(m!)² ≤ (2d)^{20(d−1)}` (checked numerically in the
study for `m < 3000`; a proof is needed). With `CFQ6` it gives (CF) for all quasisimple groups
(`cfInput_anyGroup_of`). Only `m ≥ 7` is needed, since `A₅` and `A₆` are covered by `CFQ6`. -/
def AlternatingStep : Prop :=
  CFInput (IsAlternatingAbove 6) fun d => ((2 * d) ^ 20) ^ (d - 1)

/-- **The monomial step** (§5.5): a finite nilpotent subgroup of `GL(V)`, `V` a
finite-dimensional complex vector space, has an abelian subgroup of index at most `(dim V)!`.
(A finite nilpotent linear group is monomial: in a suitable basis its elements are monomial
matrices, and the diagonal ones form an abelian subgroup whose quotient embeds into
`Sym(dim V)`.) -/
def MonomialStep : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (G : Subgroup (V ≃ₗ[ℂ] V)) [Finite G], Group.IsNilpotent G →
      ∃ A : Subgroup G, IsMulCommutative A ∧ A.index ≤ (Module.finrank ℂ V).factorial

/-- **The Chermak–Delgado step**: a finite group with an abelian subgroup `A` has an abelian
normal subgroup of index at most `[G : A]²`. It follows from the measuring argument of [CD89, §1]
for the measure `|X| |C_G(X)|` of subgroups `X ≤ G`: the least subgroup of maximal measure is
characteristic and abelian, and its measure is at least that of `A`, which is at least `|A|²`.
The statement is not given in this form in [CD89] (`docs/papers/CD89`); [GH09] generalizes the
measuring argument. With `MonomialStep` and Theorem E it gives `CollinsUniformBound 42`. -/
def ChermakDelgadoStep : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup G), IsMulCommutative A →
    HasAbelianNormalOfIndexLE G (A.index ^ 2)

end ShortestVectorLIP.TheoremE
