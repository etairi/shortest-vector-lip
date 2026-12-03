import ShortestVectorLIP.Groups.HM16.Defs

/-!
# [HM16, §8] for solvable groups in characteristic `≥ 5`: the interface (M5, WS5)

The groups of symplectic type of [HM16, §8], in the form the induction of `LargeP/Main.lean`
reaches them (after the reducible, imprimitive, semilinear and tensor steps, [HM16, §§4–7]):
`Z ≤ N ≤ G ≤ GL(V)` over a finite field `F` of characteristic `≥ 5`, with `Z` the scalars, `G`
solvable, `N` normalized by `G`, `N / Z` a minimal normal subgroup of `G / Z`, and `V`
absolutely irreducible for `N` (irreducible with only scalar endomorphisms commuting with `N`).
Then `G` has a base of size `2`. The proof follows [HP16, §5] (Theorems 5.4–5.14, Remark 5.15)
with the repairs of `docs/notes/M5-WS5-review.md`, part B; it is in the files
`LargeP/Symplectic/*.lean`.

No primitivity of `G` is assumed. The degenerate cases are included: if `N = Z`, the hypotheses
force `dim V = 1`.

## Main definition

* `SymplecticBaseTwo`: the statement above, quantified over all finite fields of characteristic
  `≥ 5` and all finite-dimensional spaces.

## References

* [HM16] Z. Halasi, A. Maróti, *The minimal base size for a p-solvable linear group*,
  Proc. Amer. Math. Soc. 144 (2016), 3231–3242; arXiv:1310.5454v3, §8.
* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

/-- **[HM16, §8] (groups of symplectic type), `q ≥ 5`, for solvable groups.** Let `F` be a finite
field of characteristic at least `5`, `V` a finite-dimensional `F`-space, and
`Z ≤ N ≤ G ≤ GL(V)` with `Z = scalarSubgroup F V`, such that `G` is solvable, `G` normalizes `N`,
`N / Z` is a minimal normal subgroup of `G / Z` (every `G`-normal `M` with `Z ≤ M ≤ N` is `Z` or
`N`), `N` acts irreducibly on `V`, and every endomorphism commuting with `N` is a scalar. Then
`G` has a base of size `2`. -/
def SymplecticBaseTwo : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], 5 ≤ ringChar F →
    ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (G N : Subgroup (V ≃ₗ[F] V)), Group.IsSolvable G → N ≤ G →
      scalarSubgroup F V ≤ N → (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) →
      (∀ M : Subgroup (V ≃ₗ[F] V), scalarSubgroup F V ≤ M → M ≤ N →
        (∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M) → M = scalarSubgroup F V ∨ M = N) →
      IsIrreducibleLin N →
      (∀ f : V →ₗ[F] V, (∀ x ∈ N, ∀ v, f (x v) = x (f v)) → ∃ c : F, ∀ v, f v = c • v) →
        ∃ v : Fin 2 → V, IsBaseLin G v

end ShortestVectorLIP.HM16
