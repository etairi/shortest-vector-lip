import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import ShortestVectorLIP.Groups.CyclotomicBounds

/-!
# Abelian sections through a permutation action

This module formalizes the first part of Lemma 12 (*Indices controlled by the permutation
action*, §5.1) of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*, namely the bounds (22).

In the paper, `P ⊆ Sym(Ω) × GL(T)` is the paired image of a group acting on a set `Ω` of `m`
symbols and on a rational space `T`, with permutation projection `σ` and matrix projection `ρ`.
The map `ρ` restricts to an isomorphism of `ker σ` onto `C = ρ(ker σ)`, a finite subgroup of the
units of a field `F` with `[F : ℚ] ≤ w`. For `U ≤ P` and `V ⊴ U` with `U/V` abelian, (22) states

  `|C| ≤ 2w²`,   `|U/V| ≤ 2w² 3^{m/3}`.

The proof runs through the exact sequence `1 → V C_U/V → U/V → σ(U)/σ(V) → 1`, with
`C_U = U ∩ ker σ`. Its kernel `V C_U/V ≅ C_U/(C_U ∩ V)` has order at most `|C_U| ≤ |C|`, and the
abelian quotient `σ(U)/σ(V)` of the permutation group `σ(U)` of degree `m` has order at most
`3^{m/3}` by Kovács–Praeger [KP89, Corollary, p. 284].

Here `U` is an abstract finite group and `σ : U →* Perm (Fin m)` is the permutation action, so
`σ.ker` plays the role of `C_U`. The Kovács–Praeger bound is a cited result: it is the
proposition `KovacsPraeger`, taken as a hypothesis and not proved. To avoid real exponents, the
bounds involving `3^{m/3}` are stated in cubed form: `|U/V|³ ≤ |ker σ|³ 3^m`.

Theorem 1 does not use the results of this module that assume [KP89] (`card_quotient_cube_le`,
`card_quotient_cube_le_of_field`), and `KovacsPraeger` is not among its hypotheses. Lemma 14
uses (22) only through `3^{m/3} ≤ 2^m`, so it needs only the weaker bound
`|U/V| ≤ |ker σ| · 2^m`, which `ShortestVectorLIP.Groups.AbelianQuotientBound` proves without
[KP89] (`card_quotient_le_two_pow`). The sharp statements are kept as the paper's form of (22).

The formal argument uses indices rather than the exact sequence itself. Put `N = V ⊔ ker σ`.
Then `[U : V] = [U : N] [N : V]` and `[N : V] = [ker σ : ker σ ⊓ V] ≤ |ker σ|` (the second
isomorphism theorem, `Subgroup.relIndex_sup_left`). The image `M = σ(V)` is normal in `σ(U)`
with abelian quotient, and `[σ(U) : M] = [U : N]`, so `[U : N]` is at most the order of the
abelianization of `σ(U)`.

## Main results

* `ShortestVectorLIP.KovacsPraeger`: the statement of [KP89, Corollary, p. 284], in cubed
  form.
* `ShortestVectorLIP.card_quotient_le_card_abelianization`: an abelian quotient of a finite
  group has order at most that of the abelianization.
* `ShortestVectorLIP.card_quotient_cube_le`: `|U/V|³ ≤ |ker σ|³ 3^m`, given [KP89] (not used
  by Theorem 1).
* `ShortestVectorLIP.card_ker_le_two_mul_sq`: `|ker σ| ≤ 2w²` when `ker σ` embeds into the
  units of a field of characteristic zero of degree at most `w` over `ℚ` (the bound `|C| ≤ 2w²`
  of (22)).
* `ShortestVectorLIP.card_quotient_cube_le_of_field`: `|U/V|³ ≤ (2w²)³ 3^m`, given [KP89]
  (the bound `|U/V| ≤ 2w² 3^{m/3}` of (22); not used by Theorem 1).

## References

* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), no. 2, 283–292.
-/

namespace ShortestVectorLIP

/-- **[KP89, Corollary, p. 284]** (Kovács–Praeger, *Finite permutation groups with large abelian
quotients*, Pacific J. Math. 136 (1989)):

> COROLLARY. If `G` is a permutation group of degree `n` and if `|G/G′|` denotes the order of its
> largest abelian quotient, then either `|G/G′| = 1` or `|G/G′|` has a prime divisor `p` such that
> `|G/G′| ≤ p^{n/p}`. Consequently, `|G/G′| ≤ 3^{n/3}`.

The second sentence, stated in cubed form: `|G/G′|³ ≤ 3ⁿ`. The bound is attained at `n = 3k` by
`C₃^k`. A cited result, used as a hypothesis only by the sharp statements of (22)
(`card_quotient_cube_le` and its consequences); it is not a hypothesis of Theorem 1, which uses
the weaker `card_abelianization_le_two_pow` (`|G/G′| ≤ 2ⁿ`, proved). -/
def KovacsPraeger : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))), Nat.card (Group.Abelianization G) ^ 3 ≤ 3 ^ n

/-- A normal subgroup with abelian quotient contains the commutator subgroup. -/
theorem commutator_le_of_quotient_comm {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ∀ a b : G ⧸ N, a * b = b * a) : commutator G ≤ N :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (isMulCommutative_iff.mpr hN)

/-- An abelian quotient of a finite group has order at most that of the abelianization. -/
theorem card_quotient_le_card_abelianization {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    [N.Normal] (hN : ∀ a b : G ⧸ N, a * b = b * a) :
    Nat.card (G ⧸ N) ≤ Nat.card (Group.Abelianization G) :=
  Subgroup.index_antitone (commutator_le_of_quotient_comm N hN)

/-- **Lemma 12, abelian sections through a permutation action.** If `σ : U →* Perm (Fin m)`,
`V ⊴ U` and `U/V` is abelian, then `|U/V| ≤ |ker σ| · 3^{m/3}` (cubed form), given [KP89].
Theorem 1 does not use it: Lemma 14 uses the weak form `card_quotient_le_two_pow`. -/
theorem card_quotient_cube_le (hKP : KovacsPraeger) {U : Type*} [Group U] [Finite U] {m : ℕ}
    (σ : U →* Equiv.Perm (Fin m)) (V : Subgroup U) [V.Normal]
    (hV : ∀ a b : U ⧸ V, a * b = b * a) :
    Nat.card (U ⧸ V) ^ 3 ≤ Nat.card σ.ker ^ 3 * 3 ^ m := by
  -- `τ : U → σ(U)` is surjective with kernel `ker σ`.
  have hτ : Function.Surjective σ.rangeRestrict := σ.rangeRestrict_surjective
  -- `M = σ(V)` contains the commutator subgroup of `σ(U)`, i.e. `σ(U)/σ(V)` is abelian.
  have hcomm : commutator σ.range ≤ V.map σ.rangeRestrict := by
    rw [← map_commutator_of_surjective hτ]
    exact Subgroup.map_mono (commutator_le_of_quotient_comm V hV)
  -- `[σ(U) : M]` is at most the order of the abelianization of `σ(U)`.
  have hM : (V.map σ.rangeRestrict).index ≤ Nat.card (Group.Abelianization σ.range) :=
    Subgroup.index_antitone hcomm
  -- `[σ(U) : M] = [U : V ⊔ ker σ]`.
  have hMN : (V.map σ.rangeRestrict).index = (V ⊔ σ.ker).index := by
    rw [Subgroup.index_map, σ.ker_rangeRestrict, σ.rangeRestrict.range_eq_top_of_surjective hτ,
      Subgroup.index_top, mul_one]
  -- `[V ⊔ ker σ : V] = [ker σ : ker σ ⊓ V] ≤ |ker σ|`.
  have hNV : V.relIndex (V ⊔ σ.ker) ≤ Nat.card σ.ker := by
    rw [Subgroup.relIndex_sup_left]
    exact Nat.le_of_dvd Nat.card_pos (V.relIndex_dvd_card σ.ker)
  -- `[U : V] = [V ⊔ ker σ : V] [U : V ⊔ ker σ]`.
  have hUV : Nat.card (U ⧸ V) ≤ Nat.card σ.ker * Nat.card (Group.Abelianization σ.range) := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex_mul_index (le_sup_left : V ≤ V ⊔ σ.ker),
      ← hMN]
    exact Nat.mul_le_mul hNV hM
  calc Nat.card (U ⧸ V) ^ 3
      ≤ (Nat.card σ.ker * Nat.card (Group.Abelianization σ.range)) ^ 3 :=
        Nat.pow_le_pow_left hUV 3
    _ = Nat.card σ.ker ^ 3 * Nat.card (Group.Abelianization σ.range) ^ 3 := mul_pow _ _ _
    _ ≤ Nat.card σ.ker ^ 3 * 3 ^ m := Nat.mul_le_mul_left _ (hKP m σ.range)

/-- **Lemma 12, Eq. (22), first bound.** If the kernel of `σ` embeds into the units of a field of
characteristic zero of degree at most `w` over `ℚ`, then `|ker σ| ≤ 2w²`: the image is a finite
subgroup `C` of `Fˣ`, so `|C| ≤ 2 [F : ℚ]²` (`card_le_two_mul_finrank_sq`). -/
theorem card_ker_le_two_mul_sq {U : Type*} [Group U] [Finite U] {m w : ℕ}
    (σ : U →* Equiv.Perm (Fin m)) {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F ≤ w) (ρ : σ.ker →* Fˣ) (hρ : Function.Injective ρ) :
    Nat.card σ.ker ≤ 2 * w ^ 2 := by
  have : Finite ρ.range := Finite.of_equiv _ (MonoidHom.ofInjective hρ).toEquiv
  rw [Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv]
  exact (card_le_two_mul_finrank_sq ρ.range).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hF 2))

/-- **Lemma 12, Eq. (22).** If moreover the kernel of `σ` embeds into the units of a field of
characteristic zero of degree at most `w` over `ℚ` (as `ρ` does on the paired image), then
`|U/V| ≤ 2w² · 3^{m/3}` (cubed form), given [KP89]. Theorem 1 does not use it (see
`card_quotient_le_two_pow`). -/
theorem card_quotient_cube_le_of_field (hKP : KovacsPraeger) {U : Type*} [Group U] [Finite U]
    {m w : ℕ} (σ : U →* Equiv.Perm (Fin m)) (V : Subgroup U) [V.Normal]
    (hV : ∀ a b : U ⧸ V, a * b = b * a) {F : Type*} [Field F] [CharZero F]
    [FiniteDimensional ℚ F] (hF : Module.finrank ℚ F ≤ w) (ρ : σ.ker →* Fˣ)
    (hρ : Function.Injective ρ) :
    Nat.card (U ⧸ V) ^ 3 ≤ (2 * w ^ 2) ^ 3 * 3 ^ m :=
  (card_quotient_cube_le hKP σ V hV).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_ker_le_two_mul_sq σ hF ρ hρ) 3))

end ShortestVectorLIP
