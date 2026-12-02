import ShortestVectorLIP.Groups.Halving

/-!
# [Rob24, Corollary 1.7]: Jordan's theorem in Robinson's form

The paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
cites Robinson's Corollary 1.7 [Rob24] in two places:

* Lemma 10 (*A faithful permutation action of small degree*): an abelian normal subgroup of index
  at most `60^{d-1}` in a finite group of integral `d × d` matrices none of whose composition
  factors is alternating of degree greater than six;
* Lemma 12 (*Indices controlled by the permutation action*), as "Jordan's theorem in Robinson's
  form": an abelian normal subgroup of index at most `max {60^{r-1}, (r+1)!}` in the finite lift to
  `SL_r(ℂ)` of a group of automorphisms of a central simple algebra of degree `r`.

This module states Corollary 1.7 as a hypothesis (`RobinsonCorollary17`, in the style of
`ShortestVectorLIP.Cited.Structural`) and derives both uses from it. So `RobinsonCorollary17`
replaces `RobinsonBound` and [Col07, Theorem A] (`CollinsTheoremA`) among the hypotheses of the
final theorem, and [Col07] is no longer cited.

## Main results

* `RobinsonCorollary17`: [Rob24, Corollary 1.7], weakened (its docstring quotes the source).
* `RobinsonCorollary17.robinsonBound`: the hypothesis `RobinsonBound` of Lemma 10.
* `robinson_uniform_six`, `robinson_uniform`: Jordan's theorem with the uniform bound
  `(2n)^{6n}`, the statement of `collins_uniform`, since `60^{n-1} ≤ (2n)^{6n}`
  (`sixty_pow_pred_le_two_mul_pow`) and `(n + 1)! ≤ (2n)^{6n}` (`factorial_succ_le_two_mul_pow`)
  for `n ≥ 1`.
* `robinson_image_bound`: the image of the lift, as in Lemma 12; the statement of
  `collins_image_bound`.
* `jordanSectionBound_of_uniform`: a uniform bound `(2n)^{Cn}` gives Jordan's theorem in the form
  `JordanSectionBound C` used by Lemmas 12 and 14. The proof is that of
  `exists_abelianSection_index_ker_eq` (`ShortestVectorLIP.Groups.CentralSimpleIndex`) with the
  uniform bound as its hypothesis instead of [Col07];
  `hasAbelianNormalOfIndexLE_matrixAut_of_uniform` and
  `hasAbelianNormalOfIndexLE_algEquiv_of_uniform` are its first two steps.
* `exists_jordanSectionBound_of_robinson`: `∃ C, JordanSectionBound C` from `RobinsonCorollary17`
  alone (with `C = 6`), the replacement for `exists_jordanSectionBound`, which takes
  `CollinsTheoremA` and `CollinsCorollary3`.

## Relation to [Col07]

`CollinsTheoremA` is not derived here. For `71 ≤ n ≤ 150` the bound `60^{n-1}` of Corollary 1.7 is
larger than the bound `(n + 1)!` of [Col07, Theorem A] (`60^{n-1} > (n + 1)!` exactly for
`2 ≤ n ≤ 150`), and Robinson says that Corollary 1.7 refines Collins' theorem "at least for
`n > 150`" (p. 5). Lemma 12 needs only some bound `2^{O(r log(2r))}`, and Corollary 1.7 gives
`(2r)^{6r}` for every `r`.

## References

* [Rob24] G. R. Robinson, *Bounding the order of complex linear groups and permutation groups
  with selected composition factors*, Trans. Amer. Math. Soc. 377 (2024), 2205–2230; full
  version arXiv:2303.06011v7 (statements quoted from it).
* [Col07] M. J. Collins, *On Jordan's theorem for complex linear groups*, J. Group Theory 10
  (2007), 411–423.
-/

universe u v

namespace ShortestVectorLIP

open Matrix

/-! ## The hypothesis -/

/-- **[Rob24, Corollary 1.7]** (Robinson; quoted from the full version arXiv:2303.06011v7, p. 5):

> **Corollary 1.7:** Let `H` be a finite subgroup of `GL(n, ℂ)`. If `H` has any non-Abelian
> alternating composition factor, let `m ≥ 5` be the largest integer such that `Alt_m` is a
> composition factor of `H`. Then either `H` has an Abelian normal subgroup of index at most
> `60^{n−1}`, or else `n + 1 ≥ m > 151`, and `H` has an Abelian normal subgroup `A` with
> `m!/2 ≤ [H : A] ≤ (m!)^{(n−1)/(m−2)} ≤ (n + 1)!`.

The proof (p. 5) covers a group without such a factor, with the first alternative: "If `H` has no
non-Abelian alternating composition factor, then we are done by Theorem 1.2."

**Use in the paper.** Lemma 12 (*Indices controlled by the permutation action*), proof: "The
inverse image of `I` in `SL_r(ℂ)` is finite with kernel of order `r`. Jordan's theorem in
Robinson's form [Rob24, Cor. 1.7] gives this lift an abelian normal subgroup of index at most
`max{60^{r−1}, (r+1)!}`. Its image is an abelian subgroup `I₀ ≤ I` of index `2^{O(r log(2r))}`."
Here both bounds are at most `(2r)^{6r}` (`robinson_uniform_six`); the image is
`robinson_image_bound`, and `exists_jordanSectionBound_of_robinson` is the conclusion of Lemma 12
in the form Lemma 14 uses. Lemma 10, proof: "Robinson's bound gives an abelian normal subgroup
`A ◁ E` with `[E : A] ≤ 60^{d−1}` [Rob24, Thm. 1.2 and Cor. 1.7]", where `E` is a finite group of
integral `d × d` matrices none of whose composition factors is alternating of degree greater than
six. That is the first alternative, `RobinsonCorollary17.robinsonBound` (then
`RobinsonBound.of_int`).

**Weakening.** The degree `m` and the bounds `m!/2 ≤ [H : A] ≤ (m!)^{(n−1)/(m−2)}` are dropped.
The second alternative keeps only that some composition factor of `H` is isomorphic to `Alt_m`
with `m > 151`, i.e. the negation of `CompositionFactorsSatisfy H (NotAlternatingAbove 151)` (a
factor `Hᵢ₊₁/Hᵢ` of a composition series is a simple quotient `X ⧸ Y` with `X` subnormal in `H`),
and the bound `(n + 1)!` for some abelian normal subgroup. Stated for `n ≥ 1`, where `60^{n−1}` is
a natural number (`GL(0, ℂ)` is trivial). -/
def RobinsonCorollary17 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ H : Subgroup (GL (Fin n) ℂ), Finite H →
    HasAbelianNormalOfIndexLE H (60 ^ (n - 1)) ∨
      (¬ CompositionFactorsSatisfy H (NotAlternatingAbove 151) ∧
        HasAbelianNormalOfIndexLE H (n + 1).factorial)

/-! ## Lemma 10: the first alternative -/

/-- **The bound of Lemma 10 from Corollary 1.7.** If no composition factor of `H` is alternating
of degree greater than `151`, the second alternative of Corollary 1.7 is excluded, so `H` has an
abelian normal subgroup of index at most `60^{n-1}` (`RobinsonBound`). -/
theorem RobinsonCorollary17.robinsonBound (h : RobinsonCorollary17) : RobinsonBound := by
  intro n hn H hH hcf
  rcases h n hn H hH with h1 | h2
  · exact h1
  · exact absurd hcf h2.1

/-! ## Lemma 12: Jordan's theorem with a uniform bound -/

/-- `60^{n-1} ≤ 64^n = 2^{6n} ≤ (2n)^{6n}` for `n ≥ 1`. -/
theorem sixty_pow_pred_le_two_mul_pow {n : ℕ} (hn : 0 < n) : 60 ^ (n - 1) ≤ (2 * n) ^ (6 * n) :=
  calc 60 ^ (n - 1) ≤ 64 ^ (n - 1) := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 64 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1)
    _ = 2 ^ (6 * n) := by rw [pow_mul]; norm_num
    _ ≤ (2 * n) ^ (6 * n) := Nat.pow_le_pow_left (by omega) _

/-- `(n + 1)! ≤ (n + 1)^{n+1} ≤ (2n)^{n+1} ≤ (2n)^{6n}` for `n ≥ 1`. -/
theorem factorial_succ_le_two_mul_pow {n : ℕ} (hn : 0 < n) :
    (n + 1).factorial ≤ (2 * n) ^ (6 * n) :=
  calc (n + 1).factorial ≤ (n + 1) ^ (n + 1) := Nat.factorial_le_pow _
    _ ≤ (2 * n) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2 * n) ^ (6 * n) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Jordan's theorem with the uniform bound `(2n)^{6n}`**, from [Rob24, Corollary 1.7]: every
finite subgroup of `GL(n, ℂ)` has an abelian normal subgroup of index at most `(2n)^{6n}`. Both
alternatives fit, since `60^{n-1} ≤ (2n)^{6n}` and `(n + 1)! ≤ (2n)^{6n}` for `n ≥ 1`; `GL(0, ℂ)`
is trivial. -/
theorem robinson_uniform_six (h : RobinsonCorollary17) (n : ℕ) (G : Subgroup (GL (Fin n) ℂ))
    (hG : Finite G) : HasAbelianNormalOfIndexLE G ((2 * n) ^ (6 * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `GL(0, ℂ)` is trivial.
    have : Subsingleton (GL (Fin 0) ℂ) := ⟨fun a b => Units.ext (Matrix.ext fun i _ => i.elim0)⟩
    exact hasAbelianNormalOfIndexLE_of_subsingleton (by norm_num)
  · rcases h n hn G hG with h1 | h2
    · exact h1.mono (sixty_pow_pred_le_two_mul_pow hn)
    · exact h2.2.mono (factorial_succ_le_two_mul_pow hn)

/-- **Jordan's theorem with a uniform single-exponential bound**, from [Rob24, Corollary 1.7]
alone (the statement of `collins_uniform`, which takes [Col07]): there is `C` (`C = 6`,
`robinson_uniform_six`) such that every finite subgroup of `GL(n, ℂ)` has an abelian normal
subgroup of index at most `(2n)^{Cn} = 2^{C n log₂(2n)}`, for every `n`. -/
theorem robinson_uniform (h : RobinsonCorollary17) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n)) :=
  ⟨6, robinson_uniform_six h⟩

/-- **Lemma 12, the Jordan step**, from [Rob24, Corollary 1.7] (the statement of
`collins_image_bound`, which takes [Col07]). There is `C` such that, whenever a finite group `I`
is the image of a finite group `L` with a faithful `r`-dimensional complex representation (the
lift of `I ≤ PGL_r(ℂ)` to `SL_r(ℂ)`), `I` has an abelian normal subgroup of index at most
`(2r)^{Cr}`. -/
theorem robinson_image_bound (h : RobinsonCorollary17) :
    ∃ C : ℕ, ∀ (r : ℕ) {L : Type u} [Group L] [Finite L] (ρ : L →* GL (Fin r) ℂ),
      Function.Injective ρ → ∀ {I : Type v} [Group I] (π : L →* I), Function.Surjective π →
        HasAbelianNormalOfIndexLE I ((2 * r) ^ (C * r)) := by
  obtain ⟨C, hC⟩ := robinson_uniform h
  refine ⟨C, fun r L _ _ ρ hρ I _ π hπ => ?_⟩
  have : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  exact ((hC r ρ.range inferInstance).of_mulEquiv (MonoidHom.ofInjective hρ)).map π hπ

/-! ## Lemma 12 in the form used by Lemma 14 -/

section JordanSection

variable {C : ℕ}

/-- **Jordan's theorem for automorphism groups of `M_r(ℂ)`, from a uniform bound.** If every
finite subgroup of `GL(n, ℂ)` has an abelian normal subgroup of index at most `(2n)^{Cn}`, then
every finite group `I` of `ℂ`-algebra automorphisms of `M_r(ℂ)` (`r ≥ 1`) has one of index at most
`(2r)^{Cr}`: the image of an abelian normal subgroup of the finite lift `slPreimage I ≤ SL_r(ℂ)`.
This is the proof of `hasAbelianNormalOfIndexLE_matrixAut`, with the uniform bound as
hypothesis. -/
theorem hasAbelianNormalOfIndexLE_matrixAut_of_uniform
    (hC : ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n)))
    {r : ℕ} (hr : 0 < r)
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) [Finite I] :
    HasAbelianNormalOfIndexLE I ((2 * r) ^ (C * r)) := by
  have := finite_slPreimage hr I
  exact (hC r (slPreimage I) this).map (slPreimageToAut I) (slPreimageToAut_surjective hr I)

/-- **Jordan's theorem for automorphism groups of central simple algebras, from a uniform
bound.** Under the hypothesis of `hasAbelianNormalOfIndexLE_matrixAut_of_uniform`, let `K` be a
field with an embedding `K ↪ ℂ` and `J` a central simple `K`-algebra of degree `r`. Then every
finite group of `K`-algebra automorphisms of `J` has an abelian normal subgroup of index at most
`(2r)^{Cr}`, since `Aut_K(J)` embeds in `Aut_ℂ(M_r(ℂ))` (`exists_injective_algEquiv_matrix`).
This is the proof of `hasAbelianNormalOfIndexLE_algEquiv`, with the uniform bound as
hypothesis. -/
theorem hasAbelianNormalOfIndexLE_algEquiv_of_uniform
    (hC : ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n)))
    {K : Type u} [Field K] (ι : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
    [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ}
    (hr : Module.finrank K J = r ^ 2) (I : Subgroup (J ≃ₐ[K] J)) [Finite I] :
    HasAbelianNormalOfIndexLE I ((2 * r) ^ (C * r)) := by
  let : Algebra K ℂ := ι.toAlgebra
  obtain ⟨Φ, hΦ⟩ := exists_injective_algEquiv_matrix (L := ℂ) hr
  have : Finite (I.map Φ) := Finite.of_equiv _ (I.equivMapOfInjective Φ hΦ).toEquiv
  exact (hasAbelianNormalOfIndexLE_matrixAut_of_uniform hC (pos_of_finrank_eq_sq hr)
    (I.map Φ)).of_mulEquiv (I.equivMapOfInjective Φ hΦ)

/-- **Jordan's theorem in the form used by Lemma 12, from a uniform bound.** If every finite
subgroup of `GL(n, ℂ)` has an abelian normal subgroup of index at most `(2n)^{Cn}`, then
`JordanSectionBound C` holds. For an action `α` of a finite group `G` on a central simple
`K`-algebra `J` of degree `r` (with `K ↪ ℂ`), let `I₀` be an abelian normal subgroup of
`I = α(G)` of index at most `(2r)^{Cr}` (`hasAbelianNormalOfIndexLE_algEquiv_of_uniform`). Then
`U = α⁻¹(I₀)` and `V = ker α` form an abelian section with `[G : U] = [I : I₀]` and
`[G : ker α] = [G : U] |U/V|`. This is the proof of `exists_abelianSection_index_ker_eq`, with the
uniform bound as hypothesis. -/
theorem jordanSectionBound_of_uniform
    (hC : ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n))) :
    JordanSectionBound.{u} C := by
  intro K _ ι J _ _ _ _ _ r hr G _ _ α
  have : Finite α.range := Finite.of_surjective _ α.rangeRestrict_surjective
  obtain ⟨I₀, _, hI₀c, hI₀k⟩ := hasAbelianNormalOfIndexLE_algEquiv_of_uniform hC ι hr α.range
  let U : Subgroup G := I₀.comap α.rangeRestrict
  have hkerU : α.ker ≤ U := fun g hg => by
    have : α.rangeRestrict g = 1 := Subtype.ext (MonoidHom.mem_ker.1 hg)
    show α.rangeRestrict g ∈ I₀
    rw [this]
    exact I₀.one_mem
  have hUindex : U.index = I₀.index := I₀.index_comap_of_surjective α.rangeRestrict_surjective
  refine ⟨U, α.ker.subgroupOf U, Subgroup.normal_subgroupOf, fun a b => ?_, hUindex ▸ hI₀k, ?_⟩
  · induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf,
      MonoidHom.mem_ker]
    have hab := congrArg Subtype.val
      ((isMulCommutative_iff.1 hI₀c) ⟨α.rangeRestrict a, a.2⟩ ⟨α.rangeRestrict b, b.2⟩)
    have hab' : α a * α b = α b * α a := congrArg Subtype.val hab
    simp only [Subgroup.coe_inv, Subgroup.coe_mul, map_mul, map_inv, hab', inv_mul_cancel]
  · rw [← Subgroup.relIndex_mul_index hkerU, mul_comm]
    rfl

end JordanSection

/-- **Jordan's theorem in the form used by Lemma 12, from [Rob24, Corollary 1.7] alone**: some `C`
satisfies `JordanSectionBound C`. This replaces `exists_jordanSectionBound`, which takes [Col07]
(`CollinsTheoremA` and `CollinsCorollary3`). The proof uses `C = 6` (`robinson_uniform_six`,
`jordanSectionBound_of_uniform`). -/
theorem exists_jordanSectionBound_of_robinson (h : RobinsonCorollary17) :
    ∃ C : ℕ, JordanSectionBound.{u} C :=
  ⟨6, jordanSectionBound_of_uniform (robinson_uniform_six h)⟩

end ShortestVectorLIP
