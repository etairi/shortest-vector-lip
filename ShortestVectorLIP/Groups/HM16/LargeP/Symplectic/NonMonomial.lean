import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.NonMonomialBase

/-!
# [HP16, §5.2]: the case `r = 2`, `q ≡ 3 mod 4` (M5, WS5)

`SympCaseTwoNonsquare` (`Assembly.lean`) holds (`sympCaseTwoNonsquare_holds`): over a finite
field of characteristic at least `5` in which `-1` is not a square, every group normalizing a
group `N` of symplectic type with `r = 2`, irreducible on `V`, has a base of size two.

Proof: take `S₀ ≤ N` of maximal order with `S₀ ∩ Z = 1`.

* If `S₀ Z` is self-centralizing in `N`, `N` is monomial ([HP16, Theorem 5.4]) and
  `sympTwo_base_of_selfCentralizing` applies (`monoBaseTwo_nonsquare`).
* Otherwise `N = S Z D₁ ⟨i, j⟩` with a quaternion pair `i, j` (`exists_nmData`), `V` has the basis
  `ψ(a) w`, `ψ(a) (i w)` (`nm_basis`), and `w`, `nmY ψ i w` is a base (`nm_base_eq_one`).

This replaces [HP16, Theorems 5.13, 5.14] (the source omits the proof of 5.13; see
`docs/notes/M5-WS5-review.md`, §B.5, and `docs/notes/M5-WS5d-handoff.md`). It does not use
`MonoBaseTwoTwo`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open Module

/-- **[HP16, §5.2] for `q ≡ 3 mod 4`**: the case `r = 2`, `-1` a non-square, of the symplectic
case of [HM16, §8]. -/
theorem sympCaseTwoNonsquare_holds : SympCaseTwoNonsquare := by
  intro F _ _ hp hsq V _ _ _ G N hnorm hirr hset _
  classical
  have : Nontrivial V := hirr.1
  obtain ⟨S₀, ⟨hS₀N, hS₀Z⟩, hmax⟩ := symp_exists_card_max
    (fun T => T ≤ N ∧ T ⊓ scalarSubgroup F V = ⊥) ⟨bot_le, bot_inf_eq _⟩
  by_cases hM : ∀ x ∈ N, (∀ s ∈ S₀, s * x = x * s) →
      ∃ s ∈ S₀, ∃ z ∈ scalarSubgroup F V, x = s * z
  · exact sympTwo_base_of_selfCentralizing hp hsq hnorm hirr hset hS₀N hS₀Z hM
  · push Not at hM
    obtain ⟨x₀, hx₀, hx₀S, hx₀A⟩ := hM
    obtain ⟨D₁, S, i, j, w, hd⟩ := exists_nmData hp hsq hset hS₀N hS₀Z
      (fun T hT hTZ => hmax T ⟨hT, hTZ⟩) hx₀ hx₀S
      (fun ⟨s, hs, z, hz, he⟩ => hx₀A s hs z hz he)
    obtain ⟨m, ψ, hψS, hψadd, hψinj, hψsurj⟩ := nm_exists_psi hd.S_comm hd.S_sq
    obtain ⟨hli, hsp⟩ := nm_basis hp hsq hset hirr hd hψS hψadd hψinj hψsurj
    let b := Basis.mk hli hsp.ge
    have hb : ∀ p, b p = nmVec ψ i w p := fun p => Basis.mk_apply _ _ _
    have h : NMBasisData N D₁ S i j w m ψ b := ⟨hset, hd, hψS, hψadd, hψinj, hb⟩
    refine ⟨![w, nmY ψ i w], fun g hg hfix => ?_⟩
    have hgw : g w = w := by simpa using hfix 0
    have hgy : g (nmY ψ i w) = nmY ψ i w := by simpa using hfix 1
    exact nm_base_eq_one hp hsq h hψsurj (hnorm g hg) hgw hgy

/-- [HM16, §8] for solvable groups, `q ≥ 5`, from the remaining monomial input
`MonoBaseTwoTwo` alone. -/
theorem symplecticBaseTwo_of_monoBaseTwoTwo (h2 : MonoBaseTwoTwo) : SymplecticBaseTwo :=
  symplecticBaseTwo_of h2 sympCaseTwoNonsquare_holds

end ShortestVectorLIP.HM16
