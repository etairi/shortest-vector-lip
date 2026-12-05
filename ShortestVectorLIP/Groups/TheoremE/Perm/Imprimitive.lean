import ShortestVectorLIP.Groups.TheoremE.Perm.Intransitive

/-!
# Theorem E, (B): the transitive imprimitive case (M10, work package C)

This file proves `permImprimitiveCase_holds : PermImprimitiveCase`, the transitive imprimitive
case of (B) in `docs/notes/M10-study.md`, §5.2: "transitive imprimitive (`b` blocks of size
`a`): kernel `K`, `|H| ≤ |H/K| ∏|K^{Bᵢ}|`".

A transitive `H ≤ Sym(X)` that is not primitive has a block `B` that is neither a subsingleton
nor all of `X` (Mathlib's `MulAction.IsPreprimitive`). Its translates form `b` blocks of size
`a = |B|`, with `a * b = t` (`MulAction.IsBlock.ncard_block_mul_ncard_orbit_eq`), `a ≥ 2` and
`b ≥ 2`. The action of `H` on the translates (`MulAction.toPermHom H (orbit H B)`) has a quotient
of `H` as image, bounded by (B) in degree `b < t`; its kernel `K` is normal in `H`, fixes every
block, and embeds into the product of the groups it induces on the `b` blocks, each bounded by (B)
in degree `a < t` (`card_le_prod_of_permBound` of `Groups/TheoremE/Perm/Intransitive.lean`).

## Main result

* `permImprimitiveCase_holds`: the interface `PermImprimitiveCase`.
-/

namespace ShortestVectorLIP.TheoremE

open MulAction Pointwise

/-- **(B), transitive imprimitive case** (`docs/notes/M10-study.md`, §5.2). A transitive
`H ≤ Sym(X)` in the class that is not primitive permutes `b ≥ 2` blocks of size `a ≥ 2`,
`a * b = t`. The image of `H` in `Sym(blocks)` has at most `c b` elements, and the kernel `K` of
this action embeds into the product of the groups it induces on the blocks, so
`|K| ≤ c a ^ b`; hence `|H| ≤ c b * c a ^ b`. -/
theorem permImprimitiveCase_holds : PermImprimitiveCase := by
  intro P hP t c ht hB X _ hX H hH htr hnpr
  classical
  have := htr
  -- a nontrivial block
  obtain ⟨B, hBb, hBnt⟩ : ∃ B : Set X, IsBlock H B ∧ ¬ IsTrivialBlock B := by
    by_contra h
    push Not at h
    exact hnpr { toIsPretransitive := htr, isTrivialBlock_of_isBlock := fun hB' => h _ hB' }
  have hBnontriv : B.Nontrivial := by
    by_contra h
    exact hBnt (Or.inl (Set.not_nontrivial_iff.mp h))
  have hBne : B ≠ Set.univ := fun h => hBnt (Or.inr h)
  have hBnonempty : B.Nonempty := hBnontriv.nonempty
  -- the numbers `a` and `b`
  have hab : B.ncard * (orbit H B).ncard = t := by
    rw [← hX]
    exact hBb.ncard_block_mul_ncard_orbit_eq hBnonempty
  have ha2 : 2 ≤ B.ncard := Set.one_lt_ncard_iff_nontrivial.mpr hBnontriv
  have hb2 : 2 ≤ (orbit H B).ncard := by
    by_contra hb2
    rcases Nat.lt_or_ge (orbit H B).ncard 1 with h0 | h1
    · have h0' : (orbit H B).ncard = 0 := by omega
      rw [h0', mul_zero] at hab
      omega
    · have h1' : (orbit H B).ncard = 1 := by omega
      rw [h1', mul_one] at hab
      apply hBne
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ B) ?_
      rw [Set.ncard_univ, hX, hab]
  have hat : B.ncard < t := by
    have := Nat.mul_le_mul_left B.ncard hb2
    omega
  have hbt : (orbit H B).ncard < t := by
    have := Nat.mul_le_mul_right (orbit H B).ncard ha2
    omega
  -- the action on the blocks
  let ρB : H →* Equiv.Perm (orbit H B) := MulAction.toPermHom H (orbit H B)
  have hcard : Nat.card H = Nat.card ρB.range * Nat.card ρB.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ρB.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ρB).toEquiv]
  have hblocks : Nat.card ρB.range ≤ c (orbit H B).ncard :=
    card_range_le_of_permBound hP hH (hB _ hbt) (Nat.card_coe_set_eq _) ρB
  -- the kernel
  have hK : CompositionFactorsSatisfy ρB.ker P := hH.normal hP ρB.ker
  let ρK : ρB.ker →* Equiv.Perm X := H.subtype.comp ρB.ker.subtype
  have hρK : Function.Injective ρK := H.subtype_injective.comp ρB.ker.subtype_injective
  have hSinv : ∀ (D : orbit H B) (k : ρB.ker) (x : X), x ∈ (D : Set X) →
      ρK k x ∈ (D : Set X) := by
    intro D k x hx
    have hk : ρB k = 1 := MonoidHom.mem_ker.mp k.2
    have hD : (k : H) • D = D := by
      have := congrArg (fun f : Equiv.Perm (orbit H B) => f D) hk
      exact this
    have hD' : (k : H) • (D : Set X) = D := congrArg Subtype.val hD
    rw [← hD']
    exact Set.smul_mem_smul_set hx
  obtain ⟨x₀, hx₀⟩ := hBnonempty
  have hcover : ∀ x : X, ∃ D : orbit H B, x ∈ (D : Set X) := by
    intro x
    obtain ⟨g, hg⟩ := exists_smul_eq H x₀ x
    refine ⟨⟨g • B, mem_orbit B g⟩, ?_⟩
    rw [← hg]
    exact Set.smul_mem_smul_set hx₀
  have hDcard : ∀ D : orbit H B, Nat.card (D : Set X) = B.ncard := by
    rintro ⟨_, g, rfl⟩
    exact Set.ncard_smul_set g B
  let : Fintype (orbit H B) := Fintype.ofFinite _
  have hKcard : Nat.card ρB.ker ≤ c B.ncard ^ (orbit H B).ncard := by
    have key := card_le_prod_of_permBound hP hK c ρK hρK (fun D : orbit H B => (D : Set X))
      hSinv hcover fun D => by
        rw [hDcard D]
        exact hB _ hat
    calc Nat.card ρB.ker ≤ ∏ D : orbit H B, c (Nat.card (D : Set X)) := key
      _ = ∏ _D : orbit H B, c B.ncard := Finset.prod_congr rfl fun D _ => by rw [hDcard D]
      _ = c B.ncard ^ (orbit H B).ncard := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
          Nat.card_coe_set_eq]
  refine ⟨B.ncard, (orbit H B).ncard, ha2, hb2, hab, ?_⟩
  rw [hcard]
  exact Nat.mul_le_mul hblocks hKcard

end ShortestVectorLIP.TheoremE
