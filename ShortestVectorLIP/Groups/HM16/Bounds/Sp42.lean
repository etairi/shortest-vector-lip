import ShortestVectorLIP.Groups.HM16.Bounds.PalfyWolf

/-!
# [HM16] for solvable groups: the bound `72` in `Sp(4, 2)` (M5, workstream WS2)

The field `sp42` of `SmallSpBounds` ([Ser96, §2]: "solvable subgroups of `Sp(4, 2) ≅ S₆` have
order at most `72`"), in the completely reducible form of the interface. The proof does not use
the symplectic form: every solvable completely reducible subgroup `G ≤ GL(4, 2)` has
`|G| ≤ 72` (`card_le_seventytwo_of_finrank_four`), given Pálfy–Wolf and WS1's structure:

* `G` reducible: `24⁸ |G|¹² ≤ 2¹⁰⁸` (`pw_reducible_strong`), so `|G| ≤ 61`;
* `G` irreducible and imprimitive: the `k` blocks have equal dimension `d` (the block action is
  transitive), `kd = 4`, so `G ≤ GL(2, 2) ≀ S₂` (order `72`) or `G ≤ GL(1, 2) ≀ S₄` (order `24`);
* `G` primitive: in a maximal solvable primitive overgroup, `ae = 4` and every prime divisor
  of `e` divides `2^a - 1` ([Ser96, Lemma 2.2(f)]), so `e = 1` and `|G| ≤ 4 (2⁴ - 1) = 60`
  (`|ΓL(1, 16)|`).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (§2, Lemma 2.2, proof of Lemma 2.11).
-/

namespace ShortestVectorLIP.HM16

open MulAction

/-- Over `𝔽₂`, `|GL(d, 2)|` is at most the number of injections of a basis into the nonzero
vectors, `(2^d - 1)(2^d - 2) ⋯`. -/
theorem card_linearEquiv_le_zmod_two {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] {d : ℕ} (hd : Module.finrank (ZMod 2) U = d) :
    Nat.card (U ≃ₗ[ZMod 2] U) ≤ (2 ^ d - 1).descFactorial d := by
  classical
  have : Finite U := Module.finite_of_finite (ZMod 2)
  let _ : Fintype U := Fintype.ofFinite U
  let b := Module.finBasisOfFinrankEq (ZMod 2) U hd
  let φ : (U ≃ₗ[ZMod 2] U) → (Fin d ↪ {x : U // x ≠ 0}) := fun g =>
    ⟨fun i => ⟨g (b i), fun h => b.ne_zero i (g.injective (h.trans (map_zero g).symm))⟩,
      fun i j h => b.injective (g.injective (congrArg Subtype.val h))⟩
  have hφ : Function.Injective φ := fun g h hgh =>
    b.ext' fun i => congrArg Subtype.val (DFunLike.congr_fun hgh i)
  have hcard : Fintype.card {x : U // x ≠ 0} = 2 ^ d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
      natCard_eq_pow_finrank_zmod_ws2 (q := 2), hd]
  refine (Nat.card_le_card_of_injective φ hφ).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, hcard, Fintype.card_fin]

/-- The order bound of a maximal solvable primitive group with `e = 1`: `|H| ≤ a (p^a - 1)`
(`H ≤ ΓL(1, p^a)`). -/
theorem SeressData.card_le_of_e_eq_one {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] [Nontrivial V]
    {H : Subgroup (V ≃ₗ[ZMod p] V)} (D : SeressData p H) (hC : D.CardCBound) (he : D.e = 1) :
    Nat.card H ≤ D.a * (p ^ D.a - 1) := by
  have hpos : 0 < Module.finrank (ZMod p) V := Module.finrank_pos
  have hfr := D.finrank_eq
  have ha0 : 0 < D.a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hfr; omega
  have hHC : Nat.card H ≤ D.a * Nat.card D.C :=
    Nat.le_of_dvd (Nat.mul_pos ha0 Nat.card_pos) D.index_dvd
  have hCB := hC (fun _ => 0) (by
    intro q hq
    rw [he, Nat.primeFactors_one] at hq
    exact absurd hq (Finset.notMem_empty q))
  rw [he, Nat.primeFactors_one, Finset.prod_empty, one_mul] at hCB
  calc Nat.card H ≤ D.a * Nat.card D.C := hHC
    _ ≤ D.a * Nat.card D.B := Nat.mul_le_mul_left _ hCB
    _ = D.a * Nat.card D.A := by rw [D.card_B, he, one_pow, one_mul]
    _ ≤ D.a * (p ^ D.a - 1) := Nat.mul_le_mul_left _ D.card_A_le

section GL42

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- The blocks of a system of imprimitivity of an irreducible group have equal dimension. -/
theorem IsImprimitivitySystem.finrank_eq_ws2 {F : Type*} [Field F] {U : Type*}
    [AddCommGroup U] [Module F U] {G : Subgroup (U ≃ₗ[F] U)} {k : ℕ}
    {W : Fin k → Submodule F U} (hW : IsImprimitivitySystem G W) (hG : IsIrreducibleLin G)
    (i j : Fin k) : Module.finrank F (W i) = Module.finrank F (W j) := by
  have hB := hW.isBlockFamily
  have := hB.isPretransitive_range hG
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := exists_smul_eq hB.blockPerm.range i j
  have hmap := hB.map_eq_blockPerm g i
  have hgj : hB.blockPerm g i = j := hg
  rw [hgj] at hmap
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- **Solvable completely reducible subgroups of `GL(4, 2)` have order at most `72`.** -/
theorem card_le_seventytwo_of_finrank_four (hS : MaxPrimitiveStructure) (hPW : PalfyWolf)
    (hdim : Module.finrank (ZMod 2) V = 4) (G : Subgroup (V ≃ₗ[ZMod 2] V))
    (hsolv : Group.IsSolvable G) (hcr : IsCompletelyReducibleLin G) : Nat.card G ≤ 72 := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have hfin : Finite V := Module.finite_of_finite (ZMod 2)
  have hV : Nat.card V = 16 := by rw [natCard_eq_pow_finrank_zmod_ws2 (q := 2), hdim]; rfl
  by_cases hirr : IsIrreducibleLin G
  swap
  · -- reducible: `24⁸ |G|¹² ≤ 2¹⁰⁸`
    have h := pw_reducible_strong (hPW.pwBelow _) G hsolv hcr hirr
    rw [hV] at h
    by_contra hlt
    push Not at hlt
    have : 24 ^ 8 * 73 ^ 12 ≤ 24 ^ 8 * Nat.card G ^ 12 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt 12)
    have := this.trans h
    norm_num at this
  by_cases hprim : IsPrimitiveLin G
  · -- primitive: `e = 1`, `|G| ≤ |ΓL(1, 16)| = 60`
    obtain ⟨H, hGH, hH⟩ := exists_isMaxSolvablePrimitive_le G hsolv hprim
    obtain ⟨D, hC, -⟩ := hS 2 V H hH
    have hfr := D.finrank_eq
    rw [hdim] at hfr
    have he : D.e = 1 := by
      by_contra hne
      have he4 : D.e ∣ 4 := Dvd.intro_left _ hfr.symm
      have he2 : 2 ∣ D.e := by
        have hle : D.e ≤ 4 := Nat.le_of_dvd (by norm_num) he4
        interval_cases h : D.e <;> omega
      have hd := D.prime_dvd 2 Nat.prime_two he2
      have ha0 : 0 < D.a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hfr; omega
      have h2 : 2 ∣ 2 ^ D.a := dvd_pow_self 2 ha0.ne'
      have h1 : 1 ≤ 2 ^ D.a := Nat.one_le_two_pow
      generalize 2 ^ D.a = x at hd h2 h1
      omega
    have ha : D.a = 4 := by rw [he, mul_one] at hfr; exact hfr.symm
    have := D.card_le_of_e_eq_one hC he
    rw [ha] at this
    calc Nat.card G ≤ Nat.card H := Subgroup.card_le_of_le hGH
      _ ≤ 4 * (2 ^ 4 - 1) := this
      _ ≤ 72 := by norm_num
  -- imprimitive
  have hex : ∃ k, ∃ W : Fin k → Submodule (ZMod 2) V, IsImprimitivitySystem G W := by
    by_contra h
    push Not at h
    exact hprim ⟨hirr, fun k W => h k W⟩
  obtain ⟨k, W, hW⟩ := hex
  have hB : IsBlockFamily G W := hW.isBlockFamily
  have hk2 : 2 ≤ k := hW.two_le
  set d := Module.finrank (ZMod 2) (W ⟨0, by omega⟩) with hd
  have hdi : ∀ i, Module.finrank (ZMod 2) (W i) = d := fun i => hW.finrank_eq_ws2 hirr i _
  have hkd : k * d = 4 := by
    have h := hB.card_eq_prod
    simp_rw [natCard_eq_pow_finrank_zmod_ws2 (q := 2), hdi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, hdim] at h
    have h' := Nat.pow_right_injective (le_refl 2) h
    linarith [mul_comm d k]
  have hHi : ∀ i, Nat.card (IsBlockFamily.blockGroup G W i) ≤ (2 ^ d - 1).descFactorial d :=
    fun i => (Subgroup.card_le_card_group _).trans (card_linearEquiv_le_zmod_two (hdi i))
  have hR : Nat.card hB.blockPerm.range ≤ k.factorial := by
    have := Subgroup.card_le_card_group hB.blockPerm.range
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hG := hB.card_le
  have hprod : ∏ i, Nat.card (IsBlockFamily.blockGroup G W i) ≤
      ((2 ^ d - 1).descFactorial d) ^ k := by
    have := Finset.prod_le_pow_card Finset.univ
      (fun i => Nat.card (IsBlockFamily.blockGroup G W i)) _ (fun i _ => hHi i)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hbound := hG.trans (Nat.mul_le_mul hprod hR)
  have hk4 : k ≤ 4 := by
    have : 1 ≤ d := by
      by_contra h0
      have : d = 0 := by omega
      rw [this, mul_zero] at hkd
      omega
    nlinarith
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with hk | hk | hk
  · have hd2 : d = 2 := by rw [hk] at hkd; omega
    rw [hk, hd2] at hbound
    exact hbound.trans (by decide)
  · rw [hk] at hkd; omega
  · have hd1 : d = 1 := by rw [hk] at hkd; omega
    rw [hk, hd1] at hbound
    exact hbound.trans (by decide)

end GL42

/-- **`sp42` of `SmallSpBounds`**: solvable completely reducible subgroups of `Sp(4, 2)` have
order at most `72` (from `card_le_seventytwo_of_finrank_four`; the form is not used). -/
theorem solvableSpBound_four_two_of (hS : MaxPrimitiveStructure) (hPW : PalfyWolf) :
    SolvableSpBound 2 4 72 := by
  intro _ W _ _ _ hdim _ _ _ G _ hsolv hcr
  exact card_le_seventytwo_of_finrank_four hS hPW hdim G hsolv hcr

end ShortestVectorLIP.HM16
