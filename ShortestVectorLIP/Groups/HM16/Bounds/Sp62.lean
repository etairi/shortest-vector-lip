import ShortestVectorLIP.Groups.HM16.Bounds.SpTools
import ShortestVectorLIP.Groups.HM16.Bounds.N62Count
import ShortestVectorLIP.Groups.HM16.Seress.Cert62

/-!
# [HM16] for solvable groups: solvable subgroups of `Sp(6, 2)` (M5, workstream WS2)

[Ser96, Lemma 2.11(a)] in the form used for `Sp82Dichotomy`: a solvable completely reducible
group `T` of isometries of a nondegenerate alternating form on `𝔽₂⁶` has `|T| ≤ 1296`, and
`|T| ≤ 864` or `PrimeCounts T 136 99` (`sp62Out_of`). Seress: "`|G| ≤ 1296`. Moreover, if
`|G| > 432`, then `G` is isomorphic to a subgroup of `S₃ ≀ S₃` or to a subgroup of
`(3^{1+2} SL(2,3)) C₂`"; here the two exceptional groups enter through their element counts
(`136, 99` for `S₃ ≀ S₃`, `118, 99` for `N(3^{1+2})`).

Cases (the threshold `864 = 5184 / 6` is what [Ser96, Lemma 2.11(b)] needs):

* a totally isotropic invariant `I ≠ 0`: restriction to an invariant complement (dimension
  `≤ 5`) is injective, and Pálfy–Wolf gives `≤ 844`;
* otherwise every invariant subspace is nonsingular, so has even dimension; reducible: `2 + 4`,
  `|T| ≤ 6 · 72`;
* primitive: `e = 1` gives `≤ 6 · 63`; `e = 3`, `a = 2`: `T` is conjugate into `N(gl62E)`
  (m5-ws3, `SeressData.exists_conj_gl62`), and `Bounds/N62Count` gives the counts;
* imprimitive with `6` blocks: `≤ 6! = 720`; `3` blocks of dimension `2`: `≤ 6³ · 3!` and
  `PrimeCounts T 136 99` (`Bounds/BlockCount`); `2` blocks of dimension `3`: both totally
  isotropic (`3`-dimensional forms are degenerate), `≤ 2 · 210`.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.11(a)).
-/

namespace ShortestVectorLIP.HM16

open Module

/-- The conclusion of [Ser96, Lemma 2.11(a)] in counting form. -/
def Sp62Out (T : Type*) [Group T] : Prop :=
  Nat.card T ≤ 1296 ∧ (Nat.card T ≤ 864 ∨ PrimeCounts T 136 99)

/-- The blocks of an irreducible group have a common dimension `d` with `k d = dim V`. -/
theorem IsImprimitivitySystem.exists_finrank_ws2b {V : Type} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {G : Subgroup (V ≃ₗ[ZMod 2] V)} {k : ℕ}
    {W : Fin k → Submodule (ZMod 2) V} (hW : IsImprimitivitySystem G W)
    (hirr : IsIrreducibleLin G) :
    ∃ d, (∀ i, finrank (ZMod 2) (W i) = d) ∧ k * d = finrank (ZMod 2) V := by
  have hk2 := hW.two_le
  refine ⟨finrank (ZMod 2) (W ⟨0, by omega⟩), fun i => hW.finrank_eq_ws2 hirr i _, ?_⟩
  have h := hW.isBlockFamily.card_eq_prod
  have hdi : ∀ i, finrank (ZMod 2) (W i) = finrank (ZMod 2) (W ⟨0, by omega⟩) :=
    fun i => hW.finrank_eq_ws2 hirr i _
  simp_rw [natCard_eq_pow_finrank_zmod_ws2 (q := 2), hdi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul] at h
  have h' := Nat.pow_right_injective (le_refl 2) h
  linarith [mul_comm k (finrank (ZMod 2) (W ⟨0, by omega⟩))]

/-- `|GL(2, 2)| ≤ 6`. -/
theorem card_le_six_of_finrank_two {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] (hd : finrank (ZMod 2) U = 2)
    (G : Subgroup (U ≃ₗ[ZMod 2] U)) : Nat.card G ≤ 6 :=
  (Subgroup.card_le_card_group _).trans ((card_linearEquiv_le_zmod hd).trans (by decide))

/-- **[Ser96, Lemma 2.11(a)]**, counting form. -/
theorem sp62Out_of (hS : MaxPrimitiveStructure) (hPW : PalfyWolf) {X : Type} [AddCommGroup X]
    [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X] (hdim : finrank (ZMod 2) X = 6)
    (ω : LinearMap.BilinForm (ZMod 2) X) (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (T : Subgroup (X ≃ₗ[ZMod 2] X)) (hiso : ∀ g ∈ T, ∀ x y, ω (g x) (g y) = ω x y)
    (hsolv : Group.IsSolvable T) (hcr : IsCompletelyReducibleLin T) : Sp62Out T := by
  classical
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have hfin : Finite X := Module.finite_of_finite (ZMod 2)
  -- a totally isotropic invariant subspace
  by_cases hA : ∃ I : Submodule (ZMod 2) X, IsInvariantLin T I ∧ I ≠ ⊥ ∧
      ∀ x ∈ I, ∀ y ∈ I, ω x y = 0
  · obtain ⟨I, hI, hIb, hIiso⟩ := hA
    obtain ⟨I', hI', hI'b, -, hsum, hinj⟩ := exists_isotropic_compl hnd hiso hcr hI hIiso hIb
    have : Nontrivial I' := Submodule.nontrivial_iff_ne_bot.mpr hI'b
    have hIpos : 0 < finrank (ZMod 2) I :=
      Nat.pos_of_ne_zero fun h => hIb (Submodule.finrank_eq_zero.mp h)
    have hb := (card_le_of_pw_zmod_two hPW (restrictGroup T I' hI')
      (isSolvable_restrictGroup hI') (hcr.restrict hI')).1 (by omega)
    have hle : Nat.card T ≤ Nat.card (restrictGroup T I' hI') :=
      Nat.card_le_card_of_injective (restrictHom T I' hI').rangeRestrict
        fun a b h => hinj (congrArg Subtype.val h)
    exact ⟨by omega, Or.inl (by omega)⟩
  push Not at hA
  have hns : ∀ U, IsInvariantLin T U → radSub ω U = ⊥ := fun U hU => by
    by_contra h
    obtain ⟨x, hx, y, hy, hxy⟩ := hA _ (isInvariantLin_radSub hiso hU) h
    exact hxy (radSub_isotropic U x hx y hy)
  have hodd : ∀ U, IsInvariantLin T U → finrank (ZMod 2) U ≠ 1 ∧ finrank (ZMod 2) U ≠ 3 :=
    fun U hU => ⟨fun h1 => by
      have h := radSub_eq_self_of_finrank_one halt h1
      rw [hns U hU] at h
      rw [← h, finrank_bot] at h1
      exact absurd h1 (by norm_num),
    fun h3 => radSub_ne_bot_of_finrank_three halt h3 (hns U hU)⟩
  by_cases hirr : IsIrreducibleLin T
  swap
  · -- reducible: `2 + 4`
    obtain ⟨U, hU, hUb, hUt⟩ := exists_proper_invariant_ws2b hirr
    obtain ⟨U', hU', hc⟩ := hcr U hU
    have hsum := Submodule.finrank_add_eq_of_isCompl hc
    rw [hdim] at hsum
    have hU'b : U' ≠ ⊥ := fun h => hUt (by rw [h] at hc; exact eq_top_of_isCompl_bot hc)
    have hp : 0 < finrank (ZMod 2) U :=
      Nat.pos_of_ne_zero fun h => hUb (Submodule.finrank_eq_zero.mp h)
    have hp' : 0 < finrank (ZMod 2) U' :=
      Nat.pos_of_ne_zero fun h => hU'b (Submodule.finrank_eq_zero.mp h)
    have hcard : Nat.card T ≤ Nat.card (restrictGroup T U hU) *
        Nat.card (restrictGroup T U' hU') := by
      rw [← Nat.card_prod]
      exact Nat.card_le_card_of_injective _ (restrictPairHom_injective hU hU' hc.sup_eq_top)
    have h1 := hodd U hU
    have h2 := hodd U' hU'
    have hb : Nat.card T ≤ 432 := by
      rcases (by omega : (finrank (ZMod 2) U = 2 ∧ finrank (ZMod 2) U' = 4) ∨
          (finrank (ZMod 2) U = 4 ∧ finrank (ZMod 2) U' = 2)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine hcard.trans ((Nat.mul_le_mul (card_le_six_of_finrank_two ha _)
          (card_le_seventytwo_of_finrank_four hS hPW hb _ (isSolvable_restrictGroup hU')
            (hcr.restrict hU'))).trans (by norm_num))
      · refine hcard.trans ((Nat.mul_le_mul
          (card_le_seventytwo_of_finrank_four hS hPW ha _ (isSolvable_restrictGroup hU)
            (hcr.restrict hU)) (card_le_six_of_finrank_two hb _)).trans (by norm_num))
    exact ⟨by omega, Or.inl (by omega)⟩
  by_cases hprim : IsPrimitiveLin T
  · -- primitive: `e = 1` or `(p^a, e) = (4, 3)`
    obtain ⟨H, hTH, hH⟩ := exists_isMaxSolvablePrimitive_le T hsolv hprim
    obtain ⟨D, hC, -⟩ := hS 2 X H hH
    have hfr := D.finrank_eq
    rw [hdim] at hfr
    have hTH' : Nat.card T ≤ Nat.card H := Subgroup.card_le_of_le hTH
    have he6 : D.e ∣ 6 := Dvd.intro_left _ hfr.symm
    have hle : D.e ≤ 6 := Nat.le_of_dvd (by norm_num) he6
    interval_cases he : D.e
    · omega
    · have ha : D.a = 6 := by omega
      have := D.card_le_of_e_eq_one hC he
      rw [ha] at this
      have : Nat.card T ≤ 378 := hTH'.trans (this.trans (by norm_num))
      exact ⟨by omega, Or.inl (by omega)⟩
    · have ha : D.a = 3 := by omega
      have := D.prime_dvd 2 Nat.prime_two (by omega)
      rw [ha] at this
      norm_num at this
    · -- `(p^a, e) = (4, 3)`: `T` is conjugate into `N(gl62E)`
      have ha : D.a = 2 := by omega
      obtain ⟨e, hmap, hN⟩ := D.exists_conj_gl62 ha he
      obtain ⟨hPC, hcardN⟩ := primeCounts_n62 hN
      let φ : T →* n62N :=
        { toFun := fun t => ⟨conjEquiv e.symm (t : X ≃ₗ[ZMod 2] X),
            hmap (Subgroup.mem_map_of_mem _ (hTH t.2))⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
      have hφ : Function.Injective φ := fun a b h =>
        Subtype.ext ((conjEquiv e.symm).injective (congrArg Subtype.val h))
      refine ⟨(Nat.card_le_card_of_injective φ hφ).trans hcardN.le, Or.inr ?_⟩
      exact (hPC.of_injective φ hφ).mono (by norm_num) le_rfl
    · omega
    · omega
    · have ha : D.a = 1 := by omega
      have := D.prime_dvd 2 Nat.prime_two (by omega)
      rw [ha] at this
      norm_num at this
  -- imprimitive
  obtain ⟨k, W, hW⟩ := exists_imprimitivitySystem_ws2 hirr hprim
  have hB : IsBlockFamily T W := hW.isBlockFamily
  have hk2 : 2 ≤ k := hW.two_le
  obtain ⟨d, hd, hkd⟩ := hW.exists_finrank_ws2b hirr
  rw [hdim] at hkd
  obtain ⟨d', hkd', hbound⟩ := card_le_of_imprimitive_zmod hirr hW
  rw [hdim] at hkd'
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hkd; omega
  have hk6 : k ≤ 6 := by nlinarith
  have hdd : d' = d := by
    have : 0 < k := by omega
    exact Nat.eq_of_mul_eq_mul_left this (hkd'.trans hkd.symm)
  subst hdd
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with hk | hk | hk | hk | hk
  · -- two blocks of dimension `3`: totally isotropic
    subst hk
    have hd3 : d' = 3 := by omega
    have hiso2 := two_blocks_isotropic_or_nonsingular hiso hirr hB
    rcases hiso2 with hI | hN
    · have := card_le_two_mul_blockGroup_of_isotropic hnd hiso hB 0 1 (by decide) (hI 1)
      have hG0 : Nat.card (IsBlockFamily.blockGroup T W 0) ≤ 210 :=
        (Subgroup.card_le_card_group _).trans
          ((card_linearEquiv_le_zmod ((hd 0).trans hd3)).trans (by decide))
      exact ⟨by omega, Or.inl (by omega)⟩
    · exact absurd (hN 0) (radSub_ne_bot_of_finrank_three halt ((hd 0).trans hd3))
  · -- three blocks of dimension `2`: `S₃ ≀ S₃`
    subst hk
    have hd2 : d' = 2 := by omega
    rw [hd2] at hbound
    refine ⟨hbound.trans (by decide), Or.inr ?_⟩
    exact (hB.isBlockCover2 fun i => (hd i).trans hd2).primeCounts_three
  · rw [hk] at hkd; omega
  · rw [hk] at hkd; omega
  · -- six blocks of dimension `1`
    have hd1' : d' = 1 := by rw [hk] at hkd; omega
    rw [hk, hd1'] at hbound
    have : Nat.card T ≤ 720 := hbound.trans (by decide)
    exact ⟨by omega, Or.inl (by omega)⟩

end ShortestVectorLIP.HM16
