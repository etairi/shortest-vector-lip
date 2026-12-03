import ShortestVectorLIP.Groups.HM16.Bounds.Sp62

/-!
# [HM16] for solvable groups: `Sp82Dichotomy` (M5, workstream WS2)

[Ser96, Lemma 2.11(b)] in the form of the interface: a solvable completely reducible group `G`
of isometries of a nondegenerate alternating form on `𝔽₂⁸` has `|G| ≤ 5184` or at most `1883`
elements of prime order (`sp82Dichotomy_of`), and with it `smallSpBounds_of (hS) (hPW) :
SmallSpBounds`. Seress: "`|G| ≤ 31104`. Moreover, if `|G| > 5184`, then `G` is isomorphic to a
subgroup of `S₃ ≀ S₄` or to a subgroup of `(3^{1+2} SL(2,3)) C₂ × S₃`", with the counts
`939 + 944` and `471 + 296` of [Ser96, §2, `e = 16`]. Here `|G| ≤ 5184` or
`PrimeCounts G 940 945` (`card_le_or_primeCounts_sp82`).

Cases (my split; same ingredients as Seress):

* a totally isotropic invariant `I ≠ 0` of dimension `≥ 2`: restriction to an invariant
  complement (dimension `≤ 6`) is injective, Pálfy–Wolf gives `≤ 4016`; of dimension `1`
  (a fixed vector `v`): restriction to the nonsingular `6`-dimensional `X = I' ∩ v^⊥` is
  injective, and `Sp(6, 2)` gives `≤ 1296`;
* otherwise every invariant subspace is nonsingular; reducible `4 + 4`: `≤ 72²`; `2 + 6`:
  `≤ 6 · 864`, or `PrimeCounts` `4 · 136, 3 · 99` (`Bounds/Sp62`);
* primitive: `e = 1`, `≤ 8 · 255`;
* imprimitive with `8` blocks: impossible over `𝔽₂`; `4` blocks of dimension `2`: `S₃ ≀ S₄`,
  `PrimeCounts G 940 945`; `2` blocks of dimension `4`: totally isotropic `≤ 2 · 72`;
  nonsingular, with primitive induced groups (`≤ 50` each): `≤ 50² · 2`; with an imprimitive
  induced group: refinement to `4` blocks of dimension `2`, `PrimeCounts G 940 945`.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.11(b), §2).
-/

namespace ShortestVectorLIP.HM16

open Module

section Swap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The two blocks in the other order. -/
theorem IsBlockFamily.swap_ws2b {G : Subgroup (V ≃ₗ[F] V)} {W : Fin 2 → Submodule F V}
    (hB : IsBlockFamily G W) : IsBlockFamily G ![W 1, W 0] where
  ne_bot i := by
    fin_cases i
    · exact hB.ne_bot 1
    · exact hB.ne_bot 0
  indep := by
    rw [iSupIndep_pair (i := 0) (j := 1) (by decide) (fun k => by fin_cases k <;> simp)]
    exact (hB.indep.pairwiseDisjoint (by decide : (1 : Fin 2) ≠ 0))
  sup_eq := by
    refine eq_top_iff.mpr ?_
    rw [← hB.sup_eq]
    refine iSup_le fun l => ?_
    rcases (by omega : (l : ℕ) = 0 ∨ (l : ℕ) = 1) with h | h
    · rw [show l = 0 from Fin.ext h]; exact le_iSup (fun i => ![W 1, W 0] i) 1
    · rw [show l = 1 from Fin.ext h]; exact le_iSup (fun i => ![W 1, W 0] i) 0
  perm g hg i := by
    have key : ∀ l : Fin 2, ∃ j, W l = ![W 1, W 0] j := fun l => by
      rcases (by omega : (l : ℕ) = 0 ∨ (l : ℕ) = 1) with h | h
      · exact ⟨1, by rw [show l = 0 from Fin.ext h]; rfl⟩
      · exact ⟨0, by rw [show l = 1 from Fin.ext h]; rfl⟩
    fin_cases i
    · obtain ⟨j, hj⟩ := hB.perm g hg 1
      obtain ⟨j', hj'⟩ := key j
      exact ⟨j', hj.trans hj'⟩
    · obtain ⟨j, hj⟩ := hB.perm g hg 0
      obtain ⟨j', hj'⟩ := key j
      exact ⟨j', hj.trans hj'⟩

end Swap

section Sp82

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
/-- The group induced on a nonsingular block is a group of isometries of the restricted
form. -/
theorem blockGroup_isometry {ω : LinearMap.BilinForm (ZMod 2) V} {G : Subgroup (V ≃ₗ[ZMod 2] V)}
    (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) {k : ℕ} (W : Fin k → Submodule (ZMod 2) V)
    (i : Fin k) : ∀ g ∈ IsBlockFamily.blockGroup G W i, ∀ x y,
      ω.restrict (W i) (g x) (g y) = ω.restrict (W i) x y := by
  rintro _ ⟨h, rfl⟩ x y
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, restrictHom_apply]
  exact hiso _ h.2.1 x y

/-- **The refinement case**: if the group induced on the block `W₀` of a `2`-block system is
imprimitive, `G` permutes `4` blocks of dimension `2`. -/
theorem primeCounts_of_imprimitive_block {G : Subgroup (V ≃ₗ[ZMod 2] V)}
    {W : Fin 2 → Submodule (ZMod 2) V} (hB : IsBlockFamily G W) (hirr : IsIrreducibleLin G)
    (hd : finrank (ZMod 2) (W 0) = 4)
    (hprim : ¬ IsPrimitiveLin (IsBlockFamily.blockGroup G W 0)) : PrimeCounts G 940 945 := by
  have hirr0 := hB.isIrreducibleLin_blockGroup hirr 0
  obtain ⟨k, U, hU⟩ := exists_imprimitivitySystem_ws2 hirr0 hprim
  obtain ⟨d, hdU, hkd⟩ := hU.exists_finrank_ws2b hirr0
  rw [hd] at hkd
  have hk2 := hU.two_le
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hkd; omega
  rcases (by omega : k = 2 ∨ k = 4 ∨ (k = 3 ∨ 5 ≤ k)) with hk | hk | hk
  · subst hk
    have hd2 : d = 2 := by omega
    obtain ⟨B, hBc⟩ := exists_isBlockCover2_refine hB hirr hU.isBlockFamily
      fun j => (hdU j).trans hd2
    exact hBc.primeCounts_four
  · subst hk
    have hd1' : d = 1 := by omega
    exact absurd hirr0 (not_isIrreducibleLin_of_finrank_one_blocks hU.isBlockFamily
      (by norm_num) fun i => (hdU i).trans hd1')
  · exfalso
    rcases hk with hk | hk
    · rw [hk] at hkd; omega
    · nlinarith

/-- **[Ser96, Lemma 2.11(b)]**, counting form: `|G| ≤ 5184` or `PrimeCounts G 940 945`. -/
theorem card_le_or_primeCounts_sp82 (hS : MaxPrimitiveStructure) (hPW : PalfyWolf)
    (hdim : finrank (ZMod 2) V = 8) (ω : LinearMap.BilinForm (ZMod 2) V) (halt : ω.IsAlt)
    (hnd : ω.Nondegenerate) (G : Subgroup (V ≃ₗ[ZMod 2] V))
    (hiso : ∀ g ∈ G, ∀ x y, ω (g x) (g y) = ω x y) (hsolv : Group.IsSolvable G)
    (hcr : IsCompletelyReducibleLin G) : Nat.card G ≤ 5184 ∨ PrimeCounts G 940 945 := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  have hfin : Finite V := Module.finite_of_finite (ZMod 2)
  -- a totally isotropic invariant subspace
  by_cases hA : ∃ I : Submodule (ZMod 2) V, IsInvariantLin G I ∧ I ≠ ⊥ ∧
      ∀ x ∈ I, ∀ y ∈ I, ω x y = 0
  · left
    obtain ⟨I, hI, hIb, hIiso⟩ := hA
    obtain ⟨I', hI', hI'b, hc, hsum, hinj⟩ := exists_isotropic_compl hnd hiso hcr hI hIiso hIb
    have hle : Nat.card G ≤ Nat.card (restrictGroup G I' hI') :=
      Nat.card_le_card_of_injective (restrictHom G I' hI').rangeRestrict
        fun a b h => hinj (congrArg Subtype.val h)
    have hIpos : 0 < finrank (ZMod 2) I :=
      Nat.pos_of_ne_zero fun h => hIb (Submodule.finrank_eq_zero.mp h)
    by_cases h1 : finrank (ZMod 2) I = 1
    · -- a fixed vector
      obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIb
      have hIspan : Submodule.span (ZMod 2) {v} = I := by
        refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v I).mpr hvI)
          ?_
        rw [finrank_span_singleton hv0, h1]
      have hfix : ∀ g ∈ G, g v = v := fun g hg =>
        eq_of_finrank_one_zmod_two h1 (hI g hg v hvI) hvI
          (fun h => hv0 (g.map_eq_zero_iff.mp h)) hv0
      obtain ⟨X, hX, hXrad, hXinj, hXdim⟩ := exists_nonsingular_of_fixed halt hnd hiso hv0 hfix
        hI' (hIspan ▸ hc)
      have hX6 : finrank (ZMod 2) X = 6 := by have := @hXdim _; omega
      have hout := sp62Out_of hS hPW hX6 (ω.restrict X) (fun x => halt.self_eq_zero (x : V))
        (nondegenerate_restrict_of_radSub_eq_bot halt hXrad) (restrictGroup G X hX)
        (fun g hg x y => by
          obtain ⟨h, rfl⟩ := hg
          simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
            restrictHom_apply]
          exact hiso _ h.2 x y)
        (isSolvable_restrictGroup hX) (hcr.restrict hX)
      have hleX : Nat.card G ≤ Nat.card (restrictGroup G X hX) :=
        Nat.card_le_card_of_injective (restrictHom G X hX).rangeRestrict
          fun a b h => hXinj (congrArg Subtype.val h)
      exact hleX.trans (hout.1.trans (by norm_num))
    · have : Nontrivial I' := Submodule.nontrivial_iff_ne_bot.mpr hI'b
      have hb := (card_le_of_pw_zmod_two hPW (restrictGroup G I' hI')
        (isSolvable_restrictGroup hI') (hcr.restrict hI')).2 (by omega)
      exact hle.trans (hb.trans (by norm_num))
  push Not at hA
  have hns : ∀ U, IsInvariantLin G U → radSub ω U = ⊥ := fun U hU => by
    by_contra h
    obtain ⟨x, hx, y, hy, hxy⟩ := hA _ (isInvariantLin_radSub hiso hU) h
    exact hxy (radSub_isotropic U x hx y hy)
  have hodd : ∀ U, IsInvariantLin G U → finrank (ZMod 2) U ≠ 1 ∧ finrank (ZMod 2) U ≠ 3 :=
    fun U hU => ⟨fun h1 => by
      have h := radSub_eq_self_of_finrank_one halt h1
      rw [hns U hU] at h
      rw [← h, finrank_bot] at h1
      exact absurd h1 (by norm_num),
    fun h3 => radSub_ne_bot_of_finrank_three halt h3 (hns U hU)⟩
  by_cases hirr : IsIrreducibleLin G
  swap
  · -- reducible: `4 + 4` or `2 + 6`
    obtain ⟨U, hU, hUb, hUt⟩ := exists_proper_invariant_ws2b hirr
    obtain ⟨U', hU', hc⟩ := hcr U hU
    have hsum := Submodule.finrank_add_eq_of_isCompl hc
    rw [hdim] at hsum
    have hU'b : U' ≠ ⊥ := fun h => hUt (by rw [h] at hc; exact eq_top_of_isCompl_bot hc)
    have hp : 0 < finrank (ZMod 2) U :=
      Nat.pos_of_ne_zero fun h => hUb (Submodule.finrank_eq_zero.mp h)
    have hp' : 0 < finrank (ZMod 2) U' :=
      Nat.pos_of_ne_zero fun h => hU'b (Submodule.finrank_eq_zero.mp h)
    have hφ := restrictPairHom_injective hU hU' hc.sup_eq_top
    have hcard : Nat.card G ≤ Nat.card (restrictGroup G U hU) *
        Nat.card (restrictGroup G U' hU') := by
      rw [← Nat.card_prod]
      exact Nat.card_le_card_of_injective _ hφ
    have h1 := hodd U hU
    have h2 := hodd U' hU'
    -- the `6`-dimensional summand
    have hsix : ∀ (Y : Submodule (ZMod 2) V) (hY : IsInvariantLin G Y),
        finrank (ZMod 2) Y = 6 → Sp62Out (restrictGroup G Y hY) := fun Y hY h6 =>
      sp62Out_of hS hPW h6 (ω.restrict Y) (fun x => halt.self_eq_zero (x : V))
        (nondegenerate_restrict_of_radSub_eq_bot halt (hns Y hY)) (restrictGroup G Y hY)
        (fun g hg x y => by
          obtain ⟨h, rfl⟩ := hg
          simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
            restrictHom_apply]
          exact hiso _ h.2 x y)
        (isSolvable_restrictGroup hY) (hcr.restrict hY)
    have htwo : ∀ (Y : Submodule (ZMod 2) V) (hY : IsInvariantLin G Y),
        finrank (ZMod 2) Y = 2 → PrimeCounts (restrictGroup G Y hY) 4 3 := fun Y hY h2 =>
      (isBlockCover2_top _ h2).primeCounts_one
    rcases (by omega : (finrank (ZMod 2) U = 4 ∧ finrank (ZMod 2) U' = 4) ∨
        (finrank (ZMod 2) U = 2 ∧ finrank (ZMod 2) U' = 6) ∨
        (finrank (ZMod 2) U = 6 ∧ finrank (ZMod 2) U' = 2)) with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      exact hcard.trans ((Nat.mul_le_mul
        (card_le_seventytwo_of_finrank_four hS hPW ha _ (isSolvable_restrictGroup hU)
          (hcr.restrict hU))
        (card_le_seventytwo_of_finrank_four hS hPW hb _ (isSolvable_restrictGroup hU')
          (hcr.restrict hU'))).trans (by norm_num))
    · rcases (hsix U' hU' hb).2 with h864 | hPC
      · left
        exact hcard.trans ((Nat.mul_le_mul (card_le_six_of_finrank_two ha _) h864).trans
          (by norm_num))
      · right
        exact (((htwo U hU ha).prod hPC).of_injective _ hφ).mono (by norm_num) (by norm_num)
    · rcases (hsix U hU ha).2 with h864 | hPC
      · left
        exact hcard.trans ((Nat.mul_le_mul h864 (card_le_six_of_finrank_two hb _)).trans
          (by norm_num))
      · right
        exact ((hPC.prod (htwo U' hU' hb)).of_injective _ hφ).mono (by norm_num) (by norm_num)
  by_cases hprim : IsPrimitiveLin G
  · -- primitive: `e = 1`
    left
    obtain ⟨H, hGH, hH⟩ := exists_isMaxSolvablePrimitive_le G hsolv hprim
    obtain ⟨D, hC, -⟩ := hS 2 V H hH
    have hfr := D.finrank_eq
    rw [hdim] at hfr
    have he : D.e = 1 := by
      by_contra hne
      have he8 : D.e ∣ 8 := Dvd.intro_left _ hfr.symm
      have he2 : 2 ∣ D.e := by
        have hle : D.e ≤ 8 := Nat.le_of_dvd (by norm_num) he8
        interval_cases h : D.e <;> omega
      have hd := D.prime_dvd 2 Nat.prime_two he2
      have ha0 : 0 < D.a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hfr; omega
      have h2 : 2 ∣ 2 ^ D.a := dvd_pow_self 2 ha0.ne'
      have h1 : 1 ≤ 2 ^ D.a := Nat.one_le_two_pow
      generalize 2 ^ D.a = x at hd h2 h1
      omega
    have ha : D.a = 8 := by rw [he, mul_one] at hfr; exact hfr.symm
    have := D.card_le_of_e_eq_one hC he
    rw [ha] at this
    exact (Subgroup.card_le_of_le hGH).trans (this.trans (by norm_num))
  -- imprimitive
  obtain ⟨k, W, hW⟩ := exists_imprimitivitySystem_ws2 hirr hprim
  have hB : IsBlockFamily G W := hW.isBlockFamily
  have hk2 : 2 ≤ k := hW.two_le
  obtain ⟨d, hd, hkd⟩ := hW.exists_finrank_ws2b hirr
  rw [hdim] at hkd
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hkd; omega
  have hk8 : k ≤ 8 := by nlinarith
  rcases (by omega : k = 2 ∨ k = 4 ∨ k = 8 ∨ (k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7)) with
    hk | hk | hk | hk
  · -- two blocks of dimension `4`
    subst hk
    have hd4 : d = 4 := by omega
    rcases two_blocks_isotropic_or_nonsingular hiso hirr hB with hI | hN
    · left
      have := card_le_two_mul_blockGroup_of_isotropic hnd hiso hB 0 1 (by decide) (hI 1)
      have hG0 := card_le_seventytwo_of_finrank_four hS hPW ((hd 0).trans hd4) _
        (IsBlockFamily.isSolvable_blockGroup (G := G) (W := W) 0)
        (hB.isIrreducibleLin_blockGroup hirr 0).isCompletelyReducibleLin
      omega
    · -- nonsingular blocks
      by_cases hp0 : IsPrimitiveLin (IsBlockFamily.blockGroup G W 0)
      · by_cases hp1 : IsPrimitiveLin (IsBlockFamily.blockGroup G W 1)
        · left
          have hb : ∀ i, IsPrimitiveLin (IsBlockFamily.blockGroup G W i) →
              Nat.card (IsBlockFamily.blockGroup G W i) ≤ 50 := fun i hpi =>
            card_le_fifty_of_primitive_isometry hS ((hd i).trans hd4) (ω.restrict (W i))
              (nondegenerate_restrict_of_radSub_eq_bot halt (hN i)) _
              (blockGroup_isometry hiso W i)
              (IsBlockFamily.isSolvable_blockGroup (G := G) (W := W) i) hpi
          have hR : Nat.card hB.blockPerm.range ≤ 2 := by
            have := Subgroup.card_le_card_group hB.blockPerm.range
            rwa [Nat.card_perm, Nat.card_fin] at this
          refine hB.card_le.trans ?_
          rw [Fin.prod_univ_two]
          calc Nat.card (IsBlockFamily.blockGroup G W 0) *
                Nat.card (IsBlockFamily.blockGroup G W 1) * Nat.card hB.blockPerm.range
              ≤ 50 * 50 * 2 := Nat.mul_le_mul (Nat.mul_le_mul (hb 0 hp0) (hb 1 hp1)) hR
            _ ≤ 5184 := by norm_num
        · right
          exact primeCounts_of_imprimitive_block hB.swap_ws2b hirr ((hd 1).trans hd4) hp1
      · right
        exact primeCounts_of_imprimitive_block hB hirr ((hd 0).trans hd4) hp0
  · -- four blocks of dimension `2`: `S₃ ≀ S₄`
    subst hk
    right
    exact (hB.isBlockCover2 fun i => (hd i).trans (by omega)).primeCounts_four
  · -- eight blocks of dimension `1`: reducible over `𝔽₂`
    subst hk
    exact absurd hirr (not_isIrreducibleLin_of_finrank_one_blocks hB (by norm_num)
      fun i => (hd i).trans (by omega))
  · exfalso
    rcases hk with hk | hk | hk | hk <;> (rw [hk] at hkd; omega)

end Sp82

/-- **`sp82` of `SmallSpBounds`** ([Ser96, Lemma 2.11(b)] with the counts of [Ser96, §2]). -/
theorem sp82Dichotomy_of (hS : MaxPrimitiveStructure) (hPW : PalfyWolf) : Sp82Dichotomy := by
  intro W _ _ _ hdim ω halt hnd G hiso hsolv hcr
  rcases card_le_or_primeCounts_sp82 hS hPW hdim ω halt hnd G hiso hsolv hcr with h | h
  · exact Or.inl h
  · exact Or.inr (h.card_primeOrd_le.trans (by norm_num))

/-- **WS2 target**: the symplectic bounds of [Ser96, §2]. -/
theorem smallSpBounds_of (hS : MaxPrimitiveStructure) (hPW : PalfyWolf) : SmallSpBounds :=
  smallSpBounds_of_sp82 hS hPW (sp82Dichotomy_of hS hPW)

end ShortestVectorLIP.HM16
