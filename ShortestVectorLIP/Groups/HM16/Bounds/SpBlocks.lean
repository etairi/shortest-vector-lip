import ShortestVectorLIP.Groups.HM16.Bounds.SpForms
import ShortestVectorLIP.Groups.HM16.Bounds.BlockCount

/-!
# [HM16] for solvable groups: blocks over `𝔽₂` (M5, workstream WS2)

Three facts used in [Ser96, Lemma 2.11]:

* `not_isIrreducibleLin_of_finrank_one_blocks`: over `𝔽₂`, a system of imprimitivity with
  `1`-dimensional blocks makes the group reducible ("one-dimensional blocks lead to a reducible
  group": the sum of the nonzero block vectors is fixed);
* `card_le_fifty_of_primitive_isometry`: a primitive solvable group of isometries of a
  nondegenerate alternating form on `𝔽₂⁴` has order at most `50` ([Ser96]:
  `|ΓL(1, 2⁴) ∩ Sp(4, 2)| ≤ 20`). Proof: it lies in a maximal solvable primitive `H` with
  `e = 1`, `|H| ≤ 60`; if `|P| > 50` then `P = H ⊇ K^×` for the field `K = 𝔽₁₆ ⊆ End(𝔽₂⁴)`, and
  isometries `k`, `k + 1` give `ω(kx, y) + ω(x, ky) = ω(x, y)` for `k ∉ 𝔽₂`; additivity in `k`
  with `a`, `b`, `a + b ∉ 𝔽₂` gives `ω = 0`;
* `exists_isBlockCover2_refine`: if `G` permutes two blocks `W₀`, `W₁` and the group induced on
  `W₀` permutes two `2`-dimensional blocks `U₀`, `U₁` of `W₀`, then `G` permutes
  `U₀, U₁, sU₀, sU₁` (`s ∈ G` with `sW₀ = W₁`), a block cover with `4` blocks.

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.11).
-/

namespace ShortestVectorLIP.HM16

open Module

section F2

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
/-- A block family with `2`-dimensional blocks is a block cover. -/
theorem IsBlockFamily.isBlockCover2 {G : Subgroup (V ≃ₗ[ZMod 2] V)} {k : ℕ}
    {W : Fin k → Submodule (ZMod 2) V} (hB : IsBlockFamily G W)
    (hd : ∀ i, finrank (ZMod 2) (W i) = 2) : IsBlockCover2 G W :=
  ⟨hd, fun _ _ h => hB.eq_of_eq h, hB.sup_eq, hB.perm⟩

omit [FiniteDimensional (ZMod 2) V] in
/-- Two nonzero vectors of a line over `𝔽₂` are equal. -/
theorem eq_of_finrank_one_zmod_two {U : Submodule (ZMod 2) V} (h1 : finrank (ZMod 2) U = 1)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  have hx' : (⟨x, hx⟩ : U) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨x, hx⟩ : U) hx').mp h1 ⟨y, hy⟩
  have hc' : c • x = y := congrArg Subtype.val hc
  have : c = 1 := by
    fin_cases c
    · exfalso; apply hy0; rw [← hc']; exact zero_smul _ x
    · rfl
  rw [← hc', this, one_smul]

/-- **Over `𝔽₂`, `1`-dimensional blocks give a reducible group.** -/
theorem not_isIrreducibleLin_of_finrank_one_blocks {G : Subgroup (V ≃ₗ[ZMod 2] V)} {k : ℕ}
    {W : Fin k → Submodule (ZMod 2) V} (hB : IsBlockFamily G W) (hk : 2 ≤ k)
    (h1 : ∀ i, finrank (ZMod 2) (W i) = 1) : ¬ IsIrreducibleLin G := by
  classical
  intro hirr
  have hw : ∀ i, ∃ w ∈ W i, w ≠ 0 := fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hB.ne_bot i)
  choose w hwW hw0 using hw
  have hgw : ∀ (g : G) i, (g : V ≃ₗ[ZMod 2] V) (w i) = w (hB.blockPerm g i) := by
    intro g i
    have hmem : (g : V ≃ₗ[ZMod 2] V) (w i) ∈ W (hB.blockPerm g i) := by
      rw [← hB.map_eq_blockPerm]; exact ⟨w i, hwW i, rfl⟩
    exact eq_of_finrank_one_zmod_two (h1 _) hmem (hwW _)
      (fun h => hw0 i ((g : V ≃ₗ[ZMod 2] V).map_eq_zero_iff.mp h)) (hw0 _)
  set s := ∑ i, w i with hs
  have hs0 : s ≠ 0 := by
    intro h
    have i0 : Fin k := ⟨0, by omega⟩
    have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i0)
    rw [← hs, h] at hsplit
    have hmem : ∑ i ∈ Finset.univ.erase i0, w i ∈ ⨆ (j) (_ : j ≠ i0), W j :=
      Submodule.sum_mem _ fun i hi => (le_iSup₂_of_le i (Finset.ne_of_mem_erase hi) le_rfl :
        W i ≤ ⨆ (j) (_ : j ≠ i0), W j) (hwW i)
    have hneg : w i0 = -∑ i ∈ Finset.univ.erase i0, w i := eq_neg_of_add_eq_zero_left hsplit
    have := (Submodule.disjoint_def.mp (iSupIndep_def.mp hB.indep i0)) (w i0) (hwW i0)
      (hneg ▸ Submodule.neg_mem _ hmem)
    exact hw0 i0 this
  have hinv : IsInvariantLin G (Submodule.span (ZMod 2) {s}) := by
    intro g hg x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [map_smul, hs, map_sum]
    congr 1
    have := hgw ⟨g, hg⟩
    simp only at this
    simp_rw [this]
    exact (Equiv.sum_comp (hB.blockPerm ⟨g, hg⟩) w).symm
  rcases hirr.2 _ hinv with h | h
  · exact hs0 (Submodule.span_singleton_eq_bot.mp h)
  · have hV : Nat.card V = 2 ^ k := by
      have hc : ∀ i, Nat.card (W i) = 2 := fun i => by
        rw [natCard_eq_pow_finrank_zmod_ws2 (q := 2), h1, pow_one]
      rw [hB.card_eq_prod]
      simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hV' : Nat.card V = 2 := by
      have := natCard_eq_pow_finrank_zmod_ws2 (q := 2) (W := Submodule.span (ZMod 2) {s})
      rw [finrank_span_singleton hs0, pow_one, h] at this
      rw [← this]
      exact Nat.card_congr (LinearEquiv.ofTop (⊤ : Submodule (ZMod 2) V) rfl).toEquiv.symm
    rw [hV] at hV'
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

end F2

/-! ### Refinement of two blocks -/

section Refine

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
theorem fin_two_sup_ws2b {W : Fin 2 → Submodule (ZMod 2) V} (h : ⨆ i, W i = ⊤) :
    W 0 ⊔ W 1 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← h]
  refine iSup_le fun l => ?_
  rcases (by omega : (l : ℕ) = 0 ∨ (l : ℕ) = 1) with hl | hl
  · rw [show l = 0 from Fin.ext hl]; exact le_sup_left
  · rw [show l = 1 from Fin.ext hl]; exact le_sup_right

omit [FiniteDimensional (ZMod 2) V] in
/-- **Refinement**: blocks `U₀, U₁` of the group induced on the block `W₀` give the block cover
`U₀, U₁, sU₀, sU₁` of `V`. -/
theorem exists_isBlockCover2_refine {G : Subgroup (V ≃ₗ[ZMod 2] V)}
    {W : Fin 2 → Submodule (ZMod 2) V} (hB : IsBlockFamily G W) (hirr : IsIrreducibleLin G)
    {U : Fin 2 → Submodule (ZMod 2) (W 0)}
    (hU : IsBlockFamily (IsBlockFamily.blockGroup G W 0) U)
    (hd : ∀ j, finrank (ZMod 2) (U j) = 2) : ∃ B : Fin 4 → Submodule (ZMod 2) V,
      IsBlockCover2 G B := by
  classical
  have htr := hB.isPretransitive_range hirr
  obtain ⟨⟨_, s, rfl⟩, hs⟩ := MulAction.exists_smul_eq hB.blockPerm.range (0 : Fin 2) 1
  have hs01 : hB.blockPerm s 0 = 1 := hs
  let U' : Fin 2 → Submodule (ZMod 2) V := fun j => (U j).map (W 0).subtype
  let e : Fin 2 → G := fun c => if (c : ℕ) = 0 then 1 else s
  have he : ∀ c, hB.blockPerm (e c) 0 = c := by
    intro c
    rcases (by omega : (c : ℕ) = 0 ∨ (c : ℕ) = 1) with hc | hc
    · have : e c = 1 := ite_eq_left hc
      rw [this, map_one, Equiv.Perm.one_apply]; exact (Fin.ext hc).symm
    · have : e c = s := ite_eq_right (by omega)
      rw [this, hs01]; exact (Fin.ext hc).symm
  have hmapmul : ∀ (a b : G) (X : Submodule (ZMod 2) V),
      X.map (((a * b : G) : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) =
        (X.map ((b : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V)).map
          ((a : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) := fun a b X => by
    rw [← Submodule.map_comp]; rfl
  -- elements fixing the block `W₀` permute the `U'ⱼ`
  have hK : ∀ k : G, hB.blockPerm k 0 = 0 → ∀ j, ∃ j',
      (U' j).map ((k : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V) = U' j' := by
    intro k hk j
    have hkS := hB.mem_blockStab_of_blockPerm hk
    obtain ⟨j', hj'⟩ := hU.perm _ ⟨⟨_, hkS⟩, rfl⟩ j
    refine ⟨j', ?_⟩
    simp only [U']
    rw [← hj', ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
  let cOf : Fin 4 → Fin 2 := fun i => ⟨(i : ℕ) / 2, by omega⟩
  let jOf : Fin 4 → Fin 2 := fun i => ⟨(i : ℕ) % 2, by omega⟩
  let B : Fin 4 → Submodule (ZMod 2) V := fun i =>
    (U' (jOf i)).map ((e (cOf i) : V ≃ₗ[ZMod 2] V) : V →ₗ[ZMod 2] V)
  have hU'ne : ∀ j, U' j ≠ ⊥ := fun j h => hU.ne_bot j
    (Submodule.map_injective_of_injective (W 0).injective_subtype
      (h.trans (Submodule.map_bot _).symm))
  have hUW : ∀ j, U' j ≤ W 0 := fun j => Submodule.map_subtype_le _ _
  have hBW : ∀ i, B i ≤ W (cOf i) := fun i => by
    rw [← he (cOf i), ← hB.map_eq_blockPerm]
    exact Submodule.map_mono (hUW _)
  have hU'sup : U' 0 ⊔ U' 1 = W 0 := by
    simp only [U']
    rw [← Submodule.map_sup, fin_two_sup_ws2b hU.sup_eq, Submodule.map_top,
      Submodule.range_subtype]
  refine ⟨B, ⟨fun i => ?_, fun i i' hii' => ?_, ?_, fun g hg i => ?_⟩⟩
  · simp only [B, U']
    rw [LinearEquiv.finrank_map_eq, Submodule.finrank_map_subtype_eq, hd]
  · have hc : cOf i = cOf i' := by
      by_contra hne
      have hd' : Disjoint (W (cOf i)) (W (cOf i')) := hB.indep.pairwiseDisjoint hne
      have hle : B i ≤ W (cOf i) ⊓ W (cOf i') :=
        le_inf (hBW i) (hii' ▸ hBW i')
      rw [hd'.eq_bot, le_bot_iff] at hle
      exact hU'ne (jOf i) (Submodule.map_injective_of_injective
        (e (cOf i) : V ≃ₗ[ZMod 2] V).injective (hle.trans (Submodule.map_bot _).symm))
    have hj : jOf i = jOf i' := by
      simp only [B] at hii'
      rw [hc] at hii'
      have h1 := Submodule.map_injective_of_injective
        (e (cOf i') : V ≃ₗ[ZMod 2] V).injective hii'
      have h2 := Submodule.map_injective_of_injective (W 0).injective_subtype h1
      exact hU.eq_of_eq h2
    have h1 := congrArg Fin.val hc
    have h2 := congrArg Fin.val hj
    simp only [cOf, jOf] at h1 h2
    exact Fin.ext (by omega)
  · refine eq_top_iff.mpr ?_
    rw [← fin_two_sup_ws2b hB.sup_eq]
    have hc : ∀ c : Fin 2, W c ≤ ⨆ i, B i := by
      intro c
      have h0 : B ⟨2 * c, by omega⟩ ⊔ B ⟨2 * c + 1, by omega⟩ = W c := by
        have hc0 : cOf ⟨2 * c, by omega⟩ = c := Fin.ext (by simp only [cOf]; omega)
        have hc1 : cOf ⟨2 * c + 1, by omega⟩ = c := Fin.ext (by simp only [cOf]; omega)
        have hj0 : jOf ⟨2 * c, by omega⟩ = 0 := Fin.ext (by simp only [jOf]; omega)
        have hj1 : jOf ⟨2 * c + 1, by omega⟩ = 1 := Fin.ext (by simp only [jOf]; omega)
        simp only [B]
        rw [hc0, hc1, hj0, hj1, ← Submodule.map_sup, hU'sup, hB.map_eq_blockPerm, he]
      rw [← h0]
      exact sup_le (le_iSup B _) (le_iSup B _)
    exact sup_le (hc 0) (hc 1)
  · -- `g (e c U'ⱼ) = e c' (k U'ⱼ)` with `k = (e c')⁻¹ g (e c)` fixing `W₀`
    set c := cOf i
    set c' := hB.blockPerm ⟨g, hg⟩ c
    let k : G := (e c')⁻¹ * ⟨g, hg⟩ * e c
    have hk : hB.blockPerm k 0 = 0 := by
      have h1 : hB.blockPerm (e c')⁻¹ c' = 0 := by
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq, he]
      simp only [k, map_mul, Equiv.Perm.mul_apply, he]
      exact h1
    obtain ⟨j', hj'⟩ := hK k hk (jOf i)
    refine ⟨⟨2 * c' + j', by omega⟩, ?_⟩
    have hgk : (⟨g, hg⟩ : G) * e c = e c' * k := by simp only [k]; group
    have hc' : cOf ⟨2 * c' + j', by omega⟩ = c' := Fin.ext (by simp only [cOf]; omega)
    have hj'' : jOf ⟨2 * c' + j', by omega⟩ = j' := Fin.ext (by simp only [jOf]; omega)
    simp only [B]
    rw [hc', hj'', ← hj', ← hmapmul, ← hgk, hmapmul]

end Refine

/-! ### Primitive groups in `Sp(4, 2)` -/

/-- **Primitive solvable isometry groups of a nondegenerate alternating form on `𝔽₂⁴` have
order at most `50`** ([Ser96, proof of Lemma 2.11(b)]: `|ΓL(1, 2⁴) ∩ Sp(4, 2)| ≤ 20`). -/
theorem card_le_fifty_of_primitive_isometry (hS : MaxPrimitiveStructure) {U : Type}
    [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    (hdim : finrank (ZMod 2) U = 4) (ω : LinearMap.BilinForm (ZMod 2) U)
    (hnd : ω.Nondegenerate) (P : Subgroup (U ≃ₗ[ZMod 2] U))
    (hiso : ∀ g ∈ P, ∀ x y, ω (g x) (g y) = ω x y) (hsolv : Group.IsSolvable P)
    (hprim : IsPrimitiveLin P) : Nat.card P ≤ 50 := by
  classical
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
  obtain ⟨H, hPH, hH⟩ := exists_isMaxSolvablePrimitive_le P hsolv hprim
  obtain ⟨D, hC, -⟩ := hS 2 U H hH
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
  have hH60 : Nat.card H ≤ 60 := by
    have := D.card_le_of_e_eq_one hC he
    rw [ha] at this
    exact this.trans (by norm_num)
  by_contra hlt
  push Not at hlt
  have hPeq : P = H := by
    refine Subgroup.eq_of_le_of_card_ge hPH ?_
    obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hPH
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hm1 : m = 1 := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h | h | h
      · rw [h, mul_zero] at hm; omega
      · exact h
      · nlinarith
    rw [hm, hm1, mul_one]
  have hAP : D.A ≤ P := by rw [hPeq]; exact D.A_le_B.trans (D.B_le_C.trans D.C_le_G)
  -- the field `K`
  have h2 : ∀ x : D.K, x + x = 0 := fun x => by
    have : ((1 : ZMod 2) + 1) • x = 0 := by
      rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]
    rwa [add_smul, one_smul] at this
  have hisoK : ∀ k : D.K, k ≠ 0 → ∀ x y,
      ω ((k : Module.End (ZMod 2) U) x) ((k : Module.End (ZMod 2) U) y) = ω x y := by
    intro k hk x y
    obtain ⟨z, hz⟩ := D.isField.mul_inv_cancel hk
    have hz' : z * k = 1 := by rw [D.isField.mul_comm]; exact hz
    let g : U ≃ₗ[ZMod 2] U := LinearEquiv.ofLinearMap (k : Module.End (ZMod 2) U)
      (z : Module.End (ZMod 2) U) (congrArg Subtype.val hz) (congrArg Subtype.val hz')
    have hg : g ∈ D.A := (D.mem_A g).mpr k.2
    exact hiso g (hAP hg) x y
  have hcoe : ∀ (k l : D.K) (v : U), ((k + l : D.K) : Module.End (ZMod 2) U) v =
      (k : Module.End (ZMod 2) U) v + (l : Module.End (ZMod 2) U) v := fun _ _ _ => rfl
  have hstar : ∀ k : D.K, k ≠ 0 → k ≠ 1 → ∀ x y,
      ω ((k : Module.End (ZMod 2) U) x) y + ω x ((k : Module.End (ZMod 2) U) y) = ω x y := by
    intro k hk0 hk1 x y
    have hk1' : k + 1 ≠ 0 := fun h => hk1 (by
      calc k = k + 1 + 1 := by rw [add_assoc, h2, add_zero]
        _ = 1 := by rw [h, zero_add])
    have e1 := hisoK (k + 1) hk1' x y
    have e2 := hisoK k hk0 x y
    rw [hcoe, hcoe] at e1
    change ω ((k : Module.End (ZMod 2) U) x + x) ((k : Module.End (ZMod 2) U) y + y) =
      ω x y at e1
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, e2] at e1
    have hc : ω x y + ω x y = 0 := by
      have : ∀ t : ZMod 2, t + t = 0 := by decide
      exact this _
    linear_combination e1 - hc
  -- `a`, `b`, `a + b` outside `𝔽₂`
  have hK16 : Nat.card D.K = 16 := by rw [D.card_K, ha]; rfl
  have : Finite D.K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype D.K := Fintype.ofFinite _
  have hcardK : (Finset.univ : Finset D.K).card = 16 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK16]
  obtain ⟨a, -, ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0, 1} : Finset D.K)) (t := Finset.univ)
    (by rw [hcardK]; exact (Finset.card_le_two).trans_lt (by norm_num))
  obtain ⟨b, -, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0, 1, a, a + 1} : Finset D.K)) (t := Finset.univ)
    (by rw [hcardK]; exact (Finset.card_le_four).trans_lt (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha' hb'
  have hab0 : a + b ≠ 0 := fun h => hb'.2.2.1 (by
    calc b = a + b + a := by rw [add_comm a b, add_assoc, h2, add_zero]
      _ = a := by rw [h, zero_add])
  have hab1 : a + b ≠ 1 := fun h => hb'.2.2.2 (by
    calc b = a + b + a := by rw [add_comm a b, add_assoc, h2, add_zero]
      _ = a + 1 := by rw [h, add_comm])
  have hzero : ∀ x y, ω x y = 0 := by
    intro x y
    have e := hstar (a + b) hab0 hab1 x y
    rw [hcoe, hcoe, map_add, LinearMap.add_apply, map_add] at e
    have ea := hstar a ha'.1 ha'.2 x y
    have eb := hstar b hb'.1 hb'.2.1 x y
    linear_combination e - ea - eb
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  exact hx (hnd.1 x fun y => hzero x y)

end ShortestVectorLIP.HM16
