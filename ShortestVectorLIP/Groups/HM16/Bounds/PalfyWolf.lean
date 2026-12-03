import ShortestVectorLIP.Groups.HM16.Bounds.Sp2
import ShortestVectorLIP.Groups.HM16.Bounds.PermPrimitive
import ShortestVectorLIP.Groups.HM16.Bounds.BlockPrimitive
import ShortestVectorLIP.Groups.HM16.Bounds.PWArith

/-!
# [HM16] for solvable groups: the Pálfy–Wolf bound (M5, workstream WS2)

**Theorem** (`palfyWolf_of`; [MW93, Theorem 3.5(a)] with the exponent `9/4 ≥ α`). Assuming
`MaxPrimitiveStructure` (WS1: [Ser96, Lemma 2.2] for maximal solvable primitive groups), every
solvable completely reducible `G ≤ GL(V)` over a prime field with `V ≠ 0` satisfies
`24⁴ |G|¹² ≤ |V|²⁷`, i.e. `|G| ≤ |V|^{9/4} / 24^{1/3}`.

The proof is by strong induction on `|V|`, following [MW93, proof of Theorem 3.5] but with
[Ser96, Lemma 2.2] in place of [MW93, Corollary 1.10] in the primitive case (plan `M5-plan.md`,
§3.2, risk R4):

* **reducible** (`pw_reducible`, [MW93, Step 1]): `V = U ⊕ U'` with both summands invariant;
  `G` embeds in `G|_U × G|_{U'}` and `24⁸ ≥ 24⁴`.
* **imprimitive** (`pw_imprimitive`, [MW93, Step 2]): a system of imprimitivity with the least
  number `k` of blocks; the block action is primitive (`isPreprimitive_of_minimal`), so its
  order is at most `24^{(k-1)/3}` (`card_pow_three_le_of_isPreprimitive`, using the induction
  hypothesis on spaces of size `k < 2^k ≤ |V|`), and `|G| ≤ (∏ |Hᵢ|) · 24^{(k-1)/3}` with
  `Hᵢ` irreducible on the blocks (`IsBlockFamily.card_le`).
* **primitive** (`pw_primitive`): `G ≤ H` maximal solvable primitive, `|H| ≤ a |C|`,
  `|C| ≤ (∏_{q ∣ e} N_q) |B|`, `|B| = e² |A|`, `|A| ≤ p^a - 1` (`SeressData.card_A_le`), with
  `N_q` the Pálfy–Wolf bound for symplectic spaces of dimension `2 v_q(e)`, of size
  `≤ e² < |V|` (induction hypothesis), except for `(p^a, e) = (3, 2)`, where the exact
  `|Sp(2, 2)| = 6` is used (`solvableSpBound_two`). The arithmetic is `Bounds/PWArith.lean`.

## References

* [MW93] O. Manz and T. R. Wolf, *Representations of Solvable Groups*, LMS Lecture Note Series
  185, Cambridge University Press, 1993 (Theorem 3.5, Corollary 3.6).
* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Lemma 2.2).
-/

namespace ShortestVectorLIP.HM16

/-- Pálfy–Wolf for all spaces of size `< n` (the induction hypothesis). -/
def PWBelow (n : ℕ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (W : Type) [AddCommGroup W] [Module (ZMod q) W]
    [FiniteDimensional (ZMod q) W] [Nontrivial W] (G : Subgroup (W ≃ₗ[ZMod q] W)),
    Nat.card W < n → Group.IsSolvable G → IsCompletelyReducibleLin G →
      24 ^ 4 * Nat.card G ^ 12 ≤ Nat.card W ^ 27

theorem natCard_eq_pow_finrank_zmod_ws2 {q : ℕ} [Fact q.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod q) W] [FiniteDimensional (ZMod q) W] :
    Nat.card W = q ^ Module.finrank (ZMod q) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod]

/-! ## The reducible case -/

section Reducible

variable {q : ℕ} [Fact q.Prime] {V : Type} [AddCommGroup V] [Module (ZMod q) V]
  [FiniteDimensional (ZMod q) V] [Nontrivial V]

/-- **[MW93, Theorem 3.5, Step 1]**, sharp form: a reducible completely reducible group satisfies
`24⁸ |G|¹² ≤ |V|²⁷` (two summands, each with the factor `24⁴`). -/
theorem pw_reducible_strong (ih : PWBelow (Nat.card V)) (G : Subgroup (V ≃ₗ[ZMod q] V))
    (hsolv : Group.IsSolvable G) (hcr : IsCompletelyReducibleLin G)
    (hnirr : ¬ IsIrreducibleLin G) : 24 ^ 8 * Nat.card G ^ 12 ≤ Nat.card V ^ 27 := by
  have hfin : Finite V := Module.finite_of_finite (ZMod q)
  obtain ⟨U, hU, hUne⟩ : ∃ U : Submodule (ZMod q) V, IsInvariantLin G U ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra h
    push Not at h
    exact hnirr ⟨inferInstance, fun U hU => by
      by_cases h0 : U = ⊥
      · exact Or.inl h0
      · exact Or.inr (h U hU h0)⟩
  obtain ⟨U', hU', hc⟩ := hcr U hU
  have hU'ne : U' ≠ ⊥ := fun h => hUne.2 (by rw [h] at hc; exact eq_top_of_isCompl_bot hc)
  have hU'nt : U' ≠ ⊤ := fun h => hUne.1 (by rw [h] at hc; exact eq_bot_of_isCompl_top hc)
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne.1
  have : Nontrivial U' := Submodule.nontrivial_iff_ne_bot.mpr hU'ne
  have hcardV : Nat.card V = Nat.card U * Nat.card U' := by
    rw [← Nat.card_prod, Nat.card_congr (Submodule.prodEquivOfIsCompl U U' hc).toEquiv]
  have hcardU : Nat.card U < Nat.card V := by
    obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'ne
    have : 1 < Nat.card U' := Finite.one_lt_card
    have : 0 < Nat.card U := Nat.card_pos
    rw [hcardV]
    nlinarith
  have hcardU' : Nat.card U' < Nat.card V := by
    have : 1 < Nat.card U := Finite.one_lt_card
    have : 0 < Nat.card U' := Nat.card_pos
    rw [hcardV]
    nlinarith
  have h1 := ih q U (restrictGroup G U hU) hcardU (isSolvable_restrictGroup hU)
    (hcr.restrict hU)
  have h2 := ih q U' (restrictGroup G U' hU') hcardU' (isSolvable_restrictGroup hU')
    (hcr.restrict hU')
  -- `G` embeds into the product of the restrictions
  let φ : G → restrictGroup G U hU × restrictGroup G U' hU' := fun g =>
    (⟨restrictHom G U hU g, g, rfl⟩, ⟨restrictHom G U' hU' g, g, rfl⟩)
  have hφ : Function.Injective φ := by
    intro g g' hgg'
    have e1 : ∀ u ∈ U, (g : V ≃ₗ[ZMod q] V) u = (g' : V ≃ₗ[ZMod q] V) u := fun u hu => by
      have := congrArg (fun x => (((x.1 : U ≃ₗ[ZMod q] U) ⟨u, hu⟩ : U) : V)) hgg'
      simpa [φ] using this
    have e2 : ∀ u ∈ U', (g : V ≃ₗ[ZMod q] V) u = (g' : V ≃ₗ[ZMod q] V) u := fun u hu => by
      have := congrArg (fun x => (((x.2 : U' ≃ₗ[ZMod q] U') ⟨u, hu⟩ : U') : V)) hgg'
      simpa [φ] using this
    have htop : (⊤ : Submodule (ZMod q) V) ≤ LinearMap.eqLocus
        ((g : V ≃ₗ[ZMod q] V) : V →ₗ[ZMod q] V) ((g' : V ≃ₗ[ZMod q] V) : V →ₗ[ZMod q] V) := by
      rw [← hc.sup_eq_top]
      exact sup_le (fun u hu => LinearMap.mem_eqLocus.mpr (e1 u hu))
        (fun u hu => LinearMap.mem_eqLocus.mpr (e2 u hu))
    exact Subtype.ext (LinearEquiv.ext fun v => LinearMap.mem_eqLocus.mp (htop Submodule.mem_top))
  have hcardG : Nat.card G ≤ Nat.card (restrictGroup G U hU) * Nat.card (restrictGroup G U' hU') :=
    by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective φ hφ
  calc 24 ^ 8 * Nat.card G ^ 12
      ≤ 24 ^ 8 * (Nat.card (restrictGroup G U hU) * Nat.card (restrictGroup G U' hU')) ^ 12 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcardG 12)
    _ = (24 ^ 4 * Nat.card (restrictGroup G U hU) ^ 12) *
          (24 ^ 4 * Nat.card (restrictGroup G U' hU') ^ 12) := by ring
    _ ≤ Nat.card U ^ 27 * Nat.card U' ^ 27 := Nat.mul_le_mul h1 h2
    _ = Nat.card V ^ 27 := by rw [hcardV, mul_pow]

/-- **[MW93, Theorem 3.5, Step 1]**: the bound for a reducible completely reducible group. -/
theorem pw_reducible (ih : PWBelow (Nat.card V)) (G : Subgroup (V ≃ₗ[ZMod q] V))
    (hsolv : Group.IsSolvable G) (hcr : IsCompletelyReducibleLin G)
    (hnirr : ¬ IsIrreducibleLin G) : 24 ^ 4 * Nat.card G ^ 12 ≤ Nat.card V ^ 27 :=
  le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (pw_reducible_strong ih G hsolv hcr hnirr)

/-- `PalfyWolf` gives the induction hypothesis in every size. -/
theorem PalfyWolf.pwBelow (hPW : PalfyWolf) (n : ℕ) : PWBelow n :=
  fun q _ W _ _ _ _ G _ hsolv hcr => hPW q W G hsolv hcr

end Reducible

/-! ## The imprimitive case -/

section Imprimitive

variable {q : ℕ} [Fact q.Prime] {V : Type} [AddCommGroup V] [Module (ZMod q) V]
  [FiniteDimensional (ZMod q) V] [Nontrivial V]

open IsBlockFamily in
omit [Nontrivial V] in
/-- **[MW93, Theorem 3.5, Step 2]**: the bound for an irreducible imprimitive group. -/
theorem pw_imprimitive (ih : PWBelow (Nat.card V)) (G : Subgroup (V ≃ₗ[ZMod q] V))
    (hsolv : Group.IsSolvable G) (hirr : IsIrreducibleLin G) (hnprim : ¬ IsPrimitiveLin G) :
    24 ^ 4 * Nat.card G ^ 12 ≤ Nat.card V ^ 27 := by
  classical
  have hfin : Finite V := Module.finite_of_finite (ZMod q)
  have hex : ∃ k, ∃ W : Fin k → Submodule (ZMod q) V, IsImprimitivitySystem G W := by
    by_contra h
    push Not at h
    exact hnprim ⟨hirr, fun k W => h k W⟩
  obtain ⟨k, W, hW, hmin⟩ : ∃ k, ∃ W : Fin k → Submodule (ZMod q) V,
      IsImprimitivitySystem G W ∧
        ∀ k' < k, ∀ W' : Fin k' → Submodule (ZMod q) V, ¬ IsImprimitivitySystem G W' :=
    ⟨Nat.find hex, (Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec,
      fun k' hk' W' hW' => Nat.find_min hex hk' ⟨W', hW'⟩⟩
  have hB : IsBlockFamily G W := hW.isBlockFamily
  let R := hB.blockPerm.range
  have hk2 : 2 ≤ k := hW.two_le
  -- the blocks
  have hnt : ∀ i, Nontrivial (W i) := fun i => Submodule.nontrivial_iff_ne_bot.mpr (hB.ne_bot i)
  have hHi : ∀ i, 24 ^ 4 * Nat.card (blockGroup G W i) ^ 12 ≤ Nat.card (W i) ^ 27 := by
    intro i
    have := hnt i
    exact ih q (W i) (blockGroup G W i) (hB.card_lt hk2 i)
      (IsBlockFamily.isSolvable_blockGroup (G := G) (W := W) i)
      (hB.isIrreducibleLin_blockGroup hirr i).isCompletelyReducibleLin
  -- `k < |V|`
  have hkV : k < Nat.card V := by
    have h2 : 2 ^ k ≤ ∏ i, Nat.card (W i) := by
      have := Finset.pow_card_le_prod Finset.univ (fun i => Nat.card (W i)) 2
        (fun i _ => by have := hnt i; exact Finite.one_lt_card)
      simpa using this
    rw [hB.card_eq_prod]
    exact Nat.lt_two_pow_self.trans_le h2
  -- the block action
  have hRsolv : Group.IsSolvable R :=
    Group.isSolvable_of_surjective hB.blockPerm.rangeRestrict_surjective
  have hRprim : MulAction.IsPreprimitive R (Fin k) := isPreprimitive_of_minimal hW hirr hmin
  have hR : Nat.card R ^ 3 ≤ 24 ^ (Nat.card (Fin k) - 1) :=
    card_pow_three_le_of_isPreprimitive (X := Fin k)
      (fun r _ A _ _ _ _ H hA hHs hHi => ih r A H (by rw [hA, Nat.card_fin]; exact hkV) hHs
        hHi.isCompletelyReducibleLin) R
  rw [Nat.card_fin] at hR
  have hR12 : 24 ^ 4 * Nat.card R ^ 12 ≤ 24 ^ (4 * k) := by
    have : Nat.card R ^ 12 ≤ 24 ^ (4 * (k - 1)) := by
      calc Nat.card R ^ 12 = (Nat.card R ^ 3) ^ 4 := by ring
        _ ≤ (24 ^ (k - 1)) ^ 4 := Nat.pow_le_pow_left hR 4
        _ = 24 ^ (4 * (k - 1)) := by rw [← pow_mul, mul_comm]
    calc 24 ^ 4 * Nat.card R ^ 12 ≤ 24 ^ 4 * 24 ^ (4 * (k - 1)) := Nat.mul_le_mul_left _ this
      _ = 24 ^ (4 * k) := by rw [← pow_add]; congr 1; omega
  have hG := hB.card_le
  calc 24 ^ 4 * Nat.card G ^ 12
      ≤ 24 ^ 4 * ((∏ i, Nat.card (blockGroup G W i)) * Nat.card R) ^ 12 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG 12)
    _ = (∏ i, Nat.card (blockGroup G W i)) ^ 12 * (24 ^ 4 * Nat.card R ^ 12) := by ring
    _ ≤ (∏ i, Nat.card (blockGroup G W i)) ^ 12 * 24 ^ (4 * k) := Nat.mul_le_mul_left _ hR12
    _ = ∏ i, (24 ^ 4 * Nat.card (blockGroup G W i) ^ 12) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow, ← pow_mul, mul_comm]
    _ ≤ ∏ i, Nat.card (W i) ^ 27 := Finset.prod_le_prod fun i _ => hHi i
    _ = Nat.card V ^ 27 := by rw [Finset.prod_pow, hB.card_eq_prod]

end Imprimitive

/-! ## The primitive case -/

section Primitive

/-- The largest `n` with `24⁴ n¹² ≤ q^{27 m}`: the Pálfy–Wolf bound on a space of size `q^m`. -/
noncomputable def pwBound (q m : ℕ) : ℕ :=
  Nat.findGreatest (fun n => 24 ^ 4 * n ^ 12 ≤ q ^ (27 * m)) (q ^ (27 * m))

theorem pwBound_spec (q m : ℕ) : 24 ^ 4 * pwBound q m ^ 12 ≤ q ^ (27 * m) :=
  Nat.findGreatest_spec (P := fun n => 24 ^ 4 * n ^ 12 ≤ q ^ (27 * m)) (Nat.zero_le _)
    (by simp)

theorem le_pwBound {q m n : ℕ} (h : 24 ^ 4 * n ^ 12 ≤ q ^ (27 * m)) : n ≤ pwBound q m := by
  refine Nat.le_findGreatest ?_ h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · calc n ≤ n ^ 12 := Nat.le_self_pow (by norm_num) n
      _ ≤ 24 ^ 4 * n ^ 12 := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ q ^ (27 * m) := h

/-- The induction hypothesis gives the symplectic bounds `N_q` of [Ser96, Lemma 2.2(i)]. -/
theorem solvableSpBound_pwBound {n : ℕ} (ih : PWBelow n) (q m : ℕ) (hm : 1 ≤ m)
    (hlt : q ^ m < n) : SolvableSpBound q m (pwBound q m) := by
  intro hq W _ _ _ hdim ω _ _ G' _ hsolv hcr
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ZMod q) (by rw [hdim]; omega)
  have hcard : Nat.card W = q ^ m := by
    rw [natCard_eq_pow_finrank_zmod_ws2 (q := q) (W := W), hdim]
  have h := ih q W G' (hcard ▸ hlt) hsolv hcr
  rw [hcard, ← pow_mul, mul_comm m 27] at h
  exact le_pwBound h

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

/-- `|A| ≤ p^a - 1`: `A` embeds in `K ∖ {0}` ([Ser96, Lemma 2.2(a)]). -/
theorem SeressData.card_A_le [Nontrivial V] (D : SeressData p G) :
    Nat.card D.A ≤ p ^ D.a - 1 := by
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  let f : D.A → D.K := fun g => ⟨((g : V ≃ₗ[ZMod p] V) : Module.End (ZMod p) V),
    (D.mem_A g).mp g.2⟩
  have hf : Function.Injective f := fun g h hgh =>
    Subtype.ext (LinearEquiv.toLinearMap_injective (congrArg Subtype.val hgh))
  have hns : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨g, hg⟩ := hs 0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h0 : ((g : V ≃ₗ[ZMod p] V) : Module.End (ZMod p) V) v = 0 := by
      have := congrArg (fun x : D.K => (x : Module.End (ZMod p) V) v) hg
      exact this
    exact hv ((g : V ≃ₗ[ZMod p] V).injective (h0.trans (map_zero _).symm))
  have hlt : Nat.card D.A < Nat.card D.K := by
    by_contra hge
    push Not at hge
    exact hns (hf.bijective_of_nat_card_le hge).2
  rw [D.card_K] at hlt
  omega

/-- `|V| = (p^a)^e`. -/
theorem SeressData.card_V (D : SeressData p G) : Nat.card V = (p ^ D.a) ^ D.e := by
  rw [natCard_eq_pow_finrank_zmod_ws2 (q := p) (W := V), D.finrank_eq, pow_mul]

/-- The product of the symplectic bounds: `24⁴ (∏_{q ∣ e} N_q)¹² ≤ e⁵⁴` for `e ≥ 2`. -/
theorem pw_prod_pwBound_le {e : ℕ} (he : 2 ≤ e) :
    24 ^ 4 * (∏ q ∈ e.primeFactors, pwBound q (2 * e.factorization q)) ^ 12 ≤ e ^ 54 := by
  have hne : e.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have h1 : ∏ q ∈ e.primeFactors, (24 ^ 4 * pwBound q (2 * e.factorization q) ^ 12) ≤
      ∏ q ∈ e.primeFactors, (q ^ e.factorization q) ^ 54 := by
    refine Finset.prod_le_prod fun q _ => ?_
    have := pwBound_spec q (2 * e.factorization q)
    rwa [← pow_mul, show e.factorization q * 54 = 27 * (2 * e.factorization q) by ring]
  have h2 : ∏ q ∈ e.primeFactors, (q ^ e.factorization q) ^ 54 = e ^ 54 := by
    rw [Finset.prod_pow]
    congr 1
    have := Nat.prod_factorization_pow_eq_self (n := e) (by omega)
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  have h3 : 24 ^ 4 * (∏ q ∈ e.primeFactors, pwBound q (2 * e.factorization q)) ^ 12 ≤
      ∏ q ∈ e.primeFactors, (24 ^ 4 * pwBound q (2 * e.factorization q) ^ 12) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
    refine Nat.mul_le_mul_right _ ?_
    calc 24 ^ 4 = (24 ^ 4) ^ 1 := (pow_one _).symm
      _ ≤ (24 ^ 4) ^ e.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) (Finset.card_pos.mpr hne)
  exact h3.trans (h1.trans h2.le)

/-- **The primitive case** of Pálfy–Wolf, from [Ser96, Lemma 2.2] (WS1) and the induction
hypothesis. -/
theorem pw_primitive (hS : MaxPrimitiveStructure) [Nontrivial V] (ih : PWBelow (Nat.card V))
    (hsolv : Group.IsSolvable G) (hprim : IsPrimitiveLin G) :
    24 ^ 4 * Nat.card G ^ 12 ≤ Nat.card V ^ 27 := by
  obtain ⟨H, hGH, hH⟩ := exists_isMaxSolvablePrimitive_le G hsolv hprim
  obtain ⟨D, hC, -⟩ := hS p V H hH
  have hGH' : Nat.card G ≤ Nat.card H := Subgroup.card_le_of_le hGH
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : 0 < Module.finrank (ZMod p) V := Module.finrank_pos
  have hfr := D.finrank_eq
  have ha0 : 0 < D.a := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hfr; omega
  have he0 : 0 < D.e := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hfr; omega
  have hax : 2 * D.a ≤ p ^ D.a :=
    (two_mul_le_two_pow_ws2 D.a).trans (Nat.pow_le_pow_left hp2 D.a)
  have hx2 : 2 ≤ p ^ D.a := le_trans (by omega) hax
  have hA := D.card_A_le
  have hV := D.card_V
  -- `|H| ≤ a |C|`
  have hHC : Nat.card H ≤ D.a * Nat.card D.C :=
    Nat.le_of_dvd (Nat.mul_pos ha0 Nat.card_pos) D.index_dvd
  have hB := D.card_B
  -- reduce to a bound on `|H|`
  suffices hHb : 24 ^ 4 * Nat.card H ^ 12 ≤ (p ^ D.a) ^ (27 * D.e) by
    calc 24 ^ 4 * Nat.card G ^ 12 ≤ 24 ^ 4 * Nat.card H ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hGH' 12)
      _ ≤ (p ^ D.a) ^ (27 * D.e) := hHb
      _ = Nat.card V ^ 27 := by rw [hV, ← pow_mul (p ^ D.a) D.e 27, mul_comm D.e 27]
  rcases Nat.lt_or_ge D.e 2 with he1 | he2
  · -- `e = 1`: `|H| ≤ a (x - 1)`
    have he : D.e = 1 := by omega
    have hCB := hC (fun _ => 0) (by
      intro q hq
      rw [he, Nat.primeFactors_one] at hq
      exact absurd hq (Finset.notMem_empty q))
    rw [he, Nat.primeFactors_one, Finset.prod_empty, one_mul] at hCB
    have hHb : Nat.card H ≤ D.a * (p ^ D.a - 1) := by
      calc Nat.card H ≤ D.a * Nat.card D.C := hHC
        _ ≤ D.a * Nat.card D.B := Nat.mul_le_mul_left _ hCB
        _ = D.a * Nat.card D.A := by rw [hB, he, one_pow, one_mul]
        _ ≤ D.a * (p ^ D.a - 1) := Nat.mul_le_mul_left _ hA
    rw [he]
    calc 24 ^ 4 * Nat.card H ^ 12 ≤ 24 ^ 4 * (D.a * (p ^ D.a - 1)) ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHb 12)
      _ ≤ (p ^ D.a) ^ 27 := pw_arith_e_one hx2 hax
  -- `e ≥ 2`: every prime divisor of `e` divides `x - 1`
  have hdvd : ∀ r : ℕ, r.Prime → r ∣ D.e → r ∣ p ^ D.a - 1 := D.prime_dvd
  have hx3 : 3 ≤ p ^ D.a := by
    obtain ⟨r, hr, hre⟩ := Nat.exists_prime_and_dvd (show D.e ≠ 1 by omega)
    have := Nat.le_of_dvd (by omega) (hdvd r hr hre)
    have := hr.two_le
    omega
  by_cases h32 : p ^ D.a = 3 ∧ D.e = 2
  · -- `(x, e) = (3, 2)`: the exact bound `|Sp(2, 2)| = 6`
    obtain ⟨hx3', he2'⟩ := h32
    have ha1 : D.a = 1 := by omega
    have hsp : SolvableSpBound 2 2 6 := solvableSpBound_two 2
    have hCB := hC (fun _ => 6) (by
      intro q hq
      rw [he2', Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hq
      subst hq
      rw [he2', Nat.Prime.factorization_self Nat.prime_two]
      exact hsp)
    rw [he2', Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton] at hCB
    rw [hx3'] at hA
    have hHb : Nat.card H ≤ 48 := by
      calc Nat.card H ≤ D.a * Nat.card D.C := hHC
        _ ≤ 1 * (6 * Nat.card D.B) := by rw [ha1]; exact Nat.mul_le_mul_left _ hCB
        _ = 24 * Nat.card D.A := by rw [hB, he2']; ring
        _ ≤ 24 * 2 := Nat.mul_le_mul_left _ hA
    rw [hx3', he2']
    calc 24 ^ 4 * Nat.card H ^ 12 ≤ 24 ^ 4 * 48 ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHb 12)
      _ ≤ 3 ^ (27 * 2) := by norm_num
  -- the general case
  have hN : ∀ q ∈ D.e.primeFactors,
      SolvableSpBound q (2 * D.e.factorization q) (pwBound q (2 * D.e.factorization q)) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hv : 1 ≤ D.e.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization hqp (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hq)
    have hlt : q ^ (2 * D.e.factorization q) < Nat.card V := by
      calc q ^ (2 * D.e.factorization q) = (q ^ D.e.factorization q) ^ 2 := by ring
        _ ≤ D.e ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd D.e q)) 2
        _ < 3 ^ D.e := sq_lt_three_pow_ws2 D.e
        _ ≤ (p ^ D.a) ^ D.e := Nat.pow_le_pow_left hx3 D.e
        _ = Nat.card V := hV.symm
    have h2v : 1 ≤ 2 * D.e.factorization q := by omega
    intro hq'
    exact solvableSpBound_pwBound ih q _ h2v hlt
  have hCB := hC _ hN
  have hHb : Nat.card H ≤ D.a * (∏ q ∈ D.e.primeFactors, pwBound q (2 * D.e.factorization q)) *
      D.e ^ 2 * (p ^ D.a - 1) := by
    calc Nat.card H ≤ D.a * Nat.card D.C := hHC
      _ ≤ D.a * ((∏ q ∈ D.e.primeFactors, pwBound q (2 * D.e.factorization q)) *
          Nat.card D.B) := Nat.mul_le_mul_left _ hCB
      _ = D.a * (∏ q ∈ D.e.primeFactors, pwBound q (2 * D.e.factorization q)) * D.e ^ 2 *
          Nat.card D.A := by rw [hB]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hA
  have hPb := pw_prod_pwBound_le he2
  calc 24 ^ 4 * Nat.card H ^ 12
      ≤ 24 ^ 4 * (D.a * (∏ q ∈ D.e.primeFactors, pwBound q (2 * D.e.factorization q)) *
          D.e ^ 2 * (p ^ D.a - 1)) ^ 12 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHb 12)
    _ = (D.a ^ 12 * D.e ^ 24 * (p ^ D.a - 1) ^ 12) *
          (24 ^ 4 * (∏ q ∈ D.e.primeFactors, pwBound q (2 * D.e.factorization q)) ^ 12) := by
        ring
    _ ≤ (D.a ^ 12 * D.e ^ 24 * (p ^ D.a - 1) ^ 12) * D.e ^ 54 := Nat.mul_le_mul_left _ hPb
    _ = D.a ^ 12 * D.e ^ 78 * (p ^ D.a - 1) ^ 12 := by ring
    _ ≤ (p ^ D.a) ^ (27 * D.e) := pw_arith_main hx3 hax he2 h32
          (fun h => hdvd 2 Nat.prime_two h) (fun h => hdvd 3 Nat.prime_three h)

end Primitive

/-! ## The theorem -/

/-- **Pálfy–Wolf** ([MW93, Theorem 3.5(a)] with exponent `9/4`), from WS1's
`MaxPrimitiveStructure`: `24⁴ |G|¹² ≤ |V|²⁷` for every solvable completely reducible linear
group `G` on a nonzero space over a prime field. -/
theorem palfyWolf_of (hS : MaxPrimitiveStructure) : PalfyWolf := by
  have key : ∀ n, PWBelow n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro q _ W _ _ _ _ G hlt hsolv hcr
      have ih : PWBelow (Nat.card W) := ihn _ hlt
      by_cases hirr : IsIrreducibleLin G
      · by_cases hprim : IsPrimitiveLin G
        · exact pw_primitive hS ih hsolv hprim
        · exact pw_imprimitive ih G hsolv hirr hprim
      · exact pw_reducible ih G hsolv hcr hirr
  intro q _ W _ _ _ _ G hsolv hcr
  exact key (Nat.card W + 1) q W G (Nat.lt_succ_self _) hsolv hcr

end ShortestVectorLIP.HM16
