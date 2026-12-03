import ShortestVectorLIP.Groups.HM16.Defs
import ShortestVectorLIP.Groups.HM16.Cert.Normalizer

/-!
# Identifying an abstract linear group with an explicit one

Step 1 of the computer-checked cases of [Ser96, Theorem 2.1] (WS3b, plan
`docs/notes/M5-plan.md`, §3.4): an abstract subgroup `B ≤ GL(V)`, given by generators
`b₀, b₁, …`, is conjugate to the explicit group `E = ⟨M₀, M₁, …⟩ ≤ GL(𝔽_p^n)` of
`Cert/Normalizer.lean` (`certGroup p n es`).

The conjugating map is `Φ : 𝔽_p^n → V`, `c ↦ ∑ c_t φ_t`, for vectors `φ_t ∈ V` with
`Φ ∘ Mᵢ = bᵢ ∘ Φ` (checked on the basis vectors, `hint`). Two facts about `E` make `Φ` an
isomorphism and give Schur's lemma; both follow from one kernel check (`certSpanCheck`): for
every `t`, an explicit combination of words in the `Mᵢ` is the matrix unit `E_{0t}`
(`v ↦ v_t e₀`). Then

* the kernel of `Φ` is `E`-invariant, so it contains `v_t e₀` with `Φ(e₀) = φ₀ ≠ 0` whenever it
  contains `v`; hence `Φ` is injective, and bijective as `dim V = n`;
* an endomorphism commuting with `E` commutes with every `E_{0t}`, so it is a scalar.

Main result: `certSpan_identify`.
-/

namespace ShortestVectorLIP.HM16

open Matrix

section Span

variable (p n : ℕ)

/-- The code of `c x + y`. -/
def certScaleAdd (c x y : ℕ) : ℕ :=
  certOfDigits p
    (List.zipWith (fun a b => (c * a + b) % p) (certDigits p n x) (certDigits p n y))

/-- The code of `∑ₖ cₖ Wₖ x` for a combination `[(c₀, w₀), (c₁, w₁), …]` of words. -/
def certComb (es : List (List (List ℕ) × List (List ℕ))) (comb : List (ℕ × List ℕ)) (x : ℕ) :
    ℕ :=
  comb.foldr (fun cw acc => certScaleAdd p n cw.1 (certApplyWord p n es cw.2 x) acc) 0

/-- `combos[t]` is the matrix unit `E_{0t}` (`v ↦ v_t e₀`), checked on the basis vectors. -/
def certSpanCheck (es : List (List (List ℕ) × List (List ℕ)))
    (combos : List (List (ℕ × List ℕ))) : Bool :=
  decide (1 < p) && decide (0 < n) && es.all (fun q => certInvCheck p n q.1 q.2) &&
  combos.all (fun comb => comb.all fun cw => cw.2.all fun i => decide (i < es.length)) &&
  (List.range n).all fun t => (List.range n).all fun s =>
    certComb p n es (combos.getD t []) (p ^ s) == if s = t then 1 else 0

/-- The linear map of a combination of words. -/
noncomputable def certCombLin (es : List (List (List ℕ) × List (List ℕ)))
    (comb : List (ℕ × List ℕ)) : CertV p n →ₗ[ZMod p] CertV p n :=
  (comb.map fun cw =>
    (cw.1 : ZMod p) • (certWordElem p n es cw.2 : CertV p n →ₗ[ZMod p] CertV p n)).sum

variable {p n}

theorem certCombLin_apply (es : List (List (List ℕ) × List (List ℕ)))
    (comb : List (ℕ × List ℕ)) (v : CertV p n) :
    certCombLin p n es comb v =
      (comb.map fun cw => (cw.1 : ZMod p) • certWordElem p n es cw.2 v).sum := by
  induction comb with
  | nil => rfl
  | cons cw comb ih =>
    simp only [certCombLin, List.map_cons, List.sum_cons, LinearMap.add_apply,
      LinearMap.smul_apply, LinearEquiv.coe_coe] at ih ⊢
    rw [ih]

theorem certScaleAdd_spec [NeZero p] (c x y : ℕ) :
    certScaleAdd p n c x y < p ^ n ∧
      certVec p n (certScaleAdd p n c x y) = (c : ZMod p) • certVec p n x + certVec p n y := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hlen : (List.zipWith (fun a b => (c * a + b) % p) (certDigits p n x)
      (certDigits p n y)).length = n := by simp [certDigits_length]
  have hds : ∀ d ∈ List.zipWith (fun a b => (c * a + b) % p) (certDigits p n x)
      (certDigits p n y), d < p := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    simp only [List.getElem_zipWith]
    exact Nat.mod_lt _ hp
  refine ⟨?_, ?_⟩
  · have := certOfDigits_lt p _ hds
    rwa [hlen] at this
  · funext i
    have hi : (i : ℕ) < (List.zipWith (fun a b => (c * a + b) % p) (certDigits p n x)
        (certDigits p n y)).length := by rw [hlen]; exact i.2
    have hix : (i : ℕ) < (certDigits p n x).length := by rw [certDigits_length]; exact i.2
    have hiy : (i : ℕ) < (certDigits p n y).length := by rw [certDigits_length]; exact i.2
    simp only [certVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold certScaleAdd
    rw [certOfDigits_digit p hp _ hds, List.getD_eq_getElem _ _ hi]
    simp only [List.getElem_zipWith]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ← List.getD_eq_getElem _ 0 hix,
      ← List.getD_eq_getElem _ 0 hiy, certDigits_getD p n x i i.2, certDigits_getD p n y i i.2]

theorem certApplyWord_lt [NeZero p] {es : List (List (List ℕ) × List (List ℕ))}
    (hes : ∀ q ∈ es, certInvCheck p n q.1 q.2 = true) (w : List ℕ)
    (hw : ∀ i ∈ w, i < es.length) (x : ℕ) (hx : x < p ^ n) :
    certApplyWord p n es w x < p ^ n := by
  induction w with
  | nil => exact hx
  | cons i w _ =>
    have hi : i < es.length := hw i (by simp)
    have hq : es.getD i ([], []) ∈ es := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact (certMulVec_spec p n _ (certInvCheck_spec (hes _ hq)).2.1 _).1

theorem certComb_spec [NeZero p] {es : List (List (List ℕ) × List (List ℕ))}
    (hes : ∀ q ∈ es, certInvCheck p n q.1 q.2 = true) (comb : List (ℕ × List ℕ))
    (hw : ∀ cw ∈ comb, ∀ i ∈ cw.2, i < es.length) (x : ℕ) (hx : x < p ^ n) :
    certComb p n es comb x < p ^ n ∧
      certVec p n (certComb p n es comb x) = certCombLin p n es comb (certVec p n x) := by
  induction comb with
  | nil =>
    refine ⟨pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n, ?_⟩
    funext i
    simp [certComb, certCombLin, certVec]
  | cons cw comb ih =>
    obtain ⟨ih1, ih2⟩ := ih fun cw' h => hw cw' (List.mem_cons_of_mem _ h)
    have hw' : ∀ i ∈ cw.2, i < es.length := hw cw (by simp)
    have hlt := certApplyWord_lt hes cw.2 hw' x hx
    obtain ⟨h1, h2⟩ := certScaleAdd_spec (p := p) (n := n) cw.1 (certApplyWord p n es cw.2 x)
      (certComb p n es comb x)
    change certScaleAdd p n cw.1 (certApplyWord p n es cw.2 x) (certComb p n es comb x) < p ^ n
      ∧ _
    refine ⟨h1, ?_⟩
    change certVec p n (certScaleAdd p n cw.1 (certApplyWord p n es cw.2 x)
      (certComb p n es comb x)) = _
    rw [h2, ih2, certCombLin_apply, certCombLin_apply, List.map_cons, List.sum_cons,
      (certWordElem_spec hes cw.2 hw').2 x]

theorem certVec_one [NeZero p] (hp : 1 < p) (hn : 0 < n) :
    certVec p n 1 = Pi.single (⟨0, hn⟩ : Fin n) 1 := by
  have := certVec_pow (n := n) hp ⟨0, hn⟩
  simpa using this

theorem certVec_zero : certVec p n 0 = 0 := by
  funext i
  simp [certVec]

/-- **Soundness of `certSpanCheck`**: the combinations are the matrix units `E_{0t}`. -/
theorem certSpanCheck_spec {es : List (List (List ℕ) × List (List ℕ))}
    {combos : List (List (ℕ × List ℕ))} (h : certSpanCheck p n es combos = true) :
    ∃ (_ : 1 < p) (hn : 0 < n), (∀ q ∈ es, certInvCheck p n q.1 q.2 = true) ∧
      (∀ comb ∈ combos, ∀ cw ∈ comb, ∀ i ∈ cw.2, i < es.length) ∧
      ∀ (t : Fin n) (v : CertV p n),
        certCombLin p n es (combos.getD t []) v = v t • Pi.single (⟨0, hn⟩ : Fin n) 1 := by
  simp only [certSpanCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨hp, hn⟩, hes⟩, hw⟩, hunit⟩ := h
  have : NeZero p := ⟨by omega⟩
  refine ⟨hp, hn, hes, hw, fun t => ?_⟩
  have hwt : ∀ cw ∈ combos.getD t [], ∀ i ∈ cw.2, i < es.length := by
    intro cw hcw
    by_cases ht : (t : ℕ) < combos.length
    · rw [List.getD_eq_getElem _ _ ht] at hcw
      exact hw _ (List.getElem_mem ht) cw hcw
    · rw [List.getD_eq_default _ _ (by omega)] at hcw
      simp at hcw
  have hlin : certCombLin p n es (combos.getD t []) =
      (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n => ZMod p) t).smulRight
        (Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod p)) := by
    refine certLin_ext fun s => ?_
    have hs : p ^ (s : ℕ) < p ^ n := Nat.pow_lt_pow_right hp s.2
    rw [← certVec_pow hp, ← (certComb_spec hes _ hwt _ hs).2, hunit t t.2 s s.2]
    simp only [LinearMap.smulRight_apply, LinearMap.proj_apply]
    rw [certVec_pow hp]
    by_cases hst : (s : ℕ) = t
    · have : s = t := Fin.ext hst
      subst this
      simp [certVec_one hp hn]
    · have hst' : s ≠ t := fun e => hst (congrArg Fin.val e)
      rw [ite_eq_right hst, Pi.single_eq_of_ne hst'.symm, zero_smul, certVec_zero]
  intro v
  rw [hlin]
  rfl

end Span

section Identify

variable {p n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- The product `b_{i₁} ⋯ b_{iᵣ}` of abstract generators along a word. -/
def certBWord (b : ℕ → V ≃ₗ[ZMod p] V) (w : List ℕ) : V ≃ₗ[ZMod p] V := (w.map b).prod

/-- **Identification of an abstract linear group with an explicit one.** If `Φ = ∑ c_t φ_t`
intertwines the explicit generators `Mᵢ` with abstract `bᵢ`, `φ₀ ≠ 0`, `dim V = n` and
`certSpanCheck` holds, then `Φ` is an isomorphism, conjugation by `Φ⁻¹` maps `⟨bᵢ⟩` onto
`certGroup p n es` (sending `bᵢ` to `Mᵢ`), and every automorphism of `V` commuting with all
`bᵢ` is a scalar. -/
theorem certSpan_identify [Fact p.Prime] [FiniteDimensional (ZMod p) V]
    (hfr : Module.finrank (ZMod p) V = n)
    {es : List (List (List ℕ) × List (List ℕ))} {combos : List (List (ℕ × List ℕ))}
    (hspan : certSpanCheck p n es combos = true) (b : ℕ → V ≃ₗ[ZMod p] V) (φ : Fin n → V)
    (hn : 0 < n) (hφ0 : φ ⟨0, hn⟩ ≠ 0)
    (hint : ∀ i < es.length, ∀ t : Fin n,
      ∑ s, certMat p n (es.getD i ([], [])).1 s t • φ s = b i (φ t)) :
    ∃ e : CertV p n ≃ₗ[ZMod p] V, (∀ c, e c = ∑ t, c t • φ t) ∧
      (∀ i < es.length, conjEquiv e.symm (b i) =
        certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2) ∧
      (Subgroup.closure {g | ∃ i < es.length, g = b i}).map (conjEquiv e.symm).toMonoidHom =
        certGroup p n es ∧
      ∀ g : V ≃ₗ[ZMod p] V, (∀ i < es.length, g * b i = b i * g) →
        ∃ c : ZMod p, ∀ v, g v = c • v := by
  obtain ⟨hp1, hn', hes, hw, hunit⟩ := certSpanCheck_spec hspan
  have : NeZero p := ⟨by omega⟩
  set e₀ : CertV p n := Pi.single (⟨0, hn⟩ : Fin n) 1 with he₀
  let Φ : CertV p n →ₗ[ZMod p] V := Fintype.linearCombination (ZMod p) φ
  have hΦ : ∀ c, Φ c = ∑ t, c t • φ t := fun c => Fintype.linearCombination_apply _ _ _
  have hq : ∀ i < es.length, es.getD i ([], []) ∈ es := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  -- intertwining of the generators
  have hgen : ∀ i < es.length, ∀ v,
      Φ (certMat p n (es.getD i ([], [])).1 *ᵥ v) = b i (Φ v) := by
    intro i hi v
    have hlin : Φ ∘ₗ mulVecLin (certMat p n (es.getD i ([], [])).1) =
        (b i : V →ₗ[ZMod p] V) ∘ₗ Φ := by
      refine (Pi.basisFun (ZMod p) (Fin n)).ext fun t => ?_
      simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, mulVecLin_apply,
        LinearEquiv.coe_coe, mulVec_single_one]
      rw [hΦ, Fintype.linearCombination_apply_single, one_smul, ← hint i hi t]
      rfl
    exact congrArg (fun f => f v) hlin
  -- intertwining of words
  have hword : ∀ w : List ℕ, (∀ i ∈ w, i < es.length) → ∀ v,
      Φ (certWordElem p n es w v) = certBWord b w (Φ v) := by
    intro w
    induction w with
    | nil => intro _ v; rfl
    | cons i w ih =>
      intro hw' v
      have hi : i < es.length := hw' i (by simp)
      have ih' := ih (fun j hj => hw' j (by simp [hj])) v
      change Φ ((certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 *
        certWordElem p n es w) v) = (b i * certBWord b w) (Φ v)
      rw [mul_apply_eq_comp, mul_apply_eq_comp, certEquiv_apply (hes _ (hq i hi)),
        hgen i hi, ih']
  have hcomb : ∀ comb ∈ combos, ∀ v, Φ v = 0 → Φ (certCombLin p n es comb v) = 0 := by
    intro comb hcomb v hv
    rw [certCombLin_apply, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨cw, hcw, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, map_smul]
    rw [hword cw.2 (hw comb hcomb cw hcw) v, hv, map_zero, smul_zero]
  -- injectivity
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    funext t
    have hct : combos.getD t [] ∈ combos ∨ combos.getD t [] = [] := by
      by_cases ht : (t : ℕ) < combos.length
      · left; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
      · right; rw [List.getD_eq_default _ _ (by omega)]
    have h0 : Φ (certCombLin p n es (combos.getD t []) v) = 0 := by
      rcases hct with hct | hct
      · exact hcomb _ hct v hv
      · rw [hct]; simp [certCombLin]
    rw [hunit t v, map_smul, hΦ] at h0
    have h1 : ∑ s, e₀ s • φ s = φ ⟨0, hn⟩ := by
      rw [he₀, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro s _ hs; rw [Pi.single_eq_of_ne hs, zero_smul]
      · simp
    rw [h1] at h0
    exact (smul_eq_zero.mp h0).resolve_right hφ0
  have hdim : Module.finrank (ZMod p) (CertV p n) = Module.finrank (ZMod p) V := by
    rw [Module.finrank_fin_fun, hfr]
  let e : CertV p n ≃ₗ[ZMod p] V := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ c, e c = Φ c := fun c => rfl
  have hconj : ∀ i < es.length, conjEquiv e.symm (b i) =
      certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 := by
    intro i hi
    refine LinearEquiv.ext fun x => ?_
    rw [conjEquiv_apply, LinearEquiv.symm_symm, certEquiv_apply (hes _ (hq i hi)),
      LinearEquiv.symm_apply_eq, he, he, hgen i hi]
  refine ⟨e, fun c => (he c).trans (hΦ c), hconj, ?_, ?_⟩
  · rw [MonoidHom.map_closure]
    congr 1
    ext g
    constructor
    · rintro ⟨h, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨es.getD i ([], []), hq i hi, hconj i hi⟩
    · rintro ⟨q, hqes, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqes
      refine ⟨b i, ⟨i, hi, rfl⟩, ?_⟩
      have := hconj i hi
      rw [List.getD_eq_getElem _ _ hi] at this
      exact this
  · intro g hg
    set g' := conjEquiv e.symm g with hg'
    -- `g'` commutes with the explicit generators, words and combinations
    have hcg : ∀ i < es.length,
        g' * certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 =
          certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 * g' := by
      intro i hi
      rw [← hconj i hi, hg', ← map_mul, ← map_mul, hg i hi]
    have hcw : ∀ w : List ℕ, (∀ i ∈ w, i < es.length) →
        g' * certWordElem p n es w = certWordElem p n es w * g' := by
      intro w
      induction w with
      | nil => intro _; simp [certWordElem]
      | cons i w ih =>
        intro hw'
        have hi : i < es.length := hw' i (by simp)
        have ih' := ih fun j hj => hw' j (by simp [hj])
        change g' * (certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 *
          certWordElem p n es w) = (certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 *
          certWordElem p n es w) * g'
        rw [← mul_assoc, hcg i hi, mul_assoc, ih', mul_assoc]
    have hcl : ∀ t : Fin n, ∀ v, g' (certCombLin p n es (combos.getD t []) v) =
        certCombLin p n es (combos.getD t []) (g' v) := by
      intro t v
      have hwt : ∀ cw ∈ combos.getD t [], ∀ i ∈ cw.2, i < es.length := by
        intro cw hcw
        by_cases ht : (t : ℕ) < combos.length
        · rw [List.getD_eq_getElem _ _ ht] at hcw
          exact hw _ (List.getElem_mem ht) cw hcw
        · rw [List.getD_eq_default _ _ (by omega)] at hcw
          simp at hcw
      rw [certCombLin_apply, certCombLin_apply, map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun cw hcw' => ?_
      simp only [Function.comp_apply, map_smul]
      congr 1
      rw [← mul_apply_eq_comp, hcw cw.2 (hwt cw hcw'), mul_apply_eq_comp]
    -- `g'` is the scalar `c = (g' e₀)₀`
    set c : ZMod p := g' e₀ ⟨0, hn⟩
    have hge₀ : g' e₀ = c • e₀ := by
      have := hcl ⟨0, hn⟩ e₀
      rw [hunit, hunit, he₀, Pi.single_eq_same, one_smul] at this
      exact this
    have hg'v : ∀ v, g' v = c • v := by
      intro v
      funext t
      have := hcl t v
      rw [hunit, hunit, map_smul, hge₀, smul_smul] at this
      have hne : e₀ ≠ 0 := by
        rw [he₀]
        exact fun h => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun h ⟨0, hn⟩))
      have h' := smul_left_injective (ZMod p) hne this
      rw [Pi.smul_apply, smul_eq_mul, ← h', mul_comm]
    refine ⟨c, fun v => ?_⟩
    have hgv : g v = e (g' (e.symm v)) := by
      simp only [hg', conjEquiv_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    rw [hgv, hg'v, map_smul, LinearEquiv.apply_symm_apply]

end Identify

end ShortestVectorLIP.HM16
