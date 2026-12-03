import ShortestVectorLIP.Groups.HM16.Seress.SpanCert

/-!
# Identifying an abstract linear group with an explicit one: block version

The variant of `Seress/SpanCert.lean` for an explicit group `E ≤ GL(𝔽_p^n)` whose commutant is
larger than the scalars: the case `(p^a, e) = (4, 3)` of [Ser96, Theorem 2.1], where
`E = 3^{1+2} ≤ GL(3, 4) ≤ GL(6, 2)` has commutant `𝔽₄` (WS3b, plan `docs/notes/M5-plan.md`,
§3.4). Write `n = d m` and view `𝔽_p^n` as `m` blocks of size `d`. The kernel check
`certBlockCheck` confirms

* for every block `k`, a combination of words is the block unit `L_k` mapping block `k`
  identically onto block `0` and the other blocks to `0`;
* for every basis vector `e_b`, a word maps `e₀` to `e_b`.

Then `Φ : c ↦ ∑ c_t φ_t` is injective as soon as `φ₀, …, φ_{d-1}` are linearly independent
(`Φ(L_k c) = 0` for `c ∈ ker Φ`), and an automorphism of `V` commuting with the abstract
generators is determined by the image of `φ₀`, which lies in the span of `φ₀, …, φ_{d-1}`;
so there are at most `p^d - 1` of them (`certBlock_identify`).
-/

namespace ShortestVectorLIP.HM16

open Matrix

section Block

variable (p n d m : ℕ)

/-- The block check: `combos[k]` is the block unit `L_k` (`e_s ↦ e_{s mod d}` if `s` lies in
block `k`, else `0`), and `orbit[b]` is a word mapping `e₀` to `e_b`. -/
def certBlockCheck (es : List (List (List ℕ) × List (List ℕ)))
    (combos : List (List (ℕ × List ℕ))) (orbit : List (List ℕ)) : Bool :=
  decide (1 < p) && decide (0 < d) && decide (0 < n) && decide (n = d * m) &&
  es.all (fun q => certInvCheck p n q.1 q.2) &&
  combos.all (fun comb => comb.all fun cw => cw.2.all fun i => decide (i < es.length)) &&
  orbit.all (fun w => w.all fun i => decide (i < es.length)) &&
  ((List.range m).all fun k => (List.range n).all fun s =>
    certComb p n es (combos.getD k []) (p ^ s) == if s / d = k then p ^ (s % d) else 0) &&
  (List.range n).all fun b => certApplyWord p n es (orbit.getD b []) 1 == p ^ b

variable {p n d m}

theorem certBlock_lt {d m n k s : ℕ} (hdn : n = d * m) (hk : k < m) (hs : s < d) :
    d * k + s < n := by
  rw [hdn]
  calc d * k + s < d * k + d := by omega
    _ = d * (k + 1) := by ring
    _ ≤ d * m := Nat.mul_le_mul_left _ hk

theorem certBlock_div {d k s : ℕ} (hd : 0 < d) (hs : s < d) : (d * k + s) / d = k := by
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hs, add_zero]

/-- **Soundness of `certBlockCheck`.** -/
theorem certBlockCheck_spec {es : List (List (List ℕ) × List (List ℕ))}
    {combos : List (List (ℕ × List ℕ))} {orbit : List (List ℕ)}
    (h : certBlockCheck p n d m es combos orbit = true) :
    ∃ (_ : 1 < p) (_ : 0 < d) (hdn : n = d * m) (hn : 0 < n),
      (∀ q ∈ es, certInvCheck p n q.1 q.2 = true) ∧
      (∀ comb ∈ combos, ∀ cw ∈ comb, ∀ i ∈ cw.2, i < es.length) ∧
      (∀ w ∈ orbit, ∀ i ∈ w, i < es.length) ∧
      (∀ k (hk : k < m) (v : CertV p n) (s : Fin n),
        certCombLin p n es (combos.getD k []) v s =
          if hs : (s : ℕ) < d then v ⟨d * k + s, certBlock_lt hdn hk hs⟩ else 0) ∧
      ∀ b : Fin n,
        certWordElem p n es (orbit.getD b []) (Pi.single ⟨0, hn⟩ 1) = Pi.single b 1 := by
  simp only [certBlockCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hd⟩, hn⟩, hdn⟩, hes⟩, hw⟩, hwo⟩, hunit⟩, horb⟩ := h
  have : NeZero p := ⟨by omega⟩
  refine ⟨hp, hd, hdn, hn, hes, hw, hwo, fun k hk => ?_, fun b => ?_⟩
  · have hwk : ∀ cw ∈ combos.getD k [], ∀ i ∈ cw.2, i < es.length := by
      intro cw hcw
      by_cases hk' : k < combos.length
      · rw [List.getD_eq_getElem _ _ hk'] at hcw
        exact hw _ (List.getElem_mem hk') cw hcw
      · rw [List.getD_eq_default _ _ (by omega)] at hcw
        simp at hcw
    let R : CertV p n →ₗ[ZMod p] CertV p n := LinearMap.pi fun s : Fin n =>
      if hs : (s : ℕ) < d then LinearMap.proj ⟨d * k + s, certBlock_lt hdn hk hs⟩ else 0
    have hR : ∀ v s, R v s =
        if hs : (s : ℕ) < d then v ⟨d * k + s, certBlock_lt hdn hk hs⟩ else 0 := by
      intro v s
      simp only [R, LinearMap.pi_apply]
      split_ifs <;> rfl
    have hlin : certCombLin p n es (combos.getD k []) = R := by
      refine certLin_ext fun t => ?_
      have hlt : p ^ (t : ℕ) < p ^ n := Nat.pow_lt_pow_right hp t.2
      rw [← certVec_pow hp, ← (certComb_spec hes _ hwk _ hlt).2, hunit k hk t t.2,
        certVec_pow hp]
      funext s
      rw [hR]
      have htd := Nat.div_add_mod (t : ℕ) d
      have htm := Nat.mod_lt (t : ℕ) hd
      by_cases ht : (t : ℕ) / d = k
      · have hmod : (t : ℕ) % d < n := lt_of_le_of_lt (Nat.mod_le _ _) t.2
        rw [ht] at htd
        rw [ite_eq_left ht,
          show p ^ ((t : ℕ) % d) = p ^ ((⟨(t : ℕ) % d, hmod⟩ : Fin n) : ℕ) from rfl,
          certVec_pow hp]
        by_cases hs : (s : ℕ) < d
        · rw [dite_eq_left hs, Pi.single_apply, Pi.single_apply]
          congr 1
          apply propext
          rw [Fin.ext_iff, Fin.ext_iff]
          constructor
          · intro h; simp only at h ⊢; omega
          · intro h; simp only at h ⊢; omega
        · rw [dite_eq_right hs, Pi.single_apply, ite_eq_right]
          intro h
          rw [Fin.ext_iff] at h
          simp only at h
          omega
      · rw [ite_eq_right ht, certVec_zero]
        by_cases hs : (s : ℕ) < d
        · rw [dite_eq_left hs, Pi.single_apply, ite_eq_right, Pi.zero_apply]
          intro h
          rw [Fin.ext_iff] at h
          simp only at h
          exact ht (by rw [← h, certBlock_div hd hs])
        · rw [dite_eq_right hs, Pi.zero_apply]
    intro v s
    rw [hlin, hR]
  · have hwb : ∀ i ∈ orbit.getD b [], i < es.length := by
      intro i hi
      by_cases hb' : (b : ℕ) < orbit.length
      · rw [List.getD_eq_getElem _ _ hb'] at hi
        exact hwo _ (List.getElem_mem hb') i hi
      · rw [List.getD_eq_default _ _ (by omega)] at hi
        simp at hi
    rw [← certVec_one hp hn, (certWordElem_spec hes _ hwb).2, horb b b.2, certVec_pow hp]

end Block

section Identify

variable {p n d m : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- **Identification, block version.** As `certSpan_identify`, with `certBlockCheck` and the
linear independence of `φ₀, …, φ_{d-1}`; every set of automorphisms of `V` commuting with all
`bᵢ` has at most as many elements as there are nonzero vectors in `𝔽_p^d`. -/
theorem certBlock_identify [Fact p.Prime] [FiniteDimensional (ZMod p) V]
    (hfr : Module.finrank (ZMod p) V = n)
    {es : List (List (List ℕ) × List (List ℕ))} {combos : List (List (ℕ × List ℕ))}
    {orbit : List (List ℕ)} (hblk : certBlockCheck p n d m es combos orbit = true)
    (b : ℕ → V ≃ₗ[ZMod p] V) (φ : Fin n → V) (hdle : d ≤ n)
    (hind : LinearIndependent (ZMod p) fun r : Fin d => φ (Fin.castLE hdle r))
    (hint : ∀ i < es.length, ∀ t : Fin n,
      ∑ s, certMat p n (es.getD i ([], [])).1 s t • φ s = b i (φ t)) :
    ∃ e : CertV p n ≃ₗ[ZMod p] V, (∀ c, e c = ∑ t, c t • φ t) ∧
      (∀ i < es.length, conjEquiv e.symm (b i) =
        certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2) ∧
      (Subgroup.closure {g | ∃ i < es.length, g = b i}).map (conjEquiv e.symm).toMonoidHom =
        certGroup p n es ∧
      ∀ P : (V ≃ₗ[ZMod p] V) → Prop, (∀ g, P g → ∀ i < es.length, g * b i = b i * g) →
        Nat.card {g // P g} ≤ Nat.card {f : Fin d → ZMod p // f ≠ 0} := by
  obtain ⟨hp1, hd0, hdn, hn, hes, hw, hwo, hunit, horb⟩ := certBlockCheck_spec hblk
  have : NeZero p := ⟨by omega⟩
  set e₀ : CertV p n := Pi.single (⟨0, hn⟩ : Fin n) 1 with he₀
  let Φ : CertV p n →ₗ[ZMod p] V := Fintype.linearCombination (ZMod p) φ
  have hΦ : ∀ c, Φ c = ∑ t, c t • φ t := fun c => Fintype.linearCombination_apply _ _ _
  have hq : ∀ i < es.length, es.getD i ([], []) ∈ es := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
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
  have hcombs : ∀ k, ∀ cw ∈ combos.getD k [], ∀ i ∈ cw.2, i < es.length := by
    intro k cw hcw
    by_cases hk' : k < combos.length
    · rw [List.getD_eq_getElem _ _ hk'] at hcw
      exact hw _ (List.getElem_mem hk') cw hcw
    · rw [List.getD_eq_default _ _ (by omega)] at hcw
      simp at hcw
  have hcomb : ∀ k v, Φ v = 0 → Φ (certCombLin p n es (combos.getD k []) v) = 0 := by
    intro k v hv
    rw [certCombLin_apply, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨cw, hcw, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, map_smul]
    rw [hword cw.2 (hcombs k cw hcw) v, hv, map_zero, smul_zero]
  -- injectivity
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hblock : ∀ k (hk : k < m) (r : Fin d), v ⟨d * k + r, certBlock_lt hdn hk r.2⟩ = 0 := by
      intro k hk
      have h0 := hcomb k v hv
      rw [hΦ] at h0
      have hsum : ∑ t : Fin n, (certCombLin p n es (combos.getD k []) v) t • φ t =
          ∑ r : Fin d, v ⟨d * k + r, certBlock_lt hdn hk r.2⟩ • φ (Fin.castLE hdle r) := by
        refine (Fintype.sum_of_injective (Fin.castLE hdle) (Fin.castLE_injective hdle) _ _
          (fun t ht => ?_) (fun r => ?_)).symm
        · rw [hunit k hk v t, dite_eq_right, zero_smul]
          intro hts
          exact ht ⟨⟨t, hts⟩, rfl⟩
        · rw [hunit k hk v]
          simp [r.2]
      rw [hsum] at h0
      exact Fintype.linearIndependent_iff.mp hind _ h0
    funext t
    have hk : (t : ℕ) / d < m := by
      rw [Nat.div_lt_iff_lt_mul hd0, mul_comm, ← hdn]; exact t.2
    have := hblock ((t : ℕ) / d) hk ⟨(t : ℕ) % d, Nat.mod_lt _ hd0⟩
    rwa [show (⟨d * ((t : ℕ) / d) + (t : ℕ) % d, _⟩ : Fin n) = t from
      Fin.ext (Nat.div_add_mod _ _)] at this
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
  · intro P hP
    -- commutation of the conjugates with words and combinations
    have hcw : ∀ g, P g → ∀ w : List ℕ, (∀ i ∈ w, i < es.length) →
        conjEquiv e.symm g * certWordElem p n es w =
          certWordElem p n es w * conjEquiv e.symm g := by
      intro g hg w
      induction w with
      | nil => intro _; simp [certWordElem]
      | cons i w ih =>
        intro hw'
        have hi : i < es.length := hw' i (by simp)
        have ih' := ih fun j hj => hw' j (by simp [hj])
        have hci : conjEquiv e.symm g *
            certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 =
            certEquiv p n (es.getD i ([], [])).1 (es.getD i ([], [])).2 *
              conjEquiv e.symm g := by
          rw [← hconj i hi, ← map_mul, ← map_mul, hP g hg i hi]
        change conjEquiv e.symm g * (certEquiv p n (es.getD i ([], [])).1
          (es.getD i ([], [])).2 * certWordElem p n es w) = (certEquiv p n
          (es.getD i ([], [])).1 (es.getD i ([], [])).2 * certWordElem p n es w) *
          conjEquiv e.symm g
        rw [← mul_assoc, hci, mul_assoc, ih', mul_assoc]
    have hcl : ∀ g, P g → ∀ k v, conjEquiv e.symm g (certCombLin p n es (combos.getD k []) v) =
        certCombLin p n es (combos.getD k []) (conjEquiv e.symm g v) := by
      intro g hg k v
      rw [certCombLin_apply, certCombLin_apply, map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun cw hcw' => ?_
      simp only [Function.comp_apply, map_smul]
      congr 1
      rw [← mul_apply_eq_comp, hcw g hg cw.2 (hcombs k cw hcw'), mul_apply_eq_comp]
    -- the image of `e₀` lies in block `0`
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hdn; omega
      · exact h0
    have hblock0 : ∀ g, P g → ∀ s : Fin n, d ≤ s → conjEquiv e.symm g e₀ s = 0 := by
      intro g hg s hs
      have h1 : certCombLin p n es (combos.getD 0 []) e₀ = e₀ := by
        funext s'
        rw [hunit 0 hm0]
        split_ifs with hs'
        · congr 1
          exact Fin.ext (by simp)
        · rw [he₀, Pi.single_apply, ite_eq_right]
          intro h; rw [Fin.ext_iff] at h; simp only at h; omega
      rw [← h1, hcl g hg, hunit 0 hm0, dite_eq_right (by omega)]
    -- `g` is determined by the image of `e₀`
    have hdet : ∀ g g', P g → P g' → conjEquiv e.symm g e₀ = conjEquiv e.symm g' e₀ →
        g = g' := by
      intro g g' hg hg' h
      have hlin : (conjEquiv e.symm g : CertV p n →ₗ[ZMod p] CertV p n) =
          (conjEquiv e.symm g' : CertV p n →ₗ[ZMod p] CertV p n) := by
        refine certLin_ext fun t => ?_
        have hwt : ∀ i ∈ orbit.getD t [], i < es.length := by
          intro i hi
          by_cases ht' : (t : ℕ) < orbit.length
          · rw [List.getD_eq_getElem _ _ ht'] at hi
            exact hwo _ (List.getElem_mem ht') i hi
          · rw [List.getD_eq_default _ _ (by omega)] at hi
            simp at hi
        have key : ∀ g'', P g'' → conjEquiv e.symm g'' (certWordElem p n es (orbit.getD t []) e₀)
            = certWordElem p n es (orbit.getD t []) (conjEquiv e.symm g'' e₀) := fun g'' hg'' => by
          rw [← mul_apply_eq_comp, hcw g'' hg'' _ hwt, mul_apply_eq_comp]
        simp only [LinearEquiv.coe_coe]
        rw [← horb t, key g hg, key g' hg', h]
      exact (conjEquiv e.symm).injective (LinearEquiv.toLinearMap_injective hlin)
    let F : {g // P g} → {f : Fin d → ZMod p // f ≠ 0} := fun g =>
      ⟨fun r => conjEquiv e.symm g.1 e₀ (Fin.castLE hdle r), by
        intro h0
        have hz : conjEquiv e.symm g.1 e₀ = 0 := by
          funext s
          by_cases hs : (s : ℕ) < d
          · exact congrFun h0 ⟨s, hs⟩
          · exact hblock0 g.1 g.2 s (by omega)
        have : e₀ = 0 := (conjEquiv e.symm g.1).injective (hz.trans (map_zero _).symm)
        rw [he₀] at this
        exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun this ⟨0, hn⟩))⟩
    refine Nat.card_le_card_of_injective F fun g g' hgg' => Subtype.ext ?_
    refine hdet g.1 g'.1 g.2 g'.2 ?_
    funext s
    by_cases hs : (s : ℕ) < d
    · exact congrFun (congrArg Subtype.val hgg') ⟨s, hs⟩
    · rw [hblock0 g.1 g.2 s (by omega), hblock0 g'.1 g'.2 s (by omega)]

end Identify

end ShortestVectorLIP.HM16
