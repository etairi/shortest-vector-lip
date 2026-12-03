import ShortestVectorLIP.Groups.HM16.Seress.SpanCert
import ShortestVectorLIP.Groups.HM16.Seress.Chain

/-!
# Enumerated linear groups and a stabilizer-chain bound for their normalizers (M5, WS5)

Kernel-checkable tools for the order bound `|N_{GL(4,5)}(N)| ≤ 46080` behind [HP16, Theorem 5.9(3)]
(`Symplectic/Q5Cert.lean`). The explicit group `E = certGroup p n es ≤ GL(𝔽_p^n)`
(`Cert/Normalizer.lean`) is enumerated by a list `L` of matrices: `certClosedCheck` checks on the
codes of the basis vectors that `L` contains the identity and is closed under left
multiplication by the generators and their inverses; then every element of `E` acts by a matrix
of `L` (`certClosed_spec`).

For the conjugation action of `N(E)` on `E` with chain points the first `m` generators
`b_k` (involutions with `b_k b_l = ± b_l b_k`), the stabilizer-chain bound
(`Seress/Chain.lean`) gives `|N(E)| ≤ ∏_k |C_k| · |C_{N(E)}(b₀, …, b_{m-1})|`, where `C_k` is
the set of elements of `E` other than `±1` with square `1` and the same signs against
`b₀, …, b_{k-1}` as `b_k`. The sets `C_k` are counted on `L` (`certChainCond`,
`certChain_card_le`).
-/

namespace ShortestVectorLIP.HM16

open Matrix

section Enum

variable (p n : ℕ)

/-- The codes of the images of the basis vectors under the matrix `M`. -/
def certKey (M : List (List ℕ)) : List ℕ := (List.range n).map fun i => certMulVec p n M (p ^ i)

/-- The codes of the images of the basis vectors under the product `A M`. -/
def certKeyComp (A M : List (List ℕ)) : List ℕ :=
  (List.range n).map fun i => certMulVec p n A (certMulVec p n M (p ^ i))

/-- `L` (with the identity matrix `Imat`) is closed under left multiplication by the generators
of `es` and their inverses, checked on the codes of the basis vectors. -/
def certClosedCheck (es : List (List (List ℕ) × List (List ℕ))) (L : List (List (List ℕ)))
    (Imat : List (List ℕ)) : Bool :=
  L.all (certShape n) && es.all (fun q => certInvCheck p n q.1 q.2) &&
  decide (certKey p n Imat ∈ L.map (certKey p n)) &&
  es.all fun q => L.all fun M => decide (certKeyComp p n q.1 M ∈ L.map (certKey p n)) &&
    decide (certKeyComp p n q.2 M ∈ L.map (certKey p n))

/-- The sign `ε ∈ {1, -1}` on a code (`negI` is the matrix of `-1`). -/
def certEps (negI : List (List ℕ)) (e : Bool) (x : ℕ) : ℕ :=
  if e then certMulVec p n negI x else x

/-- The chain condition at level `k`: `M ≠ ±1`, `M² = 1` and `M b_l = ε_{kl} b_l M` for
`l < k`, where `b_l` is the first matrix of the `l`-th pair of `es`. -/
def certChainCond (es : List (List (List ℕ) × List (List ℕ))) (Imat negI : List (List ℕ))
    (eps : ℕ → ℕ → Bool) (k : ℕ) (M : List (List ℕ)) : Bool :=
  (certKey p n M != certKey p n Imat) && (certKey p n M != certKey p n negI) &&
  (List.range n).all (fun i => certMulVec p n M (certMulVec p n M (p ^ i)) == p ^ i) &&
  (List.range k).all fun l => (List.range n).all fun i =>
    certMulVec p n M (certMulVec p n (es.getD l ([], [])).1 (p ^ i)) ==
      certEps p n negI (eps k l) (certMulVec p n (es.getD l ([], [])).1
        (certMulVec p n M (p ^ i)))

variable {p n}

theorem certEquiv_symm_apply {A B : List (List ℕ)} (h : certInvCheck p n A B = true)
    (v : CertV p n) : (certEquiv p n A B).symm v = certMat p n B *ᵥ v := by
  rw [certEquiv, dite_eq_left h]
  rfl

variable [NeZero p]

/-- A linear map acting on the basis codes like the matrix `M` is `M`. -/
theorem certRep_of_codes (hp : 1 < p) {M : List (List ℕ)} (hM : certShape n M = true)
    (f : CertV p n →ₗ[ZMod p] CertV p n)
    (h : ∀ i < n, f (certVec p n (p ^ i)) = certVec p n (certMulVec p n M (p ^ i))) :
    ∀ v, f v = certMat p n M *ᵥ v := by
  have hf : f = mulVecLin (certMat p n M) := by
    refine certLin_ext fun i => ?_
    rw [mulVecLin_apply, ← certVec_pow hp, h i i.2, (certMulVec_spec p n M hM _).2]
  intro v
  rw [hf]
  rfl

theorem certRep_code {M : List (List ℕ)} (hM : certShape n M = true)
    {f : CertV p n → CertV p n} (hf : ∀ v, f v = certMat p n M *ᵥ v) (x : ℕ) :
    f (certVec p n x) = certVec p n (certMulVec p n M x) := by
  rw [hf, (certMulVec_spec p n M hM x).2]

omit [NeZero p] in
theorem certKey_eq_iff {M M' : List (List ℕ)} :
    certKey p n M = certKey p n M' ↔
      ∀ i < n, certMulVec p n M (p ^ i) = certMulVec p n M' (p ^ i) := by
  rw [certKey, certKey, List.map_inj_left]
  simp only [List.mem_range]

omit [NeZero p] in
theorem certKey_eq_comp_iff {M A M' : List (List ℕ)} :
    certKey p n M = certKeyComp p n A M' ↔
      ∀ i < n, certMulVec p n M (p ^ i) = certMulVec p n A (certMulVec p n M' (p ^ i)) := by
  rw [certKey, certKeyComp, List.map_inj_left]
  simp only [List.mem_range]

/-- Matrices with the same key act equally. -/
theorem certMat_eq_of_key (hp : 1 < p) {M M' : List (List ℕ)} (hM : certShape n M = true)
    (hM' : certShape n M' = true) (h : certKey p n M = certKey p n M') :
    ∀ v, certMat p n M *ᵥ v = certMat p n M' *ᵥ v := by
  refine certRep_of_codes hp hM' (mulVecLin (certMat p n M)) fun i hi => ?_
  rw [mulVecLin_apply, ← (certMulVec_spec p n M hM _).2, certKey_eq_iff.mp h i hi]

/-- Matrices acting equally have the same key. -/
theorem certKey_eq_of_mat {M M' : List (List ℕ)} (hM : certShape n M = true)
    (hM' : certShape n M' = true) (h : ∀ v, certMat p n M *ᵥ v = certMat p n M' *ᵥ v) :
    certKey p n M = certKey p n M' := by
  refine certKey_eq_iff.mpr fun i hi => certVec_injOn p n _ _ (certMulVec_spec p n M hM _).1
    (certMulVec_spec p n M' hM' _).1 ?_
  rw [(certMulVec_spec p n M hM _).2, (certMulVec_spec p n M' hM' _).2, h]

/-- **Enumeration**: if `certClosedCheck` passes, every element of `certGroup p n es` acts by a
matrix of `L`. -/
theorem certClosed_spec (hp : 1 < p) {es : List (List (List ℕ) × List (List ℕ))}
    {L : List (List (List ℕ))} {Imat : List (List ℕ)} (h : certClosedCheck p n es L Imat = true)
    (hIs : certShape n Imat = true) (hI : ∀ v, certMat p n Imat *ᵥ v = v) :
    ∀ f ∈ certGroup p n es, ∃ M ∈ L, ∀ v, f v = certMat p n M *ᵥ v := by
  simp only [certClosedCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hLs, hes⟩, hId⟩, hcl⟩ := h
  intro f hf
  induction hf using Subgroup.closure_induction_left with
  | one =>
    obtain ⟨M, hML, hMk⟩ := List.mem_map.mp hId
    refine ⟨M, hML, fun v => ?_⟩
    rw [certMat_eq_of_key hp (hLs M hML) hIs hMk, hI]
    rfl
  | mul_left x hx y _ ih =>
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨M, hML, hM⟩ := ih
    obtain ⟨M', hM'L, hM'k⟩ := List.mem_map.mp (hcl q hq M hML).1
    have hinv := hes q hq
    have hqs := (certInvCheck_spec hinv).2.1
    refine ⟨M', hM'L, certRep_of_codes hp (hLs M' hM'L)
      ((certEquiv p n q.1 q.2 * y : CertV p n ≃ₗ[ZMod p] CertV p n) :
        CertV p n →ₗ[ZMod p] CertV p n) fun i hi => ?_⟩
    rw [LinearEquiv.coe_coe, mul_apply_eq_comp, certRep_code (hLs M hML) hM,
      certEquiv_apply hinv, ← (certMulVec_spec p n _ hqs _).2,
      certKey_eq_comp_iff.mp hM'k i hi]
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨M, hML, hM⟩ := ih
    obtain ⟨M', hM'L, hM'k⟩ := List.mem_map.mp (hcl q hq M hML).2
    have hinv := hes q hq
    have hqs := (certInvCheck_spec hinv).2.2.1
    refine ⟨M', hM'L, certRep_of_codes hp (hLs M' hM'L)
      (((certEquiv p n q.1 q.2)⁻¹ * y : CertV p n ≃ₗ[ZMod p] CertV p n) :
        CertV p n →ₗ[ZMod p] CertV p n) fun i hi => ?_⟩
    rw [LinearEquiv.coe_coe, mul_apply_eq_comp, certRep_code (hLs M hML) hM]
    change (certEquiv p n q.1 q.2).symm _ = _
    rw [certEquiv_symm_apply hinv, ← (certMulVec_spec p n _ hqs _).2,
      certKey_eq_comp_iff.mp hM'k i hi]

/-- The linear map of the sign `ε`: `-1` or `1`. -/
def certEpsMap (e : Bool) (v : CertV p n) : CertV p n := if e then -v else v

theorem certEps_spec {negI : List (List ℕ)} (hns : certShape n negI = true)
    (hneg : ∀ v, certMat p n negI *ᵥ v = -v) (e : Bool) {x : ℕ} (hx : x < p ^ n) :
    certEps p n negI e x < p ^ n ∧
      certVec p n (certEps p n negI e x) = certEpsMap e (certVec p n x) := by
  cases e
  · exact ⟨hx, rfl⟩
  · refine ⟨(certMulVec_spec p n negI hns x).1, ?_⟩
    change certVec p n (certMulVec p n negI x) = -certVec p n x
    rw [(certMulVec_spec p n negI hns x).2, hneg]

omit [NeZero p] in
theorem certEpsMap_map (g : CertV p n ≃ₗ[ZMod p] CertV p n) (e : Bool) (v : CertV p n) :
    g (certEpsMap e v) = certEpsMap e (g v) := by
  cases e
  · rfl
  · exact map_neg g v

/-- **The stabilizer-chain bound** for `N(E)`, `E = certGroup p n es`, with chain points the first
`m` generators. -/
theorem certChain_card_le (hp : 1 < p) {es : List (List (List ℕ) × List (List ℕ))}
    {L : List (List (List ℕ))} {Imat negI : List (List ℕ)} {eps : ℕ → ℕ → Bool} {m : ℕ}
    (hcl : certClosedCheck p n es L Imat = true) (hIs : certShape n Imat = true)
    (hI : ∀ v, certMat p n Imat *ᵥ v = v) (hns : certShape n negI = true)
    (hneg : ∀ v, certMat p n negI *ᵥ v = -v) (hm : m ≤ es.length)
    (hrel : ∀ k < m, certChainCond p n es Imat negI eps k (es.getD k ([], [])).1 = true) :
    Nat.card (Subgroup.normalizer (certGroup p n es : Set (CertV p n ≃ₗ[ZMod p] CertV p n))) ≤
      (∏ k ∈ Finset.range m, (L.filter (certChainCond p n es Imat negI eps k)).length) *
      Nat.card {g : CertV p n ≃ₗ[ZMod p] CertV p n // g ∈ Subgroup.normalizer
          (certGroup p n es : Set (CertV p n ≃ₗ[ZMod p] CertV p n)) ∧
        ∀ l < m, g * certEquiv p n (es.getD l ([], [])).1 (es.getD l ([], [])).2 * g⁻¹ =
          certEquiv p n (es.getD l ([], [])).1 (es.getD l ([], [])).2} := by
  set N := Subgroup.normalizer (certGroup p n es : Set (CertV p n ≃ₗ[ZMod p] CertV p n))
  set b : ℕ → CertV p n ≃ₗ[ZMod p] CertV p n :=
    fun l => certEquiv p n (es.getD l ([], [])).1 (es.getD l ([], [])).2 with hb
  have hcl' := hcl
  simp only [certClosedCheck, Bool.and_eq_true, List.all_eq_true] at hcl'
  have hLs := hcl'.1.1.1
  have hes := hcl'.1.1.2
  have hq : ∀ l < es.length, es.getD l ([], []) ∈ es := fun l hl => by
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  have hinv : ∀ l < m, certInvCheck p n (es.getD l ([], [])).1 (es.getD l ([], [])).2 = true :=
    fun l hl => hes _ (hq l (by omega))
  have hBs : ∀ l < m, certShape n (es.getD l ([], [])).1 = true :=
    fun l hl => (certInvCheck_spec (hinv l hl)).2.1
  have hbM : ∀ l < m, ∀ v, b l v = certMat p n (es.getD l ([], [])).1 *ᵥ v :=
    fun l hl v => certEquiv_apply (hinv l hl) v
  have hbmem : ∀ l < m, b l ∈ certGroup p n es := fun l hl =>
    Subgroup.subset_closure ⟨_, hq l (by omega), rfl⟩
  set C : ℕ → Set (CertV p n ≃ₗ[ZMod p] CertV p n) := fun k =>
    {f | ∃ M ∈ L.filter (certChainCond p n es Imat negI eps k), ∀ v, f v = certMat p n M *ᵥ v}
  -- `|C k|` is at most the number of matrices satisfying the condition
  have hCcard : ∀ k, Nat.card (C k) ≤ (L.filter (certChainCond p n es Imat negI eps k)).length := by
    intro k
    classical
    let φ : C k → (L.filter (certChainCond p n es Imat negI eps k)).toFinset :=
      fun f => ⟨f.2.choose, List.mem_toFinset.mpr f.2.choose_spec.1⟩
    have hφ : Function.Injective φ := by
      intro f f' hff
      have h1 := f.2.choose_spec.2
      have h2 := f'.2.choose_spec.2
      have he : f.2.choose = f'.2.choose := congrArg Subtype.val hff
      refine Subtype.ext (LinearEquiv.ext fun v => ?_)
      rw [h1, h2, he]
    refine (Nat.card_le_card_of_injective φ hφ).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact List.toFinset_card_le _
  refine (seress_card_le_conj_chain N b C m ?_).trans
    (Nat.mul_le_mul_right _ (Finset.prod_le_prod fun k _ => hCcard k))
  intro k hk g hg hfix
  have hgN := Subgroup.mem_normalizer_iff.mp hg
  set f := g * b k * g⁻¹ with hfdef
  obtain ⟨M, hML, hM⟩ := certClosed_spec hp hcl hIs hI f ((hgN (b k)).mp (hbmem k hk))
  have hMs := hLs M hML
  have hrk := hrel k hk
  simp only [certChainCond, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hrk
  obtain ⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩ := hrk
  -- `b k = g⁻¹ f g`
  have hbk : ∀ v, b k v = g⁻¹ (f (g v)) := fun v => by
    change b k v = g.symm (g (b k (g.symm (g v))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨M, List.mem_filter.mpr ⟨hML, ?_⟩, hM⟩
  simp only [certChainCond, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  refine ⟨⟨⟨fun hk1 => hr1 ?_, fun hk2 => hr2 ?_⟩, fun i hi => ?_⟩, fun l hl i hi => ?_⟩
  · -- `f ≠ 1`
    refine certKey_eq_of_mat (hBs k hk) hIs fun v => ?_
    rw [← hbM k hk, hI, hbk, hM, certMat_eq_of_key hp hMs hIs hk1, hI]
    exact g.symm_apply_apply v
  · -- `f ≠ -1`
    refine certKey_eq_of_mat (hBs k hk) hns fun v => ?_
    rw [← hbM k hk, hneg, hbk, hM, certMat_eq_of_key hp hMs hns hk2, hneg, map_neg]
    change -(g.symm (g v)) = -v
    rw [LinearEquiv.symm_apply_apply]
  · -- `f² = 1`
    have hbb : ∀ v, b k (b k v) = v := by
      have := certRep_of_codes hp hIs (((b k * b k) : CertV p n ≃ₗ[ZMod p] CertV p n) :
        CertV p n →ₗ[ZMod p] CertV p n) fun j hj => by
          rw [LinearEquiv.coe_coe, mul_apply_eq_comp, certRep_code (hBs k hk) (hbM k hk),
            certRep_code (hBs k hk) (hbM k hk), hr3 j hj, (certMulVec_spec p n _ hIs _).2,
            hI]
      intro v
      exact (this v).trans (hI v)
    have hff : f (f (certVec p n (p ^ i))) = certVec p n (p ^ i) := by
      change g (b k (g.symm (g (b k (g.symm _))))) = _
      rw [LinearEquiv.symm_apply_apply, hbb, LinearEquiv.apply_symm_apply]
    refine certVec_injOn p n _ _ (certMulVec_spec p n M hMs _).1
      (Nat.pow_lt_pow_right hp hi) ?_
    rw [← certRep_code hMs hM, ← certRep_code hMs hM, hff]
  · -- the signs against the earlier chain points
    have hlm : l < m := by omega
    set e := eps k l
    -- `b k b l = ε b l b k`
    have hrel' : ∀ v, b k (b l v) = certEpsMap e (b l (b k v)) := by
      have hlin : ((b l).trans (b k) : CertV p n ≃ₗ[ZMod p] CertV p n).toLinearMap =
          (if e then -LinearMap.id else LinearMap.id) ∘ₗ ((b k).trans (b l)).toLinearMap := by
        refine certLin_ext fun j => ?_
        rw [← certVec_pow hp]
        simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.comp_apply]
        rw [certRep_code (hBs l hlm) (hbM l hlm), certRep_code (hBs k hk) (hbM k hk),
          certRep_code (hBs k hk) (hbM k hk), certRep_code (hBs l hlm) (hbM l hlm),
          hr4 l hl j j.2, (certEps_spec hns hneg e (certMulVec_spec p n _ (hBs l hlm) _).1).2]
        cases e <;> rfl
      intro v
      have := congrArg (fun φ => φ v) hlin
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearMap.comp_apply] at this
      rw [this]
      cases e <;> rfl
    have hgl : ∀ v, g (b l v) = b l (g v) := fun v => by
      have := congrArg (fun φ => φ (g v)) (hfix l hl)
      change g (b l (g.symm (g v))) = b l (g v) at this
      rwa [LinearEquiv.symm_apply_apply] at this
    have hgl' : ∀ v, g.symm (b l v) = b l (g.symm v) := fun v => by
      rw [LinearEquiv.symm_apply_eq, hgl, LinearEquiv.apply_symm_apply]
    have hfl : ∀ v, f (b l v) = certEpsMap e (b l (f v)) := fun v => by
      change g (b k (g.symm (b l v))) = certEpsMap e (b l (g (b k (g.symm v))))
      rw [hgl', hrel', certEpsMap_map, hgl]
    have hlt := (certMulVec_spec p n _ (hBs l hlm) (certMulVec p n M (p ^ i))).1
    refine certVec_injOn p n _ _ (certMulVec_spec p n M hMs _).1
      (certEps_spec hns hneg e hlt).1 ?_
    rw [(certEps_spec hns hneg e hlt).2, ← certRep_code hMs hM, ← certRep_code (hBs l hlm)
      (hbM l hlm), hfl, certRep_code hMs hM, certRep_code (hBs l hlm) (hbM l hlm)]

end Enum

end ShortestVectorLIP.HM16
