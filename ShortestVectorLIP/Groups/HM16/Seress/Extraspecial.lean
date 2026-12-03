import ShortestVectorLIP.Groups.HM16.Interfaces
import ShortestVectorLIP.Groups.HM16.Seress.Pairs
import ShortestVectorLIP.Groups.HM16.Seress.SpanCert

/-!
# The extraspecial group `B` of [Ser96, Lemma 2.2] for `p^a = 3`

For the computer-checked cases `(p^a, e) ∈ {(3, 4), (3, 8)}` of [Ser96, Theorem 2.1] (WS3b,
plan `docs/notes/M5-plan.md`, §3.4): from `D : SeressData p G` with `p^a = 3` we get `p = 3`,
`a = 1`, `dim V = e`, the field `K` is the prime field, `A = {1, -1}` (`SeressData.mem_A_iff`),
and `B` is an extraspecial 2-group with centre `{±1}` in the sense of `Seress/Pairs.lean`
(`SeressData.isSeressES2_B`) of order `2 e²`.

Also here: the transport of `SeressConclusion` along a conjugation that identifies `B` with an
explicit group (`seressConclusion_of_conj`), the size of the scalar centralizer over `𝔽₃`
(`seress_card_scalar_le_two`), and the fixed vectors used to build an adapted basis
(`seress_exists_fixed_step`, `seress_exists_fixed_Q`).
-/

namespace ShortestVectorLIP.HM16

/-! ### Transport -/

/-- **Transport along a conjugation.** If conjugation by `e⁻¹` maps `B ≤ GL(V)` onto an explicit
`E ≤ GL(𝔽_p^n)`, `|N(B)| ≤ U`, and every subgroup of `N(E)` satisfies `SeressConclusion` when
`|N(E)| ≤ U`, then so does every subgroup of `N(B)`. -/
theorem seressConclusion_of_conj {p n : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V]
    (e : CertV p n ≃ₗ[ZMod p] V) (B : Subgroup (V ≃ₗ[ZMod p] V))
    (E : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n))
    (hBE : B.map (conjEquiv e.symm).toMonoidHom = E) (U : ℕ)
    (hNB : Nat.card (Subgroup.normalizer (B : Set (V ≃ₗ[ZMod p] V))) ≤ U)
    (hcert : Nat.card (Subgroup.normalizer (E : Set (CertV p n ≃ₗ[ZMod p] CertV p n))) ≤ U →
      ∀ G' : Subgroup (CertV p n ≃ₗ[ZMod p] CertV p n),
        G' ≤ Subgroup.normalizer (E : Set (CertV p n ≃ₗ[ZMod p] CertV p n)) →
          SeressConclusion G')
    (G : Subgroup (V ≃ₗ[ZMod p] V)) (hG : G ≤ Subgroup.normalizer (B : Set (V ≃ₗ[ZMod p] V))) :
    SeressConclusion G := by
  have hN : (Subgroup.normalizer (B : Set (V ≃ₗ[ZMod p] V))).map (conjEquiv e.symm).toMonoidHom =
      Subgroup.normalizer (E : Set (CertV p n ≃ₗ[ZMod p] CertV p n)) := by
    rw [← hBE]
    exact Subgroup.map_equiv_normalizer_eq B (conjEquiv e.symm)
  have hcard : Nat.card (Subgroup.normalizer (E : Set (CertV p n ≃ₗ[ZMod p] CertV p n))) =
      Nat.card (Subgroup.normalizer (B : Set (V ≃ₗ[ZMod p] V))) := by
    rw [← hN]
    exact Subgroup.card_map_of_injective (conjEquiv e.symm).injective
  have h1 := hcert (hcard ▸ hNB) (G.map (conjEquiv e.symm).toMonoidHom)
    (by rw [← hN]; exact Subgroup.map_mono hG)
  have h2 := h1.map_conjEquiv e
  have hid : (G.map (conjEquiv e.symm).toMonoidHom).map (conjEquiv e).toMonoidHom = G := by
    rw [Subgroup.map_map]
    convert Subgroup.map_id G
    ext g x
    simp [conjEquiv_apply]
  rwa [hid] at h2

/-! ### Scalars over `𝔽₃` -/

section F3

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- `-1` as an element of `GL(V)`. -/
def seressNeg (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] : V ≃ₗ[ZMod 3] V :=
  LinearEquiv.neg (ZMod 3)

@[simp] theorem seressNeg_apply (v : V) : seressNeg V v = -v := rfl

theorem seress_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide

theorem seress_two_smul (v : V) : (2 : ZMod 3) • v = -v := by
  rw [seress_two_eq_neg_one, neg_one_smul]

theorem seress_three_add (v : V) : v + v + v = 0 := by
  have : ((1 + 1 + 1 : ZMod 3)) • v = 0 := by
    rw [show (1 + 1 + 1 : ZMod 3) = 0 by decide, zero_smul]
  rwa [add_smul, add_smul, one_smul] at this

theorem seress_eq_zero_of_add_self {v : V} (h : v + v = 0) : v = 0 := by
  have := seress_three_add v
  rwa [h, zero_add] at this

theorem seressInvol_neg [Nontrivial V] : SeressInvol (seressNeg V) where
  central g := LinearEquiv.ext fun v => by simp [mul_apply_eq_comp]
  sq := LinearEquiv.ext fun v => by simp [mul_apply_eq_comp]
  ne_one h := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 : -v = v := congrArg (fun g : V ≃ₗ[ZMod 3] V => g v) h
    exact hv (seress_eq_zero_of_add_self (by rw [← neg_add_cancel v, h1]))

theorem seress_eq_one_or_neg_of_scalar [Nontrivial V] {g : V ≃ₗ[ZMod 3] V} {c : ZMod 3}
    (h : ∀ v, g v = c • v) : g = 1 ∨ g = seressNeg V := by
  have hc : ∀ c' : ZMod 3, c' = 0 ∨ c' = 1 ∨ c' = 2 := by decide
  rcases hc c with rfl | rfl | rfl
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact absurd (g.injective ((h v).trans ((zero_smul _ v).trans g.map_zero.symm))) hv
  · left
    exact LinearEquiv.ext fun v => by simpa using h v
  · right
    exact LinearEquiv.ext fun v => by
      rw [h v, seressNeg_apply]
      exact seress_two_smul v

/-- **At most two scalars** in `GL(V)` over `𝔽₃`. -/
theorem seress_card_scalar_le_two [Nontrivial V] (P : (V ≃ₗ[ZMod 3] V) → Prop)
    (h : ∀ g, P g → ∃ c : ZMod 3, ∀ v, g v = c • v) : Nat.card {g // P g} ≤ 2 := by
  have hinj : Function.Injective fun g : {g // P g} =>
      (⟨g.1, by
        obtain ⟨c, hc⟩ := h g.1 g.2
        rcases seress_eq_one_or_neg_of_scalar hc with h' | h' <;> simp [h']⟩ :
        ({1, seressNeg V} : Set (V ≃ₗ[ZMod 3] V))) := fun a b hab => by
    simp only [Subtype.mk.injEq] at hab
    exact Subtype.ext hab
  calc Nat.card {g // P g} ≤ Nat.card ({1, seressNeg V} : Set (V ≃ₗ[ZMod 3] V)) :=
        Nat.card_le_card_of_injective _ hinj
    _ = ({1, seressNeg V} : Set (V ≃ₗ[ZMod 3] V)).ncard := rfl
    _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-! ### Fixed vectors -/

/-- If `x² = 1` and `y` anticommutes with `x`, both preserving `S ≠ 0`, then `x` fixes a nonzero
vector of `S`. -/
theorem seress_exists_fixed_step (S : Submodule (ZMod 3) V) (hS : ∃ v ∈ S, v ≠ 0)
    (x y : V ≃ₗ[ZMod 3] V) (hxS : ∀ v ∈ S, x v ∈ S) (hyS : ∀ v ∈ S, y v ∈ S)
    (hx2 : ∀ v, x (x v) = v) (hxy : ∀ v, x (y v) = -(y (x v))) :
    ∃ v ∈ S, v ≠ 0 ∧ x v = v := by
  obtain ⟨s, hs, hs0⟩ := hS
  by_cases h : s + x s = 0
  · have hxs : x s = -s := eq_neg_of_add_eq_zero_right h
    refine ⟨y s, hyS s hs, fun h0 => hs0 (y.injective (h0.trans y.map_zero.symm)), ?_⟩
    rw [hxy, hxs, map_neg, neg_neg]
  · refine ⟨s + x s, S.add_mem hs (hxS s hs), h, ?_⟩
    rw [map_add, hx2, add_comm]

/-- If `X² = Y² = -1` and `XY = -YX` (a quaternion pair over `𝔽₃`), both preserving `S ≠ 0`,
then `X + Y` fixes a nonzero vector of `S`. -/
theorem seress_exists_fixed_Q (S : Submodule (ZMod 3) V) (hS : ∃ v ∈ S, v ≠ 0)
    (X Y : V ≃ₗ[ZMod 3] V) (hXS : ∀ v ∈ S, X v ∈ S) (hYS : ∀ v ∈ S, Y v ∈ S)
    (hX2 : ∀ v, X (X v) = -v) (hY2 : ∀ v, Y (Y v) = -v) (hXY : ∀ v, X (Y v) = -(Y (X v))) :
    ∃ v ∈ S, v ≠ 0 ∧ X v + Y v = v := by
  obtain ⟨s, hs, hs0⟩ := hS
  by_cases h : s + (X s + Y s) = 0
  · have hYs : Y s = -s - X s := by
      rw [← sub_eq_zero, ← h]
      abel
    have hYXs : Y (X s) = X s - s := by
      have := hXY s
      rw [hYs, map_sub, map_neg, hX2] at this
      rw [← neg_neg (Y (X s)), ← this]
      abel
    refine ⟨s - X s, S.sub_mem hs (hXS s hs), fun h0 => hs0 ?_, ?_⟩
    · have hXs : X s = s := (sub_eq_zero.mp h0).symm
      have := hX2 s
      rw [hXs, hXs] at this
      exact seress_eq_zero_of_add_self (by rw [← neg_add_cancel s, ← this])
    · rw [map_sub, map_sub, hX2, hYs, hYXs]
      abel
  · refine ⟨s + (X s + Y s), S.add_mem hs (S.add_mem (hXS s hs) (hYS s hs)), h, ?_⟩
    have hXYs := hXY s
    rw [map_add, map_add, map_add, map_add, hX2, hY2, hXYs]
    have h3 := seress_three_add s
    rw [← sub_eq_zero]
    calc X s + (-s + -Y (X s)) + (Y s + (Y (X s) + -s)) - (s + (X s + Y s))
        = -(s + s + s) := by abel
      _ = 0 := by rw [h3, neg_zero]

end F3

/-! ### `SeressData` for `p^a = 3` -/

section Data

theorem seress_prime_pow_eq_three {p a : ℕ} (hp : p.Prime) (h : p ^ a = 3) : p = 3 ∧ a = 1 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hp3 : p = 3 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (h ▸ dvd_pow_self p ha)
  subst hp3
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) (h.trans (pow_one 3).symm)⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] {G : Subgroup (V ≃ₗ[ZMod 3] V)}

namespace SeressData

variable (D : SeressData 3 G)

theorem nontrivial (he : D.e ≠ 0) (ha : D.a = 1) : Nontrivial V := by
  apply Module.nontrivial_of_finrank_pos (R := ZMod 3)
  rw [D.finrank_eq, ha, one_mul]
  exact Nat.pos_of_ne_zero he

/-- **`A = {±1}`** when `|K| = 3`. -/
theorem mem_A_iff [Nontrivial V] (ha : D.a = 1) (g : V ≃ₗ[ZMod 3] V) :
    g ∈ D.A ↔ g = 1 ∨ g = seressNeg V := by
  set S3 : Set (Module.End (ZMod 3) V) := {0, 1, -1}
  have hsub : S3 ⊆ (D.K : Set (Module.End (ZMod 3) V)) := by
    intro f hf
    rcases hf with rfl | rfl | rfl
    · exact D.K.zero_mem
    · exact D.K.one_mem
    · exact D.K.neg_mem D.K.one_mem
  have h01 : (0 : Module.End (ZMod 3) V) ≠ 1 := zero_ne_one
  have h0n : (0 : Module.End (ZMod 3) V) ≠ -1 := by
    rw [ne_comm, neg_ne_zero]; exact one_ne_zero
  have h1n : (1 : Module.End (ZMod 3) V) ≠ -1 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : v = -v := congrArg (fun f : Module.End (ZMod 3) V => f v) h
    exact hv (seress_eq_zero_of_add_self (by
      nth_rw 2 [this]; exact add_neg_cancel v))
  have hS3 : S3.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h0n]), Set.ncard_pair h1n]
  have hK : (D.K : Set (Module.End (ZMod 3) V)).ncard = 3 := by
    have := D.card_K
    rw [ha, pow_one] at this
    exact this
  have heq : S3 = D.K := Set.eq_of_subset_of_ncard_le hsub (by rw [hK, hS3])
    (Set.finite_of_ncard_ne_zero (by rw [hK]; norm_num))
  rw [D.mem_A]
  change (g : Module.End (ZMod 3) V) ∈ (D.K : Set (Module.End (ZMod 3) V)) ↔ _
  rw [← heq]
  constructor
  · rintro (h | h | h)
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact absurd (g.injective ((congrArg (fun f : Module.End (ZMod 3) V => f v) h).trans
        g.map_zero.symm)) hv
    · left
      exact LinearEquiv.ext fun v => congrArg (fun f : Module.End (ZMod 3) V => f v) h
    · right
      exact LinearEquiv.ext fun v => congrArg (fun f : Module.End (ZMod 3) V => f v) h
  · rintro (rfl | rfl)
    · right; left; rfl
    · right; right; rfl

theorem card_A [Nontrivial V] (ha : D.a = 1) : Nat.card D.A = 2 := by
  have hset : (D.A : Set (V ≃ₗ[ZMod 3] V)) = {1, seressNeg V} := by
    ext g
    exact D.mem_A_iff ha g
  change (D.A : Set (V ≃ₗ[ZMod 3] V)).ncard = 2
  rw [hset, Set.ncard_pair (seressInvol_neg (V := V)).ne_one.symm]

/-- **`B` is extraspecial with centre `{±1}`** when `p^a = 3` and `e` is a power of `2`. -/
theorem isSeressES2_B [Nontrivial V] (ha : D.a = 1) (he : ∏ q ∈ D.e.primeFactors, q = 2) :
    IsSeressES2 (seressNeg V) D.B where
  z_mem := D.A_le_B ((D.mem_A_iff ha _).mpr (Or.inr rfl))
  sq x hx := by
    have := D.rad_pow_mem_A x hx
    rw [he, pow_two, D.mem_A_iff ha] at this
    exact this
  comm x hx y hy := by
    have := D.comm_mem_A x hx y hy
    rw [D.mem_A_iff ha] at this
    rcases this with h | h
    · left
      calc x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by group
        _ = y * x := by rw [h, one_mul]
    · right
      calc x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by group
        _ = seressNeg V * (y * x) := by rw [h]
  center x hx hc := (D.mem_A_iff ha x).mp (D.center_B x hx hc)

theorem card_B_eq [Nontrivial V] (ha : D.a = 1) : Nat.card D.B = 2 * D.e ^ 2 := by
  rw [D.card_B, D.card_A ha, mul_comm]

theorem le_normalizer_B : G ≤ Subgroup.normalizer (D.B : Set (V ≃ₗ[ZMod 3] V)) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · exact D.B_normal g hg h
  · intro hh
    have := D.B_normal g⁻¹ (G.inv_mem hg) _ hh
    rwa [show g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h by group] at this

end SeressData

end Data

/-! ### Assembly over `𝔽₃` -/

section Finish

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]

omit [FiniteDimensional (ZMod 3) V] in
theorem seress_apply_of_commute {f g : V ≃ₗ[ZMod 3] V} (h : f * g = g * f) (v : V) :
    f (g v) = g (f v) := by
  rw [← mul_apply_eq_comp, h, mul_apply_eq_comp]

omit [FiniteDimensional (ZMod 3) V] in
theorem SeressPair.xy_apply {x y : V ≃ₗ[ZMod 3] V} {q : Bool}
    (hp : SeressPair (seressNeg V) x y q) (v : V) : x (y v) = -(y (x v)) := by
  have := congrArg (fun g : V ≃ₗ[ZMod 3] V => g v) hp.xy
  simpa [seressZp, mul_apply_eq_comp] using this

omit [FiniteDimensional (ZMod 3) V] in
theorem SeressPair.xx_apply {x y : V ≃ₗ[ZMod 3] V} (hp : SeressPair (seressNeg V) x y false)
    (v : V) : x (x v) = v := by
  have := congrArg (fun g : V ≃ₗ[ZMod 3] V => g v) hp.xx
  simpa [seressZp, mul_apply_eq_comp] using this

omit [FiniteDimensional (ZMod 3) V] in
theorem SeressPair.yy_apply {x y : V ≃ₗ[ZMod 3] V} (hp : SeressPair (seressNeg V) x y false)
    (v : V) : y (y v) = v := by
  have := congrArg (fun g : V ≃ₗ[ZMod 3] V => g v) hp.yy
  simpa [seressZp, mul_apply_eq_comp] using this

omit [FiniteDimensional (ZMod 3) V] in
theorem SeressPair.xx_apply_neg {x y : V ≃ₗ[ZMod 3] V} (hp : SeressPair (seressNeg V) x y true)
    (v : V) : x (x v) = -v := by
  have := congrArg (fun g : V ≃ₗ[ZMod 3] V => g v) hp.xx
  simpa [seressZp, mul_apply_eq_comp] using this

omit [FiniteDimensional (ZMod 3) V] in
theorem SeressPair.yy_apply_neg {x y : V ≃ₗ[ZMod 3] V} (hp : SeressPair (seressNeg V) x y true)
    (v : V) : y (y v) = -v := by
  have := congrArg (fun g : V ≃ₗ[ZMod 3] V => g v) hp.yy
  simpa [seressZp, mul_apply_eq_comp] using this

/-- **Assembly of a computer-checked case over `𝔽₃`.** Let `B ≤ GL(V)` be extraspecial with a
chain of pairs `L`, and let the chain points act on vectors `φ_t` (with `φ₀ ≠ 0`) as the
explicit generators of `certGroup 3 n es` act on the basis vectors, `certSpanCheck` holding.
If `2 ∏ₖ 2 |Tₖ| ≤ U` and the certificate gives `SeressConclusion` for subgroups of the
normalizer of the explicit group when that normalizer has order `≤ U`, then every subgroup of
`N_{GL(V)}(B)` satisfies `SeressConclusion`. -/
theorem seress_finish_F3 {n : ℕ} (hfr : Module.finrank (ZMod 3) V = n)
    {B : Subgroup (V ≃ₗ[ZMod 3] V)} (hB : IsSeressES2 (seressNeg V) B)
    {L : List ((V ≃ₗ[ZMod 3] V) × (V ≃ₗ[ZMod 3] V) × Bool)}
    (hL : SeressPairChain (seressNeg V) B L) (hL0 : 0 < L.length)
    {es : List (List (List ℕ) × List (List ℕ))} {combos : List (List (ℕ × List ℕ))}
    (hspan : certSpanCheck 3 n es combos = true) (hlen : es.length = 2 * L.length)
    (φ : Fin n → V) (hn : 0 < n) (hφ0 : φ ⟨0, hn⟩ ≠ 0)
    (hint : ∀ i < es.length, ∀ t : Fin n,
      ∑ s, certMat 3 n (es.getD i ([], [])).1 s t • φ s = seressChainPt L i (φ t))
    (U : ℕ) (hU : (∏ k ∈ Finset.range (2 * L.length),
      2 * seressChainCount (L.map fun t => t.2.2) k) * 2 ≤ U)
    (hcert : Nat.card (Subgroup.normalizer
        (certGroup 3 n es : Set (CertV 3 n ≃ₗ[ZMod 3] CertV 3 n))) ≤ U →
      ∀ G' : Subgroup (CertV 3 n ≃ₗ[ZMod 3] CertV 3 n),
        G' ≤ Subgroup.normalizer (certGroup 3 n es : Set (CertV 3 n ≃ₗ[ZMod 3] CertV 3 n)) →
          SeressConclusion G')
    (G : Subgroup (V ≃ₗ[ZMod 3] V)) (hG : G ≤ Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 3] V))) :
    SeressConclusion G := by
  have : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfr]; exact hn)
  have hz : SeressInvol (seressNeg V) := seressInvol_neg
  obtain ⟨e, -, -, hmap, hschur⟩ := certSpan_identify hfr hspan (seressChainPt L) φ hn hφ0 hint
  -- `B` is generated by the chain points
  have hBcl : B = Subgroup.closure {g | ∃ i < es.length, g = seressChainPt L i} := by
    refine le_antisymm ((hL.le_closure hz hB.commZ).trans (Subgroup.closure_le _ |>.mpr ?_))
      ((Subgroup.closure_le _).mpr ?_)
    · intro g hg
      rcases hg with rfl | ⟨k, hk, rfl⟩
      · -- `z = x y x⁻¹ y⁻¹`
        obtain ⟨t, L', rfl⟩ : ∃ t L', L = t :: L' := by
          cases L with
          | nil => simp at hL0
          | cons t L' => exact ⟨t, L', rfl⟩
        obtain ⟨-, -, hp, -⟩ := hL
        have hx : t.1 ∈ Subgroup.closure {g | ∃ i < es.length, g = seressChainPt (t :: L') i} :=
          Subgroup.subset_closure ⟨0, by rw [hlen]; simp, rfl⟩
        have hy : t.2.1 ∈ Subgroup.closure
            {g | ∃ i < es.length, g = seressChainPt (t :: L') i} :=
          Subgroup.subset_closure ⟨1, by rw [hlen]; simp; omega, rfl⟩
        have hzeq : seressNeg V = t.1 * t.2.1 * (t.2.1 * t.1)⁻¹ := by
          rw [hp.xy, seressZp_true]; group
        rw [hzeq]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hy)
          (Subgroup.inv_mem _ (Subgroup.mul_mem _ hy hx))
      · exact Subgroup.subset_closure ⟨k, by rw [hlen]; exact hk, rfl⟩
    · rintro g ⟨i, hi, rfl⟩
      exact hL.pt_mem i (by rw [← hlen]; exact hi)
  rw [← hBcl] at hmap
  -- the order bound
  have hNB : Nat.card (Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 3] V))) ≤ U := by
    have h1 := hL.card_normalizer_le hz hB (Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 3] V)))
      le_rfl
    have h2 : Nat.card {g : V ≃ₗ[ZMod 3] V // g ∈ Subgroup.normalizer (B : Set _) ∧
        ∀ l < 2 * L.length, g * seressChainPt L l * g⁻¹ = seressChainPt L l} ≤ 2 :=
      seress_card_scalar_le_two _ fun g hg => hschur g fun i hi => by
        have := hg.2 i (by rw [← hlen]; exact hi)
        calc g * seressChainPt L i = g * seressChainPt L i * g⁻¹ * g := by group
          _ = seressChainPt L i * g := by rw [this]
    calc _ ≤ _ := h1
      _ ≤ (∏ k ∈ Finset.range (2 * L.length),
          2 * seressChainCount (L.map fun t => t.2.2) k) * 2 := Nat.mul_le_mul_left _ h2
      _ ≤ U := hU
  exact seressConclusion_of_conj e B _ hmap U hNB hcert G hG

end Finish

end ShortestVectorLIP.HM16
