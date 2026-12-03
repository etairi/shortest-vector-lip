import ShortestVectorLIP.Groups.HM16.Seress.Lemma24
import ShortestVectorLIP.Groups.HM16.Seress.Numerics

/-!
# [Ser96, Lemma 2.9] and the case `(p^a, e) = (3, 16)`

"Let `H ≤ GL(e, p)` be a maximal solvable primitive group, `e ≥ 4`, and `(p, e) ≠ (3, 4),
(5, 4)`. Moreover, let `x` denote the number of elements of prime order in `H/B`. If
`⌊x / p^{e/4}⌋ p^{3e/4} < p^e - 4|H/B|` (8), then `H` satisfies the conclusion of Theorem 2.1."

Here (`SeressData.seressConclusion_of_lemma29`) for any group `G` with `SeressData`, `a = 1`,
`FixedPoints`, `|C| ≤ X |B|`, at most `x ≥ 1` elements of prime order in `C/B`, a vector `v₁`
with `G_{v₁} ∩ B = 1`, and, with `c = ⌈e/4⌉`, the form of (8) that the proof gives:
`(⌈x / p^c⌉ - 1) p^{⌊3e/4⌋} + 4X < p^e`.

Proof ([Ser96]): `a = 1` gives `G = C` (`index_dvd`); `G_{v₁}` embeds in `C/B`, so it has at
most `x` elements of prime order, each in `C ∖ B` and fixing at most `p^{⌊3e/4⌋}` vectors;
averaging gives `v₂` fixed by fewer than `⌈x / p^c⌉` of them; a vector fixed by no element of
prime order of `G_{v₁v₂}` is in a regular orbit (a nonidentity stabilizer contains an element of
prime order); (8) leaves more than `4 |G_{v₁v₂}|` such vectors, hence five regular orbits.

`SeressData.seressConclusion_three_sixteen`: the case `(p^a, e) = (3, 16)` of [Ser96, Theorem
2.1] from `PrimeOrdTransfer` and `Sp82Dichotomy`: if `|C/B| ≤ 5184`, Lemma 2.5; otherwise at
most `1883` elements of prime order in `C/B` ([Ser96]: `939 + 944`), Lemma 2.9 with
`|C/B| ≤ 90880` (Pálfy–Wolf): `23 · 3¹² + 4 · 90880 < 3¹⁶`.
-/

namespace ShortestVectorLIP.HM16

section RegularSet

open scoped Classical

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Five regular orbits from a set of regular points**: if `R` consists of points with trivial
stabilizer in `K = H_{v₁v₂}` and `4 |K| < |R|`, then `H` has five pairwise non-equivalent bases
`(v₁, v₂, wᵢ)`. -/
theorem seressConclusion_of_regular_set (H : Subgroup (V ≃ₗ[F] V)) (v₁ v₂ : V) (R : Finset V)
    (hreg : ∀ w ∈ R, ∀ g ∈ seressStab2 H v₁ v₂, g w = w → g = 1)
    (hR : 4 * Nat.card (seressStab2 H v₁ v₂) < R.card) : SeressConclusion H := by
  set K := seressStab2 H v₁ v₂
  have hstep : ∀ T : Finset V, T.card ≤ 4 → ∃ w ∈ R, ∀ t ∈ T, ∀ g ∈ K, g t ≠ w := fun T hT =>
    seress_exists_new_orbit K R T (lt_of_le_of_lt (Nat.mul_le_mul_right _ hT) hR)
  obtain ⟨w₀, hw₀, -⟩ := hstep ∅ (by simp)
  obtain ⟨w₁, hw₁, h₁⟩ := hstep {w₀} (by simp)
  obtain ⟨w₂, hw₂, h₂⟩ := hstep {w₀, w₁} (by
    have := Finset.card_le_two (a := w₀) (b := w₁); omega)
  obtain ⟨w₃, hw₃, h₃⟩ := hstep {w₀, w₁, w₂} (by
    have := Finset.card_le_three (a := w₀) (b := w₁) (c := w₂); omega)
  obtain ⟨w₄, hw₄, h₄⟩ := hstep {w₀, w₁, w₂, w₃} Finset.card_le_four
  let w : Fin 5 → V := ![w₀, w₁, w₂, w₃, w₄]
  have hwR : ∀ i, w i ∈ R := by
    intro i
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₂
    · exact hw₃
    · exact hw₄
  -- `w j` is not in the orbit of `w i` for `i < j`
  have hlt : ∀ i j : Fin 5, i < j → ∀ g ∈ K, g (w i) ≠ w j := by
    intro i j hij g hg
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> norm_num at hij
    all_goals first
      | exact h₁ _ (by simp [w]) g hg
      | exact h₂ _ (by simp [w]) g hg
      | exact h₃ _ (by simp [w]) g hg
      | exact h₄ _ (by simp [w]) g hg
  refine Or.inr ⟨fun i => ![v₁, v₂, w i], fun i g hg hfix => ?_, fun i j hij hequiv => ?_⟩
  · have h0 := hfix 0
    have h1 := hfix 1
    have h2 := hfix 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    exact hreg (w i) (hwR i) g ⟨hg, h0, h1⟩ h2
  · obtain ⟨g, hg, hgi⟩ := hequiv
    have h0 := hgi 0
    have h1 := hgi 1
    have h2 := hgi 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    have hgK : g ∈ K := ⟨hg, h0, h1⟩
    have h2' : g (w i) = w j := h2
    rcases lt_or_gt_of_ne hij with hlt' | hgt
    · exact hlt i j hlt' g hgK h2'
    · refine hlt j i hgt g⁻¹ (K.inv_mem hgK) ?_
      rw [← h2']
      exact g.symm_apply_apply (w i)

end RegularSet

section L29

open scoped Classical

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

omit [FiniteDimensional (ZMod p) V] in
/-- A nonidentity element fixing `w` has a power of prime order fixing `w`. -/
theorem seress_exists_prime_orderOf_fix [Finite (V ≃ₗ[ZMod p] V)]
    {K : Subgroup (V ≃ₗ[ZMod p] V)} {g : V ≃ₗ[ZMod p] V} (hg : g ∈ K) (hg1 : g ≠ 1) {w : V}
    (hw : g w = w) : ∃ h ∈ K, (orderOf h).Prime ∧ h w = w := by
  have hn0 : orderOf g ≠ 0 := (isOfFinOrder_of_finite g).orderOf_pos.ne'
  have hn1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
  obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hn1
  refine ⟨g ^ (orderOf g / ℓ), K.pow_mem hg _, ?_, seress_pow_apply_of_fixed hw _⟩
  rw [orderOf_pow_orderOf_div hn0 hℓd]
  exact hℓ

namespace SeressData

variable (D : SeressData p G)

/-- `G = C` when `a = 1` (`|G : C|` divides `a`). -/
theorem mem_C_of_a_eq_one (ha : D.a = 1) {g : V ≃ₗ[ZMod p] V} (hg : g ∈ G) : g ∈ D.C := by
  have hle : Nat.card G ≤ Nat.card D.C := by
    have := Nat.le_of_dvd (by rw [ha, one_mul]; exact Nat.card_pos) D.index_dvd
    rwa [ha, one_mul] at this
  rw [Subgroup.eq_of_le_of_card_ge D.C_le_G hle]
  exact hg

omit [FiniteDimensional (ZMod p) V] in
/-- `|C| ≤ seressX e · |B|`, from `CardCBound` with the bounds `seressF`. -/
theorem card_C_le_seressX (hCard : D.CardCBound) (hB : SmallSpBounds) (hPW : PalfyWolf) :
    Nat.card D.C ≤ seressX D.e * Nat.card D.B :=
  hCard (fun q => seressF q (D.e.factorization q)) fun q hq =>
    solvableSpBound_seressF hB hPW (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])))

/-- **[Ser96, Lemma 2.9]** (`a = 1`), with (8) in the form
`(⌈x / p^{⌈e/4⌉}⌉ - 1) p^{⌊3e/4⌋} + 4X < p^e`. -/
theorem seressConclusion_of_lemma29 (hFP : D.FixedPoints) (ha : D.a = 1) (he : 1 ≤ D.e)
    (X x : ℕ) (hX : Nat.card D.C ≤ X * Nat.card D.B)
    (hx : Nat.card {g : D.C ⧸ D.B.subgroupOf D.C // (orderOf g).Prime} ≤ x) (hx1 : 1 ≤ x)
    (v₁ : V) (hv₁ : ∀ g ∈ D.B, g v₁ = v₁ → g = 1)
    (h8 : ((x + p ^ ((D.e + 3) / 4) - 1) / p ^ ((D.e + 3) / 4) - 1) * p ^ (3 * D.e / 4) +
      4 * X < p ^ D.e) :
    SeressConclusion G := by
  have hp := (Fact.out : p.Prime).one_lt
  have : Finite V := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (V ≃ₗ[ZMod p] V)
  set c := (D.e + 3) / 4
  set f := 3 * D.e / 4
  have hfc : D.e = f + c := by omega
  have hVcard : Nat.card V = p ^ D.e := by
    rw [seress_card_V (p := p), D.finrank_eq, ha, one_mul]
  have hPc : 2 ≤ p ^ c :=
    calc 2 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ c := Nat.pow_le_pow_right (by omega) (by omega)
  have : Nontrivial V := by
    have h1 : 1 < Nat.card V := by
      rw [hVcard]
      calc 1 < p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ D.e := Nat.pow_le_pow_right (by omega) he
    exact Finite.one_lt_card_iff_nontrivial.mp h1
  have hGC : ∀ g ∈ G, g ∈ D.C := fun g hg => D.mem_C_of_a_eq_one ha hg
  -- `G_{v₁}` embeds in `C/B`
  set T := seressStab2 G v₁ v₁
  have hTC : T ≤ D.C := fun g hg => hGC g hg.1
  let φ : T →* D.C ⧸ D.B.subgroupOf D.C :=
    (QuotientGroup.mk' (D.B.subgroupOf D.C)).comp (Subgroup.inclusion hTC)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro t ht
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf] at ht
    exact Subtype.ext (hv₁ t.1 ht t.2.2.1)
  -- the elements of prime order of `G_{v₁}`
  set Pr := Finset.univ.filter fun g : V ≃ₗ[ZMod p] V => g ∈ T ∧ (orderOf g).Prime
  have hPr : Pr.card ≤ x := by
    refine le_trans ?_ hx
    rw [← Fintype.card_coe Pr, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun g => ⟨φ ⟨g.1, (Finset.mem_filter.mp g.2).2.1⟩, ?_⟩) ?_
    · rw [orderOf_injective φ hφ, ← Subgroup.orderOf_coe]
      exact (Finset.mem_filter.mp g.2).2.2
    · intro g h hgh
      have h1 := hφ (congrArg Subtype.val hgh)
      have h2 : (g : V ≃ₗ[ZMod p] V) = h := congrArg (fun t : T => (t : V ≃ₗ[ZMod p] V)) h1
      exact Subtype.ext h2
  have hPrfix : ∀ g ∈ Pr, Nat.card (fixedSpace g) ≤ p ^ f := by
    intro g hg
    obtain ⟨hgT, hgp⟩ := (Finset.mem_filter.mp hg).2
    have hgB : g ∉ D.B := fun hgB => by
      rw [hv₁ g hgB hgT.2.1, orderOf_one] at hgp
      exact Nat.not_prime_one hgp
    have := D.fix_le_CB hFP (hGC g hgT.1) hgB
    rwa [ha, one_mul] at this
  -- averaging gives `v₂`
  obtain ⟨v₂, -, hv₂⟩ := seress_exists_avg (F := ZMod p) Pr
  have hsum : ∑ g ∈ Pr, (Nat.card (fixedSpace g) - 1) ≤ x * (p ^ f - 1) :=
    (Finset.sum_le_sum fun g hg => Nat.sub_le_sub_right (hPrfix g hg) 1).trans (by
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hPr)
  set k := (Pr.filter fun g => g v₂ = v₂).card
  have hk : k + 1 ≤ (x + p ^ c - 1) / p ^ c := by
    refine seress_avg_arith (Nat.one_le_pow f p (by omega)) hPc hx1 ?_
    rw [← pow_add, ← hfc, ← hVcard]
    exact hv₂.trans hsum
  -- the regular points of `G_{v₁v₂}`
  set K := seressStab2 G v₁ v₂
  set S := Pr.filter fun g => g v₂ = v₂
  set R : Finset V := Finset.univ.filter fun w => ∀ g ∈ S, g w ≠ w
  have hreg : ∀ w ∈ R, ∀ g ∈ K, g w = w → g = 1 := by
    intro w hw g hg hgw
    by_contra hg1
    obtain ⟨h, hhK, hhp, hhw⟩ := seress_exists_prime_orderOf_fix hg hg1 hgw
    have hhS : h ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hhK.1, hhK.2.1, hhK.2.1⟩, hhp⟩, hhK.2.2⟩
    exact (Finset.mem_filter.mp hw).2 h hhS hhw
  have hKX : Nat.card K ≤ X := by
    have h1 := D.card_stab_C_mul_le hv₁
    have h2 : Nat.card (seressStab2 G v₁ v₁ ⊓ D.C : Subgroup _) ≤ X :=
      Nat.le_of_mul_le_mul_right (h1.trans hX) Nat.card_pos
    refine le_trans (Subgroup.card_le_of_le ?_) h2
    intro g hg
    exact ⟨⟨hg.1, hg.2.1, hg.2.1⟩, hGC g hg.1⟩
  have hRcard : Nat.card V ≤ R.card + k * p ^ f := by
    have hcover : (Finset.univ : Finset V) ⊆
        R ∪ S.biUnion fun g => Finset.univ.filter fun v : V => g v = v := by
      intro w _
      by_cases hw : ∀ g ∈ S, g w ≠ w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      · push Not at hw
        obtain ⟨g, hg, hgw⟩ := hw
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgw⟩⟩)
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := S)
      (t := fun g => Finset.univ.filter fun v : V => g v = v)
    have h3 : ∑ g ∈ S, (Finset.univ.filter fun v : V => g v = v).card ≤ k * p ^ f := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun g hg => ?_).trans (by rw [smul_eq_mul])
      rw [← seress_card_fixedSpace_eq]
      exact hPrfix g (Finset.mem_filter.mp hg).1
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
    omega
  refine seressConclusion_of_regular_set G v₁ v₂ R hreg ?_
  show 4 * Nat.card K < R.card
  have hkM : k ≤ (x + p ^ c - 1) / p ^ c - 1 := by omega
  have := Nat.mul_le_mul_right (p ^ f) hkM
  omega

/-- **The case `(p^a, e) = (3, 16)`** of [Ser96, Theorem 2.1] ([Ser96, p. 252]: Lemma 2.5 if
`|C/B| ≤ 5184`, otherwise Lemma 2.9 with the prime-order counts of [Ser96, Lemma 2.11(b)]). -/
theorem seressConclusion_three_sixteen (hFP : D.FixedPoints) (hCard : D.CardCBound)
    (hT : D.PrimeOrdTransfer) (hB : SmallSpBounds) (hPW : PalfyWolf) (hp : p = 3)
    (ha : D.a = 1) (he : D.e = 16) : SeressConclusion G := by
  subst hp
  have h3 : SeressIneq3 3 D.a D.e := by rw [ha, he]; norm_num [SeressIneq3]
  obtain ⟨v₁, -, hv₁⟩ := D.exists_regular_B hFP (by omega) h3
  rcases hT he hB.sp82 with h5184 | hprime
  · exact D.seressConclusion_of_lemma25 hFP (by omega) 5184 h5184 v₁ hv₁ (by
      rw [ha, he]; norm_num)
  · refine D.seressConclusion_of_lemma29 hFP ha (by omega) 90880 1883 ?_ hprime (by norm_num)
      v₁ hv₁ (by rw [he]; norm_num)
    have hXC := D.card_C_le_seressX hCard hB hPW
    rw [he] at hXC
    exact hXC.trans (Nat.mul_le_mul_right _ seressX_16)

end SeressData

end L29

end ShortestVectorLIP.HM16
