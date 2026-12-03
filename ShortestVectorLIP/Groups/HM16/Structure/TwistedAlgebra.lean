import ShortestVectorLIP.Groups.HM16.Structure.MaxAbelian
import ShortestVectorLIP.Groups.HM16.Structure.Density

/-!
# The algebra spanned by `B` (M5, workstream WS1)

[Sup76, Lemma 19.4, Lemma 20.2]. Let `SupData G A B C` hold inside `GL(V)`, and let `K ⊆ End V`
be a field with `A = K^×` (`g ∈ A ↔ g ∈ K`). The `F`-span `R` of `B` in `End V` is a twisted group
algebra of `B / A` over `K`:

* `TwistData.Φ_injective`, `TwistData.range_Φ`: coset representatives of `A` in `B` form a
  `K`-basis of `R` ([Sup76, Lemma 19.4]); hence `|R| = |K| ^ |B/A|` (`natCard_spanB`);
* `TwistData.mem_K_of_mem_center`: the centre of `R` is `K` ([Sup76, Lemma 20.2]);
* `TwistData.isSimpleRing`: `R` is a simple ring.

The proofs use the characters `x ↦ ⁅x, b⁆` of `B` with values in `A ⊆ K` and a minimal-support
argument (`TwistData.exists_single_mem`), in place of Clifford's theorem.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Linear automorphisms as endomorphisms, as a monoid hom. -/
abbrev endHom (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    (V ≃ₗ[F] V) →* Module.End F V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom

theorem endHom_apply (g : V ≃ₗ[F] V) (v : V) : endHom F V g v = g v := rfl

theorem endHom_injective : Function.Injective (endHom F V) := fun _ _ hgh =>
  LinearEquiv.ext fun v => LinearMap.congr_fun hgh v

theorem endHom_mul_inv (g : V ≃ₗ[F] V) : endHom F V g * endHom F V g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem endHom_inv_mul (g : V ≃ₗ[F] V) : endHom F V g⁻¹ * endHom F V g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem endSet_eq (B : Subgroup (V ≃ₗ[F] V)) :
    endSet B = ((B.toSubmonoid.map (endHom F V) : Submonoid (Module.End F V)) : Set _) := by
  rw [Submonoid.coe_map]
  rfl

/-- The `F`-span of `B` in `End V`. -/
def spanB (B : Subgroup (V ≃ₗ[F] V)) : Subalgebra F (Module.End F V) := Algebra.adjoin F (endSet B)

theorem endHom_mem_spanB {B : Subgroup (V ≃ₗ[F] V)} {b : V ≃ₗ[F] V} (hb : b ∈ B) :
    endHom F V b ∈ spanB B :=
  Algebra.subset_adjoin ⟨b, hb, rfl⟩

/-- The hypotheses of this file. -/
structure TwistData (G A B C : Subgroup (V ≃ₗ[F] V)) (K : Subalgebra F (Module.End F V)) :
    Prop where
  sup : SupData G A B C
  isField : IsField K
  mem_A : ∀ g : V ≃ₗ[F] V, g ∈ A ↔ endHom F V g ∈ K

namespace TwistData

variable {G A B C : Subgroup (V ≃ₗ[F] V)} {K : Subalgebra F (Module.End F V)}
  (T : TwistData G A B C K)
include T

/-- A nonzero element of `K` is (the endomorphism of) an element of `A`. -/
theorem exists_mem_A_of_mem_K {k : Module.End F V} (hk : k ∈ K) (hk0 : k ≠ 0) :
    ∃ a ∈ A, endHom F V a = k := by
  obtain ⟨k', hk'⟩ := T.isField.mul_inv_cancel (a := (⟨k, hk⟩ : K)) (fun h => hk0 (by
    simpa using congrArg Subtype.val h))
  have h1 : k * (k' : Module.End F V) = 1 := congrArg Subtype.val hk'
  have h2 : (k' : Module.End F V) * k = 1 := by
    rw [← h1]
    exact congrArg Subtype.val (T.isField.mul_comm k' ⟨k, hk⟩)
  let g : V ≃ₗ[F] V := LinearEquiv.ofLinearMap k k' h1 h2
  exact ⟨g, (T.mem_A g).mpr hk, rfl⟩

/-- Elements of `C` commute with `K`. -/
theorem commute_K_of_mem_C {c : V ≃ₗ[F] V} (hc : c ∈ C) {k : Module.End F V} (hk : k ∈ K) :
    endHom F V c * k = k * endHom F V c := by
  by_cases hk0 : k = 0
  · rw [hk0, mul_zero, zero_mul]
  obtain ⟨a, ha, rfl⟩ := T.exists_mem_A_of_mem_K hk hk0
  rw [← map_mul, ← map_mul, T.sup.commute_of_mem_C hc ha]

theorem commute_K_of_mem_B {b : V ≃ₗ[F] V} (hb : b ∈ B) {k : Module.End F V} (hk : k ∈ K) :
    endHom F V b * k = k * endHom F V b :=
  T.commute_K_of_mem_C (T.sup.B_le_C hb) hk

theorem K_le_spanB : K ≤ spanB B := by
  intro k hk
  by_cases hk0 : k = 0
  · rw [hk0]
    exact (spanB B).zero_mem
  obtain ⟨a, ha, rfl⟩ := T.exists_mem_A_of_mem_K hk hk0
  exact endHom_mem_spanB (T.sup.A_le_B ha)

theorem endHom_mem_K {a : V ≃ₗ[F] V} (ha : a ∈ A) : endHom F V a ∈ K := (T.mem_A a).mp ha

/-! ### Coordinates -/

/-- Representatives of the cosets of `A` in `B`. -/
noncomputable def rep (_T : TwistData G A B C K) (y : B ⧸ _T.sup.AB) : V ≃ₗ[F] V :=
  ((Quotient.out y : B) : V ≃ₗ[F] V)

theorem rep_mem (y : B ⧸ T.sup.AB) : T.rep y ∈ B := (Quotient.out y : B).2

theorem mk_rep (y : B ⧸ T.sup.AB) : (QuotientGroup.mk ⟨T.rep y, T.rep_mem y⟩ : B ⧸ T.sup.AB) = y :=
  QuotientGroup.out_eq' y

/-- The character `χ y x = ⁅x, rep y⁆ ∈ A ⊆ K`. -/
noncomputable def χ (y : B ⧸ T.sup.AB) {x : V ≃ₗ[F] V} (hx : x ∈ B) : K :=
  ⟨endHom F V ⁅x, T.rep y⁆, T.endHom_mem_K (T.sup.B_comm x hx _ (T.rep_mem y))⟩

/-- The coordinate map `λ ↦ ∑ λ_y rep y`. -/
noncomputable def Φ [Finite B] : ((B ⧸ T.sup.AB) → K) →ₗ[F] Module.End F V where
  toFun l := by
    have : Fintype (B ⧸ T.sup.AB) := Fintype.ofFinite _
    exact ∑ y, (l y : Module.End F V) * endHom F V (T.rep y)
  map_add' l m := by
    simp only [Pi.add_apply, Subalgebra.coe_add, add_mul, Finset.sum_add_distrib]
  map_smul' c l := by
    simp only [Pi.smul_apply, Subalgebra.coe_smul, smul_mul_assoc, RingHom.id_apply,
      Finset.smul_sum]

theorem Φ_apply [Finite B] [Fintype (B ⧸ T.sup.AB)] (l : (B ⧸ T.sup.AB) → K) :
    T.Φ l = ∑ y, (l y : Module.End F V) * endHom F V (T.rep y) := by
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
  congr
  exact Subsingleton.elim _ _

/-- Conjugation by `x ∈ B` multiplies the coordinates by the characters. -/
theorem conj_Φ [Finite B] {x : V ≃ₗ[F] V} (hx : x ∈ B) (l : (B ⧸ T.sup.AB) → K) :
    endHom F V x * T.Φ l * endHom F V x⁻¹ = T.Φ (fun y => l y * T.χ y hx) := by
  have : Fintype (B ⧸ T.sup.AB) := Fintype.ofFinite _
  rw [T.Φ_apply, T.Φ_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hK := T.commute_K_of_mem_B hx (l y).2
  have hid : x * T.rep y * x⁻¹ = ⁅x, T.rep y⁆ * T.rep y := by
    simp only [commutatorElement_def]
    group
  simp only [χ, Subalgebra.coe_mul]
  calc endHom F V x * ((l y : Module.End F V) * endHom F V (T.rep y)) * endHom F V x⁻¹
      = (l y : Module.End F V) * (endHom F V x * endHom F V (T.rep y) * endHom F V x⁻¹) := by
        rw [← mul_assoc, hK]
        simp only [mul_assoc]
    _ = (l y : Module.End F V) * endHom F V (⁅x, T.rep y⁆ * T.rep y) := by
        rw [← hid, map_mul, map_mul]
    _ = (l y : Module.End F V) * endHom F V ⁅x, T.rep y⁆ * endHom F V (T.rep y) := by
        rw [map_mul, mul_assoc]

theorem Φ_single [Finite B] [DecidableEq (B ⧸ T.sup.AB)] (y : B ⧸ T.sup.AB) (c : K) :
    T.Φ (Pi.single y c) = (c : Module.End F V) * endHom F V (T.rep y) := by
  have : Fintype (B ⧸ T.sup.AB) := Fintype.ofFinite _
  rw [T.Φ_apply, Finset.sum_eq_single y]
  · rw [Pi.single_eq_same]
  · intro z _ hz
    rw [Pi.single_eq_of_ne hz, ZeroMemClass.coe_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- Distinct cosets give distinct characters. -/
theorem exists_χ_ne {y y' : B ⧸ T.sup.AB} (hne : y ≠ y') :
    ∃ x, ∃ hx : x ∈ B, T.χ y hx ≠ T.χ y' hx := by
  by_contra h
  push Not at h
  apply hne
  rw [← T.mk_rep y, ← T.mk_rep y', QuotientGroup.eq]
  simp only [SupData.AB, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  refine T.sup.center_B (B.mul_mem (B.inv_mem (T.rep_mem y)) (T.rep_mem y')) fun x hx => ?_
  have h1 := congrArg Subtype.val (h x hx)
  simp only [χ] at h1
  have h2 : ⁅x, T.rep y⁆ = ⁅x, T.rep y'⁆ := endHom_injective h1
  simp only [commutatorElement_def] at h2
  set r := T.rep y
  set r' := T.rep y'
  calc r⁻¹ * r' * x = r⁻¹ * (x * r' * x⁻¹ * r'⁻¹)⁻¹ * x * r' * x⁻¹ * r'⁻¹ * r' * x := by group
    _ = r⁻¹ * (x * r * x⁻¹ * r⁻¹)⁻¹ * x * r' * x⁻¹ * r'⁻¹ * r' * x := by rw [h2]
    _ = x * (r⁻¹ * r') := by group

/-- Nonzero elements of `K` times representatives are nonzero. -/
theorem mul_rep_ne_zero [Nontrivial V] {c : K} (hc : c ≠ 0) (y : B ⧸ T.sup.AB) :
    (c : Module.End F V) * endHom F V (T.rep y) ≠ 0 := by
  have hc0 : (c : Module.End F V) ≠ 0 := fun h => hc (Subtype.ext h)
  obtain ⟨a, _, ha⟩ := T.exists_mem_A_of_mem_K c.2 hc0
  rw [← ha, ← map_mul]
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := LinearMap.congr_fun h v
  rw [endHom_apply, LinearMap.zero_apply] at this
  exact hv ((a * T.rep y).map_eq_zero_iff.mp this)

/-- **Minimal support.** If a subgroup `S ⊆ End V`, stable under left multiplication by `K` and
conjugation by `B`, contains `Φ λ` with `λ ≠ 0`, then it contains some `c · rep y`, `c ≠ 0`. -/
theorem exists_single_mem [Finite B] (S : AddSubgroup (Module.End F V))
    (hSK : ∀ k ∈ K, ∀ z ∈ S, k * z ∈ S)
    (hSB : ∀ x ∈ B, ∀ z ∈ S, endHom F V x * z * endHom F V x⁻¹ ∈ S) :
    ∀ l : (B ⧸ T.sup.AB) → K, l ≠ 0 → T.Φ l ∈ S →
      ∃ y, ∃ c : K, c ≠ 0 ∧ (c : Module.End F V) * endHom F V (T.rep y) ∈ S := by
  classical
  have : Fintype (B ⧸ T.sup.AB) := Fintype.ofFinite _
  let _ : Field K := T.isField.toField
  intro l
  induction hn : (Finset.univ.filter fun y => l y ≠ 0).card using Nat.strong_induction_on
    generalizing l with
  | _ n ih =>
  intro hl hS
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, l y₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (funext h)
  by_cases hsingle : ∀ y, y ≠ y₀ → l y = 0
  · refine ⟨y₀, l y₀, hy₀, ?_⟩
    have : l = Pi.single y₀ (l y₀) := by
      funext y
      by_cases hy : y = y₀
      · rw [hy, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hy, hsingle y hy]
    rw [this, T.Φ_single] at hS
    exact hS
  push Not at hsingle
  obtain ⟨y₁, hy₁y₀, hy₁⟩ := hsingle
  obtain ⟨x, hx, hχ⟩ := T.exists_χ_ne hy₁y₀
  set l' : (B ⧸ T.sup.AB) → K := fun y => l y * (T.χ y hx - T.χ y₀ hx) with hl'
  have hΦ' : T.Φ l' = endHom F V x * T.Φ l * endHom F V x⁻¹ -
      (T.χ y₀ hx : Module.End F V) * T.Φ l := by
    rw [T.conj_Φ hx, T.Φ_apply, T.Φ_apply, T.Φ_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hl', Subalgebra.coe_mul, Subalgebra.coe_sub]
    have hcomm : (T.χ y₀ hx : Module.End F V) * (l y : Module.End F V) =
        (l y : Module.End F V) * (T.χ y₀ hx : Module.End F V) :=
      congrArg Subtype.val (T.isField.mul_comm (T.χ y₀ hx) (l y))
    rw [mul_sub, sub_mul, ← mul_assoc, hcomm]
  have hS' : T.Φ l' ∈ S := by
    rw [hΦ']
    exact S.sub_mem (hSB x hx _ hS) (hSK _ (T.χ y₀ hx).2 _ hS)
  have hsub : (Finset.univ.filter fun y => l' y ≠ 0) ⊆
      (Finset.univ.filter fun y => l y ≠ 0).erase y₀ := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    refine ⟨fun h => hy (by subst h; simp [hl']), fun h => hy (by simp [hl', h])⟩
  have hl'0 : l' ≠ 0 := by
    intro h
    have : l y₁ * (T.χ y₁ hx - T.χ y₀ hx) = 0 := congrFun h y₁
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hy₁ h1
    · exact hχ (sub_eq_zero.mp h1)
  have hlt : (Finset.univ.filter fun y => l' y ≠ 0).card < n := by
    rw [← hn]
    refine lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ?_)
    simp [hy₀]
  exact ih _ hlt l' rfl hl'0 hS'

theorem Φ_injective [Finite B] [Nontrivial V] : Function.Injective T.Φ := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro l hl
  rw [LinearMap.mem_ker] at hl
  by_contra hne
  obtain ⟨y, c, hc, hmem⟩ := T.exists_single_mem ⊥ (fun k _ z hz => by
    rw [AddSubgroup.mem_bot] at hz ⊢; rw [hz, mul_zero])
    (fun x _ z hz => by rw [AddSubgroup.mem_bot] at hz ⊢; rw [hz, mul_zero, zero_mul]) l
    (fun h => hne (by rw [h]; exact Submodule.zero_mem _))
    (by rw [hl]; exact AddSubgroup.zero_mem _)
  exact T.mul_rep_ne_zero hc y (AddSubgroup.mem_bot.mp hmem)

/-- **[Sup76, Lemma 19.4]**: the image of `Φ` is the span of `B`. -/
theorem range_Φ [Finite B] : LinearMap.range T.Φ = Subalgebra.toSubmodule (spanB B) := by
  classical
  apply le_antisymm
  · rintro _ ⟨l, rfl⟩
    have : Fintype (B ⧸ T.sup.AB) := Fintype.ofFinite _
    rw [T.Φ_apply]
    exact Subalgebra.sum_mem _ fun y _ =>
      Subalgebra.mul_mem _ (T.K_le_spanB (l y).2) (endHom_mem_spanB (T.rep_mem y))
  · rw [spanB, Algebra.adjoin_eq_span, endSet_eq, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    set y : B ⧸ T.sup.AB := QuotientGroup.mk ⟨b, hb⟩
    have hy : (T.rep y)⁻¹ * b ∈ A := by
      have := T.mk_rep y
      rw [QuotientGroup.eq] at this
      simpa [SupData.AB, Subgroup.mem_subgroupOf] using this
    refine ⟨Pi.single y ⟨endHom F V ((T.rep y)⁻¹ * b), T.endHom_mem_K hy⟩, ?_⟩
    rw [T.Φ_single]
    simp only
    rw [← map_mul, ← T.sup.commute_of_mem_B (T.rep_mem y) hy, mul_inv_cancel_left]

theorem mem_spanB_iff [Finite B] {z : Module.End F V} :
    z ∈ spanB B ↔ ∃ l, T.Φ l = z := by
  rw [← Subalgebra.mem_toSubmodule, ← T.range_Φ]
  rfl

/-- **`|R| = |K| ^ |B/A|`.** -/
theorem natCard_spanB [Finite B] [Nontrivial V] :
    Nat.card (spanB B) = Nat.card K ^ Nat.card (B ⧸ T.sup.AB) := by
  rw [← Nat.card_fun]
  refine (Nat.card_congr (Equiv.ofBijective (fun l => (⟨T.Φ l, (T.mem_spanB_iff).mpr ⟨l, rfl⟩⟩ :
    spanB B)) ⟨fun l m h => T.Φ_injective (congrArg Subtype.val h), fun z => ?_⟩)).symm
  obtain ⟨l, hl⟩ := (T.mem_spanB_iff).mp z.2
  exact ⟨l, Subtype.ext hl⟩

/-- Elements of the span of `B` commute with `K`. -/
theorem commute_K_of_mem_spanB {z : Module.End F V} (hz : z ∈ spanB B) {k : Module.End F V}
    (hk : k ∈ K) : z * k = k * z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact T.commute_K_of_mem_B hb hk
  | algebraMap c => exact Algebra.commutes c k
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- Conjugation by `G` preserves the span of `B`. -/
theorem conj_mem_spanB {g : V ≃ₗ[F] V} (hg : g ∈ G) {z : Module.End F V} (hz : z ∈ spanB B) :
    endHom F V g * z * endHom F V g⁻¹ ∈ spanB B := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change endHom F V g * endHom F V b * endHom F V g⁻¹ ∈ spanB B
    rw [← map_mul, ← map_mul]
    exact endHom_mem_spanB (T.sup.B_norm g hg b hb)
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, endHom_mul_inv]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) c
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have : endHom F V g * (x * y) * endHom F V g⁻¹ =
        (endHom F V g * x * endHom F V g⁻¹) * (endHom F V g * y * endHom F V g⁻¹) := by
      simp only [mul_assoc]
      rw [← mul_assoc (endHom F V g⁻¹) (endHom F V g), endHom_inv_mul, one_mul]
    rw [this]
    exact Subalgebra.mul_mem _ hx hy

/-- **[Sup76, Lemma 20.2]**: the centre of the span of `B` is `K`. -/
theorem mem_K_of_mem_center [Finite B] [Nontrivial V] {z : Module.End F V} (hz : z ∈ spanB B)
    (hcomm : ∀ w ∈ spanB B, z * w = w * z) : z ∈ K := by
  classical
  let _ : Field K := T.isField.toField
  have : Fintype (B ⧸ T.sup.AB) := Fintype.ofFinite _
  obtain ⟨l, rfl⟩ := (T.mem_spanB_iff).mp hz
  have hfix : ∀ x (hx : x ∈ B), (fun y => l y * T.χ y hx) = l := by
    intro x hx
    apply T.Φ_injective
    rw [← T.conj_Φ hx, ← hcomm _ (endHom_mem_spanB hx), mul_assoc, endHom_mul_inv, mul_one]
  have hsupp : ∀ y, l y ≠ 0 → y = 1 := by
    intro y hy
    rw [← T.mk_rep y, QuotientGroup.eq_one_iff]
    simp only [SupData.AB, Subgroup.mem_subgroupOf]
    refine T.sup.center_B (T.rep_mem y) fun x hx => ?_
    have h1 := congrFun (hfix x hx) y
    have h2 : T.χ y hx = 1 := by
      have := mul_left_cancel₀ hy (h1.trans (mul_one (l y)).symm)
      exact this
    have h3 : ⁅x, T.rep y⁆ = 1 := endHom_injective (by
      rw [map_one]
      exact congrArg Subtype.val h2)
    rw [commutatorElement_eq_one_iff_mul_comm] at h3
    exact h3.symm
  have hl : l = Pi.single 1 (l 1) := by
    funext y
    by_cases hy : y = 1
    · rw [hy, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hy]
      by_contra h
      exact hy (hsupp y h)
  rw [hl, T.Φ_single]
  have h1 : T.rep 1 ∈ A := by
    have := T.mk_rep 1
    rw [QuotientGroup.eq_one_iff] at this
    simpa [SupData.AB, Subgroup.mem_subgroupOf] using this
  exact K.mul_mem (l 1).2 (T.endHom_mem_K h1)

/-- **`R` is a simple ring.** -/
theorem isSimpleRing [Finite B] [Nontrivial V] : IsSimpleRing (spanB B) := by
  classical
  have : Nontrivial (spanB B) := ⟨⟨0, 1, fun h => by
    have := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one] at this
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using (LinearMap.congr_fun this v).symm)⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨r, hrI, hr0⟩ : ∃ r ∈ I, r ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (eq_bot_iff.mpr fun r hr => (TwoSidedIdeal.mem_bot _).mpr (h r hr))
  let S : AddSubgroup (Module.End F V) :=
    { carrier := {z | ∃ hz : z ∈ spanB B, (⟨z, hz⟩ : spanB B) ∈ I}
      add_mem' := fun ⟨hz, hzI⟩ ⟨hw, hwI⟩ => ⟨Subalgebra.add_mem _ hz hw, I.add_mem hzI hwI⟩
      zero_mem' := ⟨Subalgebra.zero_mem _, I.zero_mem⟩
      neg_mem' := fun ⟨hz, hzI⟩ => ⟨Subalgebra.neg_mem _ hz, I.neg_mem hzI⟩ }
  have hSK : ∀ k ∈ K, ∀ z ∈ S, k * z ∈ S := by
    rintro k hk z ⟨hz, hzI⟩
    exact ⟨Subalgebra.mul_mem _ (T.K_le_spanB hk) hz,
      I.mul_mem_left (⟨k, T.K_le_spanB hk⟩ : spanB B) _ hzI⟩
  have hSB : ∀ x ∈ B, ∀ z ∈ S, endHom F V x * z * endHom F V x⁻¹ ∈ S := by
    rintro x hx z ⟨hz, hzI⟩
    have hx1 := endHom_mem_spanB hx
    have hx2 := endHom_mem_spanB (B.inv_mem hx)
    refine ⟨Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hx1 hz) hx2, ?_⟩
    exact I.mul_mem_right _ (⟨_, hx2⟩ : spanB B) (I.mul_mem_left (⟨_, hx1⟩ : spanB B) _ hzI)
  obtain ⟨l, hl⟩ := (T.mem_spanB_iff).mp r.2
  have hl0 : l ≠ 0 := by
    rintro rfl
    apply hr0
    apply Subtype.ext
    rw [← hl, map_zero]
    rfl
  obtain ⟨y, c, hc, hmem, hmemI⟩ := T.exists_single_mem S hSK hSB l hl0 (by
    rw [hl]
    exact ⟨r.2, hrI⟩)
  -- `c · rep y` is a unit of `R`
  have hc0 : (c : Module.End F V) ≠ 0 := fun h => hc (Subtype.ext h)
  obtain ⟨a, ha, hac⟩ := T.exists_mem_A_of_mem_K c.2 hc0
  have hu : (⟨_, hmem⟩ : spanB B) * ⟨endHom F V (T.rep y)⁻¹ * endHom F V a⁻¹,
      Subalgebra.mul_mem _ (endHom_mem_spanB (B.inv_mem (T.rep_mem y)))
        (endHom_mem_spanB (B.inv_mem (T.sup.A_le_B ha)))⟩ = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, OneMemClass.coe_one]
    rw [← hac, ← map_mul, ← map_mul, ← map_mul]
    group
    exact map_one _
  rw [← TwoSidedIdeal.one_mem_iff, ← hu]
  exact I.mul_mem_right _ _ hmemI

end TwistData

end ShortestVectorLIP.HM16
