import ShortestVectorLIP.Groups.HM16.Structure.GroupLemmas

/-!
# The subgroups `A ≤ B ≤ C` of [Sup76, §§19–20] (M5, workstream WS1)

Abstract group theory behind [Ser96, Lemma 2.2] (from [Sup76, §19.2, Thm 19.3, Thm 20.5,
Cor 20.3.1]). Inside a group `Γ`, let `G` be solvable, `A` a maximal abelian subgroup of `G`
normalized by `G`, `C = C_G(A)`, and `A ≤ B ≤ C` normalized by `G` with `⁅B, B⁆ ≤ A`: these
hypotheses are `SupData G A B C`. Some results also need `BMax G A B C`: `B` is maximal among the
subgroups `A ≤ X ≤ C` normalized by `G` with `⁅X, X⁆ ≤ A`.

## Main results

* `SupData.center_B`: `Z(B) = A` ([Sup76, Lemma 19.2]).
* `SupData.mem_A_of_commute_B`: `C_G(B) = A` ([Sup76, Cor 19.3.2]), assuming `BMax`.
* `SupData.mem_B_of_commutator_mem`: `C_C(B/A) = B` ([Sup76, Thm 19.3]; [Ser96, Lemma 2.2(i)]),
  given an injective homomorphism of `A` into a field (Dedekind's lemma replaces Suprunenko's
  symplectic basis, Thm 19.2).
* `SupData.pow_rad_mem_A`: if `x ^ n ∈ A` for all `x ∈ B`, then `x ^ rad(n) ∈ A`: the exponent of
  `B/A` is squarefree ([Sup76, Thm 20.5]).
* `SupData.exists_orderOf_eq_of_dvd`: every prime dividing `|B/A|` is the order of an element
  of `A` ([Sup76, Cor 20.3.1]).
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

variable {Γ : Type*} [Group Γ]

/-- The hypotheses of [Sup76, §§19.2–20.2] on `A ≤ B ≤ C ≤ G`, except the maximality of `B`
(`BMax`), which only some results need. -/
structure SupData (G A B C : Subgroup Γ) : Prop where
  solvable : Group.IsSolvable G
  A_le_B : A ≤ B
  B_le_C : B ≤ C
  C_le_G : C ≤ G
  A_norm : ∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A
  B_norm : ∀ g ∈ G, ∀ b ∈ B, g * b * g⁻¹ ∈ B
  A_comm : ∀ a ∈ A, ∀ a' ∈ A, a * a' = a' * a
  A_max : ∀ X : Subgroup Γ, X ≤ G → (∀ g ∈ G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) →
    (∀ x ∈ X, ∀ y ∈ X, x * y = y * x) → A ≤ X → X ≤ A
  C_eq : ∀ g, g ∈ C ↔ g ∈ G ∧ ∀ a ∈ A, g * a = a * g
  B_comm : ∀ x ∈ B, ∀ y ∈ B, ⁅x, y⁆ ∈ A

/-- `B` is maximal among the subgroups `A ≤ X ≤ C` normalized by `G` with `⁅X, X⁆ ≤ A`
([Sup76, §20.2], conditions (i)–(iii)). -/
def BMax (G A B C : Subgroup Γ) : Prop :=
  ∀ X : Subgroup Γ, A ≤ X → X ≤ C → (∀ g ∈ G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) →
    (∀ x ∈ X, ∀ y ∈ X, ⁅x, y⁆ ∈ A) → B ≤ X → X ≤ B

namespace SupData

variable {G A B C : Subgroup Γ} (D : SupData G A B C)
include D

theorem C_norm : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C := by
  intro g hg c hc
  rw [D.C_eq] at hc ⊢
  refine ⟨G.mul_mem (G.mul_mem hg hc.1) (G.inv_mem hg), fun a ha => ?_⟩
  have ha' : g⁻¹ * a * g⁻¹⁻¹ ∈ A := D.A_norm _ (G.inv_mem hg) a ha
  rw [inv_inv] at ha'
  have h := hc.2 _ ha'
  calc g * c * g⁻¹ * a = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by group
    _ = g * (g⁻¹ * a * g * c) * g⁻¹ := by rw [h]
    _ = a * (g * c * g⁻¹) := by group

/-- Elements of `C` commute with `A`. -/
theorem commute_of_mem_C {c : Γ} (hc : c ∈ C) {a : Γ} (ha : a ∈ A) : c * a = a * c :=
  ((D.C_eq c).mp hc).2 a ha

/-- Elements of `B` commute with `A`. -/
theorem commute_of_mem_B {b : Γ} (hb : b ∈ B) {a : Γ} (ha : a ∈ A) : b * a = a * b :=
  D.commute_of_mem_C (D.B_le_C hb) ha

theorem B_le_G : B ≤ G := D.B_le_C.trans D.C_le_G

theorem A_le_G : A ≤ G := D.A_le_B.trans D.B_le_G

/-- A commutator of elements of `B` commutes with every element of `B`. -/
theorem commute_commutator {x y z : Γ} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    z * ⁅x, y⁆ = ⁅x, y⁆ * z :=
  D.commute_of_mem_B hz (D.B_comm x hx y hy)

/-- **[Sup76, Lemma 19.2]**: the centre of `B` is `A`. -/
theorem center_B {x : Γ} (hx : x ∈ B) (hcomm : ∀ y ∈ B, x * y = y * x) : x ∈ A := by
  let Z : Subgroup Γ := B ⊓ Subgroup.centralizer (B : Set Γ)
  have hZ : Z ≤ A := by
    refine D.A_max Z (inf_le_left.trans D.B_le_G) (fun g hg z hz => ?_)
      (fun z hz w hw => ?_) (fun a ha => Subgroup.mem_inf.mpr ⟨D.A_le_B ha, ?_⟩)
    · obtain ⟨hzB, hzc⟩ := Subgroup.mem_inf.mp hz
      refine Subgroup.mem_inf.mpr ⟨D.B_norm g hg z hzB, Subgroup.mem_centralizer_iff.mpr ?_⟩
      intro y hy
      have hy' : g⁻¹ * y * g⁻¹⁻¹ ∈ B := D.B_norm _ (G.inv_mem hg) y hy
      rw [inv_inv] at hy'
      have h := (Subgroup.mem_centralizer_iff.mp hzc) _ hy'
      calc y * (g * z * g⁻¹) = g * ((g⁻¹ * y * g) * z) * g⁻¹ := by group
        _ = g * (z * (g⁻¹ * y * g)) * g⁻¹ := by rw [h]
        _ = g * z * g⁻¹ * y := by group
    · exact (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hz).2 w
        (Subgroup.mem_inf.mp hw).1).symm
    · rw [Subgroup.mem_centralizer_iff]
      intro y hy
      exact D.commute_of_mem_B hy ha
  exact hZ (Subgroup.mem_inf.mpr ⟨hx, Subgroup.mem_centralizer_iff.mpr fun y hy =>
    (hcomm y hy).symm⟩)

/-- **[Sup76, Cor 19.3.2]**: the centralizer of `B` in `G` is `A`. -/
theorem mem_A_of_commute_B (hBmax : BMax G A B C) {g : Γ} (hg : g ∈ G)
    (hcomm : ∀ x ∈ B, g * x = x * g) : g ∈ A := by
  let Y : Subgroup Γ := G ⊓ Subgroup.centralizer (B : Set Γ)
  have hYC : Y ≤ C := fun y hy => (D.C_eq y).mpr ⟨hy.1, fun a ha =>
    ((Subgroup.mem_centralizer_iff.mp hy.2) a (D.A_le_B ha)).symm⟩
  have hYnorm : ∀ g ∈ G, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y := by
    intro g hg y hy
    refine ⟨G.mul_mem (G.mul_mem hg hy.1) (G.inv_mem hg), Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    have hx' : g⁻¹ * x * g⁻¹⁻¹ ∈ B := D.B_norm _ (G.inv_mem hg) x hx
    rw [inv_inv] at hx'
    have h := (Subgroup.mem_centralizer_iff.mp hy.2) _ hx'
    calc x * (g * y * g⁻¹) = g * ((g⁻¹ * x * g) * y) * g⁻¹ := by group
      _ = g * (y * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
      _ = g * y * g⁻¹ * x := by group
  have hAY : A ≤ Y := fun a ha => ⟨D.A_le_G ha, Subgroup.mem_centralizer_iff.mpr fun x hx =>
    (D.commute_of_mem_B hx ha)⟩
  have hgY : g ∈ Y := ⟨hg, Subgroup.mem_centralizer_iff.mpr fun x hx => (hcomm x hx).symm⟩
  by_contra hgA
  have hne : ¬ Y ≤ A := fun h => hgA (h hgY)
  obtain ⟨Y₁, hAY₁, hY₁Y, hY₁A, hY₁norm, hY₁comm⟩ :=
    exists_abelian_mod D.solvable inf_le_left hYnorm D.A_norm hAY
      (fun a ha y hy => ((Subgroup.mem_centralizer_iff.mp hy.2) a (D.A_le_B ha)))
      hne
  have hX : B ⊔ Y₁ ≤ B := by
    refine hBmax (B ⊔ Y₁) (D.A_le_B.trans le_sup_left) (sup_le D.B_le_C (hY₁Y.trans hYC))
      (normalizes_sup D.B_norm hY₁norm) ?_ le_sup_left
    refine commutator_mem_of_mem_sup ?_ ?_
    · rintro s (hs | hs) a ha
      · exact D.commute_of_mem_B hs ha
      · exact D.commute_of_mem_C (hYC (hY₁Y hs)) ha
    · rintro x (hx | hx) y (hy | hy)
      · exact D.B_comm x hx y hy
      · have := (Subgroup.mem_centralizer_iff.mp (hY₁Y hy).2) x hx
        rw [commutatorElement_def, this]
        simp [A.one_mem]
      · have := (Subgroup.mem_centralizer_iff.mp (hY₁Y hx).2) y hy
        rw [commutatorElement_def, ← this]
        simp [A.one_mem]
      · exact hY₁comm x hx y hy
  apply hY₁A
  intro y hy
  have hyB : y ∈ B := hX (Subgroup.mem_sup_right hy)
  exact D.center_B hyB fun x hx => ((Subgroup.mem_centralizer_iff.mp (hY₁Y hy).2) x hx).symm

/-! ### The quotient `B / A` -/

/-- `A` as a subgroup of `B`. -/
def AB (_D : SupData G A B C) : Subgroup B := A.subgroupOf B

instance normal_AB : D.AB.Normal where
  conj_mem := by
    intro n hn g
    simp only [AB, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hn ⊢
    rw [D.commute_of_mem_B g.2 hn, mul_inv_cancel_right]
    exact hn

theorem mk_mul_comm (x y : B) :
    (QuotientGroup.mk x : B ⧸ D.AB) * QuotientGroup.mk y =
      QuotientGroup.mk y * QuotientGroup.mk x := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  simp only [AB, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]
  have := D.B_comm _ (B.inv_mem y.2) _ (B.inv_mem x.2)
  rw [commutatorElement_def, inv_inv, inv_inv] at this
  simpa [mul_assoc] using this

/-- `B / A` is abelian. -/
instance commGroup : CommGroup (B ⧸ D.AB) :=
  { (inferInstance : Group (B ⧸ D.AB)) with
    mul_comm := fun x y => by
      induction x using QuotientGroup.induction_on
      induction y using QuotientGroup.induction_on
      exact D.mk_mul_comm _ _ }

theorem mk_eq_one_iff (x : B) : (QuotientGroup.mk x : B ⧸ D.AB) = 1 ↔ (x : Γ) ∈ A := by
  rw [QuotientGroup.eq_one_iff]
  rfl

theorem mk_pow_eq_one_iff (x : B) (n : ℕ) :
    (QuotientGroup.mk x : B ⧸ D.AB) ^ n = 1 ↔ (x : Γ) ^ n ∈ A := by
  rw [← QuotientGroup.mk_pow, mk_eq_one_iff, Subgroup.coe_pow]

/-! ### Faithfulness of `C / B` on `B / A` -/

/-- The character `x ↦ j ⁅c, x⁆` of `B / A`, for `c` centralizing `A` and `B / A`. -/
noncomputable def commChar {L : Type*} [Monoid L] (j : A →* L) (c : Γ)
    (hcA : ∀ a ∈ A, c * a = a * c) (hcB : ∀ x ∈ B, ⁅c, x⁆ ∈ A) : B ⧸ D.AB →* L :=
  QuotientGroup.lift D.AB
    { toFun := fun x => j ⟨⁅c, (x : Γ)⁆, hcB x x.2⟩
      map_one' := by
        rw [← map_one j]
        congr 1
        exact Subtype.ext (by simp)
      map_mul' := fun x y => by
        rw [← map_mul j]
        congr 1
        refine Subtype.ext ?_
        simp only [Subgroup.coe_mul]
        rw [commutator_mul_right_eq, mul_assoc ⁅c, (x : Γ)⁆ (x : Γ),
          D.commute_of_mem_B x.2 (hcB y y.2), ← mul_assoc, mul_inv_cancel_right] }
    (fun a ha => by
      simp only [MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← map_one j]
      congr 1
      refine Subtype.ext ?_
      simp only [OneMemClass.coe_one]
      rw [commutatorElement_def, hcA _ (Subgroup.mem_subgroupOf.mp ha)]
      group)

theorem commChar_mk {L : Type*} [Monoid L] (j : A →* L) (c : Γ)
    (hcA : ∀ a ∈ A, c * a = a * c) (hcB : ∀ x ∈ B, ⁅c, x⁆ ∈ A) (x : B) :
    D.commChar j c hcA hcB (QuotientGroup.mk x) = j ⟨⁅c, (x : Γ)⁆, hcB x x.2⟩ := rfl

/-- **[Sup76, Thm 19.3]; [Ser96, Lemma 2.2(i)]**: an element of `C` centralizing `B / A` lies in
`B`. Here `A` embeds in a field `L` (in the application, `A = K^×`). -/
theorem mem_B_of_commutator_mem (hBmax : BMax G A B C) [Finite B] {L : Type*} [Field L]
    (j : A →* L)
    (hj : Function.Injective j) {c : Γ} (hc : c ∈ C) (hcB : ∀ x ∈ B, ⁅c, x⁆ ∈ A) : c ∈ B := by
  classical
  have hcA : ∀ a ∈ A, c * a = a * c := fun a ha => D.commute_of_mem_C hc ha
  -- characters of elements of `B`
  have hbA : ∀ b : B, ∀ a ∈ A, (b : Γ) * a = a * b := fun b a ha => D.commute_of_mem_B b.2 ha
  have hbB : ∀ b : B, ∀ x ∈ B, ⁅(b : Γ), x⁆ ∈ A := fun b x hx => D.B_comm _ b.2 x hx
  let Ψ : B ⧸ D.AB → (B ⧸ D.AB →* L) := fun y =>
    D.commChar j (Quotient.out y : B) (hbA _) (hbB _)
  have hΨ : Function.Injective Ψ := by
    intro y y' h
    rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y', QuotientGroup.eq]
    simp only [AB, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    set b := (Quotient.out y : B)
    set b' := (Quotient.out y' : B)
    refine D.center_B (B.mul_mem (B.inv_mem b.2) b'.2) fun x hx => ?_
    have h1 := congrArg (fun χ : B ⧸ D.AB →* L => χ (QuotientGroup.mk ⟨x, hx⟩)) h
    simp only [Ψ, commChar_mk] at h1
    have h2 : ⁅(b : Γ), x⁆ = ⁅(b' : Γ), x⁆ := congrArg Subtype.val (hj h1)
    simp only [commutatorElement_def] at h2
    calc (b : Γ)⁻¹ * b' * x = (b : Γ)⁻¹ * (b' * x * (b' : Γ)⁻¹ * x⁻¹) * x * b' := by group
      _ = (b : Γ)⁻¹ * (b * x * (b : Γ)⁻¹ * x⁻¹) * x * b' := by rw [h2]
      _ = x * ((b : Γ)⁻¹ * b') := by group
  have hcard : Nat.card (B ⧸ D.AB →* L) ≤ Nat.card (B ⧸ D.AB) := natCard_monoidHom_le _ _
  have hfin : Finite (B ⧸ D.AB →* L) := by
    have : Fintype (B ⧸ D.AB) := Fintype.ofFinite _
    exact Cardinal.lt_aleph0_iff_finite.mp
      (linearIndependent_monoidHom (B ⧸ D.AB) L).lt_aleph0_of_finite
  have hsurj := (hΨ.bijective_of_nat_card_le hcard).2
  obtain ⟨y, hy⟩ := hsurj (D.commChar j c hcA hcB)
  set b := (Quotient.out y : B)
  have hb : ∀ x ∈ B, ⁅(b : Γ), x⁆ = ⁅c, x⁆ := fun x hx => by
    have h1 := congrArg (fun χ : B ⧸ D.AB →* L => χ (QuotientGroup.mk ⟨x, hx⟩)) hy
    simp only [Ψ, commChar_mk] at h1
    exact congrArg Subtype.val (hj h1)
  have hcG : c ∈ G := D.C_le_G hc
  have hbc : (b : Γ)⁻¹ * c ∈ A := by
    refine D.mem_A_of_commute_B hBmax (G.mul_mem (G.inv_mem (D.B_le_G b.2)) hcG) fun x hx => ?_
    have h2 := hb x hx
    simp only [commutatorElement_def] at h2
    calc (b : Γ)⁻¹ * c * x = (b : Γ)⁻¹ * (c * x * c⁻¹ * x⁻¹) * x * c := by group
      _ = (b : Γ)⁻¹ * (b * x * (b : Γ)⁻¹ * x⁻¹) * x * c := by rw [h2]
      _ = x * ((b : Γ)⁻¹ * c) := by group
  have : c = b * ((b : Γ)⁻¹ * c) := by group
  rw [this]
  exact B.mul_mem b.2 (D.A_le_B hbc)

/-! ### The exponent of `B / A` -/

/-- **[Sup76, Thm 20.5]**: the exponent of `B / A` is squarefree. If `x ^ n ∈ A` for all
`x ∈ B`, then `x ^ rad(n) ∈ A`. -/
theorem pow_rad_mem_A [Finite B] {n : ℕ} (hn : 0 < n) (hpow : ∀ x ∈ B, x ^ n ∈ A) :
    ∀ x ∈ B, x ^ (∏ q ∈ n.primeFactors, q) ∈ A := by
  set m := Monoid.exponent (B ⧸ D.AB) with hm
  have hmn : m ∣ n := Monoid.exponent_dvd_of_forall_pow_eq_one fun y => by
    induction y using QuotientGroup.induction_on with
    | H x => exact (D.mk_pow_eq_one_iff x n).mpr (hpow x x.2)
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq ⟨k, hk⟩
    -- `β = m / q`
    set β := m / q with hβ
    have hβm : β * q = m := Nat.div_mul_cancel ⟨q * k, by rw [hk]; ring⟩
    have hβ0 : 0 < β := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hβm; omega
    have hβlt : β < m := by
      rw [← hβm]
      exact lt_mul_of_one_lt_right hβ0 hq.one_lt
    have hβ' : β = q * k := by
      apply Nat.eq_of_mul_eq_mul_right hq.pos
      rw [hβm, hk]
      ring
    have hmββ : m ∣ β * β := ⟨k, by rw [hβ', hk]; ring⟩
    -- commutators of `B` have order dividing `m`
    have hcm : ∀ x ∈ B, ∀ z ∈ B, ⁅x, z⁆ ^ m = 1 := by
      intro x hx z hz
      rw [← commutator_pow_left_eq (D.commute_commutator hx hz hx)]
      have hxm : x ^ m ∈ A := (D.mk_pow_eq_one_iff ⟨x, hx⟩ m).mp (Monoid.pow_exponent_eq_one _)
      rw [commutatorElement_def, ← D.commute_of_mem_B hz hxm]
      group
    -- the subgroup generated by `A` and the `β`-th powers is abelian
    let S : Set Γ := {y | ∃ x ∈ B, y = x ^ β} ∪ A
    have hSB : ∀ s ∈ S, s ∈ B := by
      rintro s (⟨x, hx, rfl⟩ | hs)
      · exact B.pow_mem hx β
      · exact D.A_le_B hs
    have hcommS : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ (⊥ : Subgroup Γ) := by
      rintro x (⟨x₀, hx₀, rfl⟩ | hx) y (⟨y₀, hy₀, rfl⟩ | hy)
      · rw [Subgroup.mem_bot,
          commutator_pow_left_eq (D.commute_commutator hx₀ (B.pow_mem hy₀ β) hx₀),
          commutator_pow_right_eq (D.commute_commutator hx₀ hy₀ hy₀), ← pow_mul]
        obtain ⟨t, ht⟩ := hmββ
        rw [ht, pow_mul, hcm x₀ hx₀ y₀ hy₀, one_pow]
      · rw [Subgroup.mem_bot, commutatorElement_def, D.commute_of_mem_B (B.pow_mem hx₀ β) hy]
        group
      · rw [Subgroup.mem_bot, commutatorElement_def, ← D.commute_of_mem_B (B.pow_mem hy₀ β) hx]
        group
      · rw [Subgroup.mem_bot, commutatorElement_def, D.A_comm x hx y hy]
        group
    have hDA : Subgroup.closure S ≤ A := by
      refine D.A_max _ ((Subgroup.closure_le _).mpr fun s hs => D.B_le_G (hSB s hs))
        (normalizes_closure ?_) (fun x hx y hy => ?_) (fun a ha => Subgroup.subset_closure
          (Or.inr ha))
      · rintro g hg s (⟨x, hx, rfl⟩ | hs)
        · exact Or.inl ⟨g * x * g⁻¹, D.B_norm g hg x hx, by rw [conj_pow]⟩
        · exact Or.inr (D.A_norm g hg s hs)
      · have := commutator_mem_of_mem_closure (fun s _ a ha => by
          rw [Subgroup.mem_bot.mp ha, mul_one, one_mul]) hcommS x hx y hy
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
        exact this
    have hpowβ : ∀ y : B ⧸ D.AB, y ^ β = 1 := by
      intro y
      induction y using QuotientGroup.induction_on with
      | H x =>
        exact (D.mk_pow_eq_one_iff x β).mpr (hDA (Subgroup.subset_closure (Or.inl ⟨x, x.2, rfl⟩)))
    have hdvd : m ∣ β := Monoid.exponent_dvd_of_forall_pow_eq_one hpowβ
    exact absurd (Nat.le_of_dvd hβ0 hdvd) (not_le.mpr hβlt)
  have hmrad : m ∣ ∏ q ∈ n.primeFactors, q := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hmn hn.ne')
  intro x hx
  rw [← D.mk_pow_eq_one_iff ⟨x, hx⟩]
  obtain ⟨t, ht⟩ := hmrad
  rw [ht, pow_mul, Monoid.pow_exponent_eq_one, one_pow]

/-- **[Sup76, Cor 20.3.1]**: a prime dividing `|B / A|` is the order of an element of `A`. -/
theorem exists_orderOf_eq_of_dvd [Finite B] {q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ Nat.card (B ⧸ D.AB)) : ∃ a ∈ A, orderOf a = q := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fintype (B ⧸ D.AB) := Fintype.ofFinite _
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card (G := B ⧸ D.AB) q
    (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have hxA : (x : Γ) ∉ A := by
    intro h
    have : (QuotientGroup.mk x : B ⧸ D.AB) = 1 := (D.mk_eq_one_iff x).mpr h
    rw [this, orderOf_one] at hy
    exact hq.one_lt.ne' hy.symm
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ B, (x : Γ) * z ≠ z * x := by
    by_contra h
    push Not at h
    exact hxA (D.center_B x.2 h)
  have hxq : (x : Γ) ^ q ∈ A := (D.mk_pow_eq_one_iff x q).mp (by rw [← hy, pow_orderOf_eq_one])
  refine ⟨⁅(x : Γ), z⁆, D.B_comm _ x.2 z hz, orderOf_eq_prime ?_ ?_⟩
  · rw [← commutator_pow_left_eq (D.commute_commutator x.2 hz x.2), commutatorElement_def,
      ← D.commute_of_mem_B hz hxq]
    group
  · rwa [Ne, commutatorElement_eq_one_iff_mul_comm]

end SupData

end ShortestVectorLIP.HM16
