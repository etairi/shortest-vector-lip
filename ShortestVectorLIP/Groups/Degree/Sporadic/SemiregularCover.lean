import ShortestVectorLIP.Groups.Degree.Sporadic.Register
import ShortestVectorLIP.Groups.Degree.Transport

/-!
# Semiregular certificates on covers (M10 data plan §6, row `Fi₂₂`; toolkits T0, T5)

Classification-free tools for a degree bound from an elementary abelian group `r²` with an element
acting semiregularly on it (the plan's "SR" certificates, e.g. `5²:12` for `Fi₂₂`,
`docs/notes/M10-data-plan.md`, §6; `docs/notes/M10-phase0b.md`, §5):

* `le_finrank_of_semiregular_pair_of_cover`: let `π : L →* X` be a central extension whose kernel
  has order prime to the prime `r`. If `u₁, u₂ ∈ X` commute, have order dividing `r`, are
  independent (`u₁ ^ a * u₂ ^ b ≠ 1` for `a, b < r` not both `0`), and
  `x * u₁ = u₁ ^ α * u₂ ^ β * x`,
  `x * u₂ = u₁ ^ γ * u₂ ^ δ * x` with `A = !![α, γ; β, δ]` such that `A ^ j` fixes no nonzero vector
  of `(ZMod r)²` for `0 < j < e`, then every faithful complex representation of `L` has dimension at
  least `e`: the `r`-element lifts span a group `r²` on which a lift of `x` acts semiregularly
  (toolkit T0), and toolkit T5 (`le_finrank_of_semiregular`) applies;
* `degreeBound_of_semiregular_pair`: the same as a `DegreeBound` when every finite perfect central
  extension of `X` has kernel of order prime to `r`;
* `regSRCheck`, `regSRCheck_sound`: a kernel-friendly Boolean check of the relations above on
  encodings of group elements computed by a register program (`Register.lean`).

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T5), §6; `docs/notes/M10-phase0b.md`, §5.
-/

namespace ShortestVectorLIP.Degree

open Module
open scoped Matrix

/-! ## The Boolean check -/

/-- `∀ a b < n` with `(a, b) ≠ (0, 0)`, `t a b`. -/
noncomputable def regAllPairs (n : ℕ) (t : ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => (a == 0 && b == 0) || t a b

theorem regAllPairs_spec {n : ℕ} {t : ℕ → ℕ → Bool} (h : regAllPairs n t = true) {a b : ℕ}
    (ha : a < n) (hb : b < n) (hab : ¬ (a = 0 ∧ b = 0)) : t a b = true := by
  unfold regAllPairs at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr hb)
  rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h2
  exact h2.resolve_left hab

/-- **The semiregular-pair check**: run `prog` on `regs`; with `U₁, U₂, H` the registers `i₁, i₂,
ih`, check `U₁ ^ r = U₂ ^ r = 1`, `U₁ U₂ = U₂ U₁`, `H U₁ = U₁ ^ α U₂ ^ β H`,
`H U₂ = U₁ ^ γ U₂ ^ δ H`, and `ne (U₁ ^ a U₂ ^ b)` for `a, b < r` not both `0`. -/
noncomputable def regSRCheck (mul : ℕ → ℕ → ℕ) (one : ℕ) (ne : ℕ → Bool) (prog : List (ℕ × ℕ))
    (regs : List ℕ) (i₁ i₂ ih r α β γ δ : ℕ) : Bool :=
  regRun mul one prog regs fun R =>
    regStrictB (regGet R i₁ one) fun U₁ =>
      regStrictB (regGet R i₂ one) fun U₂ =>
        regStrictB (regGet R ih one) fun H =>
          Nat.beq (regPow mul one U₁ r) one && Nat.beq (regPow mul one U₂ r) one &&
            Nat.beq (mul U₁ U₂) (mul U₂ U₁) &&
            Nat.beq (mul H U₁) (mul (mul (regPow mul one U₁ α) (regPow mul one U₂ β)) H) &&
            Nat.beq (mul H U₂) (mul (mul (regPow mul one U₁ γ) (regPow mul one U₂ δ)) H) &&
            regAllPairs r fun a b => ne (mul (regPow mul one U₁ a) (regPow mul one U₂ b))

/-- **Soundness of the semiregular-pair check** in a monoid. -/
theorem regSRCheck_sound {G : Type*} [Monoid G] {R : ℕ → G → Prop} {mul : ℕ → ℕ → ℕ} {one : ℕ}
    {ne : ℕ → Bool} (hone : R one 1) (hmul : ∀ X Y a b, R X a → R Y b → R (mul X Y) (a * b))
    (hdet : ∀ X a b, R X a → R X b → a = b) (hne : ∀ X a, R X a → ne X = true → a ≠ 1)
    {prog : List (ℕ × ℕ)} {Ps : List ℕ} {Gs : List G} (hPG : List.Forall₂ R Ps Gs)
    {i₁ i₂ ih r α β γ δ : ℕ} (h : regSRCheck mul one ne prog Ps i₁ i₂ ih r α β γ δ = true) :
    ∃ u₁ u₂ x : G, u₁ ^ r = 1 ∧ u₂ ^ r = 1 ∧ u₁ * u₂ = u₂ * u₁ ∧
      x * u₁ = u₁ ^ α * u₂ ^ β * x ∧ x * u₂ = u₁ ^ γ * u₂ ^ δ * x ∧
      ∀ a < r, ∀ b < r, ¬ (a = 0 ∧ b = 0) → u₁ ^ a * u₂ ^ b ≠ 1 := by
  unfold regSRCheck at h
  rw [regRun_eq, regStrictB_eq, regStrictB_eq, regStrictB_eq, regGet_eq, regGet_eq,
    regGet_eq] at h
  have hsim := forall₂_regRun hone hmul prog hPG
  have h1 := forall₂_getD_reg hsim hone i₁
  have h2 := forall₂_getD_reg hsim hone i₂
  have hh := forall₂_getD_reg hsim hone ih
  set u₁ := (regRunG prog Gs).getD i₁ 1
  set u₂ := (regRunG prog Gs).getD i₂ 1
  set x := (regRunG prog Gs).getD ih 1
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hp₁, hp₂⟩, hc⟩, hx₁⟩, hx₂⟩, hall⟩ := h
  have hpow := fun {X : ℕ} {a : G} (hX : R X a) (n : ℕ) => regPow_rel hone hmul hX n
  refine ⟨u₁, u₂, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp := hpow h1 r
    rw [Nat.eq_of_beq_eq_true hp₁] at hp
    exact hdet _ _ _ hp hone
  · have hp := hpow h2 r
    rw [Nat.eq_of_beq_eq_true hp₂] at hp
    exact hdet _ _ _ hp hone
  · have hl := hmul _ _ _ _ h1 h2
    rw [Nat.eq_of_beq_eq_true hc] at hl
    exact hdet _ _ _ hl (hmul _ _ _ _ h2 h1)
  · have hl := hmul _ _ _ _ hh h1
    rw [Nat.eq_of_beq_eq_true hx₁] at hl
    exact hdet _ _ _ hl (hmul _ _ _ _ (hmul _ _ _ _ (hpow h1 α) (hpow h2 β)) hh)
  · have hl := hmul _ _ _ _ hh h2
    rw [Nat.eq_of_beq_eq_true hx₂] at hl
    exact hdet _ _ _ hl (hmul _ _ _ _ (hmul _ _ _ _ (hpow h1 γ) (hpow h2 δ)) hh)
  · intro a ha b hb hab
    exact hne _ _ (hmul _ _ _ _ (hpow h1 a) (hpow h2 b)) (regAllPairs_spec hall ha hb hab)

/-! ## The bound on covers -/

section Cover

variable {G : Type*} [Group G]

/-- The element `u₁ ^ (v 0).val * u₂ ^ (v 1).val` of the group generated by `u₁, u₂`. -/
def srElt (u₁ u₂ : G) {r : ℕ} (v : Fin 2 → ZMod r) : G := u₁ ^ (v 0).val * u₂ ^ (v 1).val

/-- `u ^ (n : ZMod r).val = u ^ n` if `u ^ r = 1`. -/
theorem sr_pow_val_natCast {u : G} {r : ℕ} (hu : u ^ r = 1) (n : ℕ) :
    u ^ ((n : ZMod r)).val = u ^ n := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod n hu]

/-- Rearranging commuting powers:
`u₁ ^ a * u₂ ^ b * (u₁ ^ c * u₂ ^ d) = u₁ ^ (a + c) * u₂ ^ (b + d)`. -/
theorem sr_mul_mul {u₁ u₂ : G} (hc : u₁ * u₂ = u₂ * u₁) (a b c d : ℕ) :
    u₁ ^ a * u₂ ^ b * (u₁ ^ c * u₂ ^ d) = u₁ ^ (a + c) * u₂ ^ (b + d) := by
  have h : u₂ ^ b * u₁ ^ c = u₁ ^ c * u₂ ^ b := (((Commute.pow_pow hc.symm b c))).eq
  rw [pow_add, pow_add, mul_assoc, ← mul_assoc (u₂ ^ b), h, mul_assoc, mul_assoc]

/-- `srElt` is additive. -/
theorem srElt_add {r : ℕ} [NeZero r] {u₁ u₂ : G} (h₁ : u₁ ^ r = 1) (h₂ : u₂ ^ r = 1)
    (hc : u₁ * u₂ = u₂ * u₁) (v w : Fin 2 → ZMod r) :
    srElt u₁ u₂ (v + w) = srElt u₁ u₂ v * srElt u₁ u₂ w := by
  unfold srElt
  rw [sr_mul_mul hc, Pi.add_apply, Pi.add_apply, ZMod.val_add, ZMod.val_add,
    ← pow_eq_pow_mod _ h₁, ← pow_eq_pow_mod _ h₂]

theorem srElt_zero {u₁ u₂ : G} {r : ℕ} : srElt u₁ u₂ (0 : Fin 2 → ZMod r) = 1 := by
  simp [srElt]

/-- Powers of `srElt`: `srElt v ^ n = srElt (n • v)`. -/
theorem srElt_pow {r : ℕ} [NeZero r] {u₁ u₂ : G} (h₁ : u₁ ^ r = 1) (h₂ : u₂ ^ r = 1)
    (hc : u₁ * u₂ = u₂ * u₁) (v : Fin 2 → ZMod r) :
    ∀ n : ℕ, srElt u₁ u₂ v ^ n = srElt u₁ u₂ (n • v)
  | 0 => by rw [pow_zero, zero_smul, srElt_zero]
  | n + 1 => by
    rw [pow_succ, srElt_pow h₁ h₂ hc v n, ← srElt_add h₁ h₂ hc, succ_nsmul]

/-- `srElt v` has order dividing `r`. -/
theorem srElt_pow_r {r : ℕ} [NeZero r] {u₁ u₂ : G} (h₁ : u₁ ^ r = 1) (h₂ : u₂ ^ r = 1)
    (hc : u₁ * u₂ = u₂ * u₁) (v : Fin 2 → ZMod r) : srElt u₁ u₂ v ^ r = 1 := by
  rw [srElt_pow h₁ h₂ hc, ← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_self, zero_smul,
    srElt_zero]

/-- `srElt` is injective when `u₁, u₂` are independent. -/
theorem srElt_eq_zero {r : ℕ} [NeZero r] {u₁ u₂ : G}
    (hind : ∀ a < r, ∀ b < r, ¬ (a = 0 ∧ b = 0) → u₁ ^ a * u₂ ^ b ≠ 1) {v : Fin 2 → ZMod r}
    (hv : srElt u₁ u₂ v = 1) : v = 0 := by
  by_contra hne
  refine hind _ (ZMod.val_lt (v 0)) _ (ZMod.val_lt (v 1)) ?_ hv
  rintro ⟨h0, h1⟩
  apply hne
  funext i
  fin_cases i
  · exact (ZMod.val_eq_zero _).mp h0
  · exact (ZMod.val_eq_zero _).mp h1

/-- `srElt` is injective when `u₁, u₂` are independent (two-sided form). -/
theorem srElt_injective {r : ℕ} [NeZero r] {u₁ u₂ : G} (h₁ : u₁ ^ r = 1) (h₂ : u₂ ^ r = 1)
    (hc : u₁ * u₂ = u₂ * u₁)
    (hind : ∀ a < r, ∀ b < r, ¬ (a = 0 ∧ b = 0) → u₁ ^ a * u₂ ^ b ≠ 1) {v w : Fin 2 → ZMod r}
    (hvw : srElt u₁ u₂ v = srElt u₁ u₂ w) : v = w := by
  have h := srElt_add h₁ h₂ hc (v - w) w
  rw [sub_add_cancel, hvw] at h
  have h0 : srElt u₁ u₂ (v - w) = 1 := by
    have := congrArg (· * (srElt u₁ u₂ w)⁻¹) h
    simpa using this.symm
  exact sub_eq_zero.mp (srElt_eq_zero hind h0)

end Cover

section Main

variable {L X : Type*} [Group L] [Group X]

/-- The matrix action: `A *ᵥ v = (v 0).val • A.col 0 + (v 1).val • A.col 1` for `2 × 2` matrices,
written with the columns `![α, β]`, `![γ, δ]` of `!![α, γ; β, δ]`. -/
theorem sr_mulVec_eq {r : ℕ} [NeZero r] (α β γ δ : ZMod r) (v : Fin 2 → ZMod r) :
    !![α, γ; β, δ] *ᵥ v = (v 0).val • ![α, β] + (v 1).val • ![γ, δ] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Nat.cast_smul_eq_nsmul (ZMod r),
      mul_comm]

/-- **The semiregular-pair bound on covers** (toolkits T0 + T5): let `π : L →* X` be a central
extension whose kernel has order prime to the prime `r`, and `ρ` a faithful complex representation
of the finite group `L`. If `u₁, u₂ ∈ X` commute, `u₁ ^ r = u₂ ^ r = 1`, `u₁ ^ a * u₂ ^ b ≠ 1` for
`a, b < r` not both `0`, `x * u₁ = u₁ ^ α * u₂ ^ β * x`, `x * u₂ = u₁ ^ γ * u₂ ^ δ * x`, and for
`0 < j < e` the matrix `!![α, γ; β, δ] ^ j` fixes no nonzero vector of `(ZMod r)²`, then
`e ≤ dim W`. -/
theorem le_finrank_of_semiregular_pair_of_cover {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Finite L] {π : L →* X} {r : ℕ} [hr : Fact r.Prime]
    (hπ : IsCoprimeCentralExt π r) (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ)
    {u₁ u₂ x : X} (h₁ : u₁ ^ r = 1) (h₂ : u₂ ^ r = 1) (hc : u₁ * u₂ = u₂ * u₁)
    (hind : ∀ a < r, ∀ b < r, ¬ (a = 0 ∧ b = 0) → u₁ ^ a * u₂ ^ b ≠ 1)
    {α β γ δ : ℕ} (hx₁ : x * u₁ = u₁ ^ α * u₂ ^ β * x) (hx₂ : x * u₂ = u₁ ^ γ * u₂ ^ δ * x)
    {e : ℕ} (hsr : ∀ j, 0 < j → j < e → ∀ v : Fin 2 → ZMod r,
      (!![(α : ZMod r), γ; β, δ] ^ j) *ᵥ v = v → v = 0) :
    e ≤ finrank ℂ W := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  set A : Matrix (Fin 2) (Fin 2) (ZMod r) := !![(α : ZMod r), γ; β, δ] with hA
  have hp₁ : IsPElement r u₁ := ⟨1, by rw [pow_one, h₁]⟩
  have hp₂ : IsPElement r u₂ := ⟨1, by rw [pow_one, h₂]⟩
  have hv₁ : pLift π r u₁ ^ r = 1 := by rw [← pLift_pow hπ hp₁, h₁, pLift_one hπ]
  have hv₂ : pLift π r u₂ ^ r = 1 := by rw [← pLift_pow hπ hp₂, h₂, pLift_one hπ]
  have hcv : pLift π r u₁ * pLift π r u₂ = pLift π r u₂ * pLift π r u₁ :=
    commute_pLift hπ hp₁ hp₂ hc
  set F : (Fin 2 → ZMod r) → L := srElt (pLift π r u₁) (pLift π r u₂) with hF
  set f : (Fin 2 → ZMod r) → X := srElt u₁ u₂ with hf
  have hπF : ∀ v, π (F v) = f v := by
    intro v
    simp only [hF, hf, srElt, map_mul, map_pow, map_pLift hπ hp₁, map_pLift hπ hp₂]
  have hFadd : ∀ v w, F (v + w) = F v * F w := srElt_add hv₁ hv₂ hcv
  have hFp : ∀ v, IsPElement r (F v) := fun v =>
    ⟨1, by rw [pow_one]; exact srElt_pow_r hv₁ hv₂ hcv v⟩
  -- conjugation by `x` in `X`
  have hxu₁ : x * u₁ * x⁻¹ = f ![(α : ZMod r), β] := by
    rw [hx₁, mul_inv_cancel_right]
    simp only [hf, srElt, Matrix.cons_val_zero, Matrix.cons_val_one, sr_pow_val_natCast h₁,
      sr_pow_val_natCast h₂]
  have hxu₂ : x * u₂ * x⁻¹ = f ![(γ : ZMod r), δ] := by
    rw [hx₂, mul_inv_cancel_right]
    simp only [hf, srElt, Matrix.cons_val_zero, Matrix.cons_val_one, sr_pow_val_natCast h₁,
      sr_pow_val_natCast h₂]
  have hfsmul : ∀ (n : ℕ) (c : Fin 2 → ZMod r), f c ^ n = f (n • c) :=
    fun n c => srElt_pow h₁ h₂ hc c n
  have hconjX : ∀ v, x * f v * x⁻¹ = f (A *ᵥ v) := by
    intro v
    have e1 : x * f v * x⁻¹ = (x * u₁ * x⁻¹) ^ (v 0).val * (x * u₂ * x⁻¹) ^ (v 1).val := by
      simp only [hf, srElt, ← MulAut.conj_apply, map_mul, map_pow]
    rw [e1, hxu₁, hxu₂, hfsmul, hfsmul, ← srElt_add h₁ h₂ hc, hA, sr_mulVec_eq]
  -- conjugation by a lift of `x` in `L`
  obtain ⟨x', rfl⟩ := hπ.surjective x
  have hconjL : ∀ v, x' * F v * x'⁻¹ = F (A *ᵥ v) := by
    intro v
    refine eq_of_isPElement_of_map_eq hπ ((hFp v).conj x') (hFp _) ?_
    rw [map_mul, map_mul, map_inv, hπF, hπF, hconjX]
  have hiter : ∀ j v, x' ^ j * F v * (x' ^ j)⁻¹ = F ((A ^ j) *ᵥ v) := by
    intro j
    induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v
      have e : x' ^ (j + 1) * F v * (x' ^ (j + 1))⁻¹ = x' * (x' ^ j * F v * (x' ^ j)⁻¹) * x'⁻¹ := by
        rw [pow_succ']
        group
      rw [e, ih, hconjL, Matrix.mulVec_mulVec, ← pow_succ']
  have hF0 : F 0 = 1 := srElt_zero
  -- the subgroup `E` of lifts
  let E : Subgroup L :=
    { carrier := Set.range F
      mul_mem' := by
        rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
        exact ⟨v + w, hFadd v w⟩
      one_mem' := ⟨0, srElt_zero⟩
      inv_mem' := by
        rintro _ ⟨v, rfl⟩
        refine ⟨-v, ?_⟩
        have h := hFadd (-v) v
        rw [neg_add_cancel, hF0] at h
        exact (eq_inv_of_mul_eq_one_left h.symm) }
  have hFinj : ∀ v w, F v = F w → v = w := fun v w h =>
    srElt_injective h₁ h₂ hc hind (by show f v = f w; rw [← hπF, ← hπF, h])
  have he0 : (Pi.single 0 1 : Fin 2 → ZMod r) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  refine le_finrank_of_semiregular (K := ℂ) ρ E ?_ (x₀ := F (Pi.single 0 1)) ⟨_, rfl⟩ ?_
    (h := x') ?_ ?_
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [← hFadd, ← hFadd, add_comm]
  · intro h1
    have h2 : F (Pi.single 0 1) = F 0 := by
      rw [hF0]
      exact hρ (h1.trans (map_one ρ).symm)
    exact he0 (hFinj _ _ h2)
  · rintro _ ⟨v, rfl⟩
    exact ⟨A *ᵥ v, (hconjL v).symm⟩
  · rintro j hj0 hje _ ⟨v, rfl⟩ hcomm
    have h3 : x' ^ j * F v * (x' ^ j)⁻¹ = F v := by rw [hcomm, mul_inv_cancel_right]
    rw [hiter] at h3
    have h4 := hsr j hj0 hje v (hFinj _ _ h3)
    rw [h4]
    exact hF0

/-- **`DegreeBound` from a semiregular pair**: if every finite perfect central extension of `X` has
kernel of order prime to `r`, the data of `le_finrank_of_semiregular_pair_of_cover` give
`DegreeBound X e`. -/
theorem degreeBound_of_semiregular_pair {r : ℕ} [Fact r.Prime]
    (hcop : ∀ (L : Type) [Group L] [Finite L] [Group.IsPerfect L] (π : L →* X),
      Function.Surjective π → π.ker ≤ Subgroup.center L → Nat.Coprime r (Nat.card π.ker))
    {u₁ u₂ x : X} (h₁ : u₁ ^ r = 1) (h₂ : u₂ ^ r = 1) (hc : u₁ * u₂ = u₂ * u₁)
    (hind : ∀ a < r, ∀ b < r, ¬ (a = 0 ∧ b = 0) → u₁ ^ a * u₂ ^ b ≠ 1)
    {α β γ δ : ℕ} (hx₁ : x * u₁ = u₁ ^ α * u₂ ^ β * x) (hx₂ : x * u₂ = u₁ ^ γ * u₂ ^ δ * x)
    {e : ℕ} (hsr : ∀ j, 0 < j → j < e → ∀ v : Fin 2 → ZMod r,
      (!![(α : ZMod r), γ; β, δ] ^ j) *ᵥ v = v → v = 0) :
    DegreeBound X e :=
  fun L _ _ _ π hπ hker _ _ _ _ ρ hρ _ =>
    le_finrank_of_semiregular_pair_of_cover ⟨hπ, hker, hcop L π hπ hker⟩ ρ hρ h₁ h₂ hc hind hx₁
      hx₂ hsr

end Main

end ShortestVectorLIP.Degree
