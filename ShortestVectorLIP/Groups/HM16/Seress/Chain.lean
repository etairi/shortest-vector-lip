import Mathlib

/-!
# A stabilizer-chain bound for the order of a finite group

The order bound `|N_{GL(V)}(B)| ≤ U` behind the computer-checked cases of [Ser96, Theorem 2.1]
(WS3b, plan `docs/notes/M5-plan.md`, §3.4 step 2, in the form recommended by
`docs/notes/M5-cert-handoff.md`, "Next steps", item 2). Let a finite group act on a finite set,
let `N` be a subgroup and `x₀, x₁, …` points. If every element of `N` fixing `x₀, …, x_{k-1}`
maps `x_k` into a set `C_k`, then iterated orbit–stabilizer gives

`|N| ≤ |C₀| ⋯ |C_{m-1}| · |N_{x₀ ⋯ x_{m-1}}|`.

* `seress_card_le_chain`: the bound for any action.
* `SeressConjPt Γ`: `Γ` with the conjugation action `g • x = g x g⁻¹`.
* `seress_card_le_conj_chain`: the bound for the conjugation action of `N` on `Γ`.
-/

namespace ShortestVectorLIP.HM16

open MulAction

section Chain

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- The elements of `N` fixing `x l` for all `l < j`. -/
def seressChainSub (N : Subgroup Γ) (x : ℕ → X) (j : ℕ) : Subgroup Γ where
  carrier := {g | g ∈ N ∧ ∀ l < j, g • x l = x l}
  one_mem' := ⟨N.one_mem, fun l _ => one_smul Γ (x l)⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    exact ⟨N.mul_mem hg hh, fun l hl => by rw [mul_smul, hh' l hl, hg' l hl]⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨N.inv_mem hg, fun l hl => ?_⟩
    rw [inv_smul_eq_iff, hg' l hl]

theorem mem_seressChainSub {N : Subgroup Γ} {x : ℕ → X} {j : ℕ} {g : Γ} :
    g ∈ seressChainSub N x j ↔ g ∈ N ∧ ∀ l < j, g • x l = x l :=
  Iff.rfl

/-- One step of the chain: `|H_j| ≤ |C_j| · |H_{j+1}|`. -/
theorem seressChainSub_card_le [Finite Γ] [Finite X] (N : Subgroup Γ) (x : ℕ → X) (C : Set X)
    (j : ℕ) (hC : ∀ g ∈ N, (∀ l < j, g • x l = x l) → g • x j ∈ C) :
    Nat.card (seressChainSub N x j) ≤
      Nat.card C * Nat.card (seressChainSub N x (j + 1)) := by
  set H := seressChainSub N x j
  have hstab : Nat.card ↥(stabilizer H (x j)) = Nat.card (seressChainSub N x (j + 1)) := by
    refine Nat.card_congr
      { toFun := fun h => ⟨h.1.1, h.1.2.1, fun l hl => ?_⟩
        invFun := fun h => ⟨⟨h.1, h.2.1, fun l hl => h.2.2 l (by omega)⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · exact h.1.2.2 l hl
      · exact h.2
    · exact h.2.2 j (Nat.lt_succ_self j)
  have hsub : orbit H (x j) ⊆ C := by
    rintro y ⟨⟨g, hg⟩, rfl⟩
    exact hC g hg.1 hg.2
  have hle : (orbit H (x j)).ncard ≤ Nat.card C := by
    rw [← Set.ncard_univ C, ← Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact Set.ncard_le_ncard hsub (Set.toFinite C)
  have hmul := Subgroup.card_mul_index (stabilizer H (x j))
  rw [index_stabilizer, hstab] at hmul
  rw [← hmul, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hle

/-- **Stabilizer-chain bound**: `|N| ≤ (∏_{k<m} |C_k|) · |N_{x₀ ⋯ x_{m-1}}|` if every element
of `N` fixing `x₀, …, x_{k-1}` maps `x_k` into `C_k`. -/
theorem seress_card_le_chain [Finite Γ] [Finite X] (N : Subgroup Γ) (x : ℕ → X)
    (C : ℕ → Set X) (m : ℕ)
    (hC : ∀ k < m, ∀ g ∈ N, (∀ l < k, g • x l = x l) → g • x k ∈ C k) :
    Nat.card N ≤ (∏ k ∈ Finset.range m, Nat.card (C k)) *
      Nat.card {g : Γ // g ∈ N ∧ ∀ l < m, g • x l = x l} := by
  have key : ∀ j ≤ m, Nat.card N ≤
      (∏ k ∈ Finset.range j, Nat.card (C k)) * Nat.card (seressChainSub N x j) := by
    intro j hj
    induction j with
    | zero =>
      rw [Finset.prod_range_zero, one_mul]
      exact le_of_eq (Nat.card_congr
        { toFun := fun g => ⟨g.1, g.2, fun l hl => absurd hl (Nat.not_lt_zero l)⟩
          invFun := fun g => ⟨g.1, g.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
    | succ j ih =>
      refine (ih (by omega)).trans ?_
      rw [Finset.prod_range_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _
        (seressChainSub_card_le N x (C j) j (hC j (by omega)))
  exact (key m le_rfl).trans_eq rfl

end Chain

section Conj

/-- `Γ` with the conjugation action of `Γ`: `g • x = g x g⁻¹`. -/
def SeressConjPt (Γ : Type*) : Type _ := Γ

variable {Γ : Type*} [Group Γ]

/-- The point of `SeressConjPt Γ` with underlying element `x`. -/
def SeressConjPt.mk (x : Γ) : SeressConjPt Γ := x

/-- The underlying element of a point of `SeressConjPt Γ`. -/
def SeressConjPt.val (x : SeressConjPt Γ) : Γ := x

instance : MulAction Γ (SeressConjPt Γ) where
  smul g x := SeressConjPt.mk (g * x.val * g⁻¹)
  one_smul x := by
    change SeressConjPt.mk (1 * x.val * 1⁻¹) = x
    rw [one_mul, inv_one, mul_one]
    rfl
  mul_smul g h x := by
    change SeressConjPt.mk (g * h * x.val * (g * h)⁻¹) =
      SeressConjPt.mk (g * (h * x.val * h⁻¹) * g⁻¹)
    congr 1
    group

instance [Finite Γ] : Finite (SeressConjPt Γ) := inferInstanceAs (Finite Γ)

theorem seressConjPt_smul (g : Γ) (x : Γ) :
    (g • SeressConjPt.mk x : SeressConjPt Γ) = SeressConjPt.mk (g * x * g⁻¹) :=
  rfl

/-- **Stabilizer-chain bound for conjugation**: if every element of `N` commuting with
`b₀, …, b_{k-1}` conjugates `b_k` into `C_k`, then
`|N| ≤ (∏_{k<m} |C_k|) · |{g ∈ N : g bₗ g⁻¹ = bₗ for all l < m}|`. -/
theorem seress_card_le_conj_chain [Finite Γ] (N : Subgroup Γ) (b : ℕ → Γ) (C : ℕ → Set Γ)
    (m : ℕ)
    (hC : ∀ k < m, ∀ g ∈ N, (∀ l < k, g * b l * g⁻¹ = b l) → g * b k * g⁻¹ ∈ C k) :
    Nat.card N ≤ (∏ k ∈ Finset.range m, Nat.card (C k)) *
      Nat.card {g : Γ // g ∈ N ∧ ∀ l < m, g * b l * g⁻¹ = b l} := by
  have h := seress_card_le_chain (X := SeressConjPt Γ) N (fun l => SeressConjPt.mk (b l))
    (fun k => SeressConjPt.mk '' C k) m (fun k hk g hg hfix =>
      ⟨g * b k * g⁻¹, hC k hk g hg fun l hl => hfix l hl, rfl⟩)
  have hC' : ∀ k, Nat.card (SeressConjPt.mk '' C k) = Nat.card (C k) := fun k =>
    Nat.card_image_of_injective (fun _ _ h => h) _
  simp only [hC'] at h
  exact h

end Conj

end ShortestVectorLIP.HM16
