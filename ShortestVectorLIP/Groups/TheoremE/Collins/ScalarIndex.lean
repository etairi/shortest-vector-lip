import Mathlib

/-!
# Commuting linear maps with scalar squares: an index bound (M10, work package J)

This file proves the linear-algebra step of the degree bound for the alternating groups in the
alternating step of Theorem E (`docs/notes/M10-study.md`, §5.5: "the characters of the preimage
of `B` in `W` separate `B`: `dim W ≥ k + 1`"). We prove it in the following form, which needs no
character theory and no diagonalization.

Let a finite group `E` with pairwise commuting elements act linearly on a complex vector space
`V`, `π : E →* (V ≃ₗ[ℂ] V)`, so that the square `e * e` of every element acts as a scalar. Then
for every nonzero finite-dimensional `E`-invariant subspace `W`, the subgroup of the elements
acting on `W` as scalars has index at most `2 ^ (dim W - 1)` in `E`
(`index_scalarOnSubgroup_le`).

The proof is an induction on `dim W`. If some `t` does not act on `W` as a scalar, write
`π(t)² = μ²`. Then `W = W₊ ⊕ W₋` with `W₊`, `W₋` the `μ`- and `(-μ)`-eigenspaces of `π(t)` in
`W`, both nonzero and `E`-invariant (`E` is commutative). An element acting as the scalars `a` on
`W₊` and `b` on `W₋` has `a² = b²` (its square is a scalar), so `b = a`, and it acts on `W` as a
scalar, or `b = -a`, and its product with `t` acts on `W` as a scalar. So the elements acting as
scalars on both `W₊` and `W₋` have at most twice as many elements as those acting as scalars on
`W`, and `[E : K(W)] ≤ 2 [E : K(W₊)] [E : K(W₋)] ≤ 2 · 2^(dim W₊ - 1) · 2^(dim W₋ - 1)`.

## Main results

* `scalarOnSubgroup π W`: the elements of `E` acting on `W` as scalars.
* `eigenvectorsIn T μ W`: the `μ`-eigenvectors of `T` in `W`.
* `index_scalarOnSubgroup_le`: the index bound.
-/

namespace ShortestVectorLIP.TheoremE

section ScalarIndex

variable {E V : Type*} [Group E] [AddCommGroup V] [Module ℂ V]

/-- The product of linear automorphisms is their composition. -/
private theorem linearEquiv_mul_apply' (f g : V ≃ₗ[ℂ] V) (x : V) : (f * g) x = f (g x) :=
  rfl

/-- **The elements acting on `W` as scalars**, for a linear action `π : E →* (V ≃ₗ[ℂ] V)`: the
`e ∈ E` with `π e w = c • w` for one `c : ℂ` and all `w ∈ W`. -/
def scalarOnSubgroup (π : E →* (V ≃ₗ[ℂ] V)) (W : Submodule ℂ V) : Subgroup E where
  carrier := {e | ∃ c : ℂ, ∀ w ∈ W, π e w = c • w}
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c * c', fun w hw => ?_⟩
    rw [map_mul, linearEquiv_mul_apply', hc' w hw, map_smul, hc w hw, smul_smul, mul_comm]
  one_mem' := ⟨1, fun w _ => by simp⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, fun w hw => ?_⟩
    by_cases hc0 : c = 0
    · have hw0 : w = 0 := (π a).injective (by rw [hc w hw, hc0, zero_smul, map_zero])
      rw [hw0, map_zero, smul_zero]
    · have h1 : π a (c⁻¹ • w) = w := by
        rw [map_smul, hc w hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      calc π a⁻¹ w = π a⁻¹ (π a (c⁻¹ • w)) := by rw [h1]
        _ = c⁻¹ • w := by
          rw [← linearEquiv_mul_apply', ← map_mul, inv_mul_cancel, map_one]
          simp

/-- Membership in `scalarOnSubgroup π W`. -/
theorem mem_scalarOnSubgroup {π : E →* (V ≃ₗ[ℂ] V)} {W : Submodule ℂ V} {e : E} :
    e ∈ scalarOnSubgroup π W ↔ ∃ c : ℂ, ∀ w ∈ W, π e w = c • w :=
  Iff.rfl

/-- The `μ`-eigenvectors of `T` in `W` (and `0`). -/
def eigenvectorsIn (T : V ≃ₗ[ℂ] V) (μ : ℂ) (W : Submodule ℂ V) : Submodule ℂ V :=
  W ⊓ Module.End.eigenspace (T : Module.End ℂ V) μ

/-- Membership in `eigenvectorsIn T μ W`. -/
theorem mem_eigenvectorsIn {T : V ≃ₗ[ℂ] V} {μ : ℂ} {W : Submodule ℂ V} {w : V} :
    w ∈ eigenvectorsIn T μ W ↔ w ∈ W ∧ T w = μ • w := by
  rw [eigenvectorsIn, Submodule.mem_inf, Module.End.mem_eigenspace_iff, LinearEquiv.coe_coe]

/-- **Index bound.** Let a finite group `E` with pairwise commuting elements act linearly on a
complex vector space `V` so that every square `e * e` acts as a scalar. Then for every nonzero
`E`-invariant finite-dimensional subspace `W`, the elements of `E` acting on `W` as scalars form a
subgroup of index at most `2 ^ (dim W - 1)`. -/
theorem index_scalarOnSubgroup_le [Finite E] [FiniteDimensional ℂ V] (π : E →* (V ≃ₗ[ℂ] V))
    (hcomm : ∀ a b : E, a * b = b * a) (hsq : ∀ e : E, ∃ c : ℂ, ∀ v, π (e * e) v = c • v)
    (W : Submodule ℂ V) (hW : ∀ e w, w ∈ W → π e w ∈ W) (hW0 : W ≠ ⊥) :
    (scalarOnSubgroup π W).index ≤ 2 ^ (Module.finrank ℂ W - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℂ W = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  rw [hn]
  by_cases htop : ∀ t, t ∈ scalarOnSubgroup π W
  · rw [(eq_top_iff.2 fun t _ => htop t : scalarOnSubgroup π W = ⊤), Subgroup.index_top]
    exact Nat.one_le_two_pow
  obtain ⟨t, ht⟩ := not_forall.1 htop
  -- `π t` squares to a scalar `c = μ²`, with `μ ≠ 0`
  obtain ⟨c, hc⟩ := hsq t
  have htt : ∀ v, π t (π t v) = c • v := fun v => by
    rw [← linearEquiv_mul_apply', ← map_mul]
    exact hc v
  obtain ⟨μ, hμ⟩ := IsAlgClosed.isSquare c
  obtain ⟨w₀, hw₀W, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    apply hw₀
    have h1 : π t (π t w₀) = π t (π t 0) := by
      rw [htt, hμ, zero_mul, zero_smul, map_zero, map_zero]
    exact (π t).injective ((π t).injective h1)
  have h2μ : (2 * μ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hμ0
  -- the eigenspaces `W₊`, `W₋`
  set Wp := eigenvectorsIn (π t) μ W with hWp
  set Wm := eigenvectorsIn (π t) (-μ) W with hWm
  have hp : ∀ w ∈ W, μ • w + π t w ∈ Wp := fun w hw => by
    rw [hWp, mem_eigenvectorsIn]
    refine ⟨W.add_mem (W.smul_mem μ hw) (hW t w hw), ?_⟩
    rw [map_add, map_smul, htt, hμ, smul_add, smul_smul, add_comm]
  have hm : ∀ w ∈ W, μ • w - π t w ∈ Wm := fun w hw => by
    rw [hWm, mem_eigenvectorsIn]
    refine ⟨W.sub_mem (W.smul_mem μ hw) (hW t w hw), ?_⟩
    rw [map_sub, map_smul, htt, hμ]
    module
  have hsup : Wp ⊔ Wm = W := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun w hw => ?_
    have hw' : w = (2 * μ)⁻¹ • ((μ • w + π t w) + (μ • w - π t w)) := by
      rw [add_add_sub_cancel, ← add_smul, ← two_mul, inv_smul_smul₀ h2μ]
    rw [hw']
    exact Submodule.smul_mem _ _ (Submodule.add_mem_sup (hp w hw) (hm w hw))
  have hinf : Wp ⊓ Wm = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf, hWp, hWm, mem_eigenvectorsIn, mem_eigenvectorsIn] at hw
    have h3 : μ • w = (-μ) • w := hw.1.2.symm.trans hw.2.2
    have h4 : (2 * μ) • w = 0 := by linear_combination (norm := module) h3
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.1 h4).resolve_left h2μ
  have hdim : Module.finrank ℂ Wp + Module.finrank ℂ Wm = n := by
    have := Submodule.finrank_sup_add_finrank_inf_eq Wp Wm
    rw [hsup, hinf, finrank_bot, add_zero, hn] at this
    exact this.symm
  -- both eigenspaces are nonzero, since `t` does not act on `W` as a scalar
  have hWp0 : Wp ≠ ⊥ := by
    intro h0
    refine ht ⟨-μ, fun w hw => ?_⟩
    have h1 := hp w hw
    rw [h0, Submodule.mem_bot] at h1
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h1
  have hWm0 : Wm ≠ ⊥ := by
    intro h0
    refine ht ⟨μ, fun w hw => ?_⟩
    have h1 := hm w hw
    rw [h0, Submodule.mem_bot, sub_eq_zero] at h1
    exact h1.symm
  -- both eigenspaces are invariant
  have hinv : ∀ ν : ℂ, ∀ e w, w ∈ eigenvectorsIn (π t) ν W → π e w ∈ eigenvectorsIn (π t) ν W := by
    intro ν e w hw
    rw [mem_eigenvectorsIn] at hw ⊢
    refine ⟨hW e w hw.1, ?_⟩
    rw [← linearEquiv_mul_apply', ← map_mul, hcomm t e, map_mul, linearEquiv_mul_apply', hw.2,
      map_smul]
  have hpos : ∀ U : Submodule ℂ V, U ≠ ⊥ → 0 < Module.finrank ℂ U := fun U hU =>
    Nat.pos_of_ne_zero fun h => hU (Submodule.finrank_eq_zero.1 h)
  have hp1 := hpos Wp hWp0
  have hm1 := hpos Wm hWm0
  have ihp := ih _ (by omega) Wp (hinv μ) hWp0 rfl
  have ihm := ih _ (by omega) Wm (hinv (-μ)) hWm0 rfl
  -- the subgroups
  set K := scalarOnSubgroup π W
  set I := scalarOnSubgroup π Wp ⊓ scalarOnSubgroup π Wm
  have hIK : ∀ e ∈ I, e ∈ K ∨ e * t ∈ K := by
    rintro e ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨s, hs⟩ := hsq e
    have hsq' : ∀ (U : Submodule ℂ V) (x : ℂ), U ≠ ⊥ → (∀ w ∈ U, π e w = x • w) → x * x = s := by
      intro U x hU hx
      obtain ⟨u, huU, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      have h1 : s • u = (x * x) • u := by
        rw [← hs, map_mul, linearEquiv_mul_apply', hx u huU, map_smul, hx u huU, smul_smul]
      exact (smul_left_injective ℂ hu h1).symm
    have hab : a * a = b * b := (hsq' Wp a hWp0 ha).trans (hsq' Wm b hWm0 hb).symm
    rcases mul_self_eq_mul_self_iff.1 hab with h | h
    · left
      refine ⟨a, fun w hw => ?_⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hsup.ge hw)
      rw [map_add, ha y hy, hb z hz, h, smul_add]
    · right
      refine ⟨a * μ, fun w hw => ?_⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hsup.ge hw)
      have hy' := (mem_eigenvectorsIn.1 hy).2
      have hz' := (mem_eigenvectorsIn.1 hz).2
      rw [map_mul, linearEquiv_mul_apply', map_add, hy', hz', map_add, map_smul, map_smul,
        ha y hy, hb z hz, h]
      module
  have hcardI : Nat.card I ≤ 2 * Nat.card K := by
    have hsub : (I : Set E) ⊆ (K : Set E) ∪ (fun x => x * t⁻¹) '' (K : Set E) := by
      intro e he
      rcases hIK e he with h | h
      · exact Or.inl h
      · exact Or.inr ⟨e * t, h, mul_inv_cancel_right e t⟩
    have hcK : Nat.card K = (K : Set E).ncard := Nat.card_coe_set_eq _
    have hcI : Nat.card I = (I : Set E).ncard := Nat.card_coe_set_eq _
    rw [hcI, hcK, two_mul]
    calc (I : Set E).ncard ≤ ((K : Set E) ∪ (fun x => x * t⁻¹) '' (K : Set E)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (K : Set E).ncard + ((fun x => x * t⁻¹) '' (K : Set E)).ncard :=
          Set.ncard_union_le _ _
      _ = (K : Set E).ncard + (K : Set E).ncard := by
          rw [Set.ncard_image_of_injective _ (mul_left_injective t⁻¹)]
  -- the index computation
  have hKpos : 0 < Nat.card K := Nat.card_pos
  obtain ⟨p, hp'⟩ : ∃ p, Module.finrank ℂ Wp = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hp1).symm⟩
  obtain ⟨q, hq'⟩ : ∃ q, Module.finrank ℂ Wm = q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm1).symm⟩
  rw [hp', Nat.add_sub_cancel] at ihp
  rw [hq', Nat.add_sub_cancel] at ihm
  have hn' : n - 1 = p + q + 1 := by omega
  have key : K.index * Nat.card K ≤ 2 ^ (n - 1) * Nat.card K := by
    calc K.index * Nat.card K = I.index * Nat.card I := by
          rw [K.index_mul_card, I.index_mul_card]
      _ ≤ (scalarOnSubgroup π Wp).index * (scalarOnSubgroup π Wm).index * (2 * Nat.card K) :=
          Nat.mul_le_mul Subgroup.index_inf_le hcardI
      _ ≤ 2 ^ p * 2 ^ q * (2 * Nat.card K) := by gcongr
      _ = 2 ^ (n - 1) * Nat.card K := by
          rw [hn']
          ring
  exact Nat.le_of_mul_le_mul_right key hKpos

end ScalarIndex

end ShortestVectorLIP.TheoremE
