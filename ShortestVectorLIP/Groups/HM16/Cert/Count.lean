import Mathlib

/-!
# The orbit-product certificate: counting

Abstract counting behind the computer-checked cases of [Ser96, Thm 2.1] (the four "GAP cases",
plan `docs/notes/M5-plan.md`, §6, C3–C5). The group is never enumerated. Let a finite group `G`
act on `X` and let `U` be an upper bound for `|G|` proved by theory. Explicit sets of points
are shown, by a kernel computation, to lie in the orbit of `v₁` under `G`, in the orbit of `v₂`
under `G_{v₁}`, and in the orbit of `wᵢ` under `G_{v₁ v₂}`. Orbit–stabilizer then gives

`|S₁| · |S₂| · |Tᵢ| · |G_{v₁ v₂ wᵢ}| ≤ |G| ≤ U`,

so `|S₁| · |S₂| · m ≥ U` with `m ≤ |Tᵢ|` forces `G_{v₁ v₂ wᵢ} = 1`: each `(v₁, v₂, wᵢ)` is a
base. It also forces `|G_{v₁ v₂}| ≤ m ≤ |Tᵢ|`, so `Tᵢ` is the whole `G_{v₁ v₂}`-orbit of `wᵢ`.
Hence `wⱼ ∉ Tᵢ` means that no element of `G` maps `(v₁, v₂, wᵢ)` to `(v₁, v₂, wⱼ)`.

Main results:

* `cert_card_mul_card_inf_stabilizer_le`: `|S| · |H ∩ Stab(x)| ≤ |H|` for `S ⊆ H • x`.
* `cert_three_of_orbits`: the size-3 version above.
* `cert_two_of_orbits`: the size-2 version (`|S₁| · |S₂| ≥ |G|` makes `(v₁, v₂)` a base).
-/

namespace ShortestVectorLIP.HM16

open MulAction

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- Orbit–stabilizer as an inequality: if every point of `S` is `h • x` for some `h ∈ H`, then
`|S| · |H ∩ Stab(x)| ≤ |H|`. -/
theorem cert_card_mul_card_inf_stabilizer_le [Finite Γ] (H : Subgroup Γ) (x : X) (S : Finset X)
    (hS : ∀ y ∈ S, ∃ g ∈ H, g • x = y) :
    S.card * Nat.card ↥(H ⊓ stabilizer Γ x) ≤ Nat.card H := by
  have hcardStab : Nat.card ↥(stabilizer H x) = Nat.card ↥(H ⊓ stabilizer Γ x) :=
    Nat.card_congr
      { toFun := fun h => ⟨h.1.1, h.1.2, h.2⟩
        invFun := fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsub : (S : Set X) ⊆ orbit H x := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := hS y hy
    exact ⟨⟨g, hg⟩, rfl⟩
  have hfin : (orbit H x).Finite := Set.finite_range _
  have hle : S.card ≤ (orbit H x).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  have hmul := Subgroup.card_mul_index (stabilizer H x)
  rw [index_stabilizer, hcardStab] at hmul
  calc S.card * Nat.card ↥(H ⊓ stabilizer Γ x)
      ≤ (orbit H x).ncard * Nat.card ↥(H ⊓ stabilizer Γ x) := Nat.mul_le_mul_right _ hle
    _ = Nat.card H := by rw [Nat.mul_comm]; exact hmul

/-- **Size-3 orbit-product certificate.** If explicit point sets `S₁ ⊆ G • v₁`,
`S₂ ⊆ G_{v₁} • v₂` and `T i ⊆ G_{v₁ v₂} • w i` satisfy `|G| ≤ n₁ n₂ m` with `n₁ ≤ |S₁|`,
`n₂ ≤ |S₂|`, `m ≤ |T i|`, then every `(v₁, v₂, w i)` is a base of `G`, and no element of `G`
maps `(v₁, v₂, w i)` to `(v₁, v₂, w j)` when `w j ∉ T i`. -/
theorem cert_three_of_orbits [Finite Γ] {ι : Type*} (G : Subgroup Γ) (v₁ v₂ : X) (w : ι → X)
    (S₁ S₂ : Finset X) (T : ι → Finset X) (n₁ n₂ m : ℕ)
    (hS₁ : ∀ y ∈ S₁, ∃ g ∈ G, g • v₁ = y)
    (hS₂ : ∀ y ∈ S₂, ∃ g ∈ G, g • v₁ = v₁ ∧ g • v₂ = y)
    (hT : ∀ i, ∀ y ∈ T i, ∃ g ∈ G, g • v₁ = v₁ ∧ g • v₂ = v₂ ∧ g • w i = y)
    (hn₁ : n₁ ≤ S₁.card) (hn₂ : n₂ ≤ S₂.card) (hm : ∀ i, m ≤ (T i).card)
    (hG : Nat.card G ≤ n₁ * n₂ * m) :
    (∀ i, ∀ g ∈ G, g • v₁ = v₁ → g • v₂ = v₂ → g • w i = w i → g = 1) ∧
    (∀ i j, w j ∉ T i → ¬ ∃ g ∈ G, g • v₁ = v₁ ∧ g • v₂ = v₂ ∧ g • w i = w j) := by
  set H₁ : Subgroup Γ := G ⊓ stabilizer Γ v₁
  set H₂ : Subgroup Γ := H₁ ⊓ stabilizer Γ v₂
  have h₁ : S₁.card * Nat.card H₁ ≤ Nat.card G :=
    cert_card_mul_card_inf_stabilizer_le G v₁ S₁ hS₁
  have h₂ : S₂.card * Nat.card H₂ ≤ Nat.card H₁ := by
    refine cert_card_mul_card_inf_stabilizer_le H₁ v₂ S₂ fun y hy => ?_
    obtain ⟨g, hg, hg₁, hg₂⟩ := hS₂ y hy
    exact ⟨g, ⟨hg, hg₁⟩, hg₂⟩
  -- the orbit of `w i` under `H₂` contains `T i`
  have hT' : ∀ i, ∀ y ∈ T i, ∃ g ∈ H₂, g • w i = y := fun i y hy => by
    obtain ⟨g, hg, hg₁, hg₂, hg₃⟩ := hT i y hy
    exact ⟨g, ⟨⟨hg, hg₁⟩, hg₂⟩, hg₃⟩
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hH₂pos : 0 < Nat.card H₂ := Nat.card_pos
  -- `|H₂| ≤ m`
  have hH₂ : Nat.card H₂ ≤ m := by
    have hpos : 0 < n₁ * n₂ := by
      rcases Nat.eq_zero_or_pos (n₁ * n₂) with h | h
      · rw [h, Nat.zero_mul] at hG; omega
      · exact h
    have : n₁ * n₂ * Nat.card H₂ ≤ n₁ * n₂ * m :=
      calc n₁ * n₂ * Nat.card H₂ ≤ S₁.card * (S₂.card * Nat.card H₂) := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul hn₁ (Nat.mul_le_mul_right _ hn₂)
        _ ≤ S₁.card * Nat.card H₁ := Nat.mul_le_mul_left _ h₂
        _ ≤ n₁ * n₂ * m := h₁.trans hG
    exact Nat.le_of_mul_le_mul_left this hpos
  refine ⟨fun i g hg hg₁ hg₂ hg₃ => ?_, fun i j hj ⟨g, hg, hg₁, hg₂, hg₃⟩ => ?_⟩
  · have h₃ := cert_card_mul_card_inf_stabilizer_le H₂ (w i) (T i) (hT' i)
    have hle : Nat.card ↥(H₂ ⊓ stabilizer Γ (w i)) ≤ 1 := by
      by_contra hcon
      rw [not_le] at hcon
      have : m * 2 ≤ Nat.card H₂ :=
        calc m * 2 ≤ (T i).card * Nat.card ↥(H₂ ⊓ stabilizer Γ (w i)) :=
              Nat.mul_le_mul (hm i) hcon
          _ ≤ Nat.card H₂ := h₃
      omega
    have hbot := Subgroup.eq_bot_of_card_le _ hle
    have hmem : g ∈ H₂ ⊓ stabilizer Γ (w i) := ⟨⟨⟨hg, hg₁⟩, hg₂⟩, hg₃⟩
    rw [hbot] at hmem
    exact hmem
  · classical
    -- `insert (w j) (T i)` lies in the `H₂`-orbit of `w i` and has more than `m` points
    have hT'' : ∀ y ∈ insert (w j) (T i), ∃ g ∈ H₂, g • w i = y := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨g, ⟨⟨hg, hg₁⟩, hg₂⟩, hg₃⟩
      · exact hT' i y hy
    have h₃ := cert_card_mul_card_inf_stabilizer_le H₂ (w i) _ hT''
    rw [Finset.card_insert_of_notMem hj] at h₃
    have hpos : 0 < Nat.card ↥(H₂ ⊓ stabilizer Γ (w i)) := Nat.card_pos
    have : m + 1 ≤ Nat.card H₂ :=
      calc m + 1 ≤ ((T i).card + 1) * 1 := by have := hm i; omega
        _ ≤ ((T i).card + 1) * Nat.card ↥(H₂ ⊓ stabilizer Γ (w i)) :=
            Nat.mul_le_mul_left _ hpos
        _ ≤ Nat.card H₂ := h₃
    omega

/-- **Size-2 orbit-product certificate.** If `S₁ ⊆ G • v₁` and `S₂ ⊆ G_{v₁} • v₂` satisfy
`|G| ≤ n₁ n₂` with `n₁ ≤ |S₁|` and `n₂ ≤ |S₂|`, then `(v₁, v₂)` is a base of `G`. -/
theorem cert_two_of_orbits [Finite Γ] (G : Subgroup Γ) (v₁ v₂ : X) (S₁ S₂ : Finset X)
    (n₁ n₂ : ℕ)
    (hS₁ : ∀ y ∈ S₁, ∃ g ∈ G, g • v₁ = y)
    (hS₂ : ∀ y ∈ S₂, ∃ g ∈ G, g • v₁ = v₁ ∧ g • v₂ = y)
    (hn₁ : n₁ ≤ S₁.card) (hn₂ : n₂ ≤ S₂.card) (hG : Nat.card G ≤ n₁ * n₂) :
    ∀ g ∈ G, g • v₁ = v₁ → g • v₂ = v₂ → g = 1 := by
  intro g hg hg₁ hg₂
  set H₁ : Subgroup Γ := G ⊓ stabilizer Γ v₁
  have h₁ : S₁.card * Nat.card H₁ ≤ Nat.card G :=
    cert_card_mul_card_inf_stabilizer_le G v₁ S₁ hS₁
  have h₂ : S₂.card * Nat.card ↥(H₁ ⊓ stabilizer Γ v₂) ≤ Nat.card H₁ := by
    refine cert_card_mul_card_inf_stabilizer_le H₁ v₂ S₂ fun y hy => ?_
    obtain ⟨g, hg, hg₁, hg₂⟩ := hS₂ y hy
    exact ⟨g, ⟨hg, hg₁⟩, hg₂⟩
  have hle : Nat.card ↥(H₁ ⊓ stabilizer Γ v₂) ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have : n₁ * n₂ * 2 ≤ Nat.card G :=
      calc n₁ * n₂ * 2 ≤ S₁.card * (S₂.card * Nat.card ↥(H₁ ⊓ stabilizer Γ v₂)) := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul hn₁ (Nat.mul_le_mul hn₂ hcon)
        _ ≤ S₁.card * Nat.card H₁ := Nat.mul_le_mul_left _ h₂
        _ ≤ Nat.card G := h₁
    have hGpos : 0 < Nat.card G := Nat.card_pos
    omega
  have hbot := Subgroup.eq_bot_of_card_le _ hle
  have hmem : g ∈ H₁ ⊓ stabilizer Γ v₂ := ⟨⟨hg, hg₁⟩, hg₂⟩
  rw [hbot] at hmem
  exact hmem

end ShortestVectorLIP.HM16
