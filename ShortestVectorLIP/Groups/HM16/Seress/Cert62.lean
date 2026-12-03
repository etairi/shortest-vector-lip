import ShortestVectorLIP.Groups.HM16.Seress.Extraspecial
import ShortestVectorLIP.Groups.HM16.Seress.SpanBlock
import ShortestVectorLIP.Groups.HM16.Cert.Bridge

/-!
# [Ser96, Theorem 2.1], case `(p^a, e) = (4, 3)`: identification and order bound

The extraspecial group `B = 3^{1+2}` of [Ser96, Lemma 2.2] for `p^a = 4`, `e = 3`, acting on
`V = 𝔽₂⁶ = 𝔽₄³` (plan `docs/notes/M5-plan.md`, §3.4, C3; Seress: "The extraspecial 3-group
`B = E`, `|E| = 27`, has exponent 3, so it is unique up to isomorphism").

* **Exponent 3.** `b ↦ b³` is a homomorphism `B → A` (class 2, `|A| = 3`). If it were
  nontrivial, its kernel would be an abelian normal subgroup of `G` of order `9` containing `A`,
  against the maximality of `A` (`SeressData.A_max`). (Seress takes exponent `3` from
  [Sup76]; for `3^{1+2}_-` the group would not be primitive.)
* **Identification.** For `x, y ∈ B` with `xy ≠ yx` and `ω = [x, y] ∈ A`, a vector `v₀ ≠ 0`
  fixed by `x` gives the basis `v₀, ω v₀, y v₀, ω y v₀, y² v₀, ω y² v₀` in which `x, y` are the
  generators of `gl62E` (`Cert/Small.lean`). The block certificate (`Seress/SpanBlock.lean`)
  makes this an isomorphism and bounds the centralizer of `B` by `|𝔽₄^×| = 3`.
* **Order bound.** The stabilizer chain along `x, y` gives
  `|N_{GL(V)}(B)| ≤ |B ∖ A| · |B ∖ C_B(x)| · 3 = 24 · 18 · 3 = 1296`.

Main results: `seress_gl62` (`SeressConclusion` for every subgroup of `N_{GL(V)}(B)`), and the
export `SeressData.exists_conj_gl62` (conjugation into `N(gl62E)` and `|N(gl62E)| ≤ 1296`).
-/

namespace ShortestVectorLIP.HM16

/-- Block units `L_k` of `M₃(𝔽₄) ⊆ M₆(𝔽₂)` (block `k` onto block `0`) as combinations of words
in the generators of `gl62E`: `L_k = (1 + x + x²) y^{-k}`. -/
def gl62Blocks : List (List (ℕ × List ℕ)) := [
  [(1, []), (1, [0]), (1, [0, 0])],
  [(1, [1, 1]), (1, [0, 1, 1]), (1, [0, 0, 1, 1])],
  [(1, [1]), (1, [0, 1]), (1, [0, 0, 1])]]

/-- Words mapping `e₀` to `e_b` in `gl62E`. -/
def gl62Orbit : List (List ℕ) := [[], [1, 1, 0, 1], [1], [0, 1], [1, 1], [1, 0, 1]]

/-- The block certificate for `gl62E` passes (kernel evaluation). -/
theorem gl62Blocks_check : certBlockCheck 2 6 2 3 gl62EData gl62Blocks gl62Orbit = true := by
  decide +kernel

section F2

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

theorem seressF2_add_self (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem seressF2_add_self_left (v w : V) : v + (v + w) = w := by
  rw [← add_assoc, seressF2_add_self, zero_add]

theorem seressF2_neg (v : V) : -v = v :=
  neg_eq_of_add_eq_zero_left (seressF2_add_self v)

set_option linter.unusedSimpArgs false in
/-- **A fixed vector of `x`**: for `x³ = 1`, `xy = ω yx`, `ω` commuting with `x, y` and
`ω² = ω + 1`, one of `w`, `y w'`, `y² w''` is a nonzero fixed vector of `x`, where `w`, `w'`,
`w''` are the projections of a nonzero `s` to the eigenspaces of `x` (they add up to `s`). -/
theorem seress62_exists_fixed [Nontrivial V] (x y ω : V ≃ₗ[ZMod 2] V)
    (hx3 : ∀ v, x (x (x v)) = v) (hxy : ∀ v, x (y v) = ω (y (x v)))
    (hxω : ∀ v, x (ω v) = ω (x v)) (hyω : ∀ v, y (ω v) = ω (y v))
    (hω2 : ∀ v, ω (ω v) = ω v + v) : ∃ v₀ : V, v₀ ≠ 0 ∧ x v₀ = v₀ := by
  obtain ⟨s, hs⟩ := exists_ne (0 : V)
  set w₀ := s + x s + x (x s)
  set w₁ := s + ω (x s) + ω (ω (x (x s)))
  set w₂ := s + ω (ω (x s)) + ω (x (x s))
  have hsum : w₀ + w₁ + w₂ = s := by
    simp only [w₀, w₁, w₂, hω2, map_add]
    simp only [add_assoc, add_comm, add_left_comm, seressF2_add_self, seressF2_add_self_left,
      add_zero, zero_add]
  by_cases h₀ : w₀ = 0
  · by_cases h₁ : w₁ = 0
    · by_cases h₂ : w₂ = 0
      · exact absurd (by rw [← hsum, h₀, h₁, h₂, add_zero, add_zero]) hs
      · refine ⟨y (y w₂), fun h => h₂ (y.injective (y.injective (h.trans
          (by rw [map_zero, map_zero])))), ?_⟩
        simp only [w₂, map_add, hxy, hxω, hyω, hω2, hx3]
        simp only [add_assoc, add_comm, add_left_comm, seressF2_add_self,
          seressF2_add_self_left, add_zero, zero_add]
    · refine ⟨y w₁, fun h => h₁ (y.injective (h.trans (by rw [map_zero]))), ?_⟩
      simp only [w₁, map_add, hxy, hxω, hyω, hω2, hx3]
      simp only [add_assoc, add_comm, add_left_comm, seressF2_add_self,
        seressF2_add_self_left, add_zero, zero_add]
  · refine ⟨w₀, h₀, ?_⟩
    simp only [w₀, map_add, hx3]
    simp only [add_assoc, add_comm, add_left_comm, seressF2_add_self,
      seressF2_add_self_left, add_zero, zero_add]

end F2

section Core

theorem seress_dvd27 {n : ℕ} (h : n ∣ 27) : n = 1 ∨ n = 3 ∨ n = 9 ∨ n = 27 := by
  have : n ∈ Nat.divisors 27 := Nat.mem_divisors.mpr ⟨h, by norm_num⟩
  rw [show Nat.divisors 27 = {1, 3, 9, 27} by decide] at this
  simpa using this

theorem seress_dvd9 {n : ℕ} (h : n ∣ 9) : n = 1 ∨ n = 3 ∨ n = 9 := by
  have : n ∈ Nat.divisors 9 := Nat.mem_divisors.mpr ⟨h, by norm_num⟩
  rw [show Nat.divisors 9 = {1, 3, 9} by decide] at this
  simpa using this

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
theorem seress_apply_eq {f g : V ≃ₗ[ZMod 2] V} (h : f = g) (v : V) : f v = g v := by rw [h]

set_option linter.unusedSimpArgs false in
/-- **The core of the case `(4, 3)`**, for an abstract `B = 3^{1+2}` of exponent `3` with
centre `A` of order `3`: `B` is conjugate to `gl62E`, and `|N_{GL(V)}(B)| ≤ 1296`. -/
theorem seress_gl62_core (hfr : Module.finrank (ZMod 2) V = 6)
    {B A : Subgroup (V ≃ₗ[ZMod 2] V)} {x y : V ≃ₗ[ZMod 2] V}
    (hx : x ∈ B) (hy : y ∈ B) (hAB : A ≤ B) (hcA : Nat.card A = 3) (hcB : Nat.card B = 27)
    (hAc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hZ : ∀ b ∈ B, (∀ c ∈ B, b * c = c * b) → b ∈ A)
    (hx3 : x ^ 3 = 1) (hy3 : y ^ 3 = 1) (hxy : x * y ≠ y * x)
    (hω : x * y * x⁻¹ * y⁻¹ ∈ A)
    (hω2 : ∀ v, (x * y * x⁻¹ * y⁻¹) ((x * y * x⁻¹ * y⁻¹) v) = (x * y * x⁻¹ * y⁻¹) v + v)
    (hωfix : ∀ v, (x * y * x⁻¹ * y⁻¹) v = v → v = 0) :
    ∃ e : CertV 2 6 ≃ₗ[ZMod 2] V, B.map (conjEquiv e.symm).toMonoidHom = gl62E ∧
      Nat.card (Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 2] V))) ≤ 1296 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by rw [hfr]; norm_num)
  set ω := x * y * x⁻¹ * y⁻¹ with hωdef
  have hωx : ω * x = x * ω := hAc ω hω x hx
  have hωy : ω * y = y * ω := hAc ω hω y hy
  have rxy : ∀ v, x (y v) = ω (y (x v)) := by
    intro v
    have h1 : x * y = ω * (y * x) := by rw [hωdef]; group
    simpa only [mul_apply_eq_comp] using seress_apply_eq h1 v
  have rxω : ∀ v, x (ω v) = ω (x v) := by
    intro v; simpa only [mul_apply_eq_comp] using seress_apply_eq hωx.symm v
  have ryω : ∀ v, y (ω v) = ω (y v) := by
    intro v; simpa only [mul_apply_eq_comp] using seress_apply_eq hωy.symm v
  have rx3 : ∀ v, x (x (x v)) = v := by
    intro v
    have h1 : x * (x * x) = 1 := by rw [← hx3, pow_three]
    have h2 := seress_apply_eq h1 v
    simp only [mul_apply_eq_comp] at h2
    exact h2
  have ry3 : ∀ v, y (y (y v)) = v := by
    intro v
    have h1 : y * (y * y) = 1 := by rw [← hy3, pow_three]
    have h2 := seress_apply_eq h1 v
    simp only [mul_apply_eq_comp] at h2
    exact h2
  obtain ⟨v₀, hv₀0, hxv₀⟩ := seress62_exists_fixed x y ω rx3 rxy rxω ryω hω2
  let φ : Fin 6 → V := ![v₀, ω v₀, y v₀, ω (y v₀), y (y v₀), ω (y (y v₀))]
  let b : ℕ → V ≃ₗ[ZMod 2] V := fun i => if i = 0 then x else y
  have hint : ∀ i < gl62EData.length, ∀ t : Fin 6,
      ∑ s, certMat 2 6 (gl62EData.getD i ([], [])).1 s t • φ s = b i (φ t) := by
    intro i hi t
    simp only [gl62EData, List.length_cons, List.length_nil] at hi
    interval_cases i <;> fin_cases t <;>
      simp [φ, b, Fin.sum_univ_six, certMat, gl62EData, rxy, rxω, ryω, hω2, rx3, ry3, hxv₀] <;>
      simp only [add_assoc, add_comm, add_left_comm, seressF2_add_self, seressF2_add_self_left,
        add_zero, zero_add]
  have hind : LinearIndependent (ZMod 2)
      fun r : Fin 2 => φ (Fin.castLE (by norm_num : 2 ≤ 6) r) := by
    have hfun : (fun r : Fin 2 => φ (Fin.castLE (by norm_num : 2 ≤ 6) r)) = ![v₀, ω v₀] := by
      funext r; fin_cases r <;> rfl
    rw [hfun, LinearIndependent.pair_iff]
    intro s t hst
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [zero_smul, one_smul, zero_add] at hst
      exact absurd (ω.injective (hst.trans ω.map_zero.symm)) hv₀0
    · simp only [zero_smul, one_smul, add_zero] at hst
      exact absurd hst hv₀0
    · simp only [one_smul] at hst
      have : ω v₀ = v₀ :=
        calc ω v₀ = (v₀ + ω v₀) + v₀ := by
              rw [add_comm v₀, add_assoc, seressF2_add_self, add_zero]
          _ = v₀ := by rw [hst, zero_add]
      exact absurd (hωfix v₀ this) hv₀0
  obtain ⟨e, -, -, hmap, hcard⟩ :=
    certBlock_identify hfr gl62Blocks_check b φ (by norm_num) hind hint
  -- `B = ⟨x, y⟩`, by Lagrange
  have hxA : x ∉ A := fun h => hxy (hAc x h y hy)
  have hω1 : ω ≠ 1 := by
    intro h
    apply hxy
    calc x * y = ω * (y * x) := by rw [hωdef]; group
      _ = y * x := by rw [h, one_mul]
  have hω3 : ω ^ 3 = 1 := by
    have := pow_card_eq_one' (G := A) (x := ⟨ω, hω⟩)
    rw [hcA] at this
    exact congrArg Subtype.val this
  have hAz : Subgroup.zpowers ω = A := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hω) ?_
    rw [Nat.card_zpowers, orderOf_eq_prime hω3 hω1, hcA]
  obtain ⟨CBx, hCBx⟩ : ∃ C : Subgroup (V ≃ₗ[ZMod 2] V), C = B ⊓ Subgroup.centralizer {x} :=
    ⟨_, rfl⟩
  have hCBxB : CBx ≤ B := hCBx ▸ inf_le_left
  have mem_CBx : ∀ g, g ∈ CBx ↔ g ∈ B ∧ x * g = g * x := fun g => by
    rw [hCBx]; simp [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  have hACB : A ≤ CBx := fun a ha => (mem_CBx a).mpr ⟨hAB ha, (hAc a ha x hx).symm⟩
  have hxCB : x ∈ CBx := (mem_CBx x).mpr ⟨hx, rfl⟩
  have hyCB : y ∉ CBx := fun h => hxy ((mem_CBx y).mp h).2
  have hcCB : Nat.card CBx = 9 := by
    have hdvd := Subgroup.card_dvd_of_le hCBxB
    rw [hcB] at hdvd
    have hlo : ¬ Nat.card CBx ≤ 3 := by
      intro h
      have heq : A = CBx := Subgroup.eq_of_le_of_card_ge hACB (by rw [hcA]; exact h)
      exact hxA (by rw [heq]; exact hxCB)
    have hhi : Nat.card CBx ≠ 27 := by
      intro h
      have heq : CBx = B := Subgroup.eq_of_le_of_card_ge hCBxB (by rw [hcB, h])
      exact hyCB (by rw [heq]; exact hy)
    rcases seress_dvd27 hdvd with h | h | h | h <;> omega
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (V ≃ₗ[ZMod 2] V),
      H = Subgroup.closure ({x, y} : Set (V ≃ₗ[ZMod 2] V)) := ⟨_, rfl⟩
  have hxH : x ∈ H := by rw [hH]; exact Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := by rw [hH]; exact Subgroup.subset_closure (by simp)
  have hHB : H ≤ B := hH ▸ (Subgroup.closure_le _).mpr (by
    intro g hg
    rcases hg with rfl | rfl
    · exact hx
    · exact hy)
  have hAH : A ≤ H := by
    rw [← hAz, Subgroup.zpowers_le, hωdef]
    exact H.mul_mem (H.mul_mem (H.mul_mem hxH hyH) (H.inv_mem hxH)) (H.inv_mem hyH)
  have hCBH : CBx ≤ H := by
    have hle : H ⊓ CBx ≤ CBx := inf_le_right
    have hdvd := Subgroup.card_dvd_of_le hle
    rw [hcCB] at hdvd
    have hlo : ¬ Nat.card (H ⊓ CBx : Subgroup _) ≤ 3 := by
      intro h
      have heq : A = H ⊓ CBx :=
        Subgroup.eq_of_le_of_card_ge (le_inf hAH hACB) (by rw [hcA]; exact h)
      exact hxA (by rw [heq]; exact ⟨hxH, hxCB⟩)
    have h9 : Nat.card (H ⊓ CBx : Subgroup _) = 9 := by
      rcases seress_dvd9 hdvd with h | h | h <;> omega
    have heq : H ⊓ CBx = CBx := Subgroup.eq_of_le_of_card_ge hle (by rw [h9, hcCB])
    rw [← heq]
    exact inf_le_left
  have hBH : H = B := by
    have hdvd := Subgroup.card_dvd_of_le hHB
    rw [hcB] at hdvd
    have hlo : ¬ Nat.card H ≤ 9 := by
      intro h
      have heq : CBx = H := Subgroup.eq_of_le_of_card_ge hCBH (by rw [hcCB]; exact h)
      exact hyCB (by rw [heq]; exact hyH)
    have h27 : Nat.card H = 27 := by
      rcases seress_dvd27 hdvd with h | h | h | h <;> omega
    exact Subgroup.eq_of_le_of_card_ge hHB (by rw [h27, hcB])
  have hset : {g | ∃ i < gl62EData.length, g = b i} = ({x, y} : Set (V ≃ₗ[ZMod 2] V)) := by
    ext g
    simp only [gl62EData, List.length_cons, List.length_nil, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [b]
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by simp [b]⟩
      · exact ⟨1, by norm_num, by simp [b]⟩
  rw [hset] at hmap
  refine ⟨e, by rw [← hBH, hH]; exact hmap, ?_⟩
  -- the order bound
  set Nn := Subgroup.normalizer (B : Set (V ≃ₗ[ZMod 2] V))
  have hNB : ∀ g ∈ Nn, ∀ h, h ∈ B ↔ g * h * g⁻¹ ∈ B := fun g hg =>
    Subgroup.mem_normalizer_iff.mp hg
  have hNA : ∀ g ∈ Nn, ∀ a ∈ A, g * a * g⁻¹ ∈ A := by
    intro g hg a ha
    refine hZ _ ((hNB g hg a).mp (hAB ha)) fun c hc => ?_
    have hc' : g⁻¹ * c * g ∈ B := by
      rw [hNB g hg]
      simpa [mul_assoc] using hc
    have := hAc a ha _ hc'
    calc g * a * g⁻¹ * c = g * (a * (g⁻¹ * c * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * c * g) * a) * g⁻¹ := by rw [this]
      _ = c * (g * a * g⁻¹) := by group
  let C : ℕ → Set (V ≃ₗ[ZMod 2] V) :=
    fun k => if k = 0 then (B : Set _) \ A else (B : Set _) \ CBx
  have hC : ∀ k < 2, ∀ g ∈ Nn, (∀ l < k, g * b l * g⁻¹ = b l) → g * b k * g⁻¹ ∈ C k := by
    intro k hk g hg hfix
    interval_cases k
    · simp only [C, b, ↓reduceIte]
      refine ⟨(hNB g hg x).mp hx, fun h => hxA ?_⟩
      have := hNA g⁻¹ (Nn.inv_mem hg) _ h
      simpa [mul_assoc] using this
    · have hgx : g * x * g⁻¹ = x := by simpa [b] using hfix 0 (by norm_num)
      simp only [C, b, one_ne_zero, ↓reduceIte]
      refine ⟨(hNB g hg y).mp hy, fun h => hxy ?_⟩
      have h2 := ((mem_CBx _).mp h).2
      rw [← hgx] at h2
      have h3 : g * (x * y) * g⁻¹ = g * (y * x) * g⁻¹ := by
        calc g * (x * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
          _ = g * y * g⁻¹ * (g * x * g⁻¹) := h2
          _ = g * (y * x) * g⁻¹ := by group
      exact mul_left_cancel (mul_right_cancel h3)
  have hchain := seress_card_le_conj_chain Nn b C 2 hC
  have hC0 : Nat.card (C 0) = 24 := by
    simp only [C, ↓reduceIte]
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff (fun a ha => hAB ha)]
    change Nat.card B - Nat.card A = 24
    rw [hcB, hcA]
  have hC1 : Nat.card (C 1) = 18 := by
    simp only [C, one_ne_zero, ↓reduceIte]
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff (fun a ha => hCBxB ha)]
    change Nat.card B - Nat.card CBx = 18
    rw [hcB, hcCB]
  have hK : Nat.card {g // g ∈ Nn ∧ ∀ l < 2, g * b l * g⁻¹ = b l} ≤ 3 := by
    refine (hcard _ fun g hg i hi => ?_).trans ?_
    · have := hg.2 i hi
      calc g * b i = g * b i * g⁻¹ * g := by group
        _ = b i * g := by rw [this]
    · rw [Nat.card_eq_fintype_card]
      decide
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, hC0,
    hC1] at hchain
  calc Nat.card Nn ≤ 24 * 18 * Nat.card {g // g ∈ Nn ∧ ∀ l < 2, g * b l * g⁻¹ = b l} := hchain
    _ ≤ 24 * 18 * 3 := Nat.mul_le_mul_left _ hK
    _ = 1296 := by norm_num

end Core

/-! ### `SeressData` for `p^a = 4`, `e = 3` -/

section Data

theorem seress_prime_pow_eq_four {p a : ℕ} (hp : p.Prime) (h : p ^ a = 4) : p = 2 ∧ a = 2 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hp2 : p = 2 := by
    have hdvd : p ∣ 2 ^ 2 := by rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← h]; exact dvd_pow_self p ha
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  subst hp2
  exact ⟨rfl, Nat.pow_right_injective (le_refl 2) (h.trans (by norm_num))⟩

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  {G : Subgroup (V ≃ₗ[ZMod 2] V)}

namespace SeressData

variable (D : SeressData 2 G)

omit [FiniteDimensional (ZMod 2) V] in
theorem le_normalizer_B₂ : G ≤ Subgroup.normalizer (D.B : Set (V ≃ₗ[ZMod 2] V)) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · exact D.B_normal g hg h
  · intro hh
    have := D.B_normal g⁻¹ (G.inv_mem hg) _ hh
    rwa [show g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h by group] at this

omit [FiniteDimensional (ZMod 2) V] in
/-- **`|A| = |K| - 1`**: `A ≅ K^×`. -/
theorem card_A_eq [Nontrivial V] : Nat.card D.A = Nat.card D.K - 1 := by
  let _ : Field D.K := D.isField.toField
  have hfin : Finite D.K := Nat.finite_of_card_ne_zero (by
    rw [D.card_K]; exact pow_ne_zero _ (NeZero.ne 2))
  have hunit : ∀ g ∈ D.A, (g : Module.End (ZMod 2) V) * (g⁻¹ : V ≃ₗ[ZMod 2] V) = 1 ∧
      ((g⁻¹ : V ≃ₗ[ZMod 2] V) : Module.End (ZMod 2) V) * g = 1 := fun g _ =>
    ⟨LinearMap.ext fun v => by simp, LinearMap.ext fun v => by simp⟩
  let f : D.A → D.Kˣ := fun g =>
    ⟨⟨g.1, (D.mem_A g.1).mp g.2⟩, ⟨(g.1⁻¹ : V ≃ₗ[ZMod 2] V), (D.mem_A _).mp (D.A.inv_mem g.2)⟩,
      Subtype.ext (hunit g.1 g.2).1, Subtype.ext (hunit g.1 g.2).2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun g g' h => Subtype.ext (LinearEquiv.toLinearMap_injective ?_), fun u => ?_⟩
    · exact congrArg (fun u : D.Kˣ => ((u : D.K) : Module.End (ZMod 2) V)) h
    · have h1 : ((u : D.K) : Module.End (ZMod 2) V) * ((u⁻¹ : D.Kˣ) : D.K) = 1 :=
        congrArg Subtype.val u.mul_inv
      have h2 : (((u⁻¹ : D.Kˣ) : D.K) : Module.End (ZMod 2) V) * ((u : D.K)) = 1 :=
        congrArg Subtype.val u.inv_mul
      let g : V ≃ₗ[ZMod 2] V := LinearEquiv.ofLinearMap _ _ h1 h2
      have hg : g ∈ D.A := (D.mem_A g).mpr (u : D.K).2
      exact ⟨⟨g, hg⟩, Units.ext (Subtype.ext rfl)⟩
  rw [Nat.card_eq_of_bijective f hf]
  classical
  have := Fintype.ofFinite D.K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

end SeressData

/-- `(uv)³ = c³ u³ v³` if `vu = c uv` with `c` commuting with `u` and `v` (class 2). -/
theorem seress_cube_mul {Γ : Type*} [Group Γ] {u v c : Γ} (hvu : v * u = c * (u * v))
    (hcu : c * u = u * c) (hcv : c * v = v * c) : (u * v) ^ 3 = c ^ 3 * (u ^ 3 * v ^ 3) := by
  have hmu : ∀ w, u * (c * w) = c * (u * w) := fun w => by rw [← mul_assoc, ← hcu, mul_assoc]
  have hmv : ∀ w, v * (c * w) = c * (v * w) := fun w => by rw [← mul_assoc, ← hcv, mul_assoc]
  have hvu' : ∀ w, v * (u * w) = c * (u * (v * w)) := fun w => by
    rw [← mul_assoc, hvu, mul_assoc, mul_assoc]
  simp only [pow_three, mul_assoc, hmu, hmv, hvu']

namespace SeressData

variable (D : SeressData 2 G)

omit [FiniteDimensional (ZMod 2) V] in
theorem card_A_three [Nontrivial V] (ha : D.a = 2) : Nat.card D.A = 3 := by
  rw [D.card_A_eq, D.card_K, ha]
  norm_num

omit [FiniteDimensional (ZMod 2) V] in
theorem card_B_27 [Nontrivial V] (ha : D.a = 2) (he : D.e = 3) : Nat.card D.B = 27 := by
  rw [D.card_B, D.card_A_three ha, he]
  norm_num

omit [FiniteDimensional (ZMod 2) V] in
theorem pow_three_A [Nontrivial V] (ha : D.a = 2) {g : V ≃ₗ[ZMod 2] V} (hg : g ∈ D.A) :
    g ^ 3 = 1 := by
  have := pow_card_eq_one' (G := D.A) (x := ⟨g, hg⟩)
  rw [D.card_A_three ha] at this
  exact congrArg Subtype.val this

omit [FiniteDimensional (ZMod 2) V] in
theorem A_comm_B {a b : V ≃ₗ[ZMod 2] V} (ha : a ∈ D.A) (hb : b ∈ D.B) : a * b = b * a :=
  (((D.C_eq b).mp (D.B_le_C hb)).2 a ha).symm

/-- **`B` has exponent 3** (Seress: "has exponent 3, so it is unique up to isomorphism"). If
not, `{b ∈ B : b³ = 1}` is an abelian normal subgroup of `G` of order `9` containing `A`,
against `A_max`. -/
theorem pow_three_B [Nontrivial V] (ha : D.a = 2) (he : D.e = 3) {b : V ≃ₗ[ZMod 2] V}
    (hb : b ∈ D.B) : b ^ 3 = 1 := by
  have hcA := D.card_A_three ha
  have hcB := D.card_B_27 ha he
  have hrad : ∀ g ∈ D.B, g ^ 3 ∈ D.A := fun g hg => by
    have := D.rad_pow_mem_A g hg
    rwa [he, Nat.prime_three.primeFactors, Finset.prod_singleton] at this
  have hcube : ∀ u ∈ D.B, ∀ v ∈ D.B, (u * v) ^ 3 = u ^ 3 * v ^ 3 := by
    intro u hu v hv
    have hc := D.comm_mem_A v hv u hu
    have := seress_cube_mul (u := u) (v := v) (c := v * u * v⁻¹ * u⁻¹) (by group)
      (D.A_comm_B hc hu) (D.A_comm_B hc hv)
    rw [this, D.pow_three_A ha hc, one_mul]
  by_contra hb3
  -- the subgroup of elements of order dividing 3
  let X : Subgroup (V ≃ₗ[ZMod 2] V) :=
    { carrier := {g | g ∈ D.B ∧ g ^ 3 = 1}
      mul_mem' := fun {u v} hu hv => ⟨D.B.mul_mem hu.1 hv.1, by rw [hcube u hu.1 v hv.1, hu.2,
        hv.2, one_mul]⟩
      one_mem' := ⟨D.B.one_mem, one_pow 3⟩
      inv_mem' := fun {u} hu => ⟨D.B.inv_mem hu.1, by rw [inv_pow, hu.2, inv_one]⟩ }
  have mem_X : ∀ g, g ∈ X ↔ g ∈ D.B ∧ g ^ 3 = 1 := fun g => Iff.rfl
  have hXB : X ≤ D.B := fun g hg => hg.1
  have hAX : D.A ≤ X := fun a ha' => ⟨D.A_le_B ha', D.pow_three_A ha ha'⟩
  -- an element of `X ∖ A`
  have hbA : b ∉ D.A := fun h => hb3 (D.pow_three_A ha h)
  obtain ⟨y, hy, hby⟩ : ∃ y ∈ D.B, b * y ≠ y * b := by
    by_contra h
    push Not at h
    exact hbA (D.center_B b hb h)
  obtain ⟨m, hmX, hmA⟩ : ∃ m ∈ X, m ∉ D.A := by
    by_cases hy3 : y ^ 3 = 1
    · exact ⟨y, ⟨hy, hy3⟩, fun h => hby (D.A_comm_B h hb).symm⟩
    -- `A = {1, b³, b⁶}`
    have hb3A := hrad b hb
    have hcases : y ^ 3 = b ^ 3 ∨ y ^ 3 = (b ^ 3) ^ 2 := by
      have hsub : ({1, b ^ 3, (b ^ 3) ^ 2} : Set (V ≃ₗ[ZMod 2] V)) ⊆ D.A := by
        intro g hg
        rcases hg with rfl | rfl | rfl
        · exact D.A.one_mem
        · exact hb3A
        · exact D.A.pow_mem hb3A 2
      have h1 : b ^ 3 ≠ 1 := hb3
      have h2 : (b ^ 3) ^ 2 ≠ 1 := by
        intro h
        apply h1
        calc b ^ 3 = (b ^ 3) ^ 3 * ((b ^ 3) ^ 2)⁻¹ := by group
          _ = 1 := by rw [D.pow_three_A ha hb3A, h, inv_one, one_mul]
      have h3 : (b ^ 3) ^ 2 ≠ b ^ 3 := by
        intro h
        apply h1
        calc b ^ 3 = (b ^ 3) ^ 2 * (b ^ 3)⁻¹ := by group
          _ = 1 := by rw [h, mul_inv_cancel]
      have hcard3 : ({1, b ^ 3, (b ^ 3) ^ 2} : Set (V ≃ₗ[ZMod 2] V)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [h1.symm, h2.symm]), Set.ncard_pair h3.symm]
      have heq : ({1, b ^ 3, (b ^ 3) ^ 2} : Set (V ≃ₗ[ZMod 2] V)) = D.A :=
        Set.eq_of_subset_of_ncard_le hsub (by
          rw [hcard3]; exact (show Nat.card D.A = 3 from hcA).le) (Set.toFinite _)
      have hyA : y ^ 3 ∈ ({1, b ^ 3, (b ^ 3) ^ 2} : Set (V ≃ₗ[ZMod 2] V)) := heq ▸ hrad y hy
      rcases hyA with h | h | h
      · exact absurd h hy3
      · exact Or.inl h
      · exact Or.inr h
    have hnc : ∀ k : ℤ, ¬ (y * b ^ k) * b = b * (y * b ^ k) := by
      intro k h
      apply hby
      have hk : b ^ k * b = b * b ^ k := by rw [← zpow_add_one, ← zpow_one_add, add_comm]
      calc b * y = b * (y * b ^ k) * (b ^ k)⁻¹ := by group
        _ = y * b ^ k * b * (b ^ k)⁻¹ := by rw [h]
        _ = y * (b ^ k * b) * (b ^ k)⁻¹ := by group
        _ = y * b := by rw [hk]; group
    rcases hcases with h | h
    · refine ⟨y * b⁻¹, ⟨D.B.mul_mem hy (D.B.inv_mem hb), ?_⟩, fun hm => ?_⟩
      · rw [hcube y hy _ (D.B.inv_mem hb), h, inv_pow, mul_inv_cancel]
      · exact hnc (-1) (by rw [zpow_neg_one]; exact D.A_comm_B hm hb)
    · refine ⟨y * b, ⟨D.B.mul_mem hy hb, ?_⟩, fun hm => ?_⟩
      · rw [hcube y hy b hb, h, ← pow_succ, ← pow_mul]
        calc b ^ (3 * 2 + 3) = (b ^ 3) ^ 3 := by rw [← pow_mul]
          _ = 1 := D.pow_three_A ha hb3A
      · exact hnc 1 (by rw [zpow_one]; exact D.A_comm_B hm hb)
  -- `|X| = 9`, so `X` is abelian
  have hcX : Nat.card X = 9 := by
    have hdvd := Subgroup.card_dvd_of_le hXB
    rw [hcB] at hdvd
    have hlo : ¬ Nat.card X ≤ 3 := by
      intro h
      have heq : D.A = X := Subgroup.eq_of_le_of_card_ge hAX (by rw [hcA]; exact h)
      exact hmA (by rw [heq]; exact hmX)
    have hhi : Nat.card X ≠ 27 := by
      intro h
      have heq : X = D.B := Subgroup.eq_of_le_of_card_ge hXB (by rw [hcB, h])
      exact hb3 ((mem_X b).mp (by rw [heq]; exact hb)).2
    rcases seress_dvd27 hdvd with h | h | h | h <;> omega
  have hcomm : IsMulCommutative X :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [hcX]; norm_num)
  have hXA := D.A_max X (hXB.trans (D.B_le_C.trans D.C_le_G))
    (fun g hg x hx => ⟨D.B_normal g hg x hx.1, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩)
    (fun x hx y hy => congrArg Subtype.val (hcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)) hAX
  exact hmA (hXA hmX)

end SeressData

namespace SeressData

variable (D : SeressData 2 G)

/-- **Identification for `(p^a, e) = (4, 3)`**: `B` is conjugate to `gl62E`, and
`|N_{GL(V)}(B)| ≤ 1296`. -/
theorem gl62_conj (ha : D.a = 2) (he : D.e = 3) :
    ∃ e : CertV 2 6 ≃ₗ[ZMod 2] V, D.B.map (conjEquiv e.symm).toMonoidHom = gl62E ∧
      Nat.card (Subgroup.normalizer (D.B : Set (V ≃ₗ[ZMod 2] V))) ≤ 1296 := by
  have hfr : Module.finrank (ZMod 2) V = 6 := by rw [D.finrank_eq, ha, he]
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by rw [hfr]; norm_num)
  have hcA := D.card_A_three ha
  have hcB := D.card_B_27 ha he
  obtain ⟨x, hx, hxA⟩ : ∃ x ∈ D.B, x ∉ D.A := by
    by_contra h
    push Not at h
    have := Subgroup.card_le_of_le (show D.B ≤ D.A from h)
    omega
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ D.B, x * y ≠ y * x := by
    by_contra h
    push Not at h
    exact hxA (D.center_B x hx h)
  set ω := x * y * x⁻¹ * y⁻¹ with hωdef
  have hω : ω ∈ D.A := D.comm_mem_A x hx y hy
  have hω1 : ω ≠ 1 := by
    intro h
    apply hxy
    calc x * y = ω * (y * x) := by rw [hωdef]; group
      _ = y * x := by rw [h, one_mul]
  have hω3 : ∀ v, ω (ω (ω v)) = v := by
    intro v
    have h1 : ω * (ω * ω) = 1 := by rw [← D.pow_three_A ha hω, pow_three]
    have h2 := seress_apply_eq h1 v
    simp only [mul_apply_eq_comp] at h2
    exact h2
  -- `ω² + ω + 1 = 0` in the field `K`
  have hω2 : ∀ v, ω (ω v) = ω v + v := by
    let _ : Field D.K := D.isField.toField
    let w : D.K := ⟨ω, (D.mem_A ω).mp hω⟩
    have hw3 : w ^ 3 = 1 := by
      refine Subtype.ext (LinearMap.ext fun v => ?_)
      rw [SubmonoidClass.coe_pow, pow_three]
      exact hω3 v
    have hw1 : w ≠ 1 := by
      intro h
      apply hω1
      refine LinearEquiv.ext fun v => ?_
      exact congrArg (fun f : Module.End (ZMod 2) V => f v) (congrArg Subtype.val h)
    have hq : w ^ 2 + w + 1 = 0 := by
      have h1 : (w - 1) * (w ^ 2 + w + 1) = 0 := by
        rw [show (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 by ring, hw3, sub_self]
      exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hw1)
    intro v
    have h0 := congrArg (fun k : D.K => (k : Module.End (ZMod 2) V) v) hq
    simp only [w, pow_two, MulMemClass.coe_mul, AddMemClass.coe_add, OneMemClass.coe_one,
      ZeroMemClass.coe_zero, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
      LinearMap.zero_apply, LinearEquiv.coe_coe] at h0
    rw [add_assoc] at h0
    rw [eq_neg_of_add_eq_zero_left h0, seressF2_neg]
  have hωfix : ∀ v, ω v = v → v = 0 := by
    intro v hv
    have := D.fixedSpace_eq_bot_of_mem_A hω hω1
    have hv' : v ∈ fixedSpace ω := mem_fixedSpace.mpr hv
    rw [this] at hv'
    exact (Submodule.mem_bot _).mp hv'
  exact seress_gl62_core hfr hx hy D.A_le_B hcA hcB (fun a ha' b hb => D.A_comm_B ha' hb)
    (fun b hb hc => D.center_B b hb hc) (D.pow_three_B ha he hx) (D.pow_three_B ha he hy) hxy
    hω hω2 hωfix

/-- **Export (for WS2, [Ser96, Lemma 2.11(a)])**: a group `G` with `SeressData` for
`(p^a, e) = (4, 3)` is conjugate into `N(gl62E) ≤ GL(6, 2)`, and `|N(gl62E)| ≤ 1296`. -/
theorem exists_conj_gl62 (ha : D.a = 2) (he : D.e = 3) :
    ∃ e : CertV 2 6 ≃ₗ[ZMod 2] V,
      G.map (conjEquiv e.symm).toMonoidHom ≤
        Subgroup.normalizer (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6)) ∧
      Nat.card (Subgroup.normalizer (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6))) ≤ 1296 := by
  obtain ⟨e, hmap, hN⟩ := D.gl62_conj ha he
  have hNE : (Subgroup.normalizer (D.B : Set (V ≃ₗ[ZMod 2] V))).map
      (conjEquiv e.symm).toMonoidHom =
        Subgroup.normalizer (gl62E : Set (CertV 2 6 ≃ₗ[ZMod 2] CertV 2 6)) := by
    rw [← hmap]
    exact Subgroup.map_equiv_normalizer_eq _ _
  refine ⟨e, ?_, ?_⟩
  · rw [← hNE]
    exact Subgroup.map_mono D.le_normalizer_B₂
  · rw [← hNE, Subgroup.card_map_of_injective (conjEquiv e.symm).injective]
    exact hN

end SeressData

/-- **[Ser96, Thm 2.1] for `(p^a, e) = (4, 3)`**: a group with `SeressData` for these
parameters satisfies `SeressConclusion`. -/
theorem seress_gl62 (D : SeressData 2 G) (ha : D.a = 2) (he : D.e = 3) :
    SeressConclusion G := by
  obtain ⟨e, hmap, hN⟩ := D.gl62_conj ha he
  exact seressConclusion_of_conj e D.B gl62E hmap 1296 hN
    (fun hN' G' hG' => gl62_seressConclusion hN' G' hG') G D.le_normalizer_B₂

end Data

end ShortestVectorLIP.HM16
