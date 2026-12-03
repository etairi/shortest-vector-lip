import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Partition

/-!
# [HP16, Theorem 5.7]: a base of size two when `r` is odd (M5, WS5)

For the monomial model `N = monoN F 𝔽_r^k` with `r` odd and `F ⊇ μ_r`, `|F| ≥ 7`, the full
normalizer of `N` has a base `x = e₀`, `y` of size two (`monoBaseTwo_oddR`), where `y` is given
by the four cases of [HP16, Theorem 5.7]:

* `k = 1`, `r ≥ 5`: `y = Σ_{w ≠ e₀} e_w` (`oddR_case_one`);
* `k ≥ 2`, `r^k ≠ 9`: `y = α e_{e₀} + Σ_{w ∉ Ω₁ ∪ Ω₂} e_w` (`oddR_case_two`);
* `r^k = 9`: `y = α e_{e₀} + 0 e_{e₁} + Σ_{w ∉ {e₀, e₁}} e_w` (`oddR_case_nine`);
* `r^k = 3`: `y = α e_{e₀} + e_{-e₀}` (`oddR_case_three`).

Here `α` generates `F^×` (only `α ∉ {0, 1}`, `α² ≠ 1`, `α³ ≠ 1` are used; review §B.3). By
[HP16, Theorem 5.5] (`exists_isMonoFix`), an element fixing `x = e₀` is monomial with data
`(σ, δ)`; each case shows `σ = 1` and `δ = 1` from `g y = y`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

section MonoBase

variable {F : Type*} [Field F]

/-- **The conclusion of [HP16, §5] for the monomial model**: the full normalizer of
`monoN F W` (one-sided: `g N g⁻¹ ⊆ N`) has a base of size two. -/
def MonoBaseTwo (F W : Type*) [Field F] [AddCommGroup W] : Prop :=
  ∃ x y : W → F, ∀ g : (W → F) ≃ₗ[F] (W → F),
    (∀ h ∈ monoN F W, g * h * g⁻¹ ∈ monoN F W) → g x = x → g y = y → g = 1

/-- The data `(σ, δ)` of [HP16, Theorem 5.5] for an element fixing `e₀`. -/
def MonoFixData {W : Type*} [AddCommGroup W] (δ : W → F) : Prop :=
  (∀ w, δ w ≠ 0) ∧ δ 0 = 1 ∧
    ∀ a, ∃ c : F, c ≠ 0 ∧ ∃ ψ : AddChar W F, ∀ w, δ w = c * ψ w * δ (w - a)

/-- Reduction to the data `(σ, δ)`: with `x = e₀`, it suffices that `y(σ w) = δ(w) y(w)` forces
`σ = 1` and `δ = 1`. -/
theorem monoBaseTwo_of_fix [Finite F] {W : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (hsep : ∀ w : W, w ≠ 0 → ∃ χ : AddChar W F, χ w ≠ 1) (y : W → F)
    (H : ∀ (σ : W ≃+ W) (δ : W → F), MonoFixData δ → (∀ w, y (σ w) = δ w * y w) →
      (∀ w, σ w = w) ∧ ∀ w, δ w = 1) : MonoBaseTwo F W := by
  refine ⟨Pi.single 0 1, y, fun g hg hx hy => ?_⟩
  obtain ⟨σ, δ, hm⟩ := exists_isMonoFix hsep hg hx
  obtain ⟨hσ, hδ⟩ := H σ δ ⟨hm.ne_zero, hm.zero, hm.char⟩ ((hm.fix_iff y).mp hy)
  refine LinearEquiv.ext fun f => funext fun w => ?_
  have := hm.apply f w
  rw [hσ, hδ, one_mul] at this
  exact this

theorem symp_card_pi {r k : ℕ} [NeZero r] : Fintype.card (Fin k → ZMod r) = r ^ k := by
  simp [ZMod.card]

/-- An automorphism of `𝔽_r^k` fixing the standard basis is the identity. -/
theorem symp_eq_refl_of_basis {r k : ℕ} [NeZero r] {σ : (Fin k → ZMod r) ≃+ (Fin k → ZMod r)}
    (h : ∀ i, σ (sympE r i) = sympE r i) : ∀ w, σ w = w := by
  intro w
  have hw : w = ∑ i, (w i).val • sympE r i := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · rw [Pi.smul_apply, sympE_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro b _ hb
      rw [Pi.smul_apply, sympE_ne (Ne.symm hb), smul_zero]
    · intro h'
      exact absurd (Finset.mem_univ l) h'
  rw [hw, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, h i]

/-- The number of entries `δ(w) ≠ 1` is at most `m` ⇒ the ¾-lemma applies when `4 m < |W|`. -/
theorem symp_delta_eq_one_of_bad [DecidableEq F] {W : Type*} [AddCommGroup W] [Fintype W]
    [DecidableEq W] {δ : W → F} (hd : MonoFixData δ) (B : Finset W)
    (hB : ∀ w, δ w ≠ 1 → w ∈ B) (hcard : 4 * B.card < Fintype.card W) : ∀ w, δ w = 1 := by
  refine eq_one_of_card_ones hd.2.2 ?_
  have hsub : Finset.univ.filter (fun w => ¬ δ w = 1) ⊆ B := fun w hw =>
    hB w (Finset.mem_filter.mp hw).2
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun w => δ w = 1)
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  omega

end MonoBase

section OddR

variable {F : Type*} [Field F] [DecidableEq F] {r k : ℕ}

/-- **[HP16, Theorem 5.7], case `k = 1`, `r ≥ 5`**: `y = Σ_{w ≠ e₀} e_w`. -/
theorem oddR_case_one [Fact r.Prime] [NeZero r] (hr5 : 5 ≤ r)
    (σ : (Fin 1 → ZMod r) ≃+ (Fin 1 → ZMod r)) (δ : (Fin 1 → ZMod r) → F)
    (hd : MonoFixData δ)
    (hy : ∀ w, (if σ w = sympE r 0 then (0 : F) else 1) =
      δ w * (if w = sympE r 0 then 0 else 1)) :
    (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  have hr1 : Fact (1 < r) := ⟨by omega⟩
  have hne : ∀ w, w ≠ sympE r 0 → σ w ≠ sympE r 0 := by
    intro w hw h
    have := hy w
    rw [ite_eq_left h, ite_eq_right hw, mul_one] at this
    exact hd.1 w this.symm
  have hσ0 : σ (sympE r 0) = sympE r 0 := by
    obtain ⟨v, hv⟩ := σ.surjective (sympE r 0)
    by_cases h : v = sympE r 0
    · rw [h] at hv
      exact hv
    · exact absurd hv (hne v h)
  have hσ : ∀ w, σ w = w := eq_refl_of_preserves_omega2 (by omega) (by norm_num) hσ0
    (fun w hw => by
      rcases hw with ⟨i, hi, -⟩ | ⟨i, j, hij, -⟩
      · exact absurd (Fin.val_eq_zero i) hi
      · have := j.2; omega)
  refine ⟨hσ, symp_delta_eq_one_of_bad hd {sympE r 0} (fun w hw => ?_) ?_⟩
  · by_contra h
    rw [Finset.mem_singleton] at h
    have := hy w
    rw [hσ, ite_eq_right h, mul_one] at this
    exact hw this.symm
  · rw [Finset.card_singleton, symp_card_pi, pow_one]
    omega

/-- `8 k < r^k` for `k ≥ 2` and (`r ≥ 5` or `r = 3`, `k ≥ 3`). -/
theorem symp_eight_mul_lt (hr : 5 ≤ r ∨ (r = 3 ∧ 3 ≤ k)) (hk : 2 ≤ k) : 8 * k < r ^ k := by
  rcases hr with hr | ⟨rfl, hk3⟩
  · induction k, hk using Nat.le_induction with
    | base => nlinarith
    | succ n hn ih =>
      have h1 : 2 ≤ r ^ n :=
        le_trans (by omega : 2 ≤ r) (Nat.le_self_pow (by omega : n ≠ 0) r)
      rw [pow_succ]
      nlinarith
  · induction k, hk3 using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      have := ih (by omega)
      omega

/-- The vector `y` of [HP16, Theorem 5.7], case `k ≥ 2`, `r^k ≠ 9`:
`y = α e_{e₀} + Σ_{w ∉ Ω₁ ∪ Ω₂} e_w`. -/
def oddRY2 (r k : ℕ) [NeZero r] (hk : 0 < k) (α : F) (w : Fin k → ZMod r) : F :=
  if w = sympE r ⟨0, hk⟩ then α else if sympOmega2 r k w then 0 else 1

/-- **[HP16, Theorem 5.7], case `k ≥ 2`, `r^k ≠ 9`.** -/
theorem oddR_case_two [Fact r.Prime] [NeZero r] (hr2 : r ≠ 2) (hk : 2 ≤ k)
    (h9 : 5 ≤ r ∨ (r = 3 ∧ 3 ≤ k)) {α : F} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (σ : (Fin k → ZMod r) ≃+ (Fin k → ZMod r)) (δ : (Fin k → ZMod r) → F) (hd : MonoFixData δ)
    (hy : ∀ w, oddRY2 r k (by omega) α (σ w) = δ w * oddRY2 r k (by omega) α w) :
    (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  have hr1 : Fact (1 < r) := ⟨(Fact.out : r.Prime).one_lt⟩
  have hk0 : 0 < k := by omega
  set e₀ := sympE r ⟨0, hk0⟩ with he₀
  set y := oddRY2 r k hk0 α
  have hyv0 : ∀ v, y v = 0 ↔ sympOmega2 r k v := by
    intro v
    simp only [y, oddRY2]
    by_cases h : v = e₀
    · rw [ite_eq_left h, h]
      exact ⟨fun h' => absurd h' hα0, fun h' => absurd h' (not_sympOmega2_e0 hk0)⟩
    · rw [ite_eq_right h]
      by_cases h' : sympOmega2 r k v
      · simp [h']
      · simp [h']
  have hyvα : ∀ v, y v = α → v = e₀ := by
    intro v hv
    by_contra h
    simp only [y, oddRY2] at hv
    rw [ite_eq_right h] at hv
    by_cases h' : sympOmega2 r k v
    · rw [ite_eq_left h'] at hv
      exact hα0 hv.symm
    · rw [ite_eq_right h'] at hv
      exact hα1 hv.symm
  have hyv1 : ∀ v, v ≠ e₀ → ¬ sympOmega2 r k v → y v = 1 := fun v h h' => by
    simp only [y, oddRY2]
    rw [ite_eq_right h, ite_eq_right h']
  have hΩ : ∀ w, sympOmega2 r k w → sympOmega2 r k (σ w) := fun w hw =>
    (hyv0 (σ w)).mp (by rw [hy, (hyv0 w).mpr hw, mul_zero])
  have hΩ' : ∀ w, sympOmega2 r k (σ w) → sympOmega2 r k w := by
    intro w h
    have := hy w
    rw [(hyv0 _).mpr h] at this
    exact (hyv0 w).mp ((mul_eq_zero.mp this.symm).resolve_left (hd.1 w))
  classical
  have hδ : ∀ w, δ w = 1 := by
    refine symp_delta_eq_one_of_bad hd
      ((Finset.univ.filter (sympOmega2 r k)) ∪ {e₀, σ.symm e₀}) (fun w hw => ?_) ?_
    · by_contra hB
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hB
      obtain ⟨hw1, hw2, hw3⟩ := hB
      have hσw : σ w ≠ e₀ := fun h => hw3 (by rw [← h, AddEquiv.symm_apply_apply])
      have := hy w
      rw [hyv1 _ hσw (fun h => hw1 (hΩ' w h)), hyv1 w hw2 hw1, mul_one] at this
      exact hw this.symm
    · have h1 := card_sympOmega2_le (r := r) (k := k)
      have h2 := Finset.card_union_le (Finset.univ.filter (sympOmega2 r k))
        ({e₀, σ.symm e₀} : Finset _)
      have h3 : ({e₀, σ.symm e₀} : Finset (Fin k → ZMod r)).card ≤ 2 := Finset.card_le_two
      have h4 := symp_eight_mul_lt h9 hk
      rw [symp_card_pi]
      omega
  have hσ0 : σ e₀ = e₀ := hyvα _ (by rw [hy, hδ, one_mul]; simp [y, oddRY2, he₀])
  exact ⟨eq_refl_of_preserves_omega2 hr2 hk0 hσ0 hΩ, hδ⟩

/-- In exponent `3`, a nontrivial character takes the value `1` on at most a third of `W`. -/
theorem three_mul_card_ker_le {W : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (h3 : ∀ w : W, 3 • w = 0) {ψ : AddChar W F} {w₁ : W} (hw₁ : ψ w₁ ≠ 1) :
    3 * (Finset.univ.filter fun w => ψ w = 1).card ≤ Fintype.card W := by
  set K := Finset.univ.filter fun w => ψ w = 1
  set K₁ := K.map (Equiv.addRight w₁).toEmbedding
  set K₂ := K.map (Equiv.addRight (2 • w₁)).toEmbedding
  have hK : ∀ x, x ∈ K ↔ ψ x = 1 := fun x => by simp [K]
  have hmem : ∀ (t x : W), x ∈ K.map (Equiv.addRight t).toEmbedding ↔ ψ (x - t) = 1 := by
    intro t x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight, hK]
    exact ⟨fun ⟨k, hk, hkx⟩ => by rw [← hkx, add_sub_cancel_right]; exact hk,
      fun h => ⟨x - t, h, sub_add_cancel x t⟩⟩
  have hw2 : ψ (2 • w₁) ≠ 1 := by
    intro h
    apply hw₁
    have e : w₁ = 3 • w₁ - 2 • w₁ := by
      rw [show 3 • w₁ = 2 • w₁ + w₁ from succ_nsmul w₁ 2]
      abel
    rw [e, AddChar.map_sub_eq_div, h3, AddChar.map_zero_eq_one, h, div_one]
  have hd01 : Disjoint K K₁ := Finset.disjoint_left.mpr fun x hx hx₁ => by
    rw [hK] at hx
    rw [hmem, AddChar.map_sub_eq_div, hx] at hx₁
    exact hw₁ (by rw [one_div, inv_eq_one] at hx₁; exact hx₁)
  have hd02 : Disjoint K K₂ := Finset.disjoint_left.mpr fun x hx hx₂ => by
    rw [hK] at hx
    rw [hmem, AddChar.map_sub_eq_div, hx] at hx₂
    exact hw2 (by rw [one_div, inv_eq_one] at hx₂; exact hx₂)
  have hd12 : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
    rw [hmem] at hx₁ hx₂
    apply hw₁
    have e : w₁ = (x - w₁) - (x - 2 • w₁) := by rw [two_nsmul]; abel
    rw [e, AddChar.map_sub_eq_div, hx₁, hx₂, div_one]
  have h1 := Finset.card_union_of_disjoint hd01
  have h2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
  have hle := Finset.card_le_univ (K ∪ K₁ ∪ K₂)
  rw [Finset.card_map] at h1 h2
  rw [h2, h1] at hle
  omega

/-- In exponent `3`: if `c ψ(w) = 1` for more than a third of `W`, then `c = 1`, `ψ = 1`. -/
theorem eq_one_of_card_ones_char_three {W : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (h3 : ∀ w : W, 3 • w = 0) {c : F} (ψ : AddChar W F)
    (h : Fintype.card W < 3 * (Finset.univ.filter fun w => c * ψ w = 1).card) :
    c = 1 ∧ ∀ w, ψ w = 1 := by
  set Y := Finset.univ.filter fun w => c * ψ w = 1
  have hY : Y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hY
    rw [hY, Finset.card_empty] at h
    omega
  obtain ⟨y₀, hy₀⟩ := hY
  have hy₀' : c * ψ y₀ = 1 := (Finset.mem_filter.mp hy₀).2
  have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one hy₀'
  have hψ : ∀ w, ψ w = 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨w₁, hw₁⟩ := hne
    have hYK : Y.card ≤ (Finset.univ.filter fun w => ψ w = 1).card := by
      refine Finset.card_le_card_of_injOn (fun w => w - y₀) ?_ ?_
      · intro w hw
        have hw' : c * ψ w = 1 := (Finset.mem_filter.mp hw).2
        have he : ψ w = ψ y₀ := mul_left_cancel₀ hc (hw'.trans hy₀'.symm)
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [AddChar.map_sub_eq_div, he, div_self (AddChar.val_isUnit ψ y₀).ne_zero]
      · intro a _ b _ hab
        exact sub_left_injective hab
    have := three_mul_card_ker_le h3 hw₁
    omega
  refine ⟨?_, hψ⟩
  rwa [hψ, mul_one] at hy₀'

/-- The vector `y` of [HP16, Theorem 5.7], case `r^k = 9`. -/
def oddRY9 (α : F) (w : Fin 2 → ZMod 3) : F :=
  if w = sympE 3 0 then α else if w = sympE 3 1 then 0 else 1

omit [DecidableEq F] in
theorem oddRY9_e0 (α : F) : oddRY9 α (sympE 3 0) = α := by simp [oddRY9]

theorem symp_e01 : sympE 3 (0 : Fin 2) ≠ sympE 3 1 := by decide

omit [DecidableEq F] in
theorem oddRY9_e1 (α : F) : oddRY9 α (sympE 3 1) = 0 := by
  simp [oddRY9, Ne.symm symp_e01]

omit [DecidableEq F] in
theorem oddRY9_other (α : F) {v : Fin 2 → ZMod 3} (h : v ≠ sympE 3 0) (h' : v ≠ sympE 3 1) :
    oddRY9 α v = 1 := by
  simp only [oddRY9]
  rw [ite_eq_right h, ite_eq_right h']

/-- **[HP16, Theorem 5.7], case `r^k = 9`** (review §B.3: the bad set has at most `5` points). -/
theorem oddR_case_nine {α : F} (hα0 : α ≠ 0) (hα2 : α ^ 2 ≠ 1)
    (σ : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)) (δ : (Fin 2 → ZMod 3) → F) (hd : MonoFixData δ)
    (hy : ∀ w, oddRY9 α (σ w) = δ w * oddRY9 α w) : (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  classical
  have hyv0 : ∀ v, oddRY9 α v = 0 → v = sympE 3 1 := by
    intro v hv
    by_contra h
    by_cases h' : v = sympE 3 0
    · rw [h', oddRY9_e0] at hv
      exact hα0 hv
    · rw [oddRY9_other α h' h] at hv
      exact one_ne_zero hv
  have hσ1 : σ (sympE 3 1) = sympE 3 1 := hyv0 _ (by rw [hy, oddRY9_e1, mul_zero])
  have hσ0 : σ (sympE 3 0) = sympE 3 0 := by
    by_contra hne
    set p := σ.symm (sympE 3 0)
    have hp : σ p = sympE 3 0 := AddEquiv.apply_symm_apply σ _
    have hp0 : p ≠ sympE 3 0 := fun h => hne (by rw [← h, hp, h])
    have hp1 : p ≠ sympE 3 1 := fun h => symp_e01 (by rw [← hp, h, hσ1])
    have hδp : δ p = α := by
      have := hy p
      rw [hp, oddRY9_e0, oddRY9_other α hp0 hp1, mul_one] at this
      exact this.symm
    have hσe1 : σ (sympE 3 0) ≠ sympE 3 1 := fun h =>
      symp_e01 (σ.injective (h.trans hσ1.symm))
    have hδ0 : δ (sympE 3 0) * α = 1 := by
      have := hy (sympE 3 0)
      rw [oddRY9_other α hne hσe1, oddRY9_e0] at this
      exact this.symm
    have hδw : ∀ w, w ≠ sympE 3 0 → w ≠ sympE 3 1 → w ≠ p → δ w = 1 := by
      intro w h0 h1 h2
      have hσw0 : σ w ≠ sympE 3 0 := fun h => h2 (σ.injective (h.trans hp.symm))
      have hσw1 : σ w ≠ sympE 3 1 := fun h => h1 (σ.injective (h.trans hσ1.symm))
      have := hy w
      rw [oddRY9_other α hσw0 hσw1, oddRY9_other α h0 h1, mul_one] at this
      exact this.symm
    set a := p - sympE 3 0
    obtain ⟨c, -, ψ, hψ⟩ := hd.2.2 a
    set B : Finset (Fin 2 → ZMod 3) :=
      ([sympE 3 0, sympE 3 1, p, sympE 3 1 + a, p + a] : List _).toFinset
    have hones : ∀ w, w ∉ B → c * ψ w = 1 := by
      intro w hw
      simp only [B, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hw
      obtain ⟨h0, h1, h2, h3, h4⟩ := hw
      have hw1 : w - a ≠ sympE 3 0 := fun h => h2 (by
        rw [sub_eq_iff_eq_add] at h
        rw [h]
        simp only [a]
        abel)
      have hw2 : w - a ≠ sympE 3 1 := fun h => h3 (by rw [sub_eq_iff_eq_add] at h; exact h)
      have hw3 : w - a ≠ p := fun h => h4 (by rw [sub_eq_iff_eq_add] at h; exact h)
      have := hψ w
      rw [hδw w h0 h1 h2, hδw (w - a) hw1 hw2 hw3, mul_one] at this
      exact this.symm
    have hcard : Fintype.card (Fin 2 → ZMod 3) <
        3 * (Finset.univ.filter fun w => c * ψ w = 1).card := by
      have hsub : Bᶜ ⊆ Finset.univ.filter fun w => c * ψ w = 1 := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hones w (Finset.mem_compl.mp hw)⟩
      have h1 := Finset.card_le_card hsub
      have h2 : B.card ≤ 5 := List.toFinset_card_le _
      have h3 := Finset.card_compl B
      rw [symp_card_pi] at *
      norm_num at h3 ⊢
      omega
    obtain ⟨hc1, hψ1⟩ := eq_one_of_card_ones_char_three (fun w => by
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
      rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_mul]) ψ hcard
    have := hψ p
    rw [hc1, hψ1, one_mul, one_mul, show p - a = sympE 3 0 by simp only [a]; abel, hδp] at this
    apply hα2
    rw [pow_two]
    calc α * α = δ (sympE 3 0) * α := by rw [← this]
      _ = 1 := hδ0
  have hσ : ∀ w, σ w = w := symp_eq_refl_of_basis fun i => by
    fin_cases i
    · exact hσ0
    · exact hσ1
  refine ⟨hσ, symp_delta_eq_one_of_bad hd {sympE 3 1} (fun w hw => ?_) (by
    rw [Finset.card_singleton, symp_card_pi]; norm_num)⟩
  by_contra h
  rw [Finset.mem_singleton] at h
  apply hw
  have := hy w
  rw [hσ] at this
  by_cases h0 : w = sympE 3 0
  · subst h0
    rw [oddRY9_e0] at this
    exact (mul_eq_right₀ hα0).mp this.symm
  · rw [oddRY9_other α h0 h, mul_one] at this
    exact this.symm

/-- The vector `y` of [HP16, Theorem 5.7], case `r^k = 3`: `y = α e_{e₀} + e_{-e₀}`. -/
def oddRY3 (α : F) (w : Fin 1 → ZMod 3) : F :=
  if w = sympE 3 0 then α else if w = 0 then 0 else 1

theorem symp_fin1_zmod3 (w : Fin 1 → ZMod 3) : w = 0 ∨ w = sympE 3 0 ∨ w = -sympE 3 0 := by
  revert w
  decide

omit [DecidableEq F] in
/-- **[HP16, Theorem 5.7], case `r^k = 3`** (here `q ≡ 1 mod 3`, `q ≥ 7`, so `α³ ≠ 1`; the
coprime sub-case `q = 4` does not arise). -/
theorem oddR_case_three {α : F} (hα0 : α ≠ 0) (hα3 : α ^ 3 ≠ 1)
    (σ : (Fin 1 → ZMod 3) ≃+ (Fin 1 → ZMod 3)) (δ : (Fin 1 → ZMod 3) → F) (hd : MonoFixData δ)
    (hy : ∀ w, oddRY3 α (σ w) = δ w * oddRY3 α w) : (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  have he0 : sympE 3 (0 : Fin 1) ≠ 0 := by decide
  have hneg : -sympE 3 (0 : Fin 1) ≠ sympE 3 0 := by decide
  have hneg0 : -sympE 3 (0 : Fin 1) ≠ 0 := by decide
  have hy0 : oddRY3 α (sympE 3 0) = α := by simp [oddRY3]
  have hyn : oddRY3 α (-sympE 3 0) = 1 := by
    simp only [oddRY3]
    rw [ite_eq_right hneg, ite_eq_right hneg0]
  have hσ0 : σ (sympE 3 0) = sympE 3 0 := by
    rcases symp_fin1_zmod3 (σ (sympE 3 0)) with h | h | h
    · exact absurd (σ.injective (h.trans (map_zero σ).symm)) he0
    · exact h
    · exfalso
      have hσn : σ (-sympE 3 0) = sympE 3 0 := by rw [map_neg, h, neg_neg]
      have h1 : δ (sympE 3 0) * α = 1 := by
        have := hy (sympE 3 0)
        rw [h, hyn, hy0] at this
        exact this.symm
      have h2 : δ (-sympE 3 0) = α := by
        have := hy (-sympE 3 0)
        rw [hσn, hy0, hyn, mul_one] at this
        exact this.symm
      obtain ⟨c, -, ψ, hψ⟩ := hd.2.2 (sympE 3 0)
      have e0 := hψ 0
      have e1 := hψ (sympE 3 0)
      have e2 := hψ (-sympE 3 0)
      rw [zero_sub, h2, AddChar.map_zero_eq_one, mul_one, hd.2.1] at e0
      rw [sub_self, hd.2.1, mul_one] at e1
      rw [show -sympE 3 (0 : Fin 1) - sympE 3 0 = sympE 3 0 by decide, h2] at e2
      have hψ0 : ψ (-sympE 3 0) * ψ (sympE 3 0) = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      apply hα3
      -- `1 = c α`, `δ e₀ = c ψ(e₀)`, `α = c ψ(-e₀) δ(e₀)`, `δ(e₀) α = 1`
      have h3 : α = c * c := by
        rw [e2, e1]
        linear_combination c * c * hψ0
      linear_combination α ^ 2 * h3 + (c * α + 1) * e0.symm
  have hσ : ∀ w, σ w = w := symp_eq_refl_of_basis fun i => by
    fin_cases i
    exact hσ0
  refine ⟨hσ, fun w => ?_⟩
  rcases symp_fin1_zmod3 w with h | h | h
  · rw [h, hd.2.1]
  · subst h
    have := hy (sympE 3 0)
    rw [hσ, hy0] at this
    exact (mul_eq_right₀ hα0).mp this.symm
  · subst h
    have := hy (-sympE 3 0)
    rw [hσ, hyn, mul_one] at this
    exact this.symm

/-- **[HP16, Theorem 5.7] (`r` odd)**: if `F` contains a primitive `r`-th root of unity and
`|F| ≥ 7`, the normalizer of `monoN F 𝔽_r^k` has a base of size two. -/
theorem monoBaseTwo_oddR [Fintype F] [Fact r.Prime] (hr2 : r ≠ 2) {ζ : F}
    (hζ : IsPrimitiveRoot ζ r) (hk : 1 ≤ k) (hq : 7 ≤ Fintype.card F) :
    MonoBaseTwo F (Fin k → ZMod r) := by
  have hr0 : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  have hsep : ∀ w : Fin k → ZMod r, w ≠ 0 → ∃ χ : AddChar (Fin k → ZMod r) F, χ w ≠ 1 :=
    fun w hw => exists_addChar_ne_one_pi hζ hw
  -- a generator `α` of `F^×`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  have hcardU : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hpow : ∀ m, 0 < m → m < 6 → (g : F) ^ m ≠ 1 := by
    intro m hm0 hm6 h
    have : g ^ m = 1 := Units.ext (by simpa using h)
    exact pow_ne_one_of_lt_orderOf hm0.ne' (by omega) this
  have hα0 : (g : F) ≠ 0 := g.ne_zero
  have hα1 : (g : F) ≠ 1 := by simpa using hpow 1 (by norm_num) (by norm_num)
  have hα2 := hpow 2 (by norm_num) (by norm_num)
  have hα3 := hpow 3 (by norm_num) (by norm_num)
  have hr3 : 3 ≤ r := by
    have := (Fact.out : r.Prime).two_le
    omega
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    rcases Nat.lt_or_ge r 5 with hr5 | hr5
    · have hr3' : r = 3 := by
        rcases (by omega : r = 3 ∨ r = 4) with h | h
        · exact h
        · exact absurd (h ▸ (Fact.out : r.Prime)) (by norm_num)
      subst hr3'
      exact monoBaseTwo_of_fix hsep (oddRY3 (g : F)) fun σ δ hd hy =>
        oddR_case_three hα0 hα3 σ δ hd hy
    · exact monoBaseTwo_of_fix hsep (fun w => if w = sympE r 0 then (0 : F) else 1)
        fun σ δ hd hy => oddR_case_one hr5 σ δ hd hy
  · by_cases h9 : r = 3 ∧ k = 2
    · obtain ⟨rfl, rfl⟩ := h9
      exact monoBaseTwo_of_fix hsep (oddRY9 (g : F)) fun σ δ hd hy =>
        oddR_case_nine hα0 hα2 σ δ hd hy
    · have h9' : 5 ≤ r ∨ (r = 3 ∧ 3 ≤ k) := by
        rcases Nat.lt_or_ge r 5 with hr5 | hr5
        · right
          have hr3' : r = 3 := by
            rcases (by omega : r = 3 ∨ r = 4) with h | h
            · exact h
            · exact absurd (h ▸ (Fact.out : r.Prime)) (by norm_num)
          exact ⟨hr3', by omega⟩
        · exact Or.inl hr5
      exact monoBaseTwo_of_fix hsep (oddRY2 r k (by omega) (g : F)) fun σ δ hd hy =>
        oddR_case_two hr2 hk2 h9' hα0 hα1 σ δ hd hy

end OddR

end ShortestVectorLIP.HM16
