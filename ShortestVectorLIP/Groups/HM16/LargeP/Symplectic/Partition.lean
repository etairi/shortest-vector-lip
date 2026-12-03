import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Monomial

/-!
# [HP16, Theorem 5.6]: regular partitions of `𝔽_r^k` (M5, WS5)

For `W = 𝔽_r^k` with standard basis `e_i = Pi.single i 1` (indices `Fin k`, so `e₀` is HP16's
`e₁`), the sets `Ω₁ = {e₀}` and `Ω₂ = {e_i : i ≥ 1} ∪ {e_i + e_{i+1}}` form, with their
complement, a partition preserved only by the identity of `GL(W) = Aut(W)` when `r ≠ 2`
([HP16, Theorem 5.6(2)]; the review notes that regularity holds for all of `GL(W)`):
`sympOmega2`, `eq_refl_of_preserves_omega2`. The bound `|Ω₂| ≤ 2(k - 1)` is
`card_sympOmega2_le`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

section Partition

variable {r k : ℕ}

/-- The standard basis vector `e_i` of `𝔽_r^k`. -/
def sympE (r : ℕ) {k : ℕ} (i : Fin k) : Fin k → ZMod r := Pi.single i 1

theorem sympE_apply (i j : Fin k) : sympE r i j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

@[simp] theorem sympE_same (i : Fin k) : sympE r i i = 1 := Pi.single_eq_same i 1

theorem sympE_ne {i j : Fin k} (h : j ≠ i) : sympE r i j = 0 := by
  rw [sympE_apply, ite_eq_right h]

/-- **[HP16, Theorem 5.6(2)]**: the set `Ω₂ = {e_i : i ≥ 1} ∪ {e_i + e_{i+1} : i + 1 < k}`. -/
def sympOmega2 (r k : ℕ) (w : Fin k → ZMod r) : Prop :=
  (∃ i : Fin k, (i : ℕ) ≠ 0 ∧ w = sympE r i) ∨
    ∃ i j : Fin k, (j : ℕ) = i + 1 ∧ w = sympE r i + sympE r j

instance (r k : ℕ) [NeZero r] : DecidablePred (sympOmega2 r k) := fun _ => by
  unfold sympOmega2
  infer_instance

/-- A vector of `Ω₂` is nonzero and has all coordinates in `{0, 1}`; its `i`-th coordinate is
`1` only for `e_i`, `e_{i-1} + e_i`, `e_i + e_{i+1}`. -/
theorem sympOmega2_coord [Fact (1 < r)] {w : Fin k → ZMod r} (hw : sympOmega2 r k w)
    (i : Fin k) : w i = 0 ∨ w i = 1 := by
  rcases hw with ⟨j, -, rfl⟩ | ⟨j, l, hjl, rfl⟩
  · by_cases h : i = j
    · subst h
      simp
    · simp [sympE_ne h]
  · have hjl' : j ≠ l := fun h => by rw [h] at hjl; omega
    by_cases h1 : i = j
    · subst h1
      simp [sympE_ne hjl']
    · by_cases h2 : i = l
      · subst h2
        simp [sympE_ne h1]
      · simp [sympE_ne h1, sympE_ne h2]

/-- **Regularity** ([HP16, Theorem 5.6(2)], `r ≠ 2`): an automorphism of `𝔽_r^k` fixing `e₀`
and mapping `Ω₂` into itself is the identity. -/
theorem eq_refl_of_preserves_omega2 [Fact r.Prime] (hr : r ≠ 2) {σ : (Fin k → ZMod r) ≃+
    (Fin k → ZMod r)} (hk : 0 < k) (h0 : σ (sympE r ⟨0, hk⟩) = sympE r ⟨0, hk⟩)
    (hΩ : ∀ w, sympOmega2 r k w → sympOmega2 r k (σ w)) : ∀ w, σ w = w := by
  have hr1 : Fact (1 < r) := ⟨(Fact.out : r.Prime).one_lt⟩
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    have h2r := Nat.le_of_dvd (by norm_num) this
    have := (Fact.out : r.Prime).two_le
    omega
  have h21 : (2 : ZMod r) ≠ 1 := by
    intro h
    have : (1 : ZMod r) = 0 := by linear_combination h
    exact one_ne_zero this
  -- `σ e_i = e_i` for all `i`, by induction
  have hbasis : ∀ n : ℕ, ∀ i : Fin k, (i : ℕ) ≤ n → σ (sympE r i) = sympE r i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hi)
      rw [this, h0]
    | succ n ih =>
      intro i hi
      by_cases hin : (i : ℕ) ≤ n
      · exact ih i hin
      have hi' : (i : ℕ) = n + 1 := by omega
      set j : Fin k := ⟨n, by have := i.isLt; omega⟩
      have hj : σ (sympE r j) = sympE r j := ih j le_rfl
      have hji : (i : ℕ) = j + 1 := hi'
      set u := σ (sympE r i)
      have hu : sympOmega2 r k u := hΩ _ (Or.inl ⟨i, by omega, rfl⟩)
      have hv : sympOmega2 r k (sympE r j + u) := by
        have := hΩ _ (Or.inr ⟨j, i, hji, rfl⟩)
        rwa [map_add, hj] at this
      -- the `j`-th coordinates
      have huj : u j = 0 := by
        rcases sympOmega2_coord hu j with h | h
        · exact h
        · exfalso
          rcases sympOmega2_coord hv j with h' | h' <;>
            simp only [Pi.add_apply, sympE_same, h] at h'
          · exact h2 (by rw [← h']; norm_num)
          · exact h21 (by rw [← h']; norm_num)
      have hvj : (sympE r j + u) j = 1 := by simp [huj]
      rcases hv with ⟨l, hl0, hl⟩ | ⟨l, m, hlm, hl⟩
      · -- `e_j + u = e_l`: then `l = j` and `u = 0`
        exfalso
        have hlj : l = j := by
          by_contra hne
          have := congrFun hl j
          rw [hvj, sympE_ne (Ne.symm hne)] at this
          exact one_ne_zero this
        subst hlj
        have hu0 : u = 0 := by
          have := hl
          rw [add_eq_left] at this
          exact this
        have : sympE r i = 0 := σ.injective (hu0.trans (map_zero σ).symm)
        have := congrFun this i
        simp at this
      · have hlj : l = j ∨ m = j := by
          by_contra hne
          push Not at hne
          have := congrFun hl j
          rw [hvj, Pi.add_apply, sympE_ne (Ne.symm hne.1), sympE_ne (Ne.symm hne.2),
            add_zero] at this
          exact one_ne_zero this
        rcases hlj with rfl | rfl
        · have hmi : m = i := Fin.ext (by omega)
          subst hmi
          exact add_left_cancel hl
        · -- `e_j + u = e_l + e_j` with `l + 1 = j`: `u = e_l = σ e_l`, impossible
          exfalso
          have hul : u = sympE r l := by
            rw [add_comm (sympE r l)] at hl
            exact add_left_cancel hl
          have hl' : σ (sympE r l) = sympE r l := ih l (by omega)
          have : sympE r i = sympE r l := σ.injective (hul.trans hl'.symm)
          have := congrFun this i
          rw [sympE_same, sympE_ne (fun h => by rw [h] at hi'; omega)] at this
          exact one_ne_zero this
  -- conclusion
  intro w
  have hw : w = ∑ i, (w i).val • sympE r i := by
    have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · rw [Pi.smul_apply, sympE_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro b _ hb
      rw [Pi.smul_apply, sympE_ne (Ne.symm hb), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  rw [hw, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, hbasis i i le_rfl]

/-- `|Ω₂| ≤ 2 (k - 1)`. -/
theorem card_sympOmega2_le [NeZero r] :
    (Finset.univ.filter (sympOmega2 r k)).card ≤ 2 * (k - 1) := by
  classical
  let f₁ : Fin (k - 1) → Fin k → ZMod r := fun i => sympE r ⟨i + 1, by omega⟩
  let f₂ : Fin (k - 1) → Fin k → ZMod r := fun i =>
    sympE r ⟨i, by omega⟩ + sympE r ⟨i + 1, by omega⟩
  have hsub : Finset.univ.filter (sympOmega2 r k) ⊆
      (Finset.univ.image f₁) ∪ Finset.univ.image f₂ := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨i, hi, rfl⟩ | ⟨i, j, hij, rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i - 1, by omega⟩,
        Finset.mem_univ _, ?_⟩)
      simp only [f₁]
      congr 1
      exact Fin.ext (by simp only; omega)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, by omega⟩,
        Finset.mem_univ _, ?_⟩)
      simp only [f₂]
      congr 2
      exact Fin.ext (by simp only; omega)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have h2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- `e₀ ∉ Ω₂`. -/
theorem not_sympOmega2_e0 [Fact (1 < r)] (hk : 0 < k) : ¬ sympOmega2 r k (sympE r ⟨0, hk⟩) := by
  rintro (⟨i, hi, h⟩ | ⟨i, j, hij, h⟩)
  · have := congrFun h i
    rw [sympE_same, sympE_ne (fun h' => hi (by rw [h'])), eq_comm] at this
    exact one_ne_zero this
  · have hj : j ≠ ⟨0, hk⟩ := fun h' => by rw [h'] at hij; simp at hij
    have hij' : j ≠ i := fun h' => by rw [h'] at hij; omega
    have := congrFun h j
    rw [Pi.add_apply, sympE_same, sympE_ne hj, sympE_ne hij', zero_add] at this
    exact zero_ne_one this

end Partition

end ShortestVectorLIP.HM16
