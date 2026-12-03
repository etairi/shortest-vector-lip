import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.OddR

/-!
# [HP16, Theorem 5.6(3)]: a regular partition of `𝔽₂^k` (M5, WS5)

For `W = 𝔽₂^k` (`k ≥ 4`) with standard basis `e_i = sympE 2 i` (indices `Fin k`, so `e₀, e₁` are
HP16's `e₁, e₂`), the set
`Ω₃ = {e_i : i ≥ 2} ∪ {e_i + e_{i+1} : i ≥ 1} ∪ {e_{k-1} + e₀}` (`sympOmega3`) is preserved
only by the identity among the automorphisms of `W` fixing `e₀` and `e₁`
(`eq_refl_of_preserves_omega3`, [HP16, Theorem 5.6(3)]; regularity holds for all of `GL(W)`).
Its size is at most `2k - 3` (`card_sympOmega3_le`), and it avoids `⟨e₀, e₁⟩`
(`sympOmega3_exists_coord`).

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

section PartitionTwo

variable {k : ℕ}

/-- **[HP16, Theorem 5.6(3)]** (`r = 2`): the set
`Ω₃ = {e_i : i ≥ 2} ∪ {e_i + e_{i+1} : i ≥ 1} ∪ {e_{k-1} + e₀}` (indices from `0`). -/
def sympOmega3 (k : ℕ) (w : Fin k → ZMod 2) : Prop :=
  (∃ i : Fin k, 2 ≤ (i : ℕ) ∧ w = sympE 2 i) ∨
    (∃ i j : Fin k, 1 ≤ (i : ℕ) ∧ (j : ℕ) = i + 1 ∧ w = sympE 2 i + sympE 2 j) ∨
    ∃ i j : Fin k, (i : ℕ) + 1 = k ∧ (j : ℕ) = 0 ∧ w = sympE 2 i + sympE 2 j

instance (k : ℕ) : DecidablePred (sympOmega3 k) := fun _ => by
  unfold sympOmega3
  infer_instance

theorem sympTwo_add_apply_of_ne {i j l : Fin k} (hi : l ≠ i) (hj : l ≠ j) :
    (sympE 2 i + sympE 2 j) l = 0 := by
  rw [Pi.add_apply, sympE_ne hi, sympE_ne hj, add_zero]

theorem sympTwo_add_apply_left {i j : Fin k} (h : i ≠ j) : (sympE 2 i + sympE 2 j) i = 1 := by
  rw [Pi.add_apply, sympE_same, sympE_ne h, add_zero]

theorem sympTwo_add_apply_right {i j : Fin k} (h : i ≠ j) : (sympE 2 i + sympE 2 j) j = 1 := by
  rw [Pi.add_apply, sympE_same, sympE_ne (Ne.symm h), zero_add]

theorem sympTwo_zmod2 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- An element of `Ω₃` is nonzero at some coordinate `≥ 2`; so `Ω₃ ∩ ⟨e₀, e₁⟩ = ∅`. -/
theorem sympOmega3_exists_coord (hk : 3 ≤ k) {w : Fin k → ZMod 2} (hw : sympOmega3 k w) :
    ∃ i : Fin k, 2 ≤ (i : ℕ) ∧ w i ≠ 0 := by
  rcases hw with ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩
  · exact ⟨i, hi, by rw [sympE_same]; exact one_ne_zero⟩
  · have hij : i ≠ j := fun h => by rw [h] at hj; omega
    exact ⟨j, by omega, by rw [sympTwo_add_apply_right hij]; exact one_ne_zero⟩
  · have hij : i ≠ j := fun h => by subst h; omega
    exact ⟨i, by omega, by rw [sympTwo_add_apply_left hij]; exact one_ne_zero⟩

/-- An element of `Ω₃` has at most two nonzero coordinates. -/
theorem sympOmega3_not_three {w : Fin k → ZMod 2} (hw : sympOmega3 k w) {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : w a ≠ 0) (hb : w b ≠ 0) (hc : w c ≠ 0) :
    False := by
  have h2 : ∀ i j : Fin k, w = sympE 2 i + sympE 2 j → False := by
    rintro i j rfl
    by_cases hai : a = i
    · subst hai
      by_cases hbj : b = j
      · subst hbj
        exact hc (sympTwo_add_apply_of_ne (Ne.symm hac) (Ne.symm hbc))
      · by_cases hcj : c = j
        · subst hcj
          exact hb (sympTwo_add_apply_of_ne (Ne.symm hab) hbj)
        · exact hc (sympTwo_add_apply_of_ne (Ne.symm hac) hcj)
    · by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi
          exact hc (sympTwo_add_apply_of_ne (Ne.symm hbc) (Ne.symm hac))
        · exact hb (sympTwo_add_apply_of_ne hbi (Ne.symm hab))
      · exact ha (sympTwo_add_apply_of_ne hai haj)
  rcases hw with ⟨i, -, rfl⟩ | ⟨i, j, -, -, h⟩ | ⟨i, j, -, -, h⟩
  · by_cases hai : a = i
    · subst hai
      exact hb (sympE_ne (Ne.symm hab))
    · exact ha (sympE_ne hai)
  · exact h2 i j h
  · exact h2 i j h

/-- The element of `Ω₃` with coordinate `t - 1` nonzero and some coordinate `≥ t` nonzero is
`e_{t-1} + e_t` (`2 ≤ t ≤ k - 2`). -/
theorem sympOmega3_eq_of_coord {t : ℕ} (ht : 2 ≤ t) (htk : t + 2 ≤ k) {w : Fin k → ZMod 2}
    (hw : sympOmega3 k w) (hw1 : w ⟨t - 1, by omega⟩ ≠ 0)
    (hw2 : ∃ i : Fin k, t ≤ (i : ℕ) ∧ w i ≠ 0) :
    w = sympE 2 ⟨t - 1, by omega⟩ + sympE 2 ⟨t, by omega⟩ := by
  obtain ⟨l, hl, hwl⟩ := hw2
  rcases hw with ⟨i, -, rfl⟩ | ⟨i, j, -, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩
  · exfalso
    have hti : (⟨t - 1, by omega⟩ : Fin k) = i := by
      by_contra h
      exact hw1 (sympE_ne h)
    have hli : l ≠ i := fun h => by rw [← h] at hti; simp [Fin.ext_iff] at hti; omega
    exact hwl (sympE_ne hli)
  · by_cases hti : (⟨t - 1, by omega⟩ : Fin k) = i
    · have htj : (⟨t, by omega⟩ : Fin k) = j := by
        rw [Fin.ext_iff] at hti ⊢
        simp only at hti ⊢
        omega
      rw [hti, htj]
    · exfalso
      by_cases htj : (⟨t - 1, by omega⟩ : Fin k) = j
      · rw [Fin.ext_iff] at htj
        simp only at htj
        have hli : l ≠ i := fun h => by rw [h] at hl; omega
        have hlj : l ≠ j := fun h => by rw [h] at hl; omega
        exact hwl (sympTwo_add_apply_of_ne hli hlj)
      · exact hw1 (sympTwo_add_apply_of_ne hti htj)
  · exfalso
    have hti : (⟨t - 1, by omega⟩ : Fin k) ≠ i := fun h => by
      rw [Fin.ext_iff] at h; simp only at h; omega
    have htj : (⟨t - 1, by omega⟩ : Fin k) ≠ j := fun h => by
      rw [Fin.ext_iff] at h; simp only at h; omega
    exact hw1 (sympTwo_add_apply_of_ne hti htj)

/-- The elements of `Ω₃` with last coordinate nonzero. -/
theorem sympOmega3_last {w : Fin k → ZMod 2} (hk : 4 ≤ k) (hw : sympOmega3 k w)
    (hl : w ⟨k - 1, by omega⟩ ≠ 0) :
    w = sympE 2 ⟨k - 1, by omega⟩ ∨
      w = sympE 2 ⟨k - 2, by omega⟩ + sympE 2 ⟨k - 1, by omega⟩ ∨
      w = sympE 2 ⟨k - 1, by omega⟩ + sympE 2 ⟨0, by omega⟩ := by
  rcases hw with ⟨i, -, rfl⟩ | ⟨i, j, -, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩
  · left
    have : (⟨k - 1, by omega⟩ : Fin k) = i := by
      by_contra h
      exact hl (sympE_ne h)
    rw [this]
  · right; left
    have hlj : (⟨k - 1, by omega⟩ : Fin k) = j := by
      by_contra h
      have hli : (⟨k - 1, by omega⟩ : Fin k) ≠ i := fun h' => by
        rw [Fin.ext_iff] at h'; simp only at h'; have := j.isLt; omega
      exact hl (sympTwo_add_apply_of_ne hli h)
    have hli : (⟨k - 2, by omega⟩ : Fin k) = i := by
      rw [Fin.ext_iff] at hlj ⊢; simp only at hlj ⊢; omega
    rw [hli, hlj]
  · right; right
    have h1 : (⟨k - 1, by omega⟩ : Fin k) = i := Fin.ext (by simp only; omega)
    have h2 : (⟨0, by omega⟩ : Fin k) = j := Fin.ext (by simp only; omega)
    rw [h1, h2]

/-- An automorphism fixing `e_i` for `i < t` fixes every vector supported on `{i < t}`. -/
theorem sympTwo_fix_of_supp {σ : (Fin k → ZMod 2) ≃+ (Fin k → ZMod 2)} {t : ℕ}
    (hσ : ∀ i : Fin k, (i : ℕ) < t → σ (sympE 2 i) = sympE 2 i) {z : Fin k → ZMod 2}
    (hz : ∀ i : Fin k, t ≤ (i : ℕ) → z i = 0) : σ z = z := by
  have hw : z = ∑ i, (z i).val • sympE 2 i := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · rw [Pi.smul_apply, sympE_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro b _ hb
      rw [Pi.smul_apply, sympE_ne (Ne.symm hb), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ l) h
  rw [hw, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < t
  · rw [map_nsmul, hσ i hi]
  · rw [hz i (by omega), ZMod.val_zero, zero_smul, map_zero]

/-- An automorphism fixing `e_i` for `i < t` maps vectors not supported on `{i < t}` to vectors
not supported on `{i < t}`. -/
theorem sympTwo_not_supp {σ : (Fin k → ZMod 2) ≃+ (Fin k → ZMod 2)} {t : ℕ}
    (hσ : ∀ i : Fin k, (i : ℕ) < t → σ (sympE 2 i) = sympE 2 i) {z : Fin k → ZMod 2}
    (hz : ∃ i : Fin k, t ≤ (i : ℕ) ∧ z i ≠ 0) : ∃ i : Fin k, t ≤ (i : ℕ) ∧ σ z i ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : σ (σ z) = σ z := sympTwo_fix_of_supp hσ h
  have h2 : σ z = z := σ.injective h1
  obtain ⟨i, hi, hzi⟩ := hz
  exact hzi (h2 ▸ h i hi)

/-- `e_i ∈ Ω₃` for `i ≥ 2`. -/
theorem sympOmega3_e {i : Fin k} (hi : 2 ≤ (i : ℕ)) : sympOmega3 k (sympE 2 i) :=
  Or.inl ⟨i, hi, rfl⟩

/-- `e_i + e_{i+1} ∈ Ω₃` for `i ≥ 1`. -/
theorem sympOmega3_e_add {i j : Fin k} (hi : 1 ≤ (i : ℕ)) (hj : (j : ℕ) = i + 1) :
    sympOmega3 k (sympE 2 i + sympE 2 j) :=
  Or.inr (Or.inl ⟨i, j, hi, hj, rfl⟩)

/-- **Regularity** ([HP16, Theorem 5.6(3)], `k ≥ 4`): an automorphism of `𝔽₂^k` fixing `e₀`,
`e₁` and mapping `Ω₃` into itself is the identity. -/
theorem eq_refl_of_preserves_omega3 (hk : 4 ≤ k) {σ : (Fin k → ZMod 2) ≃+ (Fin k → ZMod 2)}
    (h0 : σ (sympE 2 ⟨0, by omega⟩) = sympE 2 ⟨0, by omega⟩)
    (h1 : σ (sympE 2 ⟨1, by omega⟩) = sympE 2 ⟨1, by omega⟩)
    (hΩ : ∀ w, sympOmega3 k w → sympOmega3 k (σ w)) : ∀ w, σ w = w := by
  -- the induction: `σ e_i = e_i` for `i < t`, `2 ≤ t ≤ k - 1`
  have hstep : ∀ t : ℕ, ∀ (_ : 2 ≤ t) (_ : t + 2 ≤ k),
      (∀ i : Fin k, (i : ℕ) < t → σ (sympE 2 i) = sympE 2 i) →
      σ (sympE 2 ⟨t, by omega⟩) = sympE 2 ⟨t, by omega⟩ := by
    intro t ht htk hP
    set tm : Fin k := ⟨t - 1, by omega⟩ with htm
    set tt : Fin k := ⟨t, by omega⟩ with htt
    set t1 : Fin k := ⟨t + 1, by omega⟩ with ht1
    have hmt : tm ≠ tt := fun h => by rw [Fin.ext_iff] at h; simp [htm, htt] at h; omega
    have htt1 : tt ≠ t1 := fun h => by rw [Fin.ext_iff] at h; simp [htt, ht1] at h
    have hm1 : tm ≠ t1 := fun h => by rw [Fin.ext_iff] at h; simp [htm, ht1] at h
    have hσm : σ (sympE 2 tm) = sympE 2 tm := hP tm (by simp [htm]; omega)
    set u := σ (sympE 2 tt) with hu
    have huΩ : sympOmega3 k u := hΩ _ (sympOmega3_e (by simp [htt]; omega))
    have hvΩ : sympOmega3 k (sympE 2 tm + u) := by
      have := hΩ _ (sympOmega3_e_add (i := tm) (j := tt) (by simp [htm]; omega)
        (by simp [htm, htt]; omega))
      rwa [map_add, hσm] at this
    have hu_ns : ∃ i : Fin k, t ≤ (i : ℕ) ∧ u i ≠ 0 :=
      sympTwo_not_supp hP ⟨tt, by simp [htt], by rw [sympE_same]; exact one_ne_zero⟩
    have hv_ns : ∃ i : Fin k, t ≤ (i : ℕ) ∧ (sympE 2 tm + u) i ≠ 0 := by
      have := sympTwo_not_supp hP (z := sympE 2 tm + sympE 2 tt)
        ⟨tt, by simp [htt], by rw [sympTwo_add_apply_right hmt]; exact one_ne_zero⟩
      rwa [map_add, hσm] at this
    rcases sympTwo_zmod2 (u tm) with h | h
    · have hv1 : (sympE 2 tm + u) tm ≠ 0 := by
        rw [Pi.add_apply, sympE_same, h, add_zero]
        exact one_ne_zero
      have := sympOmega3_eq_of_coord ht htk hvΩ hv1 hv_ns
      exact add_left_cancel this
    · exfalso
      have hu1 : u = sympE 2 tm + sympE 2 tt :=
        sympOmega3_eq_of_coord ht htk huΩ (by rw [h]; exact one_ne_zero) hu_ns
      set a := σ (sympE 2 t1) with ha
      have haΩ : sympOmega3 k a := hΩ _ (sympOmega3_e (by simp [ht1]; omega))
      have hbΩ : sympOmega3 k (u + a) := by
        have := hΩ _ (sympOmega3_e_add (i := tt) (j := t1) (by simp [htt]; omega)
          (by simp [htt, ht1]))
        rwa [map_add] at this
      have ha_ns : ∃ i : Fin k, t ≤ (i : ℕ) ∧ a i ≠ 0 :=
        sympTwo_not_supp hP ⟨t1, by simp [ht1], by rw [sympE_same]; exact one_ne_zero⟩
      have hb_ns : ∃ i : Fin k, t ≤ (i : ℕ) ∧ (u + a) i ≠ 0 := by
        have := sympTwo_not_supp hP (z := sympE 2 tt + sympE 2 t1)
          ⟨tt, by simp [htt], by rw [sympTwo_add_apply_left htt1]; exact one_ne_zero⟩
        rwa [map_add] at this
      have ha0 : a tm = 0 := by
        by_contra hne
        have := sympOmega3_eq_of_coord ht htk haΩ hne ha_ns
        have h' : sympE 2 t1 = sympE 2 tt := σ.injective (this.trans hu1.symm)
        have := congrFun h' t1
        rw [sympE_same, sympE_ne (Ne.symm htt1)] at this
        exact one_ne_zero this
      have hb0 : (u + a) tm = 0 := by
        by_contra hne
        have := sympOmega3_eq_of_coord ht htk hbΩ hne hb_ns
        have h' : σ (sympE 2 tt + sympE 2 t1) = σ (sympE 2 tt) := by
          rw [map_add]
          exact this.trans hu1.symm
        have h'' := congrFun (σ.injective h') t1
        rw [sympTwo_add_apply_right htt1, sympE_ne (Ne.symm htt1)] at h''
        exact one_ne_zero h''
      rw [Pi.add_apply, h, ha0, add_zero] at hb0
      exact one_ne_zero hb0
  have hP : ∀ n : ℕ, n + 3 ≤ k → ∀ i : Fin k, (i : ℕ) < n + 2 → σ (sympE 2 i) = sympE 2 i := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · have : i = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
        rw [this, h0]
      · have : i = ⟨1, by omega⟩ := Fin.ext hi
        rw [this, h1]
    | succ n ih =>
      intro hn i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih (by omega) i hi
      · have := hstep (n + 2) (by omega) (by omega) (ih (by omega))
        have hi' : i = ⟨n + 2, by omega⟩ := Fin.ext hi
        rw [hi']
        exact this
  have hPk : ∀ i : Fin k, (i : ℕ) < k - 1 → σ (sympE 2 i) = sympE 2 i := by
    intro i hi
    exact hP (k - 3) (by omega) i (by omega)
  -- the last basis vector
  set l1 : Fin k := ⟨k - 1, by omega⟩ with hl1
  set l2 : Fin k := ⟨k - 2, by omega⟩ with hl2
  set l0 : Fin k := ⟨0, by omega⟩ with hl0
  have h01 : l0 ≠ l1 := fun h => by rw [Fin.ext_iff] at h; simp [hl0, hl1] at h; omega
  have h02 : l0 ≠ l2 := fun h => by rw [Fin.ext_iff] at h; simp [hl0, hl2] at h; omega
  have h21 : l2 ≠ l1 := fun h => by rw [Fin.ext_iff] at h; simp [hl2, hl1] at h; omega
  have hlast : σ (sympE 2 l1) = sympE 2 l1 := by
    set u := σ (sympE 2 l1) with hu
    have huΩ : sympOmega3 k u := hΩ _ (sympOmega3_e (by simp [hl1]; omega))
    obtain ⟨i, hi, hui⟩ := sympTwo_not_supp hPk (z := sympE 2 l1)
      ⟨l1, by simp [hl1], by rw [sympE_same]; exact one_ne_zero⟩
    have hil : i = l1 := Fin.ext (by simp [hl1]; have := i.isLt; omega)
    rw [hil] at hui
    have hσ2 : σ (sympE 2 l2) = sympE 2 l2 := hPk l2 (by simp [hl2]; omega)
    rcases sympOmega3_last hk huΩ hui with h | h | h
    · exact h
    · exfalso
      have hΩ' := hΩ _ (Or.inr (Or.inr ⟨l1, l0, by simp [hl1]; omega, rfl, rfl⟩))
      rw [map_add, ← hu, h, h0] at hΩ'
      refine sympOmega3_not_three hΩ' h02 h01 h21 ?_ ?_ ?_
      · rw [Pi.add_apply, sympTwo_add_apply_of_ne h02 h01, sympE_same, zero_add]
        exact one_ne_zero
      · rw [Pi.add_apply, sympTwo_add_apply_left h21, sympE_ne (Ne.symm h02), add_zero]
        exact one_ne_zero
      · rw [Pi.add_apply, sympTwo_add_apply_right h21, sympE_ne (Ne.symm h01), add_zero]
        exact one_ne_zero
    · exfalso
      have hΩ' := hΩ _ (sympOmega3_e_add (i := l2) (j := l1) (by simp [hl2]; omega)
        (by simp [hl2, hl1]; omega))
      rw [map_add, ← hu, h, hσ2] at hΩ'
      refine sympOmega3_not_three hΩ' h02 h01 h21 ?_ ?_ ?_
      · rw [Pi.add_apply, sympE_ne h02, zero_add, sympTwo_add_apply_right (Ne.symm h01)]
        exact one_ne_zero
      · rw [Pi.add_apply, sympE_same, sympTwo_add_apply_of_ne h21 (Ne.symm h02), add_zero]
        exact one_ne_zero
      · rw [Pi.add_apply, sympE_ne (Ne.symm h21), zero_add,
          sympTwo_add_apply_left (Ne.symm h01)]
        exact one_ne_zero
  refine symp_eq_refl_of_basis fun i => ?_
  by_cases hi : (i : ℕ) < k - 1
  · exact hPk i hi
  · have : i = l1 := Fin.ext (by simp [hl1]; have := i.isLt; omega)
    rw [this]
    exact hlast

/-- `|Ω₃| ≤ 2k - 3`. -/
theorem card_sympOmega3_le (hk : 3 ≤ k) :
    (Finset.univ.filter (sympOmega3 k)).card ≤ 2 * k - 3 := by
  classical
  let f₁ : Fin (k - 2) → Fin k → ZMod 2 := fun i => sympE 2 ⟨i + 2, by omega⟩
  let f₂ : Fin (k - 2) → Fin k → ZMod 2 := fun i =>
    sympE 2 ⟨i + 1, by omega⟩ + sympE 2 ⟨i + 2, by omega⟩
  let w₃ : Fin k → ZMod 2 := sympE 2 ⟨k - 1, by omega⟩ + sympE 2 ⟨0, by omega⟩
  have hsub : Finset.univ.filter (sympOmega3 k) ⊆
      ((Finset.univ.image f₁) ∪ Finset.univ.image f₂) ∪ {w₃} := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, rfl⟩ |
        ⟨i, j, hi, hj, rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, ?_⟩))
      simp only [f₁]
      congr 1
      exact Fin.ext (by simp only; omega)
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, ?_⟩))
      simp only [f₂]
      congr 2
      · exact Fin.ext (by simp only; omega)
      · exact Fin.ext (by simp only; omega)
    · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
      simp only [w₃]
      congr 2
      · exact Fin.ext (by simp only; omega)
      · exact Fin.ext (by simp only; omega)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h12 := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have h1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have h2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  rw [Finset.card_singleton]
  omega

/-- `4 (2k - 3) < 2^k` for `k ≥ 5`. -/
theorem sympTwo_four_mul_lt (hk : 5 ≤ k) : 4 * (2 * k - 3) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

end PartitionTwo

end ShortestVectorLIP.HM16
