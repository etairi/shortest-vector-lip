import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Restrict

/-!
# [HP16, Theorem 5.12]: the monomial model `monoN F 𝔽₂^k`, `k ≥ 3` (M5, WS5)

Given a base `(x₀, y₀)` of the normalizer of the four-dimensional model `monoN F 𝔽₂²` with
`y₀` vanishing exactly at `0` (`MonoBaseFour F`; [HP16, Theorems 5.8, 5.9]), the normalizer of
`monoN F 𝔽₂^k` (`k ≥ 3`, characteristic `≠ 2`) has the base `x = twoLift y₀`,
`y = twoLift x₀ + v` (`monoBaseTwo_of_four`). Here `twoLift` places a vector on
`V' = span{e_w : w ∈ ⟨e₀, e₁⟩}` and `v = twoV F k` vanishes on `⟨e₀, e₁⟩`:

* `k = 3`: `v = 0` at `e₂`, `1` elsewhere off `⟨e₀, e₁⟩`;
* `k = 4`: `v = 0` at `e₂`, `2` at `e₃`, `1` elsewhere (HP16's `|W| = 16` case);
* `k ≥ 5`: `v = 0` on the set `Ω₃` of [HP16, Theorem 5.6(3)], `1` elsewhere.

The proof follows HP16: by [HP16, Lemma 5.11] (`Restrict.lean`) an element `g` fixing `x` and
`y` preserves `V'` and `V''`, so its restriction to `V'` normalizes the four-dimensional model
and fixes `x₀, y₀`, hence is trivial; so `g` fixes `e₀`, is monomial with data `(σ, δ)`
([HP16, Theorem 5.5]) trivial on `⟨e₀, e₁⟩`, and `g v = v` forces `σ = 1`, `δ = 1`
(`twoV_fix`: the zero set of `v` is preserved, regularity of the partition, the ¾-lemma).

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

/-- **A base of the four-dimensional model** ([HP16, Theorems 5.8, 5.9]) whose second vector
`y₀` vanishes exactly at `0` (three nonzero entries), as needed by [HP16, Theorem 5.12]. -/
def MonoBaseFour (F : Type*) [Field F] : Prop :=
  ∃ x₀ y₀ : (Fin 2 → ZMod 2) → F,
    (∀ g : ((Fin 2 → ZMod 2) → F) ≃ₗ[F] ((Fin 2 → ZMod 2) → F),
      (∀ h ∈ monoN F (Fin 2 → ZMod 2), g * h * g⁻¹ ∈ monoN F (Fin 2 → ZMod 2)) →
        g x₀ = x₀ → g y₀ = y₀ → g = 1) ∧ ∀ u, y₀ u = 0 ↔ u = 0

theorem MonoBaseFour.monoBaseTwo {F : Type*} [Field F] (h : MonoBaseFour F) :
    MonoBaseTwo F (Fin 2 → ZMod 2) := by
  obtain ⟨x₀, y₀, h, -⟩ := h
  exact ⟨x₀, y₀, h⟩

section Markers

variable {k : ℕ}

/-- The zero markers of `v` off `⟨e₀, e₁⟩`: `{e₂}` for `k ≤ 4`, `Ω₃` for `k ≥ 5`. -/
def twoZ0 (k : ℕ) (w : Fin k → ZMod 2) : Prop :=
  (k ≤ 4 ∧ ∃ i : Fin k, (i : ℕ) = 2 ∧ w = sympE 2 i) ∨ (5 ≤ k ∧ sympOmega3 k w)

/-- The marker `2` of `v`: `e₃` for `k = 4`. -/
def twoZ2 (k : ℕ) (w : Fin k → ZMod 2) : Prop :=
  k = 4 ∧ ∃ i : Fin k, (i : ℕ) = 3 ∧ w = sympE 2 i

instance (k : ℕ) : DecidablePred (twoZ0 k) := fun _ => by
  unfold twoZ0
  infer_instance

instance (k : ℕ) : DecidablePred (twoZ2 k) := fun _ => by
  unfold twoZ2
  infer_instance

/-- **The vector `v` of [HP16, Theorem 5.12]**: `0` on `⟨e₀, e₁⟩` and on the zero markers, `2`
on the marker `e₃` (`k = 4`), `1` elsewhere. -/
def twoV (F : Type*) [Field F] (k : ℕ) (w : Fin k → ZMod 2) : F :=
  if twoInR w ∨ twoZ0 k w then 0 else if twoZ2 k w then 2 else 1

theorem sympE_not_twoInR {i : Fin k} (hi : 2 ≤ (i : ℕ)) : ¬ twoInR (sympE 2 i) := fun h => by
  have := h i hi
  rw [sympE_same] at this
  exact one_ne_zero this

theorem twoZ0_not_inR (hk : 3 ≤ k) {w : Fin k → ZMod 2} (hw : twoZ0 k w) : ¬ twoInR w := by
  rcases hw with ⟨-, i, hi, rfl⟩ | ⟨-, hw⟩
  · exact sympE_not_twoInR (by omega)
  · obtain ⟨i, hi, hwi⟩ := sympOmega3_exists_coord hk hw
    exact fun h => hwi (h i hi)

theorem twoZ2_not {w : Fin k → ZMod 2} (hw : twoZ2 k w) :
    ¬ (twoInR w ∨ twoZ0 k w) := by
  obtain ⟨hk4, i, hi, rfl⟩ := hw
  rintro (h | h)
  · exact sympE_not_twoInR (by omega) h
  · rcases h with ⟨-, j, hj, hij⟩ | ⟨h5, -⟩
    · have := congrFun hij i
      rw [sympE_same, sympE_ne (fun h' => by rw [h'] at hi; omega)] at this
      exact one_ne_zero this
    · omega

variable {F : Type*} [Field F]

theorem twoV_zero {w : Fin k → ZMod 2} (hw : twoInR w ∨ twoZ0 k w) : twoV F k w = 0 := by
  rw [twoV, ite_eq_left hw]

theorem twoV_two {w : Fin k → ZMod 2} (hw : ¬ (twoInR w ∨ twoZ0 k w)) (h2 : twoZ2 k w) :
    twoV F k w = 2 := by
  rw [twoV, ite_eq_right hw, ite_eq_left h2]

theorem twoV_one {w : Fin k → ZMod 2} (hw : ¬ (twoInR w ∨ twoZ0 k w)) (h2 : ¬ twoZ2 k w) :
    twoV F k w = 1 := by
  rw [twoV, ite_eq_right hw, ite_eq_right h2]

/-- **[HP16, Theorem 5.12], the final step**: if `σ ∈ Aut(W)` and `δ` (with `[δ, S] ⊆ D`) are
trivial on `⟨e₀, e₁⟩` and `v(σ w) = δ(w) v(w)`, then `σ = 1` and `δ = 1`. -/
theorem twoV_fix (h2 : (2 : F) ≠ 0) (hk : 3 ≤ k) (σ : (Fin k → ZMod 2) ≃+ (Fin k → ZMod 2))
    (δ : (Fin k → ZMod 2) → F) (hd : MonoFixData δ)
    (hR : ∀ w, twoInR w → σ w = w ∧ δ w = 1) (hv : ∀ w, twoV F k (σ w) = δ w * twoV F k w) :
    (∀ w, σ w = w) ∧ ∀ w, δ w = 1 := by
  classical
  have h21 : (2 : F) ≠ 1 := fun h => one_ne_zero (by linear_combination h)
  have hRσ : ∀ w, twoInR (σ w) → twoInR w := by
    intro w hw
    have := (hR _ hw).1
    rwa [σ.injective this] at hw
  -- (a) `σ` preserves the zero markers
  have hZ0 : ∀ w, twoZ0 k w → twoZ0 k (σ w) := by
    intro w hw
    have e := hv w
    rw [twoV_zero (Or.inr hw), mul_zero] at e
    by_contra h
    have hn : ¬ (twoInR (σ w) ∨ twoZ0 k (σ w)) := by
      rintro (h' | h')
      · exact twoZ0_not_inR hk hw (hRσ w h')
      · exact h h'
    by_cases h2' : twoZ2 k (σ w)
    · rw [twoV_two hn h2'] at e
      exact h2 e
    · rw [twoV_one hn h2'] at e
      exact one_ne_zero e
  -- (b) the entries `δ(w) ≠ 1`
  have hbad : ∀ w, δ w ≠ 1 → twoZ0 k w ∨ twoZ2 k w ∨ twoZ2 k (σ w) := by
    intro w hw
    by_contra h
    push Not at h
    obtain ⟨h0, h2w, h2σ⟩ := h
    have hRw : ¬ twoInR w := fun h' => hw (hR w h').2
    have hn : ¬ (twoInR w ∨ twoZ0 k w) := by
      rintro (h' | h')
      · exact hRw h'
      · exact h0 h'
    have e := hv w
    rw [twoV_one hn h2w, mul_one] at e
    by_cases hσn : twoInR (σ w) ∨ twoZ0 k (σ w)
    · rw [twoV_zero hσn] at e
      exact hd.1 w e.symm
    · rw [twoV_one hσn h2σ] at e
      exact hw e.symm
  -- (c) with `δ = 1`, `σ` preserves the marker `2`
  have hZ2 : (∀ w, δ w = 1) → ∀ w, twoZ2 k w → twoZ2 k (σ w) := by
    intro hδ w hw
    have e := hv w
    rw [hδ, one_mul, twoV_two (twoZ2_not hw) hw] at e
    by_contra h
    by_cases hσn : twoInR (σ w) ∨ twoZ0 k (σ w)
    · rw [twoV_zero hσn] at e
      exact h2 e.symm
    · rw [twoV_one hσn h] at e
      exact h21 e.symm
  have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := symp_card_pi
  have hbasis01 : ∀ i : Fin k, (i : ℕ) < 2 → σ (sympE 2 i) = sympE 2 i := by
    intro i hi
    refine (hR _ fun j hj => ?_).1
    exact sympE_ne (fun h => by rw [h] at hj; omega)
  -- the marker `e₂` (for `k ≤ 4`)
  have he2 : k ≤ 4 → ∀ i : Fin k, (i : ℕ) = 2 → σ (sympE 2 i) = sympE 2 i := by
    intro hk4 i hi
    rcases hZ0 _ (Or.inl ⟨hk4, i, hi, rfl⟩) with ⟨-, j, hj, hij⟩ | ⟨h5, -⟩
    · rw [hij, show j = i from Fin.ext (by omega)]
    · omega
  rcases Nat.lt_or_ge k 5 with hk5 | hk5
  · rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · -- `k = 3`
      have hδ : ∀ w, δ w = 1 := by
        refine symp_delta_eq_one_of_bad hd {sympE 2 ⟨2, by omega⟩} (fun w hw => ?_) ?_
        · rcases hbad w hw with (⟨-, i, hi, rfl⟩ | ⟨h5, -⟩) | ⟨h4, -⟩ | ⟨h4, -⟩
          · rw [Finset.mem_singleton, show i = ⟨2, by omega⟩ from Fin.ext hi]
          · omega
          · omega
          · omega
        · rw [Finset.card_singleton, hcard, show k = 3 by omega]
          norm_num
      refine ⟨symp_eq_refl_of_basis fun i => ?_, hδ⟩
      by_cases hi : (i : ℕ) < 2
      · exact hbasis01 i hi
      · exact he2 (by omega) i (by have := i.isLt; omega)
    · -- `k = 4`
      have hk4' : k = 4 := by omega
      set e3 : Fin k := ⟨3, by omega⟩ with he3
      have hδ : ∀ w, δ w = 1 := by
        refine symp_delta_eq_one_of_bad hd
          {sympE 2 ⟨2, by omega⟩, sympE 2 e3, σ.symm (sympE 2 e3)} (fun w hw => ?_) ?_
        · rcases hbad w hw with (⟨-, i, hi, rfl⟩ | ⟨h5, -⟩) | ⟨-, i, hi, h⟩ | ⟨-, i, hi, h⟩
          · rw [show i = ⟨2, by omega⟩ from Fin.ext hi]
            exact Finset.mem_insert_self _ _
          · omega
          · rw [h, show i = e3 from Fin.ext (by rw [hi])]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have : w = σ.symm (sympE 2 e3) := by
              rw [show i = e3 from Fin.ext (by rw [hi])] at h
              rw [← h, AddEquiv.symm_apply_apply]
            rw [this]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _))
        · refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Finset.card_le_three)) ?_
          rw [hcard, hk4']
          norm_num
      have h3 : σ (sympE 2 e3) = sympE 2 e3 := by
        obtain ⟨-, j, hj, hij⟩ := hZ2 hδ _ ⟨hk4', e3, rfl, rfl⟩
        rw [hij, show j = e3 from Fin.ext (by rw [hj])]
      refine ⟨symp_eq_refl_of_basis fun i => ?_, hδ⟩
      by_cases hi : (i : ℕ) < 2
      · exact hbasis01 i hi
      · by_cases hi2 : (i : ℕ) = 2
        · exact he2 (by omega) i hi2
        · rw [show i = e3 from Fin.ext (by have := i.isLt; simp only [he3]; omega)]
          exact h3
  · -- `k ≥ 5`
    have hΩ : ∀ w, sympOmega3 k w → sympOmega3 k (σ w) := by
      intro w hw
      rcases hZ0 w (Or.inr ⟨hk5, hw⟩) with ⟨h4, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    have hσ := eq_refl_of_preserves_omega3 (by omega) (hbasis01 _ (by simp))
      (hbasis01 _ (by simp)) hΩ
    refine ⟨hσ, symp_delta_eq_one_of_bad hd (Finset.univ.filter (sympOmega3 k))
      (fun w hw => ?_) ?_⟩
    · rcases hbad w hw with (⟨h4, -⟩ | ⟨-, h⟩) | ⟨h4, -⟩ | ⟨h4, -⟩
      · omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · omega
      · omega
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 (card_sympOmega3_le (by omega))) ?_
      rw [hcard]
      exact sympTwo_four_mul_lt hk5

end Markers

section Main

variable {F : Type*} [Field F]

/-- **[HP16, Theorem 5.12]**: from a base `(x₀, y₀)` of the four-dimensional model with `y₀`
vanishing exactly at `0`, the normalizer of `monoN F 𝔽₂^k` (`k ≥ 3`, characteristic `≠ 2`)
has the base `x = twoLift y₀`, `y = twoLift x₀ + twoV F k`. -/
theorem monoBaseTwo_of_four [Fintype F] (hc : ringChar F ≠ 2) (hF : MonoBaseFour F) {k : ℕ}
    (hk : 3 ≤ k) : MonoBaseTwo F (Fin k → ZMod 2) := by
  classical
  obtain ⟨x₀, y₀, hbase, hy₀⟩ := hF
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hc
  have hk2 : 2 ≤ k := by omega
  refine ⟨twoLift F hk2 y₀, twoLift F hk2 x₀ + twoV F k, fun g hg hgx hgy => ?_⟩
  have hsupp : ∀ f, TwoSupp f → TwoSupp (g f) := fun f hf =>
    twoPres_supp hk2 hy₀ hg hgx h2 hf
  have hsupp' : ∀ f, TwoSupp f → TwoSupp (g.symm f) := fun f hf =>
    twoPres_supp hk2 hy₀ (twoInv_normalizes hg) (twoInv_fix hk2 hgx) h2 hf
  have hvR : ∀ w, twoInR w → twoV F k w = 0 := fun w hw => twoV_zero (Or.inl hw)
  have hoff := twoPres_off hk2 hy₀ hg hgx h2 hvR
  have hg'N := twoRestr_normalizes hk2 hg hsupp hsupp'
  have hg'y : twoRestr hk2 g hsupp hsupp' y₀ = y₀ := by
    rw [twoRestr_apply, hgx, twoRes_twoLift]
  have hg'x : twoRestr hk2 g hsupp hsupp' x₀ = x₀ := by
    have e := congrArg (twoRes F k) hgy
    simp only [map_add] at e
    rw [twoRes_twoLift, twoRes_eq_zero hvR, twoRes_eq_zero hoff, add_zero, add_zero] at e
    exact e
  have hg'1 := hbase _ hg'N hg'x hg'y
  have hfixV : ∀ f, g (twoLift F hk2 f) = twoLift F hk2 f := by
    intro f
    rw [← twoLift_twoRes hk2 (hsupp _ (twoSupp_twoLift hk2 f))]
    congr 1
    have := congrArg (fun h => h f) hg'1
    exact this
  have hsingle : ∀ w, twoInR w → g (Pi.single w 1) = Pi.single w 1 := by
    intro w hw
    have := hfixV (Pi.single (twoProj hk2 w) 1)
    rwa [twoLift_single, twoIncl_twoProj hk2 hw] at this
  have hchar := ringChar.charP F
  have hζ : IsPrimitiveRoot (-1 : F) 2 := IsPrimitiveRoot.neg_one (ringChar F) hc
  have hsep : ∀ w : Fin k → ZMod 2, w ≠ 0 → ∃ χ : AddChar (Fin k → ZMod 2) F, χ w ≠ 1 :=
    fun w hw => exists_addChar_ne_one_pi hζ hw
  obtain ⟨σ, δ, hm⟩ := exists_isMonoFix hsep hg (hsingle 0 twoInR_zero)
  have hR : ∀ w, twoInR w → σ w = w ∧ δ w = 1 := by
    intro w hw
    have e := hm.apply (Pi.single w 1) w
    rw [hsingle w hw, Pi.single_eq_same, mul_one] at e
    by_cases hσw : σ w = w
    · rw [hσw, Pi.single_eq_same] at e
      exact ⟨hσw, e.symm⟩
    · rw [Pi.single_eq_of_ne hσw] at e
      exact absurd e.symm (hm.ne_zero w)
  have hgv : g (twoV F k) = twoV F k := by
    have := hgy
    rw [map_add, hfixV] at this
    exact add_left_cancel this
  obtain ⟨hσ, hδ⟩ := twoV_fix h2 hk σ δ ⟨hm.ne_zero, hm.zero, hm.char⟩ hR
    ((hm.fix_iff _).mp hgv)
  refine LinearEquiv.ext fun f => funext fun w => ?_
  have := hm.apply f w
  rw [hσ, hδ, one_mul] at this
  exact this

end Main

end ShortestVectorLIP.HM16
