import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Dim4
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.PartitionTwo

/-!
# [HP16, Lemma 5.11]: restriction to a four-dimensional block (M5, WS5)

Let `W = 𝔽₂^k` (`k ≥ 2`), `W₂ = 𝔽₂²`, and identify `W₂` with `⟨e₀, e₁⟩ ≤ W` (`twoIncl`,
`twoProj`). The subspace `V' = span{e_w : w ∈ ⟨e₀, e₁⟩}` of `W → F` is the image of the extension
by zero `twoLift : (W₂ → F) → (W → F)`; `twoRes` restricts back.

Let `z : W₂ → F` vanish exactly at `0` (three nonzero entries, as the vector `y₀` of
[HP16, Theorems 5.8, 5.9]) and put `x = twoLift z`. For `F` of characteristic `≠ 2`:

* `twoStab_diag`: an element of `monoN F W` fixing `x` is a diagonal map `diag(χ)` with `χ`
  trivial on `⟨e₀, e₁⟩` (HP16: `C_N(y₀) = C_N(V')` is diagonal);
* `twoPres_supp`, `twoPres_off`: a linear map `g` normalizing `monoN F W` and fixing `x`
  preserves `V'` and the span `V''` of the other basis vectors (HP16: `C_G(y₀)` fixes `V'`, `V''`);
* `twoRestr`, `twoRestr_normalizes`: the restriction of such a `g` to `V' ≅ W₂ → F` normalizes
  the four-dimensional model `monoN F W₂` (HP16: `g_{V'}` normalizes `N'`).

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

section Coords

variable {k : ℕ}

/-- `w ∈ ⟨e₀, e₁⟩`: all coordinates from `2` on vanish. -/
def twoInR (w : Fin k → ZMod 2) : Prop := ∀ i : Fin k, 2 ≤ (i : ℕ) → w i = 0

instance (k : ℕ) : DecidablePred (twoInR (k := k)) := fun _ => by
  unfold twoInR
  infer_instance

/-- The inclusion `𝔽₂² → 𝔽₂^k` onto `⟨e₀, e₁⟩`. -/
def twoIncl (k : ℕ) : (Fin 2 → ZMod 2) →+ (Fin k → ZMod 2) where
  toFun u i := if h : (i : ℕ) < 2 then u ⟨i, h⟩ else 0
  map_zero' := by
    funext i
    simp
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp

/-- The projection `𝔽₂^k → 𝔽₂²` onto the first two coordinates. -/
def twoProj (hk : 2 ≤ k) : (Fin k → ZMod 2) →+ (Fin 2 → ZMod 2) where
  toFun w j := w ⟨j, by omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem twoIncl_apply (u : Fin 2 → ZMod 2) (i : Fin k) :
    twoIncl k u i = if h : (i : ℕ) < 2 then u ⟨i, h⟩ else 0 :=
  rfl

theorem twoProj_apply (hk : 2 ≤ k) (w : Fin k → ZMod 2) (j : Fin 2) :
    twoProj hk w j = w ⟨j, by omega⟩ :=
  rfl

theorem twoProj_twoIncl (hk : 2 ≤ k) (u : Fin 2 → ZMod 2) : twoProj hk (twoIncl k u) = u := by
  funext j
  rw [twoProj_apply, twoIncl_apply, dite_eq_left j.isLt]

theorem twoInR_twoIncl (u : Fin 2 → ZMod 2) : twoInR (twoIncl k u) := by
  intro i hi
  rw [twoIncl_apply, dite_eq_right (show ¬ (i : ℕ) < 2 by omega)]

theorem twoIncl_twoProj (hk : 2 ≤ k) {w : Fin k → ZMod 2} (hw : twoInR w) :
    twoIncl k (twoProj hk w) = w := by
  funext i
  rw [twoIncl_apply]
  by_cases h : (i : ℕ) < 2
  · rw [dite_eq_left h, twoProj_apply]
  · rw [dite_eq_right h, hw i (by omega)]

theorem twoInR_sub {w w' : Fin k → ZMod 2} (hw : twoInR w) (hw' : twoInR w') :
    twoInR (w - w') := by
  intro i hi
  rw [Pi.sub_apply, hw i hi, hw' i hi, sub_zero]

theorem twoInR_zero : twoInR (0 : Fin k → ZMod 2) := fun _ _ => rfl

theorem twoIncl_eq_zero_iff {u : Fin 2 → ZMod 2} (hk : 2 ≤ k) : twoIncl k u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [← twoProj_twoIncl hk u, h, map_zero]
  · rintro rfl
    exact map_zero _

/-- Two independent vectors of `⟨e₀, e₁⟩`. -/
theorem twoIncl_e_ne_zero (hk : 2 ≤ k) (j : Fin 2) : twoIncl k (sympE 2 j) ≠ 0 := by
  rw [Ne, twoIncl_eq_zero_iff hk]
  intro h
  have := congrFun h j
  rw [sympE_same] at this
  exact one_ne_zero this

end Coords

section Lift

variable {k : ℕ} (F : Type*) [Field F]

/-- Extension by zero from `⟨e₀, e₁⟩`: `(twoLift f)(w) = f(π w)` if `w ∈ ⟨e₀, e₁⟩`, else `0`. -/
def twoLift (hk : 2 ≤ k) : ((Fin 2 → ZMod 2) → F) →ₗ[F] ((Fin k → ZMod 2) → F) where
  toFun f w := if twoInR w then f (twoProj hk w) else 0
  map_add' f f' := by
    funext w
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Restriction to `⟨e₀, e₁⟩`: `(twoRes f)(u) = f(ι u)`. -/
def twoRes (k : ℕ) : ((Fin k → ZMod 2) → F) →ₗ[F] ((Fin 2 → ZMod 2) → F) where
  toFun f u := f (twoIncl k u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {F}

/-- `f` is supported on `⟨e₀, e₁⟩`. -/
def TwoSupp (f : (Fin k → ZMod 2) → F) : Prop := ∀ w, ¬ twoInR w → f w = 0

theorem twoLift_apply (hk : 2 ≤ k) (f : (Fin 2 → ZMod 2) → F) (w : Fin k → ZMod 2) :
    twoLift F hk f w = if twoInR w then f (twoProj hk w) else 0 :=
  rfl

theorem twoRes_apply (f : (Fin k → ZMod 2) → F) (u : Fin 2 → ZMod 2) :
    twoRes F k f u = f (twoIncl k u) :=
  rfl

theorem twoLift_of_inR (hk : 2 ≤ k) (f : (Fin 2 → ZMod 2) → F) {w : Fin k → ZMod 2}
    (hw : twoInR w) : twoLift F hk f w = f (twoProj hk w) := by
  rw [twoLift_apply, ite_eq_left hw]

theorem twoLift_of_not_inR (hk : 2 ≤ k) (f : (Fin 2 → ZMod 2) → F) {w : Fin k → ZMod 2}
    (hw : ¬ twoInR w) : twoLift F hk f w = 0 := by
  rw [twoLift_apply, ite_eq_right hw]

theorem twoSupp_twoLift (hk : 2 ≤ k) (f : (Fin 2 → ZMod 2) → F) : TwoSupp (twoLift F hk f) :=
  fun _ hw => twoLift_of_not_inR hk f hw

theorem twoRes_twoLift (hk : 2 ≤ k) (f : (Fin 2 → ZMod 2) → F) :
    twoRes F k (twoLift F hk f) = f := by
  funext u
  rw [twoRes_apply, twoLift_of_inR hk f (twoInR_twoIncl u), twoProj_twoIncl]

theorem twoLift_twoRes (hk : 2 ≤ k) {f : (Fin k → ZMod 2) → F} (hf : TwoSupp f) :
    twoLift F hk (twoRes F k f) = f := by
  funext w
  by_cases hw : twoInR w
  · rw [twoLift_of_inR hk _ hw, twoRes_apply, twoIncl_twoProj hk hw]
  · rw [twoLift_of_not_inR hk _ hw, hf w hw]

theorem twoLift_single (hk : 2 ≤ k) (u : Fin 2 → ZMod 2) (c : F) :
    twoLift F hk (Pi.single u c) = Pi.single (twoIncl k u) c := by
  funext w
  by_cases hw : twoInR w
  · rw [twoLift_of_inR hk _ hw]
    by_cases hwu : w = twoIncl k u
    · subst hwu
      rw [twoProj_twoIncl, Pi.single_eq_same, Pi.single_eq_same]
    · have : twoProj hk w ≠ u := fun h => hwu (by rw [← h, twoIncl_twoProj hk hw])
      rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hwu]
  · have : w ≠ twoIncl k u := fun h => hw (h ▸ twoInR_twoIncl u)
    rw [twoLift_of_not_inR hk _ hw, Pi.single_eq_of_ne this]

theorem twoRes_eq_zero {f : (Fin k → ZMod 2) → F} (hf : ∀ w, twoInR w → f w = 0) :
    twoRes F k f = 0 := by
  funext u
  exact hf _ (twoInR_twoIncl u)

end Lift

section Stab

variable {k : ℕ} {F : Type*} [Field F]

/-- An element `a` of a field of characteristic `≠ 2` with `a = -a` is zero. -/
theorem two_eq_neg_self {a : F} (h2 : (2 : F) ≠ 0) (h : a = -a) : a = 0 := by
  have : (2 : F) * a = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

/-- **A separating character** trivial on `⟨e₀, e₁⟩`: for `w ∉ ⟨e₀, e₁⟩` some character trivial
on `⟨e₀, e₁⟩` takes the value `-1` at `w`. -/
theorem twoSep {w : Fin k → ZMod 2} (hw : ¬ twoInR w) :
    ∃ χ : AddChar (Fin k → ZMod 2) F, (∀ u, twoInR u → χ u = 1) ∧ χ w = -1 := by
  have hζ : (-1 : F) ^ 2 = 1 := by norm_num
  obtain ⟨i, hi, hwi⟩ : ∃ i : Fin k, 2 ≤ (i : ℕ) ∧ w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw h
  refine ⟨(AddChar.zmodChar 2 hζ).compAddMonoidHom (Pi.evalAddMonoidHom _ i), fun u hu => ?_,
    ?_⟩
  · rw [AddChar.compAddMonoidHom_apply, Pi.evalAddMonoidHom_apply, AddChar.zmodChar_apply,
      hu i hi, ZMod.val_zero, pow_zero]
  · rw [AddChar.compAddMonoidHom_apply, Pi.evalAddMonoidHom_apply, AddChar.zmodChar_apply]
    rcases sympTwo_zmod2 (w i) with h | h
    · exact absurd h hwi
    · rw [h, ZMod.val_one, pow_one]

variable (hk : 2 ≤ k) {z : (Fin 2 → ZMod 2) → F}

/-- **[HP16, Lemma 5.11], `C_N(y₀)`**: an element of `monoN F W` fixing `x = twoLift z`, where
`z` vanishes exactly at `0`, is `diag(χ)` with `χ` trivial on `⟨e₀, e₁⟩`. -/
theorem twoStab_diag (hz : ∀ u, z u = 0 ↔ u = 0) {h : ((Fin k → ZMod 2) → F) ≃ₗ[F]
    ((Fin k → ZMod 2) → F)} (hh : h ∈ monoN F (Fin k → ZMod 2))
    (hx : h (twoLift F hk z) = twoLift F hk z) :
    ∃ χ : AddChar (Fin k → ZMod 2) F, (∀ w, twoInR w → χ w = 1) ∧ ∀ f w, h f w = χ w * f w := by
  obtain ⟨c, hc, χ, a, hf⟩ := hh
  set x := twoLift F hk z with hxdef
  have hxw : ∀ w, x w ≠ 0 ↔ twoInR w ∧ w ≠ 0 := by
    intro w
    by_cases hw : twoInR w
    · rw [hxdef, twoLift_of_inR hk z hw, Ne, hz, ← twoIncl_eq_zero_iff hk,
        twoIncl_twoProj hk hw]
      exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
    · rw [hxdef, twoLift_of_not_inR hk z hw]
      exact ⟨fun h => absurd rfl h, fun h => absurd h.1 hw⟩
  have key : ∀ w, c * χ w * x (w - a) = x w := fun w => by
    rw [← hf x w, hx]
  have ha : a = 0 := by
    by_contra ha
    by_cases hra : twoInR a
    · have := key a
      rw [sub_self] at this
      have h0 : x 0 = 0 := by
        by_contra h
        exact ((hxw 0).mp h).2 rfl
      rw [h0, mul_zero] at this
      exact (hxw a).mpr ⟨hra, ha⟩ this.symm
    · set w := twoIncl k (sympE 2 (0 : Fin 2)) with hw
      have hwR : twoInR w := twoInR_twoIncl _
      have hwa : ¬ twoInR (w - a) := fun h => hra (by
        have := twoInR_sub hwR h
        rwa [sub_sub_cancel] at this)
      have := key w
      have h0 : x (w - a) = 0 := by
        by_contra h
        exact hwa ((hxw _).mp h).1
      rw [h0, mul_zero] at this
      exact (hxw w).mpr ⟨hwR, twoIncl_e_ne_zero hk 0⟩ this.symm
  subst ha
  have hone : ∀ u : Fin 2 → ZMod 2, u ≠ 0 → c * χ (twoIncl k u) = 1 := by
    intro u hu
    have hne : x (twoIncl k u) ≠ 0 :=
      (hxw _).mpr ⟨twoInR_twoIncl u, fun h => hu ((twoIncl_eq_zero_iff hk).mp h)⟩
    have := key (twoIncl k u)
    rw [sub_zero] at this
    exact (mul_eq_right₀ hne).mp this
  set p := twoIncl k (sympE 2 (0 : Fin 2))
  set q := twoIncl k (sympE 2 (1 : Fin 2))
  have hp := hone (sympE 2 0) (by decide)
  have hq := hone (sympE 2 1) (by decide)
  have hpq := hone (sympE 2 0 + sympE 2 1) (by decide)
  rw [map_add, AddChar.map_add_eq_mul] at hpq
  have hc1 : c = 1 := by linear_combination (c * χ q) * hp + hq - c * hpq
  rw [hc1, one_mul] at hp hq
  refine ⟨χ, fun w hw => ?_, fun f w => by rw [hf, hc1, one_mul, sub_zero]⟩
  rw [← twoIncl_twoProj hk hw]
  rcases symp_fin2_zmod2 (twoProj hk w) with h | h | h | h <;> rw [h]
  · rw [map_zero, AddChar.map_zero_eq_one]
  · exact hp
  · exact hq
  · rw [map_add, AddChar.map_add_eq_mul, hp, hq, one_mul]

theorem twoInR_add {w w' : Fin k → ZMod 2} (hw : twoInR w) (hw' : twoInR w') :
    twoInR (w + w') := by
  intro i hi
  rw [Pi.add_apply, hw i hi, hw' i hi, add_zero]

/-- `diag(χ)` with `χ` trivial on `⟨e₀, e₁⟩` fixes every vector supported on `⟨e₀, e₁⟩`. -/
theorem twoDiag_fix {χ : AddChar (Fin k → ZMod 2) F} (hχ : ∀ w, twoInR w → χ w = 1)
    {f : (Fin k → ZMod 2) → F} (hf : TwoSupp f) : monoDiag χ f = f := by
  funext w
  rw [monoDiag_apply]
  by_cases hw : twoInR w
  · rw [hχ w hw, one_mul]
  · rw [hf w hw, mul_zero]

variable [Finite F] (hz : ∀ u, z u = 0 ↔ u = 0) {g : ((Fin k → ZMod 2) → F) ≃ₗ[F]
    ((Fin k → ZMod 2) → F)}
    (hg : ∀ h ∈ monoN F (Fin k → ZMod 2), g * h * g⁻¹ ∈ monoN F (Fin k → ZMod 2))
    (hx : g (twoLift F hk z) = twoLift F hk z)
include hz hg hx

/-- **[HP16, Lemma 5.11], `C_G(y₀)` preserves `V'` and `V''`**, on basis vectors: if exactly one
of `w, w'` lies in `⟨e₀, e₁⟩`, the `w`-entry of `g e_{w'}` is zero. -/
theorem twoPres_single (h2 : (2 : F) ≠ 0) {w w' : Fin k → ZMod 2}
    (hiff : twoInR w' ↔ ¬ twoInR w) : g (Pi.single w' 1) w = 0 := by
  have hxs : g.symm (twoLift F hk z) = twoLift F hk z := g.symm_apply_eq.mpr hx.symm
  by_cases hw' : twoInR w'
  · have hw := hiff.mp hw'
    obtain ⟨χ, hχ, hχw⟩ := twoSep (F := F) hw
    have hD : monoDiag χ (twoLift F hk z) = twoLift F hk z := twoDiag_fix hχ (twoSupp_twoLift hk z)
    have hmem := mono_inv_conj_mem hg (monoDiag_mem χ)
    have hfix : (g⁻¹ * monoDiag χ * g) (twoLift F hk z) = twoLift F hk z := by
      change g.symm (monoDiag χ (g (twoLift F hk z))) = _
      rw [hx, hD, hxs]
    obtain ⟨χ', hχ', hd⟩ := twoStab_diag hk hz hmem hfix
    have he : (g⁻¹ * monoDiag χ * g) (Pi.single w' 1) = Pi.single w' 1 := by
      funext u
      rw [hd]
      by_cases hu : u = w'
      · subst hu
        rw [hχ' _ hw', one_mul]
      · rw [Pi.single_eq_of_ne hu, mul_zero]
    have e2 : g ((g⁻¹ * monoDiag χ * g) (Pi.single w' 1)) = monoDiag χ (g (Pi.single w' 1)) :=
      g.apply_symm_apply _
    have e3 := congrFun (e2.symm.trans (congrArg g he)) w
    rw [monoDiag_apply, hχw] at e3
    exact two_eq_neg_self h2 (by linear_combination -e3)
  · have hw : twoInR w := by
      by_contra h
      exact hw' (hiff.mpr h)
    obtain ⟨χ, hχ, hχw'⟩ := twoSep (F := F) hw'
    have hD : monoDiag χ (twoLift F hk z) = twoLift F hk z := twoDiag_fix hχ (twoSupp_twoLift hk z)
    have hmem := hg _ (monoDiag_mem χ)
    have hfix : (g * monoDiag χ * g⁻¹) (twoLift F hk z) = twoLift F hk z := by
      change g (monoDiag χ (g.symm (twoLift F hk z))) = _
      rw [hxs, hD, hx]
    obtain ⟨χ', hχ', hd⟩ := twoStab_diag hk hz hmem hfix
    have e1 : (g * monoDiag χ * g⁻¹) (g (Pi.single w' 1)) = g (monoDiag χ (Pi.single w' 1)) := by
      change g (monoDiag χ (g.symm (g _))) = _
      rw [g.symm_apply_apply]
    have hDe : monoDiag χ (Pi.single w' (1 : F)) = -Pi.single w' 1 := by
      funext u
      rw [monoDiag_apply, Pi.neg_apply]
      by_cases hu : u = w'
      · subst hu
        rw [hχw', Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne hu, mul_zero, neg_zero]
    rw [hDe, map_neg] at e1
    have e3 := congrFun e1 w
    rw [hd, hχ' w hw, one_mul, Pi.neg_apply] at e3
    exact two_eq_neg_self h2 e3

/-- **[HP16, Lemma 5.11]**: `g` maps `V'` (vectors supported on `⟨e₀, e₁⟩`) into `V'`. -/
theorem twoPres_supp (h2 : (2 : F) ≠ 0) {f : (Fin k → ZMod 2) → F} (hf : TwoSupp f) :
    TwoSupp (g f) := by
  intro w hw
  have hexp : f = ∑ v, f v • Pi.single v (1 : F) := by
    funext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hv : twoInR v
  · rw [twoPres_single hk hz hg hx h2 ⟨fun _ => hw, fun _ => hv⟩, mul_zero]
  · rw [hf v hv, zero_mul]

/-- **[HP16, Lemma 5.11]**: `g` maps `V''` (vectors vanishing on `⟨e₀, e₁⟩`) into `V''`. -/
theorem twoPres_off (h2 : (2 : F) ≠ 0) {f : (Fin k → ZMod 2) → F}
    (hf : ∀ w, twoInR w → f w = 0) : ∀ w, twoInR w → g f w = 0 := by
  intro w hw
  have hexp : f = ∑ v, f v • Pi.single v (1 : F) := by
    funext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hv : twoInR v
  · rw [hf v hv, zero_mul]
  · rw [twoPres_single hk hz hg hx h2 ⟨fun h => absurd h hv, fun h => absurd hw h⟩, mul_zero]

omit hz hx in
theorem twoInv_normalizes :
    ∀ h ∈ monoN F (Fin k → ZMod 2), g⁻¹ * h * g⁻¹⁻¹ ∈ monoN F (Fin k → ZMod 2) := by
  intro h hh
  rw [inv_inv]
  exact mono_inv_conj_mem hg hh

omit [Finite F] hz hg in
theorem twoInv_fix : g⁻¹ (twoLift F hk z) = twoLift F hk z :=
  g.symm_apply_eq.mpr hx.symm

end Stab

section Restr

variable {k : ℕ} {F : Type*} [Field F] (hk : 2 ≤ k)

/-- **The restriction of `g` to `V' ≅ W₂ → F`** ([HP16, Lemma 5.11]): `g' = res ∘ g ∘ lift`, for
`g` and `g⁻¹` preserving `V'`. -/
def twoRestr (g : ((Fin k → ZMod 2) → F) ≃ₗ[F] ((Fin k → ZMod 2) → F))
    (hg : ∀ f, TwoSupp f → TwoSupp (g f)) (hg' : ∀ f, TwoSupp f → TwoSupp (g.symm f)) :
    ((Fin 2 → ZMod 2) → F) ≃ₗ[F] ((Fin 2 → ZMod 2) → F) :=
  LinearEquiv.ofLinearMap (twoRes F k ∘ₗ (g : _ →ₗ[F] _) ∘ₗ twoLift F hk)
    (twoRes F k ∘ₗ (g.symm : _ →ₗ[F] _) ∘ₗ twoLift F hk)
    (LinearMap.ext fun f => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [twoLift_twoRes hk (hg' _ (twoSupp_twoLift hk f)), LinearEquiv.apply_symm_apply,
        twoRes_twoLift])
    (LinearMap.ext fun f => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      rw [twoLift_twoRes hk (hg _ (twoSupp_twoLift hk f)), LinearEquiv.symm_apply_apply,
        twoRes_twoLift])

theorem twoRestr_apply (g : ((Fin k → ZMod 2) → F) ≃ₗ[F] ((Fin k → ZMod 2) → F))
    (hg : ∀ f, TwoSupp f → TwoSupp (g f)) (hg' : ∀ f, TwoSupp f → TwoSupp (g.symm f))
    (f : (Fin 2 → ZMod 2) → F) : twoRestr hk g hg hg' f = twoRes F k (g (twoLift F hk f)) :=
  rfl

/-- **[HP16, Lemma 5.11]**: if `g` normalizes `monoN F W` and `g`, `g⁻¹` preserve `V'`, the
restriction `g'` normalizes the four-dimensional model `monoN F W₂`. -/
theorem twoRestr_normalizes {g : ((Fin k → ZMod 2) → F) ≃ₗ[F] ((Fin k → ZMod 2) → F)}
    (hgN : ∀ h ∈ monoN F (Fin k → ZMod 2), g * h * g⁻¹ ∈ monoN F (Fin k → ZMod 2))
    (hg : ∀ f, TwoSupp f → TwoSupp (g f)) (hg' : ∀ f, TwoSupp f → TwoSupp (g.symm f)) :
    ∀ h₂ ∈ monoN F (Fin 2 → ZMod 2), twoRestr hk g hg hg' * h₂ * (twoRestr hk g hg hg')⁻¹ ∈
      monoN F (Fin 2 → ZMod 2) := by
  rintro h₂ ⟨c, hc, χ₂, a₂, hh₂⟩
  set χ := χ₂.compAddMonoidHom (twoProj hk) with hχ
  set h : ((Fin k → ZMod 2) → F) ≃ₗ[F] ((Fin k → ZMod 2) → F) :=
    LinearEquiv.smulOfNeZero F _ c hc * monoDiag χ * monoTrans (twoIncl k a₂) with hhdef
  have hhf : ∀ f w, h f w = c * χ w * f (w - twoIncl k a₂) := by
    intro f w
    change c * (χ w * f (w - twoIncl k a₂)) = _
    ring
  have hmem : h ∈ monoN F (Fin k → ZMod 2) := ⟨c, hc, χ, twoIncl k a₂, hhf⟩
  have hlift : ∀ f, h (twoLift F hk f) = twoLift F hk (h₂ f) := by
    intro f
    funext w
    rw [hhf]
    by_cases hw : twoInR w
    · have hw' : twoInR (w - twoIncl k a₂) := twoInR_sub hw (twoInR_twoIncl _)
      rw [twoLift_of_inR hk _ hw', twoLift_of_inR hk _ hw, hh₂, map_sub, twoProj_twoIncl, hχ,
        AddChar.compAddMonoidHom_apply]
    · have hw' : ¬ twoInR (w - twoIncl k a₂) := fun h' => hw (by
        have := twoInR_add h' (twoInR_twoIncl a₂)
        rwa [sub_add_cancel] at this)
      rw [twoLift_of_not_inR hk _ hw', twoLift_of_not_inR hk _ hw, mul_zero]
  obtain ⟨c', hc', χ', a', hK⟩ := hgN h hmem
  have hKsupp : ∀ f, TwoSupp f → TwoSupp ((g * h * g⁻¹) f) := by
    intro f hf
    change TwoSupp (g (h (g.symm f)))
    rw [← twoLift_twoRes hk (hg' f hf), hlift]
    exact hg _ (twoSupp_twoLift hk _)
  have ha' : twoInR a' := by
    have hs := hKsupp (Pi.single 0 1) (fun w hw =>
      Pi.single_eq_of_ne (show w ≠ 0 from fun h' => hw (by rw [h']; exact twoInR_zero)) _)
    rw [monoN_apply_single hK 0 1, zero_add] at hs
    by_contra hna
    have := hs a' hna
    rw [Pi.single_eq_same, mul_one] at this
    exact mul_ne_zero hc' (AddChar.val_isUnit χ' a').ne_zero this
  refine ⟨c', hc', χ'.compAddMonoidHom (twoIncl k), twoProj hk a', fun f u => ?_⟩
  have e1 : (twoRestr hk g hg hg' * h₂ * (twoRestr hk g hg hg')⁻¹) f =
      twoRes F k ((g * h * g⁻¹) (twoLift F hk f)) := by
    change twoRes F k (g (twoLift F hk (h₂ (twoRes F k (g.symm (twoLift F hk f)))))) =
      twoRes F k (g (h (g.symm (twoLift F hk f))))
    rw [← hlift, twoLift_twoRes hk (hg' _ (twoSupp_twoLift hk f))]
  rw [e1, twoRes_apply, hK, AddChar.compAddMonoidHom_apply]
  have hin : twoInR (twoIncl k u - a') := twoInR_sub (twoInR_twoIncl u) ha'
  rw [twoLift_of_inR hk _ hin, map_sub, twoProj_twoIncl]

end Restr

end ShortestVectorLIP.HM16
