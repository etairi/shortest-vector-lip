import ShortestVectorLIP.Groups.HM16.Structure.MaxPrimitive
import ShortestVectorLIP.Groups.HM16.Structure.SkolemNoether
import ShortestVectorLIP.Groups.HM16.Structure.CardC

/-!
# `C` lies in the span of `B` (M5, workstream WS1)

[Sup76, Lemma 20.3]: for a maximal solvable primitive `G` with data `MaxPrimData G`, every
`c ∈ C` lies in the `𝔽_p`-span `R` of `B`.

Proof. Conjugation by `c` is a ring automorphism of the finite simple ring `R` fixing its centre
`K` (`TwistData`), so by Skolem–Noether (`exists_unit_conj_eq_of_finite`) it is conjugation by a
unit `u` of `R`, and `d = u⁻¹ c` centralizes `R`. The elements `d` obtained this way form the image
`D` of a subgroup `W ≤ C × GL(V)` whose projection to `C` has abelian kernel; so `D` is solvable,
it is normalized by `G`, hence `D ≤ G` by maximality, and `D ≤ C_G(B) = A ⊆ R`. Thus
`c = u d ∈ R`. (Suprunenko defines `D` through a homomorphism `C / A → GL / A`; the subgroup `W`
avoids choices.)

## Main results

* `inv_mem_of_finite`: inverses of elements of a finite subalgebra lie in it.
* `MaxPrimData.endHom_mem_spanB_of_mem_C`: `c ∈ C → c ∈ R`.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

section Finite

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- In a finite subalgebra, the inverse (in `End V`) of an element is in the subalgebra. -/
theorem inv_mem_of_finite (R : Subalgebra F (Module.End F V)) [Finite R] {x y : Module.End F V}
    (hx : x ∈ R) (hyx : y * x = 1) : y ∈ R := by
  let L : R → R := fun r => ⟨x * r, R.mul_mem hx r.2⟩
  have hL : Function.Injective L := fun r r' h => by
    have h1 : x * (r : Module.End F V) = x * r' := congrArg Subtype.val h
    apply Subtype.ext
    rw [← one_mul (r : Module.End F V), ← one_mul (r' : Module.End F V), ← hyx, mul_assoc,
      mul_assoc, h1]
  obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hL) ⟨1, R.one_mem⟩
  have h1 : x * (r : Module.End F V) = 1 := congrArg Subtype.val hr
  have : y = r :=
    calc y = y * (x * r) := by rw [h1, mul_one]
      _ = r := by rw [← mul_assoc, hyx, one_mul]
  rw [this]
  exact r.2

end Finite

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

namespace MaxPrimData

variable (M : MaxPrimData G)

omit [FiniteDimensional (ZMod p) V] in
/-- The data of `TwistedAlgebra.lean`. -/
theorem twist : TwistData G M.A M.B M.C M.K := ⟨M.sup, M.isField, M.mem_A⟩

instance finite_GL : Finite (V ≃ₗ[ZMod p] V) := inferInstance

instance finite_spanB : Finite (spanB M.B) := by
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  infer_instance

/-- Conjugation by `c ∈ C` as a ring automorphism of `R = spanB B`. -/
noncomputable def conjR (c : V ≃ₗ[ZMod p] V) (hc : c ∈ G) : spanB M.B ≃+* spanB M.B where
  toFun x := ⟨endHom _ V c * x * endHom _ V c⁻¹, M.twist.conj_mem_spanB hc x.2⟩
  invFun x := ⟨endHom _ V c⁻¹ * x * endHom _ V c⁻¹⁻¹, M.twist.conj_mem_spanB (G.inv_mem hc) x.2⟩
  left_inv x := Subtype.ext (by
    simp only [inv_inv, mul_assoc]
    rw [endHom_inv_mul, mul_one, ← mul_assoc, endHom_inv_mul, one_mul])
  right_inv x := Subtype.ext (by
    simp only [inv_inv, mul_assoc]
    rw [endHom_mul_inv, mul_one, ← mul_assoc, endHom_mul_inv, one_mul])
  map_mul' x y := Subtype.ext (by
    simp only [MulMemClass.coe_mul, mul_assoc]
    rw [← mul_assoc (endHom _ V c⁻¹) (endHom _ V c), endHom_inv_mul, one_mul])
  map_add' x y := Subtype.ext (by simp only [AddMemClass.coe_add, mul_add, add_mul])

/-- **Skolem–Noether for `R`**: conjugation by `c ∈ C` on `R` is inner. -/
theorem exists_unit_of_mem_C (hG : IsMaxSolvablePrimitive G) {c : V ≃ₗ[ZMod p] V} (hc : c ∈ M.C) :
    ∃ u : (spanB M.B)ˣ, ∀ x : spanB M.B, endHom _ V c * x * endHom _ V c⁻¹ =
      ((u * x * ↑u⁻¹ : spanB M.B) : Module.End (ZMod p) V) := by
  have : Nontrivial V := hG.1.1.1
  have hsimple : IsSimpleRing (spanB M.B) := M.twist.isSimpleRing
  obtain ⟨u, hu⟩ := exists_unit_conj_eq_of_finite (M.conjR c (M.sup.C_le_G hc)) (fun z hz => by
    have hzK : (z : Module.End (ZMod p) V) ∈ M.K := M.twist.mem_K_of_mem_center z.2
      (fun w hw => congrArg Subtype.val (hz ⟨w, hw⟩))
    apply Subtype.ext
    change endHom _ V c * z * endHom _ V c⁻¹ = z
    rw [M.twist.commute_K_of_mem_C hc hzK, mul_assoc, endHom_mul_inv, mul_one])
  exact ⟨u, fun x => congrArg Subtype.val (hu x)⟩

omit [FiniteDimensional (ZMod p) V] in
/-- If `y` commutes with `R`, so does its conjugate by `g ∈ G`. -/
theorem commute_conj {g : V ≃ₗ[ZMod p] V} (hg : g ∈ G) {y : Module.End (ZMod p) V}
    (hy : ∀ r ∈ spanB M.B, y * r = r * y) :
    ∀ r ∈ spanB M.B,
      endHom _ V g * y * endHom _ V g⁻¹ * r = r * (endHom _ V g * y * endHom _ V g⁻¹) := by
  intro r hr
  have hr' : endHom _ V g⁻¹ * r * endHom _ V g ∈ spanB M.B := by
    have := M.twist.conj_mem_spanB (G.inv_mem hg) hr
    rwa [inv_inv] at this
  have h1 := hy _ hr'
  calc endHom _ V g * y * endHom _ V g⁻¹ * r
      = endHom _ V g * (y * (endHom _ V g⁻¹ * r * endHom _ V g)) * endHom _ V g⁻¹ := by
        simp only [mul_assoc]
        rw [endHom_mul_inv, mul_one]
    _ = endHom _ V g * ((endHom _ V g⁻¹ * r * endHom _ V g) * y) * endHom _ V g⁻¹ := by rw [h1]
    _ = r * (endHom _ V g * y * endHom _ V g⁻¹) := by
        simp only [mul_assoc]
        rw [← mul_assoc (endHom _ V g) (endHom _ V g⁻¹), endHom_mul_inv, one_mul]

/-- **[Sup76, Lemma 20.3]**: every `c ∈ C` lies in the span `R` of `B`. -/
theorem endHom_mem_spanB_of_mem_C (hG : IsMaxSolvablePrimitive G) {c : V ≃ₗ[ZMod p] V}
    (hc : c ∈ M.C) : endHom _ V c ∈ spanB M.B := by
  classical
  have : Nontrivial V := hG.1.1.1
  -- the subgroup `W ≤ C × GL(V)`
  let W : Subgroup (M.C × (V ≃ₗ[ZMod p] V)) :=
    { carrier := {w | (∀ r ∈ spanB M.B, endHom _ V w.2 * r = r * endHom _ V w.2) ∧
        endHom _ V (w.2 * (w.1 : V ≃ₗ[ZMod p] V)⁻¹) ∈ spanB M.B}
      one_mem' := ⟨fun r _ => by
          change endHom _ V 1 * r = r * endHom _ V 1
          rw [map_one, one_mul, mul_one], by
          change endHom _ V (1 * ((1 : M.C) : V ≃ₗ[ZMod p] V)⁻¹) ∈ spanB M.B
          rw [OneMemClass.coe_one, inv_one, one_mul, map_one]
          exact (spanB M.B).one_mem⟩
      mul_mem' := fun {w w'} hw hw' => by
        refine ⟨fun r hr => ?_, ?_⟩
        · change endHom _ V (w.2 * w'.2) * r = r * endHom _ V (w.2 * w'.2)
          rw [map_mul, mul_assoc, hw'.1 r hr, ← mul_assoc, hw.1 r hr, mul_assoc]
        · change endHom _ V (w.2 * w'.2 * ((w.1 : V ≃ₗ[ZMod p] V) * w'.1)⁻¹) ∈ spanB M.B
          have h2 := M.twist.conj_mem_spanB (M.sup.C_le_G w.1.2) hw'.2
          rw [← map_mul, ← map_mul] at h2
          have : w.2 * w'.2 * ((w.1 : V ≃ₗ[ZMod p] V) * w'.1)⁻¹ =
              (w.2 * (w.1 : V ≃ₗ[ZMod p] V)⁻¹) *
              ((w.1 : V ≃ₗ[ZMod p] V) * (w'.2 * (w'.1 : V ≃ₗ[ZMod p] V)⁻¹) *
                (w.1 : V ≃ₗ[ZMod p] V)⁻¹) := by group
          rw [this, map_mul]
          exact (spanB M.B).mul_mem hw.2 h2
      inv_mem' := fun {w} hw => by
        refine ⟨fun r hr => ?_, ?_⟩
        · change endHom _ V w.2⁻¹ * r = r * endHom _ V w.2⁻¹
          have h1 := hw.1 r hr
          calc endHom _ V w.2⁻¹ * r
              = endHom _ V w.2⁻¹ * (r * endHom _ V w.2) * endHom _ V w.2⁻¹ := by
                simp only [mul_assoc, endHom_mul_inv, mul_one]
            _ = endHom _ V w.2⁻¹ * (endHom _ V w.2 * r) * endHom _ V w.2⁻¹ := by rw [h1]
            _ = r * endHom _ V w.2⁻¹ := by
                simp only [← mul_assoc, endHom_inv_mul, one_mul]
        · change endHom _ V (w.2⁻¹ * ((w.1 : V ≃ₗ[ZMod p] V)⁻¹)⁻¹) ∈ spanB M.B
          have hinv : endHom _ V ((w.1 : V ≃ₗ[ZMod p] V) * w.2⁻¹) ∈ spanB M.B :=
            inv_mem_of_finite (spanB M.B) hw.2
              (by rw [← map_mul, show (w.1 : V ≃ₗ[ZMod p] V) * w.2⁻¹ *
                (w.2 * (w.1 : V ≃ₗ[ZMod p] V)⁻¹) = 1 by group, map_one])
          have h2 := M.twist.conj_mem_spanB (G.inv_mem (M.sup.C_le_G w.1.2)) hinv
          rw [← map_mul, ← map_mul] at h2
          convert h2 using 2
          group }
  -- the projection to `C` has abelian kernel, so `W` is solvable
  let f : W →* M.C := (MonoidHom.fst _ _).comp W.subtype
  have hker : ∀ w ∈ f.ker, ((w : M.C × (V ≃ₗ[ZMod p] V)).2) ∈ M.A := by
    intro w hw
    have h1 : (w : M.C × (V ≃ₗ[ZMod p] V)).1 = 1 := hw
    have h2 := w.2.2
    rw [h1, OneMemClass.coe_one, inv_one, mul_one] at h2
    exact (M.mem_A _).mpr (M.twist.mem_K_of_mem_center h2 fun r hr => w.2.1 r hr)
  have hkercomm : Group.IsSolvable f.ker := Group.isSolvable_of_comm fun x y => by
    apply Subtype.ext
    apply Subtype.ext
    have hx1 : (x : W).1.1 = 1 := x.2
    have hy1 : (y : W).1.1 = 1 := y.2
    refine Prod.ext ?_ (M.sup.A_comm _ (hker x x.2) _ (hker y y.2))
    change (x : W).1.1 * (y : W).1.1 = (y : W).1.1 * (x : W).1.1
    rw [hx1, hy1]
  have hCsolv : Group.IsSolvable M.C := M.sup.isSolvable_C
  have hWsolv : Group.IsSolvable W :=
    Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])
  -- `D`, the projection of `W` to `GL(V)`
  let D : Subgroup (V ≃ₗ[ZMod p] V) := ((MonoidHom.snd _ _).comp W.subtype).range
  have hDsolv : Group.IsSolvable D :=
    Group.isSolvable_of_surjective ((MonoidHom.snd _ _).comp W.subtype).rangeRestrict_surjective
  have hDnorm : ∀ g ∈ G, ∀ d ∈ D, g * d * g⁻¹ ∈ D := by
    rintro g hg _ ⟨⟨⟨c', d'⟩, hw0⟩, rfl⟩
    refine ⟨⟨(⟨g * (c' : V ≃ₗ[ZMod p] V) * g⁻¹, M.sup.C_norm g hg _ c'.2⟩, g * d' * g⁻¹),
      ?_, ?_⟩, rfl⟩
    · intro r hr
      rw [map_mul, map_mul]
      exact M.commute_conj hg hw0.1 r hr
    · have h2 := M.twist.conj_mem_spanB hg hw0.2
      rw [← map_mul, ← map_mul] at h2
      convert h2 using 2
      simp only
      group
  have hDA : D ≤ M.A := by
    intro d hd
    have hdG : d ∈ G := hG.le_of_normalizes hDsolv hDnorm hd
    obtain ⟨w, rfl⟩ := hd
    refine M.sup.mem_A_of_commute_B M.bmax hdG fun x hx => endHom_injective ?_
    rw [map_mul, map_mul]
    exact w.2.1 _ (endHom_mem_spanB hx)
  -- Skolem–Noether gives `c = u d`
  obtain ⟨u, hu⟩ := M.exists_unit_of_mem_C hG hc
  set u' : Module.End (ZMod p) V := (((u⁻¹ : (spanB M.B)ˣ) : spanB M.B) : Module.End (ZMod p) V)
  have huu' : (u : Module.End (ZMod p) V) * u' = 1 := congrArg Subtype.val u.mul_inv
  have hu'u : u' * (u : Module.End (ZMod p) V) = 1 := congrArg Subtype.val u.inv_mul
  let d : V ≃ₗ[ZMod p] V := LinearEquiv.ofLinearMap (u' * endHom _ V c)
    (endHom _ V c⁻¹ * (u : Module.End (ZMod p) V))
    (by
      change u' * endHom _ V c * (endHom _ V c⁻¹ * (u : Module.End (ZMod p) V)) = 1
      rw [← mul_assoc, mul_assoc u', ← map_mul, mul_inv_cancel, map_one, mul_one, hu'u])
    (by
      change endHom _ V c⁻¹ * (u : Module.End (ZMod p) V) * (u' * endHom _ V c) = 1
      rw [← mul_assoc, mul_assoc (endHom _ V c⁻¹), huu', mul_one, endHom_inv_mul])
  have hd : endHom _ V d = u' * endHom _ V c := rfl
  have hdW : (⟨c, hc⟩, d) ∈ W := by
    refine ⟨fun r hr => ?_, ?_⟩
    · change endHom _ V d * r = r * endHom _ V d
      have h1 := hu ⟨r, hr⟩
      change endHom _ V c * r * endHom _ V c⁻¹ = (u : Module.End (ZMod p) V) * r * u' at h1
      rw [hd]
      calc u' * endHom _ V c * r = u' * (endHom _ V c * r * endHom _ V c⁻¹) * endHom _ V c := by
            simp only [mul_assoc, endHom_inv_mul, mul_one]
        _ = u' * ((u : Module.End (ZMod p) V) * r * u') * endHom _ V c := by rw [h1]
        _ = r * (u' * endHom _ V c) := by
            simp only [← mul_assoc, hu'u, one_mul]
    · change endHom _ V (d * c⁻¹) ∈ spanB M.B
      rw [map_mul, hd, mul_assoc, endHom_mul_inv, mul_one]
      exact ((u⁻¹ : (spanB M.B)ˣ) : spanB M.B).2
  have hdA : d ∈ M.A := hDA ⟨⟨_, hdW⟩, rfl⟩
  have hcud : endHom _ V c = (u : Module.End (ZMod p) V) * endHom _ V d := by
    rw [hd, ← mul_assoc, huu', one_mul]
  rw [hcud]
  exact (spanB M.B).mul_mem ((u : spanB M.B).2) (M.twist.K_le_spanB ((M.mem_A d).mp hdA))

end MaxPrimData

end ShortestVectorLIP.HM16
