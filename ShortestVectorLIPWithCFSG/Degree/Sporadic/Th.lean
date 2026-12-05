import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIP.Groups.Degree.Sporadic.ExtraspecialCover
import CFSG.Sporadic.Th.Max3.Core

/-!
# The degree bound for `Th` (M10 data plan §6, row `Th`; work package D6)

`DegreeBound` for TauCeti's catalog group of the Thompson group, from the extraspecial subgroup
`2^{1+8}` of the involution centralizer `2^{1+8}.A₉` in AxiomMath/CFSG's matrix model
`CFSG.Sporadic.Th.J ≤ GL₂₄₈(2)` (`CFSG.Sporadic.Th.Max3`), with no new computation. This replaces
the plan's PN certificates `31:15` / `19:18` (`docs/notes/M10-data-plan.md`, §6;
`docs/notes/M10-phase0b.md`, Table A, row `Th`), which would need new words in the
`248`-dimensional model.

* `Max3.q : Fin 8 → J` are involutions, `Max3.z` is an involution commuting with them, and
  `q i * q j = q j * q i * z ^ (c i j).val` (`q_mul_self`, `z_mul_q`, `z_mul_self`, `q_mul_q`),
  with `Matrix.of c` invertible over `ZMod 2` (`c_mul_cInv`); hence
  `(q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ (c i j).val` (`th_bcomm_q`);
* the Schur multiplier of `Th` is trivial, so the extraspecial bound from generators (toolkit T6,
  `degreeBound_of_commMatrix` with `r = 2`, `m = 4` and the trivial normalizing element) gives
  `2^4 = 16` for every cover.

## Main results

* `degreeBound_Th : DegreeBound (CFSGIndex.sporadic .Th).Group 16`.
* `sporadicCF60_Th : SporadicCF60 .Th 11` (`R₆₀(Th) = 11`, plan §1.2) and `cfBound_Th`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §6; `docs/notes/M10-phase0b.md`, Table A.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th.Max3

/-- The central involution `z` of `2^{1+8}` is not trivial. -/
theorem th_z_ne_one : z ≠ 1 :=
  CFSG.Certificates.ExtraspecialNF.ne_one_of_injective nf_injective_generic

/-- `z` has order `2`. -/
theorem th_orderOf_z : orderOf z = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [sq]; exact z_mul_self) th_z_ne_one

/-- The powers of `z` commute with the generators `q i`. -/
theorem th_z_pow_mul_q (i : Fin 8) (n : ℕ) : z ^ n * q i = q i * z ^ n := by
  induction n with
  | zero => rw [pow_zero, one_mul, mul_one]
  | succ n ih => rw [pow_succ, mul_assoc, z_mul_q i, ← mul_assoc, ih, mul_assoc]

/-- **The commutator relations of `2^{1+8}`** in the convention of toolkit T6:
`(q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ (c i j).val`. -/
theorem th_bcomm_q (i j : Fin 8) :
    (q i)⁻¹ * (q j)⁻¹ * q i * q j = z ^ ((Matrix.of c) i j).val := by
  have hi : (q i)⁻¹ = q i := inv_eq_of_mul_eq_one_right (q_mul_self i)
  have hj : (q j)⁻¹ = q j := inv_eq_of_mul_eq_one_right (q_mul_self j)
  have hzi : z ^ (c i j).val * q i = q i * z ^ (c i j).val := th_z_pow_mul_q i _
  have hzj : z ^ (c i j).val * q j = q j * z ^ (c i j).val := th_z_pow_mul_q j _
  rw [Matrix.of_apply]
  calc (q i)⁻¹ * (q j)⁻¹ * q i * q j = q i * q j * q i * q j := by rw [hi, hj]
    _ = q j * q i * z ^ (c i j).val * q i * q j := by rw [q_mul_q i j]
    _ = q j * q i * q i * z ^ (c i j).val * q j := by
        rw [mul_assoc (q j * q i) (z ^ (c i j).val) (q i), hzi, ← mul_assoc]
    _ = q j * z ^ (c i j).val * q j := by
        rw [mul_assoc (q j) (q i) (q i), q_mul_self, mul_one]
    _ = q j * q j * z ^ (c i j).val := by rw [mul_assoc (q j), hzj, ← mul_assoc]
    _ = z ^ (c i j).val := by rw [q_mul_self, one_mul]

/-- The matrix model `J ≤ GL₂₄₈(2)` is isomorphic to the catalog group of `Th`
(`CFSG.Sporadic.Th.thEquivJ` and the library's bridge `nonempty_carrier_mulEquiv_group`). -/
theorem th_nonempty_mulEquiv :
    Nonempty (CFSG.Sporadic.Th.J ≃* (CFSGIndex.sporadic .Th).Group) := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group .Th
  exact ⟨CFSG.Sporadic.Th.thEquivJ.symm.trans e⟩

/-- **The degree bound for the matrix model of `Th`**, from `2^{1+8}`: `DegreeBound J 16`. -/
theorem degreeBound_thModel : DegreeBound CFSG.Sporadic.Th.J 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := th_nonempty_mulEquiv
  refine (degreeBound_of_commMatrix (X := CFSG.Sporadic.Th.J) (r := 2) (m := 4) ?_ (q := q)
    (z := z) th_orderOf_z (fun i => by rw [sq]; exact q_mul_self i) (fun i => (z_mul_q i).symm)
    (M := Matrix.of c) th_bcomm_q (Matrix.isUnit_det_of_right_inverse c_mul_cInv)
    (h := 1) (k := 1) (by rw [one_mul, inv_one, mul_one, pow_one])).mono (le_of_eq ?_)
  · intro L _ _ _ π hπ hker
    have h1 := natCard_ker_dvd_hopfMultiplier_of_mulEquiv π hπ hker e
    rw [natCard_hopfMultiplier_sporadic .Th] at h1
    exact Nat.Coprime.coprime_dvd_right h1 (by decide)
  · rw [Nat.cast_one, orderOf_one]
    norm_num

/-- **The degree bound for `Th`**: every faithful irreducible complex representation of every
perfect central extension of `Th` has dimension at least `16`. -/
theorem degreeBound_Th : DegreeBound (CFSGIndex.sporadic .Th).Group 16 := by
  obtain ⟨e⟩ := th_nonempty_mulEquiv
  exact degreeBound_thModel.of_mulEquiv e

/-- **The sporadic input of (CF_{Q₆,60}) for `Th`**, with `R₆₀(Th) = 11`: `DegreeBound Th 11` and
`|Aut Th| ≤ 2 |Th| ≤ 60^10`. -/
theorem sporadicCF60_Th : SporadicCF60 .Th 11 :=
  sporadicCF60_of_ne_M (by decide) (degreeBound_Th.mono (by norm_num)) (by decide)

/-- **`CFBound` for `Th`.** -/
theorem cfBound_Th : CFBound (CFSGIndex.sporadic .Th).Group := sporadicCF60_Th.cfBound

end ShortestVectorLIP.Degree
