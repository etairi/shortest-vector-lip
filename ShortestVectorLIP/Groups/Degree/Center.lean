import ShortestVectorLIP.Groups.Degree.Rank
import ShortestVectorLIP.Groups.TheoremE.Linear.Basic

/-!
# The center lemma (M10 data plan, toolkit T4)

For a faithful irreducible representation `ρ : L →* (W ≃ₗ[K] W)` of a finite group over an
algebraically closed field, the center `Z(L)` acts by scalars (Schur's lemma,
`TheoremE.exists_smul_of_isIrreducibleLin`), so it is cyclic
(`TheoremE.isCyclic_of_forall_exists_smul`); if moreover `L` is perfect, a generator acts as a
scalar `c` with `c ^ dim W = det = 1`, so `|Z(L)|` divides `dim W`
(`docs/notes/M10-data-plan.md`, §2, item T4). Irreducibility is `HM16.IsIrreducibleLin ρ.range`,
as in `TheoremE.CFInput`.

## Main results

* `exists_smul_of_mem_center`: central elements act as scalars.
* `isCyclic_center_of_isIrreducibleLin`: `Z(L)` is cyclic.
* `natCard_center_dvd_finrank`: `|Z(L)|` divides `dim W` for perfect `L`.

## References

* `docs/notes/M10-data-plan.md`, §2 (T4), §5 (covers with large centers).
-/

namespace ShortestVectorLIP.Degree

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {L : Type*} [Group L]

/-- **Central elements act as scalars** on an irreducible representation (Schur's lemma over an
algebraically closed field). -/
theorem exists_smul_of_mem_center [IsAlgClosed K] [FiniteDimensional K W]
    (ρ : L →* (W ≃ₗ[K] W)) (hirr : HM16.IsIrreducibleLin ρ.range) {g : L}
    (hg : g ∈ Subgroup.center L) : ∃ c : K, ∀ v, ρ g v = c • v := by
  refine TheoremE.exists_smul_of_isIrreducibleLin hirr (f := ((ρ g : W ≃ₗ[K] W) : W →ₗ[K] W))
    (TheoremE.isEquivariantEnd_of_commute fun x hx => ?_)
  obtain ⟨y, rfl⟩ := hx
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg y]

/-- **The center of an irreducible linear group is cyclic** (toolkit T4): `Z(L)` is cyclic for a
faithful irreducible representation of a finite group over an algebraically closed field. -/
theorem isCyclic_center_of_isIrreducibleLin [IsAlgClosed K] [FiniteDimensional K W] [Finite L]
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) (hirr : HM16.IsIrreducibleLin ρ.range) :
    IsCyclic (Subgroup.center L) := by
  have : Nontrivial W := hirr.1
  exact TheoremE.isCyclic_of_forall_exists_smul (ρ.comp (Subgroup.center L).subtype)
    (hρ.comp Subtype.val_injective) fun z => exists_smul_of_mem_center ρ hirr z.2

/-- **The center lemma** (toolkit T4): for a faithful irreducible representation of a finite
perfect group over an algebraically closed field, `|Z(L)|` divides `dim W`. -/
theorem natCard_center_dvd_finrank [IsAlgClosed K] [FiniteDimensional K W] [Finite L]
    [Group.IsPerfect L] (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    (hirr : HM16.IsIrreducibleLin ρ.range) :
    Nat.card (Subgroup.center L) ∣ finrank K W := by
  have hcyc := isCyclic_center_of_isIrreducibleLin ρ hρ hirr
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Subgroup.center L)
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
  obtain ⟨c, hc⟩ := exists_smul_of_mem_center ρ hirr g.2
  have hlin : ((ρ g : W ≃ₗ[K] W) : W →ₗ[K] W) = c • LinearMap.id :=
    LinearMap.ext fun v => by rw [LinearEquiv.coe_coe, hc, LinearMap.smul_apply, LinearMap.id_apply]
  have hdet := det_eq_one_of_isPerfect ρ (g : L)
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet
  refine orderOf_dvd_of_pow_eq_one (Subtype.ext ?_)
  rw [Subgroup.coe_pow, OneMemClass.coe_one]
  apply hρ
  rw [map_pow, map_one]
  refine LinearEquiv.ext fun v => ?_
  have hpow : ∀ m : ℕ, ((ρ g) ^ m) v = c ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, hc, map_smul, ih, smul_smul, pow_succ, mul_comm]
  rw [hpow, hdet, one_smul]
  rfl

end ShortestVectorLIP.Degree
