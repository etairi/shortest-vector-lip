import CFSG.Open.StatedDefs
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import ShortestVectorLIP.Groups.Degree.Special.CoverTools

/-!
# Special groups: shared CFSG-mode helpers (M10 data plan §5, D5)

Small facts used by the CFSG-mode files of the special groups (`Degree/Special/*.lean`):

* `special_primePower_eq`: a prime power `q` of TauCeti's catalog with `q.card = p ^ e` (`p`
  prime, `e > 0`) has `q.p = p` and `q.exponent = e`.
* `special_finite_statedProj`: AxiomMath/CFSG's projective matrix groups
  `StatedProj H = H ⧸ (scalars).subgroupOf H` over a finite field are finite.
* `special_statedScalars_offDiag`: the scalar matrices (`StatedScalars`) vanish off the diagonal.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Open

/-- The parameters of a prime power are determined by its value. -/
theorem special_primePower_eq {q : PrimePower} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : q.card = p ^ e) : q.p = p ∧ q.exponent = e := by
  rw [PrimePower.card_def] at h
  exact Nat.Prime.pow_inj' q.prime_p hp q.exponent_pos.ne' he.ne' h

/-- `GL ι K` is finite for a finite field `K`. -/
theorem special_finite_gl {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Finite K] :
    Finite (GL ι K) :=
  Finite.of_injective (fun x : GL ι K => (x : Matrix ι ι K)) Units.val_injective

/-- **The projective matrix groups of AxiomMath/CFSG over a finite field are finite.** -/
theorem special_finite_statedProj {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Finite K]
    (H : Subgroup (GL ι K)) : Finite (StatedProj H) := by
  have := special_finite_gl (ι := ι) (K := K)
  infer_instance

/-- The scalar matrices vanish off the diagonal. -/
theorem special_statedScalars_offDiag {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {i j : ι} (hij : i ≠ j) : ∀ z ∈ StatedScalars ι K, (z : Matrix ι ι K) i j = 0 :=
  scalar_range_offDiag hij

end ShortestVectorLIP.Degree
