import CFSG.LieType.Universal.Unitary.Basic
import CFSG.LieType.Universal.Unitary.Model
import CFSG.LieType.Universal.Unitary.Clause0
import CFSG.LieType.Universal.Unitary.Roots
import CFSG.LieType.BorelTits.UnitaryForm
import CFSG.LieType.Steinberg.CentralExt.UnitaryRootGroups
import CFSGCorollary.LieType.Twisted.TwistedA.Torus
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIP.Groups.Degree.Twisted.Torus
import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# Degree bounds for the unitary groups `²A_r(q) = PSU_{r+1}(q)` (M10 data plan §4, row `²A_r`)

`DegreeBound` for TauCeti's catalog groups `twistedA r q` with the bound `q^(r−1) (q − 1)`
(`degTwistedA r q`), configuration (HT) of the plan, in CFSG's model `SU σ (r + 1)`
(`CFSG.LieType.Universal.Unitary.SU`: determinant one and `σ(A)ᵀ J A = J` for the antidiagonal
`J`, `σ c = c ^ q` on `F = GF(q²)`), which maps onto the catalog group with kernel its center
(`CFSG.LieType.Universal.Unitary.centerQuotientEquivStatedProj`,
`CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj`).

**The radical** (`unitaryRad`): the matrices `1 + e₀ uᵀ + v e_ωᵀ` (`ω = rev 0`, `u 0 = 0`,
`v ω = 0`) form the unipotent radical of the stabilizer of the isotropic point `⟨e₀⟩`, with
`unitaryRad u v * unitaryRad u' v' = unitaryRad (u + u' + (u ⬝ v') e_ω) (v + v')`
(`unitaryRad_mul`). So two such elements commute iff `u ⬝ v' = u' ⬝ v`, and otherwise
`A B A⁻¹ = B Z` with `Z` the long root element of `u ⬝ v' − u' ⬝ v` (`su_conj_of_unitaryRad`). All
root elements used are of this form: the long root group `Z(c) = 1 + c E_{0ω}` (`c` of trace zero,
the center), the short root groups `X_b(x) = S(0, b)` and `Y_b(y) = S(b, ω)` for the low indices
`b = 1, …, (r+1)/2 − 1` (pairs over `F`, with `Y_b X_b Y_b⁻¹ = X_b Z(σ(xy) − xy)`), and for
`r + 1` odd the middle Heisenberg root group `H(a, B)` (`a` at the middle index), cut by the
`F_q`-lines `F_q · 1` and `F_q · ε`.

**The bound** (`sub_one_mul_pow_le_finrank_su_of_cover`): the center is parametrized by the fixed
field `F_q` of `σ` (`unitaryFixedField`), `t ↦ Z(t δ)`, `δ = σ ε − ε ≠ 0`; the Heisenberg lemma
with a torus normalizing only the center (`card_mul_prod_card_le_finrank_of_heisenberg_center_
torus_of_cover`, `Groups/Degree/Twisted/Torus.lean`) with the torus element `diag(λ, …, σ(λ)⁻¹)`
(`λ` a generator of `Fˣ`), which scales the center by the norm `λ^(q+1)` of order `q − 1`, gives
`(q − 1) · q^(2k) · q^(r+1 mod 2) = (q − 1) q^(r−1)` for every central extension whose kernel has
order prime to `p` (`k = (r+1)/2 − 1` low pairs). The torus elements need not preserve the middle
`F_q`-line, which is why the center-only torus version of the Heisenberg lemma is used.

## Main results

* `sub_one_mul_pow_le_finrank_su_of_cover`: the bound for quotients of `SU σ (r + 1)` with central
  kernel and their central extensions of order prime to `p`.
* `degreeBound_twistedA_all` (not `U₄(2)`, `U₄(3)`, `U₆(2)`):
  `DegreeBound (CFSGIndex.lie ⟨twistedA r q, hv⟩).Group (degTwistedA r q.card)`.
* `le_finrank_twistedA_of_coprime_ker`: the same bound for every central extension of the
  catalog group whose kernel has order prime to `p`, for every valid index (this covers the
  covers of `U₄(2)`, `U₄(3)`, `U₆(2)` with kernel of order prime to `p`, plan §5).

## References

* `docs/notes/M10-data-plan.md`, §4 (row `²A_r`), §5 (rows `U₄(2)`, `U₄(3)`, `U₆(2)`).
-/

namespace ShortestVectorLIP.Degree

open Module Matrix TauCeti CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits

/-! ## The radical of the stabilizer of an isotropic point -/

section Radical

variable {F : Type*} [Field F] {r : ℕ}

/-- `1 + e₀ uᵀ + v e_ωᵀ`, `ω = rev 0`. -/
def unitaryRad (u v : Fin (r + 1) → F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  1 + vecMulVec (Pi.single 0 1) u + vecMulVec v (Pi.single (Fin.rev 0) 1)

theorem zero_ne_rev_zero_of_pos (hr : 0 < r) : (0 : Fin (r + 1)) ≠ Fin.rev 0 := by
  rw [Ne, Fin.ext_iff, Fin.val_rev, Fin.val_zero]
  omega

theorem vecMulVec_single_single (i j : Fin (r + 1)) (a b : F) :
    vecMulVec (Pi.single i a) (Pi.single j b) = Matrix.single i j (a * b) := by
  ext k l
  simp only [vecMulVec_apply, Pi.single_apply, Matrix.single_apply]
  split_ifs <;> simp_all

/-- **The product in the radical.** -/
theorem unitaryRad_mul (hr : 0 < r) {u v u' v' : Fin (r + 1) → F} (hu : u 0 = 0)
    (hv' : v' (Fin.rev 0) = 0) :
    unitaryRad u v * unitaryRad u' v' =
      unitaryRad (u + u' + (u ⬝ᵥ v') • Pi.single (Fin.rev 0) 1) (v + v') := by
  have h0 := zero_ne_rev_zero_of_pos hr
  have e1 : u ⬝ᵥ Pi.single (0 : Fin (r + 1)) (1 : F) = 0 := by
    rw [dotProduct_single, hu, zero_mul]
  have e2 : Pi.single (Fin.rev 0 : Fin (r + 1)) (1 : F) ⬝ᵥ Pi.single 0 1 = 0 := by
    rw [dotProduct_single, Pi.single_apply, ite_eq_right h0, zero_mul]
  have e3 : Pi.single (Fin.rev 0 : Fin (r + 1)) (1 : F) ⬝ᵥ v' = 0 := by
    rw [single_dotProduct, hv', mul_zero]
  simp only [unitaryRad, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    vecMulVec_mul_vecMulVec, e1, e2, e3, zero_smul, vecMulVec_zero, add_zero]
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Radical elements are unipotent of exponent dividing `p²`. -/
theorem unitaryRad_pow_char_sq (hr : 0 < r) {p : ℕ} [Fact p.Prime] [CharP F p]
    {u v : Fin (r + 1) → F} (hu : u 0 = 0) (hv : v (Fin.rev 0) = 0) :
    unitaryRad u v ^ (p ^ 2) = 1 := by
  have h0 := zero_ne_rev_zero_of_pos hr
  have e1 : u ⬝ᵥ Pi.single (0 : Fin (r + 1)) (1 : F) = 0 := by
    rw [dotProduct_single, hu, zero_mul]
  have e2 : Pi.single (Fin.rev 0 : Fin (r + 1)) (1 : F) ⬝ᵥ Pi.single 0 1 = 0 := by
    rw [dotProduct_single, Pi.single_apply, ite_eq_right h0, zero_mul]
  have e3 : Pi.single (Fin.rev 0 : Fin (r + 1)) (1 : F) ⬝ᵥ v = 0 := by
    rw [single_dotProduct, hv, mul_zero]
  have h1 : unitaryRad u v =
      1 + (vecMulVec (Pi.single 0 1) u + vecMulVec v (Pi.single (Fin.rev 0) 1)) := by
    rw [unitaryRad, add_assoc]
  rw [h1]
  apply CFSG.LieType.Steinberg.one_add_pow_char_sq_eq_one
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add,
    vecMulVec_mul_vecMulVec, e1, e2, e3, zero_smul, vecMulVec_zero, add_zero, smul_dotProduct,
    smul_eq_mul, mul_zero, Matrix.zero_mul]

variable (σ : F ≃+* F)

theorem rootMatrix_zero_left (b : Fin (r + 1)) (x : F) :
    rootMatrix σ 0 b x = unitaryRad (Pi.single b x) (Pi.single (Fin.rev b) (-σ x)) := by
  rw [unitaryRad, vecMulVec_single_single, vecMulVec_single_single, one_mul, mul_one, rootMatrix,
    ← Matrix.single_neg, ← sub_eq_add_neg]

theorem rootMatrix_rev_zero_right (b : Fin (r + 1)) (y : F) :
    rootMatrix σ b (Fin.rev 0) y =
      unitaryRad (Pi.single (Fin.rev b) (-σ y)) (Pi.single b y) := by
  rw [unitaryRad, vecMulVec_single_single, vecMulVec_single_single, one_mul, mul_one, rootMatrix,
    Fin.rev_rev, ← Matrix.single_neg]
  abel

theorem longRootMatrix_zero_eq (c : F) :
    longRootMatrix (0 : Fin (r + 1)) c = unitaryRad (Pi.single (Fin.rev 0) c) 0 := by
  rw [unitaryRad, vecMulVec_single_single, one_mul, zero_vecMulVec, add_zero, longRootMatrix]

theorem heisenbergMatrix_zero_eq (k : Fin (r + 1)) (a b : F) :
    heisenbergMatrix σ 0 k a b =
      unitaryRad (Pi.single k a + Pi.single (Fin.rev 0) b) (Pi.single k (-σ a)) := by
  rw [unitaryRad, vecMulVec_add, vecMulVec_single_single, vecMulVec_single_single,
    vecMulVec_single_single, one_mul, one_mul, mul_one, heisenbergMatrix, ← Matrix.single_neg]
  abel

variable {σ}

/-- Two radical elements of `SU` commute if `u ⬝ v' = u' ⬝ v`. -/
theorem su_commute_of_unitaryRad (hr : 0 < r) {A B : SU σ (r + 1)}
    {u v u' v' : Fin (r + 1) → F}
    (hA : ((A : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u v)
    (hB : ((B : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u' v')
    (hu : u 0 = 0) (hu' : u' 0 = 0) (hv : v (Fin.rev 0) = 0) (hv' : v' (Fin.rev 0) = 0)
    (h : u ⬝ᵥ v' = u' ⬝ᵥ v) : A * B = B * A := by
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, hA, hB,
    unitaryRad_mul hr hu hv', unitaryRad_mul hr hu' hv, h, add_comm u, add_comm v]

/-- **Conjugation in the radical**: `A B A⁻¹ = B Z` for `Z` the long root element of
`u ⬝ v' − u' ⬝ v`. -/
theorem su_conj_of_unitaryRad (hr : 0 < r) {A B Z : SU σ (r + 1)}
    {u v u' v' : Fin (r + 1) → F}
    (hA : ((A : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u v)
    (hB : ((B : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u' v')
    (hZ : ((Z : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      unitaryRad (Pi.single (Fin.rev 0) (u ⬝ᵥ v' - u' ⬝ᵥ v)) 0)
    (hu : u 0 = 0) (hu' : u' 0 = 0) (hv : v (Fin.rev 0) = 0) (hv' : v' (Fin.rev 0) = 0) :
    A * B * A⁻¹ = B * Z := by
  have h0 := zero_ne_rev_zero_of_pos hr
  have hd0 : (Pi.single (Fin.rev 0) (u ⬝ᵥ v' - u' ⬝ᵥ v) : Fin (r + 1) → F) 0 = 0 := by
    rw [Pi.single_apply, ite_eq_right h0]
  have hAZ : A * Z = Z * A := su_commute_of_unitaryRad hr hA hZ hu hd0 hv rfl (by
    rw [dotProduct_zero, single_dotProduct, hv, mul_zero])
  have hs : ((u' + u + (u' ⬝ᵥ v) • Pi.single (Fin.rev 0) (1 : F) : Fin (r + 1) → F)) 0 = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, hu, hu', Pi.single_apply, ite_eq_right h0,
      smul_zero, add_zero]
  have hAB : A * B = B * A * Z := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul,
      Units.val_mul, hA, hB, hZ, unitaryRad_mul hr hu hv', unitaryRad_mul hr hu' hv,
      unitaryRad_mul hr hs rfl, dotProduct_zero, zero_smul, add_zero, add_zero, add_comm v]
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> ring
  calc A * B * A⁻¹ = B * A * Z * A⁻¹ := by rw [hAB]
    _ = B * (A * Z) * A⁻¹ := by group
    _ = B * (Z * A) * A⁻¹ := by rw [hAZ]
    _ = B * Z := by group

/-- A radical element of `SU` is a `p`-element. -/
theorem isPElement_of_unitaryRad (hr : 0 < r) {p : ℕ} [Fact p.Prime] [CharP F p]
    {A : SU σ (r + 1)} {u v : Fin (r + 1) → F}
    (hA : ((A : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u v)
    (hu : u 0 = 0) (hv : v (Fin.rev 0) = 0) : IsPElement p A := by
  refine ⟨2, Subtype.ext (Units.ext ?_)⟩
  rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, hA, unitaryRad_pow_char_sq hr hu hv]
  rfl

end Radical

/-! ## Indices -/

section Indices

variable {r : ℕ}

/-- The low indices `1, …, (r + 1)/2 − 1` of `Fin (r + 1)`. -/
def suLow (r : ℕ) (i : Fin ((r + 1) / 2 - 1)) : Fin (r + 1) :=
  ⟨i.1 + 1, by have := i.2; omega⟩

/-- The middle index `(r + 1)/2` of `Fin (r + 1)`. -/
def suMid (r : ℕ) : Fin (r + 1) :=
  ⟨(r + 1) / 2, by omega⟩

theorem suLow_ne_zero (i : Fin ((r + 1) / 2 - 1)) : suLow r i ≠ 0 := by
  simp [suLow, Fin.ext_iff]

theorem suLow_ne_rev_zero (i : Fin ((r + 1) / 2 - 1)) : suLow r i ≠ Fin.rev 0 := by
  have := i.2
  rw [Ne, Fin.ext_iff, Fin.val_rev, suLow]
  simp only [Fin.val_zero]
  omega

theorem rev_suLow_ne_zero (i : Fin ((r + 1) / 2 - 1)) : Fin.rev (suLow r i) ≠ 0 := by
  have := i.2
  rw [Ne, Fin.ext_iff, Fin.val_rev, suLow]
  simp only [Fin.val_zero]
  omega

theorem rev_suLow_ne_rev_zero (i : Fin ((r + 1) / 2 - 1)) :
    Fin.rev (suLow r i) ≠ Fin.rev 0 := by
  rw [Ne, Fin.rev_inj]
  exact suLow_ne_zero i

theorem suLow_ne_rev (i j : Fin ((r + 1) / 2 - 1)) : suLow r i ≠ Fin.rev (suLow r j) := by
  have := i.2
  have := j.2
  simp only [Ne, Fin.ext_iff, Fin.val_rev, suLow]
  omega

theorem suLow_injective : Function.Injective (suLow r) := by
  intro i j h
  rw [Fin.ext_iff, suLow, suLow] at h
  exact Fin.ext (by simpa using h)

theorem suLow_ne_suMid (i : Fin ((r + 1) / 2 - 1)) : suLow r i ≠ suMid r := by
  have := i.2
  simp only [Ne, Fin.ext_iff, suLow, suMid]
  omega

theorem rev_suLow_ne_suMid (heven : r % 2 = 0) (i : Fin ((r + 1) / 2 - 1)) :
    Fin.rev (suLow r i) ≠ suMid r := by
  have := i.2
  simp only [Ne, Fin.ext_iff, Fin.val_rev, suLow, suMid]
  omega

theorem rev_suMid (heven : r % 2 = 0) : Fin.rev (suMid r) = suMid r := by
  simp only [Fin.ext_iff, Fin.val_rev, suMid]
  omega

theorem suMid_ne_zero (hr : 2 ≤ r) : suMid r ≠ 0 := by
  rw [Ne, Fin.ext_iff, suMid]
  simp only [Fin.val_zero]
  omega

theorem suMid_ne_rev_zero (hr : 2 ≤ r) : suMid r ≠ Fin.rev 0 := by
  rw [Ne, Fin.ext_iff, Fin.val_rev, suMid]
  simp only [Fin.val_zero]
  omega

theorem rev_zero_ne_rev_rev_zero (hr : 0 < r) :
    (Fin.rev 0 : Fin (r + 1)) ≠ Fin.rev (Fin.rev 0) := by
  rw [Fin.rev_rev]
  exact (zero_ne_rev_zero_of_pos hr).symm

end Indices

/-! ## Root elements of `SU σ (r + 1)` -/

section Elements

variable {F : Type} [Field F] {σ : F ≃+* F} (hσ : ∀ c : F, σ (σ c) = c) {r : ℕ} (hr : 2 ≤ r)

/-- The long root element `Z(c) = 1 + c E_{0ω}` (`c` of trace zero). -/
noncomputable def suZ (c : traceZero σ) : SU σ (r + 1) :=
  longRootHom σ (zero_ne_rev_zero_of_pos (by omega)) (Multiplicative.ofAdd c)

/-- The short root element `X_b(x) = S(0, b)` for the low index `b = suLow r i`. -/
noncomputable def suX (i : Fin ((r + 1) / 2 - 1)) (x : F) : SU σ (r + 1) :=
  rootHom σ hσ (suLow_ne_zero i).symm (zero_ne_rev_zero_of_pos (by omega))
    (suLow_ne_rev i i) (Multiplicative.ofAdd x)

/-- The short root element `Y_b(y) = S(b, ω)` for the low index `b = suLow r i`. -/
noncomputable def suY (i : Fin ((r + 1) / 2 - 1)) (y : F) : SU σ (r + 1) :=
  rootHom σ hσ (suLow_ne_rev_zero i) (suLow_ne_rev i i)
    (rev_zero_ne_rev_rev_zero (by omega)) (Multiplicative.ofAdd y)

/-- The middle Heisenberg element `H(a, B)` (`r` even). -/
noncomputable def suH (heven : r % 2 = 0) (a B : F) (hab : B + σ B + σ a * a = 0) :
    SU σ (r + 1) :=
  have hi : (0 : Fin (r + 1)) ≠ Fin.rev 0 := zero_ne_rev_zero_of_pos (by omega)
  have hik : (0 : Fin (r + 1)) ≠ suMid r := (suMid_ne_zero hr).symm
  have hk : Fin.rev (suMid r) = suMid r := rev_suMid heven
  ⟨⟨heisenbergMatrix σ 0 (suMid r) a B, heisenbergMatrix σ 0 (suMid r) (-a) (-B - a * σ a),
    by
      rw [heisenbergMatrix_mul σ hi hik hk, map_neg, add_neg_cancel,
        show B + (-B - a * σ a) - a * -σ a = 0 by ring, heisenbergMatrix_zero],
    by
      rw [heisenbergMatrix_mul σ hi hik hk, neg_add_cancel,
        show -B - a * σ a + B - -a * σ a = 0 by ring, heisenbergMatrix_zero]⟩,
    det_heisenbergMatrix σ hi hik hk a B, heisenbergMatrix_isometry σ hσ hi hik hk hab⟩

include hr in
theorem coe_suZ (c : traceZero σ) :
    (((suZ (r := r) hr c : SU σ (r + 1)) : GL (Fin (r + 1)) F) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad (Pi.single (Fin.rev 0) (c : F)) 0 := by
  rw [suZ, coe_longRootHom, longRootMatrix_zero_eq]
  rfl

theorem coe_suX (i : Fin ((r + 1) / 2 - 1)) (x : F) :
    (((suX hσ hr i x : SU σ (r + 1)) : GL (Fin (r + 1)) F) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      unitaryRad (Pi.single (suLow r i) x) (Pi.single (Fin.rev (suLow r i)) (-σ x)) := by
  rw [suX, coe_rootHom, rootMatrix_zero_left]
  rfl

theorem coe_suY (i : Fin ((r + 1) / 2 - 1)) (y : F) :
    (((suY hσ hr i y : SU σ (r + 1)) : GL (Fin (r + 1)) F) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      unitaryRad (Pi.single (Fin.rev (suLow r i)) (-σ y)) (Pi.single (suLow r i) y) := by
  rw [suY, coe_rootHom, rootMatrix_rev_zero_right]
  rfl

theorem coe_suH (heven : r % 2 = 0) (a B : F) (hab : B + σ B + σ a * a = 0) :
    (((suH hσ hr heven a B hab : SU σ (r + 1)) : GL (Fin (r + 1)) F) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      unitaryRad (Pi.single (suMid r) a + Pi.single (Fin.rev 0) B)
        (Pi.single (suMid r) (-σ a)) := by
  rw [← heisenbergMatrix_zero_eq]
  rfl

end Elements

/-! ## The fixed field and the norm -/

section Fixed

variable {F : Type} [Field F]

/-- The fixed field of `σ`. -/
def unitaryFixedField (σ : F ≃+* F) : Subfield F :=
  (σ : F →+* F).eqLocusField (RingHom.id F)

theorem mem_unitaryFixedField {σ : F ≃+* F} {x : F} : x ∈ unitaryFixedField σ ↔ σ x = x :=
  Iff.rfl

end Fixed

/-! ## The bound -/

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- `D Z(c) D⁻¹ = Z(t₀ c t_ω⁻¹)` for a diagonal `D = diag(t)`. -/
theorem su_diagonal_conj_suZ {F : Type} [Field F] {σ : F ≃+* F} {r : ℕ} (hr : 2 ≤ r)
    {D : SU σ (r + 1)} {t : Fin (r + 1) → F}
    (hD : ((D : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = diagonal t)
    (ht : t (Fin.rev 0) ≠ 0) (c c' : traceZero σ)
    (hc : (c' : F) = t 0 * c * (t (Fin.rev 0))⁻¹) :
    D * suZ hr c * D⁻¹ = suZ hr c' := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, hD, coe_suZ, unitaryRad, vecMulVec_single_single,
    zero_vecMulVec, add_zero, one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  congr 1
  have h1 : diagonal t * single (0 : Fin (r + 1)) (Fin.rev 0 : Fin (r + 1)) (c : F) =
      single (0 : Fin (r + 1)) (Fin.rev 0) (t 0 * (c : F)) := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
    split_ifs with h
    · rw [h.1]
    · rw [mul_zero]
  have h2 : single (0 : Fin (r + 1)) (Fin.rev 0 : Fin (r + 1)) (c' : F) * diagonal t =
      single (0 : Fin (r + 1)) (Fin.rev 0) ((c' : F) * t (Fin.rev 0)) := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
    split_ifs with h
    · rw [h.2]
    · rw [zero_mul]
  rw [h1, h2, hc]
  congr 1
  field_simp

/-! ## Relations among the root elements -/

section Relations

variable {F : Type} [Field F] {σ : F ≃+* F} (hσ : ∀ c : F, σ (σ c) = c) {r : ℕ} (hr : 2 ≤ r)

include hr in
theorem suZ_add (c d : traceZero σ) : suZ (r := r) hr (c + d) = suZ hr c * suZ hr d := by
  rw [suZ, suZ, suZ, ← map_mul, ← ofAdd_add]

include hr in
theorem suZ_zero : suZ (r := r) hr (0 : traceZero σ) = 1 := by
  rw [suZ, ofAdd_zero, map_one]

include hr in
/-- The center `Z` commutes with every radical element. -/
theorem suZ_commute {A : SU σ (r + 1)} {u v : Fin (r + 1) → F}
    (hA : ((A : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u v)
    (hu : u 0 = 0) (hv : v (Fin.rev 0) = 0) (c : traceZero σ) :
    suZ hr c * A = A * suZ hr c := by
  have h0 := zero_ne_rev_zero_of_pos (r := r) (by omega)
  refine su_commute_of_unitaryRad (by omega) (coe_suZ hr c) hA ?_ hu rfl hv ?_
  · rw [Pi.single_apply, ite_eq_right h0]
  · rw [single_dotProduct, hv, mul_zero, dotProduct_zero]

theorem suX_zero_apply (i : Fin ((r + 1) / 2 - 1)) (x : F) :
    (Pi.single (suLow r i) x : Fin (r + 1) → F) 0 = 0 := by
  rw [Pi.single_apply, ite_eq_right (suLow_ne_zero i).symm]

theorem suX_rev_apply (i : Fin ((r + 1) / 2 - 1)) (x : F) :
    (Pi.single (Fin.rev (suLow r i)) x : Fin (r + 1) → F) (Fin.rev 0) = 0 := by
  rw [Pi.single_apply, ite_eq_right (rev_suLow_ne_rev_zero i).symm]

theorem suY_zero_apply (i : Fin ((r + 1) / 2 - 1)) (x : F) :
    (Pi.single (Fin.rev (suLow r i)) x : Fin (r + 1) → F) 0 = 0 := by
  rw [Pi.single_apply, ite_eq_right (rev_suLow_ne_zero i).symm]

theorem suY_rev_apply (i : Fin ((r + 1) / 2 - 1)) (x : F) :
    (Pi.single (suLow r i) x : Fin (r + 1) → F) (Fin.rev 0) = 0 := by
  rw [Pi.single_apply, ite_eq_right (suLow_ne_rev_zero i).symm]

theorem suX_commute_suX (i j : Fin ((r + 1) / 2 - 1)) (x x' : F) :
    suX hσ hr i x * suX hσ hr j x' = suX hσ hr j x' * suX hσ hr i x := by
  refine su_commute_of_unitaryRad (by omega) (coe_suX hσ hr i x) (coe_suX hσ hr j x')
    (suX_zero_apply i x) (suX_zero_apply j x') (suX_rev_apply i _) (suX_rev_apply j _) ?_
  rw [single_dotProduct, single_dotProduct, Pi.single_apply, Pi.single_apply,
    ite_eq_right (suLow_ne_rev i j), ite_eq_right (suLow_ne_rev j i), mul_zero, mul_zero]

theorem suY_commute_suX {i j : Fin ((r + 1) / 2 - 1)} (hij : i ≠ j) (y x : F) :
    suY hσ hr i y * suX hσ hr j x = suX hσ hr j x * suY hσ hr i y := by
  have hne : suLow r j ≠ suLow r i := fun h => hij (suLow_injective h).symm
  have hne' : Fin.rev (suLow r i) ≠ Fin.rev (suLow r j) := fun h => hne (Fin.rev_injective h).symm
  refine su_commute_of_unitaryRad (by omega) (coe_suY hσ hr i y) (coe_suX hσ hr j x)
    (suY_zero_apply i _) (suX_zero_apply j x) (suY_rev_apply i y) (suX_rev_apply j _) ?_
  rw [single_dotProduct, single_dotProduct, Pi.single_apply, Pi.single_apply, ite_eq_right hne',
    ite_eq_right hne, mul_zero, mul_zero]

/-- **The Heisenberg relation of a low pair**: `Y_b(y) X_b(x) Y_b(y)⁻¹ = X_b(x) Z(σ(xy) − xy)`. -/
theorem suY_conj_suX (i : Fin ((r + 1) / 2 - 1)) (y x : F) (c : traceZero σ)
    (hc : (c : F) = σ (x * y) - x * y) :
    suY hσ hr i y * suX hσ hr i x * (suY hσ hr i y)⁻¹ = suX hσ hr i x * suZ hr c := by
  refine su_conj_of_unitaryRad (by omega) (coe_suY hσ hr i y) (coe_suX hσ hr i x) ?_
    (suY_zero_apply i _) (suX_zero_apply i x) (suY_rev_apply i y) (suX_rev_apply i _)
  rw [coe_suZ]
  congr 2
  rw [single_dotProduct, single_dotProduct, Pi.single_eq_same, Pi.single_eq_same, hc, map_mul]
  ring

/-- `Y_b(y)` and `X_b(x)` commute if `xy` is fixed by `σ`. -/
theorem suY_commute_suX_of_fixed (i : Fin ((r + 1) / 2 - 1)) (y x : F) (h : σ (x * y) = x * y) :
    suY hσ hr i y * suX hσ hr i x = suX hσ hr i x * suY hσ hr i y := by
  have key := suY_conj_suX hσ hr i y x 0 (by rw [h, sub_self]; rfl)
  rw [suZ_zero, mul_one] at key
  calc suY hσ hr i y * suX hσ hr i x =
      suY hσ hr i y * suX hσ hr i x * (suY hσ hr i y)⁻¹ * suY hσ hr i y := by group
    _ = suX hσ hr i x * suY hσ hr i y := by rw [key]

variable (heven : r % 2 = 0)

include hr in
theorem suH_zero_apply (a B : F) :
    ((Pi.single (suMid r) a + Pi.single (Fin.rev 0) B : Fin (r + 1) → F)) 0 = 0 := by
  rw [Pi.add_apply, Pi.single_apply, Pi.single_apply, ite_eq_right (suMid_ne_zero hr).symm,
    ite_eq_right (zero_ne_rev_zero_of_pos (by omega)), add_zero]

include hr in
theorem suH_rev_apply (a : F) :
    (Pi.single (suMid r) a : Fin (r + 1) → F) (Fin.rev 0) = 0 := by
  rw [Pi.single_apply, ite_eq_right (suMid_ne_rev_zero hr).symm]

theorem suH_commute_suX (i : Fin ((r + 1) / 2 - 1)) (a B : F) (hab : B + σ B + σ a * a = 0)
    (x : F) :
    suH hσ hr heven a B hab * suX hσ hr i x = suX hσ hr i x * suH hσ hr heven a B hab := by
  refine su_commute_of_unitaryRad (by omega) (coe_suH hσ hr heven a B hab) (coe_suX hσ hr i x)
    (suH_zero_apply hr a B) (suX_zero_apply i x) (suH_rev_apply hr _) (suX_rev_apply i _) ?_
  rw [add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct, Pi.single_apply,
    Pi.single_apply, Pi.single_apply, ite_eq_right (rev_suLow_ne_suMid heven i).symm,
    ite_eq_right (rev_suLow_ne_rev_zero i).symm, ite_eq_right (suLow_ne_suMid i), mul_zero,
    mul_zero, mul_zero, add_zero]

theorem suY_commute_suH (i : Fin ((r + 1) / 2 - 1)) (y a B : F) (hab : B + σ B + σ a * a = 0) :
    suY hσ hr i y * suH hσ hr heven a B hab = suH hσ hr heven a B hab * suY hσ hr i y := by
  refine su_commute_of_unitaryRad (by omega) (coe_suY hσ hr i y) (coe_suH hσ hr heven a B hab)
    (suY_zero_apply i _) (suH_zero_apply hr a B) (suY_rev_apply i y) (suH_rev_apply hr _) ?_
  rw [add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct, Pi.single_apply,
    Pi.single_apply, Pi.single_apply, ite_eq_right (rev_suLow_ne_suMid heven i),
    ite_eq_right (suLow_ne_suMid i).symm, ite_eq_right (suLow_ne_rev_zero i).symm, mul_zero,
    mul_zero, mul_zero, add_zero]

/-- **The middle Heisenberg relation**:
`H(a, B) H(a', B') H(a, B)⁻¹ = H(a', B') Z(a' σa − a σa')`. -/
theorem suH_conj_suH (a B : F) (hab : B + σ B + σ a * a = 0) (a' B' : F)
    (hab' : B' + σ B' + σ a' * a' = 0) (c : traceZero σ) (hc : (c : F) = a' * σ a - a * σ a') :
    suH hσ hr heven a B hab * suH hσ hr heven a' B' hab' * (suH hσ hr heven a B hab)⁻¹ =
      suH hσ hr heven a' B' hab' * suZ hr c := by
  refine su_conj_of_unitaryRad (by omega) (coe_suH hσ hr heven a B hab)
    (coe_suH hσ hr heven a' B' hab') ?_ (suH_zero_apply hr a B) (suH_zero_apply hr a' B')
    (suH_rev_apply hr _) (suH_rev_apply hr _)
  rw [coe_suZ]
  congr 2
  simp only [add_dotProduct, single_dotProduct, Pi.single_eq_same, Pi.single_apply,
    (suMid_ne_rev_zero hr).symm, ↓reduceIte, mul_zero, add_zero, hc]
  ring

theorem suH_commute_suH (a B : F) (hab : B + σ B + σ a * a = 0) (a' B' : F)
    (hab' : B' + σ B' + σ a' * a' = 0) (h : a' * σ a = a * σ a') :
    suH hσ hr heven a B hab * suH hσ hr heven a' B' hab' =
      suH hσ hr heven a' B' hab' * suH hσ hr heven a B hab := by
  have key := suH_conj_suH hσ hr heven a B hab a' B' hab' 0 (by rw [h, sub_self]; rfl)
  rw [suZ_zero, mul_one] at key
  calc suH hσ hr heven a B hab * suH hσ hr heven a' B' hab' =
      suH hσ hr heven a B hab * suH hσ hr heven a' B' hab' * (suH hσ hr heven a B hab)⁻¹ *
        suH hσ hr heven a B hab := by group
    _ = suH hσ hr heven a' B' hab' * suH hσ hr heven a B hab := by rw [key]

end Relations

/-! ## The bound -/

/-- The long root elements are not central (the opposite long root element `1 + c E_{ω0}` does
not commute with `1 + c E_{0ω}`). -/
theorem suZ_not_mem_center {F : Type} [Field F] {σ : F ≃+* F} {r : ℕ} (hr : 2 ≤ r)
    (c : traceZero σ) (hc : (c : F) ≠ 0) : suZ hr c ∉ Subgroup.center (SU σ (r + 1)) := by
  intro hcen
  have h0 := zero_ne_rev_zero_of_pos (r := r) (by omega)
  have hZ := Subgroup.mem_center_iff.mp hcen
    (longRootHom σ (rev_zero_ne_rev_rev_zero (r := r) (by omega)) (Multiplicative.ofAdd c))
  have hm := congrArg (fun A : SU σ (r + 1) =>
    ((A : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) 0 0) hZ
  simp only [Subgroup.coe_mul, Units.val_mul, suZ, coe_longRootHom, longRootMatrix, Fin.rev_rev,
    toAdd_ofAdd, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply,
    h0.symm, and_false, and_true, ↓reduceIte, add_zero] at hm
  exact hc (mul_self_eq_zero.mp (by linear_combination -hm))

/-- A torus element scaling the long root group by the norm `g σ(g)`. -/
theorem exists_su_torus_conj_suZ {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    [CharP F p] (hF : Nat.card F = (p ^ f) ^ 2) {r : ℕ} (hr : 2 ≤ r) (g : Fˣ)
    (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    ∃ g₀ : SU (unitaryInvolution F p f) (r + 1), ∀ c c' : traceZero (unitaryInvolution F p f),
      (c' : F) = g * unitaryInvolution F p f g * c → g₀ * suZ hr c * g₀⁻¹ = suZ hr c' := by
  have hσq : ∀ c : F, unitaryInvolution F p f c = c ^ p ^ f := unitaryInvolution_apply F p f
  rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | h3
  · obtain ⟨D, hD⟩ := CFSGCorollary.TwistedA.exists_su_coe_eq_diagonal_three hF g hg
    have e2 : (Fin.rev 0 : Fin (2 + 1)) = 2 := rfl
    refine ⟨D, fun c c' hc => su_diagonal_conj_suZ hr hD ?_ c c' ?_⟩
    · rw [e2]
      exact Units.ne_zero _
    · rw [hc, e2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Units.val_inv_eq_inv_val, inv_inv, Units.val_pow_eq_pow_val, hσq]
      ring
  · have hn : 4 ≤ r + 1 := by omega
    have hb : (Fin.rev 0 : Fin (r + 1)) ≠
        (CFSG.LieType.Universal.Unitary.lowIdx ⟨(r + 1) / 2 - 1, by omega⟩ : Fin (r + 1)) := by
      rw [Ne, Fin.ext_iff, Fin.val_rev, CFSG.LieType.Universal.Unitary.val_lowIdx]
      simp only [Fin.val_zero]
      omega
    have ha : (CFSG.LieType.Universal.Unitary.lowIdx ⟨0, by omega⟩ : Fin (r + 1)) = 0 :=
      Fin.ext rfl
    have h0 := zero_ne_rev_zero_of_pos (r := r) (by omega)
    refine ⟨CFSGCorollary.TwistedA.torusElement hF hn (g : F), fun c c' hc =>
      su_diagonal_conj_suZ hr (CFSGCorollary.TwistedA.coe_torusElement hF hn g.ne_zero) ?_ c c'
        ?_⟩
    · rw [CFSG.LieType.Universal.Unitary.shortTorusFun, ha, ite_eq_right h0.symm,
        ite_eq_right hb, ite_eq_left rfl]
      exact inv_ne_zero ((map_ne_zero _).mpr g.ne_zero)
    · rw [hc, CFSG.LieType.Universal.Unitary.shortTorusFun,
        CFSG.LieType.Universal.Unitary.shortTorusFun, ha, ite_eq_left rfl, ite_eq_right h0.symm,
        ite_eq_right hb, ite_eq_left rfl, inv_inv]
      ring

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The degree bound for quotients of the special unitary group** (plan §4, row `²A_r`,
configuration (HT)): let `F` be a finite field with `q² = p^(2f)` elements,
`φ : SU σ (r + 1) →* X` (`r ≥ 2`, `σ c = c ^ q`) a homomorphism with central kernel, and
`π : L →* X` a central extension whose kernel has order prime to `p`. Every faithful
representation of `L` has dimension at least `(q − 1) q^(r − 1)`. -/
theorem sub_one_mul_pow_le_finrank_su_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    [CharP F p] (hF : Nat.card F = (p ^ f) ^ 2) {r : ℕ} (hr : 2 ≤ r) {X : Type*} [Group X]
    (φ : SU (unitaryInvolution F p f) (r + 1) →* X)
    (hφ : φ.ker ≤ Subgroup.center (SU (unitaryInvolution F p f) (r + 1)))
    {L : Type*} [Group L] [Finite L] {π : L →* X} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) :
    (p ^ f - 1) * (p ^ f) ^ (r - 1) ≤ finrank K W := by
  classical
  let σ : F ≃+* F := unitaryInvolution F p f
  have hσ : ∀ c : F, σ (σ c) = c := unitaryInvolution_involutive hF
  have hσq : ∀ c : F, σ c = c ^ p ^ f := unitaryInvolution_apply F p f
  have hr0 : 0 < r := by omega
  have h0 : (0 : Fin (r + 1)) ≠ Fin.rev 0 := zero_ne_rev_zero_of_pos hr0
  set q := p ^ f with hq
  have hq2 : 2 ≤ q := CFSGCorollary.TwistedA.two_le_pow_of_card hF
  -- a generator `g` of `Fˣ`; `ε = g` is not fixed by `σ`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hordg : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hF]
  have hσg : σ (g : F) = ((g ^ q : Fˣ) : F) := by rw [hσq, Units.val_pow_eq_pow_val]
  have hσε : σ (g : F) ≠ g := by
    intro h
    have h1 : g ^ q = g := Units.ext (by rw [← hσg, h])
    have h2 : g ^ (q - 1) = 1 := by
      have : g ^ (q - 1) * g = 1 * g := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), h1, one_mul]
      exact mul_right_cancel this
    have h3 := Nat.le_of_dvd (by omega) (hordg ▸ orderOf_dvd_of_pow_eq_one h2)
    have h4 : 2 * q ≤ q ^ 2 := by nlinarith
    omega
  set ε : F := (g : F) with hεdef
  have hε0 : ε ≠ 0 := g.ne_zero
  set δ : F := σ ε - ε with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hσε
  have hσδ : σ δ = -δ := by rw [hδ, map_sub, hσ]; ring
  -- the fixed field `F₀ = F_q` and the center `t ↦ Z(t δ)`
  set F₀ := unitaryFixedField σ with hF₀def
  have hfix : ∀ t : F₀, σ (t : F) = t := fun t => t.2
  have hzc : ∀ t : F₀, (t : F) * δ ∈ traceZero σ := fun t => by
    rw [mem_traceZero, map_mul, hfix, hσδ]
    ring
  let zc : F₀ → traceZero σ := fun t => ⟨(t : F) * δ, hzc t⟩
  have hzc_add : ∀ s t, zc (s + t) = zc s + zc t := fun s t =>
    Subtype.ext (by simp only [zc, Subfield.coe_add, AddSubgroup.coe_add, add_mul])
  -- the scalars of the low pairs
  have hκ₀ : (σ ε⁻¹ - ε⁻¹) / δ ∈ F₀ := by
    rw [mem_unitaryFixedField, map_div₀, map_sub, map_inv₀, map_inv₀, hσ, hσδ, hδ]
    field_simp
    ring
  set κ₀ : F₀ := ⟨(σ ε⁻¹ - ε⁻¹) / δ, hκ₀⟩ with hκ₀def
  have hκ₀0 : κ₀ ≠ 0 := by
    intro h
    have h' : ((σ ε⁻¹ - ε⁻¹) / δ : F) = 0 := congrArg Subtype.val h
    rw [div_eq_zero_iff, sub_eq_zero, map_inv₀] at h'
    rcases h' with h' | h'
    · exact hσε (inv_injective h')
    · exact hδ0 h'
  let aF : Fin 2 → F := ![1, ε]
  let bF : Fin 2 → F := ![ε⁻¹, 1]
  let κ : Fin 2 → F₀ := ![κ₀, 1]
  have hκ0 : ∀ j, κ j ≠ 0 := by
    intro j
    fin_cases j
    · exact hκ₀0
    · exact one_ne_zero
  have hab : ∀ j : Fin 2, (κ j : F) * δ = σ (aF j * bF j) - aF j * bF j := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · show (σ ε⁻¹ - ε⁻¹) / δ * δ = σ (1 * ε⁻¹) - 1 * ε⁻¹
      rw [one_mul, div_mul_cancel₀ _ hδ0]
    · show ((1 : F₀) : F) * δ = σ (ε * 1) - ε * 1
      rw [mul_one, OneMemClass.coe_one, one_mul]
  have hab' : ∀ j j' : Fin 2, j ≠ j' → aF j' * bF j = 1 := by
    intro j j' hjj'
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hjj'
    · simp [aF, bF, hε0]
    · simp [aF, bF]
    · exact absurd rfl hjj'
  -- the middle Heisenberg elements
  obtain ⟨w₀, hw₀⟩ := exists_add_unitaryInvolution_eq hF (a := (-1 : F))
    (by rw [map_neg, map_one])
  obtain ⟨w₁, hw₁⟩ := exists_add_unitaryInvolution_eq hF (a := -(σ ε * ε))
    (by rw [map_neg, map_mul, hσ, mul_comm])
  have habx : ∀ s : F₀, (s : F) ^ 2 * w₀ + σ ((s : F) ^ 2 * w₀) + σ (s : F) * (s : F) = 0 := by
    intro s
    rw [map_mul, map_pow, hfix]
    linear_combination (s : F) ^ 2 * hw₀
  have haby : ∀ t : F₀, (t : F) ^ 2 * w₁ + σ ((t : F) ^ 2 * w₁) +
      σ ((t : F) * ε) * ((t : F) * ε) = 0 := by
    intro t
    rw [map_mul, map_pow, map_mul, hfix]
    linear_combination (t : F) ^ 2 * hw₁
  have heven : ∀ j : Fin ((r + 1) % 2), r % 2 = 0 := fun j => by have := j.2; omega
  -- the data of the Heisenberg lemma
  let ι := (Fin ((r + 1) / 2 - 1) × Fin 2) ⊕ Fin ((r + 1) % 2)
  let z : F₀ → X := fun t => φ (suZ hr (zc t))
  let xS : ι → F₀ → SU σ (r + 1) := Sum.elim
    (fun ij s => suX hσ hr ij.1 ((s : F) * aF ij.2))
    (fun j s => suH hσ hr (heven j) (s : F) ((s : F) ^ 2 * w₀) (habx s))
  let yS : ι → F₀ → SU σ (r + 1) := Sum.elim
    (fun ij t => suY hσ hr ij.1 ((t : F) * bF ij.2))
    (fun j t => suH hσ hr (heven j) ((t : F) * ε) ((t : F) ^ 2 * w₁) (haby t))
  let β : ι → F₀ → F₀ →+ F₀ := Sum.elim
    (fun ij s => AddMonoidHom.mulLeft (s * κ ij.2)) (fun _ s => AddMonoidHom.mulLeft s)
  -- radical forms
  have hxR : ∀ i s, ∃ u v : Fin (r + 1) → F,
      ((xS i s : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u v ∧
        u 0 = 0 ∧ v (Fin.rev 0) = 0 := by
    rintro (⟨i, j⟩ | j) s
    · exact ⟨_, _, coe_suX hσ hr i _, suX_zero_apply i _, suX_rev_apply i _⟩
    · exact ⟨_, _, coe_suH hσ hr (heven j) _ _ (habx s), suH_zero_apply hr _ _,
        suH_rev_apply hr _⟩
  have hyR : ∀ i t, ∃ u v : Fin (r + 1) → F,
      ((yS i t : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u v ∧
        u 0 = 0 ∧ v (Fin.rev 0) = 0 := by
    rintro (⟨i, j⟩ | j) t
    · exact ⟨_, _, coe_suY hσ hr i _, suY_zero_apply i _, suY_rev_apply i _⟩
    · exact ⟨_, _, coe_suH hσ hr (heven j) _ _ (haby t), suH_zero_apply hr _ _,
        suH_rev_apply hr _⟩
  have hzR : ∀ t : F₀, ∃ u v : Fin (r + 1) → F,
      ((suZ hr (zc t) : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
        unitaryRad u v ∧ u 0 = 0 ∧ v (Fin.rev 0) = 0 := fun t =>
    ⟨_, _, coe_suZ hr _, by rw [Pi.single_apply, ite_eq_right h0], rfl⟩
  have hpR : ∀ A : SU σ (r + 1), (∃ u v : Fin (r + 1) → F,
      ((A : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) = unitaryRad u v ∧
        u 0 = 0 ∧ v (Fin.rev 0) = 0) → IsPElement p (φ A) := by
    rintro A ⟨u, v, hA, hu, hv⟩
    exact (isPElement_of_unitaryRad hr0 hA hu hv).map φ
  -- the torus element and its scalar `ν = g σ(g)` of order `q − 1`
  obtain ⟨g₀, hg₀⟩ := exists_su_torus_conj_suZ hF hr g hg
  have hνmem : ε * σ ε ∈ F₀ := by
    rw [mem_unitaryFixedField, map_mul, hσ, mul_comm]
  have hν0 : (⟨ε * σ ε, hνmem⟩ : F₀) ≠ 0 := by
    intro h
    have h' : ε * σ ε = 0 := congrArg Subtype.val h
    exact mul_ne_zero hε0 ((map_ne_zero σ).mpr hε0) h'
  set ν : F₀ˣ := Units.mk0 ⟨ε * σ ε, hνmem⟩ hν0 with hνdef
  have hνg : Units.map (F₀.subtype : F₀ →+* F).toMonoidHom ν = g ^ (q + 1) := by
    apply Units.ext
    simp only [hνdef, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Subfield.coe_subtype, Units.val_mk0, Units.val_pow_eq_pow_val]
    rw [hσg, Units.val_pow_eq_pow_val, ← pow_succ']
  have hνord : orderOf ν = q - 1 := by
    have hinj : Function.Injective (Units.map (F₀.subtype : F₀ →+* F).toMonoidHom) :=
      Units.map_injective (F₀.subtype : F₀ →+* F).injective
    rw [← orderOf_injective _ hinj ν, hνg, orderOf_pow' g (by omega), hordg]
    have hdvd : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      rw [sq, mul_comm (q - 1), ← Nat.mul_self_sub_mul_self_eq q 1, one_mul]
    rw [Nat.gcd_eq_right ⟨q - 1, by rw [hdvd, mul_comm]⟩, hdvd,
      Nat.mul_div_cancel _ (by omega)]
  have hzconj : ∀ t : F₀, φ g₀ * z t * (φ g₀)⁻¹ = z (ν * t) := by
    intro t
    simp only [z, ← map_inv, ← map_mul]
    rw [hg₀ (zc t) (zc (ν * t))]
    simp only [zc, hνdef, Units.val_mk0, Subfield.coe_mul]
    ring
  -- the Heisenberg lemma with a torus normalizing only the center
  have key := card_mul_prod_card_le_finrank_of_heisenberg_center_torus_of_cover hπ ρ hρ
    (M := fun _ : ι => F₀) (N := fun _ : ι => F₀) z (fun i s => φ (xS i s))
    (fun i t => φ (yS i t)) β (fun k : Fin (orderOf ν) => ((φ g₀) ^ (k : ℕ))⁻¹)
    (fun k => ((ν ^ (k : ℕ) : F₀ˣ) : F₀))
    (fun t => hpR _ (hzR t)) (fun i s => hpR _ (hxR i s)) (fun i t => hpR _ (hyR i t))
    (fun s t => by simp only [z, hzc_add, suZ_add, map_mul])
    (fun t i s => by
      obtain ⟨u, v, hA, hu, hv⟩ := hxR i s
      simp only [z, ← map_mul, suZ_commute hr hA hu hv])
    (fun i j s s' => by
      simp only [← map_mul]
      congr 1
      rcases i with ⟨i, a⟩ | i <;> rcases j with ⟨j, b⟩ | j
      · exact suX_commute_suX hσ hr i j _ _
      · exact (suH_commute_suX hσ hr (heven j) i _ _ (habx s') _).symm
      · exact suH_commute_suX hσ hr (heven i) j _ _ (habx s) _
      · refine suH_commute_suH hσ hr (heven i) _ _ (habx s) _ _ (habx s') ?_
        rw [hfix, hfix, mul_comm])
    (fun i t s => by
      obtain ⟨u, v, hA, hu, hv⟩ := hyR i t
      simp only [z, ← map_mul, suZ_commute hr hA hu hv])
    (fun i j t s hji => by
      simp only [← map_mul]
      congr 1
      rcases i with ⟨i, a⟩ | i <;> rcases j with ⟨j, b⟩ | j
      · by_cases hij : j = i
        · subst hij
          have hab2 : b ≠ a := fun h => hji (by rw [h])
          refine suY_commute_suX_of_fixed hσ hr j _ _ ?_
          rw [show (s : F) * aF a * ((t : F) * bF b) = s * t * (aF a * bF b) by ring,
            hab' b a hab2, mul_one, map_mul, hfix, hfix]
        · exact suY_commute_suX hσ hr hij _ _
      · exact suH_commute_suX hσ hr (heven j) i _ _ (haby t) _
      · exact suY_commute_suH hσ hr (heven i) j _ _ _ (habx s)
      · exact absurd (congrArg Sum.inr (Fin.ext (by have := i.2; have := j.2; omega))) hji)
    (fun i t s => by
      simp only [z, ← map_inv, ← map_mul]
      congr 1
      rcases i with ⟨i, j⟩ | j
      · refine suY_conj_suX hσ hr i _ _ _ ?_
        simp only [zc, β, Sum.elim_inl, AddMonoidHom.coe_mulLeft, Subfield.coe_mul]
        rw [show (s : F) * aF j * ((t : F) * bF j) = s * t * (aF j * bF j) by ring, map_mul,
          map_mul, hfix, hfix]
        linear_combination (s : F) * t * hab j
      · refine suH_conj_suH hσ hr (heven j) _ _ (haby t) _ _ (habx s) _ ?_
        simp only [zc, β, Sum.elim_inr, AddMonoidHom.coe_mulLeft, Subfield.coe_mul, hδ]
        rw [map_mul, hfix, hfix]
        ring)
    (fun i t ht a => by
      rcases i with ⟨i, j⟩ | j
      · refine ⟨a * (κ j * t)⁻¹, ?_⟩
        simp only [β, Sum.elim_inl, AddMonoidHom.coe_mulLeft]
        field_simp [hκ0 j, ht]
      · refine ⟨a * t⁻¹, ?_⟩
        simp only [β, Sum.elim_inr, AddMonoidHom.coe_mulLeft]
        field_simp [ht])
    (fun i j hij => Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 (Units.ext hij)))
    (fun k t => by
      rw [inv_inv]
      exact pow_mul_mul_inv_pow_eq_of_conj hzconj k t)
    (t₀ := 1) (by
      intro h1
      refine suZ_not_mem_center hr (zc 1) ?_ (hφ (MonoidHom.mem_ker.mpr h1))
      simp only [zc, OneMemClass.coe_one, one_mul]
      exact hδ0)
  -- counting
  have hF₀card : q ≤ Nat.card F₀ := by
    have h1 : orderOf ν ≤ Nat.card F₀ˣ := orderOf_le_card
    rw [hνord, Nat.card_units] at h1
    omega
  have hcardι : Fintype.card ι = (r + 1) / 2 - 1 + ((r + 1) / 2 - 1) + (r + 1) % 2 := by
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hexp : (r + 1) / 2 - 1 + ((r + 1) / 2 - 1) + (r + 1) % 2 = r - 1 := by omega
  rw [Finset.prod_const, Finset.card_univ, hcardι, hexp, Nat.card_eq_fintype_card,
    Fintype.card_fin, hνord] at key
  calc (q - 1) * q ^ (r - 1) ≤ (q - 1) * Nat.card F₀ ^ (r - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF₀card _)
    _ ≤ finrank K W := key

/-! ## The catalog groups `twistedA r q` -/

/-- **The bound for the catalog group `²A_r(q)`** and its central extensions of order prime to
`p`: the cover `SU σ (r + 1) → SU σ (r + 1) ⧸ Z → PSU_{r+1}(q) ≃ twistedA r q`
(`centerQuotientEquivStatedProj`, `typeTwistedAGroupEquivStatedProj`) has central kernel. -/
theorem degTwistedA_le_finrank_of_coprimeCentralExt [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid)
    {L : Type*} [Group L] [Finite L] {π : L →* (CFSGIndex.lie ⟨.twistedA r q, hv⟩).Group}
    (hπ : IsCoprimeCentralExt π q.p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) :
    degTwistedA r q.card ≤ finrank K W := by
  have hc : ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ = q.p :=
    LieTypeIndex.characteristic_twistedA r q
  have hfe : ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩ = q.exponent :=
    LieTypeIndex.fieldExponent_twistedA r q
  have hrange := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  simp only at hrange
  have hfe0 : 0 < ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩ := by
    rw [hfe]
    exact q.exponent_pos
  have hcard : Nat.card (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩)
      (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩)) =
      (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ ^
        ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩) ^ 2 := by
    rw [GaloisField.card _ _ (by omega), ← pow_mul, mul_comm]
  have hn : 3 ≤ r + 1 := by omega
  have hnq : (r + 1, ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ ^
      ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩) ≠ (3, 2) := by
    intro h
    simp only [Prod.mk.injEq] at h
    have h3 := hrange.2 (by omega)
    rw [PrimePower.card_def, ← hc, ← hfe] at h3
    omega
  have hZ := (isQuasisimple_statedSU_of_card hcard hn hnq).2
  let e := centerQuotientEquivStatedProj hcard hZ
  let e2 := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj r q hv
  let φ := e2.symm.toMonoidHom.comp (e.toMonoidHom.comp (QuotientGroup.mk' _))
  have hφ : φ.ker ≤ Subgroup.center _ := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
    exact hx
  have hπ' : IsCoprimeCentralExt π (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩) := by
    rw [hc]
    exact hπ
  have key := sub_one_mul_pow_le_finrank_su_of_cover hcard (by omega : 2 ≤ r) φ hφ hπ' ρ hρ
  rw [hc, hfe, ← PrimePower.card_def] at key
  rw [degTwistedA, mul_comm]
  exact key

/-- **`DegreeBound` for the unitary groups `²A_r(q) = PSU_{r+1}(q)`** (plan §4, row `²A_r`), for
every valid index other than `U₄(2)`, `U₄(3)`, `U₆(2)`: every faithful irreducible complex
representation of every finite perfect central extension of the catalog group has dimension at
least `degTwistedA r q = q^(r−1) (q − 1)`. -/
theorem degreeBound_twistedA_all (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid)
    (h42 : ¬(r = 3 ∧ q.card = 2)) (h43 : ¬(r = 3 ∧ q.card = 3)) (h62 : ¬(r = 5 ∧ q.card = 2)) :
    DegreeBound (CFSGIndex.lie ⟨.twistedA r q, hv⟩).Group (degTwistedA r q.card) :=
  degreeBound_of_coprime_hopfMultiplier (coprime_natCard_hopfMultiplier_twistedA r q hv h42 h43 h62)
    fun _ _ _ _ hπ _ _ _ _ ρ hρ => degTwistedA_le_finrank_of_coprimeCentralExt r q hv hπ ρ hρ

/-- **`²A_r(q)`, central extensions with kernel of order prime to `p`**, for every valid index
(for `U₄(2)`, `U₄(3)`, `U₆(2)` these are the covers of plan §5 that the family argument
handles): every faithful complex representation has dimension at least `degTwistedA r q`. -/
theorem le_finrank_twistedA_of_coprime_ker (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) {L : Type} [Group L] [Finite L]
    (π : L →* (CFSGIndex.lie ⟨.twistedA r q, hv⟩).Group) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : degTwistedA r q.card ≤ finrank ℂ W :=
  degTwistedA_le_finrank_of_coprimeCentralExt r q hv ⟨hπ, hker, hcop⟩ ρ hρ

end ShortestVectorLIP.Degree
