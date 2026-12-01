import Mathlib
import ShortestVectorLIP.ShrunkSubspace.WongBounds
import ShortestVectorLIP.ShrunkSubspace.IQS.Minors

/-!
# The pencil lemma: a Wong path out of the image increases the rank ([IQS18] Thm. 5.1)

In the proof of [IQS18] Thm. 5.1 (p. 14–15; [IQS17] Algorithm 2, lines 13–25) a matrix `A'` and a matrix `C'` of a
blow-up carry vectors `w₁, …, w_ℓ` with

  `A' w₁ = 0`, `A' w_{j+1} = C' w_j` (`1 ≤ j < ℓ`), `C' w_ℓ ∉ im A'`.

The papers conclude with [IQS18] Fact 1.4 (= [IQS17] Fact 2.2 = [IKQS15] Fact 11, attributed to Atkinson–Stephens and to
Kronecker–Weierstrass theory, none of which we have) that `A'` is not of maximal rank in `⟨A', C'⟩`, and then search
`λ` among `rk A' + 2` scalars. Only the direction "the second Wong sequence leaves `im A'` ⇒ `A'` is not of maximal
rank" is used. We prove it directly, by the argument of `M8-S0.md` §3:

* `pencil_mulVec_pencilVec`: with `x(t) = Σ_{j<ℓ} (−t)^j w_j` (indices from `0` here),
  `(A' + t C') x(t) = −(−t)^ℓ C' w_ℓ`, a telescoping sum.
* `rank_lt_rank_pencil`: over the field of fractions of `K[t]` the pencil `A' + t C'` has rank `> rk A'`. Otherwise its
  rank is `r' = rk A'`, a maximal nonsingular minor `A'[I, J]` of `A'` stays nonsingular in the pencil, and the rank
  factorization through that minor (`submatrix_mul_adjugate_mul_submatrix`) applied to `x(t)` gives, after cancelling
  `t^ℓ` and setting `t = 0`, `det(A'[I, J]) C' w_ℓ = A'[:, J] adj(A'[I, J]) (C' w_ℓ)[I] ∈ im A'`, a contradiction.
* `exists_mem_rank_add_smul_gt` ([IQS18] p. 15, "running over all elements of a subset of F of size rdd' + 2"): every
  finset `S` of more than `rk A' + 1` scalars contains `λ` with `rk (A' + λ C') > rk A'`, because an
  `(r' + 1)`-minor of the pencil is a nonzero polynomial of degree at most `r' + 1`.
* `findLambda`, `findLambda_spec`: the search for `λ` as a computable function, given a rank function.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module Polynomial

section Pencil

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

/-- The coordinatewise embedding `Kⁿ → K[t]ⁿ` of constant vectors. -/
noncomputable def liftPolyVec (v : n → K) : n → K[X] := fun i => Polynomial.C (v i)

/-- The pencil `A + t C` as a matrix over `K[t]`. -/
noncomputable def pencilMatrix (A C : Matrix m n K) : Matrix m n K[X] :=
  A.map Polynomial.C + (X : K[X]) • C.map Polynomial.C

/-- The vector `x(t) = Σ_{j<k} (−t)^j w_j` of the telescoping identity. -/
noncomputable def pencilVec (w : ℕ → n → K) (k : ℕ) : n → K[X] :=
  ∑ j ∈ Finset.range k, (-(X : K[X])) ^ j • liftPolyVec (w j)

omit [Fintype n] in
theorem liftPolyVec_zero : liftPolyVec (0 : n → K) = 0 := by
  funext i
  simp [liftPolyVec]

omit [Fintype m] in
/-- `(A + t C) v = A v + t C v` for a constant vector `v`. -/
theorem pencilMatrix_mulVec_liftPolyVec (A C : Matrix m n K) (v : n → K) :
    pencilMatrix A C *ᵥ liftPolyVec v = liftPolyVec (A *ᵥ v) + (X : K[X]) • liftPolyVec (C *ᵥ v) := by
  have h : ∀ M : Matrix m n K, M.map Polynomial.C *ᵥ liftPolyVec v = liftPolyVec (M *ᵥ v) := by
    intro M
    funext i
    exact (RingHom.map_mulVec Polynomial.C M v i).symm
  rw [pencilMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, h, h]

omit [Fintype m] in
/-- **The telescoping identity** `(A + t C) x_k(t) = −(−t)^k C w_{k−1}` for `1 ≤ k ≤ ℓ`, if `A w₀ = 0` and
`A w_{j+1} = C w_j` for `j + 1 < ℓ`. -/
theorem pencil_mulVec_pencilVec (A C : Matrix m n K) {ℓ : ℕ} (w : ℕ → n → K) (h0 : A *ᵥ w 0 = 0)
    (hstep : ∀ j, j + 1 < ℓ → A *ᵥ w (j + 1) = C *ᵥ w j) :
    ∀ k, k + 1 ≤ ℓ → pencilMatrix A C *ᵥ pencilVec w (k + 1) =
      -(-(X : K[X])) ^ (k + 1) • liftPolyVec (C *ᵥ w k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pencilVec, Finset.sum_range_one, pow_zero, one_smul, pencilMatrix_mulVec_liftPolyVec, h0,
      liftPolyVec_zero, zero_add, zero_add, pow_one, neg_neg]
  | succ k ih =>
    intro hk
    rw [pencilVec, Finset.sum_range_succ, ← pencilVec, Matrix.mulVec_add, Matrix.mulVec_smul, ih (by omega),
      pencilMatrix_mulVec_liftPolyVec, hstep k (by omega)]
    module

omit [Fintype m] in
/-- A ring homomorphism applied coordinatewise commutes with `mulVec`. -/
theorem ringHom_comp_mulVec_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {p : Type*} (M : Matrix p n R)
    (v : n → R) : ⇑f ∘ (M *ᵥ v) = M.map f *ᵥ (⇑f ∘ v) :=
  funext fun i => RingHom.map_mulVec f M v i

omit [Fintype m] [Fintype n] in
/-- Evaluating the pencil at `t = λ` gives `A + λ C`. -/
theorem pencilMatrix_map_eval (A C : Matrix m n K) (c : K) :
    (pencilMatrix A C).map (Polynomial.evalRingHom c) = A + c • C := by
  ext i j
  simp only [pencilMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- **The pencil lemma** (replacing [IQS18] Fact 1.4 in the proof of [IQS18] Thm. 5.1). If `A w₀ = 0`,
`A w_{j+1} = C w_j` for `j + 1 < ℓ`, and `C w_{ℓ−1} ∉ im A`, then the pencil `A + t C` has rank larger than `rk A`
over the field of fractions of `K[t]`. -/
theorem rank_lt_rank_pencil (A C : Matrix m n K) {ℓ : ℕ} (w : ℕ → n → K) (hℓ : 0 < ℓ) (h0 : A *ᵥ w 0 = 0)
    (hstep : ∀ j, j + 1 < ℓ → A *ᵥ w (j + 1) = C *ᵥ w j)
    (hlast : C *ᵥ w (ℓ - 1) ∉ LinearMap.range A.mulVecLin) :
    A.rank < ((pencilMatrix A C).map (algebraMap K[X] (FractionRing K[X]))).rank := by
  classical
  set P := pencilMatrix A C with hPdef
  set φ := algebraMap K[X] (FractionRing K[X]) with hφdef
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] (FractionRing K[X])
  set ψ := Polynomial.evalRingHom (0 : K) with hψdef
  have hPψ : P.map ψ = A := by rw [pencilMatrix_map_eval, zero_smul, add_zero]
  obtain ⟨I, J, hIJ⟩ := exists_submatrix_det_ne_zero A
  -- the minor `A[I, J]` stays nonsingular in the pencil
  have hPIJ : (P.submatrix I J).det ≠ 0 := by
    intro h
    apply hIJ
    have e : ψ (P.submatrix I J).det = (A.submatrix I J).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hPψ]
    rw [← e, h, map_zero]
  have hdetφ : ((P.map φ).submatrix I J).det ≠ 0 := by
    have e : φ (P.submatrix I J).det = ((P.map φ).submatrix I J).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    rw [← e]
    exact fun h0 => hPIJ (hφ (h0.trans (map_zero φ).symm))
  by_contra hcon
  have hle : (P.map φ).rank ≤ A.rank := not_lt.mp hcon
  have hge : A.rank ≤ (P.map φ).rank := by
    simpa using le_rank_of_submatrix_det_ne_zero (P.map φ) I J hdetφ
  have hr : (P.map φ).rank = A.rank := le_antisymm hle hge
  -- the rank factorization over the field of fractions, pulled back to `K[t]`
  have key := submatrix_mul_adjugate_mul_submatrix (P.map φ) I J hr hdetφ
  have key' : P.submatrix id J * (P.submatrix I J).adjugate * P.submatrix I id = (P.submatrix I J).det • P := by
    apply Matrix.map_injective hφ
    dsimp only
    have e1 : (P.map φ).submatrix id J = (P.submatrix id J).map φ := Matrix.submatrix_map _ _ _ _
    have e2 : (P.map φ).submatrix I J = (P.submatrix I J).map φ := Matrix.submatrix_map _ _ _ _
    have e3 : (P.map φ).submatrix I id = (P.submatrix I id).map φ := Matrix.submatrix_map _ _ _ _
    have e4 : ((P.submatrix I J).map φ).adjugate = (P.submatrix I J).adjugate.map φ := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
    have e5 : ((P.submatrix I J).map φ).det = φ (P.submatrix I J).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [e1, e2, e3, e4, e5, ← Matrix.map_mul, ← Matrix.map_mul] at key
    rw [key]
    ext i j
    simp
  -- apply it to `x(t)`, cancel `t^ℓ`, and set `t = 0`
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hx := pencil_mulVec_pencilVec A C w h0 hstep k le_rfl
  rw [Nat.add_sub_cancel] at hlast
  set b := C *ᵥ w k with hb
  set c : K[X] := -(-(X : K[X])) ^ (k + 1) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, neg_ne_zero]
    exact pow_ne_zero _ (neg_ne_zero.mpr Polynomial.X_ne_zero)
  have hv := congrArg (fun M => M *ᵥ pencilVec w (k + 1)) key'
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hx] at hv
  have hI : P.submatrix I id *ᵥ pencilVec w (k + 1) = c • fun t => liftPolyVec b (I t) := by
    have e : P.submatrix I id *ᵥ pencilVec w (k + 1) = fun t => (P *ᵥ pencilVec w (k + 1)) (I t) := rfl
    rw [e, hx]
    rfl
  rw [hI, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm] at hv
  have hv' := smul_right_injective (m → K[X]) hc0 hv
  have hu : ⇑ψ ∘ (fun t => liftPolyVec b (I t)) = fun t => b (I t) := by
    funext t
    simp [hψdef, liftPolyVec]
  have hPJ : (P.submatrix id J).map ψ = A.submatrix id J := by rw [← Matrix.submatrix_map, hPψ]
  have hadj : (P.submatrix I J).adjugate.map ψ = (A.submatrix I J).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hPψ]
  have hdet : ψ (P.submatrix I J).det = (A.submatrix I J).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hPψ]
  have hev := congrArg (fun v => ⇑ψ ∘ v) hv'
  rw [ringHom_comp_mulVec_eq, ringHom_comp_mulVec_eq, hPJ, hadj, hu] at hev
  have hrhs : ⇑ψ ∘ ((P.submatrix I J).det • liftPolyVec b) = (A.submatrix I J).det • b := by
    funext i
    change ψ ((P.submatrix I J).det * liftPolyVec b i) = (A.submatrix I J).det * b i
    rw [map_mul, hdet]
    simp [liftPolyVec, hψdef]
  rw [hrhs] at hev
  apply hlast
  have hmem : (A.submatrix I J).det • b ∈ LinearMap.range A.mulVecLin := by
    rw [← hev]
    exact range_submatrix_cols_le A J ⟨_, rfl⟩
  have h2 := Submodule.smul_mem _ ((A.submatrix I J).det)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hIJ, one_smul] at h2

/-- **The search set for `λ`** ([IQS18] p. 15, "running over all elements of a subset of F of size rdd' + 2"): under
the hypotheses of the pencil lemma, every finset `S` of more than `rk A + 1` scalars contains `λ` with
`rk (A + λ C) > rk A`. An `(rk A + 1)`-minor of the pencil is a nonzero polynomial of degree at most `rk A + 1`. -/
theorem exists_mem_rank_add_smul_gt (A C : Matrix m n K) {ℓ : ℕ} (w : ℕ → n → K) (hℓ : 0 < ℓ)
    (h0 : A *ᵥ w 0 = 0) (hstep : ∀ j, j + 1 < ℓ → A *ᵥ w (j + 1) = C *ᵥ w j)
    (hlast : C *ᵥ w (ℓ - 1) ∉ LinearMap.range A.mulVecLin) (S : Finset K) (hS : A.rank + 1 < S.card) :
    ∃ c ∈ S, A.rank < (A + c • C).rank := by
  classical
  have h := rank_lt_rank_pencil A C w hℓ h0 hstep hlast
  obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero_of_le_rank _ (Nat.succ_le_of_lt h)
  set P := pencilMatrix A C with hPdef
  set D := (P.submatrix f g).det with hDdef
  have hD : D ≠ 0 := by
    intro h0'
    apply hfg
    have e : algebraMap K[X] (FractionRing K[X]) D =
        ((P.map (algebraMap K[X] (FractionRing K[X]))).submatrix f g).det := by
      rw [hDdef, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    rw [← e, h0', map_zero]
  have hdeg : D.natDegree ≤ A.rank + 1 := by
    have e : P.submatrix f g =
        (X : K[X]) • (C.submatrix f g).map Polynomial.C + (A.submatrix f g).map Polynomial.C := by
      ext i j
      simp only [hPdef, pencilMatrix, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      exact add_comm _ _
    have h1 := Polynomial.natDegree_det_X_add_C_le (C.submatrix f g) (A.submatrix f g)
    rw [Fintype.card_fin, ← e] at h1
    exact h1
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  apply hD
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D S (fun c hc => ?_) (by omega)
  by_contra hDc
  have e : D.eval c = ((A + c • C).submatrix f g).det := by
    rw [← Polynomial.coe_evalRingHom, hDdef, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
      pencilMatrix_map_eval]
  have hr := le_rank_of_submatrix_det_ne_zero (A + c • C) f g (by rw [← e]; exact hDc)
  have := hne c hc
  omega

omit [Fintype m] [Fintype n] in
/-- The search for `λ` ([IQS17] Algorithm 2, line 24; [IQS18] p. 15): the first `λ` of the list `S` with
`rk (A + λ C) > r`, for a rank function `rk`. Computable whenever `rk` is. -/
def findLambda (rk : Matrix m n K → ℕ) (A C : Matrix m n K) (r : ℕ) (S : List K) : Option K :=
  S.find? fun c => decide (r < rk (A + c • C))

/-- Correctness of the search for `λ`: under the hypotheses of the pencil lemma, with a correct rank function and a
list of more than `rk A + 1` distinct scalars, `findLambda` returns some `λ ∈ S` with `rk (A + λ C) > rk A`. -/
theorem findLambda_spec (rk : Matrix m n K → ℕ) (hrk : ∀ M, rk M = M.rank) (A C : Matrix m n K) {ℓ : ℕ}
    (w : ℕ → n → K) (hℓ : 0 < ℓ) (h0 : A *ᵥ w 0 = 0) (hstep : ∀ j, j + 1 < ℓ → A *ᵥ w (j + 1) = C *ᵥ w j)
    (hlast : C *ᵥ w (ℓ - 1) ∉ LinearMap.range A.mulVecLin) (S : List K) [DecidableEq K]
    (hS : A.rank + 1 < S.toFinset.card) :
    ∃ c, findLambda rk A C A.rank S = some c ∧ c ∈ S ∧ A.rank < (A + c • C).rank := by
  obtain ⟨c, hc, hgt⟩ := exists_mem_rank_add_smul_gt A C w hℓ h0 hstep hlast S.toFinset hS
  cases hfind : findLambda rk A C A.rank S with
  | none =>
    rw [findLambda, List.find?_eq_none] at hfind
    have := hfind c (List.mem_toFinset.mp hc)
    rw [hrk] at this
    simp only [decide_eq_true_eq] at this
    exact absurd hgt this
  | some c' =>
    refine ⟨c', rfl, List.mem_of_find?_eq_some hfind, ?_⟩
    have := List.find?_some hfind
    rw [hrk] at this
    simpa using this

end Pencil

end ShortestVectorLIP.ShrunkSubspace
