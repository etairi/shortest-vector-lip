import SingleExponentialLIP.Algorithm.MatrixGroups
import SingleExponentialLIP.Algorithm.PermGroups

/-!
# Transporting ordered tuples by 2-adic lifting (Section 4, Lemma 11)

Section 4 of the paper fixes a lattice `M` of rank `d` with a basis and its positive definite
rational Gram matrix `Q`. Group elements are matrices `g ∈ GL_d(ℤ)` with `gᵀ Q g = Q`
(`IsQIsometry Q g`), acting on column vectors. **Lemma 11** computes the transporter
`{u ∈ a⟨H⟩ : u xⱼ = yⱼ for all j}` of two tuples of rational vectors as a compact coset. The proof
intersects with one vector equation at a time. For one equation `u x = y` with integer vectors it
lifts modulo powers of two: with `[v]ᵢ = v mod 2ⁱM`, it maintains

  `aᵢ ⟨Hᵢ⟩ = {u ∈ a⟨H⟩ : [u x]ᵢ = [y]ᵢ}`,   `⟨Hᵢ⟩ = ⟨H⟩ ∩ Stab([x]ᵢ)`.

The lifts of `[x]ᵢ` to `M/2^{i+1}M` are the `2^d` classes `[x + 2ⁱ m]_{i+1}`, `m ∈ {0,1}^d`, and
`Hᵢ` permutes them. One orbit search for `[aᵢ⁻¹ y]_{i+1}` from `[x]_{i+1}` either shows that the
transporter is empty or gives `hᵢ ∈ ⟨Hᵢ⟩` with `[hᵢ x]_{i+1} = [aᵢ⁻¹ y]_{i+1}`, and then
`a_{i+1} = aᵢ hᵢ`, `H_{i+1} = (Hᵢ)_{[x]_{i+1}}`. Once `2ⁱ > 2B` for a bound `B` on `‖y‖_∞` and on
`‖g x‖_∞` over all isometries `g` (from Eq. (20)), congruence implies equality.

All functions are computable Level-F code; proofs are classical. Permutation-group work goes
through the faithful action on `M/3M` combined with the action on the lifts, on
`Fin (3^d + 2^d) = (M/3M) ⊔ lifts` (`combinedPermFun`), as in the convention of Section 4.

## Main definitions

In namespace `TwoAdic`:

* `VecModEq n v w`: `[v] = [w]` in `M/nM`; `modStab n x`: the stabilizer of `[x] ∈ M/nM`.
* Lift sets: `lift i x k` (`k : Fin (2^d)`) is the representative `x + 2ⁱ m`, reduced modulo
  `2^{i+1}`, of the `k`-th lift of `[x]ᵢ`, where `m ∈ {0,1}^d` are the binary digits of `k`. The
  lift index `idx i x v = (v - x)/2ⁱ mod 2` of `v ≡ x (mod 2ⁱ)` numbers its lift
  (`vecModEq_lift_iff`, `lift_vecModEq_lift_iff`).
* The action on the lifts: `aff i x g` is the affine permutation `m ↦ (g x - x)/2ⁱ + ḡ m` of
  `(ℤ/2)^d` (`ḡ = g mod 2`) and `perm i x g` the permutation of `Fin (2^d)`; for
  `g ∈ Stab([x]ᵢ)` it is the matrix action on the lifts modulo `2^{i+1}`
  (`mulVec_lift_vecModEq`, `idx_mulVec`), multiplicative on `Stab([x]ᵢ)` (`perm_mul`, `permHom`).
  `comb i x g` is the combined permutation of `Fin (3^d + 2^d) = (M/3M) ⊔ lifts`, and `pt i x v` the
  point of the lift `[v]_{i+1}`.
* `step O i x y a H`: one lifting step: `search` (orbit traversal from `[x]_{i+1}`, looking for
  `[a⁻¹ y]_{i+1}`), the representative `a hᵢ` with `hᵢ` the found program evaluated on the matrix
  generators, and `stabGens` (`pstab` on the combined action, programs evaluated on the matrix
  generators, pruned with `matMem`, `pruneStep_permOf3`). `iter` runs `n` steps.
* `bound Q x y`: the integral bound `B` from Eq. (20) (`entryBound`), and `steps B = Nat.size B + 1`
  the number of steps: `2B < 2^(steps B)`, and for `B ≥ 1` every step `i` has `2ⁱ ≤ 2B`.
* `intBound Q x y`: the bound of `bound_le_of_int` for the integral matrix `qInt Q = qDen Q • Q`
  (`qDen` the lcm of the denominators), `max Y (d · (d! · max(M, 1)^d · M · X))` with
  `M = qMax Q`, `X = vecMax x`, `Y = vecMax y`; it is at least `bound Q x y`
  (`bound_le_intBound`), so `steps (intBound Q x y)` steps suffice
  (`two_mul_bound_lt_two_pow_steps`). Every quantity in it is computable with integer
  arithmetic.
* `stepCalls`, `iterCalls`: oracle calls, mirroring the recursion.

In namespace `SingleExponentialLIP.Algorithm`:

* `vecTransporter O Q a H x y`: one equation `u x = y` with integer vectors, by
  `steps (intBound Q x y)` lifting steps.
* `tupleTransporter O Q a H xs ys`: the equations `u xⱼ = yⱼ` for lists of rational vectors,
  clearing a common denominator in each equation (`eqDen`, `clearDen`) and intersecting in order.
* `vecTransporterCalls`, `tupleTransporterCalls`: their oracle calls.

## Main results

* `TwoAdic.step_spec`: the invariant step of the proof of Lemma 11 (`TwoAdic.Invariant`).
* `TwoAdic.eq_of_vecModEq`: congruence modulo `2ⁿ > 2B` implies equality.
* `vecTransporter_eq_none_iff`, `vecTransporter_eq_some`: correctness for one equation;
  `closure_of_vecTransporter_eq_some`: the output generates the stabilizer of `x` in `⟨H⟩`.
* `tupleTransporter_eq_none_iff`, `tupleTransporter_eq_some`,
  `closure_of_tupleTransporter_eq_some`: correctness for tuples.
* Bounds: `TwoAdic.steps_le_log` (`steps B ≤ log₂ B + 2`), `TwoAdic.bound_le_of_int` (`B` from
  integral data of `Q`, `x`, `y`, via the heights `TwoAdic.entryBound_le_of_int`);
  generator counts `length_of_vecTransporter_eq_some` (`≤ log₂ 3^(d²)`),
  `length_of_vecTransporter_eq_some_le_card` (`≤ log₂ |⟨H⟩|`), `TwoAdic.log_three_pow_le_real`
  (`log₂ 3^(d²) ≤ d² log₂ 3`), `length_of_tupleTransporter_eq_some`; oracle calls
  `TwoAdic.stepCalls_le` (from `pstabCalls_le`, on the domain of size `3^d + 2^d`),
  `vecTransporterCalls_le`, `tupleTransporterCalls_le`; the orbit traversal
  `TwoAdic.length_orbitTransversal_le`.
-/

namespace SingleExponentialLIP.Algorithm

open Matrix Pointwise

variable {d : ℕ}

namespace TwoAdic

/-! ### Congruences of integer vectors -/

/-- Congruence of integer vectors modulo `n`, coordinatewise: `[v] = [w]` in `M/nM`. -/
def VecModEq (n : ℤ) (v w : Fin d → ℤ) : Prop :=
  ∀ j, v j ≡ w j [ZMOD n]

namespace VecModEq

variable {n m : ℤ} {u v w : Fin d → ℤ}

/-- Reflexivity. -/
protected theorem refl (v : Fin d → ℤ) : VecModEq n v v := fun _ => Int.ModEq.refl _

/-- Symmetry. -/
protected theorem symm (h : VecModEq n v w) : VecModEq n w v := fun j => (h j).symm

/-- Transitivity. -/
protected theorem trans (h₁ : VecModEq n u v) (h₂ : VecModEq n v w) : VecModEq n u w :=
  fun j => (h₁ j).trans (h₂ j)

/-- A congruence modulo `n` holds modulo every divisor of `n`. -/
theorem of_dvd (hmn : m ∣ n) (h : VecModEq n v w) : VecModEq m v w := fun j => (h j).of_dvd hmn

/-- Integer matrices preserve congruences. -/
theorem mulVec (A : Matrix (Fin d) (Fin d) ℤ) (h : VecModEq n v w) :
    VecModEq n (A *ᵥ v) (A *ᵥ w) := by
  intro j
  rw [Int.modEq_iff_dvd]
  have e : (A *ᵥ w) j - (A *ᵥ v) j = ∑ k, A j k * (w k - v k) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (Int.modEq_iff_dvd.1 (h k)) _

end VecModEq

/-- Every congruence holds modulo `1`. -/
theorem vecModEq_one (v w : Fin d → ℤ) : VecModEq 1 v w := fun _ => Int.modEq_one

/-- Congruence modulo `0` is equality. -/
theorem vecModEq_zero_iff {v w : Fin d → ℤ} : VecModEq 0 v w ↔ v = w := by
  simp only [VecModEq, Int.ModEq, Int.emod_zero, funext_iff]

/-- A matrix of `GL_d(ℤ)` moves to the other side of a congruence as its inverse. -/
theorem vecModEq_mulVec_iff {n : ℤ} (a : GL (Fin d) ℤ) {v w : Fin d → ℤ} :
    VecModEq n (a.1 *ᵥ v) w ↔ VecModEq n v (a⁻¹.1 *ᵥ w) := by
  constructor
  · intro h
    have h' := h.mulVec a⁻¹.1
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at h'
  · intro h
    have h' := h.mulVec a.1
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h'

/-- The stabilizer of the class `[x] ∈ M/nM` in `GL_d(ℤ)` acting on column vectors. -/
def modStab (n : ℤ) (x : Fin d → ℤ) : Subgroup (GL (Fin d) ℤ) where
  carrier := {g | VecModEq n (g.1 *ᵥ x) x}
  one_mem' := by
    show VecModEq n ((1 : GL (Fin d) ℤ).1 *ᵥ x) x
    rw [Units.val_one, Matrix.one_mulVec]
    exact VecModEq.refl x
  mul_mem' := by
    intro g h hg hh
    show VecModEq n ((g * h).1 *ᵥ x) x
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    exact (VecModEq.mulVec g.1 hh).trans hg
  inv_mem' := by
    intro g hg
    show VecModEq n (g⁻¹.1 *ᵥ x) x
    exact ((vecModEq_mulVec_iff g).1 hg).symm

/-- Membership in `modStab n x`. -/
theorem mem_modStab {n : ℤ} {x : Fin d → ℤ} {g : GL (Fin d) ℤ} :
    g ∈ modStab n x ↔ VecModEq n (g.1 *ᵥ x) x :=
  Iff.rfl

/-- The stabilizer modulo `n` lies in the stabilizer modulo every divisor of `n`. -/
theorem modStab_le_of_dvd {m n : ℤ} (hmn : m ∣ n) (x : Fin d → ℤ) :
    modStab n x ≤ modStab m x := fun _ hg => VecModEq.of_dvd hmn hg

/-- Modulo `1` everything is stabilized. -/
theorem modStab_one (x : Fin d → ℤ) : modStab 1 x = ⊤ :=
  eq_top_iff.2 fun _ _ => vecModEq_one _ _

/-! ### Lifts of `[x]ᵢ` and their indices -/

/-- The residue vectors `(ℤ/2)^d`, numbered by their binary digits. -/
def res2Equiv (d : ℕ) : (Fin d → ZMod 2) ≃ Fin (2 ^ d) :=
  finFunctionFinEquiv

/-- Reduction modulo 2 of an integer matrix. -/
def mod2Mat (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  A.map (Int.castRingHom (ZMod 2))

/-- Reduction modulo 2 is multiplicative. -/
theorem mod2Mat_mul (A B : Matrix (Fin d) (Fin d) ℤ) :
    mod2Mat (A * B) = mod2Mat A * mod2Mat B :=
  Matrix.map_mul

/-- Reduction modulo 2 preserves the identity. -/
theorem mod2Mat_one : mod2Mat (1 : Matrix (Fin d) (Fin d) ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The reductions of `g⁻¹` and `g` are inverse matrices. -/
theorem mod2Mat_inv_mul (g : GL (Fin d) ℤ) : mod2Mat g⁻¹.1 * mod2Mat g.1 = 1 := by
  rw [← mod2Mat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mod2Mat_one]

/-- The reductions of `g` and `g⁻¹` are inverse matrices. -/
theorem mod2Mat_mul_inv (g : GL (Fin d) ℤ) : mod2Mat g.1 * mod2Mat g⁻¹.1 = 1 := by
  rw [← mod2Mat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mod2Mat_one]

/-- Reduction modulo 2 of an integer vector. -/
def mod2Vec (v : Fin d → ℤ) : Fin d → ZMod 2 := fun j => (v j : ZMod 2)

/-- Reduction modulo 2 is additive. -/
theorem mod2Vec_add (v w : Fin d → ℤ) : mod2Vec (v + w) = mod2Vec v + mod2Vec w :=
  funext fun j => Int.cast_add (v j) (w j)

/-- Reduction modulo 2 commutes with matrix-vector products. -/
theorem mod2Vec_mulVec (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) :
    mod2Vec (A *ᵥ v) = mod2Mat A *ᵥ mod2Vec v :=
  funext fun j => RingHom.map_mulVec (Int.castRingHom (ZMod 2)) A v j

/-- The quotient `(v - x)/2ⁱ`, coordinatewise; exact when `v ≡ x (mod 2ⁱ)`. -/
def quot (i : ℕ) (x v : Fin d → ℤ) : Fin d → ℤ := fun j => (v j - x j) / 2 ^ i

/-- **Lift index.** For `v ≡ x (mod 2ⁱ)`, the class `[v]_{i+1}` is the lift `[x + 2ⁱ m]_{i+1}` of
`[x]ᵢ` with `m = (v - x)/2ⁱ mod 2` (`idx_eq_idx_iff`). -/
def idx (i : ℕ) (x v : Fin d → ℤ) : Fin d → ZMod 2 :=
  mod2Vec (quot i x v)

/-- A vector `v ≡ x (mod 2ⁱ)` is `x + 2ⁱ (v - x)/2ⁱ`. -/
theorem eq_add_quot {i : ℕ} {x v : Fin d → ℤ} (hv : VecModEq (2 ^ i) v x) :
    v = x + (2 ^ i : ℤ) • quot i x v := by
  funext j
  have h : (2 : ℤ) ^ i ∣ v j - x j := dvd_sub_comm.1 (Int.modEq_iff_dvd.1 (hv j))
  show v j = x j + 2 ^ i * ((v j - x j) / 2 ^ i)
  rw [Int.mul_ediv_cancel' h]
  ring

/-- `x + 2ⁱ s ≡ x (mod 2ⁱ)`. -/
theorem vecModEq_add_smul (i : ℕ) (x s : Fin d → ℤ) :
    VecModEq (2 ^ i) (x + (2 ^ i : ℤ) • s) x := by
  intro j
  rw [Int.modEq_iff_dvd]
  show (2 : ℤ) ^ i ∣ x j - (x j + 2 ^ i * s j)
  rw [sub_add_cancel_left]
  exact (dvd_mul_right _ _).neg_right

/-- The quotient of `x + 2ⁱ s` is `s`. -/
theorem quot_add_smul (i : ℕ) (x s : Fin d → ℤ) : quot i x (x + (2 ^ i : ℤ) • s) = s := by
  funext j
  show (x j + 2 ^ i * s j - x j) / 2 ^ i = s j
  rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ (pow_ne_zero _ two_ne_zero)]

/-- The lift index of `x` itself is `0`. -/
theorem idx_self (i : ℕ) (x : Fin d → ℤ) : idx i x x = 0 := by
  funext j
  show (((x j - x j) / 2 ^ i : ℤ) : ZMod 2) = 0
  rw [sub_self, Int.zero_ediv, Int.cast_zero]

/-- **Lift indices classify the lifts.** For `v, w ≡ x (mod 2ⁱ)`: `[v]_{i+1} = [w]_{i+1}` iff the
lift indices agree. -/
theorem idx_eq_idx_iff {i : ℕ} {x v w : Fin d → ℤ} (hv : VecModEq (2 ^ i) v x)
    (hw : VecModEq (2 ^ i) w x) : idx i x v = idx i x w ↔ VecModEq (2 ^ (i + 1)) v w := by
  have key : ∀ j, w j - v j = 2 ^ i * (quot i x w j - quot i x v j) := by
    intro j
    have h1 := congrFun (eq_add_quot hv) j
    have h2 := congrFun (eq_add_quot hw) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    linear_combination h2 - h1
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  show ((quot i x v j : ℤ) : ZMod 2) = (quot i x w j : ZMod 2) ↔ v j ≡ w j [ZMOD 2 ^ (i + 1)]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.modEq_iff_dvd, key j, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)]
  norm_num

/-- Every index is the lift index of some `v ≡ x (mod 2ⁱ)`. -/
theorem exists_idx_eq (i : ℕ) (x : Fin d → ℤ) (m : Fin d → ZMod 2) :
    ∃ v, VecModEq (2 ^ i) v x ∧ idx i x v = m := by
  refine ⟨x + (2 ^ i : ℤ) • fun j => ((m j).val : ℤ), vecModEq_add_smul i x _, ?_⟩
  rw [idx, quot_add_smul]
  funext j
  show (((m j).val : ℤ) : ZMod 2) = m j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### The action of `Stab([x]ᵢ)` on the lifts -/

/-- The translation part of the action of `g` on the lifts of `[x]ᵢ`: the lift index of `g x`. -/
def shift (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) : Fin d → ZMod 2 :=
  idx i x (g.1 *ᵥ x)

/-- **Action on the lifts**, in lift indices: the affine permutation `m ↦ s + ḡ m` of `(ℤ/2)^d`
with `ḡ = g mod 2` and `s = shift i x g`. It is a permutation for every `g`; for `g` in the
stabilizer of `[x]ᵢ` it is the action of `g` on the lifts of `[x]ᵢ` (`idx_mulVec`). -/
def aff (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) : Equiv.Perm (Fin d → ZMod 2) where
  toFun m := shift i x g + mod2Mat g.1 *ᵥ m
  invFun m := mod2Mat g⁻¹.1 *ᵥ (m - shift i x g)
  left_inv m := by
    simp only [add_sub_cancel_left, Matrix.mulVec_mulVec, mod2Mat_inv_mul, Matrix.one_mulVec]
  right_inv m := by
    simp only [Matrix.mulVec_mulVec, mod2Mat_mul_inv, Matrix.one_mulVec, add_sub_cancel]

/-- `aff i x g m = shift i x g + ḡ m`. -/
theorem aff_apply (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) (m : Fin d → ZMod 2) :
    aff i x g m = shift i x g + mod2Mat g.1 *ᵥ m :=
  rfl

/-- The quotient of `g v` for `g ∈ Stab([x]ᵢ)` and `v ≡ x (mod 2ⁱ)`. -/
theorem quot_mulVec {i : ℕ} {x v : Fin d → ℤ} {g : GL (Fin d) ℤ} (hg : g ∈ modStab (2 ^ i) x)
    (hv : VecModEq (2 ^ i) v x) :
    quot i x (g.1 *ᵥ v) = quot i x (g.1 *ᵥ x) + g.1 *ᵥ quot i x v := by
  have h : g.1 *ᵥ v = x + (2 ^ i : ℤ) • (quot i x (g.1 *ᵥ x) + g.1 *ᵥ quot i x v) := by
    conv_lhs => rw [eq_add_quot hv, Matrix.mulVec_add, Matrix.mulVec_smul,
      eq_add_quot (mem_modStab.1 hg)]
    rw [smul_add, add_assoc]
  rw [h, quot_add_smul]

/-- **`aff` is the action on the lifts**: for `g ∈ Stab([x]ᵢ)` and `v ≡ x (mod 2ⁱ)`, the lift
index of `g v` is `aff i x g` applied to the lift index of `v`. -/
theorem idx_mulVec {i : ℕ} {x v : Fin d → ℤ} {g : GL (Fin d) ℤ} (hg : g ∈ modStab (2 ^ i) x)
    (hv : VecModEq (2 ^ i) v x) : idx i x (g.1 *ᵥ v) = aff i x g (idx i x v) := by
  simp only [aff_apply, shift, idx]
  rw [quot_mulVec hg hv, mod2Vec_add, mod2Vec_mulVec]

/-- `aff` is multiplicative on the stabilizer of `[x]ᵢ`. -/
theorem aff_mul {i : ℕ} {x : Fin d → ℤ} {g h : GL (Fin d) ℤ} (hg : g ∈ modStab (2 ^ i) x)
    (hh : h ∈ modStab (2 ^ i) x) : aff i x (g * h) = aff i x g * aff i x h := by
  refine Equiv.ext fun m => ?_
  obtain ⟨v, hv, rfl⟩ := exists_idx_eq i x m
  have hhv : VecModEq (2 ^ i) (h.1 *ᵥ v) x := (hv.mulVec h.1).trans (mem_modStab.1 hh)
  rw [Equiv.Perm.mul_apply, ← idx_mulVec ((modStab _ x).mul_mem hg hh) hv, ← idx_mulVec hh hv,
    ← idx_mulVec hg hhv, Units.val_mul, Matrix.mulVec_mulVec]

/-- **The action on the `2^d` lifts of `[x]ᵢ`** as permutations of `Fin (2^d)`, computed from
the matrix action modulo `2^{i+1}` (through `aff`). -/
def perm (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) : Equiv.Perm (Fin (2 ^ d)) :=
  (res2Equiv d).permCongr (aff i x g)

/-- `perm` on numbered lift indices. -/
theorem perm_res2Equiv (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) (m : Fin d → ZMod 2) :
    perm i x g (res2Equiv d m) = res2Equiv d (aff i x g m) := by
  rw [perm, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- **`perm` is a homomorphism on the stabilizer of `[x]ᵢ`.** -/
theorem perm_mul {i : ℕ} {x : Fin d → ℤ} {g h : GL (Fin d) ℤ} (hg : g ∈ modStab (2 ^ i) x)
    (hh : h ∈ modStab (2 ^ i) x) : perm i x (g * h) = perm i x g * perm i x h := by
  rw [perm, aff_mul hg hh, Equiv.permCongr_mul]
  rfl

/-- The action on the lifts as a homomorphism on the stabilizer of `[x]ᵢ`. -/
def permHom (i : ℕ) (x : Fin d → ℤ) : modStab (2 ^ i) x →* Equiv.Perm (Fin (2 ^ d)) :=
  homOfMulOn (modStab (2 ^ i) x) (perm i x) fun _ hg _ hh => perm_mul hg hh

/-- **The lifts of `[x]ᵢ` to `M/2^{i+1}M`**, numbered by `Fin (2^d)`: the representative
`x + 2ⁱ m` reduced modulo `2^{i+1}` (coordinatewise), where `m ∈ {0,1}^d` are the binary digits
of `k`. -/
def lift (i : ℕ) (x : Fin d → ℤ) (k : Fin (2 ^ d)) : Fin d → ℤ :=
  fun j => (x j + 2 ^ i * (((res2Equiv d).symm k j).val : ℤ)) % 2 ^ (i + 1)

/-- The `k`-th lift is `x + 2ⁱ m` modulo `2^{i+1}`. -/
theorem lift_vecModEq (i : ℕ) (x : Fin d → ℤ) (k : Fin (2 ^ d)) :
    VecModEq (2 ^ (i + 1)) (lift i x k)
      (x + (2 ^ i : ℤ) • fun j => (((res2Equiv d).symm k j).val : ℤ)) :=
  fun _ => Int.mod_modEq _ _

/-- Every lift of `[x]ᵢ` is congruent to `x` modulo `2ⁱ`. -/
theorem lift_vecModEq_self (i : ℕ) (x : Fin d → ℤ) (k : Fin (2 ^ d)) :
    VecModEq (2 ^ i) (lift i x k) x :=
  ((lift_vecModEq i x k).of_dvd (pow_dvd_pow 2 (Nat.le_succ i))).trans (vecModEq_add_smul i x _)

/-- The lift index of the `k`-th lift is the digit vector of `k`. -/
theorem idx_lift (i : ℕ) (x : Fin d → ℤ) (k : Fin (2 ^ d)) :
    idx i x (lift i x k) = (res2Equiv d).symm k := by
  rw [(idx_eq_idx_iff (lift_vecModEq_self i x k) (vecModEq_add_smul i x _)).2
    (lift_vecModEq i x k), idx, quot_add_smul]
  funext j
  show ((((res2Equiv d).symm k j).val : ℤ) : ZMod 2) = (res2Equiv d).symm k j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **The lifts are all the classes above `[x]ᵢ`**: `v ≡ x (mod 2ⁱ)` is congruent modulo `2^{i+1}`
to the `k`-th lift exactly for `k` the number of its lift index. -/
theorem vecModEq_lift_iff {i : ℕ} {x v : Fin d → ℤ} (hv : VecModEq (2 ^ i) v x)
    (k : Fin (2 ^ d)) : VecModEq (2 ^ (i + 1)) v (lift i x k) ↔ res2Equiv d (idx i x v) = k := by
  rw [← idx_eq_idx_iff hv (lift_vecModEq_self i x k), idx_lift, Equiv.eq_symm_apply]

/-- The `2^d` lifts are pairwise incongruent modulo `2^{i+1}`. -/
theorem lift_vecModEq_lift_iff (i : ℕ) (x : Fin d → ℤ) (k k' : Fin (2 ^ d)) :
    VecModEq (2 ^ (i + 1)) (lift i x k) (lift i x k') ↔ k = k' := by
  rw [vecModEq_lift_iff (lift_vecModEq_self i x k), idx_lift, Equiv.apply_symm_apply]

/-- **`perm` is the matrix action on the lifts modulo `2^{i+1}`**: `g ∈ Stab([x]ᵢ)` maps the
`k`-th lift to the `(perm i x g k)`-th lift modulo `2^{i+1}`. -/
theorem mulVec_lift_vecModEq {i : ℕ} {x : Fin d → ℤ} {g : GL (Fin d) ℤ}
    (hg : g ∈ modStab (2 ^ i) x) (k : Fin (2 ^ d)) :
    VecModEq (2 ^ (i + 1)) (g.1 *ᵥ lift i x k) (lift i x (perm i x g k)) := by
  have hgv : VecModEq (2 ^ i) (g.1 *ᵥ lift i x k) x :=
    ((lift_vecModEq_self i x k).mulVec g.1).trans (mem_modStab.1 hg)
  rw [vecModEq_lift_iff hgv, idx_mulVec hg (lift_vecModEq_self i x k), idx_lift, perm,
    Equiv.permCongr_apply]

/-- The combined permutation of `Fin (3^d + 2^d) = (M/3M) ⊔ lifts of [x]ᵢ`. -/
def comb (i : ℕ) (x : Fin d → ℤ) (g : GL (Fin d) ℤ) : Equiv.Perm (Fin (3 ^ d + 2 ^ d)) :=
  combinedPermFun (perm i x) g

/-- The point of `Fin (3^d + 2^d)` of the lift `[v]_{i+1}`, for `v ≡ x (mod 2ⁱ)`. -/
def pt (i : ℕ) (x v : Fin d → ℤ) : Fin (3 ^ d + 2 ^ d) :=
  Fin.natAdd (3 ^ d) (res2Equiv d (idx i x v))

/-- `comb` is multiplicative on the stabilizer of `[x]ᵢ`. -/
theorem comb_mul {i : ℕ} {x : Fin d → ℤ} {g h : GL (Fin d) ℤ} (hg : g ∈ modStab (2 ^ i) x)
    (hh : h ∈ modStab (2 ^ i) x) : comb i x (g * h) = comb i x g * comb i x h :=
  combinedPermFun_mul (fun _ hg' _ hh' => perm_mul hg' hh') hg hh

/-- `comb` moves lifts as the matrices do. -/
theorem comb_pt {i : ℕ} {x v : Fin d → ℤ} {g : GL (Fin d) ℤ} (hg : g ∈ modStab (2 ^ i) x)
    (hv : VecModEq (2 ^ i) v x) : comb i x g (pt i x v) = pt i x (g.1 *ᵥ v) := by
  rw [comb, combinedPermFun, pt, pt, sumPerm_natAdd, perm_res2Equiv, idx_mulVec hg hv]

/-- Two lifts are the same point iff they agree modulo `2^{i+1}`. -/
theorem pt_eq_pt_iff {i : ℕ} {x v w : Fin d → ℤ} (hv : VecModEq (2 ^ i) v x)
    (hw : VecModEq (2 ^ i) w x) : pt i x v = pt i x w ↔ VecModEq (2 ^ (i + 1)) v w := by
  rw [pt, pt, Fin.natAdd_inj, Equiv.apply_eq_iff_eq, idx_eq_idx_iff hv hw]

/-- The `k`-th lift is the point `3^d + k` of `Fin (3^d + 2^d)`. -/
theorem pt_lift (i : ℕ) (x : Fin d → ℤ) (k : Fin (2 ^ d)) :
    pt i x (lift i x k) = Fin.natAdd (3 ^ d) k := by
  rw [pt, idx_lift, Equiv.apply_symm_apply]

/-- `comb` as a homomorphism on the stabilizer of `[x]ᵢ`. -/
def combHom (i : ℕ) (x : Fin d → ℤ) : modStab (2 ^ i) x →* Equiv.Perm (Fin (3 ^ d + 2 ^ d)) :=
  homOfMulOn (modStab (2 ^ i) x) (comb i x) fun _ hg _ hh => comb_mul hg hh

/-- `comb i x 1 = 1`. -/
theorem comb_one (i : ℕ) (x : Fin d → ℤ) : comb i x 1 = 1 :=
  map_one (combHom i x)

/-- `comb` commutes with inverses on the stabilizer of `[x]ᵢ`. -/
theorem comb_inv {i : ℕ} {x : Fin d → ℤ} {g : GL (Fin d) ℤ} (hg : g ∈ modStab (2 ^ i) x) :
    comb i x g⁻¹ = (comb i x g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← comb_mul ((modStab _ x).inv_mem hg) hg, inv_mul_cancel, comb_one]

/-- The combined permutations of `⟨H⟩ ≤ Stab([x]ᵢ)` lie in the group generated by those of
`H`. -/
theorem comb_mem_closure {i : ℕ} {x : Fin d → ℤ} {H : List (GL (Fin d) ℤ)}
    (hHs : ∀ h ∈ H, h ∈ modStab (2 ^ i) x) {g : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.closure {h | h ∈ H}) :
    comb i x g ∈ Subgroup.closure {π | π ∈ H.map (comb i x)} := by
  have hle : Subgroup.closure {h | h ∈ H} ≤ modStab (2 ^ i) x := (Subgroup.closure_le _).2 hHs
  induction hg using Subgroup.closure_induction with
  | mem h hh => exact Subgroup.subset_closure (List.mem_map_of_mem hh)
  | one => rw [comb_one]; exact Subgroup.one_mem _
  | mul a b ha hb iha ihb => rw [comb_mul (hle ha) (hle hb)]; exact Subgroup.mul_mem _ iha ihb
  | inv a ha iha => rw [comb_inv (hle ha)]; exact Subgroup.inv_mem _ iha

/-- Evaluating programs commutes with `comb` for generators in the stabilizer of `[x]ᵢ`. -/
theorem eval_map_comb {i : ℕ} {x : Fin d → ℤ} {H : List (GL (Fin d) ℤ)}
    (hHs : ∀ h ∈ H, h ∈ modStab (2 ^ i) x) (p : SLP) :
    SLP.eval (H.map (comb i x)) p = comb i x (SLP.eval H p) :=
  SLP.eval_map_of_map_mul (modStab (2 ^ i) x) (comb i x) (fun _ hg _ hh => comb_mul hg hh) H
    hHs p

/-- The combined action is faithful on `Q`-isometries (Lemma 8). -/
theorem comb_injOn {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (i : ℕ) (x : Fin d → ℤ) :
    Set.InjOn (comb i x) {g | IsQIsometry Q g} :=
  combinedPermFun_injOn hQ (perm i x)

/-! ### Pruning with `matMem` -/

/-- Pruned lists are sublists. -/
theorem mem_of_mem_pruneBy {α : Type*} {N : ℕ} (O : MembershipOracle)
    (f : α → Equiv.Perm (Fin N)) {L : List α} {g : α} (hg : g ∈ PermGroup.pruneBy O f L) :
    g ∈ L :=
  (PermGroup.sublist_pruneBy O f L).subset hg

/-- **Pruning with `matMem`** (`pruneBy O permOf3`, whose oracle calls are `matMem` calls) does
not change the generated group of `Q`-isometries. -/
theorem closure_pruneBy_permOf3 (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {K : List (GL (Fin d) ℤ)} (hK : ∀ k ∈ K, IsQIsometry Q k) :
    Subgroup.closure {g | g ∈ PermGroup.pruneBy O permOf3 K} = Subgroup.closure {g | g ∈ K} := by
  refine eq_of_map_eq_of_injOn (permOf3_injOn hQ)
    (fun g hg => closure_le_aut (fun s hs => hK s (mem_of_mem_pruneBy O permOf3 hs)) hg)
    (fun g hg => closure_le_aut hK hg) ?_
  rw [MonoidHom.map_closure, MonoidHom.map_closure, ← setOf_mem_map, ← setOf_mem_map]
  exact PermGroup.closure_pruneBy O permOf3 K

/-- Pruning by `permOf3` is pruning with `matMem`: an element is kept iff `matMem` finds no
program for it over the elements kept before it. -/
theorem pruneStep_permOf3 (O : MembershipOracle) (kept : List (GL (Fin d) ℤ))
    (g : GL (Fin d) ℤ) :
    PermGroup.pruneStep O permOf3 kept g =
      if (matMem O kept g).isNone then kept ++ [g] else kept :=
  rfl

/-! ### One lifting step -/

/-- **Generators of `H_{i+1} = (Hᵢ)_{[x]_{i+1}}`**: the stabilizer of the point `[x]_{i+1}` in the
combined action, computed by `pstab`, lifted back to matrices by evaluating its programs on the
matrix generators `H`, and pruned with `matMem`. -/
def stabGens (O : MembershipOracle) (i : ℕ) (x : Fin d → ℤ) (H : List (GL (Fin d) ℤ)) :
    List (GL (Fin d) ℤ) :=
  PermGroup.pruneBy O permOf3
    ((PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map fun z => SLP.eval H z.2)

/-- **Orbit search**: the entry of the orbit traversal from `[x]_{i+1}` at `[a⁻¹ y]_{i+1}`, with
its program over the combined generators, if `[a⁻¹ y]_{i+1}` is in the orbit. -/
def search (i : ℕ) (x y : Fin d → ℤ) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)) :
    Option (Fin (3 ^ d + 2 ^ d) × SLP) :=
  (PermGroup.orbitTransversal (H.map (comb i x)) (pt i x x)).find?
    fun e => decide (e.1 = pt i x (a⁻¹.1 *ᵥ y))

/-- **One lifting step** of Lemma 11: `none` if `[a⁻¹ y]_{i+1}` is not in the orbit of `[x]_{i+1}`,
and otherwise `(a hᵢ, H_{i+1})` with `hᵢ` the value of the found program on the matrix
generators. -/
def step (O : MembershipOracle) (i : ℕ) (x y : Fin d → ℤ) (a : GL (Fin d) ℤ)
    (H : List (GL (Fin d) ℤ)) : Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) :=
  (search i x y a H).map fun e => (a * SLP.eval H e.2, stabGens O i x H)

/-- The generators of `H_{i+1}` are `Q`-isometries. -/
theorem isQIsometry_of_mem_stabGens (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    {i : ℕ} {x : Fin d → ℤ} {H : List (GL (Fin d) ℤ)} (hH : ∀ h ∈ H, IsQIsometry Q h)
    {k : GL (Fin d) ℤ} (hk : k ∈ stabGens O i x H) : IsQIsometry Q k := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 (mem_of_mem_pruneBy O permOf3 hk)
  exact isQIsometry_eval hH z.2

/-- **The stabilizer step**: for `Q`-isometries `H` in `Stab([x]ᵢ)`, the generators `stabGens`
generate `⟨H⟩ ∩ Stab([x]_{i+1})`. -/
theorem closure_stabGens (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {i : ℕ} {x : Fin d → ℤ} {H : List (GL (Fin d) ℤ)} (hH : ∀ h ∈ H, IsQIsometry Q h)
    (hHs : ∀ h ∈ H, h ∈ modStab (2 ^ i) x) :
    Subgroup.closure {k | k ∈ stabGens O i x H} =
      Subgroup.closure {h | h ∈ H} ⊓ modStab (2 ^ (i + 1)) x := by
  have hle : Subgroup.closure {h | h ∈ H} ≤ modStab (2 ^ i) x := (Subgroup.closure_le _).2 hHs
  have hK : ∀ k ∈ (PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map
      (fun z => SLP.eval H z.2), IsQIsometry Q k := by
    intro k hk
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hk
    exact isQIsometry_eval hH z.2
  rw [stabGens, closure_pruneBy_permOf3 O hQ hK]
  have hmap : (PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map (fun z => SLP.eval H z.2) =
      ((PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map Prod.snd).map (SLP.eval H) := by
    rw [List.map_map]
    rfl
  have hT : Subgroup.closure {π | π ∈ ((PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map
        Prod.snd).map (SLP.eval (H.map (comb i x)))} =
      Subgroup.closure {π | π ∈ H.map (comb i x)} ⊓
        ⨅ β ∈ [pt i x x], MulAction.stabilizer (Equiv.Perm (Fin (3 ^ d + 2 ^ d))) β := by
    have e : ((PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map Prod.snd).map
        (SLP.eval (H.map (comb i x))) =
          (PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map Prod.fst := by
      rw [List.map_map]
      exact List.map_congr_left fun z hz => PermGroup.eval_pstab O _ _ z hz
    rw [e, PermGroup.closure_pstab]
  ext g
  rw [hmap, mem_closure_lift_iff_of_map_mul (comb i x) H
    (fun a ha b hb => comb_mul (hle ha) (hle hb))
    ((comb_injOn hQ i x).mono fun _ hg => closure_le_aut hH hg) _ _ hT g, Subgroup.mem_inf]
  refine and_congr_right fun hg => ?_
  rw [PermGroup.mem_iInf_stabilizer]
  simp only [List.mem_singleton, forall_eq]
  rw [comb_pt (hle hg) (VecModEq.refl x), pt_eq_pt_iff (mem_modStab.1 (hle hg)) (VecModEq.refl x)]
  rfl

/-- **The lifting invariant** of Lemma 11 at level `i`, for the coset `a₀ ⟨H₀⟩` and the equation
`u x = y`: `a ⟨H⟩ = {u ∈ a₀ ⟨H₀⟩ : [u x]ᵢ = [y]ᵢ}` and `⟨H⟩ = ⟨H₀⟩ ∩ Stab([x]ᵢ)`. -/
def Invariant (x y : Fin d → ℤ) (a₀ : GL (Fin d) ℤ) (H₀ : List (GL (Fin d) ℤ)) (i : ℕ)
    (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)) : Prop :=
  a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) =
      {u | u ∈ a₀ • (Subgroup.closure {h | h ∈ H₀} : Set (GL (Fin d) ℤ)) ∧
        VecModEq (2 ^ i) (u.1 *ᵥ x) y} ∧
    Subgroup.closure {h | h ∈ H} = Subgroup.closure {h | h ∈ H₀} ⊓ modStab (2 ^ i) x

/-- The representative lies in its coset. -/
theorem mem_smul_closure_self (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)) :
    a ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) :=
  Set.mem_smul_set.2 ⟨1, Subgroup.one_mem _, mul_one a⟩

/-- The invariant holds at level `0`. -/
theorem invariant_zero (x y : Fin d → ℤ) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)) :
    Invariant x y a H 0 a H := by
  refine ⟨?_, ?_⟩
  · ext u
    exact ⟨fun hu => ⟨hu, by rw [pow_zero]; exact vecModEq_one _ _⟩, fun hu => hu.1⟩
  · rw [pow_zero, modStab_one, inf_top_eq]

/-- Consequences of the invariant: `⟨H⟩ ≤ Stab([x]ᵢ)` and `[a⁻¹ y]ᵢ = [x]ᵢ`. -/
theorem Invariant.le_modStab {x y : Fin d → ℤ} {a₀ : GL (Fin d) ℤ} {H₀ : List (GL (Fin d) ℤ)}
    {i : ℕ} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (hinv : Invariant x y a₀ H₀ i a H) :
    Subgroup.closure {h | h ∈ H} ≤ modStab (2 ^ i) x := by
  rw [hinv.2]
  exact inf_le_right

/-- Under the invariant, `a⁻¹ y ≡ x (mod 2ⁱ)`. -/
theorem Invariant.inv_mulVec {x y : Fin d → ℤ} {a₀ : GL (Fin d) ℤ} {H₀ : List (GL (Fin d) ℤ)}
    {i : ℕ} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (hinv : Invariant x y a₀ H₀ i a H) :
    VecModEq (2 ^ i) (a⁻¹.1 *ᵥ y) x := by
  have h := mem_smul_closure_self a H
  rw [hinv.1] at h
  exact ((vecModEq_mulVec_iff a).1 h.2).symm

/-- Under the invariant, `u = a g` with `[u x]_{i+1} = [y]_{i+1}` gives
`[g x]_{i+1} = [a⁻¹ y]_{i+1}`. -/
theorem vecModEq_of_smul {n : ℤ} {x y : Fin d → ℤ} {a g : GL (Fin d) ℤ}
    (h : VecModEq n ((a • g).1 *ᵥ x) y) : VecModEq n (g.1 *ᵥ x) (a⁻¹.1 *ᵥ y) := by
  rw [smul_eq_mul, Units.val_mul, ← Matrix.mulVec_mulVec] at h
  exact (vecModEq_mulVec_iff a).1 h

/-- **Step, empty case.** Under the invariant at level `i`, if the step reports empty then no
`u ∈ a₀ ⟨H₀⟩` has `[u x]_{i+1} = [y]_{i+1}`. -/
theorem not_exists_of_step_eq_none (O : MembershipOracle) {i : ℕ} {x y : Fin d → ℤ}
    {a₀ a : GL (Fin d) ℤ} {H₀ H : List (GL (Fin d) ℤ)} (hinv : Invariant x y a₀ H₀ i a H)
    (h : step O i x y a H = none) :
    ¬∃ u ∈ a₀ • (Subgroup.closure {h | h ∈ H₀} : Set (GL (Fin d) ℤ)),
      VecModEq (2 ^ (i + 1)) (u.1 *ᵥ x) y := by
  rintro ⟨u, hu, hux⟩
  have hle := hinv.le_modStab
  have hay := hinv.inv_mulVec
  have hu' : u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) := by
    rw [hinv.1]
    exact ⟨hu, hux.of_dvd (pow_dvd_pow 2 (Nat.le_succ i))⟩
  obtain ⟨g, hg, rfl⟩ := Set.mem_smul_set.1 hu'
  have hgs := hle hg
  have hpt : comb i x g (pt i x x) = pt i x (a⁻¹.1 *ᵥ y) := by
    rw [comb_pt hgs (VecModEq.refl x), pt_eq_pt_iff (mem_modStab.1 hgs) hay]
    exact vecModEq_of_smul hux
  have hmem : pt i x (a⁻¹.1 *ᵥ y) ∈
      (PermGroup.orbitTransversal (H.map (comb i x)) (pt i x x)).map Prod.fst := by
    rw [PermGroup.mem_orbitTransversal_iff]
    refine MulAction.mem_orbit_iff.2
      ⟨⟨comb i x g, comb_mem_closure (fun h hh => hle (Subgroup.subset_closure hh)) hg⟩, ?_⟩
    rw [Subgroup.smul_def, Equiv.Perm.smul_def]
    exact hpt
  rw [step, Option.map_eq_none_iff, search, List.find?_eq_none] at h
  obtain ⟨e, he, hep⟩ := List.mem_map.1 hmem
  exact h e he (decide_eq_true hep)

/-- **Step, nonempty case.** Under the invariant at level `i`, for `Q`-isometries, a returned pair
`(a', H')` consists of `Q`-isometries and satisfies the invariant at level `i + 1`. -/
theorem step_eq_some (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {i : ℕ} {x y : Fin d → ℤ} {a₀ a : GL (Fin d) ℤ} {H₀ H : List (GL (Fin d) ℤ)}
    (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h) (hinv : Invariant x y a₀ H₀ i a H)
    {a' : GL (Fin d) ℤ} {H' : List (GL (Fin d) ℤ)} (h : step O i x y a H = some (a', H')) :
    IsQIsometry Q a' ∧ (∀ h ∈ H', IsQIsometry Q h) ∧ Invariant x y a₀ H₀ (i + 1) a' H' := by
  have hle := hinv.le_modStab
  have hay := hinv.inv_mulVec
  have hHs : ∀ h ∈ H, h ∈ modStab (2 ^ i) x := fun h hh => hle (Subgroup.subset_closure hh)
  rw [step, Option.map_eq_some_iff] at h
  obtain ⟨e, he, hae⟩ := h
  simp only [Prod.mk.injEq] at hae
  obtain ⟨rfl, rfl⟩ := hae
  have he' : (PermGroup.orbitTransversal (H.map (comb i x)) (pt i x x)).find?
      (fun e => decide (e.1 = pt i x (a⁻¹.1 *ᵥ y))) = some e := he
  have he1 : e ∈ PermGroup.orbitTransversal (H.map (comb i x)) (pt i x x) :=
    List.mem_of_find?_eq_some he'
  have he2 : e.1 = pt i x (a⁻¹.1 *ᵥ y) := by
    have h := List.find?_some he'
    exact of_decide_eq_true h
  have hh₁m : SLP.eval H e.2 ∈ Subgroup.closure {h | h ∈ H} := SLP.eval_mem_closure H e.2
  have hh₁s := hle hh₁m
  have hh₁x : VecModEq (2 ^ (i + 1)) ((SLP.eval H e.2).1 *ᵥ x) (a⁻¹.1 *ᵥ y) := by
    have hcomb : comb i x (SLP.eval H e.2) (pt i x x) = pt i x (a⁻¹.1 *ᵥ y) := by
      rw [← eval_map_comb hHs, PermGroup.eval_orbitTransversal _ _ e he1, he2]
    rwa [comb_pt hh₁s (VecModEq.refl x), pt_eq_pt_iff (mem_modStab.1 hh₁s) hay] at hcomb
  have hclos := closure_stabGens O hQ hH hHs
  refine ⟨(aut Q).mul_mem ha (isQIsometry_eval hH e.2),
    fun k hk => isQIsometry_of_mem_stabGens O hH hk, ?_, ?_⟩
  · ext u
    constructor
    · intro hu
      obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.1 hu
      rw [SetLike.mem_coe, hclos, Subgroup.mem_inf] at hk
      have hmem : (a * SLP.eval H e.2) • k ∈
          a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) :=
        Set.mem_smul_set.2 ⟨SLP.eval H e.2 * k, Subgroup.mul_mem _ hh₁m hk.1, by
          rw [smul_eq_mul, smul_eq_mul, mul_assoc]⟩
      rw [hinv.1] at hmem
      refine ⟨hmem.1, ?_⟩
      have e1 : ((a * SLP.eval H e.2) • k).1 *ᵥ x =
          a.1 *ᵥ ((SLP.eval H e.2).1 *ᵥ (k.1 *ᵥ x)) := by
        rw [smul_eq_mul, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [e1, vecModEq_mulVec_iff]
      exact ((mem_modStab.1 hk.2).mulVec _).trans hh₁x
    · rintro ⟨hu, hux⟩
      have hu' : u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) := by
        rw [hinv.1]
        exact ⟨hu, hux.of_dvd (pow_dvd_pow 2 (Nat.le_succ i))⟩
      obtain ⟨g, hg, rfl⟩ := Set.mem_smul_set.1 hu'
      have hgx := vecModEq_of_smul hux
      refine Set.mem_smul_set.2 ⟨(SLP.eval H e.2)⁻¹ * g, ?_, ?_⟩
      · rw [SetLike.mem_coe, hclos, Subgroup.mem_inf]
        refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₁m) hg, ?_⟩
        rw [mem_modStab, Units.val_mul, ← Matrix.mulVec_mulVec, vecModEq_mulVec_iff, inv_inv]
        exact hgx.trans hh₁x.symm
      · rw [smul_eq_mul, smul_eq_mul, mul_assoc, mul_inv_cancel_left]
  · rw [hclos, hinv.2, inf_assoc,
      inf_eq_right.2 (modStab_le_of_dvd (pow_dvd_pow 2 (Nat.le_succ i)) x)]

/-- **The invariant step of Lemma 11.** If `a ⟨H⟩ = {u ∈ a₀⟨H₀⟩ : [u x]ᵢ = [y]ᵢ}` and
`⟨H⟩ = ⟨H₀⟩ ∩ Stab([x]ᵢ)`, for `Q`-isometries `a`, `H`, then either the step reports empty and no
`u ∈ a₀⟨H₀⟩` has `[u x]_{i+1} = [y]_{i+1}`, or it returns `Q`-isometries `(a', H')` with the
invariant at `i + 1`. -/
theorem step_spec (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {i : ℕ} {x y : Fin d → ℤ} {a₀ a : GL (Fin d) ℤ} {H₀ H : List (GL (Fin d) ℤ)}
    (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h)
    (hcos : a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) =
      {u | u ∈ a₀ • (Subgroup.closure {h | h ∈ H₀} : Set (GL (Fin d) ℤ)) ∧
        VecModEq (2 ^ i) (u.1 *ᵥ x) y})
    (hstab : Subgroup.closure {h | h ∈ H} = Subgroup.closure {h | h ∈ H₀} ⊓ modStab (2 ^ i) x) :
    (step O i x y a H = none ∧
      ¬∃ u ∈ a₀ • (Subgroup.closure {h | h ∈ H₀} : Set (GL (Fin d) ℤ)),
        VecModEq (2 ^ (i + 1)) (u.1 *ᵥ x) y) ∨
    ∃ a' H', step O i x y a H = some (a', H') ∧ IsQIsometry Q a' ∧ (∀ h ∈ H', IsQIsometry Q h) ∧
      a' • (Subgroup.closure {h | h ∈ H'} : Set (GL (Fin d) ℤ)) =
        {u | u ∈ a₀ • (Subgroup.closure {h | h ∈ H₀} : Set (GL (Fin d) ℤ)) ∧
          VecModEq (2 ^ (i + 1)) (u.1 *ᵥ x) y} ∧
      Subgroup.closure {h | h ∈ H'} = Subgroup.closure {h | h ∈ H₀} ⊓ modStab (2 ^ (i + 1)) x := by
  have hinv : Invariant x y a₀ H₀ i a H := ⟨hcos, hstab⟩
  cases hs : step O i x y a H with
  | none => exact Or.inl ⟨rfl, not_exists_of_step_eq_none O hinv hs⟩
  | some p =>
    obtain ⟨h1, h2, h3, h4⟩ := step_eq_some O hQ ha hH hinv hs
    exact Or.inr ⟨p.1, p.2, rfl, h1, h2, h3, h4⟩

/-! ### Iterating the step -/

/-- `n` lifting steps from level `i`. -/
def iter (O : MembershipOracle) (x y : Fin d → ℤ) :
    ℕ → ℕ → GL (Fin d) ℤ → List (GL (Fin d) ℤ) → Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ))
  | 0, _, a, H => some (a, H)
  | n + 1, i, a, H => (step O i x y a H).bind fun p => iter O x y n (i + 1) p.1 p.2

/-- **Iterated steps.** From the invariant at level `i`, after `n` steps: `none` means that no
`u ∈ a₀ ⟨H₀⟩` has `[u x]_{i+n} = [y]_{i+n}`, and a returned pair satisfies the invariant at level
`i + n`. -/
theorem iter_spec (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {x y : Fin d → ℤ} {a₀ : GL (Fin d) ℤ} {H₀ : List (GL (Fin d) ℤ)} (n : ℕ) :
    ∀ (i : ℕ) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)), IsQIsometry Q a →
      (∀ h ∈ H, IsQIsometry Q h) → Invariant x y a₀ H₀ i a H →
      (iter O x y n i a H = none →
        ¬∃ u ∈ a₀ • (Subgroup.closure {h | h ∈ H₀} : Set (GL (Fin d) ℤ)),
          VecModEq (2 ^ (i + n)) (u.1 *ᵥ x) y) ∧
      ∀ a' H', iter O x y n i a H = some (a', H') →
        IsQIsometry Q a' ∧ (∀ h ∈ H', IsQIsometry Q h) ∧ Invariant x y a₀ H₀ (i + n) a' H' := by
  induction n with
  | zero =>
    intro i a H ha hH hinv
    refine ⟨fun h => absurd h (Option.some_ne_none _), fun a' H' h => ?_⟩
    simp only [iter, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ha, hH, hinv⟩
  | succ n ih =>
    intro i a H ha hH hinv
    have hdiv : (2 : ℤ) ^ (i + 1) ∣ 2 ^ (i + (n + 1)) := pow_dvd_pow 2 (by omega)
    cases hs : step O i x y a H with
    | none =>
      have hne := not_exists_of_step_eq_none O hinv hs
      refine ⟨fun _ ⟨u, hu, hux⟩ => hne ⟨u, hu, hux.of_dvd hdiv⟩, fun a' H' h => ?_⟩
      simp [iter, hs] at h
    | some p =>
      obtain ⟨ha₁, hH₁, hinv₁⟩ := step_eq_some O hQ ha hH hinv hs
      have key := ih (i + 1) p.1 p.2 ha₁ hH₁ hinv₁
      have e : i + 1 + n = i + (n + 1) := by omega
      rw [e] at key
      simpa only [iter, hs, Option.bind_some] using key

/-! ### The bound from Eq. (20) -/

/-- The entry bound (20) in computable form: `|g_kj| ≤ ⌊√⌊(Q⁻¹)_kk Q_jj⌋⌋`, with
`(Q⁻¹)_kk = adj(Q)_kk / det Q`. -/
def entryBound (Q : Matrix (Fin d) (Fin d) ℚ) (k j : Fin d) : ℕ :=
  Nat.sqrt ⌊Q.adjugate k k / Q.det * Q j j⌋.toNat

/-- The diagonal of the inverse through the adjugate. -/
theorem adjugate_div_det (Q : Matrix (Fin d) (Fin d) ℚ) (k : Fin d) :
    Q.adjugate k k / Q.det = Q⁻¹ k k := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- **Eq. (20)** for an isometry: `|g_kj| ≤ entryBound Q k j`. -/
theorem natAbs_entry_le_entryBound {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) (k j : Fin d) :
    (g.1 k j).natAbs ≤ entryBound Q k j := by
  rw [entryBound, adjugate_div_det]
  exact natAbs_entry_le_sqrt_of_mem_closure hQ (S := [g])
    (fun s hs => by rw [List.mem_singleton.1 hs]; exact hg)
    (Subgroup.subset_closure (List.mem_singleton_self g)) k j

/-- **The integral bound `B`** of Lemma 11: `B ≥ ‖y‖_∞` and `B ≥ ‖g x‖_∞` for every
`Q`-isometry `g`, namely `B = max (maxₖ |yₖ|) (maxₖ Σⱼ entryBound Q k j |xⱼ|)`. -/
def bound (Q : Matrix (Fin d) (Fin d) ℚ) (x y : Fin d → ℤ) : ℕ :=
  max (Finset.univ.sup fun k => (y k).natAbs)
    (Finset.univ.sup fun k => ∑ j, entryBound Q k j * (x j).natAbs)

/-- `‖y‖_∞ ≤ B`. -/
theorem natAbs_le_bound (Q : Matrix (Fin d) (Fin d) ℚ) (x y : Fin d → ℤ) (k : Fin d) :
    (y k).natAbs ≤ bound Q x y :=
  (Finset.le_sup (f := fun k => (y k).natAbs) (Finset.mem_univ k)).trans (le_max_left _ _)

/-- `‖g x‖_∞ ≤ B` for every `Q`-isometry `g`. -/
theorem natAbs_mulVec_le_bound {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) (x y : Fin d → ℤ) (k : Fin d) :
    ((g.1 *ᵥ x) k).natAbs ≤ bound Q x y := by
  have e : (g.1 *ᵥ x) k = ∑ j, g.1 k j * x j := rfl
  have h1 : ((g.1 *ᵥ x) k).natAbs ≤ ∑ j, (g.1 k j * x j).natAbs := by
    rw [e]
    exact Int.natAbs_sum_le _ _
  have h2 : ∑ j, (g.1 k j * x j).natAbs ≤ ∑ j, entryBound Q k j * (x j).natAbs :=
    Finset.sum_le_sum fun j _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_right _ (natAbs_entry_le_entryBound hQ hg k j)
  have h3 : ∑ j, entryBound Q k j * (x j).natAbs ≤
      Finset.univ.sup fun k => ∑ j, entryBound Q k j * (x j).natAbs :=
    Finset.le_sup (f := fun k => ∑ j, entryBound Q k j * (x j).natAbs) (Finset.mem_univ k)
  exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))

/-- `‖x‖_∞ ≤ B` (take `g = 1`). -/
theorem natAbs_le_bound_left {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (x y : Fin d → ℤ)
    (k : Fin d) : (x k).natAbs ≤ bound Q x y := by
  have h := natAbs_mulVec_le_bound hQ (aut Q).one_mem x y k
  rwa [Units.val_one, Matrix.one_mulVec] at h

/-- The number of lifting steps for the bound `B`: `Nat.size B + 1`, so that `2B < 2^(steps B)`
(`two_mul_lt_two_pow_steps`); for `B ≥ 1` it is the least such exponent. -/
def steps (B : ℕ) : ℕ :=
  Nat.size B + 1

/-- `2B < 2^(steps B)`. -/
theorem two_mul_lt_two_pow_steps (B : ℕ) : 2 * B < 2 ^ steps B := by
  rw [steps, pow_succ]
  have := Nat.lt_size_self B
  omega

/-- **Congruence implies equality** once `2B < 2ⁿ`, for vectors with entries bounded by `B`. -/
theorem eq_of_vecModEq {n B : ℕ} (hB : 2 * B < 2 ^ n) {v w : Fin d → ℤ}
    (hv : ∀ k, (v k).natAbs ≤ B) (hw : ∀ k, (w k).natAbs ≤ B) (h : VecModEq (2 ^ n) v w) :
    v = w := by
  funext k
  have hB' : 2 * (B : ℤ) < 2 ^ n := by exact_mod_cast hB
  have hv' : |v k| ≤ B := by rw [Int.abs_eq_natAbs]; exact_mod_cast hv k
  have hw' : |w k| ≤ B := by rw [Int.abs_eq_natAbs]; exact_mod_cast hw k
  have h1 : (2 : ℤ) ^ n ∣ w k - v k := Int.modEq_iff_dvd.1 (h k)
  have h2 : |w k - v k| < 2 ^ n := by
    rw [abs_lt]
    constructor <;> linarith [(abs_le.1 hv').1, (abs_le.1 hv').2, (abs_le.1 hw').1,
      (abs_le.1 hw').2]
  have := Int.eq_zero_of_abs_lt_dvd h1 h2
  linarith

/-- Elements of `a ⟨H⟩` are `Q`-isometries. -/
theorem isQIsometry_of_mem_smul {Q : Matrix (Fin d) (Fin d) ℚ} {a : GL (Fin d) ℤ}
    {H : List (GL (Fin d) ℤ)} (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h)
    {u : GL (Fin d) ℤ} (hu : u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ))) :
    IsQIsometry Q u := by
  obtain ⟨g, hg, rfl⟩ := Set.mem_smul_set.1 hu
  exact (aut Q).mul_mem ha (closure_le_aut hH hg)

/-- For a `Q`-isometry `g`, `[g x]` and `[y]` agree modulo `2^(steps B)` exactly when `g x = y`. -/
theorem vecModEq_steps_iff {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {g : GL (Fin d) ℤ}
    (hg : IsQIsometry Q g) (x y : Fin d → ℤ) :
    VecModEq (2 ^ steps (bound Q x y)) (g.1 *ᵥ x) y ↔ g.1 *ᵥ x = y := by
  refine ⟨eq_of_vecModEq (two_mul_lt_two_pow_steps _) (natAbs_mulVec_le_bound hQ hg x y)
    (natAbs_le_bound Q x y), fun h => ?_⟩
  rw [h]
  exact VecModEq.refl y

/-- `entryBound Q k j ≤ ⌊(Q⁻¹)_kk Q_jj⌋`. -/
theorem entryBound_le (Q : Matrix (Fin d) (Fin d) ℚ) (k j : Fin d) :
    entryBound Q k j ≤ ⌊Q⁻¹ k k * Q j j⌋.toNat := by
  rw [entryBound, adjugate_div_det]
  exact Nat.sqrt_le_self _

/-- **The bound `B` in terms of the input**: `B ≤ max Y (d C X)` whenever `C` bounds every
`entryBound Q k j`, `X ≥ ‖x‖_∞` and `Y ≥ ‖y‖_∞`. -/
theorem bound_le {Q : Matrix (Fin d) (Fin d) ℚ} {x y : Fin d → ℤ} {C X Y : ℕ}
    (hC : ∀ k j, entryBound Q k j ≤ C) (hX : ∀ j, (x j).natAbs ≤ X) (hY : ∀ k, (y k).natAbs ≤ Y) :
    bound Q x y ≤ max Y (d * (C * X)) := by
  apply max_le_max
  · exact Finset.sup_le fun k _ => hY k
  · refine Finset.sup_le fun k _ => ?_
    calc ∑ j, entryBound Q k j * (x j).natAbs ≤ ∑ _j : Fin d, C * X :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hC k j) (hX j)
      _ = d * (C * X) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Heights in Eq. (20)**: if `D Q = A` for an integer matrix `A` with `|A_ij| ≤ M` (`D > 0`),
then `entryBound Q k j ≤ d! · max(M, 1)^d · M`. Indeed `(Q⁻¹)_kk Q_jj = adj(A)_kk A_jj / det A`,
`det A ≥ 1` is a positive integer, and `|adj(A)_kk| ≤ d! max(M, 1)^d` by the Leibniz formula. -/
theorem entryBound_le_of_int {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {D : ℕ} (hD : 0 < D)
    {A : Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i j, (A i j : ℚ) = D * Q i j) {M : ℕ}
    (hM : ∀ i j, |A i j| ≤ M) (k j : Fin d) :
    entryBound Q k j ≤ d.factorial * max M 1 ^ d * M := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := k.pos; omega⟩
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hAQ : ratMat A = (D : ℚ) • Q := by
    ext i j
    show ((A i j : ℤ) : ℚ) = _
    rw [hA, Matrix.smul_apply, smul_eq_mul]
  have hdet : ((A.det : ℤ) : ℚ) = (D : ℚ) ^ (e + 1) * Q.det := by
    have h := RingHom.map_det (Int.castRingHom ℚ) A
    rw [eq_intCast] at h
    rw [h]
    show (ratMat A).det = _
    rw [hAQ, Matrix.det_smul, Fintype.card_fin]
  have hadj : ((A.adjugate k k : ℤ) : ℚ) = (D : ℚ) ^ e * Q.adjugate k k := by
    have h := congrFun (congrFun (RingHom.map_adjugate (Int.castRingHom ℚ) A) k) k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at h
    rw [h]
    show (ratMat A).adjugate k k = _
    rw [hAQ, Matrix.adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel, Matrix.smul_apply,
      smul_eq_mul]
  have hdetpos : 0 < Q.det := hQ.det_pos
  have hdetA : (1 : ℚ) ≤ (A.det : ℚ) := by
    have h1 : (0 : ℚ) < (A.det : ℚ) := by rw [hdet]; positivity
    have h2 : (0 : ℤ) < A.det := by exact_mod_cast h1
    have h3 : (1 : ℤ) ≤ A.det := h2
    exact_mod_cast h3
  have hkey : Q⁻¹ k k * Q j j = (A.adjugate k k : ℚ) * (A j j : ℚ) / (A.det : ℚ) := by
    rw [← adjugate_div_det, hadj, hdet, hA]
    field_simp
    ring
  have hadjle : |A.adjugate k k| ≤ (((e + 1).factorial * max M 1 ^ (e + 1) : ℕ) : ℤ) := by
    rw [Matrix.adjugate_apply]
    have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := A.updateRow k (Pi.single k 1))
      (x := ((max M 1 : ℕ) : ℤ)) (fun i' j' => by
        rw [AbsoluteValue.abs_apply, Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · simp
          · simp
        · exact (hM i' j').trans (by exact_mod_cast le_max_left M 1))
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
    exact_mod_cast h
  have hnum : (A.adjugate k k : ℚ) * (A j j : ℚ) ≤
      (((e + 1).factorial * max M 1 ^ (e + 1) * M : ℕ) : ℚ) := by
    have ha : |(A.adjugate k k : ℚ)| ≤ (((e + 1).factorial * max M 1 ^ (e + 1) : ℕ) : ℚ) := by
      rw [← Int.cast_abs]
      exact_mod_cast hadjle
    have hb : |(A j j : ℚ)| ≤ (M : ℚ) := by
      rw [← Int.cast_abs]
      exact_mod_cast hM j j
    calc (A.adjugate k k : ℚ) * (A j j : ℚ) ≤ |(A.adjugate k k : ℚ) * (A j j : ℚ)| :=
          le_abs_self _
      _ = |(A.adjugate k k : ℚ)| * |(A j j : ℚ)| := abs_mul _ _
      _ ≤ (((e + 1).factorial * max M 1 ^ (e + 1) : ℕ) : ℚ) * (M : ℚ) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = (((e + 1).factorial * max M 1 ^ (e + 1) * M : ℕ) : ℚ) := by push_cast; ring
  have hq : Q⁻¹ k k * Q j j ≤ (((e + 1).factorial * max M 1 ^ (e + 1) * M : ℕ) : ℚ) := by
    rw [hkey]
    rcases le_or_gt 0 ((A.adjugate k k : ℚ) * (A j j : ℚ)) with h0 | h0
    · exact (div_le_self h0 hdetA).trans hnum
    · exact (div_nonpos_of_nonpos_of_nonneg h0.le (by linarith)).trans (by positivity)
  rw [entryBound, adjugate_div_det]
  refine (Nat.sqrt_le_self _).trans ?_
  rw [Int.toNat_le, Int.floor_le_iff]
  push_cast at hq ⊢
  linarith

/-- **`B` is polynomial in the bit size of the input**: if `D Q = A` is integral with
`|A_ij| ≤ M`, `‖x‖_∞ ≤ X` and `‖y‖_∞ ≤ Y`, then `B ≤ max Y (d · d! max(M, 1)^d M · X)`; with
`steps B ≤ log₂ B + 2` (`steps_le_log`) the number of lifting steps is
`O(log Y + d log d + d log max(M, 1) + log X)`. -/
theorem bound_le_of_int {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {D : ℕ} (hD : 0 < D)
    {A : Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i j, (A i j : ℚ) = D * Q i j) {M : ℕ}
    (hM : ∀ i j, |A i j| ≤ M) {x y : Fin d → ℤ} {X Y : ℕ} (hX : ∀ j, (x j).natAbs ≤ X)
    (hY : ∀ k, (y k).natAbs ≤ Y) :
    bound Q x y ≤ max Y (d * (d.factorial * max M 1 ^ d * M * X)) :=
  bound_le (fun k j => entryBound_le_of_int hQ hD hA hM k j) hX hY

/-! ### An integral step bound -/

/-- The least common multiple of the denominators of the entries of `Q`. -/
def qDen (Q : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  Finset.univ.lcm fun p : Fin d × Fin d => (Q p.1 p.2).den

/-- The integral matrix `qDen Q • Q`: the entry `(i, j)` is `(qDen Q / den) · num`. -/
def qInt (Q : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => ((qDen Q / (Q i j).den : ℕ) : ℤ) * (Q i j).num

/-- The largest magnitude of an entry of `qInt Q`. -/
def qMax (Q : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  Finset.univ.sup fun p : Fin d × Fin d => (qInt Q p.1 p.2).natAbs

/-- The largest magnitude of an entry of an integer vector. -/
def vecMax (x : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun j => (x j).natAbs

/-- **The integral step bound** of `vecTransporter`: `max Y (d · (d! · max(M, 1)^d · M · X))`
for `M = qMax Q`, `X = vecMax x` and `Y = vecMax y`, the right side of `bound_le_of_int` for the
integral matrix `qInt Q = qDen Q • Q`. Every quantity is a maximum, a factorial, a power or a
product of integers. -/
def intBound (Q : Matrix (Fin d) (Fin d) ℚ) (x y : Fin d → ℤ) : ℕ :=
  max (vecMax y) (d * (d.factorial * max (qMax Q) 1 ^ d * qMax Q * vecMax x))

/-- The denominators divide `qDen`. -/
theorem den_dvd_qDen (Q : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) : (Q i j).den ∣ qDen Q :=
  Finset.dvd_lcm (f := fun p : Fin d × Fin d => (Q p.1 p.2).den) (Finset.mem_univ (i, j))

/-- `qDen` is positive. -/
theorem qDen_pos (Q : Matrix (Fin d) (Fin d) ℚ) : 0 < qDen Q := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [qDen, Finset.lcm_eq_zero_iff] at h
  obtain ⟨p, -, hp⟩ := h
  exact (Q p.1 p.2).den_nz hp

/-- `qInt Q = qDen Q • Q`. -/
theorem qInt_cast (Q : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    ((qInt Q i j : ℤ) : ℚ) = qDen Q * Q i j := by
  have hd : ((Q i j).den : ℚ) ≠ 0 := by exact_mod_cast (Q i j).den_nz
  calc ((qInt Q i j : ℤ) : ℚ) = ((qDen Q / (Q i j).den : ℕ) : ℚ) * (Q i j).num := by
        rw [show qInt Q i j = ((qDen Q / (Q i j).den : ℕ) : ℤ) * (Q i j).num from rfl,
          Int.cast_mul, Int.cast_natCast]
    _ = qDen Q / (Q i j).den * (Q i j).num := by rw [Nat.cast_div (den_dvd_qDen Q i j) hd]
    _ = qDen Q * ((Q i j).num / (Q i j).den) := by ring
    _ = qDen Q * Q i j := by rw [Rat.num_div_den]

/-- The entries of `qInt Q` are bounded by `qMax Q`. -/
theorem abs_qInt_le (Q : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) : |qInt Q i j| ≤ (qMax Q : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun p : Fin d × Fin d => (qInt Q p.1 p.2).natAbs)
    (Finset.mem_univ (i, j)))

/-- The entries of `x` are bounded by `vecMax x`. -/
theorem natAbs_le_vecMax (x : Fin d → ℤ) (j : Fin d) : (x j).natAbs ≤ vecMax x :=
  Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ j)

/-- **`B ≤ intBound`**, by `bound_le_of_int` for `qInt Q = qDen Q • Q`. -/
theorem bound_le_intBound {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) (x y : Fin d → ℤ) :
    bound Q x y ≤ intBound Q x y :=
  bound_le_of_int hQ (qDen_pos Q) (qInt_cast Q) (abs_qInt_le Q) (natAbs_le_vecMax x)
    (natAbs_le_vecMax y)

/-- **`2B < 2^(steps (intBound Q x y))`**: the integral step count suffices. -/
theorem two_mul_bound_lt_two_pow_steps {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (x y : Fin d → ℤ) : 2 * bound Q x y < 2 ^ steps (intBound Q x y) :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 2 (bound_le_intBound hQ x y)) (two_mul_lt_two_pow_steps _)

/-- For a `Q`-isometry `g`, `[g x]` and `[y]` agree modulo `2^(steps (intBound Q x y))` exactly
when `g x = y`. -/
theorem vecModEq_intSteps_iff {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {g : GL (Fin d) ℤ}
    (hg : IsQIsometry Q g) (x y : Fin d → ℤ) :
    VecModEq (2 ^ steps (intBound Q x y)) (g.1 *ᵥ x) y ↔ g.1 *ᵥ x = y := by
  refine ⟨eq_of_vecModEq (two_mul_bound_lt_two_pow_steps hQ x y)
    (natAbs_mulVec_le_bound hQ hg x y) (natAbs_le_bound Q x y), fun h => ?_⟩
  rw [h]
  exact VecModEq.refl y

end TwoAdic

open TwoAdic

/-! ### One vector equation -/

/-- **Lemma 11 for one equation** `u x = y` with integer vectors: `TwoAdic.steps B` lifting steps
from `(a, H)` at level `0`, for the integral bound `B = TwoAdic.intBound Q x y`, which is at least
the bound `TwoAdic.bound Q x y` from Eq. (20) (`TwoAdic.bound_le_intBound`). The result is `none`
(empty transporter) or a compact coset `(a', H')`. -/
def vecTransporter (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (a : GL (Fin d) ℤ)
    (H : List (GL (Fin d) ℤ)) (x y : Fin d → ℤ) : Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) :=
  TwoAdic.iter O x y (TwoAdic.steps (TwoAdic.intBound Q x y)) 0 a H

/-- The two halves of the correctness of `vecTransporter`, with the stabilizer of the output. -/
theorem vecTransporter_spec (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (ha : IsQIsometry Q a)
    (hH : ∀ h ∈ H, IsQIsometry Q h) (x y : Fin d → ℤ) :
    (vecTransporter O Q a H x y = none →
      ¬∃ u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)), u.1 *ᵥ x = y) ∧
    ∀ a' H', vecTransporter O Q a H x y = some (a', H') →
      IsQIsometry Q a' ∧ (∀ h ∈ H', IsQIsometry Q h) ∧
      {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧ u.1 *ᵥ x = y} =
        a' • (Subgroup.closure {h | h ∈ H'} : Set (GL (Fin d) ℤ)) ∧
      Subgroup.closure {h | h ∈ H'} =
        Subgroup.closure {h | h ∈ H} ⊓ modStab (2 ^ steps (intBound Q x y)) x := by
  have hspec := iter_spec O hQ (x := x) (y := y) (a₀ := a) (H₀ := H) (steps (intBound Q x y)) 0 a
    H ha hH (invariant_zero x y a H)
  rw [Nat.zero_add] at hspec
  have hset : {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧
      VecModEq (2 ^ steps (intBound Q x y)) (u.1 *ᵥ x) y} =
      {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧ u.1 *ᵥ x = y} := by
    ext u
    exact and_congr_right fun hu =>
      vecModEq_intSteps_iff hQ (isQIsometry_of_mem_smul ha hH hu) x y
  refine ⟨fun h ⟨u, hu, hux⟩ => hspec.1 h ⟨u, hu, ?_⟩, fun a' H' h => ?_⟩
  · rw [hux]
    exact VecModEq.refl y
  · obtain ⟨h1, h2, h3, h4⟩ := hspec.2 a' H' h
    exact ⟨h1, h2, by rw [← hset, h3], h4⟩

/-- **Lemma 11, one equation, empty case**: `vecTransporter` returns `none` exactly when no
`u ∈ a⟨H⟩` satisfies `u x = y`. -/
theorem vecTransporter_eq_none_iff (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (ha : IsQIsometry Q a)
    (hH : ∀ h ∈ H, IsQIsometry Q h) (x y : Fin d → ℤ) :
    vecTransporter O Q a H x y = none ↔
      ¬∃ u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)), u.1 *ᵥ x = y := by
  refine ⟨(vecTransporter_spec O hQ ha hH x y).1, fun h => ?_⟩
  cases hv : vecTransporter O Q a H x y with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨-, -, hset, -⟩ := (vecTransporter_spec O hQ ha hH x y).2 p.1 p.2 hv
    have hmem := mem_smul_closure_self p.1 p.2
    rw [← hset] at hmem
    exact h ⟨p.1, hmem.1, hmem.2⟩

/-- **Lemma 11, one equation, compact coset**: a returned pair `(a', H')` is a compact coset for
the transporter, `{u ∈ a⟨H⟩ : u x = y} = a'⟨H'⟩`. -/
theorem vecTransporter_eq_some (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (ha : IsQIsometry Q a)
    (hH : ∀ h ∈ H, IsQIsometry Q h) {x y : Fin d → ℤ} {a' : GL (Fin d) ℤ}
    {H' : List (GL (Fin d) ℤ)} (h : vecTransporter O Q a H x y = some (a', H')) :
    {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧ u.1 *ᵥ x = y} =
      a' • (Subgroup.closure {h | h ∈ H'} : Set (GL (Fin d) ℤ)) :=
  ((vecTransporter_spec O hQ ha hH x y).2 a' H' h).2.2.1

/-- The output of `vecTransporter` consists of `Q`-isometries. -/
theorem isQIsometry_of_vecTransporter_eq_some (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h) {x y : Fin d → ℤ}
    {a' : GL (Fin d) ℤ} {H' : List (GL (Fin d) ℤ)}
    (h : vecTransporter O Q a H x y = some (a', H')) :
    IsQIsometry Q a' ∧ ∀ h ∈ H', IsQIsometry Q h :=
  ⟨((vecTransporter_spec O hQ ha hH x y).2 a' H' h).1,
    ((vecTransporter_spec O hQ ha hH x y).2 a' H' h).2.1⟩

/-- **Source stabilizer**: the output generators generate the stabilizer of `x` in `⟨H⟩`. -/
theorem closure_of_vecTransporter_eq_some (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h) {x y : Fin d → ℤ}
    {a' : GL (Fin d) ℤ} {H' : List (GL (Fin d) ℤ)}
    (h : vecTransporter O Q a H x y = some (a', H')) (g : GL (Fin d) ℤ) :
    g ∈ Subgroup.closure {h | h ∈ H'} ↔ g ∈ Subgroup.closure {h | h ∈ H} ∧ g.1 *ᵥ x = x := by
  rw [((vecTransporter_spec O hQ ha hH x y).2 a' H' h).2.2.2, Subgroup.mem_inf, mem_modStab]
  refine and_congr_right fun hg => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact eq_of_vecModEq (two_mul_bound_lt_two_pow_steps hQ x y)
      (natAbs_mulVec_le_bound hQ (closure_le_aut hH hg) x y) (natAbs_le_bound_left hQ x y) hx
  · rw [hx]
    exact VecModEq.refl x

/-! ### Rational tuples -/

/-- The least common multiple of the denominators of a rational vector. -/
def denLcm (x : Fin d → ℚ) : ℕ :=
  Finset.univ.lcm fun j => (x j).den

/-- A common denominator of the equation `u x = y` of rational vectors. -/
def eqDen (x y : Fin d → ℚ) : ℕ :=
  Nat.lcm (denLcm x) (denLcm y)

/-- **Clearing the denominator `c`**: the integer vector `c x`, when every denominator of `x`
divides `c` (`clearDen_cast`). -/
def clearDen (c : ℕ) (x : Fin d → ℚ) : Fin d → ℤ :=
  fun j => ((c / (x j).den : ℕ) : ℤ) * (x j).num

/-- The denominators divide `denLcm`. -/
theorem den_dvd_denLcm (x : Fin d → ℚ) (j : Fin d) : (x j).den ∣ denLcm x :=
  Finset.dvd_lcm (Finset.mem_univ j)

/-- `denLcm` is positive. -/
theorem denLcm_pos (x : Fin d → ℚ) : 0 < denLcm x := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [denLcm, Finset.lcm_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h
  exact (x j).den_nz hj

/-- `eqDen` is positive. -/
theorem eqDen_pos (x y : Fin d → ℚ) : 0 < eqDen x y :=
  Nat.lcm_pos (denLcm_pos x) (denLcm_pos y)

/-- The denominators of `x` divide `eqDen x y`. -/
theorem den_dvd_eqDen_left (x y : Fin d → ℚ) (j : Fin d) : (x j).den ∣ eqDen x y :=
  (den_dvd_denLcm x j).trans (Nat.dvd_lcm_left _ _)

/-- The denominators of `y` divide `eqDen x y`. -/
theorem den_dvd_eqDen_right (x y : Fin d → ℚ) (j : Fin d) : (y j).den ∣ eqDen x y :=
  (den_dvd_denLcm y j).trans (Nat.dvd_lcm_right _ _)

/-- The entries of `clearDen c x` are those of `c x`. -/
theorem clearDen_cast {c : ℕ} {x : Fin d → ℚ} (hc : ∀ j, (x j).den ∣ c) (j : Fin d) :
    ((clearDen c x j : ℤ) : ℚ) = c * x j := by
  have hd : ((x j).den : ℚ) ≠ 0 := by exact_mod_cast (x j).den_nz
  calc ((clearDen c x j : ℤ) : ℚ) = ((c / (x j).den : ℕ) : ℚ) * (x j).num := by
        rw [show clearDen c x j = ((c / (x j).den : ℕ) : ℤ) * (x j).num from rfl, Int.cast_mul,
          Int.cast_natCast]
    _ = c / (x j).den * (x j).num := by rw [Nat.cast_div (hc j) hd]
    _ = c * ((x j).num / (x j).den) := by ring
    _ = c * x j := by rw [Rat.num_div_den]

/-- **Clearing denominators** does not change an equation `u x = y`. -/
theorem ratMat_mulVec_eq_iff {c : ℕ} (hc : 0 < c) {x y : Fin d → ℚ} (hx : ∀ j, (x j).den ∣ c)
    (hy : ∀ j, (y j).den ∣ c) (u : Matrix (Fin d) (Fin d) ℤ) :
    ratMat u *ᵥ x = y ↔ u *ᵥ clearDen c x = clearDen c y := by
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have key : ∀ j, (((u *ᵥ clearDen c x) j : ℤ) : ℚ) = c * (ratMat u *ᵥ x) j := by
    intro j
    have h1 : (((u *ᵥ clearDen c x) j : ℤ) : ℚ) =
        (ratMat u *ᵥ ((fun z : ℤ => (z : ℚ)) ∘ clearDen c x)) j :=
      RingHom.map_mulVec (Int.castRingHom ℚ) u (clearDen c x) j
    rw [h1]
    have h2 : ((fun z : ℤ => (z : ℚ)) ∘ clearDen c x) = (c : ℚ) • x :=
      funext fun k => by
        rw [Function.comp_apply, clearDen_cast hx k, Pi.smul_apply, smul_eq_mul]
    rw [h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h
    funext j
    apply Int.cast_injective (α := ℚ)
    rw [key j, h, clearDen_cast hy j]
  · intro h
    funext j
    have hj := key j
    rw [h, clearDen_cast hy j] at hj
    exact (mul_left_cancel₀ hc0 hj).symm

/-- **Lemma 11 (tuples)**: the transporter `{u ∈ a⟨H⟩ : u xⱼ = yⱼ for all j}` for lists of rational
vectors, intersecting with one equation at a time (`vecTransporter`, after clearing a common
denominator of each equation). Lists of different lengths give `none`. -/
def tupleTransporter (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) :
    GL (Fin d) ℤ → List (GL (Fin d) ℤ) → List (Fin d → ℚ) → List (Fin d → ℚ) →
      Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ))
  | a, H, [], [] => some (a, H)
  | a, H, x :: xs, y :: ys =>
    (vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y)).bind
      fun p => tupleTransporter O Q p.1 p.2 xs ys
  | _, _, [], _ :: _ => none
  | _, _, _ :: _, [] => none

/-- The two halves of the correctness of `tupleTransporter`. -/
theorem tupleTransporter_spec (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) (xs : List (Fin d → ℚ)) :
    ∀ (ys : List (Fin d → ℚ)) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)), IsQIsometry Q a →
      (∀ h ∈ H, IsQIsometry Q h) →
      (tupleTransporter O Q a H xs ys = none ↔
        ¬∃ u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)),
          xs.map (fun x => ratMat u.1 *ᵥ x) = ys) ∧
      ∀ a' H', tupleTransporter O Q a H xs ys = some (a', H') →
        IsQIsometry Q a' ∧ (∀ h ∈ H', IsQIsometry Q h) ∧
        {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧
          xs.map (fun x => ratMat u.1 *ᵥ x) = ys} =
          a' • (Subgroup.closure {h | h ∈ H'} : Set (GL (Fin d) ℤ)) := by
  induction xs with
  | nil =>
    intro ys a H ha hH
    cases ys with
    | nil =>
      refine ⟨⟨fun h => absurd h (Option.some_ne_none _), fun h => ?_⟩, fun a' H' h => ?_⟩
      · exact absurd ⟨a, mem_smul_closure_self a H, rfl⟩ h
      · simp only [tupleTransporter, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨ha, hH, ?_⟩
        ext u
        simp only [List.map_nil, and_true, Set.mem_ofPred_eq]
    | cons y ys =>
      refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun a' H' h => ?_⟩
      · rintro ⟨u, -, hu⟩
        simp at hu
      · simp [tupleTransporter] at h
  | cons x xs ih =>
    intro ys a H ha hH
    cases ys with
    | nil =>
      refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun a' H' h => ?_⟩
      · rintro ⟨u, -, hu⟩
        simp at hu
      · simp [tupleTransporter] at h
    | cons y ys =>
      have hequiv : ∀ u : GL (Fin d) ℤ, ratMat u.1 *ᵥ x = y ↔
          u.1 *ᵥ clearDen (eqDen x y) x = clearDen (eqDen x y) y :=
        fun u => ratMat_mulVec_eq_iff (eqDen_pos x y) (den_dvd_eqDen_left x y)
          (den_dvd_eqDen_right x y) u.1
      have hcons : ∀ u : GL (Fin d) ℤ, (x :: xs).map (fun x => ratMat u.1 *ᵥ x) = y :: ys ↔
          u.1 *ᵥ clearDen (eqDen x y) x = clearDen (eqDen x y) y ∧
            xs.map (fun x => ratMat u.1 *ᵥ x) = ys := by
        intro u
        rw [List.map_cons, List.cons.injEq, hequiv]
      cases hv : vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y) with
      | none =>
        have hne := (vecTransporter_eq_none_iff O hQ ha hH _ _).1 hv
        refine ⟨⟨fun _ ⟨u, hu, hux⟩ => hne ⟨u, hu, ((hcons u).1 hux).1⟩, fun _ => ?_⟩,
          fun a' H' h => ?_⟩
        · simp [tupleTransporter, hv]
        · simp [tupleTransporter, hv] at h
      | some p =>
        have hset := vecTransporter_eq_some O hQ ha hH hv
        obtain ⟨hp1, hp2⟩ := isQIsometry_of_vecTransporter_eq_some O hQ ha hH hv
        have htup : tupleTransporter O Q a H (x :: xs) (y :: ys) =
            tupleTransporter O Q p.1 p.2 xs ys := by
          simp only [tupleTransporter, hv, Option.bind_some]
        have hmem : ∀ u, u ∈ p.1 • (Subgroup.closure {h | h ∈ p.2} : Set (GL (Fin d) ℤ)) ↔
            u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧
              u.1 *ᵥ clearDen (eqDen x y) x = clearDen (eqDen x y) y := by
          intro u
          rw [← hset]
          rfl
        obtain ⟨ih1, ih2⟩ := ih ys p.1 p.2 hp1 hp2
        rw [htup]
        refine ⟨ih1.trans ⟨fun h ⟨u, hu, hux⟩ => ?_, fun h ⟨u, hu, hux⟩ => ?_⟩,
          fun a' H' h => ?_⟩
        · obtain ⟨hu1, hu2⟩ := (hcons u).1 hux
          exact h ⟨u, (hmem u).2 ⟨hu, hu1⟩, hu2⟩
        · obtain ⟨hu1, hu2⟩ := (hmem u).1 hu
          exact h ⟨u, hu1, (hcons u).2 ⟨hu2, hux⟩⟩
        · obtain ⟨h1, h2, h3⟩ := ih2 a' H' h
          refine ⟨h1, h2, ?_⟩
          rw [← h3]
          ext u
          simp only [Set.mem_ofPred_eq]
          rw [hcons, hmem, and_assoc]

/-- **Lemma 11, empty case**: `tupleTransporter` returns `none` exactly when no `u ∈ a⟨H⟩` maps
the tuple `xs` to the tuple `ys`. -/
theorem tupleTransporter_eq_none_iff (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (ha : IsQIsometry Q a)
    (hH : ∀ h ∈ H, IsQIsometry Q h) (xs ys : List (Fin d → ℚ)) :
    tupleTransporter O Q a H xs ys = none ↔
      ¬∃ u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)),
        xs.map (fun x => ratMat u.1 *ᵥ x) = ys :=
  (tupleTransporter_spec O hQ xs ys a H ha hH).1

/-- **Lemma 11, compact coset**: a returned pair `(a', H')` satisfies
`{u ∈ a⟨H⟩ : u xⱼ = yⱼ for all j} = a'⟨H'⟩`. -/
theorem tupleTransporter_eq_some (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} (ha : IsQIsometry Q a)
    (hH : ∀ h ∈ H, IsQIsometry Q h) {xs ys : List (Fin d → ℚ)} {a' : GL (Fin d) ℤ}
    {H' : List (GL (Fin d) ℤ)} (h : tupleTransporter O Q a H xs ys = some (a', H')) :
    {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧
      xs.map (fun x => ratMat u.1 *ᵥ x) = ys} =
      a' • (Subgroup.closure {h | h ∈ H'} : Set (GL (Fin d) ℤ)) :=
  ((tupleTransporter_spec O hQ xs ys a H ha hH).2 a' H' h).2.2

/-- The output of `tupleTransporter` consists of `Q`-isometries. -/
theorem isQIsometry_of_tupleTransporter_eq_some (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h) {xs ys : List (Fin d → ℚ)}
    {a' : GL (Fin d) ℤ} {H' : List (GL (Fin d) ℤ)}
    (h : tupleTransporter O Q a H xs ys = some (a', H')) :
    IsQIsometry Q a' ∧ ∀ h ∈ H', IsQIsometry Q h :=
  ⟨((tupleTransporter_spec O hQ xs ys a H ha hH).2 a' H' h).1,
    ((tupleTransporter_spec O hQ xs ys a H ha hH).2 a' H' h).2.1⟩

/-- **Source stabilizer of a compact coset**: if `a'⟨H'⟩ = {u ∈ a⟨H⟩ : P u}`, then
`g ∈ ⟨H'⟩ ↔ g ∈ ⟨H⟩ ∧ P (a' g)`. -/
theorem mem_closure_iff_of_smul_eq {a a' : GL (Fin d) ℤ} {H H' : List (GL (Fin d) ℤ)}
    {P : GL (Fin d) ℤ → Prop}
    (h : {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧ P u} =
      a' • (Subgroup.closure {h | h ∈ H'} : Set (GL (Fin d) ℤ))) (g : GL (Fin d) ℤ) :
    g ∈ Subgroup.closure {h | h ∈ H'} ↔ g ∈ Subgroup.closure {h | h ∈ H} ∧ P (a' * g) := by
  have ha' : a' ∈ {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧ P u} := by
    rw [h]
    exact mem_smul_closure_self a' H'
  obtain ⟨h₀, hh₀, rfl⟩ := Set.mem_smul_set.1 ha'.1
  have key : ∀ u, (a • h₀) * u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ↔
      u ∈ Subgroup.closure {h | h ∈ H} := by
    intro u
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel_left, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ hh₀]
  constructor
  · intro hg
    have hmem : (a • h₀) * g ∈ (a • h₀) • (Subgroup.closure {h | h ∈ H'} : Set (GL (Fin d) ℤ)) :=
      Set.smul_mem_smul_set hg
    rw [← h] at hmem
    exact ⟨(key g).1 hmem.1, hmem.2⟩
  · rintro ⟨hg, hP⟩
    have hmem : (a • h₀) * g ∈
        {u | u ∈ a • (Subgroup.closure {h | h ∈ H} : Set (GL (Fin d) ℤ)) ∧ P u} :=
      ⟨(key g).2 hg, hP⟩
    rw [h] at hmem
    obtain ⟨k, hk, hkg⟩ := Set.mem_smul_set.1 hmem
    rw [smul_eq_mul, mul_right_inj] at hkg
    rwa [← hkg]

/-- **Source stabilizer for tuples**: the output generators generate the stabilizer of the tuple
`xs` in `⟨H⟩`. -/
theorem closure_of_tupleTransporter_eq_some (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h) {xs ys : List (Fin d → ℚ)}
    {a' : GL (Fin d) ℤ} {H' : List (GL (Fin d) ℤ)}
    (h : tupleTransporter O Q a H xs ys = some (a', H')) (g : GL (Fin d) ℤ) :
    g ∈ Subgroup.closure {h | h ∈ H'} ↔
      g ∈ Subgroup.closure {h | h ∈ H} ∧ xs.map (fun x => ratMat g.1 *ᵥ x) = xs := by
  have hset := tupleTransporter_eq_some O hQ ha hH h
  rw [mem_closure_iff_of_smul_eq hset g]
  have ha' : xs.map (fun x => ratMat a'.1 *ᵥ x) = ys := by
    have hmem := mem_smul_closure_self a' H'
    rw [← hset] at hmem
    exact hmem.2
  refine and_congr_right fun _ => ?_
  have hcomp : (fun x => ratMat (a' * g).1 *ᵥ x) =
      (fun x => ratMat a'.1 *ᵥ x) ∘ (fun x => ratMat g.1 *ᵥ x) := by
    funext x
    rw [Function.comp_apply, Units.val_mul, ratMat_mul, Matrix.mulVec_mulVec]
  have hinj : Function.Injective fun x : Fin d → ℚ => ratMat a'.1 *ᵥ x := by
    refine Function.LeftInverse.injective (g := fun x => ratMat a'⁻¹.1 *ᵥ x) fun x => ?_
    show ratMat a'⁻¹.1 *ᵥ (ratMat a'.1 *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← ratMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      ratMat_one, Matrix.one_mulVec]
  rw [← ha', hcomp, ← List.map_map]
  exact (List.map_injective_iff.2 hinj).eq_iff

/-! ### Bounds -/

namespace TwoAdic

section Bounds

/-- The image of a finite subgroup has at most as many elements. -/
theorem card_map_le_of_finite {G P : Type*} [Group G] [Group P] (f : G →* P) (K : Subgroup G)
    [Finite K] : Nat.card (K.map f) ≤ Nat.card K :=
  Nat.card_le_card_of_surjective (fun k : K => (⟨f k, Subgroup.mem_map_of_mem f k.2⟩ : K.map f))
    (by
      rintro ⟨_, k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩)

/-- A group of `Q`-isometries is finite. -/
theorem finite_of_le_aut {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {K : Subgroup (GL (Fin d) ℤ)} (hK : K ≤ aut Q) : Finite K :=
  have : Finite (aut Q) := finite_aut hQ
  Finite.of_injective _ (Subgroup.inclusion_injective hK)

/-- **`|G| ≤ 3^(d²)`** for a group `G` of `Q`-isometries: it embeds into the `d × d` matrices over
`ℤ/3` (Lemma 8). -/
theorem card_le_of_le_aut {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {K : Subgroup (GL (Fin d) ℤ)} (hK : K ≤ aut Q) : Nat.card K ≤ 3 ^ (d * d) := by
  have hinj : Function.Injective fun k : K => (mod3Mat k.1.1 : Fin d → Fin d → ZMod 3) := by
    intro k₁ k₂ h
    exact Subtype.ext (permOf3_injOn hQ (hK k₁.2) (hK k₂.2) (permOf3_eq_permOf3_iff.2 h))
  calc Nat.card K ≤ Nat.card (Fin d → Fin d → ZMod 3) := Nat.card_le_card_of_injective _ hinj
    _ = 3 ^ (d * d) := by rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]

/-- Groups generated by permutation images in `Sym(M/3M)` have at most `3^(d²)` elements:
`permOf3 g` depends only on `g mod 3`. -/
theorem card_closure_map_permOf3_le (L : List (GL (Fin d) ℤ)) :
    Nat.card (Subgroup.closure {π | π ∈ L.map permOf3}) ≤ 3 ^ (d * d) := by
  have hle : Subgroup.closure {π | π ∈ L.map permOf3} ≤ (permOf3 (d := d)).range := by
    rw [Subgroup.closure_le]
    rintro π hπ
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hπ
    exact MonoidHom.mem_range.2 ⟨g, rfl⟩
  have hinj : Function.Injective fun π : (permOf3 (d := d)).range =>
      (mod3Mat (Classical.choose (MonoidHom.mem_range.1 π.2)).1 : Fin d → Fin d → ZMod 3) := by
    intro π₁ π₂ h
    have e1 := Classical.choose_spec (MonoidHom.mem_range.1 π₁.2)
    have e2 := Classical.choose_spec (MonoidHom.mem_range.1 π₂.2)
    apply Subtype.ext
    rw [← e1, ← e2]
    exact permOf3_eq_permOf3_iff.2 h
  calc Nat.card (Subgroup.closure {π | π ∈ L.map permOf3}) ≤ Nat.card (permOf3 (d := d)).range :=
        Subgroup.card_le_of_le hle
    _ ≤ Nat.card (Fin d → Fin d → ZMod 3) := Nat.card_le_card_of_injective _ hinj
    _ = 3 ^ (d * d) := by rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]

/-- **Pruning with `matMem` bounds the list** by `log₂ 3^(d²)`. -/
theorem length_pruneBy_permOf3_le (O : MembershipOracle) (L : List (GL (Fin d) ℤ)) :
    (PermGroup.pruneBy O permOf3 L).length ≤ Nat.log 2 (3 ^ (d * d)) :=
  (PermGroup.length_pruneBy_le O permOf3 L).trans
    (Nat.log_mono_right (card_closure_map_permOf3_le L))

/-- **Pruning with `matMem` bounds the list** by `log₂` of the order of the generated group, for
`Q`-isometries. -/
theorem length_pruneBy_permOf3_le_card (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {K : List (GL (Fin d) ℤ)} (hK : ∀ k ∈ K, IsQIsometry Q k) :
    (PermGroup.pruneBy O permOf3 K).length ≤
      Nat.log 2 (Nat.card (Subgroup.closure {g | g ∈ K})) := by
  refine (PermGroup.length_pruneBy_le O permOf3 K).trans (Nat.log_mono_right ?_)
  rw [setOf_mem_map, ← MonoidHom.map_closure]
  have := finite_of_le_aut hQ (closure_le_aut hK)
  exact card_map_le_of_finite permOf3 _

/-- `log₂ 3^(d²) ≤ 2 d²`. -/
theorem log_three_pow_le (d : ℕ) : Nat.log 2 (3 ^ (d * d)) ≤ 2 * (d * d) :=
  calc Nat.log 2 (3 ^ (d * d)) ≤ Nat.log 2 (2 ^ (2 * (d * d))) := by
        apply Nat.log_mono_right
        calc 3 ^ (d * d) ≤ (2 ^ 2) ^ (d * d) := Nat.pow_le_pow_left (by norm_num) _
          _ = 2 ^ (2 * (d * d)) := (pow_mul 2 2 (d * d)).symm
    _ = 2 * (d * d) := Nat.log_pow (by norm_num) _

/-- `log₂ 3^(d²) ≤ d² log₂ 3`, the paper's bound `log₂ |G| ≤ d² log₂ 3`. -/
theorem log_three_pow_le_real (d : ℕ) :
    (Nat.log 2 (3 ^ (d * d)) : ℝ) ≤ ((d * d : ℕ) : ℝ) * Real.logb 2 3 := by
  have h := Real.natLog_le_logb (3 ^ (d * d)) 2
  rw [Nat.cast_pow, Real.logb_pow] at h
  exact_mod_cast h

end Bounds

/-! #### Steps -/

/-- **Number of lifting steps**: `steps B ≤ log₂ B + 2`, that is `O(log B)`. -/
theorem steps_le_log (B : ℕ) : steps B ≤ Nat.log 2 B + 2 := by
  have := Nat.size_le_log_two_add_one B
  rw [steps]
  omega

/-- For `B ≥ 1` the loop runs exactly while `2ⁱ ≤ 2B`: every step `i < steps B` has
`2ⁱ ≤ 2B` (and `2B < 2^(steps B)` by `two_mul_lt_two_pow_steps`). -/
theorem two_pow_le_of_lt_steps {B i : ℕ} (hB : 1 ≤ B) (hi : i < steps B) : 2 ^ i ≤ 2 * B := by
  have hs : 0 < Nat.size B := Nat.size_pos.2 hB
  have h1 : 2 ^ (Nat.size B - 1) ≤ B := Nat.lt_size.1 (by omega)
  have h2 : 2 ^ i ≤ 2 ^ Nat.size B := Nat.pow_le_pow_right two_pos (by rw [steps] at hi; omega)
  have h3 : 2 ^ Nat.size B = 2 * 2 ^ (Nat.size B - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  omega

/-! #### Generators -/

/-- The new generators of a step are `stabGens`. -/
theorem snd_of_step_eq_some {O : MembershipOracle} {i : ℕ} {x y : Fin d → ℤ}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} {p : GL (Fin d) ℤ × List (GL (Fin d) ℤ)}
    (h : step O i x y a H = some p) : p.2 = stabGens O i x H := by
  rw [step, Option.map_eq_some_iff] at h
  obtain ⟨e, -, rfl⟩ := h
  rfl

/-- **Generator count of a step**: at most `log₂ 3^(d²)`. -/
theorem length_of_step_eq_some {O : MembershipOracle} {i : ℕ} {x y : Fin d → ℤ}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} {p : GL (Fin d) ℤ × List (GL (Fin d) ℤ)}
    (h : step O i x y a H = some p) : p.2.length ≤ Nat.log 2 (3 ^ (d * d)) := by
  rw [snd_of_step_eq_some h]
  exact length_pruneBy_permOf3_le O _

/-- **Generator count of a step**: at most `log₂ |⟨H⟩|`, for `Q`-isometries `H`. -/
theorem length_of_step_eq_some_le_card {O : MembershipOracle} {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {i : ℕ} {x y : Fin d → ℤ} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (hH : ∀ h ∈ H, IsQIsometry Q h) {p : GL (Fin d) ℤ × List (GL (Fin d) ℤ)}
    (h : step O i x y a H = some p) :
    p.2.length ≤ Nat.log 2 (Nat.card (Subgroup.closure {h | h ∈ H})) := by
  rw [snd_of_step_eq_some h, stabGens]
  have hK : ∀ k ∈ (PermGroup.pstab O (H.map (comb i x)) [pt i x x]).map
      (fun z => SLP.eval H z.2), IsQIsometry Q k := by
    intro k hk
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hk
    exact isQIsometry_eval hH z.2
  refine (length_pruneBy_permOf3_le_card O hQ hK).trans (Nat.log_mono_right ?_)
  have := finite_of_le_aut hQ (closure_le_aut hH)
  refine Subgroup.card_le_of_le ((Subgroup.closure_le _).2 fun k hk => ?_)
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hk
  exact SLP.eval_mem_closure H z.2

/-- After at least one step the generator list has at most `log₂ 3^(d²)` entries. -/
theorem length_of_iter_succ_eq_some (O : MembershipOracle) (x y : Fin d → ℤ) (n : ℕ) :
    ∀ (i : ℕ) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)) (a' : GL (Fin d) ℤ)
      (H' : List (GL (Fin d) ℤ)), iter O x y (n + 1) i a H = some (a', H') →
      H'.length ≤ Nat.log 2 (3 ^ (d * d)) := by
  induction n with
  | zero =>
    intro i a H a' H' h
    rw [iter] at h
    cases hs : step O i x y a H with
    | none => simp [hs] at h
    | some p =>
      simp only [hs, Option.bind_some, iter, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact length_of_step_eq_some hs
  | succ n ih =>
    intro i a H a' H' h
    rw [iter] at h
    cases hs : step O i x y a H with
    | none => simp [hs] at h
    | some p =>
      simp only [hs, Option.bind_some] at h
      exact ih (i + 1) p.1 p.2 a' H' h

/-! #### Oracle calls -/

/-- **Oracle calls of one step**: the orbit traversal makes none; if the target lift is found,
`pstab` on the combined action makes `pstabCalls` calls and the pruning with `matMem` makes one
call per lifted generator. -/
def stepCalls (O : MembershipOracle) (i : ℕ) (x y : Fin d → ℤ) (a : GL (Fin d) ℤ)
    (H : List (GL (Fin d) ℤ)) : ℕ :=
  if (search i x y a H).isSome then
    PermGroup.pstabCalls O (H.map (comb i x)) [pt i x x] +
      (PermGroup.pstab O (H.map (comb i x)) [pt i x x]).length
  else 0

/-- The combined permutations of generators in `Stab([x]ᵢ)` generate a group of order at most
`3^(d²)` (it is the faithful image of `⟨H⟩`). -/
theorem card_closure_map_comb_le {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {i : ℕ}
    {x : Fin d → ℤ} {H : List (GL (Fin d) ℤ)} (hH : ∀ h ∈ H, IsQIsometry Q h)
    (hHs : ∀ h ∈ H, h ∈ modStab (2 ^ i) x) :
    Nat.card (Subgroup.closure {π | π ∈ H.map (comb i x)}) ≤ 3 ^ (d * d) := by
  have hle : Subgroup.closure {h | h ∈ H} ≤ modStab (2 ^ i) x := (Subgroup.closure_le _).2 hHs
  have := finite_of_le_aut hQ (closure_le_aut hH)
  let φ : Subgroup.closure {h | h ∈ H} →* Equiv.Perm (Fin (3 ^ d + 2 ^ d)) :=
    (combHom i x).comp (Subgroup.inclusion hle)
  have hrange : Subgroup.closure {π | π ∈ H.map (comb i x)} ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro π hπ
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hπ
    exact MonoidHom.mem_range.2 ⟨⟨h, Subgroup.subset_closure hh⟩, rfl⟩
  calc Nat.card (Subgroup.closure {π | π ∈ H.map (comb i x)}) ≤ Nat.card φ.range :=
        Subgroup.card_le_of_le hrange
    _ ≤ Nat.card (Subgroup.closure {h | h ∈ H}) :=
        Nat.card_le_card_of_surjective _ φ.rangeRestrict_surjective
    _ ≤ 3 ^ (d * d) := card_le_of_le_aut hQ (closure_le_aut hH)

/-- **Oracle calls per step** (from `pstabCalls_le`): at most
`|H| + (3^d + 2^d + 1) log₂ 3^(d²)`, on the domain of size `3^d + 2^d`. -/
theorem stepCalls_le (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {i : ℕ} {x y : Fin d → ℤ} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (hH : ∀ h ∈ H, IsQIsometry Q h) (hHs : ∀ h ∈ H, h ∈ modStab (2 ^ i) x) :
    stepCalls O i x y a H ≤ H.length + (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d)) := by
  unfold stepCalls
  split_ifs
  · have hc := card_closure_map_comb_le hQ hH hHs
    have h1 := PermGroup.pstabCalls_le O (H.map (comb i x)) [pt i x x]
    have h2 := PermGroup.length_pstab_le O (H.map (comb i x)) [pt i x x]
    have hL : Nat.log 2 (Nat.card (Subgroup.closure {π | π ∈ H.map (comb i x)})) ≤
        Nat.log 2 (3 ^ (d * d)) := Nat.log_mono_right hc
    have hL' : Nat.log 2 (Nat.card ↥(Subgroup.closure {π | π ∈ H.map (comb i x)} ⊓
        ⨅ β ∈ [pt i x x], MulAction.stabilizer (Equiv.Perm (Fin (3 ^ d + 2 ^ d))) β)) ≤
        Nat.log 2 (3 ^ (d * d)) :=
      Nat.log_mono_right ((Subgroup.card_le_of_le inf_le_left).trans hc)
    rw [List.length_map, List.length_singleton, one_mul] at h1
    calc PermGroup.pstabCalls O (H.map (comb i x)) [pt i x x] +
          (PermGroup.pstab O (H.map (comb i x)) [pt i x x]).length
        ≤ (H.length + (3 ^ d + 2 ^ d) *
            Nat.log 2 (Nat.card (Subgroup.closure {π | π ∈ H.map (comb i x)}))) +
          Nat.log 2 (3 ^ (d * d)) := Nat.add_le_add h1 (h2.trans hL')
      _ ≤ (H.length + (3 ^ d + 2 ^ d) * Nat.log 2 (3 ^ (d * d))) + Nat.log 2 (3 ^ (d * d)) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _) _
      _ = H.length + (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d)) := by ring
  · exact Nat.zero_le _

/-- **Domain of the permutation work**: the orbit traversal of a step lists at most
`3^d + 2^d` points, with programs of length at most `2 (3^d + 2^d)`. -/
theorem length_orbitTransversal_le (i : ℕ) (x : Fin d → ℤ) (H : List (GL (Fin d) ℤ)) :
    (PermGroup.orbitTransversal (H.map (comb i x)) (pt i x x)).length ≤ 3 ^ d + 2 ^ d ∧
      ∀ e ∈ PermGroup.orbitTransversal (H.map (comb i x)) (pt i x x),
        e.2.length ≤ 2 * (3 ^ d + 2 ^ d) :=
  ⟨PermGroup.length_orbitTransversal_le _ _, PermGroup.length_prog_orbitTransversal_le _ _⟩

/-- The oracle calls of `n` steps, mirroring `iter`. -/
def iterCalls (O : MembershipOracle) (x y : Fin d → ℤ) :
    ℕ → ℕ → GL (Fin d) ℤ → List (GL (Fin d) ℤ) → ℕ
  | 0, _, _, _ => 0
  | n + 1, i, a, H => stepCalls O i x y a H +
      (step O i x y a H).elim 0 fun p => iterCalls O x y n (i + 1) p.1 p.2

/-- **Oracle calls of `n` steps**: at most `n (M + (3^d + 2^d + 1) log₂ 3^(d²))` for
`M ≥ max |H| (log₂ 3^(d²))`, since every later generator list is pruned. -/
theorem iterCalls_le (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (x y : Fin d → ℤ) (M : ℕ) (hM : Nat.log 2 (3 ^ (d * d)) ≤ M) (n : ℕ) :
    ∀ (i : ℕ) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)), (∀ h ∈ H, IsQIsometry Q h) →
      (∀ h ∈ H, h ∈ modStab (2 ^ i) x) → H.length ≤ M →
      iterCalls O x y n i a H ≤ n * (M + (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) := by
  induction n with
  | zero => intro i a H _ _ _; simp [iterCalls]
  | succ n ih =>
    intro i a H hH hHs hHM
    have h1 := stepCalls_le O hQ (y := y) (a := a) hH hHs
    have h2 : (step O i x y a H).elim 0 (fun p => iterCalls O x y n (i + 1) p.1 p.2) ≤
        n * (M + (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) := by
      cases hs : step O i x y a H with
      | none => exact Nat.zero_le _
      | some p =>
        rw [Option.elim_some]
        have hp2 := snd_of_step_eq_some hs
        have hclos := closure_stabGens O hQ hH hHs
        refine ih (i + 1) p.1 p.2 (fun k hk => ?_) (fun k hk => ?_) ?_
        · rw [hp2] at hk
          exact isQIsometry_of_mem_stabGens O hH hk
        · rw [hp2] at hk
          have hk' : k ∈ Subgroup.closure {k | k ∈ stabGens O i x H} :=
            Subgroup.subset_closure hk
          rw [hclos] at hk'
          exact hk'.2
        · exact (length_of_step_eq_some hs).trans hM
    rw [iterCalls]
    calc stepCalls O i x y a H +
          (step O i x y a H).elim 0 (fun p => iterCalls O x y n (i + 1) p.1 p.2)
        ≤ (M + (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) +
          n * (M + (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) :=
          Nat.add_le_add (h1.trans (Nat.add_le_add_right hHM _)) h2
      _ = (n + 1) * (M + (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) := by ring

end TwoAdic

/-- The oracle calls of `vecTransporter`. -/
def vecTransporterCalls (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (a : GL (Fin d) ℤ)
    (H : List (GL (Fin d) ℤ)) (x y : Fin d → ℤ) : ℕ :=
  TwoAdic.iterCalls O x y (TwoAdic.steps (TwoAdic.intBound Q x y)) 0 a H

/-- **Oracle calls of `vecTransporter`**: at most
`steps B · (max |H| (log₂ 3^(d²)) + (3^d + 2^d + 1) log₂ 3^(d²))` for `B = intBound Q x y`, with
`steps B ≤ log₂ B + 2`. -/
theorem vecTransporterCalls_le (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) (a : GL (Fin d) ℤ) {H : List (GL (Fin d) ℤ)} (hH : ∀ h ∈ H, IsQIsometry Q h)
    (x y : Fin d → ℤ) :
    vecTransporterCalls O Q a H x y ≤ steps (intBound Q x y) *
      (max H.length (Nat.log 2 (3 ^ (d * d))) +
        (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) :=
  TwoAdic.iterCalls_le O hQ x y _ (le_max_right _ _) _ 0 a H hH
    (fun h _ => by rw [pow_zero, modStab_one]; exact Subgroup.mem_top h) (le_max_left _ _)

/-- **Generator count of `vecTransporter`**: the returned generators are pruned, at most
`log₂ |⟨H⟩|` and at most `log₂ 3^(d²) ≤ d² log₂ 3` of them. -/
theorem length_of_vecTransporter_eq_some (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)} {x y : Fin d → ℤ} {a' : GL (Fin d) ℤ}
    {H' : List (GL (Fin d) ℤ)} (h : vecTransporter O Q a H x y = some (a', H')) :
    H'.length ≤ Nat.log 2 (3 ^ (d * d)) :=
  TwoAdic.length_of_iter_succ_eq_some O x y (Nat.size (intBound Q x y)) 0 a H a' H' h

/-- **Generator count of `vecTransporter`**, against the given group: at most `log₂ |⟨H⟩|`. -/
theorem length_of_vecTransporter_eq_some_le_card (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (ha : IsQIsometry Q a) (hH : ∀ h ∈ H, IsQIsometry Q h) {x y : Fin d → ℤ} {a' : GL (Fin d) ℤ}
    {H' : List (GL (Fin d) ℤ)} (h : vecTransporter O Q a H x y = some (a', H')) :
    H'.length ≤ Nat.log 2 (Nat.card (Subgroup.closure {h | h ∈ H})) := by
  obtain ⟨-, hH', -, hcl⟩ := (vecTransporter_spec O hQ ha hH x y).2 a' H' h
  -- `H'` is pruned with `matMem`, so its length is at most `log₂ |⟨H'⟩| ≤ log₂ |⟨H⟩|`.
  have key : ∀ (n i : ℕ) (b : GL (Fin d) ℤ) (K : List (GL (Fin d) ℤ)) (b' : GL (Fin d) ℤ)
      (K' : List (GL (Fin d) ℤ)), (∀ k ∈ K, IsQIsometry Q k) →
      TwoAdic.iter O x y (n + 1) i b K = some (b', K') →
      ∃ (j : ℕ) (c : GL (Fin d) ℤ) (L : List (GL (Fin d) ℤ)), (∀ k ∈ L, IsQIsometry Q k) ∧
        Subgroup.closure {k | k ∈ L} ≤ Subgroup.closure {k | k ∈ K} ∧
        TwoAdic.step O j x y c L = some (b', K') := by
    intro n
    induction n with
    | zero =>
      intro i b K b' K' hK hit
      rw [TwoAdic.iter] at hit
      cases hs : TwoAdic.step O i x y b K with
      | none => simp [hs] at hit
      | some p =>
        simp only [hs, Option.bind_some, TwoAdic.iter, Option.some.injEq] at hit
        exact ⟨i, b, K, hK, le_rfl, by rw [hs, ← hit]⟩
    | succ n ih =>
      intro i b K b' K' hK hit
      rw [TwoAdic.iter] at hit
      cases hs : TwoAdic.step O i x y b K with
      | none => simp [hs] at hit
      | some p =>
        simp only [hs, Option.bind_some] at hit
        have hp2 := TwoAdic.snd_of_step_eq_some hs
        have hpK : ∀ k ∈ p.2, IsQIsometry Q k := fun k hk => by
          rw [hp2] at hk
          exact TwoAdic.isQIsometry_of_mem_stabGens O hK hk
        obtain ⟨j, c, L, hL, hLle, hjs⟩ := ih (i + 1) p.1 p.2 b' K' hpK hit
        refine ⟨j, c, L, hL, hLle.trans ?_, hjs⟩
        rw [Subgroup.closure_le]
        intro k hk
        rw [hp2] at hk
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 (TwoAdic.mem_of_mem_pruneBy O permOf3 hk)
        exact SLP.eval_mem_closure K z.2
  obtain ⟨j, c, L, hL, hLle, hjs⟩ := key (Nat.size (intBound Q x y)) 0 a H a' H' hH h
  refine (TwoAdic.length_of_step_eq_some_le_card hQ hL hjs).trans (Nat.log_mono_right ?_)
  have := finite_of_le_aut hQ (closure_le_aut hH)
  exact Subgroup.card_le_of_le hLle

/-- The oracle calls of `tupleTransporter`, mirroring its recursion. -/
def tupleTransporterCalls (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) :
    GL (Fin d) ℤ → List (GL (Fin d) ℤ) → List (Fin d → ℚ) → List (Fin d → ℚ) → ℕ
  | a, H, x :: xs, y :: ys =>
    vecTransporterCalls O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y) +
      (vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y)).elim 0
        fun p => tupleTransporterCalls O Q p.1 p.2 xs ys
  | _, _, _, _ => 0

/-- **Generator count of `tupleTransporter`**: for a nonempty tuple the returned generators are
pruned, at most `log₂ 3^(d²)` of them. -/
theorem length_of_tupleTransporter_eq_some (O : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (xs : List (Fin d → ℚ)) :
    ∀ (ys : List (Fin d → ℚ)) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)) (a' : GL (Fin d) ℤ)
      (H' : List (GL (Fin d) ℤ)), xs ≠ [] → tupleTransporter O Q a H xs ys = some (a', H') →
      H'.length ≤ Nat.log 2 (3 ^ (d * d)) := by
  induction xs with
  | nil => intro ys a H a' H' hne; exact absurd rfl hne
  | cons x xs ih =>
    intro ys a H a' H' _ h
    cases ys with
    | nil => simp [tupleTransporter] at h
    | cons y ys =>
      cases hv : vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y) with
      | none => simp [tupleTransporter, hv] at h
      | some p =>
        simp only [tupleTransporter, hv, Option.bind_some] at h
        cases xs with
        | nil =>
          cases ys with
          | nil =>
            simp only [tupleTransporter, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2]
            exact length_of_vecTransporter_eq_some O hv
          | cons _ _ => simp [tupleTransporter] at h
        | cons x' xs' => exact ih ys p.1 p.2 a' H' (List.cons_ne_nil _ _) h

/-- **Oracle calls of `tupleTransporter`**: at most
`(Σⱼ steps Bⱼ) · (max |H| (log₂ 3^(d²)) + (3^d + 2^d + 1) log₂ 3^(d²))`, where `Bⱼ` is the
integral bound `intBound` of the `j`-th equation after clearing denominators. -/
theorem tupleTransporterCalls_le (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) (xs : List (Fin d → ℚ)) :
    ∀ (ys : List (Fin d → ℚ)) (a : GL (Fin d) ℤ) (H : List (GL (Fin d) ℤ)), IsQIsometry Q a →
      (∀ h ∈ H, IsQIsometry Q h) →
      tupleTransporterCalls O Q a H xs ys ≤
        ((xs.zip ys).map fun p =>
            steps (intBound Q (clearDen (eqDen p.1 p.2) p.1) (clearDen (eqDen p.1 p.2) p.2))).sum *
          (max H.length (Nat.log 2 (3 ^ (d * d))) +
            (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) := by
  induction xs with
  | nil => intro ys a H _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro ys a H ha hH
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      have h1 := vecTransporterCalls_le O hQ a hH (clearDen (eqDen x y) x)
        (clearDen (eqDen x y) y)
      have h2 : (vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y)).elim 0
          (fun p => tupleTransporterCalls O Q p.1 p.2 xs ys) ≤
          ((xs.zip ys).map fun p => steps (intBound Q (clearDen (eqDen p.1 p.2) p.1)
              (clearDen (eqDen p.1 p.2) p.2))).sum *
            (max H.length (Nat.log 2 (3 ^ (d * d))) +
              (3 ^ d + 2 ^ d + 1) * Nat.log 2 (3 ^ (d * d))) := by
        cases hv : vecTransporter O Q a H (clearDen (eqDen x y) x) (clearDen (eqDen x y) y) with
        | none => exact Nat.zero_le _
        | some p =>
          rw [Option.elim_some]
          obtain ⟨hp1, hp2⟩ := isQIsometry_of_vecTransporter_eq_some O hQ ha hH hv
          have hlen := length_of_vecTransporter_eq_some O hv
          refine (ih ys p.1 p.2 hp1 hp2).trans (Nat.mul_le_mul_left _ ?_)
          exact Nat.add_le_add_right (max_le (hlen.trans (le_max_right _ _)) (le_max_right _ _)) _
      rw [tupleTransporterCalls, List.zip_cons_cons, List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add h1 h2

end SingleExponentialLIP.Algorithm
