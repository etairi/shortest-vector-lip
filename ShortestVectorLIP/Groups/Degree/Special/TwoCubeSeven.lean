import ShortestVectorLIP.Groups.Degree.Frobenius
import ShortestVectorLIP.Groups.Degree.Transport

/-!
# Explicit `2³:7` configurations in matrix models (M10 data plan §5, work package D5)

The affine Frobenius lemma (toolkit T7, `le_finrank_of_affineFrobenius_of_orderOf`) bounds every
faithful irreducible complex representation of every finite central extension of a group `X`
containing an elementary abelian `2³` normalized by an element of order `7` that acts on it
irreducibly and without nontrivial fixed points: the degree is at least `7`. This file turns
that lemma into a statement about **three explicit commuting involutions and one explicit
element** of a matrix group over a small field (`F₂`, `F₃`, `F₄`), so that all hypotheses
become finite computations (`decide`) on explicit matrices, plus the transport to the
library's models of the classical groups (`docs/notes/M10-data-plan.md`, §5, rows `U₆(2)`,
`O₇(3)`, `O⁺₈(2)`, `²D₄(2)`).

* `twoCubeProd a v = a 0 ^ v₀ * a 1 ^ v₁ * a 2 ^ v₂` (`v : Fin 3 → ZMod 2`); for commuting
  involutions it is a homomorphism `(ZMod 2)³ → X` (`twoCubeHom`), and conjugation by `h` acts
  through a matrix `T` over `ZMod 2` (`conj_twoCubeProd`).
* `le_finrank_seven_of_twoCube`, `degreeBound_seven_of_twoCube`: **the bound `7`** from
  commuting involutions `a i` whose `8` products are distinct, and `h` with `h ^ 7 = 1` acting
  through a fixed-point-free `T`. (Irreducibility of the action is automatic: the order of `2`
  modulo `7` is `3`.)
* `le_finrank_seven_of_model`, `degreeBound_seven_of_model`: the same for the quotient
  `H ⧸ N` of a subgroup `H ≤ GL_ι(K)` by a normal subgroup `N` of scalar matrices (the shape of
  the library's projective models `CFSG.Open.StatedProj H`), when the configuration is given by
  matrices over a field `F` mapped to `K` by a ring homomorphism `σ`; the condition that the
  products are distinct in `H ⧸ N` becomes "no nontrivial product is a scalar matrix over `F`".
* Isometries: `dotProduct_mulVec_sub_transpose_self`, `mulVec_dotProduct_mulVec_of_gram`,
  `map_mulVec_dotProduct_of_gram`: if `Aᵀ B A = B + (U − Uᵀ)`, then `A` preserves the quadratic
  form `v ↦ v ⬝ᵥ B v` (also after a ring homomorphism), a finite check for explicit `A`, `B`.
* `isometryGroup Q`, `omegaGroup Q = ⁅isometryGroup Q, isometryGroup Q⁆` and `unitaryGroup n q K`:
  copies of the library's `CFSG.MatrixModel.isometryCore`, `CFSG.Open.StatedOmega` and
  `CFSG.Open.StatedSU` (definitionally equal), with membership criteria
  (`map_mem_isometryGroup`, `map_mem_omegaGroup_of_eq_commutator`).

## References

* `docs/notes/M10-data-plan.md`, §2 (T7), §5; `docs/notes/M10-phase0b.md`, Table B.
-/

namespace ShortestVectorLIP.Degree

open Module Matrix
open scoped commutatorElement

/-! ## Elementary abelian groups of order `8` from three commuting involutions -/

section TwoCube

variable {M : Type*} [Monoid M]

/-- The product `a 0 ^ v 0 * a 1 ^ v 1 * a 2 ^ v 2` for `v : Fin 3 → ZMod 2` (exponents `0`
or `1`). -/
def twoCubeProd (a : Fin 3 → M) (v : Fin 3 → ZMod 2) : M :=
  a 0 ^ (v 0).val * a 1 ^ (v 1).val * a 2 ^ (v 2).val

@[simp]
theorem twoCubeProd_zero (a : Fin 3 → M) : twoCubeProd a 0 = 1 := by
  simp [twoCubeProd]

/-- Homomorphisms commute with `twoCubeProd`. -/
theorem map_twoCubeProd {N : Type*} [Monoid N] (f : M →* N) (a : Fin 3 → M)
    (v : Fin 3 → ZMod 2) : f (twoCubeProd a v) = twoCubeProd (fun i => f (a i)) v := by
  simp only [twoCubeProd, map_mul, map_pow]

/-- For an involution the exponent `(x + y).val`, `x y : ZMod 2`, may be split. -/
theorem pow_val_add_of_sq_eq_one {a : M} (ha : a ^ 2 = 1) (x y : ZMod 2) :
    a ^ (x + y).val = a ^ x.val * a ^ y.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ ha]

/-- `twoCubeProd` is additive for commuting involutions. -/
theorem twoCubeProd_add (a : Fin 3 → M) (hcomm : ∀ i j, a i * a j = a j * a i)
    (hsq : ∀ i, a i ^ 2 = 1) (v w : Fin 3 → ZMod 2) :
    twoCubeProd a (v + w) = twoCubeProd a v * twoCubeProd a w := by
  have hc : ∀ i j (m n : ℕ), Commute (a i ^ m) (a j ^ n) := fun i j m n =>
    Commute.pow_pow (hcomm i j) m n
  simp only [twoCubeProd, Pi.add_apply]
  rw [pow_val_add_of_sq_eq_one (hsq 0), pow_val_add_of_sq_eq_one (hsq 1),
    pow_val_add_of_sq_eq_one (hsq 2)]
  simp only [mul_assoc]
  rw [(hc 0 1 (w 0).val (v 1).val).left_comm, (hc 1 2 (w 1).val (v 2).val).left_comm,
    (hc 0 2 (w 0).val (v 2).val).left_comm]

/-- The homomorphism `(ZMod 2)³ → G` defined by three commuting involutions. -/
def twoCubeHom {G : Type*} [Group G] (a : Fin 3 → G) (hcomm : ∀ i j, a i * a j = a j * a i)
    (hsq : ∀ i, a i ^ 2 = 1) : Multiplicative (Fin 3 → ZMod 2) →* G where
  toFun v := twoCubeProd a v.toAdd
  map_one' := twoCubeProd_zero a
  map_mul' v w := twoCubeProd_add a hcomm hsq v.toAdd w.toAdd

theorem twoCubeHom_apply {G : Type*} [Group G] (a : Fin 3 → G)
    (hcomm : ∀ i j, a i * a j = a j * a i) (hsq : ∀ i, a i ^ 2 = 1)
    (v : Multiplicative (Fin 3 → ZMod 2)) : twoCubeHom a hcomm hsq v = twoCubeProd a v.toAdd :=
  rfl

/-- Powers of `twoCubeProd`. -/
theorem twoCubeProd_pow {G : Type*} [Group G] (a : Fin 3 → G)
    (hcomm : ∀ i j, a i * a j = a j * a i) (hsq : ∀ i, a i ^ 2 = 1) (c : Fin 3 → ZMod 2)
    (n : ℕ) : twoCubeProd a c ^ n = twoCubeProd a (n • c) := by
  have h := map_pow (twoCubeHom a hcomm hsq) (Multiplicative.ofAdd c) n
  rw [twoCubeHom_apply, twoCubeHom_apply, toAdd_pow, toAdd_ofAdd] at h
  exact h.symm

/-- **Conjugation acts through a matrix**: if `h * a j * h⁻¹` is the product with exponent
vector the `j`-th column of `T`, then `h * twoCubeProd a v * h⁻¹ = twoCubeProd a (T *ᵥ v)`. -/
theorem conj_twoCubeProd {G : Type*} [Group G] (a : Fin 3 → G)
    (hcomm : ∀ i j, a i * a j = a j * a i) (hsq : ∀ i, a i ^ 2 = 1) (h : G)
    (T : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hT : ∀ j, h * a j * h⁻¹ = twoCubeProd a (fun i => T i j)) (v : Fin 3 → ZMod 2) :
    h * twoCubeProd a v * h⁻¹ = twoCubeProd a (T *ᵥ v) := by
  have h1 : h * twoCubeProd a v * h⁻¹ = twoCubeProd (fun j => h * a j * h⁻¹) v :=
    map_twoCubeProd (MulAut.conj h).toMonoidHom a v
  rw [h1]
  simp only [hT]
  show twoCubeProd a (fun i => T i 0) ^ (v 0).val * twoCubeProd a (fun i => T i 1) ^ (v 1).val *
      twoCubeProd a (fun i => T i 2) ^ (v 2).val = _
  rw [twoCubeProd_pow a hcomm hsq, twoCubeProd_pow a hcomm hsq, twoCubeProd_pow a hcomm hsq,
    ← twoCubeProd_add a hcomm hsq, ← twoCubeProd_add a hcomm hsq]
  congr 1
  funext k
  show (v 0).val • T k 0 + (v 1).val • T k 1 + (v 2).val • T k 2 = _
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- `2 • v = 0` in `(ZMod 2)³`. -/
theorem two_nsmul_zmod_two_cube (v : Fin 3 → ZMod 2) : 2 • v = 0 := by
  funext i
  simp only [Pi.smul_apply, Pi.zero_apply]
  generalize v i = z
  revert z
  decide

/-- The action of the Singer cycle `diag(C, C^{-T})` (`C` the companion matrix of `t³ + t + 1`)
on the alternating `3 × 3` matrices over `F₂`, in the basis `E₀₁ + E₁₀, E₀₂ + E₂₀, E₁₂ + E₂₁`
(columns: exponent vectors of `h (a j) h⁻¹`; used for `U₆(2)`, `O⁺₈(2)`, `O⁻₈(2)`). -/
def singerT : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 0, 0, 1; 1, 0, 1]

theorem singerT_fix : ∀ v : Fin 3 → ZMod 2, singerT *ᵥ v = v → v = 0 := by decide

/-- The order of `2` modulo `7` is `3`. -/
theorem orderOf_two_zmod_seven : orderOf ((2 : ℕ) : ZMod 7) = 3 :=
  orderOf_eq_prime (by decide) (by decide)

/-- **The bound `7` from a `2³:7`** (toolkit T7 for `r = 2`, `k = 3`, `s = 7`): let `a i ∈ X`
be commuting involutions whose eight products `twoCubeProd a v` are distinct, and let `h ∈ X`
with `h ^ 7 = 1` act on them through a matrix `T` over `ZMod 2` without nonzero fixed vectors.
Then every faithful irreducible complex representation of every finite central extension of
`X` has dimension at least `7`. -/
theorem le_finrank_seven_of_twoCube {X : Type*} [Group X] {L : Type*} [Group L] [Finite L]
    {π : L →* X} (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) (hirr : HM16.IsIrreducibleLin ρ.range)
    (a : Fin 3 → X) (h : X) (hcomm : ∀ i j, a i * a j = a j * a i) (hsq : ∀ i, a i ^ 2 = 1)
    (hind : ∀ v, twoCubeProd a v = 1 → v = 0) (T : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hT : ∀ j, h * a j * h⁻¹ = twoCubeProd a (fun i => T i j))
    (hfix : ∀ v, T *ᵥ v = v → v = 0) (h7 : h ^ 7 = 1) : 7 ≤ finrank ℂ W := by
  set u := twoCubeHom a hcomm hsq with hu_def
  have hconj : ∀ v : Multiplicative (Fin 3 → ZMod 2),
      h * u v * h⁻¹ = u (Multiplicative.ofAdd (T *ᵥ v.toAdd)) := fun v =>
    conj_twoCubeProd a hcomm hsq h T hT v.toAdd
  have huinj : Function.Injective u := by
    rw [injective_iff_map_eq_one]
    intro v hv
    have h0 : v.toAdd = 0 := hind _ hv
    rw [← ofAdd_toAdd v, h0, ofAdd_zero]
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine le_finrank_of_affineFrobenius_of_orderOf (r := 2) (k := 3) (s := 7) (h := h) hπ hker ρ hρ
    hirr u.range ?_ ?_ ?_ ⟨1, rfl⟩ ?_ ?_ h7 orderOf_two_zmod_seven
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨v, rfl⟩
    rw [← map_pow]
    have hv2 : v ^ 2 = 1 := by
      rw [← ofAdd_toAdd (v ^ 2), toAdd_pow, two_nsmul_zmod_two_cube, ofAdd_zero]
    rw [hv2, map_one]
  · rw [← Nat.card_congr (MonoidHom.ofInjective huinj).toEquiv, Nat.card_congr
      Multiplicative.toAdd, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, (hconj v).symm⟩
  · rintro _ ⟨v, rfl⟩ hv
    have h1 : h * u v * h⁻¹ = u v := by rw [hv, mul_inv_cancel_right]
    rw [hconj v] at h1
    have h2 : T *ᵥ v.toAdd = v.toAdd := by
      have := huinj h1
      rw [← toAdd_ofAdd (T *ᵥ v.toAdd), this]
    have h3 : v = 1 := by rw [← ofAdd_toAdd v, hfix _ h2, ofAdd_zero]
    rw [h3, map_one]

/-- **`DegreeBound X 7` from a `2³:7`** (`le_finrank_seven_of_twoCube`). -/
theorem degreeBound_seven_of_twoCube {X : Type*} [Group X] (a : Fin 3 → X) (h : X)
    (hcomm : ∀ i j, a i * a j = a j * a i) (hsq : ∀ i, a i ^ 2 = 1)
    (hind : ∀ v, twoCubeProd a v = 1 → v = 0) (T : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hT : ∀ j, h * a j * h⁻¹ = twoCubeProd a (fun i => T i j))
    (hfix : ∀ v, T *ᵥ v = v → v = 0) (h7 : h ^ 7 = 1) : DegreeBound X 7 :=
  fun _ _ _ _ _ hπ hker _ _ _ _ ρ hρ hirr =>
    le_finrank_seven_of_twoCube hπ hker ρ hρ hirr a h hcomm hsq hind T hT hfix h7

end TwoCube

/-! ## Transport from explicit matrices to a projective matrix model -/

section Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F K : Type*} [Field F] [Field K]

/-- A matrix whose image under a ring homomorphism of fields is scalar is scalar. -/
theorem exists_eq_scalar_of_map_eq_scalar [Nonempty ι] (σ : F →+* K) (A : Matrix ι ι F)
    (c : K) (hA : A.map σ = Matrix.scalar ι c) : ∃ c' : F, A = Matrix.scalar ι c' := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : ∀ i j, σ (A i j) = if i = j then c else 0 := fun i j => by
    have := congrFun (congrFun hA i) j
    rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply] at this
    exact this
  refine ⟨A i₀ i₀, ?_⟩
  ext i j
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  apply σ.injective
  split_ifs with hij
  · rw [h1, h1]
    simp [hij]
  · rw [h1, map_zero]
    simp [hij]

/-- The scalar subgroup of `GL_ι(K)` consists of scalar matrices. -/
theorem exists_eq_scalar_of_mem_range_scalar {x : GL ι K}
    (hx : x ∈ (GeneralLinearGroup.scalar ι : Kˣ →* GL ι K).range) :
    ∃ c : K, (x : Matrix ι ι K) = Matrix.scalar ι c := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨u, GeneralLinearGroup.coe_scalar u⟩

/-- **The bound `7` in a projective matrix model.** Let `H ≤ GL_ι(K)` and let `N` be a normal
subgroup of scalar matrices. Let `a i`, `h` be invertible matrices over a field `F` whose images
under `σ : F →+* K` lie in `H`, with the relations of `le_finrank_seven_of_twoCube` over `F`,
and such that no product `twoCubeProd a v`, `v ≠ 0`, is a scalar matrix. Then every faithful
irreducible complex representation of every finite central extension of `H ⧸ N` has dimension
at least `7`. -/
theorem le_finrank_seven_of_model [Nonempty ι] (σ : F →+* K) {H N : Subgroup (GL ι K)}
    [N.Normal] (hN : ∀ x ∈ N, ∃ c : K, (x : Matrix ι ι K) = Matrix.scalar ι c)
    (a : Fin 3 → GL ι F) (h : GL ι F)
    (haH : ∀ i, GeneralLinearGroup.map σ (a i) ∈ H) (hhH : GeneralLinearGroup.map σ h ∈ H)
    (hcomm : ∀ i j, a i * a j = a j * a i) (hsq : ∀ i, a i ^ 2 = 1)
    (hind : ∀ v (c : F), ((twoCubeProd a v : GL ι F) : Matrix ι ι F) = Matrix.scalar ι c →
      v = 0)
    (T : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hT : ∀ j, h * a j * h⁻¹ = twoCubeProd a (fun i => T i j))
    (hfix : ∀ v, T *ᵥ v = v → v = 0) (h7 : h ^ 7 = 1)
    {L : Type*} [Group L] [Finite L] {π : L →* ↥H ⧸ N.subgroupOf H}
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) (hirr : HM16.IsIrreducibleLin ρ.range) :
    7 ≤ finrank ℂ W := by
  set M₀ := H.comap (GeneralLinearGroup.map σ) with hM₀
  let ψ : ↥M₀ →* ↥H ⧸ N.subgroupOf H :=
    (QuotientGroup.mk' (N.subgroupOf H)).comp ((GeneralLinearGroup.map σ).subgroupComap H)
  let aM : Fin 3 → ↥M₀ := fun i => ⟨a i, haH i⟩
  let hM : ↥M₀ := ⟨h, hhH⟩
  have hval : ∀ v, ((twoCubeProd aM v : ↥M₀) : GL ι F) = twoCubeProd a v :=
    fun v => map_twoCubeProd M₀.subtype aM v
  refine le_finrank_seven_of_twoCube hπ hker ρ hρ hirr (fun i => ψ (aM i)) (ψ hM) ?_ ?_ ?_ T ?_
    hfix ?_
  · intro i j
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (hcomm i j)
  · intro i
    rw [← map_pow]
    have : aM i ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact hsq i)
    rw [this, map_one]
  · intro v hv
    rw [← map_twoCubeProd ψ aM v] at hv
    have hmem : GeneralLinearGroup.map σ (twoCubeProd a v) ∈ N := by
      have h1 : ((GeneralLinearGroup.map σ).subgroupComap H (twoCubeProd aM v) : ↥H) ∈
          N.subgroupOf H := (QuotientGroup.eq_one_iff _).mp hv
      rw [Subgroup.mem_subgroupOf] at h1
      change GeneralLinearGroup.map σ ((twoCubeProd aM v : ↥M₀) : GL ι F) ∈ N at h1
      rwa [hval] at h1
    obtain ⟨c, hc⟩ := hN _ hmem
    change ((twoCubeProd a v : GL ι F) : Matrix ι ι F).map σ = _ at hc
    obtain ⟨c', hc'⟩ := exists_eq_scalar_of_map_eq_scalar σ _ c hc
    exact hind v c' hc'
  · intro j
    rw [← map_mul, ← map_inv, ← map_mul, ← map_twoCubeProd]
    congr 1
    apply Subtype.ext
    rw [hval]
    exact hT j
  · rw [← map_pow]
    have : hM ^ 7 = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact h7)
    rw [this, map_one]

/-- **`DegreeBound (H ⧸ N) 7`** from explicit matrices (`le_finrank_seven_of_model`). -/
theorem degreeBound_seven_of_model [Nonempty ι] (σ : F →+* K) {H N : Subgroup (GL ι K)}
    [N.Normal] (hN : ∀ x ∈ N, ∃ c : K, (x : Matrix ι ι K) = Matrix.scalar ι c)
    (a : Fin 3 → GL ι F) (h : GL ι F)
    (haH : ∀ i, GeneralLinearGroup.map σ (a i) ∈ H) (hhH : GeneralLinearGroup.map σ h ∈ H)
    (hcomm : ∀ i j, a i * a j = a j * a i) (hsq : ∀ i, a i ^ 2 = 1)
    (hind : ∀ v (c : F), ((twoCubeProd a v : GL ι F) : Matrix ι ι F) = Matrix.scalar ι c →
      v = 0)
    (T : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hT : ∀ j, h * a j * h⁻¹ = twoCubeProd a (fun i => T i j))
    (hfix : ∀ v, T *ᵥ v = v → v = 0) (h7 : h ^ 7 = 1) :
    DegreeBound (↥H ⧸ N.subgroupOf H) 7 :=
  fun _ _ _ _ _ hπ hker _ _ _ _ ρ hρ hirr =>
    le_finrank_seven_of_model σ hN a h haH hhH hcomm hsq hind T hT hfix h7 hπ hker ρ hρ hirr

end Model

/-! ## Isometries of quadratic forms given by a Gram matrix -/

section Isometry

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The strictly upper triangular part of `N` with respect to an injection `e : ι → Fin n`: if
`N` is alternating (zero diagonal, `Nᵀ = -N`), then `N = U - Uᵀ` for this `U`, a finite check
used to certify isometries (`map_mulVec_dotProduct_of_gram`). -/
def upperPartOf {n : ℕ} (e : ι → Fin n) (N : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => if e i < e j then N i j else 0

/-- The isometry certificate of `A` for the Gram matrix `B`: `Aᵀ B A = B + (U − Uᵀ)` with `U` the
strictly upper triangular part of `Aᵀ B A − B` (a decidable statement for explicit matrices). -/
abbrev GramCert {n : ℕ} (e : ι → Fin n) (B A : Matrix ι ι R) : Prop :=
  Aᵀ * B * A = B + (upperPartOf e (Aᵀ * B * A - B) - (upperPartOf e (Aᵀ * B * A - B))ᵀ)

theorem GramCert.exists {n : ℕ} {e : ι → Fin n} {B A : Matrix ι ι R} (h : GramCert e B A) :
    ∃ U : Matrix ι ι R, Aᵀ * B * A = B + (U - Uᵀ) :=
  ⟨_, h⟩

/-- An alternating matrix `U − Uᵀ` has zero quadratic form. -/
theorem dotProduct_mulVec_sub_transpose_self (U : Matrix ι ι R) (v : ι → R) :
    v ⬝ᵥ ((U - Uᵀ) *ᵥ v) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec v Uᵀ,
    Matrix.vecMul_transpose, dotProduct_comm (U *ᵥ v), sub_self]

/-- **Isometry criterion**: if `Aᵀ B A = B + (U − Uᵀ)`, then `A` preserves the quadratic form
`v ↦ v ⬝ᵥ B v`. -/
theorem mulVec_dotProduct_mulVec_of_gram (B A U : Matrix ι ι R)
    (hA : Aᵀ * B * A = B + (U - Uᵀ)) (v : ι → R) :
    (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = v ⬝ᵥ (B *ᵥ v) := by
  have h1 : (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = v ⬝ᵥ ((Aᵀ * B * A) *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
  rw [h1, hA, Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_sub_transpose_self,
    add_zero]

variable {S : Type*} [CommRing S]

/-- The isometry criterion over `R`, transported along a ring homomorphism `σ : R →+* S`. -/
theorem map_mulVec_dotProduct_of_gram [DecidableEq ι] (σ : R →+* S) (B A : Matrix ι ι R)
    (hA : ∃ U : Matrix ι ι R, Aᵀ * B * A = B + (U - Uᵀ)) (v : ι → S) :
    (A.map σ *ᵥ v) ⬝ᵥ (B.map σ *ᵥ (A.map σ *ᵥ v)) = v ⬝ᵥ (B.map σ *ᵥ v) := by
  obtain ⟨U, hU⟩ := hA
  refine mulVec_dotProduct_mulVec_of_gram (B.map σ) (A.map σ) (U.map σ) ?_ v
  have h := congrArg (fun M => σ.mapMatrix M) hU
  simp only [map_mul, map_add, map_sub, RingHom.mapMatrix_apply, Matrix.transpose_map] at h
  exact h

end Isometry

/-! ## The library's matrix models -/

section Groups

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The group generated by the isometries of `Q : (ι → K) → K` (a copy of
`CFSG.MatrixModel.isometryCore Q`). -/
def isometryGroup (Q : (ι → K) → K) : Subgroup (GL ι K) :=
  Subgroup.closure {A : GL ι K | ∀ v : ι → K, Q ((A : Matrix ι ι K) *ᵥ v) = Q v}

/-- `Ω(Q) = ⁅O(Q), O(Q)⁆` (a copy of `CFSG.Open.StatedOmega Q`). -/
def omegaGroup (Q : (ι → K) → K) : Subgroup (GL ι K) :=
  ⁅isometryGroup Q, isometryGroup Q⁆

/-- The group generated by the matrices of determinant `1` with `(A^{(q)})ᵀ A = 1` (a copy of
`CFSG.Open.StatedSU n q K`). -/
def unitaryGroup (n q : ℕ) (K : Type*) [Field K] : Subgroup (GL (Fin n) K) :=
  Subgroup.closure {A | (A : Matrix (Fin n) (Fin n) K).det = 1 ∧
    ((A : Matrix (Fin n) (Fin n) K).map (· ^ q))ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1}

variable {F : Type*} [Field F]

/-- An isometry over `F`, mapped to `K`, lies in `isometryGroup Q`. -/
theorem map_mem_isometryGroup (σ : F →+* K) (Q : (ι → K) → K) (g : GL ι F)
    (hg : ∀ v : ι → K, Q ((g : Matrix ι ι F).map σ *ᵥ v) = Q v) :
    GeneralLinearGroup.map σ g ∈ isometryGroup Q :=
  Subgroup.subset_closure hg

/-- A commutator of isometries lies in `omegaGroup Q`. -/
theorem map_mem_omegaGroup_of_eq_commutator (σ : F →+* K) (Q : (ι → K) → K) {g x y : GL ι F}
    (hg : g = ⁅x, y⁆) (hx : GeneralLinearGroup.map σ x ∈ isometryGroup Q)
    (hy : GeneralLinearGroup.map σ y ∈ isometryGroup Q) :
    GeneralLinearGroup.map σ g ∈ omegaGroup Q := by
  rw [hg, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator hx hy

end Groups

end ShortestVectorLIP.Degree
