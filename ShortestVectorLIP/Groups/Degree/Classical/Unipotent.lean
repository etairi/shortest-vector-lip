import ShortestVectorLIP.Groups.Degree.HeisenbergCover

/-!
# Unipotent elements `1 + t • N` with `N * N = 0` (M10 data plan §4, classical families)

In the natural matrix models of the classical groups (`Sp_{2n}`, `Ω_{2n+1}`, `Ω⁺_{2n}`), the root
elements are unipotent matrices `1 + t • N` with `N * N = 0`. This file collects the group calculus
of such elements in the units of an algebra `R` over a commutative ring `K` (applied to
`R = Matrix ι ι K`, whose units are `GL ι K`), and an adapter of the toolkit's Heisenberg lemma.

## Main results

* `unipUnit N hN t`: the unit `1 + t • N` (inverse `1 + (-t) • N`); `unipUnit_add` (additive in
  `t`), `unipUnit_pow`, `isPElement_unipUnit` (a `p`-element in characteristic `p`).
* `commute_unipUnit`: `unipUnit N s` and `unipUnit M t` commute if `N * M = M * N`.
* `unipUnit_conj`, `commutatorElement_unipUnit`: the Heisenberg relation
  `y x y⁻¹ = x z` (and `⁅y, x⁆ = z`) for `y = 1 + b • Y`, `x = 1 + a • X`, `z = 1 + (c a b) • Z`,
  from `Y * Y = 0`, `X * Z = 0`, `Z * Y = 0` and `Y * X - X * Y = c • Z`.
* `unipUnit_ne_scalar`, `map_unipUnit_ne_one`: a nonzero off-diagonal entry shows that
  `1 + t • N` is not a scalar matrix, so it survives in a quotient by scalars.
* `map_subtype_mk_mul`, `map_subtype_mk_commute`, `map_subtype_mk_conj`,
  `isPElement_map_subtype_mk`: transporting relations from a subgroup `G ≤ GL ι K` along a
  homomorphism `φ : G →* X`; `IsCoprimeCentralExt.map_mulEquiv`: a central extension of order
  prime to `p` composed with an isomorphism.
* `pow_card_le_finrank_of_heisenberg_of_cover`: the toolkit's Heisenberg lemma on covers
  (`card_mul_prod_card_le_finrank_of_heisenberg_torus_of_cover`) without torus, for pairs
  indexed by a finite type `κ`, with the pairing `(a, b) ↦ c i * a * b`: `|F| ^ |κ| ≤ dim W`.

## References

* `docs/notes/M10-data-plan.md`, §2 (T0, T2), §4.
-/

namespace ShortestVectorLIP.Degree

open Module
open scoped commutatorElement

section Ring

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

/-- `(1 + s • N) * (1 + t • N) = 1 + (s + t) • N` for `N * N = 0`. -/
theorem one_add_smul_mul_one_add_smul {N : R} (hN : N * N = 0) (s t : K) :
    (1 + s • N) * (1 + t • N) = 1 + (s + t) • N := by
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hN, smul_zero, add_zero,
    add_smul]
  abel

/-- **The unipotent element** `1 + t • N` of `R`, for `N * N = 0`, as a unit (its inverse is
`1 + (-t) • N`). -/
def unipUnit (N : R) (hN : N * N = 0) (t : K) : Rˣ where
  val := 1 + t • N
  inv := 1 + (-t) • N
  val_inv := by rw [one_add_smul_mul_one_add_smul hN, add_neg_cancel, zero_smul, add_zero]
  inv_val := by rw [one_add_smul_mul_one_add_smul hN, neg_add_cancel, zero_smul, add_zero]

theorem coe_unipUnit (N : R) (hN : N * N = 0) (t : K) : (unipUnit N hN t : R) = 1 + t • N :=
  rfl

/-- `unipUnit N` is additive in the parameter. -/
theorem unipUnit_add (N : R) (hN : N * N = 0) (s t : K) :
    unipUnit N hN (s + t) = unipUnit N hN s * unipUnit N hN t :=
  Units.ext (one_add_smul_mul_one_add_smul hN s t).symm

theorem unipUnit_zero (N : R) (hN : N * N = 0) : unipUnit N hN (0 : K) = 1 :=
  Units.ext (by rw [coe_unipUnit, zero_smul, add_zero, Units.val_one])

theorem unipUnit_inv (N : R) (hN : N * N = 0) (t : K) :
    (unipUnit N hN t)⁻¹ = unipUnit N hN (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← unipUnit_add, add_neg_cancel, unipUnit_zero]

/-- The unipotent element of the zero matrix is `1`. -/
theorem unipUnit_of_eq_zero {N : R} (hN : N * N = 0) (h0 : N = 0) (t : K) :
    unipUnit N hN t = 1 :=
  Units.ext (by rw [coe_unipUnit, h0, smul_zero, add_zero, Units.val_one])

theorem unipUnit_pow (N : R) (hN : N * N = 0) (t : K) (n : ℕ) :
    unipUnit N hN t ^ n = unipUnit N hN ((n : K) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, unipUnit_zero]
  | succ n ih => rw [pow_succ, ih, ← unipUnit_add, Nat.cast_succ, add_mul, one_mul]

/-- In characteristic `p`, `1 + t • N` is a `p`-element. -/
theorem isPElement_unipUnit {p : ℕ} [CharP K p] (N : R) (hN : N * N = 0) (t : K) :
    IsPElement p (unipUnit N hN t) :=
  ⟨1, by rw [pow_one, unipUnit_pow, CharP.cast_eq_zero, zero_mul, unipUnit_zero]⟩

/-- Unipotent elements of commuting nilpotent parts commute. -/
theorem commute_unipUnit {N M : R} (hN : N * N = 0) (hM : M * M = 0) (h : N * M = M * N)
    (s t : K) : Commute (unipUnit N hN s) (unipUnit M hM t) := by
  change unipUnit N hN s * unipUnit M hM t = unipUnit M hM t * unipUnit N hN s
  refine Units.ext ?_
  simp only [Units.val_mul, coe_unipUnit, mul_add, add_mul, one_mul, mul_one,
    smul_mul_smul_comm, h, mul_comm s t]
  abel

/-- The ring identity behind the Heisenberg relation: if `B * B = 0`, `A * C = 0`, `C * B = 0`
and `B * A = A * B + C`, then `(1 + B) (1 + A) (1 - B) = (1 + A) (1 + C)`. -/
theorem one_add_mul_one_add_mul_one_sub {A B C : R} (hBB : B * B = 0) (hAC : A * C = 0)
    (hCB : C * B = 0) (hBA : B * A = A * B + C) :
    (1 + B) * (1 + A) * (1 - B) = (1 + A) * (1 + C) := by
  have hBAB : B * A * B = 0 := by
    rw [hBA, add_mul, mul_assoc, hBB, mul_zero, hCB, add_zero]
  have e1 : (1 + B) * (1 + A) * (1 - B) = 1 + A + (B * A - A * B) - B * B - B * A * B := by
    noncomm_ring
  have e2 : (1 + A) * (1 + C) = 1 + A + C + A * C := by noncomm_ring
  rw [e1, e2, hBB, hBAB, hAC, hBA]
  abel

/-- **The Heisenberg relation for unipotent elements**: if `Y * Y = 0`, `X * Z = 0`,
`Z * Y = 0` and `Y * X - X * Y = c • Z`, then
`(1 + b Y) (1 + a X) (1 + b Y)⁻¹ = (1 + a X) (1 + c a b Z)`. -/
theorem unipUnit_conj {X Y Z : R} (hX : X * X = 0) (hY : Y * Y = 0) (hZ : Z * Z = 0)
    (hXZ : X * Z = 0) (hZY : Z * Y = 0) {c : K} (hc : Y * X - X * Y = c • Z) (a b : K) :
    unipUnit Y hY b * unipUnit X hX a * (unipUnit Y hY b)⁻¹ =
      unipUnit X hX a * unipUnit Z hZ (c * a * b) := by
  rw [unipUnit_inv]
  refine Units.ext ?_
  simp only [Units.val_mul, coe_unipUnit]
  have hYX : Y * X = X * Y + c • Z := by rw [← hc]; abel
  have key := one_add_mul_one_add_mul_one_sub (A := a • X) (B := b • Y)
    (C := (c * a * b) • Z) (by rw [smul_mul_smul_comm, hY, smul_zero])
    (by rw [smul_mul_smul_comm, hXZ, smul_zero]) (by rw [smul_mul_smul_comm, hZY, smul_zero])
    (by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, hYX, smul_add, smul_smul, mul_comm b a,
        show a * b * c = c * a * b by ring])
  rw [neg_smul, ← sub_eq_add_neg]
  exact key

/-- **The commutator form of the Heisenberg relation**: under the hypotheses of `unipUnit_conj`
and `Z * X = 0`, `⁅1 + b Y, 1 + a X⁆ = 1 + c a b Z`. -/
theorem commutatorElement_unipUnit {X Y Z : R} (hX : X * X = 0) (hY : Y * Y = 0)
    (hZ : Z * Z = 0) (hXZ : X * Z = 0) (hZX : Z * X = 0) (hZY : Z * Y = 0) {c : K}
    (hc : Y * X - X * Y = c • Z) (a b : K) :
    ⁅unipUnit Y hY b, unipUnit X hX a⁆ = unipUnit Z hZ (c * a * b) := by
  rw [commutatorElement_def, unipUnit_conj hX hY hZ hXZ hZY hc a b,
    (commute_unipUnit hX hZ (by rw [hXZ, hZX]) a (c * a * b)).eq, mul_inv_cancel_right]

end Ring

section Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

theorem unipUnit_apply_of_ne (N : Matrix ι ι K) (hN : N * N = 0) (t : K) {a b : ι}
    (hab : a ≠ b) : ((unipUnit N hN t : GL ι K) : Matrix ι ι K) a b = t * N a b := by
  rw [coe_unipUnit, Matrix.add_apply, Matrix.one_apply_ne hab, Matrix.smul_apply, smul_eq_mul,
    zero_add]

/-- A unipotent matrix `1 + t • N` with a nonzero off-diagonal entry is not scalar. -/
theorem unipUnit_ne_scalar {N : Matrix ι ι K} (hN : N * N = 0) {t : K} {a b : ι} (hab : a ≠ b)
    (h : t * N a b ≠ 0) (c : K) :
    ((unipUnit N hN t : GL ι K) : Matrix ι ι K) ≠ Matrix.scalar ι c := by
  intro he
  have h1 := congrFun (congrFun he a) b
  rw [unipUnit_apply_of_ne N hN t hab, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab] at h1
  exact h h1

/-- **A unipotent element survives modulo scalars**: if `φ : G →* X` kills only scalar matrices
and `1 + t • N ∈ G` has a nonzero off-diagonal entry, then its image is not `1`. -/
theorem map_unipUnit_ne_one {G : Subgroup (GL ι K)} {X : Type*} [Group X] (φ : G →* X)
    (hφ : ∀ g : G, φ g = 1 → ∃ c : K, ((g : GL ι K) : Matrix ι ι K) = Matrix.scalar ι c)
    {N : Matrix ι ι K} (hN : N * N = 0) {t : K} (hmem : unipUnit N hN t ∈ G) {a b : ι}
    (hab : a ≠ b) (h : t * N a b ≠ 0) : φ ⟨unipUnit N hN t, hmem⟩ ≠ 1 := by
  intro h1
  obtain ⟨c, hc⟩ := hφ _ h1
  exact unipUnit_ne_scalar hN hab h c hc

end Matrix

section SubgroupMap

variable {G₀ X : Type*} [Group G₀] [Group X] {G : Subgroup G₀} (φ : G →* X)

/-- A product relation `a * b = c` in `G₀` among elements of `G` holds for their images. -/
theorem map_subtype_mk_mul {a b c : G₀} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G)
    (h : a * b = c) : φ ⟨a, ha⟩ * φ ⟨b, hb⟩ = φ ⟨c, hc⟩ := by
  rw [← map_mul]
  exact congrArg φ (Subtype.ext h)

/-- Commuting elements of `G` have commuting images. -/
theorem map_subtype_mk_commute {a b : G₀} (ha : a ∈ G) (hb : b ∈ G) (h : Commute a b) :
    φ ⟨a, ha⟩ * φ ⟨b, hb⟩ = φ ⟨b, hb⟩ * φ ⟨a, ha⟩ := by
  rw [← map_mul, ← map_mul]
  exact congrArg φ (Subtype.ext h.eq)

/-- A conjugation relation `a * b * a⁻¹ = c * d` among elements of `G` holds for their images. -/
theorem map_subtype_mk_conj {a b c d : G₀} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G) (hd : d ∈ G)
    (h : a * b * a⁻¹ = c * d) :
    φ ⟨a, ha⟩ * φ ⟨b, hb⟩ * (φ ⟨a, ha⟩)⁻¹ = φ ⟨c, hc⟩ * φ ⟨d, hd⟩ := by
  rw [← map_inv, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg φ (Subtype.ext h)

/-- The image of a `p`-element of `G` is a `p`-element. -/
theorem isPElement_map_subtype_mk {p : ℕ} {a : G₀} (ha : a ∈ G) (h : IsPElement p a) :
    IsPElement p (φ ⟨a, ha⟩) := by
  obtain ⟨n, hn⟩ := h
  have h' : IsPElement p (⟨a, ha⟩ : G) := ⟨n, Subtype.ext (by simp [hn])⟩
  exact h'.map φ

end SubgroupMap

/-- Composing a central extension of order prime to `p` with an isomorphism `X ≃* Y` gives a
central extension of `Y` of order prime to `p` (with the same kernel). -/
theorem IsCoprimeCentralExt.map_mulEquiv {L X Y : Type*} [Group L] [Group X] [Group Y]
    {π : L →* X} {p : ℕ} (hπ : IsCoprimeCentralExt π p) (e : X ≃* Y) :
    IsCoprimeCentralExt (e.toMonoidHom.comp π) p := by
  have hk : (e.toMonoidHom.comp π).ker = π.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff]
  refine ⟨e.surjective.comp hπ.surjective, ?_, ?_⟩
  · rw [hk]
    exact hπ.ker_le_center
  · rw [hk]
    exact hπ.coprime

section Heisenberg

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The Heisenberg lemma on covers, without torus, for pairs indexed by a finite type**
(toolkit T0 + T2, `card_mul_prod_card_le_finrank_of_heisenberg_torus_of_cover`). Let
`π : L →* X` be a central extension with kernel of order prime to `p` and `ρ` a faithful
representation of `L`. Data in `X`: an additive family `z : F → X` and families `x i, y i : F → X`
(`i : κ`) of `p`-elements, with `z` and all `x i` pairwise commuting, `y i` commuting with `z` and
with `x j` for `j ≠ i`, and `y i b * x i a * (y i b)⁻¹ = x i a * z (c i * a * b)`, `c i ≠ 0`. If
`z t₀ ≠ 1`, then `|F| ^ |κ| ≤ dim W`. -/
theorem pow_card_le_finrank_of_heisenberg_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {L X : Type*} [Group L] [Group X] [Finite L] {π : L →* X} {p : ℕ}
    (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ)
    {F κ : Type*} [Field F] [Finite F] [Fintype κ]
    (z : F → X) (x y : κ → F → X) (c : κ → F) (hc : ∀ i, c i ≠ 0)
    (hzp : ∀ t, IsPElement p (z t)) (hxp : ∀ i a, IsPElement p (x i a))
    (hyp : ∀ i b, IsPElement p (y i b))
    (hz : ∀ s t, z (s + t) = z s * z t)
    (hzx : ∀ t i a, z t * x i a = x i a * z t)
    (hxx : ∀ i j a a', x i a * x j a' = x j a' * x i a)
    (hyz : ∀ i b t, y i b * z t = z t * y i b)
    (hyx : ∀ i j b a, j ≠ i → y j b * x i a = x i a * y j b)
    (hyxi : ∀ i b a, y i b * x i a * (y i b)⁻¹ = x i a * z (c i * a * b))
    {t₀ : F} (hz₀ : z t₀ ≠ 1) :
    Nat.card F ^ Fintype.card κ ≤ finrank K W := by
  set e := (Fintype.equivFin κ).symm
  have key := card_mul_prod_card_le_finrank_of_heisenberg_torus_of_cover hπ ρ hρ
    (n := Fintype.card κ) (M := fun _ => F) (N := fun _ => F) (Λ := Unit)
    z (fun i => x (e i)) (fun i => y (e i)) (fun i a => AddMonoidHom.mulLeft (c (e i) * a))
    (fun _ => 1) (fun _ => 1) hzp (fun i => hxp (e i)) (fun i => hyp (e i)) hz
    (fun t i => hzx t (e i)) (fun i j => hxx (e i) (e j)) (fun i => hyz (e i))
    (fun i j b a hji => hyx (e i) (e j) b a (e.injective.ne hji))
    (fun i b a => hyxi (e i) b a)
    (fun i b hb s => ⟨s / (c (e i) * b), by
      show c (e i) * (s / (c (e i) * b)) * b = s
      have := hc (e i)
      field_simp⟩)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => one_ne_zero)
    (fun _ t => by rw [inv_one, one_mul, mul_one, one_mul]) (fun _ i a => ⟨a, by simp⟩) hz₀
  simpa [Finset.prod_const] using key

end Heisenberg

end ShortestVectorLIP.Degree
