import ShortestVectorLIP.Groups.Degree.Classical.Unipotent

/-!
# Siegel transformations and the Heisenberg bound of type `D` (M10 data plan §4)

Let `ι` be a finite set of coordinates and `(eᵢ, fᵢ)`, `i < n`, a *hyperbolic frame*: `n` pairs of
distinct coordinates (`HyperbolicFrame ι n`). The **Siegel transformations**

* `siegelX fr hij t = 1 + t (E_{eᵢ eⱼ} − E_{fⱼ fᵢ})` (root `εᵢ − εⱼ`, `i ≠ j`),
* `siegelY fr i j t = 1 + t (E_{eᵢ fⱼ} − E_{eⱼ fᵢ})` (root `εᵢ + εⱼ`)

are isometries of the hyperbolic quadratic form `∑ᵢ v (eᵢ) v (fᵢ)` (`hypForm`) that fix all other
coordinates (`hypForm_siegelX_mulVec`, …); they are the long root elements of the orthogonal
groups `Ω⁺_{2n}(q)` and `Ω_{2n+1}(q)` (the root subsystem of type `D_n`). In characteristic two
`siegelY` is also the symplectic root element of `εᵢ + εⱼ`, so the same elements are the short
root elements of `Sp_{2n}(2^f)` (`Groups/Degree/Classical/Symplectic.lean`).

**Relations.** `siegelX` and `siegelY` are additive `p`-elements in characteristic `p`; the
commutation relations of the root system `D_n` hold (`commute_siegelX_siegelX`,
`commute_siegelY_siegelY`, `commute_siegelX_siegelY`, `commute_siegelX_siegelY_self`), and the two
commutator relations with unit constants are

* `⁅Y_{kl}(b), X_{ik}(a)⁆ = Y_{il}(−a b)` (`commutatorElement_siegelY_siegelX`, roots
  `(εₖ + εₗ) + (εᵢ − εₖ) = εᵢ + εₗ`),
* `⁅X_{kj}(b), X_{ik}(a)⁆ = X_{ij}(−a b)` (`commutatorElement_siegelX_siegelX`).

So for `n ≥ 3` every Siegel transformation is a commutator of Siegel transformations
(`siegelX_mem_commutator`, `siegelY_mem_commutator`): it lies in `Ω = ⁅O, O⁆` for every
subgroup `O` containing them, e.g. the isometry group of `quadFormPlus n K` or `quadFormOdd n K`
(the quadratic forms of CFSG's `StatedQuadPlus`, `StatedQuadOdd`; `isometrySubgroup`).

**The degree bound** (`siegel_pow_le_finrank_of_cover`, plan §4 rows `B_r` (q odd), `D_r`,
`Sp_{2r}(2^f)`): for `n = m + 3`, the unipotent radical of the parabolic of the highest root
`ε₀ + ε₁` of `D_n` contains the Heisenberg configuration with center `z = Y₀₁`, half
`{X_{0j}, X_{1j} : j ≥ 2}` and partners `{Y_{j1}, Y_{j0}}`:
`Y_{j1}(b) X_{0j}(a) Y_{j1}(b)⁻¹ = X_{0j}(a) Y₀₁(−a b)` and
`Y_{j0}(b) X_{1j}(a) Y_{j0}(b)⁻¹ = X_{1j}(a) Y₀₁(a b)`. If a subgroup `G ≤ GL ι K` contains all
Siegel transformations and `φ : G →* X` kills only scalar matrices, then every faithful
representation of every central extension of `X` of order prime to `p = char K` has dimension at
least `q ^ (2 (m + 1)) = q ^ (2 n − 4)` (toolkit T0 + T2).

## References

* `docs/notes/M10-data-plan.md`, §4 (rows `B_r` q odd, `Sp_{2r}(2^f)`, `D_r`).
-/

namespace ShortestVectorLIP.Degree

open Matrix Module
open scoped commutatorElement

/-- A **hyperbolic frame** of rank `n` in the coordinate set `ι`: two injective families
`e, f : Fin n → ι` with disjoint ranges (the coordinates of `n` hyperbolic pairs). -/
structure HyperbolicFrame (ι : Type*) (n : ℕ) where
  /-- The first coordinates of the hyperbolic pairs. -/
  e : Fin n → ι
  /-- The second coordinates of the hyperbolic pairs. -/
  f : Fin n → ι
  e_injective : Function.Injective e
  f_injective : Function.Injective f
  e_ne_f : ∀ i j, e i ≠ f j

namespace HyperbolicFrame

variable {ι : Type*} {n : ℕ} (fr : HyperbolicFrame ι n)

@[simp] theorem e_inj {i j : Fin n} : fr.e i = fr.e j ↔ i = j := fr.e_injective.eq_iff

@[simp] theorem f_inj {i j : Fin n} : fr.f i = fr.f j ↔ i = j := fr.f_injective.eq_iff

@[simp] theorem e_ne_f' (i j : Fin n) : fr.e i ≠ fr.f j := fr.e_ne_f i j

@[simp] theorem f_ne_e (i j : Fin n) : fr.f i ≠ fr.e j := (fr.e_ne_f j i).symm

/-- The frame `(Sum.inl i, Sum.inr i)` of `Fin n ⊕ Fin n` (the split orthogonal and the
symplectic models). -/
def plus (n : ℕ) : HyperbolicFrame (Fin n ⊕ Fin n) n :=
  ⟨Sum.inl, Sum.inr, Sum.inl_injective, Sum.inr_injective, fun _ _ => Sum.inl_ne_inr⟩

/-- The frame `(Sum.inl i, Sum.inr (Sum.inl i))` of `Fin n ⊕ (Fin n ⊕ Unit)` (the odd orthogonal
model). -/
def odd (n : ℕ) : HyperbolicFrame (Fin n ⊕ (Fin n ⊕ Unit)) n :=
  ⟨Sum.inl, Sum.inr ∘ Sum.inl, Sum.inl_injective, Sum.inr_injective.comp Sum.inl_injective,
    fun _ _ => Sum.inl_ne_inr⟩

end HyperbolicFrame

section Matrices

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] {n : ℕ}
  (fr : HyperbolicFrame ι n)

/-- The nilpotent part `E_{eᵢ eⱼ} − E_{fⱼ fᵢ}` of the Siegel transformation of `εᵢ − εⱼ`. -/
def siegelXMat (i j : Fin n) : Matrix ι ι K :=
  single (fr.e i) (fr.e j) 1 - single (fr.f j) (fr.f i) 1

/-- The nilpotent part `E_{eᵢ fⱼ} − E_{eⱼ fᵢ}` of the Siegel transformation of `εᵢ + εⱼ`. -/
def siegelYMat (i j : Fin n) : Matrix ι ι K :=
  single (fr.e i) (fr.f j) 1 - single (fr.e j) (fr.f i) 1

variable {fr}

theorem siegelXMat_mul_siegelXMat {i j k l : Fin n} (hjk : j ≠ k) (hil : i ≠ l) :
    siegelXMat (K := K) fr i j * siegelXMat fr k l = 0 := by
  simp [siegelXMat, sub_mul, mul_sub, hjk, hil]

theorem siegelXMat_mul_self {i j : Fin n} (hij : i ≠ j) :
    siegelXMat (K := K) fr i j * siegelXMat fr i j = 0 :=
  siegelXMat_mul_siegelXMat hij.symm hij

theorem siegelYMat_mul_siegelYMat (i j k l : Fin n) :
    siegelYMat (K := K) fr i j * siegelYMat fr k l = 0 := by
  simp [siegelYMat, sub_mul, mul_sub]

theorem siegelXMat_mul_siegelYMat {i j k l : Fin n} (hjk : j ≠ k) (hjl : j ≠ l) :
    siegelXMat (K := K) fr i j * siegelYMat fr k l = 0 := by
  simp [siegelXMat, siegelYMat, sub_mul, mul_sub, hjk, hjl]

theorem siegelYMat_mul_siegelXMat {i j k l : Fin n} (hkj : k ≠ j) (hlj : l ≠ j) :
    siegelYMat (K := K) fr k l * siegelXMat fr i j = 0 := by
  simp [siegelXMat, siegelYMat, sub_mul, mul_sub, hkj, hlj]

theorem siegelXMat_mul_siegelYMat_self {i j : Fin n} (hij : i ≠ j) :
    siegelXMat (K := K) fr i j * siegelYMat fr i j = siegelYMat fr i j * siegelXMat fr i j := by
  simp [siegelXMat, siegelYMat, sub_mul, mul_sub, hij, hij.symm]

omit [Fintype ι] in
theorem siegelYMat_swap (i j : Fin n) : siegelYMat (K := K) fr j i = -siegelYMat fr i j := by
  rw [siegelYMat, siegelYMat, neg_sub]

omit [Fintype ι] in
theorem siegelYMat_self (i : Fin n) : siegelYMat (K := K) fr i i = 0 := by
  rw [siegelYMat, sub_self]

/-- The commutator of `εₖ + εₗ` and `εᵢ − εₖ` (`k ≠ l`) in the Lie algebra:
`Y_{kl} X_{ik} − X_{ik} Y_{kl} = −Y_{il}`. -/
theorem siegelYMat_mul_siegelXMat_sub {i k l : Fin n} (hkl : k ≠ l) :
    siegelYMat (K := K) fr k l * siegelXMat fr i k - siegelXMat fr i k * siegelYMat fr k l =
      (-1 : K) • siegelYMat fr i l := by
  simp [siegelXMat, siegelYMat, sub_mul, mul_sub, hkl, hkl.symm]

/-- The commutator of `εₖ − εⱼ` and `εᵢ − εₖ` (`i ≠ j`) in the Lie algebra:
`X_{kj} X_{ik} − X_{ik} X_{kj} = −X_{ij}`. -/
theorem siegelXMat_mul_siegelXMat_sub {i j k : Fin n} (hij : i ≠ j) :
    siegelXMat (K := K) fr k j * siegelXMat fr i k - siegelXMat fr i k * siegelXMat fr k j =
      (-1 : K) • siegelXMat fr i j := by
  simp [siegelXMat, sub_mul, mul_sub, hij, hij.symm]

theorem siegelXMat_mulVec (i j : Fin n) (v : ι → K) :
    siegelXMat fr i j *ᵥ v = Pi.single (fr.e i) (v (fr.e j)) - Pi.single (fr.f j) (v (fr.f i)) := by
  ext x
  simp [siegelXMat, sub_mulVec, single_mulVec_eq, Pi.single_apply]

theorem siegelYMat_mulVec (i j : Fin n) (v : ι → K) :
    siegelYMat fr i j *ᵥ v = Pi.single (fr.e i) (v (fr.f j)) - Pi.single (fr.e j) (v (fr.f i)) := by
  ext x
  simp [siegelYMat, sub_mulVec, single_mulVec_eq, Pi.single_apply]

end Matrices

section Group

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] {n : ℕ}
  (fr : HyperbolicFrame ι n)

/-- **The Siegel transformation** `1 + t (E_{eᵢ eⱼ} − E_{fⱼ fᵢ})` of the root `εᵢ − εⱼ`
(`i ≠ j`). -/
def siegelX {i j : Fin n} (hij : i ≠ j) (t : K) : GL ι K :=
  unipUnit (siegelXMat fr i j) (siegelXMat_mul_self hij) t

/-- **The Siegel transformation** `1 + t (E_{eᵢ fⱼ} − E_{eⱼ fᵢ})` of the root `εᵢ + εⱼ`. -/
def siegelY (i j : Fin n) (t : K) : GL ι K :=
  unipUnit (siegelYMat fr i j) (siegelYMat_mul_siegelYMat i j i j) t

theorem coe_siegelX {i j : Fin n} (hij : i ≠ j) (t : K) :
    ((siegelX fr hij t : GL ι K) : Matrix ι ι K) = 1 + t • siegelXMat fr i j :=
  rfl

theorem coe_siegelY (i j : Fin n) (t : K) :
    ((siegelY fr i j t : GL ι K) : Matrix ι ι K) = 1 + t • siegelYMat fr i j :=
  rfl

theorem siegelX_add {i j : Fin n} (hij : i ≠ j) (s t : K) :
    siegelX fr hij (s + t) = siegelX fr hij s * siegelX fr hij t :=
  unipUnit_add _ _ s t

theorem siegelY_add (i j : Fin n) (s t : K) :
    siegelY fr i j (s + t) = siegelY fr i j s * siegelY fr i j t :=
  unipUnit_add _ _ s t

theorem isPElement_siegelX {p : ℕ} [CharP K p] {i j : Fin n} (hij : i ≠ j) (t : K) :
    IsPElement p (siegelX fr hij t) :=
  isPElement_unipUnit _ _ t

theorem isPElement_siegelY {p : ℕ} [CharP K p] (i j : Fin n) (t : K) :
    IsPElement p (siegelY fr i j t) :=
  isPElement_unipUnit _ _ t

theorem siegelY_swap (i j : Fin n) (t : K) : siegelY fr j i t = siegelY fr i j (-t) :=
  Units.ext (by rw [coe_siegelY, coe_siegelY, siegelYMat_swap, smul_neg, neg_smul])

theorem siegelY_self (i : Fin n) (t : K) : siegelY fr i i t = 1 :=
  unipUnit_of_eq_zero _ (siegelYMat_self i) t

/-- `X_{ij}` and `X_{kl}` commute if `j ≠ k` and `i ≠ l`. -/
theorem commute_siegelX_siegelX {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hil : i ≠ l) (a b : K) : Commute (siegelX fr hij a) (siegelX fr hkl b) :=
  commute_unipUnit _ _ (by
    rw [siegelXMat_mul_siegelXMat hjk hil, siegelXMat_mul_siegelXMat hil.symm hjk.symm]) a b

/-- The `Y`'s commute pairwise. -/
theorem commute_siegelY_siegelY (i j k l : Fin n) (a b : K) :
    Commute (siegelY fr i j a) (siegelY fr k l b) :=
  commute_unipUnit _ _ (by rw [siegelYMat_mul_siegelYMat, siegelYMat_mul_siegelYMat]) a b

/-- `X_{ij}` and `Y_{kl}` commute if `j ∉ {k, l}`. -/
theorem commute_siegelX_siegelY {i j k l : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hjl : j ≠ l)
    (a b : K) : Commute (siegelX fr hij a) (siegelY fr k l b) :=
  commute_unipUnit _ _ (by
    rw [siegelXMat_mul_siegelYMat hjk hjl, siegelYMat_mul_siegelXMat hjk.symm hjl.symm]) a b

/-- `X_{ij}` and `Y_{ij}` commute (their roots sum to `2εᵢ`, not a root of `D_n`). -/
theorem commute_siegelX_siegelY_self {i j : Fin n} (hij : i ≠ j) (a b : K) :
    Commute (siegelX fr hij a) (siegelY fr i j b) :=
  commute_unipUnit _ _ (siegelXMat_mul_siegelYMat_self hij) a b

/-- `X_{ij}` and `Y_{ji}` commute. -/
theorem commute_siegelX_siegelY_swap {i j : Fin n} (hij : i ≠ j) (a b : K) :
    Commute (siegelX fr hij a) (siegelY fr j i b) := by
  rw [siegelY_swap]
  exact commute_siegelX_siegelY_self fr hij a (-b)

/-- **The Heisenberg relation** `Y_{kl}(b) X_{ik}(a) Y_{kl}(b)⁻¹ = X_{ik}(a) Y_{il}(−a b)`
(`i ≠ k ≠ l`; for `i = l` both sides reduce to the commutation of `Y_{ki}` and `X_{ik}`). -/
theorem siegelY_conj_siegelX {i k l : Fin n} (hik : i ≠ k) (hkl : k ≠ l) (a b : K) :
    siegelY fr k l b * siegelX fr hik a * (siegelY fr k l b)⁻¹ =
      siegelX fr hik a * siegelY fr i l (-1 * a * b) :=
  unipUnit_conj (siegelXMat_mul_self hik) (siegelYMat_mul_siegelYMat k l k l)
    (siegelYMat_mul_siegelYMat i l i l) (siegelXMat_mul_siegelYMat hik.symm hkl)
    (siegelYMat_mul_siegelYMat i l k l) (siegelYMat_mul_siegelXMat_sub hkl) a b

/-- **Commutator relation of `εₖ + εₗ` and `εᵢ − εₖ`**: `⁅Y_{kl}(b), X_{ik}(a)⁆ = Y_{il}(−a b)`
(`i ≠ k ≠ l`). -/
theorem commutatorElement_siegelY_siegelX {i k l : Fin n} (hik : i ≠ k) (hkl : k ≠ l)
    (a b : K) :
    ⁅siegelY fr k l b, siegelX fr hik a⁆ = siegelY fr i l (-1 * a * b) :=
  commutatorElement_unipUnit (siegelXMat_mul_self hik) (siegelYMat_mul_siegelYMat k l k l)
    (siegelYMat_mul_siegelYMat i l i l) (siegelXMat_mul_siegelYMat hik.symm hkl)
    (siegelYMat_mul_siegelXMat hik hkl.symm) (siegelYMat_mul_siegelYMat i l k l)
    (siegelYMat_mul_siegelXMat_sub hkl) a b

/-- **Commutator relation of `εₖ − εⱼ` and `εᵢ − εₖ`**: `⁅X_{kj}(b), X_{ik}(a)⁆ = X_{ij}(−a b)`
for distinct `i, j, k`. -/
theorem commutatorElement_siegelX_siegelX {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hkj : k ≠ j) (a b : K) :
    ⁅siegelX fr hkj b, siegelX fr hik a⁆ = siegelX fr hij (-1 * a * b) :=
  commutatorElement_unipUnit (siegelXMat_mul_self hik) (siegelXMat_mul_self hkj)
    (siegelXMat_mul_self hij) (siegelXMat_mul_siegelXMat hik.symm hij)
    (siegelXMat_mul_siegelXMat hij.symm hik) (siegelXMat_mul_siegelXMat hkj.symm hij)
    (siegelXMat_mul_siegelXMat_sub hij) a b

/-- Two indices of `Fin (m + 3)` miss a third one. -/
theorem exists_ne_ne_fin_add_three {m : ℕ} (i j : Fin (m + 3)) :
    ∃ k : Fin (m + 3), i ≠ k ∧ j ≠ k := by
  have key : ∃ k : ℕ, k < 3 ∧ i.val ≠ k ∧ j.val ≠ k := by
    by_cases h0 : i.val ≠ 0 ∧ j.val ≠ 0
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : i.val ≠ 1 ∧ j.val ≠ 1
    · exact ⟨1, by omega, h1⟩
    exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨k, hk, hik, hjk⟩ := key
  exact ⟨⟨k, by omega⟩, fun h => hik (congrArg Fin.val h), fun h => hjk (congrArg Fin.val h)⟩

/-- **The Siegel transformations of `εᵢ − εⱼ` are commutators** (rank `≥ 3`): they lie in
`⁅O, O⁆` for every subgroup `O` containing all `X`'s. -/
theorem siegelX_mem_commutator {m : ℕ} (fr : HyperbolicFrame ι (m + 3)) (O : Subgroup (GL ι K))
    (hX : ∀ (i j : Fin (m + 3)) (hij : i ≠ j) (t : K), siegelX fr hij t ∈ O)
    {i j : Fin (m + 3)} (hij : i ≠ j) (t : K) : siegelX fr hij t ∈ ⁅O, O⁆ := by
  obtain ⟨k, hik, hjk⟩ := exists_ne_ne_fin_add_three i j
  have h := commutatorElement_siegelX_siegelX fr hij hik (Ne.symm hjk) 1 (-t)
  rw [show (-1 : K) * 1 * -t = t by ring] at h
  rw [← h]
  exact Subgroup.commutator_mem_commutator (hX _ _ _ _) (hX _ _ _ _)

/-- **The Siegel transformations of `εᵢ + εₗ` are commutators** (rank `≥ 3`): they lie in
`⁅O, O⁆` for every subgroup `O` containing all `X`'s and `Y`'s. -/
theorem siegelY_mem_commutator {m : ℕ} (fr : HyperbolicFrame ι (m + 3)) (O : Subgroup (GL ι K))
    (hX : ∀ (i j : Fin (m + 3)) (hij : i ≠ j) (t : K), siegelX fr hij t ∈ O)
    (hY : ∀ (i j : Fin (m + 3)) (t : K), siegelY fr i j t ∈ O) (i l : Fin (m + 3)) (t : K) :
    siegelY fr i l t ∈ ⁅O, O⁆ := by
  by_cases hil : i = l
  · subst hil
    rw [siegelY_self]
    exact Subgroup.one_mem _
  obtain ⟨k, hik, hlk⟩ := exists_ne_ne_fin_add_three i l
  have h := commutatorElement_siegelY_siegelX fr hik (Ne.symm hlk) 1 (-t)
  rw [show (-1 : K) * 1 * -t = t by ring] at h
  rw [← h]
  exact Subgroup.commutator_mem_commutator (hY _ _ _) (hX _ _ _ _)

end Group

section Isometry

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] {n : ℕ}
  (fr : HyperbolicFrame ι n)

/-- The hyperbolic quadratic form `∑ᵢ v (eᵢ) v (fᵢ)` of a frame. -/
def hypForm (v : ι → K) : K :=
  ∑ i, v (fr.e i) * v (fr.f i)

variable {fr}

theorem siegelX_mulVec_e {i j : Fin n} (hij : i ≠ j) (t : K) (v : ι → K) (k : Fin n) :
    (((siegelX fr hij t : GL ι K) : Matrix ι ι K) *ᵥ v) (fr.e k) =
      v (fr.e k) + if k = i then t * v (fr.e j) else 0 := by
  simp [coe_siegelX, add_mulVec, smul_mulVec, siegelXMat_mulVec, Pi.single_apply, mul_ite]

theorem siegelX_mulVec_f {i j : Fin n} (hij : i ≠ j) (t : K) (v : ι → K) (k : Fin n) :
    (((siegelX fr hij t : GL ι K) : Matrix ι ι K) *ᵥ v) (fr.f k) =
      v (fr.f k) - if k = j then t * v (fr.f i) else 0 := by
  simp [coe_siegelX, add_mulVec, smul_mulVec, siegelXMat_mulVec, Pi.single_apply, mul_ite,
    sub_eq_add_neg]

theorem siegelY_mulVec_e (i j : Fin n) (t : K) (v : ι → K) (k : Fin n) :
    (((siegelY fr i j t : GL ι K) : Matrix ι ι K) *ᵥ v) (fr.e k) =
      v (fr.e k) + ((if k = i then t * v (fr.f j) else 0) -
        if k = j then t * v (fr.f i) else 0) := by
  simp [coe_siegelY, add_mulVec, smul_mulVec, siegelYMat_mulVec, Pi.single_apply, mul_ite,
    mul_sub]

theorem siegelY_mulVec_f (i j : Fin n) (t : K) (v : ι → K) (k : Fin n) :
    (((siegelY fr i j t : GL ι K) : Matrix ι ι K) *ᵥ v) (fr.f k) = v (fr.f k) := by
  simp [coe_siegelY, add_mulVec, smul_mulVec, siegelYMat_mulVec]

/-- The Siegel transformations fix the coordinates outside the frame. -/
theorem siegelX_mulVec_of_ne {i j : Fin n} (hij : i ≠ j) (t : K) (v : ι → K) {x : ι}
    (hxe : ∀ k, x ≠ fr.e k) (hxf : ∀ k, x ≠ fr.f k) :
    (((siegelX fr hij t : GL ι K) : Matrix ι ι K) *ᵥ v) x = v x := by
  simp [coe_siegelX, add_mulVec, smul_mulVec, siegelXMat_mulVec, hxe, hxf]

theorem siegelY_mulVec_of_ne (i j : Fin n) (t : K) (v : ι → K) {x : ι}
    (hxe : ∀ k, x ≠ fr.e k) :
    (((siegelY fr i j t : GL ι K) : Matrix ι ι K) *ᵥ v) x = v x := by
  simp [coe_siegelY, add_mulVec, smul_mulVec, siegelYMat_mulVec, hxe]

/-- The Siegel transformations of `εᵢ − εⱼ` preserve the hyperbolic form. -/
theorem hypForm_siegelX_mulVec {i j : Fin n} (hij : i ≠ j) (t : K) (v : ι → K) :
    hypForm fr (((siegelX fr hij t : GL ι K) : Matrix ι ι K) *ᵥ v) = hypForm fr v := by
  simp only [hypForm, siegelX_mulVec_e hij, siegelX_mulVec_f hij, add_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hij.symm, ite_false]
  ring

/-- The Siegel transformations of `εᵢ + εⱼ` preserve the hyperbolic form. -/
theorem hypForm_siegelY_mulVec (i j : Fin n) (t : K) (v : ι → K) :
    hypForm fr (((siegelY fr i j t : GL ι K) : Matrix ι ι K) *ᵥ v) = hypForm fr v := by
  simp only [hypForm, siegelY_mulVec_e, siegelY_mulVec_f, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- The split quadratic form `∑ᵢ v (inl i) v (inr i)` on `K ^ (Fin n ⊕ Fin n)` (the form of
CFSG's `StatedQuadPlus`). -/
def quadFormPlus (n : ℕ) (K : Type*) [CommRing K] (v : Fin n ⊕ Fin n → K) : K :=
  ∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i)

/-- The odd quadratic form `∑ᵢ v (inl i) v (inr (inl i)) + v (inr (inr ())) ^ 2` on
`K ^ (Fin n ⊕ (Fin n ⊕ Unit))` (the form of CFSG's `StatedQuadOdd`). -/
def quadFormOdd (n : ℕ) (K : Type*) [CommRing K] (v : Fin n ⊕ (Fin n ⊕ Unit) → K) : K :=
  ∑ i, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) + v (Sum.inr (Sum.inr ())) ^ 2

/-- The isometry group of a function `Q` on `K ^ ι` (the subgroup generated by the matrices
preserving `Q`, as in CFSG's `isometryCore`). -/
def isometrySubgroup {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : (ι → K) → K) :
    Subgroup (GL ι K) :=
  Subgroup.closure {A : GL ι K | ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v}

theorem siegelX_mem_isometrySubgroup_plus {i j : Fin n} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.plus n) hij t ∈ isometrySubgroup (quadFormPlus n K) :=
  Subgroup.subset_closure fun v => hypForm_siegelX_mulVec (fr := HyperbolicFrame.plus n) hij t v

theorem siegelY_mem_isometrySubgroup_plus (i j : Fin n) (t : K) :
    siegelY (HyperbolicFrame.plus n) i j t ∈ isometrySubgroup (quadFormPlus n K) :=
  Subgroup.subset_closure fun v => hypForm_siegelY_mulVec (fr := HyperbolicFrame.plus n) i j t v

theorem siegelX_mem_isometrySubgroup_odd {i j : Fin n} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.odd n) hij t ∈ isometrySubgroup (quadFormOdd n K) := by
  refine Subgroup.subset_closure fun v => ?_
  change hypForm (HyperbolicFrame.odd n) _ + _ = hypForm (HyperbolicFrame.odd n) v + _
  rw [hypForm_siegelX_mulVec, siegelX_mulVec_of_ne hij t v (fun k => Sum.inr_ne_inl)
    (fun k h => by simp [HyperbolicFrame.odd] at h)]

theorem siegelY_mem_isometrySubgroup_odd (i j : Fin n) (t : K) :
    siegelY (HyperbolicFrame.odd n) i j t ∈ isometrySubgroup (quadFormOdd n K) := by
  refine Subgroup.subset_closure fun v => ?_
  change hypForm (HyperbolicFrame.odd n) _ + _ = hypForm (HyperbolicFrame.odd n) v + _
  rw [hypForm_siegelY_mulVec, siegelY_mulVec_of_ne i j t v (fun k => Sum.inr_ne_inl)]

/-- **Every Siegel transformation lies in `Ω⁺ = ⁅O, O⁆`** for the split form (rank `≥ 3`). -/
theorem siegelX_mem_omega_plus {m : ℕ} {i j : Fin (m + 3)} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.plus (m + 3)) hij t ∈
      ⁅isometrySubgroup (quadFormPlus (m + 3) K), isometrySubgroup (quadFormPlus (m + 3) K)⁆ :=
  siegelX_mem_commutator _ _ (fun _ _ h t => siegelX_mem_isometrySubgroup_plus h t) hij t

theorem siegelY_mem_omega_plus {m : ℕ} (i j : Fin (m + 3)) (t : K) :
    siegelY (HyperbolicFrame.plus (m + 3)) i j t ∈
      ⁅isometrySubgroup (quadFormPlus (m + 3) K), isometrySubgroup (quadFormPlus (m + 3) K)⁆ :=
  siegelY_mem_commutator _ _ (fun _ _ h t => siegelX_mem_isometrySubgroup_plus h t)
    (fun i j t => siegelY_mem_isometrySubgroup_plus i j t) i j t

/-- **Every Siegel transformation lies in `Ω = ⁅O, O⁆`** for the odd form (rank `≥ 3`). -/
theorem siegelX_mem_omega_odd {m : ℕ} {i j : Fin (m + 3)} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.odd (m + 3)) hij t ∈
      ⁅isometrySubgroup (quadFormOdd (m + 3) K), isometrySubgroup (quadFormOdd (m + 3) K)⁆ :=
  siegelX_mem_commutator _ _ (fun _ _ h t => siegelX_mem_isometrySubgroup_odd h t) hij t

theorem siegelY_mem_omega_odd {m : ℕ} (i j : Fin (m + 3)) (t : K) :
    siegelY (HyperbolicFrame.odd (m + 3)) i j t ∈
      ⁅isometrySubgroup (quadFormOdd (m + 3) K), isometrySubgroup (quadFormOdd (m + 3) K)⁆ :=
  siegelY_mem_commutator _ _ (fun _ _ h t => siegelX_mem_isometrySubgroup_odd h t)
    (fun i j t => siegelY_mem_isometrySubgroup_odd i j t) i j t

end Isometry

section Bound

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {m : ℕ}
variable {K' W : Type*} [Field K'] [AddCommGroup W] [Module K' W]

/-- The indices `2, …, m + 2` of `Fin (m + 3)`. -/
def siegelMid (m : ℕ) (j : Fin (m + 1)) : Fin (m + 3) :=
  ⟨j.val + 2, by omega⟩

theorem siegelMid_ne_zero (j : Fin (m + 1)) : siegelMid m j ≠ 0 := fun h => by
  have h' := congrArg Fin.val h
  simp [siegelMid] at h'

theorem siegelMid_ne_one (j : Fin (m + 1)) : siegelMid m j ≠ 1 := fun h => by
  have h' := congrArg Fin.val h
  simp [siegelMid] at h'

theorem siegelMid_injective : Function.Injective (siegelMid m) := fun a b h => by
  have h' := congrArg Fin.val h
  simp only [siegelMid, Nat.add_right_cancel_iff] at h'
  exact Fin.ext h'

theorem zero_ne_one_fin_add_three : (0 : Fin (m + 3)) ≠ 1 := fun h => by
  have h' := congrArg Fin.val h
  simp at h'

/-- **The Heisenberg bound of type `D`** (plan §4, rows `B_r` q odd, `Sp_{2r}(2^f)`, `D_r`): let
`K` be a finite field of characteristic `p`, `fr` a hyperbolic frame of rank `m + 3` in `ι`,
`G ≤ GL ι K` a subgroup containing all Siegel transformations, `φ : G →* X` a homomorphism
killing only scalar matrices, and `π : L →* X` a central extension of a finite group whose kernel
has order prime to `p`. Every faithful representation `W` of `L` over an algebraically closed
field of characteristic zero has `q ^ (2 (m + 1)) ≤ dim W`, `q = |K|`. -/
theorem siegel_pow_le_finrank_of_cover [IsAlgClosed K'] [CharZero K'] [FiniteDimensional K' W]
    [Finite K] {p : ℕ} [CharP K p] (fr : HyperbolicFrame ι (m + 3)) (G : Subgroup (GL ι K))
    (hXG : ∀ (i j : Fin (m + 3)) (hij : i ≠ j) (t : K), siegelX fr hij t ∈ G)
    (hYG : ∀ (i j : Fin (m + 3)) (t : K), siegelY fr i j t ∈ G)
    {X : Type*} [Group X] (φ : G →* X)
    (hφ : ∀ g : G, φ g = 1 → ∃ c : K, ((g : GL ι K) : Matrix ι ι K) = Matrix.scalar ι c)
    {L : Type*} [Group L] [Finite L] {π : L →* X} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K'] W)) (hρ : Function.Injective ρ) :
    Nat.card K ^ (2 * (m + 1)) ≤ finrank K' W := by
  have h01 := zero_ne_one_fin_add_three (m := m)
  have h0 : ∀ j, (0 : Fin (m + 3)) ≠ siegelMid m j := fun j h => siegelMid_ne_zero j h.symm
  have h1 : ∀ j, (1 : Fin (m + 3)) ≠ siegelMid m j := fun j h => siegelMid_ne_one j h.symm
  have hmid : ∀ {i j}, i ≠ j → siegelMid m i ≠ siegelMid m j :=
    fun h e => h (siegelMid_injective e)
  let z : K → X := fun t => φ ⟨siegelY fr 0 1 t, hYG 0 1 t⟩
  let x : Fin (m + 1) ⊕ Fin (m + 1) → K → X := Sum.elim
    (fun j a => φ ⟨siegelX fr (h0 j) a, hXG _ _ (h0 j) a⟩)
    (fun j a => φ ⟨siegelX fr (h1 j) a, hXG _ _ (h1 j) a⟩)
  let y : Fin (m + 1) ⊕ Fin (m + 1) → K → X := Sum.elim
    (fun j b => φ ⟨siegelY fr (siegelMid m j) 1 b, hYG _ _ b⟩)
    (fun j b => φ ⟨siegelY fr (siegelMid m j) 0 b, hYG _ _ b⟩)
  let c : Fin (m + 1) ⊕ Fin (m + 1) → K := Sum.elim (fun _ => -1) (fun _ => 1)
  have key : Nat.card K ^ Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) ≤ finrank K' W := by
    refine pow_card_le_finrank_of_heisenberg_of_cover hπ ρ hρ z x y c ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ (t₀ := 1) ?_
    · rintro (j | j) <;> simp [c]
    · exact fun t => isPElement_map_subtype_mk φ _ (isPElement_siegelY fr 0 1 t)
    · rintro (j | j) a
      · exact isPElement_map_subtype_mk φ _ (isPElement_siegelX fr (h0 j) a)
      · exact isPElement_map_subtype_mk φ _ (isPElement_siegelX fr (h1 j) a)
    · rintro (j | j) b
      · exact isPElement_map_subtype_mk φ _ (isPElement_siegelY fr _ _ b)
      · exact isPElement_map_subtype_mk φ _ (isPElement_siegelY fr _ _ b)
    · exact fun s t => (map_subtype_mk_mul φ _ _ _ (siegelY_add fr 0 1 s t).symm).symm
    · rintro t (j | j) a
      · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY fr (h0 j)
          (siegelMid_ne_zero j) (siegelMid_ne_one j) a t).symm
      · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY fr (h1 j)
          (siegelMid_ne_zero j) (siegelMid_ne_one j) a t).symm
    · rintro (j | j) (k | k) a a'
      · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelX fr (h0 j) (h0 k)
          (siegelMid_ne_zero j) (h0 k) a a')
      · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelX fr (h0 j) (h1 k)
          (siegelMid_ne_one j) (h0 k) a a')
      · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelX fr (h1 j) (h0 k)
          (siegelMid_ne_zero j) (h1 k) a a')
      · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelX fr (h1 j) (h1 k)
          (siegelMid_ne_one j) (h1 k) a a')
    · rintro (j | j) b t
      · exact map_subtype_mk_commute φ _ _ (commute_siegelY_siegelY fr _ _ _ _ b t)
      · exact map_subtype_mk_commute φ _ _ (commute_siegelY_siegelY fr _ _ _ _ b t)
    · rintro (i | i) (j | j) b a hji
      · have hij : i ≠ j := fun e => hji (by rw [e])
        exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY fr (h0 i) (hmid hij)
          (siegelMid_ne_one i) a b).symm
      · by_cases hij : i = j
        · subst hij
          exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY_swap fr (h0 i) a b).symm
        · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY fr (h0 i) (hmid hij)
            (siegelMid_ne_zero i) a b).symm
      · by_cases hij : i = j
        · subst hij
          exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY_swap fr (h1 i) a b).symm
        · exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY fr (h1 i) (hmid hij)
            (siegelMid_ne_one i) a b).symm
      · have hij : i ≠ j := fun e => hji (by rw [e])
        exact map_subtype_mk_commute φ _ _ (commute_siegelX_siegelY fr (h1 i) (hmid hij)
          (siegelMid_ne_zero i) a b).symm
    · rintro (j | j) b a
      · exact map_subtype_mk_conj φ _ _ _ _
          (siegelY_conj_siegelX fr (h0 j) (siegelMid_ne_one j) a b)
      · have h := siegelY_conj_siegelX fr (h1 j) (siegelMid_ne_zero j) a b
        rw [siegelY_swap fr 0 1, show -(-1 * a * b) = 1 * a * b by ring] at h
        exact map_subtype_mk_conj φ _ _ _ _ h
    · refine map_unipUnit_ne_one φ hφ _ (hYG 0 1 1) (fr.e_ne_f 0 1) ?_
      simp [siegelYMat, h01, h01.symm]
  rw [Fintype.card_sum, Fintype.card_fin] at key
  rwa [two_mul]

end Bound

end ShortestVectorLIP.Degree
