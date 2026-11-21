import SingleExponentialLIP.Foundations
import SingleExponentialLIP.Groups.IntegralGroups
import SingleExponentialLIP.Algorithm.Oracles
import SingleExponentialLIP.Algorithm.SLP

/-!
# Matrix groups through their permutation action modulo 3 (Section 4, Lemma 8)

Section 4 of the paper fixes a lattice `M` of rank `d` with a basis and its positive definite
rational Gram matrix `Q`, and is given generators of a group `G ≤ GL(M) ∩ O(Q)`. By Lemma 8 the
action of `G` on `M/3M` is faithful, so permutation-group operations on the `3^d` residue vectors
compute in `G`, and straight-line programs found for permutations are lifted by evaluating them in
the matrix generators [KL90, Secs. 3–4, 9]. This module is the Level-F side of that conversion.
All definitions are computable; proofs are classical.

* `res3Equiv d`: the residue vectors `(ℤ/3)^d` numbered by their base-3 digits.
* `glOfDet`, `glOfDet?`, `glOfInv`: elements of `GL_d(ℤ)` from integer matrices.
  `IsQIsometry Q g` is `gᵀ Q g = Q`, that is, `g ∈ aut Q`.
* `permOf3 : GL_d(ℤ) →* Sym(3^d)`: the action on `M/3M`. By Lemma 8 it is injective on every finite
  subgroup (`permOf3_injOn_of_finite`) and on the `Q`-isometries of a positive definite `Q`
  (`permOf3_injOn`).
* `matMem O S g`: constructive membership of a matrix `g` in `⟨S⟩` through the permutation
  membership oracle `MembershipOracle`. For `Q`-isometries, a returned program evaluates to `g` on
  the matrix generators (`eval_of_matMem_eq_some`), and `none` is returned exactly for non-members
  (`matMem_eq_none_iff`).
* Converting programs back: `permOf3_eval_eq`, and the principle "evaluate in the matrix
  generators" `eval_eq_of_eval_map_eq`. Subgroups of the permutation image are represented by
  their preimages: `closure_lift_eq`, and in general `closure_lift_eq_of_injOn`,
  `closure_lift_eq_inf_comap_of_injOn` and, for maps that are homomorphisms only on `⟨S⟩`,
  `mem_closure_lift_iff_of_map_mul`.
* Auxiliary actions on `Fin K`: the combined action on `Fin (3^d + K)`, the disjoint union
  `(M/3M) ⊔ Fin K`, for an auxiliary action given by a homomorphism (`combinedPerm`), by a
  homomorphism on a subgroup (`combinedPermOn`), or by a function that is a homomorphism on the
  group in question (`combinedPermFun`). It is faithful on `Q`-isometries (`combinedPerm_injOn`,
  `combinedPermOn_injective`, `combinedPermFun_injOn`), and the kernel of the auxiliary action is
  the pointwise stabilizer of the second block (`ker_eq_comap_combinedPerm`,
  `bijOn_inf_ker_combinedPerm`, `bijOn_ker_combinedPermOn`). Lifting generators of that stabilizer
  gives generators of the kernel (`closure_lift_eq_inf_ker`, `mem_closure_lift_iff_ker_fun`).
* Eq. (20) for the generated group, hence for the value and all intermediate values of every
  program: `abs_entry_le_ceil_of_mem_closure`, `abs_entry_eval_le_ceil`,
  `abs_entry_le_ceil_of_mem_values`, and square-root forms.
-/

namespace SingleExponentialLIP.Algorithm

open Matrix

/-! ### Straight-line programs and lifting of subgroups -/

namespace SLP

variable {G H : Type*} [Group G] [Group H]

/-- Evaluation commutes with a function that is multiplicative on a subgroup containing the
generators. This covers auxiliary actions that are homomorphisms only on the group in question. -/
theorem eval_map_of_map_mul (K : Subgroup G) (f : G → H)
    (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y) (S : List G) (hS : ∀ x ∈ S, x ∈ K)
    (p : SLP) : eval (S.map f) p = f (eval S p) := by
  let φ : K →* H := MonoidHom.mk' (fun k => f k.1) fun a b => hf a.1 a.2 b.1 b.2
  let S' : List K := S.pmap (fun x hx => ⟨x, hx⟩) hS
  have h1 : S'.map K.subtype = S := by
    simp only [S', List.map_pmap, Subgroup.subtype_apply]
    exact List.pmap_eq_self.2 fun _ _ => rfl
  have h2 : S'.map φ = S.map f := by
    simp only [S', List.map_pmap]
    exact List.pmap_eq_map hS
  rw [← h2, eval_map]
  conv_rhs => rw [← h1, eval_map]
  rfl

end SLP

/-- The set of entries of a mapped list is the image of the set of entries. -/
theorem setOf_mem_map {α β : Type*} (f : α → β) (S : List α) :
    {y | y ∈ S.map f} = f '' {x | x ∈ S} :=
  Set.ext fun _ => List.mem_map

section Lifting

variable {G P : Type*} [Group G] [Group P]

/-- The image of `A ∩ φ⁻¹(R)` is `φ(A) ∩ R`. -/
theorem map_inf_comap_eq (φ : G →* P) (A : Subgroup G) (R : Subgroup P) :
    (A ⊓ R.comap φ).map φ = A.map φ ⊓ R := by
  ext π
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_comap]
  constructor
  · rintro ⟨g, ⟨hgA, hgR⟩, rfl⟩
    exact ⟨⟨g, hgA, rfl⟩, hgR⟩
  · rintro ⟨⟨g, hgA, rfl⟩, hR⟩
    exact ⟨g, ⟨hgA, hR⟩, rfl⟩

/-- Two subgroups inside a set on which a homomorphism is injective coincide when their images
do. -/
theorem eq_of_map_eq_of_injOn {φ : G →* P} {A : Set G} (hφ : Set.InjOn φ A)
    {K₁ K₂ : Subgroup G} (h₁ : ∀ x ∈ K₁, x ∈ A) (h₂ : ∀ x ∈ K₂, x ∈ A)
    (h : K₁.map φ = K₂.map φ) : K₁ = K₂ := by
  have key : ∀ {L₁ L₂ : Subgroup G}, (∀ x ∈ L₁, x ∈ A) → (∀ x ∈ L₂, x ∈ A) →
      L₁.map φ = L₂.map φ → L₁ ≤ L₂ := by
    intro L₁ L₂ hL₁ hL₂ hL x hx
    have hmem : φ x ∈ L₂.map φ := by
      rw [← hL]
      exact Subgroup.mem_map_of_mem φ hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hmem
    rwa [hφ (hL₁ x hx) (hL₂ y hy) hyx.symm]
  exact le_antisymm (key h₁ h₂ h) (key h₂ h₁ h.symm)

/-- **Lifting generators of a subgroup.** Let `φ` be injective on a set `A` containing `⟨S⟩` and
`K`. If programs `T` over the images `φ S` have values generating `φ K`, then their values on `S`
generate `K`. -/
theorem closure_lift_eq_of_injOn {φ : G →* P} {A : Set G} (hφ : Set.InjOn φ A) (S : List G)
    (hSA : ∀ x ∈ Subgroup.closure {x | x ∈ S}, x ∈ A) {K : Subgroup G} (hKA : ∀ x ∈ K, x ∈ A)
    (T : List SLP) (hT : Subgroup.closure {π | π ∈ T.map (SLP.eval (S.map φ))} = K.map φ) :
    Subgroup.closure {x | x ∈ T.map (SLP.eval S)} = K := by
  have hle : Subgroup.closure {x | x ∈ T.map (SLP.eval S)} ≤ Subgroup.closure {x | x ∈ S} := by
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact SLP.eval_mem_closure S p
  refine eq_of_map_eq_of_injOn hφ (fun x hx => hSA x (hle hx)) hKA ?_
  have hmap : (T.map (SLP.eval S)).map φ = T.map (SLP.eval (S.map φ)) := by
    rw [List.map_map]
    congr 1
    funext p
    exact (SLP.eval_map φ S p).symm
  rw [MonoidHom.map_closure, ← setOf_mem_map, hmap, hT]

/-- **Lifting generators of a subgroup cut out in the image.** Let `φ` be injective on `⟨S⟩` and
let `R` be a subgroup of `P`. If programs `T` over `φ S` have values generating `⟨φ S⟩ ∩ R`, then
their values on `S` generate `⟨S⟩ ∩ φ⁻¹(R)`. -/
theorem closure_lift_eq_inf_comap_of_injOn {φ : G →* P} (S : List G)
    (hφ : Set.InjOn φ (Subgroup.closure {x | x ∈ S})) (R : Subgroup P) (T : List SLP)
    (hT : Subgroup.closure {π | π ∈ T.map (SLP.eval (S.map φ))} =
      Subgroup.closure {π | π ∈ S.map φ} ⊓ R) :
    Subgroup.closure {x | x ∈ T.map (SLP.eval S)} = Subgroup.closure {x | x ∈ S} ⊓ R.comap φ := by
  refine closure_lift_eq_of_injOn hφ S (fun _ hx => hx) (fun _ hx => (Subgroup.mem_inf.1 hx).1)
    T ?_
  rw [hT, map_inf_comap_eq, MonoidHom.map_closure, setOf_mem_map]

/-- **Lifting generators for a map that is a homomorphism only on `⟨S⟩`.** Let `f` be
multiplicative and injective on `⟨S⟩`, and let `R` be a subgroup of `P`. If programs `T` over
`f S` have values generating `⟨f S⟩ ∩ R`, then their values on `S` generate
`{g ∈ ⟨S⟩ | f g ∈ R}`. -/
theorem mem_closure_lift_iff_of_map_mul (f : G → P) (S : List G)
    (hf : ∀ x ∈ Subgroup.closure {x | x ∈ S}, ∀ y ∈ Subgroup.closure {x | x ∈ S},
      f (x * y) = f x * f y)
    (hinj : Set.InjOn f (Subgroup.closure {x | x ∈ S})) (R : Subgroup P) (T : List SLP)
    (hT : Subgroup.closure {π | π ∈ T.map (SLP.eval (S.map f))} =
      Subgroup.closure {π | π ∈ S.map f} ⊓ R) (g : G) :
    g ∈ Subgroup.closure {x | x ∈ T.map (SLP.eval S)} ↔
      g ∈ Subgroup.closure {x | x ∈ S} ∧ f g ∈ R := by
  set H := Subgroup.closure {x | x ∈ S} with hH
  let φ : H →* P := MonoidHom.mk' (fun h => f h.1) fun a b => hf a.1 a.2 b.1 b.2
  let S' : List H := S.pmap (fun x hx => ⟨x, Subgroup.subset_closure hx⟩) fun _ hx => hx
  have h1 : S'.map H.subtype = S := by
    simp only [S', List.map_pmap, Subgroup.subtype_apply]
    exact List.pmap_eq_self.2 fun _ _ => rfl
  have h2 : S'.map φ = S.map f := by
    simp only [S', List.map_pmap]
    exact List.pmap_eq_map _
  have hval : ∀ p, SLP.eval S p = H.subtype (SLP.eval S' p) := fun p => by
    conv_lhs => rw [← h1]
    exact SLP.eval_map H.subtype S' p
  have htop : Subgroup.closure {x | x ∈ S'} = ⊤ := by
    have hset : {x | x ∈ S'} = Subtype.val ⁻¹' {x | x ∈ S} := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := List.mem_pmap.1 hx
        exact ha
      · intro hx
        exact List.mem_pmap.2 ⟨x.1, hx, rfl⟩
    rw [hset]
    exact Subgroup.closure_closure_coe_preimage
  have hrange : φ.range = Subgroup.closure {π | π ∈ S.map f} := by
    rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure, ← setOf_mem_map, h2]
  have hlift : Subgroup.closure {x | x ∈ T.map (SLP.eval S')} = R.comap φ := by
    refine closure_lift_eq_of_injOn (φ := φ) (A := Set.univ)
      (fun a _ b _ hab => Subtype.ext (hinj a.2 b.2 hab)) S' (fun _ _ => trivial)
      (fun _ _ => trivial) T ?_
    rw [h2, Subgroup.map_comap_eq, hrange, hT]
  have hT' : T.map (SLP.eval S) = (T.map (SLP.eval S')).map H.subtype := by
    rw [List.map_map]
    congr 1
    funext p
    exact hval p
  rw [hT', setOf_mem_map, ← MonoidHom.map_closure, hlift, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hR, rfl⟩
    exact ⟨h.2, hR⟩
  · rintro ⟨hg, hR⟩
    exact ⟨⟨g, hg⟩, hR, rfl⟩

end Lifting

variable {d : ℕ}

/-! ### Residue vectors -/

/-- The residue vectors `M/3M = (ℤ/3)^d`, numbered by their base-3 digits: `v ↦ ∑ᵢ vᵢ 3^i`. -/
def res3Equiv (d : ℕ) : (Fin d → ZMod 3) ≃ Fin (3 ^ d) :=
  finFunctionFinEquiv

/-- The number of a residue vector is the value of its base-3 digits. -/
theorem res3Equiv_apply_val (v : Fin d → ZMod 3) :
    (res3Equiv d v : ℕ) = ∑ i, (v i).val * 3 ^ (i : ℕ) :=
  rfl

/-- The digits of a number. -/
theorem res3Equiv_symm_apply_val (k : Fin (3 ^ d)) (i : Fin d) :
    ((res3Equiv d).symm k i).val = k / 3 ^ (i : ℕ) % 3 :=
  rfl

/-! ### Elements of `GL_d(ℤ)` -/

/-- An integer with `a = ±1` satisfies `a * a = 1`. -/
theorem mul_self_eq_one_of_eq_one_or_eq_neg_one {a : ℤ} (h : a = 1 ∨ a = -1) : a * a = 1 :=
  Int.isUnit_mul_self (Int.isUnit_iff.2 h)

/-- An integer matrix with determinant `±1` as an element of `GL_d(ℤ)`; its inverse is
`det A • adj A`. -/
def glOfDet (A : Matrix (Fin d) (Fin d) ℤ) (h : A.det = 1 ∨ A.det = -1) : GL (Fin d) ℤ where
  val := A
  inv := A.det • A.adjugate
  val_inv := by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, mul_self_eq_one_of_eq_one_or_eq_neg_one h,
      one_smul]
  inv_val := by
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, mul_self_eq_one_of_eq_one_or_eq_neg_one h,
      one_smul]

/-- The matrix of `glOfDet A h` is `A`. -/
@[simp]
theorem glOfDet_val (A : Matrix (Fin d) (Fin d) ℤ) (h : A.det = 1 ∨ A.det = -1) :
    (glOfDet A h).1 = A :=
  rfl

/-- The inverse of `glOfDet A h` is `det A • adj A`. -/
theorem glOfDet_inv_val (A : Matrix (Fin d) (Fin d) ℤ) (h : A.det = 1 ∨ A.det = -1) :
    (glOfDet A h)⁻¹.1 = A.det • A.adjugate :=
  rfl

/-- The unimodularity test: `some (glOfDet A _)` if `det A = ±1`, and `none` otherwise. -/
def glOfDet? (A : Matrix (Fin d) (Fin d) ℤ) : Option (GL (Fin d) ℤ) :=
  if h : A.det = 1 ∨ A.det = -1 then some (glOfDet A h) else none

/-- A returned element has the given matrix. -/
theorem val_of_glOfDet?_eq_some {A : Matrix (Fin d) (Fin d) ℤ} {g : GL (Fin d) ℤ}
    (h : glOfDet? A = some g) : g.1 = A := by
  by_cases hA : A.det = 1 ∨ A.det = -1
  · rw [glOfDet?, dite_eq_left hA] at h
    rw [← Option.some.inj h]
    rfl
  · rw [glOfDet?, dite_eq_right hA] at h
    exact absurd h (Option.some_ne_none g).symm

/-- The test fails exactly for matrices that are not invertible over `ℤ`. -/
theorem glOfDet?_eq_none_iff {A : Matrix (Fin d) (Fin d) ℤ} :
    glOfDet? A = none ↔ ¬IsUnit A := by
  rw [isUnit_iff_isUnit_det, Int.isUnit_iff]
  by_cases hA : A.det = 1 ∨ A.det = -1
  · rw [glOfDet?, dite_eq_left hA]
    exact iff_of_false (Option.some_ne_none _) (not_not.2 hA)
  · rw [glOfDet?, dite_eq_right hA]
    exact iff_of_true rfl hA

/-- An integer matrix with a right inverse as an element of `GL_d(ℤ)`. -/
def glOfInv (A B : Matrix (Fin d) (Fin d) ℤ) (h : A * B = 1) : GL (Fin d) ℤ :=
  Units.mkOfMulEqOne A B h

/-- The matrix of `glOfInv A B h` is `A`. -/
@[simp]
theorem glOfInv_val (A B : Matrix (Fin d) (Fin d) ℤ) (h : A * B = 1) : (glOfInv A B h).1 = A :=
  rfl

/-- The inverse of `glOfInv A B h` is `B`. -/
theorem glOfInv_inv_val (A B : Matrix (Fin d) (Fin d) ℤ) (h : A * B = 1) :
    (glOfInv A B h)⁻¹.1 = B :=
  rfl

/-- `g` preserves the rational form `Q`: `gᵀ Q g = Q`. -/
def IsQIsometry (Q : Matrix (Fin d) (Fin d) ℚ) (g : GL (Fin d) ℤ) : Prop :=
  (ratMat g.1)ᵀ * Q * ratMat g.1 = Q

/-- Being a `Q`-isometry is decidable (an equality of rational matrices). -/
instance (Q : Matrix (Fin d) (Fin d) ℚ) (g : GL (Fin d) ℤ) : Decidable (IsQIsometry Q g) :=
  inferInstanceAs (Decidable ((ratMat g.1)ᵀ * Q * ratMat g.1 = Q))

/-- The `Q`-isometries are the automorphism group `aut Q` of Eq. (1). -/
theorem isQIsometry_iff_mem_aut {Q : Matrix (Fin d) (Fin d) ℚ} {g : GL (Fin d) ℤ} :
    IsQIsometry Q g ↔ g ∈ aut Q :=
  Iff.rfl

/-- The set of `Q`-isometries is `aut Q`. -/
theorem setOf_isQIsometry (Q : Matrix (Fin d) (Fin d) ℚ) :
    {g | IsQIsometry Q g} = (aut Q : Set (GL (Fin d) ℤ)) :=
  Set.ext fun _ => Iff.rfl

/-- The subgroup generated by `Q`-isometries consists of `Q`-isometries. -/
theorem closure_le_aut {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) : Subgroup.closure {x | x ∈ S} ≤ aut Q :=
  (Subgroup.closure_le _).2 fun s hs => hS s hs

/-- The value of a program on `Q`-isometries is a `Q`-isometry. -/
theorem isQIsometry_eval {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) (p : SLP) : IsQIsometry Q (SLP.eval S p) :=
  closure_le_aut hS (SLP.eval_mem_closure S p)

/-- For a positive definite `Q`, the group `aut Q` is finite. -/
theorem finite_aut {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) : Finite (aut Q) :=
  finite_of_forall_transpose_mul_mul_eq hQ (aut Q) fun _ hg => hg

/-! ### The action on `M/3M` -/

/-- Reduction modulo 3 of an integer matrix. -/
def mod3Mat (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) (ZMod 3) :=
  A.map (Int.castRingHom (ZMod 3))

/-- Reduction modulo 3 is multiplicative. -/
theorem mod3Mat_mul (A B : Matrix (Fin d) (Fin d) ℤ) :
    mod3Mat (A * B) = mod3Mat A * mod3Mat B :=
  Matrix.map_mul

/-- Reduction modulo 3 preserves the identity. -/
theorem mod3Mat_one : mod3Mat (1 : Matrix (Fin d) (Fin d) ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The reductions of `g` and `g⁻¹` are inverse matrices. -/
theorem mod3Mat_mul_mod3Mat_inv (g : GL (Fin d) ℤ) : mod3Mat g.1 * mod3Mat g⁻¹.1 = 1 := by
  rw [← mod3Mat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mod3Mat_one]

/-- The reductions of `g⁻¹` and `g` are inverse matrices. -/
theorem mod3Mat_inv_mul_mod3Mat (g : GL (Fin d) ℤ) : mod3Mat g⁻¹.1 * mod3Mat g.1 = 1 := by
  rw [← mod3Mat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, mod3Mat_one]

/-- The permutation action of `GL_d(ℤ)` on the residue vectors `(ℤ/3)^d`, computed from the
reductions of `g` and of `g⁻¹`. -/
def vecPerm3 : GL (Fin d) ℤ →* Equiv.Perm (Fin d → ZMod 3) where
  toFun g :=
    { toFun := fun v => mod3Mat g.1 *ᵥ v
      invFun := fun v => mod3Mat g⁻¹.1 *ᵥ v
      left_inv := fun v => by
        simp only [mulVec_mulVec, mod3Mat_inv_mul_mod3Mat, one_mulVec]
      right_inv := fun v => by
        simp only [mulVec_mulVec, mod3Mat_mul_mod3Mat_inv, one_mulVec] }
  map_one' := Equiv.ext fun v => by
    show mod3Mat (1 : GL (Fin d) ℤ).1 *ᵥ v = v
    rw [Units.val_one, mod3Mat_one, one_mulVec]
  map_mul' g h := Equiv.ext fun v => by
    show mod3Mat (g * h).1 *ᵥ v = mod3Mat g.1 *ᵥ (mod3Mat h.1 *ᵥ v)
    rw [Units.val_mul, mod3Mat_mul, mulVec_mulVec]

/-- **The action on `M/3M`** (Section 4): `g ∈ GL_d(ℤ)` permutes the `3^d` residue vectors,
numbered by `res3Equiv`. -/
def permOf3 : GL (Fin d) ℤ →* Equiv.Perm (Fin (3 ^ d)) :=
  (res3Equiv d).permCongrHom.toMonoidHom.comp vecPerm3

/-- `permOf3 g` sends the number of a residue vector `v` to the number of `ḡ v`. -/
theorem permOf3_apply (g : GL (Fin d) ℤ) (k : Fin (3 ^ d)) :
    permOf3 g k = res3Equiv d (mod3Mat g.1 *ᵥ (res3Equiv d).symm k) :=
  rfl

/-- `permOf3 g` on the number of a residue vector `v` is the number of `ḡ v`. -/
theorem permOf3_apply_res3Equiv (g : GL (Fin d) ℤ) (v : Fin d → ZMod 3) :
    permOf3 g (res3Equiv d v) = res3Equiv d (mod3Mat g.1 *ᵥ v) := by
  rw [permOf3_apply, Equiv.symm_apply_apply]

/-- `permOf3` is multiplicative (it is a monoid homomorphism). -/
theorem permOf3_mul (g h : GL (Fin d) ℤ) : permOf3 (g * h) = permOf3 g * permOf3 h :=
  map_mul permOf3 g h

/-- Two matrices induce the same permutation of `M/3M` exactly when they are congruent
modulo 3. -/
theorem permOf3_eq_permOf3_iff {g h : GL (Fin d) ℤ} :
    permOf3 g = permOf3 h ↔ mod3Mat g.1 = mod3Mat h.1 := by
  constructor
  · intro hgh
    ext i j
    have hcol := congrArg (fun σ : Equiv.Perm (Fin (3 ^ d)) =>
      (res3Equiv d).symm (σ (res3Equiv d (Pi.single j 1)))) hgh
    simp only [permOf3_apply_res3Equiv, Equiv.symm_apply_apply, mulVec_single_one] at hcol
    exact congrFun hcol i
  · intro hgh
    ext k
    rw [permOf3_apply, permOf3_apply, hgh]

/-- The kernel of `permOf3` is the congruence subgroup of level 3. -/
theorem permOf3_eq_one_iff {g : GL (Fin d) ℤ} : permOf3 g = 1 ↔ mod3Mat g.1 = 1 := by
  rw [← map_one (permOf3 (d := d)), permOf3_eq_permOf3_iff, Units.val_one, mod3Mat_one]

/-- **Lemma 8**: `permOf3` is injective on every finite subgroup of `GL_d(ℤ)`. -/
theorem permOf3_injOn_of_finite (H : Subgroup (GL (Fin d) ℤ)) [Finite H] :
    Set.InjOn permOf3 (H : Set (GL (Fin d) ℤ)) := by
  intro a ha b hb hab
  have key : (⟨a, ha⟩ : H) = ⟨b, hb⟩ :=
    injective_map_zmod_three H (permOf3_eq_permOf3_iff.1 hab)
  exact congrArg Subtype.val key

/-- **Lemma 8**: `permOf3` is injective on the integral isometries of a positive definite rational
form `Q`. -/
theorem permOf3_injOn {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) :
    Set.InjOn permOf3 {g : GL (Fin d) ℤ | IsQIsometry Q g} := by
  have := finite_aut hQ
  rw [setOf_isQIsometry]
  exact permOf3_injOn_of_finite (aut Q)

/-! ### Membership of matrices -/

/-- **Constructive membership for matrix groups** (Section 4): a program over the generators `S`
for `g`, computed by the permutation membership oracle on the residue vectors `M/3M`. -/
def matMem (O : MembershipOracle) (S : List (GL (Fin d) ℤ)) (g : GL (Fin d) ℤ) : Option SLP :=
  O.run (S.map permOf3) (permOf3 g)

/-- **Converting programs back**: `permOf3` maps the value of a program on the matrix generators
to its value on their permutation images. -/
theorem permOf3_eval (S : List (GL (Fin d) ℤ)) (p : SLP) :
    permOf3 (SLP.eval S p) = SLP.eval (S.map permOf3) p :=
  (SLP.eval_map permOf3 S p).symm

/-- **Converting programs back**: a program over `S.map permOf3` with value `π` evaluates on the
matrix generators `S` to a matrix with permutation image `π`. -/
theorem permOf3_eval_eq {S : List (GL (Fin d) ℤ)} {p : SLP} {π : Equiv.Perm (Fin (3 ^ d))}
    (h : SLP.eval (S.map permOf3) p = π) : permOf3 (SLP.eval S p) = π :=
  (permOf3_eval S p).trans h

/-- **Evaluate in the matrix generators** (Section 4, [KL90, Secs. 3–4, 9]). For a positive
definite `Q` and `Q`-isometries `S` and `g`: a program over the permutation images of `S` whose
value is the permutation image of `g` evaluates to `g` on `S`. -/
theorem eval_eq_of_eval_map_eq {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) {g : GL (Fin d) ℤ}
    (hg : IsQIsometry Q g) {p : SLP} (hp : SLP.eval (S.map permOf3) p = permOf3 g) :
    SLP.eval S p = g :=
  permOf3_injOn hQ (isQIsometry_eval hS p) hg (permOf3_eval_eq hp)

/-- **Evaluate in the matrix generators**, uniqueness form: the value on `S` of a program over the
permutation images is the only `Q`-isometry with the same permutation image. -/
theorem eq_eval_of_permOf3_eq {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) (p : SLP) {g : GL (Fin d) ℤ}
    (hg : IsQIsometry Q g) (hgp : permOf3 g = SLP.eval (S.map permOf3) p) :
    g = SLP.eval S p :=
  (eval_eq_of_eval_map_eq hQ hS hg hgp.symm).symm

/-- A returned program evaluates to `g` on the matrix generators. -/
theorem eval_of_matMem_eq_some (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) {p : SLP} (h : matMem O S g = some p) :
    SLP.eval S p = g :=
  eval_eq_of_eval_map_eq hQ hS hg (O.eval_run _ _ p h)

/-- For `Q`-isometries, membership of the permutation image in the permutation group generated by
the images is membership in the matrix group. -/
theorem permOf3_mem_closure_iff {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) {g : GL (Fin d) ℤ}
    (hg : IsQIsometry Q g) :
    permOf3 g ∈ Subgroup.closure {π | π ∈ S.map permOf3} ↔
      g ∈ Subgroup.closure {x | x ∈ S} := by
  rw [setOf_mem_map, ← MonoidHom.map_closure, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, hxg⟩
    rwa [← permOf3_injOn hQ (closure_le_aut hS hx) hg hxg]
  · intro hmem
    exact ⟨g, hmem, rfl⟩

/-- `matMem` returns `none` exactly for non-members. -/
theorem matMem_eq_none_iff (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) :
    matMem O S g = none ↔ g ∉ Subgroup.closure {x | x ∈ S} := by
  rw [matMem, O.run_eq_none, permOf3_mem_closure_iff hQ hS hg]

/-- `matMem` returns a program exactly for members. -/
theorem isSome_matMem_iff (O : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ}
    (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g) :
    (matMem O S g).isSome ↔ g ∈ Subgroup.closure {x | x ∈ S} := by
  rw [← not_iff_not, Option.not_isSome_iff_eq_none, matMem_eq_none_iff O hQ hS hg]

/-- **Subgroups are represented by their preimages.** Let `S` be `Q`-isometries and `K` a group of
`Q`-isometries. If programs `T` over the permutation images of `S` have values generating the
permutation image of `K`, then their values on the matrix generators generate `K`. -/
theorem closure_lift_eq {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) {K : Subgroup (GL (Fin d) ℤ)}
    (hK : K ≤ aut Q) (T : List SLP)
    (hT : Subgroup.closure {π | π ∈ T.map (SLP.eval (S.map permOf3))} = K.map permOf3) :
    Subgroup.closure {x | x ∈ T.map (SLP.eval S)} = K :=
  closure_lift_eq_of_injOn (permOf3_injOn hQ) S (fun _ hx => closure_le_aut hS hx)
    (fun _ hx => hK hx) T hT

/-! ### Auxiliary actions -/

section Combine

variable {m n : ℕ}

/-- The permutations of `Fin (m + n)` acting blockwise, as a homomorphism. -/
def sumPermHom (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom (Fin m) (Fin n))

/-- The permutation of `Fin (m + n)` acting by `σ` on the first `m` points and by `τ` on the last
`n` points. -/
def sumPerm (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m + n)) :=
  sumPermHom m n (σ, τ)

/-- `sumPerm σ τ` through the decomposition `Fin (m + n) ≃ Fin m ⊕ Fin n`. -/
theorem sumPerm_apply (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (x : Fin (m + n)) :
    sumPerm σ τ x = finSumFinEquiv (Sum.map σ τ (finSumFinEquiv.symm x)) :=
  rfl

/-- `sumPerm σ τ` acts by `σ` on the first block. -/
theorem sumPerm_castAdd (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (a : Fin m) :
    sumPerm σ τ (Fin.castAdd n a) = Fin.castAdd n (σ a) := by
  rw [sumPerm_apply, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_apply_left]

/-- `sumPerm σ τ` acts by `τ` on the second block. -/
theorem sumPerm_natAdd (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (b : Fin n) :
    sumPerm σ τ (Fin.natAdd m b) = Fin.natAdd m (τ b) := by
  rw [sumPerm_apply, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, finSumFinEquiv_apply_right]

/-- `sumPerm 1 1 = 1`. -/
theorem sumPerm_one : sumPerm (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n)) = 1 :=
  map_one (sumPermHom m n)

/-- `sumPerm` is multiplicative. -/
theorem sumPerm_mul (σ σ' : Equiv.Perm (Fin m)) (τ τ' : Equiv.Perm (Fin n)) :
    sumPerm (σ * σ') (τ * τ') = sumPerm σ τ * sumPerm σ' τ' :=
  map_mul (sumPermHom m n) (σ, τ) (σ', τ')

/-- Equal blockwise permutations have equal blocks. -/
theorem sumPerm_inj {σ σ' : Equiv.Perm (Fin m)} {τ τ' : Equiv.Perm (Fin n)} :
    sumPerm σ τ = sumPerm σ' τ' ↔ σ = σ' ∧ τ = τ' := by
  constructor
  · intro h
    refine ⟨Equiv.ext fun a => ?_, Equiv.ext fun b => ?_⟩
    · have := congrArg (fun π : Equiv.Perm (Fin (m + n)) => π (Fin.castAdd n a)) h
      simpa only [sumPerm_castAdd, Fin.castAdd_inj] using this
    · have := congrArg (fun π : Equiv.Perm (Fin (m + n)) => π (Fin.natAdd m b)) h
      simpa only [sumPerm_natAdd, Fin.natAdd_inj] using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The second block `{m, …, m + n - 1}` of `Fin (m + n)`. -/
def secondBlock (m n : ℕ) : Set (Fin (m + n)) :=
  Set.range (Fin.natAdd m)

/-- A blockwise permutation fixes the second block pointwise exactly when its second block is
trivial. -/
theorem sumPerm_mem_fixingSubgroup_iff (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    sumPerm σ τ ∈ fixingSubgroup (Equiv.Perm (Fin (m + n))) (secondBlock m n) ↔ τ = 1 := by
  rw [mem_fixingSubgroup_iff]
  constructor
  · intro h
    ext b
    have := h (Fin.natAdd m b) ⟨b, rfl⟩
    rw [Equiv.Perm.smul_def, sumPerm_natAdd, Fin.natAdd_inj] at this
    rw [this, Equiv.Perm.one_apply]
  · rintro rfl y ⟨b, rfl⟩
    rw [Equiv.Perm.smul_def, sumPerm_natAdd, Equiv.Perm.one_apply]

variable {G : Type*} [Group G]

/-- Two permutation actions of a group combined into one action on the disjoint union
`Fin (m + n) = Fin m ⊔ Fin n`. -/
def sumAction (φ : G →* Equiv.Perm (Fin m)) (ψ : G →* Equiv.Perm (Fin n)) :
    G →* Equiv.Perm (Fin (m + n)) :=
  (sumPermHom m n).comp (φ.prod ψ)

/-- The combined action of `g` acts blockwise by `φ g` and `ψ g`. -/
theorem sumAction_apply (φ : G →* Equiv.Perm (Fin m)) (ψ : G →* Equiv.Perm (Fin n)) (g : G) :
    sumAction φ ψ g = sumPerm (φ g) (ψ g) :=
  rfl

/-- The combined action is faithful on every set on which the first action is. -/
theorem sumAction_injOn {φ : G →* Equiv.Perm (Fin m)} {A : Set G} (hφ : Set.InjOn φ A)
    (ψ : G →* Equiv.Perm (Fin n)) : Set.InjOn (sumAction φ ψ) A := fun _ ha _ hb hab =>
  hφ ha hb (sumPerm_inj.1 hab).1

/-- The kernel of the second action is the preimage of the pointwise stabilizer of the second
block. -/
theorem ker_eq_comap_sumAction (φ : G →* Equiv.Perm (Fin m)) (ψ : G →* Equiv.Perm (Fin n)) :
    ψ.ker =
      (fixingSubgroup (Equiv.Perm (Fin (m + n))) (secondBlock m n)).comap (sumAction φ ψ) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_comap, sumAction_apply, sumPerm_mem_fixingSubgroup_iff]

/-- The image of the kernel of the second action on a subgroup `H` is the pointwise stabilizer
of the second block in the image of `H`. -/
theorem map_inf_ker_sumAction (φ : G →* Equiv.Perm (Fin m)) (ψ : G →* Equiv.Perm (Fin n))
    (H : Subgroup G) :
    (H ⊓ ψ.ker).map (sumAction φ ψ) =
      H.map (sumAction φ ψ) ⊓ fixingSubgroup (Equiv.Perm (Fin (m + n))) (secondBlock m n) := by
  rw [ker_eq_comap_sumAction φ ψ, map_inf_comap_eq]

/-- If the first action is faithful on `H`, the combined action maps the kernel of the second
action on `H` bijectively onto the pointwise stabilizer of the second block in the image of
`H`. -/
theorem bijOn_inf_ker_sumAction {φ : G →* Equiv.Perm (Fin m)} (ψ : G →* Equiv.Perm (Fin n))
    {H : Subgroup G} (hφ : Set.InjOn φ H) :
    Set.BijOn (sumAction φ ψ) (H ⊓ ψ.ker : Subgroup G)
      (H.map (sumAction φ ψ) ⊓ fixingSubgroup (Equiv.Perm (Fin (m + n))) (secondBlock m n) :
        Subgroup (Equiv.Perm (Fin (m + n)))) := by
  rw [← map_inf_ker_sumAction]
  refine ⟨fun x hx => Subgroup.mem_map_of_mem _ hx,
    (sumAction_injOn hφ ψ).mono fun x hx => (Subgroup.mem_inf.1 hx).1, fun π hπ => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hπ
  exact ⟨x, hx, rfl⟩

end Combine

section Auxiliary

variable {K : ℕ}

/-- **Combined action** (Section 4): `GL_d(ℤ)` acts on `Fin (3^d + K) = (M/3M) ⊔ Fin K` by
`permOf3` on the first block and by the auxiliary action `α` on the second. -/
def combinedPerm (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) :
    GL (Fin d) ℤ →* Equiv.Perm (Fin (3 ^ d + K)) :=
  sumAction permOf3 α

/-- On the first block the combined action is `permOf3`. -/
theorem combinedPerm_apply_castAdd (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) (g : GL (Fin d) ℤ)
    (a : Fin (3 ^ d)) : combinedPerm α g (Fin.castAdd K a) = Fin.castAdd K (permOf3 g a) :=
  sumPerm_castAdd _ _ a

/-- On the second block the combined action is the auxiliary action. -/
theorem combinedPerm_apply_natAdd (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) (g : GL (Fin d) ℤ)
    (b : Fin K) : combinedPerm α g (Fin.natAdd (3 ^ d) b) = Fin.natAdd (3 ^ d) (α g b) :=
  sumPerm_natAdd _ _ b

/-- **The combined action is faithful** on the `Q`-isometries of a positive definite `Q`
(Lemma 8). -/
theorem combinedPerm_injOn {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) :
    Set.InjOn (combinedPerm α) {g : GL (Fin d) ℤ | IsQIsometry Q g} :=
  sumAction_injOn (permOf3_injOn hQ) α

/-- **The combined action is faithful** on every finite subgroup (Lemma 8). -/
theorem combinedPerm_injOn_of_finite (H : Subgroup (GL (Fin d) ℤ)) [Finite H]
    (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) :
    Set.InjOn (combinedPerm α) (H : Set (GL (Fin d) ℤ)) :=
  sumAction_injOn (permOf3_injOn_of_finite H) α

/-- An element fixes the second block pointwise exactly when it lies in the kernel of the
auxiliary action. -/
theorem combinedPerm_mem_fixingSubgroup_iff (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K))
    (g : GL (Fin d) ℤ) :
    combinedPerm α g ∈ fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K) ↔
      α g = 1 :=
  sumPerm_mem_fixingSubgroup_iff _ _

/-- **The kernel of the auxiliary action** is the preimage of the pointwise stabilizer of the
second block. -/
theorem ker_eq_comap_combinedPerm (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) :
    α.ker = (fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K)).comap
      (combinedPerm α) :=
  ker_eq_comap_sumAction permOf3 α

/-- **The kernel of the auxiliary action on a subgroup `H`** maps onto the pointwise stabilizer of
the second block in the image of `H`. -/
theorem map_inf_ker_combinedPerm (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K))
    (H : Subgroup (GL (Fin d) ℤ)) :
    (H ⊓ α.ker).map (combinedPerm α) = H.map (combinedPerm α) ⊓
      fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K) :=
  map_inf_ker_sumAction permOf3 α H

/-- **Kernel equals pointwise stabilizer** (Section 4): on a group `H` of `Q`-isometries of a
positive definite `Q` (a finite group), the combined action maps the kernel of `α` on `H`
bijectively onto the pointwise stabilizer of the second block in the combined image of `H`. -/
theorem bijOn_inf_ker_combinedPerm {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) {H : Subgroup (GL (Fin d) ℤ)} (hH : H ≤ aut Q) :
    Set.BijOn (combinedPerm α) (H ⊓ α.ker : Subgroup (GL (Fin d) ℤ))
      (H.map (combinedPerm α) ⊓
          fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K) :
        Subgroup (Equiv.Perm (Fin (3 ^ d + K)))) :=
  bijOn_inf_ker_sumAction α ((permOf3_injOn hQ).mono fun _ hx => hH hx)

/-- **Computing the kernel of an auxiliary action** (Section 4). Let `S` be `Q`-isometries for a
positive definite `Q`. If programs `T` over the combined permutations of `S` have values
generating the pointwise stabilizer of the second block in the permutation group they generate,
then the values of `T` on the matrix generators generate the kernel of `α` on `⟨S⟩`. -/
theorem closure_lift_eq_inf_ker {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) (T : List SLP)
    (hT : Subgroup.closure {π | π ∈ T.map (SLP.eval (S.map (combinedPerm α)))} =
      Subgroup.closure {π | π ∈ S.map (combinedPerm α)} ⊓
        fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K)) :
    Subgroup.closure {x | x ∈ T.map (SLP.eval S)} = Subgroup.closure {x | x ∈ S} ⊓ α.ker := by
  rw [closure_lift_eq_inf_comap_of_injOn S
    ((combinedPerm_injOn hQ α).mono fun _ hx => closure_le_aut hS hx) _ T hT,
    ← ker_eq_comap_combinedPerm]

/-! #### Auxiliary actions that are homomorphisms only on a subgroup -/

/-- A function that is multiplicative on a subgroup `H`, as a homomorphism on `H`. -/
def homOfMulOn {P : Type*} [Group P] (H : Subgroup (GL (Fin d) ℤ)) (α : GL (Fin d) ℤ → P)
    (hα : ∀ g ∈ H, ∀ h ∈ H, α (g * h) = α g * α h) : H →* P :=
  MonoidHom.mk' (fun h => α h.1) fun a b => hα a.1 a.2 b.1 b.2

/-- `homOfMulOn H α hα` evaluates `α`. -/
theorem homOfMulOn_apply {P : Type*} [Group P] (H : Subgroup (GL (Fin d) ℤ))
    (α : GL (Fin d) ℤ → P) (hα : ∀ g ∈ H, ∀ h ∈ H, α (g * h) = α g * α h) (h : H) :
    homOfMulOn H α hα h = α h.1 :=
  rfl

/-- The combined permutation of `Fin (3^d + K)` for an auxiliary action given by a function. -/
def combinedPermFun (α : GL (Fin d) ℤ → Equiv.Perm (Fin K)) (g : GL (Fin d) ℤ) :
    Equiv.Perm (Fin (3 ^ d + K)) :=
  sumPerm (permOf3 g) (α g)

/-- For a homomorphism `α`, `combinedPerm` computes `combinedPermFun`. -/
theorem combinedPerm_apply (α : GL (Fin d) ℤ →* Equiv.Perm (Fin K)) (g : GL (Fin d) ℤ) :
    combinedPerm α g = combinedPermFun α g :=
  rfl

/-- **Combined action of a subgroup** `H` with an auxiliary action `α : H →* Sym(K)`, as a
homomorphism on `H`. -/
def combinedPermOn (H : Subgroup (GL (Fin d) ℤ)) (α : H →* Equiv.Perm (Fin K)) :
    H →* Equiv.Perm (Fin (3 ^ d + K)) :=
  sumAction (permOf3.comp H.subtype) α

/-- For an auxiliary function that is multiplicative on `H`, `combinedPermOn` computes
`combinedPermFun`. -/
theorem combinedPermOn_homOfMulOn_apply (H : Subgroup (GL (Fin d) ℤ))
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin K)) (hα : ∀ g ∈ H, ∀ h ∈ H, α (g * h) = α g * α h)
    (h : H) : combinedPermOn H (homOfMulOn H α hα) h = combinedPermFun α h.1 :=
  rfl

/-- The combined function is multiplicative on `H` when `α` is. -/
theorem combinedPermFun_mul {H : Subgroup (GL (Fin d) ℤ)} {α : GL (Fin d) ℤ → Equiv.Perm (Fin K)}
    (hα : ∀ g ∈ H, ∀ h ∈ H, α (g * h) = α g * α h) {g h : GL (Fin d) ℤ} (hg : g ∈ H)
    (hh : h ∈ H) : combinedPermFun α (g * h) = combinedPermFun α g * combinedPermFun α h := by
  simp only [combinedPermFun]
  rw [map_mul, hα g hg h hh, sumPerm_mul]

/-- Evaluating programs commutes with the combined function on generators in `H`. -/
theorem eval_map_combinedPermFun {H : Subgroup (GL (Fin d) ℤ)}
    {α : GL (Fin d) ℤ → Equiv.Perm (Fin K)} (hα : ∀ g ∈ H, ∀ h ∈ H, α (g * h) = α g * α h)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, s ∈ H) (p : SLP) :
    SLP.eval (S.map (combinedPermFun α)) p = combinedPermFun α (SLP.eval S p) :=
  SLP.eval_map_of_map_mul H (combinedPermFun α) (fun _ hg _ hh => combinedPermFun_mul hα hg hh)
    S hS p

/-- **The combined action is faithful** on `Q`-isometries, for any auxiliary function. -/
theorem combinedPermFun_injOn {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin K)) :
    Set.InjOn (combinedPermFun α) {g : GL (Fin d) ℤ | IsQIsometry Q g} := fun _ ha _ hb hab =>
  permOf3_injOn hQ ha hb (sumPerm_inj.1 hab).1

/-- An element fixes the second block pointwise exactly when the auxiliary function is trivial
on it. -/
theorem combinedPermFun_mem_fixingSubgroup_iff (α : GL (Fin d) ℤ → Equiv.Perm (Fin K))
    (g : GL (Fin d) ℤ) :
    combinedPermFun α g ∈ fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K) ↔
      α g = 1 :=
  sumPerm_mem_fixingSubgroup_iff _ _

/-- **The combined action of a finite subgroup is faithful.** -/
theorem combinedPermOn_injective (H : Subgroup (GL (Fin d) ℤ)) [Finite H]
    (α : H →* Equiv.Perm (Fin K)) : Function.Injective (combinedPermOn H α) := by
  intro a b hab
  exact Subtype.ext (permOf3_injOn_of_finite H a.2 b.2 (sumPerm_inj.1 hab).1)

/-- **The combined action of a group of `Q`-isometries is faithful.** -/
theorem combinedPermOn_injective_of_le_aut {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {H : Subgroup (GL (Fin d) ℤ)} (hH : H ≤ aut Q) (α : H →* Equiv.Perm (Fin K)) :
    Function.Injective (combinedPermOn H α) := by
  intro a b hab
  exact Subtype.ext (permOf3_injOn hQ (hH a.2) (hH b.2) (sumPerm_inj.1 hab).1)

/-- **The kernel of an auxiliary action of a subgroup** is the preimage of the pointwise stabilizer
of the second block. -/
theorem ker_eq_comap_combinedPermOn (H : Subgroup (GL (Fin d) ℤ)) (α : H →* Equiv.Perm (Fin K)) :
    α.ker = (fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K)).comap
      (combinedPermOn H α) :=
  ker_eq_comap_sumAction _ α

/-- The image of the kernel of an auxiliary action of `H` is the pointwise stabilizer of the
second block in the combined image of `H`. -/
theorem map_ker_combinedPermOn (H : Subgroup (GL (Fin d) ℤ)) (α : H →* Equiv.Perm (Fin K)) :
    α.ker.map (combinedPermOn H α) = (combinedPermOn H α).range ⊓
      fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K) := by
  have h := map_inf_ker_sumAction (permOf3.comp H.subtype) α ⊤
  rwa [top_inf_eq, ← MonoidHom.range_eq_map] at h

/-- **Kernel equals pointwise stabilizer, for a finite subgroup** `H` (Section 4): the combined
action maps the kernel of `α` bijectively onto the pointwise stabilizer of the second block in the
combined image of `H`. -/
theorem bijOn_ker_combinedPermOn (H : Subgroup (GL (Fin d) ℤ)) [Finite H]
    (α : H →* Equiv.Perm (Fin K)) :
    Set.BijOn (combinedPermOn H α) α.ker
      ((combinedPermOn H α).range ⊓
          fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K) :
        Subgroup (Equiv.Perm (Fin (3 ^ d + K)))) := by
  rw [← map_ker_combinedPermOn]
  refine ⟨fun x hx => Subgroup.mem_map_of_mem _ hx,
    fun a _ b _ hab => combinedPermOn_injective H α hab, fun π hπ => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hπ
  exact ⟨x, hx, rfl⟩

/-- **Computing the kernel of an auxiliary action given by a function** that is a homomorphism on
`⟨S⟩` (Section 4). Let `S` be `Q`-isometries for a positive definite `Q`. If programs `T` over
the combined permutations of `S` have values generating the pointwise stabilizer of the second
block in the permutation group they generate, then the values of `T` on the matrix generators
generate the kernel `{g ∈ ⟨S⟩ | α g = 1}`. -/
theorem mem_closure_lift_iff_ker_fun {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    (α : GL (Fin d) ℤ → Equiv.Perm (Fin K))
    (hα : ∀ g ∈ Subgroup.closure {x | x ∈ S}, ∀ h ∈ Subgroup.closure {x | x ∈ S},
      α (g * h) = α g * α h)
    (T : List SLP)
    (hT : Subgroup.closure {π | π ∈ T.map (SLP.eval (S.map (combinedPermFun α)))} =
      Subgroup.closure {π | π ∈ S.map (combinedPermFun α)} ⊓
        fixingSubgroup (Equiv.Perm (Fin (3 ^ d + K))) (secondBlock (3 ^ d) K))
    (g : GL (Fin d) ℤ) :
    g ∈ Subgroup.closure {x | x ∈ T.map (SLP.eval S)} ↔
      g ∈ Subgroup.closure {x | x ∈ S} ∧ α g = 1 := by
  rw [mem_closure_lift_iff_of_map_mul (combinedPermFun α) S
    (fun _ hx _ hy => combinedPermFun_mul hα hx hy)
    ((combinedPermFun_injOn hQ α).mono fun _ hx => closure_le_aut hS hx) _ T hT g,
    combinedPermFun_mem_fixingSubgroup_iff]

end Auxiliary

/-! ### Entry bounds (Eq. (20)) -/

section EntryBound

variable {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)}

/-- **Eq. (20)** for the group generated by `Q`-isometries: `g_ij² ≤ (Q⁻¹)_ii Q_jj`. -/
theorem sq_entry_le_of_mem_closure (hQ : Q.PosDef) (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : g ∈ Subgroup.closure {x | x ∈ S}) (i j : Fin d) :
    ((g.1 i j : ℚ)) ^ 2 ≤ Q⁻¹ i i * Q j j :=
  sq_entry_le hQ (closure_le_aut hS hg) i j

/-- **Eq. (20)** for the group generated by `Q`-isometries, in the integral form of
`abs_entry_le_ceil`: `|g_ij| ≤ ⌈(Q⁻¹)_ii Q_jj⌉`. -/
theorem abs_entry_le_ceil_of_mem_closure (hQ : Q.PosDef) (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : g ∈ Subgroup.closure {x | x ∈ S}) (i j : Fin d) :
    |g.1 i j| ≤ ⌈Q⁻¹ i i * Q j j⌉ :=
  abs_entry_le_ceil hQ (closure_le_aut hS hg) i j

/-- **Eq. (20)** with the square root: `|g_ij| ≤ √((Q⁻¹)_ii Q_jj)`. -/
theorem abs_entry_le_sqrt_of_mem_closure (hQ : Q.PosDef) (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : g ∈ Subgroup.closure {x | x ∈ S}) (i j : Fin d) :
    |(g.1 i j : ℝ)| ≤ Real.sqrt ((Q⁻¹ i i * Q j j : ℚ) : ℝ) := by
  apply Real.abs_le_sqrt
  exact_mod_cast sq_entry_le_of_mem_closure hQ hS hg i j

/-- **Eq. (20)** with the square root, integral form: `|g_ij| ≤ ⌈√((Q⁻¹)_ii Q_jj)⌉`. -/
theorem abs_entry_le_ceil_sqrt_of_mem_closure (hQ : Q.PosDef) (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : g ∈ Subgroup.closure {x | x ∈ S}) (i j : Fin d) :
    |g.1 i j| ≤ ⌈Real.sqrt ((Q⁻¹ i i * Q j j : ℚ) : ℝ)⌉ := by
  have h := abs_entry_le_sqrt_of_mem_closure hQ hS hg i j
  have h' : ((|g.1 i j| : ℤ) : ℝ) ≤ Real.sqrt ((Q⁻¹ i i * Q j j : ℚ) : ℝ) := by
    rwa [Int.cast_abs]
  exact Int.cast_le.mp (h'.trans (Int.le_ceil _))

/-- **Eq. (20)**, computable form: `|g_ij| ≤ ⌊√⌊(Q⁻¹)_ii Q_jj⌋⌋`, with the integer square
root. -/
theorem natAbs_entry_le_sqrt_of_mem_closure (hQ : Q.PosDef) (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : g ∈ Subgroup.closure {x | x ∈ S}) (i j : Fin d) :
    (g.1 i j).natAbs ≤ Nat.sqrt ⌊Q⁻¹ i i * Q j j⌋.toNat := by
  rw [Nat.le_sqrt]
  have h1 : (((g.1 i j).natAbs * (g.1 i j).natAbs : ℕ) : ℤ) ≤ ⌊Q⁻¹ i i * Q j j⌋ := by
    rw [Int.natAbs_mul_self, Int.le_floor, Int.cast_mul, ← sq]
    exact sq_entry_le_of_mem_closure hQ hS hg i j
  have h2 : (0 : ℤ) ≤ ⌊Q⁻¹ i i * Q j j⌋ := le_trans (Int.natCast_nonneg _) h1
  exact (Int.le_toNat h2).2 h1

/-- **Eq. (20) for programs**: the value of every program on `Q`-isometries has bounded
entries. -/
theorem abs_entry_eval_le_ceil (hQ : Q.PosDef) (hS : ∀ s ∈ S, IsQIsometry Q s) (p : SLP)
    (i j : Fin d) : |(SLP.eval S p).1 i j| ≤ ⌈Q⁻¹ i i * Q j j⌉ :=
  abs_entry_le_ceil_of_mem_closure hQ hS (SLP.eval_mem_closure S p) i j

/-- **Eq. (20) for intermediate values**: every intermediate value of a program on
`Q`-isometries, and its inverse, has bounded entries. -/
theorem abs_entry_le_ceil_of_mem_values (hQ : Q.PosDef) (hS : ∀ s ∈ S, IsQIsometry Q s)
    (p : SLP) {x : GL (Fin d) ℤ} (hx : x ∈ SLP.values S p) (i j : Fin d) :
    |x.1 i j| ≤ ⌈Q⁻¹ i i * Q j j⌉ ∧ |x⁻¹.1 i j| ≤ ⌈Q⁻¹ i i * Q j j⌉ := by
  have hmem : x ∈ Subgroup.closure {x | x ∈ S} :=
    SLP.values_mem _ S (fun _ hs => Subgroup.subset_closure hs) p x hx
  exact ⟨abs_entry_le_ceil_of_mem_closure hQ hS hmem i j,
    abs_entry_le_ceil_of_mem_closure hQ hS (Subgroup.inv_mem _ hmem) i j⟩

end EntryBound

end SingleExponentialLIP.Algorithm
