import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Group

/-!
# Counting scalar commutator characters

This module formalizes Lemma 13 (*Counting scalar commutator characters*, §5.1) of the paper
*Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*.

Let `A` be a finite-dimensional central `K`-algebra (its center is `K`), let `N ≤ Aˣ` generate `A`
as a `K`-algebra, and let `D ≤ Aˣ` be a subgroup whose commutators `g v g⁻¹ v⁻¹` with `g ∈ N`,
`v ∈ D` are all scalars. Lemma 13 states `[D : D ∩ K^×] ≤ dim_K A` and
`|D| ≤ (dim_K A) |μ(K)|`. These hypotheses are weaker than the paper's. There `A` is a simple
`ℚ`-algebra with center `K`, `N` generates `A` as a `ℚ`-algebra (hence also as a `K`-algebra),
and `D` is finite. The one extra hypothesis here is `A ≠ 0`, which is automatic for a simple
algebra; see *Nontriviality* below.

The proof follows the paper. Write `g v g⁻¹ = χ_v(g) v` with `χ_v(g) ∈ K`.

* If two elements `u, v ∈ D` have the same character, then `u⁻¹ v` commutes with `N`. It then
  commutes with the algebra `N` generates, which is `A`, so it is central and hence a scalar.
  Distinct cosets of `D ∩ K^×` therefore have distinct characters.
* Representatives `vᵢ` of the cosets are common eigenvectors of the `K`-linear maps
  `x ↦ g x g⁻¹` (`g ∈ N`), and their eigenvalue functions `χ_{vᵢ}` are pairwise distinct. Such
  vectors are linearly independent (the shortest-relation argument of the paper, done here by
  induction on the support). Hence the index is at most `dim_K A`.
* The second bound follows from Lagrange's theorem. A finite subgroup of `K^×` consists of roots
  of unity, so the scalar part `D ∩ K^×` injects into `μ(K)`, the torsion subgroup of `Kˣ`.

The proof never uses that the character `χ_v` is multiplicative in `g`, nor that `v ↦ χ_v` is a
homomorphism. Only the eigenvector equation and the injectivity of coset ↦ character are needed.

## Nontriviality

Both bounds need `A ≠ 0`, assumed here as `[Nontrivial A]`. In the paper `A` is simple and hence
nonzero. Mathlib's `Algebra.IsCentral K A` only asks that the center be contained in `K`, so the
zero algebra counts as central. For it every hypothesis holds, the index is `1` and `dim_K A = 0`.
`not_forall_index_scalarUnits_le_finrank` and `not_forall_card_le_finrank_mul_card_scalar` record
this counterexample to both bounds when `Nontrivial A` is dropped.

## Main results

* `SingleExponentialLIP.scalarUnits`: the subgroup `K^× · 1 ≤ Aˣ` of scalar units.
* `SingleExponentialLIP.linearIndependent_of_eigencharacters`: common eigenvectors of a family of
  linear maps whose eigenvalue functions are pairwise distinct are linearly independent.
* `SingleExponentialLIP.mem_scalarUnits_of_commute`: a unit commuting with a generating subgroup of
  a central algebra is a scalar.
* `SingleExponentialLIP.index_scalarUnits_le_finrank`: `[D : D ∩ K^×] ≤ dim_K A` (Lemma 13, first
  bound).
* `SingleExponentialLIP.card_le_finrank_mul_card_scalar`: `|D| ≤ (dim_K A) |D ∩ K^×|`.
* `SingleExponentialLIP.card_le_finrank_mul_card_torsion`: `|D| ≤ (dim_K A) |μ(K)|` when `μ(K)` is
  finite (Lemma 13, second bound, in the paper's form).
-/

namespace SingleExponentialLIP

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The units of `A` that are scalars `c · 1`, `c ∈ K`. -/
def scalarUnits (K A : Type*) [Field K] [Ring A] [Algebra K A] : Subgroup Aˣ where
  carrier := {u | ∃ c : K, (u : A) = algebraMap K A c}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c * c', by simp [hc, hc']⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    -- c ≠ 0 since a is a unit; (a⁻¹ : A) = algebraMap c⁻¹
    rcases eq_or_ne c 0 with h0 | h0
    · -- `(a : A) = 0` forces `A` to be the zero ring, where every equation holds.
      have h01 : (0 : A) = 1 := by
        rw [← a.mul_inv, hc, h0, map_zero, zero_mul]
      exact eq_of_zero_eq_one h01 _ _
    · exact Units.inv_eq_of_mul_eq_one_right (by rw [hc, ← map_mul, mul_inv_cancel₀ h0, map_one])

/-- Membership in `scalarUnits K A`. -/
theorem mem_scalarUnits {u : Aˣ} :
    u ∈ scalarUnits K A ↔ ∃ c : K, (u : A) = algebraMap K A c :=
  Iff.rfl

/-! ### Linear independence of eigenvectors with distinct characters -/

/-- Common eigenvectors with pairwise distinct eigenvalue functions are linearly independent. If
each `w i` is nonzero and satisfies `T g (w i) = χ i g • w i` for every `g`, and `i ↦ χ i` is
injective, then the family `w` is linearly independent. No commutation between the maps `T g` is
needed. This is the shortest-relation argument of Lemma 13. -/
theorem linearIndependent_of_eigencharacters {V G ι : Type*} [AddCommGroup V] [Module K V]
    (T : G → V →ₗ[K] V) (w : ι → V) (χ : ι → G → K) (hw : ∀ i, w i ≠ 0)
    (hT : ∀ i g, T g (w i) = χ i g • w i) (hχ : Function.Injective χ) :
    LinearIndependent K w := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    intro a ha
    rw [Finset.sum_insert hj] at ha
    -- Every coefficient indexed by `t` vanishes: apply `T g - χ j g`, which kills the `j`-th
    -- term, for a `g` separating `χ i` from `χ j`.
    have ht : ∀ i ∈ t, a i = 0 := by
      intro i hi
      obtain ⟨g, hg⟩ := Function.ne_iff.mp (hχ.ne fun h : i = j => hj (h ▸ hi))
      set S : V →ₗ[K] V := T g - χ j g • LinearMap.id with hS_def
      have hS : ∀ x, S (w x) = (χ x g - χ j g) • w x := fun x => by
        rw [hS_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hT, sub_smul]
      have key : ∑ x ∈ t, (a x * (χ x g - χ j g)) • w x = 0 := by
        calc ∑ x ∈ t, (a x * (χ x g - χ j g)) • w x
            = S (a j • w j + ∑ x ∈ t, a x • w x) := by
              rw [map_add, map_smul, hS, sub_self, zero_smul, smul_zero, zero_add, map_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [map_smul, hS, mul_smul]
          _ = 0 := by rw [ha, map_zero]
      exact (mul_eq_zero.mp (ih _ key i hi)).resolve_right (sub_ne_zero.mpr hg)
    -- Then the relation reduces to `a j • w j = 0` with `w j ≠ 0`.
    have hj0 : a j = 0 := by
      rw [Finset.sum_eq_zero fun x hx => by rw [ht x hx, zero_smul], add_zero] at ha
      exact (smul_eq_zero.mp ha).resolve_right (hw j)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj0
    · exact ht i hi

/-! ### Elements commuting with a generating subgroup are scalars -/

/-- In a central `K`-algebra, a unit commuting with every element of a subgroup `N ≤ Aˣ` that
generates `A` as a `K`-algebra is a scalar. -/
theorem mem_scalarUnits_of_commute [Algebra.IsCentral K A] {N : Subgroup Aˣ}
    (hN : Algebra.adjoin K ((fun u : Aˣ => (u : A)) '' (N : Set Aˣ)) = ⊤) {u : Aˣ}
    (hu : ∀ g ∈ N, g * u = u * g) : u ∈ scalarUnits K A := by
  -- The centralizer of `u` is a subalgebra containing `N`, hence everything.
  have hle : Algebra.adjoin K ((fun u : Aˣ => (u : A)) '' (N : Set Aˣ)) ≤
      Subalgebra.centralizer K {(u : A)} := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact congrArg Units.val (hu g hg).symm
  have hcen : (u : A) ∈ Subalgebra.center K A := by
    rw [Subalgebra.mem_center_iff]
    intro x
    have hx : x ∈ Subalgebra.centralizer K {(u : A)} := hle (by rw [hN]; exact Algebra.mem_top)
    exact ((Subalgebra.mem_centralizer_iff (R := K)).mp hx (u : A) rfl).symm
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out (K := K) (D := A) hcen)
  exact mem_scalarUnits.mpr ⟨c, hc.symm⟩

/-! ### Lemma 13 -/

/-- **Lemma 13, first bound.** `[D : D ∩ K^×] ≤ dim_K A`.

Here `A` is a nonzero finite-dimensional central `K`-algebra, `N ≤ Aˣ` generates `A` as a
`K`-algebra, and every commutator `g v g⁻¹ v⁻¹` with `g ∈ N`, `v ∈ D` is a scalar. The group `D`
need not be finite; an infinite index is impossible, as the proof shows. The hypothesis
`[Nontrivial A]` cannot be dropped (`not_forall_index_scalarUnits_le_finrank`). -/
theorem index_scalarUnits_le_finrank [FiniteDimensional K A] [Algebra.IsCentral K A]
    [Nontrivial A] (N D : Subgroup Aˣ)
    (hN : Algebra.adjoin K ((fun u : Aˣ => (u : A)) '' (N : Set Aˣ)) = ⊤)
    (hcomm : ∀ g ∈ N, ∀ v ∈ D, (g * v * g⁻¹ * v⁻¹ : Aˣ) ∈ scalarUnits K A) :
    ((scalarUnits K A).subgroupOf D).index ≤ Module.finrank K A := by
  set H := (scalarUnits K A).subgroupOf D
  -- A representative of each coset, and its character `χ q : N → K`.
  let rep : D ⧸ H → Aˣ := fun q => (q.out : Aˣ)
  have hrep : ∀ q, rep q ∈ D := fun q => q.out.2
  let χ : D ⧸ H → N → K := fun q g => (hcomm g g.2 (rep q) (hrep q)).choose
  have hχ : ∀ q (g : N),
      (((g : Aˣ) * rep q * (g : Aˣ)⁻¹ * (rep q)⁻¹ : Aˣ) : A) = algebraMap K A (χ q g) :=
    fun q g => (hcomm g g.2 (rep q) (hrep q)).choose_spec
  -- Conjugation by `g` is `K`-linear, and each representative is an eigenvector of it.
  let T : N → A →ₗ[K] A := fun g =>
    LinearMap.mulLeft K ((g : Aˣ) : A) ∘ₗ LinearMap.mulRight K (((g : Aˣ)⁻¹ : Aˣ) : A)
  have hT : ∀ q g, T g (rep q : A) = χ q g • (rep q : A) := by
    intro q g
    rw [Algebra.smul_def, ← hχ q g]
    simp only [T, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  -- Distinct cosets have distinct characters.
  have hinj : Function.Injective χ := by
    intro q q' hqq'
    have hc : ∀ g ∈ N, g * ((rep q)⁻¹ * rep q') = ((rep q)⁻¹ * rep q') * g := by
      intro g hg
      have h1 : g * rep q * g⁻¹ * (rep q)⁻¹ = g * rep q' * g⁻¹ * (rep q')⁻¹ := by
        apply Units.ext
        exact (hχ q ⟨g, hg⟩).trans
          ((congrArg (algebraMap K A) (congrFun hqq' ⟨g, hg⟩)).trans (hχ q' ⟨g, hg⟩).symm)
      calc g * ((rep q)⁻¹ * rep q')
          = (rep q)⁻¹ * (g * rep q * g⁻¹ * (rep q)⁻¹)⁻¹ * (g * rep q' * g⁻¹ * (rep q')⁻¹) *
              rep q' * g := by group
        _ = (rep q)⁻¹ * rep q' * g := by rw [h1]; group
    have hmem : q.out⁻¹ * q'.out ∈ H :=
      Subgroup.mem_subgroupOf.mpr (mem_scalarUnits_of_commute hN hc)
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.mpr hmem
  -- So the representatives are linearly independent, and there are at most `dim_K A` of them.
  have hli : LinearIndependent K fun q => (rep q : A) :=
    linearIndependent_of_eigencharacters T _ χ (fun q => (rep q).ne_zero) hT hinj
  have : Finite (D ⧸ H) := hli.finite
  have : Fintype (D ⧸ H) := Fintype.ofFinite _
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

/-- **Lemma 13, second bound.** `|D| ≤ (dim_K A) · |D ∩ K^×|`; the scalar part `D ∩ K^×` is a
finite group of roots of unity of `K`.

This is Lagrange's theorem applied to the first bound, under the same hypotheses. Finiteness of
`D` is not used: for infinite `D` the left side is `0`. `card_le_finrank_mul_card_torsion` gives
the paper's form `|D| ≤ (dim_K A) |μ(K)|`. The hypothesis `[Nontrivial A]` cannot be dropped
(`not_forall_card_le_finrank_mul_card_scalar`). -/
theorem card_le_finrank_mul_card_scalar [FiniteDimensional K A] [Algebra.IsCentral K A]
    [Nontrivial A] (N D : Subgroup Aˣ) [Finite D]
    (hN : Algebra.adjoin K ((fun u : Aˣ => (u : A)) '' (N : Set Aˣ)) = ⊤)
    (hcomm : ∀ g ∈ N, ∀ v ∈ D, (g * v * g⁻¹ * v⁻¹ : Aˣ) ∈ scalarUnits K A) :
    Nat.card D ≤ Module.finrank K A * Nat.card ((scalarUnits K A).subgroupOf D) := by
  calc Nat.card D
      = ((scalarUnits K A).subgroupOf D).index * Nat.card ((scalarUnits K A).subgroupOf D) := by
        rw [mul_comm, Subgroup.card_mul_index]
    _ ≤ Module.finrank K A * Nat.card ((scalarUnits K A).subgroupOf D) :=
        Nat.mul_le_mul_right _ (index_scalarUnits_le_finrank N D hN hcomm)

/-- The scalar part `D ∩ K^×` of a finite group `D ≤ Aˣ`, for `A ≠ 0`, injects into the group
`μ(K)` of roots of unity of `K`, i.e. the torsion subgroup of `Kˣ`. Hence it is no larger than
`μ(K)` when `μ(K)` is finite. -/
theorem card_scalar_le_card_torsion [Nontrivial A] (D : Subgroup Aˣ) [Finite D]
    [Finite (CommGroup.torsion Kˣ)] :
    Nat.card ((scalarUnits K A).subgroupOf D) ≤ Nat.card (CommGroup.torsion Kˣ) := by
  set H := (scalarUnits K A).subgroupOf D
  have hc : ∀ x : H, ∃ c : K, (((x : D) : Aˣ) : A) = algebraMap K A c := fun x =>
    mem_scalarUnits.mp (Subgroup.mem_subgroupOf.mp x.2)
  choose c hc using hc
  have hc0 : ∀ x, c x ≠ 0 := fun x h0 =>
    ((x : D) : Aˣ).ne_zero (by rw [hc x, h0, map_zero])
  have hinj : Function.Injective (algebraMap K A) := (algebraMap K A).injective
  refine Nat.card_le_card_of_injective
    (fun x => ⟨Units.mk0 (c x) (hc0 x), (CommGroup.mem_torsion _).mpr ?_⟩) ?_
  · -- `x` has finite order in the finite group `H`, and `c x` satisfies the same equation.
    obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext (hinj ?_)⟩
    have hxn' : ((((x ^ n : H) : D) : Aˣ) : A) = 1 := by rw [hxn]; rfl
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, ← hc x, Units.val_one, map_one,
      ← hxn']
    rfl
  · intro x y hxy
    have hxy' : c x = c y := congrArg Units.val (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    rw [hc x, hc y, hxy']

/-- **Lemma 13, second bound, in the paper's form.** `|D| ≤ (dim_K A) |μ(K)|`, where `μ(K)`, the
torsion subgroup of `Kˣ`, is assumed finite (as it is for a number field). Hypotheses are those of
`card_le_finrank_mul_card_scalar`. -/
theorem card_le_finrank_mul_card_torsion [FiniteDimensional K A] [Algebra.IsCentral K A]
    [Nontrivial A] (N D : Subgroup Aˣ) [Finite D] [Finite (CommGroup.torsion Kˣ)]
    (hN : Algebra.adjoin K ((fun u : Aˣ => (u : A)) '' (N : Set Aˣ)) = ⊤)
    (hcomm : ∀ g ∈ N, ∀ v ∈ D, (g * v * g⁻¹ * v⁻¹ : Aˣ) ∈ scalarUnits K A) :
    Nat.card D ≤ Module.finrank K A * Nat.card (CommGroup.torsion Kˣ) :=
  (card_le_finrank_mul_card_scalar N D hN hcomm).trans
    (Nat.mul_le_mul_left _ (card_scalar_le_card_torsion D))

/-! ### Nontriviality cannot be dropped -/

/-- For the zero algebra the first bound fails: the index is `1` while `dim_K A = 0`. -/
theorem not_index_scalarUnits_le_finrank_of_subsingleton [Subsingleton A] (D : Subgroup Aˣ) :
    ¬ ((scalarUnits K A).subgroupOf D).index ≤ Module.finrank K A := by
  have : Subsingleton Aˣ := ⟨fun u v => Units.ext (Subsingleton.elim _ _)⟩
  have h1 : ((scalarUnits K A).subgroupOf D).index = 1 := by
    refine Subgroup.index_eq_one.mpr ((Subgroup.eq_top_iff' _).mpr fun x => ?_)
    rw [Subsingleton.elim x 1]
    exact one_mem _
  rw [h1, Module.finrank_zero_of_subsingleton]
  omega

/-- For the zero algebra the second bound fails: `|D| = 1` while `dim_K A = 0`. -/
theorem not_card_le_finrank_mul_card_scalar_of_subsingleton [Subsingleton A]
    (D : Subgroup Aˣ) :
    ¬ Nat.card D ≤ Module.finrank K A * Nat.card ((scalarUnits K A).subgroupOf D) := by
  have : Subsingleton Aˣ := ⟨fun u v => Units.ext (Subsingleton.elim _ _)⟩
  rw [Module.finrank_zero_of_subsingleton, zero_mul, not_le]
  exact Nat.card_pos

/-- The first bound of Lemma 13 is false without `Nontrivial A`. The zero algebra `PUnit` over `ℚ`
is finite-dimensional and central (Mathlib's `Algebra.IsCentral` only asks that the center be
contained in `K`), and with `N = D = ⊤` it satisfies every other hypothesis. -/
theorem not_forall_index_scalarUnits_le_finrank :
    ¬ ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [Algebra.IsCentral ℚ A]
      (N D : Subgroup Aˣ), Algebra.adjoin ℚ ((fun u : Aˣ => (u : A)) '' (N : Set Aˣ)) = ⊤ →
      (∀ g ∈ N, ∀ v ∈ D, (g * v * g⁻¹ * v⁻¹ : Aˣ) ∈ scalarUnits ℚ A) →
      ((scalarUnits ℚ A).subgroupOf D).index ≤ Module.finrank ℚ A := by
  intro h
  have hc : Algebra.IsCentral ℚ PUnit :=
    ⟨fun x _ => Algebra.mem_bot.mpr ⟨0, Subsingleton.elim _ _⟩⟩
  refine not_index_scalarUnits_le_finrank_of_subsingleton (K := ℚ) (A := PUnit) ⊤
    (h PUnit ⊤ ⊤ (Algebra.eq_top_iff.mpr fun x => ?_)
      fun g _ v _ => mem_scalarUnits.mpr ⟨0, Subsingleton.elim _ _⟩)
  rw [Subsingleton.elim x 0]
  exact zero_mem _

/-- The second bound of Lemma 13 is false without `Nontrivial A`, by the same counterexample: the
zero algebra `PUnit` over `ℚ` with `N = D = ⊤`. -/
theorem not_forall_card_le_finrank_mul_card_scalar :
    ¬ ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [Algebra.IsCentral ℚ A]
      (N D : Subgroup Aˣ) [Finite D],
      Algebra.adjoin ℚ ((fun u : Aˣ => (u : A)) '' (N : Set Aˣ)) = ⊤ →
      (∀ g ∈ N, ∀ v ∈ D, (g * v * g⁻¹ * v⁻¹ : Aˣ) ∈ scalarUnits ℚ A) →
      Nat.card D ≤ Module.finrank ℚ A * Nat.card ((scalarUnits ℚ A).subgroupOf D) := by
  intro h
  have hc : Algebra.IsCentral ℚ PUnit :=
    ⟨fun x _ => Algebra.mem_bot.mpr ⟨0, Subsingleton.elim _ _⟩⟩
  refine not_card_le_finrank_mul_card_scalar_of_subsingleton (K := ℚ) (A := PUnit) ⊤
    (h PUnit ⊤ ⊤ (Algebra.eq_top_iff.mpr fun x => ?_)
      fun g _ v _ => mem_scalarUnits.mpr ⟨0, Subsingleton.elim _ _⟩)
  rw [Subsingleton.elim x 0]
  exact zero_mem _

end SingleExponentialLIP

