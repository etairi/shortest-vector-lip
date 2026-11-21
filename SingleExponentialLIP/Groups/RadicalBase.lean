import Mathlib
import SingleExponentialLIP.Cited.Structural
import SingleExponentialLIP.Groups.IntegralGroups

/-!
# A base for the solvable radical (Lemma 9)

Lemma 9 (*Removing the solvable radical*) of the paper computes `H ≤ G` with `H ∩ R = 1` and
`[G : H] ≤ 3^{3d} 2^{3d}`, where `R` is the solvable radical of a finite `G ≤ GL_d(ℤ) ∩ O(Q)`. Its
proof rests on an existence statement, proved here from [HM16, Theorem 1.1] (the hypothesis
`HalasiMaroti` of `Cited/Structural.lean`):

> In `W = M/3M` define a filtration by `W₀ = 0`, `W_{i+1}/W_i = soc_{𝔽₃R}(W/W_i)`. [...] Set
> `D = ⊕_{i<s} W_{i+1}/W_i` and `P = ker(R → GL(D))`. In a filtration basis, `P` embeds in the
> unitriangular group over `𝔽₃`, so `P` is a 3-group. The group `R/P` acts faithfully and
> completely reducibly on `D` by construction. The group `P` acts faithfully on `M/2M` by Lemma 8
> and completely reducibly by Maschke's theorem. The base-size bound for solvable completely
> reducible linear groups [HM16, Thm. 1.1] gives `x ∈ D³` with `R_x = P` and `y ∈ (M/2M)³` with
> `P_y = 1`. Zero entries may pad a shorter tuple. Thus `R_(x,y) = 1`.

## Setting

* A group `R` acts on a `k`-vector space `W` through `ρ : Representation k R W`, and
  `F : ℕ → Submodule k W` is a sequence of `R`-invariant subspaces (`hF`); it is a filtration of
  length `s` when `F 0 = ⊥` and `F s = ⊤`. Monotonicity is never needed.
* `GradedPiece F j` is `F (j + 1) / F j`, formally `F (j + 1) ⧸ (F j ∩ F (j + 1))`, with the
  induced representation `gradedPieceRep`. `GradedSpace F s = Π_{j<s} GradedPiece F j` is the
  space `D`, with `gradedRep`, and `gradedKernel = ker gradedRep` is `P`. `gradedMatrixRep` is the
  action on `D` in a basis, a homomorphism `R →* GL(dim D, k)`.
* **Semisimplicity hypothesis.** Each graded piece is assumed semisimple in the sense of Mathlib's
  `IsSemisimpleRepresentation`: every subrepresentation has a complementary subrepresentation.
  This is equivalent to `IsSemisimpleModule k[R]` of the piece
  (`Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule`), the standard
  notion. The paper's socle series satisfies it:
  `IsSocleOver ρ B T` states `T = B ⊔ ⨆ {U | U invariant and minimal over B}`, i.e.
  `T/B = soc(W/B)`, and `isSemisimpleRepresentation_gradedPieceRep_of_isSocleOver` shows that the
  pieces of a socle series are semisimple. `socleSeries` is the socle series itself, so these
  hypotheses are satisfiable.

## Main results

* **`P` is a 3-group**: `isPGroup_gradedKernel` (for a faithful `ρ` over a field of
  characteristic `p`, `P` is a `p`-group). It is proved through `sub_one_pow_eq_zero_of_filtration`
  (`(g - 1)^s = 0` for `g ∈ P`, which is the unitriangularity in a filtration basis) and
  `pow_char_pow_eq_one_of_filtration` (`g^(p^s) = 1`). `odd_natCard_gradedKernel`: `|P|` is odd.
* **`R/P` acts faithfully and completely reducibly on `D`, and is 3-solvable**:
  `quotientGradedKernelEquivRange` (`R/P ≅` image of `R` in `GL(D)`),
  `isCompletelyReducibleGL_range_gradedMatrixRep` (from `isSemisimpleRepresentation_piRep`: a
  direct sum of semisimple representations is semisimple), `isPSolvable_range_gradedMatrixRep`,
  `isPSolvable_quotient_gradedKernel`.
* **`P` acts faithfully and completely reducibly on `M/2M`, and is 2-solvable**:
  `injective_comp_gradedKernel_subtype` (from faithfulness on odd-order subgroups, Lemma 8),
  `isCompletelyReducibleGL_range_comp_gradedKernel_subtype` (Maschke's theorem, Mathlib's
  `MonoidAlgebra.Submodule.instIsSemisimpleRepresentation`), `isPSolvable_gradedKernel`,
  `isPSolvable_range_comp_gradedKernel_subtype`.
* **Conclusion**, assuming `HalasiMaroti`: `exists_stabilizer_eq_gradedKernel` (`R_x = P`),
  `exists_trivial_stabilizer_gradedKernel` (`P_y = 1`), `exists_trivial_stabilizer_gradedRep`
  (`R_(x,y) = 1` with `x ∈ D³`), `exists_trivial_stabilizer_filtration` (the same with
  representatives `x i j ∈ F (j + 1)` in `W`).
* **Integral matrices**: `exists_trivial_stabilizer_int`: for a finite solvable `R ≤ GL(d, ℤ)` and
  a socle series of `(ℤ/3)^d`, with the actions by reduction modulo 3 and 2 and Lemma 8
  (`injective_map_zmod_three`, `injective_map_zmod_two`) supplying faithfulness;
  `exists_trivial_stabilizer_socleSeries` for `socleSeries`.
* Supporting facts: `socle_series_finrank_eq_top` (the socle series reaches `W` within `dim W`
  steps, as the paper states), `finrank_gradedSpace_add` (`dim D = dim W`, so `|D| = 3^d`).

## Findings

No gap was found in the existence argument quoted above; all of its steps are proved here, from
`HalasiMaroti` and Lemma 8. (The algorithmic parts of Lemma 9, computing `R` and searching for
`(x, y)`, are not treated in this file.) Two steps are compressed in the paper:

* "`R/P` acts [...] completely reducibly on `D` by construction" uses that a socle is semisimple
  (`exists_relCompl_of_isSocleOver`, through the correspondence theorem
  `isSemisimpleRepresentation_gradedPieceRep_of_relCompl`) and that a direct sum of semisimple
  representations is semisimple (`isSemisimpleRepresentation_piRep`). [HM16] is applied to the
  image of `R` in `GL(D)`, isomorphic to `R/P`; its invariant subspaces are the `R`-invariant
  subspaces of `D`, since `P` acts trivially.
* "`P` embeds in the unitriangular group" uses that `R` acts faithfully on `W = M/3M` (Lemma 8);
  without faithfulness the kernel of `R → GL(W)` would lie in `P` and need not be a 3-group.

The argument of the paper also works without monotonicity of the filtration, and with any `s`
such that `F s = W`.

## References

* [HM16] Z. Halasi and A. Maróti, *The minimal base size for a p-solvable linear group*, Proc.
  Amer. Math. Soc. 144 (2016), 3231–3242.
-/

namespace SingleExponentialLIP

open Matrix Representation

/-! ## Complete reducibility of representations -/

section CompleteReducibility

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- `IsCompl` for subrepresentations is `IsCompl` for the underlying subspaces. -/
theorem Subrepresentation.isCompl_toSubmodule_iff {ρ : Representation k G V}
    {U C : Subrepresentation ρ} : IsCompl U.toSubmodule C.toSubmodule ↔ IsCompl U C := by
  have hbot : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl
  have htop : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl
  rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff,
    ← Subrepresentation.toSubmodule_inf, ← Subrepresentation.toSubmodule_sup, ← hbot, ← htop,
    Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_injective.eq_iff]

/-- Intersections of invariant subspaces are invariant. -/
private theorem le_comap_inf_of_le_comap {ρ : Representation k G V} {U X : Submodule k V}
    (hU : ∀ g, U ≤ U.comap (ρ g)) (hX : ∀ g, X ≤ X.comap (ρ g)) :
    ∀ g, U ⊓ X ≤ (U ⊓ X).comap (ρ g) := fun g => by
  rw [Submodule.comap_inf]
  exact inf_le_inf (hU g) (hX g)

/-- Sums of invariant subspaces are invariant. -/
private theorem le_comap_sup_of_le_comap {ρ : Representation k G V} {U X : Submodule k V}
    (hU : ∀ g, U ≤ U.comap (ρ g)) (hX : ∀ g, X ≤ X.comap (ρ g)) :
    ∀ g, U ⊔ X ≤ (U ⊔ X).comap (ρ g) := fun g =>
  sup_le ((hU g).trans (Submodule.comap_mono le_sup_left))
    ((hX g).trans (Submodule.comap_mono le_sup_right))

/-- **Relative complements from a covering family.** Let `B ≤ T` be invariant subspaces, and
let `A i` be invariant subspaces with `B ≤ A i ≤ T` and `T ≤ B ⊔ ⨆ i, A i`, such that every
invariant `X` with `B ≤ X ≤ A i` has an invariant relative complement in `[B, A i]`. Then every
invariant `X` with `B ≤ X ≤ T` has an invariant relative complement in `[B, T]`.

This is the standard argument that a sum of semisimple modules is semisimple: take an invariant
`C` in `[B, T]` maximal with `X ⊓ C = B`; if `X ⊔ C < T`, some `A i` is not below `X ⊔ C`, and
the relative complement `Y` of `A i ⊓ (X ⊔ C)` in `[B, A i]` enlarges `C`. -/
theorem exists_relCompl_of_le_iSup [IsNoetherian k V] (ρ : Representation k G V)
    {ι : Type*} {B T : Submodule k V} (A : ι → Submodule k V)
    (hB : ∀ g, B ≤ B.comap (ρ g)) (hA : ∀ i g, A i ≤ (A i).comap (ρ g))
    (hBA : ∀ i, B ≤ A i) (hAT : ∀ i, A i ≤ T) (hT : T ≤ B ⊔ ⨆ i, A i)
    (hrel : ∀ i (X : Submodule k V), (∀ g, X ≤ X.comap (ρ g)) → B ≤ X → X ≤ A i →
      ∃ Y : Submodule k V, (∀ g, Y ≤ Y.comap (ρ g)) ∧ B ≤ Y ∧ Y ≤ A i ∧ X ⊓ Y = B ∧
        X ⊔ Y = A i)
    (X : Submodule k V) (hX : ∀ g, X ≤ X.comap (ρ g)) (hBX : B ≤ X) (hXT : X ≤ T) :
    ∃ Y : Submodule k V, (∀ g, Y ≤ Y.comap (ρ g)) ∧ B ≤ Y ∧ Y ≤ T ∧ X ⊓ Y = B ∧ X ⊔ Y = T := by
  classical
  have hBT : B ≤ T := hBX.trans hXT
  let S : Set (Submodule k V) :=
    {C | (∀ g, C ≤ C.comap (ρ g)) ∧ B ≤ C ∧ C ≤ T ∧ X ⊓ C = B}
  have hBS : B ∈ S := ⟨hB, le_rfl, hBT, inf_eq_right.mpr hBX⟩
  obtain ⟨C, ⟨hCinv, hBC, hCT, hXC⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule k V)).has_min S ⟨B, hBS⟩
  refine ⟨C, hCinv, hBC, hCT, hXC, ?_⟩
  by_contra hne
  have hXCT : X ⊔ C ≤ T := sup_le hXT hCT
  obtain ⟨i, hi⟩ : ∃ i, ¬ A i ≤ X ⊔ C := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hXCT (hT.trans (sup_le (hBX.trans le_sup_left) (iSup_le h))))
  have hXCinv := le_comap_sup_of_le_comap hX hCinv
  obtain ⟨Y, hYinv, hBY, hYA, hZY, hZYA⟩ := hrel i (A i ⊓ (X ⊔ C))
    (le_comap_inf_of_le_comap (hA i) hXCinv) (le_inf (hBA i) (hBX.trans le_sup_left))
    inf_le_left
  -- `(X ⊔ C) ⊓ Y = B`, since `Y ≤ A i`.
  have h1 : (X ⊔ C) ⊓ Y = B := by
    rw [← hZY, inf_comm (A i), inf_assoc, inf_eq_right.mpr hYA]
  -- `C ⊔ Y` is again a candidate.
  have h2 : X ⊓ (C ⊔ Y) = B := by
    refine le_antisymm (fun x hx => ?_) (le_inf hBX (hBC.trans le_sup_left))
    obtain ⟨hxX, hxCY⟩ := Submodule.mem_inf.mp hx
    obtain ⟨c, hc, y, hy, rfl⟩ := Submodule.mem_sup.mp hxCY
    have hyB : y ∈ B := by
      rw [← h1]
      refine Submodule.mem_inf.mpr ⟨?_, hy⟩
      have hy' : y = (c + y) - c := by abel
      rw [hy']
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxX) (Submodule.mem_sup_right hc)
    rw [← hXC]
    exact Submodule.mem_inf.mpr ⟨hxX, C.add_mem hc (hBC hyB)⟩
  have hCY : C ⊔ Y ∈ S :=
    ⟨le_comap_sup_of_le_comap hCinv hYinv, hBC.trans le_sup_left,
      sup_le hCT (hYA.trans (hAT i)), h2⟩
  have hYC : Y ≤ C := by
    by_contra hYC
    exact hmax _ hCY (lt_of_le_of_ne le_sup_left fun h => hYC (h ▸ le_sup_right))
  have hYB : Y = B := by
    rw [← h1]
    exact (inf_eq_right.mpr (hYC.trans le_sup_right)).symm
  apply hi
  rw [← hZYA, hYB]
  exact sup_le inf_le_right (hBX.trans le_sup_left)

/-- **Semisimplicity from a covering family** (the case `B = ⊥`, `T = ⊤` of
`exists_relCompl_of_le_iSup`): if `V` is the sum of invariant subspaces `A i`, each of which is
completely reducible, then the representation is semisimple. -/
theorem isSemisimpleRepresentation_of_iSup_eq_top [IsNoetherian k V]
    (ρ : Representation k G V) {ι : Type*} (A : ι → Submodule k V)
    (hA : ∀ i g, A i ≤ (A i).comap (ρ g)) (htop : ⨆ i, A i = ⊤)
    (hrel : ∀ i (X : Submodule k V), (∀ g, X ≤ X.comap (ρ g)) → X ≤ A i →
      ∃ Y : Submodule k V, (∀ g, Y ≤ Y.comap (ρ g)) ∧ Y ≤ A i ∧ X ⊓ Y = ⊥ ∧ X ⊔ Y = A i) :
    IsSemisimpleRepresentation ρ := by
  refine ⟨fun U => ?_⟩
  obtain ⟨Y, hYinv, -, -, hUY, hUYT⟩ := exists_relCompl_of_le_iSup ρ A
    (fun g => bot_le) hA (fun _ => bot_le) (fun _ => le_top) (by rw [htop]; exact le_sup_right)
    (fun i X hX _ hXA => by
      obtain ⟨Y, hY, hYA, h1, h2⟩ := hrel i X hX hXA
      exact ⟨Y, hY, bot_le, hYA, h1, h2⟩)
    U.toSubmodule (fun g v hv => U.apply_mem_toSubmodule g hv) bot_le le_top
  refine ⟨⟨Y, fun g v hv => hYinv g hv⟩, ?_⟩
  rw [← Subrepresentation.isCompl_toSubmodule_iff, isCompl_iff, disjoint_iff, codisjoint_iff]
  exact ⟨hUY, hUYT⟩

end CompleteReducibility

section Product

variable {k G : Type*} [Field k] [Monoid G] {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The componentwise representation on a product `Π i, V i` (for finite `ι`, the direct sum
`⊕ i, V i`). -/
def piRep (ρ : ∀ i, Representation k G (V i)) : Representation k G (∀ i, V i) where
  toFun g := LinearMap.pi fun i => (ρ i g).comp (LinearMap.proj i)
  map_one' := LinearMap.ext fun x => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun x => funext fun i => by simp

/-- `piRep` acts componentwise. -/
@[simp]
theorem piRep_apply (ρ : ∀ i, Representation k G (V i)) (g : G) (x : ∀ i, V i) (i : ι) :
    piRep ρ g x i = ρ i g (x i) :=
  rfl

/-- `piRep` preserves each summand. -/
theorem piRep_single [DecidableEq ι] (ρ : ∀ i, Representation k G (V i)) (g : G) (i : ι)
    (v : V i) : piRep ρ g (Pi.single i v) = Pi.single i (ρ i g v) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Pi.single_eq_of_ne hj]

/-- **Direct sums of semisimple representations are semisimple** (finite index set,
finite-dimensional summands). -/
theorem isSemisimpleRepresentation_piRep [Finite ι] [∀ i, Module.Finite k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, IsSemisimpleRepresentation (ρ i)] :
    IsSemisimpleRepresentation (piRep ρ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine isSemisimpleRepresentation_of_iSup_eq_top (piRep ρ)
    (fun i => LinearMap.range (LinearMap.single k V i)) ?_ (LinearMap.iSup_range_single k V) ?_
  · intro i g x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    rw [Submodule.mem_comap]
    exact LinearMap.mem_range.mpr ⟨ρ i g v, by simp only [LinearMap.single_apply, piRep_single]⟩
  · intro i X hX hXA
    let X' : Subrepresentation (ρ i) := ⟨X.comap (LinearMap.single k V i), fun g v hv => by
      rw [Submodule.mem_comap, LinearMap.single_apply] at hv ⊢
      rw [← piRep_single]
      exact hX g hv⟩
    obtain ⟨C, hC⟩ := exists_isCompl X'
    rw [← Subrepresentation.isCompl_toSubmodule_iff, isCompl_iff, disjoint_iff,
      codisjoint_iff] at hC
    refine ⟨C.toSubmodule.map (LinearMap.single k V i), ?_, LinearMap.map_le_range, ?_, ?_⟩
    · intro g y hy
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
      rw [Submodule.mem_comap]
      exact Submodule.mem_map.mpr ⟨ρ i g c, C.apply_mem_toSubmodule g hc,
        by simp only [LinearMap.single_apply, piRep_single]⟩
    · rw [eq_bot_iff]
      intro z hz
      obtain ⟨hzX, hzC⟩ := Submodule.mem_inf.mp hz
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hzC
      have hcX : c ∈ X'.toSubmodule := hzX
      have h0 : c ∈ X'.toSubmodule ⊓ C.toSubmodule := Submodule.mem_inf.mpr ⟨hcX, hc⟩
      rw [hC.1] at h0
      rw [(Submodule.mem_bot k).mp h0, map_zero]
      exact Submodule.zero_mem _
    · refine le_antisymm (sup_le hXA LinearMap.map_le_range) ?_
      intro z hz
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hz
      have hv : v ∈ X'.toSubmodule ⊔ C.toSubmodule := by
        rw [hC.2]
        exact Submodule.mem_top
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add]
      exact Submodule.add_mem_sup (Submodule.mem_comap.mp ha) (Submodule.mem_map_of_mem hc)

end Product

section Transport

variable {k G V V' : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']

/-- Semisimplicity transfers along an intertwining linear equivalence. -/
theorem isSemisimpleRepresentation_of_linearEquiv {ρ : Representation k G V}
    {ρ' : Representation k G V'} (e : V ≃ₗ[k] V') (he : ∀ g v, e (ρ g v) = ρ' g (e v))
    [IsSemisimpleRepresentation ρ] : IsSemisimpleRepresentation ρ' := by
  refine ⟨fun U' => ?_⟩
  let U : Subrepresentation ρ := ⟨U'.toSubmodule.comap (e : V →ₗ[k] V'), fun g v hv => by
    rw [Submodule.mem_comap] at hv ⊢
    rw [LinearEquiv.coe_coe, he]
    exact U'.apply_mem_toSubmodule g hv⟩
  obtain ⟨C, hC⟩ := exists_isCompl U
  refine ⟨⟨C.toSubmodule.map (e : V →ₗ[k] V'), fun g v hv => ?_⟩, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g w, C.apply_mem_toSubmodule g hw, he g w⟩
  · rw [← Subrepresentation.isCompl_toSubmodule_iff] at hC ⊢
    have h := (Submodule.orderIsoMapComap e).isCompl_iff.mp hC
    rwa [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply,
      Submodule.map_comap_eq_of_surjective e.surjective] at h

end Transport

section Matrices

variable {k G : Type*} [Field k] [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The representation on column vectors `ι → k` given by a homomorphism `φ : G →* GL(ι, k)`. -/
def glRep (φ : G →* GL ι k) : Representation k G (ι → k) where
  toFun g := Matrix.mulVecLin (φ g : Matrix ι ι k)
  map_one' := LinearMap.ext fun v => by simp
  map_mul' g h := LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

/-- `glRep φ g` is multiplication by the matrix `φ g`. -/
@[simp]
theorem glRep_apply (φ : G →* GL ι k) (g : G) (v : ι → k) :
    glRep φ g v = (φ g : Matrix ι ι k) *ᵥ v :=
  rfl

/-- **Semisimple representations give completely reducible linear groups**: if the column-vector
representation of `φ` is semisimple, the image `φ.range ≤ GL(n, k)` is completely reducible in
the sense of `IsCompletelyReducibleGL`. -/
theorem isCompletelyReducibleGL_range {n : ℕ} (φ : G →* GL (Fin n) k)
    [IsSemisimpleRepresentation (glRep φ)] : IsCompletelyReducibleGL φ.range := by
  intro U hU
  let U' : Subrepresentation (glRep φ) := ⟨U, fun g v hv => hU (φ g) ⟨g, rfl⟩ v hv⟩
  obtain ⟨C, hC⟩ := exists_isCompl U'
  refine ⟨C.toSubmodule, ?_, Subrepresentation.isCompl_toSubmodule_iff.mpr hC⟩
  rintro _ ⟨g, rfl⟩ v hv
  exact C.apply_mem_toSubmodule g hv

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The matrix form `G →* GL(ι, k)` of a representation in a basis `b`. -/
noncomputable def repMatrix (τ : Representation k G V) (b : Module.Basis ι k V) : G →* GL ι k :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom).comp τ.asGroupHom

/-- The matrix of `repMatrix τ b g` is the matrix of `τ g` in the basis `b`. -/
theorem repMatrix_val (τ : Representation k G V) (b : Module.Basis ι k V) (g : G) :
    (repMatrix τ b g : Matrix ι ι k) = LinearMap.toMatrix b b (τ g) :=
  rfl

/-- `repMatrix τ b` acts on coordinates in the basis `b` as `τ` acts on vectors. -/
theorem repMatrix_mulVec (τ : Representation k G V) (b : Module.Basis ι k V) (g : G) (v : V) :
    (repMatrix τ b g : Matrix ι ι k) *ᵥ b.equivFun v = b.equivFun (τ g v) := by
  rw [repMatrix_val, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]

/-- `repMatrix τ b g` is the identity iff `τ g` is. -/
theorem repMatrix_eq_one_iff (τ : Representation k G V) (b : Module.Basis ι k V) (g : G) :
    repMatrix τ b g = 1 ↔ τ g = 1 := by
  rw [Units.ext_iff, repMatrix_val, Units.val_one, ← LinearMap.toMatrix_one b,
    (LinearMap.toMatrix b b).injective.eq_iff]

/-- The matrix form has the same kernel as the representation. -/
theorem ker_repMatrix (τ : Representation k G V) (b : Module.Basis ι k V) :
    (repMatrix τ b).ker = τ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, repMatrix_eq_one_iff]

/-- The matrix form of a semisimple representation is semisimple on column vectors. -/
theorem isSemisimpleRepresentation_glRep_repMatrix (τ : Representation k G V)
    (b : Module.Basis ι k V) [IsSemisimpleRepresentation τ] :
    IsSemisimpleRepresentation (glRep (repMatrix τ b)) :=
  isSemisimpleRepresentation_of_linearEquiv b.equivFun fun g v => (repMatrix_mulVec τ b g v).symm

end Matrices

/-! ## The graded space `D` and the kernel `P` -/

section Filtration

variable {k : Type*} [Field k] {R : Type*} [Group R] {W : Type*} [AddCommGroup W] [Module k W]

/-- The graded piece `F (j + 1) / F j` of a sequence of subspaces `F`, as the quotient of
`F (j + 1)` by `F j ∩ F (j + 1)` (which is `F j` when `F j ≤ F (j + 1)`). -/
abbrev GradedPiece (F : ℕ → Submodule k W) (j : ℕ) : Type _ :=
  ↥(F (j + 1)) ⧸ (F j).comap (F (j + 1)).subtype

/-- The associated graded space `D = ⊕_{j < s} F (j + 1) / F j`. -/
abbrev GradedSpace (F : ℕ → Submodule k W) (s : ℕ) : Type _ :=
  ∀ j : Fin s, GradedPiece F j

/-- The representation of `R` on the graded piece `F (j + 1) / F j` induced by `ρ`, for a sequence
`F` of `ρ`-invariant subspaces. -/
def gradedPieceRep (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (j : ℕ) : Representation k R (GradedPiece F j) :=
  (ρ.subrepresentation (F (j + 1)) (hF (j + 1))).quotient ((F j).comap (F (j + 1)).subtype)
    fun g _ hv => hF j g hv

/-- `gradedPieceRep` acts on the class of `v ∈ F (j + 1)` through `ρ`. -/
theorem gradedPieceRep_mk (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (j : ℕ) (g : R) (v : F (j + 1)) :
    gradedPieceRep ρ F hF j g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨ρ g v, hF (j + 1) g v.2⟩ :=
  rfl

/-- `g` fixes the class of `v ∈ F (j + 1)` in `F (j + 1) / F j` iff `g v - v ∈ F j`. -/
theorem gradedPieceRep_mk_eq_mk_iff (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (j : ℕ) (g : R) (v : F (j + 1)) :
    gradedPieceRep ρ F hF j g (Submodule.Quotient.mk v) = Submodule.Quotient.mk v ↔
      ρ g v - v ∈ F j := by
  rw [gradedPieceRep_mk, Submodule.Quotient.eq, Submodule.mem_comap]
  exact Iff.rfl

/-- The representation of `R` on the associated graded space `D = ⊕_{j < s} F (j + 1) / F j`. -/
def gradedRep (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) : Representation k R (GradedSpace F s) :=
  piRep fun j : Fin s => gradedPieceRep ρ F hF j

/-- `gradedRep` acts on each graded piece by `gradedPieceRep`. -/
@[simp]
theorem gradedRep_apply (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) (g : R) (x : GradedSpace F s) (j : Fin s) :
    gradedRep ρ F hF s g x j = gradedPieceRep ρ F hF j g (x j) :=
  rfl

/-- The kernel `P = ker (R → GL(D))` of the action on the associated graded space. -/
def gradedKernel (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) : Subgroup R :=
  (gradedRep ρ F hF s).ker

/-- `P` is normal in `R`, as a kernel. -/
instance gradedKernel_normal (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) : (gradedKernel ρ F hF s).Normal :=
  MonoidHom.normal_ker _

/-- `g ∈ P` iff `g` acts trivially on every graded piece: `g v - v ∈ F j` for `v ∈ F (j + 1)`. -/
theorem mem_gradedKernel_iff (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) (g : R) :
    g ∈ gradedKernel ρ F hF s ↔ ∀ j : Fin s, ∀ v ∈ F ((j : ℕ) + 1), ρ g v - v ∈ F j := by
  classical
  rw [gradedKernel, MonoidHom.mem_ker]
  constructor
  · intro h j v hv
    have h1 := congrFun (LinearMap.congr_fun h (Pi.single j (Submodule.Quotient.mk ⟨v, hv⟩))) j
    rw [gradedRep_apply, Pi.single_eq_same, one_apply_eq_self, Pi.single_eq_same] at h1
    exact (gradedPieceRep_mk_eq_mk_iff ρ F hF j g ⟨v, hv⟩).mp h1
  · intro h
    refine LinearMap.ext fun x => funext fun j => ?_
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x j)
    rw [one_apply_eq_self, gradedRep_apply, ← hv]
    exact (gradedPieceRep_mk_eq_mk_iff ρ F hF j g v).mpr (h j v v.2)

/-- **Unipotence.** If `f` acts trivially on every graded piece of a filtration with `F 0 = 0` and
`F s = W`, then `(f - 1) ^ s = 0`. (In a basis adapted to the filtration, `f` is
block-unitriangular.) -/
theorem sub_one_pow_eq_zero_of_filtration (f : Module.End k W) {F : ℕ → Submodule k W} {s : ℕ}
    (hF0 : F 0 = ⊥) (hFs : F s = ⊤) (hf : ∀ j < s, ∀ v ∈ F (j + 1), f v - v ∈ F j) :
    (f - 1) ^ s = 0 := by
  have key : ∀ j ≤ s, ∀ v ∈ F j, ((f - 1) ^ j) v = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ v hv
      rw [hF0] at hv
      rw [(Submodule.mem_bot k).mp hv, map_zero]
    | succ j ih =>
      intro hj v hv
      rw [pow_succ, mul_apply_eq_comp]
      refine ih (by omega) _ ?_
      rw [LinearMap.sub_apply, one_apply_eq_self]
      exact hf j (by omega) v hv
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.zero_apply]
  exact key s le_rfl v (hFs ▸ Submodule.mem_top)

/-- In characteristic `p`, an endomorphism acting trivially on the graded pieces of a filtration
of length `s` satisfies `f ^ (p ^ s) = 1`. -/
theorem pow_char_pow_eq_one_of_filtration {p : ℕ} [Fact p.Prime] [CharP k p]
    (f : Module.End k W) {F : ℕ → Submodule k W} {s : ℕ} (hF0 : F 0 = ⊥) (hFs : F s = ⊤)
    (hf : ∀ j < s, ∀ v ∈ F (j + 1), f v - v ∈ F j) : f ^ p ^ s = 1 := by
  have h0 := sub_one_pow_eq_zero_of_filtration f hF0 hFs hf
  have key : (f - 1) ^ p ^ s = f ^ p ^ s - 1 := by
    have h := congrArg (Polynomial.aeval f) (sub_pow_char_pow (Polynomial.X : Polynomial k) 1 s)
    simpa using h
  have hs : s ≤ p ^ s := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have h1 : (f - 1) ^ p ^ s = 0 := by
    rw [← Nat.sub_add_cancel hs, pow_add, h0, mul_zero]
  rw [key] at h1
  exact sub_eq_zero.mp h1

/-- **`P` is a `p`-group** (Lemma 9: "In a filtration basis, `P` embeds in the unitriangular group
over `𝔽₃`, so `P` is a 3-group"). If `ρ` is faithful and `F` is a filtration from `0` to `W` over
a field of characteristic `p`, every element `g` of the kernel `P` of the action on the
associated graded space satisfies `g ^ (p ^ s) = 1`. -/
theorem isPGroup_gradedKernel {p : ℕ} [Fact p.Prime] [CharP k p] (ρ : Representation k R W)
    (hρ : Function.Injective ρ) (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g))
    {s : ℕ} (hF0 : F 0 = ⊥) (hFs : F s = ⊤) : IsPGroup p (gradedKernel ρ F hF s) := by
  intro g
  refine ⟨s, Subtype.ext (hρ ?_)⟩
  rw [Subgroup.coe_pow, map_pow, Subgroup.coe_one, map_one]
  refine pow_char_pow_eq_one_of_filtration (ρ g) hF0 hFs fun j hj v hv => ?_
  exact (mem_gradedKernel_iff ρ F hF s g).mp g.2 ⟨j, hj⟩ v hv

/-- `P` has order a power of `p`; in particular it has odd order when `p ≠ 2`. -/
theorem odd_natCard_gradedKernel [Finite R] {p : ℕ} [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (ρ : Representation k R W) (hρ : Function.Injective ρ) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) {s : ℕ} (hF0 : F 0 = ⊥) (hFs : F s = ⊤) :
    Odd (Nat.card (gradedKernel ρ F hF s)) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (isPGroup_gradedKernel (p := p) ρ hρ F hF hF0 hFs)
  rw [hn]
  exact ((Fact.out : p.Prime).odd_of_ne_two hp2).pow

/-- `R / P` is `p`-solvable for every prime `p` when `R` is solvable. -/
theorem isPSolvable_quotient_gradedKernel [Group.IsSolvable R] (ρ : Representation k R W)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) {p : ℕ}
    (hp : p.Prime) : IsPSolvable p (R ⧸ gradedKernel ρ F hF s) :=
  IsPSolvable.of_isSolvable hp

section ModTwo

variable [Finite R] {K : Type*} [Field K] {m : ℕ}

/-- **Lemma 9, `P` acts faithfully on `M/2M`**: if `ψ` is faithful on every odd-order subgroup
(Lemma 8) and `p ≠ 2`, then `ψ` is faithful on the `p`-group `P`. -/
theorem injective_comp_gradedKernel_subtype {p : ℕ} [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (ρ : Representation k R W) (hρ : Function.Injective ρ) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) {s : ℕ} (hF0 : F 0 = ⊥) (hFs : F s = ⊤)
    (ψ : R →* GL (Fin m) K)
    (hψ : ∀ H : Subgroup R, Odd (Nat.card H) → Function.Injective (ψ.comp H.subtype)) :
    Function.Injective (ψ.comp (gradedKernel ρ F hF s).subtype) :=
  hψ _ (odd_natCard_gradedKernel hp2 ρ hρ F hF hF0 hFs)

/-- **Lemma 9, `P` acts completely reducibly on `M/2M`** (Maschke's theorem): the image of the
`p`-group `P` in `GL(m, K)` is completely reducible when `p ≠ 0` in `K`. -/
theorem isCompletelyReducibleGL_range_comp_gradedKernel_subtype {p : ℕ} [Fact p.Prime]
    [CharP k p] (ρ : Representation k R W) (hρ : Function.Injective ρ) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) {s : ℕ} (hF0 : F 0 = ⊥) (hFs : F s = ⊤)
    (ψ : R →* GL (Fin m) K) [NeZero (p : K)] :
    IsCompletelyReducibleGL (ψ.comp (gradedKernel ρ F hF s).subtype).range := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (isPGroup_gradedKernel (p := p) ρ hρ F hF hF0 hFs)
  have : NeZero ((Nat.card (gradedKernel ρ F hF s) : ℕ) : K) :=
    ⟨by rw [hn, Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  exact isCompletelyReducibleGL_range _

/-- **Lemma 9, `P` is `q`-solvable** for every prime `q`: it is a `p`-group, hence nilpotent. -/
theorem isPSolvable_gradedKernel (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : Representation k R W)
    (hρ : Function.Injective ρ) (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g))
    {s : ℕ} (hF0 : F 0 = ⊥) (hFs : F s = ⊤) {q : ℕ} (hq : q.Prime) :
    IsPSolvable q (gradedKernel ρ F hF s) := by
  have := (isPGroup_gradedKernel (p := p) ρ hρ F hF hF0 hFs).isNilpotent
  exact IsPSolvable.of_isSolvable hq

/-- The image of `P` in `GL(m, K)` is `q`-solvable for every prime `q`. -/
theorem isPSolvable_range_comp_gradedKernel_subtype (p : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : Representation k R W) (hρ : Function.Injective ρ) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) {s : ℕ} (hF0 : F 0 = ⊥) (hFs : F s = ⊤)
    (ψ : R →* GL (Fin m) K) {q : ℕ} (hq : q.Prime) :
    IsPSolvable q (ψ.comp (gradedKernel ρ F hF s).subtype).range := by
  have := (isPGroup_gradedKernel (p := p) ρ hρ F hF hF0 hFs).isNilpotent
  have : Group.IsSolvable (ψ.comp (gradedKernel ρ F hF s).subtype).range :=
    Group.isSolvable_of_surjective (ψ.comp (gradedKernel ρ F hF s).subtype).rangeRestrict_surjective
  exact IsPSolvable.of_isSolvable hq

/-- **Lemma 9, `P_y = 1`.** Assuming [HM16] (`HalasiMaroti`), if `ψ : R →* GL(m, 𝔽₂)` is faithful
on odd-order subgroups (Lemma 8) and `P` is a `p`-group for an odd prime `p`, some
`y ∈ (𝔽₂^m)³` has trivial stabilizer in `P`. -/
theorem exists_trivial_stabilizer_gradedKernel (hHM : HalasiMaroti) {p : ℕ} [Fact p.Prime]
    [CharP k p] (hp2 : p ≠ 2) (ρ : Representation k R W) (hρ : Function.Injective ρ)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) {s : ℕ} (hF0 : F 0 = ⊥)
    (hFs : F s = ⊤) (ψ : R →* GL (Fin m) (ZMod 2))
    (hψ : ∀ H : Subgroup R, Odd (Nat.card H) → Function.Injective (ψ.comp H.subtype)) :
    ∃ y : Fin 3 → Fin m → ZMod 2, ∀ r ∈ gradedKernel ρ F hF s,
      (∀ i, (ψ r : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ y i = y i) → r = 1 := by
  have := (isPGroup_gradedKernel (p := p) ρ hρ F hF hF0 hFs).isNilpotent
  have : NeZero (p : ZMod 2) :=
    ⟨by rw [ZMod.natCast_eq_one_iff_odd.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2)]
        exact one_ne_zero⟩
  obtain ⟨y, hy⟩ := hHM.exists_stabilizer_eq_ker Nat.prime_two
    (ψ.comp (gradedKernel ρ F hF s).subtype)
    (isCompletelyReducibleGL_range_comp_gradedKernel_subtype ρ hρ F hF hF0 hFs ψ)
  refine ⟨y, fun r hr hry => ?_⟩
  have hker := (hy ⟨r, hr⟩).mp hry
  have h1 : (⟨r, hr⟩ : gradedKernel ρ F hF s) = 1 :=
    injective_comp_gradedKernel_subtype hp2 ρ hρ F hF hF0 hFs ψ hψ
      ((MonoidHom.mem_ker.mp hker).trans (map_one _).symm)
  exact congrArg Subtype.val h1

end ModTwo

end Filtration

/-! ## `R / P` acting on `D` -/

section GradedAction

variable {k : Type*} [Field k] {R : Type*} [Group R] {W : Type*} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W]

/-- **`D` is completely reducible.** If every graded piece `F (j + 1) / F j` is a semisimple
representation, so is the associated graded representation on `D = ⊕_{j < s} F (j + 1) / F j`
(a direct sum of semisimple representations, `isSemisimpleRepresentation_piRep`). -/
theorem isSemisimpleRepresentation_gradedRep (ρ : Representation k R W)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ)
    (hss : ∀ j : Fin s, IsSemisimpleRepresentation (gradedPieceRep ρ F hF j)) :
    IsSemisimpleRepresentation (gradedRep ρ F hF s) :=
  have := hss
  isSemisimpleRepresentation_piRep _

/-- The matrix form `R →* GL(n, k)` of the action of `R` on `D`, in the basis
`Module.finBasis k D` (`n = dim D`). -/
noncomputable def gradedMatrixRep (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) :
    R →* GL (Fin (Module.finrank k (GradedSpace F s))) k :=
  repMatrix (gradedRep ρ F hF s) (Module.finBasis k (GradedSpace F s))

/-- `gradedMatrixRep` acts on coordinates as `gradedRep` acts on `D`. -/
theorem gradedMatrixRep_mulVec (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) (g : R) (x : GradedSpace F s) :
    (gradedMatrixRep ρ F hF s g : Matrix _ _ k) *ᵥ
        (Module.finBasis k (GradedSpace F s)).equivFun x =
      (Module.finBasis k (GradedSpace F s)).equivFun (gradedRep ρ F hF s g x) :=
  repMatrix_mulVec _ _ g x

/-- The kernel of `R → GL(D)` in matrix form is `P`. -/
theorem ker_gradedMatrixRep (ρ : Representation k R W) (F : ℕ → Submodule k W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) :
    (gradedMatrixRep ρ F hF s).ker = gradedKernel ρ F hF s :=
  ker_repMatrix _ _

/-- **Lemma 9, `R / P` acts faithfully on `D`**: `R / P` is isomorphic to the image of `R` in
`GL(D)`, through the action. -/
noncomputable def quotientGradedKernelEquivRange (ρ : Representation k R W)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) :
    R ⧸ gradedKernel ρ F hF s ≃* (gradedMatrixRep ρ F hF s).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_gradedMatrixRep ρ F hF s).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

/-- `quotientGradedKernelEquivRange` sends the class of `g` to the action of `g` on `D`. -/
theorem quotientGradedKernelEquivRange_mk (ρ : Representation k R W)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) (g : R) :
    (quotientGradedKernelEquivRange ρ F hF s (g : R ⧸ gradedKernel ρ F hF s) :
      GL (Fin (Module.finrank k (GradedSpace F s))) k) = gradedMatrixRep ρ F hF s g :=
  rfl

/-- **Lemma 9, `R / P` acts completely reducibly on `D`**: if every graded piece is semisimple,
the image of `R` (equivalently of `R / P`) in `GL(D)` is completely reducible. -/
theorem isCompletelyReducibleGL_range_gradedMatrixRep (ρ : Representation k R W)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ)
    (hss : ∀ j : Fin s, IsSemisimpleRepresentation (gradedPieceRep ρ F hF j)) :
    IsCompletelyReducibleGL (gradedMatrixRep ρ F hF s).range := by
  have := isSemisimpleRepresentation_gradedRep ρ F hF s hss
  have : IsSemisimpleRepresentation (glRep (gradedMatrixRep ρ F hF s)) :=
    isSemisimpleRepresentation_glRep_repMatrix (gradedRep ρ F hF s)
      (Module.finBasis k (GradedSpace F s))
  exact isCompletelyReducibleGL_range _

/-- **Lemma 9, `R / P` is `p`-solvable**: the image of a solvable `R` in `GL(D)` is solvable,
hence `p`-solvable for every prime `p`. -/
theorem isPSolvable_range_gradedMatrixRep [Group.IsSolvable R] (ρ : Representation k R W)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ) {p : ℕ}
    (hp : p.Prime) : IsPSolvable p (gradedMatrixRep ρ F hF s).range := by
  have : Group.IsSolvable (gradedMatrixRep ρ F hF s).range :=
    Group.isSolvable_of_surjective (gradedMatrixRep ρ F hF s).rangeRestrict_surjective
  exact IsPSolvable.of_isSolvable hp

end GradedAction

/-! ## Lemma 9: a base for the solvable radical -/

section Base

variable {R : Type*} [Group R] {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
  [FiniteDimensional (ZMod 3) W]

/-- **Lemma 9, `R_x = P`.** Assuming [HM16] (`HalasiMaroti`), if `R` is solvable and every
graded piece over `𝔽₃` is semisimple, some `x ∈ D³` has stabilizer exactly `P`. -/
theorem exists_stabilizer_eq_gradedKernel (hHM : HalasiMaroti) [Group.IsSolvable R]
    (ρ : Representation (ZMod 3) R W) (F : ℕ → Submodule (ZMod 3) W)
    (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (s : ℕ)
    (hss : ∀ j : Fin s, IsSemisimpleRepresentation (gradedPieceRep ρ F hF j)) :
    ∃ x : Fin 3 → GradedSpace F s, ∀ r : R,
      (∀ i, gradedRep ρ F hF s r (x i) = x i) ↔ r ∈ gradedKernel ρ F hF s := by
  set b := Module.finBasis (ZMod 3) (GradedSpace F s)
  obtain ⟨x', hx'⟩ := hHM.exists_stabilizer_eq_ker Nat.prime_three (gradedMatrixRep ρ F hF s)
    (isCompletelyReducibleGL_range_gradedMatrixRep ρ F hF s hss)
  refine ⟨fun i => b.equivFun.symm (x' i), fun r => ?_⟩
  rw [← ker_gradedMatrixRep, ← hx' r]
  refine forall_congr' fun i => ?_
  rw [← b.equivFun.injective.eq_iff, ← gradedMatrixRep_mulVec, LinearEquiv.apply_symm_apply]

/-- **Lemma 9** (*Removing the solvable radical*), the base statement `R_(x,y) = 1`. Let `R` be a
finite solvable group acting faithfully on a finite-dimensional `𝔽₃`-space `W` (`ρ`; in the
paper `W = M/3M`, faithful by Lemma 8) and on `𝔽₂^m` (`ψ`; in the paper `M/2M`), with `ψ`
faithful on every odd-order subgroup (Lemma 8). Let `0 = F 0, F 1, …, F s = W` be `R`-invariant
subspaces whose graded pieces `F (j + 1) / F j` are semisimple (e.g. the socle series). Assuming
[HM16, Theorem 1.1] (`HalasiMaroti`), there are `x ∈ D³` for `D = ⊕_{j<s} F (j + 1) / F j` and
`y ∈ (𝔽₂^m)³` whose joint stabilizer in `R` is trivial. -/
theorem exists_trivial_stabilizer_gradedRep (hHM : HalasiMaroti) [Finite R] [Group.IsSolvable R]
    (ρ : Representation (ZMod 3) R W) (hρ : Function.Injective ρ)
    (F : ℕ → Submodule (ZMod 3) W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) {s : ℕ}
    (hF0 : F 0 = ⊥) (hFs : F s = ⊤)
    (hss : ∀ j : Fin s, IsSemisimpleRepresentation (gradedPieceRep ρ F hF j))
    {m : ℕ} (ψ : R →* GL (Fin m) (ZMod 2))
    (hψ : ∀ H : Subgroup R, Odd (Nat.card H) → Function.Injective (ψ.comp H.subtype)) :
    ∃ (x : Fin 3 → GradedSpace F s) (y : Fin 3 → Fin m → ZMod 2), ∀ r : R,
      (∀ i, gradedRep ρ F hF s r (x i) = x i) →
      (∀ i, (ψ r : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ y i = y i) → r = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set b := Module.finBasis (ZMod 3) (GradedSpace F s)
  have hker : (gradedMatrixRep ρ F hF s).ker = gradedKernel ρ F hF s :=
    ker_gradedMatrixRep ρ F hF s
  have hodd : Odd (Nat.card (gradedMatrixRep ρ F hF s).ker) := by
    rw [hker]
    exact odd_natCard_gradedKernel (p := 3) (by norm_num) ρ hρ F hF hF0 hFs
  have hcr2 : IsCompletelyReducibleGL (ψ.comp (gradedMatrixRep ρ F hF s).ker.subtype).range := by
    have : NeZero ((Nat.card (gradedMatrixRep ρ F hF s).ker : ℕ) : ZMod 2) :=
      ⟨by rw [ZMod.natCast_eq_one_iff_odd.mpr hodd]; exact one_ne_zero⟩
    exact isCompletelyReducibleGL_range _
  obtain ⟨x', y, hxy⟩ := hHM.exists_trivial_stabilizer Nat.prime_three Nat.prime_two
    (gradedMatrixRep ρ F hF s) ψ (isCompletelyReducibleGL_range_gradedMatrixRep ρ F hF s hss)
    (hψ _ hodd) hcr2
  refine ⟨fun i => b.equivFun.symm (x' i), y, fun r hrx hry => hxy r (fun i => ?_) hry⟩
  have h := gradedMatrixRep_mulVec ρ F hF s r (b.equivFun.symm (x' i))
  rwa [LinearEquiv.apply_symm_apply, hrx i, LinearEquiv.apply_symm_apply] at h

/-- **Lemma 9**, `R_(x,y) = 1` with representatives: the entries of `x ∈ D³` are given by
representatives `x i j ∈ F (j + 1)` of their classes in `F (j + 1) / F j`, and `r` fixes the class
of `v ∈ F (j + 1)` iff `r v - v ∈ F j`. -/
theorem exists_trivial_stabilizer_filtration (hHM : HalasiMaroti) [Finite R] [Group.IsSolvable R]
    (ρ : Representation (ZMod 3) R W) (hρ : Function.Injective ρ)
    (F : ℕ → Submodule (ZMod 3) W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) {s : ℕ}
    (hF0 : F 0 = ⊥) (hFs : F s = ⊤)
    (hss : ∀ j : Fin s, IsSemisimpleRepresentation (gradedPieceRep ρ F hF j))
    {m : ℕ} (ψ : R →* GL (Fin m) (ZMod 2))
    (hψ : ∀ H : Subgroup R, Odd (Nat.card H) → Function.Injective (ψ.comp H.subtype)) :
    ∃ (x : Fin 3 → Fin s → W) (y : Fin 3 → Fin m → ZMod 2),
      (∀ i (j : Fin s), x i j ∈ F ((j : ℕ) + 1)) ∧
      ∀ r : R, (∀ i (j : Fin s), ρ r (x i j) - x i j ∈ F j) →
        (∀ i, (ψ r : Matrix (Fin m) (Fin m) (ZMod 2)) *ᵥ y i = y i) → r = 1 := by
  obtain ⟨x, y, hxy⟩ :=
    exists_trivial_stabilizer_gradedRep hHM ρ hρ F hF hF0 hFs hss ψ hψ
  choose w hw using fun i (j : Fin s) => Submodule.Quotient.mk_surjective _ (x i j)
  refine ⟨fun i j => (w i j : W), y, fun i j => (w i j).2, fun r hrx hry =>
    hxy r (fun i => funext fun j => ?_) hry⟩
  rw [gradedRep_apply, ← hw i j]
  exact (gradedPieceRep_mk_eq_mk_iff ρ F hF j r (w i j)).mpr (hrx i j)

end Base

/-! ## The socle series -/

section Socle

variable {k : Type*} [Field k] {R : Type*} [Group R] {W : Type*} [AddCommGroup W] [Module k W]

/-- **Semisimple graded pieces from relative complements** (the correspondence theorem). If
`F j ≤ F (j + 1)` and every invariant `X` with `F j ≤ X ≤ F (j + 1)` has an invariant `Y` with
`F j ≤ Y ≤ F (j + 1)`, `X ⊓ Y = F j` and `X ⊔ Y = F (j + 1)`, then the graded piece
`F (j + 1) / F j` is a semisimple representation. -/
theorem isSemisimpleRepresentation_gradedPieceRep_of_relCompl (ρ : Representation k R W)
    (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g)) (j : ℕ)
    (hle : F j ≤ F (j + 1))
    (h : ∀ X : Submodule k W, (∀ g, X ≤ X.comap (ρ g)) → F j ≤ X → X ≤ F (j + 1) →
      ∃ Y : Submodule k W, (∀ g, Y ≤ Y.comap (ρ g)) ∧ F j ≤ Y ∧ Y ≤ F (j + 1) ∧ X ⊓ Y = F j ∧
        X ⊔ Y = F (j + 1)) :
    IsSemisimpleRepresentation (gradedPieceRep ρ F hF j) := by
  set N := (F j).comap (F (j + 1)).subtype
  refine ⟨fun U => ?_⟩
  -- The preimage of `U` in `W`.
  let X : Submodule k W := (U.toSubmodule.comap N.mkQ).map (F (j + 1)).subtype
  have hX : ∀ g, X ≤ X.comap (ρ g) := by
    intro g w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    rw [Submodule.mem_comap]
    refine Submodule.mem_map.mpr ⟨⟨ρ g v, hF (j + 1) g v.2⟩, ?_, rfl⟩
    rw [Submodule.mem_comap] at hv ⊢
    exact U.apply_mem_toSubmodule g hv
  have hjX : F j ≤ X := by
    intro w hw
    refine Submodule.mem_map.mpr ⟨⟨w, hle hw⟩, ?_, rfl⟩
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hw]
    exact U.toSubmodule.zero_mem
  have hXj : X ≤ F (j + 1) := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Submodule.mem_map.mp hw
    exact v.2
  obtain ⟨Y, hYinv, -, hYj, hXY, hXYj⟩ := h X hX hjX hXj
  -- The image of `Y` in the graded piece is the complement.
  let C : Subrepresentation (gradedPieceRep ρ F hF j) :=
    ⟨(Y.comap (F (j + 1)).subtype).map N.mkQ, fun g q hq => by
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hq
      exact Submodule.mem_map.mpr ⟨⟨ρ g v, hF (j + 1) g v.2⟩, hYinv g hv, rfl⟩⟩
  refine ⟨C, ?_⟩
  rw [← Subrepresentation.isCompl_toSubmodule_iff, isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro q hq
    obtain ⟨hqU, hqC⟩ := Submodule.mem_inf.mp hq
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hqC
    have hvX : (v : W) ∈ X := Submodule.mem_map.mpr ⟨v, hqU, rfl⟩
    have hvj : (v : W) ∈ F j := by
      rw [← hXY]
      exact Submodule.mem_inf.mpr ⟨hvX, hv⟩
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hvj
  · rw [eq_top_iff]
    intro q _
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N q
    have hv : (v : W) ∈ X ⊔ Y := by
      rw [hXYj]
      exact v.2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp ha
    have hb' : b ∈ F (j + 1) := hYj hb
    have hvab : v = a' + ⟨b, hb'⟩ := Subtype.ext (by rw [Submodule.coe_add, ← hab]; rfl)
    rw [hvab, Submodule.Quotient.mk_add]
    exact Submodule.add_mem_sup (Submodule.mem_comap.mp ha')
      (Submodule.mem_map.mpr ⟨⟨b, hb'⟩, hb, rfl⟩)

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module k V]

/-- `U` is a minimal invariant subspace strictly containing `B`: for invariant `B`, `U / B` is a
simple submodule of `V / B`. -/
def IsMinimalInvariantOver (ρ : Representation k G V) (B U : Submodule k V) : Prop :=
  (∀ g, U ≤ U.comap (ρ g)) ∧ B < U ∧
    ∀ X : Submodule k V, (∀ g, X ≤ X.comap (ρ g)) → B ≤ X → X ≤ U → X = B ∨ X = U

/-- **Socle.** `T / B = soc(V / B)`: `T` is the sum of `B` and of all invariant subspaces `U`
minimal over `B`, i.e. `T / B` is the sum of all simple submodules of `V / B` (the paper's
"`W_{i+1}/W_i = soc_{𝔽₃R}(W/W_i)`", where "the socle is the sum of all simple submodules"). -/
def IsSocleOver (ρ : Representation k G V) (B T : Submodule k V) : Prop :=
  T = B ⊔ ⨆ U : {U : Submodule k V // IsMinimalInvariantOver ρ B U}, U.1

/-- The socle series: `socleSeries ρ 0 = 0`, and `socleSeries ρ (j + 1) / socleSeries ρ j` is the
socle of `V / socleSeries ρ j`. -/
noncomputable def socleSeries (ρ : Representation k G V) : ℕ → Submodule k V
  | 0 => ⊥
  | j + 1 => socleSeries ρ j ⊔
      ⨆ U : {U : Submodule k V // IsMinimalInvariantOver ρ (socleSeries ρ j) U}, U.1

/-- The socle series starts at `0`. -/
theorem socleSeries_zero (ρ : Representation k G V) : socleSeries ρ 0 = ⊥ :=
  rfl

/-- Each step of the socle series is the socle over the previous term. -/
theorem isSocleOver_socleSeries (ρ : Representation k G V) (j : ℕ) :
    IsSocleOver ρ (socleSeries ρ j) (socleSeries ρ (j + 1)) :=
  rfl

/-- The socle over an invariant subspace is invariant. -/
theorem le_comap_of_isSocleOver (ρ : Representation k G V) {B T : Submodule k V}
    (hB : ∀ g, B ≤ B.comap (ρ g)) (hT : IsSocleOver ρ B T) : ∀ g, T ≤ T.comap (ρ g) := by
  rw [hT]
  refine le_comap_sup_of_le_comap hB fun g => iSup_le fun U => (U.2.1 g).trans ?_
  exact Submodule.comap_mono
    (le_iSup (fun U : {U : Submodule k V // IsMinimalInvariantOver ρ B U} => U.1) U)

/-- **The socle is semisimple**, in the form of relative complements: if `T / B` is the socle of
`V / B`, every invariant `X` with `B ≤ X ≤ T` has an invariant relative complement in `[B, T]`. -/
theorem exists_relCompl_of_isSocleOver [IsNoetherian k V] (ρ : Representation k G V)
    {B T : Submodule k V} (hB : ∀ g, B ≤ B.comap (ρ g)) (hT : IsSocleOver ρ B T)
    (X : Submodule k V) (hX : ∀ g, X ≤ X.comap (ρ g)) (hBX : B ≤ X) (hXT : X ≤ T) :
    ∃ Y : Submodule k V, (∀ g, Y ≤ Y.comap (ρ g)) ∧ B ≤ Y ∧ Y ≤ T ∧ X ⊓ Y = B ∧ X ⊔ Y = T := by
  refine exists_relCompl_of_le_iSup ρ
    (fun U : {U : Submodule k V // IsMinimalInvariantOver ρ B U} => U.1) hB
    (fun U => U.2.1) (fun U => U.2.2.1.le) (fun U => ?_) hT.le ?_ X hX hBX hXT
  · rw [hT]
    exact le_sup_of_le_right
      (le_iSup (fun U : {U : Submodule k V // IsMinimalInvariantOver ρ B U} => U.1) U)
  · intro U X hX hBX hXU
    rcases U.2.2.2 X hX hBX hXU with rfl | rfl
    · exact ⟨U.1, U.2.1, U.2.2.1.le, le_rfl, inf_eq_left.mpr U.2.2.1.le,
        sup_eq_right.mpr U.2.2.1.le⟩
    · exact ⟨B, hB, le_rfl, U.2.2.1.le, inf_eq_right.mpr U.2.2.1.le,
        sup_eq_left.mpr U.2.2.1.le⟩

/-- Every term of a socle series starting at `0` is invariant. -/
theorem le_comap_of_socle_series (ρ : Representation k G V) {F : ℕ → Submodule k V}
    (hF0 : F 0 = ⊥) (hsoc : ∀ j, IsSocleOver ρ (F j) (F (j + 1))) :
    ∀ j g, F j ≤ (F j).comap (ρ g) := by
  intro j
  induction j with
  | zero =>
    intro g
    rw [hF0]
    exact bot_le
  | succ j ih => exact le_comap_of_isSocleOver ρ ih (hsoc j)

/-- **The socle series reaches `V` within `dim V` steps** (the paper: "Each nonzero quotient
contains a simple submodule, so `W_s = W` for some `s ≤ d`"). Each step is `⊤` or strictly larger
than the previous one; this does not use `F 0 = ⊥`. -/
theorem socle_series_finrank_eq_top [FiniteDimensional k V] (ρ : Representation k G V)
    {F : ℕ → Submodule k V} (hsoc : ∀ j, IsSocleOver ρ (F j) (F (j + 1))) :
    F (Module.finrank k V) = ⊤ := by
  have hmono : ∀ j, F j ≤ F (j + 1) := fun j => by
    rw [hsoc j]
    exact le_sup_left
  -- A proper term is strictly below the next one.
  have hlt : ∀ j, F j ≠ ⊤ → F j < F (j + 1) := by
    intro j hj
    let S : Set (Submodule k V) := {U | (∀ g, U ≤ U.comap (ρ g)) ∧ F j < U}
    have htopS : ⊤ ∈ S := ⟨fun g => by rw [Submodule.comap_top], lt_top_iff_ne_top.mpr hj⟩
    obtain ⟨U, ⟨hUinv, hjU⟩, hmin⟩ :=
      (wellFounded_lt (α := Submodule k V)).has_min S ⟨⊤, htopS⟩
    have hU : IsMinimalInvariantOver ρ (F j) U := by
      refine ⟨hUinv, hjU, fun X hX hjX hXU => ?_⟩
      rcases hjX.lt_or_eq with hjX | hjX
      · exact Or.inr (by_contra fun hne => hmin X ⟨hX, hjX⟩ (lt_of_le_of_ne hXU hne))
      · exact Or.inl hjX.symm
    refine lt_of_lt_of_le hjU ?_
    rw [hsoc j]
    exact le_sup_of_le_right
      (le_iSup (fun U : {U : Submodule k V // IsMinimalInvariantOver ρ (F j) U} => U.1) ⟨U, hU⟩)
  have key : ∀ j, F j = ⊤ ∨ j ≤ Module.finrank k (F j) := by
    intro j
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      rcases ih with h | h
      · exact Or.inl (top_le_iff.mp (h ▸ hmono j))
      · by_cases htop : F j = ⊤
        · exact Or.inl (top_le_iff.mp (htop ▸ hmono j))
        · exact Or.inr (lt_of_le_of_lt h (Submodule.finrank_lt_finrank_of_lt (hlt j htop)))
  rcases key (Module.finrank k V) with h | h
  · exact h
  · exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)

end Socle

/-- **Semisimple graded pieces of the socle series**: with `F (j + 1) / F j` the socle of
`W / F j`, every graded piece is a semisimple representation. -/
theorem isSemisimpleRepresentation_gradedPieceRep_of_isSocleOver {k : Type*} [Field k]
    {R : Type*} [Group R] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k R W) (F : ℕ → Submodule k W) (hF : ∀ j g, F j ≤ (F j).comap (ρ g))
    (hsoc : ∀ j, IsSocleOver ρ (F j) (F (j + 1))) (j : ℕ) :
    IsSemisimpleRepresentation (gradedPieceRep ρ F hF j) :=
  isSemisimpleRepresentation_gradedPieceRep_of_relCompl ρ F hF j
    (by rw [hsoc j]; exact le_sup_left)
    fun X hX hjX hXj => exists_relCompl_of_isSocleOver ρ (hF j) (hsoc j) X hX hjX hXj

/-! ## Dimension of `D` -/

section Dimension

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- `dim (F (j + 1) / F j) + dim F j = dim F (j + 1)` when `F j ≤ F (j + 1)`. -/
theorem finrank_gradedPiece_add (F : ℕ → Submodule k W) (j : ℕ) (hle : F j ≤ F (j + 1)) :
    Module.finrank k (GradedPiece F j) + Module.finrank k (F j) =
      Module.finrank k (F (j + 1)) := by
  rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, Submodule.finrank_quotient_add_finrank]

/-- **Dimension of `D`.** For an increasing sequence, `dim D + dim F 0 = dim F s`; for a
filtration from `0` to `W`, `dim D = dim W` (so `|D| = 3^d` in Lemma 9). -/
theorem finrank_gradedSpace_add (F : ℕ → Submodule k W) (hmono : ∀ j, F j ≤ F (j + 1))
    (s : ℕ) :
    Module.finrank k (GradedSpace F s) + Module.finrank k (F 0) = Module.finrank k (F s) := by
  rw [Module.finrank_pi_fintype]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc, add_right_comm]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, add_comm, finrank_gradedPiece_add F s (hmono s)]

end Dimension

/-! ## Integral matrices -/

section Integral

variable {d : ℕ}

/-- Reduction modulo `p` of a subgroup `R ≤ GL(d, ℤ)`, as a homomorphism `R →* GL(d, ℤ/p)`. -/
noncomputable def reductionGL (R : Subgroup (GL (Fin d) ℤ)) (p : ℕ) : R →* GL (Fin d) (ZMod p) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod p))).comp R.subtype

/-- `reductionGL R p g` is the entrywise reduction of `g` modulo `p`. -/
theorem reductionGL_val (R : Subgroup (GL (Fin d) ℤ)) (p : ℕ) (g : R) :
    (reductionGL R p g : Matrix (Fin d) (Fin d) (ZMod p)) =
      (g : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod p)) := by
  ext i j
  simp [reductionGL, Matrix.GeneralLinearGroup.map_apply]

/-- **Lemma 8 (modulo 3)** for the reduction representation: a finite `R ≤ GL(d, ℤ)` acts
faithfully on `(ℤ/3)^d`. -/
theorem injective_glRep_reductionGL_three (R : Subgroup (GL (Fin d) ℤ)) [Finite R] :
    Function.Injective (glRep (reductionGL R 3)) := by
  intro a b hab
  apply injective_map_zmod_three R
  change (a : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod 3)) =
    (b : GL (Fin d) ℤ).1.map (Int.castRingHom (ZMod 3))
  rw [← reductionGL_val, ← reductionGL_val]
  ext i j
  have h := congrFun (LinearMap.congr_fun hab (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using h

/-- **Lemma 8 (modulo 2)** in the form used by Lemma 9: reduction modulo 2 is faithful on every
odd-order subgroup of a finite `R ≤ GL(d, ℤ)`. -/
theorem injective_reductionGL_two_comp_subtype (R : Subgroup (GL (Fin d) ℤ)) [Finite R]
    (H : Subgroup R) (hH : Odd (Nat.card H)) :
    Function.Injective ((reductionGL R 2).comp H.subtype) := by
  let H' : Subgroup (GL (Fin d) ℤ) := H.map R.subtype
  have hcard : Nat.card H' = Nat.card H := Subgroup.card_map_of_injective R.subtype_injective
  have : Finite H' :=
    Finite.of_injective (fun x : H' => (⟨x.1, Subgroup.map_subtype_le H x.2⟩ : R))
      fun a b hab => by
        have h := congrArg Subtype.val hab
        exact Subtype.ext h
  have hinj := injective_map_zmod_two H' (by rw [hcard]; exact hH)
  intro a b hab
  have hab' := congrArg (fun u : GL (Fin d) (ZMod 2) => (u : Matrix (Fin d) (Fin d) (ZMod 2))) hab
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, reductionGL_val] at hab'
  have h := congrArg Subtype.val (@hinj ⟨((a : R) : GL (Fin d) ℤ), Subgroup.mem_map_of_mem _ a.2⟩
    ⟨((b : R) : GL (Fin d) ℤ), Subgroup.mem_map_of_mem _ b.2⟩ hab')
  exact Subtype.ext (Subtype.ext h)

/-- **Lemma 9** (*Removing the solvable radical*) for a finite solvable `R ≤ GL(d, ℤ)` (in the
paper, the solvable radical of `G ≤ GL(M) ∩ O(Q)`) and a socle series `F` of
`W = M/3M = (ℤ/3)^d` (`F 0 = 0`, `F (j + 1) / F j = soc(W / F j)`). Assuming [HM16, Theorem 1.1]
(`HalasiMaroti`), there are representatives `x i j ∈ F (j + 1)` (`i < 3`, `j < d`) of a tuple
`x ∈ D³`, `D = ⊕_{j<d} F (j + 1) / F j`, and `y ∈ ((ℤ/2)^d)³`, such that every `g ∈ R` fixing each
class `x i j + F j` and each `y i` (acting by reduction of `g` modulo 3 and modulo 2) is the
identity: `R_(x,y) = 1`. -/
theorem exists_trivial_stabilizer_int (hHM : HalasiMaroti) (R : Subgroup (GL (Fin d) ℤ))
    [Finite R] [Group.IsSolvable R] (F : ℕ → Submodule (ZMod 3) (Fin d → ZMod 3))
    (hF0 : F 0 = ⊥) (hsoc : ∀ j, IsSocleOver (glRep (reductionGL R 3)) (F j) (F (j + 1))) :
    ∃ (x : Fin 3 → Fin d → Fin d → ZMod 3) (y : Fin 3 → Fin d → ZMod 2),
      (∀ i (j : Fin d), x i j ∈ F ((j : ℕ) + 1)) ∧
      ∀ g ∈ R, (∀ i (j : Fin d), g.1.map (Int.castRingHom (ZMod 3)) *ᵥ x i j - x i j ∈ F j) →
        (∀ i, g.1.map (Int.castRingHom (ZMod 2)) *ᵥ y i = y i) → g = 1 := by
  have hF := le_comap_of_socle_series (glRep (reductionGL R 3)) hF0 hsoc
  have hFd : F d = ⊤ := by
    have := socle_series_finrank_eq_top (glRep (reductionGL R 3)) hsoc
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨x, y, hx, hxy⟩ := exists_trivial_stabilizer_filtration hHM (glRep (reductionGL R 3))
    (injective_glRep_reductionGL_three R) F hF hF0 hFd
    (fun j => isSemisimpleRepresentation_gradedPieceRep_of_isSocleOver _ F hF hsoc j)
    (reductionGL R 2) (injective_reductionGL_two_comp_subtype R)
  refine ⟨x, y, hx, fun g hg hgx hgy => ?_⟩
  have := hxy ⟨g, hg⟩ (fun i j => by rw [glRep_apply, reductionGL_val]; exact hgx i j)
    (fun i => by rw [reductionGL_val]; exact hgy i)
  exact congrArg Subtype.val this

/-- **Lemma 9** for the socle series `socleSeries` of `(ℤ/3)^d` under a finite solvable
`R ≤ GL(d, ℤ)`, assuming [HM16, Theorem 1.1]: `R_(x,y) = 1` for some `x ∈ D³`, given by
representatives, and `y ∈ ((ℤ/2)^d)³`. -/
theorem exists_trivial_stabilizer_socleSeries (hHM : HalasiMaroti) (R : Subgroup (GL (Fin d) ℤ))
    [Finite R] [Group.IsSolvable R] :
    ∃ (x : Fin 3 → Fin d → Fin d → ZMod 3) (y : Fin 3 → Fin d → ZMod 2),
      (∀ i (j : Fin d), x i j ∈ socleSeries (glRep (reductionGL R 3)) ((j : ℕ) + 1)) ∧
      ∀ g ∈ R, (∀ i (j : Fin d), g.1.map (Int.castRingHom (ZMod 3)) *ᵥ x i j - x i j ∈
          socleSeries (glRep (reductionGL R 3)) j) →
        (∀ i, g.1.map (Int.castRingHom (ZMod 2)) *ᵥ y i = y i) → g = 1 :=
  exists_trivial_stabilizer_int hHM R _ (socleSeries_zero _) (isSocleOver_socleSeries _)

end Integral

end SingleExponentialLIP
