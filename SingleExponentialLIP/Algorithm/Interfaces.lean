import SingleExponentialLIP.Algorithm.Cosets

/-!
# Interfaces for the paper's own group algorithms

The recursion of `Shell_D` and Algorithm 1.1 uses two of the paper's own results as black boxes:
Corollary 1 (filtering a compact coset by point records) and Lemma 16 (a balanced subspace with a
small orbit). They are not cited results: both are proved in the paper, Corollary 1 from Lemmas 10
and 11 and [SW19], Lemma 16 from Lemmas 10 and 12–15. This module fixes their Level-F interfaces,
so that the rest of the algorithm can be built and proved correct against them; the
implementations discharge them later. Neither is a hypothesis of the final theorem.

The specifications are stated at the matrix level, without a realization:

* `CosetF.maps C`: the images of the basis `C.src` under the elements `a ∘ g` of the coset.
* `linApplyF src m x`: the image of `x ∈ ⟨src⟩` under the linear map sending `src i ↦ m i`.
* Records are colored ordered tuples `(c, [x₁, …, x_k])`; `RecordsMatch src m X Y` says that the
  map carries the record set `X` onto `Y` (as sets).
-/

namespace SingleExponentialLIP.Algorithm

open Submodule
open scoped Matrix

variable {n n' : ℕ}

/-- The images of the basis vectors under the elements of a compact coset. -/
def CosetF.maps (C : CosetF n n') : Set (Fin C.d → Vec n') :=
  {m | ∃ g ∈ C.group, m = C.image g}

/-- The image of `x` under the linear map sending `src i` to `m i`, if `x` lies in the span of
`src` (`coordsIn` solves for the coordinates exactly). -/
def linApplyF {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n') (x : Vec n) : Option (Vec n') :=
  (coordsIn src x).map fun c => ∑ i, c i • m i

/-- A colored ordered tuple of vectors. -/
abbrev Record (n : ℕ) := ℕ × List (Vec n)

/-- The image of a record set under the linear map sending `src i` to `m i`, if every vector lies
in the span of `src`. -/
def mapRecordsF {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n') :
    List (Record n) → Option (List (Record n'))
  | [] => some []
  | r :: rs => do
    let t ← r.2.mapM (linApplyF src m)
    let ts ← mapRecordsF src m rs
    pure ((r.1, t) :: ts)

/-- The map sending `src i` to `m i` carries the record set `X` onto `Y`. -/
def RecordsMatch {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n') (X : List (Record n))
    (Y : List (Record n')) : Prop :=
  ∃ X', mapRecordsF src m X = some X' ∧ X'.toFinset = Y.toFinset

/-- **Corollary 1** (filtering by point records), as an interface: for a valid compact coset `C`
and record sets `X` (source, in the span of `C.src`) and `Y` (target), either no element of the
coset carries `X` onto `Y` and the result is `none`, or the result is a representative and
generators over the same basis whose coset consists exactly of the elements carrying `X` onto
`Y`. -/
structure PointFilter where
  /-- The filtered coset: new representative images and generators, or `none`. -/
  run : ∀ {n n' : ℕ}, Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n') (Fin n') ℚ →
    (C : CosetF n n') → List (Record n) → List (Record n') →
      Option ((Fin C.d → Vec n') × List (GL (Fin C.d) ℤ))
  /-- Its specification. -/
  spec : ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (C : CosetF n n') (X : List (Record n)) (Y : List (Record n')),
    C.Valid G G' → (C.gram G).PosDef →
    (∀ r ∈ X, ∀ x ∈ r.2, x ∈ span ℚ (Set.range C.src)) →
    (run G G' C X Y = none ↔ ∀ m ∈ C.maps, ¬ RecordsMatch C.src m X Y) ∧
    ∀ r gs, run G G' C X Y = some (r, gs) →
      (C.withRep r gs).Valid G G' ∧
        ∀ m, m ∈ (C.withRep r gs).maps ↔ m ∈ C.maps ∧ RecordsMatch C.src m X Y

/-- **Lemma 16** (a balanced subspace with a small orbit), as an interface: for a finite group of
`Q`-isometries of `ℤ^w` (`w ≥ 2`), given by generators, a subgroup `H` (generators), a left
transversal `R` of `H` with at most `2^{c w}` elements, and a basis of a rational `H`-invariant
subspace `S` with `w/3 ≤ dim S ≤ 2w/3`. -/
structure BalancedSplit where
  /-- The constant in the index bound `2^{c w}`. -/
  c : ℕ
  /-- Generators of `H`, the transversal, and a basis of `S`. -/
  run : ∀ {w : ℕ}, Matrix (Fin w) (Fin w) ℚ → List (GL (Fin w) ℤ) →
    List (GL (Fin w) ℤ) × List (GL (Fin w) ℤ) × List (Vec w)
  /-- Its specification. -/
  spec : ∀ {w : ℕ} (Q : Matrix (Fin w) (Fin w) ℚ) (S : List (GL (Fin w) ℤ)), Q.PosDef →
    (∀ g ∈ S, IsQIsometry Q g) → 2 ≤ w →
    let out := run Q S
    (∀ h ∈ out.1, h ∈ Subgroup.closure {x | x ∈ S}) ∧
      (∀ t ∈ out.2.1, t ∈ Subgroup.closure {x | x ∈ S}) ∧
      (∀ g ∈ Subgroup.closure {x | x ∈ S}, ∃ t ∈ out.2.1,
        t⁻¹ * g ∈ Subgroup.closure {x | x ∈ out.1}) ∧
      out.2.1.length ≤ 2 ^ (c * w) ∧
      LinearIndependent ℚ out.2.2.get ∧
      (∀ h ∈ out.1, ∀ s ∈ out.2.2, ratMat h.1 *ᵥ s ∈ span ℚ {x | x ∈ out.2.2}) ∧
      w ≤ 3 * out.2.2.length ∧ 3 * out.2.2.length ≤ 2 * w

end SingleExponentialLIP.Algorithm
