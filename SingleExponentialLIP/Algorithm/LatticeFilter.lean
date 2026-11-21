import SingleExponentialLIP.Algorithm.Interfaces
import SingleExponentialLIP.Algorithm.ShellChainF

/-!
# Level F: filtering by a lattice (Theorem 2) and lifting through a shortest span (Lemma 3)

**Theorem 2** of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* (Filtering by a lattice) computes, for a compact coset `aG` and full-rank lattices
`K ⊂ V`, `K' ⊂ V'` given by bases, the compact coset `{u ∈ aG : uK = K'}`. Its proof reduces the
lattice condition to points through the Voronoi-relevant vectors, `uK = K' ⟺ uV(K) = V(K')`
(`SingleExponentialLIP.carries_iff_carries_relevant`), computes `V(K)` and `V(K')` with the
Voronoi algorithm [MV13] on an integer realization of the Gram matrix, and applies Corollary 1
"with one color and one vector per tuple".

**Lemma 3** (Lifting through a shortest span) is the lattice step of the backward pass of
Algorithm 1.1: for `X = X(K)`, `V = V(K) = ⟨X⟩` and `J = π_{V⊥} K` (primes on the target side),
`Iso(K, K') = Filter(Iso(X, X') ⊕ Iso(J, J'); K, K')`
(`SingleExponentialLIP.mem_latticeTransporter_iff`). The source group of the product preserves
the reference lattice `ℤX ⊕ J`, and Theorem 2 is applied to the product when both factors are
nonempty.

This module makes both steps executable (Level F) and proves them correct against the Layer-2
transporters, for every implementation of Corollary 1 (`PointFilter`) and every Voronoi oracle
(`VoronoiOracle`).

## Main definitions

* `singletonRecords L`: the one-color singleton records `(0, [x])` for `x ∈ L`.
* `relevantOf O G B`: the relevant vectors of `latticeOf b B`, computed by `relevantF` on the
  integer realization `gramRealize (gramOf G B)` (`image_realize_relevantOf`).
* `latticeFilterF F O G G' C B B'` (**Theorem 2**): `F.run` on the singleton records of the
  relevant vectors of the two lattices; the result is a coset over the basis of `C`.
* `CosetF.OptRealizes G G' b b' o T`: an optional compact coset realizes `T` (`none` for `T = ∅`,
  otherwise a valid coset realizing `T`).
* `liftF F O G G' o₁ o₂ B B'` (**Lemma 3**): the orthogonal product of the factor cosets, filtered
  by `latticeOf b B` onto `latticeOf b' B'`; `none` if a factor is empty.

## Main results

* Corollary 1, realized (`PointFilter.run_eq_none_iff_of_realizes`,
  `PointFilter.realizes_of_run_eq_some`): if, for every isometry `u` of the realized set `T` and
  its images `m` of the basis, the record test is equivalent to a property `P u`, then the point
  filter returns `none` iff no `u ∈ T` has `P u`, and otherwise a valid coset realizing
  `{u ∈ T | P u}`.
* `recordsMatch_relevantOf_iff`: for an isometry `u` of `⟨K⟩` onto `⟨K'⟩` with images `m` of
  `src`, the singleton records of the relevant vectors match exactly when `u` carries `K` onto
  `K'`.
* **Theorem 2** (`latticeFilterF_eq_none_iff`, `latticeFilterF_eq_some`,
  `optRealizes_latticeFilterF`): for a valid `C` realizing `T ⊆ Iso(V, V')` with
  `V = ⟨latticeOf b B⟩` and `V' = ⟨latticeOf b' B'⟩`, the result is `none` iff no `u ∈ T` carries
  `latticeOf b B` onto `latticeOf b' B'`, and otherwise a valid coset realizing
  `{u ∈ T | u.Carries (latticeOf b B) (latticeOf b' B')}`.
* **Lemma 3** (`optRealizes_liftF`, `liftF_eq_none_iff`, `liftF_eq_some`): if `o₁` realizes
  `Iso(X, X')` (`pointTransporter`) and `o₂` realizes `Iso(J, J')` (`latticeTransporter`), then
  `liftF` realizes `Iso(K, K')`; in particular it is `none` exactly when `Iso(K, K') = ∅`, and an
  empty factor gives `none`.

## Hypotheses and notes

* The interface of Corollary 1 needs the source records in the rational span of `C.src`. This is
  derived from the real span condition `⟨latticeOf b B⟩ = ⟨realize b ∘ C.src⟩`: a rational vector
  whose realization lies in the real span of realized rational vectors lies in their rational span
  (`mem_span_rat_of_realize_mem_span`, for an independent realization `b`). No hypothesis on
  `C.src` beyond the real spans is added.
* Local finiteness of `latticeOf b B` and `latticeOf b' B'` (needed for `ℤV(K) = K`) is a
  hypothesis `hK`, `hK'`, for every proof of it; it is discharged, for instance, by
  `locallyFinite_latticeOf_of_gram hb B` or `locallyFinite_latticeOf hQ hbQ B`.
* No rank or signature hypotheses are needed: Lemma 3 is an equality of sets for all `K`, `K'`.
* Costs and heights (the coefficient bound of Theorem 2's proof) are not treated here.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### One-color singleton records -/

section Records

/-- The one-color singleton records `(0, [x])` of a list of vectors: Theorem 2 applies
Corollary 1 "with one color and one vector per tuple". -/
def singletonRecords (L : List (Vec n)) : List (Record n) :=
  L.map fun x => (0, [x])

/-- `(0, [x])` is a record of `singletonRecords L` exactly when `x ∈ L`. -/
theorem mk_mem_singletonRecords {L : List (Vec n)} {x : Vec n} :
    ((0, [x]) : Record n) ∈ singletonRecords L ↔ x ∈ L := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
    have hyx' : y = x := by
      injection hyx with _ h2
      injection h2
    exact hyx' ▸ hy
  · intro hx
    exact List.mem_map.2 ⟨x, hx, rfl⟩

/-- Two lists of singleton records agree as `Finset`s exactly when the vector lists agree as
sets. -/
theorem toFinset_singletonRecords_eq_iff {L₁ L₂ : List (Vec n)} :
    (singletonRecords L₁).toFinset = (singletonRecords L₂).toFinset ↔
      {x | x ∈ L₁} = {x | x ∈ L₂} := by
  rw [Finset.ext_iff, Set.ext_iff]
  constructor
  · intro h x
    have h1 := h ((0, [x]) : Record n)
    rw [List.mem_toFinset, List.mem_toFinset, mk_mem_singletonRecords,
      mk_mem_singletonRecords] at h1
    exact h1
  · intro h r
    rw [List.mem_toFinset, List.mem_toFinset]
    constructor
    · intro hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact mk_mem_singletonRecords.2 ((h x).1 hx)
    · intro hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact mk_mem_singletonRecords.2 ((h x).2 hx)

/-- The vectors of singleton records lie in a submodule when the listed vectors do. -/
theorem mem_of_mem_singletonRecords {L : List (Vec n)} {S : Submodule ℚ (Vec n)}
    (hL : ∀ x ∈ L, x ∈ S) : ∀ r ∈ singletonRecords L, ∀ x ∈ r.2, x ∈ S := by
  intro r hr x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  have hxy : x = y := List.mem_singleton.1 hx
  rw [hxy]
  exact hL y hy

/-- `mapRecordsF` on singleton records maps each vector by `linApplyF`. -/
theorem mapRecordsF_singletonRecords {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n')
    (f : Vec n → Vec n') {L : List (Vec n)} (hL : ∀ x ∈ L, linApplyF src m x = some (f x)) :
    mapRecordsF src m (singletonRecords L) = some (singletonRecords (L.map f)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := hL x List.mem_cons_self
    have hxs := ih fun y hy => hL y (List.mem_cons_of_mem x hy)
    unfold singletonRecords at hxs ⊢
    simp only [List.map_cons, mapRecordsF, List.mapM_cons, List.mapM_nil, hx, hxs]
    rfl

/-- `linApplyF` succeeds on the rational span of `src`. -/
theorem isSome_linApplyF {d : ℕ} {src : Fin d → Vec n} (m : Fin d → Vec n') {x : Vec n}
    (hx : x ∈ span ℚ (Set.range src)) : (linApplyF src m x).isSome := by
  unfold linApplyF
  rcases h : coordsIn src x with _ | c
  · exact absurd ((mem_span_range_iff_exists_fun ℚ).1 hx) (coordsIn_eq_none_iff.1 h)
  · rfl

end Records

/-! ### The executable procedures -/

section Procedures

/-- The relevant vectors `V(K)` of `K = latticeOf b B` (Lemma 2 and the proof of Theorem 2):
`relevantF` on the integer realization `gramRealize (gramOf G B)` of the Gram matrix of `B`. -/
def relevantOf (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) :
    List (Vec n) :=
  relevantF O G B (gramRealize (gramOf G B)).M

/-- **Theorem 2** (Filtering by a lattice): the elements of the compact coset `C` carrying
`latticeOf b B` onto `latticeOf b' B'`, computed by Corollary 1 (`F`) on the relevant vectors of
the two lattices, with one color and one vector per tuple. The result is a coset over the basis of
`C`, or `none`. -/
def latticeFilterF (F : PointFilter) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (B : List (Vec n)) (B' : List (Vec n')) :
    Option (CosetF n n') :=
  (F.run G G' C (singletonRecords (relevantOf O G B))
      (singletonRecords (relevantOf O G' B'))).map fun p => C.withRep p.1 p.2

/-- **Lemma 3** (Lifting through a shortest span), the lattice step of the backward pass of
Algorithm 1.1: `Iso(K, K') = Filter(Iso(X, X') ⊕ Iso(J, J'); K, K')`. From the coset `o₁` of the
finite call `Iso(X, X')` and the coset `o₂` of the lattice call `Iso(J, J')`, form the orthogonal
product (reference lattice `ℤX ⊕ J`) and filter it by `latticeOf b B` onto `latticeOf b' B'`
(Theorem 2). An empty factor gives the empty coset. -/
def liftF (F : PointFilter) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (o₁ o₂ : Option (CosetF n n')) (B : List (Vec n))
    (B' : List (Vec n')) : Option (CosetF n n') :=
  o₁.bind fun C₁ => o₂.bind fun C₂ => latticeFilterF F O G G' (C₁.prod C₂) B B'

/-- `liftF` with an empty finite factor. -/
@[simp]
theorem liftF_none_left (F : PointFilter) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (o₂ : Option (CosetF n n')) (B : List (Vec n))
    (B' : List (Vec n')) : liftF F O G G' none o₂ B B' = none :=
  rfl

/-- `liftF` with an empty lattice factor. -/
@[simp]
theorem liftF_none_right (F : PointFilter) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (o₁ : Option (CosetF n n')) (B : List (Vec n))
    (B' : List (Vec n')) : liftF F O G G' o₁ none B B' = none := by
  cases o₁ <;> rfl

/-- `liftF` with two nonempty factors is Theorem 2 on their orthogonal product. -/
@[simp]
theorem liftF_some_some (F : PointFilter) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C₁ C₂ : CosetF n n') (B : List (Vec n))
    (B' : List (Vec n')) :
    liftF F O G G' (some C₁) (some C₂) B B' = latticeFilterF F O G G' (C₁.prod C₂) B B' :=
  rfl

end Procedures

/-! ### Realized records and relevant vectors -/

section RealizedRecords

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The image computed by `linApplyF` realizes the image of the realized vector under an
isometry `u` sending the realized `src i` to the realized `m i`. -/
theorem realize_linApplyF {V V' : Submodule ℝ E} (u : SubIso V V') {d : ℕ}
    {src : Fin d → Vec n} {m : Fin d → Vec n'}
    (hu : ∀ i, u (realize b (src i)) = realize b' (m i)) {x : Vec n} {y : Vec n'}
    (h : linApplyF src m x = some y) : realize b' y = u (realize b x) := by
  unfold linApplyF at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [← sum_smul_of_coordsIn_eq_some hc, realize_sum_smul, realize_sum_smul,
    ← SubIso.coe_toLinearMap, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, SubIso.coe_toLinearMap, hu]

/-- A rational vector whose realization lies in the real span of realized rational vectors lies
in their rational span (for an independent realization `b` and independent `src`). -/
theorem mem_span_rat_of_realize_mem_span (hbli : LinearIndependent ℝ b) {d : ℕ}
    {src : Fin d → Vec n} (hsrc : LinearIndependent ℚ src) {x : Vec n}
    (hx : realize b x ∈ span ℝ (Set.range fun i => realize b (src i))) :
    x ∈ span ℚ (Set.range src) := by
  by_contra h
  have hli := linearIndependent_realize_of_li hbli (hsrc.finCons h)
  have heq : (fun k => realize b ((Fin.cons x src : Fin (d + 1) → Vec n) k)) =
      Fin.cons (realize b x) fun i => realize b (src i) :=
    Fin.comp_cons (realize b) x src
  rw [heq] at hli
  exact (linearIndependent_finCons.1 hli).2 hx

/-- **The relevant vectors, realized** (Lemma 2): `relevantOf O G B` realizes exactly the relevant
vectors of `latticeOf b B`. -/
theorem image_realize_relevantOf (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) :
    realize b '' {x | x ∈ relevantOf O G B} = {v | IsRelevant (latticeOf b B) v} := by
  obtain ⟨hs, hM⟩ := gramRealize_gramOf_spec hb hbli hB
  exact image_realize_relevantF O hb hbli hB hs hM

/-- The relevant vectors of `latticeOf b B` lie in the rational span of `src` when the real span of
the lattice lies in the real span of the realized `src`. -/
theorem mem_span_rat_of_mem_relevantOf (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} {d : ℕ} {src : Fin d → Vec n}
    (hsrc : LinearIndependent ℚ src)
    (hspan : latticeSpan (latticeOf b B) ≤ span ℝ (Set.range fun i => realize b (src i)))
    {x : Vec n} (hx : x ∈ relevantOf O G B) : x ∈ span ℚ (Set.range src) := by
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
  show combF B _ ∈ _
  unfold combF
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact mem_span_rat_of_realize_mem_span hbli hsrc
    (hspan (subset_span (realize_mem_latticeOf b (List.getElem_mem i.2))))

/-- **Matching singleton records, realized.** For an isometry `u` sending the realized `src i` to
the realized `m i` and a source list in the rational span of `src`, the singleton records match
under `m` exactly when `u` carries the realized source list onto the realized target list. -/
theorem recordsMatch_singletonRecords_iff {V V' : Submodule ℝ E} (u : SubIso V V')
    (hb'li : LinearIndependent ℝ b') {d : ℕ} {src : Fin d → Vec n} {m : Fin d → Vec n'}
    (hu : ∀ i, u (realize b (src i)) = realize b' (m i)) {R : List (Vec n)}
    {R' : List (Vec n')} (hR : ∀ x ∈ R, x ∈ span ℚ (Set.range src)) :
    RecordsMatch src m (singletonRecords R) (singletonRecords R') ↔
      u '' (realize b '' {x | x ∈ R}) = realize b' '' {y | y ∈ R'} := by
  set f : Vec n → Vec n' := fun x => (linApplyF src m x).getD 0 with hf
  have hfx : ∀ x ∈ R, linApplyF src m x = some (f x) := by
    intro x hx
    have hs := isSome_linApplyF m (hR x hx)
    simp only [hf]
    rcases h : linApplyF src m x with _ | y
    · rw [h] at hs
      cases hs
    · rfl
  have hreal : ∀ x ∈ R, realize b' (f x) = u (realize b x) := fun x hx =>
    realize_linApplyF u hu (hfx x hx)
  have himg : u '' (realize b '' {x | x ∈ R}) = realize b' '' {y | y ∈ R.map f} := by
    rw [Set.image_image]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, List.mem_map_of_mem hx, hreal x hx⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, (hreal x hx).symm⟩
  unfold RecordsMatch
  rw [mapRecordsF_singletonRecords src m f hfx, himg]
  constructor
  · rintro ⟨X', hX', hX'eq⟩
    cases hX'
    exact congrArg _ (toFinset_singletonRecords_eq_iff.1 hX'eq)
  · intro h
    exact ⟨_, rfl, toFinset_singletonRecords_eq_iff.2
      ((Set.image_injective.2 (realize_injective hb'li)) h)⟩

/-- **Theorem 2, the record test.** Let `u : V → V'` be an isometry of `V = ⟨K⟩` onto
`V' = ⟨K'⟩`, `K = latticeOf b B`, `K' = latticeOf b' B'`, with images `m` of `src` (realized:
`u (realize b (src i)) = realize b' (m i)`), where the real span of `K` lies in that of the
realized `src`. The singleton records of the relevant vectors of `K` and `K'` match under `m`
exactly when `u` carries `K` onto `K'`. -/
theorem recordsMatch_relevantOf_iff (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hK : LocallyFinite (latticeOf b B)) (hK' : LocallyFinite (latticeOf b' B')) {d : ℕ}
    {src : Fin d → Vec n} (hsrc : LinearIndependent ℚ src)
    (hspan : latticeSpan (latticeOf b B) ≤ span ℝ (Set.range fun i => realize b (src i)))
    {V V' : Submodule ℝ E} (hV : V = latticeSpan (latticeOf b B))
    (hV' : V' = latticeSpan (latticeOf b' B')) (u : SubIso V V') {m : Fin d → Vec n'}
    (hu : ∀ i, u (realize b (src i)) = realize b' (m i)) :
    RecordsMatch src m (singletonRecords (relevantOf O G B))
        (singletonRecords (relevantOf O G' B')) ↔
      u.Carries (latticeOf b B) (latticeOf b' B') := by
  rw [recordsMatch_singletonRecords_iff u hb'li hu
      (fun x hx => mem_span_rat_of_mem_relevantOf O G hbli hsrc hspan hx),
    image_realize_relevantOf O hb hbli hB, image_realize_relevantOf O hb' hb'li hB']
  subst hV hV'
  exact (carries_iff_carries_relevant hK hK' u).symm

end RealizedRecords

/-! ### Optional cosets -/

section OptRealizes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- An optional compact coset `o` **realizes** `T ⊆ Iso(V, V')`: `o = none` and `T` is empty, or
`o = some C` for a valid coset `C` realizing `T`. -/
def CosetF.OptRealizes (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (b : Fin n → E) (b' : Fin n' → E) (o : Option (CosetF n n')) {V V' : Submodule ℝ E}
    (T : Set (SubIso V V')) : Prop :=
  match o with
  | none => T = ∅
  | some C => C.Valid G G' ∧ C.Realizes b b' V V' T

/-- The empty coset realizes exactly the empty set. -/
@[simp]
theorem CosetF.optRealizes_none {V V' : Submodule ℝ E} {T : Set (SubIso V V')} :
    CosetF.OptRealizes G G' b b' none T ↔ T = ∅ :=
  Iff.rfl

/-- A coset realizes `T` as an optional coset exactly when it is valid and realizes `T`. -/
@[simp]
theorem CosetF.optRealizes_some {C : CosetF n n'} {V V' : Submodule ℝ E}
    {T : Set (SubIso V V')} :
    CosetF.OptRealizes G G' b b' (some C) T ↔ C.Valid G G' ∧ C.Realizes b b' V V' T :=
  Iff.rfl

/-- An optional coset realizing `T` is `none` exactly when `T` is empty (a valid coset realizes a
nonempty set, containing the representative). -/
theorem CosetF.OptRealizes.eq_none_iff [FiniteDimensional ℝ E]
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    {o : Option (CosetF n n')} {V V' : Submodule ℝ E} {T : Set (SubIso V V')}
    (h : CosetF.OptRealizes G G' b b' o T) : o = none ↔ T = ∅ := by
  rcases o with _ | C
  · exact iff_of_true rfl h
  · obtain ⟨hC, rfl, rfl, hT⟩ := h
    refine iff_of_false (Option.some_ne_none C) fun hT0 => ?_
    obtain ⟨u, hu⟩ := CosetF.realized_nonempty hb hC hb'
    have hmem : u ∈ T := (hT u).2 hu
    rw [hT0] at hmem
    exact hmem

end OptRealizes

/-! ### Corollary 1, realized -/

section PointFilterRealized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {V V' : Submodule ℝ E}
  {T : Set (SubIso V V')} {X : List (Record n)} {Y : List (Record n')} {P : SubIso V V' → Prop}

/-- **Corollary 1, realized: the empty case.** Let `C` be a valid coset realizing `T`, and suppose
that for every isometry `u` with images `m` of the basis, the record test `RecordsMatch C.src m X Y`
is equivalent to `P u`. Then the point filter returns `none` exactly when no `u ∈ T` has `P u`. -/
theorem PointFilter.run_eq_none_iff_of_realizes (F : PointFilter)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hC : C.Valid G G') (hT : C.Realizes b b' V V' T)
    (hX : ∀ r ∈ X, ∀ x ∈ r.2, x ∈ span ℚ (Set.range C.src))
    (hP : ∀ (u : SubIso V V') (m : Fin C.d → Vec n'),
      (∀ i, u (realize b (C.src i)) = realize b' (m i)) → (RecordsMatch C.src m X Y ↔ P u)) :
    F.run G G' C X Y = none ↔ ∀ u ∈ T, ¬P u := by
  have hQ := CosetF.posDef_gram hb hbli hC.linearIndependent
  rw [(F.spec G G' C X Y hC hQ hX).1]
  obtain ⟨rfl, rfl, hT⟩ := hT
  constructor
  · intro h u hu hPu
    obtain ⟨g, hg, hug⟩ := (hT u).1 hu
    exact h _ ⟨g, hg, rfl⟩ ((hP u _ hug).2 hPu)
  · rintro h m ⟨g, hg, rfl⟩ hm
    obtain ⟨u, hu⟩ := CosetF.exists_isoOf hb hb' hC (CosetF.isQIsometry_of_mem_group hC hg)
    exact h u ((hT u).2 ⟨g, hg, hu⟩) ((hP u _ hu).1 hm)

omit [FiniteDimensional ℝ E] in
/-- **Corollary 1, realized: the filtered coset.** Under the hypotheses of
`PointFilter.run_eq_none_iff_of_realizes`, an output `(r, gs)` of the point filter gives a valid
coset over the basis of `C` realizing `{u ∈ T | P u}`. -/
theorem PointFilter.realizes_of_run_eq_some (F : PointFilter)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) (hC : C.Valid G G')
    (hT : C.Realizes b b' V V' T) (hX : ∀ r ∈ X, ∀ x ∈ r.2, x ∈ span ℚ (Set.range C.src))
    (hP : ∀ (u : SubIso V V') (m : Fin C.d → Vec n'),
      (∀ i, u (realize b (C.src i)) = realize b' (m i)) → (RecordsMatch C.src m X Y ↔ P u))
    {r : Fin C.d → Vec n'} {gs : List (GL (Fin C.d) ℤ)} (h : F.run G G' C X Y = some (r, gs)) :
    (C.withRep r gs).Valid G G' ∧ (C.withRep r gs).Realizes b b' V V' {u | u ∈ T ∧ P u} := by
  have hQ := CosetF.posDef_gram hb hbli hC.linearIndependent
  obtain ⟨hvalid, hmaps⟩ := (F.spec G G' C X Y hC hQ hX).2 r gs h
  obtain ⟨rfl, rfl, hT⟩ := hT
  -- the new representative is the image of the identity, so it is an element of the old coset
  obtain ⟨g₀, -, hrg₀⟩ : r ∈ C.maps :=
    ((hmaps r).1 ⟨1, one_mem _, (CosetF.image_one (C.withRep r gs)).symm⟩).1
  refine ⟨hvalid, rfl, ?_, fun u => ?_⟩
  · -- the target span is unchanged
    have h1 : (fun i => realize b' ((C.withRep r gs).rep i)) =
        fun i => ∑ k, (g₀.1 k i : ℝ) • realize b' (C.rep k) := by
      funext i
      show realize b' (r i) = _
      rw [hrg₀, CosetF.realize_image]
    rw [h1, span_range_sum_gl]
  · constructor
    · rintro ⟨hu, hPu⟩
      obtain ⟨g, hg, hug⟩ := (hT u).1 hu
      obtain ⟨g', hg', hgg'⟩ := (hmaps (C.image g)).2 ⟨⟨g, hg, rfl⟩, (hP u _ hug).2 hPu⟩
      exact ⟨g', hg', fun i => (hug i).trans (congrArg (realize b') (congrFun hgg' i))⟩
    · rintro ⟨g', hg', hug'⟩
      obtain ⟨⟨g, hg, hgm⟩, hm⟩ := (hmaps _).1 ⟨g', hg', rfl⟩
      exact ⟨(hT u).2 ⟨g, hg, fun i => (hug' i).trans (congrArg (realize b') (congrFun hgm i))⟩,
        (hP u _ hug').1 hm⟩

end PointFilterRealized

/-! ### Theorem 2: filtering by a lattice -/

section LatticeFilter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {V V' : Submodule ℝ E}
  {T : Set (SubIso V V')} {B : List (Vec n)} {B' : List (Vec n')}

/-- **Theorem 2, the empty case.** For a valid coset `C` realizing `T ⊆ Iso(V, V')` with
`V = ⟨latticeOf b B⟩` and `V' = ⟨latticeOf b' B'⟩` (bases `B`, `B'` of full-rank lattices in the
source and target spans of `C`), `latticeFilterF` returns `none` exactly when no `u ∈ T` carries
`latticeOf b B` onto `latticeOf b' B'`. -/
theorem latticeFilterF_eq_none_iff (F : PointFilter) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b') (hC : C.Valid G G')
    (hT : C.Realizes b b' V V' T) (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) (hK : LocallyFinite (latticeOf b B))
    (hK' : LocallyFinite (latticeOf b' B')) (hV : V = latticeSpan (latticeOf b B))
    (hV' : V' = latticeSpan (latticeOf b' B')) :
    latticeFilterF F O G G' C B B' = none ↔
      ∀ u ∈ T, ¬u.Carries (latticeOf b B) (latticeOf b' B') := by
  have hspan : latticeSpan (latticeOf b B) ≤ span ℝ (Set.range fun i => realize b (C.src i)) :=
    (hV.symm.trans hT.1).le
  rw [latticeFilterF, Option.map_eq_none_iff]
  exact F.run_eq_none_iff_of_realizes hb hb' hbli hC hT
    (mem_of_mem_singletonRecords fun x hx =>
      mem_span_rat_of_mem_relevantOf O G hbli hC.linearIndependent hspan hx)
    fun u _ hu => recordsMatch_relevantOf_iff O hb hb' hbli hb'li hB hB' hK hK'
      hC.linearIndependent hspan hV hV' u hu

omit [FiniteDimensional ℝ E] in
/-- **Theorem 2, the filtered coset.** Under the hypotheses of `latticeFilterF_eq_none_iff`, an
output of `latticeFilterF` is a valid coset (over the basis of `C`) realizing
`{u ∈ T | u.Carries (latticeOf b B) (latticeOf b' B')}`. -/
theorem latticeFilterF_eq_some (F : PointFilter) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b') (hC : C.Valid G G')
    (hT : C.Realizes b b' V V' T) (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) (hK : LocallyFinite (latticeOf b B))
    (hK' : LocallyFinite (latticeOf b' B')) (hV : V = latticeSpan (latticeOf b B))
    (hV' : V' = latticeSpan (latticeOf b' B')) {C' : CosetF n n'}
    (h : latticeFilterF F O G G' C B B' = some C') :
    C'.Valid G G' ∧
      C'.Realizes b b' V V' {u | u ∈ T ∧ u.Carries (latticeOf b B) (latticeOf b' B')} := by
  have hspan : latticeSpan (latticeOf b B) ≤ span ℝ (Set.range fun i => realize b (C.src i)) :=
    (hV.symm.trans hT.1).le
  rw [latticeFilterF, Option.map_eq_some_iff] at h
  obtain ⟨⟨r, gs⟩, hrun, rfl⟩ := h
  exact F.realizes_of_run_eq_some hb hbli hC hT
    (mem_of_mem_singletonRecords fun x hx =>
      mem_span_rat_of_mem_relevantOf O G hbli hC.linearIndependent hspan hx)
    (fun u _ hu => recordsMatch_relevantOf_iff O hb hb' hbli hb'li hB hB' hK hK'
      hC.linearIndependent hspan hV hV' u hu) hrun

/-- **Theorem 2** (Filtering by a lattice), as an optional coset: for a valid coset `C` realizing
`T ⊆ Iso(V, V')` with `V = ⟨latticeOf b B⟩`, `V' = ⟨latticeOf b' B'⟩`, `latticeFilterF` realizes
`{u ∈ T | u.Carries (latticeOf b B) (latticeOf b' B')}`. -/
theorem optRealizes_latticeFilterF (F : PointFilter) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b') (hC : C.Valid G G')
    (hT : C.Realizes b b' V V' T) (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) (hK : LocallyFinite (latticeOf b B))
    (hK' : LocallyFinite (latticeOf b' B')) (hV : V = latticeSpan (latticeOf b B))
    (hV' : V' = latticeSpan (latticeOf b' B')) :
    CosetF.OptRealizes G G' b b' (latticeFilterF F O G G' C B B')
      {u | u ∈ T ∧ u.Carries (latticeOf b B) (latticeOf b' B')} := by
  rcases h : latticeFilterF F O G G' C B B' with _ | C'
  · rw [latticeFilterF_eq_none_iff F O hb hb' hbli hb'li hC hT hB hB' hK hK' hV hV'] at h
    exact Set.eq_empty_of_forall_notMem fun u hu => h u hu.1 hu.2
  · exact latticeFilterF_eq_some F O hb hb' hbli hb'li hC hT hB hB' hK hK' hV hV' h

end LatticeFilter

/-! ### Lemma 3: lifting through a shortest span -/

section Lift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {B : List (Vec n)} {B' : List (Vec n')}

/-- **Lemma 3** (Lifting through a shortest span), Level F. Let `K = latticeOf b B` and
`K' = latticeOf b' B'` (independent bases), `X = X(K)`, `J = π_{⟨X⟩⊥} K`, and primes for `K'`. If
`o₁` realizes `Iso(X, X')` (the finite call) and `o₂` realizes `Iso(J, J')` (the lattice call),
then `liftF` realizes `Iso(K, K')`. -/
theorem optRealizes_liftF (F : PointFilter) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b')
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hK : LocallyFinite (latticeOf b B)) (hK' : LocallyFinite (latticeOf b' B'))
    {o₁ o₂ : Option (CosetF n n')}
    (h₁ : CosetF.OptRealizes G G' b b' o₁
      (pointTransporter (shortestShell (latticeOf b B) hK) (shortestShell (latticeOf b' B') hK')))
    (h₂ : CosetF.OptRealizes G G' b b' o₂
      (latticeTransporter (shellQuotient (latticeOf b B) hK)
        (shellQuotient (latticeOf b' B') hK'))) :
    CosetF.OptRealizes G G' b b' (liftF F O G G' o₁ o₂ B B')
      (latticeTransporter (latticeOf b B) (latticeOf b' B')) := by
  rcases o₁ with _ | C₁
  · -- an empty finite factor: every `u ∈ Iso(K, K')` restricts to an element of `Iso(X, X')`
    show latticeTransporter (latticeOf b B) (latticeOf b' B') = ∅
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨⟨f, hf, -⟩, -⟩ := (mem_latticeTransporter_iff hK hK' u).1 hu
    have h₁' : pointTransporter (shortestShell (latticeOf b B) hK)
        (shortestShell (latticeOf b' B') hK') = ∅ := h₁
    rw [h₁'] at hf
    exact hf
  rcases o₂ with _ | C₂
  · -- an empty lattice factor: every `u ∈ Iso(K, K')` restricts to an element of `Iso(J, J')`
    show latticeTransporter (latticeOf b B) (latticeOf b' B') = ∅
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨⟨-, -, g, hg, -⟩, -⟩ := (mem_latticeTransporter_iff hK hK' u).1 hu
    have h₂' : latticeTransporter (shellQuotient (latticeOf b B) hK)
        (shellQuotient (latticeOf b' B') hK') = ∅ := h₂
    rw [h₂'] at hg
    exact hg
  -- both factors nonempty: Theorem 2 on the orthogonal product
  obtain ⟨hC₁, hV₁, hV₁', hT₁⟩ := h₁
  obtain ⟨hC₂, hV₂, hV₂', hT₂⟩ := h₂
  have hVK := shellSpan_le (latticeOf b B) hK
  have hVK' := shellSpan_le (latticeOf b' B') hK'
  -- `V(K) ⊥ ⟨J⟩` and `V(K) ⊕ ⟨J⟩ = ⟨K⟩` (and on the target side)
  have horth : shellSpan (latticeOf b B) hK ⟂
      latticeSpan (shellQuotient (latticeOf b B) hK) :=
    isOrtho_latticeSpan_projAway hVK
  have horth' : shellSpan (latticeOf b' B') hK' ⟂
      latticeSpan (shellQuotient (latticeOf b' B') hK') :=
    isOrtho_latticeSpan_projAway hVK'
  have hsup : shellSpan (latticeOf b B) hK ⊔ latticeSpan (shellQuotient (latticeOf b B) hK) =
      latticeSpan (latticeOf b B) :=
    sup_span_projAway hVK
  have hsup' : shellSpan (latticeOf b' B') hK' ⊔
      latticeSpan (shellQuotient (latticeOf b' B') hK') = latticeSpan (latticeOf b' B') :=
    sup_span_projAway hVK'
  have e₁ : C₁.srcSpan b = shellSpan (latticeOf b B) hK := hV₁.symm
  have e₂ : C₂.srcSpan b = latticeSpan (shellQuotient (latticeOf b B) hK) := hV₂.symm
  have e₁' : C₁.repSpan b' = shellSpan (latticeOf b' B') hK' := hV₁'.symm
  have e₂' : C₂.repSpan b' = latticeSpan (shellQuotient (latticeOf b' B') hK') := hV₂'.symm
  have hPC : (C₁.prod C₂).Valid G G' :=
    CosetF.Valid.prod_of_isOrtho hb hb' hbli hC₁ hC₂ (by rw [e₁, e₂]; exact horth)
      (by rw [e₁', e₂']; exact horth')
  have hspan : latticeSpan (latticeOf b B) = (C₁.prod C₂).srcSpan b := by
    rw [CosetF.srcSpan_prod, e₁, e₂]
    exact hsup.symm
  have hspan' : latticeSpan (latticeOf b' B') = (C₁.prod C₂).repSpan b' := by
    rw [CosetF.repSpan_prod, e₁', e₂']
    exact hsup'.symm
  have hT : (C₁.prod C₂).Realizes b b' (latticeSpan (latticeOf b B))
      (latticeSpan (latticeOf b' B'))
      ((C₁.prod C₂).realizedIn b b' (latticeSpan (latticeOf b B))
        (latticeSpan (latticeOf b' B'))) :=
    CosetF.realizes_iff.2 ⟨hspan, hspan', rfl⟩
  have key := optRealizes_latticeFilterF F O hb hb' hbli hb'li hPC hT hB hB' hK hK' rfl rfl
  -- the filtered product is `Iso(K, K')`, by Lemma 3
  have hle₁ : shellSpan (latticeOf b B) hK ≤
      (latticeSpan (shellQuotient (latticeOf b B) hK))ᗮ :=
    isOrtho_iff_le.1 horth
  have hle₂ : latticeSpan (shellQuotient (latticeOf b B) hK) ≤
      (shellSpan (latticeOf b B) hK)ᗮ :=
    isOrtho_iff_le.1 horth.symm
  have hset : {u | u ∈ (C₁.prod C₂).realizedIn b b' (latticeSpan (latticeOf b B))
        (latticeSpan (latticeOf b' B')) ∧ u.Carries (latticeOf b B) (latticeOf b' B')} =
      latticeTransporter (latticeOf b B) (latticeOf b' B') := by
    ext u
    refine ⟨fun hu => hu.2, fun hu => ⟨?_, hu⟩⟩
    obtain ⟨⟨f, hf, g, hg, hfg⟩, -⟩ := (mem_latticeTransporter_iff hK hK' u).1 hu
    obtain ⟨g₁, hg₁, hf₁⟩ := (hT₁ f).1 hf
    obtain ⟨g₂, hg₂, hg₂'⟩ := (hT₂ g).1 hg
    refine ⟨blockGL g₁ g₂, CosetF.mem_group_prod.2 ⟨g₁, hg₁, g₂, hg₂, rfl⟩, fun k => ?_⟩
    induction k using Fin.addCases with
    | left i =>
      have hmem : realize b (C₁.src i) ∈ span ℝ (Set.range fun i => realize b (C₁.src i)) :=
        subset_span ⟨i, rfl⟩
      rw [← hV₁] at hmem
      rw [CosetF.prod_src_castAdd, hfg, hf₁ i, g.vanish (hle₁ hmem), add_zero,
        CosetF.image_prod_castAdd]
    | right j =>
      have hmem : realize b (C₂.src j) ∈ span ℝ (Set.range fun i => realize b (C₂.src i)) :=
        subset_span ⟨j, rfl⟩
      rw [← hV₂] at hmem
      rw [CosetF.prod_src_natAdd, hfg, hg₂' j, f.vanish (hle₂ hmem), zero_add,
        CosetF.image_prod_natAdd]
  rw [hset] at key
  exact key

/-- **Lemma 3, the empty case.** Under the hypotheses of `optRealizes_liftF`, `liftF` returns
`none` exactly when `Iso(K, K')` is empty; in particular an empty factor gives `none`, and then
`Iso(K, K') = ∅`. -/
theorem liftF_eq_none_iff (F : PointFilter) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b')
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hK : LocallyFinite (latticeOf b B)) (hK' : LocallyFinite (latticeOf b' B'))
    {o₁ o₂ : Option (CosetF n n')}
    (h₁ : CosetF.OptRealizes G G' b b' o₁
      (pointTransporter (shortestShell (latticeOf b B) hK) (shortestShell (latticeOf b' B') hK')))
    (h₂ : CosetF.OptRealizes G G' b b' o₂
      (latticeTransporter (shellQuotient (latticeOf b B) hK)
        (shellQuotient (latticeOf b' B') hK'))) :
    liftF F O G G' o₁ o₂ B B' = none ↔ latticeTransporter (latticeOf b B) (latticeOf b' B') = ∅ :=
  (optRealizes_liftF F O hb hb' hbli hb'li hB hB' hK hK' h₁ h₂).eq_none_iff hb hb'

/-- **Lemma 3, the lifted coset.** Under the hypotheses of `optRealizes_liftF`, an output of
`liftF` is a valid coset realizing `Iso(K, K') = latticeTransporter K K'`. -/
theorem liftF_eq_some (F : PointFilter) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b')
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hK : LocallyFinite (latticeOf b B)) (hK' : LocallyFinite (latticeOf b' B'))
    {o₁ o₂ : Option (CosetF n n')}
    (h₁ : CosetF.OptRealizes G G' b b' o₁
      (pointTransporter (shortestShell (latticeOf b B) hK) (shortestShell (latticeOf b' B') hK')))
    (h₂ : CosetF.OptRealizes G G' b b' o₂
      (latticeTransporter (shellQuotient (latticeOf b B) hK)
        (shellQuotient (latticeOf b' B') hK'))) {C : CosetF n n'}
    (h : liftF F O G G' o₁ o₂ B B' = some C) :
    C.Valid G G' ∧ C.Realizes b b' (latticeSpan (latticeOf b B)) (latticeSpan (latticeOf b' B'))
      (latticeTransporter (latticeOf b B) (latticeOf b' B')) := by
  have key := optRealizes_liftF F O hb hb' hbli hb'li hB hB' hK hK' h₁ h₂
  rw [h] at key
  exact key

end Lift

end SingleExponentialLIP.Algorithm
