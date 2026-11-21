import SingleExponentialLIP.Algorithm.Interfaces
import SingleExponentialLIP.Algorithm.BranchF

/-!
# Level F: Step 3 of `Shell_D` (two lattice calls at an intrinsic cut, Eq. (13))

Step 3 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3) reads: "Two lattice calls. Set `K₁ = J ∩ W` and
`K₂ = π_{W⊥} J`, and form `K₁', K₂'` likewise. Return `Φ(L(K₁, K₁') ⊕ L(K₂, K₂'); X, X')`" (13).
Here `J = ℤX`, `W` is the intrinsic cut returned by Step 2, `L` is the lattice call (Algorithm 1.1,
by recursion) and `Φ(C; P, P')` filters a compact coset by `uP = P'` (Eq. (12), computed by
Corollary 1, "giving each ordered mark its own color"; Step 3 has no marks, so the records are
the one-color singletons `(0, [x])`). This module implements Step 3 as a computable Level-F
function, with the lattice call as an argument (the recursion is tied elsewhere), and proves it
correct against the Layer-2 transporter `Iso(X, X')` (`pointTransporter`), through Eq. (13) in the
form `mem_pointTransporter_iff_cut` (`Shell/Cut.lean`).

## The procedure

`step3F F H L G G' X X' W W'`, for the point filter `F` (Corollary 1, `PointFilter`), the Hermite
oracle `H` ([KB79], `HermiteOracle`) and the lattice call `L`:

1. bases `sectionBasis H G B W` of `K₁ = ℤB ∩ ⟨W⟩` and `projBasis H G B W` of `K₂ = π_{⟨W⟩⊥} ℤB`
   (Lemma 1, `Algorithm/Lattices.lean`) for the generators `B = spanBasis H X` of `J = ℤX`, and
   likewise in the target;
2. the two lattice calls `C₁ = L(K₁, K₁')`, `C₂ = L(K₂, K₂')`;
3. their orthogonal product `C₁.prod C₂` (`CosetF.prod`);
4. the point filter on the singleton records of `X` and `X'`;
5. rebasing (`CosetF.rebaseList`, built on `CosetF.rebase`) to the basis `spanBasis H X` of `ℤX`,
   so that the results of all calls on `X` share one reference basis (as Lemma 17's merge
   requires).

Any `none` gives `none`.

## Main results

The realized configurations are `Xr = (X.map (realize b)).toFinset` and
`X'r = (X'.map (realize b')).toFinset`, for real families `b`, `b'` with Gram matrices `G`, `G'`,
linearly independent, in rational forms `Q`, `Q'` (the Level-F conventions); `J = ℤXr`,
`J' = ℤX'r`, and `Wr`, `W'r` are the real spans of the realized `W`, `W'`.

* `LatticeCallSpec G G' b b' L B B'`: the specification of a lattice call (`none` exactly for an
  empty `Iso(ℤB, ℤB')`, otherwise a valid coset realizing it).
* `prod_spec_of_cut` (**Eq. (13) for the product**): if `C₁`, `C₂` are valid and realize
  `Iso(J ∩ W, J' ∩ W')` and `Iso(π_{W⊥} J, π_{W'⊥} J')`, then `C₁.prod C₂` is valid, has source
  span `⟨X⟩` and target span `⟨X'⟩`, and `u ∈ Iso(X, X')` exactly when `u` is realized by the
  product and carries `X` onto `X'`.
* `step3F_spec_of_cut` (**Step 3, correctness**): with `L` correct on the two sub-instances, if
  `J ∩ Wr` spans `Wr`, `J' ∩ W'r` spans `W'r`, and every element of `Iso(Xr, X'r)` maps `Wr` onto
  `W'r` (the hypotheses of Eq. (13)), then `step3F … = none ↔ Iso(Xr, X'r) = ∅`, and otherwise
  its value is valid, has reference basis `spanBasis H X` (`List.ofFn C.src = spanBasis H X`),
  and realizes `Iso(Xr, X'r)` on `⟨Xr⟩ → ⟨X'r⟩`.
* `step3F_spec_of_realCut`: the same for `Wr = realCut Xr ρ`, `W'r = realCut X'r ρ'` with
  `ρ² = ρ'²` (the cuts of Step 2, `span_realize_of_branchF_eq_cut`); the hypotheses of Eq. (13)
  are then theorems (`latticeSpan_cutLattice_realCut`, `map_realCut`, `realCut_eq_of_sq_eq`).
* `step3F_spec_of_branchF_eq_cut3`: the same when `branchF … = .cut3 W W'` (the Step 3 branch of
  Steps 1–2), for duplicate-free `X`, `X'` and a radius with `ρ² = rho2`.
* Layer 2: `span_closure_inter_eq_of_le_span_rat` (a rational subspace of `⟨S⟩_ℚ` is spanned by
  its vectors in `ℤS`), `latticeSpan_cutLattice_realCut` (`ℤX ∩ W` spans `W = realCut X ρ`), and
  `realCut_eq_of_sq_eq` (the real cut depends on `ρ` only through `ρ²`).
* `CosetF.sameBasis_of_ofFn_src_eq`: cosets with the same reference basis list have the same basis
  in the sense of Lemma 17's merge; so all values of `step3F` on `X` share a basis.

## Notes

* The orthogonality hypotheses of `CosetF.Valid.prod` hold: the realized source spans of `C₁`
  and `C₂` are `⟨J ∩ Wr⟩ = Wr` and `⟨π_{Wr⊥} J⟩ = Wr⊥ ∩ ⟨Xr⟩`, which are orthogonal with sum
  `⟨Xr⟩` (`isOrtho_latticeSpan_projAway`, `sup_span_projAway`), and likewise in the target.
* Corollary 1 needs the source records in the rational span of the product basis; this follows
  from the real span condition, since a rational vector whose realization lies in the real span
  of realized `ℚ`-independent vectors lies in their rational span (`b` independent).
* Rebasing always succeeds on the filtered coset. Each element `g` of its group is realized by an
  isometry `w` of `⟨Xr⟩` such that `a` and `a ∘ w` lie in `Iso(Xr, X'r)` (`a` the
  representative), so `w` maps `Xr` into itself and hence `ℤXr`, the lattice of the new basis
  `spanBasis H X`, into itself. Therefore the conjugates `P' g P` and `P' g⁻¹ P` are integral, as
  `CosetF.isSome_rebase` requires.
* `map_realCut` compares the cuts at one radius; `realCut_eq_of_sq_eq` allows two radii with equal
  squares. In the `branchF` version this is automatic, as the Step 1 tests force `rho2 = rho2'`.
* Costs and heights are not treated here.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace Matrix
open Submodule

/-! ### Layer 2: the cut lattice spans the real cut -/

section CutSpan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℚ E]
  [IsScalarTower ℚ ℝ E]

omit [IsScalarTower ℚ ℝ E] in
/-- A rational subspace `A ≤ ⟨S⟩_ℚ` is spanned over `ℝ` by its vectors in `ℤS` (each vector of
`A` has a positive integer multiple in `ℤS`, `exists_nsmul_mem_closure_of_mem_span_rat`). -/
theorem span_closure_inter_eq_of_le_span_rat {S : Set E} {A : Submodule ℚ E}
    (hA : A ≤ span ℚ S) :
    span ℝ ((AddSubgroup.closure S : Set E) ∩ (A : Set E)) = span ℝ (A : Set E) := by
  apply le_antisymm
  · exact span_mono Set.inter_subset_right
  · rw [span_le]
    intro v hv
    obtain ⟨k, hk, hkv⟩ := exists_nsmul_mem_closure_of_mem_span_rat (hA hv)
    have hkA : k • v ∈ A := A.toAddSubmonoid.nsmul_mem hv k
    have hmem : k • v ∈ span ℝ ((AddSubgroup.closure S : Set E) ∩ (A : Set E)) :=
      subset_span ⟨hkv, hkA⟩
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hv' : v = (k : ℝ)⁻¹ • (k • v) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk', one_smul]
    rw [SetLike.mem_coe, hv']
    exact Submodule.smul_mem _ _ hmem

variable [DecidableEq E]

omit [IsScalarTower ℚ ℝ E] in
/-- **The cut lattice spans the cut.** `ℤX ∩ W` spans the real cut `W = realCut X ρ` of Step 2:
the real cut is spanned by the rational cut `W* ≤ ⟨X⟩_ℚ`, whose vectors have integer multiples
in `ℤX`. -/
theorem latticeSpan_cutLattice_realCut (X : Finset E) (ρ : ℝ) :
    latticeSpan (cutLattice (AddSubgroup.closure (X : Set E)) (realCut X ρ)) = realCut X ρ := by
  have hA : (ratCut X ρ).map (span ℚ (X : Set E)).subtype ≤ span ℚ (X : Set E) :=
    Submodule.map_subtype_le _ _
  refine latticeSpan_cutLattice (T := (AddSubgroup.closure (X : Set E) : Set E) ∩
    (((ratCut X ρ).map (span ℚ (X : Set E)).subtype : Submodule ℚ E) : Set E))
    Set.inter_subset_left ?_
  rw [span_closure_inter_eq_of_le_span_rat hA]
  rfl

omit [IsScalarTower ℚ ℝ E] in
/-- **The real cut depends on the radius only through its square** (the correlation is
`t(x, y) = ⟪x, y⟫ / ρ²`): `realCut X ρ = realCut X ρ'` for `ρ² = ρ'²`. -/
theorem realCut_eq_of_sq_eq (X : Finset E) {ρ ρ' : ℝ} (h : ρ ^ 2 = ρ' ^ 2) :
    realCut X ρ = realCut X ρ' := by
  have hcorr : (corr ρ : E → E → ℝ) = corr ρ' := by
    funext x y
    unfold corr
    rw [h]
  have hthr : threshold X ρ = threshold X ρ' := by
    unfold threshold
    rw [hcorr]
  have hstar : star X ρ = star X ρ' := by
    funext z
    unfold star neighbors
    rw [hthr, hcorr]
  have helig : eligible X ρ = eligible X ρ' := by
    unfold eligible
    rw [hthr, hcorr]
  have hcut : ratCut X ρ = ratCut X ρ' := by
    have h1 := leastMaximizer_map (ratStar X ρ) (ratStar X ρ')
      (LinearEquiv.refl ℚ (span ℚ (X : Set E)))
      (Equiv.subtypeEquivRight fun z => by rw [helig]) fun z => by
        rw [LinearEquiv.refl_toLinearMap, Submodule.map_id]
        simp only [ratStar, hstar]
        rfl
    rw [LinearEquiv.refl_toLinearMap, Submodule.map_id] at h1
    exact h1
  unfold realCut
  rw [hcut]

end CutSpan

namespace Algorithm

variable {n n' : ℕ}

/-! ### The procedure -/

/-- **Rebasing to a list**: `CosetF.rebase` with the basis given by the list `S`, if `S` has
`C.d` vectors (`none` otherwise). -/
def CosetF.rebaseList (C : CosetF n n') (S : List (Vec n)) : Option (CosetF n n') :=
  if h : C.d = S.length then C.rebase fun i => S.get (Fin.cast h i) else none

/-- Cosets whose reference bases give the same list have the same basis (in the sense of
`CosetF.SameBasis`, the hypothesis of Lemma 17's merge). -/
theorem CosetF.sameBasis_of_ofFn_src_eq {C D : CosetF n n'}
    (h : List.ofFn C.src = List.ofFn D.src) : C.SameBasis D := by
  obtain ⟨hd, hs⟩ := Sigma.mk.inj_iff.1 (List.ofFn_inj'.1 h)
  exact ⟨hd.symm, hs.symm⟩

/-- **Step 3 of `Shell_D(X, X')`** (§3.3, Eq. (13)): `Φ(L(K₁, K₁') ⊕ L(K₂, K₂'); X, X')`. The
bases of `K₁ = ℤX ∩ ⟨W⟩` and `K₂ = π_{⟨W⟩⊥} ℤX` are `sectionBasis` and `projBasis` of the
generators `spanBasis H X` (and likewise in the target); the lattice call `L` is an argument; the
point filter `F` (Corollary 1) is applied to the orthogonal product with the one-color singleton
records of `X` and `X'`; the result is rebased to the basis `spanBasis H X` of `ℤX`. Any `none`
gives `none`. -/
def step3F (F : PointFilter) (H : HermiteOracle)
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (W : List (Vec n)) (W' : List (Vec n')) : Option (CosetF n n') :=
  (L (sectionBasis H G (spanBasis H X) W) (sectionBasis H G' (spanBasis H X') W')).bind fun C₁ =>
    (L (projBasis H G (spanBasis H X) W) (projBasis H G' (spanBasis H X') W')).bind fun C₂ =>
      (F.run G G' (C₁.prod C₂) (X.map fun x => (0, [x])) (X'.map fun x => (0, [x]))).bind
        fun p => ((C₁.prod C₂).withRep p.1 p.2).rebaseList (spanBasis H X)

/-- `step3F` when both lattice calls succeed. -/
theorem step3F_eq_of_some {F : PointFilter} {H : HermiteOracle}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)}
    {X' : List (Vec n')} {W : List (Vec n)} {W' : List (Vec n')} {C₁ C₂ : CosetF n n'}
    (h₁ : L (sectionBasis H G (spanBasis H X) W) (sectionBasis H G' (spanBasis H X') W') =
      some C₁)
    (h₂ : L (projBasis H G (spanBasis H X) W) (projBasis H G' (spanBasis H X') W') = some C₂) :
    step3F F H L G G' X X' W W' =
      (F.run G G' (C₁.prod C₂) (X.map fun x => (0, [x])) (X'.map fun x => (0, [x]))).bind
        fun p => ((C₁.prod C₂).withRep p.1 p.2).rebaseList (spanBasis H X) := by
  rw [step3F, h₁, h₂]
  rfl

/-! ### Singleton records -/

section Records

private theorem mk_mem_recs {L : List (Vec n)} {x : Vec n} :
    ((0, [x]) : Record n) ∈ L.map (fun y => ((0 : ℕ), [y])) ↔ x ∈ L := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
    have hyx' : y = x := by
      injection hyx with _ h2
      injection h2
    exact hyx' ▸ hy
  · intro hx
    exact List.mem_map.2 ⟨x, hx, rfl⟩

private theorem toFinset_recs_eq_iff {L₁ L₂ : List (Vec n)} :
    (L₁.map (fun y => ((0 : ℕ), [y]))).toFinset = (L₂.map (fun y => ((0 : ℕ), [y]))).toFinset ↔
      {x | x ∈ L₁} = {x | x ∈ L₂} := by
  rw [Finset.ext_iff, Set.ext_iff]
  constructor
  · intro h x
    have h1 := h ((0, [x]) : Record n)
    rw [List.mem_toFinset, List.mem_toFinset, mk_mem_recs, mk_mem_recs] at h1
    exact h1
  · intro h r
    rw [List.mem_toFinset, List.mem_toFinset]
    constructor
    · intro hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact mk_mem_recs.2 ((h x).1 hx)
    · intro hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      exact mk_mem_recs.2 ((h x).2 hx)

private theorem mem_of_mem_recs {L : List (Vec n)} {S : Submodule ℚ (Vec n)}
    (hL : ∀ x ∈ L, x ∈ S) : ∀ r ∈ L.map (fun y => ((0 : ℕ), [y])), ∀ x ∈ r.2, x ∈ S := by
  intro r hr x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  have hxy : x = y := List.mem_singleton.1 hx
  rw [hxy]
  exact hL y hy

private theorem mapRecordsF_recs {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n')
    (f : Vec n → Vec n') {L : List (Vec n)} (hL : ∀ x ∈ L, linApplyF src m x = some (f x)) :
    mapRecordsF src m (L.map fun y => ((0 : ℕ), [y])) =
      some ((L.map f).map fun y => ((0 : ℕ), [y])) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := hL x List.mem_cons_self
    have hxs := ih fun y hy => hL y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, mapRecordsF, List.mapM_cons, List.mapM_nil, hx, hxs]
    rfl

private theorem isSome_linApplyF_of_mem {d : ℕ} {src : Fin d → Vec n} (m : Fin d → Vec n')
    {x : Vec n} (hx : x ∈ span ℚ (Set.range src)) : (linApplyF src m x).isSome := by
  unfold linApplyF
  rcases h : coordsIn src x with _ | c
  · exact absurd ((mem_span_range_iff_exists_fun ℚ).1 hx) (coordsIn_eq_none_iff.1 h)
  · rfl

end Records

/-! ### Realized records -/

section RealizedRecords

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {b' : Fin n' → E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem coe_toFinset_map_realize [DecidableEq E] {m : ℕ} (f : Vec m → E)
    (L : List (Vec m)) : ((L.map f).toFinset : Set E) = f '' {x | x ∈ L} := by
  ext y
  simp

private theorem realize_linApplyF_eq {V V' : Submodule ℝ E} (u : SubIso V V') {d : ℕ}
    {src : Fin d → Vec n} {m : Fin d → Vec n'}
    (hu : ∀ i, u (realize b (src i)) = realize b' (m i)) {x : Vec n} {y : Vec n'}
    (h : linApplyF src m x = some y) : realize b' y = u (realize b x) := by
  unfold linApplyF at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [← sum_smul_of_coordsIn_eq_some hc, realize_sum_smul, realize_sum_smul,
    ← SubIso.coe_toLinearMap, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, SubIso.coe_toLinearMap, hu]

/-- A rational vector whose realization lies in the real span of realized `ℚ`-independent vectors
lies in their rational span (for an independent realization `b`). -/
private theorem mem_span_rat_of_realize_mem_span_real (hbli : LinearIndependent ℝ b) {d : ℕ}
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

/-- Singleton records match under `m` exactly when the isometry `u` with `u (src i) = m i`
carries the realized source list onto the realized target list. -/
private theorem recordsMatch_recs_iff [DecidableEq E] {V V' : Submodule ℝ E} (u : SubIso V V')
    (hb'li : LinearIndependent ℝ b') {d : ℕ} {src : Fin d → Vec n} {m : Fin d → Vec n'}
    (hu : ∀ i, u (realize b (src i)) = realize b' (m i)) {R : List (Vec n)}
    {R' : List (Vec n')} (hR : ∀ x ∈ R, x ∈ span ℚ (Set.range src)) :
    RecordsMatch src m (R.map fun y => ((0 : ℕ), [y])) (R'.map fun y => ((0 : ℕ), [y])) ↔
      u.Carries ((R.map (realize b)).toFinset : Set E)
        ((R'.map (realize b')).toFinset : Set E) := by
  set f : Vec n → Vec n' := fun x => (linApplyF src m x).getD 0 with hf
  have hfx : ∀ x ∈ R, linApplyF src m x = some (f x) := by
    intro x hx
    have hs := isSome_linApplyF_of_mem m (hR x hx)
    simp only [hf]
    rcases h : linApplyF src m x with _ | y
    · rw [h] at hs
      cases hs
    · rfl
  have hreal : ∀ x ∈ R, realize b' (f x) = u (realize b x) := fun x hx =>
    realize_linApplyF_eq u hu (hfx x hx)
  have himg : u '' (realize b '' {x | x ∈ R}) = realize b' '' {y | y ∈ R.map f} := by
    rw [Set.image_image]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, List.mem_map_of_mem hx, hreal x hx⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, (hreal x hx).symm⟩
  unfold RecordsMatch SubIso.Carries
  rw [mapRecordsF_recs src m f hfx, coe_toFinset_map_realize, coe_toFinset_map_realize, himg]
  constructor
  · rintro ⟨X', hX', hX'eq⟩
    cases hX'
    exact congrArg _ (toFinset_recs_eq_iff.1 hX'eq)
  · intro h
    exact ⟨_, rfl, toFinset_recs_eq_iff.2
      ((Set.image_injective.2 (realize_injective hb'li)) h)⟩

end RealizedRecords

/-! ### Corollary 1, realized -/

section PointFilterRealized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {V V' : Submodule ℝ E}
  {T : Set (SubIso V V')} {X : List (Record n)} {Y : List (Record n')} {P : SubIso V V' → Prop}

/-- Corollary 1, realized, the empty case: if the record test is equivalent to `P u` for every
isometry `u` with images `m`, the filter returns `none` exactly when no `u ∈ T` has `P u`. -/
private theorem run_eq_none_iff_of_realizes' (F : PointFilter)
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
/-- Corollary 1, realized, the filtered coset: a valid coset over the basis of `C` realizing
`{u ∈ T | P u}`. -/
private theorem realizes_of_run_eq_some' (F : PointFilter)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) (hC : C.Valid G G')
    (hT : C.Realizes b b' V V' T) (hX : ∀ r ∈ X, ∀ x ∈ r.2, x ∈ span ℚ (Set.range C.src))
    (hP : ∀ (u : SubIso V V') (m : Fin C.d → Vec n'),
      (∀ i, u (realize b (C.src i)) = realize b' (m i)) → (RecordsMatch C.src m X Y ↔ P u))
    {r : Fin C.d → Vec n'} {gs : List (GL (Fin C.d) ℤ)} (h : F.run G G' C X Y = some (r, gs)) :
    (C.withRep r gs).Valid G G' ∧ (C.withRep r gs).Realizes b b' V V' {u | u ∈ T ∧ P u} := by
  have hQ := CosetF.posDef_gram hb hbli hC.linearIndependent
  obtain ⟨hvalid, hmaps⟩ := (F.spec G G' C X Y hC hQ hX).2 r gs h
  obtain ⟨rfl, rfl, hT⟩ := hT
  obtain ⟨g₀, -, hrg₀⟩ : r ∈ C.maps :=
    ((hmaps r).1 ⟨1, one_mem _, (CosetF.image_one (C.withRep r gs)).symm⟩).1
  refine ⟨hvalid, rfl, ?_, fun u => ?_⟩
  · have h1 : (fun i => realize b' ((C.withRep r gs).rep i)) =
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

/-! ### The product of the two lattice calls (Eq. (13)) -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Eq. (13) for the product of the two lattice calls.** Let `X`, `X'` be finite
configurations with `J = ℤX`, `J' = ℤX'`, and `W`, `W'` subspaces such that `J ∩ W` spans `W`,
`J' ∩ W'` spans `W'`, and every element of `Iso(X, X')` maps `W` onto `W'`. If `C₁` and `C₂` are
valid compact cosets realizing `Iso(J ∩ W, J' ∩ W')` and `Iso(π_{W⊥} J, π_{W'⊥} J')`, then their
orthogonal product is valid, realizes a set of isometries `⟨X⟩ → ⟨X'⟩` (its source and target
spans are `⟨X⟩` and `⟨X'⟩`), and an isometry `u : ⟨X⟩ → ⟨X'⟩` lies in `Iso(X, X')` exactly when
it is realized by the product and carries `X` onto `X'`. -/
theorem prod_spec_of_cut (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    {X X' : Finset E} {W W' : Submodule ℝ E}
    (hK₁ : latticeSpan (cutLattice (AddSubgroup.closure (X : Set E)) W) = W)
    (hK₁' : latticeSpan (cutLattice (AddSubgroup.closure (X' : Set E)) W') = W')
    (hint : ∀ u ∈ pointTransporter X X', W.map u.toLinearMap = W')
    {C₁ C₂ : CosetF n n'} (hC₁ : C₁.Valid G G') (hC₂ : C₂.Valid G G')
    (h₁ : C₁.Realizes b b' (latticeSpan (cutLattice (AddSubgroup.closure (X : Set E)) W))
      (latticeSpan (cutLattice (AddSubgroup.closure (X' : Set E)) W'))
      (latticeTransporter (cutLattice (AddSubgroup.closure (X : Set E)) W)
        (cutLattice (AddSubgroup.closure (X' : Set E)) W')))
    (h₂ : C₂.Realizes b b' (latticeSpan (projAway W (AddSubgroup.closure (X : Set E))))
      (latticeSpan (projAway W' (AddSubgroup.closure (X' : Set E))))
      (latticeTransporter (projAway W (AddSubgroup.closure (X : Set E)))
        (projAway W' (AddSubgroup.closure (X' : Set E))))) :
    (C₁.prod C₂).Valid G G' ∧
      (C₁.prod C₂).Realizes b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E))
        ((C₁.prod C₂).realizedIn b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E))) ∧
      ∀ u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E)),
        u ∈ pointTransporter X X' ↔
          u ∈ (C₁.prod C₂).realizedIn b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E)) ∧
            u.Carries X X' := by
  have hWJ : W ≤ latticeSpan (AddSubgroup.closure (X : Set E)) :=
    calc W = latticeSpan (cutLattice (AddSubgroup.closure (X : Set E)) W) := hK₁.symm
      _ ≤ latticeSpan (AddSubgroup.closure (X : Set E)) := span_mono fun x hx => hx.1
  have hW'J' : W' ≤ latticeSpan (AddSubgroup.closure (X' : Set E)) :=
    calc W' = latticeSpan (cutLattice (AddSubgroup.closure (X' : Set E)) W') := hK₁'.symm
      _ ≤ latticeSpan (AddSubgroup.closure (X' : Set E)) := span_mono fun x hx => hx.1
  have hWV : W ≤ span ℝ (X : Set E) := hWJ.trans_eq (latticeSpan_closure _)
  have hort : latticeSpan (cutLattice (AddSubgroup.closure (X : Set E)) W) ⟂
      latticeSpan (projAway W (AddSubgroup.closure (X : Set E))) := by
    rw [hK₁]
    exact isOrtho_latticeSpan_projAway hWJ
  have hort' : latticeSpan (cutLattice (AddSubgroup.closure (X' : Set E)) W') ⟂
      latticeSpan (projAway W' (AddSubgroup.closure (X' : Set E))) := by
    rw [hK₁']
    exact isOrtho_latticeSpan_projAway hW'J'
  have hsup : latticeSpan (cutLattice (AddSubgroup.closure (X : Set E)) W) ⊔
      latticeSpan (projAway W (AddSubgroup.closure (X : Set E))) = span ℝ (X : Set E) := by
    rw [hK₁, sup_span_projAway hWJ, latticeSpan_closure]
  have hsup' : latticeSpan (cutLattice (AddSubgroup.closure (X' : Set E)) W') ⊔
      latticeSpan (projAway W' (AddSubgroup.closure (X' : Set E))) = span ℝ (X' : Set E) := by
    rw [hK₁', sup_span_projAway hW'J', latticeSpan_closure]
  obtain ⟨hPs, hPr, hPT⟩ := CosetF.Realizes.prod hb hb' hC₁ hC₂ h₁ h₂ hort hort'
  have hvalid : (C₁.prod C₂).Valid G G' := by
    refine CosetF.Valid.prod_of_isOrtho hb hb' hbli hC₁ hC₂ ?_ ?_
    · have h := hort
      rw [h₁.1, h₂.1] at h
      exact h
    · have h := hort'
      rw [h₁.2.1, h₂.2.1] at h
      exact h
  refine ⟨hvalid, CosetF.realizes_iff.2 ⟨hsup.symm.trans hPs, hsup'.symm.trans hPr, rfl⟩,
    fun u => ?_⟩
  rw [mem_pointTransporter_iff_cut
    (T := ((cutLattice (AddSubgroup.closure (X : Set E)) W : AddSubgroup E) : Set E))
    (fun x hx => hx.1) hK₁.symm
    (T' := ((cutLattice (AddSubgroup.closure (X' : Set E)) W' : AddSubgroup E) : Set E))
    (fun x hx => hx.1) hK₁'.symm hWV hint u]
  refine and_congr ?_ Iff.rfl
  have e : u ∈ (C₁.prod C₂).realizedIn b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E)) ↔
      u.congr hsup.symm hsup'.symm ∈
        {v | ∃ u₁ ∈ latticeTransporter (cutLattice (AddSubgroup.closure (X : Set E)) W)
            (cutLattice (AddSubgroup.closure (X' : Set E)) W'),
          ∃ u₂ ∈ latticeTransporter (projAway W (AddSubgroup.closure (X : Set E)))
            (projAway W' (AddSubgroup.closure (X' : Set E))),
            v = u₁.orthSum u₂ hort hort'} :=
    (hPT (u.congr hsup.symm hsup'.symm)).symm
  rw [e]
  constructor
  · rintro ⟨f, hf, g, hg, hfg⟩
    exact ⟨f, hf, g, hg, DFunLike.ext _ _ hfg⟩
  · rintro ⟨f, hf, g, hg, hfg⟩
    exact ⟨f, hf, g, hg, fun x => DFunLike.congr_fun hfg x⟩

end Product

/-! ### Rebasing the filtered coset -/

section Rebase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] in
private theorem span_realize_colComb_le' (b' : Fin n' → E) {d e : ℕ} (R : Fin d → Vec n')
    (M : Matrix (Fin d) (Fin e) ℚ) :
    span ℝ (Set.range fun i => realize b' (colComb R M i)) ≤
      span ℝ (Set.range fun k => realize b' (R k)) := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  show realize b' (colComb R M i) ∈ span ℝ (Set.range fun k => realize b' (R k))
  rw [realize_colComb]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)

omit [FiniteDimensional ℝ E] in
/-- The conjugate `P' g P` of `g` (in the basis `src' = src P`) is integral when the realization
`w` of `g` maps the lattice generated by the realized `src'` into itself. -/
private theorem exists_ratMat_eq_conj (hbli : LinearIndependent ℝ b) {D : CosetF n n'}
    {src' : Fin D.d → Vec n} (hsrc' : LinearIndependent ℚ src')
    {P P' : Matrix (Fin D.d) (Fin D.d) ℚ} (hP : colComb D.src P = src')
    (hP' : colComb src' P' = D.src) {V : Submodule ℝ E} {w : SubIso V V} {g : GL (Fin D.d) ℤ}
    (hw : ∀ i, w (realize b (D.src i)) = realize b (D.srcImage g i))
    (hwJ : ∀ j, w (realize b (src' j)) ∈
      AddSubgroup.closure (Set.range fun i => realize b (src' i))) :
    ∃ A : Matrix (Fin D.d) (Fin D.d) ℤ, ratMat A = P' * ratMat g.1 * P := by
  choose c hc using fun j => mem_closure_range_iff_sum.1 (hwJ j)
  refine ⟨Matrix.of fun i j => c j i, ?_⟩
  apply colComb_injective hsrc'
  funext j
  apply realize_injective hbli
  rw [realize_colComb_ratMat]
  simp only [Matrix.of_apply]
  rw [hc j, Matrix.mul_assoc, ← colComb_colComb, hP', ← colComb_colComb,
    ← CosetF.srcImage_eq_colComb, realize_colComb, ← hP, apply_realize_colComb]
  simp only [hw]

/-- The realizations of the group elements of a coset whose realized elements all carry `Y` onto
`Y'` (with `Y` in the source span) map `ℤY` into itself. -/
private theorem srcIso_mem_closure (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {D : CosetF n n'} (hD : D.Valid G G')
    {Y Y' : Set E} (hYV : Y ⊆ D.srcSpan b)
    (hcarry : ∀ u ∈ D.realized b b', u.Carries Y Y')
    {g : GL (Fin D.d) ℤ} (hg : g ∈ D.group) {x : E} (hx : x ∈ AddSubgroup.closure Y) :
    CosetF.srcIso hb D g x ∈ AddSubgroup.closure Y := by
  have hgQ := CosetF.isQIsometry_of_mem_group hD hg
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hD
    (CosetF.isQIsometry_of_mem_group hD (one_mem D.group))
  obtain ⟨ag, hag⟩ := CosetF.exists_isoOf hb hb' hD hgQ
  have ha' : ∀ i, a (realize b (D.src i)) = realize b' (D.rep i) := fun i => by
    rw [ha, CosetF.image_one]
  have hcarry_a : a '' Y = Y' := hcarry a ⟨1, one_mem _, ha⟩
  have hcarry_ag : ag '' Y = Y' := hcarry ag ⟨g, hg, hag⟩
  have hagw : ag = (CosetF.srcIso hb D g).trans a := CosetF.eq_srcIso_trans hb ha' hgQ hag
  have hwY : ∀ y ∈ Y, CosetF.srcIso hb D g y ∈ Y := by
    intro y hy
    have h1 : a (CosetF.srcIso hb D g y) ∈ Y' := by
      have h2 : ag y ∈ Y' := hcarry_ag ▸ Set.mem_image_of_mem ag hy
      rw [hagw] at h2
      exact h2
    rw [← hcarry_a] at h1
    obtain ⟨z, hz, hza⟩ := h1
    have hzw : z = CosetF.srcIso hb D g y :=
      a.injOn (hYV hz) ((CosetF.srcIso hb D g).map_mem (hYV hy)) hza
    exact hzw ▸ hz
  have hle : AddSubgroup.closure Y ≤
      (AddSubgroup.closure Y).comap (CosetF.srcIso hb D g).toLinearMap.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    intro y hy
    exact AddSubgroup.subset_closure (hwY y hy)
  exact hle hx

/-- **Rebasing the filtered coset to `spanBasis H X`.** A valid coset realizing `Iso(Xr, X'r)` on
`⟨Xr⟩ → ⟨X'r⟩` can be rebased to the basis `spanBasis H X` of `ℤXr`, and the rebased coset is
valid, has that basis, and realizes `Iso(Xr, X'r)`. -/
private theorem rebaseList_spec [DecidableEq E] (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} {X' : List (Vec n')} {D : CosetF n n'}
    (hD : D.Valid G G')
    (hDR : D.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))
      (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset)) :
    (D.rebaseList (spanBasis H X)).isSome ∧
      ∀ C, D.rebaseList (spanBasis H X) = some C → C.Valid G G' ∧
        List.ofFn C.src = spanBasis H X ∧
        C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
          (span ℝ ((X'.map (realize b')).toFinset : Set E))
          (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  obtain ⟨hDsrc, hDrep, hDT⟩ := CosetF.realizes_iff.1 hDR
  -- the realized basis `spanBasis H X` generates `ℤXr` and spans `⟨Xr⟩`
  have hSJ : AddSubgroup.closure (Set.range fun i => realize b ((spanBasis H X).get i)) =
      AddSubgroup.closure ((X.map (realize b)).toFinset : Set E) := by
    have h1 : latticeOf b (spanBasis H X) = latticeOf b X := latticeOf_spanBasis H b X
    have h2 : (Set.range fun i => realize b ((spanBasis H X).get i)) =
        realize b '' {x | x ∈ spanBasis H X} := by
      rw [← Set.range_list_get, ← Set.range_comp]
      rfl
    rw [h2, coe_toFinset_map_realize]
    exact h1
  have hSV : span ℝ (Set.range fun i => realize b ((spanBasis H X).get i)) =
      span ℝ ((X.map (realize b)).toFinset : Set E) := by
    rw [← latticeSpan_closure, hSJ, latticeSpan_closure]
  have hSli : LinearIndependent ℚ (spanBasis H X).get := linearIndependent_spanBasis H X
  -- the ranks agree
  have hlen : D.d = (spanBasis H X).length := by
    have h1 : Module.finrank ℝ (D.srcSpan b) = D.d := by
      show Module.finrank ℝ (span ℝ (Set.range fun i => realize b (D.src i))) = D.d
      rw [finrank_span_eq_card (CosetF.linearIndependent_realize_src hbli hD), Fintype.card_fin]
    have h2 : Module.finrank ℝ (span ℝ (Set.range fun i => realize b ((spanBasis H X).get i))) =
        (spanBasis H X).length := by
      rw [finrank_span_eq_card (linearIndependent_realize_of_li hbli hSli), Fintype.card_fin]
    rw [← h1, ← h2, hSV, hDsrc]
  -- the new basis
  set src' : Fin D.d → Vec n := fun i => (spanBasis H X).get (Fin.cast hlen i) with hsrc'
  have hsrc'li : LinearIndependent ℚ src' := hSli.comp _ (Fin.cast_injective hlen)
  have hrange' : (Set.range fun i => realize b (src' i)) =
      Set.range fun i => realize b ((spanBasis H X).get i) :=
    (finCongr hlen).surjective.range_comp fun i => realize b ((spanBasis H X).get i)
  have hspan' : span ℝ (Set.range fun i => realize b (src' i)) = D.srcSpan b := by
    rw [hrange', hSV, hDsrc]
  have hclos' : AddSubgroup.closure (Set.range fun i => realize b (src' i)) =
      AddSubgroup.closure ((X.map (realize b)).toFinset : Set E) := by
    rw [hrange', hSJ]
  -- the change-of-basis matrices
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin D.d) (Fin D.d) ℚ, colComb D.src P = src' := by
    have h : ∀ j, ∃ c : Fin D.d → ℚ, ∑ k, c k • D.src k = src' j := fun j =>
      (mem_span_range_iff_exists_fun ℚ).1 (mem_span_rat_of_realize_mem_span_real hbli
        hD.linearIndependent (by
          have h := (subset_span ⟨j, rfl⟩ :
            realize b (src' j) ∈ span ℝ (Set.range fun i => realize b (src' i)))
          rw [hspan'] at h
          exact h))
    choose c hc using h
    exact ⟨Matrix.of fun k j => c j k, funext fun j => hc j⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Matrix (Fin D.d) (Fin D.d) ℚ, colComb src' P' = D.src := by
    have h : ∀ i, ∃ c : Fin D.d → ℚ, ∑ k, c k • src' k = D.src i := fun i =>
      (mem_span_range_iff_exists_fun ℚ).1 (mem_span_rat_of_realize_mem_span_real hbli hsrc'li
        (by rw [hspan']; exact subset_span ⟨i, rfl⟩))
    choose c hc using h
    exact ⟨Matrix.of fun k i => c i k, funext fun i => hc i⟩
  -- the realized elements carry `Xr` onto `X'r`
  have hcarry : ∀ u ∈ D.realized b b', u.Carries ((X.map (realize b)).toFinset : Set E)
      ((X'.map (realize b')).toFinset : Set E) := by
    intro u hu
    have h : u.congr hDsrc.symm hDrep.symm ∈
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset := by
      rw [hDT]
      exact hu
    exact h
  have hYV : ((X.map (realize b)).toFinset : Set E) ⊆ D.srcSpan b := by
    rw [← hDsrc]
    exact subset_span
  -- the conjugated group elements are integral
  have hconj : ∀ g ∈ D.group, ∃ A : Matrix (Fin D.d) (Fin D.d) ℤ,
      ratMat A = P' * ratMat g.1 * P := by
    intro g hg
    have hgQ := CosetF.isQIsometry_of_mem_group hD hg
    refine exists_ratMat_eq_conj hbli hsrc'li hP hP' (w := CosetF.srcIso hb D g)
      (fun i => CosetF.srcIso_apply hb hgQ i) fun j => ?_
    rw [hclos']
    refine srcIso_mem_closure hb hb' hD hYV hcarry hg ?_
    rw [← hclos']
    exact AddSubgroup.subset_closure ⟨j, rfl⟩
  have hsome : (D.rebase src').isSome := CosetF.isSome_rebase hD hP hP' fun g hg => by
    obtain ⟨A, hA⟩ := hconj g (Subgroup.subset_closure hg)
    obtain ⟨A', hA'⟩ := hconj g⁻¹ (inv_mem (Subgroup.subset_closure hg))
    exact ⟨A, A', hA, hA'⟩
  have hreb : D.rebaseList (spanBasis H X) = D.rebase src' := by
    rw [CosetF.rebaseList, dite_eq_left hlen]
  refine ⟨by rw [hreb]; exact hsome, fun C hC => ?_⟩
  rw [hreb] at hC
  obtain ⟨hCv, -⟩ := CosetF.valid_rebase hD hC
  have hCreal := CosetF.realizedIn_rebase hD hC (b := b) (b' := b')
    (span ℝ ((X.map (realize b)).toFinset : Set E))
    (span ℝ ((X'.map (realize b')).toFinset : Set E))
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, -, rfl⟩ := CosetF.rebase_spec hC
  refine ⟨hCv, ?_, ?_⟩
  · show List.ofFn src' = spanBasis H X
    apply List.ext_get (by rw [List.length_ofFn, hlen])
    intro i h₁ h₂
    simp [hsrc']
  · refine CosetF.realizes_iff.2 ⟨hDsrc.trans hspan'.symm, ?_, ?_⟩
    · have hQQ : Q₁ * Q₂ = 1 := CosetF.mul_eq_one_of_colComb hD hQ₁ hQ₂
      have hrep : colComb (colComb D.rep Q₁) Q₂ = D.rep := by
        rw [colComb_colComb, hQQ, colComb_one]
      rw [hDrep]
      apply le_antisymm
      · calc D.repSpan b' =
            span ℝ (Set.range fun i => realize b' (colComb (colComb D.rep Q₁) Q₂ i)) := by
              rw [hrep]
          _ ≤ _ := span_realize_colComb_le' b' _ Q₂
      · exact span_realize_colComb_le' b' D.rep Q₁
    · rw [hCreal]
      exact hDT

end Rebase

/-! ### Correctness of Step 3 -/

section Correctness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
  {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- **Specification of a lattice call** `L B B'` (Algorithm 1.1 on the lattices `ℤB`, `ℤB'` in the
realizations `b`, `b'`): `L B B' = none` exactly when `Iso(ℤB, ℤB') = ∅`, and otherwise its value
is a valid compact coset realizing `Iso(ℤB, ℤB')` (so its reference basis spans `⟨ℤB⟩` and its
representative images span `⟨ℤB'⟩`). -/
structure LatticeCallSpec (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (b : Fin n → E) (b' : Fin n' → E) (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (B : List (Vec n)) (B' : List (Vec n')) : Prop where
  /-- `none` exactly for an empty transporter. -/
  eq_none_iff : L B B' = none ↔ latticeTransporter (latticeOf b B) (latticeOf b' B') = ∅
  /-- Otherwise a valid coset realizing the transporter. -/
  valid_realizes : ∀ C, L B B' = some C → C.Valid G G' ∧
    C.Realizes b b' (latticeSpan (latticeOf b B)) (latticeSpan (latticeOf b' B'))
      (latticeTransporter (latticeOf b B) (latticeOf b' B'))

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
private theorem latticeOf_spanBasis_eq_closure (H : HermiteOracle) (b : Fin n → E)
    (X : List (Vec n)) :
    latticeOf b (spanBasis H X) = AddSubgroup.closure ((X.map (realize b)).toFinset : Set E) := by
  rw [latticeOf_spanBasis, latticeOf, coe_toFinset_map_realize]

/-- **Step 3 of `Shell_D`, correctness** (Eq. (13), the Step 3 case of Proposition 2). Let `b`,
`b'` be independent families with Gram matrices `G`, `G'` in rational forms `Q`, `Q'`, let
`Xr`, `X'r` be the realized configurations and `Wr`, `W'r` the real spans of the realized `W`,
`W'`. Assume that the lattice call `L` is correct on the two sub-instances (the bases of
`K₁ = J ∩ Wr`, `K₂ = π_{Wr⊥} J` and their counterparts), and the hypotheses of Eq. (13): `J ∩ Wr`
spans `Wr`, `J' ∩ W'r` spans `W'r`, and every element of `Iso(Xr, X'r)` maps `Wr` onto `W'r`.
Then `step3F` returns `none` exactly when `Iso(Xr, X'r) = ∅`, and otherwise a valid compact coset
with reference basis `spanBasis H X` realizing `Iso(Xr, X'r)` on `⟨Xr⟩ → ⟨X'r⟩`. -/
theorem step3F_spec_of_cut (F : PointFilter) (H : HermiteOracle)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hQ' : IsRationalForm Q')
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')}
    {W : List (Vec n)} {W' : List (Vec n')}
    (hL₁ : LatticeCallSpec G G' b b' L (sectionBasis H G (spanBasis H X) W)
      (sectionBasis H G' (spanBasis H X') W'))
    (hL₂ : LatticeCallSpec G G' b b' L (projBasis H G (spanBasis H X) W)
      (projBasis H G' (spanBasis H X') W'))
    (hK₁ : latticeSpan (cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
      (span ℝ (realize b '' {x | x ∈ W}))) = span ℝ (realize b '' {x | x ∈ W}))
    (hK₁' : latticeSpan (cutLattice (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
      (span ℝ (realize b' '' {x | x ∈ W'}))) = span ℝ (realize b' '' {x | x ∈ W'}))
    (hint : ∀ u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset,
      (span ℝ (realize b '' {x | x ∈ W})).map u.toLinearMap =
        span ℝ (realize b' '' {x | x ∈ W'})) :
    (step3F F H L G G' X X' W W' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step3F F H L G G' X X' W W' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  -- the realized lattices of the two sub-instances
  have e₁ : latticeOf b (sectionBasis H G (spanBasis H X) W) =
      cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
        (span ℝ (realize b '' {x | x ∈ W})) := by
    rw [latticeOf_sectionBasis H hQ hb hbQ hbli, latticeOf_spanBasis_eq_closure]
  have e₁' : latticeOf b' (sectionBasis H G' (spanBasis H X') W') =
      cutLattice (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
        (span ℝ (realize b' '' {x | x ∈ W'})) := by
    rw [latticeOf_sectionBasis H hQ' hb' hbQ' hbli', latticeOf_spanBasis_eq_closure]
  have e₂ : latticeOf b (projBasis H G (spanBasis H X) W) =
      projAway (span ℝ (realize b '' {x | x ∈ W}))
        (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)) := by
    rw [latticeOf_projBasis H hQ hb hbQ, latticeOf_spanBasis_eq_closure]
  have e₂' : latticeOf b' (projBasis H G' (spanBasis H X') W') =
      projAway (span ℝ (realize b' '' {x | x ∈ W'}))
        (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E)) := by
    rw [latticeOf_projBasis H hQ' hb' hbQ', latticeOf_spanBasis_eq_closure]
  have hL₁n := hL₁.eq_none_iff
  rw [e₁, e₁'] at hL₁n
  have hL₂n := hL₂.eq_none_iff
  rw [e₂, e₂'] at hL₂n
  have hL₁s : ∀ C₁, L (sectionBasis H G (spanBasis H X) W)
      (sectionBasis H G' (spanBasis H X') W') = some C₁ → C₁.Valid G G' ∧
      C₁.Realizes b b'
        (latticeSpan (cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
          (span ℝ (realize b '' {x | x ∈ W}))))
        (latticeSpan (cutLattice (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
          (span ℝ (realize b' '' {x | x ∈ W'}))))
        (latticeTransporter
          (cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
            (span ℝ (realize b '' {x | x ∈ W})))
          (cutLattice (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
            (span ℝ (realize b' '' {x | x ∈ W'})))) := by
    intro C₁ h
    have h' := hL₁.valid_realizes C₁ h
    rw [e₁, e₁'] at h'
    exact h'
  have hL₂s : ∀ C₂, L (projBasis H G (spanBasis H X) W)
      (projBasis H G' (spanBasis H X') W') = some C₂ → C₂.Valid G G' ∧
      C₂.Realizes b b'
        (latticeSpan (projAway (span ℝ (realize b '' {x | x ∈ W}))
          (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))))
        (latticeSpan (projAway (span ℝ (realize b' '' {x | x ∈ W'}))
          (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))))
        (latticeTransporter
          (projAway (span ℝ (realize b '' {x | x ∈ W}))
            (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)))
          (projAway (span ℝ (realize b' '' {x | x ∈ W'}))
            (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E)))) := by
    intro C₂ h
    have h' := hL₂.valid_realizes C₂ h
    rw [e₂, e₂'] at h'
    exact h'
  -- the records lie in the rational span of any basis of `⟨Xr⟩`
  have hXspan : ∀ {d : ℕ} {src : Fin d → Vec n}, LinearIndependent ℚ src →
      span ℝ (Set.range fun i => realize b (src i)) =
        span ℝ ((X.map (realize b)).toFinset : Set E) →
      ∀ r ∈ X.map (fun y => ((0 : ℕ), [y])), ∀ x ∈ r.2, x ∈ span ℚ (Set.range src) := by
    intro d src hsrc hspan
    refine mem_of_mem_recs fun x hx => mem_span_rat_of_realize_mem_span_real hbli hsrc ?_
    rw [hspan]
    exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hx)))
  have hrec : ∀ {d : ℕ} {src : Fin d → Vec n}, LinearIndependent ℚ src →
      span ℝ (Set.range fun i => realize b (src i)) =
        span ℝ ((X.map (realize b)).toFinset : Set E) →
      ∀ (u : SubIso (span ℝ ((X.map (realize b)).toFinset : Set E))
          (span ℝ ((X'.map (realize b')).toFinset : Set E))) (m : Fin d → Vec n'),
        (∀ i, u (realize b (src i)) = realize b' (m i)) →
        (RecordsMatch src m (X.map fun y => ((0 : ℕ), [y])) (X'.map fun y => ((0 : ℕ), [y])) ↔
          u.Carries ((X.map (realize b)).toFinset : Set E)
            ((X'.map (realize b')).toFinset : Set E)) := by
    intro d src hsrc hspan u m hu
    refine recordsMatch_recs_iff u hbli' hu fun x hx => ?_
    refine mem_span_rat_of_realize_mem_span_real hbli hsrc ?_
    rw [hspan]
    exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hx)))
  -- the case where both lattice calls succeed
  have hcalls : ∀ C₁ C₂, L (sectionBasis H G (spanBasis H X) W)
      (sectionBasis H G' (spanBasis H X') W') = some C₁ →
      L (projBasis H G (spanBasis H X) W) (projBasis H G' (spanBasis H X') W') = some C₂ →
      (F.run G G' (C₁.prod C₂) (X.map fun x => (0, [x])) (X'.map fun x => (0, [x])) = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ r gs, F.run G G' (C₁.prod C₂) (X.map fun x => (0, [x])) (X'.map fun x => (0, [x])) =
          some (r, gs) →
        ((C₁.prod C₂).withRep r gs).Valid G G' ∧
          ((C₁.prod C₂).withRep r gs).Realizes b b'
            (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
    intro C₁ C₂ h₁ h₂
    obtain ⟨hv₁, hr₁⟩ := hL₁s C₁ h₁
    obtain ⟨hv₂, hr₂⟩ := hL₂s C₂ h₂
    obtain ⟨hvP, hRP, hTP⟩ := prod_spec_of_cut hb hb' hbli hK₁ hK₁' hint hv₁ hv₂ hr₁ hr₂
    have hPspan : span ℝ (Set.range fun i => realize b ((C₁.prod C₂).src i)) =
        span ℝ ((X.map (realize b)).toFinset : Set E) := hRP.1.symm
    have hX := hXspan hvP.linearIndependent hPspan
    have hR := hrec hvP.linearIndependent hPspan
    have hset : {u | u ∈ (C₁.prod C₂).realizedIn b b'
          (span ℝ ((X.map (realize b)).toFinset : Set E))
          (span ℝ ((X'.map (realize b')).toFinset : Set E)) ∧
        u.Carries ((X.map (realize b)).toFinset : Set E)
          ((X'.map (realize b')).toFinset : Set E)} =
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset :=
      Set.ext fun u => (hTP u).symm
    refine ⟨?_, fun r gs hp => ?_⟩
    · rw [run_eq_none_iff_of_realizes' F hb hb' hbli hvP hRP hX hR, Set.eq_empty_iff_forall_notMem]
      constructor
      · intro h u hu
        obtain ⟨hu₁, hu₂⟩ := (hTP u).1 hu
        exact h u hu₁ hu₂
      · intro h u hu hcar
        exact h u ((hTP u).2 ⟨hu, hcar⟩)
    · obtain ⟨hvD, hRD⟩ := realizes_of_run_eq_some' F hb hbli hvP hRP hX hR hp
      rw [hset] at hRD
      exact ⟨hvD, hRD⟩
  -- the value, when there is one
  have hsome : ∀ C, step3F F H L G G' X X' W W' = some C →
      C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
        C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
          (span ℝ ((X'.map (realize b')).toFinset : Set E))
          (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
    intro C hC
    simp only [step3F, Option.bind_eq_some_iff] at hC
    obtain ⟨C₁, h₁, C₂, h₂, ⟨r, gs⟩, hp, hC⟩ := hC
    obtain ⟨hvD, hRD⟩ := (hcalls C₁ C₂ h₁ h₂).2 r gs hp
    exact (rebaseList_spec H hb hb' hbli hvD hRD).2 C hC
  refine ⟨⟨fun hnone => ?_, fun hempty => ?_⟩, hsome⟩
  · -- a `none` means an empty transporter
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨⟨f, hf, g, hg, -⟩, -⟩ := (mem_pointTransporter_iff_cut
      (T := ((cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
        (span ℝ (realize b '' {x | x ∈ W})) : AddSubgroup E) : Set E))
      (fun x hx => hx.1) hK₁.symm
      (T' := ((cutLattice (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
        (span ℝ (realize b' '' {x | x ∈ W'})) : AddSubgroup E) : Set E))
      (fun x hx => hx.1) hK₁'.symm
      ((calc span ℝ (realize b '' {x | x ∈ W}) =
            latticeSpan (cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
              (span ℝ (realize b '' {x | x ∈ W}))) := hK₁.symm
          _ ≤ latticeSpan (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)) :=
            span_mono fun x hx => hx.1).trans_eq (latticeSpan_closure _))
      hint u).1 hu
    rcases h₁ : L (sectionBasis H G (spanBasis H X) W) (sectionBasis H G' (spanBasis H X') W')
      with _ | C₁
    · rw [hL₁n.1 h₁] at hf
      exact hf
    rcases h₂ : L (projBasis H G (spanBasis H X) W) (projBasis H G' (spanBasis H X') W')
      with _ | C₂
    · rw [hL₂n.1 h₂] at hg
      exact hg
    obtain ⟨hrun, hrun'⟩ := hcalls C₁ C₂ h₁ h₂
    rcases hp : F.run G G' (C₁.prod C₂) (X.map fun x => (0, [x])) (X'.map fun x => (0, [x]))
      with _ | ⟨r, gs⟩
    · have h0 := hrun.1 hp
      rw [h0] at hu
      exact hu
    · obtain ⟨hvD, hRD⟩ := hrun' r gs hp
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 (rebaseList_spec H hb hb' hbli hvD hRD).1
      have hval : step3F F H L G G' X X' W W' = some C := by
        rw [step3F_eq_of_some h₁ h₂, hp]
        exact hC
      rw [hval] at hnone
      exact Option.some_ne_none C hnone
  · -- an empty transporter gives `none`
    rcases h : step3F F H L G G' X X' W W' with _ | C
    · rfl
    · exfalso
      obtain ⟨hv, -, hR⟩ := hsome C h
      obtain ⟨u, hu⟩ := CosetF.realized_nonempty hb hv hb'
      obtain ⟨hV, hV', hT⟩ := CosetF.realizes_iff.1 hR
      have hmem : u.congr hV.symm hV'.symm ∈
          pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset := by
        rw [hT]
        exact hu
      rw [hempty] at hmem
      exact hmem

/-- **Step 3 of `Shell_D` at the cuts of Step 2, correctness.** As `step3F_spec_of_cut`, for `W`,
`W'` realizing the real cuts `realCut Xr ρ` and `realCut X'r ρ'` with `ρ² = ρ'²` (as returned by
Lemma 7 in Step 2, `span_realize_of_branchF_eq_cut`): the hypotheses of Eq. (13) then hold
(`latticeSpan_cutLattice_realCut`, `map_realCut`, `realCut_eq_of_sq_eq`). -/
theorem step3F_spec_of_realCut (F : PointFilter) (H : HermiteOracle)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hQ' : IsRationalForm Q')
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')}
    {W : List (Vec n)} {W' : List (Vec n')}
    (hL₁ : LatticeCallSpec G G' b b' L (sectionBasis H G (spanBasis H X) W)
      (sectionBasis H G' (spanBasis H X') W'))
    (hL₂ : LatticeCallSpec G G' b b' L (projBasis H G (spanBasis H X) W)
      (projBasis H G' (spanBasis H X') W'))
    {ρ ρ' : ℝ} (hρρ' : ρ ^ 2 = ρ' ^ 2)
    (hW : span ℝ (realize b '' {x | x ∈ W}) = realCut (X.map (realize b)).toFinset ρ)
    (hW' : span ℝ (realize b' '' {x | x ∈ W'}) = realCut (X'.map (realize b')).toFinset ρ') :
    (step3F F H L G G' X X' W W' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step3F F H L G G' X X' W W' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) :=
  step3F_spec_of_cut F H hQ hb hbQ hbli hQ' hb' hbQ' hbli' hL₁ hL₂
    (by rw [hW]; exact latticeSpan_cutLattice_realCut _ ρ)
    (by rw [hW']; exact latticeSpan_cutLattice_realCut _ ρ')
    (fun u hu => by rw [hW, hW', ← realCut_eq_of_sq_eq _ hρρ']; exact map_realCut hu ρ)

/-- **Step 3 of `Shell_D` in the Step 3 branch, correctness.** If Steps 1–2 select Step 3,
`branchF O H D G G' X X' rho2 rho2' = .cut3 W W'` (for duplicate-free `X`, `X'` and `ρ² = rho2`),
then, with `L` correct on the two sub-instances, `step3F` returns `none` exactly when
`Iso(Xr, X'r) = ∅`, and otherwise a valid compact coset with reference basis `spanBasis H X`
realizing `Iso(Xr, X'r)`. -/
theorem step3F_spec_of_branchF_eq_cut3 (F : PointFilter) (O : ShrunkSubspaceOracle)
    (H : HermiteOracle) {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hQ' : IsRationalForm Q')
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')}
    (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2)
    {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF O H D G G' X X' rho2 rho2' = .cut3 W W')
    (hL₁ : LatticeCallSpec G G' b b' L (sectionBasis H G (spanBasis H X) W)
      (sectionBasis H G' (spanBasis H X') W'))
    (hL₂ : LatticeCallSpec G G' b b' L (projBasis H G (spanBasis H X) W)
      (projBasis H G' (spanBasis H X') W')) :
    (step3F F H L G G' X X' W W' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step3F F H L G G' X X' W W' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  have hne : branchF O H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF O H D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hrho : rho2 = rho2' := (branchTestsPass_of_branchF hne hnl).rho2_eq
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hrho]
  obtain ⟨hW, hW'⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inl hbr)
  exact step3F_spec_of_realCut F H hQ hb hbQ hbli hQ' hb' hbQ' hbli' hL₁ hL₂ rfl hW hW'

end Correctness

end Algorithm

end SingleExponentialLIP
