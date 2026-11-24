import SingleExponentialLIP.Algorithm.CanonTransporter
import SingleExponentialLIP.Algorithm.Lemma10F
import SingleExponentialLIP.Algorithm.RecursionF

/-!
# Corollary 1 (filtering by point records) at Level F

This module implements the interface `PointFilter` of `Algorithm/Interfaces.lean`, the paper's
**Corollary 1** (*Filtering by point records*, Section 4): "Let `X`, `Y` be explicit finite sets of
colored ordered tuples of rational vectors in source and target spaces, respectively, with colors
fixed. Given a rational isometry `a` to the target, the set `{u ∈ aG : uX = Y}` is computable as a
compact coset". The proof in the paper:

  "Put `Y₀ = a⁻¹Y`. Choose `J`, `ρ`, `Ω` and a transversal `T` by Lemma 10. For `t ∈ T` put
  `Y_t = t⁻¹Y₀`. We compute `J_{X→Y_t}` on the domain `Ω`. [...] Converting its generators and the
  representative back to matrices gives `J_{X→Y_t} = h_t J_X`. Let `T⁺ = {t ∈ T : J_{X→Y_t} ≠ ∅}`.
  For empty `T⁺` return the empty set. Otherwise choose `v ∈ {t h_t : t ∈ T⁺}`. The disjoint coset
  union yields `G_{X→Y₀} = ⨆_{t∈T⁺} t h_t J_X`, `G_X = ⟨J_X, v⁻¹ t h_t (t ∈ T⁺)⟩`. Indeed
  `v⁻¹ G_{X→Y₀} = G_X`. Return `a v G_X`. Retaining a generator only when it enlarges the subgroup
  leaves at most `log₂ |G| ≤ d² log₂ 3` generators."

The inner step (`J_{X→Y_t}` by canonical labeling, [SW19]) is `jTransporterF`
(`Algorithm/CanonTransporter.lean`), and Lemma 10 is `Lemma10.lemma10F`
(`Algorithm/Lemma10F.lean`). This file adds the outer loop and the translation between the
ambient records of the interface and the coordinate records of the reference lattice.

## Coordinates

A compact coset `C : CosetF n n'` has the reference basis `C.src` (source coordinates), the images
`C.rep = a(C.src)` (target coordinates) and generators `C.gens` of `G ≤ GL_d(ℤ)` acting on
coordinate columns; its elements act on the basis by `C.image g = a ∘ g`. A source record `(c, z)`
of `X` (vectors in the span of `C.src`) becomes the coordinate record of `z` in `C.src`
(`PointFilterF.coordRecords`, exact solving by `coordsIn`), and a target record of `Y` becomes its
coordinate record in `C.rep`: this is `Y₀ = a⁻¹Y` in coordinates. If some vector of `Y` lies
outside the span of `C.rep`, no element of `aG` carries `X` onto `Y` (every image lies in that
span), and the answer is `none`. The translation (`PointFilterF.recordsMatch_image_iff`) is
`RecordsMatch C.src (C.image g) X Y ↔ MapsRecords g X₀ Y₀`: through `mapRecordsF = embRec ∘
coordRecords` (`mapRecordsF_eq_map`), `embRec (a ∘ g) = embRec a ∘ recAct g` (`embRec_image`),
`Y = embRec a Y₀` (`eq_map_embRec_of_coordRecords_eq_some`), and injectivity of `embRec a`
(the representative images of a valid coset with positive definite Gram matrix are independent).

## The procedure

* `PointFilterF.hitsF`: for each `t ∈ T`, `jTransporterF` on `X₀` and `Y_t = t⁻¹ Y₀`; the pairs
  `(t h_t, generators of J_X)` over the nonempty transporters (`T⁺`).
* `PointFilterF.assembleF`: `none` for no pair; otherwise `v = t₀ h_{t₀}` (the first pair) and the
  generators `J_X` and `v⁻¹ t h_t` of `G_X`, pruned by strict enlargement (`matPrune`).
* `PointFilterF.coordFilterF`: Lemma 10 (`Lemma10.lemma10F`) on `C.gens`, then the two steps
  above: Corollary 1 in coordinates.
* `pointFilterF`: coordinates of `X` and `Y`, `coordFilterF`, and the output `(C.image v, gens)`:
  the representative images of `a v` and the generators of `G_X` over the same basis.

## Main results

* `PointFilterF.coordFilterF_spec` (Corollary 1 in coordinates): `none` iff no `g ∈ G` maps `X₀`
  onto `Y₀`; otherwise `v ∈ G`, generators in `G` generating `G_X = {g ∈ G : g X₀ = X₀}`,
  `{g ∈ G : g X₀ = Y₀} = v G_X`, and the generator list strictly enlarging.
* `pointFilterF_spec`: exactly `PointFilter.spec` for `pointFilterF`, under `HalasiMaroti`,
  `GuralnickKantor` and `RobinsonBound` (the hypotheses of Lemma 10). It follows from
  `pointFilterF_spec_of_valid`, which drops the interface's hypothesis that the source records lie
  in the span of `C.src` (outside it, `coordRecords` and `mapRecordsF` both fail, so `none` is
  correct: `not_recordsMatch_of_coordRecords_eq_none`).
* `length_pointFilterF_le`: the returned generators number at most `log₂ |G_X|`, and
  `|G_X| ≤ 3^{d²}` (Lemma 8).
* `pointFilterOf`: the `PointFilter` built from `pointFilterF`, and
  `isCompactIso_lipF_pointFilterOf`: Theorem 1's output specification for `lipF` with this point
  filter, so the final theorem no longer takes a `PointFilter`.

## Notes on the paper's argument

No gap. Points made explicit here:

* The union step only uses that `T` covers the left cosets of `J` in `G` (`T_cover`, with
  `T ⊆ G` and `J ≤ G`); disjointness of the union (`T_distinct`) is not needed for correctness.
* `J_X` is the same subgroup for every `t ∈ T⁺` (each `jTransporterF` call returns generators of
  `{g ∈ J : g X₀ = X₀}`), so the generators of one call serve for all; the paper's
  `G_X = ⟨J_X, v⁻¹ t h_t (t ∈ T⁺)⟩` then holds (`assembleF_spec`): `⊆` since `v` and `t h_t` both
  map `X₀` onto `Y₀`, `⊇` since for `g ∈ G_X`, `v g = t j` with `j ∈ J_{X→Y_t} = h_t J_X`.
* `Y₀ = a⁻¹Y` presupposes that `Y` lies in the target span `a(V)`; otherwise the transporter is
  empty, which the procedure detects from the failed coordinate computation.
-/

namespace SingleExponentialLIP.Algorithm

open Submodule CanonTransporter
open scoped Pointwise Matrix

namespace PointFilterF

/-! ### Lists and injective maps -/

/-- Under an injective map, two lists have the same image set iff they have the same set. -/
theorem forall_mem_map_iff_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (l₁ l₂ : List α) : (∀ b, b ∈ l₁.map f ↔ b ∈ l₂.map f) ↔ ∀ a, a ∈ l₁ ↔ a ∈ l₂ := by
  constructor
  · intro h a
    rw [← List.mem_map_of_injective hf, h, List.mem_map_of_injective hf]
  · intro h b
    simp only [List.mem_map, h]

/-! ### Coordinates of records -/

section Coordinates

variable {d k k' : ℕ}

/-- The coordinates in the family `B` of the vectors of a record set (colors kept), by exact
solving (`coordsIn`); `none` if some vector lies outside the span of `B`. -/
def coordRecords (B : Fin d → Vec k) : List (Record k) → Option (List (Record d))
  | [] => some []
  | r :: rs => do
    let t ← r.2.mapM (coordsIn B)
    let ts ← coordRecords B rs
    pure ((r.1, t) :: ts)

/-- The vector with coordinates `c` in the family `w`: `Σᵢ cᵢ • wᵢ`. -/
def embVec (w : Fin d → Vec k) (c : Fin d → ℚ) : Vec k :=
  ∑ i, c i • w i

/-- A coordinate record read in the family `w`: each coordinate vector `c` becomes `Σᵢ cᵢ • wᵢ`,
the color is kept. -/
def embRec (w : Fin d → Vec k) (r : Record d) : Record k :=
  (r.1, r.2.map (embVec w))

/-- `linApplyF` is `coordsIn` followed by `embVec`. -/
theorem linApplyF_eq_map (B : Fin d → Vec k) (w : Fin d → Vec k') (x : Vec k) :
    linApplyF B w x = (coordsIn B x).map (embVec w) :=
  rfl

/-- Mapping a tuple by `linApplyF` is mapping its coordinates by `embVec`. -/
theorem mapM_linApplyF (B : Fin d → Vec k) (w : Fin d → Vec k') :
    ∀ l : List (Vec k),
      l.mapM (linApplyF B w) = (l.mapM (coordsIn B)).map (List.map (embVec w))
  | [] => rfl
  | x :: l => by
    rw [List.mapM_cons, List.mapM_cons, mapM_linApplyF B w l, linApplyF_eq_map]
    rcases coordsIn B x with _ | c <;> rcases l.mapM (coordsIn B) with _ | cs <;> rfl

/-- **`mapRecordsF` in coordinates**: the image of a record set under the linear map sending
`B i ↦ w i` is the coordinate record set read in `w`. -/
theorem mapRecordsF_eq_map (B : Fin d → Vec k) (w : Fin d → Vec k') :
    ∀ X : List (Record k), mapRecordsF B w X = (coordRecords B X).map (List.map (embRec w))
  | [] => rfl
  | r :: rs => by
    simp only [mapRecordsF, coordRecords]
    rw [mapM_linApplyF, mapRecordsF_eq_map B w rs]
    rcases r.2.mapM (coordsIn B) with _ | t <;> rcases coordRecords B rs with _ | ts <;> rfl

/-- Successful coordinates of a tuple represent it. -/
theorem eq_map_of_mapM_coordsIn_eq_some (B : Fin d → Vec k) :
    ∀ {l : List (Vec k)} {l' : List (Fin d → ℚ)},
      l.mapM (coordsIn B) = some l' → l = l'.map (embVec B)
  | [], l', h => by
    have h' : ([] : List (Fin d → ℚ)) = l' := Option.some.inj h
    subst h'
    rfl
  | x :: l, l', h => by
    rw [List.mapM_cons] at h
    rcases hx : coordsIn B x with _ | c
    · rw [hx] at h
      cases h
    · rcases hl : l.mapM (coordsIn B) with _ | cs
      · rw [hx, hl] at h
        cases h
      · rw [hx, hl] at h
        have h' : c :: cs = l' := Option.some.inj h
        subst h'
        rw [List.map_cons, ← eq_map_of_mapM_coordsIn_eq_some B hl]
        exact congrArg (· :: l) (sum_smul_of_coordsIn_eq_some hx).symm

/-- **Successful coordinates of a record set represent it**: `Y = embRec B Y₀`. -/
theorem eq_map_embRec_of_coordRecords_eq_some (B : Fin d → Vec k) :
    ∀ {Y : List (Record k)} {Y₀ : List (Record d)},
      coordRecords B Y = some Y₀ → Y = Y₀.map (embRec B)
  | [], Y₀, h => by
    have h' : ([] : List (Record d)) = Y₀ := Option.some.inj h
    subst h'
    rfl
  | r :: rs, Y₀, h => by
    simp only [coordRecords] at h
    rcases ht : r.2.mapM (coordsIn B) with _ | t
    · rw [ht] at h
      cases h
    · rcases hts : coordRecords B rs with _ | ts
      · rw [ht, hts] at h
        cases h
      · rw [ht, hts] at h
        have h' : (r.1, t) :: ts = Y₀ := Option.some.inj h
        subst h'
        rw [List.map_cons, ← eq_map_embRec_of_coordRecords_eq_some B hts]
        show r :: rs = (r.1, t.map (embVec B)) :: rs
        rw [← eq_map_of_mapM_coordsIn_eq_some B ht]

/-- Coordinates of a tuple in the span exist. -/
theorem exists_mapM_coordsIn_eq_some (B : Fin d → Vec k) :
    ∀ {l : List (Vec k)}, (∀ x ∈ l, x ∈ span ℚ (Set.range B)) →
      ∃ l', l.mapM (coordsIn B) = some l'
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    rcases hx : coordsIn B x with _ | c
    · exact absurd ((mem_span_range_iff_exists_fun ℚ).1 (h x List.mem_cons_self))
        (coordsIn_eq_none_iff.1 hx)
    · obtain ⟨cs, hcs⟩ :=
        exists_mapM_coordsIn_eq_some B fun y hy => h y (List.mem_cons_of_mem x hy)
      exact ⟨c :: cs, by rw [List.mapM_cons, hx, hcs]; rfl⟩

/-- **Coordinates of a record set in the span exist.** -/
theorem exists_coordRecords_eq_some (B : Fin d → Vec k) :
    ∀ {X : List (Record k)}, (∀ r ∈ X, ∀ x ∈ r.2, x ∈ span ℚ (Set.range B)) →
      ∃ X₀, coordRecords B X = some X₀
  | [], _ => ⟨[], rfl⟩
  | r :: rs, h => by
    obtain ⟨t, ht⟩ := exists_mapM_coordsIn_eq_some B (h r List.mem_cons_self)
    obtain ⟨ts, hts⟩ :=
      exists_coordRecords_eq_some B fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    refine ⟨(r.1, t) :: ts, ?_⟩
    simp only [coordRecords]
    rw [ht, hts]
    rfl

/-- If the coordinates of a record set fail, some vector lies outside the span. -/
theorem exists_not_mem_span_of_coordRecords_eq_none (B : Fin d → Vec k) {Y : List (Record k)}
    (h : coordRecords B Y = none) : ∃ r ∈ Y, ∃ y ∈ r.2, y ∉ span ℚ (Set.range B) := by
  by_contra hc
  obtain ⟨Y₀, hY₀⟩ := exists_coordRecords_eq_some B fun r hr y hy =>
    Classical.byContradiction fun hy' => hc ⟨r, hr, y, hy, hy'⟩
  rw [hY₀] at h
  cases h

/-- Combinations of the columns of `w A` are combinations of `w` with coefficients `A c`. -/
theorem embVec_colComb (w : Fin d → Vec k) (A : Matrix (Fin d) (Fin d) ℚ) (c : Fin d → ℚ) :
    embVec (colComb w A) c = embVec w (A *ᵥ c) :=
  sum_smul_colComb w A c

/-- `embVec w` is injective for an independent family. -/
theorem embVec_injective {w : Fin d → Vec k} (hw : LinearIndependent ℚ w) :
    Function.Injective (embVec w) := by
  intro c c' h
  funext i
  have h0 : ∑ j, (c j - c' j) • w j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hw _ h0 i)

/-- `embRec w` is injective for an independent family. -/
theorem embRec_injective {w : Fin d → Vec k} (hw : LinearIndependent ℚ w) :
    Function.Injective (embRec w) := by
  rintro ⟨a, l⟩ ⟨a', l'⟩ h
  simp only [embRec, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [(List.map_injective_iff.2 (embVec_injective hw)) h2]

/-- `embVec w c` lies in the span of `w`. -/
theorem embVec_mem_span (w : Fin d → Vec k) (c : Fin d → ℚ) :
    embVec w c ∈ span ℚ (Set.range w) :=
  (mem_span_range_iff_exists_fun ℚ).2 ⟨c, rfl⟩

/-- `RecordsMatch` as an equality of membership predicates. -/
theorem recordsMatch_iff_forall_mem (src : Fin d → Vec k) (w : Fin d → Vec k')
    (X : List (Record k)) (Y : List (Record k')) :
    RecordsMatch src w X Y ↔ ∃ X', mapRecordsF src w X = some X' ∧ ∀ r, r ∈ X' ↔ r ∈ Y := by
  unfold RecordsMatch
  refine exists_congr fun X' => and_congr_right fun _ => ?_
  rw [Finset.ext_iff]
  simp only [List.mem_toFinset]

/-- **Sources outside the span**: if some vector of `X` lies outside the span of `src`
(`coordRecords` fails), no linear map from the span carries `X` onto `Y` (`mapRecordsF` fails). -/
theorem not_recordsMatch_of_coordRecords_eq_none {src : Fin d → Vec k} {X : List (Record k)}
    (hX : coordRecords src X = none) (w : Fin d → Vec k') (Y : List (Record k')) :
    ¬ RecordsMatch src w X Y := by
  rintro ⟨X', hX', -⟩
  rw [mapRecordsF_eq_map, hX] at hX'
  cases hX'

end Coordinates

/-! ### Records under the elements of a compact coset -/

section CosetRecords

variable {n n' : ℕ}

/-- **The element `a ∘ g` on coordinate records**: reading a coordinate record in the images
`C.image g` is reading its image under `g` in the representative images `C.rep`. -/
theorem embRec_image (C : CosetF n n') (g : GL (Fin C.d) ℤ) (r : Record C.d) :
    embRec (C.image g) r = embRec C.rep (recAct g r) := by
  simp only [embRec, recAct, tupAct, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [CosetF.image_eq_colComb]
  exact embVec_colComb C.rep (ratMat g.1) c

/-- **The image of a record set under `a ∘ g`**, through the coordinates in `C.src`. -/
theorem mapRecordsF_image (C : CosetF n n') (g : GL (Fin C.d) ℤ) (X : List (Record n)) :
    mapRecordsF C.src (C.image g) X =
      (coordRecords C.src X).map fun X₀ => (X₀.map (recAct g)).map (embRec C.rep) := by
  rw [mapRecordsF_eq_map]
  rcases coordRecords C.src X with _ | X₀
  · rfl
  · rw [Option.map_some, Option.map_some, List.map_map]
    exact congrArg some (List.map_congr_left fun r _ => embRec_image C g r)

/-- **The translation between ambient and coordinate records**: for independent representative
images, coordinates `X₀` of `X` in `C.src` and `Y₀` of `Y` in `C.rep` (`Y₀ = a⁻¹ Y`), the element
`a ∘ g` carries `X` onto `Y` iff `g` maps `X₀` onto `Y₀`. -/
theorem recordsMatch_image_iff {C : CosetF n n'} (hrep : LinearIndependent ℚ C.rep)
    {X : List (Record n)} {Y : List (Record n')} {X₀ Y₀ : List (Record C.d)}
    (hX : coordRecords C.src X = some X₀) (hY : coordRecords C.rep Y = some Y₀)
    (g : GL (Fin C.d) ℤ) : RecordsMatch C.src (C.image g) X Y ↔ MapsRecords g X₀ Y₀ := by
  obtain rfl := eq_map_embRec_of_coordRecords_eq_some C.rep hY
  rw [recordsMatch_iff_forall_mem, mapRecordsF_image, hX, Option.map_some]
  constructor
  · rintro ⟨X', hX', h⟩
    obtain rfl := Option.some.inj hX'
    exact (forall_mem_map_iff_of_injective (embRec_injective hrep) _ _).1 h
  · intro h
    exact ⟨_, rfl, (forall_mem_map_iff_of_injective (embRec_injective hrep) _ _).2 h⟩

/-- **Targets outside the span**: if some vector of `Y` lies outside the span of the
representative images, no element `a ∘ g` carries `X` onto `Y`. -/
theorem not_recordsMatch_image_of_coordRecords_eq_none {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} (hY : coordRecords C.rep Y = none) (g : GL (Fin C.d) ℤ) :
    ¬ RecordsMatch C.src (C.image g) X Y := by
  obtain ⟨r, hr, y, hy, hyspan⟩ := exists_not_mem_span_of_coordRecords_eq_none C.rep hY
  rw [recordsMatch_iff_forall_mem, mapRecordsF_image]
  rintro ⟨X', hX', h⟩
  obtain ⟨X₀, -, rfl⟩ := Option.map_eq_some_iff.1 hX'
  obtain ⟨r₀, -, rfl⟩ := List.mem_map.1 ((h r).2 hr)
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
  exact hyspan (embVec_mem_span C.rep c)

end CosetRecords

/-! ### The transporter in `G` from transporters in `J` -/

section Transporter

variable {d m : ℕ}

/-- `h` maps `Y` onto `h Y`. -/
theorem mapsRecords_map_recAct (h : GL (Fin d) ℤ) (Y : List (Record d)) :
    MapsRecords h Y (Y.map (recAct h)) :=
  fun _ => Iff.rfl

/-- `t` maps `t⁻¹ Y` onto `Y`. -/
theorem mapsRecords_map_recAct_inv (t : GL (Fin d) ℤ) (Y : List (Record d)) :
    MapsRecords t (Y.map (recAct t⁻¹)) Y := by
  simpa only [inv_inv] using (mapsRecords_map_recAct t⁻¹ Y).inv

/-- The stabilizer `G_X = {g ∈ G : g X = X}` of a record set in `G = ⟨S⟩`. -/
def stabilizerOf (S : List (GL (Fin d) ℤ)) (X : List (Record d)) :
    Subgroup (GL (Fin d) ℤ) where
  carrier := {g | g ∈ closureList S ∧ MapsRecords g X X}
  mul_mem' := fun {_ _} ha hb => ⟨mul_mem ha.1 hb.1, hb.2.trans ha.2⟩
  one_mem' := ⟨one_mem _, MapsRecords.one X⟩
  inv_mem' := fun {_} ha => ⟨inv_mem ha.1, ha.2.inv⟩

/-- **The transversal loop** of Corollary 1: for each `t ∈ T`, the transporter
`J_{X→Y_t} = h_t J_X` with `Y_t = t⁻¹ Y` (`jTransporterF`); the pairs `(t h_t, generators of J_X)`
over the nonempty transporters, `t ∈ T⁺`. -/
def hitsF (CL : CanonLabelingOracle) (M : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (T : List (GL (Fin d) ℤ))
    (X Y : List (Record d)) : List (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) :=
  T.filterMap fun t =>
    (jTransporterF CL M Q gens perms X (Y.map (recAct t⁻¹))).map fun p => (t * p.1, p.2)

/-- **The union step** of Corollary 1: `none` for no pair; otherwise `v = t₀ h_{t₀}` from the
first pair and generators of `G_X = ⟨J_X, v⁻¹ t h_t (t ∈ T⁺)⟩` (the generators of `J_X` from the
first pair and the `v⁻¹ t h_t`), pruned by strict enlargement (`matPrune`). -/
def assembleF (M : MembershipOracle) :
    List (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) → Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ))
  | [] => none
  | (v, H) :: rest => some (v, matPrune M [] (H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1))

/-- **The transversal loop is correct**: for `J = ⟨gens⟩ ≤ G = ⟨S⟩` with a faithful action as in
Lemma 10 and a list `T ⊆ G` covering the left cosets of `J`, every pair `(w, H)` of `hitsF` has
`w ∈ G`, `w X = Y` and `⟨H⟩ = J_X`, and every `g ∈ G` with `g X = Y` lies in `w ⟨H⟩` for some
pair. -/
theorem hitsF_spec (CL : CanonLabelingOracle) (M : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S gens T : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin m)}
    (hgensQ : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    (hJ : ∀ x ∈ closureList gens, x ∈ closureList S) (hT : ∀ t ∈ T, t ∈ closureList S)
    (hcov : ∀ g ∈ closureList S, ∃ t ∈ T, t⁻¹ * g ∈ closureList gens) (X Y : List (Record d)) :
    (∀ p ∈ hitsF CL M Q gens perms T X Y, p.1 ∈ closureList S ∧ MapsRecords p.1 X Y) ∧
    (∀ p ∈ hitsF CL M Q gens perms T X Y, ∀ g,
      g ∈ closureList p.2 ↔ g ∈ closureList gens ∧ MapsRecords g X X) ∧
    (∀ g ∈ closureList S, MapsRecords g X Y →
      ∃ p ∈ hitsF CL M Q gens perms T X Y, p.1⁻¹ * g ∈ closureList p.2) := by
  have hspec := fun t : GL (Fin d) ℤ =>
    jTransporterF_spec CL M hQ hgensQ hρ X (Y.map (recAct t⁻¹))
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun g hg hgXY => ?_⟩
  · obtain ⟨t, ht, hq⟩ := List.mem_filterMap.1 hp
    obtain ⟨⟨h, H⟩, hjt, rfl⟩ := Option.map_eq_some_iff.1 hq
    obtain ⟨hhJ, -, -, hset⟩ := (hspec t).2 h H hjt
    have hh : h ∈ {g | g ∈ closureList gens ∧ MapsRecords g X (Y.map (recAct t⁻¹))} := by
      rw [hset]
      exact Set.mem_smul_set.2 ⟨1, one_mem _, mul_one h⟩
    exact ⟨mul_mem (hT t ht) (hJ h hhJ), hh.2.trans (mapsRecords_map_recAct_inv t Y)⟩
  · obtain ⟨t, ht, hq⟩ := List.mem_filterMap.1 hp
    obtain ⟨⟨h, H⟩, hjt, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact ((hspec t).2 h H hjt).2.2.1
  · obtain ⟨t, ht, htg⟩ := hcov g hg
    have hj : MapsRecords (t⁻¹ * g) X (Y.map (recAct t⁻¹)) :=
      hgXY.trans (mapsRecords_map_recAct t⁻¹ Y)
    rcases hjt : jTransporterF CL M Q gens perms X (Y.map (recAct t⁻¹)) with _ | ⟨h, H⟩
    · exact absurd ⟨t⁻¹ * g, htg, hj⟩ ((hspec t).1.1 hjt)
    · obtain ⟨-, -, -, hset⟩ := (hspec t).2 h H hjt
      have hmem : t⁻¹ * g ∈ h • (closureList H : Set (GL (Fin d) ℤ)) := by
        rw [← hset]
        exact ⟨htg, hj⟩
      obtain ⟨u, hu, hu'⟩ := Set.mem_smul_set.1 hmem
      refine ⟨(t * h, H), List.mem_filterMap.2 ⟨t, ht, by rw [hjt]; rfl⟩, ?_⟩
      have hu'' : (t * h)⁻¹ * g = u := by
        rw [mul_inv_rev, mul_assoc, ← hu', smul_eq_mul, inv_mul_cancel_left]
      rw [hu'']
      exact hu

/-- **The union step is correct**: under the conclusions of `hitsF_spec` (for `J = ⟨Jg⟩ ≤ G`),
`assembleF` is `none` iff no `g ∈ G` maps `X` onto `Y`; otherwise it returns `v ∈ G` and a strictly
enlarging list of generators in `G` of `G_X = {g ∈ G : g X = X}`, with
`{g ∈ G : g X = Y} = v G_X`. -/
theorem assembleF_spec (M : MembershipOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S Jg : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    (hJ : ∀ x ∈ closureList Jg, x ∈ closureList S) {X Y : List (Record d)}
    {hits : List (GL (Fin d) ℤ × List (GL (Fin d) ℤ))}
    (h1 : ∀ p ∈ hits, p.1 ∈ closureList S ∧ MapsRecords p.1 X Y)
    (h2 : ∀ p ∈ hits, ∀ g, g ∈ closureList p.2 ↔ g ∈ closureList Jg ∧ MapsRecords g X X)
    (h3 : ∀ g ∈ closureList S, MapsRecords g X Y → ∃ p ∈ hits, p.1⁻¹ * g ∈ closureList p.2) :
    (assembleF M hits = none ↔ ¬∃ g ∈ closureList S, MapsRecords g X Y) ∧
    ∀ v gs, assembleF M hits = some (v, gs) →
      v ∈ closureList S ∧ (∀ x ∈ gs, x ∈ closureList S) ∧
      (∀ g, g ∈ closureList gs ↔ g ∈ closureList S ∧ MapsRecords g X X) ∧
      {g | g ∈ closureList S ∧ MapsRecords g X Y} = v • (closureList gs : Set (GL (Fin d) ℤ)) ∧
      IsStrictEnlargement gs := by
  rcases hits with _ | ⟨⟨v, H⟩, rest⟩
  · refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun v gs h => by cases h⟩
    rintro ⟨g, hg, hgXY⟩
    obtain ⟨p, hp, -⟩ := h3 g hg hgXY
    cases hp
  · have hv := h1 (v, H) List.mem_cons_self
    have hLmem : ∀ x ∈ H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1,
        x ∈ closureList S ∧ MapsRecords x X X := by
      intro x hx
      rcases List.mem_append.1 hx with hxH | hxw
      · have h := (h2 (v, H) List.mem_cons_self x).1 (Subgroup.subset_closure hxH)
        exact ⟨hJ x h.1, h.2⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hxw
        have hp1 := h1 p hp
        exact ⟨mul_mem (inv_mem hv.1) hp1.1, hp1.2.trans hv.2.inv⟩
    have hLQ : ∀ x ∈ H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1, IsQIsometry Q x :=
      fun x hx => closure_le_aut hS (hLmem x hx).1
    obtain ⟨hcl, hsub, hse⟩ := matPrune_spec M hQ (H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1)
      [] (fun x hx => by cases hx) hLQ
    rw [List.nil_append] at hcl
    have hchar : ∀ g, g ∈ closureList (matPrune M [] (H ++ ((v, H) :: rest).map
        fun p => v⁻¹ * p.1)) ↔ g ∈ closureList S ∧ MapsRecords g X X := by
      intro g
      rw [closureList, hcl]
      constructor
      · intro hg
        exact (Subgroup.closure_le (stabilizerOf S X)).2 (fun x hx => hLmem x hx) hg
      · rintro ⟨hgS, hgX⟩
        obtain ⟨p, hp, hpg⟩ := h3 (v * g) (mul_mem hv.1 hgS) (hgX.trans hv.2)
        have hpH : p.1⁻¹ * (v * g) ∈ closureList H :=
          (h2 (v, H) List.mem_cons_self _).2 ((h2 p hp _).1 hpg)
        have h1L : v⁻¹ * p.1 ∈ Subgroup.closure
            {x | x ∈ H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1} :=
          Subgroup.subset_closure (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))
        have h2L : p.1⁻¹ * (v * g) ∈ Subgroup.closure
            {x | x ∈ H ++ ((v, H) :: rest).map fun p => v⁻¹ * p.1} :=
          Subgroup.closure_mono (fun x hx => List.mem_append_left _ hx) hpH
        have h12 := mul_mem h1L h2L
        rwa [show v⁻¹ * p.1 * (p.1⁻¹ * (v * g)) = g by group] at h12
    refine ⟨⟨fun h => (by cases h), fun h => absurd ⟨v, hv.1, hv.2⟩ h⟩, ?_⟩
    rintro v' gs h
    simp only [assembleF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hv.1, fun x hx => ?_, hchar, setOf_mapsRecords_eq_smul hv.1 hv.2 hchar,
      hse IsStrictEnlargement.nil⟩
    rcases hsub x hx with h | h
    · cases h
    · exact (hLmem x h).1

/-- **The transversal loop and union for a given output of Lemma 10.** -/
def filterWithF (CL : CanonLabelingOracle) (M : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (out : Lemma10.Lemma10Out d) (X Y : List (Record d)) :
    Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) :=
  assembleF M (hitsF CL M Q out.gens out.perms out.T X Y)

/-- **Corollary 1 in coordinates, for any output of Lemma 10**: for `Q`-isometries `S` of a
positive definite `Q` and an output `out` of Lemma 10 for `G = ⟨S⟩` (`IsLemma10Output`),
`filterWithF` computes `{g ∈ G : g X = Y}` as a compact coset `v G_X`. -/
theorem filterWithF_spec (CL : CanonLabelingOracle) (M : MembershipOracle)
    {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {S : List (GL (Fin d) ℤ)}
    (hS : ∀ s ∈ S, IsQIsometry Q s) {out : Lemma10.Lemma10Out d}
    {ρ : GL (Fin d) ℤ → Equiv.Perm (Fin out.m)} (h10 : Lemma10.IsLemma10Output S out ρ)
    (X Y : List (Record d)) :
    (filterWithF CL M Q out X Y = none ↔ ¬∃ g ∈ closureList S, MapsRecords g X Y) ∧
    ∀ v gs, filterWithF CL M Q out X Y = some (v, gs) →
      v ∈ closureList S ∧ (∀ x ∈ gs, x ∈ closureList S) ∧
      (∀ g, g ∈ closureList gs ↔ g ∈ closureList S ∧ MapsRecords g X X) ∧
      {g | g ∈ closureList S ∧ MapsRecords g X Y} = v • (closureList gs : Set (GL (Fin d) ℤ)) ∧
      IsStrictEnlargement gs := by
  have hJ : ∀ x ∈ closureList out.gens, x ∈ closureList S := fun x hx =>
    (Subgroup.closure_le _).2 (fun g hg => h10.gens_mem g hg) hx
  have hgensQ : ∀ g ∈ out.gens, IsQIsometry Q g := fun g hg =>
    closure_le_aut hS (h10.gens_mem g hg)
  have hρ : IsFaithfulRep out.gens out.perms ρ := ⟨h10.map_mul, h10.injOn, h10.perms_eq⟩
  obtain ⟨h1, h2, h3⟩ := hitsF_spec CL M hQ hgensQ hρ hJ h10.T_mem h10.T_cover X Y
  exact assembleF_spec M hQ hS hJ h1 h2 h3

/-- **Corollary 1 in coordinates** (Level F): Lemma 10 (`Lemma10.lemma10F`) on the generators `S`
of `G`, then the transversal loop (`hitsF`) and the union step (`assembleF`). -/
def coordFilterF (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ))
    (X Y : List (Record d)) : Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) :=
  filterWithF CL M Q (Lemma10.lemma10F M P16 O15 O11 O6 OL S) X Y

/-- **Corollary 1 in coordinates**: for `Q`-isometries `S` of a positive definite `Q`, generating
`G`, and coordinate record sets `X`, `Y`, `coordFilterF` is `none` iff no `g ∈ G` maps `X` onto
`Y`; otherwise it returns `v ∈ G` and a strictly enlarging list of generators in `G` of
`G_X = {g ∈ G : g X = X}`, with `{g ∈ G : g X = Y} = v G_X`. Hypotheses: those of Lemma 10
(`HalasiMaroti`, `GuralnickKantor`, `RobinsonBound`). -/
theorem coordFilterF_spec (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s) (X Y : List (Record d)) :
    (coordFilterF CL M P16 O15 O11 O6 OL Q S X Y = none ↔
        ¬∃ g ∈ closureList S, MapsRecords g X Y) ∧
    ∀ v gs, coordFilterF CL M P16 O15 O11 O6 OL Q S X Y = some (v, gs) →
      v ∈ closureList S ∧ (∀ x ∈ gs, x ∈ closureList S) ∧
      (∀ g, g ∈ closureList gs ↔ g ∈ closureList S ∧ MapsRecords g X X) ∧
      {g | g ∈ closureList S ∧ MapsRecords g X Y} = v • (closureList gs : Set (GL (Fin d) ℤ)) ∧
      IsStrictEnlargement gs :=
  filterWithF_spec CL M hQ hS (Lemma10.lemma10F_spec hHM hGK hRob M P16 O15 O11 O6 OL hQ hS) X Y

end Transporter

end PointFilterF

open PointFilterF

/-! ### The point filter -/

/-- **Corollary 1** (*Filtering by point records*) at Level F, with the type of `PointFilter.run`.
For a compact coset `C` (basis `C.src`, representative images `C.rep = a(C.src)`, generators of
`G`), source records `X` and target records `Y`: the coordinates `X₀` of `X` in `C.src` and
`Y₀ = a⁻¹ Y` of `Y` in `C.rep` (`none` if some vector of `Y` lies outside the span of `C.rep`), the
coordinate transporter `{g ∈ G : g X₀ = Y₀} = v G_X` by `coordFilterF` (Lemma 10, the transporters
`J_{X→Y_t}` by `jTransporterF`, the union step), and the result `a v G_X`: the representative
images `C.image v` and the generators of `G_X` over the same basis. The metric `G'` of the target
is not needed. -/
def pointFilterF (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (_G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) : Option ((Fin C.d → Vec n') × List (GL (Fin C.d) ℤ)) :=
  (coordRecords C.src X).bind fun X₀ =>
    (coordRecords C.rep Y).bind fun Y₀ =>
      (coordFilterF CL M P16 O15 O11 O6 OL (C.gram G) C.gens X₀ Y₀).map
        fun p => (C.image p.1, p.2)

/-- **Corollary 1, without the span hypothesis**: for a valid compact coset `C` with positive
definite Gram matrix `Q` and any record sets `X`, `Y`, `pointFilterF` is `none` exactly when no
element of the coset carries `X` onto `Y`; otherwise the returned representative images and
generators form a valid coset over the same basis whose elements are exactly those of `C` carrying
`X` onto `Y`. (If some vector of `X` lies outside the span of `C.src`, both sides fail.)
Hypotheses: those of Lemma 10 (`HalasiMaroti` [HM16], `GuralnickKantor` [GK00], `RobinsonBound`
[Rob24]); the oracles carry their specifications. -/
theorem pointFilterF_spec_of_valid (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} (hC : C.Valid G G')
    (hQ : (C.gram G).PosDef) (X : List (Record n)) (Y : List (Record n')) :
    (pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = none ↔
        ∀ m ∈ C.maps, ¬ RecordsMatch C.src m X Y) ∧
    ∀ r gs, pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = some (r, gs) →
      (C.withRep r gs).Valid G G' ∧
        ∀ m, m ∈ (C.withRep r gs).maps ↔ m ∈ C.maps ∧ RecordsMatch C.src m X Y := by
  have hrep := CosetF.linearIndependent_rep hC hQ
  rcases hX₀ : coordRecords C.src X with _ | X₀
  · have hrun : pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = none := by
      simp only [pointFilterF, hX₀, Option.bind_none]
    refine ⟨⟨fun _ => ?_, fun _ => hrun⟩, fun r gs h => by rw [hrun] at h; cases h⟩
    rintro m - hm
    exact not_recordsMatch_of_coordRecords_eq_none hX₀ m Y hm
  rcases hY₀ : coordRecords C.rep Y with _ | Y₀
  · have hrun : pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = none := by
      simp only [pointFilterF, hX₀, hY₀, Option.bind_some, Option.bind_none]
    refine ⟨⟨fun _ => ?_, fun _ => hrun⟩, fun r gs h => by rw [hrun] at h; cases h⟩
    rintro m ⟨g, -, rfl⟩
    exact not_recordsMatch_image_of_coordRecords_eq_none hY₀ g
  · have hrun : pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y =
        (coordFilterF CL M P16 O15 O11 O6 OL (C.gram G) C.gens X₀ Y₀).map
          fun p => (C.image p.1, p.2) := by
      simp only [pointFilterF, hX₀, hY₀, Option.bind_some]
    have key := coordFilterF_spec hHM hGK hRob CL M P16 O15 O11 O6 OL hQ hC.isQIsometry X₀ Y₀
    have htr : ∀ g, RecordsMatch C.src (C.image g) X Y ↔ MapsRecords g X₀ Y₀ :=
      recordsMatch_image_iff hrep hX₀ hY₀
    refine ⟨?_, ?_⟩
    · rw [hrun, Option.map_eq_none_iff, key.1]
      constructor
      · rintro h m ⟨g, hg, rfl⟩ hm
        exact h ⟨g, hg, (htr g).1 hm⟩
      · rintro h ⟨g, hg, hm⟩
        exact h _ ⟨g, hg, rfl⟩ ((htr g).2 hm)
    · intro r gs h
      rw [hrun, Option.map_eq_some_iff] at h
      obtain ⟨⟨v, gs'⟩, hsome, hrg⟩ := h
      simp only [Prod.mk.injEq] at hrg
      obtain ⟨rfl, rfl⟩ := hrg
      obtain ⟨hv, hgsS, -, hset, -⟩ := key.2 v gs' hsome
      have himg : ∀ g, (C.withRep (C.image v) gs').image g = C.image (v * g) := fun g =>
        (C.image_mul v g).symm
      refine ⟨⟨hC.linearIndependent, fun i j => ?_, fun g hg => ?_⟩, fun m => ?_⟩
      · exact (CosetF.isQIsometry_iff_form_image hC).1 (CosetF.isQIsometry_of_mem_group hC hv) i j
      · exact CosetF.isQIsometry_of_mem_group hC (hgsS g hg)
      · constructor
        · rintro ⟨g, hg, rfl⟩
          have hvg : v * g ∈ {g | g ∈ closureList C.gens ∧ MapsRecords g X₀ Y₀} := by
            rw [hset]
            exact Set.smul_mem_smul_set hg
          refine ⟨⟨v * g, hvg.1, himg g⟩, ?_⟩
          rw [himg g, htr]
          exact hvg.2
        · rintro ⟨⟨g, hg, rfl⟩, hm⟩
          have hg' : g ∈ {g | g ∈ closureList C.gens ∧ MapsRecords g X₀ Y₀} := ⟨hg, (htr g).1 hm⟩
          rw [hset] at hg'
          obtain ⟨g', hg'', rfl⟩ := Set.mem_smul_set.1 hg'
          exact ⟨g', hg'', (himg g').symm⟩

/-- **Corollary 1** (*Filtering by point records*): `pointFilterF` meets `PointFilter.spec`. For a
valid compact coset `C` with positive definite Gram matrix `Q` and source records in the span of
`C.src`: `none` exactly when no element of the coset carries `X` onto `Y`; otherwise the returned
representative images and generators form a valid coset over the same basis whose elements are
exactly those of `C` carrying `X` onto `Y`. Hypotheses: those of Lemma 10 (`HalasiMaroti` [HM16],
`GuralnickKantor` [GK00], `RobinsonBound` [Rob24]); the oracles carry their specifications. The
span hypothesis is not used (`pointFilterF_spec_of_valid`). -/
theorem pointFilterF_spec (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (CL : CanonLabelingOracle) (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (OL : SimpleQuotientRepOracle) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n')
    (X : List (Record n)) (Y : List (Record n')) :
    C.Valid G G' → (C.gram G).PosDef →
    (∀ r ∈ X, ∀ x ∈ r.2, x ∈ span ℚ (Set.range C.src)) →
    (pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = none ↔
        ∀ m ∈ C.maps, ¬ RecordsMatch C.src m X Y) ∧
    ∀ r gs, pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = some (r, gs) →
      (C.withRep r gs).Valid G G' ∧
        ∀ m, m ∈ (C.withRep r gs).maps ↔ m ∈ C.maps ∧ RecordsMatch C.src m X Y :=
  fun hC hQ _ => pointFilterF_spec_of_valid hHM hGK hRob CL M P16 O15 O11 O6 OL hC hQ X Y

/-- **The generator bound** of Corollary 1 ("Retaining a generator only when it enlarges the
subgroup leaves at most `log₂ |G| ≤ d² log₂ 3` generators"): the returned generators number at most
`log₂` of the order of the group they generate, which is at most `3^{d²}` (Lemma 8). -/
theorem length_pointFilterF_le (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} (hC : C.Valid G G') (hQ : (C.gram G).PosDef)
    {r : Fin C.d → Vec n'} {gs : List (GL (Fin C.d) ℤ)}
    (h : pointFilterF CL M P16 O15 O11 O6 OL G G' C X Y = some (r, gs)) :
    gs.length ≤ Nat.log 2 (Nat.card (closureList gs)) ∧
      Nat.card (closureList gs) ≤ 3 ^ (C.d * C.d) := by
  simp only [pointFilterF] at h
  obtain ⟨X₀, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Y₀, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨v, gs'⟩, hsome, hrg⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hrg
  obtain ⟨-, rfl⟩ := hrg
  obtain ⟨-, hgsS, -, -, hse⟩ :=
    (coordFilterF_spec hHM hGK hRob CL M P16 O15 O11 O6 OL hQ hC.isQIsometry X₀ Y₀).2 v gs' hsome
  have hgsQ : ∀ x ∈ gs', IsQIsometry (C.gram G) x := fun x hx =>
    CosetF.isQIsometry_of_mem_group hC (hgsS x hx)
  exact ⟨length_le_log_card_closure hQ hgsQ hse, card_le_three_pow hQ (closure_le_aut hgsQ)⟩

/-- **The point filter of Corollary 1**, built from `pointFilterF` and its specification, under the
hypotheses of Lemma 10. It discharges the interface `PointFilter`. -/
def pointFilterOf (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (CL : CanonLabelingOracle) (M : MembershipOracle) (P16 : QuotientSolvableRadicalOracle)
    (O15 : QuotientSocleOracle) (O11 : QuotientChiefSeriesOracle)
    (O6 : QuotientCentralizerOracle) (OL : SimpleQuotientRepOracle) : PointFilter :=
  ⟨pointFilterF CL M P16 O15 O11 O6 OL, pointFilterF_spec hHM hGK hRob CL M P16 O15 O11 O6 OL⟩

/-- **Theorem 1's output specification with Corollary 1 implemented**: `isCompactIso_lipF` with the
point filter `pointFilterOf` (the same membership oracle serves both), so the statement no longer
takes a `PointFilter`. For positive definite rational `G`, `G'`, the answer is `none` exactly when
`Iso(G, G') = ∅`, and otherwise `(U, S)` with `U ∈ Iso(G, G')`, `⟨S⟩ = Aut(G)` and
`Iso(G, G') = U Aut(G)`. -/
theorem isCompactIso_lipF_pointFilterOf (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) (BS : BalancedSplit) (HO : HermiteOracle) (VO : VoronoiOracle)
    (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) (hG' : G'.PosDef) :
    (lipF (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL) BS M HO VO GO SO G G').IsCompactIso
      G G' :=
  isCompactIso_lipF _ BS M HO VO GO SO hG hG'

end SingleExponentialLIP.Algorithm
