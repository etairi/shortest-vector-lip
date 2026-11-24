import SingleExponentialLIP.Algorithm.CitedOracles
import SingleExponentialLIP.Algorithm.TupleTransporter
import SingleExponentialLIP.Algorithm.Interfaces

/-!
# Corollary 1, inner step: transporters in `J` by canonical labeling (Section 4)

The proof of **Corollary 1** (filtering by point records) reduces, through Lemma 10, to computing
the transporter `J_{X→Y_t} = {h ∈ J : h X = Y_t}` of two record sets in a subgroup `J` that acts
faithfully on a small set `Ω`. This file formalizes that inner step for an abstract `J`, as
Lemma 10 provides it. The paper's text:

  "Partition the underlying tuples in `X ∪ Y_t` by arity and `J`-orbit using pairwise tests from
  Lemma 11. Fix a representative `z₀` in each class and a numbering `λ : Ω → [|Ω|]`. For every
  tuple `z` of the class compute the labeling coset `C_z = {λ ∘ ρ(h) : h ∈ J, hz = z₀}`. For a
  fixed class, distinct tuples give disjoint nonempty cosets. In the full orbit of `z₀` the same
  definition gives `C_{jz} = C_z ∘ ρ(j)⁻¹` for all `j ∈ J`. Encode a record set by the family of
  sets of `C_z` indexed in a common order by class and color. Add the distinguished labeling coset
  `λ ∘ ρ(J)` to this family. Its stabilizer under domain relabeling is exactly `ρ(J)`. The
  disjointness and equivariance identities therefore give `Iso(E(X), E(Y_t)) = ρ(J_{X→Y_t})`
  [...]. Canonize the two encodings [...] using [SW19, Thm. 17 of the full version]. The ground
  set for canonization is `Ω`. [...] Test equality of the labeled encodings by comparing their
  ordered components and sets, using subgroup and coset membership for the labeling cosets.
  Different canonical forms give the empty transporter. For identical forms, take canonical
  labelings `ℓ_X`, `ℓ_Y` from the respective output cosets. Then `ℓ_Y⁻¹ ℓ_X` maps the source
  encoding to the target, and the source output coset equals `ℓ_X ∘ ρ(J_X)`. Converting its
  generators and the representative back to matrices gives `J_{X→Y_t} = h_t J_X`."

## Setting

* `J = ⟨gens⟩ ≤ GL_d(ℤ)`, whose generators are `Q`-isometries of a positive definite rational `Q`
  (the Gram matrix of the reference lattice `M`, Section 4). `J` acts on rational column vectors,
  hence on ordered tuples (`tupAct`) and on colored ordered tuples `Record d = ℕ × List (Fin d → ℚ)`
  with colors fixed (`recAct`). `MapsRecords h X Y`: `{h r : r ∈ X} = Y` as sets
  (`mapsRecords_iff_toFinset`).
* `IsFaithfulRep gens perms ρ`: Lemma 10's action, given on generators: `perms = gens.map ρ` for a
  map `ρ : GL_d(ℤ) → Sym(Fin m)` that is multiplicative and injective on `J`. Only `gens` and
  `perms` are data; `ρ` occurs only in hypotheses and statements. `Ω = Fin m`, and the numbering
  `λ` is the identity. An injective homomorphism `⟨gens⟩ →* Sym(Fin m)` with these generator
  images gives such a `ρ` (`IsFaithfulRep.exists_of_monoidHom`).
* The conversions of Lemma 10 ("The same bound suffices to convert elements between the matrix and
  permutation representations of `J`") are computed from `MembershipOracle` alone: `toPermJ`
  (matrix to permutation: `matMem`, then the program evaluated on `perms`; `toPermJ_eq`) and
  `toMatJ` (permutation to matrix: membership in `⟨perms⟩`, then the program evaluated on `gens`;
  `toMatJ_spec`).
* Objects for [SW19] are `HFObj m` (`Algorithm/CitedOracles.lean`), relabeling is `HFObj.IsoBy`.
  Mathlib composes from right to left: `labelingCoset ρ S = ρ⟨S⟩` and relabeling by `φ` sends a
  labeling coset `C` to `C φ⁻¹`, so the paper's `C_{jz} = C_z ∘ ρ(j)⁻¹` says that relabeling by
  `ρ(j)` carries `C_z` to `C_{jz}`.

## Main definitions

* `sameOrbit O Q gens z z'`: the pairwise test (`tupleTransporter` in `1 · J`, Lemma 11);
  `classRep O Q gens T z`: the first entry of `T` in the orbit of `z` (the class representative
  `z₀`).
* `cosetSet gens ρ z z₀ = {ρ(h) : h ∈ J, h z = z₀}` (the paper's `C_z`, as a set) and
  `labelCosetOf O Q gens perms z z₀`: its representative and generators in `Sym(Fin m)`, from
  `tupleTransporter` and `toPermJ`.
* `posOf`, `positions` (class–color positions of `R`, without repetition), `atomOf`, `cellOf`, and
  the encoding `encodeIn O Q gens perms R X : HFObj m`: the tuple over the positions of `R` of the
  sets `{C_z : (c, z) ∈ X at that position}`, followed by `HFObj.coset 1 perms` (`= λ ∘ ρ(J)`).
* `relabelObj φ` ([SW19]'s `X^φ`) and `objEqTest M` (equality of encoded objects by comparing
  components and sets, with `cosetEqTest` for labeling cosets by membership); `symGens m`
  (transpositions, generating `Sym(Fin m)`), and `canonForm CL E = E^{ℓ_E}` for the representative
  `ℓ_E` of `CL(E, Sym(Fin m))`.
* `jTransporterF CL O Q gens perms X Y`: encode `X` and `Y` relative to `X ++ Y`, compare canonical
  forms, and return `(toMatJ (ℓ_Y⁻¹ ℓ_X), map toMatJ (generators of CL(E(X))))` or `none`.

## Main results

* Classes: `sameOrbit_iff`, `inOrbit_classRep`, `classRep_eq_classRep_iff` (on the entries of `T`:
  equal representatives iff one `J`-orbit; orbits preserve arity, `InOrbit.length_eq`).
* Labeling cosets: `mem_labelCosetOf_iff` (the computed coset is `C_z`), `cosetSet_nonempty`,
  disjointness `disjoint_cosetSet`, `eq_of_mem_cosetSet`, `eq_of_mem_labelCosetOf`, equivariance
  `mem_cosetSet_tupAct_iff`, `mem_labelCosetOf_tupAct_iff`, and `isoBy_coset_perms_iff` (the
  stabilizer of `λ ∘ ρ(J)` is `ρ(J)`).
* **Key identity** `isoBy_encodeIn_iff` / `setOf_isoBy_encodeIn`:
  `Iso(E(X), E(Y)) = ρ(J_{X→Y})` for `X, Y ⊆ R`.
* Objects: `isoBy_relabelObj` (`relabelObj φ X` is `X^φ`), `objEqTest_iff` (the test decides
  `IsoBy 1`), `objEqTest_canonForm_iff` (equal canonical forms iff some relabeling relates the
  encodings, from (CL1) and (CL2)), `isoBy_of_isoBy_canonForm` (then `ℓ_Y⁻¹ ℓ_X` relates them),
  `mem_closure_canon_iff` and `mem_canon_encodeIn_iff` (the source output coset is
  `ℓ_X ∘ ρ(J_X)`).
* **Corollary 1, inner step**: `jTransporterF_spec`, `jTransporterF_eq_none_iff` (`none` iff no
  `h ∈ J` maps `X` onto `Y`), `jTransporterF_eq_some` (`{h ∈ J : h X = Y} = a ⟨H⟩`),
  `mem_of_jTransporterF_eq_some`, `closure_of_jTransporterF_eq_some` (`⟨H⟩ = J_X`),
  `isQIsometry_of_jTransporterF_eq_some`.

## Notes on the paper's argument

No gap. Two points are implicit in the paper and made explicit here. (1) The disjointness used in
the key identity is needed on the full orbit of `z₀`, not only within a class of `X ∪ Y_t`: for a
candidate `ρ(h)` and a record `(c, z)` of `X`, the image `h z` need not be a tuple of `X ∪ Y_t`,
and one concludes `h z = y` from `C_y = C_{hz}` for the matching record `(c, y)` of `Y_t`. The
paper's disjointness argument (faithfulness of `ρ`) holds on the full orbit (`eq_of_mem_cosetSet`
needs no class hypothesis). (2) The classes must be formed jointly on `X ∪ Y_t` (as the paper
says), and the stabilizer `J_X` is read from the same encoding: `Iso(E(X), E(X)) = ρ(J_X)` holds
for the encoding relative to `X ∪ Y_t`, since the key identity only needs `X, Y ⊆ R`. Here the
paper's special case `Ω = ∅` (`m = 0`) needs no separate treatment, since `CanonLabelingOracle` is
specified for every ground set `Fin N`.
-/

namespace SingleExponentialLIP.Algorithm

open Equiv Pointwise
open scoped Matrix

namespace CanonTransporter

/-! ### Maps that are multiplicative on a subgroup -/

section MulOn

variable {G P : Type*} [Group G] [Group P] {K : Subgroup G} {f : G → P}

/-- A map multiplicative on a subgroup sends `1` to `1`. -/
theorem map_one_of_mulOn (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y) : f 1 = 1 := by
  have h := hf 1 K.one_mem 1 K.one_mem
  rw [one_mul] at h
  have h' : f 1 * f 1 = f 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel h'

/-- A map multiplicative on a subgroup commutes with inverses there. -/
theorem map_inv_of_mulOn (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y) {x : G} (hx : x ∈ K) :
    f x⁻¹ = (f x)⁻¹ := by
  have h := hf x⁻¹ (K.inv_mem hx) x hx
  rw [inv_mul_cancel, map_one_of_mulOn hf] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- **Images of generated subgroups.** For `f` multiplicative on a subgroup `K` containing the
entries of `L`, the subgroup generated by `f L` is the image of `⟨L⟩`. -/
theorem mem_closureList_map_iff (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y) {L : List G}
    (hL : ∀ x ∈ L, x ∈ K) (π : P) :
    π ∈ closureList (L.map f) ↔ ∃ g ∈ closureList L, f g = π := by
  let φ : K →* P := MonoidHom.mk' (fun k => f k.1) fun a b => hf a.1 a.2 b.1 b.2
  let L' : List K := L.pmap (fun x hx => ⟨x, hx⟩) hL
  have h1 : L'.map K.subtype = L := by
    simp only [L', List.map_pmap, Subgroup.subtype_apply]
    exact List.pmap_eq_self.2 fun _ _ => rfl
  have h2 : L'.map φ = L.map f := by
    simp only [L', List.map_pmap]
    exact List.pmap_eq_map hL
  have e1 : closureList (L.map f) = (closureList L').map φ := by
    simp only [closureList]
    rw [MonoidHom.map_closure, ← setOf_mem_map, h2]
  have e2 : closureList L = (closureList L').map K.subtype := by
    simp only [closureList]
    rw [MonoidHom.map_closure, ← setOf_mem_map, h1]
  rw [e1, e2, Subgroup.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.1, Subgroup.mem_map.2 ⟨k, hk, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
    exact ⟨k, hk, rfl⟩

end MulOn

/-- Conjugating the generators conjugates the generated subgroup:
`x ∈ ⟨φ S φ⁻¹⟩ ↔ φ⁻¹ x φ ∈ ⟨S⟩`. -/
theorem mem_closureList_conj_iff {G : Type*} [Group G] (φ : G) (S : List G) (x : G) :
    x ∈ closureList (S.map fun s => φ * s * φ⁻¹) ↔ φ⁻¹ * x * φ ∈ closureList S := by
  rw [mem_closureList_map_iff (K := ⊤) (fun a _ b _ => by group) (fun _ _ => Subgroup.mem_top _)]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have e : φ⁻¹ * (φ * g * φ⁻¹) * φ = g := by group
    rwa [e]
  · intro hx
    exact ⟨φ⁻¹ * x * φ, hx, by group⟩

/-! ### Encoded objects: structure of `HFObj.IsoBy`, relabeling, equality test -/

section Objects

variable {N : ℕ}

/-- Induction on encoded objects, with the hypothesis for every entry of a tuple or a set. -/
theorem hfObj_induction {P : HFObj N → Prop} (vertex : ∀ v, P (.vertex v))
    (coset : ∀ ρ S, P (.coset ρ S)) (tuple : ∀ l, (∀ x ∈ l, P x) → P (.tuple l))
    (set : ∀ l, (∀ x ∈ l, P x) → P (.set l)) (X : HFObj N) : P X :=
  HFObj.rec (motive_1 := P) (motive_2 := fun l => ∀ x ∈ l, P x) vertex coset tuple set
    (fun _ hx => absurd hx List.not_mem_nil)
    (fun _ _ hy hl x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hy) (hl x)) X

/-- Relabeling vertices. -/
theorem isoBy_vertex_iff {φ : Perm (Fin N)} {v w : Fin N} :
    HFObj.IsoBy φ (.vertex v) (.vertex w) ↔ φ v = w := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact HFObj.IsoBy.vertex v

/-- Relabeling labeling cosets: `ρ'⟨S'⟩ = ρ⟨S⟩ φ⁻¹`. -/
theorem isoBy_coset_iff {φ ρ ρ' : Perm (Fin N)} {S S' : List (Perm (Fin N))} :
    HFObj.IsoBy φ (.coset ρ S) (.coset ρ' S') ↔
      ∀ ℓ, ℓ ∈ labelingCoset ρ' S' ↔ ℓ * φ ∈ labelingCoset ρ S := by
  constructor
  · intro h
    cases h with
    | coset h => exact h
  · intro h
    exact HFObj.IsoBy.coset h

/-- Relabeling ordered tuples: componentwise. -/
theorem isoBy_tuple_iff {φ : Perm (Fin N)} {l l' : List (HFObj N)} :
    HFObj.IsoBy φ (.tuple l) (.tuple l') ↔ List.Forall₂ (HFObj.IsoBy φ) l l' := by
  rw [List.forall₂_iff_get]
  constructor
  · intro h
    cases h with
    | tuple h hl =>
      refine ⟨h, fun i h₁ h₂ => ?_⟩
      have := hl ⟨i, h₁⟩
      simpa [List.get_eq_getElem] using this
  · rintro ⟨h, hl⟩
    refine HFObj.IsoBy.tuple h fun i => ?_
    have := hl i.1 i.2 (h ▸ i.2)
    simpa [List.get_eq_getElem] using this

/-- Relabeling finite sets: every entry of each list corresponds to some entry of the other. -/
theorem isoBy_set_iff {φ : Perm (Fin N)} {l l' : List (HFObj N)} :
    HFObj.IsoBy φ (.set l) (.set l') ↔
      (∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy φ x y) ∧ (∀ y ∈ l', ∃ x ∈ l, HFObj.IsoBy φ x y) := by
  constructor
  · intro h
    cases h with
    | set f g hf hg =>
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        exact ⟨_, List.getElem_mem _, hf ⟨i, hi⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
        exact ⟨_, List.getElem_mem _, hg ⟨j, hj⟩⟩
  · rintro ⟨h₁, h₂⟩
    have hf : ∀ i : Fin l.length, ∃ j : Fin l'.length, HFObj.IsoBy φ l[i] l'[j] := by
      intro i
      obtain ⟨y, hy, hxy⟩ := h₁ _ (List.getElem_mem i.2)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
      exact ⟨⟨j, hj⟩, hxy⟩
    have hg : ∀ j : Fin l'.length, ∃ i : Fin l.length, HFObj.IsoBy φ l[i] l'[j] := by
      intro j
      obtain ⟨x, hx, hxy⟩ := h₂ _ (List.getElem_mem j.2)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      exact ⟨⟨i, hi⟩, hxy⟩
    choose f hf using hf
    choose g hg using hg
    exact HFObj.IsoBy.set f g hf hg

/-- `Forall₂` over `P.map F ++ [a]` and `P.map G ++ [b]`. -/
theorem forall₂_map_append_singleton_iff {α β γ : Type*} {R : α → β → Prop} {F : γ → α}
    {G : γ → β} {a : α} {b : β} (P : List γ) :
    List.Forall₂ R (P.map F ++ [a]) (P.map G ++ [b]) ↔ (∀ k ∈ P, R (F k) (G k)) ∧ R a b := by
  induction P with
  | nil => simp
  | cons k P ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, List.cons_append, List.forall₂_cons, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

mutual

/-- **Relabeling** an encoded object by `φ` ([SW19]'s `X^φ`): vertices `v ↦ φ v`, labeling cosets
`ρ⟨S⟩ ↦ ρ⟨S⟩φ⁻¹ = (ρ φ⁻¹)⟨φ S φ⁻¹⟩`, componentwise on tuples and sets. -/
def relabelObj (φ : Perm (Fin N)) : HFObj N → HFObj N
  | .vertex v => .vertex (φ v)
  | .coset ρ S => .coset (ρ * φ⁻¹) (S.map fun s => φ * s * φ⁻¹)
  | .tuple l => .tuple (relabelList φ l)
  | .set l => .set (relabelList φ l)

/-- Relabeling the entries of a list (mutual with `relabelObj`). -/
def relabelList (φ : Perm (Fin N)) : List (HFObj N) → List (HFObj N)
  | [] => []
  | x :: l => relabelObj φ x :: relabelList φ l

end

/-- `relabelList` maps `relabelObj` over the list. -/
theorem relabelList_eq_map (φ : Perm (Fin N)) (l : List (HFObj N)) :
    relabelList φ l = l.map (relabelObj φ) := by
  induction l with
  | nil => rw [relabelList, List.map_nil]
  | cons x l ih => rw [relabelList, ih, List.map_cons]

/-- **Relabeling realizes `X^φ`**: `relabelObj φ X` encodes the relabeled object. -/
theorem isoBy_relabelObj (φ : Perm (Fin N)) (X : HFObj N) : HFObj.IsoBy φ X (relabelObj φ X) := by
  induction X using hfObj_induction with
  | vertex v =>
    rw [relabelObj]
    exact HFObj.IsoBy.vertex v
  | coset ρ S =>
    rw [relabelObj, isoBy_coset_iff]
    intro ℓ
    simp only [labelingCoset, Set.mem_ofPred_eq]
    rw [mem_closureList_conj_iff]
    have e : φ⁻¹ * ((ρ * φ⁻¹)⁻¹ * ℓ) * φ = ρ⁻¹ * (ℓ * φ) := by group
    rw [e]
  | tuple l ih =>
    rw [relabelObj, relabelList_eq_map, isoBy_tuple_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    exact ih
  | set l ih =>
    rw [relabelObj, relabelList_eq_map, isoBy_set_iff]
    refine ⟨fun x hx => ⟨_, List.mem_map_of_mem hx, ih x hx⟩, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, ih x hx⟩

/-- Membership in a generated subgroup by the oracle: a program is returned exactly for members. -/
theorem isSome_run_iff (M : MembershipOracle) (S : List (Perm (Fin N))) (g : Perm (Fin N)) :
    (M.run S g).isSome = true ↔ g ∈ closureList S := by
  rw [← Option.ne_none_iff_isSome, ne_eq, M.run_eq_none, not_not]

/-- **Equality of labeling cosets** `ρ⟨S⟩ = ρ'⟨S'⟩` by constructive membership: `ρ⁻¹ρ' ∈ ⟨S⟩`,
`S ⊆ ⟨S'⟩` and `S' ⊆ ⟨S⟩`. -/
def cosetEqTest (M : MembershipOracle) (ρ : Perm (Fin N)) (S : List (Perm (Fin N)))
    (ρ' : Perm (Fin N)) (S' : List (Perm (Fin N))) : Bool :=
  (M.run S (ρ⁻¹ * ρ')).isSome && S.all (fun s => (M.run S' s).isSome) &&
    S'.all (fun s => (M.run S s).isSome)

/-- `cosetEqTest` decides equality of the labeling cosets. -/
theorem cosetEqTest_iff (M : MembershipOracle) (ρ : Perm (Fin N)) (S : List (Perm (Fin N)))
    (ρ' : Perm (Fin N)) (S' : List (Perm (Fin N))) :
    cosetEqTest M ρ S ρ' S' = true ↔ ∀ ℓ, ℓ ∈ labelingCoset ρ' S' ↔ ℓ ∈ labelingCoset ρ S := by
  simp only [cosetEqTest, Bool.and_eq_true, List.all_eq_true, isSome_run_iff, labelingCoset,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h₀, hS⟩, hS'⟩ ℓ
    have hle : closureList S ≤ closureList S' := by
      rw [closureList, Subgroup.closure_le]
      exact fun s hs => hS s hs
    have hle' : closureList S' ≤ closureList S := by
      rw [closureList, Subgroup.closure_le]
      exact fun s hs => hS' s hs
    have heq : closureList S = closureList S' := le_antisymm hle hle'
    rw [← heq]
    constructor
    · intro h
      have := (closureList S).mul_mem h₀ h
      rwa [mul_assoc, mul_inv_cancel_left] at this
    · intro h
      have := (closureList S).mul_mem ((closureList S).inv_mem h₀) h
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  · intro h
    have h₀ : ρ⁻¹ * ρ' ∈ closureList S := (h ρ').1 (by rw [inv_mul_cancel]; exact one_mem _)
    have h₁ : ρ'⁻¹ * ρ ∈ closureList S' := (h ρ).2 (by rw [inv_mul_cancel]; exact one_mem _)
    refine ⟨⟨h₀, fun s hs => ?_⟩, fun s hs => ?_⟩
    · have hs' : ρ'⁻¹ * (ρ * s) ∈ closureList S' :=
        (h (ρ * s)).2 (by rw [inv_mul_cancel_left]; exact Subgroup.subset_closure hs)
      have := (closureList S').mul_mem ((closureList S').inv_mem h₁) hs'
      have e : (ρ'⁻¹ * ρ)⁻¹ * (ρ'⁻¹ * (ρ * s)) = s := by group
      rwa [e] at this
    · have hs' : ρ⁻¹ * (ρ' * s) ∈ closureList S :=
        (h (ρ' * s)).1 (by rw [inv_mul_cancel_left]; exact Subgroup.subset_closure hs)
      have := (closureList S).mul_mem ((closureList S).inv_mem h₀) hs'
      have e : (ρ⁻¹ * ρ')⁻¹ * (ρ⁻¹ * (ρ' * s)) = s := by group
      rwa [e] at this

mutual

/-- **Equality of encoded objects** (`HFObj.IsoBy 1`), by comparing ordered components and sets,
using subgroup and coset membership for the labeling cosets (`cosetEqTest`). -/
def objEqTest (M : MembershipOracle) : HFObj N → HFObj N → Bool
  | .vertex v, .vertex w => decide (v = w)
  | .coset ρ S, .coset ρ' S' => cosetEqTest M ρ S ρ' S'
  | .tuple l, .tuple l' => tupleEqTest M l l'
  | .set l, .set l' => subsetTest M l l' && l'.all (fun y => memTest M l y)
  | _, _ => false

/-- Componentwise equality of two lists of encoded objects (mutual with `objEqTest`). -/
def tupleEqTest (M : MembershipOracle) : List (HFObj N) → List (HFObj N) → Bool
  | [], [] => true
  | x :: l, y :: l' => objEqTest M x y && tupleEqTest M l l'
  | _, _ => false

/-- Every entry of the first list equals some entry of the second (mutual with `objEqTest`). -/
def subsetTest (M : MembershipOracle) : List (HFObj N) → List (HFObj N) → Bool
  | [], _ => true
  | x :: l, l' => l'.any (fun y => objEqTest M x y) && subsetTest M l l'

/-- Some entry of the list equals the given object (mutual with `objEqTest`). -/
def memTest (M : MembershipOracle) : List (HFObj N) → HFObj N → Bool
  | [], _ => false
  | x :: l, y => objEqTest M x y || memTest M l y

end

section ObjEqTest

variable (M : MembershipOracle)

/-- `tupleEqTest` decides componentwise equality, given that `objEqTest` decides equality of the
entries of the first list. -/
theorem tupleEqTest_iff {l : List (HFObj N)}
    (ih : ∀ x ∈ l, ∀ Y, objEqTest M x Y = true ↔ HFObj.IsoBy 1 x Y) (l' : List (HFObj N)) :
    tupleEqTest M l l' = true ↔ List.Forall₂ (HFObj.IsoBy 1) l l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp [tupleEqTest]
    | cons y l' => simp [tupleEqTest]
  | cons x l ihl =>
    cases l' with
    | nil => simp [tupleEqTest]
    | cons y l' =>
      rw [tupleEqTest, Bool.and_eq_true, List.forall₂_cons, ih x List.mem_cons_self,
        ihl (fun z hz => ih z (List.mem_cons_of_mem x hz))]

/-- `subsetTest` decides that every entry of the first list equals an entry of the second, given
that `objEqTest` decides equality of the entries of the first list. -/
theorem subsetTest_iff {l : List (HFObj N)}
    (ih : ∀ x ∈ l, ∀ Y, objEqTest M x Y = true ↔ HFObj.IsoBy 1 x Y) (l' : List (HFObj N)) :
    subsetTest M l l' = true ↔ ∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy 1 x y := by
  induction l with
  | nil => simp [subsetTest]
  | cons x l ihl =>
    rw [subsetTest, Bool.and_eq_true, List.any_eq_true,
      ihl (fun z hz => ih z (List.mem_cons_of_mem x hz))]
    simp only [List.mem_cons, forall_eq_or_imp, ih x List.mem_cons_self]

/-- `memTest` decides that some entry of the list equals `y`, given that `objEqTest` decides
equality of the entries of the list. -/
theorem memTest_iff {l : List (HFObj N)}
    (ih : ∀ x ∈ l, ∀ Y, objEqTest M x Y = true ↔ HFObj.IsoBy 1 x Y) (y : HFObj N) :
    memTest M l y = true ↔ ∃ x ∈ l, HFObj.IsoBy 1 x y := by
  induction l with
  | nil => simp [memTest]
  | cons x l ihl =>
    rw [memTest, Bool.or_eq_true, ihl (fun z hz => ih z (List.mem_cons_of_mem x hz)),
      ih x List.mem_cons_self]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- **`objEqTest` decides equality of encoded objects** (`HFObj.IsoBy 1`). -/
theorem objEqTest_iff (X Y : HFObj N) : objEqTest M X Y = true ↔ HFObj.IsoBy 1 X Y := by
  induction X using hfObj_induction generalizing Y with
  | vertex v =>
    cases Y with
    | vertex w =>
      rw [objEqTest, decide_eq_true_iff, isoBy_vertex_iff]
      exact ⟨fun h => h ▸ rfl, fun h => h⟩
    | coset => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | tuple => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | set => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
  | coset ρ S =>
    cases Y with
    | coset ρ' S' =>
      rw [objEqTest, cosetEqTest_iff, isoBy_coset_iff]
      simp only [mul_one]
    | vertex => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | tuple => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | set => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
  | tuple l ih =>
    cases Y with
    | tuple l' => rw [objEqTest, tupleEqTest_iff M ih, isoBy_tuple_iff]
    | vertex => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | coset => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | set => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
  | set l ih =>
    cases Y with
    | set l' =>
      rw [objEqTest, Bool.and_eq_true, subsetTest_iff M ih, List.all_eq_true, isoBy_set_iff]
      exact and_congr Iff.rfl (forall₂_congr fun y _ => memTest_iff M ih y)
    | vertex => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | coset => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h
    | tuple => simp only [objEqTest, Bool.false_eq_true, false_iff]; intro h; cases h

end ObjEqTest

end Objects

/-! ### The group `J` and its faithful action -/

section Setup

variable {d m : ℕ}

/-- **Lemma 10's faithful action, given on generators.** `perms` lists the images of the
generators `gens` of `J = ⟨gens⟩ ≤ GL_d(ℤ)` under a map `ρ : GL_d(ℤ) → Sym(Fin m)` that is
multiplicative and injective on `J`: a faithful action of `J` on `Ω = Fin m`. -/
structure IsFaithfulRep (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m)))
    (ρ : GL (Fin d) ℤ → Perm (Fin m)) : Prop where
  /-- `ρ` is multiplicative on `J`. -/
  map_mul : ∀ x ∈ closureList gens, ∀ y ∈ closureList gens, ρ (x * y) = ρ x * ρ y
  /-- `ρ` is injective on `J` (the action is faithful). -/
  injOn : Set.InjOn ρ (closureList gens)
  /-- `perms` lists the images of the generators. -/
  perms_eq : perms = gens.map ρ

namespace IsFaithfulRep

variable {gens : List (GL (Fin d) ℤ)} {perms : List (Perm (Fin m))}
  {ρ : GL (Fin d) ℤ → Perm (Fin m)}

/-- `ρ(1) = 1`. -/
theorem map_one (hρ : IsFaithfulRep gens perms ρ) : ρ 1 = 1 :=
  map_one_of_mulOn hρ.map_mul

/-- `ρ(x⁻¹) = ρ(x)⁻¹` on `J`. -/
theorem map_inv (hρ : IsFaithfulRep gens perms ρ) {x : GL (Fin d) ℤ}
    (hx : x ∈ closureList gens) : ρ x⁻¹ = (ρ x)⁻¹ :=
  map_inv_of_mulOn hρ.map_mul hx

/-- Images of subgroups of `J` generated by lists. -/
theorem mem_closure_map_iff (hρ : IsFaithfulRep gens perms ρ) {L : List (GL (Fin d) ℤ)}
    (hL : ∀ x ∈ L, x ∈ closureList gens) (π : Perm (Fin m)) :
    π ∈ closureList (L.map ρ) ↔ ∃ g ∈ closureList L, ρ g = π :=
  mem_closureList_map_iff hρ.map_mul hL π

/-- The subgroup generated by `perms` is `ρ(J)`. -/
theorem mem_closure_perms_iff (hρ : IsFaithfulRep gens perms ρ) (π : Perm (Fin m)) :
    π ∈ closureList perms ↔ ∃ g ∈ closureList gens, ρ g = π := by
  rw [hρ.perms_eq]
  exact hρ.mem_closure_map_iff (fun x hx => Subgroup.subset_closure hx) π

/-- Evaluating a program on `perms` gives the image under `ρ` of its value on `gens`. -/
theorem eval_perms (hρ : IsFaithfulRep gens perms ρ) (p : SLP) :
    SLP.eval perms p = ρ (SLP.eval gens p) := by
  rw [hρ.perms_eq]
  exact SLP.eval_map_of_map_mul (closureList gens) ρ hρ.map_mul gens
    (fun x hx => Subgroup.subset_closure hx) p

/-- A faithful action given as an injective homomorphism `⟨gens⟩ →* Sym(Fin m)`, with `perms` the
images of the generators, satisfies `IsFaithfulRep` for some map `ρ`. -/
theorem exists_of_monoidHom (ρ' : closureList gens →* Perm (Fin m))
    (hinj : Function.Injective ρ')
    (hperms : perms = gens.attach.map fun x => ρ' ⟨x.1, Subgroup.subset_closure x.2⟩) :
    ∃ ρ : GL (Fin d) ℤ → Perm (Fin m), IsFaithfulRep gens perms ρ := by
  classical
  refine ⟨fun g => if h : g ∈ closureList gens then ρ' ⟨g, h⟩ else 1, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_mem hx hy)]
    exact _root_.map_mul ρ' ⟨x, hx⟩ ⟨y, hy⟩
  · intro x hx y hy hxy
    have hx' : x ∈ closureList gens := hx
    have hy' : y ∈ closureList gens := hy
    simp only [dite_eq_left hx', dite_eq_left hy'] at hxy
    exact congrArg Subtype.val (hinj hxy)
  · rw [hperms]
    refine (List.map_congr_left fun x _ => ?_).trans List.attach_map_val
    have hx : x.1 ∈ closureList gens := Subgroup.subset_closure x.2
    simp only [dite_eq_left hx]

end IsFaithfulRep

/-- `1` is a `Q`-isometry. -/
theorem isQIsometry_one' (Q : Matrix (Fin d) (Fin d) ℚ) : IsQIsometry Q 1 :=
  (aut Q).one_mem

/-- **Matrix to permutation** (the conversion of Lemma 10): `ρ(g)` for `g ∈ J`, by constructive
membership of `g` in `⟨gens⟩` (`matMem`, through the faithful action on `M/3M`) and evaluation of
the returned program on the images `perms`. -/
def toPermJ (O : MembershipOracle) (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m)))
    (g : GL (Fin d) ℤ) : Perm (Fin m) :=
  match matMem O gens g with
  | some p => SLP.eval perms p
  | none => 1

/-- **Permutation to matrix** (the conversion of Lemma 10): for `π ∈ ρ(J)`, the element `g ∈ J`
with `ρ(g) = π`, by constructive membership of `π` in `⟨perms⟩` and evaluation of the returned
program on the matrix generators. -/
def toMatJ (O : MembershipOracle) (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m)))
    (π : Perm (Fin m)) : GL (Fin d) ℤ :=
  match O.run perms π with
  | some p => SLP.eval gens p
  | none => 1

variable {gens : List (GL (Fin d) ℤ)} {perms : List (Perm (Fin m))}
  {ρ : GL (Fin d) ℤ → Perm (Fin m)} {Q : Matrix (Fin d) (Fin d) ℚ}

/-- `toPermJ` computes `ρ` on `J`. -/
theorem toPermJ_eq (O : MembershipOracle) (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (hρ : IsFaithfulRep gens perms ρ) {g : GL (Fin d) ℤ} (hg : g ∈ closureList gens) :
    toPermJ O gens perms g = ρ g := by
  have hgQ : IsQIsometry Q g := closure_le_aut hgens hg
  cases hm : matMem O gens g with
  | none => exact absurd hg ((matMem_eq_none_iff O hQ hgens hgQ).1 hm)
  | some p =>
    simp only [toPermJ, hm]
    rw [hρ.eval_perms, eval_of_matMem_eq_some O hQ hgens hgQ hm]

/-- `toMatJ` inverts `ρ` on `ρ(J)`. -/
theorem toMatJ_spec (O : MembershipOracle) (hρ : IsFaithfulRep gens perms ρ) {π : Perm (Fin m)}
    (hπ : π ∈ closureList perms) :
    toMatJ O gens perms π ∈ closureList gens ∧ ρ (toMatJ O gens perms π) = π := by
  cases hr : O.run perms π with
  | none => exact absurd hπ ((O.run_eq_none perms π).1 hr)
  | some p =>
    simp only [toMatJ, hr]
    exact ⟨SLP.eval_mem_closure gens p, by rw [← hρ.eval_perms, O.eval_run perms π p hr]⟩

end Setup

/-! ### Tuples, records and orbits -/

section Orbits

variable {d m : ℕ}

/-- The action of `h ∈ GL_d(ℤ)` on an ordered tuple of rational vectors (column vectors). -/
def tupAct (h : GL (Fin d) ℤ) (z : List (Fin d → ℚ)) : List (Fin d → ℚ) :=
  z.map fun x => ratMat h.1 *ᵥ x

/-- The identity acts trivially on tuples. -/
theorem tupAct_one (z : List (Fin d → ℚ)) : tupAct 1 z = z := by
  simp only [tupAct, Units.val_one, ratMat_one, Matrix.one_mulVec, List.map_id']

/-- `tupAct` is an action: `(g h) z = g (h z)`. -/
theorem tupAct_mul (g h : GL (Fin d) ℤ) (z : List (Fin d → ℚ)) :
    tupAct (g * h) z = tupAct g (tupAct h z) := by
  simp only [tupAct, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply, Units.val_mul, ratMat_mul, Matrix.mulVec_mulVec]

/-- `h⁻¹ (h z) = z`. -/
theorem tupAct_inv_tupAct (h : GL (Fin d) ℤ) (z : List (Fin d → ℚ)) :
    tupAct h⁻¹ (tupAct h z) = z := by
  rw [← tupAct_mul, inv_mul_cancel, tupAct_one]

/-- Each `h` acts injectively on tuples. -/
theorem tupAct_injective (h : GL (Fin d) ℤ) : Function.Injective (tupAct h) := fun z z' e => by
  rw [← tupAct_inv_tupAct h z, e, tupAct_inv_tupAct]

/-- The action preserves arity. -/
theorem length_tupAct (h : GL (Fin d) ℤ) (z : List (Fin d → ℚ)) :
    (tupAct h z).length = z.length :=
  List.length_map _

/-- The action on records, colors fixed: `h (c, z) = (c, h z)`. -/
def recAct (h : GL (Fin d) ℤ) (r : Record d) : Record d :=
  (r.1, tupAct h r.2)

/-- The identity acts trivially on records. -/
theorem recAct_one (r : Record d) : recAct 1 r = r := by
  simp only [recAct, tupAct_one]

/-- `recAct` is an action: `(g h) r = g (h r)`. -/
theorem recAct_mul (g h : GL (Fin d) ℤ) (r : Record d) :
    recAct (g * h) r = recAct g (recAct h r) := by
  simp only [recAct, tupAct_mul]

/-- `h⁻¹ (h r) = r`. -/
theorem recAct_inv_recAct (h : GL (Fin d) ℤ) (r : Record d) : recAct h⁻¹ (recAct h r) = r := by
  rw [← recAct_mul, inv_mul_cancel, recAct_one]

/-- **`h` maps the record set `X` onto `Y`**: `{h r : r ∈ X} = Y` as sets of colored tuples. -/
def MapsRecords (h : GL (Fin d) ℤ) (X Y : List (Record d)) : Prop :=
  ∀ r, r ∈ X.map (recAct h) ↔ r ∈ Y

/-- `MapsRecords` as an equality of finite sets. -/
theorem mapsRecords_iff_toFinset (h : GL (Fin d) ℤ) (X Y : List (Record d)) :
    MapsRecords h X Y ↔ (X.map (recAct h)).toFinset = Y.toFinset := by
  rw [MapsRecords, Finset.ext_iff]
  simp only [List.mem_toFinset]

/-- The identity maps every record set onto itself. -/
theorem MapsRecords.one (X : List (Record d)) : MapsRecords 1 X X := fun r => by
  rw [show recAct (1 : GL (Fin d) ℤ) = id from funext recAct_one, List.map_id]

/-- If `g X = Y` and `h Y = Z`, then `(h g) X = Z`. -/
theorem MapsRecords.trans {g h : GL (Fin d) ℤ} {X Y Z : List (Record d)} (hg : MapsRecords g X Y)
    (hh : MapsRecords h Y Z) : MapsRecords (h * g) X Z := fun r => by
  rw [← hh r]
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨recAct g x, (hg _).1 (List.mem_map_of_mem hx), (recAct_mul h g x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hg y).2 hy)
    exact ⟨x, hx, recAct_mul h g x⟩

/-- If `g X = Y`, then `g⁻¹ Y = X`. -/
theorem MapsRecords.inv {g : GL (Fin d) ℤ} {X Y : List (Record d)} (hg : MapsRecords g X Y) :
    MapsRecords g⁻¹ Y X := fun r => by
  rw [List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hg y).2 hy)
    rwa [recAct_inv_recAct]
  · intro hr
    exact ⟨recAct g r, (hg _).1 (List.mem_map_of_mem hr), recAct_inv_recAct g r⟩

/-- `z'` lies in the `J`-orbit of `z`, for `J = ⟨gens⟩`. -/
def InOrbit (gens : List (GL (Fin d) ℤ)) (z z' : List (Fin d → ℚ)) : Prop :=
  ∃ h ∈ closureList gens, tupAct h z = z'

variable {gens : List (GL (Fin d) ℤ)}

/-- Every tuple lies in its own orbit. -/
theorem InOrbit.refl (gens : List (GL (Fin d) ℤ)) (z : List (Fin d → ℚ)) : InOrbit gens z z :=
  ⟨1, one_mem _, tupAct_one z⟩

/-- Orbits are symmetric. -/
theorem InOrbit.symm {z z' : List (Fin d → ℚ)} (h : InOrbit gens z z') : InOrbit gens z' z := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, tupAct_inv_tupAct g z⟩

/-- Orbits are transitive. -/
theorem InOrbit.trans {z z' z'' : List (Fin d → ℚ)} (h : InOrbit gens z z')
    (h' : InOrbit gens z' z'') : InOrbit gens z z'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, mul_mem hg' hg, tupAct_mul g' g z⟩

/-- Tuples in one orbit have the same arity. -/
theorem InOrbit.length_eq {z z' : List (Fin d → ℚ)} (h : InOrbit gens z z') :
    z.length = z'.length := by
  obtain ⟨g, -, rfl⟩ := h
  exact (length_tupAct g z).symm

variable {Q : Matrix (Fin d) (Fin d) ℚ}

/-- **Pairwise orbit test** (Lemma 11 with `a = 1` and `H = gens`): is `z'` in the `J`-orbit of
`z`? Tuples of different arities are never related (`tupleTransporter` returns `none`). -/
def sameOrbit (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (z z' : List (Fin d → ℚ)) : Bool :=
  (tupleTransporter O Q 1 gens z z').isSome

/-- `sameOrbit` decides `InOrbit`. -/
theorem sameOrbit_iff (O : MembershipOracle) (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    (z z' : List (Fin d → ℚ)) : sameOrbit O Q gens z z' = true ↔ InOrbit gens z z' := by
  rw [sameOrbit, ← Option.ne_none_iff_isSome, ne_eq,
    tupleTransporter_eq_none_iff O hQ (isQIsometry_one' Q) hgens, not_not, one_smul]
  rfl

/-- **Class representatives**: the first entry of `T` in the `J`-orbit of `z` (`z` itself if
there is none). On the entries of `T` this partitions by arity and `J`-orbit
(`classRep_eq_classRep_iff`). -/
def classRep (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (T : List (List (Fin d → ℚ))) (z : List (Fin d → ℚ)) : List (Fin d → ℚ) :=
  (T.find? (sameOrbit O Q gens z)).getD z

/-- The representative lies in the orbit. -/
theorem inOrbit_classRep (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (T : List (List (Fin d → ℚ))) (z : List (Fin d → ℚ)) :
    InOrbit gens z (classRep O Q gens T z) := by
  unfold classRep
  cases hf : T.find? (sameOrbit O Q gens z) with
  | none => exact InOrbit.refl gens z
  | some w => exact (sameOrbit_iff O hQ hgens z w).1 (List.find?_some hf)

/-- Tuples in one orbit have the same representative, provided the orbit meets `T`. -/
theorem classRep_eq_of_inOrbit (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {T : List (List (Fin d → ℚ))}
    {z z' : List (Fin d → ℚ)} (hz : z ∈ T) (h : InOrbit gens z z') :
    classRep O Q gens T z' = classRep O Q gens T z := by
  have hp : sameOrbit O Q gens z' = sameOrbit O Q gens z := by
    funext w
    rw [Bool.eq_iff_iff, sameOrbit_iff O hQ hgens, sameOrbit_iff O hQ hgens]
    exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩
  obtain ⟨w, hw⟩ : ∃ w, T.find? (sameOrbit O Q gens z) = some w :=
    Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨z, hz, (sameOrbit_iff O hQ hgens z z).2 (InOrbit.refl gens z)⟩)
  unfold classRep
  rw [hp, hw]
  rfl

/-- **Classes by arity and orbit**: on the entries of `T`, two tuples have the same
representative exactly when they lie in one `J`-orbit. -/
theorem classRep_eq_classRep_iff (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) {T : List (List (Fin d → ℚ))}
    {z z' : List (Fin d → ℚ)} (hz : z ∈ T) :
    classRep O Q gens T z = classRep O Q gens T z' ↔ InOrbit gens z z' := by
  constructor
  · intro h
    have h₁ := inOrbit_classRep O hQ hgens T z
    have h₂ := inOrbit_classRep O hQ hgens T z'
    rw [h] at h₁
    exact h₁.trans h₂.symm
  · intro h
    exact (classRep_eq_of_inOrbit O hQ hgens hz h).symm

end Orbits

/-! ### Labeling cosets of tuples -/

section LabelCosets

variable {d m : ℕ} {gens : List (GL (Fin d) ℤ)} {perms : List (Perm (Fin m))}
  {ρ : GL (Fin d) ℤ → Perm (Fin m)} {Q : Matrix (Fin d) (Fin d) ℚ}

/-- **The labeling coset** `C_z = {λ ∘ ρ(h) : h ∈ J, h z = z₀}` of the paper, as a set (the
numbering `λ` of `Ω = Fin m` is the identity). -/
def cosetSet (gens : List (GL (Fin d) ℤ)) (ρ : GL (Fin d) ℤ → Perm (Fin m))
    (z z₀ : List (Fin d → ℚ)) : Set (Perm (Fin m)) :=
  {π | ∃ h ∈ closureList gens, tupAct h z = z₀ ∧ ρ h = π}

/-- **The labeling coset `C_z`, computed**: Lemma 11 gives `{h ∈ J : h z = z₀} = h₀ ⟨H₀⟩`
(`tupleTransporter` from `z` to `z₀` in `1 · J`), and `C_z = ρ(h₀) ⟨ρ(H₀)⟩` is returned by its
representative and generators, converted by `toPermJ`. (`(1, [])` if `z₀` is not in the orbit of
`z`, which does not occur for class representatives.) -/
def labelCosetOf (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (z z₀ : List (Fin d → ℚ)) :
    Perm (Fin m) × List (Perm (Fin m)) :=
  match tupleTransporter O Q 1 gens z z₀ with
  | some p => (toPermJ O gens perms p.1, p.2.map (toPermJ O gens perms))
  | none => (1, [])

/-- The computed labeling coset is `C_z`. -/
theorem mem_labelCosetOf_iff (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {z z₀ : List (Fin d → ℚ)} (h : InOrbit gens z z₀) (ℓ : Perm (Fin m)) :
    ℓ ∈ labelingCoset (labelCosetOf O Q gens perms z z₀).1 (labelCosetOf O Q gens perms z z₀).2 ↔
      ℓ ∈ cosetSet gens ρ z z₀ := by
  have hne : tupleTransporter O Q 1 gens z z₀ ≠ none := by
    rw [ne_eq, tupleTransporter_eq_none_iff O hQ (isQIsometry_one' Q) hgens, not_not, one_smul]
    exact h
  obtain ⟨⟨h₀, H₀⟩, hp⟩ := Option.ne_none_iff_exists'.1 hne
  have hset := tupleTransporter_eq_some O hQ (isQIsometry_one' Q) hgens hp
  rw [one_smul] at hset
  have hmem : ∀ u, u ∈ h₀ • (Subgroup.closure {x | x ∈ H₀} : Set (GL (Fin d) ℤ)) ↔
      u ∈ closureList gens ∧ tupAct u z = z₀ := by
    intro u
    rw [← hset]
    rfl
  have hh₀ : h₀ ∈ closureList gens ∧ tupAct h₀ z = z₀ := (hmem h₀).1 (TwoAdic.mem_smul_closure_self h₀ H₀)
  have hH₀ : ∀ x ∈ closureList H₀, x ∈ closureList gens := by
    intro x hx
    have h1 := ((hmem (h₀ * x)).1 (Set.smul_mem_smul_set hx)).1
    have h2 := (closureList gens).mul_mem ((closureList gens).inv_mem hh₀.1) h1
    rwa [inv_mul_cancel_left] at h2
  have hH₀' : ∀ x ∈ H₀, x ∈ closureList gens := fun x hx => hH₀ x (Subgroup.subset_closure hx)
  simp only [labelCosetOf, hp]
  rw [toPermJ_eq O hQ hgens hρ hh₀.1,
    List.map_congr_left (fun x hx => toPermJ_eq O hQ hgens hρ (hH₀' x hx))]
  simp only [labelingCoset, Set.mem_ofPred_eq]
  rw [hρ.mem_closure_map_iff hH₀']
  constructor
  · rintro ⟨g, hg, hgℓ⟩
    obtain ⟨hu, huz⟩ := (hmem (h₀ * g)).1 (Set.smul_mem_smul_set hg)
    refine ⟨h₀ * g, hu, huz, ?_⟩
    rw [hρ.map_mul h₀ hh₀.1 g (hH₀ g hg), hgℓ, mul_inv_cancel_left]
  · rintro ⟨u, hu, huz, rfl⟩
    obtain ⟨g, hg, rfl⟩ := Set.mem_smul_set.1 ((hmem u).2 ⟨hu, huz⟩)
    refine ⟨g, hg, ?_⟩
    rw [smul_eq_mul, hρ.map_mul h₀ hh₀.1 g (hH₀ g hg), inv_mul_cancel_left]

/-- **Nonempty**: `C_z ≠ ∅` for `z` in the orbit of `z₀`. -/
theorem cosetSet_nonempty {z z₀ : List (Fin d → ℚ)} (h : InOrbit gens z z₀) :
    (cosetSet gens ρ z z₀).Nonempty := by
  obtain ⟨g, hg, hgz⟩ := h
  exact ⟨ρ g, g, hg, hgz, rfl⟩

/-- **Disjointness** (pointwise form): a labeling coset determines its tuple. -/
theorem eq_of_mem_cosetSet (hρ : IsFaithfulRep gens perms ρ) {z z' z₀ : List (Fin d → ℚ)}
    {ℓ : Perm (Fin m)} (h : ℓ ∈ cosetSet gens ρ z z₀) (h' : ℓ ∈ cosetSet gens ρ z' z₀) :
    z = z' := by
  obtain ⟨g, hg, hgz, rfl⟩ := h
  obtain ⟨g', hg', hgz', hgg⟩ := h'
  obtain rfl := hρ.injOn hg' hg hgg
  exact tupAct_injective g' (hgz'.trans hgz.symm).symm

/-- **Disjointness**: for one representative `z₀`, distinct tuples give disjoint labeling
cosets. -/
theorem disjoint_cosetSet (hρ : IsFaithfulRep gens perms ρ) {z z' z₀ : List (Fin d → ℚ)}
    (hne : z ≠ z') : Disjoint (cosetSet gens ρ z z₀) (cosetSet gens ρ z' z₀) :=
  Set.disjoint_left.2 fun _ h h' => hne (eq_of_mem_cosetSet hρ h h')

/-- **Equivariance**: `C_{jz} = C_z ∘ ρ(j)⁻¹` for `j ∈ J`, in the form `ℓ ∈ C_{jz} ↔ ℓ ρ(j) ∈ C_z`
(this is the relabeling of `C_z` by `ρ(j)`). -/
theorem mem_cosetSet_tupAct_iff (hρ : IsFaithfulRep gens perms ρ) {j : GL (Fin d) ℤ}
    (hj : j ∈ closureList gens) (z z₀ : List (Fin d → ℚ)) (ℓ : Perm (Fin m)) :
    ℓ ∈ cosetSet gens ρ (tupAct j z) z₀ ↔ ℓ * ρ j ∈ cosetSet gens ρ z z₀ := by
  constructor
  · rintro ⟨h, hh, hhz, rfl⟩
    exact ⟨h * j, mul_mem hh hj, by rw [tupAct_mul]; exact hhz, hρ.map_mul h hh j hj⟩
  · rintro ⟨h, hh, hhz, hhℓ⟩
    refine ⟨h * j⁻¹, mul_mem hh (inv_mem hj), ?_, ?_⟩
    · rw [tupAct_mul, ← tupAct_mul j⁻¹ j, inv_mul_cancel, tupAct_one]
      exact hhz
    · rw [hρ.map_mul h hh j⁻¹ (inv_mem hj), hρ.map_inv hj, hhℓ, mul_inv_cancel_right]

/-- **The distinguished labeling coset `λ ∘ ρ(J)`** (`HFObj.coset 1 perms`): its stabilizer
under relabeling is exactly `ρ(J)`. -/
theorem isoBy_coset_perms_iff (hρ : IsFaithfulRep gens perms ρ) (φ : Perm (Fin m)) :
    HFObj.IsoBy φ (.coset 1 perms) (.coset 1 perms) ↔ ∃ h ∈ closureList gens, ρ h = φ := by
  rw [isoBy_coset_iff, ← hρ.mem_closure_perms_iff]
  simp only [labelingCoset, inv_one, one_mul, Set.mem_ofPred_eq]
  constructor
  · intro h
    have := (h 1).1 (one_mem _)
    rwa [one_mul] at this
  · intro hφ ℓ
    refine ⟨fun hℓ => mul_mem hℓ hφ, fun hℓ => ?_⟩
    have := mul_mem hℓ (inv_mem hφ)
    rwa [mul_inv_cancel_right] at this

/-- **Equivariance of the computed labeling cosets** on the full orbit of `z₀`:
`C_{jz} = C_z ∘ ρ(j)⁻¹` for `j ∈ J`, i.e. `ℓ ∈ C_{jz} ↔ ℓ ρ(j) ∈ C_z`. -/
theorem mem_labelCosetOf_tupAct_iff (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {z z₀ : List (Fin d → ℚ)} (h : InOrbit gens z z₀) {j : GL (Fin d) ℤ}
    (hj : j ∈ closureList gens) (ℓ : Perm (Fin m)) :
    ℓ ∈ labelingCoset (labelCosetOf O Q gens perms (tupAct j z) z₀).1
        (labelCosetOf O Q gens perms (tupAct j z) z₀).2 ↔
      ℓ * ρ j ∈ labelingCoset (labelCosetOf O Q gens perms z z₀).1
        (labelCosetOf O Q gens perms z z₀).2 := by
  have h' : InOrbit gens (tupAct j z) z₀ := (InOrbit.symm ⟨j, hj, rfl⟩).trans h
  rw [mem_labelCosetOf_iff O hQ hgens hρ h', mem_labelCosetOf_iff O hQ hgens hρ h]
  exact mem_cosetSet_tupAct_iff hρ hj z z₀ ℓ

/-- **Disjointness of the computed labeling cosets**: for tuples `z`, `z'` in the orbit of `z₀`,
the labeling cosets `C_z`, `C_{z'}` meet only if `z = z'`; and they are nonempty. -/
theorem eq_of_mem_labelCosetOf (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {z z' z₀ : List (Fin d → ℚ)} (h : InOrbit gens z z₀) (h' : InOrbit gens z' z₀)
    {ℓ : Perm (Fin m)}
    (hℓ : ℓ ∈ labelingCoset (labelCosetOf O Q gens perms z z₀).1
      (labelCosetOf O Q gens perms z z₀).2)
    (hℓ' : ℓ ∈ labelingCoset (labelCosetOf O Q gens perms z' z₀).1
      (labelCosetOf O Q gens perms z' z₀).2) : z = z' :=
  eq_of_mem_cosetSet hρ ((mem_labelCosetOf_iff O hQ hgens hρ h ℓ).1 hℓ)
    ((mem_labelCosetOf_iff O hQ hgens hρ h' ℓ).1 hℓ')

end LabelCosets

/-! ### The encoding `E(X)` and `Iso(E(X), E(Y)) = ρ(J_{X→Y})` -/

section Encoding

variable {d m : ℕ}

/-- The position of a record `(c, z)` in the encoding: the representative of the class of `z`
among the tuples `T`, and the color `c`. -/
def posOf (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (T : List (List (Fin d → ℚ))) (r : Record d) : List (Fin d → ℚ) × ℕ :=
  (classRep O Q gens T r.2, r.1)

/-- The class–color positions of the records `R` (classes among the tuples of `R`), without
repetition: the paper's "common order by class and color". -/
def positions (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (R : List (Record d)) : List (List (Fin d → ℚ) × ℕ) :=
  (R.map (posOf O Q gens (R.map Prod.snd))).dedup

/-- The labeling-coset atom of a record `(c, z)`: `C_z`, for the representative `z₀` of the
class of `z` among the tuples `T`. -/
def atomOf (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Perm (Fin m))) (T : List (List (Fin d → ℚ))) (r : Record d) : HFObj m :=
  .coset (labelCosetOf O Q gens perms r.2 (classRep O Q gens T r.2)).1
    (labelCosetOf O Q gens perms r.2 (classRep O Q gens T r.2)).2

/-- The set of the labeling cosets of the records of `X` at the position `k`. -/
def cellOf (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Perm (Fin m))) (T : List (List (Fin d → ℚ))) (X : List (Record d))
    (k : List (Fin d → ℚ) × ℕ) : HFObj m :=
  .set ((X.filter fun r => decide (posOf O Q gens T r = k)).map (atomOf O Q gens perms T))

/-- **The encoding `E(X)`** relative to the records `R` (in Corollary 1, `R = X ∪ Y_t`): the
tuple, indexed by the class–color positions of `R`, of the sets of the labeling cosets `C_z` of
the records `(c, z)` of `X` at that position, followed by the distinguished labeling coset
`λ ∘ ρ(J)` (`HFObj.coset 1 perms`). The ground set is `Ω = Fin m`. -/
def encodeIn (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Perm (Fin m))) (R X : List (Record d)) : HFObj m :=
  .tuple ((positions O Q gens R).map (cellOf O Q gens perms (R.map Prod.snd) X) ++
    [.coset 1 perms])

variable {gens : List (GL (Fin d) ℤ)} {perms : List (Perm (Fin m))}
  {ρ : GL (Fin d) ℤ → Perm (Fin m)} {Q : Matrix (Fin d) (Fin d) ℚ}

/-- The position of every record of `R` occurs among the positions of `R`. -/
theorem posOf_mem_positions (O : MembershipOracle) {R : List (Record d)} {r : Record d}
    (hr : r ∈ R) : posOf O Q gens (R.map Prod.snd) r ∈ positions O Q gens R :=
  List.mem_dedup.2 (List.mem_map_of_mem hr)

/-- Relabeling the encoding: componentwise on the positions and on the distinguished coset. -/
theorem isoBy_encodeIn_iff_cells (O : MembershipOracle) (φ : Perm (Fin m))
    (R X Y : List (Record d)) :
    HFObj.IsoBy φ (encodeIn O Q gens perms R X) (encodeIn O Q gens perms R Y) ↔
      (∀ k ∈ positions O Q gens R, HFObj.IsoBy φ (cellOf O Q gens perms (R.map Prod.snd) X k)
        (cellOf O Q gens perms (R.map Prod.snd) Y k)) ∧
      HFObj.IsoBy φ (.coset 1 perms) (.coset 1 perms) := by
  rw [encodeIn, encodeIn, isoBy_tuple_iff, forall₂_map_append_singleton_iff]

/-- Relabeling one position: every record of either side at that position corresponds to some
record of the other side at that position. -/
theorem isoBy_cellOf_iff (O : MembershipOracle) (T : List (List (Fin d → ℚ))) (φ : Perm (Fin m))
    (X Y : List (Record d)) (k : List (Fin d → ℚ) × ℕ) :
    HFObj.IsoBy φ (cellOf O Q gens perms T X k) (cellOf O Q gens perms T Y k) ↔
      (∀ x ∈ X, posOf O Q gens T x = k → ∃ y ∈ Y, posOf O Q gens T y = k ∧
        HFObj.IsoBy φ (atomOf O Q gens perms T x) (atomOf O Q gens perms T y)) ∧
      (∀ y ∈ Y, posOf O Q gens T y = k → ∃ x ∈ X, posOf O Q gens T x = k ∧
        HFObj.IsoBy φ (atomOf O Q gens perms T x) (atomOf O Q gens perms T y)) := by
  rw [cellOf, cellOf, isoBy_set_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx hxk => ?_, fun y hy hyk => ?_⟩
    · obtain ⟨b, hb, hxb⟩ :=
        h₁ _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true hxk⟩))
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      obtain ⟨hy, hyk⟩ := List.mem_filter.1 hy
      exact ⟨y, hy, of_decide_eq_true hyk, hxb⟩
    · obtain ⟨a, ha, hay⟩ :=
        h₂ _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hy, decide_eq_true hyk⟩))
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hx, hxk⟩ := List.mem_filter.1 hx
      exact ⟨x, hx, of_decide_eq_true hxk, hay⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hx, hxk⟩ := List.mem_filter.1 hx
      obtain ⟨y, hy, hyk, hxy⟩ := h₁ x hx (of_decide_eq_true hxk)
      exact ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hy, decide_eq_true hyk⟩), hxy⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      obtain ⟨hy, hyk⟩ := List.mem_filter.1 hy
      obtain ⟨x, hx, hxk, hxy⟩ := h₂ y hy (of_decide_eq_true hyk)
      exact ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true hxk⟩), hxy⟩

/-- Relabeling atoms: `IsoBy φ C_x C_y` is `C_y = C_x φ⁻¹` for the labeling cosets as sets. -/
theorem isoBy_atomOf_iff (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    (T : List (List (Fin d → ℚ))) (φ : Perm (Fin m)) (x y : Record d) :
    HFObj.IsoBy φ (atomOf O Q gens perms T x) (atomOf O Q gens perms T y) ↔
      ∀ ℓ, ℓ ∈ cosetSet gens ρ y.2 (classRep O Q gens T y.2) ↔
        ℓ * φ ∈ cosetSet gens ρ x.2 (classRep O Q gens T x.2) := by
  rw [atomOf, atomOf, isoBy_coset_iff]
  refine forall_congr' fun ℓ => ?_
  rw [mem_labelCosetOf_iff O hQ hgens hρ (inOrbit_classRep O hQ hgens T y.2),
    mem_labelCosetOf_iff O hQ hgens hρ (inOrbit_classRep O hQ hgens T x.2)]

/-- Moving a record by `h ∈ J` keeps its position (when its tuple is among `T`). -/
theorem posOf_recAct (O : MembershipOracle) (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g)
    {T : List (List (Fin d → ℚ))} {x : Record d} (hx : x.2 ∈ T) {h : GL (Fin d) ℤ}
    (hh : h ∈ closureList gens) : posOf O Q gens T (recAct h x) = posOf O Q gens T x := by
  simp only [posOf, recAct]
  rw [classRep_eq_of_inOrbit O hQ hgens hx ⟨h, hh, rfl⟩]

/-- **Equivariance of the atoms**: relabeling by `ρ(h)` carries `C_x` to `C_{h x}`. -/
theorem isoBy_atomOf_recAct (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {T : List (List (Fin d → ℚ))} {x : Record d} (hx : x.2 ∈ T) {h : GL (Fin d) ℤ}
    (hh : h ∈ closureList gens) :
    HFObj.IsoBy (ρ h) (atomOf O Q gens perms T x) (atomOf O Q gens perms T (recAct h x)) := by
  rw [isoBy_atomOf_iff O hQ hgens hρ]
  intro ℓ
  simp only [recAct]
  rw [classRep_eq_of_inOrbit O hQ hgens hx ⟨h, hh, rfl⟩]
  exact mem_cosetSet_tupAct_iff hρ hh x.2 _ ℓ

/-- **Disjointness of the atoms**: if relabeling by `ρ(h)` carries `C_x` to `C_y` and `y` has the
position of `x`, then `y = h x`. -/
theorem eq_recAct_of_isoBy_atomOf (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {T : List (List (Fin d → ℚ))} {x y : Record d} {h : GL (Fin d) ℤ}
    (hh : h ∈ closureList gens)
    (hxy : HFObj.IsoBy (ρ h) (atomOf O Q gens perms T x) (atomOf O Q gens perms T y))
    (hk : posOf O Q gens T y = posOf O Q gens T x) : y = recAct h x := by
  rw [isoBy_atomOf_iff O hQ hgens hρ] at hxy
  simp only [posOf, Prod.mk.injEq] at hk
  obtain ⟨hrep, hcol⟩ := hk
  obtain ⟨ℓ, hℓ⟩ := cosetSet_nonempty (ρ := ρ) (inOrbit_classRep O hQ hgens T y.2)
  rw [hrep] at hxy hℓ
  have h1 : ℓ ∈ cosetSet gens ρ (tupAct h x.2) (classRep O Q gens T x.2) :=
    (mem_cosetSet_tupAct_iff hρ hh x.2 _ ℓ).2 ((hxy ℓ).1 hℓ)
  exact Prod.ext hcol (eq_of_mem_cosetSet hρ hℓ h1)

/-- **Key identity of Corollary 1**: `Iso(E(X), E(Y)) = ρ(J_{X→Y})`. For record sets `X`, `Y`
contained in `R`, relabeling by `φ` carries `E(X)` to `E(Y)` exactly when `φ = ρ(h)` for some
`h ∈ J` mapping `X` onto `Y`. -/
theorem isoBy_encodeIn_iff (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {R X Y : List (Record d)} (hX : ∀ r ∈ X, r ∈ R) (hY : ∀ r ∈ Y, r ∈ R) (φ : Perm (Fin m)) :
    HFObj.IsoBy φ (encodeIn O Q gens perms R X) (encodeIn O Q gens perms R Y) ↔
      ∃ h ∈ closureList gens, MapsRecords h X Y ∧ ρ h = φ := by
  have hXT : ∀ r ∈ X, r.2 ∈ R.map Prod.snd := fun r hr => List.mem_map_of_mem (hX r hr)
  rw [isoBy_encodeIn_iff_cells]
  constructor
  · rintro ⟨hcells, hD⟩
    obtain ⟨h, hh, rfl⟩ := (isoBy_coset_perms_iff hρ φ).1 hD
    refine ⟨h, hh, fun r => ⟨fun hr => ?_, fun hr => ?_⟩, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      obtain ⟨y, hy, hyk, hxy⟩ := ((isoBy_cellOf_iff O _ _ X Y _).1
        (hcells _ (posOf_mem_positions O (hX x hx)))).1 x hx rfl
      rw [← eq_recAct_of_isoBy_atomOf O hQ hgens hρ hh hxy hyk]
      exact hy
    · obtain ⟨x, hx, hxk, hxr⟩ := ((isoBy_cellOf_iff O _ _ X Y _).1
        (hcells _ (posOf_mem_positions O (hY r hr)))).2 r hr rfl
      exact List.mem_map.2 ⟨x, hx, (eq_recAct_of_isoBy_atomOf O hQ hgens hρ hh hxr hxk.symm).symm⟩
  · rintro ⟨h, hh, hmaps, rfl⟩
    refine ⟨fun k _ => (isoBy_cellOf_iff O _ _ X Y k).2 ⟨?_, ?_⟩,
      (isoBy_coset_perms_iff hρ _).2 ⟨h, hh, rfl⟩⟩
    · intro x hx hxk
      refine ⟨recAct h x, (hmaps _).1 (List.mem_map_of_mem hx), ?_,
        isoBy_atomOf_recAct O hQ hgens hρ (hXT x hx) hh⟩
      rw [posOf_recAct O hQ hgens (hXT x hx) hh]
      exact hxk
    · intro y hy hyk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hmaps y).2 hy)
      refine ⟨x, hx, ?_, isoBy_atomOf_recAct O hQ hgens hρ (hXT x hx) hh⟩
      rw [← posOf_recAct O hQ hgens (hXT x hx) hh]
      exact hyk

/-- **Key identity of Corollary 1, as sets of permutations of `Ω = Fin m`**:
`Iso(E(X), E(Y)) = ρ(J_{X→Y})`. -/
theorem setOf_isoBy_encodeIn (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {R X Y : List (Record d)} (hX : ∀ r ∈ X, r ∈ R) (hY : ∀ r ∈ Y, r ∈ R) :
    {φ | HFObj.IsoBy φ (encodeIn O Q gens perms R X) (encodeIn O Q gens perms R Y)} =
      ρ '' {h | h ∈ closureList gens ∧ MapsRecords h X Y} := by
  ext φ
  rw [Set.mem_ofPred_eq, isoBy_encodeIn_iff O hQ hgens hρ hX hY, Set.mem_image]
  constructor
  · rintro ⟨h, hh, hm, rfl⟩
    exact ⟨h, ⟨hh, hm⟩, rfl⟩
  · rintro ⟨h, ⟨hh, hm⟩, rfl⟩
    exact ⟨h, hh, hm, rfl⟩

end Encoding

/-! ### Canonization ([SW19, Thm. 17]) and comparison of canonical forms -/

section Canon

variable {m : ℕ}

/-- Generators of `Sym(Fin m)`: all transpositions. -/
def symGens (m : ℕ) : List (Perm (Fin m)) :=
  (List.finRange m).flatMap fun i => (List.finRange m).map fun j => swap i j

/-- The transpositions generate `Sym(Fin m)`. -/
theorem closureList_symGens (m : ℕ) : closureList (symGens m) = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
  refine Subgroup.closure_mono ?_
  rintro σ ⟨i, j, -, rfl⟩
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩

/-- Every labeling lies in the full labeling coset `1 · Sym(Fin m)`. -/
theorem mem_labelingCoset_symGens (ℓ : Perm (Fin m)) : ℓ ∈ labelingCoset 1 (symGens m) := by
  simp only [labelingCoset, Set.mem_ofPred_eq, closureList_symGens, Subgroup.mem_top]

/-- With all labelings allowed, relabeling the pair `(E, Sym(Fin m))` is relabeling `E`. -/
theorem isoBy_pair_symGens_iff (φ : Perm (Fin m)) (E F : HFObj m) :
    HFObj.IsoBy φ (HFObj.pair E 1 (symGens m)) (HFObj.pair F 1 (symGens m)) ↔
      HFObj.IsoBy φ E F := by
  rw [HFObj.pair, HFObj.pair, isoBy_tuple_iff, List.forall₂_cons, List.forall₂_cons,
    isoBy_coset_iff]
  constructor
  · rintro ⟨h, -, -⟩
    exact h
  · intro h
    exact ⟨h, fun ℓ => iff_of_true (mem_labelingCoset_symGens _) (mem_labelingCoset_symGens _),
      List.Forall₂.nil⟩

/-- **The canonical form** `E^{ℓ_E}` of an encoding, for the representative `ℓ_E` of its canonical
labeling coset `CL(E, Sym(Fin m))` ([SW19, Thm. 17], all labelings allowed). -/
def canonForm (CL : CanonLabelingOracle) (E : HFObj m) : HFObj m :=
  relabelObj (CL.run E 1 (symGens m)).1 E

/-- Equal canonical forms: `ℓ_F⁻¹ ℓ_E` carries `E` to `F`. -/
theorem isoBy_of_isoBy_canonForm (CL : CanonLabelingOracle) {E F : HFObj m}
    (h : HFObj.IsoBy 1 (canonForm CL E) (canonForm CL F)) :
    HFObj.IsoBy ((CL.run F 1 (symGens m)).1⁻¹ * (CL.run E 1 (symGens m)).1) E F := by
  have h1 := (isoBy_relabelObj (CL.run E 1 (symGens m)).1 E).trans h
  have h2 := h1.trans (isoBy_relabelObj (CL.run F 1 (symGens m)).1 F).symm
  rwa [one_mul] at h2

/-- Related encodings have equal canonical forms, by (CL1) and (CL2). -/
theorem isoBy_canonForm_of_isoBy (CL : CanonLabelingOracle) {E F : HFObj m} {ψ : Perm (Fin m)}
    (hψ : HFObj.IsoBy ψ E F) : HFObj.IsoBy 1 (canonForm CL E) (canonForm CL F) := by
  have hpair := (isoBy_pair_symGens_iff ψ E F).2 hψ
  have hF := (CL.iso_invariant ψ E F 1 1 (symGens m) (symGens m) hpair
    (CL.run E 1 (symGens m)).1).1 (mem_labelingCoset_self _ _)
  have haut := (CL.mem_run_iff F 1 (symGens m) (mem_labelingCoset_self _ _) _).1 hF
  have hσ := (isoBy_pair_symGens_iff _ F F).1 (HFObj.mem_aut.1 haut)
  have h1 := (((isoBy_relabelObj (CL.run E 1 (symGens m)).1 E).symm.trans hψ).trans hσ).trans
    (isoBy_relabelObj (CL.run F 1 (symGens m)).1 F)
  have e : (CL.run F 1 (symGens m)).1 * ((CL.run F 1 (symGens m)).1⁻¹ *
      ((CL.run E 1 (symGens m)).1 * ψ⁻¹) * (ψ * (CL.run E 1 (symGens m)).1⁻¹)) = 1 := by
    group
  rw [e] at h1
  exact h1

/-- **Comparing canonical forms** decides whether two encodings are related by a relabeling. -/
theorem objEqTest_canonForm_iff (CL : CanonLabelingOracle) (M : MembershipOracle)
    (E F : HFObj m) :
    objEqTest M (canonForm CL E) (canonForm CL F) = true ↔ ∃ ψ, HFObj.IsoBy ψ E F := by
  rw [objEqTest_iff]
  exact ⟨fun h => ⟨_, isoBy_of_isoBy_canonForm CL h⟩,
    fun ⟨_, hψ⟩ => isoBy_canonForm_of_isoBy CL hψ⟩

/-- **The source output coset is `ℓ_E ∘ Aut(E)`**: its generators generate `Aut(E)`. -/
theorem mem_closure_canon_iff (CL : CanonLabelingOracle) (E : HFObj m) (σ : Perm (Fin m)) :
    σ ∈ closureList (CL.run E 1 (symGens m)).2 ↔ HFObj.IsoBy σ E E := by
  rw [CL.closure_run_eq_aut, HFObj.mem_aut, isoBy_pair_symGens_iff]

end Canon

/-! ### Converting the result back to matrices -/

section Convert

variable {d m : ℕ} {gens : List (GL (Fin d) ℤ)} {perms : List (Perm (Fin m))}
  {ρ : GL (Fin d) ℤ → Perm (Fin m)}

/-- **Generators of `J_X` from generators of `ρ(J_X)`**: if `⟨L⟩ = ρ(J_X)`, converting `L` back to
matrices gives generators of `J_X = {g ∈ J : g X = X}`. -/
theorem closure_map_toMatJ (O : MembershipOracle) (hρ : IsFaithfulRep gens perms ρ)
    {X : List (Record d)} {L : List (Perm (Fin m))}
    (hL : ∀ σ, σ ∈ closureList L ↔ ∃ h ∈ closureList gens, MapsRecords h X X ∧ ρ h = σ) :
    (∀ x ∈ L.map (toMatJ O gens perms), x ∈ closureList gens) ∧
      ∀ g, g ∈ closureList (L.map (toMatJ O gens perms)) ↔
        g ∈ closureList gens ∧ MapsRecords g X X := by
  have hspec : ∀ σ ∈ L, toMatJ O gens perms σ ∈ closureList gens ∧
      ρ (toMatJ O gens perms σ) = σ := by
    intro σ hσ
    obtain ⟨h, hh, -, rfl⟩ := (hL σ).1 (Subgroup.subset_closure hσ)
    exact toMatJ_spec O hρ ((hρ.mem_closure_perms_iff _).2 ⟨h, hh, rfl⟩)
  have hHJ : ∀ x ∈ L.map (toMatJ O gens perms), x ∈ closureList gens := by
    intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hx
    exact (hspec σ hσ).1
  have hmapρ : (L.map (toMatJ O gens perms)).map ρ = L := by
    rw [List.map_map]
    exact (List.map_congr_left fun σ hσ => (hspec σ hσ).2).trans (List.map_id L)
  have hclJ : closureList (L.map (toMatJ O gens perms)) ≤ closureList gens := by
    rw [closureList, Subgroup.closure_le]
    exact fun x hx => hHJ x hx
  refine ⟨hHJ, fun g => ⟨fun hg => ?_, fun ⟨hg, hgX⟩ => ?_⟩⟩
  · have hgJ := hclJ hg
    have hρg : ρ g ∈ closureList L := by
      rw [← hmapρ, hρ.mem_closure_map_iff hHJ]
      exact ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hhX, hhg⟩ := (hL _).1 hρg
    rw [← hρ.injOn hh hgJ hhg]
    exact ⟨hh, hhX⟩
  · have hρg : ρ g ∈ closureList L := (hL _).2 ⟨g, hg, hgX, rfl⟩
    rw [← hmapρ, hρ.mem_closure_map_iff hHJ] at hρg
    obtain ⟨g', hg', hg'g⟩ := hρg
    rwa [hρ.injOn (hclJ hg') hg hg'g] at hg'

/-- **The transporter is the coset `a J_X`** for any `a ∈ J` mapping `X` onto `Y`. -/
theorem setOf_mapsRecords_eq_smul {X Y : List (Record d)} {a : GL (Fin d) ℤ}
    {H : List (GL (Fin d) ℤ)} (ha : a ∈ closureList gens) (haXY : MapsRecords a X Y)
    (hH : ∀ g, g ∈ closureList H ↔ g ∈ closureList gens ∧ MapsRecords g X X) :
    {g | g ∈ closureList gens ∧ MapsRecords g X Y} = a • (closureList H : Set (GL (Fin d) ℤ)) := by
  ext g
  rw [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, hH]
  constructor
  · rintro ⟨hg, hgXY⟩
    exact ⟨mul_mem (inv_mem ha) hg, hgXY.trans haXY.inv⟩
  · rintro ⟨hg, hgX⟩
    have hg' : g = a * (a⁻¹ * g) := (mul_inv_cancel_left a g).symm
    refine ⟨?_, ?_⟩
    · rw [hg']
      exact mul_mem ha hg
    · rw [hg']
      exact hgX.trans haXY

end Convert

section OutputCoset

variable {d m : ℕ} {gens : List (GL (Fin d) ℤ)} {perms : List (Perm (Fin m))}
  {ρ : GL (Fin d) ℤ → Perm (Fin m)} {Q : Matrix (Fin d) (Fin d) ℚ}

/-- **The source output coset equals `ℓ_X ∘ ρ(J_X)`**: for `X ⊆ R`, the canonical labeling coset
of `E(X)` (all labelings allowed) consists of the `ℓ_X ρ(h)` with `h ∈ J`, `h X = X`, where `ℓ_X`
is its returned representative. -/
theorem mem_canon_encodeIn_iff (CL : CanonLabelingOracle) (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {R X : List (Record d)} (hX : ∀ r ∈ X, r ∈ R) (ℓ : Perm (Fin m)) :
    ℓ ∈ labelingCoset (CL.run (encodeIn O Q gens perms R X) 1 (symGens m)).1
        (CL.run (encodeIn O Q gens perms R X) 1 (symGens m)).2 ↔
      ∃ h ∈ closureList gens, MapsRecords h X X ∧
        ℓ = (CL.run (encodeIn O Q gens perms R X) 1 (symGens m)).1 * ρ h := by
  rw [CL.mem_run_iff _ 1 (symGens m) (mem_labelingCoset_self _ _), HFObj.mem_aut,
    isoBy_pair_symGens_iff, isoBy_encodeIn_iff O hQ hgens hρ hX hX]
  refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e
    rw [e, mul_inv_cancel_left]
  · intro e
    rw [e, inv_mul_cancel_left]

end OutputCoset

end CanonTransporter

open CanonTransporter

variable {d m : ℕ}

/-- **Corollary 1, inner step: the transporter `J_{X→Y}` by canonical labeling.** For record sets
`X`, `Y` (colored ordered tuples of rational vectors in the coordinates of the reference lattice),
`J = ⟨gens⟩` and its faithful action on `Ω = Fin m` given on generators by `perms`: encode both
record sets relative to `X ∪ Y` (`encodeIn`), canonize both encodings over the ground set `Ω` with
all labelings allowed ([SW19, Thm. 17], `CanonLabelingOracle`), and compare the canonical forms
(`objEqTest`). Different forms give `none`. For identical forms with canonical labelings `ℓ_X`,
`ℓ_Y`, return the representative `ℓ_Y⁻¹ ℓ_X ∈ ρ(J_{X→Y})` and the generators of the source output
coset `ℓ_X ∘ ρ(J_X)`, converted back to matrices (`toMatJ`): `J_{X→Y} = h J_X`. -/
def jTransporterF (CL : CanonLabelingOracle) (O : MembershipOracle)
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m)))
    (X Y : List (Record d)) : Option (GL (Fin d) ℤ × List (GL (Fin d) ℤ)) :=
  let EX := encodeIn O Q gens perms (X ++ Y) X
  let EY := encodeIn O Q gens perms (X ++ Y) Y
  if objEqTest O (canonForm CL EX) (canonForm CL EY) then
    some (toMatJ O gens perms ((CL.run EY 1 (symGens m)).1⁻¹ * (CL.run EX 1 (symGens m)).1),
      (CL.run EX 1 (symGens m)).2.map (toMatJ O gens perms))
  else none

variable {gens : List (GL (Fin d) ℤ)} {perms : List (Perm (Fin m))}
  {ρ : GL (Fin d) ℤ → Perm (Fin m)} {Q : Matrix (Fin d) (Fin d) ℚ}

/-- **Specification of `jTransporterF`** (Corollary 1, inner step). `none` exactly when no
`h ∈ J` maps `X` onto `Y`; otherwise the returned representative `a` and generators `H` lie in
`J`, `⟨H⟩ = J_X`, and `{h ∈ J : h X = Y} = a ⟨H⟩`. -/
theorem jTransporterF_spec (CL : CanonLabelingOracle) (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    (X Y : List (Record d)) :
    (jTransporterF CL O Q gens perms X Y = none ↔
        ¬∃ h ∈ closureList gens, MapsRecords h X Y) ∧
      ∀ a H, jTransporterF CL O Q gens perms X Y = some (a, H) →
        a ∈ closureList gens ∧ (∀ x ∈ H, x ∈ closureList gens) ∧
        (∀ g, g ∈ closureList H ↔ g ∈ closureList gens ∧ MapsRecords g X X) ∧
        {g | g ∈ closureList gens ∧ MapsRecords g X Y} =
          a • (closureList H : Set (GL (Fin d) ℤ)) := by
  have hXR : ∀ r ∈ X, r ∈ X ++ Y := fun r hr => List.mem_append_left Y hr
  have hYR : ∀ r ∈ Y, r ∈ X ++ Y := fun r hr => List.mem_append_right X hr
  have key := isoBy_encodeIn_iff O hQ hgens hρ hXR hYR
  have keyX := isoBy_encodeIn_iff O hQ hgens hρ hXR hXR
  simp only [jTransporterF]
  split_ifs with ht
  · have hiso := isoBy_of_isoBy_canonForm CL ((objEqTest_iff O _ _).1 ht)
    obtain ⟨h₁, hh₁, hm₁, hρ₁⟩ := (key _).1 hiso
    refine ⟨⟨fun h => by simp at h, fun h => absurd ⟨h₁, hh₁, hm₁⟩ h⟩, ?_⟩
    rintro a H hsome
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    obtain ⟨rfl, rfl⟩ := hsome
    obtain ⟨ha, hρa⟩ := toMatJ_spec O hρ ((hρ.mem_closure_perms_iff _).2 ⟨h₁, hh₁, hρ₁⟩)
    have ha₁ := hρ.injOn ha hh₁ (hρa.trans hρ₁.symm)
    obtain ⟨hHJ, hHX⟩ := closure_map_toMatJ O hρ fun σ =>
      (mem_closure_canon_iff CL _ σ).trans (keyX σ)
    refine ⟨ha, hHJ, hHX, setOf_mapsRecords_eq_smul ha ?_ hHX⟩
    rw [ha₁]
    exact hm₁
  · refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun a H h => by simp at h⟩
    rintro ⟨h, hh, hm⟩
    exact ht ((objEqTest_canonForm_iff CL O _ _).2 ⟨ρ h, (key _).2 ⟨h, hh, hm, rfl⟩⟩)

/-- **Corollary 1, inner step, empty case**: `jTransporterF` returns `none` exactly when no
`h ∈ J` maps the record set `X` onto `Y`. -/
theorem jTransporterF_eq_none_iff (CL : CanonLabelingOracle) (O : MembershipOracle)
    (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    (X Y : List (Record d)) :
    jTransporterF CL O Q gens perms X Y = none ↔ ¬∃ h ∈ closureList gens, MapsRecords h X Y :=
  (jTransporterF_spec CL O hQ hgens hρ X Y).1

/-- **Corollary 1, inner step, compact coset**: a returned pair `(a, H)` satisfies
`{h ∈ J : h X = Y} = a ⟨H⟩`. -/
theorem jTransporterF_eq_some (CL : CanonLabelingOracle) (O : MembershipOracle) (hQ : Q.PosDef)
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {X Y : List (Record d)} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (h : jTransporterF CL O Q gens perms X Y = some (a, H)) :
    {g | g ∈ closureList gens ∧ MapsRecords g X Y} = a • (closureList H : Set (GL (Fin d) ℤ)) :=
  ((jTransporterF_spec CL O hQ hgens hρ X Y).2 a H h).2.2.2

/-- The returned representative and generators lie in `J`. -/
theorem mem_of_jTransporterF_eq_some (CL : CanonLabelingOracle) (O : MembershipOracle)
    (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {X Y : List (Record d)} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (h : jTransporterF CL O Q gens perms X Y = some (a, H)) :
    a ∈ closureList gens ∧ ∀ x ∈ H, x ∈ closureList gens :=
  ⟨((jTransporterF_spec CL O hQ hgens hρ X Y).2 a H h).1,
    ((jTransporterF_spec CL O hQ hgens hρ X Y).2 a H h).2.1⟩

/-- The returned generators generate the stabilizer `J_X = {g ∈ J : g X = X}`. -/
theorem closure_of_jTransporterF_eq_some (CL : CanonLabelingOracle) (O : MembershipOracle)
    (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {X Y : List (Record d)} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (h : jTransporterF CL O Q gens perms X Y = some (a, H)) (g : GL (Fin d) ℤ) :
    g ∈ closureList H ↔ g ∈ closureList gens ∧ MapsRecords g X X :=
  ((jTransporterF_spec CL O hQ hgens hρ X Y).2 a H h).2.2.1 g

/-- The returned representative and generators are `Q`-isometries. -/
theorem isQIsometry_of_jTransporterF_eq_some (CL : CanonLabelingOracle) (O : MembershipOracle)
    (hQ : Q.PosDef) (hgens : ∀ g ∈ gens, IsQIsometry Q g) (hρ : IsFaithfulRep gens perms ρ)
    {X Y : List (Record d)} {a : GL (Fin d) ℤ} {H : List (GL (Fin d) ℤ)}
    (h : jTransporterF CL O Q gens perms X Y = some (a, H)) :
    IsQIsometry Q a ∧ ∀ x ∈ H, IsQIsometry Q x := by
  obtain ⟨ha, hH⟩ := mem_of_jTransporterF_eq_some CL O hQ hgens hρ h
  exact ⟨closure_le_aut hgens ha, fun x hx => closure_le_aut hgens (hH x hx)⟩

end SingleExponentialLIP.Algorithm
