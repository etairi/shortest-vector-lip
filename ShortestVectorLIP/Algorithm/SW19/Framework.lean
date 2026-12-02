import ShortestVectorLIP.Algorithm.SW19.Spec

/-!
# [SW19]: the framework of relative canonical labelings (M9, F3)

General facts about canonical labeling functions (`IsCL`, `Algorithm/SW19/Basic.lean`) that the
procedures of [SW19] (arXiv:1806.07466v2) share. Everything is relative to a coset of allowed
labelings `D` (`Δρ`), as [SW19] uses it.

## Main results

* **Reductions** (`IsCL.transfer`): a canonical labeling of objects `emb x` is one of objects
  `emb' y` whenever `y ↦ x` is translated isomorphism invariantly and the automorphism groups
  agree. All "object replacement" steps of [SW19] are instances.
* **Domains** (`isCL_of_forall_le`, `isCL_of_forall_eq`, `isCL_lt_of_forall_eq`): the measure-indexed
  domains of the step specifications (`Algorithm/SW19/Spec.lean`).
* **E2** (`isCL_self`, `isCL_hyper_nil`, `isCL_diag_empty`): where the automorphism group is the
  whole group `Δ`, the input coset `Δρ` is a canonical labeling; in particular CL_Hyper on `K = ∅`
  ([SW19, Lemma 12] has no base case for it) and CL_Match on `M = ∅` return `Δρ`.
* **Iterated instances and E3** (`iterCL`, `isCL_iterCL`): [SW19, Sec. 4] defines
  `CL(X₁, …, X_t; Δρ) = CL(X₂, …, X_t; CL(X₁, Δρ))` for `t ≥ 1`; with `CL(; Δρ) = Δρ` (`iterCL_nil`)
  it is a canonical labeling of the tuple `(X₁, …, X_t, Δρ)` for every `t ≥ 0`, provided validity
  depends only on the group of the allowed labelings and passes to subgroups.
* **The parameter lemma, E6** (`IsCL.addParams`, `IsCL.dropParams`): parameters stabilized by the
  automorphisms can be added to the object, and parameters preserved by every relabeling can be
  removed, without changing canonical labelings.
* **Relative object replacement, E5** ([SW19, Lemma 9] relative to `Δρ`):
  `IsCL.isoBy_iff_isoBy_coset` (for `σ ∈ Δ` and equal canonical forms, `X^σ = Y` iff
  `CL(X, Δρ)^σ = CL(Y, Δρ)`), its set version `IsCL.isoBy_set_iff_isoBy_set_coset`
  (`Aut(X) ∩ Δ = Aut(X^Set) ∩ Δ` when all canonical forms are equal), and the equivariance
  `IsCL.isoBy_set_coset_of_isoBy_set`. Equal canonical forms (`SameForm`) are decided by keys in
  `Algorithm/SW19/Branch.lean` (`IsCL.sameForm_iff_cform_eq`).
* **The parameters of CL_Set, E6** (`map_eq_of_isoBy_setPairs`, `map_eq_of_mem_aut_setPairs`,
  `mem_aut_setEmb_iff`): for `L ≠ ∅` with `Θᵢ ≤ Stab(A, C)` and Condition (D) on the images of `A`
  and `C`, relabelings of `L` determine those of `A` and `C`, so `Aut((L, A, C), Δρ) = Aut((L, Δρ))`
  (plan §6, E6: "`Aut(L) ∩ Δ ≤ Stab(A, C)`"; the group `Δ` is not needed).
* Validity passes to smaller groups (`diagValid_of_le`, `hyperValid_of_le`, `setValid_of_le`), the
  hypothesis of `isCL_iterCL`.

## Notes

[SW19, Lemma 9] is stated for canonical labelings over `Sym(V)` ("for all `σ ∈ Sym(V)`") and used
relative to a coset `Δρ` (proofs of Lemmas 12 and 15, Thm. 17); the relative version holds with
the same proof (plan §6, E5). Its backward direction needs only that two labelings of `CL(X, Δρ)`
differ by an automorphism of `X`.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

section General

variable {N : ℕ}

/-- (CL1)'s relation between coset atoms, in the direction of `IsCL.iso_invariant`. -/
theorem LCoset.isoBy_obj_iff' {C C' : LCoset N} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ C.obj C'.obj ↔ ∀ ℓ, ℓ ∈ C.carrier ↔ ℓ * φ⁻¹ ∈ C'.carrier := by
  rw [LCoset.isoBy_obj_iff]
  constructor
  · intro h ℓ
    rw [h, inv_mul_cancel_right]
  · intro h ℓ
    rw [h, mul_inv_cancel_right]

/-- Relabeling a tuple with a head: componentwise. -/
theorem isoBy_tuple_cons_iff {φ : Perm (Fin N)} {a b : HFObj N} {l l' : List (HFObj N)} :
    HFObj.IsoBy φ (.tuple (a :: l)) (.tuple (b :: l')) ↔
      HFObj.IsoBy φ a b ∧ HFObj.IsoBy φ (.tuple l) (.tuple l') := by
  rw [CanonTransporter.isoBy_tuple_iff, CanonTransporter.isoBy_tuple_iff, List.forall₂_cons]

theorem not_isoBy_tuple_nil_cons {φ : Perm (Fin N)} {b : HFObj N} {l' : List (HFObj N)} :
    ¬HFObj.IsoBy φ (.tuple []) (.tuple (b :: l')) := by
  rw [CanonTransporter.isoBy_tuple_iff]
  exact fun h => by cases h

theorem not_isoBy_tuple_cons_nil {φ : Perm (Fin N)} {a : HFObj N} {l : List (HFObj N)} :
    ¬HFObj.IsoBy φ (.tuple (a :: l)) (.tuple []) := by
  rw [CanonTransporter.isoBy_tuple_iff]
  exact fun h => by cases h

/-- Every relabeling fixes the empty tuple. -/
theorem isoBy_tuple_nil (φ : Perm (Fin N)) : HFObj.IsoBy φ (.tuple []) (.tuple []) :=
  CanonTransporter.isoBy_tuple_iff.2 List.Forall₂.nil

/-- Every relabeling fixes the empty set. -/
theorem isoBy_set_nil (φ : Perm (Fin N)) : HFObj.IsoBy φ (.set []) (.set []) :=
  CanonTransporter.isoBy_set_iff.2
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

/-- Relabeling sets given as images of lists. -/
theorem isoBy_set_map_iff {α β : Type*} {e : α → HFObj N} {e' : β → HFObj N} {l : List α}
    {l' : List β} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ (.set (l.map e)) (.set (l'.map e')) ↔
      (∀ x ∈ l, ∃ y ∈ l', HFObj.IsoBy φ (e x) (e' y)) ∧
        ∀ y ∈ l', ∃ x ∈ l, HFObj.IsoBy φ (e x) (e' y) := by
  rw [CanonTransporter.isoBy_set_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    exists_exists_and_eq_and]

/-- Relabeling a list of objects with a tuple of parameters. -/
theorem isoBy_tuple_of_forall₂ {φ : Perm (Fin N)} {l l' : List (HFObj N)}
    (h : List.Forall₂ (HFObj.IsoBy φ) l l') : HFObj.IsoBy φ (.tuple l) (.tuple l') :=
  CanonTransporter.isoBy_tuple_iff.2 h

/-- Changing the permutation of a relabeling by an equal one. -/
theorem isoBy_of_eq {φ ψ : Perm (Fin N)} {X Y : HFObj N} (h : HFObj.IsoBy φ X Y) (e : φ = ψ) :
    HFObj.IsoBy ψ X Y :=
  e ▸ h

end General

/-! ### Reductions -/

section Transfer

variable {N : ℕ} {I J : Type*} {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
  {f : I → LCoset N → LCoset N}

/-- **Reduction of canonical labelings.** Let `f` canonize the objects `emb x`. Translate each
instance `(y, D)` of another problem into an instance `g y D` with the same allowed labelings,
isomorphism invariantly (`hiso`), such that every automorphism of the translated object is one of
the original object (`hback`; the converse inclusion follows from `hiso`). Then `y, D ↦ f (g y D) D`
canonizes the objects `emb' y`. -/
theorem IsCL.transfer (hf : IsCL emb Valid f) {emb' : J → HFObj N}
    {Valid' : J → LCoset N → Prop} (g : J → LCoset N → I)
    (hv : ∀ y D, Valid' y D → Valid (g y D) D)
    (hiso : ∀ (φ : Perm (Fin N)) (y y' : J) (D D' : LCoset N), Valid' y D → Valid' y' D' →
      HFObj.IsoBy φ (HFObj.pair (emb' y) D.1 D.2) (HFObj.pair (emb' y') D'.1 D'.2) →
      HFObj.IsoBy φ (HFObj.pair (emb (g y D)) D.1 D.2) (HFObj.pair (emb (g y' D')) D'.1 D'.2))
    (hback : ∀ y D, Valid' y D → ∀ σ ∈ HFObj.aut (HFObj.pair (emb (g y D)) D.1 D.2),
      σ ∈ HFObj.aut (HFObj.pair (emb' y) D.1 D.2)) :
    IsCL emb' Valid' fun y D => f (g y D) D := by
  refine ⟨fun φ y y' D D' hy hy' h => hf.iso_invariant φ _ _ D D' (hv y D hy) (hv y' D' hy')
    (hiso φ y y' D D' hy hy' h), fun y D hy => ?_⟩
  obtain ⟨π, hπ, h⟩ := hf.aut_coset (g y D) D (hv y D hy)
  refine ⟨π, hπ, fun ℓ => ?_⟩
  rw [h ℓ]
  exact ⟨hback y D hy _, fun hσ => hiso _ y y D D hy hy hσ⟩

end Transfer

/-! ### Measure-indexed domains -/

section Domains

variable {N : ℕ} {I : Type*} {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
  {f : I → LCoset N → LCoset N} {μ : I → LCoset N → ℕ}

/-- A canonical labeling on every bounded domain is one on the whole domain. -/
theorem isCL_of_forall_le (h : ∀ m, IsCL emb (fun x D => Valid x D ∧ μ x D ≤ m) f) :
    IsCL emb Valid f :=
  ⟨fun φ x y D D' hx hy hxy => (h (max (μ x D) (μ y D'))).iso_invariant φ x y D D'
      ⟨hx, le_max_left _ _⟩ ⟨hy, le_max_right _ _⟩ hxy,
    fun x D hx => (h (μ x D)).aut_coset x D ⟨hx, le_rfl⟩⟩

/-- For an isomorphism invariant measure, canonical labelings on the level sets glue. -/
theorem isCL_of_forall_eq (hμ : MeasureInv emb Valid μ)
    (h : ∀ m, IsCL emb (fun x D => Valid x D ∧ μ x D = m) f) : IsCL emb Valid f :=
  ⟨fun φ x y D D' hx hy hxy => (h (μ x D)).iso_invariant φ x y D D' ⟨hx, rfl⟩
      ⟨hy, (hμ φ x y D D' hx hy hxy).symm⟩ hxy,
    fun x D hx => (h (μ x D)).aut_coset x D ⟨hx, rfl⟩⟩

/-- For an isomorphism invariant measure, the level sets below `m` glue. -/
theorem isCL_lt_of_forall_eq (hμ : MeasureInv emb Valid μ) {m : ℕ}
    (h : ∀ m' < m, IsCL emb (fun x D => Valid x D ∧ μ x D = m') f) :
    IsCL emb (fun x D => Valid x D ∧ μ x D < m) f :=
  ⟨fun φ x y D D' hx hy hxy => (h (μ x D) hx.2).iso_invariant φ x y D D' ⟨hx.1, rfl⟩
      ⟨hy.1, (hμ φ x y D D' hx.1 hy.1 hxy).symm⟩ hxy,
    fun x D hx => (h (μ x D) hx.2).aut_coset x D ⟨hx.1, rfl⟩⟩

end Domains

/-! ### The allowed labelings as their own canonical labeling (E2) -/

section Self

variable {N : ℕ} {I : Type*} {emb : I → HFObj N}

/-- **The input coset is canonical where the object adds no constraint**: if
`Aut((emb x, Δρ)) = Δ` on a domain, then `Δρ` itself is a canonical labeling there. -/
theorem isCL_self {Dom : I → LCoset N → Prop}
    (h : ∀ x D, Dom x D → ∀ σ, σ ∈ HFObj.aut (HFObj.pair (emb x) D.1 D.2) ↔ σ ∈ D.group) :
    IsCL emb Dom fun _ D => D := by
  refine ⟨fun φ x y D D' _ _ hxy => LCoset.isoBy_obj_iff'.1 (isoBy_pair_iff.1 hxy).2,
    fun x D hx => ⟨D.1, LCoset.rep_mem D, fun ℓ => ?_⟩⟩
  rw [h x D hx]
  rfl

/-- The hypergraph `(∅, A)` adds no constraint when `Δ ≤ Stab(A)`. -/
theorem mem_aut_hyperEmb_nil {A : Finset (Fin N)} {D : LCoset N} (hA : Stabilizes D.group A)
    (σ : Perm (Fin N)) :
    σ ∈ HFObj.aut (HFObj.pair (hyperEmb ⟨[], A⟩) D.1 D.2) ↔ σ ∈ D.group := by
  rw [mem_aut_pair_iff]
  refine ⟨fun h => h.2, fun hσ => ⟨?_, hσ⟩⟩
  rw [hyperEmb, List.map_nil, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff]
  exact ⟨isoBy_set_nil σ, isoBy_vsetObj_iff.2 (hA.map_eq hσ), isoBy_tuple_nil σ⟩

/-- **E2**: CL_Hyper on `K = ∅` returns the input coset (Lemma 12 handles only `|K| ∈ {1, 2}` in
its base case; `K = ∅` arises from the intransitive case with `s = t = 0`). -/
theorem isCL_hyper_nil :
    IsCL hyperEmb (fun (x : HyperInst N) D => hyperValid x D ∧ x.K = []) fun _ D => D := by
  refine isCL_self fun x D hx σ => ?_
  obtain ⟨K, A⟩ := x
  obtain ⟨⟨hA, -⟩, hK⟩ := hx
  dsimp only at hK hA
  subst hK
  exact mem_aut_hyperEmb_nil hA σ

/-- CL_Match on the empty matching returns the input coset (Lemma 5, "If `|M| = 0`"). -/
theorem isCL_diag_empty {n : ℕ} :
    IsCL diagEmb (fun (A : Finset (Fin n)) D => diagValid A D ∧ A = ∅) fun _ D => D := by
  refine isCL_self fun A D hA σ => ?_
  obtain ⟨-, rfl⟩ := hA
  rw [mem_aut_pair_iff]
  refine ⟨fun h => h.2, fun hσ => ⟨?_, hσ⟩⟩
  have h₀ : vertexList (∅ : Finset (Fin n)) = [] := by simp [vertexList]
  rw [diagEmb, h₀, List.map_nil]
  exact isoBy_set_nil σ

end Self

/-! ### Iterated instances (E3) -/

section Iterated

variable {N : ℕ} {I : Type*} {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
  {f : I → LCoset N → LCoset N}

/-- **Iterated instances** ([SW19, Sec. 4]): `CL(X₁, …, X_t; Δρ) = CL(X₂, …, X_t; CL(X₁, Δρ))`,
and `CL(; Δρ) = Δρ` (E3). -/
def iterCL (f : I → LCoset N → LCoset N) (xs : List I) (D : LCoset N) : LCoset N :=
  xs.foldl (fun acc x => f x acc) D

@[simp]
theorem iterCL_nil (D : LCoset N) : iterCL f [] D = D :=
  rfl

@[simp]
theorem iterCL_cons (x : I) (xs : List I) (D : LCoset N) :
    iterCL f (x :: xs) D = iterCL f xs (f x D) :=
  rfl

theorem iterCL_append (xs ys : List I) (D : LCoset N) :
    iterCL f (xs ++ ys) D = iterCL f ys (iterCL f xs D) := by
  simp [iterCL, List.foldl_append]

/-- The automorphisms of `((X, l), Δρ)` are those of `(l, CL(X, Δρ))`. -/
theorem mem_aut_pair_tuple_cons {X : HFObj N} {l : List (HFObj N)} {D Λ : LCoset N}
    (hΛ : ∀ σ, σ ∈ Λ.group ↔ σ ∈ HFObj.aut (HFObj.pair X D.1 D.2)) (σ : Perm (Fin N)) :
    σ ∈ HFObj.aut (HFObj.pair (.tuple l) Λ.1 Λ.2) ↔
      σ ∈ HFObj.aut (HFObj.pair (.tuple (X :: l)) D.1 D.2) := by
  rw [mem_aut_pair_iff, mem_aut_pair_iff, hΛ, mem_aut_pair_iff, isoBy_tuple_cons_iff]
  tauto

/-- Validity of CL_Match passes to smaller groups of allowed labelings. -/
theorem diagValid_of_le {n : ℕ} {A : Finset (Fin n)} {D D' : LCoset (n + n)}
    (h : diagValid A D) (hle : D'.group ≤ D.group) : diagValid A D' :=
  ⟨h.1.mono hle, h.2.mono hle⟩

/-- Validity of CL_Hyper passes to smaller groups of allowed labelings. -/
theorem hyperValid_of_le {x : HyperInst N} {D D' : LCoset N} (h : hyperValid x D)
    (hle : D'.group ≤ D.group) : hyperValid x D' :=
  ⟨h.1.mono hle, h.2⟩

/-- Validity of CL_Set does not involve the allowed labelings. -/
theorem setValid_of_le {x : SetInst N} {D D' : LCoset N} (h : setValid x D)
    (_ : D'.group ≤ D.group) : setValid x D' :=
  h

/-- **Iterated instances canonize tuples** ([SW19, Sec. 4], with E3): if `f` canonizes the pairs
`(emb x, Δρ)`, and validity depends only on the group of the allowed labelings and passes to
subgroups, then `iterCL f` canonizes the tuples `(emb x₁, …, emb x_t, Δρ)` for every `t ≥ 0`. -/
theorem isCL_iterCL (hf : IsCL emb Valid f)
    (hV : ∀ x D D', Valid x D → D'.group ≤ D.group → Valid x D') :
    IsCL (fun xs : List I => HFObj.tuple (xs.map emb)) (fun xs D => ∀ x ∈ xs, Valid x D)
      (iterCL f) := by
  constructor
  · intro φ xs ys D D' hx hy hxy
    obtain ⟨hxy', hD⟩ := isoBy_pair_iff.1 hxy
    clear hxy
    rw [LCoset.isoBy_obj_iff'] at hD
    induction xs generalizing ys D D' with
    | nil =>
      cases ys with
      | nil => exact hD
      | cons y ys => exact absurd hxy' not_isoBy_tuple_nil_cons
    | cons x xs ih =>
      cases ys with
      | nil => exact absurd hxy' not_isoBy_tuple_cons_nil
      | cons y ys =>
        rw [List.map_cons, List.map_cons, isoBy_tuple_cons_iff] at hxy'
        have hxD : Valid x D := hx x List.mem_cons_self
        have hyD' : Valid y D' := hy y List.mem_cons_self
        have h₁ := hf.iso_invariant φ x y D D' hxD hyD'
          (isoBy_pair_iff.2 ⟨hxy'.1, LCoset.isoBy_obj_iff'.2 hD⟩)
        exact ih ys (f x D) (f y D')
          (fun z hz => hV z D _ (hx z (List.mem_cons_of_mem _ hz)) (hf.group_le hxD))
          (fun z hz => hV z D' _ (hy z (List.mem_cons_of_mem _ hz)) (hf.group_le hyD'))
          hxy'.2 h₁
  · intro xs D hx
    induction xs generalizing D with
    | nil =>
      refine ⟨D.1, LCoset.rep_mem D, fun ℓ => ?_⟩
      rw [iterCL_nil, List.map_nil, mem_aut_pair_iff]
      exact ⟨fun h => ⟨isoBy_tuple_nil _, h⟩, fun h => h.2⟩
    | cons x xs ih =>
      have hxD : Valid x D := hx x List.mem_cons_self
      obtain ⟨π, hπ, h⟩ := ih (f x D)
        (fun z hz => hV z D _ (hx z (List.mem_cons_of_mem _ hz)) (hf.group_le hxD))
      refine ⟨π, hπ, fun ℓ => ?_⟩
      rw [iterCL_cons, h ℓ, List.map_cons]
      exact mem_aut_pair_tuple_cons (fun σ => by rw [hf.group_eq hxD]) _

end Iterated

/-! ### Parameters (E6) -/

section Params

variable {N : ℕ} {I : Type*} {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
  {f : I → LCoset N → LCoset N}

/-- **Adding parameters**: if every automorphism of `(emb x, Δρ)` fixes the parameters `P x`, a
canonical labeling of the objects `emb x` is one of the objects `(emb x, P x)`. (For CL_Hyper and
CL_Set: `Δ ≤ Stab(A)`, resp. `Aut(L) ∩ Δ ≤ Stab(A, C)` for `L ≠ ∅` under (D), plan §6, E6.) -/
theorem IsCL.addParams (hf : IsCL emb Valid f) (P : I → List (HFObj N))
    (hP : ∀ x D, Valid x D → ∀ σ ∈ HFObj.aut (HFObj.pair (emb x) D.1 D.2), ∀ p ∈ P x,
      HFObj.IsoBy σ p p) :
    IsCL (fun x => HFObj.tuple (emb x :: P x)) Valid f := by
  refine hf.transfer (fun x _ => x) (fun _ _ h => h) (fun φ x y D D' _ _ h => ?_)
    (fun x D hx σ hσ => ?_)
  · obtain ⟨h₁, h₂⟩ := isoBy_pair_iff.1 h
    exact isoBy_pair_iff.2 ⟨(isoBy_tuple_cons_iff.1 h₁).1, h₂⟩
  · rw [mem_aut_pair_iff, isoBy_tuple_cons_iff]
    exact ⟨⟨(mem_aut_pair_iff.1 hσ).1, isoBy_tuple_of_forall₂ (List.forall₂_same.2
      (hP x D hx σ hσ))⟩, (mem_aut_pair_iff.1 hσ).2⟩

/-- **Removing parameters** that every relabeling of the objects preserves (for instance the
initial parameters `A = V`, `C = ∅` of CL_Set). -/
theorem IsCL.dropParams {P : I → List (HFObj N)}
    (hf : IsCL (fun x => HFObj.tuple (emb x :: P x)) Valid f)
    (hP : ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Valid x D → Valid y D' →
      HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) →
      List.Forall₂ (HFObj.IsoBy φ) (P x) (P y)) :
    IsCL emb Valid f := by
  refine hf.transfer (fun x _ => x) (fun _ _ h => h) (fun φ x y D D' hx hy h => ?_)
    (fun x D _ σ hσ => ?_)
  · obtain ⟨h₁, h₂⟩ := isoBy_pair_iff.1 h
    exact isoBy_pair_iff.2 ⟨isoBy_tuple_cons_iff.2 ⟨h₁, isoBy_tuple_of_forall₂
      (hP φ x y D D' hx hy h)⟩, h₂⟩
  · rw [mem_aut_pair_iff, isoBy_tuple_cons_iff] at hσ
    exact mem_aut_pair_iff.2 ⟨hσ.1.1, hσ.2⟩

end Params

/-! ### Relative object replacement (E5) -/

section Replacement

variable {N : ℕ} {I : Type*} {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
  {f : I → LCoset N → LCoset N}

/-- Equal canonical forms: `X^π = Y^{π'}` for some `π ∈ Λ` and `π' ∈ Λ'`. -/
def SameForm (X : HFObj N) (Λ : LCoset N) (Y : HFObj N) (Λ' : LCoset N) : Prop :=
  ∃ π ∈ Λ.carrier, ∃ π' ∈ Λ'.carrier, HFObj.IsoBy (π'⁻¹ * π) X Y

/-- (CL1) as a relation of coset atoms: if `X^φ = Y` and `(Δρ)^φ = Δ'ρ'`, then
`CL(X, Δρ)^φ = CL(Y, Δ'ρ')`. -/
theorem IsCL.isoBy_coset_of_isoBy (hf : IsCL emb Valid f) {x y : I} {D D' : LCoset N}
    (hx : Valid x D) (hy : Valid y D') {φ : Perm (Fin N)} (h : HFObj.IsoBy φ (emb x) (emb y))
    (hD : HFObj.IsoBy φ D.obj D'.obj) : HFObj.IsoBy φ (f x D).obj (f y D').obj :=
  LCoset.isoBy_obj_iff'.2 (hf.iso_invariant φ x y D D' hx hy (isoBy_pair_iff.2 ⟨h, hD⟩))

/-- **Object replacement, backward direction**: if the canonical forms agree and
`CL(X, Δρ)^σ = CL(Y, Δ'ρ')`, then `X^σ = Y` (pick one labeling in both cosets). -/
theorem IsCL.isoBy_of_isoBy_coset (hf : IsCL emb Valid f) {x y : I} {D D' : LCoset N}
    (hx : Valid x D) (hs : SameForm (emb x) (f x D) (emb y) (f y D')) {σ : Perm (Fin N)}
    (h : HFObj.IsoBy σ (f x D).obj (f y D').obj) : HFObj.IsoBy σ (emb x) (emb y) := by
  obtain ⟨π, hπ, π', hπ', hxy⟩ := hs
  have h₁ : π' * σ ∈ (f x D).carrier := (LCoset.isoBy_obj_iff.1 h π').1 hπ'
  have h₂ : HFObj.IsoBy (π⁻¹ * (π' * σ)) (emb x) (emb x) :=
    aut_pair_le_aut _ _ (hf.inv_mul_mem_aut hx hπ h₁)
  exact isoBy_of_eq (h₂.trans hxy) (by group)

/-- **Relative object replacement** ([SW19, Lemma 9] relative to `Δρ`, plan §6, E5): for `σ ∈ Δ`
and objects with equal canonical forms, `X^σ = Y` iff `CL(X, Δρ)^σ = CL(Y, Δρ)`. -/
theorem IsCL.isoBy_iff_isoBy_coset (hf : IsCL emb Valid f) {x y : I} {D : LCoset N}
    (hx : Valid x D) (hy : Valid y D) (hs : SameForm (emb x) (f x D) (emb y) (f y D))
    {σ : Perm (Fin N)} (hσ : σ ∈ D.group) :
    HFObj.IsoBy σ (emb x) (emb y) ↔ HFObj.IsoBy σ (f x D).obj (f y D).obj :=
  ⟨fun h => hf.isoBy_coset_of_isoBy hx hy h (LCoset.isoBy_obj_self_iff.2 hσ),
    hf.isoBy_of_isoBy_coset hx hs⟩

/-- **Lemma 9 relative to `Δρ`**: for a set of objects whose canonical forms all agree, the
automorphisms in `Δ` of the set and of the set of their canonical labelings coincide. -/
theorem IsCL.isoBy_set_iff_isoBy_set_coset (hf : IsCL emb Valid f) {xs : List I}
    {D : LCoset N} (hv : ∀ x ∈ xs, Valid x D)
    (hs : ∀ x ∈ xs, ∀ y ∈ xs, SameForm (emb x) (f x D) (emb y) (f y D)) {σ : Perm (Fin N)}
    (hσ : σ ∈ D.group) :
    HFObj.IsoBy σ (.set (xs.map emb)) (.set (xs.map emb)) ↔
      HFObj.IsoBy σ (.set (xs.map fun x => (f x D).obj)) (.set (xs.map fun x => (f x D).obj)) := by
  rw [isoBy_set_map_iff, isoBy_set_map_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, h⟩ := h₁ x hx
      exact ⟨y, hy, (hf.isoBy_iff_isoBy_coset (hv x hx) (hv y hy) (hs x hx y hy) hσ).1 h⟩
    · obtain ⟨x, hx, h⟩ := h₂ y hy
      exact ⟨x, hx, (hf.isoBy_iff_isoBy_coset (hv x hx) (hv y hy) (hs x hx y hy) hσ).1 h⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, h⟩ := h₁ x hx
      exact ⟨y, hy, (hf.isoBy_iff_isoBy_coset (hv x hx) (hv y hy) (hs x hx y hy) hσ).2 h⟩
    · obtain ⟨x, hx, h⟩ := h₂ y hy
      exact ⟨x, hx, (hf.isoBy_iff_isoBy_coset (hv x hx) (hv y hy) (hs x hx y hy) hσ).2 h⟩

/-- **Equivariance of object replacement**: relabeling `(X, Δρ)` to `(Y, Δ'ρ')` relabels the set
of canonical labelings of the entries. -/
theorem IsCL.isoBy_set_coset_of_isoBy_set (hf : IsCL emb Valid f) {xs ys : List I}
    {D D' : LCoset N} (hv : ∀ x ∈ xs, Valid x D) (hv' : ∀ y ∈ ys, Valid y D')
    {φ : Perm (Fin N)} (hD : HFObj.IsoBy φ D.obj D'.obj)
    (h : HFObj.IsoBy φ (.set (xs.map emb)) (.set (ys.map emb))) :
    HFObj.IsoBy φ (.set (xs.map fun x => (f x D).obj)) (.set (ys.map fun y => (f y D').obj)) := by
  rw [isoBy_set_map_iff] at h ⊢
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, h⟩ := h₁ x hx
    exact ⟨y, hy, hf.isoBy_coset_of_isoBy (hv x hx) (hv' y hy) h hD⟩
  · obtain ⟨x, hx, h⟩ := h₂ y hy
    exact ⟨x, hx, hf.isoBy_coset_of_isoBy (hv x hx) (hv' y hy) h hD⟩

end Replacement

/-! ### The parameters of CL_Set (E6) -/

section SetParams

variable {N : ℕ}

/-- Relabeling a pair of labeling cosets: componentwise. -/
theorem isoBy_setPair_iff {φ : Perm (Fin N)} {p p' : LCoset N × LCoset N} :
    HFObj.IsoBy φ (setPair p) (setPair p') ↔
      HFObj.IsoBy φ p.1.obj p'.1.obj ∧ HFObj.IsoBy φ p.2.obj p'.2.obj := by
  rw [setPair, setPair, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isoBy_tuple_nil φ⟩⟩

/-- **The canonical images of a parameter determine it** (plan §6, E6): let every group `Θᵢ` of the
pairs of a nonempty `L` stabilize `B`, and let all images `τᵢ(B)` and `τ'ⱼ(B')` (Condition (D) for
the parameters `A` and `C`) coincide. If relabeling by `φ` carries the pairs of `L` to those of
`L'`, it carries `B` to `B'`. -/
theorem map_eq_of_isoBy_setPairs {L L' : List (LCoset N × LCoset N)} {B B' : Finset (Fin N)}
    {φ : Perm (Fin N)} (hL : L ≠ []) (hstab : ∀ p ∈ L, Stabilizes p.2.group B)
    (himg : ∀ p ∈ L, ∀ p' ∈ L', B.map p.2.1.toEmbedding = B'.map p'.2.1.toEmbedding)
    (h : HFObj.IsoBy φ (.set (L.map setPair)) (.set (L'.map setPair))) :
    B.map φ.toEmbedding = B' := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil L hL
  obtain ⟨p', hp', hpp'⟩ := (isoBy_set_map_iff.1 h).1 p hp
  have h₂ := (isoBy_setPair_iff.1 hpp').2
  have hθ : p.2.1⁻¹ * (p'.2.1 * φ) ∈ p.2.group :=
    (LCoset.isoBy_obj_iff.1 h₂ p'.2.1).1 (LCoset.rep_mem p'.2)
  have e : p'.2.1 * φ = p.2.1 * (p.2.1⁻¹ * (p'.2.1 * φ)) := by group
  have hmap : (B.map φ.toEmbedding).map p'.2.1.toEmbedding = B'.map p'.2.1.toEmbedding := by
    rw [← map_perm_mul, e, map_perm_mul, (hstab p hp).map_eq hθ, himg p hp p' hp']
  exact Finset.map_inj.1 hmap

/-- **Under (D) the automorphisms of `L` stabilize the parameters** (plan §6, E6:
"`Aut(L) ∩ Δ ≤ Stab(A, C)` for `L ≠ ∅` with (D)"; the group `Δ` is not needed). -/
theorem map_eq_of_mem_aut_setPairs {L : List (LCoset N × LCoset N)} {B : Finset (Fin N)}
    (hL : L ≠ []) (hstab : ∀ p ∈ L, Stabilizes p.2.group B)
    (himg : ∀ p ∈ L, ∀ q ∈ L, B.map p.2.1.toEmbedding = B.map q.2.1.toEmbedding)
    {σ : Perm (Fin N)} (hσ : σ ∈ HFObj.aut (.set (L.map setPair))) : B.map σ.toEmbedding = B :=
  map_eq_of_isoBy_setPairs hL hstab himg hσ

/-- **E6 for CL_Set**: for `L ≠ ∅` satisfying `Θᵢ ≤ Stab(A, C)` and Condition (D) on the images of
`A` and `C`, the parameters do not change the automorphism group:
`Aut((L, A, C), Δρ) = Aut((L, Δρ))`. -/
theorem mem_aut_setEmb_iff {x : SetInst N} {D : LCoset N} (hL : x.L ≠ [])
    (hstab : ∀ p ∈ x.L, Stabilizes p.2.group x.A ∧ Stabilizes p.2.group x.C)
    (hA : ∀ p ∈ x.L, ∀ q ∈ x.L, x.A.map p.2.1.toEmbedding = x.A.map q.2.1.toEmbedding)
    (hC : ∀ p ∈ x.L, ∀ q ∈ x.L, x.C.map p.2.1.toEmbedding = x.C.map q.2.1.toEmbedding)
    (σ : Perm (Fin N)) :
    σ ∈ HFObj.aut (HFObj.pair (setEmb x) D.1 D.2) ↔
      σ ∈ HFObj.aut (HFObj.pair (.set (x.L.map setPair)) D.1 D.2) := by
  rw [mem_aut_pair_iff, mem_aut_pair_iff, setEmb, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff,
    isoBy_tuple_cons_iff]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, isoBy_vsetObj_iff.2 (map_eq_of_mem_aut_setPairs hL (fun p hp => (hstab p hp).1)
      hA h.1), isoBy_vsetObj_iff.2 (map_eq_of_mem_aut_setPairs hL (fun p hp => (hstab p hp).2)
      hC h.1), isoBy_tuple_nil σ⟩, h.2⟩

end SetParams

end ShortestVectorLIP.Algorithm.SW19
