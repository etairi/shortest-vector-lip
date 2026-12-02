import ShortestVectorLIP.Algorithm.SW19.Framework

/-!
# [SW19]: the branch lemma of the transitive cases (M9, F3)

The transitive cases of [SW19, Lemmas 5, 12 and 15] (arXiv:1806.07466v2, pp. 9, 16, 20–21) share
one step: the allowed labelings `Δρ` (or the cosets `Θⱼτⱼ`) are split into canonically defined
branches, each branch is canonized recursively, the answers `Δᵢρᵢ` whose canonical form
`(X, Δρ)^{ρᵢ}` is minimal are kept, and the smallest coset containing them,
`⟨Δ₁ρ₁, …, Δ_rρ_r⟩` ([SW19, Prelim. 4]), is returned. This file proves once that the result is a
canonical labeling, parametric in the toolkit specifications `MergeSpec`, `BranchesSpec` (stage F1)
and `SerSpec` (stage F2).

## Main definitions

* `minSel key l`: the elements of `l` of minimal key (lexicographic order on `List ℕ`).
* `cform ser P Λ = ser (P^{Λ.1})`: the key of the canonical form of the object `P` under an
  answer `Λ` (`P = (X, Δρ)` with the full allowed coset, as in [SW19]).

## Main results

* `minSel_ne_nil`, `mem_minSel`, `key_eq_of_mem_minSel`, `minSel_corr` (corresponding lists with
  equal keys have corresponding minimal elements).
* `merge_isoBy`: `merge` is isomorphism invariant (`φ⁻¹⟨𝒮⟩ = ⟨φ⁻¹𝒮⟩`, [SW19, Prelim. 4]; it
  follows from minimality, so [GS15, Lemma 9.1] is not needed).
* `cform_eq_iff`, `cform_eq_of_isoBy`: canonical forms are equal iff the objects are related by the
  corresponding labelings; they do not depend on the labeling chosen within an answer.
  `sameForm_iff_cform_eq`, `IsCL.sameForm_iff_cform_eq`: the equal canonical forms of the object
  replacement lemma (E5, `SameForm`) are equal keys; `IsCL.cform_eq_of_isoBy`,
  `IsCL.cform_pair_eq_of_isoBy`: the keys `cform ser X (CL(X, Δρ))` and
  `cform ser (X, Δρ) (CL(X, Δρ))` are isomorphism invariant (the keys of the ordered partitions).
* **The branch lemma**, answer level (`branch_isoBy`, `branch_aut`): for answer lists that
  correspond under `φ` (and whose labelings differ by automorphisms of `P`), the merged minimal
  answers correspond under `φ` ((CL1)); if they correspond under every automorphism of `P`, the
  merged minimal answers form `π · Aut(P)` ((CL2)). Lemma 15's transitive case applies this level
  directly (its recursive calls change the instance, `L ↦ Lᵢ`).
* `branches_isoBy_left`, `branches_corr`, `carrier_subset_of_mem_branches`,
  `length_branches_le` (`≤ 2^{|A|}` branches when `B ⊆ ρ(A)` and `Δ ≤ Stab(A)`, the index bound of
  the transitive cases, plan §2.4 and E8).
* **The branch lemma, packaged** (`isCL_branch`): for Lemmas 5 and 12, where the instance is kept and
  only the allowed labelings are split along a canonical set of labels `B x D` (`A₁^Can`):
  `x, D ↦ merge (minSel (cform ser (x, D)) [g x c | c ∈ branches D (B x D)])` is a canonical
  labeling whenever `g` is one on the branch instances.

## Notes on [SW19]

The (CL2) argument of Lemma 5 is reproduced: `Aut((X, Δρ))π ⊆ Λ` follows from (CL1) of the step at
the automorphisms, and `Λ ⊆ Aut((X, Δρ))π` from the groups of the answers (contained in
`Aut((X, Δρ))`, since each branch lies in `Δρ`) and from `ρᵢρ₁⁻¹ ∈ Aut((X, Δρ))` for minimal answers
(equal canonical forms). Nothing beyond the statements of Prelim. 4 and the order's linearity is
used (plan §6, E9).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

/-! ### Minimal selection -/

section MinSel

variable {α β : Type*}

/-- The elements of `l` whose key is minimal. -/
def minSel (key : α → List ℕ) (l : List α) : List α :=
  l.filter fun a => l.all fun b => decide (key a ≤ key b)

theorem mem_minSel {key : α → List ℕ} {l : List α} {a : α} :
    a ∈ minSel key l ↔ a ∈ l ∧ ∀ b ∈ l, key a ≤ key b := by
  simp [minSel, List.all_eq_true]

/-- A nonempty list has an element of minimal key. -/
theorem exists_min_key (key : α → List ℕ) :
    ∀ l : List α, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, key a ≤ key b
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun b hb => by rw [List.mem_singleton.1 hb]⟩
  | x :: y :: l, _ => by
    obtain ⟨a, ha, hmin⟩ := exists_min_key key (y :: l) (List.cons_ne_nil y l)
    rcases le_total (key x) (key a) with hxa | hax
    · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_rfl
      · exact hxa.trans (hmin b hb)
    · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hax
      · exact hmin b hb

theorem minSel_ne_nil {key : α → List ℕ} {l : List α} (hl : l ≠ []) : minSel key l ≠ [] := by
  obtain ⟨a, ha, hmin⟩ := exists_min_key key l hl
  exact List.ne_nil_of_mem (mem_minSel.2 ⟨ha, hmin⟩)

theorem mem_of_mem_minSel {key : α → List ℕ} {l : List α} {a : α} (ha : a ∈ minSel key l) :
    a ∈ l :=
  (mem_minSel.1 ha).1

/-- Minimal elements have equal keys. -/
theorem key_eq_of_mem_minSel {key : α → List ℕ} {l : List α} {a b : α} (ha : a ∈ minSel key l)
    (hb : b ∈ minSel key l) : key a = key b :=
  le_antisymm ((mem_minSel.1 ha).2 b (mem_minSel.1 hb).1)
    ((mem_minSel.1 hb).2 a (mem_minSel.1 ha).1)

/-- **Selections correspond**: if the entries of `l` and `l'` correspond (by a relation `R` that
preserves keys), so do their entries of minimal key. -/
theorem minSel_corr {key : α → List ℕ} {key' : β → List ℕ} {l : List α} {l' : List β}
    {R : α → β → Prop} (h₁ : ∀ a ∈ l, ∃ b ∈ l', R a b) (h₂ : ∀ b ∈ l', ∃ a ∈ l, R a b)
    (hkey : ∀ a ∈ l, ∀ b ∈ l', R a b → key a = key' b) :
    (∀ a ∈ minSel key l, ∃ b ∈ minSel key' l', R a b) ∧
      ∀ b ∈ minSel key' l', ∃ a ∈ minSel key l, R a b := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨hal, hamin⟩ := mem_minSel.1 ha
    obtain ⟨b, hbl, hab⟩ := h₁ a hal
    refine ⟨b, mem_minSel.2 ⟨hbl, fun b' hb' => ?_⟩, hab⟩
    obtain ⟨a', ha', hab'⟩ := h₂ b' hb'
    rw [← hkey a hal b hbl hab, ← hkey a' ha' b' hb' hab']
    exact hamin a' ha'
  · obtain ⟨hbl, hbmin⟩ := mem_minSel.1 hb
    obtain ⟨a, hal, hab⟩ := h₂ b hbl
    refine ⟨a, mem_minSel.2 ⟨hal, fun a' ha' => ?_⟩, hab⟩
    obtain ⟨b', hb', hab'⟩ := h₁ a' ha'
    rw [hkey a hal b hbl hab, hkey a' ha' b' hb' hab']
    exact hbmin b' hb'

end MinSel

/-! ### Merging and canonical forms -/

section MergeForms

variable {N : ℕ}

/-- **`merge` is isomorphism invariant** (from `MergeSpec`): families of cosets that correspond
under `φ` have merges that correspond under `φ`. -/
theorem merge_isoBy {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N} (hmerge : MergeSpec merge)
    {l l' : List (LCoset N)} (hl : l ≠ []) (hl' : l' ≠ []) {φ : Perm (Fin N)}
    (h₁ : ∀ c ∈ l, ∃ c' ∈ l', HFObj.IsoBy φ c.obj c'.obj)
    (h₂ : ∀ c' ∈ l', ∃ c ∈ l, HFObj.IsoBy φ c.obj c'.obj) :
    HFObj.IsoBy φ (merge l).obj (merge l').obj := by
  have hM : ∀ c ∈ l, c.carrier ⊆ (merge l).carrier := (hmerge N l hl).1
  have hM' : ∀ c ∈ l', c.carrier ⊆ (merge l').carrier := (hmerge N l' hl').1
  rw [LCoset.isoBy_obj_iff]
  intro ℓ
  constructor
  · intro hℓ
    have hsub : (merge l').carrier ⊆ ((merge l).relabel φ).carrier := by
      refine (hmerge N l' hl').2 _ fun c' hc' ℓ' hℓ' => ?_
      obtain ⟨c, hc, hcc'⟩ := h₂ c' hc'
      rw [LCoset.mem_carrier_relabel]
      exact hM c hc ((LCoset.isoBy_obj_iff.1 hcc' ℓ').1 hℓ')
    exact LCoset.mem_carrier_relabel.1 (hsub hℓ)
  · intro hℓ
    have hsub : (merge l).carrier ⊆ ((merge l').relabel φ⁻¹).carrier := by
      refine (hmerge N l hl).2 _ fun c hc ℓ' hℓ' => ?_
      obtain ⟨c', hc', hcc'⟩ := h₁ c hc
      rw [LCoset.mem_carrier_relabel]
      exact hM' c' hc' ((LCoset.isoBy_obj_iff'.1 hcc' ℓ').1 hℓ')
    have := LCoset.mem_carrier_relabel.1 (hsub hℓ)
    rwa [mul_inv_cancel_right] at this

variable (ser : ∀ {N : ℕ}, HFObj N → List ℕ)

/-- The key of the canonical form of the object `P` under the answer `Λ`: `ser (P^{Λ.1})`. -/
def cform (P : HFObj N) (Λ : LCoset N) : List ℕ :=
  ser (CanonTransporter.relabelObj Λ.1 P)

variable {ser}

/-- Equal canonical forms: `P^{ρ} = P'^{ρ'}` iff `P^{ρ'⁻¹ ρ} = P'`. -/
theorem cform_eq_iff (hser : SerSpec ser) {P P' : HFObj N} {Λ Λ' : LCoset N} :
    cform ser P Λ = cform ser P' Λ' ↔ HFObj.IsoBy (Λ'.1⁻¹ * Λ.1) P P' := by
  rw [cform, cform, hser]
  constructor
  · intro h
    exact isoBy_of_eq (((CanonTransporter.isoBy_relabelObj Λ.1 P).trans h).trans
      (CanonTransporter.isoBy_relabelObj Λ'.1 P').symm) (by group)
  · intro h
    exact isoBy_of_eq (((CanonTransporter.isoBy_relabelObj Λ.1 P).symm.trans h).trans
      (CanonTransporter.isoBy_relabelObj Λ'.1 P')) (by group)

/-- **Canonical forms are isomorphism invariant**: if `P^φ = P'`, `Λ^φ = Λ'`, and the labelings of
`Λ` differ by automorphisms of `P`, then the canonical forms agree. -/
theorem cform_eq_of_isoBy (hser : SerSpec ser) {P P' : HFObj N} {φ : Perm (Fin N)}
    (hφ : HFObj.IsoBy φ P P') {Λ Λ' : LCoset N} (hΛ : HFObj.IsoBy φ Λ.obj Λ'.obj)
    (hin : ∀ ℓ ∈ Λ.carrier, ∀ ℓ' ∈ Λ.carrier, ℓ⁻¹ * ℓ' ∈ HFObj.aut P) :
    cform ser P Λ = cform ser P' Λ' := by
  rw [cform_eq_iff hser]
  have h₁ : Λ'.1 * φ ∈ Λ.carrier := (LCoset.isoBy_obj_iff.1 hΛ Λ'.1).1 (LCoset.rep_mem Λ')
  have h₂ := (HFObj.aut P).inv_mem (hin Λ.1 (LCoset.rep_mem Λ) _ h₁)
  exact isoBy_of_eq ((HFObj.mem_aut.1 h₂).trans hφ) (by group)

/-- **Equal canonical forms, computably** (E5 with keys): when the labelings of each answer
differ by automorphisms of its object, `SameForm` is decided by comparing `cform` keys. -/
theorem sameForm_iff_cform_eq (hser : SerSpec ser) {X Y : HFObj N} {Λ Λ' : LCoset N}
    (hinX : ∀ ℓ ∈ Λ.carrier, ∀ ℓ' ∈ Λ.carrier, ℓ⁻¹ * ℓ' ∈ HFObj.aut X)
    (hinY : ∀ ℓ ∈ Λ'.carrier, ∀ ℓ' ∈ Λ'.carrier, ℓ⁻¹ * ℓ' ∈ HFObj.aut Y) :
    SameForm X Λ Y Λ' ↔ cform ser X Λ = cform ser Y Λ' := by
  rw [cform_eq_iff hser]
  constructor
  · rintro ⟨π, hπ, π', hπ', h⟩
    have ha := hinX π hπ Λ.1 (LCoset.rep_mem Λ)
    have hb := (HFObj.aut Y).inv_mem (hinY π' hπ' Λ'.1 (LCoset.rep_mem Λ'))
    exact isoBy_of_eq (((HFObj.mem_aut.1 ha).trans h).trans (HFObj.mem_aut.1 hb)) (by group)
  · intro h
    exact ⟨Λ.1, LCoset.rep_mem Λ, Λ'.1, LCoset.rep_mem Λ', h⟩

end MergeForms

/-! ### Canonical forms of canonical labelings -/

section IsCLForms

variable {N : ℕ} {ser : ∀ {N : ℕ}, HFObj N → List ℕ} {I : Type*} {emb : I → HFObj N}
  {Valid : I → LCoset N → Prop} {f : I → LCoset N → LCoset N}

/-- The labelings of a canonical labeling differ by automorphisms of the object. -/
theorem IsCL.inv_mul_mem_aut_emb (hf : IsCL emb Valid f) {x : I} {D : LCoset N}
    (hx : Valid x D) : ∀ ℓ ∈ (f x D).carrier, ∀ ℓ' ∈ (f x D).carrier,
      ℓ⁻¹ * ℓ' ∈ HFObj.aut (emb x) :=
  fun _ hℓ _ hℓ' => aut_pair_le_aut _ _ (hf.inv_mul_mem_aut hx hℓ hℓ')

/-- **The canonical form `X^{CL(X, Δρ)}` is isomorphism invariant** (the key of the ordered
partitions of Theorem 17 and of the bundle orderings of Lemmas 12 and 15). -/
theorem IsCL.cform_eq_of_isoBy (hf : IsCL emb Valid f) (hser : SerSpec ser) {x y : I}
    {D D' : LCoset N} (hx : Valid x D) (hy : Valid y D') {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2)) :
    cform ser (emb x) (f x D) = cform ser (emb y) (f y D') :=
  SW19.cform_eq_of_isoBy hser (isoBy_pair_iff.1 h).1
    (LCoset.isoBy_obj_iff'.2 (hf.iso_invariant φ x y D D' hx hy h)) (hf.inv_mul_mem_aut_emb hx)

/-- The canonical form of the whole pair, `(X, Δρ)^{CL(X, Δρ)}`, is isomorphism invariant. -/
theorem IsCL.cform_pair_eq_of_isoBy (hf : IsCL emb Valid f) (hser : SerSpec ser) {x y : I}
    {D D' : LCoset N} (hx : Valid x D) (hy : Valid y D') {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2)) :
    cform ser (HFObj.pair (emb x) D.1 D.2) (f x D) =
      cform ser (HFObj.pair (emb y) D'.1 D'.2) (f y D') :=
  SW19.cform_eq_of_isoBy hser h (LCoset.isoBy_obj_iff'.2 (hf.iso_invariant φ x y D D' hx hy h))
    fun _ hℓ _ hℓ' => hf.inv_mul_mem_aut hx hℓ hℓ'

/-- For canonical labelings, equal canonical forms (E5's `SameForm`) are equal `cform` keys. -/
theorem IsCL.sameForm_iff_cform_eq (hf : IsCL emb Valid f) (hser : SerSpec ser) {x y : I}
    {D D' : LCoset N} (hx : Valid x D) (hy : Valid y D') :
    SameForm (emb x) (f x D) (emb y) (f y D') ↔
      cform ser (emb x) (f x D) = cform ser (emb y) (f y D') :=
  SW19.sameForm_iff_cform_eq hser (hf.inv_mul_mem_aut_emb hx) (hf.inv_mul_mem_aut_emb hy)

end IsCLForms

/-! ### The branch lemma, answer level -/

section BranchLemma

variable {N : ℕ} {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- **The branch lemma, (CL1)**: if the answers of two runs correspond under `φ` (and the
labelings of each answer of the first run differ by automorphisms of `P`), the merged answers of
minimal canonical form correspond under `φ`. -/
theorem branch_isoBy (hmerge : MergeSpec merge) (hser : SerSpec ser) {P P' : HFObj N}
    {φ : Perm (Fin N)} (hφ : HFObj.IsoBy φ P P') {Λs Λs' : List (LCoset N)}
    (h₁ : ∀ Λ ∈ Λs, ∃ Λ' ∈ Λs', HFObj.IsoBy φ Λ.obj Λ'.obj)
    (h₂ : ∀ Λ' ∈ Λs', ∃ Λ ∈ Λs, HFObj.IsoBy φ Λ.obj Λ'.obj)
    (hin : ∀ Λ ∈ Λs, ∀ ℓ ∈ Λ.carrier, ∀ ℓ' ∈ Λ.carrier, ℓ⁻¹ * ℓ' ∈ HFObj.aut P)
    (hne : Λs ≠ []) :
    HFObj.IsoBy φ (merge (minSel (cform ser P) Λs)).obj
      (merge (minSel (cform ser P') Λs')).obj := by
  have hne' : Λs' ≠ [] := by
    obtain ⟨Λ, hΛ⟩ := List.exists_mem_of_ne_nil Λs hne
    obtain ⟨Λ', hΛ', -⟩ := h₁ Λ hΛ
    exact List.ne_nil_of_mem hΛ'
  obtain ⟨hs₁, hs₂⟩ := minSel_corr (key := cform ser P) (key' := cform ser P') h₁ h₂
    fun Λ hΛ Λ' _ hΛΛ' => cform_eq_of_isoBy hser hφ hΛΛ' (hin Λ hΛ)
  exact merge_isoBy hmerge (minSel_ne_nil hne) (minSel_ne_nil hne') hs₁ hs₂

/-- **The branch lemma, (CL2)**: if the labelings of each answer differ by automorphisms of `P`
and the merged minimal answers are invariant under every automorphism of `P` (by `branch_isoBy`
at `φ = σ`), they form `π · Aut(P)` for some `π` in them. -/
theorem branch_aut (hmerge : MergeSpec merge) (hser : SerSpec ser) {P : HFObj N}
    {Λs : List (LCoset N)}
    (hin : ∀ Λ ∈ Λs, ∀ ℓ ∈ Λ.carrier, ∀ ℓ' ∈ Λ.carrier, ℓ⁻¹ * ℓ' ∈ HFObj.aut P)
    (hne : Λs ≠ [])
    (hinv : ∀ σ ∈ HFObj.aut P, HFObj.IsoBy σ (merge (minSel (cform ser P) Λs)).obj
      (merge (minSel (cform ser P) Λs)).obj) :
    ∃ π ∈ (merge (minSel (cform ser P) Λs)).carrier, ∀ ℓ,
      ℓ ∈ (merge (minSel (cform ser P) Λs)).carrier ↔ π⁻¹ * ℓ ∈ HFObj.aut P := by
  classical
  have hsel : minSel (cform ser P) Λs ≠ [] := minSel_ne_nil hne
  obtain ⟨Λ₀, hΛ₀⟩ := List.exists_mem_of_ne_nil _ hsel
  have hM := (hmerge N _ hsel).1
  refine ⟨Λ₀.1, hM Λ₀ hΛ₀ (LCoset.rep_mem Λ₀), fun ℓ => ⟨fun hℓ => ?_, fun hℓ => ?_⟩⟩
  · -- the merge lies in `Λ₀.1 · Aut(P)`
    let E : LCoset N := (Λ₀.1, (Finset.univ.filter (· ∈ HFObj.aut P)).toList)
    have hE : ∀ ℓ', ℓ' ∈ E.carrier ↔ Λ₀.1⁻¹ * ℓ' ∈ HFObj.aut P := by
      intro ℓ'
      simp only [E, LCoset.carrier, labelingCoset, Set.mem_ofPred_eq,
        closureList_toList_filter_mem]
    have hsub : (merge (minSel (cform ser P) Λs)).carrier ⊆ E.carrier := by
      refine (hmerge N _ hsel).2 E fun Λ hΛ ℓ' hℓ' => (hE ℓ').2 ?_
      have h₁ : HFObj.IsoBy (Λ₀.1⁻¹ * Λ.1) P P :=
        (cform_eq_iff hser).1 (key_eq_of_mem_minSel hΛ hΛ₀)
      have h₂ := hin Λ (mem_of_mem_minSel hΛ) Λ.1 (LCoset.rep_mem Λ) ℓ' hℓ'
      have := (HFObj.aut P).mul_mem (HFObj.mem_aut.2 h₁) h₂
      rwa [mul_assoc, mul_inv_cancel_left] at this
    exact (hE ℓ).1 (hsub hℓ)
  · -- `Λ₀.1 · Aut(P)` lies in the merge
    have h := (LCoset.isoBy_obj_iff.1 (hinv _ hℓ) Λ₀.1).1 (hM Λ₀ hΛ₀ (LCoset.rep_mem Λ₀))
    rwa [mul_inv_cancel_left] at h

end BranchLemma

/-! ### Branches -/

section Branches

variable {N : ℕ} {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}

theorem map_perm_eq_iff {X Y : Finset (Fin N)} {φ : Perm (Fin N)} :
    X = Y.map φ.toEmbedding ↔ X.map φ⁻¹.toEmbedding = Y := by
  constructor
  · rintro rfl
    rw [← map_perm_mul, inv_mul_cancel, map_perm_one]
  · rintro rfl
    rw [← map_perm_mul, mul_inv_cancel, map_perm_one]

/-- A branch lies in the allowed labelings. -/
theorem carrier_subset_of_mem_branches (hbr : BranchesSpec branches) {D : LCoset N}
    {B : Finset (Fin N)} {c : LCoset N} (hc : c ∈ branches D B) : c.carrier ⊆ D.carrier :=
  fun _ hℓ => (((hbr N D B).1 c hc).2 _).1 hℓ |>.1

theorem branches_ne_nil (hbr : BranchesSpec branches) (D : LCoset N) (B : Finset (Fin N)) :
    branches D B ≠ [] := by
  obtain ⟨c, hc, -⟩ := (hbr N D B).2.1 D.1 (LCoset.rep_mem D)
  exact List.ne_nil_of_mem hc

/-- **Canonical branching**: relabeling the allowed labelings by `φ` relabels each branch (for
the same set of labels `B`, which is invariant). -/
theorem branches_isoBy_left (hbr : BranchesSpec branches) {D D' : LCoset N}
    {B : Finset (Fin N)} {φ : Perm (Fin N)} (hD : HFObj.IsoBy φ D.obj D'.obj) {c : LCoset N}
    (hc : c ∈ branches D B) : ∃ c' ∈ branches D' B, HFObj.IsoBy φ c.obj c'.obj := by
  obtain ⟨hc₁, hcar⟩ := (hbr N D B).1 c hc
  have hc₁' : c.1 * φ⁻¹ ∈ D'.carrier := (LCoset.isoBy_obj_iff'.1 hD c.1).1 hc₁
  obtain ⟨c', hc', hcc'⟩ := (hbr N D' B).2.1 _ hc₁'
  refine ⟨c', hc', LCoset.isoBy_obj_iff.2 fun ℓ => ?_⟩
  have hcar' := ((hbr N D' B).1 c' hc').2
  have hY : B.map c'.1⁻¹.toEmbedding = B.map (c.1 * φ⁻¹)⁻¹.toEmbedding :=
    ((hcar' _).1 hcc').2.symm
  rw [hcar', hcar, ← LCoset.isoBy_obj_iff.1 hD ℓ, hY]
  refine and_congr Iff.rfl ?_
  rw [mul_inv_rev, inv_inv, map_perm_mul, mul_inv_rev, map_perm_mul, map_perm_eq_iff]

/-- Canonical branching, both directions. -/
theorem branches_corr (hbr : BranchesSpec branches) {D D' : LCoset N} {B : Finset (Fin N)}
    {φ : Perm (Fin N)} (hD : HFObj.IsoBy φ D.obj D'.obj) :
    (∀ c ∈ branches D B, ∃ c' ∈ branches D' B, HFObj.IsoBy φ c.obj c'.obj) ∧
      ∀ c' ∈ branches D' B, ∃ c ∈ branches D B, HFObj.IsoBy φ c.obj c'.obj := by
  refine ⟨fun c hc => branches_isoBy_left hbr hD hc, fun c' hc' => ?_⟩
  obtain ⟨c, hc, h⟩ := branches_isoBy_left hbr hD.symm hc'
  exact ⟨c, hc, by simpa using h.symm⟩

/-- **The index bound** of the transitive cases: if `Δ ≤ Stab(A)` and `B ⊆ ρ(A)`, there are at
most `2^{|A|}` branches (distinct branches pull `B` back to distinct subsets of `A`). -/
theorem length_branches_le (hbr : BranchesSpec branches) {D : LCoset N}
    {A B : Finset (Fin N)} (hA : Stabilizes D.group A) (hB : B ⊆ A.map D.1.toEmbedding) :
    (branches D B).length ≤ 2 ^ A.card := by
  classical
  have hnd : ((branches D B).map fun c => B.map c.1⁻¹.toEmbedding).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (hbr N D B).2.2
  have hsub : ∀ Y ∈ (branches D B).map (fun c => B.map c.1⁻¹.toEmbedding), Y ∈ A.powerset := by
    intro Y hY
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hY
    rw [Finset.mem_powerset]
    intro v hv
    have hc₁ : c.1 ∈ D.carrier := ((hbr N D B).1 c hc).1
    have hδ : D.1⁻¹ * c.1 ∈ D.group := hc₁
    rw [mem_map_perm, inv_inv] at hv
    have hv' := hB hv
    rw [mem_map_perm] at hv'
    have e : D.1⁻¹ (c.1 v) = (D.1⁻¹ * c.1) v := rfl
    rw [e] at hv'
    have := hA _ (D.group.inv_mem hδ) _ hv'
    rwa [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at this
  calc (branches D B).length
      = ((branches D B).map fun c => B.map c.1⁻¹.toEmbedding).length := (List.length_map _).symm
    _ = ((branches D B).map fun c => B.map c.1⁻¹.toEmbedding).toFinset.card :=
        (List.toFinset_card_of_nodup hnd).symm
    _ ≤ A.powerset.card := Finset.card_le_card fun Y hY => hsub Y (List.mem_toFinset.1 hY)
    _ = 2 ^ A.card := Finset.card_powerset A

end Branches

/-! ### The branch lemma, packaged for Lemmas 5 and 12 -/

section Packaged

variable {N : ℕ} {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}

/-- The automorphisms of `(X, c)` for a branch `c` of `Δρ` are automorphisms of `(X, Δρ)`. -/
theorem aut_pair_le_of_mem_branches (hbr : BranchesSpec branches) (X : HFObj N)
    {D : LCoset N} {B : Finset (Fin N)} {c : LCoset N} (hc : c ∈ branches D B) :
    HFObj.aut (HFObj.pair X c.1 c.2) ≤ HFObj.aut (HFObj.pair X D.1 D.2) := by
  intro σ hσ
  rw [mem_aut_pair_iff] at hσ ⊢
  exact ⟨hσ.1, LCoset.group_le_of_carrier_subset (carrier_subset_of_mem_branches hbr hc) hσ.2⟩

/-- **The branch lemma** (the transitive cases of [SW19, Lemmas 5 and 12]): let `B x D` be a set of
labels chosen isomorphism invariantly (`A₁^Can`), and let `g` canonize every branch instance
`(x, c)`, `c ∈ branches D (B x D)`. Then keeping the answers of minimal canonical form `(x, Δρ)^{ρᵢ}`
and merging them is a canonical labeling of `(x, Δρ)`. -/
theorem isCL_branch (hmerge : MergeSpec merge) (hser : SerSpec ser)
    (hbr : BranchesSpec branches) {I : Type*} {emb : I → HFObj N}
    {Valid Dom : I → LCoset N → Prop} {g : I → LCoset N → LCoset N} (hg : IsCL emb Valid g)
    (B : I → LCoset N → Finset (Fin N))
    (hB : ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Dom x D → Dom y D' →
      HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) →
      B y D' = B x D)
    (hvalid : ∀ x D, Dom x D → ∀ c ∈ branches D (B x D), Valid x c) :
    IsCL emb Dom fun x D =>
      merge (minSel (cform ser (HFObj.pair (emb x) D.1 D.2)) ((branches D (B x D)).map (g x))) := by
  -- the answers of a run: their labelings differ by automorphisms of `(x, Δρ)`
  have hin : ∀ x D, Dom x D → ∀ Λ ∈ (branches D (B x D)).map (g x), ∀ ℓ ∈ Λ.carrier,
      ∀ ℓ' ∈ Λ.carrier, ℓ⁻¹ * ℓ' ∈ HFObj.aut (HFObj.pair (emb x) D.1 D.2) := by
    intro x D hx Λ hΛ ℓ hℓ ℓ' hℓ'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hΛ
    exact aut_pair_le_of_mem_branches hbr (emb x) hc (hg.inv_mul_mem_aut (hvalid x D hx c hc) hℓ hℓ')
  -- (CL1) of the step, as a relation of coset atoms
  have key : ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Dom x D → Dom y D' →
      HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) →
      HFObj.IsoBy φ
        (merge (minSel (cform ser (HFObj.pair (emb x) D.1 D.2)) ((branches D (B x D)).map (g x)))).obj
        (merge (minSel (cform ser (HFObj.pair (emb y) D'.1 D'.2))
          ((branches D' (B y D')).map (g y)))).obj := by
    intro φ x y D D' hx hy h
    obtain ⟨hxy, hD⟩ := isoBy_pair_iff.1 h
    have hvy := hvalid y D' hy
    rw [hB φ x y D D' hx hy h] at hvy ⊢
    obtain ⟨hc₁, hc₂⟩ := branches_corr (B := B x D) hbr hD
    refine branch_isoBy hmerge hser h (fun Λ hΛ => ?_) (fun Λ' hΛ' => ?_) (hin x D hx)
      (by simpa using branches_ne_nil hbr D (B x D))
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hΛ
      obtain ⟨c', hc', hcc'⟩ := hc₁ c hc
      exact ⟨g y c', List.mem_map.2 ⟨c', hc', rfl⟩,
        hg.isoBy_coset_of_isoBy (hvalid x D hx c hc) (hvy c' hc') hxy hcc'⟩
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hΛ'
      obtain ⟨c, hc, hcc'⟩ := hc₂ c' hc'
      exact ⟨g x c, List.mem_map.2 ⟨c, hc, rfl⟩,
        hg.isoBy_coset_of_isoBy (hvalid x D hx c hc) (hvy c' hc') hxy hcc'⟩
  refine ⟨fun φ x y D D' hx hy h => LCoset.isoBy_obj_iff'.1 (key φ x y D D' hx hy h),
    fun x D hx => ?_⟩
  exact branch_aut hmerge hser (hin x D hx) (by simpa using branches_ne_nil hbr D (B x D))
    fun σ hσ => key σ x x D D hx hx hσ

end Packaged

end ShortestVectorLIP.Algorithm.SW19
