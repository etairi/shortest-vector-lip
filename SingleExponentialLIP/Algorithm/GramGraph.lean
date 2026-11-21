import SingleExponentialLIP.Algorithm.Oracles
import SingleExponentialLIP.Shell.Base

/-!
# The Gram-graph transporter (Step 1 of `Shell_D`)

For small shells, Step 1 of `Shell_D` (§3.3) computes the transporter from the Gram matrices:
the complete graph on `X` with pair colors `⟨x, y⟩`, each edge encoded by a pair-incidence vertex
carrying the color, point vertices distinguished; Babai's algorithm [Bab16] on these colored
graphs, successive individualization to find a representative, and, at each level of a point
stabilizer chain, a representative for every possible image of the next point. The cited
algorithm is the decision oracle `GraphIsoOracle`, correct on simple graphs. Configurations are
given by their Gram matrices `Γ : Fin A → Fin A → ℚ` and `Γ' : Fin A' → Fin A' → ℚ`; a *Gram
isomorphism* is a bijection `σ : Fin A ≃ Fin A'` with `Γ' (σ i) (σ j) = Γ i j` (`IsGramIso`), and
`gramAut Γ` is the group `Aut Γ` of Gram automorphisms.

* **Encoding** (`gramGraph vals Γ ι`). Point vertices `i` and one vertex per *ordered* pair
  `(i, j)`, including `i = j`, so `A + A²` vertices. The pair vertex `(i, j)` is adjacent to the
  point `i` and, for `i ≠ j`, to the reversed pair vertex `(j, i)`. This orients every pair, so
  the encoding is faithful for arbitrary `Γ`; the paper's unordered pair vertices adjacent to both
  ends suffice for symmetric `Γ` (all Gram matrices), but not in general. Point `i` has the even
  color `2 ι(i)` for an individualization `ι : Fin A → ℕ`; the pair vertex `(i, j)` has the odd
  color `2 t + 1`, `t` the index of `Γ i j` in a value list common to `Γ` and `Γ'` (`gramVals`).
  The graph is simple (`gramGraph_isSimple`). Every isomorphism of Gram graphs maps point vertices
  to point vertices (by the parity of colors) and is induced by a Gram isomorphism `σ` with
  `ι' ∘ σ = ι` (`exists_eq_gramGraphEquiv_of_isIso`), whence the key correspondence
  `gramGraph_iso_iff`.
* **Decision query** (`gramQuery`). One oracle call, individualizing a list `P` of points in `Γ`
  and its image under a bijection `τ` in `Γ'`; it answers yes exactly when some Gram isomorphism
  agrees with `τ` on `P` (`gramQuery_iff`).
* **Representative search** (`findIso`). After the test `A = A'`, the points `0, 1, …` are
  individualized one at a time, each level trying the candidate images in order and keeping the
  first one accepted (`indivSearchLoop`). A returned bijection is a Gram isomorphism
  (`isGramIso_of_findIso_eq_some`), and `none` is returned exactly when there is none
  (`findIso_eq_none_iff`). At most `A²` oracle calls (`findIsoCount_fst`, `findIsoCount_snd_le`).
* **Generators** (`autGens`). For each level `i` and image `j ≥ i`: a test, then the same search,
  for an automorphism fixing `0, …, i − 1` and sending `i ↦ j` (`autRep`, `autRep_spec`,
  `exists_autRep_eq_some`). The union of these coset representatives generates `Aut Γ`
  (`closure_autGens`, by sifting along the point-stabilizer chain); at most `A²` generators
  (`length_autGens_le`) and `A² (A² + 1)` oracle calls (`autGensCalls_le`).
* **Transporter** (`gramTransporter`). `some (σ, S)` such that the Gram isomorphisms are exactly
  the `σ ∘ g`, `g ∈ ⟨S⟩` (`isGramIso_iff_of_gramTransporter_eq_some`), or `none` exactly when
  there is none (`gramTransporter_eq_none_iff`); at most `A² (A² + 2)` oracle calls.
* **Realization.** For lists `X`, `X'` of coordinate vectors without repetitions, with Gram
  matrices `Γ i j = form G X[i] X[j]` and `Γ' i j = form G' X'[i] X'[j]`, realized in linearly
  independent families `b`, `b'` with Gram matrices `G`, `G'` (the Level-F conventions): the
  elements of `Iso(X, X') = pointTransporter` of the realized point sets are exactly the
  isometries extending the bijections `X[i] ↦ X'[σ (g i)]`, `g ∈ ⟨S⟩`
  (`mem_pointTransporter_iff_of_gramTransporter_eq_some`); each such bijection extends uniquely
  (`existsUnique_mem_pointTransporter_of_gramTransporter_eq_some`, by
  `exists_mem_pointTransporter_of_gramIso`: "a color-preserving bijection extends uniquely by
  `Σ c_x x ↦ Σ c_x b(x)`"); and `Iso(X, X')` is empty exactly when `gramTransporter` fails
  (`gramTransporter_eq_none_iff_pointTransporter_eq_empty`). Versions assuming only that the
  realized lists have no repetitions end in `_of_nodup_map`.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace
open Submodule

/-! ### Gram isomorphisms of matrices -/

section Gram

variable {A A' A'' : ℕ}

/-- A Gram isomorphism from `Γ` to `Γ'`: a bijection of the indices preserving every entry. -/
def IsGramIso (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ) (σ : Fin A ≃ Fin A') : Prop :=
  ∀ i j, Γ' (σ i) (σ j) = Γ i j

/-- The identity is a Gram automorphism. -/
theorem IsGramIso.refl (Γ : Fin A → Fin A → ℚ) : IsGramIso Γ Γ (Equiv.refl _) :=
  fun _ _ => rfl

/-- Gram isomorphisms compose. -/
theorem IsGramIso.trans {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    {Γ'' : Fin A'' → Fin A'' → ℚ} {σ : Fin A ≃ Fin A'} {τ : Fin A' ≃ Fin A''}
    (hσ : IsGramIso Γ Γ' σ) (hτ : IsGramIso Γ' Γ'' τ) : IsGramIso Γ Γ'' (σ.trans τ) :=
  fun i j => (hτ (σ i) (σ j)).trans (hσ i j)

/-- The inverse of a Gram isomorphism is one. -/
theorem IsGramIso.symm {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ} {σ : Fin A ≃ Fin A'}
    (hσ : IsGramIso Γ Γ' σ) : IsGramIso Γ' Γ σ.symm := fun i j => by
  rw [← hσ (σ.symm i) (σ.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The group `Aut Γ` of Gram automorphisms. -/
def gramAut (Γ : Fin A → Fin A → ℚ) : Subgroup (Equiv.Perm (Fin A)) where
  carrier := {g | IsGramIso Γ Γ g}
  mul_mem' {g h} hg hh := IsGramIso.trans (σ := h) (τ := g) hh hg
  one_mem' := IsGramIso.refl Γ
  inv_mem' {g} hg := IsGramIso.symm (σ := g) hg

/-- Membership in `Aut Γ`. -/
theorem mem_gramAut {Γ : Fin A → Fin A → ℚ} {g : Equiv.Perm (Fin A)} :
    g ∈ gramAut Γ ↔ IsGramIso Γ Γ g := Iff.rfl

end Gram

/-! ### The Gram graph -/

section Graph

variable {A A' : ℕ}

/-- Vertices of the Gram graph on `A` points: the points and the ordered pairs of points. -/
abbrev GramVertex (A : ℕ) := Fin A ⊕ (Fin A × Fin A)

/-- The numbering of the vertices of the Gram graph. -/
def gramVertexEquiv (A : ℕ) : Fin (A + A * A) ≃ GramVertex A :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- Adjacency of the Gram graph: the pair vertex `(i, j)` is adjacent to the point `i` and, for
`i ≠ j`, to the reversed pair vertex `(j, i)`. -/
def gramAdj : GramVertex A → GramVertex A → Bool
  | .inl _, .inl _ => false
  | .inl k, .inr p => decide (k = p.1)
  | .inr p, .inl k => decide (k = p.1)
  | .inr p, .inr q => decide (p.1 ≠ p.2 ∧ q.1 = p.2 ∧ q.2 = p.1)

/-- Colors of the Gram graph: the point `i` has color `2 ι(i)`, the pair vertex `(i, j)` has the
odd color `2 t + 1`, where `t` is the index of `Γ i j` in the value list `vals`. -/
def gramColor (vals : List ℚ) (Γ : Fin A → Fin A → ℚ) (ι : Fin A → ℕ) : GramVertex A → ℕ
  | .inl i => 2 * ι i
  | .inr p => 2 * vals.idxOf (Γ p.1 p.2) + 1

/-- **The Gram graph** of `Γ` with individualization `ι`: `A` point vertices and `A²` pair
vertices. -/
def gramGraph (vals : List ℚ) (Γ : Fin A → Fin A → ℚ) (ι : Fin A → ℕ) : ColoredGraph where
  n := A + A * A
  adj u v := gramAdj (gramVertexEquiv A u) (gramVertexEquiv A v)
  color u := gramColor vals Γ ι (gramVertexEquiv A u)

/-- The Gram graph has `A + A²` vertices. -/
theorem gramGraph_n (vals : List ℚ) (Γ : Fin A → Fin A → ℚ) (ι : Fin A → ℕ) :
    (gramGraph vals Γ ι).n = A + A * A := rfl

/-- The adjacency of the Gram graph is symmetric. -/
theorem gramAdj_comm (u v : GramVertex A) : gramAdj u v = gramAdj v u := by
  rcases u with k | ⟨a, b⟩ <;> rcases v with l | ⟨c, d⟩
  · rfl
  · rfl
  · rfl
  · simp only [gramAdj]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h, rfl, rfl⟩
      exact ⟨Ne.symm h, rfl, rfl⟩
    · rintro ⟨h, rfl, rfl⟩
      exact ⟨Ne.symm h, rfl, rfl⟩

/-- The adjacency of the Gram graph is irreflexive. -/
theorem gramAdj_self (u : GramVertex A) : gramAdj u u = false := by
  rcases u with k | ⟨a, b⟩
  · rfl
  · simp only [gramAdj]
    exact decide_eq_false fun h => h.1 h.2.1

/-- The Gram graph is simple. -/
theorem gramGraph_isSimple (vals : List ℚ) (Γ : Fin A → Fin A → ℚ) (ι : Fin A → ℕ) :
    (gramGraph vals Γ ι).IsSimple :=
  ⟨fun _ _ => gramAdj_comm _ _, fun _ => gramAdj_self _⟩

/-- The relabeling of the vertices along a bijection of the points. -/
def gramVertexMap (σ : Fin A ≃ Fin A') : GramVertex A ≃ GramVertex A' :=
  Equiv.sumCongr σ (Equiv.prodCongr σ σ)

/-- Relabeling along a bijection of the points preserves adjacency. -/
theorem gramAdj_gramVertexMap (σ : Fin A ≃ Fin A') (u v : GramVertex A) :
    gramAdj (gramVertexMap σ u) (gramVertexMap σ v) = gramAdj u v := by
  rcases u with k | ⟨a, b⟩ <;> rcases v with l | ⟨c, d⟩ <;>
    simp [gramVertexMap, gramAdj, σ.injective.eq_iff]

/-- Relabeling along a Gram isomorphism respecting the individualizations preserves colors. -/
theorem gramColor_gramVertexMap {vals : List ℚ} {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    {ι : Fin A → ℕ} {ι' : Fin A' → ℕ} {σ : Fin A ≃ Fin A'} (hσ : IsGramIso Γ Γ' σ)
    (hι : ∀ i, ι' (σ i) = ι i) (u : GramVertex A) :
    gramColor vals Γ' ι' (gramVertexMap σ u) = gramColor vals Γ ι u := by
  rcases u with i | ⟨a, b⟩
  · simp [gramVertexMap, gramColor, hι i]
  · simp [gramVertexMap, gramColor, hσ a b]

/-- Isomorphisms of Gram graphs, on the level of vertices. -/
theorem isIso_gramGraph_iff {vals : List ℚ} {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    {ι : Fin A → ℕ} {ι' : Fin A' → ℕ} (e : Fin (A + A * A) ≃ Fin (A' + A' * A')) :
    (gramGraph vals Γ ι).IsIso (gramGraph vals Γ' ι') e ↔
      (∀ u v, gramAdj (gramVertexEquiv A' (e u)) (gramVertexEquiv A' (e v)) =
          gramAdj (gramVertexEquiv A u) (gramVertexEquiv A v)) ∧
        ∀ u, gramColor vals Γ' ι' (gramVertexEquiv A' (e u)) =
          gramColor vals Γ ι (gramVertexEquiv A u) :=
  Iff.rfl

/-- The bijection of the vertices of the Gram graphs induced by a bijection of the points. -/
def gramGraphEquiv (σ : Fin A ≃ Fin A') : Fin (A + A * A) ≃ Fin (A' + A' * A') :=
  (gramVertexEquiv A).trans ((gramVertexMap σ).trans (gramVertexEquiv A').symm)

/-- The induced bijection of the vertices, on the level of points and pairs. -/
theorem gramVertexEquiv_gramGraphEquiv (σ : Fin A ≃ Fin A') (u : Fin (A + A * A)) :
    gramVertexEquiv A' (gramGraphEquiv σ u) = gramVertexMap σ (gramVertexEquiv A u) := by
  simp only [gramGraphEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- A Gram isomorphism respecting the individualizations induces an isomorphism of the Gram
graphs. -/
theorem isIso_gramGraph_of_isGramIso {vals : List ℚ} {Γ : Fin A → Fin A → ℚ}
    {Γ' : Fin A' → Fin A' → ℚ} {ι : Fin A → ℕ} {ι' : Fin A' → ℕ} {σ : Fin A ≃ Fin A'}
    (hσ : IsGramIso Γ Γ' σ) (hι : ∀ i, ι' (σ i) = ι i) :
    (gramGraph vals Γ ι).IsIso (gramGraph vals Γ' ι') (gramGraphEquiv σ) := by
  refine (isIso_gramGraph_iff _).2 ⟨fun u v => ?_, fun u => ?_⟩
  · rw [gramVertexEquiv_gramGraphEquiv, gramVertexEquiv_gramGraphEquiv]
    exact gramAdj_gramVertexMap σ _ _
  · rw [gramVertexEquiv_gramGraphEquiv]
    exact gramColor_gramVertexMap hσ hι _

/-- A color- and adjacency-preserving bijection of the vertex sets maps point vertices to point
vertices, and it is the relabeling along a Gram isomorphism respecting the individualizations. -/
theorem exists_isGramIso_of_gramVertex {vals : List ℚ} {Γ : Fin A → Fin A → ℚ}
    {Γ' : Fin A' → Fin A' → ℚ} (hv' : ∀ i j, Γ' i j ∈ vals)
    {ι : Fin A → ℕ} {ι' : Fin A' → ℕ} (e : GramVertex A ≃ GramVertex A')
    (hadj : ∀ u v, gramAdj (e u) (e v) = gramAdj u v)
    (hcol : ∀ u, gramColor vals Γ' ι' (e u) = gramColor vals Γ ι u) :
    ∃ σ : Fin A ≃ Fin A', IsGramIso Γ Γ' σ ∧ (∀ i, ι' (σ i) = ι i) ∧ e = gramVertexMap σ := by
  -- point vertices (even colors) go to point vertices, pair vertices (odd colors) to pairs
  have hpt : ∀ i, ∃ j, e (.inl i) = .inl j := by
    intro i
    rcases h : e (.inl i) with j | p
    · exact ⟨j, rfl⟩
    · have := hcol (.inl i)
      rw [h] at this
      simp only [gramColor] at this
      omega
  have hpt' : ∀ j, ∃ i, e.symm (.inl j) = .inl i := by
    intro j
    rcases h : e.symm (.inl j) with i | p
    · exact ⟨i, rfl⟩
    · have := hcol (e.symm (.inl j))
      rw [Equiv.apply_symm_apply, h] at this
      simp only [gramColor] at this
      omega
  have hpr : ∀ p, ∃ q, e (.inr p) = .inr q := by
    intro p
    rcases h : e (.inr p) with j | q
    · have := hcol (.inr p)
      rw [h] at this
      simp only [gramColor] at this
      omega
    · exact ⟨q, rfl⟩
  choose f hf using hpt
  choose g hg using hpt'
  have hgf : ∀ i, g (f i) = i := fun i => by
    have := hg (f i)
    rw [← hf i, Equiv.symm_apply_apply] at this
    exact (Sum.inl_injective this).symm
  have hfg : ∀ j, f (g j) = j := fun j => by
    have h2 := hf (g j)
    rw [← hg j, Equiv.apply_symm_apply] at h2
    exact (Sum.inl_injective h2).symm
  let σ : Fin A ≃ Fin A' := ⟨f, g, hgf, hfg⟩
  -- the pair vertex `(i, j)` goes to `(σ i, σ j)`
  have hfirst : ∀ i j a b, e (.inr (i, j)) = .inr (a, b) → a = f i := by
    intro i j a b h
    have := hadj (.inl i) (.inr (i, j))
    rw [hf i, h] at this
    simp only [gramAdj, decide_true, decide_eq_true_eq] at this
    exact this.symm
  have hpair : ∀ i j, e (.inr (i, j)) = .inr (f i, f j) := by
    intro i j
    obtain ⟨⟨a, b⟩, hab⟩ := hpr (i, j)
    obtain rfl := hfirst i j a b hab
    rw [hab]
    by_cases hij : i = j
    · subst hij
      by_contra hb
      have hb' : f i ≠ b := fun h => hb (by rw [h])
      obtain ⟨w, hw⟩ := e.surjective (.inr (b, f i))
      have := hadj (.inr (i, i)) w
      rw [hab, hw] at this
      rcases w with k | ⟨c, d⟩
      · rw [hf k] at hw
        exact Sum.inl_ne_inr hw
      · simp [gramAdj, hb'] at this
    · obtain ⟨⟨c, d⟩, hcd⟩ := hpr (j, i)
      obtain rfl := hfirst j i c d hcd
      have := hadj (.inr (i, j)) (.inr (j, i))
      rw [hab, hcd] at this
      simp only [gramAdj] at this
      have h2 : f i ≠ b ∧ f j = b ∧ d = f i := by simpa [hij] using this
      rw [h2.2.1]
  refine ⟨σ, fun i j => ?_, fun i => ?_, Equiv.ext fun u => ?_⟩
  · have := hcol (.inr (i, j))
    rw [hpair i j] at this
    simp only [gramColor] at this
    exact (List.idxOf_inj (hv' (f i) (f j))).1 (by omega)
  · have := hcol (.inl i)
    rw [hf i] at this
    simp only [gramColor] at this
    change ι' (f i) = ι i
    omega
  · rcases u with i | ⟨i, j⟩
    · exact hf i
    · exact hpair i j

/-- **Isomorphisms of Gram graphs.** Every isomorphism of Gram graphs maps point vertices to
point vertices (their colors are even, those of pair vertices odd), and it is the map induced by
a Gram isomorphism respecting the individualizations. -/
theorem exists_eq_gramGraphEquiv_of_isIso {vals : List ℚ} {Γ : Fin A → Fin A → ℚ}
    {Γ' : Fin A' → Fin A' → ℚ} (hv' : ∀ i j, Γ' i j ∈ vals) {ι : Fin A → ℕ} {ι' : Fin A' → ℕ}
    {e : Fin (A + A * A) ≃ Fin (A' + A' * A')}
    (he : (gramGraph vals Γ ι).IsIso (gramGraph vals Γ' ι') e) :
    ∃ σ : Fin A ≃ Fin A', IsGramIso Γ Γ' σ ∧ (∀ i, ι' (σ i) = ι i) ∧ e = gramGraphEquiv σ := by
  obtain ⟨hadj, hcol⟩ := (isIso_gramGraph_iff e).1 he
  obtain ⟨σ, hσ, hι, hE⟩ := exists_isGramIso_of_gramVertex hv'
    ((gramVertexEquiv A).symm.trans (e.trans (gramVertexEquiv A')))
    (fun u v => by
      have := hadj ((gramVertexEquiv A).symm u) ((gramVertexEquiv A).symm v)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this)
    (fun u => by
      have := hcol ((gramVertexEquiv A).symm u)
      rwa [Equiv.apply_symm_apply] at this)
  refine ⟨σ, hσ, hι, Equiv.ext fun u => ?_⟩
  have := congrArg (fun F : GramVertex A ≃ GramVertex A' =>
    (gramVertexEquiv A').symm (F (gramVertexEquiv A u))) hE
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
  exact this

/-- **Key correspondence** of Step 1: for a value list containing the entries of `Γ'`, the Gram
graphs with individualizations `ι`, `ι'` are isomorphic exactly when some Gram isomorphism `σ`
satisfies `ι' ∘ σ = ι`. -/
theorem gramGraph_iso_iff {vals : List ℚ} {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
    (hv' : ∀ i j, Γ' i j ∈ vals) (ι : Fin A → ℕ) (ι' : Fin A' → ℕ) :
    (∃ e, (gramGraph vals Γ ι).IsIso (gramGraph vals Γ' ι') e) ↔
      ∃ σ : Fin A ≃ Fin A', IsGramIso Γ Γ' σ ∧ ∀ i, ι' (σ i) = ι i := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨σ, hσ, hι, -⟩ := exists_eq_gramGraphEquiv_of_isIso hv' (e := e) he
    exact ⟨σ, hσ, hι⟩
  · rintro ⟨σ, hσ, hι⟩
    exact ⟨_, isIso_gramGraph_of_isGramIso hσ hι⟩

end Graph

/-! ### Individualization and the decision query -/

section Query

variable {A A' : ℕ}

/-- Individualization of the points of a list `P`: the point at (first) position `t` of `P` gets
the color `t + 1`, the points outside `P` get `0`. -/
def indivColor (P : List (Fin A)) (i : Fin A) : ℕ := if i ∈ P then P.idxOf i + 1 else 0

/-- Individualizing `P` in the source and `τ(P)` in the target (with the same colors), a
bijection `σ` respects the individualizations exactly when it agrees with `τ` on `P`. -/
theorem indivColor_symm_apply_iff (P : List (Fin A)) (σ τ : Fin A ≃ Fin A') :
    (∀ i, indivColor P (τ.symm (σ i)) = indivColor P i) ↔ ∀ i ∈ P, σ i = τ i := by
  constructor
  · intro h i hi
    have h1 := h i
    simp only [indivColor, ite_eq_left hi] at h1
    by_cases hm : τ.symm (σ i) ∈ P
    · rw [ite_eq_left hm] at h1
      exact (Equiv.symm_apply_eq τ).1 ((List.idxOf_inj hm).1 (by omega))
    · rw [ite_eq_right hm] at h1
      omega
  · intro h i
    by_cases hi : i ∈ P
    · rw [h i hi, Equiv.symm_apply_apply]
    · have hm : τ.symm (σ i) ∉ P := by
        intro hm
        have h2 := h _ hm
        rw [Equiv.apply_symm_apply] at h2
        rw [σ.injective h2] at hm
        exact hi hm
      simp only [indivColor, ite_eq_right hi, ite_eq_right hm]

/-- Some Gram isomorphism agrees with `τ` on the points of `P`. -/
def GramExtends (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ) (P : List (Fin A))
    (τ : Fin A ≃ Fin A') : Prop :=
  ∃ σ, IsGramIso Γ Γ' σ ∧ ∀ i ∈ P, σ i = τ i

variable {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}

/-- `GramExtends` only depends on the points of the list, and is antitone in them. -/
theorem GramExtends.mono {P P' : List (Fin A)} {τ : Fin A ≃ Fin A'} (h : ∀ i ∈ P, i ∈ P')
    (hP' : GramExtends Γ Γ' P' τ) : GramExtends Γ Γ' P τ := by
  obtain ⟨σ, hσ, hστ⟩ := hP'
  exact ⟨σ, hσ, fun i hi => hστ i (h i hi)⟩

/-- Without individualized points, `GramExtends` asks for a Gram isomorphism. -/
theorem gramExtends_nil_iff {τ : Fin A ≃ Fin A'} :
    GramExtends Γ Γ' [] τ ↔ ∃ σ, IsGramIso Γ Γ' σ := by
  simp [GramExtends]

/-- Agreeing with a Gram isomorphism on all points, `τ` is one. -/
theorem GramExtends.isGramIso {P : List (Fin A)} {τ : Fin A ≃ Fin A'} (hP : ∀ i, i ∈ P)
    (h : GramExtends Γ Γ' P τ) : IsGramIso Γ Γ' τ := by
  obtain ⟨σ, hσ, hστ⟩ := h
  have : σ = τ := Equiv.ext fun i => hστ i (hP i)
  rwa [← this]

variable (Γ Γ')

/-- The value list common to `Γ` and `Γ'`: their entries, without repetitions. -/
def gramVals : List ℚ :=
  (((List.finRange A).flatMap fun i => (List.finRange A).map (Γ i)) ++
    (List.finRange A').flatMap fun i => (List.finRange A').map (Γ' i)).dedup

/-- The entries of `Γ` are in the common value list. -/
theorem mem_gramVals_left (i j : Fin A) : Γ i j ∈ gramVals Γ Γ' := by
  simp only [gramVals, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  exact Or.inl ⟨i, j, rfl⟩

/-- The entries of `Γ'` are in the common value list. -/
theorem mem_gramVals_right (i j : Fin A') : Γ' i j ∈ gramVals Γ Γ' := by
  simp only [gramVals, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  exact Or.inr ⟨i, j, rfl⟩

end Query

section Decision

variable {A A' : ℕ}

/-- **The decision query**: one call of the oracle on the Gram graphs, with the points of `P`
individualized in `Γ` and their images under `τ` individualized in `Γ'`. -/
def gramQuery (O : GraphIsoOracle) (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ)
    (P : List (Fin A)) (τ : Fin A ≃ Fin A') : Bool :=
  O.run (gramGraph (gramVals Γ Γ') Γ (indivColor P))
    (gramGraph (gramVals Γ Γ') Γ' fun j => indivColor P (τ.symm j))

/-- The query answers yes exactly when some Gram isomorphism agrees with `τ` on `P`. -/
theorem gramQuery_iff (O : GraphIsoOracle) (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ)
    (P : List (Fin A)) (τ : Fin A ≃ Fin A') :
    gramQuery O Γ Γ' P τ = true ↔ GramExtends Γ Γ' P τ := by
  rw [gramQuery, O.run_iff _ _ (gramGraph_isSimple _ _ _) (gramGraph_isSimple _ _ _),
    gramGraph_iso_iff (mem_gramVals_right Γ Γ')]
  exact exists_congr fun σ => and_congr_right fun _ => indivColor_symm_apply_iff P σ τ

end Decision

/-! ### The individualization search -/

section Search

variable {A A' : ℕ}

/-- The candidates at the next level: the points not yet individualized. -/
def indivCandidates (P : List (Fin A)) : List (Fin A) := (List.finRange A).filter fun x => x ∉ P

/-- The candidates are the points not yet individualized. -/
theorem mem_indivCandidates {P : List (Fin A)} {x : Fin A} : x ∈ indivCandidates P ↔ x ∉ P := by
  simp [indivCandidates]

/-- At most `A` candidates per level. -/
theorem length_indivCandidates_le (P : List (Fin A)) : (indivCandidates P).length ≤ A :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

/-- The trial bijection at level `k` for the candidate `x`: `τ` after the transposition of `k`
and `x`, sending `k` to `τ x`. -/
def indivMove (τ : Fin A ≃ Fin A') (k x : Fin A) : Fin A ≃ Fin A' := (Equiv.swap k x).trans τ

/-- The trial bijection sends `k` to `τ x`. -/
theorem indivMove_apply_self (τ : Fin A ≃ Fin A') (k x : Fin A) : indivMove τ k x k = τ x := by
  simp [indivMove]

/-- The trial bijection agrees with `τ` away from `k` and `x`. -/
theorem indivMove_apply_of_ne (τ : Fin A ≃ Fin A') {k x i : Fin A} (hk : i ≠ k) (hx : i ≠ x) :
    indivMove τ k x i = τ i := by
  simp [indivMove, Equiv.swap_apply_of_ne_of_ne hk hx]

/-- **Successive individualization.** The points of `ks` are individualized one at a time, the
points of `P` being individualized already; at each level the candidate images are tried in
order and the first one accepted by the query `q` is kept. -/
def indivSearchLoop (q : List (Fin A) → (Fin A ≃ Fin A') → Bool) :
    List (Fin A) → List (Fin A) → (Fin A ≃ Fin A') → Option (Fin A ≃ Fin A')
  | _, [], τ => some τ
  | P, k :: ks, τ =>
    match (indivCandidates P).find? fun x => q (k :: P) (indivMove τ k x) with
    | none => none
    | some x => indivSearchLoop q (k :: P) ks (indivMove τ k x)

/-- The search, after testing the initial constraint `(P, τ)`. -/
def indivSearch (q : List (Fin A) → (Fin A ≃ Fin A') → Bool) (P ks : List (Fin A))
    (τ : Fin A ≃ Fin A') : Option (Fin A ≃ Fin A') :=
  if q P τ then indivSearchLoop q P ks τ else none

variable {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}
  {q : List (Fin A) → (Fin A ≃ Fin A') → Bool}

/-- The good candidate: if `σ` agrees with `τ` on `P` and `k ∉ P`, the candidate `τ⁻¹ (σ k)` is
available and the trial bijection still agrees with `σ` on `k :: P`. -/
theorem gramExtends_indivMove {P : List (Fin A)} {τ : Fin A ≃ Fin A'} {k : Fin A} (hk : k ∉ P)
    {σ : Fin A ≃ Fin A'} (hσ : IsGramIso Γ Γ' σ) (hστ : ∀ i ∈ P, σ i = τ i) :
    τ.symm (σ k) ∈ indivCandidates P ∧
      GramExtends Γ Γ' (k :: P) (indivMove τ k (τ.symm (σ k))) := by
  have hx : τ.symm (σ k) ∉ P := by
    intro hx
    have h1 := hστ _ hx
    rw [Equiv.apply_symm_apply] at h1
    rw [σ.injective h1] at hx
    exact hk hx
  refine ⟨mem_indivCandidates.2 hx, σ, hσ, fun i hi => ?_⟩
  rcases List.mem_cons.1 hi with rfl | hi
  · rw [indivMove_apply_self, Equiv.apply_symm_apply]
  · have hik : i ≠ k := fun h => hk (h ▸ hi)
    have hix : i ≠ τ.symm (σ k) := fun h => hx (h ▸ hi)
    rw [indivMove_apply_of_ne τ hik hix, hστ i hi]

/-- The remaining levels stay disjoint from the individualized points. -/
theorem disjoint_cons_of_nodup {k : Fin A} {ks P : List (Fin A)} (hdisj : ∀ k' ∈ k :: ks, k' ∉ P)
    (hnd : (k :: ks).Nodup) : ∀ k' ∈ ks, k' ∉ k :: P := by
  intro k' hk' hk'P
  rcases List.mem_cons.1 hk'P with rfl | hk'P
  · exact (List.nodup_cons.1 hnd).1 hk'
  · exact hdisj k' (List.mem_cons_of_mem _ hk') hk'P

/-- Soundness of the loop: a returned bijection agrees with a Gram isomorphism on all the
individualized points, and is unchanged on the initial points `P`. -/
theorem indivSearchLoop_sound (hq : ∀ P τ, q P τ = true ↔ GramExtends Γ Γ' P τ) :
    ∀ (ks P : List (Fin A)) (τ τ' : Fin A ≃ Fin A'), (∀ k ∈ ks, k ∉ P) → ks.Nodup →
      (ks = [] → GramExtends Γ Γ' P τ) → indivSearchLoop q P ks τ = some τ' →
        GramExtends Γ Γ' (ks ++ P) τ' ∧ ∀ i ∈ P, τ' i = τ i := by
  intro ks
  induction ks with
  | nil =>
    intro P τ τ' _ _ hP h
    simp only [indivSearchLoop, Option.some.injEq] at h
    subst h
    exact ⟨hP rfl, fun _ _ => rfl⟩
  | cons k ks ih =>
    intro P τ τ' hdisj hnd _ h
    have hkP : k ∉ P := hdisj k List.mem_cons_self
    rcases hfind : (indivCandidates P).find? (fun x => q (k :: P) (indivMove τ k x)) with _ | x
    · simp [indivSearchLoop, hfind] at h
    · simp only [indivSearchLoop, hfind] at h
      have hxP : x ∉ P := mem_indivCandidates.1 (List.mem_of_find?_eq_some hfind)
      have hq1 := List.find?_some hfind
      have hext := (hq _ _).1 hq1
      obtain ⟨h1, h2⟩ := ih (k :: P) _ τ' (disjoint_cons_of_nodup hdisj hnd)
        (List.nodup_cons.1 hnd).2 (fun _ => hext) h
      refine ⟨h1.mono fun i hi => ?_, fun i hi => ?_⟩
      · simp only [List.mem_append, List.mem_cons] at hi ⊢
        tauto
      · have hik : i ≠ k := fun h => hkP (h ▸ hi)
        have hix : i ≠ x := fun h => hxP (h ▸ hi)
        rw [h2 i (List.mem_cons_of_mem _ hi), indivMove_apply_of_ne τ hik hix]

/-- Completeness of the loop: if some Gram isomorphism agrees with `τ` on `P`, a bijection is
returned. -/
theorem indivSearchLoop_complete (hq : ∀ P τ, q P τ = true ↔ GramExtends Γ Γ' P τ) :
    ∀ (ks P : List (Fin A)) (τ : Fin A ≃ Fin A'), (∀ k ∈ ks, k ∉ P) → ks.Nodup →
      GramExtends Γ Γ' P τ → ∃ τ', indivSearchLoop q P ks τ = some τ' := by
  intro ks
  induction ks with
  | nil => intro P τ _ _ _; exact ⟨τ, rfl⟩
  | cons k ks ih =>
    intro P τ hdisj hnd hP
    have hkP : k ∉ P := hdisj k List.mem_cons_self
    obtain ⟨σ, hσ, hστ⟩ := hP
    obtain ⟨hmem, hext⟩ := gramExtends_indivMove hkP hσ hστ
    rcases hfind : (indivCandidates P).find? (fun x => q (k :: P) (indivMove τ k x)) with _ | x
    · rw [List.find?_eq_none] at hfind
      exact absurd ((hq _ _).2 hext) (hfind _ hmem)
    · simp only [indivSearchLoop, hfind]
      have hq1 := List.find?_some hfind
      exact ih (k :: P) _ (disjoint_cons_of_nodup hdisj hnd) (List.nodup_cons.1 hnd).2
        ((hq _ _).1 hq1)

/-- Soundness of the search: a returned bijection agrees with a Gram isomorphism on all the
individualized points, and with `τ` on `P`. -/
theorem indivSearch_sound (hq : ∀ P τ, q P τ = true ↔ GramExtends Γ Γ' P τ)
    {P ks : List (Fin A)} {τ τ' : Fin A ≃ Fin A'} (hdisj : ∀ k ∈ ks, k ∉ P) (hnd : ks.Nodup)
    (h : indivSearch q P ks τ = some τ') :
    GramExtends Γ Γ' (ks ++ P) τ' ∧ ∀ i ∈ P, τ' i = τ i := by
  unfold indivSearch at h
  by_cases hqP : q P τ = true
  · rw [ite_eq_left hqP] at h
    exact indivSearchLoop_sound hq ks P τ τ' hdisj hnd (fun _ => (hq P τ).1 hqP) h
  · rw [ite_eq_right hqP] at h
    exact absurd h (by simp)

/-- The search fails exactly when no Gram isomorphism agrees with `τ` on `P`. -/
theorem indivSearch_eq_none_iff (hq : ∀ P τ, q P τ = true ↔ GramExtends Γ Γ' P τ)
    {P ks : List (Fin A)} {τ : Fin A ≃ Fin A'} (hdisj : ∀ k ∈ ks, k ∉ P) (hnd : ks.Nodup) :
    indivSearch q P ks τ = none ↔ ¬GramExtends Γ Γ' P τ := by
  unfold indivSearch
  constructor
  · intro h hP
    obtain ⟨τ', hτ'⟩ := indivSearchLoop_complete hq ks P τ hdisj hnd hP
    rw [ite_eq_left ((hq P τ).2 hP), hτ'] at h
    exact absurd h (by simp)
  · intro hP
    rw [ite_eq_right fun h => hP ((hq P τ).1 h)]

/-! #### Counting the queries -/

/-- `List.find?` together with the number of evaluations of the predicate. -/
def findWithCount {α : Type*} (p : α → Bool) : List α → Option α × ℕ
  | [] => (none, 0)
  | a :: l => if p a then (some a, 1) else ((findWithCount p l).1, (findWithCount p l).2 + 1)

/-- `findWithCount` finds what `List.find?` finds. -/
theorem findWithCount_fst {α : Type*} (p : α → Bool) (l : List α) :
    (findWithCount p l).1 = l.find? p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [findWithCount, h, ih]

/-- `findWithCount` evaluates the predicate at most once per element. -/
theorem findWithCount_snd_le {α : Type*} (p : α → Bool) (l : List α) :
    (findWithCount p l).2 ≤ l.length := by
  induction l with
  | nil => simp [findWithCount]
  | cons a l ih => cases h : p a <;> simp [findWithCount, h, ih]

/-- `indivSearchLoop` instrumented with the number of queries it makes. -/
def indivSearchLoopCount (q : List (Fin A) → (Fin A ≃ Fin A') → Bool) :
    List (Fin A) → List (Fin A) → (Fin A ≃ Fin A') → Option (Fin A ≃ Fin A') × ℕ
  | _, [], τ => (some τ, 0)
  | P, k :: ks, τ =>
    match findWithCount (fun x => q (k :: P) (indivMove τ k x)) (indivCandidates P) with
    | (none, c) => (none, c)
    | (some x, c) =>
      ((indivSearchLoopCount q (k :: P) ks (indivMove τ k x)).1,
        c + (indivSearchLoopCount q (k :: P) ks (indivMove τ k x)).2)

/-- The instrumented loop returns the result of `indivSearchLoop`. -/
theorem indivSearchLoopCount_fst (q : List (Fin A) → (Fin A ≃ Fin A') → Bool) :
    ∀ (ks P : List (Fin A)) (τ : Fin A ≃ Fin A'),
      (indivSearchLoopCount q P ks τ).1 = indivSearchLoop q P ks τ := by
  intro ks
  induction ks with
  | nil => intro P τ; rfl
  | cons k ks ih =>
    intro P τ
    have hf := findWithCount_fst (fun x => q (k :: P) (indivMove τ k x)) (indivCandidates P)
    rw [indivSearchLoopCount, indivSearchLoop, ← hf]
    rcases findWithCount (fun x => q (k :: P) (indivMove τ k x)) (indivCandidates P) with
      ⟨_ | x, c⟩
    · rfl
    · exact ih _ _

/-- The loop makes at most `A` queries per level. -/
theorem indivSearchLoopCount_snd_le (q : List (Fin A) → (Fin A ≃ Fin A') → Bool) :
    ∀ (ks P : List (Fin A)) (τ : Fin A ≃ Fin A'),
      (indivSearchLoopCount q P ks τ).2 ≤ ks.length * A := by
  intro ks
  induction ks with
  | nil => intro P τ; simp [indivSearchLoopCount]
  | cons k ks ih =>
    intro P τ
    have hc := (findWithCount_snd_le (fun x => q (k :: P) (indivMove τ k x))
      (indivCandidates P)).trans (length_indivCandidates_le P)
    rw [indivSearchLoopCount, List.length_cons, add_one_mul]
    generalize findWithCount (fun x => q (k :: P) (indivMove τ k x)) (indivCandidates P) = r at hc
    rcases r with ⟨_ | x, c⟩
    · simp only at hc ⊢
      omega
    · simp only at hc ⊢
      have := ih (k :: P) (indivMove τ k x)
      omega

/-- `indivSearch` instrumented with the number of queries it makes. -/
def indivSearchCount (q : List (Fin A) → (Fin A ≃ Fin A') → Bool) (P ks : List (Fin A))
    (τ : Fin A ≃ Fin A') : Option (Fin A ≃ Fin A') × ℕ :=
  if q P τ then ((indivSearchLoopCount q P ks τ).1, (indivSearchLoopCount q P ks τ).2 + 1)
  else (none, 1)

/-- The instrumented search returns the result of `indivSearch`. -/
theorem indivSearchCount_fst (q : List (Fin A) → (Fin A ≃ Fin A') → Bool) (P ks : List (Fin A))
    (τ : Fin A ≃ Fin A') : (indivSearchCount q P ks τ).1 = indivSearch q P ks τ := by
  unfold indivSearchCount indivSearch
  split_ifs
  · exact indivSearchLoopCount_fst q ks P τ
  · rfl

/-- The search makes at most `A` queries per level, plus the initial test. -/
theorem indivSearchCount_snd_le (q : List (Fin A) → (Fin A ≃ Fin A') → Bool)
    (P ks : List (Fin A)) (τ : Fin A ≃ Fin A') :
    (indivSearchCount q P ks τ).2 ≤ ks.length * A + 1 := by
  unfold indivSearchCount
  split_ifs
  · exact Nat.add_le_add_right (indivSearchLoopCount_snd_le q ks P τ) 1
  · exact Nat.le_add_left 1 _

end Search

/-! ### A Gram isomorphism by successive individualization -/

section FindIso

variable {A A' : ℕ}

/-- **Representative search** (Step 1 of `Shell_D`). After checking `A = A'`, individualize the
points `0, 1, …, A − 1` one at a time, trying every candidate image and keeping one for which the
oracle still answers yes. -/
def findIso (O : GraphIsoOracle) (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ) :
    Option (Fin A ≃ Fin A') :=
  if h : A = A' then indivSearchLoop (gramQuery O Γ Γ') [] (List.finRange A) (finCongr h)
  else none

variable {O : GraphIsoOracle} {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}

/-- A returned bijection is a Gram isomorphism. -/
theorem isGramIso_of_findIso_eq_some {σ : Fin A ≃ Fin A'} (h : findIso O Γ Γ' = some σ) :
    IsGramIso Γ Γ' σ := by
  unfold findIso at h
  by_cases hA : A = A'
  · rw [dite_eq_left hA] at h
    -- with no level to search (`A = 0`), every bijection is a Gram isomorphism
    have hstart : List.finRange A = [] → GramExtends Γ Γ' [] (finCongr hA) := by
      intro hnil
      have hA0 : A = 0 := by simpa using congrArg List.length hnil
      exact ⟨finCongr hA, fun i _ => absurd i.2 (by omega), fun i hi => by simp at hi⟩
    obtain ⟨h1, -⟩ := indivSearchLoop_sound (gramQuery_iff O Γ Γ') _ [] _ σ (by simp)
      (List.nodup_finRange A) hstart h
    exact h1.isGramIso fun i => by simp
  · rw [dite_eq_right hA] at h
    exact absurd h (by simp)

/-- `findIso` fails exactly when there is no Gram isomorphism. -/
theorem findIso_eq_none_iff : findIso O Γ Γ' = none ↔ ∀ σ, ¬IsGramIso Γ Γ' σ := by
  constructor
  · intro h σ hσ
    have hA : A = A' := Fin.equiv_iff_eq.1 ⟨σ⟩
    unfold findIso at h
    rw [dite_eq_left hA] at h
    obtain ⟨τ', hτ'⟩ := indivSearchLoop_complete (gramQuery_iff O Γ Γ') _ [] (finCongr hA)
      (by simp) (List.nodup_finRange A) ⟨σ, hσ, by simp⟩
    rw [hτ'] at h
    exact absurd h (by simp)
  · intro h
    rcases hf : findIso O Γ Γ' with _ | σ
    · rfl
    · exact absurd (isGramIso_of_findIso_eq_some hf) (h σ)

/-- `findIso` succeeds exactly when there is a Gram isomorphism. -/
theorem findIso_isSome_iff : (findIso O Γ Γ').isSome ↔ ∃ σ, IsGramIso Γ Γ' σ := by
  rw [← not_iff_not, Option.not_isSome_iff_eq_none, findIso_eq_none_iff, not_exists]

variable (O Γ Γ')

/-- `findIso` instrumented with the number of oracle calls. -/
def findIsoCount : Option (Fin A ≃ Fin A') × ℕ :=
  if h : A = A' then indivSearchLoopCount (gramQuery O Γ Γ') [] (List.finRange A) (finCongr h)
  else (none, 0)

/-- The instrumented run returns the result of `findIso`. -/
theorem findIsoCount_fst : (findIsoCount O Γ Γ').1 = findIso O Γ Γ' := by
  unfold findIsoCount findIso
  split_ifs
  · exact indivSearchLoopCount_fst _ _ _ _
  · rfl

/-- **Oracle calls of `findIso`**: at most `A²`. -/
theorem findIsoCount_snd_le : (findIsoCount O Γ Γ').2 ≤ A * A := by
  unfold findIsoCount
  split_ifs
  · simpa using indivSearchLoopCount_snd_le (gramQuery O Γ Γ') (List.finRange A) [] _
  · exact Nat.zero_le _

/-- Unequal sizes are rejected first, without oracle calls. -/
theorem findIsoCount_of_ne (h : A ≠ A') : findIsoCount O Γ Γ' = (none, 0) := by
  unfold findIsoCount
  rw [dite_eq_right h]

end FindIso

/-! ### Generators of the automorphism group along the point-stabilizer chain -/

section AutGens

variable {A : ℕ}

/-- The points `0, …, i`. -/
def levelUpTo (i : Fin A) : List (Fin A) := (List.finRange A).filter fun t => t ≤ i

/-- The points after `i`. -/
def levelAbove (i : Fin A) : List (Fin A) := (List.finRange A).filter fun t => i < t

/-- Membership in `levelUpTo`. -/
theorem mem_levelUpTo {i t : Fin A} : t ∈ levelUpTo i ↔ t ≤ i := by simp [levelUpTo]

/-- Membership in `levelAbove`. -/
theorem mem_levelAbove {i t : Fin A} : t ∈ levelAbove i ↔ i < t := by simp [levelAbove]

/-- The levels above `i` are not among the points up to `i`. -/
theorem disjoint_levelAbove_levelUpTo (i : Fin A) : ∀ k ∈ levelAbove i, k ∉ levelUpTo i := by
  intro k hk hk'
  exact absurd (mem_levelUpTo.1 hk') (not_le.2 (mem_levelAbove.1 hk))

/-- The levels above `i` are listed once each. -/
theorem nodup_levelAbove (i : Fin A) : (levelAbove i).Nodup :=
  (List.nodup_finRange A).filter _

/-- The coset representative for level `i` and image `j`: a Gram automorphism fixing
`0, …, i − 1` and sending `i` to `j` (for `i ≤ j`), found by the individualization search, or
`none` when there is none. -/
def autRep (O : GraphIsoOracle) (Γ : Fin A → Fin A → ℚ) (i j : Fin A) :
    Option (Equiv.Perm (Fin A)) :=
  indivSearch (gramQuery O Γ Γ) (levelUpTo i) (levelAbove i) (Equiv.swap i j)

/-- **Generators of `Aut Γ`**: for each level `i` of the point-stabilizer chain and each image
`j ≥ i`, the representative found by the search (when one exists). -/
def autGens (O : GraphIsoOracle) (Γ : Fin A → Fin A → ℚ) : List (Equiv.Perm (Fin A)) :=
  (List.finRange A).flatMap fun i =>
    ((List.finRange A).filter fun j => i ≤ j).filterMap (autRep O Γ i)

variable {O : GraphIsoOracle} {Γ : Fin A → Fin A → ℚ}

/-- A representative is an automorphism fixing `0, …, i − 1` and sending `i` to `j`. -/
theorem autRep_spec {i j : Fin A} (hij : i ≤ j) {g : Equiv.Perm (Fin A)}
    (h : autRep O Γ i j = some g) : g ∈ gramAut Γ ∧ (∀ t, t < i → g t = t) ∧ g i = j := by
  obtain ⟨h1, h2⟩ := indivSearch_sound (gramQuery_iff O Γ Γ)
    (disjoint_levelAbove_levelUpTo i) (nodup_levelAbove i) h
  refine ⟨h1.isGramIso fun t => ?_, fun t ht => ?_, ?_⟩
  · rw [List.mem_append, mem_levelAbove, mem_levelUpTo]
    exact (lt_or_ge i t)
  · rw [h2 t (mem_levelUpTo.2 ht.le)]
    exact Equiv.swap_apply_of_ne_of_ne (ne_of_lt ht) (ne_of_lt (lt_of_lt_of_le ht hij))
  · rw [h2 i (mem_levelUpTo.2 le_rfl), Equiv.swap_apply_left]

/-- If some automorphism fixes `0, …, i − 1` and sends `i` to `j`, a representative is found. -/
theorem exists_autRep_eq_some {i j : Fin A} (hij : i ≤ j) {g : Equiv.Perm (Fin A)}
    (hg : g ∈ gramAut Γ) (hfix : ∀ t, t < i → g t = t) (hgi : g i = j) :
    ∃ h, autRep O Γ i j = some h := by
  have hext : GramExtends Γ Γ (levelUpTo i) (Equiv.swap i j) := by
    refine ⟨g, hg, fun t ht => ?_⟩
    rcases lt_or_eq_of_le (mem_levelUpTo.1 ht) with ht | rfl
    · rw [hfix t ht,
        Equiv.swap_apply_of_ne_of_ne (ne_of_lt ht) (ne_of_lt (lt_of_lt_of_le ht hij))]
    · rw [hgi, Equiv.swap_apply_left]
  rcases hs : autRep O Γ i j with _ | h
  · exact absurd ((indivSearch_eq_none_iff (gramQuery_iff O Γ Γ)
      (disjoint_levelAbove_levelUpTo i) (nodup_levelAbove i)).1 hs) (not_not.2 hext)
  · exact ⟨h, rfl⟩

/-- The generators are the representatives found for the levels `i` and images `j ≥ i`. -/
theorem mem_autGens {g : Equiv.Perm (Fin A)} :
    g ∈ autGens O Γ ↔ ∃ i j, i ≤ j ∧ autRep O Γ i j = some g := by
  simp [autGens, List.mem_flatMap, List.mem_filterMap]

/-- The generators are Gram automorphisms. -/
theorem mem_gramAut_of_mem_autGens {g : Equiv.Perm (Fin A)} (hg : g ∈ autGens O Γ) :
    g ∈ gramAut Γ := by
  obtain ⟨i, j, hij, h⟩ := mem_autGens.1 hg
  exact (autRep_spec hij h).1

variable (O Γ)

/-- **The generators generate `Aut Γ`**: the union of the coset representatives along the
point-stabilizer chain generates the group. -/
theorem closure_autGens : Subgroup.closure {x | x ∈ autGens O Γ} = gramAut Γ := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    exact fun g hg => mem_gramAut_of_mem_autGens hg
  · -- sifting: an automorphism fixing all points `t` with `t + d < A` lies in the closure
    suffices H : ∀ d, ∀ g ∈ gramAut Γ, (∀ t : Fin A, (t : ℕ) + d < A → g t = t) →
        g ∈ Subgroup.closure {x | x ∈ autGens O Γ} from
      fun g hg => H A g hg fun t ht => by omega
    intro d
    induction d with
    | zero =>
      intro g _ hfix
      have : g = 1 := Equiv.ext fun t => hfix t (by omega)
      rw [this]
      exact Subgroup.one_mem _
    | succ d ih =>
      intro g hg hfix
      by_cases hd : d + 1 ≤ A
      · let i : Fin A := ⟨A - (d + 1), by omega⟩
        have hfix' : ∀ t, t < i → g t = t := fun t ht => hfix t (by
          have : (t : ℕ) < A - (d + 1) := ht
          omega)
        have hij : i ≤ g i := by
          by_contra hlt'
          have hlt := not_le.1 hlt'
          have h1 := hfix' _ hlt
          exact (ne_of_lt hlt) (g.injective h1)
        obtain ⟨h, hh⟩ := exists_autRep_eq_some (O := O) hij hg hfix' rfl
        obtain ⟨hhA, hhfix, hhi⟩ := autRep_spec hij hh
        have hmem : h ∈ autGens O Γ := mem_autGens.2 ⟨i, g i, hij, hh⟩
        have hrest : h⁻¹ * g ∈ Subgroup.closure {x | x ∈ autGens O Γ} := by
          refine ih _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hhA) hg) fun t ht => ?_
          rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
          rcases lt_or_eq_of_le (show t ≤ i from by
            show (t : ℕ) ≤ A - (d + 1)
            omega) with ht' | rfl
          · rw [hfix' t ht', hhfix t ht']
          · exact hhi.symm
        have : g = h * (h⁻¹ * g) := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure hmem) hrest
      · exact ih g hg fun t ht => by omega

/-- **At most `A²` generators.** -/
theorem length_autGens_le : (autGens O Γ).length ≤ A * A := by
  unfold autGens
  rw [List.length_flatMap]
  have h : ∀ x ∈ (List.finRange A).map fun i =>
      (((List.finRange A).filter fun j => i ≤ j).filterMap (autRep O Γ i)).length, x ≤ A := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (List.length_filterMap_le _ _).trans
      ((List.length_filter_le _ _).trans_eq List.length_finRange)
  simpa using List.sum_le_length_nsmul _ _ h

/-- At most `A` levels above `i`. -/
theorem length_levelAbove_le (i : Fin A) : (levelAbove i).length ≤ A :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

/-- `autRep` instrumented with the number of oracle calls. -/
def autRepCount (i j : Fin A) : Option (Equiv.Perm (Fin A)) × ℕ :=
  indivSearchCount (gramQuery O Γ Γ) (levelUpTo i) (levelAbove i) (Equiv.swap i j)

/-- The instrumented run returns the result of `autRep`. -/
theorem autRepCount_fst (i j : Fin A) : (autRepCount O Γ i j).1 = autRep O Γ i j :=
  indivSearchCount_fst _ _ _ _

/-- One representative search makes at most `A² + 1` oracle calls. -/
theorem autRepCount_snd_le (i j : Fin A) : (autRepCount O Γ i j).2 ≤ A * A + 1 :=
  (indivSearchCount_snd_le _ _ _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right A (length_levelAbove_le i)) 1)

/-- The number of oracle calls of `autGens`: those of its representative searches. -/
def autGensCalls : ℕ :=
  ((List.finRange A).flatMap fun i =>
    ((List.finRange A).filter fun j => i ≤ j).map fun j => (autRepCount O Γ i j).2).sum

/-- `autGens` consists of the results of the representative searches counted by
`autGensCalls`. -/
theorem autGens_eq_flatMap_autRepCount : autGens O Γ = (List.finRange A).flatMap fun i =>
    ((List.finRange A).filter fun j => i ≤ j).filterMap fun j => (autRepCount O Γ i j).1 := by
  simp only [autRepCount_fst]
  rfl

/-- **Oracle calls of `autGens`**: at most `A² (A² + 1)`. -/
theorem autGensCalls_le : autGensCalls O Γ ≤ A * A * (A * A + 1) := by
  unfold autGensCalls
  set L := (List.finRange A).flatMap fun i =>
    ((List.finRange A).filter fun j => i ≤ j).map fun j => (autRepCount O Γ i j).2 with hL
  have hlen : L.length ≤ A * A := by
    rw [hL, List.length_flatMap]
    have h : ∀ x ∈ (List.finRange A).map fun i =>
        (((List.finRange A).filter fun j => i ≤ j).map fun j => (autRepCount O Γ i j).2).length,
        x ≤ A := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    simpa using List.sum_le_length_nsmul _ _ h
  have hs := List.sum_le_length_nsmul L (A * A + 1) fun x hx => by
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact autRepCount_snd_le O Γ i j
  rw [smul_eq_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ hlen)

end AutGens

/-! ### The Gram-graph transporter -/

section Transporter

variable {A A' : ℕ}

/-- **The Gram-graph transporter** (Step 1 of `Shell_D`): a Gram isomorphism `σ` together with
generators `S` of `Aut Γ`, or `none` when there is no Gram isomorphism. -/
def gramTransporter (O : GraphIsoOracle) (Γ : Fin A → Fin A → ℚ) (Γ' : Fin A' → Fin A' → ℚ) :
    Option ((Fin A ≃ Fin A') × List (Equiv.Perm (Fin A))) :=
  (findIso O Γ Γ').map fun σ => (σ, autGens O Γ)

variable {O : GraphIsoOracle} {Γ : Fin A → Fin A → ℚ} {Γ' : Fin A' → Fin A' → ℚ}

/-- **The transporter is the coset `σ ∘ ⟨S⟩`**: the Gram isomorphisms are exactly the
compositions `σ ∘ g` with `g` in the group generated by `S`. -/
theorem isGramIso_iff_of_gramTransporter_eq_some {σ : Fin A ≃ Fin A'}
    {S : List (Equiv.Perm (Fin A))} (h : gramTransporter O Γ Γ' = some (σ, S))
    (τ : Fin A ≃ Fin A') :
    IsGramIso Γ Γ' τ ↔ ∃ g ∈ Subgroup.closure {x | x ∈ S}, τ = g.trans σ := by
  obtain ⟨σ₀, h0, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hσ := isGramIso_of_findIso_eq_some h0
  rw [closure_autGens]
  constructor
  · intro hτ
    refine ⟨τ.trans σ₀.symm, hτ.trans hσ.symm, ?_⟩
    ext i
    simp
  · rintro ⟨g, hg, rfl⟩
    exact (mem_gramAut.1 hg).trans hσ

/-- The returned bijection is a Gram isomorphism and the returned generators generate
`Aut Γ`. -/
theorem gramTransporter_eq_some_spec {σ : Fin A ≃ Fin A'} {S : List (Equiv.Perm (Fin A))}
    (h : gramTransporter O Γ Γ' = some (σ, S)) :
    IsGramIso Γ Γ' σ ∧ Subgroup.closure {x | x ∈ S} = gramAut Γ := by
  obtain ⟨σ₀, h0, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨isGramIso_of_findIso_eq_some h0, closure_autGens O Γ⟩

/-- The transporter is `none` exactly when there is no Gram isomorphism. -/
theorem gramTransporter_eq_none_iff :
    gramTransporter O Γ Γ' = none ↔ ∀ τ, ¬IsGramIso Γ Γ' τ := by
  rw [gramTransporter, Option.map_eq_none_iff]
  exact findIso_eq_none_iff

variable (O Γ Γ')

/-- The number of oracle calls of `gramTransporter`: those of `findIso` and, if it succeeds, those
of `autGens`. -/
def gramTransporterCalls : ℕ :=
  (findIsoCount O Γ Γ').2 + if (findIso O Γ Γ').isSome then autGensCalls O Γ else 0

/-- **Oracle calls of `gramTransporter`**: at most `A² (A² + 2)`. -/
theorem gramTransporterCalls_le : gramTransporterCalls O Γ Γ' ≤ A * A * (A * A + 2) := by
  unfold gramTransporterCalls
  have h1 := findIsoCount_snd_le O Γ Γ'
  have h2 := autGensCalls_le O Γ
  split_ifs <;> nlinarith

end Transporter

/-! ### Realization: the transporter of the realized point sets -/

section Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {b : Fin n → E} {b' : Fin n' → E}

omit [DecidableEq E] in
/-- Realizing a list without repetitions in a linearly independent family gives no
repetitions. -/
theorem nodup_map_realize (hli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) :
    (X.map (realize b)).Nodup :=
  hX.map (realize_injective hli)

/-- The realized points of a list are numbered by its positions. -/
theorem exists_equiv_realize {X : List (Vec n)} (hX : (X.map (realize b)).Nodup) :
    ∃ e : Fin X.length ≃ (X.map (realize b)).toFinset, ∀ i, (e i : E) = realize b X[i] := by
  have hmem : ∀ i : Fin X.length, realize b X[i] ∈ (X.map (realize b)).toFinset := fun i =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨X[i], List.getElem_mem _, rfl⟩)
  let f : Fin X.length → (X.map (realize b)).toFinset := fun i => ⟨realize b X[i], hmem i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h1 : realize b X[i] = realize b X[j] := congrArg Subtype.val hij
      have h2 : (X.map (realize b))[(i : ℕ)]'(by simp) =
          (X.map (realize b))[(j : ℕ)]'(by simp) := by
        rw [List.getElem_map, List.getElem_map]
        exact h1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hX).1 h2)
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      exact ⟨⟨i, hi⟩, rfl⟩
  exact ⟨Equiv.ofBijective f hf, fun i => rfl⟩

variable {X : List (Vec n)} {X' : List (Vec n')}
  {Γ : Fin X.length → Fin X.length → ℚ} {Γ' : Fin X'.length → Fin X'.length → ℚ}

omit [DecidableEq E] in
/-- For the Gram matrices of the lists, Gram isomorphisms are the index bijections preserving the
inner products of the realized points. -/
theorem isGramIso_iff_inner (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) (τ : Fin X.length ≃ Fin X'.length) :
    IsGramIso Γ Γ' τ ↔ ∀ i j,
      ⟪realize b' X'[τ i], realize b' X'[τ j]⟫ = ⟪realize b X[i], realize b X[j]⟫ := by
  simp only [IsGramIso, inner_realize hb, inner_realize hb', hΓ, hΓ', Rat.cast_inj]

/-- Gram isomorphisms of the Gram matrices correspond to the inner-product-preserving bijections
of the realized point sets, through the numberings by positions. -/
theorem isGramIso_iff_mem_gramIso (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) {eX : Fin X.length ≃ (X.map (realize b)).toFinset}
    (heX : ∀ i, (eX i : E) = realize b X[i])
    {eX' : Fin X'.length ≃ (X'.map (realize b')).toFinset}
    (heX' : ∀ i, (eX' i : E) = realize b' X'[i]) (τ : Fin X.length ≃ Fin X'.length) :
    IsGramIso Γ Γ' τ ↔ eX.symm.trans (τ.trans eX') ∈
      GramIso (X.map (realize b)).toFinset (X'.map (realize b')).toFinset := by
  rw [isGramIso_iff_inner hb hb' hΓ hΓ']
  constructor
  · intro h x y
    obtain ⟨i, rfl⟩ := eX.surjective x
    obtain ⟨j, rfl⟩ := eX.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, heX, heX']
    exact h i j
  · intro h i j
    have := h (eX i) (eX j)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, heX, heX'] at this
    exact this

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Realization of the Gram-graph transporter** (Step 1 of `Shell_D`), for point lists whose
realizations have no repetitions. If `gramTransporter` returns `(σ, S)`, the elements of
`Iso(X, X')` for the realized point sets are exactly the isometries extending the bijections
`X[i] ↦ X'[σ (g i)]` with `g ∈ ⟨S⟩`. -/
theorem mem_pointTransporter_iff_of_nodup_map (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hX : (X.map (realize b)).Nodup)
    (hX' : (X'.map (realize b')).Nodup) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) {O : GraphIsoOracle}
    {σ : Fin X.length ≃ Fin X'.length} {S : List (Equiv.Perm (Fin X.length))}
    (h : gramTransporter O Γ Γ' = some (σ, S))
    (u : SubIso (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))) :
    u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset ↔
      ∃ g ∈ Subgroup.closure {x | x ∈ S}, ∀ i, u (realize b X[i]) = realize b' X'[σ (g i)] := by
  obtain ⟨eX, heX⟩ := exists_equiv_realize hX
  obtain ⟨eX', heX'⟩ := exists_equiv_realize hX'
  constructor
  · intro hu
    obtain ⟨π, hπ, hπu⟩ := exists_gramIso_of_mem_pointTransporter hu
    obtain ⟨τ, hτdef⟩ : ∃ τ, τ = eX.trans (π.trans eX'.symm) := ⟨_, rfl⟩
    have hτ : ∀ i, realize b' X'[τ i] = u (realize b X[i]) := by
      intro i
      rw [← heX', ← heX, hτdef]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hπu (eX i)
    have hπτ : eX.symm.trans (τ.trans eX') = π := by
      ext x
      simp [hτdef]
    have hτG : IsGramIso Γ Γ' τ := by
      rw [isGramIso_iff_mem_gramIso hb hb' hΓ hΓ' heX heX', hπτ]
      exact hπ
    obtain ⟨g, hg, hgτ⟩ := (isGramIso_iff_of_gramTransporter_eq_some h τ).1 hτG
    refine ⟨g, hg, fun i => ?_⟩
    rw [← hτ, hgτ]
    rfl
  · rintro ⟨g, -, hg⟩
    have key : ∀ i, u (eX i) = eX' (σ (g i)) := fun i => by rw [heX, heX', hg]
    show ⇑u '' _ = _
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := eX.surjective ⟨x, hx⟩
      have hxi : x = eX i := (congrArg Subtype.val hi).symm
      rw [hxi, key]
      exact (eX' _).2
    · intro y hy
      obtain ⟨j, hj⟩ := eX'.surjective ⟨y, hy⟩
      refine ⟨eX (g.symm (σ.symm j)), (eX _).2, ?_⟩
      rw [key]
      simp [hj]

/-- **Every bijection `σ ∘ g` extends**, uniquely, to an element of `Iso(X, X')` (for point lists
whose realizations have no repetitions). -/
theorem existsUnique_mem_pointTransporter_of_nodup_map (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hX : (X.map (realize b)).Nodup)
    (hX' : (X'.map (realize b')).Nodup) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) {O : GraphIsoOracle}
    {σ : Fin X.length ≃ Fin X'.length} {S : List (Equiv.Perm (Fin X.length))}
    (h : gramTransporter O Γ Γ' = some (σ, S)) {g : Equiv.Perm (Fin X.length)}
    (hg : g ∈ Subgroup.closure {x | x ∈ S}) :
    ∃! u : SubIso (span ℝ ((X.map (realize b)).toFinset : Set E))
        (span ℝ ((X'.map (realize b')).toFinset : Set E)),
      u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset ∧
        ∀ i, u (realize b X[i]) = realize b' X'[σ (g i)] := by
  obtain ⟨eX, heX⟩ := exists_equiv_realize hX
  obtain ⟨eX', heX'⟩ := exists_equiv_realize hX'
  have hτ : IsGramIso Γ Γ' (g.trans σ) :=
    (isGramIso_iff_of_gramTransporter_eq_some h _).2 ⟨g, hg, rfl⟩
  have hπ := (isGramIso_iff_mem_gramIso hb hb' hΓ hΓ' heX heX' _).1 hτ
  obtain ⟨u, hu, hux⟩ := exists_mem_pointTransporter_of_gramIso hπ
  have hval : ∀ i, u (realize b X[i]) = realize b' X'[σ (g i)] := by
    intro i
    have := hux (eX i)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, heX, heX'] at this
    exact this
  refine ⟨u, ⟨hu, hval⟩, ?_⟩
  rintro v ⟨-, hv⟩
  apply SubIso.ext
  intro x hx
  have hagree : Set.EqOn v.toLinearMap u.toLinearMap
      ((X.map (realize b)).toFinset : Set E) := by
    intro y hy
    obtain ⟨i, hi⟩ := eX.surjective ⟨y, hy⟩
    have hyi : y = eX i := (congrArg Subtype.val hi).symm
    simp only [SubIso.coe_toLinearMap]
    rw [hyi, heX, hv i, hval i]
  exact LinearMap.eqOn_span' hagree hx

/-- The transporter of the realized point sets is empty exactly when `gramTransporter` fails (for
point lists whose realizations have no repetitions). -/
theorem gramTransporter_eq_none_iff_of_nodup_map (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hX : (X.map (realize b)).Nodup)
    (hX' : (X'.map (realize b')).Nodup) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) (O : GraphIsoOracle) :
    gramTransporter O Γ Γ' = none ↔
      pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅ := by
  obtain ⟨eX, heX⟩ := exists_equiv_realize hX
  obtain ⟨eX', heX'⟩ := exists_equiv_realize hX'
  rw [gramTransporter_eq_none_iff, ← Set.not_nonempty_iff_eq_empty,
    pointTransporter_nonempty_iff_gramIso]
  constructor
  · rintro hno ⟨π, hπ⟩
    apply hno (eX.trans (π.trans eX'.symm))
    rw [isGramIso_iff_mem_gramIso hb hb' hΓ hΓ' heX heX']
    convert hπ using 1
    ext x
    simp
  · intro hne τ hτ
    exact hne ⟨_, (isGramIso_iff_mem_gramIso hb hb' hΓ hΓ' heX heX' τ).1 hτ⟩

omit [FiniteDimensional ℝ E] in
/-- **Realization of the Gram-graph transporter** (Step 1 of `Shell_D`). For lists `X`, `X'` of
coordinate vectors without repetitions, with Gram matrices `Γ i j = form G X[i] X[j]` and
`Γ' i j = form G' X'[i] X'[j]`, realized in linearly independent families `b`, `b'` with Gram
matrices `G`, `G'`: if `gramTransporter` returns `(σ, S)`, the elements of `Iso(X, X')` for the
realized point sets are exactly the isometries extending the bijections `X[i] ↦ X'[σ (g i)]`
with `g ∈ ⟨S⟩`. -/
theorem mem_pointTransporter_iff_of_gramTransporter_eq_some
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hli : LinearIndependent ℝ b) (hli' : LinearIndependent ℝ b') (hX : X.Nodup)
    (hX' : X'.Nodup) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) {O : GraphIsoOracle}
    {σ : Fin X.length ≃ Fin X'.length} {S : List (Equiv.Perm (Fin X.length))}
    (h : gramTransporter O Γ Γ' = some (σ, S))
    (u : SubIso (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))) :
    u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset ↔
      ∃ g ∈ Subgroup.closure {x | x ∈ S}, ∀ i, u (realize b X[i]) = realize b' X'[σ (g i)] :=
  mem_pointTransporter_iff_of_nodup_map hb hb' (nodup_map_realize hli hX)
    (nodup_map_realize hli' hX') hΓ hΓ' h u

/-- **Every bijection `σ ∘ g` extends**, uniquely, to an element of `Iso(X, X')` (hypotheses as
in `mem_pointTransporter_iff_of_gramTransporter_eq_some`). -/
theorem existsUnique_mem_pointTransporter_of_gramTransporter_eq_some
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hli : LinearIndependent ℝ b) (hli' : LinearIndependent ℝ b') (hX : X.Nodup)
    (hX' : X'.Nodup) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) {O : GraphIsoOracle}
    {σ : Fin X.length ≃ Fin X'.length} {S : List (Equiv.Perm (Fin X.length))}
    (h : gramTransporter O Γ Γ' = some (σ, S)) {g : Equiv.Perm (Fin X.length)}
    (hg : g ∈ Subgroup.closure {x | x ∈ S}) :
    ∃! u : SubIso (span ℝ ((X.map (realize b)).toFinset : Set E))
        (span ℝ ((X'.map (realize b')).toFinset : Set E)),
      u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset ∧
        ∀ i, u (realize b X[i]) = realize b' X'[σ (g i)] :=
  existsUnique_mem_pointTransporter_of_nodup_map hb hb' (nodup_map_realize hli hX)
    (nodup_map_realize hli' hX') hΓ hΓ' h hg

/-- The transporter of the realized point sets is empty exactly when `gramTransporter` fails
(hypotheses as in `mem_pointTransporter_iff_of_gramTransporter_eq_some`). -/
theorem gramTransporter_eq_none_iff_pointTransporter_eq_empty
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hli : LinearIndependent ℝ b) (hli' : LinearIndependent ℝ b') (hX : X.Nodup)
    (hX' : X'.Nodup) (hΓ : ∀ i j, Γ i j = form G X[i] X[j])
    (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j]) (O : GraphIsoOracle) :
    gramTransporter O Γ Γ' = none ↔
      pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅ :=
  gramTransporter_eq_none_iff_of_nodup_map hb hb' (nodup_map_realize hli hX)
    (nodup_map_realize hli' hX') hΓ hΓ' O

end Realization

end SingleExponentialLIP.Algorithm
