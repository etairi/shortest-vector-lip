import ShortestVectorLIP.Algorithm.SW19.Branch
import ShortestVectorLIP.Algorithm.SW19.Classes

/-!
# [SW19, Lemma 12]: CL_Hyper, the step function (M9, F5)

The hypergraph canonization algorithm of [SW19] (arXiv:1806.07466v2, Lemma 12, pp. 13–17), one
recursion level, as a computable function of the procedures it calls (plan, D2):

`clHyper merge branches half minOrbit liftLabel ser N : IntFn N → HyperFn N → HyperFn N`.

It is parametric in the toolkit (stage F1: `merge`, `branches`, `half`, `minOrbit`, `liftLabel`)
and the serialization (stage F2: `ser`); its correctness is proved from their frozen
specifications alone (`Algorithm/SW19/CLHyperCorrect.lean`). The instance is `x = (K, A)` with
allowed labelings `D = Δρ` (`hyperEmb x = (K, A)`, plan F0 deviation 1).

## The algorithm (Lean conventions of `Algorithm/SW19/Basic.lean`)

* `K = ∅`: return `Δρ` (plan §6, E2: Lemma 12 has no base case for it).
* `|A| ≤ 1` (then `|K| ≤ 2` by Condition (A)): the iterated instance
  `CL_Int(Δ₁ρ₁, Label(S₁)↑V, Δ₂ρ₂, Label(S₂)↑V; Δρ)`, the hyperedge with `Sᵢ ∩ A = ∅` first
  (`hyperBaseList`; for `|K| = 1` the paper's `CL_Int(Δ₁ρ₁, Label(S₁)↑V; Δρ)`).
* `Δ` transitive on `A` (tested as `minOrbit D A = A`): split `Δρ` into the branches of the
  canonical half `A₁^Can = half D A`, canonize each branch recursively (instance unchanged), keep
  the answers of minimal canonical form `(K, A, Δρ)^{ρᵢ}` and merge them (`hyperTrans`).
* `Δ` intransitive on `A`: `A₁ = minOrbit D A` (a canonical orbit), `A₂ = A ∖ A₁`, bundles
  `K = K₁ ⊔ … ⊔ K_s` by `Sᵢ ∩ A₁` (`hyperBundles`), and (`hyperIntrans`)
  - `s = t`: recurse on `(K, A₁)`;
  - `s = 1`: recurse on `(K, A₂)`;
  - `1 < s < t`: `Θᵢτᵢ = CL_Hyper(Kᵢ, A₂, Δρ)`, `Rᵢ = Sⱼ ∩ A₁` for any `(Δⱼρⱼ, Sⱼ) ∈ Kᵢ`
    (`hyperBundleKey`), the ordered partition of `K^Hyper = {(Θᵢτᵢ, Rᵢ)}` by the canonical forms
    `(Kᵢ, A₂)^{τᵢ}` (`hyperBundleForm`), and the iterated instance
    `CL_Hyper((K₁^Hyper, A₁), …, (K_r^Hyper, A₁); Δρ)` (`hyperMixedInsts`).

The cases unfold by `clHyper_of_nil`, `clHyper_of_card_le_one`, `clHyper_of_trans`,
`clHyper_of_intrans`, `hyperIntrans_of_eq`, `hyperIntrans_of_one`, `hyperIntrans_of_mixed`.

## The requests of a step (for stages F7, F8, W4)

`hyperCalls … hyperF x D` lists the self-calls `(y, D')` of the step at `(x, D)` and
`hyperIntCalls … intF x D` its calls of CL_Int, in the order they are made. Later requests of an
iterated instance depend on earlier answers, hence on `hyperF` (`CLHyper.iterCalls`).
`clHyper_congr`: the step reads its arguments only at these requests (with `hyperCalls_congr`,
`hyperIntCalls_congr`: the lists themselves are then unchanged). This is the obligation `hguard`
of `fuelRec_eq_of_fix` (`Algorithm/SW19/Knot.lean`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLHyper

/-! ### Generic helpers -/

section IterCalls

variable {N : ℕ} {I : Type*}

/-- The requests `(x₁, D₁), …, (x_t, D_t)` of the iterated instance `iterCL f [x₁, …, x_t] D`:
`D₁ = D` and `D_{i+1} = f xᵢ Dᵢ`. -/
def iterCalls (f : I → LCoset N → LCoset N) : List I → LCoset N → List (I × LCoset N)
  | [], _ => []
  | x :: xs, D => (x, D) :: iterCalls f xs (f x D)

@[simp]
theorem iterCalls_nil (f : I → LCoset N → LCoset N) (D : LCoset N) : iterCalls f [] D = [] :=
  rfl

@[simp]
theorem iterCalls_cons (f : I → LCoset N → LCoset N) (x : I) (xs : List I) (D : LCoset N) :
    iterCalls f (x :: xs) D = (x, D) :: iterCalls f xs (f x D) :=
  rfl

/-- The instances of the requests of an iterated instance are its entries. -/
theorem map_fst_iterCalls (f : I → LCoset N → LCoset N) :
    ∀ (xs : List I) (D : LCoset N), (iterCalls f xs D).map Prod.fst = xs
  | [], _ => rfl
  | x :: xs, D => by rw [iterCalls_cons, List.map_cons, map_fst_iterCalls f xs]

/-- An iterated instance on `t` entries makes `t` requests. -/
theorem length_iterCalls (f : I → LCoset N → LCoset N) (xs : List I) (D : LCoset N) :
    (iterCalls f xs D).length = xs.length := by
  rw [← List.length_map (f := Prod.fst), map_fst_iterCalls]

theorem fst_mem_of_mem_iterCalls {f : I → LCoset N → LCoset N} {xs : List I} {D : LCoset N}
    {r : I × LCoset N} (hr : r ∈ iterCalls f xs D) : r.1 ∈ xs := by
  rw [← map_fst_iterCalls f xs D]
  exact List.mem_map_of_mem hr

/-- **The iterated instance reads `f` only at its requests** (and then makes the same requests). -/
theorem iterCL_congr {f f' : I → LCoset N → LCoset N} :
    ∀ {xs : List I} {D : LCoset N}, (∀ r ∈ iterCalls f xs D, f' r.1 r.2 = f r.1 r.2) →
      iterCL f' xs D = iterCL f xs D ∧ iterCalls f' xs D = iterCalls f xs D
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: xs, D, h => by
    have h₀ : f' x D = f x D := h (x, D) List.mem_cons_self
    have ih := iterCL_congr (xs := xs) (D := f x D) fun r hr => h r (List.mem_cons_of_mem _ hr)
    refine ⟨?_, ?_⟩
    · rw [iterCL_cons, iterCL_cons, h₀, ih.1]
    · rw [iterCalls_cons, iterCalls_cons, h₀, ih.2]

end IterCalls

section Congr

variable {α : Type*}

/-- An ordered partition depends on the key only through its values on the entries. -/
theorem ordClasses_congr {key key' : α → List ℕ} {l : List α} (h : ∀ x ∈ l, key' x = key x) :
    ordClasses key' l = ordClasses key l := by
  have hmap : l.map key' = l.map key := List.map_congr_left h
  have hfil : ∀ k : List ℕ, (l.filter fun x => decide (key' x = k)) =
      l.filter fun x => decide (key x = k) := fun k =>
    List.filter_congr fun x hx => by rw [h x hx]
  simp only [ordClasses, keyList, hmap, hfil]

end Congr

end CLHyper

open CLHyper

/-! ### The step function -/

section Step

variable {N : ℕ}

/-- The cosets of the base case `|A| ≤ 1`: `Δ₁ρ₁, Label(S₁)↑V, Δ₂ρ₂, Label(S₂)↑V`, the hyperedges
with `Sᵢ ∩ A = ∅` first (by Condition (A) there is at most one hyperedge of each kind). -/
def hyperBaseList (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N) (x : HyperInst N) :
    List (LCoset N) :=
  ((x.K.filter fun p => decide (p.2 ∩ x.A = ∅)) ++
      x.K.filter fun p => !decide (p.2 ∩ x.A = ∅)).flatMap fun p => [p.1, liftLabel p.2]

/-- The bundles `K = K₁ ⊔ … ⊔ K_s` of the intransitive case: hyperedges agreeing on `A₁`. -/
def hyperBundles (A₁ : Finset (Fin N)) (K : List (LCoset N × Finset (Fin N))) :
    List (List (LCoset N × Finset (Fin N))) :=
  bundles (fun p : LCoset N × Finset (Fin N) => p.2 ∩ A₁) K

/-- The common part `Rᵢ = Sⱼ ∩ A₁` of the hyperedges of a bundle (read off its first entry). -/
def hyperBundleKey (A₁ : Finset (Fin N)) : List (LCoset N × Finset (Fin N)) → Finset (Fin N)
  | [] => ∅
  | p :: _ => p.2 ∩ A₁

/-- The key of the ordered partition of the bundles: the canonical form `(Kᵢ, A₂)^{τᵢ}` of a
bundle under its canonical labeling `Θᵢτᵢ = CL_Hyper(Kᵢ, A₂, Δρ)`. -/
def hyperBundleForm (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N)
    (A₂ : Finset (Fin N)) (D : LCoset N) (b : List (LCoset N × Finset (Fin N))) : List ℕ :=
  cform ser (hyperEmb ⟨b, A₂⟩) (hyperF ⟨b, A₂⟩ D)

/-- The entry `(Θᵢτᵢ, Rᵢ)` of `K^Hyper` for a bundle `Kᵢ`. -/
def hyperBundleEntry (hyperF : HyperFn N) (A₁ A₂ : Finset (Fin N)) (D : LCoset N)
    (b : List (LCoset N × Finset (Fin N))) : LCoset N × Finset (Fin N) :=
  (hyperF ⟨b, A₂⟩ D, hyperBundleKey A₁ b)

/-- The instances `(K₁^Hyper, A₁), …, (K_r^Hyper, A₁)` of the case `1 < s < t`: the classes of the
ordered partition of the bundles by their canonical forms, each bundle replaced by its entry
`(Θᵢτᵢ, Rᵢ)`. -/
def hyperMixedInsts (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N)
    (A₁ A₂ : Finset (Fin N)) (bs : List (List (LCoset N × Finset (Fin N)))) (D : LCoset N) :
    List (HyperInst N) :=
  (ordClasses (hyperBundleForm ser hyperF A₂ D) bs).map fun cl =>
    ⟨cl.map (hyperBundleEntry hyperF A₁ A₂ D), A₁⟩

/-- **The intransitive case** for the partition `A = A₁ ⊔ A₂`: by the number `s` of bundles,
recurse on `(K, A₁)` (`s = t`), on `(K, A₂)` (`s = 1`), or on the bundles and then on the classes
of their entries (`1 < s < t`). -/
def hyperIntrans (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N)
    (A₁ A₂ : Finset (Fin N)) (x : HyperInst N) (D : LCoset N) : LCoset N :=
  if (hyperBundles A₁ x.K).length = x.K.length then hyperF ⟨x.K, A₁⟩ D
  else if (hyperBundles A₁ x.K).length = 1 then hyperF ⟨x.K, A₂⟩ D
  else iterCL hyperF (hyperMixedInsts ser hyperF A₁ A₂ (hyperBundles A₁ x.K) D) D

/-- **The transitive case**: canonize `(K, A)` on each branch of `Δρ` along the canonical half
`A₁^Can = half D A`, keep the answers of minimal canonical form `(K, A, Δρ)^{ρᵢ}`, merge them. -/
def hyperTrans (merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N)
    (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N) (x : HyperInst N) (D : LCoset N) :
    LCoset N :=
  merge (minSel (cform ser (HFObj.pair (hyperEmb x) D.1 D.2))
    ((branches D (half D x.A)).map (hyperF x)))

/-- **CL_Hyper** ([SW19, Lemma 12]), one recursion level: CL_Int is `intF`, the recursive calls go
to `hyperF`. Computable for computable arguments. -/
def clHyper (merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N)
    (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N) (ser : ∀ {N : ℕ}, HFObj N → List ℕ)
    (N : ℕ) (intF : IntFn N) (hyperF : HyperFn N) : HyperFn N := fun x D =>
  if x.K.isEmpty then D
  else if x.A.card ≤ 1 then iterCL intF (hyperBaseList liftLabel x) D
  else if minOrbit D x.A = x.A then hyperTrans merge branches half ser hyperF x D
  else hyperIntrans ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) x D

end Step

/-! ### The cases of the step -/

section Unfold

variable {N : ℕ} {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}
  {intF : IntFn N} {hyperF : HyperFn N} {x : HyperInst N} {D : LCoset N}

/-- The case `K = ∅` (E2). -/
theorem clHyper_of_nil (h : x.K = []) :
    clHyper merge branches half minOrbit liftLabel ser N intF hyperF x D = D := by
  dsimp only [clHyper]
  rw [ite_eq_left (List.isEmpty_iff.2 h)]

/-- The base case `|A| ≤ 1`. -/
theorem clHyper_of_card_le_one (h₁ : x.K ≠ []) (h₂ : x.A.card ≤ 1) :
    clHyper merge branches half minOrbit liftLabel ser N intF hyperF x D =
      iterCL intF (hyperBaseList liftLabel x) D := by
  have h₁' : ¬x.K.isEmpty = true := fun h => h₁ (List.isEmpty_iff.1 h)
  dsimp only [clHyper]
  rw [ite_eq_right h₁', ite_eq_left h₂]

/-- The transitive case. -/
theorem clHyper_of_trans (h₁ : x.K ≠ []) (h₂ : 2 ≤ x.A.card) (h₃ : minOrbit D x.A = x.A) :
    clHyper merge branches half minOrbit liftLabel ser N intF hyperF x D =
      hyperTrans merge branches half ser hyperF x D := by
  have h₁' : ¬x.K.isEmpty = true := fun h => h₁ (List.isEmpty_iff.1 h)
  have h₂' : ¬x.A.card ≤ 1 := by omega
  dsimp only [clHyper]
  rw [ite_eq_right h₁', ite_eq_right h₂', ite_eq_left h₃]

/-- The intransitive case. -/
theorem clHyper_of_intrans (h₁ : x.K ≠ []) (h₂ : 2 ≤ x.A.card) (h₃ : minOrbit D x.A ≠ x.A) :
    clHyper merge branches half minOrbit liftLabel ser N intF hyperF x D =
      hyperIntrans ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) x D := by
  have h₁' : ¬x.K.isEmpty = true := fun h => h₁ (List.isEmpty_iff.1 h)
  have h₂' : ¬x.A.card ≤ 1 := by omega
  dsimp only [clHyper]
  rw [ite_eq_right h₁', ite_eq_right h₂', ite_eq_right h₃]

/-- The intransitive case with `s = t`. -/
theorem hyperIntrans_of_eq {A₁ A₂ : Finset (Fin N)}
    (h : (hyperBundles A₁ x.K).length = x.K.length) :
    hyperIntrans ser hyperF A₁ A₂ x D = hyperF ⟨x.K, A₁⟩ D := by
  rw [hyperIntrans, ite_eq_left h]

/-- The intransitive case with `s = 1 < t`. -/
theorem hyperIntrans_of_one {A₁ A₂ : Finset (Fin N)}
    (h₁ : (hyperBundles A₁ x.K).length ≠ x.K.length) (h₂ : (hyperBundles A₁ x.K).length = 1) :
    hyperIntrans ser hyperF A₁ A₂ x D = hyperF ⟨x.K, A₂⟩ D := by
  rw [hyperIntrans, ite_eq_right h₁, ite_eq_left h₂]

/-- The intransitive case with `1 < s < t`. -/
theorem hyperIntrans_of_mixed {A₁ A₂ : Finset (Fin N)}
    (h₁ : (hyperBundles A₁ x.K).length ≠ x.K.length) (h₂ : (hyperBundles A₁ x.K).length ≠ 1) :
    hyperIntrans ser hyperF A₁ A₂ x D =
      iterCL hyperF (hyperMixedInsts ser hyperF A₁ A₂ (hyperBundles A₁ x.K) D) D := by
  rw [hyperIntrans, ite_eq_right h₁, ite_eq_right h₂]

end Unfold

/-! ### The requests of a step -/

section Calls

variable {N : ℕ}

/-- The self-calls of the intransitive case, in order. -/
def hyperIntransCalls (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (hyperF : HyperFn N)
    (A₁ A₂ : Finset (Fin N)) (x : HyperInst N) (D : LCoset N) : List (HyperInst N × LCoset N) :=
  if (hyperBundles A₁ x.K).length = x.K.length then [(⟨x.K, A₁⟩, D)]
  else if (hyperBundles A₁ x.K).length = 1 then [(⟨x.K, A₂⟩, D)]
  else (hyperBundles A₁ x.K).map (fun b => ((⟨b, A₂⟩ : HyperInst N), D)) ++
    iterCalls hyperF (hyperMixedInsts ser hyperF A₁ A₂ (hyperBundles A₁ x.K) D) D

/-- **The self-calls of CL_Hyper** at `(x, D)`, in order: none in the base cases, one per branch in
the transitive case, and in the intransitive case one (`s = t`, `s = 1`) or one per bundle followed
by the requests of the iterated instance on the classes (`1 < s < t`). -/
def hyperCalls (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
    (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
    (ser : ∀ {N : ℕ}, HFObj N → List ℕ) (N : ℕ) (hyperF : HyperFn N) (x : HyperInst N)
    (D : LCoset N) : List (HyperInst N × LCoset N) :=
  if x.K.isEmpty then []
  else if x.A.card ≤ 1 then []
  else if minOrbit D x.A = x.A then (branches D (half D x.A)).map fun c => (x, c)
  else hyperIntransCalls ser hyperF (minOrbit D x.A) (x.A \ minOrbit D x.A) x D

/-- **The calls of CL_Int** made by CL_Hyper at `(x, D)`: those of the iterated instance of the base
case `|A| ≤ 1`, none otherwise. -/
def hyperIntCalls (liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N) (N : ℕ) (intF : IntFn N)
    (x : HyperInst N) (D : LCoset N) : List (LCoset N × LCoset N) :=
  if x.K.isEmpty then []
  else if x.A.card ≤ 1 then iterCalls intF (hyperBaseList liftLabel x) D
  else []

end Calls

/-! ### The step reads only its requests -/

section Reads

variable {N : ℕ} {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {liftLabel : ∀ {N : ℕ}, Finset (Fin N) → LCoset N} {ser : ∀ {N : ℕ}, HFObj N → List ℕ}

/-- The instances of the case `1 < s < t` depend on the recursion only through the bundle calls. -/
theorem hyperMixedInsts_congr {hyperF hyperF' : HyperFn N} {A₁ A₂ : Finset (Fin N)}
    {bs : List (List (LCoset N × Finset (Fin N)))} {D : LCoset N}
    (h : ∀ b ∈ bs, hyperF' ⟨b, A₂⟩ D = hyperF ⟨b, A₂⟩ D) :
    hyperMixedInsts ser hyperF' A₁ A₂ bs D = hyperMixedInsts ser hyperF A₁ A₂ bs D := by
  have hkey : ∀ b ∈ bs, hyperBundleForm ser hyperF' A₂ D b = hyperBundleForm ser hyperF A₂ D b :=
    fun b hb => by rw [hyperBundleForm, hyperBundleForm, h b hb]
  rw [hyperMixedInsts, hyperMixedInsts, ordClasses_congr hkey]
  refine List.map_congr_left fun cl hcl => ?_
  have hent : cl.map (hyperBundleEntry hyperF' A₁ A₂ D) =
      cl.map (hyperBundleEntry hyperF A₁ A₂ D) :=
    List.map_congr_left fun b hb => by
      rw [hyperBundleEntry, hyperBundleEntry, h b (mem_of_mem_ordClasses hcl hb)]
  rw [hent]

/-- The intransitive case reads the recursion only at its requests, and then makes the same
requests. -/
theorem hyperIntrans_congr {hyperF hyperF' : HyperFn N} {A₁ A₂ : Finset (Fin N)}
    {x : HyperInst N} {D : LCoset N}
    (h : ∀ r ∈ hyperIntransCalls ser hyperF A₁ A₂ x D, hyperF' r.1 r.2 = hyperF r.1 r.2) :
    hyperIntrans ser hyperF' A₁ A₂ x D = hyperIntrans ser hyperF A₁ A₂ x D ∧
      hyperIntransCalls ser hyperF' A₁ A₂ x D = hyperIntransCalls ser hyperF A₁ A₂ x D := by
  unfold hyperIntransCalls at h
  unfold hyperIntrans hyperIntransCalls
  split_ifs at h ⊢ with h₁ h₂
  · exact ⟨h _ List.mem_cons_self, rfl⟩
  · exact ⟨h _ List.mem_cons_self, rfl⟩
  · have hb : ∀ b ∈ hyperBundles A₁ x.K, hyperF' ⟨b, A₂⟩ D = hyperF ⟨b, A₂⟩ D := fun b hb =>
      h (⟨b, A₂⟩, D) (List.mem_append_left _ (List.mem_map_of_mem hb))
    rw [hyperMixedInsts_congr hb]
    have hit := iterCL_congr fun r hr => h r (List.mem_append_right _ hr)
    exact ⟨hit.1, by rw [hit.2]⟩

/-- **CL_Hyper reads its arguments only at its requests** (`hyperIntCalls`, `hyperCalls`): the
obligation `hguard` of `fuelRec_eq_of_fix`. -/
theorem clHyper_congr {intF intF' : IntFn N} {hyperF hyperF' : HyperFn N} {x : HyperInst N}
    {D : LCoset N} (hi : ∀ r ∈ hyperIntCalls liftLabel N intF x D, intF' r.1 r.2 = intF r.1 r.2)
    (hh : ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D,
      hyperF' r.1 r.2 = hyperF r.1 r.2) :
    clHyper merge branches half minOrbit liftLabel ser N intF' hyperF' x D =
      clHyper merge branches half minOrbit liftLabel ser N intF hyperF x D := by
  unfold hyperIntCalls at hi
  unfold hyperCalls at hh
  unfold clHyper
  split_ifs at hi hh ⊢ with h₁ h₂ h₃
  · rfl
  · exact (iterCL_congr hi).1
  · unfold hyperTrans
    congr 2
    exact List.map_congr_left fun c hc => hh (x, c) (List.mem_map_of_mem hc)
  · exact (hyperIntrans_congr hh).1

/-- With the same answers at the requests, the step makes the same self-calls. -/
theorem hyperCalls_congr {hyperF hyperF' : HyperFn N} {x : HyperInst N} {D : LCoset N}
    (hh : ∀ r ∈ hyperCalls branches half minOrbit ser N hyperF x D,
      hyperF' r.1 r.2 = hyperF r.1 r.2) :
    hyperCalls branches half minOrbit ser N hyperF' x D =
      hyperCalls branches half minOrbit ser N hyperF x D := by
  unfold hyperCalls at hh ⊢
  split_ifs at hh ⊢ with h₁ h₂ h₃
  · rfl
  · rfl
  · rfl
  · exact (hyperIntrans_congr hh).2

/-- With the same answers at the requests, the step makes the same calls of CL_Int. -/
theorem hyperIntCalls_congr {intF intF' : IntFn N} {x : HyperInst N} {D : LCoset N}
    (hi : ∀ r ∈ hyperIntCalls liftLabel N intF x D, intF' r.1 r.2 = intF r.1 r.2) :
    hyperIntCalls liftLabel N intF' x D = hyperIntCalls liftLabel N intF x D := by
  unfold hyperIntCalls at hi ⊢
  split_ifs at hi ⊢ with h₁ h₂
  · rfl
  · exact (iterCL_congr hi).2
  · rfl

end Reads

end ShortestVectorLIP.Algorithm.SW19
