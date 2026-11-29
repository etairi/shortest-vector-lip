import ShortestVectorLIP.Algorithm.PermGroups

/-!
# Constructive membership by the Schreier–Sims algorithm

`schreierSimsOracle` is a `MembershipOracle` (`Algorithm/Oracles.lean`) implemented by computable
Level-F code with correctness proofs. It replaces, at Level F, the cited hypothesis "constructive
membership" of the formalization (`MembershipOracle`, [KL90, Secs. 3–4, 9], the Schreier–Sims
method): the specification is met by `SchreierSims.run`, and every returned program has length at
most `(3 (N + |S| + 1))³` (`SchreierSims.length_run_le`). The word-RAM implementation of this
oracle (`MembershipCode schreierSimsOracle`) is separate.

The algorithm is the iterative form of Sims's algorithm presented in [Knu91] (D. E. Knuth,
*Efficient representation of perm groups*, Combinatorica 1991; arXiv:math/9201304), Sections 1–3,
written in Mathlib's convention `(σ * τ) x = σ (τ x)`: Knuth's product `αβ` is `β * α` here. The
points are `0, …, N - 1`, and level `k < N` concerns Knuth's `Π(k)`, the permutations fixing every
point `> k` (`Fixes (k + 1)`). The definitions use no `Classical.choice`.

## Data (`State`)

* `prog`: one straight-line program over the input generators `S`, shared by all stored
  permutations; each stored permutation carries the index of its value in `prog`.
* `slot k j`: Knuth's `σ_{kj}`, a permutation of `Π(k)` mapping `k` to `j`, or empty. `Σ(k)` is
  the set of filled slots of level `k`, and `Γ(k) = prodSet slot (k + 1)` is the set of products
  `σ_k * σ_{k-1} * ⋯ * σ_0` with `σ_i ∈ Σ(i)` (`prodSet slot 0 = {1}`).
* `gens k`: the list `T(k)` of permutations of `Π(k)`.

## The algorithm

* `sift slot m π`, Knuth's membership test through the levels `m - 1, …, 0`: with `j = π k`,
  fail at an empty slot `σ_{kj}`, and otherwise continue with `σ_{kj}⁻¹ * π`. It returns the
  slots used, from level `0` up.
* `init S`: `prog = [gen 0, …, gen |S|]` (the last value is the identity, since out-of-range
  generators evaluate to `1`), `σ_{kk} = 1`, `T(N - 1) = S` with the indices `0, …, |S| - 1`,
  and every other slot and list empty.
* `findPair`: the first level `k`, then the first filled slot `σ` of level `k` by increasing `j`,
  then the first `τ ∈ T(k)` in list order, such that `τ * σ ∉ Γ(k)` (`findAt`).
* `step st k τ σ`: append `mul iτ iσ` (the value `π = τ * σ`); with `j = π k`, fill an empty
  slot `σ_{kj}` with `π`, or else append `inv iσ_{kj}` and the `mul` of the two new values, and
  add the residue `σ_{kj}⁻¹ * π` to `T(k - 1)`.
* `loop f`: at most `f` iterations, stopping when `findPair` finds nothing. `finalState S` runs it
  from `init S` with the fuel `fuel N = N³ + N² + 1`.
* `query S st g`: sift `g` through all levels; on success, `prog` followed by the instructions
  computing `σ_{N-1} * (⋯ * (σ_0 * 1))`, one `mul` per level, starting from the identity (index
  `|S|`) (`chain`). For `N = 0` there are no levels; the program `prog` then evaluates to `g`,
  since `1` is the only permutation of `Fin 0`.
* `run S g = query S (finalState S) g`.

## Proofs

* `sift_spec`, `sift_ne_none_iff`: a successful sift writes `π` as the product of the slots used;
  for `π` fixing every point `≥ m`, sifting through `m` levels succeeds iff `π ∈ prodSet slot m`.
* `Invariant S st`: stored indices evaluate to their permutations (`Stored`), the identity has
  index `|S|`, the slots are well formed (`SlotSpec`) with `σ_{kk} = 1` and `σ_{kj} ∈ ⟨T(k)⟩`,
  `T(k) ⊆ Π(k)`, `T(k) ⊆ ⟨T(k + 1)⟩` and `2^{|T(k)|} ≤ |⟨T(k)⟩|` for `k < N - 1`, and
  `T(N - 1) = S`. Stored permutations lie in `⟨S⟩` (`Stored.mem_closure`). The invariant holds
  initially (`invariant_init`) and is preserved by steps (`invariant_step`).
* Closure lemma (Knuth §2, `mul_mem_prodSet`): if `Γ(k - 1)` is closed under products and
  `τ * σ ∈ Γ(k)` for all `τ ∈ T(k)`, `σ ∈ Σ(k)`, then `⟨T(k)⟩ * Γ(k) ⊆ Γ(k)`. Knuth expands an
  element of `⟨T(k)⟩` as a product of elements of `T(k)`; here inverses are handled by
  `x⁻¹ = x ^ (orderOf x - 1)`. Hence (`prodSet_eq`), if no level `≤ k` has a violating pair, then
  `Γ(i) = ⟨T(i)⟩` for all `i ≤ k`, by induction from level `0`.
* Progress (`invariant_step`): in a step at level `k`, no lower level has a violating pair. If
  the slot `σ_{kj}` is filled, the residue `σ_{kj}⁻¹ * π` (whose sift fails) lies outside
  `Γ(k - 1) = ⟨T(k - 1)⟩`, so it at least doubles `|⟨T(k - 1)⟩|`. This case cannot occur at level
  `0` (the residue would fix every point, so it would lie in `prodSet slot 0 = {1}`), so the
  truncated `k - 1` is never used at `k = 0`. The potential (`potential`: the number of filled
  slots plus `Σ_k log₂ |⟨T(k)⟩|`) increases by at least `1` per step, and it is at most
  `N² + N · N²` (`potential_le`, by `log₂ |G| ≤ N²`).
* Termination: the loop takes at most `N³ + N²` steps (`steps_le`), hence at most `N³ + N² + 1`
  iterations (`iterations_le`), and it ends within the fuel at a state with no violating pair
  (`findPair_finalState`). There `Γ(N - 1) = ⟨T(N - 1)⟩ = ⟨S⟩` (`mem_prodSet_finalState_iff`).
* The specification: `eval_run` (a returned program evaluates to `g`, by `chain_spec`) and
  `run_eq_none_iff` (`none` exactly for `g ∉ ⟨S⟩`).

## Sizes, for the word-RAM implementation

* The step is an explicit state transformer (`step_of_none`, `step_of_some`), and the loop
  unfolds by `loop_succ_of_none`, `loop_succ_of_some` and `loop_succ_eq_next`. Every state
  `loop f (init S)` of the run satisfies the invariant (`invariant_loop_init`).
* `|T(k)| ≤ N²` for `k < N - 1` (`length_gens_le`, `length_gens_loop_le`), while `T(N - 1) = S`
  (`gens_loop_top`); the slots are empty outside `j ≤ k < N` (`slot_eq_none`,
  `slot_eq_none_of_lt`).
* A step appends at most `3` instructions (`length_prog_step_le`), so the shared program has
  length at most `|S| + 1 + 3 · steps ≤ |S| + 1 + 3 (N³ + N²)` (`length_prog_loop_le_steps`,
  `length_prog_finalState_le`), and a query appends `N` instructions (`length_query`).
-/

namespace ShortestVectorLIP.Algorithm

namespace SchreierSims

variable {N : ℕ}

/-! ### Points and levels -/

/-- The image of the point `i` under `π`; the points `i ≥ N` are fixed. -/
def app (π : Equiv.Perm (Fin N)) (i : ℕ) : ℕ :=
  if h : i < N then (π ⟨i, h⟩ : ℕ) else i

/-- `app` on a point of `Fin N`. -/
theorem app_of_lt (π : Equiv.Perm (Fin N)) {i : ℕ} (h : i < N) : app π i = π ⟨i, h⟩ :=
  dite_eq_left h

/-- `app` fixes the points outside `Fin N`. -/
theorem app_of_not_lt (π : Equiv.Perm (Fin N)) {i : ℕ} (h : ¬i < N) : app π i = i :=
  dite_eq_right h

/-- `app` maps the points of `Fin N` into `Fin N`. -/
theorem app_lt (π : Equiv.Perm (Fin N)) {i : ℕ} (h : i < N) : app π i < N := by
  rw [app_of_lt π h]
  exact (π ⟨i, h⟩).isLt

/-- The identity fixes every point. -/
@[simp] theorem app_one (i : ℕ) : app (1 : Equiv.Perm (Fin N)) i = i := by
  by_cases h : i < N
  · rw [app_of_lt _ h]
    rfl
  · rw [app_of_not_lt _ h]

/-- `π` fixes every point `≥ m`. Knuth's `Π(k)` is `Fixes (k + 1)`. -/
def Fixes (m : ℕ) (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin N, m ≤ (i : ℕ) → π i = i

/-- The identity fixes every point. -/
theorem fixes_one (m : ℕ) : Fixes m (1 : Equiv.Perm (Fin N)) := fun _ _ => rfl

/-- `Fixes m` is closed under products. -/
theorem Fixes.mul {m : ℕ} {a b : Equiv.Perm (Fin N)} (ha : Fixes m a) (hb : Fixes m b) :
    Fixes m (a * b) := fun i hi => by
  rw [Equiv.Perm.mul_apply, hb i hi, ha i hi]

/-- `Fixes m` is closed under inverses. -/
theorem Fixes.inv {m : ℕ} {a : Equiv.Perm (Fin N)} (ha : Fixes m a) : Fixes m a⁻¹ :=
  fun i hi => by rw [Equiv.Perm.inv_eq_iff_eq, ha i hi]

/-- `Fixes m` is monotone in `m`. -/
theorem Fixes.mono {m m' : ℕ} (h : m ≤ m') {a : Equiv.Perm (Fin N)} (ha : Fixes m a) :
    Fixes m' a := fun i hi => ha i (h.trans hi)

/-- A permutation fixing every point is the identity. -/
theorem eq_one_of_fixes_zero {a : Equiv.Perm (Fin N)} (ha : Fixes 0 a) : a = 1 :=
  Equiv.ext fun i => ha i (Nat.zero_le _)

/-- Every permutation fixes the points `≥ N`. -/
theorem fixes_of_le {m : ℕ} (h : N ≤ m) (a : Equiv.Perm (Fin N)) : Fixes m a :=
  fun i hi => absurd (i.isLt.trans_le (h.trans hi)) (lt_irrefl _)

/-- If `γ` fixes `m`, then `σ * γ` moves `m` as `σ` does. -/
theorem app_mul_of_fixes {m : ℕ} {γ : Equiv.Perm (Fin N)} (hγ : Fixes m γ)
    (σ : Equiv.Perm (Fin N)) : app (σ * γ) m = app σ m := by
  by_cases h : m < N
  · rw [app_of_lt _ h, app_of_lt _ h, Equiv.Perm.mul_apply, hγ ⟨m, h⟩ le_rfl]
  · rw [app_of_not_lt _ h, app_of_not_lt _ h]

/-- A permutation fixing every point `> k` maps `k` to a point `≤ k`. -/
theorem app_le_of_fixes {k : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : Fixes (k + 1) σ) :
    app σ k ≤ k := by
  by_cases hk : k < N
  · rw [app_of_lt σ hk]
    by_contra hlt
    rw [not_le] at hlt
    have hfix : σ ⟨k, hk⟩ = ⟨k, hk⟩ := σ.injective (hσ (σ ⟨k, hk⟩) hlt)
    rw [hfix] at hlt
    exact lt_irrefl k hlt
  · rw [app_of_not_lt σ hk]

/-- **The residue of a sifting step.** If `π` and `ρ` fix every point `> m` and move `m` to the
same point, then `ρ⁻¹ * π` fixes every point `≥ m`. -/
theorem fixes_inv_mul {m : ℕ} {π ρ : Equiv.Perm (Fin N)} (hπ : Fixes (m + 1) π)
    (hρ : Fixes (m + 1) ρ) (h : app ρ m = app π m) : Fixes m (ρ⁻¹ * π) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with hmi | hmi
  · have hm : m < N := by rw [hmi]; exact i.isLt
    have h' : π ⟨m, hm⟩ = ρ ⟨m, hm⟩ := by
      apply Fin.ext
      rw [← app_of_lt π hm, ← app_of_lt ρ hm, h]
    have hi' : i = ⟨m, hm⟩ := Fin.ext hmi.symm
    rw [hi', Equiv.Perm.mul_apply, h']
    exact Equiv.Perm.inv_eq_iff_eq.2 rfl
  · rw [Equiv.Perm.mul_apply, hπ i hmi, hρ.inv i hmi]

/-! ### Sifting -/

section Sift

variable (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ))

/-- **Sifting** `π` through the levels `m - 1, …, 0`: at level `k`, with `j = π k`, fail if the
slot `σ_{kj}` is empty, and otherwise continue with `σ_{kj}⁻¹ * π` at level `k - 1`. On success,
the slots used, from level `0` up to level `m - 1`. -/
def sift : ℕ → Equiv.Perm (Fin N) → Option (List (Equiv.Perm (Fin N) × ℕ))
  | 0, _ => some []
  | m + 1, π =>
    match slot m (app π m) with
    | none => none
    | some e => (sift m (e.1⁻¹ * π)).map fun l => l ++ [e]

/-- The products `σ_{m-1} * ⋯ * σ_0` of filled slots, one from each level `< m`: Knuth's
`Γ(m - 1)`, and `{1}` for `m = 0`. -/
def prodSet : ℕ → Set (Equiv.Perm (Fin N))
  | 0 => {1}
  | m + 1 => {π | ∃ j e, slot m j = some e ∧ ∃ γ ∈ prodSet m, π = e.1 * γ}

/-- The slots are well formed: a filled slot `(k, j)` has `k < N` and holds a permutation that
fixes every point `> k` and maps `k` to `j`. -/
def SlotSpec : Prop :=
  ∀ k j e, slot k j = some e → k < N ∧ Fixes (k + 1) e.1 ∧ app e.1 k = j

variable {slot}

/-- Sifting through no levels succeeds. -/
@[simp] theorem sift_zero (π : Equiv.Perm (Fin N)) : sift slot 0 π = some [] := rfl

/-- Sifting fails at an empty slot. -/
theorem sift_succ_of_none {m : ℕ} {π : Equiv.Perm (Fin N)} (h : slot m (app π m) = none) :
    sift slot (m + 1) π = none := by
  simp only [sift, h]

/-- Sifting continues past a filled slot. -/
theorem sift_succ_of_some {m : ℕ} {π : Equiv.Perm (Fin N)} {e : Equiv.Perm (Fin N) × ℕ}
    (h : slot m (app π m) = some e) :
    sift slot (m + 1) π = (sift slot m (e.1⁻¹ * π)).map fun l => l ++ [e] := by
  simp only [sift, h]

/-- Membership in `prodSet slot 0`. -/
theorem mem_prodSet_zero {π : Equiv.Perm (Fin N)} : π ∈ prodSet slot 0 ↔ π = 1 := Iff.rfl

/-- Membership in `prodSet slot (m + 1)`. -/
theorem mem_prodSet_succ {m : ℕ} {π : Equiv.Perm (Fin N)} :
    π ∈ prodSet slot (m + 1) ↔ ∃ j e, slot m j = some e ∧ ∃ γ ∈ prodSet slot m, π = e.1 * γ :=
  Iff.rfl

/-- A successful sift uses one slot per level. -/
theorem length_of_sift_eq_some :
    ∀ {m : ℕ} {π : Equiv.Perm (Fin N)} {l : List (Equiv.Perm (Fin N) × ℕ)},
      sift slot m π = some l → l.length = m
  | 0, _, _, h => by
    rw [sift_zero] at h
    cases h
    rfl
  | m + 1, π, l, h => by
    cases he : slot m (app π m) with
    | none => rw [sift_succ_of_none he] at h; cases h
    | some e =>
      rw [sift_succ_of_some he, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      rw [List.length_append, length_of_sift_eq_some hl', List.length_singleton]

/-- Products of slots fix every point at or above their number of levels. -/
theorem fixes_of_mem_prodSet (hs : SlotSpec slot) :
    ∀ {m : ℕ} {π : Equiv.Perm (Fin N)}, π ∈ prodSet slot m → Fixes m π
  | 0, _, h => by rw [mem_prodSet_zero.1 h]; exact fixes_one 0
  | m + 1, _, h => by
    obtain ⟨j, e, he, γ, hγ, rfl⟩ := mem_prodSet_succ.1 h
    exact (hs m j e he).2.1.mul ((fixes_of_mem_prodSet hs hγ).mono (Nat.le_succ m))

/-- **Correctness of a successful sift.** The slots used are filled slots, one per level, and
their product `σ_{m-1} * ⋯ * σ_0` is `π`. -/
theorem sift_spec (hs : SlotSpec slot) :
    ∀ {m : ℕ} {π : Equiv.Perm (Fin N)} {l : List (Equiv.Perm (Fin N) × ℕ)}, Fixes m π →
      sift slot m π = some l →
        l.length = m ∧ (∀ e ∈ l, ∃ k j, slot k j = some e) ∧ l.foldl (fun x e => e.1 * x) 1 = π
  | 0, π, l, hπ, h => by
    rw [sift_zero] at h
    cases h
    exact ⟨rfl, fun e he => by simp at he, (eq_one_of_fixes_zero hπ).symm⟩
  | m + 1, π, l, hπ, h => by
    cases he : slot m (app π m) with
    | none => rw [sift_succ_of_none he] at h; cases h
    | some e =>
      rw [sift_succ_of_some he, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      obtain ⟨-, hσ, hj⟩ := hs m _ e he
      obtain ⟨h1, h2, h3⟩ := sift_spec hs (fixes_inv_mul hπ hσ hj) hl'
      refine ⟨by rw [List.length_append, h1, List.length_singleton], fun x hx => ?_, ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [List.mem_singleton.1 hx]
          exact ⟨m, _, he⟩
      · simp only [List.foldl_append, h3, List.foldl_cons, List.foldl_nil, mul_inv_cancel_left]

/-- **The membership test** (Knuth §1): for `π` fixing every point `≥ m`, sifting through `m`
levels succeeds iff `π` is a product of slots, one from each level `< m`. -/
theorem sift_ne_none_iff (hs : SlotSpec slot) :
    ∀ {m : ℕ} {π : Equiv.Perm (Fin N)}, Fixes m π → (sift slot m π ≠ none ↔ π ∈ prodSet slot m)
  | 0, π, hπ => by
    rw [sift_zero, eq_one_of_fixes_zero hπ, mem_prodSet_zero]
    exact ⟨fun _ => rfl, fun _ => Option.some_ne_none _⟩
  | m + 1, π, hπ => by
    constructor
    · intro h
      cases he : slot m (app π m) with
      | none => exact absurd (sift_succ_of_none he) h
      | some e =>
        obtain ⟨-, hσ, hj⟩ := hs m _ e he
        have hres := fixes_inv_mul hπ hσ hj
        have h' : sift slot m (e.1⁻¹ * π) ≠ none := by
          intro h0
          apply h
          rw [sift_succ_of_some he, h0]
          rfl
        exact ⟨app π m, e, he, e.1⁻¹ * π, (sift_ne_none_iff hs hres).1 h',
          (mul_inv_cancel_left e.1 π).symm⟩
    · intro hmem
      obtain ⟨j, e, he, γ, hγ, rfl⟩ := mem_prodSet_succ.1 hmem
      obtain ⟨-, -, hj⟩ := hs m j e he
      have hγf := fixes_of_mem_prodSet hs hγ
      have happ : app (e.1 * γ) m = j := by rw [app_mul_of_fixes hγf, hj]
      rw [← happ] at he
      rw [sift_succ_of_some he, inv_mul_cancel_left, ne_eq, Option.map_eq_none_iff]
      exact (sift_ne_none_iff hs hγf).2 hγ

/-- The identity is a product of slots when the diagonal slots hold the identity. -/
theorem one_mem_prodSet {idx : ℕ} (hdiag : ∀ k < N, slot k k = some (1, idx)) :
    ∀ {m : ℕ}, m ≤ N → (1 : Equiv.Perm (Fin N)) ∈ prodSet slot m
  | 0, _ => mem_prodSet_zero.2 rfl
  | m + 1, hm =>
    mem_prodSet_succ.2 ⟨m, (1, idx), hdiag m hm, 1, one_mem_prodSet hdiag (by omega),
      (mul_one 1).symm⟩

/-- **Closure lemma** (Knuth §2). Suppose the products of the lower levels are closed under
multiplication, and `τ * σ ∈ Γ` for every `τ ∈ T` and every filled slot `σ` of level `m`. Then
`Γ` is closed under left multiplication by `⟨T⟩`. -/
theorem mul_mem_prodSet {T : List (Equiv.Perm (Fin N))} {m : ℕ}
    (hclosed : ∀ x ∈ prodSet slot m, ∀ y ∈ prodSet slot m, x * y ∈ prodSet slot m)
    (hpair : ∀ τ ∈ T, ∀ j e, slot m j = some e → τ * e.1 ∈ prodSet slot (m + 1))
    {x : Equiv.Perm (Fin N)} (hx : x ∈ Subgroup.closure {y | y ∈ T}) :
    ∀ y ∈ prodSet slot (m + 1), x * y ∈ prodSet slot (m + 1) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    intro y hy
    obtain ⟨j, e, he, γ, hγ, rfl⟩ := mem_prodSet_succ.1 hy
    obtain ⟨j', e', he', γ', hγ', h'⟩ := mem_prodSet_succ.1 (hpair x hx j e he)
    exact mem_prodSet_succ.2
      ⟨j', e', he', γ' * γ, hclosed _ hγ' _ hγ, by rw [← mul_assoc, h', mul_assoc]⟩
  | one => intro y hy; rwa [one_mul]
  | mul x x' _ _ hx hx' => intro y hy; rw [mul_assoc]; exact hx _ (hx' _ hy)
  | inv x _ hx =>
    have hpow : ∀ n : ℕ, ∀ y ∈ prodSet slot (m + 1), x ^ n * y ∈ prodSet slot (m + 1) := by
      intro n
      induction n with
      | zero => intro y hy; rwa [pow_zero, one_mul]
      | succ n ih => intro y hy; rw [pow_succ', mul_assoc]; exact hx _ (ih _ hy)
    have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rw [hinv]
    exact hpow _

end Sift

/-! ### The state and one step -/

/-- The state of the algorithm. -/
structure State (N : ℕ) where
  /-- The shared program over the input generators. -/
  prog : SLP
  /-- The slots: `slot k j` is `σ_{kj}` with the index of its value in `prog`, or `none`. -/
  slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)
  /-- The lists `T(k)`, each element with the index of its value in `prog`. -/
  gens : ℕ → List (Equiv.Perm (Fin N) × ℕ)

/-- The slot table with the slot `(k, j)` set to `v`. -/
def setSlot (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (k j : ℕ)
    (v : Option (Equiv.Perm (Fin N) × ℕ)) : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ) :=
  fun k' j' => if k' = k ∧ j' = j then v else slot k' j'

/-- The lists `T` with `x` appended to `T(k)`. -/
def addGen (gens : ℕ → List (Equiv.Perm (Fin N) × ℕ)) (k : ℕ) (x : Equiv.Perm (Fin N) × ℕ) :
    ℕ → List (Equiv.Perm (Fin N) × ℕ) :=
  fun k' => if k' = k then gens k ++ [x] else gens k'

/-- Unfolding `setSlot`. -/
theorem setSlot_apply (slot : ℕ → ℕ → Option (Equiv.Perm (Fin N) × ℕ)) (k j : ℕ)
    (v : Option (Equiv.Perm (Fin N) × ℕ)) (k' j' : ℕ) :
    setSlot slot k j v k' j' = if k' = k ∧ j' = j then v else slot k' j' := rfl

/-- Unfolding `addGen`. -/
theorem addGen_apply (gens : ℕ → List (Equiv.Perm (Fin N) × ℕ)) (k : ℕ)
    (x : Equiv.Perm (Fin N) × ℕ) (k' : ℕ) :
    addGen gens k x k' = if k' = k then gens k ++ [x] else gens k' := rfl

/-- `addGen` at the level it changes. -/
theorem addGen_self (gens : ℕ → List (Equiv.Perm (Fin N) × ℕ)) (k : ℕ)
    (x : Equiv.Perm (Fin N) × ℕ) : addGen gens k x k = gens k ++ [x] := by
  rw [addGen_apply, ite_eq_left rfl]

/-- `addGen` at the other levels. -/
theorem addGen_of_ne (gens : ℕ → List (Equiv.Perm (Fin N) × ℕ)) {k k' : ℕ}
    (x : Equiv.Perm (Fin N) × ℕ) (h : k' ≠ k) : addGen gens k x k' = gens k' := by
  rw [addGen_apply, ite_eq_right h]

/-- The first pair at level `k` whose product is not in `Γ(k)`: slots `σ` by increasing `j`,
and for each, `τ ∈ T(k)` in list order. -/
def findAt (st : State N) (k : ℕ) :
    Option ((Equiv.Perm (Fin N) × ℕ) × (Equiv.Perm (Fin N) × ℕ)) :=
  (List.range N).findSome? fun j =>
    match st.slot k j with
    | none => none
    | some σ =>
      (st.gens k).findSome? fun τ =>
        match sift st.slot (k + 1) (τ.1 * σ.1) with
        | none => some (τ, σ)
        | some _ => none

/-- The first level with a pair whose product is not in `Γ`, with that pair (levels in
increasing order). -/
def findPair (st : State N) :
    Option (ℕ × (Equiv.Perm (Fin N) × ℕ) × (Equiv.Perm (Fin N) × ℕ)) :=
  (List.range N).findSome? fun k => (findAt st k).map fun p => (k, p)

/-- **One step**, for the pair `(τ, σ)` found at level `k`: with `π = τ * σ` and `j = π k`,
append `mul iτ iσ` (the value `π`). If the slot `σ_{kj}` is empty, fill it with `π`. Otherwise
append `inv iσ_{kj}` and the `mul` of the two new values (the value `σ_{kj}⁻¹ * π`), and add
`σ_{kj}⁻¹ * π` to `T(k - 1)`. -/
def step (st : State N) (k : ℕ) (τ σ : Equiv.Perm (Fin N) × ℕ) : State N :=
  match st.slot k (app (τ.1 * σ.1) k) with
  | none =>
    { prog := st.prog ++ [SLPInstr.mul τ.2 σ.2]
      slot := setSlot st.slot k (app (τ.1 * σ.1) k) (some (τ.1 * σ.1, st.prog.length))
      gens := st.gens }
  | some ρ =>
    { prog := st.prog ++ [SLPInstr.mul τ.2 σ.2, SLPInstr.inv ρ.2,
        SLPInstr.mul (st.prog.length + 1) st.prog.length]
      slot := st.slot
      gens := addGen st.gens (k - 1) (ρ.1⁻¹ * (τ.1 * σ.1), st.prog.length + 2) }

/-- **`step` when the slot is empty**, as an explicit state. -/
theorem step_of_none {st : State N} {k : ℕ} {τ σ : Equiv.Perm (Fin N) × ℕ}
    (h : st.slot k (app (τ.1 * σ.1) k) = none) :
    step st k τ σ =
      { prog := st.prog ++ [SLPInstr.mul τ.2 σ.2]
        slot := setSlot st.slot k (app (τ.1 * σ.1) k) (some (τ.1 * σ.1, st.prog.length))
        gens := st.gens } := by
  simp only [step, h]

/-- **`step` when the slot is filled**, as an explicit state. -/
theorem step_of_some {st : State N} {k : ℕ} {τ σ ρ : Equiv.Perm (Fin N) × ℕ}
    (h : st.slot k (app (τ.1 * σ.1) k) = some ρ) :
    step st k τ σ =
      { prog := st.prog ++ [SLPInstr.mul τ.2 σ.2, SLPInstr.inv ρ.2,
          SLPInstr.mul (st.prog.length + 1) st.prog.length]
        slot := st.slot
        gens := addGen st.gens (k - 1) (ρ.1⁻¹ * (τ.1 * σ.1), st.prog.length + 2) } := by
  simp only [step, h]

/-- A step appends at most three instructions. -/
theorem length_prog_step_le (st : State N) (k : ℕ) (τ σ : Equiv.Perm (Fin N) × ℕ) :
    (step st k τ σ).prog.length ≤ st.prog.length + 3 := by
  cases h : st.slot k (app (τ.1 * σ.1) k) with
  | none => rw [step_of_none h]; simp
  | some ρ => rw [step_of_some h]; simp

/-! ### The loop -/

/-- **The loop**, with fuel: stop when no pair is found, and otherwise take a step. -/
def loop : ℕ → State N → State N
  | 0, st => st
  | f + 1, st =>
    match findPair st with
    | none => st
    | some (k, τ, σ) => loop f (step st k τ σ)

/-- The number of steps taken by `loop`. -/
def steps : ℕ → State N → ℕ
  | 0, _ => 0
  | f + 1, st =>
    match findPair st with
    | none => 0
    | some (k, τ, σ) => steps f (step st k τ σ) + 1

/-- The number of iterations of `loop`, that is, of evaluations of `findPair`: one per step,
and a last one finding no pair if the fuel lasts. -/
def iterations : ℕ → State N → ℕ
  | 0, _ => 0
  | f + 1, st =>
    match findPair st with
    | none => 1
    | some (k, τ, σ) => iterations f (step st k τ σ) + 1

/-- One iteration of the loop: a step if a pair is found, and nothing otherwise. -/
def next (st : State N) : State N :=
  match findPair st with
  | none => st
  | some (k, τ, σ) => step st k τ σ

/-- The loop without fuel. -/
@[simp] theorem loop_zero (st : State N) : loop 0 st = st := rfl

/-- **Unfolding the loop.** -/
theorem loop_succ (f : ℕ) (st : State N) :
    loop (f + 1) st =
      match findPair st with
      | none => st
      | some (k, τ, σ) => loop f (step st k τ σ) := rfl

/-- The loop stops when no pair is found. -/
theorem loop_succ_of_none {f : ℕ} {st : State N} (h : findPair st = none) :
    loop (f + 1) st = st := by
  simp only [loop, h]

/-- The loop continues after a step when a pair is found. -/
theorem loop_succ_of_some {f : ℕ} {st : State N} {k : ℕ} {τ σ : Equiv.Perm (Fin N) × ℕ}
    (h : findPair st = some (k, τ, σ)) : loop (f + 1) st = loop f (step st k τ σ) := by
  simp only [loop, h]

/-- No steps without fuel. -/
@[simp] theorem steps_zero (st : State N) : steps 0 st = 0 := rfl

/-- No steps when no pair is found. -/
theorem steps_succ_of_none {f : ℕ} {st : State N} (h : findPair st = none) :
    steps (f + 1) st = 0 := by
  simp only [steps, h]

/-- One more step when a pair is found. -/
theorem steps_succ_of_some {f : ℕ} {st : State N} {k : ℕ} {τ σ : Equiv.Perm (Fin N) × ℕ}
    (h : findPair st = some (k, τ, σ)) : steps (f + 1) st = steps f (step st k τ σ) + 1 := by
  simp only [steps, h]

/-- No iterations without fuel. -/
@[simp] theorem iterations_zero (st : State N) : iterations 0 st = 0 := rfl

/-- A last iteration when no pair is found. -/
theorem iterations_succ_of_none {f : ℕ} {st : State N} (h : findPair st = none) :
    iterations (f + 1) st = 1 := by
  simp only [iterations, h]

/-- One more iteration when a pair is found. -/
theorem iterations_succ_of_some {f : ℕ} {st : State N} {k : ℕ}
    {τ σ : Equiv.Perm (Fin N) × ℕ} (h : findPair st = some (k, τ, σ)) :
    iterations (f + 1) st = iterations f (step st k τ σ) + 1 := by
  simp only [iterations, h]

/-- `next` when no pair is found. -/
theorem next_of_none {st : State N} (h : findPair st = none) : next st = st := by
  simp only [next, h]

/-- `next` when a pair is found. -/
theorem next_of_some {st : State N} {k : ℕ} {τ σ : Equiv.Perm (Fin N) × ℕ}
    (h : findPair st = some (k, τ, σ)) : next st = step st k τ σ := by
  simp only [next, h]

/-- The loop iterates `next`. -/
theorem loop_eq_iterate : ∀ (f : ℕ) (st : State N), loop f st = next^[f] st
  | 0, _ => rfl
  | f + 1, st => by
    rw [Function.iterate_succ_apply]
    cases h : findPair st with
    | none =>
      rw [loop_succ_of_none h, next_of_none h]
      exact (Function.iterate_fixed (next_of_none h) f).symm
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [loop_succ_of_some h, next_of_some h, loop_eq_iterate f]

/-- The state after `f + 1` iterations is one iteration after the state after `f`. -/
theorem loop_succ_eq_next (f : ℕ) (st : State N) : loop (f + 1) st = next (loop f st) := by
  rw [loop_eq_iterate, loop_eq_iterate, Function.iterate_succ_apply']

/-- The loop appends at most three instructions per iteration. -/
theorem length_prog_loop_le : ∀ (f : ℕ) (st : State N),
    (loop f st).prog.length ≤ st.prog.length + 3 * f
  | 0, st => by rw [loop_zero]; omega
  | f + 1, st => by
    cases hp : findPair st with
    | none => rw [loop_succ_of_none hp]; omega
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [loop_succ_of_some hp]
      have h1 := length_prog_loop_le f (step st k τ σ)
      have h2 := length_prog_step_le st k τ σ
      omega

/-- The loop appends at most three instructions per step. -/
theorem length_prog_loop_le_steps : ∀ (f : ℕ) (st : State N),
    (loop f st).prog.length ≤ st.prog.length + 3 * steps f st
  | 0, st => by rw [loop_zero, steps_zero]; omega
  | f + 1, st => by
    cases hp : findPair st with
    | none => rw [loop_succ_of_none hp, steps_succ_of_none hp]; omega
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [loop_succ_of_some hp, steps_succ_of_some hp]
      have h1 := length_prog_loop_le_steps f (step st k τ σ)
      have h2 := length_prog_step_le st k τ σ
      omega

/-- The loop takes at most one step per unit of fuel. -/
theorem steps_le_fuel : ∀ (f : ℕ) (st : State N), steps f st ≤ f
  | 0, _ => le_rfl
  | f + 1, st => by
    cases hp : findPair st with
    | none => rw [steps_succ_of_none hp]; omega
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [steps_succ_of_some hp]
      have := steps_le_fuel f (step st k τ σ)
      omega

/-- The loop iterates once per step, plus at most once more. -/
theorem iterations_le_steps_add_one : ∀ (f : ℕ) (st : State N),
    iterations f st ≤ steps f st + 1
  | 0, _ => Nat.zero_le _
  | f + 1, st => by
    cases hp : findPair st with
    | none =>
      have h1 := iterations_succ_of_none (f := f) hp
      have h2 := steps_succ_of_none (f := f) hp
      omega
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [iterations_succ_of_some hp, steps_succ_of_some hp]
      have := iterations_le_steps_add_one f (step st k τ σ)
      omega

/-! ### Initialization, query and run -/

/-- The fuel `N³ + N² + 1`. -/
def fuel (N : ℕ) : ℕ := N ^ 3 + N ^ 2 + 1

/-- The input generators with their indices `0, …, |S| - 1`. -/
def topGens (S : List (Equiv.Perm (Fin N))) : List (Equiv.Perm (Fin N) × ℕ) :=
  (List.range S.length).map fun i => (S.getD i 1, i)

/-- **Initialization**: the program `gen 0, …, gen |S|` (the last value is the identity), the
slots `σ_{kk} = 1`, and `T(N - 1) = S`. -/
def init (S : List (Equiv.Perm (Fin N))) : State N where
  prog := (List.range (S.length + 1)).map SLPInstr.gen
  slot k j := if k < N ∧ j = k then some (1, S.length) else none
  gens k := if k = N - 1 then topGens S else []

/-- The initial program. -/
theorem init_prog (S : List (Equiv.Perm (Fin N))) :
    (init S).prog = (List.range (S.length + 1)).map SLPInstr.gen := rfl

/-- The initial slots. -/
theorem init_slot (S : List (Equiv.Perm (Fin N))) (k j : ℕ) :
    (init S).slot k j = if k < N ∧ j = k then some (1, S.length) else none := rfl

/-- The initial lists `T(k)`. -/
theorem init_gens (S : List (Equiv.Perm (Fin N))) (k : ℕ) :
    (init S).gens k = if k = N - 1 then topGens S else [] := rfl

/-- The initial program has `|S| + 1` instructions. -/
@[simp] theorem length_init_prog (S : List (Equiv.Perm (Fin N))) :
    (init S).prog.length = S.length + 1 := by
  rw [init_prog, List.length_map, List.length_range]

/-- The instructions computing `σ_t * (⋯ * (σ_0 * a))` from the indices `is` of
`σ_0, …, σ_t` and the index `r` of `a`; `L` is the index of the first new instruction. -/
def chain : ℕ → ℕ → List ℕ → SLP
  | _, _, [] => []
  | L, r, i :: is => SLPInstr.mul i r :: chain (L + 1) L is

/-- One instruction per index. -/
theorem length_chain : ∀ (L r : ℕ) (is : List ℕ), (chain L r is).length = is.length
  | _, _, [] => rfl
  | L, r, i :: is => by rw [chain, List.length_cons, length_chain, List.length_cons]

/-- **Query**: sift `g` from level `N - 1` down to `0`; on success, the shared program followed
by `σ_{N-1} * (⋯ * (σ_0 * 1))`, one `mul` per level, starting from the identity (index
`|S|`). -/
def query (S : List (Equiv.Perm (Fin N))) (st : State N) (g : Equiv.Perm (Fin N)) :
    Option SLP :=
  match sift st.slot N g with
  | none => none
  | some l => some (st.prog ++ chain st.prog.length S.length (l.map Prod.snd))

/-- The state after the loop. -/
def finalState (S : List (Equiv.Perm (Fin N))) : State N := loop (fuel N) (init S)

/-- **Constructive membership**: run the loop from the initial state and query `g`. -/
def run (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N)) : Option SLP :=
  query S (finalState S) g

/-- A query appends one instruction per level. -/
theorem length_query {S : List (Equiv.Perm (Fin N))} {st : State N} {g : Equiv.Perm (Fin N)}
    {p : SLP} (h : query S st g = some p) : p.length = st.prog.length + N := by
  unfold query at h
  cases hs : sift st.slot N g with
  | none => rw [hs] at h; cases h
  | some l =>
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    rw [List.length_append, length_chain, List.length_map, length_of_sift_eq_some hs]

/-! ### Searching: what a found pair, or its absence, means -/

/-- A search over `0, …, n - 1` that finds `b` finds it at the first index where `f` is
defined. -/
theorem findSome?_range_eq_some {β : Type*} {f : ℕ → Option β} {b : β} :
    ∀ {n : ℕ}, (List.range n).findSome? f = some b →
      ∃ k < n, f k = some b ∧ ∀ i < k, f i = none
  | 0, h => by simp at h
  | n + 1, h => by
    rw [List.range_succ, List.findSome?_append] at h
    cases h' : (List.range n).findSome? f with
    | some b' =>
      rw [h'] at h
      have hb : b' = b := by simpa using h
      subst hb
      obtain ⟨k, hk, hfk, hlow⟩ := findSome?_range_eq_some h'
      exact ⟨k, by omega, hfk, hlow⟩
    | none =>
      rw [h'] at h
      have hfn : f n = some b := by
        simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil] at h
        split at h <;> simp_all
      refine ⟨n, by omega, hfn, fun i hi => ?_⟩
      rw [List.findSome?_eq_none_iff] at h'
      exact h' i (List.mem_range.2 hi)

/-- A pair found at level `k`: `σ` is a filled slot of level `k`, `τ ∈ T(k)`, and the sift of
`τ * σ` fails. -/
theorem findAt_eq_some {st : State N} {k : ℕ} {τ σ : Equiv.Perm (Fin N) × ℕ}
    (h : findAt st k = some (τ, σ)) :
    (∃ j, st.slot k j = some σ) ∧ τ ∈ st.gens k ∧ sift st.slot (k + 1) (τ.1 * σ.1) = none := by
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some h
  cases hs : st.slot k j with
  | none => rw [hs] at hj; simp at hj
  | some σ' =>
    rw [hs] at hj
    simp only at hj
    obtain ⟨τ', hτ', hτ'eq⟩ := List.exists_of_findSome?_eq_some hj
    cases hsf : sift st.slot (k + 1) (τ'.1 * σ'.1) with
    | none =>
      rw [hsf] at hτ'eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hτ'eq
      obtain ⟨rfl, rfl⟩ := hτ'eq
      exact ⟨⟨j, hs⟩, hτ', hsf⟩
    | some _ => rw [hsf] at hτ'eq; simp at hτ'eq

/-- A pair found by `findPair`: the level, the pair there, and no pair at the lower levels. -/
theorem findPair_eq_some {st : State N} {k : ℕ} {τ σ : Equiv.Perm (Fin N) × ℕ}
    (h : findPair st = some (k, τ, σ)) :
    k < N ∧ findAt st k = some (τ, σ) ∧ ∀ i < k, findAt st i = none := by
  obtain ⟨k', hk', hfk', hlow⟩ := findSome?_range_eq_some h
  rw [Option.map_eq_some_iff] at hfk'
  obtain ⟨p, hp, hpeq⟩ := hfk'
  simp only [Prod.mk.injEq] at hpeq
  obtain ⟨rfl, rfl⟩ := hpeq
  refine ⟨hk', hp, fun i hi => ?_⟩
  have := hlow i hi
  rwa [Option.map_eq_none_iff] at this

/-- No pair found: no pair at any level. -/
theorem findPair_eq_none {st : State N} (h : findPair st = none) :
    ∀ k < N, findAt st k = none := by
  intro k hk
  rw [findPair, List.findSome?_eq_none_iff] at h
  have := h k (List.mem_range.2 hk)
  rwa [Option.map_eq_none_iff] at this

/-! ### The invariant -/

/-- The group `⟨T(k)⟩`. -/
def gensGroup (st : State N) (k : ℕ) : Subgroup (Equiv.Perm (Fin N)) :=
  Subgroup.closure {x | x ∈ (st.gens k).map Prod.fst}

/-- The permutation `e.1` is the value of `prog` with index `e.2`. -/
def Stored (S : List (Equiv.Perm (Fin N))) (prog : SLP) (e : Equiv.Perm (Fin N) × ℕ) : Prop :=
  e.2 < prog.length ∧ (SLP.values S prog).getD e.2 1 = e.1

/-- Appending instructions keeps stored values. -/
theorem Stored.append {S : List (Equiv.Perm (Fin N))} {prog : SLP}
    {e : Equiv.Perm (Fin N) × ℕ} (h : Stored S prog e) (q : SLP) : Stored S (prog ++ q) e :=
  ⟨by rw [List.length_append]; have := h.1; omega,
    by rw [SLP.getD_values_append S prog q h.1, h.2]⟩

/-- Stored values lie in the group generated by the input generators. -/
theorem Stored.mem_closure {S : List (Equiv.Perm (Fin N))} {prog : SLP}
    {e : Equiv.Perm (Fin N) × ℕ} (h : Stored S prog e) :
    e.1 ∈ Subgroup.closure {x | x ∈ S} := by
  rw [← h.2, ← SLP.eval_take S prog h.1]
  exact SLP.eval_mem_closure S _

/-- The value of an appended instruction. -/
theorem getD_values_concat (S : List (Equiv.Perm (Fin N))) (p : SLP) (ins : SLPInstr) :
    (SLP.values S (p ++ [ins])).getD p.length 1 = SLP.step S (SLP.values S p) ins := by
  rw [SLP.values_append, SLP.runFrom_cons, SLP.runFrom_nil,
    List.getD_append_right _ _ _ _ (SLP.length_values S p).le, SLP.length_values, Nat.sub_self,
    List.getD_cons_zero]

/-- An appended instruction stores its value. -/
theorem stored_concat {S : List (Equiv.Perm (Fin N))} {p : SLP} {ins : SLPInstr}
    {x : Equiv.Perm (Fin N)} {L : ℕ} (hL : p.length = L)
    (h : SLP.step S (SLP.values S p) ins = x) : Stored S (p ++ [ins]) (x, L) := by
  subst hL
  exact ⟨by simp, by rw [getD_values_concat, h]⟩

/-- **The invariant** of the loop, for the input generators `S`. -/
structure Invariant (S : List (Equiv.Perm (Fin N))) (st : State N) : Prop where
  /-- The identity has index `|S|`. -/
  one_stored : Stored S st.prog (1, S.length)
  /-- The slots are well formed. -/
  slot_spec : SlotSpec st.slot
  /-- `σ_{kj} ∈ ⟨T(k)⟩`. -/
  slot_mem : ∀ k j e, st.slot k j = some e → e.1 ∈ gensGroup st k
  /-- The slots are stored in `prog`. -/
  slot_stored : ∀ k j e, st.slot k j = some e → Stored S st.prog e
  /-- `σ_{kk} = 1`. -/
  slot_diag : ∀ k < N, st.slot k k = some (1, S.length)
  /-- `T(k) ⊆ Π(k)`. -/
  gens_fixes : ∀ k, ∀ x ∈ st.gens k, Fixes (k + 1) x.1
  /-- The lists `T(k)` are stored in `prog`. -/
  gens_stored : ∀ k, ∀ x ∈ st.gens k, Stored S st.prog x
  /-- `T(k) ⊆ ⟨T(k + 1)⟩` below the top level. -/
  gens_le : ∀ k, k + 1 < N → ∀ x ∈ st.gens k, x.1 ∈ gensGroup st (k + 1)
  /-- `T(N - 1) = S`. -/
  gens_top : st.gens (N - 1) = topGens S
  /-- Each element of `T(k)` below the top level at least doubled `⟨T(k)⟩`. -/
  gens_card : ∀ k, k + 1 < N → 2 ^ (st.gens k).length ≤ Nat.card (gensGroup st k)

/-- `⟨T(k)⟩ ≤ ⟨T(k + 1)⟩`. -/
theorem gensGroup_le {S : List (Equiv.Perm (Fin N))} {st : State N} (hinv : Invariant S st)
    {k : ℕ} (hk : k + 1 < N) : gensGroup st k ≤ gensGroup st (k + 1) := by
  rw [gensGroup, Subgroup.closure_le]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact hinv.gens_le k hk y hy

/-- No pair violating the closure condition at level `k`: `τ * σ ∈ Γ(k)` for every `τ ∈ T(k)`
and every filled slot `σ` of level `k`. -/
def PairsOK (st : State N) (k : ℕ) : Prop :=
  ∀ τ ∈ st.gens k, ∀ j e, st.slot k j = some e → τ.1 * e.1 ∈ prodSet st.slot (k + 1)

/-- No pair found at level `k` means no violating pair there. -/
theorem pairsOK_of_findAt {S : List (Equiv.Perm (Fin N))} {st : State N}
    (hinv : Invariant S st) {k : ℕ} (h : findAt st k = none) : PairsOK st k := by
  intro τ hτ j e he
  obtain ⟨hk, hσ, hj⟩ := hinv.slot_spec k j e he
  have hjN : j < N := hj ▸ app_lt e.1 hk
  rw [findAt, List.findSome?_eq_none_iff] at h
  have h1 := h j (List.mem_range.2 hjN)
  rw [he] at h1
  simp only [List.findSome?_eq_none_iff] at h1
  have h2 := h1 τ hτ
  have hfix : Fixes (k + 1) (τ.1 * e.1) := (hinv.gens_fixes k τ hτ).mul hσ
  rw [← sift_ne_none_iff hinv.slot_spec hfix]
  intro h0
  rw [h0] at h2
  exact absurd h2 (by simp)

/-- One level of the closure argument: if `Γ(k - 1)` is closed under products and contained in
`⟨T(k)⟩`, and level `k` has no violating pair, then `Γ(k) = ⟨T(k)⟩`. -/
theorem prodSet_succ_eq {S : List (Equiv.Perm (Fin N))} {st : State N} (hinv : Invariant S st)
    {k : ℕ} (hk : k < N) (hok : PairsOK st k)
    (hclosed : ∀ x ∈ prodSet st.slot k, ∀ y ∈ prodSet st.slot k, x * y ∈ prodSet st.slot k)
    (hle : ∀ x ∈ prodSet st.slot k, x ∈ gensGroup st k) :
    ∀ x, x ∈ prodSet st.slot (k + 1) ↔ x ∈ gensGroup st k := by
  have hpair : ∀ τ ∈ (st.gens k).map Prod.fst, ∀ j e, st.slot k j = some e →
      τ * e.1 ∈ prodSet st.slot (k + 1) := by
    intro τ hτ j e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hτ
    exact hok y hy j e he
  intro x
  constructor
  · intro hx
    obtain ⟨j, e, he, γ, hγ, rfl⟩ := mem_prodSet_succ.1 hx
    exact (gensGroup st k).mul_mem (hinv.slot_mem k j e he) (hle γ hγ)
  · intro hx
    have h := mul_mem_prodSet hclosed hpair hx 1 (one_mem_prodSet hinv.slot_diag hk)
    rwa [mul_one] at h

/-- **Consequence of the closure lemma**: if no level `≤ k` has a violating pair, then
`Γ(k) = ⟨T(k)⟩` (by induction from level `0`). -/
theorem prodSet_eq {S : List (Equiv.Perm (Fin N))} {st : State N} (hinv : Invariant S st) :
    ∀ {k : ℕ}, k < N → (∀ i ≤ k, PairsOK st i) →
      ∀ x, x ∈ prodSet st.slot (k + 1) ↔ x ∈ gensGroup st k
  | 0, hk, hok =>
    prodSet_succ_eq hinv hk (hok 0 le_rfl)
      (fun x hx y hy => by
        rw [mem_prodSet_zero] at hx hy ⊢
        rw [hx, hy, mul_one])
      (fun x hx => by
        rw [mem_prodSet_zero.1 hx]
        exact (gensGroup st 0).one_mem)
  | k + 1, hk, hok =>
    have ih := prodSet_eq hinv (k := k) (by omega) (fun i hi => hok i (by omega))
    prodSet_succ_eq hinv hk (hok (k + 1) le_rfl)
      (fun x hx y hy => (ih _).2 ((gensGroup st k).mul_mem ((ih x).1 hx) ((ih y).1 hy)))
      (fun x hx => gensGroup_le hinv hk ((ih x).1 hx))

/-! ### The potential -/

/-- The filled slots of level `k`. -/
def filled (st : State N) (k : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun j => (st.slot k j).isSome

/-- **The potential**: the number of filled slots plus `Σ_k log₂ |⟨T(k)⟩|` (a proof device). -/
noncomputable def potential (st : State N) : ℕ :=
  ∑ k ∈ Finset.range N, ((filled st k).card + Nat.log 2 (Nat.card (gensGroup st k)))

/-- The potential is at most `N³ + N²`. -/
theorem potential_le (st : State N) : potential st ≤ N ^ 3 + N ^ 2 := by
  unfold potential
  calc ∑ k ∈ Finset.range N, ((filled st k).card + Nat.log 2 (Nat.card (gensGroup st k)))
      ≤ ∑ _k ∈ Finset.range N, (N + N * N) := by
        apply Finset.sum_le_sum
        intro k _
        refine Nat.add_le_add ?_ (PermGroup.log_card_le _)
        calc (filled st k).card ≤ (Finset.range N).card := Finset.card_filter_le _ _
          _ = N := Finset.card_range N
    _ = N ^ 3 + N ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- Filling an empty slot increases the potential. -/
theorem potential_lt_of_setSlot {st : State N} (prog' : SLP) {k j : ℕ}
    (e : Equiv.Perm (Fin N) × ℕ) (hk : k < N) (hj : j < N) (hnone : st.slot k j = none) :
    potential st < potential ⟨prog', setSlot st.slot k j (some e), st.gens⟩ := by
  have hsub : ∀ k', filled st k' ⊆ filled ⟨prog', setSlot st.slot k j (some e), st.gens⟩ k' := by
    intro k' j' hj'
    rw [filled, Finset.mem_filter] at hj' ⊢
    refine ⟨hj'.1, ?_⟩
    show (setSlot st.slot k j (some e) k' j').isSome = true
    rw [setSlot_apply]
    split_ifs
    · rfl
    · exact hj'.2
  have hjmem : j ∈ filled ⟨prog', setSlot st.slot k j (some e), st.gens⟩ k := by
    rw [filled, Finset.mem_filter]
    refine ⟨Finset.mem_range.2 hj, ?_⟩
    show (setSlot st.slot k j (some e) k j).isSome = true
    rw [setSlot_apply, ite_eq_left ⟨rfl, rfl⟩]
    rfl
  unfold potential
  apply Finset.sum_lt_sum
  · intro k' _
    exact Nat.add_le_add (Finset.card_le_card (hsub k')) le_rfl
  · refine ⟨k, Finset.mem_range.2 hk, Nat.add_lt_add_right (Finset.card_lt_card ⟨hsub k, ?_⟩) _⟩
    intro hsub'
    have := hsub' hjmem
    rw [filled, Finset.mem_filter, hnone] at this
    exact absurd this.2 (by simp)

/-- `⟨T(k')⟩` only grows when an element is added to some `T(k)`. -/
theorem closure_le_addGen (gens : ℕ → List (Equiv.Perm (Fin N) × ℕ)) (k : ℕ)
    (x : Equiv.Perm (Fin N) × ℕ) (k' : ℕ) :
    Subgroup.closure {y | y ∈ (gens k').map Prod.fst} ≤
      Subgroup.closure {y | y ∈ (addGen gens k x k').map Prod.fst} := by
  by_cases h : k' = k
  · rw [h, addGen_self]
    exact PermGroup.closure_list_mono fun y hy => by
      rw [List.map_append, List.mem_append]
      exact Or.inl hy
  · rw [addGen_of_ne _ _ h]

/-- Adding an element outside `⟨T(k)⟩` to `T(k)` strictly enlarges it. -/
theorem closure_lt_addGen (gens : ℕ → List (Equiv.Perm (Fin N) × ℕ)) (k : ℕ)
    (x : Equiv.Perm (Fin N) × ℕ) (hx : x.1 ∉ Subgroup.closure {y | y ∈ (gens k).map Prod.fst}) :
    Subgroup.closure {y | y ∈ (gens k).map Prod.fst} <
      Subgroup.closure {y | y ∈ (addGen gens k x k).map Prod.fst} := by
  refine lt_of_le_of_ne (closure_le_addGen gens k x k) fun heq => hx ?_
  rw [heq, addGen_self]
  exact PermGroup.mem_closure_list (by simp)

/-- Adding an element outside `⟨T(k)⟩` to `T(k)` increases the potential. -/
theorem potential_lt_of_addGen {st : State N} (prog' : SLP) {k : ℕ}
    (x : Equiv.Perm (Fin N) × ℕ) (hk : k < N) (hx : x.1 ∉ gensGroup st k) :
    potential st < potential ⟨prog', st.slot, addGen st.gens k x⟩ := by
  unfold potential
  apply Finset.sum_lt_sum
  · intro k' _
    exact Nat.add_le_add le_rfl
      (Nat.log_mono_right (Subgroup.card_le_of_le (closure_le_addGen st.gens k x k')))
  · refine ⟨k, Finset.mem_range.2 hk, Nat.add_lt_add_left ?_ _⟩
    have h2 := PermGroup.two_mul_card_le_of_lt (closure_lt_addGen st.gens k x hx)
    calc Nat.log 2 (Nat.card (gensGroup st k)) < Nat.log 2 (Nat.card (gensGroup st k)) + 1 :=
          Nat.lt_succ_self _
      _ = Nat.log 2 (Nat.card (gensGroup st k) * 2) :=
          (Nat.log_mul_base (by norm_num) Nat.card_pos.ne').symm
      _ ≤ _ := Nat.log_mono_right (by rw [Nat.mul_comm]; exact h2)

/-! ### Initialization satisfies the invariant -/

/-- The values of the initial program are the generators, then the identity. -/
theorem getD_values_init (S : List (Equiv.Perm (Fin N))) {i : ℕ} (hi : i < S.length + 1) :
    (SLP.values S (init S).prog).getD i 1 = S.getD i 1 := by
  rw [init_prog, PermGroup.values_map_gen, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map, List.getElem_range]

/-- Membership in `topGens S`. -/
theorem mem_topGens {S : List (Equiv.Perm (Fin N))} {x : Equiv.Perm (Fin N) × ℕ} :
    x ∈ topGens S ↔ ∃ i < S.length, x = (S.getD i 1, i) := by
  rw [topGens, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.1 hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.2 hi, rfl⟩

/-- The permutations of `topGens S` are `S`. -/
theorem map_fst_topGens (S : List (Equiv.Perm (Fin N))) : (topGens S).map Prod.fst = S := by
  rw [topGens, List.map_map]
  exact PermGroup.map_range_getD S

/-- `topGens S` has `|S|` elements. -/
@[simp] theorem length_topGens (S : List (Equiv.Perm (Fin N))) :
    (topGens S).length = S.length := by
  rw [topGens, List.length_map, List.length_range]

/-- The identity has index `|S|` in the initial program. -/
theorem one_stored_init (S : List (Equiv.Perm (Fin N))) :
    Stored S (init S).prog (1, S.length) :=
  ⟨by rw [length_init_prog]; omega, by
    rw [getD_values_init S (Nat.lt_succ_self _), List.getD_eq_default _ _ le_rfl]⟩

/-- The initial state satisfies the invariant. -/
theorem invariant_init (S : List (Equiv.Perm (Fin N))) : Invariant S (init S) where
  one_stored := one_stored_init S
  slot_spec := by
    intro k j e he
    rw [init_slot] at he
    split_ifs at he with hkj
    cases he
    obtain ⟨hk, rfl⟩ := hkj
    exact ⟨hk, fixes_one _, app_one _⟩
  slot_mem := by
    intro k j e he
    rw [init_slot] at he
    split_ifs at he with hkj
    cases he
    exact Subgroup.one_mem _
  slot_stored := by
    intro k j e he
    rw [init_slot] at he
    split_ifs at he with hkj
    cases he
    exact one_stored_init S
  slot_diag := fun k hk => by rw [init_slot, ite_eq_left ⟨hk, rfl⟩]
  gens_fixes := by
    intro k x hx
    rw [init_gens] at hx
    split_ifs at hx with hk
    · rw [hk]
      exact fixes_of_le (by omega) _
    · simp at hx
  gens_stored := by
    intro k x hx
    rw [init_gens] at hx
    split_ifs at hx with hk
    · obtain ⟨i, hi, rfl⟩ := mem_topGens.1 hx
      exact ⟨by rw [length_init_prog]; omega, getD_values_init S (by omega)⟩
    · simp at hx
  gens_le := by
    intro k hk x hx
    rw [init_gens, ite_eq_right (by omega)] at hx
    simp at hx
  gens_top := by rw [init_gens, ite_eq_left rfl]
  gens_card := by
    intro k hk
    have hgk : (init S).gens k = [] := by rw [init_gens, ite_eq_right (by omega)]
    rw [hgk, List.length_nil, pow_zero]
    exact Nat.card_pos

/-! ### A step preserves the invariant and increases the potential -/

/-- **One step** preserves the invariant and strictly increases the potential. If the slot is
filled, the residue `σ_{kj}⁻¹ * π` is not in `Γ(k - 1) = ⟨T(k - 1)⟩` (no violating pair below
level `k`, `prodSet_eq`), so it strictly enlarges `⟨T(k - 1)⟩`; and `k ≠ 0`, since at level `0`
the residue fixes every point and so lies in `prodSet slot 0 = {1}`. -/
theorem invariant_step {S : List (Equiv.Perm (Fin N))} {st : State N} {k : ℕ}
    {τ σ : Equiv.Perm (Fin N) × ℕ} (hinv : Invariant S st) (h : findPair st = some (k, τ, σ)) :
    Invariant S (step st k τ σ) ∧ potential st < potential (step st k τ σ) := by
  obtain ⟨hk, hat, hlow⟩ := findPair_eq_some h
  obtain ⟨⟨j₀, hσ⟩, hτ, hsift⟩ := findAt_eq_some hat
  have hok : ∀ i < k, PairsOK st i := fun i hi => pairsOK_of_findAt hinv (hlow i hi)
  have hπf : Fixes (k + 1) (τ.1 * σ.1) :=
    (hinv.gens_fixes k τ hτ).mul (hinv.slot_spec k j₀ σ hσ).2.1
  have hπmem : τ.1 * σ.1 ∈ gensGroup st k :=
    (gensGroup st k).mul_mem (Subgroup.subset_closure (List.mem_map_of_mem hτ))
      (hinv.slot_mem k j₀ σ hσ)
  have hπst : Stored S (st.prog ++ [SLPInstr.mul τ.2 σ.2]) (τ.1 * σ.1, st.prog.length) :=
    stored_concat rfl (by
      show (SLP.values S st.prog).getD τ.2 1 * (SLP.values S st.prog).getD σ.2 1 = τ.1 * σ.1
      rw [(hinv.gens_stored k τ hτ).2, (hinv.slot_stored k j₀ σ hσ).2])
  cases hslot : st.slot k (app (τ.1 * σ.1) k) with
  | none =>
    rw [step_of_none hslot]
    refine ⟨{ one_stored := hinv.one_stored.append _
              slot_spec := ?_
              slot_mem := ?_
              slot_stored := ?_
              slot_diag := ?_
              gens_fixes := hinv.gens_fixes
              gens_stored := fun k' x hx => (hinv.gens_stored k' x hx).append _
              gens_le := hinv.gens_le
              gens_top := hinv.gens_top
              gens_card := hinv.gens_card }, ?_⟩
    · intro k' j' e he
      simp only [setSlot_apply] at he
      split_ifs at he with hkj
      · obtain ⟨hk', hj'⟩ := hkj
        rw [hk', hj']
        cases he
        exact ⟨hk, hπf, rfl⟩
      · exact hinv.slot_spec k' j' e he
    · intro k' j' e he
      simp only [setSlot_apply] at he
      split_ifs at he with hkj
      · rw [hkj.1]
        cases he
        exact hπmem
      · exact hinv.slot_mem k' j' e he
    · intro k' j' e he
      simp only [setSlot_apply] at he
      split_ifs at he with hkj
      · cases he
        exact hπst
      · exact (hinv.slot_stored k' j' e he).append _
    · intro k' hk'
      show setSlot st.slot k _ _ k' k' = _
      rw [setSlot_apply, ite_eq_right]
      · exact hinv.slot_diag k' hk'
      · rintro ⟨hkk, hkj⟩
        rw [hkk] at hkj hk'
        rw [← hkj, hinv.slot_diag k hk'] at hslot
        cases hslot
    · exact potential_lt_of_setSlot _ _ hk (app_lt _ hk) hslot
  | some ρ =>
    obtain ⟨-, hρf, hρj⟩ := hinv.slot_spec k _ ρ hslot
    have hres : Fixes k (ρ.1⁻¹ * (τ.1 * σ.1)) := fixes_inv_mul hπf hρf hρj
    have hsift' : sift st.slot k (ρ.1⁻¹ * (τ.1 * σ.1)) = none := by
      rw [sift_succ_of_some hslot, Option.map_eq_none_iff] at hsift
      exact hsift
    have hngam : ρ.1⁻¹ * (τ.1 * σ.1) ∉ prodSet st.slot k := fun hm =>
      (sift_ne_none_iff hinv.slot_spec hres).2 hm hsift'
    obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := by
      rcases k with _ | k₀
      · exact absurd (mem_prodSet_zero.2 (eq_one_of_fixes_zero hres)) hngam
      · exact ⟨k₀, rfl⟩
    have hgam := prodSet_eq hinv (k := k₀) (by omega) (fun i hi => hok i (by omega))
    have hnmem : ρ.1⁻¹ * (τ.1 * σ.1) ∉ gensGroup st k₀ := fun hm => hngam ((hgam _).2 hm)
    have hρmem : ρ.1 ∈ gensGroup st (k₀ + 1) := hinv.slot_mem _ _ ρ hslot
    have hρst := hinv.slot_stored _ _ ρ hslot
    have h2 : Stored S ((st.prog ++ [SLPInstr.mul τ.2 σ.2]) ++ [SLPInstr.inv ρ.2])
        (ρ.1⁻¹, st.prog.length + 1) :=
      stored_concat (by simp) (by
        show ((SLP.values S (st.prog ++ [SLPInstr.mul τ.2 σ.2])).getD ρ.2 1)⁻¹ = ρ.1⁻¹
        rw [(hρst.append _).2])
    have h3 : Stored S (((st.prog ++ [SLPInstr.mul τ.2 σ.2]) ++ [SLPInstr.inv ρ.2]) ++
        [SLPInstr.mul (st.prog.length + 1) st.prog.length])
        (ρ.1⁻¹ * (τ.1 * σ.1), st.prog.length + 2) :=
      stored_concat (by simp) (by
        show (SLP.values S _).getD (st.prog.length + 1) 1 *
          (SLP.values S _).getD st.prog.length 1 = _
        rw [h2.2, (hπst.append _).2])
    have hp : st.prog ++ [SLPInstr.mul τ.2 σ.2, SLPInstr.inv ρ.2,
        SLPInstr.mul (st.prog.length + 1) st.prog.length] =
        ((st.prog ++ [SLPInstr.mul τ.2 σ.2]) ++ [SLPInstr.inv ρ.2]) ++
          [SLPInstr.mul (st.prog.length + 1) st.prog.length] := by
      simp
    have h3' := hp ▸ h3
    rw [step_of_some hslot, Nat.add_sub_cancel]
    refine ⟨{ one_stored := hinv.one_stored.append _
              slot_spec := hinv.slot_spec
              slot_mem := fun k' j' e he => closure_le_addGen _ _ _ _ (hinv.slot_mem k' j' e he)
              slot_stored := fun k' j' e he => (hinv.slot_stored k' j' e he).append _
              slot_diag := hinv.slot_diag
              gens_fixes := ?_
              gens_stored := ?_
              gens_le := ?_
              gens_top := ?_
              gens_card := ?_ }, ?_⟩
    · intro k' x hx
      simp only [addGen_apply] at hx
      split_ifs at hx with hk'
      · rw [hk']
        rcases List.mem_append.1 hx with hx | hx
        · exact hinv.gens_fixes k₀ x hx
        · rw [List.mem_singleton.1 hx]
          exact hres
      · exact hinv.gens_fixes k' x hx
    · intro k' x hx
      simp only [addGen_apply] at hx
      split_ifs at hx with hk'
      · rcases List.mem_append.1 hx with hx | hx
        · exact (hinv.gens_stored k₀ x hx).append _
        · rw [List.mem_singleton.1 hx]
          exact h3'
      · exact (hinv.gens_stored k' x hx).append _
    · intro k' hk' x hx
      simp only [addGen_apply] at hx
      split_ifs at hx with hkk
      · rw [hkk] at hk' ⊢
        rcases List.mem_append.1 hx with hx | hx
        · exact closure_le_addGen _ _ _ _ (hinv.gens_le k₀ hk' x hx)
        · rw [List.mem_singleton.1 hx]
          refine closure_le_addGen _ _ _ _ ?_
          exact mul_mem (inv_mem hρmem) hπmem
      · exact closure_le_addGen _ _ _ _ (hinv.gens_le k' hk' x hx)
    · show addGen st.gens k₀ _ (N - 1) = topGens S
      rw [addGen_of_ne _ _ (by omega : N - 1 ≠ k₀)]
      exact hinv.gens_top
    · intro k' hk'
      by_cases hkk : k' = k₀
      · rw [hkk] at hk' ⊢
        have h2' := PermGroup.two_mul_card_le_of_lt
          (closure_lt_addGen st.gens k₀ (ρ.1⁻¹ * (τ.1 * σ.1), st.prog.length + 2) hnmem)
        have h0 := hinv.gens_card k₀ hk'
        show 2 ^ (addGen st.gens k₀ _ k₀).length ≤
          Nat.card (Subgroup.closure {y | y ∈ (addGen st.gens k₀ _ k₀).map Prod.fst})
        rw [addGen_self, List.length_append, List.length_singleton, pow_succ]
        rw [addGen_self] at h2'
        calc 2 ^ (st.gens k₀).length * 2 ≤ Nat.card (gensGroup st k₀) * 2 :=
              Nat.mul_le_mul_right 2 h0
          _ = 2 * Nat.card (gensGroup st k₀) := Nat.mul_comm _ _
          _ ≤ _ := h2'
      · show 2 ^ (addGen st.gens k₀ _ k').length ≤
          Nat.card (Subgroup.closure {y | y ∈ (addGen st.gens k₀ _ k').map Prod.fst})
        rw [addGen_of_ne _ _ hkk]
        exact hinv.gens_card k' hk'
    · exact potential_lt_of_addGen _ _ (by omega) hnmem

/-! ### Termination -/

/-- Every state of the loop satisfies the invariant. -/
theorem invariant_loop {S : List (Equiv.Perm (Fin N))} :
    ∀ (f : ℕ) {st : State N}, Invariant S st → Invariant S (loop f st)
  | 0, _, h => h
  | f + 1, st, h => by
    cases hp : findPair st with
    | none => rw [loop_succ_of_none hp]; exact h
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [loop_succ_of_some hp]
      exact invariant_loop f (invariant_step h hp).1

/-- Every state `loop f (init S)` of the run satisfies the invariant. -/
theorem invariant_loop_init (S : List (Equiv.Perm (Fin N))) (f : ℕ) :
    Invariant S (loop f (init S)) :=
  invariant_loop f (invariant_init S)

/-- Each step increases the potential by at least one. -/
theorem steps_add_potential_le {S : List (Equiv.Perm (Fin N))} :
    ∀ (f : ℕ) {st : State N}, Invariant S st → steps f st + potential st ≤ potential (loop f st)
  | 0, st, _ => by rw [steps_zero, loop_zero, Nat.zero_add]
  | f + 1, st, h => by
    cases hp : findPair st with
    | none => rw [steps_succ_of_none hp, loop_succ_of_none hp, Nat.zero_add]
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [steps_succ_of_some hp, loop_succ_of_some hp]
      have h1 := invariant_step h hp
      have h2 := steps_add_potential_le f h1.1
      omega

/-- **Number of steps.** From a state satisfying the invariant, the loop takes at most
`N³ + N²` steps, whatever the fuel. -/
theorem steps_le {S : List (Equiv.Perm (Fin N))} (f : ℕ) {st : State N}
    (h : Invariant S st) : steps f st ≤ N ^ 3 + N ^ 2 :=
  (Nat.le_add_right _ _).trans ((steps_add_potential_le f h).trans (potential_le _))

/-- **Number of iterations.** From a state satisfying the invariant, the loop iterates at most
`N³ + N² + 1` times, whatever the fuel. -/
theorem iterations_le {S : List (Equiv.Perm (Fin N))} (f : ℕ) {st : State N}
    (h : Invariant S st) : iterations f st ≤ N ^ 3 + N ^ 2 + 1 :=
  (iterations_le_steps_add_one f st).trans (Nat.add_le_add_right (steps_le f h) 1)

/-- **The run** takes at most `N³ + N²` steps and `N³ + N² + 1` iterations. -/
theorem steps_init_le (S : List (Equiv.Perm (Fin N))) (f : ℕ) :
    steps f (init S) ≤ N ^ 3 + N ^ 2 ∧ iterations f (init S) ≤ N ^ 3 + N ^ 2 + 1 :=
  ⟨steps_le f (invariant_init S), iterations_le f (invariant_init S)⟩

/-- With enough fuel, the loop ends at a state with no violating pair. -/
theorem findPair_loop_eq_none {S : List (Equiv.Perm (Fin N))} :
    ∀ (f : ℕ) {st : State N}, Invariant S st → N ^ 3 + N ^ 2 < potential st + f →
      findPair (loop f st) = none
  | 0, st, _, hf => absurd (potential_le st) (by omega)
  | f + 1, st, h, hf => by
    cases hp : findPair st with
    | none => rw [loop_succ_of_none hp]; exact hp
    | some p =>
      obtain ⟨k, τ, σ⟩ := p
      rw [loop_succ_of_some hp]
      have h1 := invariant_step h hp
      exact findPair_loop_eq_none f h1.1 (by omega)

/-- The final state satisfies the invariant. -/
theorem invariant_finalState (S : List (Equiv.Perm (Fin N))) : Invariant S (finalState S) :=
  invariant_loop_init S _

/-- **Termination within the fuel.** The loop from the initial state ends, within the fuel
`N³ + N² + 1`, at a state with no violating pair. -/
theorem findPair_finalState (S : List (Equiv.Perm (Fin N))) :
    findPair (finalState S) = none :=
  findPair_loop_eq_none _ (invariant_init S) (by unfold fuel; omega)

/-! ### Sizes -/

/-- `|T(k)| ≤ N²` below the top level: each element at least doubled `⟨T(k)⟩`, whose order is at
most `N! ≤ 2^{N²}`. (The top level is `T(N - 1) = S`.) -/
theorem length_gens_le {S : List (Equiv.Perm (Fin N))} {st : State N} (hinv : Invariant S st)
    {k : ℕ} (hk : k + 1 < N) : (st.gens k).length ≤ N * N :=
  (Nat.le_log_of_pow_le (by norm_num) (hinv.gens_card k hk)).trans (PermGroup.log_card_le _)

/-- Slots outside `k < N`, `j < N` are empty. -/
theorem slot_eq_none {S : List (Equiv.Perm (Fin N))} {st : State N} (hinv : Invariant S st)
    {k j : ℕ} (h : ¬(k < N ∧ j < N)) : st.slot k j = none := by
  cases hs : st.slot k j with
  | none => rfl
  | some e =>
    obtain ⟨hk, -, hj⟩ := hinv.slot_spec k j e hs
    exact absurd ⟨hk, hj ▸ app_lt e.1 hk⟩ h

/-- Slots above the diagonal are empty: `σ_{kj}` is empty for `j > k`. -/
theorem slot_eq_none_of_lt {S : List (Equiv.Perm (Fin N))} {st : State N}
    (hinv : Invariant S st) {k j : ℕ} (h : k < j) : st.slot k j = none := by
  cases hs : st.slot k j with
  | none => rfl
  | some e =>
    obtain ⟨-, hσ, hj⟩ := hinv.slot_spec k j e hs
    have := app_le_of_fixes hσ
    omega

/-- **Sizes along the run**: `|T(k)| ≤ N²` for `k < N - 1`. -/
theorem length_gens_loop_le (S : List (Equiv.Perm (Fin N))) (f : ℕ) {k : ℕ} (hk : k + 1 < N) :
    ((loop f (init S)).gens k).length ≤ N * N :=
  length_gens_le (invariant_loop_init S f) hk

/-- `T(N - 1) = S` along the run. -/
theorem gens_loop_top (S : List (Equiv.Perm (Fin N))) (f : ℕ) :
    (loop f (init S)).gens (N - 1) = topGens S :=
  (invariant_loop_init S f).gens_top

/-- **Size of the shared program along the run**: at most `|S| + 1 + 3 (N³ + N²)`. -/
theorem length_prog_loop_init_le (S : List (Equiv.Perm (Fin N))) (f : ℕ) :
    (loop f (init S)).prog.length ≤ S.length + 1 + 3 * (N ^ 3 + N ^ 2) := by
  have h1 := length_prog_loop_le_steps f (init S)
  have h2 := steps_le f (invariant_init S)
  rw [length_init_prog] at h1
  omega

/-- The shared program of the final state has length at most `|S| + 1 + 3 (N³ + N²)`. -/
theorem length_prog_finalState_le (S : List (Equiv.Perm (Fin N))) :
    (finalState S).prog.length ≤ S.length + 1 + 3 * (N ^ 3 + N ^ 2) :=
  length_prog_loop_init_le S _

/-! ### Correctness of the query -/

/-- **At the end, `Γ(N - 1) = ⟨S⟩`.** -/
theorem mem_prodSet_finalState_iff (S : List (Equiv.Perm (Fin N))) (x : Equiv.Perm (Fin N)) :
    x ∈ prodSet (finalState S).slot N ↔ x ∈ Subgroup.closure {y | y ∈ S} := by
  have hinv := invariant_finalState S
  have hok : ∀ k < N, PairsOK (finalState S) k := fun k hk =>
    pairsOK_of_findAt hinv (findPair_eq_none (findPair_finalState S) k hk)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hx : x = 1 := Equiv.ext fun i => absurd i.isLt (by omega)
    have h0 : ∀ m, m = 0 → (x ∈ prodSet (finalState S).slot m ↔ x = 1) := by
      rintro m rfl
      exact mem_prodSet_zero
    rw [h0 N hN, hx]
    exact ⟨fun _ => Subgroup.one_mem _, fun _ => rfl⟩
  · have h := prodSet_eq hinv (k := N - 1) (by omega) (fun i hi => hok i (by omega)) x
    rw [Nat.sub_add_cancel hN] at h
    rw [h, gensGroup, hinv.gens_top, map_fst_topGens]

/-- Running the chain of multiplications: its last value is `σ_t * (⋯ * (σ_0 * a))`. -/
theorem chain_spec (S : List (Equiv.Perm (Fin N))) :
    ∀ (l : List (Equiv.Perm (Fin N) × ℕ)) (acc : List (Equiv.Perm (Fin N))) (L r : ℕ),
      acc.length = L → (∀ e ∈ l, e.2 < L ∧ acc.getD e.2 1 = e.1) → l ≠ [] →
      (SLP.runFrom S acc (chain L r (l.map Prod.snd))).getLastD 1 =
        l.foldl (fun x e => e.1 * x) (acc.getD r 1)
  | [], _, _, _, _, _, h => absurd rfl h
  | e :: l, acc, L, r, hL, hl, _ => by
    have he := hl e List.mem_cons_self
    rw [List.map_cons, chain, SLP.runFrom_cons, List.foldl_cons]
    have hstep : SLP.step S acc (SLPInstr.mul e.2 r) = e.1 * acc.getD r 1 := by
      show acc.getD e.2 1 * acc.getD r 1 = _
      rw [he.2]
    rw [hstep]
    by_cases hnil : l = []
    · subst hnil
      simp [chain]
    · have hlast : (acc ++ [e.1 * acc.getD r 1]).getD L 1 = e.1 * acc.getD r 1 := by
        rw [List.getD_append_right _ _ _ _ (by omega), hL, Nat.sub_self, List.getD_cons_zero]
      have := chain_spec S l (acc ++ [e.1 * acc.getD r 1]) (L + 1) L (by simp [hL])
        (fun e' he' => by
          obtain ⟨h1, h2⟩ := hl e' (List.mem_cons_of_mem _ he')
          exact ⟨by omega, by rw [List.getD_append _ _ _ _ (by omega), h2]⟩) hnil
      rwa [hlast] at this

/-- **Correctness of a returned program**: it evaluates to `g`. -/
theorem eval_run (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N)) (p : SLP)
    (h : run S g = some p) : SLP.eval S p = g := by
  have hinv := invariant_finalState S
  unfold run query at h
  cases hs : sift (finalState S).slot N g with
  | none => rw [hs] at h; cases h
  | some l =>
    rw [hs] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hlen, hent, hprod⟩ := sift_spec hinv.slot_spec (fixes_of_le le_rfl g) hs
    by_cases hl : l = []
    · rw [hl, List.length_nil] at hlen
      exact Equiv.ext fun i => absurd i.isLt (by omega)
    · have hc := chain_spec S l (SLP.values S (finalState S).prog) (finalState S).prog.length
        S.length (SLP.length_values _ _) (fun e he => by
          obtain ⟨k, j, hkj⟩ := hent e he
          exact hinv.slot_stored k j e hkj) hl
      rw [SLP.eval, SLP.values_append, hc, hinv.one_stored.2, hprod]

/-- **`none` exactly for non-members.** -/
theorem run_eq_none_iff (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N)) :
    run S g = none ↔ g ∉ Subgroup.closure {x | x ∈ S} := by
  have hinv := invariant_finalState S
  rw [← mem_prodSet_finalState_iff S g,
    ← sift_ne_none_iff hinv.slot_spec (fixes_of_le le_rfl g), ne_eq, not_not]
  unfold run query
  cases sift (finalState S).slot N g <;> simp

/-- A returned program has length at most `|S| + 1 + 3 (N³ + N²) + N`. -/
theorem length_run_le_aux (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N)) (p : SLP)
    (h : run S g = some p) : p.length ≤ S.length + 1 + 3 * (N ^ 3 + N ^ 2) + N := by
  have h1 := length_query h
  have h2 := length_prog_finalState_le S
  omega

end SchreierSims

open SchreierSims in
/-- **Constructive membership by the Schreier–Sims algorithm** ([Knu91], iterative form): a
`MembershipOracle` implemented by verified, computable Level-F code (`SchreierSims.run`). -/
def schreierSimsOracle : MembershipOracle where
  run S g := SchreierSims.run S g
  eval_run S g p h := SchreierSims.eval_run S g p h
  run_eq_none S g := SchreierSims.run_eq_none_iff S g

namespace SchreierSims

variable {N : ℕ}

/-- **Length of the returned programs**: at most `(3 (N + |S| + 1))³`, that is
`citedPolyBound 3 (permListsSize [S])`. -/
theorem length_run_le (S : List (Equiv.Perm (Fin N))) (g : Equiv.Perm (Fin N)) (p : SLP)
    (h : schreierSimsOracle.run S g = some p) : p.length ≤ (3 * (N + S.length + 1)) ^ 3 := by
  have h1 := length_run_le_aux S g p h
  have hx : 1 ≤ N + S.length + 1 := by omega
  have hN : N ≤ N + S.length + 1 := by omega
  have h3 : N ^ 3 ≤ (N + S.length + 1) ^ 3 := Nat.pow_le_pow_left hN 3
  have h2 : N ^ 2 ≤ (N + S.length + 1) ^ 3 :=
    (Nat.pow_le_pow_left hN 2).trans (Nat.pow_le_pow_right hx (by norm_num))
  have h1' : N + S.length + 1 ≤ (N + S.length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hmul : (3 * (N + S.length + 1)) ^ 3 = 27 * (N + S.length + 1) ^ 3 := by ring
  rw [hmul]
  omega

end SchreierSims

end ShortestVectorLIP.Algorithm
