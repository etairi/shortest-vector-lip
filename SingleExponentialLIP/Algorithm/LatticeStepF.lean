import SingleExponentialLIP.Algorithm.LatticeFilter

/-!
# Level F: the lattice call of Algorithm 1.1 (Proposition 1)

Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* is the lattice call `L(K, K')`. For lattices `K = K₀,₀` and `K' = K₀,₁` of rank `D` it:

* rejects unequal ranks (line 1);
* runs the forward pass (lines 4–14): while `rk Kᵢ,₀ > 0`, it computes the shortest shells
  `Xᵢ,ⱼ = X(Kᵢ,ⱼ)`, rejects at the first unequal signature `sig(K) = (λ₁(K)², |X(K)|, dim V(K))`
  (line 7), calls `Cᵢ = Shell_D(Xᵢ,₀, Xᵢ,₁)` (line 9), rejects if `Cᵢ = ∅` (line 11), and projects
  `Kᵢ₊₁,ⱼ = π_{Vᵢ,ⱼ⊥} Kᵢ,ⱼ` with `Vᵢ,ⱼ = ⟨Xᵢ,ⱼ⟩` (line 13);
* runs the backward pass (lines 15–19): `T_t = {id₀}` and `Tᵢ = Filter(Cᵢ ⊕ Tᵢ₊₁; Kᵢ,₀, Kᵢ,₁)`,
  rejecting if `Tᵢ = ∅`, and returns `T₀`.

**Proposition 1** says that if the shell calls return their full transporters, then every backward
iteration computes `Tᵢ = Iso(Kᵢ,₀, Kᵢ,₁)` (descending induction from Lemma 3), and that any
rejection certifies `Iso(K, K') = ∅`.

This module makes the lattice call executable (Level F). The finite solver `Shell_D` is an
argument `S`: the call `S D X q X' q'` receives the rank `D` of the lattice call, the two shells
`X`, `X'` and their squared minima `q`, `q'`. The mutual recursion with `Shell_D` is tied elsewhere.
The module proves Proposition 1 against the Layer-2 transporter `latticeTransporter`, and it
identifies the executed finite calls with the children of the lattice node of the potential call
tree `latticeTree` (`Cost/PotentialTree.lean`, Lemma 19).

Bases are lists of `ℚ`-independent coordinate vectors, realized as `latticeOf b B` for real
families `b`, `b'` with Gram matrices `G`, `G'`, linearly independent, lying in rational forms `Q`,
`Q'` (the Level-F conventions of `docs/LEVELF_API.md`). A realized shell is
`Xr = (X.map (realize b)).toFinset`.

## Main definitions

* `zeroRankCosetF n n'`: the compact coset of rank `0` (no basis, no generators), the unique map
  `T_t = {id₀}` of the zero space.
* `latticeChainF F H O S G G' D fuel B B'`: the chain recursion (lines 4–19) on bases `B`, `B'` of
  `Kᵢ,₀`, `Kᵢ,₁`. With both bases empty or no fuel left it returns `zeroRankCosetF`; with exactly
  one empty it rejects; otherwise it tests `sigF` (line 7), calls `S D` on the shells `shellOf`
  with their squared minima `sqMinF` (line 9), rejects an empty call (line 11), recurses on the
  projected bases `quotientF` (line 13) and lifts with `liftF` (line 17: Lemma 3 by Theorem 2).
* `latticeStepF F H O S G G' B B'`: the lattice call: the rank test on `B.length`, then
  `latticeChainF` with `D = fuel = B.length`.
* `latticeChainCallsF`, `latticeStepCallsF`: the list of the arguments `((X, q), (X', q'))` of the
  finite calls `S D X q X' q'` made by the recursion, in order (defined by the same recursion).
* `latticeChainPassF`, `latticeStepPassF`: the forward pass does not reject (lines 1, 8, 11, and
  the simultaneous end of both chains).

## Main results

* **Zero rank**: `valid_zeroRankCosetF`, `latticeTransporter_bot` (`Iso(0, 0) = {id₀}`),
  `realizes_zeroRankCosetF_of_eq_bot`, `optRealizes_zeroRankCosetF_bot`,
  `optRealizes_zeroRankCosetF_nil` (the transporter for `B = B' = []`) and
  `exists_latticeTransporter_nil_eq_singleton`.
* **Isometry invariants**: unequal ranks (`latticeTransporter_eq_empty_of_length_ne`), unequal
  signatures (`sigF_eq_of_mem_latticeTransporter`, `latticeTransporter_eq_empty_of_sigF_ne`) and
  an empty shell transporter (`latticeTransporter_eq_empty_of_pointTransporter_eq_empty`) give an
  empty lattice transporter.
* **Proposition 1** (`optRealizes_latticeStepF`): if `S B.length X q X' q'` realizes
  `Iso(Xr, X'r)` (`pointTransporter`) for every pair `((X, q), (X', q'))` of the zipped shell
  chains `(shellChainF H O G B.length B).zip (shellChainF H O G' B.length B')`, then
  `latticeStepF F H O S G G' B B'` realizes `Iso(K, K') = latticeTransporter (latticeOf b B)
  (latticeOf b' B')`. Variants: `optRealizes_latticeStepF_of_calls` (the hypothesis only on the
  executed calls), `latticeStepF_eq_none_iff`, `latticeStepF_eq_some`, and
  `latticeStepPassF_eq_true_of_nonempty` (an isometry passes every forward test).
* **Calls**: `latticeStepCallsF_isPrefix` (the executed calls form a prefix of the zipped shell
  chains, with no hypothesis), `latticeStepCallsF_eq_zip_of_pass` and
  `latticeStepCallsF_eq_zip_of_isSome` (they are all of it when no rejection happens),
  `latticeStepF_congr` (the result depends on `S` only through its values at the executed calls);
  realized, `map_realizeEntry_latticeStepCallsF`, `latticeTree_succ_latticeOf`,
  `latticeTree_succ_eq_map_latticeStepCallsF` and `exists_latticeTree_succ_eq_append`: the
  executed calls give a prefix of the children of the lattice node of `latticeTree`, and all of
  them when the forward pass does not reject.

## Notes

* The recursion stops when both bases are empty. It rejects when exactly one is; the paper's loop
  tests only `rk Kᵢ,₀ > 0`. After the rank test of line 1 this rejection never fires: the
  signature test compares `dim V`, so the ranks stay equal by the rank identity of Proposition 1
  (`length_quotientF_add_sigF`). The symmetric stop makes the executed calls a prefix of the
  zipped chains with no hypothesis at all.
* The fuel `B.length` suffices, since the rank drops at each step (`length_quotientF_lt`).
* As in the paper, the finite call of step `i` is made before the projection and the recursion
  (lines 9–13), the recursion is skipped when the call is empty (line 11: `Option.bind`), and the
  filters (line 17) come after all finite calls.
* Costs and heights are not treated here.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### The zero-rank coset -/

section ZeroRank

/-- **The zero-rank coset** `T_t = {id₀}` (Algorithm 1.1, line 15): the unique map of the zero
space, as a compact coset of rank `d = 0` (no reference basis, no representative images, no
generators). -/
abbrev zeroRankCosetF (n n' : ℕ) : CosetF n n' :=
  ⟨0, Fin.elim0, Fin.elim0, []⟩

/-- The zero-rank coset is valid. -/
theorem valid_zeroRankCosetF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    (zeroRankCosetF n n').Valid G G' where
  linearIndependent := linearIndependent_empty_type
  form_rep i := i.elim0
  isQIsometry _ hg := absurd hg List.not_mem_nil

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The zero lattice spans the zero space. -/
private theorem latticeSpan_eq_bot_of_eq_bot {K : AddSubgroup E} (hK : K = ⊥) :
    latticeSpan K = ⊥ := by
  subst hK
  show span ℝ ((⊥ : AddSubgroup E) : Set E) = ⊥
  rw [AddSubgroup.coe_bot, span_zero_singleton]

/-- Every isometry between the spans of two zero lattices carries one onto the other. -/
theorem mem_latticeTransporter_of_eq_bot {K K' : AddSubgroup E} (hK : K = ⊥) (hK' : K' = ⊥)
    (u : SubIso (latticeSpan K) (latticeSpan K')) : u ∈ latticeTransporter K K' := by
  have h0 : ∀ v, v ∈ K ↔ v = 0 := fun v => by rw [hK, AddSubgroup.mem_bot]
  have h0' : ∀ v, v ∈ K' ↔ v = 0 := fun v => by rw [hK', AddSubgroup.mem_bot]
  show u '' (K : Set E) = K'
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, h0] at hx
    rw [hx, SubIso.map_zero, SetLike.mem_coe, h0']
  · intro hy
    rw [SetLike.mem_coe, h0'] at hy
    exact ⟨0, (h0 0).2 rfl, by rw [hy, SubIso.map_zero]⟩

/-- An isometry of the zero space is unique. -/
private theorem subIso_eq_of_eq_bot [FiniteDimensional ℝ E] {V V' : Submodule ℝ E} (hV : V = ⊥)
    (u v : SubIso V V') : u = v :=
  SubIso.ext fun x hx => by
    rw [hV, mem_bot] at hx
    rw [hx, SubIso.map_zero, SubIso.map_zero]

/-- **The zero transporter** `Iso(0, 0) = {id₀}`: the identity of the zero space is the unique
isometry of the zero space, and it carries the zero lattice onto itself. -/
theorem latticeTransporter_bot [FiniteDimensional ℝ E] :
    latticeTransporter (⊥ : AddSubgroup E) ⊥ = {SubIso.refl _} := by
  ext u
  rw [Set.mem_singleton_iff]
  exact iff_of_true (mem_latticeTransporter_of_eq_bot rfl rfl u)
    (subIso_eq_of_eq_bot (latticeSpan_eq_bot_of_eq_bot rfl) _ _)

/-- **The transporter for `B = B' = []`**: `Iso(latticeOf b [], latticeOf b' [])` has exactly one
element, the unique map of the zero space. -/
theorem exists_latticeTransporter_nil_eq_singleton [FiniteDimensional ℝ E] (b : Fin n → E)
    (b' : Fin n' → E) : ∃ u, latticeTransporter (latticeOf b []) (latticeOf b' []) = {u} := by
  have hV := latticeSpan_eq_bot_of_eq_bot (latticeOf_nil b)
  have hV' := latticeSpan_eq_bot_of_eq_bot (latticeOf_nil b')
  let u : SubIso (latticeSpan (latticeOf b [])) (latticeSpan (latticeOf b' [])) :=
    { toLinearMap := 0
      map_mem' := fun _ _ => zero_mem _
      inner_map' := fun x hx y hy => by
        rw [hV, mem_bot] at hx hy
        rw [hx, hy, LinearMap.zero_apply, inner_zero_left]
      surj' := fun y hy => by
        rw [hV', mem_bot] at hy
        exact ⟨0, zero_mem _, by rw [hy, LinearMap.zero_apply]⟩
      vanish' := fun _ _ => rfl }
  exact ⟨u, Set.eq_singleton_iff_unique_mem.2
    ⟨mem_latticeTransporter_of_eq_bot (latticeOf_nil b) (latticeOf_nil b') u,
      fun v _ => subIso_eq_of_eq_bot hV v u⟩⟩

/-- **The zero-rank coset realizes the zero transporter**: for zero lattices `K`, `K'` (for
instance `latticeOf b []` and `latticeOf b' []`), `zeroRankCosetF` realizes `Iso(K, K')`. -/
theorem realizes_zeroRankCosetF_of_eq_bot {b : Fin n → E} {b' : Fin n' → E}
    {K K' : AddSubgroup E} (hK : K = ⊥) (hK' : K' = ⊥) :
    (zeroRankCosetF n n').Realizes b b' (latticeSpan K) (latticeSpan K')
      (latticeTransporter K K') := by
  refine ⟨?_, ?_, fun u => iff_of_true (mem_latticeTransporter_of_eq_bot hK hK' u)
    ⟨1, one_mem _, fun i => i.elim0⟩⟩
  · rw [latticeSpan_eq_bot_of_eq_bot hK, Set.range_eq_empty, span_empty]
  · rw [latticeSpan_eq_bot_of_eq_bot hK', Set.range_eq_empty, span_empty]

/-- **The zero-rank coset as an optional coset**: `some zeroRankCosetF` realizes `Iso(K, K')` for
zero lattices `K`, `K'`. -/
theorem optRealizes_zeroRankCosetF_of_eq_bot (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {b : Fin n → E} {b' : Fin n' → E} {K K' : AddSubgroup E}
    (hK : K = ⊥) (hK' : K' = ⊥) :
    CosetF.OptRealizes G G' b b' (some (zeroRankCosetF n n')) (latticeTransporter K K') :=
  ⟨valid_zeroRankCosetF G G', realizes_zeroRankCosetF_of_eq_bot hK hK'⟩

/-- **The zero-rank coset realizes `Iso(0, 0)`** (`latticeTransporter ⊥ ⊥`, the unique map of the
zero space). -/
theorem optRealizes_zeroRankCosetF_bot (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (b : Fin n → E) (b' : Fin n' → E) :
    CosetF.OptRealizes G G' b b' (some (zeroRankCosetF n n'))
      (latticeTransporter (⊥ : AddSubgroup E) ⊥) :=
  optRealizes_zeroRankCosetF_of_eq_bot G G' rfl rfl

/-- **The lattice transporter for `B = B' = []`**: `some zeroRankCosetF` realizes
`Iso(latticeOf b [], latticeOf b' [])`. -/
theorem optRealizes_zeroRankCosetF_nil (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (b : Fin n → E) (b' : Fin n' → E) :
    CosetF.OptRealizes G G' b b' (some (zeroRankCosetF n n'))
      (latticeTransporter (latticeOf b []) (latticeOf b' [])) :=
  optRealizes_zeroRankCosetF_of_eq_bot G G' (latticeOf_nil b) (latticeOf_nil b')

end ZeroRank

/-! ### Isometry invariants: rejections are sound -/

section Invariants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] in
/-- **Rank invariance** (Algorithm 1.1, line 1): an isometry of the spans preserves the rank, so
unequal ranks give an empty transporter. -/
theorem latticeTransporter_eq_empty_of_length_ne (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (h : B.length ≠ B'.length) : latticeTransporter (latticeOf b B) (latticeOf b' B') = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u _ => h ?_
  rw [length_eq_finrank hbli hB, length_eq_finrank hb'li hB']
  exact u.toLinearEquiv.finrank_eq

omit [FiniteDimensional ℝ E] in
/-- Isometries of lattices preserve the number `|X(K)|` of shortest vectors. -/
theorem card_shortestShell_eq_of_mem_latticeTransporter {K K' : AddSubgroup E}
    (hK : LocallyFinite K) (hK' : LocallyFinite K')
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') :
    (shortestShell K hK).card = (shortestShell K' hK').card := by
  classical
  have himg : (shortestShell K hK).image u = shortestShell K' hK' := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact carries_shortestShell hK hK' hu
  rw [← himg, Finset.card_image_of_injOn]
  exact u.injOn.mono fun x hx => subset_span (mem_shortestShell.1 (Finset.mem_coe.1 hx)).1

/-- Isometries of lattices preserve the dimension of the shell span `V(K) = ⟨X(K)⟩`. -/
theorem finrank_shellSpan_eq_of_mem_latticeTransporter {K K' : AddSubgroup E}
    (hK : LocallyFinite K) (hK' : LocallyFinite K')
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') :
    Module.finrank ℝ (shellSpan K hK) = Module.finrank ℝ (shellSpan K' hK') :=
  (u.restrict (shellSpan_le K hK) (map_shellSpan hK hK' hu)).toLinearEquiv.finrank_eq

/-- **Signature invariance** (Algorithm 1.1, line 7; Proposition 1: an isometry "passes each
signature test"): isometric lattices have equal signatures `sig = (λ₁², |X|, dim V)`. -/
theorem sigF_eq_of_mem_latticeTransporter (H : HermiteOracle) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b') {B : List (Vec n)}
    {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hK : LocallyFinite (latticeOf b B)) (hK' : LocallyFinite (latticeOf b' B'))
    {u : SubIso (latticeSpan (latticeOf b B)) (latticeSpan (latticeOf b' B'))}
    (hu : u ∈ latticeTransporter (latticeOf b B) (latticeOf b' B')) :
    sigF H O G B = sigF H O G' B' := by
  obtain ⟨h₁, h₂, h₃⟩ := sigF_spec H O hb hbli hB hK
  obtain ⟨h₁', h₂', h₃'⟩ := sigF_spec H O hb' hb'li hB' hK'
  have e₁ : (sigF H O G B).1 = (sigF H O G' B').1 := by
    have h : ((sigF H O G B).1 : ℝ) = ((sigF H O G' B').1 : ℝ) := by
      rw [h₁, h₁', minNorm_eq_of_mem_latticeTransporter hu]
    exact_mod_cast h
  have e₂ : (sigF H O G B).2.1 = (sigF H O G' B').2.1 := by
    rw [h₂, h₂', card_shortestShell_eq_of_mem_latticeTransporter hK hK' hu]
  have e₃ : (sigF H O G B).2.2 = (sigF H O G' B').2.2 := by
    rw [h₃, h₃', finrank_shellSpan_eq_of_mem_latticeTransporter hK hK' hu]
  exact Prod.ext e₁ (Prod.ext e₂ e₃)

/-- **Unequal signatures give an empty transporter** (Algorithm 1.1, line 8). -/
theorem latticeTransporter_eq_empty_of_sigF_ne (H : HermiteOracle) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b') {B : List (Vec n)}
    {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hK : LocallyFinite (latticeOf b B)) (hK' : LocallyFinite (latticeOf b' B'))
    (h : sigF H O G B ≠ sigF H O G' B') :
    latticeTransporter (latticeOf b B) (latticeOf b' B') = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hu =>
    h (sigF_eq_of_mem_latticeTransporter H O hb hb' hbli hb'li hB hB' hK hK' hu)

/-- **An empty shell call gives an empty transporter** (Algorithm 1.1, line 11): every element of
`Iso(K, K')` restricts to an element of `Iso(X(K), X(K'))` (Lemma 3). -/
theorem latticeTransporter_eq_empty_of_pointTransporter_eq_empty {K K' : AddSubgroup E}
    (hK : LocallyFinite K) (hK' : LocallyFinite K')
    (h : pointTransporter (shortestShell K hK) (shortestShell K' hK') = ∅) :
    latticeTransporter K K' = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨⟨f, hf, -⟩, -⟩ := (mem_latticeTransporter_iff hK hK' u).1 hu
  rw [h] at hf
  exact hf

end Invariants

/-! ### The procedure -/

section Procedure

/-- **The chain recursion of a lattice call** (Algorithm 1.1, lines 4–19), with fuel, on bases
`B`, `B'` of `Kᵢ,₀`, `Kᵢ,₁`; `D` is the rank of the lattice call, passed to the finite solver.

* Both bases empty (rank `0`: the end of the chain), or no fuel left: the zero-rank coset
  `T_t = {id₀}` (line 15).
* Exactly one basis empty: rejection (unequal ranks; this never happens after the rank test of
  line 1).
* Otherwise: reject unequal signatures `sigF` (line 7); call the finite solver
  `Cᵢ = S D X q X' q'` on the shells `X = shellOf O G B`, `X' = shellOf O G' B'` with their squared
  minima `q = sqMinF O G B`, `q' = sqMinF O G' B'` (line 9); reject if it is empty (line 11);
  recurse on the projected bases `quotientF` (line 13), and lift the result `Tᵢ₊₁` to
  `Tᵢ = Filter(Cᵢ ⊕ Tᵢ₊₁; Kᵢ,₀, Kᵢ,₁)` with `liftF` (line 17: Lemma 3 by Theorem 2). -/
def latticeChainF (F : PointFilter) (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ) :
    ℕ → List (Vec n) → List (Vec n') → Option (CosetF n n')
  | 0, _, _ => some (zeroRankCosetF n n')
  | _ + 1, [], [] => some (zeroRankCosetF n n')
  | _ + 1, [], _ :: _ => none
  | _ + 1, _ :: _, [] => none
  | fuel + 1, x :: xs, y :: ys =>
    if sigF H O G (x :: xs) = sigF H O G' (y :: ys) then
      (S D (shellOf O G (x :: xs)) (sqMinF O G (x :: xs)) (shellOf O G' (y :: ys))
          (sqMinF O G' (y :: ys))).bind fun C =>
        liftF F O G G' (some C)
          (latticeChainF F H O S G G' D fuel (quotientF H O G (x :: xs))
            (quotientF H O G' (y :: ys)))
          (x :: xs) (y :: ys)
    else none

/-- **The lattice call** `L(K, K')` of Algorithm 1.1 for `K = latticeOf b B`,
`K' = latticeOf b' B'`, with the finite solver `S` (`S D X q X' q'` is `Shell_D(X, X')` for shells
with squared minima `q`, `q'`): reject unequal ranks (line 1), then run the chain recursion
`latticeChainF` with `D = B.length` and fuel `B.length`. -/
def latticeStepF (F : PointFilter) (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n))
    (B' : List (Vec n')) : Option (CosetF n n') :=
  if B.length = B'.length then latticeChainF F H O S G G' B.length B.length B B' else none

/-- **The finite calls of the chain recursion**: the arguments `((X, q), (X', q'))` with which
`latticeChainF` calls the finite solver (as `S D X q X' q'`), in the order of the calls. The
recursion is the same: a call is made at each step with two nonempty bases and equal signatures,
and the list stops after an empty call. -/
def latticeChainCallsF (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ) :
    ℕ → List (Vec n) → List (Vec n') → List ((List (Vec n) × ℚ) × (List (Vec n') × ℚ))
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | fuel + 1, x :: xs, y :: ys =>
    if sigF H O G (x :: xs) = sigF H O G' (y :: ys) then
      ((shellOf O G (x :: xs), sqMinF O G (x :: xs)),
          (shellOf O G' (y :: ys), sqMinF O G' (y :: ys))) ::
        if (S D (shellOf O G (x :: xs)) (sqMinF O G (x :: xs)) (shellOf O G' (y :: ys))
            (sqMinF O G' (y :: ys))).isSome then
          latticeChainCallsF H O S G G' D fuel (quotientF H O G (x :: xs))
            (quotientF H O G' (y :: ys))
        else []
    else []

/-- **The finite calls of the lattice call** `latticeStepF`: none after a failed rank test,
otherwise those of the chain recursion. Each entry `((X, q), (X', q'))` is the call
`S B.length X q X' q'`. -/
def latticeStepCallsF (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n))
    (B' : List (Vec n')) : List ((List (Vec n) × ℚ) × (List (Vec n') × ℚ)) :=
  if B.length = B'.length then latticeChainCallsF H O S G G' B.length B.length B B' else []

/-- **The forward pass of the chain recursion does not reject**: at every step both bases are
empty (the end) or both are nonempty, with equal signatures (line 7) and a nonempty finite call
(line 11). -/
def latticeChainPassF (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ) :
    ℕ → List (Vec n) → List (Vec n') → Bool
  | 0, _, _ => true
  | _ + 1, [], [] => true
  | _ + 1, [], _ :: _ => false
  | _ + 1, _ :: _, [] => false
  | fuel + 1, x :: xs, y :: ys =>
    decide (sigF H O G (x :: xs) = sigF H O G' (y :: ys)) &&
      ((S D (shellOf O G (x :: xs)) (sqMinF O G (x :: xs)) (shellOf O G' (y :: ys))
          (sqMinF O G' (y :: ys))).isSome &&
        latticeChainPassF H O S G G' D fuel (quotientF H O G (x :: xs))
          (quotientF H O G' (y :: ys)))

/-- **The forward pass of the lattice call does not reject**: equal ranks (line 1) and no
rejection in the forward pass of the chain recursion (lines 8 and 11). -/
def latticeStepPassF (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n))
    (B' : List (Vec n')) : Bool :=
  decide (B.length = B'.length) && latticeChainPassF H O S G G' B.length B.length B B'

end Procedure

/-! ### Unfolding, calls, rejections and congruence -/

section Calls

variable (F : PointFilter) (H : HermiteOracle) (O : VoronoiOracle)
  (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ)

/-- With no fuel left, the chain returns the zero-rank coset. -/
@[simp]
theorem latticeChainF_zero (B : List (Vec n)) (B' : List (Vec n')) :
    latticeChainF F H O S G G' D 0 B B' = some (zeroRankCosetF n n') :=
  rfl

/-- At the end of both chains (rank `0`), the chain returns the zero-rank coset. -/
@[simp]
theorem latticeChainF_succ_nil_nil (fuel : ℕ) :
    latticeChainF F H O S G G' D (fuel + 1) [] [] = some (zeroRankCosetF n n') :=
  rfl

/-- An empty source basis against a nonempty target basis: rejection. -/
theorem latticeChainF_succ_nil_left (fuel : ℕ) {B' : List (Vec n')} (hB' : B' ≠ []) :
    latticeChainF F H O S G G' D (fuel + 1) [] B' = none := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hB'
  rfl

/-- A nonempty source basis against an empty target basis: rejection. -/
theorem latticeChainF_succ_nil_right (fuel : ℕ) {B : List (Vec n)} (hB : B ≠ []) :
    latticeChainF F H O S G G' D (fuel + 1) B [] = none := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB
  rfl

/-- Binding the finite call into `liftF` is `liftF` of the call. -/
private theorem latticeStep_bind_liftF_some (o T : Option (CosetF n n')) (B : List (Vec n))
    (B' : List (Vec n')) :
    (o.bind fun C => liftF F O G G' (some C) T B B') = liftF F O G G' o T B B' := by
  cases o <;> rfl

/-- **One step of the chain recursion** for nonempty bases: the signature test, then `liftF` of
the finite call and the recursive call. -/
theorem latticeChainF_succ_of_ne_nil (fuel : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (hB : B ≠ []) (hB' : B' ≠ []) :
    latticeChainF F H O S G G' D (fuel + 1) B B' =
      if sigF H O G B = sigF H O G' B' then
        liftF F O G G' (S D (shellOf O G B) (sqMinF O G B) (shellOf O G' B') (sqMinF O G' B'))
          (latticeChainF F H O S G G' D fuel (quotientF H O G B) (quotientF H O G' B')) B B'
      else none := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hB'
  simp only [latticeChainF, latticeStep_bind_liftF_some]

/-- With no fuel left, no finite call is made. -/
@[simp]
theorem latticeChainCallsF_zero (B : List (Vec n)) (B' : List (Vec n')) :
    latticeChainCallsF H O S G G' D 0 B B' = [] :=
  rfl

/-- With an empty source basis, no finite call is made. -/
@[simp]
theorem latticeChainCallsF_succ_nil (fuel : ℕ) (B' : List (Vec n')) :
    latticeChainCallsF H O S G G' D (fuel + 1) [] B' = [] := by
  cases B' <;> rfl

/-- With an empty target basis, no finite call is made. -/
theorem latticeChainCallsF_succ_nil_right (fuel : ℕ) {B : List (Vec n)} (hB : B ≠ []) :
    latticeChainCallsF H O S G G' D (fuel + 1) B [] = [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB
  rfl

/-- **One step of the finite calls** for nonempty bases. -/
theorem latticeChainCallsF_succ_of_ne_nil (fuel : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (hB : B ≠ []) (hB' : B' ≠ []) :
    latticeChainCallsF H O S G G' D (fuel + 1) B B' =
      if sigF H O G B = sigF H O G' B' then
        ((shellOf O G B, sqMinF O G B), (shellOf O G' B', sqMinF O G' B')) ::
          if (S D (shellOf O G B) (sqMinF O G B) (shellOf O G' B') (sqMinF O G' B')).isSome then
            latticeChainCallsF H O S G G' D fuel (quotientF H O G B) (quotientF H O G' B')
          else []
      else [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hB'
  rfl

/-- With no fuel left, the forward pass passes. -/
@[simp]
theorem latticeChainPassF_zero (B : List (Vec n)) (B' : List (Vec n')) :
    latticeChainPassF H O S G G' D 0 B B' = true :=
  rfl

/-- At the end of both chains, the forward pass passes. -/
@[simp]
theorem latticeChainPassF_succ_nil_nil (fuel : ℕ) :
    latticeChainPassF H O S G G' D (fuel + 1) [] [] = true :=
  rfl

/-- An empty source basis against a nonempty target basis: the forward pass rejects. -/
theorem latticeChainPassF_succ_nil_left (fuel : ℕ) {B' : List (Vec n')} (hB' : B' ≠ []) :
    latticeChainPassF H O S G G' D (fuel + 1) [] B' = false := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hB'
  rfl

/-- A nonempty source basis against an empty target basis: the forward pass rejects. -/
theorem latticeChainPassF_succ_nil_right (fuel : ℕ) {B : List (Vec n)} (hB : B ≠ []) :
    latticeChainPassF H O S G G' D (fuel + 1) B [] = false := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB
  rfl

/-- **One step of the forward pass** for nonempty bases. -/
theorem latticeChainPassF_succ_of_ne_nil (fuel : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (hB : B ≠ []) (hB' : B' ≠ []) :
    latticeChainPassF H O S G G' D (fuel + 1) B B' =
      (decide (sigF H O G B = sigF H O G' B') &&
        ((S D (shellOf O G B) (sqMinF O G B) (shellOf O G' B') (sqMinF O G' B')).isSome &&
          latticeChainPassF H O S G G' D fuel (quotientF H O G B) (quotientF H O G' B'))) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hB'
  rfl

/-- **The executed calls are potential calls**: the finite calls of the chain recursion form a
prefix of the zipped shell chains, for every fuel and all bases. -/
theorem latticeChainCallsF_isPrefix (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    latticeChainCallsF H O S G G' D fuel B B' <+:
      (shellChainF H O G fuel B).zip (shellChainF H O G' fuel B') := by
  induction fuel generalizing B B' with
  | zero => exact List.nil_prefix
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hB
    · rw [latticeChainCallsF_succ_nil]
      exact List.nil_prefix
    rcases eq_or_ne B' [] with rfl | hB'
    · rw [latticeChainCallsF_succ_nil_right H O S G G' D fuel hB]
      exact List.nil_prefix
    rw [latticeChainCallsF_succ_of_ne_nil H O S G G' D fuel hB hB',
      shellChainF_succ_of_ne_nil H O G fuel hB, shellChainF_succ_of_ne_nil H O G' fuel hB',
      List.zip_cons_cons]
    split_ifs
    · exact List.cons_prefix_cons.2 ⟨rfl, ih _ _⟩
    · exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
    · exact List.nil_prefix

/-- **A forward-pass rejection gives the empty coset.** -/
theorem latticeChainF_eq_none_of_pass_eq_false (fuel : ℕ) (B : List (Vec n))
    (B' : List (Vec n')) (h : latticeChainPassF H O S G G' D fuel B B' = false) :
    latticeChainF F H O S G G' D fuel B B' = none := by
  induction fuel generalizing B B' with
  | zero => exact absurd h (by rw [latticeChainPassF_zero]; decide)
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hB
    · rcases eq_or_ne B' [] with rfl | hB'
      · exact absurd h (by rw [latticeChainPassF_succ_nil_nil]; decide)
      · exact latticeChainF_succ_nil_left F H O S G G' D fuel hB'
    rcases eq_or_ne B' [] with rfl | hB'
    · exact latticeChainF_succ_nil_right F H O S G G' D fuel hB
    rw [latticeChainPassF_succ_of_ne_nil H O S G G' D fuel hB hB'] at h
    rw [latticeChainF_succ_of_ne_nil F H O S G G' D fuel hB hB']
    by_cases hsig : sigF H O G B = sigF H O G' B'
    · rw [ite_eq_left hsig]
      rw [decide_eq_true hsig, Bool.true_and] at h
      rcases hs : S D (shellOf O G B) (sqMinF O G B) (shellOf O G' B') (sqMinF O G' B')
        with _ | C
      · exact liftF_none_left F O G G' _ B B'
      · rw [hs, Option.isSome_some, Bool.true_and] at h
        rw [ih _ _ h, liftF_none_right]
    · rw [ite_eq_right hsig]

/-- **No rejection for a nonempty result**: if the chain recursion returns a coset, its forward
pass did not reject. -/
theorem latticeChainPassF_eq_true_of_isSome (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n'))
    (h : (latticeChainF F H O S G G' D fuel B B').isSome) :
    latticeChainPassF H O S G G' D fuel B B' = true := by
  by_contra hp
  rw [Bool.not_eq_true] at hp
  rw [latticeChainF_eq_none_of_pass_eq_false F H O S G G' D fuel B B' hp] at h
  exact absurd h (by rw [Option.isSome_none]; decide)

/-- **All potential calls are executed when the forward pass does not reject**: the finite calls
are then exactly the zipped shell chains. -/
theorem latticeChainCallsF_eq_zip_of_pass (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n'))
    (h : latticeChainPassF H O S G G' D fuel B B' = true) :
    latticeChainCallsF H O S G G' D fuel B B' =
      (shellChainF H O G fuel B).zip (shellChainF H O G' fuel B') := by
  induction fuel generalizing B B' with
  | zero => rw [latticeChainCallsF_zero, shellChainF_zero, shellChainF_zero, List.zip_nil_left]
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hB
    · rcases eq_or_ne B' [] with rfl | hB'
      · rfl
      · rw [latticeChainPassF_succ_nil_left H O S G G' D fuel hB'] at h
        exact absurd h (by decide)
    rcases eq_or_ne B' [] with rfl | hB'
    · rw [latticeChainPassF_succ_nil_right H O S G G' D fuel hB] at h
      exact absurd h (by decide)
    rw [latticeChainPassF_succ_of_ne_nil H O S G G' D fuel hB hB', Bool.and_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsig, hsome, hrec⟩ := h
    rw [latticeChainCallsF_succ_of_ne_nil H O S G G' D fuel hB hB', ite_eq_left hsig,
      ite_eq_left hsome, ih _ _ hrec, shellChainF_succ_of_ne_nil H O G fuel hB,
      shellChainF_succ_of_ne_nil H O G' fuel hB', List.zip_cons_cons]

/-- **Congruence in the finite solver**: if two finite solvers agree on the calls executed with
the first one, then the chain recursions agree, and so do their calls and forward passes. So
`latticeChainF` uses `S` only through its values on `latticeChainCallsF`. -/
theorem latticeChainF_congr {S₁ S₂ : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ →
      Option (CosetF n n')} (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n'))
    (h : ∀ p ∈ latticeChainCallsF H O S₁ G G' D fuel B B',
      S₁ D p.1.1 p.1.2 p.2.1 p.2.2 = S₂ D p.1.1 p.1.2 p.2.1 p.2.2) :
    latticeChainF F H O S₁ G G' D fuel B B' = latticeChainF F H O S₂ G G' D fuel B B' ∧
      latticeChainCallsF H O S₁ G G' D fuel B B' = latticeChainCallsF H O S₂ G G' D fuel B B' ∧
        latticeChainPassF H O S₁ G G' D fuel B B' = latticeChainPassF H O S₂ G G' D fuel B B' := by
  induction fuel generalizing B B' with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hB
    · rcases eq_or_ne B' [] with rfl | hB'
      · exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hB'
        exact ⟨rfl, rfl, rfl⟩
    rcases eq_or_ne B' [] with rfl | hB'
    · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hB
      exact ⟨rfl, rfl, rfl⟩
    rw [latticeChainCallsF_succ_of_ne_nil H O S₁ G G' D fuel hB hB'] at h
    rw [latticeChainF_succ_of_ne_nil F H O S₁ G G' D fuel hB hB',
      latticeChainF_succ_of_ne_nil F H O S₂ G G' D fuel hB hB',
      latticeChainCallsF_succ_of_ne_nil H O S₁ G G' D fuel hB hB',
      latticeChainCallsF_succ_of_ne_nil H O S₂ G G' D fuel hB hB',
      latticeChainPassF_succ_of_ne_nil H O S₁ G G' D fuel hB hB',
      latticeChainPassF_succ_of_ne_nil H O S₂ G G' D fuel hB hB']
    by_cases hsig : sigF H O G B = sigF H O G' B'
    · rw [ite_eq_left hsig] at h
      simp only [ite_eq_left hsig, decide_eq_true hsig, Bool.true_and]
      have h0 := h _ List.mem_cons_self
      dsimp only at h0
      rw [← h0]
      rcases hs : S₁ D (shellOf O G B) (sqMinF O G B) (shellOf O G' B') (sqMinF O G' B')
        with _ | C
      · exact ⟨rfl, rfl, rfl⟩
      · rw [hs] at h
        simp only [Option.isSome_some, ↓reduceIte, Bool.true_and] at h ⊢
        obtain ⟨e₁, e₂, e₃⟩ := ih _ _ fun p hp => h p (List.mem_cons_of_mem _ hp)
        rw [e₁, e₂, e₃]
        exact ⟨rfl, rfl, rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp only [ite_eq_right hsig, decide_eq_false hsig, Bool.false_and]

/-- **The executed calls of the lattice call are potential calls**: they form a prefix of the
zipped shell chains `(shellChainF H O G B.length B).zip (shellChainF H O G' B.length B')`, the
finite calls of `latticeTree` (Lemma 19), with no hypothesis. -/
theorem latticeStepCallsF_isPrefix (B : List (Vec n)) (B' : List (Vec n')) :
    latticeStepCallsF H O S G G' B B' <+:
      (shellChainF H O G B.length B).zip (shellChainF H O G' B.length B') := by
  unfold latticeStepCallsF
  split_ifs
  · exact latticeChainCallsF_isPrefix H O S G G' _ _ B B'
  · exact List.nil_prefix

/-- **A forward-pass rejection gives the empty coset** (Algorithm 1.1, lines 2, 8 and 11). -/
theorem latticeStepF_eq_none_of_pass_eq_false {B : List (Vec n)} {B' : List (Vec n')}
    (h : latticeStepPassF H O S G G' B B' = false) : latticeStepF F H O S G G' B B' = none := by
  unfold latticeStepF
  split_ifs with hlen
  · apply latticeChainF_eq_none_of_pass_eq_false
    rw [latticeStepPassF, decide_eq_true hlen, Bool.true_and] at h
    exact h
  · rfl

/-- **No rejection for a nonempty result**: if the lattice call returns a coset, its forward pass
did not reject. -/
theorem latticeStepPassF_eq_true_of_isSome {B : List (Vec n)} {B' : List (Vec n')}
    (h : (latticeStepF F H O S G G' B B').isSome) : latticeStepPassF H O S G G' B B' = true := by
  by_contra hp
  rw [Bool.not_eq_true] at hp
  rw [latticeStepF_eq_none_of_pass_eq_false F H O S G G' hp] at h
  exact absurd h (by rw [Option.isSome_none]; decide)

/-- **The executed calls when no rejection happens**: if the forward pass of the lattice call
does not reject, the finite solver is called exactly on the zipped shell chains, as
`S B.length X q X' q'` for each `((X, q), (X', q'))` of
`(shellChainF H O G B.length B).zip (shellChainF H O G' B.length B')`. -/
theorem latticeStepCallsF_eq_zip_of_pass {B : List (Vec n)} {B' : List (Vec n')}
    (h : latticeStepPassF H O S G G' B B' = true) :
    latticeStepCallsF H O S G G' B B' =
      (shellChainF H O G B.length B).zip (shellChainF H O G' B.length B') := by
  rw [latticeStepPassF, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [latticeStepCallsF, ite_eq_left h.1]
  exact latticeChainCallsF_eq_zip_of_pass H O S G G' _ _ B B' h.2

/-- **The executed calls for a nonempty result** are exactly the zipped shell chains. -/
theorem latticeStepCallsF_eq_zip_of_isSome {B : List (Vec n)} {B' : List (Vec n')}
    (h : (latticeStepF F H O S G G' B B').isSome) :
    latticeStepCallsF H O S G G' B B' =
      (shellChainF H O G B.length B).zip (shellChainF H O G' B.length B') :=
  latticeStepCallsF_eq_zip_of_pass H O S G G' (latticeStepPassF_eq_true_of_isSome F H O S G G' h)

/-- **Congruence in the finite solver**: the lattice call uses `S` only through its values on the
executed calls `latticeStepCallsF`. -/
theorem latticeStepF_congr {S₁ S₂ : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ →
      Option (CosetF n n')} {B : List (Vec n)} {B' : List (Vec n')}
    (h : ∀ p ∈ latticeStepCallsF H O S₁ G G' B B',
      S₁ B.length p.1.1 p.1.2 p.2.1 p.2.2 = S₂ B.length p.1.1 p.1.2 p.2.1 p.2.2) :
    latticeStepF F H O S₁ G G' B B' = latticeStepF F H O S₂ G G' B B' ∧
      latticeStepCallsF H O S₁ G G' B B' = latticeStepCallsF H O S₂ G G' B B' ∧
        latticeStepPassF H O S₁ G G' B B' = latticeStepPassF H O S₂ G G' B B' := by
  unfold latticeStepF latticeStepCallsF latticeStepPassF
  unfold latticeStepCallsF at h
  by_cases hlen : B.length = B'.length
  · rw [ite_eq_left hlen] at h
    obtain ⟨e₁, e₂, e₃⟩ := latticeChainF_congr F H O G G' _ _ B B' h
    simp only [ite_eq_left hlen, decide_eq_true hlen, Bool.true_and]
    exact ⟨e₁, e₂, e₃⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [ite_eq_right hlen, decide_eq_false hlen, Bool.false_and]

end Calls

/-! ### Correctness: Proposition 1 -/

section Correctness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Proposition 1 for the chain recursion**, with the hypothesis on the executed calls: for
independent bases `B`, `B'` of equal length with fuel at least `B.length`, if the finite solver
realizes `Iso(Xr, X'r)` on every executed call `((X, q), (X', q'))`, then the chain recursion
realizes `Iso(K, K')` for `K = latticeOf b B`, `K' = latticeOf b' B'`. -/
theorem optRealizes_latticeChainF_of_calls (F : PointFilter) (H : HermiteOracle)
    (O : VoronoiOracle) (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') (D fuel : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hlen : B.length = B'.length) (hfuel : B.length ≤ fuel)
    (hS : ∀ p ∈ latticeChainCallsF H O S G G' D fuel B B',
      CosetF.OptRealizes G G' b b' (S D p.1.1 p.1.2 p.2.1 p.2.2)
        (pointTransporter (p.1.1.map (realize b)).toFinset (p.2.1.map (realize b')).toFinset)) :
    CosetF.OptRealizes G G' b b' (latticeChainF F H O S G G' D fuel B B')
      (latticeTransporter (latticeOf b B) (latticeOf b' B')) := by
  induction fuel generalizing B B' with
  | zero =>
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hfuel)
    obtain rfl : B' = [] := List.eq_nil_of_length_eq_zero hlen.symm
    exact optRealizes_zeroRankCosetF_nil G G' b b'
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hBne
    · obtain rfl : B' = [] := List.eq_nil_of_length_eq_zero hlen.symm
      exact optRealizes_zeroRankCosetF_nil G G' b b'
    have hB'ne : B' ≠ [] := by
      rintro rfl
      exact hBne (List.eq_nil_of_length_eq_zero hlen)
    have hK := locallyFinite_latticeOf hQ hbQ B
    have hK' := locallyFinite_latticeOf hQ' hbQ' B'
    rw [latticeChainCallsF_succ_of_ne_nil H O S G G' D fuel hBne hB'ne] at hS
    rw [latticeChainF_succ_of_ne_nil F H O S G G' D fuel hBne hB'ne]
    by_cases hsig : sigF H O G B = sigF H O G' B'
    · rw [ite_eq_left hsig] at hS ⊢
      have h₁ := hS _ List.mem_cons_self
      dsimp only at h₁
      rw [toFinset_map_realize_shellOf O hb hbli hB hK,
        toFinset_map_realize_shellOf O hb' hb'li hB' hK'] at h₁
      rcases hs : S D (shellOf O G B) (sqMinF O G B) (shellOf O G' B') (sqMinF O G' B')
        with _ | C
      · rw [hs] at h₁
        rw [liftF_none_left]
        exact latticeTransporter_eq_empty_of_pointTransporter_eq_empty hK hK' h₁
      · rw [hs] at h₁ hS
        simp only [Option.isSome_some, ↓reduceIte] at hS
        have hlen' : (quotientF H O G B).length = (quotientF H O G' B').length := by
          have e₁ := length_quotientF_add_sigF H O hQ hb hbQ hbli hB
          have e₂ := length_quotientF_add_sigF H O hQ' hb' hbQ' hb'li hB'
          rw [hsig] at e₁
          omega
        have hfuel' : (quotientF H O G B).length ≤ fuel := by
          have := length_quotientF_lt H O hQ hb hbQ hbli hB hBne
          omega
        have h₂ := ih (linearIndependent_quotientF H O G B) (linearIndependent_quotientF H O G' B')
          hlen' hfuel' fun p hp => hS p (List.mem_cons_of_mem _ hp)
        rw [latticeOf_quotientF H O hQ hb hbQ hbli hB hK,
          latticeOf_quotientF H O hQ' hb' hbQ' hb'li hB' hK'] at h₂
        exact optRealizes_liftF F O hb hb' hbli hb'li hB hB' hK hK' h₁ h₂
    · rw [ite_eq_right hsig]
      exact latticeTransporter_eq_empty_of_sigF_ne H O hb hb' hbli hb'li hB hB' hK hK' hsig

/-- **Proposition 1** (Algorithm 1.1 computes `Iso(K, K')`), with the hypothesis on the executed
calls: for independent bases `B`, `B'`, if the finite solver realizes `Iso(Xr, X'r)` on every
executed call `((X, q), (X', q'))` of `latticeStepCallsF` (as `S B.length X q X' q'`), then the
lattice call realizes `Iso(K, K')`, `K = latticeOf b B`, `K' = latticeOf b' B'`. -/
theorem optRealizes_latticeStepF_of_calls (F : PointFilter) (H : HermiteOracle)
    (O : VoronoiOracle) (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hS : ∀ p ∈ latticeStepCallsF H O S G G' B B',
      CosetF.OptRealizes G G' b b' (S B.length p.1.1 p.1.2 p.2.1 p.2.2)
        (pointTransporter (p.1.1.map (realize b)).toFinset (p.2.1.map (realize b')).toFinset)) :
    CosetF.OptRealizes G G' b b' (latticeStepF F H O S G G' B B')
      (latticeTransporter (latticeOf b B) (latticeOf b' B')) := by
  by_cases hlen : B.length = B'.length
  · rw [latticeStepF, ite_eq_left hlen]
    rw [latticeStepCallsF, ite_eq_left hlen] at hS
    exact optRealizes_latticeChainF_of_calls F H O S hQ hQ' hb hb' hbQ hbQ' hbli hb'li _ _ hB hB'
      hlen le_rfl hS
  · rw [latticeStepF, ite_eq_right hlen]
    exact latticeTransporter_eq_empty_of_length_ne hbli hb'li hB hB' hlen

/-- **Proposition 1** (Algorithm 1.1 computes `Iso(K, K')`). Let `K = latticeOf b B` and
`K' = latticeOf b' B'` for independent bases `B`, `B'`, and suppose that the finite solver is
correct on every pair of shells of the two projection chains: for each `((X, q), (X', q'))` of
`(shellChainF H O G B.length B).zip (shellChainF H O G' B.length B')` (the shells `X(Kᵢ)`,
`X(K'ᵢ)` with their squared minima), `S B.length X q X' q'` realizes `Iso(Xr, X'r)`. Then the
lattice call `latticeStepF F H O S G G' B B'` realizes `Iso(K, K')`: it is `none` exactly when
`Iso(K, K') = ∅`, and otherwise a valid coset realizing it. -/
theorem optRealizes_latticeStepF (F : PointFilter) (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hS : ∀ p ∈ (shellChainF H O G B.length B).zip (shellChainF H O G' B.length B'),
      CosetF.OptRealizes G G' b b' (S B.length p.1.1 p.1.2 p.2.1 p.2.2)
        (pointTransporter (p.1.1.map (realize b)).toFinset (p.2.1.map (realize b')).toFinset)) :
    CosetF.OptRealizes G G' b b' (latticeStepF F H O S G G' B B')
      (latticeTransporter (latticeOf b B) (latticeOf b' B')) :=
  optRealizes_latticeStepF_of_calls F H O S hQ hQ' hb hb' hbQ hbQ' hbli hb'li hB hB' fun p hp =>
    hS p ((latticeStepCallsF_isPrefix H O S G G' B B').subset hp)

/-- **Proposition 1, the empty case**: under the hypotheses of `optRealizes_latticeStepF`, the
lattice call returns `none` exactly when `Iso(K, K') = ∅`. -/
theorem latticeStepF_eq_none_iff (F : PointFilter) (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hS : ∀ p ∈ (shellChainF H O G B.length B).zip (shellChainF H O G' B.length B'),
      CosetF.OptRealizes G G' b b' (S B.length p.1.1 p.1.2 p.2.1 p.2.2)
        (pointTransporter (p.1.1.map (realize b)).toFinset (p.2.1.map (realize b')).toFinset)) :
    latticeStepF F H O S G G' B B' = none ↔
      latticeTransporter (latticeOf b B) (latticeOf b' B') = ∅ :=
  (optRealizes_latticeStepF F H O S hQ hQ' hb hb' hbQ hbQ' hbli hb'li hB hB' hS).eq_none_iff hb hb'

/-- **Proposition 1, the coset**: under the hypotheses of `optRealizes_latticeStepF`, an output
of the lattice call is a valid coset realizing `Iso(K, K')` on `⟨K⟩ → ⟨K'⟩`. -/
theorem latticeStepF_eq_some (F : PointFilter) (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hS : ∀ p ∈ (shellChainF H O G B.length B).zip (shellChainF H O G' B.length B'),
      CosetF.OptRealizes G G' b b' (S B.length p.1.1 p.1.2 p.2.1 p.2.2)
        (pointTransporter (p.1.1.map (realize b)).toFinset (p.2.1.map (realize b')).toFinset))
    {C : CosetF n n'} (h : latticeStepF F H O S G G' B B' = some C) :
    C.Valid G G' ∧ C.Realizes b b' (latticeSpan (latticeOf b B)) (latticeSpan (latticeOf b' B'))
      (latticeTransporter (latticeOf b B) (latticeOf b' B')) := by
  have key := optRealizes_latticeStepF F H O S hQ hQ' hb hb' hbQ hbQ' hbli hb'li hB hB' hS
  rw [h] at key
  exact key

/-- **An isometry passes every forward test** (Proposition 1: "An isometry on the original pair
... passes each signature, shell and lattice test"): under the hypotheses of
`optRealizes_latticeStepF`, if `Iso(K, K')` is nonempty, then the forward pass does not reject,
and the finite solver is called on all of the zipped shell chains
(`latticeStepCallsF_eq_zip_of_pass`). -/
theorem latticeStepPassF_eq_true_of_nonempty (F : PointFilter) (H : HermiteOracle)
    (O : VoronoiOracle) (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hS : ∀ p ∈ (shellChainF H O G B.length B).zip (shellChainF H O G' B.length B'),
      CosetF.OptRealizes G G' b b' (S B.length p.1.1 p.1.2 p.2.1 p.2.2)
        (pointTransporter (p.1.1.map (realize b)).toFinset (p.2.1.map (realize b')).toFinset))
    (hne : (latticeTransporter (latticeOf b B) (latticeOf b' B')).Nonempty) :
    latticeStepPassF H O S G G' B B' = true := by
  apply latticeStepPassF_eq_true_of_isSome F H O S G G'
  rw [Option.isSome_iff_ne_none]
  intro h0
  rw [latticeStepF_eq_none_iff F H O S hQ hQ' hb hb' hbQ hbQ' hbli hb'li hB hB' hS] at h0
  exact hne.ne_empty h0

end Correctness

/-! ### The executed calls and the potential call tree -/

section PotentialTree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The zipped shell chains, realized**: realizing each entry (`realizeEntry`: the shell as a
`Finset`, the radius `√q`) gives the zipped Layer-2 chains `shellChain`. -/
theorem map_realizeEntry_zip_shellChainF (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') (fuel : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get) :
    ((shellChainF H O G fuel B).zip (shellChainF H O G' fuel B')).map
        (Prod.map (realizeEntry b) (realizeEntry b')) =
      (shellChain fuel (latticeOf b B)).zip (shellChain fuel (latticeOf b' B')) := by
  rw [← List.zip_map, map_realizeEntry_shellChainF H O hQ hb hbQ hbli fuel hB,
    map_realizeEntry_shellChainF H O hQ' hb' hbQ' hb'li fuel hB']

/-- **The lattice node of the potential call tree, in Level-F terms**: the children of
`latticeTree (m + 1) K K'` (`K = latticeOf b B`, `K' = latticeOf b' B'`) are the finite trees
`finiteTree m D Xr ρ X'r ρ'` of the realized entries of the zipped Level-F shell chains, with
`D = B.length` the rank. -/
theorem latticeTree_succ_latticeOf (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get) (m : ℕ) :
    latticeTree (m + 1) (latticeOf b B) (latticeOf b' B') =
      .lattice B.length
        (((shellChainF H O G B.length B).zip (shellChainF H O G' B.length B')).map fun p =>
          finiteTree m B.length (realizeEntry b p.1).1 (realizeEntry b p.1).2
            (realizeEntry b' p.2).1 (realizeEntry b' p.2).2) := by
  rw [latticeTree, ← length_eq_finrank hbli hB,
    ← map_realizeEntry_zip_shellChainF H O hQ hQ' hb hb' hbQ hbQ' hbli hb'li _ hB hB',
    List.map_map]
  rfl

/-- **The executed calls, realized**: when the forward pass does not reject, the realized
arguments of the finite calls of the lattice call are exactly the zipped Layer-2 chains of the
lattice node of `latticeTree`, `(shellChain D K).zip (shellChain D K')` with `D = rk K`. -/
theorem map_realizeEntry_latticeStepCallsF (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hpass : latticeStepPassF H O S G G' B B' = true) :
    (latticeStepCallsF H O S G G' B B').map (Prod.map (realizeEntry b) (realizeEntry b')) =
      (shellChain (Module.finrank ℝ (latticeSpan (latticeOf b B))) (latticeOf b B)).zip
        (shellChain (Module.finrank ℝ (latticeSpan (latticeOf b B))) (latticeOf b' B')) := by
  rw [latticeStepCallsF_eq_zip_of_pass H O S G G' hpass, ← length_eq_finrank hbli hB]
  exact map_realizeEntry_zip_shellChainF H O hQ hQ' hb hb' hbQ hbQ' hbli hb'li _ hB hB'

/-- **The executed calls are the children of the potential tree** (Lemma 19): when the forward
pass does not reject, the children of the lattice node `latticeTree (m + 1) K K'` are exactly the
finite trees of the realized executed calls. -/
theorem latticeTree_succ_eq_map_latticeStepCallsF (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hpass : latticeStepPassF H O S G G' B B' = true) (m : ℕ) :
    latticeTree (m + 1) (latticeOf b B) (latticeOf b' B') =
      .lattice B.length ((latticeStepCallsF H O S G G' B B').map fun p =>
        finiteTree m B.length (realizeEntry b p.1).1 (realizeEntry b p.1).2
          (realizeEntry b' p.2).1 (realizeEntry b' p.2).2) := by
  rw [latticeStepCallsF_eq_zip_of_pass H O S G G' hpass]
  exact latticeTree_succ_latticeOf H O hQ hQ' hb hb' hbQ hbQ' hbli hb'li hB hB' m

/-- **The executed calls are among the children of the potential tree** (Lemma 19: "early
rejections only remove calls"): in every case, the finite trees of the realized executed calls
form a prefix of the children of the lattice node `latticeTree (m + 1) K K'`. -/
theorem exists_latticeTree_succ_eq_append (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hb'li : LinearIndependent ℝ b') {B : List (Vec n)} {B' : List (Vec n')}
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get) (m : ℕ) :
    ∃ rest : List CallTree, latticeTree (m + 1) (latticeOf b B) (latticeOf b' B') =
      .lattice B.length (((latticeStepCallsF H O S G G' B B').map fun p =>
        finiteTree m B.length (realizeEntry b p.1).1 (realizeEntry b p.1).2
          (realizeEntry b' p.2).1 (realizeEntry b' p.2).2) ++ rest) := by
  obtain ⟨t, ht⟩ := latticeStepCallsF_isPrefix H O S G G' B B'
  refine ⟨t.map fun p => finiteTree m B.length (realizeEntry b p.1).1 (realizeEntry b p.1).2
    (realizeEntry b' p.2).1 (realizeEntry b' p.2).2, ?_⟩
  rw [latticeTree_succ_latticeOf H O hQ hQ' hb hb' hbQ hbQ' hbli hb'li hB hB' m, ← ht,
    List.map_append]

end PotentialTree

end SingleExponentialLIP.Algorithm
