import SingleExponentialLIP.Algorithm.ShortestShellF
import SingleExponentialLIP.Algorithm.Lattices
import SingleExponentialLIP.Algorithm.GramRealize
import SingleExponentialLIP.Cost.PotentialTree

/-!
# Level F: the projection chain of Algorithm 1.1

Algorithm 1.1 of the paper builds, for each input lattice `K`, the projection chain `K₀ = K`,
`K_{i+1} = π_{V_i⊥} K_i` with `V_i = V(K_i) = ⟨X(K_i)⟩`, while `K_i ≠ 0` (lines 4–14), and tests
the signatures `sig(K_i) = (λ₁(K_i)², |X(K_i)|, dim V(K_i))` (line 7). The Layer-2 version, used
by the potential call tree, is `shellChain fuel K` (`Cost/PotentialTree.lean`). This module makes
the chain executable (Level F) and proves that it realizes `shellChain`.

A lattice is held by a list `B` of `ℚ`-linearly independent coordinate vectors
(`hB : LinearIndependent ℚ B.get`) with the input Gram matrix `G` as metric, realized as
`latticeOf b B` for a real family `b` with Gram matrix `G`, linearly independent and lying in a
rational form `Q` (the Level-F conventions of `docs/LEVELF_API.md`).

* `shellOf O G B`: the shortest shell `X(K)` (Lemma 2), computed by `shortestShellF` on the
  integer realization `gramRealize (gramOf G B)` of the Gram matrix of `B` (proof of Theorem 2).
  `image_realize_shellOf`: it realizes exactly `shortestShell (latticeOf b B)`. Its members have
  `xᵀ G x = λ₁²` (`form_eq_minNorm_sq_of_mem_shellOf`); it is nonempty for `B ≠ []`
  (`shellOf_ne_nil`), lists each shortest vector once (`nodup_shellOf`), so its length is
  `|X(K)|` (`length_shellOf`), at most `3^{dim V(K)}` (`length_shellOf_le_three_pow`, Lemma 2) and
  at most `2 (2^r − 1)` (`length_shellOf_le`); `spanBasis` of it has `dim V(K)` vectors
  (`length_spanBasis_shellOf`).
* `sqMinF O G B`: the squared minimum, `λ₁(K)²` (`sqMinF_eq`; `0` for `B = []`).
* `quotientF H O G B`: a basis of `J = π_{V⊥} K`, `V = ⟨X(K)⟩` (line 13), by `projBasis`
  (Lemma 1). `latticeOf_quotientF`: it realizes `shellQuotient (latticeOf b B)`. It is linearly
  independent (`linearIndependent_quotientF`), so the recursion stays within the hypotheses.
  **Rank identity** (Proposition 1): `|quotientF H O G B| + dim V(K) = |B|`
  (`length_quotientF_add`), so the rank drops for `B ≠ []` (`length_quotientF_lt`).
* `shellChainF H O G fuel B`: the pairs (shell, squared minimum) along the chain, stopping when
  the basis is empty. **Main result** (`map_realizeEntry_shellChainF`): for every fuel, realizing
  each shell as a `Finset` and each radius as the square root of the squared minimum
  (`realizeEntry`) gives exactly `shellChain fuel (latticeOf b B)`. The chain has at most `|B|`
  entries (`length_shellChainF_le`), the fuel `|B|` suffices (`shellChainF_eq_of_length_le`,
  `shellChain_finrank_eq`), and the shell-span ranks of a complete chain sum to `|B|`
  (`sum_rank_shellChainF`).
* `sigF H O G B = (λ₁², |X|, dim V)`: the signature of line 7, with its realized meaning
  (`sigF_spec`) and the rank identity `|quotientF H O G B| + (sigF H O G B).2.2 = |B|`
  (`length_quotientF_add_sigF`).
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n : ℕ}

/-! ### The executable chain -/

/-- **The shortest shell** `X(K)` of `K = latticeOf b B` (Lemma 2): `shortestShellF` on the integer
realization `gramRealize (gramOf G B)` of the Gram matrix of `B`. -/
def shellOf (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) :
    List (Vec n) :=
  shortestShellF O G B (gramRealize (gramOf G B)).M

/-- **The squared minimum** `λ₁(K)²`: the `G`-norm of the first shell vector (`0` when the shell is
empty, that is, for `B = []`). -/
def sqMinF (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) : ℚ :=
  form G ((shellOf O G B).headD 0) ((shellOf O G B).headD 0)

/-- **The projected lattice** `J = π_{V⊥} K` with `V = ⟨X(K)⟩` (Algorithm 1.1, line 13), as a basis
computed by `projBasis` (Lemma 1). -/
def quotientF (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (B : List (Vec n)) : List (Vec n) :=
  projBasis H G B (shellOf O G B)

/-- **The projection chain** of Algorithm 1.1 (lines 4–14), with fuel: the pairs
(shell, squared minimum) of `K₀ = K`, `K_{i+1} = π_{⟨X(K_i)⟩⊥} K_i`, stopping when the basis is
empty. -/
def shellChainF (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) :
    ℕ → List (Vec n) → List (List (Vec n) × ℚ)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
    (shellOf O G (x :: xs), sqMinF O G (x :: xs)) ::
      shellChainF H O G fuel (quotientF H O G (x :: xs))

/-- **The signature** `sig(K) = (λ₁(K)², |X(K)|, dim V(K))` of Algorithm 1.1, line 7: the squared
minimum, the number of shell vectors, and the rank of the shell span (the length of a basis of the
integer span of the shell, computed by `spanBasis`). -/
def sigF (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (B : List (Vec n)) : ℚ × ℕ × ℕ :=
  (sqMinF O G B, (shellOf O G B).length, (spanBasis H (shellOf O G B)).length)

/-- The chain with no fuel is empty. -/
@[simp]
theorem shellChainF_zero (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (B : List (Vec n)) : shellChainF H O G 0 B = [] := by
  cases B <;> rfl

/-- The chain of the empty basis is empty. -/
@[simp]
theorem shellChainF_succ_nil (H : HermiteOracle) (O : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (fuel : ℕ) : shellChainF H O G (fuel + 1) [] = [] :=
  rfl

/-- One step of the chain for a nonempty basis. -/
theorem shellChainF_succ_of_ne_nil (H : HermiteOracle) (O : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (fuel : ℕ) {B : List (Vec n)} (hB : B ≠ []) :
    shellChainF H O G (fuel + 1) B =
      (shellOf O G B, sqMinF O G B) :: shellChainF H O G fuel (quotientF H O G B) := by
  cases B with
  | nil => exact absurd rfl hB
  | cons x xs => rfl

/-- **The projected basis is independent** (so the recursion stays within the hypotheses). -/
theorem linearIndependent_quotientF (H : HermiteOracle) (O : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) :
    LinearIndependent ℚ (quotientF H O G B).get :=
  linearIndependent_projBasis H G B _

/-! ### Realization of the shell -/

section Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)}

/-- The real span of `latticeOf b L` is the span of the realized list. -/
theorem latticeSpan_latticeOf (b : Fin n → E) (L : List (Vec n)) :
    latticeSpan (latticeOf b L) = span ℝ (realize b '' {x | x ∈ L}) :=
  latticeSpan_closure _

/-- The empty list generates the zero lattice. -/
theorem latticeOf_nil (b : Fin n → E) : latticeOf b [] = ⊥ := by
  rw [latticeOf, eq_bot_iff, AddSubgroup.closure_le]
  rintro _ ⟨x, hx, -⟩
  simp at hx

/-- A nonempty independent list generates a nonzero lattice. -/
theorem exists_ne_zero_latticeOf (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hBne : B ≠ []) : ∃ v ∈ latticeOf b B, v ≠ 0 := by
  have hpos : 0 < B.length := List.length_pos_iff.2 hBne
  have hB0 : B[0] ≠ 0 := hB.ne_zero ⟨0, hpos⟩
  exact ⟨realize b B[0], realize_mem_latticeOf b (List.getElem_mem hpos),
    fun h => hB0 ((realize_eq_zero_iff hbli).1 h)⟩

omit [InnerProductSpace ℝ E] in
/-- `λ₁(K) ≥ 0`. -/
theorem minNorm_nonneg (K : AddSubgroup E) : 0 ≤ minNorm K := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨v, -, -, rfl⟩
  exact norm_nonneg v

omit [InnerProductSpace ℝ E] in
/-- `λ₁(K) = 0` for the zero lattice (an infimum over the empty set). -/
theorem minNorm_eq_zero_of_forall {K : AddSubgroup E} (h : ∀ v ∈ K, v = 0) : minNorm K = 0 := by
  have he : {r : ℝ | ∃ v ∈ K, v ≠ 0 ∧ ‖v‖ = r} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨v, hv, hv0, -⟩
    exact hv0 (h v hv)
  rw [minNorm, he, Real.sInf_empty]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The `Finset` of a mapped list, as a set: the image of its members. -/
theorem coe_toFinset_map [DecidableEq E] (f : Vec n → E) (L : List (Vec n)) :
    ((L.map f).toFinset : Set E) = f '' {x | x ∈ L} := by
  ext y
  rw [List.coe_toFinset]
  constructor
  · intro hy
    have hy' : y ∈ L.map f := hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy'
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact List.mem_map_of_mem hx

/-- The integer realization of the Gram matrix of an independent list: positivity of the scale and
the Gram identity, the hypotheses of `shortestShellF`'s correctness. -/
theorem gramRealize_gramOf_spec (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) :
    (0 : ℚ) < (gramRealize (gramOf G B)).s ∧
      (gramRealize (gramOf G B)).M.map (Int.cast : ℤ → ℚ) *
          ((gramRealize (gramOf G B)).M.map (Int.cast : ℤ → ℚ))ᵀ =
        (((gramRealize (gramOf G B)).s : ℚ) ^ 2) • gramOf G B := by
  obtain ⟨hs, hM, -⟩ := gramRealize_spec (posDef_gramOf hb hbli hB)
  exact ⟨Nat.cast_pos.2 hs, hM⟩

/-- **Lemma 2, shortest shell.** `shellOf O G B` realizes exactly the shortest shell
`X(latticeOf b B)`, for every proof `hK` of local finiteness (for instance
`locallyFinite_latticeOf hQ hbQ B`). -/
theorem image_realize_shellOf (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) :
    realize b '' {x | x ∈ shellOf O G B} = (shortestShell (latticeOf b B) hK : Set E) := by
  obtain ⟨hs, hM⟩ := gramRealize_gramOf_spec hb hbli hB
  exact image_realize_shortestShellF O hb hbli hB hs hM hK

/-- **Lemma 2, shortest shell**, as `Finset`s: the realized list is `X(latticeOf b B)`. -/
theorem toFinset_map_realize_shellOf [DecidableEq E] (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) (hK : LocallyFinite (latticeOf b B)) :
    ((shellOf O G B).map (realize b)).toFinset = shortestShell (latticeOf b B) hK :=
  Finset.coe_injective ((coe_toFinset_map _ _).trans (image_realize_shellOf O hb hbli hB hK))

/-- **Lemma 2, shortest shell.** Every vector `x` of `shellOf O G B` has `xᵀ G x = λ₁²`. -/
theorem form_eq_minNorm_sq_of_mem_shellOf (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) (hK : LocallyFinite (latticeOf b B)) {x : Vec n}
    (hx : x ∈ shellOf O G B) : (form G x x : ℝ) = minNorm (latticeOf b B) ^ 2 := by
  obtain ⟨hs, hM⟩ := gramRealize_gramOf_spec hb hbli hB
  exact form_eq_minNorm_sq O hb hbli hB hs hM hK hx

/-- **Lemma 2, shortest shell.** The shell of a nonempty basis is nonempty. -/
theorem shellOf_ne_nil (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) (hBne : B ≠ []) : shellOf O G B ≠ [] := by
  obtain ⟨hs, hM⟩ := gramRealize_gramOf_spec hb hbli hB
  exact shortestShellF_ne_nil O hb hbli hB hs hM hK hBne

/-- The shell lists each shortest vector once. -/
theorem nodup_shellOf (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) : (shellOf O G B).Nodup := by
  obtain ⟨hs, hM⟩ := gramRealize_gramOf_spec hb hbli hB
  exact nodup_shortestShellF O hb hbli hB hs hM

/-- **Cardinality.** The length of the shell list is `|X(latticeOf b B)|`. -/
theorem length_shellOf (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) :
    (shellOf O G B).length = (shortestShell (latticeOf b B) hK).card := by
  classical
  have hnd : ((shellOf O G B).map (realize b)).Nodup :=
    List.Nodup.map (realize_injective hbli) (nodup_shellOf O hb hbli hB)
  rw [← toFinset_map_realize_shellOf O hb hbli hB hK, List.toFinset_card_of_nodup hnd,
    List.length_map]

/-- **Counting.** The shell has at most `2 (2^r − 1)` vectors, `r = B.length` (it consists of
relevant vectors). -/
theorem length_shellOf_le (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) :
    (shellOf O G B).length ≤ 2 * (2 ^ B.length - 1) := by
  obtain ⟨hs, hM⟩ := gramRealize_gramOf_spec hb hbli hB
  exact (shortestShellF_sublist O G B _).length_le.trans (length_relevantF_le O hb hbli hB hs hM)

/-- **Rank.** A basis of the integer span of the shell has `dim V(K)` vectors,
`V(K) = ⟨X(K)⟩`. -/
theorem length_spanBasis_shellOf (H : HermiteOracle) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) (hK : LocallyFinite (latticeOf b B)) :
    (spanBasis H (shellOf O G B)).length = Module.finrank ℝ (shellSpan (latticeOf b B) hK) := by
  rw [length_spanBasis H hbli, latticeSpan_latticeOf, image_realize_shellOf O hb hbli hB hK]

/-- **Lemma 2, cardinality.** `|X(K)| ≤ 3^{dim V(K)}` for the shell list. -/
theorem length_shellOf_le_three_pow (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) :
    (shellOf O G B).length ≤ 3 ^ Module.finrank ℝ (shellSpan (latticeOf b B) hK) := by
  rw [length_shellOf O hb hbli hB hK]
  by_cases hne : ∃ v ∈ latticeOf b B, v ≠ 0
  · exact card_shortestShell_le hK hne
  · have h0 : (shortestShell (latticeOf b B) hK).card = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv =>
        hne ⟨v, (mem_shortestShell.1 hv).1, (mem_shortestShell.1 hv).2.1⟩)
    rw [h0]
    exact Nat.zero_le _

/-- **The squared minimum.** `sqMinF O G B = λ₁(latticeOf b B)²` (both are `0` for `B = []`). -/
theorem sqMinF_eq (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) :
    (sqMinF O G B : ℝ) = minNorm (latticeOf b B) ^ 2 := by
  rw [sqMinF]
  rcases h : shellOf O G B with _ | ⟨x, l⟩
  · -- an empty shell: the lattice is zero
    have hzero : ∀ v ∈ latticeOf b B, v = 0 := by
      intro v hv
      by_contra hv0
      obtain ⟨w, hw⟩ := shortestShell_nonempty hK ⟨v, hv, hv0⟩
      rw [← Finset.mem_coe, ← image_realize_shellOf O hb hbli hB hK, h] at hw
      obtain ⟨x, hx, -⟩ := hw
      simp at hx
    rw [List.headD_nil, minNorm_eq_zero_of_forall hzero]
    simp [form]
  · rw [List.headD_cons]
    exact form_eq_minNorm_sq_of_mem_shellOf O hb hbli hB hK (by rw [h]; exact List.mem_cons_self)

/-- **The radius.** `√(sqMinF O G B) = λ₁(latticeOf b B)`. -/
theorem sqrt_sqMinF (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) :
    Real.sqrt (sqMinF O G B : ℝ) = minNorm (latticeOf b B) := by
  rw [sqMinF_eq O hb hbli hB hK, Real.sqrt_sq (minNorm_nonneg _)]

/-- **The signature, realized.** `sigF H O G B = (λ₁², |X|, dim V)` for `K = latticeOf b B`,
`X = X(K)`, `V = ⟨X⟩`. -/
theorem sigF_spec (H : HermiteOracle) (O : VoronoiOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get)
    (hK : LocallyFinite (latticeOf b B)) :
    ((sigF H O G B).1 : ℝ) = minNorm (latticeOf b B) ^ 2 ∧
      (sigF H O G B).2.1 = (shortestShell (latticeOf b B) hK).card ∧
        (sigF H O G B).2.2 = Module.finrank ℝ (shellSpan (latticeOf b B) hK) :=
  ⟨sqMinF_eq O hb hbli hB hK, length_shellOf O hb hbli hB hK,
    length_spanBasis_shellOf H O hb hbli hB hK⟩

/-- **Lemma 2 for the signature:** `|X| ≤ 3^{dim V}`. -/
theorem sigF_card_le (H : HermiteOracle) (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) (hK : LocallyFinite (latticeOf b B)) :
    (sigF H O G B).2.1 ≤ 3 ^ (sigF H O G B).2.2 := by
  have h := length_shellOf_le_three_pow O hb hbli hB hK
  rw [← length_spanBasis_shellOf H O hb hbli hB hK] at h
  exact h

/-- The realization of an entry `(X, q)` of the Level-F chain: the realized shell as a `Finset`,
and the radius `√q`. -/
noncomputable def realizeEntry [DecidableEq E] (b : Fin n → E) (p : List (Vec n) × ℚ) :
    Finset E × ℝ :=
  ((p.1.map (realize b)).toFinset, Real.sqrt (p.2 : ℝ))

/-- `realizeEntry` on a pair. -/
theorem realizeEntry_mk [DecidableEq E] (b : Fin n → E) (X : List (Vec n)) (q : ℚ) :
    realizeEntry b (X, q) = ((X.map (realize b)).toFinset, Real.sqrt (q : ℝ)) :=
  rfl

/-- The realized head entry of the chain is `(X(K), λ₁(K))`. -/
theorem realizeEntry_shellOf [DecidableEq E] (O : VoronoiOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hB : LinearIndependent ℚ B.get) (hK : LocallyFinite (latticeOf b B)) :
    realizeEntry b (shellOf O G B, sqMinF O G B) =
      (shortestShell (latticeOf b B) hK, minNorm (latticeOf b B)) := by
  rw [realizeEntry_mk, toFinset_map_realize_shellOf O hb hbli hB hK, sqrt_sqMinF O hb hbli hB hK]

end Realization

/-! ### The projection step and the chain -/

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- One step of the Layer-2 chain for a nonzero lattice. -/
theorem shellChain_succ_of_exists (fuel : ℕ) {K : AddSubgroup E} (hK : LocallyFinite K)
    (hne : ∃ v ∈ K, v ≠ 0) :
    shellChain (fuel + 1) K =
      (shortestShell K hK, minNorm K) :: shellChain fuel (shellQuotient K hK) := by
  rw [shellChain, dite_eq_left (And.intro hK hne)]

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The Layer-2 chain of the zero lattice is empty. -/
theorem shellChain_succ_of_forall (fuel : ℕ) {K : AddSubgroup E} (h : ∀ v ∈ K, v = 0) :
    shellChain (fuel + 1) K = [] := by
  rw [shellChain, dite_eq_right]
  rintro ⟨-, v, hv, hv0⟩
  exact hv0 (h v hv)

/-- **The projected lattice** (Algorithm 1.1, line 13; Lemma 1). `quotientF H O G B` realizes a
basis of `J = π_{V⊥} K` with `V = ⟨X(K)⟩`: the lattice `shellQuotient (latticeOf b B)`. -/
theorem latticeOf_quotientF (H : HermiteOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) (hK : LocallyFinite (latticeOf b B)) :
    latticeOf b (quotientF H O G B) = shellQuotient (latticeOf b B) hK := by
  rw [quotientF, latticeOf_projBasis H hQ hb hbQ B (shellOf O G B),
    image_realize_shellOf O hb hbli hB hK]

/-- **Rank identity** (Proposition 1): `rk J + dim V(K) = rk K` for `J = π_{V(K)⊥} K`, in
coordinates: `|quotientF H O G B| + dim V(K) = |B|`. -/
theorem length_quotientF_add (H : HermiteOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) (hK : LocallyFinite (latticeOf b B)) :
    (quotientF H O G B).length + Module.finrank ℝ (shellSpan (latticeOf b B) hK) = B.length := by
  have hW : span ℝ (realize b '' {x | x ∈ shellOf O G B}) ≤ latticeSpan (latticeOf b B) := by
    rw [image_realize_shellOf O hb hbli hB hK]
    exact shellSpan_le _ hK
  have h := length_projBasis_add H hQ hb hbQ hbli B (shellOf O G B) hW
  rw [image_realize_shellOf O hb hbli hB hK, length_spanBasis H hbli,
    ← length_eq_finrank hbli hB] at h
  exact h

/-- **Rank identity** (Proposition 1), with the rank of the shell span computed by `spanBasis`:
`|quotientF H O G B| + |spanBasis H (shellOf O G B)| = |B|`. -/
theorem length_quotientF_add_sigF (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) :
    (quotientF H O G B).length + (sigF H O G B).2.2 = B.length := by
  have hK := locallyFinite_latticeOf hQ hbQ B
  have h := length_quotientF_add H O hQ hb hbQ hbli hB hK
  rw [← length_spanBasis_shellOf H O hb hbli hB hK] at h
  exact h

/-- **The rank drops** at each step of the chain: `dim V(K) ≥ 1` for `K ≠ 0`. -/
theorem length_quotientF_lt (H : HermiteOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) (hBne : B ≠ []) :
    (quotientF H O G B).length < B.length := by
  have hK := locallyFinite_latticeOf hQ hbQ B
  have h := length_quotientF_add H O hQ hb hbQ hbli hB hK
  obtain ⟨w, hw⟩ := shortestShell_nonempty hK (exists_ne_zero_latticeOf hbli hB hBne)
  have hw0 : w ≠ 0 := (mem_shortestShell.1 hw).2.1
  have h1 : Module.finrank ℝ (span ℝ {w}) = 1 := finrank_span_singleton hw0
  have h2 : span ℝ {w} ≤ shellSpan (latticeOf b B) hK :=
    span_le.2 (Set.singleton_subset_iff.2 (subset_span (Finset.mem_coe.2 hw)))
  have h3 : Module.finrank ℝ (span ℝ {w}) ≤ Module.finrank ℝ (shellSpan (latticeOf b B) hK) :=
    Submodule.finrank_mono h2
  omega

/-- **The projection chain, realized** (Algorithm 1.1, lines 4–14). For every fuel and every
independent basis `B`, the Level-F chain realizes the Layer-2 chain: each shell, realized as a
`Finset`, is the shortest shell `X(K_i)`, and each radius `√(λ₁(K_i)²)` is `λ₁(K_i)`. -/
theorem map_realizeEntry_shellChainF [DecidableEq E] (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (fuel : ℕ) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) :
    (shellChainF H O G fuel B).map (realizeEntry b) = shellChain fuel (latticeOf b B) := by
  induction fuel generalizing B with
  | zero => rw [shellChainF_zero, List.map_nil, shellChain]
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hBne
    · rw [shellChainF_succ_nil, List.map_nil, shellChain_succ_of_forall fuel]
      intro v hv
      rwa [latticeOf_nil, AddSubgroup.mem_bot] at hv
    · have hK := locallyFinite_latticeOf hQ hbQ B
      rw [shellChainF_succ_of_ne_nil H O G fuel hBne, List.map_cons,
        shellChain_succ_of_exists fuel hK (exists_ne_zero_latticeOf hbli hB hBne),
        realizeEntry_shellOf O hb hbli hB hK, ih (B := quotientF H O G B)
          (linearIndependent_quotientF H O G B),
        latticeOf_quotientF H O hQ hb hbQ hbli hB hK]

/-- **Length of the chain.** The chain has at most `|B| = rk K` entries, for every fuel. -/
theorem length_shellChainF_le (H : HermiteOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (fuel : ℕ) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) :
    (shellChainF H O G fuel B).length ≤ B.length := by
  induction fuel generalizing B with
  | zero => simp
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hBne
    · simp
    · rw [shellChainF_succ_of_ne_nil H O G fuel hBne, List.length_cons]
      have h1 := ih (B := quotientF H O G B) (linearIndependent_quotientF H O G B)
      have h2 := length_quotientF_lt H O hQ hb hbQ hbli hB hBne
      omega

/-- **Rank identity along the chain** (Proposition 1): with fuel at least `|B|`, the ranks
`dim V(K_i)` of the shell spans along the chain sum to `|B| = rk K`. -/
theorem sum_rank_shellChainF (H : HermiteOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (fuel : ℕ) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) (hfuel : B.length ≤ fuel) :
    ((shellChainF H O G fuel B).map fun p => (spanBasis H p.1).length).sum = B.length := by
  induction fuel generalizing B with
  | zero =>
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hfuel)
    simp
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hBne
    · simp
    · have hlt := length_quotientF_lt H O hQ hb hbQ hbli hB hBne
      rw [shellChainF_succ_of_ne_nil H O G fuel hBne, List.map_cons, List.sum_cons,
        ih (B := quotientF H O G B) (linearIndependent_quotientF H O G B) (by omega)]
      have h := length_quotientF_add_sigF H O hQ hb hbQ hbli hB
      exact (Nat.add_comm _ _).trans h

/-- **Enough fuel.** With fuel at least `|B|` the chain is complete: it does not depend on the
fuel. -/
theorem shellChainF_eq_of_length_le (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {fuel₁ fuel₂ : ℕ} {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) (h₁ : B.length ≤ fuel₁) (h₂ : B.length ≤ fuel₂) :
    shellChainF H O G fuel₁ B = shellChainF H O G fuel₂ B := by
  induction fuel₁ generalizing fuel₂ B with
  | zero =>
    obtain rfl : B = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h₁)
    cases fuel₂ <;> rfl
  | succ f ih =>
    rcases eq_or_ne B [] with rfl | hBne
    · cases fuel₂ <;> rfl
    · have hpos : 0 < B.length := List.length_pos_iff.2 hBne
      obtain ⟨k, rfl⟩ : ∃ k, fuel₂ = k + 1 := ⟨fuel₂ - 1, by omega⟩
      have hlt := length_quotientF_lt H O hQ hb hbQ hbli hB hBne
      rw [shellChainF_succ_of_ne_nil H O G f hBne, shellChainF_succ_of_ne_nil H O G k hBne,
        ih (fuel₂ := k) (B := quotientF H O G B) (linearIndependent_quotientF H O G B)
          (by omega) (by omega)]

/-- **The chain of a lattice call**, as in the potential call tree (`latticeTree`): the Layer-2
chain with fuel `rk K` is the realized Level-F chain with fuel `|B|`. -/
theorem shellChain_finrank_eq [DecidableEq E] (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) :
    shellChain (Module.finrank ℝ (latticeSpan (latticeOf b B))) (latticeOf b B) =
      (shellChainF H O G B.length B).map (realizeEntry b) := by
  rw [← length_eq_finrank hbli hB, map_realizeEntry_shellChainF H O hQ hb hbQ hbli _ hB]

end Chain

end SingleExponentialLIP.Algorithm
