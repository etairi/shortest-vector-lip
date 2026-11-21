import Mathlib

/-!
# Subspace dichotomy (Lemma 7)

This file formalizes the mathematical content of Lemma 7 (*Subspace dichotomy*, §3.2) of the
paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*.

Let `V` be a vector space of dimension `d` over a field `K` and let `(U_i)_{i ∈ ι}` be a finite
indexed family of subspaces, with `R = Σ_i dim U_i` and `m = |ι|`. The proof of Lemma 7
considers, over the lattice of subspaces of `V`, the objective of Eq. (10),

`f(W) = d Σ_i dim(U_i ∩ W) − R dim W`,  `δ = max_{W ≤ V} f(W)`.

## Main definitions

* `SingleExponentialLIP.totalRank`: `R = Σ_i dim U_i`.
* `SingleExponentialLIP.dichotomyObjective`: the objective `f` of Eq. (10).
* `SingleExponentialLIP.dichotomyMax`: its maximum `δ`, defined as a supremum in `ℤ`; it is
  attained since `f ≤ d R`.
* `SingleExponentialLIP.leastMaximizer`: the least maximizer `W*`, defined as the intersection
  of all maximizers.

## Main results

* `dichotomyObjective_supermodular`: `f(W) + f(T) ≤ f(W + T) + f(W ∩ T)`.
* `dichotomyObjective_bot`, `dichotomyObjective_top`: `f(0) = f(V) = 0`, so `δ ≥ 0`
  (`dichotomyMax_nonneg`).
* `dichotomyObjective_leastMaximizer`, `leastMaximizer_le` (together `isLeast_leastMaximizer`):
  `W*` is a maximizer and lies in every maximizer. Maximizers are closed under intersection
  (`dichotomyObjective_inf_eq_dichotomyMax`), and a maximizer of minimum dimension lies in all
  of them (`exists_maximizer_le_maximizers`).
* `leastMaximizer_ne_bot_and_ne_top`: the first alternative of Lemma 7; if `δ > 0` then
  `0 < W* < V`.
* `leastMaximizer_eq_bot_iff`: `W* = 0` exactly when `δ = 0`.
* `exists_le_finrank_sup_sub`: the second alternative of Lemma 7; if `δ = 0` then every
  subspace `T` with `dim T < d/2` has an index `i` with `dim(T + U_i) − dim T ≥ R/(2m)`.
* `leastMaximizer_map`: the cut `W*` is intrinsic, i.e. carried to its counterpart by every
  isomorphism of indexed families (a linear equivalence of the ambient spaces together with a
  reindexing of the families), since such an isomorphism preserves the objective and its maximum
  (`dichotomyObjective_map`, `dichotomyMax_eq_of_map_eq`).

## Scope

Only the mathematical content of the lemma is formalized. The polynomial-time computation of
`W*` through operator Sinkhorn scaling [FSG23] and the height bound for its basis are not. The
paper works over `ℚ` and assumes `R > 0`; neither assumption is needed here.

The definition `totalRank` depends on `Module.finrank` and so has no executable code; the file is
a `noncomputable section`.
-/

noncomputable section

namespace SingleExponentialLIP

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {ι : Type*} [Fintype ι]

/-- `R = Σ_i dim U_i`. -/
def totalRank (U : ι → Submodule K V) : ℕ := ∑ i, Module.finrank K (U i)

/-- The objective `f(W) = d Σ_i dim(U_i ∩ W) − R dim W` of Eq. (10), with `d = dim V`. -/
noncomputable def dichotomyObjective (U : ι → Submodule K V) (W : Submodule K V) : ℤ :=
  (Module.finrank K V : ℤ) * ∑ i, (Module.finrank K ↥(U i ⊓ W) : ℤ) -
    (totalRank U : ℤ) * (Module.finrank K W : ℤ)

/-- The objective of Eq. (10) is bounded above by `d R`. -/
theorem dichotomyObjective_le_finrank_mul_totalRank (U : ι → Submodule K V)
    (W : Submodule K V) :
    dichotomyObjective U W ≤ (Module.finrank K V : ℤ) * (totalRank U : ℤ) := by
  have hA : ∑ i, (Module.finrank K ↥(U i ⊓ W) : ℤ) ≤ (totalRank U : ℤ) := by
    rw [totalRank, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left)
  have hd : (0 : ℤ) ≤ (Module.finrank K V : ℤ) := Int.natCast_nonneg _
  have hRW : (0 : ℤ) ≤ (totalRank U : ℤ) * (Module.finrank K W : ℤ) := by positivity
  have hdA := mul_le_mul_of_nonneg_left hA hd
  unfold dichotomyObjective
  linarith

/-- The values of the objective of Eq. (10) are bounded above. -/
theorem bddAbove_range_dichotomyObjective (U : ι → Submodule K V) :
    BddAbove (Set.range (dichotomyObjective U)) := by
  refine ⟨(Module.finrank K V : ℤ) * (totalRank U : ℤ), ?_⟩
  rintro _ ⟨W, rfl⟩
  exact dichotomyObjective_le_finrank_mul_totalRank U W

/-- The maximum `δ = max_{W ≤ V} f(W)` of the objective of Eq. (10), as a supremum in `ℤ`. It
is attained (`exists_dichotomyObjective_eq_dichotomyMax`). -/
noncomputable def dichotomyMax (U : ι → Submodule K V) : ℤ :=
  sSup (Set.range (dichotomyObjective U))

/-- The least maximizer `W*` of the objective of Eq. (10), defined as the intersection of all
maximizers. It is itself a maximizer (`dichotomyObjective_leastMaximizer`). -/
noncomputable def leastMaximizer (U : ι → Submodule K V) : Submodule K V :=
  sInf {W | dichotomyObjective U W = dichotomyMax U}

/-- For subspaces `P, W, T`:
`dim(P ∩ W) + dim(P ∩ T) ≤ dim(P ∩ (W + T)) + dim(P ∩ (W ∩ T))`. This is the dimension formula
for `P ∩ W` and `P ∩ T` together with `(P ∩ W) + (P ∩ T) ⊆ P ∩ (W + T)`. -/
theorem finrank_inf_add_finrank_inf_le (P W T : Submodule K V) :
    Module.finrank K ↥(P ⊓ W) + Module.finrank K ↥(P ⊓ T) ≤
      Module.finrank K ↥(P ⊓ (W ⊔ T)) + Module.finrank K ↥(P ⊓ (W ⊓ T)) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ W) (P ⊓ T), ← inf_inf_distrib_left P W T]
  exact Nat.add_le_add_right (Submodule.finrank_mono
    (sup_le (inf_le_inf_left P le_sup_left) (inf_le_inf_left P le_sup_right))) _

/-- Supermodularity of the objective of Eq. (10): `f(W) + f(T) ≤ f(W + T) + f(W ∩ T)`. -/
theorem dichotomyObjective_supermodular (U : ι → Submodule K V) (W T : Submodule K V) :
    dichotomyObjective U W + dichotomyObjective U T ≤
      dichotomyObjective U (W ⊔ T) + dichotomyObjective U (W ⊓ T) := by
  have hdim : (Module.finrank K ↥(W ⊔ T) : ℤ) + Module.finrank K ↥(W ⊓ T) =
      Module.finrank K W + Module.finrank K T := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq W T
  have hsum : ∑ i, (Module.finrank K ↥(U i ⊓ W) : ℤ) + ∑ i, (Module.finrank K ↥(U i ⊓ T) : ℤ) ≤
      ∑ i, (Module.finrank K ↥(U i ⊓ (W ⊔ T)) : ℤ) +
        ∑ i, (Module.finrank K ↥(U i ⊓ (W ⊓ T)) : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by exact_mod_cast finrank_inf_add_finrank_inf_le (U i) W T
  have hd : (0 : ℤ) ≤ (Module.finrank K V : ℤ) := Int.natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsum hd
  have h2 : (totalRank U : ℤ) * Module.finrank K ↥(W ⊔ T) +
      (totalRank U : ℤ) * Module.finrank K ↥(W ⊓ T) =
      (totalRank U : ℤ) * Module.finrank K W + (totalRank U : ℤ) * Module.finrank K T := by
    rw [← mul_add, ← mul_add, hdim]
  unfold dichotomyObjective
  linarith

omit [FiniteDimensional K V] in
/-- `f(0) = 0`. -/
theorem dichotomyObjective_bot (U : ι → Submodule K V) : dichotomyObjective U ⊥ = 0 := by
  have h : ∀ i, (Module.finrank K ↥(U i ⊓ ⊥) : ℤ) = 0 := fun i => by
    rw [inf_bot_eq, finrank_bot, Nat.cast_zero]
  simp only [dichotomyObjective, h, Finset.sum_const_zero, finrank_bot, Nat.cast_zero, mul_zero,
    sub_zero]

omit [FiniteDimensional K V] in
/-- `f(V) = 0`. -/
theorem dichotomyObjective_top (U : ι → Submodule K V) : dichotomyObjective U ⊤ = 0 := by
  have h : ∀ i, (Module.finrank K ↥(U i ⊓ ⊤) : ℤ) = Module.finrank K (U i) := fun i => by
    rw [inf_top_eq]
  simp only [dichotomyObjective, h, finrank_top, totalRank, Nat.cast_sum]
  ring

/-- Every value of the objective is at most `δ`. -/
theorem dichotomyObjective_le_dichotomyMax (U : ι → Submodule K V) (W : Submodule K V) :
    dichotomyObjective U W ≤ dichotomyMax U :=
  le_csSup (bddAbove_range_dichotomyObjective U) (Set.mem_range_self W)

/-- The maximum `δ` is attained. -/
theorem exists_dichotomyObjective_eq_dichotomyMax (U : ι → Submodule K V) :
    ∃ W, dichotomyObjective U W = dichotomyMax U :=
  Set.mem_range.1 (Int.csSup_mem (Set.range_nonempty _) (bddAbove_range_dichotomyObjective U))

/-- `δ ≥ 0`, since `f(0) = 0`. -/
theorem dichotomyMax_nonneg (U : ι → Submodule K V) : 0 ≤ dichotomyMax U :=
  (dichotomyObjective_bot U).ge.trans (dichotomyObjective_le_dichotomyMax U ⊥)

/-- Maximizers of the objective are closed under intersection. -/
theorem dichotomyObjective_inf_eq_dichotomyMax (U : ι → Submodule K V) {W T : Submodule K V}
    (hW : dichotomyObjective U W = dichotomyMax U)
    (hT : dichotomyObjective U T = dichotomyMax U) :
    dichotomyObjective U (W ⊓ T) = dichotomyMax U := by
  have h := dichotomyObjective_supermodular U W T
  have h1 := dichotomyObjective_le_dichotomyMax U (W ⊔ T)
  have h2 := dichotomyObjective_le_dichotomyMax U (W ⊓ T)
  omega

/-- Maximizers of the objective are closed under sums. -/
theorem dichotomyObjective_sup_eq_dichotomyMax (U : ι → Submodule K V) {W T : Submodule K V}
    (hW : dichotomyObjective U W = dichotomyMax U)
    (hT : dichotomyObjective U T = dichotomyMax U) :
    dichotomyObjective U (W ⊔ T) = dichotomyMax U := by
  have h := dichotomyObjective_supermodular U W T
  have h1 := dichotomyObjective_le_dichotomyMax U (W ⊔ T)
  have h2 := dichotomyObjective_le_dichotomyMax U (W ⊓ T)
  omega

/-- A maximizer of minimum dimension lies in every maximizer. -/
theorem exists_maximizer_le_maximizers (U : ι → Submodule K V) :
    ∃ W₀, dichotomyObjective U W₀ = dichotomyMax U ∧
      ∀ W, dichotomyObjective U W = dichotomyMax U → W₀ ≤ W := by
  classical
  have hex : ∃ n, ∃ W, dichotomyObjective U W = dichotomyMax U ∧ Module.finrank K W = n := by
    obtain ⟨W, hW⟩ := exists_dichotomyObjective_eq_dichotomyMax U
    exact ⟨_, W, hW, rfl⟩
  obtain ⟨W₀, hW₀, hn⟩ := Nat.find_spec hex
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  have hmin : Nat.find hex ≤ Module.finrank K ↥(W₀ ⊓ W) :=
    Nat.find_min' hex ⟨W₀ ⊓ W, dichotomyObjective_inf_eq_dichotomyMax U hW₀ hW, rfl⟩
  have heq : W₀ ⊓ W = W₀ := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact inf_eq_left.mp heq

/-- `W*` is the least element of the set of maximizers. -/
theorem isLeast_leastMaximizer (U : ι → Submodule K V) :
    IsLeast {W | dichotomyObjective U W = dichotomyMax U} (leastMaximizer U) := by
  obtain ⟨W₀, h₀, hle⟩ := exists_maximizer_le_maximizers U
  have hW₀ : leastMaximizer U = W₀ := le_antisymm (sInf_le h₀) (le_sInf hle)
  rw [hW₀]
  exact ⟨h₀, hle⟩

/-- The least maximizer `W*` is a maximizer: `f(W*) = δ`. -/
theorem dichotomyObjective_leastMaximizer (U : ι → Submodule K V) :
    dichotomyObjective U (leastMaximizer U) = dichotomyMax U :=
  (isLeast_leastMaximizer U).1

omit [FiniteDimensional K V] in
/-- The least maximizer `W*` lies in every maximizer. -/
theorem leastMaximizer_le (U : ι → Submodule K V) {W : Submodule K V}
    (hW : dichotomyObjective U W = dichotomyMax U) : leastMaximizer U ≤ W :=
  sInf_le hW

/-- Lemma 7, first alternative: a positive maximum gives a proper nonzero least maximizer. -/
theorem leastMaximizer_ne_bot_and_ne_top (U : ι → Submodule K V) (h : 0 < dichotomyMax U) :
    leastMaximizer U ≠ ⊥ ∧ leastMaximizer U ≠ ⊤ := by
  have hL := dichotomyObjective_leastMaximizer U
  refine ⟨fun hbot => ?_, fun htop => ?_⟩
  · rw [hbot, dichotomyObjective_bot] at hL
    omega
  · rw [htop, dichotomyObjective_top] at hL
    omega

/-- The least maximizer is zero exactly when the maximum `δ` is zero. -/
theorem leastMaximizer_eq_bot_iff (U : ι → Submodule K V) :
    leastMaximizer U = ⊥ ↔ dichotomyMax U = 0 := by
  constructor
  · intro hbot
    have hL := dichotomyObjective_leastMaximizer U
    rw [hbot, dichotomyObjective_bot] at hL
    exact hL.symm
  · intro h0
    exact le_bot_iff.mp (leastMaximizer_le U (by rw [dichotomyObjective_bot, h0]))

/-- Lemma 7, second alternative: if the maximum is zero, every subspace `T` with
`2 dim T < dim V` admits an index whose span increment is at least `R / (2m)`. -/
theorem exists_le_finrank_sup_sub (U : ι → Submodule K V) (h : dichotomyMax U = 0)
    [Nonempty ι] (T : Submodule K V) (hT : 2 * Module.finrank K T < Module.finrank K V) :
    ∃ i, (totalRank U : ℚ) / (2 * Fintype.card ι) ≤
      (Module.finrank K ↥(T ⊔ U i) : ℚ) - Module.finrank K T := by
  -- `f(T) ≤ δ = 0` gives `d S ≤ R dim T`, where `S = Σ_i dim(U_i ∩ T)`.
  have hfT : dichotomyObjective U T ≤ 0 := (dichotomyObjective_le_dichotomyMax U T).trans h.le
  have hkey : Module.finrank K V * ∑ i, Module.finrank K ↥(U i ⊓ T) ≤
      totalRank U * Module.finrank K T := by
    have hZ : (Module.finrank K V : ℤ) * ∑ i, (Module.finrank K ↥(U i ⊓ T) : ℤ) ≤
        (totalRank U : ℤ) * Module.finrank K T := by
      unfold dichotomyObjective at hfT
      linarith
    exact_mod_cast hZ
  -- Since `2 dim T < d`, this gives `2 S ≤ R`.
  have h2S : 2 * ∑ i, Module.finrank K ↥(U i ⊓ T) ≤ totalRank U := by
    have hd : 0 < Module.finrank K V := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hd
    calc Module.finrank K V * (2 * ∑ i, Module.finrank K ↥(U i ⊓ T))
        = 2 * (Module.finrank K V * ∑ i, Module.finrank K ↥(U i ⊓ T)) := by ring
      _ ≤ 2 * (totalRank U * Module.finrank K T) := Nat.mul_le_mul_left 2 hkey
      _ = totalRank U * (2 * Module.finrank K T) := by ring
      _ ≤ totalRank U * Module.finrank K V := Nat.mul_le_mul_left _ hT.le
      _ = Module.finrank K V * totalRank U := Nat.mul_comm _ _
  -- The span increment of `U_i` over `T` is `dim U_i − dim(U_i ∩ T)`.
  have hinc : ∀ i, (Module.finrank K ↥(T ⊔ U i) : ℚ) - Module.finrank K T =
      (Module.finrank K (U i) : ℚ) - Module.finrank K ↥(U i ⊓ T) := by
    intro i
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq T (U i)
    rw [inf_comm T (U i)] at h1
    have h2 : (Module.finrank K ↥(T ⊔ U i) : ℚ) + Module.finrank K ↥(U i ⊓ T) =
        Module.finrank K T + Module.finrank K (U i) := by exact_mod_cast h1
    linarith
  -- Hence the increments sum to `R − S`.
  have hsum : ∑ j, ((Module.finrank K ↥(T ⊔ U j) : ℚ) - Module.finrank K T) =
      (totalRank U : ℚ) - ((∑ j, Module.finrank K ↥(U j ⊓ T) : ℕ) : ℚ) := by
    rw [Finset.sum_congr rfl fun j _ => hinc j, Finset.sum_sub_distrib, totalRank, Nat.cast_sum,
      Nat.cast_sum]
  -- Take an index with the largest increment; `m` times it bounds the sum.
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => (Module.finrank K ↥(T ⊔ U j) : ℚ) - Module.finrank K T) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hle : ∑ j, ((Module.finrank K ↥(T ⊔ U j) : ℚ) - Module.finrank K T) ≤
      (Fintype.card ι : ℚ) * ((Module.finrank K ↥(T ⊔ U i) : ℚ) - Module.finrank K T) := by
    calc ∑ j, ((Module.finrank K ↥(T ⊔ U j) : ℚ) - Module.finrank K T)
        ≤ ∑ _j : ι, ((Module.finrank K ↥(T ⊔ U i) : ℚ) - Module.finrank K T) :=
          Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
      _ = (Fintype.card ι : ℚ) * ((Module.finrank K ↥(T ⊔ U i) : ℚ) - Module.finrank K T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h2Sq : 2 * ((∑ j, Module.finrank K ↥(U j ⊓ T) : ℕ) : ℚ) ≤ (totalRank U : ℚ) := by
    exact_mod_cast h2S
  rw [div_le_iff₀ (mul_pos two_pos hm)]
  linarith

section Transport

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
variable {ι' : Type*} [Fintype ι']

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- `R` is preserved by an isomorphism of indexed families. -/
theorem totalRank_eq_of_map_eq (U : ι → Submodule K V) (U' : ι' → Submodule K V')
    (e : V ≃ₗ[K] V') (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i)) :
    totalRank U' = totalRank U := by
  unfold totalRank
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hU i, LinearEquiv.finrank_map_eq]

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- The objective of Eq. (10) is preserved by an isomorphism of indexed families. -/
theorem dichotomyObjective_map (U : ι → Submodule K V) (U' : ι' → Submodule K V')
    (e : V ≃ₗ[K] V') (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i))
    (W : Submodule K V) :
    dichotomyObjective U' (W.map (e : V →ₗ[K] V')) = dichotomyObjective U W := by
  have hsum : ∑ i', (Module.finrank K ↥(U' i' ⊓ W.map (e : V →ₗ[K] V')) : ℤ) =
      ∑ i, (Module.finrank K ↥(U i ⊓ W) : ℤ) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hU i, ← Submodule.map_inf (e : V →ₗ[K] V') e.injective, LinearEquiv.finrank_map_eq]
  unfold dichotomyObjective
  rw [hsum, totalRank_eq_of_map_eq U U' e σ hU, LinearEquiv.finrank_map_eq, ← e.finrank_eq]

/-- The maximum `δ` is preserved by an isomorphism of indexed families. -/
theorem dichotomyMax_eq_of_map_eq (U : ι → Submodule K V) (U' : ι' → Submodule K V')
    (e : V ≃ₗ[K] V') (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i)) :
    dichotomyMax U' = dichotomyMax U := by
  apply le_antisymm
  · obtain ⟨W', hW'⟩ := exists_dichotomyObjective_eq_dichotomyMax U'
    calc dichotomyMax U' = dichotomyObjective U' W' := hW'.symm
      _ = dichotomyObjective U' ((W'.comap (e : V →ₗ[K] V')).map (e : V →ₗ[K] V')) := by
        rw [Submodule.map_comap_eq_of_surjective (f := (e : V →ₗ[K] V')) e.surjective]
      _ = dichotomyObjective U (W'.comap (e : V →ₗ[K] V')) := dichotomyObjective_map U U' e σ hU _
      _ ≤ dichotomyMax U := dichotomyObjective_le_dichotomyMax U _
  · obtain ⟨W, hW⟩ := exists_dichotomyObjective_eq_dichotomyMax U
    calc dichotomyMax U = dichotomyObjective U W := hW.symm
      _ = dichotomyObjective U' (W.map (e : V →ₗ[K] V')) :=
        (dichotomyObjective_map U U' e σ hU W).symm
      _ ≤ dichotomyMax U' := dichotomyObjective_le_dichotomyMax U' _

end Transport

/-- Lemma 7, intrinsic cut: the least maximizer is carried to its counterpart by every
isomorphism of the indexed families (a linear equivalence and a reindexing). -/
theorem leastMaximizer_map {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    {ι' : Type*} [Fintype ι'] (U : ι → Submodule K V) (U' : ι' → Submodule K V')
    (e : V ≃ₗ[K] V') (σ : ι ≃ ι') (hU : ∀ i, (U i).map (e : V →ₗ[K] V') = U' (σ i)) :
    (leastMaximizer U).map (e : V →ₗ[K] V') = leastMaximizer U' := by
  have hδ := dichotomyMax_eq_of_map_eq U U' e σ hU
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply leastMaximizer_le U
    rw [← dichotomyObjective_map U U' e σ hU,
      Submodule.map_comap_eq_of_surjective (f := (e : V →ₗ[K] V')) e.surjective,
      dichotomyObjective_leastMaximizer, hδ]
  · apply leastMaximizer_le U'
    rw [dichotomyObjective_map U U' e σ hU, dichotomyObjective_leastMaximizer, hδ]

end SingleExponentialLIP

end
