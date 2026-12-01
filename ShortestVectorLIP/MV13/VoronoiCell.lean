import ShortestVectorLIP.MV13.CVPP
import ShortestVectorLIP.MV13.RankReduce

/-!
# MV13.VoronoiCell

[MV13, §4.3]: correctness of `VRelevant` (Algorithm 2, repaired), `VFilter` and `VoronoiCell`
(Algorithm 3) on integer bases: Lemma 4.8, Lemma 4.9 and Theorem 4.10. New (the superlattice-svp
formalization stops at Lemma 4.7).

All lattices are `L(B)` for integer rows `B`, linearly independent over `ℤ`, read in
`Euclidean m` through `toE`; relevant vectors are MV13's (`relevantSet`, Voronoi's criterion,
which is MV13's minimal defining set by Theorem 3.2, `MV13.Relevant`).

* `lemma_4_8`: `VRelevant(B_n, V(Λ_{n−1}))` returns `2ⁿ` lattice vectors containing a shortest
  vector of every coset `x + 2Λ_n`. This needs the repaired call `RankReduce(B_n c, 2B_n,
  CVPP(·, 2V_{n−1}))` (`vRelevantZ`): the oracle `CVPP(·, 2V_{n−1})` solves CVP in `2Λ_{n−1}`
  (Theorem 4.2, with `V(2Λ) = 2V(Λ)`), which is the sublattice of the basis `2B_n` that `RankReduce`
  needs (Lemma 4.7).
* `vFilter_obs1`, `vFilter_obs2`: MV13's two observations in the proof of Lemma 4.9; the second
  uses `V(Λ) = ⋂_{v ∈ V} H_v` (`openCell_iff_relevant`). `lemma_4_9`: `VFilter` returns exactly
  the relevant vectors, each once (`vFilter_spec`).
* `relevant_mem_pm`: by Theorem 3.2, `±U` contains every relevant vector (the proof of
  Theorem 4.10). `voronoiLevels_spec`, `theorem_4_10`: `VoronoiCell` returns the relevant vectors of
  `L(B)`, each once. Correctness needs no reduction of the basis; LLL only bounds the running time
  (`MV13.Bounds`).
* `length_le_of_relevant` (`|V(Λ)| ≤ 2(2ᵏ − 1)`, from `ncard_relevantSet_le`) and
  `dot_self_le_of_relevant` (`‖v‖² ≤ Σᵢ ‖bᵢ‖²` for every relevant `v` and any basis: `v/2 ∈ V̄(Λ)`
  and nearest-plane rounding), the bounds behind the output size of the oracle.
* `mem_relevantSet_rowsE_iff`: Voronoi's criterion for integer vectors, the bridge to
  `Algorithm.IsRelevantInt`.
* `linIndepTest_iff`, `mv13Run_spec`, `mv13Run_of_not`: `mv13Run` on arbitrary integer input lists
  the relevant vectors, each once, when the rows are linearly independent, and is `[]` otherwise.
-/

noncomputable section

open Set Submodule InnerProductSpace

namespace ShortestVectorLIP.MV13

open ShortestVectorLIP.LLL (toK vecK gso gsNormSq lllInt)

variable {m r : ℕ}

/-! ## Scaling by `2` -/

theorem rowsE_two_smul (B : Fin r → Fin m → ℤ) :
    rowsE (fun i => (2 : ℤ) • B i) = fun i => (2 : ℝ) • rowsE B i := by
  funext i
  simp only [rowsE, toE_zsmul]
  norm_num

theorem linearIndependent_two_smul {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    LinearIndependent ℤ (fun i => (2 : ℤ) • B i) := by
  refine linearIndependent_of_rowsE ?_
  rw [rowsE_two_smul]
  have h := (linearIndependent_rowsE hB).units_smul (fun _ => Units.mk0 (2 : ℝ) two_ne_zero)
  convert h using 1
  funext i
  simp [Units.smul_def]

/-- The relevant vectors of `2Λ` are `2V(Λ)` (integer form). -/
theorem mem_map_two_smul_iff {B : Fin r → Fin m → ℤ} {V : List (Fin m → ℤ)}
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) (v : Fin m → ℤ) :
    v ∈ V.map ((2 : ℤ) • ·) ↔
      toE v ∈ relevantSet (latOf (rowsE (fun i => (2 : ℤ) • B i))) := by
  rw [rowsE_two_smul, mem_relevantSet_smul_iff two_ne_zero]
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨toE w, (hV w).mp hw, by rw [toE_zsmul]; norm_num⟩
  · rintro ⟨x, hx, hxv⟩
    obtain ⟨w, rfl, -⟩ := exists_eq_toE_of_mem_latOf hx.1
    have : v = (2 : ℤ) • w := toE_injective (by rw [hxv, toE_zsmul]; norm_num)
    exact List.mem_map.mpr ⟨w, (hV w).mpr hx, this.symm⟩

/-! ## Cosets -/

/-- A shortest vector of a coset is one of every equal coset. -/
theorem isShortestIn_congr {n : ℕ} {L : Submodule ℤ (Euclidean n)} {x y u : Euclidean n}
    (hxy : y - x ∈ L) (h : IsShortestIn L y u) : IsShortestIn L x u := by
  refine ⟨?_, fun w hw => h.2 w ?_⟩
  · have : u - x = (u - y) + (y - x) := by abel
    rw [this]; exact L.add_mem h.1 hxy
  · have : w - y = (w - x) - (y - x) := by abel
    rw [this]; exact L.sub_mem hw hxy

/-- Every lattice point `x = Σ dᵢ bᵢ` is congruent modulo `2L(B)` to `Σ cᵢ bᵢ` with
`c = d mod 2 ∈ {0,1}ʳ`. -/
theorem exists_bits01_cong (B : Fin r → Fin m → ℤ) {x : Fin m → ℤ}
    (hx : toE x ∈ latOf (rowsE B)) :
    ∃ c ∈ bits01 r, toE (∑ i, c i • B i) - toE x ∈ latOf (rowsE (fun i => (2 : ℤ) • B i)) := by
  obtain ⟨d, rfl⟩ := (mem_latOf_rowsE_iff B x).mp hx
  refine ⟨fun i => d i % 2, (mem_bits01 _).mpr fun i => ?_, ?_⟩
  · rcases Int.emod_two_eq_zero_or_one (d i) with h | h <;> simp [h]
  · rw [← toE_sub, ← Finset.sum_sub_distrib, mem_latOf_rowsE_iff]
    refine ⟨fun i => -(d i / 2), Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← sub_smul, smul_smul]
    congr 1
    have := Int.emod_add_mul_ediv (d i) 2
    linarith

/-! ## Lemma 4.8 -/

/-- **[MV13, Lemma 4.8]** Given a lattice `Λ_n = L(B_n)` and the list of relevant vectors
`V_{n−1} = V(Λ_{n−1})` of `Λ_{n−1} = L(B_{n−1})`, the function `VRelevant` (with the repaired call
`RankReduce(B_n c, 2B_n, CVPP(·, 2V_{n−1}))`) outputs a list of `2ⁿ` lattice vectors containing a
shortest vector from each coset `x + 2Λ_n`, `x ∈ Λ_n`. MV13's proof: `{B_n c : c ∈ {0,1}ⁿ}` are
coset representatives, and correctness follows from Lemma 4.7 and Theorem 4.2. -/
theorem lemma_4_8 {j : ℕ} {B : Fin (j + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {V : List (Fin m → ℤ)}
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE (B ∘ Fin.castSucc)))) :
    (vRelevantZ B V).length = 2 ^ (j + 1) ∧
      (∀ u ∈ vRelevantZ B V, toE u ∈ latOf (rowsE B)) ∧
      ∀ x : Fin m → ℤ, toE x ∈ latOf (rowsE B) → ∃ u ∈ vRelevantZ B V,
        IsShortestIn (latOf (rowsE (fun i => (2 : ℤ) • B i))) (toE x) (toE u) := by
  have hB2 := linearIndependent_two_smul hB
  have hB2' : LinearIndependent ℤ ((fun i => (2 : ℤ) • B i) ∘ Fin.castSucc) :=
    hB2.comp _ (Fin.castSucc_injective _)
  have hV2 : ∀ v, v ∈ V.map ((2 : ℤ) • ·) ↔
      toE v ∈ relevantSet (latOf (rowsE ((fun i => (2 : ℤ) • B i) ∘ Fin.castSucc))) :=
    mem_map_two_smul_iff (B := B ∘ Fin.castSucc) hV
  have hcvp : ∀ s, IsShortestIn (latOf (rowsE (fun i => (2 : ℤ) • B i) ∘ Fin.castSucc)) (toE s)
      (toE (cvppZ j (V.map ((2 : ℤ) • ·)) s)) := fun s => (theorem_4_2 hB2' hV2 s).2.2.1
  have hrr : ∀ c : Fin (j + 1) → ℤ, IsShortestIn (latOf (rowsE (fun i => (2 : ℤ) • B i)))
      (toE (∑ i, c i • B i))
      (toE (rankReduceZ (fun i => (2 : ℤ) • B i) (cvppZ j (V.map ((2 : ℤ) • ·)))
        (∑ i, c i • B i))) :=
    fun c => (lemma_4_7 hB2 hcvp _).1
  have h2le : latOf (rowsE (fun i => (2 : ℤ) • B i)) ≤ latOf (rowsE B) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : rowsE (fun i => (2 : ℤ) • B i) i = rowsE B i + rowsE B i := by
      simp only [rowsE, two_smul, toE_add]
    rw [SetLike.mem_coe, this]
    exact (latOf (rowsE B)).add_mem (rowsE_mem_latOf B i) (rowsE_mem_latOf B i)
  refine ⟨length_vRelevantZ B V, fun u hu => ?_, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hu
    have h1 := (hrr c).1
    have h2 : toE (∑ i, c i • B i) ∈ latOf (rowsE B) :=
      (mem_latOf_rowsE_iff B _).mpr ⟨c, rfl⟩
    have := (latOf (rowsE B)).add_mem (h2le h1) h2
    rwa [sub_add_cancel] at this
  · obtain ⟨c, hc, hcx⟩ := exists_bits01_cong B hx
    exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, isShortestIn_congr hcx (hrr c)⟩

/-! ## Lemma 4.9 -/

/-- **MV13's first observation** (proof of Lemma 4.9): if `u` is relevant, every
`v ∈ Λ \ {0, u}` satisfies `‖2v − u‖ > ‖u‖` (by Theorem 3.2, `±u` are the only shortest vectors of
`2Λ + u ∋ 2v − u`). -/
theorem vFilter_obs1 {n : ℕ} {L : Submodule ℤ (Euclidean n)} {u v : Euclidean n}
    (hu : OnlyShortestPair L u) (hv : v ∈ L) (hv0 : v ≠ 0) (hvu : v ≠ u) :
    ‖u‖ < ‖(2 : ℝ) • v - u‖ := by
  by_contra hle
  push Not at hle
  have e : u - (2 : ℝ) • (u - v) = (2 : ℝ) • v - u := by rw [smul_sub, two_smul]; abel
  rcases hu.2.2 (u - v) (L.sub_mem hu.1 hv) (by rw [e]; exact hle) with h | h
  · exact hvu (sub_eq_zero.mp h).symm
  · exact hv0 (by simpa using h)

/-- **MV13's second observation** (proof of Lemma 4.9): if `u ∈ Λ \ {0}` is not relevant, some
relevant `v` has `‖v‖ < ‖u‖` and `‖2v − u‖ ≤ ‖u‖`. MV13's proof: otherwise every relevant `v` has
`‖2v − u‖ > ‖u‖` (for `‖v‖ ≥ ‖u‖`, `‖2v − u‖ ≥ 2‖v‖ − ‖u‖ ≥ ‖u‖` with equality only for `v = u`),
so `u/2` lies in the open cell `V(Λ) = ⋂_{v relevant} H_v`, and `0` is the unique lattice point
closest to `u/2`; but `u` is as close. -/
theorem vFilter_obs2 {n : ℕ} {L : Submodule ℤ (Euclidean n)} [DiscreteTopology L]
    {u : Euclidean n} (hu : u ∈ L) (hu0 : u ≠ 0) (hnr : ¬ OnlyShortestPair L u) :
    ∃ v ∈ relevantSet L, ‖v‖ < ‖u‖ ∧ ‖(2 : ℝ) • v - u‖ ≤ ‖u‖ := by
  by_contra hall
  push Not at hall
  -- every relevant `v` has `‖u‖ < ‖2v − u‖`
  have hstrict : ∀ v ∈ relevantSet L, ‖u‖ < ‖(2 : ℝ) • v - u‖ := by
    intro v hv
    by_cases hvu : ‖v‖ < ‖u‖
    · exact hall v hv hvu
    · push Not at hvu
      have hne : v ≠ u := fun h => hnr (h ▸ hv)
      have hv0 : v ≠ 0 := hv.2.1
      -- `‖2v − u‖² − ‖u‖² = 4(‖v‖² − ⟨v, u⟩)`
      have e : ‖(2 : ℝ) • v - u‖ ^ 2 = ‖u‖ ^ 2 + 4 * (‖v‖ ^ 2 - inner ℝ v u) := by
        rw [norm_sub_sq_real, norm_smul, inner_smul_left, mul_pow, Real.norm_two]
        simp only [RCLike.conj_to_real]
        ring
      have hcs : inner ℝ v u ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hlt : inner ℝ v u < ‖v‖ ^ 2 := by
        by_contra hge
        push Not at hge
        -- equality in Cauchy–Schwarz with `‖u‖ ≤ ‖v‖` forces `v = u`
        have h1 : ‖v‖ ^ 2 ≤ ‖v‖ * ‖u‖ := hge.trans hcs
        have h2 : ‖v‖ ≤ ‖u‖ := by nlinarith
        have hnu : ‖v‖ = ‖u‖ := le_antisymm h2 hvu
        have h3 : ‖v - u‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, ← hnu]
          nlinarith
        exact hne (sub_eq_zero.mp (by simpa using h3))
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), e]
      linarith
  -- so `u/2 ∈ V(Λ)`
  have hopen : (1 / 2 : ℝ) • u ∈ openCell L := by
    rw [openCell_iff_relevant]
    intro v hv
    have := hstrict v hv
    have e1 : (1 / 2 : ℝ) • u - v = (-(1 / 2 : ℝ)) • ((2 : ℝ) • v - u) := by module
    rw [e1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
    linarith
  have := hopen u hu hu0
  have e2 : (1 / 2 : ℝ) • u - u = (-(1 / 2 : ℝ)) • u := by module
  rw [e2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
  norm_num at this

/-- **[MV13, Lemma 4.9]** Given a superset `U` of the relevant vectors of a lattice
(`V(Λ) ⊆ U ⊆ Λ`), the function `VFilter` outputs `V(Λ)`, each vector once. -/
theorem lemma_4_9 {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {U : List (Fin m → ℤ)} (hU : ∀ u ∈ U, toE u ∈ latOf (rowsE B))
    (hall : ∀ v, toE v ∈ relevantSet (latOf (rowsE B)) → v ∈ U) :
    (vFilterZ U).Nodup ∧ ∀ v, v ∈ vFilterZ U ↔ toE v ∈ relevantSet (latOf (rowsE B)) := by
  have : DiscreteTopology (latOf (rowsE B)) :=
    discreteTopology_span_int (linearIndependent_rowsE hB)
  refine vFilter_spec (R := fun v => toE v ∈ relevantSet (latOf (rowsE B)))
    (P := fun v => toE v ∈ latOf (rowsE B)) ?_ ?_ ?_ ?_ hU hall
  · intro u hu h0
    exact hu.2.1 (by rw [h0, toE_zero])
  · intro u hu; exact hu.1
  · intro u v hu hv hv0 hvu
    have h := vFilter_obs1 hu hv (fun h => hv0 (toE_eq_zero_iff.mp h))
      (fun h => hvu (toE_injective h))
    have h2 : ‖toE u‖ ^ 2 < ‖toE ((2 : ℤ) • v - u)‖ ^ 2 := by
      rw [toE_sub, toE_zsmul]
      push_cast
      exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [norm_sq_toE, norm_sq_toE] at h2
    exact_mod_cast h2
  · intro u hu hu0 hnr
    obtain ⟨x, hx, hxu, h2⟩ := vFilter_obs2 hu (fun h => hu0 (toE_eq_zero_iff.mp h)) hnr
    obtain ⟨v, rfl, -⟩ := exists_eq_toE_of_mem_latOf hx.1
    refine ⟨v, hx, ?_, ?_⟩
    · have : ‖toE v‖ ^ 2 < ‖toE u‖ ^ 2 := pow_lt_pow_left₀ hxu (norm_nonneg _) two_ne_zero
      rw [norm_sq_toE, norm_sq_toE] at this
      exact_mod_cast this
    · have : ‖toE ((2 : ℤ) • v - u)‖ ^ 2 ≤ ‖toE u‖ ^ 2 := by
        rw [toE_sub, toE_zsmul]
        push_cast
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [norm_sq_toE, norm_sq_toE] at this
      exact_mod_cast this

/-! ## Theorem 4.10 -/

theorem prefixZ_castSucc (B : Fin r → Fin m → ℤ) (j : ℕ) :
    prefixZ B (j + 1) ∘ Fin.castSucc = prefixZ B j := by
  funext i
  simp [prefixZ]

theorem prefixZ_self (B : Fin r → Fin m → ℤ) : prefixZ B r = B := by
  funext i
  rw [prefixZ_apply B le_rfl]
  rfl

theorem linearIndependent_prefixZ {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B) {j : ℕ}
    (hj : j ≤ r) : LinearIndependent ℤ (prefixZ B j) := by
  have : prefixZ B j = B ∘ Fin.castLE hj := funext fun i => prefixZ_apply B hj i
  rw [this]
  exact hB.comp _ (Fin.castLE_injective hj)

/-- **The proof of Theorem 4.10**: by Theorem 3.2, if `v ∈ Λ_n` is relevant then `±v` are the only
shortest vectors of `v + 2Λ_n`, and the output of `VRelevant` contains one of them, so `±U`
contains `v`. -/
theorem relevant_mem_pm {j : ℕ} {B : Fin (j + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {V : List (Fin m → ℤ)}
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE (B ∘ Fin.castSucc)))) {v : Fin m → ℤ}
    (hv : toE v ∈ relevantSet (latOf (rowsE B))) :
    v ∈ vRelevantZ B V ++ (vRelevantZ B V).map Neg.neg := by
  obtain ⟨-, -, hcos⟩ := lemma_4_8 hB hV
  obtain ⟨u, hu, hus⟩ := hcos v hv.1
  obtain ⟨w, hw, hwe⟩ : ∃ w ∈ latOf (rowsE B), toE u - toE v = (2 : ℝ) • w := by
    have := hus.1
    rw [rowsE_two_smul, mem_latOf_smul_iff] at this
    exact this
  have hle : ‖toE v - (2 : ℝ) • (-w)‖ ≤ ‖toE v‖ := by
    have e : toE v - (2 : ℝ) • (-w) = toE u := by rw [smul_neg, sub_neg_eq_add, ← hwe]; abel
    rw [e]
    exact hus.2 (toE v) (by simp)
  rcases hv.2.2 (-w) ((latOf (rowsE B)).neg_mem hw) hle with h | h
  · have : toE u = toE v := by
      rw [neg_eq_zero] at h
      rw [h, smul_zero] at hwe
      exact sub_eq_zero.mp hwe
    exact List.mem_append_left _ (toE_injective this ▸ hu)
  · have : toE u = toE (-v) := by
      have hw' : w = -toE v := by rw [← h, neg_neg]
      rw [hw', smul_neg, two_smul] at hwe
      rw [toE_neg]
      calc toE u = (toE u - toE v) + toE v := by abel
        _ = -(toE v + toE v) + toE v := by rw [hwe]
        _ = -toE v := by abel
    refine List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, ?_⟩)
    rw [toE_injective this, neg_neg]

/-- **The levels of `VoronoiCell`** (proof of Theorem 4.10): for `j ≤ k`, `voronoiLevels B j`
lists the relevant vectors of `Λ_j = L(B_j)`, each once. -/
theorem voronoiLevels_spec {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    ∀ j ≤ k, (voronoiLevels B j).Nodup ∧
      ∀ v, v ∈ voronoiLevels B j ↔ toE v ∈ relevantSet (latOf (rowsE (prefixZ B j))) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨List.nodup_nil, fun v => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩⟩
    exfalso
    obtain ⟨c, hc⟩ := (mem_latOf_rowsE_iff _ v).mp h.1
    apply h.2.1
    rw [hc]
    simp
  | succ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · -- `V₁ = {b₀, −b₀}`
      have hb0 : rowsE (prefixZ B 1) 0 ≠ 0 := by
        have := (linearIndependent_rowsE (linearIndependent_prefixZ hB hj)).ne_zero 0
        exact this
      have hrel := relevantSet_rank_one hb0
      have hb0' : prefixZ B 1 0 ≠ 0 := fun h => hb0 (by simp [rowsE, h])
      refine ⟨?_, fun v => ?_⟩
      · simp only [voronoiLevels, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        intro h
        apply hb0'
        have : (2 : ℤ) • prefixZ B 1 0 = 0 := by
          rw [two_smul]; nth_rw 1 [h]; simp
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      · rw [hrel]
        simp only [voronoiLevels, List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl)
          · left; rfl
          · right; simp [rowsE]
        · rintro (h | h)
          · left; exact toE_injective h
          · right; exact toE_injective (by rw [h, toE_neg]; rfl)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨ihn, ihm⟩ := ih (by omega)
      have hBp := linearIndependent_prefixZ hB hj
      have hV : ∀ v, v ∈ voronoiLevels B (j' + 1) ↔
          toE v ∈ relevantSet (latOf (rowsE (prefixZ B (j' + 2) ∘ Fin.castSucc))) := by
        intro v; rw [prefixZ_castSucc]; exact ihm v
      obtain ⟨-, hUL, -⟩ := lemma_4_8 hBp hV
      show (vFilterZ _).Nodup ∧ ∀ v, v ∈ vFilterZ _ ↔ _
      refine lemma_4_9 hBp (fun u hu => ?_) (fun v hv => relevant_mem_pm hBp hV hv)
      rcases List.mem_append.mp hu with hu | hu
      · exact hUL u hu
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
        rw [toE_neg]; exact (latOf _).neg_mem (hUL w hw)

/-- The reduced basis spans the same lattice. -/
theorem latOf_rowsE_lllInt {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    latOf (rowsE (lllInt B)) = latOf (rowsE B) := by
  have h := (ShortestVectorLIP.LLL.lllInt_spec_rat B hB).2.1
  have hmap : ∀ y : Fin k → Fin m → ℤ,
      Submodule.map (toELin m) (Submodule.span ℤ (Set.range y)) = latOf (rowsE y) := by
    intro y
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, ← hmap, h]

theorem linearIndependent_lllInt {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    LinearIndependent ℤ (lllInt B) := by
  have h := (ShortestVectorLIP.LLL.lllInt_spec_rat B hB).2.2
  have h1 : LinearIndependent ℤ (toK (lllInt B) : Fin k → Fin m → ℚ) := h.restrict_scalars' ℤ
  have h2 : (toK (lllInt B) : Fin k → Fin m → ℚ) = ShortestVectorLIP.LLL.castLin m ℚ ∘ lllInt B :=
    rfl
  rw [h2] at h1
  exact h1.of_comp

/-- **[MV13, Theorem 4.10]** (correctness): the function `VoronoiCell` computes the list of
Voronoi relevant vectors of the lattice `L(B)` of a basis `B` (linearly independent integer rows),
each vector once. -/
theorem theorem_4_10 {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    (voronoiCellZ B).Nodup ∧
      ∀ v, v ∈ voronoiCellZ B ↔ toE v ∈ relevantSet (latOf (rowsE B)) := by
  have h := voronoiLevels_spec (linearIndependent_lllInt hB) k le_rfl
  rw [prefixZ_self, latOf_rowsE_lllInt hB] at h
  exact h

/-! ## The number and the length of the relevant vectors -/

/-- **`|V(Λ)| ≤ 2(2ᵏ − 1)`** for a duplicate-free list of relevant vectors of a lattice of rank
`k` (from `ncard_relevantSet_le`). -/
theorem length_le_of_relevant {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {W : List (Fin m → ℤ)} (hW : W.Nodup)
    (hrel : ∀ v ∈ W, toE v ∈ relevantSet (latOf (rowsE B))) :
    W.length ≤ 2 * (2 ^ k - 1) := by
  classical
  obtain ⟨hfin, hcard⟩ := ncard_relevantSet_le (linearIndependent_rowsE hB)
  have h1 : W.length = (W.toFinset.image toE).card := by
    rw [Finset.card_image_of_injective _ toE_injective, List.toFinset_card_of_nodup hW]
  have h2 : ((W.toFinset.image toE : Finset (Euclidean m)) : Set (Euclidean m)) ⊆
      relevantSet (latOf (rowsE B)) := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, List.mem_toFinset] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact hrel v hv
  rw [h1, ← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard h2 hfin).trans hcard

/-- **The length of a relevant vector** (any basis): `‖v‖² ≤ Σᵢ ‖bᵢ‖²`. As `v/2 ∈ V̄(Λ)`
(`OnlyShortestPair.half_mem_cell`), `‖v/2‖` is the distance from `v/2` to `Λ`, which is at most
`½ √(Σ ‖b*ᵢ‖²)` by nearest-plane rounding (`exists_near`), and `‖b*ᵢ‖ ≤ ‖bᵢ‖`. -/
theorem dot_self_le_of_relevant {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {v : Fin m → ℤ} (hv : toE v ∈ relevantSet (latOf (rowsE B))) :
    v ⬝ᵥ v ≤ ∑ i, B i ⬝ᵥ B i := by
  have hb := linearIndependent_rowsE hB
  have hhalf := OnlyShortestPair.half_mem_cell hv
  have hspan : (1 / 2 : ℝ) • toE v ∈ span ℝ (range (rowsE B)) :=
    Submodule.smul_mem _ _ (latOf_le_span (rowsE B) hv.1)
  obtain ⟨w, hw, hle⟩ := exists_near hb hspan
  have h1 : ‖(1 / 2 : ℝ) • toE v‖ ≤ ‖(1 / 2 : ℝ) • toE v - w‖ := hhalf w hw
  have h2 : ‖(1 / 2 : ℝ) • toE v‖ ^ 2 ≤ (1 / 4) * ∑ i, ‖gramSchmidt ℝ (rowsE B) i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hle
  rw [norm_smul, mul_pow, Real.norm_eq_abs, norm_sq_toE] at h2
  have h3 : ∀ i, ‖gramSchmidt ℝ (rowsE B) i‖ ^ 2 ≤ ((B i ⬝ᵥ B i : ℤ) : ℝ) := by
    intro i
    rw [norm_sq_gramSchmidt_rowsE]
    have := ShortestVectorLIP.LLL.gsNormSq_le_dot_self (toK B : Fin k → Fin m → ℚ) i
    rw [ShortestVectorLIP.LLL.toK_apply, ShortestVectorLIP.LLL.vecK_dot] at this
    exact_mod_cast this
  have h4 : ((v ⬝ᵥ v : ℤ) : ℝ) ≤ ((∑ i, B i ⬝ᵥ B i : ℤ) : ℝ) := by
    push_cast
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
    norm_num at h2
    nlinarith
  exact_mod_cast h4

/-! ## Voronoi's criterion for integer vectors -/

/-- **Voronoi's criterion for integer vectors**: `toE v` is relevant for `L(B)` iff `v` is a
nonzero integer combination of the rows and `±v` are the only vectors of `v + 2L(B)` (integer
combinations `u` with `u − v = 2t`, `t` an integer combination) of squared norm at most `v ⬝ᵥ v`.
This is `Algorithm.IsRelevantInt` with `c ᵥ* B` written as `Σᵢ cᵢ Bᵢ`. -/
theorem mem_relevantSet_rowsE_iff (B : Fin r → Fin m → ℤ) (v : Fin m → ℤ) :
    toE v ∈ relevantSet (latOf (rowsE B)) ↔
      (∃ c : Fin r → ℤ, v = ∑ i, c i • B i) ∧ v ≠ 0 ∧
      ∀ u, (∃ c : Fin r → ℤ, u = ∑ i, c i • B i) →
        (∃ t, (∃ c : Fin r → ℤ, t = ∑ i, c i • B i) ∧ u - v = (2 : ℤ) • t) →
        u ⬝ᵥ u ≤ v ⬝ᵥ v → u = v ∨ u = -v := by
  constructor
  · rintro ⟨hvL, hv0, honly⟩
    refine ⟨(mem_latOf_rowsE_iff B v).mp hvL, fun h => hv0 (by rw [h, toE_zero]), ?_⟩
    rintro u - ⟨t, ht, hut⟩ hle
    have htL : toE (-t) ∈ latOf (rowsE B) := by
      rw [toE_neg]; exact (latOf _).neg_mem ((mem_latOf_rowsE_iff B t).mpr ht)
    have hu' : u = v + (2 : ℤ) • t := by rw [← hut]; abel
    have he : toE v - (2 : ℝ) • toE (-t) = toE u := by
      rw [hu', toE_add, toE_zsmul, toE_neg, smul_neg, sub_neg_eq_add]
      norm_num
    have hle' : ‖toE v - (2 : ℝ) • toE (-t)‖ ≤ ‖toE v‖ := by
      rw [he]
      have : ‖toE u‖ ^ 2 ≤ ‖toE v‖ ^ 2 := by
        rw [norm_sq_toE, norm_sq_toE]; exact_mod_cast hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    rcases honly _ htL hle' with h | h
    · left
      have h0 : t = 0 := by
        have := toE_eq_zero_iff.mp h
        exact neg_eq_zero.mp this
      rw [hu', h0, smul_zero, add_zero]
    · right
      have h1 : -t = v := toE_injective h
      have ht' : t = -v := by rw [← h1, neg_neg]
      rw [hu', ht', two_smul]; abel
  · rintro ⟨⟨c, hc⟩, hv0, honly⟩
    refine ⟨(mem_latOf_rowsE_iff B v).mpr ⟨c, hc⟩,
      fun h => hv0 (toE_eq_zero_iff.mp h), fun w hw hle => ?_⟩
    obtain ⟨w', rfl, d, hd⟩ := exists_eq_toE_of_mem_latOf hw
    have hu : ∃ e : Fin r → ℤ, v - (2 : ℤ) • w' = ∑ i, e i • B i :=
      ⟨fun i => c i - 2 * d i, by
        rw [hc, hd, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← sub_smul]⟩
    have hneg : ∃ e : Fin r → ℤ, -w' = ∑ i, e i • B i :=
      ⟨fun i => -d i, by rw [hd, ← Finset.sum_neg_distrib]; simp [neg_smul]⟩
    have hle' : (v - (2 : ℤ) • w') ⬝ᵥ (v - (2 : ℤ) • w') ≤ v ⬝ᵥ v := by
      have h1 : ‖toE (v - (2 : ℤ) • w')‖ ^ 2 ≤ ‖toE v‖ ^ 2 := by
        rw [toE_sub, toE_zsmul]; norm_num
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [norm_sq_toE, norm_sq_toE] at h1
      exact_mod_cast h1
    rcases honly (v - (2 : ℤ) • w') hu ⟨-w', hneg, by rw [smul_neg]; abel⟩ hle' with h | h
    · left
      have h2 : (2 : ℤ) • w' = 0 := by
        have := congrArg (fun z => v - z) h
        simpa using this
      rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, toE_zero]
    · right
      have h2 : (2 : ℤ) • w' = (2 : ℤ) • v :=
        calc (2 : ℤ) • w' = v - (v - (2 : ℤ) • w') := by abel
          _ = v - -v := by rw [h]
          _ = (2 : ℤ) • v := by rw [two_smul]; abel
      rw [smul_right_injective (Fin m → ℤ) two_ne_zero h2]

/-! ## The run on arbitrary input -/

/-- The test `linIndepTest` decides linear independence of the rows over `ℤ`. -/
theorem linIndepTest_iff {k : ℕ} (B : Fin k → Fin m → ℤ) :
    linIndepTest B = true ↔ LinearIndependent ℤ B := by
  rw [linIndepTest, decide_eq_true_iff]
  constructor
  · intro h
    have hQ : LinearIndependent ℚ (toK B : Fin k → Fin m → ℚ) :=
      ShortestVectorLIP.LLL.linearIndependent_of_gso_ne_zero fun i h0 =>
        h i ((ShortestVectorLIP.LLL.gso_eq_zero_iff _ i).1 h0)
    have h1 : LinearIndependent ℤ (toK B : Fin k → Fin m → ℚ) := hQ.restrict_scalars' ℤ
    have h2 : (toK B : Fin k → Fin m → ℚ) = ShortestVectorLIP.LLL.castLin m ℚ ∘ B := rfl
    rw [h2] at h1
    exact h1.of_comp
  · intro hB i
    exact (ShortestVectorLIP.LLL.gsNormSq_pos
      (ShortestVectorLIP.LLL.linearIndependent_toK_rat hB) i).ne'

/-- **The [MV13] algorithm on a basis**: for linearly independent integer rows `B`, `mv13Run B`
lists the relevant vectors of `L(B)`, each once (Theorem 4.10). -/
theorem mv13Run_spec {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    (mv13Run B).Nodup ∧ ∀ v, v ∈ mv13Run B ↔ toE v ∈ relevantSet (latOf (rowsE B)) := by
  rw [mv13Run, ite_eq_left ((linIndepTest_iff B).mpr hB)]
  exact theorem_4_10 hB

/-- On dependent rows `mv13Run` returns the empty list. -/
theorem mv13Run_of_not {k : ℕ} {B : Fin k → Fin m → ℤ} (hB : ¬ LinearIndependent ℤ B) :
    mv13Run B = [] := by
  rw [mv13Run, ite_eq_right (fun h => hB ((linIndepTest_iff B).mp h))]

end ShortestVectorLIP.MV13

end
