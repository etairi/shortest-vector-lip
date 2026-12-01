import ShortestVectorLIP.MV13.CellGeometry
import ShortestVectorLIP.MV13.Algorithms

/-!
# MV13.CVPP

[MV13, §4.1]: correctness of Algorithm 1 (`CVPP2`, `CVPP`) on integer data, Lemma 4.1 and
Theorem 4.2. Adapted from the superlattice-svp formalization (`ExactCVP/CVPP.lean`): there the
algorithm is a real-RAM `Costed` program; here it is the computable `cvpp2Z`, `cvppLoopZ`, `cvppZ`
of `MV13.Algorithms` on integer vectors, and the proofs (theirs, with the cost bookkeeping
removed) run on the images `toE t` in `Euclidean m`.

The lattice is `L = L(B)` for integer rows `B : Fin r → Fin m → ℤ` linearly independent over `ℤ`
(rank `r`), and the list `V` holds exactly its relevant vectors:
`∀ v, v ∈ V ↔ toE v ∈ relevantSet L` (MV13's Theorem 4.2 assumes `V = V(Λ)`). Targets are
arbitrary integer vectors (Remark 4.5).

* `ratio t v = 2⟨t, v⟩/‖v‖²` and `ratio_toE`: `ratioZ` is its value on integer vectors.
* `cvpp2Z_step`: one step of `CVPP2` on `cΛ` (MV13, proof of Lemma 4.1, via Lemma 3.6).
* `cvpp2Z_spec`, `lemma_4_1`: on `t ∈ 2V̄(Λ)`, `CVPP2` with fuel `2ʳ` returns a point of
  `(t + Λ) ∩ V̄(Λ)`: the norms strictly decrease inside `(t + Λ) ∩ 2V̄(Λ)`, whose points lie on at
  most `2ʳ` spheres (Lemma 3.7), so the fuel never runs out.
* `depthZ_half_lt`: `⌈log₂ ⌈α/2⌉⌉ < ⌈log₂ ⌈α⌉⌉` for `α > 1` (the halving of Theorem 4.2's depth
  argument).
* `cvppLoopZ_spec`, `theorem_4_2`: `CVPP` returns a shortest vector of `t + Λ`; its fuel
  `⌈log₂⌈α₀⌉⌉ + 2` never runs out. All intermediate targets are at most as long as `t`.
-/

noncomputable section

open Set Submodule

namespace ShortestVectorLIP.MV13

variable {m r : ℕ}

/-! ## Ratios -/

/-- `2⟨t, v⟩/‖v‖²`. -/
def ratio {n : ℕ} (t v : Euclidean n) : ℝ := 2 * inner ℝ t v / ‖v‖ ^ 2

theorem ratio_smul {n : ℕ} (t v : Euclidean n) {c : ℝ} (hc : 0 < c) :
    ratio t (c • v) = ratio (c⁻¹ • t) v := by
  unfold ratio
  rw [inner_smul_right, inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [RCLike.conj_to_real]
  field_simp

/-- `2⟨t, v⟩ ≤ α‖v‖²` for `v ≠ 0` iff `ratio t v ≤ α`. -/
theorem ratio_le_iff {n : ℕ} {t v : Euclidean n} (hv : v ≠ 0) (α : ℝ) :
    ratio t v ≤ α ↔ 2 * inner ℝ t v ≤ α * ‖v‖ ^ 2 := by
  have : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv; positivity
  rw [ratio, div_le_iff₀ this]

/-- `ratioZ` computes `ratio` on integer vectors. -/
theorem ratio_toE (t v : Fin m → ℤ) : ratio (toE t) (toE v) = ((ratioZ t v : ℚ) : ℝ) := by
  rw [ratio, inner_toE, norm_sq_toE, ratioZ]
  push_cast
  ring

theorem toE_natCast_smul (c : ℕ) (v : Fin m → ℤ) : toE ((c : ℤ) • v) = (c : ℝ) • toE v := by
  rw [toE_zsmul, Int.cast_natCast]

/-- A point of `(t + Λ) ∩ V̄(Λ)` is a shortest vector of `t + Λ` (Observation 3.1, 2 → 1). -/
theorem isShortestIn_of_mem_cell {n : ℕ} {L : Submodule ℤ (Euclidean n)} {t u : Euclidean n}
    (hu : u - t ∈ L) (hc : u ∈ cell L) : IsShortestIn L t u := by
  refine ⟨hu, fun w hw => ?_⟩
  have h : u - w ∈ L := by
    have : u - w = (u - t) - (w - t) := by abel
    rw [this]; exact L.sub_mem hu hw
  have := hc (u - w) h
  rwa [sub_sub_cancel] at this

/-! ## `CVPP2` -/

section CVPP2

variable {B : Fin r → Fin m → ℤ} {V : List (Fin m → ℤ)}

/-- The step of `CVPP2` for `cΛ` (MV13, proof of Lemma 4.1). With `W = cV` and `t ∈ 2V̄(cΛ)`: if the
scan's maximum is at most `1` then `t ∈ V̄(cΛ)`; otherwise the maximizer is `cv₀`, `v₀` relevant,
and `t − cv₀` is shorter, still in `2V̄(cΛ)` and in `t + cΛ` (Lemma 3.6 for `c⁻¹t`). -/
theorem cvpp2Z_step (hB : LinearIndependent ℤ B)
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) {c : ℕ} (hc : 0 < c)
    {t : Fin m → ℤ} (ht : toE t ∈ cellS (2 * c) (latOf (rowsE B))) :
    ((argmaxZ t (V.map ((c : ℤ) • ·))).1 ≤ 1 → toE t ∈ cellS c (latOf (rowsE B))) ∧
    (¬ (argmaxZ t (V.map ((c : ℤ) • ·))).1 ≤ 1 →
      ∃ v₀ ∈ V, (argmaxZ t (V.map ((c : ℤ) • ·))).2 = (c : ℤ) • v₀ ∧
        ‖toE t - (c : ℝ) • toE v₀‖ < ‖toE t‖ ∧
        toE t - (c : ℝ) • toE v₀ ∈ cellS (2 * c) (latOf (rowsE B))) := by
  have : DiscreteTopology (latOf (rowsE B)) :=
    discreteTopology_span_int (linearIndependent_rowsE hB)
  set L := latOf (rowsE B) with hL
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨hq0, hqmax, hqarg⟩ := argmaxZ_spec t (V.map ((c : ℤ) • ·))
  set q := (argmaxZ t (V.map ((c : ℤ) • ·))).1 with hqdef
  have hmax : ∀ u ∈ relevantSet L, ratio ((c : ℝ)⁻¹ • toE t) u ≤ q := fun u hu => by
    obtain ⟨w, rfl, -⟩ := exists_eq_toE_of_mem_latOf hu.1
    have h1 := hqmax ((c : ℤ) • w) (List.mem_map.mpr ⟨w, (hV w).mpr hu, rfl⟩)
    have h1' : ((ratioZ t ((c : ℤ) • w) : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
    rwa [← ratio_toE, toE_natCast_smul, ratio_smul _ _ hcR] at h1'
  have ht2 : (c : ℝ)⁻¹ • toE t ∈ cellS 2 L := (mem_cellS_mul_iff L two_pos hcR (toE t)).mp ht
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [show (c : ℝ) = 1 * c by ring, mem_cellS_mul_iff L one_pos hcR, cellS_one,
      cell_iff_relevant]
    intro u hu
    rw [norm_le_norm_sub_iff]
    have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq
    have := (ratio_le_iff hu.2.1 1).mp ((hmax u hu).trans hq')
    linarith
  · push Not at hq
    obtain ⟨hmem, hrat⟩ := hqarg (by linarith)
    obtain ⟨v₀, hv₀, hv₀e⟩ := List.mem_map.mp hmem
    have hv₀r := (hV v₀).mp hv₀
    have hrat' : ratio ((c : ℝ)⁻¹ • toE t) (toE v₀) = q := by
      rw [← ratio_smul _ _ hcR, ← toE_natCast_smul, ratio_toE, hv₀e, hrat]
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
    -- `c⁻¹t ∉ V̄(Λ)` and `v₀` maximizes the ratio of `c⁻¹t`
    have hnot : (c : ℝ)⁻¹ • toE t ∉ cell L := by
      intro hcell
      have := (norm_le_norm_sub_iff _ _).mp (hcell (toE v₀) hv₀r.1)
      have h2 := (ratio_le_iff hv₀r.2.1 1).mpr (by linarith)
      linarith
    obtain ⟨hlt, hmemα⟩ := lemma_3_6 L hnot hv₀r (fun u hu => by
      have := hmax u hu; rw [← hrat'] at this; exact this)
    -- `α ≤ 2`
    have hα2 : 2 * inner ℝ ((c : ℝ)⁻¹ • toE t) (toE v₀) / ‖toE v₀‖ ^ 2 ≤ 2 := by
      have := (mem_cellS_iff L two_pos _).mp ht2 (toE v₀) hv₀r.1
      exact (ratio_le_iff hv₀r.2.1 2).mpr this
    have hα0 : 0 < 2 * inner ℝ ((c : ℝ)⁻¹ • toE t) (toE v₀) / ‖toE v₀‖ ^ 2 := by
      have : ratio ((c : ℝ)⁻¹ • toE t) (toE v₀) = q := hrat'
      unfold ratio at this; linarith
    refine ⟨v₀, hv₀, hv₀e.symm, ?_, ?_⟩
    · have e : toE t - (c : ℝ) • toE v₀ = (c : ℝ) • ((c : ℝ)⁻¹ • toE t - toE v₀) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hcR.ne', one_smul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hcR]
      have e2 : ‖toE t‖ = (c : ℝ) * ‖(c : ℝ)⁻¹ • toE t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hcR, ← mul_assoc,
          mul_inv_cancel₀ hcR.ne', one_mul]
      rw [e2]
      exact mul_lt_mul_of_pos_left hlt hcR
    · rw [mem_cellS_mul_iff L two_pos hcR, smul_sub, smul_smul, inv_mul_cancel₀ hcR.ne',
        one_smul]
      exact cellS_mono L hα0 hα2 hmemα

/-- The set `U = (t₀ + cΛ) ∩ 2V̄(cΛ)` visited by `CVPP2`. -/
def visitSet {n : ℕ} (L : Submodule ℤ (Euclidean n)) (t₀ : Euclidean n) (c : ℝ) :
    Set (Euclidean n) :=
  {u | (∃ w ∈ L, u - t₀ = c • w) ∧ u ∈ cellS (2 * c) L}

/-- The number of norms of `U` below `‖t‖` (the potential of Lemma 4.1). -/
def visitPot {n : ℕ} (L : Submodule ℤ (Euclidean n)) (t₀ : Euclidean n) (c : ℝ)
    (t : Euclidean n) : ℕ :=
  (norm '' visitSet L t₀ c ∩ Set.Iio ‖t‖).ncard

/-- **`CVPP2` on `cΛ`**: with fuel above the potential, `CVPP2(t, cV)` returns a point of
`(t₀ + cΛ) ∩ V̄(cΛ)`, at most as long as `t`. -/
theorem cvpp2Z_spec (hB : LinearIndependent ℤ B)
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) {c : ℕ} (hc : 0 < c)
    (t₀ : Euclidean m) :
    ∀ f t, toE t ∈ visitSet (latOf (rowsE B)) t₀ c →
      visitPot (latOf (rowsE B)) t₀ c (toE t) < f →
      toE (cvpp2Z (V.map ((c : ℤ) • ·)) f t) ∈ visitSet (latOf (rowsE B)) t₀ c ∧
      toE (cvpp2Z (V.map ((c : ℤ) • ·)) f t) ∈ cellS c (latOf (rowsE B)) ∧
      ‖toE (cvpp2Z (V.map ((c : ℤ) • ·)) f t)‖ ≤ ‖toE t‖ := by
  have hb := linearIndependent_rowsE hB
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hfin : (norm '' visitSet (latOf (rowsE B)) t₀ c).Finite :=
    (lemma_3_7_scaled hb t₀ (k := 2) (by norm_num) hcR _
      (fun u (hu : u ∈ visitSet (latOf (rowsE B)) t₀ c) =>
        ⟨hu.1, by rw [Nat.cast_ofNat]; exact hu.2⟩)).1
  intro f
  induction f with
  | zero => intro t _ hpot; exact absurd hpot (Nat.not_lt_zero _)
  | succ f ih =>
    intro t ht hpot
    obtain ⟨hstop, hgo⟩ := cvpp2Z_step hB hV hc ht.2
    by_cases hq : (argmaxZ t (V.map ((c : ℤ) • ·))).1 ≤ 1
    · rw [cvpp2Z, ite_eq_left hq]
      exact ⟨ht, hstop hq, le_rfl⟩
    · obtain ⟨v₀, hv₀, hv₀e, hlt, hcell⟩ := hgo hq
      rw [cvpp2Z, ite_eq_right hq, hv₀e]
      have ht' : toE (t - (c : ℤ) • v₀) ∈ visitSet (latOf (rowsE B)) t₀ c := by
        rw [toE_sub, toE_natCast_smul]
        refine ⟨?_, hcell⟩
        obtain ⟨w, hw, hwe⟩ := ht.1
        refine ⟨w - toE v₀, (latOf (rowsE B)).sub_mem hw ((hV v₀).mp hv₀).1, ?_⟩
        rw [smul_sub, ← hwe]; abel
      have hlt' : ‖toE (t - (c : ℤ) • v₀)‖ < ‖toE t‖ := by
        rw [toE_sub, toE_natCast_smul]; exact hlt
      -- the potential drops
      have hpot' : visitPot (latOf (rowsE B)) t₀ c (toE (t - (c : ℤ) • v₀)) <
          visitPot (latOf (rowsE B)) t₀ c (toE t) := by
        unfold visitPot
        apply Set.ncard_lt_ncard _ (hfin.subset Set.inter_subset_left)
        refine ⟨fun a ha => ⟨ha.1, (Set.mem_Iio.mp ha.2).trans hlt'⟩, fun hsub => ?_⟩
        have := (hsub ⟨⟨_, ht', rfl⟩, hlt'⟩).2
        exact lt_irrefl _ (Set.mem_Iio.mp this)
      obtain ⟨h1, h2, h3⟩ := ih (t - (c : ℤ) • v₀) ht' (by omega)
      exact ⟨h1, h2, h3.trans hlt'.le⟩

/-- `(t + cΛ) ∩ 2V̄(cΛ)` has at most `2ʳ` norms, so the potential of `t` is below `2ʳ`. -/
theorem visitPot_lt (hB : LinearIndependent ℤ B) {c : ℕ} (hc : 0 < c) {t : Fin m → ℤ}
    (ht : toE t ∈ cellS (2 * c) (latOf (rowsE B))) :
    toE t ∈ visitSet (latOf (rowsE B)) (toE t) c ∧
      visitPot (latOf (rowsE B)) (toE t) c (toE t) < 2 ^ r := by
  have hb := linearIndependent_rowsE hB
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have htU : toE t ∈ visitSet (latOf (rowsE B)) (toE t) c :=
    ⟨⟨0, (latOf (rowsE B)).zero_mem, by simp⟩, ht⟩
  obtain ⟨hfin, hcard⟩ := lemma_3_7_scaled hb (toE t) (k := 2) (by norm_num) hcR
    (visitSet (latOf (rowsE B)) (toE t) c)
    (fun u hu => ⟨hu.1, by rw [Nat.cast_ofNat]; exact hu.2⟩)
  refine ⟨htU, ?_⟩
  unfold visitPot
  have : (norm '' visitSet (latOf (rowsE B)) (toE t) c ∩ Set.Iio ‖toE t‖).ncard <
      (norm '' visitSet (latOf (rowsE B)) (toE t) c).ncard :=
    Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun h => by
      have := (h ⟨toE t, htU, rfl⟩).2; exact lt_irrefl _ (Set.mem_Iio.mp this)⟩ hfin
  omega

/-- **`CVPP2` on `cΛ` with fuel `2ʳ`**: for `t ∈ 2V̄(cΛ)`, `CVPP2(t, cV)` returns a point of
`(t + cΛ) ∩ V̄(cΛ)` at most as long as `t`. -/
theorem cvpp2Z_scaled (hB : LinearIndependent ℤ B)
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) {c : ℕ} (hc : 0 < c)
    {t : Fin m → ℤ} (ht : toE t ∈ cellS (2 * c) (latOf (rowsE B))) :
    (∃ w ∈ latOf (rowsE B), toE (cvpp2Z (V.map ((c : ℤ) • ·)) (2 ^ r) t) - toE t = (c : ℝ) • w) ∧
      toE (cvpp2Z (V.map ((c : ℤ) • ·)) (2 ^ r) t) ∈ cellS c (latOf (rowsE B)) ∧
      ‖toE (cvpp2Z (V.map ((c : ℤ) • ·)) (2 ^ r) t)‖ ≤ ‖toE t‖ := by
  obtain ⟨htU, hpot⟩ := visitPot_lt hB hc ht
  obtain ⟨h1, h2, h3⟩ := cvpp2Z_spec hB hV hc (toE t) (2 ^ r) t htU hpot
  exact ⟨h1.1, h2, h3⟩

/-- **[MV13, Lemma 4.1]** Given the list `V = V(Λ)` of relevant vectors of a lattice `Λ = L(B)` of
rank `r` and a target point `t ∈ 2V̄(Λ)`, the `CVPP2` function finds a vector in `(t + Λ) ∩ V̄(Λ)`;
with fuel `2ʳ` (at most `2ʳ` invocations, i.e. scans of `V`: time `Õ(|V| 2ʳ)`). -/
theorem lemma_4_1 (hB : LinearIndependent ℤ B)
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) {t : Fin m → ℤ}
    (ht : toE t ∈ cellS 2 (latOf (rowsE B))) :
    toE (cvpp2Z V (2 ^ r) t) - toE t ∈ latOf (rowsE B) ∧
      toE (cvpp2Z V (2 ^ r) t) ∈ cell (latOf (rowsE B)) := by
  have hV1 : V.map (((1 : ℕ) : ℤ) • ·) = V := by simp
  obtain ⟨⟨w, hw, hwe⟩, h2, -⟩ := cvpp2Z_scaled hB hV one_pos (t := t) (by simpa using ht)
  rw [hV1] at hwe h2
  refine ⟨?_, by rw [← cellS_one]; simpa using h2⟩
  rw [hwe, Nat.cast_one, one_smul]; exact hw

end CVPP2

/-! ## `CVPP` -/

/-- The halving of MV13's depth argument: `⌈log₂ ⌈α/2⌉⌉ < ⌈log₂ ⌈α⌉⌉` for `α > 1`. -/
theorem depthZ_half_lt {α : ℚ} (hα : 1 < α) : Nat.clog 2 ⌈α / 2⌉₊ < depthZ α := by
  unfold depthZ
  have hm : 2 ≤ ⌈α⌉₊ := by
    have : (1 : ℚ) < ⌈α⌉₊ := hα.trans_le (Nat.le_ceil α)
    exact_mod_cast this
  rw [Nat.clog_of_two_le one_lt_two hm]
  refine Nat.lt_succ_of_le (Nat.clog_mono_right 2 (Nat.ceil_le.mpr ?_))
  have h1 : α ≤ ⌈α⌉₊ := Nat.le_ceil α
  have h2 : ((⌈α⌉₊ : ℚ)) ≤ 2 * (((⌈α⌉₊ + 2 - 1) / 2 : ℕ) : ℚ) := by
    have : ⌈α⌉₊ ≤ 2 * ((⌈α⌉₊ + 2 - 1) / 2) := by omega
    exact_mod_cast this
  linarith

section CVPPLoop

variable {B : Fin r → Fin m → ℤ} {V : List (Fin m → ℤ)}

/-- If every relevant `u` has `ratio x u ≤ α` (`α > 0`), then `x ∈ αV̄(Λ)`, for the scan of an
integer target. -/
theorem mem_cellS_of_argmaxZ (hB : LinearIndependent ℤ B)
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) {t : Fin m → ℤ} {α : ℝ}
    (hα : 0 < α) (hle : ((argmaxZ t V).1 : ℝ) ≤ α) : toE t ∈ cellS α (latOf (rowsE B)) := by
  have : DiscreteTopology (latOf (rowsE B)) :=
    discreteTopology_span_int (linearIndependent_rowsE hB)
  obtain ⟨-, hqmax, -⟩ := argmaxZ_spec t V
  refine (mem_cellS_iff_relevant _ hα (toE t)).mpr fun u hu => ?_
  obtain ⟨w, rfl, -⟩ := exists_eq_toE_of_mem_latOf hu.1
  have h1 := hqmax w ((hV w).mpr hu)
  have h1' : ((ratioZ t w : ℚ) : ℝ) ≤ ((argmaxZ t V).1 : ℝ) := by exact_mod_cast h1
  rw [← ratio_toE] at h1'
  exact (ratio_le_iff hu.2.1 α).mp (h1'.trans hle)

/-- **`CVPP` loop**: with fuel above the depth, `CVPP` returns a point of `(t₀ + Λ) ∩ V̄(Λ)`, at
most as long as the current target. -/
theorem cvppLoopZ_spec (hB : LinearIndependent ℤ B)
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) (t₀ : Fin m → ℤ) :
    ∀ f t, toE t - toE t₀ ∈ latOf (rowsE B) → depthZ (argmaxZ t V).1 < f →
      toE (cvppLoopZ V (2 ^ r) f t) - toE t₀ ∈ latOf (rowsE B) ∧
      toE (cvppLoopZ V (2 ^ r) f t) ∈ cell (latOf (rowsE B)) ∧
      ‖toE (cvppLoopZ V (2 ^ r) f t)‖ ≤ ‖toE t‖ := by
  have : DiscreteTopology (latOf (rowsE B)) :=
    discreteTopology_span_int (linearIndependent_rowsE hB)
  intro f
  induction f with
  | zero => intro t _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro t ht hdep
    obtain ⟨hq0, hqmax, hqarg⟩ := argmaxZ_spec t V
    by_cases hq : (argmaxZ t V).1 ≤ 1
    · rw [cvppLoopZ, ite_eq_left hq]
      refine ⟨ht, ?_, le_rfl⟩
      rw [← cellS_one]
      exact mem_cellS_of_argmaxZ hB hV one_pos (by exact_mod_cast hq)
    · rw [cvppLoopZ, ite_eq_right hq]
      have hq1 : 1 < (argmaxZ t V).1 := lt_of_not_ge hq
      have hdepc := depthZ_half_lt hq1
      set c := scaleOf (argmaxZ t V).1 with hcdef
      have hc1 : 1 ≤ c := by
        rw [hcdef, scaleOf]; exact Nat.one_le_ceil_iff.mpr (by linarith)
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
      have hcα : (argmaxZ t V).1 ≤ 2 * c := by
        have := Nat.le_ceil ((argmaxZ t V).1 / 2)
        rw [hcdef, scaleOf]; linarith
      -- `t ∈ αV̄ ⊆ 2cV̄`
      have htα : toE t ∈ cellS (2 * c) (latOf (rowsE B)) :=
        mem_cellS_of_argmaxZ hB hV (by positivity) (by exact_mod_cast hcα)
      obtain ⟨⟨w, hw, hwe⟩, h2, h3⟩ := cvpp2Z_scaled hB hV hc1 htα
      set t' := cvpp2Z (V.map ((c : ℤ) • ·)) (2 ^ r) t with ht'def
      have ht't₀ : toE t' - toE t₀ ∈ latOf (rowsE B) := by
        have : toE t' - toE t₀ = (toE t' - toE t) + (toE t - toE t₀) := by abel
        rw [this, hwe]
        refine (latOf (rowsE B)).add_mem ?_ ht
        rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul]
        exact (latOf (rowsE B)).smul_of_tower_mem _ hw
      -- the new maximum is at most `c`, so the depth drops
      have hdep' : depthZ (argmaxZ t' V).1 < depthZ (argmaxZ t V).1 := by
        refine lt_of_le_of_lt ?_ hdepc
        unfold depthZ
        refine Nat.clog_mono_right 2 (Nat.ceil_le.mpr ?_)
        obtain ⟨hq0', hqmax', hqarg'⟩ := argmaxZ_spec t' V
        by_cases hpos : 0 < (argmaxZ t' V).1
        · obtain ⟨hmem, hrat⟩ := hqarg' hpos
          rw [← hrat]
          have hrel := (hV _).mp hmem
          have hle := (ratio_le_iff hrel.2.1 c).mpr ((mem_cellS_iff _ hcpos _).mp h2 _ hrel.1)
          rw [ratio_toE] at hle
          have : ((ratioZ t' (argmaxZ t' V).2 : ℚ) : ℝ) ≤ ((c : ℚ) : ℝ) := by
            simpa using hle
          exact_mod_cast this
        · push Not at hpos
          have : (0 : ℚ) ≤ c := by positivity
          linarith
      obtain ⟨g1, g2, g3⟩ := ih t' ht't₀ (by omega)
      exact ⟨g1, g2, g3.trans h3⟩

/-- **[MV13, Theorem 4.2]** On input the list `V = V(Λ)` of relevant vectors of a lattice
`Λ = L(B)` of rank `r` and a target point `t`, the `CVPP` function finds a vector in
`(t + Λ) ∩ V̄(Λ)`, i.e. a shortest vector of `t + Λ`; the result is at most as long as `t`. The
fuels `κ + 2` (`κ = ⌈log₂⌈α₀⌉⌉`, the depth) and `2ʳ` never run out. -/
theorem theorem_4_2 (hB : LinearIndependent ℤ B)
    (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B))) (t : Fin m → ℤ) :
    toE (cvppZ r V t) - toE t ∈ latOf (rowsE B) ∧ toE (cvppZ r V t) ∈ cell (latOf (rowsE B)) ∧
      IsShortestIn (latOf (rowsE B)) (toE t) (toE (cvppZ r V t)) ∧
      ‖toE (cvppZ r V t)‖ ≤ ‖toE t‖ := by
  obtain ⟨h1, h2, h3⟩ := cvppLoopZ_spec hB hV t (depthZ (argmaxZ t V).1 + 2) t
    (by simp) (by omega)
  exact ⟨h1, h2, isShortestIn_of_mem_cell h1 h2, h3⟩

end CVPPLoop

end ShortestVectorLIP.MV13

end
