import ShortestVectorLIP.MV13.Bounds

/-!
# [MV13] on the word RAM, II: the Level-F functions in the form of the programs

The word-RAM implementation of the Voronoi cell algorithm of Micciancio–Voulgaris
(`ShortestVectorLIP.MV13.mv13Run`) computes the Level-F functions of `MV13.Algorithms` exactly,
but not literally: the Level-F functions are written for proofs. This module restates them in the
form the programs execute and proves that the outputs coincide. It proves no numbered lemma of the
paper.

* `bits01_eq`: the list `{0,1}ʲ` of `VRelevant` is `idx ↦ (bit i of idx)ᵢ` over `idx < 2ʲ`, so
  `vRelevantZ_eq` runs `RankReduce` on the targets `∑ᵢ bitZ idx i • bᵢ`, `idx < 2ⁿ`.
* `rrLoopI`: the loop of `RankReduce` in integers. On the doubled basis `2B` and a lattice point
  `t = ∑ cᵢ bᵢ` of `L(B)` the center is `a = −c_n/2` (`rrCenter_two_smul_sum'`), the projection
  `τ²` vanishes (`rrTau2_eq_zero`), and `d ‖b*_n‖² = D` for the Gram determinants `d = d_{n−1}`,
  `D = d_n`; so the test `(i − a)²‖2b*_n‖² + τ² < ‖x‖²` is the integer comparison
  `(2i + c_n)² D < d ‖x‖²` and the choice of the next layer compares `|2 hi + c_n|` and
  `|2 lo + c_n|` (`rankReduceZ_two_smul_eq`, `rankReduceTargets_two_smul_eq`). Each oracle call
  `cvp (t + i bₙ)` is evaluated once (`rrNext`).
* `gsDet_prefixZ`: the Gram determinants of a prefix `B_j` are those of `B`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open ShortestVectorLIP.MV13
open ShortestVectorLIP.LLL (toK vecK gso gsNormSq gsNormSqNat gsDet proj lllInt)

variable {m : ℕ}

/-! ### The list `{0,1}ʲ` -/

/-- Bit `i` of `idx`, as an integer. -/
def bitZ (idx i : ℕ) : ℤ := ((idx / 2 ^ i % 2 : ℕ) : ℤ)

/-- A bit is `0` or `1`. -/
theorem bitZ_zero_or_one (idx i : ℕ) : bitZ idx i = 0 ∨ bitZ idx i = 1 := by
  unfold bitZ
  rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ i) with h | h <;> rw [h] <;> simp

/-- `range (2n)` lists the pairs `2i, 2i + 1`. -/
theorem range_two_mul (n : ℕ) :
    List.range (2 * n) = (List.range n).flatMap fun i => [2 * i, 2 * i + 1] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append]
    simp

/-- The bits of `idx` as a vector of `Fin j`. -/
def bitsVec (j idx : ℕ) : Fin j → ℤ := fun i => bitZ idx i

/-- `2 idx / 2^{i+1} = idx / 2^i`. -/
theorem div_pow_succ_two_mul (idx i : ℕ) : 2 * idx / 2 ^ (i + 1) = idx / 2 ^ i := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ two_pos]

/-- `(2 idx + 1) / 2^{i+1} = idx / 2^i`. -/
theorem div_pow_succ_two_mul_add_one (idx i : ℕ) :
    (2 * idx + 1) / 2 ^ (i + 1) = idx / 2 ^ i := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  congr 1
  omega

/-- The bits of `2 idx`: a `0` followed by the bits of `idx`. -/
theorem bitsVec_two_mul (j idx : ℕ) :
    bitsVec (j + 1) (2 * idx) = Fin.cons 0 (bitsVec j idx) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [bitsVec, bitZ]
  · simp only [bitsVec, bitZ, Fin.cons_succ, Fin.val_succ, div_pow_succ_two_mul]

/-- The bits of `2 idx + 1`: a `1` followed by the bits of `idx`. -/
theorem bitsVec_two_mul_add_one (j idx : ℕ) :
    bitsVec (j + 1) (2 * idx + 1) = Fin.cons 1 (bitsVec j idx) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [bitsVec, bitZ, Nat.add_mod]
  · simp only [bitsVec, bitZ, Fin.cons_succ, Fin.val_succ, div_pow_succ_two_mul_add_one]

/-- **The list `{0,1}ʲ` of `VRelevant`**: entry `idx` is the vector of the bits of `idx`. -/
theorem bits01_eq : ∀ j : ℕ, bits01 j = (List.range (2 ^ j)).map (bitsVec j)
  | 0 => by
    simp only [bits01, pow_zero, List.range_one, List.map_cons, List.map_nil]
    congr 1
    funext i
    exact i.elim0
  | j + 1 => by
    rw [bits01, bits01_eq j, pow_succ, Nat.mul_comm, range_two_mul, List.flatMap_map,
      List.map_flatMap]
    refine List.flatMap_congr fun idx _ => ?_
    simp [bitsVec_two_mul, bitsVec_two_mul_add_one]

/-- **`VRelevant` over `idx < 2ⁿ`**: `RankReduce` on the doubled basis and the target
`∑ᵢ bitZ idx i • bᵢ`. -/
theorem vRelevantZ_eq {j : ℕ} (B : Fin (j + 1) → Fin m → ℤ) (V : List (Fin m → ℤ)) :
    vRelevantZ B V = (List.range (2 ^ (j + 1))).map fun idx =>
      rankReduceZ (fun i => (2 : ℤ) • B i) (cvppZ j (V.map ((2 : ℤ) • ·)))
        (∑ i : Fin (j + 1), bitZ idx (i : ℕ) • B i) := by
  rw [vRelevantZ, bits01_eq, List.map_map]
  rfl

/-! ### The loop of `RankReduce` in integers -/

/-- The next layer in integers: `hi` if `|2 hi + c| ≤ |2 lo + c|`, else `lo` (the closer of
`lo`, `hi` to `a = −c/2`, ties to `hi`). -/
def rrChooseI (c lo hi : ℤ) : ℤ := if |2 * hi + c| ≤ |2 * lo + c| then hi else lo

/-- The test of the loop in integers: `(2i + c)² D < d ‖x‖²`. -/
def rrTest (c D d lo hi : ℤ) (x : Fin m → ℤ) : Prop :=
  (2 * rrChooseI c lo hi + c) ^ 2 * D < d * (x ⬝ᵥ x)

instance (c D d lo hi : ℤ) (x : Fin m → ℤ) : Decidable (rrTest c D d lo hi x) := by
  unfold rrTest; infer_instance

/-- One iteration of the loop: the new pointers and the new `x`, with one oracle call. -/
def rrNext (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) (c lo hi : ℤ)
    (x : Fin m → ℤ) : ℤ × ℤ × (Fin m → ℤ) :=
  (if rrChooseI c lo hi = hi then lo else lo - 1,
    if rrChooseI c lo hi = hi then hi + 1 else hi,
    if cvp (t + rrChooseI c lo hi • bn) ⬝ᵥ cvp (t + rrChooseI c lo hi • bn) < x ⬝ᵥ x then
      cvp (t + rrChooseI c lo hi • bn) else x)

/-- **The loop of `RankReduce` in integers**, with fuel. -/
def rrLoopI (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) (c D d : ℤ) :
    ℕ → ℤ → ℤ → (Fin m → ℤ) → (Fin m → ℤ)
  | 0, _, _, x => x
  | f + 1, lo, hi, x =>
    if rrTest c D d lo hi x then
      rrLoopI cvp t bn c D d f (rrNext cvp t bn c lo hi x).1 (rrNext cvp t bn c lo hi x).2.1
        (rrNext cvp t bn c lo hi x).2.2
    else x

/-- **The targets of the oracle calls of `rrLoopI`**, in order. -/
def rrTargetsI (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) (c D d : ℤ) :
    ℕ → ℤ → ℤ → (Fin m → ℤ) → List (Fin m → ℤ)
  | 0, _, _, _ => []
  | f + 1, lo, hi, x =>
    if rrTest c D d lo hi x then
      (t + rrChooseI c lo hi • bn) :: rrTargetsI cvp t bn c D d f (rrNext cvp t bn c lo hi x).1
        (rrNext cvp t bn c lo hi x).2.1 (rrNext cvp t bn c lo hi x).2.2
    else []

section Bridge

variable {a g τ2 : ℚ} {c D d : ℤ}

/-- The rational choice of the layer is the integer one, for `a = −c/2`. -/
theorem rrChooseQ_eq (ha : a = -((c : ℚ) / 2)) (lo hi : ℤ) :
    rrChooseQ a lo hi = rrChooseI c lo hi := by
  have e : ∀ z : ℤ, |(z : ℚ) - a| = |((2 * z + c : ℤ) : ℚ)| / 2 := by
    intro z
    rw [ha]
    have : (z : ℚ) - -((c : ℚ) / 2) = ((2 * z + c : ℤ) : ℚ) / 2 := by push_cast; ring
    rw [this, abs_div]
    norm_num
  unfold rrChooseQ rrChooseI
  rw [e hi, e lo]
  congr 1
  apply propext
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 2)]
  exact_mod_cast Iff.rfl

/-- The rational test of the loop is the integer one. -/
theorem rrTestQ_iff (ha : a = -((c : ℚ) / 2)) (hτ : τ2 = 0) (hd : 0 < d)
    (hg : g * d = 4 * D) (lo hi : ℤ) (x : Fin m → ℤ) :
    ((rrChooseQ a lo hi : ℚ) - a) ^ 2 * g + τ2 < ((x ⬝ᵥ x : ℤ) : ℚ) ↔
      rrTest c D d lo hi x := by
  rw [rrChooseQ_eq ha, rrTest, hτ, add_zero]
  set i := rrChooseI c lo hi
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have e : ((i : ℚ) - a) ^ 2 * g = ((2 * i + c) ^ 2 * D : ℤ) / d := by
    rw [ha, eq_div_iff hdQ.ne']
    push_cast
    have : g = 4 * D / d := by rw [eq_div_iff hdQ.ne']; exact hg
    rw [this]
    field_simp
    ring
  rw [e, div_lt_iff₀ hdQ]
  constructor
  · intro h
    have : (((2 * i + c) ^ 2 * D : ℤ) : ℚ) < ((d * (x ⬝ᵥ x) : ℤ) : ℚ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast this
  · intro h
    have : (((2 * i + c) ^ 2 * D : ℤ) : ℚ) < ((d * (x ⬝ᵥ x) : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at this ⊢; linarith

/-- **The loop of `RankReduce` is the integer loop** under the data of a lattice point of the
doubled basis. -/
theorem rrLoopZ_eq_rrLoopI (ha : a = -((c : ℚ) / 2)) (hτ : τ2 = 0) (hd : 0 < d)
    (hg : g * d = 4 * D) (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) :
    ∀ (f : ℕ) (lo hi : ℤ) (x : Fin m → ℤ),
      rrLoopZ cvp t bn a g τ2 f lo hi x = rrLoopI cvp t bn c D d f lo hi x := by
  intro f
  induction f with
  | zero => intro lo hi x; rfl
  | succ f ih =>
    intro lo hi x
    rw [rrLoopZ, rrLoopI]
    by_cases h : rrTest c D d lo hi x
    · rw [ite_eq_left ((rrTestQ_iff ha hτ hd hg lo hi x).mpr h), ite_eq_left h, ih,
        rrChooseQ_eq ha]
      rfl
    · rw [ite_eq_right (fun h' => h ((rrTestQ_iff ha hτ hd hg lo hi x).mp h')), ite_eq_right h]

/-- **The targets of `RankReduce` are those of the integer loop.** -/
theorem rrTargetsZ_eq_rrTargetsI (ha : a = -((c : ℚ) / 2)) (hτ : τ2 = 0) (hd : 0 < d)
    (hg : g * d = 4 * D) (cvp : (Fin m → ℤ) → (Fin m → ℤ)) (t bn : Fin m → ℤ) :
    ∀ (f : ℕ) (lo hi : ℤ) (x : Fin m → ℤ),
      rrTargetsZ cvp t bn a g τ2 f lo hi x = rrTargetsI cvp t bn c D d f lo hi x := by
  intro f
  induction f with
  | zero => intro lo hi x; rfl
  | succ f ih =>
    intro lo hi x
    rw [rrTargetsZ, rrTargetsI]
    by_cases h : rrTest c D d lo hi x
    · rw [ite_eq_left ((rrTestQ_iff ha hτ hd hg lo hi x).mpr h), ite_eq_left h, ih,
        rrChooseQ_eq ha]
      rfl
    · rw [ite_eq_right (fun h' => h ((rrTestQ_iff ha hτ hd hg lo hi x).mp h')), ite_eq_right h]

end Bridge

/-! ### The data of `RankReduce` on the doubled basis -/

section Doubled

variable {r : ℕ}

/-- The center of `RankReduce` on `2B` at `∑ cᵢ bᵢ` is `−c_n/2` (in `ℚ`). -/
theorem rrCenter_two_smul_sum' {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (c : Fin (r + 1) → ℤ) :
    rrCenter (fun i => (2 : ℤ) • B i) (∑ i, c i • B i) = -((c (Fin.last r) : ℚ) / 2) := by
  have h := rrCenter_two_smul_sum hB c
  have h2 : ((-((c (Fin.last r) : ℚ) / 2) : ℚ) : ℝ) = -((c (Fin.last r) : ℝ) / 2) := by
    push_cast; ring
  rw [← h2] at h
  exact_mod_cast h

/-- **The projection of a lattice point vanishes**: `τ² = 0` for `t = ∑ cᵢ bᵢ` on `2B`. -/
theorem rrTau2_eq_zero (B : Fin (r + 1) → Fin m → ℤ) (c : Fin (r + 1) → ℤ) :
    rrTau2 (fun i => (2 : ℤ) • B i) (∑ i, c i • B i) = 0 := by
  set b : Fin (r + 1) → Fin m → ℚ := toK (fun i => (2 : ℤ) • B i) with hb
  set v : Fin m → ℚ := vecK (∑ i, c i • B i) with hv
  set p := proj b (r + 1) v with hp
  have hpb : ∀ t : Fin (r + 1), p ⬝ᵥ b t = 0 := fun t => ShortestVectorLIP.LLL.proj_dot_b b
    (r + 1) v (t := t) t.2
  have hspan : ∀ y ∈ Submodule.span ℚ (Set.range b), y ⬝ᵥ p = 0 := by
    intro y hy
    refine ShortestVectorLIP.LLL.dot_eq_zero_of_mem_span hy ?_
    rintro u ⟨t, rfl⟩
    rw [dotProduct_comm]; exact hpb t
  have hsub : v - p ∈ Submodule.span ℚ (Set.range b) := by
    have h := ShortestVectorLIP.LLL.sub_proj_mem_span b (le_refl (r + 1)) v
    have he : Set.range (ShortestVectorLIP.LLL.prefixFam b (r + 1) (le_refl (r + 1))) =
        Set.range b := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨Fin.castLE le_rfl s, rfl⟩
      · rintro ⟨s, rfl⟩; exact ⟨s, rfl⟩
    rw [he] at h
    exact h
  have hvmem : v ∈ Submodule.span ℚ (Set.range b) := by
    have hvsum : v = ∑ i, ((c i : ℚ) / 2) • b i := by
      funext col
      simp only [hv, hb, vecK, toK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hvsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hpmem : p ∈ Submodule.span ℚ (Set.range b) := by
    have : p = v - (v - p) := by abel
    rw [this]
    exact Submodule.sub_mem _ hvmem hsub
  show p ⬝ᵥ p = 0
  exact hspan p hpmem

/-- `‖(2b)*_n‖² d = 4 D` with `d = d_{n−1}`, `D = d_n` the Gram determinants of `B`. -/
theorem gsNormSq_two_smul_mul_gsDet (B : Fin (r + 1) → Fin m → ℤ) :
    gsNormSq (toK (fun i => (2 : ℤ) • B i) : Fin (r + 1) → Fin m → ℚ) (Fin.last r) *
        gsDet (toK B : Fin (r + 1) → Fin m → ℚ) r =
      4 * gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1) := by
  rw [toK_two_smul, gsNormSq_smul_family (2 : ℚ) two_ne_zero,
    ShortestVectorLIP.LLL.gsDet_succ _ (Nat.lt_succ_self r)]
  have : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
  rw [this]
  ring

/-- **`RankReduce` on the doubled basis at a lattice point is the integer loop**, for integers
`d`, `D` equal to the Gram determinants `d_{n−1}`, `d_n` of `B` and `c_n ∈ {0, 1}`. -/
theorem rankReduceZ_two_smul_eq {B : Fin (r + 1) → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (cvp : (Fin m → ℤ) → (Fin m → ℤ)) {c : Fin (r + 1) → ℤ}
    (hc : c (Fin.last r) = 0 ∨ c (Fin.last r) = 1) {d D : ℤ}
    (hd : (d : ℚ) = gsDet (toK B : Fin (r + 1) → Fin m → ℚ) r)
    (hD : (D : ℚ) = gsDet (toK B : Fin (r + 1) → Fin m → ℚ) (r + 1)) :
    rankReduceZ (fun i => (2 : ℤ) • B i) cvp (∑ i, c i • B i) =
      rrLoopI cvp (∑ i, c i • B i) ((2 : ℤ) • B (Fin.last r)) (c (Fin.last r)) D d
        (rrFuel (fun i => (2 : ℤ) • B i)) (-c (Fin.last r)) (1 - c (Fin.last r))
        (∑ i, c i • B i) ∧
    rankReduceTargets (fun i => (2 : ℤ) • B i) cvp (∑ i, c i • B i) =
      rrTargetsI cvp (∑ i, c i • B i) ((2 : ℤ) • B (Fin.last r)) (c (Fin.last r)) D d
        (rrFuel (fun i => (2 : ℤ) • B i)) (-c (Fin.last r)) (1 - c (Fin.last r))
        (∑ i, c i • B i) := by
  have hQ := ShortestVectorLIP.LLL.linearIndependent_toK_rat hB
  have ha := rrCenter_two_smul_sum' hB c
  have hτ := rrTau2_eq_zero B c
  have hdpos : 0 < d := by
    have := ShortestVectorLIP.LLL.gsDet_pos hQ r
    rw [← hd] at this; exact_mod_cast this
  have hg : gsNormSq (toK (fun i => (2 : ℤ) • B i) : Fin (r + 1) → Fin m → ℚ) (Fin.last r) *
      (d : ℚ) = 4 * D := by rw [hd, hD]; exact gsNormSq_two_smul_mul_gsDet B
  have hfl : ⌊rrCenter (fun i => (2 : ℤ) • B i) (∑ i, c i • B i)⌋ = -c (Fin.last r) := by
    rw [ha]
    rcases hc with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [rankReduceZ, rrLoopZ_eq_rrLoopI ha hτ hdpos hg, hfl]
    congr 1
    ring
  · rw [rankReduceTargets, rrTargetsZ_eq_rrTargetsI ha hτ hdpos hg, hfl]
    congr 1
    ring

end Doubled

/-! ### Gram determinants of prefixes -/

/-- The Gram determinants `d_l`, `l ≤ j`, of a prefix `B_j` are those of `B`. -/
theorem gsDet_prefixZ {r : ℕ} (B : Fin r → Fin m → ℤ) {j : ℕ} (hj : j ≤ r) {l : ℕ}
    (hl : l ≤ j) :
    gsDet (toK (prefixZ B j) : Fin j → Fin m → ℚ) l = gsDet (toK B : Fin r → Fin m → ℚ) l := by
  unfold gsDet
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < j := lt_of_lt_of_le (Finset.mem_range.mp hi) hl
  unfold gsNormSqNat
  rw [dite_eq_left hi', dite_eq_left (lt_of_lt_of_le hi' hj), gsNormSq_prefixZ hj ⟨i, hi'⟩]
  rfl

end ShortestVectorLIP.WordRAM.MV13W
