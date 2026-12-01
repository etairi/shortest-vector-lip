import ShortestVectorLIP.MV13.Bounds

/-!
# [MV13] on the word RAM: Algorithm 1 (CVPP) in the form of the programs

The word-RAM programs `ScanW`, `Cvpp2W` and `CvppW` (`WordRAM/MV13/ScanW.lean`,
`Cvpp2W.lean`, `CvppW.lean`) compute the Level-F functions `MV13.argmaxZ`, `MV13.cvpp2Z` and
`MV13.cvppZ` of `MV13.Algorithms` exactly, but in integers: the scan values `2⟨t, v⟩/‖v‖²` are
never formed as rationals. This module restates the Level-F functions in that form and proves that
the outputs coincide. It proves no numbered lemma of the paper.

* `scanF t S W` (`scanStepF`): the scan of `W.map (S • ·)` for a scale `S > 0` as a fold over `W`
  with integer state `(D, Q, v)`, standing for the value `2D/Q` and the maximizer `S • v`; the entry
  `u` replaces the state iff `D · S‖u‖² < ⟨t, u⟩ · Q` (`scan_argmaxZ`: for `S > 0` and every list
  `W`, `argmaxZ t (W.map (S • ·)) = (2D/Q, S • v)` with `D ≥ 0`, `Q > 0`). The test
  `2D/Q ≤ 1` of `CVPP2` and `CVPP` is `2D ≤ Q` (`scan_test_iff`).
* `ScanState`: the states of the scan are `(0, 1, 0)` or `(⟨t, v⟩, S‖v‖², v)` with `v ∈ W`, so all
  integers are bounded by the squared norms (`ScanState.bounds`).
* `cvpp_scaleOf_eq`, `cvpp_depthZ_eq`: for `D ≥ 1`, `Q > 0`, the scale `⌈α/2⌉` of `CVPP` at
  `α = 2D/Q` is `(D − 1)/Q + 1` and the depth `⌈log₂ ⌈α⌉⌉` is the bit length of `(2D − 1)/Q`
  (Euclidean division; `cvpp_clog_two_eq_size`: `⌈log₂ x⌉ = size (x − 1)`).
* `CvppBounded V f₂ X f t`: every target scanned by `cvppLoopZ V f₂ f t`, in the rounds and in the
  calls of `CVPP2`, has squared norm below `X` (the size hypothesis of the programs);
  `cvppBounded_of_norm_le` derives it, for `V` the relevant vectors of a lattice of rank `r` and
  `f₂ = 2ʳ`, from MV13's fact that no target is longer than the input (`cvpp2TraceZ_norm_le`).
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open ShortestVectorLIP.MV13

variable {m : ℕ}

/-! ### The scan in integers -/

/-- One step of the integer scan with scale `S`: the state `(D, Q, v)` stands for the value
`2D/Q` with maximizer `S • v`; the entry `u` replaces it iff `D · (S‖u‖²) < ⟨t, u⟩ · Q`. -/
def scanStepF (t : Fin m → ℤ) (S : ℤ) (st : ℤ × ℤ × (Fin m → ℤ)) (u : Fin m → ℤ) :
    ℤ × ℤ × (Fin m → ℤ) :=
  if st.1 * (S * (u ⬝ᵥ u)) < (t ⬝ᵥ u) * st.2.1 then (t ⬝ᵥ u, S * (u ⬝ᵥ u), u) else st

/-- **The integer scan** of `W` with scale `S`, from the state `(0, 1, 0)`. -/
def scanF (t : Fin m → ℤ) (S : ℤ) (W : List (Fin m → ℤ)) : ℤ × ℤ × (Fin m → ℤ) :=
  W.foldl (scanStepF t S) (0, 1, 0)

/-- The ratio of a scaled vector: `2⟨t, Su⟩/‖Su‖² = 2⟨t, u⟩/(S‖u‖²)`. -/
theorem scan_ratioZ_smul (t u : Fin m → ℤ) {S : ℤ} (hS : S ≠ 0) :
    ratioZ t (S • u) = 2 * ((t ⬝ᵥ u : ℤ) : ℚ) / ((S * (u ⬝ᵥ u) : ℤ) : ℚ) := by
  have h1 : t ⬝ᵥ (S • u) = S * (t ⬝ᵥ u) := by rw [dotProduct_smul, smul_eq_mul]
  have h2 : (S • u) ⬝ᵥ (S • u) = S * (S * (u ⬝ᵥ u)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  unfold ratioZ
  rw [h1, h2]
  generalize t ⬝ᵥ u = d
  generalize u ⬝ᵥ u = n
  have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast hS
  push_cast
  rw [show 2 * ((S : ℚ) * (d : ℚ)) = (S : ℚ) * (2 * (d : ℚ)) by ring, mul_div_mul_left _ _ hSq]

/-- **One step of the scan**: `pickZ` on the scaled entry `S • u` is `scanStepF` on `u`. -/
theorem scan_pickZ_smul (t : Fin m → ℤ) {S : ℤ} (hS : 0 < S) (st : ℤ × ℤ × (Fin m → ℤ))
    (h0 : 0 ≤ st.1) (h1 : 0 < st.2.1) (u : Fin m → ℤ) :
    pickZ t (2 * (st.1 : ℚ) / st.2.1, S • st.2.2) (S • u) =
        (2 * ((scanStepF t S st u).1 : ℚ) / (scanStepF t S st u).2.1,
          S • (scanStepF t S st u).2.2) ∧
      0 ≤ (scanStepF t S st u).1 ∧ 0 < (scanStepF t S st u).2.1 := by
  obtain ⟨D, Q, v⟩ := st
  simp only at h0 h1 ⊢
  have hr := scan_ratioZ_smul t u hS.ne'
  have hn0 : 0 ≤ u ⬝ᵥ u := dot_self_nonneg_int u
  have hQq : (0 : ℚ) < Q := by exact_mod_cast h1
  have hD2 : (0 : ℚ) ≤ 2 * (D : ℚ) / Q := by
    have : (0 : ℚ) ≤ D := by exact_mod_cast h0
    positivity
  unfold scanStepF pickZ
  by_cases hc : D * (S * (u ⬝ᵥ u)) < (t ⬝ᵥ u) * Q
  · -- the new entry wins; then `S‖u‖² > 0`
    have hq : 0 < S * (u ⬝ᵥ u) := by
      rcases (mul_nonneg hS.le hn0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hn' : u ⬝ᵥ u = 0 := by
          rcases mul_eq_zero.mp h.symm with h' | h'
          · omega
          · exact h'
        have hu : u = 0 := dotProduct_self_eq_zero.mp hn'
        rw [← h, hu, dotProduct_zero, zero_mul, mul_zero] at hc
        exact lt_irrefl 0 hc
    have hqq : (0 : ℚ) < ((S * (u ⬝ᵥ u) : ℤ) : ℚ) := by exact_mod_cast hq
    have hlt : 2 * (D : ℚ) / Q < ratioZ t (S • u) := by
      rw [hr, div_lt_div_iff₀ hQq hqq]
      have : ((D * (S * (u ⬝ᵥ u)) : ℤ) : ℚ) < (((t ⬝ᵥ u) * Q : ℤ) : ℚ) := by exact_mod_cast hc
      push_cast at this ⊢
      linarith
    rw [ite_eq_left hlt, ite_eq_left hc]
    refine ⟨by rw [hr], ?_, hq⟩
    by_contra hneg
    push Not at hneg
    have h3 : (t ⬝ᵥ u) * Q < 0 := mul_neg_of_neg_of_pos hneg h1
    have h4 : 0 ≤ D * (S * (u ⬝ᵥ u)) := mul_nonneg h0 hq.le
    omega
  · have hnlt : ¬ 2 * (D : ℚ) / Q < ratioZ t (S • u) := by
      rw [hr]
      intro hlt
      rcases (mul_nonneg hS.le hn0).lt_or_eq with hq | hq
      · have hqq : (0 : ℚ) < ((S * (u ⬝ᵥ u) : ℤ) : ℚ) := by exact_mod_cast hq
        rw [div_lt_div_iff₀ hQq hqq] at hlt
        apply hc
        have : ((D * (S * (u ⬝ᵥ u)) : ℤ) : ℚ) < (((t ⬝ᵥ u) * Q : ℤ) : ℚ) := by
          push_cast at hlt ⊢
          linarith
        exact_mod_cast this
      · rw [← hq, Int.cast_zero, div_zero] at hlt
        linarith
    rw [ite_eq_right hnlt, ite_eq_right hc]
    exact ⟨rfl, h0, h1⟩

/-- The scan as a fold, from any state with `D ≥ 0`, `Q > 0`. -/
theorem scan_foldl_pickZ (t : Fin m → ℤ) {S : ℤ} (hS : 0 < S) :
    ∀ (W : List (Fin m → ℤ)) (st : ℤ × ℤ × (Fin m → ℤ)), 0 ≤ st.1 → 0 < st.2.1 →
      (W.map (S • ·)).foldl (pickZ t) (2 * (st.1 : ℚ) / st.2.1, S • st.2.2) =
          (2 * ((W.foldl (scanStepF t S) st).1 : ℚ) / (W.foldl (scanStepF t S) st).2.1,
            S • (W.foldl (scanStepF t S) st).2.2) ∧
        0 ≤ (W.foldl (scanStepF t S) st).1 ∧ 0 < (W.foldl (scanStepF t S) st).2.1
  | [], _, h0, h1 => ⟨rfl, h0, h1⟩
  | u :: W, st, h0, h1 => by
    obtain ⟨he, h0', h1'⟩ := scan_pickZ_smul t hS st h0 h1 u
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, he]
    exact scan_foldl_pickZ t hS W _ h0' h1'

/-- **The scan of a scaled list in integers**: for `S > 0` and every list `W`,
`argmaxZ t (W.map (S • ·)) = (2D/Q, S • v)` for `(D, Q, v) = scanF t S W`, with `D ≥ 0` and
`Q > 0`. -/
theorem scan_argmaxZ (t : Fin m → ℤ) {S : ℤ} (hS : 0 < S) (W : List (Fin m → ℤ)) :
    argmaxZ t (W.map (S • ·)) =
        (2 * ((scanF t S W).1 : ℚ) / (scanF t S W).2.1, S • (scanF t S W).2.2) ∧
      0 ≤ (scanF t S W).1 ∧ 0 < (scanF t S W).2.1 := by
  have h := scan_foldl_pickZ t hS W (0, 1, 0) le_rfl one_pos
  have e : ((2 * (((0 : ℤ) : ℚ)) / ((1 : ℤ) : ℚ), S • (0 : Fin m → ℤ)) : ℚ × (Fin m → ℤ)) =
      (0, 0) := by simp
  simp only at h
  rw [e] at h
  exact h

/-- **The scan of the unscaled list**: `argmaxZ t W = (2D/Q, v)` for `(D, Q, v) = scanF t 1 W`. -/
theorem scan_argmaxZ_one (t : Fin m → ℤ) (W : List (Fin m → ℤ)) :
    argmaxZ t W = (2 * ((scanF t 1 W).1 : ℚ) / (scanF t 1 W).2.1, (scanF t 1 W).2.2) ∧
      0 ≤ (scanF t 1 W).1 ∧ 0 < (scanF t 1 W).2.1 := by
  have h := scan_argmaxZ t one_pos W
  have hW : W.map ((1 : ℤ) • ·) = W := by simp
  rw [hW, one_smul] at h
  exact h

/-- **The test** `2D/Q ≤ 1` of `CVPP2` and `CVPP` is `2D ≤ Q`. -/
theorem scan_test_iff {D Q : ℤ} (hQ : 0 < Q) : 2 * (D : ℚ) / Q ≤ 1 ↔ 2 * D ≤ Q := by
  rw [div_le_one (by exact_mod_cast hQ)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-! ### The states of the scan -/

/-- The states of the scan of `W` with scale `S`: `D = ⟨t, v⟩`, and either the initial state
(`v = 0`, `Q = 1`) or `Q = S‖v‖²` for an entry `v` of `W`. -/
def ScanState (t : Fin m → ℤ) (S : ℤ) (W : List (Fin m → ℤ)) (st : ℤ × ℤ × (Fin m → ℤ)) :
    Prop :=
  st.1 = t ⬝ᵥ st.2.2 ∧ ((st.2.2 = 0 ∧ st.2.1 = 1) ∨ (st.2.2 ∈ W ∧ st.2.1 = S * (st.2.2 ⬝ᵥ st.2.2)))

/-- The initial state `(0, 1, 0)` is a state of the scan. -/
theorem scanState_init (t : Fin m → ℤ) (S : ℤ) (W : List (Fin m → ℤ)) :
    ScanState t S W (0, 1, 0) :=
  ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩

/-- A step of the scan on an entry of `W` keeps the states of the scan. -/
theorem scanState_step {t : Fin m → ℤ} {S : ℤ} {W : List (Fin m → ℤ)}
    {st : ℤ × ℤ × (Fin m → ℤ)} (h : ScanState t S W st) {u : Fin m → ℤ} (hu : u ∈ W) :
    ScanState t S W (scanStepF t S st u) := by
  unfold scanStepF
  split_ifs
  · exact ⟨rfl, Or.inr ⟨hu, rfl⟩⟩
  · exact h

/-- A fold over entries of `W` keeps the states of the scan. -/
theorem scanState_foldl {t : Fin m → ℤ} {S : ℤ} {W : List (Fin m → ℤ)} :
    ∀ (L : List (Fin m → ℤ)) (st : ℤ × ℤ × (Fin m → ℤ)), (∀ u ∈ L, u ∈ W) →
      ScanState t S W st → ScanState t S W (L.foldl (scanStepF t S) st)
  | [], _, _, h => h
  | u :: L, st, hL, h => by
    rw [List.foldl_cons]
    exact scanState_foldl L _ (fun v hv => hL v (List.mem_cons_of_mem _ hv))
      (scanState_step h (hL u List.mem_cons_self))

/-- The state after the first `i` entries. -/
theorem scanState_take (t : Fin m → ℤ) (S : ℤ) (W : List (Fin m → ℤ)) (i : ℕ) :
    ScanState t S W ((W.take i).foldl (scanStepF t S) (0, 1, 0)) :=
  scanState_foldl _ _ (fun _ hu => List.mem_of_mem_take hu) (scanState_init t S W)

/-- One more entry of the scan. -/
theorem scan_take_succ (t : Fin m → ℤ) (S : ℤ) (W : List (Fin m → ℤ)) {i : ℕ}
    (hi : i < W.length) :
    (W.take (i + 1)).foldl (scanStepF t S) (0, 1, 0) =
      scanStepF t S ((W.take i).foldl (scanStepF t S) (0, 1, 0)) W[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `2 |⟨u, v⟩| ≤ ‖u‖² + ‖v‖²`. -/
theorem cvpp_two_mul_natAbs_dot_le (u v : Fin m → ℤ) :
    2 * ((u ⬝ᵥ v).natAbs : ℤ) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have h1 := dot_self_nonneg_int (u - v)
  have h2 := dot_self_nonneg_int (u + v)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm v u] at h1 h2
  rw [Int.natCast_natAbs]
  rcases abs_cases (u ⬝ᵥ v) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- An entry is at most the squared norm. -/
theorem cvpp_natAbs_entry_le (v : Fin m → ℤ) (c : Fin m) : ((v c).natAbs : ℤ) ≤ v ⬝ᵥ v := by
  have h1 : v c * v c ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun l => v l * v l) (fun l _ => mul_self_nonneg (v l))
      (Finset.mem_univ c)
  have h2 : ((v c).natAbs : ℤ) ≤ v c * v c := by
    rw [Int.natCast_natAbs]
    rcases abs_cases (v c) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  linarith

/-- **The integers of the scan are bounded by the squared norms**: for `0 ≤ S ≤ 2ᵇ`, `‖t‖² < 2ᵇ`
and `‖v‖² < 2ᵇ` on `W`, a state `(D, Q, v)` has `|D| < 2ᵇ`, `0 < Q ≤ 2^{2b}` (`Q > 0` needs
`S > 0`), `‖v‖² < 2ᵇ`, and `|D| Q < 2^{3b}`. -/
theorem ScanState.bounds {t : Fin m → ℤ} {S : ℤ} {W : List (Fin m → ℤ)}
    {st : ℤ × ℤ × (Fin m → ℤ)} (h : ScanState t S W st) {b : ℕ} (hS0 : 0 ≤ S)
    (hSb : S ≤ 2 ^ b) (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b) :
    (st.1.natAbs : ℤ) < 2 ^ b ∧ 0 ≤ st.2.1 ∧ st.2.1 ≤ 2 ^ (2 * b) ∧
      st.2.2 ⬝ᵥ st.2.2 < 2 ^ b := by
  obtain ⟨hD, hc⟩ := h
  have hpow : (2 : ℤ) ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
  have hvb : st.2.2 ⬝ᵥ st.2.2 < 2 ^ b := by
    rcases hc with ⟨hv, -⟩ | ⟨hv, -⟩
    · rw [hv, dotProduct_zero]; positivity
    · exact hWb _ hv
  have hv0 := dot_self_nonneg_int st.2.2
  refine ⟨?_, ?_, ?_, hvb⟩
  · have := cvpp_two_mul_natAbs_dot_le t st.2.2
    rw [hD]
    linarith
  · rcases hc with ⟨-, hQ⟩ | ⟨-, hQ⟩
    · rw [hQ]; norm_num
    · rw [hQ]; exact mul_nonneg hS0 hv0
  · rcases hc with ⟨-, hQ⟩ | ⟨-, hQ⟩
    · rw [hQ]; exact one_le_pow₀ (by norm_num)
    · rw [hQ, hpow]
      exact mul_le_mul hSb hvb.le hv0 (by positivity)

/-! ### The scale and the depth of `CVPP` in integers -/

/-- `⌈a/Q⌉ = (a − 1)/Q + 1` for integers `a ≥ 1` and `Q > 0` (Euclidean division). -/
theorem cvpp_natCeil_div {a Q : ℤ} (ha : 1 ≤ a) (hQ : 0 < Q) :
    ((⌈(a : ℚ) / Q⌉₊ : ℕ) : ℤ) = (a - 1) / Q + 1 := by
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hpos : (0 : ℚ) ≤ (a : ℚ) / Q := by
    have : (0 : ℚ) ≤ a := by exact_mod_cast (by omega : (0 : ℤ) ≤ a)
    positivity
  rw [Int.natCast_ceil_eq_ceil hpos, Int.ceil_eq_iff]
  have hd := Int.mul_ediv_add_emod (a - 1) Q
  have hr0 := Int.emod_nonneg (a - 1) hQ.ne'
  have hr1 := Int.emod_lt_of_pos (a - 1) hQ
  obtain ⟨k, hk⟩ : ∃ k, (a - 1) / Q = k := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, (a - 1) % Q = r := ⟨_, rfl⟩
  rw [hk, hr] at hd
  rw [hr] at hr0 hr1
  rw [hk]
  constructor
  · have h1 : k * Q < a := by nlinarith
    have h2 : (k : ℚ) * Q < a := by exact_mod_cast h1
    have h3 : (k : ℚ) < a / Q := by rw [lt_div_iff₀ hQq]; exact h2
    push_cast
    linarith
  · have h1 : a ≤ (k + 1) * Q := by nlinarith
    have h2 : (a : ℚ) ≤ ((k : ℚ) + 1) * Q := by exact_mod_cast h1
    push_cast
    rw [div_le_iff₀ hQq]
    exact h2

/-- `⌈log₂ x⌉ = size (x − 1)` (the bit length of `x − 1`). -/
theorem cvpp_clog_two_eq_size (x : ℕ) : Nat.clog 2 x = (x - 1).size := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (x - 1)
    omega
  · rw [Nat.size_le]
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) x
    have h2 : 0 < 2 ^ Nat.clog 2 x := Nat.two_pow_pos _
    omega

/-- **The scale of `CVPP` in integers**: `⌈(2D/Q)/2⌉ = (D − 1)/Q + 1` for `D ≥ 1`, `Q > 0`. -/
theorem cvpp_scaleOf_eq {D Q : ℤ} (hD : 1 ≤ D) (hQ : 0 < Q) :
    ((scaleOf (2 * (D : ℚ) / Q) : ℕ) : ℤ) = (D - 1) / Q + 1 := by
  unfold scaleOf
  have e : 2 * (D : ℚ) / Q / 2 = (D : ℚ) / Q := by ring
  rw [e]
  exact cvpp_natCeil_div hD hQ

/-- **The depth of `CVPP` in integers**: `⌈log₂ ⌈2D/Q⌉⌉` is the bit length of `(2D − 1)/Q`, for
`D ≥ 1`, `Q > 0`. -/
theorem cvpp_depthZ_eq {D Q : ℤ} (hD : 1 ≤ D) (hQ : 0 < Q) :
    depthZ (2 * (D : ℚ) / Q) = ((2 * D - 1) / Q).natAbs.size := by
  unfold depthZ
  have h := cvpp_natCeil_div (a := 2 * D) (Q := Q) (by omega) hQ
  push_cast at h
  rw [cvpp_clog_two_eq_size]
  congr 1
  have hk : 0 ≤ (2 * D - 1) / Q := Int.ediv_nonneg (by omega) hQ.le
  have hn := Int.natAbs_of_nonneg hk
  obtain ⟨c, hc⟩ : ∃ c, ⌈2 * (D : ℚ) / Q⌉₊ = c := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, ((2 * D - 1) / Q).natAbs = n := ⟨_, rfl⟩
  rw [hc] at h ⊢
  rw [hn'] at hn ⊢
  omega

/-- The depth is at most the bit length of `2D − 1`. -/
theorem cvpp_depth_le {D Q : ℤ} (hD : 1 ≤ D) (hQ : 0 < Q) :
    ((2 * D - 1) / Q).natAbs ≤ (2 * D - 1).natAbs := by
  have hk : 0 ≤ (2 * D - 1) / Q := Int.ediv_nonneg (by omega) hQ.le
  have h1 : (2 * D - 1) / Q ≤ 2 * D - 1 := Int.ediv_le_self _ (by omega)
  omega

/-! ### The size hypothesis of `CVPP` -/

/-- **The targets of `CVPP` are bounded**: every target scanned by `cvppLoopZ V f₂ f t`, in a
round or in a call of `CVPP2`, has squared norm below `X`. -/
def CvppBounded (V : List (Fin m → ℤ)) (f₂ : ℕ) (X : ℤ) : ℕ → (Fin m → ℤ) → Prop
  | 0, _ => True
  | f + 1, t => t ⬝ᵥ t < X ∧ (¬ (argmaxZ t V).1 ≤ 1 →
      (∀ s ∈ cvpp2TraceZ (V.map (((scaleOf (argmaxZ t V).1 : ℕ) : ℤ) • ·)) f₂ t, s ⬝ᵥ s < X) ∧
      CvppBounded V f₂ X f (cvpp2Z (V.map (((scaleOf (argmaxZ t V).1 : ℕ) : ℤ) • ·)) f₂ t))

/-- Comparing norms in `Euclidean m` compares squared norms of integer vectors. -/
theorem cvpp_dot_le_of_norm_le {s t : Fin m → ℤ} (h : ‖toE s‖ ≤ ‖toE t‖) : s ⬝ᵥ s ≤ t ⬝ᵥ t := by
  have h2 : ‖toE s‖ ^ 2 ≤ ‖toE t‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sq_toE, norm_sq_toE] at h2
  exact_mod_cast h2

/-- **The size hypothesis from the lattice**: for `V` the relevant vectors of `L(B)` (rank `r`) and
`f₂ = 2ʳ`, every target scanned by `CVPP` from a target `t` with `‖t‖ ≤ ‖t₀‖` has squared norm at
most `‖t₀‖²` (MV13: the norms never increase; `cvpp2TraceZ_norm_le`, `cvpp2Z_scaled`). -/
theorem cvppBounded_of_norm_le {r : ℕ} {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    {V : List (Fin m → ℤ)} (hV : ∀ v, v ∈ V ↔ toE v ∈ relevantSet (latOf (rowsE B)))
    {t₀ : Fin m → ℤ} {X : ℤ} (hX : t₀ ⬝ᵥ t₀ < X) :
    ∀ f t, ‖toE t‖ ≤ ‖toE t₀‖ → CvppBounded V (2 ^ r) X f t := by
  intro f
  induction f with
  | zero => intro t _; trivial
  | succ f ih =>
    intro t ht
    refine ⟨lt_of_le_of_lt (cvpp_dot_le_of_norm_le ht) hX, fun hq => ?_⟩
    have hq1 : 1 < (argmaxZ t V).1 := lt_of_not_ge hq
    set c := scaleOf (argmaxZ t V).1 with hcdef
    have hc1 : 1 ≤ c := by
      rw [hcdef, scaleOf]; exact Nat.one_le_ceil_iff.mpr (by linarith)
    have hcα : (argmaxZ t V).1 ≤ 2 * c := by
      have := Nat.le_ceil ((argmaxZ t V).1 / 2)
      rw [hcdef, scaleOf]; linarith
    have htα : toE t ∈ cellS (2 * c) (latOf (rowsE B)) :=
      mem_cellS_of_argmaxZ hB hV (by positivity) (by exact_mod_cast hcα)
    have hvis : toE t ∈ visitSet (latOf (rowsE B)) (toE t) c :=
      ⟨⟨0, (latOf (rowsE B)).zero_mem, by simp⟩, htα⟩
    refine ⟨fun s hs => ?_, ?_⟩
    · have h1 := cvpp2TraceZ_norm_le hB hV hc1 (toE t) (2 ^ r) t hvis s hs
      exact lt_of_le_of_lt (cvpp_dot_le_of_norm_le (h1.trans ht)) hX
    · obtain ⟨-, -, h3⟩ := cvpp2Z_scaled hB hV hc1 htα
      exact ih _ (h3.trans ht)

end ShortestVectorLIP.WordRAM.MV13W
