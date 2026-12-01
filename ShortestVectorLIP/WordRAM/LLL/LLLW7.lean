import ShortestVectorLIP.WordRAM.LLL.LLLW6

/-!
# The integral reduction algorithm on the word RAM, VII: facts for the initialization

The facts behind the initialization `ShortestVectorLIP.LLL.iInit` of the integral version of the
basis reduction algorithm of [LLL82, §1] (the numbers `d_l` and `λ_ij` of the input basis, by the
recurrence `initU` of the remark after (1.29)) and the bound `maxNormSq` of the input on the word
RAM; the programs are in `LLLW8`. It proves no numbered lemma of the paper.

## Level F

* `LLL.dot_eq_sum_tabAt`, `LLL.initU_eq_lllRec`, `LLL.initRow_succ_get`, `LLL.initTables_succ`:
  the inner products, the recurrence `initU` as `lllRec`, and the tables one step at a time.
* `LLL.initTables_d_eq`, `LLL.initRow_lam_eq`: every number already computed by the
  initialization is the final one of `iInit` (both are `gsDet`/`μ` expressions, `initTables_correct`,
  `sim_iInit`), so it obeys the bounds of `iInit` (`lllBnd_run` at `0`).
* `LLL.initU_natAbs_lt`: every intermediate value of `initU` is below `2 ^ (n L)`, from
  `initU_sq_le`, with `L = ⌊log₂ (maxNormSq z)⌋ + 1`.
* `LLL.maxNormPre`, `LLL.maxNormPre_eq`: `maxNormSq` as a running maximum.

## Memory

* `TabsAt.write_lam`, `TabsAt.write_d`, `TabsAt.frame_of`: writing one pointer of `λ` or `d`.

The programs `LLLInitW.program` and `LLLMaxNormW.program` that use these facts are in `LLLW8`.
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

variable {n m : ℕ}

/-! ### Inner products and the recurrence -/

/-- An inner product as a sum over natural-number indices. -/
theorem dot_eq_sum_tabAt (z : Fin n → Fin m → ℤ) (i j : Fin n) :
    z i ⬝ᵥ z j = ∑ c ∈ Finset.range m, tabAt z i.val c * tabAt z j.val c := by
  rw [dotProduct, ← Fin.sum_univ_eq_sum_range (fun c => tabAt z i.val c * tabAt z j.val c) m]
  simp only [tabAt_fin]

/-- `initU` is the recurrence `lllRec` of the word RAM. -/
theorem initU_eq_lllRec (z : Fin n → Fin m → ℤ) (d : ℕ → ℤ) (lam : Fin n → Fin n → ℤ)
    (i j : Fin n) : ∀ l ≤ n,
      initU z d lam i j l = WordRAM.lllRec d (tabAt lam i.val) (tabAt lam j.val) (z i ⬝ᵥ z j) l
  | 0, _ => rfl
  | l + 1, hl => by
    rw [initU, dite_eq_left (show l < n by omega), WordRAM.lllRec,
      initU_eq_lllRec z d lam i j l (by omega), tabAt_of_lt _ i.2 (show l < n by omega),
      tabAt_of_lt _ j.2 (show l < n by omega)]

/-- One column of `initRow`. -/
theorem initRow_succ_get (z : Fin n → Fin m → ℤ) (d : ℕ → ℤ) (lam : Fin n → Fin n → ℤ)
    (i : Fin n) {t : ℕ} (ht : t < n) :
    (initRow z d lam i (t + 1)).get = Function.update (initRow z d lam i t).get i
      (Function.update ((initRow z d lam i t).get i) ⟨t, ht⟩
        (initU z d (initRow z d lam i t).get i ⟨t, ht⟩ t)) := by
  rw [initRow, dite_eq_left ht, LamTab.memo_eq]

/-- One row of `initTables`. -/
theorem initTables_succ (z : Fin n → Fin m → ℤ) {i : ℕ} (hi : i < n) :
    initTables z (i + 1) = (Function.update (initTables z i).1 (i + 1)
      (initU z (initTables z i).1 (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hi⟩ i).get
        ⟨i, hi⟩ ⟨i, hi⟩ i),
      (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hi⟩ i).get) := by
  rw [initTables, dite_eq_left hi]

/-- Writing one entry of a table, in natural-number indices. -/
theorem tabAt_update_entry (L : Fin n → Fin n → ℤ) (i : Fin n) {t : ℕ} (ht : t < n) (u : ℤ)
    {r j : ℕ} (hr : r < n) (hj : j < n) :
    tabAt (Function.update L i (Function.update (L i) ⟨t, ht⟩ u)) r j =
      if r = i.val ∧ j = t then u else tabAt L r j := by
  rw [tabAt_of_lt _ hr hj, tabAt_of_lt _ hr hj]
  by_cases hri : r = i.val
  · have e : (⟨r, hr⟩ : Fin n) = i := Fin.ext hri
    rw [e, Function.update_self]
    by_cases hjt : j = t
    · have e' : (⟨j, hj⟩ : Fin n) = ⟨t, ht⟩ := Fin.ext hjt
      rw [e', Function.update_self, ite_eq_left ⟨hri, hjt⟩]
    · have e' : (⟨j, hj⟩ : Fin n) ≠ ⟨t, ht⟩ := fun h => hjt (congrArg Fin.val h)
      rw [Function.update_of_ne e', ite_eq_right (fun h => hjt h.2)]
  · have e : (⟨r, hr⟩ : Fin n) ≠ i := fun h => hri (congrArg Fin.val h)
    rw [Function.update_of_ne e, ite_eq_right (fun h => hri h.1)]

/-! ### The numbers of the initialization are those of `iInit` -/

/-- The `d_l` already computed are those of `iInit`. -/
theorem initTables_d_eq (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) {i : ℕ}
    (hi : i ≤ n) {l : ℕ} (hl : l ≤ i) : (initTables z i).1 l = (iInit z).d l := by
  have hzQ := linearIndependent_toK_rat hz
  have hpos := gsNormSq_pos hzQ
  have h1 := (initTables_correct (K := ℚ) z hpos i hi).1 l hl
  have h2 := (sim_iInit (K := ℚ) z hzQ).2.d_eq l (by omega)
  exact_mod_cast h1.trans h2.symm

/-- The `λ_rj` already computed in `initRow` are those of `iInit`. -/
theorem initRow_lam_eq (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) {i : ℕ} (hi : i < n)
    {t : ℕ} (ht : t ≤ i) :
    (∀ r j : Fin n, j < r → r.val < i →
      (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hi⟩ t).get r j = (iInit z).lam r j) ∧
    (∀ j : Fin n, j.val < t →
      (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hi⟩ t).get ⟨i, hi⟩ j =
        (iInit z).lam ⟨i, hi⟩ j) := by
  have hzQ := linearIndependent_toK_rat hz
  have hpos := gsNormSq_pos hzQ
  have hT := initTables_correct (K := ℚ) z hpos i hi.le
  have hR := initRow_correct (K := ℚ) z hpos (initTables z i).1 (initTables z i).2 ⟨i, hi⟩
    (fun l hl => hT.1 l hl) (fun r j hjr hri => hT.2 r j hjr hri) t ht
  have hS := (sim_iInit (K := ℚ) z hzQ).2
  refine ⟨fun r j hjr hri => ?_, fun j hj => ?_⟩
  · have h1 := hR.1 r j hjr hri
    have h2 := hS.lam_eq r j hjr
    exact_mod_cast h1.trans h2.symm
  · have h1 := hR.2 j hj
    have h2 := hS.lam_eq ⟨i, hi⟩ j (by rw [Fin.lt_def]; simp only; omega)
    exact_mod_cast h1.trans h2.symm

/-- The rows below `i` of the tables after `i` rows are those of `iInit`. -/
theorem initTables_lam_eq (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) {i : ℕ}
    (hi : i ≤ n) (r j : Fin n) (hjr : j < r) (hri : r.val < i) :
    (initTables z i).2 r j = (iInit z).lam r j := by
  have hzQ := linearIndependent_toK_rat hz
  have hpos := gsNormSq_pos hzQ
  have h1 := (initTables_correct (K := ℚ) z hpos i hi).2 r j hjr hri
  have h2 := (sim_iInit (K := ℚ) z hzQ).2.lam_eq r j hjr
  exact_mod_cast h1.trans h2.symm

/-! ### Bounds of the initialization -/

/-- `maxNormSq z < 2 ^ (⌊log₂ (maxNormSq z)⌋ + 1)`. -/
theorem maxNormSq_lt (z : Fin n → Fin m → ℤ) :
    maxNormSq z < 2 ^ (Nat.log 2 (maxNormSq z) + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- Every entry of the input is at most `maxNormSq z` in absolute value. -/
theorem natAbs_tabAt_le (z : Fin n → Fin m → ℤ) (i c : ℕ) :
    (tabAt z i c).natAbs ≤ maxNormSq z := by
  by_cases h : i < n ∧ c < m
  · rw [tabAt_of_lt _ h.1 h.2]
    have h1 : (z ⟨i, h.1⟩ ⟨c, h.2⟩) ^ 2 ≤ z ⟨i, h.1⟩ ⬝ᵥ z ⟨i, h.1⟩ := by
      have e : z ⟨i, h.1⟩ ⬝ᵥ z ⟨i, h.1⟩ = ∑ c', z ⟨i, h.1⟩ c' ^ 2 := by simp [dotProduct, sq]
      rw [e]
      exact Finset.single_le_sum (f := fun c' => z ⟨i, h.1⟩ c' ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)
    have h2 := dot_le_maxNormSq z ⟨i, h.1⟩
    have h3 : ((z ⟨i, h.1⟩ ⟨c, h.2⟩).natAbs : ℤ) ≤ (z ⟨i, h.1⟩ ⟨c, h.2⟩) ^ 2 := by
      rw [Int.natCast_natAbs, ← sq_abs]
      nlinarith [abs_nonneg (z ⟨i, h.1⟩ ⟨c, h.2⟩)]
    omega
  · rw [tabAt_of_not _ h]
    simp

/-- The partial inner products of two rows are at most `maxNormSq z` in absolute value
(`2 |a b| ≤ a² + b²`). -/
theorem natAbs_partial_dot_le (z : Fin n → Fin m → ℤ) (i j : Fin n) {t : ℕ} (ht : t ≤ m) :
    (∑ c ∈ Finset.range t, tabAt z i.val c * tabAt z j.val c).natAbs ≤ maxNormSq z := by
  have hsq : ∀ (k : Fin n), ∑ c ∈ Finset.range t, tabAt z k.val c ^ 2 ≤ z k ⬝ᵥ z k := by
    intro k
    rw [show z k ⬝ᵥ z k = ∑ c ∈ Finset.range m, tabAt z k.val c ^ 2 by
      rw [dot_eq_sum_tabAt]; simp only [sq]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht)
      (fun _ _ _ => sq_nonneg _)
  have h1 : 2 * |∑ c ∈ Finset.range t, tabAt z i.val c * tabAt z j.val c| ≤
      ∑ c ∈ Finset.range t, (tabAt z i.val c ^ 2 + tabAt z j.val c ^ 2) := by
    calc 2 * |∑ c ∈ Finset.range t, tabAt z i.val c * tabAt z j.val c|
        ≤ 2 * ∑ c ∈ Finset.range t, |tabAt z i.val c * tabAt z j.val c| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c ∈ Finset.range t, 2 * |tabAt z i.val c * tabAt z j.val c| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ c ∈ Finset.range t, (tabAt z i.val c ^ 2 + tabAt z j.val c ^ 2) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|tabAt z i.val c| - |tabAt z j.val c|), sq_abs (tabAt z i.val c),
            sq_abs (tabAt z j.val c)]
  rw [Finset.sum_add_distrib] at h1
  have h2 := hsq i
  have h3 := hsq j
  have h4 := dot_le_maxNormSq z i
  have h5 := dot_le_maxNormSq z j
  have h6 : ((∑ c ∈ Finset.range t, tabAt z i.val c * tabAt z j.val c).natAbs : ℤ) =
      |∑ c ∈ Finset.range t, tabAt z i.val c * tabAt z j.val c| := Int.natCast_natAbs _
  omega

/-- **The recurrence of the initialization**: every intermediate value of `initU`, computed with the
tables of the initialization, is below `2 ^ (n L)` ([LLL82, (1.26)] via `initU_sq_le`). -/
theorem initU_natAbs_lt (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) {i t : ℕ}
    (hi : i < n) (ht : t ≤ i) {l : ℕ} (hl : l ≤ t) :
    (initU z (initTables z i).1 (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hi⟩ t).get
      ⟨i, hi⟩ ⟨t, by omega⟩ l).natAbs < 2 ^ (n * (Nat.log 2 (maxNormSq z) + 1)) := by
  have hzQ := linearIndependent_toK_rat hz
  have hpos := gsNormSq_pos hzQ
  have hT := initTables_correct (K := ℚ) z hpos i hi.le
  have hR := initRow_correct (K := ℚ) z hpos (initTables z i).1 (initTables z i).2 ⟨i, hi⟩
    (fun l hl => hT.1 l hl) (fun r j hjr hri => hT.2 r j hjr hri) t ht
  have hsq := initU_sq_le z hzQ (one_le_maxNormSq z) (dot_le_maxNormSq z) (initTables z i).1
    (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hi⟩ t).get ⟨i, hi⟩ ⟨t, by omega⟩
    (fun l' hl' => hT.1 l' (by have : l' ≤ t := hl'; omega)) (fun t' ht' => hR.2 t' ht')
    (fun t' ht' => by
      by_cases hti : t = i
      · subst hti; exact hR.2 t' ht'
      · exact hR.1 ⟨t, by omega⟩ t' ht' (show t < i by omega)) l hl
  set B := maxNormSq z
  set u := initU z (initTables z i).1 (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hi⟩ t).get
      ⟨i, hi⟩ ⟨t, by omega⟩ l
  have hB1 : 1 ≤ B := one_le_maxNormSq z
  have hu : u.natAbs ≤ B ^ (l + 1) := by
    have h1 : (u.natAbs : ℤ) ^ 2 ≤ ((B ^ (l + 1) : ℕ) : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
      push_cast
      rw [← pow_mul, Nat.mul_comm]
      exact hsq
    have h2 : (u.natAbs : ℤ) ≤ ((B ^ (l + 1) : ℕ) : ℤ) :=
      abs_le_of_sq_le_sq' h1 (by positivity) |>.2
    exact_mod_cast h2
  have h3 : B ^ (l + 1) ≤ B ^ n := Nat.pow_le_pow_right hB1 (by omega)
  have h4 : B ^ n < (2 ^ (Nat.log 2 B + 1)) ^ n :=
    Nat.pow_lt_pow_left (maxNormSq_lt z) (by omega)
  rw [← pow_mul, Nat.mul_comm] at h4
  omega

/-! ### The bound as a running maximum -/

/-- `max(1, |z_0|², …, |z_{t−1}|²)`. -/
def maxNormPre (z : Fin n → Fin m → ℤ) : ℕ → ℤ
  | 0 => 1
  | t + 1 => if h : t < n then max (maxNormPre z t) (z ⟨t, h⟩ ⬝ᵥ z ⟨t, h⟩) else maxNormPre z t

/-- The running maximum after all rows is `maxNormSq z`. -/
theorem maxNormPre_eq (z : Fin n → Fin m → ℤ) : maxNormPre z n = (maxNormSq z : ℤ) := by
  have key : ∀ t ≤ n, maxNormPre z t = ((max 1 ((Finset.univ.filter fun i : Fin n => i.val < t).sup
      fun i => (z i ⬝ᵥ z i).toNat) : ℕ) : ℤ) := by
    intro t
    induction t with
    | zero => intro _; simp [maxNormPre]
    | succ t ih =>
      intro ht
      have htn : t < n := by omega
      rw [maxNormPre, dite_eq_left htn, ih (by omega)]
      have hset : (Finset.univ.filter fun i : Fin n => i.val < t + 1) =
          insert ⟨t, htn⟩ (Finset.univ.filter fun i : Fin n => i.val < t) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sup_insert]
      have hdot : 0 ≤ z ⟨t, htn⟩ ⬝ᵥ z ⟨t, htn⟩ := by
        rw [dotProduct]
        exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
      have he : ((z ⟨t, htn⟩ ⬝ᵥ z ⟨t, htn⟩).toNat : ℤ) = z ⟨t, htn⟩ ⬝ᵥ z ⟨t, htn⟩ :=
        Int.toNat_of_nonneg hdot
      push_cast
      rw [he]
      omega
  rw [key n le_rfl]
  unfold maxNormSq
  congr 3
  ext i
  simp

end ShortestVectorLIP.LLL

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.LLL

/-! ### Writing one cell of the tables -/

namespace TabsAt

variable {w : ℕ} {mem : ℕ → ℕ} {Pb Pl Pd n m : ℕ} {bv lv : ℕ → ℕ → ℤ} {dv : ℕ → ℤ}
  {lo hi F : ℕ}

/-- **Writing a cell of `λ`.** -/
theorem write_lam (h : TabsAt w mem Pb Pl Pd n m bv lv dv lo hi F)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F) {i j : ℕ} (hin : i < n) (hj : j < n)
    {P : ℕ} {v : ℤ} (hP : IntOut w mem P v lo hi F) :
    TabsAt w (Function.update mem (Pl + 2 + i * n + j) P) Pb Pl Pd n m bv
      (fun r c => if r = i ∧ c = j then v else lv r c) dv lo hi F := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hcell := lll_row_lt hin hj
  have hfr : ∀ a < F, (a < lo ∨ hi ≤ a) →
      Function.update mem (Pl + 2 + i * n + j) P a = mem a := fun a _ h => by
    rw [Function.update_of_ne (by omega)]
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb, hl, hd⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr c hc => ?_, fun r hr c hc => ?_, fun l hl' => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h1
  · rw [Function.update_of_ne (by omega)]; exact h2
  · rw [Function.update_of_ne (by omega)]; exact h3
  · rw [Function.update_of_ne (by omega)]; exact h4
  · rw [Function.update_of_ne (by omega)]; exact h5
  · have := lll_row_lt hr hc
    rw [Function.update_of_ne (by omega)]
    exact (hb r hr c hc).frame hfr (by omega)
  · by_cases hrc : r = i ∧ c = j
    · obtain ⟨rfl, rfl⟩ := hrc
      rw [ite_eq_left ⟨rfl, rfl⟩, Function.update_self]
      exact hP.frame hfr (by omega)
    · rw [ite_eq_right hrc]
      have hne : Pl + 2 + r * n + c ≠ Pl + 2 + i * n + j := by
        by_cases hri : r = i
        · subst hri; omega
        · have := lll_cell_ne hri hc hj; omega
      rw [Function.update_of_ne hne]
      exact (hl r hr c hc).frame hfr (by omega)
  · rw [Function.update_of_ne (by omega)]
    exact (hd l hl').frame hfr (by omega)

/-- **Writing a cell of `d`.** -/
theorem write_d (h : TabsAt w mem Pb Pl Pd n m bv lv dv lo hi F)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F) {l : ℕ} (hl : l ≤ n) {P : ℕ} {v : ℤ}
    (hP : IntOut w mem P v lo hi F) :
    TabsAt w (Function.update mem (Pd + 1 + l) P) Pb Pl Pd n m bv lv (Function.update dv l v)
      lo hi F := by
  obtain ⟨hlo, hPl, hPd, hhi⟩ := hlay
  have hfr : ∀ a < F, (a < lo ∨ hi ≤ a) → Function.update mem (Pd + 1 + l) P a = mem a :=
    fun a _ h => by rw [Function.update_of_ne (by omega)]
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb, hlam, hd⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr c hc => ?_, fun r hr c hc => ?_, fun l' hl' => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h1
  · rw [Function.update_of_ne (by omega)]; exact h2
  · rw [Function.update_of_ne (by omega)]; exact h3
  · rw [Function.update_of_ne (by omega)]; exact h4
  · rw [Function.update_of_ne (by omega)]; exact h5
  · have := lll_row_lt hr hc
    rw [Function.update_of_ne (by omega)]
    exact (hb r hr c hc).frame hfr (by omega)
  · have := lll_row_lt hr hc
    rw [Function.update_of_ne (by omega)]
    exact (hlam r hr c hc).frame hfr (by omega)
  · by_cases hll : l' = l
    · subst hll
      rw [Function.update_self, Function.update_self]
      exact hP.frame hfr (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hll]
      exact (hd l' hl').frame hfr (by omega)

/-- **Frame inside the table region.** Memory unchanged below `F` outside the table region keeps
the integers; the pointer cells must be unchanged too. -/
theorem frame_of {mem' : ℕ → ℕ} (h : TabsAt w mem Pb Pl Pd n m bv lv dv lo hi F)
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (hm : ∀ a < F, mem' a = mem a) : TabsAt w mem' Pb Pl Pd n m bv lv dv lo hi F :=
  h.of_mem hlay hhiF hm

end TabsAt

end ShortestVectorLIP.WordRAM
