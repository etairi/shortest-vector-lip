import SingleExponentialLIP.Final
import SingleExponentialLIP.WordRAM.LinAlg.GramRealize

/-!
# The guard of Lemma 16 on the word RAM, part 1: transposition and positive definiteness

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*) is used in the final theorem in guarded form
(`Algorithm.guardedBS`, `Final.lean`): the balanced split runs only if `bsGuard Q S` holds, that
is `2 ≤ k`, `posDefTest Q` (`Q` symmetric with positive pivots of the symmetric elimination
`ldl Q`) and every generator is a `Q`-isometry. Its word-RAM code must decide the guard exactly on
*every* input. This file provides two of the tests; `WordRAM/Linear/Lemma16WGuard2.lean` assembles
the guard. No numbered statement of the paper is proved here.

## Level F

The heights of `Cost/LDLHeights.lean` are proved for positive definite `Q`. On arbitrary input the
elimination is only run while its pivots are positive, and the same bounds hold there:

* `guard_ht_le_ratBits`: `ht q ≤ ratBits q` (heights from bit lengths).
* `guard_prod_mul_det` (Sylvester's identity, `prod_mul_det_schurIter`, for a symmetric `Q`
  whose first `k` pivots are nonzero), `guard_prod_eq_det` (the product of the first `k` pivots is
  the leading `k × k` minor), `guard_schurIter_eq_intDiv` (the entries of the `k`-th Schur
  complement are ratios of integer minors of the cleared matrix `famRows Q`).
* **`guard_ht_schurIter_le`**: for symmetric `Q` with entries of height at most `H` and the first `k`
  pivots nonzero, every entry of `schurIter k (natMat Q)` has height at most
  `ldlHtBound r H = r² + r (r² + 1) H + 2`; `guard_ht_pivotRow_le`: the first-row quotients, at most
  twice that.
* `guard_ldl_pos_iff`: `(∀ i, 0 < (ldl Q).2 i) ↔ ∀ l < r, 0 < schurIter l (natMat Q) 0 0`.

## Programs

* `TransW` (12 registers): the transpose `Qᵀ` of a square rational matrix (`MatAt`) at the
  frontier, its entries shared with `Q` (pointer copies); `time k = 14 k² + 16`,
  `alloc k = k² + 2`.
* `PosDefW` (111 registers; `PivotRowW` and `SchurW` of `WordRAM/LinAlg/GramRealize.lean` in the
  bank `0, …, 95`): **the early-exit symmetric elimination**. For a symmetric `Q`, stage `l` reads
  the sign of the pivot `S_l 0 0` of the current Schur complement `S_l = schurIter l (natMat Q)`
  (the sign cell and the digit count of its numerator), clears the flag at the first non-positive
  pivot, and otherwise computes the pivot row (`PivotRowW`) and `S_{l + 1}` (`SchurW`). The flag is
  `1` exactly when `∀ i, 0 < (ldl Q).2 i` (`PosDefW.exec`). With `b = pdBits r H = 4 ldlHtBound r H`,
  `stageTime r b = PivotRowW.time r b b + SchurW.time r b b + 40`,
  `time r H = r (stageTime r b + 2) + 12`, `alloc r H = r stageAlloc r b`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Matrix

/-! ### Level F: heights of the elimination while its pivots are nonzero -/

section GuardHeights

variable {r : ℕ}

/-- **Heights from bit lengths**: `ht q ≤ ratBits q`. -/
theorem guard_ht_le_ratBits (q : ℚ) : ht q ≤ ratBits q := by
  rw [ht_le_iff]
  unfold ratBits
  have ha : q.num.natAbs < 2 ^ (Nat.log 2 q.num.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hb : q.den < 2 ^ (Nat.log 2 q.den + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA : 2 ≤ 2 ^ (Nat.log 2 q.num.natAbs + 1) :=
    le_self_pow₀ (by norm_num) (by omega) |>.trans' (by norm_num)
  have hB : 2 ≤ 2 ^ (Nat.log 2 q.den + 1) :=
    le_self_pow₀ (by norm_num) (by omega) |>.trans' (by norm_num)
  rw [pow_add]
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

/-- `natMat Q` is symmetric for symmetric `Q`. -/
theorem guard_natMat_symm {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q i j = Q j i) (i j : ℕ) :
    natMat Q i j = natMat Q j i := by
  by_cases h : i < r ∧ j < r
  · rw [natMat_of_lt Q h.1 h.2, natMat_of_lt Q h.2 h.1]
    exact hs _ _
  · rw [natMat_eq_zero Q (by omega), natMat_eq_zero Q (by omega)]

/-- **Sylvester's identity on `Fin r`** for a symmetric `Q` whose first `k` pivots are nonzero:
`(Π_{l<k} S_l 0 0) · det S_k[f, g] = det Q[(0..k-1, k + f), (0..k-1, k + g)]`. -/
theorem guard_prod_mul_det {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q i j = Q j i) {k : ℕ}
    (hk : k ≤ r) (h0 : ∀ l < k, schurIter l (natMat Q) 0 0 ≠ 0) {t : ℕ}
    (f g : Fin t → Fin (r - k)) :
    (∏ l ∈ Finset.range k, schurIter l (natMat Q) 0 0) *
        (Matrix.of fun a b => schurIter k (natMat Q) (f a) (g b)).det =
      (Q.submatrix (schurIdxFin hk f) (schurIdxFin hk g)).det := by
  have h := prod_mul_det_schurIter (guard_natMat_symm hs) h0 (fun a => (f a : ℕ))
    (fun a => (g a : ℕ))
  rw [h]
  congr 1
  ext a b
  simp only [of_apply, submatrix_apply]
  rw [← schurIdxFin_val hk f a, ← schurIdxFin_val hk g b, natMat_fin]

/-- **The leading minor**: the product of the first `k` pivots is the leading `k × k` minor of a
symmetric `Q` (indexed by `schurIdxFin hk` of the empty family). -/
theorem guard_prod_eq_det {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q i j = Q j i) {k : ℕ}
    (hk : k ≤ r) (h0 : ∀ l < k, schurIter l (natMat Q) 0 0 ≠ 0) :
    ∏ l ∈ Finset.range k, schurIter l (natMat Q) 0 0 =
      (Q.submatrix (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
        (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))).det := by
  have h := guard_prod_mul_det hs hk h0 (Fin.elim0 : Fin 0 → Fin (r - k)) Fin.elim0
  rwa [Matrix.det_isEmpty, mul_one] at h

/-- The product of nonzero pivots is nonzero. -/
theorem guard_prod_ne_zero {Q : Matrix (Fin r) (Fin r) ℚ} {k : ℕ}
    (h0 : ∀ l < k, schurIter l (natMat Q) 0 0 ≠ 0) :
    ∏ l ∈ Finset.range k, schurIter l (natMat Q) 0 0 ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l hl => h0 l (Finset.mem_range.1 hl)

/-- **The entries of a Schur complement are ratios of integer minors** of the cleared matrix
`famRows Q`, for a symmetric `Q` whose first `k` pivots are nonzero. -/
theorem guard_schurIter_eq_intDiv {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q i j = Q j i)
    {k : ℕ} (hk : k ≤ r) (h0 : ∀ l < k, schurIter l (natMat Q) 0 0 ≠ 0) (i j : Fin (r - k)) :
    schurIter k (natMat Q) i j =
      ((((famRows Q).submatrix (schurIdxFin hk ![i]) (schurIdxFin hk ![j])).det : ℤ) : ℚ) /
        (((famDen Q : ℤ) * ((famRows Q).submatrix (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
          (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))).det : ℤ) : ℚ) := by
  have h1 := guard_prod_mul_det hs hk h0 ![i] ![j]
  rw [det_fin_one] at h1
  simp only [of_apply, cons_val_zero] at h1
  have hP := guard_prod_eq_det hs hk h0
  have hne := guard_prod_ne_zero h0
  have hS : schurIter k (natMat Q) i j =
      (Q.submatrix (schurIdxFin hk ![i]) (schurIdxFin hk ![j])).det /
        ∏ l ∈ Finset.range k, schurIter l (natMat Q) 0 0 := by
    rw [eq_div_iff hne, ← h1]
    ring
  have hne' : (Q.submatrix (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
      (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))).det ≠ 0 := hP ▸ hne
  rw [hS, hP]
  have hd : (famDen Q : ℚ) ≠ 0 := by exact_mod_cast (famDen_pos Q).ne'
  rw [Int.cast_mul, Int.cast_natCast, ← famDen_pow_mul_det_submatrix,
    ← famDen_pow_mul_det_submatrix]
  field_simp
  ring

/-- **Heights of the Schur complements while the pivots are nonzero**: for a symmetric `Q` with
entries of height at most `H` whose first `k` pivots are nonzero, every entry of
`schurIter k (natMat Q)` has height at most `ldlHtBound r H` (the bound of `ht_schurIter_le`,
which assumes `Q` positive definite). -/
theorem guard_ht_schurIter_le {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q i j = Q j i) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) {k : ℕ} (h0 : ∀ l < k, schurIter l (natMat Q) 0 0 ≠ 0)
    (i j : ℕ) : ht (schurIter k (natMat Q) i j) ≤ ldlHtBound r H := by
  by_cases hij : i < r - k ∧ j < r - k
  · have hk : k ≤ r := by omega
    have e := guard_schurIter_eq_intDiv hs hk h0 ⟨i, hij.1⟩ ⟨j, hij.2⟩
    simp only at e
    rw [e]
    have hle : (1 + k) * (1 + k) + (1 + k) * ((r * r + 1) * H) ≤
        r * r + r * ((r * r + 1) * H) := by
      have h₁ : (1 + k) * (1 + k) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
      have h₂ : (1 + k) * ((r * r + 1) * H) ≤ r * ((r * r + 1) * H) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hd : (famDen Q : ℤ) ≠ 0 := by exact_mod_cast (famDen_pos Q).ne'
    have hdet0 : ((famRows Q).submatrix (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
        (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))).det ≠ 0 := by
      intro hz
      have h := famDen_pow_mul_det_submatrix Q (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
        (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
      rw [hz, Int.cast_zero, ← guard_prod_eq_det hs hk h0] at h
      have hD : (famDen Q : ℚ) ^ (0 + k) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (famDen_pos Q).ne')
      exact guard_prod_ne_zero h0 ((mul_eq_zero.1 h).resolve_left hD)
    refine (ht_intCast_div_intCast_le (mul_ne_zero hd hdet0) ?_ ?_).trans
      (Nat.add_le_add_right hle 2)
    · exact natAbs_det_submatrix_famRows_le hH _ _
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hD := famDen_le_two_pow (P := Q) hH
      have hM := natAbs_det_submatrix_famRows_le hH
        (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
        (schurIdxFin hk (Fin.elim0 : Fin 0 → Fin (r - k)))
      refine (Nat.mul_le_mul hD hM).trans ?_
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      rw [Nat.zero_add]
      have h₁ : r * r * H ≤ (r * r + 1) * H := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have h₂ : k * k ≤ (1 + k) * (1 + k) := Nat.mul_le_mul (by omega) (by omega)
      have h₃ : (1 + k) * ((r * r + 1) * H) = k * ((r * r + 1) * H) + (r * r + 1) * H := by
        ring
      omega
  · rw [schurIter_eq_zero Q k (by omega), ht_zero]
    exact two_le_ldlHtBound r H

/-- **Heights of the first-row quotients** `S_k 0 (j + 1) / S_k 0 0` while the pivots are nonzero:
at most `2 ldlHtBound r H`. -/
theorem guard_ht_pivotRow_le {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q i j = Q j i) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) {k : ℕ} (h0 : ∀ l < k, schurIter l (natMat Q) 0 0 ≠ 0)
    (j : ℕ) :
    ht (schurIter k (natMat Q) 0 (j + 1) / schurIter k (natMat Q) 0 0) ≤ 2 * ldlHtBound r H := by
  have h₁ := guard_ht_schurIter_le hs hH h0 0 (j + 1)
  have h₂ := guard_ht_schurIter_le hs hH h0 0 0
  have := ht_div_le (schurIter k (natMat Q) 0 (j + 1)) (schurIter k (natMat Q) 0 0)
  omega

/-- **The pivots of `ldl`** are those of the `ℕ`-indexed elimination. -/
theorem guard_ldl_pos_iff (Q : Matrix (Fin r) (Fin r) ℚ) :
    (∀ i : Fin r, 0 < (ldl Q).2 i) ↔ ∀ l < r, 0 < schurIter l (natMat Q) 0 0 := by
  constructor
  · intro h l hl
    have := h ⟨l, hl⟩
    rwa [ldl_snd_eq_schurIter] at this
  · intro h i
    rw [ldl_snd_eq_schurIter]
    exact h i i.2

end GuardHeights

/-! ### `TransW`: the transpose of a square rational matrix -/

namespace TransW

/-- Input: the address of the matrix `Q` (`MatAt`; preserved). -/
abbrev pq : Fin 12 := 0
/-- The frontier. -/
abbrev frontier : Fin 12 := 1
/-- Output: the address of `Qᵀ` (the initial frontier). -/
abbrev res : Fin 12 := 2
/-- The size `k`. -/
abbrev kk : Fin 12 := 3
/-- The number `k²` of entries. -/
abbrev nn : Fin 12 := 4
/-- The entry index. -/
abbrev e : Fin 12 := 5
/-- The row `e / k`. -/
abbrev ri : Fin 12 := 6
/-- The column `e % k`. -/
abbrev rj : Fin 12 := 7
/-- Scratch. -/
abbrev t : Fin 12 := 8
/-- Scratch. -/
abbrev s : Fin 12 := 9
/-- Constant one. -/
abbrev one : Fin 12 := 10
/-- Constant two. -/
abbrev two : Fin 12 := 11

/-- Entry `e = i k + j` of `Qᵀ`: the pointer of the entry `(j, i)` of `Q`. -/
def body : Code .standard 12 := ram[
  ri ← e / kk; rj ← e % kk; t ← rj * kk; t ← t + ri; t ← t + pq; t ← t + two; t ← *t;
  s ← res + two; s ← s + e; *s ← t; e ← e + one ]

/-- **The transpose** `Qᵀ` at the frontier: the header `k, k`, then the `k²` pointer cells, each
pointing to the rational of the transposed entry of `Q` (shared). -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; kk ← *pq; nn ← kk * kk; res ← frontier; *res ← kk; t ← res + one;
  *t ← kk; e ← #0;
  while e < nn do [ ⟪body⟫ ];
  frontier ← res + two; frontier ← frontier + nn ]

/-- The instruction bound for a `k × k` matrix. -/
def time (k : ℕ) : ℕ := 14 * (k * k) + 16

/-- The cells allocated: the header and the `k²` pointer cells. -/
def alloc (k : ℕ) : ℕ := k * k + 2

/-- The invariant after `e₀` entries. -/
def Inv (x : Data 12) (pQ k f : ℕ) (e₀ : ℕ) (y : Data 12) : Prop :=
  y.regs pq = pQ ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs kk = k ∧
    y.regs nn = k * k ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = k ∧ y.mem (f + 1) = k ∧
    ∀ e' < e₀, y.mem (f + 2 + e') = x.mem (pQ + 2 + (e' % k * k + e' / k))

/-- The transposed index of an entry index stays in range. -/
theorem idx_lt {k e₀ : ℕ} (h : e₀ < k * k) : e₀ % k * k + e₀ / k < k * k := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h
  have h₁ : e₀ / k < k := Nat.div_lt_of_lt_mul h
  have h₂ : e₀ % k < k := Nat.mod_lt _ hk
  have h₃ : e₀ % k * k + e₀ / k < (e₀ % k + 1) * k := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le h₃ (Nat.mul_le_mul_right _ h₂)

/-- **One entry.** -/
theorem body_step {w : ℕ} {x : Data 12} {pQ k f : ℕ} (hpQ : pQ + 2 + k * k ≤ f)
    (hfit : Fits w (f + alloc k)) (y : Data 12) (hy : Inv x pQ k f (y.regs e) y)
    (hlt : y.regs e < k * k) :
    ∃ z, ExecWithin w body y z 11 ∧ Inv x pQ k f (y.regs e + 1) z ∧ z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hpq, hres, hone, htwo, hkk, hnn, hmem, hm0, hm1, hcells⟩ := hy
  have hal : alloc k = k * k + 2 := rfl
  have hix := idx_lt hlt
  have hdl : e₀ / k ≤ e₀ := Nat.div_le_self _ _
  have hml : e₀ % k ≤ e₀ := Nat.mod_le _ _
  have hmk : e₀ % k * k ≤ e₀ % k * k + e₀ / k := Nat.le_add_right _ _
  have hf1 : Fits w (e₀ / k) := hfit.of_le (by omega)
  have hf2 : Fits w (e₀ % k) := hfit.of_le (by omega)
  have hf3 : Fits w (e₀ % k * k) := hfit.of_le (by omega)
  have hf4 : Fits w (e₀ % k * k + e₀ / k) := hfit.of_le (by omega)
  have hf5 : Fits w (e₀ % k * k + e₀ / k + pQ) := hfit.of_le (by omega)
  have hf6 : Fits w (e₀ % k * k + e₀ / k + pQ + 2) := hfit.of_le (by omega)
  have hf7 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf8 : Fits w (f + 2 + e₀) := hfit.of_le (by omega)
  have hf9 : Fits w (e₀ + 1) := hfit.of_le (by omega)
  have hrd : y.mem (e₀ % k * k + e₀ / k + pQ + 2) = x.mem (pQ + 2 + (e₀ % k * k + e₀ / k)) := by
    rw [show e₀ % k * k + e₀ / k + pQ + 2 = pQ + 2 + (e₀ % k * k + e₀ / k) by ring]
    exact hmem _ (by omega)
  unfold body
  wram_exec [he, hkk, hpq, htwo, hrd, hres, hone]
  refine ⟨⟨by wram_simp [hpq], by wram_simp [hres], by wram_simp [hone], by wram_simp [htwo],
    by wram_simp [hkk], by wram_simp [hnn], fun c hc => ?_, ?_, ?_, fun e' he' => ?_⟩,
    by wram_simp⟩
  · have : c ≠ f + 2 + e₀ := by omega
    wram_simp
    exact hmem c hc
  · have : f ≠ f + 2 + e₀ := by omega
    wram_simp
    exact hm0
  · have : f + 1 ≠ f + 2 + e₀ := by omega
    wram_simp
    exact hm1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · have : f + 2 + e' ≠ f + 2 + e₀ := by omega
      wram_simp
      exact hcells e' he''
    · subst he''
      wram_simp

/-- **The transpose on the word RAM.** For a `k × k` rational matrix `Q` at `pq` (`MatAt`) below
the frontier `f`, with `f + alloc k` fitting a word, the program writes `Qᵀ` at `f` (`MatAt`; its
entries are the rationals of `Q`, shared), leaves `f` in `res` and sets the frontier to
`f + alloc k`, within `time k` instructions. Memory below `f` and `pq` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {k f : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ}
    (hf : x.regs frontier = f) (hQ : MatAt w x.mem (x.regs pq) Q f)
    (hfit : Fits w (f + alloc k)) :
    ∃ y, ExecWithin w program x y (time k) ∧ y.regs res = f ∧
      MatAt w y.mem f Qᵀ (y.regs frontier) ∧ y.regs frontier = f + alloc k ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pq = x.regs pq := by
  obtain ⟨pQ, hpQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  have hQ' := hQ
  rw [hpQ] at hQ'
  obtain ⟨hQf, hQk, hQl, hQe⟩ := hQ'
  have hal : alloc k = k * k + 2 := rfl
  have hw1 : Fits w 1 := hfit.of_le (by omega)
  have hw2 : Fits w 2 := hfit.of_le (by omega)
  have hkk : Fits w (k * k) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 2 + k * k) := hfit.of_le (by omega)
  have hk1 : Fits w k := hfit.of_le (by nlinarith)
  unfold program
  wram_exec [hpQ, hQk, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x pQ k f (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    refine ⟨by wram_simp [hpQ], by wram_simp [hf], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, fun c hc => ?_, ?_, ?_, fun e' he' => absurd he' (by omega)⟩
    · have : c ≠ f + 1 := by omega
      have : c ≠ f := by omega
      wram_simp [hf]
    · wram_simp [hf]
    · wram_simp [hf]
  obtain ⟨y₂, hy₂, ⟨hpq₂, hres₂, -, htwo₂, -, hnn₂, hmem₂, hm0, hm1, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := e) (limit := nn) (body := body) (Inv x pQ k f)
      (fun y hy => hy.2.2.2.2.2.1) (body_step (by omega) hfit)
      (by rw [he₁]; exact Nat.zero_le _) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hres₂, htwo₂, hnn₂]
  refine ⟨by unfold time; omega, by wram_simp [hres₂], ?_, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmem₂ a ha, by wram_simp [hpq₂, hpQ]⟩
  wram_simp
  refine ⟨by omega, hm0, hm1, fun i j => ?_⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact i.elim0
  have hlt : (i : ℕ) * k + j < k * k := by
    have := i.2; have := j.2
    calc (i : ℕ) * k + j < i * k + k := by omega
      _ = (i + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right _ (by omega)
  have h1 : ((i : ℕ) * k + j) / k = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have h2 : ((i : ℕ) * k + j) % k = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hc := hcells₂ _ hlt
  rw [h1, h2] at hc
  rw [hc, Matrix.transpose_apply]
  exact ((hQe j i).mono_mem fun a ha => hmem₂ a ha).mono (by omega)

/-- **The transpose on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {k f : ℕ}
    {Q : Matrix (Fin k) (Fin k) ℚ} (hf : x.regs (g frontier) = f)
    (hQ : MatAt w x.mem (x.regs (g pq)) Q f) (hfit : Fits w (f + alloc k)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k) ∧ y.regs (g res) = f ∧
      MatAt w y.mem f Qᵀ (y.regs (g frontier)) ∧ y.regs (g frontier) = f + alloc k ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pq) = x.regs (g pq) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hQ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end TransW

/-! ### `PosDefW`: the early-exit symmetric elimination -/

namespace PosDefW

open GramRealizeW

/-- Bank register `PivotRowW.ps`. -/
abbrev pPs : Fin 111 := 77
/-- Bank register `PivotRowW.beta`. -/
abbrev pBeta : Fin 111 := 78
/-- Bank register `PivotRowW.half`. -/
abbrev pHalf : Fin 111 := 79
/-- Bank register `PivotRowW.frontier`. -/
abbrev pFrontier : Fin 111 := 80
/-- Bank register `PivotRowW.res`. -/
abbrev pRes : Fin 111 := 81
/-- Bank register `SchurW.ps`. -/
abbrev sPs : Fin 111 := 77
/-- Bank register `SchurW.pv`. -/
abbrev sPv : Fin 111 := 78
/-- Bank register `SchurW.beta`. -/
abbrev sBeta : Fin 111 := 79
/-- Bank register `SchurW.half`. -/
abbrev sHalf : Fin 111 := 80
/-- Bank register `SchurW.frontier`. -/
abbrev sFrontier : Fin 111 := 81
/-- Bank register `SchurW.res`. -/
abbrev sRes : Fin 111 := 82
/-- Input: the address of the matrix `Q` (`MatAt`; preserved). -/
abbrev pq : Fin 111 := 96
/-- The radix (preserved). -/
abbrev beta : Fin 111 := 97
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 111 := 98
/-- The frontier. -/
abbrev frontier : Fin 111 := 99
/-- Output: `1` if all pivots are positive and `0` otherwise. -/
abbrev flag : Fin 111 := 100
/-- Constant one. -/
abbrev one : Fin 111 := 101
/-- Constant two. -/
abbrev two : Fin 111 := 102
/-- Constant zero. -/
abbrev zero : Fin 111 := 103
/-- The size `r`. -/
abbrev dim : Fin 111 := 104
/-- The stage. -/
abbrev stg : Fin 111 := 105
/-- The address of the current Schur complement. -/
abbrev cur : Fin 111 := 106
/-- The address of the pivot row. -/
abbrev pv : Fin 111 := 107
/-- Scratch. -/
abbrev t : Fin 111 := 108
/-- Scratch: the sign cell of the pivot's numerator. -/
abbrev s : Fin 111 := 109
/-- Scratch: the digit count of the pivot's numerator. -/
abbrev u : Fin 111 := 110

/-- **One elimination step** on the current Schur complement `S` at `cur`: the pivot row
(`PivotRowW`) and the next Schur complement (`SchurW`), whose address replaces `cur`. -/
def elim : Code .standard 111 := ram[
  pPs ← cur; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪PivotRowW.program.rename (natBank (by norm_num))⟫;
  pv ← pRes; frontier ← pFrontier;
  sPs ← cur; sPv ← pv; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SchurW.program.rename (natBank (by norm_num))⟫;
  cur ← sRes; frontier ← sFrontier ]

/-- **One stage**: if the flag is still set, read the sign of the pivot `S 0 0` (the sign cell and
the digit count of its numerator) and clear the flag unless it is positive; then, if the flag is
still set, eliminate. -/
def stage : Code .standard 111 := ram[
  if flag = one then [
    t ← cur + two; t ← *t; t ← *t; s ← *t; u ← t + one; u ← *u;
    if s = zero then [ if u = zero then [ flag ← zero ] else [ t ← t ] ] else [ flag ← zero ]
  ] else [ t ← t ];
  if flag = one then [ ⟪elim⟫ ] else [ t ← t ];
  stg ← stg + one ]

/-- **The early-exit symmetric elimination** of a square rational matrix: the flag is `1` exactly
when all pivots are positive (for symmetric input, `PosDefW.exec`). -/
def program : Code .standard 111 := ram[
  one ← #1; two ← #2; zero ← #0; flag ← #1; dim ← *pq; cur ← pq; stg ← #0;
  while stg < dim do [ ⟪stage⟫ ] ]

/-- The bound `4 h` (`h = ldlHtBound r H`) on the bits and digits of the Schur complements and the
pivot rows of the elimination while the pivots are positive. -/
def pdBits (r H : ℕ) : ℕ := 4 * ldlHtBound r H

/-- The instruction bound of a stage. -/
def stageTime (r b : ℕ) : ℕ := PivotRowW.time r b b + SchurW.time r b b + 40

/-- The cells allocated by a stage. -/
def stageAlloc (r b : ℕ) : ℕ := PivotRowW.alloc r b b + SchurW.alloc r b b

/-- The instruction bound, for size `r` and entries of height at most `H`. -/
def time (r H : ℕ) : ℕ := r * (stageTime r (pdBits r H) + 2) + 12

/-- The cells allocated at the frontier. -/
def alloc (r H : ℕ) : ℕ := r * stageAlloc r (pdBits r H)

set_option maxHeartbeats 2000000 in
/-- **One elimination step.** With the matrix `natSq (m + 1) A` at `cur` (`MatAt`) below the
frontier `F`, `A 0 0 ≠ 0`, the entries of `A` and of its pivot row of at most `b` bits, the radix
in `beta` and `w / 2` in `half`, `elim` leaves the Schur complement `natSq m (schurNat A)` at
`cur`, allocating at most `PivotRowW.alloc m b b + SchurW.alloc m b b` cells above `F`. Memory
below `F` and the own registers other than `cur`, `frontier`, `pv` are unchanged. -/
theorem elim_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 111) {A : ℕ → ℕ → ℚ} {m F b : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hA : MatAt w y.mem (y.regs cur) (natSq (m + 1) A) F) (hA0 : A 0 0 ≠ 0)
    (hAb : ∀ i j, ratBits (A i j) ≤ b) (hvb : ∀ i, ratBits (A 0 (i + 1) / A 0 0) ≤ b)
    (hfit : Fits w (F + (PivotRowW.alloc m b b + SchurW.alloc m b b))) :
    ∃ z, ExecWithin w elim y z (PivotRowW.time m b b + SchurW.time m b b + 13) ∧
      MatAt w z.mem (z.regs cur) (natSq m (Algorithm.schurNat A)) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + (PivotRowW.alloc m b b + SchurW.alloc m b b) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 111, 96 ≤ q.val → q ≠ cur → q ≠ frontier → q ≠ pv → z.regs q = y.regs q := by
  obtain ⟨c, hc⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hc] at hA
  have hAd : ∀ i j, ratDigits w (A i j) ≤ b := fun i j =>
    (ratDigits_le_ratBits hw _).trans (hAb i j)
  have hvd : ∀ i, ratDigits w (A 0 (i + 1) / A 0 0) ≤ b := fun i =>
    (ratDigits_le_ratBits hw _).trans (hvb i)
  have hfF : Fits w F := hfit.of_le (by omega)
  unfold elim
  wram_exec [hc, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs pPs = c := by subst hx₁; wram_simp
  have e₂ : x₁.regs pBeta = radix w := by subst hx₁; wram_simp
  have e₃ : x₁.regs pHalf = w / 2 := by subst hx₁; wram_simp
  have e₄ : x₁.regs pFrontier = F := by subst hx₁; wram_simp
  have g₁ : ∀ r' : Fin 111, 96 ≤ r'.val → x₁.regs r' = y.regs r' := by
    intro r' hr'
    have n₁ : r' ≠ pPs := RatVec.fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ pBeta := RatVec.fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ pHalf := RatVec.fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ pFrontier := RatVec.fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (PivotRowW.exec hw (x₁.comap (natBank (k := 90) (n := 111) (by norm_num)))
    (A := A) (m := m) (f := F) (β := b) (ℓ := b) e₂ e₃ e₄
    (by show MatAt w x₁.mem (x₁.regs pPs) _ F; rw [e₁, em₁]; exact hA) hA0
    (fun j _ => hAb 0 j) (fun j _ => hAd 0 j) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hV₁, -, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs pRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs pFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem F (fun j : Fin m => A 0 (j + 1) / A 0 0) F₁ := hF₁ ▸ hV₁
  have hhi₁' : F₁ ≤ F + PivotRowW.alloc m b b := hF₁ ▸ hhi₁
  have hFF₁ : F + m < F₁ := hV₁'.1
  have k₁ : ∀ r' : Fin 111, 96 ≤ r'.val → y₁.regs r' = y.regs r' :=
    fun r' hr' => by rw [hout₁ r' (natBank_ne _ (by omega)), g₁ r' hr']
  have y₁cur : y₁.regs cur = c := by rw [k₁ cur (by decide), hc]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), hhalf]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfF₁ : Fits w F₁ := hfit.of_le (by omega)
  wram_exec [hres₁', hF₁, y₁cur, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have f₁ : x₂.regs sPs = c := by subst hx₂; wram_simp
  have f₂ : x₂.regs sPv = F := by subst hx₂; wram_simp
  have f₃ : x₂.regs sBeta = radix w := by subst hx₂; wram_simp
  have f₄ : x₂.regs sHalf = w / 2 := by subst hx₂; wram_simp
  have f₅ : x₂.regs sFrontier = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ r' : Fin 111, 96 ≤ r'.val → r' ≠ pv → r' ≠ frontier →
      x₂.regs r' = y₁.regs r' := by
    intro r' hr' h₁ h₂
    have n₁ : r' ≠ sPs := RatVec.fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ sPv := RatVec.fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ sBeta := RatVec.fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ sHalf := RatVec.fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ sFrontier := RatVec.fin_ne_of_lt hr' (by decide)
    subst hx₂; wram_simp
  have x₂pv : x₂.regs pv = F := by subst hx₂; wram_simp
  have hA₂ : MatAt w x₂.mem c (natSq (m + 1) A) F₁ := by
    rw [em₂]; exact RatVec.matAt_mono (hA.mono_mem hm₁) (by omega)
  wram_call (SchurW.exec hw (x₂.comap (natBank (k := 96) (n := 111) (by norm_num)))
    (A := A) (v := fun i => A 0 (i + 1) / A 0 0) (m := m) (f := F₁) (β := b) (ℓ := b) f₃ f₄ f₅
    (by show MatAt w x₂.mem (x₂.regs sPs) _ F₁; rw [f₁]; exact hA₂)
    (by show VecAt w x₂.mem (x₂.regs sPv) _ F₁; rw [f₂, em₂]; exact hV₁')
    (fun i j _ _ => hAb i j) (fun i j _ _ => hAd i j) (fun i _ => hvb i) (fun i _ => hvd i)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂
      ⟨⟨hres₂, hM₂, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs sRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs sFrontier = F' := ⟨_, rfl⟩
  have hM₂' : MatAt w y₂.mem F₁ (natSq m (SchurW.entry A
      (fun i => A 0 (i + 1) / A 0 0))) F₂ := hF₂ ▸ hM₂
  have hhi₂' : F₂ ≤ F₁ + SchurW.alloc m b b := hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ + 1 + m * m < F₂ := hM₂'.1
  have k₂ : ∀ r' : Fin 111, 96 ≤ r'.val → r' ≠ pv → r' ≠ frontier → y₂.regs r' = y.regs r' :=
    fun r' hr' h₁ h₂ => by rw [hout₂ r' (natBank_ne _ (by omega)), g₂ r' hr' h₁ h₂, k₁ r' hr']
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  wram_exec [hres₂', hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ => ?_⟩
  · wram_simp
    have hconv : natSq m (SchurW.entry A (fun i => A 0 (i + 1) / A 0 0)) =
        natSq m (Algorithm.schurNat A) :=
      natSq_congr fun i j _ _ => SchurW.entry_eq_schurNat A i j
    rw [← hconv]
    exact hM₂'
  · wram_simp
    rw [hm₂ a (by omega), hm₁ a ha]
  · wram_simp
    exact k₂ q hq h₃ h₂

/-- The invariant after `j` stages, from the data `x` with initial frontier `f`, for the cells `SA`
allocated by a stage: the flag records whether the first `j` pivots are positive, and in that case
`cur` holds the `j`-th Schur complement. -/
def StInv (w : ℕ) (x : Data 111) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ) (f SA j : ℕ)
    (y : Data 111) : Prop :=
  y.regs pq = x.regs pq ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs dim = r ∧ j ≤ r ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + j * SA ∧ (∀ a < f, y.mem a = x.mem a) ∧
    y.regs flag = (if ∀ l < j, 0 < schurIter l (natMat Q) 0 0 then 1 else 0) ∧
    ((∀ l < j, 0 < schurIter l (natMat Q) 0 0) →
      MatAt w y.mem (y.regs cur) (natSq (r - j) (schurIter j (natMat Q))) (y.regs frontier))

/-- One more positive pivot. -/
theorem forall_lt_succ_iff {P : ℕ → Prop} {j : ℕ} :
    (∀ l < j + 1, P l) ↔ (∀ l < j, P l) ∧ P j := by
  constructor
  · intro h
    exact ⟨fun l hl => h l (by omega), h j (by omega)⟩
  · rintro ⟨h₁, h₂⟩ l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · exact h₁ l h
    · rw [h]; exact h₂

set_option maxHeartbeats 4000000 in
/-- **One stage.** From the invariant after `j < r` stages, `stage` reaches the invariant after
`j + 1` stages within `stageTime r (pdBits r H)` instructions, for symmetric `Q` with entries of
height at most `H`. -/
theorem stage_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 111) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hs : ∀ i j, Q i j = Q j i) {H f : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H)
    (hfit : Fits w (f + alloc r H)) (y : Data 111)
    (hy : StInv w x Q f (stageAlloc r (pdBits r H)) (y.regs stg) y) (hlt : y.regs stg < r) :
    ∃ z, ExecWithin w stage y z (stageTime r (pdBits r H)) ∧
      StInv w x Q f (stageAlloc r (pdBits r H)) (y.regs stg + 1) z ∧
      z.regs stg = y.regs stg + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs stg = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pq, g_beta, g_half, g_one, g_two, g_zero, g_dim, -, hlo, hhi, hmem, g_flag, hS⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hF] at hlo hhi hS
  rw [hc] at hS
  obtain ⟨b, hb⟩ : ∃ b, pdBits r H = b := ⟨_, rfl⟩
  rw [hb] at hhi ⊢
  have hb' : b = 4 * ldlHtBound r H := hb.symm
  have hal : alloc r H = r * stageAlloc r b := by unfold alloc; rw [hb]
  have hSA1 : 1 ≤ stageAlloc r b := by unfold stageAlloc PivotRowW.alloc; omega
  have hjS : (j + 1) * stageAlloc r b ≤ r * stageAlloc r b := Nat.mul_le_mul_right _ hlt
  have hsS : (j + 1) * stageAlloc r b = j * stageAlloc r b + stageAlloc r b := Nat.succ_mul _ _
  have hrS : r ≤ r * stageAlloc r b := Nat.le_mul_of_pos_right _ (by omega)
  have hfF : Fits w F := hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by omega)
  have hST : stageTime r b = PivotRowW.time r b b + SchurW.time r b b + 40 := rfl
  by_cases hall : ∀ l < j, 0 < schurIter l (natMat Q) 0 0
  · have hfl : y.regs flag = 1 := by rw [g_flag, ite_eq_left hall]
    have hSj := hS hall
    obtain ⟨m, hm⟩ : ∃ m, r - j = m + 1 := ⟨r - j - 1, by omega⟩
    rw [hm] at hSj
    have hm' : r - (j + 1) = m := by omega
    have hcF : c + 1 + (m + 1) * (m + 1) < F := hSj.1
    have hmsq : 1 ≤ (m + 1) * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hfc2 : Fits w (c + 2) := hfit.of_le (by omega)
    have hR := matAt_natSq_entry hSj (i := 0) (j := 0) (by omega) (by omega)
    rw [show c + 2 + (0 * (m + 1) + 0) = c + 2 by ring] at hR
    obtain ⟨p, hp⟩ : ∃ p, y.mem (c + 2) = p := ⟨_, rfl⟩
    rw [hp] at hR
    obtain ⟨-, hnum, -⟩ := hR
    obtain ⟨qn, hqn⟩ : ∃ q, y.mem p = q := ⟨_, rfl⟩
    rw [hqn] at hnum
    have hqF : qn < F := hnum.lt
    have hfq : Fits w (qn + 1) := hfit.of_le (by omega)
    have hsign : y.mem qn = if (schurIter j (natMat Q) 0 0).num < 0 then 1 else 0 := hnum.1
    have hdig : y.mem (qn + 1) = digitLen w (schurIter j (natMat Q) 0 0).num.natAbs :=
      hnum.2.1.1
    -- the three cases of the sign of the pivot
    rcases lt_trichotomy (schurIter j (natMat Q) 0 0).num 0 with hneg | hz | hpos
    · -- negative pivot: the flag is cleared
      have hs1 : y.mem qn = 1 := by rw [hsign, ite_eq_left hneg]
      have hnp : ¬ 0 < schurIter j (natMat Q) 0 0 := fun h => by
        have := Rat.num_pos.2 h; omega
      unfold stage
      wram_exec [hfl, g_one, hc, g_two, hp, hqn, hs1, g_zero, hj]
      refine ⟨⟨by wram_simp [g_pq], by wram_simp [g_beta],
        by wram_simp [g_half], by wram_simp [g_one], by wram_simp [g_two], by wram_simp [g_zero],
        by wram_simp [g_dim], by omega, by wram_simp [hF]; omega, by wram_simp [hF]; omega,
        fun a ha => by wram_simp; exact hmem a ha, ?_, fun h => absurd (h j (by omega)) hnp⟩,
        by wram_simp⟩
      wram_simp
      rw [ite_eq_right fun h => hnp (h j (by omega))]
    · -- zero pivot: the flag is cleared
      have hs0 : y.mem qn = 0 := by rw [hsign, ite_eq_right (by omega)]
      have hu0 : y.mem (qn + 1) = 0 := by
        rw [hdig, hz, Int.natAbs_zero, (digitLen_eq_zero_iff hw).2 rfl]
      have hnp : ¬ 0 < schurIter j (natMat Q) 0 0 := fun h => by
        have := Rat.num_pos.2 h; omega
      unfold stage
      wram_exec [hfl, g_one, hc, g_two, hp, hqn, hs0, hu0, g_zero, hj]
      refine ⟨⟨by wram_simp [g_pq], by wram_simp [g_beta],
        by wram_simp [g_half], by wram_simp [g_one], by wram_simp [g_two], by wram_simp [g_zero],
        by wram_simp [g_dim], by omega, by wram_simp [hF]; omega, by wram_simp [hF]; omega,
        fun a ha => by wram_simp; exact hmem a ha, ?_, fun h => absurd (h j (by omega)) hnp⟩,
        by wram_simp⟩
      wram_simp
      rw [ite_eq_right fun h => hnp (h j (by omega))]
    · -- positive pivot: eliminate
      have hs0 : y.mem qn = 0 := by rw [hsign, ite_eq_right (by omega)]
      have hpp : 0 < schurIter j (natMat Q) 0 0 := Rat.num_pos.1 hpos
      obtain ⟨D, hD⟩ : ∃ D, y.mem (qn + 1) = D + 1 := by
        refine ⟨digitLen w (schurIter j (natMat Q) 0 0).num.natAbs - 1, ?_⟩
        have hne : digitLen w (schurIter j (natMat Q) 0 0).num.natAbs ≠ 0 := by
          rw [Ne, digitLen_eq_zero_iff hw]; omega
        rw [hdig]; omega
      have h0 : ∀ l < j, schurIter l (natMat Q) 0 0 ≠ 0 := fun l hl => (hall l hl).ne'
      have hAb : ∀ i i', ratBits (schurIter j (natMat Q) i i') ≤ b := fun i i' =>
        (ratBits_le_two_mul_ht _).trans (by
          have := guard_ht_schurIter_le hs hH h0 i i'; omega)
      have hvb : ∀ i, ratBits (schurIter j (natMat Q) 0 (i + 1) / schurIter j (natMat Q) 0 0) ≤
          b := fun i =>
        (ratBits_le_two_mul_ht _).trans (by have := guard_ht_pivotRow_le hs hH h0 i; omega)
      have hPT : PivotRowW.time m b b ≤ PivotRowW.time r b b := PivotRowW.time_mono (by omega)
      have hSTm : SchurW.time m b b ≤ SchurW.time r b b := SchurW.time_mono (by omega)
      have hPA : PivotRowW.alloc m b b ≤ PivotRowW.alloc r b b := PivotRowW.alloc_mono (by omega)
      have hSAm : SchurW.alloc m b b ≤ SchurW.alloc r b b := SchurW.alloc_mono (by omega)
      have hSAd : stageAlloc r b = PivotRowW.alloc r b b + SchurW.alloc r b b := rfl
      unfold stage
      wram_exec [hfl, g_one, hc, g_two, hp, hqn, hs0, hD, g_zero]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
      have x₁cur : x₁.regs cur = c := by subst hx₁; wram_simp [hc]
      have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [g_beta]
      have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [g_half]
      have x₁fr : x₁.regs frontier = F := by subst hx₁; wram_simp [hF]
      have x₁flag : x₁.regs flag = 1 := by subst hx₁; wram_simp [hfl]
      have g₁ : ∀ q : Fin 111, 96 ≤ q.val → q ≠ t → q ≠ s → q ≠ u →
          x₁.regs q = y.regs q := by
        intro q _ h₁ h₂ h₃
        subst hx₁; wram_simp
      wram_call (elim_exec hw x₁ (A := schurIter j (natMat Q)) (m := m) (F := F) (b := b)
        x₁beta x₁half x₁fr (by rw [x₁cur, em₁]; exact hSj) hpp.ne' hAb hvb
        (hfit.of_le (by omega))) with z₁ ⟨hM₁, hlo₁, hhi₁, hmem₁, hreg₁⟩
      have z₁stg : z₁.regs stg = j := by
        rw [hreg₁ stg (by decide) (by decide) (by decide) (by decide),
          g₁ stg (by decide) (by decide) (by decide) (by decide), hj]
      have hfst : ∀ q : Fin 111, 96 ≤ q.val → q ≠ cur → q ≠ frontier → q ≠ pv → q ≠ t →
          q ≠ s → q ≠ u → z₁.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by
        rw [hreg₁ q hq h₁ h₂ h₃, g₁ q hq h₄ h₅ h₆]
      have hflag₁ : z₁.regs flag = 1 := by
        rw [hreg₁ flag (by decide) (by decide) (by decide) (by decide), x₁flag]
      have z₁one : z₁.regs one = 1 := by
        rw [hfst one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_one]
      wram_exec [z₁stg, z₁one]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_,
        fun a ha => ?_, ?_, fun _ => ?_⟩, by wram_simp⟩
      · wram_simp
        rw [hfst pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_pq]
      · wram_simp
        rw [hfst beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_beta]
      · wram_simp
        rw [hfst half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_half]
      · wram_simp
        rw [hfst one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_one]
      · wram_simp
        rw [hfst two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_two]
      · wram_simp
        rw [hfst zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_zero]
      · wram_simp
        rw [hfst dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), g_dim]
      · wram_simp; omega
      · wram_simp; omega
      · wram_simp
        rw [hmem₁ a (by omega), em₁, hmem a ha]
      · wram_simp
        rw [hflag₁, ite_eq_left (forall_lt_succ_iff.2 ⟨hall, hpp⟩)]
      · wram_simp
        rw [hm', schurIter_succ']
        exact hM₁
  · -- the flag was already cleared
    have hfl : y.regs flag = 0 := by rw [g_flag, ite_eq_right hall]
    unfold stage
    wram_exec [hfl, g_one, hj]
    refine ⟨⟨by wram_simp [g_pq], by wram_simp [g_beta],
      by wram_simp [g_half], by wram_simp [g_one], by wram_simp [g_two], by wram_simp [g_zero],
      by wram_simp [g_dim], by omega, by wram_simp [hF]; omega, by wram_simp [hF]; omega,
      fun a ha => by wram_simp; exact hmem a ha, ?_,
      fun h => absurd (fun l hl => h l (by omega)) hall⟩, by wram_simp⟩
    wram_simp
    rw [hfl, ite_eq_right fun h => hall fun l hl => h l (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The positive-definiteness test on the word RAM.** For `w ≥ 2`, a symmetric
`Q : Matrix (Fin r) (Fin r) ℚ` at `pq` (`MatAt`) below the frontier `f` with entries of height at
most `H`, the radix in `beta`, `w / 2` in `half`, and `f + alloc r H` fitting a word, the program
sets `flag` to `1` if all pivots `(ldl Q).2 i` of the symmetric elimination are positive and to
`0` otherwise, within `time r H` instructions; it eliminates only while the pivots are positive.
Memory below `f`, `pq`, `beta` and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 111) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (hs : ∀ i j, Q i j = Q j i) {H f : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpq : MatAt w x.mem (x.regs pq) Q f) (hfit : Fits w (f + alloc r H)) :
    ∃ y, ExecWithin w program x y (time r H) ∧
      y.regs flag = (if ∀ i, 0 < (ldl Q).2 i then 1 else 0) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc r H ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pq = x.regs pq ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨pQ, hpQ⟩ : ∃ p, x.regs pq = p := ⟨_, rfl⟩
  have hpq' := hpq
  rw [hpQ] at hpq'
  have hdim : x.mem pQ = r := hpq'.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  unfold program
  wram_exec [hpQ, hdim]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hs₁ : x₁.regs stg = 0 := by subst hx₁; wram_simp
  have hI₁ : StInv w x₁ Q f (stageAlloc r (pdBits r H)) (x₁.regs stg) x₁ := by
    rw [hs₁]
    refine ⟨rfl, by subst hx₁; wram_simp [hbeta], by subst hx₁; wram_simp [hhalf],
      by subst hx₁; wram_simp, by subst hx₁; wram_simp, by subst hx₁; wram_simp,
      by subst hx₁; wram_simp, by omega, by subst hx₁; wram_simp [hf]; exact le_refl f,
      by subst hx₁; wram_simp [hf]; omega, fun a _ => rfl, ?_, fun _ => ?_⟩
    · have hfl : x₁.regs flag = 1 := by subst hx₁; wram_simp
      rw [hfl, ite_eq_left fun l hl => absurd hl (Nat.not_lt_zero l)]
    · have hcur : x₁.regs cur = pQ := by subst hx₁; wram_simp [hpQ]
      have hfr : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
      rw [hcur, hfr, em₁, Nat.sub_zero, schurIter_zero, LDLW.natSq_natMat]
      exact hpq'
  have hbeta₁ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  obtain ⟨y, hy, hIy, -⟩ := ExecWithin.loop_count (index := stg) (limit := dim) (N := r)
    (body := stage) (StInv w x₁ Q f (stageAlloc r (pdBits r H)))
    (fun y hy => hy.2.2.2.2.2.2.1) (stage_exec hw x₁ hs hH hfit) (by rw [hs₁]; omega) hI₁
  rw [hs₁, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨y_pq, y_beta, y_half, -, -, -, -, -, hlo, hhi, y_mem, y_flag, -⟩ := hIy
  have hal : alloc r H = r * stageAlloc r (pdBits r H) := rfl
  refine ⟨by unfold time; omega, ?_, hlo, by rw [hal]; exact hhi,
    fun a ha => by rw [y_mem a ha, em₁], ?_, y_beta, y_half⟩
  · rw [y_flag]
    by_cases h : ∀ l < r, 0 < schurIter l (natMat Q) 0 0
    · rw [ite_eq_left h, ite_eq_left ((guard_ldl_pos_iff Q).2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((guard_ldl_pos_iff Q).1 h')]
  · rw [y_pq]; subst hx₁; wram_simp

/-- **The positive-definiteness test on renamed registers.** -/
theorem exec_rename {rr w : ℕ} (g : Fin 111 → Fin rr) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data rr) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} (hs : ∀ i j, Q i j = Q j i) {H f : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hpq : MatAt w x.mem (x.regs (g pq)) Q f) (hfit : Fits w (f + alloc r H)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r H) ∧
      y.regs (g flag) = (if ∀ i, 0 < (ldl Q).2 i then 1 else 0) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc r H ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pq) = x.regs (g pq) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hs hH hbeta hhalf hf hpq hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end PosDefW

end SingleExponentialLIP.WordRAM.Lemma16W
