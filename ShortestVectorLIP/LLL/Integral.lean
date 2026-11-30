import ShortestVectorLIP.LLL.Algorithm

/-!
# The integral version of the reduction algorithm ([LLL82, §1, (1.22), (1.26)–(1.29)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §1.

## Representation

For an integral basis ([LLL82, proof of (1.26)]: "In order to represent all numbers that appear in the
course of the algorithm by means of integers we also keep track of the numbers `d_i` … we shall now see
that they can be used as denominators for all numbers that appear"), the algorithm stores only
integers:

* the basis `b_1, …, b_n ∈ ℤᵐ`;
* `d_0 = 1, d_1, …, d_n` ((1.24), integers by (1.24));
* `λ_ij = d_j μ_ij` for `j < i` (integers by (1.29)).

Then `μ_ij = λ_ij / d_j` and `B_i = |b_i*|² = d_i / d_{i−1}` (1.27). This is the representation chosen
for a later word-RAM implementation: every operation is an integer `+`, `−`, `×`, an *exact* division,
or the nearest-integer quotient `⌊(2a + d)/(2d)⌋`, with no gcd computations; the size bounds of (1.26)
(`ShortestVectorLIP.LLL.Bounds`) apply to every stored integer.

With `λ = λ_{k,k−1}`, the integral forms of the steps of Fig. 1 / (1.22) are (1-indexed as in [LLL82]):
* `(*)` at `(k, l)`: if `2|λ_kl| > d_l`, then `r = ⌊(2λ_kl + d_l)/(2 d_l)⌋` (the integer nearest to
  `μ_kl`), `b_k := b_k − r b_l`, `λ_kj := λ_kj − r λ_lj` (`j < l`), `λ_kl := λ_kl − r d_l` (`iRed`);
* the test (1.19), `B_k < (3/4 − μ²_{k,k−1}) B_{k−1}`, is `4(d_k d_{k−2} + λ²) < 3 d_{k−1}²`;
* the exchange: `d_{k−1} := (d_{k−2} d_k + λ²)/d_{k−1}`, `λ_{k−1,j} ↔ λ_kj` (`j < k − 1`),
  `λ_{k,k−1}` unchanged, and for `i > k`, with `t = λ_ik`:
  `λ_ik := (d_k λ_{i,k−1} − λ t)/d_{k−1}`, `λ_{i,k−1} := (d'_{k−1} t + λ λ'_ik)/d_k` (`iSwap`);
  all these divisions are exact;
* initialization by the recurrence `u ← (d_{l+1} u − λ_il λ_jl)/d_l` starting from `u = (b_i, b_j)`
  (`initU`, `initRow`, `initTables`), which computes `d_l (proj_l b_i, b_j)` (the remark after (1.29)).

## Main results

* `sim_iRun`: **the integral algorithm computes exactly LLL82's sequence of states**: after `F` passes,
  the integral run (`iRun`) and the run of `ShortestVectorLIP.LLL.Algorithm` (`run`) have the same `k`,
  the same basis, and the stored `d_i`, `λ_ij` are `d_i`, `d_j μ_ij` of that basis.
* `lllInt`: the computable algorithm, with the fuel `lllFuel n B` of `run_terminates`.
* `lllInt_isReduced`, `lllInt_span`, `lllInt_span_int`, `lllInt_linearIndependent`: its output is a
  reduced basis ((1.4)–(1.5)) of the same lattice; `lllInt_terminated`: the loop has finished.
* `lllInt_first_le` ((1.11)): `|b_1|² ≤ 2^{n−1}|x|²` for every nonzero `x` of the lattice.
* `lllInt_spec_rat`: the same for `ℚ`, from linear independence over `ℤ`.
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

/-! ### The integral state and the steps -/

/-- The state of the integral algorithm: LLL82's subscript `k`, the basis, `d_0, …, d_n` (`ℕ`-indexed;
other indices are unused) and `λ_ij = d_j μ_ij` for `j < i` (0-indexed: `lam i j = d_{j+1} μ_ij`). -/
structure IState (n m : ℕ) where
  /-- LLL82's subscript `k`. -/
  k : ℕ
  /-- The basis. -/
  b : Fin n → Fin m → ℤ
  /-- `d l` for `l ≤ n`. -/
  d : ℕ → ℤ
  /-- `lam i j = d_{j+1} μ_ij` for `j < i`. -/
  lam : Fin n → Fin n → ℤ

variable {n m : ℕ}

/-! ### Memoization

The tables are functions. To keep evaluation efficient they are materialized into arrays after every
step (`IState.memo`, `LamTab.memo`); a memoization returns a structure, not a function, so that the
compiler evaluates each entry once. Memoization is the identity (`IState.memo_eq`, `LamTab.memo_eq`), so it
plays no role in the proofs.
-/

/-- Materialize all tables of a state (the entries `d l` for `l ≤ n`, and all of `b` and `λ`). -/
def IState.memo (s : IState n m) : IState n m :=
  let bb := Array.ofFn fun i => Array.ofFn (s.b i)
  let dd := Array.ofFn fun l : Fin (n + 1) => s.d l
  let ll := Array.ofFn fun i => Array.ofFn (s.lam i)
  ⟨s.k, fun i c => (bb.getD i.val #[]).getD c.val 0,
    fun l => if l < n + 1 then dd.getD l 0 else s.d l,
    fun i j => (ll.getD i.val #[]).getD j.val 0⟩

theorem IState.memo_eq (s : IState n m) : s.memo = s := by
  obtain ⟨k, b, d, lam⟩ := s
  simp only [IState.memo, IState.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · funext i c
    simp
  · funext l
    split_ifs with h
    · simp [h]
    · rfl
  · funext i j
    simp

/-- A square integer table, wrapped in a structure (see `LamTab.memo`). -/
structure LamTab (n : ℕ) where
  /-- The entries. -/
  get : Fin n → Fin n → ℤ

/-- Materialize a table. -/
def LamTab.memo (t : LamTab n) : LamTab n :=
  let ll := Array.ofFn fun i => Array.ofFn (t.get i)
  ⟨fun i j => (ll.getD i.val #[]).getD j.val 0⟩

theorem LamTab.memo_eq (t : LamTab n) : t.memo = t := by
  obtain ⟨g⟩ := t
  simp only [LamTab.memo, LamTab.mk.injEq]
  funext i j
  simp

/-- The integer nearest to `a / d` for `d > 0`: `⌊(2a + d)/(2d)⌋ = round (a/d)`. -/
def roundDiv (a d : ℤ) : ℤ := (2 * a + d) / (2 * d)

/-- **`(*)` on integers** (row `κ`, column `l < κ`, 0-indexed). -/
def iRed (s : IState n m) (κ l : Fin n) : IState n m :=
  IState.memo <| if s.d (l.val + 1) < 2 * |s.lam κ l| then
    { s with
      b := Function.update s.b κ (s.b κ - roundDiv (s.lam κ l) (s.d (l.val + 1)) • s.b l)
      lam := Function.update s.lam κ fun j =>
        if j < l then s.lam κ j - roundDiv (s.lam κ l) (s.d (l.val + 1)) * s.lam l j
        else if j = l then s.lam κ l - roundDiv (s.lam κ l) (s.d (l.val + 1)) * s.d (l.val + 1)
        else s.lam κ j }
  else s

/-- **The loop of `(*)` steps on integers** (`l = κ − 2, …, 0`, the first `t` of them). -/
def iRedLoop (s : IState n m) (κ : Fin n) : ℕ → IState n m
  | 0 => s
  | t + 1 =>
    if h : t + 2 ≤ κ.val then iRed (iRedLoop s κ t) κ ⟨κ.val - 2 - t, by omega⟩
    else iRedLoop s κ t

/-- The new `λ` table after an exchange of positions `p` and `κ = p + 1`, with `Bn` the new
`d_{p+1}`. -/
def swapLam (lam : Fin n → Fin n → ℤ) (d : ℕ → ℤ) (p κ : Fin n) (Bn : ℤ) : Fin n → Fin n → ℤ :=
  fun i j =>
    if i = p ∧ j < p then lam κ j
    else if i = κ ∧ j < p then lam p j
    else if κ < i ∧ j = κ then (d (κ.val + 1) * lam i p - lam κ p * lam i κ) / d (p.val + 1)
    else if κ < i ∧ j = p then
      (Bn * lam i κ + lam κ p * ((d (κ.val + 1) * lam i p - lam κ p * lam i κ) / d (p.val + 1))) /
        d (κ.val + 1)
    else lam i j

/-- The new `d_{p+1}` after an exchange: `(d_p d_{p+2} + λ²)/d_{p+1}` (LLL82's
`d_{k−1} := (d_{k−2} d_k + λ²)/d_{k−1}`). -/
def swapD (s : IState n m) (p κ : Fin n) : ℤ :=
  (s.d p.val * s.d (κ.val + 1) + s.lam κ p ^ 2) / s.d (p.val + 1)

/-- **The exchange on integers** (positions `p` and `κ = p + 1`, [LLL82, (1.22)]). -/
def iSwap (s : IState n m) (p κ : Fin n) : IState n m :=
  IState.memo { s with
    b := s.b ∘ Equiv.swap p κ
    d := Function.update s.d (p.val + 1) (swapD s p κ)
    lam := swapLam s.lam s.d p κ (swapD s p κ) }

/-- The Lovász test (1.19) on integers: `4(d_k d_{k−2} + λ²_{k,k−1}) < 3 d_{k−1}²`. -/
def iLovaszFails (s : IState n m) (p κ : Fin n) : Prop :=
  4 * (s.d (κ.val + 1) * s.d p.val + s.lam κ p ^ 2) < 3 * s.d (p.val + 1) ^ 2

instance (s : IState n m) (p κ : Fin n) : Decidable (iLovaszFails s p κ) := by
  unfold iLovaszFails
  infer_instance

/-- One pass of the integral algorithm at the subscript `k` (`p = k − 2`, `κ = k − 1`). -/
def iStepAt (s : IState n m) (p κ : Fin n) : IState n m :=
  if iLovaszFails (iRed s κ p) p κ then
    { iSwap (iRed s κ p) p κ with k := if 2 < s.k then s.k - 1 else s.k }
  else
    { iRedLoop (iRed s κ p) κ (s.k - 2) with k := s.k + 1 }

/-- **One pass of the integral algorithm**; the identity unless `2 ≤ k ≤ n`. -/
def iStep (s : IState n m) : IState n m :=
  IState.memo (if h : 2 ≤ s.k ∧ s.k ≤ n then iStepAt s ⟨s.k - 2, by omega⟩ ⟨s.k - 1, by omega⟩ else s)

/-- **The integral algorithm with fuel**: at most `F` passes, stopping when `k > n`. -/
def iRun : ℕ → IState n m → IState n m
  | 0, s => s
  | F + 1, s => if s.k ≤ n then iRun F (iStep s) else s

/-! ### Initialization -/

/-- The recurrence `u_0 = (b_i, b_j)`, `u_{l+1} = (d_{l+1} u_l − λ_il λ_jl)/d_l`; `u_l = d_l (proj_l b_i, b_j)`,
so `u_j = λ_ij` for `j < i` and `u_i = d_{i+1}` (0-indexed). -/
def initU (z : Fin n → Fin m → ℤ) (d : ℕ → ℤ) (lam : Fin n → Fin n → ℤ) (i j : Fin n) : ℕ → ℤ
  | 0 => z i ⬝ᵥ z j
  | l + 1 =>
    if h : l < n then (d (l + 1) * initU z d lam i j l - lam i ⟨l, h⟩ * lam j ⟨l, h⟩) / d l else 0

/-- Fill the columns `0, …, t − 1` of row `i` of the `λ` table. -/
def initRow (z : Fin n → Fin m → ℤ) (d : ℕ → ℤ) (lam : Fin n → Fin n → ℤ) (i : Fin n) :
    ℕ → LamTab n
  | 0 => ⟨lam⟩
  | t + 1 =>
    if h : t < n then
      let L := (initRow z d lam i t).get
      LamTab.memo ⟨Function.update L i (Function.update (L i) ⟨t, h⟩ (initU z d L i ⟨t, h⟩ t))⟩
    else initRow z d lam i t

/-- The tables `(d, λ)` after the rows `0, …, i − 1`. -/
def initTables (z : Fin n → Fin m → ℤ) : ℕ → (ℕ → ℤ) × (Fin n → Fin n → ℤ)
  | 0 => (fun _ => 1, fun _ _ => 0)
  | i + 1 =>
    if h : i < n then
      let t := initTables z i
      let lam' := (initRow z t.1 t.2 ⟨i, h⟩ i).get
      (Function.update t.1 (i + 1) (initU z t.1 lam' ⟨i, h⟩ ⟨i, h⟩ i), lam')
    else initTables z i

/-- The initial integral state: `k = 2`, the input basis, and its `d_l`, `λ_ij`. -/
def iInit (z : Fin n → Fin m → ℤ) : IState n m :=
  IState.memo ⟨2, z, (initTables z n).1, (initTables z n).2⟩

/-- `max(1, max_i |b_i|²)`. -/
def maxNormSq (z : Fin n → Fin m → ℤ) : ℕ :=
  max 1 (Finset.univ.sup fun i => (z i ⬝ᵥ z i).toNat)

/-- **The basis reduction algorithm of [LLL82], integral version** (computable): reduce the integral
basis `z` with `lllFuel n (maxNormSq z)` passes. -/
def lllInt (z : Fin n → Fin m → ℤ) : Fin n → Fin m → ℤ :=
  (iRun (lllFuel n (maxNormSq z)) (iInit z)).b

theorem one_le_maxNormSq (z : Fin n → Fin m → ℤ) : 1 ≤ maxNormSq z := le_max_left _ _

theorem dot_le_maxNormSq (z : Fin n → Fin m → ℤ) (i : Fin n) : z i ⬝ᵥ z i ≤ (maxNormSq z : ℤ) := by
  have h1 : (z i ⬝ᵥ z i).toNat ≤ maxNormSq z :=
    le_trans (Finset.le_sup (f := fun i => (z i ⬝ᵥ z i).toNat) (Finset.mem_univ i)) (le_max_right _ _)
  have h2 : z i ⬝ᵥ z i ≤ ((z i ⬝ᵥ z i).toNat : ℤ) := Int.self_le_toNat _
  omega

/-! ### Arithmetic helpers -/

section Helpers

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem floor_intCast_div_intCast [FloorRing K] (a b : ℤ) (hb : 0 < b) :
    ⌊(a : K) / (b : K)⌋ = a / b := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = (k : ℤ) := ⟨b.toNat, (Int.toNat_of_nonneg hb.le).symm⟩
  rw [Int.cast_natCast, Int.floor_div_natCast, Int.floor_intCast]

/-- `round (a/d) = ⌊(2a + d)/(2d)⌋` for `d > 0`. -/
theorem round_intCast_div [FloorRing K] (a d : ℤ) (hd : 0 < d) :
    round ((a : K) / (d : K)) = roundDiv a d := by
  rw [round_eq, roundDiv]
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd.ne'
  have : (a : K) / d + 1 / 2 = ((2 * a + d : ℤ) : K) / ((2 * d : ℤ) : K) := by
    push_cast
    field_simp
  rw [this, floor_intCast_div_intCast _ _ (by omega)]

/-- An exact integer division, read in `K`. -/
theorem intCast_ediv_of_div_eq {a d : ℤ} {x : K} (hd : (d : K) ≠ 0) (hx : (a : K) / (d : K) = x)
    (hint : ∃ N : ℤ, x = N) : ((a / d : ℤ) : K) = x := by
  obtain ⟨N, rfl⟩ := hint
  have hd' : d ≠ 0 := fun h => hd (by rw [h, Int.cast_zero])
  have h1 : (a : K) = (N : K) * (d : K) := by
    rw [← hx]
    field_simp
  have h2 : a = N * d := by exact_mod_cast h1
  rw [h2, Int.mul_ediv_cancel N hd']

end Helpers

/-! ### Projections -/

section Proj

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem proj_zero (b : Fin n → Fin m → K) (v : Fin m → K) : proj b 0 v = v := by
  simp [proj]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem proj_succ (b : Fin n → Fin m → K) {l : ℕ} (h : l < n) (v : Fin m → K) :
    proj b (l + 1) v =
      proj b l v - ((v ⬝ᵥ gso b ⟨l, h⟩) / gsNormSq b ⟨l, h⟩) • gso b ⟨l, h⟩ := by
  have hset : Finset.univ.filter (fun j : Fin n => j.val < l + 1) =
      insert ⟨l, h⟩ (Finset.univ.filter (fun j : Fin n => j.val < l)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (h' | h')
      · rw [h']
        exact Nat.lt_succ_self l
      · omega
  have hnot : (⟨l, h⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < l) := by simp
  rw [proj, proj, hset, Finset.sum_insert hnot]
  abel

/-- `(proj_j b_i, b_j) = μ_ij B_j`. -/
theorem proj_dot_b_self (b : Fin n → Fin m → K) (i j : Fin n) :
    proj b j.val (b i) ⬝ᵥ b j = mu b i j * gsNormSq b j := by
  rw [b_eq_gso_add b j, dotProduct_add, dotProduct_sum, Finset.sum_eq_zero, add_zero]
  · rw [proj, sub_dotProduct, sum_dotProduct, Finset.sum_eq_zero, sub_zero, mu_mul_gsNormSq]
    intro t ht
    have ht' : t ≠ j := fun e => by
      rw [e] at ht
      simp at ht
    rw [smul_dotProduct, gso_orthogonal b ht', smul_zero]
  · intro t ht
    have ht' : t < j := Finset.mem_Iio.1 ht
    rw [dotProduct_smul, proj_dot_gso b _ _ (show t.val < j.val from ht'), smul_zero]

end Proj

/-! ### Correctness of the initialization -/

section Init

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem initU_correct (z : Fin n → Fin m → ℤ)
    (hpos : ∀ i, 0 < gsNormSq (toK z : Fin n → Fin m → K) i) (d : ℕ → ℤ)
    (lam : Fin n → Fin n → ℤ) (i j : Fin n)
    (hd : ∀ l ≤ j.val, (d l : K) = gsDet (toK z : Fin n → Fin m → K) l)
    (hli : ∀ t : Fin n, t < j → (lam i t : K) = gsDet (toK z : Fin n → Fin m → K) (t.val + 1) *
      mu (toK z) i t)
    (hlj : ∀ t : Fin n, t < j → (lam j t : K) = gsDet (toK z : Fin n → Fin m → K) (t.val + 1) *
      mu (toK z) j t) :
    ∀ l ≤ j.val, (initU z d lam i j l : K) =
      gsDet (toK z : Fin n → Fin m → K) l * (proj (toK z) l (toK z i) ⬝ᵥ toK z j) := by
  set b : Fin n → Fin m → K := toK z with hb
  intro l
  induction l with
  | zero =>
    intro _
    rw [initU, gsDet_zero, proj_zero, one_mul, hb, toK_apply, toK_apply, vecK_dot]
  | succ l ih =>
    intro hl
    have hln : l < n := lt_of_lt_of_le (by omega) (le_of_lt j.2)
    have hlj' : (⟨l, hln⟩ : Fin n) < j := by rw [Fin.lt_def]; simp; omega
    rw [initU, dite_eq_left hln]
    have hBl0 : gsNormSq b ⟨l, hln⟩ ≠ 0 := ne_of_gt (hpos _)
    have hDl : (d l : K) = gsDet b l := hd l (by omega)
    have hDl1 : (d (l + 1) : K) = gsDet b (l + 1) := hd (l + 1) hl
    have hDl0 : gsDet b l ≠ 0 := ne_of_gt (gsDet_pos_of hpos l)
    have hsucc : gsDet b (l + 1) = gsDet b l * gsNormSq b ⟨l, hln⟩ := gsDet_succ b hln
    have hui : (b i ⬝ᵥ gso b ⟨l, hln⟩) = mu b i ⟨l, hln⟩ * gsNormSq b ⟨l, hln⟩ :=
      (mu_mul_gsNormSq b i _).symm
    have huj : (gso b ⟨l, hln⟩ ⬝ᵥ b j) = mu b j ⟨l, hln⟩ * gsNormSq b ⟨l, hln⟩ := by
      rw [dotProduct_comm]
      exact (mu_mul_gsNormSq b j _).symm
    refine intCast_ediv_of_div_eq (by rw [hDl]; exact hDl0) ?_ ?_
    · push_cast
      rw [hDl, hDl1, ih (by omega), hli _ hlj', hlj _ hlj', proj_succ b hln, sub_dotProduct,
        smul_dotProduct, smul_eq_mul, hui, huj, hsucc]
      field_simp
    · obtain ⟨N, hN⟩ := gsDet_mul_proj_dot_int (K := K) z (show l + 1 ≤ n by omega) (z i) (z j)
      exact ⟨N, by rw [← hN, hb, toK_apply, toK_apply]⟩

theorem initRow_correct (z : Fin n → Fin m → ℤ)
    (hpos : ∀ i, 0 < gsNormSq (toK z : Fin n → Fin m → K) i) (d : ℕ → ℤ)
    (lam : Fin n → Fin n → ℤ) (i : Fin n)
    (hd : ∀ l ≤ i.val, (d l : K) = gsDet (toK z : Fin n → Fin m → K) l)
    (hrows : ∀ r j : Fin n, j < r → r < i →
      (lam r j : K) = gsDet (toK z : Fin n → Fin m → K) (j.val + 1) * mu (toK z) r j) :
    ∀ t ≤ i.val,
      (∀ r j : Fin n, j < r → r < i → ((initRow z d lam i t).get r j : K) =
        gsDet (toK z : Fin n → Fin m → K) (j.val + 1) * mu (toK z) r j) ∧
      (∀ j : Fin n, j.val < t → ((initRow z d lam i t).get i j : K) =
        gsDet (toK z : Fin n → Fin m → K) (j.val + 1) * mu (toK z) i j) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hrows, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    have htn : t < n := lt_of_lt_of_le (by omega) (le_of_lt i.2)
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [initRow, dite_eq_left htn, LamTab.memo_eq]
    dsimp only
    refine ⟨fun r j hjr hri => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (ne_of_lt hri)]
      exact ih1 r j hjr hri
    · rw [Function.update_self]
      by_cases hjt : j.val = t
      · have hjeq : j = ⟨t, htn⟩ := Fin.ext hjt
        rw [hjeq, Function.update_self]
        have hti : (⟨t, htn⟩ : Fin n) < i := by rw [Fin.lt_def]; simp; omega
        have h := initU_correct (K := K) z hpos d (initRow z d lam i t).get i ⟨t, htn⟩
          (fun l hl => hd l (by simp at hl; omega)) (fun c hc => ih2 c hc)
          (fun c hc => ih1 ⟨t, htn⟩ c hc hti) t le_rfl
        rw [h]
        have := proj_dot_b_self (toK z : Fin n → Fin m → K) i ⟨t, htn⟩
        dsimp only at this ⊢
        rw [this, gsDet_succ _ htn]
        ring
      · have hne : j ≠ ⟨t, htn⟩ := fun e => hjt (by rw [e])
        rw [Function.update_of_ne hne]
        exact ih2 j (by omega)

theorem initTables_correct (z : Fin n → Fin m → ℤ)
    (hpos : ∀ i, 0 < gsNormSq (toK z : Fin n → Fin m → K) i) :
    ∀ i ≤ n, (∀ l ≤ i, ((initTables z i).1 l : K) = gsDet (toK z : Fin n → Fin m → K) l) ∧
      (∀ r j : Fin n, j < r → r.val < i →
        ((initTables z i).2 r j : K) = gsDet (toK z : Fin n → Fin m → K) (j.val + 1) * mu (toK z) r j) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun l hl => ?_, fun r j _ hr => absurd hr (Nat.not_lt_zero _)⟩
    have : l = 0 := by omega
    subst this
    simp [initTables, gsDet_zero]
  | succ i ih =>
    intro hi
    have hin : i < n := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [initTables, dite_eq_left hin]
    dsimp only
    have hrow := initRow_correct (K := K) z hpos (initTables z i).1 (initTables z i).2 ⟨i, hin⟩
      (fun l hl => ih1 l hl) (fun r j hjr hri => ih2 r j hjr hri) i le_rfl
    refine ⟨fun l hl => ?_, fun r j hjr hr => ?_⟩
    · by_cases hli : l = i + 1
      · subst hli
        rw [Function.update_self]
        have h := initU_correct (K := K) z hpos (initTables z i).1
          (initRow z (initTables z i).1 (initTables z i).2 ⟨i, hin⟩ i).get ⟨i, hin⟩ ⟨i, hin⟩
          (fun l hl => ih1 l hl) (fun c hc => hrow.2 c hc) (fun c hc => hrow.2 c hc) i le_rfl
        rw [h]
        have := proj_dot_b_self (toK z : Fin n → Fin m → K) ⟨i, hin⟩ ⟨i, hin⟩
        dsimp only at this ⊢
        rw [this, mu_self _ (ne_of_gt (hpos _)), one_mul, gsDet_succ _ hin]
      · rw [Function.update_of_ne hli]
        exact ih1 l (by omega)
    · by_cases hri : r.val = i
      · have hreq : r = ⟨i, hin⟩ := Fin.ext hri
        subst hreq
        exact hrow.2 j (by rw [Fin.lt_def] at hjr; simpa using hjr)
      · exact hrow.1 r j hjr (by rw [Fin.lt_def]; simp; omega)

end Init

/-! ### The simulation -/

section Simulation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The integral data `(b, d, λ)` of `s` represent the basis `b'` ([LLL82, (1.24), (1.29)]). -/
structure SimB (s : IState n m) (b' : Fin n → Fin m → K) : Prop where
  b_eq : b' = toK s.b
  d_eq : ∀ l ≤ n, (s.d l : K) = gsDet b' l
  lam_eq : ∀ i j : Fin n, j < i → (s.lam i j : K) = gsDet b' (j.val + 1) * mu b' i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `SimB` does not involve the subscript `k`. -/
theorem SimB.setK {s : IState n m} {b' : Fin n → Fin m → K} (h : SimB s b') (k : ℕ) :
    SimB { s with k := k } b' :=
  ⟨h.b_eq, h.d_eq, h.lam_eq⟩

/-- The integral state `s` represents the state `σ` of `ShortestVectorLIP.LLL.Algorithm`. -/
def Sim (s : IState n m) (σ : State n m K) : Prop := s.k = σ.k ∧ SimB s σ.b

theorem sim_iInit (z : Fin n → Fin m → ℤ) (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) :
    Sim (iInit z) (initState (toK z : Fin n → Fin m → K)) := by
  have hpos := gsNormSq_pos hz
  have h := initTables_correct (K := K) z hpos n le_rfl
  unfold iInit
  rw [IState.memo_eq]
  exact ⟨rfl, ⟨rfl, h.1, fun i j hji => h.2 i j hji i.2⟩⟩

theorem swapLam_left (lam : Fin n → Fin n → ℤ) (d : ℕ → ℤ) {p κ : Fin n} (Bn : ℤ) {j : Fin n}
    (hj : j < p) : swapLam lam d p κ Bn p j = lam κ j := by
  unfold swapLam
  rw [ite_eq_left ⟨rfl, hj⟩]

theorem swapLam_right (lam : Fin n → Fin n → ℤ) (d : ℕ → ℤ) {p κ : Fin n} (Bn : ℤ) (hpκ : p < κ)
    {j : Fin n} (hj : j < p) : swapLam lam d p κ Bn κ j = lam p j := by
  unfold swapLam
  rw [ite_eq_right (fun h => (ne_of_gt hpκ) h.1), ite_eq_left ⟨rfl, hj⟩]

theorem swapLam_gt_right (lam : Fin n → Fin n → ℤ) (d : ℕ → ℤ) {p κ : Fin n} (Bn : ℤ) (hpκ : p < κ)
    {i : Fin n} (hi : κ < i) :
    swapLam lam d p κ Bn i κ =
      (d (κ.val + 1) * lam i p - lam κ p * lam i κ) / d (p.val + 1) := by
  unfold swapLam
  rw [ite_eq_right (fun h => (ne_of_gt (lt_trans hpκ hi)) h.1),
    ite_eq_right (fun h => (ne_of_gt hi) h.1), ite_eq_left ⟨hi, rfl⟩]

theorem swapLam_gt_left (lam : Fin n → Fin n → ℤ) (d : ℕ → ℤ) {p κ : Fin n} (Bn : ℤ) (hpκ : p < κ)
    {i : Fin n} (hi : κ < i) :
    swapLam lam d p κ Bn i p =
      (Bn * lam i κ + lam κ p * ((d (κ.val + 1) * lam i p - lam κ p * lam i κ) / d (p.val + 1))) /
        d (κ.val + 1) := by
  unfold swapLam
  rw [ite_eq_right (fun h => (ne_of_gt (lt_trans hpκ hi)) h.1),
    ite_eq_right (fun h => (ne_of_gt hi) h.1), ite_eq_right (fun h => (ne_of_lt hpκ) h.2),
    ite_eq_left ⟨hi, rfl⟩]

theorem swapLam_other (lam : Fin n → Fin n → ℤ) (d : ℕ → ℤ) (p κ : Fin n) (Bn : ℤ) {i j : Fin n}
    (h1 : ¬(i = p ∧ j < p)) (h2 : ¬(i = κ ∧ j < p)) (h3 : ¬(κ < i ∧ j = κ)) (h4 : ¬(κ < i ∧ j = p)) :
    swapLam lam d p κ Bn i j = lam i j := by
  unfold swapLam
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- **The exchange is simulated** ([LLL82, (1.22)] in integers). -/
theorem simB_iSwap {s : IState n m} {b' : Fin n → Fin m → K} (h : SimB s b')
    (hpos : ∀ i, 0 < gsNormSq b' i) {p κ : Fin n} (hpk : p.val + 1 = κ.val) :
    SimB (iSwap s p κ) (exch b' p κ) := by
  have hpκ : p < κ := lt_of_succ_eq hpk
  set c := exch b' p κ with hc
  set μ := mu b' κ p with hμ
  set Bp := gsNormSq b' p with hBp
  set Bk := gsNormSq b' κ with hBk
  set C := Bk + μ ^ 2 * Bp with hC
  have hBp0 : 0 < Bp := hpos p
  have hBk0 : 0 < Bk := hpos κ
  have hC0 : 0 < C := by positivity
  have hκn : κ.val + 1 ≤ n := κ.2
  set D0 := gsDet b' p.val with hD0
  have hD00 : 0 < D0 := gsDet_pos_of hpos _
  have hD1 : gsDet b' (p.val + 1) = D0 * Bp := gsDet_succ b' p.2
  have hD2 : gsDet b' (κ.val + 1) = D0 * Bp * Bk := by
    have e1 : gsDet b' (κ.val + 1) = gsDet b' κ.val * gsNormSq b' κ := gsDet_succ b' κ.2
    have e2 : gsDet b' κ.val = gsDet b' (p.val + 1) := by rw [← hpk]
    rw [e1, e2, hD1]
  -- integrality of the new basis
  have hcz : c = toK (s.b ∘ Equiv.swap p κ) := by rw [hc, h.b_eq]; rfl
  have hint_mu : ∀ i j : Fin n, ∃ N : ℤ, gsDet c (j.val + 1) * mu c i j = N := by
    intro i j
    rw [hcz]
    exact gsDet_mul_mu_int (s.b ∘ Equiv.swap p κ) i j
  have hint_d : ∃ N : ℤ, gsDet c (p.val + 1) = N := by
    rw [hcz]
    exact gsDet_exists_int (s.b ∘ Equiv.swap p κ) (by omega)
  have hcD_le : ∀ l, l ≤ p.val → gsDet c l = gsDet b' l := fun l hl => gsDet_exch_of_le b' hpk hl
  have hcD_mid : gsDet c (p.val + 1) = D0 * C := gsDet_exch_mid b' hpk
  have hcD_gt : ∀ l, κ.val + 1 ≤ l → gsDet c l = gsDet b' l :=
    fun l hl => gsDet_exch_of_gt b' hpk (ne_of_gt hC0) hl
  -- the stored values
  have hd0 : (s.d p.val : K) = D0 := h.d_eq _ (by omega)
  have hd1 : (s.d (p.val + 1) : K) = D0 * Bp := by rw [h.d_eq _ (by omega), hD1]
  have hd2 : (s.d (κ.val + 1) : K) = D0 * Bp * Bk := by rw [h.d_eq _ hκn, hD2]
  have hla : (s.lam κ p : K) = D0 * Bp * μ := by rw [h.lam_eq κ p hpκ, hD1]
  have hd1ne : ((s.d (p.val + 1) : ℤ) : K) ≠ 0 := by rw [hd1]; positivity
  have hd2ne : ((s.d (κ.val + 1) : ℤ) : K) ≠ 0 := by rw [hd2]; positivity
  -- the new `d_{p+1}`
  have hBn : ((swapD s p κ : ℤ) : K) = D0 * C := by
    unfold swapD
    refine intCast_ediv_of_div_eq hd1ne ?_ ?_
    · push_cast
      rw [hd0, hd2, hla, hd1, hC]
      field_simp
    · obtain ⟨N, hN⟩ := hint_d
      exact ⟨N, by rw [← hcD_mid, hN]⟩
  -- the new `λ_iκ` for `i > κ`
  have hnewk : ∀ i : Fin n, κ < i →
      (((s.d (κ.val + 1) * s.lam i p - s.lam κ p * s.lam i κ) / s.d (p.val + 1) : ℤ) : K) =
        gsDet c (κ.val + 1) * mu c i κ := by
    intro i hi
    refine intCast_ediv_of_div_eq hd1ne ?_ (hint_mu i κ)
    rw [hcD_gt _ le_rfl, mu_exch_of_gt_right b' hpk hi (ne_of_gt hBp0) (ne_of_gt hBk0) (ne_of_gt hC0),
      hD2]
    push_cast
    rw [hd2, hd1, hla, h.lam_eq i p (lt_trans hpκ hi), h.lam_eq i κ hi, hD1, hD2]
    field_simp
    ring
  unfold iSwap
  rw [IState.memo_eq]
  refine ⟨hcz, fun l hl => ?_, fun i j hji => ?_⟩
  · -- the `d` table
    show ((Function.update s.d (p.val + 1) (swapD s p κ) l : ℤ) : K) = gsDet c l
    by_cases hlp : l = p.val + 1
    · subst hlp
      rw [Function.update_self, hBn, hcD_mid]
    · rw [Function.update_of_ne hlp, h.d_eq l hl]
      rcases Nat.lt_or_gt_of_ne hlp with h' | h'
      · exact (hcD_le l (by omega)).symm
      · exact (hcD_gt l (by omega)).symm
  · -- the `λ` table
    show ((swapLam s.lam s.d p κ (swapD s p κ) i j : ℤ) : K) = gsDet c (j.val + 1) * mu c i j
    by_cases h1 : i = p ∧ j < p
    · obtain ⟨rfl, hj⟩ := h1
      rw [swapLam_left _ _ _ hj, h.lam_eq κ j (lt_trans hj hpκ), mu_exch_left_of_lt b' hpk hj,
        hcD_le _ (by rw [Fin.lt_def] at hj; omega)]
    by_cases h2 : i = κ ∧ j < p
    · obtain ⟨rfl, hj⟩ := h2
      rw [swapLam_right _ _ _ hpκ hj, h.lam_eq p j hj, mu_exch_right_of_lt b' hpk hj,
        hcD_le _ (by rw [Fin.lt_def] at hj; omega)]
    by_cases h3 : κ < i ∧ j = κ
    · obtain ⟨hi, rfl⟩ := h3
      rw [swapLam_gt_right _ _ _ hpκ hi, hnewk i hi]
    by_cases h4 : κ < i ∧ j = p
    · obtain ⟨hi, hjp⟩ := h4
      rw [hjp, swapLam_gt_left _ _ _ hpκ hi]
      refine intCast_ediv_of_div_eq hd2ne ?_ (hint_mu i p)
      push_cast
      rw [hBn, hnewk i hi, hcD_gt _ le_rfl, hcD_mid, hD2, hla, hd2, h.lam_eq i κ hi,
        mu_exch_of_gt_right b' hpk hi (ne_of_gt hBp0) (ne_of_gt hBk0) (ne_of_gt hC0),
        mu_exch_of_gt_left b' hpk hi, exchNu, hD2]
      simp only [← hμ, ← hBp, ← hBk, ← hC]
      field_simp
      ring
    rw [swapLam_other _ _ _ _ _ h1 h2 h3 h4]
    -- the remaining entries are unchanged
    by_cases hip : i < p
    · rw [h.lam_eq i j hji, mu_exch_of_lt_row b' hpk hip hji.le,
        hcD_le _ (by rw [Fin.lt_def] at hji hip; omega)]
    by_cases hiκ : κ < i
    · have hjp : j ≠ p := fun e => h4 ⟨hiκ, e⟩
      have hjκ : j ≠ κ := fun e => h3 ⟨hiκ, e⟩
      rw [h.lam_eq i j hji, mu_exch_of_gt_other b' hpk hiκ hjp hjκ]
      congr 1
      rcases lt_or_gt_of_ne hjp with h' | h'
      · exact (hcD_le _ (by rw [Fin.lt_def] at h'; omega)).symm
      · have : κ < j := by
          rcases lt_or_gt_of_ne hjκ with h'' | h''
          · rw [Fin.lt_def] at h' h''
            omega
          · exact h''
        exact (hcD_gt _ (by rw [Fin.lt_def] at this; omega)).symm
    -- `i ∈ {p, κ}`: only `(κ, p)` is left, and `λ_{κ,p}` is unchanged
    have hi' : i = p ∨ i = κ := by
      rw [not_lt] at hip hiκ
      rw [Fin.le_def] at hip hiκ
      rcases Nat.lt_or_ge i.val κ.val with h' | h'
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext (by omega)
    rcases hi' with hip' | hiκ'
    · exact absurd ⟨hip', by rw [← hip']; exact hji⟩ h1
    · have hjp : j = p := by
        by_contra hne
        have : j < p := by
          rw [hiκ'] at hji
          rw [Fin.lt_def] at hji ⊢
          have : j.val ≠ p.val := fun e => hne (Fin.ext e)
          omega
        exact h2 ⟨hiκ', this⟩
      rw [hiκ', hjp, hla, hcD_mid, mu_exch_right_left b' hpk, exchNu]
      simp only [← hμ, ← hBp, ← hBk, ← hC]
      field_simp

/-- The integral and the rational Lovász tests agree. -/
theorem iLovaszFails_iff {s : IState n m} {b' : Fin n → Fin m → K} (h : SimB s b')
    (hpos : ∀ i, 0 < gsNormSq b' i) {p κ : Fin n} (hpk : p.val + 1 = κ.val) :
    iLovaszFails s p κ ↔ gsNormSq b' κ < (3 / 4 - mu b' κ p ^ 2) * gsNormSq b' p := by
  have hpκ : p < κ := lt_of_succ_eq hpk
  set D0 := gsDet b' p.val with hD0
  have hD00 : 0 < D0 := gsDet_pos_of hpos _
  have hBp0 := hpos p
  have hD1 : gsDet b' (p.val + 1) = D0 * gsNormSq b' p := gsDet_succ b' p.2
  have hD2 : gsDet b' (κ.val + 1) = D0 * gsNormSq b' p * gsNormSq b' κ := by
    have e1 : gsDet b' (κ.val + 1) = gsDet b' κ.val * gsNormSq b' κ := gsDet_succ b' κ.2
    have e2 : gsDet b' κ.val = gsDet b' (p.val + 1) := by rw [← hpk]
    rw [e1, e2, hD1]
  have hd0 : (s.d p.val : K) = D0 := h.d_eq _ (by have := κ.2; omega)
  have hd1 : (s.d (p.val + 1) : K) = D0 * gsNormSq b' p := by
    rw [h.d_eq _ (by have := κ.2; omega), hD1]
  have hd2 : (s.d (κ.val + 1) : K) = D0 * gsNormSq b' p * gsNormSq b' κ := by
    rw [h.d_eq _ κ.2, hD2]
  have hla : (s.lam κ p : K) = D0 * gsNormSq b' p * mu b' κ p := by rw [h.lam_eq κ p hpκ, hD1]
  have key : ((3 * s.d (p.val + 1) ^ 2 - 4 * (s.d (κ.val + 1) * s.d p.val + s.lam κ p ^ 2) : ℤ) : K) =
      4 * (D0 ^ 2 * gsNormSq b' p) *
        ((3 / 4 - mu b' κ p ^ 2) * gsNormSq b' p - gsNormSq b' κ) := by
    push_cast
    rw [hd0, hd1, hd2, hla]
    ring
  have hfac : 0 < 4 * (D0 ^ 2 * gsNormSq b' p) := by positivity
  unfold iLovaszFails
  constructor
  · intro hi
    have h1 : (0 : ℤ) < 3 * s.d (p.val + 1) ^ 2 - 4 * (s.d (κ.val + 1) * s.d p.val + s.lam κ p ^ 2) := by
      omega
    have h2 : (0 : K) < ((3 * s.d (p.val + 1) ^ 2 - 4 * (s.d (κ.val + 1) * s.d p.val + s.lam κ p ^ 2) :
        ℤ) : K) := by exact_mod_cast h1
    rw [key] at h2
    have := (pos_iff_pos_of_mul_pos h2).1 hfac
    linarith
  · intro hk
    have h2 : (0 : K) < ((3 * s.d (p.val + 1) ^ 2 - 4 * (s.d (κ.val + 1) * s.d p.val + s.lam κ p ^ 2) :
        ℤ) : K) := by
      rw [key]
      exact mul_pos hfac (by linarith)
    have h1 : (0 : ℤ) < 3 * s.d (p.val + 1) ^ 2 - 4 * (s.d (κ.val + 1) * s.d p.val + s.lam κ p ^ 2) := by
      exact_mod_cast h2
    omega

variable [FloorRing K]

/-- **`(*)` is simulated**. -/
theorem simB_iRed {s : IState n m} {b' : Fin n → Fin m → K} (h : SimB s b')
    (hpos : ∀ i, 0 < gsNormSq b' i) {κ l : Fin n} (hlκ : l < κ) :
    SimB (iRed s κ l) (redStep b' κ l) := by
  set μ := mu b' κ l with hμ
  set D := gsDet b' (l.val + 1) with hD
  have hD0 : 0 < D := gsDet_pos_of hpos _
  have hx : (s.lam κ l : K) = D * μ := h.lam_eq κ l hlκ
  have hdl : (s.d (l.val + 1) : K) = D := h.d_eq _ (by have := κ.2; rw [Fin.lt_def] at hlκ; omega)
  have hdlpos : 0 < s.d (l.val + 1) := by
    have : (0 : K) < s.d (l.val + 1) := by rw [hdl]; exact hD0
    exact_mod_cast this
  have hcond : s.d (l.val + 1) < 2 * |s.lam κ l| ↔ 1 / 2 < |μ| := by
    have : ((s.d (l.val + 1) : ℤ) : K) < 2 * |((s.lam κ l : ℤ) : K)| ↔ 1 / 2 < |μ| := by
      rw [hdl, hx, abs_mul, abs_of_pos hD0]
      constructor <;> intro h' <;> nlinarith
    rw [← this]
    constructor
    · intro h'
      exact_mod_cast (show ((s.d (l.val + 1) : ℤ) : K) < ((2 * |s.lam κ l| : ℤ) : K) by exact_mod_cast h')
    · intro h'
      have : ((s.d (l.val + 1) : ℤ) : K) < ((2 * |s.lam κ l| : ℤ) : K) := by push_cast; exact h'
      exact_mod_cast this
  have hround : round μ = roundDiv (s.lam κ l) (s.d (l.val + 1)) := by
    rw [← round_intCast_div (K := K) _ _ hdlpos, hx, hdl, mul_div_cancel_left₀ _ (ne_of_gt hD0)]
  have hgD : gsDet (redStep b' κ l) = gsDet b' := gsDet_redStep b' hlκ
  by_cases hc : 1 / 2 < |μ|
  · have hcoeff : redCoeff b' κ l = roundDiv (s.lam κ l) (s.d (l.val + 1)) := by
      rw [redCoeff, ite_eq_left hc, hround]
    have hred : redStep b' κ l = sizeRed b' κ l (round μ : K) := by
      rw [redStep, ite_eq_left hc]
    unfold iRed
    rw [IState.memo_eq, ite_eq_left (hcond.2 hc)]
    set r := roundDiv (s.lam κ l) (s.d (l.val + 1)) with hr
    refine ⟨?_, ?_, ?_⟩
    · show redStep b' κ l = toK (Function.update s.b κ (s.b κ - r • s.b l))
      rw [hred, h.b_eq, hround, sizeRed_toK]
    · intro l' hl'
      rw [hgD]
      exact h.d_eq l' hl'
    · intro i j hji
      show ((Function.update s.lam κ _ i j : ℤ) : K) = _
      rw [hgD]
      by_cases hi : i = κ
      · subst hi
        rw [Function.update_self, mu_redStep_self b' hlκ, hcoeff]
        by_cases hjl : j < l
        · rw [ite_eq_left hjl]
          push_cast
          rw [h.lam_eq i j hji, h.lam_eq l j hjl]
          ring
        · rw [ite_eq_right hjl]
          by_cases hjl' : j = l
          · subst hjl'
            rw [ite_eq_left rfl]
            push_cast
            rw [hx, hdl, mu_self b' (ne_of_gt (hpos _))]
            ring
          · rw [ite_eq_right hjl']
            have hlj : l < j := lt_of_le_of_ne (not_lt.1 hjl) (Ne.symm hjl')
            rw [mu_eq_zero_of_lt b' hlj, mul_zero, sub_zero]
            exact h.lam_eq i j hji
      · rw [Function.update_of_ne hi, mu_redStep_of_ne b' hlκ hi]
        exact h.lam_eq i j hji
  · have hred : redStep b' κ l = b' := by rw [redStep, ite_eq_right hc]
    unfold iRed
    rw [IState.memo_eq, ite_eq_right (fun h' => hc (hcond.1 h')), hred]
    exact h

theorem simB_iRedLoop {s : IState n m} {b' : Fin n → Fin m → K} (h : SimB s b')
    (hpos : ∀ i, 0 < gsNormSq b' i) (κ : Fin n) :
    ∀ t, SimB (iRedLoop s κ t) (redLoop b' κ t) := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih =>
    by_cases ht : t + 2 ≤ κ.val
    · rw [iRedLoop, dite_eq_left ht, redLoop_succ_of_le b' κ ht]
      refine simB_iRed ih ?_ (by rw [Fin.lt_def]; simp; omega)
      rw [gsNormSq_redLoop]
      exact hpos
    · rw [iRedLoop, dite_eq_right ht, redLoop_succ_of_gt b' κ ht]
      exact ih

/-- **One pass is simulated.** -/
theorem sim_iStep {b0 : Fin n → Fin m → K} {s : IState n m} {σ : State n m K} (h : Sim s σ)
    (hinv : AlgInv b0 σ) : Sim (iStep s) (step σ) := by
  obtain ⟨hk, hb⟩ := h
  by_cases hc : 2 ≤ σ.k ∧ σ.k ≤ n
  · have hc' : 2 ≤ s.k ∧ s.k ≤ n := by rw [hk]; exact hc
    rw [step_of hc]
    unfold iStep
    rw [IState.memo_eq, dite_eq_left hc']
    set p : Fin n := ⟨σ.k - 2, by omega⟩ with hp
    set κ : Fin n := ⟨σ.k - 1, by omega⟩ with hκ
    have hpk : p.val + 1 = κ.val := by simp [p, κ]; omega
    have hpκ : p < κ := lt_of_succ_eq hpk
    have hp' : (⟨s.k - 2, by omega⟩ : Fin n) = p := Fin.ext (by simp [p, hk])
    have hκ' : (⟨s.k - 1, by omega⟩ : Fin n) = κ := Fin.ext (by simp [κ, hk])
    rw [hp', hκ']
    have h1 : SimB (iRed s κ p) (redStep σ.b κ p) := simB_iRed hb hinv.pos hpκ
    have hpos1 : ∀ i, 0 < gsNormSq (redStep σ.b κ p) i := by
      rw [gsNormSq_redStep σ.b hpκ]
      exact hinv.pos
    unfold iStepAt stepAt
    by_cases hlov : gsNormSq (redStep σ.b κ p) κ <
        (3 / 4 - mu (redStep σ.b κ p) κ p ^ 2) * gsNormSq (redStep σ.b κ p) p
    · rw [ite_eq_left ((iLovaszFails_iff h1 hpos1 hpk).2 hlov), ite_eq_left hlov]
      exact ⟨by simp [hk], (simB_iSwap h1 hpos1 hpk).setK _⟩
    · rw [ite_eq_right (fun h' => hlov ((iLovaszFails_iff h1 hpos1 hpk).1 h')), ite_eq_right hlov]
      refine ⟨by simp [hk], ?_⟩
      rw [hk]
      exact (simB_iRedLoop h1 hpos1 κ _).setK _
  · have hc' : ¬(2 ≤ s.k ∧ s.k ≤ n) := by rw [hk]; exact hc
    rw [step_of_not hc]
    unfold iStep
    rw [IState.memo_eq, dite_eq_right hc']
    exact ⟨hk, hb⟩

/-- **[LLL82, (1.15)–(1.22)] The integral algorithm computes exactly the algorithm of
`ShortestVectorLIP.LLL.Algorithm`**: after any number `F` of passes, both runs have the same subscript
`k` and the same basis, and the stored `d_l`, `λ_ij` are the `d_l`, `d_{j+1} μ_ij` of that basis. -/
theorem sim_iRun {b0 : Fin n → Fin m → K} :
    ∀ (F : ℕ) {s : IState n m} {σ : State n m K}, Sim s σ → AlgInv b0 σ → Sim (iRun F s) (run F σ)
  | 0, _, _, h, _ => h
  | F + 1, s, σ, h, hinv => by
    by_cases hk : σ.k ≤ n
    · have hk' : s.k ≤ n := by rw [h.1]; exact hk
      rw [run_succ_of_le F hk]
      unfold iRun
      rw [ite_eq_left hk']
      exact sim_iRun F (sim_iStep h hinv) (inv_step hinv)
    · have hk' : ¬ s.k ≤ n := by rw [h.1]; exact hk
      rw [run_succ_of_gt F (Nat.lt_of_not_le hk)]
      unfold iRun
      rw [ite_eq_right hk']
      exact h

/-! ### The main theorems -/

/-- The output of `lllInt` is the output of the run of `ShortestVectorLIP.LLL.Algorithm`. -/
theorem lllInt_eq_run (z : Fin n → Fin m → ℤ) (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) :
    (toK (lllInt z) : Fin n → Fin m → K) =
      (run (lllFuel n (maxNormSq z)) (initState (toK z : Fin n → Fin m → K))).b :=
  ((sim_iRun _ (sim_iInit z hz) (inv_init hz)).2.b_eq).symm

/-- **Termination**: after `lllFuel n (maxNormSq z)` passes the integral run has `k = n + 1`
("If `k = n + 1` then the basis is reduced, and the algorithm terminates"). -/
theorem lllInt_terminated (z : Fin n → Fin m → ℤ)
    (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) :
    n < (iRun (lllFuel n (maxNormSq z)) (iInit z)).k := by
  rw [(sim_iRun (K := K) _ (sim_iInit z hz) (inv_init hz)).1]
  exact run_terminates z hz (one_le_maxNormSq z) (dot_le_maxNormSq z)

/-- **The output is reduced** ([LLL82, (1.4)–(1.5)]). -/
theorem lllInt_isReduced (z : Fin n → Fin m → ℤ)
    (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) :
    IsLLLReduced (toK (lllInt z) : Fin n → Fin m → K) := by
  rw [lllInt_eq_run z hz]
  exact (run_correct hz _ (run_terminates z hz (one_le_maxNormSq z) (dot_le_maxNormSq z))).1

/-- **The output spans the same lattice** (in `Kᵐ`). -/
theorem lllInt_span (z : Fin n → Fin m → ℤ) (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) :
    Submodule.span ℤ (Set.range (toK (lllInt z) : Fin n → Fin m → K)) =
      Submodule.span ℤ (Set.range (toK z : Fin n → Fin m → K)) := by
  rw [lllInt_eq_run z hz]
  exact (run_correct hz _ (run_terminates z hz (one_le_maxNormSq z) (dot_le_maxNormSq z))).2.1

/-- **The output is linearly independent.** -/
theorem lllInt_linearIndependent (z : Fin n → Fin m → ℤ)
    (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) :
    LinearIndependent K (toK (lllInt z) : Fin n → Fin m → K) := by
  rw [lllInt_eq_run z hz]
  exact (run_correct hz _ (run_terminates z hz (one_le_maxNormSq z) (dot_le_maxNormSq z))).2.2

/-- The coordinatewise cast `ℤᵐ → Kᵐ` as an injective `ℤ`-linear map. -/
def castLin (m : ℕ) (K : Type*) [Field K] [CharZero K] : (Fin m → ℤ) →ₗ[ℤ] (Fin m → K) :=
  (Int.castAddHom K).toIntLinearMap.compLeft (Fin m)

theorem castLin_apply {K : Type*} [Field K] [CharZero K] (v : Fin m → ℤ) :
    castLin m K v = vecK v := rfl

theorem castLin_injective {K : Type*} [Field K] [CharZero K] :
    Function.Injective (castLin m K) := by
  intro v w h
  ext c
  have := congrFun h c
  simpa [castLin] using this

/-- **The output spans the same lattice** (in `ℤᵐ`). -/
theorem lllInt_span_int (z : Fin n → Fin m → ℤ)
    (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) :
    Submodule.span ℤ (Set.range (lllInt z)) = Submodule.span ℤ (Set.range z) := by
  have h := lllInt_span z hz
  have hmap : ∀ y : Fin n → Fin m → ℤ, Submodule.map (castLin m K) (Submodule.span ℤ (Set.range y)) =
      Submodule.span ℤ (Set.range (toK y : Fin n → Fin m → K)) := by
    intro y
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, ← hmap] at h
  exact Submodule.map_injective_of_injective castLin_injective h

/-- **[LLL82, (1.11)] for the output**: `|b_1|² ≤ 2^{n−1}|x|²` for every nonzero `x` in the lattice
spanned by the input. -/
theorem lllInt_first_le (z : Fin n → Fin m → ℤ)
    (hz : LinearIndependent K (toK z : Fin n → Fin m → K)) (h0 : 0 < n) {x : Fin m → ℤ}
    (hx : x ∈ Submodule.span ℤ (Set.range z)) (hx0 : x ≠ 0) :
    lllInt z ⟨0, h0⟩ ⬝ᵥ lllInt z ⟨0, h0⟩ ≤ 2 ^ (n - 1) * (x ⬝ᵥ x) := by
  have hred := lllInt_isReduced z hz
  have hxK : (vecK x : Fin m → K) ∈ Submodule.span ℤ (Set.range (toK (lllInt z) : Fin n → Fin m → K)) := by
    rw [lllInt_span z hz]
    have : vecK x = castLin m K x := rfl
    rw [this]
    have hmap := Submodule.mem_map_of_mem (f := castLin m K) hx
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  have hx0K : (vecK x : Fin m → K) ≠ 0 := by
    intro h'
    apply hx0
    apply castLin_injective (K := K)
    rw [castLin_apply, h', map_zero]
  have := hred.dot_first_le h0 hxK hx0K
  rw [toK_apply, vecK_dot, vecK_dot] at this
  exact_mod_cast this

end Simulation

/-- For integral vectors, linear independence over `ℤ` gives linear independence over `ℚ`. -/
theorem linearIndependent_toK_rat {z : Fin n → Fin m → ℤ} (hz : LinearIndependent ℤ z) :
    LinearIndependent ℚ (toK z : Fin n → Fin m → ℚ) := by
  have h1 : LinearIndependent ℤ (castLin m ℚ ∘ z) :=
    hz.map' (castLin m ℚ) (LinearMap.ker_eq_bot.2 castLin_injective)
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1

/-- **[LLL82, §1] The basis reduction algorithm, over `ℚ`.** For a basis `z` of a lattice
`L ⊂ ℤᵐ` (linearly independent over `ℤ`), `lllInt z` is a reduced basis of `L`. -/
theorem lllInt_spec_rat (z : Fin n → Fin m → ℤ) (hz : LinearIndependent ℤ z) :
    IsLLLReduced (toK (lllInt z) : Fin n → Fin m → ℚ) ∧
      Submodule.span ℤ (Set.range (lllInt z)) = Submodule.span ℤ (Set.range z) ∧
      LinearIndependent ℚ (toK (lllInt z) : Fin n → Fin m → ℚ) :=
  ⟨lllInt_isReduced z (linearIndependent_toK_rat hz),
    lllInt_span_int (K := ℚ) z (linearIndependent_toK_rat hz),
    lllInt_linearIndependent z (linearIndependent_toK_rat hz)⟩

end ShortestVectorLIP.LLL
