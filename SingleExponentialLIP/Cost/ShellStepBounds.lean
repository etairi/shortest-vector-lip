import SingleExponentialLIP.Cost.LatticeStepBounds

/-!
# The executed shell transitions of the driver (Lemma 20, Theorem 3), Level F

`Cost/DriverCost.lean` reduces the running time of the stack driver of Algorithm 1.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* to a bound `B` on each
executed transition (`TopLevelW.time_lipCode_le`), and `Cost/LatticeStepBounds.lean` bounds the
lattice transitions. This module collects the Level-F facts about the **shell transitions** of the
executed recursion of `lipF` (the shell step `shellCo` of `Shell_D`, §3.3, Steps 1–5) that the
word-RAM bounds of `Cost/ShellStepBounds2.lean` need: the sizes and heights of the executed shell
requests (Lemma 20, `Cost/BlockHeights.lean`), the suspended states of the shell step (Steps 3, 4
and 5), and the data of the end of Step 3 (Eq. (13): the orthogonal product of the two lattice
answers and the point filter of Corollary 1).

## Main definitions

* `ShellStepBounds.shellT c n n' = (n + n') 2^n (c + 1)` and
  **`ShellStepBounds.shellHt c n n' b₀ = 2^54 shellT⁸² (lipCallHt c n n' b₀ + 1)`**: a uniform bound
  for the heights of the data of every executed shell request (points, squared radii, the integral
  bases `spanBasis` of the spans, the cuts of Step 2, and `G`, `G'`); the closed forms
  `finiteHt_le_pow`, `blockSpanHt_le_pow`, `blockCutHt_le_pow` of `Cost/BlockHeights.lean` at
  `t = shellT c n n'` (the block rank is at most `n`).
* `ShellStepBounds.answerHt c n n' b₀ = 2^22 ((n + n') 2^n)³² (lipCallHt c n n' b₀ + 1)`: the bound
  of `htCoset_le_of_lipAnswerBounds` for the answers of executed calls.
* `ShellStepBounds.ShellReqFacts HO SO G G' H D X ρ X' ρ'`: the facts about a shell request at the
  height `H` (ranks, sizes, heights of points, radii, integral bases and cuts).
* `ShellStepBounds.filterHt c n n' b₀`: a uniform bound for the heights of the cosets
  `(C₁.prod C₂).withRep r gs` filtered at the end of Step 3 (`answerHt`, the generator bound
  `answerGenHt n (answerFormHt n answerHt)` of Lemma 8's (20), and the representative bound of
  `answerHt_ht_rep_le` with the target chain points of the two lattice calls).
* `ShellStepBounds.baseA D = 2^{2 g(D)}`, `g = largeShellCutoff`: a bound for the number of points
  in the base cases of Step 1 (`trivial`: at most one point; `gramGraph`: `window |X| < g(D)`).

## Main results

* `shellHt_add_one_le`: `shellHt c n n' b₀ + 1 ≤ 2^{2300 (n + n' + c + 1)} (b₀ + 1)`.
* `shellReqFacts_of_reached`, `shellReqFacts_of_lipExecCall`, `shellReqFacts_of_lipExecStart`:
  every shell request of the executed recursion of `lipF` meets `ShellReqFacts` at `shellHt`, with
  block rank `1 ≤ D ≤ min n n'` and at most `blockA D = 2 (2^D − 1)` points per side
  (`BlockFinite.ht_le`, `IsBlockPts.restart_facts`, `IsBlockPts.starCutF_facts`).
* `length_lt_baseA_of_branchF`: in the base cases of Step 1, `|X| < baseA D`.
* **The suspended shell steps** (characterizations of the resume triples
  `LipExecResume … r'' (Sum.inr st) a`, as `lattice_of_lipExecResume_inl` is for the lattice
  step): `shell_of_lipExecResume_inr` (an executed shell call with fuel `k' + 1` issued `r''` in
  the state `st`), and by summand `step3_of_lipExecResume` (Step 3: the state `first` waiting for
  the section lattices, or `second C₁` waiting for the projection lattices after the answer `C₁`),
  `step4_of_lipExecResume`, `step5_of_lipExecResume` (the suspensions of `step4Co`, `step5Co` on
  the arguments written by the shell step in the branches `cut4` and `stars`).
* **Eq. (34) for the Step 5 calls** (what a bound of the tuple phase of Step 5 needs):
  `blockFinite_conf` (the finite calls of a block are calls on configurations, `IsShellConfig`),
  `Step5PivotFacts` (`A = |X| ≥ 2`, `|X'| = A`, `d = |spanBasis X| ≤ D`, the large window, `k ≤ A`
  executed greedy pivots with `k ⌊log₂ A⌋ ≤ 16 d` and `A^k ≤ 2^{32 d}`),
  `step5PivotFacts_of_lipExecCall`, `step5PivotFacts_of_lipExecStart`,
  `step5_of_lipExecResume_facts`, and for Step 4 `step4_of_lipExecResume_facts`.
* `step3_prod_valid` (Eq. (13), `prod_spec_of_cut`): the orthogonal product of the answers of the
  two lattice calls of Step 3 is valid; `htCoset_withRep_prod_le` (the heights of a coset filtered
  from an orthogonal product).
* **`step3Finish_facts`**: at a resume `(r'', second C₁ X X', some C₂)` of Step 3, the request
  facts of `X`, `X'`, `C₁.d + C₂.d ≤ n`, at most `2 n²` generators in `C₁`, `C₂`,
  `htCoset (C₁.prod C₂) ≤ answerHt`, and for a point filter with valid pruned outputs
  (`PointFilter.ValidOut`, `PointFilter.Pruned`) every output `(r, gs)` on the singleton records
  has at most `2 n²` generators and `htCoset ((C₁.prod C₂).withRep r gs) ≤ filterHt`.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule

namespace ShellStepBounds

/-! ### The uniform heights -/

section Heights

/-- The parameter `t = (n + n') 2^n (c + 1)` of the closed forms of `Cost/BlockHeights.lean` at the
blocks of `lipF` (block rank at most `n`, `c` the constant of [FSG23]). -/
def shellT (c n n' : ℕ) : ℕ := (n + n') * 2 ^ n * (c + 1)

/-- **The uniform height of the data of the shell transitions**: `2^54 t⁸² (lipCallHt + 1)`,
`t = shellT c n n'` (`restartHt_le_pow`, `finiteHt_le_pow` at the height `lipCallHt c n n' b₀` of
the lattice calls). -/
def shellHt (c n n' b₀ : ℕ) : ℕ := 2 ^ 54 * shellT c n n' ^ 82 * (lipCallHt c n n' b₀ + 1)

/-- The height bound of the answers of the executed calls (`htCoset_le_of_lipAnswerBounds`). -/
def answerHt (c n n' b₀ : ℕ) : ℕ := 2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (lipCallHt c n n' b₀ + 1)

/-- **The height bound of the cosets filtered at the end of Step 3**: the reference bases (from the
two lattice answers, `answerHt`), the generators (Lemma 8's (20), `answerGenHt n (answerFormHt n
answerHt)`), and the representative images (`answerHt_ht_rep_le` with at most `2 n blockA n`
target chain points of height at most `shellHt`). -/
def filterHt (c n n' b₀ : ℕ) : ℕ :=
  answerHt c n n' b₀ + answerGenHt n (answerFormHt n (answerHt c n n' b₀)) +
    (2 * (n * blockA n) * n' * shellHt c n n' b₀ + cramerExp n' (answerHt c n n' b₀) +
      answerFormHt n (answerHt c n n' b₀) + 2)

/-- The bounds on the parameters of the closed forms at `t = shellT c n n'`. -/
theorem shellT_bounds {c n n' D m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + n') (hD : D ≤ n) :
    m ≤ shellT c n n' ∧ D ≤ shellT c n n' ∧ 2 ^ D ≤ shellT c n n' ∧ c + 1 ≤ shellT c n n' := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hnn : 1 ≤ n + n' := hm.trans hmn
  have h1 : n + n' ≤ shellT c n n' := by
    unfold shellT
    calc n + n' = (n + n') * 1 * 1 := by ring
      _ ≤ (n + n') * 2 ^ n * (c + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2n) (by omega)
  have h2 : 2 ^ D ≤ shellT c n n' := by
    unfold shellT
    calc 2 ^ D ≤ 1 * 2 ^ n * 1 := by
          rw [one_mul, mul_one]; exact Nat.pow_le_pow_right (by norm_num) hD
      _ ≤ (n + n') * 2 ^ n * (c + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hnn) (by omega)
  have h3 : c + 1 ≤ shellT c n n' := by
    unfold shellT
    calc c + 1 = 1 * 1 * (c + 1) := by ring
      _ ≤ (n + n') * 2 ^ n * (c + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnn h2n)
  exact ⟨hmn.trans h1, by omega, h2, h3⟩

/-- **The block bounds at the uniform height**: for a block of rank `1 ≤ D ≤ n` in dimension
`1 ≤ m ≤ n + n'` with input heights at most `lipCallHt c n n' b₀`, the bounds of the points, the
squared radii, the integral bases of the spans, the cuts and the restarts of
`Cost/BlockHeights.lean` are at most `shellHt c n n' b₀`. -/
theorem block_hts_le_shellHt {c n n' b₀ D m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + n') (hD : 1 ≤ D)
    (hDn : D ≤ n) :
    blockPtHt m D (lipCallHt c n n' b₀) ≤ shellHt c n n' b₀ ∧
      m * m * (3 * blockPtHt m D (lipCallHt c n n' b₀) + 1) + 2 ≤ shellHt c n n' b₀ ∧
      blockSpanHt m D (lipCallHt c n n' b₀) ≤ shellHt c n n' b₀ ∧
      blockCutHt c m D (lipCallHt c n n' b₀) ≤ shellHt c n n' b₀ ∧
      restartHt c m D (lipCallHt c n n' b₀) ≤ shellHt c n n' b₀ := by
  obtain ⟨hmt, hDt, h2t, hct⟩ := shellT_bounds (c := c) hm hmn hDn
  set t := shellT c n n' with htdef
  set U := lipCallHt c n n' b₀ with hU
  have ht : 1 ≤ t := hm.trans hmt
  obtain ⟨f₁, f₂⟩ := finiteHt_le_pow hm hD hmt hDt U
  have f₃ := blockSpanHt_le_pow hm hD hmt hDt h2t U
  have f₄ := blockCutHt_le_pow hm hD hmt hDt h2t hct U
  have f₅ := restartHt_le_pow hm hD hmt hDt h2t hct U
  have e : shellHt c n n' b₀ = 2 ^ 54 * t ^ 82 * (U + 1) := rfl
  have p₁ : 408012 * t ^ 27 * (U + 1) ≤ 2 ^ 54 * t ^ 82 * (U + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right ht (by norm_num)))
  have p₂ : 2 ^ 37 * t ^ 48 * (U + 1) ≤ 2 ^ 54 * t ^ 82 * (U + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      (Nat.pow_le_pow_right ht (by norm_num)))
  rw [e]
  exact ⟨f₁, f₂, f₃.trans p₁, f₄.trans p₂, f₅⟩

/-- `b₀ ≤ shellHt c n n' b₀` when there is a coordinate. -/
theorem le_shellHt {c n n' b₀ : ℕ} (hnn : 1 ≤ n + n') : b₀ ≤ shellHt c n n' b₀ := by
  have h1 := le_lipCallHt (c := c) (b₀ := b₀) hnn
  have h2 : 1 ≤ 2 ^ 54 * shellT c n n' ^ 82 := by
    obtain ⟨h, -, -, -⟩ := shellT_bounds (c := c) (n := n) (n' := n') (D := 0) hnn le_rfl
      (Nat.zero_le n)
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (hnn.trans h))
  unfold shellHt
  calc b₀ ≤ lipCallHt c n n' b₀ + 1 := by omega
    _ ≤ 2 ^ 54 * shellT c n n' ^ 82 * (lipCallHt c n n' b₀ + 1) := Nat.le_mul_of_pos_left _ h2

/-- `lipCallHt c n n' b₀ ≤ answerHt c n n' b₀`. -/
theorem lipCallHt_le_answerHt {c n n' b₀ : ℕ} (hnn : 1 ≤ n + n') :
    lipCallHt c n n' b₀ ≤ answerHt c n n' b₀ := by
  have h : 1 ≤ 2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos hnn (Nat.two_pow_pos _)))
  unfold answerHt
  calc lipCallHt c n n' b₀ ≤ lipCallHt c n n' b₀ + 1 := Nat.le_succ _
    _ ≤ _ := Nat.le_mul_of_pos_left _ h

/-- `2 ≤ answerHt c n n' b₀` when there is a coordinate. -/
theorem two_le_answerHt {c n n' b₀ : ℕ} (hnn : 1 ≤ n + n') : 2 ≤ answerHt c n n' b₀ := by
  have h : 1 ≤ ((n + n') * 2 ^ n) ^ 32 * (lipCallHt c n n' b₀ + 1) :=
    Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hnn (Nat.two_pow_pos _))) (Nat.succ_pos _)
  unfold answerHt
  rw [mul_assoc]
  omega

/-- `x ≤ 2^x`. -/
theorem le_two_pow_self (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

/-- **The uniform height in single-exponential form**:
`shellHt c n n' b₀ + 1 ≤ 2^{2300 (n + n' + c + 1)} (b₀ + 1)`. -/
theorem shellHt_add_one_le (c n n' b₀ : ℕ) :
    shellHt c n n' b₀ + 1 ≤ 2 ^ (2300 * (n + n' + c + 1)) * (b₀ + 1) := by
  set U := lipCallHt c n n' b₀ with hU
  have hU1 : U + 1 ≤ 2 ^ (2000 * (n + n' + c + 1)) * (b₀ + 1) := lipCallHt_add_one_le c n n' b₀
  have hT : shellT c n n' ≤ 2 ^ (2 * n + n' + c) := by
    unfold shellT
    have h1 : n + n' ≤ 2 ^ (n + n') := le_two_pow_self _
    have h2 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    calc (n + n') * 2 ^ n * (c + 1) ≤ 2 ^ (n + n') * 2 ^ n * 2 ^ c := by gcongr
      _ = 2 ^ (2 * n + n' + c) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hT82 : shellT c n n' ^ 82 ≤ 2 ^ (82 * (2 * n + n' + c)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left hT 82
  have h1 : shellHt c n n' b₀ ≤
      2 ^ 54 * 2 ^ (82 * (2 * n + n' + c)) * (2 ^ (2000 * (n + n' + c + 1)) * (b₀ + 1)) := by
    unfold shellHt
    rw [← hU]
    gcongr
  have h2 : 2 ^ 54 * 2 ^ (82 * (2 * n + n' + c)) * (2 ^ (2000 * (n + n' + c + 1)) * (b₀ + 1)) =
      2 ^ (54 + 82 * (2 * n + n' + c) + 2000 * (n + n' + c + 1)) * (b₀ + 1) := by
    rw [pow_add, pow_add]
    generalize 2 ^ (2000 * (n + n' + c + 1)) = K
    generalize 2 ^ (82 * (2 * n + n' + c)) = M
    ring
  have key : ∀ e : ℕ, 2 ^ e * (b₀ + 1) + 1 ≤ 2 ^ (e + 1) * (b₀ + 1) := fun e => by
    rw [pow_succ]
    have : 1 ≤ 2 ^ e * (b₀ + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    nlinarith
  have h3 := key (54 + 82 * (2 * n + n' + c) + 2000 * (n + n' + c + 1))
  have h4 : 2 ^ (54 + 82 * (2 * n + n' + c) + 2000 * (n + n' + c + 1) + 1) ≤
      2 ^ (2300 * (n + n' + c + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc shellHt c n n' b₀ + 1 ≤ _ := by rw [h2] at h1; omega
    _ ≤ _ := h3
    _ ≤ 2 ^ (2300 * (n + n' + c + 1)) * (b₀ + 1) := Nat.mul_le_mul_right _ h4

end Heights

/-! ### The base cases of Step 1 -/

section Base

/-- The bound `2^{2 g(D)}` on the number of points in the base cases of Step 1
(`g = largeShellCutoff`). -/
def baseA (D : ℕ) : ℕ := 2 ^ (2 * largeShellCutoff D)

/-- A small window bounds the number of points: `window A < L → A < 2^{2 L}`. -/
theorem lt_two_pow_of_window_lt {A L : ℕ} (h : window A < L) : A < 2 ^ (2 * L) := by
  unfold window at h
  have h1 : Nat.log 2 A < 2 ^ (Nat.log 2 (Nat.log 2 A) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : Nat.log 2 A + 1 ≤ 2 * L := by
    rw [pow_succ] at h1
    omega
  calc A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
    _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) h2

/-- `largeShellCutoff` is monotone. -/
theorem largeShellCutoff_mono {D D' : ℕ} (h : D ≤ D') :
    largeShellCutoff D ≤ largeShellCutoff D' := by
  unfold largeShellCutoff
  exact max_le_max le_rfl (Nat.pow_le_pow_left (Nat.clog_mono_right _ (by omega)) 3)

/-- `baseA` is monotone. -/
theorem baseA_mono {D D' : ℕ} (h : D ≤ D') : baseA D ≤ baseA D' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 (largeShellCutoff_mono h))

variable {n n' : ℕ}

/-- `selectBranchF` returns no base case. -/
theorem selectBranchF_ne_base {d : ℕ} {W : List (Vec n)} {W' : List (Vec n')} :
    ¬(selectBranchF d W W' = .trivial ∨ selectBranchF d W W' = .gramGraph) := by
  unfold selectBranchF
  split_ifs <;> simp

/-- **The size of the base cases of Step 1**: if Steps 1–2 select a base case (`trivial`, at most
one point, or `gramGraph`, a small window `window |X| < g(D)`), then `|X| < baseA D`. -/
theorem length_lt_baseA_of_branchF {F : ShrunkSubspaceOracle} {H : HermiteOracle} {D : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)}
    {X' : List (Vec n')} {rho2 rho2' : ℚ}
    (h : branchF F H D G G' X X' rho2 rho2' = .trivial ∨
      branchF F H D G G' X X' rho2 rho2' = .gramGraph) :
    X.length < baseA D := by
  unfold baseA
  have h8 : 8 ≤ largeShellCutoff D := le_max_left _ _
  have h16 : 2 ≤ 2 ^ (2 * largeShellCutoff D) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * largeShellCutoff D) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold branchF at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · simp at h
  · omega
  · simp at h
  · simp at h
  · exact lt_two_pow_of_window_lt h5
  · simp at h
  · exact absurd h selectBranchF_ne_base

end Base

/-! ### The executed shell requests -/

/-- **The facts about a shell request** `Shell_D(X, X')` at the uniform height `H` used by the
bounds of the shell transitions: block rank `1 ≤ D ≤ min n n'`, at most `blockA D` points per side,
and heights at most `H` for the entries of `G`, `G'`, the points, the squared radii, the integral
bases `spanBasis` of `ℤX`, `ℤX'` (at most `D` vectors) and the cuts `starCutF` of Step 2 (at most
`D` vectors). -/
structure ShellReqFacts {n n' : ℕ} (HO : HermiteOracle) (SO : ShrunkSubspaceOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (H D : ℕ) (X : List (Vec n))
    (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) : Prop where
  /-- The block rank is positive. -/
  one_le : 1 ≤ D
  /-- The block rank is at most `n`. -/
  le_left : D ≤ n
  /-- The block rank is at most `n'`. -/
  le_right : D ≤ n'
  /-- At most `blockA D` source points. -/
  length_le : X.length ≤ blockA D
  /-- At most `blockA D` target points. -/
  length_le' : X'.length ≤ blockA D
  /-- The entries of `G`. -/
  htG : ∀ i j, ht (G i j) ≤ H
  /-- The entries of `G'`. -/
  htG' : ∀ i j, ht (G' i j) ≤ H
  /-- The source points. -/
  htX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H
  /-- The target points. -/
  htX' : ∀ x ∈ X', ∀ k, ht (x k) ≤ H
  /-- The source squared radius. -/
  htρ : ht ρ ≤ H
  /-- The target squared radius. -/
  htρ' : ht ρ' ≤ H
  /-- The integral basis of `ℤX` has at most `D` vectors. -/
  span_length : (spanBasis HO X).length ≤ D
  /-- The integral basis of `ℤX'` has at most `D` vectors. -/
  span_length' : (spanBasis HO X').length ≤ D
  /-- The entries of the integral basis of `ℤX`. -/
  htSpan : ∀ v ∈ spanBasis HO X, ∀ k, ht (v k) ≤ H
  /-- The entries of the integral basis of `ℤX'`. -/
  htSpan' : ∀ v ∈ spanBasis HO X', ∀ k, ht (v k) ≤ H
  /-- The source cut has at most `D` vectors. -/
  cut_length : (starCutF SO HO G X ρ).length ≤ D
  /-- The target cut has at most `D` vectors. -/
  cut_length' : (starCutF SO HO G' X' ρ').length ≤ D
  /-- The entries of the source cut. -/
  htCut : ∀ v ∈ starCutF SO HO G X ρ, ∀ k, ht (v k) ≤ H
  /-- The entries of the target cut. -/
  htCut' : ∀ v ∈ starCutF SO HO G' X' ρ', ∀ k, ht (v k) ≤ H

section Requests

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Lemma 20 for the finite calls of `lipF`, uniform form**: a finite call `(D, X, ρ, X', ρ')` of
the block of a reached lattice call `L(ℤB, ℤB')` of the executed recursion of `lipF` (for positive
definite `G`, `G'` with entries of height at most `b₀ ≥ 2`) meets `ShellReqFacts` at the height
`shellHt c n n' b₀`, `c` the constant of [FSG23]. -/
theorem shellReqFacts_of_reached (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {d : ℕ} {B : List (Vec n)}
    {B' : List (Vec n')}
    (hex : ExecLattice PF MO (WordRAM.LatticeCoW.hermiteOf O) VO SO G G' (inputBasisF n)
      (inputBasisF n') d B B') {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hfin : BlockFinite PF (WordRAM.LatticeCoW.hermiteOf O) VO SO G G' B B' D X ρ X' ρ') :
    ShellReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G' (shellHt SO.c n n' b₀) D X ρ X' ρ' := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨hB, hB', hBn, hBn', hBU, hBU'⟩ :=
    latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex
  have hlen := hfin.length_eq
  have hB1 := hfin.one_le_length
  have hn : 1 ≤ n := hB1.trans hBn
  have hn' : 1 ≤ n' := (hB1.trans_eq hlen).trans hBn'
  have hGU : ∀ i j, ht (G i j) ≤ lipCallHt SO.c n n' b₀ := fun i j =>
    (hGH i j).trans (le_lipCallHt (by omega))
  have hGU' : ∀ i j, ht (G' i j) ≤ lipCallHt SO.c n n' b₀ := fun i j =>
    (hGH' i j).trans (le_lipCallHt (by omega))
  obtain ⟨hDB, hXlen, hX'len, hXH, hX'H, hρH, hρ'H⟩ :=
    hfin.ht_le hQ hQ hb hb' hbQ hbQ' hbli hbli' hB hB' hGU hBU hGU' hBU'
  obtain ⟨hX, hX', -, -, -⟩ := hfin.isBlockPts hQ hQ hb hb' hbQ hbQ' hbli hbli'
  obtain ⟨-, -, hSpH, hSpL, -⟩ := hX.restart_facts (SquareHNFOracle.toHNFOracle O) hQ hb hbQ
    hbli hB hGU hBU hn hB1
  obtain ⟨-, -, hSpH', hSpL', -⟩ := hX'.restart_facts (SquareHNFOracle.toHNFOracle O) hQ hb'
    hbQ' hbli' hB' hGU' hBU' hn' (hB1.trans_eq hlen)
  obtain ⟨hCutH, hCutL⟩ := hX.starCutF_facts (SquareHNFOracle.toHNFOracle O) SO hQ hb hbQ hbli hB
    hGU hBU hn hB1 ρ
  obtain ⟨hCutH', hCutL'⟩ := hX'.starCutF_facts (SquareHNFOracle.toHNFOracle O) SO hQ hb' hbQ'
    hbli' hB' hGU' hBU' hn' (hB1.trans_eq hlen) ρ'
  obtain ⟨e₁, e₂, e₃, e₄, -⟩ := block_hts_le_shellHt (c := SO.c) (n := n) (n' := n') (b₀ := b₀)
    (m := n) hn (by omega) hB1 hBn
  obtain ⟨e₁', e₂', e₃', e₄', -⟩ := block_hts_le_shellHt (c := SO.c) (n := n) (n' := n')
    (b₀ := b₀) (m := n') hn' (by omega) hB1 hBn
  rw [← hlen] at hX'len hX'H hρ'H hSpH' hSpL' hCutH' hCutL'
  have hUH : lipCallHt SO.c n n' b₀ ≤ shellHt SO.c n n' b₀ :=
    (le_blockPtHt n B.length _).trans e₁
  subst hDB
  exact {
    one_le := hB1
    le_left := hBn
    le_right := hlen.le.trans hBn'
    length_le := hXlen
    length_le' := hX'len
    htG := fun i j => (hGU i j).trans hUH
    htG' := fun i j => (hGU' i j).trans hUH
    htX := fun x hx k => (hXH x hx k).trans e₁
    htX' := fun x hx k => (hX'H x hx k).trans e₁'
    htρ := hρH.trans e₂
    htρ' := hρ'H.trans e₂'
    span_length := hSpL
    span_length' := hSpL'
    htSpan := fun v hv k => (hSpH v hv k).trans e₃
    htSpan' := fun v hv k => (hSpH' v hv k).trans e₃'
    cut_length := hCutL
    cut_length' := hCutL'
    htCut := fun v hv k => (hCutH v hv k).trans e₄
    htCut' := fun v hv k => (hCutH' v hv k).trans e₄' }

/-- **Every executed shell call of `lipF` meets `ShellReqFacts`** at `shellHt c n n' b₀`. -/
theorem shellReqFacts_of_lipExecCall (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k D : ℕ} {X : List (Vec n)}
    {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k
      (.shell D X ρ X' ρ')) :
    ShellReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G' (shellHt SO.c n n' b₀) D X ρ X' ρ' := by
  obtain ⟨d, B, B', hex, hfin⟩ := ReachedReq.of_lipExecCall PF BS MO _ VO GO SO G G' h
  exact shellReqFacts_of_reached hG hG' h2 hGH hGH' hex hfin

/-- **Every started shell request of `lipF` meets `ShellReqFacts`** at `shellHt c n n' b₀`. -/
theorem shellReqFacts_of_lipExecStart (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {D : ℕ} {X : List (Vec n)}
    {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : LipExecStart PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G'
      (.shell D X ρ X' ρ')) :
    ShellReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G' (shellHt SO.c n n' b₀) D X ρ X' ρ' :=
  let ⟨_, hc⟩ := h
  shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc

end Requests

/-! ### The suspended shell steps -/

section Suspended

variable {n n' : ℕ} (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
  (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- A run with no fuel left has no suspension. -/
theorem suspensions_zero {σ : Type} (resume : σ → Ans n n' → Yield σ n n')
    (f : Req n n' → Ans n n') (y : Yield σ n n') : Yield.suspensions resume f 0 y = [] := by
  cases y <;> rfl

/-- **The resume transitions of `lipF` in a suspended shell step**: a resume triple
`(r'', Sum.inr st, a)` comes from an executed shell call `Shell_D(X, X')` with fuel `k' + 1`;
`(r'', st)` is a suspension of its shell coroutine `shellCo` with the requests answered by
`latticeF … k'`, `shellF … k'`; all the requests issued by that coroutine are executed calls with
fuel `k'` (in particular `r''`), and `a` is the answer to `r''`. -/
theorem shell_of_lipExecResume_inr {r'' : Req n n'}
    {st : Step3CoState n n' ⊕ (step4Co BS PF MO HO G G').σ ⊕ (step5Co PF MO HO G G').σ}
    {a : Ans n n'} (h : LipExecResume PF BS MO HO VO GO SO G G' r'' (Sum.inr st) a) :
    ∃ k' D X ρ X' ρ', LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ') ∧
      (r'', st) ∈ Yield.suspensions
        (shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')).resume
        (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
        (shellCoBound HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') (D, X, ρ, X', ρ'))
        ((shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')).start
          (D, X, ρ, X', ρ')) ∧
      (∀ p ∈ Yield.suspensions
          (shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')).resume
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
          (shellCoBound HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') (D, X, ρ, X', ρ'))
          ((shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')).start
            (D, X, ρ, X', ρ')),
        LipExecCall PF BS MO HO VO GO SO G G' k' p.1) ∧
      a = Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
        (shellF PF BS MO HO VO GO SO G G' k') r'' := by
  obtain ⟨k', r', hc, -, -, hs, ha⟩ := lipExecResume_reached PF BS MO HO VO GO SO G G' h
  cases r' with
  | lattice B B' =>
    rw [execSuspensions_lipMachine_lattice] at hs
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hs
    cases (Prod.mk.inj he).2
  | shell D X ρ X' ρ' =>
    have hs' := hs
    rw [execSuspensions_lipMachine_shell] at hs'
    obtain ⟨⟨r₀, s₀⟩, hm, he⟩ := List.mem_map.1 hs'
    simp only [Prod.map, id] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨k', D, X, ρ, X', ρ', hc, hm, fun p hp => ?_, ha⟩
    refine Machine.ExecCall.child hc ((Machine.mem_execCalls_iff _ _ _ k' _ p.1).2
      ⟨Sum.inr p.2, ?_⟩)
    rw [execSuspensions_lipMachine_shell]
    exact List.mem_map.2 ⟨p, hp, rfl⟩

/-- **The resume transitions of `lipF` in a suspended Step 3** (Eq. (13)): a resume triple
`(r'', Sum.inr (Sum.inl s), a)` comes from an executed shell call `Shell_D(X, X')` with fuel
`k' + 1` in the branch `cut3 W W'` of Steps 1–2; `r''` is an executed call with fuel `k'` and `a`
its answer; and either `s = first X X' W W'` waits for the section lattices
`L(ℤX ∩ ⟨W⟩, ℤX' ∩ ⟨W'⟩)` (`r''`), or `s = second C₁ X X'` waits for the projection lattices
`L(π_{W⊥} ℤX, π_{W'⊥} ℤX')` (`r''`), where `C₁` is the answer of the section lattices, an executed
call with fuel `k'`. -/
theorem step3_of_lipExecResume {r'' : Req n n'} {s : Step3CoState n n'} {a : Ans n n'}
    (h : LipExecResume PF BS MO HO VO GO SO G G' r'' (Sum.inr (Sum.inl s)) a) :
    ∃ k' D X ρ X' ρ' W W', LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ') ∧
      branchF SO HO D G G' X X' ρ ρ' = .cut3 W W' ∧
      LipExecCall PF BS MO HO VO GO SO G G' k' r'' ∧
      a = Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
        (shellF PF BS MO HO VO GO SO G G' k') r'' ∧
      ((s = .first X X' W W' ∧ r'' = .lattice (sectionBasis HO G (spanBasis HO X) W)
          (sectionBasis HO G' (spanBasis HO X') W')) ∨
        ∃ C₁, s = .second C₁ X X' ∧
          r'' = .lattice (projBasis HO G (spanBasis HO X) W)
            (projBasis HO G' (spanBasis HO X') W') ∧
          LipExecCall PF BS MO HO VO GO SO G G' k'
            (.lattice (sectionBasis HO G (spanBasis HO X) W)
              (sectionBasis HO G' (spanBasis HO X') W')) ∧
          latticeF PF BS MO HO VO GO SO G G' k' (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W') = some C₁) := by
  obtain ⟨k', D, X, ρ, X', ρ', hc, hm, hall, ha⟩ :=
    shell_of_lipExecResume_inr PF BS MO HO VO GO SO G G' h
  have hchild : LipExecCall PF BS MO HO VO GO SO G G' k' r'' := hall _ hm
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k')
    with hf
  change (r'', Sum.inl s) ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')) f
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ')
    at hm
  change ∀ p ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')) f
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ'),
      LipExecCall PF BS MO HO VO GO SO G G' k' p.1 at hall
  rcases hbr : branchF SO HO D G G' X X' ρ ρ' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
  · simp [shellCoStart, hbr] at hm
  · simp [shellCoStart, hbr] at hm
  · simp [shellCoStart, hbr] at hm
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield Sum.inl (step3CoStart HO G G' X X' W W') := by
      simp only [shellCoStart, hbr]
    have eb :
        shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ' = 2 := by
      simp only [shellCoBoundAt, hbr]
    have hmap : ∀ k (y : Yield (Step3CoState n n') n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield Sum.inl y) =
        (Yield.suspensions (step3CoResume PF HO G G') f k y).map (Prod.map id Sum.inl) :=
      fun k y => Machine.suspensions_mapYield (resume := step3CoResume PF HO G G')
        (g := Sum.inl) (fun _ _ => rfl) f k y
    rw [e, eb, hmap] at hm hall
    rw [step3CoStart, Yield.suspensions_succ_call] at hm hall
    obtain ⟨⟨r₀, s₀⟩, hm', he⟩ := List.mem_map.1 hm
    simp only [Prod.map, id] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases List.mem_cons.1 hm' with he | hm''
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr, hchild, ha, Or.inl ⟨rfl, rfl⟩⟩
    · have hsec : LipExecCall PF BS MO HO VO GO SO G G' k'
          (.lattice (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W')) :=
        hall _ (List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
      rcases h₁ : latticeF PF BS MO HO VO GO SO G G' k' (sectionBasis HO G (spanBasis HO X) W)
          (sectionBasis HO G' (spanBasis HO X') W') with _ | C₁
      · have e₁ : f (.lattice (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W')) = none := h₁
        rw [e₁] at hm''
        simp [step3CoResume] at hm''
      · have e₁ : f (.lattice (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W')) = some C₁ := h₁
        rw [e₁] at hm''
        simp only [step3CoResume, Yield.suspensions_succ_call, suspensions_zero,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm''
        obtain ⟨rfl, rfl⟩ := hm''
        exact ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr, hchild, ha,
          Or.inr ⟨C₁, rfl, rfl, hsec, h₁⟩⟩
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inl s))
          ((step4Co BS PF MO HO G G').start (D, X, X', W, W')) := by
      simp only [shellCoStart, hbr]
    have hmap : ∀ k (y : Yield (step4Co BS PF MO HO G G').σ n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield (fun s => Sum.inr (Sum.inl s)) y) =
        (Yield.suspensions (step4Co BS PF MO HO G G').resume f k y).map
          (Prod.map id fun s => Sum.inr (Sum.inl s)) :=
      fun k y => Machine.suspensions_mapYield (resume := (step4Co BS PF MO HO G G').resume)
        (g := fun s => Sum.inr (Sum.inl s)) (fun _ _ => rfl) f k y
    rw [e, hmap] at hm
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hm
    cases (Prod.mk.inj he).2
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inr s))
          ((step5Co PF MO HO G G').start (D, X, X', ρ, ρ')) := by
      simp only [shellCoStart, hbr]
    have hmap : ∀ k (y : Yield (step5Co PF MO HO G G').σ n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield (fun s => Sum.inr (Sum.inr s)) y) =
        (Yield.suspensions (step5Co PF MO HO G G').resume f k y).map
          (Prod.map id fun s => Sum.inr (Sum.inr s)) :=
      fun k y => Machine.suspensions_mapYield (resume := (step5Co PF MO HO G G').resume)
        (g := fun s => Sum.inr (Sum.inr s)) (fun _ _ => rfl) f k y
    rw [e, hmap] at hm
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hm
    cases (Prod.mk.inj he).2

/-- **The resume transitions of `lipF` in a suspended Step 4**: a resume triple
`(r'', Sum.inr (Sum.inr (Sum.inl s)), a)` comes from an executed shell call `Shell_D(X, X')` with
fuel `k' + 1` in the branch `cut4 W W'` of Steps 1–2; `(r'', s)` is a suspension of the Step 4
coroutine `step4Co` started on the arguments `(D, X, X', W, W')` written by the shell step, with the
requests answered by `latticeF … k'`, `shellF … k'` (within `step4CoFuel` requests); all its
requests are executed calls with fuel `k'`, and `a` is the answer to `r''`. These are the
transitions at which the hypothesis on `T4.resumeTime` is needed. -/
theorem step4_of_lipExecResume {r'' : Req n n'} {s : (step4Co BS PF MO HO G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO HO VO GO SO G G' r'' (Sum.inr (Sum.inr (Sum.inl s))) a) :
    ∃ k' D X ρ X' ρ' W W', LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ') ∧
      branchF SO HO D G G' X X' ρ ρ' = .cut4 W W' ∧
      (r'', s) ∈ Yield.suspensions (step4Co BS PF MO HO G G').resume
        (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
        (step4CoFuel HO G G' (D, X, X', W, W'))
        ((step4Co BS PF MO HO G G').start (D, X, X', W, W')) ∧
      (∀ p ∈ Yield.suspensions (step4Co BS PF MO HO G G').resume
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
          (step4CoFuel HO G G' (D, X, X', W, W'))
          ((step4Co BS PF MO HO G G').start (D, X, X', W, W')),
        LipExecCall PF BS MO HO VO GO SO G G' k' p.1) ∧
      a = Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
        (shellF PF BS MO HO VO GO SO G G' k') r'' := by
  obtain ⟨k', D, X, ρ, X', ρ', hc, hm, hall, ha⟩ :=
    shell_of_lipExecResume_inr PF BS MO HO VO GO SO G G' h
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k')
    with hf
  change (r'', Sum.inr (Sum.inl s)) ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')) f
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ')
    at hm
  change ∀ p ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')) f
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ'),
      LipExecCall PF BS MO HO VO GO SO G G' k' p.1 at hall
  rcases hbr : branchF SO HO D G G' X X' ρ ρ' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
  · simp [shellCoStart, hbr] at hm
  · simp [shellCoStart, hbr] at hm
  · simp [shellCoStart, hbr] at hm
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield Sum.inl (step3CoStart HO G G' X X' W W') := by
      simp only [shellCoStart, hbr]
    have hmap : ∀ k (y : Yield (Step3CoState n n') n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield Sum.inl y) =
        (Yield.suspensions (step3CoResume PF HO G G') f k y).map (Prod.map id Sum.inl) :=
      fun k y => Machine.suspensions_mapYield (resume := step3CoResume PF HO G G')
        (g := Sum.inl) (fun _ _ => rfl) f k y
    rw [e, hmap] at hm
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hm
    cases (Prod.mk.inj he).2
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inl s))
          ((step4Co BS PF MO HO G G').start (D, X, X', W, W')) := by
      simp only [shellCoStart, hbr]
    have eb : shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ' =
        step4CoFuel HO G G' (D, X, X', W, W') := by
      simp only [shellCoBoundAt, hbr]
    have hmap : ∀ k (y : Yield (step4Co BS PF MO HO G G').σ n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield (fun s => Sum.inr (Sum.inl s)) y) =
        (Yield.suspensions (step4Co BS PF MO HO G G').resume f k y).map
          (Prod.map id fun s => Sum.inr (Sum.inl s)) :=
      fun k y => Machine.suspensions_mapYield (resume := (step4Co BS PF MO HO G G').resume)
        (g := fun s => Sum.inr (Sum.inl s)) (fun _ _ => rfl) f k y
    rw [e, eb, hmap] at hm hall
    obtain ⟨⟨r₀, s₀⟩, hm', he⟩ := List.mem_map.1 hm
    simp only [Prod.map, id] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr, hm',
      fun p hp => hall _ (List.mem_map.2 ⟨p, hp, rfl⟩), ha⟩
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inr s))
          ((step5Co PF MO HO G G').start (D, X, X', ρ, ρ')) := by
      simp only [shellCoStart, hbr]
    have hmap : ∀ k (y : Yield (step5Co PF MO HO G G').σ n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield (fun s => Sum.inr (Sum.inr s)) y) =
        (Yield.suspensions (step5Co PF MO HO G G').resume f k y).map
          (Prod.map id fun s => Sum.inr (Sum.inr s)) :=
      fun k y => Machine.suspensions_mapYield (resume := (step5Co PF MO HO G G').resume)
        (g := fun s => Sum.inr (Sum.inr s)) (fun _ _ => rfl) f k y
    rw [e, hmap] at hm
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hm
    cases (Prod.mk.inj he).2

/-- **The resume transitions of `lipF` in a suspended Step 5**: a resume triple
`(r'', Sum.inr (Sum.inr (Sum.inr s)), a)` comes from an executed shell call `Shell_D(X, X')` with
fuel `k' + 1` in the branch `stars` of Steps 1–2; `(r'', s)` is a suspension of the Step 5
coroutine `step5Co` started on `(D, X, X', ρ, ρ')` with the requests answered by `latticeF … k'`,
`shellF … k'` (within `step5CoFuel` requests); all its requests are executed calls with fuel `k'`,
and `a` is the answer to `r''`. These are the transitions at which the hypothesis on
`T5.resumeTime` is needed. -/
theorem step5_of_lipExecResume {r'' : Req n n'} {s : (step5Co PF MO HO G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO HO VO GO SO G G' r'' (Sum.inr (Sum.inr (Sum.inr s))) a) :
    ∃ k' D X ρ X' ρ', LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ') ∧
      branchF SO HO D G G' X X' ρ ρ' = .stars ∧
      (r'', s) ∈ Yield.suspensions (step5Co PF MO HO G G').resume
        (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
        (step5CoFuel G G' (D, X, X', ρ, ρ')) ((step5Co PF MO HO G G').start (D, X, X', ρ, ρ')) ∧
      (∀ p ∈ Yield.suspensions (step5Co PF MO HO G G').resume
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
          (step5CoFuel G G' (D, X, X', ρ, ρ')) ((step5Co PF MO HO G G').start (D, X, X', ρ, ρ')),
        LipExecCall PF BS MO HO VO GO SO G G' k' p.1) ∧
      a = Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
        (shellF PF BS MO HO VO GO SO G G' k') r'' := by
  obtain ⟨k', D, X, ρ, X', ρ', hc, hm, hall, ha⟩ :=
    shell_of_lipExecResume_inr PF BS MO HO VO GO SO G G' h
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k')
    with hf
  change (r'', Sum.inr (Sum.inr s)) ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')) f
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ')
    at hm
  change ∀ p ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')) f
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ'),
      LipExecCall PF BS MO HO VO GO SO G G' k' p.1 at hall
  rcases hbr : branchF SO HO D G G' X X' ρ ρ' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
  · simp [shellCoStart, hbr] at hm
  · simp [shellCoStart, hbr] at hm
  · simp [shellCoStart, hbr] at hm
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield Sum.inl (step3CoStart HO G G' X X' W W') := by
      simp only [shellCoStart, hbr]
    have hmap : ∀ k (y : Yield (Step3CoState n n') n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield Sum.inl y) =
        (Yield.suspensions (step3CoResume PF HO G G') f k y).map (Prod.map id Sum.inl) :=
      fun k y => Machine.suspensions_mapYield (resume := step3CoResume PF HO G G')
        (g := Sum.inl) (fun _ _ => rfl) f k y
    rw [e, hmap] at hm
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hm
    cases (Prod.mk.inj he).2
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inl s))
          ((step4Co BS PF MO HO G G').start (D, X, X', W, W')) := by
      simp only [shellCoStart, hbr]
    have hmap : ∀ k (y : Yield (step4Co BS PF MO HO G G').σ n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield (fun s => Sum.inr (Sum.inl s)) y) =
        (Yield.suspensions (step4Co BS PF MO HO G G').resume f k y).map
          (Prod.map id fun s => Sum.inr (Sum.inl s)) :=
      fun k y => Machine.suspensions_mapYield (resume := (step4Co BS PF MO HO G G').resume)
        (g := fun s => Sum.inr (Sum.inl s)) (fun _ _ => rfl) f k y
    rw [e, hmap] at hm
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hm
    cases (Prod.mk.inj he).2
  · have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
        ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inr s))
          ((step5Co PF MO HO G G').start (D, X, X', ρ, ρ')) := by
      simp only [shellCoStart, hbr]
    have eb : shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ' =
        step5CoFuel G G' (D, X, X', ρ, ρ') := by
      simp only [shellCoBoundAt, hbr]
    have hmap : ∀ k (y : Yield (step5Co PF MO HO G G').σ n n'),
        Yield.suspensions (shellCoResume PF HO G G' (step4Co BS PF MO HO G G')
          (step5Co PF MO HO G G')) f k (Machine.mapYield (fun s => Sum.inr (Sum.inr s)) y) =
        (Yield.suspensions (step5Co PF MO HO G G').resume f k y).map
          (Prod.map id fun s => Sum.inr (Sum.inr s)) :=
      fun k y => Machine.suspensions_mapYield (resume := (step5Co PF MO HO G G').resume)
        (g := fun s => Sum.inr (Sum.inr s)) (fun _ _ => rfl) f k y
    rw [e, eb, hmap] at hm hall
    obtain ⟨⟨r₀, s₀⟩, hm', he⟩ := List.mem_map.1 hm
    simp only [Prod.map, id] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨k', D, X, ρ, X', ρ', hc, hbr, hm',
      fun p hp => hall _ (List.mem_map.2 ⟨p, hp, rfl⟩), ha⟩

end Suspended

/-! ### The configuration property along a block, and Eq. (34) in Step 5 -/

section Conf

variable {n n' : ℕ} {PF : PointFilter} {HO : HermiteOracle} {VO : VoronoiOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {B : List (Vec n)} {B' : List (Vec n')}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E} {b : Fin n → E}
  {b' : Fin n' → E}

/-- **The finite calls of a block are calls on configurations** (the standing hypotheses
`ShellCallInv` and the configuration property (5), `IsShellConfig`, when there are at least two
points): the shells of the chain are shortest shells (`execShellCall_of_mem_latticeStepCallsF`),
and the centered fibers of Step 4 and levels of Step 5 are centered sub-configurations
(`execChild_spec`). -/
theorem blockFinite_conf (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) {D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ} (h : BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ') :
    ShellCallInv b b' G G' X ρ X' ρ' ∧
      (2 ≤ (X.map (realize b)).toFinset.card →
        IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (ρ : ℝ))) := by
  induction h with
  | chain S hmem =>
    obtain ⟨h₁, h₂, -⟩ := execShellCall_of_mem_latticeStepCallsF HO VO hQ hQ' hb hb' hbQ hbQ'
      hbli hbli' S hB hB' hmem
    exact ⟨h₁, h₂⟩
  | @fiber L D X ρ X' ρ' W W' p h hbr hp ih =>
    obtain ⟨hinv, hconf⟩ := ih
    by_cases hne : fiberF G (smallSideF HO G X W) X p.1 = []
    · refine ⟨(BlockFinite.fiber L h hbr hp).shellCallInv hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB',
        fun h2 => absurd h2 ?_⟩
      have e : (step4SolverArgsF HO G G' X X' W W' p).1 = [] := by
        simp only [step4SolverArgsF, step4SolverArgsWithF, hne, centeredF, List.map_nil]
      rw [e]
      simp
    · exact execChild_spec (F := fiberF G (smallSideF HO G X W) X p.1)
        (F' := fiberF G' (smallSideF HO G' X' W') X' p.2) hQ hQ' hb hb' hbQ hbQ' hinv hconf
        (fun x hx => List.mem_of_mem_filter hx) (fun x hx => List.mem_of_mem_filter hx)
        (hinv.nodup.filter _) (hinv.nodup'.filter _) hne
  | @level D X ρ X' ρ' q h hbr hq ih =>
    obtain ⟨hinv, hconf⟩ := ih
    by_cases hne : levelF G X ρ q.2.2 ((greedyPivotsF G X ρ).getD q.1 0) = []
    · refine ⟨(BlockFinite.level h hbr hq).shellCallInv hQ hQ' hb hb' hbQ hbQ' hbli hbli' hB hB',
        fun h2 => absurd h2 ?_⟩
      have e : (step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).1 = [] := by
        simp only [step5SolverArgsF, hne, centeredF, List.map_nil]
      rw [e]
      simp
    · exact execChild_spec (F := levelF G X ρ q.2.2 ((greedyPivotsF G X ρ).getD q.1 0))
        (F' := levelF G' X' ρ' q.2.2 q.2.1) hQ hQ' hb hb' hbQ hbQ' hinv hconf
        (fun x hx => List.mem_of_mem_filter hx) (fun x hx => List.mem_of_mem_filter hx)
        (hinv.nodup.filter _) (hinv.nodup'.filter _) hne

end Conf

/-- **Eq. (34) at a Step 5 call** (the facts the bound of the tuple phase of Step 5 needs): in the
Step 5 branch (`branchF … = .stars`, i.e. `δ = 0` in a large window), the configuration has
`A = |X| ≥ 2` points, `|X'| = |X|`, dimension `d = |spanBasis HO X| ≤ D`, the large window
`g(D) ≤ window A`, and the `k = |greedyPivotsF G X ρ|` executed greedy pivots satisfy `k ≤ A`,
`k ⌊log₂ A⌋ ≤ 16 d` (`mul_log_le_greedyPivotsF`) and `A^k ≤ 2^{32 d}` (`pow_le_of_mul_log_le`), so
that `A^k ≤ 2^{32 D}` bounds the candidate tuples. -/
structure Step5PivotFacts {n n' : ℕ} (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) : Prop where
  /-- At least two points. -/
  two_le : 2 ≤ X.length
  /-- Equal cardinalities. -/
  length_eq : X'.length = X.length
  /-- The dimension `d` is at most the block rank. -/
  dim_le : (spanBasis HO X).length ≤ D
  /-- The large window. -/
  window_le : largeShellCutoff D ≤ window X.length
  /-- At most `A` pivots. -/
  pivots_le : (greedyPivotsF G X ρ).length ≤ X.length
  /-- Eq. (34): `k ⌊log₂ A⌋ ≤ 16 d`. -/
  mul_log_le : (greedyPivotsF G X ρ).length * Nat.log 2 X.length ≤ 16 * (spanBasis HO X).length
  /-- `A^k ≤ 2^{32 d}`. -/
  pow_le : X.length ^ (greedyPivotsF G X ρ).length ≤ 2 ^ (32 * (spanBasis HO X).length)

section Pivots

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The bases of the reached lattice calls of `lipF` are independent. -/
theorem execLattice_linearIndependent (hG : G.PosDef) (hG' : G'.PosDef) {d : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')}
    (hex : ExecLattice PF MO (WordRAM.LatticeCoW.hermiteOf O) VO SO G G' (inputBasisF n)
      (inputBasisF n') d B B') :
    LinearIndependent ℚ B.get ∧ LinearIndependent ℚ B'.get := by
  classical
  obtain ⟨hB, hB', -, -⟩ := hex.ht_le (SquareHNFOracle.toHNFOracle O)
    (isRationalForm_pairForm hG hG') (isRationalForm_pairForm hG hG') (inner_srcVec (n' := n') hG)
    (inner_tgtVec (n := n) hG') (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG')
    (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n')
    (b₀ := max 2 (max (htMat G) (htMat G')))
    (fun i j => (htMat_le_iff.1 le_rfl i j).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun i j => (htMat_le_iff.1 le_rfl i j).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun x hx j => (ht_mem_inputBasisF_le hx j).trans (le_max_left _ _))
    (fun x hx j => (ht_mem_inputBasisF_le hx j).trans (le_max_left _ _))
  exact ⟨hB, hB'⟩

/-- **Eq. (34) at the executed Step 5 calls of `lipF`**: every executed shell call
`Shell_D(X, X')` of the recursion of `lipF` (for positive definite `G`, `G'`) in the Step 5 branch
meets `Step5PivotFacts`. -/
theorem step5PivotFacts_of_lipExecCall (hG : G.PosDef) (hG' : G'.PosDef) {k D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) :
    Step5PivotFacts (WordRAM.LatticeCoW.hermiteOf O) G D X ρ X' := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨d, B, B', hex, hfin⟩ := ReachedReq.of_lipExecCall PF BS MO _ VO GO SO G G' h
  obtain ⟨hB, hB'⟩ := execLattice_linearIndependent hG hG' hex
  obtain ⟨hinv, hconf⟩ := blockFinite_conf hQ hQ hb hb' hbQ hbQ' hbli hbli' hB hB' hfin
  obtain ⟨-, hdim, -⟩ :=
    execCallOK_shell.1 (ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' h)
  have hne : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  have h1 := hp.one_lt_length
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X := List.exists_mem_of_length_pos (by omega)
  have hρ : Real.sqrt (ρ : ℝ) ^ 2 = ρ :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hinv.form_eq hx₀)
  have hcard : (X.map (realize (srcVec G n'))).toFinset.card = X.length :=
    card_toFinset_map hbli hinv.nodup
  have hX2 : 2 ≤ (X.map (realize (srcVec G n'))).toFinset.card := by
    rw [hcard]
    omega
  have hwin : largeShellCutoff D ≤ window (X.map (realize (srcVec G n'))).toFinset.card := by
    rw [hcard]
    exact hp.largeShellCutoff_le
  have hconf' := hconf hX2
  obtain ⟨-, hcut⟩ := (branchF_eq_stars_iff hb hbli hbli' hinv.nodup hinv.nodup' hρ hne).1 hbr
  have h0 : dichotomyMax (ratStar (X.map (realize (srcVec G n'))).toFinset (Real.sqrt (ρ : ℝ))) =
      0 := le_antisymm (not_lt.1 hcut) (dichotomyMax_nonneg _)
  have hklog := mul_log_le_greedyPivotsF (G := G) hb hbli hinv.nodup hρ hconf' hX2 hwin h0
  have hdimS := length_spanBasis_eq_finrank_span_toFinset (WordRAM.LatticeCoW.hermiteOf O) hbli X
  rw [hcard, ← hdimS] at hklog
  have hzsZ := greedyPivotsF_spec G X ρ
  have hzsX : ∀ z ∈ greedyPivotsF G X ρ, z ∈ X := fun z hz =>
    (mem_eligibleF.1 (hzsZ.2 z hz)).1
  exact ⟨by omega, hp.length_eq.symm, by rw [hdimS]; exact hdim, hp.largeShellCutoff_le,
    (hzsZ.1.subperm hzsX).length_le, hklog, pow_le_of_mul_log_le (by omega) hklog⟩

/-- **Eq. (34) at the executed Step 5 starts of `lipF`**: a started shell request in the Step 5
branch meets `Step5PivotFacts`. -/
theorem step5PivotFacts_of_lipExecStart (hG : G.PosDef) (hG' : G'.PosDef) {D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (h : LipExecStart PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G'
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) :
    Step5PivotFacts (WordRAM.LatticeCoW.hermiteOf O) G D X ρ X' :=
  let ⟨_, hc⟩ := h
  step5PivotFacts_of_lipExecCall hG hG' hc hbr

/-- **The suspended Step 5 transitions of `lipF`, with Eq. (34)**: `step5_of_lipExecResume`
together with `Step5PivotFacts` and `ShellReqFacts` (at `shellHt`) of the executed shell call
whose Step 5 coroutine is resumed. -/
theorem step5_of_lipExecResume_facts (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {r'' : Req n n'}
    {s : (step5Co PF MO (WordRAM.LatticeCoW.hermiteOf O) G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inr (Sum.inr s))) a) :
    ∃ k' D X ρ X' ρ', LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
        (.shell D X ρ X' ρ') ∧
      branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars ∧
      Step5PivotFacts (WordRAM.LatticeCoW.hermiteOf O) G D X ρ X' ∧
      ShellReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G' (shellHt SO.c n n' b₀) D X ρ X' ρ' ∧
      (r'', s) ∈ Yield.suspensions (step5Co PF MO (WordRAM.LatticeCoW.hermiteOf O) G G').resume
        (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
        (step5CoFuel G G' (D, X, X', ρ, ρ'))
        ((step5Co PF MO (WordRAM.LatticeCoW.hermiteOf O) G G').start (D, X, X', ρ, ρ')) ∧
      a = Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k') r'' := by
  obtain ⟨k', D, X, ρ, X', ρ', hc, hbr, hm, -, ha⟩ :=
    step5_of_lipExecResume PF BS MO _ VO GO SO G G' h
  exact ⟨k', D, X, ρ, X', ρ', hc, hbr, step5PivotFacts_of_lipExecCall hG hG' hc hbr,
    shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc, hm, ha⟩

/-- **The suspended Step 4 transitions of `lipF`, with the request facts**: `step4_of_lipExecResume`
together with `ShellReqFacts` (at `shellHt`) of the executed shell call whose Step 4 coroutine is
resumed, and the cuts `W = starCutF … X ρ`, `W' = starCutF … X' ρ'` of Step 2 (whose sizes and
heights `ShellReqFacts` bounds). -/
theorem step4_of_lipExecResume_facts (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {r'' : Req n n'}
    {s : (step4Co BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inr (Sum.inl s))) a) :
    ∃ k' D X ρ X' ρ' W W', LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G'
        (k' + 1) (.shell D X ρ X' ρ') ∧
      branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' ∧
      W = starCutF SO (WordRAM.LatticeCoW.hermiteOf O) G X ρ ∧
      W' = starCutF SO (WordRAM.LatticeCoW.hermiteOf O) G' X' ρ' ∧
      ShellReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G' (shellHt SO.c n n' b₀) D X ρ X' ρ' ∧
      (r'', s) ∈ Yield.suspensions (step4Co BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G').resume
        (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
        (step4CoFuel (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
        ((step4Co BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G').start (D, X, X', W, W')) ∧
      a = Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k') r'' := by
  obtain ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr, hm, -, ha⟩ :=
    step4_of_lipExecResume PF BS MO _ VO GO SO G G' h
  obtain ⟨hW, hW'⟩ := eq_starCutF_of_branchF_eq_cut4 hbr
  exact ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr, hW, hW',
    shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc, hm, ha⟩

end Pivots

/-! ### The end of Step 3 (Eq. (13)) -/

section Step3

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
  {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The lattice of the integral basis of `ℤX` is the lattice generated by the realized points. -/
theorem shellStep_latticeOf_spanBasis_eq_closure (H : HermiteOracle) (b : Fin n → E)
    (X : List (Vec n)) :
    latticeOf b (spanBasis H X) = AddSubgroup.closure ((X.map (realize b)).toFinset : Set E) := by
  rw [latticeOf_spanBasis, latticeOf]
  congr 1
  ext y
  simp

/-- **Eq. (13): the product of the two lattice answers of Step 3 is valid.** If Steps 1–2 select
Step 3 (`branchF … = .cut3 W W'`, for duplicate-free `X`, `X'` and `ρ² = rho2`) and the lattice
call `L` is correct on the section lattices `ℤX ∩ ⟨W⟩` and the projection lattices `π_{W⊥} ℤX`
(`LatticeCallSpec`) with answers `C₁`, `C₂`, then `C₁.prod C₂` is a valid compact coset
(`prod_spec_of_cut`: the sections lie in `⟨W⟩`, the projections in `⟨W⟩⊥`, and likewise in the
target). -/
theorem step3_prod_valid (SO : ShrunkSubspaceOracle) (H : HermiteOracle)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hQ' : IsRationalForm Q')
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')}
    (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2)
    {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF SO H D G G' X X' rho2 rho2' = .cut3 W W')
    (hL₁ : LatticeCallSpec G G' b b' L (sectionBasis H G (spanBasis H X) W)
      (sectionBasis H G' (spanBasis H X') W'))
    (hL₂ : LatticeCallSpec G G' b b' L (projBasis H G (spanBasis H X) W)
      (projBasis H G' (spanBasis H X') W'))
    {C₁ C₂ : CosetF n n'}
    (h₁ : L (sectionBasis H G (spanBasis H X) W) (sectionBasis H G' (spanBasis H X') W') =
      some C₁)
    (h₂ : L (projBasis H G (spanBasis H X) W) (projBasis H G' (spanBasis H X') W') = some C₂) :
    (C₁.prod C₂).Valid G G' := by
  have hne : branchF SO H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO H D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hrho : rho2 = rho2' := (branchTestsPass_of_branchF hne hnl).rho2_eq
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hrho]
  obtain ⟨hW, hW'⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inl hbr)
  have hK₁ : latticeSpan (cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
      (span ℝ (realize b '' {x | x ∈ W}))) = span ℝ (realize b '' {x | x ∈ W}) := by
    rw [hW]
    exact latticeSpan_cutLattice_realCut _ ρ
  have hK₁' : latticeSpan (cutLattice
      (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
      (span ℝ (realize b' '' {x | x ∈ W'}))) = span ℝ (realize b' '' {x | x ∈ W'}) := by
    rw [hW']
    exact latticeSpan_cutLattice_realCut _ ρ
  have hint : ∀ u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset,
      (span ℝ (realize b '' {x | x ∈ W})).map u.toLinearMap =
        span ℝ (realize b' '' {x | x ∈ W'}) := fun u hu => by
    rw [hW, hW']
    exact map_realCut hu ρ
  have e₁ : latticeOf b (sectionBasis H G (spanBasis H X) W) =
      cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
        (span ℝ (realize b '' {x | x ∈ W})) := by
    rw [latticeOf_sectionBasis H hQ hb hbQ hbli, shellStep_latticeOf_spanBasis_eq_closure]
  have e₁' : latticeOf b' (sectionBasis H G' (spanBasis H X') W') =
      cutLattice (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
        (span ℝ (realize b' '' {x | x ∈ W'})) := by
    rw [latticeOf_sectionBasis H hQ' hb' hbQ' hbli', shellStep_latticeOf_spanBasis_eq_closure]
  have e₂ : latticeOf b (projBasis H G (spanBasis H X) W) =
      projAway (span ℝ (realize b '' {x | x ∈ W}))
        (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)) := by
    rw [latticeOf_projBasis H hQ hb hbQ, shellStep_latticeOf_spanBasis_eq_closure]
  have e₂' : latticeOf b' (projBasis H G' (spanBasis H X') W') =
      projAway (span ℝ (realize b' '' {x | x ∈ W'}))
        (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E)) := by
    rw [latticeOf_projBasis H hQ' hb' hbQ', shellStep_latticeOf_spanBasis_eq_closure]
  obtain ⟨hv₁, hr₁⟩ := hL₁.valid_realizes C₁ h₁
  rw [e₁, e₁'] at hr₁
  obtain ⟨hv₂, hr₂⟩ := hL₂.valid_realizes C₂ h₂
  rw [e₂, e₂'] at hr₂
  exact (prod_spec_of_cut hb hb' hbli hK₁ hK₁' hint hv₁ hv₂ hr₁ hr₂).1

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- **The heights of a coset filtered from an orthogonal product**: if the maps of `C₁`, `C₂` send
their reference bases into `ℤT₁`, `ℤT₂`, and `(C₁.prod C₂).withRep r gs` is valid with maps among
those of the product (`PointFilter.ValidOut`), then its entries have height at most the bound of
the reference basis `hA`, the generator bound `answerGenHt d (answerFormHt n hA)` (Lemma 8's (20))
and the representative bound of `answerHt_ht_rep_le` with the `L ≥ |T₁ ++ T₂|` target points. -/
theorem htCoset_withRep_prod_le (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli' : LinearIndependent ℝ b') {C₁ C₂ : CosetF n n'} {T₁ T₂ : List (Vec n')}
    (hm₁ : ∀ g ∈ C₁.group, ∀ i, C₁.image g i ∈ span ℤ {x | x ∈ T₁})
    (hm₂ : ∀ g ∈ C₂.group, ∀ i, C₂.image g i ∈ span ℤ {x | x ∈ T₂})
    {r : Fin (C₁.prod C₂).d → Vec n'} {gs : List (GL (Fin (C₁.prod C₂).d) ℤ)}
    (hv : ((C₁.prod C₂).withRep r gs).Valid G G')
    (hmaps : ∀ m ∈ ((C₁.prod C₂).withRep r gs).maps, m ∈ (C₁.prod C₂).maps)
    {hA hT d L : ℕ} (hGA : ∀ i j, ht (G i j) ≤ hA) (hG'A : ∀ i j, ht (G' i j) ≤ hA)
    (hsrc : ∀ i k, ht ((C₁.prod C₂).src i k) ≤ hA) (hd : (C₁.prod C₂).d ≤ d)
    (hTH : ∀ x ∈ T₁ ++ T₂, ∀ k, ht (x k) ≤ hT) (hTL : (T₁ ++ T₂).length ≤ L) :
    htCoset ((C₁.prod C₂).withRep r gs) ≤
      hA + answerGenHt d (answerFormHt n hA) +
        (L * n' * hT + cramerExp n' hA + answerFormHt n hA + 2) := by
  have hmapsT : ∀ g ∈ ((C₁.prod C₂).withRep r gs).group, ∀ i,
      ((C₁.prod C₂).withRep r gs).image g i ∈ span ℤ {x | x ∈ T₁ ++ T₂} := by
    intro g hg i
    obtain ⟨g', hg', he⟩ := hmaps _ ⟨g, hg, rfl⟩
    rw [he]
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := CosetF.mem_group_prod.1 hg'
    induction i using Fin.addCases with
    | left i =>
      rw [CosetF.image_prod_castAdd]
      exact span_mono (fun z hz => List.mem_append_left _ hz) (hm₁ g₁ hg₁ i)
    | right i =>
      rw [CosetF.image_prod_natAdd]
      exact span_mono (fun z hz => List.mem_append_right _ hz) (hm₂ g₂ hg₂ i)
  refine htCoset_le_iff.2 ⟨fun i k => (hsrc i k).trans (by omega), fun i a => ?_,
    fun g hg i j => ?_⟩
  · have h1 := answerHt_ht_rep_le hb' hbli' hv hmapsT hTH hG'A hGA hsrc i a
    have h2 : (T₁ ++ T₂).length * n' * hT ≤ L * n' * hT :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTL)
    omega
  · have := answerHt_ht_gen_le hb hbli hv hGA hsrc hd (Subgroup.subset_closure hg) i j
    omega

end Step3

section Finish

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- A lattice call answered with positive fuel is on bases of equal length (the rank test of
Algorithm 1.1, line 1). -/
theorem length_eq_of_latticeF {k : ℕ} (hk : 1 ≤ k) {B : List (Vec n)} {B' : List (Vec n')}
    {C : CosetF n n'} {HO : HermiteOracle}
    (h : latticeF PF BS MO HO VO GO SO G G' k B B' = some C) : B.length = B'.length := by
  obtain ⟨f, rfl⟩ : ∃ f, k = f + 1 := ⟨k - 1, by omega⟩
  exact answerHt_length_eq_of_latticeStepF PF HO VO h

/-- **The data of the end of Step 3 in the executed recursion of `lipF`** (Eq. (13), Lemma 20):
at a resume triple `(r'', second C₁ X X', some C₂)` of a suspended Step 3 (the answer `C₂` of the
projection lattices after the answer `C₁` of the section lattices), for positive definite `G`, `G'`
with entries of height at most `b₀ ≥ 2` and a pruned point filter with valid outputs on valid
cosets:

* `X`, `X'` are the configurations of an executed shell request (`ShellReqFacts` at `shellHt`);
* `C₁.d + C₂.d ≤ n` (the product is valid, `step3_prod_valid`), `C₁`, `C₂` have at most `2 n²`
  generators and `htCoset (C₁.prod C₂) ≤ answerHt` (`LipAnswerBounds` of the two lattice calls);
* every output `(r, gs)` of the point filter on the singleton records of `X`, `X'` has at most
  `2 n²` generators (`PointFilter.Pruned`) and `htCoset ((C₁.prod C₂).withRep r gs) ≤ filterHt`
  (`PointFilter.ValidOut`; Lemma 8's (20) for the generators, `answerHt_ht_rep_le` with the target
  chain points of both lattice calls for the representative images). -/
theorem step3Finish_facts (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {r'' : Req n n'} {C₁ C₂ : CosetF n n'} {X : List (Vec n)}
    {X' : List (Vec n')}
    (h : LipExecResume PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inl (.second C₁ X X'))) (some C₂)) :
    (∃ D ρ ρ', ShellReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G' (shellHt SO.c n n' b₀) D X
        ρ X' ρ') ∧
      C₁.d + C₂.d ≤ n ∧ C₁.gens.length ≤ 2 * (n * n) ∧ C₂.gens.length ≤ 2 * (n * n) ∧
      htCoset (C₁.prod C₂) ≤ answerHt SO.c n n' b₀ ∧
      ∀ r gs, PF.run G G' (C₁.prod C₂) (singletonRecords X) (singletonRecords X') = some (r, gs) →
        gs.length ≤ 2 * (n * n) ∧
          htCoset ((C₁.prod C₂).withRep r gs) ≤ filterHt SO.c n n' b₀ := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨k', D, X₀, ρ, X₀', ρ', W, W', hc, hbr, hchild, ha, hs⟩ :=
    step3_of_lipExecResume PF BS MO _ VO GO SO G G' h
  rcases hs with ⟨he, -⟩ | ⟨C₁', he, hr, hsec, h₁⟩
  · cases he
  cases he
  subst hr
  have hfacts := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hn : 1 ≤ n := hfacts.one_le.trans hfacts.le_left
  have hn' : 1 ≤ n' := hfacts.one_le.trans hfacts.le_right
  -- the two lattice calls
  have h₂ : latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'
      (projBasis (WordRAM.LatticeCoW.hermiteOf O) G
        (spanBasis (WordRAM.LatticeCoW.hermiteOf O) X) W)
      (projBasis (WordRAM.LatticeCoW.hermiteOf O) G'
        (spanBasis (WordRAM.LatticeCoW.hermiteOf O) X') W') = some C₂ := ha.symm
  have hans₁ := lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO (SquareHNFOracle.toHNFOracle O)
    hPF hG hG' h2 hGH hGH' hsec h₁
  have hans₂ := lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO (SquareHNFOracle.toHNFOracle O)
    hPF hG hG' h2 hGH hGH' hchild h₂
  have hC₁ht := htCoset_le_of_lipAnswerBounds hans₁ hn
  have hC₂ht := htCoset_le_of_lipAnswerBounds hans₂ hn
  obtain ⟨hK₁n, -, hd₁, -, -, -, hg₁⟩ := hans₁
  obtain ⟨hK₂n, -, hd₂, -, -, -, hg₂⟩ := hans₂
  -- the product is valid
  obtain ⟨hinv, -, -⟩ :=
    execCallOK_shell.1 (ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hc)
  have hok₁ := ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hsec
  have hok₂ := ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hchild
  obtain ⟨hK₁, hK₁', hf₁⟩ := execCallOK_lattice.1 hok₁
  obtain ⟨hK₂, hK₂', hf₂⟩ := execCallOK_lattice.1 hok₂
  have hL₁ := latticeCallSpec_latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO hQ hQ hb
    hb' hbQ hbQ' hbli hbli' hK₁ hK₁' hf₁
  have hL₂ := latticeCallSpec_latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO hQ hQ hb
    hb' hbQ hbQ' hbli hbli' hK₂ hK₂' hf₂
  have hne : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hρ : Real.sqrt (ρ : ℝ) ^ 2 = ρ :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hinv.form_eq hx₀)
  have hV := step3_prod_valid SO _ hQ hb hbQ hbli hQ hb' hbQ' hbli' hinv.nodup hinv.nodup' hρ hbr
    hL₁ hL₂ h₁ h₂
  have hdim : C₁.d + C₂.d ≤ n := by
    have := hV.linearIndependent.fintype_card_le_finrank
    simpa using this
  have hPD : ((C₁.prod C₂).gram G).PosDef := CosetF.posDef_gram hb hbli hV.linearIndependent
  have hnn : 1 ≤ n + n' := by omega
  have hA2 := two_le_answerHt (c := SO.c) (b₀ := b₀) hnn
  have hPht : htCoset (C₁.prod C₂) ≤ answerHt SO.c n n' b₀ :=
    LatticeStepBounds.htCoset_prod_le hC₁ht hC₂ht hA2
  have hgen₁ : C₁.gens.length ≤ 2 * (n * n) :=
    hg₁.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hK₁n hK₁n))
  have hgen₂ : C₂.gens.length ≤ 2 * (n * n) :=
    hg₂.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hK₂n hK₂n))
  refine ⟨⟨D, ρ, ρ', hfacts⟩, hdim, hgen₁, hgen₂, hPht, fun r gs hrun => ?_⟩
  -- the filtered coset
  obtain ⟨hv, hmaps⟩ := hPV G G' (C₁.prod C₂) _ _ r gs hV hPD hrun
  have hgs := hPF G G' (C₁.prod C₂) _ _ r gs hrun hPD hv.isQIsometry
  have hlog := answerHt_log_three_pow_le ((C₁.prod C₂).d * (C₁.prod C₂).d)
  have hdd : (C₁.prod C₂).d * (C₁.prod C₂).d ≤ n * n := Nat.mul_le_mul hdim hdim
  refine ⟨by omega, ?_⟩
  have hUA : lipCallHt SO.c n n' b₀ ≤ answerHt SO.c n n' b₀ := lipCallHt_le_answerHt hnn
  have hGA : ∀ i j, ht (G i j) ≤ answerHt SO.c n n' b₀ := fun i j =>
    ((hGH i j).trans (le_lipCallHt hnn)).trans hUA
  have hG'A : ∀ i j, ht (G' i j) ≤ answerHt SO.c n n' b₀ := fun i j =>
    ((hGH' i j).trans (le_lipCallHt hnn)).trans hUA
  have hsrcA : ∀ i k, ht (((C₁.prod C₂).withRep r gs).src i k) ≤ answerHt SO.c n n' b₀ :=
    (htCoset_le_iff.1 hPht).1
  -- the target chain points of the two lattice calls
  obtain ⟨d₁, hex₁⟩ := ReachedReq.of_lipExecCall PF BS MO _ VO GO SO G G' hsec
  obtain ⟨d₂, hex₂⟩ := ReachedReq.of_lipExecCall PF BS MO _ VO GO SO G G' hchild
  obtain ⟨-, -, -, -, -, hK₁'U⟩ := latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex₁
  obtain ⟨-, -, -, -, -, hK₂'U⟩ := latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex₂
  have hk1 : 1 ≤ k' := by
    unfold fuelBound at hf₁
    omega
  have hlen₁ := length_eq_of_latticeF hk1 h₁
  have hlen₂ := length_eq_of_latticeF hk1 h₂
  have hG'U : ∀ i j, ht (G' i j) ≤ lipCallHt SO.c n n' b₀ := fun i j =>
    (hGH' i j).trans (le_lipCallHt hnn)
  have hT : ∀ {K : List (Vec n)} {K' : List (Vec n')}, K.length = K'.length → K.length ≤ n →
      LinearIndependent ℚ K'.get → (∀ x ∈ K', ∀ j, ht (x j) ≤ lipCallHt SO.c n n' b₀) →
      (∀ x ∈ chainPtsF (WordRAM.LatticeCoW.hermiteOf O) VO G' K.length K', ∀ k,
        ht (x k) ≤ shellHt SO.c n n' b₀) ∧
      (chainPtsF (WordRAM.LatticeCoW.hermiteOf O) VO G' K.length K').length ≤ n * blockA n := by
    intro K K' hKK hKn hK'li hK'U
    refine ⟨fun x hx k => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos K.length with h0 | hpos
      · rw [h0, chainPtsF_zero] at hx
        exact absurd hx List.not_mem_nil
      obtain ⟨j, hj⟩ := answerHt_exists_of_mem_chainPtsF hx
      have hx' := (isBlockPts_shellOf (WordRAM.LatticeCoW.hermiteOf O) VO G' K' j).ht_le hQ hb' hbQ'
        hbli' hK'li hG'U hK'U hj k
      rw [← hKK] at hx'
      exact hx'.trans (block_hts_le_shellHt (c := SO.c) (n := n) (n' := n') (b₀ := b₀) (m := n')
        hn' (by omega) hpos hKn).1
    · refine (answerHt_length_chainPtsF_le (WordRAM.LatticeCoW.hermiteOf O) VO hQ hb' hbQ' hbli'
        K.length hK'li).trans ?_
      rw [← hKK]
      exact Nat.mul_le_mul hKn (LatticeStepBounds.blockA_mono hKn)
  obtain ⟨hT₁, hT₁len⟩ := hT hlen₁ hK₁n hK₁' hK₁'U
  obtain ⟨hT₂, hT₂len⟩ := hT hlen₂ hK₂n hK₂' hK₂'U
  -- the maps of the two answers
  obtain ⟨-, -, -, hm₁, -⟩ := latticeF_answer_spec PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO
    SO hQ hQ hb hb' hbQ hbQ' hbli hbli' hPF hok₁ h₁
  obtain ⟨-, -, -, hm₂, -⟩ := latticeF_answer_spec PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO
    SO hQ hQ hb hb' hbQ hbQ' hbli hbli' hPF hok₂ h₂
  exact htCoset_withRep_prod_le hb hbli hb' hbli' hm₁ hm₂ hv hmaps hGA hG'A hsrcA hdim
    (fun x hx k => (List.mem_append.1 hx).elim (fun h => hT₁ x h k) (fun h => hT₂ x h k))
    (by rw [List.length_append]; omega)

end Finish

end ShellStepBounds

end SingleExponentialLIP
