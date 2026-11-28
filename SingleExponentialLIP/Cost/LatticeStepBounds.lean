import SingleExponentialLIP.Cost.AnswerHeights
import SingleExponentialLIP.Cost.CallSizes

/-!
# Uniform bounds for the lattice-step transitions of the driver (Lemma 20, Theorem 3)

`Cost/DriverCost.lean` reduces the running time of the stack driver of Algorithm 1.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* to a bound `B` on each
executed transition (`TopLevelW.time_lipCode_le`). This module bounds the transitions of the lattice
step with its backward pass, `T_L = UnwindW.coRepLatticeTransitionCode CV CH P` (Algorithm 1.1 with
Lemma 3 and Theorem 2), on the executed transitions of `lipF`, at the uniform heights of Lemma 20.

## Main definitions

* `latticeStepHt c n n' b₀ = 1503 (n + n')¹⁵ (lipCallHt c n n' b₀ + 1)`: a uniform bound for the
  entries of `G`, `G'`, of the bases of the executed lattice calls and of all the bases of their
  projection chains.
* `Algorithm.PointFilter.ValidOut F`: the outputs of the point filter on valid cosets are valid
  sub-cosets, for all records (the second half of `PointFilter.spec` without its span hypothesis);
  `validOut_pointFilterOf` (Corollary 1's `pointFilterF`, by `pointFilterF_spec_of_valid`).
* `LatticeStepBounds.Levels`: the finished levels of a lattice call recorded by its forward pass;
  `LatticeStepBounds.VirtInv`: the invariant of the answers of the backward pass below a level
  (valid, over `chainSrcF`, maps into the lattice of the target chain shells, pruned).
* Word RAM (namespace `WordRAM.LatticeStepBounds`), for dimensions `n`, `n'`, ranks at most `r` and
  a uniform height `H`: `startBound`, `resumeRestBound` (the resume code without the backward pass),
  `relBound`, `levelBound` (one level of the backward pass), `PointFilterTimeLe P w G G' c b₀ r PB`
  (the hypothesis that `P.time` is at most `PB` on the arguments of the backward pass, stated with
  explicit sizes and heights), and **`latticeStepBound cV cH n n' r H PB`**
  `= resumeRestBound … + n (levelBound … + 2) + 52`, which is `latticeStepBound … 0 + n PB`
  (`latticeStepBound_eq_add`).

## Main results

* **Item 1** (`lipCallHt_add_one_le`):
  `lipCallHt c n n' b₀ + 1 ≤ 2^{2000 (n + n' + c + 1)} (b₀ + 1)`; the factor
  `blockFactor^{2 ⌊log₂ n⌋ + 2}` is `poly(n + n', c)^{O(log n)} ≤ 2^{O(n + n' + c)}`, by
  `(⌊log₂ x⌋ + 1)² ≤ 4 (x + 1)`. Also `latticeStepHt_add_one_le`:
  `latticeStepHt c n n' b₀ + 1 ≤ 2^{2030 (n + n' + c + 1)} (b₀ + 1)`.
* **The executed lattice transitions** (Level F): `levels_of_mem_suspensions_start` (every
  suspension of a lattice step is at a level of its projection chain, `Levels.eq_chainBasisF`) and
  `lattice_of_lipExecResume_inl` (a resume triple `(r'', Sum.inl s, a)` comes from an executed
  lattice call whose requests are all executed calls).
* **The virtual backward passes** (Level F): `virtInv_liftF` (one level of Lemma 3 keeps
  `VirtInv`, by `valid_prod_of_virtInv` and the orthogonality of the chain shells
  `form_eq_zero_of_mem_spanBasis`, `form_eq_zero_of_mem_span_shellOf`), `virtInv_ht_le` (Lemma 20
  for these cosets, as `lattice_answer_ht_le`), `htCoset_prod_le`.
* **Start transitions**: `startTime_le_of_lipExecStart`
  (`≤ startBound CV.c CH.c n n' (max n n') H`), `startTime_le_latticeStepBound`.
* **Resume transitions**: `resumeTime_le_rest_of_lipExecResume` (all but the backward pass, for any
  rank bound `r ≥ n`), `unwindTime_le_of_lipExecResume` (the backward pass, under
  `PointFilter.ValidOut`, `PointFilter.Pruned` and `PointFilterTimeLe`), and
  `resumeTime_le_latticeStepBound`.
* For the dispatcher of `lipCode` (which adds `40`): `lipCode_startTime_lattice_le`,
  `lipCode_resumeTime_inl_le`.

## Notes

* **The backward pass is charged at every resume.** `LatticeCoW.advanceTime` adds the bounds of all
  branches, so `resumeTime` contains `U.time w ((C, s.B, s.B') :: s.acc)` even when the chain
  continues. That backward pass runs on a *truncated* chain: its intermediate cosets are point
  filter outputs on records (the relevant vectors of `ℤX₀`) outside the span of the coset's basis,
  outside the hypothesis of `PointFilter.spec`, and their generator counts and representative
  heights enter `prodCost` and the arguments of `P.time` at the next level. The abstract interface
  does not bound them; `PointFilter.ValidOut` (true for `pointFilterOf`) and `PointFilter.Pruned`
  do (`VirtInv`).
* **The root start with `n ≠ n'`.** `LatticeCoW.startTime` charges both sides' shortest shells even
  when `|B| ≠ |B'|`, where the code rejects at once; at the root `L(ℚⁿ, ℚⁿ')` this is exponential
  in `n'` (the [MV13] bound `citedExpPolyBound CV.c n' …` and `relCount n' = 2 (2^{n'} − 1)`),
  hence the rank bound `max n n'` of the start transitions. The resume transitions are bounded at
  ranks `n` on both sides (a suspended call passed the rank test, `|B'| = |B| ≤ n`).
* **Closed forms.** `latticeStepBound` is explicit in the library's cost functions at uniform
  arguments (`LatticeCoW.sidePoly`, `cmpPoly`, `quotPoly`, `RelevantW.polyTime`, `polyAlloc`,
  `ShellCoW.singCost`, `citedExpPolyBound`, `citedPolyBound`), monotone in all arguments
  (`WordRAM/CostMono.lean`), and linear in `PB`; with `H + 1 ≤ 2^{2030 (n + n' + c + 1)} (b₀ + 1)`
  it is of the form `2^{O(n + n' + c)} (b₀ + 1)^{O(1)} (1 + PB)` once those functions have
  polynomial bounds, which are not formalized.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule

/-! ### The height of the lattice calls in single-exponential form -/

section HeightForm

/-- `(a + 1)² ≤ 4 · 2^a`. -/
theorem latticeStepBounds_sq_succ_le (a : ℕ) : (a + 1) ^ 2 ≤ 4 * 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : (a + 1 + 1) ^ 2 = (a + 1) ^ 2 + 2 * a + 3 := by ring
    rw [h2, pow_succ 2 a]
    omega

/-- `x^k ≤ 2^{(⌊log₂ x⌋ + 1) k}`. -/
theorem latticeStepBounds_pow_le_two_pow (x k : ℕ) : x ^ k ≤ 2 ^ ((Nat.log 2 x + 1) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) x).le k

/-- `2^{⌊log₂ x⌋} ≤ x + 1`. -/
theorem latticeStepBounds_two_pow_log_le (x : ℕ) : 2 ^ Nat.log 2 x ≤ x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact (Nat.pow_log_le_self 2 hx.ne').trans (Nat.le_succ x)

/-- `2 x y ≤ x² + y²`. -/
theorem latticeStepBounds_two_mul_le (x y : ℕ) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  have h := two_mul_le_add_sq x y
  rw [mul_assoc] at h
  exact h

/-- **The height bound of the lattice calls of `lipF` in single-exponential form** (item 1):
`blockFactor^{2 ⌊log₂ n⌋ + 2}` is `poly(n + n', c)^{O(log n)}`, which is at most `2^{O(n + n' + c)}`
(`(⌊log₂ x⌋ + 1)² ≤ 4 x` for the logarithms of `n`, `n + n'` and `c + 1`):
`lipCallHt c n n' b₀ + 1 ≤ 2^{2000 (n + n' + c + 1)} (b₀ + 1)`. -/
theorem lipCallHt_add_one_le (c n n' b₀ : ℕ) :
    lipCallHt c n n' b₀ + 1 ≤ 2 ^ (2000 * (n + n' + c + 1)) * (b₀ + 1) := by
  set L := Nat.log 2 n with hL
  set m := n + n' with hm
  set Km := Nat.log 2 m with hKm
  set Kc := Nat.log 2 (c + 1) with hKc
  have hLn : L ≤ n := Nat.log_le_self 2 n
  have hLKm : L ≤ Km := Nat.log_mono_right (by omega)
  have hpm : 2 ^ Km ≤ m + 1 := latticeStepBounds_two_pow_log_le m
  have hpc : 2 ^ Kc ≤ c + 1 + 1 := latticeStepBounds_two_pow_log_le (c + 1)
  have hpL : 2 ^ L ≤ n + 1 := latticeStepBounds_two_pow_log_le n
  have hsqm := latticeStepBounds_sq_succ_le Km
  have hsqc := latticeStepBounds_sq_succ_le Kc
  have hsqL := latticeStepBounds_sq_succ_le L
  have htwo := latticeStepBounds_two_mul_le (Kc + 1) (L + 1)
  -- the factor `blockFactor^e`, `e = 2 L + 2`
  have e1 : SingleExponentialLIP.blockFactor c n n' ^ (2 * L + 2) =
      2 ^ (55 * (2 * L + 2)) * (m ^ (82 * (2 * L + 2)) * (c + 1) ^ (82 * (2 * L + 2))) := by
    unfold SingleExponentialLIP.blockFactor
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]
  have hmle : m ^ (82 * (2 * L + 2)) ≤ 2 ^ ((Km + 1) * (82 * (2 * L + 2))) :=
    latticeStepBounds_pow_le_two_pow m _
  have hcle : (c + 1) ^ (82 * (2 * L + 2)) ≤ 2 ^ ((Kc + 1) * (82 * (2 * L + 2))) :=
    latticeStepBounds_pow_le_two_pow (c + 1) _
  -- the exponents
  have hA : (Km + 1) * (82 * (2 * L + 2)) ≤ 656 * (m + 1) := by
    have a1 : (Km + 1) * (82 * (2 * L + 2)) = 164 * ((Km + 1) * (L + 1)) := by ring
    have a2 : (Km + 1) * (L + 1) ≤ (Km + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hB : (Kc + 1) * (82 * (2 * L + 2)) ≤ 328 * (c + 2) + 328 * (n + 1) := by
    have b1 : (Kc + 1) * (82 * (2 * L + 2)) = 82 * (2 * ((Kc + 1) * (L + 1))) := by ring
    omega
  set X := 55 * (2 * L + 2) + (Km + 1) * (82 * (2 * L + 2)) + (Kc + 1) * (82 * (2 * L + 2))
    with hX
  have hFX : SingleExponentialLIP.blockFactor c n n' ^ (2 * L + 2) ≤ 2 ^ X := by
    rw [e1, hX, pow_add, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hmle hcle)
  have hexp : X + 246 * n + 1 ≤ 2000 * (n + n' + c + 1) := by
    rw [hX]
    omega
  -- assemble
  have hP : SingleExponentialLIP.blockFactor c n n' ^ (2 * L + 2) * 2 ^ (246 * n) + 1 ≤
      2 ^ (2000 * (n + n' + c + 1)) := by
    have q1 : SingleExponentialLIP.blockFactor c n n' ^ (2 * L + 2) * 2 ^ (246 * n) ≤
        2 ^ (X + 246 * n) := by
      rw [pow_add 2 X (246 * n)]
      exact Nat.mul_le_mul_right _ hFX
    have q2 : 2 ^ (X + 246 * n) + 1 ≤ 2 ^ (X + 246 * n + 1) := by
      rw [pow_succ 2 (X + 246 * n)]
      have := Nat.one_le_two_pow (n := X + 246 * n)
      omega
    exact (by omega : _ ≤ 2 ^ (X + 246 * n + 1)).trans (Nat.pow_le_pow_right (by norm_num) hexp)
  unfold lipCallHt
  rw [← hL]
  set Y := SingleExponentialLIP.blockFactor c n n' ^ (2 * L + 2) * 2 ^ (246 * n) with hY
  have hb : Y * (b₀ + 1) + 1 ≤ (Y + 1) * (b₀ + 1) := by
    rw [add_mul, one_mul]
    omega
  calc Y * (b₀ + 1) - 1 + 1 ≤ Y * (b₀ + 1) + 1 := by omega
    _ ≤ (Y + 1) * (b₀ + 1) := hb
    _ ≤ 2 ^ (2000 * (n + n' + c + 1)) * (b₀ + 1) := Nat.mul_le_mul_right _ hP

/-- **The uniform height of the data of the lattice step** in the executed recursion of `lipF`:
`1503 (n + n')¹⁵ (lipCallHt c n n' b₀ + 1)`. It bounds the entries of `G`, `G'`, of the bases of the
executed lattice calls (`lipF_execLattice_ht_le`) and of every basis of their projection chains
(`ht_mem_chainBasisF_le_poly`: `1503 n⁶ D⁹ (H + 1)` with `D ≤ n`). -/
def latticeStepHt (c n n' b₀ : ℕ) : ℕ := 1503 * (n + n') ^ 15 * (lipCallHt c n n' b₀ + 1)

/-- `lipCallHt c n n' b₀ ≤ latticeStepHt c n n' b₀` when there is a coordinate. -/
theorem lipCallHt_le_latticeStepHt {c n n' b₀ : ℕ} (hnn : 1 ≤ n + n') :
    lipCallHt c n n' b₀ ≤ latticeStepHt c n n' b₀ := by
  unfold latticeStepHt
  have h1 : 1 ≤ 1503 * (n + n') ^ 15 := by
    have := Nat.one_le_pow 15 (n + n') hnn
    omega
  calc lipCallHt c n n' b₀ ≤ lipCallHt c n n' b₀ + 1 := Nat.le_succ _
    _ ≤ 1503 * (n + n') ^ 15 * (lipCallHt c n n' b₀ + 1) := Nat.le_mul_of_pos_left _ h1

/-- **The uniform height of the lattice step in single-exponential form**:
`latticeStepHt c n n' b₀ + 1 ≤ 2^{2030 (n + n' + c + 1)} (b₀ + 1)`. -/
theorem latticeStepHt_add_one_le (c n n' b₀ : ℕ) :
    latticeStepHt c n n' b₀ + 1 ≤ 2 ^ (2030 * (n + n' + c + 1)) * (b₀ + 1) := by
  set m := n + n' with hm
  set U := lipCallHt c n n' b₀ with hU
  have hU1 := lipCallHt_add_one_le c n n' b₀
  rw [← hU, ← hm] at hU1
  have hm15 : m ^ 15 ≤ 2 ^ (15 * m) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 15
  have h1 : 1 ≤ 2 ^ (15 * m) * (U + 1) :=
    Nat.mul_le_mul Nat.one_le_two_pow (Nat.le_add_left 1 U)
  have h2 : 1503 * m ^ 15 * (U + 1) ≤ 1503 * (2 ^ (15 * m) * (U + 1)) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm15)
  have h3 : latticeStepHt c n n' b₀ + 1 ≤ 2 ^ 11 * (2 ^ (15 * m) * (U + 1)) := by
    unfold latticeStepHt
    rw [← hU, ← hm]
    norm_num
    omega
  have h4 : 2 ^ 11 * (2 ^ (15 * m) * (U + 1)) ≤
      2 ^ 11 * (2 ^ (15 * m) * (2 ^ (2000 * (m + c + 1)) * (b₀ + 1))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hU1)
  have h5 : 2 ^ 11 * (2 ^ (15 * m) * (2 ^ (2000 * (m + c + 1)) * (b₀ + 1))) =
      2 ^ (11 + 15 * m + 2000 * (m + c + 1)) * (b₀ + 1) := by
    rw [pow_add, pow_add]
    generalize 2 ^ (2000 * (m + c + 1)) = K
    ring
  have h6 : 2 ^ (11 + 15 * m + 2000 * (m + c + 1)) ≤ 2 ^ (2030 * (n + n' + c + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  calc latticeStepHt c n n' b₀ + 1 ≤ _ := h3
    _ ≤ _ := h4
    _ = _ := h5
    _ ≤ 2 ^ (2030 * (n + n' + c + 1)) * (b₀ + 1) := Nat.mul_le_mul_right _ h6

end HeightForm

/-! ### The executed lattice calls of `lipF` -/

section ExecLatticeFacts

variable {n n' : ℕ} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The bases of an executed lattice call of `lipF`** (with the Hermite oracle
`LatticeCoW.hermiteOf O` of the codes): independent, of at most `n` and `n'` vectors, with entries
of height at most `lipCallHt c n n' b₀` (`lipF_execLattice_ht_le`). -/
theorem latticeStepBounds_execLattice_facts (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {d : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')}
    (hex : ExecLattice PF MO (WordRAM.LatticeCoW.hermiteOf O) VO SO G G' (inputBasisF n)
      (inputBasisF n') d B B') :
    LinearIndependent ℚ B.get ∧ LinearIndependent ℚ B'.get ∧ B.length ≤ n ∧ B'.length ≤ n' ∧
      (∀ x ∈ B, ∀ j, ht (x j) ≤ lipCallHt SO.c n n' b₀) ∧
      ∀ x ∈ B', ∀ j, ht (x j) ≤ lipCallHt SO.c n n' b₀ := by
  classical
  obtain ⟨hB, hB', -, -⟩ := hex.ht_le (SquareHNFOracle.toHNFOracle O)
    (isRationalForm_pairForm hG hG') (isRationalForm_pairForm hG hG') (inner_srcVec (n' := n') hG)
    (inner_tgtVec (n := n) hG') (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG')
    (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n') hGH hGH'
    (fun x hx j => (ht_mem_inputBasisF_le hx j).trans h2)
    (fun x hx j => (ht_mem_inputBasisF_le hx j).trans h2)
  obtain ⟨hBU, hBU'⟩ :=
    lipF_execLattice_ht_le (SquareHNFOracle.toHNFOracle O) hG hG' h2 hGH hGH' hex
  refine ⟨hB, hB', WordRAM.RelevantW.length_le_of_linearIndependent hB,
    WordRAM.RelevantW.length_le_of_linearIndependent hB', fun x hx j => ?_, fun x hx j => ?_⟩
  · have := hBU x hx j
    unfold lipCallHt
    omega
  · have := hBU' x hx j
    unfold lipCallHt
    omega

/-- **The chain bases of an executed lattice call of `lipF`** (Lemma 20 along the projection chain,
`ht_mem_chainBasisF_le_poly`): at every level `i`, the entries of the bases
`chainBasisF … B i` and `chainBasisF … B' i` have height at most `latticeStepHt c n n' b₀`. -/
theorem latticeStepBounds_ht_chainBasisF_le (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {d : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')}
    (hex : ExecLattice PF MO (WordRAM.LatticeCoW.hermiteOf O) VO SO G G' (inputBasisF n)
      (inputBasisF n') d B B') (i : ℕ) :
    (∀ y ∈ chainBasisF (WordRAM.LatticeCoW.hermiteOf O) VO G B i, ∀ k,
        ht (y k) ≤ latticeStepHt SO.c n n' b₀) ∧
      ∀ y ∈ chainBasisF (WordRAM.LatticeCoW.hermiteOf O) VO G' B' i, ∀ k,
        ht (y k) ≤ latticeStepHt SO.c n n' b₀ := by
  classical
  obtain ⟨hB, hB', hBn, hBn', hBU, hBU'⟩ :=
    latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex
  set U := lipCallHt SO.c n n' b₀ with hU
  have hGU : ∀ i j, ht (G i j) ≤ U := fun i j =>
    (hGH i j).trans (le_lipCallHt (by have := Fin.pos i; omega))
  have hGU' : ∀ i j, ht (G' i j) ≤ U := fun i j =>
    (hGH' i j).trans (le_lipCallHt (by have := Fin.pos i; omega))
  have hfac : ∀ a b : ℕ, a ≤ n + n' → b ≤ n + n' →
      1503 * a ^ 6 * b ^ 9 * (U + 1) ≤ latticeStepHt SO.c n n' b₀ := by
    intro a b ha hb
    have h1 : a ^ 6 * b ^ 9 ≤ (n + n') ^ 15 := by
      calc a ^ 6 * b ^ 9 ≤ (n + n') ^ 6 * (n + n') ^ 9 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left ha 6) (Nat.pow_le_pow_left hb 9)
        _ = (n + n') ^ 15 := by rw [← pow_add]
    unfold latticeStepHt
    rw [← hU]
    calc 1503 * a ^ 6 * b ^ 9 * (U + 1) = 1503 * (a ^ 6 * b ^ 9) * (U + 1) := by ring
      _ ≤ 1503 * (n + n') ^ 15 * (U + 1) := by gcongr
  refine ⟨fun y hy k => ?_, fun y hy k => ?_⟩
  · exact (ht_mem_chainBasisF_le_poly (SquareHNFOracle.toHNFOracle O) VO
      (isRationalForm_pairForm hG hG') (inner_srcVec (n' := n') hG)
      (fun i => srcVec_mem_pairForm i) (linearIndependent_srcVec hG) hB hGU hBU i hy k).trans
      (hfac _ _ (by omega) (by omega))
  · exact (ht_mem_chainBasisF_le_poly (SquareHNFOracle.toHNFOracle O) VO
      (isRationalForm_pairForm hG hG') (inner_tgtVec (n := n) hG')
      (fun j => tgtVec_mem_pairForm j) (linearIndependent_tgtVec hG') hB' hGU' hBU' i hy k).trans
      (hfac _ _ (by omega) (by omega))

end ExecLatticeFacts

/-! ### Point filters with valid outputs -/

/-- **A point filter whose outputs on valid cosets are valid sub-cosets** (the second half of
`PointFilter.spec` without its hypothesis that the source records lie in the span of the basis):
for a valid coset `C` with positive definite Gram matrix and any records, an output `(r, gs)` gives
a valid coset `C.withRep r gs` whose maps are maps of `C`. Corollary 1's `pointFilterF` has it
(`validOut_pointFilterOf`). -/
def Algorithm.PointFilter.ValidOut (F : PointFilter) : Prop :=
  ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (C : CosetF n n') (X : List (Record n)) (Y : List (Record n')) (r : Fin C.d → Vec n')
    (gs : List (GL (Fin C.d) ℤ)), C.Valid G G' → (C.gram G).PosDef →
    F.run G G' C X Y = some (r, gs) →
    (C.withRep r gs).Valid G G' ∧ ∀ m ∈ (C.withRep r gs).maps, m ∈ C.maps

/-- **The point filter of Corollary 1 has valid outputs** on valid cosets, for all records
(`pointFilterF_spec_of_valid`). -/
theorem validOut_pointFilterOf (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0})
    (hRob : RobinsonBound) (CL : CanonLabelingOracle) (M : MembershipOracle)
    (P16 : QuotientSolvableRadicalOracle) (O15 : QuotientSocleOracle)
    (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (OL : SimpleQuotientRepOracle) :
    (pointFilterOf hHM hGK hRob CL M P16 O15 O11 O6 OL).ValidOut := by
  intro n n' G G' C X Y r gs hC hQ h
  obtain ⟨-, h2⟩ := pointFilterF_spec_of_valid hHM hGK hRob CL M P16 O15 O11 O6 OL hC hQ X Y
  obtain ⟨hv, hm⟩ := h2 r gs h
  exact ⟨hv, fun m hm' => ((hm m).1 hm').1⟩

/-! ### The suspended states of the lattice step (Level F) -/

namespace LatticeStepBounds

section Levels

variable {n n' : ℕ} (HO : HermiteOracle) (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
  (G' : Matrix (Fin n') (Fin n') ℚ)

/-- The shell request of a lattice call of rank `D` at the level with bases `X`, `Y` (Algorithm
1.1, line 9): `Shell_D(X(ℤX), X(ℤY))` with the squared minima. -/
def shellReqAt (D : ℕ) (X : List (Vec n)) (Y : List (Vec n')) : Req n n' :=
  .shell D (shellOf VO G X) (sqMinF VO G X) (shellOf VO G' Y) (sqMinF VO G' Y)

/-- **The finished levels of a lattice call** `L(B, B')` of rank `D`, with the requests answered by
`f`: `Levels … acc X Y` says that the forward pass from `(B, B')` recorded the levels `acc` (the
last one first) and reached the bases `X`, `Y`. Each recorded level `(C, X₀, Y₀)` had two nonempty
bases, its shell request `shellReqAt VO G G' D X₀ Y₀` satisfies `Q` and was answered `some C`, and
the next bases are the projections `quotientF X₀`, `quotientF Y₀` (Algorithm 1.1, line 13). -/
inductive Levels (f : Req n n' → Ans n n') (Q : Req n n' → Prop) (D : ℕ) (B : List (Vec n))
    (B' : List (Vec n')) :
    List (CosetF n n' × List (Vec n) × List (Vec n')) → List (Vec n) → List (Vec n') → Prop
  /-- No finished level: the bases of the call. -/
  | nil : Levels f Q D B B' [] B B'
  /-- One more finished level. -/
  | cons {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))} {X : List (Vec n)}
      {Y : List (Vec n')} {C : CosetF n n'} (h : Levels f Q D B B' acc X Y) (hX : X ≠ [])
      (hY : Y ≠ []) (hQ : Q (shellReqAt VO G G' D X Y))
      (hf : f (shellReqAt VO G G' D X Y) = some C) :
      Levels f Q D B B' ((C, X, Y) :: acc) (quotientF HO VO G X) (quotientF HO VO G' Y)

variable {HO VO G G'}

/-- **The bases reached after `|acc|` levels are the chain bases** `chainBasisF … |acc|`. -/
theorem Levels.eq_chainBasisF {f : Req n n' → Ans n n'} {Q : Req n n' → Prop} {D : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')}
    {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))} {X : List (Vec n)}
    {Y : List (Vec n')} (h : Levels HO VO G G' f Q D B B' acc X Y) :
    X = chainBasisF HO VO G B acc.length ∧ Y = chainBasisF HO VO G' B' acc.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ ih =>
    obtain ⟨rfl, rfl⟩ := ih
    exact ⟨rfl, rfl⟩

variable (PF : PointFilter)

/-- **The suspensions of the forward pass** (Algorithm 1.1, lines 4–14): every suspension `(r, s)`
of the run of `latticeCoAdvance … D acc k X Y` (requests answered by `f`, at most `k` of them), from
finished levels `acc` reaching `X`, `Y`, is at a level with two nonempty bases reached from
`(B, B')` (`Levels`), issues the shell request of that level, has the rank `D`, and has at most
`|acc| + k - 1` finished levels; `Q` holds for the requests of the run. -/
theorem levels_of_mem_suspensions_advance (f : Req n n' → Ans n n') (Q : Req n n' → Prop)
    (D : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    ∀ (k : ℕ) (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (X : List (Vec n))
      (Y : List (Vec n')), Levels HO VO G G' f Q D B B' acc X Y →
      (∀ p ∈ Yield.suspensions (latticeCoResume PF HO VO G G') f k
        (latticeCoAdvance PF HO VO G G' D acc k X Y), Q p.1) →
      ∀ r s, (r, s) ∈ Yield.suspensions (latticeCoResume PF HO VO G G') f k
        (latticeCoAdvance PF HO VO G G' D acc k X Y) →
      Levels HO VO G G' f Q D B B' s.acc s.B s.B' ∧ s.D = D ∧ s.B ≠ [] ∧ s.B' ≠ [] ∧
        r = shellReqAt VO G G' D s.B s.B' ∧ s.acc.length + 1 ≤ acc.length + k
  | 0, acc, X, Y, _, _, r, s, hm => by
    simp [latticeCoAdvance] at hm
  | k + 1, acc, [], [], _, _, r, s, hm => by
    simp [latticeCoAdvance] at hm
  | k + 1, acc, [], y :: ys, _, _, r, s, hm => by
    simp [latticeCoAdvance] at hm
  | k + 1, acc, x :: xs, [], _, _, r, s, hm => by
    simp [latticeCoAdvance] at hm
  | k + 1, acc, x :: xs, y :: ys, hL, hQ, r, s, hm => by
    by_cases hsig : sigF HO VO G (x :: xs) = sigF HO VO G' (y :: ys)
    · rw [latticeCoAdvance_succ_of_sigF_eq PF HO VO G G' D k acc x xs y ys hsig,
        Yield.suspensions_succ_call] at hm hQ
      rcases List.mem_cons.1 hm with heq | htail
      · rw [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨hL, rfl, List.cons_ne_nil x xs, List.cons_ne_nil y ys, rfl, by simp⟩
      · have hQ₀ : Q (shellReqAt VO G G' D (x :: xs) (y :: ys)) := hQ _ List.mem_cons_self
        have hQ₁ := fun p hp => hQ p (List.mem_cons_of_mem _ hp)
        rcases hf : f (shellReqAt VO G G' D (x :: xs) (y :: ys)) with _ | C
        · change (r, s) ∈ Yield.suspensions (latticeCoResume PF HO VO G G') f k
            (latticeCoResume PF HO VO G G' ⟨D, k, x :: xs, y :: ys, acc⟩
              (f (shellReqAt VO G G' D (x :: xs) (y :: ys)))) at htail
          rw [hf] at htail
          simp [latticeCoResume] at htail
        · change (r, s) ∈ Yield.suspensions (latticeCoResume PF HO VO G G') f k
            (latticeCoResume PF HO VO G G' ⟨D, k, x :: xs, y :: ys, acc⟩
              (f (shellReqAt VO G G' D (x :: xs) (y :: ys)))) at htail
          change ∀ p ∈ Yield.suspensions (latticeCoResume PF HO VO G G') f k
            (latticeCoResume PF HO VO G G' ⟨D, k, x :: xs, y :: ys, acc⟩
              (f (shellReqAt VO G G' D (x :: xs) (y :: ys)))), Q p.1 at hQ₁
          rw [hf] at htail hQ₁
          have key := levels_of_mem_suspensions_advance f Q D B B' k ((C, x :: xs, y :: ys) :: acc)
            (quotientF HO VO G (x :: xs)) (quotientF HO VO G' (y :: ys))
            (Levels.cons hL (List.cons_ne_nil x xs) (List.cons_ne_nil y ys) hQ₀ hf) hQ₁ r s htail
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := key
          refine ⟨h₁, h₂, h₃, h₄, h₅, ?_⟩
          simp only [List.length_cons] at h₆
          omega
    · rw [latticeCoAdvance_succ_of_sigF_ne PF HO VO G G' D k acc x xs y ys hsig] at hm
      simp at hm

/-- **The suspensions of a lattice step** (`latticeCo`, from its start on `(B, B')` with
`|B|` requests answered by `f`): the bases have equal length; every suspension `(r, s)` has the rank
`D = |B|`, finished levels `s.acc` reaching the current bases `s.B`, `s.B'` from `(B, B')`
(`Levels`, with requests issued by the run), two nonempty current bases, at most `|B| - 1` finished
levels, and issues the shell request of the current level. -/
theorem levels_of_mem_suspensions_start (f : Req n n' → Ans n n') (B : List (Vec n))
    (B' : List (Vec n')) {r : Req n n'} {s : LatticeCoState n n'}
    (h : (r, s) ∈ Yield.suspensions (latticeCoResume PF HO VO G G') f B.length
      (latticeCoStart PF HO VO G G' B B')) :
    B.length = B'.length ∧
      Levels HO VO G G' f (fun r => ∃ s', (r, s') ∈ Yield.suspensions
        (latticeCoResume PF HO VO G G') f B.length (latticeCoStart PF HO VO G G' B B'))
        B.length B B' s.acc s.B s.B' ∧ s.D = B.length ∧ s.B ≠ [] ∧ s.B' ≠ [] ∧
      r = shellReqAt VO G G' B.length s.B s.B' ∧ s.acc.length + 1 ≤ B.length := by
  set L := Yield.suspensions (latticeCoResume PF HO VO G G') f B.length
    (latticeCoStart PF HO VO G G' B B') with hLdef
  by_cases hlen : B.length = B'.length
  · have e : L = Yield.suspensions (latticeCoResume PF HO VO G G') f B.length
        (latticeCoAdvance PF HO VO G G' B.length [] B.length B B') := by
      rw [hLdef, latticeCoStart, ite_eq_left hlen]
    rw [e] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := levels_of_mem_suspensions_advance PF f
      (fun r => ∃ s', (r, s') ∈ L) B.length B B' B.length [] B B' Levels.nil
      (fun p hp => ⟨p.2, by rw [e]; exact hp⟩) r s h
    exact ⟨hlen, h₁, h₂, h₃, h₄, h₅, by simpa using h₆⟩
  · rw [hLdef, latticeCoStart, ite_eq_right hlen] at h
    simp at h

end Levels

section Machine

variable {n n' : ℕ} (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
  (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The resume transitions of `lipF` in a suspended lattice step**: a resume triple
`(r'', Sum.inl s, a)` comes from an executed lattice call `L(B, B')` with fuel `k' + 1` (a reached
lattice call, `ExecLattice`), `(r'', s)` is a suspension of its lattice coroutine with the requests
answered by `latticeF … k'`, `shellF … k'`, all the requests issued by that coroutine are executed
calls with fuel `k'`, and `a` is the answer to `r''`. -/
theorem lattice_of_lipExecResume_inl {r'' : Req n n'} {s : LatticeCoState n n'} {a : Ans n n'}
    (h : LipExecResume PF BS MO HO VO GO SO G G' r'' (Sum.inl s) a) :
    ∃ k' d B B', LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) (.lattice B B') ∧
      ExecLattice PF MO HO VO SO G G' (inputBasisF n) (inputBasisF n') d B B' ∧
      (r'', s) ∈ Yield.suspensions (latticeCoResume PF HO VO G G')
        (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
        B.length (latticeCoStart PF HO VO G G' B B') ∧
      (∀ p ∈ Yield.suspensions (latticeCoResume PF HO VO G G')
        (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
        B.length (latticeCoStart PF HO VO G G' B B'),
          LipExecCall PF BS MO HO VO GO SO G G' k' p.1) ∧
      a = Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
        (shellF PF BS MO HO VO GO SO G G' k') r'' := by
  obtain ⟨k', r', hc, hr', -, hs, ha⟩ := lipExecResume_reached PF BS MO HO VO GO SO G G' h
  cases r' with
  | lattice B B' =>
    rw [execSuspensions_lipMachine_lattice] at hs
    obtain ⟨⟨r₀, s₀⟩, hm, he⟩ := List.mem_map.1 hs
    simp only [Prod.map, id] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨d, hex⟩ := hr'
    refine ⟨k', d, B, B', hc, hex, hm, fun p hp => ?_, ha⟩
    refine Machine.ExecCall.child hc ((Machine.mem_execCalls_iff _ _ _ k' _ p.1).2
      ⟨Sum.inl p.2, ?_⟩)
    rw [execSuspensions_lipMachine_lattice]
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  | shell D X ρ X' ρ' =>
    rw [execSuspensions_lipMachine_shell] at hs
    obtain ⟨⟨r₀, s₀⟩, -, he⟩ := List.mem_map.1 hs
    cases (Prod.mk.inj he).2

end Machine

/-! ### The backward pass on finished levels (Level F)

At every resume, the lattice step's resume code is charged the backward pass over the levels
finished so far (`LatticeCoW.advanceTime` adds the bounds of all branches). Before the chain ends,
this runs Lemma 3 on a *truncated* chain: its intermediate cosets are point filter outputs on
records (the relevant vectors of `ℤX₀`) that need not lie in the span of the coset's basis, outside
the hypothesis of `PointFilter.spec`. They are controlled by a point filter whose outputs on valid
cosets are valid sub-cosets (`PointFilter.ValidOut`, as `pointFilterF` is,
`pointFilterF_spec_of_valid`) and pruned (`PointFilter.Pruned`): `VirtInv` below. -/

section Virtual

/-- The chain of a chain basis is the shifted chain: `B_j`'s `i`-th basis is `B_{j + i}`. -/
theorem chainBasisF_chainBasisF {n : ℕ} (H : HermiteOracle) (O : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) (j : ℕ) :
    ∀ i, chainBasisF H O G (chainBasisF H O G B j) i = chainBasisF H O G B (j + i)
  | 0 => rfl
  | i + 1 => by
    rw [chainBasisF_succ, chainBasisF_chainBasisF H O G B j i]
    rfl

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E]
  {Q Q' : Submodule ℚ E} {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The points of the chain shells of `B` lie in the real span of `ℤB`. -/
theorem realize_mem_latticeSpan_of_mem_chainPtsF (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) :
    ∀ (fuel : ℕ) (B : List (Vec n)), LinearIndependent ℚ B.get →
      ∀ x ∈ chainPtsF H O G fuel B, realize b x ∈ latticeSpan (latticeOf b B)
  | 0, B, _, x, hx => by simp at hx
  | fuel + 1, [], _, x, hx => by simp at hx
  | fuel + 1, y :: ys, hB, x, hx => by
    have hK := locallyFinite_latticeOf hQ hbQ (y :: ys)
    rw [chainPtsF_succ_cons] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have h1 := realize_mem_latticeOf b hx
      rw [answerHt_latticeOf_shellOf O hb hbli hB hK] at h1
      exact shellSpan_le _ hK (answerHt_mem_span_of_mem_closure h1)
    · have h1 := realize_mem_latticeSpan_of_mem_chainPtsF H O hQ hb hbQ hbli fuel _
        (linearIndependent_quotientF H O G (y :: ys)) x hx
      rw [latticeOf_quotientF H O hQ hb hbQ hbli hB hK] at h1
      have hsup := sup_span_projAway (shellSpan_le (latticeOf b (y :: ys)) hK)
      exact hsup.le (Submodule.mem_sup_right h1)

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- A vector of `ℤT` realizes into the lattice `latticeOf b T`. -/
theorem realize_mem_latticeOf_of_mem_span (b : Fin n → E) {T : List (Vec n)} {y : Vec n}
    (hy : y ∈ span ℤ {x | x ∈ T}) : realize b y ∈ latticeOf b T := by
  rw [latticeOf_eq_map]
  exact AddSubgroup.mem_map_of_mem _ hy

/-- **Orthogonality of the source pieces** of a level of the backward pass: a vector of the
integral basis of the shell of `X₀` and a vector of the reference basis of the deeper levels
(`chainSrcF … t (quotientF X₀)`) are `G`-orthogonal. -/
theorem form_eq_zero_of_mem_spanBasis (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {X₀ : List (Vec n)} (hX₀ : LinearIndependent ℚ X₀.get)
    {x y : Vec n} (hx : x ∈ spanBasis H (shellOf O G X₀)) {t : ℕ}
    (hy : y ∈ chainSrcF H O G t (quotientF H O G X₀)) : form G x y = 0 := by
  have hK := locallyFinite_latticeOf hQ hbQ X₀
  have h1 := realize_mem_latticeOf b hx
  rw [latticeOf_spanBasis, answerHt_latticeOf_shellOf O hb hbli hX₀ hK] at h1
  have hxV : realize b x ∈ shellSpan (latticeOf b X₀) hK := answerHt_mem_span_of_mem_closure h1
  have hyJ := answerHt_realize_mem_latticeSpan_of_mem_chainSrcF H O hQ hb hbQ hbli t _
    (linearIndependent_quotientF H O G X₀) y hy
  rw [latticeOf_quotientF H O hQ hb hbQ hbli hX₀ hK] at hyJ
  have horth := isOrtho_latticeSpan_projAway (shellSpan_le (latticeOf b X₀) hK)
  have h := horth.inner_eq hxV hyJ
  rw [inner_realize hb] at h
  exact_mod_cast h

/-- **Orthogonality of the target pieces** of a level of the backward pass: a vector of `ℤX'(Y₀)`
and a vector of the lattice of the deeper target chain shells are `G'`-orthogonal. -/
theorem form_eq_zero_of_mem_span_shellOf (H : HermiteOracle) (O : VoronoiOracle)
    (hQ' : IsRationalForm Q') (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli' : LinearIndependent ℝ b') {Y₀ : List (Vec n')} (hY₀ : LinearIndependent ℚ Y₀.get)
    {x y : Vec n'} (hx : x ∈ span ℤ {z | z ∈ shellOf O G' Y₀}) {t : ℕ}
    (hy : y ∈ span ℤ {z | z ∈ chainPtsF H O G' t (quotientF H O G' Y₀)}) : form G' x y = 0 := by
  have hK := locallyFinite_latticeOf hQ' hbQ' Y₀
  have h1 := realize_mem_latticeOf_of_mem_span b' hx
  rw [answerHt_latticeOf_shellOf O hb' hbli' hY₀ hK] at h1
  have hxV : realize b' x ∈ shellSpan (latticeOf b' Y₀) hK := answerHt_mem_span_of_mem_closure h1
  have h2 := answerHt_mem_span_of_mem_closure (realize_mem_latticeOf_of_mem_span b' hy)
  have hyJ : realize b' y ∈ latticeSpan (latticeOf b' (quotientF H O G' Y₀)) := by
    refine (span_le.2 ?_) h2
    rintro _ ⟨z, hz, rfl⟩
    exact realize_mem_latticeSpan_of_mem_chainPtsF H O hQ' hb' hbQ' hbli' t _
      (linearIndependent_quotientF H O G' Y₀) z hz
  rw [latticeOf_quotientF H O hQ' hb' hbQ' hbli' hY₀ hK] at hyJ
  have horth := isOrtho_latticeSpan_projAway (shellSpan_le (latticeOf b' Y₀) hK)
  have h := horth.inner_eq hxV hyJ
  rw [inner_realize hb'] at h
  exact_mod_cast h

/-- **The invariant of the answers of the backward pass** below a level with bases `X`, `Y`, after
`t` deeper levels: `none`, or a valid coset over the reference basis `chainSrcF … t X` whose maps
send it into the lattice of the target chain shells `chainPtsF … t Y`, with at most
`⌊log₂ 3^{d²}⌋` generators. It holds for the truncated chains of the virtual backward passes
charged at the resumes, not only for the answers of executed lattice calls. -/
def VirtInv (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (t : ℕ) (X : List (Vec n)) (Y : List (Vec n')) :
    Option (CosetF n n') → Prop
  | none => True
  | some R => R.Valid G G' ∧ List.ofFn R.src = chainSrcF H O G t X ∧
      (∀ g ∈ R.group, ∀ i, R.image g i ∈ span ℤ {x | x ∈ chainPtsF H O G' t Y}) ∧
      R.gens.length ≤ Nat.log 2 (3 ^ (R.d * R.d))

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The invariant holds for the zero-rank coset before the deepest level. -/
theorem virtInv_zero (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (Y : List (Vec n')) :
    VirtInv H O G G' 0 X Y (some (zeroRankCosetF n n')) :=
  ⟨valid_zeroRankCosetF G G', by simp, fun _ _ i => i.elim0, by simp⟩

/-- **The product of a level** is valid: the shell answer `C` (valid, over the integral basis of the
shell of `X₀`, maps into `ℤX'(Y₀)`) and a coset `R` of the invariant below the level have
orthogonal sources and targets (`CosetF.Valid.prod`). -/
theorem valid_prod_of_virtInv (H : HermiteOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X₀ : List (Vec n)}
    {Y₀ : List (Vec n')} (hX₀ : LinearIndependent ℚ X₀.get) (hY₀ : LinearIndependent ℚ Y₀.get)
    {C : CosetF n n'} (hCv : C.Valid G G') (hCs : List.ofFn C.src = spanBasis H (shellOf O G X₀))
    (hCm : ∀ g ∈ C.group, ∀ i, C.image g i ∈ span ℤ {x | x ∈ shellOf O G' Y₀}) {t : ℕ}
    {R : CosetF n n'}
    (hR : VirtInv H O G G' t (quotientF H O G X₀) (quotientF H O G' Y₀) (some R)) :
    (C.prod R).Valid G G' := by
  obtain ⟨hRv, hRs, hRm, -⟩ := hR
  refine CosetF.Valid.prod hb hb' hbli hCv hRv (fun i j => ?_) (fun i j => ?_)
  · refine form_eq_zero_of_mem_spanBasis H O hQ hb hbQ hbli hX₀ (t := t) ?_ ?_
    · rw [← hCs]; exact List.mem_ofFn.2 ⟨i, rfl⟩
    · rw [← hRs]; exact List.mem_ofFn.2 ⟨j, rfl⟩
  · refine form_eq_zero_of_mem_span_shellOf H O hQ' hb' hbQ' hbli' hY₀ (t := t) ?_ ?_
    · have h := hCm 1 (one_mem _) i
      rwa [CosetF.image_one] at h
    · have h := hRm 1 (one_mem _) j
      rwa [CosetF.image_one] at h

/-- **One level of the backward pass keeps the invariant** (Lemma 3 with Theorem 2): for a point
filter returning valid pruned sub-cosets on valid cosets, lifting an answer of the invariant below
the level `(C, X₀, Y₀)` gives an answer of the invariant at the level, one level deeper. -/
theorem virtInv_liftF (PF : PointFilter) (hPV : PF.ValidOut) (hPF : PF.Pruned) (H : HermiteOracle)
    (O : VoronoiOracle) (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {X₀ : List (Vec n)} {Y₀ : List (Vec n')}
    (hX₀ : LinearIndependent ℚ X₀.get) (hY₀ : LinearIndependent ℚ Y₀.get) (hne : X₀ ≠ [])
    (hne' : Y₀ ≠ []) {C : CosetF n n'} (hCv : C.Valid G G')
    (hCs : List.ofFn C.src = spanBasis H (shellOf O G X₀))
    (hCm : ∀ g ∈ C.group, ∀ i, C.image g i ∈ span ℤ {x | x ∈ shellOf O G' Y₀}) {t : ℕ}
    {r : Option (CosetF n n')}
    (hr : VirtInv H O G G' t (quotientF H O G X₀) (quotientF H O G' Y₀) r) :
    VirtInv H O G G' (t + 1) X₀ Y₀ (liftF PF O G G' (some C) r X₀ Y₀) := by
  rcases r with _ | R
  · rw [liftF_none_right]
    trivial
  · have hprod := valid_prod_of_virtInv H O hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX₀ hY₀ hCv hCs hCm hr
    obtain ⟨-, hRs, hRm, -⟩ := hr
    have hPD : ((C.prod R).gram G).PosDef := CosetF.posDef_gram hb hbli hprod.linearIndependent
    rw [liftF_some_some]
    unfold latticeFilterF
    rcases hrun : PF.run G G' (C.prod R) (singletonRecords (relevantOf O G X₀))
        (singletonRecords (relevantOf O G' Y₀)) with _ | ⟨rr, gs⟩
    · trivial
    · obtain ⟨hv, hmaps⟩ := hPV G G' (C.prod R) _ _ rr gs hprod hPD hrun
      have hgs := hPF G G' (C.prod R) _ _ rr gs hrun hPD hv.isQIsometry
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne'
      refine ⟨hv, ?_, fun g hg i => ?_, hgs⟩
      · show List.ofFn (Fin.append C.src R.src) = _
        rw [List.ofFn_fin_append, hCs, hRs, chainSrcF_succ_cons]
      · obtain ⟨g', hg', he⟩ := hmaps _ ⟨g, hg, rfl⟩
        rw [he]
        obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := CosetF.mem_group_prod.1 hg'
        rw [chainPtsF_succ_cons]
        induction i using Fin.addCases with
        | left i =>
          rw [CosetF.image_prod_castAdd]
          exact span_mono (fun z hz => List.mem_append_left _ hz) (hCm g₁ hg₁ i)
        | right i =>
          rw [CosetF.image_prod_natAdd]
          exact span_mono (fun z hz => List.mem_append_right _ hz) (hRm g₂ hg₂ i)

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- `blockA` is monotone. -/
theorem blockA_mono {D D' : ℕ} (h : D ≤ D') : blockA D ≤ blockA D' := by
  unfold blockA
  have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) h
  omega

/-- **Lemma 20 for the answers of the virtual backward passes** (heights, as
`lattice_answer_ht_le`, for every truncated chain): let `L(ℤB, ℤB')` be a lattice call on
independent bases of equal length `D ≥ 1` (Hermite normal form oracle `N`), `U` bound the entries
of `G`, `G'`, `B`, `B'`, and `R` satisfy the invariant below the level `j` of its chain after `t`
deeper levels.
Then the reference basis of `R` has entries of height at most `blockSpanHt n D U`, the
representative images at most `answerRepHt (D blockA D) n n' D U U`, every element of the group at
most `answerGenHt D (answerFormHt n (blockSpanHt n D U))`, and `R.d ≤ D`. -/
theorem virtInv_ht_le (N : HNFOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {B : List (Vec n)}
    {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    (hlen : B.length = B'.length) {U : ℕ} (hGU : ∀ i j, ht (G i j) ≤ U)
    (hBU : ∀ x ∈ B, ∀ j, ht (x j) ≤ U) (hGU' : ∀ i j, ht (G' i j) ≤ U)
    (hBU' : ∀ x ∈ B', ∀ j, ht (x j) ≤ U) (hB1 : 1 ≤ B.length) {j t : ℕ} {R : CosetF n n'}
    (hR : VirtInv N.toHermiteOracle O G G' t (chainBasisF N.toHermiteOracle O G B j)
      (chainBasisF N.toHermiteOracle O G' B' j) (some R)) :
    R.d ≤ B.length ∧ (∀ i a, ht (R.src i a) ≤ blockSpanHt n B.length U) ∧
      (∀ i a, ht (R.rep i a) ≤ answerRepHt (B.length * blockA B.length) n n' B.length U U) ∧
      ∀ g ∈ R.group, ∀ i k,
        ht (g.1 i k : ℚ) ≤ answerGenHt B.length (answerFormHt n (blockSpanHt n B.length U)) := by
  obtain ⟨hv, hsrc, hmaps, -⟩ := hR
  set hs := blockSpanHt n B.length U with hhs
  have hXj := linearIndependent_chainBasisF (G := G) N.toHermiteOracle O hB j
  have hYj := linearIndependent_chainBasisF (G := G') N.toHermiteOracle O hB' j
  have hmem : ∀ i, R.src i ∈ chainSrcF N.toHermiteOracle O G t
      (chainBasisF N.toHermiteOracle O G B j) := fun i => by
    rw [← hsrc]; exact List.mem_ofFn.2 ⟨i, rfl⟩
  -- the rank
  have hd : R.d ≤ B.length := by
    have hli := CosetF.linearIndependent_realize_src hbli hv
    have h1 : R.d = Module.finrank ℝ (span ℝ (Set.range fun i => realize b (R.src i))) := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have h2 : span ℝ (Set.range fun i => realize b (R.src i)) ≤
        latticeSpan (latticeOf b (chainBasisF N.toHermiteOracle O G B j)) := by
      refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact answerHt_realize_mem_latticeSpan_of_mem_chainSrcF N.toHermiteOracle O hQ hb hbQ hbli t
        _ hXj _ (hmem i)
    have h3 := Submodule.finrank_mono h2
    have h4 := length_eq_finrank hbli hXj
    have h5 := length_chainBasisF_le N.toHermiteOracle O G B j
    omega
  -- the reference basis
  have hsrcH : ∀ i a, ht (R.src i a) ≤ hs := fun i a => by
    obtain ⟨k, hk⟩ := answerHt_exists_of_mem_chainSrcF (hmem i)
    rw [chainBasisF_chainBasisF] at hk
    exact ((isBlockPts_shellOf N.toHermiteOracle O G B (j + k)).restart_facts N hQ hb hbQ hbli hB
      hGU hBU (Fin.pos a) hB1).2.2.1 _ hk a
  have hGs : ∀ i j, ht (G i j) ≤ hs := fun i j =>
    (hGU i j).trans ((le_blockPtHt n B.length U).trans (blockPtHt_le_blockSpanHt (Fin.pos i) hB1 U))
  refine ⟨hd, hsrcH, fun i a => ?_,
    fun g hg i k => answerHt_ht_gen_le hb hbli hv hGs hsrcH hd hg i k⟩
  -- the representative images
  have hTH : ∀ x ∈ chainPtsF N.toHermiteOracle O G' t (chainBasisF N.toHermiteOracle O G' B' j),
      ∀ k, ht (x k) ≤ blockPtHt n' B.length U := fun x hx k => by
    obtain ⟨m, hm⟩ := answerHt_exists_of_mem_chainPtsF hx
    rw [chainBasisF_chainBasisF] at hm
    rw [hlen]
    exact (isBlockPts_shellOf N.toHermiteOracle O G' B' (j + m)).ht_le hQ' hb' hbQ' hbli' hB' hGU'
      hBU' hm k
  have hTlen :
      (chainPtsF N.toHermiteOracle O G' t (chainBasisF N.toHermiteOracle O G' B' j)).length ≤
        B.length * blockA B.length := by
    refine (answerHt_length_chainPtsF_le N.toHermiteOracle O hQ' hb' hbQ' hbli' t hYj).trans ?_
    have hl := length_chainBasisF_le N.toHermiteOracle O G' B' j
    rw [← hlen] at hl
    exact Nat.mul_le_mul hl (blockA_mono hl)
  refine (answerHt_ht_rep_le hb' hbli' hv hmaps hTH hGU' hGs hsrcH i a).trans ?_
  unfold answerRepHt
  gcongr

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- An integer of absolute value at most `1` has height at most `2`. -/
theorem ht_intCast_le_two {z : ℤ} (hz : z.natAbs ≤ 1) : ht (z : ℚ) ≤ 2 :=
  (ht_intCast_le_of_natAbs_le (e := 0) (by simpa using hz)).trans (by norm_num)

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The entries of a block-diagonal matrix of two matrices with entries of height at most `h`
(`h ≥ 2`) have height at most `h`. -/
theorem ht_blockGL_le {a c : ℕ} {g₁ : GL (Fin a) ℤ} {g₂ : GL (Fin c) ℤ} {h : ℕ} (h2 : 2 ≤ h)
    (h₁ : ∀ i j, ht (g₁.1 i j : ℚ) ≤ h) (h₂ : ∀ i j, ht (g₂.1 i j : ℚ) ≤ h) (i j : Fin (a + c)) :
    ht ((blockGL g₁ g₂).1 i j : ℚ) ≤ h := by
  rw [blockGL_val]
  have h0 : ht ((0 : ℤ) : ℚ) ≤ h := (ht_intCast_le_two (by simp)).trans h2
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => rw [blockMat_castAdd_castAdd]; exact h₁ i j
    | right j => rw [blockMat_castAdd_natAdd]; exact h0
  | right i =>
    induction j using Fin.addCases with
    | left j => rw [blockMat_natAdd_castAdd]; exact h0
    | right j => rw [blockMat_natAdd_natAdd]; exact h₂ i j

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The entries of the identity have height at most `2`. -/
theorem ht_one_apply_le {a : ℕ} (i j : Fin a) : ht (((1 : GL (Fin a) ℤ).1 i j : ℤ) : ℚ) ≤ 2 := by
  refine ht_intCast_le_two ?_
  rw [Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- **The height of an orthogonal product** is at most the larger height of the factors (and `2`,
for the entries `0`, `1` of the block-diagonal generators). -/
theorem htCoset_prod_le {C R : CosetF n n'} {h : ℕ} (hC : htCoset C ≤ h) (hR : htCoset R ≤ h)
    (h2 : 2 ≤ h) : htCoset (C.prod R) ≤ h := by
  obtain ⟨hCs, hCr, hCg⟩ := htCoset_le_iff.1 hC
  obtain ⟨hRs, hRr, hRg⟩ := htCoset_le_iff.1 hR
  refine htCoset_le_iff.2 ⟨fun i k => ?_, fun i k => ?_, fun g hg i j => ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [CosetF.prod_src_castAdd]; exact hCs i k
    | right i => rw [CosetF.prod_src_natAdd]; exact hRs i k
  · induction i using Fin.addCases with
    | left i => rw [CosetF.prod_rep_castAdd]; exact hCr i k
    | right i => rw [CosetF.prod_rep_natAdd]; exact hRr i k
  · rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.1 hg
      exact ht_blockGL_le h2 (hCg g₁ hg₁) (fun a c => (ht_one_apply_le a c).trans h2) i j
    · obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.1 hg
      exact ht_blockGL_le h2 (fun a c => (ht_one_apply_le a c).trans h2) (hRg g₂ hg₂) i j

end Virtual

end LatticeStepBounds

/-! ### The start transitions -/

namespace WordRAM.LatticeStepBounds

variable {n n' : ℕ} {PF : PointFilter} {O : SquareHNFOracle} {VO : VoronoiOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The uniform bound of the start transitions of the lattice step**, for dimensions `n`, `n'`,
ranks at most `r` and the uniform height `H`: the [MV13] contract bounds at rank `r` and the call
sizes of `CallSizes.relevant_callBound_le` (`1777 m⁴ r¹⁰ (H + 1)²`, `m = n, n'`), the explicit parts
`sidePoly` and `cmpPoly` of `LatticeCoW`, and `222` (the backward pass on no level, `52`, and the
glue). -/
def startBound (cV cH n n' r H : ℕ) : ℕ :=
  2 * citedExpPolyBound cV r (1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2) +
    2 * citedExpPolyBound cV r (1777 * n' ^ 4 * r ^ 10 * (H + 1) ^ 2) +
    LatticeCoW.sidePoly cH n r H + LatticeCoW.sidePoly cH n' r H +
    LatticeCoW.cmpPoly n r H n' r H + 222

/-- The height `sideH` of one side of a level at a uniform height: if the entries of `M` and of `L`
have height at most `H`, then `sideH M L ≤ H`. -/
theorem sideH_le_of_ht_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)} {H : ℕ}
    (hM : ∀ i j, ht (M i j) ≤ H) (hL : ∀ x ∈ L, ∀ j, ht (x j) ≤ H) : LatticeCoW.sideH M L ≤ H :=
  max_le (htMat_le_iff.2 hM) (htPts_le_iff.2 hL)

/-- **The start transitions of the lattice step at the uniform bounds** (Theorem 3): for positive
definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, every lattice request `L(B, B')` started
in the executed recursion of `lipF` (`LipExecStart`, with the Hermite oracle
`LatticeCoW.hermiteOf O` of the codes) costs at most
`startBound CV.c CH.c n n' (max n n') (latticeStepHt SO.c n n' b₀)` instructions in the lattice step
with its backward pass (`UnwindW.coRepLatticeTransitionCode CV CH P`). The ranks are bounded by
`max n n'` because the root request is `L(ℚⁿ, ℚⁿ')`: `LatticeCoW.startTime` charges both sides'
shortest shells even when `|B| ≠ |B'|`, where the code rejects at once. -/
theorem startTime_le_of_lipExecStart (BS : BalancedSplit) (MO : MembershipOracle)
    (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (P : ShellCoW.PointFilterCode PF) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {B : List (Vec n)}
    {B' : List (Vec n')}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.lattice B B')) :
    (UnwindW.coRepLatticeTransitionCode (G := G) (G' := G') CV CH P).startTime w (B, B') ≤
      startBound CV.c CH.c n n' (max n n') (latticeStepHt SO.c n n' b₀) := by
  obtain ⟨d, hex⟩ := ReachedReq.of_lipExecStart PF BS MO _ VO GO SO G G' h
  obtain ⟨hB, hB', hBn, hBn', hBU, hBU'⟩ :=
    latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex
  set H := latticeStepHt SO.c n n' b₀ with hH
  have hGL : ∀ i j, ht (G i j) ≤ H := fun i j =>
    ((hGH i j).trans (le_lipCallHt (by have := Fin.pos i; omega))).trans
      (lipCallHt_le_latticeStepHt (by have := Fin.pos i; omega))
  have hGL' : ∀ i j, ht (G' i j) ≤ H := fun i j =>
    ((hGH' i j).trans (le_lipCallHt (by have := Fin.pos i; omega))).trans
      (lipCallHt_le_latticeStepHt (by have := Fin.pos i; omega))
  have hsB : LatticeCoW.sideH G B ≤ H := sideH_le_of_ht_le hGL fun x hx j =>
    (hBU x hx j).trans (lipCallHt_le_latticeStepHt (by have := Fin.pos j; omega))
  have hsB' : LatticeCoW.sideH G' B' ≤ H := sideH_le_of_ht_le hGL' fun x hx j =>
    (hBU' x hx j).trans (lipCallHt_le_latticeStepHt (by have := Fin.pos j; omega))
  have hr : B.length ≤ max n n' := hBn.trans (le_max_left n n')
  have hr' : B'.length ≤ max n n' := hBn'.trans (le_max_right n n')
  have h₁ := LatticeCoW.startTime_le_uniform CV CH (UnwindW.coRepUnwindCode CV P) w hG hG' hB hB'
    hr hr' hsB hsB'
  have h₂ := CallSizes.relevant_callBound_le_of_sideH CV hG hB hr hsB
  have h₃ := CallSizes.relevant_callBound_le_of_sideH CV hG' hB' hr' hsB'
  have h₄ : (UnwindW.coRepUnwindCode (G := G) (G' := G') CV P).time w [] = 52 := rfl
  show LatticeCoW.startTime CV CH (UnwindW.coRepUnwindCode CV P) w (B, B') ≤ _
  unfold startBound
  omega

/-- **The uniform bound of the resume transitions of the lattice step except the backward pass**,
for dimensions `n`, `n'`, ranks at most `r` and the uniform height `H`: the projected bases
(`quotPoly` with `relCount r` shell vectors and the height `H + relHt`), the [MV13] contract bounds
of the next level, `sidePoly`, `cmpPoly`, and `240`. -/
def resumeRestBound (cV cH n n' r H : ℕ) : ℕ :=
  LatticeCoW.quotPoly cH n r (LatticeCoW.relCount r) (H + LatticeCoW.relHt n r H) +
    LatticeCoW.quotPoly cH n' r (LatticeCoW.relCount r) (H + LatticeCoW.relHt n' r H) +
    2 * citedExpPolyBound cV r (1777 * n ^ 4 * r ^ 10 * (H + 1) ^ 2) +
    2 * citedExpPolyBound cV r (1777 * n' ^ 4 * r ^ 10 * (H + 1) ^ 2) +
    LatticeCoW.sidePoly cH n r H + LatticeCoW.sidePoly cH n' r H +
    LatticeCoW.cmpPoly n r H n' r H + 240

/-- The start bound is at most the resume bound without the backward pass. -/
theorem startBound_le_resumeRestBound (cV cH n n' r H : ℕ) :
    startBound cV cH n n' r H ≤ resumeRestBound cV cH n n' r H := by
  unfold startBound resumeRestBound
  omega

/-- **The resume transitions of the lattice step at the uniform bounds, up to the backward pass**:
for a resume triple `(r'', Sum.inl s, some C)` of `lipF` (a suspended lattice step resumed with the
answer `C` of its shell request), the resume code costs at most
`resumeRestBound CV.c CH.c n n' r (latticeStepHt SO.c n n' b₀)` for every `r ≥ n` (the suspended
call has bases of equal ranks at most `n`) plus the bound
`UnwindW.time ⟨CV, P⟩ G G' w ((C, s.B, s.B') :: s.acc)` of the backward pass over the finished
levels (charged at every resume, `LatticeCoW.advanceTime` adds the costs of all branches). -/
theorem resumeTime_le_rest_of_lipExecResume (BS : BalancedSplit) (MO : MembershipOracle)
    (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (P : ShellCoW.PointFilterCode PF) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {r : ℕ} (hnr : n ≤ r)
    {r'' : Req n n'} {s : LatticeCoState n n'} {C : CosetF n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inl s) (some C)) :
    (UnwindW.coRepLatticeTransitionCode (G := G) (G' := G') CV CH P).resumeTime w s (some C) ≤
      resumeRestBound CV.c CH.c n n' r (latticeStepHt SO.c n n' b₀) +
        UnwindW.time ⟨CV, P⟩ G G' w ((C, s.B, s.B') :: s.acc) := by
  obtain ⟨k', d, B, B', -, hex, hm, -, -⟩ :=
    LatticeStepBounds.lattice_of_lipExecResume_inl PF BS MO _ VO GO SO G G' h
  obtain ⟨hlen, hL, -, -, -, -, -⟩ :=
    LatticeStepBounds.levels_of_mem_suspensions_start PF _ B B' hm
  obtain ⟨hsB, hsB'⟩ := hL.eq_chainBasisF
  obtain ⟨hB, hB', hBn, -, -, -⟩ := latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex
  set H := latticeStepHt SO.c n n' b₀ with hH
  set i := s.acc.length with hi
  obtain ⟨hc₁, hc₁'⟩ := latticeStepBounds_ht_chainBasisF_le hG hG' h2 hGH hGH' hex i
  obtain ⟨hc₂, hc₂'⟩ := latticeStepBounds_ht_chainBasisF_le hG hG' h2 hGH hGH' hex (i + 1)
  have hGL : ∀ i j, ht (G i j) ≤ H := fun i j =>
    ((hGH i j).trans (le_lipCallHt (by have := Fin.pos i; omega))).trans
      (lipCallHt_le_latticeStepHt (by have := Fin.pos i; omega))
  have hGL' : ∀ i j, ht (G' i j) ≤ H := fun i j =>
    ((hGH' i j).trans (le_lipCallHt (by have := Fin.pos i; omega))).trans
      (lipCallHt_le_latticeStepHt (by have := Fin.pos i; omega))
  have hiB : LinearIndependent ℚ s.B.get := by
    rw [hsB]; exact linearIndependent_chainBasisF _ VO hB i
  have hiB' : LinearIndependent ℚ s.B'.get := by
    rw [hsB']; exact linearIndependent_chainBasisF _ VO hB' i
  have hq : quotientF (LatticeCoW.hermiteOf O) VO G s.B =
      chainBasisF (LatticeCoW.hermiteOf O) VO G B (i + 1) := by rw [hsB]; rfl
  have hq' : quotientF (LatticeCoW.hermiteOf O) VO G' s.B' =
      chainBasisF (LatticeCoW.hermiteOf O) VO G' B' (i + 1) := by rw [hsB']; rfl
  have hs₁ : LatticeCoW.sideH G s.B ≤ H := sideH_le_of_ht_le hGL (by rw [hsB]; exact hc₁)
  have hs₁' : LatticeCoW.sideH G' s.B' ≤ H := sideH_le_of_ht_le hGL' (by rw [hsB']; exact hc₁')
  have hs₂ : LatticeCoW.sideH G (quotientF (LatticeCoW.hermiteOf O) VO G s.B) ≤ H :=
    sideH_le_of_ht_le hGL (by rw [hq]; exact hc₂)
  have hs₂' : LatticeCoW.sideH G' (quotientF (LatticeCoW.hermiteOf O) VO G' s.B') ≤ H :=
    sideH_le_of_ht_le hGL' (by rw [hq']; exact hc₂')
  have hr : s.B.length ≤ r := by
    rw [hsB]; exact (length_chainBasisF_le _ VO G B i).trans (hBn.trans hnr)
  have hr' : s.B'.length ≤ r := by
    rw [hsB']
    have h1 := length_chainBasisF_le (LatticeCoW.hermiteOf O) VO G' B' i
    rw [← hlen] at h1
    exact h1.trans (hBn.trans hnr)
  have hqi := linearIndependent_quotientF (LatticeCoW.hermiteOf O) VO G s.B
  have hqi' := linearIndependent_quotientF (LatticeCoW.hermiteOf O) VO G' s.B'
  have h₁ := LatticeCoW.resumeTime_le_uniform CV CH (UnwindW.coRepUnwindCode CV P) w s C hG hG'
    hiB hiB' hr hr' hs₁ hs₁' hs₂ hs₂'
  have h₂ := CallSizes.relevant_callBound_le_of_sideH CV hG hqi
    ((LatticeCoW.length_quotientF_le _ VO G s.B).trans hr) hs₂
  have h₃ := CallSizes.relevant_callBound_le_of_sideH CV hG' hqi'
    ((LatticeCoW.length_quotientF_le _ VO G' s.B').trans hr') hs₂'
  have h₄ : (UnwindW.coRepUnwindCode (G := G) (G' := G') CV P).time w ((C, s.B, s.B') :: s.acc) =
      UnwindW.time ⟨CV, P⟩ G G' w ((C, s.B, s.B') :: s.acc) := rfl
  show LatticeCoW.resumeTime CV CH (UnwindW.coRepUnwindCode CV P) w s (some C) ≤ _
  unfold resumeRestBound
  omega

/-! ### The backward pass at the uniform bounds -/

/-- The bound of the relevant vectors of one side (`UnwindW.relCost`, Lemma 2 through [MV13]) in
dimension `m`, at rank at most `r` and height at most `H`: twice the [MV13] contract bound at the
call size of `CallSizes.relevant_callBound_le` plus the polynomial parts of `RelevantW`. -/
def relBound (cV m r H : ℕ) : ℕ :=
  2 * citedExpPolyBound cV r (1777 * m ^ 4 * r ^ 10 * (H + 1) ^ 2) +
    RelevantW.polyTime m r (GramRealizeW.NB r (RelevantW.HQ m H)) (2 * (2 ^ r - 1)) H +
    RelevantW.polyAlloc m r (GramRealizeW.NB r (RelevantW.HQ m H)) (2 * (2 ^ r - 1)) H + 20

/-- **The bound of one level of the backward pass** (`UnwindW.levelCost`): the orthogonal product
(`UnwindW.prodCost_le` with at most `4^{n+1} + 4 n²` generators and rank `n`), the relevant vectors
of both lattices (`relBound` at ranks at most `r`), their singleton records, the point filter's
bound `PB`, and `130`. -/
def levelBound (cV n n' r H PB : ℕ) : ℕ :=
  220 * (4 ^ (n + 1) + 4 * (n * n) + 1) * (n + 1) ^ 2 + relBound cV n r H + relBound cV n' r H +
    ShellCoW.singCost (2 * (2 ^ r - 1)) + ShellCoW.singCost (2 * (2 ^ r - 1)) + PB + 130

/-- **The hypothesis on the cost of the point filter** used by the backward pass: `P.time w G G'`
is at most `PB` on every coset `C` of rank at most `n` with at most `4^{n+1} + 4 n²` generators and
`htCoset C ≤ 2^22 ((n + n') 2^n)^32 (lipCallHt c n n' b₀ + 1)`, and the singleton records of lists
`L`, `L'` of at most `2 (2^r − 1)` vectors with entries of height at most `relHt n r H`,
`relHt n' r H`, `H = latticeStepHt c n n' b₀` (`r` bounds the ranks of the level lattices). These
are the arguments of the point filter in the executed backward passes (the products `C₁.prod C` of
a shell answer and an answer of the deeper levels, and the relevant vectors of the level
lattices). -/
def PointFilterTimeLe {PF : PointFilter} (P : ShellCoW.PointFilterCode PF) (w : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (c b₀ r PB : ℕ) : Prop :=
  ∀ (C : CosetF n n') (L : List (Vec n)) (L' : List (Vec n')), C.d ≤ n →
    C.gens.length ≤ 4 ^ (n + 1) + 4 * (n * n) →
    htCoset C ≤ 2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (lipCallHt c n n' b₀ + 1) →
    L.length ≤ 2 * (2 ^ r - 1) → L'.length ≤ 2 * (2 ^ r - 1) →
    (∀ x ∈ L, ∀ j, ht (x j) ≤ LatticeCoW.relHt n r (latticeStepHt c n n' b₀)) →
    (∀ x ∈ L', ∀ j, ht (x j) ≤ LatticeCoW.relHt n' r (latticeStepHt c n n' b₀)) →
    P.time w G G' C (singletonRecords L) (singletonRecords L') ≤ PB

/-- `relCost` at the uniform bounds: for `|L| ≤ r` and `sideH M L ≤ H`, at most `relBound`. -/
theorem relCost_le_relBound (CV : VoronoiCode VO) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    (hM : M.PosDef) {L : List (Vec m)} (hL : LinearIndependent ℚ L.get) {r : ℕ}
    (hr : L.length ≤ r) {H : ℕ} (hH : LatticeCoW.sideH M L ≤ H) :
    UnwindW.relCost CV M L ≤ relBound CV.c m r H := by
  have h₁ := UnwindW.relCost_le CV hM hL
  have h₂ := CallSizes.relevant_callBound_le_of_sideH CV hM hL hr hH
  have h₃ : RelevantW.polyTime m L.length
      (GramRealizeW.NB L.length (RelevantW.HQ m (LatticeCoW.sideH M L)))
      (2 * (2 ^ L.length - 1)) (LatticeCoW.sideH M L) ≤
      RelevantW.polyTime m r (GramRealizeW.NB r (RelevantW.HQ m H)) (2 * (2 ^ r - 1)) H := by
    gcongr
  have h₄ : RelevantW.polyAlloc m L.length
      (GramRealizeW.NB L.length (RelevantW.HQ m (LatticeCoW.sideH M L)))
      (2 * (2 ^ L.length - 1)) (LatticeCoW.sideH M L) ≤
      RelevantW.polyAlloc m r (GramRealizeW.NB r (RelevantW.HQ m H)) (2 * (2 ^ r - 1)) H := by
    gcongr
  unfold relBound
  omega

/-- `ShellCoW.singCost` is monotone. -/
theorem singCost_mono {A A' : ℕ} (h : A ≤ A') : ShellCoW.singCost A ≤ ShellCoW.singCost A' := by
  unfold ShellCoW.singCost ShellCoW.SingletonsW.time ShellCoW.SingletonsW.alloc
  omega

/-- `2 (2^a − 1) ≤ 2 (2^b − 1)` for `a ≤ b`. -/
theorem two_mul_two_pow_sub_one_le {a b : ℕ} (h : a ≤ b) : 2 * (2 ^ a - 1) ≤ 2 * (2 ^ b - 1) := by
  have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) h
  omega

/-- **The backward pass as a sum of level costs**, by induction on the finished levels: if every
level, at an answer satisfying the invariant `Inv` below it, costs at most `LB` and lifts to an
answer satisfying `Inv` at the level, then the loop over `acc` from an answer satisfying `Inv`
costs at most `|acc| (LB + 2) + 2`. -/
theorem loopTime_le_of_levels (K : UnwindW.Codes PF VO) (w LB : ℕ) {HO : HermiteOracle}
    {f : Req n n' → Ans n n'} {Q : Req n n' → Prop} {D : ℕ} {B : List (Vec n)}
    {B' : List (Vec n')} (Inv : ℕ → List (Vec n) → List (Vec n') → Option (CosetF n n') → Prop)
    (hstep : ∀ (acc₀ : List (CosetF n n' × List (Vec n) × List (Vec n'))) (X₀ : List (Vec n))
      (Y₀ : List (Vec n')) (C : CosetF n n') (r : Option (CosetF n n')) (t : ℕ),
      LatticeStepBounds.Levels HO VO G G' f Q D B B' acc₀ X₀ Y₀ → X₀ ≠ [] → Y₀ ≠ [] →
      Q (LatticeStepBounds.shellReqAt VO G G' D X₀ Y₀) →
      f (LatticeStepBounds.shellReqAt VO G G' D X₀ Y₀) = some C →
      Inv t (quotientF HO VO G X₀) (quotientF HO VO G' Y₀) r →
      UnwindW.levelCost K G G' w (C, X₀, Y₀) r ≤ LB ∧
        Inv (t + 1) X₀ Y₀ (liftF PF VO G G' (some C) r X₀ Y₀)) :
    ∀ {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))} {X : List (Vec n)}
      {Y : List (Vec n')}, LatticeStepBounds.Levels HO VO G G' f Q D B B' acc X Y →
      ∀ (r : Option (CosetF n n')) (t : ℕ), Inv t X Y r →
        UnwindW.loopTime K G G' w acc r ≤ acc.length * (LB + 2) + 2 := by
  intro acc X Y hL
  induction hL with
  | nil =>
    intro r t _
    rw [UnwindW.loopTime_nil]
    simp
  | @cons acc X Y C h hX hY hQ hf ih =>
    intro r t hr
    obtain ⟨h₁, h₂⟩ := hstep acc X Y C r t h hX hY hQ hf hr
    have h₃ := ih _ (t + 1) h₂
    rw [UnwindW.loopTime_cons]
    simp only [List.length_cons, add_mul, one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add h₁ h₃) 2).trans (by omega)

/-- **One level of an executed backward pass of `lipF`** at the uniform bounds: in the setting of an
executed lattice call `L(B, B')` with equal ranks, for a point filter with valid pruned outputs
(`PointFilter.ValidOut`, `PointFilter.Pruned`) whose cost satisfies `PointFilterTimeLe`, every
finished level `(C, X₀, Y₀)` (its shell request an executed call answered `some C`), at an answer
`r` of the invariant below it, costs at most `levelBound CV.c n n' ρ H PB` (any `ρ ≥ n`) and lifts
`r` to an answer of the invariant at the level. -/
theorem levelStep_of_lipExec (BS : BalancedSplit) (MO : MembershipOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO) (P : ShellCoW.PointFilterCode PF)
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {ρ PB : ℕ}
    (hnρ : n ≤ ρ) (hPB : PointFilterTimeLe P w G G' SO.c b₀ ρ PB) {k' d : ℕ} {B : List (Vec n)}
    {B' : List (Vec n')}
    (hex : ExecLattice PF MO (LatticeCoW.hermiteOf O) VO SO G G' (inputBasisF n)
      (inputBasisF n') d B B') (hlen : B.length = B'.length) {Q : Req n n' → Prop}
    (hQ : ∀ r, Q r → LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k' r)
    {acc₀ : List (CosetF n n' × List (Vec n) × List (Vec n'))} {X₀ : List (Vec n)}
    {Y₀ : List (Vec n')} {C : CosetF n n'} {r : Option (CosetF n n')} {t : ℕ}
    (hL : LatticeStepBounds.Levels (LatticeCoW.hermiteOf O) VO G G'
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')) Q B.length B B' acc₀ X₀ Y₀)
    (hX : X₀ ≠ []) (hY : Y₀ ≠ []) (hq : Q (LatticeStepBounds.shellReqAt VO G G' B.length X₀ Y₀))
    (hf : Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (LatticeStepBounds.shellReqAt VO G G' B.length X₀ Y₀) = some C)
    (hr : LatticeStepBounds.VirtInv (LatticeCoW.hermiteOf O) VO G G' t
      (quotientF (LatticeCoW.hermiteOf O) VO G X₀)
      (quotientF (LatticeCoW.hermiteOf O) VO G' Y₀) r) :
    UnwindW.levelCost ⟨CV, P⟩ G G' w (C, X₀, Y₀) r ≤
        levelBound CV.c n n' ρ (latticeStepHt SO.c n n' b₀) PB ∧
      LatticeStepBounds.VirtInv (LatticeCoW.hermiteOf O) VO G G' (t + 1) X₀ Y₀
        (liftF PF VO G G' (some C) r X₀ Y₀) := by
  classical
  have hQr := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  set U := lipCallHt SO.c n n' b₀ with hU
  set HL := latticeStepHt SO.c n n' b₀ with hHL
  obtain ⟨hB, hB', hBn, hBn', hBU, hBU'⟩ :=
    latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex
  obtain ⟨hX₀e, hY₀e⟩ := hL.eq_chainBasisF
  set j := acc₀.length with hj
  obtain ⟨hXH, hYH⟩ := latticeStepBounds_ht_chainBasisF_le hG hG' h2 hGH hGH' hex j
  rw [← hX₀e] at hXH
  rw [← hY₀e] at hYH
  have hX₀ : LinearIndependent ℚ X₀.get := by
    rw [hX₀e]; exact linearIndependent_chainBasisF _ VO hB j
  have hY₀ : LinearIndependent ℚ Y₀.get := by
    rw [hY₀e]; exact linearIndependent_chainBasisF _ VO hB' j
  have hX₀n : X₀.length ≤ n := RelevantW.length_le_of_linearIndependent hX₀
  have hY₀n : Y₀.length ≤ n' := RelevantW.length_le_of_linearIndependent hY₀
  have hX₀B : X₀.length ≤ B.length := by
    rw [hX₀e]; exact length_chainBasisF_le _ VO G B j
  have hY₀B : Y₀.length ≤ B.length := by
    rw [hY₀e, hlen]; exact length_chainBasisF_le _ VO G' B' j
  have hX₀ρ : X₀.length ≤ ρ := hX₀n.trans hnρ
  have hY₀ρ : Y₀.length ≤ ρ := (hY₀B.trans hBn).trans hnρ
  have hX1 : 1 ≤ X₀.length := List.length_pos_iff.2 hX
  have hn : 1 ≤ n := hX1.trans hX₀n
  have hB1 : 1 ≤ B.length := hX1.trans hX₀B
  have hGU : ∀ i j, ht (G i j) ≤ U := fun i j =>
    (hGH i j).trans (le_lipCallHt (by have := Fin.pos i; omega))
  have hGU' : ∀ i j, ht (G' i j) ≤ U := fun i j =>
    (hGH' i j).trans (le_lipCallHt (by have := Fin.pos i; omega))
  have hGL : ∀ i j, ht (G i j) ≤ HL := fun i j =>
    (hGU i j).trans (lipCallHt_le_latticeStepHt (by have := Fin.pos i; omega))
  have hGL' : ∀ i j, ht (G' i j) ≤ HL := fun i j =>
    (hGU' i j).trans (lipCallHt_le_latticeStepHt (by have := Fin.pos i; omega))
  -- the shell answer of the level
  have hcall := hQ _ hq
  have hok := ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hcall
  obtain ⟨hCv, hCs, -, hCm, -⟩ := shellF_answer_spec PF BS MO _ VO GO SO hQr hQr hb hb' hbQ hbQ'
    hbli hbli' hPF hok hf
  have hans := lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO (SquareHNFOracle.toHNFOracle O)
    hPF hG hG' h2 hGH hGH' hcall hf
  have hCht := htCoset_le_of_lipAnswerBounds hans hn
  have hCg := length_gens_le_of_lipAnswerBounds hans
  refine ⟨?_, LatticeStepBounds.virtInv_liftF PF hPV hPF _ VO hQr hQr hb hb' hbQ hbQ' hbli hbli'
    hX₀ hY₀ hX hY hCv hCs hCm hr⟩
  rcases r with _ | R
  · rw [UnwindW.levelCost_none]
    unfold levelBound
    omega
  · rw [UnwindW.levelCost_some]
    dsimp only
    have hprod := LatticeStepBounds.valid_prod_of_virtInv _ VO hQr hQr hb hb' hbQ hbQ' hbli hbli'
      hX₀ hY₀ hCv hCs hCm hr
    have hdim : C.d + R.d ≤ n := by
      have := hprod.linearIndependent.fintype_card_le_finrank
      simpa using this
    have hRg : R.gens.length ≤ 2 * (n * n) := by
      obtain ⟨-, -, -, hg⟩ := hr
      have h1 := answerHt_log_three_pow_le (R.d * R.d)
      have h3 : R.d * R.d ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      omega
    -- the heights of the answer of the deeper levels
    have hr' : LatticeStepBounds.VirtInv (SquareHNFOracle.toHNFOracle O).toHermiteOracle VO G G' t
        (chainBasisF (SquareHNFOracle.toHNFOracle O).toHermiteOracle VO G B (j + 1))
        (chainBasisF (SquareHNFOracle.toHNFOracle O).toHermiteOracle VO G' B' (j + 1))
        (some R) := by
      have e1 : quotientF (LatticeCoW.hermiteOf O) VO G X₀ =
          chainBasisF (SquareHNFOracle.toHNFOracle O).toHermiteOracle VO G B (j + 1) := by
        rw [hX₀e]; rfl
      have e2 : quotientF (LatticeCoW.hermiteOf O) VO G' Y₀ =
          chainBasisF (SquareHNFOracle.toHNFOracle O).toHermiteOracle VO G' B' (j + 1) := by
        rw [hY₀e]; rfl
      rw [← e1, ← e2]
      exact hr
    obtain ⟨-, hRs, hRr, hRgen⟩ := LatticeStepBounds.virtInv_ht_le (SquareHNFOracle.toHNFOracle O)
      VO hQr hQr hb hb' hbQ hbQ' hbli hbli' hB hB' hlen hGU hBU hGU' hBU' hB1 hr'
    set τ := (n + n') * 2 ^ n with hτ
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hnt : n ≤ τ :=
      calc n ≤ (n + n') * 1 := by omega
        _ ≤ τ := Nat.mul_le_mul_left _ h2n
    have hn't : n' ≤ τ :=
      calc n' ≤ (n + n') * 1 := by omega
        _ ≤ τ := Nat.mul_le_mul_left _ h2n
    have h2t : 2 ^ B.length ≤ τ :=
      calc 2 ^ B.length ≤ 1 * 2 ^ n := by rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) hBn
        _ ≤ τ := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨b₁, b₂, b₃⟩ := answerHt_bounds_le_pow hn hB1 hnt hn't (hBn.trans hnt) h2t U
    have hRht : htCoset R ≤ 2 ^ 22 * τ ^ 32 * (U + 1) :=
      htCoset_le_iff.2 ⟨fun i a => (hRs i a).trans b₁, fun i a => (hRr i a).trans b₂,
        fun g hg i k => (hRgen g (Subgroup.subset_closure hg) i k).trans b₃⟩
    have h2P : 2 ≤ 2 ^ 22 * τ ^ 32 * (U + 1) := by
      have h₁ : 1 ≤ τ ^ 32 := Nat.one_le_pow _ _ (hn.trans hnt)
      have h₂ : 1 ≤ τ ^ 32 * (U + 1) := Nat.mul_le_mul h₁ (Nat.le_add_left 1 U)
      rw [mul_assoc]
      omega
    -- the point filter's cost
    have hPT := hPB (C.prod R) (relevantOf VO G X₀) (relevantOf VO G' Y₀) hdim
      (by simp only [List.length_append, List.length_map]; omega)
      (LatticeStepBounds.htCoset_prod_le hCht hRht h2P)
      ((UnwindW.length_relevantOf_le hG hX₀).trans (two_mul_two_pow_sub_one_le hX₀ρ))
      ((UnwindW.length_relevantOf_le hG' hY₀).trans (two_mul_two_pow_sub_one_le hY₀ρ))
      (fun x hx k => (ShortestShellW.ht_relevant_le hG hX₀ hGL hXH VO hx k).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hX₀ρ) 2))
      (fun x hx k => (ShortestShellW.ht_relevant_le hG' hY₀ hGL' hYH VO hx k).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hY₀ρ) 2))
    -- the other costs
    have hpc := UnwindW.prodCost_le C R
    have hpb : 220 * (C.gens.length + R.gens.length + 1) * (C.d + R.d + 1) ^ 2 ≤
        220 * (4 ^ (n + 1) + 4 * (n * n) + 1) * (n + 1) ^ 2 := by
      have e1 : C.gens.length + R.gens.length + 1 ≤ 4 ^ (n + 1) + 4 * (n * n) + 1 := by omega
      have e2 : (C.d + R.d + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 220 e1) e2
    have hfc := UnwindW.filtCost_le (⟨CV, P⟩ : UnwindW.Codes PF VO) hG hG' hX₀ hY₀ w (C.prod R)
    dsimp only at hfc
    have hrc := relCost_le_relBound CV hG hX₀ hX₀ρ (sideH_le_of_ht_le hGL hXH)
    have hrc' := relCost_le_relBound CV hG' hY₀ hY₀ρ (sideH_le_of_ht_le hGL' hYH)
    have hsc := singCost_mono (two_mul_two_pow_sub_one_le hX₀ρ)
    have hsc' := singCost_mono (two_mul_two_pow_sub_one_le hY₀ρ)
    unfold levelBound
    omega

/-- **The backward pass charged at an executed resume of `lipF`** at the uniform bounds: for a
resume triple `(r'', Sum.inl s, some C)` and a point filter with valid pruned outputs whose cost
satisfies `PointFilterTimeLe`, the backward pass over the finished levels
`(C, s.B, s.B') :: s.acc` (at most `n` of them) costs at most
`n (levelBound CV.c n n' ρ H PB + 2) + 52` for every `ρ ≥ n`. -/
theorem unwindTime_le_of_lipExecResume (BS : BalancedSplit) (MO : MembershipOracle)
    (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO)
    (P : ShellCoW.PointFilterCode PF) (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {ρ PB : ℕ} (hnρ : n ≤ ρ)
    (hPB : PointFilterTimeLe P w G G' SO.c b₀ ρ PB) {r'' : Req n n'} {s : LatticeCoState n n'}
    {C : CosetF n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inl s) (some C)) :
    UnwindW.time ⟨CV, P⟩ G G' w ((C, s.B, s.B') :: s.acc) ≤
      n * (levelBound CV.c n n' ρ (latticeStepHt SO.c n n' b₀) PB + 2) + 52 := by
  obtain ⟨k', d, B, B', -, hex, hm, hcall, ha⟩ :=
    LatticeStepBounds.lattice_of_lipExecResume_inl PF BS MO _ VO GO SO G G' h
  obtain ⟨hlen, hL, -, hne, hne', hr, hacc⟩ :=
    LatticeStepBounds.levels_of_mem_suspensions_start PF _ B B' hm
  have hQ : ∀ r, (∃ s', (r, s') ∈
      Yield.suspensions (latticeCoResume PF (LatticeCoW.hermiteOf O) VO G G')
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')) B.length
      (latticeCoStart PF (LatticeCoW.hermiteOf O) VO G G' B B')) →
      LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k' r :=
    fun r ⟨s', hs'⟩ => hcall (r, s') hs'
  have hL' := LatticeStepBounds.Levels.cons (C := C) hL hne hne' ⟨s, by rw [← hr]; exact hm⟩
    (by rw [← hr]; exact ha.symm)
  have hloop := loopTime_le_of_levels (⟨CV, P⟩ : UnwindW.Codes PF VO) w
    (levelBound CV.c n n' ρ (latticeStepHt SO.c n n' b₀) PB)
    (LatticeStepBounds.VirtInv (LatticeCoW.hermiteOf O) VO G G')
    (fun _ _ _ _ _ _ hL₀ hX hY hq hf hr₀ =>
      levelStep_of_lipExec BS MO GO SO CV P hPV hPF hG hG' h2 hGH hGH' w hnρ hPB hex hlen hQ hL₀ hX
        hY hq hf hr₀) hL' (some (zeroRankCosetF n n')) 0
    (LatticeStepBounds.virtInv_zero _ VO G G' _ _)
  have hBn := (latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex).2.2.1
  have hmul : (s.acc.length + 1) * (levelBound CV.c n n' ρ (latticeStepHt SO.c n n' b₀) PB + 2) ≤
      n * (levelBound CV.c n n' ρ (latticeStepHt SO.c n n' b₀) PB + 2) :=
    Nat.mul_le_mul_right _ (hacc.trans hBn)
  simp only [List.length_cons] at hloop
  unfold UnwindW.time
  omega

/-- The resume code on the answer `none` (the shell request was rejected) takes `30`
instructions. -/
theorem resumeTime_none (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (P : ShellCoW.PointFilterCode PF) (w : ℕ) (s : LatticeCoState n n') :
    (UnwindW.coRepLatticeTransitionCode (G := G) (G' := G') CV CH P).resumeTime w s none = 30 :=
  rfl

/-! ### The uniform bound of the lattice-step transitions -/

/-- **The uniform bound of the lattice-step transitions** for dimensions `n`, `n'`, ranks at most
`r`, the uniform height `H` and the point filter bound `PB`: the resume code without the backward
pass (`resumeRestBound`, which also bounds the start code) plus the backward pass over at most `n`
levels (`n (levelBound + 2) + 52`). It is `latticeStepBound … 0 + n PB`
(`latticeStepBound_eq_add`). -/
def latticeStepBound (cV cH n n' r H PB : ℕ) : ℕ :=
  resumeRestBound cV cH n n' r H + n * (levelBound cV n n' r H PB + 2) + 52

/-- The bound is linear in the point filter's bound: `latticeStepBound … PB = latticeStepBound … 0 +
n PB`. -/
theorem latticeStepBound_eq_add (cV cH n n' r H PB : ℕ) :
    latticeStepBound cV cH n n' r H PB = latticeStepBound cV cH n n' r H 0 + n * PB := by
  unfold latticeStepBound levelBound
  ring

/-- **Theorem 3, the lattice step's start transitions**: every lattice request started in the
executed recursion of `lipF` costs at most `latticeStepBound CV.c CH.c n n' (max n n') H PB`
instructions (`H = latticeStepHt SO.c n n' b₀`), whatever `PB`. -/
theorem startTime_le_latticeStepBound (BS : BalancedSplit) (MO : MembershipOracle)
    (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (P : ShellCoW.PointFilterCode PF) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w PB : ℕ)
    {B : List (Vec n)} {B' : List (Vec n')}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.lattice B B')) :
    (UnwindW.coRepLatticeTransitionCode (G := G) (G' := G') CV CH P).startTime w (B, B') ≤
      latticeStepBound CV.c CH.c n n' (max n n') (latticeStepHt SO.c n n' b₀) PB := by
  have h₁ := startTime_le_of_lipExecStart BS MO GO SO CV CH P hG hG' h2 hGH hGH' w h
  have h₂ := startBound_le_resumeRestBound CV.c CH.c n n' (max n n') (latticeStepHt SO.c n n' b₀)
  unfold latticeStepBound
  omega

/-- **Theorem 3, the lattice step's resume transitions**: for positive definite `G`, `G'` with
entries of height at most `b₀ ≥ 2`, a point filter with valid pruned outputs on valid cosets
(`PointFilter.ValidOut`, `PointFilter.Pruned`) whose code costs at most `PB` on the arguments of the
backward pass at ranks at most `ρ ≥ n` (`PointFilterTimeLe`), every resume transition of a
suspended lattice step in the executed recursion of `lipF` (`LipExecResume … r'' (Sum.inl s) a`)
costs at most `latticeStepBound CV.c CH.c n n' ρ H PB` instructions
(`H = latticeStepHt SO.c n n' b₀`). -/
theorem resumeTime_le_latticeStepBound (BS : BalancedSplit) (MO : MembershipOracle)
    (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (P : ShellCoW.PointFilterCode PF) (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {ρ PB : ℕ} (hnρ : n ≤ ρ)
    (hPB : PointFilterTimeLe P w G G' SO.c b₀ ρ PB) {r'' : Req n n'} {s : LatticeCoState n n'}
    {a : Ans n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inl s) a) :
    (UnwindW.coRepLatticeTransitionCode (G := G) (G' := G') CV CH P).resumeTime w s a ≤
      latticeStepBound CV.c CH.c n n' ρ (latticeStepHt SO.c n n' b₀) PB := by
  rcases a with _ | C
  · rw [resumeTime_none]
    unfold latticeStepBound resumeRestBound
    omega
  · have h₁ := resumeTime_le_rest_of_lipExecResume BS MO GO SO CV CH P hG hG' h2 hGH hGH' w hnρ h
    have h₂ := unwindTime_le_of_lipExecResume BS MO GO SO CV P hPV hPF hG hG' h2 hGH hGH' w hnρ hPB
      h
    unfold latticeStepBound
    omega

/-- **The lattice transitions of `lipCode`** (`TopLevelW.lipCode`, whose dispatcher adds `40` to
the lattice step's bounds): every executed start transition on a lattice request costs at most
`latticeStepBound CV.c CH.c n n' (max n n') H PB + 40` instructions. -/
theorem lipCode_startTime_lattice_le (BS : BalancedSplit) (MO : MembershipOracle)
    {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w PB : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.lattice B B')) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).startTime w (.lattice B B') ≤
      latticeStepBound CV.c CH.c n n' (max n n') (latticeStepHt SO.c n n' b₀) PB + 40 :=
  Nat.add_le_add_right (startTime_le_latticeStepBound BS MO GO SO CV CH P hG hG' h2 hGH hGH' w PB h)
    40

/-- **The lattice transitions of `lipCode`**: every executed resume transition of a suspended
lattice step costs at most `latticeStepBound CV.c CH.c n n' ρ H PB + 40` instructions, under the
hypotheses of `resumeTime_le_latticeStepBound`. -/
theorem lipCode_resumeTime_inl_le (BS : BalancedSplit) (MO : MembershipOracle)
    {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {ρ PB : ℕ} (hnρ : n ≤ ρ) (hPB : PointFilterTimeLe P w G G' SO.c b₀ ρ PB) {r'' : Req n n'}
    {s : LatticeCoState n n'} {a : Ans n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' (Sum.inl s) a) :
    (TopLevelW.lipCode BS MO CV CH CS CG P S).resumeTime w (Sum.inl s) a ≤
      latticeStepBound CV.c CH.c n n' ρ (latticeStepHt SO.c n n' b₀) PB + 40 :=
  Nat.add_le_add_right
    (resumeTime_le_latticeStepBound BS MO GO SO CV CH P hPV hPF hG hG' h2 hGH hGH' w hnρ hPB h) 40

end WordRAM.LatticeStepBounds

end SingleExponentialLIP
