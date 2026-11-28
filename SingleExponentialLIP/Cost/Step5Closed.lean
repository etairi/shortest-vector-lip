import SingleExponentialLIP.Cost.PolyB.Step5
import SingleExponentialLIP.Cost.ShellStepClosed

/-!
# The transitions of Step 5 in closed form (Eqs. (15)–(17), Lemmas 5, 8, 17, Theorem 3)

`Cost/Step5Bounds.lean` bounds every executed start and resume transition of the Step 5 code of
Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* (§3.3, "Spanning stars") by `step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM`, an
explicit composition of the library's cost functions, linear in the point filter's bound `PB` and
the table routine's bound `BM` (`step5Bound_eq_add`); `Cost/Step5Bounds4.lean` discharges `BM` by
`mtabBound …` (`mtabTimeLe_mtabSpec`), and `subTimeLe_ofStep4_full` uses both at `A = blockA n`,
`T = 2^{32 n}` (Eq. (34)), `H = shellHt c n n' b₀`, `(dL, mL) = (n, 4^{n+1} + 2 n²)`. This file puts
them in closed form, as `Cost/ShellStepClosed.lean` and `Cost/Step4Closed.lean` do for the shell
step and Step 4, with the growth classes of `Cost/PolyB.lean` and the compositional lemmas
`Step5Bounds.step5Bound_polyB`, `Step5Bounds.mtabBound_polyB`, `Step5Bounds.centDig_polyB`
(`Cost/PolyB/Step5.lean`).

## Main results

* `step5Bound_congr_code`, `mtabBound_congr_code`: the bounds depend on the membership code `MC`
  only through its constant `MC.c` (it enters only through `citedPolyBound MC.c` in `PruneW`).
* `mtabBound_eq_add`: `mtabBound` is linear in `PB`, with coefficient `4 A² (A + 1)`.
* **`step5Bound_closedForm_add`**: for all constants `cH` (of the [KB79] code) and `cM` (of the
  membership code) there are `C`, `e` such that for every membership code `MC` with `MC.c = cM`,
  `step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
  C (2^{n + n' + d} (A + T + H + m + h + dL + mL + FH + mP + βP + 1))^e + (6 T A + 1) PB + 2 BM`
  (the exact linear part of `step5Bound_eq_add`); with named constants `step5Bound_le_closedForm`.
* **`step5Bound_heights_le`**: at the arguments of `subTimeLe_ofStep4_full` (with
  `BM := mtabBound …`), with `E = step5TransExp cH MC.c`,
  `step5Bound … ≤ 2^{E (n + n' + d + cO + 1)} (b₀ + 1)^E (m + h + FH + mP + βP + 1)^E +
  step5PBCoeff n · PB`, where the coefficient
  `step5PBCoeff n = 6 · 2^{32 n} · blockA n + 1 + 8 (blockA n)² (blockA n + 1)` of `PB` is exact
  (`step5Bound_mtab_eq`) and at most `2^{33 n + 7}` (`step5PBCoeff_le`).
* `step5Bound_heights_le_of_le`: for a rank bound `d ≤ n`, the same with exponent `2 E` and
  `2^{2E (n + n' + cO + 1)}`.

## Findings of the growth analysis

* **The rank bound `d` occurs in an exponent**, so the closed form cannot be polynomial in it
  (`three_pow_le_step5Bound`: `3^d ≤ step5Bound …` for `T ≥ 1`): the merge of Lemma 17
  (`mergeBound` → `MergeW.time` → `MatPruneW.time MC (G + N) d …` →
  `PruneW.time MC (3^d) …` and `PermOf3ListW.time … d …`) prunes generators by the membership
  oracle on the `3^d` points of `(ℤ/3ℤ)^d` (the faithful action of Lemma 8). This is the growth the
  paper allows for a rank `d ≤ n` (`3^d ≤ 2^{2n}`), but the parameter `d` of `CosetBd d m h` must be
  instantiated by a rank bound (such as `n`), not by a height-like `2^{O(n)} poly(b₀)` bound; the
  other parameters `m`, `h`, `FH`, `mP`, `βP` occur only polynomially. In the gluing steps the
  pruning runs on `3^n` points (`MatPruneW.time MC mP n βP` in `glue2Bound`), with the dimension
  `n` in the exponent.
* Otherwise no cost grows faster than the paper allows: the tuple loop runs `T = 2^{32 n}` tuples
  (Eq. (34)), the table routine `(blockA n)²` pairs, and every per-item cost is polynomial; the
  point filter is called at most `6 T A + 1 + 8 A² (A + 1)` times per transition (`A = blockA n`).

## Notes

The constants come from the existential statements of `Cost/PolyB.lean` (they are not computed);
`step5Const`, `step5Exp`, `step5HtConst`, `step5HtExp` and `step5TransExp` choose them.
-/

namespace SingleExponentialLIP.WordRAM.Step5Bounds

open Cslib.WordRAM Algorithm
open SingleExponentialLIP.ShellStepBounds (shellHt shellHt_add_one_le)

/-! ### The membership code and the linear parameters -/

/-- **`step5Bound` depends on the membership code only through its constant**: the code enters only
through `PruneW` (`citedPolyBound MC.c …`), in the gluing steps and the merge. -/
theorem step5Bound_congr_code {MO₁ MO₂ : MembershipOracle} (MC₁ : MembershipCode MO₁)
    (MC₂ : MembershipCode MO₂) (hc : MC₁.c = MC₂.c)
    (cH n n' A T H d m h dL mL FH mP βP PB BM : ℕ) :
    step5Bound cH MC₁ n n' A T H d m h dL mL FH mP βP PB BM =
      step5Bound cH MC₂ n n' A T H d m h dL mL FH mP βP PB BM := by
  simp only [step5Bound, enterBound, starBound, tupStepBound, glueFoldBound, glueStepBound,
    glueStepAllocBound, glue2Bound, glue2AllocBound, mergeBound, MergeW.time, MergeW.mainTime,
    MergeW.alloc, MatPruneW.time, MatPruneW.alloc, PruneW.time, PruneW.bodyTime, PruneW.alloc, hc]

/-- **`mtabBound` depends on the membership code only through its constant** (as
`step5Bound_congr_code`, through the gluing steps). -/
theorem mtabBound_congr_code {MO₁ MO₂ : MembershipOracle} (MC₁ : MembershipCode MO₁)
    (MC₂ : MembershipCode MO₂) (hc : MC₁.c = MC₂.c) (cH n n' A H NA dB mS d m h mP βP PB : ℕ) :
    mtabBound cH MC₁ n n' A H NA dB mS d m h mP βP PB =
      mtabBound cH MC₂ n n' A H NA dB mS d m h mP βP PB := by
  simp only [mtabBound, pairBound, glueStepBound, glueStepAllocBound, glue2Bound, glue2AllocBound,
    MatPruneW.time, MatPruneW.alloc, PruneW.time, PruneW.bodyTime, PruneW.alloc, hc]

/-- **`mtabBound` is linear in the point filter bound `PB`**, with coefficient `4 A² (A + 1)` (two
point filter calls per gluing step, at most `A + 1` steps per pair, `A²` pairs counted twice). -/
theorem mtabBound_eq_add (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A H NA dB mS d m h mP βP PB : ℕ) :
    mtabBound cH MC n n' A H NA dB mS d m h mP βP PB =
      mtabBound cH MC n n' A H NA dB mS d m h mP βP 0 + 4 * (A * (A * (A + 1))) * PB := by
  unfold mtabBound pairBound glueStepBound glueStepAllocBound glue2Bound glue2AllocBound
  ring

/-! ### The closed form of `step5Bound` -/

/-- The arguments of `step5Bound` other than the code data and the linear parameters `PB`, `BM`:
the domain of the closed form `step5Bound_closedForm_add`. -/
structure Step5ClosedArgs where
  /-- The dimension of the source side. -/
  n : ℕ
  /-- The dimension of the target side. -/
  n' : ℕ
  /-- The number of points per side and of pivots. -/
  A : ℕ
  /-- The number of tuple trials. -/
  T : ℕ
  /-- The height of the data of the shells. -/
  H : ℕ
  /-- The rank bound of the cosets met. -/
  d : ℕ
  /-- The bound on their numbers of generators. -/
  m : ℕ
  /-- The bound on their heights. -/
  h : ℕ
  /-- The rank bound of the answers of the star lattice requests. -/
  dL : ℕ
  /-- The bound on their numbers of generators. -/
  mL : ℕ
  /-- The height bound of the filtered cosets. -/
  FH : ℕ
  /-- The bound on the numbers of generators of the point filter's outputs. -/
  mP : ℕ
  /-- The bit bound of the point filter's outputs. -/
  βP : ℕ

/-- The size of the closed form of `step5Bound`:
`2^{n + n' + d} (A + T + H + m + h + dL + mL + FH + mP + βP + 1)`. The dimensions `n`, `n'` and the
rank bound `d` are logarithmic in it, the other arguments polynomial. -/
def step5ClosedSize (a : Step5ClosedArgs) : ℕ :=
  2 ^ (a.n + a.n' + a.d) * (a.A + a.T + a.H + a.m + a.h + a.dL + a.mL + a.FH + a.mP + a.βP + 1)

/-- `step5ClosedSize` at explicit arguments. -/
theorem step5ClosedSize_mk (n n' A T H d m h dL mL FH mP βP : ℕ) :
    step5ClosedSize ⟨n, n', A, T, H, d, m, h, dL, mL, FH, mP, βP⟩ =
      2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1) :=
  rfl

/-- `2^k ≤ step5ClosedSize a` for `k ≤ n + n' + d`. -/
theorem two_pow_le_step5ClosedSize (a : Step5ClosedArgs) {k : ℕ} (hk : k ≤ a.n + a.n' + a.d) :
    2 ^ k ≤ step5ClosedSize a := by
  unfold step5ClosedSize
  calc 2 ^ k ≤ 2 ^ (a.n + a.n' + a.d) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Every argument of the polynomial part is at most `step5ClosedSize a`. -/
theorem le_step5ClosedSize (a : Step5ClosedArgs) {x : ℕ}
    (hx : x ≤ a.A + a.T + a.H + a.m + a.h + a.dL + a.mL + a.FH + a.mP + a.βP) :
    x ≤ step5ClosedSize a := by
  unfold step5ClosedSize
  calc x ≤ a.A + a.T + a.H + a.m + a.h + a.dL + a.mL + a.FH + a.mP + a.βP + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow

/-- **`step5Bound` (at `PB = BM = 0`) is polynomial in `step5ClosedSize`**, for every constant
`cH` and membership code `MC`. -/
theorem step5Bound_polyB_step5ClosedSize (cH : ℕ) {MO : MembershipOracle}
    (MC : MembershipCode MO) :
    PolyB step5ClosedSize (fun a : Step5ClosedArgs =>
      step5Bound cH MC a.n a.n' a.A a.T a.H a.d a.m a.h a.dL a.mL a.FH a.mP a.βP 0 0) :=
  step5Bound_polyB cH MC (LogB.of_two_pow_le fun a => two_pow_le_step5ClosedSize a (by omega))
    (LogB.of_two_pow_le fun a => two_pow_le_step5ClosedSize a (by omega)).polyB
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (LogB.of_two_pow_le fun a => two_pow_le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.of_le_size fun a => le_step5ClosedSize a (by omega))
    (PolyB.const 0) (PolyB.const 0)

/-- **The closed form of `step5Bound` for one membership code**: there are `C`, `e` with
`step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
C (2^{n + n' + d} (A + T + H + m + h + dL + mL + FH + mP + βP + 1))^e + (6 T A + 1) PB + 2 BM`. -/
theorem step5Bound_closedForm_add_of_code (cH : ℕ) {MO : MembershipOracle}
    (MC : MembershipCode MO) : ∃ C e : ℕ, ∀ n n' A T H d m h dL mL FH mP βP PB BM : ℕ,
      step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
        C * (2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1)) ^ e +
          (6 * (T * A) + 1) * PB + 2 * BM := by
  obtain ⟨C, e, hb⟩ := step5Bound_polyB_step5ClosedSize cH MC
  refine ⟨C * 2 ^ e, e, fun n n' A T H d m h dL mL FH mP βP PB BM => ?_⟩
  rw [step5Bound_eq_add]
  have h1 := hb ⟨n, n', A, T, H, d, m, h, dL, mL, FH, mP, βP⟩
  rw [step5ClosedSize_mk] at h1
  have hs : 1 ≤ 2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1) :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
  have h3 : step5Bound cH MC n n' A T H d m h dL mL FH mP βP 0 0 ≤
      C * 2 ^ e * (2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1)) ^ e := by
    calc step5Bound cH MC n n' A T H d m h dL mL FH mP βP 0 0 ≤
          C * (2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1) + 1) ^ e := h1
      _ ≤ C * (2 * (2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1))) ^ e :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) e)
      _ = C * 2 ^ e *
            (2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1)) ^ e := by
          rw [mul_pow, mul_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_right h3 _) _

/-- **The closed form of `step5Bound`**, uniform in the membership code: for all constants `cH`,
`cM` there are `C`, `e` such that for every membership code `MC` with `MC.c = cM`,
`step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
C (2^{n + n' + d} (A + T + H + m + h + dL + mL + FH + mP + βP + 1))^e + (6 T A + 1) PB + 2 BM` for
all arguments. -/
theorem step5Bound_closedForm_add (cH cM : ℕ) : ∃ C e : ℕ,
    ∀ {MO : MembershipOracle} (MC : MembershipCode MO), MC.c = cM →
      ∀ n n' A T H d m h dL mL FH mP βP PB BM : ℕ,
        step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
          C * (2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1)) ^ e +
            (6 * (T * A) + 1) * PB + 2 * BM := by
  by_cases hex : ∃ (MO : MembershipOracle) (MC : MembershipCode MO), MC.c = cM
  · obtain ⟨MO₀, MC₀, h₀⟩ := hex
    obtain ⟨C, e, hb⟩ := step5Bound_closedForm_add_of_code cH MC₀
    refine ⟨C, e, fun MC hc n n' A T H d m h dL mL FH mP βP PB BM => ?_⟩
    rw [step5Bound_congr_code MC MC₀ (hc.trans h₀.symm)]
    exact hb n n' A T H d m h dL mL FH mP βP PB BM
  · exact ⟨0, 0, fun {MO} MC hc => absurd ⟨MO, MC, hc⟩ hex⟩

/-- The constant `C` of the closed form of `step5Bound` (`step5Bound_closedForm_add`). -/
noncomputable def step5Const (cH cM : ℕ) : ℕ :=
  (step5Bound_closedForm_add cH cM).choose

/-- The exponent `e` of the closed form of `step5Bound` (`step5Bound_closedForm_add`). -/
noncomputable def step5Exp (cH cM : ℕ) : ℕ :=
  (step5Bound_closedForm_add cH cM).choose_spec.choose

/-- **The closed form of `step5Bound` with named constants**: with `C = step5Const cH MC.c` and
`e = step5Exp cH MC.c`, `step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
C (2^{n + n' + d} (A + T + H + m + h + dL + mL + FH + mP + βP + 1))^e + (6 T A + 1) PB + 2 BM`. -/
theorem step5Bound_le_closedForm (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' A T H d m h dL mL FH mP βP PB BM : ℕ) :
    step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
      step5Const cH MC.c *
          (2 ^ (n + n' + d) * (A + T + H + m + h + dL + mL + FH + mP + βP + 1)) ^
            step5Exp cH MC.c +
        (6 * (T * A) + 1) * PB + 2 * BM :=
  (step5Bound_closedForm_add cH MC.c).choose_spec.choose_spec MC rfl n n' A T H d m h dL mL FH mP βP
    PB BM

/-! ### The rank bound is in an exponent -/

/-- **`step5Bound` is at least `3^d`** as soon as there is a tuple (`T ≥ 1`): the merge of
Lemma 17 (`mergeBound`, `MergeW.mainTime`) computes the permutations of its `T m + T` generators
on the `3^d` points of `(ℤ/3ℤ)^d` (`MatPruneW.time`, `PermOf3ListW.time`, `PermOf3W.time`, the
faithful action of Lemma 8). Hence no bound polynomial in the rank bound `d` exists, and `d` enters
the closed forms through `2^{… + d + …}`. -/
theorem three_pow_le_step5Bound (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    {T : ℕ} (hT : 1 ≤ T) (n n' A H d m h dL mL FH mP βP PB BM : ℕ) :
    3 ^ d ≤ step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM := by
  have h1 : ∀ L, 3 ^ d ≤ PermOf3W.time d L := fun L => by
    unfold PermOf3W.time
    have : 3 ^ d ≤ 3 ^ d * (PermOf3W.mainBodyTime d + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : ∀ k L, 1 ≤ k → 3 ^ d ≤ PermOf3ListW.time k d L := fun k L hk => by
    unfold PermOf3ListW.time
    have := h1 L
    have : PermOf3W.time d L + 11 ≤ k * (PermOf3W.time d L + 11) := Nat.le_mul_of_pos_left _ hk
    omega
  have h3 : 3 ^ d ≤ mergeBound MC n' d h m T := by
    unfold mergeBound MergeW.time MergeW.mainTime MatPruneW.time
    have := h2 (T * m + T) (max (2 * h) (relK n' d h)) (by omega)
    omega
  unfold step5Bound enterBound
  omega

/-! ### The Step 5 transitions at the arguments of `subTimeLe_ofStep4_full` -/

/-- **The number of point filter calls charged to one Step 5 transition** at the arguments of
`subTimeLe_ofStep4_full`: `6 T A + 1` in `step5Bound` (`step5Bound_eq_add`) and `2 · 4 A² (A + 1)`
through the table routine's bound (`mtabBound_eq_add`), at `A = blockA n`, `T = 2^{32 n}`. -/
def step5PBCoeff (n : ℕ) : ℕ :=
  6 * (2 ^ (32 * n) * blockA n) + 1 + 8 * (blockA n * (blockA n * (blockA n + 1)))

/-- `blockA n + 1 ≤ 2 · 2^n` (`blockA n = 2 (2^n − 1)`). -/
theorem step5Closed_blockA_succ_le (n : ℕ) : blockA n + 1 ≤ 2 * 2 ^ n := by
  unfold blockA
  have := Nat.one_le_two_pow (n := n)
  omega

/-- **`step5PBCoeff n ≤ 2^{33 n + 7}`**. -/
theorem step5PBCoeff_le (n : ℕ) : step5PBCoeff n ≤ 2 ^ (33 * n + 7) := by
  have hA : blockA n + 1 ≤ 2 * 2 ^ n := step5Closed_blockA_succ_le n
  have hX : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e1 : 2 ^ (32 * n) * 2 ^ n = 2 ^ (33 * n) := by rw [← pow_add]; congr 1; ring
  have e2 : 2 ^ (33 * n + 7) = 128 * 2 ^ (33 * n) := by rw [pow_add]; ring
  have h1 : 2 ^ (32 * n) * blockA n ≤ 2 * 2 ^ (33 * n) := by
    calc 2 ^ (32 * n) * blockA n ≤ 2 ^ (32 * n) * (2 * 2 ^ n) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 2 ^ (33 * n) := by rw [← e1]; ring
  have h3 : 2 ^ n * (2 ^ n * 2 ^ n) ≤ 2 ^ (33 * n) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : blockA n * (blockA n * (blockA n + 1)) ≤ 8 * 2 ^ (33 * n) := by
    calc blockA n * (blockA n * (blockA n + 1)) ≤ (2 * 2 ^ n) * ((2 * 2 ^ n) * (2 * 2 ^ n)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hA)
      _ = 8 * (2 ^ n * (2 ^ n * 2 ^ n)) := by ring
      _ ≤ 8 * 2 ^ (33 * n) := Nat.mul_le_mul_left 8 h3
  have h4 : 1 ≤ 2 ^ (33 * n) := Nat.one_le_two_pow
  unfold step5PBCoeff
  rw [e2]
  omega

/-- **The Step 5 transitions at the arguments of `subTimeLe_ofStep4_full`, without the point
filter**: `step5Bound … 0 0 + 2 mtabBound … 0` at `A = blockA n`, `T = 2^{32 n}`, `dL = n`,
`mL = 4^{n+1} + 2 n²`, with the table routine's `NA = (blockA n)³` stored answers and digit bound
`dB = centDig n n' (blockA n) H`. -/
def step5HtCore (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' d H m h FH mP βP : ℕ) : ℕ :=
  step5Bound cH MC n n' (blockA n) (2 ^ (32 * n)) H d m h n (4 ^ (n + 1) + 2 * (n * n)) FH mP βP
      0 0 +
    2 * mtabBound cH MC n n' (blockA n) H (blockA n * (blockA n * blockA n))
      (centDig n n' (blockA n) H) (4 ^ (n + 1) + 2 * (n * n)) d m h mP βP 0

/-- **The Step 5 bound at the arguments of `subTimeLe_ofStep4_full` splits exactly** into
`step5HtCore` and `step5PBCoeff n · PB`,
`step5PBCoeff n = 6 · 2^{32 n} · blockA n + 1 + 8 (blockA n)² (blockA n + 1)`
(`step5Bound_eq_add`, `mtabBound_eq_add`). -/
theorem step5Bound_mtab_eq (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' d H m h FH mP βP PB : ℕ) :
    step5Bound cH MC n n' (blockA n) (2 ^ (32 * n)) H d m h n (4 ^ (n + 1) + 2 * (n * n)) FH mP βP
        PB (mtabBound cH MC n n' (blockA n) H (blockA n * (blockA n * blockA n))
          (centDig n n' (blockA n) H) (4 ^ (n + 1) + 2 * (n * n)) d m h mP βP PB) =
      step5HtCore cH MC n n' d H m h FH mP βP +
        step5PBCoeff n * PB := by
  rw [step5Bound_eq_add, mtabBound_eq_add]
  unfold step5HtCore step5PBCoeff
  ring

/-- `step5HtCore` depends on the membership code only through its constant. -/
theorem step5HtCore_congr_code {MO₁ MO₂ : MembershipOracle} (MC₁ : MembershipCode MO₁)
    (MC₂ : MembershipCode MO₂) (hc : MC₁.c = MC₂.c) (cH n n' d H m h FH mP βP : ℕ) :
    step5HtCore cH MC₁ n n' d H m h FH mP βP = step5HtCore cH MC₂ n n' d H m h FH mP βP := by
  unfold step5HtCore
  rw [step5Bound_congr_code MC₁ MC₂ hc, mtabBound_congr_code MC₁ MC₂ hc]

/-- **`step5HtCore` is polynomial** for a `LogB` dimension `n` and rank bound `d`, and `PolyB`
`n'`, `H`, `m`, `h`, `FH`, `mP`, `βP` (`T = 2^{32 n}`, `blockA n` and `4^{n+1}` are polynomial for a
logarithmic `n`). -/
theorem step5HtCore_polyB {α : Type*} {sz : SizeFun α} (cH : ℕ) {MO : MembershipOracle}
    (MC : MembershipCode MO) {n n' d H m h FH mP βP : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hd : LogB sz d) (hH : PolyB sz H) (hm : PolyB sz m) (hh : PolyB sz h)
    (hFH : PolyB sz FH) (hmP : PolyB sz mP) (hβP : PolyB sz βP) :
    PolyB sz (fun x =>
      step5HtCore cH MC (n x) (n' x) (d x) (H x) (m x) (h x) (FH x) (mP x) (βP x)) := by
  unfold step5HtCore
  fun_prop

/-- The parameters of the Step 5 transitions at the heights of Lemma 20: the dimensions `n`, `n'`,
the rank bound `d`, the height `H` of the shell data and the bounds `m`, `h`, `FH`, `mP`, `βP` of
the cosets met (the domain of `step5HtCore_closed`). -/
structure Step5HtArgs where
  /-- The dimension of the source side. -/
  n : ℕ
  /-- The dimension of the target side. -/
  n' : ℕ
  /-- The rank bound of the cosets met. -/
  d : ℕ
  /-- The height of the data of the shells. -/
  H : ℕ
  /-- The bound on the numbers of generators of the cosets met. -/
  m : ℕ
  /-- The bound on their heights. -/
  h : ℕ
  /-- The height bound of the filtered cosets. -/
  FH : ℕ
  /-- The bound on the numbers of generators of the point filter's outputs. -/
  mP : ℕ
  /-- The bit bound of the point filter's outputs. -/
  βP : ℕ

/-- The size on `Step5HtArgs`: `2^{n + n' + d} (H + 1) (m + h + FH + mP + βP + 1)`. -/
def step5HtSize (a : Step5HtArgs) : ℕ :=
  2 ^ (a.n + a.n' + a.d) * (a.H + 1) * (a.m + a.h + a.FH + a.mP + a.βP + 1)

/-- `step5HtSize` at explicit arguments. -/
theorem step5HtSize_mk (n n' d H m h FH mP βP : ℕ) :
    step5HtSize ⟨n, n', d, H, m, h, FH, mP, βP⟩ =
      2 ^ (n + n' + d) * (H + 1) * (m + h + FH + mP + βP + 1) :=
  rfl

/-- `2^k ≤ step5HtSize a` for `k ≤ n + n' + d`. -/
theorem two_pow_le_step5HtSize (a : Step5HtArgs) {k : ℕ} (hk : k ≤ a.n + a.n' + a.d) :
    2 ^ k ≤ step5HtSize a := by
  unfold step5HtSize
  calc 2 ^ k ≤ 2 ^ (a.n + a.n' + a.d) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ 2 ^ (a.n + a.n' + a.d) * (a.H + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The height `H` is at most `step5HtSize a`. -/
theorem height_le_step5HtSize (a : Step5HtArgs) : a.H ≤ step5HtSize a := by
  unfold step5HtSize
  calc a.H ≤ a.H + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.n + a.n' + a.d) * (a.H + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Each of `m`, `h`, `FH`, `mP`, `βP` is at most `step5HtSize a`. -/
theorem le_step5HtSize (a : Step5HtArgs) {x : ℕ} (hx : x ≤ a.m + a.h + a.FH + a.mP + a.βP) :
    x ≤ step5HtSize a := by
  unfold step5HtSize
  calc x ≤ a.m + a.h + a.FH + a.mP + a.βP + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _))

/-- `step5HtCore` is polynomial in `step5HtSize`. -/
theorem step5HtCore_polyB_step5HtSize (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO) :
    PolyB step5HtSize (fun a : Step5HtArgs =>
      step5HtCore cH MC a.n a.n' a.d a.H a.m a.h a.FH a.mP a.βP) :=
  step5HtCore_polyB cH MC (LogB.of_two_pow_le fun a => two_pow_le_step5HtSize a (by omega))
    (LogB.of_two_pow_le fun a => two_pow_le_step5HtSize a (by omega)).polyB
    (LogB.of_two_pow_le fun a => two_pow_le_step5HtSize a (by omega))
    (PolyB.of_le_size height_le_step5HtSize)
    (PolyB.of_le_size fun a => le_step5HtSize a (by omega))
    (PolyB.of_le_size fun a => le_step5HtSize a (by omega))
    (PolyB.of_le_size fun a => le_step5HtSize a (by omega))
    (PolyB.of_le_size fun a => le_step5HtSize a (by omega))
    (PolyB.of_le_size fun a => le_step5HtSize a (by omega))

/-- **`step5HtCore` in polynomial form**, uniform in the membership code: for all constants `cH`,
`cM` there are `C`, `e` with `step5HtCore cH MC n n' d H m h FH mP βP ≤
C (2^{n + n' + d} (H + 1) (m + h + FH + mP + βP + 1) + 1)^e` for every membership code `MC` with
`MC.c = cM`. -/
theorem step5HtCore_closed (cH cM : ℕ) : ∃ C e : ℕ,
    ∀ {MO : MembershipOracle} (MC : MembershipCode MO), MC.c = cM →
      ∀ n n' d H m h FH mP βP : ℕ, step5HtCore cH MC n n' d H m h FH mP βP ≤
        C * (2 ^ (n + n' + d) * (H + 1) * (m + h + FH + mP + βP + 1) + 1) ^ e := by
  by_cases hex : ∃ (MO : MembershipOracle) (MC : MembershipCode MO), MC.c = cM
  · obtain ⟨MO₀, MC₀, h₀⟩ := hex
    obtain ⟨C, e, hb⟩ := step5HtCore_polyB_step5HtSize cH MC₀
    refine ⟨C, e, fun MC hc n n' d H m h FH mP βP => ?_⟩
    rw [step5HtCore_congr_code MC MC₀ (hc.trans h₀.symm), ← step5HtSize_mk n n' d H m h FH mP βP]
    exact hb ⟨n, n', d, H, m, h, FH, mP, βP⟩
  · exact ⟨0, 0, fun {MO} MC hc => absurd ⟨MO, MC, hc⟩ hex⟩

/-- The constant `C` of `step5HtCore_closed`. -/
noncomputable def step5HtConst (cH cM : ℕ) : ℕ :=
  (step5HtCore_closed cH cM).choose

/-- The exponent `e` of `step5HtCore_closed`. -/
noncomputable def step5HtExp (cH cM : ℕ) : ℕ :=
  (step5HtCore_closed cH cM).choose_spec.choose

/-- `step5HtCore_closed` with named constants. -/
theorem step5HtCore_le (cH : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' d H m h FH mP βP : ℕ) :
    step5HtCore cH MC n n' d H m h FH mP βP ≤
      step5HtConst cH MC.c *
        (2 ^ (n + n' + d) * (H + 1) * (m + h + FH + mP + βP + 1) + 1) ^ step5HtExp cH MC.c :=
  (step5HtCore_closed cH MC.c).choose_spec.choose_spec MC rfl n n' d H m h FH mP βP

/-- The arithmetic of the Step 5 transitions at the heights of Lemma 20: for `N + 1 ≤ M` and
`H + 1 ≤ 2^{2300 M} (b₀ + 1)`, `C (2^N (H + 1) (P + 1) + 1)^e ≤
2^{E M} (b₀ + 1)^E (P + 1)^E` with `E = C + 2301 e`. -/
theorem step5Closed_arith {C e M N H P b₀ : ℕ} (hN : N + 1 ≤ M)
    (hH : H + 1 ≤ 2 ^ (2300 * M) * (b₀ + 1)) :
    C * (2 ^ N * (H + 1) * (P + 1) + 1) ^ e ≤
      2 ^ ((C + 2301 * e) * M) * (b₀ + 1) ^ (C + 2301 * e) * (P + 1) ^ (C + 2301 * e) := by
  have hM : 1 ≤ M := by omega
  have hpos : 1 ≤ 2 ^ N * (H + 1) * (P + 1) :=
    Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)) (Nat.succ_pos _)
  have hX : 2 ^ N * (H + 1) * (P + 1) + 1 ≤ 2 ^ (2301 * M) * (b₀ + 1) * (P + 1) := by
    have hN' : 2 ^ (N + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hN
    calc 2 ^ N * (H + 1) * (P + 1) + 1 ≤ 2 ^ (N + 1) * (H + 1) * (P + 1) := by
          rw [pow_succ]
          have e1 : 2 ^ N * 2 * (H + 1) * (P + 1) = 2 * (2 ^ N * (H + 1) * (P + 1)) := by ring
          rw [e1]
          omega
      _ ≤ 2 ^ M * (2 ^ (2300 * M) * (b₀ + 1)) * (P + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hN' hH)
      _ = 2 ^ (2301 * M) * (b₀ + 1) * (P + 1) := by
          rw [show 2301 * M = M + 2300 * M by ring, pow_add]
          ring
  have hC : C ≤ 2 ^ (C * M) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hM))
  have he : e ≤ C + 2301 * e := by omega
  calc C * (2 ^ N * (H + 1) * (P + 1) + 1) ^ e ≤
        2 ^ (C * M) * (2 ^ (2301 * M) * (b₀ + 1) * (P + 1)) ^ e :=
        Nat.mul_le_mul hC (Nat.pow_le_pow_left hX e)
    _ = 2 ^ ((C + 2301 * e) * M) * (b₀ + 1) ^ e * (P + 1) ^ e := by
        rw [mul_pow, mul_pow, ← pow_mul,
          show (C + 2301 * e) * M = C * M + 2301 * M * e by ring, pow_add]
        ring
    _ ≤ 2 ^ ((C + 2301 * e) * M) * (b₀ + 1) ^ (C + 2301 * e) * (P + 1) ^ (C + 2301 * e) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) he))
          (Nat.pow_le_pow_right (Nat.succ_pos _) he)

/-- The exponent of the Step 5 transitions in single-exponential form:
`step5HtConst + 2301 step5HtExp`. It depends only on the constants `cH` of the [KB79] code and
`cM` of the membership code. -/
noncomputable def step5TransExp (cH cM : ℕ) : ℕ :=
  step5HtConst cH cM + 2301 * step5HtExp cH cM

/-- **The Step 5 bound at the heights of Lemma 20, in single-exponential form**: at the arguments
of `subTimeLe_ofStep4_full` (`A = blockA n`, `T = 2^{32 n}`, `H = shellHt cO n n' b₀`,
`(dL, mL) = (n, 4^{n+1} + 2 n²)`, `BM = mtabBound …` with `(blockA n)³` stored answers and
`centDig n n' (blockA n) H` digits), with `E = step5TransExp cH MC.c`,
`step5Bound … ≤ 2^{E (n + n' + d + cO + 1)} (b₀ + 1)^E (m + h + FH + mP + βP + 1)^E +
step5PBCoeff n · PB` (the exact number `6 · 2^{32 n} · blockA n + 1 + 8 (blockA n)² (blockA n + 1)`
of point filter calls, at most `2^{33 n + 7}` by `step5PBCoeff_le`). The rank bound `d` is in the
exponent (the merge of Lemma 17 prunes on `3^d` points). -/
theorem step5Bound_heights_le (cH cO : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    (n n' b₀ d m h FH mP βP PB : ℕ) :
    step5Bound cH MC n n' (blockA n) (2 ^ (32 * n)) (shellHt cO n n' b₀) d m h n
        (4 ^ (n + 1) + 2 * (n * n)) FH mP βP PB
        (mtabBound cH MC n n' (blockA n) (shellHt cO n n' b₀) (blockA n * (blockA n * blockA n))
          (centDig n n' (blockA n) (shellHt cO n n' b₀)) (4 ^ (n + 1) + 2 * (n * n)) d m h mP βP
          PB) ≤
      2 ^ (step5TransExp cH MC.c * (n + n' + d + cO + 1)) * (b₀ + 1) ^ step5TransExp cH MC.c *
          (m + h + FH + mP + βP + 1) ^ step5TransExp cH MC.c +
        step5PBCoeff n * PB := by
  rw [step5Bound_mtab_eq]
  have h1 := step5HtCore_le cH MC n n' d (shellHt cO n n' b₀) m h FH mP βP
  have hH : shellHt cO n n' b₀ + 1 ≤ 2 ^ (2300 * (n + n' + d + cO + 1)) * (b₀ + 1) :=
    (shellHt_add_one_le cO n n' b₀).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h2 := step5Closed_arith (C := step5HtConst cH MC.c) (e := step5HtExp cH MC.c)
    (P := m + h + FH + mP + βP) (by omega : n + n' + d + 1 ≤ n + n' + d + cO + 1) hH
  unfold step5TransExp
  exact Nat.add_le_add_right (h1.trans h2) _

/-- **The Step 5 bound at the heights of Lemma 20 for a rank bound `d ≤ n`**: with
`E = step5TransExp cH MC.c`, `step5Bound … ≤ 2^{2E (n + n' + cO + 1)} (b₀ + 1)^{2E}
(m + h + FH + mP + βP + 1)^{2E} + step5PBCoeff n · PB` (arguments as in `step5Bound_heights_le`). -/
theorem step5Bound_heights_le_of_le (cH cO : ℕ) {MO : MembershipOracle} (MC : MembershipCode MO)
    {n d : ℕ} (hd : d ≤ n) (n' b₀ m h FH mP βP PB : ℕ) :
    step5Bound cH MC n n' (blockA n) (2 ^ (32 * n)) (shellHt cO n n' b₀) d m h n
        (4 ^ (n + 1) + 2 * (n * n)) FH mP βP PB
        (mtabBound cH MC n n' (blockA n) (shellHt cO n n' b₀) (blockA n * (blockA n * blockA n))
          (centDig n n' (blockA n) (shellHt cO n n' b₀)) (4 ^ (n + 1) + 2 * (n * n)) d m h mP βP
          PB) ≤
      2 ^ (2 * step5TransExp cH MC.c * (n + n' + cO + 1)) *
            (b₀ + 1) ^ (2 * step5TransExp cH MC.c) *
          (m + h + FH + mP + βP + 1) ^ (2 * step5TransExp cH MC.c) +
        step5PBCoeff n * PB := by
  refine (step5Bound_heights_le cH cO MC n n' b₀ d m h FH mP βP PB).trans
    (Nat.add_le_add_right ?_ _)
  set E := step5TransExp cH MC.c
  have hE : E ≤ 2 * E := by omega
  have hx : E * (n + n' + d + cO + 1) ≤ 2 * E * (n + n' + cO + 1) :=
    calc E * (n + n' + d + cO + 1) ≤ E * (2 * (n + n' + cO + 1)) :=
          Nat.mul_le_mul_left E (by omega)
      _ = 2 * E * (n + n' + cO + 1) := by ring
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hx)
    (Nat.pow_le_pow_right (Nat.succ_pos _) hE)) (Nat.pow_le_pow_right (Nat.succ_pos _) hE)

end SingleExponentialLIP.WordRAM.Step5Bounds
