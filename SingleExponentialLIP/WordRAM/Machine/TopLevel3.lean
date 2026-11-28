import SingleExponentialLIP.WordRAM.Machine.TopLevel2

/-!
# The top level of Algorithm 1.1 on the word RAM, part 3: the rank test

`WordRAM/Machine/TopLevel2.lean` reduces Theorem 1 on the word RAM to the codes of Steps 4 and 5
and a cost hypothesis `hbd` on **every** instance (`compactLatticeIsomorphismTheorem_of_codes`).
That hypothesis cannot hold on instances with `n ≠ n'`: the start bound `LatticeCoW.startTime` of
the lattice step charges the shortest shells of both sides even when the ranks differ (where the
code rejects at once), and at the root `L(ℚⁿ, ℚⁿ')` this charge is exponential in `n'` (the [MV13]
bound), while the target bound `2^{c n} (b + 1)^c` is polynomial in `n'` (`Cost/LatticeStepBounds`,
note "The root start with `n ≠ n'`").

This file adds the rank test of Algorithm 1.1, line 1, to the top-level program: after parsing and
reading the ranks, the program compares `n` and `n'`; for `n ≠ n'` it prints the answer `none`
without running the driver. That is `lipF`'s answer, since `latticeStepF` rejects unequal ranks
(`Algorithm.lipF_eq_none_of_ne`). The rejection path costs `O(b)` instructions and cells (parse,
compare, print), so the cost hypothesis is needed only for instances with `n = n'`.

## The program (`TopW`)

* `body T = (frontC; drive T); back` (the input bases, the request, the driver, the conversion);
  `reject` (the answer `none`, flag `0`, in the input registers of the printer);
* **`pre2 T = (frontA; frontB); if nn = nn' then body T else reject`**, `topCode2 T = pre2 T;
  PrintAnswer`, **`topProgram2 T`** (with `halt` on the printer's result register);
  `topProgram2_eq_codeData` (`rfl`): it depends only on `codeData T`.

## Main results

* `pre2_exec_eq` (as `pre_exec`, one instruction more for the test) and `pre2_exec_ne` (the
  rejection, within `ParseInstance.time b + 39` instructions); `topProgram2_executesList_eq`,
  **`topProgram2_executesList_ne`** (output `encAnswer n n' none` within `rejTime a =
  ParseInstance.time b + 120` instructions, given `rejAlloc a = b + 1 + ParseInstance.alloc b + 8`
  fitting a word).
* `refTopProgram2 CV CH CS CG P D4 D5` (one fixed program), `topProgram2_lipCode` (`rfl`), the
  bounds `lipTime2`, `lipAlloc2` (those of `TopLevel2` plus one instruction for `n = n'`; `rejTime`,
  `rejAlloc` otherwise), and **`lip_executesList2`**.
* **`refTopProgram2_spec`** and **`compactLatticeIsomorphismTheorem_of_codes2`**: as
  `compactLatticeIsomorphismTheorem_of_codes`, with `hbd` required only for instances with
  `n = n'`; the constants become `max (c + 1) 8` and `max k 8` (`Instance.bits_pos`,
  `succ_bits_pow_le_two_pow`: `(b + 1)^k ≤ 2^w` at every width `w ≥ logWidth k (2ⁿ b)`).

No existing file is changed.
-/

namespace SingleExponentialLIP

/-- The encoding of an instance is nonempty (a framed pair): `b ≥ 1`. -/
theorem Instance.bits_pos (a : Instance) : 0 < a.bits := by
  show 0 < (Turing.MultiTapeTM.encPair encSquareRat encSquareRat
    (⟨a.n, a.G⟩, ⟨a.n', a.G'⟩)).length
  rw [Turing.MultiTapeTM.length_encPair]
  omega

/-- At every width `w ≥ logWidth k (2ⁿ b)`, `(b + 1)^k ≤ 2^w`. -/
theorem Instance.succ_bits_pow_le_two_pow (a : Instance) {k w : ℕ}
    (hw : Cslib.WordRAM.logWidth k (2 ^ a.n * a.bits) ≤ w) : (a.bits + 1) ^ k ≤ 2 ^ w := by
  have h₁ : a.bits < 2 ^ (Nat.log 2 a.bits + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h₂ : Nat.log 2 a.bits ≤ Nat.log 2 (2 ^ a.n * a.bits) :=
    Nat.log_mono_right (Nat.le_mul_of_pos_left _ (by positivity))
  have h₃ : a.bits + 1 ≤ 2 ^ (Nat.log 2 (2 ^ a.n * a.bits) + 1) :=
    h₁.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc (a.bits + 1) ^ k ≤ (2 ^ (Nat.log 2 (2 ^ a.n * a.bits) + 1)) ^ k := Nat.pow_le_pow_left h₃ k
    _ = 2 ^ Cslib.WordRAM.logWidth k (2 ^ a.n * a.bits) := by
      rw [← pow_mul, Cslib.WordRAM.logWidth, mul_comm]
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw

namespace Algorithm

/-- **Algorithm 1.1 rejects unequal ranks**: for `n ≠ n'`, the answer `lipF … G G'` is `none`
(the rank test of `latticeStepF` at the top-level lattice call on the input bases, of lengths `n`
and `n'`). -/
theorem lipF_eq_none_of_ne {n n' : ℕ} (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (h : n ≠ n') : lipF PF BS MO HO VO GO SO G G' = none := by
  have hfu : fuelBound n = (6 * n + 1) + 1 := by unfold fuelBound; ring
  have hl : latticeF PF BS MO HO VO GO SO G G' (fuelBound n) (inputBasisF n) (inputBasisF n') =
      none := by
    rw [hfu, latticeF_succ]
    unfold latticeStepF
    rw [length_inputBasisF, length_inputBasisF]
    exact ite_eq_right h
  unfold lipF
  rw [hl, toAnswerF_none]

end Algorithm

namespace WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace TopLevelW

open Algorithm

variable {n n' : ℕ}

namespace TopW

/-! ### The program with the rank test -/

/-- **The main branch**: the input bases, the request and the fuel (`frontC`), the driver phase
and the back. -/
def body {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'} (T : TransitionCode R c) :
    Code .standard (14 + T.r + 277) :=
  (frontC.seq (drive T)).seq back

/-- **The rejection**: the answer `none` (flag `0`) in the input registers of the printer, with
the radix and the frontier. -/
def reject {z : ℕ} : Code .standard (z + 277) := ram[
  qFlag ← zero; qBeta ← beta; qFr ← frontier ]

/-- **The program before the printer, with the rank test** (Algorithm 1.1, line 1): the setup and
the parsing (`frontA`), the environment and the ranks (`frontB`), then `body T` if `n = n'` and
`reject` otherwise. -/
def pre2 {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'} (T : TransitionCode R c) :
    Code .standard (14 + T.r + 277) :=
  (frontA.seq frontB).seq (.branch (.eq nn nn') (body T) reject)

/-- **The top-level code with the rank test**: `pre2 T` and the printer. -/
def topCode2 {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'} (T : TransitionCode R c) :
    Code .standard (14 + T.r + 277) :=
  (pre2 T).seq (PrintAnswer.program.rename (ioBank (by norm_num)))

/-- **The top-level program with the rank test**: `topCode2 T` followed by `halt` on the result
register of the printer. -/
def topProgram2 {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'}
    (T : TransitionCode R c) : Program .standard (14 + T.r + 277) :=
  (topCode2 T).program (ioBank (z := 14 + T.r) (by norm_num) PrintAnswer.res)

/-- **The top-level program with the rank test depends only on the code part of `T`.** -/
theorem topProgram2_eq_codeData {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'}
    (T : TransitionCode R c) :
    topProgram2 T = topProgram2 (refCode (voidCo (Req 0 0)) (codeData T)) :=
  rfl

/-- **The rejection on the word RAM**: three register copies; memory unchanged. -/
theorem reject_exec {z w : ℕ} (x : Data (z + 277)) :
    ∃ y, ExecWithin w (reject (z := z)) x y 3 ∧ y.regs qFlag = x.regs zero ∧
      y.regs qBeta = x.regs beta ∧ y.regs qFr = x.regs frontier ∧ y.mem = x.mem := by
  unfold reject
  wram_exec
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- The cells used by the rejection path: the input, the parsed matrices, the environment and
the empty answer, and the (empty) output. -/
def rejAlloc (a : Instance) : ℕ := a.bits + 1 + ParseInstance.alloc a.bits + 8

/-- The instruction bound of the rejection path (parse, compare, print, `halt`). -/
def rejTime (a : Instance) : ℕ := ParseInstance.time a.bits + 120

set_option maxHeartbeats 8000000 in
/-- **The program before the printer with the rank test, equal ranks**: as `pre_exec`, with one
instruction more for the test. -/
theorem pre2_exec_eq {a : Instance} {c : StepCo (Req a.n a.n') a.n a.n'}
    (T : TransitionCode (LatticeCoW.coRep a.G a.G') c)
    (hreq : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : Req a.n a.n'} {f : ℕ},
      (LatticeCoW.coRep a.G a.G').ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    (hGd : a.G.PosDef) (hGd' : a.G'.PosDef) (hrank : a.n = a.n') {w gas : ℕ}
    {ans : Ans a.n a.n'} (hw : 2 ≤ w)
    (hrun : machineRun c gas (initCfg c.σ a.n a.n') = some ans)
    (hfit : Fits w (preAlloc a T w gas ans)) :
    ∃ y, ExecWithin w (pre2 T) (Data.init (bitWords (encInstance a))) y
        (preTime a T w gas ans + 1) ∧
      AnswerAt w y.mem (y.regs qFlag) (y.regs qPu) (y.regs qPs) (toAnswerF ans) (y.regs qFr) ∧
      y.regs qBeta = radix w ∧ y.regs qFr ≤ preAlloc a T w gas ans := by
  have hpa : preAlloc a T w gas ans = frontAlloc a + fuelBound a.n +
      MachineDriver.alloc T w gas
        (Machine.Config.init (fuelBound a.n) (.lattice (inputBasisF a.n) (inputBasisF a.n'))) +
      ToAnswerW.time a.n a.n' ans := rfl
  have hpt : preTime a T w gas ans = frontTime a +
      (MachineDriver.time T w gas
        (Machine.Config.init (fuelBound a.n) (.lattice (inputBasisF a.n) (inputBasisF a.n'))) +
        20) + (ToAnswerW.time a.n a.n' ans + 20) := rfl
  have hfa : frontAlloc a = a.bits + 1 + ParseInstance.alloc a.bits + 4 + UnitBasisW.alloc a.n +
      UnitBasisW.alloc a.n' + 3 := rfl
  -- 1. the setup and the parsing
  obtain ⟨y₁, hy₁, b₁, h₁, o₁, t₁, th₁, z₁, s₁, hG₁, hMG₁, hG₁', hMG₁', hF₁lo, hF₁hi⟩ :=
    frontA_exec (z := 14 + T.r) hw (a := a) (hfit.of_le (by rw [hpa, hfa]; omega))
  obtain ⟨PG, hPG⟩ : ∃ p, y₁.regs pG = p := ⟨_, rfl⟩
  obtain ⟨PG', hPG'⟩ : ∃ p, y₁.regs pG' = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, y₁.regs frontier = p := ⟨_, rfl⟩
  rw [hPG, hF₁] at hMG₁
  rw [hPG', hF₁] at hMG₁'
  rw [hF₁] at hF₁lo hF₁hi
  have hPGlt : PG < F₁ := by have := hMG₁.1; omega
  have hPGlt' : PG' < F₁ := by have := hMG₁'.1; omega
  -- 2. the environment, the answer `none`, the ranks
  obtain ⟨y₂, hy₂, hF₂, hpenv, hpnn, hnn, hnn', c0, c1, c2, hmem₂, hreg₂⟩ :=
    frontB_exec y₁ (F := F₁) (PG := PG) (PG' := PG') (n := a.n) (n' := a.n') hF₁ z₁ o₁ t₁ hPG
      hPG' hPGlt hPGlt' hMG₁.2.1 hMG₁'.2.1 (hfit.of_le (by rw [hpa, hfa]; omega))
  have hc : (Cond.eq (nn (z := 14 + T.r)) nn').Holds y₂ := by
    show y₂.regs nn = y₂.regs nn'
    rw [hnn, hnn']
    exact hrank
  have henv₂ : LatticeCoW.EnvAt a.G a.G' w y₂.mem F₁ (F₁ + 4) :=
    envAt_of_frontB hGd hGd' hMG₁ hMG₁' c0 c1 hmem₂
  have hnone₂ : OptCosetAt w y₂.mem (F₁ + 2) (none : Ans a.n a.n') (F₁ + 4) := ⟨by omega, c2⟩
  have hMG₂ : MatAt w y₂.mem PG a.G (F₁ + 4) := RatVec.matAt_mono (hMG₁.mono_mem hmem₂) (by omega)
  have r₂ : ∀ j : Fin (14 + T.r + 277), j ∈ [beta, half, zero, one, two, six, pG] →
      y₂.regs j = y₁.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 3. the input bases
  obtain ⟨y₃, hy₃, hF₃, hPB₃, hPBlt₃, hV₃, hPB₃', hV₃', hmem₃, hreg₃⟩ :=
    frontC1_exec hw y₂ (F := F₁ + 4) (n := a.n) (n' := a.n') hF₂ hnn hnn'
      (hfit.of_le (by rw [hpa, hfa]; omega))
  have r₃ : ∀ j : Fin (14 + T.r + 277), j ∈ [beta, half, zero, one, two, six, pG, penv, pnn, nn] →
      y₃.regs j = y₂.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg₃ _ (by simp) (by simp) (by simp) (by simp)
  -- 4. the request and the fuel
  obtain ⟨y₄, hy₄, hF₄, hpreq, d0, d1, d2, hfu₄, hmem₄, hreg₄⟩ :=
    frontC2_exec y₃ (F := F₁ + 4 + UnitBasisW.alloc a.n + UnitBasisW.alloc a.n') (n := a.n) hF₃
      (by rw [r₃ nn (by simp)]; exact hnn) (by rw [r₃ zero (by simp), r₂ zero (by simp)]; exact z₁)
      (by rw [r₃ one (by simp), r₂ one (by simp)]; exact o₁)
      (by rw [r₃ two (by simp), r₂ two (by simp)]; exact t₁)
      (by rw [r₃ six (by simp), r₂ six (by simp)]; exact s₁)
      (hfit.of_le (by rw [hpa, hfa]; omega)) (hfit.of_le (by rw [hpa]; omega))
  have r₄ : ∀ j : Fin (14 + T.r + 277), j ∈ [beta, half, zero, pG, penv, pnn] →
      y₄.regs j = y₃.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg₄ _ (by simp) (by simp) (by simp) (by simp)
  set F₄ := F₁ + 4 + UnitBasisW.alloc a.n + UnitBasisW.alloc a.n' + 3 with hF₄def
  have hF₄le : F₄ ≤ frontAlloc a := by rw [hF₄def, hfa]; omega
  have hreq₄ : LatticeCoW.ReqAt w y₄.mem (y₄.regs preq)
      (.lattice (inputBasisF a.n) (inputBasisF a.n')) (y₄.regs frontier) := by
    rw [hpreq, hF₄]
    refine reqAt_of_frontC2 (PB := y₃.regs pB) (PB' := y₃.regs pB') ?_ ?_ d0 d1 d2
    · exact Proj.vecListAt_mono (hV₃.mono_mem fun c hc => hmem₄ c (by omega)) (by omega)
    · exact hV₃'.mono_mem fun c hc => hmem₄ c hc
  have hmem₄₂ : ∀ c < F₁ + 4, y₄.mem c = y₂.mem c := fun c hc => by
    rw [hmem₄ c (by omega), hmem₃ c hc]
  have henv₄ : LatticeCoW.EnvAt a.G a.G' w y₄.mem (y₄.regs penv) (y₄.regs frontier) := by
    rw [r₄ penv (by simp), r₃ penv (by simp), hpenv, hF₄]
    exact LatticeCoW.EnvAt.mono (LatticeCoW.EnvAt.mono_mem henv₂ hmem₄₂) (by omega)
  have hnone₄ : OptCosetAt w y₄.mem (y₄.regs pnn) (none : Ans a.n a.n') (y₄.regs frontier) := by
    rw [r₄ pnn (by simp), r₃ pnn (by simp), hpnn, hF₄]
    exact OptCosetAt.mono (OptCosetAt.mono_mem hnone₂ hmem₄₂) (by omega)
  have hMG₄ : MatAt w y₄.mem (y₄.regs pG) a.G (y₄.regs frontier) := by
    rw [r₄ pG (by simp), r₃ pG (by simp), r₂ pG (by simp), hPG, hF₄]
    exact RatVec.matAt_mono (hMG₂.mono_mem hmem₄₂) (by omega)
  have hb₄ : y₄.regs beta = radix w := by
    rw [r₄ beta (by simp), r₃ beta (by simp), r₂ beta (by simp)]; exact b₁
  have hh₄ : y₄.regs half = w / 2 := by
    rw [r₄ half (by simp), r₃ half (by simp), r₂ half (by simp)]; exact h₁
  have hz₄ : y₄.regs zero = 0 := by
    rw [r₄ zero (by simp), r₃ zero (by simp), r₂ zero (by simp)]; exact z₁
  -- 5. the driver
  obtain ⟨y₅, hy₅, hans₅, hF₅lo, hF₅hi, hmem₅, hreg₅⟩ :=
    drive_exec T hreq hw y₄ (F := F₄) (k := fuelBound a.n) hrun hF₄ hz₄ hfu₄
      (hfit.of_le (by rw [hpa]; omega)) hb₄ hh₄ (by rw [← hF₄]; exact hreq₄)
      (by rw [← hF₄]; exact henv₄) (by rw [← hF₄]; exact hnone₄)
      (hfit.of_le (by rw [hpa]; omega))
  have hMG₅ : MatAt w y₅.mem (y₅.regs pG) a.G (y₅.regs frontier) := by
    rw [hreg₅ pG (by simp) (by simp) (by simp)]
    rw [hF₄] at hMG₄
    exact RatVec.matAt_mono (hMG₄.mono_mem hmem₅) hF₅lo
  -- 6. the back
  obtain ⟨y₆, hy₆, hA, hqb, hF₆lo, hF₆hi, -⟩ :=
    back_exec hw y₅ (G := a.G) (T₀ := ans) rfl
      (by rw [hreg₅ beta (by simp) (by simp) (by simp)]; exact hb₄)
      (by rw [hreg₅ half (by simp) (by simp) (by simp)]; exact hh₄) hMG₅ hans₅
      (hfit.of_le (by rw [hpa]; omega))
  refine ⟨y₆, ((hy₁.seq hy₂).seq
    (ExecWithin.branch_pos hc (((hy₃.seq hy₄).seq hy₅).seq hy₆))).mono ?_, hA, hqb, by
      rw [hpa]; omega⟩
  rw [hpt]
  unfold frontTime
  omega

/-- **The program before the printer with the rank test, unequal ranks**: from the initial data
on the input `bitWords (encInstance a)` with `n ≠ n'`, `pre2 T` parses the input, reads the ranks
and leaves the answer `none` (flag `0`) in the input registers of the printer, within
`ParseInstance.time b + 39` instructions, for any transition code `T`. -/
theorem pre2_exec_ne {n₀ n₀' : ℕ} {R : CoRep n₀ n₀'} {c : StepCo (Req n₀ n₀') n₀ n₀'}
    (T : TransitionCode R c) {a : Instance} (hrank : a.n ≠ a.n') {w : ℕ} (hw : 2 ≤ w)
    (hfit : Fits w (rejAlloc a)) :
    ∃ y, ExecWithin w (pre2 T) (Data.init (bitWords (encInstance a))) y
        (ParseInstance.time a.bits + 39) ∧
      y.regs qFlag = 0 ∧ y.regs qBeta = radix w ∧
      y.regs qFr + 4 ≤ rejAlloc a := by
  have hra : rejAlloc a = a.bits + 1 + ParseInstance.alloc a.bits + 8 := rfl
  -- 1. the setup and the parsing
  obtain ⟨y₁, hy₁, b₁, -, o₁, t₁, -, z₁, -, -, hMG₁, -, hMG₁', -, hF₁hi⟩ :=
    frontA_exec (z := 14 + T.r) hw (a := a) (hfit.of_le (by rw [hra]; omega))
  obtain ⟨PG, hPG⟩ : ∃ p, y₁.regs pG = p := ⟨_, rfl⟩
  obtain ⟨PG', hPG'⟩ : ∃ p, y₁.regs pG' = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, y₁.regs frontier = p := ⟨_, rfl⟩
  rw [hPG, hF₁] at hMG₁
  rw [hPG', hF₁] at hMG₁'
  rw [hF₁] at hF₁hi
  have hPGlt : PG < F₁ := by have := hMG₁.1; omega
  have hPGlt' : PG' < F₁ := by have := hMG₁'.1; omega
  -- 2. the environment, the answer `none`, the ranks
  obtain ⟨y₂, hy₂, hF₂, -, -, hnn, hnn', -, -, -, -, hreg₂⟩ :=
    frontB_exec y₁ (F := F₁) (PG := PG) (PG' := PG') (n := a.n) (n' := a.n') hF₁ z₁ o₁ t₁ hPG
      hPG' hPGlt hPGlt' hMG₁.2.1 hMG₁'.2.1 (hfit.of_le (by rw [hra]; omega))
  have hc : ¬ (Cond.eq (nn (z := 14 + T.r)) nn').Holds y₂ := by
    show ¬ y₂.regs nn = y₂.regs nn'
    rw [hnn, hnn']
    exact hrank
  -- 3. the rejection
  obtain ⟨y₃, hy₃, hq₃, hb₃, hf₃, -⟩ := reject_exec (z := 14 + T.r) (w := w) y₂
  refine ⟨y₃, ((hy₁.seq hy₂).seq (ExecWithin.branch_neg hc hy₃)).mono (by omega), ?_, ?_, ?_⟩
  · rw [hq₃, hreg₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact z₁
  · rw [hb₃, hreg₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact b₁
  · rw [hf₃, hF₂, hra]
    omega

/-- **The top-level program with the rank test, equal ranks** (as `topProgram_executesList`):
`topProgram2 T` returns `encAnswer n n' (toAnswerF ans)` within
`preTime a T w gas ans + 1 + PrintAnswer.time L + 1` instructions. -/
theorem topProgram2_executesList_eq {a : Instance} {c : StepCo (Req a.n a.n') a.n a.n'}
    (T : TransitionCode (LatticeCoW.coRep a.G a.G') c)
    (hreq : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : Req a.n a.n'} {f : ℕ},
      (LatticeCoW.coRep a.G a.G').ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    (hGd : a.G.PosDef) (hGd' : a.G'.PosDef) (hrank : a.n = a.n') {w gas : ℕ}
    {ans : Ans a.n a.n'} (hw : 2 ≤ w)
    (hrun : machineRun c gas (initCfg c.σ a.n a.n') = some ans)
    (hfit : Fits w (preAlloc a T w gas ans +
      PrintAnswer.alloc (encAnswer a.n a.n' (toAnswerF ans)).length)) :
    ∃ steps ≤ preTime a T w gas ans + 1 +
        PrintAnswer.time (encAnswer a.n a.n' (toAnswerF ans)).length + 1,
      ExecutesList w (topProgram2 T) (State.init (bitWords (encInstance a)))
        (bitWords (encAnswer a.n a.n' (toAnswerF ans))) steps := by
  obtain ⟨y, hy, hA, hqb, hqf⟩ :=
    pre2_exec_eq T hreq hGd hGd' hrank hw hrun (hfit.of_le (by omega))
  exact PrintAnswer.executesList (ioBank (z := 14 + T.r) (k := 43) (by norm_num))
    (Fin.castLE_injective _) hw hy hqb (f := y.regs qFr) rfl hA (hfit.of_le (by omega))

/-- **The top-level program with the rank test, unequal ranks**: for `n ≠ n'`, `topProgram2 T`
(any `T`) returns the encoding of `none` within `rejTime a = ParseInstance.time b + 120`
instructions, for `w ≥ 2` and `rejAlloc a` fitting a word. -/
theorem topProgram2_executesList_ne {n₀ n₀' : ℕ} {R : CoRep n₀ n₀'}
    {c : StepCo (Req n₀ n₀') n₀ n₀'} (T : TransitionCode R c) {a : Instance} (hrank : a.n ≠ a.n')
    {w : ℕ} (hw : 2 ≤ w) (hfit : Fits w (rejAlloc a)) :
    ∃ steps ≤ rejTime a,
      ExecutesList w (topProgram2 T) (State.init (bitWords (encInstance a)))
        (bitWords (encAnswer a.n a.n' none)) steps := by
  obtain ⟨y, hy, hq, hb, hf⟩ := pre2_exec_ne T hrank hw hfit
  have hans : AnswerAt w y.mem (y.regs qFlag) (y.regs qPu) (y.regs qPs)
      (none : Answer a.n a.n') (y.regs qFr) := hq
  have hlen : (encAnswer a.n a.n' (none : Answer a.n a.n')).length = 0 := rfl
  obtain ⟨steps, hs, hex⟩ := PrintAnswer.executesList
    (ioBank (z := 14 + T.r) (k := 43) (by norm_num)) (Fin.castLE_injective _) hw hy hb
    (f := y.regs qFr) rfl hans (hfit.of_le (by rw [hlen, PrintAnswer.alloc]; omega))
  refine ⟨steps, hs.trans ?_, hex⟩
  rw [hlen, rejTime, PrintAnswer.time]

end TopW

/-! ### The final assembly with the rank test -/

section Final

variable {PF : PointFilter} {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle}

/-- **The reference top-level program with the rank test**: `topProgram2` of the reference
transition code `refMachineCode` with the code parts `D4`, `D5` of the codes of Steps 4 and 5. It
is one fixed program for all instances: it depends only on the cited codes `CV`, `CH`, `CS`, `CG`,
the point filter `P` and `D4`, `D5`. -/
def refTopProgram2 (CV : VoronoiCode VO) (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF) (D4 D5 : CodeData) :
    Program .standard (14 + (refMachineCode CV CH CS CG P D4 D5).r + 277) :=
  TopW.topProgram2 (refMachineCode CV CH CS CG P D4 D5)

/-- **Instance independence of the top-level program with the rank test** (proof `rfl`): on every
instance, the program of `lipCode` is `refTopProgram2` with the code parts of the codes `S` of
Steps 4 and 5. -/
theorem topProgram2_lipCode {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) :
    TopW.topProgram2 (lipCode BS MO CV CH CS CG P S) =
      refTopProgram2 CV CH CS CG P (codeData S.T4) (codeData S.T5) :=
  rfl

/-- **The instruction bound of the top-level program with the rank test**: `lipTime … + 1` (the
test) for `n = n'`, and the rejection bound `TopW.rejTime a` otherwise. -/
def lipTime2 (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF) (a : Instance)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G')) (w : ℕ) : ℕ :=
  if a.n = a.n' then lipTime BS MO CV CH CS CG P a S w + 1 else TopW.rejTime a

/-- **The word size the top-level program with the rank test needs**: `lipAlloc …` for `n = n'`,
and `TopW.rejAlloc a` otherwise. -/
def lipAlloc2 (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF) (a : Instance)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G')) (w : ℕ) : ℕ :=
  if a.n = a.n' then lipAlloc BS MO CV CH CS CG P a S w else TopW.rejAlloc a

/-- **Algorithm 1.1 on the word RAM with the rank test** (as `lip_executesList`). On every input
`a` with positive definite Gram matrices, at every word size `w ≥ 2` with `lipAlloc2 … a S w`
fitting a word, the program
`refTopProgram2 CV CH CS CG P (codeData S.T4) (codeData S.T5)` returns the encoding of the answer
`lipF … a.G a.G'` within `lipTime2 … a S w` instructions, and the answer is correct. For `n ≠ n'`
the driver is not run, and the answer is `none` (`lipF_eq_none_of_ne`). -/
theorem lip_executesList2 (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF) (a : Instance)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G'))
    (hGd : a.G.PosDef) (hGd' : a.G'.PosDef) {w : ℕ} (hw : 2 ≤ w)
    (hfit : Fits w (lipAlloc2 BS MO CV CH CS CG P a S w)) :
    ∃ steps ≤ lipTime2 BS MO CV CH CS CG P a S w,
      ExecutesList w (refTopProgram2 CV CH CS CG P (codeData S.T4) (codeData S.T5))
        (State.init (bitWords (encInstance a)))
        (bitWords (encAnswer a.n a.n' (lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G')))
        steps ∧
      (lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G').IsCompactIso a.G a.G' := by
  have hiso := isCompactIso_lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO hGd hGd'
  by_cases hrank : a.n = a.n'
  · have hfit' : Fits w (lipAlloc BS MO CV CH CS CG P a S w) := by
      have h := hfit
      rw [lipAlloc2, ite_eq_left hrank] at h
      exact h
    have hrun : machineRun (lipMachine PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G')
        (lipGas a.n) (TopW.initCfg _ a.n a.n') = some (lipAns PF BS MO O VO GO SO a) :=
      machineRun_latticeF_lipMachine PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G'
        (fuelBound a.n) (inputBasisF a.n) (inputBasisF a.n')
        (Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO (LatticeCoW.hermiteOf O) VO GO SO
          hGd hGd'))
    obtain ⟨steps, hsteps, hex⟩ := TopW.topProgram2_executesList_eq
      (lipCode BS MO CV CH CS CG P S) (fun h => h) hGd hGd' hrank hw hrun hfit'
    refine ⟨steps, ?_, hex, hiso⟩
    have e : toAnswerF (lipAns PF BS MO O VO GO SO a) =
        lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G' := rfl
    rw [e] at hsteps
    rw [lipTime2, ite_eq_left hrank, lipTime]
    omega
  · have hfit' : Fits w (TopW.rejAlloc a) := by
      have h := hfit
      rw [lipAlloc2, ite_eq_right hrank] at h
      exact h
    obtain ⟨steps, hsteps, hex⟩ :=
      TopW.topProgram2_executesList_ne (lipCode BS MO CV CH CS CG P S) hrank hw hfit'
    have hnone := lipF_eq_none_of_ne PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G' hrank
    refine ⟨steps, ?_, ?_, hiso⟩
    · rw [lipTime2, ite_eq_right hrank]
      exact hsteps
    · rw [hnone]
      exact hex

/-- **Theorem 1 for the reference program with the rank test** (the constants `max (c + 1) 8` and
`max k 8`). Let the codes of Steps 4 and 5 be given on every instance with the same code parts
`D4`, `D5` (`hS4`, `hS5`), and suppose that the constants `c`, `k` bound the instruction count and
the allocation of the top-level program at every width `w ≥ k (n + ⌊log₂ b⌋ + 1)` on the
instances **with `n = n'`** and positive definite Gram matrices (`hbd`). Then the one program
`refTopProgram2 CV CH CS CG P D4 D5` meets Theorem 1's specification on every instance with
positive definite Gram matrices, with the constants `max (c + 1) 8` (time) and `max k 8` (width).
The rejection path for `n ≠ n'` (parse, compare, print `none`) takes `26 b + 181 ≤ (b + 1)^8`
instructions and `4 b + 12 < (b + 1)^8` cells (`b ≥ 1`). -/
theorem refTopProgram2_spec (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (O : SquareHNFOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF) (D4 D5 : CodeData)
    (S : ∀ a : Instance, ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G'))
    (hS4 : ∀ a, codeData (S a).T4 = D4) (hS5 : ∀ a, codeData (S a).T5 = D5) (c k : ℕ)
    (hbd : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ,
      logWidth k (2 ^ a.n * a.bits) ≤ w → 2 ≤ w ∧ Fits w (lipAlloc BS MO CV CH CS CG P a (S a) w) ∧
        lipTime BS MO CV CH CS CG P a (S a) w ≤ 2 ^ (c * a.n) * (a.bits + 1) ^ c) :
    ∀ a : Instance, a.G.PosDef → a.G'.PosDef → ∀ w : ℕ,
      logWidth (max k 8) (2 ^ a.n * a.bits) ≤ w →
        ∃ (ans : Answer a.n a.n') (steps : ℕ),
          ExecutesList w (refTopProgram2 CV CH CS CG P D4 D5)
              (State.init (bitWords (encInstance a))) (bitWords (encAnswer a.n a.n' ans)) steps ∧
            steps ≤ 2 ^ (max (c + 1) 8 * a.n) * (a.bits + 1) ^ max (c + 1) 8 ∧
            ans.IsCompactIso a.G a.G' := by
  intro a hG hG' w hw
  have hb : 1 ≤ a.bits := a.bits_pos
  have hb2 : 2 ≤ a.bits + 1 := by omega
  set c' := max (c + 1) 8 with hc'
  have hcc : c + 1 ≤ c' := le_max_left _ _
  have hc8 : 8 ≤ c' := le_max_right _ _
  -- `(b + 1)^8` dominates the rejection path
  have h7 : 2 ^ 7 ≤ (a.bits + 1) ^ 7 := Nat.pow_le_pow_left hb2 7
  have h8 : 128 * (a.bits + 1) ≤ (a.bits + 1) ^ 8 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by simpa using h7)
  have hpowc : (a.bits + 1) ^ 8 ≤ 2 ^ (c' * a.n) * (a.bits + 1) ^ c' :=
    (Nat.pow_le_pow_right (by omega) hc8).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hpoww : (a.bits + 1) ^ 8 ≤ 2 ^ w :=
    (Nat.pow_le_pow_right (by omega) (le_max_right k 8)).trans (a.succ_bits_pow_le_two_pow hw)
  have hw8 : 8 ≤ w := by
    have : max k 8 ≤ logWidth (max k 8) (2 ^ a.n * a.bits) := by
      unfold logWidth
      exact Nat.le_mul_of_pos_right _ (by omega)
    have := le_max_right k 8
    omega
  by_cases hrank : a.n = a.n'
  · have hwk : logWidth k (2 ^ a.n * a.bits) ≤ w := by
      refine le_trans ?_ hw
      unfold logWidth
      exact Nat.mul_le_mul_right _ (le_max_left k 8)
    obtain ⟨hw2, hfit, htime⟩ := hbd a hrank hG hG' w hwk
    obtain ⟨steps, hsteps, hex, hiso⟩ := lip_executesList2 BS MO CV CH CS CG P a (S a) hG hG' hw2
      (by rw [lipAlloc2, ite_eq_left hrank]; exact hfit)
    rw [hS4 a, hS5 a] at hex
    refine ⟨_, steps, hex, ?_, hiso⟩
    rw [lipTime2, ite_eq_left hrank] at hsteps
    have hX : 1 ≤ 2 ^ (c * a.n) * (a.bits + 1) ^ c := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hY : 2 ^ (c * a.n) * (a.bits + 1) ^ c * 2 ≤ 2 ^ (c' * a.n) * (a.bits + 1) ^ c' := by
      rw [mul_assoc]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
        ?_
      calc (a.bits + 1) ^ c * 2 ≤ (a.bits + 1) ^ c * (a.bits + 1) := Nat.mul_le_mul_left _ hb2
        _ = (a.bits + 1) ^ (c + 1) := (pow_succ _ _).symm
        _ ≤ (a.bits + 1) ^ c' := Nat.pow_le_pow_right (by omega) hcc
    omega
  · have hfit : Fits w (TopW.rejAlloc a) := by
      show TopW.rejAlloc a < 2 ^ w
      unfold TopW.rejAlloc ParseInstance.alloc
      omega
    obtain ⟨steps, hsteps, hex, hiso⟩ := lip_executesList2 BS MO CV CH CS CG P a (S a) hG hG'
      (show 2 ≤ w by omega) (by rw [lipAlloc2, ite_eq_right hrank]; exact hfit)
    rw [hS4 a, hS5 a] at hex
    refine ⟨_, steps, hex, ?_, hiso⟩
    rw [lipTime2, ite_eq_right hrank, TopW.rejTime, ParseInstance.time] at hsteps
    omega

/-- **The skeleton of Theorem 1 with the rank test** (`CompactLatticeIsomorphismTheorem`): as
`compactLatticeIsomorphismTheorem_of_codes`, with the cost hypothesis `hbd` required only for the
instances with `n = n'` (on the others the program rejects in `O(b)` instructions), and the one
fixed program `refTopProgram2 CV CH CS CG P D4 D5` (`refTopProgram2_spec`). -/
theorem compactLatticeIsomorphismTheorem_of_codes2 (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (O : SquareHNFOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (D4 D5 : CodeData)
    (S : ∀ a : Instance, ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G'))
    (hS4 : ∀ a, codeData (S a).T4 = D4) (hS5 : ∀ a, codeData (S a).T5 = D5) (c k : ℕ)
    (hbd : ∀ a : Instance, a.n = a.n' → a.G.PosDef → a.G'.PosDef → ∀ w : ℕ,
      logWidth k (2 ^ a.n * a.bits) ≤ w → 2 ≤ w ∧ Fits w (lipAlloc BS MO CV CH CS CG P a (S a) w) ∧
        lipTime BS MO CV CH CS CG P a (S a) w ≤ 2 ^ (c * a.n) * (a.bits + 1) ^ c) :
    CompactLatticeIsomorphismTheorem :=
  ⟨_, refTopProgram2 CV CH CS CG P D4 D5, max (c + 1) 8, max k 8, by omega,
    refTopProgram2_spec PF BS MO O VO GO SO CV CH CS CG P D4 D5 S hS4 hS5 c k hbd⟩

end Final

end TopLevelW

end WordRAM

end SingleExponentialLIP
