import ShortestVectorLIP.WordRAM.LLL.LLLW9

/-!
# The integral reduction algorithm on the word RAM, X: the initialization and the passes

The last two parts of `LLLIntW.program` (`LLLW11`), the integral version
`ShortestVectorLIP.LLL.lllInt` of the basis reduction algorithm of [LLL82, §1] on the word RAM.
It proves no numbered lemma of the paper.

* `initCall` (`initCall_exec`): `LLLInitW` in the bank, which turns the tables of `initTables z 0`
  into those of `iInit z`;
* `loop` (`loop_exec`): at most `N = lllFuel n (maxNormSq z)` passes. A pass (`body`) runs
  `LLLStepW` (`iStep`) while `k ≤ n`, and the loop stops as soon as `k > n`, since the remaining
  passes of `iRun` change nothing (`iRun_stable`).

After `c` passes the tables are those of `iRun c (iInit z)` (`LoopInv`, `iRun_succ_snoc`), and
every pass uses at most `LLLStepW.alloc n m K` cells, `K = lllBits z = 4 n L` (the bounds
`passBnd_run`).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.LLL

namespace LLLIntW

/-- A register of the program is none of the bank registers set by the calls. -/
theorem bank_ne {q : Fin 160} (hq : 130 ≤ q.val) :
    q ≠ mPbt ∧ q ≠ mPlt ∧ q ≠ mPdc ∧ q ≠ mMm ∧ q ≠ mNn ∧ q ≠ mBeta ∧ q ≠ mHalf ∧
      q ≠ mFrontier ∧ q ≠ mPz0 ∧ q ≠ sPbt ∧ q ≠ sPlt ∧ q ≠ sPdc ∧ q ≠ sMm ∧ q ≠ sNn ∧ q ≠ sKk ∧
      q ≠ sBeta ∧ q ≠ sHalf ∧ q ≠ sFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### The initialization -/

/-- `LLLInitW` in the bank: the tables of `iInit z`. -/
def initCall : Code .standard 160 := ram[
  mPbt ← pbx; mPlt ← plx; mPdc ← pdx; mMm ← mm; mNn ← nn; mBeta ← beta; mHalf ← half;
  mFrontier ← frontier; mPz0 ← p0;
  ⟪LLLInitW.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier ]

/-- **The initialization in the bank** (`LLLInitW.exec`). -/
theorem initCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    (hz : LinearIndependent ℤ z) {Pb Pl Pd lo hi F : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbx : x.regs pbx = Pb + 2) (hplx : x.regs plx = Pl + 2) (hpdx : x.regs pdx = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n)
    (hz0 : IntOut w x.mem (x.regs p0) 0 lo hi F) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F)
    (htab : TabsAt w x.mem Pb Pl Pd n m (tabAt z) (tabAt (initTables z 0).2) (initTables z 0).1
      lo hi F)
    (hfit : Fits w (F + LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z))) :
    ∃ y, ExecWithin w initCall x y
        (LLLInitW.time n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) + 10) ∧
      StAt w y.mem Pb Pl Pd (iInit z) lo hi (y.regs frontier) ∧
      (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) ∧
      ∀ q : Fin 160, 130 ≤ q.val → q ≠ frontier → y.regs q = x.regs q := by
  unfold initCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (LLLInitW.exec hw (x₁.comap (natBank (k := 105) (n := 160) (by norm_num))) hz
    (Pb := Pb) (Pl := Pl) (Pd := Pd) (lo := lo) (hi := hi) (F := F)
    (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs mHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs mFrontier = F; subst hx₁; wram_simp [hf])
    (by show x₁.regs mPbt = Pb + 2; subst hx₁; wram_simp [hpbx])
    (by show x₁.regs mPlt = Pl + 2; subst hx₁; wram_simp [hplx])
    (by show x₁.regs mPdc = Pd + 1; subst hx₁; wram_simp [hpdx])
    (by show x₁.regs mMm = m; subst hx₁; wram_simp [hmm])
    (by show x₁.regs mNn = n; subst hx₁; wram_simp [hnn])
    (by show IntOut w x₁.mem (x₁.regs mPz0) 0 lo hi F; rw [em₁]; subst hx₁; wram_simp
        exact hz0)
    hlay hhiF (by rw [Data.comap_mem, em₁]; exact htab) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, hm₁, hF₁, hF₁'⟩, o₁⟩
  replace hst₁ : StAt w y₁.mem Pb Pl Pd (iInit z) lo hi (y₁.regs mFrontier) := hst₁
  replace hF₁ : F ≤ y₁.regs mFrontier := hF₁
  replace hF₁' : y₁.regs mFrontier ≤
      F + LLLInitW.alloc n m (Nat.log 2 (maxNormSq z) + 1) (lllBits z) := hF₁'
  obtain ⟨G, hG⟩ : ∃ g, y₁.regs mFrontier = g := ⟨_, rfl⟩
  rw [hG] at hst₁ hF₁ hF₁'
  wram_exec [hG]
  refine ⟨by wram_simp; exact hst₁, fun a ha h => by wram_simp; rw [hm₁ a ha h, em₁],
    by wram_simp; exact hF₁, by wram_simp; exact hF₁', fun q hq hqf => ?_⟩
  wram_simp
  rw [o₁ q (natBank_ne _ (by omega))]
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, -⟩ := bank_ne hq
  subst hx₁; wram_simp

/-! ### The passes -/

/-- `LLLStepW` in the bank: one pass, and one more pass counted. -/
def stepCall : Code .standard 160 := ram[
  sPbt ← pbx; sPlt ← plx; sPdc ← pdx; sMm ← mm; sNn ← nn; sKk ← kk; sBeta ← beta; sHalf ← half;
  sFrontier ← frontier;
  ⟪LLLStepW.program.rename (natBank (by norm_num))⟫;
  kk ← sKk; frontier ← sFrontier; cnt ← cnt + one ]

/-- One pass while `k ≤ n`; once `k > n`, the loop ends. -/
def body : Code .standard 160 := ram[ if kk < n1 then [ ⟪stepCall⟫ ] else [ cnt ← fuel ] ]

/-- At most `lllFuel n (maxNormSq z)` passes. -/
def loop : Code .standard 160 := .loop (.lt cnt fuel) body

/-- The registers of the program written by the loop. -/
def loopRegs : List (Fin 160) := [kk, frontier, cnt]

/-- **One pass in the bank** (`LLLStepW.exec`). -/
private theorem stepCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 160) {n m : ℕ} {s : IState n m}
    {Pb Pl Pd lo hi F K c : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpbx : x.regs pbx = Pb + 2) (hplx : x.regs plx = Pl + 2) (hpdx : x.regs pdx = Pd + 1)
    (hmm : x.regs mm = m) (hnn : x.regs nn = n) (hkk : x.regs kk = s.k) (hkn : s.k ≤ n)
    (hone : x.regs one = 1) (hcnt : x.regs cnt = c) (hc : Fits w (c + 1))
    (hlay : TabsLayout Pb Pl Pd n m lo hi) (hhiF : hi ≤ F)
    (hst : StAt w x.mem Pb Pl Pd s lo hi F) (hB : PassBnd K s)
    (hfit : Fits w (F + LLLStepW.alloc n m K)) :
    ∃ y, ExecWithin w stepCall x y (LLLStepW.time n m K + 12) ∧
      StAt w y.mem Pb Pl Pd (iStep s) lo hi (y.regs frontier) ∧ y.regs kk = (iStep s).k ∧
      y.regs cnt = c + 1 ∧ (∀ a < F, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LLLStepW.alloc n m K ∧
      ∀ q : Fin 160, 130 ≤ q.val → q ∉ loopRegs → y.regs q = x.regs q := by
  unfold stepCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (LLLStepW.exec hw (x₁.comap (natBank (k := 130) (n := 160) (by norm_num)))
    (s := s) (K := K) (Pb := Pb) (Pl := Pl) (Pd := Pd) (lo := lo) (hi := hi) (F := F)
    (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs sFrontier = F; subst hx₁; wram_simp [hf])
    (by show x₁.regs sPbt = Pb + 2; subst hx₁; wram_simp [hpbx])
    (by show x₁.regs sPlt = Pl + 2; subst hx₁; wram_simp [hplx])
    (by show x₁.regs sPdc = Pd + 1; subst hx₁; wram_simp [hpdx])
    (by show x₁.regs sMm = m; subst hx₁; wram_simp [hmm])
    (by show x₁.regs sNn = n; subst hx₁; wram_simp [hnn])
    (by show x₁.regs sKk = s.k; subst hx₁; wram_simp [hkk])
    hkn hlay hhiF (by rw [Data.comap_mem, em₁]; exact hst) hB hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, hkk₁, hm₁, hF₁, hF₁'⟩, o₁⟩
  replace hst₁ : StAt w y₁.mem Pb Pl Pd (iStep s) lo hi (y₁.regs sFrontier) := hst₁
  replace hkk₁ : y₁.regs sKk = (iStep s).k := hkk₁
  replace hF₁ : F ≤ y₁.regs sFrontier := hF₁
  replace hF₁' : y₁.regs sFrontier ≤ F + LLLStepW.alloc n m K := hF₁'
  obtain ⟨G, hG⟩ : ∃ g, y₁.regs sFrontier = g := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k, y₁.regs sKk = k := ⟨_, rfl⟩
  rw [hG] at hst₁ hF₁ hF₁'
  rw [hk₁] at hkk₁
  have q₁ : ∀ q : Fin 160, 130 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    o₁ q (natBank_ne _ hq)
  have e₁ : y₁.regs cnt = c ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_⟩ <;> (rw [q₁ _ (by decide)]; subst hx₁; wram_simp [hcnt, hone])
  obtain ⟨e₁c, e₁one⟩ := e₁
  wram_exec [hG, hk₁, e₁c, e₁one]
  refine ⟨by wram_simp; exact hst₁, by wram_simp; exact hkk₁, by wram_simp,
    fun a ha h => by wram_simp; rw [hm₁ a ha h, em₁], by wram_simp; exact hF₁,
    by wram_simp; exact hF₁', fun q hq hS => ?_⟩
  have hS' := hS
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
  obtain ⟨c₁, c₂, c₃⟩ := hS'
  wram_simp
  rw [q₁ q hq]
  obtain ⟨-, -, -, -, -, -, -, -, -, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := bank_ne hq
  subst hx₁; wram_simp

/-- The invariant of the loop: after `c` passes (`cnt`), the tables are those of
`iRun c (iInit z)`, `kk` holds its subscript, and the frontier has moved by at most `E` cells per
pass. -/
def LoopInv (w : ℕ) {n m : ℕ} (z : Fin n → Fin m → ℤ) (Pb Pl Pd lo hi F₀ E N : ℕ)
    (M₀ : ℕ → ℕ) (x₀ : Data 160) (y : Data 160) : Prop :=
  y.regs cnt ≤ N ∧ (∀ q : Fin 160, 130 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧
    StAt w y.mem Pb Pl Pd (iRun (y.regs cnt) (iInit z)) lo hi (y.regs frontier) ∧
    y.regs kk = (iRun (y.regs cnt) (iInit z)).k ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + y.regs cnt * E ∧ (∀ a < F₀, (a < lo ∨ hi ≤ a) → y.mem a = M₀ a)

/-- A pass allocates at least one cell. -/
theorem one_le_stepAlloc (n m K : ℕ) : 1 ≤ LLLStepW.alloc n m K := by
  unfold LLLStepW.alloc LLLLovaszW.alloc
  omega

/-- No pass for an empty basis. -/
theorem lllFuel_zero (B : ℕ) : lllFuel 0 B = 0 := by simp [lllFuel]

/-- **One iteration of the loop** keeps the invariant and lowers the number of passes left. -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    (hz : LinearIndependent ℤ z) {Pb Pl Pd lo hi F₀ : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 160}
    (hx₀β : x₀.regs beta = radix w) (hx₀h : x₀.regs half = w / 2) (hx₀b : x₀.regs pbx = Pb + 2)
    (hx₀l : x₀.regs plx = Pl + 2) (hx₀d : x₀.regs pdx = Pd + 1) (hx₀m : x₀.regs mm = m)
    (hx₀n : x₀.regs nn = n) (hx₀n1 : x₀.regs n1 = n + 1) (hx₀one : x₀.regs one = 1)
    (hx₀f : x₀.regs fuel = lllFuel n (maxNormSq z)) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F₀)
    (hfit : Fits w (F₀ + lllFuel n (maxNormSq z) * LLLStepW.alloc n m (lllBits z)))
    (y : Data 160)
    (hy : LoopInv w z Pb Pl Pd lo hi F₀ (LLLStepW.alloc n m (lllBits z))
      (lllFuel n (maxNormSq z)) M₀ x₀ y)
    (hc : (Cond.lt cnt fuel).Holds y) :
    ∃ y', ExecWithin w body y y' (LLLStepW.time n m (lllBits z) + 15) ∧
      LoopInv w z Pb Pl Pd lo hi F₀ (LLLStepW.alloc n m (lllBits z))
        (lllFuel n (maxNormSq z)) M₀ x₀ y' ∧
      lllFuel n (maxNormSq z) - y'.regs cnt < lllFuel n (maxNormSq z) - y.regs cnt := by
  obtain ⟨hcN, hfz, hst, hkk, hF₀y, hyF, hyM⟩ := hy
  have hreg : ∀ q : Fin 160, 130 ≤ q.val → q ∉ loopRegs → ∀ v, x₀.regs q = v → y.regs q = v :=
    fun q hq hS v hv => (hfz q hq hS).trans hv
  have hyfuel := hreg fuel (by decide) (by decide) _ hx₀f
  rw [Cond.holds_lt, hyfuel] at hc
  obtain ⟨c, hcv⟩ : ∃ c, y.regs cnt = c := ⟨_, rfl⟩
  rw [hcv] at hc hcN hst hkk hyF ⊢
  obtain ⟨Fy, hFy⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  rw [hFy] at hst hF₀y hyF
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    rw [lllFuel_zero] at hc
    omega
  have hE1 := one_le_stepAlloc n m (lllBits z)
  have hcE : (c + 1) * LLLStepW.alloc n m (lllBits z) ≤
      lllFuel n (maxNormSq z) * LLLStepW.alloc n m (lllBits z) := Nat.mul_le_mul_right _ hc
  have hcE' : c * LLLStepW.alloc n m (lllBits z) ≤
      lllFuel n (maxNormSq z) * LLLStepW.alloc n m (lllBits z) := Nat.mul_le_mul_right _ hcN
  have hs : (c + 1) * LLLStepW.alloc n m (lllBits z) =
      c * LLLStepW.alloc n m (lllBits z) + LLLStepW.alloc n m (lllBits z) := Nat.succ_mul _ _
  have hNE : lllFuel n (maxNormSq z) ≤
      lllFuel n (maxNormSq z) * LLLStepW.alloc n m (lllBits z) := Nat.le_mul_of_pos_right _ hE1
  have hyβ := hreg beta (by decide) (by decide) _ hx₀β
  have hyh := hreg half (by decide) (by decide) _ hx₀h
  have hyb := hreg pbx (by decide) (by decide) _ hx₀b
  have hyl := hreg plx (by decide) (by decide) _ hx₀l
  have hyd := hreg pdx (by decide) (by decide) _ hx₀d
  have hym := hreg mm (by decide) (by decide) _ hx₀m
  have hyn := hreg nn (by decide) (by decide) _ hx₀n
  have hyn1 := hreg n1 (by decide) (by decide) _ hx₀n1
  have hyone := hreg one (by decide) (by decide) _ hx₀one
  by_cases hk : (iRun c (iInit z)).k ≤ n
  · have hrun : iRun (c + 1) (iInit z) = iStep (iRun c (iInit z)) := by
      rw [iRun_succ_snoc, ite_eq_left hk]
    unfold body
    wram_exec [hkk, hyn1]
    wram_call (stepCall_exec hw y (s := iRun c (iInit z)) (K := lllBits z) (c := c) hyβ hyh hFy
      hyb hyl hyd hym hyn hkk hk hyone hcv (hfit.of_le (by omega)) hlay (by omega) hst
      (passBnd_run z hz hn c) (hfit.of_le (by omega)))
      with y' ⟨hst', hkk', hcnt', hM', hF', hF'', hfz'⟩
    refine ⟨by omega, ⟨by omega, fun q hq hS => by rw [hfz' q hq hS, hfz q hq hS], ?_, ?_,
      by omega, ?_, fun a ha h => by rw [hM' a (by omega) h, hyM a ha h]⟩, by omega⟩
    · rw [hcnt', hrun]; exact hst'
    · rw [hcnt', hrun]; exact hkk'
    · rw [hcnt']; omega
  · have hrun : iRun (lllFuel n (maxNormSq z)) (iInit z) = iRun c (iInit z) := by
      have h := iRun_stable (F := c) (s := iInit z) (by omega) (lllFuel n (maxNormSq z) - c)
      rwa [Nat.add_sub_cancel' hcN] at h
    unfold body
    wram_exec [hkk, hyn1, hyfuel]
    refine ⟨⟨le_refl _, fun q hq hS => ?_, ?_, ?_, by wram_simp [hFy]; omega,
      by wram_simp [hFy]; omega, fun a ha h => by wram_simp; exact hyM a ha h⟩, by wram_simp; omega⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨c₁, c₂, c₃⟩ := hS'
      wram_simp
      exact hfz q hq hS
    · wram_simp [hFy]
      rw [hrun]; exact hst
    · wram_simp [hkk]
      rw [hrun]

/-- **The loop**: from `iInit z` (`cnt = 0`), the tables of
`iRun (lllFuel n (maxNormSq z)) (iInit z)`. -/
theorem loop_exec {w : ℕ} (hw : 2 ≤ w) {n m : ℕ} {z : Fin n → Fin m → ℤ}
    (hz : LinearIndependent ℤ z) {Pb Pl Pd lo hi F₀ : ℕ} {M₀ : ℕ → ℕ} (x₀ : Data 160)
    (hx₀β : x₀.regs beta = radix w) (hx₀h : x₀.regs half = w / 2) (hx₀b : x₀.regs pbx = Pb + 2)
    (hx₀l : x₀.regs plx = Pl + 2) (hx₀d : x₀.regs pdx = Pd + 1) (hx₀m : x₀.regs mm = m)
    (hx₀n : x₀.regs nn = n) (hx₀n1 : x₀.regs n1 = n + 1) (hx₀one : x₀.regs one = 1)
    (hx₀f : x₀.regs fuel = lllFuel n (maxNormSq z)) (hlay : TabsLayout Pb Pl Pd n m lo hi)
    (hhiF : hi ≤ F₀)
    (hfit : Fits w (F₀ + lllFuel n (maxNormSq z) * LLLStepW.alloc n m (lllBits z)))
    (hx : LoopInv w z Pb Pl Pd lo hi F₀ (LLLStepW.alloc n m (lllBits z))
      (lllFuel n (maxNormSq z)) M₀ x₀ x₀) (hx₀c : x₀.regs cnt = 0) :
    ∃ y, ExecWithin w loop x₀ y
        (lllFuel n (maxNormSq z) * (LLLStepW.time n m (lllBits z) + 17) + 2) ∧
      LoopInv w z Pb Pl Pd lo hi F₀ (LLLStepW.alloc n m (lllBits z))
        (lllFuel n (maxNormSq z)) M₀ x₀ y ∧ y.regs cnt = lllFuel n (maxNormSq z) := by
  obtain ⟨y, hy, hI, hstop⟩ := ExecWithin.loop_invariant (cond := .lt cnt fuel) (body := body)
    (LoopInv w z Pb Pl Pd lo hi F₀ (LLLStepW.alloc n m (lllBits z))
      (lllFuel n (maxNormSq z)) M₀ x₀)
    (fun d => lllFuel n (maxNormSq z) - d.regs cnt)
    (fun d hd hc => body_step hw hz hx₀β hx₀h hx₀b hx₀l hx₀d hx₀m hx₀n hx₀n1 hx₀one hx₀f hlay
      hhiF hfit d hd hc) hx
  have hyf : y.regs fuel = lllFuel n (maxNormSq z) :=
    (hI.2.1 fuel (by decide) (by decide)).trans hx₀f
  rw [Cond.holds_lt, hyf] at hstop
  refine ⟨y, ?_, hI, by have := hI.1; omega⟩
  rw [hx₀c, Nat.sub_zero] at hy
  exact hy

end LLLIntW

end ShortestVectorLIP.WordRAM
