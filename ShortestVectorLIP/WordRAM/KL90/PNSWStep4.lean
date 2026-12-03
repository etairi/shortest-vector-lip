import ShortestVectorLIP.WordRAM.KL90.PNSWStep4L

/-!
# [KL90] stage W4 on the word RAM: Step 4 of a round of Luks's simplicity test

Step 4 of a round (`Algorithm/KL90/PNSRound.lean`, `step4`, Luk87, p. 95) at `x = 0`, `y = 1`
(`step4F`), for a membership code `C` and a TEST_ACTION code `A` on sets of pairs
(`TestActCode O finsetPairRep unitCtxRep (fun _ => eqRel)`). Level F and the inner loops are in
`PNSWStep4L.lean`. No result of the paper is proved here.

## The program (`PnsStep4W.code C A`, `48 + KB C A` registers)

For `k < 2` the outcome is `pass`. Otherwise: the words `[0, 1, 0, 1]` at the frontier (also the
pair `(0, 1)`, `finPairRep`); `Step5HW` gives the generators of `G_{01}` twice (`g01`); the capped
orbit enumeration `ActOrbitFW finPairActCode finPairEqCode` of `(0, 1)` with fuel and cap `k²`
(`actOrbit_pairEq_eq_map`: it is the whole orbit); then `FoLoopW` over its entries, the candidate
`cand` for an entry `((u, z), σ)` being: `pass` unless `u = 1` and every generator fixes `z`
(`fixLoop`); otherwise the characteristic vector of `cycleEdges σ 0` at the frontier (`zLoop`,
`cLoop`) and TEST_ACTION on it (`TestCallW`, fuel `k²`). The bank at `48` is shared by `Step5HW`,
`ActOrbitFW` and `A`.

## Main results

* `PnsStep4W.cand_exec`: one orbit entry computes `step4Cand O thr T 0 1 e`.
* `PnsStep4W.exec`: the program computes `step4F O thr T` (`TestOutAt`) within `time C A k |T|`.
* `PnsStep4W.stepCode C A : StepCodeW O (@step4F O)`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM ShortestVectorLIP.WordRAM.RadicalRemovalW
open Algorithm Algorithm.KL90 PairStabW
open scoped Pointwise

/-- The TEST_ACTION codes on sets of pairs. -/
abbrev PairSetTestCode (O : MembershipOracle) : Type :=
  TestActCode O finsetPairRep unitCtxRep (fun _ => KL90.eqRel)

namespace PnsStep4W

variable {O : MembershipOracle}

/-! ### Level F: the candidate -/

section LevelF

variable {k : ℕ}

/-- The generators of `G_{01}`, listed twice (as `Step5HW` computes them). -/
def g01 (O : MembershipOracle) (hk : 2 ≤ k) (T : List (Equiv.Perm (Fin k))) :
    List (Equiv.Perm (Fin k)) :=
  (PermGroup.pstabChain O T [⟨0, by omega⟩, ⟨1, by omega⟩]).perms ++
    (PermGroup.pstabChain O T [⟨0, by omega⟩, ⟨1, by omega⟩]).perms

theorem length_g01_le (hk : 2 ≤ k) (T : List (Equiv.Perm (Fin k))) :
    (g01 O hk T).length ≤ 2 * (k * k) := by
  unfold g01
  rw [List.length_append]
  have := RemRadF.length_perms_pstabChain_le O T [⟨0, by omega⟩, ⟨1, by omega⟩]
  omega

theorem step4Cand_of_ne {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (hk : 2 ≤ k)
    (e : (Fin k × Fin k) × Equiv.Perm (Fin k)) (h : (e.1.1 : ℕ) ≠ 1) :
    step4Cand O thr T ⟨0, by omega⟩ ⟨1, by omega⟩ e = .pass := by
  rw [step4Cand_eq]
  exact ite_eq_right fun hc => h (congrArg Fin.val hc.1)

theorem step4Cand_of_not_fix {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (hk : 2 ≤ k)
    (e : (Fin k × Fin k) × Equiv.Perm (Fin k))
    (h : ((g01 O hk T).all fun g => decide (g e.1.2 = e.1.2)) = false) :
    step4Cand O thr T ⟨0, by omega⟩ ⟨1, by omega⟩ e = .pass := by
  rw [step4Cand_eq]
  exact ite_eq_right fun hc => Bool.noConfusion (hc.2.symm.trans h)

theorem step4Cand_of_fix {thr : ℕ} {T : List (Equiv.Perm (Fin k))} (hk : 2 ≤ k)
    (e : (Fin k × Fin k) × Equiv.Perm (Fin k)) (h1 : (e.1.1 : ℕ) = 1)
    (h2 : ((g01 O hk T).all fun g => decide (g e.1.2 = e.1.2)) = true) :
    step4Cand O thr T ⟨0, by omega⟩ ⟨1, by omega⟩ e =
      testAction O thr (KL90.eqRel (X := Finset (Fin k × Fin k))) T
        (cycleEdges e.2 ⟨0, by omega⟩) (k * k) := by
  rw [step4Cand_eq]
  exact ite_eq_left ⟨Fin.ext h1, h2⟩

end LevelF

/-! ### Banks -/

/-- The registers of the orbit enumeration on pairs. -/
abbrev RO : ℕ := 52 + ActOrbitW.bk finPairActCode finPairEqCode + 3

/-- The size of the shared bank. -/
abbrev KB (C : MembershipCode O) (A : PairSetTestCode O) : ℕ :=
  max (32 + StabEqW.bk C) (max RO A.r)

theorem le_KB_h (C : MembershipCode O) (A : PairSetTestCode O) : 32 + StabEqW.bk C ≤ KB C A :=
  le_max_left _ _
theorem le_KB_o (C : MembershipCode O) (A : PairSetTestCode O) : RO ≤ KB C A :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_KB_a (C : MembershipCode O) (A : PairSetTestCode O) : A.r ≤ KB C A :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- The bank at `48`. -/
def gB {M r : ℕ} (hr : r ≤ M) (j : Fin r) : Fin (48 + M) := ⟨48 + j.val, by have := j.2; omega⟩

theorem gB_injective {M r : ℕ} (hr : r ≤ M) : (gB hr).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [gB] at this; exact Fin.ext (by omega)

theorem gB_ne {M r : ℕ} (hr : r ≤ M) (j : Fin r) (i : Fin (48 + M)) (hi : i.val < 48) :
    gB hr j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [gB] at this; omega

/-- The registers kept by a candidate. -/
theorem keep_ne {M : ℕ} {q : Fin (48 + M)} (hq : q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) :
    q ≠ frontier ∧ q ≠ tag ∧ q ≠ deg ∧ q ≠ res ∧ q ≠ t ∧ q ≠ pp ∧ q ≠ ua ∧ q ≠ zv ∧ q ≠ ps ∧
      q ≠ fx ∧ q ≠ gi ∧ q ≠ nG ∧ q ≠ gp ∧ q ≠ gz ∧ q ≠ pv ∧ q ≠ xx ∧ q ≠ sx ∧ q ≠ ci := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Fin.ne_of_val_ne (by simp; omega)

/-- The registers kept by the start of the loop. -/
theorem keep_ne5 {M : ℕ} {q : Fin (48 + M)} (hq : q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 15)) :
    q ≠ pq ∧ q ≠ frontier ∧ q ≠ lim ∧ q ≠ pG ∧ q ≠ kk := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Fin.ne_of_val_ne (by simp; omega)

section BRegs

variable {C : MembershipCode O} {A : PairSetTestCode O}

/-- `Step5HW.pT`. -/
abbrev h0 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.pT
/-- `Step5HW.nn`. -/
abbrev h1 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.nn
/-- `Step5HW.beta`. -/
abbrev h2 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.beta
/-- `Step5HW.half`. -/
abbrev h3 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.half
/-- `Step5HW.frontier`. -/
abbrev h4 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.frontier
/-- `Step5HW.res`. -/
abbrev h5 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.res
/-- `Step5HW.pts`. -/
abbrev h6 : Fin (48 + KB C A) := gB (le_KB_h C A) Step5HW.pts
/-- `ActOrbitFW.pS`. -/
abbrev o0 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.pS
/-- `ActOrbitFW.px0`. -/
abbrev o1 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.px0
/-- `ActOrbitFW.pc`. -/
abbrev o2 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.pc
/-- `ActOrbitFW.nn`. -/
abbrev o3 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.nn
/-- `ActOrbitFW.beta`. -/
abbrev o4 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.beta
/-- `ActOrbitFW.half`. -/
abbrev o5 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.half
/-- `ActOrbitFW.frontier`. -/
abbrev o6 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.frontier
/-- `ActOrbitFW.fl`. -/
abbrev o7 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.fl
/-- `ActOrbitFW.cp`. -/
abbrev o8 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.cp
/-- `ActOrbitFW.res`. -/
abbrev o9 : Fin (48 + KB C A) := gB (le_KB_o C A) ActOrbitFW.res
/-- Bank register `A.tag`. -/
abbrev aTag : Fin (48 + KB C A) := gB (le_KB_a C A) A.tag
/-- Bank register `A.deg`. -/
abbrev aDeg : Fin (48 + KB C A) := gB (le_KB_a C A) A.deg
/-- Bank register `A.res`. -/
abbrev aRes : Fin (48 + KB C A) := gB (le_KB_a C A) A.res
/-- Bank register `A.frontier`. -/
abbrev aFr : Fin (48 + KB C A) := gB (le_KB_a C A) A.frontier

end BRegs

/-! ### The program -/

section Prog

variable (C : MembershipCode O) (A : PairSetTestCode O)

/-- **One orbit entry `idx`** `((u, z), σ)`: `pass` unless `u = 1` and every generator of
`G_{01}` fixes `z`; otherwise TEST_ACTION on the orbit of the directed cycle of `σ` through `0`. -/
def cand : Code .standard (48 + KB C A) := ram[
  t ← idx * three; t ← t + pq; t ← t + one; pp ← *t; t ← t + two; ps ← *t;
  ua ← *pp; t ← pp + one; zv ← *t;
  if ua = one then [
    fx ← one; gi ← #0; nG ← *pG; ⟪fixLoop⟫;
    if fx = zero then [ tag ← zero ] else [
      pv ← frontier; *pv ← nn; ci ← #0; ⟪zLoop⟫; xx ← #0; ci ← #0; ⟪cLoop⟫;
      t ← pv + one; frontier ← t + kk;
      ⟪TestCallW.code A (gB (le_KB_a C A)) pT pv pv nn thr kk beta half frontier⟫;
      tag ← aTag; deg ← aDeg; res ← aRes; frontier ← aFr ] ]
  else [ tag ← zero ] ]

/-- **Step 4** (`step4F O thr T`). -/
def code : Code .standard (48 + KB C A) := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; tag ← zero;
  if nn < two then [ tag ← zero ] else [
    pw ← frontier; *pw ← zero; t ← pw + one; *t ← one; t ← t + one; *t ← zero; t ← t + one;
    *t ← one; frontier ← t + one;
    h0 ← pT; h1 ← nn; h2 ← beta; h3 ← half; h4 ← frontier; h6 ← pw;
    ⟪(Step5HW.program C).rename (gB (le_KB_h C A))⟫; pG ← h5; frontier ← h4;
    kk ← nn * nn;
    o0 ← pT; o1 ← pw; o2 ← pw; o3 ← nn; o4 ← beta; o5 ← half; o6 ← frontier; o7 ← kk; o8 ← kk;
    ⟪(ActOrbitFW.program finPairActCode finPairEqCode).rename (gB (le_KB_o C A))⟫;
    pq ← o9; frontier ← o6; lim ← *pq; idx ← #0; done ← #0;
    ⟪FoLoopW.loop (cand C A) idx lim done tag zero one⟫ ] ]

/-- The instruction bound of one entry. -/
def candTime (k s : ℕ) : ℕ := 30 * (k * k) + 13 * k + A.time k s 0 0 (k * k) + 60

/-- The cost of the orbit enumeration of a pair (time and cells). -/
def orbF (k s : ℕ) : ℕ :=
  ActOrbitFW.time finPairActCode finPairEqCode k s 0 0 (k * k) +
    ActOrbitFW.alloc finPairActCode finPairEqCode k 0 0 (k * k)

/-- Its monotone envelope. -/
def orbB (k s : ℕ) : ℕ := monoEnv orbF k s

/-- **The instruction bound** of Step 4 (degree `k`, `s` generators). -/
def time (k s : ℕ) : ℕ := k * k * (candTime A k s + 8) + Step5HW.time C k s + orbB k s + 80

theorem candTime_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') :
    candTime A k s ≤ candTime A k' s' := by
  unfold candTime
  have e1 : k * k ≤ k' * k' := Nat.mul_le_mul hk hk
  have := A.time_mono hk hs (le_refl 0) (le_refl 0) e1
  omega

theorem time_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') : time C A k s ≤ time C A k' s' := by
  unfold time
  have h1 := candTime_mono A hk hs
  have e1 : k * k ≤ k' * k' := Nat.mul_le_mul hk hk
  have h2 : k * k * (candTime A k s + 8) ≤ k' * k' * (candTime A k' s' + 8) :=
    Nat.mul_le_mul e1 (by omega)
  have h3 := Step5HW.time_mono C hk hs
  have h4 : orbB k s ≤ orbB k' s' := monoEnv_mono _ hk hs
  omega

end Prog

/-! ### The invariant of the loop -/

/-- The inputs, the constants, the orbit list `QP`, the generators `PG` and memory below `F₀`. -/
def Q4 {M : ℕ} (w k h PT QP PG F₀ : ℕ) (m₀ : ℕ → ℕ) (y : Data (48 + M)) : Prop :=
  y.regs pT = PT ∧ y.regs nn = k ∧ y.regs thr = h ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs kk = k * k ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs pq = QP ∧ y.regs pG = PG ∧
    ∀ a < F₀, y.mem a = m₀ a

theorem q4_frame {M w k h PT QP PG F₀ : ℕ} {m₀ : ℕ → ℕ} (y z : Data (48 + M))
    (hy : Q4 w k h PT QP PG F₀ m₀ y) (hm : z.mem = y.mem)
    (hr : ∀ q, q ≠ idx → q ≠ done → z.regs q = y.regs q) : Q4 w k h PT QP PG F₀ m₀ z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hy
  refine ⟨(hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h1,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h2,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h3,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h4,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h5,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h6,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h7,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h8,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h9,
    (hr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans h10, fun a ha => ?_⟩
  rw [hm]; exact h11 a ha

/-- `Q4` from the kept registers and memory below `F₀`. -/
theorem q4_of_keep {M w k h PT QP PG F₀ : ℕ} {m₀ : ℕ → ℕ} (y z : Data (48 + M))
    (hy : Q4 w k h PT QP PG F₀ m₀ y) (hm : ∀ a < F₀, z.mem a = y.mem a)
    (hr : ∀ q : Fin (48 + M), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) → z.regs q = y.regs q) :
    Q4 w k h PT QP PG F₀ m₀ z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hy
  refine ⟨(hr _ (by simp)).trans h1, (hr _ (by simp)).trans h2, (hr _ (by simp)).trans h3,
    (hr _ (by simp)).trans h4, (hr _ (by simp)).trans h5, (hr _ (by simp)).trans h6,
    (hr _ (by simp)).trans h7, (hr _ (by simp)).trans h8, (hr _ (by simp)).trans h9,
    (hr _ (by simp)).trans h10, fun a ha => ?_⟩
  rw [hm a ha]; exact h11 a ha

/-! ### One orbit entry -/

section Cand

variable (C : MembershipCode O) (A : PairSetTestCode O)

set_option maxHeartbeats 32000000 in
/-- **One orbit entry.** -/
theorem cand_exec {w : ℕ} (hw : 2 ≤ w) {k h PT QP PG F₀ : ℕ} {T : List (Equiv.Perm (Fin k))}
    {L : List ((Fin k × Fin k) × SLP)} {m₀ : ℕ → ℕ} (hk2 : 2 ≤ k)
    (hT : PermListAt w m₀ PT T F₀) (hL : ActListAt finPairRep w m₀ QP T L F₀)
    (hG : PermListAt w m₀ PG (g01 O hk2 T) F₀) {j : ℕ} (hj : j < L.length)
    (y : Data (48 + KB C A)) (hQ : Q4 w k h PT QP PG F₀ m₀ y) (hidx : y.regs idx = j)
    (hzero : y.regs zero = 0) (hone : y.regs one = 1) (hlo : F₀ ≤ y.regs frontier)
    (hfit : Fits w (y.regs frontier + candTime A k T.length)) :
    ∃ z, ExecWithin w (cand C A) y z (candTime A k T.length) ∧ Q4 w k h PT QP PG F₀ m₀ z ∧
      TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res)
        (step4Cand O h T ⟨0, by omega⟩ ⟨1, by omega⟩ (orbEntry T L[j])) (z.regs frontier) ∧
      y.regs frontier ≤ z.regs frontier ∧
      z.regs frontier ≤ y.regs frontier + candTime A k T.length ∧
      ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) → z.regs q = y.regs q := by
  have hQ' := hQ
  obtain ⟨hPT, hnn, hthr, hbeta, hhalf, hkk, htwo, hthree, hpq, hpG, hmem⟩ := hQ'
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hfit ⊢
  obtain ⟨AT, hAT⟩ : ∃ v, A.time k T.length 0 0 (k * k) = v := ⟨_, rfl⟩
  have hct : candTime A k T.length = 30 * (k * k) + 13 * k + AT + 60 := by
    unfold candTime; rw [hAT]
  rw [hct] at hfit ⊢
  have hk0 : 0 < k := by omega
  have hlG := length_g01_le (O := O) hk2 T
  -- the entry
  obtain ⟨hLf, -, hLk⟩ := hL
  obtain ⟨hpt, -, hsig⟩ := hLk j hj
  obtain ⟨PP, hPP⟩ : ∃ v, m₀ (QP + 1 + 3 * j) = v := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ v, m₀ (QP + 3 + 3 * j) = v := ⟨_, rfl⟩
  rw [hPP] at hpt
  rw [hPS] at hsig
  obtain ⟨hppf, hpu, hpz⟩ := hpt
  obtain ⟨U, hU⟩ : ∃ v, ((L[j].1.1 : Fin k) : ℕ) = v := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ v, ((L[j].1.2 : Fin k) : ℕ) = v := ⟨_, rfl⟩
  rw [hU] at hpu
  rw [hZ] at hpz
  have hj3 : QP + 3 + 3 * j < F₀ := by omega
  have r1 : y.mem (j * 3 + QP + 1) = PP := by
    rw [hmem (j * 3 + QP + 1) (by omega), show j * 3 + QP + 1 = QP + 1 + 3 * j by ring, hPP]
  have r2 : y.mem (j * 3 + QP + 1 + 2) = PS := by
    rw [hmem (j * 3 + QP + 1 + 2) (by omega), show j * 3 + QP + 1 + 2 = QP + 3 + 3 * j by ring,
      hPS]
  have r3 : y.mem PP = U := by rw [hmem PP (by omega), hpu]
  have r4 : y.mem (PP + 1) = Z := by rw [hmem (PP + 1) (by omega), hpz]
  have f1 : Fits w (j * 3 + QP + 1 + 2) := hfit.of_le (by omega)
  have f2 : Fits w (PP + 1) := hfit.of_le (by omega)
  unfold cand
  refine WP.exists_execWithin ?_
  by_cases hu : U = 1
  swap
  · -- not an entry `((1, z), σ)`
    wram_exec [hidx, hthree, hpq, hone, r1, htwo, r2, r3, r4, hu, hzero]
    refine ⟨q4_of_keep y _ hQ (fun a ha => by wram_simp) (fun q hq => ?_), ?_,
      by wram_simp [hF]; omega, by wram_simp [hF]; omega, fun q hq => ?_⟩
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := keep_ne hq
      wram_simp
    · rw [step4Cand_of_ne hk2 _ (by show (L[j].1.1 : ℕ) ≠ 1; rw [hU]; exact hu)]
      show _ = 0
      wram_simp
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := keep_ne hq
      wram_simp
  -- the fixed-point test
  have rG : y.mem PG = (g01 O hk2 T).length := by
    rw [hmem PG (by have := hG.1; omega)]; exact hG.2.1
  wram_exec [hidx, hthree, hpq, hone, r1, htwo, r2, r3, r4, hu, hpG, rG]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) →
      y₁.regs q = y.regs q := by
    intro q hq
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, -⟩ := keep_ne hq
    subst hy₁; wram_simp
  have y₁fr : y₁.regs frontier = F := by subst hy₁; wram_simp [hF]
  have hG₁ : PermListAt w y₁.mem (y₁.regs pG) (g01 O hk2 T) F := by
    rw [k₁ pG (by simp), hpG, e₁]
    exact (hG.mono_mem fun a ha => hmem a ha).mono hlo
  obtain ⟨y₂, hy₂, hm₂, hr₂, hfx₂⟩ := fix_exec (z := L[j].1.2) y₁ hG₁
    (by subst hy₁; wram_simp [hpG, rG]) (by subst hy₁; wram_simp [hZ])
    (by subst hy₁; wram_simp [hone]) (by subst hy₁; wram_simp [hzero])
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) →
      y₂.regs q = y.regs q := by
    intro q hq
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, -⟩ := keep_ne hq
    rw [hr₂ q n11 n5 n13 n14 n10, k₁ q hq]
  have y₂fr : y₂.regs frontier = F := by
    rw [hr₂ frontier (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), y₁fr]
  have y₂zero : y₂.regs zero = 0 := (k₂ zero (by simp)).trans hzero
  have y₂one : y₂.regs one = 1 := (k₂ one (by simp)).trans hone
  have y₂nn : y₂.regs nn = k := (k₂ nn (by simp)).trans hnn
  have y₂kk : y₂.regs kk = k * k := (k₂ kk (by simp)).trans hkk
  have y₂ps : y₂.regs ps = PS := by
    rw [hr₂ ps (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    subst hy₁; wram_simp [hidx, hthree, hpq, hone, r1, htwo, r2]
  have m₂ : ∀ a, y₂.mem a = y.mem a := fun a => by rw [hm₂, e₁]
  by_cases hall : ((g01 O hk2 T).all fun g => decide (g L[j].1.2 = L[j].1.2)) = true
  swap
  · -- some generator moves `z`
    have hfx0 : y₂.regs fx = 0 := by rw [hfx₂, ite_eq_right hall]
    wram_exec [hfx0, y₂zero]
    refine ⟨q4_of_keep y _ hQ (fun a ha => by wram_simp; exact m₂ a) (fun q hq => ?_), ?_,
      by wram_simp [y₂fr, hF]; omega, by wram_simp [y₂fr, hF]; omega, fun q hq => ?_⟩
    · obtain ⟨n1, n2, n3, n4, -⟩ := keep_ne hq
      wram_simp; exact k₂ q hq
    · rw [step4Cand_of_not_fix hk2 _ (Bool.eq_false_iff.2 hall)]
      show _ = 0
      wram_simp
    · obtain ⟨n1, n2, n3, n4, -⟩ := keep_ne hq
      wram_simp; exact k₂ q hq
  -- the directed cycle and TEST_ACTION
  have hfx1 : y₂.regs fx = 1 := by rw [hfx₂, ite_eq_left hall]
  have f3 : Fits w (F + 1 + k * k) := hfit.of_le (by omega)
  wram_exec [hfx1, y₂zero, y₂fr, y₂nn]
  refine WP.name fun y₃ hy₃ => ?_
  have m₃ : ∀ a, a ≠ F → y₃.mem a = y.mem a := fun a ha => by
    subst hy₃; wram_simp [y₂fr]; exact m₂ a
  have m₃F : y₃.mem F = k := by subst hy₃; wram_simp [y₂fr, y₂nn]
  have k₃ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) →
      y₃.regs q = y.regs q := by
    intro q hq
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18⟩ :=
      keep_ne hq
    rw [← k₂ q hq]; subst hy₃; wram_simp
  obtain ⟨y₄, hy₄, hr₄, hm₄, hc₄⟩ := z_exec (V := F) (K := k * k) y₃
    (by subst hy₃; wram_simp [y₂fr]) (by rw [k₃ kk (by simp), hkk])
    (by rw [k₃ one (by simp), hone]) (by rw [k₃ zero (by simp), hzero])
    (by subst hy₃; wram_simp) f3
  refine WP.of_execWithin hy₄ ?_
  have y₄pv : y₄.regs pv = F := by
    rw [hr₄ pv (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; subst hy₃; wram_simp [y₂fr]
  have y₄ps : y₄.regs ps = PS := by
    rw [hr₄ ps (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; subst hy₃; wram_simp [y₂ps]
  have k₄ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) →
      y₄.regs q = y.regs q := by
    intro q hq
    obtain ⟨n1, n2, n3, n4, n5, -, -, -, -, -, -, -, -, -, -, -, -, n18⟩ := keep_ne hq
    rw [hr₄ q n18 n5, k₃ q hq]
  wram_exec []
  refine WP.name fun y₅ hy₅ => ?_
  have e₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hσ₅ : PermAt w y₅.mem PS (SLP.eval T L[j].2) F := by
    rw [e₅]
    refine (hsig.mono_mem fun a ha => ?_).mono hlo
    rw [hm₄ a (Or.inl (by omega)), m₃ a (by omega), hmem a ha]
  obtain ⟨y₆, hy₆, hr₆, hm₆, hc₆⟩ := c_exec (V := F) (PS := PS) (σ := SLP.eval T L[j].2)
    (x := ⟨0, hk0⟩) y₅ (by subst hy₅; wram_simp [y₄ps]) hσ₅
    (by subst hy₅; wram_simp; rw [k₄ nn (by simp), hnn]) (by subst hy₅; wram_simp [y₄pv])
    (by subst hy₅; wram_simp; rw [k₄ one (by simp), hone]) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (fun c hc => by rw [e₅]; exact hc₄ c hc) f3
  refine WP.of_execWithin hy₆ ?_
  have k₆ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) →
      y₆.regs q = y.regs q := by
    intro q hq
    obtain ⟨n1, n2, n3, n4, n5, -, -, -, -, -, -, -, -, -, -, n16, n17, n18⟩ := keep_ne hq
    rw [hr₆ q n18 n5 n17 n16]
    have : y₅.regs q = y₄.regs q := by subst hy₅; wram_simp
    rw [this, k₄ q hq]
  have y₆pv : y₆.regs pv = F := by
    rw [hr₆ pv (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])]
    subst hy₅; wram_simp [y₄pv]
  have y₆kk : y₆.regs kk = k * k := (k₆ kk (by simp)).trans hkk
  have y₆one : y₆.regs one = 1 := (k₆ one (by simp)).trans hone
  wram_exec [y₆pv, y₆kk, y₆one]
  refine WP.name fun y₇ hy₇ => ?_
  have e₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have k₇ : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 20)) →
      y₇.regs q = y.regs q := by
    intro q hq
    obtain ⟨n1, -, -, -, n5, -⟩ := keep_ne hq
    rw [← k₆ q hq]; subst hy₇; wram_simp
  have y₇fr : y₇.regs frontier = F + 1 + k * k := by subst hy₇; wram_simp [y₆pv, y₆kk, y₆one]
  have y₇pv : y₇.regs pv = F := by subst hy₇; wram_simp [y₆pv]
  have m₇ : ∀ a < F, y₇.mem a = y.mem a := fun a ha => by
    rw [e₇, hm₆ a (Or.inl (by omega)), e₅, hm₄ a (Or.inl (by omega)), m₃ a (by omega)]
  have hX₇ : finsetPairRep.At w y₇.mem (y₇.regs pv)
      (cycleEdges (SLP.eval T L[j].2) ⟨0, hk0⟩) (F + 1 + k * k) := by
    rw [y₇pv, e₇]
    refine ⟨le_refl _, ?_, fun a b => hc₆ a b⟩
    rw [hm₆ F (Or.inl (by omega)), e₅, hm₄ F (Or.inl (by omega)), m₃F]
  have hsrc : ∀ i : Fin A.r, gB (le_KB_a C A) i ≠ (pT : Fin (48 + KB C A)) ∧
      gB (le_KB_a C A) i ≠ pv ∧ gB (le_KB_a C A) i ≠ pv ∧ gB (le_KB_a C A) i ≠ nn ∧
      gB (le_KB_a C A) i ≠ thr ∧ gB (le_KB_a C A) i ≠ kk ∧ gB (le_KB_a C A) i ≠ beta ∧
      gB (le_KB_a C A) i ≠ half ∧ gB (le_KB_a C A) i ≠ frontier :=
    fun i => ⟨gB_ne _ i _ (by simp), gB_ne _ i _ (by simp), gB_ne _ i _ (by simp),
      gB_ne _ i _ (by simp), gB_ne _ i _ (by simp), gB_ne _ i _ (by simp),
      gB_ne _ i _ (by simp), gB_ne _ i _ (by simp), gB_ne _ i _ (by simp)⟩
  have hAt : A.time k T.length (unitCtxRep.size (N := k) ())
      (finsetPairRep.size (cycleEdges (SLP.eval T L[j].2) ⟨0, hk0⟩)) (k * k) = AT := by
    rw [← hAT]; rfl
  obtain ⟨y₈, hy₈, hto, -, hlo₈, hhi₈, hmem₈, hframe₈⟩ :=
    TestCallW.exec A (gB_injective (le_KB_a C A)) hsrc hw y₇ (N := k) (f := F + 1 + k * k)
      (h := h) (u := k * k) (S := T) (c := ())
      (x₀ := cycleEdges (SLP.eval T L[j].2) ⟨0, hk0⟩)
      (by rw [k₇ beta (by simp), hbeta]) (by rw [k₇ half (by simp), hhalf]) y₇fr
      (by rw [k₇ nn (by simp), hnn]) (by rw [k₇ thr (by simp), hthr])
      (by rw [k₇ kk (by simp), hkk])
      (by
        rw [k₇ pT (by simp), hPT]
        exact (hT.mono_mem fun a ha => by rw [m₇ a (by omega), hmem a ha]).mono (by omega))
      trivial hX₇ (hfit.of_le (by rw [hAt]; omega))
  refine WP.of_execWithin hy₈ ?_
  rw [hAt] at hhi₈
  have k₈ : ∀ q : Fin (48 + KB C A), q.val < 48 → y₈.regs q = y₇.regs q := fun q hq =>
    hframe₈ q fun i => gB_ne _ i q hq
  obtain ⟨TG, hTG⟩ : ∃ v, y₈.regs (aTag (A := A) (C := C)) = v := ⟨_, rfl⟩
  obtain ⟨DG, hDG⟩ : ∃ v, y₈.regs (aDeg (A := A) (C := C)) = v := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ v, y₈.regs (aRes (A := A) (C := C)) = v := ⟨_, rfl⟩
  obtain ⟨F₈, hF₈⟩ : ∃ v, y₈.regs (aFr (A := A) (C := C)) = v := ⟨_, rfl⟩
  have hto' : TestOutAt w y₈.mem TG DG PN
      (testAction O h (KL90.eqRel (X := Finset (Fin k × Fin k))) T
        (cycleEdges (SLP.eval T L[j].2) ⟨0, hk0⟩) (k * k)) F₈ := by
    rw [← hTG, ← hDG, ← hPN, ← hF₈]; exact hto
  have hlo₈' : F + 1 + k * k ≤ F₈ := by rw [← hF₈]; exact hlo₈
  have hhi₈' : F₈ ≤ F + 1 + k * k + AT := by rw [← hF₈]; exact hhi₈
  wram_exec [hTG, hDG, hPN, hF₈]
  refine ⟨q4_of_keep y _ hQ (fun a ha => ?_) (fun q hq => ?_), ?_, by wram_simp; omega,
    by wram_simp; omega, fun q hq => ?_⟩
  · wram_simp
    rw [hmem₈ a (by omega), m₇ a (by omega)]
  · obtain ⟨n1, n2, n3, n4, -⟩ := keep_ne hq
    wram_simp
    rw [k₈ q (by omega), k₇ q hq]
  · rw [step4Cand_of_fix hk2 _ (show ((orbEntry T L[j]).1.1 : ℕ) = 1 from hU.trans hu)
      (show ((g01 O hk2 T).all fun g => decide (g (orbEntry T L[j]).1.2 =
        (orbEntry T L[j]).1.2)) = true from hall)]
    wram_simp
    exact hto'
  · obtain ⟨n1, n2, n3, n4, -⟩ := keep_ne hq
    wram_simp
    rw [k₈ q (by omega), k₇ q hq]

end Cand

/-! ### Step 4 -/

section Main

variable (C : MembershipCode O) (A : PairSetTestCode O)

set_option maxHeartbeats 32000000 in
/-- **Step 4 on the word RAM.** With generators `T` (`PermListAt`, degree `k` in `nn`) at `pT`
below the frontier `f`, the threshold `h` in `thr`, `radix w` and `w / 2` in `beta`, `half`, the
program computes `step4F O h T` (`TestOutAt`) within `time C A k |T|` instructions, in the shape
of `StepCodeW.exec`. -/
theorem exec {w : ℕ} (x : Data (48 + KB C A)) {k f h : ℕ} {T : List (Equiv.Perm (Fin k))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = k) (hthr : x.regs thr = h)
    (hT : PermListAt w x.mem (x.regs pT) T f) (hfit : Fits w (f + time C A k T.length)) :
    CitedRun w (code C A) x frontier [pT, nn, thr, beta, half] f (time C A k T.length) fun y =>
      TestOutAt w y.mem (y.regs tag) (y.regs deg) (y.regs res) (step4F O h T)
        (y.regs frontier) := by
  obtain ⟨PT, hPT⟩ : ∃ v, x.regs pT = v := ⟨_, rfl⟩
  rw [hPT] at hT
  obtain ⟨CT, hCT⟩ : ∃ v, candTime A k T.length = v := ⟨_, rfl⟩
  obtain ⟨HT, hHT⟩ : ∃ v, Step5HW.time C k T.length = v := ⟨_, rfl⟩
  obtain ⟨OB, hOB⟩ : ∃ v, orbB k T.length = v := ⟨_, rfl⟩
  have htime : time C A k T.length = k * k * (CT + 8) + HT + OB + 80 := by
    unfold time; rw [hCT, hHT, hOB]
  rw [htime] at hfit ⊢
  have hdist : k * k * (CT + 8) = k * k * CT + 8 * (k * k) := by ring
  have f1 : Fits w (f + 4) := hfit.of_le (by omega)
  unfold CitedRun code
  refine WP.exists_execWithin ?_
  by_cases hk : 2 ≤ k
  · have hk' : ¬k < 2 := by omega
    have hk0 : 0 < k := by omega
    wram_exec [hnn, hk', hf]
    -- the generators of `G_{01}`
    refine WP.name fun y₁ hy₁ => ?_
    have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by
      have e0 : a ≠ f := by omega
      have e1 : a ≠ f + 1 := by omega
      have e2 : a ≠ f + 1 + 1 := by omega
      have e3 : a ≠ f + 1 + 1 + 1 := by omega
      subst hy₁; wram_simp
    have s₁ : ∀ q : Fin (48 + KB C A), q.val < 48 → q ≠ one → q ≠ zero → q ≠ two →
        q ≠ three → q ≠ tag → q ≠ pw → q ≠ t → q ≠ frontier → y₁.regs q = x.regs q := by
      intro q hq e1 e2 e3 e4 e5 e6 e7 e8
      have := fun (r : ℕ) (hr : r ≤ KB C A) (i : Fin r) => gB_ne hr i q hq
      subst hy₁; wram_simp
    have hβ : WordsAt y₁.mem f
        (([⟨0, hk0⟩, ⟨1, by omega⟩] : List (Fin k)).map Fin.val) (f + 4) := by
      refine ⟨by simp, fun a ha => ?_⟩
      simp only [List.length_map, List.length_cons, List.length_nil] at ha
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · subst hy₁; wram_simp [hf]; rfl
      · subst hy₁; wram_simp [hf]; rfl
    have hβ' : WordsAt y₁.mem (f + 2)
        (([⟨0, hk0⟩, ⟨1, by omega⟩] : List (Fin k)).map Fin.val) (f + 4) := by
      refine ⟨by simp, fun a ha => ?_⟩
      simp only [List.length_map, List.length_cons, List.length_nil] at ha
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · subst hy₁; wram_simp [hf]; rfl
      · subst hy₁; wram_simp [hf]; rfl
    have hP₁ : y₁.mem f = 0 ∧ y₁.mem (f + 1) = 1 := by
      constructor <;> (subst hy₁; wram_simp [hf])
    have hfitH : Fits w (f + 4 + Step5HW.time C k T.length) := hfit.of_le (by rw [hHT]; omega)
    have a1 : y₁.regs h4 = f + 4 := by subst hy₁; wram_simp [hf, gB]
    have a2 : y₁.regs h1 = k := by subst hy₁; wram_simp [hnn, gB]
    have a3 : y₁.regs h2 = radix w := by subst hy₁; wram_simp [hbeta, gB]
    have a4 : y₁.regs h3 = w / 2 := by subst hy₁; wram_simp [hhalf, gB]
    have a5 : y₁.regs h0 = PT := by subst hy₁; wram_simp [hPT, gB]
    have a6 : PermListAt w y₁.mem (y₁.regs h0) T (f + 4) := by
      rw [a5]
      exact (hT.mono_mem fun a ha => m₁ a ha).mono (by omega)
    have a7 : y₁.regs h6 = f := by subst hy₁; wram_simp [hf, gB]
    wram_call (Step5HW.exec C hw (y₁.comap (gB (le_KB_h C A))) (N := k) (f := f + 4) (P := f)
        (T := T) (βa := [⟨0, hk0⟩, ⟨1, by omega⟩]) (βb := [⟨0, hk0⟩, ⟨1, by omega⟩]) rfl rfl
        a1 a2 a3 a4 a6 a7 hβ hβ' hfitH)
      renamed (gB_injective (le_KB_h C A)) with y₂ ⟨⟨hH₂, hlo₂, hhi₂, hmem₂, -⟩, hout₂⟩
    obtain ⟨R₂, hR₂⟩ : ∃ v, y₂.regs h5 = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs h4 = v := ⟨_, rfl⟩
    have hH₂' : PermListAt w y₂.mem R₂ (g01 O hk T) F₂ := by
      rw [← hR₂, ← hF₂]; exact hH₂
    have hlo₂' : f + 4 ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ f + 4 + HT := by rw [← hF₂, ← hHT]; exact hhi₂
    have k₂ : ∀ q : Fin (48 + KB C A), q.val < 48 → y₂.regs q = y₁.regs q :=
      fun q hq => hout₂ q fun i => gB_ne _ i q hq
    have m₂ : ∀ a < f + 4, y₂.mem a = y₁.mem a := fun a ha => hmem₂ a ha
    have y₂pT : y₂.regs pT = PT := by
      rw [k₂ pT (by simp), s₁ pT (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hPT]
    have y₂nn : y₂.regs nn = k := by
      rw [k₂ nn (by simp), s₁ nn (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hnn]
    have y₂thr : y₂.regs thr = h := by
      rw [k₂ thr (by simp), s₁ thr (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hthr]
    have y₂beta : y₂.regs beta = radix w := by
      rw [k₂ beta (by simp), s₁ beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hbeta]
    have y₂half : y₂.regs half = w / 2 := by
      rw [k₂ half (by simp), s₁ half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), hhalf]
    have y₂pw : y₂.regs pw = f := by rw [k₂ pw (by simp)]; subst hy₁; wram_simp [hf]
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
    have y₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by simp)]; subst hy₁; wram_simp
    have y₂two : y₂.regs two = 2 := by rw [k₂ two (by simp)]; subst hy₁; wram_simp
    have y₂three : y₂.regs three = 3 := by rw [k₂ three (by simp)]; subst hy₁; wram_simp
    have y₂tag : y₂.regs tag = 0 := by rw [k₂ tag (by simp)]; subst hy₁; wram_simp
    have f2 : Fits w (k * k) := hfit.of_le (by
      have : k * k ≤ k * k * CT + 8 * (k * k) := by omega
      omega)
    wram_exec [hR₂, hF₂, y₂nn, y₂pT, y₂pw, y₂beta, y₂half]
    -- the orbit of `(0, 1)`
    refine WP.name fun y₃ hy₃ => ?_
    have e₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have s₃ : ∀ q : Fin (48 + KB C A), q.val < 48 → q ≠ pG → q ≠ frontier → q ≠ kk →
        y₃.regs q = y₂.regs q := by
      intro q hq e1 e2 e3
      have := fun (r : ℕ) (hr : r ≤ KB C A) (i : Fin r) => gB_ne hr i q hq
      subst hy₃; wram_simp
    have hlenL := length_actOrbit_pairEq_le T (⟨0, hk0⟩, ⟨1, by omega⟩) (k * k)
    rw [actOrbit_pairEq_eq_map, List.length_map] at hlenL
    have hal : ActOrbitFW.alloc finPairActCode finPairEqCode k (unitCtxRep.size (N := k) ())
        (finPairRep.size ((⟨0, hk0⟩, ⟨1, by omega⟩) : Fin k × Fin k)) (k * k) ≤ OB := by
      rw [← hOB]
      exact le_trans (show _ ≤ orbF k T.length by unfold orbF; exact Nat.le_add_left _ _)
        (le_monoEnv orbF k T.length)
    have htm : ActOrbitFW.time finPairActCode finPairEqCode k T.length
        (unitCtxRep.size (N := k) ())
        (finPairRep.size ((⟨0, hk0⟩, ⟨1, by omega⟩) : Fin k × Fin k)) (k * k) ≤ OB := by
      rw [← hOB]
      exact le_trans (show _ ≤ orbF k T.length by unfold orbF; exact Nat.le_add_right _ _)
        (le_monoEnv orbF k T.length)
    obtain ⟨y₄, hy₄, hL₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -, -, -, hframe₄⟩ :=
      ActOrbitFW.exec_rename finPairActCode finPairEqCode (gB (le_KB_o C A))
        (gB_injective _) hw y₃ (N := k) (f := F₂) (S := T) (c := ())
        (x₀ := (⟨0, hk0⟩, ⟨1, by omega⟩)) (fuel := k * k) (cap := k * k) (ℓ := k * k)
        (by show y₃.regs o6 = F₂; subst hy₃; wram_simp [hF₂])
        (by show y₃.regs o3 = k; subst hy₃; wram_simp [y₂nn])
        (by show y₃.regs o4 = radix w; subst hy₃; wram_simp [y₂beta])
        (by show y₃.regs o5 = w / 2; subst hy₃; wram_simp [y₂half])
        (by show y₃.regs o7 = k * k; subst hy₃; wram_simp [y₂nn])
        (by show y₃.regs o8 = k * k; subst hy₃; wram_simp [y₂nn])
        (by
          show PermListAt w y₃.mem (y₃.regs o0) T F₂
          rw [show y₃.regs o0 = PT by subst hy₃; wram_simp [y₂pT], e₃]
          exact ((hT.mono_mem fun a ha => by rw [m₂ a (by omega), m₁ a ha]).mono (by omega)))
        (by
          show finPairRep.At w y₃.mem (y₃.regs o1) _ F₂
          rw [show y₃.regs o1 = f by subst hy₃; wram_simp [y₂pw], e₃]
          refine ⟨by omega, ?_, ?_⟩
          · rw [m₂ f (by omega)]; exact hP₁.1
          · rw [m₂ (f + 1) (by omega)]; exact hP₁.2)
        trivial hlenL (hfit.of_le (by omega))
    refine WP.of_execWithin hy₄ ?_
    obtain ⟨QP, hQP⟩ : ∃ v, y₄.regs o9 = v := ⟨_, rfl⟩
    obtain ⟨F₀, hF₀⟩ : ∃ v, y₄.regs o6 = v := ⟨_, rfl⟩
    set L := actIterCap (fun (g : Equiv.Perm (Fin k)) (x : Fin k × Fin k) => (g x.1, g x.2))
      KL90.eqRel T (k * k) (k * k) [((⟨0, hk0⟩, ⟨1, by omega⟩), [])] with hLdef
    have hL₄' : ActListAt finPairRep w y₄.mem QP T L F₀ := by
      rw [← hQP, ← hF₀]; exact hL₄
    have hlo₄' : F₂ ≤ F₀ := by rw [← hF₀]; exact hlo₄
    have hhi₄' : F₀ ≤ F₂ + OB := by
      rw [← hF₀]; exact hhi₄.trans (by have := hal; omega)
    have k₄ : ∀ q : Fin (48 + KB C A), q.val < 48 → y₄.regs q = y₃.regs q :=
      fun q hq => hframe₄ q fun i => gB_ne _ i q hq
    have m₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, e₃]
    have hlenQ : y₄.mem QP = L.length := hL₄'.2.1
    have hQPF : QP + 1 + 3 * L.length ≤ F₀ := hL₄'.1
    have f3 : Fits w F₀ := hfit.of_le (by omega)
    wram_exec [hQP, hF₀, hlenQ]
    refine WP.name fun y₅ hy₅ => ?_
    have e₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    have s₅ : ∀ q : Fin (48 + KB C A), q.val < 48 → q ≠ pq → q ≠ frontier → q ≠ lim →
        q ≠ idx → q ≠ done → y₅.regs q = y₄.regs q := by
      intro q hq e1 e2 e3 e4 e5
      subst hy₅; wram_simp
    have y₅k : ∀ q : Fin (48 + KB C A), q.val < 48 → q ≠ pq → q ≠ frontier → q ≠ lim →
        q ≠ idx → q ≠ done → q ≠ pG → q ≠ kk → y₅.regs q = y₂.regs q := by
      intro q hq e1 e2 e3 e4 e5 e6 e7
      rw [s₅ q hq e1 e2 e3 e4 e5, k₄ q hq, s₃ q hq e6 e2 e7]
    have m₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
      rw [e₅, m₄ a (by omega), m₂ a (by omega), m₁ a ha]
    have hT₅ : PermListAt w y₅.mem PT T F₀ :=
      (hT.mono_mem fun a ha => m₅ a ha).mono (by omega)
    have hG₅ : PermListAt w y₅.mem R₂ (g01 O hk T) F₀ := by
      rw [e₅]; exact (hH₂'.mono_mem fun a ha => m₄ a ha).mono hlo₄'
    have hL₅ : ActListAt finPairRep w y₅.mem QP T L F₀ := by rw [e₅]; exact hL₄'
    have y₅kk : y₅.regs kk = k * k := by
      rw [s₅ kk (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), k₄ kk (by simp)]
      subst hy₃; wram_simp [y₂nn]
    have y₅pG : y₅.regs pG = R₂ := by
      rw [s₅ pG (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), k₄ pG (by simp)]
      subst hy₃; wram_simp [hR₂]
    have y₅q : ∀ q : Fin (48 + KB C A), (q.val < 5 ∨ (9 ≤ q.val ∧ q.val < 15)) → q ≠ idx →
        q ≠ done → y₅.regs q = y₂.regs q := fun q hq e1 e2 => by
      obtain ⟨n1, n2, n3, n6, n7⟩ := keep_ne5 hq
      exact y₅k q (by omega) n1 n2 n3 e1 e2 n6 n7
    have hQ₅ : Q4 w k h PT QP R₂ F₀ y₅.mem y₅ :=
      ⟨(y₅q pT (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₂pT,
        (y₅q nn (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₂nn,
        (y₅q thr (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₂thr,
        (y₅q beta (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₂beta,
        (y₅q half (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₂half,
        y₅kk, (y₅q two (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₂two,
        (y₅q three (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans y₂three,
        by subst hy₅; wram_simp [hQP], y₅pG, fun _ _ => rfl⟩
    have hLk : L.length ≤ k * k := hlenL
    have hcand : ∀ (j : ℕ) (hj : j < (L.map (orbEntry T)).length) (y : Data (48 + KB C A)),
        Q4 w k h PT QP R₂ F₀ y₅.mem y → (fun _ => True) y → y.regs idx = j →
        y.regs lim = (L.map (orbEntry T)).length → y.regs done = 0 → y.regs zero = 0 →
        y.regs one = 1 → F₀ ≤ y.regs frontier → y.regs frontier ≤ F₀ + j * CT →
        ∃ z, ExecWithin w (cand C A) y z CT ∧ Q4 w k h PT QP R₂ F₀ y₅.mem z ∧
          TestOutAt w z.mem (z.regs tag) (z.regs deg) (z.regs res)
            (step4Cand O h T ⟨0, hk0⟩ ⟨1, by omega⟩ (L.map (orbEntry T))[j]) (z.regs frontier) ∧
          (step4Cand O h T ⟨0, hk0⟩ ⟨1, by omega⟩ (L.map (orbEntry T))[j] = .pass →
            (fun _ => True) z) ∧
          y.regs frontier ≤ z.regs frontier ∧ z.regs frontier ≤ y.regs frontier + CT ∧
          z.regs idx = j ∧ z.regs lim = (L.map (orbEntry T)).length ∧ z.regs done = 0 ∧
          z.regs zero = 0 ∧ z.regs one = 1 := by
      intro j hj y hQ _ hidx hlim hdone hzero hone hlo hhi
      rw [List.length_map] at hj hlim
      have hjT : (j + 1) * CT ≤ k * k * CT := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hjT
      obtain ⟨z, hz, hQz, houtz, hloz, hhiz, hkz⟩ :=
        cand_exec C A hw hk hT₅ hL₅ hG₅ hj y hQ hidx hzero hone hlo
          (hfit.of_le (by rw [hCT]; omega))
      rw [hCT] at hz hhiz
      refine ⟨z, hz, hQz, ?_, fun _ => trivial, hloz, hhiz, (hkz idx (by simp)).trans hidx,
        (hkz lim (by simp)).trans (by rw [hlim, List.length_map]), (hkz done (by simp)).trans hdone,
        (hkz zero (by simp)).trans hzero, (hkz one (by simp)).trans hone⟩
      rw [List.getElem_map]
      exact houtz
    obtain ⟨y₆, hy₆, hQ₆, hout₆, hlo₆, hhi₆⟩ :=
      FoLoopW.exec (cand := cand C A) (idx := idx) (lim := lim) (done := done) (tag := tag)
        (deg := deg) (res := res) (frontier := frontier) (zero := zero) (one := one) (w := w)
        (fo := step4Cand O h T ⟨0, hk0⟩ ⟨1, by omega⟩) (l := L.map (orbEntry T))
        (Q := Q4 w k h PT QP R₂ F₀ y₅.mem) (Rd := fun _ => True) (Tc := CT) (F₀ := F₀)
        (by simp [Fin.ext_iff]) q4_frame (fun _ _ _ _ _ => trivial)
        (by rw [List.length_map]; exact hfit.of_le (by omega)) hcand y₅ hQ₅ trivial
        (by subst hy₅; wram_simp)
        (by rw [List.length_map]; subst hy₅; wram_simp [hQP, hlenQ])
        (by subst hy₅; wram_simp)
        (by
          rw [y₅k tag (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
          exact y₂tag)
        (by rw [y₅q zero (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y₂zero)
        (by rw [y₅q one (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]; exact y₂one)
        (by subst hy₅; wram_simp [hF₀])
    rw [List.length_map] at hy₆ hhi₆
    refine WP.of_execWithin hy₆ ?_
    obtain ⟨q1, q2, q3, q4, q5, -, -, -, -, -, q11⟩ := hQ₆
    have hlT : L.length * (CT + 8) ≤ k * k * (CT + 8) := Nat.mul_le_mul_right _ hLk
    have hlC : L.length * CT ≤ k * k * CT := Nat.mul_le_mul_right _ hLk
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => ?_, fun q hq => ?_⟩
    · rw [step4F_of_two_le hk, actOrbit_pairEq_eq_map]; exact hout₆
    · rw [q11 a (by omega), m₅ a ha]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [q1, hPT]
      · rw [q2, hnn]
      · rw [q3, hthr]
      · rw [q4, hbeta]
      · rw [q5, hhalf]
  · have hk' : k < 2 := by omega
    wram_exec [hnn, hk', hf]
    refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a ha => by wram_simp,
      fun q hq => ?_⟩
    · rw [step4F_of_lt hk]
      wram_simp
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> wram_simp

/-- **Step 4 as a step code.** -/
def stepCode : StepCodeW O (@step4F O) where
  r := 48 + KB C A
  code := code C A
  pT := pT
  nn := nn
  thr := thr
  beta := beta
  half := half
  frontier := frontier
  tag := tag
  deg := deg
  res := res
  roles_nodup := by simp [Fin.ext_iff]
  time := time C A
  time_mono := time_mono C A
  exec {_} x {_ _ _} {_} hw hbeta hhalf hf hnn hthr hT hfit :=
    exec C A x hw hbeta hhalf hf hnn hthr hT hfit

theorem stepCode_code : (stepCode C A).code = code C A := rfl

end Main

end PnsStep4W

end ShortestVectorLIP.WordRAM.KL90W
