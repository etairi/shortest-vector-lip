import ShortestVectorLIP.WordRAM.IQS.RegularizeW5

/-!
# [IQS18] on the word RAM, VIII (continued): the window loop

The window loop `RegularizeW.program`: the setup (`setup_exec`: the dimensions from the header of `B`, the full
masks), the while loop over the rounds with its invariant (`Inv`, `body_step`), and the end (`final`). The main
theorem `RegularizeW.exec` is the contract of `RegularizeSpec`: the program computes
`iqsRegularize MaxMinorFinder.bareiss B d r X` within `RegularizeW.time RU SM p m n d r h` instructions and cells. It
proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RegularizeW

/-! ### The setup -/

/-- The registers `≥ 384` written by the setup. -/
def setupRegs : List (Fin 448) := [one, three, t, mm, nn, lim, rd, cnt, done, pXc, pR, pC, rgFrontier]

set_option maxHeartbeats 16000000 in
/-- **The setup**: `m`, `n` from the header of `B` (`RatFamAt`), `m + n + 1`, `r d`, the counters, the coefficients
`X` at `pXc` and the full masks at `pR`, `pC` (`FillW`). -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 448) {p m n d r F PB PX : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    (hf : x.regs rgFrontier = F) (hpb : x.regs rgPb = PB) (hpx : x.regs rgPx = PX) (hd : x.regs rgD = d)
    (hr : x.regs rgR = r) (hB : RatFamAt w x.mem PB B F)
    (hfit : Fits w (F + m + n + 3)) (hfl : Fits w (m + n + 1)) (hfrd : Fits w (r * d)) :
    ∃ y, ExecWithin w setup x y (FillW.time m + FillW.time n + 20) ∧
      y.regs one = 1 ∧ y.regs three = 3 ∧ y.regs lim = m + n + 1 ∧ y.regs mm = m ∧ y.regs nn = n ∧
      y.regs rd = r * d ∧ y.regs cnt = 0 ∧ y.regs done = 0 ∧ y.regs pXc = PX ∧
      MaskAt y.mem (y.regs pR) (fun _ : Fin m => true) (y.regs rgFrontier) ∧
      MaskAt y.mem (y.regs pC) (fun _ : Fin n => true) (y.regs rgFrontier) ∧
      y.regs rgFrontier = F + m + n ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 448, 384 ≤ q.val → q ∉ setupRegs → y.regs q = x.regs q := by
  obtain ⟨hB₀, -, hBm, hBn, -⟩ := hB
  have hBn' : x.mem (PB + 1 + 1) = n := by rw [show PB + 1 + 1 = PB + 2 by omega]; exact hBn
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hf1 : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (PB + 1 + 1) := hfit.of_le (by omega)
  have hfmn : Fits w (m + n) := hfl.of_le (by omega)
  unfold setup
  wram_exec [hpb, hBm, hBn', hr, hd, hpx, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ q : Fin 448, 384 ≤ q.val → q ∉ setupRegs → x₁.regs q = x.regs q := by
    intro q hq hn
    simp only [setupRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃⟩ := hn
    have b₁ := ne_bank (c := fFr) hq (by decide)
    have b₂ := ne_bank (c := fNk) hq (by decide)
    subst hx₁; wram_simp
  have x₁n : x₁.regs nn = n := by subst hx₁; wram_simp [hBn']
  have x₁m : x₁.regs mm = m := by subst hx₁; wram_simp [hBm]
  wram_call (FillW.exec_rename (natBank (k := 8) (n := 448) (by norm_num)) (natBank_injective _) hw x₁
    (k := m) (f := F) (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp [hBm]) (hfit.of_le (by omega)))
    with x₂ ⟨hres₂, hR₂, hF₂, hm₂, -, hout₂⟩
  have k₂ : ∀ q : Fin 448, 8 ≤ q.val → x₂.regs q = x₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have r₂R : x₂.regs fRes = F := hres₂
  have r₂F : x₂.regs fFr = F + m := hF₂
  rw [hF₂] at hR₂
  have x₂n : x₂.regs nn = n := by rw [k₂ nn (by decide), x₁n]
  wram_exec [r₂R, r₂F, x₂n]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have k₃ : ∀ q : Fin 448, 384 ≤ q.val → q ≠ pR → q ≠ rgFrontier → x₃.regs q = x₂.regs q := by
    intro q hq h₁ h₂
    have b₁ := ne_bank (c := fFr) hq (by decide)
    have b₂ := ne_bank (c := fNk) hq (by decide)
    subst hx₃; wram_simp
  wram_call (FillW.exec_rename (natBank (k := 8) (n := 448) (by norm_num)) (natBank_injective _) hw x₃
    (k := n) (f := F + m) (by subst hx₃; wram_simp [r₂F]) (by subst hx₃; wram_simp [x₂n]) (hfit.of_le (by omega)))
    with x₄ ⟨hres₄, hC₄, hF₄, hm₄, -, hout₄⟩
  have k₄ : ∀ q : Fin 448, 8 ≤ q.val → x₄.regs q = x₃.regs q := fun q hq => hout₄ q (natBank_ne _ hq)
  have r₄R : x₄.regs fRes = F + m := hres₄
  have r₄F : x₄.regs fFr = F + m + n := hF₄
  rw [hF₄] at hC₄
  have x₄pR : x₄.regs pR = F := by rw [k₄ pR (by decide)]; subst hx₃; wram_simp [r₂R]
  have hR₄ : MaskAt x₄.mem F (fun _ : Fin m => true) (F + m + n) :=
    (hR₂.mono_mem fun c hc => by rw [hm₄ c hc, em₃]).mono (by omega)
  wram_exec [r₄R, r₄F]
  have kz : ∀ q : Fin 448, 384 ≤ q.val → q ∉ setupRegs → x₄.regs q = x.regs q := by
    intro q hq hn
    have hn' := hn
    simp only [setupRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, n₁₁, -, n₁₃⟩ := hn'
    rw [k₄ q (by omega), k₃ q hq n₁₁ n₁₃, k₂ q (by omega), k₁ q hq hn]
  have tr : ∀ q : Fin 448, 384 ≤ q.val → q ≠ pR → q ≠ rgFrontier → x₄.regs q = x₁.regs q := fun q hq h₁ h₂ => by
    rw [k₄ q (by omega), k₃ q hq h₁ h₂, k₂ q (by omega)]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have x₁lim : x₁.regs lim = m + n + 1 := by subst hx₁; wram_simp [hBm, hBn']
  have x₁rd : x₁.regs rd = r * d := by subst hx₁; wram_simp [hr, hd]
  have x₁cnt : x₁.regs cnt = 0 := by subst hx₁; wram_simp
  have x₁done : x₁.regs done = 0 := by subst hx₁; wram_simp
  have x₁pxc : x₁.regs pXc = PX := by subst hx₁; wram_simp [hpx]
  refine ⟨by wram_simp [tr one (by decide) (by decide) (by decide), x₁one],
    by wram_simp [tr three (by decide) (by decide) (by decide), x₁three],
    by wram_simp [tr lim (by decide) (by decide) (by decide), x₁lim],
    by wram_simp [tr mm (by decide) (by decide) (by decide), x₁m],
    by wram_simp [tr nn (by decide) (by decide) (by decide), x₁n],
    by wram_simp [tr rd (by decide) (by decide) (by decide), x₁rd],
    by wram_simp [tr cnt (by decide) (by decide) (by decide), x₁cnt],
    by wram_simp [tr done (by decide) (by decide) (by decide), x₁done],
    by wram_simp [tr pXc (by decide) (by decide) (by decide), x₁pxc],
    by wram_simp [x₄pR]; exact hR₄, by wram_simp; exact hC₄, by wram_simp, fun a ha => ?_, fun q hq hn => ?_⟩
  · wram_simp
    rw [hm₄ a (by omega), em₃, hm₂ a ha, em₁]
  · have hn' := hn
    simp only [setupRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃⟩ := hn'
    wram_simp
    exact kz q hq hn

/-! ### The loop -/

/-- **The invariant of the window loop** for the input data `x`, the family `B` at `PB` and the coefficients `X₀` at
`PX`, below the frontier `F`: the registers of the setup, the memory below `F`, a frontier at most
`F + m + n + cnt · roundTime`, and either the loop runs (`done = 0`) with masks `aR`, `aC` at `pR`, `pC` and
coefficients `X` at `pXc` such that the rest of the window loop, `m + n + 1 - cnt` rounds from `(aR, aC, X)`, is
`iqsRegularize MaxMinorFinder.bareiss B d r X₀`, or it is done (`done = 1`, `cnt = m + n + 1`) with that result at
`rgRes`, `rgWin`. -/
def Inv (RU : RoundUpRankSpec) (SM : SizedMinorSpec) (w : ℕ) (x : Data 448) {p m n d : ℕ} (r h F PB PX : ℕ)
    (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (X₀ : Fin p → Matrix (Fin d) (Fin d) ℚ) (y : Data 448) : Prop :=
  y.regs rgBeta = radix w ∧ y.regs rgHalf = w / 2 ∧ y.regs rgPb = PB ∧ y.regs rgD = d ∧ y.regs rgR = r ∧
    y.regs rgPx = PX ∧ y.regs one = 1 ∧ y.regs three = 3 ∧ y.regs lim = m + n + 1 ∧ y.regs mm = m ∧
    y.regs nn = n ∧ y.regs rd = r * d ∧ (∀ a < F, y.mem a = x.mem a) ∧ F ≤ y.regs rgFrontier ∧
    y.regs cnt ≤ m + n + 1 ∧ y.regs rgFrontier ≤ F + m + n + y.regs cnt * roundTime RU SM p m n d r h ∧
    ((y.regs done = 0 ∧ ∃ (aR : Fin m → Bool) (aC : Fin n → Bool) (X : Fin p → Matrix (Fin d) (Fin d) ℚ),
        MaskAt y.mem (y.regs pR) aR (y.regs rgFrontier) ∧ MaskAt y.mem (y.regs pC) aC (y.regs rgFrontier) ∧
        RatFamAt w y.mem (y.regs pXc) X (y.regs rgFrontier) ∧ IqsFracBound X (h + r + d) ∧
        iqsWindowLoop MaxMinorFinder.bareiss B d r (m + n + 1 - y.regs cnt) aR aC X =
          iqsRegularize MaxMinorFinder.bareiss B d r X₀) ∨
      (y.regs done = 1 ∧ y.regs cnt = m + n + 1 ∧
        RatFamAt w y.mem (y.regs rgRes) (iqsRegularize MaxMinorFinder.bareiss B d r X₀).1 (y.regs rgFrontier) ∧
        OptWindowAt y.mem (y.regs rgWin) (iqsRegularize MaxMinorFinder.bareiss B d r X₀).2 (y.regs rgFrontier)))

/-- The frontier after `j + 1 ≤ m + n + 1` rounds fits. -/
theorem round_fits {F m n j RT S : ℕ} (hj : j + 1 ≤ m + n + 1) :
    F + m + n + j * RT + RT ≤ F + ((m + n + 1) * (RT + 2) + S) := by
  have h₁ : (j + 1) * RT ≤ (m + n + 1) * RT := Nat.mul_le_mul_right _ hj
  have h₂ : (j + 1) * RT = j * RT + RT := Nat.succ_mul j RT
  have h₃ : (m + n + 1) * (RT + 2) = (m + n + 1) * RT + 2 * (m + n + 1) := by ring
  omega

set_option maxHeartbeats 4000000 in
/-- **One round preserves the invariant** and decreases the number `m + n + 1 - cnt` of rounds left. -/
theorem body_step (RU : RoundUpRankSpec) (SM : SizedMinorSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 448)
    {p m n d r h F PB PX : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X₀ : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hB : RatFamAt w x.mem PB B F) (hBs : IqsFracBound B h)
    (hfit : Fits w (F + time RU SM p m n d r h)) (y : Data 448) (hy : Inv RU SM w x r h F PB PX B X₀ y)
    (hc : (Cond.lt cnt lim).Holds y) :
    ∃ z, ExecWithin w (body RU.program SM.program) y z (roundTime RU SM p m n d r h) ∧
      Inv RU SM w x r h F PB PX B X₀ z ∧ m + n + 1 - z.regs cnt < m + n + 1 - y.regs cnt := by
  obtain ⟨yβ, yh, ypb, yd, yr, ypx, yone, ythree, ylim, ymm, ynn, yrd, ymem, yF, ycnt, yFb, ycase⟩ := hy
  rw [Cond.holds_lt, ylim] at hc
  obtain ⟨j, hj⟩ : ∃ j, y.regs cnt = j := ⟨_, rfl⟩
  rw [hj] at hc ycnt yFb ycase ⊢
  rcases ycase with ⟨ydone, aR, aC, X, hR, hC, hX, hXs, hloop⟩ | ⟨-, hcm, -⟩
  swap
  · omega
  obtain ⟨FY, hFY⟩ : ∃ v, y.regs rgFrontier = v := ⟨_, rfl⟩
  rw [hFY] at hR hC hX yF yFb
  obtain ⟨RT, hRT⟩ : ∃ T, roundTime RU SM p m n d r h = T := ⟨_, rfl⟩
  rw [hRT] at yFb ⊢
  have hTime : time RU SM p m n d r h =
      (m + n + 1) * (RT + 2) + (2 * (FillW.time (m + n) + (m + n)) + 60) := by
    rw [time, hRT]; ring
  rw [hTime] at hfit
  have hfr := round_fits (F := F) (S := 2 * (FillW.time (m + n) + (m + n)) + 60) (RT := RT) (show j + 1 ≤ m + n + 1 by omega)
  have hBy : RatFamAt w y.mem PB B FY := (hB.mono_mem ymem).mono yF
  have hFits : Fits w (FY + roundTime RU SM p m n d r h) := by rw [hRT]; exact hfit.of_le (by omega)
  have hfj : Fits w (j + 1) := hfit.of_le (by
    have : (m + n + 1) ≤ (m + n + 1) * (RT + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  obtain ⟨z, hrun, hinl, hinr, hFz₁, hFz₂, hmz, hkz⟩ :=
    round_exec RU SM hw y (j := j) (L := m + n + 1) yβ yh hFY ypb yd yr rfl rfl rfl yrd ymm ynn yone ythree ylim hj
      hBy hR hC hX hBs hXs hFits hfj
  rw [hRT] at hrun hFz₂
  have kz : ∀ q : Fin 448, 384 ≤ q.val → q ∉ roundRegs → z.regs q = y.regs q := hkz
  have zmem : ∀ a < F, z.mem a = x.mem a := fun a ha => by rw [hmz a (by omega), ymem a ha]
  refine ⟨z, hrun, ?_, ?_⟩
  · cases hround : iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X with
    | inl res =>
      obtain ⟨hres₁, hres₂, hdz, hcz⟩ := hinl res hround
      have hres : res = iqsRegularize MaxMinorFinder.bareiss B d r X₀ := by
        rw [← hloop, show m + n + 1 - j = (m + n - j) + 1 by omega, iqsWindowLoop_succ, hround]
      subst hres
      have hRTz : (j + 1) * RT ≤ z.regs cnt * RT := Nat.mul_le_mul_right _ (by omega)
      have h₂ : (j + 1) * RT = j * RT + RT := Nat.succ_mul j RT
      refine ⟨by rw [kz rgBeta (by decide) (by decide), yβ], by rw [kz rgHalf (by decide) (by decide), yh],
        by rw [kz rgPb (by decide) (by decide), ypb], by rw [kz rgD (by decide) (by decide), yd],
        by rw [kz rgR (by decide) (by decide), yr], by rw [kz rgPx (by decide) (by decide), ypx],
        by rw [kz one (by decide) (by decide), yone], by rw [kz three (by decide) (by decide), ythree],
        by rw [kz lim (by decide) (by decide), ylim], by rw [kz mm (by decide) (by decide), ymm],
        by rw [kz nn (by decide) (by decide), ynn], by rw [kz rd (by decide) (by decide), yrd], zmem,
        by omega, by omega, by rw [hRT]; omega, Or.inr ⟨hdz, hcz, hres₁, hres₂⟩⟩
    | inr st =>
      obtain ⟨hRz, hCz, hXz, hXsz, hdz, hcz⟩ := hinr st hround
      have hRTz : (j + 1) * RT ≤ z.regs cnt * RT := Nat.mul_le_mul_right _ (by omega)
      have h₂ : (j + 1) * RT = j * RT + RT := Nat.succ_mul j RT
      refine ⟨by rw [kz rgBeta (by decide) (by decide), yβ], by rw [kz rgHalf (by decide) (by decide), yh],
        by rw [kz rgPb (by decide) (by decide), ypb], by rw [kz rgD (by decide) (by decide), yd],
        by rw [kz rgR (by decide) (by decide), yr], by rw [kz rgPx (by decide) (by decide), ypx],
        by rw [kz one (by decide) (by decide), yone], by rw [kz three (by decide) (by decide), ythree],
        by rw [kz lim (by decide) (by decide), ylim], by rw [kz mm (by decide) (by decide), ymm],
        by rw [kz nn (by decide) (by decide), ynn], by rw [kz rd (by decide) (by decide), yrd], zmem,
        by omega, by omega, by rw [hRT]; omega,
        Or.inl ⟨by rw [hdz, ydone], st.1, st.2.1, st.2.2, hRz, hCz, hXz, hXsz, ?_⟩⟩
      rw [hcz, ← hloop, show m + n + 1 - j = (m + n + 1 - (j + 1)) + 1 by omega, iqsWindowLoop_succ, hround]
  · rcases (show z.regs cnt = m + n + 1 ∨ z.regs cnt = j + 1 by
      cases hround : iqsWindowRound MaxMinorFinder.bareiss B d r aR aC X with
      | inl res => exact Or.inl (hinl res hround).2.2.2
      | inr st => exact Or.inr (hinr st hround).2.2.2.2.2) with hcz | hcz <;> omega

/-! ### The end -/

set_option maxHeartbeats 4000000 in
/-- **The end of the loop**: from the invariant with no round left (`cnt = m + n + 1`), the result of
`iqsRegularize` at `rgRes`, `rgWin`. -/
theorem final_exec (RU : RoundUpRankSpec) (SM : SizedMinorSpec) {w : ℕ} (x : Data 448)
    {p m n d r h F PB PX : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X₀ : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (y : Data 448) (hy : Inv RU SM w x r h F PB PX B X₀ y) (hc : ¬(Cond.lt cnt lim).Holds y)
    (hfit : Fits w (y.regs rgFrontier + 3)) :
    ∃ z, ExecWithin w final y z 8 ∧
      RatFamAt w z.mem (z.regs rgRes) (iqsRegularize MaxMinorFinder.bareiss B d r X₀).1 (z.regs rgFrontier) ∧
      OptWindowAt z.mem (z.regs rgWin) (iqsRegularize MaxMinorFinder.bareiss B d r X₀).2 (z.regs rgFrontier) ∧
      y.regs rgFrontier ≤ z.regs rgFrontier ∧ z.regs rgFrontier ≤ y.regs rgFrontier + 3 ∧
      (∀ a < y.regs rgFrontier, z.mem a = y.mem a) ∧ z.regs rgBeta = y.regs rgBeta ∧
      z.regs rgHalf = y.regs rgHalf ∧ z.regs rgPb = y.regs rgPb ∧ z.regs rgD = y.regs rgD ∧
      z.regs rgR = y.regs rgR ∧ z.regs rgPx = y.regs rgPx := by
  obtain ⟨-, -, -, -, -, -, yone, ythree, ylim, -, -, -, -, -, ycnt, -, ycase⟩ := hy
  rw [Cond.holds_lt, ylim] at hc
  have hf₀ : Fits w 0 := hfit.of_le (by omega)
  obtain ⟨FY, hFY⟩ : ∃ v, y.regs rgFrontier = v := ⟨_, rfl⟩
  rw [hFY] at hfit ycase ⊢
  rcases ycase with ⟨ydone, aR, aC, X, -, -, hX, -, hloop⟩ | ⟨ydone, -, hres₁, hres₂⟩
  · have hcm : y.regs cnt = m + n + 1 := by omega
    rw [hcm, Nat.sub_self, iqsWindowLoop_zero] at hloop
    rw [← hloop]
    unfold final
    wram_exec [ydone, yone, hFY, ythree]
    have hmF : ∀ c < FY, Function.update y.mem FY 0 c = y.mem c := fun c hc =>
      Function.update_of_ne (by omega) _ _
    refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    · wram_simp
      exact (hX.mono_mem hmF).mono (by omega)
    · wram_simp
      exact ⟨by omega, by simp⟩
    · have : FY ≠ a := by omega
      wram_simp
  · unfold final
    wram_exec [ydone, yone]
    refine ⟨?_, ?_, by wram_simp [hFY]; omega, by wram_simp [hFY]; omega, fun a _ => by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    · wram_simp [hFY]
      exact hres₁
    · wram_simp [hFY]
      exact hres₂

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
