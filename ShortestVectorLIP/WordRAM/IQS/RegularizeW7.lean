import ShortestVectorLIP.WordRAM.IQS.RegularizeW6

/-!
# [IQS18] on the word RAM, VIII (continued): the contract `RegularizeSpec`

`RegularizeW.exec`: the window loop on the word RAM computes `iqsRegularize MaxMinorFinder.bareiss B d r X`
([IQS18] Lemma 4.1 over `ℚ`) within `RegularizeW.time RU SM p m n d r h` instructions and cells, for `B` and `X` of
fractions of size `h`. With `RegularizeW.time_mono` and the closed form `RegularizeW.time_le`, this gives
`RegularizeW.regularizeSpec RU SM : RegularizeSpec` from any `RU : RoundUpRankSpec` and `SM : SizedMinorSpec`. It
proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RegularizeW

/-! ### The contract -/

set_option maxHeartbeats 4000000 in
/-- **The window loop of [IQS18] Lemma 4.1 on the word RAM** (the contract of `RegularizeSpec`). For the family `B`
at `rgPb` and the coefficients `X` at `rgPx` below the frontier `F` (`RatFamAt`), both of fractions of size `h`, the
program writes `iqsRegularize MaxMinorFinder.bareiss B d r X`: the coefficients at `rgRes` (`RatFamAt`) and the
optional window at `rgWin` (`OptWindowAt`), within `time RU SM p m n d r h` instructions and cells; the memory below
`F` and the input registers are unchanged. -/
theorem exec (RU : RoundUpRankSpec) (SM : SizedMinorSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 448)
    {p m n d r h F PB PX : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : x.regs rgBeta = radix w) (hhalf : x.regs rgHalf = w / 2) (hf : x.regs rgFrontier = F)
    (hpb : x.regs rgPb = PB) (hd : x.regs rgD = d) (hr : x.regs rgR = r) (hpx : x.regs rgPx = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F) (hBs : IqsFracBound B h)
    (hXs : IqsFracBound X h) (hfit : Fits w (F + time RU SM p m n d r h)) :
    ∃ y, ExecWithin w (program RU.program SM.program) x y (time RU SM p m n d r h) ∧
      RatFamAt w y.mem (y.regs rgRes) (iqsRegularize MaxMinorFinder.bareiss B d r X).1 (y.regs rgFrontier) ∧
      OptWindowAt y.mem (y.regs rgWin) (iqsRegularize MaxMinorFinder.bareiss B d r X).2 (y.regs rgFrontier) ∧
      F ≤ y.regs rgFrontier ∧ y.regs rgFrontier ≤ F + time RU SM p m n d r h ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs rgBeta = radix w ∧ y.regs rgHalf = w / 2 ∧
      y.regs rgPb = PB ∧ y.regs rgD = d ∧ y.regs rgR = r ∧ y.regs rgPx = PX := by
  have hfitT := hfit
  obtain ⟨RT, hRT⟩ : ∃ T, roundTime RU SM p m n d r h = T := ⟨_, rfl⟩
  obtain ⟨FT, hFT⟩ : ∃ T, FillW.time (m + n) = T := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ v, (m + n + 1) * RT = v := ⟨_, rfl⟩
  have hTime : time RU SM p m n d r h = M + 2 * (m + n + 1) + 2 * (FT + (m + n)) + 60 := by
    rw [time, hRT, hFT, ← hM]; ring
  have hFm : FillW.time m ≤ FT := by rw [← hFT]; unfold FillW.time; omega
  have hFn : FillW.time n ≤ FT := by rw [← hFT]; unfold FillW.time; omega
  have hRTle : RT ≤ M := by rw [← hM]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hrdRT : r * d ≤ RT := by
    rw [← hRT]; unfold roundTime backTime BlocksW.time; omega
  have hloopT : (m + n + 1) * (RT + 2) = M + 2 * (m + n + 1) := by rw [← hM]; ring
  rw [hTime] at hfit
  obtain ⟨x₀, hrun₀, x₀one, x₀three, x₀lim, x₀mm, x₀nn, x₀rd, x₀cnt, x₀done, x₀pxc, hR₀, hC₀, hF₀, hm₀, hk₀⟩ :=
    setup_exec hw x (B := B) hf hpb hpx hd hr hB (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by omega))
  have hInv₀ : Inv RU SM w x r h F PB PX B X x₀ := by
    refine ⟨by rw [hk₀ rgBeta (by decide) (by decide), hbeta], by rw [hk₀ rgHalf (by decide) (by decide), hhalf],
      by rw [hk₀ rgPb (by decide) (by decide), hpb], by rw [hk₀ rgD (by decide) (by decide), hd],
      by rw [hk₀ rgR (by decide) (by decide), hr], by rw [hk₀ rgPx (by decide) (by decide), hpx], x₀one, x₀three,
      x₀lim, x₀mm, x₀nn, x₀rd, hm₀, by omega, by omega, by rw [x₀cnt, hF₀, Nat.zero_mul]; omega,
      Or.inl ⟨x₀done, fun _ => true, fun _ => true, X, hR₀, hC₀, ?_, hXs.mono (by omega), ?_⟩⟩
    · rw [x₀pxc, hF₀]
      exact (hX.mono_mem hm₀).mono (by omega)
    · rw [x₀cnt, Nat.sub_zero]
      exact (iqsRegularize_eq MaxMinorFinder.bareiss B d r X).symm
  obtain ⟨y, hrun, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt cnt lim)
    (body := body RU.program SM.program) (Inv RU SM w x r h F PB PX B X) (fun y' => m + n + 1 - y'.regs cnt)
    (fun y' hy' hc' => body_step RU SM hw x hB hBs hfitT y' hy' hc') hInv₀
  rw [x₀cnt, Nat.sub_zero, hRT, hloopT] at hrun
  have hIy' := hIy
  obtain ⟨yβ, yh, ypb, yd, yr, ypx, -, -, -, -, -, -, ymem, yF, ycnt, yFb, -⟩ := hIy'
  rw [hRT] at yFb
  have hcRT : y.regs cnt * RT ≤ M := by rw [← hM]; exact Nat.mul_le_mul_right _ ycnt
  obtain ⟨z, hrunz, hres₁, hres₂, hFz₁, hFz₂, hmz, hzβ, hzh, hzpb, hzd, hzr, hzpx⟩ :=
    final_exec RU SM x y hIy hstop (hfit.of_le (by omega))
  unfold program
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hrun₀ ?_)
  refine WP.seq (WP.of_execWithin hrun ?_)
  refine WP.of_execWithin hrunz ?_
  refine ⟨by rw [hTime]; omega, hres₁, hres₂, by omega, by rw [hTime]; omega, fun a ha => ?_, by rw [hzβ, yβ],
    by rw [hzh, yh], by rw [hzpb, ypb], by rw [hzd, yd], by rw [hzr, yr], by rw [hzpx, ypx]⟩
  rw [hmz a (by omega), ymem a ha]

/-! ### Monotonicity -/

/-- `BlowupMatW.time` is monotone. -/
theorem blowupMatW_time_mono {p p' m m' n n' D D' β β' ℓ ℓ' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hD : D ≤ D') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    BlowupMatW.time p m n D β ℓ ≤ BlowupMatW.time p' m' n' D' β' ℓ' := by
  unfold BlowupMatW.time
  have h₁ := BlowupMatW.ents_mono hm hn hD
  have h₂ := BlowupMatW.entryTime_mono hp hβ hℓ
  have h₃ := Nat.mul_le_mul h₁ (Nat.add_le_add_right h₂ 2)
  omega

/-- `BlowupMatW.alloc` is monotone. -/
theorem blowupMatW_alloc_mono {p p' m m' n n' D D' β β' ℓ ℓ' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hD : D ≤ D') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    BlowupMatW.alloc p m n D β ℓ ≤ BlowupMatW.alloc p' m' n' D' β' ℓ' := by
  unfold BlowupMatW.alloc
  have h₁ := BlowupMatW.ents_mono hm hn hD
  have h₂ := BlowupMatW.entryAlloc_mono hp hβ hℓ
  have h₃ := Nat.mul_le_mul h₁ (Nat.add_le_add_right h₂ 1)
  have h₄ := Nat.mul_le_mul hm hD
  have h₅ := Nat.mul_le_mul hn hD
  omega

/-- `frontTime` is monotone. -/
theorem frontTime_mono (RU : RoundUpRankSpec) (SM : SizedMinorSpec) {p p' m m' n n' d d' r r' h h' : ℕ}
    (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hr : r ≤ r') (hh : h ≤ h') :
    frontTime RU SM p m n d r h ≤ frontTime RU SM p' m' n' d' r' h' := by
  unfold frontTime
  have hβ : bitsB h r d ≤ bitsB h' r' d' := by unfold bitsB; omega
  have h₁ := MaskW.time_mono hp hm hn
  have h₂ := MaskW.alloc_mono hp hm hn
  have h₃ := RU.time_mono hp hm hn hd hr (show h + r + d ≤ h' + r' + d' by omega)
  have h₄ := blowupMatW_time_mono hp hm hn hd hβ hβ
  have h₅ := blowupMatW_alloc_mono hp hm hn hd hβ hβ
  have h₆ := SM.time_mono (Nat.mul_le_mul hm hd) (Nat.mul_le_mul hn hd)
    (show p + h + r + d ≤ p' + h' + r' + d' by omega)
  omega

/-- `backTime` is monotone. -/
theorem backTime_mono {m m' n n' d d' r r' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hr : r ≤ r') :
    backTime m n d r ≤ backTime m' n' d' r' := by
  unfold backTime
  have h₁ := BlocksW.time_mono (Nat.mul_le_mul hr hd) (show m + n ≤ m' + n' by omega) hd
  have h₂ := BlocksW.alloc_mono (show m + n ≤ m' + n' by omega) hd
  have h₃ : MaskUpdW.time (m + n) ≤ MaskUpdW.time (m' + n') := by unfold MaskUpdW.time; omega
  omega

/-- **`time` is monotone.** -/
theorem time_mono (RU : RoundUpRankSpec) (SM : SizedMinorSpec) {p m n d r h p' m' n' d' r' h' : ℕ}
    (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hr : r ≤ r') (hh : h ≤ h') :
    time RU SM p m n d r h ≤ time RU SM p' m' n' d' r' h' := by
  unfold time roundTime
  have h₁ := frontTime_mono RU SM hp hm hn hd hr hh
  have h₂ := backTime_mono hm hn hd hr
  have h₃ := Nat.mul_le_mul (show m + n + 1 ≤ m' + n' + 1 by omega)
    (show frontTime RU SM p m n d r h + backTime m n d r + 2 ≤
      frontTime RU SM p' m' n' d' r' h' + backTime m' n' d' r' + 2 by omega)
  have h₄ : FillW.time (m + n) ≤ FillW.time (m' + n') := by unfold FillW.time; omega
  omega

/-! ### The closed form -/

/-- The exponent of the closed form. -/
def expo (RU : RoundUpRankSpec) (SM : SizedMinorSpec) : ℕ :=
  RU.eP + RU.eMN + RU.eD + RU.eR + RU.eH + (SM.eM + SM.eN + SM.eB) + 11

/-- The constant of the closed form. -/
def const (RU : RoundUpRankSpec) (SM : SizedMinorSpec) : ℕ := 2 * RU.C + 2 * SM.C + 1090611

/-- Powers of `Z ≥ 1` grow with the exponent. -/
theorem pow_le_pow_of_one_le {Z a b : ℕ} (hZ : 1 ≤ Z) (hab : a ≤ b) : Z ^ a ≤ Z ^ b :=
  Nat.pow_le_pow_right hZ hab

set_option maxHeartbeats 1600000 in
/-- **The closed form**: `time RU SM p m n d r h ≤ const · Z ^ expo` for `Z = (p+1)(m+n+1)(d+1)(r+1)(h+1)`. -/
theorem time_le_pow (RU : RoundUpRankSpec) (SM : SizedMinorSpec) (p m n d r h : ℕ) :
    time RU SM p m n d r h ≤
      const RU SM * ((p + 1) * (m + n + 1) * (d + 1) * (r + 1) * (h + 1)) ^ expo RU SM := by
  obtain ⟨Z, hZdef⟩ : ∃ Z, (p + 1) * (m + n + 1) * (d + 1) * (r + 1) * (h + 1) = Z := ⟨_, rfl⟩
  rw [hZdef]
  -- the factors
  have hp1 : 1 ≤ p + 1 := by omega
  have hmn1 : 1 ≤ m + n + 1 := by omega
  have hd1 : 1 ≤ d + 1 := by omega
  have hr1 : 1 ≤ r + 1 := by omega
  have hh1 : 1 ≤ h + 1 := by omega
  have hpZ : p + 1 ≤ Z := by
    rw [← hZdef]
    calc p + 1 = (p + 1) * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hmnZ : m + n + 1 ≤ Z := by
    rw [← hZdef]
    calc m + n + 1 = 1 * (m + n + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hdZ : d + 1 ≤ Z := by
    rw [← hZdef]
    calc d + 1 = 1 * 1 * (d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hrZ : r + 1 ≤ Z := by
    rw [← hZdef]
    calc r + 1 = 1 * 1 * 1 * (r + 1) * 1 := by ring
      _ ≤ _ := by gcongr
  have hhZ : h + 1 ≤ Z := by
    rw [← hZdef]
    calc h + 1 = 1 * 1 * 1 * 1 * (h + 1) := by ring
      _ ≤ _ := by gcongr
  have hZ : 1 ≤ Z := by omega
  have hmZ : m + 1 ≤ Z := by omega
  have hnZ : n + 1 ≤ Z := by omega
  have hhrd : h + r + d + 1 ≤ Z := by
    rw [← hZdef]
    calc h + r + d + 1 ≤ 1 * 1 * (d + 1) * (r + 1) * (h + 1) := by
          nlinarith [Nat.zero_le (d * r), Nat.zero_le (d * h), Nat.zero_le (r * h), Nat.zero_le (d * r * h)]
      _ ≤ _ := by gcongr
  have hphrd : p + h + r + d + 1 ≤ Z := by
    rw [← hZdef]
    calc p + h + r + d + 1 ≤ (p + 1) * 1 * (d + 1) * (r + 1) * (h + 1) := by
          nlinarith [Nat.zero_le (p * d), Nat.zero_le (p * r), Nat.zero_le (p * h), Nat.zero_le (d * r),
            Nat.zero_le (d * h), Nat.zero_le (r * h), Nat.zero_le (p * d * r), Nat.zero_le (p * d * h),
            Nat.zero_le (p * r * h), Nat.zero_le (d * r * h), Nat.zero_le (p * d * r * h)]
      _ ≤ _ := by gcongr
  have hmd : m * d + 1 ≤ Z := by
    rw [← hZdef]
    calc m * d + 1 ≤ 1 * (m + n + 1) * (d + 1) * 1 * 1 := by ring_nf; nlinarith
      _ ≤ _ := by gcongr
  have hnd : n * d + 1 ≤ Z := by
    rw [← hZdef]
    calc n * d + 1 ≤ 1 * (m + n + 1) * (d + 1) * 1 * 1 := by ring_nf; nlinarith
      _ ≤ _ := by gcongr
  have hmnd : (m + n) * d + (m + n) + 1 ≤ Z := by
    rw [← hZdef]
    calc (m + n) * d + (m + n) + 1 ≤ 1 * (m + n + 1) * (d + 1) * 1 * 1 := by ring_nf; nlinarith
      _ ≤ _ := by gcongr
  have hrd : r * d + 1 ≤ Z := by
    rw [← hZdef]
    calc r * d + 1 ≤ 1 * 1 * (d + 1) * (r + 1) * 1 := by ring_nf; nlinarith
      _ ≤ _ := by gcongr
  set E₀ := RU.eP + RU.eMN + RU.eD + RU.eR + RU.eH + (SM.eM + SM.eN + SM.eB) + 10 with hE₀
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  have hZ3 : Z ^ 2 ≤ Z ^ 3 := pow_le_pow_of_one_le hZ (by norm_num)
  have hZ10 : Z ^ 3 ≤ Z ^ 10 := pow_le_pow_of_one_le hZ (by norm_num)
  have hZE : Z ^ 10 ≤ Z ^ E₀ := pow_le_pow_of_one_le hZ (by omega)
  have hZ1 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ
  -- the masked family
  have hMask : MaskW.time p m n + MaskW.alloc p m n ≤ 97 * Z ^ 3 := by
    have e₁ : MaskW.time p m n = p * (m * n * 22 + 19) + 43 := by
      unfold MaskW.time SelMatW.famTime SelMatW.coreTime; ring
    have e₂ : MaskW.alloc p m n = (p + 1) * (m * n + 2) + p + 9 := by
      unfold MaskW.alloc SelMatW.famAlloc; ring
    rw [e₁, e₂]
    have hmn : m * n ≤ Z ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have k₁ : p * (m * n * 22 + 19) ≤ Z * (Z ^ 2 * 22 + 19 * Z ^ 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have k₂ : (p + 1) * (m * n + 2) ≤ Z * (Z ^ 2 + 2 * Z ^ 2) := Nat.mul_le_mul hpZ (by omega)
    have k₃ : Z * Z ^ 2 = Z ^ 3 := by ring
    have k₄ : Z * (Z ^ 2 * 22 + 19 * Z ^ 2) = 41 * Z ^ 3 := by ring
    have k₅ : Z * (Z ^ 2 + 2 * Z ^ 2) = 3 * Z ^ 3 := by ring
    omega
  -- the rank rounded up
  have hRU : RU.time p m n d r (h + r + d) ≤
      RU.C * Z ^ (RU.eP + RU.eMN + RU.eD + RU.eR + RU.eH) := by
    calc RU.time p m n d r (h + r + d)
        ≤ RU.C * (p + 1) ^ RU.eP * (m + n + 1) ^ RU.eMN * (d + 1) ^ RU.eD * (r + 1) ^ RU.eR *
            (h + r + d + 1) ^ RU.eH := RU.time_le _ _ _ _ _ _
      _ ≤ RU.C * Z ^ RU.eP * Z ^ RU.eMN * Z ^ RU.eD * Z ^ RU.eR * Z ^ RU.eH := by gcongr
      _ = RU.C * Z ^ (RU.eP + RU.eMN + RU.eD + RU.eR + RU.eH) := by rw [pow_add, pow_add, pow_add, pow_add]; ring
  -- the blow-up matrix
  have hβ : bitsB h r d + 1 ≤ 3 * Z := by unfold bitsB; omega
  have hBM : BlowupMatW.time p m n d (bitsB h r d) (bitsB h r d) +
      BlowupMatW.alloc p m n d (bitsB h r d) (bitsB h r d) ≤ 1090116 * Z ^ 10 := by
    have k₀ : (p + 1) ^ 3 * (m + 1) * (n + 1) * (d + 1) ^ 2 ≤ Z ^ 3 * Z * Z * Z ^ 2 := by gcongr
    have k₁ := BlowupMatW.time_le p m n d (bitsB h r d) (bitsB h r d)
    have k₂ := BlowupMatW.alloc_le p m n d (bitsB h r d) (bitsB h r d)
    have k₃ : 40072 * ((p + 1) ^ 3 * (m + 1) * (n + 1) * (d + 1) ^ 2) * (bitsB h r d + 1) *
        (bitsB h r d + 1) ^ 2 ≤ 40072 * (Z ^ 3 * Z * Z * Z ^ 2) * (3 * Z) * (3 * Z) ^ 2 := by gcongr
    have k₄ : 908 * ((p + 1) ^ 3 * (m + 1) * (n + 1) * (d + 1) ^ 2) * (bitsB h r d + 1) *
        (bitsB h r d + 1) ≤ 908 * (Z ^ 3 * Z * Z * Z ^ 2) * (3 * Z) * (3 * Z) := by gcongr
    have k₅ : 40072 * (Z ^ 3 * Z * Z * Z ^ 2) * (3 * Z) * (3 * Z) ^ 2 = 1081944 * Z ^ 10 := by ring
    have k₆ : 908 * (Z ^ 3 * Z * Z * Z ^ 2) * (3 * Z) * (3 * Z) = 8172 * Z ^ 9 := by ring
    have k₇ : Z ^ 9 ≤ Z ^ 10 := pow_le_pow_of_one_le hZ (by norm_num)
    omega
  -- the minor
  have hSM : SM.time (m * d) (n * d) (p + h + r + d) ≤ SM.C * Z ^ (SM.eM + SM.eN + SM.eB) := by
    calc SM.time (m * d) (n * d) (p + h + r + d)
        ≤ SM.C * (m * d + 1) ^ SM.eM * (n * d + 1) ^ SM.eN * (p + h + r + d + 1) ^ SM.eB := SM.time_le _ _ _
      _ ≤ SM.C * Z ^ SM.eM * Z ^ SM.eN * Z ^ SM.eB := by gcongr
      _ = SM.C * Z ^ (SM.eM + SM.eN + SM.eB) := by rw [pow_add, pow_add]; ring
  -- the blocks
  have hBl : BlocksW.time (r * d) (m + n) d + BlocksW.alloc (m + n) d ≤ 89 * Z ^ 2 := by
    unfold BlocksW.time BlocksW.alloc
    omega
  have hUp : MaskUpdW.time (m + n) ≤ 16 * Z := by unfold MaskUpdW.time; omega
  have hFi : FillW.time (m + n) + (m + n) ≤ 12 * Z := by unfold FillW.time; omega
  -- lift to `Z ^ E₀`
  have hRUE : Z ^ (RU.eP + RU.eMN + RU.eD + RU.eR + RU.eH) ≤ Z ^ E₀ := pow_le_pow_of_one_le hZ (by omega)
  have hSME : Z ^ (SM.eM + SM.eN + SM.eB) ≤ Z ^ E₀ := pow_le_pow_of_one_le hZ (by omega)
  have hRU' := hRU.trans (Nat.mul_le_mul_left RU.C hRUE)
  have hSM' := hSM.trans (Nat.mul_le_mul_left SM.C hSME)
  have hround : roundTime RU SM p m n d r h + 2 ≤ (2 * RU.C + 2 * SM.C + 1090527) * Z ^ E₀ := by
    unfold roundTime frontTime backTime
    have e : (2 * RU.C + 2 * SM.C + 1090527) * Z ^ E₀ =
        2 * (RU.C * Z ^ E₀) + 2 * (SM.C * Z ^ E₀) + 1090527 * Z ^ E₀ := by ring
    rw [e]
    omega
  have hexp : expo RU SM = E₀ + 1 := by rw [expo, hE₀]
  rw [hexp, pow_succ, time]
  have h₁ : (m + n + 1) * (roundTime RU SM p m n d r h + 2) ≤
      Z * ((2 * RU.C + 2 * SM.C + 1090527) * Z ^ E₀) := Nat.mul_le_mul hmnZ hround
  have h₂ : Z ≤ Z ^ E₀ * Z := by
    calc Z = 1 * Z := (one_mul Z).symm
      _ ≤ Z ^ E₀ * Z := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hZ)
  have e₁ : Z * ((2 * RU.C + 2 * SM.C + 1090527) * Z ^ E₀) =
      (2 * RU.C + 2 * SM.C + 1090527) * (Z ^ E₀ * Z) := by ring
  have e₂ : const RU SM * (Z ^ E₀ * Z) = (2 * RU.C + 2 * SM.C + 1090527) * (Z ^ E₀ * Z) + 84 * (Z ^ E₀ * Z) := by
    unfold const; ring
  rw [e₂]
  omega

/-- **The closed form** in the shape of `RegularizeSpec`. -/
theorem time_le (RU : RoundUpRankSpec) (SM : SizedMinorSpec) (p m n d r h : ℕ) :
    time RU SM p m n d r h ≤ const RU SM * (p + 1) ^ expo RU SM * (m + n + 1) ^ expo RU SM *
      (d + 1) ^ expo RU SM * (r + 1) ^ expo RU SM * (h + 1) ^ expo RU SM := by
  have := time_le_pow RU SM p m n d r h
  rw [mul_pow, mul_pow, mul_pow, mul_pow] at this
  calc time RU SM p m n d r h ≤ _ := this
    _ = _ := by ring

/-! ### The implementation of `RegularizeSpec` -/

/-- **The window loop of [IQS18] Lemma 4.1 on the word RAM implements `RegularizeSpec`**, from an implementation `RU`
of `RoundUpRankSpec` and one `SM` of `SizedMinorSpec`. -/
def regularizeSpec (RU : RoundUpRankSpec) (SM : SizedMinorSpec) : RegularizeSpec where
  program := program RU.program SM.program
  time := time RU SM
  time_mono := time_mono RU SM
  C := const RU SM
  eP := expo RU SM
  eMN := expo RU SM
  eD := expo RU SM
  eR := expo RU SM
  eH := expo RU SM
  time_le := time_le RU SM
  exec := fun hw x => exec RU SM hw x

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
