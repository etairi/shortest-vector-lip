import ShortestVectorLIP.WordRAM.MV13.ScanW

/-!
# [MV13] on the word RAM: `CVPP2` of Algorithm 1

`CVPP2(t, cV)` of the Voronoi cell algorithm of Micciancio–Voulgaris (Algorithm 1,
`MV13.cvpp2Z`) on the word RAM: `Cvpp2W.program` (`130` registers; `ScanW` and `AxpyW` in the bank
`0, …, 109`) computes `cvpp2Z (W.map (S • ·)) f t` exactly, for a list `W` of records
(`VNListAt`), a scale `S > 0` (an integer) and the fuel `f` in a register. The scaled list
`W.map (S • ·)` is never formed: the scan (`ScanW`) runs on `W` with the scale `S`
(`scan_argmaxZ`), and the step is `t := t − S v` (`AxpyW`) for the vector `v` of the scan.

A counter runs from `0` to `f`; an iteration scans the current target and either stops (the
scan's test `2D ≤ Q`, i.e. `2D/Q ≤ 1`: the counter jumps to `f`) or takes the step. This mirrors the
fuel recursion of `cvpp2Z`, so no termination argument is needed (`Inv`: the current target `t'`
satisfies `cvpp2Z _ (f − cnt) t' = cvpp2Z _ f t`). The size hypothesis is that every target of
`cvpp2TraceZ` has squared norm below `2ᵇ` (MV13's Lemma 4.1: the norms decrease); with `‖v‖² < 2ᵇ`
on `W` and `S ≤ 2ᵇ`, each iteration costs one scan and one step on integers of `O(b)` digits. It
proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.MV13

namespace Cvpp2W

/-! ### Registers -/

/-- `ScanW`: the list (bank register `ScanW.pw`). -/
abbrev sPw : Fin 130 := 80
/-- `ScanW`: its length (bank register `ScanW.nw`). -/
abbrev sNw : Fin 130 := 81
/-- `ScanW`: the target (bank register `ScanW.pt`). -/
abbrev sPt : Fin 130 := 82
/-- `ScanW`: the scale (bank register `ScanW.ps`). -/
abbrev sPs : Fin 130 := 83
/-- `ScanW`: the integer `0` (bank register `ScanW.pz`). -/
abbrev sPz : Fin 130 := 84
/-- `ScanW`: the integer `1` (bank register `ScanW.p1`). -/
abbrev sP1 : Fin 130 := 85
/-- `ScanW`: the zero vector (bank register `ScanW.pzv`). -/
abbrev sPzv : Fin 130 := 86
/-- `ScanW`: the length of the vectors (bank register `ScanW.len`). -/
abbrev sLen : Fin 130 := 87
/-- `ScanW`: the radix (bank register `ScanW.beta`). -/
abbrev sBeta : Fin 130 := 88
/-- `ScanW`: the frontier (bank register `ScanW.frontier`). -/
abbrev sFrontier : Fin 130 := 89
/-- `ScanW`: the vector `v` of the scan (bank register `ScanW.bv`). -/
abbrev sBv : Fin 130 := 92
/-- `ScanW`: the order of `2D` and `Q` (bank register `ScanW.ord`). -/
abbrev sOrd : Fin 130 := 94
/-- `AxpyW`: the vector `u` (bank register `AxpyW.pu`). -/
abbrev aPu : Fin 130 := 80
/-- `AxpyW`: the vector `v` (bank register `AxpyW.pv`). -/
abbrev aPv : Fin 130 := 81
/-- `AxpyW`: the multiplier (bank register `AxpyW.pr`). -/
abbrev aPr : Fin 130 := 82
/-- `AxpyW`: the length (bank register `AxpyW.len`). -/
abbrev aLen : Fin 130 := 83
/-- `AxpyW`: the radix (bank register `AxpyW.beta`). -/
abbrev aBeta : Fin 130 := 84
/-- `AxpyW`: the frontier (bank register `AxpyW.frontier`). -/
abbrev aFrontier : Fin 130 := 85
/-- `AxpyW`: the result (bank register `AxpyW.res`). -/
abbrev aRes : Fin 130 := 86
/-- Input: the list `W` (`VNListAt`; preserved). -/
abbrev pw : Fin 130 := 110
/-- Input: the length of `W` (preserved). -/
abbrev nw : Fin 130 := 111
/-- Input: the target `t` (`PVecAt`; preserved). -/
abbrev pt : Fin 130 := 112
/-- Input: the scale `S` (`IntAt`; preserved). -/
abbrev ps : Fin 130 := 113
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 130 := 114
/-- Input: the integer `1` (preserved). -/
abbrev p1 : Fin 130 := 115
/-- Input: the zero vector of length `m` (preserved). -/
abbrev pzv : Fin 130 := 116
/-- Input: the length `m` of the vectors (preserved). -/
abbrev len : Fin 130 := 117
/-- Input: the fuel `f` (preserved). -/
abbrev pow2 : Fin 130 := 118
/-- The radix (preserved). -/
abbrev beta : Fin 130 := 119
/-- The frontier. -/
abbrev frontier : Fin 130 := 120
/-- Output: the vector `cvpp2Z (W.map (S • ·)) f t`. -/
abbrev res : Fin 130 := 121
/-- The counter. -/
abbrev cnt : Fin 130 := 122
/-- The current target. -/
abbrev cur : Fin 130 := 123
/-- Constant one. -/
abbrev one : Fin 130 := 124
/-- Constant two. -/
abbrev two : Fin 130 := 125

/-! ### Costs -/

/-- The instruction (and cell) bound of one scan in the bank. -/
def scanT (m N b : ℕ) : ℕ := ScanW.time m N b + 11

/-- The instruction (and cell) bound of one step in the bank. -/
def axpyT (m K : ℕ) : ℕ := AxpyW.time m K + 8

/-- The instruction (and cell) bound of one iteration. -/
def bodyTime (m N b : ℕ) : ℕ := scanT m N b + axpyT m (b + 1) + 10

/-- **The instruction (and cell) bound of `CVPP2`** on a list of `N` vectors of length `m` with
fuel `P`, for squared norms below `2 ^ b`. -/
def time (m N P b : ℕ) : ℕ := P * (bodyTime m N b + 2) + 10

/-- The cells of `AxpyW` are at most its instructions. -/
theorem axpyW_alloc_le (m K : ℕ) : AxpyW.alloc m K ≤ AxpyW.time m K := by
  have := ScanW.lllVec_alloc_le_time m K
  unfold AxpyW.alloc AxpyW.time
  omega

/-! ### A scan in the bank -/

/-- `ScanW` in the bank on the current target, with the scale at `ps`. -/
def scanCall : Code .standard 130 := ram[
  sPw ← pw; sNw ← nw; sPt ← cur; sPs ← ps; sPz ← pz; sP1 ← p1; sPzv ← pzv; sLen ← len;
  sBeta ← beta; sFrontier ← frontier;
  ⟪ScanW.program.rename (natBank (by norm_num))⟫;
  frontier ← sFrontier ]

/-- **A scan in the bank** (`ScanW.exec`): the vector of `scanF t S W` at `sBv` and the order of
`2D` and `Q` in `sOrd`. Registers from `110` on other than `frontier` are unchanged. -/
theorem scanCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {m F b Pw Pc Ps Pz P1 Pzv : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpw : x.regs pw = Pw)
    (hnw : x.regs nw = W.length) (hcur : x.regs cur = Pc) (hps : x.regs ps = Ps)
    (hpz : x.regs pz = Pz) (hp1 : x.regs p1 = P1) (hpzv : x.regs pzv = Pzv)
    (hlen : x.regs len = m)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pc t F) (hsat : IntAt w x.mem Ps S F)
    (hz : IntAt w x.mem Pz 0 F) (h1 : IntAt w x.mem P1 1 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (hS0 : 0 ≤ S) (hSb : S ≤ 2 ^ b) (htb : t ⬝ᵥ t < 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F + scanT m W.length b)) :
    ∃ y, ExecWithin w scanCall x y (scanT m W.length b) ∧
      PVecAt w y.mem (y.regs sBv) (scanF t S W).2.2 (y.regs frontier) ∧
      y.regs sOrd = (if (scanF t S W).1 + (scanF t S W).1 < (scanF t S W).2.1 then 0
        else if (scanF t S W).1 + (scanF t S W).1 = (scanF t S W).2.1 then 1 else 2) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + scanT m W.length b ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 130, 110 ≤ q.val → q ≠ frontier → y.regs q = x.regs q := by
  unfold scanCall
  wram_exec [hpw, hnw, hcur, hps, hpz, hp1, hpzv, hlen, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (ScanW.exec_rename (natBank (k := 110) (n := 130) (by norm_num)) (natBank_injective _)
    hw x₁ (W := W) (t := t) (S := S) (b := b) (F := F) (Pw := Pw) (Pt := Pc) (Ps := Ps) (Pz := Pz)
    (P1 := P1) (Pzv := Pzv)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpw]) (by subst hx₁; wram_simp [hnw])
    (by subst hx₁; wram_simp [hcur]) (by subst hx₁; wram_simp [hps])
    (by subst hx₁; wram_simp [hpz]) (by subst hx₁; wram_simp [hp1])
    (by subst hx₁; wram_simp [hpzv]) (by subst hx₁; wram_simp [hlen])
    (by rw [em₁]; exact hWat) (by rw [em₁]; exact htat) (by rw [em₁]; exact hsat)
    (by rw [em₁]; exact hz) (by rw [em₁]; exact h1) (by rw [em₁]; exact hzv) hS0 hSb htb hWb
    (hfit.of_le (by unfold scanT; omega)))
    with y₁ ⟨-, -, hbv₁, -, hord₁, hF₁a, hF₁b, hm₁, -, -, -, -, -, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs sFrontier = g := ⟨_, rfl⟩
  have hbv₁' : PVecAt w y₁.mem (y₁.regs sBv) (scanF t S W).2.2 F₁ := hF₁ ▸ hbv₁
  have hord₁' : y₁.regs sOrd = (if (scanF t S W).1 + (scanF t S W).1 < (scanF t S W).2.1 then 0
      else if (scanF t S W).1 + (scanF t S W).1 = (scanF t S W).2.1 then 1 else 2) := hord₁
  have hF₁a' : F ≤ F₁ := hF₁ ▸ hF₁a
  have hF₁b' : F₁ ≤ F + ScanW.time m W.length b := hF₁ ▸ hF₁b
  wram_exec [hF₁]
  refine ⟨by unfold scanT; omega, by wram_simp; exact hbv₁', by wram_simp; exact hord₁',
    by wram_simp; omega, by wram_simp; unfold scanT; omega,
    fun c hc => by wram_simp; rw [hm₁ c hc, em₁], fun q hq hqf => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have n₁ : q ≠ sPw := scan_fin_ne hq (by decide)
  have n₂ : q ≠ sNw := scan_fin_ne hq (by decide)
  have n₃ : q ≠ sPt := scan_fin_ne hq (by decide)
  have n₄ : q ≠ sPs := scan_fin_ne hq (by decide)
  have n₅ : q ≠ sPz := scan_fin_ne hq (by decide)
  have n₆ : q ≠ sP1 := scan_fin_ne hq (by decide)
  have n₇ : q ≠ sPzv := scan_fin_ne hq (by decide)
  have n₈ : q ≠ sLen := scan_fin_ne hq (by decide)
  have n₉ : q ≠ sBeta := scan_fin_ne hq (by decide)
  have n₁₀ : q ≠ sFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-! ### A step in the bank -/

/-- `AxpyW` in the bank: the current target becomes `cur − S v` for the vector `v` at `sBv` and
the scale at `ps`. -/
def axpyCall : Code .standard 130 := ram[
  aPu ← cur; aPv ← sBv; aPr ← ps; aLen ← len; aBeta ← beta; aFrontier ← frontier;
  ⟪AxpyW.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; cur ← aRes ]

/-- **A step in the bank** (`AxpyW.exec`): the fresh vector `u − S v` at the frontier `F`, whose
address goes to `cur`. Registers from `110` on other than `frontier` and `cur` are unchanged. -/
theorem axpyCall_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {m F K Pc Pv Ps : ℕ}
    {u v : Fin m → ℤ} {S : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hcur : x.regs cur = Pc)
    (hbv : x.regs sBv = Pv) (hps : x.regs ps = Ps) (hlen : x.regs len = m)
    (hu : PVecAt w x.mem Pc u F) (hv : PVecAt w x.mem Pv v F) (hs : IntAt w x.mem Ps S F)
    (huK : ∀ c, (u c).natAbs < 2 ^ K) (hvK : ∀ c, (v c).natAbs < 2 ^ K)
    (hSK : S.natAbs < 2 ^ K) (hfit : Fits w (F + axpyT m K)) :
    ∃ y, ExecWithin w axpyCall x y (axpyT m K) ∧ y.regs cur = F ∧
      PVecAt w y.mem F (u - S • v) (y.regs frontier) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + axpyT m K ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q : Fin 130, 110 ≤ q.val → q ≠ frontier → q ≠ cur → y.regs q = x.regs q := by
  have hal := axpyW_alloc_le m K
  unfold axpyCall
  wram_exec [hcur, hbv, hps, hlen, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (AxpyW.exec_rename (natBank (k := 96) (n := 130) (by norm_num)) (natBank_injective _)
    hw x₁ (m := m) (Pu := Pc) (Pv := Pv) (Pr := Ps) (F := F) (K := K) (u := u) (v := v) (r := S)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hcur]) (by subst hx₁; wram_simp [hbv])
    (by subst hx₁; wram_simp [hps]) (by subst hx₁; wram_simp [hlen])
    (by rw [em₁]; exact hu) (by rw [em₁]; exact hv) (by rw [em₁]; exact hs) huK hvK hSK
    (hfit.of_le (by unfold axpyT; omega)))
    with y₁ ⟨hres₁, hvec₁, hF₁a, hF₁b, hm₁, -, -, -, -, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs aFrontier = g := ⟨_, rfl⟩
  have hres₁' : y₁.regs aRes = F := hres₁
  have hvec₁' : PVecAt w y₁.mem F (fun c => u c - S * v c) F₁ := hF₁ ▸ hvec₁
  have hF₁a' : F + m ≤ F₁ := hF₁ ▸ hF₁a
  have hF₁b' : F₁ ≤ F + AxpyW.alloc m K := hF₁ ▸ hF₁b
  have heq : (fun c => u c - S * v c) = u - S • v := by
    funext c; simp
  rw [heq] at hvec₁'
  wram_exec [hF₁, hres₁']
  refine ⟨by unfold axpyT; omega, by wram_simp, by wram_simp; exact hvec₁', by wram_simp; omega,
    by wram_simp; unfold axpyT; omega, fun c hc => by wram_simp; rw [hm₁ c hc, em₁],
    fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega))]
  have n₁ : q ≠ aPu := scan_fin_ne hq (by decide)
  have n₂ : q ≠ aPv := scan_fin_ne hq (by decide)
  have n₃ : q ≠ aPr := scan_fin_ne hq (by decide)
  have n₄ : q ≠ aLen := scan_fin_ne hq (by decide)
  have n₅ : q ≠ aBeta := scan_fin_ne hq (by decide)
  have n₆ : q ≠ aFrontier := scan_fin_ne hq (by decide)
  subst hx₁; wram_simp

/-! ### One iteration -/

/-- **One iteration**: scan the current target; stop if `2D ≤ Q` (the counter jumps to the fuel),
else take the step `cur := cur − S v` and count it. -/
def body : Code .standard 130 := ram[
  ⟪scanCall⟫;
  if sOrd < two then [ cnt ← pow2 ] else [ ⟪axpyCall⟫; cnt ← cnt + one ] ]

/-- **The loop invariant**: the inputs are in place, the counter is at most the fuel `f`, the
frontier has moved by at most `E` cells per counted iteration, memory below `F₀` is `M₀`, and the
current target `t'` satisfies `cvpp2Z _ (f − cnt) t' = cvpp2Z _ f t` with all targets of
`cvpp2TraceZ _ (f − cnt) t'` of squared norm below `2ᵇ`. -/
def Inv (w : ℕ) {m : ℕ} (W : List (Fin m → ℤ)) (S : ℤ) (f : ℕ) (t : Fin m → ℤ)
    (Pw Pt Ps Pz P1 Pzv F₀ E b : ℕ) (M₀ : ℕ → ℕ) (y : Data 130) : Prop :=
  y.regs pw = Pw ∧ y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs ps = Ps ∧ y.regs pz = Pz ∧
    y.regs p1 = P1 ∧ y.regs pzv = Pzv ∧ y.regs len = m ∧ y.regs pow2 = f ∧
    y.regs beta = radix w ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs cnt ≤ f ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + y.regs cnt * E ∧
    (∀ c < F₀, y.mem c = M₀ c) ∧
    ∃ t' : Fin m → ℤ, PVecAt w y.mem (y.regs cur) t' (y.regs frontier) ∧
      cvpp2Z (W.map (S • ·)) (f - y.regs cnt) t' = cvpp2Z (W.map (S • ·)) f t ∧
      ∀ s ∈ cvpp2TraceZ (W.map (S • ·)) (f - y.regs cnt) t', s ⬝ᵥ s < 2 ^ b

/-- **One iteration keeps the invariant** and lowers `f − cnt`. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) {m F₀ b f Pw Pt Ps Pz P1 Pzv : ℕ} {M₀ : ℕ → ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hWat : VNListAt w M₀ Pw W F₀) (hsat : IntAt w M₀ Ps S F₀) (hz : IntAt w M₀ Pz 0 F₀)
    (h1 : IntAt w M₀ P1 1 F₀) (hzv : PVecAt w M₀ Pzv (0 : Fin m → ℤ) F₀)
    (hS : 0 < S) (hSb : S ≤ 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (hfit : Fits w (F₀ + f * bodyTime m W.length b))
    (y : Data 130) (hy : Inv w W S f t Pw Pt Ps Pz P1 Pzv F₀ (bodyTime m W.length b) b M₀ y)
    (hc : (Cond.lt cnt pow2).Holds y) :
    ∃ z, ExecWithin w body y z (bodyTime m W.length b) ∧
      Inv w W S f t Pw Pt Ps Pz P1 Pzv F₀ (bodyTime m W.length b) b M₀ z ∧
      f - z.regs cnt < f - y.regs cnt := by
  obtain ⟨ypw, ynw, ypt, yps, ypz, yp1, ypzv, ylen, ypow, ybeta, yone, ytwo, hcf, hF₀y, hyF, hyM,
    t', ht', hrel, htr⟩ := hy
  rw [Cond.holds_lt, ypow] at hc
  obtain ⟨c, hcv⟩ : ∃ c, y.regs cnt = c := ⟨_, rfl⟩
  rw [hcv] at hc hcf hyF hrel htr ⊢
  obtain ⟨k, hk⟩ : ∃ k, f - c = k + 1 := ⟨f - c - 1, by omega⟩
  rw [hk] at hrel htr
  obtain ⟨Fy, hFy⟩ : ∃ g, y.regs frontier = g := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ g, y.regs cur = g := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF ht'
  rw [hPc] at ht'
  have ht'b : t' ⬝ᵥ t' < 2 ^ b := htr t' (by rw [cvpp2TraceZ]; exact List.mem_cons_self)
  -- the data below `Fy`
  have hWy : VNListAt w y.mem Pw W Fy := (hWat.mono_mem hyM).mono hF₀y
  have hsy : IntAt w y.mem Ps S Fy := (hsat.mono_mem hyM).mono hF₀y
  have hzy : IntAt w y.mem Pz 0 Fy := (hz.mono_mem hyM).mono hF₀y
  have h1y : IntAt w y.mem P1 1 Fy := (h1.mono_mem hyM).mono hF₀y
  have hzvy : PVecAt w y.mem Pzv (0 : Fin m → ℤ) Fy := (hzv.mono_mem hyM).mono hF₀y
  -- the costs
  have hcE : (c + 1) * bodyTime m W.length b ≤ f * bodyTime m W.length b :=
    Nat.mul_le_mul_right _ hc
  have hsE : (c + 1) * bodyTime m W.length b = c * bodyTime m W.length b +
      bodyTime m W.length b := Nat.succ_mul _ _
  have hE : bodyTime m W.length b = scanT m W.length b + axpyT m (b + 1) + 10 := rfl
  have hE0 : c + 1 ≤ (c + 1) * bodyTime m W.length b :=
    Nat.le_mul_of_pos_right _ (by rw [hE]; omega)
  have hfc : Fits w (c + 1) := hfit.of_le (by omega)
  -- the scan of the current target
  obtain ⟨hargs, hD0, hQ0⟩ := scan_argmaxZ t' hS W
  unfold body
  wram_exec
  wram_call (scanCall_exec hw y (W := W) (t := t') (S := S) (b := b) ybeta hFy ypw ynw hPc yps
    ypz yp1 ypzv ylen hWy ht' hsy hzy h1y hzvy hS.le hSb ht'b hWb (hfit.of_le (by omega)))
    with y₁ ⟨hbv₁, hord₁, hF₁a, hF₁b, hm₁, hk₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ g, y₁.regs frontier = g := ⟨_, rfl⟩
  rw [hF₁] at hbv₁ hF₁a hF₁b
  have y₁two : y₁.regs two = 2 := by rw [hk₁ two (by decide) (by decide), ytwo]
  have y₁pow : y₁.regs pow2 = f := by rw [hk₁ pow2 (by decide) (by decide), ypow]
  have hm₁₀ : ∀ c' < F₀, y₁.mem c' = M₀ c' := fun c' hc' => by
    rw [hm₁ c' (by omega), hyM c' hc']
  by_cases htest : (scanF t' S W).1 + (scanF t' S W).1 ≤ (scanF t' S W).2.1
  · -- the test holds: stop
    obtain ⟨o, ho⟩ : ∃ o, y₁.regs sOrd = o := ⟨_, rfl⟩
    have ho2 : o < 2 := by
      rw [← ho, hord₁]
      split_ifs <;> omega
    have hle1 : (argmaxZ t' (W.map (S • ·))).1 ≤ 1 := by
      rw [hargs, scan_test_iff hQ0]; omega
    have hstop : cvpp2Z (W.map (S • ·)) (k + 1) t' = t' := by
      rw [cvpp2Z, ite_eq_left hle1]
    wram_exec [ho, y₁two, y₁pow]
    refine ⟨?_, by wram_simp; omega⟩
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [hk₁ pw (by decide) (by decide), ypw]
    · wram_simp; rw [hk₁ nw (by decide) (by decide), ynw]
    · wram_simp; rw [hk₁ pt (by decide) (by decide), ypt]
    · wram_simp; rw [hk₁ ps (by decide) (by decide), yps]
    · wram_simp; rw [hk₁ pz (by decide) (by decide), ypz]
    · wram_simp; rw [hk₁ p1 (by decide) (by decide), yp1]
    · wram_simp; rw [hk₁ pzv (by decide) (by decide), ypzv]
    · wram_simp; rw [hk₁ len (by decide) (by decide), ylen]
    · wram_simp; exact y₁pow
    · wram_simp; rw [hk₁ beta (by decide) (by decide), ybeta]
    · wram_simp; rw [hk₁ one (by decide) (by decide), yone]
    · wram_simp; exact y₁two
    · wram_simp; omega
    · wram_simp [hF₁]; omega
    · wram_simp [hF₁]
      have : F₀ + (c + 1) * bodyTime m W.length b ≤ F₀ + f * bodyTime m W.length b := by omega
      omega
    · intro c' hc'; wram_simp; exact hm₁₀ c' hc'
    · refine ⟨t', ?_, ?_, ?_⟩
      · wram_simp [hF₁]
        rw [hk₁ cur (by decide) (by decide), hPc]
        exact (ht'.mono_mem fun c' hc' => hm₁ c' hc').mono hF₁a
      · wram_simp
        rw [cvpp2Z, ← hrel, hstop]
      · wram_simp
        intro s hs
        rw [cvpp2TraceZ] at hs
        exact absurd hs List.not_mem_nil
  · -- the test fails: the step `t' − S v`
    have hord₁' : y₁.regs sOrd = 2 := by
      rw [hord₁, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hnle1 : ¬ (argmaxZ t' (W.map (S • ·))).1 ≤ 1 := by
      rw [hargs, scan_test_iff hQ0]; omega
    have hgo : cvpp2Z (W.map (S • ·)) (k + 1) t' =
        cvpp2Z (W.map (S • ·)) k (t' - S • (scanF t' S W).2.2) := by
      rw [cvpp2Z, ite_eq_right hnle1, hargs]
    have htrgo : cvpp2TraceZ (W.map (S • ·)) (k + 1) t' =
        t' :: cvpp2TraceZ (W.map (S • ·)) k (t' - S • (scanF t' S W).2.2) := by
      rw [cvpp2TraceZ, ite_eq_right hnle1, hargs]
    -- the bounds of the step
    have hstS : ScanState t' S W (scanF t' S W) := by
      have := scanState_take t' S W W.length
      rwa [List.take_length] at this
    obtain ⟨-, -, -, hvb⟩ := hstS.bounds hS.le hSb ht'b hWb
    have hent : ∀ (u : Fin m → ℤ), u ⬝ᵥ u < 2 ^ b → ∀ c', (u c').natAbs < 2 ^ (b + 1) := by
      intro u hu c'
      have h2 : (2 : ℤ) ^ b < 2 ^ (b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have : (((u c').natAbs : ℕ) : ℤ) < 2 ^ (b + 1) := by
        have := cvpp_natAbs_entry_le u c'
        linarith
      exact_mod_cast this
    have hSK : S.natAbs < 2 ^ (b + 1) := by
      have h2 : (2 : ℤ) ^ b < 2 ^ (b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have : ((S.natAbs : ℕ) : ℤ) < 2 ^ (b + 1) := by
        rw [Int.natCast_natAbs, abs_of_pos hS]; linarith
      exact_mod_cast this
    obtain ⟨Pv, hPv⟩ : ∃ g, y₁.regs sBv = g := ⟨_, rfl⟩
    rw [hPv] at hbv₁
    have y₁cur : y₁.regs cur = Pc := by rw [hk₁ cur (by decide) (by decide), hPc]
    have y₁ps : y₁.regs ps = Ps := by rw [hk₁ ps (by decide) (by decide), yps]
    have y₁len : y₁.regs len = m := by rw [hk₁ len (by decide) (by decide), ylen]
    have y₁beta : y₁.regs beta = radix w := by rw [hk₁ beta (by decide) (by decide), ybeta]
    wram_exec [hord₁', y₁two]
    wram_call (axpyCall_exec hw y₁ (K := b + 1) (u := t') (v := (scanF t' S W).2.2) (S := S)
      y₁beta hF₁ y₁cur hPv y₁ps y₁len ((ht'.mono_mem fun c' hc' => hm₁ c' hc').mono hF₁a)
      hbv₁ ((hsy.mono_mem fun c' hc' => hm₁ c' (by omega)).mono (by omega))
      (hent t' ht'b) (hent _ hvb) hSK (hfit.of_le (by omega)))
      with y₂ ⟨hcur₂, hvec₂, hF₂a, hF₂b, hm₂, hk₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ g, y₂.regs frontier = g := ⟨_, rfl⟩
    rw [hF₂] at hvec₂ hF₂a hF₂b
    have kk : ∀ q : Fin 130, 110 ≤ q.val → q ≠ frontier → q ≠ cur → y₂.regs q = y.regs q :=
      fun q hq h₁ h₂ => by rw [hk₂ q hq h₁ h₂, hk₁ q hq h₁]
    have y₂cnt : y₂.regs cnt = c := by rw [kk cnt (by decide) (by decide) (by decide), hcv]
    have y₂one : y₂.regs one = 1 := by rw [kk one (by decide) (by decide) (by decide), yone]
    wram_exec [y₂cnt, y₂one]
    refine ⟨?_, by wram_simp; omega⟩
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [kk pw (by decide) (by decide) (by decide), ypw]
    · wram_simp; rw [kk nw (by decide) (by decide) (by decide), ynw]
    · wram_simp; rw [kk pt (by decide) (by decide) (by decide), ypt]
    · wram_simp; rw [kk ps (by decide) (by decide) (by decide), yps]
    · wram_simp; rw [kk pz (by decide) (by decide) (by decide), ypz]
    · wram_simp; rw [kk p1 (by decide) (by decide) (by decide), yp1]
    · wram_simp; rw [kk pzv (by decide) (by decide) (by decide), ypzv]
    · wram_simp; rw [kk len (by decide) (by decide) (by decide), ylen]
    · wram_simp; rw [kk pow2 (by decide) (by decide) (by decide), ypow]
    · wram_simp; rw [kk beta (by decide) (by decide) (by decide), ybeta]
    · wram_simp; exact y₂one
    · wram_simp; rw [kk two (by decide) (by decide) (by decide), ytwo]
    · wram_simp; omega
    · wram_simp [hF₂]; omega
    · wram_simp [hF₂]; omega
    · intro c' hc'; wram_simp; rw [hm₂ c' (by omega), hm₁₀ c' hc']
    · refine ⟨t' - S • (scanF t' S W).2.2, ?_, ?_, ?_⟩
      · wram_simp [hcur₂, hF₂]
        exact hvec₂
      · wram_simp
        rw [show f - (c + 1) = k by omega, ← hgo]
        exact hrel
      · wram_simp
        rw [show f - (c + 1) = k by omega]
        intro s hs
        exact htr s (by rw [htrgo]; exact List.mem_cons_of_mem _ hs)

/-! ### `CVPP2` -/

/-- The loop of `CVPP2`. -/
def loop : Code .standard 130 := .loop (.lt cnt pow2) body

/-- **`CVPP2`**: the current target starts at `t`, the counter at `0`; at the end the current
target is the result. -/
def program : Code .standard 130 := ram[
  one ← #1; two ← #2; cnt ← #0; cur ← pt; ⟪loop⟫; res ← cur ]

/-- **`CVPP2` on the word RAM.** For the list `W` of records at `pw` (`VNListAt`, length in `nw`),
the target `t` at `pt`, the scale `S` at `ps` (`0 < S ≤ 2ᵇ`), the integers `0`, `1` and the zero
vector at `pz`, `p1`, `pzv`, all below the frontier `F`, and the fuel `f` in `pow2`, with squared
norms below `2ᵇ` on `W` and on every target of `cvpp2TraceZ (W.map (S • ·)) f t`, the program leaves
a pointer to `cvpp2Z (W.map (S • ·)) f t` in `res`, within `time m N f b` instructions and cells.
Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {m F b f Pw Pt Ps Pz P1 Pzv : ℕ}
    {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpw : x.regs pw = Pw)
    (hnw : x.regs nw = W.length) (hpt : x.regs pt = Pt) (hps : x.regs ps = Ps)
    (hpz : x.regs pz = Pz) (hp1 : x.regs p1 = P1) (hpzv : x.regs pzv = Pzv)
    (hlen : x.regs len = m) (hpow : x.regs pow2 = f)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hsat : IntAt w x.mem Ps S F)
    (hz : IntAt w x.mem Pz 0 F) (h1 : IntAt w x.mem P1 1 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (hS : 0 < S) (hSb : S ≤ 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (htr : ∀ s ∈ cvpp2TraceZ (W.map (S • ·)) f t, s ⬝ᵥ s < 2 ^ b)
    (hfit : Fits w (F + time m W.length f b)) :
    ∃ y, ExecWithin w program x y (time m W.length f b) ∧
      PVecAt w y.mem (y.regs res) (cvpp2Z (W.map (S • ·)) f t) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + time m W.length f b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs pw = Pw ∧
      y.regs nw = W.length ∧ y.regs pt = Pt ∧ y.regs ps = Ps ∧ y.regs pz = Pz ∧
      y.regs p1 = P1 ∧ y.regs pzv = Pzv ∧ y.regs len = m ∧ y.regs pow2 = f := by
  have h1f : Fits w 1 := fits_one (by omega)
  have h2f : Fits w 2 := (fits_self w).of_le hw
  have hT : time m W.length f b = f * (bodyTime m W.length b + 2) + 10 := rfl
  have hfE : f * (bodyTime m W.length b + 2) = f * bodyTime m W.length b + 2 * f := by ring
  unfold program
  wram_exec [hpt]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀c : x₀.regs cnt = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv w W S f t Pw Pt Ps Pz P1 Pzv F (bodyTime m W.length b) b x.mem x₀ := by
    unfold Inv
    subst hx₀
    refine ⟨by wram_simp [hpw], by wram_simp [hnw], by wram_simp [hpt], by wram_simp [hps],
      by wram_simp [hpz], by wram_simp [hp1], by wram_simp [hpzv], by wram_simp [hlen],
      by wram_simp [hpow], by wram_simp [hbeta], by wram_simp, by wram_simp, by wram_simp; omega,
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun c _ => by wram_simp, t, ?_, ?_, ?_⟩
    · wram_simp [hpt, hf]; exact htat
    · wram_simp
    · wram_simp; exact htr
  obtain ⟨y, hrun, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt cnt pow2) (body := body)
    (Inv w W S f t Pw Pt Ps Pz P1 Pzv F (bodyTime m W.length b) b x.mem)
    (fun d => f - d.regs cnt)
    (fun d hd hc => body_exec hw hWat hsat hz h1 hzv hS hSb hWb (hfit.of_le (by omega)) d hd hc)
    hx₀I
  rw [hx₀c, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pw, g_nw, g_pt, g_ps, g_pz, g_p1, g_pzv, g_len, g_pow, g_beta, -, -, hcf, hFa, hFb,
    hmy, t', ht', hrel, -⟩ := hIy
  rw [Cond.holds_lt, g_pow] at hstop
  have hcnt : y.regs cnt = f := by omega
  rw [hcnt, Nat.sub_self, cvpp2Z] at hrel
  rw [hcnt] at hFb
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [← hrel]; exact ht'
  · wram_simp; exact hFa
  · wram_simp; omega
  · intro c hc; wram_simp; exact hmy c hc
  · wram_simp; exact g_beta
  · wram_simp; exact g_pw
  · wram_simp; exact g_nw
  · wram_simp; exact g_pt
  · wram_simp; exact g_ps
  · wram_simp; exact g_pz
  · wram_simp; exact g_p1
  · wram_simp; exact g_pzv
  · wram_simp; exact g_len
  · wram_simp; exact g_pow

/-- `Cvpp2W.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 130 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {m F b f Pw Pt Ps Pz P1 Pzv : ℕ} {W : List (Fin m → ℤ)} {t : Fin m → ℤ} {S : ℤ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = F)
    (hpw : x.regs (g pw) = Pw) (hnw : x.regs (g nw) = W.length) (hpt : x.regs (g pt) = Pt)
    (hps : x.regs (g ps) = Ps) (hpz : x.regs (g pz) = Pz) (hp1 : x.regs (g p1) = P1)
    (hpzv : x.regs (g pzv) = Pzv) (hlen : x.regs (g len) = m) (hpow : x.regs (g pow2) = f)
    (hWat : VNListAt w x.mem Pw W F) (htat : PVecAt w x.mem Pt t F) (hsat : IntAt w x.mem Ps S F)
    (hz : IntAt w x.mem Pz 0 F) (h1 : IntAt w x.mem P1 1 F)
    (hzv : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (hS : 0 < S) (hSb : S ≤ 2 ^ b) (hWb : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ b)
    (htr : ∀ s ∈ cvpp2TraceZ (W.map (S • ·)) f t, s ⬝ᵥ s < 2 ^ b)
    (hfit : Fits w (F + time m W.length f b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m W.length f b) ∧
      PVecAt w y.mem (y.regs (g res)) (cvpp2Z (W.map (S • ·)) f t) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + time m W.length f b ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g pw) = Pw ∧
      y.regs (g nw) = W.length ∧ y.regs (g pt) = Pt ∧ y.regs (g ps) = Ps ∧
      y.regs (g pz) = Pz ∧ y.regs (g p1) = P1 ∧ y.regs (g pzv) = Pzv ∧ y.regs (g len) = m ∧
      y.regs (g pow2) = f ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpw hnw hpt hps hpz hp1 hpzv hlen
      hpow hWat htat hsat hz h1 hzv hS hSb hWb htr hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, hframe⟩

end Cvpp2W

end ShortestVectorLIP.WordRAM.MV13W
