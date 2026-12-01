import ShortestVectorLIP.WordRAM.Factoring.BerlekampW11

/-!
# Berlekamp's algorithm on the word RAM, XII: the algorithm

This file assembles Berlekamp's algorithm `berlekamp p f` of `Factoring/Berlekamp.lean` (the
second step of the factoring algorithm (3.5) of [LLL82, §3]) on the word RAM, from the programs of
`BerlekampW1.lean`–`BerlekampW11.lean`:

1. the monic associate `F = berlekampMonic f` (`BerlekampMonicW.call`), of length
   `|F| = |trim f|` and degree `n = |F| − 1` (`deg_berlekampMonic`);
2. if `|F| < 2`, i.e. `n = 0`, the answer is `[F]` (`berlekamp_of_deg_zero`): a table with one
   entry;
3. otherwise `F` is monic (`monic_of_one_le_deg`), and the program computes `R = X^p mod F`
   (`BerlekampXPowW`), the rows `Q = berlekampRows p F` (`BerlekampRowsW`), the kernel vectors
   `V = berlekampKernel p F` (`BerlekampKernelW`), the table `[F]` and the splitting loop
   `berlekampSplitAll (berlekampElts p) V [F]` (`BerlekampSplitAllW`), which is
   `berlekamp p f` (`berlekamp_eq_kernelOfRows`).

The program is exact on **every** input `f` (no squarefreeness or degree hypothesis): the sizes
are bounded through `deg F ≤ |f| − 1` and the unconditional degree invariant `SplitDeg` of
`BerlekampW5.lean`, and the costs are monotone in the sizes (`*_mono`). The costs are expressed in
`|f|` and `p`: `time |f| p` instructions and `alloc |f| p` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

/-! ### Calling the monic associate -/

namespace BerlekampMonicW

/-- Call `BerlekampMonicW.program` in the bank `0, …, 25` of a file of `m ≥ 26` registers: copy
the arguments from `rf, rlf, rp, rfr`, run, copy the address of the result to `rres` and the new
frontier to `rfr`. -/
def call {m : ℕ} (h : 26 ≤ m) (rf rlf rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bf := g pf; let blf := g lf; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bf ← rf; blf ← rlf; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the monic associate.** `BerlekampMonicW.exec` through `call`, for caller registers
outside the bank: `berlekampMonic l` at the frontier `f`, its address in `rres`, the new frontier
`f + |berlekampMonic l| + 1` in `rfr`; every register outside the bank other than `rres` and `rfr`
is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 26 ≤ m) {rf rlf rp rfr rres : Fin m}
    (hrlf : ∀ i, natBank h i ≠ rlf) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {l : List (ZMod p)} {f : ℕ} (hf : x.regs rfr = f)
    (hpp : x.regs rp = p) (hl : ResView x.mem (x.regs rf) l f) (hlf : x.regs rlf = l.length)
    (hfit : Fits w (f + l.length + 1)) :
    ∃ y, ExecWithin w (call h rf rlf rp rfr rres) x y (time l.length p + 6) ∧
      y.regs rres = f ∧ ResListAt y.mem f (berlekampMonic l) (y.regs rfr) ∧
      y.regs rfr = f + (berlekampMonic l).length + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pf) = x.regs rf := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h lf) = l.length := by subst hx₁; wram_simp [hlf]
  have e₃ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₄ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (l := l) (f := f) e₄ e₃
    (by show ResView x₁.mem (x₁.regs (natBank h pf)) l f; rw [em₁, e₁]; exact hl) e₂ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hfr, hmem, -, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, by wram_simp; exact hlist, by wram_simp; exact hfr,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampMonicW

/-! ### Monotonicity of the costs -/

namespace BerlekampW

/-- The cost of `X^p mod F` is monotone in `|F|`. -/
theorem xPow_time_mono {a b p : ℕ} (h : a ≤ b) :
    BerlekampXPowW.time a p ≤ BerlekampXPowW.time b p := by
  unfold BerlekampXPowW.time BerlekampXPowW.bodyTime ModMonicRes.time DivModMonicRes.time
    DivModMonicRes.stepTime TrimRes.time AxpyRes.time
  gcongr

/-- The allocation of `X^p mod F` is monotone in `|F|`. -/
theorem xPow_alloc_mono {a b p : ℕ} (h : a ≤ b) :
    BerlekampXPowW.alloc a p ≤ BerlekampXPowW.alloc b p := by
  unfold BerlekampXPowW.alloc BerlekampXPowW.stepAlloc ModMonicRes.alloc DivModMonicRes.alloc
    DivModMonicRes.stepAlloc
  gcongr

/-- The cost of the rows is monotone. -/
theorem rows_time_mono {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    BerlekampRowsW.time a b c ≤ BerlekampRowsW.time a' b' c' := by
  unfold BerlekampRowsW.time BerlekampRowsW.bodyTime ModMonicRes.time DivModMonicRes.time
    DivModMonicRes.stepTime TrimRes.time MulRes.time MulRes.stepTime
  gcongr

/-- The allocation of the rows is monotone. -/
theorem rows_alloc_mono {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    BerlekampRowsW.alloc a b c ≤ BerlekampRowsW.alloc a' b' c' := by
  unfold BerlekampRowsW.alloc BerlekampRowsW.stepAlloc ModMonicRes.alloc DivModMonicRes.alloc
    DivModMonicRes.stepAlloc MulRes.alloc MulRes.stepAlloc
  gcongr

/-- The cost of the kernel is monotone. -/
theorem kernel_time_mono {a b p : ℕ} (h : a ≤ b) :
    BerlekampKernelW.time a p ≤ BerlekampKernelW.time b p := by
  unfold BerlekampKernelW.time BerlekampKernelW.stepTime BerlekampKerStepW.time
    BerlekampKerStepW.bodyTime BerlekampUnitVecsW.time BerlekampPhiW.time AxpyRes.time
  gcongr

/-- The allocation of the kernel is monotone. -/
theorem kernel_alloc_mono {a b : ℕ} (h : a ≤ b) :
    BerlekampKernelW.alloc a ≤ BerlekampKernelW.alloc b := by
  unfold BerlekampKernelW.alloc BerlekampUnitVecsW.alloc BerlekampKerStepW.alloc
  gcongr

/-- The cost of the splitting loop is monotone. -/
theorem splitAll_time_mono {a b c a' b' c' p : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    BerlekampSplitAllW.time a b c p ≤ BerlekampSplitAllW.time a' b' c' p := by
  unfold BerlekampSplitAllW.time BerlekampSplitVecW.time BerlekampSplitVecW.bodyTime
    BerlekampSplitByW.time BerlekampSplitOneW.time GcdFRes.time GcdFRes.stepTime
    DivModFRes.time DivModMonicRes.time DivModMonicRes.stepTime TrimRes.time AxpyRes.time
  gcongr

/-- The allocation of the splitting loop is monotone. -/
theorem splitAll_alloc_mono {a b c a' b' c' p : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    BerlekampSplitAllW.alloc a b c p ≤ BerlekampSplitAllW.alloc a' b' c' p := by
  unfold BerlekampSplitAllW.alloc BerlekampSplitVecW.alloc BerlekampSplitVecW.stepAlloc
    BerlekampSplitByW.alloc BerlekampSplitOneW.alloc GcdFRes.alloc DivModFRes.alloc
    DivModMonicRes.alloc DivModMonicRes.stepAlloc
  gcongr

/-- A table with one entry. -/
theorem resListListAt_singleton {p : ℕ} {m : ℕ → ℕ} {R P F : ℕ} {l : List (ZMod p)}
    (h1 : m R = 1) (h2 : m (R + 1) = P) (hl : ResListAt m P l F) (hR : R + 1 < F) :
    ResListListAt m R [l] F := by
  refine ⟨by simpa using hR, by simpa using h1, fun i hi => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  rw [Nat.add_zero, h2]
  exact hl

end BerlekampW

/-! ### The algorithm -/

namespace BerlekampTopW

/-- Input: the list `f` (a view; preserved). -/
abbrev pf : Fin 164 := 148
/-- Input: the length of `f` (preserved). -/
abbrev lf : Fin 164 := 149
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 164 := 150
/-- The frontier. -/
abbrev frontier : Fin 164 := 151
/-- Output: the address of the list of factors. -/
abbrev res : Fin 164 := 152
/-- Constant one. -/
abbrev one : Fin 164 := 153
/-- Constant two. -/
abbrev two : Fin 164 := 154
/-- The monic associate `F`. -/
abbrev pF : Fin 164 := 155
/-- Its length. -/
abbrev lF : Fin 164 := 156
/-- Its degree `n = |F| − 1`. -/
abbrev nn : Fin 164 := 157
/-- `R = X^p mod F`. -/
abbrev pR : Fin 164 := 158
/-- Its length. -/
abbrev lR : Fin 164 := 159
/-- The rows `Q`. -/
abbrev pQ : Fin 164 := 160
/-- The kernel vectors `V`. -/
abbrev pV : Fin 164 := 161
/-- The table `[F]`. -/
abbrev pG : Fin 164 := 162
/-- Address scratch. -/
abbrev addr : Fin 164 := 163

/-- The bank of `BerlekampSplitAllW`. -/
theorem h148 : 148 ≤ 164 := by norm_num
/-- The bank of `BerlekampRowsW`. -/
theorem h78 : 78 ≤ 164 := by norm_num
/-- The bank of `BerlekampXPowW`. -/
theorem h76 : 76 ≤ 164 := by norm_num
/-- The bank of `BerlekampKernelW`. -/
theorem h47 : 47 ≤ 164 := by norm_num
/-- The bank of `BerlekampMonicW`. -/
theorem h26 : 26 ≤ 164 := by norm_num

/-- A register outside the bank of `BerlekampSplitAllW`. -/
theorem nb148 (j : Fin 164) (hj : 148 ≤ j.val := by decide) : ∀ i, natBank h148 i ≠ j :=
  fun i => natBank_ne h148 hj i
/-- A register outside the bank of `BerlekampRowsW`. -/
theorem nb78 (j : Fin 164) (hj : 148 ≤ j.val := by decide) : ∀ i, natBank h78 i ≠ j :=
  fun i => natBank_ne h78 (by omega) i
/-- A register outside the bank of `BerlekampXPowW`. -/
theorem nb76 (j : Fin 164) (hj : 148 ≤ j.val := by decide) : ∀ i, natBank h76 i ≠ j :=
  fun i => natBank_ne h76 (by omega) i
/-- A register outside the bank of `BerlekampKernelW`. -/
theorem nb47 (j : Fin 164) (hj : 148 ≤ j.val := by decide) : ∀ i, natBank h47 i ≠ j :=
  fun i => natBank_ne h47 (by omega) i
/-- A register outside the bank of `BerlekampMonicW`. -/
theorem nb26 (j : Fin 164) (hj : 148 ≤ j.val := by decide) : ∀ i, natBank h26 i ≠ j :=
  fun i => natBank_ne h26 (by omega) i

/-- The table `[F]` at the frontier. -/
def initG : Code .standard 164 := ram[
  pG ← frontier; *pG ← one; addr ← pG + one; *addr ← pF; frontier ← addr + one ]

/-- Degree `0`: the answer `[F]`. -/
def single : Code .standard 164 := ram[ ⟪initG⟫; res ← pG ]

/-- Degree at least `1`: `X^p mod F`, the rows, the kernel and the splitting loop from `[F]`. -/
def main : Code .standard 164 := ram[
  nn ← lF - one;
  ⟪BerlekampXPowW.call h76 pF lF pp frontier pR⟫;
  lR ← *pR;
  ⟪BerlekampRowsW.call h78 pF lF pR lR nn pp frontier pQ⟫;
  ⟪BerlekampKernelW.call h47 pQ pp frontier pV⟫;
  ⟪initG⟫;
  ⟪BerlekampSplitAllW.call h148 pV pG pp frontier res⟫ ]

/-- **Berlekamp's algorithm** `berlekamp p f`: the monic associate `F`, then `[F]` if
`|F| < 2`, and the main computation otherwise. -/
def program : Code .standard 164 := ram[
  one ← #1; two ← #2;
  ⟪BerlekampMonicW.call h26 pf lf pp frontier pF⟫;
  lF ← *pF;
  if lF < two then [ ⟪single⟫ ] else [ ⟪main⟫ ] ]

/-- The instruction bound of the main computation, for `|F| ≤ N`. -/
def mainTime (N p : ℕ) : ℕ :=
  BerlekampXPowW.time N p + BerlekampRowsW.time N N N + BerlekampKernelW.time N p +
    BerlekampSplitAllW.time N N N p + 34

/-- The cells allocated by the main computation, for `|F| ≤ N`. -/
def mainAlloc (N p : ℕ) : ℕ :=
  BerlekampXPowW.alloc N p + BerlekampRowsW.alloc N N N + BerlekampKernelW.alloc N + 2 +
    BerlekampSplitAllW.alloc N N N p

/-- **The instruction bound** of Berlekamp's algorithm for `|f| = Lf` and the prime `p`. -/
def time (Lf p : ℕ) : ℕ := BerlekampMonicW.time Lf p + mainTime Lf p + 20

/-- **The cells allocated** by Berlekamp's algorithm for `|f| = Lf` and the prime `p`. -/
def alloc (Lf p : ℕ) : ℕ := Lf + 1 + mainAlloc Lf p

/-- **The table `[F]`.** -/
theorem initG_exec {w p : ℕ} (y : Data 164) {F₀ P : ℕ} {l : List (ZMod p)}
    (hF : y.regs frontier = F₀) (hone : y.regs one = 1) (hpF : y.regs pF = P)
    (hl : ResListAt y.mem P l F₀) (hfit : Fits w (F₀ + 2)) :
    ∃ z, ExecWithin w initG y z 5 ∧ z.regs pG = F₀ ∧ z.regs frontier = F₀ + 2 ∧
      ResListListAt z.mem F₀ [l] (F₀ + 2) ∧ (∀ a < F₀, z.mem a = y.mem a) ∧
      ∀ r : Fin 164, r ≠ pG → r ≠ addr → r ≠ frontier → z.regs r = y.regs r := by
  have hPF := hl.1
  have hf1 : Fits w (F₀ + 1) := hfit.of_le (by omega)
  have hw : Fits w 1 := hfit.of_le (by omega)
  unfold initG
  wram_exec [hF, hone, hpF]
  refine ⟨by wram_simp, by wram_simp, ?_, fun a ha => ?_, fun r b₁ b₂ b₃ => by wram_simp⟩
  · wram_simp
    refine BerlekampW.resListListAt_singleton (P := P) ?_ ?_ ?_ (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self]
    · exact (BerlekampW.resListAt_update (BerlekampW.resListAt_update hl (by omega))
        (by omega)).mono (by omega)
  · wram_simp

/-- **Degree `0`: the answer `[F]`.** -/
theorem single_exec {w p : ℕ} (y : Data 164) {F₀ P : ℕ} {l : List (ZMod p)}
    (hF : y.regs frontier = F₀) (hone : y.regs one = 1) (hpF : y.regs pF = P)
    (hl : ResListAt y.mem P l F₀) (hfit : Fits w (F₀ + 2)) :
    ∃ z, ExecWithin w single y z 6 ∧ z.regs res = F₀ ∧ z.regs frontier = F₀ + 2 ∧
      ResListListAt z.mem F₀ [l] (F₀ + 2) ∧ (∀ a < F₀, z.mem a = y.mem a) ∧
      ∀ r : Fin 164, r ≠ pG → r ≠ addr → r ≠ frontier → r ≠ res → z.regs r = y.regs r := by
  unfold single
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (initG_exec y hF hone hpF hl hfit) with z₁ ⟨h₁G, h₁F, h₁list, h₁m, h₁r⟩
  wram_exec [h₁G]
  refine ⟨by wram_simp, by wram_simp [h₁F], by wram_simp; exact h₁list,
    fun a ha => by wram_simp; exact h₁m a ha, fun r b₁ b₂ b₃ b₄ => ?_⟩
  wram_simp
  exact h₁r r b₁ b₂ b₃

set_option maxHeartbeats 4000000 in
/-- **Degree at least `1`: the main computation.** For a monic `F` with `|F| ≥ 2` (degree
`|F| − 1 ≥ 1`) at the address in `pF` below the frontier `F₀`, the program writes
`berlekampSplitAll (berlekampElts p) (kernelOfRows (berlekampRows p F)) [F]` (a `ResListListAt`)
at the address left in `res`, within `mainTime N p` instructions and `mainAlloc N p` cells for any
`N ≥ |F|`. -/
theorem main_exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (y : Data 164)
    {F : List (ZMod p)} {F₀ P N : ℕ} (hFm : (toPoly F).Monic) (hdeg : deg F = F.length - 1)
    (hlen : 2 ≤ F.length) (hN : F.length ≤ N) (hF₀ : y.regs frontier = F₀)
    (hpp : y.regs pp = p) (hone : y.regs one = 1) (hpF : y.regs pF = P)
    (hlF : y.regs lF = F.length) (hFl : ResListAt y.mem P F F₀)
    (hfit : Fits w (F₀ + mainAlloc N p)) :
    ∃ z, ExecWithin w main y z (mainTime N p) ∧
      ResListListAt z.mem (z.regs res)
        (berlekampSplitAll (berlekampElts p) (BerlekampW.kernelOfRows (berlekampRows p F)) [F])
        (z.regs frontier) ∧
      F₀ ≤ z.regs frontier ∧ z.regs frontier ≤ F₀ + mainAlloc N p ∧
      (∀ a < F₀, z.mem a = y.mem a) ∧
      ∀ r : Fin 164, 148 ≤ r.val → r.val < 151 → z.regs r = y.regs r := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hn1 : 1 ≤ deg F := by omega
  have hRlen : (berlekampXPowMod p F).length ≤ deg F := (berlekampXPowMod_spec hFm p).2
  have hQlen : (berlekampRows p F).length = deg F := length_berlekampRows p F
  have hVlen := length_berlekampKernel_le p F
  rw [← BerlekampW.kernelOfRows_rows] at hVlen
  obtain ⟨hV1, hV2⟩ := hVlen
  have hT1 := BerlekampW.xPow_time_mono (p := p) hN
  have hA1 := BerlekampW.xPow_alloc_mono (p := p) hN
  have hT2 := BerlekampW.rows_time_mono hN (show (berlekampXPowMod p F).length ≤ N by omega)
    (show deg F ≤ N by omega)
  have hA2 := BerlekampW.rows_alloc_mono hN (show (berlekampXPowMod p F).length ≤ N by omega)
    (show deg F ≤ N by omega)
  have hT3 := BerlekampW.kernel_time_mono (p := p)
    (show (berlekampRows p F).length ≤ N by omega)
  have hA3 := BerlekampW.kernel_alloc_mono (show (berlekampRows p F).length ≤ N by omega)
  have hT4 := BerlekampW.splitAll_time_mono (p := p)
    (show (BerlekampW.kernelOfRows (berlekampRows p F)).length ≤ N by omega)
    (show deg F ≤ N by omega) hN
  have hA4 := BerlekampW.splitAll_alloc_mono (p := p)
    (show (BerlekampW.kernelOfRows (berlekampRows p F)).length ≤ N by omega)
    (show deg F ≤ N by omega) hN
  have hmA : mainAlloc N p = BerlekampXPowW.alloc N p + BerlekampRowsW.alloc N N N +
      BerlekampKernelW.alloc N + 2 + BerlekampSplitAllW.alloc N N N p := rfl
  have hPF := hFl.1
  have hfF : Fits w F₀ := hfit.of_le (by omega)
  unfold main
  wram_exec [hlF, hone]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin 164, r ≠ nn → y₁.regs r = y.regs r := by
    intro r b₁; subst hy₁; wram_simp
  have hn₁ : y₁.regs nn = deg F := by subst hy₁; wram_simp; omega
  wram_call (BerlekampXPowW.call_exec h76 (nb76 lF) (nb76 pp) (nb76 frontier) (nb76 pR)
    (by decide) hp y₁ (F := F) (f := F₀) hFm (by rw [g₁ frontier (by decide), hF₀])
    (by rw [g₁ pp (by decide), hpp]) (by rw [g₁ pF (by decide), hpF, em₁]; exact hFl.toView)
    (by rw [g₁ lF (by decide), hlF]) (hfit.of_le (by omega)))
    with y₂ ⟨h₂R, h₂list, h₂F, h₂m, h₂r⟩
  have g₂ : ∀ r : Fin 164, 148 ≤ r.val → r ≠ pR → r ≠ frontier → y₂.regs r = y₁.regs r :=
    fun r hr b₁ b₂ => h₂r r (nb76 r hr) b₁ b₂
  obtain ⟨PR, hPR⟩ : ∃ P', y₂.regs pR = P' := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hPR, hF₂] at h₂list
  rw [hPR] at h₂R
  rw [hF₂] at h₂F
  have hPRF : PR + (berlekampXPowMod p F).length < F₂ := h₂list.1
  have hmem₂ : ∀ a < F₀, y₂.mem a = y.mem a := fun a ha => by rw [h₂m a ha, em₁]
  wram_exec [hPR, h₂list.2.1]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin 164, r ≠ lR → y₃.regs r = y₂.regs r := by
    intro r b₁; subst hy₃; wram_simp
  wram_call (BerlekampRowsW.call_exec h78 (nb78 lF) (nb78 pR) (nb78 lR) (nb78 nn) (nb78 pp)
    (nb78 frontier) (nb78 pQ) (by decide) hp y₃ (F := F) (R := berlekampXPowMod p F)
    (n := deg F) (f := F₂) hFm (by rw [g₃ frontier (by decide), hF₂])
    (by rw [g₃ pp (by decide), g₂ pp (by decide) (by decide) (by decide),
      g₁ pp (by decide), hpp])
    (by rw [g₃ pF (by decide), g₂ pF (by decide) (by decide) (by decide), g₁ pF (by decide),
          hpF, em₃]
        exact ((hFl.mono_mem fun a ha => hmem₂ a ha).mono (by omega)).toView)
    (by rw [g₃ lF (by decide), g₂ lF (by decide) (by decide) (by decide), g₁ lF (by decide),
      hlF])
    (by rw [g₃ pR (by decide), hPR, em₃]; exact h₂list.toView)
    (by subst hy₃; wram_simp)
    (by rw [g₃ nn (by decide), g₂ nn (by decide) (by decide) (by decide), hn₁])
    (hfit.of_le (by omega)))
    with y₄ ⟨h₄Q, h₄list, h₄F1, h₄F2, h₄m, h₄r⟩
  have g₄ : ∀ r : Fin 164, 148 ≤ r.val → r ≠ pQ → r ≠ frontier → y₄.regs r = y₃.regs r :=
    fun r hr b₁ b₂ => h₄r r (nb78 r hr) b₁ b₂
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄] at h₄list h₄F1 h₄F2
  have hmem₄ : ∀ a < F₀, y₄.mem a = y.mem a := fun a ha => by
    rw [h₄m a (by omega), em₃, hmem₂ a ha]
  refine WP.seq ?_
  wram_call (BerlekampKernelW.call_exec h47 (nb47 pp) (nb47 frontier) (nb47 pV) (by decide) hp
    y₄ (Q := berlekampRows p F) (f := F₄) hF₄ (by rw [h₄Q]; exact h₄list)
    (by rw [g₄ pp (by decide) (by decide) (by decide), g₃ pp (by decide),
      g₂ pp (by decide) (by decide) (by decide), g₁ pp (by decide), hpp])
    (hfit.of_le (by omega)))
    with y₅ ⟨h₅list, h₅V, h₅F1, h₅F2, h₅m, h₅r⟩
  have g₅ : ∀ r : Fin 164, 148 ≤ r.val → r ≠ pV → r ≠ frontier → y₅.regs r = y₄.regs r :=
    fun r hr b₁ b₂ => h₅r r (nb47 r hr) b₁ b₂
  obtain ⟨F₅, hF₅⟩ : ∃ F', y₅.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₅] at h₅list h₅F1 h₅F2
  have hmem₅ : ∀ a < F₀, y₅.mem a = y.mem a := fun a ha => by
    rw [h₅m a (by omega), hmem₄ a ha]
  have hpF₅ : y₅.regs pF = P := by
    rw [g₅ pF (by decide) (by decide) (by decide), g₄ pF (by decide) (by decide) (by decide),
      g₃ pF (by decide), g₂ pF (by decide) (by decide) (by decide), g₁ pF (by decide), hpF]
  have hone₅ : y₅.regs one = 1 := by
    rw [g₅ one (by decide) (by decide) (by decide), g₄ one (by decide) (by decide) (by decide),
      g₃ one (by decide), g₂ one (by decide) (by decide) (by decide), g₁ one (by decide), hone]
  have hFl₅ : ResListAt y₅.mem P F F₅ := (hFl.mono_mem hmem₅).mono (by omega)
  refine WP.seq ?_
  wram_call (initG_exec y₅ hF₅ hone₅ hpF₅ hFl₅ (hfit.of_le (by omega)))
    with y₆ ⟨h₆G, h₆F, h₆list, h₆m, h₆r⟩
  have hGn : BerlekampW.SplitDeg (deg F) [F] := by
    have hF0 : toPoly F ≠ 0 := hFm.ne_zero
    exact ⟨fun g hg => by rw [List.mem_singleton] at hg; subst hg; exact ⟨hF0, hn1⟩, by simp⟩
  wram_call (BerlekampSplitAllW.call_exec h148 (nb148 pG) (nb148 pp) (nb148 frontier)
    (nb148 res) (by decide) hp y₆ (V := BerlekampW.kernelOfRows (berlekampRows p F)) (G := [F])
    (f := F₅ + 2) (n := deg F) (L := F.length) h₆F
    (by rw [h₆r pp (by decide) (by decide) (by decide), g₅ pp (by decide) (by decide)
      (by decide), g₄ pp (by decide) (by decide) (by decide), g₃ pp (by decide),
      g₂ pp (by decide) (by decide) (by decide), g₁ pp (by decide), hpp])
    (by rw [h₆r pV (by decide) (by decide) (by decide)]
        exact (h₅list.mono_mem fun a ha => h₆m a (by have := h₅list.1; omega)).mono (by omega))
    (fun v hv => (hV2 v hv).trans (by omega))
    (by rw [h₆G]; exact h₆list)
    (fun g hg => by rw [List.mem_singleton] at hg; subst hg; exact le_refl _) hGn
    (by omega) (hfit.of_le (by omega)))
    with z ⟨hzlist, hzF1, hzF2, hzm, hzr⟩
  have hthru : ∀ r : Fin 164, 148 ≤ r.val → r.val < 151 → z.regs r = y.regs r := by
    intro r hr h2
    have b₁ : r ≠ res := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₃ : r ≠ pG := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₄ : r ≠ addr := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₅ : r ≠ pV := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₆ : r ≠ pQ := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₇ : r ≠ lR := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₈ : r ≠ pR := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₉ : r ≠ nn := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [hzr r (nb148 r hr) b₁ b₂, h₆r r b₃ b₄ b₂, g₅ r hr b₅ b₂, g₄ r hr b₆ b₂, g₃ r b₇,
      g₂ r hr b₈ b₂, g₁ r b₉]
  refine ⟨?_, hzlist, by omega, by omega, fun a ha => ?_, hthru⟩
  · unfold mainTime
    omega
  · rw [hzm a (by omega), h₆m a (by omega), hmem₅ a ha]

set_option maxHeartbeats 2000000 in
/-- **Berlekamp's algorithm on the word RAM.** For a view of `f` at `pf` below the frontier `f₀`
(with its length in `lf`) and a prime `p < radix w` in `pp`, the program writes the list of
factors `berlekamp p f` (a `ResListListAt`) at the address left in `res`, moving the frontier by at
most `alloc |f| p`, within `time |f| p` instructions. Memory below `f₀` and the input registers
are unchanged. The program is exact on every input `f`: no hypothesis on `f` (squarefree,
degree) is needed. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 164) {l : List (ZMod p)}
    {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hl : ResView x.mem (x.regs pf) l f) (hlf : x.regs lf = l.length)
    (hfit : Fits w (f + alloc l.length p)) :
    ∃ y, ExecWithin w program x y (time l.length p) ∧
      ResListListAt y.mem (y.regs res) (berlekamp p l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc l.length p ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pf = x.regs pf ∧ y.regs lf = l.length ∧
      y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (radix_fits hw).of_le (by have := (Fact.out : p.Prime).two_le; omega)
  obtain ⟨PF0, hPF0⟩ : ∃ P, x.regs pf = P := ⟨_, rfl⟩
  rw [hPF0] at hl ⊢
  set F := berlekampMonic l with hFdef
  have hFlen : F.length ≤ l.length := by
    rw [hFdef, BerlekampMonicW.length_berlekampMonic']
    exact length_trim_le l
  have hdegF : deg F = F.length - 1 := BerlekampW.deg_berlekampMonic l
  have hallocv : alloc l.length p = l.length + 1 + mainAlloc l.length p := rfl
  have hmA2 : 2 ≤ mainAlloc l.length p := by
    unfold mainAlloc
    omega
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (BerlekampMonicW.call_exec h26 (nb26 lf) (nb26 pp) (nb26 frontier) (nb26 pF)
    (by decide) hp x₁ (l := l) (f := f) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpp]) (by rw [em₁]; subst hx₁; wram_simp [hPF0]; exact hl)
    (by subst hx₁; wram_simp [hlf]) (hfit.of_le (by omega)))
    with x₂ ⟨h₂F, h₂list, h₂fr, h₂m, h₂r⟩
  rw [← hFdef] at h₂list h₂fr
  have g₂ : ∀ r : Fin 164, 148 ≤ r.val → r ≠ pF → r ≠ frontier → x₂.regs r = x₁.regs r :=
    fun r hr b₁ b₂ => h₂r r (nb26 r hr) b₁ b₂
  have k₂ : x₂.regs pf = PF0 ∧ x₂.regs lf = l.length ∧ x₂.regs pp = p ∧ x₂.regs one = 1 ∧
      x₂.regs two = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide) (by decide)] <;>
      subst hx₁ <;> wram_simp [hPF0, hlf, hpp]
  obtain ⟨k₂pf, k₂lf, k₂pp, k₂one, k₂two⟩ := k₂
  obtain ⟨F₀, hF₀⟩ : ∃ F', x₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₀] at h₂list h₂fr
  have hmem₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [h₂m a ha, em₁]
  by_cases hsmall : F.length < 2
  · -- degree `0`
    have hdeg0 : deg F = 0 := by omega
    have hberl : berlekamp p l = [F] := BerlekampW.berlekamp_of_deg_zero hdeg0
    wram_exec [h₂F, h₂list.2.1, k₂two, hsmall]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
    have g₃ : ∀ r : Fin 164, r ≠ lF → x₃.regs r = x₂.regs r := by
      intro r b₁; subst hx₃; wram_simp
    wram_call (single_exec x₃ (l := F) (F₀ := F₀) (P := f)
      (by rw [g₃ frontier (by decide), hF₀]) (by rw [g₃ one (by decide), k₂one])
      (by rw [g₃ pF (by decide), h₂F]) (by rw [em₃]; exact h₂list) (hfit.of_le (by omega)))
      with y ⟨hyres, hyF, hylist, hym, hyr⟩
    refine ⟨?_, by rw [hberl, hyres, hyF]; exact hylist, by omega, by omega, fun a ha => ?_,
      ?_, ?_, ?_⟩
    · unfold time
      omega
    · rw [hym a (by omega), em₃, hmem₂ a ha]
    · rw [hyr pf (by decide) (by decide) (by decide) (by decide), g₃ pf (by decide), k₂pf]
    · rw [hyr lf (by decide) (by decide) (by decide) (by decide), g₃ lf (by decide), k₂lf]
    · rw [hyr pp (by decide) (by decide) (by decide) (by decide), g₃ pp (by decide), k₂pp]
  · -- degree at least `1`
    have hlen : 2 ≤ F.length := by omega
    have hdeg1 : 1 ≤ deg (berlekampMonic l) := by rw [← hFdef]; omega
    have hFm : (toPoly F).Monic := BerlekampW.monic_of_one_le_deg hdeg1
    have hberl := BerlekampW.berlekamp_eq_kernelOfRows (p := p) l
    rw [← hFdef] at hberl
    wram_exec [h₂F, h₂list.2.1, k₂two, hsmall]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
    have g₃ : ∀ r : Fin 164, r ≠ lF → x₃.regs r = x₂.regs r := by
      intro r b₁; subst hx₃; wram_simp
    have hlF₃ : x₃.regs lF = F.length := by subst hx₃; wram_simp
    wram_call (main_exec hp x₃ (F := F) (F₀ := F₀) (P := f) (N := l.length) hFm hdegF hlen
      hFlen (by rw [g₃ frontier (by decide), hF₀]) (by rw [g₃ pp (by decide), k₂pp])
      (by rw [g₃ one (by decide), k₂one]) (by rw [g₃ pF (by decide), h₂F]) hlF₃
      (by rw [em₃]; exact h₂list) (hfit.of_le (by omega)))
      with y ⟨hylist, hyF1, hyF2, hym, hyr⟩
    refine ⟨?_, by rw [hberl]; exact hylist, by omega, by omega, fun a ha => ?_, ?_, ?_, ?_⟩
    · unfold time
      omega
    · rw [hym a (by omega), em₃, hmem₂ a ha]
    · rw [hyr pf (by decide) (by decide), g₃ pf (by decide), k₂pf]
    · rw [hyr lf (by decide) (by decide), g₃ lf (by decide), k₂lf]
    · rw [hyr pp (by decide) (by decide), g₃ pp (by decide), k₂pp]

/-- `BerlekampTopW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [Fact p.Prime] (g : Fin 164 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List (ZMod p)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpp : x.regs (g pp) = p) (hl : ResView x.mem (x.regs (g pf)) l f)
    (hlf : x.regs (g lf) = l.length) (hfit : Fits w (f + alloc l.length p)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length p) ∧
      ResListListAt y.mem (y.regs (g res)) (berlekamp p l) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc l.length p ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pf) = x.regs (g pf) ∧
      y.regs (g lf) = l.length ∧ y.regs (g pp) = p ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hpp hl hlf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- Call `BerlekampTopW.program` in the bank `0, …, 163` of a file of `m ≥ 164` registers: copy
the arguments from `rf, rlf, rp, rfr`, run, copy the address of the factors to `rres` and the new
frontier to `rfr`. -/
def call {m : ℕ} (h : 164 ≤ m) (rf rlf rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bf := g pf; let blf := g lf; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bf ← rf; blf ← rlf; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling Berlekamp's algorithm.** `BerlekampTopW.exec` through `call`, for caller registers
outside the bank: the factors `berlekamp p l` at the address in `rres`, the new frontier in `rfr`;
every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 164 ≤ m) {rf rlf rp rfr rres : Fin m}
    (hrlf : ∀ i, natBank h i ≠ rlf) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {l : List (ZMod p)} {f : ℕ} (hf : x.regs rfr = f)
    (hpp : x.regs rp = p) (hl : ResView x.mem (x.regs rf) l f) (hlf : x.regs rlf = l.length)
    (hfit : Fits w (f + alloc l.length p)) :
    ∃ y, ExecWithin w (call h rf rlf rp rfr rres) x y (time l.length p + 6) ∧
      ResListListAt y.mem (y.regs rres) (berlekamp p l) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc l.length p ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pf) = x.regs rf := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h lf) = l.length := by subst hx₁; wram_simp [hlf]
  have e₃ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₄ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (l := l) (f := f) e₄ e₃
    (by show ResView x₁.mem (x₁.regs (natBank h pf)) l f; rw [em₁, e₁]; exact hl) e₂ hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hF1, hF2, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hF1, by wram_simp; exact hF2,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

/-! ### Polynomial bounds -/

set_option maxHeartbeats 4000000 in
/-- **The instruction count is polynomial**: `time |f| p ≤ 1000 p² (|f| + 1)⁵` for `p ≥ 2`
(the splitting loop dominates: `|V| ≤ n` kernel vectors, `p` values of `s`, at most `n` factors,
each split a gcd of `O(n)` divisions of cost `O(n² + p)`). -/
theorem time_le (Lf p : ℕ) (hp : 2 ≤ p) : time Lf p ≤ 1000 * p ^ 2 * (Lf + 1) ^ 5 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [time, mainTime, BerlekampMonicW.time, BerlekampXPowW.time, BerlekampXPowW.bodyTime,
    ModMonicRes.time, DivModMonicRes.time, DivModMonicRes.stepTime, TrimRes.time, AxpyRes.time,
    BerlekampRowsW.time, BerlekampRowsW.bodyTime, MulRes.time, MulRes.stepTime,
    BerlekampKernelW.time, BerlekampKernelW.stepTime, BerlekampKerStepW.time,
    BerlekampKerStepW.bodyTime, BerlekampPhiW.time, InvRes.time, BerlekampUnitVecsW.time,
    BerlekampSplitAllW.time, BerlekampSplitVecW.time, BerlekampSplitVecW.bodyTime,
    BerlekampSplitByW.time, BerlekampSplitOneW.time, GcdFRes.time, GcdFRes.stepTime,
    DivModFRes.time, max_self]
  ring_nf
  omega

set_option maxHeartbeats 4000000 in
/-- **The memory is polynomial**: `alloc |f| p ≤ 100 p (|f| + 1)⁵` for `p ≥ 2`. -/
theorem alloc_le (Lf p : ℕ) (hp : 2 ≤ p) : alloc Lf p ≤ 100 * p * (Lf + 1) ^ 5 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [alloc, mainAlloc, BerlekampXPowW.alloc, BerlekampXPowW.stepAlloc, ModMonicRes.alloc,
    DivModMonicRes.alloc, DivModMonicRes.stepAlloc, BerlekampRowsW.alloc,
    BerlekampRowsW.stepAlloc, MulRes.alloc, MulRes.stepAlloc, BerlekampKernelW.alloc,
    BerlekampUnitVecsW.alloc, BerlekampKerStepW.alloc, BerlekampSplitAllW.alloc,
    BerlekampSplitVecW.alloc, BerlekampSplitVecW.stepAlloc, BerlekampSplitByW.alloc,
    BerlekampSplitOneW.alloc, GcdFRes.alloc, DivModFRes.alloc, max_self]
  ring_nf
  omega

/-- **Berlekamp's algorithm on the word RAM, with polynomial costs.** `BerlekampTopW.exec` with
the bounds `time_le` and `alloc_le`: for a prime `p < radix w` and every `f` (a view at `pf` below
the frontier `f₀`), the program writes `berlekamp p f` (a `ResListListAt`) at the address left in
`res`, within `1000 p² (|f| + 1)⁵` instructions and `100 p (|f| + 1)⁵` cells, given that
`f₀ + 100 p (|f| + 1)⁵` fits a word. -/
theorem exec_poly {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 164)
    {l : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hl : ResView x.mem (x.regs pf) l f) (hlf : x.regs lf = l.length)
    (hfit : Fits w (f + 100 * p * (l.length + 1) ^ 5)) :
    ∃ y, ExecWithin w program x y (1000 * p ^ 2 * (l.length + 1) ^ 5) ∧
      ResListListAt y.mem (y.regs res) (berlekamp p l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 100 * p * (l.length + 1) ^ 5 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pf = x.regs pf ∧ y.regs lf = l.length ∧
      y.regs pp = p := by
  have h2 := (Fact.out : p.Prime).two_le
  have hT := time_le l.length p h2
  have hA := alloc_le l.length p h2
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exec hp x hf hpp hl hlf (hfit.of_le (by omega))
  exact ⟨y, hy.mono hT, h₁, h₂, by omega, h₄, h₅, h₆, h₇⟩

end BerlekampTopW

end ShortestVectorLIP.WordRAM
