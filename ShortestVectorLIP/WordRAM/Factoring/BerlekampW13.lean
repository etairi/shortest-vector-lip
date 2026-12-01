import ShortestVectorLIP.WordRAM.Factoring.BerlekampW12
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW1

/-!
# Berlekamp's algorithm on the word RAM, XIII: the API layouts

This file wraps Berlekamp's algorithm (`BerlekampTopW`, `BerlekampW12.lean`; `berlekamp p f` of
`Factoring/Berlekamp.lean`, the second step of the factoring algorithm (3.5) of [LLL82, §3]) in
the API layouts of lists over `ZMod p`: the input `f` in the layout `ZModListAt` (integer lists of
the representatives), converted to a residue list (`ZModToRes.call`, `IntPolyW1.lean`), and the
output, a list of residue lists, converted to `ZModListListAt` (`OfResList.call`).

The output of `berlekamp p f` has at most `|f| + 1` factors, each of at most `|f|` entries, for
every `f` (`berlekamp_size_le`; no hypothesis on `f`). The whole computation costs at most
`time |f| p ≤ 1100 p² (|f| + 1)⁵` instructions and `alloc |f| p ≤ 200 p (|f| + 1)⁵` cells
(`time_le`, `alloc_le`, `exec_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

/-- **The size of the output of `berlekamp`, for every input**: at most `|f| + 1` factors, each of
at most `|f|` entries. -/
theorem berlekamp_size_le {p : ℕ} [Fact p.Prime] (f : List (ZMod p)) :
    (berlekamp p f).length ≤ f.length + 1 ∧ ∀ g ∈ berlekamp p f, g.length ≤ f.length := by
  have hFlen : (berlekampMonic f).length ≤ f.length := by
    rw [BerlekampMonicW.length_berlekampMonic']
    exact length_trim_le f
  by_cases h0 : deg (berlekampMonic f) = 0
  · rw [berlekamp_of_deg_zero h0]
    refine ⟨by simp, fun g hg => ?_⟩
    rw [List.mem_singleton] at hg
    subst hg
    exact hFlen
  · have h1 : 1 ≤ deg (berlekampMonic f) := by omega
    have hdeg := deg_berlekampMonic f
    have hS := splitDeg_splitAll (berlekampElts p) (berlekampKernel p (berlekampMonic f))
      (splitDeg_monic h1)
    have hV := (length_berlekampKernel_le p (berlekampMonic f)).2
    refine ⟨hS.length_le.trans (by omega), fun g hg => ?_⟩
    have := berlekampSplitAll_length_le (L := (berlekampMonic f).length) (by omega)
      (berlekampElts p) (berlekampKernel p (berlekampMonic f))
      (fun v hv => (hV v hv).trans (by omega)) [berlekampMonic f]
      (fun g' hg' => by rw [List.mem_singleton] at hg'; subst hg'; exact le_refl _) g hg
    omega

end BerlekampW

namespace BerlekampApiW

/-- Input: the list `f` in the API layout (`ZModListAt`; preserved). -/
abbrev pf : Fin 171 := 164
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 171 := 165
/-- The frontier. -/
abbrev frontier : Fin 171 := 166
/-- Output: the address of the factors in the API layout (`ZModListListAt`). -/
abbrev res : Fin 171 := 167
/-- The residue list of `f`. -/
abbrev pr : Fin 171 := 168
/-- Its length. -/
abbrev lr : Fin 171 := 169
/-- The factors as a list of residue lists. -/
abbrev pB : Fin 171 := 170

/-- The bank of `BerlekampTopW`. -/
theorem h164 : 164 ≤ 171 := by norm_num
/-- The bank of `OfResList`. -/
theorem h23 : 23 ≤ 171 := by norm_num
/-- The bank of `ZModToRes`. -/
theorem h11 : 11 ≤ 171 := by norm_num

/-- A register outside the bank of `BerlekampTopW`. -/
theorem nb164 (j : Fin 171) (hj : 164 ≤ j.val := by decide) : ∀ i, natBank h164 i ≠ j :=
  fun i => natBank_ne h164 hj i
/-- A register outside the bank of `OfResList`. -/
theorem nb23 (j : Fin 171) (hj : 164 ≤ j.val := by decide) : ∀ i, natBank h23 i ≠ j :=
  fun i => natBank_ne h23 (by omega) i
/-- A register outside the bank of `ZModToRes`. -/
theorem nb11 (j : Fin 171) (hj : 164 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i

/-- **Berlekamp's algorithm in the API layouts**: the input to a residue list, the algorithm, and
the factors to the API layout. -/
def program : Code .standard 171 := ram[
  ⟪ZModToRes.call h11 pf frontier pr⟫;
  lr ← *pr;
  ⟪BerlekampTopW.call h164 pr lr pp frontier pB⟫;
  ⟪OfResList.call h23 pB frontier res⟫ ]

/-- The instruction bound for `|f| = Lf` and the prime `p`. -/
def time (Lf p : ℕ) : ℕ :=
  ZModToRes.time Lf + BerlekampTopW.time Lf p + OfResList.time (Lf + 1) Lf + 15

/-- The cells allocated. -/
def alloc (Lf p : ℕ) : ℕ := Lf + 1 + BerlekampTopW.alloc Lf p + OfResList.alloc (Lf + 1) Lf

set_option maxHeartbeats 1000000 in
/-- **Berlekamp's algorithm on the word RAM, in the API layouts.** For `f` in the layout
`ZModListAt` at `pf` below the frontier `f₀` and a prime `p < radix w` in `pp`, the program writes
the factors `berlekamp p f` in the layout `ZModListListAt` at the address left in `res`, moving the
frontier by at most `alloc |f| p`, within `time |f| p` instructions. Memory below `f₀` and the
input registers are unchanged. No hypothesis on `f` is needed. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 171) {l : List (ZMod p)}
    {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hl : ZModListAt w x.mem (x.regs pf) l f) (hfit : Fits w (f + alloc l.length p)) :
    ∃ y, ExecWithin w program x y (time l.length p) ∧
      ZModListListAt w y.mem (y.regs res) (berlekamp p l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc l.length p ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pf = x.regs pf ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hallocv : alloc l.length p =
      l.length + 1 + BerlekampTopW.alloc l.length p + OfResList.alloc (l.length + 1) l.length :=
    rfl
  obtain ⟨hB1, hB2⟩ := BerlekampW.berlekamp_size_le l
  have hOt : OfResList.time (berlekamp p l).length l.length ≤
      OfResList.time (l.length + 1) l.length := by
    unfold OfResList.time
    gcongr
  have hOa : OfResList.alloc (berlekamp p l).length l.length ≤
      OfResList.alloc (l.length + 1) l.length := by
    unfold OfResList.alloc
    gcongr
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (ZModToRes.call_exec h11 (nb11 frontier) (nb11 pr) (by decide) hp x (l := l)
    (f := f) hf hl (hfit.of_le (by omega)))
    with x₁ ⟨h₁r, h₁list, h₁F, h₁m, h₁o⟩
  have g₁ : ∀ r : Fin 171, 164 ≤ r.val → r ≠ pr → r ≠ frontier → x₁.regs r = x.regs r :=
    fun r hr b₁ b₂ => h₁o r (nb11 r hr) b₁ b₂
  wram_exec [h₁r, h₁list.2.1]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = x₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 171, r ≠ lr → x₂.regs r = x₁.regs r := by
    intro r b₁; subst hx₂; wram_simp
  wram_call (BerlekampTopW.call_exec h164 (nb164 lr) (nb164 pp) (nb164 frontier) (nb164 pB)
    (by decide) hp x₂ (l := l) (f := f + l.length + 1)
    (by rw [g₂ frontier (by decide), h₁F])
    (by rw [g₂ pp (by decide), g₁ pp (by decide) (by decide) (by decide), hpp])
    (by rw [g₂ pr (by decide), h₁r, em₂]; exact h₁list.toView)
    (by subst hx₂; wram_simp)
    (hfit.of_le (by omega)))
    with x₃ ⟨h₃list, h₃F1, h₃F2, h₃m, h₃r⟩
  have g₃ : ∀ r : Fin 171, 164 ≤ r.val → r ≠ pB → r ≠ frontier → x₃.regs r = x₂.regs r :=
    fun r hr b₁ b₂ => h₃r r (nb164 r hr) b₁ b₂
  obtain ⟨F₃, hF₃⟩ : ∃ F', x₃.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₃] at h₃list h₃F1 h₃F2
  wram_call (OfResList.call_exec h23 (nb23 frontier) (nb23 res) (by decide) hp x₃
    (Ls := berlekamp p l) (f := F₃) (M := l.length) hF₃ h₃list hB2 (hfit.of_le (by omega)))
    with y ⟨hyres, hylist, hyF1, hyF2, hym, hyr⟩
  have hthru : ∀ r : Fin 171, 164 ≤ r.val → r.val < 166 → y.regs r = x.regs r := by
    intro r hr h2
    have b₁ : r ≠ res := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₃ : r ≠ pB := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₄ : r ≠ lr := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₅ : r ≠ pr := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [hyr r (nb23 r hr) b₁ b₂, g₃ r hr b₃ b₂, g₂ r b₄, g₁ r hr b₅ b₂]
  refine ⟨?_, by rw [hyres]; exact hylist, by omega, by omega,
    fun a ha => by rw [hym a (by omega), h₃m a (by omega), em₂, h₁m a ha],
    hthru pf (by decide) (by decide), by rw [hthru pp (by decide) (by decide), hpp]⟩
  unfold time
  omega

set_option maxHeartbeats 4000000 in
/-- **The instruction count is polynomial**: `time |f| p ≤ 1100 p² (|f| + 1)⁵` for `p ≥ 2`. -/
theorem time_le (Lf p : ℕ) (hp : 2 ≤ p) : time Lf p ≤ 1100 * p ^ 2 * (Lf + 1) ^ 5 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [time, ZModToRes.time, OfResList.time, OfResList.stepTime, OfRes.time,
    BerlekampTopW.time, BerlekampTopW.mainTime, BerlekampMonicW.time, BerlekampXPowW.time,
    BerlekampXPowW.bodyTime, ModMonicRes.time, DivModMonicRes.time, DivModMonicRes.stepTime,
    TrimRes.time, AxpyRes.time, BerlekampRowsW.time, BerlekampRowsW.bodyTime, MulRes.time,
    MulRes.stepTime, BerlekampKernelW.time, BerlekampKernelW.stepTime, BerlekampKerStepW.time,
    BerlekampKerStepW.bodyTime, BerlekampPhiW.time, InvRes.time, BerlekampUnitVecsW.time,
    BerlekampSplitAllW.time, BerlekampSplitVecW.time, BerlekampSplitVecW.bodyTime,
    BerlekampSplitByW.time, BerlekampSplitOneW.time, GcdFRes.time, GcdFRes.stepTime,
    DivModFRes.time, max_self]
  ring_nf
  omega

set_option maxHeartbeats 4000000 in
/-- **The memory is polynomial**: `alloc |f| p ≤ 200 p (|f| + 1)⁵` for `p ≥ 2`. -/
theorem alloc_le (Lf p : ℕ) (hp : 2 ≤ p) : alloc Lf p ≤ 200 * p * (Lf + 1) ^ 5 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  simp only [alloc, OfResList.alloc, BerlekampTopW.alloc, BerlekampTopW.mainAlloc,
    BerlekampXPowW.alloc, BerlekampXPowW.stepAlloc, ModMonicRes.alloc, DivModMonicRes.alloc,
    DivModMonicRes.stepAlloc, BerlekampRowsW.alloc, BerlekampRowsW.stepAlloc, MulRes.alloc,
    MulRes.stepAlloc, BerlekampKernelW.alloc, BerlekampUnitVecsW.alloc, BerlekampKerStepW.alloc,
    BerlekampSplitAllW.alloc, BerlekampSplitVecW.alloc, BerlekampSplitVecW.stepAlloc,
    BerlekampSplitByW.alloc, BerlekampSplitOneW.alloc, GcdFRes.alloc, DivModFRes.alloc,
    max_self]
  ring_nf
  omega

/-- **Berlekamp's algorithm in the API layouts, with polynomial costs**: `exec` with `time_le` and
`alloc_le`, within `1100 p² (|f| + 1)⁵` instructions and `200 p (|f| + 1)⁵` cells. -/
theorem exec_poly {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 171)
    {l : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hl : ZModListAt w x.mem (x.regs pf) l f)
    (hfit : Fits w (f + 200 * p * (l.length + 1) ^ 5)) :
    ∃ y, ExecWithin w program x y (1100 * p ^ 2 * (l.length + 1) ^ 5) ∧
      ZModListListAt w y.mem (y.regs res) (berlekamp p l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 200 * p * (l.length + 1) ^ 5 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pf = x.regs pf ∧ y.regs pp = p := by
  have h2 := (Fact.out : p.Prime).two_le
  have hT := time_le l.length p h2
  have hA := alloc_le l.length p h2
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exec hp x hf hpp hl (hfit.of_le (by omega))
  exact ⟨y, hy.mono hT, h₁, h₂, by omega, h₄, h₅, h₆⟩

/-- `BerlekampApiW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [Fact p.Prime] (g : Fin 171 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List (ZMod p)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpp : x.regs (g pp) = p) (hl : ZModListAt w x.mem (x.regs (g pf)) l f)
    (hfit : Fits w (f + alloc l.length p)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length p) ∧
      ZModListListAt w y.mem (y.regs (g res)) (berlekamp p l) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc l.length p ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pf) = x.regs (g pf) ∧ y.regs (g pp) = p ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hpp hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

/-- Call `BerlekampApiW.program` in the bank `0, …, 170` of a file of `m ≥ 171` registers: copy
the arguments from `rf, rp, rfr`, run, copy the address of the factors to `rres` and the new
frontier to `rfr`. -/
def call {m : ℕ} (h : 171 ≤ m) (rf rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bf := g pf; let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bf ← rf; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling Berlekamp's algorithm in the API layouts.** `BerlekampApiW.exec` through `call`, for
caller registers outside the bank: the factors `berlekamp p l` (`ZModListListAt`) at the address
in `rres`, the new frontier in `rfr`; every register outside the bank other than `rres` and `rfr`
is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 171 ≤ m) {rf rp rfr rres : Fin m}
    (hrp : ∀ i, natBank h i ≠ rp) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {l : List (ZMod p)} {f : ℕ} (hf : x.regs rfr = f)
    (hpp : x.regs rp = p) (hl : ZModListAt w x.mem (x.regs rf) l f)
    (hfit : Fits w (f + alloc l.length p)) :
    ∃ y, ExecWithin w (call h rf rp rfr rres) x y (time l.length p + 5) ∧
      ZModListListAt w y.mem (y.regs rres) (berlekamp p l) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc l.length p ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pf) = x.regs rf := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (l := l) (f := f) e₃ e₂
    (by show ZModListAt w x₁.mem (x₁.regs (natBank h pf)) l f; rw [em₁, e₁]; exact hl) hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hF1, hF2, hmem, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hF1, by wram_simp; exact hF2,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampApiW

end ShortestVectorLIP.WordRAM
