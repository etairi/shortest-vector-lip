import ShortestVectorLIP.WordRAM.Factoring.PolyW6
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW1
import ShortestVectorLIP.Factoring.Algorithm

/-!
# Glue of the factoring algorithm (3.5) of [LLL82] on the word RAM, I: from `ℤ` to `𝔽ₚ`

The factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82] (`factorSqf`, `step35`, `alg33`
of `Factoring/Algorithm.lean`) moves between integer polynomials and polynomials over
`𝔽ₚ = ZMod p` around its polynomial tools. This file composes word-RAM routines that are already
proved — the conversions `IntToRes`, `OfRes`, `ZModToRes` (`IntPolyW1.lean`) and the long division
`DivModMonicRes`, `ModMonicRes` (`PolyW3.lean`, `PolyW4.lean`) — into the three steps it needs.
Each program computes its Level-F function exactly, on every input.

* `ToZModW`: an integer view `l` (entries below `2 ^ K`) to `toZMod p l` in the API layout
  (`ZModListAt`): the argument `toZMod p f` of `berlekamp p (toZMod p f)` (`BerlekampApiW`).
  `IntToRes`, then `OfRes`.
* `HenselCofactorW`: integer views `a`, `b` to
  `henselCofactor p a b = ofZMod (divModMonic (toZMod p a) (toZMod p b)).1` (`IntListAt`), the
  cofactor of the Hensel lift in `alg33`. `IntToRes` twice, `DivModMonicRes`, `OfRes`.
* `DvdMonicTestW`: a modular factor `q` in the API layout and an integer view `a` to `1` if
  `dvdMonicTest q (toZMod p a) = true` and `0` otherwise, in a register: the deletion test of
  `step35`. `ZModToRes`, `IntToRes`, `ModMonicRes` and `1 − |remainder|`. All its memory is
  scratch: the frontier is restored.

## Costs

The costs are closed forms in the lengths and in the bit bounds `K` of the integer entries (through
`IntDiv.time` and `IntDiv.alloc`), never in magnitudes, and they do not depend on `p`:

* `ToZModW.time L K = IntToRes.time L K + OfRes.time L + 13`,
  `ToZModW.alloc L K = IntToRes.alloc L K + OfRes.alloc L`;
* `HenselCofactorW.time La Lb Ka Kb = IntToRes.time La Ka + IntToRes.time Lb Kb +
  DivModMonicRes.time La Lb + OfRes.time La + 31`,
  `HenselCofactorW.alloc La Lb Ka Kb = IntToRes.alloc La Ka + IntToRes.alloc Lb Kb +
  DivModMonicRes.alloc La + OfRes.alloc La`;
* `DvdMonicTestW.time La Lq K = ZModToRes.time Lq + IntToRes.time La K + ModMonicRes.time La Lq +
  26`, `DvdMonicTestW.alloc La Lq K = Lq + 1 + IntToRes.alloc La K + ModMonicRes.alloc La`.

Here `IntToRes.time L K = L (IntDiv.time (K + 1) (K + 1) 1 + 20) + 16`,
`IntToRes.alloc L K = L + 4 + IntDiv.alloc (K + 1) (K + 1) 1`, `OfRes.time L = 19 L + 12`,
`OfRes.alloc L = 4 L + 1`, `ZModToRes.time L = 14 L + 9`, and `DivModMonicRes.time`,
`ModMonicRes.time` are quadratic in the length of the dividend. All are monotone (`time_mono`,
`alloc_mono`), so that bounds on the lengths and the bits give bounds on the costs.

Every program needs `p < radix w` (the single-word arithmetic of `PolyW1.lean`); the long divisions
need `1 < p`. Each has `exec`, `exec_rename` and a calling convention `call`, `call_exec`
(arguments copied into a low bank `natBank h`, results copied back), as in `PolyW2.lean`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Monotonicity of the costs of the pieces -/

namespace FactorGlueW

/-- `IntToRes.time` is monotone in the length and in the bit bound. -/
theorem intToRes_time_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    IntToRes.time L K ≤ IntToRes.time L' K' := by
  unfold IntToRes.time IntToRes.stepTime
  have h := intDiv_time_mono (show K + 1 ≤ K' + 1 by omega) (show K + 1 ≤ K' + 1 by omega)
    (le_refl 1)
  have := Nat.mul_le_mul hL (show IntDiv.time (K + 1) (K + 1) 1 + 18 + 2 ≤
    IntDiv.time (K' + 1) (K' + 1) 1 + 18 + 2 by omega)
  omega

/-- `IntToRes.alloc` is monotone in the length and in the bit bound. -/
theorem intToRes_alloc_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    IntToRes.alloc L K ≤ IntToRes.alloc L' K' := by
  unfold IntToRes.alloc
  have := intDiv_alloc_mono (show K + 1 ≤ K' + 1 by omega) (show K + 1 ≤ K' + 1 by omega)
    (le_refl 1)
  omega

/-- `DivModMonicRes.time` is monotone in the lengths. -/
theorem divModMonicRes_time_mono {La La' Lb Lb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb') :
    DivModMonicRes.time La Lb ≤ DivModMonicRes.time La' Lb' := by
  unfold DivModMonicRes.time DivModMonicRes.stepTime TrimRes.time
  have := Nat.mul_le_mul ha (show 70 * La + 110 + 2 ≤ 70 * La' + 110 + 2 by omega)
  omega

/-- `DivModMonicRes.alloc` is monotone in the length. -/
theorem divModMonicRes_alloc_mono {La La' : ℕ} (ha : La ≤ La') :
    DivModMonicRes.alloc La ≤ DivModMonicRes.alloc La' := by
  unfold DivModMonicRes.alloc DivModMonicRes.stepAlloc
  have := Nat.mul_le_mul ha (show 2 * La + 2 ≤ 2 * La' + 2 by omega)
  omega

end FactorGlueW

/-! ### Reduction modulo `p` into the API layout -/

namespace ToZModW

/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 70 := 62
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 70 := 63
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 70 := 64
/-- The radix (preserved). -/
abbrev beta : Fin 70 := 65
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 70 := 66
/-- The frontier. -/
abbrev frontier : Fin 70 := 67
/-- Output: the address of `toZMod p l` in the API layout. -/
abbrev res : Fin 70 := 68
/-- The residue list `toZMod p l`. -/
abbrev pr : Fin 70 := 69

/-- The bank of `IntToRes`. -/
theorem h62 : 62 ≤ 70 := by norm_num
/-- The bank of `OfRes`. -/
theorem h13 : 13 ≤ 70 := by norm_num

/-- A register outside the bank of `IntToRes`. -/
theorem nb62 (j : Fin 70) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 hj i
/-- A register outside the bank of `OfRes`. -/
theorem nb13 (j : Fin 70) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i

/-- **Reduction modulo `p` into the API layout**: `toZMod p l` as a residue list (`IntToRes`),
then in the API layout (`OfRes`). -/
def program : Code .standard 70 := ram[
  ⟪IntToRes.call h62 pa la pp beta half frontier pr⟫;
  ⟪OfRes.call h13 pr la frontier res⟫ ]

/-- The instruction bound, for a list of length `L` with entries below `2 ^ K`. -/
def time (L K : ℕ) : ℕ := IntToRes.time L K + OfRes.time L + 13

/-- The cells used above the frontier (the residue list and the scratch of `IntToRes` below the
result). -/
def alloc (L K : ℕ) : ℕ := IntToRes.alloc L K + OfRes.alloc L

/-- `time` is monotone. -/
theorem time_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : time L K ≤ time L' K' := by
  unfold time
  have := FactorGlueW.intToRes_time_mono hL hK
  have := OfRes.time_mono hL
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : alloc L K ≤ alloc L' K' := by
  unfold alloc OfRes.alloc
  have := FactorGlueW.intToRes_alloc_mono hL hK
  omega

/-- **Reduction of an integer list modulo `p`, in the API layout.** For an integer view `l` at
`pa` below the frontier `f`, with its length in `la` and entries below `2 ^ K` in absolute value,
the modulus `p < radix w` in `pp`, the radix in `beta` and `w / 2` in `half`, the program writes
`toZMod p l` in the API layout (`ZModListAt`) at the address left in `res` (at least `f`), below
the new frontier, within `time |l| K` instructions and `alloc |l| K` cells. Memory below `f` and
the input registers are unchanged. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (x : Data 70) {l : List ℤ} {f K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpp : x.regs pp = p) (hl : IntView w x.mem (x.regs pa) l f) (hla : x.regs la = l.length)
    (hK : IntListBound l K) (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w program x y (time l.length K) ∧
      ZModListAt w y.mem (y.regs res) (toZMod p l) (y.regs frontier) ∧
      f ≤ y.regs res ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc l.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length ∧ y.regs pp = p ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hallocv : alloc l.length K = IntToRes.alloc l.length K + OfRes.alloc l.length := rfl
  have hIa : l.length + 4 ≤ IntToRes.alloc l.length K := by unfold IntToRes.alloc; omega
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (IntToRes.call_exec h62 (nb62 la) (nb62 pp) (nb62 beta) (nb62 half)
    (nb62 frontier) (nb62 pr) (by decide) hp x (l := l) (f := f) (K := K) hbeta hhalf hf hpp hl
    hla hK (hfit.of_le (by omega)))
    with x₁ ⟨h₁r, h₁list, h₁F, h₁m, h₁o⟩
  have g₁ : ∀ r : Fin 70, 62 ≤ r.val → r ≠ pr → r ≠ frontier → x₁.regs r = x.regs r :=
    fun r hr b₁ b₂ => h₁o r (nb62 r hr) b₁ b₂
  wram_call (OfRes.call_exec h13 (nb13 la) (nb13 frontier) (nb13 res) (by decide) hp x₁
    (l := toZMod p l) (f := f + l.length + 1) h₁F (by rw [h₁r]; exact h₁list.toView)
    (by rw [g₁ la (by decide) (by decide) (by decide), hla, length_toZMod])
    (hfit.of_le (by rw [length_toZMod]; omega)))
    with y ⟨hyres, hylist, -, hyF, hym, hyo⟩
  have hthru : ∀ r : Fin 70, 62 ≤ r.val → r ≠ res → r ≠ frontier → r ≠ pr →
      y.regs r = x.regs r := by
    intro r hr b₁ b₂ b₃
    rw [hyo r (nb13 r hr) b₁ b₂, g₁ r hr b₃ b₂]
  rw [length_toZMod] at hylist hyF
  refine ⟨?_, by rw [hyres, hyF]; exact hylist, by rw [hyres]; omega, by rw [hyF]; omega,
    by rw [hyF]; omega, fun a ha => by rw [hym a (by omega), h₁m a ha],
    hthru pa (by decide) (by decide) (by decide) (by decide),
    by rw [hthru la (by decide) (by decide) (by decide) (by decide), hla],
    by rw [hthru pp (by decide) (by decide) (by decide) (by decide), hpp],
    by rw [hthru beta (by decide) (by decide) (by decide) (by decide), hbeta],
    by rw [hthru half (by decide) (by decide) (by decide) (by decide), hhalf]⟩
  unfold time
  rw [length_toZMod]
  omega

/-- `ToZModW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 70 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {l : List ℤ} {f K : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p)
    (hl : IntView w x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length)
    (hK : IntListBound l K) (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length K) ∧
      ZModListAt w y.mem (y.regs (g res)) (toZMod p l) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc l.length K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧ y.regs (g pp) = p ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hbeta hhalf hf hpp hl hla hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- Call `ToZModW.program` in the bank `0, …, 69` of a file of `n ≥ 70` registers: copy the
arguments from `rpa, rla, rp, rbeta, rhalf, rfr`, run, copy the result to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 70 ≤ n) (rpa rla rp rbeta rhalf rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bp := g pp; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bp ← rp; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the reduction into the API layout.** `ToZModW.exec` through `call`, for caller
registers outside the bank: `toZMod p l` in the API layout at the address in `rres`, the new
frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 70 ≤ n) {rpa rla rp rbeta rhalf rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrp : ∀ i, natBank h i ≠ rp)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data n) {l : List ℤ} {f K : ℕ} (hbeta : x.regs rbeta = radix w)
    (hhalf : x.regs rhalf = w / 2) (hf : x.regs rfr = f) (hpp : x.regs rp = p)
    (hl : IntView w x.mem (x.regs rpa) l f) (hla : x.regs rla = l.length)
    (hK : IntListBound l K) (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (call h rpa rla rp rbeta rhalf rfr rres) x y (time l.length K + 8) ∧
      ZModListAt w y.mem (y.regs rres) (toZMod p l) (y.regs rfr) ∧
      f ≤ y.regs rres ∧ f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc l.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₅ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₆ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (l := l) (f := f) e₅ e₆ e₁ e₄
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₂]; exact hl) e₃ hK hfit)
    renamed (natBank_injective h) with y ⟨⟨hlist, hres, hF₁, hF₂, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hres, by wram_simp; exact hF₁,
    by wram_simp; exact hF₂, fun a ha => by wram_simp; rw [hmem a ha, em₁],
    fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end ToZModW

/-! ### The Hensel cofactor -/

namespace HenselCofactorW

/-- Input: the integer view `a` (the polynomial `f` of (3.3); preserved). -/
abbrev pa : Fin 76 := 62
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 76 := 63
/-- Input: the integer view `b` (the factor `h` of (3.3); preserved). -/
abbrev pb : Fin 76 := 64
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 76 := 65
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 76 := 66
/-- The radix (preserved). -/
abbrev beta : Fin 76 := 67
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 76 := 68
/-- The frontier. -/
abbrev frontier : Fin 76 := 69
/-- Output: the address of `henselCofactor p a b` (`IntListAt`). -/
abbrev res : Fin 76 := 70
/-- The residue list `toZMod p a`. -/
abbrev ra : Fin 76 := 71
/-- The residue list `toZMod p b`. -/
abbrev rb : Fin 76 := 72
/-- The quotient of the long division. -/
abbrev rq : Fin 76 := 73
/-- The remainder of the long division (unused). -/
abbrev rr : Fin 76 := 74
/-- The length of the quotient. -/
abbrev lq : Fin 76 := 75

/-- The bank of `IntToRes`. -/
theorem h62 : 62 ≤ 76 := by norm_num
/-- The bank of `DivModMonicRes`. -/
theorem h47 : 47 ≤ 76 := by norm_num
/-- The bank of `OfRes`. -/
theorem h13 : 13 ≤ 76 := by norm_num

/-- A register outside the bank of `IntToRes`. -/
theorem nb62 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 hj i
/-- A register outside the bank of `DivModMonicRes`. -/
theorem nb47 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h47 i ≠ j :=
  fun i => natBank_ne h47 (by omega) i
/-- A register outside the bank of `OfRes`. -/
theorem nb13 (j : Fin 76) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i

/-- **The Hensel cofactor** `henselCofactor p a b = ofZMod (divModMonic (a mod p) (b mod p)).1`:
both reductions modulo `p` (`IntToRes`), the long division (`DivModMonicRes`) and the quotient in
the API layout (`OfRes`). -/
def program : Code .standard 76 := ram[
  ⟪IntToRes.call h62 pa la pp beta half frontier ra⟫;
  ⟪IntToRes.call h62 pb lb pp beta half frontier rb⟫;
  ⟪DivModMonicRes.call h47 ra la rb lb pp frontier rq rr⟫;
  lq ← *rq;
  ⟪OfRes.call h13 rq lq frontier res⟫ ]

/-- The instruction bound, for lists of lengths `La`, `Lb` with entries below `2 ^ Ka`,
`2 ^ Kb`. -/
def time (La Lb Ka Kb : ℕ) : ℕ :=
  IntToRes.time La Ka + IntToRes.time Lb Kb + DivModMonicRes.time La Lb + OfRes.time La + 31

/-- The cells used above the frontier. -/
def alloc (La Lb Ka Kb : ℕ) : ℕ :=
  IntToRes.alloc La Ka + IntToRes.alloc Lb Kb + DivModMonicRes.alloc La + OfRes.alloc La

/-- `time` is monotone. -/
theorem time_mono {La La' Lb Lb' Ka Ka' Kb Kb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb')
    (hKa : Ka ≤ Ka') (hKb : Kb ≤ Kb') : time La Lb Ka Kb ≤ time La' Lb' Ka' Kb' := by
  unfold time
  have := FactorGlueW.intToRes_time_mono ha hKa
  have := FactorGlueW.intToRes_time_mono hb hKb
  have := FactorGlueW.divModMonicRes_time_mono ha hb
  have := OfRes.time_mono ha
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {La La' Lb Lb' Ka Ka' Kb Kb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb')
    (hKa : Ka ≤ Ka') (hKb : Kb ≤ Kb') : alloc La Lb Ka Kb ≤ alloc La' Lb' Ka' Kb' := by
  unfold alloc OfRes.alloc
  have := FactorGlueW.intToRes_alloc_mono ha hKa
  have := FactorGlueW.intToRes_alloc_mono hb hKb
  have := FactorGlueW.divModMonicRes_alloc_mono ha
  omega

/-- **The Hensel cofactor on the word RAM.** For integer views `a` at `pa` and `b` at `pb` below
the frontier `f`, with their lengths in `la`, `lb` and entries below `2 ^ Ka`, `2 ^ Kb` in absolute
value, the modulus `1 < p < radix w` in `pp`, the radix in `beta` and `w / 2` in `half`, the
program writes `henselCofactor p a b` (`IntListAt`) at the address left in `res` (at least `f`),
below the new frontier, within `time |a| |b| Ka Kb` instructions and `alloc |a| |b| Ka Kb` cells.
Memory below `f` and the input registers are unchanged. No hypothesis on `b` is needed: the long
division computes its Level-F function on every input. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 76)
    {a b : List ℤ} {f Ka Kb : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpp : x.regs pp = p) (ha : IntView w x.mem (x.regs pa) a f)
    (hla : x.regs la = a.length) (hb : IntView w x.mem (x.regs pb) b f)
    (hlb : x.regs lb = b.length) (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc a.length b.length Ka Kb)) :
    ∃ y, ExecWithin w program x y (time a.length b.length Ka Kb) ∧
      IntListAt w y.mem (y.regs res) (henselCofactor p a b) (y.regs frontier) ∧
      f ≤ y.regs res ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc a.length b.length Ka Kb ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pp = p ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hallocv : alloc a.length b.length Ka Kb = IntToRes.alloc a.length Ka +
      IntToRes.alloc b.length Kb + DivModMonicRes.alloc a.length + OfRes.alloc a.length := rfl
  have hIa : a.length + 4 ≤ IntToRes.alloc a.length Ka := by unfold IntToRes.alloc; omega
  have hIb : b.length + 4 ≤ IntToRes.alloc b.length Kb := by unfold IntToRes.alloc; omega
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (IntToRes.call_exec h62 (nb62 la) (nb62 pp) (nb62 beta) (nb62 half)
    (nb62 frontier) (nb62 ra) (by decide) hp x (l := a) (f := f) (K := Ka) hbeta hhalf hf hpp ha
    hla hKa (hfit.of_le (by omega)))
    with x₁ ⟨h₁r, h₁list, h₁F, h₁m, h₁o⟩
  have g₁ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ ra → r ≠ frontier → x₁.regs r = x.regs r :=
    fun r hr b₁ b₂ => h₁o r (nb62 r hr) b₁ b₂
  refine WP.seq ?_
  wram_call (IntToRes.call_exec h62 (nb62 lb) (nb62 pp) (nb62 beta) (nb62 half)
    (nb62 frontier) (nb62 rb) (by decide) hp x₁ (l := b) (f := f + a.length + 1) (K := Kb)
    (by rw [g₁ beta (by decide) (by decide) (by decide), hbeta])
    (by rw [g₁ half (by decide) (by decide) (by decide), hhalf]) h₁F
    (by rw [g₁ pp (by decide) (by decide) (by decide), hpp])
    (by rw [g₁ pb (by decide) (by decide) (by decide)]; exact (hb.mono_mem h₁m).mono (by omega))
    (by rw [g₁ lb (by decide) (by decide) (by decide), hlb]) hKb (hfit.of_le (by omega)))
    with x₂ ⟨h₂r, h₂list, h₂F, h₂m, h₂o⟩
  have g₂ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ rb → r ≠ frontier → x₂.regs r = x₁.regs r :=
    fun r hr b₁ b₂ => h₂o r (nb62 r hr) b₁ b₂
  refine WP.seq ?_
  wram_call (DivModMonicRes.call_exec h47 (nb47 la) (nb47 rb) (nb47 lb) (nb47 pp)
    (nb47 frontier) (nb47 rq) (nb47 rr) (by decide) (by decide) (by decide) hp hp1 x₂
    (a := toZMod p a) (b := toZMod p b) (f := f + a.length + 1 + b.length + 1) h₂F
    (by rw [g₂ pp (by decide) (by decide) (by decide), g₁ pp (by decide) (by decide) (by decide),
      hpp])
    (by rw [g₂ ra (by decide) (by decide) (by decide), h₁r]
        exact (h₁list.mono_mem h₂m).toView.mono (by omega))
    (by rw [g₂ la (by decide) (by decide) (by decide), g₁ la (by decide) (by decide) (by decide),
      hla, length_toZMod])
    (by rw [h₂r]; exact h₂list.toView)
    (by rw [g₂ lb (by decide) (by decide) (by decide), g₁ lb (by decide) (by decide) (by decide),
      hlb, length_toZMod])
    (hfit.of_le (by rw [length_toZMod]; omega)))
    with x₃ ⟨h₃q, h₃Q, -, -, h₃F, h₃m, h₃o⟩
  have g₃ : ∀ r : Fin 76, 62 ≤ r.val → r ≠ rq → r ≠ rr → r ≠ frontier → x₃.regs r = x₂.regs r :=
    fun r hr b₁ b₂ b₃ => h₃o r (nb47 r hr) b₁ b₂ b₃
  obtain ⟨Q, hQv⟩ : ∃ Q, x₃.regs rq = Q := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃v⟩ : ∃ F, x₃.regs frontier = F := ⟨_, rfl⟩
  rw [hQv, hF₃v] at h₃Q
  rw [hQv] at h₃q
  rw [hF₃v, length_toZMod] at h₃F
  have hqlen : (divModMonic (toZMod p a) (toZMod p b)).1.length ≤ a.length :=
    (length_divModMonic_fst_le _ _).trans (by rw [length_toZMod]; omega)
  have hOt := OfRes.time_mono hqlen
  have hOa : OfRes.alloc (divModMonic (toZMod p a) (toZMod p b)).1.length ≤
      OfRes.alloc a.length := by unfold OfRes.alloc; omega
  have hQF := h₃Q.1
  wram_exec [hQv, h₃Q.2.1]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = x₃.mem := by subst hx₄; rfl
  have g₄ : ∀ r : Fin 76, r ≠ lq → x₄.regs r = x₃.regs r := by
    intro r b₁; subst hx₄; wram_simp
  wram_call (OfRes.call_exec h13 (nb13 lq) (nb13 frontier) (nb13 res) (by decide) hp x₄
    (l := (divModMonic (toZMod p a) (toZMod p b)).1) (f := F₃)
    (by rw [g₄ frontier (by decide), hF₃v])
    (by rw [g₄ rq (by decide), hQv, em₄]; exact h₃Q.toView)
    (by subst hx₄; wram_simp)
    (hfit.of_le (by omega)))
    with y ⟨hyres, hylist, -, hyF, hym, hyo⟩
  have hthru : ∀ r : Fin 76, 62 ≤ r.val → r.val < 69 → y.regs r = x.regs r := by
    intro r hr h2
    have b₁ : r ≠ res := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₃ : r ≠ lq := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₄ : r ≠ rq := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₅ : r ≠ rr := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₆ : r ≠ rb := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₇ : r ≠ ra := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [hyo r (nb13 r hr) b₁ b₂, g₄ r b₃, g₃ r hr b₄ b₅ b₂, g₂ r hr b₆ b₂, g₁ r hr b₇ b₂]
  refine ⟨?_, by rw [hyres, hyF]; exact hylist, by rw [hyres]; omega, by rw [hyF]; omega,
    by rw [hyF]; omega,
    fun c hc => by rw [hym c (by omega), em₄, h₃m c (by omega), h₂m c (by omega), h₁m c hc],
    hthru pa (by decide) (by decide), by rw [hthru la (by decide) (by decide), hla],
    hthru pb (by decide) (by decide), by rw [hthru lb (by decide) (by decide), hlb],
    by rw [hthru pp (by decide) (by decide), hpp],
    by rw [hthru beta (by decide) (by decide), hbeta],
    by rw [hthru half (by decide) (by decide), hhalf]⟩
  unfold time
  simp only [length_toZMod]
  omega

/-- `HenselCofactorW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 76 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data r) {a b : List ℤ} {f Ka Kb : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p)
    (ha : IntView w x.mem (x.regs (g pa)) a f) (hla : x.regs (g la) = a.length)
    (hb : IntView w x.mem (x.regs (g pb)) b f) (hlb : x.regs (g lb) = b.length)
    (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc a.length b.length Ka Kb)) :
    ∃ y, ExecWithin w (program.rename g) x y (time a.length b.length Ka Kb) ∧
      IntListAt w y.mem (y.regs (g res)) (henselCofactor p a b) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc a.length b.length Ka Kb ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = a.length ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g lb) = b.length ∧ y.regs (g pp) = p ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hp hp1 (x.comap g) hbeta hhalf hf hpp ha hla hb hlb hKa hKb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

/-- Call `HenselCofactorW.program` in the bank `0, …, 75` of a file of `n ≥ 76` registers: copy
the arguments from `rpa, rla, rpb, rlb, rp, rbeta, rhalf, rfr`, run, copy the result to `rres` and
the new frontier to `rfr`. -/
def call {n : ℕ} (h : 76 ≤ n) (rpa rla rpb rlb rp rbeta rhalf rfr rres : Fin n) :
    Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bp := g pp
  let bbeta := g beta; let bhalf := g half; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bp ← rp; bbeta ← rbeta; bhalf ← rhalf;
    bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the Hensel cofactor.** `HenselCofactorW.exec` through `call`, for caller registers
outside the bank: `henselCofactor p a b` (`IntListAt`) at the address in `rres`, the new frontier in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 76 ≤ n)
    {rpa rla rpb rlb rp rbeta rhalf rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrlb : ∀ i, natBank h i ≠ rlb) (hrp : ∀ i, natBank h i ≠ rp)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {a b : List ℤ} {f Ka Kb : ℕ}
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hf : x.regs rfr = f)
    (hpp : x.regs rp = p) (ha : IntView w x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : IntView w x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc a.length b.length Ka Kb)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rp rbeta rhalf rfr rres) x y
        (time a.length b.length Ka Kb + 10) ∧
      IntListAt w y.mem (y.regs rres) (henselCofactor p a b) (y.regs rfr) ∧
      f ≤ y.regs rres ∧ f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc a.length b.length Ka Kb ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₄ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h lb) = b.length := by subst hx₁; wram_simp [hlb]
  have e₆ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₇ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₈ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp hp1 (x₁.comap (natBank h)) (a := a) (b := b) (f := f) e₇ e₈ e₁ e₆
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₂]; exact ha) e₃
    (by show IntView w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₄]; exact hb) e₅ hKa hKb
    hfit)
    renamed (natBank_injective h)
    with y ⟨⟨hlist, hres, hF₁, hF₂, hmem, -, -, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlist, by wram_simp; exact hres, by wram_simp; exact hF₁,
    by wram_simp; exact hF₂, fun c hc => by wram_simp; rw [hmem c hc, em₁],
    fun j hj b₁ b₂ => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end HenselCofactorW

/-! ### The divisibility test of (3.5) -/

namespace DvdMonicTestW

/-- Input: the modular factor `q` in the API layout (`ZModListAt`; preserved). -/
abbrev pq : Fin 77 := 62
/-- Input: the integer view `a` (preserved). -/
abbrev pa : Fin 77 := 63
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 77 := 64
/-- Input: the modulus `p` (preserved). -/
abbrev pp : Fin 77 := 65
/-- The radix (preserved). -/
abbrev beta : Fin 77 := 66
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 77 := 67
/-- The frontier (restored at the end). -/
abbrev frontier : Fin 77 := 68
/-- Output: `1` if `q` divides `a mod p` (`dvdMonicTest`), else `0`. -/
abbrev res : Fin 77 := 69
/-- The frontier at the start. -/
abbrev f0 : Fin 77 := 70
/-- The residue list `q`. -/
abbrev rq : Fin 77 := 71
/-- Its length. -/
abbrev lq : Fin 77 := 72
/-- The residue list `toZMod p a`. -/
abbrev ra : Fin 77 := 73
/-- The remainder `modMonic (toZMod p a) q`. -/
abbrev rm : Fin 77 := 74
/-- Its length. -/
abbrev lm : Fin 77 := 75
/-- Constant one. -/
abbrev one : Fin 77 := 76

/-- The bank of `ZModToRes`. -/
theorem h11 : 11 ≤ 77 := by norm_num
/-- The bank of `IntToRes` and of `ModMonicRes`. -/
theorem h62 : 62 ≤ 77 := by norm_num

/-- A register outside the bank of `ZModToRes`. -/
theorem nb11 (j : Fin 77) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i
/-- A register outside the bank of `IntToRes` and of `ModMonicRes`. -/
theorem nb62 (j : Fin 77) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 hj i

/-- **The divisibility test** `dvdMonicTest q (a mod p) = (modMonic (a mod p) q).isEmpty`: `q` and
`a mod p` as residue lists (`ZModToRes`, `IntToRes`), the remainder (`ModMonicRes`), and
`1 − |remainder|`; the frontier is restored, all memory used being scratch. -/
def program : Code .standard 77 := ram[
  f0 ← frontier;
  ⟪ZModToRes.call h11 pq frontier rq⟫;
  lq ← *rq;
  ⟪IntToRes.call h62 pa la pp beta half frontier ra⟫;
  ⟪ModMonicRes.call h62 ra la rq lq pp frontier rm⟫;
  lm ← *rm; one ← #1; res ← one - lm;
  frontier ← f0 ]

/-- The instruction bound, for `|a| = La` with entries below `2 ^ K` and `|q| = Lq`. -/
def time (La Lq K : ℕ) : ℕ :=
  ZModToRes.time Lq + IntToRes.time La K + ModMonicRes.time La Lq + 26

/-- The cells used above the frontier (all scratch). -/
def alloc (La Lq K : ℕ) : ℕ := Lq + 1 + IntToRes.alloc La K + ModMonicRes.alloc La

/-- `time` is monotone. -/
theorem time_mono {La La' Lq Lq' K K' : ℕ} (ha : La ≤ La') (hq : Lq ≤ Lq') (hK : K ≤ K') :
    time La Lq K ≤ time La' Lq' K' := by
  unfold time ZModToRes.time
  have := FactorGlueW.intToRes_time_mono ha hK
  have := ModMonicRes.time_mono ha hq
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {La La' Lq Lq' K K' : ℕ} (ha : La ≤ La') (hq : Lq ≤ Lq') (hK : K ≤ K') :
    alloc La Lq K ≤ alloc La' Lq' K' := by
  unfold alloc
  have := FactorGlueW.intToRes_alloc_mono ha hK
  have := ModMonicRes.alloc_mono ha
  omega

/-- `1 − |l|` is the indicator of the empty list. -/
theorem one_sub_length_eq {α : Type*} (l : List α) :
    1 - l.length = if l.isEmpty = true then 1 else 0 := by
  cases l <;> simp

/-- **The divisibility test of (3.5) on the word RAM.** For a list `q` over `ZMod p` in the API
layout (`ZModListAt`) at `pq` and an integer view `a` at `pa`, both below the frontier `f`, with
the length of `a` in `la` and its entries below `2 ^ K` in absolute value, the modulus
`1 < p < radix w` in `pp`, the radix in `beta` and `w / 2` in `half`, the program leaves in `res`
the value `1` if `dvdMonicTest q (toZMod p a) = true` and `0` otherwise, within
`time |a| |q| K` instructions, using the cells below `f + alloc |a| |q| K` as scratch. The frontier
is restored to `f`; memory below `f` and the input registers are unchanged. No hypothesis on `q`
is needed. -/
theorem exec {w p : ℕ} [NeZero p] (hp : p < radix w) (hp1 : 1 < p) (x : Data 77)
    {q : List (ZMod p)} {a : List ℤ} {f K : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hq : ZModListAt w x.mem (x.regs pq) q f) (ha : IntView w x.mem (x.regs pa) a f)
    (hla : x.regs la = a.length) (hK : IntListBound a K)
    (hfit : Fits w (f + alloc a.length q.length K)) :
    ∃ y, ExecWithin w program x y (time a.length q.length K) ∧
      y.regs res = (if dvdMonicTest q (toZMod p a) = true then 1 else 0) ∧
      y.regs frontier = f ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pq = x.regs pq ∧ y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pp = p ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hallocv : alloc a.length q.length K =
      q.length + 1 + IntToRes.alloc a.length K + ModMonicRes.alloc a.length := rfl
  have hIa : a.length + 4 ≤ IntToRes.alloc a.length K := by unfold IntToRes.alloc; omega
  unfold program
  refine WP.exists_execWithin ?_
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 77, r ≠ f0 → x₁.regs r = x.regs r := by
    intro r b₁; subst hx₁; wram_simp
  have e₁ : x₁.regs f0 = f := by subst hx₁; wram_simp [hf]
  wram_call (ZModToRes.call_exec h11 (nb11 frontier) (nb11 rq) (by decide) hp x₁ (l := q)
    (f := f) (by rw [g₁ frontier (by decide), hf]) (by rw [g₁ pq (by decide), em₁]; exact hq)
    (hfit.of_le (by omega)))
    with x₂ ⟨h₂r, h₂list, h₂F, h₂m, h₂o⟩
  have g₂ : ∀ r : Fin 77, 62 ≤ r.val → r ≠ rq → r ≠ frontier → x₂.regs r = x₁.regs r :=
    fun r hr b₁ b₂ => h₂o r (nb11 r hr) b₁ b₂
  wram_exec [h₂r, h₂list.2.1]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin 77, r ≠ lq → x₃.regs r = x₂.regs r := by
    intro r b₁; subst hx₃; wram_simp
  have e₃ : x₃.regs lq = q.length := by subst hx₃; wram_simp
  have k₃ : ∀ r : Fin 77, 62 ≤ r.val → r.val < 68 → x₃.regs r = x.regs r := by
    intro r hr h2
    have b₁ : r ≠ lq := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ rq := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₃ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₄ : r ≠ f0 := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [g₃ r b₁, g₂ r hr b₂ b₃, g₁ r b₄]
  wram_call (IntToRes.call_exec h62 (nb62 la) (nb62 pp) (nb62 beta) (nb62 half)
    (nb62 frontier) (nb62 ra) (by decide) hp x₃ (l := a) (f := f + q.length + 1) (K := K)
    (by rw [k₃ beta (by decide) (by decide), hbeta])
    (by rw [k₃ half (by decide) (by decide), hhalf])
    (by rw [g₃ frontier (by decide), h₂F])
    (by rw [k₃ pp (by decide) (by decide), hpp])
    (by rw [k₃ pa (by decide) (by decide), em₃]
        exact (ha.mono_mem fun c hc => by rw [h₂m c hc, em₁]).mono (by omega))
    (by rw [k₃ la (by decide) (by decide), hla])
    hK (hfit.of_le (by omega)))
    with x₄ ⟨h₄r, h₄list, h₄F, h₄m, h₄o⟩
  have g₄ : ∀ r : Fin 77, 62 ≤ r.val → r ≠ ra → r ≠ frontier → x₄.regs r = x₃.regs r :=
    fun r hr b₁ b₂ => h₄o r (nb62 r hr) b₁ b₂
  have k₄ : ∀ r : Fin 77, 62 ≤ r.val → r.val < 68 → x₄.regs r = x.regs r := by
    intro r hr h2
    have b₁ : r ≠ ra := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [g₄ r hr b₁ b₂, k₃ r hr h2]
  refine WP.seq ?_
  wram_call (ModMonicRes.call_exec h62 (nb62 la) (nb62 rq) (nb62 lq) (nb62 pp) (nb62 frontier)
    (nb62 rm) (by decide) hp hp1 x₄ (a := toZMod p a) (b := q)
    (f := f + q.length + 1 + a.length + 1) h₄F
    (by rw [k₄ pp (by decide) (by decide), hpp])
    (by rw [h₄r]; exact h₄list.toView)
    (by rw [k₄ la (by decide) (by decide), hla, length_toZMod])
    (by rw [g₄ rq (by decide) (by decide) (by decide), g₃ rq (by decide), h₂r]
        exact (h₂list.mono_mem fun c hc => by rw [h₄m c hc, em₃]).toView.mono (by omega))
    (by rw [g₄ lq (by decide) (by decide) (by decide), e₃])
    (hfit.of_le (by rw [length_toZMod]; omega)))
    with x₅ ⟨-, h₅list, h₅F, h₅m, h₅o⟩
  have g₅ : ∀ r : Fin 77, 62 ≤ r.val → r ≠ rm → r ≠ frontier → x₅.regs r = x₄.regs r :=
    fun r hr b₁ b₂ => h₅o r (nb62 r hr) b₁ b₂
  have k₅ : ∀ r : Fin 77, 62 ≤ r.val → r.val < 68 → x₅.regs r = x.regs r := by
    intro r hr h2
    have b₁ : r ≠ rm := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    have b₂ : r ≠ frontier := fun h => by rw [h] at h2; exact absurd h2 (by decide)
    rw [g₅ r hr b₁ b₂, k₄ r hr h2]
  have e₅ : x₅.regs f0 = f := by
    rw [g₅ f0 (by decide) (by decide) (by decide), g₄ f0 (by decide) (by decide) (by decide),
      g₃ f0 (by decide), g₂ f0 (by decide) (by decide) (by decide), e₁]
  obtain ⟨M, hMv⟩ : ∃ M, x₅.regs rm = M := ⟨_, rfl⟩
  rw [hMv] at h₅list
  have htest : 1 - (modMonic (toZMod p a) q).length =
      if dvdMonicTest q (toZMod p a) = true then 1 else 0 :=
    one_sub_length_eq (modMonic (toZMod p a) q)
  wram_exec [hMv, h₅list.2.1, e₅]
  refine ⟨?_, by wram_simp; exact htest, by wram_simp, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time
    simp only [length_toZMod]
    omega
  · wram_simp
    rw [h₅m c (by omega), h₄m c (by omega), em₃, h₂m c hc, em₁]
  · wram_simp
    exact k₅ pq (by decide) (by decide)
  · wram_simp
    exact k₅ pa (by decide) (by decide)
  · wram_simp
    rw [k₅ la (by decide) (by decide), hla]
  · wram_simp
    rw [k₅ pp (by decide) (by decide), hpp]
  · wram_simp
    rw [k₅ beta (by decide) (by decide), hbeta]
  · wram_simp
    rw [k₅ half (by decide) (by decide), hhalf]

/-- `DvdMonicTestW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [NeZero p] (g : Fin 77 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data r) {q : List (ZMod p)} {a : List ℤ} {f K : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p)
    (hq : ZModListAt w x.mem (x.regs (g pq)) q f) (ha : IntView w x.mem (x.regs (g pa)) a f)
    (hla : x.regs (g la) = a.length) (hK : IntListBound a K)
    (hfit : Fits w (f + alloc a.length q.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time a.length q.length K) ∧
      y.regs (g res) = (if dvdMonicTest q (toZMod p a) = true then 1 else 0) ∧
      y.regs (g frontier) = f ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pq) = x.regs (g pq) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g la) = a.length ∧ y.regs (g pp) = p ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp hp1 (x.comap g) hbeta hhalf hf hpp hq ha hla hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `DvdMonicTestW.program` in the bank `0, …, 76` of a file of `n ≥ 77` registers: copy the
arguments from `rpq, rpa, rla, rp, rbeta, rhalf, rfr`, run, copy the result to `rres`. The
program restores the frontier, so `rfr` is not written. -/
def call {n : ℕ} (h : 77 ≤ n) (rpq rpa rla rp rbeta rhalf rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpq := g pq; let bpa := g pa; let bla := g la; let bp := g pp; let bbeta := g beta
  let bhalf := g half; let bfr := g frontier; let bres := g res
  ram[ bpq ← rpq; bpa ← rpa; bla ← rla; bp ← rp; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres ]

/-- **Calling the divisibility test.** `DvdMonicTestW.exec` through `call`, for caller registers
outside the bank: `1` in `rres` if `dvdMonicTest q (toZMod p a) = true` and `0` otherwise; the
frontier `rfr` and every register outside the bank other than `rres` are unchanged. -/
theorem call_exec {n w p : ℕ} [NeZero p] (h : 77 ≤ n) {rpq rpa rla rp rbeta rhalf rfr rres : Fin n}
    (hrpa : ∀ i, natBank h i ≠ rpa) (hrla : ∀ i, natBank h i ≠ rla)
    (hrp : ∀ i, natBank h i ≠ rp) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr) (hrf : rres ≠ rfr)
    (hp : p < radix w) (hp1 : 1 < p) (x : Data n) {q : List (ZMod p)} {a : List ℤ} {f K : ℕ}
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hf : x.regs rfr = f)
    (hpp : x.regs rp = p) (hq : ZModListAt w x.mem (x.regs rpq) q f)
    (ha : IntView w x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hK : IntListBound a K) (hfit : Fits w (f + alloc a.length q.length K)) :
    ∃ y, ExecWithin w (call h rpq rpa rla rp rbeta rhalf rfr rres) x y
        (time a.length q.length K + 8) ∧
      y.regs rres = (if dvdMonicTest q (toZMod p a) = true then 1 else 0) ∧
      y.regs rfr = f ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pq) = x.regs rpq := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₅ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₆ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₇ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp hp1 (x₁.comap (natBank h)) (q := q) (a := a) (f := f) e₆ e₇ e₁ e₅
    (by show ZModListAt w x₁.mem (x₁.regs (natBank h pq)) q f; rw [em₁, e₂]; exact hq)
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₃]; exact ha) e₄ hK hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, -, hmem, -, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, ?_, fun c hc => by wram_simp; rw [hmem c hc, em₁],
    fun j hj b₁ => ?_⟩
  · wram_simp
    rw [hout rfr hrfr, ex rfr hrfr, hf]
  · wram_simp
    rw [hout j hj, ex j hj]

end DvdMonicTestW

end ShortestVectorLIP.WordRAM
