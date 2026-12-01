import ShortestVectorLIP.WordRAM.Factoring.BerlekampW7
import ShortestVectorLIP.WordRAM.Factoring.PolyW5

/-!
# Berlekamp's algorithm on the word RAM, VIII: one split

This file continues `BerlekampW7.lean` with one split of the splitting phase of Berlekamp's
algorithm ([LLL82, §3], `Factoring/Berlekamp.lean`): `berlekampSplitOne u g` is
`[d, g / d]` for `d = gcd(g, u)` (`gcdF`) when `0 < deg d < deg g`, and `[g]` otherwise.

`BerlekampSplitOneW.program` computes `d` (`GcdFRes.call`), the degrees of `d` and `g`
(`TrimRes.call`), and, when the gcd is a proper factor, the quotient (`DivModFRes.call`). It
returns the number of pieces in `rc` and their addresses in `o1`, `o2`: for `[g]` the address of
`g` itself (the factor is reused), for `[d, g / d]` the new lists at the frontier. For `g`, `u` of
at most `L = max |g| |u|` entries the split costs at most
`time |g| |u| p = GcdFRes.time |g| |u| p + 2 TrimRes.time L + DivModFRes.time L L p + 40`
instructions and `alloc |g| |u| = GcdFRes.alloc |g| |u| + DivModFRes.alloc L L` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampSplitOneW

/-- Input: the factor `g` (a view; preserved). -/
abbrev pg : Fin 105 := 87
/-- Input: the length of `g` (preserved). -/
abbrev lg : Fin 105 := 88
/-- Input: the splitting polynomial `u` (a view; preserved). -/
abbrev pu : Fin 105 := 89
/-- Input: the length of `u` (preserved). -/
abbrev lu : Fin 105 := 90
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 105 := 91
/-- The frontier. -/
abbrev frontier : Fin 105 := 92
/-- Output: the number of pieces (`1` or `2`). -/
abbrev rc : Fin 105 := 93
/-- Output: the address of the first piece. -/
abbrev o1 : Fin 105 := 94
/-- Output: the address of the second piece (if any). -/
abbrev o2 : Fin 105 := 95
/-- Constant one. -/
abbrev one : Fin 105 := 96
/-- The address of `d = gcd(g, u)`. -/
abbrev pd : Fin 105 := 97
/-- The length of `d`. -/
abbrev ld : Fin 105 := 98
/-- The degree of `d`. -/
abbrev dd : Fin 105 := 99
/-- The degree of `g`. -/
abbrev dg : Fin 105 := 100
/-- Scratch: a trimmed length. -/
abbrev t1 : Fin 105 := 101
/-- Scratch: a leading coefficient. -/
abbrev t2 : Fin 105 := 102
/-- The address of the remainder of `g` by `d` (unused). -/
abbrev pr : Fin 105 := 103
/-- Unused. -/
abbrev spare : Fin 105 := 104

/-- The bank of `GcdFRes`. -/
theorem h87 : 87 ≤ 105 := by norm_num
/-- The bank of `DivModFRes`. -/
theorem h65 : 65 ≤ 105 := by norm_num
/-- The bank of `TrimRes`. -/
theorem h11 : 11 ≤ 105 := by norm_num

/-- A register outside the bank of `GcdFRes`. -/
theorem nb87 (j : Fin 105) (hj : 87 ≤ j.val := by decide) : ∀ i, natBank h87 i ≠ j :=
  fun i => natBank_ne h87 hj i

/-- A register outside the bank of `DivModFRes`. -/
theorem nb65 (j : Fin 105) (hj : 87 ≤ j.val := by decide) : ∀ i, natBank h65 i ≠ j :=
  fun i => natBank_ne h65 (by omega) i

/-- A register outside the bank of `TrimRes`. -/
theorem nb11 (j : Fin 105) (hj : 87 ≤ j.val := by decide) : ∀ i, natBank h11 i ≠ j :=
  fun i => natBank_ne h11 (by omega) i

/-- No split: the single piece `g`. -/
def keep : Code .standard 105 := ram[ rc ← #1; o1 ← pg ]

/-- A split: the quotient `g / d`, and the pieces `d`, `g / d`. -/
def split : Code .standard 105 := ram[
  ⟪DivModFRes.call h65 pg lg pd ld pp frontier o2 pr⟫;
  rc ← #2; o1 ← pd ]

/-- **One split** `berlekampSplitOne u g`: the gcd `d`, the degrees of `d` and `g`, and the
indicator `[0 < deg d] · [deg d < deg g]` of a proper factor. -/
def program : Code .standard 105 := ram[
  one ← #1;
  ⟪GcdFRes.call h87 pg lg pu lu pp frontier pd⟫;
  ld ← *pd;
  ⟪TrimRes.call h11 pd ld t1 t2 dd⟫;
  ⟪TrimRes.call h11 pg lg t1 t2 dg⟫;
  t1 ← one - dd; t1 ← one - t1; t2 ← dd + one; t2 ← t2 - dg; t2 ← one - t2; t1 ← t1 * t2;
  if t1 = one then [ ⟪split⟫ ] else [ ⟪keep⟫ ] ]

/-- The indicator of a proper factor: `[0 < a] · [a < b]`. -/
theorem split_ind (a b : ℕ) :
    (1 - (1 - a)) * (1 - (a + 1 - b)) = if 0 < a ∧ a < b then 1 else 0 := by
  by_cases h0 : a = 0
  · subst h0
    simp
  · by_cases h1 : a < b
    · rw [ite_eq_left ⟨Nat.pos_of_ne_zero h0, h1⟩, show 1 - (1 - a) = 1 by omega,
        show 1 - (a + 1 - b) = 1 by omega]
    · rw [ite_eq_right (fun h => h1 h.2), show 1 - (a + 1 - b) = 0 by omega, mul_zero]

/-- The instruction bound for `g`, `u` of lengths `Lg`, `Lu` and the prime `p`. -/
def time (Lg Lu p : ℕ) : ℕ :=
  GcdFRes.time Lg Lu p + 2 * TrimRes.time (max Lg Lu) +
    DivModFRes.time (max Lg Lu) (max Lg Lu) p + 40

/-- The cells allocated. -/
def alloc (Lg Lu : ℕ) : ℕ := GcdFRes.alloc Lg Lu + DivModFRes.alloc (max Lg Lu) (max Lg Lu)

/-- **No split.** -/
theorem keep_exec {w : ℕ} (y : Data 105) (hw : Fits w 1) :
    ∃ z, ExecWithin w keep y z 2 ∧ z.regs rc = 1 ∧ z.regs o1 = y.regs pg ∧ z.mem = y.mem ∧
      ∀ r : Fin 105, r ≠ rc → r ≠ o1 → z.regs r = y.regs r := by
  unfold keep
  wram_exec
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r h1 h2 => by wram_simp⟩

/-- **A split**: the quotient `g / d` at the frontier. -/
theorem split_exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (y : Data 105)
    {g d : List (ZMod p)} {f : ℕ} (hf : y.regs frontier = f) (hpp : y.regs pp = p)
    (hg : ResView y.mem (y.regs pg) g f) (hlg : y.regs lg = g.length)
    (hd : ResView y.mem (y.regs pd) d f) (hld : y.regs ld = d.length)
    (hfit : Fits w (f + DivModFRes.alloc g.length d.length)) :
    ∃ z, ExecWithin w split y z (DivModFRes.time g.length d.length p + 11) ∧ z.regs rc = 2 ∧
      z.regs o1 = y.regs pd ∧ f ≤ z.regs o2 ∧
      ResListAt z.mem (z.regs o2) (divModF g d).1 (z.regs frontier) ∧
      z.regs frontier ≤ f + DivModFRes.alloc g.length d.length ∧ (∀ a < f, z.mem a = y.mem a) ∧
      ∀ r : Fin 105, 87 ≤ r.val → r ≠ rc → r ≠ o1 → r ≠ o2 → r ≠ pr → r ≠ frontier →
        z.regs r = y.regs r := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h2 : Fits w 2 := (radix_fits hw).of_le (by
    have := (Fact.out : p.Prime).two_le
    omega)
  unfold split
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (DivModFRes.call_exec h65 (nb65 lg) (nb65 pd) (nb65 ld) (nb65 pp) (nb65 frontier)
    (nb65 o2) (nb65 pr) (by decide) (by decide) (by decide) hp y hf hpp hg hlg hd hld hfit)
    with y₁ ⟨h₁q, h₁Q, -, -, h₁F, h₁m, h₁r⟩
  wram_exec
  refine ⟨by wram_simp, ?_, by wram_simp; exact h₁q, by wram_simp; exact h₁Q,
    by wram_simp; exact h₁F, fun a ha => by wram_simp; exact h₁m a ha,
    fun r hr b₁ b₂ b₃ b₄ b₅ => ?_⟩
  · wram_simp
    exact h₁r pd (nb65 pd) (by decide) (by decide) (by decide)
  · wram_simp
    exact h₁r r (fun i => natBank_ne h65 (by omega) i) b₃ b₄ b₅

set_option maxHeartbeats 1000000 in
/-- **One split on the word RAM.** For views of `g` at `pg` and `u` at `pu` below the frontier
`f`, with their lengths in `lg`, `lu`, and a prime `p < radix w` in `pp`, the program computes
`berlekampSplitOne u g`: either it is `[g]`, `rc = 1` and `o1` is the address of `g`; or it is
`[d, g / d]` for `d = gcdF g u`, `rc = 2` and `o1`, `o2` hold the addresses (at least `f`) of the
two new lists. The frontier moves by at most `alloc |g| |u|`, within `time |g| |u| p`
instructions; memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 105)
    {g u : List (ZMod p)} {f : ℕ} (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hg : ResView x.mem (x.regs pg) g f) (hlg : x.regs lg = g.length)
    (hu : ResView x.mem (x.regs pu) u f) (hlu : x.regs lu = u.length)
    (hfit : Fits w (f + alloc g.length u.length)) :
    ∃ y, ExecWithin w program x y (time g.length u.length p) ∧
      ((berlekampSplitOne u g = [g] ∧ y.regs rc = 1 ∧ y.regs o1 = x.regs pg) ∨
        (berlekampSplitOne u g = [gcdF g u, (divModF g (gcdF g u)).1] ∧ y.regs rc = 2 ∧
          f ≤ y.regs o1 ∧ ResListAt y.mem (y.regs o1) (gcdF g u) (y.regs frontier) ∧
          f ≤ y.regs o2 ∧
          ResListAt y.mem (y.regs o2) (divModF g (gcdF g u)).1 (y.regs frontier))) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc g.length u.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pg = x.regs pg ∧ y.regs lg = g.length ∧
      y.regs pu = x.regs pu ∧ y.regs lu = u.length ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨G, hG⟩ : ∃ P, x.regs pg = P := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ P, x.regs pu = P := ⟨_, rfl⟩
  rw [hG] at hg ⊢
  rw [hU] at hu ⊢
  have hdlen : (gcdF g u).length ≤ max g.length u.length := length_gcdF_le g u
  have hallocv : alloc g.length u.length = GcdFRes.alloc g.length u.length +
      DivModFRes.alloc (max g.length u.length) (max g.length u.length) := rfl
  have hDa := DivModFRes.alloc_mono (le_max_left g.length u.length) hdlen
  have hDt := DivModFRes.time_mono (p := p) (le_max_left g.length u.length) hdlen
  have hTd : TrimRes.time (gcdF g u).length ≤ TrimRes.time (max g.length u.length) := by
    unfold TrimRes.time
    omega
  have hTg : TrimRes.time g.length ≤ TrimRes.time (max g.length u.length) := by
    unfold TrimRes.time
    have := le_max_left g.length u.length
    omega
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (GcdFRes.call_exec h87 (nb87 lg) (nb87 pu) (nb87 lu) (nb87 pp) (nb87 frontier)
    (nb87 pd) (by decide) hp x₁ (a := g) (b := u) (f := f) (by subst hx₁; wram_simp [hf])
    (by subst hx₁; wram_simp [hpp]) (by rw [em₁]; subst hx₁; wram_simp [hG]; exact hg)
    (by subst hx₁; wram_simp [hlg]) (by rw [em₁]; subst hx₁; wram_simp [hU]; exact hu)
    (by subst hx₁; wram_simp [hlu]) (hfit.of_le (by omega)))
    with x₂ ⟨h₂d, h₂list, h₂F, h₂m, h₂r⟩
  obtain ⟨PD, hPD⟩ : ∃ P, x₂.regs pd = P := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', x₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hPD, hF₂] at h₂list
  rw [hPD] at h₂d
  rw [hF₂] at h₂F
  have hPDF : PD + (gcdF g u).length < F₂ := h₂list.1
  have g₂ : ∀ r : Fin 105, 87 ≤ r.val → r ≠ pd → r ≠ frontier → x₂.regs r = x₁.regs r :=
    fun r hr b₁ b₂ => h₂r r (nb87 r hr) b₁ b₂
  have k₁ : x₁.regs pg = G ∧ x₁.regs lg = g.length ∧ x₁.regs pu = U ∧ x₁.regs lu = u.length ∧
      x₁.regs pp = p ∧ x₁.regs one = 1 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hG, hlg, hU, hlu, hpp]
  obtain ⟨k₁pg, k₁lg, k₁pu, k₁lu, k₁pp, k₁one⟩ := k₁
  have hmem₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [h₂m a ha, em₁]
  have hgF₂ : ResView x₂.mem G g F₂ := (hg.mono_mem hmem₂).mono (by omega)
  have hfF₂ : Fits w F₂ := hfit.of_le (by omega)
  wram_exec [hPD, h₂list.2.1]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  wram_call (TrimRes.call_exec h11 (nb11 ld) (nb11 t1) (nb11 t2) (by decide) (by decide)
    (by decide) hp x₃ (l := gcdF g u) (f := F₂)
    (by rw [em₃]; subst hx₃; wram_simp; rw [hPD]; exact h₂list.toView)
    (by subst hx₃; wram_simp) hfF₂)
    with x₄ ⟨-, -, h₄dd, h₄m, h₄r⟩
  refine WP.seq ?_
  wram_call (TrimRes.call_exec h11 (nb11 lg) (nb11 t1) (nb11 t2) (by decide) (by decide)
    (by decide) hp x₄ (l := g) (f := F₂)
    (by rw [h₄m, em₃, h₄r pg (nb11 pg) (by decide) (by decide) (by decide)]; subst hx₃
        wram_simp; rw [g₂ pg (by decide) (by decide) (by decide), k₁pg]; exact hgF₂)
    (by rw [h₄r lg (nb11 lg) (by decide) (by decide) (by decide)]; subst hx₃; wram_simp
        rw [g₂ lg (by decide) (by decide) (by decide), k₁lg])
    hfF₂)
    with x₅ ⟨-, -, h₅dg, h₅m, h₅r⟩
  have hthru : ∀ r : Fin 105, 87 ≤ r.val → r ≠ pd → r ≠ frontier → r ≠ ld → r ≠ t1 →
      r ≠ t2 → r ≠ dd → r ≠ dg → x₅.regs r = x₁.regs r := by
    intro r hr b₁ b₂ b₃ b₄ b₅ b₆ b₇
    rw [h₅r r (nb11 r hr) b₄ b₅ b₇, h₄r r (nb11 r hr) b₄ b₅ b₆]
    subst hx₃
    wram_simp
    rw [g₂ r hr b₁ b₂]
  have k₅ : x₅.regs one = 1 ∧ x₅.regs pp = p ∧ x₅.regs pg = G ∧ x₅.regs lg = g.length ∧
      x₅.regs pu = U ∧ x₅.regs lu = u.length ∧ x₅.regs pd = PD ∧ x₅.regs frontier = F₂ ∧
      x₅.regs dd = deg (gcdF g u) ∧ x₅.regs ld = (gcdF g u).length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hthru one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁one]
    · rw [hthru pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁pp]
    · rw [hthru pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁pg]
    · rw [hthru lg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁lg]
    · rw [hthru pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁pu]
    · rw [hthru lu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁lu]
    · rw [h₅r pd (nb11 pd) (by decide) (by decide) (by decide),
        h₄r pd (nb11 pd) (by decide) (by decide) (by decide)]
      subst hx₃
      wram_simp [hPD]
    · rw [h₅r frontier (nb11 frontier) (by decide) (by decide) (by decide),
        h₄r frontier (nb11 frontier) (by decide) (by decide) (by decide)]
      subst hx₃
      wram_simp [hF₂]
    · rw [h₅r dd (nb11 dd) (by decide) (by decide) (by decide), h₄dd]
    · rw [h₅r ld (nb11 ld) (by decide) (by decide) (by decide),
        h₄r ld (nb11 ld) (by decide) (by decide) (by decide)]
      subst hx₃
      wram_simp
  obtain ⟨k₅one, k₅pp, k₅pg, k₅lg, k₅pu, k₅lu, k₅pd, k₅F, k₅dd, k₅ld⟩ := k₅
  have em₅ : x₅.mem = x₂.mem := by rw [h₅m, h₄m, em₃]
  have hdgd : deg (gcdF g u) ≤ (gcdF g u).length := by
    have := length_trim_le (gcdF g u)
    unfold deg
    omega
  have hfd1 : Fits w (deg (gcdF g u) + 1) := hfit.of_le (by omega)
  have hind := split_ind (deg (gcdF g u)) (deg g)
  by_cases hc : 0 < deg (gcdF g u) ∧ deg (gcdF g u) < deg g
  · rw [ite_eq_left hc] at hind
    wram_exec [k₅one, k₅dd, h₅dg, hind]
    refine WP.name fun x₆ hx₆ => ?_
    have e₆ : ∀ r : Fin 105, r ≠ t1 → r ≠ t2 → x₆.regs r = x₅.regs r := by
      intro r b₁ b₂
      subst hx₆
      wram_simp
    have em₆ : x₆.mem = x₅.mem := by subst hx₆; rfl
    wram_call (split_exec hp x₆ (g := g) (d := gcdF g u) (f := F₂)
      (by rw [e₆ frontier (by decide) (by decide), k₅F])
      (by rw [e₆ pp (by decide) (by decide), k₅pp])
      (by rw [e₆ pg (by decide) (by decide), k₅pg, em₆, em₅]; exact hgF₂)
      (by rw [e₆ lg (by decide) (by decide), k₅lg])
      (by rw [e₆ pd (by decide) (by decide), k₅pd, em₆, em₅]; exact h₂list.toView)
      (by rw [e₆ ld (by decide) (by decide), k₅ld]) (hfit.of_le (by omega)))
      with y ⟨hyc, hyo1, hyo2, hyq, hyF, hym, hyr⟩
    have hyF2 : F₂ < y.regs frontier := by have := hyq.1; omega
    have hsplit : berlekampSplitOne u g = [gcdF g u, (divModF g (gcdF g u)).1] := by
      unfold berlekampSplitOne
      dsimp only
      rw [ite_eq_left hc]
    have hyr' : ∀ r : Fin 105, 87 ≤ r.val → r ≠ rc → r ≠ o1 → r ≠ o2 → r ≠ pr →
        r ≠ frontier → r ≠ t1 → r ≠ t2 → y.regs r = x₅.regs r :=
      fun r hr b₁ b₂ b₃ b₄ b₅ b₆ b₇ => by rw [hyr r hr b₁ b₂ b₃ b₄ b₅, e₆ r b₆ b₇]
    refine ⟨?_, Or.inr ⟨hsplit, hyc, ?_, ?_, by omega, hyq⟩, by omega, by omega,
      fun a ha => by rw [hym a (by omega), em₆, em₅, hmem₂ a ha], ?_, ?_, ?_, ?_, ?_⟩
    · unfold time
      omega
    · rw [hyo1, e₆ pd (by decide) (by decide), k₅pd]
      exact h₂d
    · rw [hyo1, e₆ pd (by decide) (by decide), k₅pd]
      exact (h₂list.mono_mem fun a ha => by rw [hym a ha, em₆, em₅]).mono hyF2.le
    · rw [hyr' pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₅pg]
    · rw [hyr' lg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₅lg]
    · rw [hyr' pu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₅pu]
    · rw [hyr' lu (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₅lu]
    · rw [hyr' pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₅pp]
  · rw [ite_eq_right hc] at hind
    wram_exec [k₅one, k₅dd, h₅dg, hind]
    refine WP.name fun x₆ hx₆ => ?_
    have e₆ : ∀ r : Fin 105, r ≠ t1 → r ≠ t2 → x₆.regs r = x₅.regs r := by
      intro r b₁ b₂
      subst hx₆
      wram_simp
    have em₆ : x₆.mem = x₅.mem := by subst hx₆; rfl
    wram_call (keep_exec x₆ h1) with y ⟨hyc, hyo1, hym, hyr⟩
    have hkeep : berlekampSplitOne u g = [g] := by
      unfold berlekampSplitOne
      dsimp only
      rw [ite_eq_right hc]
    have hyr' : ∀ r : Fin 105, r ≠ rc → r ≠ o1 → r ≠ t1 → r ≠ t2 → y.regs r = x₅.regs r :=
      fun r b₁ b₂ b₃ b₄ => by rw [hyr r b₁ b₂, e₆ r b₃ b₄]
    have hyF : y.regs frontier = F₂ := by
      rw [hyr' frontier (by decide) (by decide) (by decide) (by decide), k₅F]
    refine ⟨?_, Or.inl ⟨hkeep, hyc, by rw [hyo1, e₆ pg (by decide) (by decide), k₅pg]⟩,
      by omega, by omega, fun a ha => by rw [hym, em₆, em₅, hmem₂ a ha], ?_, ?_, ?_, ?_, ?_⟩
    · unfold time
      omega
    · rw [hyr' pg (by decide) (by decide) (by decide) (by decide), k₅pg]
    · rw [hyr' lg (by decide) (by decide) (by decide) (by decide), k₅lg]
    · rw [hyr' pu (by decide) (by decide) (by decide) (by decide), k₅pu]
    · rw [hyr' lu (by decide) (by decide) (by decide) (by decide), k₅lu]
    · rw [hyr' pp (by decide) (by decide) (by decide) (by decide), k₅pp]

/-- Call `BerlekampSplitOneW.program` in the bank `0, …, 104` of a file of `m ≥ 105` registers:
copy the arguments from `rg, rlg, ru, rlu, rp, rfr`, run, copy the number of pieces to `rrc`,
their addresses to `ro1`, `ro2`, and the new frontier to `rfr`. -/
def call {m : ℕ} (h : 105 ≤ m) (rg rlg ru rlu rp rfr rrc ro1 ro2 : Fin m) : Code .standard m :=
  let g := natBank h
  let bg := g pg; let blg := g lg; let bu := g pu; let blu := g lu; let bp := g pp
  let bfr := g frontier; let bc := g rc; let b1 := g o1; let b2 := g o2
  ram[ bg ← rg; blg ← rlg; bu ← ru; blu ← rlu; bp ← rp; bfr ← rfr; ⟪program.rename g⟫;
    rrc ← bc; ro1 ← b1; ro2 ← b2; rfr ← bfr ]

/-- **Calling one split.** `BerlekampSplitOneW.exec` through `call`, for caller registers outside
the bank: the number of pieces in `rrc`, their addresses in `ro1`, `ro2` (for `[g]`, the address
`x.regs rg` of `g`), the new frontier in `rfr`; every register outside the bank other than `rrc`,
`ro1`, `ro2`, `rfr` is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 105 ≤ m) {rg rlg ru rlu rp rfr rrc ro1 ro2 : Fin m}
    (hrlg : ∀ i, natBank h i ≠ rlg) (hru : ∀ i, natBank h i ≠ ru)
    (hrlu : ∀ i, natBank h i ≠ rlu) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrrc : ∀ i, natBank h i ≠ rrc)
    (hro1 : ∀ i, natBank h i ≠ ro1) (hro2 : ∀ i, natBank h i ≠ ro2)
    (d₁ : rrc ≠ ro1) (d₂ : rrc ≠ ro2) (d₃ : rrc ≠ rfr) (d₄ : ro1 ≠ ro2) (d₅ : ro1 ≠ rfr)
    (d₆ : ro2 ≠ rfr)
    (hp : p < radix w) (x : Data m) {g u : List (ZMod p)} {f : ℕ} (hf : x.regs rfr = f)
    (hpp : x.regs rp = p) (hg : ResView x.mem (x.regs rg) g f) (hlg : x.regs rlg = g.length)
    (hu : ResView x.mem (x.regs ru) u f) (hlu : x.regs rlu = u.length)
    (hfit : Fits w (f + alloc g.length u.length)) :
    ∃ y, ExecWithin w (call h rg rlg ru rlu rp rfr rrc ro1 ro2) x y
        (time g.length u.length p + 10) ∧
      ((berlekampSplitOne u g = [g] ∧ y.regs rrc = 1 ∧ y.regs ro1 = x.regs rg) ∨
        (berlekampSplitOne u g = [gcdF g u, (divModF g (gcdF g u)).1] ∧ y.regs rrc = 2 ∧
          f ≤ y.regs ro1 ∧ ResListAt y.mem (y.regs ro1) (gcdF g u) (y.regs rfr) ∧
          f ≤ y.regs ro2 ∧ ResListAt y.mem (y.regs ro2) (divModF g (gcdF g u)).1 (y.regs rfr))) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc g.length u.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rrc → j ≠ ro1 → j ≠ ro2 → j ≠ rfr →
        y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pg) = x.regs rg := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h lg) = g.length := by subst hx₁; wram_simp [hlg]
  have e₃ : x₁.regs (natBank h pu) = x.regs ru := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h lu) = u.length := by subst hx₁; wram_simp [hlu]
  have e₅ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₆ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (g := g) (u := u) (f := f) e₆ e₅
    (by show ResView x₁.mem (x₁.regs (natBank h pg)) g f; rw [em₁, e₁]; exact hg) e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pu)) u f; rw [em₁, e₃]; exact hu) e₄ hfit)
    renamed (natBank_injective h) with y ⟨⟨hcase, hF1, hF2, hmem, hpg, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨?_, by wram_simp; exact hF1, by wram_simp; exact hF2,
    fun a ha => by wram_simp; rw [hmem a ha, em₁], fun j hj b₁ b₂ b₃ b₄ => ?_⟩
  · rcases hcase with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    · left
      refine ⟨h₁, by wram_simp; exact h₂, ?_⟩
      wram_simp
      rw [h₃, ← e₁]
    · right
      exact ⟨h₁, by wram_simp; exact h₂, by wram_simp; exact h₃, by wram_simp; exact h₄,
        by wram_simp; exact h₅, by wram_simp; exact h₆⟩
  · wram_simp
    rw [hout j hj, ex j hj]

end BerlekampSplitOneW

end ShortestVectorLIP.WordRAM
