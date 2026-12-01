import ShortestVectorLIP.WordRAM.Factoring.IntPolyW2
import ShortestVectorLIP.WordRAM.Bignum.Shift

/-!
# The formal derivative of an integer list on the word RAM

The first step of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, §3] uses the
derivative `f′` of the input `f ∈ ℤ[X]`: in the resultant `R(f, f′)` (`discrResAbs`) and in the gcd
`gcd(f, f′)` (`sqfDecomp`, `Factoring/Resultant.lean`). Its Level-F function is
`Factoring.derivL l = derivLAux 1 l.tail`, whose entry `j` is `l_{j+1} (j + 1)` (`getD_derivL`).
This file computes it exactly on the word RAM. No numbered statement of the paper is proved here.

## The program

`DerivW.program` (48 registers; `NatOfWord` and `IntMul` run in the bank `0, …, 35`): for an
integer list `l` (`IntListAt`) at `pa`, it writes the length `|l| − 1` and the pointer cells of the
result at the frontier `f`, and then, for every `j < |l| − 1`, the integer `j + 1` (a sign cell `0`
and the block of the word `j + 1`, `NatOfWord`) and the product `l_{j+1} (j + 1)` (`IntMul`) above
the pointer cells, and the address of the product in the cell `f + 1 + j`. Every entry is a fresh
integer above the pointer cells (`IntListAbove`), so writing a pointer cell keeps the earlier
entries.

## Costs

For entries of `l` below `2 ^ K` in absolute value, the digit counts are at most `K + 1`, and a
word `j + 1` has at most `3` digits (`digitLen_le_three`). One entry costs at most
`stepTime K = IntMul.time (K + 1) 3 + 48` instructions and `stepAlloc K = K + 11` cells; the
derivative of a list of length `L` costs at most `time L K = L (stepTime K + 2) + 12` instructions
and `alloc L K = L + 1 + L · stepAlloc K` cells. The entries of the result are below
`2 ^ (K + ⌊log₂ L⌋ + 1)` (`derivL_bound`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace DerivW

/-- Entry `j` of the derivative: `l_{j+1} (j + 1)`. -/
theorem getD_derivL (l : List ℤ) (j : ℕ) :
    (derivL l).getD j 0 = l.getD (j + 1) 0 * ((j + 1 : ℕ) : ℤ) := by
  rw [derivL, getD_derivLAux]
  cases l with
  | nil => simp
  | cons a t =>
    rw [List.tail_cons, List.getD_cons_succ, Nat.add_comm 1 j]

/-- **Sizes of the derivative**: for entries of `l` below `2 ^ K`, the entries of `derivL l` are
below `2 ^ (K + ⌊log₂ |l|⌋ + 1)`. -/
theorem derivL_bound {l : List ℤ} {K : ℕ} (hK : IntListBound l K) :
    IntListBound (derivL l) (K + (Nat.log 2 l.length + 1)) := by
  apply IntListBound.of_getD
  intro j hj
  rw [length_derivL] at hj
  rw [getD_derivL, Int.natAbs_mul, Int.natAbs_natCast, pow_add]
  have h1 : j + 1 < 2 ^ (Nat.log 2 l.length + 1) :=
    lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by norm_num) _)
  exact Nat.mul_lt_mul'' (hK.getD (j + 1)) h1

end DerivW

/-! ### The program -/

namespace DerivW

/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev oV : Fin 48 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev oBeta : Fin 48 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev oFrontier : Fin 48 := 2
/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 48 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 48 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 48 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 48 := 28
/-- The product of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 48 := 29
/-- Input: the integer list `l` (preserved). -/
abbrev pa : Fin 48 := 36
/-- The radix (preserved). -/
abbrev beta : Fin 48 := 37
/-- The frontier. -/
abbrev frontier : Fin 48 := 38
/-- Output: the address of the derivative. -/
abbrev res : Fin 48 := 39
/-- Constant one. -/
abbrev one : Fin 48 := 40
/-- Constant two. -/
abbrev two : Fin 48 := 41
/-- Constant zero. -/
abbrev zero : Fin 48 := 42
/-- The length `|l| − 1` of the derivative. -/
abbrev len : Fin 48 := 43
/-- The loop index `j`. -/
abbrev ii : Fin 48 := 44
/-- The address of the integer `j + 1`. -/
abbrev ip : Fin 48 := 45
/-- Address scratch. -/
abbrev addr : Fin 48 := 46
/-- The pointer to `l_{j+1}`. -/
abbrev u : Fin 48 := 47

/-- A register at or above `36` is not one of the bank registers below `36`. -/
theorem ne_low {q i : Fin 48} (hq : 36 ≤ q.val) (hi : i.val < 36) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- One entry: the integer `j + 1` at the frontier (a sign cell `0`, then the block of the word
`j + 1`), the product `l_{j+1} (j + 1)` after it, and its address in the cell `f + 1 + j`. -/
def body : Code .standard 48 := ram[
  ip ← frontier; *ip ← zero;
  oV ← ii + one; oBeta ← beta; oFrontier ← ip + one;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  addr ← pa + ii; addr ← addr + two; u ← *addr;
  mPa ← u; mPb ← ip; mBeta ← beta; mFrontier ← oFrontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier;
  addr ← res + ii; addr ← addr + one; *addr ← mRes;
  ii ← ii + one ]

/-- **The formal derivative** of an integer list: the length `|l| − 1` and the pointer cells at
the frontier, then one entry per index. -/
def program : Code .standard 48 := ram[
  one ← #1; two ← #2; zero ← #0;
  len ← *pa; len ← len - one;
  res ← frontier; *res ← len;
  addr ← res + len; frontier ← addr + one;
  ii ← #0;
  while ii < len do [ ⟪body⟫ ] ]

/-- The instruction bound of one entry, for entries below `2 ^ K`. -/
def stepTime (K : ℕ) : ℕ := IntMul.time (K + 1) 3 + 48

/-- The cells allocated by one entry, for entries below `2 ^ K`. -/
def stepAlloc (K : ℕ) : ℕ := K + 11

/-- The instruction bound for an input of length `L` with entries below `2 ^ K`. -/
def time (L K : ℕ) : ℕ := L * (stepTime K + 2) + 12

/-- The cells allocated for an input of length `L` with entries below `2 ^ K`: the length and
pointer cells, and the entries. -/
def alloc (L K : ℕ) : ℕ := L + 1 + L * stepAlloc K

/-- The loop invariant after `n` entries. -/
def Inv (w A L f E : ℕ) (M₀ : ℕ → ℕ) (r : List ℤ) (n : ℕ) (y : Data 48) : Prop :=
  y.regs pa = A ∧ y.regs beta = radix w ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs zero = 0 ∧ y.regs len = L ∧
    f + L + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + L + 1 + n * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = L ∧
    ∀ j < n, f + L + 1 ≤ y.mem (f + 1 + j) ∧
      IntAt w y.mem (y.mem (f + 1 + j)) (r.getD j 0) (y.regs frontier)

/-- **One entry** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {l : List ℤ} {A f K : ℕ} {M₀ : ℕ → ℕ}
    (hl : IntListAt w M₀ A l f) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) (y : Data 48)
    (hy : Inv w A (l.length - 1) f (stepAlloc K) M₀ (derivL l) (y.regs ii) y)
    (hn : y.regs ii < l.length - 1) :
    ∃ z, ExecWithin w body y z (stepTime K) ∧
      Inv w A (l.length - 1) f (stepAlloc K) M₀ (derivL l) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hbeta, hres, hone, htwo, hzero, hlen, hF₀, hFn, hM, hf, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hFn hdone ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hF₀ hFn hdone
  obtain ⟨L, hL⟩ : ∃ L, l.length = L := ⟨_, rfl⟩
  rw [hL] at hn hF₀ hFn hdone hfit ⊢
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc K = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  have hEv : E = K + 11 := by rw [← hE]; rfl
  have hAf : A + L < f := by have := hl.1; omega
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hnext : (n + 1) * E ≤ L * E := Nat.mul_le_mul_right E (by omega)
  have hstep : (n + 1) * E = n * E + E := by ring
  have hFE : F + E ≤ f + (L + 1 + L * E) := by omega
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  have hfF : Fits w (F + 1) := hfit.of_le (by omega)
  -- the pointer to `l_{n+1}`
  have hn1 : n + 1 < l.length := by omega
  obtain ⟨P, hP⟩ : ∃ P, M₀ (A + 1 + (n + 1)) = P := ⟨_, rfl⟩
  have hPint : IntAt w M₀ P (l.getD (n + 1) 0) f := by
    rw [← hP, List.getD_eq_getElem _ _ hn1]
    exact hl.2.2 (n + 1) hn1
  have hread : y.mem (A + n + 2) = P := by
    rw [hM _ (by omega), show A + n + 2 = A + 1 + (n + 1) by omega, hP]
  -- sizes
  have hdK := digitLen_natAbs_le_succ hw (hK.getD (n + 1))
  have hd3 : digitLen w (n + 1) ≤ 3 := digitLen_le_three hw hfn
  have hd3' : digitLen w ((n + 1 : ℕ) : ℤ).natAbs ≤ 3 := by
    rw [Int.natAbs_natCast]
    exact hd3
  have hTm := intMul_time_mono hdK hd3'
  have hAm := intMul_alloc_mono hdK hd3'
  have hTo : NatOfWord.time (digitLen w (n + 1)) ≤ 31 := by unfold NatOfWord.time; omega
  have hAo : NatOfWord.alloc (digitLen w (n + 1)) ≤ 4 := by unfold NatOfWord.alloc; omega
  have hAmv : IntMul.alloc (K + 1) 3 = K + 6 := by unfold IntMul.alloc; omega
  unfold body stepTime
  wram_exec [hFe, hzero, hnv, hone, hbeta]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = Function.update y.mem F 0 := by subst hy₁; rfl
  have ev₀ : (y₁.comap (natBank (k := 10) (n := 48) (by norm_num))).regs NatOfWord.vv = n + 1 := by
    show y₁.regs oV = n + 1
    subst hy₁
    wram_simp [hnv, hone]
  have hcall := NatOfWord.exec hw (y₁.comap (natBank (k := 10) (n := 48) (by norm_num)))
    (f := F + 1)
    (by show y₁.regs oBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs oFrontier = F + 1; subst hy₁; wram_simp [hFe])
    (by rw [ev₀]; exact hfn) (by rw [ev₀]; exact hfit.of_le (by omega))
  rw [ev₀] at hcall
  wram_call hcall renamed (natBank_injective _) with y₂ ⟨⟨-, hhold₂, hend₂, hhi₂, hmem₂, -, -⟩,
    hout₂⟩
  replace hend₂ : blockEnd w (F + 1) (n + 1) ≤ y₂.regs oFrontier := hend₂
  replace hhi₂ : y₂.regs oFrontier ≤ F + 1 + NatOfWord.alloc (digitLen w (n + 1)) := hhi₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs oFrontier = F' := ⟨_, rfl⟩
  rw [hF₂] at hend₂ hhi₂
  have hm₂ : ∀ a' < F + 1, y₂.mem a' = y₁.mem a' := hmem₂
  have g₂ : ∀ q : Fin 48, 10 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hsgn : y₂.mem F = 0 := by rw [hm₂ F (by omega), em₁, Function.update_self]
  have hnat : NatAt w y₂.mem (F + 1) (n + 1) F₂ := ⟨hhold₂, hend₂⟩
  have hFF₂ : F + 1 < F₂ := by have := hnat.lt; unfold blockEnd at hend₂; omega
  have hjint : IntAt w y₂.mem F ((n + 1 : ℕ) : ℤ) F₂ :=
    IntAt.of_natAt (by rw [hsgn]; simp; omega) (Int.natAbs_natCast _) hnat
  have hmy₂ : ∀ a' < F, y₂.mem a' = y.mem a' := fun a' ha' => by
    rw [hm₂ a' (by omega), em₁, Function.update_of_ne (by omega)]
  have k₂ : y₂.regs pa = A ∧ y₂.regs ii = n ∧ y₂.regs two = 2 ∧ y₂.regs ip = F ∧
      y₂.regs beta = radix w := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hpa, hnv, htwo, hFe, hbeta])
  obtain ⟨k₂pa, k₂ii, k₂two, k₂ip, k₂beta⟩ := k₂
  have hread₂ : y₂.mem (A + n + 2) = P := by rw [hmy₂ _ (by omega), hread]
  have hfP : Fits w P := hfit.of_le (by have := hPint.lt; omega)
  have hfA : Fits w (A + n + 2) := hfit.of_le (by omega)
  wram_exec [k₂pa, k₂ii, k₂two, hread₂, k₂ip, k₂beta, hF₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hPint₂ : IntAt w y₂.mem P (l.getD (n + 1) 0) F₂ :=
    (hPint.mono_mem fun a' ha' => by rw [hmy₂ a' (by omega), hM a' ha']).mono (by omega)
  wram_call (IntMul.exec hw (y₃.comap (natBank (k := 36) (n := 48) (by norm_num)))
    (z₁ := l.getD (n + 1) 0) (z₂ := ((n + 1 : ℕ) : ℤ)) (f := F₂)
    (by show y₃.regs mBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs mFrontier = F₂; subst hy₃; wram_simp [hF₂])
    (by show IntAt w y₃.mem (y₃.regs mPa) _ F₂; rw [em₃]; subst hy₃; wram_simp; exact hPint₂)
    (by show IntAt w y₃.mem (y₃.regs mPb) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂ip]
        exact hjint)
    (hfit.of_le (by
      have := Nat.add_le_add hhi₂ hAo
      omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs mFrontier = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs mRes = F₂ := hres₄
  replace hint₄ : IntAt w y₄.mem F₂ (l.getD (n + 1) 0 * ((n + 1 : ℕ) : ℤ)) F₄ := hF₄ ▸ hint₄
  replace hhi₄ : F₄ ≤ F₂ + IntMul.alloc (digitLen w (l.getD (n + 1) 0).natAbs)
      (digitLen w ((n + 1 : ℕ) : ℤ).natAbs) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hmem₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 48, 36 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have hF₂F₄ : F₂ < F₄ := hint₄.lt
  have hthru : ∀ q : Fin 48, 36 ≤ q.val → q ≠ ip → q ≠ addr → q ≠ u → q ≠ frontier →
      y₄.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄
    have c₁ : q ≠ mPa := ne_low hq (by decide)
    have c₂ : q ≠ mPb := ne_low hq (by decide)
    have c₃ : q ≠ mBeta := ne_low hq (by decide)
    have c₄ : q ≠ mFrontier := ne_low hq (by decide)
    have c₅ : q ≠ oV := ne_low hq (by decide)
    have c₆ : q ≠ oBeta := ne_low hq (by decide)
    have c₇ : q ≠ oFrontier := ne_low hq (by decide)
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    rw [g₂ q (by omega)]
    subst hy₁
    wram_simp
  have hreg (q : Fin 48) (hq : 36 ≤ q.val := by decide) (b₁ : q ≠ ip := by decide)
      (b₂ : q ≠ addr := by decide) (b₃ : q ≠ u := by decide)
      (b₄ : q ≠ frontier := by decide) : y₄.regs q = y.regs q :=
    hthru q hq b₁ b₂ b₃ b₄
  have k₄ii : y₄.regs ii = n := by rw [hreg ii, hnv]
  wram_exec [hF₄, hreg res, hres, k₄ii, hreg one, hone, hres₄]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hreg pa, hreg beta, hreg res, hreg one, hreg two, hreg zero, hreg len, hpa, hbeta,
    hres, hone, htwo, hzero, hlen]
  simp only [Data.write_mem, Data.set_mem]
  have hmy : ∀ a' < F, y₄.mem a' = y.mem a' := fun a' ha' => by
    rw [hm₄ a' (by omega), hmy₂ a' ha']
  refine ⟨by omega, by omega, by omega, fun a' ha' => ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega), hmy a' (by omega)]
    exact hM a' ha'
  · rw [hmy f (by omega)]
    omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨hlo, hint⟩ := hdone j hj
      rw [Function.update_of_ne (by omega), hmy _ (by omega)]
      refine ⟨hlo, ?_⟩
      exact ((hint.mono_mem fun a' ha' => hmy a' ha').mono (by omega)).frame fun b' hb' _ =>
        Function.update_of_ne (by omega) _ _
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]
      refine ⟨by omega, ?_⟩
      rw [getD_derivL]
      exact hint₄.frame fun b' hb' _ => Function.update_of_ne (by omega) _ _

/-- **The formal derivative on the word RAM.** For an integer list `l` (`IntListAt`) at `pa`
below the frontier `f`, with entries below `2 ^ K`, and the radix in `beta`, the program writes
`derivL l` at `f` (fresh integers above the pointer cells), leaves `f` in `res` and advances the
frontier to at most `f + alloc |l| K`, within `time |l| K` instructions. Memory below `f`, the
radix and `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 48) {l : List ℤ} {f K : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hl : IntListAt w x.mem (x.regs pa) l f) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w program x y (time l.length K) ∧
      y.regs res = f ∧ IntListAt w y.mem f (derivL l) (y.regs frontier) ∧
      IntListAbove w y.mem f (derivL l) f (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc l.length K ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  obtain ⟨L, hL⟩ : ∃ L, l.length = L := ⟨_, rfl⟩
  have hfit' : Fits w (f + (L + 1 + L * stepAlloc K)) := by rw [← hL]; exact hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := by
    unfold Fits
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hAf : A + L < f := by have := hl.1; omega
  have hmA : x.mem A = L := by rw [← hL]; exact hl.2.1
  have hfL : Fits w (f + (L - 1)) := hfit'.of_le (by omega)
  have hfL1 : Fits w (f + (L - 1) + 1) := hfit'.of_le (by omega)
  have hfL' : Fits w (L - 1) := hfit'.of_le (by omega)
  unfold program
  wram_exec [hA, hmA, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w A (l.length - 1) f (stepAlloc K) x.mem (derivL l) (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hf, hbeta, hL]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨by omega, by omega, fun a' ha' => ?_, fun j hj => hj.elim⟩
    rw [Function.update_of_ne (by omega)]
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := l.length - 1) (T := stepTime K) (body := body)
    (fun n y => Inv w A (l.length - 1) f (stepAlloc K) x.mem (derivL l) n y)
    (fun y hy => hy.2.2.2.2.2.2.1)
    (fun y hy hn => body_step hw hl hK hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hbeta', hres', -, -, -, -, hF₀', hFn', hM', hf', hdone⟩ := hyI
  have hlen' : (derivL l).length = l.length - 1 := length_derivL l
  have hab : IntListAbove w y.mem f (derivL l) f (y.regs frontier) := by
    refine ⟨le_rfl, ⟨by omega, by rw [hf', hlen'], fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [← List.getD_eq_getElem _ 0 hi]
      exact (hdone i (by omega)).2
    · have := (hdone i (by omega)).1
      omega
  have hT : (l.length - 1) * (stepTime K + 2) + 2 + 10 ≤ time l.length K := by
    unfold time
    have := Nat.mul_le_mul_right (stepTime K + 2) (Nat.sub_le l.length 1)
    omega
  have hAl : f + (l.length - 1) + 1 + (l.length - 1) * stepAlloc K ≤ f + alloc l.length K := by
    unfold alloc
    have := Nat.mul_le_mul_right (stepAlloc K) (Nat.sub_le l.length 1)
    omega
  refine ⟨by omega, hres', hab.2.1, hab, by omega, by omega, hM', hbeta', hpa'⟩

/-- `DerivW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 48 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {f K : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hl : IntListAt w x.mem (x.regs (g pa)) l f) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length K) ∧
      y.regs (g res) = f ∧ IntListAt w y.mem f (derivL l) (y.regs (g frontier)) ∧
      IntListAbove w y.mem f (derivL l) f (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc l.length K ∧
      (∀ q < f, y.mem q = x.mem q) ∧ y.regs (g beta) = radix w ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hl hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- `DerivW.time` is monotone. -/
theorem time_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : time L K ≤ time L' K' := by
  unfold time stepTime
  have := intMul_time_mono (show K + 1 ≤ K' + 1 by omega) (le_refl 3)
  have := Nat.mul_le_mul hL (show IntMul.time (K + 1) 3 + 48 + 2 ≤ IntMul.time (K' + 1) 3 + 48 + 2
    by omega)
  omega

/-- `DerivW.alloc` is monotone. -/
theorem alloc_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : alloc L K ≤ alloc L' K' := by
  unfold alloc stepAlloc
  have := Nat.mul_le_mul hL (show K + 11 ≤ K' + 11 by omega)
  omega

end DerivW

end ShortestVectorLIP.WordRAM
