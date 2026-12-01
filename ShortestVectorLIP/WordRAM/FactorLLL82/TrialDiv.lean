import ShortestVectorLIP.WordRAM.FactorLLL82.ListOps
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW5
import ShortestVectorLIP.WordRAM.Factoring.FactorGlueW1
import ShortestVectorLIP.Factoring.Sizes

/-!
# Trial divisions of (3.5) of [LLL82] on the word RAM, I

The factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82] completes the factorization of a
non-squarefree `f = f₀ g` by trial divisions of `g` by the factors of `f₀` (`trialDiv`,
`trialDivOne`, with the test `dvdZTest`, `Factoring/Algorithm.lean`). This file computes the test
and the trial divisions by one factor exactly on the word RAM, for every input. No numbered
statement of the paper is proved here.

## Programs

* `DvdZTestW.program` (`105` registers; `DivExactZW`, `MulZ`, `AxpyZ`, `TrimZ` of
  `Factoring/IntPolyW*.lean` in the banks `0, …, 83`, `0, …, 73`, `0, …, 55`, `0, …, 12`): for
  integer lists `q`, `g` (`IntListAt`), the flag `1` or `0` of `dvdZTest q g` in `ok` and a pointer
  to the quotient `divExactZ g q` (`IntListAt`), as defined: exact division (`DivExactZW`, exact on
  every input), the product `(divExactZ g q) q` (`MulZ`), the integer `-1` at the frontier, the
  difference `g − (divExactZ g q) q` (`AxpyZ`), and `1 − |trim (…)|` (`TrimZ`).
* `TrialDivOneW.program` (`122` registers; `DvdZTestW` in the bank `0, …, 104`): `trialDivOne q T g`
  for a fuel `T` in a register: `T` steps, a test being made while every earlier test succeeded
  (a flag), the cofactor replaced by the quotient on success; then the list of the copies of `q` in
  a fresh array. No memory below the frontier is written after a list is created, so that every
  list built stays valid.

## Costs

The quotient of `g` by `q` has at most `|g|` entries, below `2 ^ B` for `B = Kg + |g| (Kq + 1)`
(`DvdZTestW.divExactZ_size`, from `IntPolyW.divExact_iter_bound`, without divisibility); so for
`|q| = Lq`, `|g| = Lg` and entries below `2 ^ Kq`, `2 ^ Kg`,
`DvdZTestW.time Lq Lg Kq Kg = DivExactZW.time Lg Lq Kg Kq + MulZ.time Lg Lq B Kq +
AxpyZ.time (Lg + Lq) Kg (B + Kq + Lg) 1 + TrimZ.time (Lg + Lq) + 49 ≤ 500 (P + 1)⁵` and
`DvdZTestW.alloc Lq Lg Kq Kg ≤ 20 (P + 1)⁵` for all parameters at most `P`.

For the trial divisions, under the hypotheses of `sz_callsTrialOne_bound` (a ghost polynomial
`fp ≠ 0` with `q ∣ fp`, `q ≠ 0`, `g ∣ fp` and `|q|, |g| ≤ |fp|`), every cofactor divides `fp`, so all
entries have at most `c = coeffBits (deg fp) ⌊log₂ ‖fp‖₁⌋` bits (`sz_coeffBits`): with `L = |fp|`,
`TrialDivOneW.time T L c = T (DvdZTestW.time L L (c + 1) (c + 1) + 21) + 15 ≤ 17000 (P + 1)⁶` and
`TrialDivOneW.alloc T L c = T · DvdZTestW.alloc L L (c + 1) (c + 1) + T + 1 ≤ 650 (P + 1)⁶`.

Each program has `exec`, `exec_rename` and a calling convention `call`, `call_exec` (arguments
copied into a low bank `natBank h`, results copied back), and monotone costs.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### The divisibility test over `ℤ` -/

namespace DvdZTestW

/-- `MulZ.time` is monotone in all its arguments. -/
theorem mulZ_time_mono {La La' Lb Lb' Ka Ka' Kb Kb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb')
    (hKa : Ka ≤ Ka') (hKb : Kb ≤ Kb') : MulZ.time La Lb Ka Kb ≤ MulZ.time La' Lb' Ka' Kb' := by
  unfold MulZ.time MulZ.stepTime MulZ.bitBound
  have h1 := AxpyZ.time_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega) (le_refl 0)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) (le_refl 1)
  have h2 := AxpyZ.time_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) hKb hKa
  have := Nat.mul_le_mul ha (show AxpyZ.time (La + Lb + 1) 0 (Ka + Kb + La) 1 +
      AxpyZ.time (La + Lb + 1) (Ka + Kb + La) Kb Ka + 28 + 2 ≤
    AxpyZ.time (La' + Lb' + 1) 0 (Ka' + Kb' + La') 1 +
      AxpyZ.time (La' + Lb' + 1) (Ka' + Kb' + La') Kb' Ka' + 28 + 2 by omega)
  omega

/-- `MulZ.alloc` is monotone in all its arguments. -/
theorem mulZ_alloc_mono {La La' Lb Lb' Ka Ka' Kb Kb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb')
    (hKa : Ka ≤ Ka') (hKb : Kb ≤ Kb') : MulZ.alloc La Lb Ka Kb ≤ MulZ.alloc La' Lb' Ka' Kb' := by
  unfold MulZ.alloc MulZ.stepAlloc MulZ.bitBound
  have h1 := AxpyZ.alloc_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega) (le_refl 0)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) (le_refl 1)
  have h2 := AxpyZ.alloc_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) hKb hKa
  have := Nat.mul_le_mul ha (show AxpyZ.alloc (La + Lb + 1) 0 (Ka + Kb + La) 1 +
      AxpyZ.alloc (La + Lb + 1) (Ka + Kb + La) Kb Ka ≤
    AxpyZ.alloc (La' + Lb' + 1) 0 (Ka' + Kb' + La') 1 +
      AxpyZ.alloc (La' + Lb' + 1) (Ka' + Kb' + La') Kb' Ka' by omega)
  omega

/-- **Sizes of the quotient**, without divisibility: `|divExactZ g q| ≤ |g|`, with entries below
`2 ^ (Kg + |g| (Kq + 1))` (`IntPolyW.divExact_iter_bound`). -/
theorem divExactZ_size {q g : List ℤ} {Kq Kg : ℕ} (hKq : IntListBound q Kq)
    (hKg : IntListBound g Kg) :
    (divExactZ g q).length ≤ g.length ∧
      IntListBound (divExactZ g q) (DivExactZW.bitBound g.length Kg Kq) :=
  ⟨(IntPolyW.divExact_iter_length g q g.length).2, (IntPolyW.divExact_iter_bound hKg hKq _).1⟩

/-- The integer `-1` as the three cells `[1, 1, 1]`. -/
theorem intAt_neg_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {q f : ℕ} (h0 : m q = 1)
    (h1 : m (q + 1) = 1) (h2 : m (q + 2) = 1) (hf : q + 3 ≤ f) : IntAt w m q (-1) f := by
  refine IntAt.of_natAt (N := 1) (by rw [h0]; rfl) rfl ⟨holds_word (one_lt_radix hw)
    (by rw [h1]) (by rw [show q + 1 + 1 = q + 2 by omega, h2]), ?_⟩
  unfold blockEnd
  rw [digitLen_word (one_lt_radix hw)]
  omega

/-- Input: the divisor `q` (`IntListAt`; preserved). -/
abbrev pq : Fin 105 := 84
/-- Input: the dividend `g` (`IntListAt`; preserved). -/
abbrev pg : Fin 105 := 85
/-- The radix (preserved). -/
abbrev beta : Fin 105 := 86
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 105 := 87
/-- The frontier. -/
abbrev frontier : Fin 105 := 88
/-- Output: `1` if `dvdZTest q g`, else `0`. -/
abbrev ok : Fin 105 := 89
/-- Output: the address of the quotient `divExactZ g q`. -/
abbrev quo : Fin 105 := 90
/-- The length of `q`. -/
abbrev lq : Fin 105 := 91
/-- The length of `g`. -/
abbrev lg : Fin 105 := 92
/-- The length of the quotient. -/
abbrev lQ : Fin 105 := 93
/-- The product `(divExactZ g q) q`. -/
abbrev pP : Fin 105 := 94
/-- Its length. -/
abbrev lP : Fin 105 := 95
/-- The address of the integer `-1`. -/
abbrev pm : Fin 105 := 96
/-- Constant one. -/
abbrev one : Fin 105 := 97
/-- Constant zero. -/
abbrev zero : Fin 105 := 98
/-- Address scratch. -/
abbrev addr : Fin 105 := 99
/-- The difference `g − (divExactZ g q) q`. -/
abbrev pD : Fin 105 := 100
/-- Its length. -/
abbrev lD : Fin 105 := 101
/-- The trimmed length of the difference (`TrimZ`). -/
abbrev tl : Fin 105 := 102
/-- A pointer to its leading coefficient (`TrimZ`; unused). -/
abbrev ld : Fin 105 := 103
/-- Its degree (`TrimZ`; unused). -/
abbrev dg : Fin 105 := 104

/-- The bank of `DivExactZW`. -/
theorem h84 : 84 ≤ 105 := by norm_num
/-- The bank of `MulZ`. -/
theorem h74 : 74 ≤ 105 := by norm_num
/-- The bank of `AxpyZ`. -/
theorem h56 : 56 ≤ 105 := by norm_num
/-- The bank of `TrimZ`. -/
theorem h13 : 13 ≤ 105 := by norm_num

/-- A register outside the bank of `DivExactZW`. -/
theorem nb84 (j : Fin 105) (hj : 84 ≤ j.val := by decide) : ∀ i, natBank h84 i ≠ j :=
  fun i => natBank_ne h84 hj i
/-- A register outside the bank of `MulZ`. -/
theorem nb74 (j : Fin 105) (hj : 84 ≤ j.val := by decide) : ∀ i, natBank h74 i ≠ j :=
  fun i => natBank_ne h74 (by omega) i
/-- A register outside the bank of `AxpyZ`. -/
theorem nb56 (j : Fin 105) (hj : 84 ≤ j.val := by decide) : ∀ i, natBank h56 i ≠ j :=
  fun i => natBank_ne h56 (by omega) i
/-- A register outside the bank of `TrimZ`. -/
theorem nb13 (j : Fin 105) (hj : 84 ≤ j.val := by decide) : ∀ i, natBank h13 i ≠ j :=
  fun i => natBank_ne h13 (by omega) i

/-- **The divisibility test** `dvdZTest q g = (trim (g − (divExactZ g q) q)).isEmpty`: exact
division (`DivExactZW`), the product (`MulZ`), the integer `-1` at the frontier, the difference
(`AxpyZ`), its trimmed length (`TrimZ`), and `1 − |trim (…)|`. -/
def program : Code .standard 105 := ram[
  lq ← *pq; lg ← *pg; one ← #1; zero ← #0;
  ⟪DivExactZW.call h84 pg lg pq lq beta half frontier quo⟫;
  lQ ← *quo;
  ⟪MulZ.call h74 quo lQ pq lq beta frontier pP⟫;
  lP ← *pP;
  pm ← frontier; *pm ← one; addr ← pm + one; *addr ← one; addr ← addr + one; *addr ← one;
  frontier ← addr + one;
  ⟪AxpyZ.call h56 pg lg pP lP pm zero beta frontier pD⟫;
  lD ← *pD;
  ⟪TrimZ.call h13 pD lD frontier tl ld dg⟫;
  ok ← one - tl ]

/-- The instruction bound, for `|q| = Lq`, `|g| = Lg` and entries below `2 ^ Kq`, `2 ^ Kg`. -/
def time (Lq Lg Kq Kg : ℕ) : ℕ :=
  DivExactZW.time Lg Lq Kg Kq + MulZ.time Lg Lq (DivExactZW.bitBound Lg Kg Kq) Kq +
    AxpyZ.time (Lg + Lq) Kg (DivExactZW.bitBound Lg Kg Kq + Kq + Lg) 1 + TrimZ.time (Lg + Lq) + 49

/-- The cells allocated. -/
def alloc (Lq Lg Kq Kg : ℕ) : ℕ :=
  DivExactZW.alloc Lg Kg Kq + MulZ.alloc Lg Lq (DivExactZW.bitBound Lg Kg Kq) Kq +
    AxpyZ.alloc (Lg + Lq) Kg (DivExactZW.bitBound Lg Kg Kq + Kq + Lg) 1 + 5

/-- **The divisibility test over `ℤ` on the word RAM.** For integer lists `q` at `pq` and `g` at
`pg` (`IntListAt`) below the frontier `f`, with entries below `2 ^ Kq` and `2 ^ Kg`, the radix in
`beta` and `w / 2` in `half`, the program leaves in `ok` the value `1` if `dvdZTest q g` and `0`
otherwise, and in `quo` the address (at least `f`) of the quotient `divExactZ g q` (`IntListAt`,
for every input, exact or not), advancing the frontier to at most `f + alloc |q| |g| Kq Kg`, within
`time |q| |g| Kq Kg` instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {q g : List ℤ} {f Kq Kg : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hq : IntListAt w x.mem (x.regs pq) q f) (hg : IntListAt w x.mem (x.regs pg) g f)
    (hKq : IntListBound q Kq) (hKg : IntListBound g Kg)
    (hfit : Fits w (f + alloc q.length g.length Kq Kg)) :
    ∃ y, ExecWithin w program x y (time q.length g.length Kq Kg) ∧
      y.regs ok = (if dvdZTest q g = true then 1 else 0) ∧
      f ≤ y.regs quo ∧ IntListAt w y.mem (y.regs quo) (divExactZ g q) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc q.length g.length Kq Kg ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pq = x.regs pq ∧ y.regs pg = x.regs pg ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Aq, hAq⟩ : ∃ A, x.regs pq = A := ⟨_, rfl⟩
  obtain ⟨Ag, hAg⟩ : ∃ A, x.regs pg = A := ⟨_, rfl⟩
  rw [hAq] at hq ⊢
  rw [hAg] at hg ⊢
  obtain ⟨Lq, hLq⟩ : ∃ L, q.length = L := ⟨_, rfl⟩
  obtain ⟨Lg, hLg⟩ : ∃ L, g.length = L := ⟨_, rfl⟩
  rw [hLq, hLg] at hfit ⊢
  obtain ⟨B, hB⟩ : ∃ B, DivExactZW.bitBound Lg Kg Kq = B := ⟨_, rfl⟩
  have hallocv : alloc Lq Lg Kq Kg = DivExactZW.alloc Lg Kg Kq + MulZ.alloc Lg Lq B Kq +
      AxpyZ.alloc (Lg + Lq) Kg (B + Kq + Lg) 1 + 5 := by rw [alloc, hB]
  rw [hallocv] at hfit
  have hAqf : Aq + Lq < f := by have := hq.1; omega
  have hAgf : Ag + Lg < f := by have := hg.1; omega
  have hmq : x.mem Aq = Lq := by rw [← hLq]; exact hq.2.1
  have hmg : x.mem Ag = Lg := by rw [← hLg]; exact hg.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  -- sizes
  obtain ⟨hQlen, hQK⟩ := divExactZ_size (q := q) (g := g) hKq hKg
  rw [hLg, hB] at hQK
  rw [hLg] at hQlen
  unfold program
  refine WP.exists_execWithin ?_
  wram_exec [hAq, hAg, hmq, hmg]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 105, r ≠ lq → r ≠ lg → r ≠ one → r ≠ zero → x₁.regs r = x.regs r := by
    intro r b₁ b₂ b₃ b₄; subst hx₁; wram_simp
  have e₁ : x₁.regs lq = Lq ∧ x₁.regs lg = Lg ∧ x₁.regs one = 1 ∧ x₁.regs zero = 0 := by
    subst hx₁; refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hmq, hmg]
  have hreg₁ (r : Fin 105) (b₁ : r ≠ lq := by decide) (b₂ : r ≠ lg := by decide)
      (b₃ : r ≠ one := by decide) (b₄ : r ≠ zero := by decide) : x₁.regs r = x.regs r :=
    g₁ r b₁ b₂ b₃ b₄
  -- exact division
  wram_call (DivExactZW.call_exec h84 (nb84 lg) (nb84 pq) (nb84 lq) (nb84 beta) (nb84 half)
    (nb84 frontier) (nb84 quo) (by decide) hw x₁ (f := g) (g := q) (f₀ := f) (Kf := Kg) (Kg := Kq)
    (by rw [hreg₁ beta, hbeta]) (by rw [hreg₁ half, hhalf]) (by rw [hreg₁ frontier, hf])
    (by rw [hreg₁ pg, hAg, em₁]; exact hg.toView) (by rw [e₁.2.1, hLg])
    (by rw [hreg₁ pq, hAq, em₁]; exact hq.toView) (by rw [e₁.1, hLq]) hKg hKq
    (by rw [hLg]; exact hfit.of_le (by omega)))
    with x₂ ⟨h₂lo, h₂Q, h₂F, h₂m, h₂o⟩
  rw [hLg] at h₂F
  have hreg₂ (r : Fin 105) (hr : 84 ≤ r.val := by decide) (b₁ : r ≠ quo := by decide)
      (b₂ : r ≠ frontier := by decide) : x₂.regs r = x₁.regs r := h₂o r (nb84 r hr) b₁ b₂
  obtain ⟨Q, hQe⟩ : ∃ Q, x₂.regs quo = Q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F, x₂.regs frontier = F := ⟨_, rfl⟩
  rw [hQe] at h₂lo h₂Q
  rw [hF₂e] at h₂Q h₂F
  have hQF₂ : Q + (divExactZ g q).length < F₂ := h₂Q.1
  have hmQ : x₂.mem Q = (divExactZ g q).length := h₂Q.2.1
  wram_exec [hQe, hmQ]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin 105, r ≠ lQ → x₃.regs r = x₂.regs r := by
    intro r b₁; subst hx₃; wram_simp
  have hreg₃ (r : Fin 105) (hr : 84 ≤ r.val := by decide) (b₀ : r ≠ lQ := by decide)
      (b₁ : r ≠ quo := by decide) (b₂ : r ≠ frontier := by decide) (b₃ : r ≠ lq := by decide)
      (b₄ : r ≠ lg := by decide) (b₅ : r ≠ one := by decide) (b₆ : r ≠ zero := by decide) :
      x₃.regs r = x.regs r := by rw [g₃ r b₀, hreg₂ r hr b₁ b₂, hreg₁ r b₃ b₄ b₅ b₆]
  have k₃ : x₃.regs lQ = (divExactZ g q).length ∧ x₃.regs quo = Q ∧ x₃.regs lq = Lq ∧
      x₃.regs frontier = F₂ ∧ x₃.regs lg = Lg ∧ x₃.regs one = 1 ∧ x₃.regs zero = 0 := by
    refine ⟨by subst hx₃; wram_simp, by rw [g₃ quo (by decide), hQe],
      by rw [g₃ lq (by decide), hreg₂ lq, e₁.1], by rw [g₃ frontier (by decide), hF₂e],
      by rw [g₃ lg (by decide), hreg₂ lg, e₁.2.1], by rw [g₃ one (by decide), hreg₂ one, e₁.2.2.1],
      by rw [g₃ zero (by decide), hreg₂ zero, e₁.2.2.2]⟩
  obtain ⟨k₃lQ, k₃quo, k₃lq, k₃F, k₃lg, k₃one, k₃zero⟩ := k₃
  have hm₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [h₂m a ha, em₁]
  have hfF₂ : f ≤ F₂ := by omega
  have hMa := mulZ_alloc_mono hQlen (le_refl Lq) (le_refl B) (le_refl Kq)
  have hMt := mulZ_time_mono hQlen (le_refl Lq) (le_refl B) (le_refl Kq)
  -- the product
  wram_call (MulZ.call_exec h74 (nb74 lQ) (nb74 pq) (nb74 lq) (nb74 beta) (nb74 frontier)
    (nb74 pP) (by decide) hw x₃ (a := divExactZ g q) (b := q) (f := F₂) (Ka := B) (Kb := Kq)
    (by rw [hreg₃ beta, hbeta]) k₃F (by rw [k₃quo, em₃]; exact h₂Q.toView) k₃lQ
    (by rw [hreg₃ pq, hAq, em₃]; exact (hq.toView.mono_mem hm₂).mono hfF₂) (by rw [k₃lq, hLq])
    hQK hKq (by rw [hLq]; exact hfit.of_le (by omega)))
    with x₄ ⟨h₄lo, h₄P, -, h₄F, h₄m, h₄o⟩
  rw [hLq] at h₄F
  have hreg₄ (r : Fin 105) (hr : 84 ≤ r.val := by decide) (b₁ : r ≠ pP := by decide)
      (b₂ : r ≠ frontier := by decide) : x₄.regs r = x₃.regs r := h₄o r (nb74 r hr) b₁ b₂
  obtain ⟨P, hPe⟩ : ∃ P, x₄.regs pP = P := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F, x₄.regs frontier = F := ⟨_, rfl⟩
  rw [hPe] at h₄lo h₄P
  rw [hF₄e] at h₄P h₄F
  have hPF₄ : P + (mul (divExactZ g q) q).length < F₄ := h₄P.1
  have hmP : x₄.mem P = (mul (divExactZ g q) q).length := h₄P.2.1
  have hPlen : (mul (divExactZ g q) q).length ≤ Lg + Lq := by
    have := length_mul_le (divExactZ g q) q
    omega
  have hf₄a : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have hf₄b : Fits w (F₄ + 1 + 1) := hfit.of_le (by omega)
  have hf₄c : Fits w (F₄ + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hPe, hmP, hF₄e, hreg₄ one, k₃one]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = Function.update (Function.update (Function.update x₄.mem F₄ 1)
      (F₄ + 1) 1) (F₄ + 1 + 1) 1 := by subst hx₅; rfl
  have hm₅ : ∀ a < F₄, x₅.mem a = x₄.mem a := fun a ha => by
    rw [em₅, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have k₅ : x₅.regs pm = F₄ ∧ x₅.regs frontier = F₄ + 3 ∧ x₅.regs lP =
      (mul (divExactZ g q) q).length ∧ x₅.regs pP = P ∧ x₅.regs lg = Lg ∧ x₅.regs zero = 0 ∧
      x₅.regs pg = Ag ∧ x₅.regs beta = radix w := by
    subst hx₅
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hPe, hreg₄ lg, k₃lg, hreg₄ zero, k₃zero, hreg₄ pg, hreg₃ pg, hAg, hreg₄ beta,
        hreg₃ beta, hbeta]
  obtain ⟨k₅pm, k₅F, k₅lP, k₅pP, k₅lg, k₅zero, k₅pg, k₅beta⟩ := k₅
  have hm₄ : ∀ a < f, x₅.mem a = x.mem a := fun a ha => by
    rw [hm₅ a (by omega), h₄m a (by omega), em₃, hm₂ a ha]
  have hc : IntAt w x₅.mem F₄ (-1) (F₄ + 3) := intAt_neg_one hw
    (by rw [em₅, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self])
    (by rw [em₅, Function.update_of_ne (by omega), Function.update_self])
    (by rw [em₅, show F₄ + 2 = F₄ + 1 + 1 by omega, Function.update_self]) le_rfl
  have hKP : IntListBound (mul (divExactZ g q) q) (B + Kq + Lg) :=
    (IntPolyW.mul_bound hQK hKq).mono (by omega)
  have hDlen : (PolyW.axpyL g (-1) (mul (divExactZ g q) q) 0).length ≤ Lg + Lq := by
    rw [PolyW.length_axpyL]
    omega
  have hAa := AxpyZ.alloc_mono hDlen (le_refl Kg) (le_refl (B + Kq + Lg)) (le_refl 1)
  have hAt := AxpyZ.time_mono hDlen (le_refl Kg) (le_refl (B + Kq + Lg)) (le_refl 1)
  -- the difference
  wram_call (AxpyZ.call_exec h56 (nb56 lg) (nb56 pP) (nb56 lP) (nb56 pm) (nb56 zero)
    (nb56 beta) (nb56 frontier) (nb56 pD) (by decide) hw x₅ (a := g)
    (b := mul (divExactZ g q) q) (c := -1) (k := 0) (f := F₄ + 3) (Ka := Kg) (Kb := B + Kq + Lg)
    (Kc := 1) k₅beta k₅F k₅zero
    (by rw [k₅pg]; exact ((hg.toView.mono_mem hm₄).mono (by omega)))
    (by rw [k₅lg, hLg])
    (by rw [k₅pP]; exact (h₄P.toView.mono_mem hm₅).mono (by omega)) k₅lP
    (by rw [k₅pm]; exact hc) hKg hKP (by norm_num) (hfit.of_le (by omega)))
    with x₆ ⟨h₆D, h₆L, -, h₆F, h₆m, h₆o⟩
  have hreg₆ (r : Fin 105) (hr : 84 ≤ r.val := by decide) (b₁ : r ≠ pD := by decide)
      (b₂ : r ≠ frontier := by decide) : x₆.regs r = x₅.regs r := h₆o r (nb56 r hr) b₁ b₂
  obtain ⟨F₆, hF₆e⟩ : ∃ F, x₆.regs frontier = F := ⟨_, rfl⟩
  rw [hF₆e] at h₆L h₆F
  have hmD : x₆.mem (F₄ + 3) = (PolyW.axpyL g (-1) (mul (divExactZ g q) q) 0).length := h₆L.2.1
  have hDF₆ := h₆L.1
  wram_exec [h₆D, hmD]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = x₆.mem := by subst hx₇; rfl
  have k₇ : x₇.regs pD = F₄ + 3 ∧
      x₇.regs lD = (PolyW.axpyL g (-1) (mul (divExactZ g q) q) 0).length ∧
      x₇.regs frontier = F₆ := by
    subst hx₇; refine ⟨?_, ?_, ?_⟩ <;> wram_simp [h₆D, hF₆e]
  -- the trimmed length of the difference
  wram_call (TrimZ.call_exec h13 (nb13 lD) (nb13 frontier) (nb13 tl) (nb13 ld) (nb13 dg)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hw x₇
    (l := PolyW.axpyL g (-1) (mul (divExactZ g q) q) 0) (f := F₆) k₇.2.2
    (by rw [k₇.1, em₇]; exact h₆L.toView) k₇.2.1 (hfit.of_le (by omega)))
    with x₈ ⟨h₈tl, -, -, h₈F, h₈m, h₈o⟩
  have hreg₈ (r : Fin 105) (hr : 84 ≤ r.val := by decide) (b₁ : r ≠ tl := by decide)
      (b₂ : r ≠ ld := by decide) (b₃ : r ≠ dg := by decide) (b₄ : r ≠ frontier := by decide) :
      x₈.regs r = x₇.regs r := h₈o r (nb13 r hr) b₁ b₂ b₃ b₄
  have g₇ : ∀ r : Fin 105, r ≠ lD → x₇.regs r = x₆.regs r := by
    intro r b₁; subst hx₇; wram_simp
  have hthru (r : Fin 105) (hr : 84 ≤ r.val := by decide) (b₁ : r ≠ tl := by decide)
      (b₂ : r ≠ ld := by decide) (b₃ : r ≠ dg := by decide) (b₄ : r ≠ frontier := by decide)
      (b₅ : r ≠ lD := by decide) (b₆ : r ≠ pD := by decide) : x₈.regs r = x₅.regs r := by
    rw [hreg₈ r hr b₁ b₂ b₃ b₄, g₇ r b₅, hreg₆ r hr b₆ b₄]
  obtain ⟨T, hT⟩ : ∃ T, (trim (PolyW.axpyL g (-1) (mul (divExactZ g q) q) 0)).length = T :=
    ⟨_, rfl⟩
  rw [hT] at h₈tl
  have hok : 1 - T = if dvdZTest q g = true then 1 else 0 := by
    rw [← hT, dvdZTest, PolyW.sub_eq_axpyL]
    exact DvdMonicTestW.one_sub_length_eq _
  have k₈one : x₈.regs one = 1 := by
    rw [hthru one]
    subst hx₅
    wram_simp [hreg₄ one, k₃one]
  wram_exec [k₈one, h₈tl, hok]
  have hq₈ : x₈.regs quo = Q := by
    rw [hthru quo]
    subst hx₅
    wram_simp [hreg₄ quo, k₃quo]
  have hF₂F₄ : F₂ ≤ F₄ := by omega
  have hm₈ : ∀ a < F₂, x₈.mem a = x₂.mem a := fun a ha => by
    rw [h₈m a (by omega), em₇, h₆m a (by omega), hm₅ a (by omega), h₄m a ha, em₃]
  have htr := DivExactZW.trimZ_time_mono hDlen
  have hpq₈ : x₈.regs pq = Aq := by
    rw [hthru pq]
    subst hx₅
    wram_simp [hreg₄ pq, hreg₃ pq, hAq]
  have hpg₈ : x₈.regs pg = Ag := by rw [hthru pg, k₅pg]
  have hbeta₈ : x₈.regs beta = radix w := by rw [hthru beta, k₅beta]
  have hhalf₈ : x₈.regs half = w / 2 := by
    rw [hthru half]
    subst hx₅
    wram_simp [hreg₄ half, hreg₃ half, hhalf]
  simp only [hLq, hLg]
  refine ⟨?_, by wram_simp, by wram_simp [hq₈]; exact h₂lo, ?_, by wram_simp [h₈F]; omega,
    by wram_simp [h₈F]; rw [hallocv]; omega, fun a ha => ?_, by wram_simp [hpq₈],
    by wram_simp [hpg₈], by wram_simp [hbeta₈], by wram_simp [hhalf₈]⟩
  · unfold time
    rw [hB]
    omega
  · wram_simp [hq₈, h₈F]
    exact (h₂Q.mono_mem hm₈).mono (by omega)
  · wram_simp
    rw [hm₈ a (by omega), hm₂ a ha]

/-- `DvdZTestW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g' : Fin 105 → Fin r) (hg' : g'.Injective) (hw : 2 ≤ w)
    (x : Data r) {q g : List ℤ} {f Kq Kg : ℕ} (hbeta : x.regs (g' beta) = radix w)
    (hhalf : x.regs (g' half) = w / 2) (hf : x.regs (g' frontier) = f)
    (hq : IntListAt w x.mem (x.regs (g' pq)) q f) (hg : IntListAt w x.mem (x.regs (g' pg)) g f)
    (hKq : IntListBound q Kq) (hKg : IntListBound g Kg)
    (hfit : Fits w (f + alloc q.length g.length Kq Kg)) :
    ∃ y, ExecWithin w (program.rename g') x y (time q.length g.length Kq Kg) ∧
      y.regs (g' ok) = (if dvdZTest q g = true then 1 else 0) ∧
      f ≤ y.regs (g' quo) ∧
      IntListAt w y.mem (y.regs (g' quo)) (divExactZ g q) (y.regs (g' frontier)) ∧
      f ≤ y.regs (g' frontier) ∧ y.regs (g' frontier) ≤ f + alloc q.length g.length Kq Kg ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g' pq) = x.regs (g' pq) ∧
      y.regs (g' pg) = x.regs (g' pg) ∧ y.regs (g' beta) = radix w ∧
      y.regs (g' half) = w / 2 ∧ ∀ j, (∀ i, g' i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg' (exec hw (x.comap g') hbeta hhalf hf hq hg hKq hKg hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- Call `DvdZTestW.program` in the bank `0, …, 104` of a file of `n ≥ 105` registers: copy the
arguments from `rpq, rpg, rbeta, rhalf, rfr`, run, copy the answer to `rok`, the address of the
quotient to `rquo` and the new frontier to `rfr`. -/
def call {n : ℕ} (h : 105 ≤ n) (rpq rpg rbeta rhalf rfr rok rquo : Fin n) : Code .standard n :=
  let g := natBank h
  let bpq := g pq; let bpg := g pg; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bok := g ok; let bquo := g quo
  ram[ bpq ← rpq; bpg ← rpg; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫;
    rok ← bok; rquo ← bquo; rfr ← bfr ]

/-- **Calling the divisibility test.** `DvdZTestW.exec` through `call`, for caller registers
outside the bank: `1` in `rok` if `dvdZTest q g` and `0` otherwise, the address of the quotient
`divExactZ g q` (at least the frontier `f`) in `rquo`, the new frontier in `rfr`; every register
outside the bank other than `rok`, `rquo`, `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 105 ≤ n) {rpq rpg rbeta rhalf rfr rok rquo : Fin n}
    (hrpg : ∀ i, natBank h i ≠ rpg) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrok : ∀ i, natBank h i ≠ rok) (hrquo : ∀ i, natBank h i ≠ rquo) (h₁ : rok ≠ rquo)
    (h₂ : rok ≠ rfr) (h₃ : rquo ≠ rfr) (hw : 2 ≤ w) (x : Data n) {q g : List ℤ} {f Kq Kg : ℕ}
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hf : x.regs rfr = f)
    (hq : IntListAt w x.mem (x.regs rpq) q f) (hg : IntListAt w x.mem (x.regs rpg) g f)
    (hKq : IntListBound q Kq) (hKg : IntListBound g Kg)
    (hfit : Fits w (f + alloc q.length g.length Kq Kg)) :
    ∃ y, ExecWithin w (call h rpq rpg rbeta rhalf rfr rok rquo) x y
        (time q.length g.length Kq Kg + 8) ∧
      y.regs rok = (if dvdZTest q g = true then 1 else 0) ∧ f ≤ y.regs rquo ∧
      IntListAt w y.mem (y.regs rquo) (divExactZ g q) (y.regs rfr) ∧ f ≤ y.regs rfr ∧
      y.regs rfr ≤ f + alloc q.length g.length Kq Kg ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rok → j ≠ rquo → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₄ : x₁.regs (natBank h pq) = x.regs rpq := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h pg) = x.regs rpg := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (DvdZTestW.exec hw (x₁.comap (natBank h)) (q := q) (g := g) (f := f) e₁ e₂ e₃
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pq)) q f; rw [em₁, e₄]; exact hq)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pg)) g f; rw [em₁, e₅]; exact hg) hKq hKg
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hok, hlo, hQ, hFlo, hFhi, hmem, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hok, by wram_simp; exact hlo, by wram_simp; exact hQ,
    by wram_simp; exact hFlo, by wram_simp; exact hFhi, fun a ha => ?_,
    fun j hj b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `DvdZTestW.time` is monotone. -/
theorem time_mono {Lq Lq' Lg Lg' Kq Kq' Kg Kg' : ℕ} (hLq : Lq ≤ Lq') (hLg : Lg ≤ Lg')
    (hKq : Kq ≤ Kq') (hKg : Kg ≤ Kg') : time Lq Lg Kq Kg ≤ time Lq' Lg' Kq' Kg' := by
  unfold time
  have hB := DivExactZW.bitBound_mono hLg hKg hKq
  have h₁ := DivExactZW.time_mono hLg hLq hKg hKq
  have h₂ := mulZ_time_mono hLg hLq hB hKq
  have h₃ := AxpyZ.time_mono (show Lg + Lq ≤ Lg' + Lq' by omega) hKg
    (show DivExactZW.bitBound Lg Kg Kq + Kq + Lg ≤ DivExactZW.bitBound Lg' Kg' Kq' + Kq' + Lg' by
      omega) (le_refl 1)
  have h₄ := DivExactZW.trimZ_time_mono (show Lg + Lq ≤ Lg' + Lq' by omega)
  omega

/-- `DvdZTestW.alloc` is monotone. -/
theorem alloc_mono {Lq Lq' Lg Lg' Kq Kq' Kg Kg' : ℕ} (hLq : Lq ≤ Lq') (hLg : Lg ≤ Lg')
    (hKq : Kq ≤ Kq') (hKg : Kg ≤ Kg') : alloc Lq Lg Kq Kg ≤ alloc Lq' Lg' Kq' Kg' := by
  unfold alloc
  have hB := DivExactZW.bitBound_mono hLg hKg hKq
  have h₁ := DivExactZW.alloc_mono hLg hKg hKq
  have h₂ := mulZ_alloc_mono hLg hLq hB hKq
  have h₃ := AxpyZ.alloc_mono (show Lg + Lq ≤ Lg' + Lq' by omega) hKg
    (show DivExactZW.bitBound Lg Kg Kq + Kq + Lg ≤ DivExactZW.bitBound Lg' Kg' Kq' + Kq' + Lg' by
      omega) (le_refl 1)
  omega

/-- A bound on `AxpyZ.alloc` without `max`. -/
def axAllocBound (L Ka Kb Kc : ℕ) : ℕ := L + 3 + L * (Ka + 2 * Kb + 2 * Kc + 10)

/-- `AxpyZ.alloc` is at most `axAllocBound`. -/
theorem axpyZ_alloc_le (L Ka Kb Kc : ℕ) : AxpyZ.alloc L Ka Kb Kc ≤ axAllocBound L Ka Kb Kc := by
  unfold AxpyZ.alloc AxpyZ.stepAlloc IntMul.alloc IntAdd.alloc axAllocBound
  have := Nat.mul_le_mul_left L (show Kc + 1 + (Kb + 1) + 2 + (max (Ka + 1) (Kc + Kb + 2) + 3) ≤
    Ka + 2 * Kb + 2 * Kc + 10 by omega)
  omega

/-- `DivExactZW.alloc` with the bound `axAllocBound` for its linear operations. -/
theorem divExactZW_alloc_le (Lf Kf Kg : ℕ) : DivExactZW.alloc Lf Kf Kg ≤
    8 + Lf * (2 + (IntDiv.alloc (DivExactZW.bitBound Lf Kf Kg + 1)
      (DivExactZW.bitBound Lf Kf Kg + 1) (Kg + 1) + IntNeg.alloc (DivExactZW.bitBound Lf Kf Kg + 1) +
      axAllocBound Lf (DivExactZW.bitBound Lf Kf Kg) 1 (DivExactZW.bitBound Lf Kf Kg) +
      axAllocBound Lf (DivExactZW.bitBound Lf Kf Kg) Kg (DivExactZW.bitBound Lf Kf Kg))) := by
  unfold DivExactZW.alloc DivExactZW.stepAlloc DivExactZW.updAlloc
  gcongr <;> exact axpyZ_alloc_le _ _ _ _

/-- `MulZ.alloc` with the bound `axAllocBound` for its linear operations. -/
theorem mulZ_alloc_le (La Lb Ka Kb : ℕ) : MulZ.alloc La Lb Ka Kb ≤
    4 + La * (axAllocBound (La + Lb + 1) 0 (MulZ.bitBound La Ka Kb) 1 +
      axAllocBound (La + Lb + 1) (MulZ.bitBound La Ka Kb) Kb Ka) := by
  unfold MulZ.alloc MulZ.stepAlloc
  gcongr <;> exact axpyZ_alloc_le _ _ _ _

set_option maxHeartbeats 1000000 in
/-- **The instruction bound is polynomial**: `time Lq Lg Kq Kg ≤ 500 (P + 1)⁵` for all four
parameters at most `P`. -/
theorem time_le_poly {Lq Lg Kq Kg P : ℕ} (hLq : Lq ≤ P) (hLg : Lg ≤ P) (hKq : Kq ≤ P)
    (hKg : Kg ≤ P) : time Lq Lg Kq Kg ≤ 500 * (P + 1) ^ 5 := by
  have h₁ := time_mono hLq hLg hKq hKg
  have h₂ : time P P P P ≤ 500 * (P + 1) ^ 5 := by
    unfold time DivExactZW.time DivExactZW.stepTime DivExactZW.updTime DivExactZW.bitBound
      MulZ.time MulZ.stepTime MulZ.bitBound AxpyZ.time AxpyZ.stepTime TrimZ.time IntDiv.time
      IntNeg.time IntMul.time IntAdd.time
    ring_nf
    omega
  omega

set_option maxHeartbeats 1000000 in
/-- **The memory bound is polynomial**: `alloc Lq Lg Kq Kg ≤ 20 (P + 1)⁵` for all four parameters
at most `P`. -/
theorem alloc_le_poly {Lq Lg Kq Kg P : ℕ} (hLq : Lq ≤ P) (hLg : Lg ≤ P) (hKq : Kq ≤ P)
    (hKg : Kg ≤ P) : alloc Lq Lg Kq Kg ≤ 20 * (P + 1) ^ 5 := by
  have h₁ := alloc_mono hLq hLg hKq hKg
  have h₂ : alloc P P P P ≤ 20 * (P + 1) ^ 5 := by
    have e₁ := divExactZW_alloc_le P P P
    have e₂ := mulZ_alloc_le P P (DivExactZW.bitBound P P P) P
    have e₃ := axpyZ_alloc_le (P + P) P (DivExactZW.bitBound P P P + P + P) 1
    have e₄ : alloc P P P P ≤ (8 + P * (2 + (IntDiv.alloc (DivExactZW.bitBound P P P + 1)
        (DivExactZW.bitBound P P P + 1) (P + 1) + IntNeg.alloc (DivExactZW.bitBound P P P + 1) +
        axAllocBound P (DivExactZW.bitBound P P P) 1 (DivExactZW.bitBound P P P) +
        axAllocBound P (DivExactZW.bitBound P P P) P (DivExactZW.bitBound P P P)))) +
        (4 + P * (axAllocBound (P + P + 1) 0 (MulZ.bitBound P (DivExactZW.bitBound P P P) P) 1 +
          axAllocBound (P + P + 1) (MulZ.bitBound P (DivExactZW.bitBound P P P) P) P
            (DivExactZW.bitBound P P P))) +
        axAllocBound (P + P) P (DivExactZW.bitBound P P P + P + P) 1 + 5 := by
      unfold alloc
      omega
    have e₅ : (8 + P * (2 + (IntDiv.alloc (DivExactZW.bitBound P P P + 1)
        (DivExactZW.bitBound P P P + 1) (P + 1) + IntNeg.alloc (DivExactZW.bitBound P P P + 1) +
        axAllocBound P (DivExactZW.bitBound P P P) 1 (DivExactZW.bitBound P P P) +
        axAllocBound P (DivExactZW.bitBound P P P) P (DivExactZW.bitBound P P P)))) +
        (4 + P * (axAllocBound (P + P + 1) 0 (MulZ.bitBound P (DivExactZW.bitBound P P P) P) 1 +
          axAllocBound (P + P + 1) (MulZ.bitBound P (DivExactZW.bitBound P P P) P) P
            (DivExactZW.bitBound P P P))) +
        axAllocBound (P + P) P (DivExactZW.bitBound P P P + P + P) 1 + 5 ≤ 20 * (P + 1) ^ 5 := by
      unfold axAllocBound IntDiv.alloc IntNeg.alloc DivExactZW.bitBound MulZ.bitBound
      ring_nf
      omega
    omega
  omega

end DvdZTestW

/-! ### Repeated division by one factor -/

namespace TrialDivOneW

/-- `trialDivOne q fuel g` collects at most `fuel` copies of `q`. -/
theorem length_trialDivOne_fst_le (q : List ℤ) :
    ∀ (fuel : ℕ) (g : List ℤ), (trialDivOne q fuel g).1.length ≤ fuel
  | 0, g => by simp [trialDivOne]
  | fuel + 1, g => by
    simp only [trialDivOne]
    split_ifs
    · rw [List.length_cons]
      exact Nat.succ_le_succ (length_trialDivOne_fst_le q fuel _)
    · simp

/-- One step of `trialDivOne`. -/
theorem trialDivOne_succ (q : List ℤ) (m : ℕ) (G : List ℤ) :
    trialDivOne q (m + 1) G = if dvdZTest q G = true then
      (q :: (trialDivOne q m (divExactZ G q)).1, (trialDivOne q m (divExactZ G q)).2)
    else ([], G) := rfl

/-- The entries of a divisor of `f` have at most `c = coeffBits (deg f) (⌊log₂ ‖f‖₁⌋)` bits
(`sz_coeffBits`): they are below `2 ^ (c + 1)`. -/
theorem bound_of_dvd {fp G : List ℤ} (hfp0 : toPoly fp ≠ 0) (hG : toPoly G ∣ toPoly fp) :
    IntListBound G (coeffBits (deg fp) (Nat.log 2 (normOne fp)) + 1) :=
  DivExactZW.intListBound_of_log_le (sz_coeffBits hfp0 hG)

/-- Input: the factor `q` (`IntListAt`; preserved). -/
abbrev pq : Fin 122 := 105
/-- Input: the fuel (preserved). -/
abbrev fuel : Fin 122 := 106
/-- Input: the integer list `g` (`IntListAt`; preserved). -/
abbrev pg : Fin 122 := 107
/-- The radix (preserved). -/
abbrev beta : Fin 122 := 108
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 122 := 109
/-- The frontier. -/
abbrev frontier : Fin 122 := 110
/-- Output: the address of the copies of `q` (`IntListListAt`). -/
abbrev res : Fin 122 := 111
/-- Output: the address of the cofactor (`IntListAt`). -/
abbrev cof : Fin 122 := 112
/-- Constant one. -/
abbrev one : Fin 122 := 113
/-- Constant zero. -/
abbrev zero : Fin 122 := 114
/-- The loop index. -/
abbrev tt : Fin 122 := 115
/-- `1` while every test succeeded, else `0`. -/
abbrev go : Fin 122 := 116
/-- The number of successful divisions. -/
abbrev cnt : Fin 122 := 117
/-- The answer of `DvdZTestW`. -/
abbrev ok : Fin 122 := 118
/-- The quotient of `DvdZTestW`. -/
abbrev quo : Fin 122 := 119
/-- Address scratch. -/
abbrev addr : Fin 122 := 120
/-- The index of the copies. -/
abbrev jj : Fin 122 := 121

/-- The bank of `DvdZTestW`. -/
theorem h105 : 105 ≤ 122 := by norm_num

/-- A register outside the bank of `DvdZTestW`. -/
theorem nb (j : Fin 122) (hj : 105 ≤ j.val := by decide) : ∀ i, natBank h105 i ≠ j :=
  fun i => natBank_ne h105 hj i

/-- One step: while every test succeeded, test `q ∣ g` (`DvdZTestW`) and divide on success. -/
def body : Code .standard 122 := ram[
  if zero < go then [
    ⟪DvdZTestW.call h105 pq cof beta half frontier ok quo⟫;
    if zero < ok then [ cnt ← cnt + one; cof ← quo ] else [ go ← #0 ] ]
  else [ go ← go ];
  tt ← tt + one ]

/-- One copy of the pointer to `q`. -/
def rep : Code .standard 122 := ram[
  addr ← res + jj; addr ← addr + one; *addr ← pq; jj ← jj + one ]

/-- **The trial divisions by one factor** `trialDivOne q fuel g`: `fuel` steps, then the list of
the `cnt` copies of `q` at the frontier. -/
def program : Code .standard 122 := ram[
  one ← #1; zero ← #0; cof ← pg; go ← #1; cnt ← #0; tt ← #0;
  while tt < fuel do [ ⟪body⟫ ];
  res ← frontier; *res ← cnt; jj ← #0;
  while jj < cnt do [ ⟪rep⟫ ];
  addr ← res + cnt; frontier ← addr + one ]

/-- The instruction bound of one step, for divisors of length at most `L` whose entries have at
most `c` bits. -/
def stepTime (L c : ℕ) : ℕ := DvdZTestW.time L L (c + 1) (c + 1) + 13

/-- The instruction bound for the fuel `T`. -/
def time (T L c : ℕ) : ℕ := T * (stepTime L c + 8) + 15

/-- The cells allocated for the fuel `T`. -/
def alloc (T L c : ℕ) : ℕ := T * DvdZTestW.alloc L L (c + 1) (c + 1) + T + 1

/-- The invariant after `n` steps: the cofactor `G` divides `f`, and `trialDivOne q T g` is
`cnt` copies of `q` followed by the rest of the computation from `G` (while `go = 1`), or `cnt`
copies of `q` and `G` (once a test failed). -/
def Inv (w Aq T Ag f E : ℕ) (M₀ : ℕ → ℕ) (q g fp : List ℤ) (n : ℕ) (y : Data 122) : Prop :=
  y.regs pq = Aq ∧ y.regs fuel = T ∧ y.regs pg = Ag ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + n * E ∧ (∀ a < f, y.mem a = M₀ a) ∧
    y.regs cnt ≤ n ∧ (y.regs go = 0 ∨ y.regs go = 1) ∧
    ∃ G : List ℤ, IntListAt w y.mem (y.regs cof) G (y.regs frontier) ∧
      toPoly G ∣ toPoly fp ∧ G.length ≤ fp.length ∧
      trialDivOne q T g = if y.regs go = 1 then
        (List.replicate (y.regs cnt) q ++ (trialDivOne q (T - n) G).1,
          (trialDivOne q (T - n) G).2)
      else (List.replicate (y.regs cnt) q, G)

/-- **One step** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {q g fp : List ℤ} {Aq T Ag f L c : ℕ} {M₀ : ℕ → ℕ}
    (hq : IntListAt w M₀ Aq q f) (hfp0 : toPoly fp ≠ 0) (hqd : toPoly q ∣ toPoly fp)
    (hql : q.length ≤ fp.length) (hq0 : toPoly q ≠ 0) (hL : fp.length = L)
    (hc : coeffBits (deg fp) (Nat.log 2 (normOne fp)) = c) (hfit : Fits w (f + alloc T L c))
    (y : Data 122)
    (hy : Inv w Aq T Ag f (DvdZTestW.alloc L L (c + 1) (c + 1)) M₀ q g fp (y.regs tt) y)
    (hn : y.regs tt < T) :
    ∃ z, ExecWithin w body y z (stepTime L c) ∧
      Inv w Aq T Ag f (DvdZTestW.alloc L L (c + 1) (c + 1)) M₀ q g fp (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨hpq, hT, hpg, hbeta, hhalf, hone, hzero, hF₀, hFn, hM, hcnt, hgo, G, hG, hGd, hGl,
    hlev⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs tt = n := ⟨_, rfl⟩
  rw [hnv] at hn hFn hcnt hlev ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hF₀ hFn hG
  obtain ⟨E, hE⟩ : ∃ E, DvdZTestW.alloc L L (c + 1) (c + 1) = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  have hfit' : Fits w (f + (T * E + T + 1)) := by
    have : alloc T L c = T * E + T + 1 := by rw [alloc, hE]
    rw [← this]
    exact hfit
  have hnext : (n + 1) * E ≤ T * E := Nat.mul_le_mul_right E hn
  have hstep : (n + 1) * E = n * E + E := by ring
  have h1 : Fits w 1 := fits_one (by omega)
  have hfn : Fits w (n + 1) := hfit'.of_le (by omega)
  have hTn : T - n = T - (n + 1) + 1 := by omega
  unfold body stepTime
  rcases hgo with hgo | hgo
  · -- a test failed: nothing changes
    wram_exec [hzero, hgo, hnv, hone]
    refine ⟨?_, by wram_simp⟩
    unfold Inv
    wram_simp [hpq, hT, hpg, hbeta, hhalf, hone, hzero, hFe, hgo]
    rw [hgo, ite_eq_right (by omega)] at hlev
    exact ⟨by omega, by omega, hM, by omega, Or.inl trivial, G, hG, hGd, hGl, hlev⟩
  · -- the test of `q ∣ G`
    rw [hgo, ite_eq_left rfl, hTn, trialDivOne_succ] at hlev
    have hGK := bound_of_dvd hfp0 hGd
    have hqK := bound_of_dvd hfp0 hqd
    rw [hc] at hGK hqK
    have hDt := DvdZTestW.time_mono (hql.trans hL.le) (hGl.trans hL.le) (le_refl (c + 1))
      (le_refl (c + 1))
    have hDa := DvdZTestW.alloc_mono (hql.trans hL.le) (hGl.trans hL.le) (le_refl (c + 1))
      (le_refl (c + 1))
    rw [hE] at hDa
    have hqF : IntListAt w y.mem Aq q F := (hq.mono_mem hM).mono hF₀
    wram_exec [hzero, hgo]
    wram_call (DvdZTestW.call_exec h105 (nb cof) (nb beta) (nb half) (nb frontier) (nb ok)
      (nb quo) (by decide) (by decide) (by decide) hw y (q := q) (g := G) (f := F) (Kq := c + 1)
      (Kg := c + 1) hbeta hhalf hFe (by rw [hpq]; exact hqF) hG hqK hGK
      (hfit'.of_le (by omega)))
      with y₂ ⟨hok₂, hlo₂, hQ₂, hFlo₂, hFhi₂, hm₂, hout₂⟩
    have hreg₂ (r : Fin 122) (hr : 105 ≤ r.val := by decide) (b₁ : r ≠ ok := by decide)
        (b₂ : r ≠ quo := by decide) (b₃ : r ≠ frontier := by decide) : y₂.regs r = y.regs r :=
      hout₂ r (nb r hr) b₁ b₂ b₃
    obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
    rw [hF₂e] at hQ₂ hFlo₂ hFhi₂
    have hmy : ∀ a < F, y₂.mem a = y.mem a := hm₂
    by_cases hd : dvdZTest q G = true
    · -- success: divide
      rw [ite_eq_left hd] at hok₂ hlev
      have hdvd := (dvdZTest_iff hq0 G).1 hd
      have hspec := divExactZ_spec hq0 hdvd
      have hcnt₂ : y₂.regs cnt ≤ n := by rw [hreg₂ cnt]; exact hcnt
      have hfc : Fits w (y₂.regs cnt + 1) := hfit'.of_le (by omega)
      wram_exec [hreg₂ zero, hzero, hok₂, hreg₂ one, hone, hreg₂ tt, hnv]
      refine ⟨?_, by wram_simp⟩
      unfold Inv
      wram_simp [hreg₂ pq, hpq, hreg₂ fuel, hT, hreg₂ pg, hpg, hreg₂ beta, hbeta, hreg₂ half,
        hhalf, hreg₂ one, hone, hreg₂ zero, hzero, hF₂e, hreg₂ go, hgo]
      refine ⟨by omega, by omega, fun a ha => by rw [hmy a (by omega), hM a ha], by omega,
        Or.inr trivial, divExactZ G q, hQ₂, (Dvd.intro _ hspec.symm).trans hGd,
        ((length_divExactZ_le G q).trans (Nat.sub_le _ _)).trans hGl, ?_⟩
      rw [hlev, hreg₂ cnt, List.replicate_succ', List.append_assoc, List.singleton_append]
    · -- failure: stop
      have hd' : dvdZTest q G = false := by simpa using hd
      rw [ite_eq_right hd] at hok₂ hlev
      wram_exec [hreg₂ zero, hzero, hok₂, hreg₂ one, hone, hreg₂ tt, hnv]
      refine ⟨?_, by wram_simp⟩
      unfold Inv
      wram_simp [hreg₂ pq, hpq, hreg₂ fuel, hT, hreg₂ pg, hpg, hreg₂ beta, hbeta, hreg₂ half,
        hhalf, hreg₂ one, hone, hreg₂ zero, hzero, hF₂e, hreg₂ cnt, hreg₂ cof]
      refine ⟨by omega, by omega, fun a ha => by rw [hmy a (by omega), hM a ha], by omega,
        Or.inl trivial, G, (hG.mono_mem hmy).mono hFlo₂, hGd, hGl, ?_⟩
      rw [hlev, List.append_nil]

/-- The invariant of the copies of the pointer to `q`. -/
def RepInv (w Aq R k C F T Ag : ℕ) (M : ℕ → ℕ) (n : ℕ) (y : Data 122) : Prop :=
  y.regs res = R ∧ y.regs pq = Aq ∧ y.regs one = 1 ∧ y.regs cnt = k ∧ y.regs cof = C ∧
    y.regs frontier = F ∧ y.regs fuel = T ∧ y.regs pg = Ag ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ (∀ a < R + 1, y.mem a = M a) ∧ ∀ j < n, y.mem (R + 1 + j) = Aq

/-- **One copy** keeps the invariant. -/
theorem rep_step {w : ℕ} {Aq R k C F T Ag : ℕ} {M : ℕ → ℕ} (hfit : Fits w (R + k + 1))
    (y : Data 122) (hy : RepInv w Aq R k C F T Ag M (y.regs jj) y) (hn : y.regs jj < k) :
    ∃ z, ExecWithin w rep y z 4 ∧ RepInv w Aq R k C F T Ag M (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hres, hpq, hone, hcnt, hcof, hfr, hT, hpg, hbeta, hhalf, hM, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs jj = n := ⟨_, rfl⟩
  rw [hnv] at hn hdone ⊢
  have hfa : Fits w (R + n + 1) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold rep
  wram_exec [hres, hnv, hone, hpq]
  refine ⟨?_, by wram_simp⟩
  unfold RepInv
  wram_simp [hres, hpq, hone, hcnt, hcof, hfr, hT, hpg, hbeta, hhalf]
  simp only [Data.write_mem, Data.set_mem]
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact hM a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hdone j hj
    · rw [show R + 1 + j = R + j + 1 by omega, Function.update_self]

/-- **The trial divisions by one factor on the word RAM.** For integer lists `q` at `pq` and `g`
at `pg` (`IntListAt`) below the frontier `f`, the fuel `T` in `fuel`, the radix in `beta` and
`w / 2` in `half`, and a ghost polynomial `fp ≠ 0` with `q ∣ fp`, `q ≠ 0`, `g ∣ fp` and
`|q|, |g| ≤ |fp|` (the hypotheses of `sz_callsTrialOne_bound`), the program writes
`(trialDivOne q T g).1` (`IntListListAt`; at most `T` copies of the pointer to `q`) at the address
in `res` and leaves the address of `(trialDivOne q T g).2` (`IntListAt`) in `cof`, advancing the
frontier to at most `f + alloc T |fp| c`, within `time T |fp| c` instructions, for
`c = coeffBits (deg fp) ⌊log₂ ‖fp‖₁⌋`. Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 122) {q g fp : List ℤ} {f T : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hT : x.regs fuel = T) (hq : IntListAt w x.mem (x.regs pq) q f)
    (hg : IntListAt w x.mem (x.regs pg) g f) (hfp0 : toPoly fp ≠ 0) (hqd : toPoly q ∣ toPoly fp)
    (hql : q.length ≤ fp.length) (hq0 : toPoly q ≠ 0) (hgd : toPoly g ∣ toPoly fp)
    (hgl : g.length ≤ fp.length)
    (hfit : Fits w (f + alloc T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))))) :
    ∃ y, ExecWithin w program x y
        (time T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp)))) ∧
      IntListListAt w y.mem (y.regs res) (trialDivOne q T g).1 (y.regs frontier) ∧
      IntListAt w y.mem (y.regs cof) (trialDivOne q T g).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pq = x.regs pq ∧ y.regs fuel = T ∧
      y.regs pg = x.regs pg ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨Aq, hAq⟩ : ∃ A, x.regs pq = A := ⟨_, rfl⟩
  obtain ⟨Ag, hAg⟩ : ∃ A, x.regs pg = A := ⟨_, rfl⟩
  rw [hAq] at hq ⊢
  rw [hAg] at hg ⊢
  obtain ⟨L, hL⟩ : ∃ L, fp.length = L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, coeffBits (deg fp) (Nat.log 2 (normOne fp)) = c := ⟨_, rfl⟩
  rw [hL, hc] at hfit ⊢
  obtain ⟨E, hE⟩ : ∃ E, DvdZTestW.alloc L L (c + 1) (c + 1) = E := ⟨_, rfl⟩
  have hfit' : Fits w (f + (T * E + T + 1)) := by
    have : alloc T L c = T * E + T + 1 := by rw [alloc, hE]
    rw [← this]
    exact hfit
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hAg]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w Aq T Ag f (DvdZTestW.alloc L L (c + 1) (c + 1)) x.mem q g fp (x₀.regs tt)
      x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hAq, hT, hAg, hbeta, hhalf, hf]
    exact ⟨le_rfl, by omega, fun a ha => trivial, Or.inr trivial, g, hg, hgd, hgl, by simp⟩
  have hi₀ : x₀.regs tt = 0 := by subst hx₀; wram_simp
  obtain ⟨y₁, hy₁, hyI₁, -⟩ := ExecWithin.loop_count (index := tt) (limit := fuel) (N := T)
    (T := stepTime L c) (body := body)
    (fun n z => Inv w Aq T Ag f (DvdZTestW.alloc L L (c + 1) (c + 1)) x.mem q g fp n z)
    (fun z hz => hz.2.1)
    (fun z hz hn => body_step hw hq hfp0 hqd hql hq0 hL hc hfit z hz hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hpq₁, hT₁, hpg₁, hbeta₁, hhalf₁, hone₁, -, hF₀₁, hFn₁, hM₁, hcnt₁, hgo₁, G, hG₁, -, -,
    hlev₁⟩ := hyI₁
  have hfin : trialDivOne q T g = (List.replicate (y₁.regs cnt) q, G) := by
    rcases hgo₁ with h | h
    · rw [h, ite_eq_right (by omega)] at hlev₁
      exact hlev₁
    · rw [h, ite_eq_left rfl, Nat.sub_self] at hlev₁
      rw [hlev₁]
      simp [trialDivOne]
  obtain ⟨k, hk⟩ : ∃ k, y₁.regs cnt = k := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, y₁.regs frontier = R := ⟨_, rfl⟩
  rw [hk] at hfin hcnt₁
  rw [hR] at hF₀₁ hFn₁ hG₁
  rw [hE] at hFn₁
  have hfR : Fits w (R + k + 1) := hfit'.of_le (by omega)
  have hfR1 : Fits w (R + k) := hfit'.of_le (by omega)
  wram_exec [hR, hk]
  refine WP.name fun x₂ hx₂ => ?_
  have hI₂ : RepInv w Aq R k (y₁.regs cof) R T Ag (Function.update y₁.mem R k) (x₂.regs jj)
      x₂ := by
    subst hx₂
    unfold RepInv
    wram_simp [hk, hR, hpq₁, hone₁, hT₁, hpg₁, hbeta₁, hhalf₁]
    exact ⟨fun a ha => rfl, fun j hj => hj.elim⟩
  have hj₀ : x₂.regs jj = 0 := by subst hx₂; wram_simp
  obtain ⟨y₂, hy₂, hyI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := cnt) (N := k)
    (T := 4) (body := rep)
    (fun n z => RepInv w Aq R k (y₁.regs cof) R T Ag (Function.update y₁.mem R k) n z)
    (fun z hz => hz.2.2.2.1) (fun z hz hn => rep_step hfR z hz hn) (by omega) hI₂
  rw [hj₀, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hres₂, hpq₂, hone₂, hcnt₂, hcof₂, -, hT₂, hpg₂, hbeta₂, hhalf₂, hM₂, hdone₂⟩ := hyI₂
  wram_exec [hres₂, hcnt₂, hone₂]
  have hmem : ∀ a < R, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hM₂ a (by omega), Function.update_of_ne (by omega)]
  have hmemf : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem a (by omega), hM₁ a ha]
  have hkT : k * 6 ≤ T * 6 := Nat.mul_le_mul_right 6 hcnt₁
  have hTs : T * (stepTime L c + 8) = T * (stepTime L c + 2) + T * 6 := by ring
  refine ⟨by unfold time; omega, ?_, ?_, by wram_simp; omega,
    by wram_simp; rw [alloc, hE]; omega, fun a ha => by wram_simp; exact hmemf a ha,
    by wram_simp [hpq₂], by wram_simp [hT₂], by wram_simp [hpg₂], by wram_simp [hbeta₂],
    by wram_simp [hhalf₂]⟩
  · wram_simp [hres₂]
    rw [hfin]
    refine ⟨by simp, by rw [hM₂ R (by omega), Function.update_self, List.length_replicate],
      fun j hj => ?_⟩
    rw [List.length_replicate] at hj
    rw [hdone₂ j hj, List.getElem_replicate]
    exact (hq.mono_mem hmemf).mono (by omega)
  · wram_simp [hcof₂]
    rw [hfin]
    exact (hG₁.mono_mem hmem).mono (by omega)

/-- `TrialDivOneW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g' : Fin 122 → Fin r) (hg' : g'.Injective) (hw : 2 ≤ w)
    (x : Data r) {q g fp : List ℤ} {f T : ℕ} (hbeta : x.regs (g' beta) = radix w)
    (hhalf : x.regs (g' half) = w / 2) (hf : x.regs (g' frontier) = f)
    (hT : x.regs (g' fuel) = T) (hq : IntListAt w x.mem (x.regs (g' pq)) q f)
    (hg : IntListAt w x.mem (x.regs (g' pg)) g f) (hfp0 : toPoly fp ≠ 0)
    (hqd : toPoly q ∣ toPoly fp) (hql : q.length ≤ fp.length) (hq0 : toPoly q ≠ 0)
    (hgd : toPoly g ∣ toPoly fp) (hgl : g.length ≤ fp.length)
    (hfit : Fits w (f + alloc T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))))) :
    ∃ y, ExecWithin w (program.rename g') x y
        (time T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp)))) ∧
      IntListListAt w y.mem (y.regs (g' res)) (trialDivOne q T g).1 (y.regs (g' frontier)) ∧
      IntListAt w y.mem (y.regs (g' cof)) (trialDivOne q T g).2 (y.regs (g' frontier)) ∧
      f ≤ y.regs (g' frontier) ∧
      y.regs (g' frontier) ≤ f + alloc T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g' pq) = x.regs (g' pq) ∧ y.regs (g' fuel) = T ∧
      y.regs (g' pg) = x.regs (g' pg) ∧ y.regs (g' beta) = radix w ∧
      y.regs (g' half) = w / 2 ∧ ∀ j, (∀ i, g' i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg'
      (exec hw (x.comap g') hbeta hhalf hf hT hq hg hfp0 hqd hql hq0 hgd hgl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- Call `TrialDivOneW.program` in the bank `0, …, 121` of a file of `n ≥ 122` registers: copy the
arguments from `rpq, rfuel, rpg, rbeta, rhalf, rfr`, run, copy the address of the copies of `q` to
`rres`, the address of the cofactor to `rcof` and the new frontier to `rfr`. -/
def call {n : ℕ} (h : 122 ≤ n) (rpq rfuel rpg rbeta rhalf rfr rres rcof : Fin n) :
    Code .standard n :=
  let g := natBank h
  let bpq := g pq; let bfuel := g fuel; let bpg := g pg; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res; let bcof := g cof
  ram[ bpq ← rpq; bfuel ← rfuel; bpg ← rpg; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rcof ← bcof; rfr ← bfr ]

/-- **Calling the trial divisions by one factor.** `TrialDivOneW.exec` through `call`, for caller
registers outside the bank: the copies of `q` (`IntListListAt`) at the address in `rres`, the
cofactor (`IntListAt`) at the address in `rcof`, the new frontier in `rfr`; every register outside
the bank other than `rres`, `rcof`, `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 122 ≤ n) {rpq rfuel rpg rbeta rhalf rfr rres rcof : Fin n}
    (hrfuel : ∀ i, natBank h i ≠ rfuel) (hrpg : ∀ i, natBank h i ≠ rpg)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres)
    (hrcof : ∀ i, natBank h i ≠ rcof) (h₁ : rres ≠ rcof) (h₂ : rres ≠ rfr) (h₃ : rcof ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {q g fp : List ℤ} {f T : ℕ} (hbeta : x.regs rbeta = radix w)
    (hhalf : x.regs rhalf = w / 2) (hf : x.regs rfr = f) (hT : x.regs rfuel = T)
    (hq : IntListAt w x.mem (x.regs rpq) q f) (hg : IntListAt w x.mem (x.regs rpg) g f)
    (hfp0 : toPoly fp ≠ 0) (hqd : toPoly q ∣ toPoly fp) (hql : q.length ≤ fp.length)
    (hq0 : toPoly q ≠ 0) (hgd : toPoly g ∣ toPoly fp) (hgl : g.length ≤ fp.length)
    (hfit : Fits w (f + alloc T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))))) :
    ∃ y, ExecWithin w (call h rpq rfuel rpg rbeta rhalf rfr rres rcof) x y
        (time T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))) + 9) ∧
      IntListListAt w y.mem (y.regs rres) (trialDivOne q T g).1 (y.regs rfr) ∧
      IntListAt w y.mem (y.regs rcof) (trialDivOne q T g).2 (y.regs rfr) ∧ f ≤ y.regs rfr ∧
      y.regs rfr ≤ f + alloc T fp.length (coeffBits (deg fp) (Nat.log 2 (normOne fp))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rcof → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₄ : x₁.regs (natBank h fuel) = T := by subst hx₁; wram_simp [hT]
  have e₅ : x₁.regs (natBank h pq) = x.regs rpq := by subst hx₁; wram_simp
  have e₆ : x₁.regs (natBank h pg) = x.regs rpg := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (TrialDivOneW.exec hw (x₁.comap (natBank h)) (q := q) (g := g) (fp := fp) (f := f)
    (T := T) e₁ e₂ e₃ e₄
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pq)) q f; rw [em₁, e₅]; exact hq)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pg)) g f; rw [em₁, e₆]; exact hg)
    hfp0 hqd hql hq0 hgd hgl hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hcof, hlo, hhi, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hcof, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun a ha => ?_, fun j hj b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-- `TrialDivOneW.time` is monotone. -/
theorem time_mono {T T' L L' c c' : ℕ} (hT : T ≤ T') (hL : L ≤ L') (hc : c ≤ c') :
    time T L c ≤ time T' L' c' := by
  unfold time stepTime
  have h₁ := DvdZTestW.time_mono hL hL (show c + 1 ≤ c' + 1 by omega)
    (show c + 1 ≤ c' + 1 by omega)
  have := Nat.mul_le_mul hT (show DvdZTestW.time L L (c + 1) (c + 1) + 13 + 8 ≤
    DvdZTestW.time L' L' (c' + 1) (c' + 1) + 13 + 8 by omega)
  omega

/-- `TrialDivOneW.alloc` is monotone. -/
theorem alloc_mono {T T' L L' c c' : ℕ} (hT : T ≤ T') (hL : L ≤ L') (hc : c ≤ c') :
    alloc T L c ≤ alloc T' L' c' := by
  unfold alloc
  have h₁ := DvdZTestW.alloc_mono hL hL (show c + 1 ≤ c' + 1 by omega)
    (show c + 1 ≤ c' + 1 by omega)
  have := Nat.mul_le_mul hT h₁
  omega

/-- `(P + 2)⁵ ≤ 32 (P + 1)⁵`. -/
theorem pow_five_succ_le (P : ℕ) : (P + 1 + 1) ^ 5 ≤ 32 * (P + 1) ^ 5 := by
  calc (P + 1 + 1) ^ 5 ≤ (2 * (P + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ = 32 * (P + 1) ^ 5 := by ring

/-- **The instruction bound is polynomial**: `time T L c ≤ 17000 (P + 1)⁶` for `T, L, c ≤ P`. -/
theorem time_le_poly {T L c P : ℕ} (hT : T ≤ P) (hL : L ≤ P) (hc : c ≤ P) :
    time T L c ≤ 17000 * (P + 1) ^ 6 := by
  have h₁ := DvdZTestW.time_le_poly (P := P + 1) (Lq := L) (Lg := L) (Kq := c + 1) (Kg := c + 1)
    (by omega) (by omega) (by omega) (by omega)
  have h₂ := pow_five_succ_le P
  have h₃ : T * (stepTime L c + 8) ≤ (P + 1) * (16000 * (P + 1) ^ 5 + 21) :=
    Nat.mul_le_mul (by omega) (by unfold stepTime; omega)
  have h₄ : (P + 1) * (16000 * (P + 1) ^ 5 + 21) = 16000 * (P + 1) ^ 6 + 21 * (P + 1) := by ring
  have h₅ : P + 1 ≤ (P + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  unfold time
  omega

/-- **The memory bound is polynomial**: `alloc T L c ≤ 650 (P + 1)⁶` for `T, L, c ≤ P`. -/
theorem alloc_le_poly {T L c P : ℕ} (hT : T ≤ P) (hL : L ≤ P) (hc : c ≤ P) :
    alloc T L c ≤ 650 * (P + 1) ^ 6 := by
  have h₁ := DvdZTestW.alloc_le_poly (P := P + 1) (Lq := L) (Lg := L) (Kq := c + 1)
    (Kg := c + 1) (by omega) (by omega) (by omega) (by omega)
  have h₂ := pow_five_succ_le P
  have h₃ : T * DvdZTestW.alloc L L (c + 1) (c + 1) ≤ (P + 1) * (640 * (P + 1) ^ 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₄ : (P + 1) * (640 * (P + 1) ^ 5) = 640 * (P + 1) ^ 6 := by ring
  have h₅ : P + 1 ≤ (P + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  unfold alloc
  omega

end TrialDivOneW

end ShortestVectorLIP.WordRAM
