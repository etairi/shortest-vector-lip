import ShortestVectorLIP.WordRAM.FactorLLL82.GcdPrim
import ShortestVectorLIP.WordRAM.FactorLA.DerivW

/-!
# The first step of algorithm (3.5) of [LLL82] on the word RAM

"Suppose now that `R(f, f′) = 0`, let `g` be the gcd of `f` and `f′` in `ℤ[X]`, and put
`f₀ = f/g`" ([LLL82, (3.5)]). At Level F this is `Factoring.sqfDecomp f`
(`Factoring/Resultant.lean`): for `R(f, f′) = 0`, `g = gcdPrim [f, derivL f]` and
`f₀ = trim (divExactZ f g)`. This file computes both on the word RAM, from `DerivW`, `GcdPrimW`,
`DivExactZW` and `TrimListW`. No numbered statement of the paper is proved here.

## The program

`SqfDecompW.program` (`164` registers; the callees in the bank `0, …, 145`): the derivative
(`DerivW`), the list `[f, f′]` (three cells at the frontier), its gcd (`GcdPrimW`, under the bounds
`Factoring.sz_sqf_gcdTable_bound` of the recorded elimination of `gcdTable [f, f′]`), the exact
division `f / g` (`DivExactZW`) and its trimmed copy (`TrimListW`).

## Costs

With `n = deg f`, `λ = ⌊log₂ ‖f‖₁⌋`, `L = |f|` and `c = coeffBits n λ` (Mignotte's bound on the
coefficients of the divisors `f`, `g` of `f`, `Factoring.sz_coeffBits`), the program runs within
`time n λ L = DerivW.time L (c + 1) + GcdPrimW.time 2 L (bareissBits n λ) +
DivExactZW.time L L (c + 1) (c + 1) + TrimListW.time L + 60` instructions.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

/-- Entries with at most `c` bits, `⌊log₂ |a|⌋ ≤ c`, are below `2 ^ (c + 1)`. -/
theorem intListBound_of_log_le {l : List ℤ} {c : ℕ} (h : ∀ a ∈ l, Nat.log 2 a.natAbs ≤ c) :
    IntListBound l (c + 1) := fun a ha =>
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
    (Nat.pow_le_pow_right (by norm_num) (by have := h a ha; omega))

namespace SqfDecompW

/-! ### Level-F facts -/

/-- For a primitive `f` of positive degree with `R(f, f′) = 0`, the gcd `g = gcdPrim [f, f′]`
divides `f`. -/
theorem gcd_dvd {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f = 0) : toPoly (gcdPrim [f, derivL f]) ∣ toPoly f := by
  have h := (sqfDecomp_spec hf hn).2.2.2.2.2.1
  rwa [sqfDecomp, ite_eq_left hR] at h

/-- The gcd `g` has at most `|f|` entries. -/
theorem gcd_length_le {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f = 0) : (gcdPrim [f, derivL f]).length ≤ f.length := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hnL : deg f + 1 ≤ f.length := deg_lt_length (fun h' => hf0 ((trim_eq_nil_iff f).1 h'))
  have hg := gcd_dvd hf hn hR
  rw [gcdPrim] at hg ⊢
  rw [toPoly_trim] at hg
  exact (sz_length_trim_le hf0 hg).trans hnL

/-! ### The program -/

/-- Bank register `DerivW.pa`. -/
abbrev dPa : Fin 164 := 36
/-- Bank register `DerivW.beta`. -/
abbrev dBeta : Fin 164 := 37
/-- Bank register `DerivW.frontier`. -/
abbrev dFrontier : Fin 164 := 38
/-- Bank register `DerivW.res`. -/
abbrev dRes : Fin 164 := 39
/-- Input: the list `f` (preserved). -/
abbrev pf : Fin 164 := 146
/-- The radix (preserved). -/
abbrev beta : Fin 164 := 147
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 164 := 148
/-- The frontier. -/
abbrev frontier : Fin 164 := 149
/-- Output: the address of `g = gcdPrim [f, f′]`. -/
abbrev rg : Fin 164 := 150
/-- Output: the address of `f₀ = trim (divExactZ f g)`. -/
abbrev rf0 : Fin 164 := 151
/-- The address of `f′`. -/
abbrev pd : Fin 164 := 152
/-- The address of the list `[f, f′]`. -/
abbrev pp : Fin 164 := 153
/-- The length of `f`. -/
abbrev lf : Fin 164 := 154
/-- The length of `g`. -/
abbrev lg : Fin 164 := 155
/-- The address of the quotient `divExactZ f g`. -/
abbrev pq : Fin 164 := 156
/-- Its length. -/
abbrev lq : Fin 164 := 157
/-- The trimmed length (unused). -/
abbrev tl : Fin 164 := 158
/-- The pointer to the leading coefficient (unused). -/
abbrev ld : Fin 164 := 159
/-- The degree (unused). -/
abbrev dg : Fin 164 := 160
/-- Constant one. -/
abbrev one : Fin 164 := 161
/-- Constant two. -/
abbrev two : Fin 164 := 162
/-- Address scratch. -/
abbrev addr : Fin 164 := 163

/-- The bank of `DerivW`. -/
theorem h48 : 48 ≤ 164 := by norm_num
/-- The bank of `GcdPrimW`. -/
theorem h146 : 146 ≤ 164 := by norm_num
/-- The bank of `DivExactZW`. -/
theorem h84 : 84 ≤ 164 := by norm_num
/-- The bank of `TrimListW`. -/
theorem h20 : 20 ≤ 164 := by norm_num

/-- A register outside the bank of `GcdPrimW`. -/
theorem nb146 (j : Fin 164) (hj : 146 ≤ j.val := by decide) : ∀ i, natBank h146 i ≠ j :=
  fun i => natBank_ne h146 hj i
/-- A register outside the bank of `DivExactZW`. -/
theorem nb84 (j : Fin 164) (hj : 146 ≤ j.val := by decide) : ∀ i, natBank h84 i ≠ j :=
  fun i => natBank_ne h84 (by omega) i
/-- A register outside the bank of `TrimListW`. -/
theorem nb20 (j : Fin 164) (hj : 146 ≤ j.val := by decide) : ∀ i, natBank h20 i ≠ j :=
  fun i => natBank_ne h20 (by omega) i

/-- **The first step of (3.5) for `R(f, f′) = 0`**: `f′`, the list `[f, f′]`, its gcd `g`, the
exact division `f / g`, trimmed. -/
def program : Code .standard 164 := ram[
  dPa ← pf; dBeta ← beta; dFrontier ← frontier;
  ⟪DerivW.program.rename (natBank h48)⟫;
  pd ← dRes; frontier ← dFrontier;
  one ← #1; two ← #2; pp ← frontier; *pp ← two; addr ← pp + one; *addr ← pf;
  addr ← addr + one; *addr ← pd; frontier ← addr + one;
  ⟪GcdPrimW.call h146 pp beta half frontier rg⟫;
  lf ← *pf; lg ← *rg;
  ⟪DivExactZW.call h84 pf lf rg lg beta half frontier pq⟫;
  lq ← *pq;
  ⟪TrimListW.call h20 pq lq frontier rf0 tl ld dg⟫ ]

/-- The instruction bound, for `n = deg f`, `λ = ⌊log₂ ‖f‖₁⌋` and `L = |f|`. -/
def time (n lam L : ℕ) : ℕ :=
  DerivW.time L (coeffBits n lam + 1) + GcdPrimW.time 2 L (bareissBits n lam) +
    DivExactZW.time L L (coeffBits n lam + 1) (coeffBits n lam + 1) + TrimListW.time L + 60

/-- The cells allocated. -/
def alloc (n lam L : ℕ) : ℕ :=
  DerivW.alloc L (coeffBits n lam + 1) + 3 + GcdPrimW.alloc 2 L (bareissBits n lam) +
    DivExactZW.alloc L (coeffBits n lam + 1) (coeffBits n lam + 1) + L + 3

set_option maxHeartbeats 800000 in
/-- **The first step of (3.5) on the word RAM.** For a primitive integer list `f` of positive
degree with `R(f, f′) = 0` (`discrResAbs f = 0`) at `pf` below the frontier `F`, the program
leaves in `rg` the address of `gcdPrim [f, derivL f]` and in `rf0` that of
`trim (divExactZ f (gcdPrim [f, derivL f]))` (the two components of `sqfDecomp f`), within
`time n λ L` instructions, `n = deg f`, `λ = ⌊log₂ ‖f‖₁⌋`, `L = |f|`; the frontier stays in
`[F, F + alloc n λ L]`. Memory below `F`, `pf`, `beta` and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 164) {f : List ℤ} {F : ℕ}
    (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) (hR : discrResAbs f = 0)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpf : IntListAt w x.mem (x.regs pf) f F)
    (hfit : Fits w (F + alloc (deg f) (Nat.log 2 (normOne f)) f.length)) :
    ∃ y, ExecWithin w program x y (time (deg f) (Nat.log 2 (normOne f)) f.length) ∧
      IntListAt w y.mem (y.regs rg) (gcdPrim [f, derivL f]) (y.regs frontier) ∧
      IntListAt w y.mem (y.regs rf0) (trim (divExactZ f (gcdPrim [f, derivL f])))
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc (deg f) (Nat.log 2 (normOne f)) f.length ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs pf = x.regs pf ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  obtain ⟨n, hnv⟩ : ∃ n, deg f = n := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, Nat.log 2 (normOne f) = lam := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, f.length = L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, coeffBits n lam = c := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, bareissBits n lam = K := ⟨_, rfl⟩
  rw [hnv, hlam, hL] at hfit ⊢
  have hfit' := hfit
  unfold alloc at hfit'
  rw [hc, hK] at hfit'
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hcf : IntListBound f (c + 1) := by
    rw [← hc, ← hnv, ← hlam]; exact intListBound_of_log_le (sz_coeffBits hf0 dvd_rfl)
  have hgd := gcd_dvd hf hn hR
  have hglen : (gcdPrim [f, derivL f]).length ≤ L := hL ▸ gcd_length_le hf hn hR
  have hcg : IntListBound (gcdPrim [f, derivL f]) (c + 1) := by
    rw [← hc, ← hnv, ← hlam]; exact intListBound_of_log_le (sz_coeffBits hf0 hgd)
  have hcb : CallBound n lam L (LLLCall.bareiss (gcdTable [f, derivL f])) := by
    rw [← hnv, ← hlam, ← hL]; exact sz_sqf_gcdTable_bound hn hR
  have hqlen : (divExactZ f (gcdPrim [f, derivL f])).length ≤ L := by
    have := length_divExactZ_le f (gcdPrim [f, derivL f]); omega
  have hDt := DivExactZW.time_mono (le_refl L) hglen (le_refl (c + 1)) (le_refl (c + 1))
  have hTt := GcdPrimW.trimList_time_mono hqlen
  have hderlen : (derivL f).length ≤ L := by rw [length_derivL]; omega
  have hbsL : ∀ b ∈ [f, derivL f], b.length ≤ L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · omega
    · exact hderlen
  have htrim := length_trim_le (divExactZ f (gcdPrim [f, derivL f]))
  obtain ⟨Pf, hPf⟩ : ∃ p, x.regs pf = p := ⟨_, rfl⟩
  rw [hPf] at hpf
  have hPfF : Pf + L < F := by have := hpf.1; omega
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := hfit'.of_le (by omega)
  unfold program
  wram_exec [hPf, hbeta, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hder := DerivW.exec hw (x₁.comap (natBank h48)) (l := f) (f := F) (K := c + 1)
    (by show x₁.regs dBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs dFrontier = F; subst hx₁; wram_simp [hfr])
    (by show IntListAt w x₁.mem (x₁.regs dPa) f F; rw [em₁]; subst hx₁; wram_simp [hPf]
        exact hpf)
    hcf (by rw [hL]; exact hfit'.of_le (by omega))
  rw [hL] at hder
  wram_call hder renamed (natBank_injective _) with y₂
    ⟨⟨hres₂, hder₂, -, hF₂lo, hF₂hi, hm₂, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs dRes = F := hres₂
  replace hder₂ : IntListAt w y₂.mem F (derivL f) F₂ := hF₂e ▸ hder₂
  replace hF₂lo : F ≤ F₂ := hF₂e ▸ hF₂lo
  replace hF₂hi : F₂ ≤ F + DerivW.alloc L (c + 1) := hF₂e ▸ hF₂hi
  have hFF₂ : F < F₂ := by have := hder₂.1; omega
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 164, 48 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 164, 146 ≤ q.val → y₂.regs q = x.regs q := by
    intro q hq
    have b₁ : q ≠ dPa := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have b₂ : q ≠ dBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have b₃ : q ≠ dFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₂ q (by omega)]; subst hx₁; wram_simp
  have hf3 : Fits w (F₂ + 3) := hfit'.of_le (by omega)
  wram_exec [hres₂, hF₂e, k₂ pf (by decide), hPf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := by
    intro a ha; subst hx₃; wram_simp
  have hc0 : x₃.mem F₂ = 2 := by subst hx₃; wram_simp
  have hc1 : x₃.mem (F₂ + 1) = Pf := by subst hx₃; wram_simp
  have hc2 : x₃.mem (F₂ + 2) = F := by subst hx₃; wram_simp
  have hpair : IntListListAt w x₃.mem F₂ [f, derivL f] (F₂ + 3) := by
    refine ⟨by simp, by rw [hc0]; simp, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [show F₂ + 1 + 0 = F₂ + 1 by omega, hc1]
      exact ((hpf.mono_mem fun a ha => by rw [em₃ a (by omega), hm₂' a ha]).mono (by omega))
    · rw [show F₂ + 1 + 1 = F₂ + 2 by omega, hc2]
      exact ((hder₂.mono_mem fun a ha => em₃ a ha).mono (by omega))
  have k₃ : ∀ q : Fin 164, 146 ≤ q.val → q ≠ pd → q ≠ frontier → q ≠ one → q ≠ two →
      q ≠ pp → q ≠ addr → x₃.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆
    rw [← k₂ q hq]
    subst hx₃; wram_simp
  have k₃' (q : Fin 164) (hq : 146 ≤ q.val := by decide) (b₁ : q ≠ pd := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ one := by decide) (b₄ : q ≠ two := by decide)
      (b₅ : q ≠ pp := by decide) (b₆ : q ≠ addr := by decide) : x₃.regs q = x.regs q :=
    k₃ q hq b₁ b₂ b₃ b₄ b₅ b₆
  have hpp₃ : x₃.regs pp = F₂ := by subst hx₃; wram_simp [hF₂e]
  have hfr₃ : x₃.regs frontier = F₂ + 3 := by subst hx₃; wram_simp [hF₂e]
  wram_call (GcdPrimW.call_exec h146 (nb146 beta) (nb146 half) (nb146 frontier) (nb146 rg)
    (by decide) hw x₃ (rbs := pp) (bs := [f, derivL f]) (F := F₂ + 3) (L := L) (n := n) (lam := lam)
    (L' := L) (by rw [k₃' beta, hbeta]) (by rw [k₃' half, hhalf]) hfr₃
    (by rw [hpp₃]; exact hpair) hbsL hcb
    (by rw [hK, show [f, derivL f].length = 2 from rfl]; exact hfit'.of_le (by omega)))
    with y₄ ⟨hg₄, hF₄lo, hF₄hi, hm₄, hout₄⟩
  rw [hK] at hF₄hi
  obtain ⟨Rg, hRg⟩ : ∃ r, y₄.regs rg = r := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hRg, hF₄e] at hg₄
  rw [hF₄e] at hF₄lo hF₄hi
  rw [show [f, derivL f].length = 2 from rfl] at hF₄hi
  have g₄ : ∀ q : Fin 164, 146 ≤ q.val → q ≠ rg → q ≠ frontier → y₄.regs q = x₃.regs q :=
    fun q hq b₁ b₂ => hout₄ q (nb146 q hq) b₁ b₂
  have hm₄x : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃ a (by omega), hm₂' a ha]
  have hpf₄ : IntListAt w y₄.mem Pf f F₄ := (hpf.mono_mem fun a ha => hm₄x a ha).mono (by omega)
  have hPf₄ : y₄.regs pf = Pf := by rw [g₄ pf (by decide) (by decide) (by decide), k₃' pf, hPf]
  have hlenf : y₄.mem Pf = L := by rw [hpf₄.2.1, hL]
  have hleng : y₄.mem Rg = (gcdPrim [f, derivL f]).length := hg₄.2.1
  have hfPf : Fits w Pf := hfit'.of_le (by omega)
  have hfRg : Fits w Rg := hfit'.of_le (by have := hg₄.1; omega)
  wram_exec [hPf₄, hRg, hlenf, hleng]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ q : Fin 164, q ≠ lf → q ≠ lg → x₅.regs q = y₄.regs q := by
    intro q b₁ b₂; subst hx₅; wram_simp
  wram_call (DivExactZW.call_exec h84 (nb84 lf) (nb84 rg) (nb84 lg) (nb84 beta) (nb84 half)
    (nb84 frontier) (nb84 pq) (by decide) hw x₅ (rpf := pf) (f := f) (g := gcdPrim [f, derivL f]) (f₀ := F₄)
    (Kf := c + 1) (Kg := c + 1)
    (by rw [g₅ beta (by decide) (by decide), g₄ beta (by decide) (by decide) (by decide),
      k₃' beta, hbeta])
    (by rw [g₅ half (by decide) (by decide), g₄ half (by decide) (by decide) (by decide),
      k₃' half, hhalf])
    (by rw [g₅ frontier (by decide) (by decide), hF₄e])
    (by rw [em₅, g₅ pf (by decide) (by decide), hPf₄]; exact hpf₄.toView)
    (by subst hx₅; wram_simp [hlenf, hL])
    (by rw [em₅, g₅ rg (by decide) (by decide), hRg]; exact hg₄.toView)
    (by subst hx₅; wram_simp [hleng])
    hcf hcg (hfit'.of_le (by rw [hL]; omega)))
    with y₆ ⟨hq₆lo, hq₆, hF₆hi, hm₆, hout₆⟩
  rw [hL] at hF₆hi
  obtain ⟨Rq, hRq⟩ : ∃ r, y₆.regs pq = r := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  rw [hRq, hF₆e] at hq₆
  rw [hRq] at hq₆lo
  rw [hF₆e] at hF₆hi
  have g₆ : ∀ q : Fin 164, 146 ≤ q.val → q ≠ pq → q ≠ frontier → y₆.regs q = x₅.regs q :=
    fun q hq b₁ b₂ => hout₆ q (nb84 q hq) b₁ b₂
  have hlenq : y₆.mem Rq = (divExactZ f (gcdPrim [f, derivL f])).length := hq₆.2.1
  have hfRq : Fits w Rq := hfit'.of_le (by have := hq₆.1; omega)
  wram_exec [hRq, hlenq]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
  have g₇ : ∀ q : Fin 164, q ≠ lq → x₇.regs q = y₆.regs q := by
    intro q b₁; subst hx₇; wram_simp
  wram_call (TrimListW.call_exec h20 (nb20 lq) (nb20 frontier) (nb20 rf0) (nb20 tl) (nb20 ld)
    (nb20 dg) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hw x₇ (rpa := pq)
    (l := divExactZ f (gcdPrim [f, derivL f])) (f := F₆)
    (by rw [g₇ frontier (by decide), hF₆e])
    (by rw [em₇, g₇ pq (by decide), hRq]; exact hq₆.toView)
    (by subst hx₇; wram_simp [hlenq])
    (hfit'.of_le (by omega)))
    with y ⟨hyres, hylist, -, -, -, hyfr, hym, hyo⟩
  have gy : ∀ q : Fin 164, 146 ≤ q.val → q ≠ rf0 → q ≠ tl → q ≠ ld → q ≠ dg →
      q ≠ frontier → y.regs q = x₇.regs q := fun q hq b₁ b₂ b₃ b₄ b₅ =>
    hyo q (nb20 q hq) b₁ b₂ b₃ b₄ b₅
  have hreg (q : Fin 164) (hq : 146 ≤ q.val := by decide) (b₁ : q ≠ rf0 := by decide)
      (b₂ : q ≠ tl := by decide) (b₃ : q ≠ ld := by decide) (b₄ : q ≠ dg := by decide)
      (b₅ : q ≠ frontier := by decide) (b₆ : q ≠ lq := by decide) (b₇ : q ≠ pq := by decide)
      (b₈ : q ≠ lf := by decide) (b₉ : q ≠ lg := by decide) : y.regs q = y₄.regs q := by
    rw [gy q hq b₁ b₂ b₃ b₄ b₅, g₇ q b₆, g₆ q hq b₇ b₅, g₅ q b₈ b₉]
  have hF₆lo : F₄ ≤ F₆ := by have := hq₆.1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · have := time.eq_1 n lam L
    rw [hc, hK] at this
    have := TrimListW.time.eq_1 (divExactZ f (gcdPrim [f, derivL f])).length
    have e1 : DivExactZW.time f.length (gcdPrim [f, derivL f]).length (c + 1) (c + 1) =
        DivExactZW.time L (gcdPrim [f, derivL f]).length (c + 1) (c + 1) := by rw [hL]
    have e2 : GcdPrimW.time [f, derivL f].length L (bareissBits n lam) = GcdPrimW.time 2 L K := by
      rw [hK]; rfl
    omega
  · rw [hreg rg, hRg, hyfr]
    exact (hg₄.mono_mem fun a ha => by
      rw [hym a (by omega), em₇, hm₆ a (by omega), em₅]).mono (by omega)
  · rw [hyres, hyfr]
    exact hylist
  · rw [hyfr]; omega
  · rw [hyfr]
    have := alloc.eq_1 n lam L
    rw [hc, hK] at this
    omega
  · rw [hym a (by omega), em₇, hm₆ a (by omega), em₅, hm₄x a ha]
  · rw [hreg pf, hPf₄, hPf]
  · rw [hreg beta, g₄ beta (by decide) (by decide) (by decide), k₃' beta, hbeta]
  · rw [hreg half, g₄ half (by decide) (by decide) (by decide), k₃' half, hhalf]

/-- Call `SqfDecompW.program` in the bank `0, …, 163` of a file of `m ≥ 164` registers: copy the
arguments from `rf`, `rbeta`, `rhalf`, `rfr`, run, copy the results to `rg'`, `rf0'` and the new
frontier to `rfr`. -/
def call {m : ℕ} (h : 164 ≤ m) (rf rbeta rhalf rfr rg' rf0' : Fin m) : Code .standard m :=
  let g := natBank h
  let bf := g pf; let bbeta := g beta; let bhalf := g half; let bfr := g frontier
  let bg := g rg; let bf0 := g rf0
  ram[ bf ← rf; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫; rg' ← bg;
    rf0' ← bf0; rfr ← bfr ]

/-- **Calling the first step.** `SqfDecompW.exec` through `call`, for caller registers outside
the bank: `g` at `rg'`, `f₀` at `rf0'`, the new frontier in `rfr`; every register outside the bank
other than these is unchanged. -/
theorem call_exec {m w : ℕ} (h : 164 ≤ m) {rf rbeta rhalf rfr rg' rf0' : Fin m}
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrg : ∀ i, natBank h i ≠ rg')
    (hrf0 : ∀ i, natBank h i ≠ rf0') (h₁ : rg' ≠ rf0') (h₂ : rg' ≠ rfr) (h₃ : rf0' ≠ rfr)
    (hw : 2 ≤ w) (x : Data m) {f : List ℤ} {F : ℕ}
    (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) (hR : discrResAbs f = 0)
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hpf : IntListAt w x.mem (x.regs rf) f F)
    (hfit : Fits w (F + alloc (deg f) (Nat.log 2 (normOne f)) f.length)) :
    ∃ y, ExecWithin w (call h rf rbeta rhalf rfr rg' rf0') x y
        (time (deg f) (Nat.log 2 (normOne f)) f.length + 7) ∧
      IntListAt w y.mem (y.regs rg') (gcdPrim [f, derivL f]) (y.regs rfr) ∧
      IntListAt w y.mem (y.regs rf0') (trim (divExactZ f (gcdPrim [f, derivL f])))
        (y.regs rfr) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc (deg f) (Nat.log 2 (normOne f)) f.length ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rg' → j ≠ rf0' → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = F := by subst hx₁; wram_simp [hfr]
  have e₂ : x₁.regs (natBank h pf) = x.regs rf := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (SqfDecompW.exec hw (x₁.comap (natBank h)) (f := f) (F := F) hf hn hR e₃ e₄ e₁
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pf)) f F; rw [em₁, e₂]; exact hpf) hfit)
    renamed (natBank_injective h) with y ⟨⟨hg, hf0, hF₁, hF₂, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hg, by wram_simp; exact hf0, by wram_simp; exact hF₁,
    by wram_simp; exact hF₂, fun q hq => ?_, fun j hj b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end SqfDecompW

end ShortestVectorLIP.WordRAM
