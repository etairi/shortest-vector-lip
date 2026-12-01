import ShortestVectorLIP.WordRAM.FactorLLL82.FactorSqf
import ShortestVectorLIP.WordRAM.FactorLLL82.SqfDecomp
import ShortestVectorLIP.WordRAM.FactorLLL82.TrialDiv2
import ShortestVectorLIP.WordRAM.FactorLLL82.Closed
import ShortestVectorLIP.WordRAM.FactorLLL82.TopFacts

/-!
# Algorithm (3.5) of [LLL82] on the word RAM

Algorithm (3.5) ([LLL82, (3.5)]) factors a primitive `f` of positive degree: if `R(f, f′) ≠ 0`, by
steps 2–3 (`factorSqf f`); otherwise it factors `f₀ = f / gcd(f, f′)` by steps 2–3 and completes
the factorization of `f = f₀ g` by trial divisions of `g` by the factors of `f₀`
(`Factoring.factor35`). This file runs it on the word RAM. No numbered statement of the paper is
proved here.

## The program

`Factor35W.program` (`251` registers): `|R(f, f′)|` (`DiscrResAbsW`, run in the bank
`0, …, 135`), a zero test on its digit count, and then either `SqfDecompW`, `FactorSqfW` on `f₀`,
`TrialDivW` on `g` and `AppendW`, or `FactorSqfW` on `f`.

## Costs

In the uniform size bound `S` (`FacBound`) of `f`, the program runs within `time S` instructions
and allocates at most `alloc S` cells (the closed forms `FacClosed.sqfDecomp_time_le` and
`FacClosed.sqfDecomp_alloc_le` stand for the first step).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace Factor35W

/-! ### The program -/

/-- `DiscrResAbsW.pa`. -/
abbrev dPa : Fin 251 := 126
/-- `DiscrResAbsW.beta`. -/
abbrev dBeta : Fin 251 := 127
/-- `DiscrResAbsW.half`. -/
abbrev dHalf : Fin 251 := 128
/-- `DiscrResAbsW.frontier`. -/
abbrev dFrontier : Fin 251 := 129
/-- `DiscrResAbsW.res`. -/
abbrev dRes : Fin 251 := 130
/-- Input: the polynomial `f` (preserved). -/
abbrev pf : Fin 251 := 238
/-- The radix (preserved). -/
abbrev beta : Fin 251 := 239
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 251 := 240
/-- The frontier. -/
abbrev frontier : Fin 251 := 241
/-- Output: the address of the list of the factors. -/
abbrev res : Fin 251 := 242
/-- The address of `|R(f, f′)|`. -/
abbrev pD : Fin 251 := 243
/-- The digit count of `|R(f, f′)|`. -/
abbrev dl : Fin 251 := 244
/-- Constant zero. -/
abbrev zero : Fin 251 := 245
/-- The gcd part `g`. -/
abbrev rg : Fin 251 := 246
/-- The squarefree part `f₀`. -/
abbrev rf0 : Fin 251 := 247
/-- The factors of `f₀`. -/
abbrev pF : Fin 251 := 248
/-- The factors found by the trial divisions. -/
abbrev pT : Fin 251 := 249
/-- The cofactor of the trial divisions (scratch). -/
abbrev cof : Fin 251 := 250

/-- The bank of `DiscrResAbsW`. -/
theorem h136 : 136 ≤ 251 := by norm_num
/-- The bank of `AppendW`. -/
theorem h15 : 15 ≤ 251 := by norm_num
/-- The bank of `TrialDivW`. -/
theorem h141 : 141 ≤ 251 := by norm_num
/-- The bank of `SqfDecompW`. -/
theorem h164 : 164 ≤ 251 := by norm_num
/-- The bank of `FactorSqfW`. -/
theorem h238 : 238 ≤ 251 := by norm_num

/-- **Algorithm (3.5).** -/
def program : Code .standard 251 := ram[
  zero ← #0;
  dPa ← pf; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪DiscrResAbsW.program.rename (natBank h136)⟫;
  pD ← dRes; frontier ← dFrontier; dl ← *pD;
  if dl = zero then [
    ⟪SqfDecompW.call h164 pf beta half frontier rg rf0⟫;
    ⟪FactorSqfW.call h238 rf0 beta half frontier pF⟫;
    ⟪TrialDivW.call h141 pF rg beta half frontier pT cof⟫;
    ⟪AppendW.call h15 pF pT frontier res⟫ ]
  else [ ⟪FactorSqfW.call h238 pf beta half frontier res⟫ ] ]

/-- The instruction bound in the uniform size bound `S`. -/
def time (S : ℕ) : ℕ :=
  DiscrResAbsW.time S S (8 * (S + 1) ^ 2) + 2 ^ 17 * (S + 1) ^ 6 + FactorSqfW.time S +
    TrialDivW.time S S S + AppendW.time S + 60

/-- The cells allocated in the uniform size bound `S`. -/
def alloc (S : ℕ) : ℕ :=
  DiscrResAbsW.alloc S S (8 * (S + 1) ^ 2) + 2 ^ 13 * (S + 1) ^ 6 + FactorSqfW.alloc S +
    TrialDivW.alloc S S S + AppendW.alloc S

/-! ### Level-F facts -/

/-- **The branch `R(f, f′) = 0`** for a primitive `f` of positive degree and
`sqfDecomp f = (f₀, g)`: `f₀` and `g` are the lists computed by `SqfDecompW`, `f₀` satisfies the
hypotheses of `FactorSqfW.exec` for the input `f`, the factors of `f₀` and `g` satisfy those of
`TrialDivW.exec` for the ghost polynomial `f`, the two lists of factors have at most `deg f` entries
together, and their concatenation is `factor35 f`. -/
theorem sqf_branch {f f₀ g : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f = 0) (hfg : sqfDecomp f = (f₀, g)) :
    f₀ = trim (divExactZ f (gcdPrim [f, derivL f])) ∧ g = gcdPrim [f, derivL f] ∧
      (toPoly f₀).IsPrimitive ∧ 0 < deg f₀ ∧ discrResAbs f₀ ≠ 0 ∧ toPoly f₀ ∣ toPoly f ∧
      f₀.length ≤ f.length ∧ normOne f₀ ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1) ∧
      (∀ q ∈ factorSqf f₀, toPoly q ∣ toPoly f ∧ q.length ≤ f.length ∧ toPoly q ≠ 0) ∧
      toPoly g ∣ toPoly f ∧ g.length ≤ f.length ∧
      (factorSqf f₀).length + (trialDiv (factorSqf f₀) g).1.length ≤ deg f ∧
      factor35 f = factorSqf f₀ ++ (trialDiv (factorSqf f₀) g).1 := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hnL : deg f + 1 ≤ f.length := deg_lt_length (fun h' => hf0 ((trim_eq_nil_iff f).1 h'))
  have hspec := sqfDecomp_spec hf hn
  have hsizes := (FacTop.factor35_sizes hf hn).1
  have hfac : factor35 f = factorSqf f₀ ++ (trialDiv (factorSqf f₀) g).1 := by
    rw [factor35, ite_eq_left hR, hfg]
  rw [hfg] at hspec
  obtain ⟨hdec, hf₀prim, hdeg₀, -, hR₀, hgf, -, -⟩ := hspec
  have hsd : (f₀, g) = (trim (divExactZ f (gcdPrim [f, derivL f])), gcdPrim [f, derivL f]) := by
    rw [← hfg, sqfDecomp, ite_eq_left hR]
  obtain ⟨hsd₁, hsd₂⟩ := Prod.mk.inj hsd
  have hf₀f : toPoly f₀ ∣ toPoly f := Dvd.intro _ hdec.symm
  have hgf' : toPoly g ∣ toPoly f := hgf
  have hlen₀ : f₀.length ≤ deg f + 1 := by
    rw [hsd₁]
    refine sz_length_trim_le hf0 ?_
    rw [← toPoly_trim, ← hsd₁]
    exact hf₀f
  have hglen : g.length ≤ f.length := by
    rw [hsd₂, gcdPrim]
    refine (sz_length_trim_le hf0 ?_).trans hnL
    rw [← toPoly_trim, ← gcdPrim, ← hsd₂]
    exact hgf'
  have hlens : (factorSqf f₀).length + (trialDiv (factorSqf f₀) g).1.length ≤ deg f := by
    rw [hfac, List.length_append] at hsizes
    exact hsizes
  refine ⟨hsd₁, hsd₂, hf₀prim, hdeg₀, hR₀, hf₀f, hlen₀.trans hnL, sz_normOne_le hf0 hf₀f hlen₀,
    fun q hq => ?_, hgf', hglen, hlens, hfac⟩
  obtain ⟨h1, h2, h3⟩ := sz_factorSqf_mem hf₀prim hdeg₀ hR₀ q hq
  exact ⟨h1.trans hf₀f, h2.trans (hlen₀.trans hnL), h3⟩

/-! ### Registers -/

/-- A register at or above `238` lies outside the bank of every callee. -/
theorem nb {k : ℕ} (h : k ≤ 251) (hk : k ≤ 238) (j : Fin 251) (hj : 238 ≤ j.val := by decide) :
    ∀ i, natBank h i ≠ j :=
  fun i => natBank_ne h (by omega) i

set_option maxHeartbeats 4000000 in
/-- **Algorithm (3.5) on the word RAM.** For a primitive `f` of positive degree (`IntListAt` at
`pf` below the frontier `F`) with the uniform size bound `S`, the program writes `factor35 f`
(`IntListListAt`) and leaves its address in `res`, within `time S` instructions; the frontier stays
in `[F, F + alloc S]`. Memory below `F`, `pf`, the radix and the half width are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 251) {f : List ℤ} {F S : ℕ}
    (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hS : FacBound (deg f) (Nat.log 2 (normOne f)) f.length S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpf : IntListAt w x.mem (x.regs pf) f F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w program x y (time S) ∧
      IntListListAt w y.mem (y.regs res) (factor35 f) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pf = x.regs pf ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hnS := hS.n_le
  have hLS := hS.L_le
  have hcS := hS.c_le
  have hfit' := hfit
  unfold alloc at hfit'
  have hlenS : f.length ≤ S := by omega
  have hK : IntListBound f S :=
    (intListBound_of_log_le (sz_coeffBits hf0 dvd_rfl)).mono (by omega)
  have hKd := fac_discr_Kd_le (n := deg f) (K := S) (L := f.length) (S := S) (by omega) le_rfl
    hlenS
  have hDt := FacBounds.discr_time_mono (L := f.length) (L' := S) (K := S) (K' := S)
    (Kd := 8 * (S + 1) ^ 2) (Kd' := 8 * (S + 1) ^ 2) hlenS le_rfl le_rfl
  have hDa := FacBounds.discr_alloc_mono (L := f.length) (L' := S) (K := S) (K' := S)
    (Kd := 8 * (S + 1) ^ 2) (Kd' := 8 * (S + 1) ^ 2) hlenS le_rfl le_rfl
  obtain ⟨Pf, hPf⟩ : ∃ q, x.regs pf = q := ⟨_, rfl⟩
  rw [hPf] at hpf
  unfold program
  wram_exec [hPf, hbeta, hhalf, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hdisc := DiscrResAbsW.exec hw (x₁.comap (natBank h136)) (f := f) (F := F) (K := S)
    (Kd := 8 * (S + 1) ^ 2)
    (by show x₁.regs dBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs dHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs dFrontier = F; subst hx₁; wram_simp [hfr])
    (by show IntListAt w x₁.mem (x₁.regs dPa) f F; rw [em₁]; subst hx₁; wram_simp [hPf]
        exact hpf)
    hK hKd (hfit'.of_le (by omega))
  wram_call hdisc renamed (natBank_injective _) with y₂
    ⟨⟨hD₂, hF₂lo, hF₂hi, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨D, hDe⟩ : ∃ d, y₂.regs dRes = d := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  replace hD₂ : NatAt w y₂.mem D (discrResAbs f) F₂ := by rw [← hDe, ← hF₂e]; exact hD₂
  replace hF₂lo : F ≤ F₂ := hF₂e ▸ hF₂lo
  replace hF₂hi : F₂ ≤ F + DiscrResAbsW.alloc f.length S (8 * (S + 1) ^ 2) := hF₂e ▸ hF₂hi
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 251, 136 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hfD : y₂.mem D = digitLen w (discrResAbs f) := hD₂.1.1
  have hz₂ : y₂.regs zero = 0 := by rw [g₂ zero (by decide)]; subst hx₁; wram_simp
  have hpf₂ : y₂.regs pf = Pf := by rw [g₂ pf (by decide)]; subst hx₁; wram_simp [hPf]
  have hbeta₂ : y₂.regs beta = radix w := by
    rw [g₂ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have hhalf₂ : y₂.regs half = w / 2 := by
    rw [g₂ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have hpfF₂ : IntListAt w y₂.mem Pf f F₂ := (hpf.mono_mem hm₂').mono hF₂lo
  by_cases hR : discrResAbs f = 0
  · -- `R(f, f′) = 0`: `f₀`, `g`, the factors of `f₀`, the trial divisions, the concatenation
    obtain ⟨⟨f₀, g⟩, hfg⟩ : ∃ p, sqfDecomp f = p := ⟨_, rfl⟩
    obtain ⟨hsd₁, hsd₂, hf₀p, hn₀, hR₀, hf₀f, hlen₀, hnorm₀, hFs, hgf, hglen, hlens, hfac⟩ :=
      sqf_branch hf hn hR hfg
    have hD0 : y₂.mem D = 0 := by rw [hfD, hR, digitLen_zero]
    have hSt := FacClosed.sqfDecomp_time_le hS
    have hSa := FacClosed.sqfDecomp_alloc_le hS
    have hTt := TrialDivW.time_mono (N' := S) (L' := S) (c' := S)
      (show (factorSqf f₀).length ≤ S by omega) hlenS
      (show coeffBits (deg f) (Nat.log 2 (normOne f)) ≤ S by omega)
    have hTa := TrialDivW.alloc_mono (N' := S) (L' := S) (c' := S)
      (show (factorSqf f₀).length ≤ S by omega) hlenS
      (show coeffBits (deg f) (Nat.log 2 (normOne f)) ≤ S by omega)
    have hAt := AppendW.time_mono
      (show (factorSqf f₀).length + (trialDiv (factorSqf f₀) g).1.length ≤ S by omega)
    have hAa := AppendW.alloc_mono
      (show (factorSqf f₀).length + (trialDiv (factorSqf f₀) g).1.length ≤ S by omega)
    wram_exec [hDe, hF₂e, hD0, hz₂]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have h₃ : x₃.regs pf = Pf ∧ x₃.regs beta = radix w ∧ x₃.regs half = w / 2 ∧
        x₃.regs frontier = F₂ := by
      subst hx₃
      refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hpf₂, hbeta₂, hhalf₂]
    obtain ⟨h₃pf, h₃beta, h₃half, h₃fr⟩ := h₃
    wram_call (SqfDecompW.call_exec h164 (nb h164 (by norm_num) beta)
      (nb h164 (by norm_num) half) (nb h164 (by norm_num) frontier) (nb h164 (by norm_num) rg)
      (nb h164 (by norm_num) rf0) (by decide) (by decide) (by decide) hw x₃ (rf := pf) (f := f)
      (F := F₂) hf hn hR h₃beta h₃half h₃fr (by rw [em₃, h₃pf]; exact hpfF₂)
      (hfit'.of_le (by omega)))
      with y₄ ⟨hg₄, hf0₄, hF₄lo, hF₄hi, hm₄, hout₄⟩
    rw [← hsd₂] at hg₄
    rw [← hsd₁] at hf0₄
    obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
    rw [hF₄e] at hg₄ hf0₄ hF₄lo hF₄hi
    have r₄ (q : Fin 251) (hq : 238 ≤ q.val := by decide) (b₁ : q ≠ rg := by decide)
        (b₂ : q ≠ rf0 := by decide) (b₃ : q ≠ frontier := by decide) :
        y₄.regs q = x₃.regs q :=
      hout₄ q (nb h164 (by norm_num) q hq) b₁ b₂ b₃
    wram_exec
    wram_call (FactorSqfW.call_exec h238 (nb h238 le_rfl beta) (nb h238 le_rfl half)
      (nb h238 le_rfl frontier) (nb h238 le_rfl pF) (by decide) hw y₄ (rf := rf0) (f₀ := f)
      (f' := f₀) (F := F₄) (S := S) hf hn hf₀p hn₀ hR₀ hf₀f hlen₀ hnorm₀ hS
      (by rw [r₄ beta, h₃beta]) (by rw [r₄ half, h₃half]) hF₄e hf0₄
      (hfit'.of_le (by omega)))
      with y₅ ⟨hF₅, hF₅lo, hF₅hi, hm₅, hout₅⟩
    obtain ⟨F₅, hF₅e⟩ : ∃ F', y₅.regs frontier = F' := ⟨_, rfl⟩
    rw [hF₅e] at hF₅ hF₅lo hF₅hi
    have r₅ (q : Fin 251) (hq : 238 ≤ q.val := by decide) (b₁ : q ≠ pF := by decide)
        (b₂ : q ≠ frontier := by decide) : y₅.regs q = y₄.regs q :=
      hout₅ q (nb h238 le_rfl q hq) b₁ b₂
    wram_exec
    wram_call (TrialDivW.call_exec h141 (nb h141 (by norm_num) rg) (nb h141 (by norm_num) beta)
      (nb h141 (by norm_num) half) (nb h141 (by norm_num) frontier) (nb h141 (by norm_num) pT)
      (nb h141 (by norm_num) cof) (by decide) (by decide) (by decide) hw y₅ (rpF := pF)
      (Fs := factorSqf f₀) (g := g) (fp := f) (f := F₅)
      (by rw [r₅ beta, r₄ beta, h₃beta]) (by rw [r₅ half, r₄ half, h₃half]) hF₅e hF₅
      (by rw [r₅ rg]; exact (hg₄.mono_mem hm₅).mono hF₅lo) hf0 hFs hgf hglen
      (hfit'.of_le (by omega)))
      with y₆ ⟨hT₆, -, hF₆lo, hF₆hi, hm₆, hout₆⟩
    obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
    rw [hF₆e] at hT₆ hF₆lo hF₆hi
    have r₆ (q : Fin 251) (hq : 238 ≤ q.val := by decide) (b₁ : q ≠ pT := by decide)
        (b₂ : q ≠ cof := by decide) (b₃ : q ≠ frontier := by decide) :
        y₆.regs q = y₅.regs q :=
      hout₆ q (nb h141 (by norm_num) q hq) b₁ b₂ b₃
    wram_call (AppendW.call_exec h15 (nb h15 (by norm_num) pT) (nb h15 (by norm_num) frontier)
      (nb h15 (by norm_num) res) (by decide) hw y₆ (rpa := pF) (A := factorSqf f₀)
      (B := (trialDiv (factorSqf f₀) g).1) (f := F₆) hF₆e
      (by rw [r₆ pF]; exact TrialDivW.listListAt_mono (hF₅.mono_mem hm₆) hF₆lo) hT₆
      (hfit'.of_le (by omega)))
      with y ⟨hres, hlist, hfr, hm, hout⟩
    have r (q : Fin 251) (hq : 238 ≤ q.val := by decide) (b₁ : q ≠ res := by decide)
        (b₂ : q ≠ frontier := by decide) : y.regs q = y₆.regs q :=
      hout q (nb h15 (by norm_num) q hq) b₁ b₂
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · unfold time
      omega
    · rw [hres, hfr, hfac]
      exact hlist
    · rw [hfr]
      omega
    · rw [hfr]
      unfold alloc
      omega
    · rw [hm a (by omega), hm₆ a (by omega), hm₅ a (by omega), hm₄ a (by omega), em₃,
        hm₂' a ha]
    · rw [r pf, r₆ pf, r₅ pf, r₄ pf, h₃pf, hPf]
    · rw [r beta, r₆ beta, r₅ beta, r₄ beta, h₃beta]
    · rw [r half, r₆ half, r₅ half, r₄ half, h₃half]
  · -- `R(f, f′) ≠ 0`: the factors of `f`
    have hDne : digitLen w (discrResAbs f) ≠ 0 := fun h => hR ((digitLen_eq_zero_iff hw).1 h)
    have hnorm : normOne f ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1) :=
      (sz_lt_pow_log _).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hfac : factor35 f = factorSqf f := by rw [factor35, ite_eq_right hR]
    wram_exec [hDe, hF₂e, hfD, hz₂, hDne]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have h₃ : x₃.regs pf = Pf ∧ x₃.regs beta = radix w ∧ x₃.regs half = w / 2 ∧
        x₃.regs frontier = F₂ := by
      subst hx₃
      refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hpf₂, hbeta₂, hhalf₂]
    obtain ⟨h₃pf, h₃beta, h₃half, h₃fr⟩ := h₃
    wram_call (FactorSqfW.call_exec h238 (nb h238 le_rfl beta) (nb h238 le_rfl half)
      (nb h238 le_rfl frontier) (nb h238 le_rfl res) (by decide) hw x₃ (rf := pf) (f₀ := f)
      (f' := f) (F := F₂) (S := S) hf hn hf hn hR dvd_rfl le_rfl hnorm hS h₃beta h₃half h₃fr
      (by rw [em₃, h₃pf]; exact hpfF₂) (hfit'.of_le (by omega)))
      with y ⟨hres, hFlo, hFhi, hm, hout⟩
    have r (q : Fin 251) (hq : 238 ≤ q.val := by decide) (b₁ : q ≠ res := by decide)
        (b₂ : q ≠ frontier := by decide) : y.regs q = x₃.regs q :=
      hout q (nb h238 le_rfl q hq) b₁ b₂
    refine ⟨?_, by rw [hfac]; exact hres, by omega, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · unfold time
      omega
    · unfold alloc
      omega
    · rw [hm a (by omega), em₃, hm₂' a ha]
    · rw [r pf, h₃pf, hPf]
    · rw [r beta, h₃beta]
    · rw [r half, h₃half]

/-- Call `Factor35W.program` in the bank `0, …, 250` of a file of `m ≥ 251` registers: copy the
arguments, run, copy the result and the new frontier back. -/
def call {m : ℕ} (h : 251 ≤ m) (rf rbeta rhalf rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bf := g pf; let bbeta := g beta; let bhalf := g half; let bfr := g frontier
  let bres := g res
  ram[ bf ← rf; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling algorithm (3.5).** `Factor35W.exec` through `call`, for caller registers outside the
bank: `factor35 f` at `rres`, the new frontier in `rfr`; every register outside the bank other than
these is unchanged. -/
theorem call_exec {m w : ℕ} (h : 251 ≤ m) {rf rbeta rhalf rfr rres : Fin m}
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (d : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data m) {f : List ℤ} {F S : ℕ}
    (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hS : FacBound (deg f) (Nat.log 2 (normOne f)) f.length S)
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hpf : IntListAt w x.mem (x.regs rf) f F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w (call h rf rbeta rhalf rfr rres) x y (time S + 6) ∧
      IntListListAt w y.mem (y.regs rres) (factor35 f) (y.regs rfr) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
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
  wram_call (Factor35W.exec hw (x₁.comap (natBank h)) (f := f) (F := F) hf hn hS e₃ e₄ e₁
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pf)) f F; rw [em₁, e₂]; exact hpf) hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hF₁, hF₂, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, by wram_simp; exact hF₁, by wram_simp; exact hF₂,
    fun q hq => ?_, fun j hj b₁ b₂ => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end Factor35W

end ShortestVectorLIP.WordRAM
