import ShortestVectorLIP.WordRAM.FactorLLL82.AlgFacts

/-!
# The second step of algorithm (3.5) of [LLL82] on the word RAM

"In the second step we determine the smallest prime number `p` not dividing `R(f, f′)`, and we
decompose `(f mod p)` into irreducible factors in `𝔽ₚ[X]` by means of Berlekamp's algorithm"
([LLL82, (3.5)]). At Level F this is the start of `Factoring.factorSqf f`: `p = smallPrime
(discrResAbs f)` and `berlekamp p (toZMod p f)` (for `R(f, f′) ≠ 0`, `p` is a prime:
`Factoring.smallPrime_discrResAbs_spec`). This file computes both on the word RAM, composing
`DiscrResAbsW`, `SmallPrimeW`, `ToZModW` and `BerlekampApiW`. No numbered statement of the paper
is proved here.

## The program

`SqfPrepW.program` (`180` registers; the callees in the bank `0, …, 170`): `|R(f, f′)|` as a
block (`DiscrResAbsW`), the smallest prime `p` not dividing it (`SmallPrimeW`), `f mod p`
(`ToZModW`) and its factorization (`BerlekampApiW`). The test `primeTest p` of `factorSqf` is not
made: under `R(f, f′) ≠ 0` it holds.

## Costs

Under the uniform size bound `FacBound n λ L S` of the input of algorithm (3.5) and the size
hypotheses of `Factoring.sz_callsSqf_bound` for the argument `f′ ∣ f` of `factorSqf`: the digit
bound of the resultant is at most `8 (S + 1)²` (`fac_discr_Kd_le`), `⌊log₂ |R(f′, f′′)|⌋ ≤
primeArgBits n λ ≤ S` (`Factoring.sz_discr_le`), `p ≤ pBound n λ ≤ S` (`Factoring.sz_smallPrime_le`),
and the program runs within `time S` instructions and allocates at most `alloc S` cells (explicit
polynomials in `S`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace SqfPrepW

/-! ### Level-F facts -/

/-- **The sizes of the second step** for an argument `f′ ∣ f` of `factorSqf` with
`R(f′, f′′) ≠ 0`: `|f′| ≤ L`, the entries of `f′` are below `2^{c + 1}`, `c = coeffBits n λ`,
`|R(f′, f′′)| ≤ 2^{primeArgBits n λ}` and `p ≤ pBound n λ`. -/
theorem sizes {f f' : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f' ≠ 0) (hf'f : toPoly f' ∣ toPoly f)
    (hnorm : normOne f' ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1)) :
    IntListBound f' (coeffBits (deg f) (Nat.log 2 (normOne f)) + 1) ∧
      discrResAbs f' ≤ 2 ^ primeArgBits (deg f) (Nat.log 2 (normOne f)) ∧
      smallPrime (discrResAbs f') ≤ pBound (deg f) (Nat.log 2 (normOne f)) := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hn'f : deg f' ≤ deg f := by
    rw [deg_eq, deg_eq]
    exact natDegree_le_of_dvd hf'f hf0
  have hN := sz_discr_le hn hn'f hnorm
  exact ⟨intListBound_of_log_le (sz_coeffBits hf0 hf'f), hN, sz_smallPrime_le hR hN⟩

/-! ### The program -/

/-- Bank register `DiscrResAbsW.pa`. -/
abbrev dPa : Fin 180 := 126
/-- Bank register `DiscrResAbsW.beta`. -/
abbrev dBeta : Fin 180 := 127
/-- Bank register `DiscrResAbsW.half`. -/
abbrev dHalf : Fin 180 := 128
/-- Bank register `DiscrResAbsW.frontier`. -/
abbrev dFrontier : Fin 180 := 129
/-- Bank register `DiscrResAbsW.res`. -/
abbrev dRes : Fin 180 := 130
/-- Bank register `SmallPrimeW.pn`. -/
abbrev sPn : Fin 180 := 27
/-- Bank register `SmallPrimeW.beta`. -/
abbrev sBeta : Fin 180 := 28
/-- Bank register `SmallPrimeW.half`. -/
abbrev sHalf : Fin 180 := 29
/-- Bank register `SmallPrimeW.frontier`. -/
abbrev sFrontier : Fin 180 := 30
/-- Bank register `SmallPrimeW.res`. -/
abbrev sRes : Fin 180 := 31
/-- Input: the list `f′` (preserved). -/
abbrev pf : Fin 180 := 171
/-- The radix (preserved). -/
abbrev beta : Fin 180 := 172
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 180 := 173
/-- The frontier. -/
abbrev frontier : Fin 180 := 174
/-- Output: the prime `p`. -/
abbrev pp : Fin 180 := 175
/-- Output: the address of the modular factors. -/
abbrev pfacs : Fin 180 := 176
/-- The address of the block of `|R(f′, f′′)|`. -/
abbrev pD : Fin 180 := 177
/-- The length of `f′`. -/
abbrev lf : Fin 180 := 178
/-- The address of `f′ mod p`. -/
abbrev pz : Fin 180 := 179

/-- The bank of `DiscrResAbsW`. -/
theorem h136 : 136 ≤ 180 := by norm_num
/-- The bank of `SmallPrimeW`. -/
theorem h42 : 42 ≤ 180 := by norm_num
/-- The bank of `ToZModW`. -/
theorem h70 : 70 ≤ 180 := by norm_num
/-- The bank of `BerlekampApiW`. -/
theorem h171 : 171 ≤ 180 := by norm_num

/-- A register outside the bank of `ToZModW`. -/
theorem nb70 (j : Fin 180) (hj : 171 ≤ j.val := by decide) : ∀ i, natBank h70 i ≠ j :=
  fun i => natBank_ne h70 (by omega) i
/-- A register outside the bank of `BerlekampApiW`. -/
theorem nb171 (j : Fin 180) (hj : 171 ≤ j.val := by decide) : ∀ i, natBank h171 i ≠ j :=
  fun i => natBank_ne h171 hj i

/-- **The second step of (3.5)**: `|R(f′, f′′)|`, `p`, `f′ mod p`, Berlekamp's factorization. -/
def program : Code .standard 180 := ram[
  dPa ← pf; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪DiscrResAbsW.program.rename (natBank h136)⟫;
  pD ← dRes; frontier ← dFrontier;
  sPn ← pD; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SmallPrimeW.program.rename (natBank h42)⟫;
  pp ← sRes; lf ← *pf;
  ⟪ToZModW.call h70 pf lf pp beta half frontier pz⟫;
  ⟪BerlekampApiW.call h171 pz pp frontier pfacs⟫ ]

/-- The instruction bound in the uniform size bound `S`. -/
def time (S : ℕ) : ℕ :=
  DiscrResAbsW.time S S (8 * (S + 1) ^ 2) + 150 * (S + 300) ^ 3 + ToZModW.time S S +
    1100 * S ^ 2 * (S + 1) ^ 5 + 40

/-- The cells allocated in the uniform size bound `S` (with `4 S²`, which makes `p < radix w`
follow from the width hypothesis, and the scratch `(S + 300)²` of `SmallPrimeW`). -/
def alloc (S : ℕ) : ℕ :=
  DiscrResAbsW.alloc S S (8 * (S + 1) ^ 2) + ToZModW.alloc S S + 200 * S * (S + 1) ^ 5 +
    4 * S * S + (S + 300) ^ 2

set_option maxHeartbeats 1000000 in
/-- **The second step of (3.5) on the word RAM.** For an argument `f′` of `factorSqf` (`IntListAt`
at `pf` below the frontier `F`) satisfying the hypotheses of `Factoring.sz_callsSqf_bound` for the
input `f` of algorithm (3.5) with the uniform size bound `FacBound n λ L S`, and `p` the smallest
prime not dividing `R(f′, f′′)`, the program leaves `p` in `pp` and in `pfacs` the address of the
modular factors `berlekamp p (f′ mod p)` (`ZModListListAt`), within `time S` instructions; the
frontier stays in `[F, F + alloc S]`. Memory below `F`, `pf`, `beta` and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 180) {f f' : List ℤ} {p F S : ℕ} [Fact p.Prime]
    (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f' ≠ 0) (hf'f : toPoly f' ∣ toPoly f) (hlen : f'.length ≤ f.length)
    (hnorm : normOne f' ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1))
    (hS : FacBound (deg f) (Nat.log 2 (normOne f)) f.length S)
    (hp : smallPrime (discrResAbs f') = p)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpf : IntListAt w x.mem (x.regs pf) f' F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w program x y (time S) ∧ y.regs pp = p ∧
      ZModListListAt w y.mem (y.regs pfacs) (berlekamp p (toZMod p f')) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pf = x.regs pf ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨hK, hN, hpB⟩ := sizes hf hn hR hf'f hnorm
  rw [hp] at hpB
  obtain ⟨n, hnv⟩ : ∃ n, deg f = n := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, Nat.log 2 (normOne f) = lam := ⟨_, rfl⟩
  rw [hnv, hlam] at hK hN hpB hS
  have hc := hS.c_le
  have hpS := hS.p_le
  have hLS := hS.L_le
  have hpaS := hS.prime_le
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hfit' := hfit
  unfold alloc at hfit'
  have hpS' : p ≤ S := by omega
  have h4p : 4 * p * p ≤ 4 * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpS') hpS'
  have hpr : p < radix w := lt_radix_of_fits (hfit'.of_le (by omega))
  have hK' : IntListBound f' S := hK.mono (by omega)
  have hlenS : f'.length ≤ S := by omega
  have hKd := fac_discr_Kd_le (n := deg f') (K := S) (L := f'.length) (S := S)
    (by have : deg f' ≤ n := by
          rw [← hnv, deg_eq, deg_eq]; exact natDegree_le_of_dvd hf'f hf.ne_zero
        have := hS.n_le; omega) le_rfl hlenS
  have hDt := FacBounds.discr_time_mono (L := f'.length) (L' := S) (K := S) (K' := S)
    (Kd := 8 * (S + 1) ^ 2) (Kd' := 8 * (S + 1) ^ 2) hlenS le_rfl le_rfl
  have hDa := FacBounds.discr_alloc_mono (L := f'.length) (L' := S) (K := S) (K' := S)
    (Kd := 8 * (S + 1) ^ 2) (Kd' := 8 * (S + 1) ^ 2) hlenS le_rfl le_rfl
  have hlogN : Nat.log 2 (discrResAbs f') ≤ S := by
    have := (Nat.log_mono_right hN).trans (le_of_eq (Nat.log_pow (by norm_num) _))
    omega
  have hSPt : SmallPrimeW.time (discrResAbs f') ≤ 150 * (S + 300) ^ 3 :=
    (SmallPrimeW.time_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
  have hSPa : SmallPrimeW.alloc (discrResAbs f') ≤ (S + 300) ^ 2 :=
    (SmallPrimeW.alloc_le _).trans (Nat.pow_le_pow_left (by omega) 2)
  have hZt := ToZModW.time_mono hlenS (le_refl S)
  have hZa := ToZModW.alloc_mono hlenS (le_refl S)
  have hBt : BerlekampApiW.time f'.length p ≤ 1100 * S ^ 2 * (S + 1) ^ 5 := by
    refine (BerlekampApiW.time_le _ _ hp2).trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      (Nat.pow_le_pow_left (by omega) 5)
  have hBa : BerlekampApiW.alloc f'.length p ≤ 200 * S * (S + 1) ^ 5 := by
    refine (BerlekampApiW.alloc_le _ _ hp2).trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 5)
  obtain ⟨Pf, hPf⟩ : ∃ q, x.regs pf = q := ⟨_, rfl⟩
  rw [hPf] at hpf
  unfold program
  wram_exec [hPf, hbeta, hhalf, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hdisc := DiscrResAbsW.exec hw (x₁.comap (natBank h136)) (f := f') (F := F) (K := S)
    (Kd := 8 * (S + 1) ^ 2)
    (by show x₁.regs dBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs dHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs dFrontier = F; subst hx₁; wram_simp [hfr])
    (by show IntListAt w x₁.mem (x₁.regs dPa) f' F; rw [em₁]; subst hx₁; wram_simp [hPf]
        exact hpf)
    hK' hKd (hfit'.of_le (by omega))
  wram_call hdisc renamed (natBank_injective _) with y₂
    ⟨⟨hD₂, hF₂lo, hF₂hi, hm₂, -, -, -⟩, hout₂⟩
  obtain ⟨D, hDe⟩ : ∃ d, y₂.regs dRes = d := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  replace hD₂ : NatAt w y₂.mem D (discrResAbs f') F₂ := by rw [← hDe, ← hF₂e]; exact hD₂
  replace hF₂lo : F ≤ F₂ := hF₂e ▸ hF₂lo
  replace hF₂hi : F₂ ≤ F + DiscrResAbsW.alloc f'.length S (8 * (S + 1) ^ 2) := hF₂e ▸ hF₂hi
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 180, 136 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 180, 171 ≤ q.val → y₂.regs q = x.regs q := by
    intro q hq
    have b₁ : q ≠ dPa := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have b₂ : q ≠ dBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have b₃ : q ≠ dHalf := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have b₄ : q ≠ dFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₂ q (by omega)]; subst hx₁; wram_simp
  wram_exec [hDe, hF₂e, k₂ beta (by decide), k₂ half (by decide), hbeta, hhalf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hsp := SmallPrimeW.exec hw (x₃.comap (natBank h42)) (N := discrResAbs f') (f := F₂)
    (by show x₃.regs sBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs sHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs sFrontier = F₂; subst hx₃; wram_simp)
    (by show Holds w x₃.mem (x₃.regs sPn) (discrResAbs f'); rw [em₃]; subst hx₃; wram_simp
        exact hD₂.1)
    (by show blockEnd w (x₃.regs sPn) (discrResAbs f') ≤ F₂; subst hx₃; wram_simp; exact hD₂.2)
    (hfit'.of_le (by omega))
  wram_call hsp renamed (natBank_injective _) with y₄ ⟨⟨hp₄, hF₄, hm₄, -, -, -⟩, hout₄⟩
  replace hp₄ : y₄.regs sRes = p := by rw [← hp]; exact hp₄
  replace hF₄ : y₄.regs sFrontier = F₂ := hF₄
  have g₄ : ∀ q : Fin 180, 42 ≤ q.val → y₄.regs q = x₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : ∀ q : Fin 180, 171 ≤ q.val → q ≠ pD → q ≠ frontier → y₄.regs q = x.regs q := by
    intro q hq b₁ b₂
    have c₁ : q ≠ sPn := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ sBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ sHalf := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₄ : q ≠ sFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₄ q (by omega), ← k₂ q hq]; subst hx₃; wram_simp
  have hfr₄ : y₄.regs frontier = F₂ := by
    rw [g₄ frontier (by decide)]; subst hx₃; wram_simp [hF₂e]
  have hm₄' : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂' a ha]
  have hpf₄ : IntListAt w y₄.mem Pf f' F₂ := (hpf.mono_mem hm₄').mono hF₂lo
  have hPf₄ : y₄.regs pf = Pf := by rw [k₄ pf (by decide) (by decide) (by decide), hPf]
  have hlen₄ : y₄.mem Pf = f'.length := hpf₄.2.1
  have hfPf : Fits w Pf := hfit'.of_le (by have := hpf.1; omega)
  wram_exec [hp₄, hPf₄, hlen₄]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ q : Fin 180, q ≠ pp → q ≠ lf → x₅.regs q = y₄.regs q := by
    intro q b₁ b₂; subst hx₅; wram_simp
  have hpp₅ : x₅.regs pp = p := by subst hx₅; wram_simp [hp₄]
  wram_call (ToZModW.call_exec h70 (nb70 lf) (nb70 pp) (nb70 beta) (nb70 half) (nb70 frontier)
    (nb70 pz) (by decide) hpr x₅ (rpa := pf) (l := f') (f := F₂) (K := S)
    (by rw [g₅ beta (by decide) (by decide), k₄ beta (by decide) (by decide) (by decide), hbeta])
    (by rw [g₅ half (by decide) (by decide), k₄ half (by decide) (by decide) (by decide), hhalf])
    (by rw [g₅ frontier (by decide) (by decide), hfr₄]) hpp₅
    (by rw [em₅, g₅ pf (by decide) (by decide), hPf₄]; exact hpf₄.toView)
    (by subst hx₅; wram_simp [hlen₄]) hK' (hfit'.of_le (by omega)))
    with y₆ ⟨hz₆, hz₆lo, hF₆lo, hF₆hi, hm₆, hout₆⟩
  obtain ⟨Rz, hRz⟩ : ∃ r, y₆.regs pz = r := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  rw [hRz, hF₆e] at hz₆
  rw [hF₆e] at hF₆lo hF₆hi
  have g₆ : ∀ q : Fin 180, 171 ≤ q.val → q ≠ pz → q ≠ frontier → y₆.regs q = x₅.regs q :=
    fun q hq b₁ b₂ => hout₆ q (nb70 q hq) b₁ b₂
  have hpp₆ : y₆.regs pp = p := by rw [g₆ pp (by decide) (by decide) (by decide), hpp₅]
  wram_call (BerlekampApiW.call_exec h171 (nb171 pp) (nb171 frontier) (nb171 pfacs) (by decide)
    hpr y₆ (rf := pz) (l := toZMod p f') (f := F₆) hF₆e hpp₆ (by rw [hRz]; exact hz₆)
    (hfit'.of_le (by rw [length_toZMod]; omega)))
    with y ⟨hyfacs, hyF₁, hyF₂, hym, hyo⟩
  rw [length_toZMod] at hyF₂
  have gy : ∀ q : Fin 180, 171 ≤ q.val → q ≠ pfacs → q ≠ frontier → y.regs q = y₆.regs q :=
    fun q hq b₁ b₂ => hyo q (nb171 q hq) b₁ b₂
  refine ⟨?_, by rw [gy pp (by decide) (by decide) (by decide), hpp₆], hyfacs, by omega,
    ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · have e1 : DiscrResAbsW.time f'.length S (8 * (S + 1) ^ 2) ≤
        DiscrResAbsW.time S S (8 * (S + 1) ^ 2) := hDt
    have e2 : BerlekampApiW.time (toZMod p f').length p ≤ 1100 * S ^ 2 * (S + 1) ^ 5 := by
      rw [length_toZMod]; exact hBt
    unfold time
    omega
  · unfold alloc
    omega
  · rw [hym a (by omega), hm₆ a (by omega), em₅, hm₄' a ha]
  · rw [gy pf (by decide) (by decide) (by decide), g₆ pf (by decide) (by decide) (by decide),
      g₅ pf (by decide) (by decide), hPf₄, hPf]
  · rw [gy beta (by decide) (by decide) (by decide), g₆ beta (by decide) (by decide) (by decide),
      g₅ beta (by decide) (by decide), k₄ beta (by decide) (by decide) (by decide), hbeta]
  · rw [gy half (by decide) (by decide) (by decide), g₆ half (by decide) (by decide) (by decide),
      g₅ half (by decide) (by decide), k₄ half (by decide) (by decide) (by decide), hhalf]

/-- Call `SqfPrepW.program` in the bank `0, …, 179` of a file of `m ≥ 180` registers: copy the
arguments, run, copy the prime, the factors and the new frontier back. -/
def call {m : ℕ} (h : 180 ≤ m) (rf rbeta rhalf rfr rp rfacs : Fin m) : Code .standard m :=
  let g := natBank h
  let bf := g pf; let bbeta := g beta; let bhalf := g half; let bfr := g frontier
  let bp := g pp; let bfacs := g pfacs
  ram[ bf ← rf; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫; rp ← bp;
    rfacs ← bfacs; rfr ← bfr ]

/-- **Calling the second step.** `SqfPrepW.exec` through `call`, for caller registers outside the
bank: `p` in `rp`, Berlekamp's factorization of `f′ mod p` at `rfacs`, the new frontier in `rfr`;
every register outside the bank other than these is unchanged. -/
theorem call_exec {m w : ℕ} (h : 180 ≤ m) {rf rbeta rhalf rfr rp rfacs : Fin m}
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfacs : ∀ i, natBank h i ≠ rfacs) (h₁ : rp ≠ rfacs) (h₂ : rp ≠ rfr) (h₃ : rfacs ≠ rfr)
    (hw : 2 ≤ w) (x : Data m) {f f' : List ℤ} {p F S : ℕ} [Fact p.Prime]
    (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f' ≠ 0) (hf'f : toPoly f' ∣ toPoly f) (hlen : f'.length ≤ f.length)
    (hnorm : normOne f' ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1))
    (hS : FacBound (deg f) (Nat.log 2 (normOne f)) f.length S)
    (hp : smallPrime (discrResAbs f') = p)
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hpf : IntListAt w x.mem (x.regs rf) f' F) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w (call h rf rbeta rhalf rfr rp rfacs) x y (time S + 7) ∧ y.regs rp = p ∧
      ZModListListAt w y.mem (y.regs rfacs) (berlekamp p (toZMod p f')) (y.regs rfr) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rp → j ≠ rfacs → j ≠ rfr → y.regs j = x.regs j := by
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
  wram_call (SqfPrepW.exec hw (x₁.comap (natBank h)) (f := f) (f' := f') (F := F) hf hn hR hf'f
    hlen hnorm hS hp e₃ e₄ e₁
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pf)) f' F; rw [em₁, e₂]; exact hpf) hfit)
    renamed (natBank_injective h) with y ⟨⟨hpp, hfacs, hF₁, hF₂, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hpp, by wram_simp; exact hfacs, by wram_simp; exact hF₁,
    by wram_simp; exact hF₂, fun q hq => ?_, fun j hj b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end SqfPrepW

end ShortestVectorLIP.WordRAM
