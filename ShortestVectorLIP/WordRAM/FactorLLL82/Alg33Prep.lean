import ShortestVectorLIP.WordRAM.FactorLLL82.AlgFacts
import ShortestVectorLIP.WordRAM.FactorLLL82.NatPow
import ShortestVectorLIP.WordRAM.FactorLLL82.NatPow3
import ShortestVectorLIP.WordRAM.FactorLLL82.Bound33
import ShortestVectorLIP.WordRAM.FactorLLL82.Bound33K

/-!
# The preparation of algorithm (3.3) of [LLL82] on the word RAM

Algorithm (3.3) of Lenstra–Lenstra–Lovász [LLL82] first computes "the least positive integer `k`
for which (2.14) holds with `m` replaced by `n − 1`", then lifts `h` modulo `p^k` by Hensel's lemma.
At Level F (`Factoring.alg33`, for `deg h ≠ deg f`): `k = leastK p l (bound33 n |f|²)` and
`H = (henselLift p f h (henselCofactor p f h) k).1`. This file computes, on the word RAM, all the
data that the subsequent calls of algorithm (3.1) share: `|f|² = listNormSq f`, `k`, `H`, the
integer `p^k` and the number `(p^k)^{2l}` (`Alg33PrepW`). No numbered statement of the paper is
proved here.

## The program

`Alg33PrepW.program` (`167` registers; the callees in the bank `0, …, 144`): `ListNormSqW`,
`Bound33W`, `LeastKW`, `HenselCofactorW`, `HenselLiftW`, then `p` as a block (`NatOfWord`), `p^k`
(`NatPowW`), as an integer (`IntOfNat`), and `(p^k)^{2l}` (`NatPowW`).

## Costs

Under the bounds `CallBound n λ L` of the recorded Hensel lift and the uniform size bound
`FacBound n λ L S`, every parameter of the callees is at most `2 S`, and the program runs within
`time S`, the sum of the closed forms of the callees.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace Alg33PrepW

/-! ### The program -/

/-- Bank register `NatOfWord.vv`. -/
abbrev oV : Fin 167 := 0
/-- Bank register `NatOfWord.beta`. -/
abbrev oBeta : Fin 167 := 1
/-- Bank register `NatOfWord.frontier`. -/
abbrev oFrontier : Fin 167 := 2
/-- Bank register `NatOfWord.res`. -/
abbrev oRes : Fin 167 := 3
/-- Bank register `IntOfNat.pa`. -/
abbrev iPa : Fin 167 := 11
/-- Bank register `IntOfNat.beta`. -/
abbrev iBeta : Fin 167 := 12
/-- Bank register `IntOfNat.frontier`. -/
abbrev iFrontier : Fin 167 := 13
/-- Bank register `IntOfNat.res`. -/
abbrev iRes : Fin 167 := 14
/-- Input: the list `f` (preserved). -/
abbrev pf2 : Fin 167 := 145
/-- Input: the list `h` (preserved). -/
abbrev ph : Fin 167 := 146
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 167 := 147
/-- Input: `n = deg f` (preserved). -/
abbrev dgf : Fin 167 := 148
/-- Input: `l = deg h` (preserved). -/
abbrev dgh : Fin 167 := 149
/-- The radix (preserved). -/
abbrev beta : Fin 167 := 150
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 167 := 151
/-- The frontier. -/
abbrev frontier : Fin 167 := 152
/-- Output: the address of the block of `|f|²`. -/
abbrev pF : Fin 167 := 153
/-- Output: `k`. -/
abbrev kk : Fin 167 := 154
/-- Output: the address of the Hensel lift `H`. -/
abbrev pH : Fin 167 := 155
/-- Output: the address of the integer `p^k`. -/
abbrev pq : Fin 167 := 156
/-- Output: the address of the block of `(p^k)^{2l}`. -/
abbrev pQ : Fin 167 := 157
/-- The length of `f`. -/
abbrev lf2 : Fin 167 := 158
/-- The length of `h`. -/
abbrev lh : Fin 167 := 159
/-- The address of the block of `bound33 n |f|²`. -/
abbrev pB : Fin 167 := 160
/-- The address of the Hensel cofactor. -/
abbrev pg : Fin 167 := 161
/-- Its length. -/
abbrev lg : Fin 167 := 162
/-- The second list of the lift (unused). -/
abbrev pG : Fin 167 := 163
/-- The address of the block of `p`. -/
abbrev pP : Fin 167 := 164
/-- The address of the block of `p^k`. -/
abbrev pq0 : Fin 167 := 165
/-- `2 l`. -/
abbrev l2 : Fin 167 := 166

/-- The bank of `ListNormSqW`. -/
theorem h36 : 36 ≤ 167 := by norm_num
/-- The bank of `Bound33W`. -/
theorem h54 : 54 ≤ 167 := by norm_num
/-- The bank of `LeastKW`. -/
theorem h50 : 50 ≤ 167 := by norm_num
/-- The bank of `HenselCofactorW`. -/
theorem h76 : 76 ≤ 167 := by norm_num
/-- The bank of `HenselLiftW`. -/
theorem h145 : 145 ≤ 167 := by norm_num
/-- The bank of `NatOfWord`. -/
theorem h10 : 10 ≤ 167 := by norm_num
/-- The bank of `NatPowW`. -/
theorem h33 : 33 ≤ 167 := by norm_num
/-- The bank of `IntOfNat`. -/
theorem h17 : 17 ≤ 167 := by norm_num

/-- A register at or above `145` is outside the bank of size `k ≤ 145`. -/
theorem nb {k : ℕ} (h : k ≤ 167) (hk : k ≤ 145) (j : Fin 167) (hj : 145 ≤ j.val := by decide) :
    ∀ i, natBank h i ≠ j :=
  fun i => natBank_ne h (by omega) i

/-- **The preparation of algorithm (3.3)**: `|f|²`, `bound33`, `k`, the Hensel cofactor and lift,
`p^k` as an integer and `(p^k)^{2l}`. -/
def program : Code .standard 167 := ram[
  lf2 ← *pf2; lh ← *ph;
  ⟪ListNormSqW.call h36 pf2 lf2 beta frontier pF⟫;
  ⟪Bound33W.call h54 dgf pF beta half frontier pB⟫;
  ⟪LeastKW.call h50 pp dgh pB beta half frontier kk⟫;
  ⟪HenselCofactorW.call h76 pf2 lf2 ph lh pp beta half frontier pg⟫;
  lg ← *pg;
  ⟪HenselLiftW.call h145 pf2 lf2 ph lh pg lg pp kk beta half frontier pH pG⟫;
  oV ← pp; oBeta ← beta; oFrontier ← frontier;
  ⟪NatOfWord.program.rename (natBank h10)⟫;
  pP ← oRes; frontier ← oFrontier;
  ⟪NatPowW.call h33 pP kk beta frontier pq0⟫;
  iPa ← pq0; iBeta ← beta; iFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank h17)⟫;
  pq ← iRes; frontier ← iFrontier;
  l2 ← dgh + dgh;
  ⟪NatPowW.call h33 pq0 l2 beta frontier pQ⟫ ]

/-- The instruction bound in the uniform size bound `S`: the closed forms of the callees. -/
def time (S : ℕ) : ℕ :=
  200 * (S + 1) ^ 3 + 1000 * (2 * S + 1) ^ 4 + 1000 * (S + 1) ^ 7 + 2518 * (S + 1) ^ 3 +
    185070 * (S + 1) ^ 7 + 100 * (S + 1) ^ 4 + 100 * (2 * S + 1) ^ 4 + 7 * S + 200

/-- The cells allocated in the uniform size bound `S` (with `4 S²`, which makes `p < radix w`
follow from the width hypothesis). -/
def alloc (S : ℕ) : ℕ :=
  10 * (S + 1) ^ 2 + 100 * (2 * S + 1) ^ 4 + 100 * (S + 1) ^ 5 + 90 * (S + 1) ^ 2 +
    3860 * (S + 1) ^ 6 + 10 * (S + 1) ^ 3 + 10 * (2 * S + 1) ^ 3 + 4 * S * S + S + 20

set_option maxHeartbeats 4000000 in
/-- **The preparation of algorithm (3.3) on the word RAM.** For lists `f` (`IntListAt` at `pf2`)
and `h` (at `ph`) below the frontier `F`, a prime `p` in `pp`, `deg f` in `dgf`, `deg h` in `dgh`,
under the Hensel hypotheses (`h` monic, `f ≡ h g (mod p)` for the cofactor `g`, `h̄`, `ḡ` coprime),
the bounds `CallBound n λ L` of the recorded Hensel lift and the uniform size bound
`FacBound n λ L S` of the input `f₀ ⊇ f` of algorithm (3.5), the program leaves
`k = leastK p l (bound33 n |f|²)` in `kk`, and the addresses of `|f|²`, of the Hensel lift `H`, of
the integer `p^k` and of `(p^k)^{2l}` in `pF`, `pH`, `pq`, `pQ`, within `time S` instructions; the
frontier stays in `[F, F + alloc S]`. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 167) {f₀ f h : List ℤ} {p F S : ℕ} [Fact p.Prime]
    (hf₀ : (toPoly f₀).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀) (hn : deg f ≤ deg f₀)
    (hmon : (toPoly h).Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly (henselCofactor p f h))
    (hcop : IsCoprime ((toPoly h).map (Int.castRingHom (ZMod p)))
      ((toPoly (henselCofactor p f h)).map (Int.castRingHom (ZMod p))))
    (hcb : CallBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length
      (LLLCall.hensel p f h (henselCofactor p f h)
        (leastK p (deg h) (bound33 (deg f) (listNormSq f)))))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hpp : x.regs pp = p) (hdgf : x.regs dgf = deg f) (hdgh : x.regs dgh = deg h)
    (hpf : IntListAt w x.mem (x.regs pf2) f F) (hph : IntListAt w x.mem (x.regs ph) h F)
    (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w program x y (time S) ∧
      y.regs kk = leastK p (deg h) (bound33 (deg f) (listNormSq f)) ∧
      NatAt w y.mem (y.regs pF) (listNormSq f) (y.regs frontier) ∧
      IntListAt w y.mem (y.regs pH)
        (henselLift p f h (henselCofactor p f h)
          (leastK p (deg h) (bound33 (deg f) (listNormSq f)))).1 (y.regs frontier) ∧
      IntAt w y.mem (y.regs pq) ((p : ℤ) ^ leastK p (deg h) (bound33 (deg f) (listNormSq f)))
        (y.regs frontier) ∧
      NatAt w y.mem (y.regs pQ)
        ((p ^ leastK p (deg h) (bound33 (deg f) (listNormSq f))) ^ (2 * deg h))
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pf2 = x.regs pf2 ∧ y.regs ph = x.regs ph ∧ y.regs pp = p ∧
      y.regs dgf = deg f ∧ y.regs dgh = deg h ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  -- the sizes
  obtain ⟨n, hnv⟩ : ∃ n, deg f₀ = n := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, Nat.log 2 (normOne f₀) = lam := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, f₀.length = L := ⟨_, rfl⟩
  have hf0 : toPoly f₀ ≠ 0 := hf₀.ne_zero
  have hFlt := FacAlg.listNormSq_lt hf0 hff₀
  have hBle : bound33 (deg f) (listNormSq f) ≤
      2 ^ (7 * deg f₀ ^ 2 + 4 * deg f₀ * Nat.log 2 (normOne f₀) + 4 * deg f₀) :=
    sz_bound33_le hn (sz_listNormSq_le hf0 hff₀) (Nat.lt_pow_succ_log_self (by norm_num) _)
  rw [hnv, hlam, hL] at hcb hS
  rw [hnv, hlam] at hFlt hBle
  rw [hnv] at hn
  obtain ⟨k, hk⟩ : ∃ k, leastK p (deg h) (bound33 (deg f) (listNormSq f)) = k := ⟨_, rfl⟩
  rw [hk] at hcb ⊢
  obtain ⟨hpB, hkB, hpkB, hfL, hhL, hgL, hfc, hh01, hg01⟩ := hcb
  have hc := hS.c_le
  have hpS := hS.p_le
  have hkS := hS.k_le
  have hpkS := hS.pk_le
  have hLS := hS.L_le
  have hnS := hS.n_le
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hfit' := hfit
  unfold alloc at hfit'
  have hpS' : p ≤ S := by omega
  have h4p : 4 * p * p ≤ 4 * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpS') hpS'
  have hP2 : S + 1 ≤ (S + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hpr : p < radix w := lt_radix_of_fits (hfit'.of_le (by omega))
  have hpw : Fits w p := hfit'.of_le (by omega)
  have hKp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hlogp : Nat.log 2 p + 1 ≤ S := by
    have := Nat.log_le_self 2 p; omega
  have hKf : IntListBound f (coeffBits n lam + 1) := intListBound_of_log_le hfc
  have hKh : IntListBound h (Nat.log 2 p + 1) := by
    intro a ha
    obtain ⟨h0, h1⟩ := hh01 a ha
    have : a.natAbs < p := by omega
    omega
  have hKg : IntListBound (henselCofactor p f h) (Nat.log 2 p + 1) := by
    intro a ha
    obtain ⟨h0, h1⟩ := hg01 a ha
    have : a.natAbs < p := by omega
    omega
  have hdegh : deg h ≤ n := by
    have := length_trim_le h
    unfold deg
    omega
  have hglen := hgL
  have hpk1 : p ^ k < 2 ^ (pkBits n lam + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hBlt : bound33 (deg f) (listNormSq f) < 2 ^ kBound n lam := by
    have : 7 * n ^ 2 + 4 * n * lam + 4 * n < kBound n lam := by unfold kBound; omega
    exact lt_of_le_of_lt hBle (Nat.pow_lt_pow_right (by norm_num) this)
  -- closed forms of the callees
  have T1 := ListNormSqW.time_le_poly (P := S) (show f.length ≤ S by omega)
    (show coeffBits n lam + 1 ≤ S by omega)
  have A1 := ListNormSqW.alloc_le_poly (P := S) (show f.length ≤ S by omega)
    (show coeffBits n lam + 1 ≤ S by omega)
  have T2 := Bound33W.time_le_poly (P := 2 * S) (show deg f ≤ 2 * S by omega)
    (show 2 * coeffBits n lam + 2 ≤ 2 * S by omega)
  have A2 := Bound33W.alloc_le_poly (P := 2 * S) (show deg f ≤ 2 * S by omega)
    (show 2 * coeffBits n lam + 2 ≤ 2 * S by omega)
  have T3 := LeastKW.time_le_poly (P := S) (show kBound n lam ≤ S by omega)
    (show deg h ≤ S by omega) hlogp
  have A3 := LeastKW.alloc_le_poly (P := S) (show kBound n lam ≤ S by omega)
    (show deg h ≤ S by omega) hlogp
  have T4 := FacBounds.henselCof_time_le (S := S) (show f.length ≤ S by omega)
    (show h.length ≤ S by omega) (show coeffBits n lam + 1 ≤ S by omega) hlogp
  have A4 := FacBounds.henselCof_alloc_le (S := S) (show f.length ≤ S by omega)
    (show h.length ≤ S by omega) (show coeffBits n lam + 1 ≤ S by omega) hlogp
  have T5 := FacBounds.hensel_time_le (S := S) (show f.length ≤ S by omega)
    (show h.length ≤ S by omega) (show (henselCofactor p f h).length ≤ S by omega)
    (show k ≤ S by omega) hpS' (show coeffBits n lam + 1 ≤ S by omega) hlogp hlogp
  have A5 := FacBounds.hensel_alloc_le (S := S) (show f.length ≤ S by omega)
    (show h.length ≤ S by omega) (show (henselCofactor p f h).length ≤ S by omega)
    (show k ≤ S by omega) (show coeffBits n lam + 1 ≤ S by omega) hlogp hlogp
  have T7 := NatPowW.time_le_poly (P := S) (show k ≤ S by omega) hlogp
  have A7 := NatPowW.alloc_le_poly (P := S) (show k ≤ S by omega) hlogp
  have T9 := NatPowW.time_le_poly (P := 2 * S) (show 2 * deg h ≤ 2 * S by omega)
    (show pkBits n lam + 1 ≤ 2 * S by omega)
  have A9 := NatPowW.alloc_le_poly (P := 2 * S) (show 2 * deg h ≤ 2 * S by omega)
    (show pkBits n lam + 1 ≤ 2 * S by omega)
  have hdp := digitLen_le_three hw hpw
  have hdq : digitLen w (p ^ k) ≤ pkBits n lam + 1 := by
    have := digitLen_le_log hw (p ^ k)
    omega
  obtain ⟨Pf, hPf⟩ : ∃ q, x.regs pf2 = q := ⟨_, rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ q, x.regs ph = q := ⟨_, rfl⟩
  rw [hPf] at hpf
  rw [hPh] at hph
  have hlf : x.mem Pf = f.length := hpf.2.1
  have hlh : x.mem Ph = h.length := hph.2.1
  have hfPf : Fits w Pf := hfit'.of_le (by have := hpf.1; omega)
  have hfPh : Fits w Ph := hfit'.of_le (by have := hph.1; omega)
  unfold program
  wram_exec [hPf, hPh, hlf, hlh]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 167, q ≠ lf2 → q ≠ lh → x₁.regs q = x.regs q := by
    intro q b₁ b₂; subst hx₁; wram_simp
  -- `|f|²`
  have hc1 := ListNormSqW.call_exec h36 (nb h36 (by norm_num) lf2) (nb h36 (by norm_num) beta)
    (nb h36 (by norm_num) frontier) (nb h36 (by norm_num) pF) (by decide) hw x₁ (rpa := pf2)
    (l := f) (f := F) (K := coeffBits n lam + 1)
    (by rw [g₁ beta (by decide) (by decide), hbeta])
    (by rw [g₁ frontier (by decide) (by decide), hfr])
    (by rw [em₁, g₁ pf2 (by decide) (by decide), hPf]; exact hpf.toView)
    (by subst hx₁; wram_simp [hlf]) hKf (hfit'.of_le (by omega))
  wram_call hc1
    with y₂ ⟨hF₂r, hFsq, hF₂lo, hF₂hi, hm₂, hout₂⟩
  obtain ⟨RF, hRF⟩ : ∃ r, y₂.regs pF = r := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hRF, hF₂e] at hFsq
  rw [hF₂e] at hF₂lo hF₂hi
  have g₂ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ pF → q ≠ frontier → y₂.regs q = x₁.regs q :=
    fun q hq b₁ b₂ => hout₂ q (nb h36 (by norm_num) q hq) b₁ b₂
  -- `bound33`
  have hc2 := Bound33W.call_exec h54 (nb h54 (by norm_num) pF) (nb h54 (by norm_num) beta)
    (nb h54 (by norm_num) half) (nb h54 (by norm_num) frontier) (nb h54 (by norm_num) pB)
    (by decide) hw y₂ (rnn := dgf) (n := deg f) (F := listNormSq f) (f := F₂)
    (KF := 2 * coeffBits n lam + 2)
    (by rw [g₂ beta (by decide) (by decide) (by decide), g₁ beta (by decide) (by decide), hbeta])
    (by rw [g₂ half (by decide) (by decide) (by decide), g₁ half (by decide) (by decide), hhalf])
    hF₂e
    (by rw [g₂ dgf (by decide) (by decide) (by decide), g₁ dgf (by decide) (by decide), hdgf])
    (by rw [hRF]; exact hFsq) hFlt (hfit'.of_le (by omega))
  wram_exec
  wram_call hc2
    with y₃ ⟨hB₃r, hBn, hF₃lo, hF₃hi, hm₃, hout₃⟩
  obtain ⟨RB, hRB⟩ : ∃ r, y₃.regs pB = r := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃e⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
  rw [hRB, hF₃e] at hBn
  rw [hF₃e] at hF₃lo hF₃hi
  have g₃ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ pB → q ≠ frontier → y₃.regs q = y₂.regs q :=
    fun q hq b₁ b₂ => hout₃ q (nb h54 (by norm_num) q hq) b₁ b₂
  -- registers untouched since the start
  have k₃ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ lf2 → q ≠ lh → q ≠ pF → q ≠ pB →
      q ≠ frontier → y₃.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅
    rw [g₃ q hq b₄ b₅, g₂ q hq b₃ b₅, g₁ q b₁ b₂]
  -- `k`
  have hc3 := LeastKW.call_exec h50 (nb h50 (by norm_num) dgh) (nb h50 (by norm_num) pB)
    (nb h50 (by norm_num) beta) (nb h50 (by norm_num) half) (nb h50 (by norm_num) frontier)
    (nb h50 (by norm_num) kk) (by decide) hw y₃ (rpp := pp) (p := p) (l := deg h)
    (B := bound33 (deg f) (listNormSq f)) (f := F₃) (KB := kBound n lam) (Kp := Nat.log 2 p + 1)
    (by rw [k₃ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hbeta])
    (by rw [k₃ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hhalf])
    hF₃e
    (by rw [k₃ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpp])
    (by rw [k₃ dgh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdgh])
    (by rw [hRB]; exact hBn) hBlt hKp hpw (hfit'.of_le (by omega))
  wram_exec
  wram_call hc3
    with y₄ ⟨hk₄, hF₄lo, hF₄hi, hm₄, hout₄⟩
  rw [hk] at hk₄
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄e] at hF₄lo hF₄hi
  have g₄ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ kk → q ≠ frontier → y₄.regs q = y₃.regs q :=
    fun q hq b₁ b₂ => hout₄ q (nb h50 (by norm_num) q hq) b₁ b₂
  have k₄ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ lf2 → q ≠ lh → q ≠ pF → q ≠ pB → q ≠ kk →
      q ≠ frontier → y₄.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆
    rw [g₄ q hq b₅ b₆, k₃ q hq b₁ b₂ b₃ b₄ b₆]
  have hm₄x : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a ha, em₁]
  have hpf₄ : IntListAt w y₄.mem Pf f F₄ := (hpf.mono_mem hm₄x).mono (by omega)
  have hph₄ : IntListAt w y₄.mem Ph h F₄ := (hph.mono_mem hm₄x).mono (by omega)
  have hlf₄ : y₄.regs lf2 = f.length := by
    rw [g₄ lf2 (by decide) (by decide) (by decide), g₃ lf2 (by decide) (by decide) (by decide),
      g₂ lf2 (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp [hlf]
  have hlh₄ : y₄.regs lh = h.length := by
    rw [g₄ lh (by decide) (by decide) (by decide), g₃ lh (by decide) (by decide) (by decide),
      g₂ lh (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp [hlh]
  -- the Hensel cofactor
  have hc4 := HenselCofactorW.call_exec h76 (nb h76 (by norm_num) lf2) (nb h76 (by norm_num) ph)
    (nb h76 (by norm_num) lh) (nb h76 (by norm_num) pp) (nb h76 (by norm_num) beta)
    (nb h76 (by norm_num) half) (nb h76 (by norm_num) frontier) (nb h76 (by norm_num) pg)
    (by decide) hpr (by omega) y₄ (rpa := pf2) (a := f) (b := h) (f := F₄)
    (Ka := coeffBits n lam + 1) (Kb := Nat.log 2 p + 1)
    (by rw [k₄ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta])
    (by rw [k₄ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hhalf])
    hF₄e
    (by rw [k₄ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpp])
    (by rw [k₄ pf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hPf]; exact hpf₄.toView) hlf₄
    (by rw [k₄ ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hPh]; exact hph₄.toView) hlh₄
    hKf hKh (hfit'.of_le (by omega))
  wram_exec
  wram_call hc4
    with y₅ ⟨hg₅, hg₅lo, hF₅lo, hF₅hi, hm₅, hout₅⟩
  obtain ⟨Rg, hRg⟩ : ∃ r, y₅.regs pg = r := ⟨_, rfl⟩
  obtain ⟨F₅, hF₅e⟩ : ∃ F', y₅.regs frontier = F' := ⟨_, rfl⟩
  rw [hRg, hF₅e] at hg₅
  rw [hF₅e] at hF₅lo hF₅hi
  have g₅ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ pg → q ≠ frontier → y₅.regs q = y₄.regs q :=
    fun q hq b₁ b₂ => hout₅ q (nb h76 (by norm_num) q hq) b₁ b₂
  have hlg₅ : y₅.mem Rg = (henselCofactor p f h).length := hg₅.2.1
  have hfRg : Fits w Rg := hfit'.of_le (by have := hg₅.1; omega)
  wram_exec [hRg, hlg₅]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  have g₆ : ∀ q : Fin 167, q ≠ lg → x₆.regs q = y₅.regs q := by
    intro q b₁; subst hx₆; wram_simp
  have k₆ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ lf2 → q ≠ lh → q ≠ pF → q ≠ pB → q ≠ kk →
      q ≠ pg → q ≠ lg → q ≠ frontier → x₆.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
    rw [g₆ q b₇, g₅ q hq b₆ b₈, k₄ q hq b₁ b₂ b₃ b₄ b₅ b₈]
  have hm₆x : ∀ a < F, x₆.mem a = x.mem a := fun a ha => by
    rw [em₆, hm₅ a (by omega), hm₄x a ha]
  -- the Hensel lift
  have hc5 := HenselLiftW.call_exec h145 (nb h145 le_rfl lf2) (nb h145 le_rfl ph)
    (nb h145 le_rfl lh) (nb h145 le_rfl pg) (nb h145 le_rfl lg) (nb h145 le_rfl pp)
    (nb h145 le_rfl kk) (nb h145 le_rfl beta) (nb h145 le_rfl half) (nb h145 le_rfl frontier)
    (nb h145 le_rfl pH) (nb h145 le_rfl pG) (by decide) (by decide) (by decide) hpr x₆
    (rpf := pf2) (f := f) (h := h) (g := henselCofactor p f h) (k := k) (F := F₅)
    (Kf := coeffBits n lam + 1) (Kh := Nat.log 2 p + 1) (Kp := Nat.log 2 p + 1) hmon hfac hcop
    (by rw [k₆ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hbeta])
    (by rw [k₆ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hhalf])
    (by rw [g₆ frontier (by decide), hF₅e])
    (by rw [k₆ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hpp])
    (by rw [g₆ kk (by decide), g₅ kk (by decide) (by decide) (by decide), hk₄])
    (by rw [em₆, k₆ pf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hPf]
        exact ((hpf.mono_mem fun a ha => by rw [← em₆]; exact hm₆x a ha).mono (by omega)).toView)
    (by rw [g₆ lf2 (by decide), g₅ lf2 (by decide) (by decide) (by decide), hlf₄])
    (by rw [em₆, k₆ ph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hPh]
        exact ((hph.mono_mem fun a ha => by rw [← em₆]; exact hm₆x a ha).mono (by omega)).toView)
    (by rw [g₆ lh (by decide), g₅ lh (by decide) (by decide) (by decide), hlh₄])
    (by rw [em₆, g₆ pg (by decide), hRg]; exact hg₅.toView)
    (by subst hx₆; wram_simp [hlg₅])
    hKf hKh hKg hKp (hfit'.of_le (by omega))
  wram_call hc5
    with y₇ ⟨hH₇lo, hH₇, -, -, hF₇hi, hm₇, hout₇⟩
  obtain ⟨RH, hRH⟩ : ∃ r, y₇.regs pH = r := ⟨_, rfl⟩
  obtain ⟨F₇, hF₇e⟩ : ∃ F', y₇.regs frontier = F' := ⟨_, rfl⟩
  rw [hRH, hF₇e] at hH₇
  rw [hRH] at hH₇lo
  rw [hF₇e] at hF₇hi
  have hF₇lo : F₅ ≤ F₇ := by have := hH₇.1; omega
  have g₇ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ pH → q ≠ pG → q ≠ frontier →
      y₇.regs q = x₆.regs q := fun q hq b₁ b₂ b₃ => hout₇ q (nb h145 le_rfl q hq) b₁ b₂ b₃
  have hpp₇ : y₇.regs pp = p := by
    rw [g₇ pp (by decide) (by decide) (by decide) (by decide), k₆ pp (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpp]
  have hbeta₇ : y₇.regs beta = radix w := by
    rw [g₇ beta (by decide) (by decide) (by decide) (by decide), k₆ beta (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  have hkk₇ : y₇.regs kk = k := by
    rw [g₇ kk (by decide) (by decide) (by decide) (by decide), g₆ kk (by decide),
      g₅ kk (by decide) (by decide) (by decide), hk₄]
  -- `p` as a block
  wram_exec [hpp₇, hbeta₇, hF₇e]
  refine WP.name fun x₈ hx₈ => ?_
  have em₈ : x₈.mem = y₇.mem := by subst hx₈; rfl
  have hnw := NatOfWord.exec hw (x₈.comap (natBank h10)) (f := F₇)
    (by show x₈.regs oBeta = radix w; subst hx₈; wram_simp)
    (by show x₈.regs oFrontier = F₇; subst hx₈; wram_simp)
    (by show Fits w (x₈.regs oV); subst hx₈; wram_simp; exact hpw)
    (by show Fits w (F₇ + NatOfWord.alloc (digitLen w (x₈.regs oV)))
        have h' : x₈.regs oV = p := by subst hx₈; wram_simp
        rw [h']; unfold NatOfWord.alloc; exact hfit'.of_le (by omega))
  have hv₈ : (x₈.comap (natBank h10)).regs NatOfWord.vv = p := by
    show x₈.regs oV = p; subst hx₈; wram_simp
  rw [hv₈] at hnw
  wram_call hnw renamed (natBank_injective _) with y₉ ⟨⟨hres₉, hhold₉, hend₉, hhi₉, hm₉, -, -⟩,
    hout₉⟩
  replace hres₉ : y₉.regs oRes = F₇ := hres₉
  obtain ⟨F₉, hF₉e⟩ : ∃ F', y₉.regs oFrontier = F' := ⟨_, rfl⟩
  replace hend₉ : blockEnd w F₇ p ≤ F₉ := hF₉e ▸ hend₉
  replace hhi₉ : F₉ ≤ F₇ + NatOfWord.alloc (digitLen w p) := hF₉e ▸ hhi₉
  have hnatP : NatAt w y₉.mem F₇ p F₉ := ⟨hhold₉, hend₉⟩
  have hF₉lo : F₇ < F₉ := hnatP.lt
  unfold NatOfWord.alloc at hhi₉
  have g₉ : ∀ q : Fin 167, 10 ≤ q.val → y₉.regs q = x₈.regs q := fun q hq =>
    hout₉ q (natBank_ne _ hq)
  have k₉ : ∀ q : Fin 167, 145 ≤ q.val → y₉.regs q = y₇.regs q := by
    intro q hq
    have c₁ : q ≠ oV := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ oBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ oFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₉ q (by omega)]; subst hx₈; wram_simp
  wram_exec [hres₉, hF₉e]
  refine WP.name fun x₁₀ hx₁₀ => ?_
  have em₁₀ : x₁₀.mem = y₉.mem := by subst hx₁₀; rfl
  have g₁₀ : ∀ q : Fin 167, q ≠ pP → q ≠ frontier → x₁₀.regs q = y₉.regs q := by
    intro q b₁ b₂; subst hx₁₀; wram_simp
  -- `p^k`
  have hc6 := NatPowW.call_exec h33 (nb h33 (by norm_num) kk) (nb h33 (by norm_num) beta)
    (nb h33 (by norm_num) frontier) (nb h33 (by norm_num) pq0) (by decide) hw x₁₀ (rpa := pP)
    (A := p) (f := F₉) (e := k) (K := Nat.log 2 p + 1)
    (by rw [g₁₀ beta (by decide) (by decide), k₉ beta (by decide), hbeta₇])
    (by subst hx₁₀; wram_simp [hF₉e])
    (by rw [em₁₀]; have h' : x₁₀.regs pP = F₇ := by subst hx₁₀; wram_simp [hres₉]
        rw [h']; exact hnatP)
    (by rw [g₁₀ kk (by decide) (by decide), k₉ kk (by decide), hkk₇]) hKp
    (hfit'.of_le (by omega))
  wram_call hc6
    with y₁₁ ⟨hq₁₁lo, hq₁₁, hF₁₁lo, hF₁₁hi, hm₁₁, hout₁₁⟩
  obtain ⟨Rq0, hRq0⟩ : ∃ r, y₁₁.regs pq0 = r := ⟨_, rfl⟩
  obtain ⟨F₁₁, hF₁₁e⟩ : ∃ F', y₁₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hRq0, hF₁₁e] at hq₁₁
  rw [hF₁₁e] at hF₁₁lo hF₁₁hi
  have g₁₁ : ∀ q : Fin 167, 145 ≤ q.val → q ≠ pq0 → q ≠ frontier → y₁₁.regs q = x₁₀.regs q :=
    fun q hq b₁ b₂ => hout₁₁ q (nb h33 (by norm_num) q hq) b₁ b₂
  -- `p^k` as an integer
  wram_exec [hRq0, g₁₁ beta (by decide) (by decide) (by decide),
    g₁₀ beta (by decide) (by decide), k₉ beta (by decide), hbeta₇, hF₁₁e]
  refine WP.name fun x₁₂ hx₁₂ => ?_
  have em₁₂ : x₁₂.mem = y₁₁.mem := by subst hx₁₂; rfl
  have hion := IntOfNat.exec hw (x₁₂.comap (natBank h17)) (A := p ^ k) (f := F₁₁)
    (by show x₁₂.regs iBeta = radix w; subst hx₁₂; wram_simp)
    (by show x₁₂.regs iFrontier = F₁₁; subst hx₁₂; wram_simp)
    (by show NatAt w x₁₂.mem (x₁₂.regs iPa) (p ^ k) F₁₁; rw [em₁₂]; subst hx₁₂; wram_simp
        exact hq₁₁)
    (hfit'.of_le (by unfold IntOfNat.alloc; omega))
  wram_call hion renamed (natBank_injective _) with y₁₃ ⟨⟨hres₁₃, hint₁₃, hhi₁₃, hm₁₃, -, -⟩,
    hout₁₃⟩
  replace hres₁₃ : y₁₃.regs iRes = F₁₁ := hres₁₃
  obtain ⟨F₁₃, hF₁₃e⟩ : ∃ F', y₁₃.regs iFrontier = F' := ⟨_, rfl⟩
  replace hint₁₃ : IntAt w y₁₃.mem F₁₁ ((p ^ k : ℕ) : ℤ) F₁₃ := hF₁₃e ▸ hint₁₃
  replace hhi₁₃ : F₁₃ ≤ F₁₁ + IntOfNat.alloc (digitLen w (p ^ k)) := hF₁₃e ▸ hhi₁₃
  have hF₁₃lo : F₁₁ < F₁₃ := hint₁₃.lt
  unfold IntOfNat.alloc at hhi₁₃
  have g₁₃ : ∀ q : Fin 167, 17 ≤ q.val → y₁₃.regs q = x₁₂.regs q := fun q hq =>
    hout₁₃ q (natBank_ne _ hq)
  have k₁₃ : ∀ q : Fin 167, 145 ≤ q.val → y₁₃.regs q = y₁₁.regs q := by
    intro q hq
    have c₁ : q ≠ iPa := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ iBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ iFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₁₃ q (by omega)]; subst hx₁₂; wram_simp
  have hdgh₁₃ : y₁₃.regs dgh = deg h := by
    rw [k₁₃ dgh (by decide), g₁₁ dgh (by decide) (by decide) (by decide),
      g₁₀ dgh (by decide) (by decide), k₉ dgh (by decide),
      g₇ dgh (by decide) (by decide) (by decide) (by decide),
      k₆ dgh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hdgh]
  have hfdh : Fits w (deg h + deg h) := hfit'.of_le (by omega)
  wram_exec [hres₁₃, hF₁₃e, hdgh₁₃]
  refine WP.name fun x₁₄ hx₁₄ => ?_
  have em₁₄ : x₁₄.mem = y₁₃.mem := by subst hx₁₄; rfl
  have g₁₄ : ∀ q : Fin 167, q ≠ pq → q ≠ frontier → q ≠ l2 → x₁₄.regs q = y₁₃.regs q := by
    intro q b₁ b₂ b₃; subst hx₁₄; wram_simp
  have hq0₁₄ : x₁₄.regs pq0 = Rq0 := by
    rw [g₁₄ pq0 (by decide) (by decide) (by decide), k₁₃ pq0 (by decide), hRq0]
  -- `(p^k)^{2l}`
  have hc7 := NatPowW.call_exec h33 (nb h33 (by norm_num) l2) (nb h33 (by norm_num) beta)
    (nb h33 (by norm_num) frontier) (nb h33 (by norm_num) pQ) (by decide) hw x₁₄ (rpa := pq0)
    (A := p ^ k) (f := F₁₃) (e := 2 * deg h) (K := pkBits n lam + 1)
    (by rw [g₁₄ beta (by decide) (by decide) (by decide), k₁₃ beta (by decide),
      g₁₁ beta (by decide) (by decide) (by decide), g₁₀ beta (by decide) (by decide),
      k₉ beta (by decide), hbeta₇])
    (by subst hx₁₄; wram_simp [hF₁₃e])
    (by rw [em₁₄, hq0₁₄]
        exact ((hq₁₁.mono_mem fun a ha => by rw [hm₁₃ a ha, em₁₂]).mono (by omega)))
    (by subst hx₁₄; wram_simp [hdgh₁₃]; omega) hpk1
    (hfit'.of_le (by omega))
  wram_call hc7
    with y ⟨hQlo, hQ, hFylo, hFyhi, hmy, houty⟩
  have gy : ∀ q : Fin 167, 145 ≤ q.val → q ≠ pQ → q ≠ frontier → y.regs q = x₁₄.regs q :=
    fun q hq b₁ b₂ => houty q (nb h33 (by norm_num) q hq) b₁ b₂
  -- registers at the end
  have hreg (q : Fin 167) (hq : 145 ≤ q.val := by decide) (b₁ : q ≠ pQ := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ pq := by decide) (b₄ : q ≠ l2 := by decide)
      (b₅ : q ≠ pq0 := by decide) (b₆ : q ≠ pP := by decide) : y.regs q = y₇.regs q := by
    rw [gy q hq b₁ b₂, g₁₄ q b₃ b₂ b₄, k₁₃ q hq, g₁₁ q hq b₅ b₂, g₁₀ q b₆ b₂, k₉ q hq]
  have hreg' (q : Fin 167) (hq : 145 ≤ q.val := by decide) (b₁ : q ≠ pQ := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ pq := by decide) (b₄ : q ≠ l2 := by decide)
      (b₅ : q ≠ pq0 := by decide) (b₆ : q ≠ pP := by decide) (b₇ : q ≠ pH := by decide)
      (b₈ : q ≠ pG := by decide) (c₁ : q ≠ lf2 := by decide) (c₂ : q ≠ lh := by decide)
      (c₃ : q ≠ pF := by decide) (c₄ : q ≠ pB := by decide) (c₅ : q ≠ kk := by decide)
      (c₆ : q ≠ pg := by decide) (c₇ : q ≠ lg := by decide) : y.regs q = x.regs q := by
    rw [hreg q hq b₁ b₂ b₃ b₄ b₅ b₆, g₇ q hq b₇ b₈ b₂, k₆ q hq c₁ c₂ c₃ c₄ c₅ c₆ c₇ b₂]
  have hmyx : ∀ a < F, y.mem a = x.mem a := fun a ha => by
    rw [hmy a (by omega), em₁₄, hm₁₃ a (by omega), em₁₂, hm₁₁ a (by omega), em₁₀,
      hm₉ a (by omega), em₈, hm₇ a (by omega), hm₆x a ha]
  obtain ⟨Fy, hFye⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  rw [hFye] at hQ hFylo hFyhi
  -- memory frames for the outputs
  have hmyF₂ : ∀ a < F₂, y.mem a = y₂.mem a := fun a ha => by
    rw [hmy a (by omega), em₁₄, hm₁₃ a (by omega), em₁₂, hm₁₁ a (by omega), em₁₀,
      hm₉ a (by omega), em₈, hm₇ a (by omega), em₆, hm₅ a (by omega), hm₄ a (by omega),
      hm₃ a ha]
  have hmyF₇ : ∀ a < F₇, y.mem a = y₇.mem a := fun a ha => by
    rw [hmy a (by omega), em₁₄, hm₁₃ a (by omega), em₁₂, hm₁₁ a (by omega), em₁₀,
      hm₉ a (by omega), em₈]
  have hmyF₁₃ : ∀ a < F₁₃, y.mem a = y₁₃.mem a := fun a ha => by
    rw [hmy a ha, em₁₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => hmyx a ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time
    unfold NatOfWord.time at *
    unfold IntOfNat.time
    omega
  · rw [hreg kk, hkk₇]
  · rw [hreg pF, g₇ pF (by decide) (by decide) (by decide) (by decide), g₆ pF (by decide),
      g₅ pF (by decide) (by decide) (by decide), g₄ pF (by decide) (by decide) (by decide),
      g₃ pF (by decide) (by decide) (by decide), hRF, hFye]
    exact (hFsq.mono_mem hmyF₂).mono (by omega)
  · rw [hreg pH, hRH, hFye]
    exact (hH₇.mono_mem hmyF₇).mono (by omega)
  · rw [gy pq (by decide) (by decide) (by decide), hFye]
    have h' : x₁₄.regs pq = F₁₁ := by subst hx₁₄; wram_simp [hres₁₃]
    rw [h', ← Nat.cast_pow]
    exact (hint₁₃.mono_mem hmyF₁₃).mono (by omega)
  · rw [hFye]; exact hQ
  · omega
  · unfold alloc
    omega
  · rw [hreg' pf2]
  · rw [hreg' ph]
  · rw [hreg' pp, hpp]
  · rw [hreg' dgf, hdgf]
  · rw [hreg' dgh, hdgh]
  · rw [hreg' beta, hbeta]
  · rw [hreg' half, hhalf]

/-- Call `Alg33PrepW.program` in the bank `0, …, 166` of a file of `m ≥ 167` registers: copy the
arguments, run, copy the results and the new frontier back. -/
def call {m : ℕ} (h : 167 ≤ m) (rf rh rp rdf rdh rbeta rhalf rfr rF rk rH rq rQ : Fin m) :
    Code .standard m :=
  let g := natBank h
  let bf := g pf2; let bh := g ph; let bp := g pp; let bdf := g dgf; let bdh := g dgh
  let bbeta := g beta; let bhalf := g half; let bfr := g frontier; let bF := g pF
  let bk := g kk; let bH := g pH; let bq := g pq; let bQ := g pQ
  ram[ bf ← rf; bh ← rh; bp ← rp; bdf ← rdf; bdh ← rdh; bbeta ← rbeta; bhalf ← rhalf;
    bfr ← rfr; ⟪program.rename g⟫; rF ← bF; rk ← bk; rH ← bH; rq ← bq; rQ ← bQ; rfr ← bfr ]

set_option maxHeartbeats 1000000 in
/-- **Calling the preparation.** `Alg33PrepW.exec` through `call`, for caller registers outside
the bank: the outputs in `rF`, `rk`, `rH`, `rq`, `rQ`, the new frontier in `rfr`; every register
outside the bank other than these is unchanged. -/
theorem call_exec {m w : ℕ} (h : 167 ≤ m) {rf rh rp rdf rdh rbeta rhalf rfr rF rk rH rq rQ : Fin m}
    (hrh : ∀ i, natBank h i ≠ rh) (hrp : ∀ i, natBank h i ≠ rp)
    (hrdf : ∀ i, natBank h i ≠ rdf) (hrdh : ∀ i, natBank h i ≠ rdh)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrF : ∀ i, natBank h i ≠ rF) (hrk : ∀ i, natBank h i ≠ rk)
    (hrH : ∀ i, natBank h i ≠ rH) (hrq : ∀ i, natBank h i ≠ rq) (hrQ : ∀ i, natBank h i ≠ rQ)
    (d₁ : rF ≠ rk) (d₂ : rF ≠ rH) (d₃ : rF ≠ rq) (d₄ : rF ≠ rQ) (d₅ : rF ≠ rfr) (d₆ : rk ≠ rH)
    (d₇ : rk ≠ rq) (d₈ : rk ≠ rQ) (d₉ : rk ≠ rfr) (d₁₀ : rH ≠ rq) (d₁₁ : rH ≠ rQ)
    (d₁₂ : rH ≠ rfr) (d₁₃ : rq ≠ rQ) (d₁₄ : rq ≠ rfr) (d₁₅ : rQ ≠ rfr)
    (hw : 2 ≤ w) (x : Data m) {f₀ f h' : List ℤ} {p F S : ℕ} [Fact p.Prime]
    (hf₀ : (toPoly f₀).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀) (hn : deg f ≤ deg f₀)
    (hmon : (toPoly h').Monic)
    (hfac : C (p : ℤ) ∣ toPoly f - toPoly h' * toPoly (henselCofactor p f h'))
    (hcop : IsCoprime ((toPoly h').map (Int.castRingHom (ZMod p)))
      ((toPoly (henselCofactor p f h')).map (Int.castRingHom (ZMod p))))
    (hcb : CallBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length
      (LLLCall.hensel p f h' (henselCofactor p f h')
        (leastK p (deg h') (bound33 (deg f) (listNormSq f)))))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hpp : x.regs rp = p) (hdgf : x.regs rdf = deg f) (hdgh : x.regs rdh = deg h')
    (hpf : IntListAt w x.mem (x.regs rf) f F) (hph : IntListAt w x.mem (x.regs rh) h' F)
    (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w (call h rf rh rp rdf rdh rbeta rhalf rfr rF rk rH rq rQ) x y (time S + 14) ∧
      y.regs rk = leastK p (deg h') (bound33 (deg f) (listNormSq f)) ∧
      NatAt w y.mem (y.regs rF) (listNormSq f) (y.regs rfr) ∧
      IntListAt w y.mem (y.regs rH)
        (henselLift p f h' (henselCofactor p f h')
          (leastK p (deg h') (bound33 (deg f) (listNormSq f)))).1 (y.regs rfr) ∧
      IntAt w y.mem (y.regs rq) ((p : ℤ) ^ leastK p (deg h') (bound33 (deg f) (listNormSq f)))
        (y.regs rfr) ∧
      NatAt w y.mem (y.regs rQ)
        ((p ^ leastK p (deg h') (bound33 (deg f) (listNormSq f))) ^ (2 * deg h')) (y.regs rfr) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rF → j ≠ rk → j ≠ rH → j ≠ rq → j ≠ rQ → j ≠ rfr →
        y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (Alg33PrepW.exec hw (x₁.comap (natBank h)) (f₀ := f₀) (f := f) (h := h') (p := p)
    (F := F) (S := S) hf₀ hff₀ hn hmon hfac hcop hcb hS
    (by show x₁.regs (natBank h beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank h half) = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (natBank h frontier) = F; subst hx₁; wram_simp [hfr])
    (by show x₁.regs (natBank h pp) = p; subst hx₁; wram_simp [hpp])
    (by show x₁.regs (natBank h dgf) = deg f; subst hx₁; wram_simp [hdgf])
    (by show x₁.regs (natBank h dgh) = deg h'; subst hx₁; wram_simp [hdgh])
    (by show IntListAt w x₁.mem (x₁.regs (natBank h pf2)) f F; rw [em₁]; subst hx₁; wram_simp
        exact hpf)
    (by show IntListAt w x₁.mem (x₁.regs (natBank h ph)) h' F; rw [em₁]; subst hx₁; wram_simp
        exact hph)
    hfit)
    renamed (natBank_injective h) with y
      ⟨⟨hk, hF', hH, hq, hQ, hF₁, hF₂, hmem, -, -, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hk, by wram_simp; exact hF', by wram_simp; exact hH,
    by wram_simp; exact hq, by wram_simp; exact hQ, by wram_simp; exact hF₁,
    by wram_simp; exact hF₂, fun a ha => ?_, fun j hj b₁ b₂ b₃ b₄ b₅ b₆ => ?_⟩
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end Alg33PrepW

end ShortestVectorLIP.WordRAM
