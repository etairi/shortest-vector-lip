import ShortestVectorLIP.WordRAM.FactorLLL82.AlgFacts
import ShortestVectorLIP.WordRAM.FactorLLL82.LatTable
import ShortestVectorLIP.WordRAM.FactorLLL82.LatTable2
import ShortestVectorLIP.WordRAM.FactorLLL82.Test217
import ShortestVectorLIP.WordRAM.LLL.LLLW12

/-!
# Algorithm (3.1) of [LLL82] on the word RAM

"Applying algorithm (1.15) we find a reduced basis `b_1, b_2, …, b_{m+1}` for `L`. If
`|b_1| ≥ (p^{kl}/|f|^m)^{1/n}` then … the algorithm stops. If `|b_1| < (p^{kl}/|f|^m)^{1/n}` then …
`h₀ = gcd(b_1, b_2, …, b_t)` with `t` as in (2.16)" ([LLL82, (3.1)]). At Level F this is
`Factoring.alg31 p k f h m`: the basis `latBasis (p^k) h l m` of `L`, its reduction `LLL.lllInt`,
the integer tests `test217` of (2.15)/(2.17), `t = lastIdx`, and `gcdPrim (firstRows b t)`. This
file computes it on the word RAM, composing `LatBasisW`, `LLLIntW`, `Test217W`, `FirstRowsW` and
`GcdPrimW`. No numbered statement of the paper is proved here.

## The program

`Alg31W.program` (`180` registers; the callees in the bank `0, …, 159`). The data shared by all
calls of algorithm (3.1) in algorithm (3.3) are inputs: the integer `p^k`, the numbers `|f|²` and
`(p^k)^{2l}`, the lift `h` and its degree `l`, `deg f` and `m`. The output is a flag (`1` for a
success, `alg31 = some r`) and the address of `r`.

## Costs

Under the hypotheses of `Factoring.sz_calls31_bound` (the size bounds of the recorded calls: the
reduction and, on success, the elimination of the gcd matrix) and the uniform size bound
`FacBound n λ L S`: the dimension `m + 1`, the bit length of the input of the reduction
(`FacAlg.lll_bits_le`), of its output (`FacAlg.lllInt_natAbs_lt`) and of `|f|²` are at most `2 S`,
and `(p^k)^{2l} < 2^{2 S² + 1}`; the program runs within `time S` instructions.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace Alg31W

/-! ### The program -/

/-- Bank register `LLLIntW.ptab`. -/
abbrev lPtab : Fin 180 := 130
/-- Bank register `LLLIntW.beta`. -/
abbrev lBeta : Fin 180 := 131
/-- Bank register `LLLIntW.half`. -/
abbrev lHalf : Fin 180 := 132
/-- Bank register `LLLIntW.res`. -/
abbrev lRes : Fin 180 := 133
/-- Bank register `LLLIntW.frontier`. -/
abbrev lFrontier : Fin 180 := 134
/-- Input: the lift `h` (preserved). -/
abbrev ph : Fin 180 := 160
/-- Input: `l = deg h` (preserved). -/
abbrev ll : Fin 180 := 161
/-- Input: the integer `p^k` (preserved). -/
abbrev pq : Fin 180 := 162
/-- Input: the number `(p^k)^{2l}` (preserved). -/
abbrev pQ : Fin 180 := 163
/-- Input: the number `|f|²` (preserved). -/
abbrev pF : Fin 180 := 164
/-- Input: `n = deg f` (preserved). -/
abbrev nn : Fin 180 := 165
/-- Input: `m` (preserved). -/
abbrev mm : Fin 180 := 166
/-- The radix (preserved). -/
abbrev beta : Fin 180 := 167
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 180 := 168
/-- The frontier. -/
abbrev frontier : Fin 180 := 169
/-- Output: `1` for a success, `0` otherwise. -/
abbrev ok : Fin 180 := 170
/-- Output: the address of the result (on a success). -/
abbrev res : Fin 180 := 171
/-- The length of `h`. -/
abbrev lh : Fin 180 := 172
/-- The address of the basis of `L`. -/
abbrev pz : Fin 180 := 173
/-- The address of the reduced basis. -/
abbrev pb : Fin 180 := 174
/-- The test (2.15). -/
abbrev ok0 : Fin 180 := 175
/-- `t`. -/
abbrev tt : Fin 180 := 176
/-- The address of the rows `b_1, …, b_t`. -/
abbrev pbs : Fin 180 := 177
/-- Constant one. -/
abbrev one : Fin 180 := 178
/-- Constant zero. -/
abbrev zero : Fin 180 := 179

/-- The bank of `LatBasisW`. -/
theorem h21 : 21 ≤ 180 := by norm_num
/-- The bank of `LLLIntW`. -/
theorem h160 : 160 ≤ 180 := by norm_num
/-- The bank of `Test217W`. -/
theorem h55 : 55 ≤ 180 := by norm_num
/-- The bank of `FirstRowsW`. -/
theorem h16 : 16 ≤ 180 := by norm_num
/-- The bank of `GcdPrimW`. -/
theorem h146 : 146 ≤ 180 := by norm_num

/-- A register at or above `160` is outside the bank of size `k ≤ 160`. -/
theorem nb {k : ℕ} (h : k ≤ 180) (hk : k ≤ 160) (j : Fin 180) (hj : 160 ≤ j.val := by decide) :
    ∀ i, natBank h i ≠ j :=
  fun i => natBank_ne h (by omega) i

/-- **Algorithm (3.1) on the word RAM**: the basis of `L`, its reduction, the tests, and on
success the gcd of the first `t` rows. -/
def program : Code .standard 180 := ram[
  one ← #1; zero ← #0; lh ← *ph;
  ⟪LatBasisW.call h21 pq ph lh ll mm frontier pz⟫;
  lPtab ← pz; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LLLIntW.program.rename (natBank h160)⟫;
  pb ← lRes; frontier ← lFrontier;
  ⟪Test217W.call h55 pb pF pQ mm nn beta frontier ok0 tt⟫;
  if ok0 = one then [
    ⟪FirstRowsW.call h16 pb tt frontier pbs⟫;
    ⟪GcdPrimW.call h146 pbs beta half frontier res⟫;
    ok ← one ]
  else [ ok ← zero ] ]

/-- The instruction bound in the uniform size bound `S`. -/
def time (S : ℕ) : ℕ :=
  LatBasisW.time S + 2 ^ 20 * (3 * S + 1) ^ 9 + Test217W.time S S S (2 * S) (2 * S * S + 1) +
    FirstRowsW.time S S + GcdPrimW.time S S S + 60

/-- The cells allocated in the uniform size bound `S`. -/
def alloc (S : ℕ) : ℕ :=
  LatBasisW.alloc S + 2 ^ 14 * (3 * S + 1) ^ 8 + Test217W.alloc S S S (2 * S) +
    FirstRowsW.alloc S S + GcdPrimW.alloc S S S + 10

/-- `alg31` by its definition. -/
theorem alg31_eq (p k : ℕ) (f h : List ℤ) (m : ℕ) :
    alg31 p k f h m =
      if test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
          (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)) 0 then
        some (gcdPrim (firstRows (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m))
          (lastIdx (test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
            (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m))) (m + 1))))
      else none := rfl

set_option maxHeartbeats 4000000 in
/-- **Algorithm (3.1) on the word RAM.** For the lift `h` (`IntListAt` at `ph`) with `l = deg h`
in `ll`, the integer `p^k` at `pq`, `(p^k)^{2l}` at `pQ`, `|f|²` at `pF`, `deg f` in `nn` and `m`
in `mm`, all below the frontier `F`, under the hypotheses of `Factoring.sz_calls31_bound` for the
input `f₀` of algorithm (3.5) (with `f ∣ f₀`) and the uniform size bound `FacBound n λ L S`, the
program sets `ok` to `1` if `alg31 p k f h m` is a success and to `0` otherwise, and on a success
leaves the address of the result in `res`, within `time S` instructions; the frontier stays in
`[F, F + alloc S]`. Memory below `F` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 180) {f₀ f h : List ℤ} {p k m F S : ℕ}
    [Fact p.Prime] {h₀ : ℤ[X]}
    (hf₀ : (toPoly f₀).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀)
    (HH : LLLHyp p k (toPoly f) (toPoly h)) (h0 : IsH0 p (toPoly f) (toPoly h) h₀)
    (hm : deg h ≤ m) (hmn : m + 1 ≤ deg f₀)
    (h214 : 2 ^ (m * deg f) * (2 * m).choose m ^ deg f * listNormSq f ^ (m + deg f) <
      (p ^ k) ^ (2 * deg h))
    (hHb : ∀ i, 0 ≤ h.getD i 0 ∧ h.getD i 0 < (p : ℤ) ^ k)
    (hpk : Nat.log 2 (p ^ k) ≤ pkBits (deg f₀) (Nat.log 2 (normOne f₀)))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hph : IntListAt w x.mem (x.regs ph) h F) (hll : x.regs ll = deg h)
    (hq : IntAt w x.mem (x.regs pq) ((p : ℤ) ^ k) F)
    (hQ : NatAt w x.mem (x.regs pQ) ((p ^ k) ^ (2 * deg h)) F)
    (hF : NatAt w x.mem (x.regs pF) (listNormSq f) F) (hnn : x.regs nn = deg f)
    (hmm : x.regs mm = m) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w program x y (time S) ∧
      y.regs ok = (if (alg31 p k f h m).isSome then 1 else 0) ∧
      (∀ r, alg31 p k f h m = some r → IntListAt w y.mem (y.regs res) r (y.regs frontier)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      y.regs ph = x.regs ph ∧ y.regs ll = deg h ∧ y.regs pq = x.regs pq ∧
      y.regs pQ = x.regs pQ ∧ y.regs pF = x.regs pF ∧ y.regs nn = deg f ∧ y.regs mm = m ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  -- the recorded calls
  have hcalls := sz_calls31_bound (f := f₀) (f₂ := f) (H := h) HH h0 hm hmn h214 hHb hpk
  have hf0 : toPoly f₀ ≠ 0 := hf₀.ne_zero
  have hFlt := FacAlg.listNormSq_lt hf0 hff₀
  have hdegf : deg f ≤ deg f₀ := by
    rw [deg_eq, deg_eq]; exact natDegree_le_of_dvd hff₀ hf0
  obtain ⟨n, hnv⟩ : ∃ n, deg f₀ = n := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, Nat.log 2 (normOne f₀) = lam := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, f₀.length = L := ⟨_, rfl⟩
  rw [hnv, hlam, hL] at hcalls hS
  rw [hnv, hlam] at hpk hFlt
  rw [hnv] at hmn hdegf
  set z := latBasis ((p : ℤ) ^ k) h (deg h) m with hz
  set b := LLL.lllInt z with hb
  set ok' := test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h)) b with hok'
  set t := lastIdx ok' (m + 1) with ht
  have hcl : CallBound n lam L (LLLCall.lll m z) := hcalls _ List.mem_cons_self
  have hnS := hS.n_le
  have hcS := hS.c_le
  have hpkS := hS.pk_le
  have hbaS := hS.bareiss_le
  have hlS := hS.lll_le
  have hLz : Nat.log 2 (LLL.maxNormSq z) + 1 ≤ lllBits n lam :=
    FacAlg.lll_bits_le hmn hHb hpk
  have hli : LinearIndependent ℤ z := FacAlg.latBasis_li HH.monic hm
  have hKb : ∀ i j, (b i j).natAbs < 2 ^ lllBits n lam := FacAlg.lllInt_natAbs_lt hcl
  have hKQ : (p ^ k) ^ (2 * deg h) < 2 ^ ((pkBits n lam + 1) * (2 * deg h) + 1) := by
    have h1 := FacAlg.pow_pow_le (p := p) (k := k) (l := deg h)
    have h2 : 2 ^ ((Nat.log 2 (p ^ k) + 1) * (2 * deg h)) ≤
        2 ^ ((pkBits n lam + 1) * (2 * deg h)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have h3 : 2 ^ ((pkBits n lam + 1) * (2 * deg h)) <
        2 ^ ((pkBits n lam + 1) * (2 * deg h) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hKQS : (pkBits n lam + 1) * (2 * deg h) + 1 ≤ 2 * S * S + 1 := by
    have : (pkBits n lam + 1) * (2 * deg h) ≤ S * (2 * S) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e : S * (2 * S) = 2 * S * S := by ring
    omega
  have ht1 : t ≤ m + 1 := (lastIdx_spec _ _).1
  -- closed forms and monotonicity
  have TL := LatBasisW.time_mono (show m ≤ S by omega)
  have AL := LatBasisW.alloc_mono (show m ≤ S by omega)
  have TLL : LLLIntW.time (m + 1) (m + 1) (Nat.log 2 (LLL.maxNormSq z) + 1) ≤
      2 ^ 20 * (3 * S + 1) ^ 9 :=
    (LLLIntW.time_le _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 9))
  have ALL : LLLIntW.alloc (m + 1) (m + 1) (Nat.log 2 (LLL.maxNormSq z) + 1) ≤
      2 ^ 14 * (3 * S + 1) ^ 8 :=
    (LLLIntW.alloc_le _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8))
  have TT := Test217W.time_mono (show m ≤ S by omega) (show deg f ≤ S by omega)
    (show lllBits n lam ≤ S by omega) (show 2 * coeffBits n lam + 2 ≤ 2 * S by omega) hKQS
  have AT := Test217W.alloc_mono (show m ≤ S by omega) (show deg f ≤ S by omega)
    (show lllBits n lam ≤ S by omega) (show 2 * coeffBits n lam + 2 ≤ 2 * S by omega)
  have TF := FirstRowsW.time_mono (show t ≤ S by omega) (show m + 1 ≤ S by omega)
  have AF := FirstRowsW.alloc_mono (show t ≤ S by omega) (show m + 1 ≤ S by omega)
  have TG := FacBounds.gcdPrim_time_mono (show t ≤ S by omega) (show m + 1 ≤ S by omega)
    (show bareissBits n lam ≤ S by omega)
  have AG := FacBounds.gcdPrim_alloc_mono (show t ≤ S by omega) (show m + 1 ≤ S by omega)
    (show bareissBits n lam ≤ S by omega)
  have hfit' := hfit
  unfold alloc at hfit'
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨Ph, hPh⟩ : ∃ q, x.regs ph = q := ⟨_, rfl⟩
  rw [hPh] at hph
  have hlh : x.mem Ph = h.length := hph.2.1
  have hfPh : Fits w Ph := hfit'.of_le (by have := hph.1; omega)
  unfold program
  wram_exec [hPh, hlh]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin 180, q ≠ one → q ≠ zero → q ≠ lh → x₁.regs q = x.regs q := by
    intro q b₁ b₂ b₃; subst hx₁; wram_simp
  -- the basis of `L`
  have hc1 := LatBasisW.call_exec h21 (nb h21 (by norm_num) ph) (nb h21 (by norm_num) lh)
    (nb h21 (by norm_num) ll) (nb h21 (by norm_num) mm) (nb h21 (by norm_num) frontier)
    (nb h21 (by norm_num) pz) (by decide) hw x₁ (rpq := pq) (q := (p : ℤ) ^ k) (h := h)
    (l := deg h) (m := m) (f := F)
    (by rw [g₁ frontier (by decide) (by decide) (by decide), hfr])
    (by rw [em₁, g₁ pq (by decide) (by decide) (by decide)]; exact hq)
    (by rw [em₁, g₁ ph (by decide) (by decide) (by decide), hPh]; exact hph.toView)
    (by subst hx₁; wram_simp [hlh])
    (by rw [g₁ ll (by decide) (by decide) (by decide), hll])
    (by rw [g₁ mm (by decide) (by decide) (by decide), hmm])
    (hfit'.of_le (by omega))
  wram_call hc1 with y₂ ⟨hz₂lo, hz₂, hF₂lo, hF₂hi, hm₂, hout₂⟩
  obtain ⟨Rz, hRz⟩ : ∃ r, y₂.regs pz = r := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hRz, hF₂e] at hz₂
  rw [hF₂e] at hF₂lo hF₂hi
  have g₂ : ∀ q : Fin 180, 160 ≤ q.val → q ≠ pz → q ≠ frontier → y₂.regs q = x₁.regs q :=
    fun q hq b₁ b₂ => hout₂ q (nb h21 (by norm_num) q hq) b₁ b₂
  have k₂ : ∀ q : Fin 180, 160 ≤ q.val → q ≠ pz → q ≠ frontier → q ≠ one → q ≠ zero →
      q ≠ lh → y₂.regs q = x.regs q := fun q hq b₁ b₂ b₃ b₄ b₅ => by
    rw [g₂ q hq b₁ b₂, g₁ q b₃ b₄ b₅]
  -- the reduction
  wram_exec [hRz, k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), k₂ half (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hbeta, hhalf, hF₂e]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hlll := LLLIntW.exec hw (x₃.comap (natBank h160)) (n := m + 1) (m := m + 1) (z := z)
    (f := F₂) hli
    (by show x₃.regs lBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs lHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs lFrontier = F₂; subst hx₃; wram_simp)
    (by show IntMatTableAt w x₃.mem (x₃.regs lPtab) z F₂; rw [em₃]; subst hx₃; wram_simp
        exact hz₂)
    (hfit'.of_le (by omega))
  wram_call hlll renamed (natBank_injective _) with y₄
    ⟨⟨hb₄, hF₄lo, hF₄hi, hm₄, -, -, -⟩, hout₄⟩
  obtain ⟨Rb, hRb⟩ : ∃ r, y₄.regs lRes = r := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs lFrontier = F' := ⟨_, rfl⟩
  replace hb₄ : IntMatTableAt w y₄.mem Rb b F₄ := by rw [← hRb, ← hF₄e]; exact hb₄
  replace hF₄lo : F₂ ≤ F₄ := hF₄e ▸ hF₄lo
  replace hF₄hi : F₄ ≤ F₂ + LLLIntW.alloc (m + 1) (m + 1) (Nat.log 2 (LLL.maxNormSq z) + 1) :=
    hF₄e ▸ hF₄hi
  have g₄ : ∀ q : Fin 180, 160 ≤ q.val → y₄.regs q = x₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : ∀ q : Fin 180, 160 ≤ q.val → q ≠ pz → q ≠ frontier → q ≠ one → q ≠ zero →
      q ≠ lh → y₄.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅
    rw [g₄ q hq]
    have c₁ : q ≠ lPtab := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ lBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ lHalf := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₄ : q ≠ lFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [← k₂ q hq b₁ b₂ b₃ b₄ b₅]
    subst hx₃; wram_simp
  wram_exec [hRb, hF₄e]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ q : Fin 180, q ≠ pb → q ≠ frontier → x₅.regs q = y₄.regs q := by
    intro q b₁ b₂; subst hx₅; wram_simp
  have hm₅x : ∀ a < F, x₅.mem a = x.mem a := fun a ha => by
    rw [em₅, hm₄ a (by omega), em₃, hm₂ a ha, em₁]
  have hreg₅ (q : Fin 180) (hq : 160 ≤ q.val := by decide) (b₁ : q ≠ pz := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ one := by decide) (b₄ : q ≠ zero := by decide)
      (b₅ : q ≠ lh := by decide) (b₆ : q ≠ pb := by decide) : x₅.regs q = x.regs q := by
    rw [g₅ q b₆ b₂, k₄ q hq b₁ b₂ b₃ b₄ b₅]
  -- the tests
  have hc3 := Test217W.call_exec h55 (nb h55 (by norm_num) pF) (nb h55 (by norm_num) pQ)
    (nb h55 (by norm_num) mm) (nb h55 (by norm_num) nn) (nb h55 (by norm_num) beta)
    (nb h55 (by norm_num) frontier) (nb h55 (by norm_num) ok0) (nb h55 (by norm_num) tt)
    (by decide) (by decide) (by decide) hw x₅ (rpb := pb) (m := m) (n := deg f)
    (F := listNormSq f) (Q := (p ^ k) ^ (2 * deg h)) (f := F₄) (Kb := lllBits n lam)
    (KF := 2 * coeffBits n lam + 2) (KQ := (pkBits n lam + 1) * (2 * deg h) + 1) (b := b)
    (by rw [hreg₅ beta, hbeta]) (by subst hx₅; wram_simp [hF₄e])
    (by rw [em₅]; have h' : x₅.regs pb = Rb := by subst hx₅; wram_simp [hRb]
        rw [h']; exact hb₄)
    hKb
    (by rw [em₅, hreg₅ pF]; exact (hF.mono_mem fun a ha => by
          rw [← em₅]; exact hm₅x a ha).mono (by omega))
    hFlt
    (by rw [em₅, hreg₅ pQ]; exact (hQ.mono_mem fun a ha => by
          rw [← em₅]; exact hm₅x a ha).mono (by omega))
    hKQ (by rw [hreg₅ mm, hmm]) (by rw [hreg₅ nn, hnn]) (hfit'.of_le (by omega))
  wram_call hc3 with y₆ ⟨hok₆, htt₆, hF₆lo, hF₆hi, hm₆, hout₆⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₆e] at hF₆lo hF₆hi
  have g₆ : ∀ q : Fin 180, 160 ≤ q.val → q ≠ ok0 → q ≠ tt → q ≠ frontier →
      y₆.regs q = x₅.regs q := fun q hq b₁ b₂ b₃ => hout₆ q (nb h55 (by norm_num) q hq) b₁ b₂ b₃
  have hreg₆ (q : Fin 180) (hq : 160 ≤ q.val := by decide) (b₁ : q ≠ pz := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ one := by decide) (b₄ : q ≠ zero := by decide)
      (b₅ : q ≠ lh := by decide) (b₆ : q ≠ pb := by decide) (b₇ : q ≠ ok0 := by decide)
      (b₈ : q ≠ tt := by decide) : y₆.regs q = x.regs q := by
    rw [g₆ q hq b₇ b₈ b₂, hreg₅ q hq b₁ b₂ b₃ b₄ b₅ b₆]
  have hone₆ : y₆.regs one = 1 := by
    rw [g₆ one (by decide) (by decide) (by decide) (by decide),
      g₅ one (by decide) (by decide), g₄ one (by decide)]
    subst hx₃; wram_simp
    rw [g₂ one (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp
  have hzero₆ : y₆.regs zero = 0 := by
    rw [g₆ zero (by decide) (by decide) (by decide) (by decide),
      g₅ zero (by decide) (by decide), g₄ zero (by decide)]
    subst hx₃; wram_simp
    rw [g₂ zero (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp
  have hpb₆ : y₆.regs pb = Rb := by
    rw [g₆ pb (by decide) (by decide) (by decide) (by decide)]
    subst hx₅; wram_simp [hRb]
  have hm₆x : ∀ a < F, y₆.mem a = x.mem a := fun a ha => by
    rw [hm₆ a (by omega), hm₅x a ha]
  have hb₆ : IntMatTableAt w y₆.mem Rb b F₆ :=
    (hb₄.mono_mem fun a ha => by rw [hm₆ a ha, em₅]).mono hF₆lo
  -- the final conjuncts on registers
  have hregs (y : Data 180) (hy : ∀ q : Fin 180, 160 ≤ q.val → q ≠ ok → q ≠ res → q ≠ pbs →
      q ≠ frontier → y.regs q = y₆.regs q) :
      y.regs ph = x.regs ph ∧ y.regs ll = deg h ∧ y.regs pq = x.regs pq ∧
        y.regs pQ = x.regs pQ ∧ y.regs pF = x.regs pF ∧ y.regs nn = deg f ∧ y.regs mm = m ∧
        y.regs beta = radix w ∧ y.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy ph (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ ph]
    · rw [hy ll (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ ll, hll]
    · rw [hy pq (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ pq]
    · rw [hy pQ (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ pQ]
    · rw [hy pF (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ pF]
    · rw [hy nn (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ nn, hnn]
    · rw [hy mm (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ mm, hmm]
    · rw [hy beta (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ beta, hbeta]
    · rw [hy half (by decide) (by decide) (by decide) (by decide) (by decide), hreg₆ half, hhalf]
  by_cases htest : ok' 0 = true
  · -- success: the rows and their gcd
    have hok0 : y₆.regs ok0 = 1 := by
      rw [hok₆, ← hok', ite_eq_left htest]
    have hcg : CallBound n lam L (LLLCall.bareiss (gcdTable (firstRows b t))) :=
      hcalls _ (by
        rw [calls31, ← hz, ← hb, ← hok', ← ht, ite_eq_left htest]
        exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    have hrowlen : ∀ x' ∈ firstRows b t, x'.length ≤ m + 1 := by
      intro x' hx'
      obtain ⟨j, -, rfl⟩ := (mem_firstRows b ht1 x').1 hx'
      simp
    wram_exec [hok0, hone₆]
    refine WP.name fun x₇ hx₇ => ?_
    have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
    have g₇ : ∀ q : Fin 180, x₇.regs q = y₆.regs q := by
      intro q; subst hx₇; rfl
    have hc4 := FirstRowsW.call_exec h16 (nb h16 (by norm_num) tt)
      (nb h16 (by norm_num) frontier) (nb h16 (by norm_num) pbs) (by decide) hw x₇ (rpb := pb)
      (r := m + 1) (t := t) (f := F₆) (b := b) (by rw [g₇, hF₆e])
      (by rw [em₇, g₇, hpb₆]; exact hb₆) (by rw [g₇, htt₆]) ht1 (hfit'.of_le (by omega))
    wram_call hc4 with y₈ ⟨hbs₈lo, hbs₈, hF₈lo, hF₈hi, hm₈, hout₈⟩
    obtain ⟨Rbs, hRbs⟩ : ∃ r, y₈.regs pbs = r := ⟨_, rfl⟩
    obtain ⟨F₈, hF₈e⟩ : ∃ F', y₈.regs frontier = F' := ⟨_, rfl⟩
    rw [hRbs, hF₈e] at hbs₈
    rw [hF₈e] at hF₈lo hF₈hi
    have g₈ : ∀ q : Fin 180, 160 ≤ q.val → q ≠ pbs → q ≠ frontier → y₈.regs q = x₇.regs q :=
      fun q hq b₁ b₂ => hout₈ q (nb h16 (by norm_num) q hq) b₁ b₂
    wram_exec
    have hc5 := GcdPrimW.call_exec h146 (nb h146 (by norm_num) beta)
      (nb h146 (by norm_num) half) (nb h146 (by norm_num) frontier) (nb h146 (by norm_num) res)
      (by decide) hw y₈ (rbs := pbs) (bs := firstRows b t) (F := F₈) (L := m + 1) (n := n)
      (lam := lam) (L' := L)
      (by rw [g₈ beta (by decide) (by decide) (by decide), g₇, hreg₆ beta, hbeta])
      (by rw [g₈ half (by decide) (by decide) (by decide), g₇, hreg₆ half, hhalf])
      hF₈e (by rw [hRbs]; exact hbs₈) hrowlen hcg
      (hfit'.of_le (by
        have : (firstRows b t).length = t := by simp [firstRows]
        rw [this]; omega))
    wram_call hc5 with y₉ ⟨hg₉, hF₉lo, hF₉hi, hm₉, hout₉⟩
    have g₉ : ∀ q : Fin 180, 160 ≤ q.val → q ≠ res → q ≠ frontier → y₉.regs q = y₈.regs q :=
      fun q hq b₁ b₂ => hout₉ q (nb h146 (by norm_num) q hq) b₁ b₂
    have hone₉ : y₉.regs one = 1 := by
      rw [g₉ one (by decide) (by decide) (by decide), g₈ one (by decide) (by decide)
        (by decide), g₇, hone₆]
    have hlen_rows : (firstRows b t).length = t := by simp [firstRows]
    rw [hlen_rows] at hF₉hi
    wram_exec [hone₉]
    have hsome : (alg31 p k f h m).isSome = true := by
      rw [alg31_eq, ← hz, ← hb, ← hok', ite_eq_left htest]; rfl
    have eG : GcdPrimW.time (firstRows b t).length (m + 1) (bareissBits n lam) =
        GcdPrimW.time t (m + 1) (bareissBits n lam) := by rw [hlen_rows]
    refine ⟨?_, by wram_simp; rw [hsome]; rfl, fun r hr => ?_, by wram_simp; omega,
      by wram_simp; unfold alloc; omega, fun a ha => ?_, ?_⟩
    · unfold time
      omega
    · rw [alg31_eq, ← hz, ← hb, ← hok', ite_eq_left htest] at hr
      wram_simp
      rw [← Option.some.inj hr, ← ht]
      exact hg₉
    · wram_simp
      rw [hm₉ a (by omega), hm₈ a (by omega), em₇, hm₆x a ha]
    · refine hregs _ fun q hq b₁ b₂ b₃ b₄ => ?_
      wram_simp
      rw [g₉ q hq b₂ b₄, g₈ q hq b₃ b₄, g₇]
  · -- failure
    have hok0 : y₆.regs ok0 = 0 := by
      rw [hok₆, ← hok', ite_eq_right htest]
    have hnone : alg31 p k f h m = none := by
      rw [alg31_eq, ← hz, ← hb, ← hok', ite_eq_right htest]
    wram_exec [hok0, hone₆, hzero₆]
    refine ⟨?_, ?_, fun r hr => ?_, ?_, ?_, fun a ha => ?_, ?_⟩
    · unfold time
      omega
    · wram_simp
      rw [hnone]
      rfl
    · rw [hnone] at hr
      cases hr
    · wram_simp
      omega
    · wram_simp
      unfold alloc
      omega
    · wram_simp
      exact hm₆x a ha
    · refine hregs _ fun q hq b₁ b₂ b₃ b₄ => ?_
      wram_simp

/-- Call `Alg31W.program` in the bank `0, …, 179` of a file of `M ≥ 180` registers: copy the
arguments, run, copy the flag, the result and the new frontier back. -/
def call {M : ℕ} (h : 180 ≤ M) (rh rl rq rQ rF rn rm rbeta rhalf rfr rok rres : Fin M) :
    Code .standard M :=
  let g := natBank h
  let bh := g ph; let bl := g ll; let bq := g pq; let bQ := g pQ; let bF := g pF; let bn := g nn
  let bm := g mm; let bbeta := g beta; let bhalf := g half; let bfr := g frontier
  let bok := g ok; let bres := g res
  ram[ bh ← rh; bl ← rl; bq ← rq; bQ ← rQ; bF ← rF; bn ← rn; bm ← rm; bbeta ← rbeta;
    bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫; rok ← bok; rres ← bres; rfr ← bfr ]

set_option maxHeartbeats 1000000 in
/-- **Calling algorithm (3.1).** `Alg31W.exec` through `call`, for caller registers outside the
bank: the flag in `rok`, on a success the result at the address in `rres`, the new frontier in
`rfr`; every register outside the bank other than these is unchanged. -/
theorem call_exec {M w : ℕ} (h' : 180 ≤ M) {rh rl rq rQ rF rn rm rbeta rhalf rfr rok rres : Fin M}
    (hrl : ∀ i, natBank h' i ≠ rl) (hrq : ∀ i, natBank h' i ≠ rq) (hrQ : ∀ i, natBank h' i ≠ rQ)
    (hrF : ∀ i, natBank h' i ≠ rF) (hrn : ∀ i, natBank h' i ≠ rn) (hrm : ∀ i, natBank h' i ≠ rm)
    (hrbeta : ∀ i, natBank h' i ≠ rbeta) (hrhalf : ∀ i, natBank h' i ≠ rhalf)
    (hrfr : ∀ i, natBank h' i ≠ rfr) (hrok : ∀ i, natBank h' i ≠ rok)
    (hrres : ∀ i, natBank h' i ≠ rres) (d₁ : rok ≠ rres) (d₂ : rok ≠ rfr) (d₃ : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data M) {f₀ f h : List ℤ} {p k m F S : ℕ} [Fact p.Prime] {h₀ : ℤ[X]}
    (hf₀ : (toPoly f₀).IsPrimitive) (hff₀ : toPoly f ∣ toPoly f₀)
    (HH : LLLHyp p k (toPoly f) (toPoly h)) (h0 : IsH0 p (toPoly f) (toPoly h) h₀)
    (hm : deg h ≤ m) (hmn : m + 1 ≤ deg f₀)
    (h214 : 2 ^ (m * deg f) * (2 * m).choose m ^ deg f * listNormSq f ^ (m + deg f) <
      (p ^ k) ^ (2 * deg h))
    (hHb : ∀ i, 0 ≤ h.getD i 0 ∧ h.getD i 0 < (p : ℤ) ^ k)
    (hpk : Nat.log 2 (p ^ k) ≤ pkBits (deg f₀) (Nat.log 2 (normOne f₀)))
    (hS : FacBound (deg f₀) (Nat.log 2 (normOne f₀)) f₀.length S)
    (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = F)
    (hph : IntListAt w x.mem (x.regs rh) h F) (hll : x.regs rl = deg h)
    (hq : IntAt w x.mem (x.regs rq) ((p : ℤ) ^ k) F)
    (hQ : NatAt w x.mem (x.regs rQ) ((p ^ k) ^ (2 * deg h)) F)
    (hF : NatAt w x.mem (x.regs rF) (listNormSq f) F) (hnn : x.regs rn = deg f)
    (hmm : x.regs rm = m) (hfit : Fits w (F + alloc S)) :
    ∃ y, ExecWithin w (call h' rh rl rq rQ rF rn rm rbeta rhalf rfr rok rres) x y (time S + 13) ∧
      y.regs rok = (if (alg31 p k f h m).isSome then 1 else 0) ∧
      (∀ r, alg31 p k f h m = some r → IntListAt w y.mem (y.regs rres) r (y.regs rfr)) ∧
      F ≤ y.regs rfr ∧ y.regs rfr ≤ F + alloc S ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h' i ≠ j) → j ≠ rok → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ex : ∀ j, (∀ i, natBank h' i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (Alg31W.exec hw (x₁.comap (natBank h')) (f₀ := f₀) (f := f) (h := h) (p := p)
    (k := k) (m := m) (F := F) (S := S) hf₀ hff₀ HH h0 hm hmn h214 hHb hpk hS
    (by show x₁.regs (natBank h' beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (natBank h' half) = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (natBank h' frontier) = F; subst hx₁; wram_simp [hfr])
    (by show IntListAt w x₁.mem (x₁.regs (natBank h' ph)) h F; rw [em₁]; subst hx₁; wram_simp
        exact hph)
    (by show x₁.regs (natBank h' ll) = deg h; subst hx₁; wram_simp [hll])
    (by show IntAt w x₁.mem (x₁.regs (natBank h' pq)) ((p : ℤ) ^ k) F; rw [em₁]; subst hx₁
        wram_simp; exact hq)
    (by show NatAt w x₁.mem (x₁.regs (natBank h' pQ)) ((p ^ k) ^ (2 * deg h)) F; rw [em₁]
        subst hx₁; wram_simp; exact hQ)
    (by show NatAt w x₁.mem (x₁.regs (natBank h' pF)) (listNormSq f) F; rw [em₁]; subst hx₁
        wram_simp; exact hF)
    (by show x₁.regs (natBank h' nn) = deg f; subst hx₁; wram_simp [hnn])
    (by show x₁.regs (natBank h' mm) = m; subst hx₁; wram_simp [hmm])
    hfit)
    renamed (natBank_injective h') with y
      ⟨⟨hok, hres, hF₁, hF₂, hmem, -, -, -, -, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hok, fun r hr => by wram_simp; exact hres r hr,
    by wram_simp; exact hF₁, by wram_simp; exact hF₂, fun a ha => ?_,
    fun j hj b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hmem a ha, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end Alg31W

end ShortestVectorLIP.WordRAM
