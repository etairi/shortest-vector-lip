import ShortestVectorLIP.WordRAM.FactorLLL82.NatPow2
import ShortestVectorLIP.Factoring.Algorithm

/-!
# The `k` of algorithm (3.3) on the word RAM

Algorithm (3.3) of Lenstra–Lenstra–Lovász [LLL82] calculates "the least positive integer `k` for
which (2.14) holds with `m` replaced by `n − 1`"; at Level F this is `Factoring.leastK p l B`, the
search `k = 1, 2, …` for `B < (p^k)^{2l}` with fuel `⌊log₂ B⌋ + 1` (`Factoring.leastKAux`), which
returns `⌊log₂ B⌋ + 2` if the fuel runs out. This file computes it exactly, for all inputs, on the
word RAM. No numbered statement of the paper is proved here.

## The program

`LeastKW.program` (`50` registers; `NatBitLen`, `NatOfWord`, `NatPowW`, `NatCmp` and `NatMul` run
in the bank `0, …, 32`): the bit length of `B` (`NatBitLen`, `0` for `B = 0`) gives the end
`L = ⌊log₂ B⌋ + 2` of the search (also for `B = 0`, where the fuel is `1`); the word `p` becomes a
block (`NatOfWord`), which is also `P = p^1`. Then, for `k = 1, 2, …` while `k < L`: the power
`P^{l + l}` (`NatPowW`) is compared with `B` (`NatCmp`); on `B < P^{2l}` the result is `k` and the
loop ends (`k := L`), otherwise `P := P p` (`NatMul`) and `k := k + 1`. The result register starts
at `L`, the value of `leastKAux` when the fuel runs out. The loop invariant records
`leastKAux p l B (L − k) k = leastK p l B` (`LeastKW.Inv`).

## Costs

With `B < 2 ^ K_B` and `p < 2 ^ K_p`, at most `L − 1 ≤ K_B + 1` iterations run, and `p^k` stays
below `2 ^ kp K_B K_p` with `kp K_B K_p = K_p (K_B + 1) + 1` (`NatPowW.pow_lt`). One iteration
costs at most `LeastKW.stepTime K_B l K_p` instructions (the power, the comparison, the product)
and `LeastKW.stepAlloc K_B l K_p` cells; the search costs at most
`LeastKW.time K_B l K_p = (K_B + 1) (stepTime + 2) + 4 K_B + 80` instructions and
`LeastKW.alloc K_B l K_p = K_B + 2 l + 8 + (K_B + 1) stepAlloc` cells. Both are polynomial
(`LeastKW.time_le_poly`, `LeastKW.alloc_le_poly`). The word `p` must fit a word (`Fits w p`); its
size enters the costs only through `K_p`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace LeastKW

/-! ### Level-F facts -/

/-- A successful test ends the search. -/
theorem leastKAux_pos {p l B fuel k : ℕ} (h : B < (p ^ k) ^ (l + l)) :
    leastKAux p l B (fuel + 1) k = k := by
  rw [leastKAux, ite_eq_left (by rwa [two_mul])]

/-- A failed test moves to `k + 1`. -/
theorem leastKAux_neg {p l B fuel k : ℕ} (h : ¬ B < (p ^ k) ^ (l + l)) :
    leastKAux p l B (fuel + 1) k = leastKAux p l B fuel (k + 1) := by
  rw [leastKAux, ite_eq_right (by rwa [two_mul])]

/-- Without fuel the search returns its current `k`. -/
theorem leastKAux_zero (p l B k : ℕ) : leastKAux p l B 0 k = k := by
  rw [leastKAux]

/-! ### The program -/

/-- The input pointer of `NatBitLen` (bank register `NatBitLen.pa`). -/
abbrev bPa : Fin 50 := 0
/-- The half width of `NatBitLen` (bank register `NatBitLen.half`). -/
abbrev bHalf : Fin 50 := 1
/-- The bit length of `NatBitLen` (bank register `NatBitLen.out`). -/
abbrev bOut : Fin 50 := 2
/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev owV : Fin 50 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev owBeta : Fin 50 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev owFrontier : Fin 50 := 2
/-- The new block of `NatOfWord` (bank register `NatOfWord.res`). -/
abbrev owRes : Fin 50 := 3
/-- The first operand of `NatCmp` (bank register `NatCmp.pa`). -/
abbrev cPa : Fin 50 := 0
/-- The second operand of `NatCmp` (bank register `NatCmp.pb`). -/
abbrev cPb : Fin 50 := 1
/-- The answer of `NatCmp` (bank register `NatCmp.ord`). -/
abbrev cOrd : Fin 50 := 4
/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 50 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 50 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 50 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 50 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 50 := 4
/-- Input: the word `p` (preserved). -/
abbrev pp : Fin 50 := 33
/-- Input: the word `l` (preserved). -/
abbrev ll : Fin 50 := 34
/-- Input: the address of the block of `B` (preserved). -/
abbrev pb : Fin 50 := 35
/-- The radix (preserved). -/
abbrev beta : Fin 50 := 36
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 50 := 37
/-- The frontier. -/
abbrev frontier : Fin 50 := 38
/-- Output: `leastK p l B`. -/
abbrev res : Fin 50 := 39
/-- Constant one. -/
abbrev one : Fin 50 := 40
/-- The end `L = ⌊log₂ B⌋ + 2` of the search. -/
abbrev lim : Fin 50 := 41
/-- The candidate `k`. -/
abbrev kk : Fin 50 := 42
/-- The exponent `l + l`. -/
abbrev e2l : Fin 50 := 43
/-- The address of the block of `p`. -/
abbrev pw : Fin 50 := 44
/-- The address of the block of `p ^ k`. -/
abbrev pcur : Fin 50 := 45
/-- The address of the block of `(p ^ k) ^ (l + l)`. -/
abbrev pq : Fin 50 := 46
/-- The answer of the comparison. -/
abbrev ord : Fin 50 := 47
/-- The bit length of `B`. -/
abbrev bl : Fin 50 := 48
/-- Scratch. -/
abbrev tt : Fin 50 := 49

/-- The bank of `NatPowW`. -/
theorem h33 : 33 ≤ 50 := by norm_num

/-- A register outside the bank of `NatPowW`. -/
theorem nb33 (j : Fin 50) (hj : 33 ≤ j.val := by decide) : ∀ i, natBank h33 i ≠ j :=
  fun i => natBank_ne h33 (by omega) i

/-- A register at or above `33` is not one of the bank registers below `33`. -/
theorem ne_low {q i : Fin 50} (hq : 33 ≤ q.val) (hi : i.val < 33) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- The test of `k`: `(p ^ k) ^ (l + l)` (`NatPowW`) compared with `B` (`NatCmp`). -/
def test : Code .standard 50 := ram[
  ⟪NatPowW.call h33 pcur e2l beta frontier pq⟫;
  cPa ← pb; cPb ← pq;
  ⟪NatCmp.program.rename (natBank (by norm_num))⟫;
  ord ← cOrd ]

/-- One candidate: on success the result is `k` and the search ends, otherwise `P := P p` and
`k := k + 1`. -/
def body : Code .standard 50 := ram[
  ⟪test⟫;
  if ord < one then [ res ← kk; kk ← lim ] else [
    mPa ← pcur; mPb ← pw; mBeta ← beta; mFrontier ← frontier;
    ⟪NatMul.program.rename (natBank (by norm_num))⟫;
    pcur ← mRes; frontier ← mFrontier; kk ← kk + one ] ]

/-- **The `k` of (3.3)**: the end `L = ⌊log₂ B⌋ + 2` of the search, the block of `p`, then the
candidates `k = 1, 2, …` while `k < L`. -/
def program : Code .standard 50 := ram[
  one ← #1; bPa ← pb; bHalf ← half;
  ⟪NatBitLen.program.rename (natBank (by norm_num))⟫;
  bl ← bOut; tt ← one - bl; lim ← bl + tt; lim ← lim + one;
  owV ← pp; owBeta ← beta; owFrontier ← frontier;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  pw ← owRes; frontier ← owFrontier; pcur ← pw; e2l ← ll + ll; kk ← one; res ← lim;
  while kk < lim do [ ⟪body⟫ ] ]

/-- The bit bound `K_p (K_B + 1) + 1` of the powers `p ^ k`, `k ≤ K_B + 1`. -/
def kp (KB Kp : ℕ) : ℕ := Kp * (KB + 1) + 1

/-- The instruction bound of the test. -/
def testTime (KB l Kp : ℕ) : ℕ :=
  NatPowW.time (l + l) (kp KB Kp) + NatCmp.time KB (kp KB Kp * (l + l) + 1) + 9

/-- The instruction bound of one candidate. -/
def stepTime (KB l Kp : ℕ) : ℕ := testTime KB l Kp + NatMul.time (kp KB Kp) Kp + 9

/-- The cells allocated by one candidate. -/
def stepAlloc (KB l Kp : ℕ) : ℕ :=
  NatPowW.alloc (l + l) (kp KB Kp) + NatMul.alloc (kp KB Kp) Kp

/-- The instruction bound of the search, for `B < 2 ^ KB` and `p < 2 ^ Kp`. -/
def time (KB l Kp : ℕ) : ℕ := (KB + 1) * (stepTime KB l Kp + 2) + 4 * KB + 80

/-- The cells allocated by the search, for `B < 2 ^ KB` and `p < 2 ^ Kp` (the summands `KB` and
`2 l` bound the words written). -/
def alloc (KB l Kp : ℕ) : ℕ := KB + 2 * l + 8 + (KB + 1) * stepAlloc KB l Kp

/-- **The test.** For the block of `p ^ k < 2 ^ kp KB Kp` at the address in `pcur` and the block of
`B < 2 ^ KB` at `PB`, both below the frontier `F`, and `l + l` in `e2l`, `test` sets `ord` to `0`,
`1` or `2` for `B < (p^k)^{l+l}`, `=`, `>`, within `testTime KB l Kp` instructions and
`NatPowW.alloc (l + l) (kp KB Kp)` cells. Memory below `F` and the registers `≥ 33` other than
`pq`, `frontier` and `ord` are unchanged. -/
theorem test_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 50) {p l B k PB F KB Kp : ℕ}
    (hbeta : x.regs beta = radix w) (hfr : x.regs frontier = F) (he2l : x.regs e2l = l + l)
    (hpb : x.regs pb = PB) (hB : NatAt w x.mem PB B F) (hKB : B < 2 ^ KB)
    (hP : NatAt w x.mem (x.regs pcur) (p ^ k) F) (hPk : p ^ k < 2 ^ kp KB Kp)
    (hfit : Fits w (F + NatPowW.alloc (l + l) (kp KB Kp))) :
    ∃ y, ExecWithin w test x y (testTime KB l Kp) ∧
      y.regs ord =
        (if B < (p ^ k) ^ (l + l) then 0 else if B = (p ^ k) ^ (l + l) then 1 else 2) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + NatPowW.alloc (l + l) (kp KB Kp) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 50, 33 ≤ j.val → j ≠ pq → j ≠ frontier → j ≠ ord → y.regs j = x.regs j := by
  have hdB : digitLen w B ≤ KB := NatPowW.digitLen_le_of_lt hw hKB
  have hdQ : digitLen w ((p ^ k) ^ (l + l)) ≤ kp KB Kp * (l + l) + 1 :=
    NatPowW.digitLen_le_of_lt hw (NatPowW.pow_lt hPk (l + l))
  have hTc : NatCmp.time (digitLen w B) (digitLen w ((p ^ k) ^ (l + l))) ≤
      NatCmp.time KB (kp KB Kp * (l + l) + 1) := by
    unfold NatCmp.time; omega
  unfold test testTime
  wram_exec
  wram_call (NatPowW.call_exec h33 (nb33 e2l) (nb33 beta) (nb33 frontier) (nb33 pq) (by decide)
    hw x (A := p ^ k) (f := F) (e := l + l) (K := kp KB Kp) hbeta hfr hP he2l hPk hfit)
    with y₁ ⟨hlo₁, hQ₁, hflo₁, hhi₁, hm₁, hr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hQ₁ hflo₁ hhi₁
  obtain ⟨PQ, hPQ⟩ : ∃ q, y₁.regs pq = q := ⟨_, rfl⟩
  rw [hPQ] at hlo₁ hQ₁
  have k₁ (q : Fin 50) (hq : 33 ≤ q.val := by decide) (b₁ : q ≠ pq := by decide)
      (b₂ : q ≠ frontier := by decide) : y₁.regs q = x.regs q := hr₁ q (nb33 q hq) b₁ b₂
  have hBy : NatAt w y₁.mem PB B F₁ := (hB.mono_mem hm₁).mono hflo₁
  have hBF : blockEnd w PB B ≤ F₁ := hBy.2
  have hQF : blockEnd w PQ ((p ^ k) ^ (l + l)) ≤ F₁ := hQ₁.2
  have hfB : Fits w (blockEnd w PB B) := hfit.of_le (by omega)
  have hfQ : Fits w (blockEnd w PQ ((p ^ k) ^ (l + l))) := hfit.of_le (by omega)
  wram_exec [k₁ pb, hpb, hPQ]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (NatCmp.exec hw (x₂.comap (natBank (k := 12) (n := 50) (by norm_num)))
    (A := B) (B := (p ^ k) ^ (l + l))
    (by show Holds w x₂.mem (x₂.regs cPa) B; rw [em₂]; subst hx₂; wram_simp; exact hBy.1)
    (by show Holds w x₂.mem (x₂.regs cPb) _; rw [em₂]; subst hx₂; wram_simp; exact hQ₁.1)
    (by show Fits w (blockEnd w (x₂.regs cPa) B); subst hx₂; wram_simp; exact hfB)
    (by show Fits w (blockEnd w (x₂.regs cPb) _); subst hx₂; wram_simp; exact hfQ))
    renamed (natBank_injective _) with y₂ ⟨⟨hord₂, hmem₂, -, -, -, -⟩, hout₂⟩
  replace hord₂ : y₂.regs cOrd =
      (if B < (p ^ k) ^ (l + l) then 0 else if B = (p ^ k) ^ (l + l) then 1 else 2) := hord₂
  have k₂ (q : Fin 50) (hq : 33 ≤ q.val := by decide) : y₂.regs q = y₁.regs q := by
    have c₁ : q ≠ cPa := ne_low hq (by decide)
    have c₂ : q ≠ cPb := ne_low hq (by decide)
    rw [hout₂ q (natBank_ne _ (by omega))]
    subst hx₂
    wram_simp
  wram_exec [hord₂]
  refine ⟨by wram_simp, by wram_simp [k₂ frontier, hF₁]; omega,
    by wram_simp [k₂ frontier, hF₁]; omega, fun a ha => ?_, fun j hj b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hmem₂, em₂, hm₁ a ha]
  · wram_simp
    rw [k₂ j hj, k₁ j hj b₁ b₂]

/-- The loop invariant: the inputs and constants, the block of `p` at `PW`, the candidate
`1 ≤ k ≤ L`; while `k < L` the result register holds `L`, `leastKAux p l B (L − k) k` is
`leastK p l B` and the block of `p ^ k` is at `pcur`; at `k = L` the result is `leastK p l B`; the
frontier is at most `f + 4 + n E` after `n ≤ k − 1` candidates. -/
def Inv (w p l B PB PW L f E : ℕ) (M₀ : ℕ → ℕ) (y : Data 50) : Prop :=
  y.regs pp = p ∧ y.regs ll = l ∧ y.regs pb = PB ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs lim = L ∧ y.regs e2l = l + l ∧
    y.regs pw = PW ∧ NatAt w y.mem PW p (y.regs frontier) ∧ 1 ≤ y.regs kk ∧ y.regs kk ≤ L ∧
    ((y.regs kk < L ∧ y.regs res = L ∧
        (∃ fu, fu + y.regs kk = L ∧ leastKAux p l B fu (y.regs kk) = leastK p l B) ∧
        NatAt w y.mem (y.regs pcur) (p ^ y.regs kk) (y.regs frontier)) ∨
      (y.regs kk = L ∧ y.regs res = leastK p l B)) ∧
    f ≤ y.regs frontier ∧ (∃ n, n + 1 ≤ y.regs kk ∧ y.regs frontier ≤ f + 4 + n * E) ∧
    (∀ a < f, y.mem a = M₀ a)

/-- **One candidate** keeps the invariant and raises `k`. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {p l B PB PW L f KB Kp : ℕ} {M₀ : ℕ → ℕ}
    (hB : NatAt w M₀ PB B f) (hKB : B < 2 ^ KB) (hKp : p < 2 ^ Kp) (hL : L ≤ KB + 2)
    (hfit : Fits w (f + alloc KB l Kp)) (y : Data 50)
    (hy : Inv w p l B PB PW L f (stepAlloc KB l Kp) M₀ y) (hc : (Cond.lt kk lim).Holds y) :
    ∃ z, ExecWithin w body y z (stepTime KB l Kp) ∧
      Inv w p l B PB PW L f (stepAlloc KB l Kp) M₀ z ∧ L - z.regs kk < L - y.regs kk := by
  obtain ⟨hpp, hll, hpb, hbeta, hhalf, hone, hlim, he2l, hpw, hPW, hk1, hkL, hdisj, hfF,
    ⟨n, hnk, hFn⟩, hM⟩ := hy
  have hlt : y.regs kk < L := by simpa only [Cond.holds_lt, hlim] using hc
  rcases hdisj with ⟨-, hres, ⟨fu, hfu, hlk⟩, hP⟩ | ⟨heq, -⟩
  swap
  · omega
  obtain ⟨k, hkv⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hkv] at hlt hk1 hkL hfu hlk hP hnk ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hPW hP hfF hFn
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc KB l Kp = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  have hEv : E = NatPowW.alloc (l + l) (kp KB Kp) + NatMul.alloc (kp KB Kp) Kp := by
    rw [← hE]; rfl
  -- sizes
  have hkK : k ≤ KB + 1 := by omega
  have hPk : p ^ k < 2 ^ kp KB Kp := by
    refine lt_of_lt_of_le (NatPowW.pow_lt hKp k) (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold kp
    have := Nat.mul_le_mul_left Kp hkK
    omega
  have hnE : (n + 1) * E ≤ (KB + 1) * E := Nat.mul_le_mul_right E (by omega)
  have hsE : (n + 1) * E = n * E + E := Nat.succ_mul n E
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  have hBy : NatAt w y.mem PB B F := (hB.mono_mem hM).mono hfF
  unfold body stepTime
  wram_exec
  wram_call (test_exec hw y (p := p) (l := l) (B := B) (k := k) (PB := PB) (F := F) (KB := KB)
    (Kp := Kp) hbeta hFe he2l hpb hBy hKB hP hPk (hfit.of_le (by omega)))
    with y₁ ⟨hord₁, hflo₁, hhi₁, hm₁, hr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hflo₁ hhi₁
  have k₁ (q : Fin 50) (hq : 33 ≤ q.val := by decide) (b₁ : q ≠ pq := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ ord := by decide) : y₁.regs q = y.regs q :=
    hr₁ q hq b₁ b₂ b₃
  have hone₁ : y₁.regs one = 1 := by rw [k₁ one, hone]
  have hPW₁ : NatAt w y₁.mem PW p F₁ := (hPW.mono_mem hm₁).mono hflo₁
  have hM₁ : ∀ a < f, y₁.mem a = M₀ a := fun a ha => by rw [hm₁ a (by omega), hM a ha]
  by_cases hBQ : B < (p ^ k) ^ (l + l)
  · -- success: the result is `k`
    rw [ite_eq_left hBQ] at hord₁
    have hfu' : leastKAux p l B fu k = k := by
      obtain ⟨fu', rfl⟩ : ∃ fu', fu = fu' + 1 := ⟨fu - 1, by omega⟩
      exact leastKAux_pos hBQ
    have hk₁ : y₁.regs kk = k := by rw [k₁ kk, hkv]
    have hlim₁ : y₁.regs lim = L := by rw [k₁ lim, hlim]
    wram_exec [hord₁, hone₁, hk₁, hlim₁]
    unfold Inv
    wram_simp [k₁ pp, k₁ ll, k₁ pb, k₁ beta, k₁ half, k₁ one, k₁ lim, k₁ e2l, k₁ pw, hpp, hll,
      hpb, hbeta, hhalf, hone, hlim, he2l, hpw, hF₁]
    refine ⟨⟨hPW₁, by omega, le_rfl, Or.inr (by rw [← hlk, hfu']), by omega,
      ⟨n + 1, by omega, by omega⟩, hM₁⟩, by omega⟩
  · -- failure: `P := P p`, `k := k + 1`
    obtain ⟨o, hov⟩ : ∃ o, y₁.regs ord = o := ⟨_, rfl⟩
    have ho : 1 ≤ o := by
      rw [← hov, hord₁, ite_eq_right hBQ]
      split_ifs <;> omega
    have hfu' : leastKAux p l B fu k = leastKAux p l B (fu - 1) (k + 1) := by
      obtain ⟨fu', rfl⟩ : ∃ fu', fu = fu' + 1 := ⟨fu - 1, by omega⟩
      rw [leastKAux_neg hBQ, Nat.add_sub_cancel]
    have hpcur₁ : y₁.regs pcur = y.regs pcur := k₁ pcur
    have hPy₁ : NatAt w y₁.mem (y.regs pcur) (p ^ k) F₁ := (hP.mono_mem hm₁).mono hflo₁
    have hdP : digitLen w (p ^ k) ≤ kp KB Kp := NatPowW.digitLen_le_of_lt hw hPk
    have hdp : digitLen w p ≤ Kp := NatPowW.digitLen_le_of_lt hw hKp
    have hTm := NatPowW.natMul_time_mono hdP hdp
    have hAm : NatMul.alloc (digitLen w (p ^ k)) (digitLen w p) ≤ NatMul.alloc (kp KB Kp) Kp := by
      unfold NatMul.alloc; omega
    wram_exec [hov, hone₁, hpcur₁, k₁ pw, hpw, k₁ beta, hbeta, hF₁]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    wram_call (NatMul.exec hw (y₂.comap (natBank (k := 25) (n := 50) (by norm_num)))
      (A := p ^ k) (B := p) (f := F₁)
      (by show y₂.regs mBeta = radix w; subst hy₂; wram_simp)
      (by show y₂.regs mFrontier = F₁; subst hy₂; wram_simp)
      (by show Holds w y₂.mem (y₂.regs mPa) _; rw [em₂]; subst hy₂; wram_simp; exact hPy₁.1)
      (by show blockEnd w (y₂.regs mPa) _ ≤ F₁; subst hy₂; wram_simp; exact hPy₁.2)
      (by show Holds w y₂.mem (y₂.regs mPb) _; rw [em₂]; subst hy₂; wram_simp; exact hPW₁.1)
      (by show blockEnd w (y₂.regs mPb) _ ≤ F₁; subst hy₂; wram_simp; exact hPW₁.2)
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hH₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
    replace hres₃ : y₃.regs mRes = F₁ := hres₃
    obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs mFrontier = F' := ⟨_, rfl⟩
    replace hH₃ : Holds w y₃.mem F₁ (p ^ k * p) := hH₃
    replace hlo₃ : blockEnd w F₁ (p ^ k * p) ≤ F₃ := hF₃ ▸ hlo₃
    replace hhi₃ : F₃ ≤ F₁ + NatMul.alloc (digitLen w (p ^ k)) (digitLen w p) := hF₃ ▸ hhi₃
    have hm₃ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
    have k₃ (q : Fin 50) (hq : 33 ≤ q.val := by decide) : y₃.regs q = y₁.regs q := by
      have c₁ : q ≠ mPa := ne_low hq (by decide)
      have c₂ : q ≠ mPb := ne_low hq (by decide)
      have c₃ : q ≠ mBeta := ne_low hq (by decide)
      have c₄ : q ≠ mFrontier := ne_low hq (by decide)
      rw [hout₃ q (natBank_ne _ (by omega))]
      subst hy₂
      wram_simp
    have hF₁₃ : F₁ < F₃ := by have := hlo₃; unfold blockEnd at this; omega
    have hk₃ : y₃.regs kk = k := by rw [k₃ kk, k₁ kk, hkv]
    have hone₃ : y₃.regs one = 1 := by rw [k₃ one, hone₁]
    wram_exec [hres₃, hF₃, hk₃, hone₃]
    unfold Inv
    wram_simp [k₃ pp, k₃ ll, k₃ pb, k₃ beta, k₃ half, k₃ one, k₃ lim, k₃ e2l, k₃ pw, k₃ res,
      k₁ pp, k₁ ll, k₁ pb, k₁ beta, k₁ half, k₁ one, k₁ lim, k₁ e2l, k₁ pw, k₁ res, hpp, hll,
      hpb, hbeta, hhalf, hone, hlim, he2l, hpw, hres]
    have hPW₃ : NatAt w y₃.mem PW p F₃ := (hPW₁.mono_mem hm₃).mono (by omega)
    have hM₃ : ∀ a < f, y₃.mem a = M₀ a := fun a ha => by rw [hm₃ a (by omega), hM₁ a ha]
    refine ⟨⟨hPW₃, by omega, ?_, by omega, ⟨n + 1, by omega, by omega⟩, hM₃⟩, by omega⟩
    rcases Nat.lt_or_ge (k + 1) L with h | h
    · exact Or.inl ⟨h, ⟨fu - 1, by omega, by rw [← hfu', hlk]⟩,
        by rw [pow_succ]; exact ⟨hH₃, hlo₃⟩⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [← hlk, hfu', show fu - 1 = 0 by omega, leastKAux_zero]
      omega

/-- **The `k` of (3.3) on the word RAM.** For words `p` in `pp` (with `Fits w p`) and `l` in `ll`,
the block of `B` at `pb` below the frontier `f`, the radix in `beta` and the half width in `half`,
with `B < 2 ^ KB` and `p < 2 ^ Kp`, the program sets `res` to `leastK p l B` and advances the
frontier to at most `f + alloc KB l Kp`, within `time KB l Kp` instructions. Memory below `f`, the
radix, the half width, `pp`, `ll` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 50) {p l B f KB Kp : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpp : x.regs pp = p) (hll : x.regs ll = l) (hB : NatAt w x.mem (x.regs pb) B f)
    (hKB : B < 2 ^ KB) (hKp : p < 2 ^ Kp) (hpw : Fits w p) (hfit : Fits w (f + alloc KB l Kp)) :
    ∃ y, ExecWithin w program x y (time KB l Kp) ∧
      y.regs res = leastK p l B ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc KB l Kp ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pp = p ∧ y.regs ll = l ∧
      y.regs pb = x.regs pb := by
  obtain ⟨PB, hPB⟩ : ∃ q, x.regs pb = q := ⟨_, rfl⟩
  rw [hPB] at hB ⊢
  have hPBf : blockEnd w PB B ≤ f := hB.2
  have hlog : Nat.log 2 B ≤ KB := ChooseW.log_le_of_lt hKB
  have h1 : Fits w 1 := fits_one (by omega)
  have hfPB : Fits w (blockEnd w PB B) := hfit.of_le (by unfold alloc; omega)
  have hfb : Fits w (Nat.log 2 B + 1) := hfit.of_le (by unfold alloc; omega)
  have hfb2 : Fits w (Nat.log 2 B + 2) := hfit.of_le (by unfold alloc; omega)
  have hfll : Fits w (l + l) := hfit.of_le (by unfold alloc; omega)
  have hdp : digitLen w p ≤ 3 := digitLen_le_three hw hpw
  have hTo : NatOfWord.time (digitLen w p) ≤ 31 := by unfold NatOfWord.time; omega
  have hAo : NatOfWord.alloc (digitLen w p) ≤ 4 := by unfold NatOfWord.alloc; omega
  have hTb : NatBitLen.time (Nat.log 2 B + 1) ≤ 4 * KB + 15 := by unfold NatBitLen.time; omega
  unfold program
  wram_exec [hPB, hhalf]
  -- the bit length of `B`
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (NatBitLen.exec hw (x₁.comap (natBank (k := 9) (n := 50) (by norm_num))) (A := B)
    (by show x₁.regs bHalf = w / 2; subst hx₁; wram_simp)
    (by show Holds w x₁.mem (x₁.regs bPa) B; rw [em₁]; subst hx₁; wram_simp; exact hB.1)
    (by show Fits w (blockEnd w (x₁.regs bPa) B); subst hx₁; wram_simp; exact hfPB) hfb)
    renamed (natBank_injective _) with y₁ ⟨⟨hout₁, hmem₁, -, -⟩, hframe₁⟩
  obtain ⟨BL, hBL⟩ : ∃ v, (if B = 0 then 0 else Nat.log 2 B + 1) = v := ⟨_, rfl⟩
  replace hout₁ : y₁.regs bOut = BL := by rw [← hBL]; exact hout₁
  have hBLle : BL ≤ Nat.log 2 B + 1 := by rw [← hBL]; split_ifs <;> omega
  have hBLv : BL + (1 - BL) + 1 = Nat.log 2 B + 2 := by
    rw [← hBL]
    split_ifs with h
    · rw [h, Nat.log_zero_right]
    · omega
  have k₁ (q : Fin 50) (hq : 33 ≤ q.val := by decide) (b : q ≠ one := by decide) :
      y₁.regs q = x.regs q := by
    have c₁ : q ≠ bPa := ne_low hq (by decide)
    have c₂ : q ≠ bHalf := ne_low hq (by decide)
    rw [hframe₁ q (natBank_ne _ (by omega))]
    subst hx₁
    wram_simp
  have hone₁ : y₁.regs one = 1 := by
    rw [hframe₁ one (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  have hm₁ : y₁.mem = x.mem := by rw [hmem₁, em₁]
  wram_exec [hout₁, hone₁, k₁ pp, hpp, k₁ beta, hbeta, k₁ frontier, hf]
  -- the block of `p`
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have ev₂ : (x₂.comap (natBank (k := 10) (n := 50) (by norm_num))).regs NatOfWord.vv = p := by
    show x₂.regs owV = p
    subst hx₂
    wram_simp
  have hcall := NatOfWord.exec hw (x₂.comap (natBank (k := 10) (n := 50) (by norm_num)))
    (f := f)
    (by show x₂.regs owBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs owFrontier = f; subst hx₂; wram_simp)
    (by rw [ev₂]; exact hpw) (by rw [ev₂]; exact hfit.of_le (by unfold alloc; omega))
  rw [ev₂] at hcall
  wram_call hcall renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -⟩,
    hout₂⟩
  replace hres₂ : y₂.regs owRes = f := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs owFrontier = F' := ⟨_, rfl⟩
  replace hlo₂ : blockEnd w f p ≤ F₂ := hF₂ ▸ hlo₂
  replace hhi₂ : F₂ ≤ f + NatOfWord.alloc (digitLen w p) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₂, hm₁]
  have hff₂ : f < F₂ := by have := hlo₂; unfold blockEnd at this; omega
  have k₂ (q : Fin 50) (hq : 33 ≤ q.val := by decide) (b₁ : q ≠ one := by decide)
      (b₂ : q ≠ bl := by decide) (b₃ : q ≠ tt := by decide) (b₄ : q ≠ lim := by decide) :
      y₂.regs q = x.regs q := by
    have c₁ : q ≠ owV := ne_low hq (by decide)
    have c₂ : q ≠ owBeta := ne_low hq (by decide)
    have c₃ : q ≠ owFrontier := ne_low hq (by decide)
    rw [hout₂ q (natBank_ne _ (by omega))]
    subst hx₂
    wram_simp
    exact k₁ q hq b₁
  have hlim₂ : y₂.regs lim = Nat.log 2 B + 2 := by
    rw [hout₂ lim (natBank_ne _ (by decide))]; subst hx₂; wram_simp [hBLv]
  have hone₂ : y₂.regs one = 1 := by
    rw [hout₂ one (natBank_ne _ (by decide))]; subst hx₂; wram_simp [hone₁]
  wram_exec [hres₂, hF₂, k₂ ll, hll, hone₂, hlim₂]
  -- the search
  refine WP.name fun x₃ hx₃ => ?_
  have hk₃ : x₃.regs kk = 1 := by subst hx₃; wram_simp
  have hI : Inv w p l B PB f (Nat.log 2 B + 2) f (stepAlloc KB l Kp) x.mem x₃ := by
    have r₁ : x₃.regs pp = p := by subst hx₃; wram_simp [k₂ pp, hpp]
    have r₂ : x₃.regs ll = l := by subst hx₃; wram_simp [k₂ ll, hll]
    have r₃ : x₃.regs pb = PB := by subst hx₃; wram_simp [k₂ pb, hPB]
    have r₄ : x₃.regs beta = radix w := by subst hx₃; wram_simp [k₂ beta, hbeta]
    have r₅ : x₃.regs half = w / 2 := by subst hx₃; wram_simp [k₂ half, hhalf]
    have r₆ : x₃.regs one = 1 := by subst hx₃; wram_simp [hone₂]
    have r₇ : x₃.regs lim = Nat.log 2 B + 2 := by subst hx₃; wram_simp [hlim₂]
    have r₈ : x₃.regs e2l = l + l := by subst hx₃; wram_simp
    have r₉ : x₃.regs pw = f := by subst hx₃; wram_simp
    have r₁₀ : x₃.regs frontier = F₂ := by subst hx₃; wram_simp
    have r₁₁ : x₃.regs res = Nat.log 2 B + 2 := by subst hx₃; wram_simp [hlim₂]
    have r₁₂ : x₃.regs pcur = f := by subst hx₃; wram_simp
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have hHy : NatAt w y₂.mem f p F₂ := ⟨hH₂, hlo₂⟩
    unfold Inv
    rw [r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, hk₃, em₃]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hHy, le_rfl, by omega,
      Or.inl ⟨by omega, rfl, ⟨Nat.log 2 B + 1, by omega, rfl⟩, by rw [pow_one]; exact hHy⟩,
      by omega, ⟨0, le_rfl, by omega⟩, hm₂⟩
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant
    (Inv w p l B PB f (Nat.log 2 B + 2) f (stepAlloc KB l Kp) x.mem)
    (fun y => Nat.log 2 B + 2 - y.regs kk)
    (fun y hy hc => body_step hw (KB := KB) (Kp := Kp) hB hKB hKp (by omega) hfit y hy hc) hI
  rw [hk₃] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpp', hll', hpb', hbeta', hhalf', -, hlim', -, -, -, -, hkL', hdisj', hfF',
    ⟨n', hnk', hFn'⟩, hM'⟩ := hyI
  have hkend : y.regs kk = Nat.log 2 B + 2 := by
    simp only [Cond.holds_lt, hlim', not_lt] at hyc
    omega
  have hres' : y.regs res = leastK p l B := by
    rcases hdisj' with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  have hnE : n' * stepAlloc KB l Kp ≤ (KB + 1) * stepAlloc KB l Kp :=
    Nat.mul_le_mul_right _ (by omega)
  have hTl : (Nat.log 2 B + 2 - 1) * (stepTime KB l Kp + 2) ≤
      (KB + 1) * (stepTime KB l Kp + 2) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by unfold time; omega, hres', hfF', by unfold alloc; omega, hM', hbeta', hhalf', hpp',
    hll', hpb'⟩

/-- `LeastKW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 50 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {p l B f KB Kp : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpp : x.regs (g pp) = p) (hll : x.regs (g ll) = l)
    (hB : NatAt w x.mem (x.regs (g pb)) B f) (hKB : B < 2 ^ KB) (hKp : p < 2 ^ Kp)
    (hpw : Fits w p) (hfit : Fits w (f + alloc KB l Kp)) :
    ∃ y, ExecWithin w (program.rename g) x y (time KB l Kp) ∧
      y.regs (g res) = leastK p l B ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc KB l Kp ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pp) = p ∧
      y.regs (g ll) = l ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpp hll hB hKB hKp hpw hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `LeastKW.program` in the bank `0, …, 49` of a file of `m ≥ 50` registers: copy the
arguments from `rpp, rll, rpb, rbeta, rhalf, rfr`, run, copy the result to `rres` and the new
frontier to `rfr`. -/
def call {m : ℕ} (h : 50 ≤ m) (rpp rll rpb rbeta rhalf rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bpp := g pp; let bll := g ll; let bpb := g pb; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res
  ram[ bpp ← rpp; bll ← rll; bpb ← rpb; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the search for `k`.** `LeastKW.exec` through `call`, for caller registers outside
the bank: `leastK p l B` in `rres` and the new frontier in `rfr`; every register outside the bank
other than `rres` and `rfr` is unchanged. -/
theorem call_exec {m w : ℕ} (h : 50 ≤ m) {rpp rll rpb rbeta rhalf rfr rres : Fin m}
    (hrll : ∀ i, natBank h i ≠ rll) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrbeta : ∀ i, natBank h i ≠ rbeta) (hrhalf : ∀ i, natBank h i ≠ rhalf)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data m) {p l B f KB Kp : ℕ} (hbeta : x.regs rbeta = radix w)
    (hhalf : x.regs rhalf = w / 2) (hfr : x.regs rfr = f) (hpp : x.regs rpp = p)
    (hll : x.regs rll = l) (hB : NatAt w x.mem (x.regs rpb) B f) (hKB : B < 2 ^ KB)
    (hKp : p < 2 ^ Kp) (hpw : Fits w p) (hfit : Fits w (f + alloc KB l Kp)) :
    ∃ y, ExecWithin w (call h rpp rll rpb rbeta rhalf rfr rres) x y (time KB l Kp + 8) ∧
      y.regs rres = leastK p l B ∧ f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc KB l Kp ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₅ : x₁.regs (natBank h ll) = l := by subst hx₁; wram_simp [hll]
  have e₆ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (LeastKW.exec hw (x₁.comap (natBank h)) (p := p) (l := l) (B := B) (f := f) (KB := KB)
    (Kp := Kp) e₁ e₂ e₃ e₄ e₅
    (by show NatAt w x₁.mem (x₁.regs (natBank h pb)) B f; rw [em₁, e₆]; exact hB) hKB hKp hpw
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hflo, hhi, hmem, -, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hres, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hflo
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-! ### Costs -/

/-- `LeastKW.kp` is monotone. -/
theorem kp_mono {KB KB' Kp Kp' : ℕ} (hB : KB ≤ KB') (hp : Kp ≤ Kp') : kp KB Kp ≤ kp KB' Kp' := by
  unfold kp
  have := Nat.mul_le_mul hp (show KB + 1 ≤ KB' + 1 by omega)
  omega

/-- `LeastKW.stepTime` is monotone. -/
theorem stepTime_mono {KB KB' l l' Kp Kp' : ℕ} (hB : KB ≤ KB') (hl : l ≤ l') (hp : Kp ≤ Kp') :
    stepTime KB l Kp ≤ stepTime KB' l' Kp' := by
  unfold stepTime testTime NatCmp.time
  have hk := kp_mono hB hp
  have h₁ := NatPowW.time_mono (show l + l ≤ l' + l' by omega) hk
  have h₂ := Nat.mul_le_mul hk (show l + l ≤ l' + l' by omega)
  have h₃ := NatPowW.natMul_time_mono hk hp
  omega

/-- `LeastKW.stepAlloc` is monotone. -/
theorem stepAlloc_mono {KB KB' l l' Kp Kp' : ℕ} (hB : KB ≤ KB') (hl : l ≤ l') (hp : Kp ≤ Kp') :
    stepAlloc KB l Kp ≤ stepAlloc KB' l' Kp' := by
  unfold stepAlloc NatMul.alloc
  have hk := kp_mono hB hp
  have h₁ := NatPowW.alloc_mono (show l + l ≤ l' + l' by omega) hk
  omega

/-- `LeastKW.time` is monotone. -/
theorem time_mono {KB KB' l l' Kp Kp' : ℕ} (hB : KB ≤ KB') (hl : l ≤ l') (hp : Kp ≤ Kp') :
    time KB l Kp ≤ time KB' l' Kp' := by
  unfold time
  have := Nat.mul_le_mul (show KB + 1 ≤ KB' + 1 by omega)
    (show stepTime KB l Kp + 2 ≤ stepTime KB' l' Kp' + 2 by
      have := stepTime_mono hB hl hp; omega)
  omega

/-- `LeastKW.alloc` is monotone. -/
theorem alloc_mono {KB KB' l l' Kp Kp' : ℕ} (hB : KB ≤ KB') (hl : l ≤ l') (hp : Kp ≤ Kp') :
    alloc KB l Kp ≤ alloc KB' l' Kp' := by
  unfold alloc
  have := Nat.mul_le_mul (show KB + 1 ≤ KB' + 1 by omega) (stepAlloc_mono hB hl hp)
  omega

set_option maxHeartbeats 4000000 in
/-- **The instruction bound is polynomial**: `time K_B l K_p ≤ 1000 (P + 1)^7` for
`K_B, l, K_p ≤ P`. -/
theorem time_le_poly {KB l Kp P : ℕ} (hB : KB ≤ P) (hl : l ≤ P) (hp : Kp ≤ P) :
    time KB l Kp ≤ 1000 * (P + 1) ^ 7 := by
  have h₁ := time_mono hB hl hp
  have h₂ : time P P P ≤ 1000 * (P + 1) ^ 7 := by
    unfold time stepTime testTime kp NatPowW.time NatPowW.stepTime NatCmp.time NatMul.time
    ring_nf
    omega
  omega

set_option maxHeartbeats 4000000 in
/-- **The memory bound is polynomial**: `alloc K_B l K_p ≤ 100 (P + 1)^5` for `K_B, l, K_p ≤ P`. -/
theorem alloc_le_poly {KB l Kp P : ℕ} (hB : KB ≤ P) (hl : l ≤ P) (hp : Kp ≤ P) :
    alloc KB l Kp ≤ 100 * (P + 1) ^ 5 := by
  have h₁ := alloc_mono hB hl hp
  have h₂ : alloc P P P ≤ 100 * (P + 1) ^ 5 := by
    unfold alloc stepAlloc kp NatPowW.alloc NatPowW.stepAlloc NatMul.alloc
    ring_nf
    omega
  omega

end LeastKW

end ShortestVectorLIP.WordRAM
