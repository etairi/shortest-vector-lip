import ShortestVectorLIP.WordRAM.Factoring.IntPolyW2
import ShortestVectorLIP.WordRAM.Bignum.DivMod

/-!
# Powers of multi-word natural numbers on the word RAM

The word-RAM implementation of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82]
(`WordRAM/FactorLLL82/`) evaluates the integer inequalities of algorithm (3.1) and (3.3) with
powers of natural numbers: `F ^ m` and `|b_j|^{2n}` in the test (2.17) (`Factoring.test217`),
`(p ^ k)^{2l}` in the choice of `k` (`Factoring.leastK`), and the three powers of
`Factoring.bound33`. This file computes `A ^ e` exactly by repeated multiplication. No numbered
statement of the paper is proved here.

## The program

`NatPowW.program` (`33` registers; `NatMul` runs in the bank `0, …, 24`): for the block of `A`
(`NatAt`) at `pa` and a word `e` in `ee`, it writes the block `[1, 1]` of `1` at the frontier `f`,
and then `e` times multiplies the current power by `A` (`NatMul`), each product a fresh block at
the frontier. The address of the last product is left in `res`.

## Costs

For `A < 2 ^ K` the power `A ^ i` is below `2 ^ (K i + 1)` (`NatPowW.pow_lt`), so it has at most
`K i + 1` digits (`NatPowW.digitLen_le_of_lt`), and `A` at most `K`. One multiplication costs at
most `NatPowW.stepTime e K = NatMul.time (K e + 1) K + 7` instructions and
`NatPowW.stepAlloc e K = NatMul.alloc (K e + 1) K` cells; the power costs at most
`NatPowW.time e K = e (stepTime e K + 2) + 9` instructions and `NatPowW.alloc e K =
e + 2 + e · stepAlloc e K` cells (the summand `e` makes the loop counter fit a word). Both are
polynomial: `time e K ≤ 100 (P + 1)^4` and `alloc e K ≤ 10 (P + 1)^3` for `e, K ≤ P`
(`NatPowW.time_le_poly`, `NatPowW.alloc_le_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace NatPowW

/-! ### Sizes -/

/-- A number below `2 ^ M` has at most `M` digits, for every width `w ≥ 2`. -/
theorem digitLen_le_of_lt {w : ℕ} (hw : 2 ≤ w) {N M : ℕ} (h : N < 2 ^ M) :
    digitLen w N ≤ M := by
  rw [digitLen_le_iff hw]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_left (one_lt_radix hw) M)

/-- Powers of a number below `2 ^ K`: `A ^ i < 2 ^ (K i + 1)`. -/
theorem pow_lt {A K : ℕ} (hK : A < 2 ^ K) (i : ℕ) : A ^ i < 2 ^ (K * i + 1) :=
  calc A ^ i ≤ (2 ^ K) ^ i := Nat.pow_le_pow_left hK.le i
    _ = 2 ^ (K * i) := (pow_mul 2 K i).symm
    _ < 2 ^ (K * i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- `NatMul.time` is monotone. -/
theorem natMul_time_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    NatMul.time a b ≤ NatMul.time a' b' := by
  unfold NatMul.time
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 13 ha) hb
  omega

/-- The block `[1, 1]` stores `1`, and ends two cells after its start. -/
theorem natAt_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p : ℕ} (h0 : m p = 1) (h1 : m (p + 1) = 1) :
    NatAt w m p 1 (p + 1 + 1) :=
  ⟨NatAddBit.holds_one hw h0 h1, by
    have := NatAddBit.digitLen_one (w := w) hw
    unfold blockEnd
    omega⟩

/-! ### The program -/

/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 33 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 33 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 33 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 33 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 33 := 4
/-- Input: the address of the block of `A` (preserved). -/
abbrev pa : Fin 33 := 25
/-- Input: the exponent `e` (preserved). -/
abbrev ee : Fin 33 := 26
/-- The radix (preserved). -/
abbrev beta : Fin 33 := 27
/-- The frontier. -/
abbrev frontier : Fin 33 := 28
/-- Output: the address of the block of `A ^ e` (the current power during the loop). -/
abbrev res : Fin 33 := 29
/-- Constant one. -/
abbrev one : Fin 33 := 30
/-- The loop index `i`. -/
abbrev ii : Fin 33 := 31
/-- Address scratch. -/
abbrev addr : Fin 33 := 32

/-- One multiplication: the current power times `A`, at the frontier. -/
def body : Code .standard 33 := ram[
  mPa ← res; mPb ← pa; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  res ← mRes; frontier ← mFrontier; ii ← ii + one ]

/-- **The power `A ^ e`**: the block of `1` at the frontier, then `e` multiplications by `A`. -/
def program : Code .standard 33 := ram[
  one ← #1; res ← frontier; *res ← one; addr ← res + one; *addr ← one; frontier ← addr + one;
  ii ← #0;
  while ii < ee do [ ⟪body⟫ ] ]

/-- The instruction bound of one multiplication, for `A < 2 ^ K` and the exponent `e`. -/
def stepTime (e K : ℕ) : ℕ := NatMul.time (K * e + 1) K + 7

/-- The cells allocated by one multiplication, for `A < 2 ^ K` and the exponent `e`. -/
def stepAlloc (e K : ℕ) : ℕ := NatMul.alloc (K * e + 1) K

/-- The instruction bound of the power, for `A < 2 ^ K` and the exponent `e`. -/
def time (e K : ℕ) : ℕ := e * (stepTime e K + 2) + 9

/-- The cells allocated by the power, for `A < 2 ^ K` and the exponent `e`: the block of `1` and
the products (and the summand `e`, which bounds the loop counter). -/
def alloc (e K : ℕ) : ℕ := e + 2 + e * stepAlloc e K

/-- The loop invariant after `n` multiplications. -/
def Inv (w A PA e f E : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 33) : Prop :=
  y.regs pa = PA ∧ y.regs ee = e ∧ y.regs beta = radix w ∧ y.regs one = 1 ∧
    f ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (A ^ n) (y.regs frontier) ∧
    f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + n * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One multiplication** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {A PA e f K : ℕ} {M₀ : ℕ → ℕ}
    (hA : NatAt w M₀ PA A f) (hK : A < 2 ^ K) (hfit : Fits w (f + alloc e K)) (y : Data 33)
    (hy : Inv w A PA e f (stepAlloc e K) M₀ (y.regs ii) y) (hn : y.regs ii < e) :
    ∃ z, ExecWithin w body y z (stepTime e K) ∧
      Inv w A PA e f (stepAlloc e K) M₀ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hee, hbeta, hone, hres, hnat, hF₀, hFn, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hnat hFn ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hnat hF₀ hFn
  obtain ⟨R, hRe⟩ : ∃ R, y.regs res = R := ⟨_, rfl⟩
  rw [hRe] at hres hnat
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc e K = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  -- sizes
  have hdA : digitLen w A ≤ K := digitLen_le_of_lt hw hK
  have hdP : digitLen w (A ^ n) ≤ K * e + 1 := by
    have h₁ := digitLen_le_of_lt hw (pow_lt hK n)
    have h₂ : K * n ≤ K * e := Nat.mul_le_mul_left K hn.le
    omega
  have hAm : NatMul.alloc (digitLen w (A ^ n)) (digitLen w A) ≤ E := by
    rw [← hE]
    unfold stepAlloc NatMul.alloc
    omega
  have hTm : NatMul.time (digitLen w (A ^ n)) (digitLen w A) ≤ NatMul.time (K * e + 1) K :=
    natMul_time_mono hdP hdA
  have hE1 : 1 ≤ E := by rw [← hE]; unfold stepAlloc NatMul.alloc; omega
  have hnext : (n + 1) * E ≤ e * E := Nat.mul_le_mul_right E hn
  have hstep : (n + 1) * E = n * E + E := by ring
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  have hAy : NatAt w y.mem PA A F := (hA.mono_mem hM).mono (by omega)
  unfold body stepTime
  wram_exec [hRe, hpa, hbeta, hFe]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatMul.exec hw (y₁.comap (natBank (k := 25) (n := 33) (by norm_num)))
    (A := A ^ n) (B := A) (f := F)
    (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs mFrontier = F; subst hy₁; wram_simp [hFe])
    (by show Holds w y₁.mem (y₁.regs mPa) (A ^ n); rw [em₁]; subst hy₁; wram_simp [hRe]
        exact hnat.1)
    (by show blockEnd w (y₁.regs mPa) (A ^ n) ≤ F; subst hy₁; wram_simp [hRe]; exact hnat.2)
    (by show Holds w y₁.mem (y₁.regs mPb) A; rw [em₁]; subst hy₁; wram_simp [hpa]; exact hAy.1)
    (by show blockEnd w (y₁.regs mPb) A ≤ F; subst hy₁; wram_simp [hpa]; exact hAy.2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs mRes = F := hres₂
  replace hH₂ : Holds w y₂.mem F (A ^ n * A) := hH₂
  replace hlo₂ : blockEnd w F (A ^ n * A) ≤ F₂ := hF₂ ▸ hlo₂
  replace hhi₂ : F₂ ≤ F + NatMul.alloc (digitLen w (A ^ n)) (digitLen w A) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < F, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 33, 25 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hreg (q : Fin 33) (hq : 25 ≤ q.val := by decide) : y₂.regs q = y.regs q := by
    have c₁ : q ≠ mPa := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ mPb := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ mBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₄ : q ≠ mFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂ii : y₂.regs ii = n := by rw [hreg ii, hnv]
  have k₂one : y₂.regs one = 1 := by rw [hreg one, hone]
  have hFF₂ : F < F₂ := by have := hlo₂; unfold blockEnd at this; omega
  wram_exec [hres₂, hF₂, k₂ii, k₂one]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hreg pa, hreg ee, hreg beta, hreg one, hpa, hee, hbeta, hone]
  refine ⟨by omega, ⟨by rw [pow_succ]; exact hH₂, by rw [pow_succ]; exact hlo₂⟩, by omega,
    by omega, fun a ha => ?_⟩
  rw [hm₂ a (by omega)]
  exact hM a ha

/-- **The power on the word RAM.** For the block of `A < 2 ^ K` (`NatAt`) at `pa` below the
frontier `f`, the exponent `e` in `ee` and the radix in `beta`, the program writes `A ^ e` as a
fresh block at or above `f`, leaves its address in `res` and advances the frontier to at most
`f + alloc e K`, within `time e K` instructions. Memory below `f`, the radix, `pa` and `ee` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 33) {A f e K : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hA : NatAt w x.mem (x.regs pa) A f) (hee : x.regs ee = e) (hK : A < 2 ^ K)
    (hfit : Fits w (f + alloc e K)) :
    ∃ y, ExecWithin w program x y (time e K) ∧
      f ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (A ^ e) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc e K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs ee = e := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at hA ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by unfold alloc; omega)
  have hAf : PA < f := hA.lt
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI : Inv w A PA e f (stepAlloc e K) x.mem (x₀.regs ii) x₀ := by
    rw [hi₀]
    subst hx₀
    unfold Inv
    wram_simp [hPA, hee, hbeta, hf]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨le_rfl, by rw [pow_zero]; exact natAt_one hw (by simp) (by simp), le_rfl, by omega,
      fun a ha => ?_⟩
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := ee)
    (N := e) (T := stepTime e K) (body := body)
    (fun n y => Inv w A PA e f (stepAlloc e K) x.mem n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => body_step hw hA hK hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hee', hbeta', -, hres', hnat', hF₀', hFn', hM'⟩ := hyI
  refine ⟨by unfold time; omega, hres', hnat', by omega, by unfold alloc; omega, hM', hbeta',
    hpa', hee'⟩

/-- `NatPowW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 33 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A f e K : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hA : NatAt w x.mem (x.regs (g pa)) A f) (hee : x.regs (g ee) = e) (hK : A < 2 ^ K)
    (hfit : Fits w (f + alloc e K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time e K) ∧
      f ≤ y.regs (g res) ∧ NatAt w y.mem (y.regs (g res)) (A ^ e) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc e K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧ y.regs (g ee) = e ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hA hee hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- Call `NatPowW.program` in the bank `0, …, 32` of a file of `n ≥ 33` registers: copy the
arguments from `rpa, ree, rbeta, rfr`, run, copy the address of the power to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 33 ≤ n) (rpa ree rbeta rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bee := g ee; let bbeta := g beta; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bee ← ree; bbeta ← rbeta; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling the power.** `NatPowW.exec` through `call`, for caller registers outside the bank:
the block of `A ^ e` at the address in `rres` (at least the frontier `f`) and the new frontier in
`rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 33 ≤ n) {rpa ree rbeta rfr rres : Fin n}
    (hree : ∀ i, natBank h i ≠ ree) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {A f e K : ℕ} (hbeta : x.regs rbeta = radix w)
    (hfr : x.regs rfr = f) (hA : NatAt w x.mem (x.regs rpa) A f) (hee : x.regs ree = e)
    (hK : A < 2 ^ K) (hfit : Fits w (f + alloc e K)) :
    ∃ y, ExecWithin w (call h rpa ree rbeta rfr rres) x y (time e K + 6) ∧
      f ≤ y.regs rres ∧ NatAt w y.mem (y.regs rres) (A ^ e) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc e K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₃ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h ee) = e := by subst hx₁; wram_simp [hee]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (NatPowW.exec hw (x₁.comap (natBank h)) (A := A) (f := f) (e := e) (K := K) e₁ e₂
    (by show NatAt w x₁.mem (x₁.regs (natBank h pa)) A f; rw [em₁, e₃]; exact hA) e₄ hK hfit)
    renamed (natBank_injective h) with y ⟨⟨hlo, hnat, hflo, hhi, hmem, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlo, ?_, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hnat
  · wram_simp
    exact hflo
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-! ### Costs -/

/-- `NatPowW.time` is monotone. -/
theorem time_mono {e e' K K' : ℕ} (he : e ≤ e') (hK : K ≤ K') : time e K ≤ time e' K' := by
  unfold time stepTime
  have h₁ := natMul_time_mono
    (show K * e + 1 ≤ K' * e' + 1 by have := Nat.mul_le_mul hK he; omega) hK
  have h₂ := Nat.mul_le_mul he
    (show NatMul.time (K * e + 1) K + 7 + 2 ≤ NatMul.time (K' * e' + 1) K' + 7 + 2 by omega)
  omega

/-- `NatPowW.alloc` is monotone. -/
theorem alloc_mono {e e' K K' : ℕ} (he : e ≤ e') (hK : K ≤ K') : alloc e K ≤ alloc e' K' := by
  unfold alloc stepAlloc NatMul.alloc
  have h₁ := Nat.mul_le_mul hK he
  have h₂ := Nat.mul_le_mul he (show K * e + 1 + K + 1 ≤ K' * e' + 1 + K' + 1 by omega)
  omega

/-- **The instruction bound is polynomial**: `time e K ≤ 100 (P + 1)^4` for `e, K ≤ P`. -/
theorem time_le_poly {e K P : ℕ} (he : e ≤ P) (hK : K ≤ P) : time e K ≤ 100 * (P + 1) ^ 4 := by
  have h₁ := time_mono he hK
  have h₂ : time P P ≤ 100 * (P + 1) ^ 4 := by
    unfold time stepTime NatMul.time
    ring_nf
    omega
  omega

/-- **The memory bound is polynomial**: `alloc e K ≤ 10 (P + 1)^3` for `e, K ≤ P`. -/
theorem alloc_le_poly {e K P : ℕ} (he : e ≤ P) (hK : K ≤ P) : alloc e K ≤ 10 * (P + 1) ^ 3 := by
  have h₁ := alloc_mono he hK
  have h₂ : alloc P P ≤ 10 * (P + 1) ^ 3 := by
    unfold alloc stepAlloc NatMul.alloc
    ring_nf
    omega
  omega

end NatPowW

end ShortestVectorLIP.WordRAM
