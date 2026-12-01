import ShortestVectorLIP.WordRAM.FactorLLL82.NatPow
import ShortestVectorLIP.Factoring.Lattice

/-!
# Squared lengths of integer lists on the word RAM

The test (2.17) of algorithm (3.1) of Lenstra–Lenstra–Lovász [LLL82] (`Factoring.test217`) and
the bound of algorithm (3.3) use squared lengths `|l|² = Σ a_i²` of coefficient lists
(`Factoring.listNormSq`), of the input `f` and of the rows of the reduced basis. This file computes
them exactly on the word RAM. No numbered statement of the paper is proved here.

## The program

`ListNormSqW.program` (`36` registers; `NatMul` and `NatAdd` run in the bank `0, …, 24`): for an
integer view `l` (`IntView`: pointer cells only) at `pa` with its length in `la`, it writes the
block `[0]` of `0` at the frontier `f`, and then for every `j < |l|` squares the magnitude
`|l_j|` (`NatMul` on the block of `|l_j|`, which follows the sign cell of the integer) and adds the
square to the running sum (`NatAdd`), each result a fresh block at the frontier. The address of
the last sum is left in `res`. A row `j` of an integer table (`IntTableAt`) at `p` with `c`
columns is the view at `p + 1 + j c` of length `c`, so the program also computes row norms.

## Costs

For entries below `2 ^ K` in absolute value, a magnitude has at most `K` digits and its square at
most `2 K`; the sum of the first `n` squares is below `2 ^ (2 K + n)`
(`ListNormSqW.listNormSq_take_lt`), so it has at most `2 K + |l|` digits. One entry costs at most
`ListNormSqW.stepTime L K = NatMul.time K K + 20 (2 K + L) + 37` instructions and
`ListNormSqW.stepAlloc L K = 4 K + L + 3` cells; the squared length costs at most
`ListNormSqW.time L K = L (stepTime L K + 2) + 8` instructions and
`ListNormSqW.alloc L K = 1 + L · stepAlloc L K` cells, for `L = |l|`. Both are polynomial
(`ListNormSqW.time_le_poly`, `ListNormSqW.alloc_le_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace ListNormSqW

/-! ### Level-F facts -/

/-- `|a ++ b|² = |a|² + |b|²`. -/
theorem listNormSq_append (a b : List ℤ) : listNormSq (a ++ b) = listNormSq a + listNormSq b := by
  simp [listNormSq, List.map_append, List.sum_append]

/-- One more entry of a prefix: `|l.take (n + 1)|² = |l.take n|² + |l_n|²`. -/
theorem listNormSq_take_succ {l : List ℤ} {n : ℕ} (hn : n < l.length) :
    listNormSq (l.take (n + 1)) =
      listNormSq (l.take n) + (l.getD n 0).natAbs * (l.getD n 0).natAbs := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, listNormSq_append,
    List.getD_eq_getElem _ _ hn]
  simp [listNormSq, sq]

/-- For entries below `2 ^ K` in absolute value, `|l|² ≤ |l| 2^{2K}`. -/
theorem listNormSq_le {l : List ℤ} {K : ℕ} (h : IntListBound l K) :
    listNormSq l ≤ l.length * 2 ^ (2 * K) := by
  induction l with
  | nil => simp [listNormSq]
  | cons a t ih =>
    have ha : a.natAbs < 2 ^ K := h a List.mem_cons_self
    have ht : IntListBound t K := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h₁ := ih ht
    have h₂ : a.natAbs ^ 2 ≤ 2 ^ (2 * K) := by
      rw [pow_mul']
      exact (Nat.pow_lt_pow_left ha (by norm_num)).le
    simp only [listNormSq, List.map_cons, List.sum_cons, List.length_cons] at h₁ ⊢
    rw [Nat.succ_mul]
    omega

/-- **Sizes of the partial sums**: `|l.take n|² < 2 ^ (2 K + n)` for entries below `2 ^ K`. -/
theorem listNormSq_take_lt {l : List ℤ} {K : ℕ} (h : IntListBound l K) (n : ℕ) :
    listNormSq (l.take n) < 2 ^ (2 * K + n) := by
  have hb : IntListBound (l.take n) K := fun x hx => h x (List.mem_of_mem_take hx)
  have h₁ := listNormSq_le hb
  have h₂ : (l.take n).length ≤ n := List.length_take_le n l
  have h₃ : (l.take n).length < 2 ^ n := lt_of_le_of_lt h₂ n.lt_two_pow_self
  have h₄ : (l.take n).length * 2 ^ (2 * K) < 2 ^ n * 2 ^ (2 * K) :=
    Nat.mul_lt_mul_of_pos_right h₃ (Nat.two_pow_pos _)
  rw [pow_add, Nat.mul_comm (2 ^ (2 * K))]
  omega

/-- **Sizes of the squared length**: `|l|² < 2 ^ (2 K + |l|)` for entries below `2 ^ K`. -/
theorem listNormSq_lt {l : List ℤ} {K : ℕ} (h : IntListBound l K) :
    listNormSq l < 2 ^ (2 * K + l.length) := by
  have := listNormSq_take_lt h l.length
  rwa [List.take_length] at this

/-! ### The program -/

/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 36 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 36 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 36 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 36 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 36 := 4
/-- The first summand of `NatAdd` (bank register `NatAdd.pa`). -/
abbrev aPa : Fin 36 := 0
/-- The second summand of `NatAdd` (bank register `NatAdd.pb`). -/
abbrev aPb : Fin 36 := 1
/-- The radix of `NatAdd` (bank register `NatAdd.beta`). -/
abbrev aBeta : Fin 36 := 2
/-- The frontier of `NatAdd` (bank register `NatAdd.frontier`). -/
abbrev aFrontier : Fin 36 := 3
/-- The sum of `NatAdd` (bank register `NatAdd.res`). -/
abbrev aRes : Fin 36 := 4
/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 36 := 25
/-- Input: the length `|l|` (preserved). -/
abbrev la : Fin 36 := 26
/-- The radix (preserved). -/
abbrev beta : Fin 36 := 27
/-- The frontier. -/
abbrev frontier : Fin 36 := 28
/-- Output: the address of the block of `|l|²` (the running sum during the loop). -/
abbrev res : Fin 36 := 29
/-- Constant one. -/
abbrev one : Fin 36 := 30
/-- Constant zero. -/
abbrev zero : Fin 36 := 31
/-- The loop index `j`. -/
abbrev ii : Fin 36 := 32
/-- Address scratch. -/
abbrev addr : Fin 36 := 33
/-- The address of the block of `|l_j|`. -/
abbrev u : Fin 36 := 34
/-- The address of the square `|l_j|²`. -/
abbrev sq : Fin 36 := 35

/-- A register at or above `25` is not one of the bank registers below `25`. -/
theorem ne_low {q i : Fin 36} (hq : 25 ≤ q.val) (hi : i.val < 25) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- One entry: the square of `|l_j|` (`NatMul`), then its sum with the running sum (`NatAdd`). -/
def body : Code .standard 36 := ram[
  addr ← pa + ii; addr ← addr + one; u ← *addr; u ← u + one;
  mPa ← u; mPb ← u; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  sq ← mRes; frontier ← mFrontier;
  aPa ← res; aPb ← sq; aBeta ← beta; aFrontier ← frontier;
  ⟪NatAdd.program.rename (natBank (by norm_num))⟫;
  res ← aRes; frontier ← aFrontier; ii ← ii + one ]

/-- **The squared length `|l|²`**: the block of `0` at the frontier, then one entry per index. -/
def program : Code .standard 36 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← zero; frontier ← res + one; ii ← #0;
  while ii < la do [ ⟪body⟫ ] ]

/-- The instruction bound of one entry, for `|l| = L` and entries below `2 ^ K`. -/
def stepTime (L K : ℕ) : ℕ := NatMul.time K K + 20 * (2 * K + L) + 37

/-- The cells allocated by one entry, for `|l| = L` and entries below `2 ^ K`. -/
def stepAlloc (L K : ℕ) : ℕ := 4 * K + L + 3

/-- The instruction bound of the squared length, for `|l| = L` and entries below `2 ^ K`. -/
def time (L K : ℕ) : ℕ := L * (stepTime L K + 2) + 8

/-- The cells allocated by the squared length, for `|l| = L` and entries below `2 ^ K`. -/
def alloc (L K : ℕ) : ℕ := 1 + L * stepAlloc L K

/-- The loop invariant after `n` entries. -/
def Inv (w PA L f E : ℕ) (M₀ : ℕ → ℕ) (l : List ℤ) (n : ℕ) (y : Data 36) : Prop :=
  y.regs pa = PA ∧ y.regs la = L ∧ y.regs beta = radix w ∧ y.regs one = 1 ∧
    f ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (listNormSq (l.take n)) (y.regs frontier) ∧
    f + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 1 + n * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One entry** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {l : List ℤ} {PA f K : ℕ} {M₀ : ℕ → ℕ}
    (hl : IntView w M₀ PA l f) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) (y : Data 36)
    (hy : Inv w PA l.length f (stepAlloc l.length K) M₀ l (y.regs ii) y)
    (hn : y.regs ii < l.length) :
    ∃ z, ExecWithin w body y z (stepTime l.length K) ∧
      Inv w PA l.length f (stepAlloc l.length K) M₀ l (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hla, hbeta, hone, hres, hnat, hF₀, hFn, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hnat hFn ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hnat hF₀ hFn
  obtain ⟨R, hRe⟩ : ∃ R, y.regs res = R := ⟨_, rfl⟩
  rw [hRe] at hres hnat
  obtain ⟨L, hL⟩ : ∃ L, l.length = L := ⟨_, rfl⟩
  rw [hL] at hn hFn hfit hla ⊢
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc L K = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  have hEv : E = 4 * K + L + 3 := by rw [← hE]; rfl
  have hnext : (n + 1) * E ≤ L * E := Nat.mul_le_mul_right E hn
  have hstep : (n + 1) * E = n * E + E := by ring
  have hPAf : PA + L < f := by have := hl.1; omega
  -- the entry `l_n`
  have hn' : n < l.length := by omega
  obtain ⟨P, hP⟩ : ∃ P, M₀ (PA + 1 + n) = P := ⟨_, rfl⟩
  have hPint : IntAt w M₀ P (l.getD n 0) f := by rw [← hP]; exact hl.2 n hn'
  have hread : y.mem (PA + n + 1) = P := by
    rw [hM _ (by omega), show PA + n + 1 = PA + 1 + n by omega, hP]
  have hmag : NatAt w y.mem (P + 1) (l.getD n 0).natAbs F :=
    (hPint.2.mono_mem hM).mono (by omega)
  have hPf : P + 1 < f := by have := hPint.2.lt; omega
  -- sizes
  obtain ⟨S, hS⟩ : ∃ S, listNormSq (l.take n) = S := ⟨_, rfl⟩
  rw [hS] at hnat
  obtain ⟨a, ha⟩ : ∃ a, (l.getD n 0).natAbs = a := ⟨_, rfl⟩
  rw [ha] at hmag
  have haK : a < 2 ^ K := ha ▸ hK.getD n
  have hda : digitLen w a ≤ K := NatPowW.digitLen_le_of_lt hw haK
  have hsqK : a * a < 2 ^ (2 * K) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' haK haK
  have hdsq : digitLen w (a * a) ≤ 2 * K := NatPowW.digitLen_le_of_lt hw hsqK
  have hSK : S < 2 ^ (2 * K + L) := by
    rw [← hS]
    exact lt_of_lt_of_le (listNormSq_take_lt hK n) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdS : digitLen w S ≤ 2 * K + L := NatPowW.digitLen_le_of_lt hw hSK
  have hTm : NatMul.time (digitLen w a) (digitLen w a) ≤ NatMul.time K K :=
    NatPowW.natMul_time_mono hda hda
  have hAm : NatMul.alloc (digitLen w a) (digitLen w a) ≤ 2 * K + 1 := by
    unfold NatMul.alloc; omega
  have hTa : NatAdd.time (digitLen w S) (digitLen w (a * a)) ≤ 20 * (2 * K + L) + 20 := by
    unfold NatAdd.time
    have := max_le hdS (show digitLen w (a * a) ≤ 2 * K + L by omega)
    omega
  have hAa : NatAdd.alloc (digitLen w S) (digitLen w (a * a)) ≤ 2 * K + L + 2 := by
    unfold NatAdd.alloc
    have := max_le hdS (show digitLen w (a * a) ≤ 2 * K + L by omega)
    omega
  have hfA : Fits w (PA + n + 1) := hfit.of_le (by omega)
  have hfP : Fits w (P + 1) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body stepTime
  wram_exec [hpa, hnv, hone, hread, hbeta, hFe]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatMul.exec hw (y₁.comap (natBank (k := 25) (n := 36) (by norm_num)))
    (A := a) (B := a) (f := F)
    (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp)
    (by show y₁.regs mFrontier = F; subst hy₁; wram_simp)
    (by show Holds w y₁.mem (y₁.regs mPa) a; rw [em₁]; subst hy₁; wram_simp; exact hmag.1)
    (by show blockEnd w (y₁.regs mPa) a ≤ F; subst hy₁; wram_simp; exact hmag.2)
    (by show Holds w y₁.mem (y₁.regs mPb) a; rw [em₁]; subst hy₁; wram_simp; exact hmag.1)
    (by show blockEnd w (y₁.regs mPb) a ≤ F; subst hy₁; wram_simp; exact hmag.2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  replace hres₂ : y₂.regs mRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hH₂ : Holds w y₂.mem F (a * a) := hH₂
  replace hlo₂ : blockEnd w F (a * a) ≤ F₂ := hF₂ ▸ hlo₂
  replace hhi₂ : F₂ ≤ F + NatMul.alloc (digitLen w a) (digitLen w a) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < F, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 36, 25 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hFF₂ : F < F₂ := by have := hlo₂; unfold blockEnd at this; omega
  have k₂ (q : Fin 36) (hq : 25 ≤ q.val := by decide) (b₁ : q ≠ addr := by decide)
      (b₂ : q ≠ u := by decide) : y₂.regs q = y.regs q := by
    have c₁ : q ≠ mPa := ne_low hq (by decide)
    have c₂ : q ≠ mPb := ne_low hq (by decide)
    have c₃ : q ≠ mBeta := ne_low hq (by decide)
    have c₄ : q ≠ mFrontier := ne_low hq (by decide)
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have hSy : NatAt w y₂.mem R S F₂ := (hnat.mono_mem hm₂).mono (by omega)
  wram_exec [hres₂, hF₂, k₂ res, k₂ beta, hRe, hbeta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (NatAdd.exec hw (y₃.comap (natBank (k := 14) (n := 36) (by norm_num)))
    (A := S) (B := a * a) (f := F₂)
    (by show y₃.regs aBeta = radix w; subst hy₃; wram_simp)
    (by show y₃.regs aFrontier = F₂; subst hy₃; wram_simp)
    (by show Holds w y₃.mem (y₃.regs aPa) S; rw [em₃]; subst hy₃; wram_simp; exact hSy.1)
    (by show blockEnd w (y₃.regs aPa) S ≤ F₂; subst hy₃; wram_simp; exact hSy.2)
    (by show Holds w y₃.mem (y₃.regs aPb) (a * a); rw [em₃]; subst hy₃; wram_simp; exact hH₂)
    (by show blockEnd w (y₃.regs aPb) (a * a) ≤ F₂; subst hy₃; wram_simp; exact hlo₂)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hH₄, hlo₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  replace hres₄ : y₄.regs aRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs aFrontier = F' := ⟨_, rfl⟩
  replace hH₄ : Holds w y₄.mem F₂ (S + a * a) := hH₄
  replace hlo₄ : blockEnd w F₂ (S + a * a) ≤ F₄ := hF₄ ▸ hlo₄
  replace hhi₄ : F₄ ≤ F₂ + NatAdd.alloc (digitLen w S) (digitLen w (a * a)) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hmem₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 36, 25 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (by omega))
  have k₄ (q : Fin 36) (hq : 25 ≤ q.val := by decide) (b₁ : q ≠ addr := by decide)
      (b₂ : q ≠ u := by decide) (b₃ : q ≠ sq := by decide) (b₄ : q ≠ frontier := by decide) :
      y₄.regs q = y.regs q := by
    have c₁ : q ≠ aPa := ne_low hq (by decide)
    have c₂ : q ≠ aPb := ne_low hq (by decide)
    have c₃ : q ≠ aBeta := ne_low hq (by decide)
    have c₄ : q ≠ aFrontier := ne_low hq (by decide)
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    exact k₂ q hq b₁ b₂
  have hFF₄ : F₂ < F₄ := by have := hlo₄; unfold blockEnd at this; omega
  have k₄ii : y₄.regs ii = n := by rw [k₄ ii, hnv]
  have k₄one : y₄.regs one = 1 := by rw [k₄ one, hone]
  wram_exec [hres₄, hF₄, k₄ii, k₄one]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [k₄ pa, k₄ la, k₄ beta, k₄ one, hpa, hla, hbeta, hone]
  have hval : listNormSq (l.take (n + 1)) = S + a * a := by
    rw [listNormSq_take_succ hn', hS, ha]
  refine ⟨by omega, by rw [hval]; exact ⟨hH₄, hlo₄⟩, by omega, by omega, fun a' ha' => ?_⟩
  rw [hm₄ a' (by omega), hm₂ a' (by omega)]
  exact hM a' ha'

/-- **The squared length on the word RAM.** For an integer view `l` at `pa` below the frontier `f`
with its length in `la` and entries below `2 ^ K`, and the radix in `beta`, the program writes
`|l|² = listNormSq l` as a fresh block at or above `f`, leaves its address in `res` and advances
the frontier to at most `f + alloc |l| K`, within `time |l| K` instructions. Memory below `f`, the
radix, `pa` and `la` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 36) {l : List ℤ} {f K : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hl : IntView w x.mem (x.regs pa) l f) (hla : x.regs la = l.length) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w program x y (time l.length K) ∧
      f ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (listNormSq l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc l.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs la = l.length := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at hl ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI : Inv w PA l.length f (stepAlloc l.length K) x.mem l (x₀.regs ii) x₀ := by
    rw [hi₀]
    subst hx₀
    unfold Inv
    wram_simp [hPA, hla, hbeta, hf]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨le_rfl, ?_, le_rfl, by omega, fun a ha => ?_⟩
    · rw [List.take_zero]
      refine ⟨holds_zero (by simp), ?_⟩
      unfold blockEnd
      simp [listNormSq]
    · rw [Function.update_of_ne (by omega)]
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := la)
    (N := l.length) (T := stepTime l.length K) (body := body)
    (fun n y => Inv w PA l.length f (stepAlloc l.length K) x.mem l n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => body_step hw hl hK hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hbeta', -, hres', hnat', hF₀', hFn', hM'⟩ := hyI
  rw [List.take_length] at hnat'
  refine ⟨by unfold time; omega, hres', hnat', by omega, by unfold alloc; omega, hM', hbeta',
    hpa', hla'⟩

/-- `ListNormSqW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 36 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {f K : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hl : IntView w x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length)
    (hK : IntListBound l K) (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length K) ∧
      f ≤ y.regs (g res) ∧ NatAt w y.mem (y.regs (g res)) (listNormSq l) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc l.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hl hla hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- Call `ListNormSqW.program` in the bank `0, …, 35` of a file of `n ≥ 36` registers: copy the
arguments from `rpa, rla, rbeta, rfr`, run, copy the address of `|l|²` to `rres` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 36 ≤ n) (rpa rla rbeta rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bbeta := g beta; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bbeta ← rbeta; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling the squared length.** `ListNormSqW.exec` through `call`, for caller registers
outside the bank: the block of `|l|²` at the address in `rres` (at least the frontier `f`) and the
new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 36 ≤ n) {rpa rla rbeta rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {l : List ℤ} {f K : ℕ} (hbeta : x.regs rbeta = radix w)
    (hfr : x.regs rfr = f) (hl : IntView w x.mem (x.regs rpa) l f)
    (hla : x.regs rla = l.length) (hK : IntListBound l K)
    (hfit : Fits w (f + alloc l.length K)) :
    ∃ y, ExecWithin w (call h rpa rla rbeta rfr rres) x y (time l.length K + 6) ∧
      f ≤ y.regs rres ∧ NatAt w y.mem (y.regs rres) (listNormSq l) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc l.length K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₃ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (ListNormSqW.exec hw (x₁.comap (natBank h)) (l := l) (f := f) (K := K) e₁ e₂
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₃]; exact hl) e₄ hK hfit)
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

/-- `ListNormSqW.time` is monotone. -/
theorem time_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : time L K ≤ time L' K' := by
  unfold time stepTime
  have h₁ := NatPowW.natMul_time_mono hK hK
  have h₂ := Nat.mul_le_mul hL (show NatMul.time K K + 20 * (2 * K + L) + 37 + 2 ≤
    NatMul.time K' K' + 20 * (2 * K' + L') + 37 + 2 by omega)
  omega

/-- `ListNormSqW.alloc` is monotone. -/
theorem alloc_mono {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') : alloc L K ≤ alloc L' K' := by
  unfold alloc stepAlloc
  have := Nat.mul_le_mul hL (show 4 * K + L + 3 ≤ 4 * K' + L' + 3 by omega)
  omega

/-- **The instruction bound is polynomial**: `time L K ≤ 200 (P + 1)^3` for `L, K ≤ P`. -/
theorem time_le_poly {L K P : ℕ} (hL : L ≤ P) (hK : K ≤ P) : time L K ≤ 200 * (P + 1) ^ 3 := by
  have h₁ := time_mono hL hK
  have h₂ : time P P ≤ 200 * (P + 1) ^ 3 := by
    unfold time stepTime NatMul.time
    ring_nf
    omega
  omega

/-- **The memory bound is polynomial**: `alloc L K ≤ 10 (P + 1)^2` for `L, K ≤ P`. -/
theorem alloc_le_poly {L K P : ℕ} (hL : L ≤ P) (hK : K ≤ P) : alloc L K ≤ 10 * (P + 1) ^ 2 := by
  have h₁ := alloc_mono hL hK
  have h₂ : alloc P P ≤ 10 * (P + 1) ^ 2 := by
    unfold alloc stepAlloc
    ring_nf
    omega
  omega

end ListNormSqW

end ShortestVectorLIP.WordRAM
