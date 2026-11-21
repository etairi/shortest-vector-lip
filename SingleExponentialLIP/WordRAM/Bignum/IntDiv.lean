import SingleExponentialLIP.WordRAM.Bignum.Int
import SingleExponentialLIP.WordRAM.Bignum.DivMod

/-!
# Euclidean division of multi-word integers on the word RAM

Division with remainder `z = d (z / d) + z % d` with `0 ≤ z % d < |d|`, for `d ≠ 0`, of integers
stored as in `SingleExponentialLIP.WordRAM.IntAt` (`WordRAM/Numbers.lean`: the sign cell, then the
block of the magnitude). The quotient and the remainder are Lean's `Int.ediv` and `Int.emod`. This
belongs to the multi-word arithmetic with which the algorithm of the paper is to be run on the word
RAM: the rationals of `RatAt` are in lowest terms, as in Section 2.1 of the paper, and reducing a
fraction takes exact divisions (`IntDivExact`). No numbered lemma of the paper is proved here.

## Algorithm

`NatDivMod` (`Bignum/DivMod.lean`) divides the magnitudes at the frontier `f`: `|z| = q |d| + r`
with `r < |d|`. For the sign cells `s` of `z` and `s'` of `d`, and `σ = |s - s'|`, the Euclidean
quotient and remainder are (`IntDiv.ediv_emod_natAbs`, from `Int.ediv_emod_unique`)

* `z / d = (-1)^σ q` and `z % d = r` if `z ≥ 0` or `r = 0`;
* `z / d = (-1)^σ (q + 1)` and `z % d = |d| - r` if `z < 0` and `r > 0`.

The program reads the digit count `ℓ_r` of `r` from its block and computes the flag
`min(ℓ_r, 1) - (1 - s)` (truncated subtractions), which is `1` exactly in the second case. Then,
at the frontier after the blocks of the division,

* `IntDiv.plain` (first case) writes the integer `r` (the sign `0`, then a copy of the block of
  `r`, `NatCopy`), followed by a copy of the block of `q` one cell further;
* `IntDiv.adjust` (second case) writes the block `[1, 1]` of `1`, the integer `|d| - r` (the sign
  `0`, then `NatSub`), followed by the block of `q + 1` (`NatAdd` with the block of `1`) one cell
  further;
* `IntDiv.finish` writes the sign of the quotient into the cell left before its magnitude:
  `min(ℓ, 1) - (1 - σ)` for the digit count `ℓ` of the magnitude, which is `1` exactly when the
  quotient is negative, so the integer is canonical.

The natural-number routines run on the low registers (`natBank`, `Bignum/Int.lean`) through
`Code.rename`, and are used through their `exec` specifications (`wram_call … renamed`), without
being re-proved.

## Allocation and cost

There are two results, so, as for `NatDivMod`, they cannot both start at `f`: the remainder is the
integer at the address in `resr`, at or above `f`, the quotient the integer at the address in `resq`
after it, and the frontier lies after both. No cell below `f` is written, and every cell read is an
input cell or has been written before. For `nbits = log₂ |z| + 1` and the digit counts `la` and `lb`
of `|z|` and `|d|`, the division allocates `NatDivMod.alloc nbits la lb` cells and the rest at most
`la + lb + 8` (`IntDiv.alloc nbits la lb = nbits (la + 2 lb + 6) + la + lb + 10`); the division runs
within `NatDivMod.time nbits la lb` instructions and the rest within `20 la + 44 lb + 113`
(`IntDiv.time nbits la lb = nbits (70 (la + lb) + 160) + 50 (la + lb) + 160`). The only width
hypothesis is `Fits w (f + alloc …)` on the largest address.

## Main definitions

* `IntDiv.program`, `IntDiv.time`, `IntDiv.alloc`: Euclidean division, with its parts
  `IntDiv.copyNat`, `IntDiv.subNat`, `IntDiv.addNat`, `IntDiv.plain`, `IntDiv.adjust`,
  `IntDiv.finish` and `IntDiv.tail`.

## Main results

* `IntDiv.ediv_emod_eq_of_eq`: uniqueness of the Euclidean division for any nonzero divisor.
* `IntDiv.ediv_emod_natAbs`: the Euclidean quotient and remainder from the division of the
  magnitudes.
* `IntDiv.exec`, `IntDiv.exec_rename`: the program writes `z % d` and `z / d` as fresh integers.
* `IntDivExact.exec`, `IntDivExact.exec_rename`: for `d ∣ z`, the same program writes the exact
  quotient `z / d`, with `z / d * d = z`, and the remainder `0` (corollaries of `IntDiv.exec`).

## Implementation notes

The program has `45` registers: `0, …, 26` are the bank of `NatDivMod`, also used by `NatCopy`,
`NatSub` and `NatAdd`, and the registers `27, …, 44` of the division lie outside every bank, so that
each call leaves them unchanged.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace IntDiv

/-! ### The arithmetic: Euclidean division from the division of the magnitudes -/

/-- The sign cell `0` leaves the magnitude unchanged. -/
theorem signed_zero_left (N : ℕ) : signed 0 N = N := by
  unfold signed
  rw [ite_eq_right (by omega)]

/-- The sign cell `1` negates the magnitude. -/
theorem signed_one_left (N : ℕ) : signed 1 N = -(N : ℤ) := by
  unfold signed
  rw [ite_eq_left rfl]

/-- **Uniqueness of the Euclidean division** for any nonzero divisor: if `z = d q + r` with
`0 ≤ r < |d|`, then `z / d = q` and `z % d = r`. -/
theorem ediv_emod_eq_of_eq {z d q r : ℤ} (hd : d ≠ 0) (h : r + d * q = z) (h0 : 0 ≤ r)
    (hr : r < (d.natAbs : ℤ)) : z / d = q ∧ z % d = r := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · exact (Int.ediv_emod_unique' hneg).2 ⟨h, h0, by omega⟩
  · exact (Int.ediv_emod_unique hpos).2 ⟨h, h0, by omega⟩

/-- **Euclidean division from the magnitudes.** For `d ≠ 0`, with the sign cells `s` of `z` and
`s'` of `d`, and the natural division `|z| = q |d| + r`: if `z ≥ 0` or `r = 0`, then
`z % d = r` and `z / d = ± q`; if `z < 0` and `r > 0`, then `z % d = |d| - r` and
`z / d = ± (q + 1)`. The sign is negative exactly when the sign cells differ, that is, when
`|s - s'| = s - s' + (s' - s)` (truncated subtractions) is `1`. -/
theorem ediv_emod_natAbs {z d : ℤ} {s s' : ℕ} (hd : d ≠ 0)
    (hs : (if z < 0 then 1 else 0) = s) (hs' : (if d < 0 then 1 else 0) = s') :
    z / d = signed (s - s' + (s' - s))
      (if s = 1 ∧ z.natAbs % d.natAbs ≠ 0 then z.natAbs / d.natAbs + 1
        else z.natAbs / d.natAbs) ∧
    z % d = ((if s = 1 ∧ z.natAbs % d.natAbs ≠ 0 then d.natAbs - z.natAbs % d.natAbs
      else z.natAbs % d.natAbs : ℕ) : ℤ) := by
  have hB0 : 0 < d.natAbs := Int.natAbs_pos.2 hd
  have hdm := Nat.div_add_mod z.natAbs d.natAbs
  have hlt := Nat.mod_lt z.natAbs hB0
  obtain ⟨A, hA⟩ : ∃ A, z.natAbs = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, d.natAbs = B := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, A / B = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, A % B = r := ⟨_, rfl⟩
  rw [hA, hB, hq, hr] at hdm ⊢
  rw [hA, hB, hr] at hlt
  have hAi : (A : ℤ) = (B : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hdm.symm
  obtain ⟨σ, hσ⟩ : ∃ σ, s - s' + (s' - s) = σ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, (if s = 1 ∧ r ≠ 0 then q + 1 else q) = Q := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, (if s = 1 ∧ r ≠ 0 then B - r else r) = R := ⟨_, rfl⟩
  rw [hσ, hQ, hR]
  have hBr : ((B - r : ℕ) : ℤ) = (B : ℤ) - (r : ℤ) := Nat.cast_sub hlt.le
  rcases lt_or_ge z 0 with hz | hz <;> rcases lt_or_ge d 0 with hd' | hd'
  · -- `z < 0`, `d < 0`: the quotient is `q` or `q + 1`.
    rw [ite_eq_left hz] at hs
    rw [ite_eq_left hd'] at hs'
    have hzA : z = -(A : ℤ) := by omega
    have hdB : d = -(B : ℤ) := by omega
    rw [show σ = 0 by omega, signed_zero_left]
    by_cases hr0 : r = 0
    · rw [ite_eq_right (by omega)] at hQ hR
      subst hQ hR
      refine ediv_emod_eq_of_eq hd ?_ (by omega) (by omega)
      rw [hzA, hdB, hAi, hr0]
      push_cast
      ring
    · rw [ite_eq_left ⟨hs.symm, hr0⟩] at hQ hR
      subst hQ hR
      refine ediv_emod_eq_of_eq hd ?_ (by omega) (by omega)
      rw [hzA, hdB, hAi, hBr]
      push_cast
      ring
  · -- `z < 0`, `d > 0`: the quotient is `-q` or `-(q + 1)`.
    rw [ite_eq_left hz] at hs
    rw [ite_eq_right (by omega)] at hs'
    have hzA : z = -(A : ℤ) := by omega
    have hdB : d = (B : ℤ) := by omega
    rw [show σ = 1 by omega, signed_one_left]
    by_cases hr0 : r = 0
    · rw [ite_eq_right (by omega)] at hQ hR
      subst hQ hR
      refine ediv_emod_eq_of_eq hd ?_ (by omega) (by omega)
      rw [hzA, hdB, hAi, hr0]
      push_cast
      ring
    · rw [ite_eq_left ⟨hs.symm, hr0⟩] at hQ hR
      subst hQ hR
      refine ediv_emod_eq_of_eq hd ?_ (by omega) (by omega)
      rw [hzA, hdB, hAi, hBr]
      push_cast
      ring
  · -- `z ≥ 0`, `d < 0`: the quotient is `-q`.
    rw [ite_eq_right (by omega)] at hs
    rw [ite_eq_left hd'] at hs'
    have hzA : z = (A : ℤ) := by omega
    have hdB : d = -(B : ℤ) := by omega
    rw [show σ = 1 by omega, signed_one_left]
    rw [ite_eq_right (by omega)] at hQ hR
    subst hQ hR
    refine ediv_emod_eq_of_eq hd ?_ (by omega) (by omega)
    rw [hzA, hdB, hAi]
    ring
  · -- `z ≥ 0`, `d > 0`: the quotient is `q`.
    rw [ite_eq_right (by omega)] at hs
    rw [ite_eq_right (by omega)] at hs'
    have hzA : z = (A : ℤ) := by omega
    have hdB : d = (B : ℤ) := by omega
    rw [show σ = 0 by omega, signed_zero_left]
    rw [ite_eq_right (by omega)] at hQ hR
    subst hQ hR
    refine ediv_emod_eq_of_eq hd ?_ (by omega) (by omega)
    rw [hzA, hdB, hAi]
    ring

/-- The sign cell of `signed σ Q` for `σ ≤ 1` is `min(ℓ, 1) - (1 - σ)`, written
`ℓ - (ℓ - 1) - (1 - σ)` with truncated subtractions, for the digit count `ℓ` of `Q`: it is `1`
exactly when `σ = 1` and `Q ≠ 0`. -/
theorem signed_signCell_eq {w : ℕ} (hw : 2 ≤ w) {σ Q ℓ : ℕ} (hσ : σ ≤ 1)
    (hℓ : digitLen w Q = ℓ) :
    (if signed σ Q < 0 then 1 else 0) = ℓ - (ℓ - 1) - (1 - σ) := by
  have h0 : ℓ = 0 ↔ Q = 0 := by rw [← hℓ, digitLen_eq_zero_iff hw]
  unfold signed
  split_ifs <;> omega

/-- The sign cell of a natural number `(N : ℤ)` is `0`. -/
theorem natCast_signCell (N : ℕ) : (if (N : ℤ) < 0 then 1 else 0) = 0 :=
  ite_eq_right (by omega)

/-- The magnitude of `signed σ Q` is `Q`. -/
theorem natAbs_signed (σ Q : ℕ) : (signed σ Q).natAbs = Q := by
  unfold signed
  split_ifs <;> simp

/-! ### Registers -/

/-- The source pointer of `NatCopy` (bank register `NatCopy.pa`). -/
abbrev copyPa : Fin 45 := 0
/-- The radix of `NatCopy` (bank register `NatCopy.beta`). -/
abbrev copyBeta : Fin 45 := 1
/-- The frontier of `NatCopy` (bank register `NatCopy.frontier`). -/
abbrev copyFrontier : Fin 45 := 2
/-- The frontier of `NatSub` (bank register `NatSub.frontier`). -/
abbrev subFrontier : Fin 45 := 0
/-- The minuend of `NatSub` (bank register `NatSub.pa`). -/
abbrev subPa : Fin 45 := 2
/-- The subtrahend of `NatSub` (bank register `NatSub.pb`). -/
abbrev subPb : Fin 45 := 3
/-- The radix of `NatSub` (bank register `NatSub.beta`). -/
abbrev subBeta : Fin 45 := 4
/-- The first operand of `NatAdd` (bank register `NatAdd.pa`). -/
abbrev addPa : Fin 45 := 0
/-- The second operand of `NatAdd` (bank register `NatAdd.pb`). -/
abbrev addPb : Fin 45 := 1
/-- The radix of `NatAdd` (bank register `NatAdd.beta`). -/
abbrev addBeta : Fin 45 := 2
/-- The frontier of `NatAdd` (bank register `NatAdd.frontier`). -/
abbrev addFrontier : Fin 45 := 3
/-- The dividend of `NatDivMod` (bank register `NatDivMod.pa`). -/
abbrev divPa : Fin 45 := 16
/-- The divisor of `NatDivMod` (bank register `NatDivMod.pb`). -/
abbrev divPb : Fin 45 := 17
/-- The radix of `NatDivMod` (bank register `NatDivMod.beta`). -/
abbrev divBeta : Fin 45 := 18
/-- The half width of `NatDivMod` (bank register `NatDivMod.half`). -/
abbrev divHalf : Fin 45 := 19
/-- The frontier of `NatDivMod` (bank register `NatDivMod.frontier`). -/
abbrev divFrontier : Fin 45 := 20
/-- The quotient of `NatDivMod` (bank register `NatDivMod.resq`). -/
abbrev divResq : Fin 45 := 21
/-- The remainder of `NatDivMod` (bank register `NatDivMod.resr`). -/
abbrev divResr : Fin 45 := 22
/-- Address of the dividend `z` (preserved). -/
abbrev pa : Fin 45 := 27
/-- Address of the divisor `d` (preserved). -/
abbrev pb : Fin 45 := 28
/-- The radix (preserved). -/
abbrev beta : Fin 45 := 29
/-- The half width `w / 2` (preserved), for `NatDivMod`. -/
abbrev half : Fin 45 := 30
/-- The frontier, advanced past the two new integers. -/
abbrev frontier : Fin 45 := 31
/-- The address of the new integer `z / d`. -/
abbrev resq : Fin 45 := 32
/-- The address of the new integer `z % d`. -/
abbrev resr : Fin 45 := 33
/-- Constant one. -/
abbrev one : Fin 45 := 34
/-- Constant zero. -/
abbrev zero : Fin 45 := 35
/-- The sign of `z`. -/
abbrev sa : Fin 45 := 36
/-- The sign of `d`. -/
abbrev sb : Fin 45 := 37
/-- The address `pb + 1` of the magnitude block of `d`. -/
abbrev qb : Fin 45 := 38
/-- The address of the block of the natural remainder `|z| % |d|`. -/
abbrev rr : Fin 45 := 39
/-- The address of the block of the natural quotient `|z| / |d|`. -/
abbrev qq : Fin 45 := 40
/-- The address of the block `[1, 1]` of `1`. -/
abbrev pone : Fin 45 := 41
/-- Scratch. -/
abbrev t : Fin 45 := 42
/-- Scratch: the adjustment flag, then the sign of the quotient. -/
abbrev u : Fin 45 := 43
/-- Scratch. -/
abbrev v : Fin 45 := 44

/-! ### Calls of the natural-number routines -/

/-- Copy the block at `src` to `F + 1`, for the frontier `F`, and advance the frontier past the
copy. The cell `F` is left for a sign. -/
def copyNat (src : Fin 45) : Code .standard 45 := ram[
  copyPa ← src; copyBeta ← beta; copyFrontier ← frontier + one;
  ⟪NatCopy.program.rename (natBank (by norm_num))⟫;
  frontier ← copyFrontier ]

/-- Subtract the block at `rr` from the block at `qb` into `F + 1`, for the frontier `F`, and
advance the frontier past the difference. The cell `F` is left for a sign. -/
def subNat : Code .standard 45 := ram[
  subFrontier ← frontier + one; subPa ← qb; subPb ← rr; subBeta ← beta;
  ⟪NatSub.program.rename (natBank (by norm_num))⟫;
  frontier ← subFrontier ]

/-- Add the blocks at `qq` and `pone` into `F + 1`, for the frontier `F`, and advance the
frontier past the sum. The cell `F` is left for a sign. -/
def addNat : Code .standard 45 := ram[
  addPa ← qq; addPb ← pone; addBeta ← beta; addFrontier ← frontier + one;
  ⟪NatAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← addFrontier ]

/-- **Copy.** `copyNat src` writes a copy of the block of `N` at the address in `src` at `F + 1`,
for the frontier `F`, and advances the frontier past it, at most to `F + ℓ + 2` for the digit
count `ℓ` of `N`. Memory below `F + 1` and the registers `≥ 27` other than the frontier are
unchanged. -/
theorem copyNat_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {src : Fin 45} (hsrc : 27 ≤ src.val)
    {N pN F : ℕ} (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (hone : x.regs one = 1) (hp : x.regs src = pN) (hN : NatAt w x.mem pN N F)
    (hfit : Fits w (F + digitLen w N + 2)) :
    ∃ y, ExecWithin w (copyNat src) x y (NatCopy.time (digitLen w N) + 4) ∧
      NatAt w y.mem (F + 1) N (y.regs frontier) ∧ y.regs frontier ≤ F + digitLen w N + 2 ∧
      (∀ a < F + 1, y.mem a = x.mem a) ∧
      ∀ j : Fin 45, 27 ≤ j.val → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨hH, hE⟩ := hN
  have h1 : Fits w 1 := fits_one (by omega)
  have hF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have h0s : copyPa ≠ src := fun h => by rw [← h] at hsrc; exact absurd hsrc (by decide)
  unfold copyNat
  wram_exec [hF, hone]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs copyPa = pN := by subst hx₁; wram_simp [hp]
  have e₂ : x₁.regs copyBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs copyFrontier = F + 1 := by subst hx₁; wram_simp [hF, hone]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 45) (hj : 27 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ copyPa := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj1 : j ≠ copyBeta := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj2 : j ≠ copyFrontier := fun h => by rw [h] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  wram_call (NatCopy.exec hw (x₁.comap (natBank (k := 11) (n := 45) (by norm_num))) (A := N)
    (f := F + 1) e₂ e₃ (by show Holds w x₁.mem (x₁.regs copyPa) N; rw [e₁, em]; exact hH)
    (by show blockEnd w (x₁.regs copyPa) N ≤ F + 1; rw [e₁]; omega)
    (by unfold NatCopy.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨-, hHy, hlo, hhi, hmem, -, -⟩, hout⟩
  have hylo : blockEnd w (F + 1) N ≤ y.regs copyFrontier := hlo
  have hyhi : y.regs copyFrontier ≤ F + 1 + NatCopy.alloc (digitLen w N) := hhi
  unfold NatCopy.alloc at hyhi
  wram_exec
  refine ⟨⟨by simpa only [Data.set_mem] using hHy, ?_⟩, by wram_simp; omega, fun a ha => ?_,
    fun j hj hjf => ?_⟩
  · wram_simp; exact hylo
  · simp only [Data.set_mem]
    rw [hmem a ha, em]
  · wram_simp
    rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- **Subtraction.** For `V ≤ U`, `subNat` writes `U - V` at `F + 1`, for the block of `U` at the
address in `qb`, the block of `V` at the address in `rr` and the frontier `F`, and advances the
frontier past it, at most to `F + ℓ + 2` for the digit count `ℓ` of `U`. Memory below `F + 1` and
the registers `≥ 27` other than the frontier are unchanged. -/
theorem subNat_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {U V pU pV F : ℕ} (hVU : V ≤ U)
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hqb : x.regs qb = pU) (hrr : x.regs rr = pV) (hU : NatAt w x.mem pU U F)
    (hV : NatAt w x.mem pV V F) (hfit : Fits w (F + digitLen w U + 2)) :
    ∃ y, ExecWithin w subNat x y (NatSub.time (digitLen w U) (digitLen w V) + 5) ∧
      NatAt w y.mem (F + 1) (U - V) (y.regs frontier) ∧
      y.regs frontier ≤ F + digitLen w U + 2 ∧ (∀ a < F + 1, y.mem a = x.mem a) ∧
      ∀ j : Fin 45, 27 ≤ j.val → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨hHU, hEU⟩ := hU
  obtain ⟨hHV, hEV⟩ := hV
  have h1 : Fits w 1 := fits_one (by omega)
  have hF1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold subNat
  wram_exec [hF, hone]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs subFrontier = F + 1 := by subst hx₁; wram_simp [hF, hone]
  have e₂ : x₁.regs subPa = pU := by subst hx₁; wram_simp [hqb]
  have e₃ : x₁.regs subPb = pV := by subst hx₁; wram_simp [hrr]
  have e₄ : x₁.regs subBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 45) (hj : 27 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ subFrontier := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj2 : j ≠ subPa := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj3 : j ≠ subPb := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj4 : j ≠ subBeta := fun h => by rw [h] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  wram_call (NatSub.exec hw (x₁.comap (natBank (k := 16) (n := 45) (by norm_num)))
    (A := U) (B := V) (f := F + 1) e₄ e₁
    (by show Holds w x₁.mem (x₁.regs subPa) U; rw [e₂, em]; exact hHU)
    (by show blockEnd w (x₁.regs subPa) U ≤ F + 1; rw [e₂]; omega)
    (by show Holds w x₁.mem (x₁.regs subPb) V; rw [e₃, em]; exact hHV)
    (by show blockEnd w (x₁.regs subPb) V ≤ F + 1; rw [e₃]; omega)
    hVU (by unfold NatSub.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨-, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
  have hylo : blockEnd w (F + 1) (U - V) ≤ y.regs subFrontier := hlo
  have hyhi : y.regs subFrontier ≤ F + 1 + NatSub.alloc (digitLen w U) (digitLen w V) := hhi
  unfold NatSub.alloc at hyhi
  wram_exec
  refine ⟨⟨by simpa only [Data.set_mem] using hH, ?_⟩, by wram_simp; omega, fun a ha => ?_,
    fun j hj hjf => ?_⟩
  · wram_simp; exact hylo
  · simp only [Data.set_mem]
    rw [hmem a ha, em]
  · wram_simp
    rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- **Addition.** `addNat` writes `U + V` at `F + 1`, for the block of `U` at the address in
`qq`, the block of `V` at the address in `pone` and the frontier `F`, and advances the frontier past
it, at most to `F + max ℓ_U ℓ_V + 3` for the digit counts `ℓ_U` and `ℓ_V` of `U` and `V`. Memory
below `F + 1` and the registers `≥ 27` other than the frontier are unchanged. -/
theorem addNat_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {U V pU pV F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hqq : x.regs qq = pU) (hpone : x.regs pone = pV) (hU : NatAt w x.mem pU U F)
    (hV : NatAt w x.mem pV V F) (hfit : Fits w (F + max (digitLen w U) (digitLen w V) + 3)) :
    ∃ y, ExecWithin w addNat x y (NatAdd.time (digitLen w U) (digitLen w V) + 5) ∧
      NatAt w y.mem (F + 1) (U + V) (y.regs frontier) ∧
      y.regs frontier ≤ F + max (digitLen w U) (digitLen w V) + 3 ∧
      (∀ a < F + 1, y.mem a = x.mem a) ∧
      ∀ j : Fin 45, 27 ≤ j.val → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨hHU, hEU⟩ := hU
  obtain ⟨hHV, hEV⟩ := hV
  have h1 : Fits w 1 := fits_one (by omega)
  have hF1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold addNat
  wram_exec [hF, hone]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs addPa = pU := by subst hx₁; wram_simp [hqq]
  have e₂ : x₁.regs addPb = pV := by subst hx₁; wram_simp [hpone]
  have e₃ : x₁.regs addBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs addFrontier = F + 1 := by subst hx₁; wram_simp [hF, hone]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 45) (hj : 27 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ addPa := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj1 : j ≠ addPb := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj2 : j ≠ addBeta := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj3 : j ≠ addFrontier := fun h => by rw [h] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  wram_call (NatAdd.exec hw (x₁.comap (natBank (k := 14) (n := 45) (by norm_num)))
    (A := U) (B := V) (f := F + 1) e₃ e₄
    (by show Holds w x₁.mem (x₁.regs addPa) U; rw [e₁, em]; exact hHU)
    (by show blockEnd w (x₁.regs addPa) U ≤ F + 1; rw [e₁]; omega)
    (by show Holds w x₁.mem (x₁.regs addPb) V; rw [e₂, em]; exact hHV)
    (by show blockEnd w (x₁.regs addPb) V ≤ F + 1; rw [e₂]; omega)
    (by unfold NatAdd.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨-, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
  have hylo : blockEnd w (F + 1) (U + V) ≤ y.regs addFrontier := hlo
  have hyhi : y.regs addFrontier ≤ F + 1 + NatAdd.alloc (digitLen w U) (digitLen w V) := hhi
  unfold NatAdd.alloc at hyhi
  wram_exec
  refine ⟨⟨by simpa only [Data.set_mem] using hH, ?_⟩, by wram_simp; omega, fun a ha => ?_,
    fun j hj hjf => ?_⟩
  · wram_simp; exact hylo
  · simp only [Data.set_mem]
    rw [hmem a ha, em]
  · wram_simp
    rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-! ### The two cases -/

/-- The case `z ≥ 0` or `r = 0`: the remainder `r` with the sign `0` at the frontier `F`, and the
magnitude `q` of the quotient after it, leaving its sign cell to `finish`. -/
def plain : Code .standard 45 := ram[
  resr ← frontier; *resr ← zero; ⟪copyNat rr⟫; resq ← frontier; ⟪copyNat qq⟫ ]

/-- **The plain case.** For the blocks of `R` at the address in `rr` and `Q` at the address in
`qq`, below the frontier `F`, `plain` writes the integer `R` at `F` (`resr`), then the magnitude
block of `Q` at `P + 1` for the address `P` in `resq`, ending at the frontier, which is at most
`F + ℓ_R + ℓ_Q + 4`. Memory below `F` and the registers `≥ 27` other than the frontier, `resr` and
`resq` are unchanged. -/
theorem plain_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {R Q pR pQ F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hrr : x.regs rr = pR) (hqq : x.regs qq = pQ)
    (hR : NatAt w x.mem pR R F) (hQ : NatAt w x.mem pQ Q F)
    (hfit : Fits w (F + digitLen w R + digitLen w Q + 4)) :
    ∃ y, ExecWithin w plain x y
        (NatCopy.time (digitLen w R) + NatCopy.time (digitLen w Q) + 11) ∧
      y.regs resr = F ∧ IntAt w y.mem F (R : ℤ) (y.regs resq) ∧
      NatAt w y.mem (y.regs resq + 1) Q (y.regs frontier) ∧
      y.regs frontier ≤ F + digitLen w R + digitLen w Q + 4 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 45, 27 ≤ j.val → j ≠ frontier → j ≠ resr → j ≠ resq →
        y.regs j = x.regs j := by
  have hF0 : Fits w F := hfit.of_le (by omega)
  unfold plain
  wram_exec [hF, hzero]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁F : x₁.mem F = 0 := by subst hx₁; wram_simp
  have hx₁m : ∀ a, a ≠ F → x₁.mem a = x.mem a := by
    intro a ha; subst hx₁; wram_simp
  have hx₁j (j : Fin 45) (hj : j ≠ resr) : x₁.regs j = x.regs j := by
    subst hx₁; wram_simp
  have hx₁r : x₁.regs resr = F := by subst hx₁; wram_simp [hF]
  wram_call (copyNat_exec hw x₁ (src := rr) (by decide) (N := R) (pN := pR) (F := F)
    (by rw [hx₁j beta (by decide)]; exact hbeta) (by rw [hx₁j frontier (by decide)]; exact hF)
    (by rw [hx₁j one (by decide)]; exact hone) (by rw [hx₁j rr (by decide)]; exact hrr)
    (hR.mono_mem fun a ha => hx₁m a (by omega)) (hfit.of_le (by omega)))
    with y₁ ⟨hN₁, hy₁f, hy₁m, hy₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, y₁.regs frontier = F₁ := ⟨_, rfl⟩
  rw [hF₁] at hN₁ hy₁f
  have hE₁ := hN₁.2
  unfold blockEnd at hE₁
  wram_exec [hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hx₂j (j : Fin 45) (hj : j ≠ resq) : x₂.regs j = y₁.regs j := by
    subst hx₂; wram_simp
  have hx₂q : x₂.regs resq = F₁ := by subst hx₂; wram_simp [hF₁]
  wram_call (copyNat_exec hw x₂ (src := qq) (by decide) (N := Q) (pN := pQ) (F := F₁)
    (by rw [hx₂j beta (by decide), hy₁j beta (by decide) (by decide), hx₁j beta (by decide)]
        exact hbeta)
    (by rw [hx₂j frontier (by decide)]; exact hF₁)
    (by rw [hx₂j one (by decide), hy₁j one (by decide) (by decide), hx₁j one (by decide)]
        exact hone)
    (by rw [hx₂j qq (by decide), hy₁j qq (by decide) (by decide), hx₁j qq (by decide)]
        exact hqq)
    ((hQ.mono_mem fun a ha => by rw [hx₂m, hy₁m a (by omega), hx₁m a (by omega)]).mono
      (by omega))
    (hfit.of_le (by omega)))
    with y ⟨hN₂, hyf, hym, hyj⟩
  have hyq : y.regs resq = F₁ := by rw [hyj resq (by decide) (by decide), hx₂q]
  refine ⟨by unfold NatCopy.time; omega, ?_, ?_, by rw [hyq]; exact hN₂, by omega,
    fun a ha => ?_, fun j hj hjf hjr hjq => ?_⟩
  · rw [hyj resr (by decide) (by decide), hx₂j resr (by decide),
      hy₁j resr (by decide) (by decide), hx₁r]
  · rw [hyq]
    refine IntAt.of_natAt ?_ (Int.natAbs_natCast R) ?_
    · rw [hym F (by omega), hx₂m, hy₁m F (by omega), hx₁F, natCast_signCell]
    · exact hN₁.mono_mem fun a ha => by rw [hym a (by omega), hx₂m]
  · rw [hym a (by omega), hx₂m, hy₁m a (by omega), hx₁m a (by omega)]
  · rw [hyj j hj hjf, hx₂j j hjq, hy₁j j hj hjf, hx₁j j hjr]

/-- The case `z < 0` and `r > 0`: the block `[1, 1]` of `1` at the frontier `F`, then the remainder
`B - r` with the sign `0` at `F + 2`, and the magnitude `q + 1` of the quotient after it, leaving
its sign cell to `finish`. -/
def adjust : Code .standard 45 := ram[
  pone ← frontier; *pone ← one; t ← pone + one; *t ← one; frontier ← t + one;
  resr ← frontier; *resr ← zero; ⟪subNat⟫; resq ← frontier; ⟪addNat⟫ ]

/-- **The adjusted case.** For `R ≤ B` and the blocks of `B` at the address in `qb`, `R` at the
address in `rr` and `Q` at the address in `qq`, below the frontier `F`, `adjust` writes the block
of `1` at `F`, the integer `B - R` at `F + 2` (`resr`), then the magnitude block of `Q + 1` at
`P + 1` for the address `P` in `resq`, ending at the frontier, which is at most
`F + ℓ_B + max ℓ_Q 1 + 7`. Memory below `F` and the registers `≥ 27` other than the frontier,
`resr`, `resq`, `pone` and `t` are unchanged. -/
theorem adjust_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {B R Q pB pR pQ F : ℕ} (hRB : R ≤ B)
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hqb : x.regs qb = pB) (hrr : x.regs rr = pR)
    (hqq : x.regs qq = pQ) (hB : NatAt w x.mem pB B F) (hR : NatAt w x.mem pR R F)
    (hQ : NatAt w x.mem pQ Q F)
    (hfit : Fits w (F + digitLen w B + max (digitLen w Q) 1 + 7)) :
    ∃ y, ExecWithin w adjust x y
        (NatSub.time (digitLen w B) (digitLen w R) + NatAdd.time (digitLen w Q) 1 + 18) ∧
      y.regs resr = F + 2 ∧ IntAt w y.mem (F + 2) ((B - R : ℕ) : ℤ) (y.regs resq) ∧
      NatAt w y.mem (y.regs resq + 1) (Q + 1) (y.regs frontier) ∧
      y.regs frontier ≤ F + digitLen w B + max (digitLen w Q) 1 + 7 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 45, 27 ≤ j.val → j ≠ frontier → j ≠ resr → j ≠ resq → j ≠ pone → j ≠ t →
        y.regs j = x.regs j := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hF2 : Fits w (F + 2) := hfit.of_le (by omega)
  have hl1 := NatAddBit.digitLen_one hw
  unfold adjust
  wram_exec [hF, hone, hzero]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁F : x₁.mem F = 1 := by subst hx₁; wram_simp
  have hx₁F1 : x₁.mem (F + 1) = 1 := by subst hx₁; wram_simp
  have hx₁F2 : x₁.mem (F + 2) = 0 := by subst hx₁; wram_simp
  have hx₁m : ∀ a < F, x₁.mem a = x.mem a := by
    intro a ha; subst hx₁; wram_simp
  have hx₁j (j : Fin 45) (hjf : j ≠ frontier) (hjr : j ≠ resr) (hjp : j ≠ pone) (hjt : j ≠ t) :
      x₁.regs j = x.regs j := by
    subst hx₁; wram_simp
  have hx₁f : x₁.regs frontier = F + 2 := by subst hx₁; wram_simp [hF, hone]
  have hx₁r : x₁.regs resr = F + 2 := by subst hx₁; wram_simp [hF, hone]
  have hx₁p : x₁.regs pone = F := by subst hx₁; wram_simp [hF]
  wram_call (subNat_exec hw x₁ (U := B) (V := R) (pU := pB) (pV := pR) (F := F + 2) hRB
    (by rw [hx₁j beta (by decide) (by decide) (by decide) (by decide)]; exact hbeta) hx₁f
    (by rw [hx₁j one (by decide) (by decide) (by decide) (by decide)]; exact hone)
    (by rw [hx₁j qb (by decide) (by decide) (by decide) (by decide)]; exact hqb)
    (by rw [hx₁j rr (by decide) (by decide) (by decide) (by decide)]; exact hrr)
    ((hB.mono_mem fun a ha => hx₁m a ha).mono (by omega))
    ((hR.mono_mem fun a ha => hx₁m a ha).mono (by omega)) (hfit.of_le (by omega)))
    with y₁ ⟨hN₁, hy₁f, hy₁m, hy₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, y₁.regs frontier = F₁ := ⟨_, rfl⟩
  rw [hF₁] at hN₁ hy₁f
  have hE₁ := hN₁.2
  unfold blockEnd at hE₁
  wram_exec [hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hx₂j (j : Fin 45) (hj : j ≠ resq) : x₂.regs j = y₁.regs j := by
    subst hx₂; wram_simp
  have hx₂q : x₂.regs resq = F₁ := by subst hx₂; wram_simp [hF₁]
  have hone_blk : NatAt w x₂.mem F 1 F₁ := by
    refine ⟨NatAddBit.holds_one hw ?_ ?_, by unfold blockEnd; omega⟩
    · rw [hx₂m, hy₁m F (by omega), hx₁F]
    · rw [hx₂m, hy₁m (F + 1) (by omega), hx₁F1]
  wram_call (addNat_exec hw x₂ (U := Q) (V := 1) (pU := pQ) (pV := F) (F := F₁)
    (by rw [hx₂j beta (by decide), hy₁j beta (by decide) (by decide),
          hx₁j beta (by decide) (by decide) (by decide) (by decide)]
        exact hbeta)
    (by rw [hx₂j frontier (by decide)]; exact hF₁)
    (by rw [hx₂j one (by decide), hy₁j one (by decide) (by decide),
          hx₁j one (by decide) (by decide) (by decide) (by decide)]
        exact hone)
    (by rw [hx₂j qq (by decide), hy₁j qq (by decide) (by decide),
          hx₁j qq (by decide) (by decide) (by decide) (by decide)]
        exact hqq)
    (by rw [hx₂j pone (by decide), hy₁j pone (by decide) (by decide), hx₁p])
    ((hQ.mono_mem fun a ha => by rw [hx₂m, hy₁m a (by omega), hx₁m a ha]).mono (by omega))
    hone_blk (by rw [hl1]; exact hfit.of_le (by omega)))
    with y ⟨hN₂, hyf, hym, hyj⟩
  rw [hl1] at hyf
  have hyq : y.regs resq = F₁ := by rw [hyj resq (by decide) (by decide), hx₂q]
  refine ⟨by rw [hl1]; omega, ?_, ?_, by rw [hyq]; exact hN₂, by omega, fun a ha => ?_,
    fun j hj hjf hjr hjq hjp hjt => ?_⟩
  · rw [hyj resr (by decide) (by decide), hx₂j resr (by decide),
      hy₁j resr (by decide) (by decide), hx₁r]
  · rw [hyq]
    refine IntAt.of_natAt ?_ (Int.natAbs_natCast (B - R)) ?_
    · rw [hym (F + 2) (by omega), hx₂m, hy₁m (F + 2) (by omega), hx₁F2, natCast_signCell]
    · exact hN₁.mono_mem fun a ha => by rw [hym a (by omega), hx₂m]
  · rw [hym a (by omega), hx₂m, hy₁m a (by omega), hx₁m a ha]
  · rw [hyj j hj hjf, hx₂j j hjq, hy₁j j hj hjf, hx₁j j hjf hjr hjp hjt]

/-! ### The sign of the quotient -/

/-- Write the sign of the quotient at `resq`: `min(ℓ, 1) - (1 - |s - s'|)`, for the digit count
`ℓ` of its magnitude, read from the cell after `resq`, and the signs `s` of `z` and `s'` of `d`
in `sa` and `sb`. -/
def finish : Code .standard 45 := ram[
  t ← resq + one; t ← *t; u ← t - one; u ← t - u;
  v ← sa - sb; t ← sb - sa; v ← v + t; t ← one - v; u ← u - t; *resq ← u ]

/-- **The sign of the quotient.** With `P` in `resq`, the digit count `ℓ` in the cell `P + 1` and
the signs `s, s' ≤ 1` in `sa` and `sb`, `finish` writes `ℓ - (ℓ - 1) - (1 - (s - s' + (s' - s)))`
into the cell `P`, within `10` instructions, and changes no register but `t`, `u` and `v`. -/
theorem finish_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {P ℓ s s' : ℕ} (hs : s ≤ 1)
    (hs' : s' ≤ 1) (hone : x.regs one = 1) (hresq : x.regs resq = P) (hsa : x.regs sa = s)
    (hsb : x.regs sb = s') (hlen : x.mem (P + 1) = ℓ) (hP : Fits w (P + 1))
    (hℓ : Fits w ℓ) :
    ∃ y, ExecWithin w finish x y 10 ∧
      y.mem = Function.update x.mem P (ℓ - (ℓ - 1) - (1 - (s - s' + (s' - s)))) ∧
      ∀ j : Fin 45, j ≠ t → j ≠ u → j ≠ v → y.regs j = x.regs j := by
  have h1 : Fits w 1 := fits_one (by omega)
  unfold finish
  wram_exec [hresq, hone, hlen, hsa, hsb]
  refine ⟨?_, fun j hjt hju hjv => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
  · wram_simp

/-! ### Choosing the case -/

/-- Compute the adjustment flag `min(ℓ_r, 1) - (1 - s)`, which is `1` exactly when `z < 0` and the
natural remainder `r` (digit count `ℓ_r`, read from its block) is nonzero, run `plain` or `adjust`
accordingly, and write the sign of the quotient with `finish`. -/
def tail : Code .standard 45 := ram[
  t ← *rr; u ← t - one; u ← t - u; v ← one - sa; u ← u - v;
  if u = zero then [ ⟪plain⟫ ] else [ ⟪adjust⟫ ];
  ⟪finish⟫ ]

/-- The instruction bound of `tail`, for the digit counts `lb` of `|d|` and `lq` of the natural
quotient. -/
def tailTime (lb lq : ℕ) : ℕ := 44 * lb + 20 * lq + 100

/-- The cells `tail` allocates, for the digit counts `lb` of `|d|` and `lq` of the natural
quotient. -/
def tailAlloc (lb lq : ℕ) : ℕ := lb + lq + 8

/-- **The integer quotient and remainder from the natural ones.** For signs `s, s' ≤ 1` in `sa` and
`sb`, and the blocks of `B`, `r < B` and `q` at the addresses in `qb`, `rr` and `qq`, below the
frontier `F`, `tail` writes the integer `R'` at the address in `resr` and the integer
`signed |s - s'| Q'` at the address in `resq`, in this order in `[F, frontier)`, where
`R' = B - r`, `Q' = q + 1` if `s = 1` and `r ≠ 0`, and `R' = r`, `Q' = q` otherwise. Memory below
`F` and the registers `≥ 27` other than the frontier, `resr`, `resq`, `pone`, `t`, `u`, `v` are
unchanged. -/
theorem tail_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {s s' B r q pB pR pQ F : ℕ}
    (hs : s ≤ 1) (hs' : s' ≤ 1) (hrB : r < B)
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hsa : x.regs sa = s) (hsb : x.regs sb = s')
    (hqb : x.regs qb = pB) (hrr : x.regs rr = pR) (hqq : x.regs qq = pQ)
    (hB : NatAt w x.mem pB B F) (hR : NatAt w x.mem pR r F) (hQ : NatAt w x.mem pQ q F)
    (hfit : Fits w (F + tailAlloc (digitLen w B) (digitLen w q))) :
    ∃ y, ExecWithin w tail x y (tailTime (digitLen w B) (digitLen w q)) ∧
      F ≤ y.regs resr ∧
      IntAt w y.mem (y.regs resr) ((if s = 1 ∧ r ≠ 0 then B - r else r : ℕ) : ℤ)
        (y.regs resq) ∧
      IntAt w y.mem (y.regs resq)
        (signed (s - s' + (s' - s)) (if s = 1 ∧ r ≠ 0 then q + 1 else q)) (y.regs frontier) ∧
      y.regs frontier ≤ F + tailAlloc (digitLen w B) (digitLen w q) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 45, 27 ≤ j.val → j ≠ frontier → j ≠ resr → j ≠ resq → j ≠ pone → j ≠ t →
        j ≠ u → j ≠ v → y.regs j = x.regs j := by
  have hlr : x.mem pR = digitLen w r := hR.1.1
  have hlrB : digitLen w r ≤ digitLen w B := digitLen_mono hrB.le
  have h1 : Fits w 1 := fits_one (by omega)
  unfold tailAlloc at hfit ⊢
  unfold tailTime
  have hlrF : Fits w (digitLen w r) := hfit.of_le (by omega)
  have hσ : s - s' + (s' - s) ≤ 1 := by omega
  unfold tail
  by_cases hadj : s = 1 ∧ r ≠ 0
  · -- `z < 0` and `r ≠ 0`: the adjusted case.
    obtain ⟨hs1, hr0⟩ := hadj
    have hlr0 : digitLen w r ≠ 0 := by rw [ne_eq, digitLen_eq_zero_iff hw]; exact hr0
    rw [ite_eq_left (show s = 1 ∧ r ≠ 0 from ⟨hs1, hr0⟩),
      ite_eq_left (show s = 1 ∧ r ≠ 0 from ⟨hs1, hr0⟩)]
    wram_exec [hrr, hlr, hone, hsa, hzero]
    refine WP.name fun x₁ hx₁ => ?_
    have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
    have hx₁j (j : Fin 45) (hjt : j ≠ t) (hju : j ≠ u) (hjv : j ≠ v) :
        x₁.regs j = x.regs j := by
      subst hx₁; wram_simp
    wram_call (adjust_exec hw x₁ (B := B) (R := r) (Q := q) (pB := pB) (pR := pR) (pQ := pQ)
      (F := F) hrB.le (by rw [hx₁j beta (by decide) (by decide) (by decide)]; exact hbeta)
      (by rw [hx₁j frontier (by decide) (by decide) (by decide)]; exact hF)
      (by rw [hx₁j one (by decide) (by decide) (by decide)]; exact hone)
      (by rw [hx₁j zero (by decide) (by decide) (by decide)]; exact hzero)
      (by rw [hx₁j qb (by decide) (by decide) (by decide)]; exact hqb)
      (by rw [hx₁j rr (by decide) (by decide) (by decide)]; exact hrr)
      (by rw [hx₁j qq (by decide) (by decide) (by decide)]; exact hqq)
      (by rw [hx₁m]; exact hB) (by rw [hx₁m]; exact hR) (by rw [hx₁m]; exact hQ)
      (hfit.of_le (by omega)))
      with y₁ ⟨hy₁r, hI₁, hN₁, hy₁f, hy₁m, hy₁j⟩
    obtain ⟨P, hP⟩ : ∃ P, y₁.regs resq = P := ⟨_, rfl⟩
    rw [hP] at hI₁ hN₁
    have hPF : P + 1 < y₁.regs frontier := by have := hN₁.lt; omega
    have hℓF : digitLen w (q + 1) ≤ y₁.regs frontier := by
      have := hN₁.2; unfold blockEnd at this; omega
    wram_call (finish_exec hw y₁ (P := P) (ℓ := digitLen w (q + 1)) (s := s) (s' := s') hs hs'
      (by rw [hy₁j one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx₁j one (by decide) (by decide) (by decide)]
          exact hone)
      hP
      (by rw [hy₁j sa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx₁j sa (by decide) (by decide) (by decide)]
          exact hsa)
      (by rw [hy₁j sb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx₁j sb (by decide) (by decide) (by decide)]
          exact hsb)
      hN₁.1.1 (hfit.of_le (by omega)) (hfit.of_le (by omega)))
      with y ⟨hym, hyj⟩
    have hyr : y.regs resr = F + 2 := by
      rw [hyj resr (by decide) (by decide) (by decide), hy₁r]
    have hyq : y.regs resq = P := by rw [hyj resq (by decide) (by decide) (by decide), hP]
    have hyf : y.regs frontier = y₁.regs frontier :=
      hyj frontier (by decide) (by decide) (by decide)
    refine ⟨by unfold NatSub.time NatAdd.time; omega, by rw [hyr]; omega, ?_, ?_, by omega,
      fun a ha => ?_, fun j hj hjf hjr hjq hjp hjt hju hjv => ?_⟩
    · rw [hyr, hyq]
      exact hI₁.mono_mem fun a ha => by
        rw [hym, Function.update_of_ne (by omega)]
    · rw [hyq, hyf]
      refine IntAt.of_natAt ?_ (natAbs_signed _ _) ?_
      · rw [hym, Function.update_self, signed_signCell_eq hw hσ rfl]
      · rw [hym]
        exact NatAt.update_of_lt hN₁ (by omega)
    · rw [hym, Function.update_of_ne (by have := hI₁.lt; omega), hy₁m a ha, hx₁m]
    · rw [hyj j hjt hju hjv, hy₁j j hj hjf hjr hjq hjp hjt, hx₁j j hjt hju hjv]
  · -- `z ≥ 0` or `r = 0`: the plain case.
    have hc : s = 0 ∨ digitLen w r = 0 := by
      rcases Nat.lt_or_ge s 1 with h | h
      · left; omega
      · right
        rw [digitLen_eq_zero_iff hw]
        by_contra hr0
        exact hadj ⟨by omega, hr0⟩
    rw [ite_eq_right hadj, ite_eq_right hadj]
    wram_exec [hrr, hlr, hone, hsa, hzero]
    refine WP.name fun x₁ hx₁ => ?_
    have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
    have hx₁j (j : Fin 45) (hjt : j ≠ t) (hju : j ≠ u) (hjv : j ≠ v) :
        x₁.regs j = x.regs j := by
      subst hx₁; wram_simp
    have hqF : Fits w (F + digitLen w r + digitLen w q + 4) := hfit.of_le (by omega)
    wram_call (plain_exec hw x₁ (R := r) (Q := q) (pR := pR) (pQ := pQ) (F := F)
      (by rw [hx₁j beta (by decide) (by decide) (by decide)]; exact hbeta)
      (by rw [hx₁j frontier (by decide) (by decide) (by decide)]; exact hF)
      (by rw [hx₁j one (by decide) (by decide) (by decide)]; exact hone)
      (by rw [hx₁j zero (by decide) (by decide) (by decide)]; exact hzero)
      (by rw [hx₁j rr (by decide) (by decide) (by decide)]; exact hrr)
      (by rw [hx₁j qq (by decide) (by decide) (by decide)]; exact hqq)
      (by rw [hx₁m]; exact hR) (by rw [hx₁m]; exact hQ) hqF)
      with y₁ ⟨hy₁r, hI₁, hN₁, hy₁f, hy₁m, hy₁j⟩
    obtain ⟨P, hP⟩ : ∃ P, y₁.regs resq = P := ⟨_, rfl⟩
    rw [hP] at hI₁ hN₁
    have hPF : P + 1 < y₁.regs frontier := by have := hN₁.lt; omega
    have hℓF : digitLen w q ≤ y₁.regs frontier := by
      have := hN₁.2; unfold blockEnd at this; omega
    wram_call (finish_exec hw y₁ (P := P) (ℓ := digitLen w q) (s := s) (s' := s') hs hs'
      (by rw [hy₁j one (by decide) (by decide) (by decide) (by decide),
            hx₁j one (by decide) (by decide) (by decide)]
          exact hone)
      hP
      (by rw [hy₁j sa (by decide) (by decide) (by decide) (by decide),
            hx₁j sa (by decide) (by decide) (by decide)]
          exact hsa)
      (by rw [hy₁j sb (by decide) (by decide) (by decide) (by decide),
            hx₁j sb (by decide) (by decide) (by decide)]
          exact hsb)
      hN₁.1.1 (hfit.of_le (by omega)) (hfit.of_le (by omega)))
      with y ⟨hym, hyj⟩
    have hyr : y.regs resr = F := by
      rw [hyj resr (by decide) (by decide) (by decide), hy₁r]
    have hyq : y.regs resq = P := by rw [hyj resq (by decide) (by decide) (by decide), hP]
    have hyf : y.regs frontier = y₁.regs frontier :=
      hyj frontier (by decide) (by decide) (by decide)
    refine ⟨by unfold NatCopy.time; omega, by rw [hyr], ?_, ?_, by omega,
      fun a ha => ?_, fun j hj hjf hjr hjq hjp hjt hju hjv => ?_⟩
    · rw [hyr, hyq]
      exact hI₁.mono_mem fun a ha => by
        rw [hym, Function.update_of_ne (by omega)]
    · rw [hyq, hyf]
      refine IntAt.of_natAt ?_ (natAbs_signed _ _) ?_
      · rw [hym, Function.update_self, signed_signCell_eq hw hσ rfl]
      · rw [hym]
        exact NatAt.update_of_lt hN₁ (by omega)
    · rw [hym, Function.update_of_ne (by have := hI₁.lt; omega), hy₁m a ha, hx₁m]
    · rw [hyj j hjt hju hjv, hy₁j j hj hjf hjr hjq, hx₁j j hjt hju hjv]

/-! ### The division -/

/-- Load the signs of `z` and `d`, divide the magnitudes `|z|` and `|d|` with `NatDivMod` at the
frontier, and run `tail` on the natural remainder and quotient. -/
def program : Code .standard 45 := ram[
  one ← #1; zero ← #0; sa ← *pa; sb ← *pb; qb ← pb + one;
  divPa ← pa + one; divPb ← qb; divBeta ← beta; divHalf ← half; divFrontier ← frontier;
  ⟪NatDivMod.program.rename (natBank (by norm_num))⟫;
  rr ← divResr; qq ← divResq; frontier ← divFrontier;
  ⟪tail⟫ ]

/-- The instruction bound, for `nbits = Nat.log 2 |z| + 1` and the digit counts `la` and `lb` of
`|z|` and `|d|`. -/
def time (nbits la lb : ℕ) : ℕ := nbits * (70 * (la + lb) + 160) + 50 * (la + lb) + 160

/-- The cells allocated at the frontier, for `nbits = Nat.log 2 |z| + 1` and the digit counts
`la` and `lb` of `|z|` and `|d|`. -/
def alloc (nbits la lb : ℕ) : ℕ := nbits * (la + 2 * lb + 6) + la + lb + 10

/-- **Euclidean division.** For `w ≥ 2`, integers `z` at `pa` and `d ≠ 0` at `pb` below the
frontier `f`, the radix in `beta`, the half width `w / 2` in `half`, and the largest address
`f + alloc (log₂ |z| + 1) ℓ_z ℓ_d` fitting a word, the program writes the remainder `z % d` and
the quotient `z / d` (`Int.emod`, `Int.ediv`: `0 ≤ z % d < |d|` and `z = d (z / d) + z % d`) as
fresh integers at the addresses in `resr` and `resq`, in this order in `[f, frontier)`, within
`time (log₂ |z| + 1) ℓ_z ℓ_d` instructions, where `ℓ_z` and `ℓ_d` are the digit counts of `|z|`
and `|d|`. Memory below `f` and the registers `beta`, `half`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {z d : ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : IntAt w x.mem (x.regs pa) z f) (hpb : IntAt w x.mem (x.regs pb) d f) (hd : d ≠ 0)
    (hfit : Fits w (f + alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w d.natAbs))) :
    ∃ y, ExecWithin w program x y
        (time (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs) (digitLen w d.natAbs)) ∧
      f ≤ y.regs resr ∧ IntAt w y.mem (y.regs resr) (z % d) (y.regs resq) ∧
      IntAt w y.mem (y.regs resq) (z / d) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
        (digitLen w d.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hs₁, hN₁⟩ := hpa
  obtain ⟨hs₂, hN₂⟩ := hpb
  obtain ⟨s, hsd⟩ : ∃ s, (if z < 0 then 1 else 0) = s := ⟨_, rfl⟩
  obtain ⟨s', hs'd⟩ : ∃ s, (if d < 0 then 1 else 0) = s := ⟨_, rfl⟩
  rw [hsd] at hs₁
  rw [hs'd] at hs₂
  have hs1 : s ≤ 1 := signCell_le_one hsd
  have hs'1 : s' ≤ 1 := signCell_le_one hs'd
  obtain ⟨hdiv, hmod⟩ := ediv_emod_natAbs hd hsd hs'd
  have hB0 : 0 < d.natAbs := Int.natAbs_pos.2 hd
  have hE₁ := hN₁.2
  have hE₂ := hN₂.2
  unfold blockEnd at hE₁ hE₂
  have hqA : digitLen w (z.natAbs / d.natAbs) ≤ digitLen w z.natAbs :=
    NatDivMod.digitLen_div_le w _ _
  have hrB : z.natAbs % d.natAbs < d.natAbs := Nat.mod_lt _ hB0
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have hfA : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfB : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, hpB, hs₁, hs₂]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs divPa = pA + 1 := by subst hx₁; wram_simp [hpA]
  have e₂ : x₁.regs divPb = pB + 1 := by subst hx₁; wram_simp [hpB]
  have e₃ : x₁.regs divBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs divHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs divFrontier = f := by subst hx₁; wram_simp [hf]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have g_one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have g_zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have g_sa : x₁.regs sa = s := by subst hx₁; wram_simp [hpA, hs₁]
  have g_sb : x₁.regs sb = s' := by subst hx₁; wram_simp [hpB, hs₂]
  have g_qb : x₁.regs qb = pB + 1 := by subst hx₁; wram_simp [hpB]
  have g_beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_pa : x₁.regs pa = pA := by subst hx₁; wram_simp [hpA]
  have g_pb : x₁.regs pb = pB := by subst hx₁; wram_simp [hpB]
  wram_call (NatDivMod.exec hw (x₁.comap (natBank (k := 27) (n := 45) (by norm_num)))
    (A := z.natAbs) (B := d.natAbs) (f := f) e₃ e₄ e₅
    (by show Holds w x₁.mem (x₁.regs divPa) _; rw [e₁, em]; exact hN₁.1)
    (by show blockEnd w (x₁.regs divPa) _ ≤ f; rw [e₁]; exact hN₁.2)
    (by show Holds w x₁.mem (x₁.regs divPb) _; rw [e₂, em]; exact hN₂.1)
    (by show blockEnd w (x₁.regs divPb) _ ≤ f; rw [e₂]; exact hN₂.2) hB0
    (by unfold NatDivMod.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hfr, hrH, hrq, hqH, hqF, hF₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hfr' : f ≤ y₁.regs divResr := hfr
  have hrH' : Holds w y₁.mem (y₁.regs divResr) (z.natAbs % d.natAbs) := hrH
  have hrq' : blockEnd w (y₁.regs divResr) (z.natAbs % d.natAbs) ≤ y₁.regs divResq := hrq
  have hqH' : Holds w y₁.mem (y₁.regs divResq) (z.natAbs / d.natAbs) := hqH
  have hqF' : blockEnd w (y₁.regs divResq) (z.natAbs / d.natAbs) ≤ y₁.regs divFrontier := hqF
  have hF₁' : y₁.regs divFrontier ≤ f + NatDivMod.alloc (Nat.log 2 z.natAbs + 1)
      (digitLen w z.natAbs) (digitLen w d.natAbs) := hF₁
  obtain ⟨R₀, hR₀⟩ : ∃ p, y₁.regs divResr = p := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀⟩ : ∃ p, y₁.regs divResq = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ p, y₁.regs divFrontier = p := ⟨_, rfl⟩
  rw [hR₀] at hfr' hrH' hrq'
  rw [hQ₀] at hrq' hqH' hqF'
  rw [hF₁e] at hqF' hF₁'
  unfold NatDivMod.alloc at hF₁'
  have hEr := hrq'
  have hEq := hqF'
  unfold blockEnd at hEr hEq
  have k_one : y₁.regs one = 1 := by rw [hout₁ one (natBank_ne _ (by decide)), g_one]
  have k_zero : y₁.regs zero = 0 := by rw [hout₁ zero (natBank_ne _ (by decide)), g_zero]
  have k_sa : y₁.regs sa = s := by rw [hout₁ sa (natBank_ne _ (by decide)), g_sa]
  have k_sb : y₁.regs sb = s' := by rw [hout₁ sb (natBank_ne _ (by decide)), g_sb]
  have k_qb : y₁.regs qb = pB + 1 := by rw [hout₁ qb (natBank_ne _ (by decide)), g_qb]
  have k_beta : y₁.regs beta = radix w := by
    rw [hout₁ beta (natBank_ne _ (by decide)), g_beta]
  have k_half : y₁.regs half = w / 2 := by rw [hout₁ half (natBank_ne _ (by decide)), g_half]
  have k_pa : y₁.regs pa = pA := by rw [hout₁ pa (natBank_ne _ (by decide)), g_pa]
  have k_pb : y₁.regs pb = pB := by rw [hout₁ pb (natBank_ne _ (by decide)), g_pb]
  wram_exec [hR₀, hQ₀, hF₁e]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂m : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hx₂j (j : Fin 45) (hjr : j ≠ rr) (hjq : j ≠ qq) (hjf : j ≠ frontier) :
      x₂.regs j = y₁.regs j := by
    subst hx₂; wram_simp
  have hx₂rr : x₂.regs rr = R₀ := by subst hx₂; wram_simp [hR₀]
  have hx₂qq : x₂.regs qq = Q₀ := by subst hx₂; wram_simp [hQ₀]
  have hx₂f : x₂.regs frontier = F₁ := by subst hx₂; wram_simp [hF₁e]
  have hmemx₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [hx₂m, hmem₁ a ha, em]
  wram_call (tail_exec hw x₂ (s := s) (s' := s') (B := d.natAbs) (r := z.natAbs % d.natAbs)
    (q := z.natAbs / d.natAbs) (pB := pB + 1) (pR := R₀) (pQ := Q₀) (F := F₁) hs1 hs'1 hrB
    (by rw [hx₂j beta (by decide) (by decide) (by decide), k_beta]) hx₂f
    (by rw [hx₂j one (by decide) (by decide) (by decide), k_one])
    (by rw [hx₂j zero (by decide) (by decide) (by decide), k_zero])
    (by rw [hx₂j sa (by decide) (by decide) (by decide), k_sa])
    (by rw [hx₂j sb (by decide) (by decide) (by decide), k_sb])
    (by rw [hx₂j qb (by decide) (by decide) (by decide), k_qb]) hx₂rr hx₂qq
    ((hN₂.mono_mem fun a ha => hmemx₂ a ha).mono (by omega))
    ⟨by rw [hx₂m]; exact hrH', by omega⟩ ⟨by rw [hx₂m]; exact hqH', hqF'⟩
    (by unfold tailAlloc; exact hfit.of_le (by omega)))
    with y ⟨hyr, hIr, hIq, hyF, hymem, hyj⟩
  rw [← hmod] at hIr
  rw [← hdiv] at hIq
  unfold tailAlloc at hyF
  have hyreg (j : Fin 45) (hj : 27 ≤ j.val) (hjf : j ≠ frontier) (hjr : j ≠ resr)
      (hjq : j ≠ resq) (hjp : j ≠ pone) (hjt : j ≠ t) (hju : j ≠ u) (hjv : j ≠ v)
      (hjrr : j ≠ rr) (hjqq : j ≠ qq) : y.regs j = y₁.regs j := by
    rw [hyj j hj hjf hjr hjq hjp hjt hju hjv, hx₂j j hjrr hjqq hjf]
  refine ⟨by unfold tailTime NatDivMod.time; omega, by omega, hIr, hIq, by omega,
    fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hymem a (by omega), hmemx₂ a ha]
  · rw [hyreg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), k_beta]
  · rw [hyreg half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), k_half]
  · rw [hyreg pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), k_pa]
  · rw [hyreg pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), k_pb]

/-- **Euclidean division on renamed registers.** `IntDiv.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 45 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z d : ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpa : IntAt w x.mem (x.regs (g pa)) z f)
    (hpb : IntAt w x.mem (x.regs (g pb)) d f) (hd : d ≠ 0)
    (hfit : Fits w (f + alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w d.natAbs))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs) (digitLen w d.natAbs)) ∧
      f ≤ y.regs (g resr) ∧ IntAt w y.mem (y.regs (g resr)) (z % d) (y.regs (g resq)) ∧
      IntAt w y.mem (y.regs (g resq)) (z / d) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
        (digitLen w d.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpb hd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IntDiv

/-! ### Exact division -/

namespace IntDivExact

/-- **Exact division.** `IntDiv.exec` when `d ∣ z`: the program writes the exact quotient `z / d`,
with `z / d * d = z`, as a fresh integer at the address in `IntDiv.resq`, and the remainder `0`
at the address in `IntDiv.resr` before it, in `[f, frontier)`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 45) {z d : ℤ} {f : ℕ}
    (hbeta : x.regs IntDiv.beta = radix w) (hhalf : x.regs IntDiv.half = w / 2)
    (hf : x.regs IntDiv.frontier = f) (hpa : IntAt w x.mem (x.regs IntDiv.pa) z f)
    (hpb : IntAt w x.mem (x.regs IntDiv.pb) d f) (hd : d ≠ 0) (hdz : d ∣ z)
    (hfit : Fits w (f + IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w d.natAbs))) :
    ∃ y, ExecWithin w IntDiv.program x y
        (IntDiv.time (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs) (digitLen w d.natAbs)) ∧
      f ≤ y.regs IntDiv.resq ∧
      IntAt w y.mem (y.regs IntDiv.resq) (z / d) (y.regs IntDiv.frontier) ∧ z / d * d = z ∧
      f ≤ y.regs IntDiv.resr ∧ IntAt w y.mem (y.regs IntDiv.resr) 0 (y.regs IntDiv.resq) ∧
      y.regs IntDiv.frontier ≤ f + IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
        (digitLen w d.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs IntDiv.beta = radix w ∧ y.regs IntDiv.half = w / 2 ∧
      y.regs IntDiv.pa = x.regs IntDiv.pa ∧ y.regs IntDiv.pb = x.regs IntDiv.pb := by
  obtain ⟨y, hy, hr, hR, hQ, hF, hmem, hβ, hh, hpa', hpb'⟩ :=
    IntDiv.exec hw x hbeta hhalf hf hpa hpb hd hfit
  rw [Int.emod_eq_zero_of_dvd hdz] at hR
  exact ⟨y, hy, by have := hR.lt; omega, hQ, Int.ediv_mul_cancel hdz, hr, hR, hF, hmem, hβ, hh,
    hpa', hpb'⟩

/-- **Exact division on renamed registers.** `IntDivExact.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 45 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z d : ℤ} {f : ℕ} (hbeta : x.regs (g IntDiv.beta) = radix w)
    (hhalf : x.regs (g IntDiv.half) = w / 2) (hf : x.regs (g IntDiv.frontier) = f)
    (hpa : IntAt w x.mem (x.regs (g IntDiv.pa)) z f)
    (hpb : IntAt w x.mem (x.regs (g IntDiv.pb)) d f) (hd : d ≠ 0) (hdz : d ∣ z)
    (hfit : Fits w (f + IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w d.natAbs))) :
    ∃ y, ExecWithin w (IntDiv.program.rename g) x y
        (IntDiv.time (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs) (digitLen w d.natAbs)) ∧
      f ≤ y.regs (g IntDiv.resq) ∧
      IntAt w y.mem (y.regs (g IntDiv.resq)) (z / d) (y.regs (g IntDiv.frontier)) ∧
      z / d * d = z ∧ f ≤ y.regs (g IntDiv.resr) ∧
      IntAt w y.mem (y.regs (g IntDiv.resr)) 0 (y.regs (g IntDiv.resq)) ∧
      y.regs (g IntDiv.frontier) ≤ f + IntDiv.alloc (Nat.log 2 z.natAbs + 1)
        (digitLen w z.natAbs) (digitLen w d.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g IntDiv.beta) = radix w ∧ y.regs (g IntDiv.half) = w / 2 ∧
      y.regs (g IntDiv.pa) = x.regs (g IntDiv.pa) ∧
      y.regs (g IntDiv.pb) = x.regs (g IntDiv.pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpb hd hdz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end IntDivExact

end SingleExponentialLIP.WordRAM
