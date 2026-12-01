import ShortestVectorLIP.WordRAM.Factoring.IntPolyW1

/-!
# Integer polynomial tools of [LLL82, §3] on the word RAM, II: the linear operation over `ℤ`

`AxpyZ.program` computes `PolyW.axpyL a c b k = a + c X^k b` (`Factoring/PolyW1.lean`) for integer
lists `a`, `b` (views, `IntView`), an integer `c` and a shift `k`, with the multi-word routines
`IntMul` and `IntAdd` (`Bignum/Int.lean`). Through the identities of `PolyW1.lean` it gives `add`,
`sub`, `neg`, `smul` and `shift` over `ℤ`, the update of long division and the step of the
product.

## The program

The result list `r` of length `L = max |a| (k + |b|)` is written at the frontier `f` (its length
and `L` pointer cells), followed by the integer `0` (two cells, `[0, 0]`), at `Z = f + L + 1`. For
every `i < L` the program selects, without branching, a pointer to `a_i` (the zero integer if
`i ≥ |a|`) and to `b_{i − k}` (the zero integer unless `k ≤ i < k + |b|`): the pointer read from the
view, which is any word outside it, times the indicator of presence (`1 − (1 − (ℓ − i))` with
truncated subtraction), plus `Z` times the indicator of absence. Then it computes `c b_{i − k}`
(`IntMul`) and `a_i + c b_{i − k}` (`IntAdd`) at the frontier, and writes the address of the sum in
the cell `f + 1 + i`. Every entry is a fresh integer above the pointer cells, so writing a pointer
cell keeps the earlier entries (`IntListAbove`).

## Costs

For entries of `a`, `b` and for `c` below `2 ^ Ka`, `2 ^ Kb`, `2 ^ Kc` in absolute value, the
digit counts are at most `Ka + 1`, `Kb + 1`, `Kc + 1` and those of the products at most
`Kc + Kb + 2`. One entry costs at most `stepTime Ka Kb Kc = IntMul.time (Kc + 1) (Kb + 1) +
IntAdd.time (Ka + 1) (Kc + Kb + 2) + 40` instructions and `stepAlloc Ka Kb Kc =
IntMul.alloc (Kc + 1) (Kb + 1) + IntAdd.alloc (Ka + 1) (Kc + Kb + 2)` cells; the operation costs
`time L Ka Kb Kc = L (stepTime + 2) + 17` instructions and `alloc L Ka Kb Kc = L + 3 + L stepAlloc`
cells. The entries of the result are below `2 ^ (max Ka (Kc + Kb) + 1)` (`axpyL_bound`).

`AxpyZ.exec_add`, `exec_sub`, `exec_neg`, `exec_smul`, `exec_shift` specialize the operation
through the identities `add_eq_axpyL`, … of `PolyW1.lean` (with a pointer to the integer `1` or
`-1` for `c`).

## Trimming

`TrimZ.program` computes `(trim l).length`, `deg l` and a pointer to `lead l` for an integer view
`l`: an integer is `0` exactly when the digit count of its magnitude is `0`, so one scan of the
digit counts gives the trimmed length (as for residues in `TrimRes`), within `14 |l| + 20`
instructions; for `trim l = []` the pointer is that of the integer `0` written at the frontier
(two cells).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Level-F facts -/

namespace IntPolyW

/-- **Sizes in the linear operation.** For entries of `a`, `b` and `c` below `2 ^ Ka`, `2 ^ Kb`,
`2 ^ Kc`, the entries of `a + c X^k b` are below `2 ^ (max Ka (Kc + Kb) + 1)`. -/
theorem axpyL_bound {a b : List ℤ} {c : ℤ} {k Ka Kb Kc : ℕ} (ha : IntListBound a Ka)
    (hb : IntListBound b Kb) (hc : c.natAbs < 2 ^ Kc) :
    IntListBound (PolyW.axpyL a c b k) (max Ka (Kc + Kb) + 1) := by
  apply IntListBound.of_getD
  intro i _
  rw [PolyW.getD_axpyL]
  have h1 : 2 ^ Ka ≤ 2 ^ max Ka (Kc + Kb) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ (Kc + Kb) ≤ 2 ^ max Ka (Kc + Kb) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have h3 : 2 ^ (max Ka (Kc + Kb) + 1) = 2 ^ max Ka (Kc + Kb) + 2 ^ max Ka (Kc + Kb) := by
    rw [pow_succ]
    ring
  have hai := ha.getD i
  split_ifs
  · have hbj := hb.getD (i - k)
    have hprod : (c * b.getD (i - k) 0).natAbs < 2 ^ (Kc + Kb) := by
      rw [Int.natAbs_mul, pow_add]
      exact Nat.mul_lt_mul'' hc hbj
    have := Int.natAbs_add_le (a.getD i 0) (c * b.getD (i - k) 0)
    omega
  · rw [add_zero]
    omega

end IntPolyW

/-- `IntMul.time` is monotone. -/
theorem intMul_time_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntMul.time a b ≤ IntMul.time a' b' := by
  unfold IntMul.time
  gcongr

/-- `IntMul.alloc` is monotone. -/
theorem intMul_alloc_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntMul.alloc a b ≤ IntMul.alloc a' b' := by
  unfold IntMul.alloc
  omega

/-- `IntAdd.time` is monotone. -/
theorem intAdd_time_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntAdd.time a b ≤ IntAdd.time a' b' := by
  unfold IntAdd.time
  omega

/-- `IntAdd.alloc` is monotone. -/
theorem intAdd_alloc_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    IntAdd.alloc a b ≤ IntAdd.alloc a' b' := by
  unfold IntAdd.alloc
  omega

/-- The integer `0` as the two cells `[0, 0]`. -/
theorem intAt_zero_cells {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} (h0 : m q = 0) (h1 : m (q + 1) = 0)
    (hf : q + 2 ≤ f) : IntAt w m q 0 f :=
  ⟨by rw [h0]; rfl, ⟨holds_zero h1, by unfold blockEnd; simp; omega⟩⟩

/-! ### The linear operation on integer lists -/

namespace AxpyZ

/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 56 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 56 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 56 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 56 := 28
/-- The product of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 56 := 29
/-- The first summand of `IntAdd` (bank register `IntAdd.pa`). -/
abbrev sPa : Fin 56 := 16
/-- The second summand of `IntAdd` (bank register `IntAdd.pb`). -/
abbrev sPb : Fin 56 := 17
/-- The radix of `IntAdd` (bank register `IntAdd.beta`). -/
abbrev sBeta : Fin 56 := 18
/-- The frontier of `IntAdd` (bank register `IntAdd.frontier`). -/
abbrev sFrontier : Fin 56 := 19
/-- The sum of `IntAdd` (bank register `IntAdd.res`). -/
abbrev sRes : Fin 56 := 20
/-- Input: the integer view `a` (preserved). -/
abbrev pa : Fin 56 := 36
/-- Input: the length of `a` (preserved). -/
abbrev la : Fin 56 := 37
/-- Input: the integer view `b` (preserved). -/
abbrev pb : Fin 56 := 38
/-- Input: the length of `b` (preserved). -/
abbrev lb : Fin 56 := 39
/-- Input: the pointer to the integer `c` (preserved). -/
abbrev pc : Fin 56 := 40
/-- Input: the shift `k` (preserved). -/
abbrev kk : Fin 56 := 41
/-- The radix (preserved). -/
abbrev beta : Fin 56 := 42
/-- The frontier. -/
abbrev frontier : Fin 56 := 43
/-- Output: the address of the result. -/
abbrev res : Fin 56 := 44
/-- Constant one. -/
abbrev one : Fin 56 := 45
/-- The address `f + L + 1` of the zero integer. -/
abbrev zp : Fin 56 := 46
/-- The length `L` of the result. -/
abbrev len : Fin 56 := 47
/-- The loop index `i`. -/
abbrev ii : Fin 56 := 48
/-- The index `i − k` into `b`. -/
abbrev jj : Fin 56 := 49
/-- Scratch: indicators. -/
abbrev s : Fin 56 := 50
/-- Scratch: indicators. -/
abbrev t : Fin 56 := 51
/-- The pointer to `a_i` or to zero. -/
abbrev u : Fin 56 := 52
/-- The pointer to `b_{i − k}` or to zero. -/
abbrev v : Fin 56 := 53
/-- Address scratch. -/
abbrev addr : Fin 56 := 54
/-- The pointer to the product `c b_{i − k}`. -/
abbrev prod : Fin 56 := 55

/-- A register at or above `36` is not one of the bank registers below `36`. -/
theorem ne_low {q i : Fin 56} (hq : 36 ≤ q.val) (hi : i.val < 36) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- One entry: select the pointers to `a_i` and `b_{i − k}` (or to zero), multiply, add, and
write the address of the sum in the cell `f + 1 + i`. -/
def body : Code .standard 56 := ram[
  s ← la - ii; s ← one - s; s ← one - s;
  addr ← pa + ii; addr ← addr + one; u ← *addr; u ← u * s;
  t ← one - s; t ← t * zp; u ← u + t;
  jj ← ii - kk; s ← kk - ii; s ← one - s;
  t ← lb - jj; t ← one - t; t ← one - t; s ← s * t;
  addr ← pb + jj; addr ← addr + one; v ← *addr; v ← v * s;
  t ← one - s; t ← t * zp; v ← v + t;
  mPa ← pc; mPb ← v; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  prod ← mRes; frontier ← mFrontier;
  sPa ← u; sPb ← prod; sBeta ← beta; sFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← sFrontier;
  addr ← res + ii; addr ← addr + one; *addr ← sRes;
  ii ← ii + one ]

/-- **The linear operation** `a + c X^k b` on integer lists: the length and the pointer cells at
the frontier, the zero integer after them, then one entry per index. -/
def program : Code .standard 56 := ram[
  one ← #1;
  s ← kk + lb; s ← s - la; len ← la + s;
  res ← frontier; *res ← len;
  zp ← res + len; zp ← zp + one;
  s ← #0; *zp ← s; t ← zp + one; *t ← s; frontier ← t + one;
  ii ← #0;
  while ii < len do [ ⟪body⟫ ] ]

/-- The instruction bound of one entry. -/
def stepTime (Ka Kb Kc : ℕ) : ℕ :=
  IntMul.time (Kc + 1) (Kb + 1) + IntAdd.time (Ka + 1) (Kc + Kb + 2) + 40

/-- The cells allocated by one entry. -/
def stepAlloc (Ka Kb Kc : ℕ) : ℕ :=
  IntMul.alloc (Kc + 1) (Kb + 1) + IntAdd.alloc (Ka + 1) (Kc + Kb + 2)

/-- The instruction bound for an output of length `L`. -/
def time (L Ka Kb Kc : ℕ) : ℕ := L * (stepTime Ka Kb Kc + 2) + 17

/-- The cells allocated for an output of length `L`: the list, the zero integer, the entries. -/
def alloc (L Ka Kb Kc : ℕ) : ℕ := L + 3 + L * stepAlloc Ka Kb Kc

/-- The loop invariant after `n` entries. -/
def Inv (w A La B Lb C k f L E : ℕ) (M₀ : ℕ → ℕ) (r : List ℤ) (n : ℕ) (y : Data 56) : Prop :=
  y.regs pa = A ∧ y.regs la = La ∧ y.regs pb = B ∧ y.regs lb = Lb ∧ y.regs pc = C ∧
    y.regs kk = k ∧ y.regs beta = radix w ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs zp = f + L + 1 ∧ y.regs len = L ∧
    f + L + 3 ≤ y.regs frontier ∧ y.regs frontier ≤ f + L + 3 + n * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = L ∧ y.mem (f + L + 1) = 0 ∧ y.mem (f + L + 2) = 0 ∧
    ∀ j < n, f + L + 3 ≤ y.mem (f + 1 + j) ∧
      IntAt w y.mem (y.mem (f + 1 + j)) (r.getD j 0) (y.regs frontier)

/-- The value of entry `n` of `axpyL a c b k` from the selected operands. -/
theorem entry_eq {a b : List ℤ} {c : ℤ} {k n : ℕ} :
    a.getD n 0 + c * (if k ≤ n then b.getD (n - k) 0 else 0) =
      (PolyW.axpyL a c b k).getD n 0 := by
  rw [PolyW.getD_axpyL]
  split_ifs <;> simp

/-- **One entry** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {a b : List ℤ} {c : ℤ} {k A B C f L Ka Kb Kc : ℕ}
    {M₀ : ℕ → ℕ} (hL : (PolyW.axpyL a c b k).length = L) (ha : IntView w M₀ A a f)
    (hb : IntView w M₀ B b f) (hc : IntAt w M₀ C c f)
    (hKa : IntListBound a Ka) (hKb : IntListBound b Kb) (hKc : c.natAbs < 2 ^ Kc)
    (hfit : Fits w (f + alloc L Ka Kb Kc)) (y : Data 56)
    (hy : Inv w A a.length B b.length C k f L (stepAlloc Ka Kb Kc) M₀ (PolyW.axpyL a c b k)
      (y.regs ii) y)
    (hn : y.regs ii < L) :
    ∃ z, ExecWithin w body y z (stepTime Ka Kb Kc) ∧
      Inv w A a.length B b.length C k f L (stepAlloc Ka Kb Kc) M₀ (PolyW.axpyL a c b k)
        (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hla, hpb, hlb, hpc, hkk, hbeta, hres, hone, hzp, hlen, hF₀, hFn, hM, hf, hz0,
    hz1, hdone⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hFn hdone ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hF₀ hFn hdone
  have hLv : L = max a.length (k + b.length) := hL ▸ PolyW.length_axpyL a c b k
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc Ka Kb Kc = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  have hAf := ha.1
  have hBf := hb.1
  have hCf := hc.lt
  have h1 : Fits w 1 := fits_one (by omega)
  have hnext : (n + 1) * E ≤ L * E := Nat.mul_le_mul_right E hn
  have hstep : (n + 1) * E = n * E + E := by ring
  have hzero : IntAt w y.mem (f + L + 1) 0 F :=
    intAt_zero_cells hz0 (by rw [show f + L + 1 + 1 = f + L + 2 by omega]; exact hz1) (by omega)
  -- the pointer to `a_n`, or to zero
  obtain ⟨PA, hPA⟩ : ∃ P, (if n < a.length then M₀ (A + 1 + n) else f + L + 1) = P := ⟨_, rfl⟩
  obtain ⟨Ua, hUa⟩ : ∃ U, (if n < a.length then M₀ (A + 1 + n) else 0) = U := ⟨_, rfl⟩
  obtain ⟨Ta, hTa⟩ : ∃ T, (if n < a.length then 0 else f + L + 1) = T := ⟨_, rfl⟩
  have ea₁ : y.mem (A + n + 1) * (1 - (1 - (a.length - n))) = Ua := by
    rw [← hUa]
    split_ifs with h
    · rw [show 1 - (1 - (a.length - n)) = 1 by omega, mul_one, hM _ (by omega),
        show A + n + 1 = A + 1 + n by omega]
    · rw [show 1 - (1 - (a.length - n)) = 0 by omega, mul_zero]
  have ea₂ : (1 - (1 - (1 - (a.length - n)))) * (f + L + 1) = Ta := by
    rw [← hTa]
    split_ifs with h
    · rw [show 1 - (1 - (1 - (a.length - n))) = 0 by omega, zero_mul]
    · rw [show 1 - (1 - (1 - (a.length - n))) = 1 by omega, one_mul]
  have ea₃ : Ua + Ta = PA := by
    rw [← hUa, ← hTa, ← hPA]
    split_ifs <;> simp
  have hPAint : IntAt w y.mem PA (a.getD n 0) F := by
    rw [← hPA]
    split_ifs with h
    · exact ((ha.2 n h).mono_mem hM).mono (by omega)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact hzero
  have hPAlt : PA < F := hPAint.lt
  have fa₁ : Fits w Ua := hfit.of_le (by
    rw [← hUa]
    split_ifs with h
    · have := (ha.2 n h).lt
      omega
    · omega)
  have fa₂ : Fits w Ta := hfit.of_le (by rw [← hTa]; split_ifs <;> omega)
  have fa₃ : Fits w PA := hfit.of_le (by omega)
  -- the pointer to `b_{n − k}`, or to zero
  obtain ⟨Ib, hIb⟩ : ∃ I, (if k ≤ n ∧ n - k < b.length then 1 else 0) = I := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ :
      ∃ P, (if k ≤ n ∧ n - k < b.length then M₀ (B + 1 + (n - k)) else f + L + 1) = P :=
    ⟨_, rfl⟩
  obtain ⟨Ub, hUb⟩ : ∃ U, (if k ≤ n ∧ n - k < b.length then M₀ (B + 1 + (n - k)) else 0) = U :=
    ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ T, (if k ≤ n ∧ n - k < b.length then 0 else f + L + 1) = T := ⟨_, rfl⟩
  have eb₀ : (1 - (k - n)) * (1 - (1 - (b.length - (n - k)))) = Ib := by
    rw [← hIb]
    split_ifs with h
    · rw [show 1 - (k - n) = 1 by omega, show 1 - (1 - (b.length - (n - k))) = 1 by omega]
    · by_cases hk : k ≤ n
      · rw [show 1 - (1 - (b.length - (n - k))) = 0 by omega, mul_zero]
      · rw [show 1 - (k - n) = 0 by omega, zero_mul]
  have eb₁ : y.mem (B + (n - k) + 1) * Ib = Ub := by
    rw [← hUb, ← hIb]
    split_ifs with h
    · rw [mul_one, hM _ (by omega), show B + (n - k) + 1 = B + 1 + (n - k) by omega]
    · rw [mul_zero]
  have eb₂ : (1 - Ib) * (f + L + 1) = Tb := by
    rw [← hTb, ← hIb]
    split_ifs <;> simp
  have eb₃ : Ub + Tb = PB := by
    rw [← hUb, ← hTb, ← hPB]
    split_ifs <;> simp
  have hPBint : IntAt w y.mem PB (if k ≤ n then b.getD (n - k) 0 else 0) F := by
    rw [← hPB]
    by_cases h : k ≤ n ∧ n - k < b.length
    · rw [ite_eq_left h, ite_eq_left h.1]
      exact ((hb.2 _ h.2).mono_mem hM).mono (by omega)
    · rw [ite_eq_right h]
      split_ifs with h'
      · rw [List.getD_eq_default _ _ (by omega)]
        exact hzero
      · exact hzero
  have hPBlt : PB < F := hPBint.lt
  have fb₀ : Fits w Ib := h1.of_le (by rw [← hIb]; split_ifs <;> omega)
  have fb₁ : Fits w Ub := hfit.of_le (by
    rw [← hUb]
    split_ifs with h
    · have := (hb.2 _ h.2).lt
      omega
    · omega)
  have fb₂ : Fits w Tb := hfit.of_le (by rw [← hTb]; split_ifs <;> omega)
  have fb₃ : Fits w PB := hfit.of_le (by omega)
  -- sizes
  obtain ⟨bv, hbv⟩ : ∃ v : ℤ, (if k ≤ n then b.getD (n - k) 0 else 0) = v := ⟨_, rfl⟩
  rw [hbv] at hPBint
  have hbvK : bv.natAbs < 2 ^ Kb := by
    rw [← hbv]
    split_ifs
    · exact hKb.getD _
    · rw [Int.natAbs_zero]
      exact Nat.two_pow_pos Kb
  have hdc := digitLen_natAbs_le_succ hw hKc
  have hdb := digitLen_natAbs_le_succ hw hbvK
  have hda := digitLen_natAbs_le_succ hw (hKa.getD n)
  have hdp : digitLen w (c * bv).natAbs ≤ Kc + Kb + 2 := by
    rw [Int.natAbs_mul]
    have := NatMul.digitLen_mul_le hw c.natAbs bv.natAbs
    omega
  have hTm := intMul_time_mono hdc hdb
  have hAm := intMul_alloc_mono hdc hdb
  have hTs := intAdd_time_mono hda hdp
  have hAs := intAdd_alloc_mono hda hdp
  have hEv : E = IntMul.alloc (Kc + 1) (Kb + 1) + IntAdd.alloc (Ka + 1) (Kc + Kb + 2) := by
    rw [← hE]
    rfl
  have hCF : IntAt w y.mem C c F := (hc.mono_mem hM).mono (by omega)
  unfold body stepTime
  wram_exec [hla, hnv, hone, hpa, ea₁, hzp, ea₂, ea₃, hkk, hlb, eb₀, hpb, eb₁, eb₂, eb₃, hpc,
    hbeta, hFe]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntMul.exec hw (y₁.comap (natBank (k := 36) (n := 56) (by norm_num)))
    (z₁ := c) (z₂ := bv) (f := F)
    (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hbeta])
    (by show y₁.regs mFrontier = F; subst hy₁; wram_simp [hFe])
    (by show IntAt w y₁.mem (y₁.regs mPa) c F; rw [em₁]; subst hy₁; wram_simp [hpc]; exact hCF)
    (by show IntAt w y₁.mem (y₁.regs mPb) bv F; rw [em₁]; subst hy₁; wram_simp; exact hPBint)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs mRes = F := hres₂
  replace hint₂ : IntAt w y₂.mem F (c * bv) F₂ := hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ F + IntMul.alloc (digitLen w c.natAbs) (digitLen w bv.natAbs) :=
    hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < F, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 56, 36 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hFF₂ : F < F₂ := hint₂.lt
  have k₂ : y₂.regs u = PA ∧ y₂.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hbeta])
  obtain ⟨k₂u, k₂beta⟩ := k₂
  wram_exec [hres₂, hF₂, k₂u, k₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (IntAdd.exec hw (y₃.comap (natBank (k := 30) (n := 56) (by norm_num)))
    (z₁ := a.getD n 0) (z₂ := c * bv) (f := F₂)
    (by show y₃.regs sBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs sFrontier = F₂; subst hy₃; wram_simp)
    (by show IntAt w y₃.mem (y₃.regs sPa) (a.getD n 0) F₂; rw [em₃]; subst hy₃; wram_simp
        exact (hPAint.mono_mem fun a' ha' => hm₂ a' ha').mono hFF₂.le)
    (by show IntAt w y₃.mem (y₃.regs sPb) (c * bv) F₂; rw [em₃]; subst hy₃; wram_simp
        exact hint₂)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs sFrontier = F' := ⟨_, rfl⟩
  replace hres₄ : y₄.regs sRes = F₂ := hres₄
  replace hint₄ : IntAt w y₄.mem F₂ (a.getD n 0 + c * bv) F₄ := hF₄ ▸ hint₄
  replace hhi₄ : F₄ ≤ F₂ + IntAdd.alloc (digitLen w (a.getD n 0).natAbs)
      (digitLen w (c * bv).natAbs) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hmem₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 56, 30 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have hF₂F₄ : F₂ < F₄ := hint₄.lt
  have hthru : ∀ q : Fin 56, 36 ≤ q.val → q ≠ s → q ≠ t → q ≠ u → q ≠ v → q ≠ jj → q ≠ addr →
      q ≠ prod → q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
    have c₁ : q ≠ mPa := ne_low hq (by decide)
    have c₂ : q ≠ mPb := ne_low hq (by decide)
    have c₃ : q ≠ mBeta := ne_low hq (by decide)
    have c₄ : q ≠ mFrontier := ne_low hq (by decide)
    have c₅ : q ≠ sPa := ne_low hq (by decide)
    have c₆ : q ≠ sPb := ne_low hq (by decide)
    have c₇ : q ≠ sBeta := ne_low hq (by decide)
    have c₈ : q ≠ sFrontier := ne_low hq (by decide)
    rw [g₄ q (by omega)]
    subst hy₃
    wram_simp
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₄ : y₄.regs res = f ∧ y₄.regs ii = n ∧ y₄.regs one = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hthru res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hres]
    · rw [g₄ ii (by decide)]
      subst hy₃
      wram_simp
      rw [g₂ ii (by decide)]
      subst hy₁
      wram_simp [hnv]
    · rw [hthru one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hone]
  obtain ⟨k₄res, k₄ii, k₄one⟩ := k₄
  wram_exec [hF₄, k₄res, k₄ii, k₄one, hres₄]
  refine ⟨?_, by wram_simp⟩
  have hreg (q : Fin 56) (hq : 36 ≤ q.val := by decide) (b₁ : q ≠ s := by decide)
      (b₂ : q ≠ t := by decide) (b₃ : q ≠ u := by decide) (b₄ : q ≠ v := by decide)
      (b₅ : q ≠ jj := by decide) (b₆ : q ≠ addr := by decide) (b₇ : q ≠ prod := by decide)
      (b₈ : q ≠ frontier := by decide) : y₄.regs q = y.regs q :=
    hthru q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  unfold Inv
  wram_simp [hreg pa, hreg la, hreg pb, hreg lb, hreg pc, hreg kk, hreg beta, hreg zp, hreg len,
    hpa, hla, hpb, hlb, hpc, hkk, hbeta, hzp, hlen, k₄res, k₄one]
  simp only [Data.write_mem, Data.set_mem]
  have hmy : ∀ a' < F, y₄.mem a' = y.mem a' := fun a' ha' => by
    rw [hm₄ a' (by omega), hm₂ a' ha']
  refine ⟨by omega, by omega, fun a' ha' => ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega), hmy a' (by omega)]
    exact hM a' ha'
  · rw [hmy f (by omega)]
    exact hf
  · rw [hmy _ (by omega)]
    exact hz0
  · rw [hmy _ (by omega)]
    exact hz1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨hlo, hint⟩ := hdone j hj
      rw [Function.update_of_ne (by omega), hmy _ (by omega)]
      refine ⟨hlo, ?_⟩
      exact ((hint.mono_mem fun a' ha' => hmy a' ha').mono (by omega)).frame fun b' hb' _ =>
        Function.update_of_ne (by omega) _ _
    · rw [show f + 1 + j = f + j + 1 by omega, Function.update_self]
      refine ⟨by omega, ?_⟩
      rw [← entry_eq, hbv]
      exact hint₄.frame fun b' hb' _ => Function.update_of_ne (by omega) _ _

/-- **The linear operation on integer lists.** For integer views `a` at `pa` and `b` at `pb`, with
their lengths in `la` and `lb`, an integer `c` at `pc`, all below the frontier `f`, the shift `k` in
`kk` and the radix in `beta`, with entries of `a`, `b` and `c` below `2 ^ Ka`, `2 ^ Kb`, `2 ^ Kc`,
the program writes `axpyL a c b k = a + c X^k b` at `f` (fresh integers above `f`), leaves `f` in
`res` and advances the frontier to at most `f + alloc L Ka Kb Kc`, within `time L Ka Kb Kc`
instructions, for the output length `L = max |a| (k + |b|)`. Memory below `f` and the input
registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {a b : List ℤ} {c : ℤ} {k f Ka Kb Kc : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hk : x.regs kk = k)
    (ha : IntView w x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : IntView w x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hc : IntAt w x.mem (x.regs pc) c f) (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hKc : c.natAbs < 2 ^ Kc)
    (hfit : Fits w (f + alloc (PolyW.axpyL a c b k).length Ka Kb Kc)) :
    ∃ y, ExecWithin w program x y (time (PolyW.axpyL a c b k).length Ka Kb Kc) ∧
      y.regs res = f ∧ IntListAt w y.mem f (PolyW.axpyL a c b k) (y.regs frontier) ∧
      IntListAbove w y.mem f (PolyW.axpyL a c b k) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (PolyW.axpyL a c b k).length Ka Kb Kc ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pc = x.regs pc ∧ y.regs kk = k ∧ y.regs beta = radix w := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, x.regs pb = B := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, x.regs pc = C := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hB] at hb ⊢
  rw [hC] at hc ⊢
  have hLv := PolyW.length_axpyL a c b k
  obtain ⟨L, hL⟩ : ∃ L, (PolyW.axpyL a c b k).length = L := ⟨_, rfl⟩
  rw [hL] at hLv hfit ⊢
  have hfit' : Fits w (f + (L + 3 + L * stepAlloc Ka Kb Kc)) := hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := ha.1
  have hBf := hb.1
  have hlenv : a.length + (k + b.length - a.length) = L := by omega
  have hfk : Fits w (k + b.length) := hfit'.of_le (by omega)
  unfold program
  wram_exec [hA, hB, hla, hlb, hk, hf, hlenv]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv w A a.length B b.length C k f L (stepAlloc Ka Kb Kc) x.mem
      (PolyW.axpyL a c b k) (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hB, hC, hla, hlb, hk, hf, hbeta, hlenv]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨by omega, by omega, fun a' ha' => ?_, fun j hj => hj.elim⟩
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := len) (N := L)
    (T := stepTime Ka Kb Kc) (body := body)
    (fun n y => Inv w A a.length B b.length C k f L (stepAlloc Ka Kb Kc) x.mem
      (PolyW.axpyL a c b k) n y)
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.2.1)
    (fun y hy hn => body_step hw hL ha hb hc hKa hKb hKc hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hpb', hlb', hpc', hkk', hbeta', hres', -, -, -, hF₀', hFn', hM', hf', -, -,
    hdone⟩ := hyI
  have hab : IntListAbove w y.mem f (PolyW.axpyL a c b k) f (y.regs frontier) := by
    refine ⟨le_rfl, ⟨by omega, by rw [hf', hL], fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [← List.getD_eq_getElem _ 0 hi]
      exact (hdone i (by omega)).2
    · have := (hdone i (by omega)).1
      omega
  refine ⟨by unfold time; omega, hres', hab.2.1, hab, by unfold alloc; omega, hM', hpa', hla',
    hpb', hlb', hpc', hkk', hbeta'⟩

/-- `AxpyZ.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 56 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {a b : List ℤ} {c : ℤ} {k f Ka Kb Kc : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k)
    (ha : IntView w x.mem (x.regs (g pa)) a f) (hla : x.regs (g la) = a.length)
    (hb : IntView w x.mem (x.regs (g pb)) b f) (hlb : x.regs (g lb) = b.length)
    (hc : IntAt w x.mem (x.regs (g pc)) c f) (hKa : IntListBound a Ka)
    (hKb : IntListBound b Kb) (hKc : c.natAbs < 2 ^ Kc)
    (hfit : Fits w (f + alloc (PolyW.axpyL a c b k).length Ka Kb Kc)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (PolyW.axpyL a c b k).length Ka Kb Kc) ∧
      y.regs (g res) = f ∧ IntListAt w y.mem f (PolyW.axpyL a c b k) (y.regs (g frontier)) ∧
      IntListAbove w y.mem f (PolyW.axpyL a c b k) f (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (PolyW.axpyL a c b k).length Ka Kb Kc ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = a.length ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g lb) = b.length ∧
      y.regs (g pc) = x.regs (g pc) ∧ y.regs (g kk) = k ∧ y.regs (g beta) = radix w ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hk ha hla hb hlb hc hKa hKb hKc hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

/-- Call `AxpyZ.program` in the bank `0, …, 55` of a file of `n ≥ 56` registers: copy the
arguments from `rpa, rla, rpb, rlb, rpc, rk, rbeta, rfr`, run, copy the result to `rres` and the
new frontier to `rfr`. -/
def call {n : ℕ} (h : 56 ≤ n) (rpa rla rpb rlb rpc rk rbeta rfr rres : Fin n) :
    Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bpb := g pb; let blb := g lb; let bpc := g pc
  let bk := g kk; let bbeta := g beta; let bfr := g frontier; let bres := g res
  ram[ bpa ← rpa; bla ← rla; bpb ← rpb; blb ← rlb; bpc ← rpc; bk ← rk; bbeta ← rbeta;
    bfr ← rfr; ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the linear operation.** `AxpyZ.exec` through `call`, for caller registers outside
the bank: `axpyL a c b k` at the frontier `f`, its address in `rres` and the new frontier in `rfr`;
every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {n w : ℕ} (h : 56 ≤ n) {rpa rla rpb rlb rpc rk rbeta rfr rres : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrpb : ∀ i, natBank h i ≠ rpb)
    (hrlb : ∀ i, natBank h i ≠ rlb) (hrpc : ∀ i, natBank h i ≠ rpc)
    (hrk : ∀ i, natBank h i ≠ rk) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hw : 2 ≤ w) (x : Data n) {a b : List ℤ} {c : ℤ} {k f Ka Kb Kc : ℕ}
    (hbeta : x.regs rbeta = radix w) (hf : x.regs rfr = f) (hk : x.regs rk = k)
    (ha : IntView w x.mem (x.regs rpa) a f) (hla : x.regs rla = a.length)
    (hb : IntView w x.mem (x.regs rpb) b f) (hlb : x.regs rlb = b.length)
    (hc : IntAt w x.mem (x.regs rpc) c f) (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hKc : c.natAbs < 2 ^ Kc)
    (hfit : Fits w (f + alloc (PolyW.axpyL a c b k).length Ka Kb Kc)) :
    ∃ y, ExecWithin w (call h rpa rla rpb rlb rpc rk rbeta rfr rres) x y
        (time (PolyW.axpyL a c b k).length Ka Kb Kc + 10) ∧
      y.regs rres = f ∧ IntListAt w y.mem f (PolyW.axpyL a c b k) (y.regs rfr) ∧
      IntListAbove w y.mem f (PolyW.axpyL a c b k) f (y.regs rfr) ∧
      y.regs rfr ≤ f + alloc (PolyW.axpyL a c b k).length Ka Kb Kc ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₃ : x₁.regs (natBank h kk) = k := by subst hx₁; wram_simp [hk]
  have e₄ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₅ : x₁.regs (natBank h la) = a.length := by subst hx₁; wram_simp [hla]
  have e₆ : x₁.regs (natBank h pb) = x.regs rpb := by subst hx₁; wram_simp
  have e₇ : x₁.regs (natBank h lb) = b.length := by subst hx₁; wram_simp [hlb]
  have e₈ : x₁.regs (natBank h pc) = x.regs rpc := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (AxpyZ.exec hw (x₁.comap (natBank h)) (a := a) (b := b) (c := c) (k := k) (f := f)
    e₁ e₂ e₃ (by show IntView w x₁.mem (x₁.regs (natBank h pa)) a f; rw [em₁, e₄]; exact ha) e₅
    (by show IntView w x₁.mem (x₁.regs (natBank h pb)) b f; rw [em₁, e₆]; exact hb) e₇
    (by show IntAt w x₁.mem (x₁.regs (natBank h pc)) c f; rw [em₁, e₈]; exact hc) hKa hKb hKc
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hab, hhi, hmem, -, -, -, -, -, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, ?_, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hlist
  · wram_simp
    exact hab
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end AxpyZ

/-! ### Trimmed length, degree and leading coefficient of an integer list -/

namespace TrimZ

/-- Input: the integer view `l` (preserved). -/
abbrev pa : Fin 13 := 0
/-- Input: the length of `l` (preserved). -/
abbrev la : Fin 13 := 1
/-- The frontier. -/
abbrev frontier : Fin 13 := 2
/-- Output: the trimmed length `(trim l).length`. -/
abbrev tl : Fin 13 := 3
/-- Output: a pointer to the integer `lead l`. -/
abbrev ld : Fin 13 := 4
/-- Output: `deg l = (trim l).length − 1`. -/
abbrev dg : Fin 13 := 5
/-- Constant one. -/
abbrev one : Fin 13 := 6
/-- The loop index. -/
abbrev ii : Fin 13 := 7
/-- The pointer to the entry, then its digit count. -/
abbrev u : Fin 13 := 8
/-- Scratch: indicators. -/
abbrev s : Fin 13 := 9
/-- Scratch. -/
abbrev t : Fin 13 := 10
/-- Address scratch. -/
abbrev addr : Fin 13 := 11
/-- The address of the zero integer. -/
abbrev zp : Fin 13 := 12

/-- One entry: `tl ← i + 1` if the digit count of the entry is nonzero. -/
def body : Code .standard 13 := ram[
  addr ← pa + ii; addr ← addr + one; u ← *addr;
  u ← u + one; u ← *u;
  s ← one - u; s ← one - s;
  t ← ii + one; t ← t - tl; t ← t * s; tl ← tl + t;
  ii ← ii + one ]

/-- **The trimmed length, the degree and the leading coefficient** of an integer list: one scan
of the digit counts, then the zero integer `[0, 0]` at the frontier, and the pointer of the entry
before the trimmed length, or of the zero integer if it is `0` (selected by indicators). -/
def program : Code .standard 13 := ram[
  one ← #1; tl ← #0; ii ← #0;
  while ii < la do [ ⟪body⟫ ];
  zp ← frontier; s ← #0; *zp ← s; t ← zp + one; *t ← s; frontier ← t + one;
  addr ← pa + tl; u ← *addr; s ← one - tl; s ← one - s; u ← u * s;
  t ← one - s; t ← t * zp; ld ← u + t;
  dg ← tl - one ]

/-- The instruction bound for a list of length `L`. -/
def time (L : ℕ) : ℕ := 14 * L + 20

/-- The loop invariant after `n` entries. -/
def Inv (A L F : ℕ) (M : ℕ → ℕ) (l : List ℤ) (n : ℕ) (y : Data 13) : Prop :=
  y.regs pa = A ∧ y.regs la = L ∧ y.regs one = 1 ∧ y.regs frontier = F ∧
    y.regs tl = (trim (l.take n)).length ∧ y.mem = M

/-- The digit count of an integer is zero exactly for `0`. -/
theorem digitLen_natAbs_eq_zero_iff {w : ℕ} (hw : 2 ≤ w) {z : ℤ} :
    digitLen w z.natAbs = 0 ↔ z = 0 := by
  rw [digitLen_eq_zero_iff hw, Int.natAbs_eq_zero]

/-- One entry keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {A f F : ℕ} {M : ℕ → ℕ} {l : List ℤ}
    (hl : IntView w M A l f) (hfit : Fits w f) (y : Data 13)
    (hy : Inv A l.length F M l (y.regs ii) y) (hn : y.regs ii < l.length) :
    ∃ z, ExecWithin w body y z 12 ∧ Inv A l.length F M l (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hpa, hla, hone, hfr, htl, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn htl ⊢
  have hAf := hl.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hent := hl.2 n hn
  obtain ⟨P, hP⟩ : ∃ P, M (A + 1 + n) = P := ⟨_, rfl⟩
  rw [hP] at hent
  have hPf : P + 1 < f := by
    have := hent.2.2
    unfold blockEnd at this
    omega
  have hreadP : y.mem (A + n + 1) = P := by
    rw [hM, show A + n + 1 = A + 1 + n by omega, hP]
  have hdig : y.mem (P + 1) = digitLen w (l.getD n 0).natAbs := by rw [hM]; exact hent.2.1.1
  have htle : (trim (l.take n)).length ≤ n := by
    have := length_trim_le (l.take n)
    rw [List.length_take] at this
    omega
  have hnew := PolyW.length_trim_take_succ l hn
  have hstep : (trim (l.take n)).length + (n + 1 - (trim (l.take n)).length) *
      (1 - (1 - digitLen w (l.getD n 0).natAbs)) = (trim (l.take (n + 1))).length := by
    rw [hnew]
    by_cases h0 : l.getD n 0 = 0
    · rw [ite_eq_left h0, h0, Int.natAbs_zero, digitLen_zero]
      simp
    · rw [ite_eq_right h0]
      have : digitLen w (l.getD n 0).natAbs ≠ 0 := fun h => h0 ((digitLen_natAbs_eq_zero_iff hw).1 h)
      rw [show 1 - (1 - digitLen w (l.getD n 0).natAbs) = 1 by omega, mul_one]
      omega
  have hft : Fits w ((n + 1 - (trim (l.take n)).length) *
      (1 - (1 - digitLen w (l.getD n 0).natAbs))) :=
    hfit.of_le (by
      have := Nat.mul_le_mul (le_refl (n + 1 - (trim (l.take n)).length))
        (show 1 - (1 - digitLen w (l.getD n 0).natAbs) ≤ 1 by omega)
      rw [mul_one] at this
      omega)
  have hft' : Fits w ((trim (l.take (n + 1))).length) := hfit.of_le (by
    have := length_trim_le (l.take (n + 1))
    rw [List.length_take] at this
    omega)
  unfold body
  wram_exec [hpa, hla, hone, htl, hnv, hreadP, hdig, hstep]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hpa, hla, hone, hfr, hM, hstep]

/-- **Trimmed length, degree and leading coefficient.** For an integer view `l` at `pa` below the
frontier `f`, with its length in `la`, the program leaves `(trim l).length` in `tl`, `deg l` in
`dg`, and in `ld` a pointer to the integer `lead l` (an entry of `l`, or a zero integer written at
`f` if `trim l = []`), within `time |l| = 14 |l| + 20` instructions; the frontier becomes `f + 2`.
Memory below `f` and the input registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 13) {l : List ℤ} {f : ℕ}
    (hf : x.regs frontier = f) (hl : IntView w x.mem (x.regs pa) l f) (hla : x.regs la = l.length)
    (hfit : Fits w (f + 2)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs tl = (trim l).length ∧
      y.regs dg = deg l ∧ IntAt w y.mem (y.regs ld) (lead l) (y.regs frontier) ∧
      y.regs frontier = f + 2 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = l.length := by
  obtain ⟨A, hA⟩ : ∃ A, x.regs pa = A := ⟨_, rfl⟩
  rw [hA] at hl ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hAf := hl.1
  unfold program
  wram_exec [hA, hla]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : Inv A l.length f x.mem l (x₀.regs ii) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hA, hla, hf]
    simp
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := la) (N := l.length)
    (T := 12) (body := body) (fun n y => Inv A l.length f x.mem l n y)
    (fun y hy => hy.2.1) (fun y hy hn => body_step hw hl (hfit.of_le (by omega)) y hy hn)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hpa', hla', hone', hfF, htl', hM'⟩ := hyI
  rw [List.take_length] at htl'
  obtain ⟨T, hT⟩ : ∃ T, (trim l).length = T := ⟨_, rfl⟩
  rw [hT] at htl'
  have hTle : T ≤ l.length := hT ▸ length_trim_le l
  obtain ⟨LD, hLD⟩ : ∃ P, (if T = 0 then f else x.mem (A + T)) = P := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, (if T = 0 then 0 else x.mem (A + T)) = U := ⟨_, rfl⟩
  obtain ⟨Tz, hTz⟩ : ∃ T', (if T = 0 then f else 0) = T' := ⟨_, rfl⟩
  have e₁ : x.mem (A + T) * (1 - (1 - T)) = U := by
    rw [← hU]
    split_ifs with h
    · rw [h]
      simp
    · rw [show 1 - (1 - T) = 1 by omega, mul_one]
  have e₂ : (1 - (1 - (1 - T))) * f = Tz := by
    rw [← hTz]
    split_ifs with h
    · rw [h]
      simp
    · rw [show 1 - (1 - (1 - T)) = 0 by omega, zero_mul]
  have e₃ : U + Tz = LD := by
    rw [← hU, ← hTz, ← hLD]
    split_ifs <;> simp
  have hint : IntAt w x.mem LD (lead l) f ∨ LD = f ∧ lead l = 0 := by
    rw [← hLD, PolyW.lead_eq_getD, hT]
    split_ifs with h
    · exact Or.inr ⟨rfl, rfl⟩
    · left
      rw [show A + T = A + 1 + (T - 1) by omega]
      exact hl.2 (T - 1) (by omega)
  have fU : Fits w U := hfit.of_le (by
    rw [← hU]
    split_ifs with h
    · omega
    · have := (hl.2 (T - 1) (by omega)).lt
      rw [show A + 1 + (T - 1) = A + T by omega] at this
      omega)
  have fTz : Fits w Tz := hfit.of_le (by rw [← hTz]; split_ifs <;> omega)
  have hLDf : LD ≤ f := by
    rw [← hLD]
    split_ifs with h
    · omega
    · have := (hl.2 (T - 1) (by omega)).lt
      rw [show A + 1 + (T - 1) = A + T by omega] at this
      omega
  have fLD : Fits w LD := hfit.of_le (by omega)
  have fA : Fits w (A + T) := hfit.of_le (by omega)
  wram_exec [hfF, hpa', htl', hone', hM', e₁, e₂, e₃]
  have hmem : ∀ q < f, Function.update (Function.update x.mem f 0) (f + 1) 0 q = x.mem q :=
    fun q hq => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_⟩
  · wram_simp [htl', hT]
  · wram_simp [htl']
    rw [deg, hT]
  · wram_simp
    rw [hM']
    rcases hint with h | ⟨h₁, h₂⟩
    · exact (h.mono_mem hmem).mono (by omega)
    · rw [h₁, h₂]
      exact intAt_zero_cells (by simp) (by simp) (by omega)
  · wram_simp
  · wram_simp
    rw [hM']
  · wram_simp [hpa']
  · wram_simp [hla']

/-- `TrimZ.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 13 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hl : IntView w x.mem (x.regs (g pa)) l f) (hla : x.regs (g la) = l.length)
    (hfit : Fits w (f + 2)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧
      y.regs (g tl) = (trim l).length ∧ y.regs (g dg) = deg l ∧
      IntAt w y.mem (y.regs (g ld)) (lead l) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g la) = l.length ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hl hla hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- Call `TrimZ.program` in the bank `0, …, 12` of a file of `n ≥ 13` registers: copy the
arguments from `rpa`, `rla`, `rfr`, run, copy the results to `rtl`, `rld`, `rdg` and the new
frontier to `rfr`. -/
def call {n : ℕ} (h : 13 ≤ n) (rpa rla rfr rtl rld rdg : Fin n) : Code .standard n :=
  let g := natBank h
  let bpa := g pa; let bla := g la; let bfr := g frontier; let btl := g tl; let bld := g ld
  let bdg := g dg
  ram[ bpa ← rpa; bla ← rla; bfr ← rfr; ⟪program.rename g⟫; rtl ← btl; rld ← bld; rdg ← bdg;
    rfr ← bfr ]

/-- **Calling the trim.** `TrimZ.exec` through `call`, for caller registers outside the bank:
`(trim l).length`, a pointer to `lead l` and `deg l` in `rtl`, `rld`, `rdg`, and the frontier
`f + 2` in `rfr`; every register outside the bank other than these is unchanged. -/
theorem call_exec {n w : ℕ} (h : 13 ≤ n) {rpa rla rfr rtl rld rdg : Fin n}
    (hrla : ∀ i, natBank h i ≠ rla) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrtl : ∀ i, natBank h i ≠ rtl) (hrld : ∀ i, natBank h i ≠ rld)
    (hrdg : ∀ i, natBank h i ≠ rdg) (h12 : rtl ≠ rld) (h13 : rtl ≠ rdg) (h14 : rtl ≠ rfr)
    (h23 : rld ≠ rdg) (h24 : rld ≠ rfr) (h34 : rdg ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {l : List ℤ} {f : ℕ} (hf : x.regs rfr = f) (hl : IntView w x.mem (x.regs rpa) l f)
    (hla : x.regs rla = l.length) (hfit : Fits w (f + 2)) :
    ∃ y, ExecWithin w (call h rpa rla rfr rtl rld rdg) x y (time l.length + 7) ∧
      y.regs rtl = (trim l).length ∧ y.regs rdg = deg l ∧
      IntAt w y.mem (y.regs rld) (lead l) (f + 2) ∧ y.regs rfr = f + 2 ∧
      (∀ q < f, y.mem q = x.mem q) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rtl → j ≠ rld → j ≠ rdg → j ≠ rfr →
        y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs (natBank h pa) = x.regs rpa := by subst hx₁; wram_simp
  have e₃ : x₁.regs (natBank h la) = l.length := by subst hx₁; wram_simp [hla]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (TrimZ.exec hw (x₁.comap (natBank h)) (l := l) (f := f) e₁
    (by show IntView w x₁.mem (x₁.regs (natBank h pa)) l f; rw [em₁, e₂]; exact hl) e₃ hfit)
    renamed (natBank_injective h) with y ⟨⟨htl, hdg, hld, hfr, hmem, -, -⟩, hout⟩
  wram_exec [htl, hdg, hfr]
  refine ⟨by wram_simp, by wram_simp, ?_, by wram_simp, fun q hq => ?_,
    fun j hj b₁ b₂ b₃ b₄ => ?_⟩
  · wram_simp
    rw [← hfr]
    exact hld
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

end TrimZ

/-! ### `add`, `sub`, `neg`, `smul` and `shift` over `ℤ` through the linear operation -/

namespace AxpyZ

/-- The empty integer list is a view at any address below `f`. -/
theorem view_nil {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} (hq : q < f) : IntView w m q [] f :=
  ⟨by simpa using hq, fun i hi => absurd hi (by simp)⟩

/-- **Sum** `add a b = axpyL a 1 b 0` through `AxpyZ`: a pointer to the integer `1` in `pc` and
`0` in `kk`. -/
theorem exec_add {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {a b : List ℤ} {f Ka Kb : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hk : x.regs kk = 0)
    (ha : IntView w x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : IntView w x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hc : IntAt w x.mem (x.regs pc) 1 f) (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc (add a b).length Ka Kb 1)) :
    ∃ y, ExecWithin w program x y (time (add a b).length Ka Kb 1) ∧
      y.regs res = f ∧ IntListAt w y.mem f (add a b) (y.regs frontier) ∧
      IntListAbove w y.mem f (add a b) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (add a b).length Ka Kb 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pc = x.regs pc ∧ y.regs kk = 0 ∧ y.regs beta = radix w := by
  rw [PolyW.add_eq_axpyL] at hfit ⊢
  exact exec hw x hbeta hf hk ha hla hb hlb hc hKa hKb (by norm_num) hfit

/-- **Difference** `sub a b = axpyL a (-1) b 0` through `AxpyZ`: a pointer to the integer `-1` in
`pc` and `0` in `kk`. -/
theorem exec_sub {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {a b : List ℤ} {f Ka Kb : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hk : x.regs kk = 0)
    (ha : IntView w x.mem (x.regs pa) a f) (hla : x.regs la = a.length)
    (hb : IntView w x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hc : IntAt w x.mem (x.regs pc) (-1) f) (hKa : IntListBound a Ka) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc (sub a b).length Ka Kb 1)) :
    ∃ y, ExecWithin w program x y (time (sub a b).length Ka Kb 1) ∧
      y.regs res = f ∧ IntListAt w y.mem f (sub a b) (y.regs frontier) ∧
      IntListAbove w y.mem f (sub a b) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (sub a b).length Ka Kb 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = a.length ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pc = x.regs pc ∧ y.regs kk = 0 ∧ y.regs beta = radix w := by
  rw [PolyW.sub_eq_axpyL] at hfit ⊢
  exact exec hw x hbeta hf hk ha hla hb hlb hc hKa hKb (by norm_num) hfit

/-- **Scalar multiple** `smul c b = axpyL [] c b 0` through `AxpyZ`: `0` in `la` and `kk`, `pa`
below the frontier. -/
theorem exec_smul {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {b : List ℤ} {c : ℤ} {f Kb Kc : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hk : x.regs kk = 0)
    (hpa : x.regs pa < f) (hla : x.regs la = 0)
    (hb : IntView w x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hc : IntAt w x.mem (x.regs pc) c f) (hKb : IntListBound b Kb) (hKc : c.natAbs < 2 ^ Kc)
    (hfit : Fits w (f + alloc (smul c b).length 0 Kb Kc)) :
    ∃ y, ExecWithin w program x y (time (smul c b).length 0 Kb Kc) ∧
      y.regs res = f ∧ IntListAt w y.mem f (smul c b) (y.regs frontier) ∧
      IntListAbove w y.mem f (smul c b) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (smul c b).length 0 Kb Kc ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = 0 ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pc = x.regs pc ∧ y.regs kk = 0 ∧ y.regs beta = radix w := by
  rw [PolyW.smul_eq_axpyL] at hfit ⊢
  exact exec hw x hbeta hf hk (view_nil hpa) hla hb hlb hc (fun _ h => absurd h (by simp)) hKb
    hKc hfit

/-- **Shift** `shift k b = axpyL [] 1 b k` through `AxpyZ`: `0` in `la`, `k` in `kk`, a pointer to
the integer `1` in `pc`, `pa` below the frontier. -/
theorem exec_shift {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {b : List ℤ} {k f Kb : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hk : x.regs kk = k)
    (hpa : x.regs pa < f) (hla : x.regs la = 0)
    (hb : IntView w x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hc : IntAt w x.mem (x.regs pc) 1 f) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc (shift k b).length 0 Kb 1)) :
    ∃ y, ExecWithin w program x y (time (shift k b).length 0 Kb 1) ∧
      y.regs res = f ∧ IntListAt w y.mem f (shift k b) (y.regs frontier) ∧
      IntListAbove w y.mem f (shift k b) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (shift k b).length 0 Kb 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = 0 ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pc = x.regs pc ∧ y.regs kk = k ∧ y.regs beta = radix w := by
  rw [PolyW.shift_eq_axpyL] at hfit ⊢
  exact exec hw x hbeta hf hk (view_nil hpa) hla hb hlb hc (fun _ h => absurd h (by simp)) hKb
    (by norm_num) hfit

/-- **Negation** `neg b = axpyL [] (-1) b 0` through `AxpyZ`: `0` in `la` and `kk`, a pointer to
the integer `-1` in `pc`, `pa` below the frontier. -/
theorem exec_neg {w : ℕ} (hw : 2 ≤ w) (x : Data 56) {b : List ℤ} {f Kb : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hk : x.regs kk = 0)
    (hpa : x.regs pa < f) (hla : x.regs la = 0)
    (hb : IntView w x.mem (x.regs pb) b f) (hlb : x.regs lb = b.length)
    (hc : IntAt w x.mem (x.regs pc) (-1) f) (hKb : IntListBound b Kb)
    (hfit : Fits w (f + alloc (neg b).length 0 Kb 1)) :
    ∃ y, ExecWithin w program x y (time (neg b).length 0 Kb 1) ∧
      y.regs res = f ∧ IntListAt w y.mem f (neg b) (y.regs frontier) ∧
      IntListAbove w y.mem f (neg b) f (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (neg b).length 0 Kb 1 ∧ (∀ q < f, y.mem q = x.mem q) ∧
      y.regs pa = x.regs pa ∧ y.regs la = 0 ∧ y.regs pb = x.regs pb ∧
      y.regs lb = b.length ∧ y.regs pc = x.regs pc ∧ y.regs kk = 0 ∧ y.regs beta = radix w := by
  rw [PolyW.neg_eq_axpyL] at hfit ⊢
  exact exec hw x hbeta hf hk (view_nil hpa) hla hb hlb hc (fun _ h => absurd h (by simp)) hKb
    (by norm_num) hfit

end AxpyZ

end ShortestVectorLIP.WordRAM
