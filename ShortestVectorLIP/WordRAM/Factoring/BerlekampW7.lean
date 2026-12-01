import ShortestVectorLIP.WordRAM.Factoring.BerlekampW6

/-!
# Berlekamp's algorithm on the word RAM, VII: the Petr–Berlekamp rows

This file continues `BerlekampW6.lean` with the rows `Q_i = X^{ip} mod F`, `i < n`, of the
Petr–Berlekamp matrix of Berlekamp's algorithm ([LLL82, §3], `Factoring/Berlekamp.lean`,
[vzGG, Algorithm 14.31, step 2]), computed as the Level-F function `berlekampRowsAux F R n a₀`
does: `a₀ = 1 mod F`, and `a ← modMonic (mul a R) F` (`MulRes.call`, `ModMonicRes.call`) after
each row, for `R = X^p mod F`. For `R = berlekampXPowMod p F` and `n = deg F` this is
`berlekampRows p F`.

The rows form a list of residue lists (`ResListListAt`): the table at the frontier, then the rows
above it. For a monic `F` every row has fewer than `|F|` coefficients, so one row costs at most
`bodyTime |F| |R| = MulRes.time |F| |R| + ModMonicRes.time (|F| + |R|) |F| + 22` instructions and
`stepAlloc |F| |R| = MulRes.alloc |F| |R| + ModMonicRes.alloc (|F| + |R|)` cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
* [vzGG] J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampW

section Rows

variable {p : ℕ} [Fact p.Prime]

/-- The row `i` of `berlekampRowsAux F R n (modMonic [1] F)`: `i` multiplications by `R` modulo
`F`, from `1 mod F`. -/
def rowIter (F R : List (ZMod p)) (i : ℕ) : List (ZMod p) :=
  (fun b => modMonic (mul b R) F)^[i] (modMonic [1] F)

/-- The first row. -/
theorem rowIter_zero (F R : List (ZMod p)) : rowIter F R 0 = modMonic [1] F := rfl

/-- The next row. -/
theorem rowIter_succ (F R : List (ZMod p)) (i : ℕ) :
    rowIter F R (i + 1) = modMonic (mul (rowIter F R i) R) F :=
  Function.iterate_succ_apply' _ _ _

/-- The rows have at most `deg F` coefficients for a monic `F`. -/
theorem length_rowIter_le {F : List (ZMod p)} (hF : (toPoly F).Monic) (R : List (ZMod p))
    (i : ℕ) : (rowIter F R i).length ≤ deg F := by
  cases i with
  | zero => exact length_modMonic_le hF
  | succ i => rw [rowIter_succ]; exact length_modMonic_le hF

/-- The rows by index. -/
theorem rowsAux_getD (F R : List (ZMod p)) {n i : ℕ} (hi : i < n) :
    (berlekampRowsAux F R n (modMonic [1] F)).getD i [] = rowIter F R i :=
  getD_berlekampRowsAux F R n _ i hi

end Rows

end BerlekampW

namespace BerlekampRowsW

/-- Input: the divisor `F` (a view; preserved). -/
abbrev pF : Fin 78 := 62
/-- Input: the length of `F` (preserved). -/
abbrev lF : Fin 78 := 63
/-- Input: the multiplier `R` (a view; preserved). -/
abbrev pR : Fin 78 := 64
/-- Input: the length of `R` (preserved). -/
abbrev lR : Fin 78 := 65
/-- Input: the number `n` of rows (preserved). -/
abbrev nn : Fin 78 := 66
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 78 := 67
/-- Output: the address of the table of rows. -/
abbrev res : Fin 78 := 68
/-- Constant one. -/
abbrev one : Fin 78 := 69
/-- The frontier. -/
abbrev frontier : Fin 78 := 70
/-- The loop index `i`. -/
abbrev ii : Fin 78 := 71
/-- The current row. -/
abbrev pa : Fin 78 := 72
/-- Its length. -/
abbrev la : Fin 78 := 73
/-- The product of the row with `R`. -/
abbrev pM : Fin 78 := 74
/-- Its length. -/
abbrev lM : Fin 78 := 75
/-- The base of the view of the list `[1]`. -/
abbrev pone : Fin 78 := 76
/-- Address scratch. -/
abbrev addr : Fin 78 := 77

/-- The bank of `ModMonicRes`. -/
theorem h62 : 62 ≤ 78 := by norm_num
/-- The bank of `MulRes`. -/
theorem h35 : 35 ≤ 78 := by norm_num

/-- A register outside the bank of `ModMonicRes`. -/
theorem nb62 (j : Fin 78) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h62 i ≠ j :=
  fun i => natBank_ne h62 hj i

/-- A register outside the bank of `MulRes`. -/
theorem nb35 (j : Fin 78) (hj : 62 ≤ j.val := by decide) : ∀ i, natBank h35 i ≠ j :=
  fun i => natBank_ne h35 (by omega) i

/-- The pointer of the current row into the table. -/
def store : Code .standard 78 := ram[ addr ← res + ii; addr ← addr + one; *addr ← pa ]

/-- The length of the next row, and the next index. -/
def next : Code .standard 78 := ram[ la ← *pa; ii ← ii + one ]

/-- One row: its pointer into the table, then the next row `modMonic (mul a R) F`. -/
def body : Code .standard 78 := ram[
  ⟪store⟫;
  ⟪MulRes.call h35 pa la pR lR pp frontier pM⟫;
  lM ← *pM;
  ⟪ModMonicRes.call h62 pM lM pF lF pp frontier pa⟫;
  ⟪next⟫ ]

/-- **The rows** `berlekampRowsAux F R n (modMonic [1] F)`: the table and the list `[1]` at the
frontier, the first row `1 mod F`, then `n` rows. -/
def program : Code .standard 78 := ram[
  one ← #1;
  res ← frontier; *res ← nn; frontier ← frontier + nn; frontier ← frontier + one;
  pone ← frontier; addr ← pone + one; *addr ← one; frontier ← addr + one;
  ⟪ModMonicRes.call h62 pone one pF lF pp frontier pa⟫;
  la ← *pa; ii ← #0;
  while ii < nn do [ ⟪body⟫ ] ]

/-- The instruction bound of one row, for `F` of length `LF` and `R` of length `LR`. -/
def bodyTime (LF LR : ℕ) : ℕ := MulRes.time LF LR + ModMonicRes.time (LF + LR) LF + 22

/-- The cells allocated by one row. -/
def stepAlloc (LF LR : ℕ) : ℕ := MulRes.alloc LF LR + ModMonicRes.alloc (LF + LR)

/-- The instruction bound for `n` rows. -/
def time (LF LR n : ℕ) : ℕ := n * (bodyTime LF LR + 2) + ModMonicRes.time 1 LF + 22

/-- The cells allocated for `n` rows. -/
def alloc (LF LR n : ℕ) : ℕ := n + 3 + ModMonicRes.alloc 1 + n * stepAlloc LF LR

/-- **Storing the pointer** `A` of the current row into the table cell `R + 1 + k`. -/
theorem store_exec {w : ℕ} (y : Data 78) {R k A : ℕ} (hres : y.regs res = R)
    (hii : y.regs ii = k) (hone : y.regs one = 1) (hpa : y.regs pa = A)
    (hfit : Fits w (R + k + 1)) :
    ∃ z, ExecWithin w store y z 3 ∧ z.mem = Function.update y.mem (R + 1 + k) A ∧
      ∀ r : Fin 78, r ≠ addr → z.regs r = y.regs r := by
  unfold store
  wram_exec [hres, hii, hone, hpa]
  refine ⟨?_, fun r h1 => by wram_simp⟩
  wram_simp
  rw [show R + k + 1 = R + 1 + k by omega]

/-- **The next row.** -/
theorem next_exec {w : ℕ} (y : Data 78) {k A n : ℕ} (hii : y.regs ii = k) (hone : y.regs one = 1)
    (hpa : y.regs pa = A) (hA : y.mem A = n) (hfit : Fits w (k + 1)) :
    ∃ z, ExecWithin w next y z 2 ∧ z.regs ii = k + 1 ∧ z.regs la = n ∧ z.mem = y.mem ∧
      ∀ r : Fin 78, r ≠ ii → r ≠ la → z.regs r = y.regs r := by
  unfold next
  wram_exec [hii, hone, hpa, hA]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun r h1 h2 => by wram_simp⟩

/-- The registers that keep their values through the loop. -/
def Fixed (PF LF PR LR n p R : ℕ) (y : Data 78) : Prop :=
  y.regs pF = PF ∧ y.regs lF = LF ∧ y.regs pR = PR ∧ y.regs lR = LR ∧ y.regs nn = n ∧
    y.regs pp = p ∧ y.regs res = R ∧ y.regs one = 1

/-- The fixed registers are those numbered `62, …, 69`. -/
theorem Fixed.frame {PF LF PR LR n p R : ℕ} {y z : Data 78} (h : Fixed PF LF PR LR n p R y)
    (hz : ∀ r : Fin 78, 62 ≤ r.val → r.val < 70 → z.regs r = y.regs r) :
    Fixed PF LF PR LR n p R z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(hz pF (by decide) (by decide)).trans h1, (hz lF (by decide) (by decide)).trans h2,
    (hz pR (by decide) (by decide)).trans h3, (hz lR (by decide) (by decide)).trans h4,
    (hz nn (by decide) (by decide)).trans h5, (hz pp (by decide) (by decide)).trans h6,
    (hz res (by decide) (by decide)).trans h7, (hz one (by decide) (by decide)).trans h8⟩

/-- A register numbered below `k` is not a register numbered at least `k`. -/
theorem ne_of_val_lt {r s : Fin 78} {k : ℕ} (hr : r.val < k) (hs : k ≤ s.val := by decide) :
    r ≠ s := by
  intro h
  rw [h] at hr
  omega

/-- The loop invariant after `k` rows. -/
def Inv {p : ℕ} [Fact p.Prime] (PF PR n R0 E : ℕ) (f : ℕ) (M₀ : ℕ → ℕ) (F R : List (ZMod p))
    (k : ℕ) (y : Data 78) : Prop :=
  Fixed PF F.length PR R.length n p f y ∧
    y.regs la = (BerlekampW.rowIter F R k).length ∧ f + n + 3 ≤ y.regs pa ∧
    ResListAt y.mem (y.regs pa) (BerlekampW.rowIter F R k) (y.regs frontier) ∧
    y.regs frontier ≤ R0 + k * E ∧ (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = n ∧
    BerlekampW.TablePrefix y.mem f n (berlekampRowsAux F R n (modMonic [1] F)) k
      (y.regs frontier)

set_option maxHeartbeats 1000000 in
/-- **One row** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {PF PR n R0 f : ℕ}
    {M₀ : ℕ → ℕ} {F R : List (ZMod p)} (hFm : (toPoly F).Monic) (hFv : ResView M₀ PF F f)
    (hRv : ResView M₀ PR R f)
    (hfit : Fits w (R0 + n * stepAlloc F.length R.length)) (y : Data 78)
    (hy : Inv PF PR n R0 (stepAlloc F.length R.length) f M₀ F R (y.regs ii) y)
    (hk : y.regs ii < n) :
    ∃ z, ExecWithin w body y z (bodyTime F.length R.length) ∧
      Inv PF PR n R0 (stepAlloc F.length R.length) f M₀ F R (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨hfix, hla, hfa, ha, hF2, hM, hlen, hT⟩ := hy
  have hfix' := hfix
  obtain ⟨hpF, hlF, hpR, hlR, hnn, hpp, hres, hone⟩ := hfix'
  obtain ⟨k, hkv⟩ : ∃ k, y.regs ii = k := ⟨_, rfl⟩
  rw [hkv] at hk hla ha hF2 hT ⊢
  obtain ⟨A, hA⟩ : ∃ A, y.regs pa = A := ⟨_, rfl⟩
  obtain ⟨Fk, hFk⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  rw [hA, hFk] at ha
  rw [hA] at hfa
  rw [hFk] at hF2 hT
  have hrow := BerlekampW.length_rowIter_le hFm R k
  have hdegF : deg F < F.length := BerlekampW.deg_lt_length_of_monic hFm
  have hAF : A + (BerlekampW.rowIter F R k).length < Fk := ha.1
  have hfFk : f + n + 3 ≤ Fk := by omega
  have hkn : (k + 1) * stepAlloc F.length R.length ≤ n * stepAlloc F.length R.length :=
    Nat.mul_le_mul_right _ hk
  have hsucc : (k + 1) * stepAlloc F.length R.length =
      k * stepAlloc F.length R.length + stepAlloc F.length R.length := by ring
  have hEv : stepAlloc F.length R.length =
      MulRes.alloc F.length R.length + ModMonicRes.alloc (F.length + R.length) := rfl
  have hMlen : (mul (BerlekampW.rowIter F R k) R).length ≤ F.length + R.length := by
    have := length_mul_le (BerlekampW.rowIter F R k) R
    omega
  have hEa := BerlekampW.mul_alloc_mono (show (BerlekampW.rowIter F R k).length ≤ F.length
    by omega) (le_refl R.length)
  have hEm := BerlekampW.modMonic_alloc_mono hMlen
  have hTa := BerlekampW.mul_time_mono (show (BerlekampW.rowIter F R k).length ≤ F.length
    by omega) (le_refl R.length)
  have hTm := BerlekampW.modMonic_time_mono hMlen (le_refl F.length)
  have hfk : Fits w (f + k + 1) := hfit.of_le (by omega)
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (store_exec y hres hkv hone hA hfk) with y₁ ⟨h₁m, h₁r⟩
  have g₁ : ∀ r : Fin 78, 62 ≤ r.val → r.val < 77 → y₁.regs r = y.regs r :=
    fun r _ h2 => h₁r r (ne_of_val_lt h2)
  have hT₁ : BerlekampW.TablePrefix y₁.mem f n (berlekampRowsAux F R n (modMonic [1] F))
      (k + 1) Fk := by
    rw [h₁m]
    exact hT.push (by rw [length_berlekampRowsAux]; exact hk) hk (Or.inr (by omega))
      (by rw [BerlekampW.rowsAux_getD F R hk]; exact ha)
  have hupd : ∀ a, a < f ∨ (f + n < a ∧ a < Fk) → a ≠ f + 1 + k := fun a ha => by omega
  have hav : ResView y₁.mem A (BerlekampW.rowIter F R k) Fk := by
    rw [h₁m]
    exact (BerlekampW.resListAt_update ha (by omega)).toView
  have hFv₁ : ResView y₁.mem PF F Fk := by
    rw [h₁m]
    exact (hFv.mono_mem fun a ha => by rw [Function.update_of_ne (by omega), hM a ha]).mono
      (by omega)
  have hRv₁ : ResView y₁.mem PR R Fk := by
    rw [h₁m]
    exact (hRv.mono_mem fun a ha => by rw [Function.update_of_ne (by omega), hM a ha]).mono
      (by omega)
  refine WP.seq ?_
  wram_call (MulRes.call_exec h35 (nb35 la) (nb35 pR) (nb35 lR) (nb35 pp) (nb35 frontier)
    (nb35 pM) (by decide) hp hp1 y₁ (a := BerlekampW.rowIter F R k) (b := R) (f := Fk)
    (by rw [g₁ frontier (by decide) (by decide), hFk])
    (by rw [g₁ pp (by decide) (by decide), hpp])
    (by rw [g₁ pa (by decide) (by decide), hA]; exact hav)
    (by rw [g₁ la (by decide) (by decide), hla])
    (by rw [g₁ pR (by decide) (by decide), hpR]; exact hRv₁)
    (by rw [g₁ lR (by decide) (by decide), hlR]) (hfit.of_le (by omega)))
    with y₂ ⟨h₂M, h₂list, h₂F, h₂m, h₂r⟩
  have g₂ : ∀ r : Fin 78, 62 ≤ r.val → r ≠ pM → r ≠ frontier → y₂.regs r = y₁.regs r :=
    fun r hr h1 h2 => h₂r r (nb35 r hr) h1 h2
  obtain ⟨PM, hPM⟩ : ∃ P, y₂.regs pM = P := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hPM, hF₂] at h₂list
  rw [hPM] at h₂M
  rw [hF₂] at h₂F
  have hPMF : PM + (mul (BerlekampW.rowIter F R k) R).length < F₂ := h₂list.1
  have hFkF2 : Fk < F₂ := by omega
  wram_exec [hPM, h₂list.2.1]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (ModMonicRes.call_exec h62 (nb62 lM) (nb62 pF) (nb62 lF) (nb62 pp) (nb62 frontier)
    (nb62 pa) (by decide) hp hp1 y₃ (a := mul (BerlekampW.rowIter F R k) R) (b := F) (f := F₂)
    (by subst hy₃; wram_simp [hF₂])
    (by subst hy₃; wram_simp; rw [g₂ pp (by decide) (by decide) (by decide),
      g₁ pp (by decide) (by decide), hpp])
    (by rw [em₃]; subst hy₃; wram_simp [hPM]; exact h₂list.toView)
    (by subst hy₃; wram_simp)
    (by rw [em₃]; subst hy₃; wram_simp; rw [g₂ pF (by decide) (by decide) (by decide),
          g₁ pF (by decide) (by decide), hpF]
        exact (hFv₁.mono_mem fun a ha => h₂m a ha).mono (by omega))
    (by subst hy₃; wram_simp; rw [g₂ lF (by decide) (by decide) (by decide),
      g₁ lF (by decide) (by decide), hlF])
    (hfit.of_le (by omega)))
    with y₄ ⟨h₄A, h₄list, h₄F, h₄m, h₄r⟩
  have g₄ : ∀ r : Fin 78, 62 ≤ r.val → r ≠ pa → r ≠ frontier → y₄.regs r = y₃.regs r :=
    fun r hr h1 h2 => h₄r r (nb62 r hr) h1 h2
  rw [← BerlekampW.rowIter_succ] at h₄list
  have hF2F4 : F₂ < y₄.regs frontier := by have := h₄list.1; omega
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  wram_call (next_exec y₄ (k := k) (A := y₄.regs pa)
    (n := (BerlekampW.rowIter F R (k + 1)).length)
    (by rw [g₄ ii (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
        rw [g₂ ii (by decide) (by decide) (by decide), g₁ ii (by decide) (by decide), hkv])
    (by rw [g₄ one (by decide) (by decide) (by decide)]; subst hy₃; wram_simp
        rw [g₂ one (by decide) (by decide) (by decide), g₁ one (by decide) (by decide), hone])
    rfl h₄list.2.1 hfk1)
    with z ⟨hzii, hzla, hzm, hzr⟩
  have hthru : ∀ r : Fin 78, 62 ≤ r.val → r.val < 70 → z.regs r = y.regs r := by
    intro r hr h2
    have hlM : r ≠ lM := ne_of_val_lt h2
    rw [hzr r (ne_of_val_lt h2) (ne_of_val_lt h2), g₄ r hr (ne_of_val_lt h2) (ne_of_val_lt h2)]
    subst hy₃
    wram_simp
    rw [g₂ r hr (ne_of_val_lt h2) (ne_of_val_lt h2), g₁ r hr (by omega)]
  have hzA : z.regs pa = y₄.regs pa := hzr pa (by decide) (by decide)
  have hzF : z.regs frontier = y₄.regs frontier := hzr frontier (by decide) (by decide)
  have hmem : ∀ a < Fk, z.mem a = y₁.mem a := fun a ha => by
    rw [hzm, h₄m a (by omega), em₃, h₂m a ha]
  refine ⟨?_, ⟨hfix.frame hthru, hzla, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_⟩, hzii⟩
  · unfold bodyTime
    omega
  · rw [hzA]
    omega
  · rw [hzA, hzF, hzm]
    exact h₄list
  · rw [hzF]
    omega
  · rw [hmem a (by omega), h₁m, Function.update_of_ne (by omega), hM a ha]
  · rw [hmem f (by omega), h₁m, Function.update_of_ne (by omega), hlen]
  · rw [hzF]
    exact (hT₁.mono_mem fun a ha => hmem a ha).mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **The rows on the word RAM.** For a monic `F` and a list `R` (views at `pF`, `pR` below the
frontier `f`, with their lengths in `lF`, `lR`), `n` in `nn` and a prime `p < radix w` in `pp`,
the program writes `berlekampRowsAux F R n (modMonic [1] F)` at `f` (a `ResListListAt`), leaves
`f` in `res` and moves the frontier by at most `alloc |F| |R| n`, within `time |F| |R| n`
instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 78) {F R : List (ZMod p)}
    {n f : ℕ} (hFm : (toPoly F).Monic) (hf : x.regs frontier = f) (hpp : x.regs pp = p)
    (hFv : ResView x.mem (x.regs pF) F f) (hlF : x.regs lF = F.length)
    (hRv : ResView x.mem (x.regs pR) R f) (hlR : x.regs lR = R.length) (hn : x.regs nn = n)
    (hfit : Fits w (f + alloc F.length R.length n)) :
    ∃ y, ExecWithin w program x y (time F.length R.length n) ∧ y.regs res = f ∧
      ResListListAt y.mem f (berlekampRowsAux F R n (modMonic [1] F)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc F.length R.length n ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pF = x.regs pF ∧ y.regs lF = F.length ∧
      y.regs pR = x.regs pR ∧ y.regs lR = R.length ∧ y.regs nn = n ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  obtain ⟨PF, hPF⟩ : ∃ P, x.regs pF = P := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ P, x.regs pR = P := ⟨_, rfl⟩
  rw [hPF] at hFv ⊢
  rw [hPR] at hRv ⊢
  have hPFf := hFv.1
  have hPRf := hRv.1
  have hallocv : alloc F.length R.length n =
      n + 3 + ModMonicRes.alloc 1 + n * stepAlloc F.length R.length := rfl
  have hf3 : Fits w (f + n + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update (Function.update x.mem f n) (f + n + 1 + 1) 1 := by
    subst hx₁
    simp only [Data.write_mem, Data.set_mem]
  have hmem₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hFv₁ : ResView x₁.mem PF F (f + n + 1 + 1 + 1) :=
    (hFv.mono_mem hmem₁).mono (by omega)
  wram_call (ModMonicRes.call_exec h62 (nb62 one) (nb62 pF) (nb62 lF) (nb62 pp) (nb62 frontier)
    (nb62 pa) (by decide) hp hp1 x₁ (a := ([1] : List (ZMod p))) (b := F)
    (f := f + n + 1 + 1 + 1)
    (by subst hx₁; wram_simp [hf, hn]) (by subst hx₁; wram_simp [hpp])
    (by
      have hv : x₁.regs pone = f + n + 1 := by subst hx₁; wram_simp [hf, hn]
      rw [hv, em₁]
      exact BerlekampW.resView_one (Function.update_self _ _ _) (by omega))
    (by subst hx₁; wram_simp; rfl)
    (by subst hx₁; wram_simp [hPF]; exact hFv₁ |>.mono_mem fun a _ => rfl)
    (by subst hx₁; wram_simp [hlF]) (hfit.of_le (by simp only [List.length_singleton]; omega)))
    with x₂ ⟨h₂A, h₂list, h₂F, h₂m, h₂r⟩
  simp only [List.length_singleton] at h₂F
  obtain ⟨R0, hR0⟩ : ∃ R, x₂.regs frontier = R := ⟨_, rfl⟩
  rw [hR0] at h₂list h₂F
  have g₂ : ∀ r : Fin 78, 62 ≤ r.val → r ≠ pa → r ≠ frontier → x₂.regs r = x₁.regs r :=
    fun r hr h1 h2 => h₂r r (nb62 r hr) h1 h2
  have hfR : f + n + 3 ≤ x₂.regs pa := by omega
  have hR0f : f + n + 3 ≤ R0 := by have := h₂list.1; omega
  wram_exec [h₂A, h₂list.2.1]
  refine WP.name fun x₃ hx₃ => ?_
  have hi₀ : x₃.regs ii = 0 := by subst hx₃; wram_simp
  have e₁ : Fixed PF F.length PR R.length n p f x₃ := by
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;>
      rw [g₂ _ (by decide) (by decide) (by decide)] <;> subst hx₁ <;>
      wram_simp [hPF, hlF, hPR, hlR, hn, hpp, hf]
  have e₂ : x₃.regs pa = x₂.regs pa := by subst hx₃; wram_simp
  have e₃ : x₃.regs frontier = R0 := by subst hx₃; wram_simp [hR0]
  have e₄ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have e₅ : x₃.regs la = (BerlekampW.rowIter F R 0).length := by
    subst hx₃
    wram_simp
    rfl
  have hI : Inv PF PR n R0 (stepAlloc F.length R.length) f x.mem F R (x₃.regs ii) x₃ := by
    rw [hi₀]
    refine ⟨e₁, e₅, by rw [e₂]; exact hfR, by rw [e₂, e₃, e₄]; exact h₂list, by rw [e₃]; omega,
      fun a ha => by rw [e₄, h₂m a (by omega), hmem₁ a ha], ?_, ?_⟩
    · rw [e₄, h₂m f (by omega), em₁, Function.update_of_ne (by omega), Function.update_self]
    · rw [e₃, e₄]
      exact BerlekampW.TablePrefix.empty _ (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := bodyTime F.length R.length) (body := body)
    (fun k y => Inv PF PR n R0 (stepAlloc F.length R.length) f x.mem F R k y)
    (fun y hy => hy.1.2.2.2.2.1)
    (fun y hy hk => body_step hp hFm hFv hRv (hfit.of_le (by omega)) y hy hk)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfix', -, -, -, hF2', hM', hlen', hT'⟩ := hyI
  obtain ⟨hpF', hlF', hpR', hlR', hnn', hpp', hres', -⟩ := hfix'
  have hL : (berlekampRowsAux F R n (modMonic [1] F)).length = n := length_berlekampRowsAux _ _ _ _
  have hT'' : BerlekampW.TablePrefix y.mem f n (berlekampRowsAux F R n (modMonic [1] F))
      (berlekampRowsAux F R n (modMonic [1] F)).length (y.regs frontier) := by
    rw [hL]
    exact hT'
  refine ⟨?_, hres', hT''.toResListListAt (by rw [hlen', hL]), by have := hT'.2.2.1; omega,
    by omega, hM', hpF', hlF', hpR', hlR', hnn', hpp'⟩
  simp only [List.length_singleton]
  unfold time
  omega

/-- Call `BerlekampRowsW.program` in the bank `0, …, 77` of a file of `m ≥ 78` registers. -/
def call {m : ℕ} (h : 78 ≤ m) (rF rlF rR rlR rn rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bF := g pF; let blF := g lF; let bR := g pR; let blR := g lR; let bn := g nn
  let bp := g pp; let bfr := g frontier; let bres := g res
  ram[ bF ← rF; blF ← rlF; bR ← rR; blR ← rlR; bn ← rn; bp ← rp; bfr ← rfr;
    ⟪program.rename g⟫; rres ← bres; rfr ← bfr ]

/-- **Calling the rows.** `BerlekampRowsW.exec` through `call`, for caller registers outside the
bank: the table of `berlekampRowsAux F R n (modMonic [1] F)` at the frontier `f`, its address in
`rres`, the new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 78 ≤ m) {rF rlF rR rlR rn rp rfr rres : Fin m}
    (hrlF : ∀ i, natBank h i ≠ rlF) (hrR : ∀ i, natBank h i ≠ rR)
    (hrlR : ∀ i, natBank h i ≠ rlR) (hrn : ∀ i, natBank h i ≠ rn)
    (hrp : ∀ i, natBank h i ≠ rp) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {F R : List (ZMod p)} {n f : ℕ} (hFm : (toPoly F).Monic)
    (hf : x.regs rfr = f) (hpp : x.regs rp = p) (hFv : ResView x.mem (x.regs rF) F f)
    (hlF : x.regs rlF = F.length) (hRv : ResView x.mem (x.regs rR) R f)
    (hlR : x.regs rlR = R.length) (hn : x.regs rn = n)
    (hfit : Fits w (f + alloc F.length R.length n)) :
    ∃ y, ExecWithin w (call h rF rlF rR rlR rn rp rfr rres) x y
        (time F.length R.length n + 9) ∧ y.regs rres = f ∧
      ResListListAt y.mem f (berlekampRowsAux F R n (modMonic [1] F)) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc F.length R.length n ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pF) = x.regs rF := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h lF) = F.length := by subst hx₁; wram_simp [hlF]
  have e₃ : x₁.regs (natBank h pR) = x.regs rR := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h lR) = R.length := by subst hx₁; wram_simp [hlR]
  have e₅ : x₁.regs (natBank h nn) = n := by subst hx₁; wram_simp [hn]
  have e₆ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₇ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (F := F) (R := R) (n := n) (f := f) hFm e₇ e₆
    (by show ResView x₁.mem (x₁.regs (natBank h pF)) F f; rw [em₁, e₁]; exact hFv) e₂
    (by show ResView x₁.mem (x₁.regs (natBank h pR)) R f; rw [em₁, e₃]; exact hRv) e₄ e₅ hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hF1, hF2, hmem, -, -, -, -, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, by wram_simp; exact hlist, by wram_simp; exact hF1,
    by wram_simp; exact hF2, fun a ha => by wram_simp; rw [hmem a ha, em₁],
    fun j hj h1 h2 => ?_⟩
  wram_simp
  rw [hout j hj, ex j hj]

end BerlekampRowsW

end ShortestVectorLIP.WordRAM
