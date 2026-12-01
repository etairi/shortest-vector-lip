import ShortestVectorLIP.WordRAM.Factoring.BerlekampW2

/-!
# Berlekamp's algorithm on the word RAM, III: one elimination step

This file continues `BerlekampW2.lean` with the elimination step `berlekampKerStep φ B` of the
kernel computation of Berlekamp's algorithm ([LLL82, §3], `Factoring/Berlekamp.lean`), for the
functional `φ = berlekampPhi Q j`.

`BerlekampKerStepW.program` scans the vectors `B` (a `ResListListAt`) once. With the pivot
`t = kerPivot φ B` (the first `b` with `φ b ≠ 0`), the entries before `t` are kept: their
pointers are copied into the new table; the pivot is dropped, after its inverse `(φ b)⁻¹`
(`InvRes.call`) is recorded; every later `c` becomes `c − (φ c / φ b) b = axpyL c (−φ c / φ b) b 0`
at the frontier (`AxpyRes.call`). A flag register records whether the pivot has been met. Each
vector costs one call of `φ_j` (`BerlekampPhiW.call`). The output table lies at the frontier and
has room for `|B|` entries; its entries lie outside it (`BerlekampW.TablePrefix`).

## Costs

For `|Q|` rows, `|B| = N` vectors of length at most `L` and the prime `p`, one vector costs at most
`bodyTime |Q| L p = (26 |Q| + 17) + (29 L + 13) + (5 p + 10) + 30` instructions, the step
`time |Q| N L p = N (bodyTime |Q| L p + 2) + 12` instructions and `alloc N L = N + 1 + N (L + 1)`
cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring Polynomial

namespace BerlekampKerStepW

/-- Input: the rows `Q` (preserved). -/
abbrev pq : Fin 39 := 18
/-- Input: the index `j` of the functional (preserved). -/
abbrev jj : Fin 39 := 19
/-- Input: the vectors `B` (preserved). -/
abbrev pB : Fin 39 := 20
/-- Input: the prime `p` (preserved). -/
abbrev pp : Fin 39 := 21
/-- Output: the address of the new table. -/
abbrev res : Fin 39 := 22
/-- Constant one. -/
abbrev one : Fin 39 := 23
/-- Constant zero. -/
abbrev zero : Fin 39 := 24
/-- The number of vectors. -/
abbrev nB : Fin 39 := 25
/-- The loop index. -/
abbrev ii : Fin 39 := 26
/-- The number of entries of the new table written so far. -/
abbrev cnt : Fin 39 := 27
/-- The flag: `1` once the pivot is met. -/
abbrev found : Fin 39 := 28
/-- The pointer to the pivot. -/
abbrev piv : Fin 39 := 29
/-- The length of the pivot. -/
abbrev lpiv : Fin 39 := 30
/-- The representative of `(φ b)⁻¹` for the pivot `b`. -/
abbrev inv : Fin 39 := 31
/-- The frontier. -/
abbrev frontier : Fin 39 := 32
/-- The pointer to the current vector. -/
abbrev cur : Fin 39 := 33
/-- The length of the current vector. -/
abbrev lcur : Fin 39 := 34
/-- The representative of `φ c` for the current vector `c`. -/
abbrev v : Fin 39 := 35
/-- The representative of `−φ c / φ b`. -/
abbrev d : Fin 39 := 36
/-- Address scratch. -/
abbrev addr : Fin 39 := 37
/-- The address of the new vector. -/
abbrev ptr : Fin 39 := 38

/-- The bank of `AxpyRes`. -/
theorem h18 : 18 ≤ 39 := by norm_num
/-- The bank of `BerlekampPhiW`. -/
theorem h16 : 16 ≤ 39 := by norm_num
/-- The bank of `InvRes`. -/
theorem h8 : 8 ≤ 39 := by norm_num

/-- A register outside the bank of `AxpyRes`. -/
theorem nb18 (j : Fin 39) (hj : 18 ≤ j.val := by decide) : ∀ i, natBank h18 i ≠ j :=
  fun i => natBank_ne h18 hj i

/-- A register outside the bank of `BerlekampPhiW`. -/
theorem nb16 (j : Fin 39) (hj : 18 ≤ j.val := by decide) : ∀ i, natBank h16 i ≠ j :=
  fun i => natBank_ne h16 (by omega) i

/-- A register outside the bank of `InvRes`. -/
theorem nb8 (j : Fin 39) (hj : 18 ≤ j.val := by decide) : ∀ i, natBank h8 i ≠ j :=
  fun i => natBank_ne h8 (by omega) i

/-- Load the current vector `c = B[i]` and compute `φ c`. -/
def loadPhi : Code .standard 39 := ram[
  addr ← pB + ii; addr ← addr + one; cur ← *addr; lcur ← *cur;
  ⟪BerlekampPhiW.call h16 pq jj cur lcur pp v⟫ ]

/-- Before the pivot, `φ c = 0`: keep `c` (copy its pointer). -/
def stepKeep : Code .standard 39 := ram[
  addr ← res + cnt; addr ← addr + one; *addr ← cur; cnt ← cnt + one ]

/-- The pivot `b`: record it and the inverse of `φ b`. -/
def stepPivot : Code .standard 39 := ram[
  found ← one; piv ← cur; lpiv ← lcur; ⟪InvRes.call h8 v pp inv⟫ ]

/-- After the pivot `b`: write `c − (φ c / φ b) b = axpyL c (−φ c / φ b) b 0` at the frontier and
its pointer into the table. -/
def stepAfter : Code .standard 39 := ram[
  d ← v * inv; d ← d % pp; d ← pp - d; d ← d % pp;
  ⟪AxpyRes.call h18 cur lcur piv lpiv d zero pp frontier ptr⟫;
  addr ← res + cnt; addr ← addr + one; *addr ← ptr; cnt ← cnt + one ]

/-- The next vector. -/
def incr : Code .standard 39 := ram[ ii ← ii + one ]

/-- One vector. -/
def body : Code .standard 39 := ram[
  ⟪loadPhi⟫;
  if found = one then [ ⟪stepAfter⟫ ] else [
    if v = zero then [ ⟪stepKeep⟫ ] else [ ⟪stepPivot⟫ ] ];
  ⟪incr⟫ ]

/-- **One elimination step** `berlekampKerStep (berlekampPhi Q j) B`: the table at the frontier,
one `body` per vector, then the length of the table. -/
def program : Code .standard 39 := ram[
  one ← #1; zero ← #0; nB ← *pB;
  res ← frontier; frontier ← frontier + nB; frontier ← frontier + one;
  ii ← #0; cnt ← #0; found ← #0;
  while ii < nB do [ ⟪body⟫ ];
  *res ← cnt ]

/-- The instruction bound of one vector, for `Nq` rows, vectors of length at most `L` and the
prime `p`. -/
def bodyTime (Nq L p : ℕ) : ℕ :=
  BerlekampPhiW.time Nq + AxpyRes.time L + InvRes.time p + 30

/-- The instruction bound of the step on `N` vectors. -/
def time (Nq N L p : ℕ) : ℕ := N * (bodyTime Nq L p + 2) + 12

/-- The cells allocated by the step on `N` vectors of length at most `L`. -/
def alloc (N L : ℕ) : ℕ := N + 1 + N * (L + 1)

/-! #### The parts of one iteration -/

/-- **Loading the current vector** `c = B[n]` and computing `φ c`. -/
theorem loadPhi_exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (y : Data 39)
    {A PB n F j : ℕ} {Q B : List (List (ZMod p))}
    (hpq : y.regs pq = A) (hjj : y.regs jj = j) (hpB : y.regs pB = PB) (hpp : y.regs pp = p)
    (hone : y.regs one = 1) (hii : y.regs ii = n) (hn : n < B.length)
    (hQ : ResListListAt y.mem A Q F) (hB : ResListListAt y.mem PB B F) (hfit : Fits w F) :
    ∃ z, ExecWithin w loadPhi y z (BerlekampPhiW.time Q.length + 10) ∧
      z.regs cur = y.mem (PB + 1 + n) ∧ z.regs lcur = (B.getD n []).length ∧
      z.regs v = (berlekampPhi Q j (B.getD n [])).val ∧ z.mem = y.mem ∧
      ∀ r : Fin 39, 18 ≤ r.val → r ≠ addr → r ≠ cur → r ≠ lcur → r ≠ v →
        z.regs r = y.regs r := by
  have hBf := hB.1
  obtain ⟨P, hP⟩ : ∃ P, y.mem (PB + 1 + n) = P := ⟨_, rfl⟩
  have hrow : ResListAt y.mem P (B.getD n []) F := by
    have := BerlekampW.resListListAt_getD hB hn
    rwa [hP] at this
  have hP' : y.mem (PB + n + 1) = P := by rw [show PB + n + 1 = PB + 1 + n by omega, hP]
  have hlen : y.mem P = (B.getD n []).length := hrow.2.1
  have hfa : Fits w (PB + n + 1) := hfit.of_le (by omega)
  unfold loadPhi
  wram_exec [hpB, hii, hone, hP', hlen]
  refine WP.name fun y₁ hy₁ => ?_
  wram_call (BerlekampPhiW.call_exec h16 (nb16 jj) (nb16 cur) (nb16 lcur) (nb16 pp) hp y₁
    (Q := Q) (c := B.getD n []) (j := j) (f := F)
    (by subst hy₁; wram_simp [hpq]; exact hQ) (by subst hy₁; wram_simp [hjj])
    (by subst hy₁; wram_simp; exact hrow.toView) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp [hpp]) hfit)
    with z ⟨hzv, hzm, hzr⟩
  refine ⟨by omega, ?_, ?_, hzv, by rw [hzm]; subst hy₁; rfl, fun r hr h1 h2 h3 h4 => ?_⟩
  · rw [hzr cur (nb16 cur) (by decide), hP]
    subst hy₁
    wram_simp
  · rw [hzr lcur (nb16 lcur) (by decide)]
    subst hy₁
    wram_simp
  · rw [hzr r (fun i => natBank_ne h16 (by omega) i) h4]
    subst hy₁
    wram_simp

/-- **Keeping a vector**: its pointer `P` into the next table cell. -/
theorem stepKeep_exec {w : ℕ} (y : Data 39) {R k P : ℕ} (hres : y.regs res = R)
    (hcnt : y.regs cnt = k) (hcur : y.regs cur = P) (hone : y.regs one = 1)
    (hfit : Fits w (R + k + 1)) :
    ∃ z, ExecWithin w stepKeep y z 4 ∧ z.regs cnt = k + 1 ∧
      z.mem = Function.update y.mem (R + 1 + k) P ∧
      ∀ r : Fin 39, r ≠ addr → r ≠ cnt → z.regs r = y.regs r := by
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold stepKeep
  wram_exec [hres, hcnt, hone, hcur]
  refine ⟨by wram_simp, ?_, fun r h1 h2 => by wram_simp⟩
  wram_simp
  rw [show R + k + 1 = R + 1 + k by omega]

/-- **The pivot**: the flag, the pivot and the inverse of `φ b`. -/
theorem stepPivot_exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (y : Data 39) {c : ZMod p}
    (hv : y.regs v = c.val) (hpp : y.regs pp = p) (hone : y.regs one = 1) :
    ∃ z, ExecWithin w stepPivot y z (InvRes.time p + 6) ∧ z.regs found = 1 ∧
      z.regs piv = y.regs cur ∧ z.regs lpiv = y.regs lcur ∧ z.regs inv = (c⁻¹).val ∧
      z.mem = y.mem ∧
      ∀ r : Fin 39, 18 ≤ r.val → r ≠ found → r ≠ piv → r ≠ lpiv → r ≠ inv →
        z.regs r = y.regs r := by
  unfold stepPivot
  wram_exec [hone]
  refine WP.name fun y₁ hy₁ => ?_
  wram_call (InvRes.call_exec h8 (nb8 pp) hp y₁ (c := c) (by subst hy₁; wram_simp [hv])
    (by subst hy₁; wram_simp [hpp]))
    with z ⟨hzi, hzm, hzr⟩
  refine ⟨by omega, ?_, ?_, ?_, hzi, by rw [hzm]; subst hy₁; rfl, fun r hr h1 h2 h3 h4 => ?_⟩
  · rw [hzr found (nb8 found) (by decide)]
    subst hy₁
    wram_simp
  · rw [hzr piv (nb8 piv) (by decide)]
    subst hy₁
    wram_simp
  · rw [hzr lpiv (nb8 lpiv) (by decide)]
    subst hy₁
    wram_simp
  · rw [hzr r (fun i => natBank_ne h8 (by omega) i) h4]
    subst hy₁
    wram_simp

/-- **After the pivot `b`**: `c − (φ c / φ b) b` at the frontier `F` and its pointer into the next
table cell. -/
theorem stepAfter_exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (y : Data 39)
    {c b : List (ZMod p)} {φc φb : ZMod p} {R k F : ℕ}
    (hv : y.regs v = φc.val) (hinv : y.regs inv = (φb⁻¹).val) (hpp : y.regs pp = p)
    (hzero : y.regs zero = 0) (hone : y.regs one = 1) (hres : y.regs res = R)
    (hcnt : y.regs cnt = k) (hF : y.regs frontier = F)
    (hc : ResView y.mem (y.regs cur) c F) (hlc : y.regs lcur = c.length)
    (hb : ResView y.mem (y.regs piv) b F) (hlb : y.regs lpiv = b.length)
    (hRF : R + k + 1 < F) (hfit : Fits w (F + max c.length b.length + 1)) :
    ∃ z, ExecWithin w stepAfter y z (AxpyRes.time (max c.length b.length) + 18) ∧
      z.regs cnt = k + 1 ∧ z.regs frontier = F + max c.length b.length + 1 ∧
      (∃ M : ℕ → ℕ, (∀ a < F, M a = y.mem a) ∧
        ResListAt M F (sub c (smul (φc / φb) b)) (F + max c.length b.length + 1) ∧
        z.mem = Function.update M (R + 1 + k) F) ∧
      ∀ r : Fin 39, 18 ≤ r.val → r ≠ d → r ≠ ptr → r ≠ frontier → r ≠ addr → r ≠ cnt →
        z.regs r = y.regs r := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have hfp : Fits w p := (radix_fits hw).of_le hp.le
  have hval1 : φc.val * (φb⁻¹).val % p = (φc / φb).val := by
    rw [div_eq_mul_inv, ZMod.val_mul]
  have hval2 : (p - (φc / φb).val) % p = (-(φc / φb)).val := by
    rw [BerlekampW.val_neg_eq]
  have hax : sub c (smul (φc / φb) b) = PolyW.axpyL c (-(φc / φb)) b 0 := by
    rw [← PolyW.sub_shift_smul_eq_axpyL]
    rfl
  have hlen : (PolyW.axpyL c (-(φc / φb)) b 0).length = max c.length b.length := by
    rw [PolyW.length_axpyL, Nat.zero_add]
  have hf1 : Fits w (φc.val * (φb⁻¹).val) :=
    fits_mul_of_lt_radix hp (ZMod.val_lt _) (ZMod.val_lt _)
  have hf2 : Fits w ((φc / φb).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hf3 : Fits w (p - (φc / φb).val) := hfp.of_le (Nat.sub_le _ _)
  have hf4 : Fits w ((-(φc / φb)).val) := fits_of_lt_radix hp (ZMod.val_lt _)
  have hfk : Fits w (R + k + 1) := hfit.of_le (by omega)
  have hfk' : Fits w (k + 1) := hfit.of_le (by omega)
  unfold stepAfter
  wram_exec [hv, hinv, hpp, hval1, hval2]
  refine WP.name fun y₁ hy₁ => ?_
  wram_call (AxpyRes.call_exec h18 (nb18 lcur) (nb18 piv) (nb18 lpiv) (nb18 d) (nb18 zero)
    (nb18 pp) (nb18 frontier) (nb18 ptr) (by decide) hp y₁ (a := c) (b := b)
    (c := -(φc / φb)) (k := 0) (f := F)
    (by subst hy₁; wram_simp [hF]) (by subst hy₁; wram_simp [hpp]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp [hzero]) (by subst hy₁; wram_simp; exact hc)
    (by subst hy₁; wram_simp [hlc]) (by subst hy₁; wram_simp; exact hb)
    (by subst hy₁; wram_simp [hlb]) (by rw [hlen]; exact hfit))
    with y₂ ⟨h₂ptr, h₂list, h₂F, h₂m, h₂r⟩
  rw [hlen] at h₂list h₂F
  rw [← hax] at h₂list
  have g₂ : ∀ r : Fin 39, 18 ≤ r.val → r ≠ ptr → r ≠ frontier → y₂.regs r = y₁.regs r :=
    fun r hr h1 h2 => h₂r r (nb18 r hr) h1 h2
  have k₂ : y₂.regs res = R ∧ y₂.regs cnt = k ∧ y₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide) (by decide) (by decide)] <;> subst hy₁ <;>
      wram_simp [hres, hcnt, hone]
  obtain ⟨k₂res, k₂cnt, k₂one⟩ := k₂
  wram_exec [k₂res, k₂cnt, k₂one, h₂ptr]
  refine ⟨?_, by wram_simp, by wram_simp [h₂F], ⟨y₂.mem, fun a ha => ?_, h₂list, ?_⟩,
    fun r hr h1 h2 h3 h4 h5 => ?_⟩
  · rw [hlen]
    omega
  · rw [h₂m a ha]
    subst hy₁
    rfl
  · wram_simp
    rw [show R + k + 1 = R + 1 + k by omega]
  · wram_simp
    rw [g₂ r hr h2 h3]
    subst hy₁
    wram_simp

/-- **The next vector.** -/
theorem incr_exec {w : ℕ} (y : Data 39) {n : ℕ} (hii : y.regs ii = n) (hone : y.regs one = 1)
    (hfit : Fits w (n + 1)) :
    ∃ z, ExecWithin w incr y z 1 ∧ z.regs ii = n + 1 ∧ z.mem = y.mem ∧
      ∀ r : Fin 39, r ≠ ii → z.regs r = y.regs r := by
  unfold incr
  wram_exec [hii, hone]
  exact ⟨by wram_simp, by wram_simp, fun r h1 => by wram_simp⟩

/-! #### The loop -/

/-- A register numbered below `k` is not a register numbered at least `k`. -/
theorem ne_of_val_lt {r s : Fin 39} {k : ℕ} (hr : r.val < k) (hs : k ≤ s.val := by decide) :
    r ≠ s := by
  intro h
  rw [h] at hr
  omega

/-- The registers that keep their values through the loop. -/
def Fixed (A j PB p R N : ℕ) (y : Data 39) : Prop :=
  y.regs pq = A ∧ y.regs jj = j ∧ y.regs pB = PB ∧ y.regs pp = p ∧ y.regs res = R ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs nB = N

/-- The fixed registers are those numbered `18, …, 25`. -/
theorem Fixed.frame {A j PB p R N : ℕ} {y z : Data 39} (h : Fixed A j PB p R N y)
    (hz : ∀ r : Fin 39, 18 ≤ r.val → r.val < 26 → z.regs r = y.regs r) :
    Fixed A j PB p R N z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(hz pq (by decide) (by decide)).trans h1, (hz jj (by decide) (by decide)).trans h2,
    (hz pB (by decide) (by decide)).trans h3, (hz pp (by decide) (by decide)).trans h4,
    (hz res (by decide) (by decide)).trans h5, (hz one (by decide) (by decide)).trans h6,
    (hz zero (by decide) (by decide)).trans h7, (hz nB (by decide) (by decide)).trans h8⟩

/-- The loop invariant after `n` vectors, for the pivot `t = kerPivot (berlekampPhi Q j) B`: the
`n − [t < n]` first entries of the step are in the table at `R`, the flag says whether `t < n`, and
after the pivot its pointer, length and the inverse of `φ` at it are recorded. -/
def Inv {p : ℕ} [Fact p.Prime] (A j PB R L : ℕ) (M₀ : ℕ → ℕ) (Q B : List (List (ZMod p)))
    (n : ℕ) (y : Data 39) : Prop :=
  Fixed A j PB p R B.length y ∧
    y.regs cnt = (if BerlekampW.kerPivot (berlekampPhi Q j) B < n then n - 1 else n) ∧
    y.regs found = (if BerlekampW.kerPivot (berlekampPhi Q j) B < n then 1 else 0) ∧
    (BerlekampW.kerPivot (berlekampPhi Q j) B < n →
      y.regs piv = M₀ (PB + 1 + BerlekampW.kerPivot (berlekampPhi Q j) B) ∧
      y.regs lpiv = (B.getD (BerlekampW.kerPivot (berlekampPhi Q j) B) []).length ∧
      y.regs inv =
        ((berlekampPhi Q j (B.getD (BerlekampW.kerPivot (berlekampPhi Q j) B) []))⁻¹).val) ∧
    R + B.length + 1 ≤ y.regs frontier ∧ y.regs frontier ≤ R + B.length + 1 + n * (L + 1) ∧
    (∀ a < R, y.mem a = M₀ a) ∧
    BerlekampW.TablePrefix y.mem R B.length (berlekampKerStep (berlekampPhi Q j) B) (y.regs cnt)
      (y.regs frontier)

/-- **One vector** keeps the invariant. -/
theorem body_step {w p : ℕ} [Fact p.Prime] (hp : p < radix w) {A j PB R L : ℕ}
    {M₀ : ℕ → ℕ} {Q B : List (List (ZMod p))} (hQ : ResListListAt M₀ A Q R)
    (hB : ResListListAt M₀ PB B R) (hBL : ∀ c ∈ B, c.length ≤ L)
    (hfit : Fits w (R + alloc B.length L)) (y : Data 39)
    (hy : Inv A j PB R L M₀ Q B (y.regs ii) y) (hn : y.regs ii < B.length) :
    ∃ z, ExecWithin w body y z (bodyTime Q.length L p) ∧
      Inv A j PB R L M₀ Q B (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hfix, hcnt, hfound, hpiv, hF1, hF2, hM, hT⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hcnt hfound hpiv hF2 ⊢
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF1 hF2 hT
  have hfix' := hfix
  obtain ⟨hpq, hjj, hpB, hpp, hres, hone, hzero, hnB⟩ := hfix'
  unfold Inv
  set φ := berlekampPhi Q j with hφ
  set t := BerlekampW.kerPivot φ B with ht
  set O := berlekampKerStep φ B with hO
  set N := B.length with hN
  have hallocv : alloc N L = N + 1 + N * (L + 1) := rfl
  have hnN : (n + 1) * (L + 1) ≤ N * (L + 1) := Nat.mul_le_mul_right _ hn
  have hsucc : (n + 1) * (L + 1) = n * (L + 1) + (L + 1) := by ring
  have hRF : R ≤ F := by omega
  have hQy : ResListListAt y.mem A Q F := (hQ.mono_mem fun a ha => hM a ha).mono hRF
  have hBy : ResListListAt y.mem PB B F := (hB.mono_mem fun a ha => hM a ha).mono hRF
  have hFfit : Fits w F := hfit.of_le (by omega)
  have hBf := hB.1
  have hlenO : O.length = if t < N then N - 1 else N := BerlekampW.length_kerStep φ B
  have htN : t ≤ N := BerlekampW.kerPivot_le φ B
  obtain ⟨Pn, hPn⟩ : ∃ P, M₀ (PB + 1 + n) = P := ⟨_, rfl⟩
  have hrowM : ResListAt M₀ Pn (B.getD n []) R := by
    have := BerlekampW.resListListAt_getD hB hn
    rwa [hPn] at this
  have hrow : ResListAt y.mem Pn (B.getD n []) F :=
    (hrowM.mono_mem fun a ha => hM a ha).mono hRF
  have hPnR : Pn + (B.getD n []).length < R := hrowM.1
  have hyPn : y.mem (PB + 1 + n) = Pn := by rw [hM _ (by omega), hPn]
  have hLn : (B.getD n []).length ≤ L := by
    rw [List.getD_eq_getElem _ _ hn]
    exact hBL _ (List.getElem_mem hn)
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (loadPhi_exec hp y hpq hjj hpB hpp hone hnv hn hQy hBy hFfit)
    with y₁ ⟨h₁cur, h₁lcur, h₁v, h₁m, h₁r⟩
  rw [hyPn] at h₁cur
  rw [← hφ] at h₁v
  have g₁ : ∀ r : Fin 39, 18 ≤ r.val → r.val < 33 → y₁.regs r = y.regs r := fun r h1 h2 =>
    h₁r r h1 (ne_of_val_lt h2) (ne_of_val_lt h2) (ne_of_val_lt h2) (ne_of_val_lt h2)
  have ho1 : y₁.regs one = 1 := by rw [g₁ one (by decide) (by decide), hone]
  have hz1 : y₁.regs zero = 0 := by rw [g₁ zero (by decide) (by decide), hzero]
  have hpp1 : y₁.regs pp = p := by rw [g₁ pp (by decide) (by decide), hpp]
  have hres1 : y₁.regs res = R := by rw [g₁ res (by decide) (by decide), hres]
  have hF1' : y₁.regs frontier = F := by rw [g₁ frontier (by decide) (by decide), hF]
  have hii1 : y₁.regs ii = n := by rw [g₁ ii (by decide) (by decide), hnv]
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  by_cases htn : t < n
  · -- after the pivot
    have hf1 : y₁.regs found = 1 := by
      rw [g₁ found (by decide) (by decide), hfound, ite_eq_left htn]
    have hcnt1 : y₁.regs cnt = n - 1 := by
      rw [g₁ cnt (by decide) (by decide), hcnt, ite_eq_left htn]
    obtain ⟨hpv1, hpv2, hpv3⟩ := hpiv htn
    have htB : t < N := by omega
    have hrowtM : ResListAt M₀ (M₀ (PB + 1 + t)) (B.getD t []) R :=
      BerlekampW.resListListAt_getD hB htB
    have hrowt : ResView y₁.mem (y₁.regs piv) (B.getD t []) F := by
      rw [g₁ piv (by decide) (by decide), hpv1, h₁m]
      exact ((hrowtM.mono_mem fun a ha => hM a ha).mono hRF).toView
    have hLt : (B.getD t []).length ≤ L := by
      rw [List.getD_eq_getElem _ _ htB]
      exact hBL _ (List.getElem_mem htB)
    have hmax : max (B.getD n []).length (B.getD t []).length ≤ L := max_le hLn hLt
    wram_exec [hf1, ho1]
    wram_call (stepAfter_exec hp y₁ (c := B.getD n []) (b := B.getD t [])
      (φc := φ (B.getD n [])) (φb := φ (B.getD t [])) (R := R) (k := n - 1) (F := F) h₁v
      (by rw [g₁ inv (by decide) (by decide), hpv3]) hpp1 hz1 ho1 hres1 hcnt1 hF1'
      (by rw [h₁cur, h₁m]; exact hrow.toView) h₁lcur hrowt
      (by rw [g₁ lpiv (by decide) (by decide), hpv2]) (by omega) (hfit.of_le (by omega)))
      with y₂ ⟨h₂cnt, h₂F, ⟨M, hMy, hMl, h₂m⟩, h₂r⟩
    have g₂ : ∀ r : Fin 39, 18 ≤ r.val → r.val < 32 → r ≠ cnt → y₂.regs r = y₁.regs r :=
      fun r h1 h2 h3 => h₂r r h1 (ne_of_val_lt h2) (ne_of_val_lt h2) (ne_of_val_lt h2)
        (ne_of_val_lt h2) h3
    wram_call (incr_exec y₂ (n := n) (by rw [g₂ ii (by decide) (by decide) (by decide), hii1])
      (by rw [g₂ one (by decide) (by decide) (by decide), ho1]) hfn)
      with z ⟨hzii, hzm, hzr⟩
    have hzF : z.regs frontier = F + max (B.getD n []).length (B.getD t []).length + 1 := by
      rw [hzr frontier (by decide), h₂F]
    have hzcnt : z.regs cnt = n := by rw [hzr cnt (by decide), h₂cnt]; omega
    have hgetO : O.getD (n - 1) [] =
        sub (B.getD n []) (smul (φ (B.getD n []) / φ (B.getD t [])) (B.getD t [])) := by
      have := BerlekampW.kerStep_getD_of_ge φ B (k := n - 1) (by omega) (by omega)
      rwa [show n - 1 + 1 = n by omega] at this
    have hTM : BerlekampW.TablePrefix M R N O (n - 1)
        (F + max (B.getD n []).length (B.getD t []).length + 1) := by
      rw [hcnt, ite_eq_left htn] at hT
      exact (hT.mono_mem fun a ha => by rw [hMy a ha, h₁m]).mono (by omega)
    have hpush := hTM.push (P := F) (by rw [hlenO, ite_eq_left htB]; omega) (by omega)
      (Or.inr hF1) (by rw [hgetO]; exact hMl)
    rw [← h₂m, ← hzm, show n - 1 + 1 = n by omega] at hpush
    refine ⟨?_, ⟨hfix.frame fun r h1 h2 => ?_, ?_, ?_, fun _ => ?_, ?_, ?_, fun a ha => ?_, ?_⟩,
      hzii⟩
    · unfold bodyTime AxpyRes.time InvRes.time BerlekampPhiW.time
      omega
    · rw [hzr r (ne_of_val_lt h2), g₂ r h1 (by omega) (ne_of_val_lt h2), g₁ r h1 (by omega)]
    · rw [hzcnt, ite_eq_left (by omega)]
      omega
    · rw [hzr found (by decide), g₂ found (by decide) (by decide) (by decide), hf1,
        ite_eq_left (by omega)]
    · refine ⟨?_, ?_, ?_⟩
      · rw [hzr piv (by decide), g₂ piv (by decide) (by decide) (by decide),
          g₁ piv (by decide) (by decide), hpv1]
      · rw [hzr lpiv (by decide), g₂ lpiv (by decide) (by decide) (by decide),
          g₁ lpiv (by decide) (by decide), hpv2]
      · rw [hzr inv (by decide), g₂ inv (by decide) (by decide) (by decide),
          g₁ inv (by decide) (by decide), hpv3]
    · rw [hzF]
      omega
    · rw [hzF]
      omega
    · rw [hzm, h₂m, Function.update_of_ne (by omega), hMy a (by omega), h₁m, hM a ha]
    · rw [hzcnt, hzF]
      exact hpush
  · have hf0 : y₁.regs found = 0 := by
      rw [g₁ found (by decide) (by decide), hfound, ite_eq_right htn]
    have hcnt0 : y₁.regs cnt = n := by
      rw [g₁ cnt (by decide) (by decide), hcnt, ite_eq_right htn]
    rw [hcnt, ite_eq_right htn] at hT
    by_cases hv0 : φ (B.getD n []) = 0
    · -- before the pivot: keep the vector
      have hlt : n < t := by
        rcases Nat.lt_or_ge n t with h | h
        · exact h
        · exfalso
          have hteq : t = n := by omega
          have := BerlekampW.phi_kerPivot_ne_zero φ B (by omega)
          rw [← ht, hteq] at this
          exact this hv0
      have hv' : y₁.regs v = 0 := by rw [h₁v, hv0, ZMod.val_zero]
      wram_exec [hf0, ho1, hv', hz1]
      wram_call (stepKeep_exec y₁ (R := R) (k := n) (P := Pn) hres1 hcnt0 h₁cur ho1
        (hfit.of_le (by omega)))
        with y₂ ⟨h₂cnt, h₂m, h₂r⟩
      wram_call (incr_exec y₂ (n := n) (by rw [h₂r ii (by decide) (by decide), hii1])
        (by rw [h₂r one (by decide) (by decide), ho1]) hfn)
        with z ⟨hzii, hzm, hzr⟩
      have hzF : z.regs frontier = F := by
        rw [hzr frontier (by decide), h₂r frontier (by decide) (by decide), hF1']
      have hzcnt : z.regs cnt = n + 1 := by rw [hzr cnt (by decide), h₂cnt]
      have hgetO : O.getD n [] = B.getD n [] := BerlekampW.kerStep_getD_of_lt φ B hlt
      have hpush := hT.push (P := Pn)
        (by rw [hlenO]; split_ifs <;> omega) (by omega)
        (Or.inl (by rw [hgetO]; exact hPnR)) (by rw [hgetO]; exact hrow)
      rw [← h₁m, ← h₂m, ← hzm] at hpush
      refine ⟨?_, ⟨hfix.frame fun r h1 h2 => ?_, ?_, ?_, fun h => absurd h (by omega), ?_, ?_,
        fun a ha => ?_, ?_⟩, hzii⟩
      · unfold bodyTime AxpyRes.time InvRes.time BerlekampPhiW.time
        omega
      · rw [hzr r (ne_of_val_lt h2), h₂r r (ne_of_val_lt h2) (ne_of_val_lt h2),
          g₁ r h1 (by omega)]
      · rw [hzcnt, ite_eq_right (by omega)]
      · rw [hzr found (by decide), h₂r found (by decide) (by decide), hf0,
          ite_eq_right (by omega)]
      · rw [hzF]
        omega
      · rw [hzF]
        omega
      · rw [hzm, h₂m, Function.update_of_ne (by omega), h₁m, hM a ha]
      · rw [hzcnt, hzF]
        exact hpush
    · -- the pivot
      have hteq : t = n := by
        rcases Nat.lt_or_ge n t with h | h
        · exact absurd (BerlekampW.phi_eq_zero_of_lt_kerPivot φ B h) hv0
        · omega
      have hvne : (φ (B.getD n [])).val ≠ 0 := fun h => hv0 ((ZMod.val_eq_zero _).1 h)
      wram_exec [hf0, ho1, h₁v, hz1, hvne]
      wram_call (stepPivot_exec hp y₁ (c := φ (B.getD n [])) h₁v hpp1 ho1)
        with y₂ ⟨h₂found, h₂piv, h₂lpiv, h₂inv, h₂m, h₂r⟩
      have g₂ : ∀ r : Fin 39, 18 ≤ r.val → r.val < 28 → y₂.regs r = y₁.regs r :=
        fun r h1 h2 => h₂r r h1 (ne_of_val_lt h2) (ne_of_val_lt h2) (ne_of_val_lt h2)
          (ne_of_val_lt h2)
      wram_call (incr_exec y₂ (n := n) (by rw [g₂ ii (by decide) (by decide), hii1])
        (by rw [g₂ one (by decide) (by decide), ho1]) hfn)
        with z ⟨hzii, hzm, hzr⟩
      have hzF : z.regs frontier = F := by
        rw [hzr frontier (by decide), h₂r frontier (by decide) (by decide) (by decide)
          (by decide) (by decide), hF1']
      have hzcnt : z.regs cnt = n := by
        rw [hzr cnt (by decide), g₂ cnt (by decide) (by decide), hcnt0]
      refine ⟨?_, ⟨hfix.frame fun r h1 h2 => ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, ?_, ?_,
        fun a ha => ?_, ?_⟩, hzii⟩
      · unfold bodyTime AxpyRes.time InvRes.time BerlekampPhiW.time
        omega
      · rw [hzr r (ne_of_val_lt h2), g₂ r h1 (by omega), g₁ r h1 (by omega)]
      · rw [hzcnt, ite_eq_left (by omega)]
        omega
      · rw [hzr found (by decide), h₂found, ite_eq_left (by omega)]
      · rw [hzr piv (by decide), h₂piv, h₁cur, hteq, hPn]
      · rw [hzr lpiv (by decide), h₂lpiv, h₁lcur, hteq]
      · rw [hzr inv (by decide), h₂inv, hteq]
      · rw [hzF]
        omega
      · rw [hzF]
        omega
      · rw [hzm, h₂m, h₁m, hM a ha]
      · rw [hzcnt, hzF, hzm, h₂m, h₁m]
        exact hT

/-- **One elimination step on the word RAM.** For rows `Q` at `pq` and vectors `B` at `pB` (lists
of residue lists below the frontier `f`), all vectors of length at most `L`, an index `j` in `jj`
and a prime `p < radix w` in `pp`, the program writes `berlekampKerStep (berlekampPhi Q j) B` at
`f` (a `ResListListAt`, reusing the vectors before the pivot), leaves `f` in `res` and moves the
frontier by at most `alloc |B| L = |B| + 1 + |B| (L + 1)`, within `time |Q| |B| L p` instructions.
Memory below `f` and the input registers are unchanged. -/
theorem exec {w p : ℕ} [Fact p.Prime] (hp : p < radix w) (x : Data 39)
    {Q B : List (List (ZMod p))} {j f L : ℕ} (hf : x.regs frontier = f)
    (hQ : ResListListAt x.mem (x.regs pq) Q f) (hj : x.regs jj = j)
    (hB : ResListListAt x.mem (x.regs pB) B f) (hBL : ∀ c ∈ B, c.length ≤ L)
    (hpp : x.regs pp = p) (hfit : Fits w (f + alloc B.length L)) :
    ∃ y, ExecWithin w program x y (time Q.length B.length L p) ∧ y.regs res = f ∧
      ResListListAt y.mem f (berlekampKerStep (berlekampPhi Q j) B) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc B.length L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pq = x.regs pq ∧ y.regs jj = j ∧
      y.regs pB = x.regs pB ∧ y.regs pp = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨A, hA⟩ : ∃ A, x.regs pq = A := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ P, x.regs pB = P := ⟨_, rfl⟩
  rw [hA] at hQ ⊢
  rw [hPB] at hB ⊢
  have hw : 2 ≤ w := AxpyRes.two_le_of_lt_radix hp
  have h1 : Fits w 1 := fits_one (by omega)
  have hallocv : alloc B.length L = B.length + 1 + B.length * (L + 1) := rfl
  have hnB : x.mem PB = B.length := hB.2.1
  have hBf := hB.1
  have hf1 : Fits w (f + B.length + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPB, hf, hnB]
  refine WP.name fun x₀ hx₀ => ?_
  have e₁ : Fixed A j PB p f B.length x₀ := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hA, hj, hPB, hpp, hf, hnB]
  have e₂ : x₀.regs cnt = 0 := by subst hx₀; wram_simp
  have e₃ : x₀.regs found = 0 := by subst hx₀; wram_simp
  have e₄ : x₀.regs frontier = f + B.length + 1 := by subst hx₀; wram_simp [hf, hnB]
  have e₅ : x₀.mem = x.mem := by subst hx₀; rfl
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI : Inv A j PB f L x.mem Q B (x₀.regs ii) x₀ := by
    rw [hi₀]
    refine ⟨e₁, by rw [e₂, ite_eq_right (Nat.not_lt_zero _)],
      by rw [e₃, ite_eq_right (Nat.not_lt_zero _)], fun h => absurd h (Nat.not_lt_zero _),
      by rw [e₄], by rw [e₄]; omega, fun a _ => by rw [e₅], ?_⟩
    rw [e₂, e₄, e₅]
    exact BerlekampW.TablePrefix.empty _ (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nB) (N := B.length)
    (T := bodyTime Q.length L p) (body := body) (fun n y => Inv A j PB f L x.mem Q B n y)
    (fun y hy => hy.1.2.2.2.2.2.2.2) (fun y hy hn => body_step hp hQ hB hBL hfit y hy hn)
    (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfix, hcnt, -, -, hF1, hF2, hM, hT⟩ := hyI
  obtain ⟨hpq', hjj', hpB', hpp', hres', -, -, -⟩ := hfix
  have hcntO : y.regs cnt = (berlekampKerStep (berlekampPhi Q j) B).length := by
    rw [hcnt, BerlekampW.length_kerStep]
  rw [hcntO] at hT
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF1 hF2 hT
  wram_exec [hres', hcntO]
  refine ⟨by unfold time; omega, by wram_simp [hres'], ?_, by wram_simp [hFy]; omega,
    by wram_simp [hFy]; omega, fun a ha => ?_, by wram_simp [hpq'], by wram_simp [hjj'],
    by wram_simp [hpB'], by wram_simp [hpp']⟩
  · wram_simp [hFy]
    exact hT.update_len.toResListListAt (Function.update_self _ _ _)
  · wram_simp
    exact hM a ha

/-- `BerlekampKerStepW.exec` on renamed registers. -/
theorem exec_rename {r w p : ℕ} [Fact p.Prime] (g : Fin 39 → Fin r) (hg : g.Injective)
    (hp : p < radix w) (x : Data r) {Q B : List (List (ZMod p))} {j f L : ℕ}
    (hf : x.regs (g frontier) = f) (hQ : ResListListAt x.mem (x.regs (g pq)) Q f)
    (hj : x.regs (g jj) = j) (hB : ResListListAt x.mem (x.regs (g pB)) B f)
    (hBL : ∀ c ∈ B, c.length ≤ L) (hpp : x.regs (g pp) = p)
    (hfit : Fits w (f + alloc B.length L)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Q.length B.length L p) ∧
      y.regs (g res) = f ∧
      ResListListAt y.mem f (berlekampKerStep (berlekampPhi Q j) B) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc B.length L ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pq) = x.regs (g pq) ∧ y.regs (g jj) = j ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g pp) = p ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hp (x.comap g) hf hQ hj hB hBL hpp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `BerlekampKerStepW.program` in the bank `0, …, 38` of a file of `m ≥ 39` registers: copy
the arguments from `rq, rj, rB, rp, rfr`, run, copy the table address to `rres` and the new frontier
to `rfr`. -/
def call {m : ℕ} (h : 39 ≤ m) (rq rj rB rp rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bq := g pq; let bj := g jj; let bB := g pB; let bp := g pp; let bfr := g frontier
  let bres := g res
  ram[ bq ← rq; bj ← rj; bB ← rB; bp ← rp; bfr ← rfr; ⟪program.rename g⟫; rres ← bres;
    rfr ← bfr ]

/-- **Calling the elimination step.** `BerlekampKerStepW.exec` through `call`, for caller registers
outside the bank (`rres` may be one of the input registers): the table of
`berlekampKerStep (berlekampPhi Q j) B` at the frontier `f`, its address in `rres`, the new
frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is unchanged. -/
theorem call_exec {m w p : ℕ} [Fact p.Prime] (h : 39 ≤ m) {rq rj rB rp rfr rres : Fin m}
    (hrj : ∀ i, natBank h i ≠ rj) (hrB : ∀ i, natBank h i ≠ rB) (hrp : ∀ i, natBank h i ≠ rp)
    (hrfr : ∀ i, natBank h i ≠ rfr) (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr)
    (hp : p < radix w) (x : Data m) {Q B : List (List (ZMod p))} {j f L : ℕ}
    (hf : x.regs rfr = f) (hQ : ResListListAt x.mem (x.regs rq) Q f) (hj : x.regs rj = j)
    (hB : ResListListAt x.mem (x.regs rB) B f) (hBL : ∀ c ∈ B, c.length ≤ L)
    (hpp : x.regs rp = p) (hfit : Fits w (f + alloc B.length L)) :
    ∃ y, ExecWithin w (call h rq rj rB rp rfr rres) x y (time Q.length B.length L p + 7) ∧
      y.regs rres = f ∧
      ResListListAt y.mem f (berlekampKerStep (berlekampPhi Q j) B) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc B.length L ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ i, (∀ k, natBank h k ≠ i) → i ≠ rres → i ≠ rfr → y.regs i = x.regs i := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h pq) = x.regs rq := by subst hx₁; wram_simp
  have e₂ : x₁.regs (natBank h jj) = j := by subst hx₁; wram_simp [hj]
  have e₃ : x₁.regs (natBank h pB) = x.regs rB := by subst hx₁; wram_simp
  have e₄ : x₁.regs (natBank h pp) = p := by subst hx₁; wram_simp [hpp]
  have e₅ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hf]
  have ex : ∀ i, (∀ k, natBank h k ≠ i) → x₁.regs i = x.regs i := by
    intro i hi; subst hx₁; wram_simp
  wram_call (exec hp (x₁.comap (natBank h)) (Q := Q) (B := B) (j := j) (f := f) (L := L) e₅
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pq)) Q f; rw [em₁, e₁]; exact hQ) e₂
    (by show ResListListAt x₁.mem (x₁.regs (natBank h pB)) B f; rw [em₁, e₃]; exact hB) hBL e₄
    hfit)
    renamed (natBank_injective h) with y ⟨⟨hres, hlist, hF1, hF2, hmem, -, -, -, -⟩, hout⟩
  wram_exec [hres]
  refine ⟨by wram_simp, by wram_simp; exact hlist, by wram_simp; exact hF1,
    by wram_simp; exact hF2, fun a ha => by wram_simp; rw [hmem a ha, em₁],
    fun i hi h1 h2 => ?_⟩
  wram_simp
  rw [hout i hi, ex i hi]

end BerlekampKerStepW

end ShortestVectorLIP.WordRAM
