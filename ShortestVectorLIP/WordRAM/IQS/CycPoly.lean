import ShortestVectorLIP.WordRAM.IQS.CycPolyF

/-!
# The cyclotomic polynomials on the word RAM, II: `CycPolyW`

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. `CycPolyW.program` computes the coefficient list of the
cyclotomic polynomial `Φ_d` over `ℤ`, the list `cycListZ d` (`IQS/CanonCyc.lean`), bottom-up over the divisors `e` of
`d` with the integer list routines of the factoring algorithm, `MulZ` (`Factoring.mul`) and `DivExactZW`
(`Factoring.divExactZ`), and `φ(d) = |cycListZ d| − 1`. It proves no numbered lemma of the paper.

## The program (`128` registers; `MulZ` and `DivExactZW` in the banks `0, …, 73` and `0, …, 83`)

* `consts`: the integers `0`, `1`, `−1` (three cells each, `intAt_word`), the list `[1]` and a table of `d + 1` cells
  at the frontier `f`.
* the outer loop over `e = 0, …, d` (`outerBody`): for `d % e = 0` (`e ∣ d`), `divStep`:
  * the inner loop over `e' = 0, …, e − 1` (`innerBody`): for `e % e' = 0`, `P := mul P Φ_{e'}` (`mulStep`, `MulZ`),
    from `P = [1]`; the result is `cycPolyFold e e` (`cycPolyFold_succ`);
  * `xpow`: the list `cycXPowSubOneZ e` at the frontier (pointers to the integers `−1`, `0`, `1`);
  * `Φ_e := divExactZ (x^e − 1) P` (`DivExactZW`; `cycListZ_eq_fold`);
  * `tabCopy`: a new table at the frontier, a copy of the current one with the pointer to `Φ_e` at `e`. The tables are
    never written once the frontier has passed them, so every structure stays valid below the frontier.
* the pointer to `Φ_d` and `φ(d)`.

## Costs

With the sizes of `CycPolyF.lean` (`|cycPolyFold e k| ≤ 1 + d²`, entries below `2 ^ (2 d + 1)`; `|Φ_{e'}| ≤ d + 1`,
entries below `2 ^ (d + 1)`; `|x^e − 1| ≤ d + 1`, entries below `2`), every call is charged at these uniform sizes:
`mulTime d = MulZ.time (1 + d²) (d + 1) (2 d + 1) (d + 1)`, `divTime d = DivExactZW.time (d + 1) (1 + d²) 1 (2 d + 1)`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace CycPolyW

/-! ### Registers -/

/-- Input: `d` (preserved). -/
abbrev dd : Fin 128 := 112
/-- The radix (preserved). -/
abbrev beta : Fin 128 := 113
/-- `w / 2` (preserved). -/
abbrev half : Fin 128 := 114
/-- The frontier. -/
abbrev frontier : Fin 128 := 115
/-- Output: `φ(d)`. -/
abbrev phi : Fin 128 := 117
/-- Output: the address of the list `cycListZ d`. -/
abbrev pphi : Fin 128 := 118
/-- Constant one. -/
abbrev one : Fin 128 := 84
/-- Constant zero. -/
abbrev zero : Fin 128 := 85
/-- The divisor candidate `e` of the outer loop. -/
abbrev ee : Fin 128 := 86
/-- The divisor candidate `e'` of the inner loop. -/
abbrev ep : Fin 128 := 87
/-- The current table. -/
abbrev tab : Fin 128 := 88
/-- The address of the integer `0`. -/
abbrev p0 : Fin 128 := 89
/-- The address of the integer `1`. -/
abbrev p1 : Fin 128 := 90
/-- The address of the integer `−1`. -/
abbrev pm1 : Fin 128 := 91
/-- The address of the list `[1]`. -/
abbrev pU : Fin 128 := 92
/-- The partial product `P`. -/
abbrev pP : Fin 128 := 93
/-- Its length. -/
abbrev lP : Fin 128 := 94
/-- The factor `Φ_{e'}`. -/
abbrev pQ : Fin 128 := 95
/-- Its length. -/
abbrev lQ : Fin 128 := 96
/-- The list `x^e − 1`. -/
abbrev pX : Fin 128 := 97
/-- Its length. -/
abbrev lX : Fin 128 := 98
/-- The quotient `Φ_e`. -/
abbrev pPhi : Fin 128 := 99
/-- A remainder. -/
abbrev rem : Fin 128 := 100
/-- Address scratch. -/
abbrev addr : Fin 128 := 101
/-- Scratch. -/
abbrev tmp : Fin 128 := 102
/-- The index of the copy loops. -/
abbrev ix : Fin 128 := 103
/-- `d + 1`. -/
abbrev d1 : Fin 128 := 104
/-- The new table. -/
abbrev ntab : Fin 128 := 105

/-- The bank of `MulZ`. -/
theorem h74 : 74 ≤ 128 := by norm_num

/-- The bank of `DivExactZW`. -/
theorem h84 : 84 ≤ 128 := by norm_num

/-- A register outside the bank of `MulZ`. -/
theorem nb74 (j : Fin 128) (hj : 74 ≤ j.val := by decide) : ∀ i, natBank h74 i ≠ j :=
  fun i => natBank_ne h74 hj i

/-- A register outside the bank of `DivExactZW`. -/
theorem nb84 (j : Fin 128) (hj : 84 ≤ j.val := by decide) : ∀ i, natBank h84 i ≠ j :=
  fun i => natBank_ne h84 hj i

/-! ### The program -/

/-- The integers `0` (at `f`), `1` (at `f + 3`), `−1` (at `f + 6`), the list `[1]` (at `f + 9`) and a table of
`d + 1` cells (at `f + 11`). -/
def consts : Code .standard 128 := ram[
  one ← #1; zero ← #0;
  p0 ← frontier; *p0 ← zero; tmp ← p0 + one; *tmp ← zero; tmp ← tmp + one; *tmp ← zero;
  p1 ← tmp + one; *p1 ← zero; tmp ← p1 + one; *tmp ← one; tmp ← tmp + one; *tmp ← one;
  pm1 ← tmp + one; *pm1 ← one; tmp ← pm1 + one; *tmp ← one; tmp ← tmp + one; *tmp ← one;
  pU ← tmp + one; *pU ← one; tmp ← pU + one; *tmp ← p1;
  tab ← tmp + one; d1 ← dd + one; frontier ← tab + d1; ee ← #0 ]

/-- `P := mul P Φ_{e'}`, `Φ_{e'}` read from the table. -/
def mulStep : Code .standard 128 := ram[
  addr ← tab + ep; pQ ← *addr; lQ ← *pQ;
  ⟪MulZ.call h74 pP lP pQ lQ beta frontier pP⟫;
  lP ← *pP ]

/-- One round of the inner loop: `mulStep` if `e' ∣ e`. -/
def innerBody : Code .standard 128 := ram[
  rem ← ee % ep;
  if rem = zero then [ ⟪mulStep⟫ ] else [ rem ← rem ];
  ep ← ep + one ]

/-- One pointer cell of `x^e − 1`: the pointer to the integer `0`. -/
def xpowBody : Code .standard 128 := ram[ addr ← pX + one; addr ← addr + ix; *addr ← p0; ix ← ix + one ]

/-- The list `x^e − 1` at the frontier: the length `e + 1`, the pointers to `0`, then `−1` at `0` and `1` at `e`. -/
def xpow : Code .standard 128 := ram[
  pX ← frontier; lX ← ee + one; *pX ← lX; tmp ← lX + one; frontier ← frontier + tmp; ix ← #0;
  while ix < lX do [ ⟪xpowBody⟫ ];
  addr ← pX + one; *addr ← pm1; addr ← addr + ee; *addr ← p1 ]

/-- One cell of the copy of the table. -/
def copyBody : Code .standard 128 := ram[
  addr ← tab + ix; tmp ← *addr; addr ← ntab + ix; *addr ← tmp; ix ← ix + one ]

/-- A new table at the frontier: a copy of the current one, with the pointer to `Φ_e` at `e`. -/
def tabCopy : Code .standard 128 := ram[
  ntab ← frontier; frontier ← frontier + d1; ix ← #0;
  while ix < d1 do [ ⟪copyBody⟫ ];
  addr ← ntab + ee; *addr ← pPhi; tab ← ntab ]

/-- The divisor `e` of `d`: the product `P` of the `Φ_{e'}` over the divisors `e' < e`, the list `x^e − 1`, the
quotient `Φ_e` and the new table. -/
def divStep : Code .standard 128 := ram[
  pP ← pU; lP ← one; ep ← #0;
  while ep < ee do [ ⟪innerBody⟫ ];
  ⟪xpow⟫;
  ⟪DivExactZW.call h84 pX lX pP lP beta half frontier pPhi⟫;
  ⟪tabCopy⟫ ]

/-- One round of the outer loop: `divStep` if `e ∣ d`. -/
def outerBody : Code .standard 128 := ram[
  rem ← dd % ee;
  if rem = zero then [ ⟪divStep⟫ ] else [ rem ← rem ];
  ee ← ee + one ]

/-- **`Φ_d` and `φ(d)`**: the constants, the outer loop over `e = 0, …, d`, then the pointer to `Φ_d` and
`φ(d) = |Φ_d| − 1`. -/
def program : Code .standard 128 := ram[
  ⟪consts⟫;
  while ee < d1 do [ ⟪outerBody⟫ ];
  addr ← tab + dd; pphi ← *addr; tmp ← *pphi; phi ← tmp - one ]

/-! ### The constants -/

/-- `−1` as an integer: the cells `[1, 1, 1]`. -/
theorem intAt_neg_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {q f : ℕ} (h0 : m q = 1) (h1 : m (q + 1) = 1)
    (h2 : m (q + 2) = 1) (hf : q + 3 ≤ f) : IntAt w m q (-1) f := by
  refine ⟨by rw [h0]; rfl, ?_, ?_⟩
  · show Holds w m (q + 1) 1
    exact NatAddBit.holds_one hw h1 (by rw [show q + 1 + 1 = q + 2 by omega, h2])
  · show q + 1 + 1 + digitLen w 1 ≤ f
    rw [NatAddBit.digitLen_one hw]
    omega

/-- The list `[1]`: the length `1` and a pointer to the integer `1`. -/
theorem intListAt_singleton {w : ℕ} {m : ℕ → ℕ} {q p f : ℕ} (hq : m q = 1) (hp : m (q + 1) = p)
    (hI : IntAt w m p 1 f) (hlt : q + 1 < f) : IntListAt w m q [1] f := by
  refine ⟨by simpa using hlt, by simpa using hq, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simp at hi; omega
  rw [List.getElem_singleton, show q + 1 + 0 = q + 1 by omega, hp]
  exact hI

/-- **The constants.** -/
theorem consts_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {d f : ℕ} (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hfit : Fits w (f + 12 + d)) :
    ∃ y, ExecWithin w consts x y 28 ∧
      y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs p0 = f ∧ y.regs p1 = f + 3 ∧ y.regs pm1 = f + 6 ∧
      y.regs pU = f + 9 ∧ y.regs tab = f + 11 ∧ y.regs d1 = d + 1 ∧ y.regs frontier = f + 12 + d ∧
      y.regs ee = 0 ∧
      IntAt w y.mem f 0 (f + 3) ∧ IntAt w y.mem (f + 3) 1 (f + 6) ∧ IntAt w y.mem (f + 6) (-1) (f + 9) ∧
      IntListAt w y.mem (f + 9) [1] (f + 11) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin 128, q ≠ one → q ≠ zero → q ≠ p0 → q ≠ tmp → q ≠ p1 → q ≠ pm1 → q ≠ pU → q ≠ tab →
        q ≠ d1 → q ≠ frontier → q ≠ ee → y.regs q = x.regs q) := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hβ := one_lt_radix hw
  have hf' : ∀ k ≤ 12 + d, Fits w (f + k) := fun k hk => hfit.of_le (by omega)
  have hd1 : Fits w (d + 1) := hfit.of_le (by omega)
  unfold consts
  wram_exec [hf, hdd, hf' 1 (by omega), hf' 2 (by omega), hf' 3 (by omega), hf' 4 (by omega),
    hf' 5 (by omega), hf' 6 (by omega), hf' 7 (by omega), hf' 8 (by omega), hf' 9 (by omega),
    hf' 10 (by omega), hf' 11 (by omega)]
  have hz0 : (0 : ℕ) < radix w := by omega
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp; omega, by wram_simp, ?_, ?_, ?_, ?_, fun a ha => by wram_simp, fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇
      h₈ h₉ h₁₀ h₁₁ => by wram_simp⟩
  · exact intAt_word (v := 0) hz0 (by wram_simp) (by wram_simp) (by wram_simp) (by omega)
  · exact intAt_word (v := 1) hβ (by wram_simp) (by wram_simp) (by wram_simp) (by omega)
  · exact intAt_neg_one hw (by wram_simp) (by wram_simp) (by wram_simp) (by omega)
  · exact intListAt_singleton (p := f + 3) (by wram_simp) (by wram_simp)
      (intAt_word (v := 1) hβ (by wram_simp) (by wram_simp) (by wram_simp) (by omega)) (by omega)

/-! ### One factor of the partial product -/

/-- **One factor.** For the partial product `a` at `pP` (length in `lP`) and the factor `b` whose address is in the
table cell `T + k`, `mulStep` leaves `mul a b` at `pP`, its length in `lP`, within `MulZ.time + 12` instructions and
`MulZ.alloc` cells; memory below the frontier and the registers outside the bank of `MulZ` other than the scratch
registers are unchanged. -/
theorem mulStep_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 128) {a b : List ℤ} {T k P Q F Ka Kb : ℕ}
    (htab : y.regs tab = T) (hep : y.regs ep = k) (hQ : y.mem (T + k) = Q) (hb : IntListAt w y.mem Q b F)
    (hpP : y.regs pP = P) (hlP : y.regs lP = a.length) (ha : IntListAt w y.mem P a F)
    (hbeta : y.regs beta = radix w) (hF : y.regs frontier = F)
    (hKa : IntListBound a Ka) (hKb : IntListBound b Kb) (hTk : T + k < F)
    (hfit : Fits w (F + MulZ.alloc a.length b.length Ka Kb)) :
    ∃ z, ExecWithin w mulStep y z (MulZ.time a.length b.length Ka Kb + 12) ∧
      z.regs lP = (Factoring.mul a b).length ∧
      IntListAt w z.mem (z.regs pP) (Factoring.mul a b) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + MulZ.alloc a.length b.length Ka Kb ∧
      (∀ q < F, z.mem q = y.mem q) ∧
      ∀ j : Fin 128, 74 ≤ j.val → j ≠ addr → j ≠ pQ → j ≠ lQ → j ≠ pP → j ≠ lP → j ≠ frontier →
        z.regs j = y.regs j := by
  have hTkF : Fits w (T + k) := hfit.of_le (by omega)
  have hbl : y.mem Q = b.length := hb.2.1
  unfold mulStep
  wram_exec [htab, hep, hTkF, hQ, hbl]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : y₁.regs pP = P ∧ y₁.regs lP = a.length ∧ y₁.regs pQ = Q ∧ y₁.regs lQ = b.length ∧
      y₁.regs beta = radix w ∧ y₁.regs frontier = F := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpP, hlP, hQ, hbl, hbeta, hF]
  obtain ⟨k₁P, k₁lP, k₁Q, k₁lQ, k₁beta, k₁F⟩ := k₁
  have g₁ : ∀ j : Fin 128, j ≠ addr → j ≠ pQ → j ≠ lQ → y₁.regs j = y.regs j := by
    intro j h₁ h₂ h₃
    subst hy₁
    wram_simp
  wram_call (MulZ.call_exec h74 (nb74 _) (nb74 _) (nb74 _) (nb74 _) (nb74 _) (nb74 _) (by decide) hw y₁
    (a := a) (b := b) (f := F) (Ka := Ka) (Kb := Kb) k₁beta k₁F (by rw [k₁P, em₁]; exact ha.toView) k₁lP
    (by rw [k₁Q, em₁]; exact hb.toView) k₁lQ hKa hKb hfit)
    with y₂ ⟨h₂lo, h₂list, -, h₂hi, h₂m, h₂r⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P', y₂.regs pP = P' := ⟨_, rfl⟩
  rw [hF₂, hP₂] at h₂list
  rw [hF₂] at h₂hi
  rw [hP₂] at h₂lo
  have hlen₂ : y₂.mem P₂ = (Factoring.mul a b).length := h₂list.2.1
  wram_exec [hP₂, hlen₂]
  refine ⟨by wram_simp, by wram_simp [hP₂, hF₂]; exact h₂list, by wram_simp [hF₂]; have := h₂list.1; omega,
    by wram_simp [hF₂]; exact h₂hi, fun q hq => by wram_simp; rw [h₂m q hq, em₁],
    fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  wram_simp
  rw [h₂r j (nb74 j hj) h₄ h₆, g₁ j h₁ h₂ h₃]

/-! ### The inner loop -/

/-- `MulZ.time` is monotone. -/
theorem mulZ_time_mono {La La' Lb Lb' Ka Ka' Kb Kb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb')
    (hKa : Ka ≤ Ka') (hKb : Kb ≤ Kb') : MulZ.time La Lb Ka Kb ≤ MulZ.time La' Lb' Ka' Kb' := by
  unfold MulZ.time MulZ.stepTime MulZ.bitBound
  have h1 := AxpyZ.time_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega) (le_refl 0)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) (le_refl 1)
  have h2 := AxpyZ.time_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) hKb hKa
  have := Nat.mul_le_mul ha (show AxpyZ.time (La + Lb + 1) 0 (Ka + Kb + La) 1 +
      AxpyZ.time (La + Lb + 1) (Ka + Kb + La) Kb Ka + 28 + 2 ≤
    AxpyZ.time (La' + Lb' + 1) 0 (Ka' + Kb' + La') 1 +
      AxpyZ.time (La' + Lb' + 1) (Ka' + Kb' + La') Kb' Ka' + 28 + 2 by omega)
  omega

/-- `MulZ.alloc` is monotone. -/
theorem mulZ_alloc_mono {La La' Lb Lb' Ka Ka' Kb Kb' : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb')
    (hKa : Ka ≤ Ka') (hKb : Kb ≤ Kb') : MulZ.alloc La Lb Ka Kb ≤ MulZ.alloc La' Lb' Ka' Kb' := by
  unfold MulZ.alloc MulZ.stepAlloc MulZ.bitBound
  have h1 := AxpyZ.alloc_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega) (le_refl 0)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) (le_refl 1)
  have h2 := AxpyZ.alloc_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega)
    (show Ka + Kb + La ≤ Ka' + Kb' + La' by omega) hKb hKa
  have := Nat.mul_le_mul ha (Nat.add_le_add h1 h2)
  omega

/-- The instruction bound of one factor, at the uniform sizes `|P| ≤ 1 + d²`, `|Φ_{e'}| ≤ d + 1`, entries below
`2 ^ (2 d + 1)` and `2 ^ (d + 1)`. -/
def mulTime (d : ℕ) : ℕ := MulZ.time (1 + d * d) (d + 1) (2 * d + 1) (d + 1) + 12

/-- The cells allocated by one factor, at the uniform sizes. -/
def mulAlloc (d : ℕ) : ℕ := MulZ.alloc (1 + d * d) (d + 1) (2 * d + 1) (d + 1)

/-- The invariant of the inner loop after `k` rounds, for the divisor `E` of `d`, the frontier `Fs` and the memory
`Ms` at its start and the state `y₀` there: the partial product `cycPolyFold E k` at `pP` (its length in `lP`), the
frontier at most `Fs + k A`, memory below `Fs` unchanged, and the registers other than the scratch registers of
the loop unchanged. -/
def IInv (w E Fs A : ℕ) (Ms : ℕ → ℕ) (y₀ : Data 128) (k : ℕ) (y : Data 128) : Prop :=
  y.regs lP = (cycPolyFold E k).length ∧ IntListAt w y.mem (y.regs pP) (cycPolyFold E k) (y.regs frontier) ∧
    Fs ≤ y.regs frontier ∧ y.regs frontier ≤ Fs + k * A ∧ (∀ a < Fs, y.mem a = Ms a) ∧
    ∀ j : Fin 128, 84 ≤ j.val → j ≠ ep → j ≠ pP → j ≠ lP → j ≠ pQ → j ≠ lQ → j ≠ rem → j ≠ addr →
      j ≠ frontier → y.regs j = y₀.regs j

/-- **One round of the inner loop.** -/
theorem innerBody_exec {w : ℕ} (hw : 2 ≤ w) {d E T Fs : ℕ} {Ms : ℕ → ℕ} (y₀ : Data 128) (hE : 0 < E)
    (hEd : E ≤ d) (h₀ee : y₀.regs ee = E) (h₀tab : y₀.regs tab = T) (h₀beta : y₀.regs beta = radix w)
    (h₀zero : y₀.regs zero = 0) (h₀one : y₀.regs one = 1)
    (htabs : ∀ k < E, k ∣ E → IntListAt w Ms (Ms (T + k)) (cycListZ k) Fs) (hT : T + E < Fs)
    (hfit : Fits w (Fs + E * mulAlloc d)) (y : Data 128)
    (hy : IInv w E Fs (mulAlloc d) Ms y₀ (y.regs ep) y) (hk : y.regs ep < E) :
    ∃ z, ExecWithin w innerBody y z (mulTime d + 4) ∧ IInv w E Fs (mulAlloc d) Ms y₀ (y.regs ep + 1) z ∧
      z.regs ep = y.regs ep + 1 := by
  obtain ⟨k, hkv⟩ : ∃ k, y.regs ep = k := ⟨_, rfl⟩
  rw [hkv] at hy hk ⊢
  obtain ⟨hlP, hP, hF₀, hFk, hM, hreg⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨P, hPv⟩ : ∃ P, y.regs pP = P := ⟨_, rfl⟩
  rw [hF, hPv] at hP
  rw [hF] at hF₀ hFk
  have r_ee : y.regs ee = E := by rw [hreg ee (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), h₀ee]
  have r_tab : y.regs tab = T := by rw [hreg tab (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), h₀tab]
  have r_beta : y.regs beta = radix w := by rw [hreg beta (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), h₀beta]
  have r_zero : y.regs zero = 0 := by rw [hreg zero (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), h₀zero]
  have r_one : y.regs one = 1 := by rw [hreg one (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), h₀one]
  have hstep : (k + 1) * mulAlloc d = k * mulAlloc d + mulAlloc d := Nat.succ_mul _ _
  have hnext : (k + 1) * mulAlloc d ≤ E * mulAlloc d := Nat.mul_le_mul_right _ hk
  have hfE : Fits w E := hfit.of_le (by omega)
  have hfmod : Fits w (E % k) := hfE.of_le (Nat.mod_le _ _)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  by_cases hdiv : k ∣ E
  · -- a factor
    have hmod : E % k = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hb : IntListAt w y.mem (Ms (T + k)) (cycListZ k) F :=
      ((htabs k hk hdiv).mono_mem fun a ha => hM a ha).mono hF₀
    have hQm : y.mem (T + k) = Ms (T + k) := hM _ (by omega)
    have hlenP : (cycPolyFold E k).length ≤ 1 + d * d := by
      have h1 := length_cycPolyFold_le (e := E) (k := k) hk.le
      have h2 : k * E ≤ d * d := Nat.mul_le_mul (hk.le.trans hEd) hEd
      omega
    have hlenQ : (cycListZ k).length ≤ d + 1 := by
      rw [length_cycListZ]
      have := Nat.totient_le k
      omega
    have hKa : IntListBound (cycPolyFold E k) (2 * d + 1) :=
      (intListBound_cycPolyFold hE (by omega)).mono (by omega)
    have hKb : IntListBound (cycListZ k) (d + 1) := (intListBound_cycListZ k).mono (by omega)
    have hA : MulZ.alloc (cycPolyFold E k).length (cycListZ k).length (2 * d + 1) (d + 1) ≤ mulAlloc d :=
      mulZ_alloc_mono hlenP hlenQ le_rfl le_rfl
    have hTm : MulZ.time (cycPolyFold E k).length (cycListZ k).length (2 * d + 1) (d + 1) + 12 ≤ mulTime d :=
      Nat.add_le_add_right (mulZ_time_mono hlenP hlenQ le_rfl le_rfl) 12
    unfold innerBody
    wram_exec [r_ee, hkv, hfmod, hmod, r_zero]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have k₁ : y₁.regs tab = T ∧ y₁.regs ep = k ∧ y₁.regs pP = P ∧ y₁.regs lP = (cycPolyFold E k).length ∧
        y₁.regs beta = radix w ∧ y₁.regs frontier = F := by
      subst hy₁
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [r_tab, hkv, hPv, hlP, r_beta, hF]
    obtain ⟨k₁tab, k₁ep, k₁P, k₁lP, k₁beta, k₁F⟩ := k₁
    have g₁ : ∀ j : Fin 128, j ≠ rem → y₁.regs j = y.regs j := by
      intro j h₁
      subst hy₁
      wram_simp
    wram_call (mulStep_exec hw y₁ (a := cycPolyFold E k) (b := cycListZ k) (T := T) (k := k) (P := P)
      (Q := Ms (T + k)) (F := F) (Ka := 2 * d + 1) (Kb := d + 1) k₁tab k₁ep (by rw [em₁, hQm])
      (by rw [em₁]; exact hb) k₁P k₁lP (by rw [em₁]; exact hP) k₁beta k₁F hKa hKb (by omega)
      (hfit.of_le (by omega)))
      with y₂ ⟨h₂lP, h₂P, h₂lo, h₂hi, h₂m, h₂r⟩
    have hep₂ : y₂.regs ep = k := by
      rw [h₂r ep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), k₁ep]
    have hone₂ : y₂.regs one = 1 := by
      rw [h₂r one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        g₁ one (by decide), r_one]
    have hfold : cycPolyFold E (k + 1) = Factoring.mul (cycPolyFold E k) (cycListZ k) := by
      rw [cycPolyFold_succ, ite_eq_left hdiv]
    wram_exec [hep₂, hone₂]
    refine ⟨⟨by wram_simp [hfold]; exact h₂lP, by wram_simp [hfold]; exact h₂P, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp; rw [h₂m a (by omega), em₁, hM a ha],
      fun j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩, by wram_simp⟩
    wram_simp
    rw [h₂r j (by omega) h₇ h₄ h₅ h₂ h₃ h₈, g₁ j h₆]
    exact hreg j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · -- no factor
    have hmod : E % k ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
    have hfold : cycPolyFold E (k + 1) = cycPolyFold E k := by rw [cycPolyFold_succ, ite_eq_right hdiv]
    unfold innerBody
    wram_exec [r_ee, hkv, hfmod, hmod, r_zero, r_one]
    have h12 : 12 ≤ mulTime d := by unfold mulTime; omega
    refine ⟨by omega, ⟨by wram_simp [hfold]; exact hlP, by wram_simp [hfold, hPv, hF]; exact hP,
      by wram_simp [hF]; omega, by wram_simp [hF]; rw [hstep]; omega, fun a ha => by wram_simp; exact hM a ha,
      fun j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩, by wram_simp⟩
    wram_simp
    exact hreg j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

/-! ### The list `x^e − 1` -/

/-- The invariant of the loop of `xpow` after `j` rounds, from the data `y₀` at its start: the registers other than
`addr` and `ix`, the cells `D + i` (`i < j`) pointing to the integer `0` at `Z`, and the other cells. -/
def XInv (y₀ : Data 128) (D Z j : ℕ) (y : Data 128) : Prop :=
  (∀ q : Fin 128, q ≠ addr → q ≠ ix → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (D + i) = Z) ∧ (∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = y₀.mem a)

/-- **One pointer cell of `x^e − 1`.** -/
theorem xpowBody_exec {w : ℕ} (y₀ : Data 128) {D Z L : ℕ} (hpX : y₀.regs pX + 1 = D) (hp0 : y₀.regs p0 = Z)
    (hone : y₀.regs one = 1) (hfit : Fits w (D + L)) (y : Data 128) (hy : XInv y₀ D Z (y.regs ix) y)
    (hlt : y.regs ix < L) :
    ∃ z, ExecWithin w xpowBody y z 4 ∧ XInv y₀ D Z (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ix = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pX : y.regs pX + 1 = D := by rw [hregs pX (by decide) (by decide), hpX]
  have r_p0 : y.regs p0 = Z := by rw [hregs p0 (by decide) (by decide), hp0]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (D + j) := hfit.of_le (by omega)
  have hf₀ : Fits w D := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun _ => Z) hpre hrest rfl
  unfold xpowBody
  wram_exec [r_pX, r_one, hj, r_p0, hf₀]
  refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂

/-- **The list `x^e − 1`.** With `e ≥ 1` in `ee` and the integers `0`, `1`, `−1` at `p0`, `p1`, `pm1` below the
frontier `F`, `xpow` writes the list `cycXPowSubOneZ e` at `F` (its address in `pX`, its length `e + 1` in `lX`) and
advances the frontier to `F + e + 2`, within `6 e + 20` instructions. -/
theorem xpow_exec {w : ℕ} (y : Data 128) {E F Z0 Z1 Zm : ℕ} (hE : 0 < E) (hee : y.regs ee = E)
    (hF : y.regs frontier = F) (hone : y.regs one = 1) (hp0 : y.regs p0 = Z0) (hp1 : y.regs p1 = Z1)
    (hpm1 : y.regs pm1 = Zm) (h0 : IntAt w y.mem Z0 0 F) (h1 : IntAt w y.mem Z1 1 F)
    (hm1 : IntAt w y.mem Zm (-1) F) (hfit : Fits w (F + E + 2)) :
    ∃ z, ExecWithin w xpow y z (6 * E + 20) ∧ z.regs pX = F ∧ z.regs lX = E + 1 ∧
      IntListAt w z.mem F (cycXPowSubOneZ E) (F + E + 2) ∧ z.regs frontier = F + E + 2 ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 128, q ≠ pX → q ≠ lX → q ≠ tmp → q ≠ frontier → q ≠ ix → q ≠ addr → z.regs q = y.regs q := by
  have hf1 : Fits w (E + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (E + 1 + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (F + (E + 1 + 1)) := hfit.of_le (by omega)
  unfold xpow
  wram_exec [hF, hee, hone, hf1, hf2, hf3]
  refine WP.name fun y₀ hy₀ => ?_
  have e₀ : y₀.regs pX + 1 = F + 1 := by subst hy₀; wram_simp
  have e₁ : y₀.regs p0 = Z0 := by subst hy₀; wram_simp [hp0]
  have e₂ : y₀.regs one = 1 := by subst hy₀; wram_simp [hone]
  have e₃ : y₀.regs ix = 0 := by subst hy₀; wram_simp
  have e₄ : y₀.regs lX = E + 1 := by subst hy₀; wram_simp [hee, hone]
  have e₅ : y₀.regs pX = F := by subst hy₀; wram_simp [hF]
  have e₆ : y₀.regs frontier = F + (E + 1 + 1) := by subst hy₀; wram_simp [hF, hee, hone]
  have e₇ : y₀.regs pm1 = Zm := by subst hy₀; wram_simp [hpm1]
  have e₈ : y₀.regs p1 = Z1 := by subst hy₀; wram_simp [hp1]
  have e₉ : y₀.regs ee = E := by subst hy₀; wram_simp [hee]
  have cF : y₀.mem F = E + 1 := by subst hy₀; wram_simp [hee, hone]
  have cm : ∀ a < F, y₀.mem a = y.mem a := fun a ha => by subst hy₀; wram_simp
  have eregs : ∀ q : Fin 128, q ≠ pX → q ≠ lX → q ≠ tmp → q ≠ frontier → q ≠ ix → y₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅
    subst hy₀
    wram_simp
  obtain ⟨y₁, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := lX)
    (N := E + 1) (T := 4) (body := xpowBody) (XInv y₀ (F + 1) Z0)
    (fun y hy => by rw [hy.1 lX (by decide) (by decide), e₄])
    (xpowBody_exec y₀ e₀ e₁ e₂ (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ => rfl, fun i hi => by rw [e₃] at hi; omega, fun a _ => rfl⟩
  rw [e₃, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have r_pX : y₁.regs pX = F := by rw [hregs pX (by decide) (by decide), e₅]
  have r_one : y₁.regs one = 1 := by rw [hregs one (by decide) (by decide), e₂]
  have r_pm1 : y₁.regs pm1 = Zm := by rw [hregs pm1 (by decide) (by decide), e₇]
  have r_p1 : y₁.regs p1 = Z1 := by rw [hregs p1 (by decide) (by decide), e₈]
  have r_ee : y₁.regs ee = E := by rw [hregs ee (by decide) (by decide), e₉]
  have hfF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hfF1E : Fits w (F + 1 + E) := hfit.of_le (by omega)
  wram_exec [r_pX, r_one, r_pm1, r_p1, r_ee, hfF1, hfF1E]
  have m₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hrest a (by omega), cm a ha]
  set M' := ((((y₁.set addr (F + 1)).write (F + 1) Zm).set addr (F + 1 + E)).write (F + 1 + E) Z1).mem with hM'
  have hMF : ∀ a < F, M' a = y.mem a := fun a ha => by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), m₁ a ha]
  have hMFF : M' F = E + 1 := by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hrest F (by omega), cF]
  have hM0 : M' (F + 1) = Zm := by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_self]
  have hME : M' (F + 1 + E) = Z1 := by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_self]
  have hMi : ∀ i, 0 < i → i < E → M' (F + 1 + i) = Z0 := fun i hi₀ hiE => by
    rw [hM']
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpre i (by omega)]
  have h0' : IntAt w M' Z0 0 (F + E + 2) := (h0.mono_mem hMF).mono (by omega)
  have h1' : IntAt w M' Z1 1 (F + E + 2) := (h1.mono_mem hMF).mono (by omega)
  have hm1' : IntAt w M' Zm (-1) (F + E + 2) := (hm1.mono_mem hMF).mono (by omega)
  refine ⟨by wram_simp [r_pX], by wram_simp; rw [hregs lX (by decide) (by decide), e₄], ?_,
    by wram_simp; rw [hregs frontier (by decide) (by decide), e₆]; omega, fun a ha => hMF a ha,
    fun q h₁ h₂ h₃ h₄ h₅ h₆ => by wram_simp; rw [hregs q h₆ h₅, eregs q h₁ h₂ h₃ h₄ h₅]⟩
  refine ⟨by rw [length_cycXPowSubOneZ]; omega, by rw [hMFF, length_cycXPowSubOneZ], fun i hi => ?_⟩
  rw [length_cycXPowSubOneZ] at hi
  rw [← List.getD_eq_getElem _ 0, getD_cycXPowSubOneZ]
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · rw [show F + 1 + 0 = F + 1 by omega, hM0, ite_eq_right (by omega), ite_eq_left rfl]
    exact hm1'
  · rcases Nat.lt_or_ge i E with hiE | hiE
    · rw [hMi i hi₀ hiE, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h0'
    · obtain rfl : i = E := by omega
      rw [hME, ite_eq_left rfl, ite_eq_right (by omega)]
      exact h1'

/-! ### The copy of the table -/

/-- The invariant of the copy loop after `j` rounds, from the data `y₀` at its start: the registers other than
`addr`, `tmp` and `ix`, the cells `N + i` (`i < j`) holding the old cells `T + i`, and the other cells. -/
def CInv (y₀ : Data 128) (T N j : ℕ) (y : Data 128) : Prop :=
  (∀ q : Fin 128, q ≠ addr → q ≠ tmp → q ≠ ix → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (N + i) = y₀.mem (T + i)) ∧ (∀ a, ¬(N ≤ a ∧ a < N + j) → y.mem a = y₀.mem a)

/-- **One cell of the copy.** -/
theorem copyBody_exec {w : ℕ} (y₀ : Data 128) {T N L : ℕ} (htab : y₀.regs tab = T) (hntab : y₀.regs ntab = N)
    (hone : y₀.regs one = 1) (hTN : T + L ≤ N) (hfit : Fits w (N + L)) (y : Data 128)
    (hy : CInv y₀ T N (y.regs ix) y) (hlt : y.regs ix < L) :
    ∃ z, ExecWithin w copyBody y z 5 ∧ CInv y₀ T N (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs ix = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_tab : y.regs tab = T := by rw [hregs tab (by decide) (by decide) (by decide), htab]
  have r_ntab : y.regs ntab = N := by rw [hregs ntab (by decide) (by decide) (by decide), hntab]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have hf₁ : Fits w (T + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (N + j) := hfit.of_le (by omega)
  have hf₃ : Fits w (j + 1) := hfit.of_le (by omega)
  have hread : y.mem (T + j) = y₀.mem (T + j) := hrest _ (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => y₀.mem (T + i)) hpre hrest rfl
  unfold copyBody
  wram_exec [r_tab, r_ntab, r_one, hj, hf₁, hf₂, hread]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂ h₃

/-- **The new table.** With the current table at `T` (`T + d < F`), `d + 1` in `d1`, `e ≤ d` in `ee` and the address
`Q` in `pPhi`, `tabCopy` writes at the frontier `F` a copy of the `d + 1` cells of the table with `Q` at `e`, leaves its
address in `tab` and advances the frontier to `F + d + 1`, within `7 d + 15` instructions. -/
theorem tabCopy_exec {w : ℕ} (y : Data 128) {d E T F Q : ℕ} (hE : E ≤ d) (htab : y.regs tab = T)
    (hd1 : y.regs d1 = d + 1) (hee : y.regs ee = E) (hpPhi : y.regs pPhi = Q) (hone : y.regs one = 1)
    (hF : y.regs frontier = F) (hTF : T + d < F) (hfit : Fits w (F + d + 1)) :
    ∃ z, ExecWithin w tabCopy y z (7 * d + 15) ∧ z.regs tab = F ∧ z.regs frontier = F + d + 1 ∧
      z.mem (F + E) = Q ∧ (∀ e ≤ d, e ≠ E → z.mem (F + e) = y.mem (T + e)) ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 128, q ≠ ntab → q ≠ frontier → q ≠ ix → q ≠ addr → q ≠ tmp → q ≠ tab → z.regs q = y.regs q := by
  have hf1 : Fits w (F + (d + 1)) := hfit.of_le (by omega)
  unfold tabCopy
  wram_exec [hF, hd1, hf1]
  refine WP.name fun y₀ hy₀ => ?_
  have e₀ : y₀.regs tab = T := by subst hy₀; wram_simp [htab]
  have e₁ : y₀.regs ntab = F := by subst hy₀; wram_simp [hF]
  have e₂ : y₀.regs one = 1 := by subst hy₀; wram_simp [hone]
  have e₃ : y₀.regs ix = 0 := by subst hy₀; wram_simp
  have e₄ : y₀.regs d1 = d + 1 := by subst hy₀; wram_simp [hd1]
  have e₅ : y₀.regs frontier = F + (d + 1) := by subst hy₀; wram_simp [hF, hd1]
  have e₆ : y₀.regs ee = E := by subst hy₀; wram_simp [hee]
  have e₇ : y₀.regs pPhi = Q := by subst hy₀; wram_simp [hpPhi]
  have em : y₀.mem = y.mem := by subst hy₀; rfl
  have eregs : ∀ q : Fin 128, q ≠ ntab → q ≠ frontier → q ≠ ix → y₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃
    subst hy₀
    wram_simp
  obtain ⟨y₁, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := d1)
    (N := d + 1) (T := 5) (body := copyBody) (CInv y₀ T F)
    (fun y hy => by rw [hy.1 d1 (by decide) (by decide) (by decide), e₄])
    (copyBody_exec y₀ e₀ e₁ e₂ (by omega) (hfit.of_le (by omega))) (by omega)
    ⟨fun _ _ _ _ => rfl, fun i hi => by rw [e₃] at hi; omega, fun a _ => rfl⟩
  rw [e₃, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have r_ntab : y₁.regs ntab = F := by rw [hregs ntab (by decide) (by decide) (by decide), e₁]
  have r_ee : y₁.regs ee = E := by rw [hregs ee (by decide) (by decide) (by decide), e₆]
  have r_pPhi : y₁.regs pPhi = Q := by rw [hregs pPhi (by decide) (by decide) (by decide), e₇]
  have hfFE : Fits w (F + E) := hfit.of_le (by omega)
  wram_exec [r_ntab, r_ee, r_pPhi, hfFE]
  refine ⟨by wram_simp, by wram_simp; rw [hregs frontier (by decide) (by decide) (by decide), e₅]; omega,
    by wram_simp, fun e he hne => ?_, fun a ha => ?_, fun q h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  · wram_simp
    rw [hpre e (by omega), em]
  · wram_simp
    rw [hrest a (by omega), em]
  · wram_simp
    rw [hregs q h₄ h₅ h₃, eregs q h₁ h₂ h₃]

/-! ### A divisor -/

/-- The instruction bound of exact division, at the uniform sizes `|x^e − 1| ≤ d + 1`, `|P| ≤ 1 + d²`, entries
below `2` and `2 ^ (2 d + 1)`. -/
def divTimeZ (d : ℕ) : ℕ := DivExactZW.time (d + 1) (1 + d * d) 1 (2 * d + 1) + 9

/-- The cells allocated by exact division, at the uniform sizes. -/
def divAllocZ (d : ℕ) : ℕ := DivExactZW.alloc (d + 1) 1 (2 * d + 1)

/-- The instruction bound of a divisor: the inner loop, `xpow`, exact division and the copy of the table. -/
def divTime (d : ℕ) : ℕ := 3 + (d * (mulTime d + 4 + 2) + 2) + (6 * d + 20) + divTimeZ d + (7 * d + 15)

/-- The cells allocated by a divisor. -/
def divAlloc (d : ℕ) : ℕ := d * mulAlloc d + (d + 2) + divAllocZ d + (d + 1)

/-- **A divisor `e` of `d`.** From the tables of the `Φ_{e'}` (`e' < e`, `e' ∣ d`) at `T`, `divStep` computes the
product `P` of the `Φ_{e'}` over the divisors `e' < e` of `e`, the list `x^e − 1`, `Φ_e = divExactZ (x^e − 1) P` and a
new table with the pointer to `Φ_e` at `e`, within `divTime d` instructions and `divAlloc d` cells. -/
theorem divStep_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 128) {d E T F f : ℕ} (hE : 0 < E) (hEd : E ≤ d)
    (hEdvd : E ∣ d) (hee : y.regs ee = E) (htab : y.regs tab = T) (hd1 : y.regs d1 = d + 1)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hone : y.regs one = 1)
    (hzero : y.regs zero = 0) (hp0 : y.regs p0 = f) (hp1 : y.regs p1 = f + 3) (hpm1 : y.regs pm1 = f + 6)
    (hpU : y.regs pU = f + 9) (hF : y.regs frontier = F) (hfF : f + 11 ≤ F) (hTF : T + d < F)
    (htabs : ∀ e < E, e ∣ d → IntListAt w y.mem (y.mem (T + e)) (cycListZ e) F)
    (h0 : IntAt w y.mem f 0 (f + 3)) (h1 : IntAt w y.mem (f + 3) 1 (f + 6))
    (hm1 : IntAt w y.mem (f + 6) (-1) (f + 9)) (hU : IntListAt w y.mem (f + 9) [1] (f + 11))
    (hfit : Fits w (F + divAlloc d)) :
    ∃ z, ExecWithin w divStep y z (divTime d) ∧ z.regs tab + d < z.regs frontier ∧
      (∀ e < E + 1, e ∣ d → IntListAt w z.mem (z.mem (z.regs tab + e)) (cycListZ e) (z.regs frontier)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + divAlloc d ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 128, 84 ≤ q.val → q ≠ ep → q ≠ pP → q ≠ lP → q ≠ pQ → q ≠ lQ → q ≠ rem → q ≠ addr →
        q ≠ pX → q ≠ lX → q ≠ tmp → q ≠ ix → q ≠ pPhi → q ≠ ntab → q ≠ tab → q ≠ frontier →
        z.regs q = y.regs q := by
  have hdA : divAlloc d = d * mulAlloc d + (d + 2) + divAllocZ d + (d + 1) := rfl
  have hEA : E * mulAlloc d ≤ d * mulAlloc d := Nat.mul_le_mul_right _ hEd
  unfold divStep
  wram_exec [hpU, hone]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = y.mem := by subst hy₀; rfl
  have e₀ee : y₀.regs ee = E := by subst hy₀; wram_simp [hee]
  have e₀tab : y₀.regs tab = T := by subst hy₀; wram_simp [htab]
  have e₀beta : y₀.regs beta = radix w := by subst hy₀; wram_simp [hbeta]
  have e₀zero : y₀.regs zero = 0 := by subst hy₀; wram_simp [hzero]
  have e₀one : y₀.regs one = 1 := by subst hy₀; wram_simp [hone]
  have e₀ep : y₀.regs ep = 0 := by subst hy₀; wram_simp
  have e₀P : y₀.regs pP = f + 9 := by subst hy₀; wram_simp [hpU]
  have e₀lP : y₀.regs lP = 1 := by subst hy₀; wram_simp [hone]
  have e₀F : y₀.regs frontier = F := by subst hy₀; wram_simp [hF]
  have e₀regs : ∀ q : Fin 128, q ≠ pP → q ≠ lP → q ≠ ep → y₀.regs q = y.regs q := by
    intro q h₁ h₂ h₃
    subst hy₀
    wram_simp
  -- the inner loop
  have htabs' : ∀ k < E, k ∣ E → IntListAt w y₀.mem (y₀.mem (T + k)) (cycListZ k) F := fun k hk hkE => by
    rw [em₀]
    exact htabs k hk (hkE.trans hEdvd)
  obtain ⟨y₁, hrun, ⟨h₁lP, h₁P, h₁lo, h₁hi, h₁m, h₁r⟩, -⟩ := ExecWithin.loop_count (index := ep) (limit := ee)
    (N := E) (T := mulTime d + 4) (body := innerBody) (IInv w E F (mulAlloc d) y₀.mem y₀)
    (fun y hy => by rw [hy.2.2.2.2.2 ee (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), e₀ee])
    (innerBody_exec hw y₀ hE hEd e₀ee e₀tab e₀beta e₀zero e₀one htabs' (by omega) (hfit.of_le (by omega)))
    (by omega)
    ⟨by rw [e₀ep, e₀lP, cycPolyFold_zero]; rfl, by rw [e₀ep, e₀P, e₀F, cycPolyFold_zero, em₀]; exact hU.mono hfF,
      by rw [e₀F], by rw [e₀F]; omega, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  rw [e₀ep, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P', y₁.regs pP = P' := ⟨_, rfl⟩
  rw [hF₁, hP₁] at h₁P
  rw [hF₁] at h₁lo h₁hi
  have hreg₁ (q : Fin 128) (hq : 84 ≤ q.val := by decide) (b₁ : q ≠ ep := by decide) (b₂ : q ≠ pP := by decide)
      (b₃ : q ≠ lP := by decide) (b₄ : q ≠ pQ := by decide) (b₅ : q ≠ lQ := by decide)
      (b₆ : q ≠ rem := by decide) (b₇ : q ≠ addr := by decide) (b₈ : q ≠ frontier := by decide) :
      y₁.regs q = y₀.regs q := h₁r q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
  have m₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [h₁m a ha, em₀]
  -- the list `x^e − 1`
  have k₁ : y₁.regs ee = E ∧ y₁.regs one = 1 ∧ y₁.regs p0 = f ∧ y₁.regs p1 = f + 3 ∧ y₁.regs pm1 = f + 6 := by
    refine ⟨by rw [hreg₁ ee, e₀ee], by rw [hreg₁ one, e₀one], ?_, ?_, ?_⟩
    · rw [hreg₁ p0, e₀regs p0 (by decide) (by decide) (by decide), hp0]
    · rw [hreg₁ p1, e₀regs p1 (by decide) (by decide) (by decide), hp1]
    · rw [hreg₁ pm1, e₀regs pm1 (by decide) (by decide) (by decide), hpm1]
  obtain ⟨k₁ee, k₁one, k₁p0, k₁p1, k₁pm1⟩ := k₁
  have hfrm : ∀ {z : ℤ} {q b : ℕ}, IntAt w y.mem q z b → b ≤ F → IntAt w y₁.mem q z F₁ :=
    fun h hb => ((h.mono_mem fun a ha => m₁ a (by omega)).mono (by omega))
  refine WP.seq ?_
  wram_call (xpow_exec y₁ (E := E) (F := F₁) (Z0 := f) (Z1 := f + 3) (Zm := f + 6) hE k₁ee hF₁ k₁one k₁p0 k₁p1
    k₁pm1 (hfrm h0 (by omega)) (hfrm h1 (by omega)) (hfrm hm1 (by omega)) (hfit.of_le (by omega)))
    with y₂ ⟨h₂pX, h₂lX, h₂X, h₂F, h₂m, h₂r⟩
  have hreg₂ (q : Fin 128) (b₁ : q ≠ pX := by decide) (b₂ : q ≠ lX := by decide) (b₃ : q ≠ tmp := by decide)
      (b₄ : q ≠ frontier := by decide) (b₅ : q ≠ ix := by decide) (b₆ : q ≠ addr := by decide) :
      y₂.regs q = y₁.regs q := h₂r q b₁ b₂ b₃ b₄ b₅ b₆
  have m₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [h₂m a (by omega), m₁ a ha]
  -- exact division
  have hlenP : (cycPolyFold E E).length ≤ 1 + d * d := by
    have h1 := length_cycPolyFold_le (e := E) (k := E) le_rfl
    have h2 : E * E ≤ d * d := Nat.mul_le_mul hEd hEd
    omega
  have hKP : IntListBound (cycPolyFold E E) (2 * d + 1) :=
    (intListBound_cycPolyFold hE (by omega)).mono (by omega)
  have hAD : DivExactZW.alloc (cycXPowSubOneZ E).length 1 (2 * d + 1) ≤ divAllocZ d := by
    rw [length_cycXPowSubOneZ]
    exact DivExactZW.alloc_mono (by omega) le_rfl le_rfl
  have hTD : DivExactZW.time (cycXPowSubOneZ E).length (cycPolyFold E E).length 1 (2 * d + 1) + 9 ≤ divTimeZ d := by
    rw [length_cycXPowSubOneZ]
    exact Nat.add_le_add_right (DivExactZW.time_mono (by omega) hlenP le_rfl le_rfl) 9
  have k₂ : y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs pP = P₁ ∧
      y₂.regs lP = (cycPolyFold E E).length := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hreg₂ beta, hreg₁ beta, e₀regs beta (by decide) (by decide) (by decide), hbeta]
    · rw [hreg₂ half, hreg₁ half, e₀regs half (by decide) (by decide) (by decide), hhalf]
    · rw [hreg₂ pP, hP₁]
    · rw [hreg₂ lP, h₁lP]
  obtain ⟨k₂beta, k₂half, k₂P, k₂lP⟩ := k₂
  have hPv : IntView w y₂.mem (y₂.regs pP) (cycPolyFold E E) (F₁ + E + 2) := by
    rw [k₂P]
    exact (h₁P.toView.mono_mem fun a ha => h₂m a ha).mono (by omega)
  refine WP.seq ?_
  wram_call (DivExactZW.call_exec h84 (nb84 _) (nb84 _) (nb84 _) (nb84 _) (nb84 _) (nb84 _) (nb84 _)
    (by decide) hw y₂ (f := cycXPowSubOneZ E) (g := cycPolyFold E E) (f₀ := F₁ + E + 2) (Kf := 1)
    (Kg := 2 * d + 1) k₂beta k₂half h₂F (by rw [h₂pX]; exact h₂X.toView)
    (by rw [h₂lX, length_cycXPowSubOneZ]) hPv k₂lP (intListBound_cycXPowSubOneZ E) hKP
    (hfit.of_le (by omega)))
    with y₃ ⟨h₃lo, h₃list, h₃hi, h₃m, h₃r⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q', y₃.regs pPhi = Q' := ⟨_, rfl⟩
  rw [hF₃, hQ] at h₃list
  rw [hF₃] at h₃hi
  rw [hQ] at h₃lo
  rw [← cycListZ_eq_fold hE.ne'] at h₃list
  have hreg₃ (q : Fin 128) (hq : 84 ≤ q.val := by decide) (b₁ : q ≠ pPhi := by decide)
      (b₂ : q ≠ frontier := by decide) : y₃.regs q = y₂.regs q := h₃r q (nb84 q hq) b₁ b₂
  have m₃ : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by rw [h₃m a (by omega), m₂ a ha]
  have hF₁F₃ : F₁ + E + 2 < F₃ := by have := h₃list.1; omega
  have k₃ : y₃.regs tab = T ∧ y₃.regs d1 = d + 1 ∧ y₃.regs ee = E ∧ y₃.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hreg₃ tab, hreg₂ tab, hreg₁ tab, e₀tab]
    · rw [hreg₃ d1, hreg₂ d1, hreg₁ d1, e₀regs d1 (by decide) (by decide) (by decide), hd1]
    · rw [hreg₃ ee, hreg₂ ee, k₁ee]
    · rw [hreg₃ one, hreg₂ one, k₁one]
  obtain ⟨k₃tab, k₃d1, k₃ee, k₃one⟩ := k₃
  wram_call (tabCopy_exec y₃ (d := d) (E := E) (T := T) (F := F₃) (Q := Q) hEd k₃tab k₃d1 k₃ee hQ k₃one hF₃
    (by omega) (hfit.of_le (by omega)))
    with z ⟨hztab, hzF, hzE, hze, hzm, hzr⟩
  have hmz : ∀ a < F, z.mem a = y.mem a := fun a ha => by rw [hzm a (by omega), m₃ a ha]
  refine ⟨?_, by rw [hztab, hzF]; omega, fun e he hed => ?_, by rw [hzF]; omega, by rw [hzF]; omega, hmz,
    fun q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁₃ b₁₄ b₁₅ => ?_⟩
  · have hET : E * (mulTime d + 4 + 2) ≤ d * (mulTime d + 4 + 2) := Nat.mul_le_mul_right _ hEd
    have hdT : divTime d = 3 + (d * (mulTime d + 4 + 2) + 2) + (6 * d + 20) + divTimeZ d + (7 * d + 15) := rfl
    omega
  · rw [hztab, hzF]
    rcases Nat.lt_or_ge e E with heE | heE
    · rw [hze e (by omega) (by omega)]
      have hTe : y₃.mem (T + e) = y.mem (T + e) := m₃ _ (by omega)
      rw [hTe]
      exact ((htabs e heE hed).mono_mem hmz).mono (by omega)
    · obtain rfl : e = E := by omega
      rw [hzE]
      exact (h₃list.mono_mem fun a ha => hzm a ha).mono (by omega)
  · rw [hzr q b₁₃ b₁₅ b₁₁ b₇ b₁₀ b₁₄, hreg₃ q hq b₁₂ b₁₅, hreg₂ q b₈ b₉ b₁₀ b₁₅ b₁₁ b₇,
      hreg₁ q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₁₅, e₀regs q b₂ b₃ b₁]

/-! ### The outer loop -/

/-- The invariant of the outer loop after the candidates `e < E`, for the initial frontier `f`, memory `M` and data
`x₀`: the constants, the table of the `Φ_e` (`e < E`, `e ∣ d`) at `tab` below the frontier, the frontier at most
`f + 12 + d + E A`, memory below `f` unchanged and the registers `106, …, 127` other than the frontier unchanged. -/
def OInv (w d f A : ℕ) (M : ℕ → ℕ) (x₀ : Data 128) (E : ℕ) (y : Data 128) : Prop :=
  y.regs dd = d ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs p0 = f ∧ y.regs p1 = f + 3 ∧ y.regs pm1 = f + 6 ∧ y.regs pU = f + 9 ∧ y.regs d1 = d + 1 ∧
    f + 12 + d ≤ y.regs frontier ∧ y.regs frontier ≤ f + 12 + d + E * A ∧ y.regs tab + d < y.regs frontier ∧
    (∀ e < E, e ∣ d → IntListAt w y.mem (y.mem (y.regs tab + e)) (cycListZ e) (y.regs frontier)) ∧
    IntAt w y.mem f 0 (f + 3) ∧ IntAt w y.mem (f + 3) 1 (f + 6) ∧ IntAt w y.mem (f + 6) (-1) (f + 9) ∧
    IntListAt w y.mem (f + 9) [1] (f + 11) ∧ (∀ a < f, y.mem a = M a) ∧
    ∀ q : Fin 128, 106 ≤ q.val → q ≠ frontier → y.regs q = x₀.regs q

/-- **One round of the outer loop.** -/
theorem outerBody_exec {w : ℕ} (hw : 2 ≤ w) {d f : ℕ} {M : ℕ → ℕ} (x₀ : Data 128) (hd : 0 < d)
    (hfit : Fits w (f + 12 + d + (d + 1) * divAlloc d)) (y : Data 128)
    (hy : OInv w d f (divAlloc d) M x₀ (y.regs ee) y) (hlt : y.regs ee < d + 1) :
    ∃ z, ExecWithin w outerBody y z (divTime d + 6) ∧ OInv w d f (divAlloc d) M x₀ (y.regs ee + 1) z ∧
      z.regs ee = y.regs ee + 1 := by
  obtain ⟨E, hEv⟩ : ∃ E, y.regs ee = E := ⟨_, rfl⟩
  rw [hEv] at hy hlt ⊢
  obtain ⟨hdd, hbeta, hhalf, hone, hzero, hp0, hp1, hpm1, hpU, hd1, hF₀, hFE, hTF, htabs, h0, h1, hm1, hU, hM,
    hreg⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, y.regs tab = T := ⟨_, rfl⟩
  rw [hF] at hF₀ hFE hTF htabs
  rw [hT] at hTF htabs
  have hstep : (E + 1) * divAlloc d = E * divAlloc d + divAlloc d := Nat.succ_mul _ _
  have hnext : (E + 1) * divAlloc d ≤ (d + 1) * divAlloc d := Nat.mul_le_mul_right _ hlt
  have hfd : Fits w d := hfit.of_le (by omega)
  have hfmod : Fits w (d % E) := hfd.of_le (Nat.mod_le _ _)
  have hfE : Fits w (E + 1) := hfit.of_le (by omega)
  have h6 : 6 ≤ divTime d := by unfold divTime; omega
  by_cases hdiv : E ∣ d
  · -- a divisor
    have hE0 : 0 < E := by
      rcases Nat.eq_zero_or_pos E with rfl | h
      · rw [Nat.zero_dvd] at hdiv; omega
      · exact h
    have hEd : E ≤ d := Nat.le_of_dvd hd hdiv
    have hmod : d % E = 0 := Nat.mod_eq_zero_of_dvd hdiv
    unfold outerBody
    wram_exec [hdd, hEv, hfmod, hmod, hzero]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have g₁ : ∀ q : Fin 128, q ≠ rem → y₁.regs q = y.regs q := by
      intro q h₁
      subst hy₁
      wram_simp
    wram_call (divStep_exec hw y₁ (d := d) (E := E) (T := T) (F := F) (f := f) hE0 hEd hdiv
      (by rw [g₁ ee (by decide), hEv]) (by rw [g₁ tab (by decide), hT]) (by rw [g₁ d1 (by decide), hd1])
      (by rw [g₁ beta (by decide), hbeta]) (by rw [g₁ half (by decide), hhalf]) (by rw [g₁ one (by decide), hone])
      (by rw [g₁ zero (by decide), hzero]) (by rw [g₁ p0 (by decide), hp0]) (by rw [g₁ p1 (by decide), hp1])
      (by rw [g₁ pm1 (by decide), hpm1]) (by rw [g₁ pU (by decide), hpU]) (by rw [g₁ frontier (by decide), hF])
      (by omega) hTF (by rw [em₁]; exact htabs) (by rw [em₁]; exact h0) (by rw [em₁]; exact h1)
      (by rw [em₁]; exact hm1) (by rw [em₁]; exact hU) (hfit.of_le (by omega)))
      with y₂ ⟨h₂T, h₂tabs, h₂lo, h₂hi, h₂m, h₂r⟩
    have hreg₂ (q : Fin 128) (hq : 84 ≤ q.val := by decide) (b₁ : q ≠ ep := by decide) (b₂ : q ≠ pP := by decide)
        (b₃ : q ≠ lP := by decide) (b₄ : q ≠ pQ := by decide) (b₅ : q ≠ lQ := by decide)
        (b₆ : q ≠ rem := by decide) (b₇ : q ≠ addr := by decide) (b₈ : q ≠ pX := by decide)
        (b₉ : q ≠ lX := by decide) (b₁₀ : q ≠ tmp := by decide) (b₁₁ : q ≠ ix := by decide)
        (b₁₂ : q ≠ pPhi := by decide) (b₁₃ : q ≠ ntab := by decide) (b₁₄ : q ≠ tab := by decide)
        (b₁₅ : q ≠ frontier := by decide) : y₂.regs q = y.regs q := by
      rw [h₂r q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁₃ b₁₄ b₁₅, g₁ q b₆]
    have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [h₂m a ha, em₁]
    wram_exec [hreg₂ ee, hEv, hreg₂ one, hone]
    refine ⟨⟨by wram_simp [hreg₂ dd, hdd], by wram_simp [hreg₂ beta, hbeta], by wram_simp [hreg₂ half, hhalf],
      by wram_simp [hreg₂ one, hone], by wram_simp [hreg₂ zero, hzero], by wram_simp [hreg₂ p0, hp0],
      by wram_simp [hreg₂ p1, hp1], by wram_simp [hreg₂ pm1, hpm1], by wram_simp [hreg₂ pU, hpU],
      by wram_simp [hreg₂ d1, hd1], by wram_simp; omega, by wram_simp; omega, by wram_simp; exact h₂T,
      fun e he hed => by wram_simp; exact h₂tabs e he hed, ?_, ?_, ?_, ?_, fun a ha => ?_,
      fun q hq hqF => ?_⟩, by wram_simp⟩
    · wram_simp
      exact ((h0.mono_mem fun a ha => hm₂ a (by omega)).mono le_rfl)
    · wram_simp
      exact ((h1.mono_mem fun a ha => hm₂ a (by omega)).mono le_rfl)
    · wram_simp
      exact ((hm1.mono_mem fun a ha => hm₂ a (by omega)).mono le_rfl)
    · wram_simp
      exact ((hU.mono_mem fun a ha => hm₂ a (by omega)).mono le_rfl)
    · wram_simp
      rw [hm₂ a (by omega), hM a ha]
    · have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
      have b₁ : q ≠ ee := hne ee (by decide)
      wram_simp
      rw [hreg₂ q (by omega) (hne ep (by decide)) (hne pP (by decide)) (hne lP (by decide)) (hne pQ (by decide))
        (hne lQ (by decide)) (hne rem (by decide)) (hne addr (by decide)) (hne pX (by decide)) (hne lX (by decide))
        (hne tmp (by decide)) (hne ix (by decide)) (hne pPhi (by decide)) (hne ntab (by decide))
        (hne tab (by decide)) hqF]
      exact hreg q hq hqF
  · -- not a divisor
    have hmod : d % E ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
    unfold outerBody
    wram_exec [hdd, hEv, hfmod, hmod, hzero, hone]
    refine ⟨⟨by wram_simp [hdd], by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hone],
      by wram_simp [hzero], by wram_simp [hp0], by wram_simp [hp1], by wram_simp [hpm1], by wram_simp [hpU],
      by wram_simp [hd1], by wram_simp [hF]; omega, by wram_simp [hF]; omega, by wram_simp [hT, hF]; omega,
      fun e he hed => ?_, by wram_simp; exact h0, by wram_simp; exact h1, by wram_simp; exact hm1,
      by wram_simp; exact hU, fun a ha => by wram_simp; exact hM a ha, fun q hq hqF => ?_⟩, by wram_simp⟩
    · have heE : e < E := by
        rcases Nat.lt_or_ge e E with h | h
        · exact h
        · obtain rfl : e = E := by omega
          exact absurd hed hdiv
      wram_simp [hT, hF]
      exact htabs e heE hed
    · have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
      have b₁ : q ≠ ee := hne ee (by decide)
      have b₂ : q ≠ rem := hne rem (by decide)
      wram_simp
      exact hreg q hq hqF

/-! ### The program -/

/-- The instruction bound of `CycPolyW.program`. -/
def polyTime (d : ℕ) : ℕ := 28 + ((d + 1) * (divTime d + 6 + 2) + 2) + 4

/-- The cells allocated by `CycPolyW.program`. -/
def polyAlloc (d : ℕ) : ℕ := 12 + d + (d + 1) * divAlloc d

/-- **`Φ_d` on the word RAM.** For `d > 0` in `dd`, the radix in `beta`, `w / 2` in `half` and the largest address
`f + polyAlloc d` fitting a word, the program writes the coefficient list `cycListZ d` of `Φ_d` (`IntListAt`), its
address in `pphi`, and `φ(d)` in `phi`, within `polyTime d` instructions, advancing the frontier from `f` to at most
`f + polyAlloc d`. Memory below `f` and the registers `106, …, 127` other than the frontier, `phi` and `pphi` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {d f : ℕ} (hd : 0 < d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hfit : Fits w (f + polyAlloc d)) :
    ∃ y, ExecWithin w program x y (polyTime d) ∧
      IntListAt w y.mem (y.regs pphi) (cycListZ d) (y.regs frontier) ∧ y.regs phi = d.totient ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + polyAlloc d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 128, 106 ≤ q.val → q ≠ frontier → q ≠ phi → q ≠ pphi → y.regs q = x.regs q := by
  have hpA : polyAlloc d = 12 + d + (d + 1) * divAlloc d := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (consts_exec hw x hf hdd (hfit.of_le (by omega)))
    with y₁ ⟨h₁one, h₁zero, h₁p0, h₁p1, h₁pm1, h₁pU, h₁tab, h₁d1, h₁F, h₁ee, h₁0, h₁1, h₁m1, h₁U, h₁m, h₁r⟩
  have hreg₁ (q : Fin 128) (hq : 106 ≤ q.val) (hqF : q ≠ frontier) : y₁.regs q = x.regs q := by
    have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
    exact h₁r q (hne one (by decide)) (hne zero (by decide)) (hne p0 (by decide)) (hne tmp (by decide))
      (hne p1 (by decide)) (hne pm1 (by decide)) (hne pU (by decide)) (hne tab (by decide)) (hne d1 (by decide))
      hqF (hne ee (by decide))
  refine WP.seq ?_
  obtain ⟨y₂, hrun, hP₂, -⟩ := ExecWithin.loop_count (index := ee) (limit := d1) (N := d + 1)
    (T := divTime d + 6) (body := outerBody) (OInv w d f (divAlloc d) x.mem x)
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.1)
    (outerBody_exec hw x hd (hfit.of_le (by omega))) (by omega)
    ⟨by rw [hreg₁ dd (by decide) (by decide), hdd], by rw [hreg₁ beta (by decide) (by decide), hbeta],
      by rw [hreg₁ half (by decide) (by decide), hhalf], h₁one, h₁zero, h₁p0, h₁p1, h₁pm1, h₁pU, h₁d1,
      by rw [h₁F], by rw [h₁F, h₁ee]; omega, by rw [h₁tab, h₁F]; omega, fun e he _ => by rw [h₁ee] at he; omega,
      h₁0, h₁1, h₁m1, h₁U, h₁m, fun q hq hqF => hreg₁ q hq hqF⟩
  rw [h₁ee, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨h₂dd, -, -, h₂one, -, -, -, -, -, -, h₂F₀, h₂FE, h₂TF, h₂tabs, -, -, -, -, h₂m, h₂r⟩ := hP₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T', y₂.regs tab = T' := ⟨_, rfl⟩
  rw [hF₂] at h₂F₀ h₂FE h₂TF h₂tabs
  rw [hT₂] at h₂TF h₂tabs
  have hΦ := h₂tabs d (by omega) dvd_rfl
  obtain ⟨Q, hQ⟩ : ∃ Q, y₂.mem (T₂ + d) = Q := ⟨_, rfl⟩
  rw [hQ] at hΦ
  have hlen : y₂.mem Q = d.totient + 1 := by rw [hΦ.2.1, length_cycListZ]
  have hfTd : Fits w (T₂ + d) := hfit.of_le (by omega)
  have hfφ : Fits w (d.totient + 1) := hfit.of_le (by have := Nat.totient_le d; omega)
  wram_exec [hT₂, h₂dd, hfTd, hQ, hlen, h₂one]
  refine ⟨by unfold polyTime; omega, by wram_simp [hF₂]; exact hΦ, by wram_simp, by wram_simp [hF₂]; omega, by wram_simp [hF₂]; omega,
    fun a ha => by wram_simp; exact h₂m a ha, fun q hq hqF hqφ hqp => ?_⟩
  have hne : ∀ j : Fin 128, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
  have b₁ : q ≠ addr := hne addr (by decide)
  have b₂ : q ≠ tmp := hne tmp (by decide)
  wram_simp
  exact h₂r q hq hqF

end CycPolyW

end ShortestVectorLIP.WordRAM.IqsW
