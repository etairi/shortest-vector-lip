import SingleExponentialLIP.Cost.PolyB.ShellStep
import SingleExponentialLIP.Cost.LatticeStepClosed

/-!
# The shell transitions and all transitions in closed form (Theorem 3, Lemma 20)

`Cost/ShellStepBounds2.lean` bounds every executed shell transition of the driver of Algorithm 1.1
of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* by
`shellStepBound CG cS cO cH n n' H FH PB B4 B5` (+ 40), an explicit composition of the library's
cost functions at the uniform heights `H = shellHt c n n' b₀`, `FH = filterHt c n n' b₀` of
Lemma 20, linear in the point filter's bound `PB` and in the bounds `B4`, `B5` of the codes of
Steps 4 and 5 (`shellStepBound_eq_add`), and all transitions by `lipStepBound`, which the driver's
running time `2 · 2^{2^199 n} (lipStepBound + 34) + 10` contains
(`time_lipCode_le_of_pointFilterTimeLeAll`).
This file puts them in closed form, with the growth classes of `Cost/PolyB.lean` and
`Cost/PolyB/LogLog.lean` and the compositional lemma `shellStepBound_polyB`
(`Cost/PolyB/ShellStep.lean`), on the domain `(n, n', H, FH)` with the size
`2^{n + n'} (H + 1) (FH + 1)` (`shellClosedSize`).

## Main results

* **The [Bab16] term** (Step 1's base cases): `baseBound` evaluates the quasi-polynomial contract
  bound `citedQuasiPolyBound c (2 (A + A²)) = 2^{c ⌊log₂ (2 (A + A²) + 2)⌋^c}` at
  `A = baseA n = 2^{2 g(n)}`, `g(n) = largeShellCutoff n = max 8 ⌈log₂ 2n⌉³`. It is polynomial in
  the size because `⌊log₂ (2 (A + A²) + 2)⌋ ≤ 4 g(n) + 3` and every power of `g(n)` is `O(n)`
  (`largeShellCutoff_pow_le`: `(4 g(n) + 3)^c ≤ K_c (n + 1)`); in the generated lemmas this is
  `ShellStepBounds.baseA_expLogLogB` and `GramQueryW.callBound_polyB` (classes `LogLogB`,
  `ExpLogLogB` of `Cost/PolyB/LogLog.lean`).
* **`shellStepBound_closedForm_add`**: for all code constants `cG`, `cS`, `cO`, `cH` there are `A`,
  `e` such that for every code `CG` of the [Bab16] oracle with `CG.c = cG`,
  `shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤ A (2^{n + n'} (H + 1) (FH + 1))^e + PB + 2 B4 +
  2 B5` (the exact linear part of `shellStepBound_eq_add`); with named constants
  `shellStepBound_le_closedForm` (`shellStepConst`, `shellStepExp`). `shellStepBound` depends on the
  code only through `CG.c` (`shellStepBound_congr_code`).
* `filterHt_add_one_le_closed`: `filterHt c n n' b₀ + 1 ≤ 2^{K (n + n' + c + 1)} (b₀ + 1)^K` for an
  absolute `K` (`filterHtExp`), from `lipCallHt_add_one_le`.
* `shellStepBound_heights_le`: at the heights of Lemma 20,
  `shellStepBound … (shellHt cO n n' b₀) (filterHt cO n n' b₀) PB B4 B5 ≤
  2^{E₂ (n + n' + cO + 1)} (b₀ + 1)^{E₂} + PB + 2 B4 + 2 B5`, `E₂ = shellTransExp CG.c cS cO cH`.
* **`lipStepBound_le_closedForm`**: the uniform bound of all transitions,
  `lipStepBound CG cV cH cS cO n n' b₀ PB B4 B5 ≤ 2^{E (n + n' + cO + 1)} (b₀ + 1)^E + (n + 1) PB +
  2 B4 + 2 B5` with `E = lipStepExp CG.c cV cH cS cO`, depending only on the constants of the cited
  codes (`CG.c`, `CV.c`, `CH.c`, `CS.c`, `SO.c` in `lipCode_transition_le`).
* **`time_lipCode_le_closedForm`**: under the hypotheses of
  `time_lipCode_le_of_pointFilterTimeLeAll`, the driver runs within
  `2 · 2^{2^199 n} (2^{E (n + n' + c + 1)} (b₀ + 1)^E + (n + 1) PB + 2 B4 + 2 B5 + 34) + 10`
  instructions, `c = SO.c`.

## Notes

* The constants come from the existential statements of `Cost/PolyB.lean` (they are not computed);
  `shellStepConst`, `shellStepExp`, `filterHtExp`, `shellTransExp` and `lipStepExp` choose them.
* The growth analysis of the closure of `shellStepBound` (`Cost/PolyB/Shell*.lean`) finds no cost
  growing faster than the paper allows: factorials and exponentials of polynomial size occur only
  in magnitude bounds (Bareiss' bounds `stageEntryBound` in `relSolBound`, `DichotomyW.coordBits`,
  `DichotomyW.Block.elimBits`, and the bounds of the lattice step), used only through `Nat.log`;
  the exponentials `blockA n = 2 (2^n − 1)` have logarithmic exponents; and the only
  quasi-polynomial bound, [Bab16]'s, is evaluated at `ExpLogLogB` arguments, where it is polynomial.
-/

namespace SingleExponentialLIP.WordRAM.ShellStepBounds

open Cslib.WordRAM Algorithm SingleExponentialLIP.ShellStepBounds

/-! ### The [Bab16] exponent: polylog ≤ linear -/

/-- **The exponent of the [Bab16] bound in the base cases is linear in `n`**: for every `c` there
is `K` with `(4 g(n) + 3)^c ≤ K (n + 1)`, `g = largeShellCutoff` (`g(n) = max 8 ⌈log₂ 2n⌉³`), since
every power of `⌈log₂ 2n⌉` is `O(n)` (`polyB_log_succ_pow_le`). -/
theorem largeShellCutoff_pow_le (c : ℕ) :
    ∃ K, ∀ n, (4 * largeShellCutoff n + 3) ^ c ≤ K * (n + 1) := by
  have hn : LogB (fun n : ℕ => 2 ^ n) (fun n => n) := LogB.of_two_pow_le fun _ => le_rfl
  have hg : LogLogB (fun n : ℕ => 2 ^ n) (fun n => 4 * largeShellCutoff n + 3) := by
    have := largeShellCutoff_logLogB hn.expLogLogB
    fun_prop
  obtain ⟨K, hK⟩ := hg c
  refine ⟨K, fun n => (hK n).trans ?_⟩
  rw [Nat.log_pow (by norm_num)]

/-! ### The domain of the closed form -/

/-- The size of the closed form on `(n, n', H, FH)`: `2^{n + n'} (H + 1) (FH + 1)`. The dimensions
`n`, `n'` are logarithmic in it, the heights `H`, `FH` polynomial. -/
def shellClosedSize (a : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2 + 1)

/-- `2^k ≤ shellClosedSize a` for `k ≤ n + n'`. -/
theorem two_pow_le_shellClosedSize (a : ℕ × ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≤ a.1 + a.2.1) :
    2 ^ k ≤ shellClosedSize a := by
  unfold shellClosedSize
  calc 2 ^ k ≤ 2 ^ (a.1 + a.2.1) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- `1 ≤ shellClosedSize a`. -/
theorem one_le_shellClosedSize (a : ℕ × ℕ × ℕ × ℕ) : 1 ≤ shellClosedSize a :=
  (Nat.one_le_two_pow).trans (two_pow_le_shellClosedSize a (Nat.zero_le _))

/-- The dimension `n` is logarithmic in `shellClosedSize`. -/
theorem logB_shellClosedSize_fst : LogB shellClosedSize (fun a : ℕ × ℕ × ℕ × ℕ => a.1) :=
  LogB.of_two_pow_le fun a => two_pow_le_shellClosedSize a (by omega)

/-- The dimension `n'` is logarithmic in `shellClosedSize`. -/
theorem logB_shellClosedSize_snd : LogB shellClosedSize (fun a : ℕ × ℕ × ℕ × ℕ => a.2.1) :=
  LogB.of_two_pow_le fun a => two_pow_le_shellClosedSize a (by omega)

/-- The height `H` is polynomial in `shellClosedSize`. -/
theorem polyB_shellClosedSize_height :
    PolyB shellClosedSize (fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.1) := by
  refine PolyB.of_le_size fun a => ?_
  unfold shellClosedSize
  calc a.2.2.1 ≤ a.2.2.1 + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The height `FH` is polynomial in `shellClosedSize`. -/
theorem polyB_shellClosedSize_filter :
    PolyB shellClosedSize (fun a : ℕ × ℕ × ℕ × ℕ => a.2.2.2) := by
  refine PolyB.of_le_size fun a => ?_
  unfold shellClosedSize
  calc a.2.2.2 ≤ a.2.2.2 + 1 := Nat.le_succ _
    _ ≤ 2 ^ (a.1 + a.2.1) * (a.2.2.1 + 1) * (a.2.2.2 + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _))

/-- **`shellStepBound` (at `PB = B4 = B5 = 0`) is polynomial in `shellClosedSize`**, for every code
`CG` and all constants `cS`, `cO`, `cH`. -/
theorem shellStepBound_polyB_shellClosedSize {GO : GraphIsoOracle} (CG : GraphIsoCode GO)
    (cS cO cH : ℕ) :
    PolyB shellClosedSize (fun a : ℕ × ℕ × ℕ × ℕ =>
      shellStepBound CG cS cO cH a.1 a.2.1 a.2.2.1 a.2.2.2 0 0 0) :=
  shellStepBound_polyB CG cS cH (PolyB.const cO) logB_shellClosedSize_fst
    logB_shellClosedSize_snd.polyB polyB_shellClosedSize_height polyB_shellClosedSize_filter
    (PolyB.const 0) (PolyB.const 0) (PolyB.const 0)

/-! ### The closed form of `shellStepBound` -/

/-- **`shellStepBound` depends on the code of the [Bab16] oracle only through its constant**: the
code enters only through `GramQueryW.callBound C A = citedQuasiPolyBound C.c …`. -/
theorem shellStepBound_congr_code {GO₁ GO₂ : GraphIsoOracle} (CG₁ : GraphIsoCode GO₁)
    (CG₂ : GraphIsoCode GO₂) (h : CG₁.c = CG₂.c) (cS cO cH n n' H FH PB B4 B5 : ℕ) :
    shellStepBound CG₁ cS cO cH n n' H FH PB B4 B5 =
      shellStepBound CG₂ cS cO cH n n' H FH PB B4 B5 := by
  simp only [shellStepBound, baseBound, GramTransporterW.time, GramTransporterW.alloc,
    FindIsoW.time, FindIsoW.alloc, AutGensW.time, AutGensW.alloc, AutRepW.time,
    IndivSearchW.time, IndivSearchW.alloc, IndivSearchW.levelTime, IndivSearchW.initTime,
    GramQueryW.time, GramQueryW.callBound, h]

/-- **The closed form of `shellStepBound` for one code**: there are `A`, `e` with
`shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤ A (2^{n + n'} (H + 1) (FH + 1))^e + PB + 2 B4 +
2 B5`. -/
theorem shellStepBound_closedForm_add_of_code {GO : GraphIsoOracle} (CG : GraphIsoCode GO)
    (cS cO cH : ℕ) : ∃ A e : ℕ, ∀ n n' H FH PB B4 B5 : ℕ,
      shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤
        A * (2 ^ (n + n') * (H + 1) * (FH + 1)) ^ e + PB + 2 * B4 + 2 * B5 := by
  obtain ⟨A, e, h⟩ := shellStepBound_polyB_shellClosedSize CG cS cO cH
  refine ⟨A * 2 ^ e, e, fun n n' H FH PB B4 B5 => ?_⟩
  rw [shellStepBound_eq_add]
  have h1 := h (n, n', H, FH)
  have h2 : shellClosedSize (n, n', H, FH) + 1 ≤ 2 * shellClosedSize (n, n', H, FH) := by
    have := one_le_shellClosedSize (n, n', H, FH)
    omega
  have h3 : shellStepBound CG cS cO cH n n' H FH 0 0 0 ≤
      A * 2 ^ e * (2 ^ (n + n') * (H + 1) * (FH + 1)) ^ e := by
    calc shellStepBound CG cS cO cH n n' H FH 0 0 0 ≤
          A * (shellClosedSize (n, n', H, FH) + 1) ^ e := h1
      _ ≤ A * (2 * shellClosedSize (n, n', H, FH)) ^ e :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left h2 e)
      _ = A * 2 ^ e * (2 ^ (n + n') * (H + 1) * (FH + 1)) ^ e := by
          rw [mul_pow]
          unfold shellClosedSize
          ring
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h3 _) _) _

/-- **The closed form of `shellStepBound`**, uniform in the code of the [Bab16] oracle: for all
constants `cG`, `cS`, `cO`, `cH` there are `A`, `e` such that for every code `CG` with
`CG.c = cG`, `shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤ A (2^{n + n'} (H + 1) (FH + 1))^e +
PB + 2 B4 + 2 B5` for all `n`, `n'`, `H`, `FH`, `PB`, `B4`, `B5`. -/
theorem shellStepBound_closedForm_add (cG cS cO cH : ℕ) : ∃ A e : ℕ,
    ∀ {GO : GraphIsoOracle} (CG : GraphIsoCode GO), CG.c = cG →
      ∀ n n' H FH PB B4 B5 : ℕ, shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤
        A * (2 ^ (n + n') * (H + 1) * (FH + 1)) ^ e + PB + 2 * B4 + 2 * B5 := by
  by_cases hex : ∃ (GO : GraphIsoOracle) (CG : GraphIsoCode GO), CG.c = cG
  · obtain ⟨GO₀, CG₀, h₀⟩ := hex
    obtain ⟨A, e, h⟩ := shellStepBound_closedForm_add_of_code CG₀ cS cO cH
    refine ⟨A, e, fun CG hc n n' H FH PB B4 B5 => ?_⟩
    rw [shellStepBound_congr_code CG CG₀ (hc.trans h₀.symm)]
    exact h n n' H FH PB B4 B5
  · exact ⟨0, 0, fun {GO} CG hc => absurd ⟨GO, CG, hc⟩ hex⟩

/-- The constant `A` of the closed form of `shellStepBound` (`shellStepBound_closedForm_add`). -/
noncomputable def shellStepConst (cG cS cO cH : ℕ) : ℕ :=
  (shellStepBound_closedForm_add cG cS cO cH).choose

/-- The exponent `e` of the closed form of `shellStepBound` (`shellStepBound_closedForm_add`). -/
noncomputable def shellStepExp (cG cS cO cH : ℕ) : ℕ :=
  (shellStepBound_closedForm_add cG cS cO cH).choose_spec.choose

/-- **The closed form of `shellStepBound` with named constants**:
`shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤ shellStepConst CG.c cS cO cH ·
(2^{n + n'} (H + 1) (FH + 1))^e + PB + 2 B4 + 2 B5`, `e = shellStepExp CG.c cS cO cH`. -/
theorem shellStepBound_le_closedForm {GO : GraphIsoOracle} (CG : GraphIsoCode GO)
    (cS cO cH n n' H FH PB B4 B5 : ℕ) :
    shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤
      shellStepConst CG.c cS cO cH *
          (2 ^ (n + n') * (H + 1) * (FH + 1)) ^ shellStepExp CG.c cS cO cH +
        PB + 2 * B4 + 2 * B5 :=
  (shellStepBound_closedForm_add CG.c cS cO cH).choose_spec.choose_spec CG rfl n n' H FH PB B4 B5

/-! ### The height of the filtered cosets -/

/-- `ShellStepBounds.filterHt c n n' b₀` as a function of the height `U = lipCallHt c n n' b₀` of
the lattice calls (`filterHt_eq_filterHtOf`). -/
def filterHtOf (c n n' U : ℕ) : ℕ :=
  2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (U + 1) +
      answerGenHt n (answerFormHt n (2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (U + 1))) +
    (2 * (n * blockA n) * n' * (2 ^ 54 * shellT c n n' ^ 82 * (U + 1)) +
        cramerExp n' (2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (U + 1)) +
      answerFormHt n (2 ^ 22 * ((n + n') * 2 ^ n) ^ 32 * (U + 1)) + 2)

/-- `filterHt` through `filterHtOf`. -/
theorem filterHt_eq_filterHtOf (c n n' b₀ : ℕ) :
    filterHt c n n' b₀ = filterHtOf c n n' (lipCallHt c n n' b₀) :=
  rfl

/-- `filterHtOf` is polynomial for logarithmic `c`, `n`, `n'` and polynomial `U`. -/
theorem filterHtOf_polyB {α : Type*} {sz : SizeFun α} {c n n' U : α → ℕ} (hc : LogB sz c)
    (hn : LogB sz n) (hn' : LogB sz n') (hU : PolyB sz U) :
    PolyB sz (fun x => filterHtOf (c x) (n x) (n' x) (U x)) := by
  unfold filterHtOf answerGenHt answerFormHt cramerExp shellT
  fun_prop

/-- The size of the heights on `(c, n, n', U)`: `2^{c + n + n'} (U + 1)`. -/
def heightSize (a : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2 + 1)

/-- `2^k ≤ heightSize a` for `k ≤ c + n + n'`. -/
theorem two_pow_le_heightSize (a : ℕ × ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≤ a.1 + a.2.1 + a.2.2.1) :
    2 ^ k ≤ heightSize a := by
  unfold heightSize
  calc 2 ^ k ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) := Nat.pow_le_pow_right (by norm_num) hk
    _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- `filterHtOf` is polynomial in `heightSize`. -/
theorem filterHtOf_polyB_heightSize :
    PolyB heightSize (fun a : ℕ × ℕ × ℕ × ℕ => filterHtOf a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  filterHtOf_polyB (LogB.of_two_pow_le fun a => two_pow_le_heightSize a (by omega))
    (LogB.of_two_pow_le fun a => two_pow_le_heightSize a (by omega))
    (LogB.of_two_pow_le fun a => two_pow_le_heightSize a (by omega))
    (PolyB.of_le_size fun a => by
      unfold heightSize
      calc a.2.2.2 ≤ a.2.2.2 + 1 := Nat.le_succ _
        _ ≤ 2 ^ (a.1 + a.2.1 + a.2.2.1) * (a.2.2.2 + 1) :=
            Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)

/-- The arithmetic of `filterHt_add_one_le_closed`: for `U + 1 ≤ 2^{2000 (s + 1)} (b₀ + 1)`,
`A (2^s (U + 1) + 1)^e + 1 ≤ 2^{K (s + 1)} (b₀ + 1)^K` with `K = A + 40 + 2001 e`. -/
theorem filterHtClosed_arith {A e s U b₀ : ℕ} (hU : U + 1 ≤ 2 ^ (2000 * (s + 1)) * (b₀ + 1)) :
    A * (2 ^ s * (U + 1) + 1) ^ e + 1 ≤
      2 ^ ((A + 40 + 2001 * e) * (s + 1)) * (b₀ + 1) ^ (A + 40 + 2001 * e) := by
  have hm1 : 1 ≤ s + 1 := Nat.succ_pos s
  have h3 : 1 ≤ 2 ^ s * (U + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
  have h2 : 2 ^ s * (U + 1) + 1 ≤ 2 ^ (2001 * (s + 1)) * (b₀ + 1) := by
    have e1 : 2 ^ (2001 * (s + 1)) = 2 * 2 ^ s * 2 ^ (2000 * (s + 1)) := by
      rw [show 2001 * (s + 1) = 1 + s + 2000 * (s + 1) by ring, pow_add, pow_add, pow_one]
    rw [e1]
    calc 2 ^ s * (U + 1) + 1 ≤ 2 * (2 ^ s * (U + 1)) := by omega
      _ ≤ 2 * (2 ^ s * (2 ^ (2000 * (s + 1)) * (b₀ + 1))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hU)
      _ = 2 * 2 ^ s * 2 ^ (2000 * (s + 1)) * (b₀ + 1) := by
          generalize 2 ^ (2000 * (s + 1)) = K
          ring
  have hx1 : 1 ≤ (2 ^ (2001 * (s + 1)) * (b₀ + 1)) ^ e :=
    Nat.one_le_pow _ _ (Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _))
  have h4 := LatticeStepBounds.latticeStepClosed_mul_add_forty_le (A := A) hx1 hm1
  have heK : e ≤ A + 40 + 2001 * e := by omega
  have h5 : A * (2 ^ s * (U + 1) + 1) ^ e ≤ A * (2 ^ (2001 * (s + 1)) * (b₀ + 1)) ^ e :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left h2 e)
  calc A * (2 ^ s * (U + 1) + 1) ^ e + 1 ≤ A * (2 ^ (2001 * (s + 1)) * (b₀ + 1)) ^ e + 40 := by
        omega
    _ ≤ 2 ^ ((A + 40) * (s + 1)) * (2 ^ (2001 * (s + 1)) * (b₀ + 1)) ^ e := h4
    _ = 2 ^ ((A + 40 + 2001 * e) * (s + 1)) * (b₀ + 1) ^ e := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
          show (A + 40) * (s + 1) + 2001 * (s + 1) * e = (A + 40 + 2001 * e) * (s + 1) by ring]
    _ ≤ 2 ^ ((A + 40 + 2001 * e) * (s + 1)) * (b₀ + 1) ^ (A + 40 + 2001 * e) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) heK)

/-- **The height of the filtered cosets in single-exponential form**: there is an absolute `K` with
`filterHt c n n' b₀ + 1 ≤ 2^{K (n + n' + c + 1)} (b₀ + 1)^K`. -/
theorem filterHt_add_one_le_closed :
    ∃ K : ℕ, ∀ c n n' b₀ : ℕ,
      filterHt c n n' b₀ + 1 ≤ 2 ^ (K * (n + n' + c + 1)) * (b₀ + 1) ^ K := by
  obtain ⟨A, e, h⟩ := filterHtOf_polyB_heightSize
  refine ⟨A + 40 + 2001 * e, fun c n n' b₀ => ?_⟩
  have hU := lipCallHt_add_one_le c n n' b₀
  have h1 : filterHt c n n' b₀ ≤
      A * (2 ^ (c + n + n') * (lipCallHt c n n' b₀ + 1) + 1) ^ e := by
    rw [filterHt_eq_filterHtOf]
    exact h (c, n, n', lipCallHt c n n' b₀)
  have hs : n + n' + c + 1 = c + n + n' + 1 := by omega
  rw [hs] at hU ⊢
  have h2 := filterHtClosed_arith (A := A) (e := e) hU
  omega

/-- The absolute exponent of `filterHt_add_one_le_closed`. -/
noncomputable def filterHtExp : ℕ :=
  filterHt_add_one_le_closed.choose

/-- `filterHt c n n' b₀ + 1 ≤ 2^{filterHtExp (n + n' + c + 1)} (b₀ + 1)^{filterHtExp}`. -/
theorem filterHt_add_one_le (c n n' b₀ : ℕ) :
    filterHt c n n' b₀ + 1 ≤ 2 ^ (filterHtExp * (n + n' + c + 1)) * (b₀ + 1) ^ filterHtExp :=
  filterHt_add_one_le_closed.choose_spec c n n' b₀

/-! ### The shell transitions at the heights of Lemma 20 -/

/-- The arithmetic of the shell transitions at the heights of Lemma 20: for `m ≥ 1`,
`2^N ≤ 2^m`, `H + 1 ≤ 2^{2300 m} (b₀ + 1)` and `FH + 1 ≤ 2^{K m} (b₀ + 1)^K`,
`A (2^N (H + 1) (FH + 1))^e ≤ 2^{E m} (b₀ + 1)^E` with `E = A + (2302 + 2 K) e`. -/
theorem shellStepClosed_arith {A e K m N H FH b₀ : ℕ} (hm1 : 1 ≤ m) (hN : 2 ^ N ≤ 2 ^ m)
    (hH : H + 1 ≤ 2 ^ (2300 * m) * (b₀ + 1)) (hF : FH + 1 ≤ 2 ^ (K * m) * (b₀ + 1) ^ K) :
    A * (2 ^ N * (H + 1) * (FH + 1)) ^ e ≤
      2 ^ ((A + (2302 + 2 * K) * e) * m) * (b₀ + 1) ^ (A + (2302 + 2 * K) * e) := by
  have hX : 2 ^ N * (H + 1) * (FH + 1) ≤ 2 ^ ((2301 + K) * m) * (b₀ + 1) ^ (K + 1) := by
    calc 2 ^ N * (H + 1) * (FH + 1) ≤
          2 ^ m * (2 ^ (2300 * m) * (b₀ + 1)) * (2 ^ (K * m) * (b₀ + 1) ^ K) :=
          Nat.mul_le_mul (Nat.mul_le_mul hN hH) hF
      _ = 2 ^ ((2301 + K) * m) * (b₀ + 1) ^ (K + 1) := by
          rw [show (2301 + K) * m = m + 2300 * m + K * m by ring, pow_add, pow_add, pow_succ]
          ring
  have hA : A ≤ 2 ^ (A * m) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hm1))
  have hb : 1 ≤ b₀ + 1 := Nat.succ_pos _
  have hE1 : A + (2301 + K) * e ≤ A + (2302 + 2 * K) * e := by
    have := Nat.mul_le_mul_right e (show 2301 + K ≤ 2302 + 2 * K by omega)
    omega
  have hE2 : (K + 1) * e ≤ A + (2302 + 2 * K) * e := by
    have := Nat.mul_le_mul_right e (show K + 1 ≤ 2302 + 2 * K by omega)
    omega
  calc A * (2 ^ N * (H + 1) * (FH + 1)) ^ e ≤
        2 ^ (A * m) * (2 ^ ((2301 + K) * m) * (b₀ + 1) ^ (K + 1)) ^ e :=
        Nat.mul_le_mul hA (Nat.pow_le_pow_left hX e)
    _ = 2 ^ ((A + (2301 + K) * e) * m) * (b₀ + 1) ^ ((K + 1) * e) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        ring
    _ ≤ 2 ^ ((A + (2302 + 2 * K) * e) * m) * (b₀ + 1) ^ (A + (2302 + 2 * K) * e) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m hE1))
          (Nat.pow_le_pow_right hb hE2)

/-- The exponent of the shell transitions in single-exponential form:
`shellStepConst + (2302 + 2 filterHtExp) shellStepExp`. -/
noncomputable def shellTransExp (cG cS cO cH : ℕ) : ℕ :=
  shellStepConst cG cS cO cH + (2302 + 2 * filterHtExp) * shellStepExp cG cS cO cH

/-- **The shell step's bound at the heights of Lemma 20, in single-exponential form**: with
`H = shellHt cO n n' b₀`, `FH = filterHt cO n n' b₀` and `E₂ = shellTransExp CG.c cS cO cH`,
`shellStepBound CG cS cO cH n n' H FH PB B4 B5 ≤ 2^{E₂ (n + n' + cO + 1)} (b₀ + 1)^{E₂} + PB +
2 B4 + 2 B5`. -/
theorem shellStepBound_heights_le {GO : GraphIsoOracle} (CG : GraphIsoCode GO)
    (cS cO cH n n' b₀ PB B4 B5 : ℕ) :
    shellStepBound CG cS cO cH n n' (shellHt cO n n' b₀) (filterHt cO n n' b₀) PB B4 B5 ≤
      2 ^ (shellTransExp CG.c cS cO cH * (n + n' + cO + 1)) *
          (b₀ + 1) ^ shellTransExp CG.c cS cO cH + PB + 2 * B4 + 2 * B5 := by
  have h1 := shellStepBound_le_closedForm CG cS cO cH n n' (shellHt cO n n' b₀)
    (filterHt cO n n' b₀) PB B4 B5
  have h2 := shellStepClosed_arith (A := shellStepConst CG.c cS cO cH)
    (e := shellStepExp CG.c cS cO cH) (by omega : 1 ≤ n + n' + cO + 1)
    (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (n + n') ≤ 2 ^ (n + n' + cO + 1))
    (shellHt_add_one_le cO n n' b₀) (filterHt_add_one_le cO n n' b₀)
  unfold shellTransExp
  omega

/-! ### All transitions -/

/-- `2^{E₁ m} (b + 1)^{E₁} + 2^{E₂ m} (b + 1)^{E₂} ≤ 2^{(E₁ + E₂ + 1) m} (b + 1)^{E₁ + E₂ + 1}` for
`m ≥ 1`. -/
theorem shellStepClosed_two_pow_add_le {E₁ E₂ m b : ℕ} (hm1 : 1 ≤ m) :
    2 ^ (E₁ * m) * (b + 1) ^ E₁ + 2 ^ (E₂ * m) * (b + 1) ^ E₂ ≤
      2 ^ ((E₁ + E₂ + 1) * m) * (b + 1) ^ (E₁ + E₂ + 1) := by
  have hb : 1 ≤ b + 1 := Nat.succ_pos _
  have h1 : 2 ^ (E₁ * m) * (b + 1) ^ E₁ ≤ 2 ^ ((E₁ + E₂) * m) * (b + 1) ^ (E₁ + E₂) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m (by omega)))
      (Nat.pow_le_pow_right hb (by omega))
  have h2 : 2 ^ (E₂ * m) * (b + 1) ^ E₂ ≤ 2 ^ ((E₁ + E₂) * m) * (b + 1) ^ (E₁ + E₂) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right m (by omega)))
      (Nat.pow_le_pow_right hb (by omega))
  have h3 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  calc 2 ^ (E₁ * m) * (b + 1) ^ E₁ + 2 ^ (E₂ * m) * (b + 1) ^ E₂ ≤
        2 * (2 ^ ((E₁ + E₂) * m) * (b + 1) ^ (E₁ + E₂)) := by omega
    _ ≤ 2 ^ m * (2 ^ ((E₁ + E₂) * m) * (b + 1) ^ (E₁ + E₂)) := Nat.mul_le_mul_right _ h3
    _ = 2 ^ ((E₁ + E₂ + 1) * m) * (b + 1) ^ (E₁ + E₂) := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        ring
    _ ≤ 2 ^ ((E₁ + E₂ + 1) * m) * (b + 1) ^ (E₁ + E₂ + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))

/-- The exponent of all transitions in single-exponential form: the lattice step's
(`LatticeStepBounds.latticeTransExp`) plus the shell step's (`shellTransExp`) plus one. It depends
only on the constants of the cited codes. -/
noncomputable def lipStepExp (cG cV cH cS cO : ℕ) : ℕ :=
  LatticeStepBounds.latticeTransExp cV cH + shellTransExp cG cS cO cH + 1

/-- **The uniform bound of all transitions in closed form** (Theorem 3): with
`E = lipStepExp CG.c cV cH cS cO`,
`lipStepBound CG cV cH cS cO n n' b₀ PB B4 B5 ≤ 2^{E (n + n' + cO + 1)} (b₀ + 1)^E + (n + 1) PB +
2 B4 + 2 B5`. -/
theorem lipStepBound_le_closedForm {GO : GraphIsoOracle} (CG : GraphIsoCode GO)
    (cV cH cS cO n n' b₀ PB B4 B5 : ℕ) :
    lipStepBound CG cV cH cS cO n n' b₀ PB B4 B5 ≤
      2 ^ (lipStepExp CG.c cV cH cS cO * (n + n' + cO + 1)) *
          (b₀ + 1) ^ lipStepExp CG.c cV cH cS cO + (n + 1) * PB + 2 * B4 + 2 * B5 := by
  have h1 := LatticeStepBounds.latticeStepBound_add_forty_le_add cV cH cO (r := max n n') b₀ PB
    (max_le (Nat.le_add_right n n') (Nat.le_add_left n' n))
  have h2 := shellStepBound_heights_le CG cS cO cH n n' b₀ PB B4 B5
  have h3 := shellStepClosed_two_pow_add_le (E₁ := LatticeStepBounds.latticeTransExp cV cH)
    (E₂ := shellTransExp CG.c cS cO cH) (b := b₀) (by omega : 1 ≤ n + n' + cO + 1)
  unfold lipStepBound lipStepExp
  rw [Nat.add_mul n 1 PB, Nat.one_mul]
  omega

variable {n n' : ℕ} {O : SquareHNFOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {PF : PointFilter}
  {BS : BalancedSplit} {MO : MembershipOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle}
  {CV : VoronoiCode VO} {CH : SquareHNFCode O} {CS : ShrunkSubspaceCode SO} {CG : GraphIsoCode GO}

/-- **Theorem 3, the running time of the driver in closed form**: under the hypotheses of
`time_lipCode_le_of_pointFilterTimeLeAll`, the driver of `lipCode` run with gas `2 · 2^{2^199 n}`
takes at most `2 · 2^{2^199 n} (2^{E (n + n' + c + 1)} (b₀ + 1)^E + (n + 1) PB + 2 B4 + 2 B5 + 34) +
10` instructions, `c = SO.c`, `E = lipStepExp CG.c CV.c CH.c CS.c SO.c`. -/
theorem time_lipCode_le_closedForm (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {PB B4 B5 : ℕ} (hPB : PointFilterTimeLeAll P w G G' SO.c b₀ PB)
    (hsub : SubTimeLe S VO GO w B4 B5) :
    MachineDriver.time (TopLevelW.lipCode BS MO CV CH CS CG P S) w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) *
        (2 ^ (lipStepExp CG.c CV.c CH.c CS.c SO.c * (n + n' + SO.c + 1)) *
            (b₀ + 1) ^ lipStepExp CG.c CV.c CH.c CS.c SO.c +
          (n + 1) * PB + 2 * B4 + 2 * B5 + 34) + 10 :=
  (time_lipCode_le_of_pointFilterTimeLeAll P S hPV hPF hG hG' h2 hGH hGH' w hPB hsub).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (lipStepBound_le_closedForm CG CV.c CH.c CS.c SO.c n n' b₀ PB B4 B5) 34)) 10)

end SingleExponentialLIP.WordRAM.ShellStepBounds
