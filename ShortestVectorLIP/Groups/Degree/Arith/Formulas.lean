import ShortestVectorLIP.Groups.Degree.Arith.Basic

/-!
# The library's order formulas, its `|Out|` bounds, and the planned degree bounds

Plain `ℕ`-valued transcriptions, for the groups of Lie type, of

* the order formulas `CFSG.Open.orderA`, …, `CFSG.Open.orderTits` (`CFSG/Open/OrderForm.lean` of
  AxiomMath/CFSG b74053f), which `CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula`
  assembles and `lieOrderBridge_holds` proves to be `Nat.card` of every catalog group;
* the cases of `CFSG.StandardType.FrameRoute.tmLieOut` (`GGTorusMaxSieveDefs.lean`), the bound
  `d · f · g` with `Nat.card (MulAut J) ∣ Nat.card J * tmLieOut d` (`tmLieOutAll_holds`);
* the degree lower bounds `B` of the M10 data plan (`docs/notes/M10-data-plan.md`, §4).

**Parametrization.** The bodies are copied verbatim, with TauCeti's `q : PrimePower` replaced by
three numbers: `q` for `q.card`, `p` for `q.p` and `e` for `q.exponent` (so `q = p ^ e`, which is
`TauCeti.PrimePower.card_def`); the rank `n` is TauCeti's (`A n q = PSL_{n+1}(q)`), and the
Suzuki and Ree groups keep the library's field order `2 ^ (2m+1)`, `3 ^ (2m+1)`. Thus, for
example, `lieOrderFormula (.A n q) = ordA n q.card` and `tmLieOut (.A n q) =
outA n q.card q.exponent` hold by unfolding (the correspondence table is in
`docs/notes/CF-arith-handoff.md`).

Also proved here: `|X| ≤ q ^ dim` for every family (`ordA_le_pow`, …; missing from the library
according to `docs/notes/M10-libraries.md`), and the bounds of `ordX * outX` by a power of `q`
used in `Arith/Classical.lean` and `Arith/Exceptional.lean`. In each of the latter the gcd of the
order formula cancels against the same gcd in `tmLieOut` (`div_mul_mul_le`).

## References

* `docs/notes/M10-data-plan.md`, §4 (degree bounds per family), §7 (arithmetic).
* `docs/notes/M10-libraries.md`, §3 (the library statements).
-/

namespace ShortestVectorLIP.Degree

open Finset

/-! ### Orders: `CFSG.Open.order*` -/

/-- `|PSL_{n+1}(q)|`; `CFSG.Open.orderA`. -/
def ordA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), (q ^ i - 1)) / Nat.gcd (n + 1) (q - 1)

/-- `|PSU_{n+1}(q)|`; `CFSG.Open.orderTwistedA`. -/
def ordTwistedA (n q : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), if Even i then q ^ i - 1 else q ^ i + 1) /
    Nat.gcd (n + 1) (q + 1)

/-- `|Ω_{2n+1}(q)| = |PSp_{2n}(q)|`; `CFSG.Open.orderBC`. -/
def ordBC (n q : ℕ) : ℕ :=
  q ^ (n * n) * (∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1)) / Nat.gcd 2 (q - 1)

/-- `|PΩ⁺_{2n}(q)|`; `CFSG.Open.orderD`. -/
def ordD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n - 1) * (∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n - 1)

/-- `|PΩ⁻_{2n}(q)|`; `CFSG.Open.orderTwistedD`. -/
def ordTwistedD (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1)) * (q ^ n + 1) * (∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1)) /
    Nat.gcd 4 (q ^ n + 1)

/-- `|E₆(q)|`; `CFSG.Open.orderE6`. -/
def ordE6 (q : ℕ) : ℕ :=
  q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) * (q ^ 2 - 1) /
    Nat.gcd 3 (q - 1)

/-- `|²E₆(q)|`; `CFSG.Open.orderTwistedE6`. -/
def ordTwistedE6 (q : ℕ) : ℕ :=
  q ^ 36 * (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) * (q ^ 2 - 1) /
    Nat.gcd 3 (q + 1)

/-- `|E₇(q)|`; `CFSG.Open.orderE7`. -/
def ordE7 (q : ℕ) : ℕ :=
  q ^ 63 * (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) *
    (q ^ 2 - 1) / Nat.gcd 2 (q - 1)

/-- `|E₈(q)|`; `CFSG.Open.orderE8`. -/
def ordE8 (q : ℕ) : ℕ :=
  q ^ 120 * (q ^ 30 - 1) * (q ^ 24 - 1) * (q ^ 20 - 1) * (q ^ 18 - 1) * (q ^ 14 - 1) *
    (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 2 - 1)

/-- `|F₄(q)|`; `CFSG.Open.orderF4`. -/
def ordF4 (q : ℕ) : ℕ :=
  q ^ 24 * (q ^ 12 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 2 - 1)

/-- `|G₂(q)|`; `CFSG.Open.orderG2`. -/
def ordG2 (q : ℕ) : ℕ :=
  q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1)

/-- `|³D₄(q)|`; `CFSG.Open.orderTrialityD4`. -/
def ordTrialityD4 (q : ℕ) : ℕ :=
  q ^ 12 * (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)

/-- `|²B₂(q)|`; `CFSG.Open.orderSuzuki` (used at `q = 2 ^ (2m+1)`). -/
def ordSuzuki (q : ℕ) : ℕ :=
  q ^ 2 * (q ^ 2 + 1) * (q - 1)

/-- `|²G₂(q)|`; `CFSG.Open.orderRee` (used at `q = 3 ^ (2m+1)`). -/
def ordRee (q : ℕ) : ℕ :=
  q ^ 3 * (q ^ 3 + 1) * (q - 1)

/-- `|²F₄(q)|`; `CFSG.Open.orderTwistedF4` (used at `q = 2 ^ (2m+1)`). -/
def ordTwistedF4 (q : ℕ) : ℕ :=
  q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)

/-- `|²F₄(2)′|`; `CFSG.Open.orderTits`. -/
def ordTits : ℕ := 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13

/-! ### `|Out|` bounds: the cases of `CFSG.StandardType.FrameRoute.tmLieOut`

`q`, `p`, `e` stand for `q.card`, `q.p`, `q.exponent`. For `suzuki m`, `reeG2 m`, `reeF4 m` the
bound is `2 * m + 1` and for `tits` it is `2`; these are written inline. -/

/-- `tmLieOut (.A n q)`. -/
def outA (n q e : ℕ) : ℕ := Nat.gcd (n + 1) (q - 1) * e * (if n = 1 then 1 else 2)

/-- `tmLieOut (.twistedA n q)`. -/
def outTwistedA (n q e : ℕ) : ℕ := 2 * Nat.gcd (n + 1) (q + 1) * e

/-- `tmLieOut (.B n q)`. -/
def outB (n q p e : ℕ) : ℕ := Nat.gcd 2 (q - 1) * e * (if n = 2 ∧ p = 2 then 2 else 1)

/-- `tmLieOut (.C n q)` (independent of `n`). -/
def outC (q e : ℕ) : ℕ := Nat.gcd 2 (q - 1) * e

/-- `tmLieOut (.D n q)`. -/
def outD (n q e : ℕ) : ℕ := Nat.gcd 4 (q ^ n - 1) * e * (if n = 4 then 6 else 2)

/-- `tmLieOut (.twistedD n q)`. -/
def outTwistedD (n q e : ℕ) : ℕ := Nat.gcd 4 (q ^ n + 1) * e * 2

/-- `tmLieOut (.E6 q)`. -/
def outE6 (q e : ℕ) : ℕ := 2 * Nat.gcd 3 (q - 1) * e

/-- `tmLieOut (.E7 q)`. -/
def outE7 (q e : ℕ) : ℕ := Nat.gcd 2 (q - 1) * e

/-- `tmLieOut (.E8 q)`. -/
def outE8 (e : ℕ) : ℕ := e

/-- `tmLieOut (.F4 q)`. -/
def outF4 (p e : ℕ) : ℕ := e * (if p = 2 then 2 else 1)

/-- `tmLieOut (.G2 q)`. -/
def outG2 (p e : ℕ) : ℕ := e * (if p = 3 then 2 else 1)

/-- `tmLieOut (.twistedE6 q)`. -/
def outTwistedE6 (q e : ℕ) : ℕ := 2 * Nat.gcd 3 (q + 1) * e

/-- `tmLieOut (.trialityD4 q)`. -/
def outTrialityD4 (e : ℕ) : ℕ := 3 * e

/-! ### The degree lower bounds `B` of the data plan (§4) -/

/-- Type `A n q`: `(q - 1) / gcd(2, q - 1)` for `n = 1` (`L₂(q)`, root group and torus), and
`q ^ (n - 1) (q - 1)` for `n ≥ 2` (Heisenberg with torus). -/
def degA (n q : ℕ) : ℕ := if n = 1 then (q - 1) / Nat.gcd 2 (q - 1) else q ^ (n - 1) * (q - 1)

/-- Type `twistedA n q`: `q ^ (n - 1) (q - 1)`. -/
def degTwistedA (n q : ℕ) : ℕ := q ^ (n - 1) * (q - 1)

/-- Type `B n q` (`q = p ^ e`): for `n = 2`, `3 e + 1` if `p = 2` (rank lemma on `2 ^ {3e}`) and
`q` if `p` is odd; for `n ≥ 3`, `q ^ (2n - 4)`. -/
def degB (n q p e : ℕ) : ℕ := if n = 2 then (if p = 2 then 3 * e + 1 else q) else q ^ (2 * n - 4)

/-- Type `C n q` (`q` odd): `q ^ (n - 1)`. -/
def degC (n q : ℕ) : ℕ := q ^ (n - 1)

/-- Type `D n q`: `q ^ (2n - 4)`. -/
def degD (n q : ℕ) : ℕ := q ^ (2 * n - 4)

/-- Type `twistedD n q`: `q ^ (2n - 6)`. -/
def degTwistedD (n q : ℕ) : ℕ := q ^ (2 * n - 6)

/-- `E₆(q)`: `q ^ 10`. -/
def degE6 (q : ℕ) : ℕ := q ^ 10

/-- `E₇(q)`: `q ^ 16`. -/
def degE7 (q : ℕ) : ℕ := q ^ 16

/-- `E₈(q)`: `q ^ 28`. -/
def degE8 (q : ℕ) : ℕ := q ^ 28

/-- `F₄(q)`: `q ^ 4`. -/
def degF4 (q : ℕ) : ℕ := q ^ 4

/-- `G₂(q)`: `q (q - 1)`. -/
def degG2 (q : ℕ) : ℕ := q * (q - 1)

/-- `²E₆(q)`: `q ^ 4`. -/
def degTwistedE6 (q : ℕ) : ℕ := q ^ 4

/-- `³D₄(q)`: `q ^ 3 - 1`. -/
def degTrialityD4 (q : ℕ) : ℕ := q ^ 3 - 1

/-- `²B₂(q)`, `q = 2 ^ (2m+1)`: `q - 1`. -/
def degSuzuki (q : ℕ) : ℕ := q - 1

/-- `²G₂(q)`, `q = 3 ^ (2m+1)`: `(q - 1) / 2`. -/
def degRee (q : ℕ) : ℕ := (q - 1) / 2

/-- `²F₄(q)`, `q = 2 ^ (2m+1)`: `q - 1`. -/
def degTwistedF4 (q : ℕ) : ℕ := q - 1

/-! ### `|X| ≤ q ^ dim` -/

/-- A product of `x ≤ q ^ a` and `y ≤ q ^ k` is at most `q ^ (a + k)`. -/
theorem mul_le_pow_add {q x y a k : ℕ} (hx : x ≤ q ^ a) (hy : y ≤ q ^ k) :
    x * y ≤ q ^ (a + k) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

/-- The numerator of `ordA`. -/
theorem numA_le (n q : ℕ) :
    q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (q ^ i - 1) ≤ q ^ (n * (n + 2)) := by
  simpa using pow_tri_mul_prod_le 0 (fun i => q ^ i - 1) (fun i _ => by simp) n

/-- The numerator of `ordTwistedA` (each factor `q ^ i ± 1` is at most `q ^ (i + 1)`). -/
theorem numTwistedA_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (if Even i then q ^ i - 1 else q ^ i + 1) ≤
      q ^ (n * (n + 2) + n) := by
  have h := pow_tri_mul_prod_le (q := q) 1
    (fun i => if Even i then q ^ i - 1 else q ^ i + 1) (fun i _ => by
      split_ifs
      · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      · exact pow_add_one_le_pow_succ hq i) n
  simpa using h

/-- The numerator of `ordBC`. -/
theorem numBC_le (n q : ℕ) :
    q ^ (n * n) * ∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1) ≤ q ^ (n * n + n * (n + 1)) :=
  mul_le_pow_add le_rfl (prod_Icc_one_pow_two_mul_sub_one_le q n)

/-- The numerator of `ordD`. -/
theorem numD_le (n q : ℕ) :
    q ^ (n * (n - 1)) * (q ^ n - 1) * ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1) ≤
      q ^ (n * (n - 1) + n + (n - 1) * (n - 1 + 1)) :=
  mul_le_pow_add (mul_le_pow_add le_rfl (Nat.sub_le _ _))
    (prod_Icc_one_pow_two_mul_sub_one_le q (n - 1))

/-- The numerator of `ordTwistedD`. -/
theorem numTwistedD_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    q ^ (n * (n - 1)) * (q ^ n + 1) * ∏ i ∈ Icc 1 (n - 1), (q ^ (2 * i) - 1) ≤
      q ^ (n * (n - 1) + (n + 1) + (n - 1) * (n - 1 + 1)) :=
  mul_le_pow_add (mul_le_pow_add le_rfl (pow_add_one_le_pow_succ hq n))
    (prod_Icc_one_pow_two_mul_sub_one_le q (n - 1))

/-- `|PSL_{n+1}(q)| ≤ q ^ (n (n + 2))`. -/
theorem ordA_le_pow (n q : ℕ) : ordA n q ≤ q ^ (n * (n + 2)) :=
  (Nat.div_le_self _ _).trans (numA_le n q)

/-- `|PSU_{n+1}(q)| ≤ q ^ (n (n + 2) + n)` for `q ≥ 2`. -/
theorem ordTwistedA_le_pow {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ordTwistedA n q ≤ q ^ (n * (n + 2) + n) :=
  (Nat.div_le_self _ _).trans (numTwistedA_le hq n)

/-- `|PSp_{2n}(q)| ≤ q ^ (n n + n (n + 1))`. -/
theorem ordBC_le_pow (n q : ℕ) : ordBC n q ≤ q ^ (n * n + n * (n + 1)) :=
  (Nat.div_le_self _ _).trans (numBC_le n q)

/-- `|PΩ⁺_{2n}(q)| ≤ q ^ (n (n - 1) + n + (n - 1) n)`. -/
theorem ordD_le_pow (n q : ℕ) : ordD n q ≤ q ^ (n * (n - 1) + n + (n - 1) * (n - 1 + 1)) :=
  (Nat.div_le_self _ _).trans (numD_le n q)

/-- `|PΩ⁻_{2n}(q)| ≤ q ^ (n (n - 1) + (n + 1) + (n - 1) n)` for `q ≥ 2`. -/
theorem ordTwistedD_le_pow {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ordTwistedD n q ≤ q ^ (n * (n - 1) + (n + 1) + (n - 1) * (n - 1 + 1)) :=
  (Nat.div_le_self _ _).trans (numTwistedD_le hq n)

/-- The numerator of `ordE6`. -/
theorem numE6_le (q : ℕ) :
    q ^ 36 * (q ^ 12 - 1) * (q ^ 9 - 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 - 1) * (q ^ 2 - 1) ≤
      q ^ 78 :=
  calc _ ≤ q ^ 36 * q ^ 12 * q ^ 9 * q ^ 8 * q ^ 6 * q ^ 5 * q ^ 2 := by
        gcongr <;> exact Nat.sub_le _ _
    _ = q ^ 78 := by ring

/-- The numerator of `ordTwistedE6` (`q ≥ 2`; the factors `q ^ k + 1` are bounded by
`q ^ (k + 1)`). -/
theorem numTwistedE6_le {q : ℕ} (hq : 2 ≤ q) :
    q ^ 36 * (q ^ 12 - 1) * (q ^ 9 + 1) * (q ^ 8 - 1) * (q ^ 6 - 1) * (q ^ 5 + 1) * (q ^ 2 - 1) ≤
      q ^ 80 :=
  calc _ ≤ q ^ 36 * q ^ 12 * q ^ (9 + 1) * q ^ 8 * q ^ 6 * q ^ (5 + 1) * q ^ 2 := by
        gcongr
        all_goals first
          | exact Nat.sub_le _ _
          | exact pow_add_one_le_pow_succ hq _
    _ = q ^ 80 := by ring

/-- The numerator of `ordE7`. -/
theorem numE7_le (q : ℕ) :
    q ^ 63 * (q ^ 18 - 1) * (q ^ 14 - 1) * (q ^ 12 - 1) * (q ^ 10 - 1) * (q ^ 8 - 1) *
      (q ^ 6 - 1) * (q ^ 2 - 1) ≤ q ^ 133 :=
  calc _ ≤ q ^ 63 * q ^ 18 * q ^ 14 * q ^ 12 * q ^ 10 * q ^ 8 * q ^ 6 * q ^ 2 := by
        gcongr <;> exact Nat.sub_le _ _
    _ = q ^ 133 := by ring

/-- `|E₆(q)| ≤ q ^ 78`. -/
theorem ordE6_le_pow (q : ℕ) : ordE6 q ≤ q ^ 78 := (Nat.div_le_self _ _).trans (numE6_le q)

/-- `|²E₆(q)| ≤ q ^ 80` for `q ≥ 2`. -/
theorem ordTwistedE6_le_pow {q : ℕ} (hq : 2 ≤ q) : ordTwistedE6 q ≤ q ^ 80 :=
  (Nat.div_le_self _ _).trans (numTwistedE6_le hq)

/-- `|E₇(q)| ≤ q ^ 133`. -/
theorem ordE7_le_pow (q : ℕ) : ordE7 q ≤ q ^ 133 := (Nat.div_le_self _ _).trans (numE7_le q)

/-- `|E₈(q)| ≤ q ^ 248`. -/
theorem ordE8_le_pow (q : ℕ) : ordE8 q ≤ q ^ 248 :=
  calc ordE8 q ≤ q ^ 120 * q ^ 30 * q ^ 24 * q ^ 20 * q ^ 18 * q ^ 14 * q ^ 12 * q ^ 8 *
        q ^ 2 := by unfold ordE8; gcongr <;> exact Nat.sub_le _ _
    _ = q ^ 248 := by ring

/-- `|F₄(q)| ≤ q ^ 52`. -/
theorem ordF4_le_pow (q : ℕ) : ordF4 q ≤ q ^ 52 :=
  calc ordF4 q ≤ q ^ 24 * q ^ 12 * q ^ 8 * q ^ 6 * q ^ 2 := by
        unfold ordF4; gcongr <;> exact Nat.sub_le _ _
    _ = q ^ 52 := by ring

/-- `|G₂(q)| ≤ q ^ 14`. -/
theorem ordG2_le_pow (q : ℕ) : ordG2 q ≤ q ^ 14 :=
  calc ordG2 q ≤ q ^ 6 * q ^ 6 * q ^ 2 := by unfold ordG2; gcongr <;> exact Nat.sub_le _ _
    _ = q ^ 14 := by ring

/-- `|³D₄(q)| ≤ q ^ 29` for `q ≥ 2` (with `q ^ 8 + q ^ 4 + 1 ≤ q ^ 9`). -/
theorem ordTrialityD4_le_pow {q : ℕ} (hq : 2 ≤ q) : ordTrialityD4 q ≤ q ^ 29 := by
  have h9 : q ^ 8 + q ^ 4 + 1 ≤ q ^ 9 := by
    have hx : 2 ≤ q ^ 4 := (Nat.pow_le_pow_left hq 4).trans' (by norm_num)
    have e8 : q ^ 8 = q ^ 4 * q ^ 4 := by ring
    have e9 : q ^ 9 = q ^ 4 * q ^ 4 * q := by ring
    rw [e8, e9]
    have h2 := Nat.mul_le_mul_left (q ^ 4 * q ^ 4) hq
    have h3 := Nat.mul_le_mul_left (q ^ 4) hx
    linarith
  calc ordTrialityD4 q ≤ q ^ 12 * q ^ 9 * q ^ 6 * q ^ 2 := by
        unfold ordTrialityD4
        gcongr <;> exact Nat.sub_le _ _
    _ = q ^ 29 := by ring

/-- `|²B₂(q)| ≤ q ^ 6` for `q ≥ 2`. -/
theorem ordSuzuki_le_pow {q : ℕ} (hq : 2 ≤ q) : ordSuzuki q ≤ q ^ 6 :=
  calc ordSuzuki q ≤ q ^ 2 * q ^ (2 + 1) * q ^ 1 := by
        unfold ordSuzuki
        gcongr
        · exact pow_add_one_le_pow_succ hq 2
        · simp
    _ = q ^ 6 := by ring

/-- `|²G₂(q)| ≤ q ^ 8` for `q ≥ 2`. -/
theorem ordRee_le_pow {q : ℕ} (hq : 2 ≤ q) : ordRee q ≤ q ^ 8 :=
  calc ordRee q ≤ q ^ 3 * q ^ (3 + 1) * q ^ 1 := by
        unfold ordRee
        gcongr
        · exact pow_add_one_le_pow_succ hq 3
        · simp
    _ = q ^ 8 := by ring

/-- `|²F₄(q)| ≤ q ^ 28` for `q ≥ 2`. -/
theorem ordTwistedF4_le_pow {q : ℕ} (hq : 2 ≤ q) : ordTwistedF4 q ≤ q ^ 28 :=
  calc ordTwistedF4 q ≤ q ^ 12 * q ^ (6 + 1) * q ^ 4 * q ^ (3 + 1) * q ^ 1 := by
        unfold ordTwistedF4
        gcongr
        · exact pow_add_one_le_pow_succ hq 6
        · exact Nat.sub_le _ _
        · exact pow_add_one_le_pow_succ hq 3
        · simp
    _ = q ^ 28 := by ring

/-! ### `ordX * outX`: the gcd cancels -/

/-- `ordA n q * outA n q e ≤ q ^ (n (n + 2)) * (e * c)`, `c = 1` for `n = 1`, else `2`. -/
theorem ordA_mul_outA_le_pow_mul (n q e : ℕ) :
    ordA n q * outA n q e ≤ q ^ (n * (n + 2)) * (e * (if n = 1 then 1 else 2)) := by
  unfold ordA outA
  rw [mul_assoc (Nat.gcd _ _)]
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numA_le n q))

/-- `ordTwistedA n q * outTwistedA n q e ≤ q ^ (n (n + 2) + n) * (2 e)` for `q ≥ 2`. -/
theorem ordTwistedA_mul_outTwistedA_le_pow_mul {q : ℕ} (hq : 2 ≤ q) (n e : ℕ) :
    ordTwistedA n q * outTwistedA n q e ≤ q ^ (n * (n + 2) + n) * (2 * e) := by
  unfold ordTwistedA outTwistedA
  rw [show 2 * Nat.gcd (n + 1) (q + 1) * e = Nat.gcd (n + 1) (q + 1) * (2 * e) by ring]
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numTwistedA_le hq n))

/-- `ordBC n q * outB n q p e ≤ q ^ (n n + n (n + 1)) * (e * c)`, `c = 2` if `n = 2` and
`p = 2`, else `1`. -/
theorem ordBC_mul_outB_le_pow_mul (n q p e : ℕ) :
    ordBC n q * outB n q p e ≤
      q ^ (n * n + n * (n + 1)) * (e * (if n = 2 ∧ p = 2 then 2 else 1)) := by
  unfold ordBC outB
  rw [mul_assoc (Nat.gcd _ _)]
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numBC_le n q))

/-- `ordBC n q * outC q e ≤ q ^ (n n + n (n + 1)) * e`. -/
theorem ordBC_mul_outC_le_pow_mul (n q e : ℕ) :
    ordBC n q * outC q e ≤ q ^ (n * n + n * (n + 1)) * e := by
  unfold ordBC outC
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numBC_le n q))

/-- `ordD n q * outD n q e ≤ q ^ (n (n - 1) + n + (n - 1) n) * (e * c)`, `c = 6` if `n = 4`,
else `2`. -/
theorem ordD_mul_outD_le_pow_mul (n q e : ℕ) :
    ordD n q * outD n q e ≤
      q ^ (n * (n - 1) + n + (n - 1) * (n - 1 + 1)) * (e * (if n = 4 then 6 else 2)) := by
  unfold ordD outD
  rw [mul_assoc (Nat.gcd _ _)]
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numD_le n q))

/-- `ordTwistedD n q * outTwistedD n q e ≤ q ^ (n (n - 1) + (n + 1) + (n - 1) n) * (e * 2)` for
`q ≥ 2`. -/
theorem ordTwistedD_mul_outTwistedD_le_pow_mul {q : ℕ} (hq : 2 ≤ q) (n e : ℕ) :
    ordTwistedD n q * outTwistedD n q e ≤
      q ^ (n * (n - 1) + (n + 1) + (n - 1) * (n - 1 + 1)) * (e * 2) := by
  unfold ordTwistedD outTwistedD
  rw [mul_assoc (Nat.gcd _ _)]
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numTwistedD_le hq n))

/-- `ordE6 q * outE6 q e ≤ q ^ 78 * (2 e)`. -/
theorem ordE6_mul_outE6_le_pow_mul (q e : ℕ) : ordE6 q * outE6 q e ≤ q ^ 78 * (2 * e) := by
  unfold ordE6 outE6
  rw [show 2 * Nat.gcd 3 (q - 1) * e = Nat.gcd 3 (q - 1) * (2 * e) by ring]
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numE6_le q))

/-- `ordTwistedE6 q * outTwistedE6 q e ≤ q ^ 80 * (2 e)` for `q ≥ 2`. -/
theorem ordTwistedE6_mul_outTwistedE6_le_pow_mul {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    ordTwistedE6 q * outTwistedE6 q e ≤ q ^ 80 * (2 * e) := by
  unfold ordTwistedE6 outTwistedE6
  rw [show 2 * Nat.gcd 3 (q + 1) * e = Nat.gcd 3 (q + 1) * (2 * e) by ring]
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numTwistedE6_le hq))

/-- `ordE7 q * outE7 q e ≤ q ^ 133 * e`. -/
theorem ordE7_mul_outE7_le_pow_mul (q e : ℕ) : ordE7 q * outE7 q e ≤ q ^ 133 * e := by
  unfold ordE7 outE7
  exact (div_mul_mul_le _ _ _).trans (Nat.mul_le_mul_right _ (numE7_le q))

end ShortestVectorLIP.Degree
