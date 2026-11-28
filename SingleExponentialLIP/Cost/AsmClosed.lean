import SingleExponentialLIP.Cost.AsmBounds7
import SingleExponentialLIP.Cost.Step4Closed
import SingleExponentialLIP.Cost.PolyB.LogLog

/-!
# Lemma 18: the uniform bounds of the assembly and its running time in closed form

`Cost/AsmBounds7.lean` bounds the running time of the assembly code of Lemma 18 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (§5.2) at the instances
that occur by `asmTimeBound BS.c n (asmStepBound B BP BL BF BN B1 B2 BM)`, relative to the phase
hypotheses `AsmPhaseTimeLe Φ w G G' B BP … BM` at the uniform bounds
`B = asmBd cS BS.c n (asmRootHt SO.c n n' b₀)` (`asmTimeLe_of_phases`). This file puts the uniform
bounds and the time bound in single-exponential form `2^{E (n + n' + c + 1)} (b₀ + 1)^E`.

## The heights (the paper's bit-cost paragraph of Lemma 18)

The paper bounds the label heights along the recursion by `B_{j+1} + 1 ≤ (2 w_j)^{O(1)} (B_j + 1)`
and their product along a path by `2^{O(log² (2w))}`. Here the one-level bound `asmStepHt c n h`
(`Cost/AsmBounds3.lean`) is built from `h` by sums, products by constants, maxima and composition,
so it is monotone and subhomogeneous (`AsmSubHom`) and therefore **linear** in `h`:
`asmStepHt c n h + 1 ≤ (asmStepHt c n 1 + 1) (h + 1)` (`asmStepHt_add_one_le`). Along the
`⌊log₂ n²⌋` levels (`asmDepth`, `succ_le_asmDepth`) this gives
`asmLvlHt c n h₀ ⌊log₂ n²⌋ + 1 ≤ (asmStepHt c n 1 + 1)^{⌊log₂ n²⌋} (h₀ + 1)`, a factor
`n^{O(log n)} = 2^{O(log² n)}`, which the classes `ExpLogLogB`, `LogLogB` of
`Cost/PolyB/LogLog.lean` (on the size `2^n`) put below `2^{A (n + 1)}` (`asmLvlHt_depth_add_one_le`,
`asmLvlExp c`). The multiplier is polynomial in the ambient dimension `n` rather than in the label
dimension `w_j` of the paper (the label data are vectors of `ℚⁿ`); since `w_j ≤ n` this changes
`2^{O(log² w)}` into `2^{O(log² n)}`, still `2^{O(n)}`.

## Main results

* **`asmRootHt_add_one_le`**: `asmRootHt c n n' b₀ + 1 ≤ 2^{R (n + n' + c + 1)} (b₀ + 1)^R` for the
  absolute exponent `R = asmRootExp` (the shell data, the label coset, the pair cosets and the
  answers of the root, `asmAnsHt_add_one_le`).
* **`asmLvlHt_depth_add_one_le`**:
  `asmLvlHt c n h₀ (asmDepth n) + 1 ≤ 2^{asmLvlExp c (n + 1)} (h₀ + 1)`.
* The uniform parameters of `asmBd cS cR n h₀`: `asmBd_W` (`= n`), `asmBd_A_le` (`≤ 2^{n+1}`),
  `asmBd_K_le` (`≤ 4 n + 2`), `asmBd_NG_le` (`≤ 2^{(cS + 3)(n + 1)}`), `asmBd_NR` (`= 2^{cR n}`),
  `asmBd_H_add_one_le` (`H + 1 ≤ 2^{asmLvlExp cS (n + 1)} (h₀ + 1)`; at the root height of the final
  theorem `asmBd_H_add_one_le_root`: `≤ 2^{(asmLvlExp cS + R)(n + n' + c + 1)} (b₀ + 1)^R`),
  `asmBd_CD` (`= n + 1`), `asmBd_CG_le` (`≤ 2^{2n+3}`); all together in the size `asmBdSize`
  (`2^{n + n' + W + CD} (A + K + NG + NR + H + CG + b₀ + 1)`, ranks in the exponent, counts and
  heights as factors), **`asmBdSize_add_one_le`**, and the adapter
  **`le_closedForm_of_le_asmBdSize`** (a bound polynomial in `asmBdSize` is single-exponential).
* **`WordRAM.AsmBounds.asmTimeBound_le_closedForm`**: the time bound of the assembly is linear in
  the phase bounds, `asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP … BM) ≤
  2^{E (n + n' + c' + 1)} (b₀ + 1)^E (1 + BP + BL + BF + BN + B1 + B2 + BM)` with the explicit
  `E = asmTimeExp c cR = c + cR + 22` (`2 BS.c + 22` in `asmTimeLe_of_phases`); and
  **`asmTimeBound_le_of_le`**: for phase bounds at most `2^{E' (n + n' + c' + 1)} (b₀ + 1)^{E'}`, at
  most `2^{(E + E' + 3)(n + n' + c' + 1)} (b₀ + 1)^{E + E' + 3}`.

## Findings

No growth beyond what the paper allows: the only non-polynomial factors are `2^{O(n)}` (the
transversal of Lemma 16, `NR = 2^{cR n}`, the `blockA n = 2 (2^n − 1)` points per side, the node
count `2^{(c + 2) n} (blockA n)²` of `asmTimeBound`) and the height factor `2^{O(log² n)}`; the
time bound is linear in the seven phase bounds, with a coefficient `2^{(c + cR + 6) n + 16}`.
-/

namespace SingleExponentialLIP.AsmBounds

open WordRAM.AsmBounds

/-! ### The single-exponential form -/

/-- The form `2^{K t} (b + 1)^K` grows with the exponents. -/
theorem asmClosed_le {K₁ K₂ K t b : ℕ} (h₁ : K₁ ≤ K) (h₂ : K₂ ≤ K) :
    2 ^ (K₁ * t) * (b + 1) ^ K₂ ≤ 2 ^ (K * t) * (b + 1) ^ K :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right t h₁))
    (Nat.pow_le_pow_right (Nat.succ_pos b) h₂)

/-- A constant is at most `2^{A t}` for `t ≥ 1`. -/
theorem asmClosed_const_le {A t : ℕ} (ht : 1 ≤ t) : A ≤ 2 ^ (A * t) :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ ht))

/-! ### Monotone subhomogeneous bounds -/

/-- **A monotone subhomogeneous bound**: `F` is monotone and `F ((k + 1) x) ≤ (k + 1) F x`. The
one-level height bounds of the assembly are of this kind (they are built from their argument by
sums, products by constants, maxima and composition), hence linear in their argument with the factor
`F 1 + 1` (`AsmSubHom.add_one_le`). -/
def AsmSubHom (F : ℕ → ℕ) : Prop :=
  Monotone F ∧ ∀ k x, F ((k + 1) * x) ≤ (k + 1) * F x

namespace AsmSubHom

variable {F G : ℕ → ℕ}

/-- The argument itself. -/
theorem arg : AsmSubHom fun x => x :=
  ⟨fun _ _ h => h, fun _ _ => le_rfl⟩

/-- Constants. -/
theorem const (c : ℕ) : AsmSubHom fun _ => c :=
  ⟨fun _ _ _ => le_rfl, fun k _ => Nat.le_mul_of_pos_left c (Nat.succ_pos k)⟩

/-- Sums. -/
theorem add (hF : AsmSubHom F) (hG : AsmSubHom G) : AsmSubHom fun x => F x + G x :=
  ⟨fun _ _ h => Nat.add_le_add (hF.1 h) (hG.1 h), fun k x => by
    rw [Nat.mul_add]
    exact Nat.add_le_add (hF.2 k x) (hG.2 k x)⟩

/-- Products by constants. -/
theorem cmul (c : ℕ) (hF : AsmSubHom F) : AsmSubHom fun x => c * F x :=
  ⟨fun _ _ h => Nat.mul_le_mul_left c (hF.1 h), fun k x =>
    (Nat.mul_le_mul_left c (hF.2 k x)).trans (by rw [Nat.mul_left_comm])⟩

/-- Maxima. -/
theorem maxf (hF : AsmSubHom F) (hG : AsmSubHom G) : AsmSubHom fun x => max (F x) (G x) :=
  ⟨fun _ _ h => max_le_max (hF.1 h) (hG.1 h), fun k x =>
    max_le ((hF.2 k x).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      ((hG.2 k x).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))⟩

/-- Composition. -/
theorem comp (hF : AsmSubHom F) (hG : AsmSubHom G) : AsmSubHom fun x => F (G x) :=
  ⟨fun _ _ h => hF.1 (hG.1 h), fun k x => (hF.1 (hG.2 k x)).trans (hF.2 k (G x))⟩

/-- A monotone subhomogeneous bound is at most `(x + 1) F 1`. -/
theorem le_succ_mul (hF : AsmSubHom F) (x : ℕ) : F x ≤ (x + 1) * F 1 :=
  calc F x ≤ F ((x + 1) * 1) := hF.1 (by omega)
    _ ≤ (x + 1) * F 1 := hF.2 x 1

/-- **A monotone subhomogeneous bound is linear**: `F x + 1 ≤ (F 1 + 1) (x + 1)`. -/
theorem add_one_le (hF : AsmSubHom F) (x : ℕ) : F x + 1 ≤ (F 1 + 1) * (x + 1) := by
  have h := hF.le_succ_mul x
  have e : (F 1 + 1) * (x + 1) = (x + 1) * F 1 + (x + 1) := by ring
  omega

end AsmSubHom

/-! ### One level of the heights -/

section OneLevel

variable (c n : ℕ)

/-- `asmQHt` is monotone and subhomogeneous. -/
theorem asmSubHom_asmQHt : AsmSubHom fun h => asmQHt n h :=
  AsmSubHom.cmul (3 * (n * n)) (AsmSubHom.add AsmSubHom.arg (AsmSubHom.const 1))

/-- `asmSHt` is monotone and subhomogeneous. -/
theorem asmSubHom_asmSHt : AsmSubHom fun h => asmSHt c n h :=
  AsmSubHom.cmul (c * (n + 1) ^ c) (AsmSubHom.add (asmSubHom_asmQHt n) (AsmSubHom.const 1))

/-- `asmW1Ht` is monotone and subhomogeneous. -/
theorem asmSubHom_asmW1Ht : AsmSubHom fun h => asmW1Ht c n h :=
  AsmSubHom.add (AsmSubHom.cmul n (AsmSubHom.add (AsmSubHom.add (asmSubHom_asmSHt c n)
    AsmSubHom.arg) (AsmSubHom.const 1))) (AsmSubHom.const 2)

/-- `asmH1` is monotone and subhomogeneous. -/
theorem asmSubHom_asmH1 : AsmSubHom fun h => asmH1 c n h :=
  AsmSubHom.maxf AsmSubHom.arg (asmSubHom_asmW1Ht c n)

/-- `asmBHt` is monotone and subhomogeneous. -/
theorem asmSubHom_asmBHt : AsmSubHom fun h => asmBHt c n h :=
  AsmSubHom.cmul (633 * (n * n) ^ 10) (AsmSubHom.add (AsmSubHom.maxf (asmSubHom_asmH1 c n)
    (AsmSubHom.cmul (102 * (n * n) ^ 6) (AsmSubHom.add (asmSubHom_asmH1 c n) (AsmSubHom.const 1))))
    (AsmSubHom.const 1))

/-- `asmCoordHt d` is monotone and subhomogeneous. -/
theorem asmSubHom_asmCoordHt (d : ℕ) : AsmSubHom fun b => asmCoordHt d b :=
  AsmSubHom.add (AsmSubHom.cmul (d + 2) (AsmSubHom.add (AsmSubHom.add (AsmSubHom.const (d + 2))
    (AsmSubHom.cmul (d + 2) AsmSubHom.arg)) (AsmSubHom.const 2))) (AsmSubHom.const 3)

/-- The core `n² (3 h + 1) + 2` of `asmGrpHt` is monotone and subhomogeneous. -/
theorem asmSubHom_grpCore : AsmSubHom fun h => n * n * (3 * h + 1) + 2 :=
  AsmSubHom.add (AsmSubHom.cmul (n * n) (AsmSubHom.add (AsmSubHom.cmul 3 AsmSubHom.arg)
    (AsmSubHom.const 1))) (AsmSubHom.const 2)

/-- `asmGrpHt d n` is monotone and subhomogeneous. -/
theorem asmSubHom_asmGrpHt (d : ℕ) : AsmSubHom fun h => asmGrpHt d n h :=
  AsmSubHom.add (AsmSubHom.add (AsmSubHom.add (AsmSubHom.add (AsmSubHom.const (d * d))
    (AsmSubHom.cmul d (asmSubHom_grpCore n))) (AsmSubHom.cmul d (AsmSubHom.cmul (d * d)
    (asmSubHom_grpCore n)))) (asmSubHom_grpCore n)) (AsmSubHom.const 2)

/-- `asmRelHt n` is monotone and subhomogeneous. -/
theorem asmSubHom_asmRelHt : AsmSubHom fun h => asmRelHt n h :=
  AsmSubHom.add (AsmSubHom.cmul n (AsmSubHom.add (AsmSubHom.add (asmSubHom_asmCoordHt n)
    (AsmSubHom.add (AsmSubHom.cmul n (AsmSubHom.add (AsmSubHom.add (asmSubHom_asmGrpHt n n)
    AsmSubHom.arg) (AsmSubHom.const 1))) (AsmSubHom.const 2))) (AsmSubHom.const 1)))
    (AsmSubHom.const 2)

/-- `asmLabHt` is monotone and subhomogeneous. -/
theorem asmSubHom_asmLabHt : AsmSubHom fun h => asmLabHt c n h :=
  AsmSubHom.cmul (32 * (n * n) ^ 4) (AsmSubHom.add (AsmSubHom.maxf (asmSubHom_asmRelHt n)
    (asmSubHom_asmBHt c n)) (AsmSubHom.const 1))

/-- **The one-level height bound is monotone and subhomogeneous.** -/
theorem asmSubHom_asmStepHt : AsmSubHom fun h => asmStepHt c n h :=
  AsmSubHom.maxf (asmSubHom_asmLabHt c n)
    (AsmSubHom.comp (asmSubHom_asmGrpHt n n) (asmSubHom_asmBHt c n))

end OneLevel

/-- **One level of the heights is linear** (the paper's `B_{j+1} + 1 ≤ (2 w_j)^{O(1)} (B_j + 1)`):
`asmStepHt c n h + 1 ≤ (asmStepHt c n 1 + 1) (h + 1)`. -/
theorem asmStepHt_add_one_le (c n h : ℕ) :
    asmStepHt c n h + 1 ≤ (asmStepHt c n 1 + 1) * (h + 1) :=
  (asmSubHom_asmStepHt c n).add_one_le h

/-- **The heights along the recursion**:
`asmLvlHt c n h₀ j + 1 ≤ (asmStepHt c n 1 + 1)^j (h₀ + 1)`. -/
theorem asmLvlHt_add_one_le (c n h₀ : ℕ) :
    ∀ j : ℕ, asmLvlHt c n h₀ j + 1 ≤ (asmStepHt c n 1 + 1) ^ j * (h₀ + 1)
  | 0 => by
    show h₀ + 1 ≤ (asmStepHt c n 1 + 1) ^ 0 * (h₀ + 1)
    rw [pow_zero, one_mul]
  | j + 1 => by
    have ih := asmLvlHt_add_one_le c n h₀ j
    show asmStepHt c n (asmLvlHt c n h₀ j) + 1 ≤ (asmStepHt c n 1 + 1) ^ (j + 1) * (h₀ + 1)
    calc asmStepHt c n (asmLvlHt c n h₀ j) + 1 ≤
          (asmStepHt c n 1 + 1) * (asmLvlHt c n h₀ j + 1) := asmStepHt_add_one_le c n _
      _ ≤ (asmStepHt c n 1 + 1) * ((asmStepHt c n 1 + 1) ^ j * (h₀ + 1)) :=
          Nat.mul_le_mul_left _ ih
      _ = (asmStepHt c n 1 + 1) ^ (j + 1) * (h₀ + 1) := by ring

/-! ### The depth: `n^{O(log n)} ≤ 2^{O(n)}` -/

/-- The one-level factor `asmStepHt c N 1` is `ExpLogLogB` for an `ExpLogLogB` dimension `N` (a
polynomial in `N`). -/
theorem asmStepHt_one_expLogLogB {α : Type*} {sz : SizeFun α} {N : α → ℕ} (c : ℕ)
    (hN : ExpLogLogB sz N) : ExpLogLogB sz (fun x => asmStepHt c (N x) 1) := by
  unfold asmStepHt asmLabHt asmRelHt asmActHt asmCoordHt asmGrpHt asmBHt asmH1 asmW1Ht asmSHt
    asmQHt
  fun_prop

/-- The exponent `(⌊log₂ (asmStepHt c N 1 + 1)⌋ + 1) ⌊log₂ N²⌋` of the height factor along a path is
`LogLogB` (polylogarithmic) for an `ExpLogLogB` dimension `N`. -/
theorem asmStepHt_depth_logLogB {α : Type*} {sz : SizeFun α} {N : α → ℕ} (c : ℕ)
    (hN : ExpLogLogB sz N) :
    LogLogB sz (fun x => (Nat.log 2 (asmStepHt c (N x) 1 + 1) + 1) * Nat.log 2 (N x * N x)) := by
  have := asmStepHt_one_expLogLogB c hN
  fun_prop

/-- **The height factor along a path is single-exponential**: the factor `asmStepHt c n 1 + 1` of
one level is polynomial in `n` and the depth `⌊log₂ n²⌋` is logarithmic, so
`(asmStepHt c n 1 + 1)^{⌊log₂ n²⌋} = 2^{O(log² n)} ≤ 2^{A (n + 1)}` (the classes `ExpLogLogB` and
`LogLogB` on the size `2^n`: the logarithm of the factor and the depth are polylogarithmic in `n`,
so is their product, and every power of a polylogarithm is `O(n)`). -/
theorem asmStepHt_pow_depth_le_closed (c : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, (asmStepHt c n 1 + 1) ^ asmDepth n ≤ 2 ^ (A * (n + 1)) := by
  have hn : LogB (fun n : ℕ => 2 ^ n) (fun n => n) := LogB.of_two_pow_le fun _ => le_rfl
  obtain ⟨A, hA⟩ := (asmStepHt_depth_logLogB c hn.expLogLogB).logB
  refine ⟨A, fun n => ?_⟩
  have h1 := hA n
  simp only [Nat.log_pow (show 1 < 2 by norm_num)] at h1
  calc (asmStepHt c n 1 + 1) ^ asmDepth n ≤
        2 ^ ((Nat.log 2 (asmStepHt c n 1 + 1) + 1) * asmDepth n) := polyB_pow_le_two_pow _ _
    _ ≤ 2 ^ (A * (n + 1)) := Nat.pow_le_pow_right (by norm_num) h1

/-- The exponent of the height factor along a path (`asmStepHt_pow_depth_le_closed`). -/
noncomputable def asmLvlExp (c : ℕ) : ℕ :=
  (asmStepHt_pow_depth_le_closed c).choose

/-- `(asmStepHt c n 1 + 1)^{⌊log₂ n²⌋} ≤ 2^{asmLvlExp c (n + 1)}`. -/
theorem asmStepHt_pow_depth_le (c n : ℕ) :
    (asmStepHt c n 1 + 1) ^ asmDepth n ≤ 2 ^ (asmLvlExp c * (n + 1)) :=
  (asmStepHt_pow_depth_le_closed c).choose_spec n

/-- **The height bound of the assembly in single-exponential form**:
`asmLvlHt c n h₀ ⌊log₂ n²⌋ + 1 ≤ 2^{asmLvlExp c (n + 1)} (h₀ + 1)` (`n^{O(log n)}` times the root
height). -/
theorem asmLvlHt_depth_add_one_le (c n h₀ : ℕ) :
    asmLvlHt c n h₀ (asmDepth n) + 1 ≤ 2 ^ (asmLvlExp c * (n + 1)) * (h₀ + 1) :=
  (asmLvlHt_add_one_le c n h₀ (asmDepth n)).trans
    (Nat.mul_le_mul_right _ (asmStepHt_pow_depth_le c n))

/-! ### The root height -/

/-- `asmAnsHt n n' (blockA n) (shellHt c n n' b₀)` as a function of the height
`U = lipCallHt c n n' b₀` of the lattice calls (`asmAnsHt_eq_asmAnsHtOf`). -/
def asmAnsHtOf (c n n' U : ℕ) : ℕ :=
  asmAnsHt n n' (blockA n) (2 ^ 54 * ShellStepBounds.shellT c n n' ^ 82 * (U + 1))

/-- `asmAnsHt` at the root through `asmAnsHtOf`. -/
theorem asmAnsHt_eq_asmAnsHtOf (c n n' b₀ : ℕ) :
    asmAnsHt n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) =
      asmAnsHtOf c n n' (lipCallHt c n n' b₀) :=
  rfl

/-- `asmAnsHtOf` is polynomial for logarithmic `c`, `n`, `n'` and polynomial `U`. -/
theorem asmAnsHtOf_polyB {α : Type*} {sz : SizeFun α} {c n n' U : α → ℕ} (hc : LogB sz c)
    (hn : LogB sz n) (hn' : LogB sz n') (hU : PolyB sz U) :
    PolyB sz (fun x => asmAnsHtOf (c x) (n x) (n' x) (U x)) := by
  unfold asmAnsHtOf asmAnsHt asmSpanHt answerGenHt answerFormHt cramerExp ShellStepBounds.shellT
    blockA
  fun_prop

/-- **The answers of the root in single-exponential form**: there is an absolute `K` with
`asmAnsHt n n' (blockA n) (shellHt c n n' b₀) + 1 ≤ 2^{K (n + n' + c + 1)} (b₀ + 1)^K`. -/
theorem asmAnsHt_add_one_le_closed :
    ∃ K : ℕ, ∀ c n n' b₀ : ℕ,
      asmAnsHt n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) + 1 ≤
        2 ^ (K * (n + n' + c + 1)) * (b₀ + 1) ^ K := by
  obtain ⟨hc, hn, hn', hU⟩ := WordRAM.Step4Bounds.heightSize_classes
  obtain ⟨A, e, h⟩ := asmAnsHtOf_polyB hc hn hn' hU
  refine ⟨A + 40 + 2001 * e, fun c n n' b₀ => ?_⟩
  have hU1 := lipCallHt_add_one_le c n n' b₀
  have h1 : asmAnsHt n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) ≤
      A * (2 ^ (c + n + n') * (lipCallHt c n n' b₀ + 1) + 1) ^ e := by
    rw [asmAnsHt_eq_asmAnsHtOf]
    exact h (c, n, n', lipCallHt c n n' b₀)
  have hs : n + n' + c + 1 = c + n + n' + 1 := by omega
  rw [hs] at hU1 ⊢
  have h2 := WordRAM.ShellStepBounds.filterHtClosed_arith (A := A) (e := e) hU1
  omega

/-- The absolute exponent of `asmAnsHt_add_one_le_closed`. -/
noncomputable def asmAnsHtExp : ℕ :=
  asmAnsHt_add_one_le_closed.choose

/-- `asmAnsHt n n' (blockA n) (shellHt c n n' b₀) + 1 ≤ 2^{asmAnsHtExp (n + n' + c + 1)}
(b₀ + 1)^{asmAnsHtExp}`. -/
theorem asmAnsHt_add_one_le (c n n' b₀ : ℕ) :
    asmAnsHt n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀) + 1 ≤
      2 ^ (asmAnsHtExp * (n + n' + c + 1)) * (b₀ + 1) ^ asmAnsHtExp :=
  asmAnsHt_add_one_le_closed.choose_spec c n n' b₀

/-- The absolute exponent of the root height: `2300 + filterHtExp + pairHtExp + asmAnsHtExp`. -/
noncomputable def asmRootExp : ℕ :=
  2300 + WordRAM.ShellStepBounds.filterHtExp + WordRAM.Step4Bounds.pairHtExp + asmAnsHtExp

/-- **The root height of the recursion in single-exponential form**:
`asmRootHt c n n' b₀ + 1 ≤ 2^{asmRootExp (n + n' + c + 1)} (b₀ + 1)^{asmRootExp}`. -/
theorem asmRootHt_add_one_le (c n n' b₀ : ℕ) :
    asmRootHt c n n' b₀ + 1 ≤ 2 ^ (asmRootExp * (n + n' + c + 1)) * (b₀ + 1) ^ asmRootExp := by
  have h1 := ShellStepBounds.shellHt_add_one_le c n n' b₀
  have h2 := WordRAM.ShellStepBounds.filterHt_add_one_le c n n' b₀
  have h3 := WordRAM.Step4Bounds.pairHt_add_one_le c n n' b₀
  have h4 := asmAnsHt_add_one_le c n n' b₀
  have m1 : 2 ^ (2300 * (n + n' + c + 1)) * (b₀ + 1) ≤
      2 ^ (asmRootExp * (n + n' + c + 1)) * (b₀ + 1) ^ asmRootExp := by
    have := asmClosed_le (K₁ := 2300) (K₂ := 1) (K := asmRootExp) (t := n + n' + c + 1) (b := b₀)
      (by unfold asmRootExp; omega) (by unfold asmRootExp; omega)
    rwa [pow_one] at this
  have m2 := asmClosed_le (K₁ := WordRAM.ShellStepBounds.filterHtExp)
    (K₂ := WordRAM.ShellStepBounds.filterHtExp) (K := asmRootExp) (t := n + n' + c + 1) (b := b₀)
    (by unfold asmRootExp; omega) (by unfold asmRootExp; omega)
  have m3 := asmClosed_le (K₁ := WordRAM.Step4Bounds.pairHtExp)
    (K₂ := WordRAM.Step4Bounds.pairHtExp) (K := asmRootExp) (t := n + n' + c + 1) (b := b₀)
    (by unfold asmRootExp; omega) (by unfold asmRootExp; omega)
  have m4 := asmClosed_le (K₁ := asmAnsHtExp) (K₂ := asmAnsHtExp) (K := asmRootExp)
    (t := n + n' + c + 1) (b := b₀) (by unfold asmRootExp; omega) (by unfold asmRootExp; omega)
  unfold asmRootHt
  omega

/-! ### The uniform parameters -/

/-- `blockA n ≤ 2^{n + 1}`. -/
theorem asmClosed_blockA_le (n : ℕ) : blockA n ≤ 2 ^ (n + 1) := by
  unfold blockA
  rw [pow_succ]
  omega

/-- The depth bound is at most `2 n`. -/
theorem asmDepth_le (n : ℕ) : asmDepth n ≤ 2 * n := by
  have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h2 : n * n ≤ 2 ^ (2 * n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul h1 h1
  calc asmDepth n = Nat.log 2 (n * n) := rfl
    _ ≤ Nat.log 2 (2 ^ (2 * n)) := Nat.log_mono_right h2
    _ = 2 * n := Nat.log_pow (by norm_num) _

/-- The label dimensions: `W = n`. -/
theorem asmBd_W (cS cR n h₀ : ℕ) : (asmBd cS cR n h₀).W = n :=
  rfl

/-- The labels and points: `A = blockA n ≤ 2^{n + 1}`. -/
theorem asmBd_A_le (cS cR n h₀ : ℕ) : (asmBd cS cR n h₀).A ≤ 2 ^ (n + 1) :=
  asmClosed_blockA_le n

/-- The pending maps: `K = 2 ⌊log₂ n²⌋ + 2 ≤ 4 n + 2`. -/
theorem asmBd_K_le (cS cR n h₀ : ℕ) : (asmBd cS cR n h₀).K ≤ 4 * n + 2 := by
  have := asmDepth_le n
  show 2 * asmDepth n + 2 ≤ 4 * n + 2
  omega

/-- The generators: `NG = 2 n² + cS (n + 1)^{cS} ≤ 2^{(cS + 3)(n + 1)}`. -/
theorem asmBd_NG_le (cS cR n h₀ : ℕ) : (asmBd cS cR n h₀).NG ≤ 2 ^ ((cS + 3) * (n + 1)) := by
  show 2 * (n * n) + cS * (n + 1) ^ cS ≤ _
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hn1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hc : cS ≤ 2 ^ cS := Nat.lt_two_pow_self.le
  have e1 : cS * (n + 1) ^ cS ≤ 2 ^ ((cS + 2) * (n + 1)) := by
    calc cS * (n + 1) ^ cS ≤ 2 ^ cS * (2 ^ n) ^ cS :=
          Nat.mul_le_mul hc (Nat.pow_le_pow_left hn cS)
      _ = 2 ^ (cS * (n + 1)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ ((cS + 2) * (n + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have e2 : 2 * (n * n) ≤ 2 ^ ((cS + 2) * (n + 1)) := by
    calc 2 * (n * n) ≤ 2 * (2 ^ n * 2 ^ n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn1 hn1)
      _ = 2 ^ (2 * n + 1) := by
          rw [pow_succ, two_mul n, pow_add]
          ring
      _ ≤ 2 ^ ((cS + 2) * (n + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have : (cS + 2) * (n + 1) = cS * (n + 1) + 2 * n + 2 := by ring
          omega
  have e3 : 2 ^ ((cS + 3) * (n + 1)) = 2 ^ ((cS + 2) * (n + 1)) * 2 ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    ring
  have e4 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e3]
  calc 2 * (n * n) + cS * (n + 1) ^ cS ≤ 2 ^ ((cS + 2) * (n + 1)) * 2 := by omega
    _ ≤ 2 ^ ((cS + 2) * (n + 1)) * 2 ^ (n + 1) := Nat.mul_le_mul_left _ e4

/-- The transversals: `NR = 2^{cR n}`. -/
theorem asmBd_NR (cS cR n h₀ : ℕ) : (asmBd cS cR n h₀).NR = 2 ^ (cR * n) :=
  rfl

/-- The heights: `H + 1 ≤ 2^{asmLvlExp cS (n + 1)} (h₀ + 1)`. -/
theorem asmBd_H_add_one_le (cS cR n h₀ : ℕ) :
    (asmBd cS cR n h₀).H + 1 ≤ 2 ^ (asmLvlExp cS * (n + 1)) * (h₀ + 1) :=
  asmLvlHt_depth_add_one_le cS n h₀

/-- **The heights at the root height of the final theorem**:
`H + 1 ≤ 2^{(asmLvlExp cS + asmRootExp)(n + n' + c + 1)} (b₀ + 1)^{asmRootExp}`. -/
theorem asmBd_H_add_one_le_root (cS cR c n n' b₀ : ℕ) :
    (asmBd cS cR n (asmRootHt c n n' b₀)).H + 1 ≤
      2 ^ ((asmLvlExp cS + asmRootExp) * (n + n' + c + 1)) * (b₀ + 1) ^ asmRootExp := by
  calc (asmBd cS cR n (asmRootHt c n n' b₀)).H + 1 ≤
        2 ^ (asmLvlExp cS * (n + 1)) * (asmRootHt c n n' b₀ + 1) :=
        asmBd_H_add_one_le cS cR n _
    _ ≤ 2 ^ (asmLvlExp cS * (n + n' + c + 1)) *
          (2 ^ (asmRootExp * (n + n' + c + 1)) * (b₀ + 1) ^ asmRootExp) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
          (asmRootHt_add_one_le c n n' b₀)
    _ = 2 ^ ((asmLvlExp cS + asmRootExp) * (n + n' + c + 1)) * (b₀ + 1) ^ asmRootExp := by
        rw [← mul_assoc, ← pow_add, add_mul]

/-- The ranks of the cosets: `CD = n + 1`. -/
theorem asmBd_CD (cS cR n h₀ : ℕ) : (asmBd cS cR n h₀).CD = n + 1 :=
  rfl

/-- The generators of the cosets: `CG = (blockA n)² + 2 n² ≤ 2^{2n + 3}`. -/
theorem asmBd_CG_le (cS cR n h₀ : ℕ) : (asmBd cS cR n h₀).CG ≤ 2 ^ (2 * n + 3) := by
  show blockA n * blockA n + 2 * (n * n) ≤ _
  have hA := asmClosed_blockA_le n
  have hn1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have e1 : blockA n * blockA n ≤ 2 ^ (2 * n + 2) := by
    calc blockA n * blockA n ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul hA hA
      _ = 2 ^ (2 * n + 2) := by
          rw [← pow_add]
          congr 1
          ring
  have e2 : 2 * (n * n) ≤ 2 ^ (2 * n + 2) := by
    calc 2 * (n * n) ≤ 4 * (2 ^ n * 2 ^ n) := by
          have := Nat.mul_le_mul hn1 hn1
          omega
      _ = 2 ^ (2 * n + 2) := by
          rw [pow_add, two_mul, pow_add]
          ring
  have e3 : 2 ^ (2 * n + 3) = 2 ^ (2 * n + 2) * 2 := by rw [pow_succ]
  omega

/-- **The size of the data bounded by `B`** at the dimensions `n`, `n'` and the entry height `b₀`
(the size in which the phase bounds are polynomial):
`2^{n + n' + W + CD} (A + K + NG + NR + H + CG + b₀ + 1)`. The dimensions and ranks are in the
exponent, the counts and heights are factors. -/
def asmBdSize (n n' b₀ : ℕ) (B : AsmBd) : ℕ :=
  2 ^ (n + n' + B.W + B.CD) * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1)

/-- The exponent of `asmBdSize` at the uniform bounds of the final theorem. -/
noncomputable def asmSizeExp (cS cR : ℕ) : ℕ :=
  asmLvlExp cS + asmRootExp + cS + cR + 12

/-- **All uniform parameters in single-exponential form**: at the uniform bounds
`B = asmBd cS cR n (asmRootHt c n n' b₀)` of the final theorem,
`asmBdSize n n' b₀ B + 1 ≤ 2^{E (n + n' + c + 1)} (b₀ + 1)^E` with `E = asmSizeExp cS cR`. -/
theorem asmBdSize_add_one_le (cS cR c n n' b₀ : ℕ) :
    asmBdSize n n' b₀ (asmBd cS cR n (asmRootHt c n n' b₀)) + 1 ≤
      2 ^ (asmSizeExp cS cR * (n + n' + c + 1)) * (b₀ + 1) ^ asmSizeExp cS cR := by
  have hA := asmBd_A_le cS cR n (asmRootHt c n n' b₀)
  have hK := asmBd_K_le cS cR n (asmRootHt c n n' b₀)
  have hNG := asmBd_NG_le cS cR n (asmRootHt c n n' b₀)
  have hH := asmBd_H_add_one_le_root cS cR c n n' b₀
  have hCG := asmBd_CG_le cS cR n (asmRootHt c n n' b₀)
  have hR1 : 1 ≤ asmRootExp := by unfold asmRootExp; omega
  unfold asmBdSize asmSizeExp
  rw [asmBd_W, asmBd_CD, asmBd_NR]
  generalize asmBd cS cR n (asmRootHt c n n' b₀) = B at hA hK hNG hH hCG ⊢
  generalize asmLvlExp cS = L at hH ⊢
  generalize asmRootExp = R at hH hR1 ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = n + n' + c + 1 := ⟨_, rfl⟩
  rw [← ht] at hH ⊢
  obtain ⟨M, hM⟩ : ∃ M, M = L + R + cS + cR + 3 := ⟨_, rfl⟩
  have hb : 0 < (b₀ + 1) ^ R := Nat.pow_pos (Nat.succ_pos b₀)
  -- every parameter is at most `X = 2^{M t} (b₀ + 1)^R`
  have hX : ∀ {a : ℕ}, a ≤ M * t → 2 ^ a ≤ 2 ^ (M * t) * (b₀ + 1) ^ R := fun h =>
    (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.le_mul_of_pos_right _ hb)
  have hMt : ∀ k, k ≤ M → k * t ≤ M * t := fun k hk => Nat.mul_le_mul_right t hk
  have e1 : B.A ≤ 2 ^ (M * t) * (b₀ + 1) ^ R :=
    hA.trans (hX (by have := hMt 1 (by omega); omega))
  have e2 : B.K ≤ 2 ^ (M * t) * (b₀ + 1) ^ R := by
    have h4 : 4 * n + 2 ≤ 2 ^ (n + 2) := by
      have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      rw [pow_add]
      omega
    exact hK.trans (h4.trans (hX (by have := hMt 2 (by omega); omega)))
  have e3 : B.NG ≤ 2 ^ (M * t) * (b₀ + 1) ^ R := by
    refine hNG.trans (hX ?_)
    have h1 := hMt (cS + 3) (by omega)
    have h2 : (cS + 3) * (n + 1) ≤ (cS + 3) * t := Nat.mul_le_mul_left _ (by omega)
    omega
  have e4 : 2 ^ (cR * n) ≤ 2 ^ (M * t) * (b₀ + 1) ^ R := by
    refine hX ?_
    have h1 := hMt cR (by omega)
    have h2 : cR * n ≤ cR * t := Nat.mul_le_mul_left _ (by omega)
    omega
  have e5 : B.H + 1 ≤ 2 ^ (M * t) * (b₀ + 1) ^ R :=
    hH.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hMt _ (by omega))))
  have e6 : B.CG ≤ 2 ^ (M * t) * (b₀ + 1) ^ R :=
    hCG.trans (hX (by have := hMt 3 (by omega); omega))
  have e7 : b₀ + 1 ≤ 2 ^ (M * t) * (b₀ + 1) ^ R :=
    (Nat.le_self_pow (by omega) (b₀ + 1)).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hS : B.A + B.K + B.NG + 2 ^ (cR * n) + B.H + B.CG + b₀ + 1 ≤
      7 * (2 ^ (M * t) * (b₀ + 1) ^ R) := by
    omega
  have hE : 2 ^ (n + n' + n + (n + 1)) ≤ 2 ^ (3 * t) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : 8 ≤ 2 ^ (3 * t) :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 1 ≤ 2 ^ (3 * t) := Nat.one_le_two_pow
  have hXpos : 1 ≤ 2 ^ (M * t) * (b₀ + 1) ^ R := Nat.mul_pos (Nat.two_pow_pos _) hb
  calc 2 ^ (n + n' + n + (n + 1)) * (B.A + B.K + B.NG + 2 ^ (cR * n) + B.H + B.CG + b₀ + 1) + 1
      ≤ 2 ^ (3 * t) * (7 * (2 ^ (M * t) * (b₀ + 1) ^ R)) +
          2 ^ (3 * t) * (2 ^ (M * t) * (b₀ + 1) ^ R) := by
        have := Nat.mul_le_mul hE hS
        have := Nat.mul_le_mul hpos hXpos
        omega
    _ = 8 * (2 ^ (3 * t) * (2 ^ (M * t) * (b₀ + 1) ^ R)) := by ring
    _ ≤ 2 ^ (3 * t) * (2 ^ (3 * t) * (2 ^ (M * t) * (b₀ + 1) ^ R)) := Nat.mul_le_mul_right _ h8
    _ = 2 ^ ((M + 6) * t) * (b₀ + 1) ^ R := by
        rw [show (M + 6) * t = 3 * t + (3 * t + M * t) by ring, pow_add, pow_add]
        ring
    _ ≤ 2 ^ ((L + R + cS + cR + 12) * t) * (b₀ + 1) ^ (L + R + cS + cR + 12) :=
        asmClosed_le (by omega) (by omega)

/-- **A bound polynomial in `asmBdSize` is single-exponential**: if
`X ≤ A (asmBdSize n n' b₀ B + 1)^e` at the uniform bounds `B = asmBd cS cR n (asmRootHt c n n' b₀)`,
then `X ≤ 2^{E (n + n' + c + 1)} (b₀ + 1)^E` with `E = A + asmSizeExp cS cR · e`. -/
theorem le_closedForm_of_le_asmBdSize {X A e cS cR c n n' b₀ : ℕ}
    (hX : X ≤ A * (asmBdSize n n' b₀ (asmBd cS cR n (asmRootHt c n n' b₀)) + 1) ^ e) :
    X ≤ 2 ^ ((A + asmSizeExp cS cR * e) * (n + n' + c + 1)) *
      (b₀ + 1) ^ (A + asmSizeExp cS cR * e) := by
  set S := asmSizeExp cS cR with hS
  set t := n + n' + c + 1 with ht
  have ht1 : 1 ≤ t := by omega
  have h1 := asmBdSize_add_one_le cS cR c n n' b₀
  rw [← hS, ← ht] at h1
  calc X ≤ A * (asmBdSize n n' b₀ (asmBd cS cR n (asmRootHt c n n' b₀)) + 1) ^ e := hX
    _ ≤ 2 ^ (A * t) * (2 ^ (S * t) * (b₀ + 1) ^ S) ^ e :=
        Nat.mul_le_mul (asmClosed_const_le ht1) (Nat.pow_le_pow_left h1 e)
    _ = 2 ^ ((A + S * e) * t) * (b₀ + 1) ^ (S * e) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        ring
    _ ≤ 2 ^ ((A + S * e) * t) * (b₀ + 1) ^ (A + S * e) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

end SingleExponentialLIP.AsmBounds

namespace SingleExponentialLIP.WordRAM.AsmBounds

open Algorithm SingleExponentialLIP.AsmBounds

/-! ### The phase hypotheses and the running time -/

section Time

variable {n n' : ℕ} {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle}
  {HO : HermiteOracle}

/-- **`AsmPhaseTimeLe` is monotone in the seven phase bounds.** -/
theorem AsmPhaseTimeLe.mono {Φ : AsmCoW.Phases BS PF MO HO} {w : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {B : AsmBd}
    {BP BL BF BN B1 B2 BM BP' BL' BF' BN' B1' B2' BM' : ℕ}
    (h : AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM) (hP : BP ≤ BP') (hL : BL ≤ BL')
    (hF : BF ≤ BF') (hN : BN ≤ BN') (h1 : B1 ≤ B1') (h2 : B2 ≤ B2') (hM : BM ≤ BM') :
    AsmPhaseTimeLe Φ w G G' B BP' BL' BF' BN' B1' B2' BM' where
  pts T hT := (h.pts T hT).trans hP
  leaf T hT hw := (h.leaf T hT hw).trans hL
  frame T hT hw := (h.frame T hT hw).trans hF
  node fr t hfr ht := (h.node fr t hfr ht).trans hN
  first fr T' q hfr hT hq₁ hq₂ := (h.first fr T' q hfr hT hq₁ hq₂).trans h1
  second fr T' tbl hfr hT htbl := (h.second fr T' tbl hfr hT htbl).trans h2
  merge S cands hS hSv hc hcv := (h.merge S cands hS hSv hc hcv).trans hM

end Time

/-- **The bound of every transition of the assembly is linear in the phase bounds**:
`asmStepBound B BP … BM + 34 ≤ (994 + NR + 363 A²) (1 + BP + BL + BF + BN + B1 + B2 + BM)` (the
table loop runs over at most `A²` label pairs, each with a first call and the count of its points;
the transversal loop over at most `NR` elements). -/
theorem asmStepBound_add_le (B : AsmBd) (BP BL BF BN B1 B2 BM : ℕ) :
    asmStepBound B BP BL BF BN B1 B2 BM + 34 ≤
      (994 + B.NR + 363 * (B.A * B.A)) * (1 + BP + BL + BF + BN + B1 + B2 + BM) := by
  unfold asmStepBound startBd resumeBd nextBd advBd pairBd
  obtain ⟨a, ha⟩ : ∃ a, a = B.A * B.A := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 + BP + BL + BF + BN + B1 + B2 + BM := ⟨_, rfl⟩
  rw [← hY]
  have h1 : a * (B1 + BP + 60 + 60) + a ≤ 121 * (a * Y) := by
    have e : a * (B1 + BP + 60 + 60) + a = a * (B1 + BP + 121) := by ring
    rw [e]
    calc a * (B1 + BP + 121) ≤ a * (121 * Y) := Nat.mul_le_mul_left a (by omega)
      _ = 121 * (a * Y) := by ring
  have h2 : B.NR ≤ B.NR * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e : (994 + B.NR + 363 * a) * Y = 994 * Y + B.NR * Y + 363 * (a * Y) := by ring
  rw [e]
  omega

/-- **The running time of the assembly at the uniform bounds**, linear in the phase bounds:
`asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP … BM) ≤ 2^{(c + cR + 6) n + 16}
(1 + BP + BL + BF + BN + B1 + B2 + BM)` (`blockA n ≤ 2^{n+1}`, `NR = 2^{cR n}`). -/
theorem asmTimeBound_asmStepBound_le (c cS cR n h₀ BP BL BF BN B1 B2 BM : ℕ) :
    asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP BL BF BN B1 B2 BM) ≤
      2 ^ ((c + cR + 6) * n + 16) * (1 + BP + BL + BF + BN + B1 + B2 + BM) := by
  have hS := asmStepBound_add_le (asmBd cS cR n h₀) BP BL BF BN B1 B2 BM
  rw [asmBd_NR] at hS
  have hAeq : (asmBd cS cR n h₀).A = blockA n := rfl
  rw [hAeq] at hS
  have hA := asmClosed_blockA_le n
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 + BP + BL + BF + BN + B1 + B2 + BM := ⟨_, rfl⟩
  rw [← hY] at hS ⊢
  have hY1 : 1 ≤ Y := by omega
  generalize asmStepBound (asmBd cS cR n h₀) BP BL BF BN B1 B2 BM = S at hS ⊢
  have hA2 : blockA n * blockA n ≤ 2 ^ (2 * n) * 4 := by
    calc blockA n * blockA n ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul hA hA
      _ = 2 ^ (2 * n) * 4 := by
          rw [← pow_add, show n + 1 + (n + 1) = 2 * n + 2 by ring, pow_add]
          norm_num
  have hC : 994 + 2 ^ (cR * n) + 363 * (blockA n * blockA n) ≤ 2 ^ (cR * n + 2 * n + 12) := by
    have e1 : 2 ^ (cR * n + 2 * n + 12) = 2 ^ (cR * n) * 2 ^ (2 * n) * 4096 := by
      rw [pow_add, pow_add]
      norm_num
    have p4 : 2 ^ (2 * n) ≤ 2 ^ (cR * n) * 2 ^ (2 * n) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have p5 : 2 ^ (cR * n) ≤ 2 ^ (cR * n) * 2 ^ (2 * n) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have p1 : 1 ≤ 2 ^ (cR * n) := Nat.one_le_two_pow
    rw [e1]
    omega
  have hS' : S + 34 ≤ 2 ^ (cR * n + 2 * n + 12) * Y := hS.trans (Nat.mul_le_mul_right _ hC)
  have hsq : blockA n ^ 2 ≤ 2 ^ (2 * n + 2) := by
    rw [sq, pow_add]
    exact hA2
  have hmain : 2 * (2 ^ ((c + 2) * n) * blockA n ^ 2) * (S + 34) ≤
      2 ^ ((c + cR + 6) * n + 15) * Y := by
    calc 2 * (2 ^ ((c + 2) * n) * blockA n ^ 2) * (S + 34) ≤
          2 * (2 ^ ((c + 2) * n) * 2 ^ (2 * n + 2)) * (2 ^ (cR * n + 2 * n + 12) * Y) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hsq)) hS'
      _ = 2 ^ ((c + cR + 6) * n + 15) * Y := by
          rw [show (c + cR + 6) * n + 15 =
              1 + ((c + 2) * n + (2 * n + 2)) + (cR * n + 2 * n + 12) by ring,
            pow_add 2 (1 + ((c + 2) * n + (2 * n + 2))) (cR * n + 2 * n + 12),
            pow_add 2 1 ((c + 2) * n + (2 * n + 2)), pow_add 2 ((c + 2) * n) (2 * n + 2),
            pow_one]
          ring
  have hn50 : n + 50 ≤ 2 ^ ((c + cR + 6) * n + 15) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n * 64 ≤ 2 ^ ((c + cR + 6) * n + 15) := by
      have e : 2 ^ n * 64 = 2 ^ (n + 6) := by rw [pow_add]; norm_num
      rw [e]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have : n ≤ (c + cR + 6) * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    omega
  have hpos : 2 ^ ((c + cR + 6) * n + 15) ≤ 2 ^ ((c + cR + 6) * n + 15) * Y :=
    Nat.le_mul_of_pos_right _ hY1
  have e : 2 ^ ((c + cR + 6) * n + 16) * Y =
      2 ^ ((c + cR + 6) * n + 15) * Y + 2 ^ ((c + cR + 6) * n + 15) * Y := by
    rw [pow_succ]
    ring
  unfold asmTimeBound
  omega

/-- The exponent of the running time of the assembly: `asmTimeExp c cR = c + cR + 22` (with
`c = cR = BS.c` in `asmTimeLe_of_phases`). -/
def asmTimeExp (c cR : ℕ) : ℕ :=
  c + cR + 22

/-- **The running time of the assembly in single-exponential form, linear in the phase bounds**:
`asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP … BM) ≤
2^{E (n + n' + c' + 1)} (b₀ + 1)^E (1 + BP + BL + BF + BN + B1 + B2 + BM)` with
`E = asmTimeExp c cR`, for all `cS`, `h₀` (the heights do not enter `asmStepBound`) and all `n'`,
`c'`, `b₀`. -/
theorem asmTimeBound_le_closedForm (c cS cR c' n n' h₀ b₀ BP BL BF BN B1 B2 BM : ℕ) :
    asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP BL BF BN B1 B2 BM) ≤
      2 ^ (asmTimeExp c cR * (n + n' + c' + 1)) * (b₀ + 1) ^ asmTimeExp c cR *
        (1 + BP + BL + BF + BN + B1 + B2 + BM) := by
  refine (asmTimeBound_asmStepBound_le c cS cR n h₀ BP BL BF BN B1 B2 BM).trans
    (Nat.mul_le_mul_right _ ?_)
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  unfold asmTimeExp
  have e : (c + cR + 22) * (n + n' + c' + 1) =
      (c + cR + 6) * n + (16 * n + (c + cR + 22) * (n' + c' + 1)) := by ring
  have h2 : 16 ≤ (c + cR + 22) * (n' + c' + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  omega

/-- **The running time of the assembly at single-exponential phase bounds**: if each of the seven
phase bounds is at most `2^{E (n + n' + c' + 1)} (b₀ + 1)^E`, then
`asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP … BM) ≤
2^{(asmTimeExp c cR + E + 3)(n + n' + c' + 1)} (b₀ + 1)^{asmTimeExp c cR + E + 3}`. -/
theorem asmTimeBound_le_of_le {c cS cR c' n n' h₀ b₀ E BP BL BF BN B1 B2 BM : ℕ}
    (hP : BP ≤ 2 ^ (E * (n + n' + c' + 1)) * (b₀ + 1) ^ E)
    (hL : BL ≤ 2 ^ (E * (n + n' + c' + 1)) * (b₀ + 1) ^ E)
    (hF : BF ≤ 2 ^ (E * (n + n' + c' + 1)) * (b₀ + 1) ^ E)
    (hN : BN ≤ 2 ^ (E * (n + n' + c' + 1)) * (b₀ + 1) ^ E)
    (h1 : B1 ≤ 2 ^ (E * (n + n' + c' + 1)) * (b₀ + 1) ^ E)
    (h2 : B2 ≤ 2 ^ (E * (n + n' + c' + 1)) * (b₀ + 1) ^ E)
    (hM : BM ≤ 2 ^ (E * (n + n' + c' + 1)) * (b₀ + 1) ^ E) :
    asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP BL BF BN B1 B2 BM) ≤
      2 ^ ((asmTimeExp c cR + E + 3) * (n + n' + c' + 1)) *
        (b₀ + 1) ^ (asmTimeExp c cR + E + 3) := by
  have hT := asmTimeBound_le_closedForm c cS cR c' n n' h₀ b₀ BP BL BF BN B1 B2 BM
  generalize asmTimeExp c cR = T at hT ⊢
  generalize asmTimeBound c n (asmStepBound (asmBd cS cR n h₀) BP BL BF BN B1 B2 BM) = Z at hT ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = n + n' + c' + 1 := ⟨_, rfl⟩
  rw [← ht] at hT hP hL hF hN h1 h2 hM ⊢
  have hX1 : 1 ≤ 2 ^ (E * t) * (b₀ + 1) ^ E := Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.pow_pos (Nat.succ_pos _))
  have hY : 1 + BP + BL + BF + BN + B1 + B2 + BM ≤ 8 * (2 ^ (E * t) * (b₀ + 1) ^ E) := by omega
  have h8 : 8 ≤ 2 ^ (3 * t) :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc Z ≤ 2 ^ (T * t) * (b₀ + 1) ^ T * (1 + BP + BL + BF + BN + B1 + B2 + BM) := hT
    _ ≤ 2 ^ (T * t) * (b₀ + 1) ^ T * (8 * (2 ^ (E * t) * (b₀ + 1) ^ E)) :=
        Nat.mul_le_mul_left _ hY
    _ ≤ 2 ^ (T * t) * (b₀ + 1) ^ T * (2 ^ (3 * t) * (2 ^ (E * t) * (b₀ + 1) ^ E)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h8)
    _ = 2 ^ ((T + E + 3) * t) * (b₀ + 1) ^ (T + E) := by
        rw [show (T + E + 3) * t = T * t + 3 * t + E * t by ring, pow_add, pow_add, pow_add]
        ring
    _ ≤ 2 ^ ((T + E + 3) * t) * (b₀ + 1) ^ (T + E + 3) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

end SingleExponentialLIP.WordRAM.AsmBounds
