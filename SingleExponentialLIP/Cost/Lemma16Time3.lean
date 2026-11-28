import SingleExponentialLIP.Cost.Lemma16Time2
import SingleExponentialLIP.Cost.Lemma16TimePolyB
import SingleExponentialLIP.Cost.AsmClosed

/-!
# Lemma 16 on the word RAM: the instruction bound in closed form

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) claims the cost `2^{O(w)} poly(b)` for
dimension `w` and total input length `b`. This file puts the instruction bound of its word-RAM
code `Lemma16CodeW.time K SC (termCode MC) w Q S` (`WordRAM/Linear/Lemma16WCode.lean`), and of the
contract of the final theorem `h.bsCodeOfStep SC` (`WordRAM/Linear/Lemma16WFinal.lean`), in that
form, relative to the halving-step code `SC` (bounded by `BS` at the states that occur,
`StepTimeLe`, `Cost/Lemma16Time.lean`):

`time ≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e + (17 d + 2) BS`

for every Gram matrix `Q` and generators `S` (the hypothesis on `SC` is needed only under the
guard `bsGuard Q S`), with constants `A`, `e` depending only on the cited codes and the Jordan
constant (not on `SC`, `Q`, `S`, `BS`, the word size). When the guard fails, the bound is
polynomial in `d + |S| + matBits Q + gensBits S` (no `2^d`). No growth beyond the paper's claim
appears outside the step code: the dimension enters exponents only through the transversal
lengths `2^{cOf C · d}`, the degree `3^d` of the faithful action and the `3^d · 3^d` generators of
Lemma 10's subgroup.

## Main results

* `bsSz`, **`bsBound_polyB`**: the uniform bound `bsBound` of `Cost/Lemma16Time2.lean` is
  polynomial in `2^d (d + s + bq + gb + 1)` (through `Cost/Lemma16TimePolyB.lean`, Lemma 10's
  `l10Bound_polyB` and the generated lemmas of `Cost/PolyB/*.lean`); `guardBound_polyB`.
* **`time_le_closedForm`**, `time_le_of_not_guard_closedForm` (namespace `WordRAM.Lemma16Time`).
* For the cited results `h` (namespace `CitedResults`): `stepTimeLe_of_stateFacts` (the
  hypothesis on `SC` from a bound at the states meeting `StateFacts`), **`bsCodeOfStep_time_le`**
  (the closed form above), `bsCodeOfStep_time_le_mul` (`≤ A (2^d (…))^e (1 + BS)`),
  `bsCodeOfStep_time_le_of_not_guard` (no `BS`, no `2^d`), and **`bsCodeOfStep_frame_time_le`**:
  at the arguments of the frame of the assembly (`Q = T.labelGram G`, `S = T.gens` for a bounded
  instance `AsmTabB B T` and entries of `G` of height at most `b₀`),
  `≤ A (asmBdSize n n' b₀ B + 1)^e + (17 B.W + 2) BS`, the form of the phase bounds of
  `compactLatticeIsomorphismTheorem_of_phases_poly` (`FinalCompose2.lean`); helpers (namespace
  `WordRAM.Lemma16Time`) `gensBits_le_of_asmTabB`, `matBits_labelGram_le`, `frameSize_le`,
  `two_pow_W_le_asmBdSize`.
* Once the step code has a closed-form bound `A₀ (2^d (…))^{e₀}` at the states that occur:
  **`bsCodeOfStep_time_le_of_step`** (`≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e`, the
  paper's `2^{O(w)} poly(b)`) and **`bsCodeOfStep_frame_time_le_of_step`**
  (`≤ A (asmBdSize n n' b₀ B + 1)^e` at the frame's arguments).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16Time

open Algorithm Algorithm.BalancedSplitF Lemma16W PointFilterW.Heights

variable {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-! ### Growth of the uniform bound -/

/-- The size of the domain `(d, s, bq, gb)` of the uniform bound: `2^d (d + s + bq + gb + 1)`. -/
def bsSz (x : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 ^ x.1 * (x.1 + x.2.1 + x.2.2.1 + x.2.2.2 + 1)

/-- The size of the domain `(d, s, bq, gb)` of the guard: `d + s + bq + gb`. -/
def guardSz (x : ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2.1 + x.2.2.2

/-- A number is at most `2^d` times itself. -/
theorem le_two_pow_mul_self (d x : ℕ) : x ≤ 2 ^ d * x :=
  Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)

/-- **The guard is polynomial** in `d + s + bq + gb` (no `2^d`). -/
theorem guardBound_polyB : PolyB guardSz (fun x : ℕ × ℕ × ℕ × ℕ =>
    GuardW.time x.1 x.2.2.1 x.2.2.2 x.2.1 + GuardW.alloc x.1 x.2.2.1 x.2.2.2 x.2.1) := by
  have hd : PolyB guardSz (fun x : ℕ × ℕ × ℕ × ℕ => x.1) :=
    PolyB.of_le_size fun x => by unfold guardSz; omega
  have hs : PolyB guardSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) :=
    PolyB.of_le_size fun x => by unfold guardSz; omega
  have hb : PolyB guardSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    PolyB.of_le_size fun x => by unfold guardSz; omega
  have hg : PolyB guardSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
    PolyB.of_le_size fun x => by unfold guardSz; omega
  fun_prop

/-- **The uniform bound of Lemma 16 is polynomial in `2^d (d + s + bq + gb + 1)`**: the dimension
occurs in exponents (`2^{cOf C · d}`, `3^d`), all other arguments polynomially. -/
theorem bsBound_polyB (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (MC : MembershipCode M) (C : ℕ) :
    PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => bsBound K MC C x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hd : LogB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => x.1) :=
    LogB.of_two_pow_le fun x => by unfold bsSz; exact Nat.le_mul_of_pos_right _ (by omega)
  have hs : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) :=
    PolyB.of_le_size fun x => by
      unfold bsSz
      exact (by omega : x.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2 + 1).trans
        (le_two_pow_mul_self _ _)
  have hb : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    PolyB.of_le_size fun x => by
      unfold bsSz
      exact (by omega : x.2.2.1 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2 + 1).trans
        (le_two_pow_mul_self _ _)
  have hg : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
    PolyB.of_le_size fun x => by
      unfold bsSz
      exact (by omega : x.2.2.2 ≤ x.1 + x.2.1 + x.2.2.1 + x.2.2.2 + 1).trans
        (le_two_pow_mul_self _ _)
  have hl10 : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ =>
      PointFilterClosed.l10TimeB K x.1 x.2.1 x.2.2.1 +
        PointFilterClosed.l10AllocB K x.1 x.2.1 x.2.2.1) := by
    refine PolyB.of_size_le ?_
      ((PointFilterClosed.l10Bound_polyB K).comp fun x : ℕ × ℕ × ℕ × ℕ => (x.1, x.2.1, x.2.2.1))
    refine PolyB.of_le_size fun x => ?_
    show 2 ^ x.1 * (x.1 + x.2.1 + x.2.2.1 + 1) ≤ 2 ^ x.1 * (x.1 + x.2.1 + x.2.2.1 + x.2.2.2 + 1)
    exact Nat.mul_le_mul_left _ (by omega)
  have hl10t : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ =>
      PointFilterClosed.l10TimeB K x.1 x.2.1 x.2.2.1) :=
    hl10.mono fun x => Nat.le_add_right _ _
  have hl10a : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ =>
      PointFilterClosed.l10AllocB K x.1 x.2.1 x.2.2.1) :=
    hl10.mono fun x => Nat.le_add_left _ _
  have hprod : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => prodB C x.1 x.2.2.1) := by
    unfold prodB
    fun_prop
  have hterm : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => termB MC C x.1 x.2.2.1) := by
    unfold termB
    fun_prop
  unfold bsBound
  fun_prop

/-! ### The closed form -/

/-- `bsSz` at the arguments of the bound, plus one, is at most twice the closed-form size. -/
theorem bsSz_add_one_le {d : ℕ} (s bq gb : ℕ) :
    bsSz (d, s, bq, gb) + 1 ≤ 2 * (2 ^ d * (d + s + bq + gb + 1)) := by
  have : 1 ≤ 2 ^ d * (d + s + bq + gb + 1) := Nat.mul_pos (Nat.two_pow_pos d) (by omega)
  unfold bsSz
  dsimp only
  omega

/-- **Lemma 16 on the word RAM in closed form, relative to the step code**: there are `A`, `e`
such that for every step code `SC`, word size `w`, Gram matrix `Q`, generators `S` and `BS` with
`bsGuard Q S → StepTimeLe SC w Q S BS`,
`Lemma16CodeW.time K SC (termCode MC) w Q S ≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e +
(17 d + 2) BS`. Assumes [KP89], a Jordan constant `C`, [HM16], [GK00], [Rob24]. -/
theorem time_le_closedForm (hKP : KovacsPraeger) {C : ℕ} (hC : JordanSectionBound.{0} C)
    (hHM : HalasiMaroti) (hGK : GuralnickKantor.{0}) (hRob : RobinsonBound)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (MC : MembershipCode M) :
    ∃ A e : ℕ, ∀ (SC : StepCode M FO P16 O15 O11 O6 OL) (w : ℕ) {d : ℕ}
      (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (BS : ℕ),
      (bsGuard Q S → StepTimeLe SC w Q S BS) →
      Lemma16CodeW.time K SC (termCode MC) w Q S ≤
        A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e +
          (17 * d + 2) * BS := by
  obtain ⟨A, e, hAe⟩ := bsBound_polyB K MC C
  refine ⟨A * 2 ^ e, e, fun SC w d Q S BS hBS => ?_⟩
  have h1 := time_le_bsBound hKP hC hHM hGK hRob K SC MC w Q S hBS
  have h2 := hAe (d, S.length, matBits Q, Lemma16W.gensBits S)
  have h3 : (bsSz (d, S.length, matBits Q, Lemma16W.gensBits S) + 1) ^ e ≤
      2 ^ e * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (bsSz_add_one_le _ _ _) e
  have h4 : bsBound K MC C d S.length (matBits Q) (Lemma16W.gensBits S) ≤
      A * 2 ^ e * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e :=
    calc bsBound K MC C d S.length (matBits Q) (Lemma16W.gensBits S)
        ≤ A * (bsSz (d, S.length, matBits Q, Lemma16W.gensBits S) + 1) ^ e := h2
      _ ≤ A * (2 ^ e * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e) :=
          Nat.mul_le_mul_left A h3
      _ = A * 2 ^ e * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e := by
          ring
  omega

/-- **When the guard fails, the closed form has no `2^d` and no step code**: there are `A`, `e`
with `Lemma16CodeW.time K SC TC w Q S ≤ A (d + |S| + matBits Q + gensBits S + 1)^e` whenever
`¬ bsGuard Q S`, for all codes `K`, `SC`, `TC`. -/
theorem time_le_of_not_guard_closedForm :
    ∃ A e : ℕ, ∀ (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (SC : StepCode M FO P16 O15 O11 O6 OL)
      (TC : TermCode M) (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
      (S : List (GL (Fin d) ℤ)), ¬bsGuard Q S →
      Lemma16CodeW.time K SC TC w Q S ≤
        A * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) ^ e := by
  obtain ⟨A, e, hAe⟩ := guardBound_polyB
  refine ⟨A + 100, e, fun K SC TC w d Q S hg => ?_⟩
  rw [time_of_not_guard K SC TC w hg]
  have h2 : GuardW.time d (matBits Q) (Lemma16W.gensBits S) S.length +
      GuardW.alloc d (matBits Q) (Lemma16W.gensBits S) S.length ≤
      A * (guardSz (d, S.length, matBits Q, Lemma16W.gensBits S) + 1) ^ e :=
    hAe (d, S.length, matBits Q, Lemma16W.gensBits S)
  have h3 : 1 ≤ (d + S.length + matBits Q + Lemma16W.gensBits S + 1) ^ e :=
    Nat.one_le_pow _ _ (by omega)
  have h4 : guardSz (d, S.length, matBits Q, Lemma16W.gensBits S) + 1 =
      d + S.length + matBits Q + Lemma16W.gensBits S + 1 := by
    unfold guardSz
    rfl
  rw [h4] at h2
  have h5 : (A + 100) * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) ^ e =
      A * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) ^ e +
        100 * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) ^ e := by ring
  omega

/-! ### Sizes at the arguments of the frame of the assembly -/

/-- The bits of the generators of a bounded instance: at most `2 B.H`. -/
theorem gensBits_le_of_asmTabB {n n' : ℕ} {B : AsmBounds.AsmBd} {T : Algorithm.AsmTab n n'}
    (hT : AsmBounds.AsmTabB B T) : Lemma16W.gensBits T.gens ≤ 2 * B.H :=
  PointFilterClosed.lmax_le_of fun a ha => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    exact PointFilterClosed.intMatBits_le_of fun i j =>
      (GramRealizeW.ratBits_le_two_mul_ht _).trans (by have := hT.gens g hg i j; omega)

/-- The bits of the Gram matrix of the label basis of a bounded instance, for entries of `G` of
height at most `b₀`: at most `2 (n² (3 (B.H + b₀) + 1) + 2)` (`matBits_gram_le`). -/
theorem matBits_labelGram_le {n n' : ℕ} {B : AsmBounds.AsmBd} {T : Algorithm.AsmTab n n'}
    (hT : AsmBounds.AsmTabB B T) {G : Matrix (Fin n) (Fin n) ℚ} {b₀ : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ b₀) :
    matBits (T.labelGram G) ≤ 2 * (n * n * (3 * (B.H + b₀) + 1) + 2) := by
  have hC : htCoset T.labelCoset ≤ B.H + b₀ :=
    htCoset_le_iff.2 ⟨fun i k => (hT.basis i k).trans (Nat.le_add_right _ _),
      fun i k => (hT.basis i k).trans (Nat.le_add_right _ _),
      fun g hg i j => (hT.gens g hg i j).trans (Nat.le_add_right _ _)⟩
  exact PointFilterClosed.matBits_gram_le (fun i j => (hG i j).trans (Nat.le_add_left _ _)) hC

/-- **The closed-form size at the frame's arguments is polynomial in the size of the bounded
data**: `2^w (w + |gens| + matBits + gensBits + 1) ≤ 23 (asmBdSize n n' b₀ B + 1)^4`. -/
theorem frameSize_le {n n' : ℕ} {B : AsmBounds.AsmBd} {T : Algorithm.AsmTab n n'}
    (hT : AsmBounds.AsmTabB B T) {G : Matrix (Fin n) (Fin n) ℚ} {b₀ : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ b₀) :
    2 ^ T.w * (T.w + T.gens.length + matBits (T.labelGram G) + Lemma16W.gensBits T.gens + 1) ≤
      23 * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ 4 := by
  set Y := AsmBounds.asmBdSize n n' b₀ B with hY
  have hF : 1 ≤ B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1 := by omega
  have hpow : 2 ^ n * 2 ^ B.W ≤ 2 ^ (n + n' + B.W + B.CD) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYge : 2 ^ n * 2 ^ B.W * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) ≤ Y := by
    rw [hY]
    unfold AsmBounds.asmBdSize
    exact Nat.mul_le_mul_right _ hpow
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hW : B.W < 2 ^ B.W := Nat.lt_two_pow_self
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2W : 1 ≤ 2 ^ B.W := Nat.one_le_two_pow
  -- every parameter is at most `Y`
  have hY2W : 2 ^ B.W ≤ Y := by
    calc 2 ^ B.W ≤ 2 ^ n * 2 ^ B.W * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) := by
          calc 2 ^ B.W = 1 * 2 ^ B.W * 1 := by ring
            _ ≤ 2 ^ n * 2 ^ B.W * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ h2n) hF
      _ ≤ Y := hYge
  have hYn : n ≤ Y := by
    calc n ≤ 2 ^ n * 2 ^ B.W * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) := by
          calc n ≤ 2 ^ n * 1 * 1 := by omega
            _ ≤ 2 ^ n * 2 ^ B.W * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h2W) hF
      _ ≤ Y := hYge
  have hYpar : B.NG + B.H + b₀ ≤ Y := by
    calc B.NG + B.H + b₀ ≤ 1 * 1 * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) := by omega
      _ ≤ 2 ^ n * 2 ^ B.W * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2n h2W)
      _ ≤ Y := hYge
  have hw := hT.w_le
  have hgl := hT.gens_len
  have hgb := gensBits_le_of_asmTabB hT
  have hmb := matBits_labelGram_le hT hG
  have h2w : 2 ^ T.w ≤ 2 ^ B.W := Nat.pow_le_pow_right (by norm_num) hw
  have hnn : n * n * (3 * (B.H + b₀) + 1) ≤ Y * Y * (3 * Y + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul hYn hYn) (by omega)
  have hsum : T.w + T.gens.length + matBits (T.labelGram G) + Lemma16W.gensBits T.gens + 1 ≤
      2 * (Y * Y * (3 * Y + 1)) + 4 * Y + 5 := by omega
  have hY1 : 1 ≤ Y + 1 := by omega
  calc 2 ^ T.w * (T.w + T.gens.length + matBits (T.labelGram G) + Lemma16W.gensBits T.gens + 1)
      ≤ Y * (2 * (Y * Y * (3 * Y + 1)) + 4 * Y + 5) := Nat.mul_le_mul (h2w.trans hY2W) hsum
    _ ≤ 23 * (Y + 1) ^ 4 := by
        have e₁ : Y * (2 * (Y * Y * (3 * Y + 1)) + 4 * Y + 5) =
            6 * Y ^ 4 + 2 * Y ^ 3 + 4 * Y ^ 2 + 5 * Y := by ring
        have e₂ : (Y + 1) ^ 4 = Y ^ 4 + 4 * Y ^ 3 + 6 * Y ^ 2 + 4 * Y + 1 := by ring
        rw [e₁, e₂]
        omega

/-- `2^W` is at most the size of the bounded data. -/
theorem two_pow_W_le_asmBdSize (n n' b₀ : ℕ) (B : AsmBounds.AsmBd) :
    2 ^ B.W ≤ AsmBounds.asmBdSize n n' b₀ B := by
  unfold AsmBounds.asmBdSize
  calc 2 ^ B.W ≤ 2 ^ (n + n' + B.W + B.CD) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 2 ^ (n + n' + B.W + B.CD) * (B.A + B.K + B.NG + B.NR + B.H + B.CG + b₀ + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)

/-- `x^a ≤ x^{max a b}` and `x^b ≤ x^{max a b}` for `x ≥ 1`. -/
theorem pow_le_pow_max_of_one_le {x : ℕ} (hx : 1 ≤ x) (a b : ℕ) :
    x ^ a ≤ x ^ max a b ∧ x ^ b ≤ x ^ max a b :=
  ⟨Nat.pow_le_pow_right hx (le_max_left a b), Nat.pow_le_pow_right hx (le_max_right a b)⟩

end SingleExponentialLIP.WordRAM.Lemma16Time

/-! ### For the cited results of the final theorem -/

namespace SingleExponentialLIP.CitedResults

open WordRAM WordRAM.Lemma16W WordRAM.Lemma16Time Algorithm PointFilterW.Heights

variable (h : CitedResults)

/-- **The hypothesis on the step code from the Level-F facts**, for the cited results: a bound
`SC.time w Q S D ≤ BS` at every state meeting `StateFacts` with at least two symbols gives
`bsGuard Q S → StepTimeLe SC w Q S BS` (the guard supplies `Q` positive definite, isometric `S`,
`d ≥ 2`; `stepTimeLe_of_facts` with [KP89], the Jordan constant, [HM16], [GK00], [Rob24]). -/
theorem stepTimeLe_of_stateFacts {SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL} {w : ℕ}
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {BS : ℕ}
    (H : ∀ D : HData d, StateFacts h.MO h.P16 h.O15 h.O11 h.O6 h.OL Q S D →
      2 ≤ (symChain (rho0 h.MO h.P16 h.O15 h.O11 h.O6 h.OL S) D.bits).1 → SC.time w Q S D ≤ BS) :
    bsGuard Q S → StepTimeLe SC w Q S BS := fun hg =>
  stepTimeLe_of_facts h.kovacsPraeger h.jordanConst_spec h.halasiMaroti h.guralnickKantor
    h.robinson (posDef_of_bsGuard hg) (isQIsometry_of_bsGuard hg) hg.1 H

/-- **Lemma 16 on the word RAM for the final theorem, in closed form relative to the halving step**:
there are `A`, `e` such that for every step code `SC`, word size `w`, Gram matrix `Q`, generators
`S` and `BS` with `bsGuard Q S → StepTimeLe SC w Q S BS` (the step code at most `BS` at the states
of the loop that occur, needed only under the guard),
`(h.bsCodeOfStep SC).time w Q S ≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e + (17 d + 2) BS`
(the paper's `2^{O(w)} poly(b)` for Lemma 16 besides the halving steps). -/
theorem bsCodeOfStep_time_le : ∃ A e : ℕ, ∀ (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL)
    (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (BS : ℕ),
    (bsGuard Q S → StepTimeLe SC w Q S BS) →
    (h.bsCodeOfStep SC).time w Q S ≤
      A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e +
        (17 * d + 2) * BS :=
  time_le_closedForm h.kovacsPraeger h.jordanConst_spec h.halasiMaroti h.guralnickKantor
    h.robinson h.lemma10Codes h.MC

/-- **The closed form in product form**: `(h.bsCodeOfStep SC).time w Q S ≤
A (2^d (d + |S| + matBits Q + gensBits S + 1))^e (1 + BS)`. -/
theorem bsCodeOfStep_time_le_mul : ∃ A e : ℕ,
    ∀ (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (w : ℕ) {d : ℕ}
      (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)) (BS : ℕ),
      (bsGuard Q S → StepTimeLe SC w Q S BS) →
      (h.bsCodeOfStep SC).time w Q S ≤
        A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e * (1 + BS) := by
  obtain ⟨A, e, hAe⟩ := h.bsCodeOfStep_time_le
  refine ⟨A + 19, e + 1, fun SC w d Q S BS hBS => ?_⟩
  have h1 := hAe SC w Q S BS hBS
  set X := 2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) with hX
  have hX1 : 1 ≤ X := Nat.mul_pos (Nat.two_pow_pos d) (by omega)
  have hdX : 17 * d + 2 ≤ 19 * X := by
    have : d ≤ X := (by omega : d ≤ d + S.length + matBits Q + Lemma16W.gensBits S + 1).trans
      (le_two_pow_mul_self _ _)
    omega
  have hXe : X ^ e ≤ X ^ (e + 1) := Nat.pow_le_pow_right hX1 (Nat.le_succ e)
  have hXe1 : X ≤ X ^ (e + 1) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (e + 1) := Nat.pow_le_pow_right hX1 (by omega)
  calc (h.bsCodeOfStep SC).time w Q S ≤ A * X ^ e + (17 * d + 2) * BS := h1
    _ ≤ A * X ^ (e + 1) + 19 * X ^ (e + 1) * BS := by
        have := Nat.mul_le_mul_left A hXe
        have := Nat.mul_le_mul_right BS (hdX.trans (Nat.mul_le_mul_left 19 hXe1))
        omega
    _ ≤ (A + 19) * X ^ (e + 1) * (1 + BS) := by
        have e₁ : (A + 19) * X ^ (e + 1) * (1 + BS) =
            A * X ^ (e + 1) + 19 * X ^ (e + 1) +
              (A * X ^ (e + 1) * BS + 19 * X ^ (e + 1) * BS) := by
          ring
        omega

/-- **When the guard fails** the bound has no `BS` and no `2^d`:
`(h.bsCodeOfStep SC).time w Q S ≤ A (d + |S| + matBits Q + gensBits S + 1)^e`. -/
theorem bsCodeOfStep_time_le_of_not_guard : ∃ A e : ℕ,
    ∀ (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (w : ℕ) {d : ℕ}
      (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)), ¬bsGuard Q S →
      (h.bsCodeOfStep SC).time w Q S ≤
        A * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) ^ e := by
  obtain ⟨A, e, hAe⟩ := time_le_of_not_guard_closedForm (M := h.MO) (FO := h.FO) (P16 := h.P16)
    (O15 := h.O15) (O11 := h.O11) (O6 := h.O6) (OL := h.OL)
  exact ⟨A, e, fun SC w d Q S hg => hAe h.lemma10Codes SC (termCode h.MC) w Q S hg⟩

/-! ### At the arguments of the frame of the assembly -/

/-- **Lemma 16 on the word RAM at the arguments of the frame of the assembly** (Lemma 18's split
node: `Q = T.labelGram G`, `S = T.gens`), for a bounded instance `AsmTabB B T` and entries of `G`
of height at most `b₀`: there are `A`, `e` (independent of `SC`, `B`, `T`, `G`) such that
`(h.bsCodeOfStep SC).time w (T.labelGram G) T.gens ≤
A (asmBdSize n n' b₀ B + 1)^e + (17 B.W + 2) BS` whenever
`bsGuard (T.labelGram G) T.gens → StepTimeLe SC w (T.labelGram G) T.gens BS`. This is the form
of the phase bounds of `compactLatticeIsomorphismTheorem_of_phases_poly`. -/
theorem bsCodeOfStep_frame_time_le : ∃ A e : ℕ,
    ∀ (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (w : ℕ) {n n' : ℕ}
      (B : AsmBounds.AsmBd) (T : Algorithm.AsmTab n n') (G : Matrix (Fin n) (Fin n) ℚ) (b₀ BS : ℕ),
      AsmBounds.AsmTabB B T → (∀ i j, ht (G i j) ≤ b₀) →
      (bsGuard (T.labelGram G) T.gens → StepTimeLe SC w (T.labelGram G) T.gens BS) →
      (h.bsCodeOfStep SC).time w (T.labelGram G) T.gens ≤
        A * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ e + (17 * B.W + 2) * BS := by
  obtain ⟨A, e, hAe⟩ := h.bsCodeOfStep_time_le
  refine ⟨A * 23 ^ e, 4 * e, fun SC w n n' B T G b₀ BS hT hG hBS => ?_⟩
  have h1 := hAe SC w (T.labelGram G) T.gens BS hBS
  have h2 := frameSize_le hT hG
  have h3 : (2 ^ T.w * (T.w + T.gens.length + matBits (T.labelGram G) +
      Lemma16W.gensBits T.gens + 1)) ^ e ≤
      23 ^ e * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ (4 * e) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left h2 e
  have h4 : (17 * T.w + 2) * BS ≤ (17 * B.W + 2) * BS :=
    Nat.mul_le_mul_right _ (by have := hT.w_le; omega)
  have h5 := Nat.mul_le_mul_left A h3
  have e₁ : A * (23 ^ e * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ (4 * e)) =
      A * 23 ^ e * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ (4 * e) := by ring
  omega

/-! ### With a closed-form bound of the step code -/

/-- **Lemma 16 on the word RAM in closed form, for a step code with a closed-form bound**: if the
step code `SC` costs at most `A₀ (2^d (d + |S| + matBits Q + gensBits S + 1))^{e₀}` at the states
that occur (under the guard), then `(h.bsCodeOfStep SC).time w Q S ≤
A (2^d (d + |S| + matBits Q + gensBits S + 1))^e` for all `w`, `Q`, `S` (the paper's
`2^{O(w)} poly(b)`). -/
theorem bsCodeOfStep_time_le_of_step (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL)
    {A₀ e₀ : ℕ}
    (hSC : ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)),
      bsGuard Q S → StepTimeLe SC w Q S
        (A₀ * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e₀)) :
    ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)),
      (h.bsCodeOfStep SC).time w Q S ≤
        A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e := by
  obtain ⟨A, e, hAe⟩ := h.bsCodeOfStep_time_le
  refine ⟨A + 19 * A₀, max e (e₀ + 1), fun w d Q S => ?_⟩
  have h1 := hAe SC w Q S _ (hSC w Q S)
  set X := 2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) with hX
  have hX1 : 1 ≤ X := Nat.mul_pos (Nat.two_pow_pos d) (by omega)
  have hdX : 17 * d + 2 ≤ 19 * X := by
    have : d ≤ X := (by omega : d ≤ d + S.length + matBits Q + Lemma16W.gensBits S + 1).trans
      (Lemma16Time.le_two_pow_mul_self _ _)
    omega
  obtain ⟨hm₁, hm₂⟩ := pow_le_pow_max_of_one_le hX1 e (e₀ + 1)
  have h2 : (17 * d + 2) * (A₀ * X ^ e₀) ≤ 19 * A₀ * X ^ (max e (e₀ + 1)) :=
    calc (17 * d + 2) * (A₀ * X ^ e₀) ≤ 19 * X * (A₀ * X ^ e₀) := Nat.mul_le_mul_right _ hdX
      _ = 19 * A₀ * X ^ (e₀ + 1) := by ring
      _ ≤ 19 * A₀ * X ^ (max e (e₀ + 1)) := Nat.mul_le_mul_left _ hm₂
  have h3 := Nat.mul_le_mul_left A hm₁
  have e₁ : (A + 19 * A₀) * X ^ (max e (e₀ + 1)) =
      A * X ^ (max e (e₀ + 1)) + 19 * A₀ * X ^ (max e (e₀ + 1)) := by ring
  omega

/-- **Lemma 16 on the word RAM at the frame's arguments, for a step code with a closed-form
bound**: with `SC` as in `bsCodeOfStep_time_le_of_step`, there are `A`, `e` with
`(h.bsCodeOfStep SC).time w (T.labelGram G) T.gens ≤ A (asmBdSize n n' b₀ B + 1)^e` for every
bounded instance `AsmTabB B T` and entries of `G` of height at most `b₀` (the form of the frame's
phase bound in `compactLatticeIsomorphismTheorem_of_phases_poly`). -/
theorem bsCodeOfStep_frame_time_le_of_step (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL)
    {A₀ e₀ : ℕ}
    (hSC : ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)),
      bsGuard Q S → StepTimeLe SC w Q S
        (A₀ * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e₀)) :
    ∃ A e : ℕ, ∀ (w : ℕ) {n n' : ℕ} (B : AsmBounds.AsmBd) (T : Algorithm.AsmTab n n')
      (G : Matrix (Fin n) (Fin n) ℚ) (b₀ : ℕ), AsmBounds.AsmTabB B T → (∀ i j, ht (G i j) ≤ b₀) →
      (h.bsCodeOfStep SC).time w (T.labelGram G) T.gens ≤
        A * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ e := by
  obtain ⟨A, e, hAe⟩ := h.bsCodeOfStep_time_le_of_step SC hSC
  refine ⟨A * 23 ^ e, 4 * e, fun w n n' B T G b₀ hT hG => ?_⟩
  have h1 := hAe w (T.labelGram G) T.gens
  have h2 := frameSize_le hT hG
  have h3 : (2 ^ T.w * (T.w + T.gens.length + matBits (T.labelGram G) +
      Lemma16W.gensBits T.gens + 1)) ^ e ≤
      23 ^ e * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ (4 * e) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left h2 e
  calc (h.bsCodeOfStep SC).time w (T.labelGram G) T.gens
      ≤ A * (2 ^ T.w * (T.w + T.gens.length + matBits (T.labelGram G) +
          Lemma16W.gensBits T.gens + 1)) ^ e := h1
    _ ≤ A * (23 ^ e * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ (4 * e)) := Nat.mul_le_mul_left A h3
    _ = A * 23 ^ e * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ (4 * e) := by ring

end SingleExponentialLIP.CitedResults
