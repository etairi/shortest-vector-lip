import SingleExponentialLIP.Cost.Lemma16TimeStep

/-!
# Lemma 16 on the word RAM: the halving step in closed form, and Lemma 16 with no hypothesis

The halving step of Lemma 16 (Lemma 14 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, Section 5.1) costs at most `stepU MC CQ CF K C d (matBits Q) |S|` at
every state of the loop that occurs (`stepTime_le_stepU`, `Cost/Lemma16TimeStep.lean`). This file
shows that `stepU` is polynomial in `2^d (d + |S| + matBits Q + 1)` (`stepU_polyB`): the dimension
occurs in exponents (`2^{cOf C · d}`, `3^d`), the bits of `Q` and the number of generators
polynomially, and the magnitudes of Lemma 15's routines only under logarithms. It then discharges
the hypothesis `StepTimeLe` of Lemma 16's closed form (`Cost/Lemma16Time3.lean`) for the
halving-step code `h.stepCodeW` of the final theorem, so that Lemma 16's code `h.bsCodeW` runs in
`2^{O(d)} poly(|S| + matBits Q + gensBits S)` with no hypothesis (the paper's `2^{O(w)} poly(b)`).
No numbered statement of the paper is proved here.

## Main results

* `conjU_polyB`, `symU_polyB`, `kerU_polyB` (`@[fun_prop]`), **`stepU_polyB`**.
* `CitedResults.stepCodeW_stepTimeLe`: `bsGuard Q S → StepTimeLe h.stepCodeW w Q S
  (A (2^d (d + |S| + matBits Q + gensBits S + 1))^e)`.
* **`CitedResults.bsCodeW_time_le`**: `∃ A e, ∀ w Q S, Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
  h.bsCodeW.time w Q S ≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e`, and
  `CitedResults.bsCodeW_time_le_all` (the same bound for all `Q`, `S`).
* `CitedResults.bsCodeW_time_le_of_not_guard` (when the guard fails, no `2^d`),
  `CitedResults.bsCodeW_frame_time_le` (at the frame's arguments, `A (asmBdSize n n' b₀ B + 1)^e`).
-/

namespace SingleExponentialLIP.WordRAM.Lemma16Time

open Algorithm Algorithm.Isotypic Lemma16W Lemma16W.StepW PointFilterW.Heights

variable {M : MembershipOracle} {FO : FactorOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-! ### Growth of the wrappers -/

section Growth

variable {α : Type*} {sz : SizeFun α}

/-- `conjU` is polynomial (the dimension logarithmic). -/
@[fun_prop] theorem conjU_polyB (MC : MembershipCode M) {d bq β n nT nX ℓ : α → ℕ}
    (hd : LogB sz d) (hbq : PolyB sz bq) (hβ : PolyB sz β) (hn : PolyB sz n) (hnT : PolyB sz nT)
    (hnX : PolyB sz nX) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => conjU MC (d x) (bq x) (β x) (n x) (nT x) (nX x) (ℓ x)) := by
  have hd' : PolyB sz d := hd.polyB
  unfold conjU uConjB uI uL
  fun_prop

/-- `symU` is polynomial (the dimension logarithmic). -/
@[fun_prop] theorem symU_polyB (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) {d bq s nb n : α → ℕ} (hd : LogB sz d)
    (hbq : PolyB sz bq) (hs : PolyB sz s) (hnb : PolyB sz nb) (hn : PolyB sz n) :
    PolyB sz (fun x => symU MC CQ K (d x) (bq x) (s x) (nb x) (n x)) := by
  have hd' : PolyB sz d := hd.polyB
  have hrB : PolyB sz (fun x => PointFilterClosed.rBd K (d x) (s x)) := by
    unfold PointFilterClosed.rBd
    fun_prop
  have hfB : PolyB sz (fun x => PointFilterClosed.facB K (d x) (s x)) := by
    unfold PointFilterClosed.facB
    fun_prop
  unfold symU uG0 uL
  fun_prop

/-- `kerU` is polynomial (the dimension logarithmic). -/
@[fun_prop] theorem kerU_polyB (MC : MembershipCode M) {d bq k n : α → ℕ} (hd : LogB sz d)
    (hbq : PolyB sz bq) (hk : PolyB sz k) (hn : PolyB sz n) :
    PolyB sz (fun x => kerU MC (d x) (bq x) (k x) (n x)) := by
  have hd' : PolyB sz d := hd.polyB
  unfold kerU uL uI uKS
  fun_prop

end Growth

/-! ### The halving step -/

/-- **The halving step at uniform arguments is polynomial** in `2^d (d + s + bq + gb + 1)`
(`bsSz`; `stepU` does not depend on `gb`). -/
theorem stepU_polyB (MC : MembershipCode M) (CQ : SimpleQuotientRepCode OL) (CF : FactorCode FO)
    (K : Lemma10W.Codes M P16 O15 O11 O6 OL) (C : ℕ) :
    PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => stepU MC CQ CF K C x.1 x.2.2.1 x.2.1) := by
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
  have hd' : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := hd.polyB
  have hT : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uT C x.1) := by
    unfold uT
    fun_prop
  have hG : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uG x.1) := by
    unfold uG
    fun_prop
  have hG0 : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uG0 x.1) := by
    unfold uG0
    fun_prop
  have hKS : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uKS x.1) := by
    unfold uKS
    fun_prop
  have hE : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uE x.1) := by
    unfold uE
    fun_prop
  have hI : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uI x.1 x.2.2.1) := by
    unfold uI
    fun_prop
  have hL : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uL x.1 x.2.2.1) := by
    unfold uL
    fun_prop
  have hEB : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uEB x.1 x.2.2.1) := by
    unfold uEB rowB
    fun_prop
  have hSB : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uSB x.1 x.2.2.1) := by
    unfold uSB rowB
    fun_prop
  have hAB : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uAB x.1 x.2.2.1) := by
    unfold uAB
    fun_prop
  have hCB : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => uCB x.1 x.2.2.1) := by
    unfold uCB
    fun_prop
  have hfB : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => PointFilterClosed.facB K x.1 x.2.1) := by
    have hrB : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => PointFilterClosed.rBd K x.1 x.2.1) := by
      unfold PointFilterClosed.rBd
      fun_prop
    unfold PointFilterClosed.facB
    fun_prop
  have hFS : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => facSize x.1 (uI x.1 x.2.2.1)) := by
    unfold facSize
    fun_prop
  have hA : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => costAU MC C x.1 x.2.2.1) := by
    unfold costAU
    fun_prop
  have hB : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => costBU MC C x.1 x.2.2.1) := by
    unfold costBU uConjB
    fun_prop
  have hCc : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => costCU MC CQ K x.1 x.2.2.1 x.2.1) := by
    unfold costCU
    fun_prop
  have hS : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => sumU CF x.1 x.2.2.1) := by
    unfold sumU
    fun_prop
  have hBal : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => balU MC C x.1 x.2.2.1) := by
    unfold balU uBetaO
    fun_prop
  have hFU : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => homFU x.1 x.2.2.1) := by
    unfold homFU
    fun_prop
  have hLe : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => homLeU MC CQ K C x.1 x.2.2.1 x.2.1) := by
    unfold homLeU
    fun_prop
  have hG1 : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => homG1U MC CQ K C x.1 x.2.2.1 x.2.1) := by
    unfold homG1U
    fun_prop
  have hG2 : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => homG2U MC CQ K C x.1 x.2.2.1 x.2.1) := by
    unfold homG2U
    fun_prop
  have hG3 : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => homG3U CF C x.1 x.2.2.1) := by
    unfold homG3U
    fun_prop
  have hG4 : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => homG4U x.1 x.2.2.1) := by
    unfold homG4U
    fun_prop
  have hH : PolyB bsSz (fun x : ℕ × ℕ × ℕ × ℕ => homU MC CQ CF K C x.1 x.2.2.1 x.2.1) := by
    unfold homU
    fun_prop
  unfold stepU
  fun_prop

end SingleExponentialLIP.WordRAM.Lemma16Time

/-! ### For the cited results of the final theorem -/

namespace SingleExponentialLIP.CitedResults

open WordRAM WordRAM.Lemma16W WordRAM.Lemma16Time Algorithm PointFilterW.Heights

variable (h : CitedResults)

/-- **The halving-step code of the final theorem at the states that occur, in closed form**: there
are `A`, `e` such that, under the guard of Lemma 16, `h.stepCodeW` costs at most
`A (2^d (d + |S| + matBits Q + gensBits S + 1))^e` at every state of Lemma 16's loop that occurs
(`stepTime_le_stepU`, `stepU_polyB`; [KP89] and the Jordan constant through
`stepTimeLe_of_stateFacts`). -/
theorem stepCodeW_stepTimeLe : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)), bsGuard Q S →
      StepTimeLe h.stepCodeW w Q S
        (A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e) := by
  obtain ⟨A, e, hAe⟩ := stepU_polyB h.MC h.CQ h.CF h.lemma10Codes h.jordanConst
  refine ⟨A * 2 ^ e, e, fun w d Q S hg => h.stepTimeLe_of_stateFacts (fun D st _ => ?_) hg⟩
  have h₁ := stepTime_le_stepU h.kovacsPraeger h.jordanConst_spec h.MC h.CQ h.CF h.lemma10Codes w
    (by have := hg.1; omega) (posDef_of_bsGuard hg) st
  have h₂ : stepU h.MC h.CQ h.CF h.lemma10Codes h.jordanConst d (matBits Q) S.length ≤
      A * (bsSz (d, S.length, matBits Q, Lemma16W.gensBits S) + 1) ^ e :=
    hAe (d, S.length, matBits Q, Lemma16W.gensBits S)
  have h₃ := bsSz_add_one_le (d := d) S.length (matBits Q) (Lemma16W.gensBits S)
  calc h.stepCodeW.time w Q S D
      = StepW.stepTime h.MC h.CQ h.CF h.P16 h.O15 h.O11 h.O6 w Q S D := rfl
    _ ≤ stepU h.MC h.CQ h.CF h.lemma10Codes h.jordanConst d (matBits Q) S.length := h₁
    _ ≤ A * (bsSz (d, S.length, matBits Q, Lemma16W.gensBits S) + 1) ^ e := h₂
    _ ≤ A * (2 * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1))) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ e)
    _ = A * 2 ^ e * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e := by
        rw [mul_pow]
        ring

/-- **Lemma 16 on the word RAM for the final theorem, in closed form with no hypothesis**: there
are `A`, `e` such that for every word size `w`, Gram matrix `Q` and generators `S`,
`h.bsCodeW.time w Q S ≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e` (the guard of the code
handles the inputs that are not positive definite or not isometric). -/
theorem bsCodeW_time_le_all : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)),
    h.bsCodeW.time w Q S ≤
      A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e := by
  obtain ⟨A₀, e₀, hSC⟩ := h.stepCodeW_stepTimeLe
  exact h.bsCodeOfStep_time_le_of_step h.stepCodeW hSC

/-- **Lemma 16 on the word RAM for the final theorem, in closed form**: there are `A`, `e` such
that for every word size `w`, positive definite `Q` and isometric generators `S`,
`h.bsCodeW.time w Q S ≤ A (2^d (d + |S| + matBits Q + gensBits S + 1))^e` (the paper's
`2^{O(w)} poly(b)`; the hypotheses are not needed, `bsCodeW_time_le_all`). -/
theorem bsCodeW_time_le : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ)
    (S : List (GL (Fin d) ℤ)), Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
    h.bsCodeW.time w Q S ≤
      A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e := by
  obtain ⟨A, e, hAe⟩ := h.bsCodeW_time_le_all
  exact ⟨A, e, fun w _ Q S _ _ => hAe w Q S⟩

/-- **When the guard fails**, the bound has no `2^d`:
`h.bsCodeW.time w Q S ≤ A (d + |S| + matBits Q + gensBits S + 1)^e`. -/
theorem bsCodeW_time_le_of_not_guard : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)), ¬bsGuard Q S →
    h.bsCodeW.time w Q S ≤ A * (d + S.length + matBits Q + Lemma16W.gensBits S + 1) ^ e := by
  obtain ⟨A, e, hAe⟩ := h.bsCodeOfStep_time_le_of_not_guard
  exact ⟨A, e, fun w _ Q S hg => hAe h.stepCodeW w Q S hg⟩

/-- **Lemma 16 on the word RAM for the final theorem at the frame's arguments**: there are `A`,
`e` with `h.bsCodeW.time w (T.labelGram G) T.gens ≤ A (asmBdSize n n' b₀ B + 1)^e` for every
bounded instance `AsmTabB B T` and entries of `G` of height at most `b₀` (the form of the phase
bounds of `compactLatticeIsomorphismTheorem_of_phases_poly`). -/
theorem bsCodeW_frame_time_le : ∃ A e : ℕ, ∀ (w : ℕ) {n n' : ℕ} (B : AsmBounds.AsmBd)
    (T : Algorithm.AsmTab n n') (G : Matrix (Fin n) (Fin n) ℚ) (b₀ : ℕ), AsmBounds.AsmTabB B T →
    (∀ i j, ht (G i j) ≤ b₀) →
    h.bsCodeW.time w (T.labelGram G) T.gens ≤ A * (AsmBounds.asmBdSize n n' b₀ B + 1) ^ e := by
  obtain ⟨A₀, e₀, hSC⟩ := h.stepCodeW_stepTimeLe
  exact h.bsCodeOfStep_frame_time_le_of_step h.stepCodeW hSC

end SingleExponentialLIP.CitedResults
