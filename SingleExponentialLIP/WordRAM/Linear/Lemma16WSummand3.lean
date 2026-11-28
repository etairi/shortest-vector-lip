import SingleExponentialLIP.WordRAM.Linear.Lemma16WSummand2

/-!
# Lemma 16 on the word RAM: the summand of a halving step

The halving step of Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors* (Lemma 14, Section 5.1; `Algorithm/BalancedSplitF.lean`) computes, from the
generators `mats` of the algebra of a normal subgroup and the equations `eqs` of `T`, the summand
`summandF FO d mats eqs` (`WordRAM/Linear/Lemma16WSummand.lean`): the dichotomy `pickF` on the
dimensions `dimsF`, then the basis of a balanced sum or the equations of the large summand. This
file computes it on the word RAM. No numbered statement of the paper is proved here.

## Level F

* `summ_num_den_le_of_ratBits_le`, `summ_ratBits_le_of_le`: bit lengths and magnitudes.
* The parameters of the calls for integral generators (`IsoAlg.Scaled X 1 N`): `nSum`, `bSum1`,
  `deSum`, `neSum`, `bpSum` (as in `IsotypicW.sum_exec` at `D = 1`), with the bounds
  `summand_bounds` (the hypotheses of `SumEqsBasisW` and `IsoSumMatW`).
* **`ratBits_summandF_le`**: the entries of `(summandF FO d mats eqs).2` have at most
  `outBits d |eqs| be bP` bits when the entries of `eqs` have at most `be` bits.

## The program

`SummandW.program CF` (`32 + bkSize CF` registers, `bkSize CF = CF.r + 204`; every routine in the
bank `32 + j`): `IsotypicW.front` (the generator `z` of the center and the factors of its minimal
polynomial, by the cited code `CF : FactorCode FO` of [LLL82]), `DimsW` (`dimsF`), `PickW`
(`pickF`), `FlagsW` (the selection), then `SumEqsBasisW` (a balanced selection) or `IsoSumMatW` and
`AppendRowsW` (a large summand). **`SummandW.exec`**: `tag = if (summandF FO d mats eqs).1 then 1
else 0` and `(summandF FO d mats eqs).2` at `res` (`VecListAt`). Hazard: nothing is reserved before
the cited call inside `IsotypicW.front`, and every later write is at or above its final frontier.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF

/-! ### Level F: bit lengths -/

section Bits

/-- A rational of at most `b` bits has numerator and denominator at most `2 ^ b`. -/
theorem summ_num_den_le_of_ratBits_le {q : ℚ} {b : ℕ} (h : ratBits q ≤ b) :
    q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b := by
  unfold ratBits at h
  have h₁ := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q.num.natAbs
  have h₂ := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q.den
  have e₁ : 2 ^ (Nat.log 2 q.num.natAbs + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e₂ : 2 ^ (Nat.log 2 q.den + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨by omega, by omega⟩

/-- Numerator and denominator at most `S` give at most `2 (log₂ S + 1)` bits. -/
theorem summ_ratBits_le_of_le {q : ℚ} {S : ℕ} (h : q.num.natAbs ≤ S ∧ q.den ≤ S) :
    ratBits q ≤ 2 * (Nat.log 2 S + 1) := by
  unfold ratBits
  have h₁ : Nat.log 2 q.num.natAbs ≤ Nat.log 2 S := Nat.log_mono_right h.1
  have h₂ : Nat.log 2 q.den ≤ Nat.log 2 S := Nat.log_mono_right h.2
  omega

/-- Numerator and denominator at most `2 ^ b` give at most `2 (b + 1)` bits. -/
theorem summ_ratBits_le_of_two_pow {q : ℚ} {b : ℕ} (h : q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b) :
    ratBits q ≤ 2 * (b + 1) := by
  have := summ_ratBits_le_of_le h
  rwa [Nat.log_pow (by norm_num)] at this

end Bits

/-! ### Level F: the parameters of the calls -/

section Params

variable {FO : FactorOracle} (CF : FactorCode FO) {d : ℕ} (mats : List (Isotypic.Mat d))

/-- The number of factors. -/
abbrev nFac : ℕ := (minpolyFactors FO (centerGen mats)).length

/-- The bound on the lengths of the factors (the cited bound of [LLL82] at the call argument). -/
abbrev nSum : ℕ := IsotypicW.facBound CF mats

/-- The bit bound of the powers of `z` and of the factor coefficients (`D = 1`). -/
abbrev bSum1 (N : ℕ) : ℕ := IsotypicW.bSum CF mats 1 N

/-- The denominator of the matrices `f(z)` (`D = 1`). -/
abbrev deSum : ℕ := IsoSum.cenDen mats 1 ^ IsotypicW.facBound CF mats

/-- The numerator bound of the matrices `f(z)` (`D = 1`). -/
abbrev neSum (N : ℕ) : ℕ :=
  IsoSum.evalNum d (IsoSum.cenDen mats 1) (IsoSum.zNum mats 1 N) (IsotypicW.facBound CF mats)

/-- The bit bound of the products of the matrices `f(z)`. -/
abbrev bpSum (N : ℕ) : ℕ :=
  IsoAlg.wordBits d (deSum CF mats) (neSum CF mats N) (nFac (FO := FO) mats)

/-- **The bounds of the summand calls** (the derivation of `IsotypicW.sum_exec` at `D = 1`): for
integral generators with entries at most `N`, the factors have at most `nSum` coefficients, the
coefficients and the powers `z^i` (`i ≤ nSum`) are within `2 ^ bSum1`, and the matrices `f(z)` are
scaled by `deSum` with numerators at most `neSum`. -/
theorem summand_bounds {N : ℕ} (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 N) :
    (∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ nSum CF mats) ∧
      (∀ i ≤ nSum CF mats, ∀ r s, ((centerGen mats ^ i) r s).num.natAbs ≤ 2 ^ bSum1 CF mats N ∧
        ((centerGen mats ^ i) r s).den ≤ 2 ^ bSum1 CF mats N) ∧
      (∀ l ∈ minpolyFactors FO (centerGen mats), ∀ c ∈ l, c.natAbs ≤ 2 ^ bSum1 CF mats N) ∧
      0 < deSum CF mats ∧
      ∀ l ∈ minpolyFactors FO (centerGen mats),
        IsoAlg.Scaled (evalZ l (centerGen mats)) (deSum CF mats) (neSum CF mats N) := by
  have hzs : IsoAlg.Scaled (centerGen mats) (IsoSum.cenDen mats 1) (IsoSum.zNum mats 1 N) :=
    IsoSum.centerGen_scaled mats one_pos hint
  have hDz : 0 < IsoSum.cenDen mats 1 := IsoSum.cenDen_pos mats one_pos
  obtain ⟨-, hfac⟩ := IsoSum.factor_bounds CF (minpolyZ (centerGen mats))
  have hlen : ∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ nSum CF mats :=
    fun l hl => (hfac l hl).1
  refine ⟨hlen, IsoSum.pow_sumBits hDz hzs (IsotypicW.facBound CF mats),
    fun l hl c hc => IsoSum.coef_sumBits _ _ ((hfac l hl).2 c hc), pow_pos hDz _,
    fun l hl => IsoSum.evalZ_scaled_S hDz hzs (hlen l hl) (hfac l hl).2⟩

end Params

/-! ### Level F: the bits of the output -/

section OutBits

/-- **The bit bound of the entries of the summand**: the kernel vectors of `eqsBasis` of the
`|eqs| + d` equations with entries within `2 ^ max be bP` (`IsoComm.vecs_entry_bound`), or those
equations themselves. -/
def outBits (d ne be bP : ℕ) : ℕ :=
  2 * (Nat.log 2 (stageEntryBound (ne + d) d (2 ^ ((d + 1) * max be bP))) + 1) +
    2 * (max be bP + 1)

/-- The equations of a summand are bounded by `2 ^ max be bP`. -/
theorem append_sumMat_bound (FO : FactorOracle) {d : ℕ} {mats : List (Isotypic.Mat d)}
    {eqs : List (Vec d)} {be DE NE : ℕ}
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be) (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE)
    (I : List ℕ) :
    ∀ v ∈ eqs ++ rowsOf (sumMat FO mats I), ∀ j,
      (v j).num.natAbs ≤ 2 ^ max be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) ∧
        (v j).den ≤ 2 ^ max be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) := by
  intro v hv j
  have hle₁ : 2 ^ be ≤ 2 ^ max be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hle₂ : 2 ^ IsoAlg.wordBits d DE NE (nFac (FO := FO) mats) ≤
      2 ^ max be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨h₁, h₂⟩ := heb v hv j
    exact ⟨h₁.trans hle₁, h₂.trans hle₁⟩
  · simp only [rowsOf, List.mem_ofFn] at hv
    obtain ⟨r, rfl⟩ := hv
    rw [HalvingToolsW.sumMat_eq_isoSum]
    obtain ⟨h₁, h₂⟩ := HalvingToolsW.sumMat_bounds _ hDE hE r j
    exact ⟨h₁.trans hle₂, h₂.trans hle₂⟩

/-- **The bits of the output of the summand.** -/
theorem ratBits_summandF_le (FO : FactorOracle) {d : ℕ} (mats : List (Isotypic.Mat d))
    (eqs : List (Vec d)) {be DE NE : ℕ}
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be) (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE) :
    ∀ v ∈ (summandF FO d mats eqs).2, ∀ j,
      ratBits (v j) ≤ outBits d eqs.length be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) := by
  obtain ⟨bP, hbP⟩ : ∃ v, IsoAlg.wordBits d DE NE (nFac (FO := FO) mats) = v := ⟨_, rfl⟩
  have hb := append_sumMat_bound FO heb hDE hE
  rw [hbP] at hb ⊢
  intro v hv j
  rcases h : pickF d (dimsF FO mats eqs) with i | I
  · rw [summandF_of_large h] at hv
    have := summ_ratBits_le_of_two_pow (hb [i] v hv j)
    unfold outBits
    omega
  · rw [summandF_of_balanced h, HalvingToolsW.eqsBasis_eq] at hv
    have hT := HalvingToolsW.tab_bound (HalvingToolsW.get_bound (hb I))
    have hK := IsoComm.vecs_entry_bound _ hT v hv j
    have hrows : (IsoMat.tab (eqs ++ rowsOf (sumMat FO mats I)).get).numRows = eqs.length + d := by
      simp [IsoMat.tab, HalvingToolsW.length_rowsOf]
    have hcols : (IsoMat.tab (eqs ++ rowsOf (sumMat FO mats I)).get).numCols = d := rfl
    rw [hrows, hcols] at hK
    have := summ_ratBits_le_of_le hK
    unfold outBits
    omega

end OutBits

/-! ### The program -/

namespace SummandW

variable {FO : FactorOracle}

/-- The size of the shared bank. -/
abbrev bkSize (CF : FactorCode FO) : ℕ := CF.r + 204

/-- The bank: register `j` of a called program is register `32 + j`. -/
def bank (CF : FactorCode FO) {k : ℕ} (h : k ≤ bkSize CF) (j : Fin k) : Fin (32 + bkSize CF) :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem bank_injective (CF : FactorCode FO) {k : ℕ} (h : k ≤ bkSize CF) :
    (bank CF h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

/-- The bank avoids the own registers `0, …, 31`. -/
theorem bank_ne (CF : FactorCode FO) {k : ℕ} (h : k ≤ bkSize CF) (j : Fin k)
    (i : Fin (32 + bkSize CF)) (hi : i.val < 32) : bank CF h j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

/-- `IsotypicW` fits the bank. -/
theorem hF (CF : FactorCode FO) : CF.r + 204 ≤ bkSize CF := le_refl _
/-- `DimsW` fits the bank. -/
theorem hD (CF : FactorCode FO) : 192 ≤ bkSize CF := by unfold bkSize; omega
/-- `PickW` fits the bank. -/
theorem hP (CF : FactorCode FO) : 16 ≤ bkSize CF := by unfold bkSize; omega
/-- `FlagsW` fits the bank. -/
theorem hFl (CF : FactorCode FO) : 10 ≤ bkSize CF := by unfold bkSize; omega
/-- `SumEqsBasisW` fits the bank. -/
theorem hS (CF : FactorCode FO) : 160 ≤ bkSize CF := by unfold bkSize; omega
/-- `IsoSumMatW` fits the bank. -/
theorem hM (CF : FactorCode FO) : 149 ≤ bkSize CF := by unfold bkSize; omega
/-- `AppendRowsW` fits the bank. -/
theorem hA (CF : FactorCode FO) : 22 ≤ bkSize CF := by unfold bkSize; omega

section Regs

variable {CF : FactorCode FO}

/-- Input: the matrices `mats` (`IsoMat.MatListAt`; preserved). -/
abbrev pm : Fin (32 + bkSize CF) := ⟨0, by omega⟩
/-- Input: the equations `eqs` (`VecListAt`; preserved). -/
abbrev pe : Fin (32 + bkSize CF) := ⟨1, by omega⟩
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin (32 + bkSize CF) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + bkSize CF) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + bkSize CF) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + bkSize CF) := ⟨5, by omega⟩
/-- Output: the list `(summandF …).2` (`VecListAt`). -/
abbrev res : Fin (32 + bkSize CF) := ⟨6, by omega⟩
/-- Output: `1` for a balanced selection, `0` for a large summand. -/
abbrev tag : Fin (32 + bkSize CF) := ⟨7, by omega⟩
/-- The flattened generator of the center (`VecAt`). -/
abbrev pz : Fin (32 + bkSize CF) := ⟨8, by omega⟩
/-- The factors of its minimal polynomial (`IntListListAt`). -/
abbrev pL : Fin (32 + bkSize CF) := ⟨9, by omega⟩
/-- The dimensions (`WordsAt`). -/
abbrev pD : Fin (32 + bkSize CF) := ⟨10, by omega⟩
/-- The number of factors. -/
abbrev nn : Fin (32 + bkSize CF) := ⟨11, by omega⟩
/-- The kind of the dichotomy. -/
abbrev kind : Fin (32 + bkSize CF) := ⟨12, by omega⟩
/-- The start of the selection. -/
abbrev lo : Fin (32 + bkSize CF) := ⟨13, by omega⟩
/-- The end of the selection. -/
abbrev hi : Fin (32 + bkSize CF) := ⟨14, by omega⟩
/-- The flags of the selection (`WordsAt`). -/
abbrev pI : Fin (32 + bkSize CF) := ⟨15, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + bkSize CF) := ⟨16, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + bkSize CF) := ⟨17, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + bkSize CF) := ⟨18, by omega⟩

/-- Bank register `IsotypicW.pg`. -/
abbrev fPg : Fin (32 + bkSize CF) := ⟨32 + (CF.r + 194), by unfold bkSize; omega⟩
/-- Bank register `IsotypicW.dd`. -/
abbrev fDd : Fin (32 + bkSize CF) := ⟨32 + (CF.r + 195), by unfold bkSize; omega⟩
/-- Bank register `IsotypicW.beta`. -/
abbrev fBeta : Fin (32 + bkSize CF) := ⟨32 + (CF.r + 196), by unfold bkSize; omega⟩
/-- Bank register `IsotypicW.half`. -/
abbrev fHalf : Fin (32 + bkSize CF) := ⟨32 + (CF.r + 197), by unfold bkSize; omega⟩
/-- Bank register `IsotypicW.frontier`. -/
abbrev fFr : Fin (32 + bkSize CF) := ⟨32 + (CF.r + 198), by unfold bkSize; omega⟩
/-- Bank register `IsotypicW.pz`. -/
abbrev fPz : Fin (32 + bkSize CF) := ⟨32 + (CF.r + 200), by unfold bkSize; omega⟩
/-- Bank register `IsotypicW.pL`. -/
abbrev fPL : Fin (32 + bkSize CF) := ⟨32 + (CF.r + 202), by unfold bkSize; omega⟩
/-- Bank register `DimsW.pe`. -/
abbrev dPe : Fin (32 + bkSize CF) := ⟨192, by unfold bkSize; omega⟩
/-- Bank register `DimsW.pz`. -/
abbrev dPz : Fin (32 + bkSize CF) := ⟨193, by unfold bkSize; omega⟩
/-- Bank register `DimsW.pL`. -/
abbrev dPL : Fin (32 + bkSize CF) := ⟨194, by unfold bkSize; omega⟩
/-- Bank register `DimsW.dd`. -/
abbrev dDd : Fin (32 + bkSize CF) := ⟨195, by unfold bkSize; omega⟩
/-- Bank register `DimsW.beta`. -/
abbrev dBeta : Fin (32 + bkSize CF) := ⟨196, by unfold bkSize; omega⟩
/-- Bank register `DimsW.half`. -/
abbrev dHalf : Fin (32 + bkSize CF) := ⟨197, by unfold bkSize; omega⟩
/-- Bank register `DimsW.frontier`. -/
abbrev dFr : Fin (32 + bkSize CF) := ⟨198, by unfold bkSize; omega⟩
/-- Bank register `DimsW.res`. -/
abbrev dRes : Fin (32 + bkSize CF) := ⟨199, by unfold bkSize; omega⟩
/-- Bank register `PickW.pd`. -/
abbrev kPd : Fin (32 + bkSize CF) := ⟨32, by unfold bkSize; omega⟩
/-- Bank register `PickW.n`. -/
abbrev kN : Fin (32 + bkSize CF) := ⟨33, by unfold bkSize; omega⟩
/-- Bank register `PickW.dd`. -/
abbrev kDd : Fin (32 + bkSize CF) := ⟨34, by unfold bkSize; omega⟩
/-- Bank register `PickW.kind`. -/
abbrev kKind : Fin (32 + bkSize CF) := ⟨35, by unfold bkSize; omega⟩
/-- Bank register `PickW.lo`. -/
abbrev kLo : Fin (32 + bkSize CF) := ⟨36, by unfold bkSize; omega⟩
/-- Bank register `PickW.hi`. -/
abbrev kHi : Fin (32 + bkSize CF) := ⟨37, by unfold bkSize; omega⟩
/-- Bank register `FlagsW.n`. -/
abbrev lN : Fin (32 + bkSize CF) := ⟨32, by unfold bkSize; omega⟩
/-- Bank register `FlagsW.lo`. -/
abbrev lLo : Fin (32 + bkSize CF) := ⟨33, by unfold bkSize; omega⟩
/-- Bank register `FlagsW.hi`. -/
abbrev lHi : Fin (32 + bkSize CF) := ⟨34, by unfold bkSize; omega⟩
/-- Bank register `FlagsW.frontier`. -/
abbrev lFr : Fin (32 + bkSize CF) := ⟨35, by unfold bkSize; omega⟩
/-- Bank register `FlagsW.res`. -/
abbrev lRes : Fin (32 + bkSize CF) := ⟨36, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.pe`. -/
abbrev sPe : Fin (32 + bkSize CF) := ⟨181, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.pL`. -/
abbrev sPL : Fin (32 + bkSize CF) := ⟨182, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.pz`. -/
abbrev sPz : Fin (32 + bkSize CF) := ⟨183, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.pI`. -/
abbrev sPI : Fin (32 + bkSize CF) := ⟨184, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.dd`. -/
abbrev sDd : Fin (32 + bkSize CF) := ⟨185, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.beta`. -/
abbrev sBeta : Fin (32 + bkSize CF) := ⟨186, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.half`. -/
abbrev sHalf : Fin (32 + bkSize CF) := ⟨187, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.frontier`. -/
abbrev sFr : Fin (32 + bkSize CF) := ⟨188, by unfold bkSize; omega⟩
/-- Bank register `SumEqsBasisW.res`. -/
abbrev sRes : Fin (32 + bkSize CF) := ⟨189, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.pL`. -/
abbrev mPL : Fin (32 + bkSize CF) := ⟨166, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.pz`. -/
abbrev mPz : Fin (32 + bkSize CF) := ⟨167, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.dd`. -/
abbrev mDd : Fin (32 + bkSize CF) := ⟨168, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.beta`. -/
abbrev mBeta : Fin (32 + bkSize CF) := ⟨169, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.half`. -/
abbrev mHalf : Fin (32 + bkSize CF) := ⟨170, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.frontier`. -/
abbrev mFr : Fin (32 + bkSize CF) := ⟨171, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.res`. -/
abbrev mRes : Fin (32 + bkSize CF) := ⟨172, by unfold bkSize; omega⟩
/-- Bank register `IsoSumMatW.pI`. -/
abbrev mPI : Fin (32 + bkSize CF) := ⟨173, by unfold bkSize; omega⟩
/-- Bank register `AppendRowsW.pe`. -/
abbrev aPe : Fin (32 + bkSize CF) := ⟨39, by unfold bkSize; omega⟩
/-- Bank register `AppendRowsW.pa`. -/
abbrev aPa : Fin (32 + bkSize CF) := ⟨40, by unfold bkSize; omega⟩
/-- Bank register `AppendRowsW.dd`. -/
abbrev aDd : Fin (32 + bkSize CF) := ⟨41, by unfold bkSize; omega⟩
/-- Bank register `AppendRowsW.frontier`. -/
abbrev aFr : Fin (32 + bkSize CF) := ⟨42, by unfold bkSize; omega⟩
/-- Bank register `AppendRowsW.res`. -/
abbrev aRes : Fin (32 + bkSize CF) := ⟨43, by unfold bkSize; omega⟩

end Regs

/-- **Stage F**: the constants, then `IsotypicW.front` (the generator `z` of the center and the
factors of its minimal polynomial, through the cited code `CF`). -/
def stageF (CF : FactorCode FO) : Code .standard (32 + bkSize CF) := ram[
  one ← #1; zero ← #0;
  fPg ← pm; fDd ← dd; fBeta ← beta; fHalf ← half; fFr ← frontier;
  ⟪(IsotypicW.front CF).rename (bank CF (hF CF))⟫;
  pz ← fPz; pL ← fPL; frontier ← fFr ]

/-- **Stage D**: the dimensions (`DimsW`). -/
def stageD (CF : FactorCode FO) : Code .standard (32 + bkSize CF) := ram[
  dPe ← pe; dPz ← pz; dPL ← pL; dDd ← dd; dBeta ← beta; dHalf ← half; dFr ← frontier;
  ⟪DimsW.program.rename (bank CF (hD CF))⟫;
  pD ← dRes; frontier ← dFr ]

/-- **Stage P**: the dichotomy (`PickW`) and the flags of the selection (`FlagsW`). -/
def stageP (CF : FactorCode FO) : Code .standard (32 + bkSize CF) := ram[
  nn ← *pL; kPd ← pD; kN ← nn; kDd ← dd;
  ⟪PickW.program.rename (bank CF (hP CF))⟫;
  kind ← kKind; lo ← kLo; hi ← kHi;
  lN ← nn; lLo ← lo; lHi ← hi; lFr ← frontier;
  ⟪FlagsW.program.rename (bank CF (hFl CF))⟫;
  pI ← lRes; frontier ← lFr ]

/-- **The balanced case**: the basis of the sum (`SumEqsBasisW`). -/
def balCall (CF : FactorCode FO) : Code .standard (32 + bkSize CF) := ram[
  sPe ← pe; sPL ← pL; sPz ← pz; sPI ← pI; sDd ← dd; sBeta ← beta; sHalf ← half;
  sFr ← frontier;
  ⟪HalvingToolsW.SumEqsBasisW.program.rename (bank CF (hS CF))⟫;
  res ← sRes; frontier ← sFr; tag ← one ]

/-- **The large case**: the product (`IsoSumMatW`) and the equations (`AppendRowsW`). -/
def largeCall (CF : FactorCode FO) : Code .standard (32 + bkSize CF) := ram[
  mPL ← pL; mPz ← pz; mDd ← dd; mBeta ← beta; mHalf ← half; mFr ← frontier; mPI ← pI;
  ⟪HalvingToolsW.IsoSumMatW.program.rename (bank CF (hM CF))⟫;
  t ← mRes; frontier ← mFr;
  aPe ← pe; aPa ← t; aDd ← dd; aFr ← frontier;
  ⟪HalvingToolsW.AppendRowsW.program.rename (bank CF (hA CF))⟫;
  res ← aRes; frontier ← aFr; tag ← zero ]

/-- **The summand of a halving step on the word RAM** (`summandF`). -/
def program (CF : FactorCode FO) : Code .standard (32 + bkSize CF) := ram[
  ⟪stageF CF⟫; ⟪stageD CF⟫; ⟪stageP CF⟫;
  if kind = one then [ ⟪balCall CF⟫ ] else [ ⟪largeCall CF⟫ ] ]

/-- The own registers outside `W` keep their values. -/
def Keeps (CF : FactorCode FO) (x y : Data (32 + bkSize CF))
    (W : List (Fin (32 + bkSize CF))) : Prop :=
  ∀ i : Fin (32 + bkSize CF), i.val < 32 → i ∉ W → y.regs i = x.regs i

set_option maxHeartbeats 16000000 in
/-- **Stage F**: the generator of the center and the factors of its minimal polynomial. -/
theorem stageF_exec (CF : FactorCode FO) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bkSize CF))
    {d : ℕ} {mats : List (Isotypic.Mat d)} {N f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hM : IsoMat.MatListAt w x.mem (x.regs pm) mats f)
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 N)
    (hfit : Fits w (f + IsotypicW.frontAlloc CF mats 1 N)) :
    ∃ y, ExecWithin w (stageF CF) x y (IsotypicW.frontTime CF mats 1 N + 12) ∧
      VecAt w y.mem (y.regs pz) (flatEquiv d (centerGen mats)) (y.regs frontier) ∧
      IntListListAt w y.mem (y.regs pL) (minpolyFactors FO (centerGen mats)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + IsotypicW.frontAlloc CF mats 1 N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      Keeps CF x y [one, zero, pz, pL, frontier] := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := fits_zero w
  unfold stageF
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → r ≠ one → r ≠ zero →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ fPg := Fin.ne_of_val_ne (by show r.val ≠ 32 + (CF.r + 194); omega)
    have n₂ : r ≠ fDd := Fin.ne_of_val_ne (by show r.val ≠ 32 + (CF.r + 195); omega)
    have n₃ : r ≠ fBeta := Fin.ne_of_val_ne (by show r.val ≠ 32 + (CF.r + 196); omega)
    have n₄ : r ≠ fHalf := Fin.ne_of_val_ne (by show r.val ≠ 32 + (CF.r + 197); omega)
    have n₅ : r ≠ fFr := Fin.ne_of_val_ne (by show r.val ≠ 32 + (CF.r + 198); omega)
    subst hx₁
    wram_simp
  have e₁ : x₁.regs fPg = x.regs pm := by subst hx₁; wram_simp
  have e₂ : x₁.regs fDd = d := by subst hx₁; wram_simp [hdd]
  have e₃ : x₁.regs fBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs fHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs fFr = f := by subst hx₁; wram_simp [hf]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have bPg : bank CF (hF CF) (IsotypicW.pg CF) = fPg := Fin.ext (by simp [bank, IsotypicW.pg])
  have bDd : bank CF (hF CF) (IsotypicW.dd CF) = fDd := Fin.ext (by simp [bank, IsotypicW.dd])
  have bBeta : bank CF (hF CF) (IsotypicW.beta CF) = fBeta :=
    Fin.ext (by simp [bank, IsotypicW.beta])
  have bHalf : bank CF (hF CF) (IsotypicW.half CF) = fHalf :=
    Fin.ext (by simp [bank, IsotypicW.half])
  have bFr : bank CF (hF CF) (IsotypicW.frontier CF) = fFr :=
    Fin.ext (by simp [bank, IsotypicW.frontier])
  have bPz : bank CF (hF CF) (IsotypicW.pz CF) = fPz := Fin.ext (by simp [bank, IsotypicW.pz])
  have bPL : bank CF (hF CF) (IsotypicW.pL CF) = fPL := Fin.ext (by simp [bank, IsotypicW.pL])
  obtain ⟨y₁, hy₁, ⟨hz₁, hL₁, hlo₁, hhi₁, hm₁, -⟩, hframe₁⟩ :=
    ExecWithin.rename_post (bank_injective CF (hF CF))
      (IsotypicW.front_exec CF hw (x₁.comap (bank CF (hF CF))) (gens := mats) (D := 1) (N := N)
        (f := f) (by rw [Data.comap_regs, bBeta]; exact e₃) (by rw [Data.comap_regs, bHalf]; exact e₄)
        (by rw [Data.comap_regs, bFr]; exact e₅) (by rw [Data.comap_regs, bDd]; exact e₂)
        (by rw [Data.comap_regs, bPg, Data.comap_mem, e₁, em₁]; exact hM)
        one_pos hint hfit)
  simp only [Data.comap_regs, Data.comap_mem, bPz, bPL, bFr] at hz₁ hL₁ hlo₁ hhi₁ hm₁
  have hz₁' : VecAt w y₁.mem (y₁.regs fPz) (flatEquiv d (centerGen mats)) (y₁.regs fFr) := hz₁
  have hL₁' : IntListListAt w y₁.mem (y₁.regs fPL) (minpolyFactors FO (centerGen mats))
      (y₁.regs fFr) := hL₁
  have hlo₁' : f ≤ y₁.regs fFr := hlo₁
  have hhi₁' : y₁.regs fFr ≤ f + IsotypicW.frontAlloc CF mats 1 N := hhi₁
  have k₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne CF (hF CF) q r hr
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨Z, hZ⟩ : ∃ v, y₁.regs fPz = v := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ v, y₁.regs fPL = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs fFr = v := ⟨_, rfl⟩
  rw [hZ, hF₁] at hz₁'
  rw [hLL, hF₁] at hL₁'
  rw [hF₁] at hlo₁' hhi₁'
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp), x₁zero]
  wram_exec [hZ, hLL, hF₁]
  refine ⟨by wram_simp; exact hz₁', by wram_simp; exact hL₁', by wram_simp; exact hlo₁',
    by wram_simp; exact hhi₁', fun a ha => ?_, by wram_simp [y₁one], by wram_simp [y₁zero],
    fun i hi hW => ?_⟩
  · wram_simp
    rw [hm₁ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi c₁ c₂]

set_option maxHeartbeats 16000000 in
/-- **Stage D**: the dimensions `dimsF FO mats eqs`. -/
theorem stageD_exec (CF : FactorCode FO) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bkSize CF))
    {d : ℕ} {mats : List (Isotypic.Mat d)} {eqs : List (Vec d)} {n b be DE NE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be)
    (hz : VecAt w x.mem (x.regs pz) (flatEquiv d (centerGen mats)) f)
    (hL : IntListListAt w x.mem (x.regs pL) (minpolyFactors FO (centerGen mats)) f)
    (hlen : ∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((centerGen mats ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((centerGen mats ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ minpolyFactors FO (centerGen mats), ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE)
    (hfit : Fits w (f + DimsW.alloc d eqs.length (nFac (FO := FO) mats) n b be
      (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)))) :
    ∃ y, ExecWithin w (stageD CF) x y (DimsW.time d eqs.length (nFac (FO := FO) mats) n b be
        (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) + 10) ∧
      y.regs pD = f ∧ WordsAt y.mem f (dimsF FO mats eqs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + DimsW.alloc d eqs.length (nFac (FO := FO) mats) n b be
        (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps CF x y [pD, frontier] := by
  unfold stageD
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ dPe := Fin.ne_of_val_ne (by show r.val ≠ 192; omega)
    have n₂ : r ≠ dPz := Fin.ne_of_val_ne (by show r.val ≠ 193; omega)
    have n₃ : r ≠ dPL := Fin.ne_of_val_ne (by show r.val ≠ 194; omega)
    have n₄ : r ≠ dDd := Fin.ne_of_val_ne (by show r.val ≠ 195; omega)
    have n₅ : r ≠ dBeta := Fin.ne_of_val_ne (by show r.val ≠ 196; omega)
    have n₆ : r ≠ dHalf := Fin.ne_of_val_ne (by show r.val ≠ 197; omega)
    have n₇ : r ≠ dFr := Fin.ne_of_val_ne (by show r.val ≠ 198; omega)
    subst hx₁
    wram_simp
  have e₁ : x₁.regs dPe = x.regs pe := by subst hx₁; wram_simp
  have e₂ : x₁.regs dPz = x.regs pz := by subst hx₁; wram_simp
  have e₃ : x₁.regs dPL = x.regs pL := by subst hx₁; wram_simp
  have e₄ : x₁.regs dDd = d := by subst hx₁; wram_simp [hdd]
  have e₅ : x₁.regs dBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₆ : x₁.regs dHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₇ : x₁.regs dFr = f := by subst hx₁; wram_simp [hf]
  obtain ⟨y₁, hy₁, hres₁, hW₁, hlo₁, hhi₁, hm₁, -, -, -, -, -, -, hframe₁⟩ :=
    DimsW.exec_rename FO (bank CF (hD CF)) (bank_injective CF (hD CF)) hw x₁ (eqs := eqs)
      (mats := mats) (n := n) (b := b) (be := be) (DE := DE) (NE := NE) (f := f)
      (show x₁.regs dBeta = radix w from e₅) (show x₁.regs dHalf = w / 2 from e₆)
      (show x₁.regs dFr = f from e₇) (show x₁.regs dDd = d from e₄)
      (show VecListAt w x₁.mem (x₁.regs dPe) eqs.get f by rw [e₁, em₁]; exact he) heb
      (show VecAt w x₁.mem (x₁.regs dPz) _ f by rw [e₂, em₁]; exact hz)
      (show IntListListAt w x₁.mem (x₁.regs dPL) _ f by rw [e₃, em₁]; exact hL)
      hlen hbits hcoef hDE hE hfit
  have hres₁' : y₁.regs dRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs dFr = v := ⟨_, rfl⟩
  have hW₁' : WordsAt y₁.mem f (dimsF FO mats eqs) F₁ := hF₁ ▸ hW₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + DimsW.alloc d eqs.length (nFac (FO := FO) mats) n b be
      (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) := hF₁ ▸ hhi₁
  have k₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne CF (hD CF) q r hr
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hres₁', hF₁]
  refine ⟨by simp only [nFac]; omega, by wram_simp, by wram_simp; exact hW₁',
    by wram_simp; exact hlo₁', by wram_simp; exact hhi₁', fun a ha => ?_, fun i hi hW => ?_⟩
  · wram_simp
    rw [hm₁ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨c₁, c₂⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 16000000 in
/-- **Stage P**: the dichotomy on the dimensions and the flags of the selection. -/
theorem stageP_exec (CF : FactorCode FO) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bkSize CF))
    {d : ℕ} {ds : List ℕ} {L : List (List ℤ)} {f : ℕ}
    (hdd : x.regs dd = d) (hf : x.regs frontier = f)
    (hDs : WordsAt x.mem (x.regs pD) ds f) (hL : IntListListAt w x.mem (x.regs pL) L f)
    (hlen : ds.length = L.length)
    (hfit : Fits w (f + 3 * (ds.sum + d) + L.length)) :
    ∃ y, ExecWithin w (stageP CF) x y (PickW.time ds.length + FlagsW.time ds.length + 20) ∧
      PickAt (pickF d ds) (y.regs kind) (y.regs lo) (y.regs hi) ∧ y.regs hi ≤ ds.length ∧
      y.regs pI = f ∧
      WordsAt y.mem f (flagsOf L.length (y.regs lo) (y.regs hi)) (y.regs frontier) ∧
      y.regs frontier = f + L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs nn = L.length ∧ Keeps CF x y [nn, kind, lo, hi, pI, frontier] := by
  have hLn : x.mem (x.regs pL) = L.length := hL.2.1
  have fL : Fits w L.length := hfit.of_le (by omega)
  unfold stageP
  wram_exec [hLn, hdd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → r ≠ nn → x₁.regs r = x.regs r := by
    intro r hr h₁
    have n₁ : r ≠ kPd := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ kN := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ kDd := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    subst hx₁
    wram_simp
  have x₁nn : x₁.regs nn = L.length := by subst hx₁; wram_simp [hLn]
  obtain ⟨y₁, hy₁, hpick₁, hhi₁, hm₁, -, -, -, hframe₁⟩ :=
    PickW.exec_rename (bank CF (hP CF)) (bank_injective CF (hP CF)) hw x₁ (d := d) (f := f)
      (ds := ds)
      (show WordsAt x₁.mem (x₁.regs kPd) ds f by
        have e : x₁.regs kPd = x.regs pD := by subst hx₁; wram_simp
        rw [e, em₁]; exact hDs)
      (show x₁.regs kN = ds.length by subst hx₁; wram_simp [hLn, hlen])
      (show x₁.regs kDd = d by subst hx₁; wram_simp [hdd])
      (hfit.of_le (by omega))
  have k₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne CF (hP CF) q r hr
  obtain ⟨K₁, hK₁⟩ : ∃ v, y₁.regs kKind = v := ⟨_, rfl⟩
  obtain ⟨LO, hLO⟩ : ∃ v, y₁.regs kLo = v := ⟨_, rfl⟩
  obtain ⟨HI, hHI⟩ : ∃ v, y₁.regs kHi = v := ⟨_, rfl⟩
  have hpick₁' : PickAt (pickF d ds) K₁ LO HI := hK₁ ▸ hLO ▸ hHI ▸ hpick₁
  have hhi₁' : HI ≤ ds.length := hHI ▸ hhi₁
  have y₁nn : y₁.regs nn = L.length := by rw [k₁ nn (by simp), x₁nn]
  have y₁fr : y₁.regs frontier = f := by rw [k₁ frontier (by simp), g₁ frontier (by simp) (by simp), hf]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hK₁, hLO, hHI, y₁nn, y₁fr]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → r ≠ kind → r ≠ lo → r ≠ hi →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ lN := Fin.ne_of_val_ne (by show r.val ≠ 32; omega)
    have n₂ : r ≠ lLo := Fin.ne_of_val_ne (by show r.val ≠ 33; omega)
    have n₃ : r ≠ lHi := Fin.ne_of_val_ne (by show r.val ≠ 34; omega)
    have n₄ : r ≠ lFr := Fin.ne_of_val_ne (by show r.val ≠ 35; omega)
    subst hx₂
    wram_simp
  have x₂kind : x₂.regs kind = K₁ := by subst hx₂; wram_simp [hK₁]
  have x₂lo : x₂.regs lo = LO := by subst hx₂; wram_simp [hLO]
  have x₂hi : x₂.regs hi = HI := by subst hx₂; wram_simp [hHI]
  obtain ⟨y₂, hy₂, hres₂, hW₂, hfr₂, hm₂, -, -, -, hframe₂⟩ :=
    FlagsW.exec_rename (bank CF (hFl CF)) (bank_injective CF (hFl CF)) hw x₂ (N := L.length)
      (LO := LO) (HI := HI) (f := f)
      (show x₂.regs lN = L.length by subst hx₂; wram_simp [y₁nn])
      (show x₂.regs lLo = LO by subst hx₂; wram_simp [hLO])
      (show x₂.regs lHi = HI by subst hx₂; wram_simp [hHI])
      (show x₂.regs lFr = f by subst hx₂; wram_simp [y₁fr])
      (hfit.of_le (by omega))
  have k₂ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hframe₂ r fun q => bank_ne CF (hFl CF) q r hr
  have hres₂' : y₂.regs lRes = f := hres₂
  have hfr₂' : y₂.regs lFr = f + L.length := hfr₂
  have hW₂' : WordsAt y₂.mem f (flagsOf L.length LO HI) (f + L.length) := hfr₂' ▸ hW₂
  refine WP.of_execWithin hy₂ ?_
  have y₂kind : y₂.regs kind = K₁ := by rw [k₂ kind (by simp), x₂kind]
  have y₂lo : y₂.regs lo = LO := by rw [k₂ lo (by simp), x₂lo]
  have y₂hi : y₂.regs hi = HI := by rw [k₂ hi (by simp), x₂hi]
  have y₂nn : y₂.regs nn = L.length := by
    rw [k₂ nn (by simp), g₂ nn (by simp) (by simp) (by simp) (by simp), y₁nn]
  wram_exec [hres₂', hfr₂']
  refine ⟨by rw [hlen]; omega, by wram_simp [y₂kind, y₂lo, y₂hi]; exact hpick₁',
    by wram_simp [y₂hi]; exact hhi₁', by wram_simp, by wram_simp [y₂lo, y₂hi]; exact hW₂',
    by wram_simp, fun a ha => ?_, by wram_simp [y₂nn], fun i hi' hW => ?_⟩
  · wram_simp
    rw [hm₂ a ha, em₂, hm₁, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := hW
    wram_simp
    rw [k₂ i hi', g₂ i hi' c₂ c₃ c₄, k₁ i hi', g₁ i hi' c₁]

set_option maxHeartbeats 16000000 in
/-- **The balanced case**: the basis of `T ∩ ⨆_{j ∈ I} E_j` for the selection
`I = List.range' lo (hi - lo)`. -/
theorem balCall_exec (CF : FactorCode FO) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bkSize CF))
    {d : ℕ} {mats : List (Isotypic.Mat d)} {eqs : List (Vec d)} {lo₀ hi₀ n b be DE NE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hone : x.regs one = 1)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be)
    (hz : VecAt w x.mem (x.regs pz) (flatEquiv d (centerGen mats)) f)
    (hL : IntListListAt w x.mem (x.regs pL) (minpolyFactors FO (centerGen mats)) f)
    (hI : WordsAt x.mem (x.regs pI) (flagsOf (nFac (FO := FO) mats) lo₀ hi₀) f) (hlh : lo₀ ≤ hi₀)
    (hlen : ∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((centerGen mats ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((centerGen mats ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ minpolyFactors FO (centerGen mats), ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE)
    (hfit : Fits w (f + HalvingToolsW.SumEqsBasisW.alloc d eqs.length (nFac (FO := FO) mats) n b
      be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)))) :
    ∃ y, ExecWithin w (balCall CF) x y (HalvingToolsW.SumEqsBasisW.time d eqs.length
        (nFac (FO := FO) mats) n b be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) + 12) ∧
      y.regs tag = 1 ∧
      VecListAt w y.mem (y.regs res)
        (eqsBasis (eqs ++ rowsOf (sumMat FO mats (List.range' lo₀ (hi₀ - lo₀))))).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.SumEqsBasisW.alloc d eqs.length (nFac (FO := FO) mats)
        n b be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps CF x y [res, frontier, tag] := by
  unfold balCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ sPe := Fin.ne_of_val_ne (by show r.val ≠ 181; omega)
    have n₂ : r ≠ sPL := Fin.ne_of_val_ne (by show r.val ≠ 182; omega)
    have n₃ : r ≠ sPz := Fin.ne_of_val_ne (by show r.val ≠ 183; omega)
    have n₄ : r ≠ sPI := Fin.ne_of_val_ne (by show r.val ≠ 184; omega)
    have n₅ : r ≠ sDd := Fin.ne_of_val_ne (by show r.val ≠ 185; omega)
    have n₆ : r ≠ sBeta := Fin.ne_of_val_ne (by show r.val ≠ 186; omega)
    have n₇ : r ≠ sHalf := Fin.ne_of_val_ne (by show r.val ≠ 187; omega)
    have n₈ : r ≠ sFr := Fin.ne_of_val_ne (by show r.val ≠ 188; omega)
    subst hx₁
    wram_simp
  have hflags : WordsAt x₁.mem (x₁.regs sPI)
      (IsoSum.flagList (minpolyFactors FO (centerGen mats))
        (Finset.univ.filter fun j : Fin (minpolyFactors FO (centerGen mats)).length =>
          j.val ∈ List.range' lo₀ (hi₀ - lo₀))) f := by
    rw [flagList_range' _ hlh]
    have e : x₁.regs sPI = x.regs pI := by subst hx₁; wram_simp
    rw [e, em₁]
    exact hI
  obtain ⟨y₁, hy₁, -, hK₁, hlo₁, hhi₁, hm₁, -, -, -, -, -, -, -, hframe₁⟩ :=
    HalvingToolsW.SumEqsBasisW.exec_rename (bank CF (hS CF)) (bank_injective CF (hS CF)) hw x₁
      (eqs := eqs) (z := centerGen mats) (L := minpolyFactors FO (centerGen mats))
      (I := Finset.univ.filter fun j => j.val ∈ List.range' lo₀ (hi₀ - lo₀)) (n := n) (b := b)
      (be := be) (DE := DE) (NE := NE) (f := f)
      (show x₁.regs sBeta = radix w by subst hx₁; wram_simp [hbeta])
      (show x₁.regs sHalf = w / 2 by subst hx₁; wram_simp [hhalf])
      (show x₁.regs sFr = f by subst hx₁; wram_simp [hf])
      (show x₁.regs sDd = d by subst hx₁; wram_simp [hdd])
      (show VecListAt w x₁.mem (x₁.regs sPe) eqs.get f by
        have e : x₁.regs sPe = x.regs pe := by subst hx₁; wram_simp
        rw [e, em₁]; exact he) heb
      (show VecAt w x₁.mem (x₁.regs sPz) _ f by
        have e : x₁.regs sPz = x.regs pz := by subst hx₁; wram_simp
        rw [e, em₁]; exact hz)
      (show IntListListAt w x₁.mem (x₁.regs sPL) _ f by
        have e : x₁.regs sPL = x.regs pL := by subst hx₁; wram_simp
        rw [e, em₁]; exact hL)
      hflags hlen hbits hcoef hDE hE hfit
  rw [← HalvingToolsW.eqsBasis_append_sumMat] at hK₁
  obtain ⟨R₁, hR₁⟩ : ∃ v, y₁.regs sRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs sFr = v := ⟨_, rfl⟩
  have hK₁' : VecListAt w y₁.mem R₁
      (eqsBasis (eqs ++ rowsOf (sumMat FO mats (List.range' lo₀ (hi₀ - lo₀))))).get F₁ :=
    hR₁ ▸ hF₁ ▸ hK₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + HalvingToolsW.SumEqsBasisW.alloc d eqs.length (nFac (FO := FO) mats) n b
      be (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) := hF₁ ▸ hhi₁
  have k₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne CF (hS CF) q r hr
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), g₁ one (by simp), hone]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hR₁, hF₁, y₁one]
  refine ⟨by simp only [nFac]; omega, by wram_simp, by wram_simp; exact hK₁',
    by wram_simp; exact hlo₁', by wram_simp; exact hhi₁', fun a ha => ?_, fun i hi hW => ?_⟩
  · wram_simp
    rw [hm₁ a ha, em₁]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨c₁, c₂, c₃⟩ := hW
    wram_simp
    rw [k₁ i hi, g₁ i hi]

set_option maxHeartbeats 16000000 in
/-- **The large case**: the equations `eqs ++ rowsOf (sumMat FO mats I)` of the summand for the
selection `I = List.range' lo (hi - lo)`. -/
theorem largeCall_exec (CF : FactorCode FO) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bkSize CF))
    {d : ℕ} {mats : List (Isotypic.Mat d)} {eqs : List (Vec d)} {lo₀ hi₀ n b DE NE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hzero : x.regs zero = 0)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (hz : VecAt w x.mem (x.regs pz) (flatEquiv d (centerGen mats)) f)
    (hL : IntListListAt w x.mem (x.regs pL) (minpolyFactors FO (centerGen mats)) f)
    (hI : WordsAt x.mem (x.regs pI) (flagsOf (nFac (FO := FO) mats) lo₀ hi₀) f) (hlh : lo₀ ≤ hi₀)
    (hlen : ∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((centerGen mats ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((centerGen mats ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ minpolyFactors FO (centerGen mats), ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE)
    (hfit : Fits w (f + HalvingToolsW.IsoSumMatW.alloc d (nFac (FO := FO) mats) n b
      (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) +
      HalvingToolsW.AppendRowsW.alloc eqs.length d)) :
    ∃ y, ExecWithin w (largeCall CF) x y (HalvingToolsW.IsoSumMatW.time d (nFac (FO := FO) mats)
        n b (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) +
        HalvingToolsW.AppendRowsW.time eqs.length d + 20) ∧
      y.regs tag = 0 ∧
      VecListAt w y.mem (y.regs res)
        (eqs ++ rowsOf (sumMat FO mats (List.range' lo₀ (hi₀ - lo₀)))).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + HalvingToolsW.IsoSumMatW.alloc d (nFac (FO := FO) mats) n b
        (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) +
        HalvingToolsW.AppendRowsW.alloc eqs.length d ∧
      (∀ a < f, y.mem a = x.mem a) ∧ Keeps CF x y [t, res, frontier, tag] := by
  unfold largeCall
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ mPL := Fin.ne_of_val_ne (by show r.val ≠ 166; omega)
    have n₂ : r ≠ mPz := Fin.ne_of_val_ne (by show r.val ≠ 167; omega)
    have n₃ : r ≠ mDd := Fin.ne_of_val_ne (by show r.val ≠ 168; omega)
    have n₄ : r ≠ mBeta := Fin.ne_of_val_ne (by show r.val ≠ 169; omega)
    have n₅ : r ≠ mHalf := Fin.ne_of_val_ne (by show r.val ≠ 170; omega)
    have n₆ : r ≠ mFr := Fin.ne_of_val_ne (by show r.val ≠ 171; omega)
    have n₇ : r ≠ mPI := Fin.ne_of_val_ne (by show r.val ≠ 173; omega)
    subst hx₁
    wram_simp
  have hflags : WordsAt x₁.mem (x₁.regs mPI)
      (IsoSum.flagList (minpolyFactors FO (centerGen mats))
        (Finset.univ.filter fun j : Fin (minpolyFactors FO (centerGen mats)).length =>
          j.val ∈ List.range' lo₀ (hi₀ - lo₀))) f := by
    rw [flagList_range' _ hlh]
    have e : x₁.regs mPI = x.regs pI := by subst hx₁; wram_simp
    rw [e, em₁]
    exact hI
  obtain ⟨y₁, hy₁, hA₁, hlo₁, hhi₁, hm₁, -, -, -, -, -, -, hframe₁⟩ :=
    HalvingToolsW.IsoSumMatW.exec_rename (bank CF (hM CF)) (bank_injective CF (hM CF)) hw x₁
      (z := centerGen mats) (L := minpolyFactors FO (centerGen mats))
      (I := Finset.univ.filter fun j => j.val ∈ List.range' lo₀ (hi₀ - lo₀)) (n := n) (b := b)
      (DE := DE) (NE := NE) (f := f)
      (show x₁.regs mBeta = radix w by subst hx₁; wram_simp [hbeta])
      (show x₁.regs mHalf = w / 2 by subst hx₁; wram_simp [hhalf])
      (show x₁.regs mFr = f by subst hx₁; wram_simp [hf])
      (show x₁.regs mDd = d by subst hx₁; wram_simp [hdd])
      (show VecAt w x₁.mem (x₁.regs mPz) _ f by
        have e : x₁.regs mPz = x.regs pz := by subst hx₁; wram_simp
        rw [e, em₁]; exact hz)
      (show IntListListAt w x₁.mem (x₁.regs mPL) _ f by
        have e : x₁.regs mPL = x.regs pL := by subst hx₁; wram_simp
        rw [e, em₁]; exact hL)
      hflags hlen hbits hcoef hDE hE (hfit.of_le (by simp only [nFac]; omega))
  obtain ⟨A₁, hAA₁⟩ : ∃ v, y₁.regs mRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs mFr = v := ⟨_, rfl⟩
  have hA₁' : VecAt w y₁.mem A₁ (flatEquiv d (IsoSum.sumMat (minpolyFactors FO (centerGen mats))
      (centerGen mats) (Finset.univ.filter fun j => j.val ∈ List.range' lo₀ (hi₀ - lo₀)))) F₁ :=
    hAA₁ ▸ hF₁ ▸ hA₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + HalvingToolsW.IsoSumMatW.alloc d (nFac (FO := FO) mats) n b
      (IsoAlg.wordBits d DE NE (nFac (FO := FO) mats)) := hF₁ ▸ hhi₁
  have k₁ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → y₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun q => bank_ne CF (hM CF) q r hr
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  have y₁pe : y₁.regs pe = x.regs pe := by rw [k₁ pe (by simp), g₁ pe (by simp)]
  have y₁dd : y₁.regs dd = d := by rw [k₁ dd (by simp), g₁ dd (by simp), hdd]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp), g₁ zero (by simp), hzero]
  refine WP.of_execWithin hy₁ ?_
  wram_exec [hAA₁, hF₁, y₁pe, y₁dd]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → r ≠ t → r ≠ frontier →
      x₂.regs r = y₁.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ aPe := Fin.ne_of_val_ne (by show r.val ≠ 39; omega)
    have n₂ : r ≠ aPa := Fin.ne_of_val_ne (by show r.val ≠ 40; omega)
    have n₃ : r ≠ aDd := Fin.ne_of_val_ne (by show r.val ≠ 41; omega)
    have n₄ : r ≠ aFr := Fin.ne_of_val_ne (by show r.val ≠ 42; omega)
    subst hx₂
    wram_simp
  obtain ⟨y₂, hy₂, hres₂, hV₂, hfr₂, hm₂, -, -, -, hframe₂⟩ :=
    HalvingToolsW.AppendRowsW.exec_rename (bank CF (hA CF)) (bank_injective CF (hA CF)) x₂
      (w := w) (eqs := eqs) (A := IsoSum.sumMat (minpolyFactors FO (centerGen mats))
        (centerGen mats) (Finset.univ.filter fun j => j.val ∈ List.range' lo₀ (hi₀ - lo₀)))
      (f := F₁)
      (show x₂.regs aFr = F₁ by subst hx₂; wram_simp)
      (show x₂.regs aDd = d by subst hx₂; wram_simp [y₁dd])
      (show VecListAt w x₂.mem (x₂.regs aPe) eqs.get F₁ by
        have e : x₂.regs aPe = x.regs pe := by subst hx₂; wram_simp [y₁pe]
        rw [e, em₂]
        exact VecListAt.mono_cosets (he.mono_mem m₁) hlo₁')
      (show VecAt w x₂.mem (x₂.regs aPa) _ F₁ by
        have e : x₂.regs aPa = A₁ := by subst hx₂; wram_simp
        rw [e, em₂]; exact hA₁')
      (hfit.of_le (by omega))
  rw [← HalvingToolsW.sumMat_eq_isoSum] at hV₂
  have hres₂' : y₂.regs aRes = F₁ := hres₂
  have hfr₂' : y₂.regs aFr = F₁ + HalvingToolsW.AppendRowsW.alloc eqs.length d := hfr₂
  have hV₂' : VecListAt w y₂.mem F₁ (eqs ++ rowsOf (sumMat FO mats (List.range' lo₀ (hi₀ - lo₀)))).get
      (F₁ + HalvingToolsW.AppendRowsW.alloc eqs.length d) := hfr₂' ▸ hV₂
  have k₂ : ∀ r : Fin (32 + bkSize CF), r.val < 32 → y₂.regs r = x₂.regs r :=
    fun r hr => hframe₂ r fun q => bank_ne CF (hA CF) q r hr
  have y₂zero : y₂.regs zero = 0 := by
    rw [k₂ zero (by simp), g₂ zero (by simp) (by simp) (by simp), y₁zero]
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hres₂', hfr₂', y₂zero]
  refine ⟨by simp only [nFac]; omega, by wram_simp, by wram_simp; exact hV₂',
    by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun i hi hW => ?_⟩
  · wram_simp
    rw [hm₂ a (by omega), em₂, m₁ a ha]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hW
    obtain ⟨c₁, c₂, c₃, c₄⟩ := hW
    wram_simp
    rw [k₂ i hi, g₂ i hi c₁ c₃, k₁ i hi, g₁ i hi]

/-- **The instruction bound of the summand**, for `ne` equations of at most `be` bits and
integral generators with entries at most `N` (the library bounds at the number of factors
`nFac mats`, the cited bound `nSum`, and the bit sizes `bSum1`, `bpSum`; `N` enters only through
bit lengths). -/
def time (CF : FactorCode FO) {d : ℕ} (mats : List (Isotypic.Mat d)) (ne N be : ℕ) : ℕ :=
  IsotypicW.frontTime CF mats 1 N +
    DimsW.time d ne (nFac (FO := FO) mats) (nSum CF mats) (bSum1 CF mats N) be (bpSum CF mats N) +
    PickW.time (nFac (FO := FO) mats) + FlagsW.time (nFac (FO := FO) mats) +
    HalvingToolsW.SumEqsBasisW.time d ne (nFac (FO := FO) mats) (nSum CF mats) (bSum1 CF mats N)
      be (bpSum CF mats N) +
    HalvingToolsW.IsoSumMatW.time d (nFac (FO := FO) mats) (nSum CF mats) (bSum1 CF mats N)
      (bpSum CF mats N) +
    HalvingToolsW.AppendRowsW.time ne d + 120

/-- **The cells allocated by the summand.** -/
def alloc (CF : FactorCode FO) {d : ℕ} (mats : List (Isotypic.Mat d)) (ne N be : ℕ) : ℕ :=
  IsotypicW.frontAlloc CF mats 1 N +
    DimsW.alloc d ne (nFac (FO := FO) mats) (nSum CF mats) (bSum1 CF mats N) be (bpSum CF mats N) +
    3 * ((nFac (FO := FO) mats + 1) * (d + 1)) + nFac (FO := FO) mats +
    HalvingToolsW.SumEqsBasisW.alloc d ne (nFac (FO := FO) mats) (nSum CF mats)
      (bSum1 CF mats N) be (bpSum CF mats N) +
    HalvingToolsW.IsoSumMatW.alloc d (nFac (FO := FO) mats) (nSum CF mats) (bSum1 CF mats N)
      (bpSum CF mats N) +
    HalvingToolsW.AppendRowsW.alloc ne d

set_option maxHeartbeats 64000000 in
/-- **The summand of a halving step on the word RAM** (refines `summandF FO d mats eqs`). With
the matrices `mats` at `pm` (`IsoMat.MatListAt`), integral with entries at most `N`, the
equations `eqs` at `pe` (`VecListAt`, entries of at most `be` bits), both below the frontier `f`,
`d` in `dd`, the radix in `beta`, `w / 2` in `half`, and `f + alloc CF mats |eqs| N be` fitting a
word, the program runs `IsotypicW.front` (through the cited code `CF` of [LLL82]), `DimsW`,
`PickW`, `FlagsW`, and `SumEqsBasisW` or `IsoSumMatW` with `AppendRowsW`, and leaves the flag of
`summandF` in `tag` and its list at `res` (`VecListAt`), within `time CF mats |eqs| N be`
instructions. Memory below `f` and `pm`, `pe`, `dd`, `beta`, `half` are unchanged. -/
theorem exec (CF : FactorCode FO) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bkSize CF)) {d : ℕ}
    {mats : List (Isotypic.Mat d)} {eqs : List (Vec d)} {N be f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hM : IsoMat.MatListAt w x.mem (x.regs pm) mats f)
    (he : VecListAt w x.mem (x.regs pe) eqs.get f)
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 N) (heb : ∀ v ∈ eqs, ∀ j, ratBits (v j) ≤ be)
    (hfit : Fits w (f + alloc CF mats eqs.length N be)) :
    ∃ y, ExecWithin w (program CF) x y (time CF mats eqs.length N be) ∧
      y.regs tag = (if (summandF FO d mats eqs).1 = true then 1 else 0) ∧
      VecListAt w y.mem (y.regs res) (summandF FO d mats eqs).2.get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc CF mats eqs.length N be ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pm = x.regs pm ∧ y.regs pe = x.regs pe ∧
      y.regs dd = d ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have heb' : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be :=
    fun v hv j => summ_num_den_le_of_ratBits_le (heb v hv j)
  obtain ⟨hlen, hbits, hcoef, hDE, hE⟩ := summand_bounds CF mats hint
  obtain ⟨m, hm⟩ : ∃ v, nFac (FO := FO) mats = v := ⟨_, rfl⟩
  obtain ⟨FA, hFA⟩ : ∃ v, IsotypicW.frontAlloc CF mats 1 N = v := ⟨_, rfl⟩
  obtain ⟨DA, hDA⟩ : ∃ v, DimsW.alloc d eqs.length (nFac (FO := FO) mats) (nSum CF mats)
      (bSum1 CF mats N) be (bpSum CF mats N) = v := ⟨_, rfl⟩
  obtain ⟨SA, hSA⟩ : ∃ v, HalvingToolsW.SumEqsBasisW.alloc d eqs.length (nFac (FO := FO) mats)
      (nSum CF mats) (bSum1 CF mats N) be (bpSum CF mats N) = v := ⟨_, rfl⟩
  obtain ⟨IA, hIA⟩ : ∃ v, HalvingToolsW.IsoSumMatW.alloc d (nFac (FO := FO) mats) (nSum CF mats)
      (bSum1 CF mats N) (bpSum CF mats N) = v := ⟨_, rfl⟩
  obtain ⟨AA, hAA⟩ : ∃ v, HalvingToolsW.AppendRowsW.alloc eqs.length d = v := ⟨_, rfl⟩
  have hal : alloc CF mats eqs.length N be =
      FA + DA + 3 * ((m + 1) * (d + 1)) + m + SA + IA + AA := by
    unfold alloc; rw [hFA, hDA, hSA, hIA, hAA, hm]
  rw [hal] at hfit ⊢
  -- stage F
  obtain ⟨y₁, hy₁, hz₁, hL₁, hlo₁, hhi₁, hm₁, y₁one, y₁zero, hk₁⟩ :=
    stageF_exec CF hw x hbeta hhalf hf hdd hM hint (hfit.of_le (by rw [hFA]; omega))
  rw [hFA] at hhi₁
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hz₁ hL₁ hlo₁ hhi₁
  have y₁pe : y₁.regs pe = x.regs pe := hk₁ pe (by simp) (by simp)
  have y₁pm : y₁.regs pm = x.regs pm := hk₁ pm (by simp) (by simp)
  have y₁dd : y₁.regs dd = d := by rw [hk₁ dd (by simp) (by simp), hdd]
  have y₁beta : y₁.regs beta = radix w := by rw [hk₁ beta (by simp) (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [hk₁ half (by simp) (by simp), hhalf]
  have he₁ : VecListAt w y₁.mem (y₁.regs pe) eqs.get F₁ := by
    rw [y₁pe]; exact VecListAt.mono_cosets (he.mono_mem hm₁) hlo₁
  -- stage D
  obtain ⟨y₂, hy₂, hD₂, hW₂, hlo₂, hhi₂, hm₂, hk₂⟩ :=
    stageD_exec CF hw y₁ (eqs := eqs) (mats := mats) (n := nSum CF mats) (b := bSum1 CF mats N)
      (be := be) (DE := deSum CF mats) (NE := neSum CF mats N) (f := F₁) y₁beta y₁half hF₁ y₁dd
      he₁ heb' hz₁ hL₁ hlen hbits hcoef hDE hE (hfit.of_le (by rw [hDA]; omega))
  rw [hDA] at hhi₂
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs frontier = v := ⟨_, rfl⟩
  rw [hF₂] at hW₂ hlo₂ hhi₂
  have y₂pz : y₂.regs pz = y₁.regs pz := hk₂ pz (by simp) (by simp)
  have y₂pL : y₂.regs pL = y₁.regs pL := hk₂ pL (by simp) (by simp)
  have y₂dd : y₂.regs dd = d := by rw [hk₂ dd (by simp) (by simp), y₁dd]
  have hL₂ : IntListListAt w y₂.mem (y₂.regs pL) (minpolyFactors FO (centerGen mats)) F₂ := by
    rw [y₂pL]; exact IsoSum.intListListAt_mono (hL₁.mono_mem hm₂) hlo₂
  have hDs : WordsAt y₂.mem (y₂.regs pD) (dimsF FO mats eqs) F₂ := by rw [hD₂]; exact hW₂
  have hsum := sum_dimsF_le FO mats eqs
  have hlenD : (dimsF FO mats eqs).length = (minpolyFactors FO (centerGen mats)).length :=
    length_dimsF FO mats eqs
  have hmm : (minpolyFactors FO (centerGen mats)).length = m := hm
  have hsd : 3 * ((dimsF FO mats eqs).sum + d) ≤ 3 * ((m + 1) * (d + 1)) := by
    have : (dimsF FO mats eqs).sum ≤ m * d := by rw [← hmm]; exact hsum
    have e : (m + 1) * (d + 1) = m * d + m + d + 1 := by ring
    omega
  -- stage P
  obtain ⟨y₃, hy₃, hpick₃, hhi₃', hpI₃, hI₃, hfr₃, hm₃, -, hk₃⟩ :=
    stageP_exec CF hw y₂ (d := d) (f := F₂) y₂dd hF₂ hDs hL₂ hlenD
      (hfit.of_le (by rw [hmm]; omega))
  rw [hmm] at hfr₃ hI₃
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs frontier = v := ⟨_, rfl⟩
  rw [hF₃] at hI₃ hfr₃
  have y₃pe : y₃.regs pe = x.regs pe := by
    rw [hk₃ pe (by simp) (by simp), hk₂ pe (by simp) (by simp), y₁pe]
  have y₃pm : y₃.regs pm = x.regs pm := by
    rw [hk₃ pm (by simp) (by simp), hk₂ pm (by simp) (by simp), y₁pm]
  have y₃pz : y₃.regs pz = y₁.regs pz := by rw [hk₃ pz (by simp) (by simp), y₂pz]
  have y₃pL : y₃.regs pL = y₁.regs pL := by rw [hk₃ pL (by simp) (by simp), y₂pL]
  have y₃dd : y₃.regs dd = d := by rw [hk₃ dd (by simp) (by simp), y₂dd]
  have y₃beta : y₃.regs beta = radix w := by
    rw [hk₃ beta (by simp) (by simp), hk₂ beta (by simp) (by simp), y₁beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [hk₃ half (by simp) (by simp), hk₂ half (by simp) (by simp), y₁half]
  have y₃one : y₃.regs one = 1 := by
    rw [hk₃ one (by simp) (by simp), hk₂ one (by simp) (by simp), y₁one]
  have y₃zero : y₃.regs zero = 0 := by
    rw [hk₃ zero (by simp) (by simp), hk₂ zero (by simp) (by simp), y₁zero]
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a ha]
  have he₃ : VecListAt w y₃.mem (y₃.regs pe) eqs.get F₃ := by
    rw [y₃pe]
    exact VecListAt.mono_cosets ((he.mono_mem hm₁).mono_mem fun a ha => m₃₁ a (by omega))
      (by omega)
  have hz₃ : VecAt w y₃.mem (y₃.regs pz) (flatEquiv d (centerGen mats)) F₃ := by
    rw [y₃pz]; exact (hz₁.mono_mem m₃₁).mono (by omega)
  have hL₃ : IntListListAt w y₃.mem (y₃.regs pL) (minpolyFactors FO (centerGen mats)) F₃ := by
    rw [y₃pL]; exact IsoSum.intListListAt_mono (hL₁.mono_mem m₃₁) (by omega)
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  unfold program
  refine WP.exists_execWithin ?_
  refine WP.seq ?_
  refine WP.of_execWithin hy₁ ?_
  refine WP.seq ?_
  refine WP.of_execWithin hy₂ ?_
  refine WP.seq ?_
  refine WP.of_execWithin hy₃ ?_
  rcases hp : pickF d (dimsF FO mats eqs) with i | I
  · -- a large summand
    rw [hp] at hpick₃
    obtain ⟨hkind, hlo, hhi⟩ := hpick₃
    have hI₃' : WordsAt y₃.mem (y₃.regs pI) (flagsOf (nFac (FO := FO) mats) (y₃.regs lo)
        (y₃.regs hi)) F₃ := by rw [hpI₃, hm]; exact hI₃
    obtain ⟨y₄, hy₄, htag₄, hV₄, hlo₄, hhi₄, hm₄, hk₄⟩ :=
      largeCall_exec CF hw y₃ (mats := mats) (eqs := eqs) (lo₀ := y₃.regs lo) (hi₀ := y₃.regs hi)
        (n := nSum CF mats) (b := bSum1 CF mats N) (DE := deSum CF mats) (NE := neSum CF mats N)
        (f := F₃) y₃beta y₃half hF₃ y₃dd y₃zero he₃ hz₃ hL₃ hI₃' (by omega) hlen hbits hcoef hDE
        hE (hfit.of_le (by rw [hIA, hAA]; omega))
    rw [hIA, hAA] at hhi₄
    have hV₄' : VecListAt w y₄.mem (y₄.regs res) (summandF FO d mats eqs).2.get
        (y₄.regs frontier) := by
      rw [summandF_of_large hp]
      rw [hlo, hhi, range'_singleton] at hV₄
      exact hV₄
    refine WP.branch_eq (a := 0) (b := 1) hkind y₃one (fun h => absurd h (by omega))
      (fun _ => ?_)
    refine WP.of_execWithin hy₄ ⟨?_, ?_, hV₄', by omega, by omega, fun a ha => ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · unfold time
      rw [length_dimsF]
      simp only [nFac, bpSum]
      omega
    · rw [htag₄, summandF_of_large hp]
      rfl
    · rw [hm₄ a (by omega), hmx a ha]
    · rw [hk₄ pm (by simp) (by simp), y₃pm]
    · rw [hk₄ pe (by simp) (by simp), y₃pe]
    · rw [hk₄ dd (by simp) (by simp), y₃dd]
    · rw [hk₄ beta (by simp) (by simp), y₃beta]
    · rw [hk₄ half (by simp) (by simp), y₃half]
  · -- a balanced selection
    rw [hp] at hpick₃
    obtain ⟨hkind, hlh, hI⟩ := hpick₃
    have hI₃' : WordsAt y₃.mem (y₃.regs pI) (flagsOf (nFac (FO := FO) mats) (y₃.regs lo)
        (y₃.regs hi)) F₃ := by rw [hpI₃, hm]; exact hI₃
    obtain ⟨y₄, hy₄, htag₄, hK₄, hlo₄, hhi₄, hm₄, hk₄⟩ :=
      balCall_exec CF hw y₃ (mats := mats) (eqs := eqs) (lo₀ := y₃.regs lo) (hi₀ := y₃.regs hi)
        (n := nSum CF mats) (b := bSum1 CF mats N) (be := be) (DE := deSum CF mats)
        (NE := neSum CF mats N) (f := F₃) y₃beta y₃half hF₃ y₃dd y₃one he₃ heb' hz₃ hL₃ hI₃' hlh
        hlen hbits hcoef hDE hE (hfit.of_le (by rw [hSA]; omega))
    rw [hSA] at hhi₄
    have hK₄' : VecListAt w y₄.mem (y₄.regs res) (summandF FO d mats eqs).2.get
        (y₄.regs frontier) := by
      rw [summandF_of_balanced hp, hI]
      exact hK₄
    refine WP.branch_eq (a := 1) (b := 1) hkind y₃one (fun _ => ?_) (fun h => absurd rfl h)
    refine WP.of_execWithin hy₄ ⟨?_, ?_, hK₄', by omega, by omega, fun a ha => ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · unfold time
      rw [length_dimsF]
      simp only [nFac, bpSum]
      omega
    · rw [htag₄, summandF_of_balanced hp]
      rfl
    · rw [hm₄ a (by omega), hmx a ha]
    · rw [hk₄ pm (by simp) (by simp), y₃pm]
    · rw [hk₄ pe (by simp) (by simp), y₃pe]
    · rw [hk₄ dd (by simp) (by simp), y₃dd]
    · rw [hk₄ beta (by simp) (by simp), y₃beta]
    · rw [hk₄ half (by simp) (by simp), y₃half]

/-- **The summand on renamed registers.** -/
theorem exec_rename (CF : FactorCode FO) {r w : ℕ} (g : Fin (32 + bkSize CF) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {d : ℕ} {mats : List (Isotypic.Mat d)}
    {eqs : List (Vec d)} {N be f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hM : IsoMat.MatListAt w x.mem (x.regs (g pm)) mats f)
    (he : VecListAt w x.mem (x.regs (g pe)) eqs.get f)
    (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 N) (heb : ∀ v ∈ eqs, ∀ j, ratBits (v j) ≤ be)
    (hfit : Fits w (f + alloc CF mats eqs.length N be)) :
    ∃ y, ExecWithin w ((program CF).rename g) x y (time CF mats eqs.length N be) ∧
      y.regs (g tag) = (if (summandF FO d mats eqs).1 = true then 1 else 0) ∧
      VecListAt w y.mem (y.regs (g res)) (summandF FO d mats eqs).2.get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc CF mats eqs.length N be ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pm) = x.regs (g pm) ∧
      y.regs (g pe) = x.regs (g pe) ∧ y.regs (g dd) = d ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec CF hw (x.comap g) hbeta hhalf hf hdd hM he hint heb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-- **The bits of the output** for integral generators with entries at most `N` and equations of
at most `be` bits: at most `outBits d |eqs| be (bpSum CF mats N)` (the `be` of the next step). -/
theorem ratBits_out_le (CF : FactorCode FO) {d : ℕ} (mats : List (Isotypic.Mat d))
    (eqs : List (Vec d)) {N be : ℕ} (hint : ∀ X ∈ mats, IsoAlg.Scaled X 1 N)
    (heb : ∀ v ∈ eqs, ∀ j, ratBits (v j) ≤ be) :
    ∀ v ∈ (summandF FO d mats eqs).2, ∀ j,
      ratBits (v j) ≤ outBits d eqs.length be (bpSum CF mats N) := by
  obtain ⟨-, -, -, hDE, hE⟩ := summand_bounds CF mats hint
  exact ratBits_summandF_le FO mats eqs (fun v hv j => summ_num_den_le_of_ratBits_le (heb v hv j))
    hDE hE

end SummandW

end SingleExponentialLIP.WordRAM.Lemma16W
