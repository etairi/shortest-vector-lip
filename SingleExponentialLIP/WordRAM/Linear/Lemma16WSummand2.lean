import SingleExponentialLIP.WordRAM.Linear.Lemma16WSummand

/-!
# Lemma 16 on the word RAM: the dimensions of the summands

The halving step of Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors* (Lemma 14, Section 5.1) applies the dichotomy `pickF` to the dimensions
`dimsF FO mats eqs` of the intersections `T ∩ E_j` of `T` (equations `eqs`) with the ambient
isotypic summands `E_j` of Lemma 15 (`Algorithm/BalancedSplitF.lean`). This file computes them on
the word RAM. No numbered statement of the paper is proved here.

* `dimsF_le`: every dimension is at most `d`.
* `DimsW` (192 registers; `FlagsW` and `HalvingToolsW.SumEqsBasisW` in the bank `0, …, 159`): from
  the generator `z = centerGen mats` of the center (flattened `VecAt`) and the factors
  `minpolyFactors FO z` of its minimal polynomial (`IntListListAt`), as written by
  `IsotypicW.front`, and the equations `eqs` (`VecListAt`), the word array `dimsF FO mats eqs` at
  the frontier: for each factor `j`, the flags of `{j}` (`FlagsW`), the basis of
  `T ∩ E_j` (`SumEqsBasisW.exec_rename`, through `HalvingToolsW.eqsBasis_append_sumMat`) and its
  length. `time d ne m n b be bP = m (FlagsW.time m + SumEqsBasisW.time d ne m n b be bP + 32) + 10`,
  `alloc d ne m n b be bP = m + m (m + SumEqsBasisW.alloc d ne m n b be bP)`. No cited code is
  called; the array is reserved first and each cell is written once.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF

/-! ### Level F -/

section LevelF

/-- The basis of a subspace of `ℚ^d` has at most `d` vectors. -/
theorem length_eqsBasis_le {d : ℕ} (eqs : List (Vec d)) : (eqsBasis eqs).length ≤ d := by
  rw [length_eqsBasis]
  exact (Submodule.finrank_le _).trans (by simp)

/-- **Every dimension is at most `d`.** -/
theorem dimsF_le (FO : FactorOracle) {d : ℕ} (mats : List (Isotypic.Mat d)) (eqs : List (Vec d)) :
    ∀ x ∈ dimsF FO mats eqs, x ≤ d := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact length_eqsBasis_le _

/-- The number of dimensions is the number of factors. -/
theorem length_dimsF (FO : FactorOracle) {d : ℕ} (mats : List (Isotypic.Mat d))
    (eqs : List (Vec d)) :
    (dimsF FO mats eqs).length = (minpolyFactors FO (centerGen mats)).length := by
  simp [dimsF]

/-- The dimensions, entry by entry. -/
theorem getD_dimsF (FO : FactorOracle) {d : ℕ} (mats : List (Isotypic.Mat d))
    (eqs : List (Vec d)) {j : ℕ} (hj : j < (minpolyFactors FO (centerGen mats)).length) :
    (dimsF FO mats eqs).getD j 0 = (eqsBasis (eqs ++ rowsOf (sumMat FO mats [j]))).length := by
  unfold dimsF
  rw [List.getD_map_range _ _ hj]

/-- The sum of the dimensions is at most `m d`. -/
theorem sum_dimsF_le (FO : FactorOracle) {d : ℕ} (mats : List (Isotypic.Mat d))
    (eqs : List (Vec d)) :
    (dimsF FO mats eqs).sum ≤ (minpolyFactors FO (centerGen mats)).length * d := by
  have h := List.sum_le_length_nsmul (dimsF FO mats eqs) d (dimsF_le FO mats eqs)
  rw [length_dimsF, smul_eq_mul] at h
  exact h

/-- **The flags of the single index `j`** are those of `{j}` (`IsoSum.flagList`). -/
theorem flagList_singleton (L : List (List ℤ)) (j : ℕ) :
    IsoSum.flagList L (Finset.univ.filter fun j' : Fin L.length => j'.val ∈ [j]) =
      flagsOf L.length j (j + 1) := by
  have h := flagList_range' L (Nat.le_succ j)
  rw [range'_singleton] at h
  exact h

end LevelF

/-! ### `DimsW` -/

namespace DimsW

/-- Input: the equations `eqs` (`VecListAt`; preserved). -/
abbrev pe : Fin 192 := 160
/-- Input: the flattened generator `z` of the center (`VecAt`; preserved). -/
abbrev pz : Fin 192 := 161
/-- Input: the factors of the minimal polynomial of `z` (`IntListListAt`; preserved). -/
abbrev pL : Fin 192 := 162
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 192 := 163
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 192 := 164
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 192 := 165
/-- The frontier. -/
abbrev frontier : Fin 192 := 166
/-- Output: the address of the dimensions (`WordsAt`), the initial frontier. -/
abbrev res : Fin 192 := 167
/-- The number of factors. -/
abbrev nn : Fin 192 := 168
/-- Loop index. -/
abbrev jj : Fin 192 := 169
/-- Address scratch. -/
abbrev a : Fin 192 := 170
/-- Scratch. -/
abbrev t : Fin 192 := 171
/-- Constant one. -/
abbrev one : Fin 192 := 172
/-- The address of the flags. -/
abbrev pI : Fin 192 := 173
/-- `jj + 1`. -/
abbrev j1 : Fin 192 := 174
/-- Bank register `FlagsW.n`. -/
abbrev fN : Fin 192 := 0
/-- Bank register `FlagsW.lo`. -/
abbrev fLo : Fin 192 := 1
/-- Bank register `FlagsW.hi`. -/
abbrev fHi : Fin 192 := 2
/-- Bank register `FlagsW.frontier`. -/
abbrev fFr : Fin 192 := 3
/-- Bank register `FlagsW.res`. -/
abbrev fRes : Fin 192 := 4
/-- Bank register `SumEqsBasisW.pe`. -/
abbrev sPe : Fin 192 := 149
/-- Bank register `SumEqsBasisW.pL`. -/
abbrev sPL : Fin 192 := 150
/-- Bank register `SumEqsBasisW.pz`. -/
abbrev sPz : Fin 192 := 151
/-- Bank register `SumEqsBasisW.pI`. -/
abbrev sPI : Fin 192 := 152
/-- Bank register `SumEqsBasisW.dd`. -/
abbrev sDd : Fin 192 := 153
/-- Bank register `SumEqsBasisW.beta`. -/
abbrev sBeta : Fin 192 := 154
/-- Bank register `SumEqsBasisW.half`. -/
abbrev sHalf : Fin 192 := 155
/-- Bank register `SumEqsBasisW.frontier`. -/
abbrev sFr : Fin 192 := 156
/-- Bank register `SumEqsBasisW.res`. -/
abbrev sRes : Fin 192 := 157

/-- Factor `j`: the flags of `{j}`, the basis of `T ∩ E_j`, its length into the array. -/
def body : Code .standard 192 := ram[
  j1 ← jj + one;
  fN ← nn; fLo ← jj; fHi ← j1; fFr ← frontier;
  ⟪FlagsW.program.rename (natBank (k := 10) (n := 192) (by norm_num))⟫;
  pI ← fRes; frontier ← fFr;
  sPe ← pe; sPL ← pL; sPz ← pz; sPI ← pI; sDd ← dd; sBeta ← beta; sHalf ← half;
  sFr ← frontier;
  ⟪HalvingToolsW.SumEqsBasisW.program.rename (natBank (k := 160) (n := 192) (by norm_num))⟫;
  frontier ← sFr; t ← sRes; t ← *t;
  a ← res + jj; *a ← t; jj ← jj + one ]

/-- **The dimensions `dimsF`** at the frontier: the array, then one factor after the other. -/
def program : Code .standard 192 := ram[
  one ← #1; nn ← *pL; res ← frontier; t ← res + nn; frontier ← t; jj ← #0;
  while jj < nn do [ ⟪body⟫ ] ]

/-- The instruction bound, for `m` factors (the other arguments as for `SumEqsBasisW`). -/
def time (d ne m n b be bP : ℕ) : ℕ :=
  m * (FlagsW.time m + HalvingToolsW.SumEqsBasisW.time d ne m n b be bP + 32) + 10

/-- The cells allocated. -/
def alloc (d ne m n b be bP : ℕ) : ℕ :=
  m + m * (m + HalvingToolsW.SumEqsBasisW.alloc d ne m n b be bP)

/-- The registers changed by an iteration. -/
def loopRegs : List (Fin 192) := [frontier, jj, a, t, pI, j1]

/-- The invariant after `j₀` factors. -/
def Inv (x₁ : Data 192) (FO : FactorOracle) {d : ℕ} (mats : List (Isotypic.Mat d))
    (eqs : List (Vec d)) (f m A : ℕ) (j₀ : ℕ) (y : Data 192) : Prop :=
  (∀ r : Fin 192, 160 ≤ r.val → r ∉ loopRegs → y.regs r = x₁.regs r) ∧
    f + m ≤ y.regs frontier ∧ y.regs frontier ≤ f + m + j₀ * A ∧
    (∀ c < f, y.mem c = x₁.mem c) ∧
    ∀ j' < j₀, y.mem (f + j') = (dimsF FO mats eqs).getD j' 0

/-- `loopRegs` membership, decided. -/
theorem not_mem_loopRegs {r : Fin 192} (h : r ∉ loopRegs) :
    r ≠ frontier ∧ r ≠ jj ∧ r ≠ a ∧ r ≠ t ∧ r ≠ pI ∧ r ≠ j1 := by
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

set_option maxHeartbeats 32000000 in
/-- **One factor.** -/
theorem body_step (FO : FactorOracle) {w : ℕ} (hw : 2 ≤ w) {x₁ : Data 192} {d : ℕ}
    {eqs : List (Vec d)} {mats : List (Mat d)} {m n b be DE NE f : ℕ}
    (hm : (minpolyFactors FO (centerGen mats)).length = m)
    (hbeta : x₁.regs beta = radix w) (hhalf : x₁.regs half = w / 2) (hdd : x₁.regs dd = d)
    (hres : x₁.regs res = f) (hnn : x₁.regs nn = m) (hone : x₁.regs one = 1)
    (he : VecListAt w x₁.mem (x₁.regs pe) eqs.get f)
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be)
    (hz : VecAt w x₁.mem (x₁.regs pz) (flatEquiv d (centerGen mats)) f)
    (hL : IntListListAt w x₁.mem (x₁.regs pL) (minpolyFactors FO (centerGen mats)) f)
    (hlen : ∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((centerGen mats ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((centerGen mats ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ minpolyFactors FO (centerGen mats), ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE)
    (hfit : Fits w (f + alloc d eqs.length m n b be (IsoAlg.wordBits d DE NE m)))
    (y : Data 192)
    (hy : Inv x₁ FO mats eqs f m
      (m + HalvingToolsW.SumEqsBasisW.alloc d eqs.length m n b be (IsoAlg.wordBits d DE NE m))
      (y.regs jj) y)
    (hlt : y.regs jj < m) :
    ∃ z, ExecWithin w body y z
        (FlagsW.time m + HalvingToolsW.SumEqsBasisW.time d eqs.length m n b be
          (IsoAlg.wordBits d DE NE m) + 30) ∧
      Inv x₁ FO mats eqs f m
        (m + HalvingToolsW.SumEqsBasisW.alloc d eqs.length m n b be (IsoAlg.wordBits d DE NE m))
        (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨SA, hSA⟩ : ∃ v, HalvingToolsW.SumEqsBasisW.alloc d eqs.length m n b be
      (IsoAlg.wordBits d DE NE m) = v := ⟨_, rfl⟩
  have hal : alloc d eqs.length m n b be (IsoAlg.wordBits d DE NE m) = m + m * (m + SA) := by
    unfold alloc; rw [hSA]
  rw [hSA] at hy ⊢
  rw [hal] at hfit
  obtain ⟨j₀, hj₀⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hj₀] at hy hlt ⊢
  obtain ⟨hk, hlo, hhi, hmem, hcells⟩ := hy
  have ype : y.regs pe = x₁.regs pe := hk pe (by decide) (by decide)
  have ypz : y.regs pz = x₁.regs pz := hk pz (by decide) (by decide)
  have ypL : y.regs pL = x₁.regs pL := hk pL (by decide) (by decide)
  have ydd : y.regs dd = d := by rw [hk dd (by decide) (by decide), hdd]
  have ybeta : y.regs beta = radix w := by rw [hk beta (by decide) (by decide), hbeta]
  have yhalf : y.regs half = w / 2 := by rw [hk half (by decide) (by decide), hhalf]
  have yres : y.regs res = f := by rw [hk res (by decide) (by decide), hres]
  have ynn : y.regs nn = m := by rw [hk nn (by decide) (by decide), hnn]
  have yone : y.regs one = 1 := by rw [hk one (by decide) (by decide), hone]
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hlo hhi
  have hjA : j₀ * (m + SA) + (m + SA) ≤ m * (m + SA) := by
    have := Nat.mul_le_mul_right (m + SA) (show j₀ + 1 ≤ m by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hF₁ : F + m + SA ≤ f + m + m * (m + SA) := by omega
  have fj : Fits w (j₀ + 1) := hfit.of_le (by omega)
  have fa : Fits w (f + j₀) := hfit.of_le (by omega)
  have hfF : f ≤ F := by omega
  unfold body
  wram_exec [hj₀, yone, ynn, hF]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  wram_call (FlagsW.exec hw (x₂.comap (natBank (k := 10) (n := 192) (by norm_num)))
      (N := m) (LO := j₀) (HI := j₀ + 1) (f := F)
      (by show x₂.regs fN = m; subst hx₂; wram_simp [ynn])
      (by show x₂.regs fLo = j₀; subst hx₂; wram_simp [hj₀])
      (by show x₂.regs fHi = j₀ + 1; subst hx₂; wram_simp)
      (by show x₂.regs fFr = F; subst hx₂; wram_simp [hF])
      (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hW₂, hfr₂, hm₂, -, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs fRes = F := hres₂
  have hfr₂' : y₂.regs fFr = F + m := hfr₂
  have hW₂' : WordsAt y₂.mem F (flagsOf m j₀ (j₀ + 1)) (F + m) := hfr₂' ▸ hW₂
  have k₂ : ∀ q : Fin 192, 10 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hm₂ c hc, em₂]
  have y₂pe : y₂.regs pe = x₁.regs pe := by rw [k₂ pe (by decide)]; subst hx₂; wram_simp [ype]
  have y₂pz : y₂.regs pz = x₁.regs pz := by rw [k₂ pz (by decide)]; subst hx₂; wram_simp [ypz]
  have y₂pL : y₂.regs pL = x₁.regs pL := by rw [k₂ pL (by decide)]; subst hx₂; wram_simp [ypL]
  have y₂dd : y₂.regs dd = d := by rw [k₂ dd (by decide)]; subst hx₂; wram_simp [ydd]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide)]; subst hx₂; wram_simp [ybeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide)]; subst hx₂; wram_simp [yhalf]
  wram_exec [hres₂', hfr₂', y₂pe, y₂pz, y₂pL, y₂dd, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hflags : WordsAt x₃.mem F (IsoSum.flagList (minpolyFactors FO (centerGen mats))
      (Finset.univ.filter fun j' : Fin (minpolyFactors FO (centerGen mats)).length =>
        j'.val ∈ [j₀])) (F + m) := by
    rw [flagList_singleton, hm, em₃]; exact hW₂'
  have hmF : ∀ c < f, y₂.mem c = x₁.mem c := fun c hc => by rw [m₂ c (by omega), hmem c hc]
  have hfitS : Fits w (F + m + HalvingToolsW.SumEqsBasisW.alloc d eqs.length
      (minpolyFactors FO (centerGen mats)).length n b be
      (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length)) := by
    rw [hm, hSA]; exact hfit.of_le (by omega)
  wram_call (HalvingToolsW.SumEqsBasisW.exec_rename
      (natBank (k := 160) (n := 192) (by norm_num)) (natBank_injective _) hw x₃
      (eqs := eqs) (z := centerGen mats) (L := minpolyFactors FO (centerGen mats))
      (I := Finset.univ.filter fun j' => j'.val ∈ [j₀]) (n := n) (b := b) (be := be)
      (DE := DE) (NE := NE) (f := F + m)
      (by show x₃.regs sBeta = radix w; subst hx₃; wram_simp)
      (by show x₃.regs sHalf = w / 2; subst hx₃; wram_simp)
      (by show x₃.regs sFr = F + m; subst hx₃; wram_simp)
      (by show x₃.regs sDd = d; subst hx₃; wram_simp)
      (by show VecListAt w x₃.mem (x₃.regs sPe) eqs.get (F + m)
          have e : x₃.regs sPe = x₁.regs pe := by subst hx₃; wram_simp
          rw [e, em₃]
          exact VecListAt.mono_cosets (he.mono_mem hmF) (by omega))
      heb
      (by show VecAt w x₃.mem (x₃.regs sPz) _ (F + m)
          have e : x₃.regs sPz = x₁.regs pz := by subst hx₃; wram_simp
          rw [e, em₃]
          exact (hz.mono_mem hmF).mono (by omega))
      (by show IntListListAt w x₃.mem (x₃.regs sPL) _ (F + m)
          have e : x₃.regs sPL = x₁.regs pL := by subst hx₃; wram_simp
          rw [e, em₃]
          exact IsoSum.intListListAt_mono (hL.mono_mem hmF) (by omega))
      (by show WordsAt x₃.mem (x₃.regs sPI) _ (F + m)
          have e : x₃.regs sPI = F := by subst hx₃; wram_simp
          rw [e]
          exact hflags)
      hlen hbits hcoef hDE hE hfitS)
    with y₃ ⟨hlo₃R, hK₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -, hout₃⟩
  rw [← HalvingToolsW.eqsBasis_append_sumMat] at hK₃
  rw [hm, hSA] at hhi₃
  obtain ⟨R₃, hR₃⟩ : ∃ v, y₃.regs sRes = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs sFr = v := ⟨_, rfl⟩
  have hK₃' : VecListAt w y₃.mem R₃ (eqsBasis (eqs ++ rowsOf (sumMat FO mats [j₀]))).get F₃ :=
    hR₃ ▸ hF₃ ▸ hK₃
  have hlo₃' : F + m ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F + m + SA := hF₃ ▸ hhi₃
  have hlenR : y₃.mem R₃ = (dimsF FO mats eqs).getD j₀ 0 := by
    rw [hK₃'.2.1, getD_dimsF FO mats eqs (by omega)]
  have m₃ : ∀ c < F + m, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have k₃ : ∀ q : Fin 192, 160 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ hq)
  have y₃res : y₃.regs res = f := by
    rw [k₃ res (by decide)]; subst hx₃; wram_simp; rw [k₂ res (by decide)]; subst hx₂
    wram_simp [yres]
  have fR : Fits w R₃ := hfit.of_le (by have := hK₃'.1; omega)
  have fv : Fits w (y₃.mem R₃) := by
    rw [hK₃'.2.1]
    exact hfit.of_le (by have := hK₃'.1; omega)
  have hfinal : F₃ ≤ f + m + (j₀ + 1) * (m + SA) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have y₃jj : y₃.regs jj = j₀ := by
    rw [k₃ jj (by decide)]; subst hx₃; wram_simp; rw [k₂ jj (by decide)]; subst hx₂
    wram_simp [hj₀]
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by decide)]; subst hx₃; wram_simp; rw [k₂ one (by decide)]; subst hx₂
    wram_simp [yone]
  wram_exec [hR₃, hF₃, y₃res, hlenR, y₃jj, y₃one]
  refine ⟨by simp only [hm]; omega, ⟨fun r hr hr' => ?_, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
  · obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := not_mem_loopRegs hr'
    have q₁ : r ≠ sPe := Fin.ne_of_val_ne (by show r.val ≠ 149; omega)
    have q₂ : r ≠ sPL := Fin.ne_of_val_ne (by show r.val ≠ 150; omega)
    have q₃ : r ≠ sPz := Fin.ne_of_val_ne (by show r.val ≠ 151; omega)
    have q₄ : r ≠ sPI := Fin.ne_of_val_ne (by show r.val ≠ 152; omega)
    have q₅ : r ≠ sDd := Fin.ne_of_val_ne (by show r.val ≠ 153; omega)
    have q₆ : r ≠ sBeta := Fin.ne_of_val_ne (by show r.val ≠ 154; omega)
    have q₇ : r ≠ sHalf := Fin.ne_of_val_ne (by show r.val ≠ 155; omega)
    have q₈ : r ≠ sFr := Fin.ne_of_val_ne (by show r.val ≠ 156; omega)
    have p₁ : r ≠ fN := Fin.ne_of_val_ne (by show r.val ≠ 0; omega)
    have p₂ : r ≠ fLo := Fin.ne_of_val_ne (by show r.val ≠ 1; omega)
    have p₃ : r ≠ fHi := Fin.ne_of_val_ne (by show r.val ≠ 2; omega)
    have p₄ : r ≠ fFr := Fin.ne_of_val_ne (by show r.val ≠ 3; omega)
    wram_simp
    rw [k₃ r hr]
    subst hx₃
    wram_simp
    rw [k₂ r (by omega)]
    subst hx₂
    wram_simp
    exact hk r hr hr'
  · have hne : c ≠ f + j₀ := by omega
    wram_simp [hne]
    rw [m₃ c (by omega), m₂ c (by omega), hmem c hc]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
    · have hne : f + j' ≠ f + j₀ := by omega
      wram_simp [hne]
      rw [m₃ _ (by omega), m₂ _ (by omega)]
      exact hcells j' hj''
    · wram_simp

set_option maxHeartbeats 16000000 in
/-- **The dimensions of the summands on the word RAM** (refines `dimsF FO mats eqs`). With the
equations `eqs` at `pe` (`VecListAt`, entries within `2^be`), the flattened generator
`z = centerGen mats` at `pz` (`VecAt`) and the factors `minpolyFactors FO z` at `pL`
(`IntListListAt`), all below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in `half`,
the bounds of `SumEqsBasisW` (`hlen`, `hbits`, `hcoef`, `hE`), and `f + alloc …` fitting a word,
the program writes the word array `dimsF FO mats eqs` at `f` (`res = f`), within `time …`
instructions. Memory below `f` and the input registers are unchanged. -/
theorem exec (FO : FactorOracle) {w : ℕ} (hw : 2 ≤ w) (x : Data 192) {d : ℕ}
    {eqs : List (Vec d)} {mats : List (Mat d)} {n b be DE NE f : ℕ}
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
    (hfit : Fits w (f + alloc d eqs.length (minpolyFactors FO (centerGen mats)).length n b be
      (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length))) :
    ∃ y, ExecWithin w program x y (time d eqs.length (minpolyFactors FO (centerGen mats)).length
        n b be (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length)) ∧
      y.regs res = f ∧ WordsAt y.mem f (dimsF FO mats eqs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc d eqs.length (minpolyFactors FO (centerGen mats)).length n b be
        (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pe = x.regs pe ∧ y.regs pz = x.regs pz ∧
      y.regs pL = x.regs pL ∧ y.regs dd = d ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨m, hm⟩ : ∃ v, (minpolyFactors FO (centerGen mats)).length = v := ⟨_, rfl⟩
  rw [hm] at hfit ⊢
  obtain ⟨SA, hSA⟩ : ∃ v, HalvingToolsW.SumEqsBasisW.alloc d eqs.length m n b be
      (IsoAlg.wordBits d DE NE m) = v := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ v, HalvingToolsW.SumEqsBasisW.time d eqs.length m n b be
      (IsoAlg.wordBits d DE NE m) = v := ⟨_, rfl⟩
  have hal : alloc d eqs.length m n b be (IsoAlg.wordBits d DE NE m) = m + m * (m + SA) := by
    unfold alloc; rw [hSA]
  have hti : time d eqs.length m n b be (IsoAlg.wordBits d DE NE m) =
      m * (FlagsW.time m + ST + 32) + 10 := by
    unfold time; rw [hST]
  have hpLm : x.mem (x.regs pL) = m := by rw [hL.2.1, hm]
  have f₁ : Fits w 1 := fits_one (by omega)
  have f₀ : Fits w 0 := fits_zero w
  have fm : Fits w (f + m) := hfit.of_le (by rw [hal]; omega)
  have hfit' : Fits w (f + alloc d eqs.length m n b be (IsoAlg.wordBits d DE NE m)) := hfit
  rw [hal] at hfit
  unfold program
  wram_exec [hpLm, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have x₁res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have x₁nn : x₁.regs nn = m := by subst hx₁; wram_simp [hpLm]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁jj : x₁.regs jj = 0 := by subst hx₁; wram_simp
  have x₁fr : x₁.regs frontier = f + m := by subst hx₁; wram_simp [hf, hpLm]
  have x₁pe : x₁.regs pe = x.regs pe := by subst hx₁; wram_simp
  have x₁pz : x₁.regs pz = x.regs pz := by subst hx₁; wram_simp
  have x₁pL : x₁.regs pL = x.regs pL := by subst hx₁; wram_simp
  have x₁dd : x₁.regs dd = d := by subst hx₁; wram_simp [hdd]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hI₁ : Inv x₁ FO mats eqs f m (m + SA) (x₁.regs jj) x₁ := by
    rw [x₁jj]
    exact ⟨fun _ _ _ => rfl, by omega, by omega, fun _ _ => rfl,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  have hbody := body_step FO hw (x₁ := x₁) (eqs := eqs) (mats := mats) (n := n) (b := b)
    (be := be) (DE := DE) (NE := NE) (f := f) hm x₁beta x₁half x₁dd x₁res x₁nn x₁one
    (by rw [x₁pe, em₁]; exact he) heb (by rw [x₁pz, em₁]; exact hz) (by rw [x₁pL, em₁]; exact hL)
    hlen hbits hcoef hDE hE hfit'
  rw [hSA, hST] at hbody
  obtain ⟨y₂, hy₂, ⟨hk₂, hlo₂, hhi₂, hmem₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := jj) (limit := nn) (body := body) (N := m)
      (T := FlagsW.time m + ST + 30) (Inv x₁ FO mats eqs f m (m + SA))
      (fun y hy => by rw [hy.1 nn (by decide) (by decide), x₁nn]) hbody
      (by rw [x₁jj]; exact Nat.zero_le _) hI₁
  rw [x₁jj, Nat.sub_zero] at hy₂
  have hlenD : (dimsF FO mats eqs).length = m := by rw [length_dimsF, hm]
  refine WP.of_execWithin hy₂ ⟨by
      rw [hti, show FlagsW.time m + ST + 30 + 2 = FlagsW.time m + ST + 32 by omega]; omega, ?_, ⟨by rw [hlenD]; omega, fun a' ha' => ?_⟩,
    by omega, by rw [hal]; omega, fun a' ha' => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk₂ res (by decide) (by decide), x₁res]
  · rw [hlenD] at ha'
    exact hcells₂ a' ha'
  · rw [hmem₂ a' ha', em₁]
  · rw [hk₂ pe (by decide) (by decide), x₁pe]
  · rw [hk₂ pz (by decide) (by decide), x₁pz]
  · rw [hk₂ pL (by decide) (by decide), x₁pL]
  · rw [hk₂ dd (by decide) (by decide), x₁dd]
  · rw [hk₂ beta (by decide) (by decide), x₁beta]
  · rw [hk₂ half (by decide) (by decide), x₁half]

/-- **The dimensions on renamed registers.** -/
theorem exec_rename (FO : FactorOracle) {r w : ℕ} (g : Fin 192 → Fin r) (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r) {d : ℕ} {eqs : List (Vec d)} {mats : List (Mat d)}
    {n b be DE NE f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (he : VecListAt w x.mem (x.regs (g pe)) eqs.get f)
    (heb : ∀ v ∈ eqs, ∀ j, (v j).num.natAbs ≤ 2 ^ be ∧ (v j).den ≤ 2 ^ be)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d (centerGen mats)) f)
    (hL : IntListListAt w x.mem (x.regs (g pL)) (minpolyFactors FO (centerGen mats)) f)
    (hlen : ∀ l ∈ minpolyFactors FO (centerGen mats), l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((centerGen mats ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((centerGen mats ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ minpolyFactors FO (centerGen mats), ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE)
    (hE : ∀ l ∈ minpolyFactors FO (centerGen mats), IsoAlg.Scaled (evalZ l (centerGen mats)) DE NE)
    (hfit : Fits w (f + alloc d eqs.length (minpolyFactors FO (centerGen mats)).length n b be
      (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time d eqs.length (minpolyFactors FO (centerGen mats)).length n b be
          (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length)) ∧
      y.regs (g res) = f ∧ WordsAt y.mem f (dimsF FO mats eqs) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d eqs.length (minpolyFactors FO (centerGen mats)).length
        n b be (IsoAlg.wordBits d DE NE (minpolyFactors FO (centerGen mats)).length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pe) = x.regs (g pe) ∧
      y.regs (g pz) = x.regs (g pz) ∧ y.regs (g pL) = x.regs (g pL) ∧ y.regs (g dd) = d ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec FO hw (x.comap g) hbeta hhalf hf hdd he heb hz hL hlen hbits
      hcoef hDE hE hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end DimsW

end SingleExponentialLIP.WordRAM.Lemma16W
