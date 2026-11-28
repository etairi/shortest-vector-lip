import SingleExponentialLIP.Cost.BSBounds
import SingleExponentialLIP.Algorithm.BalancedSplitF
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter3

/-!
# Lemma 16's heights, part 2: the equations of the isotypic summands

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(Section 5.1) computes `T ∩ ⨆_{j ∈ I} E_j` from the equations of `T` and the rows of
`∏_{j ∈ I} f_j(z_u)` (`BalancedSplitF.sumMat`), where `z_u` generates the center of `ℚ[N]` for a
group `N` of integral isometries and the `f_j` are the irreducible factors of its minimal polynomial
([LLL82], Lemma 15). This file bounds the heights of these rows: for generators that are integral
isometries of a positive definite `Q` with entries of height at most `h`, every entry of
`sumMat FO (gens.map rm) I` has height at most `bsR1 w (isoBits w h)`, which is
`w^{O(1)} (h + 1)` (`linPoly_bsRow`). The bound does not depend on the group (only on `Q`), so it
does not compound along the halving steps of Lemma 16. The kernel bases of such equations
(`BalancedSplitF.eqsBasis`) have heights `w^{O(1)} (R + 1)` for rows of height `R`
(`ht_eqsBasis_le`).

## The chain (all in bits)

1. Generators (Lemma 8, Eq. (20), `IntBoundW.natAbs_entry_le_of_isQIsometry`): entries at most
   `2^I`, `I = isoBits w h` (`scaled_rm_of_isQIsometry`).
2. The basis of the center and its generator `z_u` (`IsoSum.centerGen_scaled`: words of length
   `≤ w² + 1`, kernel vectors of the commutator equations bounded by Bareiss, the Horner form of
   `z_u` with `u ≤ sepBound`): `z_u` is `Scaled` by `Dz < 2^{bsK1}` with numerators at most
   `2^{bsZ1}` (`centerGen_bounds`).
3. Powers `z^i`, `i ≤ w`: at most `2^{bsB1}` (`pow_bounds`); the minimal polynomial by Bareiss:
   `2^{bsK2}` (`minpolyCoeffs_bounds`); cleared: `2^{(w + 2) bsK2}` (`natAbs_minpolyZ_le`).
4. The factors (Mignotte, `natAbs_coeff_factor_le`): at most `2^{bsF1}` (`natAbs_factor_coeff_le`).
5. `f_j(z_u)` (`evalZ_factor_scaled`) and their product (`ht_sumMat_le`): height at most `bsR1`.
-/

namespace SingleExponentialLIP.BSBounds

open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF WordRAM Cslib.LinearAlgebra Module

variable {w : ℕ}

/-! ### The exponents -/

/-- The bits of the words of the algebra basis (`IsoComm.wbits w 1 (2^I)`). -/
def bsWb (w I : ℕ) : ℕ := (w * w + 2) * (I + w + 1)

/-- The bits of the kernel bound of the center (`IsoComm.kerBound`), and of the denominator of
`z_u`. -/
def bsK1 (w I : ℕ) : ℕ := sebExp (w * w) ((w * w + 1) * (bsWb w I + 1))

/-- The bits of the numerators of the basis of the center (`IsoSum.cenNum`). -/
def bsC1 (w I : ℕ) : ℕ := w * w + bsK1 w I + (w * w + 1) * (I + w)

/-- The bits of the numerators of `z_u` (`IsoSum.zNum`). -/
def bsZ1 (w I : ℕ) : ℕ := bsC1 w I + 3 * (w * w) * (w * w) + w * w

/-- The bits of the powers `z_u^i`, `i ≤ w`. -/
def bsB1 (w I : ℕ) : ℕ := w * (bsK1 w I + bsZ1 w I + w + 1)

/-- The bits of the coefficients of the minimal polynomial of `z_u`. -/
def bsK2 (w I : ℕ) : ℕ := sebExp (w + 1) ((w + 2) * bsB1 w I)

/-- The bits of the coefficients of the factors (Mignotte). -/
def bsF1 (w I : ℕ) : ℕ := 2 * w + (w + 2) * bsK2 w I

/-- The bits of the numerators of the matrices `f_j(z_u)`. -/
def bsE1 (w I : ℕ) : ℕ := w + bsF1 w I + (w + 1) * (bsK1 w I + bsZ1 w I + w)

/-- **The heights of the summand equations** (the entries of `sumMat`). -/
def bsR1 (w I : ℕ) : ℕ := w * (w + bsE1 w I) + w * ((w + 1) * bsK1 w I) + 2

/-- **The heights of a kernel basis** of equations of height at most `R`. -/
def bsS1 (w R : ℕ) : ℕ := sebExp w ((w + 1) * R) + 2

/-! ### Step 1: the generators -/

/-- Numerators and denominators from heights. -/
theorem num_den_le_of_ht_le {q : ℚ} {h : ℕ} (hq : ht q ≤ h) :
    q.num.natAbs ≤ 2 ^ h ∧ q.den ≤ 2 ^ h :=
  ⟨(natAbs_num_le_two_pow_ht q).trans (Nat.pow_le_pow_right (by norm_num) hq),
    (den_le_two_pow_ht q).trans (Nat.pow_le_pow_right (by norm_num) hq)⟩

/-- **The matrices of the generators** (Lemma 8, Eq. (20)): an integral isometry of a positive
definite `Q` with entries of height at most `h` is `Scaled` by `1`, with entries at most
`2^{isoBits w h}`. -/
theorem scaled_rm_of_isQIsometry {Q : Matrix (Fin w) (Fin w) ℚ} (hQ : Q.PosDef) {h : ℕ}
    (hQh : ∀ i j, ht (Q i j) ≤ h) {g : GL (Fin w) ℤ} (hg : IsQIsometry Q g) :
    IsoAlg.Scaled (rm g) 1 (2 ^ IntBoundW.isoBits w h) := fun i j =>
  ⟨g.1 i j, by rw [Nat.cast_one, one_mul]; rfl,
    IntBoundW.natAbs_entry_le_of_isQIsometry hQ (fun i j => num_den_le_of_ht_le (hQh i j)) hg i j⟩

/-! ### Step 2: the generator of the center -/

/-- The words of the algebra basis have at most `2^{bsWb}` (`IsoComm.wbits w 1 (2^I)`). -/
theorem wbits_le (I : ℕ) : IsoComm.wbits w 1 (2 ^ I) ≤ bsWb w I := by
  unfold IsoComm.wbits IsoAlg.wordBits bsWb
  rw [one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (log_mul_add_one_le w le_rfl) 1)

/-- **The kernel bound of the center** is below `2^{bsK1}` (at most `w²` unknowns). -/
theorem kerBound_lt (ng : ℕ) {nb : ℕ} (hnb : nb ≤ w * w) (I : ℕ) :
    IsoComm.kerBound w ng nb 1 (2 ^ I) < 2 ^ bsK1 w I := by
  unfold IsoComm.kerBound
  refine (stageEntryBound_lt_two_pow _ _ _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  exact sebExp_mono hnb (Nat.mul_le_mul (Nat.succ_le_succ hnb)
    (Nat.succ_le_succ (wbits_le I)))

/-- The center has dimension at most `w²`. -/
theorem length_centerBasis_le (mats : List (Mat w)) : (centerBasis mats).length ≤ w * w := by
  rw [← finrank_centerSub]
  refine (Submodule.finrank_le _).trans (le_of_eq ?_)
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one]

/-- `sepBound e + 1 ≤ 2^{3e}`. -/
theorem sepBound_add_one_le (e : ℕ) : sepBound e + 1 ≤ 2 ^ (3 * e) := by
  have h₁ : sepBound e ≤ e * e ^ 2 := by
    unfold sepBound
    exact Nat.mul_le_mul (Nat.sub_le e 1) (Nat.choose_le_pow e 2)
  have h₂ : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
  have h₃ : (e + 1) ^ 3 ≤ (2 ^ e) ^ 3 := Nat.pow_le_pow_left h₂ 3
  rw [← pow_mul, Nat.mul_comm e 3] at h₃
  nlinarith

/-- **The generator of the center** (`IsoSum.centerGen_scaled`): for generators `Scaled` by `1`
with entries at most `2^I`, `z_u` is `Scaled` by `cenDen mats 1 < 2^{bsK1}` with numerators at
most `2^{bsZ1}`. -/
theorem centerGen_bounds (mats : List (Mat w)) {I : ℕ}
    (hgen : ∀ g ∈ mats, IsoAlg.Scaled g 1 (2 ^ I)) :
    0 < IsoSum.cenDen mats 1 ∧ IsoSum.cenDen mats 1 < 2 ^ bsK1 w I ∧
      IsoSum.zNum mats 1 (2 ^ I) ≤ 2 ^ bsZ1 w I := by
  have hnb : (algBasis mats).length ≤ w * w := IsoAlg.length_le_of_free (IsoAlg.free_algBasis mats)
  have hker := kerBound_lt mats.length hnb I
  refine ⟨IsoSum.cenDen_pos mats one_pos, ?_, ?_⟩
  · have := IsoSum.cenDen_le mats one_pos hgen
    rw [one_pow, mul_one] at this
    exact this.trans_lt hker
  · set e := (centerBasis mats).length with he
    have heW : e ≤ w * w := length_centerBasis_le mats
    unfold IsoSum.zNum IsoSum.hornerNum IsoSum.cenNum IsoAlg.wordBound
    rw [← he, one_mul]
    have h₁ : (algBasis mats).length ≤ 2 ^ (w * w) := hnb.trans Nat.lt_two_pow_self.le
    have h₂ : (w * 2 ^ I + 1) ^ (w * w + 1) ≤ 2 ^ ((w * w + 1) * (I + w)) :=
      calc (w * 2 ^ I + 1) ^ (w * w + 1) ≤ (2 ^ (I + w)) ^ (w * w + 1) :=
            Nat.pow_le_pow_left (mul_add_one_le_two_pow w le_rfl) _
        _ = 2 ^ ((w * w + 1) * (I + w)) := by rw [← pow_mul, Nat.mul_comm]
    have h₃ : (sepBound e + 1) ^ e ≤ 2 ^ (3 * (w * w) * (w * w)) := by
      calc (sepBound e + 1) ^ e ≤ (2 ^ (3 * e)) ^ e := Nat.pow_le_pow_left (sepBound_add_one_le e) _
        _ = 2 ^ (3 * e * e) := by rw [← pow_mul]
        _ ≤ 2 ^ (3 * (w * w) * (w * w)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left 3 heW) heW)
    have h₄ : e + 1 ≤ 2 ^ (w * w) := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by norm_num) heW)
    calc (algBasis mats).length * IsoComm.kerBound w mats.length (algBasis mats).length 1 (2 ^ I) *
          (w * 2 ^ I + 1) ^ (w * w + 1) * (sepBound e + 1) ^ e * (e + 1)
        ≤ 2 ^ (w * w) * 2 ^ bsK1 w I * 2 ^ ((w * w + 1) * (I + w)) *
            2 ^ (3 * (w * w) * (w * w)) * 2 ^ (w * w) := by
          have hker' := hker.le
          gcongr
      _ = 2 ^ bsZ1 w I := by
          unfold bsZ1 bsC1
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]

/-! ### Step 3: powers and the minimal polynomial -/

/-- `D (w N + 1) < 2^{K + Z + w}` for `D < 2^K`, `N ≤ 2^Z`. -/
theorem mul_mul_add_one_lt {D N K Z : ℕ} (hD : D < 2 ^ K) (hN : N ≤ 2 ^ Z) :
    D * (w * N + 1) < 2 ^ (K + (Z + w)) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le hD (mul_add_one_le_two_pow w hN) (by positivity)

/-- **The powers `z^i`, `i ≤ w`**, of a matrix `Scaled` by `D < 2^K` with numerators at most
`2^Z`: numerators and denominators at most `2^{w (K + Z + w + 1)}`. -/
theorem pow_bounds {z : Mat w} {D N K Z : ℕ} (hD : 0 < D) (hz : IsoAlg.Scaled z D N)
    (hDK : D < 2 ^ K) (hNZ : N ≤ 2 ^ Z) :
    ∀ i ≤ w, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ (w * (K + Z + w + 1)) ∧
      ((z ^ i) r s).den ≤ 2 ^ (w * (K + Z + w + 1)) := by
  intro i hi r s
  obtain ⟨h₁, h₂⟩ := ((IsoMinpoly.isWord_pow z i).mono hi).num_den_le_two_pow hD
    (fun g hg => by rw [List.mem_singleton.1 hg]; exact hz) r s
  have hlog : Nat.log 2 (D * (w * N + 1)) < K + (Z + w) :=
    Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hD.ne' (by omega)) (mul_mul_add_one_lt hDK hNZ)
  have hle : IsoAlg.wordBits w D N w ≤ w * (K + Z + w + 1) := by
    unfold IsoAlg.wordBits
    exact Nat.mul_le_mul_left _ (by omega)
  have hpow : 2 ^ IsoAlg.wordBits w D N w ≤ 2 ^ (w * (K + Z + w + 1)) :=
    Nat.pow_le_pow_right (by norm_num) hle
  exact ⟨h₁.trans hpow, h₂.trans hpow⟩

/-- **The coefficients of the minimal polynomial** of a matrix whose powers `z^i`, `i ≤ w`, have
numerators and denominators at most `2^B`: at most `2^{sebExp (w + 1) ((w + 2) B)}`. -/
theorem minpolyCoeffs_bounds {z : Mat w} {B : ℕ}
    (hbits : ∀ i ≤ w, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ B ∧ ((z ^ i) r s).den ≤ 2 ^ B) :
    ∀ q ∈ minpolyCoeffs z, q.num.natAbs ≤ 2 ^ sebExp (w + 1) ((w + 2) * B) ∧
      q.den ≤ 2 ^ sebExp (w + 1) ((w + 2) * B) := by
  intro q hq
  obtain ⟨h₁, h₂⟩ := IsoSum.minpolyCoeffs_bound z hbits q hq
  have hle : 2 ^ relK (w * w) w B ≤ 2 ^ sebExp (w + 1) ((w + 2) * B) :=
    Nat.pow_le_pow_right (by norm_num) (relK_le_sebExp _ _ _)
  exact ⟨h₁.trans hle, h₂.trans hle⟩

/-- **The integer minimal polynomial** (`minpolyZ`, cleared denominators): for coefficients with
numerators and denominators at most `2^K`, entries at most `2^{(w + 2) K}` and
`Σ |(minpolyZ z)_i| ≤ 2^{w + (w + 2) K}`. -/
theorem natAbs_minpolyZ_le {z : Mat w} {K : ℕ}
    (hK : ∀ q ∈ minpolyCoeffs z, q.num.natAbs ≤ 2 ^ K ∧ q.den ≤ 2 ^ K) :
    (∀ x ∈ minpolyZ z, x.natAbs ≤ 2 ^ ((w + 2) * K)) ∧
      ((minpolyZ z).map Int.natAbs).sum ≤ 2 ^ (w + (w + 2) * K) := by
  have hlen : (minpolyCoeffs z).length + 1 ≤ w + 2 := by
    have := length_minpolyZ z
    rw [minpolyZ, clearRow, List.length_map] at this
    omega
  have hx : ∀ x ∈ minpolyZ z, x.natAbs ≤ 2 ^ ((w + 2) * K) := fun x hx =>
    (natAbs_clearRow_le hK x hx).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hlen))
  refine ⟨hx, ?_⟩
  have hsum := List.sum_le_length_nsmul ((minpolyZ z).map Int.natAbs) (2 ^ ((w + 2) * K))
    (fun y hy => by
      obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hy
      exact hx x hxm)
  rw [List.length_map, smul_eq_mul] at hsum
  have hl : (minpolyZ z).length ≤ 2 ^ w :=
    (length_minpolyZ z).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  calc ((minpolyZ z).map Int.natAbs).sum ≤ (minpolyZ z).length * 2 ^ ((w + 2) * K) := hsum
    _ ≤ 2 ^ w * 2 ^ ((w + 2) * K) := Nat.mul_le_mul_right _ hl
    _ = 2 ^ (w + (w + 2) * K) := by rw [← pow_add]

/-! ### Step 4: the factors -/

/-- **The coefficients of the factors** (Mignotte): at most `2^{2w + (w + 2) K}` when the
coefficients of the minimal polynomial have numerators and denominators at most `2^K`. -/
theorem natAbs_factor_coeff_le (F : FactorOracle) {z : Mat w} {K : ℕ}
    (hK : ∀ q ∈ minpolyCoeffs z, q.num.natAbs ≤ 2 ^ K ∧ q.den ≤ 2 ^ K)
    (j : Fin (minpolyFactors F z).length) (n : ℕ) :
    ((toPolyZ (minpolyFactors F z)[j]).coeff n).natAbs ≤ 2 ^ (2 * w + (w + 2) * K) :=
  (natAbs_coeff_factor_le F z j n).trans (by
    calc 2 ^ w * ((minpolyZ z).map Int.natAbs).sum ≤ 2 ^ w * 2 ^ (w + (w + 2) * K) :=
          Nat.mul_le_mul_left _ (natAbs_minpolyZ_le hK).2
      _ = 2 ^ (2 * w + (w + 2) * K) := by rw [← pow_add]; ring_nf)

/-! ### Step 5: the matrices `f_j(z_u)` and their products -/

/-- **A factor evaluated at `z`** (`IsoSum.evalZ_scaled` on the normalized coefficient list):
`Scaled` by `D^{w+1}` with numerators at most `(w + 1) 2^F wordBound w D N (w + 1)`. -/
theorem evalZ_factor_scaled (F : FactorOracle) {z : Mat w} {D N F₁ : ℕ} (hD : 0 < D)
    (hz : IsoAlg.Scaled z D N)
    (hF : ∀ (j : Fin (minpolyFactors F z).length) (n : ℕ),
      ((toPolyZ (minpolyFactors F z)[j]).coeff n).natAbs ≤ 2 ^ F₁)
    (j : Fin (minpolyFactors F z).length) :
    IsoAlg.Scaled (evalZ (minpolyFactors F z)[j] z) (D ^ (w + 1))
      ((w + 1) * 2 ^ F₁ * IsoAlg.wordBound w D N (w + 1)) := by
  rw [evalZ_normList]
  refine IsoSum.evalZ_scaled hD hz ?_ ?_
  · rw [length_normList]
    exact Nat.succ_le_succ (natDegree_factor_le F z j)
  · intro x hx
    obtain ⟨n, rfl⟩ := exists_coeff_of_mem_normList hx
    exact hF j n

/-- **The entries of `sumMat`** for a matrix `z = centerGen mats` that is `Scaled` by `D < 2^K`
with numerators at most `2^Z`, and factor coefficients at most `2^F`: height at most
`w (w + E) + w ((w + 1) K) + 2` with `E = w + F + (w + 1) (K + Z + w)`. -/
theorem ht_sumMat_entry_le (F : FactorOracle) (mats : List (Mat w)) {D N K Z F₁ : ℕ} (hD : 0 < D)
    (hz : IsoAlg.Scaled (centerGen mats) D N) (hDK : D < 2 ^ K) (hNZ : N ≤ 2 ^ Z)
    (hF : ∀ (j : Fin (minpolyFactors F (centerGen mats)).length) (n : ℕ),
      ((toPolyZ (minpolyFactors F (centerGen mats))[j]).coeff n).natAbs ≤ 2 ^ F₁)
    (I : List ℕ) (r s : Fin w) :
    ht (sumMat F mats I r s) ≤
      w * (w + (w + F₁ + (w + 1) * (K + Z + w))) + w * ((w + 1) * K) + 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = w + F₁ + (w + 1) * (K + Z + w) := ⟨_, rfl⟩
  rw [← hE]
  set l := ((List.finRange (minpolyFactors F (centerGen mats)).length).filter
    fun j => decide (j.val ∈ I)).map
      fun j => evalZ (minpolyFactors F (centerGen mats))[j] (centerGen mats) with hl
  have hsum : sumMat F mats I = l.prod := rfl
  have hlen : l.length ≤ w := by
    rw [hl, List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_finRange]
    exact numSummands_le F mats
  have hNe : (w + 1) * 2 ^ F₁ * IsoAlg.wordBound w D N (w + 1) ≤ 2 ^ E := by
    have h₁ : IsoAlg.wordBound w D N (w + 1) ≤ 2 ^ ((w + 1) * (K + Z + w)) := by
      unfold IsoAlg.wordBound
      have h := (mul_mul_add_one_lt (w := w) hDK hNZ).le
      calc (D * (w * N + 1)) ^ (w + 1) ≤ (2 ^ (K + (Z + w))) ^ (w + 1) := Nat.pow_le_pow_left h _
        _ = 2 ^ ((w + 1) * (K + Z + w)) := by rw [← pow_mul]; congr 1; ring
    have h₂ : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
    calc (w + 1) * 2 ^ F₁ * IsoAlg.wordBound w D N (w + 1)
        ≤ 2 ^ w * 2 ^ F₁ * 2 ^ ((w + 1) * (K + Z + w)) := by gcongr
      _ = 2 ^ E := by rw [hE, ← pow_add, ← pow_add]
  have hscaled : ∀ g ∈ l, IsoAlg.Scaled g (D ^ (w + 1)) (2 ^ E) := by
    intro g hg
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
    exact (evalZ_factor_scaled F hD hz hF j).mono hNe
  have hprod := IsoAlg.scaled_prod hscaled
  rw [← hsum] at hprod
  obtain ⟨h₁, h₂⟩ := hprod.num_den_le (Nat.pow_pos (Nat.pow_pos hD)) r s
  have hnum : (w * 2 ^ E) ^ l.length ≤ 2 ^ (w * (w + E)) := by
    have hb : w * 2 ^ E ≤ 2 ^ (w + E) :=
      calc w * 2 ^ E ≤ 2 ^ w * 2 ^ E := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (w + E) := (pow_add 2 w E).symm
    calc (w * 2 ^ E) ^ l.length ≤ (2 ^ (w + E)) ^ l.length := Nat.pow_le_pow_left hb _
      _ ≤ (2 ^ (w + E)) ^ w := Nat.pow_le_pow_right (Nat.one_le_two_pow) hlen
      _ = 2 ^ (w * (w + E)) := by rw [← pow_mul, Nat.mul_comm]
  have hden : (D ^ (w + 1)) ^ l.length ≤ 2 ^ (w * ((w + 1) * K)) := by
    have hb : D ^ (w + 1) ≤ 2 ^ ((w + 1) * K) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hDK.le _
    calc (D ^ (w + 1)) ^ l.length ≤ (2 ^ ((w + 1) * K)) ^ l.length := Nat.pow_le_pow_left hb _
      _ ≤ (2 ^ ((w + 1) * K)) ^ w := Nat.pow_le_pow_right (Nat.one_le_two_pow) hlen
      _ = 2 ^ (w * ((w + 1) * K)) := by rw [← pow_mul, Nat.mul_comm]
  refine ht_le_of_le_two_pow (h₁.trans (hnum.trans ?_)) (h₂.trans (hden.trans ?_))
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)

/-- **The heights of the summand equations** (Lemma 15 for a group of integral isometries): for
integral isometries `gens` of a positive definite `Q` with entries of height at most `h`, every
entry of `sumMat FO (gens.map rm) I` has height at most `bsR1 w (isoBits w h)`. -/
theorem ht_sumMat_le (F : FactorOracle) {Q : Matrix (Fin w) (Fin w) ℚ} (hQ : Q.PosDef) {h : ℕ}
    (hQh : ∀ i j, ht (Q i j) ≤ h) {gens : List (GL (Fin w) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (I : List ℕ) (r s : Fin w) :
    ht (sumMat F (gens.map rm) I r s) ≤ bsR1 w (IntBoundW.isoBits w h) := by
  set mats := gens.map rm with hmats
  set Iw := IntBoundW.isoBits w h with hIw
  have hgen : ∀ g ∈ mats, IsoAlg.Scaled g 1 (2 ^ Iw) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact scaled_rm_of_isQIsometry hQ hQh (hgens g' hg')
  obtain ⟨hD, hDK, hNZ⟩ := centerGen_bounds mats hgen
  have hz := IsoSum.centerGen_scaled mats one_pos hgen
  have hpow := pow_bounds hD hz hDK hNZ
  have hK := minpolyCoeffs_bounds hpow
  have hF := natAbs_factor_coeff_le F hK
  exact ht_sumMat_entry_le F mats hD hz hDK hNZ hF I r s

/-- **The rows of the summand equations** have entries of height at most
`bsR1 w (isoBits w h)`. -/
theorem ht_rowsOf_sumMat_le (F : FactorOracle) {Q : Matrix (Fin w) (Fin w) ℚ} (hQ : Q.PosDef)
    {h : ℕ} (hQh : ∀ i j, ht (Q i j) ≤ h) {gens : List (GL (Fin w) ℤ)}
    (hgens : ∀ g ∈ gens, IsQIsometry Q g) (I : List ℕ) :
    ∀ v ∈ rowsOf (sumMat F (gens.map rm) I), ∀ i, ht (v i) ≤ bsR1 w (IntBoundW.isoBits w h) := by
  intro v hv i
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hv
  exact ht_sumMat_le F hQ hQh hgens I r i

/-! ### Kernel bases -/

/-- **The heights of a kernel basis** (`eqsBasis`, cslib-frontier's Bareiss–Jordan kernel): for
equations with entries of height at most `R`, every entry of every basis vector has height at most
`bsS1 w R = sebExp w ((w + 1) R) + 2`, whatever the number of equations. -/
theorem ht_eqsBasis_le {eqs : List (Vec w)} {R : ℕ} (hR : ∀ v ∈ eqs, ∀ i, ht (v i) ≤ R) :
    ∀ s ∈ eqsBasis eqs, ∀ i, ht (s i) ≤ bsS1 w R := by
  intro s hs i
  have hs' : s ∈ IsoKer.vecs (IsoMat.tab fun k => eqs.get k) := hs
  have hb : ∀ a < (IsoMat.tab fun k => eqs.get k).numRows,
      ∀ b < (IsoMat.tab fun k => eqs.get k).numCols,
        ((IsoMat.tab fun k => eqs.get k).entry a b).num.natAbs ≤ 2 ^ R ∧
          ((IsoMat.tab fun k => eqs.get k).entry a b).den ≤ 2 ^ R := by
    intro a ha b hb
    rw [IsoMat.tab_entry (fun k => eqs.get k) (show a < eqs.length from ha) (show b < w from hb)]
    exact num_den_le_of_ht_le (hR _ (List.get_mem _ _) _)
  obtain ⟨h₁, h₂⟩ := IsoComm.vecs_entry_bound _ hb s hs' i
  have hlt := stageEntryBound_lt_two_pow eqs.length w ((w + 1) * R)
  exact ht_le_of_le_two_pow (h₁.trans hlt.le) (h₂.trans hlt.le)

/-! ### Growth -/

/-- `w ↦ w * w` is polynomial. -/
theorem polyW_sq : PolyW fun w => w * w := polyW_id.mul polyW_id

/-- `bsWb` is linear in the bits. -/
theorem linPoly_bsWb : LinPoly bsWb :=
  (((LinPoly.of_polyW (polyW_id.add (polyW_const 1))).add linPoly_snd).mul_polyW
    (polyW_sq.add (polyW_const 2))).mono fun w x => le_of_eq (by unfold bsWb; ring)

/-- `bsK1` is linear in the bits. -/
theorem linPoly_bsK1 : LinPoly bsK1 :=
  LinPoly.sebExp polyW_sq ((linPoly_bsWb.add (LinPoly.of_polyW (polyW_const 1))).mul_polyW
    (polyW_sq.add (polyW_const 1)))

/-- `bsC1` is linear in the bits. -/
theorem linPoly_bsC1 : LinPoly bsC1 :=
  (((LinPoly.of_polyW polyW_sq).add linPoly_bsK1).add
    ((linPoly_snd.add (LinPoly.of_polyW polyW_id)).mul_polyW (polyW_sq.add (polyW_const 1)))).mono
    fun w x => le_of_eq (by unfold bsC1; ring)

/-- `bsZ1` is linear in the bits. -/
theorem linPoly_bsZ1 : LinPoly bsZ1 :=
  ((linPoly_bsC1.add (LinPoly.of_polyW (((polyW_const 3).mul polyW_sq).mul polyW_sq))).add
    (LinPoly.of_polyW polyW_sq)).mono fun w x => le_of_eq (by unfold bsZ1; ring)

/-- `bsB1` is linear in the bits. -/
theorem linPoly_bsB1 : LinPoly bsB1 :=
  (((linPoly_bsK1.add linPoly_bsZ1).add (LinPoly.of_polyW (polyW_id.add (polyW_const 1)))).mul_polyW
    polyW_id).mono fun w x => le_of_eq (by unfold bsB1; ring)

/-- `bsK2` is linear in the bits. -/
theorem linPoly_bsK2 : LinPoly bsK2 :=
  LinPoly.sebExp (polyW_id.add (polyW_const 1)) (linPoly_bsB1.mul_polyW (polyW_id.add (polyW_const 2)))

/-- `bsF1` is linear in the bits. -/
theorem linPoly_bsF1 : LinPoly bsF1 :=
  ((LinPoly.of_polyW ((polyW_const 2).mul polyW_id)).add
    (linPoly_bsK2.mul_polyW (polyW_id.add (polyW_const 2)))).mono
    fun w x => le_of_eq (by unfold bsF1; ring)

/-- `bsE1` is linear in the bits. -/
theorem linPoly_bsE1 : LinPoly bsE1 :=
  (((LinPoly.of_polyW polyW_id).add linPoly_bsF1).add
    (((linPoly_bsK1.add linPoly_bsZ1).add (LinPoly.of_polyW polyW_id)).mul_polyW
      (polyW_id.add (polyW_const 1)))).mono fun w x => le_of_eq (by unfold bsE1; ring)

/-- `bsR1` is linear in the bits. -/
theorem linPoly_bsR1 : LinPoly bsR1 :=
  ((((LinPoly.of_polyW polyW_id).add linPoly_bsE1).mul_polyW polyW_id).add
    ((linPoly_bsK1.mul_polyW (polyW_id.add (polyW_const 1))).mul_polyW polyW_id) |>.add
    (LinPoly.of_polyW (polyW_const 2))).mono fun w x => le_of_eq (by unfold bsR1; ring)

/-- `bsS1` is linear in the heights. -/
theorem linPoly_bsS1 : LinPoly bsS1 :=
  ((LinPoly.sebExp polyW_id (linPoly_snd.mul_polyW (polyW_id.add (polyW_const 1)))).add
    (LinPoly.of_polyW (polyW_const 2))).mono fun w x => le_of_eq (by unfold bsS1; ring)

/-- Lemma 8's bit bound `isoBits w h` is linear in `h`. -/
theorem linPoly_isoBits : LinPoly IntBoundW.isoBits :=
  ((LinPoly.of_polyW polyW_sq).add (linPoly_snd.mul_polyW
    ((polyW_id.add (polyW_const 1)).mul (polyW_sq.add (polyW_const 1))))).mono
    fun w x => le_of_eq (by unfold IntBoundW.isoBits; ring)

/-- **The heights of the summand equations are `w^{O(1)} (h + 1)`.** -/
theorem linPoly_bsRow : LinPoly fun w h => bsR1 w (IntBoundW.isoBits w h) :=
  linPoly_bsR1.comp linPoly_isoBits

/-- **The heights of the kernel bases of the summand equations are `w^{O(1)} (h + 1)`.** -/
theorem linPoly_bsSHt : LinPoly fun w h => bsS1 w (bsR1 w (IntBoundW.isoBits w h)) :=
  linPoly_bsS1.comp linPoly_bsRow

end SingleExponentialLIP.BSBounds
