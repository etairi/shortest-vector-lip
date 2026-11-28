import SingleExponentialLIP.WordRAM.Linear.IsotypicSummands2

/-!
# Lemma 16's heights, part 1: Mignotte's bound and the bookkeeping of bit lengths

Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*A balanced subspace with a small orbit*, Section 5.1) ends with "A basis of `S` in the original
lattice coordinates has height `w^{O(1)} (B* + 1)` for input Gram height `B*`". At Level F
(`Algorithm/BalancedSplitF.lean`) the basis of `S` is a kernel basis of rows of matrices
`∏_{j ∈ I} f_j(z_u)` of Lemma 15, where the `f_j` are the factors returned by the factoring oracle
`FactorOracle` ([LLL82]) for the minimal polynomial of the generator `z_u` of a center. This file
provides the tools for bounding them; `Cost/BSBounds2.lean` and `Cost/BSBounds3.lean` carry out the
bound.

## Main results

* **Mignotte's coefficient bound** for integer polynomials (`natAbs_coeff_le_of_dvd`): if `g ∣ f`
  in `ℤ[X]` and `f ≠ 0`, every coefficient of `g` has absolute value at most
  `2^{deg g} · Σ |f_i|` (from Mathlib's Mahler measure: `M(f) = M(g) M(f/g)`, `M(f/g) ≥ 1`,
  `|g_n| ≤ C(deg g, n) M(g)`, `M(f) ≤ Σ |f_i|`). The `FactorOracle` interface specifies that each
  factor divides `f` in `ℤ[X]`; this is all that is needed, so the interface needs no height field.
* `natAbs_coeff_factor_le`, `natDegree_factor_le`: for the factors of `minpolyZ z`
  (`Isotypic.minpolyFactors`), degree at most `w` and coefficients at most
  `2^w · Σ |(minpolyZ z)_i|`.
* `normList`, `toPolyZ_normList`, `evalZ_normList`: a factor list may carry trailing zeros (the
  interface only constrains the polynomial); evaluation depends only on the polynomial, so a factor
  can be replaced by its coefficient list of length `deg + 1`.
* Bit lengths: `sebExp n E` with `stageEntryBound m n (2^E) < 2^{sebExp n E}`
  (`stageEntryBound_lt_two_pow`; cslib-frontier's Hadamard/Bareiss bound), `relK_le_sebExp`,
  `natAbs_clearRow_le` (clearing denominators of a row).
* Growth classes: `PolyW p` (`p w ≤ b (w + 1)^j`) and `LinPoly F`
  (`F w h ≤ a (w + 1)^k (h + 1)`), closed under sums, products with `PolyW` factors and composition
  in the second argument (`LinPoly.comp`); `LinPoly.exists_bound` extracts the constant `c` of the
  shape `c (w + 1)^c (h + 1)` of `AsmBounds.BSBounded`.
-/

namespace SingleExponentialLIP.BSBounds

open Polynomial Algorithm Algorithm.Isotypic Cslib.LinearAlgebra

/-! ### Mignotte's bound -/

/-- **Mignotte's coefficient bound** over `ℤ`: if `g ∣ f` and `f ≠ 0`, then
`|g_n| ≤ 2^{deg g} · Σ_{i ≤ deg f} |f_i|` (Mathlib's `Polynomial.mahlerMeasure`: Mignotte's
bound `norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure` for the cofactor, of Mahler
measure at least `1` since its leading coefficient is a nonzero integer, and
`mahlerMeasure_le_sum_norm_coeff`). -/
theorem natAbs_coeff_le_of_dvd {f g : Polynomial ℤ} (hf : f ≠ 0) (hg : g ∣ f) (n : ℕ) :
    (g.coeff n).natAbs ≤
      2 ^ g.natDegree * ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs := by
  obtain ⟨q, rfl⟩ := hg
  have hq : q ≠ 0 := by
    rintro rfl
    exact hf (mul_zero g)
  set φ : ℤ →+* ℂ := Int.castRingHom ℂ with hφdef
  have hφ : Function.Injective φ := φ.injective_int
  have hnorm : ∀ z : ℤ, ‖φ z‖ = ((z.natAbs : ℕ) : ℝ) := fun z => by
    simp [φ, Complex.norm_intCast, Nat.cast_natAbs]
  have hQ : 1 ≤ (q.map φ).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective hφ, hnorm]
    have h0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
    exact_mod_cast Int.natAbs_pos.2 h0
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n (g.map φ)
    (q.map φ) hQ
  rw [← Polynomial.map_mul] at h1
  have h2 := mahlerMeasure_le_sum_norm_coeff ((g * q).map φ)
  rw [Polynomial.sum_def, support_map_of_injective _ hφ] at h2
  have h3 : ∑ i ∈ (g * q).support, ‖((g * q).map φ).coeff i‖ ≤
      ∑ i ∈ Finset.range ((g * q).natDegree + 1), (((g * q).coeff i).natAbs : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg supp_subset_range_natDegree_succ
      (fun _ _ _ => norm_nonneg _)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, hnorm]
  rw [natDegree_map_eq_of_injective hφ, coeff_map, hnorm] at h1
  have h5 : ((g.natDegree.choose n : ℕ) : ℝ) ≤ ((2 ^ g.natDegree : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have h6 : ((g.coeff n).natAbs : ℝ) ≤ ((2 ^ g.natDegree : ℕ) : ℝ) *
      ∑ i ∈ Finset.range ((g * q).natDegree + 1), (((g * q).coeff i).natAbs : ℝ) :=
    h1.trans (mul_le_mul h5 (h2.trans h3) (mahlerMeasure_nonneg _) (by positivity))
  exact_mod_cast h6

/-- A sum of absolute values of list entries over any range is at most the sum over the list. -/
theorem sum_range_natAbs_getD_le :
    ∀ (f : List ℤ) (K : ℕ), ∑ i ∈ Finset.range K, (f.getD i 0).natAbs ≤ (f.map Int.natAbs).sum
  | [], K => by simp
  | a :: f, 0 => by simp
  | a :: f, K + 1 => by
    rw [Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have := sum_range_natAbs_getD_le f K
    omega

/-- The degree of `toPolyZ l` is below the length of `l`. -/
theorem natDegree_toPolyZ_le (l : List ℤ) : (toPolyZ l).natDegree ≤ l.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_toPolyZ, List.getD_eq_default]
  have : l.length - 1 < N := by exact_mod_cast hN
  omega

/-- **Mignotte's bound for coefficient lists**: if `toPolyZ g ∣ toPolyZ f` and `toPolyZ f ≠ 0`,
every coefficient of `toPolyZ g` has absolute value at most `2^{deg g} · Σ |f_i|`. -/
theorem natAbs_coeff_toPolyZ_le_of_dvd {f g : List ℤ} (hf : toPolyZ f ≠ 0)
    (hg : toPolyZ g ∣ toPolyZ f) (n : ℕ) :
    ((toPolyZ g).coeff n).natAbs ≤ 2 ^ (toPolyZ g).natDegree * (f.map Int.natAbs).sum := by
  refine (natAbs_coeff_le_of_dvd hf hg n).trans (Nat.mul_le_mul_left _ ?_)
  simp only [coeff_toPolyZ]
  exact sum_range_natAbs_getD_le f _

/-! ### The factors of the minimal polynomial -/

variable {w : ℕ}

/-- `minpolyZ z` has `minpolyDeg z + 1 ≤ w + 1` entries. -/
theorem length_minpolyZ (z : Mat w) : (minpolyZ z).length ≤ w + 1 := by
  rw [minpolyZ, clearRow, List.length_map, WordRAM.IsoMinpoly.length_minpolyCoeffs']
  have := WordRAM.IsoMinpoly.minpolyDeg_le z
  omega

/-- The degree of `minpolyZ z` is at most `w`. -/
theorem natDegree_minpolyZ_le (z : Mat w) : (toPolyZ (minpolyZ z)).natDegree ≤ w := by
  have h1 := natDegree_toPolyZ_le (minpolyZ z)
  have h2 := length_minpolyZ z
  omega

/-- **The factors have degree at most `w`.** -/
theorem natDegree_factor_le (F : FactorOracle) (z : Mat w)
    (j : Fin (minpolyFactors F z).length) :
    (toPolyZ (minpolyFactors F z)[j]).natDegree ≤ w :=
  (natDegree_le_of_dvd (factor_spec F z j).2.2.2 (toPolyZ_minpolyZ_ne_zero z)).trans
    (natDegree_minpolyZ_le z)

/-- **Mignotte's bound for the factors** of the minimal polynomial: every coefficient of a factor
has absolute value at most `2^w · Σ |(minpolyZ z)_i|`. -/
theorem natAbs_coeff_factor_le (F : FactorOracle) (z : Mat w)
    (j : Fin (minpolyFactors F z).length) (n : ℕ) :
    ((toPolyZ (minpolyFactors F z)[j]).coeff n).natAbs ≤
      2 ^ w * ((minpolyZ z).map Int.natAbs).sum :=
  (natAbs_coeff_toPolyZ_le_of_dvd (toPolyZ_minpolyZ_ne_zero z) (factor_spec F z j).2.2.2 n).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (natDegree_factor_le F z j)))

/-! ### Normalized coefficient lists -/

/-- The coefficient list of an integer polynomial, of length `deg + 1`. -/
noncomputable def normList (p : Polynomial ℤ) : List ℤ :=
  (List.range (p.natDegree + 1)).map p.coeff

/-- The length of `normList p` is `deg p + 1`. -/
theorem length_normList (p : Polynomial ℤ) : (normList p).length = p.natDegree + 1 := by
  simp [normList]

/-- The entries of `normList p` are coefficients of `p`. -/
theorem exists_coeff_of_mem_normList {p : Polynomial ℤ} {x : ℤ} (hx : x ∈ normList p) :
    ∃ n, x = p.coeff n := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨n, rfl⟩

/-- `normList p` represents `p`. -/
theorem toPolyZ_normList (p : Polynomial ℤ) : toPolyZ (normList p) = p := by
  ext n
  rw [coeff_toPolyZ]
  by_cases hn : n < p.natDegree + 1
  · rw [List.getD_eq_getElem _ _ (by rw [length_normList]; exact hn)]
    simp [normList]
  · rw [List.getD_eq_default _ _ (by rw [length_normList]; omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]

/-- **Evaluation depends only on the polynomial**: `evalZ l z = evalZ (normList (toPolyZ l)) z`. -/
theorem evalZ_normList (l : List ℤ) (z : Mat w) : evalZ l z = evalZ (normList (toPolyZ l)) z := by
  rw [evalZ_eq_aeval, evalZ_eq_aeval, toPolyZ_normList]

/-! ### Bit lengths -/

/-- The exponent of the Hadamard/Bareiss bound `stageEntryBound m n (2^E)`. -/
def sebExp (n E : ℕ) : ℕ := (n + 1) * ((n + 1) + (E + 2)) + 2

/-- `sebExp` grows with both arguments. -/
theorem sebExp_mono {n n' E E' : ℕ} (hn : n ≤ n') (hE : E ≤ E') : sebExp n E ≤ sebExp n' E' := by
  unfold sebExp
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
    (Nat.add_le_add (Nat.add_le_add_right hn 1) (Nat.add_le_add_right hE 2))) 2

/-- **The Hadamard/Bareiss bound in bits** (cslib-frontier's `size_stageEntryBound_le`):
`stageEntryBound m n (2^E) < 2^{sebExp n E}`, for any number `m` of rows. -/
theorem stageEntryBound_lt_two_pow (m n E : ℕ) :
    stageEntryBound m n (2 ^ E) < 2 ^ sebExp n E := by
  refine (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  have hs := size_stageEntryBound_le m n (2 ^ E)
  have hmin : min m n + 1 ≤ n + 1 := Nat.succ_le_succ (min_le_right _ _)
  have h₁ : (min m n + 1).size ≤ n + 1 :=
    (Nat.size_le.2 Nat.lt_two_pow_self).trans hmin
  have h₂ : (2 ^ E + 1).size ≤ E + 2 := by
    refine Nat.size_le.2 ?_
    have := Nat.one_le_two_pow (n := E)
    rw [pow_add]
    omega
  have h₃ : (min m n + 1) * ((min m n + 1).size + (2 ^ E + 1).size) ≤
      (n + 1) * ((n + 1) + (E + 2)) := Nat.mul_le_mul hmin (Nat.add_le_add h₁ h₂)
  unfold sebExp
  omega

/-- The bit parameter `relK m d b` of the solutions of the systems of the minimal polynomial is at
most `sebExp (d + 1) ((d + 2) b)`. -/
theorem relK_le_sebExp (m d b : ℕ) : WordRAM.relK m d b ≤ sebExp (d + 1) ((d + 2) * b) := by
  unfold WordRAM.relK WordRAM.relSolBound
  have h := stageEntryBound_lt_two_pow m (d + 1) ((d + 2) * b)
  have h0 : stageEntryBound m (d + 1) (2 ^ ((d + 2) * b)) ≠ 0 := by
    have := one_le_stageEntryBound m (d + 1) (2 ^ ((d + 2) * b))
    omega
  have := Nat.log_lt_of_lt_pow h0 h
  omega

/-- **Clearing the denominators of a row** (cslib-frontier's `clearRow`): for entries with
numerators and denominators at most `2^b`, the integers have absolute value at most
`2^{(len + 1) b}`. -/
theorem natAbs_clearRow_le {r : List ℚ} {b : ℕ}
    (hb : ∀ q ∈ r, q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b) :
    ∀ x ∈ clearRow r, x.natAbs ≤ 2 ^ ((r.length + 1) * b) := by
  intro x hx
  simp only [clearRow, List.mem_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hprod := rowDenomProd_le_pow fun q hq => (hb q hq).2
  rw [Int.natAbs_mul]
  have h₁ : (Int.ofNat (rowDenomProd r / q.den)).natAbs = rowDenomProd r / q.den := rfl
  rw [h₁]
  calc q.num.natAbs * (rowDenomProd r / q.den) ≤ 2 ^ b * rowDenomProd r :=
        Nat.mul_le_mul (hb q hq).1 (Nat.div_le_self _ _)
    _ ≤ 2 ^ b * 2 ^ (r.length * b) := Nat.mul_le_mul_left _ hprod
    _ = 2 ^ ((r.length + 1) * b) := by rw [← pow_add, Nat.add_mul, one_mul, Nat.add_comm]

/-- `w N + 1 ≤ 2^{e + w}` for `N ≤ 2^e`. -/
theorem mul_add_one_le_two_pow {N e : ℕ} (w : ℕ) (hN : N ≤ 2 ^ e) : w * N + 1 ≤ 2 ^ (e + w) := by
  have hw : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have h₁ : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  calc w * N + 1 ≤ w * 2 ^ e + 2 ^ e := Nat.add_le_add (Nat.mul_le_mul_left _ hN) h₁
    _ = (w + 1) * 2 ^ e := by ring
    _ ≤ 2 ^ w * 2 ^ e := Nat.mul_le_mul_right _ hw
    _ = 2 ^ (e + w) := by rw [← pow_add, Nat.add_comm]

/-- `log₂ (w N + 1) ≤ e + w` for `N ≤ 2^e`. -/
theorem log_mul_add_one_le {N e : ℕ} (w : ℕ) (hN : N ≤ 2 ^ e) :
    Nat.log 2 (w * N + 1) ≤ e + w := by
  have h := mul_add_one_le_two_pow w hN
  have := Nat.log_lt_of_lt_pow (b := 2) (by omega) (lt_of_le_of_lt h
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self (e + w))))
  omega

/-! ### Growth classes -/

/-- `p` is bounded by a polynomial in `w`: `p w ≤ b (w + 1)^j`. -/
def PolyW (p : ℕ → ℕ) : Prop := ∃ b j : ℕ, ∀ w, p w ≤ b * (w + 1) ^ j

/-- `F` is linear in its second argument with polynomial coefficients:
`F w h ≤ a (w + 1)^k (h + 1)`. -/
def LinPoly (F : ℕ → ℕ → ℕ) : Prop := ∃ a k : ℕ, ∀ w h, F w h ≤ a * (w + 1) ^ k * (h + 1)

/-- `(w + 1)^j ≤ (w + 1)^{j'}` for `j ≤ j'`. -/
theorem pow_succ_le_pow_succ (w : ℕ) {j j' : ℕ} (h : j ≤ j') : (w + 1) ^ j ≤ (w + 1) ^ j' :=
  Nat.pow_le_pow_right (Nat.succ_pos w) h

/-- Constants are polynomial. -/
theorem polyW_const (c : ℕ) : PolyW fun _ => c :=
  ⟨c, 0, fun w => by simp⟩

/-- The identity is polynomial. -/
theorem polyW_id : PolyW fun w => w :=
  ⟨1, 1, fun w => by simp⟩

/-- Sums of polynomial functions are polynomial. -/
theorem PolyW.add {p q : ℕ → ℕ} (hp : PolyW p) (hq : PolyW q) : PolyW fun w => p w + q w := by
  obtain ⟨b, j, hb⟩ := hp
  obtain ⟨b', j', hb'⟩ := hq
  refine ⟨b + b', max j j', fun w => ?_⟩
  have h₁ := Nat.mul_le_mul_left b (pow_succ_le_pow_succ w (le_max_left j j'))
  have h₂ := Nat.mul_le_mul_left b' (pow_succ_le_pow_succ w (le_max_right j j'))
  have := hb w
  have := hb' w
  nlinarith

/-- Products of polynomial functions are polynomial. -/
theorem PolyW.mul {p q : ℕ → ℕ} (hp : PolyW p) (hq : PolyW q) : PolyW fun w => p w * q w := by
  obtain ⟨b, j, hb⟩ := hp
  obtain ⟨b', j', hb'⟩ := hq
  refine ⟨b * b', j + j', fun w => ?_⟩
  calc p w * q w ≤ (b * (w + 1) ^ j) * (b' * (w + 1) ^ j') := Nat.mul_le_mul (hb w) (hb' w)
    _ = b * b' * (w + 1) ^ (j + j') := by ring

/-- Polynomial bounds pass to smaller functions. -/
theorem PolyW.mono {p q : ℕ → ℕ} (hp : PolyW p) (h : ∀ w, q w ≤ p w) : PolyW q := by
  obtain ⟨b, j, hb⟩ := hp
  exact ⟨b, j, fun w => (h w).trans (hb w)⟩

/-- A polynomial function of `w` is in `LinPoly`. -/
theorem LinPoly.of_polyW {p : ℕ → ℕ} (hp : PolyW p) : LinPoly fun w _ => p w := by
  obtain ⟨b, j, hb⟩ := hp
  exact ⟨b, j, fun w h => (hb w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos h))⟩

/-- The second argument is in `LinPoly`. -/
theorem linPoly_snd : LinPoly fun _ h => h :=
  ⟨1, 0, fun w h => by simp⟩

/-- Sums. -/
theorem LinPoly.add {F G : ℕ → ℕ → ℕ} (hF : LinPoly F) (hG : LinPoly G) :
    LinPoly fun w h => F w h + G w h := by
  obtain ⟨a, k, ha⟩ := hF
  obtain ⟨a', k', ha'⟩ := hG
  refine ⟨a + a', max k k', fun w h => ?_⟩
  have h₁ := Nat.mul_le_mul_right (h + 1)
    (Nat.mul_le_mul_left a (pow_succ_le_pow_succ w (le_max_left k k')))
  have h₂ := Nat.mul_le_mul_right (h + 1)
    (Nat.mul_le_mul_left a' (pow_succ_le_pow_succ w (le_max_right k k')))
  have := ha w h
  have := ha' w h
  nlinarith

/-- Products with polynomial functions of `w`. -/
theorem LinPoly.mul_polyW {p : ℕ → ℕ} {F : ℕ → ℕ → ℕ} (hp : PolyW p) (hF : LinPoly F) :
    LinPoly fun w h => p w * F w h := by
  obtain ⟨b, j, hb⟩ := hp
  obtain ⟨a, k, ha⟩ := hF
  refine ⟨b * a, j + k, fun w h => ?_⟩
  calc p w * F w h ≤ (b * (w + 1) ^ j) * (a * (w + 1) ^ k * (h + 1)) :=
        Nat.mul_le_mul (hb w) (ha w h)
    _ = b * a * (w + 1) ^ (j + k) * (h + 1) := by ring

/-- `LinPoly` bounds pass to smaller functions. -/
theorem LinPoly.mono {F G : ℕ → ℕ → ℕ} (hF : LinPoly F) (h : ∀ w x, G w x ≤ F w x) :
    LinPoly G := by
  obtain ⟨a, k, ha⟩ := hF
  exact ⟨a, k, fun w x => (h w x).trans (ha w x)⟩

/-- **Composition in the second argument.** -/
theorem LinPoly.comp {F G : ℕ → ℕ → ℕ} (hF : LinPoly F) (hG : LinPoly G) :
    LinPoly fun w h => F w (G w h) := by
  obtain ⟨a, k, ha⟩ := hF
  obtain ⟨a', k', ha'⟩ := hG
  refine ⟨a * (a' + 1), k + k', fun w h => ?_⟩
  have h₁ : G w h + 1 ≤ (a' + 1) * (w + 1) ^ k' * (h + 1) := by
    have := ha' w h
    have h₂ : 1 ≤ (w + 1) ^ k' * (h + 1) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos w)) (Nat.succ_pos h)
    nlinarith
  calc F w (G w h) ≤ a * (w + 1) ^ k * (G w h + 1) := ha w (G w h)
    _ ≤ a * (w + 1) ^ k * ((a' + 1) * (w + 1) ^ k' * (h + 1)) := Nat.mul_le_mul_left _ h₁
    _ = a * (a' + 1) * (w + 1) ^ (k + k') * (h + 1) := by ring

/-- The constant of the shape `c (w + 1)^c (h + 1)`, with `c ≥ 2`. -/
theorem LinPoly.exists_bound {F : ℕ → ℕ → ℕ} (hF : LinPoly F) :
    ∃ c, 2 ≤ c ∧ ∀ w h, F w h ≤ c * (w + 1) ^ c * (h + 1) := by
  obtain ⟨a, k, ha⟩ := hF
  refine ⟨a + k + 2, by omega, fun w h => (ha w h).trans ?_⟩
  have h₁ : a * (w + 1) ^ k ≤ (a + k + 2) * (w + 1) ^ (a + k + 2) :=
    Nat.mul_le_mul (by omega) (pow_succ_le_pow_succ w (by omega))
  exact Nat.mul_le_mul_right _ h₁

/-- `sebExp` of a polynomial and a `LinPoly` function is in `LinPoly`. -/
theorem LinPoly.sebExp {p : ℕ → ℕ} {F : ℕ → ℕ → ℕ} (hp : PolyW p) (hF : LinPoly F) :
    LinPoly fun w h => sebExp (p w) (F w h) := by
  have hp1 : PolyW fun w => p w + 1 := hp.add (polyW_const 1)
  have h₁ : LinPoly fun w h => (p w + 1) * F w h := hF.mul_polyW hp1
  have h₂ : LinPoly fun w _ => (p w + 1) * (p w + 3) + 2 :=
    LinPoly.of_polyW ((hp1.mul (hp.add (polyW_const 3))).add (polyW_const 2))
  refine (h₁.add h₂).mono fun w x => le_of_eq ?_
  unfold BSBounds.sebExp
  ring

end SingleExponentialLIP.BSBounds
