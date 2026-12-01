import ShortestVectorLIP.ShrunkSubspace.IQS.CycBounds
import ShortestVectorLIP.Factoring.PolyList

/-!
# Canonical values for the word-RAM shrunk-subspace oracle, III: the cyclotomic field `ℚ(ζ_d)`

Stage S5.0c of milestone M8 (the word-RAM implementation of `Algorithm.iqsShrunkSubspaceOracle`, which replaces the
cited result [FSG23] behind Lemma 7 of the paper), canonical value CV6. The rank tests of [IQS17] Algorithm 1 compute
in `ℚ(ζ_d) = ℚ[x]/Φ_d` on coordinate vectors in the power basis (`IQS/Cyclotomic.lean`): `cycList d` computes `Φ_d` by
recursion over the divisors of `d` without memoization, `cycMul` multiplies two coordinate lists and reduces the
product modulo `Φ_d` (recomputing `Φ_d`), and `cycZetaPow d s` reduces `x^s`. Every value of `ℚ(ζ_d)` is determined by
its image under `toCyc` (`toCyc_injective`), so the word-RAM programs may compute these values by other algorithms.
This file proves the equations that justify them. It changes no Level-F definition and proves no numbered lemma of
the paper.

## Main results

* **(a) `Φ_e` over `ℤ` by exact division.** `cycListZ e` follows the recursion of `cycList` with the integer list
  arithmetic of the factoring routines (`Factoring.mul`, refined by `MulZ`, and `Factoring.divExactZ`, refined by
  `DivExactZW`): `Φ_e` is the exact quotient of `x^e − 1` (`cycXPowSubOneZ`) by the product (`cycProdZ`) of the
  `Φ_{e'}` over the proper divisors `e'` of `e` (`cycListZ_eq`). Then `toPoly (cycListZ e) = Φ_e` (`toPoly_cycListZ`),
  its entries cast to `ℚ` are those of `cycList e` (`cast_getD_cycListZ_eq_getD_cycList`), and
  `deg (cycListZ e) = φ(e)`, `lead (cycListZ e) = 1`, `|cycListZ e| = φ(e) + 1` (`deg_cycListZ`, `lead_cycListZ`,
  `length_cycListZ`; the divisor has degree `e − φ(e)`, `natDegree_prod_properDivisors_cyclotomic`,
  `toPoly_cycProdZ_cycListZ`). The exact quotient depends on
  the divisor only through its polynomial (`divExactZ_congr_right`), so the product may be formed in any order.
* **(b) The table of the powers of `ζ_d`.** `cycZetaPow d s` is the unit vector `e_s` for `s < φ(d)`
  (`cycZetaPow_of_lt`), and `cycZetaPow d (s + 1) = cycShiftZeta c (cycZetaPow d s)` (`cycZetaPow_succ`,
  `cycZetaPow_succ_cycListZ`), where multiplication by `ζ_d` is the shift of the coordinates corrected by the low
  coefficients `c` of `Φ_d`: `ζ^{φ(d)} = −Σ_{i<φ(d)} cᵢ ζ^i` (`cycShiftZeta`, `toCyc_cycShiftZeta`). With
  `cycZetaPow_mod` (Track B) every power of `ζ_d` is a row `Z[s mod d]` of the table `Z[0..d)`, computed once per `d`
  from `Φ_d`, itself computed once.
* **(c) Products as rotations.** `cycMul v (cycZetaPow d t) = Σ_k v_k Z[(k + t) mod d]` (`cycMul_cycZetaPow`,
  `cycRot`, `cycRot_apply`; without the reduction modulo `d`: `cycMul_cycZetaPow_eq_sum`), with rational scalars (`cycMul_smul_right`, `cycMul_smul_left`, `cycMul_smul_cycZetaPow`), sums
  (`cycMul_sum_right`, `cycMul_zero_right`) and commutativity (`cycMul_comm'`). At the rational grid points of the rank
  tests every product formed by `iqsEv1`/`iqsEv2` has a factor that is a rational multiple of a power of `ζ_d`
  (`iqsGammaAt_cycOfRat`, Track B), so no general product is needed (`IQS/CanonEval.lean`).
* **(d) The regular representation.** Column `j` of `cycRegRep v` is `v ζ^j = cycRot v j` (`cycRegRep_apply`,
  `blockRegRep_apply`).
* **(e) Exponents modulo `d`.** `cycRot_mod`, together with Track B's `cycZetaPow_mod`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Polynomial ShortestVectorLIP.ShrunkSubspace

/-! ### (a) `Φ_e` over `ℤ` by exact division -/

section CycPolyZ

/-- Lists with the same polynomial have the same list without trailing zeros. -/
theorem trim_eq_of_toPoly_eq {a b : List ℤ} (h : Factoring.toPoly a = Factoring.toPoly b) :
    Factoring.trim a = Factoring.trim b := by
  have hlen : (Factoring.trim a).length = (Factoring.trim b).length := by
    rw [Factoring.length_trim, Factoring.length_trim, h]
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have e1 := Factoring.coeff_toPoly (Factoring.trim a) i
  have e2 := Factoring.coeff_toPoly (Factoring.trim b) i
  rw [Factoring.toPoly_trim, List.getD_eq_getElem _ _ h1] at e1
  rw [Factoring.toPoly_trim, List.getD_eq_getElem _ _ h2] at e2
  rw [← e1, ← e2, h]

/-- The exact quotient `divExactZ f g` depends on the divisor `g` only through its polynomial. -/
theorem divExactZ_congr_right (f : List ℤ) {g g' : List ℤ} (h : Factoring.toPoly g = Factoring.toPoly g') :
    Factoring.divExactZ f g = Factoring.divExactZ f g' := by
  unfold Factoring.divExactZ
  rw [trim_eq_of_toPoly_eq h]

/-- The integer coefficient list of `x^e − 1`. -/
def cycXPowSubOneZ (e : ℕ) : List ℤ := Factoring.sub (Factoring.shift e [1]) [1]

/-- `cycXPowSubOneZ e` is the coefficient list of `x^e − 1`. -/
theorem toPoly_cycXPowSubOneZ (e : ℕ) : Factoring.toPoly (cycXPowSubOneZ e) = X ^ e - 1 := by
  rw [cycXPowSubOneZ, Factoring.toPoly_sub, Factoring.toPoly_shift, Factoring.toPoly_singleton, C_1, mul_one]

/-- The list `cycXPowSubOneZ e` has `e + 1` entries. -/
theorem length_cycXPowSubOneZ (e : ℕ) : (cycXPowSubOneZ e).length = e + 1 := by
  rw [cycXPowSubOneZ, Factoring.length_sub, Factoring.length_shift, List.length_singleton]
  omega

/-- The entries of `cycXPowSubOneZ e`: `1` at `e`, `−1` at `0` (`0` for `e = 0`), `0` elsewhere. -/
theorem getD_cycXPowSubOneZ (e i : ℕ) :
    (cycXPowSubOneZ e).getD i 0 = (if i = e then 1 else 0) - (if i = 0 then 1 else 0) := by
  rw [← Factoring.coeff_toPoly, toPoly_cycXPowSubOneZ, coeff_sub, coeff_X_pow, coeff_one]

/-- The product of a list of integer coefficient lists, multiplied from left to right, starting from `[1]`. -/
def cycProdZ (ls : List (List ℤ)) : List ℤ := ls.foldl Factoring.mul [1]

/-- A left fold of products multiplies the polynomials. -/
theorem toPoly_foldl_mul (ls : List (List ℤ)) (a : List ℤ) :
    Factoring.toPoly (ls.foldl Factoring.mul a) = Factoring.toPoly a * (ls.map Factoring.toPoly).prod := by
  induction ls generalizing a with
  | nil => rw [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
  | cons l ls ih => rw [List.foldl_cons, ih, Factoring.toPoly_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- `cycProdZ` multiplies the polynomials. -/
theorem toPoly_cycProdZ (ls : List (List ℤ)) :
    Factoring.toPoly (cycProdZ ls) = (ls.map Factoring.toPoly).prod := by
  rw [cycProdZ, toPoly_foldl_mul, Factoring.toPoly_singleton, C_1, one_mul]

/-- **The integer coefficient list of `Φ_e`**, lowest degree first, by recursion over the divisors as `cycList`: `[1]`
for `e = 0`, and otherwise the exact quotient (`Factoring.divExactZ`) of `x^e − 1` by the product (`cycProdZ`) of the
`Φ_{e'}` over the proper divisors `e'` of `e`, in increasing order. -/
def cycListZ (e : ℕ) : List ℤ :=
  if e = 0 then [1] else
    Factoring.divExactZ (cycXPowSubOneZ e)
      (cycProdZ (((List.range e).filter (· ∣ e)).attach.map fun e' => cycListZ e'.1))
termination_by e
decreasing_by
  have h := e'.2
  rw [List.mem_filter, List.mem_range] at h
  exact h.1

/-- `Φ_0 = 1`. -/
theorem cycListZ_zero : cycListZ 0 = [1] := by
  rw [cycListZ, ite_eq_left rfl]

/-- **The bottom-up step**: for `e ≠ 0`, `Φ_e` is the exact quotient of `x^e − 1` by the product of the `Φ_{e'}`,
`e' < e` a divisor of `e`, in increasing order. -/
theorem cycListZ_eq {e : ℕ} (he : e ≠ 0) :
    cycListZ e = Factoring.divExactZ (cycXPowSubOneZ e) (cycProdZ (((List.range e).filter (· ∣ e)).map cycListZ)) := by
  rw [cycListZ, ite_eq_right he, List.attach_map_val]

/-- **`cycListZ e` is the coefficient list of `Φ_e` over `ℤ`.** -/
theorem toPoly_cycListZ (e : ℕ) : Factoring.toPoly (cycListZ e) = cyclotomic e ℤ := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e = 0
    · rw [he, cycListZ_zero, Factoring.toPoly_singleton, cyclotomic_zero, C_1]
    · rw [cycListZ_eq he]
      have hpos : 0 < e := Nat.pos_of_ne_zero he
      have hprod : Factoring.toPoly (cycProdZ (((List.range e).filter (· ∣ e)).map cycListZ)) =
          ∏ e' ∈ e.properDivisors, cyclotomic e' ℤ := by
        rw [toPoly_cycProdZ, List.map_map]
        have hmap : ∀ e' ∈ (List.range e).filter (· ∣ e), (Factoring.toPoly ∘ cycListZ) e' = cyclotomic e' ℤ := by
          intro e' he'
          rw [List.mem_filter, List.mem_range] at he'
          exact ih e' he'.1
        rw [List.map_congr_left hmap, ← List.prod_toFinset _ (List.nodup_range.filter _)]
        congr 1
        ext e'
        simp [Nat.mem_properDivisors, and_comm]
      have hmon : (∏ e' ∈ e.properDivisors, cyclotomic e' ℤ).Monic :=
        monic_prod_of_monic _ _ fun e' _ => cyclotomic.monic e' ℤ
      have hfac : cyclotomic e ℤ * ∏ e' ∈ e.properDivisors, cyclotomic e' ℤ = X ^ e - 1 := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one hpos ℤ, ← Nat.insert_self_properDivisors he,
          Finset.prod_insert Nat.self_notMem_properDivisors]
      have hspec := Factoring.divExactZ_spec (f := cycXPowSubOneZ e)
        (g := cycProdZ (((List.range e).filter (· ∣ e)).map cycListZ)) (by rw [hprod]; exact hmon.ne_zero)
        (by rw [hprod, toPoly_cycXPowSubOneZ, ← hfac]; exact dvd_mul_left _ _)
      rw [toPoly_cycXPowSubOneZ, hprod, ← hfac] at hspec
      exact (mul_right_cancel₀ hmon.ne_zero hspec).symm

/-- The divisor in `cycListZ_eq` is the product of the `Φ_{e'}` over the proper divisors `e'` of `e`. -/
theorem toPoly_cycProdZ_cycListZ (e : ℕ) :
    Factoring.toPoly (cycProdZ (((List.range e).filter (· ∣ e)).map cycListZ)) =
      ∏ e' ∈ e.properDivisors, cyclotomic e' ℤ := by
  rw [toPoly_cycProdZ, List.map_map]
  have hmap : ∀ e' ∈ (List.range e).filter (· ∣ e), (Factoring.toPoly ∘ cycListZ) e' = cyclotomic e' ℤ :=
    fun e' _ => toPoly_cycListZ e'
  rw [List.map_congr_left hmap, ← List.prod_toFinset _ (List.nodup_range.filter _)]
  congr 1
  ext e'
  simp [Nat.mem_properDivisors, and_comm]

/-- The product of the `Φ_{e'}` over the proper divisors of `e ≠ 0` has degree `e − φ(e)`. -/
theorem natDegree_prod_properDivisors_cyclotomic {e : ℕ} (he : e ≠ 0) :
    (∏ e' ∈ e.properDivisors, cyclotomic e' ℤ).natDegree = e - e.totient := by
  have hmon : (∏ e' ∈ e.properDivisors, cyclotomic e' ℤ).Monic :=
    monic_prod_of_monic _ _ fun e' _ => cyclotomic.monic e' ℤ
  have hfac : cyclotomic e ℤ * ∏ e' ∈ e.properDivisors, cyclotomic e' ℤ = X ^ e - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero he) ℤ, ← Nat.insert_self_properDivisors he,
      Finset.prod_insert Nat.self_notMem_properDivisors]
  have h1 := congrArg natDegree hfac
  rw [(cyclotomic.monic e ℤ).natDegree_mul hmon, natDegree_cyclotomic, ← C_1, natDegree_X_pow_sub_C] at h1
  omega

/-- **The length of `cycListZ e`** is `φ(e) + 1`: the exact quotient has at most `(e + 1) − (e − φ(e))` entries
(`Factoring.length_divExactZ_le`), and at least `deg Φ_e + 1`. -/
theorem length_cycListZ (e : ℕ) : (cycListZ e).length = e.totient + 1 := by
  by_cases he : e = 0
  · rw [he, cycListZ_zero, Nat.totient_zero]
    rfl
  · apply le_antisymm
    · have hle := Factoring.length_divExactZ_le (cycXPowSubOneZ e)
        (cycProdZ (((List.range e).filter (· ∣ e)).map cycListZ))
      rw [← cycListZ_eq he, length_cycXPowSubOneZ, Factoring.deg_eq, toPoly_cycProdZ_cycListZ,
        natDegree_prod_properDivisors_cyclotomic he] at hle
      have := Nat.totient_le e
      omega
    · have h1 := Factoring.natDegree_toPoly_le (cycListZ e)
      rw [toPoly_cycListZ, natDegree_cyclotomic] at h1
      have h2 : cycListZ e ≠ [] := by
        intro h
        have h3 := toPoly_cycListZ e
        rw [h, Factoring.toPoly_nil] at h3
        exact cyclotomic_ne_zero e ℤ h3.symm
      have := List.length_pos_iff.2 h2
      omega

/-- The entries of `cycListZ e` are the coefficients of `Φ_e`. -/
theorem getD_cycListZ (e i : ℕ) : (cycListZ e).getD i 0 = (cyclotomic e ℤ).coeff i := by
  rw [← Factoring.coeff_toPoly, toPoly_cycListZ]

/-- The entries of `cycListZ e`, cast to `ℚ`, are the coefficients of `Φ_e` over `ℚ`. -/
theorem cast_getD_cycListZ (e i : ℕ) : (((cycListZ e).getD i 0 : ℤ) : ℚ) = (cyclotomic e ℚ).coeff i := by
  rw [getD_cycListZ, ← map_cyclotomic_int e ℚ, coeff_map, eq_intCast]

/-- The entries of the Level-F list `cycList e` are the coefficients of `Φ_e`. -/
theorem getD_cycList (e i : ℕ) : (cycList e).getD i 0 = (cyclotomic e ℚ).coeff i := by
  rw [← coeff_cycListToPoly, cycListToPoly_cycList]

/-- **CV6 (a).** The entries of `cycListZ e`, cast to `ℚ`, are those of the Level-F list `cycList e`. -/
theorem cast_getD_cycListZ_eq_getD_cycList (e i : ℕ) : (((cycListZ e).getD i 0 : ℤ) : ℚ) = (cycList e).getD i 0 := by
  rw [cast_getD_cycListZ, getD_cycList]

/-- The degree of `cycListZ e` (as read by `Factoring.deg`) is `φ(e)`. -/
theorem deg_cycListZ (e : ℕ) : Factoring.deg (cycListZ e) = e.totient := by
  rw [Factoring.deg_eq, toPoly_cycListZ, natDegree_cyclotomic]

/-- `Φ_e` is monic. -/
theorem lead_cycListZ (e : ℕ) : Factoring.lead (cycListZ e) = 1 := by
  rw [Factoring.lead_eq, toPoly_cycListZ]
  exact cyclotomic.monic e ℤ

end CycPolyZ

/-! ### (b) The table of the powers of `ζ_d` -/

section ZetaTable

variable {d : ℕ}

/-- Coordinate `k` of `v`, and `0` for `k ≥ φ(d)`. -/
def cycCoord (v : CycVec d) (k : ℕ) : ℚ := if h : k < d.totient then v ⟨k, h⟩ else 0

/-- `cycCoord` reads the coordinates. -/
theorem cycCoord_val (v : CycVec d) (i : Fin d.totient) : cycCoord v i = v i := by
  rw [cycCoord, dite_eq_left i.isLt]

/-- `cycCoord` below `φ(d)`. -/
theorem cycCoord_of_lt (v : CycVec d) {k : ℕ} (hk : k < d.totient) : cycCoord v k = v ⟨k, hk⟩ := by
  rw [cycCoord, dite_eq_left hk]

/-- `cycCoord` vanishes from `φ(d)` on. -/
theorem cycCoord_of_le (v : CycVec d) {k : ℕ} (hk : d.totient ≤ k) : cycCoord v k = 0 := by
  rw [cycCoord, dite_eq_right (by omega)]

/-- The coefficient list of a coordinate vector, read with default `0`, is `cycCoord`. -/
theorem getD_ofFn_eq_cycCoord (v : CycVec d) (k : ℕ) : (List.ofFn v).getD k 0 = cycCoord v k := by
  unfold cycCoord
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact h), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by rw [List.length_ofFn]; omega)]

/-- **Multiplication by `ζ_d` in coordinates**, for the coefficients `c` of `Φ_d`: coordinate `i` is
`v_{i−1} − v_{φ(d)−1} cᵢ` (with `v_{−1} = 0`), since `ζ^{φ(d)} = −Σ_{i<φ(d)} cᵢ ζ^i` (`toCyc_cycShiftZeta`). -/
def cycShiftZeta (c : ℕ → ℚ) (v : CycVec d) : CycVec d :=
  fun i => (if (i : ℕ) = 0 then 0 else cycCoord v ((i : ℕ) - 1)) - cycCoord v (d.totient - 1) * c i

/-- The coefficients of `X p`. -/
theorem coeff_X_mul_eq_ite (p : ℚ[X]) (k : ℕ) : (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  rcases k with _ | k
  · rw [coeff_X_mul_zero, ite_eq_left rfl]
  · rw [coeff_X_mul, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]

/-- The polynomial of `cycShiftZeta c v` is `X p − v_{φ(d)−1} Φ_d`, `p` the polynomial of `v`. -/
theorem cycListToPoly_ofFn_cycShiftZeta [NeZero d] {c : ℕ → ℚ}
    (hc : ∀ i < d.totient, c i = (cyclotomic d ℚ).coeff i) (v : CycVec d) :
    cycListToPoly (List.ofFn (cycShiftZeta c v)) =
      X * cycListToPoly (List.ofFn v) - C (cycCoord v (d.totient - 1)) * cyclotomic d ℚ := by
  have hφ : 0 < d.totient := Nat.totient_pos.2 (NeZero.pos d)
  ext k
  rw [coeff_cycListToPoly, getD_ofFn_eq_cycCoord, coeff_sub, coeff_C_mul, coeff_X_mul_eq_ite, coeff_cycListToPoly,
    getD_ofFn_eq_cycCoord]
  rcases Nat.lt_trichotomy k d.totient with hk | hk | hk
  · rw [cycCoord_of_lt _ hk, ← hc k hk]
    rfl
  · have h1 : (cyclotomic d ℚ).coeff k = 1 := by
      rw [hk, ← natDegree_cyclotomic d ℚ]
      exact (cyclotomic.monic d ℚ).coeff_natDegree
    rw [cycCoord_of_le _ hk.ge, h1, mul_one, ite_eq_right (by omega), hk, sub_self]
  · have h1 : (cyclotomic d ℚ).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; exact hk)
    rw [cycCoord_of_le _ hk.le, h1, mul_zero, ite_eq_right (by omega), cycCoord_of_le _ (by omega : d.totient ≤ k - 1),
      sub_zero]

/-- **`cycShiftZeta` multiplies by `ζ_d`**, for coefficients `c` that agree with those of `Φ_d` below `φ(d)`. -/
theorem toCyc_cycShiftZeta [NeZero d] {c : ℕ → ℚ} (hc : ∀ i < d.totient, c i = (cyclotomic d ℚ).coeff i)
    (v : CycVec d) : toCyc (cycShiftZeta c v) = cycZeta d * toCyc v := by
  rw [toCyc_eq_mk, cycListToPoly_ofFn_cycShiftZeta hc, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero,
    sub_zero, AdjoinRoot.mk_X, ← toCyc_eq_mk]
  rfl

/-- **CV6 (b), the base of the table**: for `s < φ(d)`, `ζ_d^s` has the unit coordinate vector `e_s`. -/
theorem cycZetaPow_of_lt [NeZero d] {s : ℕ} (hs : s < d.totient) :
    cycZetaPow d s = fun i : Fin d.totient => if (i : ℕ) = s then (1 : ℚ) else 0 := by
  apply toCyc_injective d
  rw [toCyc_cycZetaPow]
  simp only [toCyc]
  rw [Finset.sum_eq_single (⟨s, hs⟩ : Fin d.totient)
    (fun i _ hi => by rw [ite_eq_right fun h => hi (Fin.ext h), zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_smul]

/-- **CV6 (b), the step of the table**: `ζ_d^{s+1} = ζ_d · ζ_d^s`, computed by `cycShiftZeta` from coefficients that
agree with those of `Φ_d` below `φ(d)`. -/
theorem cycZetaPow_succ [NeZero d] {c : ℕ → ℚ} (hc : ∀ i < d.totient, c i = (cyclotomic d ℚ).coeff i) (s : ℕ) :
    cycZetaPow d (s + 1) = cycShiftZeta c (cycZetaPow d s) := by
  apply toCyc_injective d
  rw [toCyc_cycShiftZeta hc, toCyc_cycZetaPow, toCyc_cycZetaPow, pow_succ']

/-- **CV6 (b) with the integer coefficients of `Φ_d`** computed by `cycListZ`. -/
theorem cycZetaPow_succ_cycListZ [NeZero d] (s : ℕ) :
    cycZetaPow d (s + 1) = cycShiftZeta (fun i => (((cycListZ d).getD i 0 : ℤ) : ℚ)) (cycZetaPow d s) :=
  cycZetaPow_succ (fun i _ => cast_getD_cycListZ d i) s

end ZetaTable

/-! ### (c), (d), (e) Products with powers of `ζ_d` as rotations -/

section Rot

variable {d : ℕ}

/-- **`v ζ_d^t` through the table of the powers of `ζ_d`**: `Σ_k v_k Z[(k + t) mod d]`, `Z[s] = cycZetaPow d s`. -/
def cycRot (v : CycVec d) (t : ℕ) : CycVec d := ∑ k, v k • cycZetaPow d (((k : ℕ) + t) % d)

/-- The coordinates of `cycRot v t`. -/
theorem cycRot_apply (v : CycVec d) (t : ℕ) (i : Fin d.totient) :
    cycRot v t i = ∑ k, v k * cycZetaPow d (((k : ℕ) + t) % d) i := by
  rw [cycRot, Finset.sum_apply]
  rfl

/-- `cycRot v t` is `v ζ_d^t`. -/
theorem toCyc_cycRot [NeZero d] (v : CycVec d) (t : ℕ) : toCyc (cycRot v t) = toCyc v * cycZeta d ^ t := by
  rw [cycRot, toCyc_sum, toCyc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toCyc_smul, ← cycZetaPow_mod, toCyc_cycZetaPow, pow_add, smul_mul_assoc]

/-- **CV6 (e)**: the shift may be reduced modulo `d`. -/
theorem cycRot_mod (v : CycVec d) (t : ℕ) : cycRot v (t % d) = cycRot v t := by
  unfold cycRot
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_mod_mod]

/-- **CV6 (c): products with powers of `ζ_d` are rotations.** -/
theorem cycMul_cycZetaPow [NeZero d] (v : CycVec d) (t : ℕ) : cycMul v (cycZetaPow d t) = cycRot v t := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_cycZetaPow, toCyc_cycRot]

/-- **CV6 (c) in the form of the plan**: `cycMul v (cycZetaPow d t) = Σ_k v_k • cycZetaPow d (k + t)`. -/
theorem cycMul_cycZetaPow_eq_sum [NeZero d] (v : CycVec d) (t : ℕ) :
    cycMul v (cycZetaPow d t) = ∑ k, v k • cycZetaPow d ((k : ℕ) + t) := by
  rw [cycMul_cycZetaPow, cycRot]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← cycZetaPow_mod]

/-- Rational scalars on the right factor. -/
theorem cycMul_smul_right [NeZero d] (v w : CycVec d) (q : ℚ) : cycMul v (q • w) = q • cycMul v w := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_smul, toCyc_smul, toCyc_cycMul, mul_smul_comm]

/-- Rational scalars on the left factor. -/
theorem cycMul_smul_left [NeZero d] (q : ℚ) (v w : CycVec d) : cycMul (q • v) w = q • cycMul v w := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_smul, toCyc_smul, toCyc_cycMul, smul_mul_assoc]

/-- The product in `ℚ(ζ_d)` is commutative. -/
theorem cycMul_comm' [NeZero d] (v w : CycVec d) : cycMul v w = cycMul w v := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_cycMul, mul_comm]

/-- The product with `0`. -/
theorem cycMul_zero_right [NeZero d] (v : CycVec d) : cycMul v 0 = 0 := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_zero, mul_zero]

/-- The product distributes over finite sums. -/
theorem cycMul_sum_right [NeZero d] {ι : Type*} (s : Finset ι) (v : CycVec d) (f : ι → CycVec d) :
    cycMul v (∑ i ∈ s, f i) = ∑ i ∈ s, cycMul v (f i) := by
  apply toCyc_injective d
  rw [toCyc_cycMul, toCyc_sum, toCyc_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (toCyc_cycMul v (f i)).symm

/-- **CV6 (c) at grid points**: the product with a rational multiple of a power of `ζ_d` is a scaled rotation. -/
theorem cycMul_smul_cycZetaPow [NeZero d] (v : CycVec d) (q : ℚ) (t : ℕ) :
    cycMul v (q • cycZetaPow d t) = q • cycRot v (t % d) := by
  rw [cycMul_smul_right, cycMul_cycZetaPow, cycRot_mod]

/-- **CV6 (d): the regular representation.** Column `j` of `cycRegRep v` is `v ζ_d^j`, the rotation of `v` by `j`. -/
theorem cycRegRep_apply [NeZero d] (v : CycVec d) (i j : Fin d.totient) : cycRegRep v i j = cycRot v j i := by
  show cycMul v (cycZetaPow d j) i = _
  rw [cycMul_cycZetaPow]

/-- **CV6 (d): the block regular representation**, entry by entry. -/
theorem blockRegRep_apply [NeZero d] {m n : Type*} (M : Matrix m n (CycVec d)) (p : m × Fin d.totient)
    (q : n × Fin d.totient) : blockRegRep M p q = cycRot (M p.1 q.1) q.2 p.2 := by
  show cycRegRep (M p.1 q.1) p.2 q.2 = _
  rw [cycRegRep_apply]

end Rot

end ShortestVectorLIP.WordRAM.IqsW
