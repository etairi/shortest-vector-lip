import SingleExponentialLIP.WordRAM.Linear.IsotypicSummands

/-!
# The isotypic summands of Lemma 15 on the word RAM, part 2: the generator and the factors

This file completes Lemma 15 of the paper (*isotypic summands*) on the word RAM, refining exactly
(same outputs, same orders) the Level-F functions of `Algorithm/Isotypic.lean` not covered by
`Linear/IsotypicSummands.lean`: `minpolyZ` (cslib-frontier's `clearRow`), the factorization
`minpolyFactors F z = F.run (minpolyZ z)` through the cited program `C : FactorCode F` of [LLL82]
(`OracleContracts`), the separating element `sepElem`, the search `centerGenIdx`, the generator
`centerGen`, and `isotypicBases`, `isotypicSumBasis`.

## Level F

* Heights, with explicit constants: `IsoSum.scaled_sum_smul`, `scaled_add_smul`, `vecs_scaled`
  (the kernel vectors of `IsoKer.vecs`, cleared by `|Δ|`, the pivot determinant, are integers
  bounded by `stageEntryBound`); `cenDen gens D = |Δ| · D^(d² + 1)`, `cenNum`, `centerBasis_scaled`
  (every member of `centerBasis gens` is `Scaled` by `cenDen` with numerators at most `cenNum`),
  `cenDen_pos`, `cenDen_le` (`≤ kerBound · D^(d² + 1)`); the Horner form `horner`,
  `sepElem_eq_horner`, `horner_drop`, `horner_scaled`, `hornerNum N U e = N (U + 1)^e (e + 1)`,
  `sepElem_scaled`; `evalZ_scaled` (`Scaled (evalZ l z) (D^L) (L · c · wordBound d D N L)`);
  `centerGen_scaled` (`zNum`), `sumBits`, `evalNum`, `evalBits`, `pow_sumBits`, `evalZ_evalBits`.
* The factors from the contract's `run_size`: `factor_bounds` (at most `S` factors, each of at most
  `S` coefficients of absolute value at most `2 ^ S`, `S = citedPolyBound C.c (intListSize l)`).
* `minpolyZ`: `rowTab`, `clearDenoms_rowTab` (`clearRow` is the row of `clearDenoms` of the one-row
  table), `intListAt_of_intTableAt` (a one-row `IntTableAt` read in place as an `IntListAt`),
  `minpolyCoeffs_bound` (`≤ 2 ^ relK (d²) d b`).
* The search: `searchIdx` (`centerGenIdx_eq`, `centerGen_eq`, by definition), `test_iff`,
  `searchIdx_eq_some`, `searchIdx_eq_none`, `searchIdx_getD_le` (the index is at most
  `sepBound e`), `sepBound_eq`, `mul_pred_le_sepBound`, `sepBits`, `sep_bounds`, `sep_pow_bounds`.

## Programs

* `IsoClearRowW` (69 registers): `clearRow l` from a vector (`IsoRowTabW` on a one-element list,
  `ClearDenomsW`, the result read in place).
* `IsoMinpolyZW` (152 registers): `minpolyZ z` (`IsoMinpolyW`, `IsoClearRowW`).
* `IsoSepElemW` (127 registers): `sepElem bs u` in Horner form: the rationals `1` and `u`
  (`NatOfWord`), the zero matrix (`LinComb` of no vectors), then `H ← b_j + u • H` (`LinComb` of
  two vectors) for `j = e - 1, …, 0`.
* `IsoSearchW` (159 registers): `(searchIdx bs).getD 0`: the limit `sepBound e + 1` computed in
  words, then `z_u` (`IsoSepElemW`) and `minpolyDeg z_u` (`IsoMinpolyW`) for `u = 0, 1, …` until
  the degree is `e`.
* `IsoCenterGenW` (194 registers): `centerGen gens` (`IsoCenterW`, `IsoSearchW`, `IsoSepElemW`).
* `IsotypicW` (`C.r + 204` registers; banks by `Fin.castLE` below `max C.r 194`, glue registers
  from `C.r + 194`): `front` (`IsoCenterGenW`, `IsoMinpolyZW`, then `C.code` on `minpolyZ z`),
  `program` (then `IsoSummandsW`: **`isotypicBases F gens`**, `exec`), `sumProgram` (then
  `IsoSumBasisW`: **`isotypicSumBasis F gens I`**, `sum_exec`). Hazard of the cited call
  (`docs/BIGNUM_BRIEF.md`): no cell is reserved before the call and nothing below its frontier is
  written afterwards, so the factors may share any cell below it.

## Costs

`IsoClearRowW.time n b = IsoRowTabW.time 1 n + ClearDenomsW.time 1 n b + 30`, `alloc n b = 3 +
IsoRowTabW.alloc 1 n + ClearDenomsW.alloc 1 n b`; `IsoMinpolyZW.time d b = IsoMinpolyW.time d b +
IsoClearRowW.time (d + 1) (relK (d²) d b) + 20` (`alloc` the sum); `IsoSepElemW.time d e U b =
initTime d U b + e (stepTime d b + 2) + 10` with `initTime = NatOfWord.time U + LinComb.time (d²)
0 β β + 60`, `stepTime = LinComb.time (d²) 2 β β + 30` (`β = 2 (b + 1)`), `alloc d e U b = U + 15
+ LinComb.alloc (d²) 0 β β + e (4 + LinComb.alloc (d²) 2 β β)`; `IsoSearchW.time d e D N =
(sepBound e + 1) (iterTime d e D N + 2) + 20` with `iterTime = IsoSepElemW.time d e (sepBound e)
(bS e D N) + IsoMinpolyW.time d (bZ d e D N) + 20` (`bS = sepBits D N (sepBound e) e`, `bZ =
wordBits d D (hornerNum N (sepBound e) e) d`), `alloc = (sepBound e + 1) iterAlloc`;
`IsoCenterGenW.time d ng nb e Dc D N = IsoCenterW.time d ng nb e D N + IsoSearchW.time d e Dc Nc +
IsoSepElemW.time d e (sepBound e) (bS e Dc Nc) + 30` (`Nc = cenNum d ng nb D N`);
`IsotypicW.frontTime C gens D N = IsoCenterGenW.time … + IsoMinpolyZW.time d bz + S + 40` with the
cited bound `S = citedPolyBound C.c (intListSize (minpolyZ (centerGen gens)))` at the actual call
argument; `IsotypicW.time = frontTime + IsoSummandsW.time d (numSummands F gens) S bSum bEval + 20`
and `sumTime = frontTime + IsoSumBasisW.time d (numSummands F gens) S bSum bProd + 20`
(`alloc`/`sumAlloc` analogous), all explicit polynomials in `d`, `|gens|`, `|algBasis gens|`,
`|centerBasis gens| ≤ d²`, the bit sizes of `D`, `N`, `cenDen gens D`, and `S`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm.Isotypic

/-! ### Level F: heights -/

namespace IsoSum

variable {d : ℕ}

/-- The zero matrix is scaled by anything. -/
theorem scaled_zero (D N : ℕ) : IsoAlg.Scaled (0 : Mat d) D N :=
  fun _ _ => ⟨0, by simp, Nat.zero_le _⟩

/-- **Sums with scaled coefficients.** If `Dc • c j` are integers of absolute value at most `Sc`
and every `B j` is `Scaled (B j) DB NB`, then `Σ_j c j • B j` is
`Scaled (Dc * DB) (n * Sc * NB)`. -/
theorem scaled_sum_smul {n : ℕ} {B : Fin n → Mat d} {c : Fin n → ℚ} {Dc Sc DB NB : ℕ}
    (hc : ∀ j, ∃ z : ℤ, (Dc : ℚ) * c j = z ∧ z.natAbs ≤ Sc)
    (hB : ∀ j, IsoAlg.Scaled (B j) DB NB) :
    IsoAlg.Scaled (∑ j, c j • B j) (Dc * DB) (n * Sc * NB) := by
  intro r s
  choose zc hzc hzcS using hc
  have hB' : ∀ j (r s : Fin d), ∃ z : ℤ, (DB : ℚ) * B j r s = z ∧ z.natAbs ≤ NB :=
    fun j r s => hB j r s
  choose zb hzb hzbN using hB'
  refine ⟨∑ j, zc j * zb j r s, ?_, ?_⟩
  · rw [Matrix.sum_apply, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ← hzc j, ← hzb j r s]
    push_cast
    ring
  · calc (∑ j, zc j * zb j r s).natAbs ≤ ∑ j, (zc j * zb j r s).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _j : Fin n, Sc * NB := Finset.sum_le_sum fun j _ => by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hzcS j) (hzbN j r s)
      _ = n * Sc * NB := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- `A + u • B` for a natural number `u`. -/
theorem scaled_add_smul {A B : Mat d} {D N₁ N₂ : ℕ} (hA : IsoAlg.Scaled A D N₁)
    (hB : IsoAlg.Scaled B D N₂) (u : ℕ) :
    IsoAlg.Scaled (A + (u : ℚ) • B) D (N₁ + u * N₂) := by
  intro i j
  obtain ⟨za, hza, hzaN⟩ := hA i j
  obtain ⟨zb, hzb, hzbN⟩ := hB i j
  refine ⟨za + u * zb, ?_, ?_⟩
  · have e : (D : ℚ) * (A + (u : ℚ) • B) i j = (D : ℚ) * A i j + (u : ℚ) * ((D : ℚ) * B i j) := by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e, hza, hzb]
    push_cast
    ring
  · calc (za + u * zb).natAbs ≤ za.natAbs + (u * zb).natAbs := Int.natAbs_add_le _ _
      _ = za.natAbs + u * zb.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ N₁ + u * N₂ := Nat.add_le_add hzaN (Nat.mul_le_mul_left _ hzbN)

/-- The entries of the kernel vectors computed by `IsoKer.vecs`, cleared by the absolute value of
the pivot determinant, are integers bounded by `stageEntryBound` (cslib-frontier's
`buildKernelVec`: the entries are `-e_pj / Δ`, `1` or `0`). -/
theorem vecs_scaled (M : RatTable) {b : ℕ}
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b) :
    ∀ c ∈ IsoKer.vecs M, ∀ i, ∃ z : ℤ,
      (((IsoKer.elimState M).pivotDet.natAbs : ℕ) : ℚ) * c i = z ∧
        z.natAbs ≤ stageEntryBound M.numRows M.numCols (2 ^ ((M.numCols + 1) * b)) := by
  intro c hc i
  rw [IsoKer.vecs_eq] at hc
  obtain ⟨hR, hC, hdet0, hrow, -, hS, hdetS⟩ := IsoKer.elimState_facts M hb
  unfold IsoKer.tailVecs at hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
  have hjn : j < M.numCols := by
    unfold computeNonPivotCols at hj
    exact List.mem_range.1 (List.mem_filter.1 hj).1
  simp only
  rw [IsoKer.buildKernelVec_getD _ j (by rw [hC]; exact i.2)]
  set st := IsoKer.elimState M with hst
  unfold IsoKer.entry
  split
  · rename_i p c' hfind
    have hp : p ∈ st.pivotRows := (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).1
    have hpR : p < M.numRows := hrow p hp
    have he := hS p hpR j hjn
    have hΔ : (st.pivotDet : ℚ) ≠ 0 := by exact_mod_cast hdet0
    rcases lt_or_gt_of_ne hdet0 with hneg | hpos
    · refine ⟨st.table.entry p j, ?_, he⟩
      have habs : ((st.pivotDet.natAbs : ℕ) : ℚ) = -(st.pivotDet : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hneg)]
      rw [habs, Rat.divInt_eq_div]
      push_cast
      field_simp
    · refine ⟨-st.table.entry p j, ?_, by rw [Int.natAbs_neg]; exact he⟩
      have habs : ((st.pivotDet.natAbs : ℕ) : ℚ) = (st.pivotDet : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]
      rw [habs, Rat.divInt_eq_div]
      push_cast
      field_simp
  · split_ifs
    · exact ⟨(st.pivotDet.natAbs : ℤ), by rw [mul_one, Int.cast_natCast],
        by rw [Int.natAbs_natCast]; exact hdetS⟩
    · exact ⟨0, by rw [mul_zero, Int.cast_zero], Nat.zero_le _⟩

/-- The denominator `|Δ| · D^(d² + 1)` of the basis of the center (`Δ` the pivot determinant of
the elimination of the commutator equations). -/
def cenDen (gens : List (Mat d)) (D : ℕ) : ℕ :=
  (IsoKer.elimState (IsoMat.tab (commFn gens (algBasis gens)))).pivotDet.natAbs *
    D ^ (d * d + 1)

/-- The numerator bound of the basis of the center. -/
def cenNum (d ng nb D N : ℕ) : ℕ :=
  nb * IsoComm.kerBound d ng nb D N * IsoAlg.wordBound d D N (d * d + 1)

/-- The denominator of the basis of the center is positive. -/
theorem cenDen_pos (gens : List (Mat d)) {D : ℕ} (hD : 0 < D) : 0 < cenDen gens D := by
  unfold cenDen
  have h := (IsoKer.elimState_inv (IsoMat.tab (commFn gens (algBasis gens)))).pivotDet_ne_zero
  have : 0 < (IsoKer.elimState (IsoMat.tab (commFn gens (algBasis gens)))).pivotDet.natAbs :=
    Int.natAbs_pos.2 h
  positivity

/-- **The basis of the center is scaled** by `cenDen gens D`, with numerators at most
`cenNum`. -/
theorem centerBasis_scaled (gens : List (Mat d)) {D N : ℕ} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N) :
    ∀ b ∈ centerBasis gens,
      IsoAlg.Scaled b (cenDen gens D) (cenNum d gens.length (algBasis gens).length D N) := by
  intro b hb
  rw [IsoComm.centerBasis_eq] at hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  have hK := vecs_scaled _ (IsoComm.tab_commFn_bound hD hgen) c hc
  have hW : ∀ i : Fin (algBasis gens).length, IsoAlg.Scaled ((algBasis gens).get i)
      (D ^ (d * d + 1)) (IsoAlg.wordBound d D N (d * d + 1)) := fun i =>
    (IsoAlg.words_algBasis gens _ (List.get_mem _ _)).scaled hD hgen
  exact scaled_sum_smul hK hW

/-- The denominator of the basis of the center is at most `kerBound · D^(d² + 1)`. -/
theorem cenDen_le (gens : List (Mat d)) {D N : ℕ} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N) :
    cenDen gens D ≤
      IsoComm.kerBound d gens.length (algBasis gens).length D N * D ^ (d * d + 1) := by
  unfold cenDen
  obtain ⟨-, -, -, -, -, -, h⟩ :=
    IsoKer.elimState_facts _ (IsoComm.tab_commFn_bound hD hgen (gens := gens))
  exact Nat.mul_le_mul_right _ h

/-- The Horner form `b₀ + u (b₁ + u (b₂ + …))`. -/
def horner (bs : List (Mat d)) (u : ℚ) : Mat d := bs.foldr (fun b H => b + u • H) 0

/-- **`sepElem` in Horner form.** -/
theorem sepElem_eq_horner (bs : List (Mat d)) (u : ℕ) : sepElem bs u = horner bs u := by
  induction bs with
  | nil => simp [sepElem, horner]
  | cons b bs ih =>
    have h : horner (b :: bs) u = b + (u : ℚ) • horner bs u := rfl
    rw [h, ← ih]
    show ∑ j : Fin (bs.length + 1), ((u : ℚ) ^ (j : ℕ)) • (b :: bs).get j =
      b + (u : ℚ) • ∑ j : Fin bs.length, ((u : ℚ) ^ (j : ℕ)) • bs.get j
    rw [Fin.sum_univ_succ, Finset.smul_sum]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, List.get_cons_zero, smul_smul,
      pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl

/-- One step of the Horner form on the suffixes. -/
theorem horner_drop (bs : List (Mat d)) (u : ℚ) {t : ℕ} (ht : t < bs.length) :
    horner (bs.drop t) u = bs[t] + u • horner (bs.drop (t + 1)) u := by
  rw [List.drop_eq_getElem_cons ht]
  rfl

/-- **The Horner form is scaled.** -/
theorem horner_scaled {bs : List (Mat d)} {D N U u : ℕ} (hu : u ≤ U)
    (hB : ∀ b ∈ bs, IsoAlg.Scaled b D N) :
    IsoAlg.Scaled (horner bs u) D (N * (U + 1) ^ bs.length * (bs.length + 1)) := by
  induction bs with
  | nil => exact scaled_zero D _
  | cons b bs ih =>
    have hb := hB b (List.mem_cons_self ..)
    have hs := ih fun c hc => hB c (List.mem_cons_of_mem _ hc)
    have h := scaled_add_smul hb hs u
    refine h.mono ?_
    rw [List.length_cons]
    have h1 : 1 ≤ (U + 1) ^ (bs.length + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : u * (N * (U + 1) ^ bs.length * (bs.length + 1)) ≤
        N * (U + 1) ^ (bs.length + 1) * (bs.length + 1) := by
      calc u * (N * (U + 1) ^ bs.length * (bs.length + 1))
          ≤ (U + 1) * (N * (U + 1) ^ bs.length * (bs.length + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = N * (U + 1) ^ (bs.length + 1) * (bs.length + 1) := by ring
    have h3 : N ≤ N * (U + 1) ^ (bs.length + 1) := Nat.le_mul_of_pos_right _ h1
    calc N + u * (N * (U + 1) ^ bs.length * (bs.length + 1))
        ≤ N * (U + 1) ^ (bs.length + 1) + N * (U + 1) ^ (bs.length + 1) * (bs.length + 1) :=
          Nat.add_le_add h3 h2
      _ = N * (U + 1) ^ (bs.length + 1) * (bs.length + 1 + 1) := by ring

/-- The Horner bound for at most `e` matrices. -/
def hornerNum (N U e : ℕ) : ℕ := N * (U + 1) ^ e * (e + 1)

/-- **The suffixes of the Horner form are scaled** uniformly. -/
theorem horner_drop_scaled {bs : List (Mat d)} {D N U u : ℕ} (hu : u ≤ U)
    (hB : ∀ b ∈ bs, IsoAlg.Scaled b D N) (t : ℕ) :
    IsoAlg.Scaled (horner (bs.drop t) u) D (hornerNum N U bs.length) := by
  have h := horner_scaled (bs := bs.drop t) hu fun b hb => hB b (List.mem_of_mem_drop hb)
  refine h.mono ?_
  unfold hornerNum
  have hl : (bs.drop t).length ≤ bs.length := by simp
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hl)) (by omega)

/-- **`sepElem` is scaled.** -/
theorem sepElem_scaled {bs : List (Mat d)} {D N U u : ℕ} (hu : u ≤ U)
    (hB : ∀ b ∈ bs, IsoAlg.Scaled b D N) :
    IsoAlg.Scaled (sepElem bs u) D (hornerNum N U bs.length) := by
  have h := horner_drop_scaled (bs := bs) hu hB 0
  rw [List.drop_zero] at h
  rw [sepElem_eq_horner]
  exact h

/-- **`evalZ` is scaled**, for at most `L` coefficients of absolute value at most `c`. -/
theorem evalZ_scaled {z : Mat d} {D N : ℕ} (hD : 0 < D) (hz : IsoAlg.Scaled z D N)
    {l : List ℤ} {L c : ℕ} (hL : l.length ≤ L) (hc : ∀ x ∈ l, x.natAbs ≤ c) :
    IsoAlg.Scaled (evalZ l z) (D ^ L) (L * c * IsoAlg.wordBound d D N L) := by
  have h := scaled_sum_smul (B := fun i : Fin l.length => z ^ (i : ℕ))
    (c := fun i : Fin l.length => ((l[i] : ℤ) : ℚ)) (Dc := 1) (Sc := c)
    (DB := D ^ L) (NB := IsoAlg.wordBound d D N L)
    (fun j => ⟨l[j], by push_cast; ring, hc _ (List.getElem_mem _)⟩)
    (fun j => ((IsoMinpoly.isWord_pow z j).mono (by have := j.2; omega)).scaled hD
      (fun g hg => by rw [List.mem_singleton.1 hg]; exact hz))
  rw [one_mul] at h
  refine (show evalZ l z = ∑ i : Fin l.length, ((l[i] : ℤ) : ℚ) • z ^ (i : ℕ) from rfl) ▸
    h.mono ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL)

/-- Numerators and denominators of a scaled matrix are below `2 ^ (log₂ (N + D) + 1)`. -/
theorem scaled_two_pow {A : Mat d} {D N : ℕ} (hD : 0 < D) (h : IsoAlg.Scaled A D N)
    (i j : Fin d) :
    (A i j).num.natAbs ≤ 2 ^ (Nat.log 2 (N + D) + 1) ∧ (A i j).den ≤ 2 ^ (Nat.log 2 (N + D) + 1) := by
  obtain ⟨h₁, h₂⟩ := h.num_den_le hD i j
  have hl := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N + D)).le
  exact ⟨h₁.trans (by omega), h₂.trans (by omega)⟩

end IsoSum

/-! ### Level F: the sizes of the factors -/

namespace IsoSum

/-- **The factors are bounded by the contract's `run_size`**: at most `S` factors, each of at
most `S` coefficients of absolute value at most `2 ^ S`, `S = citedPolyBound C.c (intListSize l)`. -/
theorem factor_bounds {O : Algorithm.FactorOracle} (C : FactorCode O) (l : List ℤ) :
    (O.run l).length ≤ citedPolyBound C.c (intListSize l) ∧
      ∀ f ∈ O.run l, f.length ≤ citedPolyBound C.c (intListSize l) ∧
        ∀ x ∈ f, x.natAbs ≤ 2 ^ citedPolyBound C.c (intListSize l) := by
  have hS := C.run_size l
  obtain ⟨S, hSdef⟩ : ∃ S, citedPolyBound C.c (intListSize l) = S := ⟨_, rfl⟩
  rw [hSdef] at hS ⊢
  unfold intListListSize at hS
  refine ⟨by omega, fun f hf => ?_⟩
  have h₁ : intListSize f ≤ ((O.run l).map intListSize).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨f, hf, rfl⟩)
  have hf₂ : intListSize f ≤ S := by omega
  unfold intListSize at hf₂
  refine ⟨by omega, fun x hx => ?_⟩
  have h₂ : intBitSize x ≤ (f.map intBitSize).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h₃ : intBitSize x = Nat.log 2 x.natAbs + 1 := rfl
  have hl := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x.natAbs
  calc x.natAbs ≤ 2 ^ (Nat.log 2 x.natAbs + 1) := hl.le
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

end IsoSum

/-! ### Level F: clearing the denominators of the minimal polynomial -/

namespace IsoSum

variable {d : ℕ}

/-- A list is read back from its entries. -/
theorem map_range_getD {α : Type*} (l : List α) (x : α) :
    (List.range l.length).map (fun j => l.getD j x) = l := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]

/-- The one-row table of a list of rationals. -/
abbrev rowTab (l : List ℚ) : RatTable :=
  IsoMat.tab (fun _ : Fin 1 => fun j : Fin l.length => l.getD j 0)

/-- **`clearRow` through `clearDenoms`** of the one-row table. -/
theorem clearDenoms_rowTab (l : List ℚ) :
    (List.range (clearDenoms (rowTab l)).numCols).map (fun j => (clearDenoms (rowTab l)).entry 0 j)
      = clearRow l := by
  have hrow : normalizedRatRow (rowTab l) 0 = l := by
    unfold normalizedRatRow
    have : (fun j => (rowTab l).entry 0 j) = fun j => l.getD j 0 := by
      funext j
      simp only [RatTable.entry, IsoMat.tab, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero]
      by_cases hj : j < l.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
      · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    rw [this]
    exact map_range_getD l 0
  have hent : ∀ j, (clearDenoms (rowTab l)).entry 0 j = (clearRow l).getD j 0 := by
    intro j
    show ((List.map (fun i => clearRow (normalizedRatRow (rowTab l) i)) (List.range 1)).getD 0
      []).getD j 0 = _
    simp only [List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, hrow]
  have hcols : (clearDenoms (rowTab l)).numCols = (clearRow l).length := by
    simp [clearDenoms, clearRow, IsoMat.tab]
  rw [hcols]
  simp only [hent]
  exact map_range_getD _ 0

/-- **A one-row integer table as a list**: the cells from `p + 1` on are the `IntListAt` of its
row. -/
theorem intListAt_of_intTableAt {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {T : IntTable}
    (h : IntTableAt w m p T f) (h1 : T.numRows = 1) :
    IntListAt w m (p + 1) ((List.range T.numCols).map fun j => T.entry 0 j) f := by
  obtain ⟨-, hsz, -, hc, hent⟩ := h
  rw [h1] at hsz
  refine ⟨by simp; omega, by simp; exact hc, fun i hi => ?_⟩
  have hi' : i < T.numCols := by simpa using hi
  have := hent 0 (by omega) i hi'
  rw [show p + 2 + (0 * T.numCols + i) = p + 1 + 1 + i by ring] at this
  simpa using this

/-- **The coefficients of the minimal polynomial are bounded** by `2 ^ relK (d²) d b`. -/
theorem minpolyCoeffs_bound (z : Mat d) {b : ℕ}
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b) :
    ∀ q ∈ minpolyCoeffs z, q.num.natAbs ≤ 2 ^ relK (d * d) d b ∧
      q.den ≤ 2 ^ relK (d * d) d b := by
  obtain ⟨x, hx, hlen⟩ := IsoMinpoly.exists_powSolve_minpolyDeg z
  have hS : relSolBound (d * d) d b < 2 ^ relK (d * d) d b :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  intro q hq
  rw [IsoMinpoly.minpolyCoeffs_eq z hx] at hq
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
    have := IsoMinpoly.sol_bound z (IsoMinpoly.minpolyDeg_le z) hbits hx c
    rw [List.getD_eq_getElem _ _ hc] at this
    rw [Rat.num_neg_eq_neg_num, Int.natAbs_neg, Rat.den_neg_eq_den]
    exact ⟨by omega, by omega⟩
  · rw [List.mem_singleton.1 hq]
    exact ⟨by rw [Rat.num_one]; exact Nat.one_le_two_pow,
      by rw [Rat.den_one]; exact Nat.one_le_two_pow⟩

end IsoSum

/-! ### Clearing denominators of a vector -/

namespace IsoClearRowW

/-- The list of `IsoRowTabW` (bank register `IsoRowTabW.pv`). -/
abbrev rtPv : Fin 69 := 0
/-- The frontier of `IsoRowTabW` (bank register `IsoRowTabW.frontier`). -/
abbrev rtFrontier : Fin 69 := 1
/-- The result of `IsoRowTabW` (bank register `IsoRowTabW.res`). -/
abbrev rtRes : Fin 69 := 2
/-- The table of `ClearDenomsW` (bank register `ClearDenomsW.pm`). -/
abbrev cdPm : Fin 69 := 36
/-- The radix of `ClearDenomsW` (bank register `ClearDenomsW.beta`). -/
abbrev cdBeta : Fin 69 := 37
/-- The half width of `ClearDenomsW` (bank register `ClearDenomsW.half`). -/
abbrev cdHalf : Fin 69 := 38
/-- The frontier of `ClearDenomsW` (bank register `ClearDenomsW.frontier`). -/
abbrev cdFrontier : Fin 69 := 39
/-- The result of `ClearDenomsW` (bank register `ClearDenomsW.res`). -/
abbrev cdRes : Fin 69 := 40
/-- The address of the vector (preserved). -/
abbrev pv : Fin 69 := 58
/-- The radix (preserved). -/
abbrev beta : Fin 69 := 59
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 69 := 60
/-- The frontier. -/
abbrev frontier : Fin 69 := 61
/-- The result: the address of the integer list. -/
abbrev res : Fin 69 := 62
/-- Constant one. -/
abbrev one : Fin 69 := 63
/-- Scratch. -/
abbrev t : Fin 69 := 64
/-- The length `n` of the vector. -/
abbrev nn : Fin 69 := 65
/-- The address of the one-element list of vectors. -/
abbrev plist : Fin 69 := 66
/-- The address of the one-row table. -/
abbrev ptab : Fin 69 := 67

/-- **Clearing the denominators of a vector** (`clearRow`): the one-element list `[1, n, pv]` at
the frontier, its row table (`IsoRowTabW`), cslib's `clearDenoms` of the table (`ClearDenomsW`),
and the integer list read in place from the second header cell of the integer table. -/
def program : Code .standard 69 := ram[
  one ← #1; nn ← *pv;
  plist ← frontier; *plist ← one; t ← plist + one; *t ← nn; t ← t + one; *t ← pv; t ← t + one;
  frontier ← t;
  rtPv ← plist; rtFrontier ← frontier;
  ⟪IsoRowTabW.program.rename (natBank (by norm_num))⟫;
  ptab ← rtRes; frontier ← rtFrontier;
  cdPm ← ptab; cdBeta ← beta; cdHalf ← half; cdFrontier ← frontier;
  ⟪ClearDenomsW.program.rename (natBank (by norm_num))⟫;
  t ← cdRes; res ← t + one; frontier ← cdFrontier ]

/-- The instruction bound, for a vector of length `n` with numerators and denominators at most
`2 ^ b`. -/
def time (n b : ℕ) : ℕ := IsoRowTabW.time 1 n + ClearDenomsW.time 1 n b + 30

/-- The cells allocated at the frontier. -/
def alloc (n b : ℕ) : ℕ := 3 + IsoRowTabW.alloc 1 n + ClearDenomsW.alloc 1 n b

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 69} (hq : 58 ≤ q.val) :
    q ≠ rtPv ∧ q ≠ rtFrontier ∧ q ≠ cdPm ∧ q ≠ cdBeta ∧ q ≠ cdHalf ∧ q ≠ cdFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

set_option maxHeartbeats 2000000 in
/-- **Clearing the denominators of a vector on the word RAM (Lemma 15, `minpolyZ`).** For a
vector of the entries of a list `l` of rationals at `pv` below the frontier `f` (`VecAt` of
`fun j : Fin n => l.getD j 0`, `n = l.length`), the radix in `beta`, `w / 2` in `half`,
numerators and denominators at most `2 ^ b`, and `f + alloc n b` fitting a word, the program
writes the integer list `clearRow l` (`IntListAt`; for `l = minpolyCoeffs z` this is
`minpolyZ z`) at the address in `res`, at or above `f`, within `time n b` instructions. Memory
below `f`, the radix, `half` and `pv` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 69) {l : List ℚ} {n b f : ℕ} (hn : n = l.length)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hv : VecAt w x.mem (x.regs pv) (fun j : Fin n => l.getD j 0) f)
    (hb : ∀ q ∈ l, q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc n b)) :
    ∃ y, ExecWithin w program x y (time n b) ∧ f ≤ y.regs res ∧
      IntListAt w y.mem (y.regs res) (clearRow l) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pv = x.regs pv := by
  subst hn
  obtain ⟨pV, hpV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hpV] at hv ⊢
  have hlen : x.mem pV = l.length := hv.2.1
  have hpVf : pV + l.length < f := hv.1
  have hal : alloc l.length b = 3 + IsoRowTabW.alloc 1 l.length +
      ClearDenomsW.alloc 1 l.length b := rfl
  rw [hal] at hfit ⊢
  unfold time
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf3 : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpV, hlen, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update (Function.update (Function.update x.mem f 1) (f + 1)
      l.length) (f + 1 + 1) pV := by subst hx₁; rfl
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by
    rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hV₁ : VecListAt w x₁.mem f (fun _ : Fin 1 => fun j : Fin l.length => l.getD j 0)
      (f + 3) := by
    refine ⟨by omega, by rw [em₁, Function.update_of_ne (by omega), Function.update_of_ne
      (by omega), Function.update_self], by rw [em₁, Function.update_of_ne (by omega),
      Function.update_self], fun j => ?_⟩
    have hj : (j : ℕ) = 0 := by omega
    rw [hj, show f + 2 + 0 = f + 1 + 1 by omega, em₁, Function.update_self]
    exact (hv.mono_mem fun a ha => by rw [← em₁]; exact hm₁ a (by omega)).mono (by omega)
  wram_call (IsoRowTabW.exec (x₁.comap (natBank (k := 15) (n := 69) (by norm_num)))
    (V := fun _ : Fin 1 => fun j : Fin l.length => l.getD j 0) (f := f + 3)
    (by show x₁.regs rtFrontier = f + 3; subst hx₁; iso_simp_omega)
    (by show VecListAt w x₁.mem (x₁.regs rtPv) _ (f + 3); subst hx₁; wram_simp
        exact hV₁)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hT₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hr₂ : y₂.regs rtRes = f + 3 := hres₂
  have hF₂ : y₂.regs rtFrontier = f + 3 + IsoRowTabW.alloc 1 l.length := hfr₂
  have hT₂' : RatTableAt w y₂.mem (f + 3) (IsoSum.rowTab l)
      (f + 3 + IsoRowTabW.alloc 1 l.length) := hF₂ ▸ hT₂
  have hm₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a (by omega), hm₁ a ha]
  have g₂ : ∀ q : Fin 69, 58 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂ : ∀ q : Fin 69, 58 ≤ q.val → q ≠ one → q ≠ nn → q ≠ plist → q ≠ t → q ≠ frontier →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    obtain ⟨c₁, c₂, -⟩ := bank_ne hq
    rw [g₂ q hq]; subst hx₁; wram_simp
  have k₂one : y₂.regs one = 1 := by rw [g₂ one (by decide)]; subst hx₁; wram_simp
  have hbT : ∀ i < (IsoSum.rowTab l).numRows, ∀ j < (IsoSum.rowTab l).numCols,
      ((IsoSum.rowTab l).entry i j).num.natAbs ≤ 2 ^ b ∧
        ((IsoSum.rowTab l).entry i j).den ≤ 2 ^ b := by
    intro i hi j hj
    have he := IsoMat.tab_entry (fun _ : Fin 1 => fun j : Fin l.length => l.getD j 0) hi hj
    show ((IsoMat.tab (fun _ : Fin 1 => fun j : Fin l.length => l.getD j 0)).entry i j).num.natAbs
      ≤ 2 ^ b ∧ ((IsoMat.tab (fun _ : Fin 1 => fun j : Fin l.length => l.getD j 0)).entry i j).den
      ≤ 2 ^ b
    rw [he]
    have hj' : j < l.length := hj
    simp only
    rw [List.getD_eq_getElem _ _ hj']
    exact hb _ (List.getElem_mem _)
  set F₂ := f + 3 + IsoRowTabW.alloc 1 l.length with hF₂def
  wram_exec [hr₂, hF₂, k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hbeta, k₂ half (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hhalf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (ClearDenomsW.exec hw (x₃.comap (natBank (k := 58) (n := 69) (by norm_num)))
    (M := IsoSum.rowTab l) (b := b) (f := F₂)
    (by show x₃.regs cdBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs cdHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs cdFrontier = F₂; subst hx₃; wram_simp)
    (by show RatTableAt w x₃.mem (x₃.regs cdPm) _ F₂; rw [em₃]; subst hx₃; wram_simp
        exact hT₂')
    hbT (by
      have : F₂ + ClearDenomsW.alloc (IsoSum.rowTab l).numRows (IsoSum.rowTab l).numCols b ≤
          f + (3 + IsoRowTabW.alloc 1 l.length + ClearDenomsW.alloc 1 l.length b) := by
        simp only [IsoMat.tab]; omega
      exact hfit.of_le this))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hI₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  have hr₃ : y₃.regs cdRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs cdFrontier = F' := ⟨_, rfl⟩
  have hI₃' : IntTableAt w y₃.mem F₂ (clearDenoms (IsoSum.rowTab l)) F₃ := hF₃ ▸ hI₃
  have hL₃ : IntListAt w y₃.mem (F₂ + 1) (clearRow l) F₃ := by
    have h := IsoSum.intListAt_of_intTableAt hI₃' (by simp [clearDenoms, IsoMat.tab])
    rw [IsoSum.clearDenoms_rowTab] at h
    exact h
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + ClearDenomsW.alloc 1 l.length b := by
    have := hF₃ ▸ hhi₃
    simpa [IsoMat.tab] using this
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 69, 58 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ hq)
  have k₃ : ∀ q : Fin 69, 58 ≤ q.val → q ≠ one → q ≠ nn → q ≠ plist → q ≠ t → q ≠ frontier →
      q ≠ ptab → y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by
    obtain ⟨-, -, c₃, c₄, c₅, c₆⟩ := bank_ne hq
    rw [g₃ q hq]; subst hx₃; wram_simp; exact k₂ q hq h₁ h₂ h₃ h₄ h₅
  have hfF : Fits w (F₂ + 1) := hfit.of_le (by unfold ClearDenomsW.alloc; omega)
  have k₃one : y₃.regs one = 1 := by rw [g₃ one (by decide)]; subst hx₃; wram_simp [k₂one]
  have htT : ClearDenomsW.time (IsoSum.rowTab l).numRows (IsoSum.rowTab l).numCols b =
      ClearDenomsW.time 1 l.length b := by simp [IsoMat.tab]
  wram_exec [hr₃, hF₃, k₃one]
  refine ⟨by wram_simp; omega, by wram_simp; exact hL₃, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₃ a (by omega), hm₂ a ha]
  · wram_simp
    rw [k₃ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hbeta]
  · wram_simp
    rw [k₃ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hhalf]
  · wram_simp
    rw [k₃ pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hpV]

/-- **Clearing the denominators of a vector on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 69 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {l : List ℚ} {n b f : ℕ} (hn : n = l.length)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hv : VecAt w x.mem (x.regs (g pv)) (fun j : Fin n => l.getD j 0) f)
    (hb : ∀ q ∈ l, q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc n b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n b) ∧ f ≤ y.regs (g res) ∧
      IntListAt w y.mem (y.regs (g res)) (clearRow l) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pv) = x.regs (g pv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hn hbeta hhalf hf hv hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end IsoClearRowW

/-! ### The integer minimal polynomial -/

namespace IsoSumMono

/-- `IsoClearRowW.time` is monotone in the length. -/
theorem clearRow_time_le {n n' b : ℕ} (hn : n ≤ n') :
    IsoClearRowW.time n b ≤ IsoClearRowW.time n' b := by
  unfold IsoClearRowW.time IsoRowTabW.time ClearDenomsW.time ClearDenomsW.size
    ClearDenomsW.prodTime ClearDenomsW.entryTime
  gcongr

/-- `IsoClearRowW.alloc` is monotone in the length. -/
theorem clearRow_alloc_le {n n' b : ℕ} (hn : n ≤ n') :
    IsoClearRowW.alloc n b ≤ IsoClearRowW.alloc n' b := by
  unfold IsoClearRowW.alloc IsoRowTabW.alloc ClearDenomsW.alloc ClearDenomsW.rowAlloc
    ClearDenomsW.size ClearDenomsW.prodAlloc ClearDenomsW.entryAlloc
  gcongr

end IsoSumMono

namespace IsoMinpolyZW

/-- The matrix of `IsoMinpolyW` (bank register `IsoMinpolyW.pz`). -/
abbrev mpPz : Fin 152 := 124
/-- The dimension of `IsoMinpolyW` (bank register `IsoMinpolyW.dd`). -/
abbrev mpDd : Fin 152 := 125
/-- The radix of `IsoMinpolyW` (bank register `IsoMinpolyW.beta`). -/
abbrev mpBeta : Fin 152 := 126
/-- The half width of `IsoMinpolyW` (bank register `IsoMinpolyW.half`). -/
abbrev mpHalf : Fin 152 := 127
/-- The frontier of `IsoMinpolyW` (bank register `IsoMinpolyW.frontier`). -/
abbrev mpFrontier : Fin 152 := 128
/-- The result of `IsoMinpolyW` (bank register `IsoMinpolyW.res`). -/
abbrev mpRes : Fin 152 := 129
/-- The vector of `IsoClearRowW` (bank register `IsoClearRowW.pv`). -/
abbrev crPv : Fin 152 := 58
/-- The radix of `IsoClearRowW` (bank register `IsoClearRowW.beta`). -/
abbrev crBeta : Fin 152 := 59
/-- The half width of `IsoClearRowW` (bank register `IsoClearRowW.half`). -/
abbrev crHalf : Fin 152 := 60
/-- The frontier of `IsoClearRowW` (bank register `IsoClearRowW.frontier`). -/
abbrev crFrontier : Fin 152 := 61
/-- The result of `IsoClearRowW` (bank register `IsoClearRowW.res`). -/
abbrev crRes : Fin 152 := 62
/-- The address of the flattened matrix `z` (preserved). -/
abbrev pz : Fin 152 := 144
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 152 := 145
/-- The radix (preserved). -/
abbrev beta : Fin 152 := 146
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 152 := 147
/-- The frontier. -/
abbrev frontier : Fin 152 := 148
/-- The result: the address of the integer list `minpolyZ z`. -/
abbrev res : Fin 152 := 149
/-- The address of the coefficient vector `minpolyCoeffs z`. -/
abbrev pcoef : Fin 152 := 150

/-- **The integer minimal polynomial** `minpolyZ z`: the minimal polynomial (`IsoMinpolyW`), then
its cleared denominators (`IsoClearRowW`), in the bank `0, …, 143`. -/
def program : Code .standard 152 := ram[
  mpPz ← pz; mpDd ← dd; mpBeta ← beta; mpHalf ← half; mpFrontier ← frontier;
  ⟪IsoMinpolyW.program.rename (natBank (by norm_num))⟫;
  pcoef ← mpRes; frontier ← mpFrontier;
  crPv ← pcoef; crBeta ← beta; crHalf ← half; crFrontier ← frontier;
  ⟪IsoClearRowW.program.rename (natBank (by norm_num))⟫;
  res ← crRes; frontier ← crFrontier ]

/-- The instruction bound, for powers `z^0, …, z^d` of numerators and denominators at most
`2 ^ b`. -/
def time (d b : ℕ) : ℕ := IsoMinpolyW.time d b + IsoClearRowW.time (d + 1) (relK (d * d) d b) + 20

/-- The cells allocated at the frontier. -/
def alloc (d b : ℕ) : ℕ := IsoMinpolyW.alloc d b + IsoClearRowW.alloc (d + 1) (relK (d * d) d b)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 152} (hq : 144 ≤ q.val) :
    q ≠ mpPz ∧ q ≠ mpDd ∧ q ≠ mpBeta ∧ q ≠ mpHalf ∧ q ≠ mpFrontier ∧ q ≠ crPv ∧ q ≠ crBeta ∧
      q ≠ crHalf ∧ q ≠ crFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

set_option maxHeartbeats 2000000 in
/-- **The integer minimal polynomial on the word RAM (Lemma 15, `minpolyZ`).** For a `d × d`
matrix `z` flattened at `pz` below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in
`half`, numerators and denominators of the entries of `z^0, …, z^d` at most `2 ^ b`, and
`f + alloc d b` fitting a word, the program writes the integer list `minpolyZ z` (`IntListAt`) at
the address in `res`, at or above `f`, within `time d b` instructions. Memory below `f`, the
radix, `half`, `pz` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 152) {d : ℕ} {z : Mat d} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w program x y (time d b) ∧ f ≤ y.regs res ∧
      IntListAt w y.mem (y.regs res) (minpolyZ z) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pz = x.regs pz ∧ y.regs dd = d := by
  obtain ⟨pZ, hpZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hpZ] at hz ⊢
  have hal : alloc d b = IsoMinpolyW.alloc d b + IsoClearRowW.alloc (d + 1) (relK (d * d) d b) :=
    rfl
  rw [hal] at hfit ⊢
  unfold time
  have hn : minpolyDeg z + 1 ≤ d + 1 := by have := IsoMinpoly.minpolyDeg_le z; omega
  have hCA := IsoSumMono.clearRow_alloc_le (b := relK (d * d) d b) hn
  have hCT := IsoSumMono.clearRow_time_le (b := relK (d * d) d b) hn
  unfold program
  wram_exec [hpZ, hdd, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoMinpolyW.exec hw (x₁.comap (natBank (k := 144) (n := 152) (by norm_num)))
    (z := z) (b := b) (f := f)
    (by show x₁.regs mpBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs mpHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs mpFrontier = f; subst hx₁; wram_simp)
    (by show x₁.regs mpDd = d; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs mpPz) _ f; rw [em₁]; subst hx₁; wram_simp; exact hz)
    hbits (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨-, hlo₁R, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y₁.regs mpRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mpFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecAt w y₁.mem PC
      (fun j : Fin (minpolyDeg z + 1) => (minpolyCoeffs z).getD j.val 0) F₁ := hPC ▸ hF₁ ▸ hV₁
  have hlo₁R' : f ≤ PC := hPC ▸ hlo₁R
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + IsoMinpolyW.alloc d b := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 152, 144 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 152, 144 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, -⟩ := bank_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  wram_exec [hPC, hF₁, k₁ beta (by decide), hbeta, k₁ half (by decide), hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoClearRowW.exec hw (x₂.comap (natBank (k := 69) (n := 152) (by norm_num)))
    (l := minpolyCoeffs z) (n := minpolyDeg z + 1) (b := relK (d * d) d b) (f := F₁)
    (IsoMinpoly.length_minpolyCoeffs' z).symm
    (by show x₂.regs crBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs crHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs crFrontier = F₁; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs crPv) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hV₁')
    (IsoSum.minpolyCoeffs_bound z hbits) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hlo₂R, hL₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨RL, hRL⟩ : ∃ p, y₂.regs crRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs crFrontier = F' := ⟨_, rfl⟩
  have hL₂' : IntListAt w y₂.mem RL (minpolyZ z) F₂ := hRL ▸ hF₂ ▸ hL₂
  have hlo₂R' : F₁ ≤ RL := hRL ▸ hlo₂R
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoClearRowW.alloc (minpolyDeg z + 1) (relK (d * d) d b) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 152, 144 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂ : ∀ q : Fin 152, 144 ≤ q.val → q ≠ pcoef → q ≠ frontier → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, c₆, c₇, c₈, c₉⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq
  wram_exec [hRL, hF₂]
  refine ⟨by wram_simp; omega, by wram_simp; exact hL₂', by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₂ a (by omega), hm₁ a ha]
  · wram_simp; rw [k₂ beta (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [k₂ half (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [k₂ pz (by decide) (by decide) (by decide), hpZ]
  · wram_simp; rw [k₂ dd (by decide) (by decide) (by decide), hdd]

/-- **The integer minimal polynomial on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 152 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {z : Mat d} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d z) f)
    (hbits : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d b) ∧ f ≤ y.regs (g res) ∧
      IntListAt w y.mem (y.regs (g res)) (minpolyZ z) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pz) = x.regs (g pz) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hz hbits hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IsoMinpolyZW

/-! ### The separating element `z_u` -/

namespace IsoSum

/-- A word `u` has at most `u` digits. -/
theorem digitLen_le_self {w : ℕ} (hw : 2 ≤ w) (u : ℕ) : digitLen w u ≤ u := by
  rw [digitLen_le_iff hw]
  calc u < 2 ^ u := Nat.lt_two_pow_self
    _ ≤ radix w ^ u := Nat.pow_le_pow_left (one_lt_radix hw) u

end IsoSum

namespace IsoSepElemW

/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev nwVv : Fin 127 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev nwBeta : Fin 127 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev nwFrontier : Fin 127 := 2
/-- The vectors of `LinComb` (bank register `LinComb.pv`). -/
abbrev lcPv : Fin 127 := 90
/-- The coefficients of `LinComb` (bank register `LinComb.pc`). -/
abbrev lcPc : Fin 127 := 91
/-- The radix of `LinComb` (bank register `LinComb.beta`). -/
abbrev lcBeta : Fin 127 := 92
/-- The half width of `LinComb` (bank register `LinComb.half`). -/
abbrev lcHalf : Fin 127 := 93
/-- The frontier of `LinComb` (bank register `LinComb.frontier`). -/
abbrev lcFrontier : Fin 127 := 94
/-- The result of `LinComb` (bank register `LinComb.res`). -/
abbrev lcRes : Fin 127 := 95
/-- The address of the list `bs` of matrices (`MatListAt`; preserved). -/
abbrev pB : Fin 127 := 106
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 127 := 107
/-- The index `u` (preserved). -/
abbrev uu : Fin 127 := 108
/-- The radix (preserved). -/
abbrev beta : Fin 127 := 109
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 127 := 110
/-- The frontier. -/
abbrev frontier : Fin 127 := 111
/-- The result: the address of the flattened matrix `z_u`. -/
abbrev res : Fin 127 := 112
/-- The number `e` of matrices. -/
abbrev ee : Fin 127 := 113
/-- The number `t` of Horner steps done. -/
abbrev tt : Fin 127 := 114
/-- The index `e - 1 - t` of the matrix of the step. -/
abbrev jj : Fin 127 := 115
/-- The address of the coefficient vector `[1, u]`. -/
abbrev pc : Fin 127 := 116
/-- The address of the current Horner value. -/
abbrev pH : Fin 127 := 117
/-- Constant one. -/
abbrev one : Fin 127 := 118
/-- Constant two. -/
abbrev two : Fin 127 := 119
/-- Constant zero. -/
abbrev zero : Fin 127 := 120
/-- `d * d`. -/
abbrev dsq : Fin 127 := 121
/-- Scratch. -/
abbrev s : Fin 127 := 122
/-- Scratch. -/
abbrev q : Fin 127 := 123
/-- The address of the rational `1`. -/
abbrev p1 : Fin 127 := 124
/-- The address of the block `[1, 1]` of the number `1`. -/
abbrev nb1 : Fin 127 := 125
/-- The address of the rational `u`. -/
abbrev pu : Fin 127 := 126

/-- The rationals `1` (`[f + 2, f + 3, 0, 1, 1]` at `f`) and `u` (`[f + 7, f + 3, 0]` at `f + 5`,
then the block of `u` by `NatOfWord`), the coefficient vector `[1, u]`, and the zero matrix
(`LinComb` of no vectors). -/
def init : Code .standard 127 := ram[
  one ← #1; two ← #2; zero ← #0; dsq ← dd * dd; ee ← *pB;
  p1 ← frontier; q ← p1 + two; *p1 ← q; nb1 ← q + one; q ← p1 + one; *q ← nb1;
  q ← p1 + two; *q ← zero; *nb1 ← one; q ← nb1 + one; *q ← one;
  pu ← q + one; q ← pu + two; *pu ← q; q ← pu + one; *q ← nb1; q ← q + one; *q ← zero;
  q ← q + one;
  nwVv ← uu; nwBeta ← beta; nwFrontier ← q;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  frontier ← nwFrontier;
  pc ← frontier; *pc ← two; q ← pc + one; *q ← p1; q ← q + one; *q ← pu;
  q ← q + one; *q ← zero; s ← q + one; *s ← dsq; s ← s + one; *s ← zero; frontier ← s + one;
  lcPv ← q; lcPc ← s; lcBeta ← beta; lcHalf ← half; lcFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  pH ← lcRes; frontier ← lcFrontier; tt ← #0 ]

/-- One Horner step: `H ← b_j + u • H` for `j = e - 1 - t` (`LinComb` of `[b_j, H]` with the
coefficients `[1, u]`). -/
def step : Code .standard 127 := ram[
  jj ← ee - tt; jj ← jj - one;
  q ← pB + two; q ← q + jj; s ← *q;
  q ← frontier; *q ← two; q ← q + one; *q ← dsq; q ← q + one; *q ← s; q ← q + one; *q ← pH;
  s ← frontier; frontier ← q + one;
  lcPv ← s; lcPc ← pc; lcBeta ← beta; lcHalf ← half; lcFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  pH ← lcRes; frontier ← lcFrontier; tt ← tt + one ]

/-- **The separating element** `z_u = sepElem bs u` in Horner form. -/
def program : Code .standard 127 := ram[ ⟪init⟫; while tt < ee do [ ⟪step⟫ ]; res ← pH ]

/-- The instruction bound of `init`, for `u ≤ U`. -/
def initTime (d U b : ℕ) : ℕ := NatOfWord.time U + LinComb.time (d * d) 0 (2 * (b + 1)) (2 * (b + 1)) + 60

/-- The cells allocated by `init`. -/
def initAlloc (d U b : ℕ) : ℕ := U + 15 + LinComb.alloc (d * d) 0 (2 * (b + 1)) (2 * (b + 1))

/-- The instruction bound of a Horner step. -/
def stepTime (d b : ℕ) : ℕ := LinComb.time (d * d) 2 (2 * (b + 1)) (2 * (b + 1)) + 30

/-- The cells allocated by a Horner step. -/
def stepAlloc (d b : ℕ) : ℕ := 4 + LinComb.alloc (d * d) 2 (2 * (b + 1)) (2 * (b + 1))

/-- The instruction bound, for `e` matrices, `u ≤ U`, and numerators and denominators of the
matrices, the Horner values and `u` at most `2 ^ b`. -/
def time (d e U b : ℕ) : ℕ := initTime d U b + e * (stepTime d b + 2) + 10

/-- The cells allocated at the frontier. -/
def alloc (d e U b : ℕ) : ℕ := initAlloc d U b + e * stepAlloc d b

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q' : Fin 127} (hq : 106 ≤ q'.val) :
    q' ≠ nwVv ∧ q' ≠ nwBeta ∧ q' ≠ nwFrontier ∧ q' ≠ lcPv ∧ q' ≠ lcPc ∧ q' ≠ lcBeta ∧
      q' ≠ lcHalf ∧ q' ≠ lcFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by `init`. -/
def initRegs : List (Fin 127) :=
  [one, two, zero, dsq, ee, p1, q, nb1, pu, frontier, pc, s, pH, tt]

/-- `NatOfWord.exec` with the word given as a value. -/
theorem natOfWord_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 10) {v f : ℕ}
    (hvv : x.regs NatOfWord.vv = v) (hbeta : x.regs NatOfWord.beta = radix w)
    (hf : x.regs NatOfWord.frontier = f) (hv : Fits w v)
    (hfit : Fits w (f + NatOfWord.alloc (digitLen w v))) :
    ∃ y, ExecWithin w NatOfWord.program x y (NatOfWord.time (digitLen w v)) ∧
      Holds w y.mem f v ∧ blockEnd w f v ≤ y.regs NatOfWord.frontier ∧
      y.regs NatOfWord.frontier ≤ f + NatOfWord.alloc (digitLen w v) ∧
      (∀ a < f, y.mem a = x.mem a) := by
  subst hvv
  obtain ⟨y, h₁, -, h₃, h₄, h₅, h₆, -, -⟩ := NatOfWord.exec hw x hbeta hf hv hfit
  exact ⟨y, h₁, h₃, h₄, h₅, h₆⟩

set_option maxHeartbeats 8000000 in
/-- **The start**: the coefficients `[1, u]` and the zero matrix. -/
theorem init_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {d : ℕ} {bs : List (Mat d)} {u U b f : ℕ}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (huu : x.regs uu = u) (huU : u ≤ U)
    (hB : IsoMat.MatListAt w x.mem (x.regs pB) bs f) (hfit : Fits w (f + initAlloc d U b)) :
    ∃ y, ExecWithin w init x y (initTime d U b) ∧
      VecAt w y.mem (y.regs pc) ![1, (u : ℚ)] (y.regs frontier) ∧
      VecAt w y.mem (y.regs pH) (flatEquiv d (IsoSum.horner (bs.drop (bs.length - 0)) u))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + initAlloc d U b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs tt = 0 ∧ y.regs ee = bs.length ∧ y.regs one = 1 ∧
      y.regs two = 2 ∧ y.regs dsq = d * d ∧
      ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ initRegs → y.regs q' = x.regs q' := by
  obtain ⟨pB₀, hpB⟩ : ∃ p, x.regs pB = p := ⟨_, rfl⟩
  rw [hpB] at hB
  have hlenB : x.mem pB₀ = bs.length := by have := hB.2.1; simpa using this
  have hdl : digitLen w u ≤ U := (IsoSum.digitLen_le_self hw u).trans huU
  have hia : initAlloc d U b = U + 15 + LinComb.alloc (d * d) 0 (2 * (b + 1)) (2 * (b + 1)) := rfl
  have hLA : d * d ≤ LinComb.alloc (d * d) 0 (2 * (b + 1)) (2 * (b + 1)) := by
    unfold LinComb.alloc; omega
  rw [hia] at hfit ⊢
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hdsq : Fits w (d * d) := hfit.of_le (by omega)
  have hu : Fits w u := hfit.of_le (by omega)
  have hfa : ∀ k ≤ 8, Fits w (f + k) := fun k hk => hfit.of_le (by omega)
  have hf₁ := hfa 1 (by omega)
  have hf₂ := hfa 2 (by omega)
  have hf₃ := hfa 3 (by omega)
  have hf₄ := hfa 4 (by omega)
  have hf₅ := hfa 5 (by omega)
  have hf₆ := hfa 6 (by omega)
  have hf₇ := hfa 7 (by omega)
  have hf₈ := hfa 8 (by omega)
  unfold init
  wram_exec [hdd, hpB, hlenB, hf, huu, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  have c₀ : x₁.mem f = f + 2 := by subst hx₁; iso_simp_omega
  have c₁ : x₁.mem (f + 1) = f + 3 := by subst hx₁; iso_simp_omega
  have c₂ : x₁.mem (f + 2) = 0 := by subst hx₁; iso_simp_omega
  have c₃ : x₁.mem (f + 3) = 1 := by subst hx₁; iso_simp_omega
  have c₄ : x₁.mem (f + 4) = 1 := by subst hx₁; iso_simp_omega
  have c₅ : x₁.mem (f + 5) = f + 7 := by subst hx₁; iso_simp_omega
  have c₆ : x₁.mem (f + 6) = f + 3 := by subst hx₁; iso_simp_omega
  have c₇ : x₁.mem (f + 7) = 0 := by subst hx₁; iso_simp_omega
  have hm₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have r₁ : ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ initRegs → x₁.regs q' = x.regs q' := by
    intro q' hq hS
    have hS' := hS
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄⟩ := hS'
    obtain ⟨n₁, n₂, n₃, -⟩ := bank_ne hq
    subst hx₁; wram_simp
  wram_call (natOfWord_exec hw (x₁.comap (natBank (k := 10) (n := 127) (by norm_num)))
    (v := u) (f := f + 8)
    (by show x₁.regs nwVv = u; subst hx₁; wram_simp)
    (by show x₁.regs nwBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs nwFrontier = f + 8; subst hx₁; iso_simp_omega)
    hu (hfit.of_le (by unfold NatOfWord.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hH₂, hbe₂, hhi₂, hmem₂⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs nwFrontier = F' := ⟨_, rfl⟩
  have hbe₂' : blockEnd w (f + 8) u ≤ F₂ := hF₂ ▸ hbe₂
  have hhi₂' : F₂ ≤ f + 8 + NatOfWord.alloc (digitLen w u) := hF₂ ▸ hhi₂
  have hNA : NatOfWord.alloc (digitLen w u) ≤ U + 1 := by unfold NatOfWord.alloc; omega
  have hNT : NatOfWord.time (digitLen w u) ≤ NatOfWord.time U := by
    unfold NatOfWord.time; omega
  have hm₂ : ∀ a < f + 8, y₂.mem a = x₁.mem a := hmem₂
  have hlo₂ : f + 8 ≤ F₂ := by unfold blockEnd at hbe₂'; omega
  have g₂ : ∀ q' : Fin 127, 10 ≤ q'.val → y₂.regs q' = x₁.regs q' := fun q' hq =>
    hout₂ q' (natBank_ne _ hq)
  have k₂ : ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ initRegs → y₂.regs q' = x.regs q' :=
    fun q' hq hS => by rw [g₂ q' (by omega), r₁ q' hq hS]
  have hreg₂ : y₂.regs one = 1 ∧ y₂.regs two = 2 ∧ y₂.regs zero = 0 ∧ y₂.regs dsq = d * d ∧
      y₂.regs ee = bs.length ∧ y₂.regs p1 = f ∧ y₂.regs pu = f + 5 ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hx₁; iso_simp_omega)
  obtain ⟨y₂one, y₂two, y₂zero, y₂dsq, y₂ee, y₂p1, y₂pu, y₂beta, y₂half⟩ := hreg₂
  have hfb₁ : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have hfb₂ : Fits w (F₂ + 1 + 1) := hfit.of_le (by omega)
  have hfb₃ : Fits w (F₂ + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfb₄ : Fits w (F₂ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfb₅ : Fits w (F₂ + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfb₆ : Fits w (F₂ + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hF₂, y₂one, y₂two, y₂zero, y₂dsq, y₂p1, y₂pu, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have d₀ : x₃.mem F₂ = 2 := by subst hx₃; iso_simp_omega
  have d₁ : x₃.mem (F₂ + 1) = f := by subst hx₃; iso_simp_omega
  have d₂ : x₃.mem (F₂ + 2) = f + 5 := by subst hx₃; iso_simp_omega
  have d₃ : x₃.mem (F₂ + 3) = 0 := by subst hx₃; iso_simp_omega
  have d₄ : x₃.mem (F₂ + 4) = d * d := by subst hx₃; iso_simp_omega
  have d₅ : x₃.mem (F₂ + 5) = 0 := by subst hx₃; iso_simp_omega
  have hm₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := fun a ha => by subst hx₃; wram_simp
  have r₃ : ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ initRegs → x₃.regs q' = x.regs q' := by
    intro q' hq hS
    have hS' := hS
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄⟩ := hS'
    obtain ⟨-, -, -, n₄, n₅, n₆, n₇, n₈⟩ := bank_ne hq
    rw [← k₂ q' hq hS]; subst hx₃; wram_simp
  wram_call (LinComb.exec hw (x₃.comap (natBank (k := 106) (n := 127) (by norm_num)))
    (V := fun i : Fin 0 => i.elim0) (c := fun i : Fin 0 => i.elim0) (k := d * d)
    (f := F₂ + 6) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₃.regs lcBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs lcHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs lcFrontier = F₂ + 6; subst hx₃; iso_simp_omega)
    (by show VecListAt w x₃.mem (x₃.regs lcPv) _ (F₂ + 6)
        have e : x₃.regs lcPv = F₂ + 3 := by subst hx₃; iso_simp_omega
        rw [e]
        exact ⟨by omega, d₃, d₄, fun j => j.elim0⟩)
    (by show VecAt w x₃.mem (x₃.regs lcPc) _ (F₂ + 6)
        have e : x₃.regs lcPc = F₂ + 5 := by subst hx₃; iso_simp_omega
        rw [e]
        exact ⟨by omega, d₅, fun j => j.elim0⟩)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hV₄, -, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
  have hr₄ : y₄.regs lcRes = F₂ + 6 := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs lcFrontier = F' := ⟨_, rfl⟩
  have hV₄' : VecAt w y₄.mem (F₂ + 6) (flatEquiv d (IsoSum.horner (bs.drop (bs.length - 0)) u))
      F₄ := by
    have h := hF₄ ▸ hV₄
    rw [Nat.sub_zero, List.drop_length]
    have e : (∑ j : Fin 0, (fun i : Fin 0 => i.elim0 : Fin 0 → ℚ) j •
        (fun i : Fin 0 => i.elim0 : Fin 0 → Fin (d * d) → ℚ) j) =
        flatEquiv d (IsoSum.horner [] (u : ℚ)) := by
      simp [IsoSum.horner]
    rw [← e]
    exact h
  have hlo₄ : F₂ + 6 < F₄ := by have := hV₄'.1; omega
  have hhi₄' : F₄ ≤ F₂ + 6 + LinComb.alloc (d * d) 0 (2 * (b + 1)) (2 * (b + 1)) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a < F₂ + 6, y₄.mem a = x₃.mem a := hmem₄
  have g₄ : ∀ q' : Fin 127, 106 ≤ q'.val → y₄.regs q' = x₃.regs q' := fun q' hq =>
    hout₄ q' (natBank_ne _ hq)
  wram_exec [hr₄, hF₄]
  -- the coefficient vector
  have hy₀ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by
    rw [hm₄ a (by omega), hm₃ a ha]
  have hcells : ∀ a < f + 8, y₄.mem a = x₁.mem a := fun a ha => by
    rw [hy₀ a (by omega), hm₂ a ha]
  have hone : RatAt w y₄.mem f 1 F₄ :=
    GramRealizeW.ratAt_one hw (by rw [hcells _ (by omega), c₀])
      (by rw [hcells _ (by omega), c₁]) (by rw [hcells _ (by omega), c₂])
      (by rw [hcells _ (by omega), c₃]) (by rw [hcells _ (by omega), c₄]) (by omega)
  have hnat : NatAt w y₄.mem (f + 8) u F₄ := by
    refine ⟨hH₂.of_eqOn fun a h₁ h₂ => hy₀ a (by omega), by omega⟩
  have hblk : NatAt w y₄.mem (f + 3) 1 F₄ := by
    refine ⟨NatAddBit.holds_one hw (by rw [hcells _ (by omega), c₃])
      (by rw [show f + 3 + 1 = f + 4 by omega, hcells _ (by omega), c₄]), ?_⟩
    unfold blockEnd
    rw [NatAddBit.digitLen_one hw]
    omega
  have hu' : RatAt w y₄.mem (f + 5) (u : ℚ) F₄ := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [hcells _ (by omega), c₅, Rat.num_natCast]
      refine ⟨by rw [hcells _ (by omega), c₇]; simp, ?_⟩
      rw [Int.natAbs_natCast, show f + 7 + 1 = f + 8 by omega]
      exact hnat
    · rw [hcells _ (by omega), c₆, Rat.den_natCast]
      exact hblk
  have hc : VecAt w y₄.mem F₂ ![1, (u : ℚ)] F₄ := by
    refine ⟨by omega, by rw [hm₄ F₂ (by omega)]; exact d₀, fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Nat.add_zero, Matrix.cons_val_zero]
      rw [hm₄ _ (by omega), d₁]
      exact hone
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hm₄ _ (by omega), d₂]
      exact hu'
  have y₄pc : y₄.regs pc = F₂ := by rw [g₄ pc (by decide)]; subst hx₃; wram_simp
  have y₄reg : y₄.regs ee = bs.length ∧ y₄.regs one = 1 ∧ y₄.regs two = 2 ∧
      y₄.regs dsq = d * d := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [g₄ _ (by decide)]; subst hx₃; wram_simp [y₂ee, y₂one, y₂two, y₂dsq])
  obtain ⟨y₄ee, y₄one, y₄two, y₄dsq⟩ := y₄reg
  refine ⟨by unfold initTime; omega, by wram_simp [y₄pc]; exact hc, by wram_simp; exact hV₄',
    by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, by wram_simp, by wram_simp [y₄ee],
    by wram_simp [y₄one], by wram_simp [y₄two], by wram_simp [y₄dsq], fun q' hq hS => ?_⟩
  · wram_simp; rw [hy₀ a (by omega), hm₂ a (by omega), hm₁ a ha]
  · have hS' := hS
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄⟩ := hS'
    wram_simp
    rw [g₄ q' hq, r₃ q' hq hS]

/-- The registers written by the loop. -/
def loopRegs : List (Fin 127) := [frontier, tt, jj, pH, q, s]

/-- The invariant of the loop after `t` Horner steps: the Horner form of the last `t` matrices. -/
def Inv (w : ℕ) {d : ℕ} (bs : List (Mat d)) (u F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 127) (t : ℕ)
    (y : Data 127) : Prop :=
  (∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ loopRegs → y.regs q' = x₀.regs q') ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + t * E ∧ (∀ a < F₀, y.mem a = M₀ a) ∧
    VecAt w y.mem (y.regs pH) (flatEquiv d (IsoSum.horner (bs.drop (bs.length - t)) u))
      (y.regs frontier)

set_option maxHeartbeats 8000000 in
/-- **One Horner step.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {bs : List (Mat d)} {u b F₀ pB₀ pc₀ : ℕ}
    {M₀ : ℕ → ℕ} {x₀ : Data 127}
    (hB₀ : IsoMat.MatListAt w M₀ pB₀ bs F₀) (hc₀ : VecAt w M₀ pc₀ ![1, (u : ℚ)] F₀)
    (hBb : ∀ c ∈ bs, ∀ r s, (c r s).num.natAbs ≤ 2 ^ b ∧ (c r s).den ≤ 2 ^ b)
    (hHb : ∀ t r s, ((IsoSum.horner (bs.drop t) u) r s).num.natAbs ≤ 2 ^ b ∧
      ((IsoSum.horner (bs.drop t) u) r s).den ≤ 2 ^ b)
    (hub : u ≤ 2 ^ b)
    (hpB : x₀.regs pB = pB₀) (hpc : x₀.regs pc = pc₀) (hdd : x₀.regs dd = d)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hee : x₀.regs ee = bs.length) (hone : x₀.regs one = 1) (htwo : x₀.regs two = 2)
    (hdsq : x₀.regs dsq = d * d)
    (hfit : Fits w (F₀ + bs.length * stepAlloc d b)) (y : Data 127)
    (hy : Inv w bs u F₀ (stepAlloc d b) M₀ x₀ (y.regs tt) y) (hlt : y.regs tt < bs.length) :
    ∃ y', ExecWithin w step y y' (stepTime d b) ∧
      Inv w bs u F₀ (stepAlloc d b) M₀ x₀ (y.regs tt + 1) y' ∧ y'.regs tt = y.regs tt + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [ht] at hy hlt ⊢
  obtain ⟨hfz, hF₀, hFE, hM, hH⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ p, y.regs pH = p := ⟨_, rfl⟩
  rw [hF] at hF₀ hFE hH
  rw [hPH] at hH
  have r : ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ loopRegs → y.regs q' = x₀.regs q' := hfz
  have y_pB : y.regs pB = pB₀ := by rw [r pB (by decide) (by decide), hpB]
  have y_pc : y.regs pc = pc₀ := by rw [r pc (by decide) (by decide), hpc]
  have y_dd : y.regs dd = d := by rw [r dd (by decide) (by decide), hdd]
  have y_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide), hbeta]
  have y_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide), hhalf]
  have y_ee : y.regs ee = bs.length := by rw [r ee (by decide) (by decide), hee]
  have y_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have y_two : y.regs two = 2 := by rw [r two (by decide) (by decide), htwo]
  have y_dsq : y.regs dsq = d * d := by rw [r dsq (by decide) (by decide), hdsq]
  set e := bs.length with he
  set j := e - t - 1 with hj
  have hje : j < e := by omega
  have hkE : (t + 1) * stepAlloc d b ≤ e * stepAlloc d b := Nat.mul_le_mul_right _ hlt
  have hsk : (t + 1) * stepAlloc d b = t * stepAlloc d b + stepAlloc d b := Nat.succ_mul _ _
  have hsa : stepAlloc d b = 4 + LinComb.alloc (d * d) 2 (2 * (b + 1)) (2 * (b + 1)) := rfl
  have hpBj : pB₀ + 2 + j < F₀ := by
    have := hB₀.1; simp only [List.length_map] at this; omega
  have hPB : y.mem (pB₀ + 2 + j) = M₀ (pB₀ + 2 + j) := hM _ hpBj
  have hjl : j < (bs.map (flatEquiv d)).length := by simpa using hje
  have hVj : VecAt w M₀ (M₀ (pB₀ + 2 + j)) (flatEquiv d bs[j]) F₀ := by
    have := hB₀.2.2.2 ⟨j, hjl⟩
    simpa [List.get_eq_getElem] using this
  have heE : e ≤ e * stepAlloc d b := Nat.le_mul_of_pos_right _ (by rw [hsa]; omega)
  have hfL : Fits w (F + 4 + LinComb.alloc (d * d) 2 (2 * (b + 1)) (2 * (b + 1))) :=
    hfit.of_le (by omega)
  have hf₁ : Fits w (e - t) := hfit.of_le (by omega)
  have hf₂ : Fits w (pB₀ + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (pB₀ + 2 + j) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (t + 1) := hfit.of_le (by omega)
  have hjv : e - t - 1 = j := rfl
  unfold step
  wram_exec [y_ee, ht, y_one, y_pB, y_two, hjv, hPB, hF, y_dsq, hPH, y_pc, y_beta, y_half]
  refine WP.name fun x₁ hx₁ => ?_
  have c₀ : x₁.mem F = 2 := by subst hx₁; iso_simp_omega
  have c₁ : x₁.mem (F + 1) = d * d := by subst hx₁; iso_simp_omega
  have c₂ : x₁.mem (F + 2) = M₀ (pB₀ + 2 + j) := by subst hx₁; iso_simp_omega
  have c₃ : x₁.mem (F + 3) = PH := by subst hx₁; iso_simp_omega
  have hm₁ : ∀ a < F, x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have r₁ : ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ loopRegs → x₁.regs q' = x₀.regs q' := by
    intro q' hq hS
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    obtain ⟨-, -, -, n₄, n₅, n₆, n₇, n₈⟩ := bank_ne hq
    rw [← r q' hq hS]; subst hx₁; wram_simp
  have hV : VecListAt w x₁.mem F ![flatEquiv d bs[j], flatEquiv d (IsoSum.horner (bs.drop (e - t)) u)]
      (F + 4) := by
    refine ⟨by omega, c₀, c₁, fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Nat.add_zero, Matrix.cons_val_zero]
      rw [c₂]
      exact (hVj.mono_mem fun a ha => by rw [hm₁ a (by omega), hM a ha]).mono (by omega)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show F + 2 + 1 = F + 3 by omega, c₃]
      exact (hH.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hc : VecAt w x₁.mem pc₀ ![1, (u : ℚ)] (F + 4) :=
    (hc₀.mono_mem fun a ha => by rw [hm₁ a (by omega), hM a ha]).mono (by omega)
  have hVb : ∀ (i : Fin 2) (k : Fin (d * d)),
      ratBits (![flatEquiv d bs[j], flatEquiv d (IsoSum.horner (bs.drop (e - t)) u)] i k) ≤
        2 * (b + 1) ∧
      ratDigits w (![flatEquiv d bs[j], flatEquiv d (IsoSum.horner (bs.drop (e - t)) u)] i k) ≤
        2 * (b + 1) := by
    intro i k
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [IsoMat.flat_apply']
      exact IsoAlg.ratBits_le_of_two_pow hw (hBb _ (List.getElem_mem _) _ _)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [IsoMat.flat_apply']
      exact IsoAlg.ratBits_le_of_two_pow hw (hHb _ _ _)
  have hcb : ∀ i : Fin 2, ratBits (![1, (u : ℚ)] i) ≤ 2 * (b + 1) ∧
      ratDigits w (![1, (u : ℚ)] i) ≤ 2 * (b + 1) := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact IsoAlg.ratBits_le_of_two_pow hw ⟨by simp [Nat.one_le_two_pow],
        by simp [Nat.one_le_two_pow]⟩
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact IsoAlg.ratBits_le_of_two_pow hw ⟨by rw [Rat.num_natCast, Int.natAbs_natCast]; exact hub,
        by rw [Rat.den_natCast]; exact Nat.one_le_two_pow⟩
  wram_call (LinComb.exec hw (x₁.comap (natBank (k := 106) (n := 127) (by norm_num)))
    (V := ![flatEquiv d bs[j], flatEquiv d (IsoSum.horner (bs.drop (e - t)) u)])
    (c := ![1, (u : ℚ)]) (f := F + 4) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₁.regs lcBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs lcHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs lcFrontier = F + 4; subst hx₁; iso_simp_omega)
    (by show VecListAt w x₁.mem (x₁.regs lcPv) _ (F + 4)
        have e' : x₁.regs lcPv = F := by subst hx₁; wram_simp
        rw [e']; exact hV)
    (by show VecAt w x₁.mem (x₁.regs lcPc) _ (F + 4)
        have e' : x₁.regs lcPc = pc₀ := by subst hx₁; wram_simp
        rw [e']; exact hc)
    (fun i k => (hVb i k).1) (fun i k => (hVb i k).2) (fun i => (hcb i).1) (fun i => (hcb i).2)
    hfL)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs lcRes = F + 4 := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs lcFrontier = F' := ⟨_, rfl⟩
  have hnew : IsoSum.horner (bs.drop (e - (t + 1))) u =
      bs[j] + (u : ℚ) • IsoSum.horner (bs.drop (e - t)) u := by
    rw [show e - (t + 1) = j by omega, IsoSum.horner_drop bs (u : ℚ) hje,
      show j + 1 = e - t by omega]
  have hH₂' : VecAt w y₂.mem (F + 4) (flatEquiv d (IsoSum.horner (bs.drop (e - (t + 1))) u))
      F₂ := by
    have h := hF₂ ▸ hH₂
    rw [hnew, map_add, map_smul]
    rw [Fin.sum_univ_two] at h
    simpa using h
  have hlo₂ : F + 4 < F₂ := by have := hH₂'.1; omega
  have hhi₂' : F₂ ≤ F + 4 + LinComb.alloc (d * d) 2 (2 * (b + 1)) (2 * (b + 1)) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F + 4, y₂.mem a = x₁.mem a := hmem₂
  have g₂ : ∀ q' : Fin 127, 106 ≤ q'.val → y₂.regs q' = x₁.regs q' := fun q' hq =>
    hout₂ q' (natBank_ne _ hq)
  have y₂tt : y₂.regs tt = t := by rw [g₂ tt (by decide)]; subst hx₁; wram_simp [ht]
  have y₂one : y₂.regs one = 1 := by rw [g₂ one (by decide)]; subst hx₁; wram_simp [y_one]
  have h2t : LinComb.time (d * d) (Nat.succ 0).succ (2 * (b + 1)) (2 * (b + 1)) =
      LinComb.time (d * d) 2 (2 * (b + 1)) (2 * (b + 1)) := rfl
  wram_exec [hr₂, hF₂, y₂tt, y₂one]
  refine ⟨by unfold stepTime; omega, ⟨fun q' hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, by wram_simp; exact hH₂'⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    wram_simp
    rw [g₂ q' hq, r₁ q' hq hS]
  · wram_simp; rw [hm₂ a (by omega), hm₁ a (by omega), hM a ha]

set_option maxHeartbeats 4000000 in
/-- **The separating element on the word RAM (Lemma 15, `sepElem`).** For a list `bs` of `d × d`
matrices at `pB` (`MatListAt`) below the frontier `f`, `d` in `dd`, a word `u ≤ U` in `uu`, the
radix in `beta`, `w / 2` in `half`, numerators and denominators of the entries of the matrices,
of the Horner values `horner (bs.drop t) u` and `u` itself at most `2 ^ b`, and
`f + alloc d |bs| U b` fitting a word, the program writes the flattened matrix
`sepElem bs u = Σⱼ uʲ bⱼ` (in Horner form, `LinComb` of two vectors per step) at the address in
`res`, within `time d |bs| U b` instructions. Memory below `f`, the radix, `half`, `pB`, `dd` and
`uu` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 127) {d : ℕ} {bs : List (Mat d)} {u U b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (huu : x.regs uu = u) (huU : u ≤ U)
    (hB : IsoMat.MatListAt w x.mem (x.regs pB) bs f)
    (hBb : ∀ c ∈ bs, ∀ r s, (c r s).num.natAbs ≤ 2 ^ b ∧ (c r s).den ≤ 2 ^ b)
    (hHb : ∀ t r s, ((IsoSum.horner (bs.drop t) u) r s).num.natAbs ≤ 2 ^ b ∧
      ((IsoSum.horner (bs.drop t) u) r s).den ≤ 2 ^ b)
    (hub : u ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d bs.length U b)) :
    ∃ y, ExecWithin w program x y (time d bs.length U b) ∧
      VecAt w y.mem (y.regs res) (flatEquiv d (sepElem bs u)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d bs.length U b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pB = x.regs pB ∧ y.regs dd = d ∧ y.regs uu = u := by
  obtain ⟨pB₀, hpB⟩ : ∃ p, x.regs pB = p := ⟨_, rfl⟩
  rw [hpB] at hB ⊢
  have hal : alloc d bs.length U b = initAlloc d U b + bs.length * stepAlloc d b := rfl
  have hti : time d bs.length U b = initTime d U b + bs.length * (stepTime d b + 2) + 10 := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (init_exec hw x (bs := bs) (b := b) hf hdd hbeta hhalf huu huU
    (by rw [hpB]; exact hB) (hfit.of_le (by omega)))
    with x₀ ⟨hc₀, hH₀, hlo₀, hhi₀, hm₀, htt₀, hee₀, hone₀, htwo₀, hdsq₀, hr₀⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F, x₀.regs frontier = F := ⟨_, rfl⟩
  rw [hF₀] at hc₀ hH₀ hlo₀ hhi₀
  have r : ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ initRegs → x₀.regs q' = x.regs q' := hr₀
  have hI : Inv w bs u F₀ (stepAlloc d b) x₀.mem x₀ (x₀.regs tt) x₀ := by
    rw [htt₀]
    exact ⟨fun _ _ _ => rfl, by rw [hF₀], by rw [hF₀]; omega, fun _ _ => rfl, by rw [hF₀]; exact hH₀⟩
  have hB₀ : IsoMat.MatListAt w x₀.mem pB₀ bs F₀ :=
    IsoRoundW.matListAt_mono hB (fun a ha => hm₀ a ha) hlo₀
  obtain ⟨y, hy, hIy, htty⟩ := ExecWithin.loop_count (index := tt) (limit := ee)
    (N := bs.length) (body := ram[ ⟪step⟫ ]) (Inv w bs u F₀ (stepAlloc d b) x₀.mem x₀)
    (fun y hy => by rw [hy.1 ee (by decide) (by decide), hee₀])
    (body_step hw (pB₀ := pB₀) (pc₀ := x₀.regs pc) hB₀ hc₀ hBb hHb hub
      (by rw [r pB (by decide) (by decide), hpB]) rfl
      (by rw [r dd (by decide) (by decide), hdd])
      (by rw [r beta (by decide) (by decide), hbeta])
      (by rw [r half (by decide) (by decide), hhalf]) hee₀ hone₀ htwo₀ hdsq₀
      (hfit.of_le (by omega)))
    (by rw [htt₀]; exact Nat.zero_le _) hI
  rw [htt₀, Nat.sub_zero] at hy
  refine WP.seq (WP.of_execWithin hy ?_)
  obtain ⟨hfz, hFy₀, hFy, hMy, hHy⟩ := hIy
  obtain ⟨R, hR⟩ : ∃ R, y.regs frontier = R := ⟨_, rfl⟩
  obtain ⟨PH, hPH⟩ : ∃ p, y.regs pH = p := ⟨_, rfl⟩
  rw [hR] at hFy₀ hFy hHy
  rw [hPH, Nat.sub_self, List.drop_zero, ← IsoSum.sepElem_eq_horner] at hHy
  have ry : ∀ q' : Fin 127, 106 ≤ q'.val → q' ∉ loopRegs → q' ∉ initRegs →
      y.regs q' = x.regs q' := fun q' hq h₁ h₂ => (hfz q' hq h₁).trans (r q' hq h₂)
  wram_exec [hPH]
  refine ⟨by wram_simp [hR]; exact hHy, by wram_simp [hR]; omega,
    by wram_simp [hR]; omega, fun a ha => by wram_simp; rw [hMy a (by omega), hm₀ a ha],
    ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [ry beta (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [ry half (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [ry pB (by decide) (by decide) (by decide), hpB]
  · wram_simp; rw [ry dd (by decide) (by decide) (by decide), hdd]
  · wram_simp; rw [ry uu (by decide) (by decide) (by decide), huu]

/-- **The separating element on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 127 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {bs : List (Mat d)} {u U b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d) (huu : x.regs (g uu) = u)
    (huU : u ≤ U) (hB : IsoMat.MatListAt w x.mem (x.regs (g pB)) bs f)
    (hBb : ∀ c ∈ bs, ∀ r s, (c r s).num.natAbs ≤ 2 ^ b ∧ (c r s).den ≤ 2 ^ b)
    (hHb : ∀ t r s, ((IsoSum.horner (bs.drop t) u) r s).num.natAbs ≤ 2 ^ b ∧
      ((IsoSum.horner (bs.drop t) u) r s).den ≤ 2 ^ b)
    (hub : u ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d bs.length U b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d bs.length U b) ∧
      VecAt w y.mem (y.regs (g res)) (flatEquiv d (sepElem bs u)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d bs.length U b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g dd) = d ∧ y.regs (g uu) = u ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd huu huU hB hBb hHb hub hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IsoSepElemW

/-! ### Level F: the search for a generator of the center -/

namespace IsoSum

variable {d : ℕ}

/-- The search of `centerGenIdx` on a list `bs` of matrices: the least `u ≤ sepBound |bs|` such
that the minimal polynomial of `z_u = sepElem bs u` has degree `|bs|`. -/
def searchIdx (bs : List (Mat d)) : Option ℕ :=
  (List.range (sepBound bs.length + 1)).find? fun u =>
    (minpolyCoeffs (sepElem bs u)).length == bs.length + 1

/-- **`centerGenIdx` is the search on the basis of the center** (by definition). -/
theorem centerGenIdx_eq (gens : List (Mat d)) :
    centerGenIdx gens = searchIdx (centerBasis gens) := rfl

/-- **`centerGen` through the search** (by definition). -/
theorem centerGen_eq (gens : List (Mat d)) :
    centerGen gens = sepElem (centerBasis gens) ((searchIdx (centerBasis gens)).getD 0) := rfl

/-- The test of the search is a comparison of degrees. -/
theorem test_iff (z : Mat d) (e : ℕ) :
    ((minpolyCoeffs z).length == e + 1) = true ↔ minpolyDeg z = e := by
  rw [beq_iff_eq, IsoMinpoly.length_minpolyCoeffs']
  omega

/-- The search succeeds at the first `u` with the right degree. -/
theorem searchIdx_eq_some {bs : List (Mat d)} {u : ℕ} (hu : u < sepBound bs.length + 1)
    (hdeg : minpolyDeg (sepElem bs u) = bs.length)
    (hbefore : ∀ v < u, minpolyDeg (sepElem bs v) ≠ bs.length) : searchIdx bs = some u := by
  unfold searchIdx
  rw [List.find?_range_eq_some]
  refine ⟨(test_iff _ _).2 hdeg, List.mem_range.2 hu, fun j hj => ?_⟩
  have := hbefore j hj
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro h
  exact this ((test_iff _ _).1 h)

/-- The search fails when no candidate has the right degree. -/
theorem searchIdx_eq_none {bs : List (Mat d)}
    (h : ∀ v < sepBound bs.length + 1, minpolyDeg (sepElem bs v) ≠ bs.length) :
    searchIdx bs = none := by
  unfold searchIdx
  rw [List.find?_eq_none]
  intro v hv hp
  exact h v (List.mem_range.1 hv) ((test_iff _ _).1 hp)

/-- **The search index is at most `sepBound |bs|`.** -/
theorem searchIdx_getD_le (bs : List (Mat d)) : (searchIdx bs).getD 0 ≤ sepBound bs.length := by
  unfold searchIdx
  rcases h : (List.range (sepBound bs.length + 1)).find? (fun u =>
      (minpolyCoeffs (sepElem bs u)).length == bs.length + 1) with _ | u
  · exact Nat.zero_le _
  · have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

/-- `sepBound e = (e - 1) · (e (e - 1) / 2)`. -/
theorem sepBound_eq (e : ℕ) : sepBound e = (e - 1) * (e * (e - 1) / 2) := by
  rw [sepBound, Nat.choose_two_right]

/-- `e (e - 1) ≤ sepBound e + 1`. -/
theorem mul_pred_le_sepBound (e : ℕ) : e * (e - 1) ≤ sepBound e + 1 := by
  rw [sepBound_eq]
  rcases Nat.lt_or_ge e 3 with h | h
  · interval_cases e <;> simp
  · have h2 : 2 ≤ e - 1 := by omega
    have h4 : e * (e - 1) < (e * (e - 1) / 2 + 1) * 2 := by
      have := Nat.lt_div_mul_add (a := e * (e - 1)) (b := 2) (by norm_num)
      linarith
    obtain ⟨k, hk⟩ : ∃ k, e * (e - 1) / 2 = k := ⟨_, rfl⟩
    rw [hk] at h4 ⊢
    have : 2 * k ≤ (e - 1) * k := Nat.mul_le_mul_right _ h2
    omega

/-- The bit bound of the Horner values of `sepElem`. -/
def sepBits (D N U e : ℕ) : ℕ := Nat.log 2 (hornerNum N U e + D + U) + 1

/-- The bounds of the hypotheses of `IsoSepElemW.exec` from scaled matrices. -/
theorem sep_bounds {bs : List (Mat d)} {D N U u : ℕ} (hD : 0 < D) (huU : u ≤ U)
    (hB : ∀ b ∈ bs, IsoAlg.Scaled b D N) :
    (∀ c ∈ bs, ∀ r s, (c r s).num.natAbs ≤ 2 ^ sepBits D N U bs.length ∧
      (c r s).den ≤ 2 ^ sepBits D N U bs.length) ∧
    (∀ t r s, ((horner (bs.drop t) u) r s).num.natAbs ≤ 2 ^ sepBits D N U bs.length ∧
      ((horner (bs.drop t) u) r s).den ≤ 2 ^ sepBits D N U bs.length) ∧
    u ≤ 2 ^ sepBits D N U bs.length := by
  have hl := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num)
    (hornerNum N U bs.length + D + U)).le
  have hN : N ≤ hornerNum N U bs.length := by
    unfold hornerNum
    have h1 : 1 ≤ (U + 1) ^ bs.length := Nat.one_le_pow _ _ (by omega)
    calc N = N * 1 * 1 := by ring
      _ ≤ N * (U + 1) ^ bs.length * (bs.length + 1) := by gcongr; omega
  unfold sepBits
  refine ⟨fun c hc r s => ?_, fun t r s => ?_, by omega⟩
  · obtain ⟨h₁, h₂⟩ := (hB c hc).num_den_le hD r s
    exact ⟨by omega, by omega⟩
  · obtain ⟨h₁, h₂⟩ := (horner_drop_scaled huU hB t).num_den_le hD r s
    exact ⟨by omega, by omega⟩

/-- The bit bound of the powers of `z_u` for its minimal polynomial. -/
theorem sep_pow_bounds {bs : List (Mat d)} {D N U u : ℕ} (hD : 0 < D) (huU : u ≤ U)
    (hB : ∀ b ∈ bs, IsoAlg.Scaled b D N) :
    ∀ i ≤ d, ∀ r s, (((sepElem bs u) ^ i) r s).num.natAbs ≤
        2 ^ IsoAlg.wordBits d D (hornerNum N U bs.length) d ∧
      (((sepElem bs u) ^ i) r s).den ≤ 2 ^ IsoAlg.wordBits d D (hornerNum N U bs.length) d :=
  fun i hi r s => ((IsoMinpoly.isWord_pow _ i).mono hi).num_den_le_two_pow hD
    (fun g hg => by rw [List.mem_singleton.1 hg]; exact sepElem_scaled huU hB) r s

end IsoSum

/-! ### The search for a generator of the center -/

namespace IsoSearchW

/-- The matrices of `IsoSepElemW` (bank register `IsoSepElemW.pB`). -/
abbrev sePB : Fin 159 := 106
/-- The dimension of `IsoSepElemW` (bank register `IsoSepElemW.dd`). -/
abbrev seDd : Fin 159 := 107
/-- The index of `IsoSepElemW` (bank register `IsoSepElemW.uu`). -/
abbrev seUu : Fin 159 := 108
/-- The radix of `IsoSepElemW` (bank register `IsoSepElemW.beta`). -/
abbrev seBeta : Fin 159 := 109
/-- The half width of `IsoSepElemW` (bank register `IsoSepElemW.half`). -/
abbrev seHalf : Fin 159 := 110
/-- The frontier of `IsoSepElemW` (bank register `IsoSepElemW.frontier`). -/
abbrev seFrontier : Fin 159 := 111
/-- The result of `IsoSepElemW` (bank register `IsoSepElemW.res`). -/
abbrev seRes : Fin 159 := 112
/-- The matrix of `IsoMinpolyW` (bank register `IsoMinpolyW.pz`). -/
abbrev mpPz : Fin 159 := 124
/-- The dimension of `IsoMinpolyW` (bank register `IsoMinpolyW.dd`). -/
abbrev mpDd : Fin 159 := 125
/-- The radix of `IsoMinpolyW` (bank register `IsoMinpolyW.beta`). -/
abbrev mpBeta : Fin 159 := 126
/-- The half width of `IsoMinpolyW` (bank register `IsoMinpolyW.half`). -/
abbrev mpHalf : Fin 159 := 127
/-- The frontier of `IsoMinpolyW` (bank register `IsoMinpolyW.frontier`). -/
abbrev mpFrontier : Fin 159 := 128
/-- The degree of `IsoMinpolyW` (bank register `IsoMinpolyW.deg`). -/
abbrev mpDeg : Fin 159 := 130
/-- The address of the list of matrices (`MatListAt`; preserved). -/
abbrev pB : Fin 159 := 144
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 159 := 145
/-- The radix (preserved). -/
abbrev beta : Fin 159 := 146
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 159 := 147
/-- The frontier. -/
abbrev frontier : Fin 159 := 148
/-- The result: the index found (`0` if none). -/
abbrev idx : Fin 159 := 149
/-- The number `e` of matrices. -/
abbrev ee : Fin 159 := 150
/-- The candidate `u`. -/
abbrev uu : Fin 159 := 151
/-- The limit `sepBound e + 1`. -/
abbrev lim : Fin 159 := 152
/-- Constant one. -/
abbrev one : Fin 159 := 153
/-- Constant two. -/
abbrev two : Fin 159 := 154
/-- Scratch. -/
abbrev t : Fin 159 := 155
/-- Scratch. -/
abbrev s : Fin 159 := 156
/-- The address of `z_u`. -/
abbrev pz : Fin 159 := 157
/-- The degree of the minimal polynomial of `z_u`. -/
abbrev deg : Fin 159 := 158

/-- Candidate `u`: `z_u` (`IsoSepElemW`), the degree of its minimal polynomial (`IsoMinpolyW`), and
the test `deg = e` (on success, record `u` and leave the loop). -/
def body : Code .standard 159 := ram[
  sePB ← pB; seDd ← dd; seUu ← uu; seBeta ← beta; seHalf ← half; seFrontier ← frontier;
  ⟪IsoSepElemW.program.rename (natBank (by norm_num))⟫;
  pz ← seRes; frontier ← seFrontier;
  mpPz ← pz; mpDd ← dd; mpBeta ← beta; mpHalf ← half; mpFrontier ← frontier;
  ⟪IsoMinpolyW.program.rename (natBank (by norm_num))⟫;
  deg ← mpDeg; frontier ← mpFrontier;
  if deg = ee then [ idx ← uu; uu ← lim ] else [ uu ← uu + one ] ]

/-- **The search for a generator of the center** (`centerGenIdx`): the limit
`sepBound e + 1 = (e - 1) (e (e - 1) / 2) + 1`, then the candidates `u = 0, 1, …` until the first
`z_u` whose minimal polynomial has degree `e`. -/
def program : Code .standard 159 := ram[
  one ← #1; two ← #2; ee ← *pB; t ← ee - one; s ← ee * t; s ← s / two; lim ← t * s;
  lim ← lim + one; idx ← #0; uu ← #0;
  while uu < lim do [ ⟪body⟫ ] ]

/-- The bit bound of the Horner values, for `e` matrices scaled by `D` with numerators at most
`N`. -/
abbrev bS (e D N : ℕ) : ℕ := IsoSum.sepBits D N (sepBound e) e

/-- The bit bound of the powers of the candidates. -/
abbrev bZ (d e D N : ℕ) : ℕ := IsoAlg.wordBits d D (IsoSum.hornerNum N (sepBound e) e) d

/-- The instruction bound of a candidate. -/
def iterTime (d e D N : ℕ) : ℕ :=
  IsoSepElemW.time d e (sepBound e) (bS e D N) + IsoMinpolyW.time d (bZ d e D N) + 20

/-- The cells allocated by a candidate. -/
def iterAlloc (d e D N : ℕ) : ℕ :=
  IsoSepElemW.alloc d e (sepBound e) (bS e D N) + IsoMinpolyW.alloc d (bZ d e D N)

/-- The instruction bound: at most `sepBound e + 1` candidates. -/
def time (d e D N : ℕ) : ℕ := (sepBound e + 1) * (iterTime d e D N + 2) + 20

/-- The cells allocated at the frontier. -/
def alloc (d e D N : ℕ) : ℕ := (sepBound e + 1) * iterAlloc d e D N

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 159} (hq : 144 ≤ q.val) :
    q ≠ sePB ∧ q ≠ seDd ∧ q ≠ seUu ∧ q ≠ seBeta ∧ q ≠ seHalf ∧ q ≠ seFrontier ∧ q ≠ mpPz ∧
      q ≠ mpDd ∧ q ≠ mpBeta ∧ q ≠ mpHalf ∧ q ≠ mpFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 159) := [frontier, idx, uu, pz, deg]

/-- The invariant of the loop: either still searching below `uu`, or found at `idx` (then
`uu = L`). -/
def Inv {d : ℕ} (bs : List (Mat d)) (L F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 159)
    (y : Data 159) : Prop :=
  (∀ q : Fin 159, 144 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧ F₀ ≤ y.regs frontier ∧
    (∀ a < F₀, y.mem a = M₀ a) ∧
    ((y.regs uu ≤ L ∧ y.regs idx = 0 ∧
        (∀ v < y.regs uu, minpolyDeg (sepElem bs v) ≠ bs.length) ∧
        y.regs frontier ≤ F₀ + y.regs uu * E) ∨
      (y.regs uu = L ∧ y.regs idx < L ∧ minpolyDeg (sepElem bs (y.regs idx)) = bs.length ∧
        (∀ v < y.regs idx, minpolyDeg (sepElem bs v) ≠ bs.length) ∧
        y.regs frontier ≤ F₀ + (y.regs idx + 1) * E))

set_option maxHeartbeats 8000000 in
/-- **One candidate.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {bs : List (Mat d)} {D N F₀ pB₀ : ℕ}
    {M₀ : ℕ → ℕ} {x₀ : Data 159} (hD : 0 < D) (hBs : ∀ b ∈ bs, IsoAlg.Scaled b D N)
    (hB₀ : IsoMat.MatListAt w M₀ pB₀ bs F₀)
    (hpB : x₀.regs pB = pB₀) (hdd : x₀.regs dd = d) (hbeta : x₀.regs beta = radix w)
    (hhalf : x₀.regs half = w / 2) (hee : x₀.regs ee = bs.length) (hone : x₀.regs one = 1)
    (hlim : x₀.regs lim = sepBound bs.length + 1)
    (hfit : Fits w (F₀ + (sepBound bs.length + 1) * iterAlloc d bs.length D N)) (y : Data 159)
    (hy : Inv bs (sepBound bs.length + 1) F₀ (iterAlloc d bs.length D N) M₀ x₀ y)
    (hc : y.regs uu < y.regs lim) :
    ∃ y', ExecWithin w body y y' (iterTime d bs.length D N) ∧
      Inv bs (sepBound bs.length + 1) F₀ (iterAlloc d bs.length D N) M₀ x₀ y' ∧
      sepBound bs.length + 1 - y'.regs uu < sepBound bs.length + 1 - y.regs uu := by
  set e := bs.length with he
  set U := sepBound e with hU
  obtain ⟨hfz, hF₀, hM, hmode⟩ := hy
  have r : ∀ q : Fin 159, 144 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfz
  have y_lim : y.regs lim = U + 1 := by rw [r lim (by decide) (by decide), hlim]
  rw [y_lim] at hc
  rcases hmode with ⟨-, hidx, hbefore, hFE⟩ | ⟨huL, -⟩
  swap
  · omega
  obtain ⟨u, hu⟩ : ∃ u, y.regs uu = u := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hu] at hc hbefore hFE
  rw [hF] at hF₀ hFE
  have huU : u ≤ U := by omega
  have y_pB : y.regs pB = pB₀ := by rw [r pB (by decide) (by decide), hpB]
  have y_dd : y.regs dd = d := by rw [r dd (by decide) (by decide), hdd]
  have y_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide), hbeta]
  have y_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide), hhalf]
  have y_ee : y.regs ee = e := by rw [r ee (by decide) (by decide), hee]
  have y_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have hkE : (u + 1) * iterAlloc d e D N ≤ (U + 1) * iterAlloc d e D N :=
    Nat.mul_le_mul_right _ (by omega)
  have hsk : (u + 1) * iterAlloc d e D N = u * iterAlloc d e D N + iterAlloc d e D N :=
    Nat.succ_mul _ _
  have hia : iterAlloc d e D N = IsoSepElemW.alloc d e U (bS e D N) +
      IsoMinpolyW.alloc d (bZ d e D N) := rfl
  obtain ⟨hBb, hHb, hub⟩ := IsoSum.sep_bounds (bs := bs) hD huU hBs
  have hzb := IsoSum.sep_pow_bounds (bs := bs) hD huU hBs
  have hAe : IsoSepElemW.alloc d bs.length U (bS e D N) = IsoSepElemW.alloc d e U (bS e D N) :=
    rfl
  have hTe : IsoSepElemW.time d bs.length U (bS e D N) = IsoSepElemW.time d e U (bS e D N) :=
    rfl
  have hBF : IsoMat.MatListAt w y.mem pB₀ bs F := IsoRoundW.matListAt_mono hB₀ hM hF₀
  unfold body
  wram_exec [y_pB, y_dd, hu, y_beta, y_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IsoSepElemW.exec hw (x₁.comap (natBank (k := 127) (n := 159) (by norm_num)))
    (bs := bs) (u := u) (U := U) (b := bS e D N) (f := F)
    (by show x₁.regs seBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs seHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs seFrontier = F; subst hx₁; wram_simp)
    (by show x₁.regs seDd = d; subst hx₁; wram_simp)
    (by show x₁.regs seUu = u; subst hx₁; wram_simp) huU
    (by show IsoMat.MatListAt w x₁.mem (x₁.regs sePB) bs F; rw [em₁]; subst hx₁; wram_simp
        exact hBF)
    hBb hHb hub (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hz₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y₁.regs seRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs seFrontier = F' := ⟨_, rfl⟩
  have hz₁' : VecAt w y₁.mem PZ (flatEquiv d (sepElem bs u)) F₁ := hPZ ▸ hF₁ ▸ hz₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + IsoSepElemW.alloc d e U (bS e D N) := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 159, 144 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin 159, 144 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -⟩ := bank_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  wram_exec [hPZ, hF₁, k₁ dd (by decide), y_dd, k₁ beta (by decide), y_beta,
    k₁ half (by decide), y_half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoMinpolyW.exec hw (x₂.comap (natBank (k := 144) (n := 159) (by norm_num)))
    (z := sepElem bs u) (b := bZ d e D N) (f := F₁)
    (by show x₂.regs mpBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mpHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs mpFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs mpDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs mpPz) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hz₁')
    hzb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hdeg₂, -, -, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hdeg₂' : y₂.regs mpDeg = minpolyDeg (sepElem bs u) := hdeg₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mpFrontier = F' := ⟨_, rfl⟩
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoMinpolyW.alloc d (bZ d e D N) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 159, 144 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 159, 144 ≤ q.val → q ≠ pz → q ≠ frontier → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, -, c₇, c₈, c₉, c₁₀, c₁₁⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq
  have y₂ee : y₂.regs ee = e := by rw [k₂ ee (by decide) (by decide) (by decide), y_ee]
  have y₂uu : y₂.regs uu = u := by rw [k₂ uu (by decide) (by decide) (by decide), hu]
  have y₂lim : y₂.regs lim = U + 1 := by rw [k₂ lim (by decide) (by decide) (by decide), y_lim]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), y_one]
  have hmF : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by
    rw [hm₂ a (by omega), hm₁ a ha]
  have hTi : iterTime d e D N = IsoSepElemW.time d e U (bS e D N) +
      IsoMinpolyW.time d (bZ d e D N) + 20 := rfl
  have hia1 : 1 ≤ iterAlloc d e D N := by rw [hia]; unfold IsoMinpolyW.alloc; omega
  have hUa : U + 1 ≤ (U + 1) * iterAlloc d e D N := Nat.le_mul_of_pos_right _ hia1
  have hu1 : Fits w (u + 1) := hfit.of_le (by omega)
  by_cases hdeg : minpolyDeg (sepElem bs u) = e
  · wram_exec [hdeg₂', hF₂, y₂ee, hdeg, y₂uu, y₂lim]
    refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega,
      fun a ha => by wram_simp; rw [hmF a (by omega), hM a ha], Or.inr ⟨by wram_simp,
      by wram_simp; omega, by wram_simp; exact hdeg, by wram_simp; exact hbefore,
      by wram_simp; omega⟩⟩, by wram_simp; omega⟩
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    wram_simp
    rw [k₂ q hq b₄ b₁, r q hq hS]
  · wram_exec [hdeg₂', hF₂, y₂ee, hdeg, y₂uu, y₂one]
    refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega,
      fun a ha => by wram_simp; rw [hmF a (by omega), hM a ha], Or.inl ⟨by wram_simp; omega,
      by wram_simp; rw [k₂ idx (by decide) (by decide) (by decide), hidx], ?_,
      by wram_simp; omega⟩⟩, by wram_simp; omega⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
      wram_simp
      rw [k₂ q hq b₄ b₁, r q hq hS]
    · wram_simp
      intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv' | hv'
      · exact hbefore v hv'
      · rw [hv']; exact hdeg

set_option maxHeartbeats 4000000 in
/-- **The search for a generator of the center on the word RAM (Lemma 15, `centerGenIdx`).** For
a list `bs` of `d × d` matrices at `pB` (`MatListAt`) below the frontier `f`, every member scaled
by `D ≥ 1` to integers of absolute value at most `N` (`IsoAlg.Scaled`), `d` in `dd`, the radix in
`beta`, `w / 2` in `half`, and `f + alloc d |bs| D N` fitting a word, the program leaves in `idx`
the index `(IsoSum.searchIdx bs).getD 0` (for `bs = centerBasis gens` this is
`(centerGenIdx gens).getD 0`, at most `sepBound |bs|`), within `time d |bs| D N` instructions
(at most `sepBound |bs| + 1` candidates). Memory below `f`, the radix, `half`, `pB` and `dd` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 159) {d : ℕ} {bs : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hB : IsoMat.MatListAt w x.mem (x.regs pB) bs f)
    (hD : 0 < D) (hBs : ∀ b ∈ bs, IsoAlg.Scaled b D N)
    (hfit : Fits w (f + alloc d bs.length D N)) :
    ∃ y, ExecWithin w program x y (time d bs.length D N) ∧
      y.regs idx = (IsoSum.searchIdx bs).getD 0 ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d bs.length D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pB = x.regs pB ∧ y.regs dd = d := by
  obtain ⟨pB₀, hpB⟩ : ∃ p, x.regs pB = p := ⟨_, rfl⟩
  rw [hpB] at hB ⊢
  have hlenB : x.mem pB₀ = bs.length := by have := hB.2.1; simpa using this
  have hpBe : pB₀ + 1 + bs.length < f := by have := hB.1; simpa using this
  set e := bs.length with he
  set U := sepBound e with hU
  have hal : alloc d e D N = (U + 1) * iterAlloc d e D N := rfl
  have hti : time d e D N = (U + 1) * (iterTime d e D N + 2) + 20 := rfl
  have hia2 : 2 ≤ iterAlloc d e D N := by unfold iterAlloc IsoMinpolyW.alloc; omega
  have hUa : U + 1 ≤ (U + 1) * iterAlloc d e D N := Nat.le_mul_of_pos_right _ (by omega)
  have hUa2 : 2 ≤ (U + 1) * iterAlloc d e D N := le_trans hia2 (Nat.le_mul_of_pos_left _ (by omega))
  have hep : e * (e - 1) ≤ U + 1 := IsoSum.mul_pred_le_sepBound e
  have hU' : U = (e - 1) * (e * (e - 1) / 2) := IsoSum.sepBound_eq e
  rw [hal] at hfit ⊢
  rw [hti]
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfe1 : Fits w (e - 1) := hfit.of_le (by omega)
  have hfee : Fits w (e * (e - 1)) := hfit.of_le (by omega)
  have hfdiv : Fits w (e * (e - 1) / 2) := hfit.of_le (by have := Nat.div_le_self (e * (e - 1)) 2; omega)
  have hfU : Fits w ((e - 1) * (e * (e - 1) / 2)) := hfit.of_le (by omega)
  have hfU1 : Fits w ((e - 1) * (e * (e - 1) / 2) + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpB, hlenB]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have x₀uu : x₀.regs uu = 0 := by subst hx₀; wram_simp
  have x₀idx : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have x₀lim : x₀.regs lim = U + 1 := by subst hx₀; wram_simp; omega
  have x₀ee : x₀.regs ee = e := by subst hx₀; wram_simp
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀r : ∀ q : Fin 159, q ≠ one → q ≠ two → q ≠ ee → q ≠ t → q ≠ s → q ≠ lim → q ≠ idx →
      q ≠ uu → x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; subst hx₀; wram_simp
  have x₀fr : x₀.regs frontier = f := by
    rw [x₀r frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hf]
  have hI : Inv bs (U + 1) f (iterAlloc d e D N) x.mem x₀ x₀ :=
    ⟨fun _ _ _ => rfl, by rw [x₀fr], fun a _ => by rw [em₀],
      Or.inl ⟨by rw [x₀uu]; omega, x₀idx, fun v hv => by rw [x₀uu] at hv; omega,
        by rw [x₀fr, x₀uu]; omega⟩⟩
  obtain ⟨y, hy, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt uu lim)
    (body := ram[ ⟪body⟫ ]) (Inv bs (U + 1) f (iterAlloc d e D N) x.mem x₀)
    (fun y => U + 1 - y.regs uu)
    (fun y hy hc => body_step hw (pB₀ := pB₀) hD hBs hB
      (by rw [x₀r pB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hpB])
      (by rw [x₀r dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hdd])
      (by rw [x₀r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hbeta])
      (by rw [x₀r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hhalf])
      x₀ee x₀one x₀lim hfit y hy (by simpa [Cond.holds_lt] using hc)) hI
  refine WP.of_execWithin hy ?_
  obtain ⟨hfz, hFy₀, hMy, hmode⟩ := hIy
  have ry : ∀ q : Fin 159, 144 ≤ q.val → q ∉ loopRegs → q ≠ one → q ≠ two → q ≠ ee → q ≠ t →
      q ≠ s → q ≠ lim → y.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    have h₁' := h₁
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h₁'
    obtain ⟨-, b₂, b₃, -, -⟩ := h₁'
    rw [hfz q hq h₁, x₀r q h₂ h₃ h₄ h₅ h₆ h₇ b₂ b₃]
  have ylim : y.regs lim = U + 1 := by rw [hfz lim (by decide) (by decide), x₀lim]
  rw [Cond.holds_lt, ylim] at hstop
  have hx₀uu : U + 1 - x₀.regs uu = U + 1 := by rw [x₀uu]; omega
  rw [hx₀uu]
  have hUe : sepBound bs.length = U := rfl
  have hTe : (U + 1) * (iterTime d bs.length D N + 2) = (U + 1) * (iterTime d e D N + 2) := rfl
  refine ⟨by omega, ?_, by omega, ?_, fun a ha => by rw [hMy a ha], ?_, ?_, ?_, ?_⟩
  · rcases hmode with ⟨huL, hidx, hbefore, -⟩ | ⟨-, hidxL, hdeg, hbefore, -⟩
    · rw [hidx, IsoSum.searchIdx_eq_none (fun v hv => hbefore v (by omega))]
      rfl
    · rw [IsoSum.searchIdx_eq_some hidxL hdeg hbefore]
      rfl
  · rcases hmode with ⟨huL, -, -, hFE⟩ | ⟨-, hidxL, -, -, hFE⟩
    · have : y.regs uu * iterAlloc d e D N ≤ (U + 1) * iterAlloc d e D N :=
        Nat.mul_le_mul_right _ huL
      omega
    · have : (y.regs idx + 1) * iterAlloc d e D N ≤ (U + 1) * iterAlloc d e D N :=
        Nat.mul_le_mul_right _ hidxL
      omega
  · rw [ry beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hbeta]
  · rw [ry half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hhalf]
  · rw [ry pB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpB]
  · rw [ry dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hdd]

/-- **The search on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 159 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {bs : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hB : IsoMat.MatListAt w x.mem (x.regs (g pB)) bs f)
    (hD : 0 < D) (hBs : ∀ b ∈ bs, IsoAlg.Scaled b D N)
    (hfit : Fits w (f + alloc d bs.length D N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d bs.length D N) ∧
      y.regs (g idx) = (IsoSum.searchIdx bs).getD 0 ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d bs.length D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hB hD hBs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end IsoSearchW

/-! ### The generator of the center -/

namespace IsoCenterGenW

/-- The generators of `IsoCenterW` (bank register `IsoCenterW.pg`). -/
abbrev cePg : Fin 194 := 177
/-- The dimension of `IsoCenterW` (bank register `IsoCenterW.dd`). -/
abbrev ceDd : Fin 194 := 178
/-- The radix of `IsoCenterW` (bank register `IsoCenterW.beta`). -/
abbrev ceBeta : Fin 194 := 179
/-- The half width of `IsoCenterW` (bank register `IsoCenterW.half`). -/
abbrev ceHalf : Fin 194 := 180
/-- The frontier of `IsoCenterW` (bank register `IsoCenterW.frontier`). -/
abbrev ceFrontier : Fin 194 := 181
/-- The result of `IsoCenterW` (bank register `IsoCenterW.res`). -/
abbrev ceRes : Fin 194 := 182
/-- The matrices of `IsoSearchW` (bank register `IsoSearchW.pB`). -/
abbrev srPB : Fin 194 := 144
/-- The dimension of `IsoSearchW` (bank register `IsoSearchW.dd`). -/
abbrev srDd : Fin 194 := 145
/-- The radix of `IsoSearchW` (bank register `IsoSearchW.beta`). -/
abbrev srBeta : Fin 194 := 146
/-- The half width of `IsoSearchW` (bank register `IsoSearchW.half`). -/
abbrev srHalf : Fin 194 := 147
/-- The frontier of `IsoSearchW` (bank register `IsoSearchW.frontier`). -/
abbrev srFrontier : Fin 194 := 148
/-- The index of `IsoSearchW` (bank register `IsoSearchW.idx`). -/
abbrev srIdx : Fin 194 := 149
/-- The matrices of `IsoSepElemW` (bank register `IsoSepElemW.pB`). -/
abbrev sePB : Fin 194 := 106
/-- The dimension of `IsoSepElemW` (bank register `IsoSepElemW.dd`). -/
abbrev seDd : Fin 194 := 107
/-- The index of `IsoSepElemW` (bank register `IsoSepElemW.uu`). -/
abbrev seUu : Fin 194 := 108
/-- The radix of `IsoSepElemW` (bank register `IsoSepElemW.beta`). -/
abbrev seBeta : Fin 194 := 109
/-- The half width of `IsoSepElemW` (bank register `IsoSepElemW.half`). -/
abbrev seHalf : Fin 194 := 110
/-- The frontier of `IsoSepElemW` (bank register `IsoSepElemW.frontier`). -/
abbrev seFrontier : Fin 194 := 111
/-- The result of `IsoSepElemW` (bank register `IsoSepElemW.res`). -/
abbrev seRes : Fin 194 := 112
/-- The address of the generators (`MatListAt`; preserved). -/
abbrev pg : Fin 194 := 186
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 194 := 187
/-- The radix (preserved). -/
abbrev beta : Fin 194 := 188
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 194 := 189
/-- The frontier. -/
abbrev frontier : Fin 194 := 190
/-- The result: the address of the flattened generator `centerGen gens`. -/
abbrev res : Fin 194 := 191
/-- The address of the basis of the center. -/
abbrev pB : Fin 194 := 192
/-- The index of the search. -/
abbrev idx : Fin 194 := 193

/-- **The generator of the center** `centerGen gens`: the basis of the center (`IsoCenterW`), the
search (`IsoSearchW`), and `z_u` for the index found (`IsoSepElemW`). -/
def program : Code .standard 194 := ram[
  cePg ← pg; ceDd ← dd; ceBeta ← beta; ceHalf ← half; ceFrontier ← frontier;
  ⟪IsoCenterW.program.rename (natBank (by norm_num))⟫;
  pB ← ceRes; frontier ← ceFrontier;
  srPB ← pB; srDd ← dd; srBeta ← beta; srHalf ← half; srFrontier ← frontier;
  ⟪IsoSearchW.program.rename (natBank (by norm_num))⟫;
  idx ← srIdx; frontier ← srFrontier;
  sePB ← pB; seDd ← dd; seUu ← idx; seBeta ← beta; seHalf ← half; seFrontier ← frontier;
  ⟪IsoSepElemW.program.rename (natBank (by norm_num))⟫;
  res ← seRes; frontier ← seFrontier ]

/-- The instruction bound, for `ng` generators scaled by `D` with numerators at most `N`, an
algebra basis of `nb` matrices, a center of dimension `e`, and `Dc` the denominator of its basis
(`IsoSum.cenDen`). -/
def time (d ng nb e Dc D N : ℕ) : ℕ :=
  IsoCenterW.time d ng nb e D N + IsoSearchW.time d e Dc (IsoSum.cenNum d ng nb D N) +
    IsoSepElemW.time d e (sepBound e) (IsoSearchW.bS e Dc (IsoSum.cenNum d ng nb D N)) + 30

/-- The cells allocated at the frontier. -/
def alloc (d ng nb e Dc D N : ℕ) : ℕ :=
  IsoCenterW.alloc d ng nb e D N + IsoSearchW.alloc d e Dc (IsoSum.cenNum d ng nb D N) +
    IsoSepElemW.alloc d e (sepBound e) (IsoSearchW.bS e Dc (IsoSum.cenNum d ng nb D N))

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 194} (hq : 186 ≤ q.val) :
    q ≠ cePg ∧ q ≠ ceDd ∧ q ≠ ceBeta ∧ q ≠ ceHalf ∧ q ≠ ceFrontier ∧ q ≠ srPB ∧ q ≠ srDd ∧
      q ≠ srBeta ∧ q ≠ srHalf ∧ q ≠ srFrontier ∧ q ≠ sePB ∧ q ≠ seDd ∧ q ≠ seUu ∧ q ≠ seBeta ∧
      q ≠ seHalf ∧ q ≠ seFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

set_option maxHeartbeats 8000000 in
/-- **The generator of the center on the word RAM (Lemma 15, `centerGen`).** For a list `gens`
of `d × d` matrices at `pg` (`MatListAt`) below the frontier `f`, every generator scaled by
`D ≥ 1` to integers of absolute value at most `N`, `d` in `dd`, the radix in `beta`, `w / 2` in
`half`, and `f + alloc …` fitting a word, the program writes the flattened matrix
`centerGen gens` at the address in `res`, within `time d |gens| |algBasis gens|
|centerBasis gens| (cenDen gens D) D N` instructions. Memory below `f`, the radix, `half`, `pg`
and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 194) {d : ℕ} {gens : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hG : IsoMat.MatListAt w x.mem (x.regs pg) gens f)
    (hD : 0 < D) (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N)
    (hfit : Fits w (f + alloc d gens.length (algBasis gens).length (centerBasis gens).length
      (IsoSum.cenDen gens D) D N)) :
    ∃ y, ExecWithin w program x y (time d gens.length (algBasis gens).length
        (centerBasis gens).length (IsoSum.cenDen gens D) D N) ∧
      VecAt w y.mem (y.regs res) (flatEquiv d (centerGen gens)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc d gens.length (algBasis gens).length (centerBasis gens).length
        (IsoSum.cenDen gens D) D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pg = x.regs pg ∧ y.regs dd = d := by
  obtain ⟨pG₀, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  rw [hpG] at hG ⊢
  set Bc := centerBasis gens with hBc
  set e := Bc.length with he
  set Dc := IsoSum.cenDen gens D with hDc
  set Nc := IsoSum.cenNum d gens.length (algBasis gens).length D N with hNc
  have hDc0 : 0 < Dc := IsoSum.cenDen_pos gens hD
  have hBs : ∀ b ∈ Bc, IsoAlg.Scaled b Dc Nc := IsoSum.centerBasis_scaled gens hD hgen
  have hal : alloc d gens.length (algBasis gens).length e Dc D N =
      IsoCenterW.alloc d gens.length (algBasis gens).length e D N +
        IsoSearchW.alloc d e Dc Nc + IsoSepElemW.alloc d e (sepBound e) (IsoSearchW.bS e Dc Nc) :=
    rfl
  have hti : time d gens.length (algBasis gens).length e Dc D N =
      IsoCenterW.time d gens.length (algBasis gens).length e D N +
        IsoSearchW.time d e Dc Nc + IsoSepElemW.time d e (sepBound e) (IsoSearchW.bS e Dc Nc) +
        30 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hTC : IsoCenterW.time d gens.length (algBasis gens).length (centerBasis gens).length D N =
      IsoCenterW.time d gens.length (algBasis gens).length e D N := rfl
  have hAC : IsoCenterW.alloc d gens.length (algBasis gens).length (centerBasis gens).length D N =
      IsoCenterW.alloc d gens.length (algBasis gens).length e D N := rfl
  have hTS : IsoSepElemW.time d Bc.length (sepBound e) (IsoSearchW.bS e Dc Nc) =
      IsoSepElemW.time d e (sepBound e) (IsoSearchW.bS e Dc Nc) := rfl
  have hTR : IsoSearchW.time d Bc.length Dc Nc = IsoSearchW.time d e Dc Nc := rfl
  have hAS : IsoSepElemW.alloc d Bc.length (sepBound e) (IsoSearchW.bS e Dc Nc) =
      IsoSepElemW.alloc d e (sepBound e) (IsoSearchW.bS e Dc Nc) := rfl
  have hAR : IsoSearchW.alloc d Bc.length Dc Nc = IsoSearchW.alloc d e Dc Nc := rfl
  unfold program
  wram_exec [hpG, hdd, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoCenterW.exec hw (x₁.comap (natBank (k := 186) (n := 194) (by norm_num)))
    (gens := gens) (D := D) (N := N) (f := f)
    (by show x₁.regs ceBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs ceHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs ceFrontier = f; subst hx₁; wram_simp)
    (by show x₁.regs ceDd = d; subst hx₁; wram_simp)
    (by show IsoMat.MatListAt w x₁.mem (x₁.regs cePg) gens f; rw [em₁]; subst hx₁; wram_simp
        exact hG)
    hD hgen (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hlo₁R, hB₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y₁.regs ceRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs ceFrontier = F' := ⟨_, rfl⟩
  have hB₁' : IsoMat.MatListAt w y₁.mem PB Bc F₁ := hPB ▸ hF₁ ▸ hB₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + IsoCenterW.alloc d gens.length (algBasis gens).length e D N :=
    hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 194, 186 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 194, 186 ≤ q.val → y₁.regs q = x.regs q := fun q hq => by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, -⟩ := bank_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  -- the search
  wram_exec [hPB, hF₁, k₁ dd (by decide), hdd, k₁ beta (by decide), hbeta, k₁ half (by decide),
    hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoSearchW.exec hw (x₂.comap (natBank (k := 159) (n := 194) (by norm_num)))
    (bs := Bc) (D := Dc) (N := Nc) (f := F₁)
    (by show x₂.regs srBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs srHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs srFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs srDd = d; subst hx₂; wram_simp)
    (by show IsoMat.MatListAt w x₂.mem (x₂.regs srPB) Bc F₁; rw [em₂]; subst hx₂; wram_simp
        exact hB₁')
    hDc0 hBs (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hidx₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hidx₂' : y₂.regs srIdx = (IsoSum.searchIdx Bc).getD 0 := hidx₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs srFrontier = F' := ⟨_, rfl⟩
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoSearchW.alloc d e Dc Nc := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 194, 186 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂ : ∀ q : Fin 194, 186 ≤ q.val → q ≠ pB → q ≠ frontier → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, c₆, c₇, c₈, c₉, c₁₀, -⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq
  have k₂pB : y₂.regs pB = PB := by rw [g₂ pB (by decide)]; subst hx₂; wram_simp [hPB]
  -- the generator
  set u := (IsoSum.searchIdx Bc).getD 0 with hu
  have huU : u ≤ sepBound e := IsoSum.searchIdx_getD_le Bc
  obtain ⟨hBb, hHb, hub⟩ := IsoSum.sep_bounds (bs := Bc) hDc0 huU hBs
  have hBF : IsoMat.MatListAt w y₂.mem PB Bc F₂ :=
    IsoRoundW.matListAt_mono hB₁' hm₂ hlo₂'
  wram_exec [hidx₂', hF₂, k₂pB, k₂ dd (by decide) (by decide) (by decide), hdd,
    k₂ beta (by decide) (by decide) (by decide), hbeta,
    k₂ half (by decide) (by decide) (by decide), hhalf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (IsoSepElemW.exec hw (x₃.comap (natBank (k := 127) (n := 194) (by norm_num)))
    (bs := Bc) (u := u) (U := sepBound e) (b := IsoSearchW.bS e Dc Nc) (f := F₂)
    (by show x₃.regs seBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs seHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs seFrontier = F₂; subst hx₃; wram_simp)
    (by show x₃.regs seDd = d; subst hx₃; wram_simp)
    (by show x₃.regs seUu = u; subst hx₃; wram_simp) huU
    (by show IsoMat.MatListAt w x₃.mem (x₃.regs sePB) Bc F₂; rw [em₃]; subst hx₃; wram_simp
        exact hBF)
    hBb hHb hub (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hz₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -⟩, hout₃⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y₃.regs seRes = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs seFrontier = F' := ⟨_, rfl⟩
  have hz₃' : VecAt w y₃.mem PZ (flatEquiv d (centerGen gens)) F₃ := by
    rw [IsoSum.centerGen_eq]; exact hPZ ▸ hF₃ ▸ hz₃
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + IsoSepElemW.alloc d e (sepBound e) (IsoSearchW.bS e Dc Nc) := hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 194, 186 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ (by omega))
  have k₃ : ∀ q : Fin 194, 186 ≤ q.val → q ≠ pB → q ≠ frontier → q ≠ idx →
      y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆⟩ := bank_ne hq
    rw [g₃ q hq]; subst hx₃; wram_simp; exact k₂ q hq h₁ h₂
  wram_exec [hPZ, hF₃]
  refine ⟨by wram_simp; exact hz₃', by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  · wram_simp; rw [k₃ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [k₃ half (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [k₃ pg (by decide) (by decide) (by decide) (by decide), hpG]
  · wram_simp; rw [k₃ dd (by decide) (by decide) (by decide) (by decide), hdd]

/-- **The generator of the center on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 194 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {gens : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (g pg)) gens f)
    (hD : 0 < D) (hgen : ∀ g' ∈ gens, IsoAlg.Scaled g' D N)
    (hfit : Fits w (f + alloc d gens.length (algBasis gens).length (centerBasis gens).length
      (IsoSum.cenDen gens D) D N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d gens.length (algBasis gens).length
        (centerBasis gens).length (IsoSum.cenDen gens D) D N) ∧
      VecAt w y.mem (y.regs (g res)) (flatEquiv d (centerGen gens)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d gens.length (algBasis gens).length
        (centerBasis gens).length (IsoSum.cenDen gens D) D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hG hD hgen hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end IsoCenterGenW

/-! ### Level F: heights of the generator and of the factors -/

namespace IsoSum

variable {d : ℕ}

/-- The numerator bound of the generator of the center. -/
def zNum (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  hornerNum (cenNum d gens.length (algBasis gens).length D N)
    (sepBound (centerBasis gens).length) (centerBasis gens).length

/-- **The generator of the center is scaled** by `cenDen gens D`, with numerators at most
`zNum gens D N`. -/
theorem centerGen_scaled (gens : List (Mat d)) {D N : ℕ} (hD : 0 < D)
    (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N) :
    IsoAlg.Scaled (centerGen gens) (cenDen gens D) (zNum gens D N) := by
  rw [centerGen_eq]
  exact sepElem_scaled (searchIdx_getD_le _) (centerBasis_scaled gens hD hgen)

/-- The bit bound of the powers `z^0, …, z^S` and of the factor coefficients. -/
def sumBits (d Dz Nz S : ℕ) : ℕ := IsoAlg.wordBits d Dz Nz S + S

/-- The numerator bound of the matrices `f(z)` for at most `S` coefficients of absolute value at
most `2 ^ S`. -/
def evalNum (d Dz Nz S : ℕ) : ℕ := S * 2 ^ S * IsoAlg.wordBound d Dz Nz S

/-- The bit bound of the matrices `f(z)`. -/
def evalBits (d Dz Nz S : ℕ) : ℕ := Nat.log 2 (evalNum d Dz Nz S + Dz ^ S) + 1

/-- The powers `z^i`, `i ≤ S`, are bounded by `2 ^ sumBits`. -/
theorem pow_sumBits {z : Mat d} {Dz Nz : ℕ} (hD : 0 < Dz) (hz : IsoAlg.Scaled z Dz Nz) (S : ℕ) :
    ∀ i ≤ S, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ sumBits d Dz Nz S ∧
      ((z ^ i) r s).den ≤ 2 ^ sumBits d Dz Nz S := by
  intro i hi r s
  obtain ⟨h₁, h₂⟩ := ((IsoMinpoly.isWord_pow z i).mono hi).num_den_le_two_pow hD
    (fun g hg => by rw [List.mem_singleton.1 hg]; exact hz) r s
  have hle : 2 ^ IsoAlg.wordBits d Dz Nz S ≤ 2 ^ sumBits d Dz Nz S :=
    Nat.pow_le_pow_right (by norm_num) (by unfold sumBits; omega)
  exact ⟨h₁.trans hle, h₂.trans hle⟩

/-- Coefficients bounded by `2 ^ S` are bounded by `2 ^ sumBits`. -/
theorem coef_sumBits {x : ℤ} {S : ℕ} (Dz Nz : ℕ) (h : x.natAbs ≤ 2 ^ S) :
    x.natAbs ≤ 2 ^ sumBits d Dz Nz S :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (by unfold sumBits; omega))

/-- **The matrices `f(z)` are scaled** by `Dz ^ S`, with numerators at most `evalNum`. -/
theorem evalZ_scaled_S {z : Mat d} {Dz Nz : ℕ} (hD : 0 < Dz) (hz : IsoAlg.Scaled z Dz Nz)
    {l : List ℤ} {S : ℕ} (hl : l.length ≤ S) (hc : ∀ x ∈ l, x.natAbs ≤ 2 ^ S) :
    IsoAlg.Scaled (evalZ l z) (Dz ^ S) (evalNum d Dz Nz S) :=
  evalZ_scaled hD hz hl hc

/-- The matrices `f(z)` are bounded by `2 ^ evalBits`. -/
theorem evalZ_evalBits {z : Mat d} {Dz Nz : ℕ} (hD : 0 < Dz) (hz : IsoAlg.Scaled z Dz Nz)
    {l : List ℤ} {S : ℕ} (hl : l.length ≤ S) (hc : ∀ x ∈ l, x.natAbs ≤ 2 ^ S) :
    ∀ r s, ((evalZ l z) r s).num.natAbs ≤ 2 ^ evalBits d Dz Nz S ∧
      ((evalZ l z) r s).den ≤ 2 ^ evalBits d Dz Nz S :=
  scaled_two_pow (pow_pos hD S) (evalZ_scaled_S hD hz hl hc)

end IsoSum

/-! ### Lemma 15: the isotypic summands with the cited factoring program -/

namespace IsotypicW

variable {F : Algorithm.FactorOracle}

/-- The bank of the cited program `C.code` (registers `0, …, C.r - 1`). -/
def gC (C : FactorCode F) : Fin C.r → Fin (C.r + 204) := Fin.castLE (by omega)
/-- The bank of `IsoCenterGenW` (registers `0, …, 193`). -/
def gG (C : FactorCode F) : Fin 194 → Fin (C.r + 204) := Fin.castLE (by omega)
/-- The bank of `IsoMinpolyZW` (registers `0, …, 151`). -/
def gM (C : FactorCode F) : Fin 152 → Fin (C.r + 204) := Fin.castLE (by omega)
/-- The bank of `IsoSummandsW` (registers `0, …, 147`). -/
def gS (C : FactorCode F) : Fin 148 → Fin (C.r + 204) := Fin.castLE (by omega)
/-- The bank of `IsoSumBasisW` (registers `0, …, 148`). -/
def gB (C : FactorCode F) : Fin 149 → Fin (C.r + 204) := Fin.castLE (by omega)
/-- Input: the address of the generators (`MatListAt`; preserved). -/
def pg (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 194, by omega⟩
/-- The dimension `d` (preserved). -/
def dd (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 195, by omega⟩
/-- The radix (preserved). -/
def beta (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 196, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 197, by omega⟩
/-- The frontier. -/
def frontier (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 198, by omega⟩
/-- Output: the address of the result. -/
def res (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 199, by omega⟩
/-- The address of the flattened generator `z` of the center. -/
def pz (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 200, by omega⟩
/-- The address of the integer list `minpolyZ z`. -/
def pl (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 201, by omega⟩
/-- The address of the list of factors. -/
def pL (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 202, by omega⟩
/-- Input of the sum: the address of the flags of the selection (`WordsAt`; preserved). -/
def pI (C : FactorCode F) : Fin (C.r + 204) := ⟨C.r + 203, by omega⟩

/-- The bank of the cited program is injective. -/
theorem gC_injective (C : FactorCode F) : (gC C).Injective := Fin.castLE_injective _
/-- The bank of `IsoCenterGenW` is injective. -/
theorem gG_injective (C : FactorCode F) : (gG C).Injective := Fin.castLE_injective _
/-- The bank of `IsoMinpolyZW` is injective. -/
theorem gM_injective (C : FactorCode F) : (gM C).Injective := Fin.castLE_injective _
/-- The bank of `IsoSummandsW` is injective. -/
theorem gS_injective (C : FactorCode F) : (gS C).Injective := Fin.castLE_injective _
/-- The bank of `IsoSumBasisW` is injective. -/
theorem gB_injective (C : FactorCode F) : (gB C).Injective := Fin.castLE_injective _

/-- The bank registers lie below the glue registers. -/
theorem gC_val (C : FactorCode F) (i : Fin C.r) : (gC C i : ℕ) < C.r := i.2
/-- The bank of `IsoCenterGenW` lies below `194`. -/
theorem gG_val (C : FactorCode F) (i : Fin 194) : (gG C i : ℕ) < 194 := i.2
/-- The bank of `IsoMinpolyZW` lies below `152`. -/
theorem gM_val (C : FactorCode F) (i : Fin 152) : (gM C i : ℕ) < 152 := i.2
/-- The bank of `IsoSummandsW` lies below `148`. -/
theorem gS_val (C : FactorCode F) (i : Fin 148) : (gS C i : ℕ) < 148 := i.2
/-- The bank of `IsoSumBasisW` lies below `149`. -/
theorem gB_val (C : FactorCode F) (i : Fin 149) : (gB C i : ℕ) < 149 := i.2

/-- **The front**: the generator `z` of the center (`IsoCenterGenW`), the integer minimal
polynomial `minpolyZ z` (`IsoMinpolyZW`), and its factors by the cited program `C.code`. -/
def front (C : FactorCode F) : Code .standard (C.r + 204) :=
  .seq (.op (.copy (gG C IsoCenterGenW.pg) (pg C))) <|
  .seq (.op (.copy (gG C IsoCenterGenW.dd) (dd C))) <|
  .seq (.op (.copy (gG C IsoCenterGenW.beta) (beta C))) <|
  .seq (.op (.copy (gG C IsoCenterGenW.half) (half C))) <|
  .seq (.op (.copy (gG C IsoCenterGenW.frontier) (frontier C))) <|
  .seq (IsoCenterGenW.program.rename (gG C)) <|
  .seq (.op (.copy (pz C) (gG C IsoCenterGenW.res))) <|
  .seq (.op (.copy (frontier C) (gG C IsoCenterGenW.frontier))) <|
  .seq (.op (.copy (gM C IsoMinpolyZW.pz) (pz C))) <|
  .seq (.op (.copy (gM C IsoMinpolyZW.dd) (dd C))) <|
  .seq (.op (.copy (gM C IsoMinpolyZW.beta) (beta C))) <|
  .seq (.op (.copy (gM C IsoMinpolyZW.half) (half C))) <|
  .seq (.op (.copy (gM C IsoMinpolyZW.frontier) (frontier C))) <|
  .seq (IsoMinpolyZW.program.rename (gM C)) <|
  .seq (.op (.copy (pl C) (gM C IsoMinpolyZW.res))) <|
  .seq (.op (.copy (frontier C) (gM C IsoMinpolyZW.frontier))) <|
  .seq (.op (.copy (gC C C.pa) (pl C))) <|
  .seq (.op (.copy (gC C C.beta) (beta C))) <|
  .seq (.op (.copy (gC C C.half) (half C))) <|
  .seq (.op (.copy (gC C C.frontier) (frontier C))) <|
  .seq (C.code.rename (gC C)) <|
  .seq (.op (.copy (pL C) (gC C C.res))) <|
  .op (.copy (frontier C) (gC C C.frontier))

/-- The bit bound of the powers of the generator for its minimal polynomial. -/
abbrev bz {d : ℕ} (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  IsoAlg.wordBits d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) d

/-- The cited bound `S = citedPolyBound C.c (intListSize (minpolyZ z))` at the actual call
argument: it bounds the time and the output size of the factoring call. -/
abbrev facBound {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) : ℕ :=
  citedPolyBound C.c (intListSize (minpolyZ (centerGen gens)))

/-- The instruction bound of the front. -/
def frontTime {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  IsoCenterGenW.time d gens.length (algBasis gens).length (centerBasis gens).length
      (IsoSum.cenDen gens D) D N + IsoMinpolyZW.time d (bz gens D N) + facBound C gens + 40

/-- The cells allocated by the front. -/
def frontAlloc {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  IsoCenterGenW.alloc d gens.length (algBasis gens).length (centerBasis gens).length
      (IsoSum.cenDen gens D) D N + IsoMinpolyZW.alloc d (bz gens D N) + facBound C gens

set_option maxHeartbeats 16000000 in
/-- **The front on the word RAM.** For the cited program `C` of [LLL82] (`FactorCode F`), a list
`gens` of `d × d` matrices at `pg` (`MatListAt`) below the frontier `f`, every generator scaled by
`D ≥ 1` to integers of absolute value at most `N`, `d` in `dd`, the radix in `beta`, `w / 2` in
`half`, and `f + frontAlloc C gens D N` fitting a word, the program leaves the flattened generator
`centerGen gens` at `pz` and the factors `minpolyFactors F (centerGen gens)` (`IntListListAt`, which
may share data with the cited program's input) at `pL`, within `frontTime C gens D N` instructions.
Memory below `f` and the glue registers other than `frontier`, `pz`, `pl`, `pL` are unchanged. -/
theorem front_exec (C : FactorCode F) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 204)) {d : ℕ}
    {gens : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hdd : x.regs (dd C) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (pg C)) gens f)
    (hD : 0 < D) (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N)
    (hfit : Fits w (f + frontAlloc C gens D N)) :
    ∃ y, ExecWithin w (front C) x y (frontTime C gens D N) ∧
      VecAt w y.mem (y.regs (pz C)) (flatEquiv d (centerGen gens)) (y.regs (frontier C)) ∧
      IntListListAt w y.mem (y.regs (pL C)) (minpolyFactors F (centerGen gens))
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + frontAlloc C gens D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (C.r + 204), C.r + 194 ≤ q.val → q ≠ frontier C → q ≠ pz C → q ≠ pl C →
        q ≠ pL C → y.regs q = x.regs q := by
  obtain ⟨pG₀, hpG⟩ : ∃ p, x.regs (pg C) = p := ⟨_, rfl⟩
  rw [hpG] at hG
  set z := centerGen gens with hz
  set S := facBound C gens with hSdef
  have hzs : IsoAlg.Scaled z (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) :=
    IsoSum.centerGen_scaled gens hD hgen
  have hDz : 0 < IsoSum.cenDen gens D := IsoSum.cenDen_pos gens hD
  have hzb : ∀ i ≤ d, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ bz gens D N ∧
      ((z ^ i) r s).den ≤ 2 ^ bz gens D N := fun i hi r s =>
    ((IsoMinpoly.isWord_pow z i).mono hi).num_den_le_two_pow hDz
      (fun g hg => by rw [List.mem_singleton.1 hg]; exact hzs) r s
  have hal : frontAlloc C gens D N = IsoCenterGenW.alloc d gens.length (algBasis gens).length
      (centerBasis gens).length (IsoSum.cenDen gens D) D N + IsoMinpolyZW.alloc d (bz gens D N) + S := rfl
  have hti : frontTime C gens D N = IsoCenterGenW.time d gens.length (algBasis gens).length
      (centerBasis gens).length (IsoSum.cenDen gens D) D N + IsoMinpolyZW.time d (bz gens D N) + S + 40 :=
    rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hinjG := gG_injective C
  have hinjM := gM_injective C
  have hinjC := gC_injective C
  have sG : ∀ (i : Fin 194) (q : Fin (C.r + 204)), C.r + 194 ≤ (q : ℕ) → gG C i ≠ q :=
    fun i q hq h => by have := gG_val C i; rw [h] at this; omega
  have sM : ∀ (i : Fin 152) (q : Fin (C.r + 204)), C.r + 194 ≤ (q : ℕ) → gM C i ≠ q :=
    fun i q hq h => by have := gM_val C i; rw [h] at this; omega
  have sC : ∀ (i : Fin C.r) (q : Fin (C.r + 204)), C.r + 194 ≤ (q : ℕ) → gC C i ≠ q :=
    fun i q hq h => by have := gC_val C i; rw [h] at this; omega
  have sGpg := fun i => sG i (pg C) (le_refl _)
  have sGdd := fun i => sG i (dd C) (by simp [dd])
  have sGbeta := fun i => sG i (beta C) (by simp [beta])
  have sGhalf := fun i => sG i (half C) (by simp [half])
  have sGfr := fun i => sG i (frontier C) (by simp [frontier])
  have sGpz := fun i => sG i (pz C) (by simp [pz])
  have sGpl := fun i => sG i (pl C) (by simp [pl])
  have sGpL := fun i => sG i (pL C) (by simp [pL])
  have sMpg := fun i => sM i (pg C) (le_refl _)
  have sMdd := fun i => sM i (dd C) (by simp [dd])
  have sMbeta := fun i => sM i (beta C) (by simp [beta])
  have sMhalf := fun i => sM i (half C) (by simp [half])
  have sMfr := fun i => sM i (frontier C) (by simp [frontier])
  have sMpz := fun i => sM i (pz C) (by simp [pz])
  have sMpl := fun i => sM i (pl C) (by simp [pl])
  have sMpL := fun i => sM i (pL C) (by simp [pL])
  have sCpg := fun i => sC i (pg C) (le_refl _)
  have sCdd := fun i => sC i (dd C) (by simp [dd])
  have sCbeta := fun i => sC i (beta C) (by simp [beta])
  have sChalf := fun i => sC i (half C) (by simp [half])
  have sCfr := fun i => sC i (frontier C) (by simp [frontier])
  have sCpz := fun i => sC i (pz C) (by simp [pz])
  have sCpl := fun i => sC i (pl C) (by simp [pl])
  have sCpL := fun i => sC i (pL C) (by simp [pL])
  unfold front
  wram_exec [hpG, hdd, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoCenterGenW.exec hw (x₁.comap (gG C)) (gens := gens) (D := D) (N := N) (f := f)
    (by show x₁.regs (gG C IsoCenterGenW.beta) = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (gG C IsoCenterGenW.half) = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (gG C IsoCenterGenW.frontier) = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs (gG C IsoCenterGenW.dd) = d; subst hx₁; wram_simp [hdd])
    (by show IsoMat.MatListAt w x₁.mem (x₁.regs (gG C IsoCenterGenW.pg)) gens f
        have e : x₁.regs (gG C IsoCenterGenW.pg) = pG₀ := by subst hx₁; wram_simp [hpG]
        rw [em₁, e]; exact hG)
    hD hgen (hfit.of_le (by omega)))
    renamed hinjG with y₁ ⟨⟨hz₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y₁.regs (gG C IsoCenterGenW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs (gG C IsoCenterGenW.frontier) = F' := ⟨_, rfl⟩
  rw [hPZ, hF₁] at hz₁
  rw [hF₁] at hlo₁ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hfr₁ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sG j q hq
  have k₁ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → y₁.regs q = x.regs q := fun q hq => by
    rw [hfr₁ q hq]; subst hx₁; wram_simp
  have k₁dd : y₁.regs (dd C) = d := by rw [k₁ _ (by simp [dd]), hdd]
  have k₁beta : y₁.regs (beta C) = radix w := by rw [k₁ _ (by simp [beta]), hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by rw [k₁ _ (by simp [half]), hhalf]
  -- the integer minimal polynomial
  wram_exec [hPZ, hF₁, k₁dd, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoMinpolyZW.exec hw (x₂.comap (gM C)) (z := z) (b := bz gens D N) (f := F₁)
    (by show x₂.regs (gM C IsoMinpolyZW.beta) = radix w; subst hx₂; wram_simp)
    (by show x₂.regs (gM C IsoMinpolyZW.half) = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs (gM C IsoMinpolyZW.frontier) = F₁; subst hx₂; wram_simp)
    (by show x₂.regs (gM C IsoMinpolyZW.dd) = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs (gM C IsoMinpolyZW.pz)) _ F₁
        have e : x₂.regs (gM C IsoMinpolyZW.pz) = PZ := by subst hx₂; wram_simp
        rw [em₂, e]; exact hz₁)
    hzb (hfit.of_le (by omega)))
    renamed hinjM with y₂ ⟨⟨hlo₂R, hl₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨PLz, hPLz⟩ : ∃ p, y₂.regs (gM C IsoMinpolyZW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs (gM C IsoMinpolyZW.frontier) = F' := ⟨_, rfl⟩
  rw [hPLz, hF₂] at hl₂
  rw [hF₂] at hlo₂ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hfr₂ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => sM j q hq
  have k₂ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → q ≠ pz C → q ≠ frontier C →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ => by
    rw [hfr₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq
  have k₂pz : y₂.regs (pz C) = PZ := by rw [hfr₂ _ (by simp [pz])]; subst hx₂; wram_simp
  have k₂beta : y₂.regs (beta C) = radix w := by
    rw [k₂ _ (by simp [beta]) (by simp [beta, pz]) (by simp [beta, frontier]), hbeta]
  have k₂half : y₂.regs (half C) = w / 2 := by
    rw [k₂ _ (by simp [half]) (by simp [half, pz]) (by simp [half, frontier]), hhalf]
  -- the factors
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n₁, n₂, n₃, n₄⟩, ⟨n₅, n₆, n₇⟩, ⟨n₈, n₉⟩, n₁₀, -⟩ := hnd
  have hfC : Fits w (F₂ + S) := hfit.of_le (by omega)
  wram_exec [hPLz, hF₂, k₂beta, k₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have b₁ : x₃.regs (gC C C.beta) = radix w := by subst hx₃; wram_simp
  have b₂ : x₃.regs (gC C C.half) = w / 2 := by subst hx₃; wram_simp
  have b₃ : x₃.regs (gC C C.frontier) = F₂ := by subst hx₃; wram_simp
  have b₄ : IntListAt w x₃.mem (x₃.regs (gC C C.pa)) (minpolyZ z) F₂ := by
    have e : x₃.regs (gC C C.pa) = PLz := by subst hx₃; wram_simp
    rw [em₃, e]; exact hl₂
  clear n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀
  have hspec := C.exec_rename hinjC x₃ hw b₁ b₂ b₃ b₄ hfC
  unfold CitedRunIn at hspec
  wram_call hspec with y₄ ⟨hout₄, hF₄₁, hF₄₂, hm₄, -, hfr₄⟩
  obtain ⟨PL, hPL⟩ : ∃ p, y₄.regs (gC C C.res) = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs (gC C C.frontier) = F' := ⟨_, rfl⟩
  rw [hPL, hF₄] at hout₄
  rw [hF₄] at hF₄₁ hF₄₂
  have hfr₄' : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → y₄.regs q = x₃.regs q :=
    fun q hq => hfr₄ q fun j => sC j q hq
  have hm₄' : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have k₄ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → q ≠ pz C → q ≠ frontier C →
      q ≠ pl C → y₄.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hfr₄' q hq]; subst hx₃; wram_simp; exact k₂ q hq h₁ h₂
  have k₄pz : y₄.regs (pz C) = PZ := by
    rw [hfr₄' _ (by simp [pz])]; subst hx₃; wram_simp; exact k₂pz
  have hSe : citedPolyBound C.c (intListSize (minpolyZ z)) = S := rfl
  wram_exec [hPL, hF₄]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp [k₄pz]
    refine (hz₁.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₄' a (by omega), hm₂ a ha]
  · wram_simp
    exact hout₄
  · wram_simp; rw [hm₄' a (by omega), hm₂ a (by omega), hm₁ a ha]
  · wram_simp; exact k₄ q hq h₂ h₁ h₃

/-- **Lemma 15 on the word RAM: the bases of the isotypic summands** (`isotypicBases`): the front,
then the kernel bases of `fᵢ(z)` for the factors `fᵢ` (`IsoSummandsW`). -/
def program (C : FactorCode F) : Code .standard (C.r + 204) :=
  .seq (front C) <|
  .seq (.op (.copy (gS C IsoSummandsW.pL) (pL C))) <|
  .seq (.op (.copy (gS C IsoSummandsW.pz) (pz C))) <|
  .seq (.op (.copy (gS C IsoSummandsW.dd) (dd C))) <|
  .seq (.op (.copy (gS C IsoSummandsW.beta) (beta C))) <|
  .seq (.op (.copy (gS C IsoSummandsW.half) (half C))) <|
  .seq (.op (.copy (gS C IsoSummandsW.frontier) (frontier C))) <|
  .seq (IsoSummandsW.program.rename (gS C)) <|
  .seq (.op (.copy (res C) (gS C IsoSummandsW.res))) <|
  .op (.copy (frontier C) (gS C IsoSummandsW.frontier))

/-- The bit bound of the powers of `z` and the factor coefficients for the summands. -/
abbrev bSum {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  IsoSum.sumBits d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) (facBound C gens)

/-- The bit bound of the matrices `fᵢ(z)`. -/
abbrev bEval {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  IsoSum.evalBits d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) (facBound C gens)

/-- The instruction bound of `program`: the front (including the cited bound at the actual call
argument `minpolyZ (centerGen gens)`) and the summands, for the actual number
`numSummands F gens` of factors. -/
def time {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  frontTime C gens D N + IsoSummandsW.time d (numSummands F gens) (facBound C gens)
    (bSum C gens D N) (bEval C gens D N) + 20

/-- The cells allocated by `program`. -/
def alloc {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  frontAlloc C gens D N + IsoSummandsW.alloc d (numSummands F gens) (facBound C gens)
    (bSum C gens D N) (bEval C gens D N)

set_option maxHeartbeats 16000000 in
/-- **Lemma 15 on the word RAM: the isotypic summands** (`isotypicBases`). For the cited program
`C` of [LLL82] (`FactorCode F`), a list `gens` of `d × d` matrices at `pg` (`MatListAt`) below the
frontier `f`, every generator scaled by `D ≥ 1` to integers of absolute value at most `N`
(`IsoAlg.Scaled`), `d` in `dd`, the radix in `beta`, `w / 2` in `half`, and `f + alloc C gens D N`
fitting a word, the program writes the list of the bases of the isotypic summands
`isotypicBases F gens` (`VecListListAt`: the same vectors in the same order) at the address in
`res`, within `time C gens D N` instructions. Memory below `f`, the radix, `half`, `pg` and `dd`
are unchanged. -/
theorem exec (C : FactorCode F) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 204)) {d : ℕ}
    {gens : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hdd : x.regs (dd C) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (pg C)) gens f)
    (hD : 0 < D) (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N)
    (hfit : Fits w (f + alloc C gens D N)) :
    ∃ y, ExecWithin w (program C) x y (time C gens D N) ∧
      DichotomyW.VecListListAt w y.mem (y.regs (res C)) (isotypicBases F gens)
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C gens D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (dd C) = d := by
  set z := centerGen gens with hz
  set S := facBound C gens with hSdef
  set L := minpolyFactors F z with hL
  have hzs : IsoAlg.Scaled z (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) :=
    IsoSum.centerGen_scaled gens hD hgen
  have hDz : 0 < IsoSum.cenDen gens D := IsoSum.cenDen_pos gens hD
  obtain ⟨-, hfac⟩ := IsoSum.factor_bounds C (minpolyZ z)
  have hlen : ∀ l ∈ L, l.length ≤ S := fun l hl => (hfac l hl).1
  have hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ bSum C gens D N := fun l hl c hc =>
    IsoSum.coef_sumBits _ _ ((hfac l hl).2 c hc)
  have hbits := IsoSum.pow_sumBits hDz hzs S
  have hE : ∀ l ∈ L, ∀ r s, ((evalZ l z) r s).num.natAbs ≤ 2 ^ bEval C gens D N ∧
      ((evalZ l z) r s).den ≤ 2 ^ bEval C gens D N := fun l hl =>
    IsoSum.evalZ_evalBits hDz hzs (hlen l hl) (hfac l hl).2
  have hal : alloc C gens D N = frontAlloc C gens D N + IsoSummandsW.alloc d L.length S
      (bSum C gens D N) (bEval C gens D N) := rfl
  have hti : time C gens D N = frontTime C gens D N + IsoSummandsW.time d L.length S
      (bSum C gens D N) (bEval C gens D N) + 20 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hinjS := gS_injective C
  have sS : ∀ (i : Fin 148) (q : Fin (C.r + 204)), C.r + 194 ≤ (q : ℕ) → gS C i ≠ q :=
    fun i q hq h => by have := gS_val C i; rw [h] at this; omega
  have sSpg := fun i => sS i (pg C) (le_refl _)
  have sSdd := fun i => sS i (dd C) (by simp [dd])
  have sSbeta := fun i => sS i (beta C) (by simp [beta])
  have sShalf := fun i => sS i (half C) (by simp [half])
  have sSfr := fun i => sS i (frontier C) (by simp [frontier])
  have sSres := fun i => sS i (res C) (by simp [res])
  have sSpz := fun i => sS i (pz C) (by simp [pz])
  have sSpL := fun i => sS i (pL C) (by simp [pL])
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (front_exec C hw x hbeta hhalf hf hdd hG hD hgen (hfit.of_le (by omega)))
    with y₁ ⟨hz₁, hL₁, hlo₁, hhi₁, hm₁, hk₁⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y₁.regs (pz C) = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, y₁.regs (pL C) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs (frontier C) = F' := ⟨_, rfl⟩
  rw [hPZ, hF₁] at hz₁
  rw [hPL, hF₁] at hL₁
  rw [hF₁] at hlo₁ hhi₁
  have k₁dd : y₁.regs (dd C) = d := by
    rw [hk₁ _ (by simp [dd]) (by simp [dd, frontier]) (by simp [dd, pz]) (by simp [dd, pl])
      (by simp [dd, pL]), hdd]
  have k₁beta : y₁.regs (beta C) = radix w := by
    rw [hk₁ _ (by simp [beta]) (by simp [beta, frontier]) (by simp [beta, pz])
      (by simp [beta, pl]) (by simp [beta, pL]), hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by
    rw [hk₁ _ (by simp [half]) (by simp [half, frontier]) (by simp [half, pz])
      (by simp [half, pl]) (by simp [half, pL]), hhalf]
  wram_exec [hPL, hPZ, k₁dd, k₁beta, k₁half, hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoSummandsW.exec hw (x₂.comap (gS C)) (z := z) (L := L) (n := S)
    (b := bSum C gens D N) (bE := bEval C gens D N) (f := F₁)
    (by show x₂.regs (gS C IsoSummandsW.beta) = radix w; subst hx₂; wram_simp)
    (by show x₂.regs (gS C IsoSummandsW.half) = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs (gS C IsoSummandsW.frontier) = F₁; subst hx₂; wram_simp)
    (by show x₂.regs (gS C IsoSummandsW.dd) = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs (gS C IsoSummandsW.pz)) _ F₁
        have e : x₂.regs (gS C IsoSummandsW.pz) = PZ := by subst hx₂; wram_simp
        rw [em₂, e]; exact hz₁)
    (by show IntListListAt w x₂.mem (x₂.regs (gS C IsoSummandsW.pL)) L F₁
        have e : x₂.regs (gS C IsoSummandsW.pL) = PL := by subst hx₂; wram_simp
        rw [em₂, e]; exact hL₁)
    hlen (fun i hi => hbits i hi) hcoef hE (hfit.of_le (by omega)))
    renamed hinjS with y₃ ⟨⟨hlo₃R, hR₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -⟩, hout₃⟩
  obtain ⟨RR, hRR⟩ : ∃ p, y₃.regs (gS C IsoSummandsW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs (gS C IsoSummandsW.frontier) = F' := ⟨_, rfl⟩
  rw [hRR, hF₃] at hR₃
  rw [hF₃] at hlo₃ hhi₃
  have hm₃ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  have hfr₃ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → y₃.regs q = x₂.regs q :=
    fun q hq => hout₃ q fun j => sS j q hq
  have k₃ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → q ≠ frontier C → q ≠ pz C →
      q ≠ pl C → q ≠ pL C → y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [hfr₃ q hq]; subst hx₂; wram_simp; exact hk₁ q hq h₁ h₂ h₃ h₄
  wram_exec [hRR, hF₃]
  refine ⟨by wram_simp; exact hR₃, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₃ a (by omega), hm₁ a ha]
  · wram_simp
    rw [k₃ _ (by simp [beta]) (by simp [beta, frontier]) (by simp [beta, pz])
      (by simp [beta, pl]) (by simp [beta, pL]), hbeta]
  · wram_simp
    rw [k₃ _ (by simp [half]) (by simp [half, frontier]) (by simp [half, pz])
      (by simp [half, pl]) (by simp [half, pL]), hhalf]
  · wram_simp
    rw [k₃ _ (by simp [pg]) (by simp [pg, frontier]) (by simp [pg, pz]) (by simp [pg, pl])
      (by simp [pg, pL])]
  · wram_simp
    rw [k₃ _ (by simp [dd]) (by simp [dd, frontier]) (by simp [dd, pz]) (by simp [dd, pl])
      (by simp [dd, pL]), hdd]

/-- **Lemma 15 on the word RAM: the basis of a sum of isotypic summands** (`isotypicSumBasis`):
the front, then the kernel basis of `Π_{i ∈ I} fᵢ(z)` (`IsoSumBasisW`). -/
def sumProgram (C : FactorCode F) : Code .standard (C.r + 204) :=
  .seq (front C) <|
  .seq (.op (.copy (gB C IsoSumBasisW.pL) (pL C))) <|
  .seq (.op (.copy (gB C IsoSumBasisW.pz) (pz C))) <|
  .seq (.op (.copy (gB C IsoSumBasisW.pI) (pI C))) <|
  .seq (.op (.copy (gB C IsoSumBasisW.dd) (dd C))) <|
  .seq (.op (.copy (gB C IsoSumBasisW.beta) (beta C))) <|
  .seq (.op (.copy (gB C IsoSumBasisW.half) (half C))) <|
  .seq (.op (.copy (gB C IsoSumBasisW.frontier) (frontier C))) <|
  .seq (IsoSumBasisW.program.rename (gB C)) <|
  .seq (.op (.copy (res C) (gB C IsoSumBasisW.res))) <|
  .op (.copy (frontier C) (gB C IsoSumBasisW.frontier))

/-- The bit bound of the partial products of `IsoSumBasisW`: words of length at most
`numSummands F gens` in the matrices `fᵢ(z)`, each scaled by `cenDen^S` with numerators at most
`evalNum`. -/
abbrev bProd {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  IsoAlg.wordBits d (IsoSum.cenDen gens D ^ facBound C gens)
    (IsoSum.evalNum d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) (facBound C gens))
    (numSummands F gens)

/-- The instruction bound of `sumProgram`. -/
def sumTime {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  frontTime C gens D N + IsoSumBasisW.time d (numSummands F gens) (facBound C gens)
    (bSum C gens D N) (bProd C gens D N) + 20

/-- The cells allocated by `sumProgram`. -/
def sumAlloc {d : ℕ} (C : FactorCode F) (gens : List (Mat d)) (D N : ℕ) : ℕ :=
  frontAlloc C gens D N + IsoSumBasisW.alloc d (numSummands F gens) (facBound C gens)
    (bSum C gens D N) (bProd C gens D N)

set_option maxHeartbeats 16000000 in
/-- **Lemma 15 on the word RAM: the basis of a sum of isotypic summands** (`isotypicSumBasis`).
Under the hypotheses of `exec`, with the flags of a selection `I` of summands at `pI` (`WordsAt` of
`IsoSum.flagList (minpolyFactors F (centerGen gens)) I`, below `f`), the program writes the basis
`isotypicSumBasis F gens I` of `⨁_{i ∈ I} Vᵢ` (`VecListAt`, the same vectors in the same order) at
the address in `res`, within `sumTime C gens D N` instructions. Memory below `f`, the radix,
`half`, `pg`, `pI` and `dd` are unchanged. -/
theorem sum_exec (C : FactorCode F) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 204)) {d : ℕ}
    {gens : List (Mat d)} {I : Finset (Fin (numSummands F gens))} {D N f : ℕ}
    (hbeta : x.regs (beta C) = radix w) (hhalf : x.regs (half C) = w / 2)
    (hf : x.regs (frontier C) = f) (hdd : x.regs (dd C) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (pg C)) gens f)
    (hI : WordsAt x.mem (x.regs (pI C)) (IsoSum.flagList (minpolyFactors F (centerGen gens)) I) f)
    (hD : 0 < D) (hgen : ∀ g ∈ gens, IsoAlg.Scaled g D N)
    (hfit : Fits w (f + sumAlloc C gens D N)) :
    ∃ y, ExecWithin w (sumProgram C) x y (sumTime C gens D N) ∧
      VecListAt w y.mem (y.regs (res C)) (isotypicSumBasis F gens I).get
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + sumAlloc C gens D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pg C) = x.regs (pg C) ∧ y.regs (pI C) = x.regs (pI C) ∧ y.regs (dd C) = d := by
  obtain ⟨pI₀, hpI⟩ : ∃ p, x.regs (pI C) = p := ⟨_, rfl⟩
  rw [hpI] at hI ⊢
  have hzs : IsoAlg.Scaled (centerGen gens) (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) :=
    IsoSum.centerGen_scaled gens hD hgen
  have hDz : 0 < IsoSum.cenDen gens D := IsoSum.cenDen_pos gens hD
  obtain ⟨-, hfac⟩ := IsoSum.factor_bounds C (minpolyZ (centerGen gens))
  have hlen : ∀ l ∈ minpolyFactors F (centerGen gens), l.length ≤ facBound C gens :=
    fun l hl => (hfac l hl).1
  have hcoef : ∀ l ∈ minpolyFactors F (centerGen gens), ∀ c ∈ l,
      c.natAbs ≤ 2 ^ bSum C gens D N := fun l hl c hc =>
    IsoSum.coef_sumBits _ _ ((hfac l hl).2 c hc)
  have hbits := IsoSum.pow_sumBits hDz hzs (facBound C gens)
  have hES : ∀ l ∈ minpolyFactors F (centerGen gens), IsoAlg.Scaled (evalZ l (centerGen gens))
      (IsoSum.cenDen gens D ^ facBound C gens)
      (IsoSum.evalNum d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) (facBound C gens)) :=
    fun l hl => IsoSum.evalZ_scaled_S hDz hzs (hlen l hl) (hfac l hl).2
  have hal : sumAlloc C gens D N = frontAlloc C gens D N + IsoSumBasisW.alloc d
      (minpolyFactors F (centerGen gens)).length (facBound C gens) (bSum C gens D N)
      (IsoAlg.wordBits d (IsoSum.cenDen gens D ^ facBound C gens)
        (IsoSum.evalNum d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) (facBound C gens))
        (minpolyFactors F (centerGen gens)).length) := rfl
  have hti : sumTime C gens D N = frontTime C gens D N + IsoSumBasisW.time d
      (minpolyFactors F (centerGen gens)).length (facBound C gens) (bSum C gens D N)
      (IsoAlg.wordBits d (IsoSum.cenDen gens D ^ facBound C gens)
        (IsoSum.evalNum d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) (facBound C gens))
        (minpolyFactors F (centerGen gens)).length) + 20 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hinjB := gB_injective C
  have sB : ∀ (i : Fin 149) (q : Fin (C.r + 204)), C.r + 194 ≤ (q : ℕ) → gB C i ≠ q :=
    fun i q hq h => by have := gB_val C i; rw [h] at this; omega
  have sBpg := fun i => sB i (pg C) (le_refl _)
  have sBdd := fun i => sB i (dd C) (by simp [dd])
  have sBbeta := fun i => sB i (beta C) (by simp [beta])
  have sBhalf := fun i => sB i (half C) (by simp [half])
  have sBfr := fun i => sB i (frontier C) (by simp [frontier])
  have sBres := fun i => sB i (res C) (by simp [res])
  have sBpz := fun i => sB i (pz C) (by simp [pz])
  have sBpL := fun i => sB i (pL C) (by simp [pL])
  have sBpI := fun i => sB i (pI C) (by simp [pI])
  unfold sumProgram
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (front_exec C hw x hbeta hhalf hf hdd hG hD hgen (hfit.of_le (by omega)))
    with y₁ ⟨hz₁, hL₁, hlo₁, hhi₁, hm₁, hk₁⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y₁.regs (pz C) = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, y₁.regs (pL C) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs (frontier C) = F' := ⟨_, rfl⟩
  rw [hPZ, hF₁] at hz₁
  rw [hPL, hF₁] at hL₁
  rw [hF₁] at hlo₁ hhi₁
  have k₁dd : y₁.regs (dd C) = d := by
    rw [hk₁ _ (by simp [dd]) (by simp [dd, frontier]) (by simp [dd, pz]) (by simp [dd, pl])
      (by simp [dd, pL]), hdd]
  have k₁beta : y₁.regs (beta C) = radix w := by
    rw [hk₁ _ (by simp [beta]) (by simp [beta, frontier]) (by simp [beta, pz])
      (by simp [beta, pl]) (by simp [beta, pL]), hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by
    rw [hk₁ _ (by simp [half]) (by simp [half, frontier]) (by simp [half, pz])
      (by simp [half, pl]) (by simp [half, pL]), hhalf]
  have k₁pI : y₁.regs (pI C) = pI₀ := by
    rw [hk₁ _ (by simp [pI]) (by simp [pI, frontier]) (by simp [pI, pz]) (by simp [pI, pl])
      (by simp [pI, pL]), hpI]
  have hIF : WordsAt y₁.mem pI₀ (IsoSum.flagList (minpolyFactors F (centerGen gens)) I) F₁ :=
    ⟨by have := hI.1; omega, fun a ha => by rw [hm₁ _ (by have := hI.1; omega)]; exact hI.2 a ha⟩
  wram_exec [hPL, hPZ, k₁pI, k₁dd, k₁beta, k₁half, hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoSumBasisW.exec hw (x₂.comap (gB C)) (z := centerGen gens)
    (L := minpolyFactors F (centerGen gens)) (I := I) (n := facBound C gens)
    (b := bSum C gens D N) (DE := IsoSum.cenDen gens D ^ facBound C gens)
    (NE := IsoSum.evalNum d (IsoSum.cenDen gens D) (IsoSum.zNum gens D N) (facBound C gens))
    (f := F₁)
    (by show x₂.regs (gB C IsoSumBasisW.beta) = radix w; subst hx₂; wram_simp)
    (by show x₂.regs (gB C IsoSumBasisW.half) = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs (gB C IsoSumBasisW.frontier) = F₁; subst hx₂; wram_simp)
    (by show x₂.regs (gB C IsoSumBasisW.dd) = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs (gB C IsoSumBasisW.pz)) _ F₁
        have e : x₂.regs (gB C IsoSumBasisW.pz) = PZ := by subst hx₂; wram_simp
        rw [em₂, e]; exact hz₁)
    (by show IntListListAt w x₂.mem (x₂.regs (gB C IsoSumBasisW.pL))
          (minpolyFactors F (centerGen gens)) F₁
        have e : x₂.regs (gB C IsoSumBasisW.pL) = PL := by subst hx₂; wram_simp
        rw [em₂, e]; exact hL₁)
    (by show WordsAt x₂.mem (x₂.regs (gB C IsoSumBasisW.pI)) _ F₁
        have e : x₂.regs (gB C IsoSumBasisW.pI) = pI₀ := by subst hx₂; wram_simp
        rw [em₂, e]; exact hIF)
    hlen (fun i hi => hbits i hi) hcoef (pow_pos hDz _) hES (hfit.of_le (by omega)))
    renamed hinjB with y₃ ⟨⟨hlo₃R, hR₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -⟩, hout₃⟩
  obtain ⟨RR, hRR⟩ : ∃ p, y₃.regs (gB C IsoSumBasisW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs (gB C IsoSumBasisW.frontier) = F' := ⟨_, rfl⟩
  rw [hRR, hF₃] at hR₃
  rw [hF₃] at hlo₃ hhi₃
  have hm₃ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  have hfr₃ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → y₃.regs q = x₂.regs q :=
    fun q hq => hout₃ q fun j => sB j q hq
  have k₃ : ∀ q : Fin (C.r + 204), C.r + 194 ≤ (q : ℕ) → q ≠ frontier C → q ≠ pz C →
      q ≠ pl C → q ≠ pL C → y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [hfr₃ q hq]; subst hx₂; wram_simp; exact hk₁ q hq h₁ h₂ h₃ h₄
  wram_exec [hRR, hF₃]
  refine ⟨by wram_simp; exact hR₃, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₃ a (by omega), hm₁ a ha]
  · wram_simp
    rw [k₃ _ (by simp [beta]) (by simp [beta, frontier]) (by simp [beta, pz])
      (by simp [beta, pl]) (by simp [beta, pL]), hbeta]
  · wram_simp
    rw [k₃ _ (by simp [half]) (by simp [half, frontier]) (by simp [half, pz])
      (by simp [half, pl]) (by simp [half, pL]), hhalf]
  · wram_simp
    rw [k₃ _ (by simp [pg]) (by simp [pg, frontier]) (by simp [pg, pz]) (by simp [pg, pl])
      (by simp [pg, pL])]
  · wram_simp
    rw [k₃ _ (by simp [pI]) (by simp [pI, frontier]) (by simp [pI, pz]) (by simp [pI, pl])
      (by simp [pI, pL]), hpI]
  · wram_simp
    rw [k₃ _ (by simp [dd]) (by simp [dd, frontier]) (by simp [dd, pz]) (by simp [dd, pl])
      (by simp [dd, pL]), hdd]

/-- **The isotypic summands on renamed registers.** -/
theorem exec_rename (C : FactorCode F) {r w : ℕ} (g : Fin (C.r + 204) → Fin r) (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r) {d : ℕ} {gens : List (Mat d)} {D N f : ℕ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hdd : x.regs (g (dd C)) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (g (pg C))) gens f)
    (hD : 0 < D) (hgen : ∀ g' ∈ gens, IsoAlg.Scaled g' D N)
    (hfit : Fits w (f + alloc C gens D N)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C gens D N) ∧
      DichotomyW.VecListListAt w y.mem (y.regs (g (res C))) (isotypicBases F gens)
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C gens D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (dd C)) = d ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hdd hG hD hgen hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- **The basis of a sum of isotypic summands on renamed registers.** -/
theorem sum_exec_rename (C : FactorCode F) {r w : ℕ} (g : Fin (C.r + 204) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {d : ℕ} {gens : List (Mat d)}
    {I : Finset (Fin (numSummands F gens))} {D N f : ℕ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hdd : x.regs (g (dd C)) = d)
    (hG : IsoMat.MatListAt w x.mem (x.regs (g (pg C))) gens f)
    (hI : WordsAt x.mem (x.regs (g (pI C)))
      (IsoSum.flagList (minpolyFactors F (centerGen gens)) I) f)
    (hD : 0 < D) (hgen : ∀ g' ∈ gens, IsoAlg.Scaled g' D N)
    (hfit : Fits w (f + sumAlloc C gens D N)) :
    ∃ y, ExecWithin w ((sumProgram C).rename g) x y (sumTime C gens D N) ∧
      VecListAt w y.mem (y.regs (g (res C))) (isotypicSumBasis F gens I).get
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + sumAlloc C gens D N ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pg C)) = x.regs (g (pg C)) ∧
      y.regs (g (pI C)) = x.regs (g (pI C)) ∧ y.regs (g (dd C)) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (sum_exec C hw (x.comap g) hbeta hhalf hf hdd hG hI hD hgen hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IsotypicW

end SingleExponentialLIP.WordRAM
