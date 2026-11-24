import SingleExponentialLIP.Algorithm.Dichotomy
import SingleExponentialLIP.WordRAM.OracleContracts
import SingleExponentialLIP.WordRAM.LinAlg.Proj

/-!
# Lemma 7 on the word RAM: the least maximizer through shrunk subspaces [FSG23]

The Level-F computation `Algorithm.dichotomyF F BV Us` of Lemma 7 (*Subspace dichotomy*, §3.2 of the
paper; `Algorithm/Dichotomy.lean`) on cslib-frontier's word RAM, with the cited algorithm of
[FSG23, Thms. 3.14–3.15] taken as a hypothesis: a `ShrunkSubspaceCode O` (`WordRAM/OracleContracts.lean`)
whose program is run, renamed into a high register bank, through its contract `exec_rename`. The
program `DichotomyW.program C` computes exactly `dichotomyF O BV Us` (`DichotomyW.exec`), within the
cited bound at the actual call arguments plus an explicit polynomial-cost part, and the file derives
at Level F the height bounds of all intermediate data.

## The computation

For `BV` (`d` vectors of `ℚⁿ`) and the lists `Us` (`s` lists, `Uᵢ` of at most `N` vectors):

* `PhaseA`: the column table of `BV` (`Gather`); for every block `i` (`Block.program`): the row table
  of `Uᵢ` (`Gather`), its cleared table (`ClearDenomsW`), Bareiss–Jordan elimination over the `n`
  columns (`BareissElimColsW`; `elimState`), the basis `Bᵢ = basisF Uᵢ` at the pivot rows
  (`Select`), the coordinates `coordsF BV Bᵢ[t]` (`Coord`: `RatSolveW` on the column table, or the
  zero vector `ZeroVecW` when there is no solution, exactly as `coordsF`), the one-row inclusion table
  `inclTab BV Us i` (`Gather`) and its cleared table `Dᵢ Cᵢ` (`ClearDenomsW`, `inclInt`), and a block
  record (`BlockRecAt`: `Bᵢ`, `Dᵢ Cᵢ`, `rᵢ`, `offᵢ`); then the array of records (`ChainToArray`) and
  the family of integer matrices `dichotomyMatrices BV Us` (`Family`, `IntMatFamilyAt`), one table
  cell per round (`Family.cellVal`, `dichotomyMatrices_eq_inclInt`, `dichotomyMatrices_eq_zero`).
* the cited program of [FSG23] on the family, which returns the projector `O.run …` (`MatAt`).
* `PhaseB`: for every output index `e = c (s d) + i d + j`: the coefficients `M (j R + offᵢ + t) c`
  (`Coeff`) and their linear combination with `Bᵢ` (`LinComb`), which is `(dichotomyF O BV Us)[e]`
  (`dichotomyF_getElem`, `blockVec_eq`, `coeff_eq_blockVec`).

## Representation and conventions

* Inputs: `BV` as a list of vectors (`VecListAt`) and `Us` as a list of lists of vectors
  (`VecListListAt`), below the initial frontier `f`; the radix and `w / 2` in registers.
* Output: the list `dichotomyF O BV Us` (`VecListAt`), at the address in the result register, at or
  above `f` and inside `[f, frontier)`. As for `BareissElimColsW` and `RatSolveW`, the result is not
  moved down to `f`: its size is known only after the cited call.
* Allocation discipline: nothing below `f` is written. Data produced by an opaque routine (whose
  representation may use any cell below its own frontier) is never followed by a write below that
  routine's frontier: the coordinate vectors and the block records are linked into chains of fresh
  nodes (`ChainAt`) and copied into arrays afterwards (`ChainToArray`), the output array of `PhaseB`
  is allocated after the cited call, and its pointer cells are written below `LinComb` results only,
  whose cells all lie above (`vecAt_of_eq_above`).

## Costs

With `cb = coordBits n d β`, `R ≤ s n` and `outBits = projBits O.c n d s β + β`:

* `DichotomyW.time c n d s N β = PhaseA.time n d s N β + PhaseB.time c n d s β + 13` and
  `DichotomyW.alloc c n d s N β = PhaseA.alloc n d s N β + PhaseB.alloc c n d s β`;
  `DichotomyW.exec` runs within `citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) +
  time O.c n d s N β` instructions;
* `PhaseA.time n d s N β = Gather.time (n d) + Block.time n d s N β + ChainToArray.time s +
  Family.time d s (s n) + 100`, `Block.time n d s N β = s (Block.blockTime n d N β + 2) + 8`,
  `Block.blockTime = frontTime n N β + midTime n d β + backTime n d β` with
  `frontTime n N β = Gather.time (N n) + ClearDenomsW.time N n β +
  BareissElimColsW.time N n n (elimBits n N β) + Select.time n + 60`,
  `midTime n d β = Coord.time n d β n + ChainToArray.time n + 20` (`Coord.time n d β N =
  N (RatSolveW.time n d β cb + ZeroVecW.time d + 32) + 6`) and
  `backTime n d β = Gather.time (d n) + ClearDenomsW.time 1 (d n) cb + 40`;
  `Family.time d s R = 7 p + 62 p (R d · d R + 2) + 31` with `p = s d R`;
* `PhaseB.time c n d s β = noutBound n d s (PhaseB.bodyTime c n d s β + 2) + 20` with
  `noutBound n d s = d (s n) (s d)` and `PhaseB.bodyTime c n d s β = Coeff.time n +
  41000 (n + 1)⁴ (outBits + 1)³ + 40`;
* the loops: `Gather.time N = 14 N + 14`, `Select.time N = 9 N + 14`, `Coeff.time N = 11 N + 12`,
  `ChainToArray.time N = 10 N + 8`.

Every named cost is a polynomial with natural coefficients in its arguments, and the size parameters
are polynomials in `n, d, s, N, β` (`coordBits_le`, `elimBits_le`) and `O.c`. The cited bound is
polynomial in the input sizes too: `intMatFamilySize (dichotomyMatrices BV Us) ≤ familySizeBound n d s β`.

## Heights (Level F)

* coordinates: `coordsF_num_den_le` (numerators and denominators at most `2 ^ cb`, from
  `ratSolve_entry_bounds`), `coordBits_le`;
* the integer matrices passed to the oracle: `natAbs_inclInt_le`, `abs_dichotomyMatrices_le`
  (entries at most `famBound n d β = 2 ^ ((d n + 1) cb)`), `intMatFamilySize_dichotomyMatrices_le`;
* the returned projector: `abs_le_one_of_symm_idem` (entries of a symmetric idempotent matrix are at
  most `1` in absolute value), `projector_num_den_le` (from the denominator bound `den` of
  [FSG23, Thm. 3.14]), `ratBits_projector_le` (at most `projBits O.c n d s β` bits);
* the output (the spanning vectors of `W*`): `ratBits_dichotomyF_le` (at most
  `4 (projBits O.c n d s β + β) n + 3` bits).

## Main results

* `DichotomyW.exec`, `DichotomyW.exec_rename`: Lemma 7's computation on the word RAM.
* `PhaseA.exec`, `PhaseB.exec`, `Block.exec`, `Coord.exec`, `Family.exec`, `Gather.exec`,
  `Select.exec`, `Coeff.exec`, `ChainToArray.exec` (with `exec_rename` for the small routines).
* Level F: `basisF_get`, `clearDenoms_inclTab_entry`, `finSigmaFinEquiv_symm_fst_eq_iff`,
  `dichotomyMatrices_eq_inclInt`, `dichotomyMatrices_eq_zero`, `dichotomyF_getElem`, and the heights
  above.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-! ### Level F: uniform flat maps -/

/-- A flat map of `a` lists of length `b` given by `List.ofFn` is the `List.ofFn` of the decoded
function on `Fin (a * b)`. -/
theorem flatMap_finRange_ofFn {α : Type*} {a b : ℕ} (f : Fin a → Fin b → α) :
    (List.finRange a).flatMap (fun l => List.ofFn (f l)) =
      List.ofFn (fun e : Fin (a * b) => f e.divNat e.modNat) := by
  rw [List.ofFn_mul, List.flatMap, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  congr 1
  funext j
  congr 1
  · apply Fin.ext
    simp only [Fin.coe_divNat]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero fun h => by
      have := j.2; omega), Nat.div_eq_of_lt j.2, Nat.zero_add]
  · apply Fin.ext
    simp only [Fin.coe_modNat]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Indexing a uniform flat map. -/
theorem getElem_flatMap_finRange_ofFn {α : Type*} {a b : ℕ} (f : Fin a → Fin b → α) (e : ℕ)
    (he : e < ((List.finRange a).flatMap fun l => List.ofFn (f l)).length) :
    ((List.finRange a).flatMap fun l => List.ofFn (f l))[e] =
      f ⟨e / b, by
        rw [flatMap_finRange_ofFn, List.length_ofFn] at he
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)⟩
        ⟨e % b, Nat.mod_lt _ (by
          rw [flatMap_finRange_ofFn, List.length_ofFn] at he
          rcases Nat.eq_zero_or_pos b with h | h
          · subst h; simp at he
          · exact h)⟩ := by
  simp only [flatMap_finRange_ofFn, List.getElem_ofFn]
  rfl

/-- The length of a uniform flat map. -/
theorem length_flatMap_finRange_ofFn {α : Type*} {a b : ℕ} (f : Fin a → Fin b → α) :
    ((List.finRange a).flatMap fun l => List.ofFn (f l)).length = a * b := by
  rw [flatMap_finRange_ofFn, List.length_ofFn]

/-! ### Level F: the bases `Bᵢ` -/

/-- The elimination state behind `basisF L`: Bareiss–Jordan elimination over all `n` columns of
the cleared row table of `L`. -/
abbrev elimState (L : List (Vec n)) : BareissState :=
  bareissElimCols (clearDenoms (rowTable L)) n

/-- `rationalElim` selects the pivot rows of `elimState`. -/
theorem rationalElim_pivotRows (L : List (Vec n)) :
    (rationalElim (rowTable L)).pivotRows = (elimState L).pivotRows := rfl

/-- The invariant of the elimination behind `basisF`. -/
theorem elimState_inv (L : List (Vec n)) :
    BareissInv (clearDenoms (rowTable L)) n (elimState L) :=
  bareissElimCols_inv (clearDenoms_wellFormed _) le_rfl

/-- The pivot rows are rows of `L`. -/
theorem pivotRows_lt (L : List (Vec n)) {p : ℕ} (hp : p ∈ (elimState L).pivotRows) :
    p < L.length :=
  (elimState_inv L).row_lt p hp

/-- The number of pivot rows is at most `min |L| n`. -/
theorem length_pivotRows_le (L : List (Vec n)) :
    (elimState L).pivotRows.length ≤ min L.length n :=
  bareissInv_pivotRows_length_le (elimState_inv L)

/-- The length of `basisF L` is the number of pivot rows. -/
theorem length_basisF (L : List (Vec n)) :
    (basisF L).length = (elimState L).pivotRows.length := by
  rw [basisF, List.length_ofFn]
  rfl

/-- The vectors of `basisF L` are the vectors of `L` at the pivot rows. -/
theorem basisF_get (L : List (Vec n)) (a : ℕ) (ha : a < (basisF L).length) :
    (basisF L).get ⟨a, ha⟩ =
      L.get ⟨(elimState L).pivotRows[a]'(by rw [length_basisF] at ha; exact ha),
        pivotRows_lt L (List.getElem_mem _)⟩ := by
  funext j
  simp only [basisF, List.get_eq_getElem, List.getElem_ofFn, basisFam]
  exact rowTable_entry L ⟨_, pivotRows_lt L (List.getElem_mem _)⟩ j

/-! ### Level F: the coordinates and the inclusion table -/

/-- The one-row rational table of the entries of the inclusion matrix `Cᵢ` (row-major: index
`l rᵢ + t` holds `Cᵢ l t`). Its cleared table holds the integer inclusion matrix `Dᵢ Cᵢ`. -/
def inclTab (BV : List (Vec n)) (Us : List (List (Vec n))) (i : Fin Us.length) : RatTable :=
  ⟨1, BV.length * blockRank Us i, [inclEntries BV Us i]⟩

variable {BV : List (Vec n)} {Us : List (List (Vec n))}

/-- The number of entries of `Cᵢ`. -/
theorem length_inclEntries (i : Fin Us.length) :
    (inclEntries BV Us i).length = BV.length * blockRank Us i := by
  unfold inclEntries
  exact length_flatMap_finRange_ofFn _

/-- The inclusion table is rectangular. -/
theorem inclTab_wellFormed (i : Fin Us.length) : (inclTab BV Us i).WellFormed := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [inclTab, List.mem_singleton] at hr
  subst hr
  exact length_inclEntries i

/-- The entries of the inclusion table. -/
theorem inclTab_entry (i : Fin Us.length) {e : ℕ} (he : e < BV.length * blockRank Us i) :
    (inclTab BV Us i).entry 0 e =
      inclMat BV Us i ⟨e / blockRank Us i, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact he)⟩
        ⟨e % blockRank Us i, Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos (blockRank Us i) with h | h
          · rw [h, Nat.mul_zero] at he; omega
          · exact h)⟩ := by
  have he' : e < (inclEntries BV Us i).length := by rw [length_inclEntries]; exact he
  simp only [RatTable.entry, inclTab, List.getD_cons_zero]
  rw [List.getD_eq_getElem _ _ he']
  exact getElem_flatMap_finRange_ofFn (fun l t => inclMat BV Us i l t) e he'

/-- The row multiplier of the inclusion table is `Dᵢ`. -/
theorem denProd_inclTab (i : Fin Us.length) :
    denProd (inclTab BV Us i) 0 (inclTab BV Us i).numCols = inclDen BV Us i := by
  rw [← rowDenomProd_normalizedRatRow]
  unfold inclDen
  congr 1
  apply List.ext_getElem
  · simp [normalizedRatRow, inclTab, length_inclEntries]
  · intro e h₁ h₂
    simp only [normalizedRatRow, List.getElem_map, List.getElem_range]
    simp only [RatTable.entry, inclTab, List.getD_cons_zero]
    rw [List.getD_eq_getElem _ _ h₂]

/-- **The cleared inclusion table holds `Dᵢ Cᵢ`.** -/
theorem clearDenoms_inclTab_entry (i : Fin Us.length) (l : Fin BV.length)
    (t : Fin (blockRank Us i)) :
    (clearDenoms (inclTab BV Us i)).entry 0 (l * blockRank Us i + t) = inclInt BV Us i l t := by
  have hlt : (l : ℕ) * blockRank Us i + t < BV.length * blockRank Us i := by
    have h1 := l.2
    have h2 := t.2
    calc (l : ℕ) * blockRank Us i + t < (l + 1) * blockRank Us i := by
          rw [Nat.succ_mul]; omega
      _ ≤ BV.length * blockRank Us i := Nat.mul_le_mul_right _ h1
  rw [clearDenoms_entry _ (by simp [inclTab]) (by simpa [inclTab] using hlt), denProd_inclTab,
    inclTab_entry i hlt]
  have hr : 0 < blockRank Us i := by have := t.2; omega
  have hq : ((l : ℕ) * blockRank Us i + t) / blockRank Us i = l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt t.2, Nat.zero_add]
  have hm : ((l : ℕ) * blockRank Us i + t) % blockRank Us i = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
  have e₁ : (⟨((l : ℕ) * blockRank Us i + t) / blockRank Us i, by rw [hq]; exact l.2⟩ :
      Fin BV.length) = l := Fin.ext hq
  have e₂ : (⟨((l : ℕ) * blockRank Us i + t) % blockRank Us i, by rw [hm]; exact t.2⟩ :
      Fin (blockRank Us i)) = t := Fin.ext hm
  simp only [e₁, e₂, inclInt]
  rfl

/-! ### Level F: offsets of the blocks -/

/-- The offset `offᵢ = Σ_{i' < i} r_{i'}` of block `i` among the `R` coordinates of one copy. -/
def blockOff (Us : List (List (Vec n))) (i : ℕ) : ℕ :=
  ∑ i' ∈ Finset.range i, if h : i' < Us.length then blockRank Us ⟨i', h⟩ else 0

/-- `off₀ = 0`. -/
theorem blockOff_zero : blockOff Us 0 = 0 := by simp [blockOff]

/-- `offᵢ₊₁ = offᵢ + rᵢ`. -/
theorem blockOff_succ {i : ℕ} (h : i < Us.length) :
    blockOff Us (i + 1) = blockOff Us i + blockRank Us ⟨i, h⟩ := by
  rw [blockOff, Finset.sum_range_succ]
  simp only [h, ↓reduceDIte]
  rfl

/-- `offᵢ₊₁ = offᵢ + rᵢ`, for `i : Fin s`. -/
theorem blockOff_succ_fin (i : Fin Us.length) :
    blockOff Us (i + 1) = blockOff Us i + blockRank Us i :=
  blockOff_succ i.2

/-- The offsets are monotone. -/
theorem blockOff_mono {i j : ℕ} (h : i ≤ j) : blockOff Us i ≤ blockOff Us j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => Nat.zero_le _

/-- `off_s = R`. -/
theorem blockOff_length : blockOff Us Us.length = rankSum Us := by
  rw [blockOff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.2, ↓reduceDIte]

/-- The offset is the sum used by `finSigmaFinEquiv`. -/
theorem sum_castLE_eq_blockOff (i : Fin Us.length) :
    ∑ i' : Fin i, blockRank Us (Fin.castLE i.2.le i') = blockOff Us i := by
  rw [blockOff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [lt_trans i'.2 i.2, ↓reduceDIte]
  rfl

/-- `offᵢ + rᵢ ≤ R`. -/
theorem blockOff_add_le (i : Fin Us.length) : blockOff Us i + blockRank Us i ≤ rankSum Us := by
  rw [← blockOff_succ_fin i, ← blockOff_length]
  exact blockOff_mono i.2

/-- `finSigmaFinEquiv` in terms of the offsets. -/
theorem finSigmaFinEquiv_val (i : Fin Us.length) (t : Fin (blockRank Us i)) :
    ((finSigmaFinEquiv (⟨i, t⟩ : (i : Fin Us.length) × Fin (blockRank Us i)) :
      Fin (rankSum Us)) : ℕ) = blockOff Us i + t := by
  rw [finSigmaFinEquiv_apply]
  exact congrArg (· + (t : ℕ)) (sum_castLE_eq_blockOff i)

/-- **Decoding a coordinate of one copy.** The coordinate `x < R` lies in block `i` exactly when
`offᵢ ≤ x < offᵢ + rᵢ`. -/
theorem finSigmaFinEquiv_symm_fst_eq_iff (x : Fin (rankSum Us)) (i : Fin Us.length) :
    (finSigmaFinEquiv.symm x).1 = i ↔
      blockOff Us i ≤ x ∧ (x : ℕ) < blockOff Us i + blockRank Us i := by
  obtain ⟨⟨i', t'⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  rw [Equiv.symm_apply_apply, finSigmaFinEquiv_val]
  dsimp only
  have ht' := t'.2
  constructor
  · rintro rfl
    exact ⟨by omega, by omega⟩
  · rintro ⟨h₁, h₂⟩
    apply Fin.ext
    rcases lt_trichotomy (i' : ℕ) i with h | h | h
    · have := blockOff_succ_fin (Us := Us) i'
      have := blockOff_mono (Us := Us) (show (i' : ℕ) + 1 ≤ i by omega)
      omega
    · exact h
    · have := blockOff_succ_fin (Us := Us) i
      have := blockOff_mono (Us := Us) (show (i : ℕ) + 1 ≤ i' by omega)
      omega

/-- The index inside the block of a decoded coordinate. -/
theorem finSigmaFinEquiv_symm_snd (x : Fin (rankSum Us)) :
    ((finSigmaFinEquiv.symm x).2 : ℕ) = x - blockOff Us (finSigmaFinEquiv.symm x).1 := by
  obtain ⟨⟨i', t'⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  rw [Equiv.symm_apply_apply, finSigmaFinEquiv_val]
  simp

/-! ### Level F: the integer matrices in flat coordinates -/

/-- The block `i = g / (d R)` of the matrix `g`. -/
theorem gBlock_lt (g : Fin (Us.length * (BV.length * rankSum Us))) :
    (g : ℕ) / (BV.length * rankSum Us) < Us.length :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq g.2 (Nat.mul_comm _ _))

/-- `(g mod (d R)) / R = (g / R) mod d`. -/
theorem mod_mul_div_eq (g d R : ℕ) : g % (d * R) / R = g / R % d := by
  rw [Nat.mul_comm]
  exact Nat.mod_mul_right_div_self g R d

/-- `g mod (d R) = ((g / R) mod d) R + g mod R`. -/
theorem mod_mul_decomp (g d R : ℕ) : g % (d * R) = g / R % d * R + g % R := by
  rw [Nat.mul_comm d R, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod g R d]
  have := Nat.div_add_mod (g % (R * d)) R
  rw [Nat.mod_mod_of_dvd _ (Dvd.intro d rfl)] at this ⊢
  linarith [Nat.mul_comm (g % (R * d) / R) R]

/-- The flat index of `inEquiv`: copy `j`, block `i`, basis vector `t`. -/
theorem inEquiv_val (j : Fin BV.length) (i : Fin Us.length) (t : Fin (blockRank Us i)) :
    ((inEquiv BV Us (j, ⟨i, t⟩) : Fin (BV.length * rankSum Us)) : ℕ) =
      j * rankSum Us + (blockOff Us i + t) := by
  simp only [inEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id_eq, finProdFinEquiv_apply_val]
  rw [finSigmaFinEquiv_val]
  ring

/-- The entries of the integer matrices in structured coordinates. -/
theorem dichotomyMatrices_apply (g : Fin (Us.length * (BV.length * rankSum Us)))
    (ρ : Fin (rankSum Us * BV.length)) (κ : Fin (BV.length * rankSum Us)) :
    dichotomyMatrices BV Us g ρ κ =
      blockMatrix BV Us ((genEquiv BV Us).symm g) ((outEquiv BV Us).symm ρ)
        ((inEquiv BV Us).symm κ) := rfl

/-- **The nonzero entries of the integer matrices.** In the matrix `g = (i, j, k)` (with
`i = g / (d R)`, `j = (g / R) mod d`, `k = g mod R`), the entry at row `k d + l` and column
`j R + offᵢ + t` is `Dᵢ Cᵢ l t`. -/
theorem dichotomyMatrices_eq_inclInt (g : Fin (Us.length * (BV.length * rankSum Us)))
    (ρ : Fin (rankSum Us * BV.length)) (κ : Fin (BV.length * rankSum Us))
    (i : Fin Us.length) (l : Fin BV.length) (t : Fin (blockRank Us i))
    (hi : (i : ℕ) = g / (BV.length * rankSum Us))
    (hρ : (ρ : ℕ) = g % rankSum Us * BV.length + l)
    (hκ : (κ : ℕ) = g / rankSum Us % BV.length * rankSum Us + (blockOff Us i + t)) :
    dichotomyMatrices BV Us g ρ κ = inclInt BV Us i l t := by
  have hd : 0 < BV.length := by have := l.2; omega
  have hR : 0 < rankSum Us := by have := blockOff_add_le i; have := t.2; omega
  have hρ' : ρ = (outEquiv BV Us) (⟨g % rankSum Us, Nat.mod_lt _ hR⟩, l) := by
    apply Fin.ext
    simp only [outEquiv, finProdFinEquiv_apply_val]
    rw [hρ]; ring
  have hj : g / rankSum Us % BV.length < BV.length := Nat.mod_lt _ hd
  have hκ' : κ = (inEquiv BV Us) (⟨g / rankSum Us % BV.length, hj⟩, ⟨i, t⟩) := by
    apply Fin.ext
    rw [inEquiv_val, hκ]
  have hg : (genEquiv BV Us).symm g =
      (i, ⟨g / rankSum Us % BV.length, hj⟩, ⟨g % rankSum Us, Nat.mod_lt _ hR⟩) := by
    apply (genEquiv BV Us).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [genEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq, finProdFinEquiv_apply_val]
    rw [hi]
    have h₁ := Nat.div_add_mod (g : ℕ) (BV.length * rankSum Us)
    have h₂ := mod_mul_decomp (g : ℕ) BV.length (rankSum Us)
    linarith
  rw [dichotomyMatrices_apply, hρ', hκ', hg, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [blockMatrix]

/-- **The zero entries of the integer matrices.** Outside the blocks of
`dichotomyMatrices_eq_inclInt` the entries vanish. -/
theorem dichotomyMatrices_eq_zero (g : Fin (Us.length * (BV.length * rankSum Us)))
    (ρ : Fin (rankSum Us * BV.length)) (κ : Fin (BV.length * rankSum Us))
    (h : ¬((ρ : ℕ) / BV.length = g % rankSum Us ∧
      (κ : ℕ) / rankSum Us = g / rankSum Us % BV.length ∧
      blockOff Us (g / (BV.length * rankSum Us)) ≤ κ % rankSum Us ∧
      (κ : ℕ) % rankSum Us < blockOff Us (g / (BV.length * rankSum Us)) +
        blockRank Us ⟨g / (BV.length * rankSum Us), gBlock_lt g⟩)) :
    dichotomyMatrices BV Us g ρ κ = 0 := by
  rw [dichotomyMatrices_apply]
  simp only [blockMatrix, Matrix.of_apply]
  split_ifs with hc
  swap
  · rfl
  exfalso
  obtain ⟨h₁, h₂, h₃⟩ := hc
  apply h
  simp only [outEquiv, inEquiv, genEquiv, Equiv.symm_trans_apply, finProdFinEquiv_symm_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply,
    id_eq] at h₁ h₂ h₃
  have h₁' := congrArg Fin.val h₁
  have h₂' := congrArg Fin.val h₂
  simp only [Fin.coe_divNat, Fin.coe_modNat] at h₁' h₂'
  refine ⟨?_, ?_, ?_⟩
  · rw [h₁', Nat.mod_mul_left_mod]
  · rw [h₂']
    exact mod_mul_div_eq _ _ _
  · have hfst := (finSigmaFinEquiv_symm_fst_eq_iff (Us := Us) _ _).1 h₃
    simp only [Fin.coe_modNat] at hfst
    exact hfst

/-! ### Level F: the output in flat coordinates -/

/-- **The output of `dichotomyF` in flat coordinates.** Entry `e = c (s d) + i d + j` is the block
component `(i, j)` of column `c` of the oracle's answer. -/
theorem dichotomyF_getElem (F : ShrunkSubspaceOracle) (e : ℕ)
    (he : e < (dichotomyF F BV Us).length) :
    (dichotomyF F BV Us)[e] =
      blockVec BV Us (fun r => F.run (dichotomyMatrices BV Us) r
        ⟨e / (Us.length * BV.length), by
          rw [length_dichotomyF] at he
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)⟩)
        ⟨e / BV.length % Us.length, Nat.mod_lt _ (by
          rw [length_dichotomyF] at he
          rcases Nat.eq_zero_or_pos Us.length with h | h
          · rw [h, Nat.zero_mul, Nat.mul_zero] at he; omega
          · exact h)⟩
        ⟨e % BV.length, Nat.mod_lt _ (by
          rw [length_dichotomyF] at he
          rcases Nat.eq_zero_or_pos BV.length with h | h
          · rw [h, Nat.zero_mul] at he; omega
          · exact h)⟩ := by
  have step : ∀ c : Fin (BV.length * rankSum Us),
      ((List.finRange Us.length).flatMap fun i => (List.finRange BV.length).map fun j =>
        blockVec BV Us (fun r => F.run (dichotomyMatrices BV Us) r c) i j) =
      List.ofFn (fun e' : Fin (Us.length * BV.length) =>
        blockVec BV Us (fun r => F.run (dichotomyMatrices BV Us) r c) e'.divNat e'.modNat) := by
    intro c
    simp only [← List.ofFn_eq_map]
    exact flatMap_finRange_ofFn
      (fun i j => blockVec BV Us (fun r => F.run (dichotomyMatrices BV Us) r c) i j)
  have h₁ : dichotomyF F BV Us = List.ofFn (fun e : Fin (BV.length * rankSum Us *
      (Us.length * BV.length)) => blockVec BV Us
        (fun r => F.run (dichotomyMatrices BV Us) r e.divNat) e.modNat.divNat e.modNat.modNat) := by
    unfold dichotomyF
    simp only [step]
    exact flatMap_finRange_ofFn (fun c (e' : Fin (Us.length * BV.length)) =>
      blockVec BV Us (fun r => F.run (dichotomyMatrices BV Us) r c) e'.divNat e'.modNat)
  have hlen := he
  rw [length_dichotomyF] at hlen
  simp only [h₁, List.getElem_ofFn]
  congr 2
  · apply Fin.ext
    simp only [Fin.coe_modNat, Fin.coe_divNat]
    exact mod_mul_div_eq _ _ _
  · apply Fin.ext
    simp only [Fin.coe_modNat]
    exact Nat.mod_mul_left_mod _ _ _

/-- `blockVec` as a linear combination of the basis `Bᵢ`, with the coefficients read from the
column `x` at the flat rows `j R + offᵢ + t`. -/
theorem blockVec_eq (x : Fin (BV.length * rankSum Us) → ℚ) (i : Fin Us.length)
    (j : Fin BV.length) :
    blockVec BV Us x i j =
      ∑ t : Fin (blockRank Us i), x (inEquiv BV Us (j, ⟨i, t⟩)) • (blockBasis Us i).get t := rfl

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-! ### Level F: heights of the intermediate data -/

/-- Digit counts are at most bit lengths (the radix is at least `2`). -/
theorem ratDigits_le_ratBits {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q := by
  have h₁ := digitLen_le_log hw q.num.natAbs
  have h₂ := digitLen_le_log hw q.den
  unfold ratDigits ratBits
  omega

/-- The bit bound `log₂ (stageEntryBound n (d + 1) (2 ^ ((d + 2) β))) + 1` of the coordinates
computed by `ratSolve` on the `n × d` system of a basis with entries of at most `β` bits. -/
def coordBits (n d β : ℕ) : ℕ := Nat.log 2 (stageEntryBound n (d + 1) (2 ^ ((d + 2) * β))) + 1

/-- `S ≤ 2 ^ (log₂ S + 1)`. -/
theorem le_two_pow_log_succ (S : ℕ) : S ≤ 2 ^ (Nat.log 2 S + 1) :=
  (Nat.lt_pow_succ_log_self (by norm_num) S).le

/-- **The coordinates are bounded** (`ratSolve_entry_bounds`): every entry of `coordsF BV u` has
numerator and denominator at most `2 ^ coordBits n d β`, for entries of `BV` and `u` of at most `β`
bits. -/
theorem coordsF_num_den_le {BV : List (Vec n)} {β : ℕ}
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) {u : Vec n} (hu : ∀ j, ratBits (u j) ≤ β)
    (k : Fin BV.length) :
    (coordsF BV u k).num.natAbs ≤ 2 ^ coordBits n BV.length β ∧
      (coordsF BV u k).den ≤ 2 ^ coordBits n BV.length β := by
  have hz : (0 : ℚ).num.natAbs ≤ 2 ^ coordBits n BV.length β ∧
      (0 : ℚ).den ≤ 2 ^ coordBits n BV.length β :=
    ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  have hbA : ∀ (i : Fin (colTable BV).numRows) (j : Fin (colTable BV).numCols),
      ((colTable BV).toMatrix i j).num.natAbs ≤ 2 ^ β ∧
        ((colTable BV).toMatrix i j).den ≤ 2 ^ β := by
    intro i j
    rw [RatTable.toMatrix_apply]
    exact Proj.num_den_le_two_pow (by
      rw [colTable_entry BV i j]
      exact hBV _ (List.get_mem BV j) i)
  have hbr : ∀ i : Fin (colTable BV).numRows,
      ((List.ofFn u).getD i.val 0).num.natAbs ≤ 2 ^ β ∧
        ((List.ofFn u).getD i.val 0).den ≤ 2 ^ β := by
    intro i
    have hi : (i : ℕ) < (List.ofFn u).length := by simp
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    exact Proj.num_den_le_two_pow (hu _)
  unfold coordsF
  rcases hsol : (ratSolve ⟨colTable BV, List.ofFn u⟩).solution with _ | sol
  · simpa using hz
  · simp only [Option.getD_some]
    rcases lt_or_ge (k : ℕ) sol.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]
      obtain ⟨h₁, h₂⟩ := ratSolve_entry_bounds _ hbA hbr sol hsol _ (List.getElem_mem hk)
      exact ⟨h₁.trans (le_two_pow_log_succ _), h₂.trans (le_two_pow_log_succ _)⟩
    · rw [List.getD_eq_default _ _ hk]
      exact hz

/-- The vectors of the bases `Bᵢ` are vectors of the input lists. -/
theorem mem_of_mem_blockBasis {Us : List (List (Vec n))} (i : Fin Us.length) {v : Vec n}
    (hv : v ∈ blockBasis Us i) : v ∈ Us.get i := by
  obtain ⟨a, rfl⟩ := List.get_of_mem hv
  have h : (blockBasis Us i).get a = (Us.get i).get ⟨_, pivotRows_lt _ (List.getElem_mem
      (h := by
        have h2 : (a : ℕ) < (basisF (Us.get i)).length := a.2
        rwa [length_basisF] at h2))⟩ :=
    basisF_get (Us.get i) a.1 a.2
  rw [h]
  exact List.get_mem _ _

/-- The entries of the inclusion table are bounded by `2 ^ coordBits n d β`. -/
theorem inclTab_num_den_le {BV : List (Vec n)} {Us : List (List (Vec n))} {β : ℕ}
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hUs : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (i : Fin Us.length) :
    ∀ (a : Fin (inclTab BV Us i).numRows) (e : Fin (inclTab BV Us i).numCols),
      ((inclTab BV Us i).toMatrix a e).num.natAbs ≤ 2 ^ coordBits n BV.length β ∧
        ((inclTab BV Us i).toMatrix a e).den ≤ 2 ^ coordBits n BV.length β := by
  intro a e
  have ha : (a : ℕ) = 0 := by have := a.2; simp only [inclTab] at this; omega
  rw [RatTable.toMatrix_apply, ha, inclTab_entry i e.2]
  refine coordsF_num_den_le hBV (fun j => hUs _ (List.get_mem Us i) _
    (mem_of_mem_blockBasis i (List.get_mem _ _)) j) _

/-- **The integer inclusion matrices are bounded:** `|Dᵢ Cᵢ l t| ≤ 2 ^ ((d rᵢ + 1) cb)`
(`clearDenoms_abs_le`), `cb = coordBits n d β`. -/
theorem natAbs_inclInt_le {BV : List (Vec n)} {Us : List (List (Vec n))} {β : ℕ}
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hUs : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (i : Fin Us.length) (l : Fin BV.length) (t : Fin (blockRank Us i)) :
    (inclInt BV Us i l t).natAbs ≤
      2 ^ ((BV.length * blockRank Us i + 1) * coordBits n BV.length β) := by
  have hlt : (l : ℕ) * blockRank Us i + t < BV.length * blockRank Us i := by
    have h1 := l.2
    have h2 := t.2
    calc (l : ℕ) * blockRank Us i + t < (l + 1) * blockRank Us i := by
          rw [Nat.succ_mul]; omega
      _ ≤ BV.length * blockRank Us i := Nat.mul_le_mul_right _ h1
  have h := clearDenoms_abs_le (inclTab BV Us i) (inclTab_num_den_le hBV hUs i)
    ⟨0, by simp [inclTab]⟩ ⟨_, hlt⟩
  change |(clearDenoms (inclTab BV Us i)).entry 0 (l * blockRank Us i + t)| ≤ _ at h
  rw [clearDenoms_inclTab_entry] at h
  have h' : ((inclInt BV Us i l t).natAbs : ℤ) ≤
      ((2 ^ ((BV.length * blockRank Us i + 1) * coordBits n BV.length β) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact h
  exact_mod_cast h'

/-- The bound `2 ^ ((d n + 1) cb)` on the entries of the integer matrices passed to the
oracle. -/
def famBound (n d β : ℕ) : ℕ := 2 ^ ((d * n + 1) * coordBits n d β)

/-- `rᵢ ≤ n`. -/
theorem blockRank_le_n {Us : List (List (Vec n))} (i : Fin Us.length) : blockRank Us i ≤ n := by
  have h := length_pivotRows_le (Us.get i)
  have e : blockRank Us i = (elimState (Us.get i)).pivotRows.length := length_basisF _
  rw [e]
  exact h.trans (Nat.min_le_right _ _)

/-- `rᵢ ≤ |Uᵢ|`. -/
theorem blockRank_le_length {Us : List (List (Vec n))} (i : Fin Us.length) :
    blockRank Us i ≤ (Us.get i).length := by
  have h := length_pivotRows_le (Us.get i)
  have e : blockRank Us i = (elimState (Us.get i)).pivotRows.length := length_basisF _
  rw [e]
  exact h.trans (Nat.min_le_left _ _)

/-- `R ≤ s n`. -/
theorem rankSum_le_mul {Us : List (List (Vec n))} : rankSum Us ≤ Us.length * n := by
  calc rankSum Us = ∑ i, blockRank Us i := rfl
    _ ≤ ∑ _i : Fin Us.length, n := Finset.sum_le_sum fun i _ => blockRank_le_n i
    _ = Us.length * n := by simp

/-- **The integer matrices passed to the oracle are bounded** by `famBound n d β`. -/
theorem abs_dichotomyMatrices_le {BV : List (Vec n)} {Us : List (List (Vec n))} {β : ℕ}
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hUs : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (g : Fin (Us.length * (BV.length * rankSum Us))) (ρ : Fin (rankSum Us * BV.length))
    (κ : Fin (BV.length * rankSum Us)) :
    |dichotomyMatrices BV Us g ρ κ| ≤ (famBound n BV.length β : ℤ) := by
  rw [dichotomyMatrices_apply]
  simp only [blockMatrix, Matrix.of_apply]
  split_ifs
  · have h := natAbs_inclInt_le hBV hUs ((inEquiv BV Us).symm κ).2.1
      ((outEquiv BV Us).symm ρ).2 ((inEquiv BV Us).symm κ).2.2
    have hr := blockRank_le_n (Us := Us) ((inEquiv BV Us).symm κ).2.1
    have hmono : 2 ^ ((BV.length * blockRank Us ((inEquiv BV Us).symm κ).2.1 + 1) *
        coordBits n BV.length β) ≤ famBound n BV.length β :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by
        have := Nat.mul_le_mul_left BV.length hr; omega))
    rw [← Int.natCast_natAbs]
    exact_mod_cast h.trans hmono
  · simp

/-- **Entries of an orthogonal projector.** A symmetric idempotent rational matrix has entries of
absolute value at most `1`: `Pᵢᵢ = Σₖ Pᵢₖ² ≥ Pᵢᵢ²` and `Pᵢⱼ² ≤ Pᵢᵢ`. -/
theorem abs_le_one_of_symm_idem {m : ℕ} (P : Matrix (Fin m) (Fin m) ℚ) (hs : P.transpose = P)
    (hi : P * P = P) (i j : Fin m) : |P i j| ≤ 1 := by
  have hsym : ∀ a b, P b a = P a b := fun a b => by
    have := congrFun (congrFun hs a) b
    simpa [Matrix.transpose_apply] using this
  have hdiag : P i i = ∑ k, P i k ^ 2 := by
    have := congrFun (congrFun hi i) i
    rw [Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k i, sq]
  have hle : P i j ^ 2 ≤ P i i := by
    rw [hdiag]
    exact Finset.single_le_sum (f := fun k => P i k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hnn : 0 ≤ P i i := by rw [hdiag]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hii : P i i ^ 2 ≤ P i i := by
    rw [hdiag]
    rw [← hdiag]
    have := Finset.single_le_sum (f := fun k => P i k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
    rw [← hdiag] at this
    exact this
  have h1 : P i i ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have h2 : P i j ^ 2 ≤ 1 := hle.trans h1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (P i j - 1), sq_nonneg (P i j + 1)]

/-- The exponent `c (n + m + 1)⁵ (log₂ ((M + 1)(n + m + 1)) + 1)` of the denominator bound of
[FSG23, Thm. 3.14] (`ShrunkSubspaceOracle.den`). -/
def denExp (c m k M : ℕ) : ℕ := c * (k + m + 1) ^ 5 * (Nat.log 2 ((M + 1) * (k + m + 1)) + 1)

/-- **The heights of the projector** returned by the oracle: numerators and denominators at most
`2 ^ denExp`, from the denominator bound `den` and the projector property (`symm`, `idem`). -/
theorem projector_num_den_le (O : ShrunkSubspaceOracle) {p m k : ℕ}
    (A : Fin p → Matrix (Fin m) (Fin k) ℤ) {M : ℕ} (hM : ∀ g i j, |A g i j| ≤ M) (i j : Fin k) :
    (O.run A i j).num.natAbs ≤ 2 ^ denExp O.c m k M ∧ (O.run A i j).den ≤ 2 ^ denExp O.c m k M := by
  obtain ⟨D, hD0, hDle, hdvd⟩ := O.den A M hM
  have hden : (O.run A i j).den ≤ D := Nat.le_of_dvd hD0 (hdvd i j)
  have habs := abs_le_one_of_symm_idem (O.run A) (O.symm A) (O.idem A) i j
  have hnum : (O.run A i j).num.natAbs ≤ (O.run A i j).den := by
    have h := RatVec.natAbs_num_eq (O.run A i j)
    have h' : (((O.run A i j).num.natAbs : ℕ) : ℚ) ≤ ((O.run A i j).den : ℚ) := by
      rw [h]
      have hd : (0 : ℚ) ≤ (O.run A i j).den := by positivity
      nlinarith
    exact_mod_cast h'
  exact ⟨(hnum.trans hden).trans hDle, hden.trans hDle⟩

/-- `log₂ ((M + 1) Y) ≤ log₂ (M + 1) + Y`. -/
theorem log_mul_le_add (M Y : ℕ) (hY : 0 < Y) :
    Nat.log 2 ((M + 1) * Y) ≤ Nat.log 2 (M + 1) + Y := by
  have h := log_mul_le (M + 1) Y
  have hY' : Nat.log 2 Y < Y := Nat.log_lt_self 2 (by omega)
  omega

/-- The bit bound `2 (c (2 d s n + 1)⁵ ((d n + 1) cb + 2 d s n + 3) + 1)` on the entries of the
projector returned by the oracle on the integer matrices of `dichotomyF`, `cb = coordBits n d β`
(`denExp` at `R ≤ s n`, with `log₂ (famBound + 1) ≤ (d n + 1) cb + 1`). -/
def projBits (c n d s β : ℕ) : ℕ :=
  2 * (c * (2 * d * (s * n) + 1) ^ 5 * ((d * n + 1) * coordBits n d β + 2 * d * (s * n) + 3) + 1)

/-- `denExp` at the integer matrices of `dichotomyF` is within `projBits`. -/
theorem denExp_le_projBits (c n d s β R : ℕ) (hR : R ≤ s * n) :
    2 * (denExp c (R * d) (d * R) (famBound n d β) + 1) ≤ projBits c n d s β := by
  unfold denExp projBits famBound
  have hY : d * R + R * d + 1 ≤ 2 * d * (s * n) + 1 := by
    have := Nat.mul_le_mul_left d hR
    nlinarith
  have hlog : Nat.log 2 (2 ^ ((d * n + 1) * coordBits n d β) + 1) ≤
      (d * n + 1) * coordBits n d β + 1 := by
    have h1 : 2 ^ ((d * n + 1) * coordBits n d β) + 1 ≤
        2 ^ ((d * n + 1) * coordBits n d β + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := (d * n + 1) * coordBits n d β)
      omega
    exact (Nat.log_mono_right h1).trans (Nat.log_pow (by norm_num) _).le
  have hl := log_mul_le_add (2 ^ ((d * n + 1) * coordBits n d β)) (d * R + R * d + 1) (by omega)
  have h5 : (d * R + R * d + 1) ^ 5 ≤ (2 * d * (s * n) + 1) ^ 5 := Nat.pow_le_pow_left hY 5
  have hin : Nat.log 2 ((2 ^ ((d * n + 1) * coordBits n d β) + 1) * (d * R + R * d + 1)) + 1 ≤
      (d * n + 1) * coordBits n d β + 2 * d * (s * n) + 3 := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left c h5) hin
  omega

/-- **The heights of the projector** of `dichotomyF`: every entry has at most `projBits` bits. -/
theorem ratBits_projector_le (O : ShrunkSubspaceOracle) {BV : List (Vec n)}
    {Us : List (List (Vec n))} {β : ℕ}
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hUs : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (i j : Fin (BV.length * rankSum Us)) :
    ratBits (O.run (dichotomyMatrices BV Us) i j) ≤ projBits O.c n BV.length Us.length β := by
  obtain ⟨h₁, h₂⟩ := projector_num_den_le O (dichotomyMatrices BV Us)
    (abs_dichotomyMatrices_le hBV hUs) i j
  have hb := denExp_le_projBits O.c n BV.length Us.length β (rankSum Us) rankSum_le_mul
  have l₁ := Nat.log_mono_right (b := 2) h₁
  have l₂ := Nat.log_mono_right (b := 2) h₂
  rw [Nat.log_pow (by norm_num)] at l₁ l₂
  unfold ratBits
  omega

/-- **The heights of the output** of `dichotomyF` (the spanning vectors of `W*`): every entry has at
most `4 (projBits + β) n + 3` bits. -/
theorem ratBits_dichotomyF_le (O : ShrunkSubspaceOracle) {BV : List (Vec n)}
    {Us : List (List (Vec n))} {β : ℕ}
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hUs : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    {v : Vec n} (hv : v ∈ dichotomyF O BV Us) (a : Fin n) :
    ratBits (v a) ≤ 4 * (projBits O.c n BV.length Us.length β + β) * n + 3 := by
  obtain ⟨c, i, j, rfl⟩ := mem_dichotomyF.1 hv
  rw [blockVec_eq]
  have e : (∑ t : Fin (blockRank Us i), O.run (dichotomyMatrices BV Us)
      (inEquiv BV Us (j, ⟨i, t⟩)) c • (blockBasis Us i).get t) a =
      RatVec.dotPrefix (fun t : Fin (blockRank Us i) =>
        O.run (dichotomyMatrices BV Us) (inEquiv BV Us (j, ⟨i, t⟩)) c)
        (fun t => (blockBasis Us i).get t a) (blockRank Us i) := by
    rw [RatVec.dotPrefix_full, ← LinComb.sum_smul_apply]
  rw [e]
  have h := (RatVec.sizes_dotPrefix (w := 2) (k := blockRank Us i)
    (u := fun t : Fin (blockRank Us i) =>
      O.run (dichotomyMatrices BV Us) (inEquiv BV Us (j, ⟨i, t⟩)) c)
    (v := fun t => (blockBasis Us i).get t a) (j := blockRank Us i) le_rfl le_rfl
    (β := projBits O.c n BV.length Us.length β + β) (ℓ := projBits O.c n BV.length Us.length β + β)
    (fun t => (ratBits_projector_le O hBV hUs _ _).trans (Nat.le_add_right _ _))
    (fun t => ((ratDigits_le_ratBits le_rfl _).trans
      (ratBits_projector_le O hBV hUs _ _)).trans (Nat.le_add_right _ _))
    (fun t => (hUs _ (List.get_mem Us i) _ (mem_of_mem_blockBasis i (List.get_mem _ _)) a).trans
      (Nat.le_add_left _ _))
    (fun t => ((ratDigits_le_ratBits le_rfl _).trans
      (hUs _ (List.get_mem Us i) _ (mem_of_mem_blockBasis i (List.get_mem _ _)) a)).trans
      (Nat.le_add_left _ _))).1
  have hr := blockRank_le_n (Us := Us) i
  have := Nat.mul_le_mul_left (4 * (projBits O.c n BV.length Us.length β + β)) hr
  omega

/-- A polynomial bound on `coordBits` (`size_stageEntryBound_le`). -/
theorem coordBits_le (n d β : ℕ) : coordBits n d β ≤ (d + 2) * ((d + 2) * β + d + 4) + 2 := by
  unfold coordBits
  have hS1 : 1 ≤ stageEntryBound n (d + 1) (2 ^ ((d + 2) * β)) := one_le_stageEntryBound _ _ _
  have h₁ : Nat.log 2 (stageEntryBound n (d + 1) (2 ^ ((d + 2) * β))) <
      (stageEntryBound n (d + 1) (2 ^ ((d + 2) * β))).size :=
    Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self _)
  have h₂ := size_stageEntryBound_le n (d + 1) (2 ^ ((d + 2) * β))
  have hmin : min n (d + 1) ≤ d + 1 := Nat.min_le_right _ _
  have h₃ : (min n (d + 1) + 1).size ≤ d + 2 :=
    (Nat.size_le_size (by omega)).trans (Nat.size_le.2 (Nat.lt_two_pow_self))
  have h₄ : (2 ^ ((d + 2) * β) + 1).size ≤ (d + 2) * β + 2 := by
    apply Nat.size_le.2
    have : 1 ≤ 2 ^ ((d + 2) * β) := Nat.one_le_two_pow
    rw [show (d + 2) * β + 2 = (d + 2) * β + 1 + 1 by ring, pow_succ, pow_succ]
    omega
  have h₅ : (min n (d + 1) + 1) * ((min n (d + 1) + 1).size + (2 ^ ((d + 2) * β) + 1).size) ≤
      (d + 2) * ((d + 2) + ((d + 2) * β + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₆ : (d + 2) * ((d + 2) + ((d + 2) * β + 2)) = (d + 2) * ((d + 2) * β + d + 4) := by ring
  omega

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

/-! ### Loops that write one cell per round -/

/-- **A loop writing one cell per round.** If every round, from a state with the register
invariant `R`, the index `j < N`, and memory equal to `m₀` outside the cells `D, …, D + j - 1`,
writes the value `V j` into the cell `D + j` (and nothing else) within `T` instructions and
increments the index, then the loop writes `V 0, …, V (N - 1)` into `D, …, D + N - 1` within
`N (T + 2) + 2` instructions and leaves the other cells as in `m₀`. -/
theorem prefix_loop {r w N T D : ℕ} {idx lim : Fin r} {body : Code .standard r}
    (R : Data r → Prop) (V : ℕ → ℕ) (m₀ : ℕ → ℕ)
    (hlim : ∀ y, R y → y.regs lim = N)
    (hbody : ∀ y, R y → y.regs idx < N →
      (∀ a, ¬(D ≤ a ∧ a < D + y.regs idx) → y.mem a = m₀ a) →
      ∃ z, ExecWithin w body y z T ∧ R z ∧ z.regs idx = y.regs idx + 1 ∧
        z.mem = Function.update y.mem (D + y.regs idx) (V (y.regs idx)))
    {x : Data r} (hR : R x) (hx0 : x.regs idx = 0) (hxm : x.mem = m₀) :
    ∃ y, ExecWithin w (.loop (.lt idx lim) body) x y (N * (T + 2) + 2) ∧ R y ∧
      y.regs idx = N ∧ (∀ e < N, y.mem (D + e) = V e) ∧
      (∀ a, ¬(D ≤ a ∧ a < D + N) → y.mem a = m₀ a) := by
  obtain ⟨y, hy, ⟨hRy, hpre, hout⟩, hidx⟩ := ExecWithin.loop_count (index := idx) (limit := lim)
    (N := N) (T := T) (body := body) (x := x)
    (fun j y => R y ∧ (∀ e < j, y.mem (D + e) = V e) ∧
      (∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = m₀ a))
    (fun y hy => hlim y hy.1)
    (fun y hy hlt => by
      obtain ⟨hRy, hpre, hout⟩ := hy
      obtain ⟨z, hz, hRz, hzi, hzm⟩ := hbody y hRy hlt hout
      obtain ⟨h1, h2⟩ := prefix_write_step hpre hout hzm
      exact ⟨z, hz, ⟨hRz, h1, h2⟩, hzi⟩)
    (by rw [hx0]; omega) (by rw [hx0]; exact ⟨hR, fun e he => absurd he (by omega),
      fun a _ => by rw [hxm]⟩)
  rw [hx0, Nat.sub_zero] at hy
  exact ⟨y, hy, hRy, hidx, hpre, hout⟩

/-! ### Gathering pointers into a table -/

namespace Gather

/-- The base `P` of the array of vector pointers (preserved). -/
abbrev pp : Fin 16 := 0
/-- The number `N` of cells to write (preserved). -/
abbrev cnt : Fin 16 := 1
/-- The divisor `W` decoding a cell index (preserved). -/
abbrev wd : Fin 16 := 2
/-- The transposition flag: `1` reads vector `e mod W`, coordinate `e / W` (preserved). -/
abbrev tr : Fin 16 := 3
/-- The first header word (preserved). -/
abbrev h1 : Fin 16 := 4
/-- The second header word (preserved). -/
abbrev h2 : Fin 16 := 5
/-- The frontier. -/
abbrev frontier : Fin 16 := 6
/-- The result: the address of the table, the initial frontier. -/
abbrev res : Fin 16 := 7
/-- Constant one. -/
abbrev one : Fin 16 := 8
/-- Constant two. -/
abbrev two : Fin 16 := 9
/-- The cell index. -/
abbrev idx : Fin 16 := 10
/-- The address `f + 2` of the first cell. -/
abbrev dst : Fin 16 := 11
/-- The vector index of the cell. -/
abbrev vi : Fin 16 := 12
/-- The coordinate of the cell. -/
abbrev ci : Fin 16 := 13
/-- Scratch. -/
abbrev t : Fin 16 := 14
/-- Scratch. -/
abbrev s : Fin 16 := 15

/-- One cell: decode the index into a vector index and a coordinate, and copy the pointer to that
entry of that vector. -/
def body : Code .standard 16 := ram[
  if tr = one then [ vi ← idx % wd; ci ← idx / wd ] else [ vi ← idx / wd; ci ← idx % wd ];
  t ← pp + vi; t ← *t; t ← t + one; t ← t + ci; t ← *t; s ← dst + idx; *s ← t;
  idx ← idx + one ]

/-- **Gathering pointers.** Write the header `h1, h2` at the frontier `f`, then the `N` cells
`f + 2 + e`, each a copy of the pointer to the entry `cIdx e` of the vector `vIdx e` of the array
of vector pointers at `P`. -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← h1; t ← res + one; *t ← h2; dst ← res + two;
  t ← dst + cnt; frontier ← t; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The vector index of cell `e`. -/
def vIdx (b W e : ℕ) : ℕ := if b = 1 then e % W else e / W

/-- The coordinate of cell `e`. -/
def cIdx (b W e : ℕ) : ℕ := if b = 1 then e / W else e % W

/-- The pointer written into cell `e`. -/
def val (m : ℕ → ℕ) (P b W e : ℕ) : ℕ := m (m (P + vIdx b W e) + 1 + cIdx b W e)

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := N * 14 + 14

/-- The register invariant of the loop. -/
def RegInv (y₀ : Data 16) (y : Data 16) : Prop :=
  ∀ q : Fin 16, q ≠ vi → q ≠ ci → q ≠ t → q ≠ s → q ≠ idx → y.regs q = y₀.regs q

/-- **One cell.** -/
theorem body_exec {w : ℕ} (y₀ : Data 16) {m₀ : ℕ → ℕ} {P N W b D f : ℕ}
    (hpp : y₀.regs pp = P) (hcnt : y₀.regs cnt = N) (hwd : y₀.regs wd = W)
    (htr : y₀.regs tr = b) (hone : y₀.regs one = 1) (hdst : y₀.regs dst = D) (hfD : f ≤ D)
    (hrd : ∀ e < N, P + vIdx b W e < f ∧ m₀ (P + vIdx b W e) + 1 + cIdx b W e < f)
    (hfit : Fits w (D + N)) (y : Data 16) (hy : RegInv y₀ y) (hlt : y.regs idx < N)
    (hm : ∀ a, ¬(D ≤ a ∧ a < D + y.regs idx) → y.mem a = m₀ a) :
    ∃ z, ExecWithin w body y z 12 ∧ RegInv y₀ z ∧ z.regs idx = y.regs idx + 1 ∧
      z.mem = Function.update y.mem (D + y.regs idx) (val m₀ P b W (y.regs idx)) := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hlt hm ⊢
  have r_pp : y.regs pp = P := by
    rw [hy pp (by decide) (by decide) (by decide) (by decide) (by decide), hpp]
  have r_wd : y.regs wd = W := by
    rw [hy wd (by decide) (by decide) (by decide) (by decide) (by decide), hwd]
  have r_tr : y.regs tr = b := by
    rw [hy tr (by decide) (by decide) (by decide) (by decide) (by decide), htr]
  have r_one : y.regs one = 1 := by
    rw [hy one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_dst : y.regs dst = D := by
    rw [hy dst (by decide) (by decide) (by decide) (by decide) (by decide), hdst]
  obtain ⟨hr₁, hr₂⟩ := hrd e hlt
  have c₁ : y.mem (P + vIdx b W e) = m₀ (P + vIdx b W e) := hm _ (by omega)
  have c₂ : y.mem (m₀ (P + vIdx b W e) + 1 + cIdx b W e) =
      m₀ (m₀ (P + vIdx b W e) + 1 + cIdx b W e) := hm _ (by omega)
  have hf₀ : Fits w f := hfit.of_le (by omega)
  have hf₁ : Fits w (P + vIdx b W e) := hf₀.of_le (by omega)
  have hf₂ : Fits w (m₀ (P + vIdx b W e) + 1) := hf₀.of_le (by omega)
  have hf₃ : Fits w (m₀ (P + vIdx b W e) + 1 + cIdx b W e) := hf₀.of_le (by omega)
  have hf₄ : Fits w (D + e) := hfit.of_le (by omega)
  have hf₅ : Fits w (e + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (e % W) := hfit.of_le (by have := Nat.mod_le e W; omega)
  have hf₇ : Fits w (e / W) := hfit.of_le (by have := Nat.div_le_self e W; omega)
  unfold body
  by_cases hb : b = 1
  · have ev : vIdx b W e = e % W := by simp [vIdx, hb]
    have ec : cIdx b W e = e / W := by simp [cIdx, hb]
    simp only [ev, ec] at c₁ c₂ hf₁ hf₂ hf₃
    have hval : val m₀ P b W e = m₀ (m₀ (P + e % W) + 1 + e / W) := by
      simp only [val, ev, ec]
    wram_exec [r_tr, r_one, hb, he, r_wd, r_pp, c₁, c₂, r_dst]
    refine ⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp, ?_⟩
    · wram_simp; exact hy q h₁ h₂ h₃ h₄ h₅
    · rw [hval]; wram_simp
  · have ev : vIdx b W e = e / W := by simp [vIdx, hb]
    have ec : cIdx b W e = e % W := by simp [cIdx, hb]
    simp only [ev, ec] at c₁ c₂ hf₁ hf₂ hf₃
    have hval : val m₀ P b W e = m₀ (m₀ (P + e / W) + 1 + e % W) := by
      simp only [val, ev, ec]
    wram_exec [r_tr, r_one, hb, he, r_wd, r_pp, c₁, c₂, r_dst]
    refine ⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp, ?_⟩
    · wram_simp; exact hy q h₁ h₂ h₃ h₄ h₅
    · rw [hval]; wram_simp

/-- **Gathering pointers into a table.** For the array of vector pointers at `P`, `N` cells, the
divisor `W`, the flag `b`, the header words `H₁`, `H₂` and the frontier `f`, if every pointer read
lies below `f` and `f + 2 + N` fits a word, the program writes `H₁, H₂` at `f`, `f + 1` and the
pointer `val x.mem P b W e` at `f + 2 + e` for `e < N`, leaves `f` in `res` and the frontier at
`f + 2 + N`, within `time N` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {P N W b H₁ H₂ f : ℕ}
    (hpp : x.regs pp = P) (hcnt : x.regs cnt = N) (hwd : x.regs wd = W) (htr : x.regs tr = b)
    (hh1 : x.regs h1 = H₁) (hh2 : x.regs h2 = H₂) (hf : x.regs frontier = f)
    (hrd : ∀ e < N, P + vIdx b W e < f ∧ x.mem (P + vIdx b W e) + 1 + cIdx b W e < f)
    (hfit : Fits w (f + 2 + N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧ y.regs frontier = f + 2 + N ∧
      y.mem f = H₁ ∧ y.mem (f + 1) = H₂ ∧
      (∀ e < N, y.mem (f + 2 + e) = val x.mem P b W e) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pp = P ∧ y.regs cnt = N ∧ y.regs wd = W ∧ y.regs tr = b := by
  have h1' : Fits w 1 := hfit.of_le (by omega)
  have h2' : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hh1, hh2, hcnt]
  refine WP.name fun y₀ hy₀ => ?_
  have e₁ : y₀.regs pp = P := by subst hy₀; wram_simp [hpp]
  have e₂ : y₀.regs cnt = N := by subst hy₀; wram_simp [hcnt]
  have e₃ : y₀.regs wd = W := by subst hy₀; wram_simp [hwd]
  have e₄ : y₀.regs tr = b := by subst hy₀; wram_simp [htr]
  have e₅ : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e₆ : y₀.regs dst = f + 2 := by subst hy₀; wram_simp [hf]
  have e₇ : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have e₈ : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have e₉ : y₀.regs frontier = f + 2 + N := by subst hy₀; wram_simp [hf, hcnt]
  have c₁ : y₀.mem f = H₁ := by subst hy₀; wram_simp [hf, hh1]
  have c₂ : y₀.mem (f + 1) = H₂ := by subst hy₀; wram_simp [hf, hh2]
  have cm : ∀ a < f, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp
  have hrd' : ∀ e < N, P + vIdx b W e < f ∧ y₀.mem (P + vIdx b W e) + 1 + cIdx b W e < f :=
    fun e he => by rw [cm _ (hrd e he).1]; exact hrd e he
  obtain ⟨y, hrun, hRy, hidx, hpre, hout⟩ := prefix_loop (idx := idx) (lim := cnt) (N := N)
    (T := 12) (D := f + 2) (body := body) (RegInv y₀) (val y₀.mem P b W) y₀.mem
    (fun y hy => by rw [hy cnt (by decide) (by decide) (by decide) (by decide) (by decide), e₂])
    (fun y hy hlt hm => body_exec y₀ (f := f) e₁ e₂ e₃ e₄ e₅ e₆ (by omega) hrd'
      (hfit.of_le (by omega)) y hy hlt hm)
    (fun _ _ _ _ _ _ => rfl) e₇ rfl
  refine WP.of_execWithin hrun ?_
  have hv : ∀ e < N, val y₀.mem P b W e = val x.mem P b W e := by
    intro e he
    simp only [val]
    rw [cm _ (hrd e he).1, cm _ (hrd e he).2]
  refine ⟨by unfold time; omega,
    by rw [hRy res (by decide) (by decide) (by decide) (by decide) (by decide), e₈],
    by rw [hRy frontier (by decide) (by decide) (by decide) (by decide) (by decide), e₉],
    by rw [hout f (by omega), c₁], by rw [hout (f + 1) (by omega), c₂],
    fun e he => by rw [hpre e he, hv e he], fun a ha => by rw [hout a (by omega), cm a ha],
    by rw [hRy pp (by decide) (by decide) (by decide) (by decide) (by decide), e₁],
    by rw [hRy cnt (by decide) (by decide) (by decide) (by decide) (by decide), e₂],
    by rw [hRy wd (by decide) (by decide) (by decide) (by decide) (by decide), e₃],
    by rw [hRy tr (by decide) (by decide) (by decide) (by decide) (by decide), e₄]⟩

/-- **Gathering pointers on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {P N W b H₁ H₂ f : ℕ}
    (hpp : x.regs (g pp) = P) (hcnt : x.regs (g cnt) = N) (hwd : x.regs (g wd) = W)
    (htr : x.regs (g tr) = b) (hh1 : x.regs (g h1) = H₁) (hh2 : x.regs (g h2) = H₂)
    (hf : x.regs (g frontier) = f)
    (hrd : ∀ e < N, P + vIdx b W e < f ∧ x.mem (P + vIdx b W e) + 1 + cIdx b W e < f)
    (hfit : Fits w (f + 2 + N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + 2 + N ∧ y.mem f = H₁ ∧ y.mem (f + 1) = H₂ ∧
      (∀ e < N, y.mem (f + 2 + e) = val x.mem P b W e) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, -, -, -⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpp hcnt hwd htr hh1 hh2 hf hrd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end Gather

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-! ### The tables built by `Gather` -/

section Tables

variable {w : ℕ}

/-- A gathered pointer to an entry of a vector of a pointer array is a pointer to that entry. -/
theorem Gather.val_ratAt {m₀ : ℕ → ℕ} {P A K f : ℕ} {vec : ℕ → Fin K → ℚ}
    (hv : ∀ a < A, VecAt w m₀ (m₀ (P + a)) (vec a) f) {b W e : ℕ}
    (ha : Gather.vIdx b W e < A) (hc : Gather.cIdx b W e < K) :
    RatAt w m₀ (Gather.val m₀ P b W e) (vec (Gather.vIdx b W e) ⟨Gather.cIdx b W e, hc⟩) f :=
  (hv _ ha).2.2 ⟨_, hc⟩

/-- The reads of `Gather` lie below `f` for a pointer array of vectors below `f`. -/
theorem Gather.rd_of_vecAt {m₀ : ℕ → ℕ} {P A K f : ℕ} {vec : ℕ → Fin K → ℚ}
    (hP : P + A ≤ f) (hv : ∀ a < A, VecAt w m₀ (m₀ (P + a)) (vec a) f) {b W e : ℕ}
    (ha : Gather.vIdx b W e < A) (hc : Gather.cIdx b W e < K) :
    P + Gather.vIdx b W e < f ∧ m₀ (P + Gather.vIdx b W e) + 1 + Gather.cIdx b W e < f := by
  have := (hv _ ha).1
  exact ⟨by omega, by omega⟩

/-- Row-major decoding without transposition. -/
theorem Gather.idx_rows {W e i j : ℕ} (he : e = i * W + j) (hj : j < W) :
    Gather.vIdx 0 W e = i ∧ Gather.cIdx 0 W e = j := by
  have hW : 0 < W := by omega
  subst he
  simp only [Gather.vIdx, Gather.cIdx, zero_ne_one, ↓reduceIte]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- Row-major decoding with transposition. -/
theorem Gather.idx_cols {W e i j : ℕ} (he : e = i * W + j) (hj : j < W) :
    Gather.vIdx 1 W e = j ∧ Gather.cIdx 1 W e = i := by
  have hW : 0 < W := by omega
  subst he
  simp only [Gather.vIdx, Gather.cIdx, ↓reduceIte]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj, Nat.zero_add]

/-- **The row table of a list of vectors.** The cells written by `Gather` (no transposition,
`W = n`) on the vector pointers of `L` form the rational table `rowTable L`. -/
theorem rowTable_at {m₀ m : ℕ → ℕ} {pL f p F : ℕ} {L : List (Vec n)}
    (hL : VecListAt w m₀ pL L.get f) (hm : ∀ a < f, m a = m₀ a) (hfF : f ≤ F)
    (hpF : p + 2 + L.length * n ≤ F) (h0 : m p = L.length) (h1 : m (p + 1) = n)
    (hcells : ∀ e < L.length * n, m (p + 2 + e) = Gather.val m₀ (pL + 2) 0 n e) :
    RatTableAt w m p (rowTable L) F := by
  refine ⟨⟨by simp, fun r hr => ?_⟩, hpF, h0, h1, fun i hi j hj => ?_⟩
  · simp only [List.mem_map] at hr
    obtain ⟨v, -, rfl⟩ := hr
    simp
  · change i < L.length at hi
    change j < n at hj
    have hidx : i * n + j < L.length * n := by
      calc i * n + j < (i + 1) * n := by rw [Nat.succ_mul]; omega
        _ ≤ L.length * n := Nat.mul_le_mul_right _ hi
    change RatAt w m (m (p + 2 + (i * n + j))) ((rowTable L).entry i j) F
    rw [hcells _ hidx]
    obtain ⟨hv, hc⟩ := Gather.idx_rows (W := n) (e := i * n + j) rfl hj
    have hr := Gather.val_ratAt (w := w) (m₀ := m₀) (P := pL + 2) (A := L.length) (K := n)
      (vec := fun a => if h : a < L.length then L.get ⟨a, h⟩ else 0) (fun a ha => by
        simp only [ha, ↓reduceDIte]
        exact hL.2.2.2 ⟨a, ha⟩) (b := 0) (W := n) (e := i * n + j) (by rw [hv]; exact hi)
      (by rw [hc]; exact hj)
    have e₁ : (rowTable L).entry i j = L.get ⟨i, hi⟩ ⟨j, hj⟩ := rowTable_entry L ⟨i, hi⟩ ⟨j, hj⟩
    simp only [hv, hc, hi, ↓reduceDIte] at hr
    rw [e₁]
    exact (hr.mono_mem fun a ha => hm a ha).mono hfF

/-- The reads of `Gather` for the row table of `L`. -/
theorem rowTable_rd {m₀ : ℕ → ℕ} {pL f : ℕ} {L : List (Vec n)}
    (hL : VecListAt w m₀ pL L.get f) :
    ∀ e < L.length * n, pL + 2 + Gather.vIdx 0 n e < f ∧
      m₀ (pL + 2 + Gather.vIdx 0 n e) + 1 + Gather.cIdx 0 n e < f := by
  intro e he
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at he
    · exact h
  obtain ⟨hv, hc⟩ := Gather.idx_rows (W := n) (e := e) (i := e / n) (j := e % n)
    (by rw [Nat.mul_comm]; exact (Nat.div_add_mod e n).symm) (Nat.mod_lt _ hn)
  have hi : e / n < L.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  refine Gather.rd_of_vecAt (A := L.length) (K := n)
    (vec := fun a => if h : a < L.length then L.get ⟨a, h⟩ else 0) (by have := hL.1; omega)
    (fun a ha => by simp only [ha, ↓reduceDIte]; exact hL.2.2.2 ⟨a, ha⟩)
    (by rw [hv]; exact hi) (by rw [hc]; exact Nat.mod_lt _ hn)

/-- **The column table of a basis.** The cells written by `Gather` (transposition, `W = d`) on
the vector pointers of `BV` form the rational table `colTable BV`. -/
theorem colTable_at {m₀ m : ℕ → ℕ} {pB f p F : ℕ} {BV : List (Vec n)}
    (hB : VecListAt w m₀ pB BV.get f) (hm : ∀ a < f, m a = m₀ a) (hfF : f ≤ F)
    (hpF : p + 2 + n * BV.length ≤ F) (h0 : m p = n) (h1 : m (p + 1) = BV.length)
    (hcells : ∀ e < n * BV.length, m (p + 2 + e) = Gather.val m₀ (pB + 2) 1 BV.length e) :
    RatTableAt w m p (colTable BV) F := by
  refine ⟨⟨by simp, fun r hr => ?_⟩, hpF, h0, h1, fun i hi j hj => ?_⟩
  · simp only [List.mem_ofFn] at hr
    obtain ⟨a, rfl⟩ := hr
    simp
  · change i < n at hi
    change j < BV.length at hj
    have hidx : i * BV.length + j < n * BV.length := by
      calc i * BV.length + j < (i + 1) * BV.length := by rw [Nat.succ_mul]; omega
        _ ≤ n * BV.length := Nat.mul_le_mul_right _ hi
    change RatAt w m (m (p + 2 + (i * BV.length + j))) ((colTable BV).entry i j) F
    rw [hcells _ hidx]
    obtain ⟨hv, hc⟩ := Gather.idx_cols (W := BV.length) (e := i * BV.length + j) rfl hj
    have hr := Gather.val_ratAt (w := w) (m₀ := m₀) (P := pB + 2) (A := BV.length) (K := n)
      (vec := fun a => if h : a < BV.length then BV.get ⟨a, h⟩ else 0) (fun a ha => by
        simp only [ha, ↓reduceDIte]
        exact hB.2.2.2 ⟨a, ha⟩) (b := 1) (W := BV.length) (e := i * BV.length + j)
      (by rw [hv]; exact hj) (by rw [hc]; exact hi)
    have e₁ : (colTable BV).entry i j = BV.get ⟨j, hj⟩ ⟨i, hi⟩ :=
      colTable_entry BV ⟨i, hi⟩ ⟨j, hj⟩
    simp only [hv, hc, hj, ↓reduceDIte] at hr
    rw [e₁]
    exact (hr.mono_mem fun a ha => hm a ha).mono hfF

/-- The reads of `Gather` for the column table of `BV`. -/
theorem colTable_rd {m₀ : ℕ → ℕ} {pB f : ℕ} {BV : List (Vec n)}
    (hB : VecListAt w m₀ pB BV.get f) :
    ∀ e < n * BV.length, pB + 2 + Gather.vIdx 1 BV.length e < f ∧
      m₀ (pB + 2 + Gather.vIdx 1 BV.length e) + 1 + Gather.cIdx 1 BV.length e < f := by
  intro e he
  have hd : 0 < BV.length := by
    rcases Nat.eq_zero_or_pos BV.length with h | h
    · rw [h] at he; simp at he
    · exact h
  obtain ⟨hv, hc⟩ := Gather.idx_cols (W := BV.length) (e := e) (i := e / BV.length)
    (j := e % BV.length) (by rw [Nat.mul_comm]; exact (Nat.div_add_mod e BV.length).symm)
    (Nat.mod_lt _ hd)
  have hi : e / BV.length < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  refine Gather.rd_of_vecAt (A := BV.length) (K := n)
    (vec := fun a => if h : a < BV.length then BV.get ⟨a, h⟩ else 0) (by have := hB.1; omega)
    (fun a ha => by simp only [ha, ↓reduceDIte]; exact hB.2.2.2 ⟨a, ha⟩)
    (by rw [hv]; exact Nat.mod_lt _ hd) (by rw [hc]; exact hi)

/-- **The inclusion table.** The cells written by `Gather` (transposition, `W = rᵢ`) on an array
of `rᵢ` pointers to the coordinate vectors `coordsF BV Bᵢ[t]` form the one-row rational table
`inclTab BV Us i`, under the header `1, d rᵢ`. -/
theorem inclTab_at {BV : List (Vec n)} {Us : List (List (Vec n))} (i : Fin Us.length)
    {m₀ m : ℕ → ℕ} {CA f p F : ℕ}
    (hCA : ∀ t < blockRank Us i, VecAt w m₀ (m₀ (CA + t))
      (coordsF BV (if h : t < blockRank Us i then (blockBasis Us i).get ⟨t, h⟩ else 0)) f)
    (hm : ∀ a < f, m a = m₀ a) (hfF : f ≤ F)
    (hpF : p + 2 + BV.length * blockRank Us i ≤ F) (h0 : m p = 1)
    (h1 : m (p + 1) = BV.length * blockRank Us i)
    (hcells : ∀ e < BV.length * blockRank Us i,
      m (p + 2 + e) = Gather.val m₀ CA 1 (blockRank Us i) e) :
    RatTableAt w m p (inclTab BV Us i) F := by
  refine ⟨inclTab_wellFormed i, by simpa [inclTab] using hpF, h0, h1, fun a ha e he => ?_⟩
  change a < 1 at ha
  change e < BV.length * blockRank Us i at he
  have ha0 : a = 0 := by omega
  subst ha0
  change RatAt w m (m (p + 2 + (0 * (BV.length * blockRank Us i) + e))) _ F
  rw [Nat.zero_mul, Nat.zero_add, hcells _ he, inclTab_entry i he]
  have hr0 : 0 < blockRank Us i := by
    rcases Nat.eq_zero_or_pos (blockRank Us i) with h | h
    · rw [h, Nat.mul_zero] at he; omega
    · exact h
  obtain ⟨hv, hc⟩ := Gather.idx_cols (W := blockRank Us i) (e := e) (i := e / blockRank Us i)
    (j := e % blockRank Us i) (by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm)
    (Nat.mod_lt _ hr0)
  have hl : e / blockRank Us i < BV.length :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hr := Gather.val_ratAt (w := w) (m₀ := m₀) (P := CA) (A := blockRank Us i)
    (K := BV.length) (vec := fun t => coordsF BV
      (if h : t < blockRank Us i then (blockBasis Us i).get ⟨t, h⟩ else 0)) hCA
    (b := 1) (W := blockRank Us i) (e := e) (by rw [hv]; exact Nat.mod_lt _ hr0)
    (by rw [hc]; exact hl)
  simp only [hv, hc, Nat.mod_lt _ hr0, ↓reduceDIte] at hr
  exact (hr.mono_mem fun a ha => hm a ha).mono hfF

/-- The reads of `Gather` for the inclusion table. -/
theorem inclTab_rd {K : ℕ} {m₀ : ℕ → ℕ} {CA f r d : ℕ} {vec : ℕ → Fin K → ℚ}
    (hCAf : CA + r ≤ f) (hCA : ∀ t < r, VecAt w m₀ (m₀ (CA + t)) (vec t) f) (hd : d ≤ K) :
    ∀ e < d * r, CA + Gather.vIdx 1 r e < f ∧
      m₀ (CA + Gather.vIdx 1 r e) + 1 + Gather.cIdx 1 r e < f := by
  intro e he
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, Nat.mul_zero] at he; omega
    · exact h
  obtain ⟨hv, hc⟩ := Gather.idx_cols (W := r) (e := e) (i := e / r) (j := e % r)
    (by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm) (Nat.mod_lt _ hr0)
  have hl : e / r < d := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  exact Gather.rd_of_vecAt hCAf hCA (by rw [hv]; exact Nat.mod_lt _ hr0) (by rw [hc]; omega)

end Tables

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-! ### Selecting the vectors at the pivot rows -/

namespace Select

/-- The base `P` of the array of vector pointers (preserved). -/
abbrev pp : Fin 12 := 0
/-- The word array of row indices (preserved). -/
abbrev prow : Fin 12 := 1
/-- The number `r` of indices (preserved). -/
abbrev cnt : Fin 12 := 2
/-- The length `n` of the vectors, the second header word (preserved). -/
abbrev hn : Fin 12 := 3
/-- The frontier. -/
abbrev frontier : Fin 12 := 4
/-- The result: the address of the list, the initial frontier. -/
abbrev res : Fin 12 := 5
/-- Constant one. -/
abbrev one : Fin 12 := 6
/-- Constant two. -/
abbrev two : Fin 12 := 7
/-- The index. -/
abbrev idx : Fin 12 := 8
/-- The address `f + 2` of the first pointer cell. -/
abbrev dst : Fin 12 := 9
/-- Scratch. -/
abbrev t : Fin 12 := 10
/-- Scratch. -/
abbrev s : Fin 12 := 11

/-- One pointer: the vector pointer at the next row index. -/
def body : Code .standard 12 := ram[
  t ← prow + idx; t ← *t; t ← pp + t; t ← *t; s ← dst + idx; *s ← t; idx ← idx + one ]

/-- **The vectors at the given rows**, as a list of vectors (`VecListAt`) at the frontier: the
header `r, n`, then for each index `a < r` the pointer at `P + prow[a]`. -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← cnt; t ← res + one; *t ← hn; dst ← res + two;
  t ← dst + cnt; frontier ← t; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The pointer written into cell `e`. -/
def val (m : ℕ → ℕ) (P Q e : ℕ) : ℕ := m (P + m (Q + e))

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := N * 9 + 14

/-- The register invariant of the loop. -/
def RegInv (y₀ y : Data 12) : Prop :=
  ∀ q : Fin 12, q ≠ t → q ≠ s → q ≠ idx → y.regs q = y₀.regs q

/-- **One pointer of `Select`.** -/
theorem body_exec {w : ℕ} (y₀ : Data 12) {m₀ : ℕ → ℕ} {P Q N D f : ℕ}
    (hpp : y₀.regs pp = P) (hprow : y₀.regs prow = Q) (hone : y₀.regs one = 1)
    (hdst : y₀.regs dst = D) (hfD : f ≤ D) (hrd : ∀ e < N, Q + e < f ∧ P + m₀ (Q + e) < f)
    (hfit : Fits w (D + N)) (y : Data 12) (hy : RegInv y₀ y) (hlt : y.regs idx < N)
    (hm : ∀ a, ¬(D ≤ a ∧ a < D + y.regs idx) → y.mem a = m₀ a) :
    ∃ z, ExecWithin w body y z 7 ∧ RegInv y₀ z ∧ z.regs idx = y.regs idx + 1 ∧
      z.mem = Function.update y.mem (D + y.regs idx) (val m₀ P Q (y.regs idx)) := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hlt hm ⊢
  have r_pp : y.regs pp = P := by rw [hy pp (by decide) (by decide) (by decide), hpp]
  have r_prow : y.regs prow = Q := by rw [hy prow (by decide) (by decide) (by decide), hprow]
  have r_one : y.regs one = 1 := by rw [hy one (by decide) (by decide) (by decide), hone]
  have r_dst : y.regs dst = D := by rw [hy dst (by decide) (by decide) (by decide), hdst]
  obtain ⟨hr₁, hr₂⟩ := hrd e hlt
  have c₁ : y.mem (Q + e) = m₀ (Q + e) := hm _ (by omega)
  have c₂ : y.mem (P + m₀ (Q + e)) = m₀ (P + m₀ (Q + e)) := hm _ (by omega)
  have hf₀ : Fits w f := hfit.of_le (by omega)
  have hf₁ : Fits w (Q + e) := hf₀.of_le (by omega)
  have hf₂ : Fits w (P + m₀ (Q + e)) := hf₀.of_le (by omega)
  have hf₄ : Fits w (D + e) := hfit.of_le (by omega)
  have hf₅ : Fits w (e + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_prow, he, c₁, r_pp, c₂, r_dst, r_one]
  refine ⟨fun q h₁ h₂ h₃ => ?_, by wram_simp, by simp only [val]; wram_simp⟩
  wram_simp
  exact hy q h₁ h₂ h₃

/-- **Selecting vectors.** For the array of vector pointers at `P`, the word array of `N` indices
at `Q`, the header word `H` and the frontier `f`, if every read lies below `f` and `f + 2 + N` fits
a word, the program writes `N, H` at `f`, `f + 1` and `val x.mem P Q e` at `f + 2 + e`, leaves `f`
in `res` and the frontier at `f + 2 + N`, within `time N` instructions. Memory below `f` is
unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {P Q N H f : ℕ}
    (hpp : x.regs pp = P) (hprow : x.regs prow = Q) (hcnt : x.regs cnt = N)
    (hhn : x.regs hn = H) (hf : x.regs frontier = f)
    (hrd : ∀ e < N, Q + e < f ∧ P + x.mem (Q + e) < f) (hfit : Fits w (f + 2 + N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧ y.regs frontier = f + 2 + N ∧
      y.mem f = N ∧ y.mem (f + 1) = H ∧ (∀ e < N, y.mem (f + 2 + e) = val x.mem P Q e) ∧
      (∀ a < f, y.mem a = x.mem a) := by
  have h1' : Fits w 1 := hfit.of_le (by omega)
  have h2' : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hcnt, hhn]
  refine WP.name fun y₀ hy₀ => ?_
  have e₁ : y₀.regs pp = P := by subst hy₀; wram_simp [hpp]
  have e₂ : y₀.regs prow = Q := by subst hy₀; wram_simp [hprow]
  have e₃ : y₀.regs cnt = N := by subst hy₀; wram_simp [hcnt]
  have e₅ : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e₆ : y₀.regs dst = f + 2 := by subst hy₀; wram_simp [hf]
  have e₇ : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have e₈ : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have e₉ : y₀.regs frontier = f + 2 + N := by subst hy₀; wram_simp [hf, hcnt]
  have c₁ : y₀.mem f = N := by subst hy₀; wram_simp [hf, hcnt]
  have c₂ : y₀.mem (f + 1) = H := by subst hy₀; wram_simp [hf, hhn]
  have cm : ∀ a < f, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp
  have hrd' : ∀ e < N, Q + e < f ∧ P + y₀.mem (Q + e) < f :=
    fun e he => by rw [cm _ (hrd e he).1]; exact hrd e he
  obtain ⟨y, hrun, hRy, -, hpre, hout⟩ := prefix_loop (idx := idx) (lim := cnt) (N := N)
    (T := 7) (D := f + 2) (body := body) (RegInv y₀) (val y₀.mem P Q) y₀.mem
    (fun y hy => by rw [hy cnt (by decide) (by decide) (by decide), e₃])
    (fun y hy hlt hm => body_exec y₀ (f := f) e₁ e₂ e₅ e₆ (by omega) hrd'
      (hfit.of_le (by omega)) y hy hlt hm)
    (fun _ _ _ _ => rfl) e₇ rfl
  refine WP.of_execWithin hrun ?_
  have hv : ∀ e < N, val y₀.mem P Q e = val x.mem P Q e := by
    intro e he
    simp only [val]
    rw [cm _ (hrd e he).1, cm _ (hrd e he).2]
  refine ⟨by unfold time; omega, by rw [hRy res (by decide) (by decide) (by decide), e₈],
    by rw [hRy frontier (by decide) (by decide) (by decide), e₉],
    by rw [hout f (by omega), c₁], by rw [hout (f + 1) (by omega), c₂],
    fun e he => by rw [hpre e he, hv e he], fun a ha => by rw [hout a (by omega), cm a ha]⟩

/-- **Selecting vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r)
    {P Q N H f : ℕ} (hpp : x.regs (g pp) = P) (hprow : x.regs (g prow) = Q)
    (hcnt : x.regs (g cnt) = N) (hhn : x.regs (g hn) = H) (hf : x.regs (g frontier) = f)
    (hrd : ∀ e < N, Q + e < f ∧ P + x.mem (Q + e) < f) (hfit : Fits w (f + 2 + N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + 2 + N ∧ y.mem f = N ∧ y.mem (f + 1) = H ∧
      (∀ e < N, y.mem (f + 2 + e) = val x.mem P Q e) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpp hprow hcnt hhn hf hrd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end Select

/-- **The basis `basisF L` as a list of vectors.** The cells written by `Select` on the vector
pointers of `L` and the pivot rows of `elimState L` form the list `basisF L` (`VecListAt`). -/
theorem basisF_at {w : ℕ} {m₀ m : ℕ → ℕ} {pL q f p F : ℕ} {L : List (Vec n)}
    (hL : VecListAt w m₀ pL L.get f) (hq : WordsAt m₀ q (elimState L).pivotRows f)
    (hm : ∀ a < f, m a = m₀ a) (hfF : f ≤ F) (hpF : p + 2 + (elimState L).pivotRows.length ≤ F)
    (h0 : m p = (elimState L).pivotRows.length) (h1 : m (p + 1) = n)
    (hcells : ∀ e < (elimState L).pivotRows.length, m (p + 2 + e) = Select.val m₀ (pL + 2) q e) :
    VecListAt w m p (basisF L).get F := by
  have hlen := length_basisF L
  refine ⟨by omega, by rw [h0, hlen], h1, fun a => ?_⟩
  have ha : (a : ℕ) < (elimState L).pivotRows.length := by have := a.2; omega
  rw [hcells _ ha]
  have hrow : (elimState L).pivotRows[(a : ℕ)] < L.length :=
    pivotRows_lt L (List.getElem_mem _)
  have hqa : m₀ (q + a) = (elimState L).pivotRows[(a : ℕ)] := by
    rw [hq.2 _ ha, List.getD_eq_getElem _ _ ha]
  have hv : VecAt w m (m₀ (pL + 2 + (elimState L).pivotRows[(a : ℕ)]))
      (L.get ⟨(elimState L).pivotRows[(a : ℕ)], hrow⟩) f :=
    (hL.2.2.2 ⟨_, hrow⟩).mono_mem (m' := m) (fun b hb => hm b hb)
  have hb : (basisF L).get a = L.get ⟨(elimState L).pivotRows[(a : ℕ)], hrow⟩ :=
    basisF_get L a a.2
  simp only [Select.val, hqa]
  rw [hb]
  exact VecAt.mono hv hfF

/-- The reads of `Select` for the pivot rows of `L`. -/
theorem basisF_rd {w : ℕ} {m₀ : ℕ → ℕ} {pL q f : ℕ} {L : List (Vec n)}
    (hL : VecListAt w m₀ pL L.get f) (hq : WordsAt m₀ q (elimState L).pivotRows f) :
    ∀ e < (elimState L).pivotRows.length, q + e < f ∧ pL + 2 + m₀ (q + e) < f := by
  intro e he
  have hrow : (elimState L).pivotRows[e] < L.length := pivotRows_lt L (List.getElem_mem _)
  rw [hq.2 _ he, List.getD_eq_getElem _ _ he]
  have := hq.1
  have := hL.1
  exact ⟨by omega, by omega⟩

/-! ### Coefficient vectors read from a matrix column -/

namespace Coeff

/-- The address of the matrix (preserved). -/
abbrev pm : Fin 13 := 0
/-- The first row `B` (preserved). -/
abbrev base : Fin 13 := 1
/-- The number of columns of the matrix (preserved). -/
abbrev nc : Fin 13 := 2
/-- The column `C` (preserved). -/
abbrev col : Fin 13 := 3
/-- The number `r` of coefficients (preserved). -/
abbrev cnt : Fin 13 := 4
/-- The frontier. -/
abbrev frontier : Fin 13 := 5
/-- The result: the address of the vector, the initial frontier. -/
abbrev res : Fin 13 := 6
/-- Constant one. -/
abbrev one : Fin 13 := 7
/-- Constant two. -/
abbrev two : Fin 13 := 8
/-- The index. -/
abbrev idx : Fin 13 := 9
/-- The address `f + 1` of the first pointer cell. -/
abbrev dst : Fin 13 := 10
/-- Scratch. -/
abbrev t : Fin 13 := 11
/-- Scratch. -/
abbrev s : Fin 13 := 12

/-- One coefficient: the pointer to the entry `(B + e, C)` of the matrix. -/
def body : Code .standard 13 := ram[
  t ← base + idx; t ← t * nc; t ← t + col; t ← t + two; t ← pm + t; t ← *t; s ← dst + idx;
  *s ← t; idx ← idx + one ]

/-- **A column segment of a matrix as a vector**: the length `r` at the frontier, then the
pointers to the entries `(B + e, C)`, `e < r`. -/
def program : Code .standard 13 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← cnt; dst ← res + one; t ← dst + cnt;
  frontier ← t; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The pointer written into cell `e`. -/
def val (m : ℕ → ℕ) (MP B NC C e : ℕ) : ℕ := m (MP + ((B + e) * NC + C + 2))

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := N * 11 + 12

/-- The register invariant of the loop. -/
def RegInv (y₀ y : Data 13) : Prop :=
  ∀ q : Fin 13, q ≠ t → q ≠ s → q ≠ idx → y.regs q = y₀.regs q

/-- **One coefficient of `Coeff`.** -/
theorem body_exec {w : ℕ} (y₀ : Data 13) {m₀ : ℕ → ℕ} {MP B NC C N D f : ℕ}
    (hpm : y₀.regs pm = MP) (hbase : y₀.regs base = B) (hnc : y₀.regs nc = NC)
    (hcol : y₀.regs col = C) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hdst : y₀.regs dst = D) (hfD : f ≤ D)
    (hrd : ∀ e < N, B + e < f ∧ MP + ((B + e) * NC + C + 2) < f)
    (hfit : Fits w (D + N)) (y : Data 13) (hy : RegInv y₀ y) (hlt : y.regs idx < N)
    (hm : ∀ a, ¬(D ≤ a ∧ a < D + y.regs idx) → y.mem a = m₀ a) :
    ∃ z, ExecWithin w body y z 9 ∧ RegInv y₀ z ∧ z.regs idx = y.regs idx + 1 ∧
      z.mem = Function.update y.mem (D + y.regs idx) (val m₀ MP B NC C (y.regs idx)) := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hlt hm ⊢
  have r_pm : y.regs pm = MP := by rw [hy pm (by decide) (by decide) (by decide), hpm]
  have r_base : y.regs base = B := by rw [hy base (by decide) (by decide) (by decide), hbase]
  have r_nc : y.regs nc = NC := by rw [hy nc (by decide) (by decide) (by decide), hnc]
  have r_col : y.regs col = C := by rw [hy col (by decide) (by decide) (by decide), hcol]
  have r_one : y.regs one = 1 := by rw [hy one (by decide) (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [hy two (by decide) (by decide) (by decide), htwo]
  have r_dst : y.regs dst = D := by rw [hy dst (by decide) (by decide) (by decide), hdst]
  obtain ⟨hr₀, hr⟩ := hrd e hlt
  have c₁ : y.mem (MP + ((B + e) * NC + C + 2)) = m₀ (MP + ((B + e) * NC + C + 2)) :=
    hm _ (by omega)
  have hf₀ : Fits w f := hfit.of_le (by omega)
  have hf₁ : Fits w (B + e) := hf₀.of_le (by omega)
  have hf₂ : Fits w ((B + e) * NC) := hf₀.of_le (by omega)
  have hf₃ : Fits w ((B + e) * NC + C) := hf₀.of_le (by omega)
  have hf₄ : Fits w ((B + e) * NC + C + 2) := hf₀.of_le (by omega)
  have hf₅ : Fits w (MP + ((B + e) * NC + C + 2)) := hf₀.of_le (by omega)
  have hf₆ : Fits w (D + e) := hfit.of_le (by omega)
  have hf₇ : Fits w (e + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_base, he, r_nc, r_col, r_two, r_pm, c₁, r_dst, r_one]
  refine ⟨fun q h₁ h₂ h₃ => ?_, by wram_simp, by simp only [val]; wram_simp⟩
  wram_simp
  exact hy q h₁ h₂ h₃

/-- **A column segment as a vector.** For the matrix address `MP`, the first row `B`, the number
of columns `NC`, the column `C`, `N` coefficients and the frontier `f`, if every read lies below `f`
and `f + 1 + N` fits a word, the program writes `N` at `f` and `val x.mem MP B NC C e` at
`f + 1 + e`, leaves `f` in `res` and the frontier at `f + 1 + N`, within `time N` instructions.
Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 13) {MP B NC C N f : ℕ}
    (hpm : x.regs pm = MP) (hbase : x.regs base = B) (hnc : x.regs nc = NC)
    (hcol : x.regs col = C) (hcnt : x.regs cnt = N) (hf : x.regs frontier = f)
    (hrd : ∀ e < N, B + e < f ∧ MP + ((B + e) * NC + C + 2) < f) (hfit : Fits w (f + 1 + N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧ y.regs frontier = f + 1 + N ∧
      y.mem f = N ∧ (∀ e < N, y.mem (f + 1 + e) = val x.mem MP B NC C e) ∧
      (∀ a < f, y.mem a = x.mem a) := by
  have h1' : Fits w 1 := hfit.of_le (by omega)
  have h2' : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hcnt]
  refine WP.name fun y₀ hy₀ => ?_
  have e₁ : y₀.regs pm = MP := by subst hy₀; wram_simp [hpm]
  have e₂ : y₀.regs base = B := by subst hy₀; wram_simp [hbase]
  have e₃ : y₀.regs nc = NC := by subst hy₀; wram_simp [hnc]
  have e₄ : y₀.regs col = C := by subst hy₀; wram_simp [hcol]
  have e₅ : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e₅' : y₀.regs two = 2 := by subst hy₀; wram_simp
  have e₆ : y₀.regs dst = f + 1 := by subst hy₀; wram_simp [hf]
  have e₇ : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have e₈ : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have e₉ : y₀.regs frontier = f + 1 + N := by subst hy₀; wram_simp [hf, hcnt]
  have e₁₀ : y₀.regs cnt = N := by subst hy₀; wram_simp [hcnt]
  have c₁ : y₀.mem f = N := by subst hy₀; wram_simp [hf, hcnt]
  have cm : ∀ a < f, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp
  obtain ⟨y, hrun, hRy, -, hpre, hout⟩ := prefix_loop (idx := idx) (lim := cnt) (N := N)
    (T := 9) (D := f + 1) (body := body) (RegInv y₀) (val y₀.mem MP B NC C) y₀.mem
    (fun y hy => by rw [hy cnt (by decide) (by decide) (by decide), e₁₀])
    (fun y hy hlt hm => body_exec y₀ (f := f) e₁ e₂ e₃ e₄ e₅ e₅' e₆ (by omega) hrd
      (hfit.of_le (by omega)) y hy hlt hm)
    (fun _ _ _ _ => rfl) e₇ rfl
  refine WP.of_execWithin hrun ?_
  refine ⟨by unfold time; omega, by rw [hRy res (by decide) (by decide) (by decide), e₈],
    by rw [hRy frontier (by decide) (by decide) (by decide), e₉],
    by rw [hout f (by omega), c₁], fun e he => ?_, fun a ha => by rw [hout a (by omega), cm a ha]⟩
  rw [hpre e he]
  simp only [val]
  rw [cm _ (hrd e he).2]

/-- **A column segment on renamed registers.** -/
theorem exec_rename {r w : ℕ} (hw : 2 ≤ w) (g : Fin 13 → Fin r) (hg : g.Injective) (x : Data r)
    {MP B NC C N f : ℕ} (hpm : x.regs (g pm) = MP) (hbase : x.regs (g base) = B)
    (hnc : x.regs (g nc) = NC) (hcol : x.regs (g col) = C) (hcnt : x.regs (g cnt) = N)
    (hf : x.regs (g frontier) = f) (hrd : ∀ e < N, B + e < f ∧ MP + ((B + e) * NC + C + 2) < f)
    (hfit : Fits w (f + 1 + N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + 1 + N ∧ y.mem f = N ∧
      (∀ e < N, y.mem (f + 1 + e) = val x.mem MP B NC C e) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hpm hbase hnc hcol hcnt hf hrd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end Coeff

/-- **The coefficient vector.** The cells written by `Coeff` on a matrix `M` (`MatAt`) form the
vector of the entries `M (B + t) C`, `t < r`. -/
theorem coeff_at {w : ℕ} {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℚ} {m₀ m : ℕ → ℕ}
    {MP f p F B C r : ℕ} (hM : MatAt w m₀ MP M f) (hBr : B + r ≤ k) (hC : C < l)
    (hm : ∀ a < f, m a = m₀ a) (hfF : f ≤ F) (hpF : p + r < F) (h0 : m p = r)
    (hcells : ∀ e < r, m (p + 1 + e) = Coeff.val m₀ MP B l C e) :
    VecAt w m p (fun t : Fin r => M ⟨B + t, by omega⟩ ⟨C, hC⟩) F := by
  refine ⟨hpF, h0, fun t => ?_⟩
  rw [hcells _ t.2]
  have h := hM.2.2.2 ⟨B + t, by omega⟩ ⟨C, hC⟩
  have e₁ : MP + ((B + t) * l + C + 2) = MP + 2 + ((B + t) * l + C) := by ring
  simp only [Coeff.val, e₁]
  exact (h.mono_mem fun a ha => hm a ha).mono hfF

/-- The reads of `Coeff` lie inside the matrix. -/
theorem coeff_rd {w : ℕ} {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℚ} {m₀ : ℕ → ℕ} {MP f B C r : ℕ}
    (hM : MatAt w m₀ MP M f) (hBr : B + r ≤ k) (hC : C < l) :
    ∀ e < r, B + e < f ∧ MP + ((B + e) * l + C + 2) < f := by
  intro e he
  have h1 := hM.1
  have h2 : (B + e) * l + C < k * l := by
    calc (B + e) * l + C < (B + e + 1) * l := by rw [Nat.succ_mul]; omega
      _ ≤ k * l := Nat.mul_le_mul_right _ (by omega)
  have h3 : k ≤ k * l := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ### Chains of nodes and their conversion to arrays -/

/-- A chain of `k` two-cell nodes at `h`: the newest node holds `v (k - 1)` and a link to the
chain of the others, all cells below `F`. -/
def ChainAt (m : ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → Prop
  | 0, _, _, _ => True
  | k + 1, h, v, F => h + 1 < F ∧ m h = v k ∧ ChainAt m k (m (h + 1)) v F

/-- **Frame.** A chain below `F` stays valid when memory below `F` is unchanged. -/
theorem ChainAt.mono_mem {m m' : ℕ → ℕ} {k h F : ℕ} {v : ℕ → ℕ} (hc : ChainAt m k h v F)
    (hm : ∀ a < F, m' a = m a) : ChainAt m' k h v F := by
  induction k generalizing h with
  | zero => trivial
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hc
    refine ⟨h₁, by rw [hm h (by omega), h₂], ?_⟩
    rw [hm (h + 1) h₁]
    exact ih h₃

/-- Raising the bound keeps a chain valid. -/
theorem ChainAt.mono {m : ℕ → ℕ} {k h F F' : ℕ} {v : ℕ → ℕ} (hc : ChainAt m k h v F)
    (hF : F ≤ F') : ChainAt m k h v F' := by
  induction k generalizing h with
  | zero => trivial
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hc
    exact ⟨by omega, h₂, ih h₃⟩

namespace ChainToArray

/-- The newest node of the chain (preserved). -/
abbrev hd : Fin 10 := 0
/-- The number `N` of nodes (preserved). -/
abbrev cnt : Fin 10 := 1
/-- The frontier. -/
abbrev frontier : Fin 10 := 2
/-- The result: the address of the array, the initial frontier. -/
abbrev res : Fin 10 := 3
/-- Constant one. -/
abbrev one : Fin 10 := 4
/-- The number of nodes read. -/
abbrev idx : Fin 10 := 5
/-- The current node. -/
abbrev cur : Fin 10 := 6
/-- The position `N - 1 - idx` written. -/
abbrev pos : Fin 10 := 7
/-- Scratch. -/
abbrev t : Fin 10 := 8
/-- Scratch. -/
abbrev s : Fin 10 := 9

/-- One node: copy its value to the position `N - 1 - idx`, and follow its link. -/
def body : Code .standard 10 := ram[
  t ← *cur; pos ← cnt - idx; pos ← pos - one; s ← res + pos; *s ← t; t ← cur + one; cur ← *t;
  idx ← idx + one ]

/-- **A chain as an array**: the values of the `N` nodes, oldest first, at the frontier. -/
def program : Code .standard 10 := ram[
  one ← #1; res ← frontier; t ← res + cnt; frontier ← t; cur ← hd; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := N * 10 + 8

/-- The invariant after `k` nodes. -/
def Inv (y₀ : Data 10) (v : ℕ → ℕ) (N f k : ℕ) (y : Data 10) : Prop :=
  (∀ q : Fin 10, q ≠ t → q ≠ s → q ≠ pos → q ≠ cur → q ≠ idx → y.regs q = y₀.regs q) ∧
    ChainAt y.mem (N - k) (y.regs cur) v f ∧
    (∀ e, N - k ≤ e → e < N → y.mem (f + e) = v e) ∧
    (∀ a, ¬(f + (N - k) ≤ a ∧ a < f + N) → y.mem a = y₀.mem a)

/-- **One node of `ChainToArray`.** -/
theorem body_exec {w : ℕ} (y₀ : Data 10) {v : ℕ → ℕ} {N f : ℕ} (hcnt : y₀.regs cnt = N)
    (hres : y₀.regs res = f) (hone : y₀.regs one = 1) (hfit : Fits w (f + N)) (y : Data 10)
    (hy : Inv y₀ v N f (y.regs idx) y) (hlt : y.regs idx < N) :
    ∃ z, ExecWithin w body y z 8 ∧ Inv y₀ v N f (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs idx = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hch, hdone, hrest⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hc] at hch
  have hNk : N - k = (N - (k + 1)) + 1 := by omega
  rw [hNk] at hch
  obtain ⟨hc₁, hc₂, hc₃⟩ := hch
  have r_cnt : y.regs cnt = N := by
    rw [hregs cnt (by decide) (by decide) (by decide) (by decide) (by decide), hcnt]
  have r_res : y.regs res = f := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), hres]
  have r_one : y.regs one = 1 := by
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hf₀ : Fits w (f + N) := hfit
  have hf₁ : Fits w (N - k) := hfit.of_le (by omega)
  have hf₂ : Fits w (N - k - 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + (N - k - 1)) := hfit.of_le (by omega)
  have hf₄ : Fits w (c + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (k + 1) := hfit.of_le (by omega)
  have hpos : N - k - 1 = N - (k + 1) := by omega
  unfold body
  wram_exec [hc, r_cnt, hk, r_one, r_res, hc₂, hpos]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, ?_, fun e he₁ he₂ => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; exact hregs q h₁ h₂ h₃ h₄ h₅
  · wram_simp
    refine (hc₃.mono_mem fun a ha => ?_)
    exact Function.update_of_ne (by omega) _ _
  · by_cases he : e = N - (k + 1)
    · subst he; wram_simp
    · have : f + e ≠ f + (N - (k + 1)) := by omega
      wram_simp
      exact hdone e (by omega) he₂
  · have : a ≠ f + (N - (k + 1)) := by omega
    wram_simp
    exact hrest a (by omega)

/-- **A chain as an array.** For a chain of `N` nodes at `h` below the frontier `f`, holding
`v (N - 1), …, v 0`, the program writes `v e` at `f + e` for `e < N`, leaves `f` in `res` and the
frontier at `f + N`, within `time N` instructions. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (x : Data 10) {v : ℕ → ℕ} {h N f : ℕ}
    (hhd : x.regs hd = h) (hcnt : x.regs cnt = N) (hf : x.regs frontier = f)
    (hch : ChainAt x.mem N h v f) (hfit : Fits w (f + N + 1)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = f ∧ y.regs frontier = f + N ∧
      (∀ e < N, y.mem (f + e) = v e) ∧ (∀ a < f, y.mem a = x.mem a) := by
  have h1' : Fits w 1 := hfit.of_le (by omega)
  have hf₁ : Fits w (f + N) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hcnt, hhd]
  refine WP.name fun y₀ hy₀ => ?_
  have e₁ : y₀.regs cnt = N := by subst hy₀; wram_simp [hcnt]
  have e₂ : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have e₃ : y₀.regs one = 1 := by subst hy₀; wram_simp
  have e₄ : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have e₅ : y₀.regs cur = h := by subst hy₀; wram_simp [hhd]
  have e₆ : y₀.regs frontier = f + N := by subst hy₀; wram_simp [hf, hcnt]
  have em : y₀.mem = x.mem := by subst hy₀; rfl
  obtain ⟨y, hrun, ⟨hregs, -, hdone, hrest⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := cnt) (N := N) (T := 8) (body := body) (x := y₀) (Inv y₀ v N f)
    (fun y hy => by
      rw [hy.1 cnt (by decide) (by decide) (by decide) (by decide) (by decide), e₁])
    (body_exec y₀ e₁ e₂ e₃ (hfit.of_le (by omega))) (by rw [e₄]; omega)
    (by
      rw [e₄]
      refine ⟨fun _ _ _ _ _ _ => rfl, ?_, fun e he₁ he₂ => absurd he₂ (by omega),
        fun _ _ => rfl⟩
      rw [Nat.sub_zero, e₅, em]
      exact hch)
  rw [e₄, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  refine ⟨by unfold time; omega,
    by rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), e₂],
    by rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide), e₆],
    fun e he => hdone e (by omega) he, fun a ha => by rw [hrest a (by omega), em]⟩

/-- **A chain as an array, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (x : Data r)
    {v : ℕ → ℕ} {h N f : ℕ} (hhd : x.regs (g hd) = h) (hcnt : x.regs (g cnt) = N)
    (hf : x.regs (g frontier) = f) (hch : ChainAt x.mem N h v f) (hfit : Fits w (f + N + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + N ∧ (∀ e < N, y.mem (f + e) = v e) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hhd hcnt hf hch hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end ChainToArray

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-- A chain depends only on the values of its nodes. -/
theorem ChainAt.congr {m : ℕ → ℕ} {k h F : ℕ} {v v' : ℕ → ℕ} (hc : ChainAt m k h v F)
    (hv : ∀ t < k, v' t = v t) : ChainAt m k h v' F := by
  induction k generalizing h with
  | zero => trivial
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hc
    exact ⟨h₁, by rw [hv k (by omega), h₂], ih h₃ fun t ht => hv t (by omega)⟩

/-- **Pushing a node** at `G ≥ F` onto a chain below `F`. -/
theorem ChainAt.push {m m' : ℕ → ℕ} {k h F G F' p : ℕ} {v : ℕ → ℕ} (hc : ChainAt m k h v F)
    (hFG : F ≤ G) (hm : ∀ a < F, m' a = m a) (h0 : m' G = p) (h1 : m' (G + 1) = h)
    (hG : G + 1 < F') : ChainAt m' (k + 1) G (Function.update v k p) F' := by
  refine ⟨hG, by rw [h0, Function.update_self], ?_⟩
  rw [h1]
  refine ((hc.mono_mem fun a ha => hm a ha).mono (by omega)).congr fun t ht => ?_
  exact Function.update_of_ne (by omega) _ _

/-! ### The coordinates of the basis vectors (`coordsF`) -/

namespace Coord

/-- The vector of `ZeroVecW` (bank register `ZeroVecW.len`). -/
abbrev zvLen : Fin 140 := 0
/-- The frontier of `ZeroVecW` (bank register `ZeroVecW.frontier`). -/
abbrev zvFrontier : Fin 140 := 1
/-- The result of `ZeroVecW` (bank register `ZeroVecW.res`). -/
abbrev zvRes : Fin 140 := 2
/-- The table of `RatSolveW` (bank register `RatSolveW.pa`). -/
abbrev rsPa : Fin 140 := 111
/-- The right-hand side of `RatSolveW` (bank register `RatSolveW.pb`). -/
abbrev rsPb : Fin 140 := 112
/-- The radix of `RatSolveW` (bank register `RatSolveW.beta`). -/
abbrev rsBeta : Fin 140 := 113
/-- The half width of `RatSolveW` (bank register `RatSolveW.half`). -/
abbrev rsHalf : Fin 140 := 114
/-- The frontier of `RatSolveW` (bank register `RatSolveW.frontier`). -/
abbrev rsFrontier : Fin 140 := 115
/-- The solution of `RatSolveW` (bank register `RatSolveW.res`). -/
abbrev rsRes : Fin 140 := 116
/-- The flag of `RatSolveW` (bank register `RatSolveW.flag`). -/
abbrev rsFlag : Fin 140 := 117
/-- The address of the column table of `BV` (preserved). -/
abbrev ct : Fin 140 := 124
/-- The address of the list of basis vectors (preserved). -/
abbrev bb : Fin 140 := 125
/-- The number of basis vectors (preserved). -/
abbrev cnt : Fin 140 := 126
/-- The number `d` of vectors of `BV` (preserved). -/
abbrev dd : Fin 140 := 127
/-- The radix (preserved). -/
abbrev beta : Fin 140 := 128
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 140 := 129
/-- The frontier. -/
abbrev frontier : Fin 140 := 130
/-- The newest node of the chain of coordinate vectors. -/
abbrev head : Fin 140 := 131
/-- The index of the basis vector. -/
abbrev idx : Fin 140 := 132
/-- Constant one. -/
abbrev one : Fin 140 := 133
/-- Constant two. -/
abbrev two : Fin 140 := 134
/-- The address of the basis vector. -/
abbrev u : Fin 140 := 135
/-- Scratch. -/
abbrev t : Fin 140 := 136
/-- Scratch. -/
abbrev s : Fin 140 := 137
/-- The address of the coordinate vector. -/
abbrev ptr : Fin 140 := 138

/-- The coordinate vector: the solution of `RatSolveW` if its flag is `1`, and otherwise the zero
vector of length `d` (`ZeroVecW`), which is `coordsF`'s default. -/
def pick : Code .standard 140 := ram[
  if rsFlag = one then [ ptr ← rsRes ] else [
    zvLen ← dd; zvFrontier ← frontier;
    ⟪ZeroVecW.program.rename (natBank (by norm_num))⟫;
    ptr ← zvRes; frontier ← zvFrontier ] ]

/-- One basis vector: solve for its coordinates in `BV` (`RatSolveW` on the column table of
`BV`), take the solution or the zero vector (`pick`), and push the coordinate vector onto the
chain. -/
def body : Code .standard 140 := ram[
  t ← bb + two; t ← t + idx; u ← *t;
  rsPa ← ct; rsPb ← u; rsBeta ← beta; rsHalf ← half; rsFrontier ← frontier;
  ⟪RatSolveW.program.rename (natBank (by norm_num))⟫;
  frontier ← rsFrontier;
  ⟪pick⟫;
  s ← frontier; *s ← ptr; t ← s + one; *t ← head; head ← s; t ← t + one; frontier ← t;
  idx ← idx + one ]

/-- **The coordinates of a list of basis vectors**, as a chain of coordinate vectors. -/
def program : Code .standard 140 := ram[
  one ← #1; two ← #2; head ← #0; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound of one round, for `n`, `d` and entries of at most `β` bits. -/
def bodyTime (n d β : ℕ) : ℕ := RatSolveW.time n d β (coordBits n d β) + ZeroVecW.time d + 30

/-- The cells allocated by one round. -/
def bodyAlloc (n d β : ℕ) : ℕ := RatSolveW.alloc n d β (coordBits n d β) + ZeroVecW.alloc d + 2

/-- The instruction bound, for `N` basis vectors. -/
def time (n d β N : ℕ) : ℕ := N * (bodyTime n d β + 2) + 6

/-- The cells allocated, for `N` basis vectors. -/
def alloc (n d β N : ℕ) : ℕ := N * bodyAlloc n d β

/-- **The pick.** -/
theorem pick_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 140) {d F : ℕ} {os : Option (List ℚ)}
    (hone : x.regs one = 1) (hdd : x.regs dd = d) (hF : x.regs frontier = F)
    (hfl : x.regs rsFlag = if os.isSome then 1 else 0)
    (hsol : ∀ sol, os = some sol →
      VecAt w x.mem (x.regs rsRes) (fun j : Fin d => sol.getD j 0) F)
    (hfit : Fits w (F + ZeroVecW.alloc d)) :
    ∃ y, ExecWithin w pick x y (ZeroVecW.time d + 8) ∧
      VecAt w y.mem (y.regs ptr) (fun j : Fin d => (os.getD []).getD j 0) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + ZeroVecW.alloc d ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 140, 124 ≤ q.val → q ≠ ptr → q ≠ frontier → y.regs q = x.regs q := by
  unfold pick
  rcases os with _ | sol
  · have hfl0 : x.regs rsFlag = 0 := hfl
    wram_exec [hfl0, hone, hdd, hF]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (ZeroVecW.exec hw (x₁.comap (natBank (k := 10) (n := 140) (by norm_num)))
      (k := d) (f := F) (by show x₁.regs zvLen = d; subst hx₁; wram_simp)
      (by show x₁.regs zvFrontier = F; subst hx₁; wram_simp) hfit)
      renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
    have hres₁' : y₁.regs zvRes = F := hres₁
    have hfr₁' : y₁.regs zvFrontier = F + ZeroVecW.alloc d := hfr₁
    have hV₁' : VecAt w y₁.mem F (fun _ : Fin d => (0 : ℚ)) (F + ZeroVecW.alloc d) := hfr₁ ▸ hV₁
    wram_exec [hres₁', hfr₁']
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq h₁ h₂ => ?_⟩
    · wram_simp [Option.getD_none, List.getD_nil]
      exact hV₁'
    · wram_simp
      rw [hmem₁ a ha, em₁]
    · have n₁ : q ≠ zvLen := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ zvFrontier := RatVec.fin_ne_of_lt hq (by decide)
      wram_simp
      rw [hout₁ q (natBank_ne _ (by omega))]
      subst hx₁; wram_simp
  · have hfl1 : x.regs rsFlag = 1 := hfl
    wram_exec [hfl1, hone]
    refine ⟨?_, by wram_simp [hF]; omega, by wram_simp [hF]; omega,
      fun a ha => by wram_simp, fun q hq h₁ h₂ => by wram_simp⟩
    wram_simp [hF, Option.getD_some]
    exact hsol sol rfl

/-- The system solved for a basis vector `u`. -/
abbrev sys (BV : List (Vec n)) (u : Vec n) : LinearSystemInput := ⟨colTable BV, List.ofFn u⟩

/-- The coordinates computed by the pick are `coordsF`. -/
theorem pick_eq_coordsF (BV : List (Vec n)) (u : Vec n) :
    (fun j : Fin BV.length => ((ratSolve (sys BV u)).solution.getD []).getD j 0) =
      coordsF BV u := rfl

/-- The right-hand side of the system is the basis vector. -/
theorem rhs_eq (BV : List (Vec n)) (u : Vec n) :
    (fun i : Fin (sys BV u).matrix.numRows => (sys BV u).rhs.getD i.val 0) = u := by
  funext i
  have hi : (i : ℕ) < (List.ofFn u).length := by simp
  show (List.ofFn u).getD i.val 0 = u i
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

/-- The invariant of the loop after `k` rounds, for the data `x₀` at its start, the initial
frontier `f` and the cells `A` allocated by a round. -/
def Inv (w : ℕ) (x₀ : Data 140) (BV B : List (Vec n)) (f A k : ℕ) (y : Data 140) : Prop :=
  (∀ q : Fin 140, 124 ≤ q.val → q ≠ frontier → q ≠ head → q ≠ idx → q ≠ u → q ≠ t → q ≠ s →
    q ≠ ptr → y.regs q = x₀.regs q) ∧
  f ≤ y.regs frontier ∧ y.regs frontier ≤ f + k * A ∧
  (∃ v : ℕ → ℕ, ChainAt y.mem k (y.regs head) v (y.regs frontier) ∧
    ∀ (j : ℕ), j < k → ∀ (hj' : j < B.length),
      VecAt w y.mem (v j) (coordsF BV (B.get ⟨j, hj'⟩)) (y.regs frontier)) ∧
  (∀ a < f, y.mem a = x₀.mem a)

/-- **One round.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 140) {BV B : List (Vec n)} {β f : ℕ}
    (hct : RatTableAt w x₀.mem (x₀.regs ct) (colTable BV) f)
    (hbb : VecListAt w x₀.mem (x₀.regs bb) B.get f)
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hB : ∀ v ∈ B, ∀ j, ratBits (v j) ≤ β)
    (hdd : x₀.regs dd = BV.length)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hone : x₀.regs one = 1) (htwo : x₀.regs two = 2)
    (hfit : Fits w (f + alloc n BV.length β B.length + 1)) (y : Data 140)
    (hy : Inv w x₀ BV B f (bodyAlloc n BV.length β) (y.regs idx) y) (hlt : y.regs idx < B.length) :
    ∃ z, ExecWithin w body y z (bodyTime n BV.length β) ∧
      Inv w x₀ BV B f (bodyAlloc n BV.length β) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs idx = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, ⟨v, hch, hvec⟩, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF1 hch hvec
  obtain ⟨pB, hpB⟩ : ∃ p, x₀.regs bb = p := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ p, x₀.regs ct = p := ⟨_, rfl⟩
  rw [hpB] at hbb
  rw [hpC] at hct
  have hal : alloc n BV.length β B.length = B.length * bodyAlloc n BV.length β := rfl
  have hiA : (k + 1) * bodyAlloc n BV.length β ≤ B.length * bodyAlloc n BV.length β :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (k + 1) * bodyAlloc n BV.length β = k * bodyAlloc n BV.length β +
      bodyAlloc n BV.length β := Nat.succ_mul _ _
  have hba : bodyAlloc n BV.length β = RatSolveW.alloc n BV.length β (coordBits n BV.length β) +
      ZeroVecW.alloc BV.length + 2 := rfl
  have r_bb : y.regs bb = pB := by
    rw [hregs bb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpB]
  have r_ct : y.regs ct = pC := by
    rw [hregs ct (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hpC]
  have r_two : y.regs two = 2 := by
    rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), htwo]
  have r_beta : y.regs beta = radix w := by
    rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hbeta]
  have r_half : y.regs half = w / 2 := by
    rw [hregs half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hhalf]
  have hpBk : pB + 2 + k < f := by have := hbb.1; omega
  have c₁ : y.mem (pB + 2 + k) = x₀.mem (pB + 2 + k) := hmem _ hpBk
  have hf₁ : Fits w (pB + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (pB + 2 + k) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_bb, r_two, hk, c₁, r_ct, r_beta, r_half, hFr]
  refine WP.name fun x₂ hx₂ => ?_
  -- 1. the coordinates of the basis vector `B[k]` (`RatSolveW`)
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  have hM₂ : ∀ a < f, x₂.mem a = x₀.mem a := fun a ha => by rw [em₂, hmem a ha]
  have hu : VecAt w x₂.mem (x₀.mem (pB + 2 + k)) (B.get ⟨k, hlt⟩) F :=
    VecAt.mono ((hbb.2.2.2 ⟨k, hlt⟩).mono_mem hM₂) hF0
  have hbA : ∀ (i : Fin (sys BV (B.get ⟨k, hlt⟩)).matrix.numRows)
      (j : Fin (sys BV (B.get ⟨k, hlt⟩)).matrix.numCols),
      ((sys BV (B.get ⟨k, hlt⟩)).matrix.toMatrix i j).num.natAbs ≤ 2 ^ β ∧
        ((sys BV (B.get ⟨k, hlt⟩)).matrix.toMatrix i j).den ≤ 2 ^ β := by
    intro i j
    rw [RatTable.toMatrix_apply]
    exact Proj.num_den_le_two_pow (by
      rw [colTable_entry BV i j]
      exact hBV _ (List.get_mem BV j) i)
  have hbr : ∀ i : Fin (sys BV (B.get ⟨k, hlt⟩)).matrix.numRows,
      ((sys BV (B.get ⟨k, hlt⟩)).rhs.getD i.val 0).num.natAbs ≤ 2 ^ β ∧
        ((sys BV (B.get ⟨k, hlt⟩)).rhs.getD i.val 0).den ≤ 2 ^ β := by
    intro i
    have e := congrFun (rhs_eq BV (B.get ⟨k, hlt⟩)) i
    simp only at e
    rw [e]
    exact Proj.num_den_le_two_pow (hB _ (List.get_mem B _) i)
  have hfitS : Fits w (F + RatSolveW.alloc n BV.length β (coordBits n BV.length β)) :=
    hfit.of_le (by omega)
  wram_call (RatSolveW.exec hw (x₂.comap (natBank (k := 124) (n := 140) (by norm_num)))
    (sys := sys BV (B.get ⟨k, hlt⟩)) (b := β) (f := F)
    (by show x₂.regs rsBeta = radix w; subst hx₂; wram_simp [r_beta])
    (by show x₂.regs rsHalf = w / 2; subst hx₂; wram_simp [r_half])
    (by show x₂.regs rsFrontier = F; subst hx₂; wram_simp [hFr])
    (by show RatTableAt w x₂.mem (x₂.regs rsPa) (colTable BV) F
        rw [show x₂.regs rsPa = pC by subst hx₂; wram_simp [r_ct]]
        exact (hct.mono_mem hM₂).mono hF0)
    (by show VecAt w x₂.mem (x₂.regs rsPb) _ F
        rw [show x₂.regs rsPb = x₀.mem (pB + 2 + k) by subst hx₂; wram_simp, rhs_eq]
        exact hu)
    hbA hbr hfitS)
    renamed (natBank_injective _) with y₂ ⟨⟨hfl₂, hsol₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs rsFrontier = F' := ⟨_, rfl⟩
  have hfl₂' : y₂.regs rsFlag =
      if (ratSolve (sys BV (B.get ⟨k, hlt⟩))).solution.isSome then 1 else 0 := hfl₂
  have hsol₂' : ∀ sol, (ratSolve (sys BV (B.get ⟨k, hlt⟩))).solution = some sol →
      VecAt w y₂.mem (y₂.regs rsRes) (fun j : Fin BV.length => sol.getD j 0) F₂ := by
    intro sol hs
    obtain ⟨-, -, hV⟩ := hsol₂ sol hs
    exact hF₂ ▸ hV
  have hlo₂' : F ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F + RatSolveW.alloc n BV.length β (coordBits n BV.length β) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 140, 124 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have k₂one : y₂.regs one = 1 := by
    rw [g₂ one (by decide)]; subst hx₂; wram_simp
    rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hone]
  have k₂dd : y₂.regs dd = BV.length := by
    rw [g₂ dd (by decide)]; subst hx₂; wram_simp
    rw [hregs dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hdd]
  wram_exec [hF₂]
  refine WP.name fun x₃ hx₃ => ?_
  -- 2. the coordinate vector
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (pick_exec hw x₃ (d := BV.length) (F := F₂)
    (os := (ratSolve (sys BV (B.get ⟨k, hlt⟩))).solution)
    (by subst hx₃; wram_simp [k₂one]) (by subst hx₃; wram_simp [k₂dd])
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp [hfl₂'])
    (fun sol hs => by rw [em₃, show x₃.regs rsRes = y₂.regs rsRes by subst hx₃; wram_simp]
                      exact hsol₂' sol hs)
    (hfit.of_le (by omega))) with y₃ ⟨hV₃, hlo₃, hhi₃, hmem₃, hregs₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨P₃, hP₃⟩ : ∃ p, y₃.regs ptr = p := ⟨_, rfl⟩
  have hV₃' : VecAt w y₃.mem P₃ (coordsF BV (B.get ⟨k, hlt⟩)) F₃ := by
    rw [← hF₃, ← hP₃, ← pick_eq_coordsF]
    exact hV₃
  have hlo₃' : F₂ ≤ F₃ := by
    have := hlo₃; rw [hF₃] at this; subst hx₃; simpa using this
  have hhi₃' : F₃ ≤ F₂ + ZeroVecW.alloc BV.length := by
    have := hhi₃; rw [hF₃] at this; subst hx₃; simpa using this
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by
    rw [hmem₃ a (by subst hx₃; simpa using ha), em₃]
  have k₃ : ∀ q : Fin 140, 124 ≤ q.val → q ≠ ptr → q ≠ frontier → y₃.regs q = x₃.regs q :=
    hregs₃
  have y₃head : y₃.regs head = y.regs head := by
    rw [k₃ head (by decide) (by decide) (by decide)]; subst hx₃
    wram_simp
    rw [g₂ head (by decide)]; subst hx₂; wram_simp
  have y₃one : y₃.regs one = 1 := by
    rw [k₃ one (by decide) (by decide) (by decide)]; subst hx₃; wram_simp [k₂one]
  have y₃idx : y₃.regs idx = k := by
    rw [k₃ idx (by decide) (by decide) (by decide)]; subst hx₃
    wram_simp
    rw [g₂ idx (by decide)]; subst hx₂; wram_simp [hk]
  obtain ⟨H, hH⟩ : ∃ h, y.regs head = h := ⟨_, rfl⟩
  have hf₃ : Fits w (F₃ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₃ + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (k + 1) := hfit.of_le (by omega)
  wram_exec [hF₃, hP₃, y₃head, hH, y₃one, y₃idx]
  -- 3. the invariant
  have hmF : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a ha]
  have hx₂r : ∀ q : Fin 140, 124 ≤ q.val → q ≠ t → q ≠ u → x₂.regs q = y.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ rsPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rsPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rsBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rsHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rsFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hx₃r : ∀ q : Fin 140, q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q h₁; subst hx₃; wram_simp
  refine ⟨by unfold bodyTime coordBits; omega,
    ⟨fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp; omega, by wram_simp; omega,
    ⟨Function.update v k P₃, ?_, fun j hj hj' => ?_⟩, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₃ q hq h₇ h₁, hx₃r q h₁, g₂ q hq, hx₂r q hq h₅ h₄]
    exact hregs q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · wram_simp
    refine hch.push (m' := _) (G := F₃) (F' := F₃ + 1 + 1) (by omega) (fun a ha => ?_)
      (by rw [Function.update_of_ne (by omega), Function.update_self])
      (by rw [Function.update_self, hH]) (by omega)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hmF a ha
  · wram_simp
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self]
      refine (hV₃'.mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne hjk]
      have hj2 : j < k := by omega
      refine ((hvec j hj2 hj').mono_mem fun a ha => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hmF a ha
  · have h1 : a ≠ F₃ := by omega
    have h2 : a ≠ F₃ + 1 := by omega
    wram_simp
    rw [hmF a (by omega), hmem a ha]

/-- **The coordinates of a list of basis vectors.** For the column table of `BV` at `ct` and a
list `B` of `N` vectors at `bb` below the frontier `f`, with entries of at most `β` bits, the
program solves for the coordinates of every `B[j]` in `BV` and leaves a chain of `N` coordinate
vectors (`coordsF BV B[j]`) at `head`, within `time n d β N` instructions and `alloc n d β N` cells.
Memory below `f` and the registers `≥ 124` other than the scratch registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 140) {BV B : List (Vec n)} {β f : ℕ}
    (hct : RatTableAt w x.mem (x.regs ct) (colTable BV) f)
    (hbb : VecListAt w x.mem (x.regs bb) B.get f)
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hB : ∀ v ∈ B, ∀ j, ratBits (v j) ≤ β)
    (hcnt : x.regs cnt = B.length) (hdd : x.regs dd = BV.length)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hfit : Fits w (f + alloc n BV.length β B.length + 1)) :
    ∃ y, ExecWithin w program x y (time n BV.length β B.length) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n BV.length β B.length ∧
      (∃ v : ℕ → ℕ, ChainAt y.mem B.length (y.regs head) v (y.regs frontier) ∧
        ∀ (j : ℕ) (hj : j < B.length),
          VecAt w y.mem (v j) (coordsF BV (B.get ⟨j, hj⟩)) (y.regs frontier)) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 140, 124 ≤ q.val → q ≠ frontier → q ≠ head → q ≠ idx → q ≠ u → q ≠ t →
        q ≠ s → q ≠ ptr → q ≠ one → q ≠ two → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := (fits_self w).of_le (Nat.zero_le _)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have e₁ : x₀.regs cnt = B.length := by subst hx₀; wram_simp [hcnt]
  have e₂ : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have e₃ : x₀.mem = x.mem := by subst hx₀; rfl
  have e₄ : x₀.regs frontier = f := by subst hx₀; wram_simp [hf]
  have hx₀r : ∀ q : Fin 140, q ≠ one → q ≠ two → q ≠ head → q ≠ idx →
      x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄; subst hx₀; wram_simp
  have hct₀ : RatTableAt w x₀.mem (x₀.regs ct) (colTable BV) f := by
    rw [e₃, hx₀r ct (by decide) (by decide) (by decide) (by decide)]; exact hct
  have hbb₀ : VecListAt w x₀.mem (x₀.regs bb) B.get f := by
    rw [e₃, hx₀r bb (by decide) (by decide) (by decide) (by decide)]; exact hbb
  have hdd₀ : x₀.regs dd = BV.length := by
    rw [hx₀r dd (by decide) (by decide) (by decide) (by decide)]; exact hdd
  have hbeta₀ : x₀.regs beta = radix w := by
    rw [hx₀r beta (by decide) (by decide) (by decide) (by decide)]; exact hbeta
  have hhalf₀ : x₀.regs half = w / 2 := by
    rw [hx₀r half (by decide) (by decide) (by decide) (by decide)]; exact hhalf
  have hone₀ : x₀.regs one = 1 := by subst hx₀; wram_simp
  have htwo₀ : x₀.regs two = 2 := by subst hx₀; wram_simp
  obtain ⟨y, hrun, ⟨hregs, hlo, hhi, hch, hmem⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := cnt) (N := B.length) (T := bodyTime n BV.length β) (body := body) (x := x₀)
    (Inv w x₀ BV B f (bodyAlloc n BV.length β))
    (fun y hy => by
      rw [hy.1 cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), e₁])
    (body_exec hw x₀ hct₀ hbb₀ hBV hB hdd₀ hbeta₀ hhalf₀ hone₀ htwo₀ hfit)
    (by rw [e₂]; omega)
    (by
      rw [e₂]
      exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, by rw [e₄], by rw [e₄]; omega,
        ⟨fun _ => 0, trivial, fun j hj => absurd hj (by omega)⟩, fun a _ => rfl⟩)
  rw [e₂, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by unfold time; omega, hlo, by
    have : B.length * bodyAlloc n BV.length β = alloc n BV.length β B.length := rfl
    omega, ?_, fun a ha => by rw [hmem a ha, e₃], fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_⟩
  · obtain ⟨v, hc, hv⟩ := hch
    exact ⟨v, hc, fun j hj => hv j hj hj⟩
  · rw [hregs q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇, hx₀r q h₈ h₉ h₂ h₃]

end Coord

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-! ### Lists of lists of vectors -/

/-- A list `Us` of lists of vectors of length `n` at `p`: the cell `p` holds the number of lists
and the cell `p + 1 + i` a pointer to the list `Us[i]` (`VecListAt`), all below `f`. -/
def VecListListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (Us : List (List (Vec n))) (f : ℕ) : Prop :=
  p + Us.length < f ∧ m p = Us.length ∧
    ∀ (i : ℕ) (hi : i < Us.length), VecListAt w m (m (p + 1 + i)) (Us.get ⟨i, hi⟩).get f

/-- **Frame.** A list of lists of vectors below `f` stays valid when memory below `f` is
unchanged. -/
theorem VecListListAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {Us : List (List (Vec n))}
    (h : VecListListAt w m p Us f) (hm : ∀ a < f, m' a = m a) : VecListListAt w m' p Us f := by
  obtain ⟨hp, hl, hU⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hl], fun i hi => ?_⟩
  rw [hm (p + 1 + i) (by omega)]
  exact (hU i hi).mono_mem hm

/-! ### Monotonicity of the costs -/

/-- `ClearDenomsW.time` is monotone. -/
theorem clearDenomsW_time_mono {m m' k k' b b' : ℕ} (hm : m ≤ m') (hk : k ≤ k') (hb : b ≤ b') :
    ClearDenomsW.time m k b ≤ ClearDenomsW.time m' k' b' := by
  unfold ClearDenomsW.time ClearDenomsW.prodTime ClearDenomsW.entryTime ClearDenomsW.size
  gcongr

/-- `ClearDenomsW.alloc` is monotone. -/
theorem clearDenomsW_alloc_mono {m m' k k' b b' : ℕ} (hm : m ≤ m') (hk : k ≤ k') (hb : b ≤ b') :
    ClearDenomsW.alloc m k b ≤ ClearDenomsW.alloc m' k' b' := by
  unfold ClearDenomsW.alloc ClearDenomsW.rowAlloc ClearDenomsW.prodAlloc ClearDenomsW.entryAlloc
    ClearDenomsW.size
  gcongr

/-- `BareissElimColsW.time` is monotone. -/
theorem bareissElimColsW_time_mono {m m' k k' c c' K K' : ℕ} (hm : m ≤ m') (hk : k ≤ k')
    (hc : c ≤ c') (hK : K ≤ K') :
    BareissElimColsW.time m k c K ≤ BareissElimColsW.time m' k' c' K' := by
  unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
  gcongr

/-- `BareissElimColsW.alloc` is monotone. -/
theorem bareissElimColsW_alloc_mono {m m' k k' c c' K K' : ℕ} (hm : m ≤ m') (hk : k ≤ k')
    (hc : c ≤ c') (hK : K ≤ K') :
    BareissElimColsW.alloc m k c K ≤ BareissElimColsW.alloc m' k' c' K' := by
  unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
  gcongr

/-- `stageEntryBound` is monotone. -/
theorem stageEntryBound_mono' {m m' k k' B B' : ℕ} (hm : m ≤ m') (hk : k ≤ k') (hB : B ≤ B') :
    stageEntryBound m k B ≤ stageEntryBound m' k' B' := by
  unfold stageEntryBound
  have hmin : min m k ≤ min m' k' := min_le_min hm hk
  exact Nat.mul_le_mul (Nat.factorial_le (by omega))
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ### One block: the basis, the coordinates and the cleared inclusion table -/

namespace Block

/-- `Gather.pp` in the bank. -/
abbrev gPp : Fin 170 := 0
/-- `Gather.cnt` in the bank. -/
abbrev gCnt : Fin 170 := 1
/-- `Gather.wd` in the bank. -/
abbrev gWd : Fin 170 := 2
/-- `Gather.tr` in the bank. -/
abbrev gTr : Fin 170 := 3
/-- `Gather.h1` in the bank. -/
abbrev gH1 : Fin 170 := 4
/-- `Gather.h2` in the bank. -/
abbrev gH2 : Fin 170 := 5
/-- `Gather.frontier` in the bank. -/
abbrev gFrontier : Fin 170 := 6
/-- `Gather.res` in the bank. -/
abbrev gRes : Fin 170 := 7
/-- `Select.pp` in the bank. -/
abbrev slPp : Fin 170 := 0
/-- `Select.prow` in the bank. -/
abbrev slProw : Fin 170 := 1
/-- `Select.cnt` in the bank. -/
abbrev slCnt : Fin 170 := 2
/-- `Select.hn` in the bank. -/
abbrev slHn : Fin 170 := 3
/-- `Select.frontier` in the bank. -/
abbrev slFrontier : Fin 170 := 4
/-- `Select.res` in the bank. -/
abbrev slRes : Fin 170 := 5
/-- `ChainToArray.hd` in the bank. -/
abbrev caHd : Fin 170 := 0
/-- `ChainToArray.cnt` in the bank. -/
abbrev caCnt : Fin 170 := 1
/-- `ChainToArray.frontier` in the bank. -/
abbrev caFrontier : Fin 170 := 2
/-- `ChainToArray.res` in the bank. -/
abbrev caRes : Fin 170 := 3
/-- `ClearDenomsW.pm` in the bank. -/
abbrev cdPm : Fin 170 := 36
/-- `ClearDenomsW.beta` in the bank. -/
abbrev cdBeta : Fin 170 := 37
/-- `ClearDenomsW.half` in the bank. -/
abbrev cdHalf : Fin 170 := 38
/-- `ClearDenomsW.frontier` in the bank. -/
abbrev cdFrontier : Fin 170 := 39
/-- `ClearDenomsW.res` in the bank. -/
abbrev cdRes : Fin 170 := 40
/-- `BareissElimColsW.ptab` in the bank. -/
abbrev bePtab : Fin 170 := 95
/-- `BareissElimColsW.lim` in the bank. -/
abbrev beLim : Fin 170 := 96
/-- `BareissElimColsW.beta` in the bank. -/
abbrev beBeta : Fin 170 := 97
/-- `BareissElimColsW.half` in the bank. -/
abbrev beHalf : Fin 170 := 98
/-- `BareissElimColsW.frontier` in the bank. -/
abbrev beFrontier : Fin 170 := 99
/-- `BareissElimColsW.res` in the bank. -/
abbrev beRes : Fin 170 := 100
/-- `Coord.ct` in the bank. -/
abbrev coCt : Fin 170 := 124
/-- `Coord.bb` in the bank. -/
abbrev coBb : Fin 170 := 125
/-- `Coord.cnt` in the bank. -/
abbrev coCnt : Fin 170 := 126
/-- `Coord.dd` in the bank. -/
abbrev coDd : Fin 170 := 127
/-- `Coord.beta` in the bank. -/
abbrev coBeta : Fin 170 := 128
/-- `Coord.half` in the bank. -/
abbrev coHalf : Fin 170 := 129
/-- `Coord.frontier` in the bank. -/
abbrev coFrontier : Fin 170 := 130
/-- `Coord.head` in the bank. -/
abbrev coHead : Fin 170 := 131
/-- The address of the list of lists `Us` (preserved). -/
abbrev pUs : Fin 170 := 140
/-- The address of the column table of `BV` (preserved). -/
abbrev ct : Fin 170 := 141
/-- The dimension `n` (preserved). -/
abbrev nn : Fin 170 := 142
/-- The number `d` of vectors of `BV` (preserved). -/
abbrev dd : Fin 170 := 143
/-- The number `s` of lists (preserved). -/
abbrev ss : Fin 170 := 144
/-- The radix (preserved). -/
abbrev beta : Fin 170 := 145
/-- The half width (preserved). -/
abbrev half : Fin 170 := 146
/-- The frontier. -/
abbrev frontier : Fin 170 := 147
/-- The block index `i`. -/
abbrev bi : Fin 170 := 148
/-- The offset `offᵢ`. -/
abbrev off : Fin 170 := 149
/-- The newest node of the chain of block records. -/
abbrev rhead : Fin 170 := 150
/-- Constant one. -/
abbrev one : Fin 170 := 151
/-- Constant two. -/
abbrev two : Fin 170 := 152
/-- The address of the list `Uᵢ`. -/
abbrev pL : Fin 170 := 153
/-- The length of `Uᵢ`. -/
abbrev len : Fin 170 := 154
/-- The row table of `Uᵢ`. -/
abbrev tab : Fin 170 := 155
/-- Its cleared integer table. -/
abbrev itab : Fin 170 := 156
/-- The elimination state. -/
abbrev st : Fin 170 := 157
/-- The rank `rᵢ`. -/
abbrev rr : Fin 170 := 158
/-- The pivot rows. -/
abbrev prow : Fin 170 := 159
/-- The basis `Bᵢ`. -/
abbrev bbp : Fin 170 := 160
/-- The chain of coordinate vectors. -/
abbrev chead : Fin 170 := 161
/-- The array of coordinate vectors. -/
abbrev ca : Fin 170 := 162
/-- The inclusion table. -/
abbrev ir : Fin 170 := 163
/-- The cleared inclusion table. -/
abbrev it2 : Fin 170 := 164
/-- Scratch. -/
abbrev t : Fin 170 := 165
/-- Scratch. -/
abbrev s : Fin 170 := 166
/-- Constant zero. -/
abbrev zero : Fin 170 := 167
/-- The number `d rᵢ` of entries of the inclusion matrix. -/
abbrev dr : Fin 170 := 168

/-- The first part of a block: the row table of `Uᵢ` (`Gather`), its cleared integer table
(`ClearDenomsW`), Bareiss–Jordan elimination over the `n` columns (`BareissElimColsW`), and the
vectors at the pivot rows (`Select`): the basis `Bᵢ = basisF Uᵢ`. -/
def front : Code .standard 170 := ram[
  t ← pUs + one; t ← t + bi; pL ← *t; len ← *pL;
  gPp ← pL + two; gCnt ← len * nn; gWd ← nn; gTr ← zero; gH1 ← len; gH2 ← nn;
  gFrontier ← frontier;
  ⟪Gather.program.rename (natBank (by norm_num))⟫;
  tab ← gRes; frontier ← gFrontier;
  cdPm ← tab; cdBeta ← beta; cdHalf ← half; cdFrontier ← frontier;
  ⟪ClearDenomsW.program.rename (natBank (by norm_num))⟫;
  itab ← cdRes; frontier ← cdFrontier;
  bePtab ← itab; beLim ← nn; beBeta ← beta; beHalf ← half; beFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  st ← beRes; frontier ← beFrontier;
  t ← st + two; rr ← *t; t ← t + one; prow ← *t;
  slPp ← pL + two; slProw ← prow; slCnt ← rr; slHn ← nn; slFrontier ← frontier;
  ⟪Select.program.rename (natBank (by norm_num))⟫;
  bbp ← slRes; frontier ← slFrontier ]

/-- The bit length `log₂ (stageEntryBound N n (2 ^ ((n + 1) β))) + 1` of the elimination of a
cleared row table with at most `N` rows. -/
def elimBits (n N β : ℕ) : ℕ := Nat.log 2 (stageEntryBound N n (2 ^ ((n + 1) * β))) + 1

/-- The instruction bound of `front`, for lists of at most `N` vectors. -/
def frontTime (n N β : ℕ) : ℕ :=
  Gather.time (N * n) + ClearDenomsW.time N n β + BareissElimColsW.time N n n (elimBits n N β) +
    Select.time n + 60

/-- The cells allocated by `front`. -/
def frontAlloc (n N β : ℕ) : ℕ :=
  (2 + N * n) + ClearDenomsW.alloc N n β + BareissElimColsW.alloc N n n (elimBits n N β) + (2 + n)

/-- **The first part of a block.** -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {Us : List (List (Vec n))}
    {i N β pU f F : ℕ} (hi : i < Us.length) (hUs : VecListListAt w x.mem pU Us f) (hfF : f ≤ F)
    (hN : ∀ L ∈ Us, L.length ≤ N) (hb : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hpUs : x.regs pUs = pU) (hbi : x.regs bi = i) (hnn : x.regs nn = n)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hzero : x.regs zero = 0)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hfit : Fits w (F + frontAlloc n N β + 1)) :
    ∃ y, ExecWithin w front x y (frontTime n N β) ∧
      VecListAt w y.mem (y.regs bbp) (blockBasis Us ⟨i, hi⟩).get (y.regs frontier) ∧
      y.regs rr = blockRank Us ⟨i, hi⟩ ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + frontAlloc n N β ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 170, 140 ≤ q.val → q ≠ t → q ≠ pL → q ≠ len → q ≠ tab → q ≠ itab → q ≠ st →
        q ≠ rr → q ≠ prow → q ≠ bbp → q ≠ frontier → y.regs q = x.regs q := by
  -- the list `L = Us[i]`
  set L := Us.get ⟨i, hi⟩ with hLdef
  obtain ⟨hU₁, hU₂, hU₃⟩ := hUs
  obtain ⟨PL, hPL⟩ : ∃ p, x.mem (pU + 1 + i) = p := ⟨_, rfl⟩
  have hL : VecListAt w x.mem PL L.get f := hPL ▸ hU₃ i hi
  have hLlen : x.mem PL = L.length := hL.2.1
  have hLN : L.length ≤ N := hN L (List.get_mem _ _)
  have hLb : ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β := hb L (List.get_mem _ _)
  have hPLf : PL + 1 + L.length < f := hL.1
  have hfa : frontAlloc n N β = (2 + N * n) + ClearDenomsW.alloc N n β +
      BareissElimColsW.alloc N n n (elimBits n N β) + (2 + n) := rfl
  have hLn : L.length * n ≤ N * n := Nat.mul_le_mul_right _ hLN
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (pU + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (pU + 1 + i) := hfit.of_le (by omega)
  have hf₃ : Fits w (PL + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (L.length * n) := hfit.of_le (by omega)
  unfold front
  -- 1. the row table of `L`
  wram_exec [hpUs, hone, hbi, hPL, hLlen, htwo, hnn, hzero, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (Gather.exec (x₁.comap (natBank (k := 16) (n := 170) (by norm_num)))
    (P := PL + 2) (N := L.length * n) (W := n) (b := 0) (H₁ := L.length) (H₂ := n) (f := F)
    (by show x₁.regs gPp = PL + 2; subst hx₁; wram_simp)
    (by show x₁.regs gCnt = L.length * n; subst hx₁; wram_simp)
    (by show x₁.regs gWd = n; subst hx₁; wram_simp)
    (by show x₁.regs gTr = 0; subst hx₁; wram_simp)
    (by show x₁.regs gH1 = L.length; subst hx₁; wram_simp)
    (by show x₁.regs gH2 = n; subst hx₁; wram_simp)
    (by show x₁.regs gFrontier = F; subst hx₁; wram_simp)
    (by
      show ∀ e < L.length * n, PL + 2 + Gather.vIdx 0 n e < F ∧
        x₁.mem (PL + 2 + Gather.vIdx 0 n e) + 1 + Gather.cIdx 0 n e < F
      intro e he
      have h := rowTable_rd hL e he
      rw [em₁]
      exact ⟨by omega, by omega⟩)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hfr₁, hh₁, hh₂, hcells₁, hmem₁, -, -, -, -⟩,
      hout₁⟩
  have hres₁' : y₁.regs gRes = F := hres₁
  have hfr₁' : y₁.regs gFrontier = F + 2 + L.length * n := hfr₁
  have hmF₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hRT : RatTableAt w y₁.mem F (rowTable L) (F + 2 + L.length * n) :=
    rowTable_at hL (fun a ha => hmF₁ a (by omega)) (by omega) le_rfl hh₁ hh₂
      (fun e he => by rw [hcells₁ e he, em₁])
  have g₁ : ∀ q : Fin 170, 16 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs nn = n ∧
      y₁.regs pL = PL ∧ y₁.regs two = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hbeta, hhalf, hnn, hPL, htwo]
  obtain ⟨k₁b, k₁h, k₁n, k₁p, k₁t⟩ := k₁
  -- 2. its cleared integer table
  wram_exec [hres₁', hfr₁', k₁b, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hRTb : ∀ a < (rowTable L).numRows, ∀ j < (rowTable L).numCols,
      ((rowTable L).entry a j).num.natAbs ≤ 2 ^ β ∧ ((rowTable L).entry a j).den ≤ 2 ^ β := by
    intro a ha j hj
    rw [rowTable_entry L ⟨a, ha⟩ ⟨j, hj⟩]
    exact Proj.num_den_le_two_pow (hLb _ (List.get_mem _ _) _)
  have hcdA : ClearDenomsW.alloc (rowTable L).numRows (rowTable L).numCols β ≤
      ClearDenomsW.alloc N n β := clearDenomsW_alloc_mono hLN le_rfl le_rfl
  wram_call (ClearDenomsW.exec hw (x₂.comap (natBank (k := 58) (n := 170) (by norm_num)))
    (M := rowTable L) (b := β) (f := F + 2 + L.length * n)
    (by show x₂.regs cdBeta = radix w; subst hx₂; wram_simp [k₁b])
    (by show x₂.regs cdHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs cdFrontier = F + 2 + L.length * n; subst hx₂; wram_simp [hfr₁'])
    (by show RatTableAt w x₂.mem (x₂.regs cdPm) (rowTable L) (F + 2 + L.length * n)
        rw [em₂, show x₂.regs cdPm = F by subst hx₂; wram_simp [hres₁']]
        exact hRT)
    hRTb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hIT₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs cdFrontier = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs cdRes = F + 2 + L.length * n := hres₂
  have hIT₂' : IntTableAt w y₂.mem (F + 2 + L.length * n) (clearDenoms (rowTable L)) F₂ :=
    hF₂ ▸ hIT₂
  have hlo₂' : F + 2 + L.length * n ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F + 2 + L.length * n + ClearDenomsW.alloc L.length n β := hF₂ ▸ hhi₂
  have hmF₂ : ∀ a < F + 2 + L.length * n, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 170, 58 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs nn = n ∧
      y₂.regs pL = PL ∧ y₂.regs two = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁b, k₁h, k₁n, k₁p, k₁t]
  obtain ⟨k₂b, k₂h, k₂n, k₂p, k₂t⟩ := k₂
  -- 3. elimination over the `n` columns
  wram_exec [hres₂', hF₂, k₂n, k₂b, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hTb : ∀ (a : Fin (clearDenoms (rowTable L)).numRows)
      (j : Fin (clearDenoms (rowTable L)).numCols),
      |(clearDenoms (rowTable L)).toMatrix a j| ≤ ((2 ^ ((n + 1) * β) : ℕ) : ℤ) := by
    intro a j
    exact clearDenoms_abs_le (rowTable L) (fun a j => hRTb a a.2 j j.2) a j
  have hbeA : BareissElimColsW.alloc (clearDenoms (rowTable L)).numRows
      (clearDenoms (rowTable L)).numCols n
      (Nat.log 2 (stageEntryBound (clearDenoms (rowTable L)).numRows
        (clearDenoms (rowTable L)).numCols (2 ^ ((n + 1) * β))) + 1) ≤
      BareissElimColsW.alloc N n n (elimBits n N β) :=
    bareissElimColsW_alloc_mono hLN le_rfl le_rfl
      (Nat.succ_le_succ (Nat.log_mono_right (stageEntryBound_mono' hLN le_rfl le_rfl)))
  have hcdA' : ClearDenomsW.alloc L.length n β ≤ ClearDenomsW.alloc N n β := hcdA
  wram_call (BareissElimColsW.exec hw (x₃.comap (natBank (k := 111) (n := 170) (by norm_num)))
    (T := clearDenoms (rowTable L)) (colLimit := n) (B := 2 ^ ((n + 1) * β)) (f := F₂)
    le_rfl hTb
    (by show x₃.regs beBeta = radix w; subst hx₃; wram_simp [k₂b])
    (by show x₃.regs beHalf = w / 2; subst hx₃; wram_simp [k₂h])
    (by show x₃.regs beFrontier = F₂; subst hx₃; wram_simp [hF₂])
    (by show x₃.regs beLim = n; subst hx₃; wram_simp [k₂n])
    (by show IntTableAt w x₃.mem (x₃.regs bePtab) (clearDenoms (rowTable L)) F₂
        rw [em₃, show x₃.regs bePtab = F + 2 + L.length * n by subst hx₃; wram_simp [hres₂']]
        exact hIT₂')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hST₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs beFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₃.regs beRes = q := ⟨_, rfl⟩
  have hST₃' : BareissStateAt w y₃.mem Q (elimState L) F₃ := by
    rw [← hF₃, ← hQ]; exact hST₃
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + BareissElimColsW.alloc L.length n n
      (Nat.log 2 (stageEntryBound L.length n (2 ^ ((n + 1) * β))) + 1) := hF₃ ▸ hhi₃
  have hmF₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have hbeA' : BareissElimColsW.alloc L.length n n
      (Nat.log 2 (stageEntryBound L.length n (2 ^ ((n + 1) * β))) + 1) ≤
      BareissElimColsW.alloc N n n (elimBits n N β) := hbeA
  have g₃ : ∀ q : Fin 170, 111 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ hq)
  have k₃ : y₃.regs nn = n ∧ y₃.regs pL = PL ∧ y₃.regs two = 2 ∧ y₃.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;>
      wram_simp [k₂n, k₂p, k₂t]
    rw [g₂ _ (by decide)]; subst hx₂; wram_simp
    rw [g₁ _ (by decide)]; subst hx₁; wram_simp [hone]
  obtain ⟨k₃n, k₃p, k₃t, k₃o⟩ := k₃
  obtain ⟨hQF, -, -, hQk, -, hQrows, -, -⟩ := hST₃'
  obtain ⟨PR, hPR⟩ : ∃ p, y₃.mem (Q + 3) = p := ⟨_, rfl⟩
  have hQrows' : WordsAt y₃.mem PR (elimState L).pivotRows F₃ := hPR ▸ hQrows
  have hrr : (elimState L).pivotRows.length = blockRank Us ⟨i, hi⟩ :=
    (length_basisF L).symm
  have hf₅ : Fits w (Q + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (Q + 2 + 1) := hfit.of_le (by omega)
  -- 4. the vectors at the pivot rows
  wram_exec [hQ, hF₃, k₃t, hQk, k₃o, hPR, k₃p, k₃n]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have hmF₄ : ∀ a < f, x₄.mem a = x.mem a := fun a ha => by
    rw [em₄, hmF₃ a (by omega), hmF₂ a (by omega), hmF₁ a (by omega)]
  have hL₄ : VecListAt w x₄.mem PL L.get F₃ :=
    Proj.vecListAt_mono (hL.mono_mem hmF₄) (by omega)
  have hQ₄ : WordsAt x₄.mem PR (elimState L).pivotRows F₃ :=
    hQrows'.mono_mem (m' := x₄.mem) fun a ha => by rw [em₄]
  have hpr : (elimState L).pivotRows.length ≤ n :=
    (length_pivotRows_le L).trans (Nat.min_le_right _ _)
  wram_call (Select.exec (x₄.comap (natBank (k := 12) (n := 170) (by norm_num)))
    (P := PL + 2) (Q := PR) (N := (elimState L).pivotRows.length) (H := n) (f := F₃)
    (by show x₄.regs slPp = PL + 2; subst hx₄; wram_simp)
    (by show x₄.regs slProw = PR; subst hx₄; wram_simp)
    (by show x₄.regs slCnt = (elimState L).pivotRows.length; subst hx₄; wram_simp)
    (by show x₄.regs slHn = n; subst hx₄; wram_simp)
    (by show x₄.regs slFrontier = F₃; subst hx₄; wram_simp)
    (by
      show ∀ e < (elimState L).pivotRows.length, PR + e < F₃ ∧ PL + 2 + x₄.mem (PR + e) < F₃
      intro e he
      have h := basisF_rd hL₄ hQ₄ e he
      exact ⟨by omega, by omega⟩)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hfr₄, hh₄₁, hh₄₂, hcells₄, hmem₄⟩, hout₄⟩
  have hres₄' : y₄.regs slRes = F₃ := hres₄
  have hfr₄' : y₄.regs slFrontier = F₃ + 2 + (elimState L).pivotRows.length := hfr₄
  have hB₄ : VecListAt w y₄.mem F₃ (basisF L).get (F₃ + 2 + (elimState L).pivotRows.length) :=
    basisF_at hL₄ hQ₄ (fun a ha => by rw [hmem₄ a ha]) (by omega) le_rfl hh₄₁ hh₄₂
      (fun e he => hcells₄ e he)
  have g₄ : ∀ q : Fin 170, 12 ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  wram_exec [hres₄', hfr₄']
  -- 5. the postcondition
  have hal₂ : ClearDenomsW.alloc L.length n β ≤ ClearDenomsW.alloc N n β := hcdA
  have hft : frontTime n N β = Gather.time (N * n) + ClearDenomsW.time N n β +
      BareissElimColsW.time N n n (elimBits n N β) + Select.time n + 60 := rfl
  have hGt : Gather.time (L.length * n) ≤ Gather.time (N * n) := by
    unfold Gather.time; omega
  have hSt : Select.time (elimState L).pivotRows.length ≤ Select.time n := by
    unfold Select.time; omega
  have hCt : ClearDenomsW.time L.length n β ≤ ClearDenomsW.time N n β :=
    clearDenomsW_time_mono hLN le_rfl le_rfl
  have hBt : BareissElimColsW.time L.length n n
      (Nat.log 2 (stageEntryBound L.length n (2 ^ ((n + 1) * β))) + 1) ≤
      BareissElimColsW.time N n n (elimBits n N β) :=
    bareissElimColsW_time_mono hLN le_rfl le_rfl
      (Nat.succ_le_succ (Nat.log_mono_right (stageEntryBound_mono' hLN le_rfl le_rfl)))
  refine ⟨?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_⟩
  · have hCt' : ClearDenomsW.time (rowTable L).numRows (rowTable L).numCols β ≤
        ClearDenomsW.time N n β := hCt
    have hBt' : BareissElimColsW.time (clearDenoms (rowTable L)).numRows
        (clearDenoms (rowTable L)).numCols n
        (Nat.log 2 (stageEntryBound (clearDenoms (rowTable L)).numRows
          (clearDenoms (rowTable L)).numCols (2 ^ ((n + 1) * β))) + 1) ≤
        BareissElimColsW.time N n n (elimBits n N β) := hBt
    omega
  · wram_simp
    exact hB₄
  · wram_simp
    rw [g₄ rr (by decide)]
    subst hx₄; wram_simp
    exact hrr
  · wram_simp
    rw [hmem₄ a (by omega), em₄, hmF₃ a (by omega), hmF₂ a (by omega), hmF₁ a ha]
  · have nb : ∀ j : Fin 170, j.val < 140 → q ≠ j := fun j hj => RatVec.fin_ne_of_lt hq hj
    have a₀ : q ≠ gPp := nb _ (by decide)
    have a₁ : q ≠ gCnt := nb _ (by decide)
    have a₂ : q ≠ gWd := nb _ (by decide)
    have a₃ : q ≠ gTr := nb _ (by decide)
    have a₄ : q ≠ gH1 := nb _ (by decide)
    have a₅ : q ≠ gH2 := nb _ (by decide)
    have a₆ : q ≠ gFrontier := nb _ (by decide)
    have a₇ : q ≠ cdPm := nb _ (by decide)
    have a₈ : q ≠ cdBeta := nb _ (by decide)
    have a₉ : q ≠ cdHalf := nb _ (by decide)
    have a₁₀ : q ≠ cdFrontier := nb _ (by decide)
    have a₁₁ : q ≠ bePtab := nb _ (by decide)
    have a₁₂ : q ≠ beLim := nb _ (by decide)
    have a₁₃ : q ≠ beBeta := nb _ (by decide)
    have a₁₄ : q ≠ beHalf := nb _ (by decide)
    have a₁₅ : q ≠ beFrontier := nb _ (by decide)
    wram_simp
    rw [g₄ q (by omega)]
    subst hx₄; wram_simp
    rw [g₃ q (by omega)]
    subst hx₃; wram_simp
    rw [g₂ q (by omega)]
    subst hx₂; wram_simp
    rw [g₁ q (by omega)]
    subst hx₁; wram_simp

/-- The middle part of a block: the coordinates of the basis vectors (`Coord`), as a chain, and
the chain as an array (`ChainToArray`). -/
def mid : Code .standard 170 := ram[
  coCt ← ct; coBb ← bbp; coCnt ← rr; coDd ← dd; coBeta ← beta; coHalf ← half;
  coFrontier ← frontier;
  ⟪Coord.program.rename (natBank (by norm_num))⟫;
  chead ← coHead; frontier ← coFrontier;
  caHd ← chead; caCnt ← rr; caFrontier ← frontier;
  ⟪ChainToArray.program.rename (natBank (by norm_num))⟫;
  ca ← caRes; frontier ← caFrontier ]

/-- The instruction bound of `mid`, for at most `n` basis vectors. -/
def midTime (n d β : ℕ) : ℕ := Coord.time n d β n + ChainToArray.time n + 20

/-- The cells allocated by `mid`. -/
def midAlloc (n d β : ℕ) : ℕ := Coord.alloc n d β n + n

/-- **The middle part of a block.** -/
theorem mid_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {BV B : List (Vec n)} {β F pC pB : ℕ}
    (hBn : B.length ≤ n) (hct : RatTableAt w x.mem pC (colTable BV) F)
    (hbb : VecListAt w x.mem pB B.get F)
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hB : ∀ v ∈ B, ∀ j, ratBits (v j) ≤ β)
    (hct' : x.regs ct = pC) (hbb' : x.regs bbp = pB) (hrr : x.regs rr = B.length)
    (hdd : x.regs dd = BV.length) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hF : x.regs frontier = F) (hfit : Fits w (F + midAlloc n BV.length β + 1)) :
    ∃ y, ExecWithin w mid x y (midTime n BV.length β) ∧
      y.regs ca + B.length ≤ y.regs frontier ∧ F ≤ y.regs ca ∧
      (∀ (j : ℕ) (hj : j < B.length),
        VecAt w y.mem (y.mem (y.regs ca + j)) (coordsF BV (B.get ⟨j, hj⟩)) (y.regs frontier)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + midAlloc n BV.length β ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 170, 140 ≤ q.val → q ≠ chead → q ≠ ca → q ≠ frontier → y.regs q = x.regs q := by
  have hma : midAlloc n BV.length β = Coord.alloc n BV.length β n + n := rfl
  have hcA : Coord.alloc n BV.length β B.length ≤ Coord.alloc n BV.length β n := by
    unfold Coord.alloc; exact Nat.mul_le_mul_right _ hBn
  unfold mid
  wram_exec [hct', hbb', hrr, hdd, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (Coord.exec hw (x₁.comap (natBank (k := 140) (n := 170) (by norm_num)))
    (BV := BV) (B := B) (β := β) (f := F)
    (by show RatTableAt w x₁.mem (x₁.regs coCt) (colTable BV) F
        rw [em₁, show x₁.regs coCt = pC by subst hx₁; wram_simp]; exact hct)
    (by show VecListAt w x₁.mem (x₁.regs coBb) B.get F
        rw [em₁, show x₁.regs coBb = pB by subst hx₁; wram_simp]; exact hbb)
    hBV hB
    (by show x₁.regs coCnt = B.length; subst hx₁; wram_simp)
    (by show x₁.regs coDd = BV.length; subst hx₁; wram_simp)
    (by show x₁.regs coBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs coHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs coFrontier = F; subst hx₁; wram_simp)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hlo₁, hhi₁, ⟨v, hch₁, hvec₁⟩, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs coFrontier = F' := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ h, y₁.regs coHead = h := ⟨_, rfl⟩
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + Coord.alloc n BV.length β B.length := hF₁ ▸ hhi₁
  have hch₁' : ChainAt y₁.mem B.length H₁ v F₁ := by rw [← hF₁, ← hH₁]; exact hch₁
  have hvec₁' : ∀ (j : ℕ) (hj : j < B.length),
      VecAt w y₁.mem (v j) (coordsF BV (B.get ⟨j, hj⟩)) F₁ := fun j hj => hF₁ ▸ hvec₁ j hj
  have hmF₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 170, 140 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁rr : y₁.regs rr = B.length := by
    rw [g₁ rr (by decide)]; subst hx₁; wram_simp [hrr]
  wram_exec [hH₁, hF₁, k₁rr]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ChainToArray.exec (x₂.comap (natBank (k := 10) (n := 170) (by norm_num)))
    (v := v) (h := H₁) (N := B.length) (f := F₁)
    (by show x₂.regs caHd = H₁; subst hx₂; wram_simp)
    (by show x₂.regs caCnt = B.length; subst hx₂; wram_simp)
    (by show x₂.regs caFrontier = F₁; subst hx₂; wram_simp)
    (by show ChainAt x₂.mem B.length H₁ v F₁; rw [em₂]; exact hch₁')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hfr₂, hcells₂, hmem₂⟩, hout₂⟩
  have hres₂' : y₂.regs caRes = F₁ := hres₂
  have hfr₂' : y₂.regs caFrontier = F₁ + B.length := hfr₂
  have hmF₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 170, 10 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  wram_exec [hres₂', hfr₂']
  have hct2 : Coord.time n BV.length β B.length ≤ Coord.time n BV.length β n := by
    unfold Coord.time; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hBn) _
  have hcat : ChainToArray.time B.length ≤ ChainToArray.time n := by
    unfold ChainToArray.time; omega
  refine ⟨?_, ?_, ?_, fun j hj => ?_, ?_, ?_, fun a ha => ?_, fun q hq h₁ h₂ h₃ => ?_⟩
  · unfold midTime; omega
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hcells₂ j hj]
    exact ((hvec₁' j hj).mono_mem hmF₂).mono (by omega)
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hmF₂ a (by omega), hmF₁ a ha]
  · have nb : ∀ j : Fin 170, j.val < 140 → q ≠ j := fun j hj => RatVec.fin_ne_of_lt hq hj
    have a₀ : q ≠ caHd := nb _ (by decide)
    have a₁ : q ≠ caCnt := nb _ (by decide)
    have a₂ : q ≠ caFrontier := nb _ (by decide)
    have a₃ : q ≠ coCt := nb _ (by decide)
    have a₄ : q ≠ coBb := nb _ (by decide)
    have a₅ : q ≠ coCnt := nb _ (by decide)
    have a₆ : q ≠ coDd := nb _ (by decide)
    have a₇ : q ≠ coBeta := nb _ (by decide)
    have a₈ : q ≠ coHalf := nb _ (by decide)
    have a₉ : q ≠ coFrontier := nb _ (by decide)
    wram_simp
    rw [g₂ q (by omega)]
    subst hx₂; wram_simp
    rw [g₁ q hq]
    subst hx₁; wram_simp

/-- The last part of a block: the one-row inclusion table (`Gather` on the coordinate vectors), its
cleared integer table `Dᵢ Cᵢ` (`ClearDenomsW`), the block record `Bᵢ, Dᵢ Cᵢ, rᵢ, offᵢ` and a node
pushing it onto the chain of records; then `off += rᵢ` and `i += 1`. -/
def back : Code .standard 170 := ram[
  dr ← dd * rr; gPp ← ca; gCnt ← dr; gWd ← rr; gTr ← one; gH1 ← one; gH2 ← dr;
  gFrontier ← frontier;
  ⟪Gather.program.rename (natBank (by norm_num))⟫;
  ir ← gRes; frontier ← gFrontier;
  cdPm ← ir; cdBeta ← beta; cdHalf ← half; cdFrontier ← frontier;
  ⟪ClearDenomsW.program.rename (natBank (by norm_num))⟫;
  it2 ← cdRes; frontier ← cdFrontier;
  t ← frontier; *t ← bbp; t ← t + one; *t ← it2; t ← t + one; *t ← rr; t ← t + one; *t ← off;
  s ← frontier; t ← t + one; *t ← s; t ← t + one; *t ← rhead; t ← t - one; rhead ← t;
  t ← t + two; frontier ← t; off ← off + rr; bi ← bi + one ]

/-- The instruction bound of `back`. -/
def backTime (n d β : ℕ) : ℕ :=
  Gather.time (d * n) + ClearDenomsW.time 1 (d * n) (coordBits n d β) + 40

/-- The cells allocated by `back`. -/
def backAlloc (n d β : ℕ) : ℕ := (2 + d * n) + ClearDenomsW.alloc 1 (d * n) (coordBits n d β) + 6

/-- **The last part of a block.** -/
theorem back_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {BV : List (Vec n)}
    {Us : List (List (Vec n))} {i β F CA BB O H : ℕ} (hi : i < Us.length)
    (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hUs : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hCA : CA + blockRank Us ⟨i, hi⟩ ≤ F)
    (hvec : ∀ (j : ℕ) (hj : j < blockRank Us ⟨i, hi⟩), VecAt w x.mem (x.mem (CA + j))
      (coordsF BV ((blockBasis Us ⟨i, hi⟩).get ⟨j, hj⟩)) F)
    (hbb : VecListAt w x.mem BB (blockBasis Us ⟨i, hi⟩).get F)
    (hca : x.regs ca = CA) (hrr : x.regs rr = blockRank Us ⟨i, hi⟩)
    (hdd : x.regs dd = BV.length) (hbbp : x.regs bbp = BB) (hoff : x.regs off = O)
    (hrh : x.regs rhead = H) (hbi : x.regs bi = i) (hone : x.regs one = 1)
    (htwo : x.regs two = 2) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hF : x.regs frontier = F) (hfit : Fits w (F + backAlloc n BV.length β + 1))
    (hfO : Fits w (O + blockRank Us ⟨i, hi⟩)) (hfi : Fits w (i + 1)) :
    ∃ y, ExecWithin w back x y (backTime n BV.length β) ∧
      ∃ F₃, F ≤ F₃ ∧ y.regs frontier = F₃ + 6 ∧ F₃ + 6 ≤ F + backAlloc n BV.length β ∧
        y.mem F₃ = BB ∧
        IntTableAt w y.mem (y.mem (F₃ + 1)) (clearDenoms (inclTab BV Us ⟨i, hi⟩)) (F₃ + 6) ∧
        y.mem (F₃ + 2) = blockRank Us ⟨i, hi⟩ ∧ y.mem (F₃ + 3) = O ∧
        y.mem (F₃ + 4) = F₃ ∧ y.mem (F₃ + 5) = H ∧ y.regs rhead = F₃ + 4 ∧
        y.regs off = O + blockRank Us ⟨i, hi⟩ ∧ y.regs bi = i + 1 ∧
        VecListAt w y.mem BB (blockBasis Us ⟨i, hi⟩).get (F₃ + 6) ∧
        (∀ a < F, y.mem a = x.mem a) ∧
        ∀ q : Fin 170, 140 ≤ q.val → q ≠ dr → q ≠ ir → q ≠ it2 → q ≠ t → q ≠ s →
          q ≠ rhead → q ≠ frontier → q ≠ off → q ≠ bi → y.regs q = x.regs q := by
  set r := blockRank Us ⟨i, hi⟩ with hrdef
  have hrn : r ≤ n := blockRank_le_n _
  have hdr : BV.length * r ≤ BV.length * n := Nat.mul_le_mul_left _ hrn
  have hba : backAlloc n BV.length β = (2 + BV.length * n) +
      ClearDenomsW.alloc 1 (BV.length * n) (coordBits n BV.length β) + 6 := rfl
  have hcA : ClearDenomsW.alloc 1 (BV.length * r) (coordBits n BV.length β) ≤
      ClearDenomsW.alloc 1 (BV.length * n) (coordBits n BV.length β) :=
    clearDenomsW_alloc_mono le_rfl hdr le_rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₀ : Fits w (BV.length * r) := hfit.of_le (by omega)
  have hCA' : ∀ j < r, VecAt w x.mem (x.mem (CA + j))
      (coordsF BV (if h : j < r then (blockBasis Us ⟨i, hi⟩).get ⟨j, h⟩ else 0)) F := by
    intro j hj
    simp only [hj, ↓reduceDIte]
    exact hvec j hj
  unfold back
  -- 1. the inclusion table
  wram_exec [hdd, hrr, hca, hone, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (Gather.exec (x₁.comap (natBank (k := 16) (n := 170) (by norm_num)))
    (P := CA) (N := BV.length * r) (W := r) (b := 1) (H₁ := 1) (H₂ := BV.length * r) (f := F)
    (by show x₁.regs gPp = CA; subst hx₁; wram_simp)
    (by show x₁.regs gCnt = BV.length * r; subst hx₁; wram_simp)
    (by show x₁.regs gWd = r; subst hx₁; wram_simp)
    (by show x₁.regs gTr = 1; subst hx₁; wram_simp)
    (by show x₁.regs gH1 = 1; subst hx₁; wram_simp)
    (by show x₁.regs gH2 = BV.length * r; subst hx₁; wram_simp)
    (by show x₁.regs gFrontier = F; subst hx₁; wram_simp)
    (by
      show ∀ e < BV.length * r, CA + Gather.vIdx 1 r e < F ∧
        x₁.mem (CA + Gather.vIdx 1 r e) + 1 + Gather.cIdx 1 r e < F
      rw [em₁]
      exact inclTab_rd (K := BV.length) hCA hCA' le_rfl)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hfr₁, hh₁, hh₂, hcells₁, hmem₁, -, -, -, -⟩,
      hout₁⟩
  have hres₁' : y₁.regs gRes = F := hres₁
  have hfr₁' : y₁.regs gFrontier = F + 2 + BV.length * r := hfr₁
  have hmF₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hIR : RatTableAt w y₁.mem F (inclTab BV Us ⟨i, hi⟩) (F + 2 + BV.length * r) :=
    inclTab_at ⟨i, hi⟩ hCA' (fun a ha => hmF₁ a ha) (by omega) le_rfl hh₁ hh₂
      (fun e he => by rw [hcells₁ e he, em₁])
  have g₁ : ∀ q : Fin 170, 16 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hbeta, hhalf]
  obtain ⟨k₁b, k₁h⟩ := k₁
  -- 2. its cleared integer table
  wram_exec [hres₁', hfr₁', k₁b, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hIb : ∀ a < (inclTab BV Us ⟨i, hi⟩).numRows, ∀ e < (inclTab BV Us ⟨i, hi⟩).numCols,
      ((inclTab BV Us ⟨i, hi⟩).entry a e).num.natAbs ≤ 2 ^ coordBits n BV.length β ∧
        ((inclTab BV Us ⟨i, hi⟩).entry a e).den ≤ 2 ^ coordBits n BV.length β := by
    intro a ha e he
    have h := inclTab_num_den_le hBV hUs ⟨i, hi⟩ ⟨a, ha⟩ ⟨e, he⟩
    rw [RatTable.toMatrix_apply] at h
    exact h
  have hcA' : ClearDenomsW.alloc (inclTab BV Us ⟨i, hi⟩).numRows (inclTab BV Us ⟨i, hi⟩).numCols
      (coordBits n BV.length β) ≤
      ClearDenomsW.alloc 1 (BV.length * n) (coordBits n BV.length β) := hcA
  wram_call (ClearDenomsW.exec hw (x₂.comap (natBank (k := 58) (n := 170) (by norm_num)))
    (M := inclTab BV Us ⟨i, hi⟩) (b := coordBits n BV.length β) (f := F + 2 + BV.length * r)
    (by show x₂.regs cdBeta = radix w; subst hx₂; wram_simp [k₁b])
    (by show x₂.regs cdHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs cdFrontier = F + 2 + BV.length * r; subst hx₂; wram_simp [hfr₁'])
    (by show RatTableAt w x₂.mem (x₂.regs cdPm) (inclTab BV Us ⟨i, hi⟩) (F + 2 + BV.length * r)
        rw [em₂, show x₂.regs cdPm = F by subst hx₂; wram_simp [hres₁']]
        exact hIR)
    hIb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hIT₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₂.regs cdFrontier = F' := ⟨_, rfl⟩
  have hres₂' : y₂.regs cdRes = F + 2 + BV.length * r := hres₂
  have hIT₂' : IntTableAt w y₂.mem (F + 2 + BV.length * r) (clearDenoms (inclTab BV Us ⟨i, hi⟩))
      F₃ := hF₃ ▸ hIT₂
  have hlo₂' : F + 2 + BV.length * r ≤ F₃ := hF₃ ▸ hlo₂
  have hhi₂' : F₃ ≤ F + 2 + BV.length * r +
      ClearDenomsW.alloc 1 (BV.length * r) (coordBits n BV.length β) := hF₃ ▸ hhi₂
  have hmF₂ : ∀ a < F + 2 + BV.length * r, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 170, 58 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs bbp = BB ∧ y₂.regs rr = r ∧ y₂.regs off = O ∧ y₂.regs rhead = H ∧
      y₂.regs one = 1 ∧ y₂.regs two = 2 ∧ y₂.regs bi = i := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;> wram_simp <;>
      rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hbbp, hrr, hoff, hrh, hone, htwo, hbi]
  obtain ⟨k₂bb, k₂rr, k₂off, k₂rh, k₂one, k₂two, k₂bi⟩ := k₂
  have hf₃ : Fits w (F₃ + 6) := hfit.of_le (by omega)
  have hf₃' : Fits w (F₃ + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₃'' : Fits w (F₃ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₃''' : Fits w (F₃ + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₃'''' : Fits w (F₃ + 1 + 1) := hfit.of_le (by omega)
  have hf₃₁ : Fits w (F₃ + 1) := hfit.of_le (by omega)
  have hf₃₂ : Fits w (F₃ + 1 + 1 + 1 + 1 + 1 - 1 + 2) := hfit.of_le (by omega)
  -- 3. the record and the node
  wram_exec [hres₂', hF₃, k₂bb, k₂one, k₂rr, k₂off, k₂rh, k₂two, k₂bi]
  have hbt : Gather.time (BV.length * r) ≤ Gather.time (BV.length * n) := by
    unfold Gather.time; omega
  have hct : ClearDenomsW.time (inclTab BV Us ⟨i, hi⟩).numRows (inclTab BV Us ⟨i, hi⟩).numCols
      (coordBits n BV.length β) ≤ ClearDenomsW.time 1 (BV.length * n) (coordBits n BV.length β) :=
    clearDenomsW_time_mono le_rfl hdr le_rfl
  refine ⟨by unfold backTime; omega, F₃, by omega, by wram_simp, by omega, ?_, ?_, ?_, ?_,
    ?_, ?_, by wram_simp, by wram_simp, by wram_simp, ?_, fun a ha => ?_,
    fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_⟩
  · wram_simp
  · wram_simp
    refine (hIT₂'.mono_mem fun a ha => ?_).mono (by omega)
    simp only [Function.update_apply]
    split_ifs <;> omega
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
    refine Proj.vecListAt_mono (hbb.mono_mem fun a ha => ?_) (by omega)
    simp only [Function.update_apply]
    split_ifs <;> (try omega)
    rw [hmF₂ a (by omega), hmF₁ a ha]
  · have e1 : a ≠ F₃ := by omega
    have e2 : a ≠ F₃ + 1 := by omega
    have e3 : a ≠ F₃ + 1 + 1 := by omega
    have e4 : a ≠ F₃ + 1 + 1 + 1 := by omega
    have e5 : a ≠ F₃ + 1 + 1 + 1 + 1 := by omega
    have e6 : a ≠ F₃ + 1 + 1 + 1 + 1 + 1 := by omega
    wram_simp
    rw [hmF₂ a (by omega), hmF₁ a ha]
  · have nb : ∀ j : Fin 170, j.val < 140 → q ≠ j := fun j hj => RatVec.fin_ne_of_lt hq hj
    have a₀ : q ≠ gPp := nb _ (by decide)
    have a₁ : q ≠ gCnt := nb _ (by decide)
    have a₂ : q ≠ gWd := nb _ (by decide)
    have a₃ : q ≠ gTr := nb _ (by decide)
    have a₄ : q ≠ gH1 := nb _ (by decide)
    have a₅ : q ≠ gH2 := nb _ (by decide)
    have a₆ : q ≠ gFrontier := nb _ (by decide)
    have a₇ : q ≠ cdPm := nb _ (by decide)
    have a₈ : q ≠ cdBeta := nb _ (by decide)
    have a₉ : q ≠ cdHalf := nb _ (by decide)
    have a₁₀ : q ≠ cdFrontier := nb _ (by decide)
    wram_simp
    rw [g₂ q (by omega)]
    subst hx₂; wram_simp
    rw [g₁ q (by omega)]
    subst hx₁; wram_simp

/-- **One block.** -/
def body : Code .standard 170 := ram[ ⟪front⟫; ⟪mid⟫; ⟪back⟫ ]

/-- The instruction bound of one block. -/
def blockTime (n d N β : ℕ) : ℕ := frontTime n N β + midTime n d β + backTime n d β

/-- The cells allocated by one block. -/
def blockAlloc (n d N β : ℕ) : ℕ := frontAlloc n N β + midAlloc n d β + backAlloc n d β

end Block

/-- **A block record** at `p`, for block `i`: the cells `p, …, p + 3` hold a pointer to the basis
`Bᵢ` (`VecListAt`), a pointer to the integer inclusion matrix `Dᵢ Cᵢ` (the cleared inclusion
table, `IntTableAt`), the rank `rᵢ` and the offset `offᵢ`, all below `F`. -/
def BlockRecAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (BV : List (Vec n)) (Us : List (List (Vec n)))
    (i : Fin Us.length) (F : ℕ) : Prop :=
  p + 3 < F ∧ VecListAt w m (m p) (blockBasis Us i).get F ∧
    IntTableAt w m (m (p + 1)) (clearDenoms (inclTab BV Us i)) F ∧
    m (p + 2) = blockRank Us i ∧ m (p + 3) = blockOff Us i

/-- **Frame.** A block record below `F` stays valid when memory below `F` is unchanged. -/
theorem BlockRecAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p F : ℕ} {BV : List (Vec n)}
    {Us : List (List (Vec n))} {i : Fin Us.length} (h : BlockRecAt w m p BV Us i F)
    (hm : ∀ a < F, m' a = m a) : BlockRecAt w m' p BV Us i F := by
  obtain ⟨hp, hB, hT, hr, ho⟩ := h
  refine ⟨hp, ?_, ?_, by rw [hm _ (by omega), hr], by rw [hm _ (by omega), ho]⟩
  · rw [hm p (by omega)]; exact hB.mono_mem hm
  · rw [hm (p + 1) (by omega)]; exact hT.mono_mem hm

/-- Raising the bound keeps a block record valid. -/
theorem BlockRecAt.mono {w : ℕ} {m : ℕ → ℕ} {p F F' : ℕ} {BV : List (Vec n)}
    {Us : List (List (Vec n))} {i : Fin Us.length} (h : BlockRecAt w m p BV Us i F)
    (hF : F ≤ F') : BlockRecAt w m p BV Us i F' := by
  obtain ⟨hp, hB, hT, hr, ho⟩ := h
  exact ⟨by omega, Proj.vecListAt_mono hB hF, hT.mono hF, hr, ho⟩

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

namespace Block

/-- The invariant of the loop over the blocks after `i` blocks, for the data `x₀` at its start,
the initial frontier `f` and the cells `A` allocated by a block: the input registers, the
constants, `bi = i`, `off = offᵢ`, the frontier, the chain of the `i` block records, and memory
below `f`. -/
def Inv (w : ℕ) (x₀ : Data 170) (BV : List (Vec n)) (Us : List (List (Vec n))) (f A i : ℕ)
    (y : Data 170) : Prop :=
  (∀ q : Fin 170, 140 ≤ q.val → q.val < 147 → y.regs q = x₀.regs q) ∧
  y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs bi = i ∧
  y.regs off = blockOff Us i ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + i * A ∧
  (∃ rp : ℕ → ℕ, ChainAt y.mem i (y.regs rhead) rp (y.regs frontier) ∧
    ∀ (j : ℕ), j < i → ∀ (hj' : j < Us.length),
      BlockRecAt w y.mem (rp j) BV Us ⟨j, hj'⟩ (y.regs frontier)) ∧
  (∀ a < f, y.mem a = x₀.mem a)

/-- `n ≤ blockAlloc`. -/
theorem le_blockAlloc (n d N β : ℕ) : n + 1 ≤ blockAlloc n d N β := by
  unfold blockAlloc frontAlloc; omega

/-- **One block, as a round of the loop.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 170) {BV : List (Vec n)}
    {Us : List (List (Vec n))} {N β f pU : ℕ}
    (hUs : VecListListAt w x₀.mem pU Us f) (hct : RatTableAt w x₀.mem (x₀.regs ct) (colTable BV) f)
    (hN : ∀ L ∈ Us, L.length ≤ N) (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hb : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hpUs : x₀.regs pUs = pU) (hnn : x₀.regs nn = n) (hdd : x₀.regs dd = BV.length)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hfit : Fits w (f + Us.length * blockAlloc n BV.length N β + 1)) (y : Data 170)
    (hy : Inv w x₀ BV Us f (blockAlloc n BV.length N β) (y.regs bi) y)
    (hlt : y.regs bi < Us.length) :
    ∃ z, ExecWithin w body y z (blockTime n BV.length N β) ∧
      Inv w x₀ BV Us f (blockAlloc n BV.length N β) (y.regs bi + 1) z ∧
      z.regs bi = y.regs bi + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs bi = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hregs, hone, htwo, hzero, hbi, hoff, hF0, hF1, ⟨rp, hch, hrec⟩, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF1 hch hrec
  obtain ⟨H, hH⟩ : ∃ h, y.regs rhead = h := ⟨_, rfl⟩
  rw [hH] at hch
  obtain ⟨pC, hpC⟩ : ∃ p, x₀.regs ct = p := ⟨_, rfl⟩
  rw [hpC] at hct
  have r_pUs : y.regs pUs = pU := by rw [hregs pUs (by decide) (by decide), hpUs]
  have r_ct : y.regs ct = pC := by rw [hregs ct (by decide) (by decide), hpC]
  have r_nn : y.regs nn = n := by rw [hregs nn (by decide) (by decide), hnn]
  have r_dd : y.regs dd = BV.length := by rw [hregs dd (by decide) (by decide), hdd]
  have r_beta : y.regs beta = radix w := by rw [hregs beta (by decide) (by decide), hbeta]
  have r_half : y.regs half = w / 2 := by rw [hregs half (by decide) (by decide), hhalf]
  have hA : blockAlloc n BV.length N β = frontAlloc n N β + midAlloc n BV.length β +
      backAlloc n BV.length β := rfl
  have hiA : (i + 1) * blockAlloc n BV.length N β ≤ Us.length * blockAlloc n BV.length N β :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (i + 1) * blockAlloc n BV.length N β = i * blockAlloc n BV.length N β +
      blockAlloc n BV.length N β := Nat.succ_mul _ _
  have hUsy : VecListListAt w y.mem pU Us f := hUs.mono_mem hmem
  have hcty : RatTableAt w y.mem pC (colTable BV) F := (hct.mono_mem hmem).mono hF0
  unfold body
  refine WP.exists_execWithin ?_
  wram_exec
  -- 1. the basis
  wram_call (front_exec hw y (Us := Us) (i := i) (N := N) (β := β) (f := f) (F := F) hlt hUsy
    hF0 hN hb r_pUs hi r_nn hone htwo hzero r_beta r_half hFr (hfit.of_le (by omega)))
    with y₁ ⟨hB₁, hrr₁, hlo₁, hhi₁, hmem₁, hregs₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨BB, hBB⟩ : ∃ p, y₁.regs bbp = p := ⟨_, rfl⟩
  rw [hF₁] at hlo₁ hhi₁
  rw [hF₁, hBB] at hB₁
  have k₁ : ∀ q : Fin 170, 140 ≤ q.val → q.val < 147 → y₁.regs q = y.regs q := by
    intro q hq hq'
    apply hregs₁ q hq <;> (intro h; subst h; simp at hq')
  -- 2. the coordinates
  have hBn : (blockBasis Us ⟨i, hlt⟩).length ≤ n := blockRank_le_n _
  have hBb : ∀ v ∈ blockBasis Us ⟨i, hlt⟩, ∀ j, ratBits (v j) ≤ β :=
    fun v hv j => hb _ (List.get_mem _ _) v (mem_of_mem_blockBasis _ hv) j
  wram_exec
  wram_call (mid_exec hw y₁ (BV := BV) (B := blockBasis Us ⟨i, hlt⟩) (β := β) (F := F₁) (pC := pC)
    (pB := BB) hBn ((hcty.mono_mem fun a ha => hmem₁ a ha).mono hlo₁) hB₁ hBV hBb
    (by rw [k₁ ct (by decide) (by decide), r_ct]) hBB hrr₁
    (by rw [k₁ dd (by decide) (by decide), r_dd])
    (by rw [k₁ beta (by decide) (by decide), r_beta])
    (by rw [k₁ half (by decide) (by decide), r_half]) hF₁ (hfit.of_le (by omega)))
    with y₂ ⟨hCA₂, hCAlo₂, hvec₂, hlo₂, hhi₂, hmem₂, hregs₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨CA, hCA⟩ : ∃ p, y₂.regs ca = p := ⟨_, rfl⟩
  rw [hF₂, hCA] at hCA₂ hvec₂
  rw [hF₂] at hlo₂ hhi₂
  rw [hCA] at hCAlo₂
  -- registers after the middle part
  have k₂ : ∀ q : Fin 170, 140 ≤ q.val → q ≠ chead → q ≠ ca → q ≠ frontier →
      y₂.regs q = y₁.regs q := hregs₂
  have hB₂ : VecListAt w y₂.mem BB (blockBasis Us ⟨i, hlt⟩).get F₂ :=
    Proj.vecListAt_mono (hB₁.mono_mem fun a ha => hmem₂ a ha) hlo₂
  have e₂ : ∀ q : Fin 170, 140 ≤ q.val → q.val < 147 → y₂.regs q = y.regs q := by
    intro q hq hq'
    rw [k₂ q hq (by intro h; subst h; simp at hq') (by intro h; subst h; simp at hq')
      (by intro h; subst h; simp at hq'), k₁ q hq hq']
  have y₂rr : y₂.regs rr = blockRank Us ⟨i, hlt⟩ := by
    rw [k₂ rr (by decide) (by decide) (by decide) (by decide), hrr₁]
  have y₂bbp : y₂.regs bbp = BB := by
    rw [k₂ bbp (by decide) (by decide) (by decide) (by decide), hBB]
  have y₂q : ∀ q : Fin 170, q = off ∨ q = rhead ∨ q = bi ∨ q = one ∨ q = two ∨ q = zero →
      y₂.regs q = y.regs q := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [k₂ _ (by decide) (by decide) (by decide) (by decide),
        hregs₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)]
  -- 3. the record
  have hO : blockOff Us i + blockRank Us ⟨i, hlt⟩ ≤ Us.length * n := by
    rw [← blockOff_succ hlt]
    calc blockOff Us (i + 1) ≤ blockOff Us Us.length := blockOff_mono (by omega)
      _ = rankSum Us := blockOff_length
      _ ≤ Us.length * n := rankSum_le_mul
  have hsn : Us.length * n ≤ Us.length * blockAlloc n BV.length N β :=
    Nat.mul_le_mul_left _ (by have := le_blockAlloc n BV.length N β; omega)
  have hs1 : Us.length ≤ Us.length * blockAlloc n BV.length N β :=
    Nat.le_mul_of_pos_right _ (by have := le_blockAlloc n BV.length N β; omega)
  wram_call (back_exec hw y₂ (BV := BV) (Us := Us) (i := i) (β := β) (F := F₂) (CA := CA)
    (BB := BB) (O := blockOff Us i) (H := H) hlt hBV hb hCA₂ hvec₂ hB₂ hCA y₂rr
    (by rw [e₂ dd (by decide) (by decide), r_dd]) y₂bbp
    (by rw [y₂q off (by simp), hoff]) (by rw [y₂q rhead (by simp), hH])
    (by rw [y₂q bi (by simp), hi]) (by rw [y₂q one (by simp), hone])
    (by rw [y₂q two (by simp), htwo]) (by rw [e₂ beta (by decide) (by decide), r_beta])
    (by rw [e₂ half (by decide) (by decide), r_half]) hF₂ (hfit.of_le (by omega))
    (hfit.of_le (by omega)) (hfit.of_le (by omega)))
    with y₃ ⟨F₃, hlo₃, hfr₃, hhi₃, hc₀, hIT₃, hc₂, hc₃, hc₄, hc₅, hrh₃, hoff₃, hbi₃, hB₃, hmem₃,
      hregs₃⟩
  -- 4. the invariant
  have hmF : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hmem₃ a (by omega), hmem₂ a (by omega), hmem₁ a ha]
  have k₃ : ∀ q : Fin 170, 140 ≤ q.val → q.val < 147 → y₃.regs q = y.regs q := by
    intro q hq hq'
    rw [hregs₃ q hq (by intro h; subst h; simp at hq') (by intro h; subst h; simp at hq')
      (by intro h; subst h; simp at hq') (by intro h; subst h; simp at hq')
      (by intro h; subst h; simp at hq') (by intro h; subst h; simp at hq')
      (by intro h; subst h; simp at hq') (by intro h; subst h; simp at hq')
      (by intro h; subst h; simp at hq'), e₂ q hq hq']
  have k₃c : ∀ q : Fin 170, q = one ∨ q = two ∨ q = zero → y₃.regs q = y.regs q := by
    intro q hq
    rcases hq with rfl | rfl | rfl <;>
      rw [hregs₃ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)] <;>
      rw [y₂q _ (by simp)]
  refine ⟨by unfold blockTime; omega, ⟨fun q hq hq' => by rw [k₃ q hq hq', hregs q hq hq'],
    by rw [k₃c one (by simp), hone], by rw [k₃c two (by simp), htwo],
    by rw [k₃c zero (by simp), hzero], hbi₃, by rw [hoff₃, blockOff_succ hlt], by omega,
    by omega, ⟨Function.update rp i F₃, ?_, fun j hj hj' => ?_⟩,
    fun a ha => by rw [hmF a (by omega), hmem a ha]⟩, hbi₃⟩
  · rw [hrh₃, hfr₃]
    exact hch.push (by omega) hmF hc₄ hc₅ (by omega)
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self, hfr₃]
      exact ⟨by omega, by rw [hc₀]; exact hB₃, hIT₃, hc₂, hc₃⟩
    · rw [Function.update_of_ne hji, hfr₃]
      exact ((hrec j (by omega) hj').mono_mem hmF).mono (by omega)

/-- **The loop over the blocks**: for every list `Uᵢ`, its basis, coordinates and cleared
inclusion table (`body`), with the block records pushed onto a chain. -/
def program : Code .standard 170 := ram[
  one ← #1; two ← #2; zero ← #0; bi ← #0; off ← #0; rhead ← #0;
  while bi < ss do [ ⟪body⟫ ] ]

/-- The instruction bound of the loop over `s` blocks. -/
def time (n d s N β : ℕ) : ℕ := s * (blockTime n d N β + 2) + 8

/-- The cells allocated by the loop over `s` blocks. -/
def alloc (n d s N β : ℕ) : ℕ := s * blockAlloc n d N β

/-- **The loop over the blocks.** For the lists `Us` at `pUs` (`VecListListAt`) and the column
table of `BV` at `ct` below the frontier `f`, with lists of at most `N` vectors and entries of at
most `β` bits, the program leaves a chain of `s` block records (`BlockRecAt`: the basis `Bᵢ`, the
integer inclusion matrix `Dᵢ Cᵢ`, `rᵢ` and `offᵢ`) at `rhead` and `R` in `off`, within
`time n d s N β` instructions and `alloc n d s N β` cells. Memory below `f` and the input registers
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {BV : List (Vec n)} {Us : List (List (Vec n))}
    {N β f pU : ℕ}
    (hUs : VecListListAt w x.mem pU Us f) (hct : RatTableAt w x.mem (x.regs ct) (colTable BV) f)
    (hN : ∀ L ∈ Us, L.length ≤ N) (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hb : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hpUs : x.regs pUs = pU) (hnn : x.regs nn = n) (hdd : x.regs dd = BV.length)
    (hss : x.regs ss = Us.length) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc n BV.length Us.length N β + 1)) :
    ∃ y, ExecWithin w program x y (time n BV.length Us.length N β) ∧
      (∃ rp : ℕ → ℕ, ChainAt y.mem Us.length (y.regs rhead) rp (y.regs frontier) ∧
        ∀ (j : ℕ) (hj : j < Us.length),
          BlockRecAt w y.mem (rp j) BV Us ⟨j, hj⟩ (y.regs frontier)) ∧
      y.regs off = rankSum Us ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc n BV.length Us.length N β ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 170, 140 ≤ q.val → q.val < 147 → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := (fits_self w).of_le (Nat.zero_le _)
  unfold program
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have e₃ : x₀.mem = x.mem := by subst hx₀; rfl
  have hx₀r : ∀ q : Fin 170, 140 ≤ q.val → q.val < 147 → x₀.regs q = x.regs q := by
    intro q hq hq'
    have n₁ : q ≠ one := by intro h; subst h; simp at hq'
    have n₂ : q ≠ two := by intro h; subst h; simp at hq'
    have n₃ : q ≠ zero := by intro h; subst h; simp at hq'
    have n₄ : q ≠ bi := by intro h; subst h; simp at hq'
    have n₅ : q ≠ off := by intro h; subst h; simp at hq'
    have n₆ : q ≠ rhead := by intro h; subst h; simp at hq'
    subst hx₀; wram_simp
  have e₁ : x₀.regs ss = Us.length := by rw [hx₀r ss (by decide) (by decide), hss]
  have e₂ : x₀.regs bi = 0 := by subst hx₀; wram_simp
  have e₄ : x₀.regs frontier = f := by subst hx₀; wram_simp [hf]
  have hUs₀ : VecListListAt w x₀.mem pU Us f := by rw [e₃]; exact hUs
  have hct₀ : RatTableAt w x₀.mem (x₀.regs ct) (colTable BV) f := by
    rw [e₃, hx₀r ct (by decide) (by decide)]; exact hct
  have hpUs₀ : x₀.regs pUs = pU := by rw [hx₀r pUs (by decide) (by decide), hpUs]
  have hnn₀ : x₀.regs nn = n := by rw [hx₀r nn (by decide) (by decide), hnn]
  have hdd₀ : x₀.regs dd = BV.length := by rw [hx₀r dd (by decide) (by decide), hdd]
  have hbeta₀ : x₀.regs beta = radix w := by rw [hx₀r beta (by decide) (by decide), hbeta]
  have hhalf₀ : x₀.regs half = w / 2 := by rw [hx₀r half (by decide) (by decide), hhalf]
  obtain ⟨y, hrun, ⟨hregs, -, -, -, -, hoff, hlo, hhi, hch, hmem⟩, -⟩ := ExecWithin.loop_count
    (index := bi) (limit := ss) (N := Us.length) (T := blockTime n BV.length N β) (body := body)
    (x := x₀) (Inv w x₀ BV Us f (blockAlloc n BV.length N β))
    (fun y hy => by rw [hy.1 ss (by decide) (by decide), e₁])
    (body_exec hw x₀ hUs₀ hct₀ hN hBV hb hpUs₀ hnn₀ hdd₀ hbeta₀ hhalf₀ hfit)
    (by rw [e₂]; omega)
    (by
      rw [e₂]
      refine ⟨fun _ _ _ => rfl, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
        by subst hx₀; wram_simp, e₂, by rw [blockOff_zero]; subst hx₀; wram_simp,
        by rw [e₄], by rw [e₄]; omega,
        ⟨fun _ => 0, trivial, fun j hj => absurd hj (by omega)⟩, fun a _ => rfl⟩)
  rw [e₂, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by unfold time; omega, ?_, by rw [hoff, blockOff_length], hlo,
    by unfold alloc; omega, fun a ha => by rw [hmem a ha, e₃],
    fun q hq hq' => by rw [hregs q hq hq', hx₀r q hq hq']⟩
  obtain ⟨rp, hc, hr⟩ := hch
  exact ⟨rp, hc, fun j hj => hr j hj hj⟩

end Block

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-! ### The integer matrices passed to the oracle -/

namespace Family

/-- The array of block records (preserved). -/
abbrev ra : Fin 36 := 0
/-- The number `s` of blocks (preserved). -/
abbrev ss : Fin 36 := 1
/-- The number `d` of vectors of `BV` (preserved). -/
abbrev dd : Fin 36 := 2
/-- The sum `R` of the ranks (preserved). -/
abbrev rs : Fin 36 := 3
/-- The frontier. -/
abbrev frontier : Fin 36 := 4
/-- The result: the address of the family. -/
abbrev fam : Fin 36 := 5
/-- Constant one. -/
abbrev one : Fin 36 := 6
/-- Constant two. -/
abbrev two : Fin 36 := 7
/-- Constant three. -/
abbrev three : Fin 36 := 8
/-- Constant zero. -/
abbrev zero : Fin 36 := 9
/-- The address of the integer `0`. -/
abbrev zp : Fin 36 := 10
/-- `d R`, the number of columns. -/
abbrev dR : Fin 36 := 11
/-- `R d`, the number of rows. -/
abbrev nrow : Fin 36 := 12
/-- `d R`, the number of columns. -/
abbrev ncol : Fin 36 := 13
/-- The number `p = s d R` of matrices. -/
abbrev pp : Fin 36 := 14
/-- The size `R d · d R + 2` of a table. -/
abbrev sz : Fin 36 := 15
/-- The address of the first table. -/
abbrev tb : Fin 36 := 16
/-- The loop index. -/
abbrev idx : Fin 36 := 17
/-- The number of cells of the tables. -/
abbrev tot : Fin 36 := 18
/-- The address of the pointer cells of the family. -/
abbrev dst : Fin 36 := 19
/-- The matrix `g` of a cell. -/
abbrev gg : Fin 36 := 20
/-- The position `q` of a cell in its table. -/
abbrev qq : Fin 36 := 21
/-- `q - 2`. -/
abbrev cc : Fin 36 := 22
/-- The row `ρ`. -/
abbrev rho : Fin 36 := 23
/-- The column `κ`. -/
abbrev kap : Fin 36 := 24
/-- The block `i = g / (d R)`. -/
abbrev bi : Fin 36 := 25
/-- The copy `j = (g / R) mod d`. -/
abbrev bj : Fin 36 := 26
/-- The copy `k = g mod R`. -/
abbrev bk : Fin 36 := 27
/-- The coordinate `x = κ mod R`. -/
abbrev xx : Fin 36 := 28
/-- The record of block `i`. -/
abbrev rec : Fin 36 := 29
/-- `offᵢ`. -/
abbrev off : Fin 36 := 30
/-- `rᵢ`. -/
abbrev rr : Fin 36 := 31
/-- The value of the cell. -/
abbrev val : Fin 36 := 32
/-- Scratch. -/
abbrev t : Fin 36 := 33
/-- Scratch. -/
abbrev u : Fin 36 := 34

/-- The integer `0`, the header of the family, and the sizes. -/
def init : Code .standard 36 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  zp ← frontier; *zp ← zero; t ← zp + one; *t ← zero; fam ← zp + two;
  dR ← dd * rs; nrow ← rs * dd; ncol ← dR; pp ← ss * dR;
  *fam ← pp; t ← fam + one; *t ← nrow; t ← t + one; *t ← ncol;
  sz ← nrow * ncol; sz ← sz + two; dst ← fam + three; tb ← dst + pp; idx ← #0 ]

/-- One pointer of the family: the address `TB + g S` of the table `g`. -/
def ptrBody : Code .standard 36 := ram[
  t ← idx * sz; t ← tb + t; u ← dst + idx; *u ← t; idx ← idx + one ]

/-- One cell of the tables: the header words, or the pointer to the entry `(ρ, κ)` of the matrix
`g`, the entry `Dᵢ Cᵢ l t` of the record of block `i` inside its block and the integer `0`
outside. -/
def cellBody : Code .standard 36 := ram[
  gg ← idx / sz; qq ← idx % sz;
  if qq = zero then [ val ← nrow ] else [
    if qq = one then [ val ← ncol ] else [
      cc ← qq - two; rho ← cc / ncol; kap ← cc % ncol;
      bi ← gg / dR; bj ← gg / rs; bj ← bj % dd; bk ← gg % rs;
      t ← rho / dd;
      if t = bk then [
        t ← kap / rs;
        if t = bj then [
          xx ← kap % rs; rec ← ra + bi; rec ← *rec; t ← rec + three; off ← *t;
          t ← rec + two; rr ← *t;
          if xx < off then [ val ← zp ] else [
            xx ← xx - off;
            if xx < rr then [
              t ← rho % dd; t ← t * rr; t ← t + xx; t ← t + two; u ← rec + one; u ← *u;
              t ← u + t; val ← *t ] else [ val ← zp ] ] ]
        else [ val ← zp ] ]
      else [ val ← zp ] ] ];
  u ← tb + idx; *u ← val; idx ← idx + one ]

/-- **The family of integer matrices** `dichotomyMatrices BV Us` (`IntMatFamilyAt`), from the
array of block records: the integer `0`, the header `p, R d, d R`, the `p` table pointers, and the
`p` tables, cell by cell. -/
def program : Code .standard 36 := ram[
  ⟪init⟫;
  while idx < pp do [ ⟪ptrBody⟫ ];
  tot ← pp * sz; idx ← #0;
  while idx < tot do [ ⟪cellBody⟫ ];
  t ← tb + tot; frontier ← t ]

/-- The value of cell `e` of the tables, for the memory `m`, the record array `RA`, `d`, `R`, the
table size `S`, the numbers of columns and rows and the address `Z` of the integer `0`. -/
def cellVal (m : ℕ → ℕ) (RA d R S nc nr Z e : ℕ) : ℕ :=
  if e % S = 0 then nr else if e % S = 1 then nc else
  if (e % S - 2) / nc / d = e / S % R then
    if (e % S - 2) % nc / R = e / S / R % d then
      if (e % S - 2) % nc % R < m (m (RA + e / S / (d * R)) + 3) then Z
      else if (e % S - 2) % nc % R - m (m (RA + e / S / (d * R)) + 3) <
          m (m (RA + e / S / (d * R)) + 2) then
        m (m (m (RA + e / S / (d * R)) + 1) +
          ((e % S - 2) / nc % d * m (m (RA + e / S / (d * R)) + 2) +
            ((e % S - 2) % nc % R - m (m (RA + e / S / (d * R)) + 3)) + 2))
      else Z
    else Z
  else Z

/-- The registers kept by the loops: those below `20` other than the index. -/
def RegInv (y₀ y : Data 36) : Prop :=
  ∀ q : Fin 36, q.val < 20 → q ≠ idx → y.regs q = y₀.regs q

/-- A register below `c` differs from a register at or above `c`. -/
theorem ne_of_val_lt {q j : Fin 36} {c : ℕ} (hq : q.val < c) (hj : c ≤ j.val) : q ≠ j :=
  fun h => by rw [h] at hq; omega

/-- The reads of the cell `e` lie below `TB`: the record of block `i` when the cell lies in the
right row and column copies, and the entry of `Dᵢ Cᵢ` when it lies inside block `i`. -/
def ReadsOK (m : ℕ → ℕ) (RA d R S nc TB e : ℕ) : Prop :=
  e % S ≠ 0 → e % S ≠ 1 → (e % S - 2) / nc / d = e / S % R →
    (e % S - 2) % nc / R = e / S / R % d →
      RA + e / S / (d * R) < TB ∧ m (RA + e / S / (d * R)) + 3 < TB ∧
      (¬(e % S - 2) % nc % R < m (m (RA + e / S / (d * R)) + 3) →
        (e % S - 2) % nc % R - m (m (RA + e / S / (d * R)) + 3) <
          m (m (RA + e / S / (d * R)) + 2) →
        m (m (RA + e / S / (d * R)) + 1) +
          ((e % S - 2) / nc % d * m (m (RA + e / S / (d * R)) + 2) +
            ((e % S - 2) % nc % R - m (m (RA + e / S / (d * R)) + 3)) + 2) < TB)

/-- **One cell of the tables.** -/
theorem cell_exec {w : ℕ} (y₀ : Data 36) {m₀ : ℕ → ℕ} {RA d R S nc nr Z TB N : ℕ}
    (hra : y₀.regs ra = RA) (hdd : y₀.regs dd = d) (hrs : y₀.regs rs = R)
    (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hthree : y₀.regs three = 3)
    (hzero : y₀.regs zero = 0) (hzp : y₀.regs zp = Z) (hdR : y₀.regs dR = d * R)
    (hncol : y₀.regs ncol = nc) (hnrow : y₀.regs nrow = nr) (hsz : y₀.regs sz = S)
    (htb : y₀.regs tb = TB) (hrd : ∀ e < N, ReadsOK m₀ RA d R S nc TB e)
    (hfit : Fits w (TB + N)) (y : Data 36) (hy : RegInv y₀ y) (hlt : y.regs idx < N)
    (hm : ∀ a, ¬(TB ≤ a ∧ a < TB + y.regs idx) → y.mem a = m₀ a) :
    ∃ z, ExecWithin w cellBody y z 60 ∧ RegInv y₀ z ∧ z.regs idx = y.regs idx + 1 ∧
      z.mem = Function.update y.mem (TB + y.regs idx)
        (cellVal m₀ RA d R S nc nr Z (y.regs idx)) := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hlt hm ⊢
  have r : ∀ q : Fin 36, q.val < 20 → q ≠ idx → y.regs q = y₀.regs q := hy
  have r_ra : y.regs ra = RA := by rw [r ra (by decide) (by decide), hra]
  have r_dd : y.regs dd = d := by rw [r dd (by decide) (by decide), hdd]
  have r_rs : y.regs rs = R := by rw [r rs (by decide) (by decide), hrs]
  have r_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [r two (by decide) (by decide), htwo]
  have r_three : y.regs three = 3 := by rw [r three (by decide) (by decide), hthree]
  have r_zero : y.regs zero = 0 := by rw [r zero (by decide) (by decide), hzero]
  have r_zp : y.regs zp = Z := by rw [r zp (by decide) (by decide), hzp]
  have r_dR : y.regs dR = d * R := by rw [r dR (by decide) (by decide), hdR]
  have r_ncol : y.regs ncol = nc := by rw [r ncol (by decide) (by decide), hncol]
  have r_nrow : y.regs nrow = nr := by rw [r nrow (by decide) (by decide), hnrow]
  have r_sz : y.regs sz = S := by rw [r sz (by decide) (by decide), hsz]
  have r_tb : y.regs tb = TB := by rw [r tb (by decide) (by decide), htb]
  have hre := hrd e hlt
  have hf₀ : Fits w e := hfit.of_le (by omega)
  have hfT : Fits w (TB + e) := hfit.of_le (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  obtain ⟨g, hg⟩ : ∃ g, e / S = g := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, e % S = q := ⟨_, rfl⟩
  have hge : g ≤ e := hg ▸ Nat.div_le_self e S
  have hqe : q ≤ e := hq ▸ Nat.mod_le e S
  have hf₁ : Fits w g := hf₀.of_le hge
  have hf₂ : Fits w q := hf₀.of_le hqe
  have hRI : ∀ z : Data 36, (∀ j : Fin 36, j.val < 20 → j ≠ idx → z.regs j = y.regs j) →
      RegInv y₀ z := fun z hz j hj hj' => by rw [hz j hj hj', r j hj hj']
  unfold cellBody
  by_cases c₁ : q = 0
  · -- the first header word
    wram_exec [he, r_sz, hg, hq, r_zero, c₁, r_nrow, r_tb, r_one]
    refine ⟨hRI _ fun j hj hj' => ?_, by wram_simp, ?_⟩
    · have := ne_of_val_lt (j := gg) hj (by decide)
      have := ne_of_val_lt (j := qq) hj (by decide)
      have := ne_of_val_lt (j := val) hj (by decide)
      have := ne_of_val_lt (j := u) hj (by decide)
      wram_simp
    · wram_simp
      simp only [cellVal, hq, c₁, ↓reduceIte]
  by_cases c₂ : q = 1
  · -- the second header word
    wram_exec [he, r_sz, hg, hq, r_zero, c₁, c₂, r_ncol, r_tb, r_one]
    refine ⟨hRI _ fun j hj hj' => ?_, by wram_simp, ?_⟩
    · have := ne_of_val_lt (j := gg) hj (by decide)
      have := ne_of_val_lt (j := qq) hj (by decide)
      have := ne_of_val_lt (j := val) hj (by decide)
      have := ne_of_val_lt (j := u) hj (by decide)
      wram_simp
    · wram_simp
      simp [cellVal, hq, c₂]
  -- an entry
  obtain ⟨c, hc⟩ : ∃ c, q - 2 = c := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, c / nc = ρ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, c % nc = κ := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, g / (d * R) = i := ⟨_, rfl⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, g / R = j := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j', j₀ % d = j' := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, g % R = k := ⟨_, rfl⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t, ρ / d = t := ⟨_, rfl⟩
  have hce : c ≤ e := by omega
  have hρe : ρ ≤ e := hρ ▸ (Nat.div_le_self c nc).trans hce
  have hκe : κ ≤ e := hκ ▸ (Nat.mod_le c nc).trans hce
  have hie : i ≤ e := hi ▸ (Nat.div_le_self g _).trans hge
  have hj₀e : j₀ ≤ e := hj₀ ▸ (Nat.div_le_self g _).trans hge
  have hje : j ≤ e := hj ▸ (Nat.mod_le j₀ d).trans hj₀e
  have hke : k ≤ e := hk ▸ (Nat.mod_le g R).trans hge
  have ht₁e : t₁ ≤ e := ht₁ ▸ (Nat.div_le_self ρ d).trans hρe
  have hf₃ : Fits w c := hf₀.of_le hce
  have hf₄ : Fits w ρ := hf₀.of_le hρe
  have hf₅ : Fits w κ := hf₀.of_le hκe
  have hf₆ : Fits w i := hf₀.of_le hie
  have hf₇ : Fits w j₀ := hf₀.of_le hj₀e
  have hf₈ : Fits w j := hf₀.of_le hje
  have hf₉ : Fits w k := hf₀.of_le hke
  have hf₁₀ : Fits w t₁ := hf₀.of_le ht₁e
  have hq2 : 2 ≤ q := by omega
  by_cases c₃ : t₁ = k
  swap
  · -- another row copy: the integer `0`
    wram_exec [he, r_sz, hg, hq, r_zero, c₁, c₂, r_one, r_two, hc, r_ncol, hρ, hκ, r_dR, hi, r_rs,
      hj₀, r_dd, hj, hk, ht₁, c₃, r_zp, r_tb]
    refine ⟨hRI _ fun j hj hj' => ?_, by wram_simp, ?_⟩
    · have := ne_of_val_lt (j := gg) hj (by decide)
      have := ne_of_val_lt (j := qq) hj (by decide)
      have := ne_of_val_lt (j := cc) hj (by decide)
      have := ne_of_val_lt (j := rho) hj (by decide)
      have := ne_of_val_lt (j := kap) hj (by decide)
      have := ne_of_val_lt (j := bi) hj (by decide)
      have := ne_of_val_lt (j := bj) hj (by decide)
      have := ne_of_val_lt (j := bk) hj (by decide)
      have := ne_of_val_lt (j := t) hj (by decide)
      have := ne_of_val_lt (j := val) hj (by decide)
      have := ne_of_val_lt (j := u) hj (by decide)
      wram_simp
    · wram_simp
      simp only [cellVal, hq, hg, c₁, c₂, ↓reduceIte, hc, hρ, ht₁, hk, c₃]
  obtain ⟨t₂, ht₂⟩ : ∃ t, κ / R = t := ⟨_, rfl⟩
  have ht₂e : t₂ ≤ e := ht₂ ▸ (Nat.div_le_self κ R).trans hκe
  have hf₁₁ : Fits w t₂ := hf₀.of_le ht₂e
  by_cases c₄ : t₂ = j
  swap
  · -- another column copy: the integer `0`
    wram_exec [he, r_sz, hg, hq, r_zero, c₁, c₂, r_one, r_two, hc, r_ncol, hρ, hκ, r_dR, hi, r_rs,
      hj₀, r_dd, hj, hk, ht₁, c₃, ht₂, c₄, r_zp, r_tb]
    refine ⟨hRI _ fun j hj hj' => ?_, by wram_simp, ?_⟩
    · have := ne_of_val_lt (j := gg) hj (by decide)
      have := ne_of_val_lt (j := qq) hj (by decide)
      have := ne_of_val_lt (j := cc) hj (by decide)
      have := ne_of_val_lt (j := rho) hj (by decide)
      have := ne_of_val_lt (j := kap) hj (by decide)
      have := ne_of_val_lt (j := bi) hj (by decide)
      have := ne_of_val_lt (j := bj) hj (by decide)
      have := ne_of_val_lt (j := bk) hj (by decide)
      have := ne_of_val_lt (j := t) hj (by decide)
      have := ne_of_val_lt (j := val) hj (by decide)
      have := ne_of_val_lt (j := u) hj (by decide)
      wram_simp
    · wram_simp
      simp only [cellVal, hq, hg, c₁, c₂, ↓reduceIte, hc, hρ, ht₁, hk, c₃, hκ, ht₂, hj₀, hj, c₄]
  -- the record of block `i`
  have hrd' := hre (by omega) (by omega) (by rw [hq, hc, hρ, hg, hk, ht₁]; exact c₃)
    (by rw [hq, hc, hκ, hg, hj₀, ht₂, hj]; exact c₄)
  rw [hg, hi, hq, hc, hκ, hρ] at hrd'
  obtain ⟨hr₁, hr₂, hr₃⟩ := hrd'
  obtain ⟨x, hx⟩ : ∃ x, κ % R = x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ p, m₀ (RA + i) = p := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ o, m₀ (P + 3) = o := ⟨_, rfl⟩
  obtain ⟨rk, hrk⟩ : ∃ r, m₀ (P + 2) = r := ⟨_, rfl⟩
  rw [hP, hO, hrk, hx] at hr₃
  rw [hP] at hr₂
  have hxe : x ≤ e := hx ▸ (Nat.mod_le κ R).trans hκe
  have hf₁₂ : Fits w x := hf₀.of_le hxe
  have hf₁₃ : Fits w (RA + i) := hfit.of_le (by omega)
  have hf₁₄ : Fits w (P + 3) := hfit.of_le (by omega)
  have hf₁₅ : Fits w (P + 2) := hfit.of_le (by omega)
  have m₁ : y.mem (RA + i) = P := by rw [hm _ (by omega), hP]
  have m₂ : y.mem (P + 3) = O := by rw [hm _ (by omega), hO]
  have m₃ : y.mem (P + 2) = rk := by rw [hm _ (by omega), hrk]
  by_cases c₅ : x < O
  · -- before block `i`: the integer `0`
    wram_exec [he, r_sz, hg, hq, r_zero, c₁, c₂, r_one, r_two, hc, r_ncol, hρ, hκ, r_dR, hi, r_rs,
      hj₀, r_dd, hj, hk, ht₁, c₃, ht₂, c₄, hx, r_ra, m₁, r_three, m₂, m₃, c₅, r_zp, r_tb]
    refine ⟨hRI _ fun j hj hj' => ?_, by wram_simp, ?_⟩
    · have := ne_of_val_lt (j := gg) hj (by decide)
      have := ne_of_val_lt (j := qq) hj (by decide)
      have := ne_of_val_lt (j := cc) hj (by decide)
      have := ne_of_val_lt (j := rho) hj (by decide)
      have := ne_of_val_lt (j := kap) hj (by decide)
      have := ne_of_val_lt (j := bi) hj (by decide)
      have := ne_of_val_lt (j := bj) hj (by decide)
      have := ne_of_val_lt (j := bk) hj (by decide)
      have := ne_of_val_lt (j := xx) hj (by decide)
      have := ne_of_val_lt (j := rec) hj (by decide)
      have := ne_of_val_lt (j := off) hj (by decide)
      have := ne_of_val_lt (j := rr) hj (by decide)
      have := ne_of_val_lt (j := t) hj (by decide)
      have := ne_of_val_lt (j := val) hj (by decide)
      have := ne_of_val_lt (j := u) hj (by decide)
      wram_simp
    · wram_simp
      simp only [cellVal, hq, hg, c₁, c₂, ↓reduceIte, hc, hρ, ht₁, hk, c₃, hκ, ht₂, hj₀, hj, c₄,
        hi, hx, hP, hO, c₅]
  by_cases c₆ : x - O < rk
  · -- inside block `i`: the entry of `Dᵢ Cᵢ`
    obtain ⟨IT, hIT⟩ : ∃ p, m₀ (P + 1) = p := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, ρ % d = l := ⟨_, rfl⟩
    have hr₃' := hr₃ c₅ c₆
    rw [hIT, hl] at hr₃'
    have hf₁₆ : Fits w (P + 1) := hfit.of_le (by omega)
    have hf₁₇ : Fits w l := hf₀.of_le (hl ▸ (Nat.mod_le ρ d).trans hρe)
    have hf₁₈ : Fits w (l * rk) := hfit.of_le (by omega)
    have hf₁₉ : Fits w (l * rk + (x - O)) := hfit.of_le (by omega)
    have hf₂₀ : Fits w (l * rk + (x - O) + 2) := hfit.of_le (by omega)
    have hf₂₁ : Fits w (IT + (l * rk + (x - O) + 2)) := hfit.of_le (by omega)
    have m₄ : y.mem (P + 1) = IT := by rw [hm _ (by omega), hIT]
    have m₅ : y.mem (IT + (l * rk + (x - O) + 2)) = m₀ (IT + (l * rk + (x - O) + 2)) :=
      hm _ (by omega)
    wram_exec [he, r_sz, hg, hq, r_zero, c₁, c₂, r_one, r_two, hc, r_ncol, hρ, hκ, r_dR, hi, r_rs,
      hj₀, r_dd, hj, hk, ht₁, c₃, ht₂, c₄, hx, r_ra, m₁, r_three, m₂, m₃, c₅, c₆, hl, m₄, m₅, r_tb]
    refine ⟨hRI _ fun j hj hj' => ?_, by wram_simp, ?_⟩
    · have := ne_of_val_lt (j := gg) hj (by decide)
      have := ne_of_val_lt (j := qq) hj (by decide)
      have := ne_of_val_lt (j := cc) hj (by decide)
      have := ne_of_val_lt (j := rho) hj (by decide)
      have := ne_of_val_lt (j := kap) hj (by decide)
      have := ne_of_val_lt (j := bi) hj (by decide)
      have := ne_of_val_lt (j := bj) hj (by decide)
      have := ne_of_val_lt (j := bk) hj (by decide)
      have := ne_of_val_lt (j := xx) hj (by decide)
      have := ne_of_val_lt (j := rec) hj (by decide)
      have := ne_of_val_lt (j := off) hj (by decide)
      have := ne_of_val_lt (j := rr) hj (by decide)
      have := ne_of_val_lt (j := t) hj (by decide)
      have := ne_of_val_lt (j := val) hj (by decide)
      have := ne_of_val_lt (j := u) hj (by decide)
      wram_simp
    · wram_simp
      simp only [cellVal, hq, hg, c₁, c₂, ↓reduceIte, hc, hρ, ht₁, hk, c₃, hκ, ht₂, hj₀, hj, c₄,
        hi, hx, hP, hO, c₅, hrk, c₆, hIT, hl]
  · -- after block `i`: the integer `0`
    have hf₁₆ : Fits w (x - O) := hf₀.of_le (by omega)
    wram_exec [he, r_sz, hg, hq, r_zero, c₁, c₂, r_one, r_two, hc, r_ncol, hρ, hκ, r_dR, hi, r_rs,
      hj₀, r_dd, hj, hk, ht₁, c₃, ht₂, c₄, hx, r_ra, m₁, r_three, m₂, m₃, c₅, c₆, r_zp, r_tb]
    refine ⟨hRI _ fun j hj hj' => ?_, by wram_simp, ?_⟩
    · have := ne_of_val_lt (j := gg) hj (by decide)
      have := ne_of_val_lt (j := qq) hj (by decide)
      have := ne_of_val_lt (j := cc) hj (by decide)
      have := ne_of_val_lt (j := rho) hj (by decide)
      have := ne_of_val_lt (j := kap) hj (by decide)
      have := ne_of_val_lt (j := bi) hj (by decide)
      have := ne_of_val_lt (j := bj) hj (by decide)
      have := ne_of_val_lt (j := bk) hj (by decide)
      have := ne_of_val_lt (j := xx) hj (by decide)
      have := ne_of_val_lt (j := rec) hj (by decide)
      have := ne_of_val_lt (j := off) hj (by decide)
      have := ne_of_val_lt (j := rr) hj (by decide)
      have := ne_of_val_lt (j := t) hj (by decide)
      have := ne_of_val_lt (j := val) hj (by decide)
      have := ne_of_val_lt (j := u) hj (by decide)
      wram_simp
    · wram_simp
      simp only [cellVal, hq, hg, c₁, c₂, ↓reduceIte, hc, hρ, ht₁, hk, c₃, hκ, ht₂, hj₀, hj, c₄,
        hi, hx, hP, hO, c₅, hrk, c₆]

/-- The value of a cell, decoded: the cell `2 + (ρ nc + κ)` of table `g`. -/
theorem cellVal_eq {m : ℕ → ℕ} {RA d R nc nr Z g ρ κ : ℕ} (hρ : ρ < nr) (hκ : κ < nc) :
    cellVal m RA d R (nr * nc + 2) nc nr Z (g * (nr * nc + 2) + (2 + (ρ * nc + κ))) =
      if ρ / d = g % R then
        if κ / R = g / R % d then
          if κ % R < m (m (RA + g / (d * R)) + 3) then Z
          else if κ % R - m (m (RA + g / (d * R)) + 3) < m (m (RA + g / (d * R)) + 2) then
            m (m (m (RA + g / (d * R)) + 1) + (ρ % d * m (m (RA + g / (d * R)) + 2) +
              (κ % R - m (m (RA + g / (d * R)) + 3)) + 2))
          else Z
        else Z
      else Z := by
  have hnc : 0 < nc := by omega
  have hc : ρ * nc + κ < nr * nc := by
    calc ρ * nc + κ < (ρ + 1) * nc := by rw [Nat.succ_mul]; omega
      _ ≤ nr * nc := Nat.mul_le_mul_right _ hρ
  have hq : (g * (nr * nc + 2) + (2 + (ρ * nc + κ))) % (nr * nc + 2) = 2 + (ρ * nc + κ) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hg : (g * (nr * nc + 2) + (2 + (ρ * nc + κ))) / (nr * nc + 2) = g := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have hρ' : (ρ * nc + κ) / nc = ρ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnc, Nat.div_eq_of_lt hκ, Nat.zero_add]
  have hκ' : (ρ * nc + κ) % nc = κ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hκ]
  have h2 : 2 + (ρ * nc + κ) - 2 = ρ * nc + κ := by omega
  have hq0 : 2 + (ρ * nc + κ) ≠ 0 := by omega
  have hq1 : 2 + (ρ * nc + κ) ≠ 1 := by omega
  unfold cellVal
  rw [hq, hg, h2, hρ', hκ', ite_eq_right hq0, ite_eq_right hq1]

/-- **The cells of the tables are the entries of the integer matrices.** -/
theorem cellVal_intAt {w : ℕ} {BV : List (Vec n)} {Us : List (List (Vec n))} {m₀ m : ℕ → ℕ}
    {RA Z f F : ℕ}
    (hrec : ∀ (i : ℕ) (hi : i < Us.length), BlockRecAt w m₀ (m₀ (RA + i)) BV Us ⟨i, hi⟩ f)
    (hm : ∀ a < f, m a = m₀ a) (hfF : f ≤ F) (hZ : IntAt w m Z 0 F)
    (g : Fin (Us.length * (BV.length * rankSum Us))) (ρ : Fin (rankSum Us * BV.length))
    (κ : Fin (BV.length * rankSum Us)) :
    IntAt w m (cellVal m₀ RA BV.length (rankSum Us)
      (rankSum Us * BV.length * (BV.length * rankSum Us) + 2) (BV.length * rankSum Us)
      (rankSum Us * BV.length) Z
      (g * (rankSum Us * BV.length * (BV.length * rankSum Us) + 2) +
        (2 + (ρ * (BV.length * rankSum Us) + κ))))
      (dichotomyMatrices BV Us g ρ κ) F := by
  have hgi : (g : ℕ) / (BV.length * rankSum Us) < Us.length := gBlock_lt g
  obtain ⟨-, -, hIT, hrk, hof⟩ := hrec _ hgi
  rw [cellVal_eq ρ.2 κ.2, hrk, hof]
  by_cases hA : (ρ : ℕ) / BV.length = g % rankSum Us ∧
    (κ : ℕ) / rankSum Us = g / rankSum Us % BV.length
  swap
  · rw [dichotomyMatrices_eq_zero g ρ κ (fun h => hA ⟨h.1, h.2.1⟩)]
    by_cases h₁ : (ρ : ℕ) / BV.length = g % rankSum Us
    · rw [ite_eq_left h₁, ite_eq_right (fun h₂ => hA ⟨h₁, h₂⟩)]; exact hZ
    · rw [ite_eq_right h₁]; exact hZ
  rw [ite_eq_left hA.1, ite_eq_left hA.2]
  by_cases hB : (κ : ℕ) % rankSum Us < blockOff Us (g / (BV.length * rankSum Us))
  · rw [ite_eq_left hB, dichotomyMatrices_eq_zero g ρ κ (fun h => by omega)]
    exact hZ
  rw [ite_eq_right hB]
  by_cases hC : (κ : ℕ) % rankSum Us - blockOff Us (g / (BV.length * rankSum Us)) <
    blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩
  swap
  · rw [ite_eq_right hC, dichotomyMatrices_eq_zero g ρ κ (fun h => by omega)]
    exact hZ
  rw [ite_eq_left hC]
  -- inside block `i`
  have hd : 0 < BV.length := Nat.pos_of_ne_zero fun h => by
    have h2 := κ.2
    have h3 : BV.length * rankSum Us = 0 := by rw [h, Nat.zero_mul]
    omega
  have hl : (ρ : ℕ) % BV.length < BV.length := Nat.mod_lt _ hd
  have hval := dichotomyMatrices_eq_inclInt g ρ κ ⟨_, hgi⟩ ⟨(ρ : ℕ) % BV.length, hl⟩
    ⟨(κ : ℕ) % rankSum Us - blockOff Us (g / (BV.length * rankSum Us)), hC⟩ rfl
    (by
      have := Nat.div_add_mod (ρ : ℕ) BV.length
      rw [← hA.1]
      simp only
      linarith [Nat.mul_comm BV.length (ρ / BV.length)])
    (by
      have := Nat.div_add_mod (κ : ℕ) (rankSum Us)
      rw [← hA.2]
      simp only
      have := Nat.mul_comm (rankSum Us) ((κ : ℕ) / rankSum Us)
      omega)
  rw [hval]
  have hlt : (ρ : ℕ) % BV.length * blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩ +
      ((κ : ℕ) % rankSum Us - blockOff Us (g / (BV.length * rankSum Us))) <
      BV.length * blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩ := by
    calc (ρ : ℕ) % BV.length * blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩ +
          ((κ : ℕ) % rankSum Us - blockOff Us (g / (BV.length * rankSum Us)))
        < ((ρ : ℕ) % BV.length + 1) * blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩ := by
          rw [Nat.succ_mul]; omega
      _ ≤ BV.length * blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩ :=
          Nat.mul_le_mul_right _ hl
  have hent := hIT.2.2.2.2 0 (by simp [inclTab, clearDenoms]) _ (by
    show _ < BV.length * blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩
    exact hlt)
  have e₁ := clearDenoms_inclTab_entry (BV := BV) ⟨_, hgi⟩ ⟨(ρ : ℕ) % BV.length, hl⟩
    ⟨(κ : ℕ) % rankSum Us - blockOff Us (g / (BV.length * rankSum Us)), hC⟩
  simp only at e₁
  rw [e₁] at hent
  have hIT2 := hIT.2.1
  simp only [clearDenoms, inclTab] at hIT2
  have e₂ : ∀ (P : ℕ) (q : ℕ), P + 2 + (0 * (BV.length *
      blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩) + q) = P + (q + 2) := by
    intro P q; ring
  rw [show (clearDenoms (inclTab BV Us ⟨_, hgi⟩)).numCols =
    BV.length * blockRank Us ⟨g / (BV.length * rankSum Us), hgi⟩ from rfl, e₂] at hent
  exact (hent.mono_mem fun a ha => hm a ha).mono hfF

/-- The first header word of a table. -/
theorem cellVal_hdr0 {m : ℕ → ℕ} {RA d R S nc nr Z g : ℕ} :
    cellVal m RA d R S nc nr Z (g * S) = nr := by
  unfold cellVal
  rw [Nat.mul_mod_left, ite_eq_left rfl]

/-- The second header word of a table. -/
theorem cellVal_hdr1 {m : ℕ → ℕ} {RA d R S nc nr Z g : ℕ} (hS : 2 ≤ S) :
    cellVal m RA d R S nc nr Z (g * S + 1) = nc := by
  unfold cellVal
  have h : (g * S + 1) % S = 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h, ite_eq_right (by omega), ite_eq_left rfl]

/-- **The family of integer matrices** (`IntMatFamilyAt`), from its cells: the integer `0` at `f`,
the header at `f + 2`, the table pointers, and the cells of the tables (`cellVal`). -/
theorem family_at {w : ℕ} {BV : List (Vec n)} {Us : List (List (Vec n))} {m₀ m : ℕ → ℕ}
    {RA f F TB : ℕ}
    (hrec : ∀ (i : ℕ) (hi : i < Us.length), BlockRecAt w m₀ (m₀ (RA + i)) BV Us ⟨i, hi⟩ f)
    (hm : ∀ a < f, m a = m₀ a) (hZ0 : m f = 0) (hZ1 : m (f + 1) = 0)
    (h0 : m (f + 2) = Us.length * (BV.length * rankSum Us))
    (h1 : m (f + 2 + 1) = rankSum Us * BV.length) (h2 : m (f + 2 + 2) = BV.length * rankSum Us)
    (hptr : ∀ g < Us.length * (BV.length * rankSum Us),
      m (f + 2 + 3 + g) = TB + g * (rankSum Us * BV.length * (BV.length * rankSum Us) + 2))
    (hTB : f + 2 + 3 + Us.length * (BV.length * rankSum Us) ≤ TB)
    (hend : TB + Us.length * (BV.length * rankSum Us) *
      (rankSum Us * BV.length * (BV.length * rankSum Us) + 2) ≤ F)
    (hcells : ∀ e < Us.length * (BV.length * rankSum Us) *
        (rankSum Us * BV.length * (BV.length * rankSum Us) + 2),
      m (TB + e) = cellVal m₀ RA BV.length (rankSum Us)
        (rankSum Us * BV.length * (BV.length * rankSum Us) + 2) (BV.length * rankSum Us)
        (rankSum Us * BV.length) f e) :
    IntMatFamilyAt w m (f + 2) (dichotomyMatrices BV Us) F := by
  set S := rankSum Us * BV.length * (BV.length * rankSum Us) + 2
  have hfF : f ≤ F := by omega
  have hZ : IntAt w m f 0 F := by
    refine ⟨by rw [hZ0]; simp, ?_, ?_⟩
    · refine ⟨by rw [hZ1]; simp, fun i hi => ?_⟩
      simp at hi
    · unfold blockEnd; simp; omega
  refine ⟨by omega, h0, h1, h2, fun g => ?_⟩
  have hg := g.2
  rw [hptr g g.2]
  refine ⟨⟨rankSum Us * BV.length, BV.length * rankSum Us,
    Cslib.tabulateTable (rankSum Us * BV.length) (BV.length * rankSum Us) fun ρ κ =>
      if h : ρ < rankSum Us * BV.length ∧ κ < BV.length * rankSum Us then
        dichotomyMatrices BV Us g ⟨ρ, h.1⟩ ⟨κ, h.2⟩ else 0⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl,
    fun ρ κ => ?_⟩
  · exact Cslib.isTableShape_tabulateTable _ _ _
  · show TB + g * S + 2 + rankSum Us * BV.length * (BV.length * rankSum Us) ≤ F
    have : (g + 1) * S ≤ Us.length * (BV.length * rankSum Us) * S :=
      Nat.mul_le_mul_right _ hg
    rw [Nat.succ_mul] at this
    omega
  · show m (TB + g * S) = rankSum Us * BV.length
    have he : (g : ℕ) * S < Us.length * (BV.length * rankSum Us) * S :=
      Nat.mul_lt_mul_of_pos_right hg (by omega)
    rw [hcells _ he, cellVal_hdr0]
  · show m (TB + g * S + 1) = BV.length * rankSum Us
    have he : (g : ℕ) * S + 1 < Us.length * (BV.length * rankSum Us) * S := by
      have : (g + 1) * S ≤ Us.length * (BV.length * rankSum Us) * S :=
        Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at this
      omega
    rw [Nat.add_assoc, hcells _ he, cellVal_hdr1 (by omega)]
  · intro ρ hρ κ hκ
    change ρ < rankSum Us * BV.length at hρ
    change κ < BV.length * rankSum Us at hκ
    have hc : ρ * (BV.length * rankSum Us) + κ <
        rankSum Us * BV.length * (BV.length * rankSum Us) := by
      calc ρ * (BV.length * rankSum Us) + κ < (ρ + 1) * (BV.length * rankSum Us) := by
            rw [Nat.succ_mul]; omega
        _ ≤ rankSum Us * BV.length * (BV.length * rankSum Us) := Nat.mul_le_mul_right _ hρ
    have he : (g : ℕ) * S + (2 + (ρ * (BV.length * rankSum Us) + κ)) <
        Us.length * (BV.length * rankSum Us) * S := by
      have : (g + 1) * S ≤ Us.length * (BV.length * rankSum Us) * S :=
        Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at this
      omega
    have ea : TB + g * S + 2 + (ρ * (BV.length * rankSum Us) + κ) =
        TB + (g * S + (2 + (ρ * (BV.length * rankSum Us) + κ))) := by ring
    change IntAt w m (m (TB + g * S + 2 + (ρ * (BV.length * rankSum Us) + κ))) _ F
    rw [ea, hcells _ he]
    have ent : Cslib.rowEntry (Cslib.tabulateTable (rankSum Us * BV.length)
        (BV.length * rankSum Us) fun ρ κ =>
          if h : ρ < rankSum Us * BV.length ∧ κ < BV.length * rankSum Us then
            dichotomyMatrices BV Us g ⟨ρ, h.1⟩ ⟨κ, h.2⟩ else 0) ρ κ =
        dichotomyMatrices BV Us g ⟨ρ, hρ⟩ ⟨κ, hκ⟩ := by
      rw [Cslib.rowEntry_tabulateTable_of_lt _ hρ hκ, dite_eq_left ⟨hρ, hκ⟩]
    change IntAt w m _ (Cslib.rowEntry _ ρ κ) F
    rw [ent]
    exact cellVal_intAt hrec hm hfF hZ g ⟨ρ, hρ⟩ ⟨κ, hκ⟩
  · show Cslib.rowEntry _ ρ κ = _
    rw [Cslib.rowEntry_tabulateTable_of_lt _ ρ.2 κ.2, dite_eq_left ⟨ρ.2, κ.2⟩]

/-- **One table pointer.** -/
theorem ptr_exec {w : ℕ} (y₀ : Data 36) {TB S D N : ℕ} (hsz : y₀.regs sz = S)
    (htb : y₀.regs tb = TB) (hdst : y₀.regs dst = D) (hone : y₀.regs one = 1)
    (hfit : Fits w (D + N)) (hfit' : Fits w (TB + N * S)) (y : Data 36) (hy : RegInv y₀ y)
    (hlt : y.regs idx < N) :
    ∃ z, ExecWithin w ptrBody y z 5 ∧ RegInv y₀ z ∧ z.regs idx = y.regs idx + 1 ∧
      z.mem = Function.update y.mem (D + y.regs idx) (TB + y.regs idx * S) := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hlt ⊢
  have r_sz : y.regs sz = S := by rw [hy sz (by decide) (by decide), hsz]
  have r_tb : y.regs tb = TB := by rw [hy tb (by decide) (by decide), htb]
  have r_dst : y.regs dst = D := by rw [hy dst (by decide) (by decide), hdst]
  have r_one : y.regs one = 1 := by rw [hy one (by decide) (by decide), hone]
  have heS : e * S ≤ N * S := Nat.mul_le_mul_right _ hlt.le
  have hf₁ : Fits w (e * S) := hfit'.of_le (by omega)
  have hf₂ : Fits w (TB + e * S) := hfit'.of_le (by omega)
  have hf₃ : Fits w (D + e) := hfit.of_le (by omega)
  have hf₄ : Fits w (e + 1) := hfit.of_le (by omega)
  unfold ptrBody
  wram_exec [he, r_sz, r_tb, r_dst, r_one]
  refine ⟨fun j hj hj' => ?_, by wram_simp, by wram_simp⟩
  have := ne_of_val_lt (j := t) hj (by decide)
  have := ne_of_val_lt (j := u) hj (by decide)
  wram_simp
  exact hy j hj hj'

/-- The reads of the cells lie below the tables. -/
theorem readsOK_of_rec {w : ℕ} {BV : List (Vec n)} {Us : List (List (Vec n))} {m₀ : ℕ → ℕ}
    {RA f TB : ℕ} (hRA : RA + Us.length ≤ f) (hfTB : f ≤ TB)
    (hrec : ∀ (i : ℕ) (hi : i < Us.length), BlockRecAt w m₀ (m₀ (RA + i)) BV Us ⟨i, hi⟩ f)
    (e : ℕ) (he : e < Us.length * (BV.length * rankSum Us) *
      (rankSum Us * BV.length * (BV.length * rankSum Us) + 2)) :
    ReadsOK m₀ RA BV.length (rankSum Us) (rankSum Us * BV.length * (BV.length * rankSum Us) + 2)
      (BV.length * rankSum Us) TB e := by
  intro _ _ _ _
  set S := rankSum Us * BV.length * (BV.length * rankSum Us) + 2 with hS
  have hg : e / S < Us.length * (BV.length * rankSum Us) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hi : e / S / (BV.length * rankSum Us) < Us.length :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  have hp : 0 < Us.length * (BV.length * rankSum Us) := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at he; omega
  have hd : 0 < BV.length := by
    rcases Nat.eq_zero_or_pos BV.length with h | h
    · rw [h, Nat.zero_mul, Nat.mul_zero] at hp; omega
    · exact h
  obtain ⟨hp3, -, hIT, hrk, hof⟩ := hrec _ hi
  dsimp only at hof
  refine ⟨by omega, by omega, fun hx hx' => ?_⟩
  rw [hof, hrk] at hx' ⊢
  rw [hof] at hx
  have hl : (e % S - 2) / (BV.length * rankSum Us) % BV.length < BV.length := Nat.mod_lt _ hd
  have h3 : (e % S - 2) / (BV.length * rankSum Us) % BV.length *
      blockRank Us ⟨e / S / (BV.length * rankSum Us), hi⟩ +
      ((e % S - 2) % (BV.length * rankSum Us) % rankSum Us -
        blockOff Us (e / S / (BV.length * rankSum Us))) <
      BV.length * blockRank Us ⟨e / S / (BV.length * rankSum Us), hi⟩ := by
    calc _ < ((e % S - 2) / (BV.length * rankSum Us) % BV.length + 1) *
          blockRank Us ⟨e / S / (BV.length * rankSum Us), hi⟩ := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  have h4 := hIT.2.1
  simp only [clearDenoms, inclTab] at h4
  omega

/-- The instruction bound, for `d`, `s` and `R`: `p = s d R` tables of `S = R d · d R + 2`
cells. -/
def time (d s R : ℕ) : ℕ :=
  7 * (s * (d * R)) + 62 * (s * (d * R) * (R * d * (d * R) + 2)) + 31

/-- The cells allocated: the integer `0`, the header, the `p` table pointers and the tables. -/
def alloc (d s R : ℕ) : ℕ := 5 + s * (d * R) + s * (d * R) * (R * d * (d * R) + 2)

/-- **The family of integer matrices passed to the oracle.** For the array of `s` block records at
`RA` below the frontier `f` (`BlockRecAt`), `d` in `dd` and `R` in `rs`, the program writes the
family `dichotomyMatrices BV Us` at `f + 2` (`IntMatFamilyAt`), within `time d s R` instructions
and `alloc d s R` cells. Memory below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 36) {BV : List (Vec n)} {Us : List (List (Vec n))}
    {RA f : ℕ} (hra : x.regs ra = RA) (hss : x.regs ss = Us.length)
    (hdd : x.regs dd = BV.length) (hrs : x.regs rs = rankSum Us) (hf : x.regs frontier = f)
    (hRA : RA + Us.length ≤ f)
    (hrec : ∀ (i : ℕ) (hi : i < Us.length), BlockRecAt w x.mem (x.mem (RA + i)) BV Us ⟨i, hi⟩ f)
    (hfit : Fits w (f + alloc BV.length Us.length (rankSum Us) + 1)) :
    ∃ y, ExecWithin w program x y (time BV.length Us.length (rankSum Us)) ∧
      y.regs fam = f + 2 ∧
      IntMatFamilyAt w y.mem (f + 2) (dichotomyMatrices BV Us) (y.regs frontier) ∧
      y.regs frontier = f + alloc BV.length Us.length (rankSum Us) ∧
      (∀ a < f, y.mem a = x.mem a) := by
  obtain ⟨p, hp⟩ : ∃ p, p = Us.length * (BV.length * rankSum Us) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = rankSum Us * BV.length * (BV.length * rankSum Us) + 2 := ⟨_, rfl⟩
  have hal : alloc BV.length Us.length (rankSum Us) = 5 + p + p * S := by
    rw [hp, hS]; rfl
  have htime : time BV.length Us.length (rankSum Us) = 7 * p + 62 * (p * S) + 31 := by
    rw [hp, hS]; rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h0 : Fits w 0 := (fits_self w).of_le (Nat.zero_le _)
  have hpS : p ≤ p * S := Nat.le_mul_of_pos_right _ (by omega)
  have hdR : BV.length * rankSum Us ≤ p * S := by
    rcases Nat.eq_zero_or_pos Us.length with hs | hs
    · -- no block, and hence `R = 0`
      have : rankSum Us = 0 := by
        have := rankSum_le_mul (Us := Us); rw [hs, Nat.zero_mul] at this; omega
      rw [this, Nat.mul_zero]; exact Nat.zero_le _
    · have : BV.length * rankSum Us ≤ p := by rw [hp]; exact Nat.le_mul_of_pos_left _ hs
      omega
  have hRd : rankSum Us * BV.length ≤ p * S := by rw [Nat.mul_comm]; exact hdR
  have hRdd : rankSum Us * BV.length * (BV.length * rankSum Us) ≤ p * S := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · rw [hp0, Nat.zero_mul]
      have : BV.length * rankSum Us = 0 := by
        rcases Nat.eq_zero_or_pos Us.length with hs | hs
        · have : rankSum Us = 0 := by
            have := rankSum_le_mul (Us := Us); rw [hs, Nat.zero_mul] at this; omega
          rw [this, Nat.mul_zero]
        · rw [hp] at hp0
          rcases Nat.eq_zero_or_pos (BV.length * rankSum Us) with h | h
          · exact h
          · have := Nat.mul_pos hs h; omega
      rw [this, Nat.mul_zero]
    · have : S ≤ p * S := Nat.le_mul_of_pos_left _ hp0
      omega
  have hep : ∀ e, e < p * S → e < Us.length * (BV.length * rankSum Us) *
      (rankSum Us * BV.length * (BV.length * rankSum Us) + 2) := by
    intro e he; rw [← hp, ← hS]; exact he
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (BV.length * rankSum Us) := hfit.of_le (by omega)
  have hf₄ : Fits w (rankSum Us * BV.length) := hfit.of_le (by omega)
  have hf₅ : Fits w p := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (rankSum Us * BV.length * (BV.length * rankSum Us)) := hfit.of_le (by omega)
  have hf₉ : Fits w S := hfit.of_le (by omega)
  have hf₁₀ : Fits w (f + 2 + 3) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (f + 2 + 3 + p) := hfit.of_le (by omega)
  have hf₁₂ : Fits w (p * S) := hfit.of_le (by omega)
  have hf₁₃ : Fits w (f + 2 + 3 + p + p * S) := hfit.of_le (by omega)
  unfold program init
  wram_exec [hf, hdd, hrs, hss]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : ∀ a < f, y₀.mem a = x.mem a := fun a ha => by subst hy₀; wram_simp
  have y₀sz : y₀.regs sz = S := by subst hy₀; wram_simp [hS]
  have y₀tb : y₀.regs tb = f + 2 + 3 + p := by subst hy₀; wram_simp [hf, hp]
  have y₀dst : y₀.regs dst = f + 2 + 3 := by subst hy₀; wram_simp [hf]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀pp : y₀.regs pp = p := by subst hy₀; wram_simp [hp]
  have y₀idx : y₀.regs idx = 0 := by subst hy₀; wram_simp
  have c₀ : y₀.mem f = 0 := by subst hy₀; wram_simp [hf]
  have c₁ : y₀.mem (f + 1) = 0 := by subst hy₀; wram_simp [hf]
  have c₂ : y₀.mem (f + 2) = p := by subst hy₀; wram_simp [hf, hp]
  have c₃ : y₀.mem (f + 2 + 1) = rankSum Us * BV.length := by subst hy₀; wram_simp [hf]
  have c₄ : y₀.mem (f + 2 + 2) = BV.length * rankSum Us := by subst hy₀; wram_simp [hf]
  -- 1. the table pointers
  obtain ⟨y₁, hrun₁, hR₁, hidx₁, hpre₁, hout₁⟩ := prefix_loop (idx := idx) (lim := pp) (N := p)
    (T := 5) (D := f + 2 + 3) (body := ptrBody) (RegInv y₀)
    (fun g => f + 2 + 3 + p + g * S) y₀.mem
    (fun y hy => by rw [hy pp (by decide) (by decide), y₀pp])
    (fun y hy hlt _ => ptr_exec y₀ y₀sz y₀tb y₀dst y₀one (hfit.of_le (by omega))
      (hfit.of_le (by omega)) y hy hlt)
    (fun _ _ _ => rfl) y₀idx rfl
  refine WP.of_execWithin hrun₁ ?_
  have k₁ : ∀ q : Fin 36, q.val < 20 → q ≠ idx → y₁.regs q = y₀.regs q := hR₁
  have y₁pp : y₁.regs pp = p := by rw [k₁ pp (by decide) (by decide), y₀pp]
  have y₁sz : y₁.regs sz = S := by rw [k₁ sz (by decide) (by decide), y₀sz]
  have y₁tb : y₁.regs tb = f + 2 + 3 + p := by rw [k₁ tb (by decide) (by decide), y₀tb]
  wram_exec [y₁pp, y₁sz]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  have hR₂ : ∀ q : Fin 36, q.val < 20 → q ≠ idx → q ≠ tot → y₂.regs q = y₁.regs q := by
    intro q _ h₁ h₂; subst hy₂; wram_simp
  have y₂tot : y₂.regs tot = p * S := by subst hy₂; wram_simp
  have y₂idx : y₂.regs idx = 0 := by subst hy₂; wram_simp
  have y₂r : ∀ q : Fin 36, q.val < 17 → y₂.regs q = y₀.regs q := by
    intro q hq
    rw [hR₂ q (by omega) (ne_of_val_lt hq (by decide)) (ne_of_val_lt hq (by decide)),
      k₁ q (by omega) (ne_of_val_lt hq (by decide))]
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [em₂, hout₁ a (by omega), em₀ a ha]
  have hrec₂ : ∀ (i : ℕ) (hi : i < Us.length),
      BlockRecAt w y₂.mem (y₂.mem (RA + i)) BV Us ⟨i, hi⟩ f := by
    intro i hi
    rw [m₂ (RA + i) (by omega)]
    exact (hrec i hi).mono_mem m₂
  -- 2. the cells of the tables
  obtain ⟨y₃, hrun₃, hR₃, hidx₃, hpre₃, hout₃⟩ := prefix_loop (idx := idx) (lim := tot)
    (N := p * S) (T := 60) (D := f + 2 + 3 + p) (body := cellBody) (RegInv y₂)
    (cellVal y₂.mem RA BV.length (rankSum Us) S (BV.length * rankSum Us)
      (rankSum Us * BV.length) f) y₂.mem
    (fun y hy => by rw [hy tot (by decide) (by decide), y₂tot])
    (fun y hy hlt hm => cell_exec y₂ (RA := RA) (d := BV.length) (R := rankSum Us) (S := S)
      (nc := BV.length * rankSum Us) (nr := rankSum Us * BV.length) (Z := f)
      (TB := f + 2 + 3 + p) (N := p * S)
      (by rw [y₂r ra (by decide)]; subst hy₀; wram_simp [hra])
      (by rw [y₂r dd (by decide)]; subst hy₀; wram_simp [hdd])
      (by rw [y₂r rs (by decide)]; subst hy₀; wram_simp [hrs])
      (by rw [y₂r one (by decide), y₀one])
      (by rw [y₂r two (by decide)]; subst hy₀; wram_simp)
      (by rw [y₂r three (by decide)]; subst hy₀; wram_simp)
      (by rw [y₂r zero (by decide)]; subst hy₀; wram_simp)
      (by rw [y₂r zp (by decide)]; subst hy₀; wram_simp [hf])
      (by rw [y₂r dR (by decide)]; subst hy₀; wram_simp [hdd, hrs])
      (by rw [y₂r ncol (by decide)]; subst hy₀; wram_simp [hdd, hrs])
      (by rw [y₂r nrow (by decide)]; subst hy₀; wram_simp [hdd, hrs])
      (by rw [y₂r sz (by decide), y₀sz])
      (by rw [y₂r tb (by decide), y₀tb])
      (fun e he => by rw [hS]; exact readsOK_of_rec hRA (by omega) hrec₂ e (hep e he))
      (hfit.of_le (by omega)) y hy hlt hm)
    (fun _ _ _ => rfl) y₂idx rfl
  refine WP.of_execWithin hrun₃ ?_
  have k₃ : ∀ q : Fin 36, q.val < 20 → q ≠ idx → y₃.regs q = y₂.regs q := hR₃
  have y₃tb : y₃.regs tb = f + 2 + 3 + p := by
    rw [k₃ tb (by decide) (by decide), y₂r tb (by decide), y₀tb]
  have y₃tot : y₃.regs tot = p * S := by rw [k₃ tot (by decide) (by decide), y₂tot]
  have y₃fam : y₃.regs fam = f + 2 := by
    rw [k₃ fam (by decide) (by decide), y₂r fam (by decide)]; subst hy₀; wram_simp [hf]
  wram_exec [y₃tb, y₃tot]
  have hm₃ : ∀ a, ¬(f + 2 + 3 + p ≤ a ∧ a < f + 2 + 3 + p + p * S) → y₃.mem a = y₁.mem a :=
    fun a ha => by rw [hout₃ a ha, em₂]
  refine ⟨by wram_simp [y₃fam], ?_, by wram_simp; rw [hal]; omega,
    fun a ha => by wram_simp; rw [hm₃ a (by omega), hout₁ a (by omega), em₀ a ha]⟩
  wram_simp
  subst hp hS
  refine family_at hrec₂ (fun a ha => by rw [hm₃ a (by omega), em₂])
    (by rw [hm₃ f (by omega), hout₁ f (by omega), c₀])
    (by rw [hm₃ (f + 1) (by omega), hout₁ (f + 1) (by omega), c₁])
    (by rw [hm₃ (f + 2) (by omega), hout₁ (f + 2) (by omega), c₂])
    (by rw [hm₃ (f + 2 + 1) (by omega), hout₁ (f + 2 + 1) (by omega), c₃])
    (by rw [hm₃ (f + 2 + 2) (by omega), hout₁ (f + 2 + 2) (by omega), c₄])
    (fun g hg => by rw [hm₃ _ (by omega), hpre₁ g hg]) le_rfl (by omega)
    (fun e he => hpre₃ e he)

end Family

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-- `Family.time` is monotone in `R`. -/
theorem family_time_mono {d s R R' : ℕ} (h : R ≤ R') : Family.time d s R ≤ Family.time d s R' := by
  unfold Family.time; gcongr

/-- `Family.alloc` is monotone in `R`. -/
theorem family_alloc_mono {d s R R' : ℕ} (h : R ≤ R') :
    Family.alloc d s R ≤ Family.alloc d s R' := by
  unfold Family.alloc; gcongr

/-! ### Before the oracle: the integer matrices and the block records -/

namespace PhaseA

/-- `Gather.pp` in the bank. -/
abbrev gPp : Fin 186 := 0
/-- `Gather.cnt` in the bank. -/
abbrev gCnt : Fin 186 := 1
/-- `Gather.wd` in the bank. -/
abbrev gWd : Fin 186 := 2
/-- `Gather.tr` in the bank. -/
abbrev gTr : Fin 186 := 3
/-- `Gather.h1` in the bank. -/
abbrev gH1 : Fin 186 := 4
/-- `Gather.h2` in the bank. -/
abbrev gH2 : Fin 186 := 5
/-- `Gather.frontier` in the bank. -/
abbrev gFrontier : Fin 186 := 6
/-- `Gather.res` in the bank. -/
abbrev gRes : Fin 186 := 7
/-- `ChainToArray.hd` in the bank. -/
abbrev caHd : Fin 186 := 0
/-- `ChainToArray.cnt` in the bank. -/
abbrev caCnt : Fin 186 := 1
/-- `ChainToArray.frontier` in the bank. -/
abbrev caFrontier : Fin 186 := 2
/-- `ChainToArray.res` in the bank. -/
abbrev caRes : Fin 186 := 3
/-- `Family.ra` in the bank. -/
abbrev fmRa : Fin 186 := 0
/-- `Family.ss` in the bank. -/
abbrev fmSs : Fin 186 := 1
/-- `Family.dd` in the bank. -/
abbrev fmDd : Fin 186 := 2
/-- `Family.rs` in the bank. -/
abbrev fmRs : Fin 186 := 3
/-- `Family.frontier` in the bank. -/
abbrev fmFrontier : Fin 186 := 4
/-- `Family.fam` in the bank. -/
abbrev fmFam : Fin 186 := 5
/-- `Block.pUs` in the bank. -/
abbrev blPUs : Fin 186 := 140
/-- `Block.ct` in the bank. -/
abbrev blCt : Fin 186 := 141
/-- `Block.nn` in the bank. -/
abbrev blNn : Fin 186 := 142
/-- `Block.dd` in the bank. -/
abbrev blDd : Fin 186 := 143
/-- `Block.ss` in the bank. -/
abbrev blSs : Fin 186 := 144
/-- `Block.beta` in the bank. -/
abbrev blBeta : Fin 186 := 145
/-- `Block.half` in the bank. -/
abbrev blHalf : Fin 186 := 146
/-- `Block.frontier` in the bank. -/
abbrev blFrontier : Fin 186 := 147
/-- `Block.off` in the bank. -/
abbrev blOff : Fin 186 := 149
/-- `Block.rhead` in the bank. -/
abbrev blRhead : Fin 186 := 150
/-- The address of the basis `BV` (preserved). -/
abbrev pBV : Fin 186 := 170
/-- The address of the lists `Us` (preserved). -/
abbrev pUs : Fin 186 := 171
/-- The radix (preserved). -/
abbrev beta : Fin 186 := 172
/-- The half width (preserved). -/
abbrev half : Fin 186 := 173
/-- The frontier. -/
abbrev frontier : Fin 186 := 174
/-- Constant one. -/
abbrev one : Fin 186 := 175
/-- Constant two. -/
abbrev two : Fin 186 := 176
/-- The number `d` of vectors of `BV`. -/
abbrev dd : Fin 186 := 177
/-- The dimension `n`. -/
abbrev nn : Fin 186 := 178
/-- The number `s` of lists. -/
abbrev ss : Fin 186 := 179
/-- The column table of `BV`. -/
abbrev ct : Fin 186 := 180
/-- The chain of block records. -/
abbrev rh : Fin 186 := 181
/-- The sum `R` of the ranks. -/
abbrev rs : Fin 186 := 182
/-- The array of block records. -/
abbrev ra : Fin 186 := 183
/-- The family of integer matrices. -/
abbrev fam : Fin 186 := 184
/-- Scratch. -/
abbrev t : Fin 186 := 185

/-- **Before the oracle**: the column table of `BV` (`Gather`), the blocks (`Block.program`), the
array of block records (`ChainToArray`) and the family of integer matrices (`Family`). -/
def program : Code .standard 186 := ram[
  one ← #1; two ← #2; dd ← *pBV; t ← pBV + one; nn ← *t; ss ← *pUs;
  gPp ← pBV + two; gCnt ← nn * dd; gWd ← dd; gTr ← one; gH1 ← nn; gH2 ← dd;
  gFrontier ← frontier;
  ⟪Gather.program.rename (natBank (by norm_num))⟫;
  ct ← gRes; frontier ← gFrontier;
  blPUs ← pUs; blCt ← ct; blNn ← nn; blDd ← dd; blSs ← ss; blBeta ← beta; blHalf ← half;
  blFrontier ← frontier;
  ⟪Block.program.rename (natBank (by norm_num))⟫;
  rh ← blRhead; rs ← blOff; frontier ← blFrontier;
  caHd ← rh; caCnt ← ss; caFrontier ← frontier;
  ⟪ChainToArray.program.rename (natBank (by norm_num))⟫;
  ra ← caRes; frontier ← caFrontier;
  fmRa ← ra; fmSs ← ss; fmDd ← dd; fmRs ← rs; fmFrontier ← frontier;
  ⟪Family.program.rename (natBank (by norm_num))⟫;
  fam ← fmFam; frontier ← fmFrontier ]

/-- The instruction bound, for `n`, `d`, `s` lists of at most `N` vectors, and entries of at most
`β` bits. -/
def time (n d s N β : ℕ) : ℕ :=
  Gather.time (n * d) + Block.time n d s N β + ChainToArray.time s + Family.time d s (s * n) + 100

/-- The cells allocated. -/
def alloc (n d s N β : ℕ) : ℕ :=
  (2 + n * d) + Block.alloc n d s N β + s + Family.alloc d s (s * n)

set_option maxHeartbeats 1000000 in
/-- **Before the oracle.** For the basis `BV` at `pBV` (`VecListAt`) and the lists `Us` at `pUs`
(`VecListListAt`) below the frontier `f`, with lists of at most `N` vectors and entries of at most
`β` bits, the program writes the family `dichotomyMatrices BV Us` (`IntMatFamilyAt`) at `fam`, and
leaves the array of the `s` block records (`BlockRecAt`) at `ra`, `R` in `rs`, `d`, `n`, `s` in
`dd`, `nn`, `ss`, within `time n d s N β` instructions and `alloc n d s N β` cells. Memory below
`f`, the inputs, the radix and the half width are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 186) {BV : List (Vec n)} {Us : List (List (Vec n))}
    {N β f pB pU : ℕ} (hBV : VecListAt w x.mem pB BV.get f) (hUs : VecListListAt w x.mem pU Us f)
    (hN : ∀ L ∈ Us, L.length ≤ N) (hbB : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hbU : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hpBV : x.regs pBV = pB) (hpUs : x.regs pUs = pU) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hfit : Fits w (f + alloc n BV.length Us.length N β + 1)) :
    ∃ y, ExecWithin w program x y (time n BV.length Us.length N β) ∧
      IntMatFamilyAt w y.mem (y.regs fam) (dichotomyMatrices BV Us) (y.regs frontier) ∧
      y.regs ra + Us.length ≤ y.regs frontier ∧
      (∀ (i : ℕ) (hi : i < Us.length),
        BlockRecAt w y.mem (y.mem (y.regs ra + i)) BV Us ⟨i, hi⟩ (y.regs frontier)) ∧
      y.regs rs = rankSum Us ∧ y.regs dd = BV.length ∧ y.regs nn = n ∧ y.regs ss = Us.length ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n BV.length Us.length N β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pBV = pB ∧ y.regs pUs = pU := by
  have hB₁ : pB + 1 + BV.length < f := hBV.1
  have hB₂ : x.mem pB = BV.length := hBV.2.1
  have hB₃ : x.mem (pB + 1) = n := hBV.2.2.1
  have hU₁ : pU + Us.length < f := hUs.1
  have hU₂ : x.mem pU = Us.length := hUs.2.1
  have hal : alloc n BV.length Us.length N β = (2 + n * BV.length) +
      Block.alloc n BV.length Us.length N β + Us.length +
      Family.alloc BV.length Us.length (Us.length * n) := rfl
  have hR : rankSum Us ≤ Us.length * n := rankSum_le_mul
  have hFA : Family.alloc BV.length Us.length (rankSum Us) ≤
      Family.alloc BV.length Us.length (Us.length * n) := family_alloc_mono hR
  have hFT : Family.time BV.length Us.length (rankSum Us) ≤
      Family.time BV.length Us.length (Us.length * n) := family_time_mono hR
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (pB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (pB + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (n * BV.length) := hfit.of_le (by omega)
  unfold program
  -- 1. the column table of `BV`
  wram_exec [hpBV, hB₂, hB₃, hpUs, hU₂, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (Gather.exec (x₁.comap (natBank (k := 16) (n := 186) (by norm_num)))
    (P := pB + 2) (N := n * BV.length) (W := BV.length) (b := 1) (H₁ := n) (H₂ := BV.length)
    (f := f)
    (by show x₁.regs gPp = pB + 2; subst hx₁; wram_simp)
    (by show x₁.regs gCnt = n * BV.length; subst hx₁; wram_simp)
    (by show x₁.regs gWd = BV.length; subst hx₁; wram_simp)
    (by show x₁.regs gTr = 1; subst hx₁; wram_simp)
    (by show x₁.regs gH1 = n; subst hx₁; wram_simp)
    (by show x₁.regs gH2 = BV.length; subst hx₁; wram_simp)
    (by show x₁.regs gFrontier = f; subst hx₁; wram_simp)
    (by simp only [Data.comap_mem]; rw [em₁]; exact colTable_rd hBV)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hfr₁, hh₁, hh₂, hcells₁, hmem₁, -, -, -, -⟩,
      hout₁⟩
  have hres₁' : y₁.regs gRes = f := hres₁
  have hfr₁' : y₁.regs gFrontier = f + 2 + n * BV.length := hfr₁
  have hmF₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hCT : RatTableAt w y₁.mem f (colTable BV) (f + 2 + n * BV.length) :=
    colTable_at hBV hmF₁ (by omega) le_rfl hh₁ hh₂ (fun e he => by rw [hcells₁ e he, em₁])
  have g₁ : ∀ q : Fin 186, 16 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs pUs = pU ∧ y₁.regs nn = n ∧ y₁.regs dd = BV.length ∧
      y₁.regs ss = Us.length ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hpUs, hbeta, hhalf]
  obtain ⟨k₁u, k₁n, k₁d, k₁s, k₁b, k₁h⟩ := k₁
  -- 2. the blocks
  wram_exec [hres₁', hfr₁', k₁u, k₁n, k₁d, k₁s, k₁b, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hm₂ : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [em₂, hmF₁ a ha]
  wram_call (Block.exec hw (x₂.comap (natBank (k := 170) (n := 186) (by norm_num)))
    (BV := BV) (Us := Us) (N := N) (β := β) (f := f + 2 + n * BV.length) (pU := pU)
    (by show VecListListAt w x₂.mem pU Us (f + 2 + n * BV.length)
        refine ⟨by have := hUs.1; omega, by rw [hm₂ pU (by omega)]; exact hU₂, fun i hi => ?_⟩
        rw [hm₂ _ (by omega)]
        exact Proj.vecListAt_mono ((hUs.2.2 i hi).mono_mem hm₂) (by omega))
    (by show RatTableAt w x₂.mem (x₂.regs blCt) (colTable BV) (f + 2 + n * BV.length)
        rw [em₂, show x₂.regs blCt = f by subst hx₂; wram_simp]
        exact hCT)
    hN hbB hbU
    (by show x₂.regs blPUs = pU; subst hx₂; wram_simp)
    (by show x₂.regs blNn = n; subst hx₂; wram_simp)
    (by show x₂.regs blDd = BV.length; subst hx₂; wram_simp)
    (by show x₂.regs blSs = Us.length; subst hx₂; wram_simp)
    (by show x₂.regs blBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs blHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs blFrontier = f + 2 + n * BV.length; subst hx₂; wram_simp)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨⟨rp, hch₂, hrec₂⟩, hoff₂, hlo₂, hhi₂, hmem₂, -⟩,
      hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs blFrontier = F' := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ h, y₂.regs blRhead = h := ⟨_, rfl⟩
  have hch₂' : ChainAt y₂.mem Us.length H₂ rp F₂ := by rw [← hF₂, ← hH₂]; exact hch₂
  have hrec₂' : ∀ (j : ℕ) (hj : j < Us.length), BlockRecAt w y₂.mem (rp j) BV Us ⟨j, hj⟩ F₂ :=
    fun j hj => hF₂ ▸ hrec₂ j hj
  have hoff₂' : y₂.regs blOff = rankSum Us := hoff₂
  have hlo₂' : f + 2 + n * BV.length ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ f + 2 + n * BV.length + Block.alloc n BV.length Us.length N β := hF₂ ▸ hhi₂
  have hmF₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), hm₂ a ha]
  have g₂ : ∀ q : Fin 186, 170 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs ss = Us.length ∧ y₂.regs dd = BV.length ∧ y₂.regs nn = n := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;> wram_simp [k₁s, k₁d, k₁n]
  obtain ⟨k₂s, k₂d, k₂n⟩ := k₂
  -- 3. the array of block records
  wram_exec [hH₂, hoff₂', hF₂, k₂s]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (ChainToArray.exec (x₃.comap (natBank (k := 10) (n := 186) (by norm_num)))
    (v := rp) (h := H₂) (N := Us.length) (f := F₂)
    (by show x₃.regs caHd = H₂; subst hx₃; wram_simp)
    (by show x₃.regs caCnt = Us.length; subst hx₃; wram_simp)
    (by show x₃.regs caFrontier = F₂; subst hx₃; wram_simp)
    (by show ChainAt x₃.mem Us.length H₂ rp F₂; rw [em₃]; exact hch₂')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hfr₃, hcells₃, hmem₃⟩, hout₃⟩
  have hres₃' : y₃.regs caRes = F₂ := hres₃
  have hfr₃' : y₃.regs caFrontier = F₂ + Us.length := hfr₃
  have hmF₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 186, 10 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ hq)
  have k₃ : y₃.regs ss = Us.length ∧ y₃.regs dd = BV.length ∧ y₃.regs rs = rankSum Us := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;> wram_simp [k₂s, k₂d, hoff₂']
  obtain ⟨k₃s, k₃d, k₃r⟩ := k₃
  have hrec₃ : ∀ (i : ℕ) (hi : i < Us.length),
      BlockRecAt w y₃.mem (y₃.mem (F₂ + i)) BV Us ⟨i, hi⟩ (F₂ + Us.length) := by
    intro i hi
    rw [hcells₃ i hi]
    exact ((hrec₂' i hi).mono_mem hmF₃).mono (by omega)
  -- 4. the family
  wram_exec [hres₃', hfr₃', k₃s, k₃d, k₃r]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (Family.exec hw (x₄.comap (natBank (k := 36) (n := 186) (by norm_num)))
    (BV := BV) (Us := Us) (RA := F₂) (f := F₂ + Us.length)
    (by show x₄.regs fmRa = F₂; subst hx₄; wram_simp)
    (by show x₄.regs fmSs = Us.length; subst hx₄; wram_simp)
    (by show x₄.regs fmDd = BV.length; subst hx₄; wram_simp)
    (by show x₄.regs fmRs = rankSum Us; subst hx₄; wram_simp)
    (by show x₄.regs fmFrontier = F₂ + Us.length; subst hx₄; wram_simp)
    le_rfl (by simp only [Data.comap_mem]; rw [em₄]; exact hrec₃) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hfam₄, hFam₄, hfr₄, hmem₄⟩, hout₄⟩
  have hfam₄' : y₄.regs fmFam = F₂ + Us.length + 2 := hfam₄
  have hfr₄' : y₄.regs fmFrontier = F₂ + Us.length +
      Family.alloc BV.length Us.length (rankSum Us) := hfr₄
  have hFam₄' : IntMatFamilyAt w y₄.mem (F₂ + Us.length + 2) (dichotomyMatrices BV Us)
      (F₂ + Us.length + Family.alloc BV.length Us.length (rankSum Us)) := hfr₄ ▸ hFam₄
  have hmF₄ : ∀ a < F₂ + Us.length, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have g₄ : ∀ q : Fin 186, 36 ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q (natBank_ne _ hq)
  wram_exec [hfam₄', hfr₄']
  -- the postcondition
  have hGt : Gather.time (n * BV.length) + Block.time n BV.length Us.length N β +
      ChainToArray.time Us.length + Family.time BV.length Us.length (rankSum Us) + 100 ≤
      time n BV.length Us.length N β := by unfold time; omega
  have hreg : ∀ q : Fin 186, 170 ≤ q.val → q ≠ fam → q ≠ frontier → q ≠ ra → q ≠ rs →
      q ≠ rh → q ≠ ct → q ≠ t → q ≠ one → q ≠ two → q ≠ dd → q ≠ nn → q ≠ ss →
      y₄.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
    have nb : ∀ j : Fin 186, j.val < 170 → q ≠ j := fun j hj h => by rw [h] at hq; omega
    have a₁ : q ≠ fmRa := nb _ (by decide)
    have a₂ : q ≠ fmSs := nb _ (by decide)
    have a₃ : q ≠ fmDd := nb _ (by decide)
    have a₄ : q ≠ fmRs := nb _ (by decide)
    have a₅ : q ≠ fmFrontier := nb _ (by decide)
    have a₆ : q ≠ caHd := nb _ (by decide)
    have a₇ : q ≠ caCnt := nb _ (by decide)
    have a₈ : q ≠ caFrontier := nb _ (by decide)
    have a₉ : q ≠ blPUs := nb _ (by decide)
    have a₁₀ : q ≠ blCt := nb _ (by decide)
    have a₁₁ : q ≠ blNn := nb _ (by decide)
    have a₁₂ : q ≠ blDd := nb _ (by decide)
    have a₁₃ : q ≠ blSs := nb _ (by decide)
    have a₁₄ : q ≠ blBeta := nb _ (by decide)
    have a₁₅ : q ≠ blHalf := nb _ (by decide)
    have a₁₆ : q ≠ blFrontier := nb _ (by decide)
    have a₁₇ : q ≠ gPp := nb _ (by decide)
    have a₁₈ : q ≠ gCnt := nb _ (by decide)
    have a₁₉ : q ≠ gWd := nb _ (by decide)
    have a₂₀ : q ≠ gTr := nb _ (by decide)
    have a₂₁ : q ≠ gH1 := nb _ (by decide)
    have a₂₂ : q ≠ gH2 := nb _ (by decide)
    have a₂₃ : q ≠ gFrontier := nb _ (by decide)
    rw [g₄ q (by omega)]; subst hx₄; wram_simp
    rw [g₃ q (by omega)]; subst hx₃; wram_simp
    rw [g₂ q hq]; subst hx₂; wram_simp
    rw [g₁ q (by omega)]; subst hx₁; wram_simp
  have y₄ra' : y₄.regs ra = F₂ := by rw [g₄ ra (by decide)]; subst hx₄; wram_simp
  refine ⟨?_, ?_, by wram_simp [y₄ra']; omega, fun i hi => ?_, ?_, ?_, ?_, ?_,
    by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · wram_simp; exact hFam₄'
  · have y₄ra : y₄.regs ra = F₂ := by
      rw [g₄ ra (by decide)]; subst hx₄; wram_simp
    wram_simp
    rw [y₄ra, hmF₄ (F₂ + i) (by omega)]
    exact ((hrec₃ i hi).mono_mem hmF₄).mono (by omega)
  · wram_simp
    rw [g₄ rs (by decide)]; subst hx₄; wram_simp [k₃r]
  · wram_simp
    rw [g₄ dd (by decide)]; subst hx₄; wram_simp [k₃d]
  · wram_simp
    rw [g₄ nn (by decide), show x₄.regs nn = y₃.regs nn by subst hx₄; wram_simp,
      g₃ nn (by decide), show x₃.regs nn = y₂.regs nn by subst hx₃; wram_simp, k₂n]
  · wram_simp
    rw [g₄ ss (by decide)]; subst hx₄; wram_simp [k₃s]
  · wram_simp
    rw [hmF₄ a (by omega), hmF₃ a (by omega), hmF₂ a ha]
  · wram_simp
    rw [hreg beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [hreg half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp
    rw [hreg pBV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpBV]
  · wram_simp
    rw [hreg pUs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hpUs]

end PhaseA

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-- **Frame above a bound for vectors.** A vector whose length cell, pointer cells, rationals and
their numerators and denominators lie at or above `L` stays valid when memory is unchanged on
`[L, F)`. -/
theorem vecAt_of_eq_above {w : ℕ} {m m' : ℕ → ℕ} {q k F L : ℕ} {v : Fin k → ℚ}
    (h : VecAt w m q v F) (hq : L ≤ q)
    (hab : ∀ i : Fin k, L ≤ m (q + 1 + i) ∧ m (q + 1 + i) + 2 ≤ m (m (q + 1 + i)) ∧
      m (q + 1 + i) + 2 ≤ m (m (q + 1 + i) + 1))
    (hm : ∀ a, L ≤ a → a < F → m' a = m a) : VecAt w m' q v F := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, by rw [hm q hq (by omega), h₂], fun i => ?_⟩
  have hi := i.2
  rw [hm (q + 1 + i) (by omega) (by omega)]
  obtain ⟨a₁, a₂, a₃⟩ := hab i
  exact Proj.ratAt_of_eq_above (h₃ i) a₁ (by omega) (by omega) hm

/-- The above-facts survive memory changes on `[L, F)` that leave the cells read unchanged. -/
theorem above_of_eq {w : ℕ} {m m' : ℕ → ℕ} {q k F L : ℕ} {v : Fin k → ℚ}
    (h : VecAt w m q v F) (hq : L ≤ q)
    (hab : ∀ i : Fin k, L ≤ m (q + 1 + i) ∧ m (q + 1 + i) + 2 ≤ m (m (q + 1 + i)) ∧
      m (q + 1 + i) + 2 ≤ m (m (q + 1 + i) + 1))
    (hm : ∀ a, L ≤ a → a < F → m' a = m a) :
    ∀ i : Fin k, L ≤ m' (q + 1 + i) ∧ m' (q + 1 + i) + 2 ≤ m' (m' (q + 1 + i)) ∧
      m' (q + 1 + i) + 2 ≤ m' (m' (q + 1 + i) + 1) := by
  intro i
  have hi := i.2
  have hqk := h.1
  obtain ⟨a₁, a₂, a₃⟩ := hab i
  have hr := (h.2.2 i).1
  have e₁ : m' (q + 1 + i) = m (q + 1 + i) := hm _ (by omega) (by omega)
  rw [e₁, hm _ (by omega) (by omega), hm _ (by omega) (by omega)]
  exact ⟨a₁, a₂, a₃⟩

/-! ### After the oracle: the output vectors -/

namespace PhaseB

/-- `Coeff.pm` in the bank. -/
abbrev cfPm : Fin 135 := 0
/-- `Coeff.base` in the bank. -/
abbrev cfBase : Fin 135 := 1
/-- `Coeff.nc` in the bank. -/
abbrev cfNc : Fin 135 := 2
/-- `Coeff.col` in the bank. -/
abbrev cfCol : Fin 135 := 3
/-- `Coeff.cnt` in the bank. -/
abbrev cfCnt : Fin 135 := 4
/-- `Coeff.frontier` in the bank. -/
abbrev cfFrontier : Fin 135 := 5
/-- `Coeff.res` in the bank. -/
abbrev cfRes : Fin 135 := 6
/-- `LinComb.pv` in the bank. -/
abbrev lcPv : Fin 135 := 90
/-- `LinComb.pc` in the bank. -/
abbrev lcPc : Fin 135 := 91
/-- `LinComb.beta` in the bank. -/
abbrev lcBeta : Fin 135 := 92
/-- `LinComb.half` in the bank. -/
abbrev lcHalf : Fin 135 := 93
/-- `LinComb.frontier` in the bank. -/
abbrev lcFrontier : Fin 135 := 94
/-- `LinComb.res` in the bank. -/
abbrev lcRes : Fin 135 := 95
/-- The array of block records (preserved). -/
abbrev ra : Fin 135 := 106
/-- The address of the projector (preserved). -/
abbrev mp : Fin 135 := 107
/-- The dimension `n` (preserved). -/
abbrev nn : Fin 135 := 108
/-- The number `d` of vectors of `BV` (preserved). -/
abbrev dd : Fin 135 := 109
/-- The number `s` of lists (preserved). -/
abbrev ss : Fin 135 := 110
/-- The sum `R` of the ranks (preserved). -/
abbrev rs : Fin 135 := 111
/-- The radix (preserved). -/
abbrev beta : Fin 135 := 112
/-- The half width (preserved). -/
abbrev half : Fin 135 := 113
/-- The frontier. -/
abbrev frontier : Fin 135 := 114
/-- The result: the address of the list of output vectors. -/
abbrev out : Fin 135 := 115
/-- Constant one. -/
abbrev one : Fin 135 := 116
/-- Constant two. -/
abbrev two : Fin 135 := 117
/-- Constant three. -/
abbrev three : Fin 135 := 118
/-- `d R`. -/
abbrev dR : Fin 135 := 119
/-- `s d`. -/
abbrev sd : Fin 135 := 120
/-- The number `d R · s d` of output vectors. -/
abbrev nout : Fin 135 := 121
/-- The address of the pointer cells of the output. -/
abbrev ob : Fin 135 := 122
/-- The output index `e`. -/
abbrev ei : Fin 135 := 123
/-- The column `c = e / (s d)`. -/
abbrev cc : Fin 135 := 124
/-- The block `i = (e / d) mod s`. -/
abbrev bi : Fin 135 := 125
/-- The copy `j = e mod d`. -/
abbrev bj : Fin 135 := 126
/-- The record of block `i`. -/
abbrev rec : Fin 135 := 127
/-- The basis `Bᵢ`. -/
abbrev bbp : Fin 135 := 128
/-- `rᵢ`. -/
abbrev rr : Fin 135 := 129
/-- `offᵢ`. -/
abbrev off : Fin 135 := 130
/-- The first row `j R + offᵢ`. -/
abbrev base : Fin 135 := 131
/-- The coefficient vector. -/
abbrev cv : Fin 135 := 132
/-- Scratch. -/
abbrev t : Fin 135 := 133
/-- Scratch. -/
abbrev u : Fin 135 := 134

/-- The header of the output and the sizes. -/
def init : Code .standard 135 := ram[
  one ← #1; two ← #2; three ← #3; dR ← dd * rs; sd ← ss * dd; nout ← dR * sd;
  out ← frontier; *out ← nout; t ← out + one; *t ← nn; ob ← out + two; t ← ob + nout;
  frontier ← t; ei ← #0 ]

/-- One output vector `e`: decode `(c, i, j)`, read the record of block `i`, the coefficients
`M (j R + offᵢ + t) c` (`Coeff`), the linear combination with `Bᵢ` (`LinComb`), and its pointer. -/
def body : Code .standard 135 := ram[
  cc ← ei / sd; bi ← ei / dd; bi ← bi % ss; bj ← ei % dd;
  rec ← ra + bi; rec ← *rec; bbp ← *rec; t ← rec + two; rr ← *t; t ← rec + three; off ← *t;
  base ← bj * rs; base ← base + off;
  cfPm ← mp; cfBase ← base; cfNc ← dR; cfCol ← cc; cfCnt ← rr; cfFrontier ← frontier;
  ⟪Coeff.program.rename (natBank (by norm_num))⟫;
  cv ← cfRes; frontier ← cfFrontier;
  lcPv ← bbp; lcPc ← cv; lcBeta ← beta; lcHalf ← half; lcFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  t ← lcRes; u ← ob + ei; *u ← t; frontier ← lcFrontier; ei ← ei + one ]

/-- **After the oracle**: the list of output vectors of `dichotomyF`. -/
def program : Code .standard 135 := ram[
  ⟪init⟫;
  while ei < nout do [ ⟪body⟫ ] ]

/-- The bit bound `projBits + β` on the entries of the coefficients and of the bases. -/
def outBits (c n d s β : ℕ) : ℕ := projBits c n d s β + β

/-- The instruction bound of one output vector. -/
def bodyTime (c n d s β : ℕ) : ℕ :=
  Coeff.time n + 41000 * (n + 1) * (n + 1) ^ 3 * (outBits c n d s β + 1) *
    (outBits c n d s β + 1) ^ 2 + 40

/-- The cells allocated by one output vector. -/
def bodyAlloc (c n d s β : ℕ) : ℕ :=
  (1 + n) + 1000 * (n + 1) * (n + 1) ^ 3 * (outBits c n d s β + 1) * (outBits c n d s β + 1)

/-- The number `d R · s d` of output vectors, at `R ≤ s n`. -/
def noutBound (n d s : ℕ) : ℕ := d * (s * n) * (s * d)

/-- The instruction bound. -/
def time (c n d s β : ℕ) : ℕ := noutBound n d s * (bodyTime c n d s β + 2) + 20

/-- The cells allocated (the term `s d` only bounds the register `sd`). -/
def alloc (c n d s β : ℕ) : ℕ :=
  2 + noutBound n d s + noutBound n d s * bodyAlloc c n d s β + s * d

/-- The invariant of the loop over the output vectors after `e` of them, for the data `x₀` after
`init`, the initial frontier `f` and the cells `A` allocated by a round. -/
def Inv (w : ℕ) (x₀ : Data 135) (O : ShrunkSubspaceOracle) (BV : List (Vec n))
    (Us : List (List (Vec n))) (f A e : ℕ) (y : Data 135) : Prop :=
  (∀ q : Fin 135, 106 ≤ q.val → q.val < 123 → q ≠ frontier → y.regs q = x₀.regs q) ∧
  y.regs ei = e ∧ f + 2 + (dichotomyF O BV Us).length ≤ y.regs frontier ∧
  y.regs frontier ≤ f + 2 + (dichotomyF O BV Us).length + e * A ∧
  (∀ (e' : ℕ), e' < e → ∀ (he' : e' < (dichotomyF O BV Us).length),
    f + 2 + (dichotomyF O BV Us).length ≤ y.mem (f + 2 + e') ∧
    VecAt w y.mem (y.mem (f + 2 + e')) ((dichotomyF O BV Us).get ⟨e', he'⟩) (y.regs frontier) ∧
    ∀ i : Fin n, f + 2 + (dichotomyF O BV Us).length ≤ y.mem (y.mem (f + 2 + e') + 1 + i) ∧
      y.mem (y.mem (f + 2 + e') + 1 + i) + 2 ≤ y.mem (y.mem (y.mem (f + 2 + e') + 1 + i)) ∧
      y.mem (y.mem (f + 2 + e') + 1 + i) + 2 ≤ y.mem (y.mem (y.mem (f + 2 + e') + 1 + i) + 1)) ∧
  (∀ a < f + 2, y.mem a = x₀.mem a)

/-- The coefficients read by `Coeff` are those of `blockVec`. -/
theorem coeff_eq_blockVec {O : ShrunkSubspaceOracle} {BV : List (Vec n)}
    {Us : List (List (Vec n))} (c : Fin (BV.length * rankSum Us)) (i : Fin Us.length)
    (j : Fin BV.length) (hBr : ∀ t : Fin (blockRank Us i),
      j * rankSum Us + blockOff Us i + t < BV.length * rankSum Us) :
    (∑ t : Fin (blockRank Us i), O.run (dichotomyMatrices BV Us)
      ⟨j * rankSum Us + blockOff Us i + t, hBr t⟩ c • (blockBasis Us i).get t) =
      blockVec BV Us (fun r => O.run (dichotomyMatrices BV Us) r c) i j := by
  rw [blockVec_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  apply Fin.ext
  rw [inEquiv_val]
  simp only
  ring

set_option maxHeartbeats 2000000 in
/-- **One output vector.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 135) {O : ShrunkSubspaceOracle}
    {BV : List (Vec n)} {Us : List (List (Vec n))} {β f RA MP : ℕ}
    (hbB : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hbU : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hRA : RA + Us.length ≤ f)
    (hrec : ∀ (i : ℕ) (hi : i < Us.length), BlockRecAt w x₀.mem (x₀.mem (RA + i)) BV Us ⟨i, hi⟩ f)
    (hM : MatAt w x₀.mem MP (O.run (dichotomyMatrices BV Us)) f)
    (hra : x₀.regs ra = RA) (hmp : x₀.regs mp = MP) (hdd : x₀.regs dd = BV.length)
    (hss : x₀.regs ss = Us.length) (hrs : x₀.regs rs = rankSum Us)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2) (hone : x₀.regs one = 1)
    (htwo : x₀.regs two = 2) (hthree : x₀.regs three = 3)
    (hdR : x₀.regs dR = BV.length * rankSum Us) (hsd : x₀.regs sd = Us.length * BV.length)
    (hob : x₀.regs ob = f + 2)
    (hfit : Fits w (f + 2 + (dichotomyF O BV Us).length +
      (dichotomyF O BV Us).length * bodyAlloc O.c n BV.length Us.length β + 1))
    (y : Data 135)
    (hy : Inv w x₀ O BV Us f (bodyAlloc O.c n BV.length Us.length β) (y.regs ei) y)
    (hlt : y.regs ei < (dichotomyF O BV Us).length) :
    ∃ z, ExecWithin w body y z (bodyTime O.c n BV.length Us.length β) ∧
      Inv w x₀ O BV Us f (bodyAlloc O.c n BV.length Us.length β) (y.regs ei + 1) z ∧
      z.regs ei = y.regs ei + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ei = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hei, hF0, hF1, hout, hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF1 hout
  have hNO' : (dichotomyF O BV Us).length = BV.length * rankSum Us * (Us.length * BV.length) :=
    length_dichotomyF O
  have r : ∀ q : Fin 135, 106 ≤ q.val → q.val < 123 → q ≠ frontier → y.regs q = x₀.regs q :=
    hregs
  have r_ra : y.regs ra = RA := by rw [r ra (by decide) (by decide) (by decide), hra]
  have r_mp : y.regs mp = MP := by rw [r mp (by decide) (by decide) (by decide), hmp]
  have r_dd : y.regs dd = BV.length := by rw [r dd (by decide) (by decide) (by decide), hdd]
  have r_ss : y.regs ss = Us.length := by rw [r ss (by decide) (by decide) (by decide), hss]
  have r_rs : y.regs rs = rankSum Us := by rw [r rs (by decide) (by decide) (by decide), hrs]
  have r_beta : y.regs beta = radix w := by
    rw [r beta (by decide) (by decide) (by decide), hbeta]
  have r_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide) (by decide), hhalf]
  have r_one : y.regs one = 1 := by rw [r one (by decide) (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [r two (by decide) (by decide) (by decide), htwo]
  have r_three : y.regs three = 3 := by
    rw [r three (by decide) (by decide) (by decide), hthree]
  have r_dR : y.regs dR = BV.length * rankSum Us := by
    rw [r dR (by decide) (by decide) (by decide), hdR]
  have r_sd : y.regs sd = Us.length * BV.length := by
    rw [r sd (by decide) (by decide) (by decide), hsd]
  have r_ob : y.regs ob = f + 2 := by rw [r ob (by decide) (by decide) (by decide), hob]
  -- the decoding of `e`
  have hsd0 : 0 < Us.length * BV.length := by
    rcases Nat.eq_zero_or_pos (Us.length * BV.length) with h | h
    · rw [hNO', h, Nat.mul_zero] at hlt; omega
    · exact h
  have hs0 : 0 < Us.length := Nat.pos_of_mul_pos_right hsd0
  have hd0 : 0 < BV.length := Nat.pos_of_mul_pos_left hsd0
  have hc : e / (Us.length * BV.length) < BV.length * rankSum Us :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; rw [hNO'] at hlt; exact hlt)
  have hi : e / BV.length % Us.length < Us.length := Nat.mod_lt _ hs0
  have hj : e % BV.length < BV.length := Nat.mod_lt _ hd0
  obtain ⟨c, hcdef⟩ : ∃ c, e / (Us.length * BV.length) = c := ⟨_, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, e / BV.length = i := ⟨_, rfl⟩
  obtain ⟨i, hidef⟩ : ∃ i', i₀ % Us.length = i' := ⟨_, rfl⟩
  obtain ⟨j, hjdef⟩ : ∃ j', e % BV.length = j' := ⟨_, rfl⟩
  rw [hcdef] at hc
  rw [hi₀, hidef] at hi
  rw [hjdef] at hj
  have hdR0 : 0 < BV.length * rankSum Us :=
    Nat.pos_of_ne_zero fun h => by rw [h] at hc; exact Nat.not_lt_zero _ hc
  have hR0 : 0 < rankSum Us := Nat.pos_of_mul_pos_left hdR0
  -- the record of block `i`
  obtain ⟨hp3, hBB, hIT, hrk, hof⟩ := hrec i hi
  dsimp only at hof
  obtain ⟨P, hP⟩ : ∃ p, x₀.mem (RA + i) = p := ⟨_, rfl⟩
  rw [hP] at hp3 hBB hIT hrk hof
  obtain ⟨BB, hBBp⟩ : ∃ p, x₀.mem P = p := ⟨_, rfl⟩
  rw [hBBp] at hBB
  have hm₀ : ∀ a < f, y.mem a = x₀.mem a := fun a ha => hmem a (by omega)
  have m₁ : y.mem (RA + i) = P := by rw [hm₀ _ (by omega), hP]
  have m₂ : y.mem P = BB := by rw [hm₀ _ (by omega), hBBp]
  have m₃ : y.mem (P + 2) = blockRank Us ⟨i, hi⟩ := by rw [hm₀ _ (by omega), hrk]
  have m₄ : y.mem (P + 3) = blockOff Us i := by rw [hm₀ _ (by omega), hof]
  have hoffr := blockOff_add_le (Us := Us) ⟨i, hi⟩
  dsimp only at hoffr
  have hjR : j * rankSum Us + rankSum Us ≤ BV.length * rankSum Us := by
    have := Nat.mul_le_mul_right (rankSum Us) (show j + 1 ≤ BV.length by omega)
    rw [Nat.succ_mul] at this; exact this
  have hNOd : BV.length * rankSum Us ≤ (dichotomyF O BV Us).length := by
    rw [hNO']; exact Nat.le_mul_of_pos_right _ hsd0
  have hal : bodyAlloc O.c n BV.length Us.length β = (1 + n) + 1000 * (n + 1) * (n + 1) ^ 3 *
      (outBits O.c n BV.length Us.length β + 1) * (outBits O.c n BV.length Us.length β + 1) := rfl
  have hiA : (e + 1) * bodyAlloc O.c n BV.length Us.length β ≤
      (dichotomyF O BV Us).length * bodyAlloc O.c n BV.length Us.length β :=
    Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * bodyAlloc O.c n BV.length Us.length β =
      e * bodyAlloc O.c n BV.length Us.length β + bodyAlloc O.c n BV.length Us.length β :=
    Nat.succ_mul _ _
  have hf₀ : Fits w e := hfit.of_le (by omega)
  have hf₁ : Fits w c := hf₀.of_le (hcdef ▸ Nat.div_le_self _ _)
  have hf₂ : Fits w i₀ := hf₀.of_le (hi₀ ▸ Nat.div_le_self _ _)
  have hf₃ : Fits w i := hf₂.of_le (hidef ▸ Nat.mod_le _ _)
  have hf₄ : Fits w j := hf₀.of_le (hjdef ▸ Nat.mod_le _ _)
  have hf₅ : Fits w (RA + i) := hfit.of_le (by omega)
  have hf₆ : Fits w (P + 2) := hfit.of_le (by omega)
  have hf₇ : Fits w (P + 3) := hfit.of_le (by omega)
  have hf₈ : Fits w (j * rankSum Us) := hfit.of_le (by omega)
  have hf₉ : Fits w (j * rankSum Us + blockOff Us i) := hfit.of_le (by omega)
  unfold body
  wram_exec [he, r_sd, hcdef, r_dd, hi₀, r_ss, hidef, hjdef, r_ra, m₁, m₂, r_two, m₃, r_three, m₄,
    r_rs, r_mp, r_dR, hFr]
  refine WP.name fun x₂ hx₂ => ?_
  -- 1. the coefficients
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  have hM₂ : MatAt w x₂.mem MP (O.run (dichotomyMatrices BV Us)) F := by
    rw [em₂]
    exact RatVec.matAt_mono (hM.mono_mem fun a ha => hm₀ a ha) (by omega)
  have hrdC := coeff_rd hM₂ (B := j * rankSum Us + blockOff Us i)
    (r := blockRank Us ⟨i, hi⟩) (by omega) hc
  have hrk_n : blockRank Us ⟨i, hi⟩ ≤ n := blockRank_le_n _
  wram_call (Coeff.exec hw (x₂.comap (natBank (k := 13) (n := 135) (by norm_num)))
    (MP := MP) (B := j * rankSum Us + blockOff Us i) (NC := BV.length * rankSum Us) (C := c)
    (N := blockRank Us ⟨i, hi⟩) (f := F)
    (by show x₂.regs cfPm = MP; subst hx₂; wram_simp)
    (by show x₂.regs cfBase = j * rankSum Us + blockOff Us i; subst hx₂; wram_simp)
    (by show x₂.regs cfNc = BV.length * rankSum Us; subst hx₂; wram_simp)
    (by show x₂.regs cfCol = c; subst hx₂; wram_simp)
    (by show x₂.regs cfCnt = blockRank Us ⟨i, hi⟩; subst hx₂; wram_simp)
    (by show x₂.regs cfFrontier = F; subst hx₂; wram_simp)
    hrdC
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hfr₂, hh₂, hcells₂, hmem₂⟩, hout₂⟩
  have hres₂' : y₂.regs cfRes = F := hres₂
  have hfr₂' : y₂.regs cfFrontier = F + 1 + blockRank Us ⟨i, hi⟩ := hfr₂
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hCV : VecAt w y₂.mem F (fun t : Fin (blockRank Us ⟨i, hi⟩) =>
      O.run (dichotomyMatrices BV Us) ⟨j * rankSum Us + blockOff Us i + t, by omega⟩ ⟨c, hc⟩)
      (F + 1 + blockRank Us ⟨i, hi⟩) :=
    coeff_at (hM.mono_mem fun a ha => hm₀ a ha) (B := j * rankSum Us + blockOff Us i)
      (r := blockRank Us ⟨i, hi⟩) (by omega) hc (fun a ha => by rw [hm₂ a (by omega)])
      (by omega) (by omega) hh₂ (fun e' he' => by rw [hcells₂ e' he', em₂])
  have g₂ : ∀ q : Fin 135, 13 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs bbp = BB ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;> wram_simp [r_beta, r_half]
  obtain ⟨k₂bb, k₂b, k₂h⟩ := k₂
  -- 2. the linear combination
  wram_exec [hres₂', hfr₂', k₂bb, k₂b, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have hBb : ∀ (a : Fin (blockRank Us ⟨i, hi⟩)) (b : Fin n),
      ratBits ((blockBasis Us ⟨i, hi⟩).get a b) ≤ outBits O.c n BV.length Us.length β :=
    fun a b => (hbU _ (List.get_mem _ _) _ (mem_of_mem_blockBasis _ (List.get_mem _ _)) b).trans
      (Nat.le_add_left _ _)
  have hcb : ∀ a : Fin (blockRank Us ⟨i, hi⟩),
      ratBits (O.run (dichotomyMatrices BV Us) ⟨j * rankSum Us + blockOff Us i + a, by omega⟩
        ⟨c, hc⟩) ≤ outBits O.c n BV.length Us.length β :=
    fun a => (ratBits_projector_le O hbB hbU _ _).trans (Nat.le_add_right _ _)
  have hLA : LinComb.alloc n (blockRank Us ⟨i, hi⟩) (outBits O.c n BV.length Us.length β)
      (outBits O.c n BV.length Us.length β) ≤ 1000 * (n + 1) * (n + 1) ^ 3 *
      (outBits O.c n BV.length Us.length β + 1) * (outBits O.c n BV.length Us.length β + 1) := by
    refine (LinComb.alloc_le _ _ _ _).trans ?_
    have := Nat.pow_le_pow_left (show blockRank Us ⟨i, hi⟩ + 1 ≤ n + 1 by omega) 3
    gcongr
  have hLT : LinComb.time n (blockRank Us ⟨i, hi⟩) (outBits O.c n BV.length Us.length β)
      (outBits O.c n BV.length Us.length β) ≤ 41000 * (n + 1) * (n + 1) ^ 3 *
      (outBits O.c n BV.length Us.length β + 1) *
        (outBits O.c n BV.length Us.length β + 1) ^ 2 := by
    refine (LinComb.time_le _ _ _ _).trans ?_
    have := Nat.pow_le_pow_left (show blockRank Us ⟨i, hi⟩ + 1 ≤ n + 1 by omega) 3
    gcongr
  wram_call (LinComb.exec hw (x₃.comap (natBank (k := 106) (n := 135) (by norm_num)))
    (k := n) (n := blockRank Us ⟨i, hi⟩) (V := (blockBasis Us ⟨i, hi⟩).get)
    (c := fun t : Fin (blockRank Us ⟨i, hi⟩) =>
      O.run (dichotomyMatrices BV Us) ⟨j * rankSum Us + blockOff Us i + t, by omega⟩ ⟨c, hc⟩)
    (f := F + 1 + blockRank Us ⟨i, hi⟩) (β := outBits O.c n BV.length Us.length β)
    (ℓ := outBits O.c n BV.length Us.length β)
    (by show x₃.regs lcBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs lcHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs lcFrontier = F + 1 + blockRank Us ⟨i, hi⟩; subst hx₃; wram_simp)
    (by show VecListAt w x₃.mem (x₃.regs lcPv) (blockBasis Us ⟨i, hi⟩).get
          (F + 1 + blockRank Us ⟨i, hi⟩)
        rw [em₃, show x₃.regs lcPv = BB by subst hx₃; wram_simp]
        refine Proj.vecListAt_mono ((hBB.mono_mem fun a ha => ?_)) (by omega)
        rw [hm₂ a (by omega), hm₀ a ha])
    (by show VecAt w x₃.mem (x₃.regs lcPc) _ (F + 1 + blockRank Us ⟨i, hi⟩)
        rw [em₃, show x₃.regs lcPc = F by subst hx₃; wram_simp]
        exact hCV)
    hBb (fun a b => (ratDigits_le_ratBits hw _).trans (hBb a b)) hcb
    (fun a => (ratDigits_le_ratBits hw _).trans (hcb a)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hV₃, hab₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs lcFrontier = F' := ⟨_, rfl⟩
  have hres₃' : y₃.regs lcRes = F + 1 + blockRank Us ⟨i, hi⟩ := hres₃
  have hV₃' : VecAt w y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩)
      ((dichotomyF O BV Us).get ⟨e, hlt⟩) F₃ := by
    rw [← hF₃]
    have h := hV₃
    rw [coeff_eq_blockVec (O := O) ⟨c, hc⟩ ⟨i, hi⟩ ⟨j, hj⟩ (fun t => by simp only; omega)] at h
    rw [List.get_eq_getElem, dichotomyF_getElem O e hlt]
    subst hcdef hidef hi₀ hjdef
    exact h
  have hhi₃' : F₃ ≤ F + 1 + blockRank Us ⟨i, hi⟩ + LinComb.alloc n (blockRank Us ⟨i, hi⟩)
      (outBits O.c n BV.length Us.length β) (outBits O.c n BV.length Us.length β) := hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F + 1 + blockRank Us ⟨i, hi⟩, y₃.mem a = y₂.mem a := fun a ha => by
    rw [hmem₃ a ha, em₃]
  have hlo₃ : F + 1 + blockRank Us ⟨i, hi⟩ + n < F₃ := by have := hV₃'.1; omega
  have g₃ : ∀ q : Fin 135, 106 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ hq)
  have k₃ : y₃.regs ob = f + 2 ∧ y₃.regs one = 1 := by
    refine ⟨?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;> wram_simp <;>
      rw [g₂ _ (by decide)] <;> subst hx₂ <;> wram_simp [r_ob, r_one]
  obtain ⟨k₃ob, k₃one⟩ := k₃
  have k₃ei : y₃.regs ei = e := by
    rw [g₃ ei (by decide)]; subst hx₃; wram_simp
    rw [g₂ ei (by decide)]; subst hx₂; wram_simp [he]
  have hfe : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hfe1 : Fits w (e + 1) := hfit.of_le (by omega)
  wram_exec [hres₃', k₃ob, k₃ei, hF₃, k₃one]
  -- 3. the invariant
  have hL : f + 2 + (dichotomyF O BV Us).length ≤ F := hF0
  have hmF : ∀ a, f + 2 + (dichotomyF O BV Us).length ≤ a → a < F →
      Function.update y₃.mem (f + 2 + e) (F + 1 + blockRank Us ⟨i, hi⟩) a = y.mem a := by
    intro a h₁ h₂
    rw [Function.update_of_ne (by omega), hm₃ a (by omega), hm₂ a h₂]
  have hTLC : bodyTime O.c n BV.length Us.length β = Coeff.time n + 41000 * (n + 1) *
      (n + 1) ^ 3 * (outBits O.c n BV.length Us.length β + 1) *
      (outBits O.c n BV.length Us.length β + 1) ^ 2 + 40 := rfl
  have hCT : Coeff.time (blockRank Us ⟨i, hi⟩) ≤ Coeff.time n := by unfold Coeff.time; omega
  refine ⟨by omega, ⟨fun q hq hq' hq'' => ?_, by wram_simp, by wram_simp; omega,
    by wram_simp; omega, fun e' he' he'' => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · have nb : ∀ j : Fin 135, j.val < 106 → q ≠ j := fun j hj h => by rw [h] at hq; omega
    have a₁ : q ≠ cfPm := nb _ (by decide)
    have a₂ : q ≠ cfBase := nb _ (by decide)
    have a₃ : q ≠ cfNc := nb _ (by decide)
    have a₄ : q ≠ cfCol := nb _ (by decide)
    have a₅ : q ≠ cfCnt := nb _ (by decide)
    have a₆ : q ≠ cfFrontier := nb _ (by decide)
    have a₇ : q ≠ lcPv := nb _ (by decide)
    have a₈ : q ≠ lcPc := nb _ (by decide)
    have a₉ : q ≠ lcBeta := nb _ (by decide)
    have a₁₀ : q ≠ lcHalf := nb _ (by decide)
    have a₁₁ : q ≠ lcFrontier := nb _ (by decide)
    have b₁ : q ≠ ei := fun h => by rw [h] at hq'; simp at hq'
    have b₂ : q ≠ cc := fun h => by rw [h] at hq'; simp at hq'
    have b₃ : q ≠ bi := fun h => by rw [h] at hq'; simp at hq'
    have b₄ : q ≠ bj := fun h => by rw [h] at hq'; simp at hq'
    have b₅ : q ≠ rec := fun h => by rw [h] at hq'; simp at hq'
    have b₆ : q ≠ bbp := fun h => by rw [h] at hq'; simp at hq'
    have b₇ : q ≠ rr := fun h => by rw [h] at hq'; simp at hq'
    have b₈ : q ≠ off := fun h => by rw [h] at hq'; simp at hq'
    have b₉ : q ≠ base := fun h => by rw [h] at hq'; simp at hq'
    have b₁₀ : q ≠ cv := fun h => by rw [h] at hq'; simp at hq'
    have b₁₁ : q ≠ t := fun h => by rw [h] at hq'; simp at hq'
    have b₁₂ : q ≠ u := fun h => by rw [h] at hq'; simp at hq'
    wram_simp
    rw [g₃ q hq]; subst hx₃; wram_simp
    rw [g₂ q (by omega)]; subst hx₂; wram_simp
    exact r q hq hq' hq''
  · by_cases hee : e' = e
    · subst hee
      wram_simp
      simp only [Data.write_mem, Data.set_mem]
      have habL : ∀ i' : Fin n,
          f + 2 + (dichotomyF O BV Us).length ≤ y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩ + 1 + i') ∧
          y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩ + 1 + i') + 2 ≤
            y₃.mem (y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩ + 1 + i')) ∧
          y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩ + 1 + i') + 2 ≤
            y₃.mem (y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩ + 1 + i') + 1) := fun i' => by
        obtain ⟨a₁, a₂, a₃⟩ := hab₃ i'
        exact ⟨by omega, a₂, a₃⟩
      have hupd : ∀ a, f + 2 + (dichotomyF O BV Us).length ≤ a → a < F₃ →
          Function.update y₃.mem (f + 2 + e') (F + 1 + blockRank Us ⟨i, hi⟩) a = y₃.mem a :=
        fun a h1 _ => Function.update_of_ne (by omega) _ _
      refine ⟨by omega, vecAt_of_eq_above hV₃' (by omega) habL hupd, fun i' => ?_⟩
      obtain ⟨a₁, a₂, a₃⟩ := hab₃ i'
      have n₁ : y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩ + 1 + (i' : ℕ)) ≠ f + 2 + e' := by omega
      have n₂ : y₃.mem (F + 1 + blockRank Us ⟨i, hi⟩ + 1 + (i' : ℕ)) + 1 ≠ f + 2 + e' := by omega
      rw [Function.update_of_ne n₁, Function.update_of_ne n₂]
      exact ⟨by omega, a₂, a₃⟩
    · have hlt' : e' < e := by omega
      have hne : f + 2 + e' ≠ f + 2 + e := by omega
      wram_simp
      simp only [Data.write_mem, Data.set_mem]
      obtain ⟨o₁, o₂, o₃⟩ := hout e' hlt' he''
      have eq₂ : y₃.mem (f + 2 + e') = y.mem (f + 2 + e') := by
        rw [hm₃ _ (by omega), hm₂ _ (by omega)]
      simp only [eq₂]
      exact ⟨o₁, ((vecAt_of_eq_above o₂ o₁ o₃ hmF).mono (by omega)), above_of_eq o₂ o₁ o₃ hmF⟩
  · have : a ≠ f + 2 + e := by omega
    wram_simp
    rw [hm₃ a (by omega), hm₂ a (by omega), hmem a ha]

set_option maxHeartbeats 1000000 in
/-- **After the oracle.** For the array of `s` block records at `RA` (`BlockRecAt`) and the
projector `O.run (dichotomyMatrices BV Us)` at `MP` (`MatAt`) below the frontier `f`, with input
entries of at most `β` bits, the program writes the list `dichotomyF O BV Us` (`VecListAt`) at `f`,
within `time O.c n d s β` instructions and `alloc O.c n d s β` cells. Memory below `f` is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 135) {O : ShrunkSubspaceOracle}
    {BV : List (Vec n)} {Us : List (List (Vec n))} {β f RA MP : ℕ}
    (hbB : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β) (hbU : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hRA : RA + Us.length ≤ f)
    (hrec : ∀ (i : ℕ) (hi : i < Us.length), BlockRecAt w x.mem (x.mem (RA + i)) BV Us ⟨i, hi⟩ f)
    (hM : MatAt w x.mem MP (O.run (dichotomyMatrices BV Us)) f)
    (hra : x.regs ra = RA) (hmp : x.regs mp = MP) (hnn : x.regs nn = n)
    (hdd : x.regs dd = BV.length) (hss : x.regs ss = Us.length) (hrs : x.regs rs = rankSum Us)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hfit : Fits w (f + alloc O.c n BV.length Us.length β + 1)) :
    ∃ y, ExecWithin w program x y (time O.c n BV.length Us.length β) ∧ y.regs out = f ∧
      VecListAt w y.mem f (dichotomyF O BV Us).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc O.c n BV.length Us.length β ∧
      (∀ a < f, y.mem a = x.mem a) := by
  have hNO' : (dichotomyF O BV Us).length = BV.length * rankSum Us * (Us.length * BV.length) :=
    length_dichotomyF O
  have hNOb : (dichotomyF O BV Us).length ≤ noutBound n BV.length Us.length := by
    rw [hNO']; unfold noutBound
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rankSum_le_mul)
  have hal : alloc O.c n BV.length Us.length β = 2 + noutBound n BV.length Us.length +
      noutBound n BV.length Us.length * bodyAlloc O.c n BV.length Us.length β +
      Us.length * BV.length := rfl
  have hA : (dichotomyF O BV Us).length * bodyAlloc O.c n BV.length Us.length β ≤
      noutBound n BV.length Us.length * bodyAlloc O.c n BV.length Us.length β :=
    Nat.mul_le_mul_right _ hNOb
  have hdR : BV.length * rankSum Us ≤ noutBound n BV.length Us.length + Us.length * BV.length := by
    rcases Nat.eq_zero_or_pos (Us.length * BV.length) with h | h
    · rcases Nat.eq_zero_or_pos Us.length with hs | hs
      · have : rankSum Us = 0 := by
          have := rankSum_le_mul (Us := Us); rw [hs, Nat.zero_mul] at this; omega
        rw [this, Nat.mul_zero]; omega
      · have hd : BV.length = 0 := by
          rcases Nat.eq_zero_or_pos BV.length with hd | hd
          · exact hd
          · have := Nat.mul_pos hs hd; omega
        rw [hd, Nat.zero_mul]; omega
    · have h₁ : BV.length * rankSum Us ≤ (dichotomyF O BV Us).length := by
        rw [hNO']; exact Nat.le_mul_of_pos_right _ h
      omega
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hf₁ : Fits w (BV.length * rankSum Us) := hfit.of_le (by omega)
  have hf₂ : Fits w (Us.length * BV.length) := hfit.of_le (by omega)
  have hf₃ : Fits w (BV.length * rankSum Us * (Us.length * BV.length)) := by
    rw [← hNO']; exact hfit.of_le (by omega)
  have hf₄ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + BV.length * rankSum Us * (Us.length * BV.length)) := by
    rw [← hNO']; exact hfit.of_le (by omega)
  unfold program init
  wram_exec [hdd, hrs, hss, hf, hnn]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have c₀ : x₀.mem f = (dichotomyF O BV Us).length := by rw [hNO']; subst hx₀; wram_simp [hf]
  have c₁ : x₀.mem (f + 1) = n := by subst hx₀; wram_simp [hf, hnn]
  have hx₀r : ∀ q : Fin 135, 106 ≤ q.val → q.val < 115 → q ≠ frontier → x₀.regs q = x.regs q := by
    intro q hq hq' hq''
    have b₁ : q ≠ out := fun h => by rw [h] at hq'; simp at hq'
    have b₂ : q ≠ one := fun h => by rw [h] at hq'; simp at hq'
    have b₃ : q ≠ two := fun h => by rw [h] at hq'; simp at hq'
    have b₄ : q ≠ three := fun h => by rw [h] at hq'; simp at hq'
    have b₅ : q ≠ dR := fun h => by rw [h] at hq'; simp at hq'
    have b₆ : q ≠ sd := fun h => by rw [h] at hq'; simp at hq'
    have b₇ : q ≠ nout := fun h => by rw [h] at hq'; simp at hq'
    have b₈ : q ≠ ob := fun h => by rw [h] at hq'; simp at hq'
    have b₉ : q ≠ ei := fun h => by rw [h] at hq'; simp at hq'
    have b₁₀ : q ≠ t := fun h => by rw [h] at hq'; simp at hq'
    subst hx₀; wram_simp
  have e₀ : x₀.regs ei = 0 := by subst hx₀; wram_simp
  have e₁ : x₀.regs nout = (dichotomyF O BV Us).length := by rw [hNO']; subst hx₀; wram_simp
  have e₂ : x₀.regs frontier = f + 2 + (dichotomyF O BV Us).length := by
    rw [hNO']; subst hx₀; wram_simp [hf]
  have e₃ : x₀.regs out = f := by subst hx₀; wram_simp [hf]
  have hrec₀ : ∀ (i : ℕ) (hi : i < Us.length),
      BlockRecAt w x₀.mem (x₀.mem (RA + i)) BV Us ⟨i, hi⟩ f := by
    intro i hi
    rw [em₀ _ (by omega)]
    exact (hrec i hi).mono_mem em₀
  obtain ⟨y, hrun, ⟨hregs, -, hlo, hhi, hvec, hmem⟩, -⟩ := ExecWithin.loop_count (index := ei)
    (limit := nout) (N := (dichotomyF O BV Us).length)
    (T := bodyTime O.c n BV.length Us.length β) (body := body) (x := x₀)
    (Inv w x₀ O BV Us f (bodyAlloc O.c n BV.length Us.length β))
    (fun y hy => by rw [hy.1 nout (by decide) (by decide) (by decide), e₁])
    (body_exec hw x₀ hbB hbU hRA hrec₀ (hM.mono_mem em₀)
      (by rw [hx₀r ra (by decide) (by decide) (by decide), hra])
      (by rw [hx₀r mp (by decide) (by decide) (by decide), hmp])
      (by rw [hx₀r dd (by decide) (by decide) (by decide), hdd])
      (by rw [hx₀r ss (by decide) (by decide) (by decide), hss])
      (by rw [hx₀r rs (by decide) (by decide) (by decide), hrs])
      (by rw [hx₀r beta (by decide) (by decide) (by decide), hbeta])
      (by rw [hx₀r half (by decide) (by decide) (by decide), hhalf])
      (by subst hx₀; wram_simp) (by subst hx₀; wram_simp) (by subst hx₀; wram_simp)
      (by subst hx₀; wram_simp [hdd, hrs]) (by subst hx₀; wram_simp [hss, hdd])
      (by subst hx₀; wram_simp [hf]) (hfit.of_le (by omega)))
    (by rw [e₀]; omega)
    (by
      rw [e₀]
      refine ⟨fun _ _ _ _ => rfl, e₀, by rw [e₂], by rw [e₂]; omega,
        fun e' he' => absurd he' (by omega), fun _ _ => rfl⟩)
  rw [e₀, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨?_, ?_, ⟨by omega, ?_, ?_, fun j => ?_⟩, by omega, by omega,
    fun a ha => by rw [hmem a (by omega), em₀ a ha]⟩
  · have : (dichotomyF O BV Us).length * (bodyTime O.c n BV.length Us.length β + 2) ≤
        noutBound n BV.length Us.length * (bodyTime O.c n BV.length Us.length β + 2) :=
      Nat.mul_le_mul_right _ hNOb
    unfold time; omega
  · rw [hregs out (by decide) (by decide) (by decide), e₃]
  · rw [hmem f (by omega), c₀]
  · rw [hmem (f + 1) (by omega), c₁]
  · exact (hvec j j.2 j.2).2.1

end PhaseB

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-! ### The whole computation, with the cited program in the high bank -/

/-- A register of the fixed part (the register file of `PhaseA`). -/
abbrev fx {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) (i : Fin 186) :
    Fin (186 + C.r) :=
  Fin.castAdd C.r i

/-- A register of the cited program. -/
abbrev ox {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) (i : Fin C.r) :
    Fin (186 + C.r) :=
  Fin.natAdd 186 i

/-- The bank of `PhaseB`. -/
abbrev bB {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) (i : Fin 135) :
    Fin (186 + C.r) :=
  Fin.castAdd C.r (Fin.castLE (by norm_num) i)

/-- The bank of `PhaseB` is injective. -/
theorem bB_injective {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) :
    Function.Injective (bB C) := fun a b h => by
  simp only [bB, Fin.castAdd, Fin.castLE, Fin.mk.injEq] at h
  exact Fin.ext h

/-- The fixed registers are injective. -/
theorem fx_injective {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) :
    Function.Injective (fx C) := Fin.castAdd_injective _ _

/-- The registers of the cited program are injective. -/
theorem ox_injective {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) :
    Function.Injective (ox C) := Fin.natAdd_injective _ _

/-- The fixed registers and those of the cited program are disjoint. -/
theorem fx_ne_ox {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) (i : Fin 186)
    (j : Fin C.r) : fx C i ≠ ox C j := by
  intro h
  have := congrArg Fin.val h
  simp only [fx, ox, Fin.val_castAdd, Fin.val_natAdd] at this
  have := i.2
  omega

/-- The bank of `PhaseB` and the registers of the cited program are disjoint. -/
theorem bB_ne_ox {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) (i : Fin 135)
    (j : Fin C.r) : bB C i ≠ ox C j := by
  intro h
  have := congrArg Fin.val h
  simp only [bB, ox, Fin.val_castAdd, Fin.val_castLE, Fin.val_natAdd] at this
  have := i.2
  omega

/-- The bank of `PhaseB` meets the fixed registers only at equal indices. -/
theorem bB_ne_fx {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) {i : Fin 135}
    {j : Fin 186} (h : i.val ≠ j.val) : bB C i ≠ fx C j := by
  intro h'
  have := congrArg Fin.val h'
  simp only [bB, fx, Fin.val_castAdd, Fin.val_castLE] at this
  exact h this

/-- The inputs of the cited program: the family, the radix, the half width and the frontier. -/
def glueIn {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) : Code .standard (186 + C.r) :=
  (Code.op (.copy (ox C C.pa) (fx C PhaseA.fam))).seq
    ((Code.op (.copy (ox C C.beta) (fx C PhaseA.beta))).seq
      ((Code.op (.copy (ox C C.half) (fx C PhaseA.half))).seq
        (Code.op (.copy (ox C C.frontier) (fx C PhaseA.frontier)))))

/-- The inputs of `PhaseB`: the block records, the projector, the sizes, the radix, the half width
and the frontier. -/
def glueOut {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) : Code .standard (186 + C.r) :=
  (Code.op (.copy (bB C PhaseB.ra) (fx C PhaseA.ra))).seq
    ((Code.op (.copy (bB C PhaseB.mp) (ox C C.res))).seq
      ((Code.op (.copy (bB C PhaseB.nn) (fx C PhaseA.nn))).seq
        ((Code.op (.copy (bB C PhaseB.dd) (fx C PhaseA.dd))).seq
          ((Code.op (.copy (bB C PhaseB.ss) (fx C PhaseA.ss))).seq
            ((Code.op (.copy (bB C PhaseB.rs) (fx C PhaseA.rs))).seq
              ((Code.op (.copy (bB C PhaseB.beta) (fx C PhaseA.beta))).seq
                ((Code.op (.copy (bB C PhaseB.half) (fx C PhaseA.half))).seq
                  (Code.op (.copy (bB C PhaseB.frontier) (ox C C.frontier))))))))))

/-- **Lemma 7 on the word RAM** (`dichotomyF`): `PhaseA` (the integer matrices), the cited program
of [FSG23] on them (`ShrunkSubspaceCode`, renamed into the high bank), and `PhaseB` (the output
vectors). -/
def program {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) : Code .standard (186 + C.r) :=
  (PhaseA.program.rename (Fin.castAdd C.r)).seq
    ((glueIn C).seq
      ((C.code.rename (Fin.natAdd 186)).seq
        ((glueOut C).seq (PhaseB.program.rename (bB C)))))

/-- The instruction bound of the fixed part (without the cited program), for `n`, `d`, `s` lists of
at most `N` vectors, entries of at most `β` bits, and the constant `c` of the denominator bound of
[FSG23]. -/
def time (c n d s N β : ℕ) : ℕ := PhaseA.time n d s N β + PhaseB.time c n d s β + 13

/-- The cells allocated by the fixed part. -/
def alloc (c n d s N β : ℕ) : ℕ := PhaseA.alloc n d s N β + PhaseB.alloc c n d s β

set_option maxHeartbeats 2000000 in
/-- **Lemma 7 (`dichotomyF`) on the word RAM.** For the basis `BV` at `pBV` (`VecListAt`) and the
lists `Us` at `pUs` (`VecListListAt`) below the frontier `f`, with lists of at most `N` vectors and
entries of at most `β` bits, the radix and the half width, and a word size where
`f + T + alloc O.c n d s N β` fits, `T` being the cited bound of [FSG23] at the integer matrices of
`dichotomyF` (`citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us))`), the program writes
the list `dichotomyF O BV Us` (`VecListAt`) at the address in `bB C PhaseB.out`, at or above `f`,
within `T + time O.c n d s N β` instructions. Memory below `f` is unchanged. -/
theorem exec {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (186 + C.r)) {BV : List (Vec n)} {Us : List (List (Vec n))} {N β f pB pU : ℕ}
    (hBV : VecListAt w x.mem pB BV.get f) (hUs : VecListListAt w x.mem pU Us f)
    (hN : ∀ L ∈ Us, L.length ≤ N) (hbB : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hbU : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hpBV : x.regs (fx C PhaseA.pBV) = pB) (hpUs : x.regs (fx C PhaseA.pUs) = pU)
    (hbeta : x.regs (fx C PhaseA.beta) = radix w) (hhalf : x.regs (fx C PhaseA.half) = w / 2)
    (hf : x.regs (fx C PhaseA.frontier) = f)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) +
      alloc O.c n BV.length Us.length N β + 1)) :
    ∃ y, ExecWithin w (program C) x y
        (citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) +
          time O.c n BV.length Us.length N β) ∧
      f ≤ y.regs (bB C PhaseB.out) ∧
      VecListAt w y.mem (y.regs (bB C PhaseB.out)) (dichotomyF O BV Us).get
        (y.regs (bB C PhaseB.frontier)) ∧
      y.regs (bB C PhaseB.frontier) ≤
        f + citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) +
          alloc O.c n BV.length Us.length N β ∧
      (∀ a < f, y.mem a = x.mem a) := by
  obtain ⟨T, hT⟩ : ∃ T, citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) = T :=
    ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  have hal : alloc O.c n BV.length Us.length N β = PhaseA.alloc n BV.length Us.length N β +
      PhaseB.alloc O.c n BV.length Us.length β := rfl
  -- the distinct roles of the cited program
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at hnd
  obtain ⟨⟨n₁, n₂, n₃, n₄⟩, ⟨n₅, n₆, n₇⟩, ⟨n₈, n₉⟩, n₁₀⟩ := hnd
  have d₁ : ox C C.beta ≠ ox C C.pa := (ox_injective C).ne (Ne.symm n₁)
  have d₂ : ox C C.half ≠ ox C C.pa := (ox_injective C).ne (Ne.symm n₂)
  have d₃ : ox C C.frontier ≠ ox C C.pa := (ox_injective C).ne (Ne.symm n₃)
  have d₄ : ox C C.half ≠ ox C C.beta := (ox_injective C).ne (Ne.symm n₅)
  have d₅ : ox C C.frontier ≠ ox C C.beta := (ox_injective C).ne (Ne.symm n₆)
  have d₆ : ox C C.frontier ≠ ox C C.half := (ox_injective C).ne (Ne.symm n₈)
  have d₇ : ox C C.pa ≠ ox C C.beta := (ox_injective C).ne n₁
  have d₈ : ox C C.pa ≠ ox C C.half := (ox_injective C).ne n₂
  have d₉ : ox C C.pa ≠ ox C C.frontier := (ox_injective C).ne n₃
  have d₁₀ : ox C C.beta ≠ ox C C.half := (ox_injective C).ne n₅
  have d₁₁ : ox C C.beta ≠ ox C C.frontier := (ox_injective C).ne n₆
  have d₁₂ : ox C C.half ≠ ox C C.frontier := (ox_injective C).ne n₈
  -- 1. before the oracle
  obtain ⟨yA, hrunA, ⟨hFamA, hRAA, hrecA, hrsA, hddA, hnnA, hssA, hloA, hhiA, hmemA, hbetaA,
      hhalfA, -, -⟩, -⟩ :=
    ExecWithin.rename_post (fx_injective C)
      (PhaseA.exec hw (x.comap (Fin.castAdd C.r)) (BV := BV) (Us := Us) (N := N) (β := β)
        (f := f) (pB := pB) (pU := pU) hBV hUs hN hbB hbU hpBV hpUs hbeta hhalf hf
        (hfit.of_le (by omega)))
  simp only [Data.comap_mem, Data.comap_regs] at hFamA hRAA hrecA hrsA hddA hnnA
  simp only [Data.comap_mem, Data.comap_regs] at hssA hloA hhiA hmemA hbetaA hhalfA
  obtain ⟨FA, hFA⟩ : ∃ F, yA.regs (fx C PhaseA.frontier) = F := ⟨_, rfl⟩
  obtain ⟨RA, hRA⟩ : ∃ p, yA.regs (fx C PhaseA.ra) = p := ⟨_, rfl⟩
  obtain ⟨FAM, hFAM⟩ : ∃ p, yA.regs (fx C PhaseA.fam) = p := ⟨_, rfl⟩
  change yA.regs (fx C PhaseA.frontier) = FA at hFA
  change yA.regs (fx C PhaseA.ra) = RA at hRA
  change yA.regs (fx C PhaseA.fam) = FAM at hFAM
  rw [hFA] at hloA hhiA
  rw [hFAM, hFA] at hFamA
  rw [hRA, hFA] at hRAA hrecA
  unfold program
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hrunA ?_))
  -- 2. the inputs of the cited program
  have hbetaA' : yA.regs (fx C PhaseA.beta) = radix w := hbetaA
  have hhalfA' : yA.regs (fx C PhaseA.half) = w / 2 := hhalfA
  have e₁ : ox C C.pa ≠ fx C PhaseA.fam := fun h => fx_ne_ox C _ _ h.symm
  unfold glueIn
  wram_exec [hFAM, hbetaA', hhalfA', hFA]
  refine WP.name fun yG hyG => ?_
  have g₁ : yG.regs (ox C C.pa) = FAM := by subst hyG; wram_simp
  have g₂ : yG.regs (ox C C.beta) = radix w := by subst hyG; wram_simp
  have g₃ : yG.regs (ox C C.half) = w / 2 := by subst hyG; wram_simp
  have g₄ : yG.regs (ox C C.frontier) = FA := by subst hyG; wram_simp
  have gm : yG.mem = yA.mem := by subst hyG; rfl
  have gfx : ∀ i : Fin 186, yG.regs (fx C i) = yA.regs (fx C i) := by
    intro i
    have h₁ := fx_ne_ox C i C.pa
    have h₂ := fx_ne_ox C i C.beta
    have h₃ := fx_ne_ox C i C.half
    have h₄ := fx_ne_ox C i C.frontier
    subst hyG; wram_simp
  -- 3. the cited program
  obtain ⟨yO, hrunO, hMO, hloO, hhiO, hmemO, -, hframeO⟩ :=
    C.exec_rename (ox_injective C) yG (A := dichotomyMatrices BV Us) (f := FA) hw g₂ g₃ g₄
      (by rw [g₁, gm]; exact hFamA) (by rw [hT]; exact hfit.of_le (by omega))
  rw [hT] at hrunO hhiO
  simp only [Data.comap_mem, Data.comap_regs] at hMO
  refine WP.of_execWithin hrunO ?_
  obtain ⟨FO, hFO⟩ : ∃ F, yO.regs (ox C C.frontier) = F := ⟨_, rfl⟩
  obtain ⟨MP, hMP⟩ : ∃ p, yO.regs (ox C C.res) = p := ⟨_, rfl⟩
  change yO.regs (Fin.natAdd 186 C.frontier) = FO at hFO
  change yO.regs (Fin.natAdd 186 C.res) = MP at hMP
  rw [hFO, hMP] at hMO
  rw [hFO] at hloO hhiO
  have ofx : ∀ i : Fin 186, yO.regs (fx C i) = yA.regs (fx C i) := by
    intro i
    rw [hframeO (fx C i) (fun k h => fx_ne_ox C i k h.symm), gfx i]
  have hmOA : ∀ a < FA, yO.mem a = yA.mem a := fun a ha => by rw [hmemO a ha, gm]
  -- 4. the inputs of `PhaseB`
  have hRAO : yO.regs (fx C PhaseA.ra) = RA := by rw [ofx, hRA]
  have hnnO : yO.regs (fx C PhaseA.nn) = n := by rw [ofx]; exact hnnA
  have hddO : yO.regs (fx C PhaseA.dd) = BV.length := by rw [ofx]; exact hddA
  have hssO : yO.regs (fx C PhaseA.ss) = Us.length := by rw [ofx]; exact hssA
  have hrsO : yO.regs (fx C PhaseA.rs) = rankSum Us := by rw [ofx]; exact hrsA
  have hbetaO : yO.regs (fx C PhaseA.beta) = radix w := by rw [ofx]; exact hbetaA
  have hhalfO : yO.regs (fx C PhaseA.half) = w / 2 := by rw [ofx]; exact hhalfA
  have hMPr : yO.regs (ox C C.res) = MP := hMP
  have hFOr : yO.regs (ox C C.frontier) = FO := hFO
  unfold glueOut
  wram_exec [hRAO, hMPr, hnnO, hddO, hssO, hrsO, hbetaO, hhalfO, hFOr]
  refine WP.name fun yH hyH => ?_
  have hmH : yH.mem = yO.mem := by subst hyH; rfl
  have hHB : ∀ q : Fin 135, (yH.comap (bB C)).regs q = yH.regs (bB C q) := fun q => rfl
  have b₁ : yH.regs (bB C PhaseB.ra) = RA := by subst hyH; wram_simp
  have b₂ : yH.regs (bB C PhaseB.mp) = MP := by subst hyH; wram_simp
  have b₃ : yH.regs (bB C PhaseB.nn) = n := by subst hyH; wram_simp
  have b₄ : yH.regs (bB C PhaseB.dd) = BV.length := by subst hyH; wram_simp
  have b₅ : yH.regs (bB C PhaseB.ss) = Us.length := by subst hyH; wram_simp
  have b₆ : yH.regs (bB C PhaseB.rs) = rankSum Us := by subst hyH; wram_simp
  have b₇ : yH.regs (bB C PhaseB.beta) = radix w := by subst hyH; wram_simp
  have b₈ : yH.regs (bB C PhaseB.half) = w / 2 := by subst hyH; wram_simp
  have b₉ : yH.regs (bB C PhaseB.frontier) = FO := by subst hyH; wram_simp
  -- 5. after the oracle
  have hFAO : FA ≤ FO := hloO
  have hrecH : ∀ (i : ℕ) (hi : i < Us.length),
      BlockRecAt w yH.mem (yH.mem (RA + i)) BV Us ⟨i, hi⟩ FO := by
    intro i hi
    rw [hmH, hmOA _ (by omega)]
    exact ((hrecA i hi).mono_mem hmOA).mono hFAO
  obtain ⟨yB, hrunB, ⟨hout, hVB, hloB, hhiB, hmemB⟩, -⟩ :=
    ExecWithin.rename_post (bB_injective C)
      (PhaseB.exec hw (yH.comap (bB C)) (O := O) (BV := BV) (Us := Us) (β := β) (f := FO)
        (RA := RA) (MP := MP) hbB hbU (by omega) hrecH (by rw [Data.comap_mem, hmH]; exact hMO)
        b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ (hfit.of_le (by omega)))
  simp only [Data.comap_mem, Data.comap_regs] at hout hVB hloB hhiB hmemB
  refine WP.of_execWithin hrunB ⟨by unfold time; omega, by rw [hout]; omega,
    by rw [hout]; exact hVB,
    by omega, fun a ha => ?_⟩
  rw [hmemB a (by omega), hmH, hmOA a (by omega), hmemA a ha]

end DichotomyW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm

namespace DichotomyW

variable {n : ℕ}

/-- A polynomial bound on `elimBits` (`size_stageEntryBound_le`). -/
theorem elimBits_le (n N β : ℕ) :
    Block.elimBits n N β ≤ (n + 1) * ((n + 1) * β + n + 3) + 2 := by
  unfold Block.elimBits
  have hS1 : 1 ≤ stageEntryBound N n (2 ^ ((n + 1) * β)) := one_le_stageEntryBound _ _ _
  have h₁ : Nat.log 2 (stageEntryBound N n (2 ^ ((n + 1) * β))) <
      (stageEntryBound N n (2 ^ ((n + 1) * β))).size :=
    Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self _)
  have h₂ := size_stageEntryBound_le N n (2 ^ ((n + 1) * β))
  have hmin : min N n ≤ n := Nat.min_le_right _ _
  have h₃ : (min N n + 1).size ≤ n + 1 :=
    (Nat.size_le_size (by omega)).trans (Nat.size_le.2 (Nat.lt_two_pow_self))
  have h₄ : (2 ^ ((n + 1) * β) + 1).size ≤ (n + 1) * β + 2 := by
    apply Nat.size_le.2
    have : 1 ≤ 2 ^ ((n + 1) * β) := Nat.one_le_two_pow
    rw [show (n + 1) * β + 2 = (n + 1) * β + 1 + 1 by ring, pow_succ, pow_succ]
    omega
  have h₅ : (min N n + 1) * ((min N n + 1).size + (2 ^ ((n + 1) * β) + 1).size) ≤
      (n + 1) * ((n + 1) + ((n + 1) * β + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₆ : (n + 1) * ((n + 1) + ((n + 1) * β + 2)) = (n + 1) * ((n + 1) * β + n + 3) := by ring
  omega

/-- The bound on the size `intMatFamilySize` of the integer matrices passed to the oracle, at
`R ≤ s n`: the numbers of matrices, rows and columns, and their entries of at most
`(d n + 1) cb + 1` bits. -/
def familySizeBound (n d s β : ℕ) : ℕ :=
  s * (d * (s * n)) + s * n * d + d * (s * n) +
    s * (d * (s * n)) * (s * n * d) * (d * (s * n)) * ((d * n + 1) * coordBits n d β + 1)

/-- **The size of the integer matrices passed to the oracle** is polynomial in the input sizes:
`intMatFamilySize (dichotomyMatrices BV Us) ≤ familySizeBound n d s β`. With `coordBits_le`, this
bounds the cited time `citedPolyBound C.c (intMatFamilySize …)` by a polynomial in `n, d, s, β`. -/
theorem intMatFamilySize_dichotomyMatrices_le {BV : List (Vec n)} {Us : List (List (Vec n))}
    {β : ℕ} (hBV : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hUs : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β) :
    intMatFamilySize (dichotomyMatrices BV Us) ≤ familySizeBound n BV.length Us.length β := by
  unfold intMatFamilySize familySizeBound
  set E := (BV.length * n + 1) * coordBits n BV.length β with hE
  have hbit : ∀ g ρ κ, intBitSize (dichotomyMatrices BV Us g ρ κ) ≤ E + 1 := by
    intro g ρ κ
    have h := abs_dichotomyMatrices_le hBV hUs g ρ κ
    have h' : (dichotomyMatrices BV Us g ρ κ).natAbs ≤ famBound n BV.length β := by
      rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    unfold intBitSize
    have := (Nat.log_mono_right (b := 2) h').trans (Nat.log_pow (by norm_num) _).le
    omega
  have hR := rankSum_le_mul (Us := Us)
  have hsum : ∑ g, ∑ i, ∑ j, intBitSize (dichotomyMatrices BV Us g i j) ≤
      Us.length * (BV.length * rankSum Us) * (rankSum Us * BV.length) *
        (BV.length * rankSum Us) * (E + 1) := by
    calc ∑ g, ∑ i, ∑ j, intBitSize (dichotomyMatrices BV Us g i j)
        ≤ ∑ _g : Fin (Us.length * (BV.length * rankSum Us)),
            ∑ _i : Fin (rankSum Us * BV.length), ∑ _j : Fin (BV.length * rankSum Us), (E + 1) :=
          Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hbit g i j
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have m₁ : Us.length * (BV.length * rankSum Us) ≤ Us.length * (BV.length * (Us.length * n)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR)
  have m₂ : rankSum Us * BV.length ≤ Us.length * n * BV.length := Nat.mul_le_mul_right _ hR
  have m₃ : BV.length * rankSum Us ≤ BV.length * (Us.length * n) := Nat.mul_le_mul_left _ hR
  have m₄ : Us.length * (BV.length * rankSum Us) * (rankSum Us * BV.length) *
      (BV.length * rankSum Us) * (E + 1) ≤ Us.length * (BV.length * (Us.length * n)) *
      (Us.length * n * BV.length) * (BV.length * (Us.length * n)) * (E + 1) := by
    gcongr
  omega

/-- **Lemma 7 (`dichotomyF`) on the word RAM, on renamed registers.** `DichotomyW.exec` for the
program run on the registers chosen by an injective `g`; the registers outside the image of `g` are
unchanged. -/
theorem exec_rename {O : ShrunkSubspaceOracle} (C : ShrunkSubspaceCode O) {r' : ℕ}
    {g : Fin (186 + C.r) → Fin r'} (hg : g.Injective) {w : ℕ} (hw : 2 ≤ w) (x : Data r')
    {BV : List (Vec n)} {Us : List (List (Vec n))} {N β f pB pU : ℕ}
    (hBV : VecListAt w x.mem pB BV.get f) (hUs : VecListListAt w x.mem pU Us f)
    (hN : ∀ L ∈ Us, L.length ≤ N) (hbB : ∀ v ∈ BV, ∀ j, ratBits (v j) ≤ β)
    (hbU : ∀ L ∈ Us, ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hpBV : x.regs (g (fx C PhaseA.pBV)) = pB) (hpUs : x.regs (g (fx C PhaseA.pUs)) = pU)
    (hbeta : x.regs (g (fx C PhaseA.beta)) = radix w)
    (hhalf : x.regs (g (fx C PhaseA.half)) = w / 2) (hf : x.regs (g (fx C PhaseA.frontier)) = f)
    (hfit : Fits w (f + citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) +
      alloc O.c n BV.length Us.length N β + 1)) :
    ∃ y, ExecWithin w ((program C).rename g) x y
        (citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) +
          time O.c n BV.length Us.length N β) ∧
      f ≤ y.regs (g (bB C PhaseB.out)) ∧
      VecListAt w y.mem (y.regs (g (bB C PhaseB.out))) (dichotomyF O BV Us).get
        (y.regs (g (bB C PhaseB.frontier))) ∧
      y.regs (g (bB C PhaseB.frontier)) ≤
        f + citedPolyBound C.c (intMatFamilySize (dichotomyMatrices BV Us)) +
          alloc O.c n BV.length Us.length N β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ := ExecWithin.rename_post hg
    (exec C hw (x.comap g) hBV hUs hN hbB hbU hpBV hpUs hbeta hhalf hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end DichotomyW

end SingleExponentialLIP.WordRAM
