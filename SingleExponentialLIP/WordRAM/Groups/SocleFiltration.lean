import SingleExponentialLIP.Algorithm.SocleFiltration
import SingleExponentialLIP.WordRAM.Groups.Perm
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# The socle filtration modulo 3 on the word RAM (Lemma 9)

Lemma 9 of the paper (*Removing the solvable radical*) computes the socle filtration
`0 = W₀ < W₁ < ⋯ < W_s = W` of `W = M/3M = (ℤ/3)^d` under the solvable radical `R = ⟨gens⟩`, an
adapted basis, and the graded action of `G` on `D = ⊕ W_{i+1}/W_i`. Its Level-F side is
`Algorithm/SocleFiltration.lean` (namespace `Algorithm.Socle`); this file is the word-RAM (Level W)
counterpart of its computable functions. Every routine computes the Level-F value exactly (same
lists, same order): `cyclicSpan`/`cycBasis` (through `closureBasis`), the simplicity test
`isSimpleCyc`, `socleStep`, `socleChain`/`adaptedBasis`/`levelDim` (the chain stored once),
`basisInv`, and `gradedMat`. No numbered lemma is proved here; the mathematics is Level F.

The field is `𝔽₃ = ZMod 3`: the filtration lives on `M/3M` (the action on `M/2M` in
`Algorithm/RadicalRemoval.lean`, `permOf2`, does not involve it).

## Representation

* A residue vector `v : Fin d → ZMod 3` is the single word `vecNum v = res3Equiv d v < 3^d` (its
  base-`3` number, the numbering used by `permOf3` and `gradedPerm`): coordinates are base-`3`
  digits (`SocleF.val_apply_eq_digit`). Words are at least `3^d + 8` (the slack in every `Fits`
  hypothesis), so a vector fits a word and the `3^d` vectors are enumerated by a counter.
* `VecNumsAt m p L`: a list of vectors as a word array of their numbers.
* `Mat3At m p A`: a matrix over `𝔽₃`, row-major, one entry (`0, 1, 2`) per word;
  `Mat3ListAt m p gens`: matrices stored one after the other (`d²` words each).
* `ChainAt m p gens`: **the socle chain stored once**: `n_i = levelDim gens i = |socleChain gens i|`
  at `p + i` (`i ≤ d`), then the word array of `adaptedBasis gens = socleChain gens d` at
  `p + d + 1`; every `socleChain gens i` is its prefix of length `n_i` (`ChainAt.socleChain`, from
  `socleChain_eq_take`).

## Programs

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md` (nothing below the initial
frontier `f` is written; scratch lies above `f`; every cell read is written first). Results are
fresh blocks at `f` (`res = f`), except `SocleExtendW` and `SocleStepW`, which extend the most
recently allocated block (the list ending at `f`) in place. Each routine has `exec` and
`exec_rename`; costs are explicit `time` functions (`D` the dimension, `N` a list length,
`NG = |gens|`), with closed forms in `Bounds` below.

* `SocleCombW` (15 registers): is the combination of a list `L` with the digits of `T` the vector
  with number `V`? `time D N = D (13 N + 14) + 7`.
* `SocleInSpanW` (20): `inSpan L u` (all `3^{|L|}` coefficient vectors);
  `time D N = 3^N (SocleCombW.time D N + 6) + 4 N + 10 ≤ 24 · 3^D (D+1)²`.
* `SocleMatVecW` (14): the number of `A u`; `time D = D (11 D + 12) + 8`.
* `SocleExtendW` (23): `extendOne B u`, appending at the end of `B`.
* `SocleClosureW` (42): `closureBasis gens (A ++ [u])` at `f` (`d + 1` rounds of `closeStep`); hence
  `cyclicSpan` (`exec_cyclicSpan`, `A = []`) and `cycBasis gens Wb u` (`A = Wb`);
  `time ≤ 125 · 3^D (D+1)⁴ (NG+1)` for `|A| ≤ D`, `alloc D = D + 3^D + 8`.
* `SocleSimpleW` (67): `isSimpleCyc gens Wb v` as a flag (computes `Cv = cycBasis gens Wb v`, then for
  every `w ∈ span Cv \ span Wb` the basis `cycBasis gens Wb w` and the test `Cv ⊆ span Cw`);
  `time ≤ 429 · 9^D (D+1)⁴ (NG+1)`, `alloc D = 2D + 3^D + 8`.
* `SocleStepW` (79): `socleStep gens Wb`, in place on the chain array;
  `time ≤ 490 · 27^D (D+1)⁴ (NG+1)`, `alloc D = 3D + 3^D + 8`.
* `SocleChainW` (90): the chain (`ChainAt`) at `f`, by `d` socle steps on one array;
  `time D NG ≤ 513 · 27^D (D+1)⁵ (NG+1)` (`SocleChainW.time_le_poly`), `alloc D = 5D + 3^D + 9`.
* `SocleBasisInvW` (30): `basisInv gens` at `f` (column `j` by search for the solution of
  `basisMat *ᵥ c = e_j`, unique by `basisInv_eq_inv`); `time D ≤ 61 · 3^D (D+1)³`.
* `SocleGradedW` (37): `gradedMat gens g` at `f` from the stored chain and `basisInv gens`
  (blocks counted from the `n_i`, `SocleF.blockIdx_eq_sum`); `time D ≤ 84 (D+1)³`.
* `SocleGradedListW` (49): `hs.map (gradedMat gens)` (e.g. for the generators of `G`), one matrix
  after the other; `time D NH = NH (SocleGradedW.time D + 10) + 9`.
* `SocleFiltrationW` (100): the whole computation from `gens` and `hs`: the stored chain at `f`,
  `basisInv gens` at `f + 2D + 1`, the graded matrices of `hs` at `f + 2D + 1 + D²`;
  `time = SocleChainW.time + SocleBasisInvW.time + SocleGradedListW.time + 20`,
  `alloc D NH = 7D + D² + NH D² + 3^D + 10`.

All bounds are polynomial in `3^D`, `D` and the number of generators: the Level-F functions
enumerate all `3^D` vectors (in `socleStep`, `isSimpleCyc`, `inSpan`), so the exponential factor is
inherent to exact refinement.

## Level F

`SocleF`: `vecNum`, `vecOf`, `inSpan_iff_exists` (span membership by digit sums),
`vecNum_mulVec_of_mem`, list facts (`extendBasis_append`, `extendBasis_concat`, `images_take_succ`,
`IsBas` and its closure properties), `isSimpleCyc_eq_true_iff` (the test as `SimplePt` over all
vector numbers), `extendBasis_filter_take_succ` (the socle step one vector at a time),
`isBas_socleChain`, `vecNum_single`, `val_basisMat_mulVec`, `eq_basisInv_of_basisMat_mulVec`,
`blockIdx_eq_sum`, `val_gradedMat`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Level-F facts -/

namespace SocleF

open Algorithm Matrix

variable {d : ℕ}

/-- The word representing a residue vector `v ∈ (ℤ/3)^d`: its number `res3Equiv d v < 3^d`. -/
def vecNum (v : Fin d → ZMod 3) : ℕ := (res3Equiv d v : ℕ)

/-- The number of a residue vector is below `3^d`. -/
theorem vecNum_lt (v : Fin d → ZMod 3) : vecNum v < 3 ^ d := (res3Equiv d v).2

/-- Distinct residue vectors have distinct numbers. -/
theorem vecNum_injective : Function.Injective (vecNum (d := d)) := fun _ _ h =>
  (res3Equiv d).injective (Fin.ext h)

/-- The residue vector with number `t < 3^d`. -/
def vecOf (t : ℕ) (ht : t < 3 ^ d) : Fin d → ZMod 3 := (res3Equiv d).symm ⟨t, ht⟩

/-- `vecOf` inverts `vecNum`. -/
theorem vecNum_vecOf (t : ℕ) (ht : t < 3 ^ d) : vecNum (vecOf t ht) = t := by
  simp only [vecNum, vecOf, Equiv.apply_symm_apply]

/-- `vecNum` inverts `vecOf`. -/
theorem vecOf_vecNum (v : Fin d → ZMod 3) : vecOf (vecNum v) (vecNum_lt v) = v := by
  simp only [vecNum, vecOf, Fin.eta, Equiv.symm_apply_apply]

/-- The coordinates of the vector with number `t` are the base-`3` digits of `t`. -/
theorem val_vecOf (t : ℕ) (ht : t < 3 ^ d) (i : Fin d) :
    (vecOf t ht i).val = t / 3 ^ (i : ℕ) % 3 :=
  Algorithm.res3Equiv_symm_apply_val ⟨t, ht⟩ i

/-- **Coordinates are base-`3` digits**: the value of the coordinate `j` of `v` is the digit `j`
of the number of `v`. -/
theorem val_apply_eq_digit (v : Fin d → ZMod 3) (j : Fin d) :
    (v j).val = vecNum v / 3 ^ (j : ℕ) % 3 := by
  have h := Algorithm.res3Equiv_symm_apply_val (res3Equiv d v) j
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- **Span membership by digit sums** (the test of `SocleInSpanW`): `v` lies in the span of `L`
exactly when some `t < 3^{|L|}` (the number of a coefficient vector) has, in every position `j`,
`(Σᵢ tᵢ · (digit j of the number of Lᵢ)) mod 3` equal to digit `j` of the number of `v`, with
`tᵢ` the digit `i` of `t`. -/
theorem inSpan_iff_exists (L : List (Fin d → ZMod 3)) (v : Fin d → ZMod 3) :
    Algorithm.Socle.inSpan L v = true ↔ ∃ t < 3 ^ L.length, ∀ j < d,
      (∑ e ∈ Finset.range L.length, (t / 3 ^ e % 3) * (vecNum (L.getD e 0) / 3 ^ j % 3)) % 3 =
        vecNum v / 3 ^ j % 3 := by
  rw [Algorithm.Socle.inSpan, decide_eq_true_iff]
  have key : ∀ (c : Fin L.length → ZMod 3) (j : Fin d),
      ((∑ e, c e • L[e]) j).val =
        (∑ e ∈ Finset.range L.length,
          (vecNum c / 3 ^ e % 3) * (vecNum (L.getD e 0) / 3 ^ (j : ℕ) % 3)) % 3 := by
    intro c j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [zmod3_val_sum_mul, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [val_apply_eq_digit c e, List.getD_eq_getElem _ _ e.2, Fin.getElem_fin,
      val_apply_eq_digit L[(e : ℕ)] j]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨vecNum c, vecNum_lt c, fun j hj => ?_⟩
    rw [← key c ⟨j, hj⟩, hc, val_apply_eq_digit v ⟨j, hj⟩]
  · rintro ⟨t, ht, h⟩
    refine ⟨vecOf t ht, funext fun j => ZMod.val_injective _ ?_⟩
    rw [key, vecNum_vecOf, h j j.2, val_apply_eq_digit v j]

/-- **Matrix–vector products on numbers**: for a matrix whose entries are the cells
`p + i d + j` of `m`, the number of `A u` is `Σᵢ ((Σⱼ a_{ij} uⱼ) mod 3) 3^i`, with `uⱼ` the digit
`j` of the number of `u`. -/
theorem vecNum_mulVec_of_mem {m : ℕ → ℕ} {p : ℕ} {A : Matrix (Fin d) (Fin d) (ZMod 3)}
    (hA : ∀ i j : Fin d, m (p + i * d + j) = (A i j).val) (u : Fin d → ZMod 3) :
    vecNum (A *ᵥ u) = ∑ i ∈ Finset.range d,
      ((∑ j ∈ Finset.range d, m (p + i * d + j) * (vecNum u / 3 ^ j % 3)) % 3) * 3 ^ i := by
  rw [vecNum, Algorithm.res3Equiv_apply_val, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_range]
  simp only [Matrix.mulVec, dotProduct]
  rw [zmod3_val_sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA i j, val_apply_eq_digit u j]

/-! ### List facts for `extendBasis` and `closeStep` -/

open Algorithm.Socle in
/-- `extendBasis` over a concatenation. -/
theorem extendBasis_append (B L₁ L₂ : List (Fin d → ZMod 3)) :
    extendBasis B (L₁ ++ L₂) = extendBasis (extendBasis B L₁) L₂ := by
  induction L₁ generalizing B with
  | nil => rfl
  | cons x L ih => exact ih (extendOne B x)

open Algorithm.Socle in
/-- `extendBasis` with one more vector is one more `extendOne`. -/
theorem extendBasis_concat (B L : List (Fin d → ZMod 3)) (x : Fin d → ZMod 3) :
    extendBasis B (L ++ [x]) = extendOne (extendBasis B L) x := by
  rw [extendBasis_append]
  rfl

open Algorithm.Socle in
/-- The images under the first `a + 1` generators. -/
theorem images_take_succ (gens : List (Matrix (Fin d) (Fin d) (ZMod 3)))
    (B : List (Fin d → ZMod 3)) {a : ℕ} (ha : a < gens.length) :
    images (gens.take (a + 1)) B = images (gens.take a) B ++ B.map (fun b => gens[a] *ᵥ b) := by
  rw [← List.take_concat_get' gens a ha]
  simp only [images, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

open Algorithm.Socle in
/-- A list is a basis of its span: its length is the dimension of its span. -/
def IsBas (B : List (Fin d → ZMod 3)) : Prop :=
  B.length = Module.finrank (ZMod 3) (spanL B)

/-- A basis has at most `d` vectors. -/
theorem IsBas.length_le {B : List (Fin d → ZMod 3)} (h : IsBas B) : B.length ≤ d :=
  Algorithm.Socle.length_le_of_eq_finrank h

/-- `extendBasis` keeps bases. -/
theorem IsBas.extendBasis {B : List (Fin d → ZMod 3)} (h : IsBas B) (L : List (Fin d → ZMod 3)) :
    IsBas (Algorithm.Socle.extendBasis B L) :=
  Algorithm.Socle.length_extendBasis h L

/-- The empty list is a basis. -/
theorem isBas_nil : IsBas ([] : List (Fin d → ZMod 3)) := by
  rw [IsBas, Algorithm.Socle.spanL_nil, finrank_bot, List.length_nil]

/-- Iterated rounds of closure keep bases. -/
theorem IsBas.iterate_closeStep {B : List (Fin d → ZMod 3)} (h : IsBas B)
    (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) (r : ℕ) :
    IsBas ((Algorithm.Socle.closeStep gens)^[r] B) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ih.extendBasis _

open Algorithm.Socle in
/-- The condition of the simplicity test for the vector with number `t`: if it lies in the span
of `Cv` but not in the span of `Wb`, its cyclic submodule modulo `Wb` contains `Cv`. -/
def SimplePt (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) (Wb Cv : List (Fin d → ZMod 3))
    (t : ℕ) : Prop :=
  ∀ ht : t < 3 ^ d, inSpan Cv (vecOf t ht) = true → inSpan Wb (vecOf t ht) = false →
    ∀ k (hk : k < Cv.length), inSpan (cycBasis gens Wb (vecOf t ht)) Cv[k] = true

open Algorithm.Socle in
/-- **The simplicity test by numbers**: `isSimpleCyc` holds iff `v ∉ span Wb` and the condition
`SimplePt` holds for all `3^d` vector numbers, with `Cv` the cyclic submodule of `v`. -/
theorem isSimpleCyc_eq_true_iff (gens : List (Matrix (Fin d) (Fin d) (ZMod 3)))
    (Wb : List (Fin d → ZMod 3)) (v : Fin d → ZMod 3) :
    isSimpleCyc gens Wb v = true ↔
      inSpan Wb v = false ∧ ∀ t < 3 ^ d, SimplePt gens Wb (cycBasis gens Wb v) t := by
  rw [isSimpleCyc, decide_eq_true_iff]
  refine and_congr Iff.rfl ⟨fun h t _ ht h1 h2 k hk =>
    h _ (mem_allVecs _) h1 h2 _ (List.getElem_mem hk), fun h w _ h1 h2 u hu => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
  have := h (vecNum w) (vecNum_lt w) (vecNum_lt w)
  rw [vecOf_vecNum] at this
  exact this h1 h2 k hk

/-- `SimplePt` for a vector outside the span of `Cv` holds vacuously. -/
theorem simplePt_of_not_inSpan {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))}
    {Wb Cv : List (Fin d → ZMod 3)} {c : ℕ} (hc : c < 3 ^ d)
    (h1 : ¬Algorithm.Socle.inSpan Cv (vecOf c hc) = true) : SimplePt gens Wb Cv c :=
  fun _ h => absurd h h1

/-- `SimplePt` for a vector in the span of `Cv`. -/
theorem simplePt_iff_of_inSpan {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))}
    {Wb Cv : List (Fin d → ZMod 3)} {c : ℕ} (hc : c < 3 ^ d)
    (h1 : Algorithm.Socle.inSpan Cv (vecOf c hc) = true) :
    SimplePt gens Wb Cv c ↔ (Algorithm.Socle.inSpan Wb (vecOf c hc) = false →
      ∀ k (hk : k < Cv.length),
        Algorithm.Socle.inSpan (Algorithm.Socle.cycBasis gens Wb (vecOf c hc)) Cv[k] = true) :=
  ⟨fun h => h hc h1, fun h _ _ => h⟩

/-- The `t`-th residue vector of `allVecs` is the vector with number `t`. -/
theorem getElem_allVecs {t : ℕ} (ht : t < (Algorithm.Socle.allVecs d).length) :
    (Algorithm.Socle.allVecs d)[t] =
      vecOf t (by rwa [Algorithm.Socle.length_allVecs] at ht) := by
  simp only [Algorithm.Socle.allVecs, List.getElem_map, List.getElem_finRange, vecOf]
  rfl

open Algorithm.Socle in
/-- **One more vector in the socle step**: the step restricted to the first `t + 1` vectors of
`allVecs`. -/
theorem extendBasis_filter_take_succ (gens : List (Matrix (Fin d) (Fin d) (ZMod 3)))
    (Wb : List (Fin d → ZMod 3)) {t : ℕ} (ht : t < 3 ^ d) :
    extendBasis Wb (((allVecs d).take (t + 1)).filter (isSimpleCyc gens Wb)) =
      if isSimpleCyc gens Wb (vecOf t ht) = true then
        extendOne (extendBasis Wb (((allVecs d).take t).filter (isSimpleCyc gens Wb)))
          (vecOf t ht)
      else extendBasis Wb (((allVecs d).take t).filter (isSimpleCyc gens Wb)) := by
  have hlen : t < (allVecs d).length := by rw [length_allVecs]; exact ht
  rw [← List.take_concat_get' _ _ hlen, getElem_allVecs hlen, List.filter_append]
  by_cases h : isSimpleCyc gens Wb (vecOf t ht) = true
  · rw [ite_eq_left h, List.filter_singleton, h, Bool.cond_true, extendBasis_concat]
  · rw [ite_eq_right h, List.filter_singleton, Bool.eq_false_iff.2 h, Bool.cond_false,
      List.append_nil]

/-- The socle step from all `3^d` vectors. -/
theorem extendBasis_filter_take_all (gens : List (Matrix (Fin d) (Fin d) (ZMod 3)))
    (Wb : List (Fin d → ZMod 3)) :
    Algorithm.Socle.extendBasis Wb (((Algorithm.Socle.allVecs d).take (3 ^ d)).filter
      (Algorithm.Socle.isSimpleCyc gens Wb)) = Algorithm.Socle.socleStep gens Wb := by
  rw [List.take_of_length_le (by rw [Algorithm.Socle.length_allVecs])]
  rfl

/-- The computed bases of the socle chain are bases. -/
theorem isBas_socleChain (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) (i : ℕ) :
    IsBas (Algorithm.Socle.socleChain gens i) := by
  unfold IsBas
  rw [Algorithm.Socle.length_socleChain, Algorithm.Socle.spanL_socleChain]

/-- The number of a unit vector is a power of `3`. -/
theorem vecNum_single (j : Fin d) : vecNum (Pi.single j (1 : ZMod 3)) = 3 ^ (j : ℕ) := by
  rw [vecNum, Algorithm.res3Equiv_apply_val, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, show (1 : ZMod 3).val = 1 from rfl, one_mul]
  · intro b _ hb
    simp [hb]
  · simp

/-- The coordinates of `basisMat gens *ᵥ c` as digit sums. -/
theorem val_basisMat_mulVec (gens : List (Matrix (Fin d) (Fin d) (ZMod 3)))
    (c : Fin d → ZMod 3) (i : Fin d) :
    ((Algorithm.Socle.basisMat gens *ᵥ c) i).val = (∑ k ∈ Finset.range d,
      (vecNum c / 3 ^ k % 3) *
        (vecNum ((Algorithm.Socle.adaptedBasis gens).getD k 0) / 3 ^ (i : ℕ) % 3)) % 3 := by
  rw [Algorithm.Socle.basisMat_mulVec, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [zmod3_val_sum_mul, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [val_apply_eq_digit c k, val_apply_eq_digit _ i]

/-- A solution of `basisMat gens *ᵥ c = e_j` is the column `j` of `basisInv gens`. -/
theorem eq_basisInv_of_basisMat_mulVec {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))}
    {c : Fin d → ZMod 3} {j : Fin d}
    (h : Algorithm.Socle.basisMat gens *ᵥ c = Pi.single j 1) (k : Fin d) :
    c k = Algorithm.Socle.basisInv gens k j := by
  have hc : c = Algorithm.Socle.basisInv gens *ᵥ Pi.single j 1 := by
    rw [← h, Matrix.mulVec_mulVec, Algorithm.Socle.basisInv_mul_basisMat, Matrix.one_mulVec]
  rw [hc, Matrix.mulVec_single_one]
  rfl

/-- Every column of `basisInv gens` solves `basisMat gens *ᵥ c = e_j`. -/
theorem exists_basisMat_mulVec_eq (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) (j : Fin d) :
    ∃ t, ∃ ht : t < 3 ^ d, Algorithm.Socle.basisMat gens *ᵥ vecOf t ht = Pi.single j 1 :=
  ⟨vecNum (Algorithm.Socle.basisInv gens *ᵥ Pi.single j 1), vecNum_lt _, by
    rw [vecOf_vecNum, Matrix.mulVec_mulVec, Algorithm.Socle.basisMat_mul_basisInv,
      Matrix.one_mulVec]⟩

/-- **Block indices by counting**: the block of position `k` of the adapted basis is the number of
`i < d` with `n_{i+1} ≤ k`. -/
theorem blockIdx_eq_sum (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) (k : Fin d) :
    Algorithm.Socle.blockIdx gens k =
      ∑ i ∈ Finset.range d, if Algorithm.Socle.levelDim gens (i + 1) ≤ k then 1 else 0 := by
  rw [Finset.sum_boole]
  have hb := Algorithm.Socle.blockIdx_lt (gens := gens) k
  have : (Finset.range d).filter (fun i => Algorithm.Socle.levelDim gens (i + 1) ≤ (k : ℕ)) =
      Finset.range (Algorithm.Socle.blockIdx gens k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Algorithm.Socle.levelDim_le_iff]
    omega
  rw [this, Finset.card_range]
  rfl

/-- **The graded matrix in coordinates**: the value of the entry `(k, l)` of `gradedMat gens g` is
digit `k` of the number of `basisInv (g bₗ)` if `k` and `l` lie in the same block, and `0`
otherwise. -/
theorem val_gradedMat (gens : List (Matrix (Fin d) (Fin d) (ZMod 3)))
    (g : Matrix (Fin d) (Fin d) (ZMod 3)) (k l : Fin d) :
    (Algorithm.Socle.gradedMat gens g k l).val =
      if Algorithm.Socle.blockIdx gens k = Algorithm.Socle.blockIdx gens l then
        vecNum (Algorithm.Socle.basisInv gens *ᵥ
          (g *ᵥ (Algorithm.Socle.adaptedBasis gens).getD l 0)) / 3 ^ (k : ℕ) % 3
      else 0 := by
  simp only [Algorithm.Socle.gradedMat, Algorithm.Socle.blockDiag, Matrix.of_apply]
  split_ifs with h
  · rw [Algorithm.Socle.inBasis_apply, val_apply_eq_digit]
  · rfl

end SocleF

open SocleF Matrix

/-! ### Representation -/

/-- A list of residue vectors as a word array: the cell `p + k` holds the number (`vecNum`) of the
`k`-th vector. -/
def VecNumsAt {d : ℕ} (m : ℕ → ℕ) (p : ℕ) (L : List (Fin d → ZMod 3)) : Prop :=
  ∀ k (hk : k < L.length), m (p + k) = vecNum L[k]

/-- A matrix over `𝔽₃` at `p`, row-major: the cell `p + i d + j` holds the value of the entry
`(i, j)`. -/
def Mat3At {d : ℕ} (m : ℕ → ℕ) (p : ℕ) (A : Matrix (Fin d) (Fin d) (ZMod 3)) : Prop :=
  ∀ i j : Fin d, m (p + i * d + j) = (A i j).val

/-- A list of matrices over `𝔽₃`, stored one after the other: the `a`-th at `p + a d²`. -/
def Mat3ListAt {d : ℕ} (m : ℕ → ℕ) (p : ℕ) (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) :
    Prop :=
  ∀ a (ha : a < gens.length), Mat3At m (p + a * (d * d)) gens[a]

/-- A prefix of a represented list is represented. -/
theorem VecNumsAt.of_prefix {d : ℕ} {m : ℕ → ℕ} {p : ℕ} {L L' : List (Fin d → ZMod 3)}
    (h : VecNumsAt m p L) (hp : L' <+: L) : VecNumsAt m p L' := fun k hk => by
  rw [h k (lt_of_lt_of_le hk hp.length_le), hp.getElem hk]

/-- A word array of vector numbers depends only on its cells. -/
theorem VecNumsAt.frame {d : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {L : List (Fin d → ZMod 3)}
    (h : VecNumsAt m p L) (hm : ∀ k < L.length, m' (p + k) = m (p + k)) : VecNumsAt m' p L :=
  fun k hk => by rw [hm k hk, h k hk]

/-- A matrix depends only on its cells. -/
theorem Mat3At.frame {d : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {A : Matrix (Fin d) (Fin d) (ZMod 3)}
    (h : Mat3At m p A) (hm : ∀ e < d * d, m' (p + e) = m (p + e)) : Mat3At m' p A := by
  intro i j
  have hij : (i : ℕ) * d + j < d * d := by
    have h1 := i.2
    have h2 := j.2
    have : ((i : ℕ) + 1) * d ≤ d * d := Nat.mul_le_mul_right _ h1
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.add_assoc, hm _ hij, ← Nat.add_assoc, h i j]

/-- A list of matrices depends only on its cells. -/
theorem Mat3ListAt.frame {d : ℕ} {m m' : ℕ → ℕ} {p : ℕ}
    {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))} (h : Mat3ListAt m p gens)
    (hm : ∀ e < gens.length * (d * d), m' (p + e) = m (p + e)) : Mat3ListAt m' p gens := by
  intro a ha
  refine (h a ha).frame fun e he => ?_
  have h1 : (a + 1) * (d * d) ≤ gens.length * (d * d) := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1
  rw [Nat.add_assoc, hm _ (by omega), ← Nat.add_assoc]

/-- The entries of a matrix are below `3`. -/
theorem Mat3At.lt {d : ℕ} {m : ℕ → ℕ} {p : ℕ} {A : Matrix (Fin d) (Fin d) (ZMod 3)}
    (h : Mat3At m p A) (i j : Fin d) : m (p + i * d + j) < 3 := by
  rw [h i j]
  exact ZMod.val_lt _

/-- The cells of a word array of vector numbers are below `3^d`. -/
theorem VecNumsAt.lt {d : ℕ} {m : ℕ → ℕ} {p : ℕ} {L : List (Fin d → ZMod 3)}
    (h : VecNumsAt m p L) {k : ℕ} (hk : k < L.length) : m (p + k) < 3 ^ d := by
  rw [h k hk]
  exact vecNum_lt _

/-- Small constants fit a word when `F + 3^D + 8` does. -/
theorem socle_fits_of_slack {w F D c : ℕ} (hfit : Fits w (F + 3 ^ D + 8)) (hc : c ≤ 8 + F + 3 ^ D) :
    Fits w c := by
  unfold Fits at *
  omega

/-- Two `0/1` indicators of equivalent conditions are equal. -/
theorem socle_ite_one_zero_congr {A B : Prop} {_ : Decidable A} {_ : Decidable B} (h : A ↔ B) :
    (if A then 1 else 0 : ℕ) = if B then 1 else 0 := by
  by_cases hA : A
  · rw [ite_eq_left hA, ite_eq_left (h.1 hA)]
  · rw [ite_eq_right hA, ite_eq_right fun hB => hA (h.2 hB)]

/-! ### `SocleCombW`: one coefficient vector -/

namespace SocleCombW

/-- The address of the word array `L` (preserved). -/
abbrev pL : Fin 15 := 0
/-- The length `N` of `L` (preserved). -/
abbrev n : Fin 15 := 1
/-- The number `V` of the target vector (preserved). -/
abbrev v : Fin 15 := 2
/-- The dimension `D` (preserved). -/
abbrev dd : Fin 15 := 3
/-- The number `T` of the coefficient vector (preserved). -/
abbrev t : Fin 15 := 4
/-- The result flag. -/
abbrev ok : Fin 15 := 5
/-- The digit position. -/
abbrev j : Fin 15 := 6
/-- The index into `L`. -/
abbrev i : Fin 15 := 7
/-- The digit sum. -/
abbrev acc : Fin 15 := 8
/-- `3^i`. -/
abbrev pwi : Fin 15 := 9
/-- `3^j`. -/
abbrev pwj : Fin 15 := 10
/-- Scratch. -/
abbrev a : Fin 15 := 11
/-- Scratch. -/
abbrev b : Fin 15 := 12
/-- Constant one. -/
abbrev one : Fin 15 := 13
/-- Constant three. -/
abbrev three : Fin 15 := 14

/-- Add `(digit i of T) · (digit j of L_i)` to the digit sum, modulo `3`. -/
def iBody : Code .standard 15 := ram[
  a ← t / pwi; a ← a % three; b ← pL + i; b ← *b; b ← b / pwj; b ← b % three; a ← a * b;
  acc ← acc + a; acc ← acc % three; pwi ← pwi * three; i ← i + one ]

/-- The digit sum of position `j`. -/
def iLoop : Code .standard 15 := .loop (.lt i n) iBody

/-- Compare the digit sum of position `j` with digit `j` of `V`. -/
def jBody : Code .standard 15 := ram[
  acc ← #0; pwi ← #1; i ← #0; ⟪iLoop⟫; b ← v / pwj; b ← b % three;
  if acc = b then [ acc ← acc ] else [ ok ← #0 ]; pwj ← pwj * three; j ← j + one ]

/-- All `D` positions. -/
def jLoop : Code .standard 15 := .loop (.lt j dd) jBody

/-- `ok = 1` iff the combination of `L` with the digits of `T` is the vector with number `V`. -/
def program : Code .standard 15 := ram[
  one ← #1; three ← #3; ok ← #1; pwj ← #1; j ← #0; ⟪jLoop⟫ ]

/-- The instruction bound: `D (13 N + 14) + 7`. -/
def time (D N : ℕ) : ℕ := D * (13 * N + 14) + 7

/-- The digit sum of position `J` over the first `k` vectors. -/
def digitSum (m : ℕ → ℕ) (PL T J k : ℕ) : ℕ :=
  (∑ e ∈ Finset.range k, (T / 3 ^ e % 3) * (m (PL + e) / 3 ^ J % 3)) % 3

/-- The invariant of `iLoop` after `k` steps. -/
private def IInv (m : ℕ → ℕ) (PL N T J : ℕ) (k : ℕ) (y : Data 15) : Prop :=
  y.regs pL = PL ∧ y.regs n = N ∧ y.regs t = T ∧ y.regs pwj = 3 ^ J ∧ y.regs three = 3 ∧
    y.regs one = 1 ∧ y.mem = m ∧ y.regs pwi = 3 ^ k ∧ y.regs acc = digitSum m PL T J k

private theorem i_step {w : ℕ} {m : ℕ → ℕ} {PL N T J D F : ℕ} (hND : N ≤ D)
    (hfit : Fits w (F + 3 ^ D + 8)) (hPL : PL + N ≤ F) (hT : T < 3 ^ D)
    (hm : ∀ e < N, m (PL + e) < 3 ^ D) (y : Data 15)
    (hy : IInv m PL N T J (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w iBody y z 11 ∧ IInv m PL N T J (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hpL, hn, ht, hpwj, h3, h1, hm', hpwi, hacc⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs i = k := ⟨_, rfl⟩
  rw [hk] at hpwi hacc hlt ⊢
  have hd1 : T / 3 ^ k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hd2 : m (PL + k) / 3 ^ J % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hS3 : digitSum m PL T J k < 3 := Nat.mod_lt _ (by norm_num)
  have hprod : T / 3 ^ k % 3 * (m (PL + k) / 3 ^ J % 3) ≤ 4 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ hd1) (Nat.le_of_lt_succ hd2)
    omega
  have hpow : 3 ^ k * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmk := hm k hlt
  have f₁ : Fits w (T / 3 ^ k) := socle_fits_of_slack hfit (by have := Nat.div_le_self T (3 ^ k); omega)
  have f₂ : Fits w (PL + k) := socle_fits_of_slack hfit (by omega)
  have f₃ : Fits w (m (PL + k) / 3 ^ J) :=
    socle_fits_of_slack hfit (by have := Nat.div_le_self (m (PL + k)) (3 ^ J); omega)
  have f₄ : Fits w (3 ^ k * 3) := socle_fits_of_slack hfit (by omega)
  have f₅ : Fits w (k + 1) := socle_fits_of_slack hfit (by omega)
  have f₆ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  unfold iBody
  wram_exec [ht, hpwi, h3, hpL, hk, hm', hpwj, hacc, h1]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [hpL], by wram_simp [hn], by wram_simp [ht], by wram_simp [hpwj],
    by wram_simp [h3], by wram_simp [h1], by wram_simp [hm'], by wram_simp; rw [pow_succ], ?_⟩
  wram_simp
  unfold digitSum
  rw [Finset.sum_range_succ]
  omega

/-- The invariant of `jLoop` after `k` positions. -/
private def JInv (m : ℕ → ℕ) (PL N T V D : ℕ) (k : ℕ) (y : Data 15) : Prop :=
  y.regs pL = PL ∧ y.regs n = N ∧ y.regs t = T ∧ y.regs v = V ∧ y.regs dd = D ∧
    y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧ y.regs pwj = 3 ^ k ∧
    y.regs ok = if ∀ j' < k, digitSum m PL T j' N = V / 3 ^ j' % 3 then 1 else 0

private theorem j_step {w : ℕ} {m : ℕ → ℕ} {PL N T V D F : ℕ} (hND : N ≤ D)
    (hfit : Fits w (F + 3 ^ D + 8)) (hPL : PL + N ≤ F) (hT : T < 3 ^ D) (hV : V < 3 ^ D)
    (hm : ∀ e < N, m (PL + e) < 3 ^ D) (y : Data 15)
    (hy : JInv m PL N T V D (y.regs j) y) (hlt : y.regs j < D) :
    ∃ z, ExecWithin w jBody y z (13 * N + 12) ∧ JInv m PL N T V D (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hpL, hn, ht, hv, hd, h3, h1, hm', hpwj, hok⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hpwj hok hlt ⊢
  have hpow : 3 ^ k * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (V / 3 ^ k) := socle_fits_of_slack hfit (by have := Nat.div_le_self V (3 ^ k); omega)
  have f₂ : Fits w (3 ^ k * 3) := socle_fits_of_slack hfit (by omega)
  have f₃ : Fits w (k + 1) := socle_fits_of_slack hfit (by omega)
  have f₆ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  unfold jBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP : IInv m PL N T k (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp [hpL], by wram_simp [hn], by wram_simp [ht], by wram_simp [hpwj],
      by wram_simp [h3], by wram_simp [h1], by wram_simp [hm'], by wram_simp; simp,
      by wram_simp; simp [digitSum]⟩
  obtain ⟨y₂, hy₂, ⟨-, -, -, e₄, e₅, e₆, e₇, -, e₉⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := n) (body := iBody) (IInv m PL N T k) (fun y hy => hy.2.1)
    (i_step hND hfit hPL (lt_of_lt_of_le hT le_rfl) hm) (by omega) hP
  have e₁ : y₂.regs v = V := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hv]
  have e₂ : y₂.regs ok = y.regs ok := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have e₃ : y₂.regs j = k := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hk]
  have e₈ : y₂.regs dd = D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hd]
  have e₁₀ : y₂.regs pL = PL := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpL]
  have e₁₁ : y₂.regs n = N := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hn]
  have e₁₂ : y₂.regs t = T := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [ht]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  by_cases hc : digitSum m PL T k N = V / 3 ^ k % 3
  · wram_exec [e₁, e₄, e₅, e₉, hc, e₃, e₆]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [e₁₀], by wram_simp [e₁₁], by wram_simp [e₁₂], by wram_simp [e₁],
      by wram_simp [e₈], by wram_simp [e₅], by wram_simp [e₆], by wram_simp [e₇],
      by wram_simp [e₄]; rw [pow_succ], ?_⟩
    wram_simp [e₂, hok]
    simp only [Nat.forall_lt_succ_right, hc, and_true]
  · wram_exec [e₁, e₄, e₅, e₉, hc, e₃, e₆]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [e₁₀], by wram_simp [e₁₁], by wram_simp [e₁₂], by wram_simp [e₁],
      by wram_simp [e₈], by wram_simp [e₅], by wram_simp [e₆], by wram_simp [e₇],
      by wram_simp [e₄]; rw [pow_succ], ?_⟩
    wram_simp
    simp only [Nat.forall_lt_succ_right, hc, and_false, ite_false]

/-- **One coefficient vector.** With the word array `L` of `N ≤ D` cells below `F` (all below
`3^D`), `T < 3^D` in `t` and `V < 3^D` in `v`, `program` sets `ok` to `1` if for every position
`j < D` the digit sum `(Σ_{e<N} (digit e of T) (digit j of L_e)) mod 3` is digit `j` of `V`, and to
`0` otherwise, within `D (13 N + 14) + 7` instructions. Memory and the input registers are
unchanged. -/
theorem exec {w : ℕ} (x : Data 15) {D N T V PL F : ℕ}
    (hpL : x.regs pL = PL) (hn : x.regs n = N) (hv : x.regs v = V) (hd : x.regs dd = D)
    (ht : x.regs t = T) (hND : N ≤ D) (hT : T < 3 ^ D) (hV : V < 3 ^ D)
    (hm : ∀ e < N, x.mem (PL + e) < 3 ^ D) (hPL : PL + N ≤ F) (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w program x y (time D N) ∧
      y.regs ok = (if ∀ j' < D, digitSum x.mem PL T j' N = V / 3 ^ j' % 3 then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs pL = PL ∧ y.regs n = N ∧ y.regs v = V ∧ y.regs dd = D ∧
      y.regs t = T := by
  have f₆ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hP : JInv x.mem PL N T V D (y₁.regs j) y₁ := by
    rw [hy₁j]
    subst hy₁
    exact ⟨by wram_simp [hpL], by wram_simp [hn], by wram_simp [ht], by wram_simp [hv],
      by wram_simp [hd], by wram_simp, by wram_simp, by wram_simp, by wram_simp; simp,
      by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨e₁, e₂, e₃, e₄, e₅, -, -, e₈, -, e₁₀⟩, -⟩ := ExecWithin.loop_count
    (index := j) (limit := dd) (body := jBody) (JInv x.mem PL N T V D) (fun y hy => hy.2.2.2.2.1)
    (j_step hND hfit hPL hT hV hm) (by omega) hP
  rw [hy₁j, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  have hT' : D * (13 * N + 12 + 2) = D * (13 * N + 14) := by ring
  exact ⟨by omega, e₁₀, e₈, e₁, e₂, e₄, e₅, e₃⟩

/-- `SocleCombW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 15 → Fin r) (hg : g.Injective) (x : Data r)
    {D N T V PL F : ℕ}
    (hpL : x.regs (g pL) = PL) (hn : x.regs (g n) = N) (hv : x.regs (g v) = V)
    (hd : x.regs (g dd) = D) (ht : x.regs (g t) = T) (hND : N ≤ D) (hT : T < 3 ^ D)
    (hV : V < 3 ^ D) (hm : ∀ e < N, x.mem (PL + e) < 3 ^ D) (hPL : PL + N ≤ F)
    (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D N) ∧
      y.regs (g ok) = (if ∀ j' < D, digitSum x.mem PL T j' N = V / 3 ^ j' % 3 then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs (g pL) = PL ∧ y.regs (g n) = N ∧ y.regs (g v) = V ∧
      y.regs (g dd) = D ∧ y.regs (g t) = T ∧
      ∀ u, (∀ u', g u' ≠ u) → y.regs u = x.regs u := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpL hn hv hd ht hND hT hV hm hPL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end SocleCombW

/-- The digit sums of `SocleCombW` on a word array of vector numbers. -/
theorem SocleCombW.digitSum_eq {D : ℕ} {m : ℕ → ℕ} {PL : ℕ} {L : List (Fin D → ZMod 3)}
    (hL : VecNumsAt m PL L) (T J : ℕ) :
    SocleCombW.digitSum m PL T J L.length = (∑ e ∈ Finset.range L.length,
      (T / 3 ^ e % 3) * (vecNum (L.getD e 0) / 3 ^ J % 3)) % 3 := by
  unfold SocleCombW.digitSum
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  rw [hL e he, List.getD_eq_getElem _ _ he]

/-! ### `SocleInSpanW`: span membership -/

namespace SocleInSpanW

/-- The address of the word array `L` (preserved). -/
abbrev pL : Fin 20 := 0
/-- The length of `L` (preserved). -/
abbrev n : Fin 20 := 1
/-- The number of the vector `u` (preserved). -/
abbrev v : Fin 20 := 2
/-- The dimension `D` (preserved). -/
abbrev dd : Fin 20 := 3
/-- The number of the coefficient vector (the bank register `t` of `SocleCombW`). -/
abbrev t : Fin 20 := 4
/-- The flag of `SocleCombW`. -/
abbrev ok : Fin 20 := 5
/-- The result: `1` iff `u` lies in the span of `L`. -/
abbrev found : Fin 20 := 15
/-- `3^N`. -/
abbrev p3 : Fin 20 := 16
/-- Counter. -/
abbrev k : Fin 20 := 17
/-- Constant one. -/
abbrev one : Fin 20 := 18
/-- Constant three. -/
abbrev three : Fin 20 := 19

/-- `p3 ← 3 p3`. -/
def powBody : Code .standard 20 := ram[ p3 ← p3 * three; k ← k + one ]

/-- `3^N`. -/
def powLoop : Code .standard 20 := .loop (.lt k n) powBody

/-- Test the coefficient vector with number `t`. -/
def tBody : Code .standard 20 := ram[
  ⟪SocleCombW.program.rename (natBank (by norm_num))⟫;
  if ok = one then [ found ← one ] else [ found ← found ]; t ← t + one ]

/-- Test all `3^N` coefficient vectors. -/
def tLoop : Code .standard 20 := .loop (.lt t p3) tBody

/-- `found = 1` iff the vector with number `v` lies in the span of the word array `L`. -/
def program : Code .standard 20 := ram[
  one ← #1; three ← #3; p3 ← #1; k ← #0; ⟪powLoop⟫; found ← #0; t ← #0; ⟪tLoop⟫ ]

/-- The instruction bound: `3^N (SocleCombW.time D N + 6) + 4 N + 10`. -/
def time (D N : ℕ) : ℕ := 3 ^ N * (SocleCombW.time D N + 6) + 4 * N + 10

/-- The invariant of `powLoop`. -/
private def PInv (N : ℕ) (m : ℕ → ℕ) (c : ℕ) (y : Data 20) : Prop :=
  y.regs n = N ∧ y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧ y.regs p3 = 3 ^ c

private theorem pow_step {w N D F : ℕ} {m : ℕ → ℕ} (hND : N ≤ D) (hfit : Fits w (F + 3 ^ D + 8))
    (y : Data 20) (hy : PInv N m (y.regs k) y) (hlt : y.regs k < N) :
    ∃ z, ExecWithin w powBody y z 2 ∧ PInv N m (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨hn, h3, h1, hm, hp3⟩ := hy
  have hpow : 3 ^ y.regs k * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (3 ^ y.regs k * 3) := socle_fits_of_slack hfit (by omega)
  have f₂ : Fits w (y.regs k + 1) := socle_fits_of_slack hfit (by omega)
  unfold powBody
  wram_exec [hp3, h3, h1]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hn], by wram_simp [h3], by wram_simp [h1], by wram_simp [hm],
    by wram_simp; rw [pow_succ]⟩

/-- The invariant of `tLoop` after `c` coefficient vectors. -/
private def TInv (m : ℕ → ℕ) (PL N V D : ℕ) (c : ℕ) (y : Data 20) : Prop :=
  y.regs pL = PL ∧ y.regs n = N ∧ y.regs v = V ∧ y.regs dd = D ∧ y.regs p3 = 3 ^ N ∧
    y.regs one = 1 ∧ y.mem = m ∧
    y.regs found = if ∃ t' < c, ∀ j' < D, SocleCombW.digitSum m PL t' j' N = V / 3 ^ j' % 3
      then 1 else 0

private theorem t_step {w : ℕ} {m : ℕ → ℕ} {PL N V D F : ℕ} (hND : N ≤ D)
    (hfit : Fits w (F + 3 ^ D + 8)) (hPL : PL + N ≤ F) (hV : V < 3 ^ D)
    (hm : ∀ e < N, m (PL + e) < 3 ^ D) (y : Data 20)
    (hy : TInv m PL N V D (y.regs t) y) (hlt : y.regs t < 3 ^ N) :
    ∃ z, ExecWithin w tBody y z (SocleCombW.time D N + 4) ∧ TInv m PL N V D (y.regs t + 1) z ∧
      z.regs t = y.regs t + 1 := by
  obtain ⟨hpL, hn, hv, hd, hp3, h1, hm', hfound⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs t = c := ⟨_, rfl⟩
  rw [hc] at hfound hlt ⊢
  have hpowN : 3 ^ N ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) hND
  have f₁ : Fits w (c + 1) := socle_fits_of_slack hfit (by omega)
  unfold tBody
  wram_exec
  wram_call (SocleCombW.exec (y.comap (natBank (k := 15) (n := 20) (by norm_num))) (D := D)
      (N := N) (T := c) (V := V) (PL := PL) (F := F) hpL hn hv hd hc hND (by omega) hV
      (by intro e he; simp only [Data.comap_mem, hm']; exact hm e he) hPL hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hok₁, hmem₁, hpL₁, hn₁, hv₁, hd₁, ht₁⟩, hout₁⟩
  have k₁ : ∀ r : Fin 20, 15 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have hok' : y₁.regs ok = if ∀ j' < D, SocleCombW.digitSum m PL c j' N = V / 3 ^ j' % 3
      then 1 else 0 := by rw [← hm']; exact hok₁
  have e₁ : y₁.regs one = 1 := by rw [k₁ one (by decide)]; exact h1
  have e₂ : y₁.regs found = y.regs found := k₁ found (by decide)
  have e₃ : y₁.regs p3 = 3 ^ N := by rw [k₁ p3 (by decide)]; exact hp3
  have e₄ : y₁.mem = m := by rw [hmem₁, hm']
  have e₅ : y₁.regs t = c := ht₁
  have e₆ : y₁.regs pL = PL := hpL₁
  have e₇ : y₁.regs n = N := hn₁
  have e₈ : y₁.regs v = V := hv₁
  have e₉ : y₁.regs dd = D := hd₁
  by_cases hP : ∀ j' < D, SocleCombW.digitSum m PL c j' N = V / 3 ^ j' % 3
  · rw [ite_eq_left hP] at hok'
    wram_exec [hok', e₁, e₅]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [e₆], by wram_simp [e₇], by wram_simp [e₈], by wram_simp [e₉],
      by wram_simp [e₃], by wram_simp [e₁], by wram_simp [e₄], ?_⟩
    wram_simp [e₁]
    rw [ite_eq_left ⟨c, Nat.lt_succ_self c, hP⟩]
  · rw [ite_eq_right hP] at hok'
    wram_exec [hok', e₁, e₅]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [e₆], by wram_simp [e₇], by wram_simp [e₈], by wram_simp [e₉],
      by wram_simp [e₃], by wram_simp [e₁], by wram_simp [e₄], ?_⟩
    wram_simp [e₂, hfound]
    simp only [Nat.exists_lt_succ_right, hP, or_false]

/-- **Span membership.** With the word array of the numbers of the vectors of `L` at `PL` below
`F`, `|L| ≤ D` in `n`, the number of `u` in `v`, `D` in `dd`, and `F + 3^D + 8` fitting a word,
`program` sets `found` to `1` if `u` lies in the span of `L` (`inSpan L u`) and to `0` otherwise,
within `time D |L|` instructions, by testing all `3^{|L|}` coefficient vectors. Memory and the
input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 20) {D : ℕ} {L : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3}
    {PL F : ℕ} (hpL : x.regs pL = PL) (hn : x.regs n = L.length) (hv : x.regs v = vecNum u)
    (hd : x.regs dd = D) (hL : VecNumsAt x.mem PL L) (hlen : L.length ≤ D)
    (hPL : PL + L.length ≤ F) (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w program x y (time D L.length) ∧
      y.regs found = (if Algorithm.Socle.inSpan L u then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs pL = PL ∧ y.regs n = L.length ∧ y.regs v = vecNum u ∧ y.regs dd = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₆ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  have hpowN : 3 ^ L.length ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) hlen
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hP : PInv L.length x.mem (y₁.regs k) y₁ := by
    rw [hy₁k]
    subst hy₁
    exact ⟨by wram_simp [hn], by wram_simp, by wram_simp, by wram_simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨-, a₂, a₃, a₄, a₅⟩, -⟩ := ExecWithin.loop_count (index := k) (limit := n)
    (body := powBody) (PInv L.length x.mem) (fun y hy => hy.1) (pow_step hlen hfit) (by omega) hP
  have a₆ : y₂.regs pL = PL := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpL]
  have a₇ : y₂.regs n = L.length := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hn]
  have a₈ : y₂.regs v = vecNum u := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hv]
  have a₉ : y₂.regs dd = D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hd]
  rw [hy₁k, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃t : y₃.regs t = 0 := by subst hy₃; wram_simp
  have hm : ∀ e < L.length, x.mem (PL + e) < 3 ^ D := fun e he => hL.lt he
  have hT : TInv x.mem PL L.length (vecNum u) D (y₃.regs t) y₃ := by
    rw [hy₃t]
    subst hy₃
    refine ⟨by wram_simp [a₆], by wram_simp [a₇], by wram_simp [a₈], by wram_simp [a₉],
      by wram_simp [a₅], by wram_simp [a₃], by wram_simp [a₄], ?_⟩
    wram_simp
    simp
  obtain ⟨y₄, hy₄, ⟨b₁, b₂, b₃, b₄, -, -, b₇, b₈⟩, -⟩ := ExecWithin.loop_count (index := t)
    (limit := p3) (body := tBody) (TInv x.mem PL L.length (vecNum u) D)
    (fun y hy => hy.2.2.2.2.1) (t_step hlen hfit hPL (vecNum_lt u) hm) (by omega) hT
  rw [hy₃t, Nat.sub_zero] at hy₄
  subst hy₃
  refine WP.of_execWithin hy₄ ?_
  have key : (∃ t' < 3 ^ L.length, ∀ j' < D, SocleCombW.digitSum x.mem PL t' j' L.length =
      vecNum u / 3 ^ j' % 3) ↔ Algorithm.Socle.inSpan L u = true := by
    rw [inSpan_iff_exists]
    simp only [SocleCombW.digitSum_eq hL]
  have hT' : 3 ^ L.length * (SocleCombW.time D L.length + 4 + 2) =
      3 ^ L.length * (SocleCombW.time D L.length + 6) := by ring
  refine ⟨by omega, ?_, b₇, b₁, b₂, b₃, b₄⟩
  rw [b₈]
  exact if_congr key rfl rfl

/-- `SocleInSpanW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (x : Data r) {D : ℕ}
    {L : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3} {PL F : ℕ} (hpL : x.regs (g pL) = PL)
    (hn : x.regs (g n) = L.length) (hv : x.regs (g v) = vecNum u) (hd : x.regs (g dd) = D)
    (hL : VecNumsAt x.mem PL L) (hlen : L.length ≤ D) (hPL : PL + L.length ≤ F)
    (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D L.length) ∧
      y.regs (g found) = (if Algorithm.Socle.inSpan L u then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (g pL) = PL ∧ y.regs (g n) = L.length ∧ y.regs (g v) = vecNum u ∧
      y.regs (g dd) = D ∧ ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpL hn hv hd hL hlen hPL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SocleInSpanW

/-! ### `SocleMatVecW`: matrix–vector products on numbers -/

namespace SocleMatVecW

/-- The address of the matrix (preserved). -/
abbrev pg : Fin 14 := 0
/-- The number of the vector `u` (preserved). -/
abbrev v : Fin 14 := 1
/-- The dimension (preserved). -/
abbrev dd : Fin 14 := 2
/-- The result: the number of `A u`. -/
abbrev res : Fin 14 := 3
/-- Row index. -/
abbrev i : Fin 14 := 4
/-- Column index. -/
abbrev j : Fin 14 := 5
/-- The coordinate being computed. -/
abbrev acc : Fin 14 := 6
/-- `3^i`. -/
abbrev pwi : Fin 14 := 7
/-- `3^j`. -/
abbrev pwj : Fin 14 := 8
/-- The address of the current row. -/
abbrev rowp : Fin 14 := 9
/-- Scratch. -/
abbrev a : Fin 14 := 10
/-- Scratch. -/
abbrev b : Fin 14 := 11
/-- Constant one. -/
abbrev one : Fin 14 := 12
/-- Constant three. -/
abbrev three : Fin 14 := 13

/-- Add `a_{ij} · (digit j of the number of u)` to the coordinate, modulo `3`. -/
def jBody : Code .standard 14 := ram[
  a ← rowp + j; a ← *a; b ← v / pwj; b ← b % three; a ← a * b; acc ← acc + a;
  acc ← acc % three; pwj ← pwj * three; j ← j + one ]

/-- Coordinate `i` of `A u`. -/
def jLoop : Code .standard 14 := .loop (.lt j dd) jBody

/-- Add coordinate `i` times `3^i` to the result. -/
def iBody : Code .standard 14 := ram[
  acc ← #0; pwj ← #1; j ← #0; ⟪jLoop⟫; acc ← acc * pwi; res ← res + acc; pwi ← pwi * three;
  rowp ← rowp + dd; i ← i + one ]

/-- All rows. -/
def iLoop : Code .standard 14 := .loop (.lt i dd) iBody

/-- `res ← vecNum (A u)`. -/
def program : Code .standard 14 := ram[
  one ← #1; three ← #3; res ← #0; pwi ← #1; rowp ← pg; i ← #0; ⟪iLoop⟫ ]

/-- The instruction bound: `D (11 D + 12) + 8`. -/
def time (D : ℕ) : ℕ := D * (11 * D + 12) + 8

/-- The invariant of `jLoop`. -/
private def JInv (m : ℕ → ℕ) (V D ROWP : ℕ) (c : ℕ) (y : Data 14) : Prop :=
  y.regs rowp = ROWP ∧ y.regs v = V ∧ y.regs dd = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧
    y.mem = m ∧ y.regs pwj = 3 ^ c ∧
    y.regs acc = (∑ e ∈ Finset.range c, m (ROWP + e) * (V / 3 ^ e % 3)) % 3

private theorem j_step {w : ℕ} {m : ℕ → ℕ} {V D ROWP F : ℕ} (hV : V < 3 ^ D)
    (hfit : Fits w (F + 3 ^ D + 8)) (hR : ROWP + D ≤ F) (hA : ∀ e < D, m (ROWP + e) < 3)
    (y : Data 14) (hy : JInv m V D ROWP (y.regs j) y) (hlt : y.regs j < D) :
    ∃ z, ExecWithin w jBody y z 9 ∧ JInv m V D ROWP (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hr, hv, hd, h3, h1, hm, hpwj, hacc⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs j = c := ⟨_, rfl⟩
  rw [hc] at hpwj hacc hlt ⊢
  set S := ∑ e ∈ Finset.range c, m (ROWP + e) * (V / 3 ^ e % 3) with hS
  have h3D : 0 < 3 ^ D := by positivity
  have ha := hA c hlt
  have hb : V / 3 ^ c % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hab : m (ROWP + c) * (V / 3 ^ c % 3) ≤ 4 := by
    have := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
    omega
  have hS3 : S % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hpow : 3 ^ c * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have f₁ : Fits w (ROWP + c) := socle_fits_of_slack hfit (by omega)
  have f₂ : Fits w (V / 3 ^ c) := socle_fits_of_slack hfit (by have := Nat.div_le_self V (3 ^ c); omega)
  have f₃ : Fits w (3 ^ c * 3) := socle_fits_of_slack hfit (by omega)
  have f₄ : Fits w (c + 1) := socle_fits_of_slack hfit (by omega)
  have f₅ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  unfold jBody
  wram_exec [hr, hc, hm, hv, hpwj, h3, hacc, h1]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [hr], by wram_simp [hv], by wram_simp [hd], by wram_simp [h3],
    by wram_simp [h1], by wram_simp [hm], by wram_simp; rw [pow_succ], ?_⟩
  wram_simp
  rw [Finset.sum_range_succ, ← hS]
  omega

/-- The invariant of `iLoop`. -/
private def IInv (m : ℕ → ℕ) (V D PG : ℕ) (c : ℕ) (y : Data 14) : Prop :=
  y.regs v = V ∧ y.regs dd = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧
    y.regs rowp = PG + c * D ∧ y.regs pwi = 3 ^ c ∧
    y.regs res = ∑ e ∈ Finset.range c,
      ((∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / 3 ^ f % 3)) % 3) * 3 ^ e

private theorem i_step {w : ℕ} {m : ℕ → ℕ} {V D PG F : ℕ} (hV : V < 3 ^ D)
    (hfit : Fits w (F + 3 ^ D + 8)) (hPG : PG + D * D ≤ F) (hA : ∀ e < D * D, m (PG + e) < 3)
    (y : Data 14) (hy : IInv m V D PG (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w iBody y z (11 * D + 10) ∧ IInv m V D PG (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hv, hd, h3, h1, hm, hr, hpwi, hres⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs i = c := ⟨_, rfl⟩
  rw [hc] at hr hpwi hres hlt ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have hcD : (c + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
  have hcD' : (c + 1) * D = c * D + D := Nat.succ_mul _ _
  have hrow : ∀ e < D, m (PG + c * D + e) < 3 := fun e he => by
    rw [Nat.add_assoc]
    exact hA _ (by omega)
  have f₀ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  unfold iBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hP : JInv m V D (PG + c * D) (y₁.regs j) y₁ := by
    rw [hy₁j]
    subst hy₁
    exact ⟨by wram_simp [hr], by wram_simp [hv], by wram_simp [hd], by wram_simp [h3],
      by wram_simp [h1], by wram_simp [hm], by wram_simp; simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨e₁, e₂, e₃, e₄, e₅, e₆, -, e₈⟩, -⟩ := ExecWithin.loop_count (index := j)
    (limit := dd) (body := jBody) (JInv m V D (PG + c * D)) (fun y hy => hy.2.2.1)
    (j_step hV hfit (by omega) hrow) (by omega) hP
  have g₁ : y₂.regs pwi = 3 ^ c := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpwi]
  have g₂ : y₂.regs res = ∑ e ∈ Finset.range c,
      ((∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / 3 ^ f % 3)) % 3) * 3 ^ e := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hres]
  have g₃ : y₂.regs i = c := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hc]
  rw [hy₁j, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  set Q := (∑ f ∈ Finset.range D, m (PG + c * D + f) * (V / 3 ^ f % 3)) % 3 with hQ
  set R := ∑ e ∈ Finset.range c,
      ((∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / 3 ^ f % 3)) % 3) * 3 ^ e with hR
  have hQ3 : Q < 3 := Nat.mod_lt _ (by norm_num)
  have hRlt : R < 3 ^ c := sum_digits_three_lt
    (fun e => (∑ f ∈ Finset.range D, m (PG + e * D + f) * (V / 3 ^ f % 3)) % 3)
    (fun e => Nat.mod_lt _ (by norm_num)) c
  have hpow : 3 ^ c * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQp : Q * 3 ^ c ≤ 2 * 3 ^ c := Nat.mul_le_mul_right _ (by omega)
  have f₁ : Fits w (Q * 3 ^ c) := socle_fits_of_slack hfit (by omega)
  have f₂ : Fits w (R + Q * 3 ^ c) := socle_fits_of_slack hfit (by omega)
  have f₃ : Fits w (3 ^ c * 3) := socle_fits_of_slack hfit (by omega)
  have f₄ : Fits w (PG + c * D + D) := socle_fits_of_slack hfit (by omega)
  have f₅ : Fits w (c + 1) := socle_fits_of_slack hfit (by have : D < 3 ^ D := Nat.lt_pow_self (by norm_num); omega)
  wram_exec [e₈, g₁, g₂, e₃, e₁, e₂, g₃, e₅, e₄]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [e₂], by wram_simp [e₃], by wram_simp [e₄], by wram_simp [e₅],
    by wram_simp [e₆], ?_, by wram_simp [g₁, e₄]; rw [pow_succ], ?_⟩
  · wram_simp [e₁, e₃]
    rw [hcD']
    omega
  · wram_simp [g₂, e₈, g₁]
    rw [Finset.sum_range_succ]

/-- **Matrix–vector product modulo 3 on numbers.** With a matrix `A` over `𝔽₃` at `PG`
(`Mat3At`, row-major) below `F`, the number of `u` in `v`, `D` in `dd`, and `F + 3^D + 8` fitting a
word, `program` puts the number of `A u` in `res` within `D (11 D + 12) + 8` instructions. Memory
and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 14) {D : ℕ} {A : Matrix (Fin D) (Fin D) (ZMod 3)}
    {u : Fin D → ZMod 3} {PG F : ℕ} (hpg : x.regs pg = PG) (hv : x.regs v = vecNum u)
    (hd : x.regs dd = D) (hA : Mat3At x.mem PG A) (hPG : PG + D * D ≤ F)
    (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w program x y (time D) ∧ y.regs res = vecNum (A *ᵥ u) ∧ y.mem = x.mem ∧
      y.regs pg = PG ∧ y.regs v = vecNum u ∧ y.regs dd = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₀ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  have hA3 : ∀ e < D * D, x.mem (PG + e) < 3 := by
    intro e he
    have hD : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · subst h0; simp at he
      · exact h0
    have hidx : e / D * D + e % D = e := Nat.div_add_mod' e D
    have hi : e / D < D := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)
    have hj : e % D < D := Nat.mod_lt _ hD
    have := hA.lt ⟨e / D, hi⟩ ⟨e % D, hj⟩
    simp only at this
    rwa [Nat.add_assoc, hidx] at this
  have fPG : Fits w PG := socle_fits_of_slack hfit (by omega)
  unfold program time
  wram_exec [hpg]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP : IInv x.mem (vecNum u) D PG (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp [hv], by wram_simp [hd], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hpg]; simp, by wram_simp; simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨e₁, e₂, -, -, e₅, -, -, e₈⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := dd) (body := iBody) (IInv x.mem (vecNum u) D PG) (fun y hy => hy.2.1)
    (i_step (vecNum_lt u) hfit hPG hA3) (by omega) hP
  have g₁ : y₂.regs pg = PG := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpg]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  have hT' : D * (11 * D + 10 + 2) = D * (11 * D + 12) := by ring
  refine ⟨by omega, ?_, e₅, g₁, e₁, e₂⟩
  rw [e₈, vecNum_mulVec_of_mem hA u]

/-- `SocleMatVecW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (x : Data r) {D : ℕ}
    {A : Matrix (Fin D) (Fin D) (ZMod 3)} {u : Fin D → ZMod 3} {PG F : ℕ}
    (hpg : x.regs (g pg) = PG) (hv : x.regs (g v) = vecNum u) (hd : x.regs (g dd) = D)
    (hA : Mat3At x.mem PG A) (hPG : PG + D * D ≤ F) (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D) ∧ y.regs (g res) = vecNum (A *ᵥ u) ∧
      y.mem = x.mem ∧ y.regs (g pg) = PG ∧ y.regs (g v) = vecNum u ∧ y.regs (g dd) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpg hv hd hA hPG hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end SocleMatVecW

/-! ### `SocleExtendW`: one step of `extendBasis` -/

namespace SocleExtendW

/-- The address of the list `B` (preserved). -/
abbrev pL : Fin 23 := 0
/-- The length of `B`; the length of the result. -/
abbrev n : Fin 23 := 1
/-- The number of the candidate vector (preserved). -/
abbrev v : Fin 23 := 2
/-- The dimension (preserved). -/
abbrev dd : Fin 23 := 3
/-- The flag of `SocleInSpanW`. -/
abbrev found : Fin 23 := 15
/-- Constant zero. -/
abbrev zero : Fin 23 := 20
/-- Constant one. -/
abbrev one : Fin 23 := 21
/-- Address scratch. -/
abbrev addr : Fin 23 := 22

/-- `extendOne B u`: append the number of `u` at the end of `B` unless `u` lies in the span of `B`. -/
def program : Code .standard 23 := ram[
  zero ← #0; one ← #1; ⟪SocleInSpanW.program.rename (natBank (by norm_num))⟫;
  if found = zero then [ addr ← pL + n; *addr ← v; n ← n + one ] else [ n ← n ] ]

/-- The instruction bound. -/
def time (D N : ℕ) : ℕ := SocleInSpanW.time D N + 6

/-- **One step of `extendBasis`.** With the word array of `B` at `PB` (`|B| ≤ D` in `n`), the number
of `u` in `v`, `D` in `dd`, and `PB + |B| + 3^D + 8` fitting a word, `program` leaves the word array of
`extendOne B u` at `PB` with its length in `n`, within `time D |B|` instructions. Only the cell
`PB + |B|` (just after `B`) may change. -/
theorem exec {w : ℕ} (x : Data 23) {D : ℕ} {B : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3}
    {PB : ℕ} (hpL : x.regs pL = PB) (hn : x.regs n = B.length) (hv : x.regs v = vecNum u)
    (hd : x.regs dd = D) (hB : VecNumsAt x.mem PB B) (hlen : B.length ≤ D)
    (hfit : Fits w (PB + B.length + 3 ^ D + 8)) :
    ∃ y, ExecWithin w program x y (time D B.length) ∧
      VecNumsAt y.mem PB (Algorithm.Socle.extendOne B u) ∧
      y.regs n = (Algorithm.Socle.extendOne B u).length ∧
      (∀ c, c ≠ PB + B.length → y.mem c = x.mem c) ∧
      y.regs pL = PB ∧ y.regs v = vecNum u ∧ y.regs dd = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₀ : Fits w 8 := socle_fits_of_slack hfit (by omega)
  have f₁ : Fits w (PB + B.length) := socle_fits_of_slack hfit (by omega)
  have f₂ : Fits w (B.length + 1) := socle_fits_of_slack hfit (by omega)
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs pL = PB := by subst hy₁; wram_simp [hpL]
  have a₂ : y₁.regs n = B.length := by subst hy₁; wram_simp [hn]
  have a₃ : y₁.regs v = vecNum u := by subst hy₁; wram_simp [hv]
  have a₄ : y₁.regs dd = D := by subst hy₁; wram_simp [hd]
  have a₅ : y₁.mem = x.mem := by subst hy₁; rfl
  have hB₁ : VecNumsAt y₁.mem PB B := by rw [a₅]; exact hB
  wram_call (SocleInSpanW.exec (y₁.comap (natBank (k := 20) (n := 23) (by norm_num))) (L := B)
      (u := u) (PL := PB) (F := PB + B.length) a₁ a₂ a₃ a₄ hB₁ hlen le_rfl hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hf₂, hm₂, hpL₂, hn₂, hv₂, hd₂⟩, hout₂⟩
  have k₂ : ∀ r : Fin 23, 20 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have e₁ : y₂.regs zero = 0 := by rw [k₂ zero (by decide)]; subst hy₁; wram_simp
  have e₂ : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp
  have e₃ : y₂.mem = x.mem := by rw [hm₂]; subst hy₁; rfl
  have e₄ : y₂.regs pL = PB := hpL₂
  have e₅ : y₂.regs n = B.length := hn₂
  have e₆ : y₂.regs v = vecNum u := hv₂
  have e₇ : y₂.regs dd = D := hd₂
  have e₈ : y₂.regs found = if Algorithm.Socle.inSpan B u then 1 else 0 := hf₂
  by_cases hs : Algorithm.Socle.inSpan B u = true
  · rw [ite_eq_left hs] at e₈
    have hext : Algorithm.Socle.extendOne B u = B := by
      rw [Algorithm.Socle.extendOne, ite_eq_left hs]
    wram_exec [e₈, e₁, e₅]
    refine ⟨?_, ?_, fun c _ => by wram_simp [e₃], by wram_simp [e₄], by wram_simp [e₆],
      by wram_simp [e₇]⟩
    · rw [hext]
      exact hB.frame fun k _ => by wram_simp [e₃]
    · wram_simp [e₅]
      rw [hext]
  · rw [ite_eq_right hs] at e₈
    have hext : Algorithm.Socle.extendOne B u = B ++ [u] := by
      rw [Algorithm.Socle.extendOne, ite_eq_right hs]
    wram_exec [e₈, e₁, e₄, e₅, e₆, e₂]
    refine ⟨?_, ?_, fun c hc => ?_, by wram_simp [e₄], by wram_simp [e₆],
      by wram_simp [e₇]⟩
    · rw [hext]
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      simp only [Data.write_mem, Data.set_mem]
      rcases Nat.lt_or_ge k B.length with hkB | hkB
      · rw [Function.update_of_ne (by omega), e₃, hB k hkB, List.getElem_append_left hkB]
      · have hkB' : k = B.length := by omega
        subst hkB'
        rw [Function.update_self, List.getElem_concat_length rfl]
    · wram_simp
      rw [hext, List.length_append, List.length_singleton]
    · simp only [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne hc, e₃]

/-- `SocleExtendW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 23 → Fin r) (hg : g.Injective) (x : Data r) {D : ℕ}
    {B : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3} {PB : ℕ} (hpL : x.regs (g pL) = PB)
    (hn : x.regs (g n) = B.length) (hv : x.regs (g v) = vecNum u) (hd : x.regs (g dd) = D)
    (hB : VecNumsAt x.mem PB B) (hlen : B.length ≤ D)
    (hfit : Fits w (PB + B.length + 3 ^ D + 8)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D B.length) ∧
      VecNumsAt y.mem PB (Algorithm.Socle.extendOne B u) ∧
      y.regs (g n) = (Algorithm.Socle.extendOne B u).length ∧
      (∀ c, c ≠ PB + B.length → y.mem c = x.mem c) ∧
      y.regs (g pL) = PB ∧ y.regs (g v) = vecNum u ∧ y.regs (g dd) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpL hn hv hd hB hlen hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SocleExtendW

/-- `SocleInSpanW.time` is monotone in the length. -/
theorem SocleInSpanW.time_le {D N : ℕ} (h : N ≤ D) : SocleInSpanW.time D N ≤ SocleInSpanW.time D D := by
  unfold SocleInSpanW.time SocleCombW.time
  have h1 : 3 ^ N ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) h
  have h2 : D * (13 * N + 14) ≤ D * (13 * D + 14) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 3 ^ N * (D * (13 * N + 14) + 7 + 6) ≤ 3 ^ D * (D * (13 * D + 14) + 7 + 6) :=
    Nat.mul_le_mul h1 (by omega)
  omega

/-- `SocleExtendW.time` is monotone in the length. -/
theorem SocleExtendW.time_le {D N : ℕ} (h : N ≤ D) : SocleExtendW.time D N ≤ SocleExtendW.time D D := by
  unfold SocleExtendW.time
  have := SocleInSpanW.time_le h
  omega

/-- `D² ≤ 3^D`. -/
theorem socle_sq_le_three_pow (D : ℕ) : D * D ≤ 3 ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · subst h0; simp
    · have hD : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
      rw [pow_succ]
      nlinarith

/-! ### `SocleClosureW`: linear closure under the generators -/

namespace SocleClosureW

/-- Bank register `pL` of `SocleExtendW`. -/
abbrev epL : Fin 42 := 0
/-- Bank register `n` of `SocleExtendW`. -/
abbrev en : Fin 42 := 1
/-- Bank register `v` of `SocleExtendW`. -/
abbrev ev : Fin 42 := 2
/-- Bank register `dd` of `SocleExtendW`. -/
abbrev edd : Fin 42 := 3
/-- Bank register `pg` of `SocleMatVecW`. -/
abbrev mpg : Fin 42 := 0
/-- Bank register `v` of `SocleMatVecW`. -/
abbrev mv : Fin 42 := 1
/-- Bank register `dd` of `SocleMatVecW`. -/
abbrev mdd : Fin 42 := 2
/-- Bank register `res` of `SocleMatVecW`. -/
abbrev mres : Fin 42 := 3
/-- The address of the list `A` (preserved). -/
abbrev pA : Fin 42 := 23
/-- The length of `A` (preserved). -/
abbrev nA : Fin 42 := 24
/-- The number of the vector `u` (preserved). -/
abbrev vv : Fin 42 := 25
/-- The address of the generators (preserved). -/
abbrev pG : Fin 42 := 26
/-- The number of generators (preserved). -/
abbrev ng : Fin 42 := 27
/-- The dimension (preserved). -/
abbrev dim : Fin 42 := 28
/-- The frontier. -/
abbrev fr : Fin 42 := 29
/-- The result: the address of the closure (the initial frontier). -/
abbrev res : Fin 42 := 30
/-- The length of the current list. -/
abbrev cnt : Fin 42 := 31
/-- Round counter. -/
abbrev r : Fin 42 := 32
/-- Generator index. -/
abbrev a : Fin 42 := 33
/-- Vector index. -/
abbrev k : Fin 42 := 34
/-- The length at the start of the round. -/
abbrev n0 : Fin 42 := 35
/-- The address of the current generator. -/
abbrev gp : Fin 42 := 36
/-- The number of the candidate vector. -/
abbrev x : Fin 42 := 37
/-- Constant one. -/
abbrev one : Fin 42 := 38
/-- `D + 1`, the number of rounds. -/
abbrev rounds : Fin 42 := 39
/-- `D²`. -/
abbrev dd2 : Fin 42 := 40
/-- Address scratch. -/
abbrev addr : Fin 42 := 41

/-- `extendOne` of the current list and the vector with number `x`. -/
def extStep : Code .standard 42 := ram[
  epL ← res; en ← cnt; ev ← x; edd ← dim;
  ⟪SocleExtendW.program.rename (natBank (by norm_num))⟫; cnt ← en ]

/-- `x ←` the number of `g x`, for the matrix `g` at `gp`. -/
def mvStep : Code .standard 42 := ram[
  mpg ← gp; mv ← x; mdd ← dim; ⟪SocleMatVecW.program.rename (natBank (by norm_num))⟫;
  x ← mres ]

/-- `extendBasis [] A`, one vector. -/
def p1Body : Code .standard 42 := ram[ addr ← pA + k; x ← *addr; ⟪extStep⟫; k ← k + one ]

/-- `extendBasis [] A`. -/
def p1Loop : Code .standard 42 := .loop (.lt k nA) p1Body

/-- One image `g b` of a vector of the list at the start of the round. -/
def kBody : Code .standard 42 := ram[
  addr ← res + k; x ← *addr; ⟪mvStep⟫; ⟪extStep⟫; k ← k + one ]

/-- The images under one generator. -/
def kLoop : Code .standard 42 := .loop (.lt k n0) kBody

/-- One generator. -/
def aBody : Code .standard 42 := ram[ k ← #0; ⟪kLoop⟫; gp ← gp + dd2; a ← a + one ]

/-- All generators: one round `closeStep`. -/
def aLoop : Code .standard 42 := .loop (.lt a ng) aBody

/-- One round. -/
def rBody : Code .standard 42 := ram[ n0 ← cnt; a ← #0; gp ← pG; ⟪aLoop⟫; r ← r + one ]

/-- `D + 1` rounds. -/
def rLoop : Code .standard 42 := .loop (.lt r rounds) rBody

/-- `closureBasis gens (A ++ [u])` at the frontier. -/
def program : Code .standard 42 := ram[
  one ← #1; res ← fr; cnt ← #0; rounds ← dim + one; dd2 ← dim * dim; k ← #0; ⟪p1Loop⟫;
  x ← vv; ⟪extStep⟫; r ← #0; ⟪rLoop⟫; fr ← res + cnt ]

/-- The instruction bound of `extStep`. -/
def extTime (D : ℕ) : ℕ := SocleExtendW.time D D + 5

/-- The instruction bound of `kBody`. -/
def kTime (D : ℕ) : ℕ := SocleMatVecW.time D + extTime D + 7

/-- The instruction bound of `aBody`. -/
def aTime (D : ℕ) : ℕ := D * (kTime D + 2) + 5

/-- The instruction bound of `rBody`. -/
def rTime (D NG : ℕ) : ℕ := NG * (aTime D + 2) + 6

/-- The instruction bound of the program, for dimension `D`, `|A| = NA` and `NG` generators. -/
def time (D NA NG : ℕ) : ℕ := NA * (extTime D + 5) + extTime D + (D + 1) * (rTime D NG + 2) + 14

/-- The cells used at the frontier (at most `D` for the list), with the slack `3^D + 8`. -/
def alloc (D : ℕ) : ℕ := D + 3 ^ D + 8

private theorem ne_low {q : Fin 42} (hq : 23 ≤ q.val) (p : Fin 42) (hp : p.val < 23) : q ≠ p :=
  fun h => by rw [h] at hq; omega

theorem extStep_exec {w : ℕ} (y : Data 42) {D : ℕ} {cur : List (Fin D → ZMod 3)}
    {u : Fin D → ZMod 3} {F : ℕ} (hres : y.regs res = F) (hcnt : y.regs cnt = cur.length)
    (hx : y.regs x = vecNum u) (hdim : y.regs dim = D) (hcur : VecNumsAt y.mem F cur)
    (hlen : cur.length ≤ D) (hfit : Fits w (F + D + 3 ^ D + 8)) :
    ∃ z, ExecWithin w extStep y z (extTime D) ∧
      VecNumsAt z.mem F (Algorithm.Socle.extendOne cur u) ∧
      z.regs cnt = (Algorithm.Socle.extendOne cur u).length ∧
      (∀ c, c ≠ F + cur.length → z.mem c = y.mem c) ∧
      ∀ q : Fin 42, 23 ≤ q.val → q ≠ cnt → z.regs q = y.regs q := by
  unfold extStep extTime
  wram_exec [hres, hcnt, hx, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs epL = F := by subst hy₁; wram_simp [hres]
  have a₂ : y₁.regs en = cur.length := by subst hy₁; wram_simp [hcnt]
  have a₃ : y₁.regs ev = vecNum u := by subst hy₁; wram_simp [hx]
  have a₄ : y₁.regs edd = D := by subst hy₁; wram_simp [hdim]
  have a₅ : y₁.mem = y.mem := by subst hy₁; rfl
  have hc₁ : VecNumsAt y₁.mem F cur := by rw [a₅]; exact hcur
  wram_call (SocleExtendW.exec (y₁.comap (natBank (k := 23) (n := 42) (by norm_num))) (B := cur)
      (u := u) (PB := F) a₁ a₂ a₃ a₄ hc₁ hlen (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hv₂, hn₂, hm₂, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 42, 23 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hn₂' : y₂.regs en = (Algorithm.Socle.extendOne cur u).length := hn₂
  have ht := SocleExtendW.time_le hlen
  wram_exec [hn₂']
  refine ⟨?_, by wram_simp, fun c hc => ?_, fun q hq hqc => ?_⟩
  · exact hv₂.frame fun j _ => by wram_simp
  · wram_simp
    rw [hm₂ c hc, a₅]
  · rw [Data.set_regs_of_ne hqc, k₂ q hq]
    subst hy₁
    rw [Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide)),
      Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide))]

theorem mvStep_exec {w : ℕ} (y : Data 42) {D : ℕ} {A : Matrix (Fin D) (Fin D) (ZMod 3)}
    {u : Fin D → ZMod 3} {PG F : ℕ} (hgp : y.regs gp = PG) (hx : y.regs x = vecNum u)
    (hdim : y.regs dim = D) (hA : Mat3At y.mem PG A) (hPG : PG + D * D ≤ F)
    (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ z, ExecWithin w mvStep y z (SocleMatVecW.time D + 4) ∧ z.regs x = vecNum (A *ᵥ u) ∧
      z.mem = y.mem ∧ ∀ q : Fin 42, 23 ≤ q.val → q ≠ x → z.regs q = y.regs q := by
  unfold mvStep
  wram_exec [hgp, hx, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs mpg = PG := by subst hy₁; wram_simp [hgp]
  have a₂ : y₁.regs mv = vecNum u := by subst hy₁; wram_simp [hx]
  have a₃ : y₁.regs mdd = D := by subst hy₁; wram_simp [hdim]
  have a₄ : y₁.mem = y.mem := by subst hy₁; rfl
  have hA₁ : Mat3At y₁.mem PG A := by rw [a₄]; exact hA
  wram_call (SocleMatVecW.exec (y₁.comap (natBank (k := 14) (n := 42) (by norm_num))) (A := A)
      (u := u) (PG := PG) (F := F) a₁ a₂ a₃ hA₁ hPG hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hm₂, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 42, 14 ≤ q.val → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hr₂' : y₂.regs mres = vecNum (A *ᵥ u) := hr₂
  wram_exec [hr₂']
  refine ⟨by wram_simp, by wram_simp [hm₂, a₄], fun q hq hqx => ?_⟩
  rw [Data.set_regs_of_ne hqx, k₂ q (by omega)]
  subst hy₁
  rw [Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide)),
    Data.set_regs_of_ne (ne_low hq _ (by decide))]

open Algorithm.Socle in
/-- The invariant of `p1Loop` after `c` vectors of `A`. -/
private def P1Inv {D : ℕ} (m₀ : ℕ → ℕ) (A : List (Fin D → ZMod 3)) (PA F : ℕ) (c : ℕ)
    (y : Data 42) : Prop :=
  y.regs pA = PA ∧ y.regs nA = A.length ∧ y.regs dim = D ∧ y.regs res = F ∧ y.regs one = 1 ∧
    (∀ q < F, y.mem q = m₀ q) ∧ VecNumsAt y.mem F (extendBasis [] (A.take c)) ∧
    y.regs cnt = (extendBasis [] (A.take c)).length

open Algorithm.Socle in
private theorem p1_step {w D : ℕ} {m₀ : ℕ → ℕ} {A : List (Fin D → ZMod 3)} {PA F : ℕ}
    (hA : VecNumsAt m₀ PA A) (hAF : PA + A.length ≤ F) (hfit : Fits w (F + D + 3 ^ D + 8))
    (y : Data 42) (hy : P1Inv m₀ A PA F (y.regs k) y) (hlt : y.regs k < A.length) :
    ∃ z, ExecWithin w p1Body y z (extTime D + 3) ∧ P1Inv m₀ A PA F (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hpA, hnA, hdim, hres, h1, hmem, hcur, hcnt⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hcur hcnt
  have h3D : 0 < 3 ^ D := by positivity
  have hbas : IsBas (extendBasis [] (A.take c)) := isBas_nil.extendBasis _
  have hread : y.mem (PA + c) = vecNum A[c] := by rw [hmem _ (by omega), hA c hlt]
  have f₁ : Fits w (PA + c) := hfit.of_le (by omega)
  have f₂ : Fits w (c + 1) := hfit.of_le (by omega)
  unfold p1Body
  wram_exec [hpA, hc, hread]
  refine WP.name fun y₁ hy₁ => ?_
  have b₁ : y₁.regs res = F := by subst hy₁; wram_simp [hres]
  have b₂ : y₁.regs cnt = (extendBasis [] (A.take c)).length := by subst hy₁; wram_simp [hcnt]
  have b₃ : y₁.regs x = vecNum A[c] := by subst hy₁; wram_simp
  have b₄ : y₁.regs dim = D := by subst hy₁; wram_simp [hdim]
  have b₅ : y₁.mem = y.mem := by subst hy₁; rfl
  have hcur₁ : VecNumsAt y₁.mem F (extendBasis [] (A.take c)) := by rw [b₅]; exact hcur
  wram_call (extStep_exec y₁ b₁ b₂ b₃ b₄ hcur₁ hbas.length_le hfit) with y₂ ⟨hv₂, hn₂, hm₂, hk₂⟩
  have hlist : extendOne (extendBasis [] (A.take c)) A[c] = extendBasis [] (A.take (c + 1)) := by
    rw [← List.take_concat_get' A c hlt, extendBasis_concat]
  have c₁ : y₂.regs k = c := by rw [hk₂ k (by decide) (by decide)]; subst hy₁; wram_simp [hc]
  have c₂ : y₂.regs one = 1 := by rw [hk₂ one (by decide) (by decide)]; subst hy₁; wram_simp [h1]
  have c₃ : y₂.regs pA = PA := by rw [hk₂ pA (by decide) (by decide)]; subst hy₁; wram_simp [hpA]
  have c₄ : y₂.regs nA = A.length := by
    rw [hk₂ nA (by decide) (by decide)]; subst hy₁; wram_simp [hnA]
  have c₅ : y₂.regs dim = D := by rw [hk₂ dim (by decide) (by decide)]; exact b₄
  have c₆ : y₂.regs res = F := by rw [hk₂ res (by decide) (by decide)]; exact b₁
  wram_exec [c₁, c₂]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [c₃], by wram_simp [c₄], by wram_simp [c₅], by wram_simp [c₆],
    by wram_simp [c₂], fun q hq => ?_, ?_, ?_⟩
  · wram_simp
    rw [hm₂ q (by omega), b₅, hmem q hq]
  · rw [← hlist]
    exact hv₂.frame fun j _ => by wram_simp
  · wram_simp
    rw [hn₂, hlist]

open Algorithm.Socle in
/-- The invariant of `kLoop` after `c` images under the generator `g` (at `G`). -/
private def KInv {D : ℕ} (m₀ : ℕ → ℕ) (B pre : List (Fin D → ZMod 3))
    (g : Matrix (Fin D) (Fin D) (ZMod 3)) (G F : ℕ) (c : ℕ) (y : Data 42) : Prop :=
  y.regs res = F ∧ y.regs dim = D ∧ y.regs one = 1 ∧ y.regs n0 = B.length ∧ y.regs gp = G ∧
    (∀ q < F, y.mem q = m₀ q) ∧
    VecNumsAt y.mem F (extendBasis B (pre ++ (B.take c).map fun b => g *ᵥ b)) ∧
    y.regs cnt = (extendBasis B (pre ++ (B.take c).map fun b => g *ᵥ b)).length

open Algorithm.Socle in
private theorem k_step {w D : ℕ} {m₀ : ℕ → ℕ} {B pre : List (Fin D → ZMod 3)}
    {g : Matrix (Fin D) (Fin D) (ZMod 3)} {G F : ℕ} (hB : IsBas B) (hg : Mat3At m₀ G g)
    (hGF : G + D * D ≤ F) (hfit : Fits w (F + D + 3 ^ D + 8))
    (y : Data 42) (hy : KInv m₀ B pre g G F (y.regs k) y) (hlt : y.regs k < B.length) :
    ∃ z, ExecWithin w kBody y z (kTime D) ∧ KInv m₀ B pre g G F (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hres, hdim, h1, hn0, hgp, hmem, hcur, hcnt⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hcur hcnt
  set cur := extendBasis B (pre ++ (B.take c).map fun b => g *ᵥ b) with hcurdef
  have h3D : 0 < 3 ^ D := by positivity
  have hbas : IsBas cur := hB.extendBasis _
  have hpre : B <+: cur := prefix_extendBasis _ _
  have hBD := hB.length_le
  have hcB : c < cur.length := lt_of_lt_of_le hlt hpre.length_le
  have hread : y.mem (F + c) = vecNum B[c] := by rw [hcur c hcB, ← hpre.getElem hlt]
  have f₁ : Fits w (F + c) := hfit.of_le (by omega)
  have f₂ : Fits w (c + 1) := hfit.of_le (by omega)
  unfold kBody kTime
  wram_exec [hres, hc, hread]
  refine WP.name fun y₁ hy₁ => ?_
  have b₁ : y₁.regs gp = G := by subst hy₁; wram_simp [hgp]
  have b₂ : y₁.regs x = vecNum B[c] := by subst hy₁; wram_simp
  have b₃ : y₁.regs dim = D := by subst hy₁; wram_simp [hdim]
  have b₄ : y₁.mem = y.mem := by subst hy₁; rfl
  have hg₁ : Mat3At y₁.mem G g := hg.frame fun e he => by rw [b₄, hmem _ (by omega)]
  wram_call (mvStep_exec y₁ (A := g) (u := B[c]) (F := F) b₁ b₂ b₃ hg₁ hGF
      (hfit.of_le (by omega))) with y₂ ⟨hx₂, hm₂, hk₂⟩
  have d₁ : y₂.regs res = F := by rw [hk₂ res (by decide) (by decide)]; subst hy₁; wram_simp [hres]
  have d₂ : y₂.regs cnt = cur.length := by
    rw [hk₂ cnt (by decide) (by decide)]; subst hy₁; wram_simp [hcnt]
  have d₃ : y₂.regs dim = D := by rw [hk₂ dim (by decide) (by decide)]; exact b₃
  have hcur₂ : VecNumsAt y₂.mem F cur := by rw [hm₂, b₄]; exact hcur
  refine WP.seq ?_
  wram_call (extStep_exec y₂ (cur := cur) (u := g *ᵥ B[c]) d₁ d₂ hx₂ d₃ hcur₂ hbas.length_le hfit)
    with y₃ ⟨hv₃, hn₃, hm₃, hk₃⟩
  have hlist : extendOne cur (g *ᵥ B[c]) =
      extendBasis B (pre ++ (B.take (c + 1)).map fun b => g *ᵥ b) := by
    rw [← List.take_concat_get' B c hlt, List.map_append, List.map_singleton, ← List.append_assoc,
      extendBasis_concat]
  have e₁ : ∀ q : Fin 42, 23 ≤ q.val → q ≠ cnt → q ≠ x → q ≠ addr → y₃.regs q = y.regs q := by
    intro q hq hqc hqx hqa
    rw [hk₃ q hq hqc, hk₂ q hq hqx]
    subst hy₁
    rw [Data.set_regs_of_ne hqx, Data.set_regs_of_ne hqa]
  have c₁ : y₃.regs k = c := by rw [e₁ k (by decide) (by decide) (by decide) (by decide), hc]
  have c₂ : y₃.regs one = 1 := by rw [e₁ one (by decide) (by decide) (by decide) (by decide), h1]
  wram_exec [c₁, c₂]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [e₁ res (by decide) (by decide) (by decide) (by decide), hres],
    by wram_simp [e₁ dim (by decide) (by decide) (by decide) (by decide), hdim], by wram_simp [c₂],
    by wram_simp [e₁ n0 (by decide) (by decide) (by decide) (by decide), hn0],
    by wram_simp [e₁ gp (by decide) (by decide) (by decide) (by decide), hgp], fun q hq => ?_, ?_, ?_⟩
  · wram_simp
    rw [hm₃ q (by omega), hm₂, b₄, hmem q hq]
  · rw [← hlist]
    exact hv₃.frame fun j _ => by wram_simp
  · wram_simp
    rw [hn₃, hlist]

open Algorithm.Socle in
/-- The invariant of `aLoop` after `c` generators of the round starting from `B`. -/
private def AInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (B : List (Fin D → ZMod 3)) (PG F : ℕ) (c : ℕ) (y : Data 42) : Prop :=
  y.regs res = F ∧ y.regs dim = D ∧ y.regs one = 1 ∧ y.regs n0 = B.length ∧
    y.regs dd2 = D * D ∧ y.regs ng = gens.length ∧ y.regs gp = PG + c * (D * D) ∧
    (∀ q < F, y.mem q = m₀ q) ∧ VecNumsAt y.mem F (extendBasis B (images (gens.take c) B)) ∧
    y.regs cnt = (extendBasis B (images (gens.take c) B)).length

open Algorithm.Socle in
private theorem a_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {B : List (Fin D → ZMod 3)} {PG F : ℕ} (hB : IsBas B) (hG : Mat3ListAt m₀ PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + D + 3 ^ D + 8))
    (y : Data 42) (hy : AInv m₀ gens B PG F (y.regs a) y) (hlt : y.regs a < gens.length) :
    ∃ z, ExecWithin w aBody y z (aTime D) ∧ AInv m₀ gens B PG F (y.regs a + 1) z ∧
      z.regs a = y.regs a + 1 := by
  obtain ⟨hres, hdim, h1, hn0, hdd2, hng, hgp, hmem, hcur, hcnt⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs a = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hgp hcur hcnt
  have h3D : 0 < 3 ^ D := by positivity
  have hBD := hB.length_le
  have hcG : (c + 1) * (D * D) ≤ gens.length * (D * D) := Nat.mul_le_mul_right _ hlt
  have hcG' : (c + 1) * (D * D) = c * (D * D) + D * D := Nat.succ_mul _ _
  have hgmat : Mat3At m₀ (PG + c * (D * D)) gens[c] := hG c hlt
  have hkT : B.length * (kTime D + 2) ≤ D * (kTime D + 2) := Nat.mul_le_mul_right _ hBD
  unfold aBody aTime
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hK : KInv m₀ B (images (gens.take c) B) gens[c] (PG + c * (D * D)) F (y₁.regs k) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp [hres], by wram_simp [hdim], by wram_simp [h1], by wram_simp [hn0],
      by wram_simp [hgp], fun q hq => by wram_simp [hmem q hq], ?_, ?_⟩
    · simp only [List.take_zero, List.map_nil, List.append_nil]
      exact hcur.frame fun j _ => by wram_simp
    · simp only [List.take_zero, List.map_nil, List.append_nil]
      wram_simp [hcnt]
  obtain ⟨y₂, hy₂, ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := n0) (body := kBody)
    (KInv m₀ B (images (gens.take c) B) gens[c] (PG + c * (D * D)) F)
    (fun y hy => hy.2.2.2.1) (k_step hB hgmat (by omega) hfit) (by omega) hK
  have g₁ : y₂.regs dd2 = D * D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdd2]
  have g₂ : y₂.regs ng = gens.length := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hng]
  have g₃ : y₂.regs a = c := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hc]
  have hlist : extendBasis B (images (gens.take c) B ++ (B.take B.length).map fun b => gens[c] *ᵥ b)
      = extendBasis B (images (gens.take (c + 1)) B) := by
    rw [List.take_length, images_take_succ gens B hlt]
  rw [hy₁k, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  have f₁ : Fits w (PG + c * (D * D) + D * D) := hfit.of_le (by omega)
  have f₂ : Fits w (c + 1) := hfit.of_le (by omega)
  wram_exec [b₅, g₁, g₃, b₃]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [b₁], by wram_simp [b₂], by wram_simp [b₃], by wram_simp [b₄],
    by wram_simp [g₁], by wram_simp [g₂], by wram_simp [b₅]; rw [hcG', Nat.add_assoc], fun q hq => ?_, ?_, ?_⟩
  · wram_simp [b₆ q hq]
  · rw [← hlist]
    exact b₇.frame fun j _ => by wram_simp
  · wram_simp [b₈]
    rw [hlist]

open Algorithm.Socle in
/-- The invariant of `rLoop` after `c` rounds from `B₀`. -/
private def RInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (B₀ : List (Fin D → ZMod 3)) (PG F : ℕ) (c : ℕ) (y : Data 42) : Prop :=
  y.regs res = F ∧ y.regs dim = D ∧ y.regs one = 1 ∧ y.regs dd2 = D * D ∧
    y.regs ng = gens.length ∧ y.regs pG = PG ∧ y.regs rounds = D + 1 ∧
    (∀ q < F, y.mem q = m₀ q) ∧ VecNumsAt y.mem F ((closeStep gens)^[c] B₀) ∧
    y.regs cnt = ((closeStep gens)^[c] B₀).length

open Algorithm.Socle in
private theorem r_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {B₀ : List (Fin D → ZMod 3)} {PG F : ℕ} (hB₀ : IsBas B₀) (hG : Mat3ListAt m₀ PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + D + 3 ^ D + 8))
    (y : Data 42) (hy : RInv m₀ gens B₀ PG F (y.regs r) y) (hlt : y.regs r < D + 1) :
    ∃ z, ExecWithin w rBody y z (rTime D gens.length) ∧ RInv m₀ gens B₀ PG F (y.regs r + 1) z ∧
      z.regs r = y.regs r + 1 := by
  obtain ⟨hres, hdim, h1, hdd2, hng, hpG, hrounds, hmem, hcur, hcnt⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs r = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hcur hcnt
  have h3D : 0 < 3 ^ D := by positivity
  set Bc := (closeStep gens)^[c] B₀ with hBc
  have hB : IsBas Bc := hB₀.iterate_closeStep gens c
  have fPG : Fits w PG := hfit.of_le (by omega)
  unfold rBody rTime
  wram_exec [hcnt, hpG]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁a : y₁.regs a = 0 := by subst hy₁; wram_simp
  have hA : AInv m₀ gens Bc PG F (y₁.regs a) y₁ := by
    rw [hy₁a]
    subst hy₁
    refine ⟨by wram_simp [hres], by wram_simp [hdim], by wram_simp [h1], by wram_simp [hcnt],
      by wram_simp [hdd2], by wram_simp [hng], by wram_simp [hpG]; simp,
      fun q hq => by wram_simp [hmem q hq], ?_, ?_⟩
    · have he : extendBasis Bc (images (gens.take 0) Bc) = Bc := by simp [images]; rfl
      rw [he]
      exact hcur.frame fun j _ => by wram_simp
    · have he : extendBasis Bc (images (gens.take 0) Bc) = Bc := by simp [images]; rfl
      rw [he]
      wram_simp [hcnt]
  obtain ⟨y₂, hy₂, ⟨b₁, b₂, b₃, -, -, -, -, b₈, b₉, b₁₀⟩, -⟩ := ExecWithin.loop_count
    (index := a) (limit := ng) (body := aBody) (AInv m₀ gens Bc PG F)
    (fun y hy => hy.2.2.2.2.2.1) (a_step hB hG hGF hngF hfit) (by omega) hA
  have g₁ : y₂.regs pG = PG := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpG]
  have g₂ : y₂.regs rounds = D + 1 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hrounds]
  have g₃ : y₂.regs r = c := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hc]
  have g₄ : y₂.regs dd2 = D * D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdd2]
  have g₅ : y₂.regs ng = gens.length := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hng]
  have hlist : extendBasis Bc (images (gens.take gens.length) Bc) =
      (closeStep gens)^[c + 1] B₀ := by
    rw [List.take_length, Function.iterate_succ_apply']
    rfl
  rw [hy₁a, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  have f₂ : Fits w (c + 1) := hfit.of_le (by have : D < 3 ^ D := Nat.lt_pow_self (by norm_num); omega)
  wram_exec [g₃, b₃]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [b₁], by wram_simp [b₂], by wram_simp [b₃], by wram_simp [g₄],
    by wram_simp [g₅], by wram_simp [g₁], by wram_simp [g₂], fun q hq => by wram_simp [b₈ q hq],
    ?_, ?_⟩
  · rw [← hlist]
    exact b₉.frame fun j _ => by wram_simp
  · wram_simp [b₁₀]
    rw [hlist]

open Algorithm.Socle in
/-- **Linear closure** (refines `closureBasis`, hence `cyclicSpan` and `cycBasis`). With the
word array of a list `A` at `PA`, the matrices of `gens` at `PG` (`Mat3ListAt`), all below the
frontier `F`, the number of `u` in `vv`, and `F + D + 3^D + 8` fitting a word, `program` writes the
word array of `closureBasis gens (A ++ [u])` at `F` (its length, at most `D`, in `cnt`), leaves `F`
in `res` and sets the frontier to its end. Memory below `F` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (x₀ : Data 42) {D : ℕ} {A : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PA PG F : ℕ}
    (hpA : x₀.regs pA = PA) (hnA : x₀.regs nA = A.length) (hvv : x₀.regs vv = vecNum u)
    (hpG : x₀.regs pG = PG) (hng : x₀.regs ng = gens.length) (hdim : x₀.regs dim = D)
    (hfr : x₀.regs fr = F) (hA : VecNumsAt x₀.mem PA A) (hAF : PA + A.length ≤ F)
    (hG : Mat3ListAt x₀.mem PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w program x₀ y (time D A.length gens.length) ∧
      VecNumsAt y.mem F (closureBasis gens (A ++ [u])) ∧
      y.regs cnt = (closureBasis gens (A ++ [u])).length ∧ y.regs res = F ∧
      y.regs fr = F + (closureBasis gens (A ++ [u])).length ∧
      (closureBasis gens (A ++ [u])).length ≤ D ∧ (∀ c < F, y.mem c = x₀.mem c) ∧
      y.regs pA = PA ∧ y.regs nA = A.length ∧ y.regs vv = vecNum u ∧ y.regs pG = PG ∧
      y.regs ng = gens.length ∧ y.regs dim = D := by
  have hfit' : Fits w (F + D + 3 ^ D + 8) := by
    unfold alloc at hfit; exact hfit.of_le (by omega)
  have h3D : 0 < 3 ^ D := by positivity
  have hDD : D * D ≤ 3 ^ D := socle_sq_le_three_pow D
  have f₁ : Fits w (D + 1) := hfit'.of_le (by omega)
  have f₂ : Fits w (D * D) := hfit'.of_le (by omega)
  have f₃ : Fits w 8 := hfit'.of_le (by omega)
  unfold program time
  wram_exec [hfr, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hP : P1Inv x₀.mem A PA F (y₁.regs k) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp [hpA], by wram_simp [hnA], by wram_simp [hdim], by wram_simp [hfr],
      by wram_simp, fun q _ => by wram_simp, fun j hj => ?_, ?_⟩
    · simp only [List.take_zero] at hj
      exact absurd hj (by simp [extendBasis])
    · wram_simp
      rfl
  obtain ⟨y₂, hy₂, ⟨-, -, a₃, a₄, a₅, a₆, a₇, a₈⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := nA) (body := p1Body) (P1Inv x₀.mem A PA F) (fun y hy => hy.2.1)
    (p1_step hA hAF hfit') (by omega) hP
  rw [List.take_length] at a₇ a₈
  have g₁ : y₂.regs vv = vecNum u := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hvv]
  have g₂ : y₂.regs pG = PG := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpG]
  have g₃ : y₂.regs ng = gens.length := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hng]
  have g₄ : y₂.regs rounds = D + 1 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdim]
  have g₅ : y₂.regs dd2 = D * D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdim]
  have g₆ : y₂.regs pA = PA := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpA]
  have g₇ : y₂.regs nA = A.length := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hnA]
  rw [hy₁k, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [g₁]
  refine WP.name fun y₃ hy₃ => ?_
  have c₁ : y₃.regs res = F := by subst hy₃; wram_simp [a₄]
  have c₂ : y₃.regs cnt = (extendBasis [] A).length := by subst hy₃; wram_simp [a₈]
  have c₃ : y₃.regs x = vecNum u := by subst hy₃; wram_simp [g₁]
  have c₄ : y₃.regs dim = D := by subst hy₃; wram_simp [a₃]
  have c₅ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hbasA : IsBas (extendBasis [] A) := isBas_nil.extendBasis _
  have hcur₃ : VecNumsAt y₃.mem F (extendBasis [] A) := by rw [c₅]; exact a₇
  wram_call (extStep_exec y₃ c₁ c₂ c₃ c₄ hcur₃ hbasA.length_le hfit') with y₄ ⟨hv₄, hn₄, hm₄, hk₄⟩
  have hB₀ : extendOne (extendBasis [] A) u = extendBasis [] (A ++ [u]) :=
    (extendBasis_concat [] A u).symm
  have e₁ : ∀ q : Fin 42, 23 ≤ q.val → q ≠ cnt → q ≠ x → y₄.regs q = y₂.regs q := by
    intro q hq hqc hqx
    rw [hk₄ q hq hqc]
    subst hy₃
    rw [Data.set_regs_of_ne hqx]
  have hbas₀ : IsBas (extendBasis [] (A ++ [u])) := isBas_nil.extendBasis _
  wram_exec
  refine WP.name fun y₅ hy₅ => ?_
  have hy₅r : y₅.regs r = 0 := by subst hy₅; wram_simp
  have hR : RInv x₀.mem gens (extendBasis [] (A ++ [u])) PG F (y₅.regs r) y₅ := by
    rw [hy₅r]
    subst hy₅
    refine ⟨by wram_simp [e₁ res (by decide) (by decide) (by decide), a₄],
      by wram_simp [e₁ dim (by decide) (by decide) (by decide), a₃],
      by wram_simp [e₁ one (by decide) (by decide) (by decide), a₅],
      by wram_simp [e₁ dd2 (by decide) (by decide) (by decide), g₅],
      by wram_simp [e₁ ng (by decide) (by decide) (by decide), g₃],
      by wram_simp [e₁ pG (by decide) (by decide) (by decide), g₂],
      by wram_simp [e₁ rounds (by decide) (by decide) (by decide), g₄],
      fun q hq => ?_, ?_, ?_⟩
    · wram_simp
      rw [hm₄ q (by omega), c₅, a₆ q hq]
    · rw [Function.iterate_zero, id, ← hB₀]
      exact hv₄.frame fun j _ => by wram_simp
    · rw [Function.iterate_zero, id, ← hB₀]
      wram_simp [hn₄]
  obtain ⟨y₆, hy₆, ⟨b₁, b₂, -, -, b₅, b₆, -, b₈, b₉, b₁₀⟩, -⟩ := ExecWithin.loop_count (index := r)
    (limit := rounds) (body := rBody) (RInv x₀.mem gens (extendBasis [] (A ++ [u])) PG F)
    (fun y hy => hy.2.2.2.2.2.2.1) (r_step hbas₀ hG hGF hngF hfit') (by omega) hR
  have g₈ : y₆.regs pA = PA := by
    rw [hy₆.regs_eq (by decide)]; subst hy₅
    wram_simp [e₁ pA (by decide) (by decide) (by decide), g₆]
  have g₉ : y₆.regs nA = A.length := by
    rw [hy₆.regs_eq (by decide)]; subst hy₅
    wram_simp [e₁ nA (by decide) (by decide) (by decide), g₇]
  have g₁₀ : y₆.regs vv = vecNum u := by
    rw [hy₆.regs_eq (by decide)]; subst hy₅
    wram_simp [e₁ vv (by decide) (by decide) (by decide), g₁]
  have hlenD : (closureBasis gens (A ++ [u])).length ≤ D :=
    (hbas₀.iterate_closeStep gens (D + 1)).length_le
  have hcl : (closeStep gens)^[D + 1] (extendBasis [] (A ++ [u])) = closureBasis gens (A ++ [u]) :=
    rfl
  rw [hcl] at b₉ b₁₀
  rw [hy₅r, Nat.sub_zero] at hy₆
  subst hy₅
  refine WP.of_execWithin hy₆ ?_
  have f₄ : Fits w (F + (closureBasis gens (A ++ [u])).length) := hfit'.of_le (by omega)
  have hT : A.length * (extTime D + 3 + 2) = A.length * (extTime D + 5) := by ring
  wram_exec [b₁, b₁₀]
  refine ⟨?_, by wram_simp [b₁₀], by wram_simp [b₁], by wram_simp [b₁, b₁₀], hlenD,
    fun c hc => by wram_simp [b₈ c hc], by wram_simp [g₈], by wram_simp [g₉], by wram_simp [g₁₀],
    by wram_simp [b₆], by wram_simp [b₅], by wram_simp [b₂]⟩
  exact b₉.frame fun j _ => by wram_simp

/-- `SocleClosureW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 42 → Fin rr) (hg : g.Injective) (x₀ : Data rr) {D : ℕ}
    {A : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PA PG F : ℕ}
    (hpA : x₀.regs (g pA) = PA) (hnA : x₀.regs (g nA) = A.length)
    (hvv : x₀.regs (g vv) = vecNum u) (hpG : x₀.regs (g pG) = PG)
    (hng : x₀.regs (g ng) = gens.length) (hdim : x₀.regs (g dim) = D) (hfr : x₀.regs (g fr) = F)
    (hA : VecNumsAt x₀.mem PA A) (hAF : PA + A.length ≤ F) (hG : Mat3ListAt x₀.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w (program.rename g) x₀ y (time D A.length gens.length) ∧
      VecNumsAt y.mem F (Algorithm.Socle.closureBasis gens (A ++ [u])) ∧
      y.regs (g cnt) = (Algorithm.Socle.closureBasis gens (A ++ [u])).length ∧
      y.regs (g res) = F ∧
      y.regs (g fr) = F + (Algorithm.Socle.closureBasis gens (A ++ [u])).length ∧
      (Algorithm.Socle.closureBasis gens (A ++ [u])).length ≤ D ∧
      (∀ c < F, y.mem c = x₀.mem c) ∧
      y.regs (g pA) = PA ∧ y.regs (g nA) = A.length ∧ y.regs (g vv) = vecNum u ∧
      y.regs (g pG) = PG ∧ y.regs (g ng) = gens.length ∧ y.regs (g dim) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x₀.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x₀.comap g) hpA hnA hvv hpG hng hdim hfr hA hAF hG hGF hngF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end SocleClosureW

/-- **The cyclic submodule** (refines `cyclicSpan`, Lemma 9): `SocleClosureW` with the empty list
`A`, since `cyclicSpan gens u = closureBasis gens [u]`. (With `A = Wb` it refines
`cycBasis gens Wb u = closureBasis gens (Wb ++ [u])`.) -/
theorem SocleClosureW.exec_cyclicSpan {w : ℕ} (x₀ : Data 42) {D : ℕ} {u : Fin D → ZMod 3}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PA PG F : ℕ}
    (hpA : x₀.regs SocleClosureW.pA = PA) (hnA : x₀.regs SocleClosureW.nA = 0)
    (hvv : x₀.regs SocleClosureW.vv = vecNum u) (hpG : x₀.regs SocleClosureW.pG = PG)
    (hng : x₀.regs SocleClosureW.ng = gens.length) (hdim : x₀.regs SocleClosureW.dim = D)
    (hfr : x₀.regs SocleClosureW.fr = F) (hPA : PA ≤ F) (hG : Mat3ListAt x₀.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + SocleClosureW.alloc D)) :
    ∃ y, ExecWithin w SocleClosureW.program x₀ y (SocleClosureW.time D 0 gens.length) ∧
      VecNumsAt y.mem F (Algorithm.Socle.cyclicSpan gens u) ∧
      y.regs SocleClosureW.cnt = (Algorithm.Socle.cyclicSpan gens u).length ∧
      y.regs SocleClosureW.res = F ∧
      y.regs SocleClosureW.fr = F + (Algorithm.Socle.cyclicSpan gens u).length ∧
      (Algorithm.Socle.cyclicSpan gens u).length ≤ D ∧ (∀ c < F, y.mem c = x₀.mem c) := by
  obtain ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := SocleClosureW.exec x₀ (A := []) (u := u)
    (gens := gens) (PA := PA) (PG := PG) (F := F) hpA hnA hvv hpG hng hdim hfr
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (by simpa using hPA) hG hGF hngF hfit
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-! ### `SocleSimpleW`: the simplicity test -/

namespace SocleSimpleW

/-- Bank register `pL` of `SocleInSpanW`. -/
abbrev spL : Fin 67 := 0
/-- Bank register `n` of `SocleInSpanW`. -/
abbrev sn : Fin 67 := 1
/-- Bank register `v` of `SocleInSpanW`. -/
abbrev sv : Fin 67 := 2
/-- Bank register `dd` of `SocleInSpanW`. -/
abbrev sdd : Fin 67 := 3
/-- Bank register `found` of `SocleInSpanW`. -/
abbrev sfound : Fin 67 := 15
/-- Bank register `pA` of `SocleClosureW`. -/
abbrev cpA : Fin 67 := 23
/-- Bank register `nA` of `SocleClosureW`. -/
abbrev cnA : Fin 67 := 24
/-- Bank register `vv` of `SocleClosureW`. -/
abbrev cvv : Fin 67 := 25
/-- Bank register `pG` of `SocleClosureW`. -/
abbrev cpG : Fin 67 := 26
/-- Bank register `ng` of `SocleClosureW`. -/
abbrev cng : Fin 67 := 27
/-- Bank register `dim` of `SocleClosureW`. -/
abbrev cdim : Fin 67 := 28
/-- Bank register `fr` of `SocleClosureW`. -/
abbrev cfr : Fin 67 := 29
/-- Bank register `cnt` of `SocleClosureW`. -/
abbrev ccnt : Fin 67 := 31
/-- The address of `Wb` (preserved). -/
abbrev pW : Fin 67 := 42
/-- The length of `Wb` (preserved). -/
abbrev nW : Fin 67 := 43
/-- The number of `v` (preserved). -/
abbrev vv : Fin 67 := 44
/-- The address of the generators (preserved). -/
abbrev pG : Fin 67 := 45
/-- The number of generators (preserved). -/
abbrev ng : Fin 67 := 46
/-- The dimension (preserved). -/
abbrev dim : Fin 67 := 47
/-- The frontier (preserved: the result is a flag). -/
abbrev fr : Fin 67 := 48
/-- The result: `1` iff `isSimpleCyc gens Wb v`. -/
abbrev flag : Fin 67 := 49
/-- The number of the vector `w` tested. -/
abbrev t : Fin 67 := 50
/-- `3^D`. -/
abbrev p3 : Fin 67 := 51
/-- The address of `Cv = cycBasis gens Wb v` (the frontier). -/
abbrev pv : Fin 67 := 52
/-- The length of `Cv`. -/
abbrev nv : Fin 67 := 53
/-- The address of `Cw` (just after `Cv`). -/
abbrev f2 : Fin 67 := 54
/-- Constant one. -/
abbrev one : Fin 67 := 55
/-- Constant zero. -/
abbrev zero : Fin 67 := 56
/-- Constant three. -/
abbrev three : Fin 67 := 57
/-- Counter for `3^D`. -/
abbrev i : Fin 67 := 58
/-- The running conjunction. -/
abbrev okr : Fin 67 := 59
/-- Index into `Cv`. -/
abbrev k : Fin 67 := 60
/-- The number of the vector passed to the subroutines. -/
abbrev xx : Fin 67 := 61
/-- The address of the list for `memStep`. -/
abbrev lp : Fin 67 := 62
/-- The length of the list for `memStep`. -/
abbrev ln : Fin 67 := 63
/-- The frontier for `closStep`. -/
abbrev base : Fin 67 := 64
/-- The length of `Cw`. -/
abbrev nw : Fin 67 := 65
/-- Address scratch. -/
abbrev addr : Fin 67 := 66

/-- `sfound ← [xx ∈ span (list at lp of length ln)]`. -/
def memStep : Code .standard 67 := ram[
  spL ← lp; sn ← ln; sv ← xx; sdd ← dim; ⟪SocleInSpanW.program.rename (natBank (by norm_num))⟫ ]

/-- `cycBasis gens Wb (vector xx)` at `base`. -/
def closStep : Code .standard 67 := ram[
  cpA ← pW; cnA ← nW; cvv ← xx; cpG ← pG; cng ← ng; cdim ← dim; cfr ← base;
  ⟪SocleClosureW.program.rename (natBank (by norm_num))⟫ ]

/-- The instruction bound of `memStep`. -/
def memTime (D : ℕ) : ℕ := SocleInSpanW.time D D + 4

/-- The instruction bound of `closStep`. -/
def closTime (D NW NG : ℕ) : ℕ := SocleClosureW.time D NW NG + 7

private theorem ne_low {q : Fin 67} (hq : 42 ≤ q.val) (p : Fin 67) (hp : p.val < 42) : q ≠ p :=
  fun h => by rw [h] at hq; omega

theorem memStep_exec {w : ℕ} (y : Data 67) {D : ℕ} {L : List (Fin D → ZMod 3)}
    {u : Fin D → ZMod 3} {PL F : ℕ} (hlp : y.regs lp = PL) (hln : y.regs ln = L.length)
    (hxx : y.regs xx = vecNum u) (hdim : y.regs dim = D) (hL : VecNumsAt y.mem PL L)
    (hlen : L.length ≤ D) (hPL : PL + L.length ≤ F) (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ z, ExecWithin w memStep y z (memTime D) ∧
      z.regs sfound = (if Algorithm.Socle.inSpan L u then 1 else 0) ∧ z.mem = y.mem ∧
      ∀ q : Fin 67, 42 ≤ q.val → z.regs q = y.regs q := by
  unfold memStep memTime
  wram_exec [hlp, hln, hxx, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs spL = PL := by subst hy₁; wram_simp [hlp]
  have a₂ : y₁.regs sn = L.length := by subst hy₁; wram_simp [hln]
  have a₃ : y₁.regs sv = vecNum u := by subst hy₁; wram_simp [hxx]
  have a₄ : y₁.regs sdd = D := by subst hy₁; wram_simp [hdim]
  have a₅ : y₁.mem = y.mem := by subst hy₁; rfl
  have hL₁ : VecNumsAt y₁.mem PL L := by rw [a₅]; exact hL
  have ht := SocleInSpanW.time_le hlen
  wram_call (SocleInSpanW.exec (y₁.comap (natBank (k := 20) (n := 67) (by norm_num))) (L := L)
      (u := u) (PL := PL) (F := F) a₁ a₂ a₃ a₄ hL₁ hlen hPL hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hf₂, hm₂, -, -, -, -⟩, hout₂⟩
  refine ⟨by omega, hf₂, by rw [hm₂, a₅], fun q hq => ?_⟩
  rw [hout₂ q (natBank_ne _ (by omega))]
  subst hy₁
  rw [Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide)),
    Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide))]

theorem closStep_exec {w : ℕ} (y : Data 67) {D : ℕ} {Wb : List (Fin D → ZMod 3)}
    {u : Fin D → ZMod 3} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PW PG B : ℕ}
    (hpW : y.regs pW = PW) (hnW : y.regs nW = Wb.length) (hxx : y.regs xx = vecNum u)
    (hpG : y.regs pG = PG) (hng : y.regs ng = gens.length) (hdim : y.regs dim = D)
    (hbase : y.regs base = B) (hW : VecNumsAt y.mem PW Wb) (hWB : PW + Wb.length ≤ B)
    (hG : Mat3ListAt y.mem PG gens) (hGB : PG + gens.length * (D * D) ≤ B)
    (hngB : gens.length ≤ B) (hfit : Fits w (B + SocleClosureW.alloc D)) :
    ∃ z, ExecWithin w closStep y z (closTime D Wb.length gens.length) ∧
      VecNumsAt z.mem B (Algorithm.Socle.cycBasis gens Wb u) ∧
      z.regs ccnt = (Algorithm.Socle.cycBasis gens Wb u).length ∧
      (Algorithm.Socle.cycBasis gens Wb u).length ≤ D ∧ (∀ c < B, z.mem c = y.mem c) ∧
      ∀ q : Fin 67, 42 ≤ q.val → z.regs q = y.regs q := by
  unfold closStep closTime
  wram_exec [hpW, hnW, hxx, hpG, hng, hdim, hbase]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs cpA = PW := by subst hy₁; wram_simp [hpW]
  have a₂ : y₁.regs cnA = Wb.length := by subst hy₁; wram_simp [hnW]
  have a₃ : y₁.regs cvv = vecNum u := by subst hy₁; wram_simp [hxx]
  have a₄ : y₁.regs cpG = PG := by subst hy₁; wram_simp [hpG]
  have a₅ : y₁.regs cng = gens.length := by subst hy₁; wram_simp [hng]
  have a₆ : y₁.regs cdim = D := by subst hy₁; wram_simp [hdim]
  have a₇ : y₁.regs cfr = B := by subst hy₁; wram_simp [hbase]
  have a₈ : y₁.mem = y.mem := by subst hy₁; rfl
  have hW₁ : VecNumsAt y₁.mem PW Wb := by rw [a₈]; exact hW
  have hG₁ : Mat3ListAt y₁.mem PG gens := by rw [a₈]; exact hG
  wram_call (SocleClosureW.exec (y₁.comap (natBank (k := 42) (n := 67) (by norm_num))) (A := Wb)
      (u := u) (gens := gens) (PA := PW) (PG := PG) (F := B) a₁ a₂ a₃ a₄ a₅ a₆ a₇ hW₁ hWB hG₁
      hGB hngB hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hv₂, hc₂, -, -, hl₂, hm₂, -, -, -, -, -, -⟩, hout₂⟩
  refine ⟨by omega, hv₂, hc₂, hl₂, fun c hc => by rw [hm₂ c hc, a₈], fun q hq => ?_⟩
  rw [hout₂ q (natBank_ne _ hq)]
  subst hy₁
  rw [Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide)),
    Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide)),
    Data.set_regs_of_ne (ne_low hq _ (by decide)), Data.set_regs_of_ne (ne_low hq _ (by decide)),
    Data.set_regs_of_ne (ne_low hq _ (by decide))]

/-- Test `Cv[k] ∈ span Cw`; clear `okr` on failure. -/
def uBody : Code .standard 67 := ram[
  addr ← pv + k; xx ← *addr; lp ← f2; ln ← nw; ⟪memStep⟫;
  if sfound = zero then [ okr ← zero ] else [ okr ← okr ]; k ← k + one ]

/-- All vectors of `Cv`. -/
def uLoop : Code .standard 67 := .loop (.lt k nv) uBody

/-- For `w ∈ span Cv`, `w ∉ span Wb`: compute `Cw = cycBasis gens Wb w` after `Cv` and test
`Cv ⊆ span Cw`. -/
def inner2 : Code .standard 67 := ram[
  xx ← t; base ← f2; ⟪closStep⟫; nw ← ccnt; k ← #0; ⟪uLoop⟫ ]

/-- For `w ∈ span Cv`: test `w ∈ span Wb`, and run `inner2` if not. -/
def inner : Code .standard 67 := ram[
  xx ← t; lp ← pW; ln ← nW; ⟪memStep⟫;
  if sfound = zero then [ ⟪inner2⟫ ] else [ okr ← okr ] ]

/-- The vector `w` with number `t`. -/
def tBody : Code .standard 67 := ram[
  xx ← t; lp ← pv; ln ← nv; ⟪memStep⟫;
  if sfound = one then [ ⟪inner⟫ ] else [ okr ← okr ]; t ← t + one ]

/-- All `3^D` vectors `w`. -/
def tLoop : Code .standard 67 := .loop (.lt t p3) tBody

/-- For `v ∉ span Wb`: `Cv` at the frontier, then the test over all `w`. -/
def main : Code .standard 67 := ram[
  xx ← vv; base ← fr; ⟪closStep⟫; pv ← fr; nv ← ccnt; f2 ← pv + nv; okr ← #1; t ← #0;
  ⟪tLoop⟫; flag ← okr ]

/-- `p3 ← 3 p3`. -/
def powBody : Code .standard 67 := ram[ p3 ← p3 * three; i ← i + one ]

/-- `3^D`. -/
def powLoop : Code .standard 67 := .loop (.lt i dim) powBody

/-- `flag ← [isSimpleCyc gens Wb v]`. -/
def program : Code .standard 67 := ram[
  one ← #1; zero ← #0; three ← #3; flag ← #0; p3 ← #1; i ← #0; ⟪powLoop⟫;
  xx ← vv; lp ← pW; ln ← nW; ⟪memStep⟫;
  if sfound = zero then [ ⟪main⟫ ] else [ flag ← zero ] ]

/-- The instruction bound of `uBody`. -/
def uTime (D : ℕ) : ℕ := memTime D + 8

/-- The instruction bound of `inner2`. -/
def inner2Time (D NW NG : ℕ) : ℕ := closTime D NW NG + D * (uTime D + 2) + 6

/-- The instruction bound of `inner`. -/
def innerTime (D NW NG : ℕ) : ℕ := memTime D + inner2Time D NW NG + 4

/-- The instruction bound of `tBody`. -/
def tTime (D NW NG : ℕ) : ℕ := memTime D + innerTime D NW NG + 5

/-- The instruction bound of the program, for dimension `D`, `|Wb| = NW` and `NG` generators. -/
def time (D NW NG : ℕ) : ℕ :=
  memTime D + closTime D NW NG + 3 ^ D * (tTime D NW NG + 2) + 4 * D + 22

/-- The cells used at the frontier (`Cv` and `Cw`, at most `D` each), with the slack
`3^D + 8`. -/
def alloc (D : ℕ) : ℕ := 2 * D + 3 ^ D + 8

private theorem ne_hi {q : Fin 67} (hq : q.val < 59) (p : Fin 67) (hp : 59 ≤ p.val) : q ≠ p :=
  fun h => by rw [h] at hq; omega

open Classical in
/-- The invariant of `uLoop`. -/
private def UInv {D : ℕ} (y₀ : Data 67) (m : ℕ → ℕ) (Cv Cw : List (Fin D → ZMod 3))
    (Q : Prop) (c : ℕ) (y : Data 67) : Prop :=
  (∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y.regs q = y₀.regs q) ∧ y.regs nw = Cw.length ∧
    y.mem = m ∧
    y.regs okr = if Q ∧ ∀ k' (hk' : k' < Cv.length), k' < c →
      Algorithm.Socle.inSpan Cw Cv[k'] = true then 1 else 0

open Classical in
private theorem u_step {w D : ℕ} {y₀ : Data 67} {m : ℕ → ℕ} {Cv Cw : List (Fin D → ZMod 3)}
    {PV F2 : ℕ} {Q : Prop} (h₀pv : y₀.regs pv = PV)
    (h₀f2 : y₀.regs f2 = F2) (h₀dim : y₀.regs dim = D) (h₀one : y₀.regs one = 1)
    (h₀zero : y₀.regs zero = 0) (hCv : VecNumsAt m PV Cv) (hCw : VecNumsAt m F2 Cw)
    (hw : Cw.length ≤ D) (hPV : PV + Cv.length ≤ F2)
    (hfit : Fits w (F2 + D + 3 ^ D + 8))
    (y : Data 67) (hy : UInv y₀ m Cv Cw Q (y.regs k) y) (hlt : y.regs k < Cv.length) :
    ∃ z, ExecWithin w uBody y z (uTime D) ∧ UInv y₀ m Cv Cw Q (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hfr, hnw, hm, hokr⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hokr
  have h3D : 0 < 3 ^ D := by positivity
  have hpv : y.regs pv = PV := (hfr pv (by decide) (by decide)).trans h₀pv
  have hf2 : y.regs f2 = F2 := (hfr f2 (by decide) (by decide)).trans h₀f2
  have hdim : y.regs dim = D := (hfr dim (by decide) (by decide)).trans h₀dim
  have h1 : y.regs one = 1 := (hfr one (by decide) (by decide)).trans h₀one
  have h0 : y.regs zero = 0 := (hfr zero (by decide) (by decide)).trans h₀zero
  have hread : y.mem (PV + c) = vecNum Cv[c] := by rw [hm, hCv c hlt]
  have f₁ : Fits w (PV + c) := hfit.of_le (by omega)
  have f₂ : Fits w (c + 1) := hfit.of_le (by omega)
  unfold uBody uTime
  wram_exec [hpv, hc, hread, hf2, hnw]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs lp = F2 := by subst hy₁; wram_simp [hf2]
  have a₂ : y₁.regs ln = Cw.length := by subst hy₁; wram_simp [hnw]
  have a₃ : y₁.regs xx = vecNum Cv[c] := by subst hy₁; wram_simp
  have a₄ : y₁.regs dim = D := by subst hy₁; wram_simp [hdim]
  have a₅ : y₁.mem = m := by subst hy₁; exact hm
  have hCw₁ : VecNumsAt y₁.mem F2 Cw := by rw [a₅]; exact hCw
  wram_call (memStep_exec y₁ (L := Cw) (u := Cv[c]) (F := F2 + D) a₁ a₂ a₃ a₄ hCw₁ hw
      (by omega) (hfit.of_le (by omega))) with y₂ ⟨hs₂, hm₂, hk₂⟩
  have e₁ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₂.regs q = y.regs q := by
    intro q hq hq'
    rw [hk₂ q hq]
    subst hy₁
    rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
      Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide))]
  have c₁ : y₂.regs zero = 0 := by rw [e₁ zero (by decide) (by decide), h0]
  have c₂ : y₂.regs one = 1 := by rw [e₁ one (by decide) (by decide), h1]
  have c₃ : y₂.regs k = c := by rw [hk₂ k (by decide)]; subst hy₁; wram_simp [hc]
  have c₄ : y₂.regs okr = if Q ∧ ∀ k' (hk' : k' < Cv.length), k' < c →
      Algorithm.Socle.inSpan Cw Cv[k'] = true then 1 else 0 := by
    rw [hk₂ okr (by decide)]; subst hy₁; wram_simp [hokr]
  have c₅ : y₂.regs nw = Cw.length := by rw [hk₂ nw (by decide)]; subst hy₁; wram_simp [hnw]
  have c₆ : y₂.mem = m := by rw [hm₂, a₅]
  have hfrz : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₂.regs q = y₀.regs q :=
    fun q hq hq' => by rw [e₁ q hq hq', hfr q hq hq']
  by_cases hs : Algorithm.Socle.inSpan Cw Cv[c] = true
  · rw [ite_eq_left hs] at hs₂
    wram_exec [hs₂, c₁, c₃, c₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun q hq hq' => ?_, by wram_simp [c₅], by wram_simp [c₆], ?_⟩
    · rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
        hfrz q hq hq']
    · wram_simp [c₄]
      refine socle_ite_one_zero_congr (and_congr Iff.rfl ⟨fun h k' hk' hkc => ?_, fun h k' hk' hkc =>
        h k' hk' (by omega)⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkc with h' | h'
      · exact h k' hk' h'
      · subst h'; exact hs
  · rw [ite_eq_right hs] at hs₂
    wram_exec [hs₂, c₁, c₃, c₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun q hq hq' => ?_, by wram_simp [c₅], by wram_simp [c₆], ?_⟩
    · rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
        hfrz q hq hq']
    · wram_simp [c₁]
      rw [ite_eq_right]
      rintro ⟨-, h⟩
      exact hs (h c hlt (Nat.lt_succ_self c))

open Classical in
theorem inner2_exec {w D : ℕ} (y : Data 67) {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {Wb Cv : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3} {PW PG F : ℕ} {Q : Prop} [Decidable Q]
    (hpW : y.regs pW = PW) (hnW : y.regs nW = Wb.length) (hpG : y.regs pG = PG)
    (hng : y.regs ng = gens.length) (hdim : y.regs dim = D) (ht : y.regs t = vecNum u)
    (hpv : y.regs pv = F) (hnv : y.regs nv = Cv.length) (hf2 : y.regs f2 = F + Cv.length)
    (h1 : y.regs one = 1) (h0 : y.regs zero = 0) (hokr : y.regs okr = if Q then 1 else 0)
    (hW : VecNumsAt y.mem PW Wb) (hWF : PW + Wb.length ≤ F)
    (hG : Mat3ListAt y.mem PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hCv : VecNumsAt y.mem F Cv) (hCvD : Cv.length ≤ D)
    (hfit : Fits w (F + alloc D)) :
    ∃ z, ExecWithin w inner2 y z (inner2Time D Wb.length gens.length) ∧
      z.regs okr = (if Q ∧ ∀ k' (hk' : k' < Cv.length),
        Algorithm.Socle.inSpan (Algorithm.Socle.cycBasis gens Wb u) Cv[k'] = true then 1 else 0) ∧
      (∀ c < F + Cv.length, z.mem c = y.mem c) ∧
      ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → z.regs q = y.regs q := by
  have h3D : 0 < 3 ^ D := by positivity
  have hfitC : Fits w (F + Cv.length + SocleClosureW.alloc D) := by
    unfold alloc at hfit; unfold SocleClosureW.alloc; exact hfit.of_le (by omega)
  have hfitU : Fits w (F + Cv.length + D + 3 ^ D + 8) := by
    unfold alloc at hfit; exact hfit.of_le (by omega)
  have hkT : Cv.length * (uTime D + 2) ≤ D * (uTime D + 2) := Nat.mul_le_mul_right _ hCvD
  unfold inner2 inner2Time
  wram_exec [ht, hf2]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs pW = PW := by subst hy₁; wram_simp [hpW]
  have a₂ : y₁.regs nW = Wb.length := by subst hy₁; wram_simp [hnW]
  have a₃ : y₁.regs xx = vecNum u := by subst hy₁; wram_simp [ht]
  have a₄ : y₁.regs pG = PG := by subst hy₁; wram_simp [hpG]
  have a₅ : y₁.regs ng = gens.length := by subst hy₁; wram_simp [hng]
  have a₆ : y₁.regs dim = D := by subst hy₁; wram_simp [hdim]
  have a₇ : y₁.regs base = F + Cv.length := by subst hy₁; wram_simp [hf2]
  have a₈ : y₁.mem = y.mem := by subst hy₁; rfl
  have hW₁ : VecNumsAt y₁.mem PW Wb := by rw [a₈]; exact hW
  have hG₁ : Mat3ListAt y₁.mem PG gens := by rw [a₈]; exact hG
  wram_call (closStep_exec y₁ (Wb := Wb) (u := u) (gens := gens) (B := F + Cv.length) a₁ a₂ a₃
      a₄ a₅ a₆ a₇ hW₁ (by omega) hG₁ (by omega) (by omega) hfitC) with y₂ ⟨hv₂, hc₂, hl₂, hm₂, hk₂⟩
  wram_exec [hc₂]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃k : y₃.regs k = 0 := by subst hy₃; wram_simp
  have e₃ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₃.regs q = y.regs q := by
    intro q hq hq'
    subst hy₃
    rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
      hk₂ q hq]
    subst hy₁
    rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide))]
  have hokr₃ : y₃.regs okr = if Q then 1 else 0 := by
    subst hy₃; wram_simp; rw [hk₂ okr (by decide)]; subst hy₁; wram_simp [hokr]
  have hm₃ : ∀ c < F + Cv.length, y₃.mem c = y.mem c := by
    intro c hc; subst hy₃; wram_simp; rw [hm₂ c hc, a₈]
  have hCv₃ : VecNumsAt y₃.mem F Cv := hCv.frame fun j hj => hm₃ _ (by omega)
  have hCw₃ : VecNumsAt y₃.mem (F + Cv.length) (Algorithm.Socle.cycBasis gens Wb u) := by
    have : y₃.mem = y₂.mem := by subst hy₃; rfl
    rw [this]; exact hv₂
  have hU : UInv y₃ y₃.mem Cv (Algorithm.Socle.cycBasis gens Wb u) Q (y₃.regs k) y₃ := by
    rw [hy₃k]
    refine ⟨fun q _ _ => rfl, by subst hy₃; wram_simp [hc₂], rfl, ?_⟩
    rw [hokr₃]
    exact socle_ite_one_zero_congr ⟨fun h => ⟨h, fun _ _ h' => absurd h' (Nat.not_lt_zero _)⟩,
      fun h => h.1⟩
  obtain ⟨y₄, hy₄, ⟨hfr₄, -, hm₄, hokr₄⟩, -⟩ := ExecWithin.loop_count (index := k) (limit := nv)
    (body := uBody) (UInv y₃ y₃.mem Cv (Algorithm.Socle.cycBasis gens Wb u) Q)
    (fun y hy => by rw [hy.1 nv (by decide) (by decide), e₃ nv (by decide) (by decide), hnv])
    (u_step (PV := F) (F2 := F + Cv.length)
      (by rw [e₃ pv (by decide) (by decide), hpv]) (by rw [e₃ f2 (by decide) (by decide), hf2])
      (by rw [e₃ dim (by decide) (by decide), hdim]) (by rw [e₃ one (by decide) (by decide), h1])
      (by rw [e₃ zero (by decide) (by decide), h0]) hCv₃ hCw₃ hl₂ le_rfl hfitU) (by omega) hU
  rw [hy₃k, Nat.sub_zero] at hy₄
  subst hy₃
  refine WP.of_execWithin hy₄ ?_
  refine ⟨by omega, ?_, fun c hc => by rw [hm₄]; exact hm₃ c hc, fun q hq hq' => by
    rw [hfr₄ q hq hq']; exact e₃ q hq hq'⟩
  rw [hokr₄]
  exact socle_ite_one_zero_congr (and_congr Iff.rfl ⟨fun h k' hk' => h k' hk' hk', fun h k' hk' _ => h k' hk'⟩)

open Classical in
theorem inner_exec {w D : ℕ} (y : Data 67) {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {Wb Cv : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3} {PW PG F : ℕ} {Q : Prop} [Decidable Q]
    (hpW : y.regs pW = PW) (hnW : y.regs nW = Wb.length) (hpG : y.regs pG = PG)
    (hng : y.regs ng = gens.length) (hdim : y.regs dim = D) (ht : y.regs t = vecNum u)
    (hpv : y.regs pv = F) (hnv : y.regs nv = Cv.length) (hf2 : y.regs f2 = F + Cv.length)
    (h1 : y.regs one = 1) (h0 : y.regs zero = 0) (hokr : y.regs okr = if Q then 1 else 0)
    (hW : VecNumsAt y.mem PW Wb) (hWF : PW + Wb.length ≤ F) (hWD : Wb.length ≤ D)
    (hG : Mat3ListAt y.mem PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hCv : VecNumsAt y.mem F Cv) (hCvD : Cv.length ≤ D)
    (hfit : Fits w (F + alloc D)) :
    ∃ z, ExecWithin w inner y z (innerTime D Wb.length gens.length) ∧
      z.regs okr = (if Q ∧ (Algorithm.Socle.inSpan Wb u = false → ∀ k' (hk' : k' < Cv.length),
        Algorithm.Socle.inSpan (Algorithm.Socle.cycBasis gens Wb u) Cv[k'] = true) then 1 else 0) ∧
      (∀ c < F + Cv.length, z.mem c = y.mem c) ∧
      ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → z.regs q = y.regs q := by
  have h3D : 0 < 3 ^ D := by positivity
  unfold inner innerTime
  wram_exec [ht, hpW, hnW]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs lp = PW := by subst hy₁; wram_simp [hpW]
  have a₂ : y₁.regs ln = Wb.length := by subst hy₁; wram_simp [hnW]
  have a₃ : y₁.regs xx = vecNum u := by subst hy₁; wram_simp [ht]
  have a₄ : y₁.regs dim = D := by subst hy₁; wram_simp [hdim]
  have a₅ : y₁.mem = y.mem := by subst hy₁; rfl
  have hW₁ : VecNumsAt y₁.mem PW Wb := by rw [a₅]; exact hW
  wram_call (memStep_exec y₁ (L := Wb) (u := u) (F := F) a₁ a₂ a₃ a₄ hW₁ hWD hWF
      (by unfold alloc at hfit; exact hfit.of_le (by omega))) with y₂ ⟨hs₂, hm₂, hk₂⟩
  have e₂ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₂.regs q = y.regs q := by
    intro q hq hq'
    rw [hk₂ q hq]
    subst hy₁
    rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
      Data.set_regs_of_ne (ne_hi hq' _ (by decide))]
  have hokr₂ : y₂.regs okr = if Q then 1 else 0 := by
    rw [hk₂ okr (by decide)]; subst hy₁; wram_simp [hokr]
  have c₁ : y₂.regs zero = 0 := by rw [e₂ zero (by decide) (by decide), h0]
  have hm₂' : y₂.mem = y.mem := by rw [hm₂, a₅]
  have hi2 : 6 ≤ inner2Time D Wb.length gens.length := by unfold inner2Time; omega
  by_cases h2 : Algorithm.Socle.inSpan Wb u = true
  · rw [ite_eq_left h2] at hs₂
    wram_exec [hs₂, c₁]
    refine ⟨?_, fun c _ => by wram_simp [hm₂'], fun q hq hq' => ?_⟩
    · wram_simp [hokr₂]
      exact socle_ite_one_zero_congr ⟨fun h => ⟨h, fun h' => absurd h2 (by rw [h']; decide)⟩,
        fun h => h.1⟩
    · rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide))]
      exact e₂ q hq hq'
  · rw [ite_eq_right h2] at hs₂
    have h2' : Algorithm.Socle.inSpan Wb u = false := by simpa using h2
    wram_exec [hs₂, c₁]
    wram_call (inner2_exec y₂ (gens := gens) (Wb := Wb) (Cv := Cv) (u := u) (F := F) (Q := Q)
      (by rw [e₂ pW (by decide) (by decide), hpW]) (by rw [e₂ nW (by decide) (by decide), hnW])
      (by rw [e₂ pG (by decide) (by decide), hpG]) (by rw [e₂ ng (by decide) (by decide), hng])
      (by rw [e₂ dim (by decide) (by decide), hdim]) (by rw [e₂ t (by decide) (by decide), ht])
      (by rw [e₂ pv (by decide) (by decide), hpv]) (by rw [e₂ nv (by decide) (by decide), hnv])
      (by rw [e₂ f2 (by decide) (by decide), hf2]) (by rw [e₂ one (by decide) (by decide), h1])
      c₁ hokr₂ (by rw [hm₂']; exact hW) hWF (by rw [hm₂']; exact hG) hGF hngF
      (by rw [hm₂']; exact hCv) hCvD hfit) with y₃ ⟨hokr₃, hm₃, hk₃⟩
    refine ⟨by omega, ?_, fun c hc => by rw [hm₃ c hc, hm₂'], fun q hq hq' => by
      rw [hk₃ q hq hq', e₂ q hq hq']⟩
    rw [hokr₃]
    exact socle_ite_one_zero_congr (and_congr Iff.rfl ⟨fun h _ => h, fun h => h h2'⟩)

open Classical in
/-- The invariant of `tLoop`, relative to the state `y₀` at its start. -/
private def TInv {D : ℕ} (y₀ : Data 67) (m : ℕ → ℕ)
    (gens : List (Matrix (Fin D) (Fin D) (ZMod 3))) (Wb Cv : List (Fin D → ZMod 3)) (F : ℕ)
    (c : ℕ) (y : Data 67) : Prop :=
  (∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → q ≠ t → y.regs q = y₀.regs q) ∧
    (∀ q < F + Cv.length, y.mem q = m q) ∧
    y.regs okr = if ∀ t' < c, SimplePt gens Wb Cv t' then 1 else 0

open Classical in
private theorem t_step {w D : ℕ} {y₀ : Data 67} {m : ℕ → ℕ}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {Wb Cv : List (Fin D → ZMod 3)}
    {PW PG F : ℕ} (h₀pW : y₀.regs pW = PW) (h₀nW : y₀.regs nW = Wb.length)
    (h₀pG : y₀.regs pG = PG) (h₀ng : y₀.regs ng = gens.length) (h₀dim : y₀.regs dim = D)
    (h₀pv : y₀.regs pv = F) (h₀nv : y₀.regs nv = Cv.length)
    (h₀f2 : y₀.regs f2 = F + Cv.length) (h₀one : y₀.regs one = 1) (h₀zero : y₀.regs zero = 0)
    (hW : VecNumsAt m PW Wb) (hWF : PW + Wb.length ≤ F) (hWD : Wb.length ≤ D)
    (hG : Mat3ListAt m PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hCv : VecNumsAt m F Cv) (hCvD : Cv.length ≤ D)
    (hfit : Fits w (F + alloc D))
    (y : Data 67) (hy : TInv y₀ m gens Wb Cv F (y.regs t) y) (hlt : y.regs t < 3 ^ D) :
    ∃ z, ExecWithin w tBody y z (tTime D Wb.length gens.length) ∧
      TInv y₀ m gens Wb Cv F (y.regs t + 1) z ∧ z.regs t = y.regs t + 1 := by
  obtain ⟨hfr, hmem, hokr⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs t = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hokr
  have h3D : 0 < 3 ^ D := by positivity
  set wv := vecOf c hlt with hwvdef
  have hwv : vecNum wv = c := vecNum_vecOf c hlt
  have g : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → q ≠ t → ∀ V, y₀.regs q = V → y.regs q = V :=
    fun q hq hq' hqt V hV => (hfr q hq hq' hqt).trans hV
  have hpW := g pW (by decide) (by decide) (by decide) _ h₀pW
  have hnW := g nW (by decide) (by decide) (by decide) _ h₀nW
  have hpG := g pG (by decide) (by decide) (by decide) _ h₀pG
  have hng := g ng (by decide) (by decide) (by decide) _ h₀ng
  have hdim := g dim (by decide) (by decide) (by decide) _ h₀dim
  have hpv := g pv (by decide) (by decide) (by decide) _ h₀pv
  have hnv := g nv (by decide) (by decide) (by decide) _ h₀nv
  have hf2 := g f2 (by decide) (by decide) (by decide) _ h₀f2
  have h1 := g one (by decide) (by decide) (by decide) _ h₀one
  have h0 := g zero (by decide) (by decide) (by decide) _ h₀zero
  have hW' : VecNumsAt y.mem PW Wb := hW.frame fun j hj => hmem _ (by omega)
  have hG' : Mat3ListAt y.mem PG gens := hG.frame fun e he => hmem _ (by omega)
  have hCv' : VecNumsAt y.mem F Cv := hCv.frame fun j hj => hmem _ (by omega)
  have f₁ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  have hiT : 6 ≤ innerTime D Wb.length gens.length := by unfold innerTime inner2Time; omega
  unfold tBody tTime
  wram_exec [hc, hpv, hnv]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs lp = F := by subst hy₁; wram_simp [hpv]
  have a₂ : y₁.regs ln = Cv.length := by subst hy₁; wram_simp [hnv]
  have a₃ : y₁.regs xx = vecNum wv := by subst hy₁; wram_simp [hc, hwv]
  have a₄ : y₁.regs dim = D := by subst hy₁; wram_simp [hdim]
  have a₅ : y₁.mem = y.mem := by subst hy₁; rfl
  have hCv₁ : VecNumsAt y₁.mem F Cv := by rw [a₅]; exact hCv'
  wram_call (memStep_exec y₁ (L := Cv) (u := wv) (F := F + Cv.length) a₁ a₂ a₃ a₄ hCv₁ hCvD le_rfl
      (by unfold alloc at hfit; exact hfit.of_le (by omega))) with y₂ ⟨hs₂, hm₂, hk₂⟩
  have e₂ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₂.regs q = y.regs q := by
    intro q hq hq'
    rw [hk₂ q hq]
    subst hy₁
    rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
      Data.set_regs_of_ne (ne_hi hq' _ (by decide))]
  have hokr₂ : y₂.regs okr = if ∀ t' < c, SimplePt gens Wb Cv t' then 1 else 0 := by
    rw [hk₂ okr (by decide)]; subst hy₁; wram_simp [hokr]
  have c₁ : y₂.regs one = 1 := by rw [e₂ one (by decide) (by decide), h1]
  have c₂ : y₂.regs t = c := by rw [e₂ t (by decide) (by decide), hc]
  have hm₂' : y₂.mem = y.mem := by rw [hm₂, a₅]
  by_cases hin : Algorithm.Socle.inSpan Cv wv = true
  · rw [ite_eq_left hin] at hs₂
    wram_exec [hs₂, c₁]
    wram_call (inner_exec y₂ (gens := gens) (Wb := Wb) (Cv := Cv) (u := wv) (F := F)
      (Q := ∀ t' < c, SimplePt gens Wb Cv t')
      (by rw [e₂ pW (by decide) (by decide), hpW]) (by rw [e₂ nW (by decide) (by decide), hnW])
      (by rw [e₂ pG (by decide) (by decide), hpG]) (by rw [e₂ ng (by decide) (by decide), hng])
      (by rw [e₂ dim (by decide) (by decide), hdim]) (by rw [c₂, hwv])
      (by rw [e₂ pv (by decide) (by decide), hpv]) (by rw [e₂ nv (by decide) (by decide), hnv])
      (by rw [e₂ f2 (by decide) (by decide), hf2]) c₁
      (by rw [e₂ zero (by decide) (by decide), h0]) hokr₂ (by rw [hm₂']; exact hW') hWF hWD
      (by rw [hm₂']; exact hG') hGF hngF (by rw [hm₂']; exact hCv') hCvD hfit)
      with y₃ ⟨hokr₃, hm₃, hk₃⟩
    have d₁ : y₃.regs t = c := by rw [hk₃ t (by decide) (by decide), c₂]
    have d₂ : y₃.regs one = 1 := by rw [hk₃ one (by decide) (by decide), c₁]
    wram_exec [d₁, d₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun q hq hq' hqt => ?_, fun q hq => ?_, ?_⟩
    · rw [Data.set_regs_of_ne hqt, hk₃ q hq hq', e₂ q hq hq', hfr q hq hq' hqt]
    · wram_simp
      rw [hm₃ q hq, hm₂', hmem q hq]
    · wram_simp [hokr₃]
      exact socle_ite_one_zero_congr (by
        rw [Nat.forall_lt_succ_right, simplePt_iff_of_inSpan hlt hin])
  · rw [ite_eq_right hin] at hs₂
    wram_exec [hs₂, c₁, c₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun q hq hq' hqt => ?_, fun q hq => ?_, ?_⟩
    · rw [Data.set_regs_of_ne hqt, Data.set_regs_of_ne (ne_hi hq' _ (by decide)), e₂ q hq hq',
        hfr q hq hq' hqt]
    · wram_simp
      rw [hm₂', hmem q hq]
    · wram_simp [hokr₂]
      exact socle_ite_one_zero_congr (by
        rw [Nat.forall_lt_succ_right]
        exact ⟨fun h => ⟨h, simplePt_of_not_inSpan hlt hin⟩, fun h => h.1⟩)

/-- The invariant of `powLoop`. -/
private def PInv (D : ℕ) (m : ℕ → ℕ) (c : ℕ) (y : Data 67) : Prop :=
  y.regs dim = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧ y.regs p3 = 3 ^ c

private theorem pow_step {w D F : ℕ} {m : ℕ → ℕ} (hfit : Fits w (F + alloc D))
    (y : Data 67) (hy : PInv D m (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w powBody y z 2 ∧ PInv D m (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hd, h3, h1, hm, hp3⟩ := hy
  have hpow : 3 ^ y.regs i * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (3 ^ y.regs i * 3) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (y.regs i + 1) := hfit.of_le (by unfold alloc; omega)
  unfold powBody
  wram_exec [hp3, h3, h1]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hd], by wram_simp [h3], by wram_simp [h1], by wram_simp [hm],
    by wram_simp; rw [pow_succ]⟩

open Classical in
/-- **The simplicity test** (refines `isSimpleCyc`, Lemma 9). With the word array of `Wb`
(`|Wb| ≤ D`) at `PW` and the matrices of `gens` at `PG` below the frontier `F`, the number of `v` in
`vv`, and `F + 2D + 3^D + 8` fitting a word, `program` sets `flag` to `1` if
`isSimpleCyc gens Wb v` and to `0` otherwise: it tests `v ∉ span Wb`, computes `Cv = cycBasis gens Wb v`
at `F`, and for each of the `3^D` vectors `w ∈ span Cv` outside `span Wb` computes
`Cw = cycBasis gens Wb w` after `Cv` and tests `Cv ⊆ span Cw`. Memory below `F`, the frontier and
the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 67) {D : ℕ} {Wb : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PW PG F : ℕ}
    (hpW : x.regs pW = PW) (hnW : x.regs nW = Wb.length) (hvv : x.regs vv = vecNum u)
    (hpG : x.regs pG = PG) (hng : x.regs ng = gens.length) (hdim : x.regs dim = D)
    (hfr : x.regs fr = F) (hW : VecNumsAt x.mem PW Wb) (hWF : PW + Wb.length ≤ F)
    (hWD : Wb.length ≤ D) (hG : Mat3ListAt x.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w program x y (time D Wb.length gens.length) ∧
      y.regs flag = (if Algorithm.Socle.isSimpleCyc gens Wb u then 1 else 0) ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs fr = F ∧ y.regs pW = PW ∧
      y.regs nW = Wb.length ∧ y.regs vv = vecNum u ∧ y.regs pG = PG ∧
      y.regs ng = gens.length ∧ y.regs dim = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₀ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  have hT4 : D * (2 + 2) = 4 * D := by ring
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP : PInv D x.mem (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp [hdim], by wram_simp, by wram_simp, by wram_simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨-, -, a₃, a₄, a₅⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := dim)
    (body := powBody) (PInv D x.mem) (fun y hy => hy.1) (pow_step hfit) (by omega) hP
  have g₁ : y₂.regs pW = PW := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpW]
  have g₂ : y₂.regs nW = Wb.length := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hnW]
  have g₃ : y₂.regs vv = vecNum u := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hvv]
  have g₄ : y₂.regs pG = PG := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpG]
  have g₅ : y₂.regs ng = gens.length := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hng]
  have g₆ : y₂.regs dim = D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdim]
  have g₇ : y₂.regs fr = F := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hfr]
  have g₈ : y₂.regs zero = 0 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [g₃, g₁, g₂]
  refine WP.name fun y₃ hy₃ => ?_
  have b₁ : y₃.regs lp = PW := by subst hy₃; wram_simp [g₁]
  have b₂ : y₃.regs ln = Wb.length := by subst hy₃; wram_simp [g₂]
  have b₃ : y₃.regs xx = vecNum u := by subst hy₃; wram_simp [g₃]
  have b₄ : y₃.regs dim = D := by subst hy₃; wram_simp [g₆]
  have b₅ : y₃.mem = x.mem := by subst hy₃; rw [← a₄]; rfl
  have hW₃ : VecNumsAt y₃.mem PW Wb := by rw [b₅]; exact hW
  wram_call (memStep_exec y₃ (L := Wb) (u := u) (F := F) b₁ b₂ b₃ b₄ hW₃ hWD hWF
      (by unfold alloc at hfit; exact hfit.of_le (by omega))) with y₄ ⟨hs₄, hm₄, hk₄⟩
  have e₄ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₄.regs q = y₂.regs q := by
    intro q hq hq'
    rw [hk₄ q hq]
    subst hy₃
    rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
      Data.set_regs_of_ne (ne_hi hq' _ (by decide))]
  have c₀ : y₄.regs zero = 0 := by rw [e₄ zero (by decide) (by decide), g₈]
  have hm₄' : y₄.mem = x.mem := by rw [hm₄, b₅]
  by_cases h0 : Algorithm.Socle.inSpan Wb u = true
  · rw [ite_eq_left h0] at hs₄
    have hns : ¬Algorithm.Socle.isSimpleCyc gens Wb u = true := by
      rw [isSimpleCyc_eq_true_iff]
      rintro ⟨h, -⟩
      rw [h] at h0
      exact absurd h0 (by decide)
    wram_exec [hs₄, c₀]
    refine ⟨?_, fun c _ => by wram_simp [hm₄'], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [c₀]
      rw [ite_eq_right hns]
    · wram_simp [e₄ fr (by decide) (by decide), g₇]
    · wram_simp [e₄ pW (by decide) (by decide), g₁]
    · wram_simp [e₄ nW (by decide) (by decide), g₂]
    · wram_simp [e₄ vv (by decide) (by decide), g₃]
    · wram_simp [e₄ pG (by decide) (by decide), g₄]
    · wram_simp [e₄ ng (by decide) (by decide), g₅]
    · wram_simp [e₄ dim (by decide) (by decide), g₆]
  · rw [ite_eq_right h0] at hs₄
    have h0' : Algorithm.Socle.inSpan Wb u = false := by simpa using h0
    wram_exec [hs₄, c₀]
    unfold main
    have c₁ : y₄.regs vv = vecNum u := by rw [e₄ vv (by decide) (by decide), g₃]
    have c₂ : y₄.regs fr = F := by rw [e₄ fr (by decide) (by decide), g₇]
    wram_exec [c₁, c₂]
    refine WP.name fun y₅ hy₅ => ?_
    have e₅ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₅.regs q = y₂.regs q := by
      intro q hq hq'
      subst hy₅
      rw [Data.set_regs_of_ne (ne_hi hq' _ (by decide)), Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
        e₄ q hq hq']
    have d₁ : y₅.regs xx = vecNum u := by subst hy₅; wram_simp [c₁]
    have d₂ : y₅.regs base = F := by subst hy₅; wram_simp [c₂]
    have d₃ : y₅.mem = x.mem := by subst hy₅; rw [← hm₄']; rfl
    wram_call (closStep_exec y₅ (Wb := Wb) (u := u) (gens := gens) (B := F)
      (by rw [e₅ pW (by decide) (by decide), g₁]) (by rw [e₅ nW (by decide) (by decide), g₂]) d₁
      (by rw [e₅ pG (by decide) (by decide), g₄]) (by rw [e₅ ng (by decide) (by decide), g₅])
      (by rw [e₅ dim (by decide) (by decide), g₆]) d₂ (by rw [d₃]; exact hW) hWF
      (by rw [d₃]; exact hG) hGF hngF
      (by unfold alloc at hfit; unfold SocleClosureW.alloc; exact hfit.of_le (by omega)))
      with y₆ ⟨hv₆, hc₆, hl₆, hm₆, hk₆⟩
    set Cv := Algorithm.Socle.cycBasis gens Wb u with hCvdef
    have e₆ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → y₆.regs q = y₂.regs q := fun q hq hq' => by
      rw [hk₆ q hq, e₅ q hq hq']
    have k₁ : y₆.regs fr = F := by rw [e₆ fr (by decide) (by decide), g₇]
    have hF : Fits w (F + Cv.length) := hfit.of_le (by unfold alloc; omega)
    wram_exec [k₁, hc₆]
    refine WP.name fun y₇ hy₇ => ?_
    have hy₇t : y₇.regs t = 0 := by subst hy₇; wram_simp
    have e₇ : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → q ≠ t → q ≠ pv → q ≠ nv → q ≠ f2 →
        y₇.regs q = y₂.regs q := by
      intro q hq hq' hqt h1 h2 h3
      subst hy₇
      rw [Data.set_regs_of_ne hqt, Data.set_regs_of_ne (ne_hi hq' _ (by decide)),
        Data.set_regs_of_ne h3, Data.set_regs_of_ne h2, Data.set_regs_of_ne h1, e₆ q hq hq']
    have h₇pv : y₇.regs pv = F := by subst hy₇; wram_simp [k₁]
    have h₇nv : y₇.regs nv = Cv.length := by subst hy₇; wram_simp [hc₆]
    have h₇f2 : y₇.regs f2 = F + Cv.length := by subst hy₇; wram_simp [k₁, hc₆]
    have hm₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
    have hW₇ : VecNumsAt y₇.mem PW Wb := by
      rw [hm₇]; exact hW.frame fun j hj => by rw [hm₆ _ (by omega), d₃]
    have hG₇ : Mat3ListAt y₇.mem PG gens := by
      rw [hm₇]; exact hG.frame fun e he => by rw [hm₆ _ (by omega), d₃]
    have hCv₇ : VecNumsAt y₇.mem F Cv := by rw [hm₇]; exact hv₆
    have hT : TInv y₇ y₇.mem gens Wb Cv F (y₇.regs t) y₇ := by
      rw [hy₇t]
      refine ⟨fun q _ _ _ => rfl, fun q _ => rfl, ?_⟩
      have : y₇.regs okr = 1 := by subst hy₇; wram_simp
      rw [this]
      exact (ite_eq_left fun t' ht' => absurd ht' (Nat.not_lt_zero t')).symm
    obtain ⟨y₈, hy₈, ⟨hfr₈, hmem₈, hokr₈⟩, -⟩ := ExecWithin.loop_count (index := t) (limit := p3)
      (body := tBody) (TInv y₇ y₇.mem gens Wb Cv F)
      (fun y hy => by rw [hy.1 p3 (by decide) (by decide) (by decide),
        e₇ p3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a₅])
      (t_step (PW := PW) (PG := PG) (F := F)
        (by rw [e₇ pW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₁])
        (by rw [e₇ nW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₂])
        (by rw [e₇ pG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₄])
        (by rw [e₇ ng (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₅])
        (by rw [e₇ dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₆])
        h₇pv h₇nv h₇f2
        (by rw [e₇ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a₃])
        (by rw [e₇ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₈])
        hW₇ hWF hWD hG₇ hGF hngF hCv₇ hl₆ hfit) (by omega) hT
    have hpr : ∀ q : Fin 67, 42 ≤ q.val → q.val < 59 → q ≠ t → q ≠ pv → q ≠ nv → q ≠ f2 →
        y₈.regs q = y₂.regs q := fun q hq hq' hqt h1 h2 h3 => by
      rw [hfr₈ q hq hq' hqt, e₇ q hq hq' hqt h1 h2 h3]
    rw [hy₇t, Nat.sub_zero] at hy₈
    subst hy₇
    refine WP.of_execWithin hy₈ ?_
    wram_exec [hokr₈]
    refine ⟨?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hokr₈]
      refine socle_ite_one_zero_congr ?_
      rw [isSimpleCyc_eq_true_iff]
      exact ⟨fun h => ⟨h0', h⟩, fun h => h.2⟩
    · wram_simp
      rw [hmem₈ c (by omega)]
      show y₆.mem c = x.mem c
      rw [hm₆ c hc, d₃]
    · wram_simp [hpr fr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₇]
    · wram_simp [hpr pW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₁]
    · wram_simp [hpr nW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₂]
    · wram_simp [hpr vv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₃]
    · wram_simp [hpr pG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₄]
    · wram_simp [hpr ng (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₅]
    · wram_simp [hpr dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g₆]

/-- `SocleSimpleW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 67 → Fin rr) (hg : g.Injective) (x : Data rr) {D : ℕ}
    {Wb : List (Fin D → ZMod 3)} {u : Fin D → ZMod 3}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PW PG F : ℕ}
    (hpW : x.regs (g pW) = PW) (hnW : x.regs (g nW) = Wb.length) (hvv : x.regs (g vv) = vecNum u)
    (hpG : x.regs (g pG) = PG) (hng : x.regs (g ng) = gens.length) (hdim : x.regs (g dim) = D)
    (hfr : x.regs (g fr) = F) (hW : VecNumsAt x.mem PW Wb) (hWF : PW + Wb.length ≤ F)
    (hWD : Wb.length ≤ D) (hG : Mat3ListAt x.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D Wb.length gens.length) ∧
      y.regs (g flag) = (if Algorithm.Socle.isSimpleCyc gens Wb u then 1 else 0) ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs (g fr) = F ∧ y.regs (g pW) = PW ∧
      y.regs (g nW) = Wb.length ∧ y.regs (g vv) = vecNum u ∧ y.regs (g pG) = PG ∧
      y.regs (g ng) = gens.length ∧ y.regs (g dim) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpW hnW hvv hpG hng hdim hfr hW hWF hWD hG hGF
      hngF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end SocleSimpleW

/-- `SocleClosureW.time` is monotone in the length of `A`. -/
theorem SocleClosureW.time_mono {D NA NA' NG : ℕ} (h : NA ≤ NA') :
    SocleClosureW.time D NA NG ≤ SocleClosureW.time D NA' NG := by
  unfold SocleClosureW.time
  have := Nat.mul_le_mul_right (SocleClosureW.extTime D + 5) h
  omega

/-- `SocleSimpleW.time` is monotone in the length of `Wb`. -/
theorem SocleSimpleW.time_mono {D NW NW' NG : ℕ} (h : NW ≤ NW') :
    SocleSimpleW.time D NW NG ≤ SocleSimpleW.time D NW' NG := by
  have hc := SocleClosureW.time_mono (D := D) (NG := NG) h
  unfold SocleSimpleW.time SocleSimpleW.tTime SocleSimpleW.innerTime SocleSimpleW.inner2Time
    SocleSimpleW.closTime
  have := Nat.mul_le_mul_left (3 ^ D) (show
    SocleSimpleW.memTime D + (SocleSimpleW.memTime D + (SocleClosureW.time D NW NG + 7 +
      D * (SocleSimpleW.uTime D + 2) + 6) + 4) + 5 + 2 ≤
    SocleSimpleW.memTime D + (SocleSimpleW.memTime D + (SocleClosureW.time D NW' NG + 7 +
      D * (SocleSimpleW.uTime D + 2) + 6) + 4) + 5 + 2 by omega)
  omega

/-! ### `SocleStepW`: one socle step, in place -/

namespace SocleStepW

/-- Bank register `pL` of `SocleExtendW`. -/
abbrev epL : Fin 79 := 0
/-- Bank register `n` of `SocleExtendW`. -/
abbrev en : Fin 79 := 1
/-- Bank register `v` of `SocleExtendW`. -/
abbrev ev : Fin 79 := 2
/-- Bank register `dd` of `SocleExtendW`. -/
abbrev edd : Fin 79 := 3
/-- Bank register `pW` of `SocleSimpleW`. -/
abbrev spW : Fin 79 := 42
/-- Bank register `nW` of `SocleSimpleW`. -/
abbrev snW : Fin 79 := 43
/-- Bank register `vv` of `SocleSimpleW`. -/
abbrev svv : Fin 79 := 44
/-- Bank register `pG` of `SocleSimpleW`. -/
abbrev spG : Fin 79 := 45
/-- Bank register `ng` of `SocleSimpleW`. -/
abbrev sng : Fin 79 := 46
/-- Bank register `dim` of `SocleSimpleW`. -/
abbrev sdim : Fin 79 := 47
/-- Bank register `fr` of `SocleSimpleW`. -/
abbrev sfr : Fin 79 := 48
/-- Bank register `flag` of `SocleSimpleW`. -/
abbrev sflag : Fin 79 := 49
/-- The address of the chain array (preserved); its first `n0` cells hold `Wb`. -/
abbrev pC : Fin 79 := 67
/-- `|Wb|` (preserved). -/
abbrev n0 : Fin 79 := 68
/-- The address of the generators (preserved). -/
abbrev pG : Fin 79 := 69
/-- The number of generators (preserved). -/
abbrev ng : Fin 79 := 70
/-- The dimension (preserved). -/
abbrev dim : Fin 79 := 71
/-- The frontier on exit: the end of the chain array. -/
abbrev fr : Fin 79 := 72
/-- The current length of the chain array. -/
abbrev cnt : Fin 79 := 73
/-- The number of the vector `v` tested. -/
abbrev t : Fin 79 := 74
/-- `3^D`. -/
abbrev p3 : Fin 79 := 75
/-- Constant one. -/
abbrev one : Fin 79 := 76
/-- Constant three. -/
abbrev three : Fin 79 := 77
/-- Counter for `3^D`. -/
abbrev i : Fin 79 := 78

/-- `sflag ← [isSimpleCyc gens Wb v]`, with scratch after the chain array. -/
def simpStep : Code .standard 79 := ram[
  sfr ← pC + cnt; spW ← pC; snW ← n0; svv ← t; spG ← pG; sng ← ng; sdim ← dim;
  ⟪SocleSimpleW.program.rename (natBank (by norm_num))⟫ ]

/-- `extendOne` of the chain array and `v`. -/
def extStep : Code .standard 79 := ram[
  epL ← pC; en ← cnt; ev ← t; edd ← dim; ⟪SocleExtendW.program.rename (natBank (by norm_num))⟫;
  cnt ← en ]

/-- The vector `v` with number `t`. -/
def tBody : Code .standard 79 := ram[
  ⟪simpStep⟫; if sflag = one then [ ⟪extStep⟫ ] else [ t ← t ]; t ← t + one ]

/-- All `3^D` vectors. -/
def tLoop : Code .standard 79 := .loop (.lt t p3) tBody

/-- `p3 ← 3 p3`. -/
def powBody : Code .standard 79 := ram[ p3 ← p3 * three; i ← i + one ]

/-- `3^D`. -/
def powLoop : Code .standard 79 := .loop (.lt i dim) powBody

/-- `socleStep gens Wb`, extending the chain array in place. -/
def program : Code .standard 79 := ram[
  one ← #1; three ← #3; p3 ← #1; i ← #0; ⟪powLoop⟫; cnt ← n0; t ← #0; ⟪tLoop⟫;
  fr ← pC + cnt ]

/-- The instruction bound of `simpStep`. -/
def simpTime (D NW NG : ℕ) : ℕ := SocleSimpleW.time D NW NG + 7

/-- The instruction bound of `extStep`. -/
def extTime (D : ℕ) : ℕ := SocleExtendW.time D D + 5

/-- The instruction bound of `tBody`. -/
def tTime (D NW NG : ℕ) : ℕ := simpTime D NW NG + extTime D + 2

/-- The instruction bound of the program, for dimension `D`, `|Wb| = NW` and `NG` generators. -/
def time (D NW NG : ℕ) : ℕ := 3 ^ D * (tTime D NW NG + 2) + 4 * D + 11

/-- The cells used after the initial frontier `F = pC + |Wb|`: the new vectors of the chain (at
most `D`), the scratch of `SocleSimpleW` after them, and the slack `3^D + 8`. -/
def alloc (D : ℕ) : ℕ := 3 * D + 3 ^ D + 8

theorem simpStep_exec {w : ℕ} (y : Data 79) {D : ℕ} {Wb : List (Fin D → ZMod 3)}
    {u : Fin D → ZMod 3} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PC PG N : ℕ}
    (hpC : y.regs pC = PC) (hcnt : y.regs cnt = N) (hn0 : y.regs n0 = Wb.length)
    (ht : y.regs t = vecNum u) (hpG : y.regs pG = PG) (hng : y.regs ng = gens.length)
    (hdim : y.regs dim = D) (hW : VecNumsAt y.mem PC Wb) (hWN : Wb.length ≤ N)
    (hWD : Wb.length ≤ D) (hG : Mat3ListAt y.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ PC + N) (hngF : gens.length ≤ PC + N)
    (hfit : Fits w (PC + N + SocleSimpleW.alloc D)) :
    ∃ z, ExecWithin w simpStep y z (simpTime D Wb.length gens.length) ∧
      z.regs sflag = (if Algorithm.Socle.isSimpleCyc gens Wb u then 1 else 0) ∧
      (∀ c < PC + N, z.mem c = y.mem c) ∧ ∀ q : Fin 79, 67 ≤ q.val → z.regs q = y.regs q := by
  have f₁ : Fits w (PC + N) := hfit.of_le (by omega)
  unfold simpStep simpTime
  wram_exec [hpC, hcnt, hn0, ht, hpG, hng, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs spW = PC := by subst hy₁; wram_simp [hpC]
  have a₂ : y₁.regs snW = Wb.length := by subst hy₁; wram_simp [hn0]
  have a₃ : y₁.regs svv = vecNum u := by subst hy₁; wram_simp [ht]
  have a₄ : y₁.regs spG = PG := by subst hy₁; wram_simp [hpG]
  have a₅ : y₁.regs sng = gens.length := by subst hy₁; wram_simp [hng]
  have a₆ : y₁.regs sdim = D := by subst hy₁; wram_simp [hdim]
  have a₇ : y₁.regs sfr = PC + N := by subst hy₁; wram_simp [hpC, hcnt]
  have a₈ : y₁.mem = y.mem := by subst hy₁; rfl
  have hW₁ : VecNumsAt y₁.mem PC Wb := by rw [a₈]; exact hW
  have hG₁ : Mat3ListAt y₁.mem PG gens := by rw [a₈]; exact hG
  wram_call (SocleSimpleW.exec (y₁.comap (natBank (k := 67) (n := 79) (by norm_num))) (Wb := Wb)
      (u := u) (gens := gens) (PW := PC) (PG := PG) (F := PC + N) a₁ a₂ a₃ a₄ a₅ a₆ a₇
      hW₁ (by omega) hWD hG₁ hGF hngF hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hf₂, hm₂, -, -, -, -, -, -, -⟩, hout₂⟩
  refine ⟨by omega, hf₂, fun c hc => by rw [hm₂ c hc, a₈], fun q hq => ?_⟩
  rw [hout₂ q (natBank_ne _ hq)]
  subst hy₁
  have hne : ∀ p : Fin 79, p.val < 67 → q ≠ p := fun p hp h => by rw [h] at hq; omega
  rw [Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
    Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
    Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
    Data.set_regs_of_ne (hne _ (by decide))]

theorem extStep_exec {w : ℕ} (y : Data 79) {D : ℕ} {cur : List (Fin D → ZMod 3)}
    {u : Fin D → ZMod 3} {PC : ℕ} (hpC : y.regs pC = PC) (hcnt : y.regs cnt = cur.length)
    (ht : y.regs t = vecNum u) (hdim : y.regs dim = D) (hcur : VecNumsAt y.mem PC cur)
    (hlen : cur.length ≤ D) (hfit : Fits w (PC + cur.length + 3 ^ D + 8)) :
    ∃ z, ExecWithin w extStep y z (extTime D) ∧
      VecNumsAt z.mem PC (Algorithm.Socle.extendOne cur u) ∧
      z.regs cnt = (Algorithm.Socle.extendOne cur u).length ∧
      (∀ c, c ≠ PC + cur.length → z.mem c = y.mem c) ∧
      ∀ q : Fin 79, 67 ≤ q.val → q ≠ cnt → z.regs q = y.regs q := by
  unfold extStep extTime
  wram_exec [hpC, hcnt, ht, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs epL = PC := by subst hy₁; wram_simp [hpC]
  have a₂ : y₁.regs en = cur.length := by subst hy₁; wram_simp [hcnt]
  have a₃ : y₁.regs ev = vecNum u := by subst hy₁; wram_simp [ht]
  have a₄ : y₁.regs edd = D := by subst hy₁; wram_simp [hdim]
  have a₅ : y₁.mem = y.mem := by subst hy₁; rfl
  have hcur₁ : VecNumsAt y₁.mem PC cur := by rw [a₅]; exact hcur
  wram_call (SocleExtendW.exec (y₁.comap (natBank (k := 23) (n := 79) (by norm_num))) (B := cur)
      (u := u) (PB := PC) a₁ a₂ a₃ a₄ hcur₁ hlen hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hv₂, hn₂, hm₂, -, -, -⟩, hout₂⟩
  have hn₂' : y₂.regs en = (Algorithm.Socle.extendOne cur u).length := hn₂
  have htl := SocleExtendW.time_le hlen
  wram_exec [hn₂']
  refine ⟨?_, by wram_simp, fun c hc => ?_, fun q hq hqc => ?_⟩
  · exact hv₂.frame fun j _ => by wram_simp
  · wram_simp
    rw [hm₂ c hc, a₅]
  · rw [Data.set_regs_of_ne hqc, hout₂ q (natBank_ne _ (by omega))]
    subst hy₁
    have hne : ∀ p : Fin 79, p.val < 67 → q ≠ p := fun p hp h => by rw [h] at hq; omega
    rw [Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
      Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide))]

open Algorithm.Socle in
/-- The invariant of `tLoop`, relative to the state `y₀` at its start. -/
private def TInv {D : ℕ} (y₀ : Data 79) (m₀ : ℕ → ℕ)
    (gens : List (Matrix (Fin D) (Fin D) (ZMod 3))) (Wb : List (Fin D → ZMod 3)) (PC F : ℕ)
    (c : ℕ) (y : Data 79) : Prop :=
  (∀ q : Fin 79, 67 ≤ q.val → q ≠ t → q ≠ cnt → y.regs q = y₀.regs q) ∧
    (∀ q < F, y.mem q = m₀ q) ∧
    VecNumsAt y.mem PC (extendBasis Wb (((allVecs D).take c).filter (isSimpleCyc gens Wb))) ∧
    y.regs cnt = (extendBasis Wb (((allVecs D).take c).filter (isSimpleCyc gens Wb))).length

open Algorithm.Socle in
private theorem t_step {w D : ℕ} {y₀ : Data 79} {m₀ : ℕ → ℕ}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {Wb : List (Fin D → ZMod 3)} {PC PG F : ℕ}
    (h₀pC : y₀.regs pC = PC) (h₀n0 : y₀.regs n0 = Wb.length) (h₀pG : y₀.regs pG = PG)
    (h₀ng : y₀.regs ng = gens.length) (h₀dim : y₀.regs dim = D) (h₀one : y₀.regs one = 1)
    (hF : PC + Wb.length = F) (hWb : IsBas Wb) (hW : VecNumsAt m₀ PC Wb)
    (hG : Mat3ListAt m₀ PG gens) (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + alloc D))
    (y : Data 79) (hy : TInv y₀ m₀ gens Wb PC F (y.regs t) y) (hlt : y.regs t < 3 ^ D) :
    ∃ z, ExecWithin w tBody y z (tTime D Wb.length gens.length) ∧
      TInv y₀ m₀ gens Wb PC F (y.regs t + 1) z ∧ z.regs t = y.regs t + 1 := by
  obtain ⟨hfr, hmem, hcur, hcnt⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs t = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hcur hcnt
  have h3D : 0 < 3 ^ D := by positivity
  set cur := extendBasis Wb (((allVecs D).take c).filter (isSimpleCyc gens Wb)) with hcurdef
  have hbas : IsBas cur := hWb.extendBasis _
  have hpre : Wb <+: cur := prefix_extendBasis _ _
  have hlen := hbas.length_le
  have hWc := hpre.length_le
  set wv := vecOf c hlt with hwvdef
  have hwv : vecNum wv = c := vecNum_vecOf c hlt
  have g : ∀ q : Fin 79, 67 ≤ q.val → q ≠ t → q ≠ cnt → ∀ V, y₀.regs q = V → y.regs q = V :=
    fun q hq hqt hqc V hV => (hfr q hq hqt hqc).trans hV
  have hpC := g pC (by decide) (by decide) (by decide) _ h₀pC
  have hn0 := g n0 (by decide) (by decide) (by decide) _ h₀n0
  have hpG := g pG (by decide) (by decide) (by decide) _ h₀pG
  have hng := g ng (by decide) (by decide) (by decide) _ h₀ng
  have hdim := g dim (by decide) (by decide) (by decide) _ h₀dim
  have h1 := g one (by decide) (by decide) (by decide) _ h₀one
  have hW' : VecNumsAt y.mem PC Wb := hW.frame fun j hj => hmem _ (by omega)
  have hG' : Mat3ListAt y.mem PG gens := hG.frame fun e he => hmem _ (by omega)
  have hext2 : 2 ≤ extTime D := by unfold extTime; omega
  have f₁ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  unfold tBody tTime
  wram_exec
  wram_call (simpStep_exec y (Wb := Wb) (u := wv) (gens := gens) (PC := PC) (PG := PG)
    (N := cur.length) hpC hcnt hn0 (by rw [hc, hwv]) hpG hng hdim hW' hWc hWb.length_le hG'
    (by omega) (by omega) (by unfold alloc at hfit; unfold SocleSimpleW.alloc
                              exact hfit.of_le (by omega))) with y₁ ⟨hs₁, hm₁, hk₁⟩
  have c₁ : y₁.regs one = 1 := by rw [hk₁ one (by decide), h1]
  have c₂ : y₁.regs t = c := by rw [hk₁ t (by decide), hc]
  have hcur₁ : VecNumsAt y₁.mem PC cur := hcur.frame fun j hj => hm₁ _ (by omega)
  by_cases hs : isSimpleCyc gens Wb wv = true
  · rw [ite_eq_left hs] at hs₁
    wram_exec [hs₁, c₁]
    wram_call (extStep_exec y₁ (cur := cur) (u := wv) (PC := PC)
      (by rw [hk₁ pC (by decide), hpC]) (by rw [hk₁ cnt (by decide), hcnt]) (by rw [c₂, hwv])
      (by rw [hk₁ dim (by decide), hdim]) hcur₁ hlen
      (by unfold alloc at hfit; exact hfit.of_le (by omega))) with y₂ ⟨hv₂, hn₂, hm₂, hk₂⟩
    have d₁ : y₂.regs t = c := by rw [hk₂ t (by decide) (by decide), c₂]
    have d₂ : y₂.regs one = 1 := by rw [hk₂ one (by decide) (by decide), c₁]
    have hnext := extendBasis_filter_take_succ gens Wb hlt
    rw [ite_eq_left hs] at hnext
    wram_exec [d₁, d₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun q hq hqt hqc => ?_, fun q hq => ?_, ?_, ?_⟩
    · rw [Data.set_regs_of_ne hqt, hk₂ q hq hqc, hk₁ q hq, hfr q hq hqt hqc]
    · wram_simp
      rw [hm₂ q (by omega), hm₁ q (by omega), hmem q hq]
    · rw [hnext]
      exact hv₂.frame fun j _ => by wram_simp
    · wram_simp [hn₂]
      rw [hnext]
  · rw [ite_eq_right hs] at hs₁
    have hnext := extendBasis_filter_take_succ gens Wb hlt
    rw [ite_eq_right hs] at hnext
    wram_exec [hs₁, c₁, c₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨fun q hq hqt hqc => ?_, fun q hq => ?_, ?_, ?_⟩
    · rw [Data.set_regs_of_ne hqt, Data.set_regs_of_ne hqt, hk₁ q hq, hfr q hq hqt hqc]
    · wram_simp
      rw [hm₁ q (by omega), hmem q hq]
    · rw [hnext]
      exact hcur₁.frame fun j _ => by wram_simp
    · wram_simp [hk₁ cnt (by decide), hcnt]
      rw [hnext]

/-- The invariant of `powLoop`. -/
private def PInv (D : ℕ) (m : ℕ → ℕ) (c : ℕ) (y : Data 79) : Prop :=
  y.regs dim = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧ y.regs p3 = 3 ^ c

private theorem pow_step {w D F : ℕ} {m : ℕ → ℕ} (hfit : Fits w (F + alloc D))
    (y : Data 79) (hy : PInv D m (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w powBody y z 2 ∧ PInv D m (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hd, h3, h1, hm, hp3⟩ := hy
  have hpow : 3 ^ y.regs i * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (3 ^ y.regs i * 3) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (y.regs i + 1) := hfit.of_le (by unfold alloc; omega)
  unfold powBody
  wram_exec [hp3, h3, h1]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hd], by wram_simp [h3], by wram_simp [h1], by wram_simp [hm],
    by wram_simp; rw [pow_succ]⟩

open Algorithm.Socle in
/-- **One socle step** (refines `socleStep`, Lemma 9). With the word array of a basis `Wb` at `PC`
ending at the frontier `F = PC + |Wb|`, the matrices of `gens` at `PG` below `F`, and
`F + 3D + 3^D + 8` fitting a word, `program` extends the array in place to the word array of
`socleStep gens Wb` (all `3^D` vectors `v` with `isSimpleCyc gens Wb v` are passed to `extendOne`, in
the order of `allVecs`), with its length in `cnt` and its end in `fr`. Memory below `F` and the input
registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 79) {D : ℕ} {Wb : List (Fin D → ZMod 3)}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PC PG F : ℕ}
    (hpC : x.regs pC = PC) (hn0 : x.regs n0 = Wb.length) (hpG : x.regs pG = PG)
    (hng : x.regs ng = gens.length) (hdim : x.regs dim = D) (hF : PC + Wb.length = F)
    (hW : VecNumsAt x.mem PC Wb) (hWb : IsBas Wb) (hG : Mat3ListAt x.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w program x y (time D Wb.length gens.length) ∧
      VecNumsAt y.mem PC (socleStep gens Wb) ∧ y.regs cnt = (socleStep gens Wb).length ∧
      y.regs fr = PC + (socleStep gens Wb).length ∧ (socleStep gens Wb).length ≤ D ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs pC = PC ∧ y.regs n0 = Wb.length ∧ y.regs pG = PG ∧
      y.regs ng = gens.length ∧ y.regs dim = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₀ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  have hT4 : D * (2 + 2) = 4 * D := by ring
  have hlenS : (socleStep gens Wb).length ≤ D := (hWb.extendBasis _).length_le
  unfold program time
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP : PInv D x.mem (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp [hdim], by wram_simp, by wram_simp, by wram_simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨-, -, a₃, a₄, a₅⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := dim)
    (body := powBody) (PInv D x.mem) (fun y hy => hy.1) (pow_step hfit) (by omega) hP
  have g₁ : y₂.regs pC = PC := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpC]
  have g₂ : y₂.regs n0 = Wb.length := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hn0]
  have g₃ : y₂.regs pG = PG := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpG]
  have g₄ : y₂.regs ng = gens.length := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hng]
  have g₅ : y₂.regs dim = D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdim]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [g₂]
  refine WP.name fun y₀ hy₀ => ?_
  have hy₀t : y₀.regs t = 0 := by subst hy₀; wram_simp
  have hT : TInv y₀ x.mem gens Wb PC F (y₀.regs t) y₀ := by
    rw [hy₀t]
    refine ⟨fun q _ _ _ => rfl, fun q _ => by subst hy₀; wram_simp [a₄], ?_, ?_⟩
    · simp only [List.take_zero, List.filter_nil]
      exact hW.frame fun j _ => by subst hy₀; wram_simp [a₄]
    · simp only [List.take_zero, List.filter_nil]
      subst hy₀; wram_simp [g₂]
      rfl
  have e₀ : ∀ q : Fin 79, q ≠ t → q ≠ cnt → y₀.regs q = y₂.regs q := fun q hqt hqc => by
    subst hy₀; rw [Data.set_regs_of_ne hqt, Data.set_regs_of_ne hqc]
  obtain ⟨y₃, hy₃, ⟨hfr₃, hmem₃, hcur₃, hcnt₃⟩, -⟩ := ExecWithin.loop_count (index := t)
    (limit := p3) (body := tBody) (TInv y₀ x.mem gens Wb PC F)
    (fun y hy => by rw [hy.1 p3 (by decide) (by decide) (by decide), e₀ p3 (by decide) (by decide),
      a₅])
    (t_step (PC := PC) (PG := PG) (by rw [e₀ pC (by decide) (by decide), g₁])
      (by rw [e₀ n0 (by decide) (by decide), g₂]) (by rw [e₀ pG (by decide) (by decide), g₃])
      (by rw [e₀ ng (by decide) (by decide), g₄]) (by rw [e₀ dim (by decide) (by decide), g₅])
      (by rw [e₀ one (by decide) (by decide), a₃]) hF hWb hW hG hGF hngF hfit) (by omega) hT
  rw [extendBasis_filter_take_all] at hcur₃ hcnt₃
  have hpr : ∀ q : Fin 79, 67 ≤ q.val → q ≠ t → q ≠ cnt → y₃.regs q = y₂.regs q :=
    fun q hq hqt hqc => by rw [hfr₃ q hq hqt hqc, e₀ q hqt hqc]
  have hF' : Fits w (PC + (socleStep gens Wb).length) := hfit.of_le (by unfold alloc; omega)
  rw [hy₀t, Nat.sub_zero] at hy₃
  subst hy₀
  refine WP.of_execWithin hy₃ ?_
  have k₁ : y₃.regs pC = PC := by rw [hpr pC (by decide) (by decide) (by decide), g₁]
  wram_exec [k₁, hcnt₃]
  refine ⟨?_, by wram_simp [hcnt₃], by wram_simp [k₁, hcnt₃], hlenS,
    fun c hc => by wram_simp [hmem₃ c hc], by wram_simp [k₁],
    by wram_simp [hpr n0 (by decide) (by decide) (by decide), g₂],
    by wram_simp [hpr pG (by decide) (by decide) (by decide), g₃],
    by wram_simp [hpr ng (by decide) (by decide) (by decide), g₄],
    by wram_simp [hpr dim (by decide) (by decide) (by decide), g₅]⟩
  exact hcur₃.frame fun j _ => by wram_simp

/-- `SocleStepW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 79 → Fin rr) (hg : g.Injective) (x : Data rr) {D : ℕ}
    {Wb : List (Fin D → ZMod 3)} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PC PG F : ℕ}
    (hpC : x.regs (g pC) = PC) (hn0 : x.regs (g n0) = Wb.length) (hpG : x.regs (g pG) = PG)
    (hng : x.regs (g ng) = gens.length) (hdim : x.regs (g dim) = D) (hF : PC + Wb.length = F)
    (hW : VecNumsAt x.mem PC Wb) (hWb : IsBas Wb) (hG : Mat3ListAt x.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ F) (hngF : gens.length ≤ F)
    (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D Wb.length gens.length) ∧
      VecNumsAt y.mem PC (Algorithm.Socle.socleStep gens Wb) ∧
      y.regs (g cnt) = (Algorithm.Socle.socleStep gens Wb).length ∧
      y.regs (g fr) = PC + (Algorithm.Socle.socleStep gens Wb).length ∧
      (Algorithm.Socle.socleStep gens Wb).length ≤ D ∧ (∀ c < F, y.mem c = x.mem c) ∧
      y.regs (g pC) = PC ∧ y.regs (g n0) = Wb.length ∧ y.regs (g pG) = PG ∧
      y.regs (g ng) = gens.length ∧ y.regs (g dim) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpC hn0 hpG hng hdim hF hW hWb hG hGF hngF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end SocleStepW

/-- `SocleStepW.time` is monotone in the length of `Wb`. -/
theorem SocleStepW.time_mono {D NW NW' NG : ℕ} (h : NW ≤ NW') :
    SocleStepW.time D NW NG ≤ SocleStepW.time D NW' NG := by
  have hs := SocleSimpleW.time_mono (D := D) (NG := NG) h
  unfold SocleStepW.time SocleStepW.tTime SocleStepW.simpTime
  have := Nat.mul_le_mul_left (3 ^ D) (show
    SocleSimpleW.time D NW NG + 7 + SocleStepW.extTime D + 2 + 2 ≤
      SocleSimpleW.time D NW' NG + 7 + SocleStepW.extTime D + 2 + 2 by omega)
  omega

/-- **The socle chain stored once**: the cells `p + i` (`i ≤ d`) hold the dimensions
`n_i = levelDim gens i`, and the word array of the adapted basis starts at `p + d + 1`. Every basis
`socleChain gens i` of `W_i` is the prefix of length `n_i` of that array
(`ChainAt.socleChain`). -/
def ChainAt {d : ℕ} (m : ℕ → ℕ) (p : ℕ) (gens : List (Matrix (Fin d) (Fin d) (ZMod 3))) :
    Prop :=
  (∀ i ≤ d, m (p + i) = Algorithm.Socle.levelDim gens i) ∧
    VecNumsAt m (p + d + 1) (Algorithm.Socle.adaptedBasis gens)

/-- Each basis of the chain is represented by the prefix of the stored adapted basis. -/
theorem ChainAt.socleChain {d : ℕ} {m : ℕ → ℕ} {p : ℕ}
    {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))} (h : ChainAt m p gens) (i : ℕ) :
    VecNumsAt m (p + d + 1) (Algorithm.Socle.socleChain gens i) := by
  rw [Algorithm.Socle.socleChain_eq_take]
  exact h.2.of_prefix (List.take_prefix _ _)

/-- A stored chain depends only on its cells. -/
theorem ChainAt.frame {d : ℕ} {m m' : ℕ → ℕ} {p : ℕ}
    {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))} (h : ChainAt m p gens)
    (hm : ∀ e < d + 1 + d, m' (p + e) = m (p + e)) : ChainAt m' p gens := by
  refine ⟨fun i hi => by rw [hm i (by omega), h.1 i hi], h.2.frame fun k hk => ?_⟩
  have hk' : k < d := by rwa [Algorithm.Socle.length_adaptedBasis] at hk
  rw [show p + d + 1 + k = p + (d + 1 + k) by omega, hm _ (by omega)]

/-! ### `SocleChainW`: the socle filtration -/

namespace SocleChainW

/-- Bank register `pC` of `SocleStepW`. -/
abbrev tpC : Fin 90 := 67
/-- Bank register `n0` of `SocleStepW`. -/
abbrev tn0 : Fin 90 := 68
/-- Bank register `pG` of `SocleStepW`. -/
abbrev tpG : Fin 90 := 69
/-- Bank register `ng` of `SocleStepW`. -/
abbrev tng : Fin 90 := 70
/-- Bank register `dim` of `SocleStepW`. -/
abbrev tdim : Fin 90 := 71
/-- Bank register `cnt` of `SocleStepW`. -/
abbrev tcnt : Fin 90 := 73
/-- The address of the generators (preserved). -/
abbrev pG : Fin 90 := 79
/-- The number of generators (preserved). -/
abbrev ng : Fin 90 := 80
/-- The dimension (preserved). -/
abbrev dim : Fin 90 := 81
/-- The frontier. -/
abbrev fr : Fin 90 := 82
/-- The result: the address of the stored chain (the initial frontier). -/
abbrev res : Fin 90 := 83
/-- The address of the chain array, `res + D + 1`. -/
abbrev pC : Fin 90 := 84
/-- The current length of the chain array. -/
abbrev cnt : Fin 90 := 85
/-- The step counter. -/
abbrev i : Fin 90 := 86
/-- Constant one. -/
abbrev one : Fin 90 := 87
/-- Address scratch. -/
abbrev addr : Fin 90 := 88
/-- Constant zero. -/
abbrev zero : Fin 90 := 89

/-- One socle step on the chain array. -/
def stepStep : Code .standard 90 := ram[
  tpC ← pC; tn0 ← cnt; tpG ← pG; tng ← ng; tdim ← dim;
  ⟪SocleStepW.program.rename (natBank (by norm_num))⟫; cnt ← tcnt ]

/-- One step, and its dimension `n_{i+1}`. -/
def iBody : Code .standard 90 := ram[
  ⟪stepStep⟫; addr ← res + i; addr ← addr + one; *addr ← cnt; i ← i + one ]

/-- `D` steps. -/
def iLoop : Code .standard 90 := .loop (.lt i dim) iBody

/-- The socle chain at the frontier: `n_0 = 0`, `D` socle steps, `n_1, …, n_D`. -/
def program : Code .standard 90 := ram[
  one ← #1; zero ← #0; res ← fr; pC ← res + dim; pC ← pC + one; *res ← zero; cnt ← #0; i ← #0;
  ⟪iLoop⟫; fr ← pC + cnt ]

/-- The instruction bound of `stepStep`. -/
def stepTime (D NG : ℕ) : ℕ := SocleStepW.time D D NG + 6

/-- The instruction bound of the program, for dimension `D` and `NG` generators. -/
def time (D NG : ℕ) : ℕ := D * (stepTime D NG + 6) + 11

/-- The cells used at the frontier: `D + 1` dimensions, the `D` vectors of the adapted basis,
the scratch of `SocleStepW`, and the slack `3^D + 8`. -/
def alloc (D : ℕ) : ℕ := 5 * D + 3 ^ D + 9

theorem stepStep_exec {w : ℕ} (y : Data 90) {D : ℕ} {Wb : List (Fin D → ZMod 3)}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PC PG : ℕ}
    (hpC : y.regs pC = PC) (hcnt : y.regs cnt = Wb.length) (hpG : y.regs pG = PG)
    (hng : y.regs ng = gens.length) (hdim : y.regs dim = D) (hW : VecNumsAt y.mem PC Wb)
    (hWb : IsBas Wb) (hG : Mat3ListAt y.mem PG gens)
    (hGF : PG + gens.length * (D * D) ≤ PC + Wb.length) (hngF : gens.length ≤ PC + Wb.length)
    (hfit : Fits w (PC + Wb.length + SocleStepW.alloc D)) :
    ∃ z, ExecWithin w stepStep y z (stepTime D gens.length) ∧
      VecNumsAt z.mem PC (Algorithm.Socle.socleStep gens Wb) ∧
      z.regs cnt = (Algorithm.Socle.socleStep gens Wb).length ∧
      (Algorithm.Socle.socleStep gens Wb).length ≤ D ∧
      (∀ c < PC + Wb.length, z.mem c = y.mem c) ∧
      ∀ q : Fin 90, 79 ≤ q.val → q ≠ cnt → z.regs q = y.regs q := by
  unfold stepStep stepTime
  wram_exec [hpC, hcnt, hpG, hng, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs tpC = PC := by subst hy₁; wram_simp [hpC]
  have a₂ : y₁.regs tn0 = Wb.length := by subst hy₁; wram_simp [hcnt]
  have a₃ : y₁.regs tpG = PG := by subst hy₁; wram_simp [hpG]
  have a₄ : y₁.regs tng = gens.length := by subst hy₁; wram_simp [hng]
  have a₅ : y₁.regs tdim = D := by subst hy₁; wram_simp [hdim]
  have a₆ : y₁.mem = y.mem := by subst hy₁; rfl
  have hW₁ : VecNumsAt y₁.mem PC Wb := by rw [a₆]; exact hW
  have hG₁ : Mat3ListAt y₁.mem PG gens := by rw [a₆]; exact hG
  wram_call (SocleStepW.exec (y₁.comap (natBank (k := 79) (n := 90) (by norm_num))) (Wb := Wb)
      (gens := gens) (PC := PC) (PG := PG) (F := PC + Wb.length) a₁ a₂ a₃ a₄ a₅ rfl hW₁ hWb hG₁
      hGF hngF hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hv₂, hc₂, -, hl₂, hm₂, -, -, -, -, -⟩, hout₂⟩
  have hc₂' : y₂.regs tcnt = (Algorithm.Socle.socleStep gens Wb).length := hc₂
  have htm := SocleStepW.time_mono (D := D) (NG := gens.length) hWb.length_le
  wram_exec [hc₂']
  refine ⟨?_, by wram_simp, hl₂, fun c hc => ?_, fun q hq hqc => ?_⟩
  · exact hv₂.frame fun j _ => by wram_simp
  · wram_simp
    rw [hm₂ c hc, a₆]
  · rw [Data.set_regs_of_ne hqc, hout₂ q (natBank_ne _ hq)]
    subst hy₁
    have hne : ∀ p : Fin 90, p.val < 79 → q ≠ p := fun p hp h => by rw [h] at hq; omega
    rw [Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
      Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
      Data.set_regs_of_ne (hne _ (by decide))]

open Algorithm.Socle in
/-- The invariant of `iLoop` after `c` steps. -/
private def IInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (PG F : ℕ) (c : ℕ) (y : Data 90) : Prop :=
  y.regs pG = PG ∧ y.regs ng = gens.length ∧ y.regs dim = D ∧ y.regs res = F ∧
    y.regs pC = F + D + 1 ∧ y.regs one = 1 ∧ (∀ q < F, y.mem q = m₀ q) ∧
    (∀ j ≤ c, y.mem (F + j) = levelDim gens j) ∧
    VecNumsAt y.mem (F + D + 1) (socleChain gens c) ∧ y.regs cnt = (socleChain gens c).length

open Algorithm.Socle in
private theorem i_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PG F : ℕ} (hG : Mat3ListAt m₀ PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hfit : Fits w (F + alloc D))
    (y : Data 90) (hy : IInv m₀ gens PG F (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w iBody y z (stepTime D gens.length + 4) ∧ IInv m₀ gens PG F (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hpG, hng, hdim, hres, hpC, h1, hmem, hdims, hcur, hcnt⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs i = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hdims hcur hcnt
  have h3D : 0 < 3 ^ D := by positivity
  have hbas := isBas_socleChain gens c
  have hlen := hbas.length_le
  have hG' : Mat3ListAt y.mem PG gens := hG.frame fun e he => hmem _ (by omega)
  unfold iBody
  wram_exec
  wram_call (stepStep_exec y (Wb := socleChain gens c) (gens := gens) (PC := F + D + 1) (PG := PG)
    hpC hcnt hpG hng hdim hcur hbas hG' (by omega) (by omega)
    (by unfold alloc at hfit; unfold SocleStepW.alloc; exact hfit.of_le (by omega)))
    with y₁ ⟨hv₁, hc₁, hl₁, hm₁, hk₁⟩
  have e₁ : y₁.regs res = F := by rw [hk₁ res (by decide) (by decide), hres]
  have e₂ : y₁.regs i = c := by rw [hk₁ i (by decide) (by decide), hc]
  have e₃ : y₁.regs one = 1 := by rw [hk₁ one (by decide) (by decide), h1]
  have f₁ : Fits w (F + c) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (F + c + 1) := hfit.of_le (by unfold alloc; omega)
  have f₃ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  have hstep : socleStep gens (socleChain gens c) = socleChain gens (c + 1) := rfl
  wram_exec [e₁, e₂, e₃, hc₁]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [hk₁ pG (by decide) (by decide), hpG],
    by wram_simp [hk₁ ng (by decide) (by decide), hng],
    by wram_simp [hk₁ dim (by decide) (by decide), hdim], by wram_simp [e₁],
    by wram_simp [hk₁ pC (by decide) (by decide), hpC], by wram_simp [e₃], fun q hq => ?_,
    fun j hj => ?_, ?_, ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hm₁ q (by omega), hmem q hq]
  · simp only [Data.write_mem, Data.set_mem]
    rcases Nat.lt_or_ge j (c + 1) with hj' | hj'
    · rw [Function.update_of_ne (by omega), hm₁ _ (by omega), hdims j (by omega)]
    · have hjc : j = c + 1 := by omega
      subst hjc
      rw [show F + (c + 1) = F + c + 1 by omega, Function.update_self, hstep]
      rfl
  · rw [← hstep]
    refine hv₁.frame fun k hk => ?_
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega)]
  · wram_simp [hc₁]
    rw [hstep]

open Algorithm.Socle in
/-- **The socle chain** (refines `socleChain`, `adaptedBasis` and `levelDim`, Lemma 9). With the
matrices of `gens` at `PG` below the frontier `F`, `D` in `dim`, and `F + 5D + 3^D + 9` fitting a
word, `program` stores the chain once at `F` (`ChainAt`: the dimensions `n_i = |socleChain gens i|`
for `i ≤ D`, then the word array of `adaptedBasis gens = socleChain gens D`), by `D` socle steps on
one array, leaves `F` in `res` and the end of the stored chain in `fr`. Memory below `F` and the
input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 90) {D : ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PG F : ℕ} (hpG : x.regs pG = PG) (hng : x.regs ng = gens.length) (hdim : x.regs dim = D)
    (hfr : x.regs fr = F) (hG : Mat3ListAt x.mem PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w program x y (time D gens.length) ∧ y.regs res = F ∧
      ChainAt y.mem F gens ∧ y.regs fr = F + D + 1 + D ∧ (∀ c < F, y.mem c = x.mem c) ∧
      y.regs pG = PG ∧ y.regs ng = gens.length ∧ y.regs dim = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₁ : Fits w (F + D) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (F + D + 1) := hfit.of_le (by unfold alloc; omega)
  have f₃ : Fits w (F + D + 1 + D) := hfit.of_le (by unfold alloc; omega)
  have f₀ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  unfold program time
  wram_exec [hfr, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI : IInv x.mem gens PG F (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    refine ⟨by wram_simp [hpG], by wram_simp [hng], by wram_simp [hdim], by wram_simp [hfr],
      by wram_simp [hfr, hdim], by wram_simp, fun q hq => ?_, fun j hj => ?_, ?_, ?_⟩
    · wram_simp [hfr]
    · have hj0 : j = 0 := by omega
      subst hj0
      wram_simp [hfr]
      rfl
    · intro k hk
      exact absurd hk (by simp [socleChain])
    · wram_simp
      rfl
  obtain ⟨y₂, hy₂, ⟨b₁, b₂, b₃, b₄, b₅, -, b₇, b₈, b₉, b₁₀⟩, -⟩ := ExecWithin.loop_count
    (index := i) (limit := dim) (body := iBody) (IInv x.mem gens PG F) (fun y hy => hy.2.2.1)
    (i_step hG hGF hngF hfit) (by omega) hI
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  have hlen : (socleChain gens D).length = D := length_adaptedBasis
  wram_exec [b₅, b₁₀]
  refine ⟨?_, by wram_simp [b₄], ⟨fun j hj => by wram_simp [b₈ j hj], ?_⟩, by wram_simp [b₅, b₁₀, hlen],
    fun c hc => by wram_simp [b₇ c hc], by wram_simp [b₁], by wram_simp [b₂], by wram_simp [b₃]⟩
  · have hT : D * (SocleChainW.stepTime D gens.length + 4 + 2) =
        D * (SocleChainW.stepTime D gens.length + 6) := by ring
    omega
  · exact b₉.frame fun k _ => by wram_simp

/-- `SocleChainW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 90 → Fin rr) (hg : g.Injective) (x : Data rr) {D : ℕ}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PG F : ℕ} (hpG : x.regs (g pG) = PG)
    (hng : x.regs (g ng) = gens.length) (hdim : x.regs (g dim) = D) (hfr : x.regs (g fr) = F)
    (hG : Mat3ListAt x.mem PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D gens.length) ∧ y.regs (g res) = F ∧
      ChainAt y.mem F gens ∧ y.regs (g fr) = F + D + 1 + D ∧ (∀ c < F, y.mem c = x.mem c) ∧
      y.regs (g pG) = PG ∧ y.regs (g ng) = gens.length ∧ y.regs (g dim) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpG hng hdim hfr hG hGF hngF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end SocleChainW

/-- **The unit-vector test of `SocleBasisInvW`**: on the word array of the adapted basis, the
digit sums of `SocleCombW` for the target `3^j` (the number of `e_j`) all agree exactly when
`basisMat gens *ᵥ vecOf t = e_j`. -/
theorem socle_basisMat_mulVec_eq_single_iff {d : ℕ} {gens : List (Matrix (Fin d) (Fin d) (ZMod 3))}
    {m : ℕ → ℕ} {PB : ℕ} (hB : VecNumsAt m PB (Algorithm.Socle.adaptedBasis gens)) {t : ℕ}
    (ht : t < 3 ^ d) (j : Fin d) :
    Algorithm.Socle.basisMat gens *ᵥ vecOf t ht = Pi.single j 1 ↔
      ∀ i < d, SocleCombW.digitSum m PB t i d = 3 ^ (j : ℕ) / 3 ^ i % 3 := by
  have hlen : (Algorithm.Socle.adaptedBasis gens).length = d := Algorithm.Socle.length_adaptedBasis
  have key : ∀ i : Fin d, ((Algorithm.Socle.basisMat gens *ᵥ vecOf t ht) i).val =
      SocleCombW.digitSum m PB t i d := by
    intro i
    have h := SocleCombW.digitSum_eq hB t i
    rw [hlen] at h
    rw [val_basisMat_mulVec, vecNum_vecOf, h]
  have hs : ∀ i : Fin d, ((Pi.single j 1 : Fin d → ZMod 3) i).val =
      3 ^ (j : ℕ) / 3 ^ (i : ℕ) % 3 := by
    intro i
    rw [val_apply_eq_digit, vecNum_single]
  constructor
  · intro h i hi
    rw [← key ⟨i, hi⟩, h, hs ⟨i, hi⟩]
  · intro h
    funext i
    exact ZMod.val_injective _ (by rw [key i, hs i, h i i.2])

/-- Row-major cells of different columns are different. -/
theorem socle_rowcol_ne {D k k' j j' : ℕ} (hj : j < D) (hj' : j' < D) (hne : j ≠ j') :
    k * D + j ≠ k' * D + j' := by
  intro h
  have h1 : (k * D + j) % D = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h2 : (k' * D + j') % D = j' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
  rw [h] at h1
  omega

/-- Row-major cells of different rows are different. -/
theorem socle_rowcol_ne_row {D k k' j : ℕ} (hj : j < D) (hk : k ≠ k') : k * D + j ≠ k' * D + j := by
  intro h
  exact hk (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h))


/-! ### `SocleBasisInvW`: the inverse of the adapted basis -/

namespace SocleBasisInvW

/-- Bank register `pL` of `SocleCombW`. -/
abbrev cpL : Fin 30 := 0
/-- Bank register `n` of `SocleCombW`. -/
abbrev cn : Fin 30 := 1
/-- Bank register `v` of `SocleCombW`. -/
abbrev cv : Fin 30 := 2
/-- Bank register `dd` of `SocleCombW`. -/
abbrev cdd : Fin 30 := 3
/-- Bank register `t` of `SocleCombW`. -/
abbrev ct : Fin 30 := 4
/-- Bank register `ok` of `SocleCombW`. -/
abbrev cok : Fin 30 := 5
/-- The address of the adapted basis (preserved). -/
abbrev pB : Fin 30 := 15
/-- The dimension (preserved). -/
abbrev dim : Fin 30 := 16
/-- The frontier. -/
abbrev fr : Fin 30 := 17
/-- The result: the address of the matrix (the initial frontier). -/
abbrev res : Fin 30 := 18
/-- The column. -/
abbrev j : Fin 30 := 19
/-- The number of the candidate column. -/
abbrev t : Fin 30 := 20
/-- The row. -/
abbrev k : Fin 30 := 21
/-- `3^j`, the number of `e_j`. -/
abbrev pwj : Fin 30 := 22
/-- `3^k`. -/
abbrev pwk : Fin 30 := 23
/-- `3^D`. -/
abbrev p3 : Fin 30 := 24
/-- Scratch. -/
abbrev a : Fin 30 := 25
/-- Address scratch. -/
abbrev addr : Fin 30 := 26
/-- Constant one. -/
abbrev one : Fin 30 := 27
/-- Constant three. -/
abbrev three : Fin 30 := 28
/-- Counter for `3^D`. -/
abbrev i : Fin 30 := 29

/-- Write digit `k` of `t` at the cell `(k, j)` of the result. -/
def wBody : Code .standard 30 := ram[
  a ← t / pwk; a ← a % three; addr ← k * dim; addr ← addr + j; addr ← addr + res; *addr ← a;
  pwk ← pwk * three; k ← k + one ]

/-- Write the vector with number `t` as column `j`. -/
def wLoop : Code .standard 30 := .loop (.lt k dim) wBody

/-- If `basisMat *ᵥ vecOf t = e_j`, write `vecOf t` as column `j`. -/
def tBody : Code .standard 30 := ram[
  cpL ← pB; cn ← dim; cv ← pwj; cdd ← dim; ct ← t;
  ⟪SocleCombW.program.rename (natBank (by norm_num))⟫;
  if cok = one then [ pwk ← #1; k ← #0; ⟪wLoop⟫ ] else [ k ← k ]; t ← t + one ]

/-- Search all `3^D` candidates for column `j`. -/
def tLoop : Code .standard 30 := .loop (.lt t p3) tBody

/-- Column `j`. -/
def jBody : Code .standard 30 := ram[ t ← #0; ⟪tLoop⟫; pwj ← pwj * three; j ← j + one ]

/-- All columns. -/
def jLoop : Code .standard 30 := .loop (.lt j dim) jBody

/-- `p3 ← 3 p3`. -/
def powBody : Code .standard 30 := ram[ p3 ← p3 * three; i ← i + one ]

/-- `3^D`. -/
def powLoop : Code .standard 30 := .loop (.lt i dim) powBody

/-- `basisInv gens` at the frontier, column by column. -/
def program : Code .standard 30 := ram[
  one ← #1; three ← #3; res ← fr; p3 ← #1; i ← #0; ⟪powLoop⟫; pwj ← #1; j ← #0; ⟪jLoop⟫;
  addr ← dim * dim; fr ← res + addr ]

/-- The instruction bound of `tBody`. -/
def tTime (D : ℕ) : ℕ := SocleCombW.time D D + 10 * D + 11

/-- The instruction bound of the program. -/
def time (D : ℕ) : ℕ := D * (3 ^ D * (tTime D + 2) + 7) + 4 * D + 13

/-- The cells written at the frontier: the `D²` entries, with the slack `3^D + 8`. -/
def alloc (D : ℕ) : ℕ := D * D + 3 ^ D + 8

/-- The invariant of `wLoop`. -/
private def WInv (m : ℕ → ℕ) (R D J T : ℕ) (c : ℕ) (y : Data 30) : Prop :=
  y.regs t = T ∧ y.regs dim = D ∧ y.regs j = J ∧ y.regs res = R ∧ y.regs three = 3 ∧
    y.regs one = 1 ∧ y.regs pwk = 3 ^ c ∧
    (∀ k' < c, y.mem (R + k' * D + J) = T / 3 ^ k' % 3) ∧
    ∀ q, (∀ k' < c, q ≠ R + k' * D + J) → y.mem q = m q

private theorem w_step {w : ℕ} {m : ℕ → ℕ} {R D J T F : ℕ} (hJ : J < D) (hT : T < 3 ^ D)
    (hRF : R + D * D ≤ F + D * D) (hfit : Fits w (F + alloc D)) (y : Data 30)
    (hy : WInv m R D J T (y.regs k) y) (hlt : y.regs k < D) :
    ∃ z, ExecWithin w wBody y z 8 ∧ WInv m R D J T (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨ht, hd, hj, hres, h3, h1, hpwk, hdone, hrest⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
  rw [hc] at hlt hpwk hdone hrest ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have hcD : (c + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
  have hcD' : (c + 1) * D = c * D + D := Nat.succ_mul _ _
  have hpow : 3 ^ c * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (T / 3 ^ c) := hfit.of_le (by
    unfold alloc; have := Nat.div_le_self T (3 ^ c); omega)
  have f₂ : Fits w (c * D) := hfit.of_le (by unfold alloc; omega)
  have f₃ : Fits w (c * D + J) := hfit.of_le (by unfold alloc; omega)
  have f₄ : Fits w (c * D + J + R) := hfit.of_le (by unfold alloc; omega)
  have f₅ : Fits w (3 ^ c * 3) := hfit.of_le (by unfold alloc; omega)
  have f₆ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  have f₇ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  unfold wBody
  wram_exec [ht, hpwk, h3, hc, hd, hj, hres, h1]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [ht], by wram_simp [hd], by wram_simp [hj], by wram_simp [hres],
    by wram_simp [h3], by wram_simp [h1], by wram_simp [hpwk]; rw [pow_succ], fun k' hk' => ?_,
    fun q hq => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
    rcases Nat.lt_or_ge k' c with hk'' | hk''
    · rw [Function.update_of_ne (by
        have := socle_rowcol_ne_row (D := D) (j := J) hJ (show k' ≠ c by omega); omega)]
      exact hdone k' hk''
    · have hkc : k' = c := by omega
      subst hkc
      rw [show R + k' * D + J = k' * D + J + R by omega, Function.update_self]
  · simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by have := hq c (by omega); omega)]
    exact hrest q fun k' hk' => hq k' (by omega)

open Algorithm.Socle in
/-- The invariant of `tLoop` for column `J`. -/
private def TInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (PB R J : ℕ) (hJ : J < D) (c : ℕ) (y : Data 30) : Prop :=
  y.regs pB = PB ∧ y.regs dim = D ∧ y.regs res = R ∧ y.regs j = J ∧ y.regs pwj = 3 ^ J ∧
    y.regs p3 = 3 ^ D ∧ y.regs one = 1 ∧ y.regs three = 3 ∧ (∀ q < R, y.mem q = m₀ q) ∧
    (∀ kk (hk : kk < D) j' (hj' : j' < D), j' < J →
      y.mem (R + kk * D + j') = (basisInv gens ⟨kk, hk⟩ ⟨j', hj'⟩).val) ∧
    ((∃ t' < c, ∃ ht' : t' < 3 ^ D, basisMat gens *ᵥ vecOf t' ht' = Pi.single ⟨J, hJ⟩ 1) →
      ∀ kk (hk : kk < D), y.mem (R + kk * D + J) = (basisInv gens ⟨kk, hk⟩ ⟨J, hJ⟩).val)

open Algorithm.Socle in
private theorem t_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PB R J : ℕ} (hJ : J < D) (hB : VecNumsAt m₀ PB (adaptedBasis gens)) (hBR : PB + D ≤ R)
    (hfit : Fits w (R + alloc D)) (y : Data 30) (hy : TInv m₀ gens PB R J hJ (y.regs t) y)
    (hlt : y.regs t < 3 ^ D) :
    ∃ z, ExecWithin w tBody y z (tTime D) ∧ TInv m₀ gens PB R J hJ (y.regs t + 1) z ∧
      z.regs t = y.regs t + 1 := by
  obtain ⟨hpB, hdim, hres, hj, hpwj, hp3, h1, h3, hmem, hcols, hcol⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs t = c := ⟨_, rfl⟩
  rw [hc] at hlt ⊢
  rw [hc] at hcol
  have h3D : 0 < 3 ^ D := by positivity
  have hlenB : (adaptedBasis gens).length = D := length_adaptedBasis
  have hB' : VecNumsAt y.mem PB (adaptedBasis gens) :=
    hB.frame fun e he => hmem _ (by rw [hlenB] at he; omega)
  have hJ3 : 3 ^ J < 3 ^ D := Nat.pow_lt_pow_right (by norm_num) hJ
  have f₁ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  unfold tBody tTime
  wram_exec [hpB, hdim, hpwj, hc]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs cpL = PB := by subst hy₁; wram_simp [hpB]
  have a₂ : y₁.regs cn = D := by subst hy₁; wram_simp [hdim]
  have a₃ : y₁.regs cv = 3 ^ J := by subst hy₁; wram_simp [hpwj]
  have a₄ : y₁.regs cdd = D := by subst hy₁; wram_simp [hdim]
  have a₅ : y₁.regs ct = c := by subst hy₁; wram_simp [hc]
  have a₆ : y₁.mem = y.mem := by subst hy₁; rfl
  have hm₁ : ∀ e < D, y₁.mem (PB + e) < 3 ^ D := fun e he => by
    rw [a₆]; exact hB'.lt (by rw [hlenB]; exact he)
  wram_call (SocleCombW.exec (y₁.comap (natBank (k := 15) (n := 30) (by norm_num))) (D := D)
      (N := D) (T := c) (V := 3 ^ J) (PL := PB) (F := R) a₁ a₂ a₃ a₄ a₅ le_rfl hlt hJ3 hm₁ hBR
      (by unfold alloc at hfit; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hok₂, hm₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 30, 15 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have hok' : y₂.regs cok = if ∀ j' < D, SocleCombW.digitSum y.mem PB c j' D = 3 ^ J / 3 ^ j' % 3
      then 1 else 0 := by rw [← a₆]; exact hok₂
  have hm₂' : y₂.mem = y.mem := by rw [hm₂, a₆]
  have e : ∀ q : Fin 30, 15 ≤ q.val → ∀ V, y.regs q = V → y₂.regs q = V := by
    intro q hq V hV
    rw [k₂ q hq]; subst hy₁
    have hne : ∀ p : Fin 30, p.val < 15 → q ≠ p := fun p hp h => by rw [h] at hq; omega
    rw [Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
      Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
      Data.set_regs_of_ne (hne _ (by decide)), hV]
  have g₁ := e one (by decide) _ h1
  have g₂ := e t (by decide) _ hc
  have g₃ := e dim (by decide) _ hdim
  have g₄ := e j (by decide) _ hj
  have g₅ := e res (by decide) _ hres
  have g₆ := e three (by decide) _ h3
  have hiff := socle_basisMat_mulVec_eq_single_iff hB' hlt ⟨J, hJ⟩
  have hwT : 2 ≤ D * (8 + 2) + 2 := by omega
  by_cases hmatch : basisMat gens *ᵥ vecOf c hlt = Pi.single ⟨J, hJ⟩ 1
  · rw [ite_eq_left (hiff.1 hmatch)] at hok'
    wram_exec [hok', g₁]
    refine WP.name fun y₃ hy₃ => ?_
    have hy₃k : y₃.regs k = 0 := by subst hy₃; wram_simp
    have hW : WInv y₂.mem R D J c (y₃.regs k) y₃ := by
      rw [hy₃k]
      subst hy₃
      exact ⟨by wram_simp [g₂], by wram_simp [g₃], by wram_simp [g₄], by wram_simp [g₅],
        by wram_simp [g₆], by wram_simp [g₁], by wram_simp; simp,
        fun k' hk' => absurd hk' (Nat.not_lt_zero _), fun q _ => by wram_simp⟩
    obtain ⟨y₄, hy₄, ⟨-, -, -, -, -, -, -, hdone, hrest⟩, -⟩ := ExecWithin.loop_count
      (index := k) (limit := dim) (body := wBody) (WInv y₂.mem R D J c) (fun y hy => hy.2.1)
      (w_step (F := R) hJ hlt (by omega) hfit) (by omega) hW
    have r₁ : y₄.regs t = c := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [g₂]
    have r₂ : y₄.regs one = 1 := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [g₁]
    have r₃ : y₄.regs pB = PB := by
      rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [e pB (by decide) _ hpB]
    have r₄ : y₄.regs dim = D := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [g₃]
    have r₅ : y₄.regs res = R := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [g₅]
    have r₆ : y₄.regs j = J := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [g₄]
    have r₇ : y₄.regs pwj = 3 ^ J := by
      rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [e pwj (by decide) _ hpwj]
    have r₈ : y₄.regs p3 = 3 ^ D := by
      rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [e p3 (by decide) _ hp3]
    have r₉ : y₄.regs three = 3 := by rw [hy₄.regs_eq (by decide)]; subst hy₃; wram_simp [g₆]
    have hm₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    rw [hy₃k, Nat.sub_zero] at hy₄
    subst hy₃
    refine WP.of_execWithin hy₄ ?_
    wram_exec [r₁, r₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [r₃], by wram_simp [r₄], by wram_simp [r₅], by wram_simp [r₆],
      by wram_simp [r₇], by wram_simp [r₈], by wram_simp [r₂], by wram_simp [r₉],
      fun q hq => ?_, fun kk hk j' hj' hjJ => ?_, fun _ kk hk => ?_⟩
    · wram_simp
      rw [hrest q (fun k' _ => by omega), hm₂', hmem q hq]
    · wram_simp
      rw [hrest _ (fun k' _ => by
        have := socle_rowcol_ne (k := kk) (k' := k') hj' hJ (by omega); omega), hm₂']
      exact hcols kk hk j' hj' hjJ
    · wram_simp
      rw [hdone kk hk, ← eq_basisInv_of_basisMat_mulVec hmatch ⟨kk, hk⟩, val_vecOf]
  · rw [ite_eq_right (fun h => hmatch (hiff.2 h))] at hok'
    wram_exec [hok', g₁, g₂]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [e pB (by decide) _ hpB], by wram_simp [g₃], by wram_simp [g₅],
      by wram_simp [g₄], by wram_simp [e pwj (by decide) _ hpwj],
      by wram_simp [e p3 (by decide) _ hp3], by wram_simp [g₁], by wram_simp [g₆],
      fun q hq => by wram_simp [hm₂', hmem q hq], fun kk hk j' hj' hjJ => ?_,
      fun ⟨t', ht', ht'', hm'⟩ kk hk => ?_⟩
    · wram_simp [hm₂']
      exact hcols kk hk j' hj' hjJ
    · wram_simp [hm₂']
      rcases Nat.lt_or_ge t' c with h' | h'
      · exact hcol ⟨t', h', ht'', hm'⟩ kk hk
      · have htc : t' = c := by omega
        subst htc
        exact absurd hm' hmatch

open Algorithm.Socle in
/-- The invariant of `jLoop` after `c` columns. -/
private def JInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (PB R : ℕ) (c : ℕ) (y : Data 30) : Prop :=
  y.regs pB = PB ∧ y.regs dim = D ∧ y.regs res = R ∧ y.regs pwj = 3 ^ c ∧ y.regs p3 = 3 ^ D ∧
    y.regs one = 1 ∧ y.regs three = 3 ∧ (∀ q < R, y.mem q = m₀ q) ∧
    (∀ kk (hk : kk < D) j' (hj' : j' < D), j' < c →
      y.mem (R + kk * D + j') = (basisInv gens ⟨kk, hk⟩ ⟨j', hj'⟩).val)

open Algorithm.Socle in
private theorem j_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PB R : ℕ} (hB : VecNumsAt m₀ PB (adaptedBasis gens)) (hBR : PB + D ≤ R)
    (hfit : Fits w (R + alloc D)) (y : Data 30) (hy : JInv m₀ gens PB R (y.regs j) y)
    (hlt : y.regs j < D) :
    ∃ z, ExecWithin w jBody y z (3 ^ D * (tTime D + 2) + 5) ∧ JInv m₀ gens PB R (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hpB, hdim, hres, hpwj, hp3, h1, h3, hmem, hcols⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs j = c := ⟨_, rfl⟩
  rw [hc] at hlt hpwj hcols ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have hpow : 3 ^ c * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (3 ^ c * 3) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  unfold jBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁t : y₁.regs t = 0 := by subst hy₁; wram_simp
  have hT : TInv m₀ gens PB R c hlt (y₁.regs t) y₁ := by
    rw [hy₁t]
    subst hy₁
    refine ⟨by wram_simp [hpB], by wram_simp [hdim], by wram_simp [hres], by wram_simp [hc],
      by wram_simp [hpwj], by wram_simp [hp3], by wram_simp [h1], by wram_simp [h3],
      fun q hq => by wram_simp [hmem q hq], fun kk hk j' hj' hjc => ?_, fun ⟨_, h, _⟩ => ?_⟩
    · wram_simp
      exact hcols kk hk j' hj' hjc
    · exact absurd h (Nat.not_lt_zero _)
  obtain ⟨y₂, hy₂, ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁⟩, -⟩ := ExecWithin.loop_count
    (index := t) (limit := p3) (body := tBody) (TInv m₀ gens PB R c hlt)
    (fun y hy => hy.2.2.2.2.2.1) (t_step hlt hB hBR hfit) (by omega) hT
  obtain ⟨t₀, ht₀, hmt⟩ := exists_basisMat_mulVec_eq gens ⟨c, hlt⟩
  have hcolc := b₁₁ ⟨t₀, ht₀, ht₀, hmt⟩
  rw [hy₁t, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [b₅, b₄, b₈, b₇]
  refine ⟨?_, by wram_simp [b₇]⟩
  refine ⟨by wram_simp [b₁], by wram_simp [b₂], by wram_simp [b₃], by wram_simp [b₅]; rw [pow_succ],
    by wram_simp [b₆], by wram_simp [b₇], by wram_simp [b₈], fun q hq => by wram_simp [b₉ q hq],
    fun kk hk j' hj' hjc => ?_⟩
  wram_simp
  rcases Nat.lt_or_ge j' c with h' | h'
  · exact b₁₀ kk hk j' hj' h'
  · have hjc' : j' = c := by omega
    subst hjc'
    exact hcolc kk hk

/-- The invariant of `powLoop`. -/
private def PInv (D : ℕ) (m : ℕ → ℕ) (c : ℕ) (y : Data 30) : Prop :=
  y.regs dim = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧ y.regs p3 = 3 ^ c

private theorem pow_step {w D F : ℕ} {m : ℕ → ℕ} (hfit : Fits w (F + alloc D))
    (y : Data 30) (hy : PInv D m (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w powBody y z 2 ∧ PInv D m (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hd, h3, h1, hm, hp3⟩ := hy
  have hpow : 3 ^ y.regs i * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have f₁ : Fits w (3 ^ y.regs i * 3) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (y.regs i + 1) := hfit.of_le (by unfold alloc; omega)
  unfold powBody
  wram_exec [hp3, h3, h1]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hd], by wram_simp [h3], by wram_simp [h1], by wram_simp [hm],
    by wram_simp; rw [pow_succ]⟩

open Algorithm.Socle in
/-- **The inverse of the adapted basis** (refines `basisInv`, Lemma 9). With the word array of
`adaptedBasis gens` at `PB` below the frontier `F`, `D` in `dim`, and `F + D² + 3^D + 8` fitting a
word, `program` writes `basisInv gens` at `F` (`Mat3At`, row-major): for every column `j` it searches
the `3^D` vectors for the solution of `basisMat gens *ᵥ c = e_j`, which is unique since the adapted
basis is a basis (`basisInv_eq_inv`). It leaves `F` in `res` and `F + D²` in `fr`. Memory below `F`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 30) {D : ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PB F : ℕ} (hpB : x.regs pB = PB) (hdim : x.regs dim = D) (hfr : x.regs fr = F)
    (hB : VecNumsAt x.mem PB (adaptedBasis gens)) (hBF : PB + D ≤ F)
    (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w program x y (time D) ∧ y.regs res = F ∧ Mat3At y.mem F (basisInv gens) ∧
      y.regs fr = F + D * D ∧ (∀ c < F, y.mem c = x.mem c) ∧ y.regs pB = PB ∧
      y.regs dim = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₀ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  have f₁ : Fits w (D * D) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (F + D * D) := hfit.of_le (by unfold alloc; omega)
  have hT4 : D * (2 + 2) = 4 * D := by ring
  unfold program time
  wram_exec [hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP : PInv D x.mem (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp [hdim], by wram_simp, by wram_simp, by wram_simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨-, a₂, a₃, a₄, a₅⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := dim)
    (body := powBody) (PInv D x.mem) (fun y hy => hy.1) (pow_step hfit) (by omega) hP
  have g₁ : y₂.regs pB = PB := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpB]
  have g₂ : y₂.regs dim = D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdim]
  have g₃ : y₂.regs res = F := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hfr]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃j : y₃.regs j = 0 := by subst hy₃; wram_simp
  have hJ : JInv x.mem gens PB F (y₃.regs j) y₃ := by
    rw [hy₃j]
    subst hy₃
    exact ⟨by wram_simp [g₁], by wram_simp [g₂], by wram_simp [g₃], by wram_simp; simp,
      by wram_simp [a₅], by wram_simp [a₃], by wram_simp [a₂], fun q _ => by wram_simp [a₄],
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y₄, hy₄, ⟨b₁, b₂, b₃, -, -, -, -, b₈, b₉⟩, -⟩ := ExecWithin.loop_count (index := j)
    (limit := dim) (body := jBody) (JInv x.mem gens PB F) (fun y hy => hy.2.1)
    (j_step hB hBF hfit) (by omega) hJ
  rw [hy₃j, Nat.sub_zero] at hy₄
  subst hy₃
  refine WP.of_execWithin hy₄ ?_
  wram_exec [b₂, b₃]
  have hT7 : D * (3 ^ D * (tTime D + 2) + 5 + 2) = D * (3 ^ D * (tTime D + 2) + 7) := by ring
  refine ⟨?_, by wram_simp [b₃], fun kk jj => ?_, by wram_simp [b₃, b₂],
    fun c hc => by wram_simp [b₈ c hc], by wram_simp [b₁], by wram_simp [b₂]⟩
  · omega
  · wram_simp
    exact b₉ kk kk.2 jj jj.2 jj.2

/-- `SocleBasisInvW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 30 → Fin rr) (hg : g.Injective) (x : Data rr) {D : ℕ}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PB F : ℕ} (hpB : x.regs (g pB) = PB)
    (hdim : x.regs (g dim) = D) (hfr : x.regs (g fr) = F)
    (hB : VecNumsAt x.mem PB (Algorithm.Socle.adaptedBasis gens)) (hBF : PB + D ≤ F)
    (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D) ∧ y.regs (g res) = F ∧
      Mat3At y.mem F (Algorithm.Socle.basisInv gens) ∧ y.regs (g fr) = F + D * D ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs (g pB) = PB ∧ y.regs (g dim) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpB hdim hfr hB hBF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end SocleBasisInvW



/-! ### `SocleGradedW`: the graded action -/

namespace SocleGradedW

/-- Bank register `pg` of `SocleMatVecW`. -/
abbrev mpg : Fin 37 := 0
/-- Bank register `v` of `SocleMatVecW`. -/
abbrev mv : Fin 37 := 1
/-- Bank register `dd` of `SocleMatVecW`. -/
abbrev mdd : Fin 37 := 2
/-- Bank register `res` of `SocleMatVecW`. -/
abbrev mres : Fin 37 := 3
/-- The address of the stored chain (`ChainAt`; preserved). -/
abbrev pD : Fin 37 := 14
/-- The address of `basisInv gens` (preserved). -/
abbrev pI : Fin 37 := 15
/-- The address of the matrix `g` (preserved). -/
abbrev pg : Fin 37 := 16
/-- The dimension (preserved). -/
abbrev dim : Fin 37 := 17
/-- The frontier. -/
abbrev fr : Fin 37 := 18
/-- The result: the address of the graded matrix (the initial frontier). -/
abbrev res : Fin 37 := 19
/-- The address of the block indices (scratch after the result). -/
abbrev blk : Fin 37 := 20
/-- The address of the adapted basis, `pD + D + 1`. -/
abbrev pB : Fin 37 := 21
/-- Row index. -/
abbrev k : Fin 37 := 22
/-- Counter in the block computation. -/
abbrev i : Fin 37 := 23
/-- Column index. -/
abbrev l : Fin 37 := 24
/-- The block count. -/
abbrev cnt : Fin 37 := 25
/-- Scratch. -/
abbrev x : Fin 37 := 26
/-- The number of the current column vector. -/
abbrev u : Fin 37 := 27
/-- The block of column `l`. -/
abbrev bl : Fin 37 := 28
/-- The block of row `k`. -/
abbrev bk : Fin 37 := 29
/-- The entry. -/
abbrev e : Fin 37 := 30
/-- `3^k`. -/
abbrev pwk : Fin 37 := 31
/-- Address scratch. -/
abbrev addr : Fin 37 := 32
/-- Constant one. -/
abbrev one : Fin 37 := 33
/-- Constant three. -/
abbrev three : Fin 37 := 34
/-- Constant zero. -/
abbrev zero : Fin 37 := 35
/-- The matrix for `mvStep`. -/
abbrev pm : Fin 37 := 36

/-- Count `n_{i+1} ≤ k`. -/
def cBody : Code .standard 37 := ram[
  addr ← pD + i; addr ← addr + one; x ← *addr; if k < x then [ x ← x ] else [ cnt ← cnt + one ];
  i ← i + one ]

/-- The block of row `k`. -/
def cLoop : Code .standard 37 := .loop (.lt i dim) cBody

/-- Store the block of row `k`. -/
def bBody : Code .standard 37 := ram[
  cnt ← #0; i ← #0; ⟪cLoop⟫; addr ← blk + k; *addr ← cnt; k ← k + one ]

/-- All blocks. -/
def bLoop : Code .standard 37 := .loop (.lt k dim) bBody

/-- `u ←` the number of `A u`, for the matrix `A` at `pm`. -/
def mvStep : Code .standard 37 := ram[
  mpg ← pm; mv ← u; mdd ← dim; ⟪SocleMatVecW.program.rename (natBank (by norm_num))⟫; u ← mres ]

/-- The entry `(k, l)`: digit `k` of `u` within the block of `l`, else `0`. -/
def eBody : Code .standard 37 := ram[
  addr ← blk + k; bk ← *addr; e ← u / pwk; e ← e % three;
  if bk = bl then [ e ← e ] else [ e ← zero ]; addr ← k * dim; addr ← addr + l;
  addr ← addr + res; *addr ← e; pwk ← pwk * three; k ← k + one ]

/-- Column `l`. -/
def eLoop : Code .standard 37 := .loop (.lt k dim) eBody

/-- Column `l`: `u = basisInv (g bₗ)`, then its entries. -/
def lBody : Code .standard 37 := ram[
  addr ← pB + l; u ← *addr; pm ← pg; ⟪mvStep⟫; pm ← pI; ⟪mvStep⟫; addr ← blk + l; bl ← *addr;
  pwk ← #1; k ← #0; ⟪eLoop⟫; l ← l + one ]

/-- All columns. -/
def lLoop : Code .standard 37 := .loop (.lt l dim) lBody

/-- `gradedMat gens g` at the frontier. -/
def program : Code .standard 37 := ram[
  one ← #1; three ← #3; zero ← #0; res ← fr; addr ← dim * dim; blk ← res + addr; pB ← pD + dim;
  pB ← pB + one; k ← #0; ⟪bLoop⟫; l ← #0; ⟪lLoop⟫; fr ← blk ]

/-- The instruction bound of `mvStep`. -/
def mvTime (D : ℕ) : ℕ := SocleMatVecW.time D + 4

/-- The instruction bound of the program. -/
def time (D : ℕ) : ℕ := D * (9 * D + 9) + D * (2 * mvTime D + 15 * D + 13) + 15

/-- The cells used at the frontier: the `D²` entries and `D` block indices, with the slack
`3^D + 8`. -/
def alloc (D : ℕ) : ℕ := D * D + D + 3 ^ D + 8

/-- The invariant of `cLoop` for row `K`. -/
private def CInv (m : ℕ → ℕ) (PD K D : ℕ) (c : ℕ) (y : Data 37) : Prop :=
  y.regs pD = PD ∧ y.regs k = K ∧ y.regs one = 1 ∧ y.regs dim = D ∧ y.mem = m ∧
    y.regs cnt = ∑ i' ∈ Finset.range c, if m (PD + i' + 1) ≤ K then 1 else 0

private theorem c_step {w : ℕ} {m : ℕ → ℕ} {PD K D F : ℕ} (hPD : PD + D + 1 ≤ F)
    (hfit : Fits w (F + alloc D)) (y : Data 37) (hy : CInv m PD K D (y.regs i) y)
    (hlt : y.regs i < D) :
    ∃ z, ExecWithin w cBody y z 7 ∧ CInv m PD K D (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hpD, hk, h1, hdim, hm, hcnt⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs i = c := ⟨_, rfl⟩
  rw [hc] at hlt hcnt ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have hS : (∑ i' ∈ Finset.range c, if m (PD + i' + 1) ≤ K then 1 else 0) ≤ c := by
    calc (∑ i' ∈ Finset.range c, if m (PD + i' + 1) ≤ K then 1 else 0)
        ≤ ∑ _i' ∈ Finset.range c, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = c := by simp
  have f₁ : Fits w (PD + c) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (PD + c + 1) := hfit.of_le (by unfold alloc; omega)
  have f₃ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  have f₄ : Fits w ((∑ i' ∈ Finset.range c, if m (PD + i' + 1) ≤ K then 1 else 0) + 1) :=
    hfit.of_le (by unfold alloc; omega)
  unfold cBody
  by_cases hx : K < m (PD + c + 1)
  · wram_exec [hpD, hc, h1, hm, hk, hx]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [hpD], by wram_simp [hk], by wram_simp [h1], by wram_simp [hdim],
      by wram_simp [hm], ?_⟩
    wram_simp [hcnt]
    rw [Finset.sum_range_succ, ite_eq_right (by omega), Nat.add_zero]
  · wram_exec [hpD, hc, h1, hm, hk, hx, hcnt]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [hpD], by wram_simp [hk], by wram_simp [h1], by wram_simp [hdim],
      by wram_simp [hm], ?_⟩
    wram_simp
    rw [Finset.sum_range_succ, ite_eq_left (by omega)]

open Algorithm.Socle in
/-- The invariant of `bLoop` after `c` rows. -/
private def BInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (PD BLK F : ℕ) (c : ℕ) (y : Data 37) : Prop :=
  y.regs pD = PD ∧ y.regs blk = BLK ∧ y.regs dim = D ∧ y.regs one = 1 ∧
    (∀ q < F, y.mem q = m₀ q) ∧
    ∀ k' (hk' : k' < D), k' < c → y.mem (BLK + k') = blockIdx gens ⟨k', hk'⟩

open Algorithm.Socle in
private theorem b_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PD BLK F : ℕ} (hC : ChainAt m₀ PD gens) (hCF : PD + D + 1 + D ≤ F) (hBLK : F ≤ BLK)
    (hBF : BLK + D ≤ F + alloc D) (hfit : Fits w (F + alloc D)) (y : Data 37)
    (hy : BInv m₀ gens PD BLK F (y.regs k) y) (hlt : y.regs k < D) :
    ∃ z, ExecWithin w bBody y z (9 * D + 7) ∧ BInv m₀ gens PD BLK F (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hpD, hblk, hdim, h1, hmem, hdone⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
  rw [hc] at hlt hdone ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have f₁ : Fits w (BLK + c) := hfit.of_le (by omega)
  have f₂ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  unfold bBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP : CInv y₁.mem PD c D (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp [hpD], by wram_simp [hc], by wram_simp [h1], by wram_simp [hdim], rfl,
      by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨-, a₂, a₃, -, a₅, a₆⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := dim)
    (body := cBody) (CInv y₁.mem PD c D) (fun y hy => hy.2.2.2.1)
    (c_step (D := D) (F := F) (by omega) hfit) (by omega) hP
  have g₁ : y₂.regs blk = BLK := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hblk]
  have g₂ : y₂.regs pD = PD := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpD]
  have g₃ : y₂.regs dim = D := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hdim]
  have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hcount : (∑ i' ∈ Finset.range D, if y.mem (PD + i' + 1) ≤ c then 1 else 0) =
      blockIdx gens ⟨c, hlt⟩ := by
    rw [blockIdx_eq_sum]
    refine Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.mem_range] at hi'
    rw [hmem _ (by omega), Nat.add_assoc, hC.1 (i' + 1) (by omega)]
  rw [hy₁i, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [g₁, a₂, a₆, a₃]
  refine ⟨?_, by wram_simp [a₃]⟩
  refine ⟨by wram_simp [g₂], by wram_simp [g₁], by wram_simp [g₃], by wram_simp [a₃],
    fun q hq => ?_, fun k' hk' hkc => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), a₅]
    exact hmem q hq
  · simp only [Data.write_mem, Data.set_mem]
    rcases Nat.lt_or_ge k' c with h' | h'
    · rw [Function.update_of_ne (by omega), a₅]
      exact hdone k' hk' h'
    · have hkc' : k' = c := by omega
      subst hkc'
      rw [Function.update_self]
      exact hcount

theorem mvStep_exec {w : ℕ} (y : Data 37) {D : ℕ} {A : Matrix (Fin D) (Fin D) (ZMod 3)}
    {v : Fin D → ZMod 3} {PM F : ℕ} (hpm : y.regs pm = PM) (hu : y.regs u = vecNum v)
    (hdim : y.regs dim = D) (hA : Mat3At y.mem PM A) (hPM : PM + D * D ≤ F)
    (hfit : Fits w (F + 3 ^ D + 8)) :
    ∃ z, ExecWithin w mvStep y z (mvTime D) ∧ z.regs u = vecNum (A *ᵥ v) ∧ z.mem = y.mem ∧
      ∀ q : Fin 37, 14 ≤ q.val → q ≠ u → z.regs q = y.regs q := by
  unfold mvStep mvTime
  wram_exec [hpm, hu, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs mpg = PM := by subst hy₁; wram_simp [hpm]
  have a₂ : y₁.regs mv = vecNum v := by subst hy₁; wram_simp [hu]
  have a₃ : y₁.regs mdd = D := by subst hy₁; wram_simp [hdim]
  have a₄ : y₁.mem = y.mem := by subst hy₁; rfl
  have hA₁ : Mat3At y₁.mem PM A := by rw [a₄]; exact hA
  wram_call (SocleMatVecW.exec (y₁.comap (natBank (k := 14) (n := 37) (by norm_num))) (A := A)
      (u := v) (PG := PM) (F := F) a₁ a₂ a₃ hA₁ hPM hfit)
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hm₂, -, -, -⟩, hout₂⟩
  have hr₂' : y₂.regs mres = vecNum (A *ᵥ v) := hr₂
  wram_exec [hr₂']
  refine ⟨by wram_simp, by wram_simp [hm₂, a₄], fun q hq hqu => ?_⟩
  rw [Data.set_regs_of_ne hqu, hout₂ q (natBank_ne _ hq)]
  subst hy₁
  have hne : ∀ p : Fin 37, p.val < 14 → q ≠ p := fun p hp h => by rw [h] at hq; omega
  rw [Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
    Data.set_regs_of_ne (hne _ (by decide))]

/-- The invariant of `eLoop` for column `L`. -/
private def EInv (m : ℕ → ℕ) (F D L U BL : ℕ) (c : ℕ) (y : Data 37) : Prop :=
  y.regs res = F ∧ y.regs blk = F + D * D ∧ y.regs dim = D ∧ y.regs l = L ∧ y.regs u = U ∧
    y.regs bl = BL ∧ y.regs one = 1 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧ y.regs pwk = 3 ^ c ∧
    (∀ k' < c, y.mem (F + k' * D + L) = if m (F + D * D + k') = BL then U / 3 ^ k' % 3 else 0) ∧
    ∀ q, (∀ k' < c, q ≠ F + k' * D + L) → y.mem q = m q

private theorem e_step {w : ℕ} {m : ℕ → ℕ} {F D L U BL : ℕ} (hL : L < D) (hU : U < 3 ^ D)
    (hfit : Fits w (F + alloc D)) (y : Data 37) (hy : EInv m F D L U BL (y.regs k) y)
    (hlt : y.regs k < D) :
    ∃ z, ExecWithin w eBody y z 13 ∧ EInv m F D L U BL (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨hres, hblk, hdim, hl, hu, hbl, h1, h3, h0, hpwk, hdone, hrest⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs k = c := ⟨_, rfl⟩
  rw [hc] at hlt hpwk hdone hrest ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have hcD : (c + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
  have hcD' : (c + 1) * D = c * D + D := Nat.succ_mul _ _
  have hpow : 3 ^ c * 3 ≤ 3 ^ D := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD3 : D < 3 ^ D := Nat.lt_pow_self (by norm_num)
  have hread : y.mem (F + D * D + c) = m (F + D * D + c) :=
    hrest _ fun k' hk' => by
      have : (k' + 1) * D ≤ D * D := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
  have f₁ : Fits w (F + D * D + c) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (U / 3 ^ c) := hfit.of_le (by
    unfold alloc; have := Nat.div_le_self U (3 ^ c); omega)
  have f₃ : Fits w (c * D) := hfit.of_le (by unfold alloc; omega)
  have f₄ : Fits w (c * D + L) := hfit.of_le (by unfold alloc; omega)
  have f₅ : Fits w (c * D + L + F) := hfit.of_le (by unfold alloc; omega)
  have f₆ : Fits w (3 ^ c * 3) := hfit.of_le (by unfold alloc; omega)
  have f₇ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  have f₈ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  have hcell : ∀ k' < c + 1, k' ≠ c → F + k' * D + L ≠ c * D + L + F := fun k' _ hk' => by
    have := socle_rowcol_ne_row (D := D) (j := L) hL hk'
    omega
  unfold eBody
  by_cases hb : m (F + D * D + c) = BL
  · wram_exec [hblk, hc, hread, hu, hpwk, h3, hb, hbl, hdim, hl, hres, h1]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [hres], by wram_simp [hblk], by wram_simp [hdim], by wram_simp [hl],
      by wram_simp [hu], by wram_simp [hbl], by wram_simp [h1], by wram_simp [h3],
      by wram_simp [h0], by wram_simp [hpwk]; rw [pow_succ], fun k' hk' => ?_, fun q hq => ?_⟩
    · simp only [Data.write_mem, Data.set_mem]
      rcases Nat.lt_or_ge k' c with h' | h'
      · rw [Function.update_of_ne (hcell k' hk' (by omega))]
        exact hdone k' h'
      · have hkc : k' = c := by omega
        subst hkc
        rw [show F + k' * D + L = k' * D + L + F by omega, Function.update_self, ite_eq_left hb]
    · simp only [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by have := hq c (by omega); omega)]
      exact hrest q fun k' hk' => hq k' (by omega)
  · wram_exec [hblk, hc, hread, hu, hpwk, h3, hb, hbl, hdim, hl, hres, h1, h0]
    refine ⟨?_, by wram_simp⟩
    refine ⟨by wram_simp [hres], by wram_simp [hblk], by wram_simp [hdim], by wram_simp [hl],
      by wram_simp [hu], by wram_simp [hbl], by wram_simp [h1], by wram_simp [h3],
      by wram_simp [h0], by wram_simp [hpwk]; rw [pow_succ], fun k' hk' => ?_, fun q hq => ?_⟩
    · simp only [Data.write_mem, Data.set_mem]
      rcases Nat.lt_or_ge k' c with h' | h'
      · rw [Function.update_of_ne (hcell k' hk' (by omega))]
        exact hdone k' h'
      · have hkc : k' = c := by omega
        subst hkc
        rw [show F + k' * D + L = k' * D + L + F by omega, Function.update_self, ite_eq_right hb]
    · simp only [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by have := hq c (by omega); omega)]
      exact hrest q fun k' hk' => hq k' (by omega)

open Algorithm.Socle in
/-- The invariant of `lLoop` after `c` columns. -/
private def LInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (g : Matrix (Fin D) (Fin D) (ZMod 3)) (PD PI PGg F : ℕ) (c : ℕ) (y : Data 37) : Prop :=
  y.regs pD = PD ∧ y.regs pI = PI ∧ y.regs pg = PGg ∧ y.regs dim = D ∧ y.regs res = F ∧
    y.regs blk = F + D * D ∧ y.regs pB = PD + D + 1 ∧ y.regs one = 1 ∧ y.regs three = 3 ∧
    y.regs zero = 0 ∧ (∀ q < F, y.mem q = m₀ q) ∧
    (∀ k' (hk' : k' < D), y.mem (F + D * D + k') = blockIdx gens ⟨k', hk'⟩) ∧
    (∀ kk (hk : kk < D) l' (hl' : l' < D), l' < c →
      y.mem (F + kk * D + l') = (gradedMat gens g ⟨kk, hk⟩ ⟨l', hl'⟩).val)

open Algorithm.Socle in
private theorem l_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {g : Matrix (Fin D) (Fin D) (ZMod 3)} {PD PI PGg F : ℕ} (hC : ChainAt m₀ PD gens)
    (hCF : PD + D + 1 + D ≤ F) (hI : Mat3At m₀ PI (basisInv gens)) (hIF : PI + D * D ≤ F)
    (hg : Mat3At m₀ PGg g) (hgF : PGg + D * D ≤ F) (hfit : Fits w (F + alloc D))
    (y : Data 37) (hy : LInv m₀ gens g PD PI PGg F (y.regs l) y) (hlt : y.regs l < D) :
    ∃ z, ExecWithin w lBody y z (2 * mvTime D + 15 * D + 11) ∧
      LInv m₀ gens g PD PI PGg F (y.regs l + 1) z ∧ z.regs l = y.regs l + 1 := by
  obtain ⟨hpD, hpI, hpg, hdim, hres, hblk, hpB, h1, h3, h0, hmem, hblocks, hcols⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs l = c := ⟨_, rfl⟩
  rw [hc] at hlt hcols ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have hlenB : (adaptedBasis gens).length = D := length_adaptedBasis
  have hcB : c < (adaptedBasis gens).length := by rw [hlenB]; exact hlt
  set bc := (adaptedBasis gens)[c] with hbc
  have hread : y.mem (PD + D + 1 + c) = vecNum bc := by
    rw [hmem _ (by omega), hC.2 c hcB]
  have hfit' : Fits w (F + 3 ^ D + 8) := hfit.of_le (by unfold alloc; omega)
  have f₁ : Fits w (PD + D + 1 + c) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (F + D * D + c) := hfit.of_le (by unfold alloc; omega)
  have f₃ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  unfold lBody
  wram_exec [hpB, hc, hread, hpg]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs pm = PGg := by subst hy₁; wram_simp [hpg]
  have a₂ : y₁.regs u = vecNum bc := by subst hy₁; wram_simp
  have a₃ : y₁.regs dim = D := by subst hy₁; wram_simp [hdim]
  have a₄ : y₁.mem = y.mem := by subst hy₁; rfl
  have hg₁ : Mat3At y₁.mem PGg g := hg.frame fun e he => by rw [a₄, hmem _ (by omega)]
  wram_call (mvStep_exec y₁ (A := g) (v := bc) (F := F) a₁ a₂ a₃ hg₁ hgF hfit') with y₂ ⟨hu₂, hm₂, hk₂⟩
  have e₂ : ∀ q : Fin 37, 14 ≤ q.val → q ≠ u → q ≠ addr → q ≠ pm → y₂.regs q = y.regs q := by
    intro q hq hqu hqa hqp
    rw [hk₂ q hq hqu]
    subst hy₁
    rw [Data.set_regs_of_ne hqp, Data.set_regs_of_ne hqu, Data.set_regs_of_ne hqa]
  have b₁ : y₂.regs pI = PI := by rw [e₂ pI (by decide) (by decide) (by decide) (by decide), hpI]
  have b₂ : y₂.regs dim = D := by rw [e₂ dim (by decide) (by decide) (by decide) (by decide), hdim]
  wram_exec [b₁]
  refine WP.name fun y₃ hy₃ => ?_
  have c₁ : y₃.regs pm = PI := by subst hy₃; wram_simp [b₁]
  have c₂ : y₃.regs u = vecNum (g *ᵥ bc) := by subst hy₃; wram_simp [hu₂]
  have c₃ : y₃.regs dim = D := by subst hy₃; wram_simp [b₂]
  have c₄ : y₃.mem = y.mem := by subst hy₃; rw [← a₄, ← hm₂]; rfl
  have hI₃ : Mat3At y₃.mem PI (basisInv gens) := hI.frame fun e he => by rw [c₄, hmem _ (by omega)]
  wram_call (mvStep_exec y₃ (A := basisInv gens) (v := g *ᵥ bc) (F := F) c₁ c₂ c₃ hI₃ hIF hfit')
    with y₄ ⟨hu₄, hm₄, hk₄⟩
  have e₄ : ∀ q : Fin 37, 14 ≤ q.val → q ≠ u → q ≠ addr → q ≠ pm → y₄.regs q = y.regs q := by
    intro q hq hqu hqa hqp
    rw [hk₄ q hq hqu]
    subst hy₃
    rw [Data.set_regs_of_ne hqp, e₂ q hq hqu hqa hqp]
  have hm₄' : y₄.mem = y.mem := by rw [hm₄, c₄]
  set U := vecNum (basisInv gens *ᵥ (g *ᵥ bc)) with hU
  have d₁ : y₄.regs blk = F + D * D := by
    rw [e₄ blk (by decide) (by decide) (by decide) (by decide), hblk]
  have d₂ : y₄.regs l = c := by rw [e₄ l (by decide) (by decide) (by decide) (by decide), hc]
  have hbl : y₄.mem (F + D * D + c) = blockIdx gens ⟨c, hlt⟩ := by rw [hm₄', hblocks c hlt]
  wram_exec [d₁, d₂, hbl]
  refine WP.name fun y₅ hy₅ => ?_
  have hy₅k : y₅.regs k = 0 := by subst hy₅; wram_simp
  have hE : EInv y₅.mem F D c U (blockIdx gens ⟨c, hlt⟩) (y₅.regs k) y₅ := by
    rw [hy₅k]
    subst hy₅
    refine ⟨by wram_simp [e₄ res (by decide) (by decide) (by decide) (by decide), hres],
      by wram_simp [d₁], by wram_simp [e₄ dim (by decide) (by decide) (by decide) (by decide), hdim],
      by wram_simp [d₂], by wram_simp [hu₄], by wram_simp,
      by wram_simp [e₄ one (by decide) (by decide) (by decide) (by decide), h1],
      by wram_simp [e₄ three (by decide) (by decide) (by decide) (by decide), h3],
      by wram_simp [e₄ zero (by decide) (by decide) (by decide) (by decide), h0],
      by wram_simp; simp, fun k' hk' => absurd hk' (Nat.not_lt_zero _), fun q _ => rfl⟩
  have hU3 : U < 3 ^ D := vecNum_lt _
  obtain ⟨y₆, hy₆, ⟨i₁, i₂, i₃, i₄, -, -, i₇, i₈, i₉, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := dim) (body := eBody)
      (EInv y₅.mem F D c U (blockIdx gens ⟨c, hlt⟩)) (fun y hy => hy.2.2.1) (e_step hlt hU3 hfit)
      (by omega) hE
  have hm₅ : y₅.mem = y.mem := by subst hy₅; rw [← hm₄']; rfl
  have j₁ : y₆.regs pD = PD := by
    rw [hy₆.regs_eq (by decide)]; subst hy₅
    wram_simp [e₄ pD (by decide) (by decide) (by decide) (by decide), hpD]
  have j₂ : y₆.regs pI = PI := by
    rw [hy₆.regs_eq (by decide)]; subst hy₅
    wram_simp [e₄ pI (by decide) (by decide) (by decide) (by decide), hpI]
  have j₃ : y₆.regs pg = PGg := by
    rw [hy₆.regs_eq (by decide)]; subst hy₅
    wram_simp [e₄ pg (by decide) (by decide) (by decide) (by decide), hpg]
  have j₄ : y₆.regs pB = PD + D + 1 := by
    rw [hy₆.regs_eq (by decide)]; subst hy₅
    wram_simp [e₄ pB (by decide) (by decide) (by decide) (by decide), hpB]
  rw [hy₅k, Nat.sub_zero] at hy₆
  subst hy₅
  refine WP.of_execWithin hy₆ ?_
  have hnotres : ∀ q, (∀ k' < D, q ≠ F + k' * D + c) → y₆.mem q = y.mem q := fun q hq => by
    rw [hrest q hq, hm₅]
  wram_exec [i₄, i₇]
  refine ⟨?_, by wram_simp [i₇]⟩
  refine ⟨by wram_simp [j₁], by wram_simp [j₂], by wram_simp [j₃], by wram_simp [i₃],
    by wram_simp [i₁], by wram_simp [i₂], by wram_simp [j₄], by wram_simp [i₇], by wram_simp [i₈],
    by wram_simp [i₉], fun q hq => ?_, fun k' hk' => ?_, fun kk hk l' hl' hlc => ?_⟩
  · wram_simp
    rw [hnotres q (fun k' _ => by omega), hmem q hq]
  · wram_simp
    rw [hnotres _ (fun k'' hk'' => by
      have : (k'' + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hk''
      rw [Nat.succ_mul] at this
      omega), hblocks k' hk']
  · wram_simp
    rcases Nat.lt_or_ge l' c with h' | h'
    · rw [hnotres _ (fun k'' _ => by
        have := socle_rowcol_ne (k := kk) (k' := k'') hl' hlt (by omega); omega)]
      exact hcols kk hk l' hl' h'
    · have hlc' : l' = c := by omega
      subst hlc'
      rw [hdone kk hk, hm₅, hblocks kk hk, val_gradedMat, List.getD_eq_getElem _ _ hcB]

open Algorithm.Socle in
/-- **The graded action** (refines `gradedMat`, Lemma 9). With the stored chain of `gens` at `PD`
(`ChainAt`), `basisInv gens` at `PI` and a matrix `g` over `𝔽₃` at `PGg` (both `Mat3At`), all below
the frontier `F`, `D` in `dim`, and `F + D² + D + 3^D + 8` fitting a word, `program` writes
`gradedMat gens g` (`Mat3At`, row-major) at `F`: the block of every position is counted from the
dimensions `n_i` into scratch after the result, and column `l` is the block-diagonal part of the
coordinates of `basisInv (g bₗ)`. It leaves `F` in `res` and `F + D²` in `fr`. Memory below `F` and
the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 37) {D : ℕ} {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {g : Matrix (Fin D) (Fin D) (ZMod 3)} {PD PI PGg F : ℕ} (hpD : x.regs pD = PD)
    (hpI : x.regs pI = PI) (hpg : x.regs pg = PGg) (hdim : x.regs dim = D) (hfr : x.regs fr = F)
    (hC : ChainAt x.mem PD gens) (hCF : PD + D + 1 + D ≤ F)
    (hI : Mat3At x.mem PI (basisInv gens)) (hIF : PI + D * D ≤ F) (hg : Mat3At x.mem PGg g)
    (hgF : PGg + D * D ≤ F) (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w program x y (time D) ∧ y.regs res = F ∧ Mat3At y.mem F (gradedMat gens g) ∧
      y.regs fr = F + D * D ∧ (∀ c < F, y.mem c = x.mem c) ∧ y.regs pD = PD ∧ y.regs pI = PI ∧
      y.regs pg = PGg ∧ y.regs dim = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have f₀ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  have f₁ : Fits w (D * D) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (F + D * D) := hfit.of_le (by unfold alloc; omega)
  have f₃ : Fits w (PD + D) := hfit.of_le (by unfold alloc; omega)
  have f₄ : Fits w (PD + D + 1) := hfit.of_le (by unfold alloc; omega)
  unfold program time
  wram_exec [hfr, hdim, hpD]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hB : BInv x.mem gens PD (F + D * D) F (y₁.regs k) y₁ := by
    rw [hy₁k]
    subst hy₁
    exact ⟨by wram_simp [hpD], by wram_simp [hfr, hdim], by wram_simp [hdim], by wram_simp,
      fun q _ => by wram_simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := dim) (body := bBody) (BInv x.mem gens PD (F + D * D) F) (fun y hy => hy.2.2.1)
    (b_step hC hCF (by omega) (by unfold alloc; omega) hfit) (by omega) hB
  have g₁ : y₂.regs pI = PI := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpI]
  have g₂ : y₂.regs pg = PGg := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpg]
  have g₃ : y₂.regs res = F := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hfr]
  have g₄ : y₂.regs pB = PD + D + 1 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpD, hdim]
  have g₅ : y₂.regs three = 3 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  have g₆ : y₂.regs zero = 0 := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp
  rw [hy₁k, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃l : y₃.regs l = 0 := by subst hy₃; wram_simp
  have hL : LInv x.mem gens g PD PI PGg F (y₃.regs l) y₃ := by
    rw [hy₃l]
    subst hy₃
    exact ⟨by wram_simp [a₁], by wram_simp [g₁], by wram_simp [g₂], by wram_simp [a₃],
      by wram_simp [g₃], by wram_simp [a₂], by wram_simp [g₄], by wram_simp [a₄],
      by wram_simp [g₅], by wram_simp [g₆], fun q hq => by wram_simp [a₅ q hq],
      fun k' hk' => by wram_simp [a₆ k' hk' hk'], fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y₄, hy₄, ⟨b₁, b₂, b₃, b₄, b₅, b₆, -, -, -, -, b₁₁, -, b₁₃⟩, -⟩ :=
    ExecWithin.loop_count (index := l) (limit := dim) (body := lBody)
      (LInv x.mem gens g PD PI PGg F) (fun y hy => hy.2.2.2.1)
      (l_step hC hCF hI hIF hg hgF hfit) (by omega) hL
  rw [hy₃l, Nat.sub_zero] at hy₄
  subst hy₃
  refine WP.of_execWithin hy₄ ?_
  wram_exec [b₆]
  have hT1 : D * (9 * D + 7 + 2) = D * (9 * D + 9) := by ring
  have hT2 : D * (2 * mvTime D + 15 * D + 11 + 2) = D * (2 * mvTime D + 15 * D + 13) := by ring
  refine ⟨by omega, by wram_simp [b₅], fun kk ll => ?_, by wram_simp [b₆],
    fun c hc => by wram_simp [b₁₁ c hc], by wram_simp [b₁], by wram_simp [b₂], by wram_simp [b₃],
    by wram_simp [b₄]⟩
  wram_simp
  exact b₁₃ kk kk.2 ll ll.2 ll.2

/-- `SocleGradedW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (gr : Fin 37 → Fin rr) (hgr : gr.Injective) (x : Data rr) {D : ℕ}
    {gens : List (Matrix (Fin D) (Fin D) (ZMod 3))} {g : Matrix (Fin D) (Fin D) (ZMod 3)}
    {PD PI PGg F : ℕ} (hpD : x.regs (gr pD) = PD) (hpI : x.regs (gr pI) = PI)
    (hpg : x.regs (gr pg) = PGg) (hdim : x.regs (gr dim) = D) (hfr : x.regs (gr fr) = F)
    (hC : ChainAt x.mem PD gens) (hCF : PD + D + 1 + D ≤ F)
    (hI : Mat3At x.mem PI (Algorithm.Socle.basisInv gens)) (hIF : PI + D * D ≤ F)
    (hg : Mat3At x.mem PGg g) (hgF : PGg + D * D ≤ F) (hfit : Fits w (F + alloc D)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time D) ∧ y.regs (gr res) = F ∧
      Mat3At y.mem F (Algorithm.Socle.gradedMat gens g) ∧ y.regs (gr fr) = F + D * D ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs (gr pD) = PD ∧ y.regs (gr pI) = PI ∧
      y.regs (gr pg) = PGg ∧ y.regs (gr dim) = D ∧
      ∀ q, (∀ q', gr q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hpD hpI hpg hdim hfr hC hCF hI hIF hg hgF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end SocleGradedW


/-! ### `SocleGradedListW`: the graded action of a list of matrices -/

namespace SocleGradedListW

/-- Bank register `pD` of `SocleGradedW`. -/
abbrev gpD : Fin 49 := 14
/-- Bank register `pI` of `SocleGradedW`. -/
abbrev gpI : Fin 49 := 15
/-- Bank register `pg` of `SocleGradedW`. -/
abbrev gpg : Fin 49 := 16
/-- Bank register `dim` of `SocleGradedW`. -/
abbrev gdim : Fin 49 := 17
/-- Bank register `fr` of `SocleGradedW`. -/
abbrev gfr : Fin 49 := 18
/-- The address of the stored chain (preserved). -/
abbrev pD : Fin 49 := 37
/-- The address of `basisInv gens` (preserved). -/
abbrev pI : Fin 49 := 38
/-- The address of the matrices `hs` (preserved). -/
abbrev pH : Fin 49 := 39
/-- The number of matrices (preserved). -/
abbrev nh : Fin 49 := 40
/-- The dimension (preserved). -/
abbrev dim : Fin 49 := 41
/-- The frontier. -/
abbrev fr : Fin 49 := 42
/-- The result: the address of the graded matrices (the initial frontier). -/
abbrev res : Fin 49 := 43
/-- The index of the current matrix. -/
abbrev a : Fin 49 := 44
/-- The address of the current matrix. -/
abbrev hp : Fin 49 := 45
/-- The address of the current output. -/
abbrev op : Fin 49 := 46
/-- `D²`. -/
abbrev dd2 : Fin 49 := 47
/-- Constant one. -/
abbrev one : Fin 49 := 48

/-- The graded matrix of the current matrix. -/
def aBody : Code .standard 49 := ram[
  gpD ← pD; gpI ← pI; gpg ← hp; gdim ← dim; gfr ← op;
  ⟪SocleGradedW.program.rename (natBank (by norm_num))⟫; hp ← hp + dd2; op ← op + dd2;
  a ← a + one ]

/-- All matrices. -/
def aLoop : Code .standard 49 := .loop (.lt a nh) aBody

/-- `hs.map (gradedMat gens)` at the frontier, one matrix after the other. -/
def program : Code .standard 49 := ram[
  one ← #1; res ← fr; dd2 ← dim * dim; hp ← pH; op ← fr; a ← #0; ⟪aLoop⟫; fr ← op ]

/-- The instruction bound for `NH` matrices. -/
def time (D NH : ℕ) : ℕ := NH * (SocleGradedW.time D + 10) + 9

/-- The cells used at the frontier: `NH D²` entries, the scratch of the last `SocleGradedW` call,
and the slack `3^D + 8`. -/
def alloc (D NH : ℕ) : ℕ := NH * (D * D) + D + 3 ^ D + 8

open Algorithm.Socle in
/-- The invariant of `aLoop` after `c` matrices. -/
private def AInv {D : ℕ} (m₀ : ℕ → ℕ) (gens : List (Matrix (Fin D) (Fin D) (ZMod 3)))
    (hs : List (Matrix (Fin D) (Fin D) (ZMod 3))) (PD PI PH F : ℕ) (c : ℕ) (y : Data 49) : Prop :=
  y.regs pD = PD ∧ y.regs pI = PI ∧ y.regs nh = hs.length ∧ y.regs dim = D ∧
    y.regs dd2 = D * D ∧ y.regs one = 1 ∧ y.regs res = F ∧ y.regs hp = PH + c * (D * D) ∧
    y.regs op = F + c * (D * D) ∧ (∀ q < F, y.mem q = m₀ q) ∧
    ∀ a' (ha' : a' < hs.length), a' < c → Mat3At y.mem (F + a' * (D * D)) (gradedMat gens hs[a'])

open Algorithm.Socle in
private theorem a_step {w D : ℕ} {m₀ : ℕ → ℕ} {gens hs : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PD PI PH F : ℕ} (hC : ChainAt m₀ PD gens) (hCF : PD + D + 1 + D ≤ F)
    (hI : Mat3At m₀ PI (basisInv gens)) (hIF : PI + D * D ≤ F) (hH : Mat3ListAt m₀ PH hs)
    (hHF : PH + hs.length * (D * D) ≤ F) (hnF : hs.length ≤ F)
    (hfit : Fits w (F + alloc D hs.length)) (y : Data 49)
    (hy : AInv m₀ gens hs PD PI PH F (y.regs a) y) (hlt : y.regs a < hs.length) :
    ∃ z, ExecWithin w aBody y z (SocleGradedW.time D + 8) ∧
      AInv m₀ gens hs PD PI PH F (y.regs a + 1) z ∧ z.regs a = y.regs a + 1 := by
  obtain ⟨hpD, hpI, hnh, hdim, hdd2, h1, hres, hhp, hop, hmem, hdone⟩ := hy
  obtain ⟨c, hc⟩ : ∃ c, y.regs a = c := ⟨_, rfl⟩
  rw [hc] at hlt hhp hop hdone ⊢
  have h3D : 0 < 3 ^ D := by positivity
  have hcD : (c + 1) * (D * D) ≤ hs.length * (D * D) := Nat.mul_le_mul_right _ hlt
  have hcD' : (c + 1) * (D * D) = c * (D * D) + D * D := Nat.succ_mul _ _
  have hC' : ChainAt y.mem PD gens := hC.frame fun e he => hmem _ (by omega)
  have hI' : Mat3At y.mem PI (basisInv gens) := hI.frame fun e he => hmem _ (by omega)
  have hh : Mat3At y.mem (PH + c * (D * D)) hs[c] :=
    (hH c hlt).frame fun e he => hmem _ (by omega)
  have f₁ : Fits w (PH + c * (D * D) + D * D) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w (F + c * (D * D) + D * D) := hfit.of_le (by unfold alloc; omega)
  have f₃ : Fits w (c + 1) := hfit.of_le (by unfold alloc; omega)
  unfold aBody
  wram_exec [hpD, hpI, hhp, hdim, hop]
  refine WP.name fun y₁ hy₁ => ?_
  have b₁ : y₁.regs gpD = PD := by subst hy₁; wram_simp [hpD]
  have b₂ : y₁.regs gpI = PI := by subst hy₁; wram_simp [hpI]
  have b₃ : y₁.regs gpg = PH + c * (D * D) := by subst hy₁; wram_simp [hhp]
  have b₄ : y₁.regs gdim = D := by subst hy₁; wram_simp [hdim]
  have b₅ : y₁.regs gfr = F + c * (D * D) := by subst hy₁; wram_simp [hop]
  have b₆ : y₁.mem = y.mem := by subst hy₁; rfl
  have hC₁ : ChainAt y₁.mem PD gens := by rw [b₆]; exact hC'
  have hI₁ : Mat3At y₁.mem PI (basisInv gens) := by rw [b₆]; exact hI'
  have hh₁ : Mat3At y₁.mem (PH + c * (D * D)) hs[c] := by rw [b₆]; exact hh
  wram_call (SocleGradedW.exec (y₁.comap (natBank (k := 37) (n := 49) (by norm_num))) (gens := gens)
      (g := hs[c]) (PD := PD) (PI := PI) (PGg := PH + c * (D * D)) (F := F + c * (D * D))
      b₁ b₂ b₃ b₄ b₅ hC₁ (by omega) hI₁ (by omega) hh₁ (by omega)
      (hfit.of_le (by unfold alloc SocleGradedW.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hG₂, -, hm₂, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 49, 37 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have e : ∀ q : Fin 49, 37 ≤ q.val → y₂.regs q = y.regs q := by
    intro q hq
    rw [k₂ q hq]
    subst hy₁
    have hne : ∀ p : Fin 49, p.val < 37 → q ≠ p := fun p hp' h => by rw [h] at hq; omega
    rw [Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
      Data.set_regs_of_ne (hne _ (by decide)), Data.set_regs_of_ne (hne _ (by decide)),
      Data.set_regs_of_ne (hne _ (by decide))]
  have c₁ : y₂.regs hp = PH + c * (D * D) := by rw [e hp (by decide), hhp]
  have c₂ : y₂.regs op = F + c * (D * D) := by rw [e op (by decide), hop]
  have c₃ : y₂.regs dd2 = D * D := by rw [e dd2 (by decide), hdd2]
  have c₄ : y₂.regs a = c := by rw [e a (by decide), hc]
  have c₅ : y₂.regs one = 1 := by rw [e one (by decide), h1]
  have hm₂' : ∀ q < F + c * (D * D), y₂.mem q = y.mem q := fun q hq => by rw [hm₂ q hq, b₆]
  wram_exec [c₁, c₂, c₃, c₄, c₅]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [e pD (by decide), hpD], by wram_simp [e pI (by decide), hpI],
    by wram_simp [e nh (by decide), hnh], by wram_simp [e dim (by decide), hdim],
    by wram_simp [c₃], by wram_simp [c₅], by wram_simp [e res (by decide), hres],
    by wram_simp [c₁]; rw [hcD']; omega, by wram_simp [c₂]; rw [hcD']; omega,
    fun q hq => ?_, fun a' ha' hac => ?_⟩
  · wram_simp
    rw [hm₂' q (by omega), hmem q hq]
  · rcases Nat.lt_or_ge a' c with h' | h'
    · refine (hdone a' ha' h').frame fun e' he' => ?_
      wram_simp
      have : (a' + 1) * (D * D) ≤ c * (D * D) := Nat.mul_le_mul_right _ h'
      rw [Nat.succ_mul] at this
      rw [hm₂' _ (by omega)]
    · have hac' : a' = c := by omega
      subst hac'
      refine hG₂.frame fun e' _ => ?_
      wram_simp

open Algorithm.Socle in
/-- **The graded action of a list of matrices** (refines `hs.map (gradedMat gens)`, Lemma 9:
the induced matrices of the generators of `G` on `D`). With the stored chain of `gens` at `PD`,
`basisInv gens` at `PI`, and the matrices `hs` at `PH` (`Mat3ListAt`), all below the frontier `F`,
and `F + |hs| D² + D + 3^D + 8` fitting a word, `program` writes the matrices
`gradedMat gens h` (`h ∈ hs`) one after the other at `F` (`Mat3ListAt`), leaves `F` in `res` and
`F + |hs| D²` in `fr`. Memory below `F` and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 49) {D : ℕ} {gens hs : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PD PI PH F : ℕ} (hpD : x.regs pD = PD) (hpI : x.regs pI = PI) (hpH : x.regs pH = PH)
    (hnh : x.regs nh = hs.length) (hdim : x.regs dim = D) (hfr : x.regs fr = F)
    (hC : ChainAt x.mem PD gens) (hCF : PD + D + 1 + D ≤ F)
    (hI : Mat3At x.mem PI (basisInv gens)) (hIF : PI + D * D ≤ F) (hH : Mat3ListAt x.mem PH hs)
    (hHF : PH + hs.length * (D * D) ≤ F) (hnF : hs.length ≤ F)
    (hfit : Fits w (F + alloc D hs.length)) :
    ∃ y, ExecWithin w program x y (time D hs.length) ∧ y.regs res = F ∧
      Mat3ListAt y.mem F (hs.map (gradedMat gens)) ∧ y.regs fr = F + hs.length * (D * D) ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs pD = PD ∧ y.regs pI = PI ∧ y.regs pH = PH ∧
      y.regs nh = hs.length ∧ y.regs dim = D := by
  have h3D : 0 < 3 ^ D := by positivity
  have hDD : D * D ≤ 3 ^ D := socle_sq_le_three_pow D
  have f₀ : Fits w (D * D) := hfit.of_le (by unfold alloc; omega)
  have f₁ : Fits w (F + hs.length * (D * D)) := hfit.of_le (by unfold alloc; omega)
  have f₂ : Fits w 8 := hfit.of_le (by unfold alloc; omega)
  unfold program time
  wram_exec [hfr, hdim, hpH]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁a : y₁.regs a = 0 := by subst hy₁; wram_simp
  have hA : AInv x.mem gens hs PD PI PH F (y₁.regs a) y₁ := by
    rw [hy₁a]
    subst hy₁
    exact ⟨by wram_simp [hpD], by wram_simp [hpI], by wram_simp [hnh], by wram_simp [hdim],
      by wram_simp [hdim], by wram_simp, by wram_simp [hfr], by wram_simp [hpH]; simp,
      by wram_simp [hfr]; simp, fun q _ => by wram_simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, ⟨b₁, b₂, b₃, b₄, -, -, b₇, -, b₉, b₁₀, b₁₁⟩, -⟩ := ExecWithin.loop_count
    (index := a) (limit := nh) (body := aBody) (AInv x.mem gens hs PD PI PH F)
    (fun y hy => hy.2.2.1) (a_step hC hCF hI hIF hH hHF hnF hfit) (by omega) hA
  have g₁ : y₂.regs pH = PH := by rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hpH]
  rw [hy₁a, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [b₉]
  refine ⟨?_, by wram_simp [b₇], fun a' ha' => ?_, by wram_simp [b₉],
    fun c hc => by wram_simp [b₁₀ c hc], by wram_simp [b₁], by wram_simp [b₂], by wram_simp [g₁],
    by wram_simp [b₃], by wram_simp [b₄]⟩
  · have hT : hs.length * (SocleGradedW.time D + 8 + 2) = hs.length * (SocleGradedW.time D + 10) := by
      ring
    omega
  · rw [List.length_map] at ha'
    rw [List.getElem_map]
    exact (b₁₁ a' ha' ha').frame fun e _ => by wram_simp

/-- `SocleGradedListW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 49 → Fin rr) (hg : g.Injective) (x : Data rr) {D : ℕ}
    {gens hs : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PD PI PH F : ℕ}
    (hpD : x.regs (g pD) = PD) (hpI : x.regs (g pI) = PI) (hpH : x.regs (g pH) = PH)
    (hnh : x.regs (g nh) = hs.length) (hdim : x.regs (g dim) = D) (hfr : x.regs (g fr) = F)
    (hC : ChainAt x.mem PD gens) (hCF : PD + D + 1 + D ≤ F)
    (hI : Mat3At x.mem PI (Algorithm.Socle.basisInv gens)) (hIF : PI + D * D ≤ F)
    (hH : Mat3ListAt x.mem PH hs) (hHF : PH + hs.length * (D * D) ≤ F) (hnF : hs.length ≤ F)
    (hfit : Fits w (F + alloc D hs.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D hs.length) ∧ y.regs (g res) = F ∧
      Mat3ListAt y.mem F (hs.map (Algorithm.Socle.gradedMat gens)) ∧
      y.regs (g fr) = F + hs.length * (D * D) ∧ (∀ c < F, y.mem c = x.mem c) ∧
      y.regs (g pD) = PD ∧ y.regs (g pI) = PI ∧ y.regs (g pH) = PH ∧
      y.regs (g nh) = hs.length ∧ y.regs (g dim) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpD hpI hpH hnh hdim hfr hC hCF hI hIF hH hHF
      hnF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end SocleGradedListW

/-! ### `SocleFiltrationW`: the whole computation -/

namespace SocleFiltrationW

/-- Bank register `pG` of `SocleChainW`. -/
abbrev cpG : Fin 100 := 79
/-- Bank register `ng` of `SocleChainW`. -/
abbrev cng : Fin 100 := 80
/-- Bank register `dim` of `SocleChainW`. -/
abbrev cdim : Fin 100 := 81
/-- Bank register `fr` of `SocleChainW`. -/
abbrev cfr : Fin 100 := 82
/-- Bank register `pB` of `SocleBasisInvW`. -/
abbrev ipB : Fin 100 := 15
/-- Bank register `dim` of `SocleBasisInvW`. -/
abbrev idim : Fin 100 := 16
/-- Bank register `fr` of `SocleBasisInvW`. -/
abbrev ifr : Fin 100 := 17
/-- Bank register `pD` of `SocleGradedListW`. -/
abbrev gpD : Fin 100 := 37
/-- Bank register `pI` of `SocleGradedListW`. -/
abbrev gpI : Fin 100 := 38
/-- Bank register `pH` of `SocleGradedListW`. -/
abbrev gpH : Fin 100 := 39
/-- Bank register `nh` of `SocleGradedListW`. -/
abbrev gnh : Fin 100 := 40
/-- Bank register `dim` of `SocleGradedListW`. -/
abbrev gdim : Fin 100 := 41
/-- Bank register `fr` of `SocleGradedListW`. -/
abbrev gfr : Fin 100 := 42
/-- The address of the generators `gens` of `R`, reduced modulo 3 (preserved). -/
abbrev pG : Fin 100 := 90
/-- The number of generators (preserved). -/
abbrev ng : Fin 100 := 91
/-- The address of the matrices `hs` (preserved). -/
abbrev pH : Fin 100 := 92
/-- The number of matrices `hs` (preserved). -/
abbrev nh : Fin 100 := 93
/-- The dimension (preserved). -/
abbrev dim : Fin 100 := 94
/-- The frontier. -/
abbrev fr : Fin 100 := 95
/-- The result: the address of the stored chain (the initial frontier). -/
abbrev res : Fin 100 := 96
/-- The address of `basisInv gens`. -/
abbrev pI : Fin 100 := 97
/-- The address of the graded matrices. -/
abbrev pR : Fin 100 := 98
/-- The address of the adapted basis. -/
abbrev pB : Fin 100 := 99

/-- The chain at the frontier, then `basisInv gens`, then the graded matrices of `hs`. -/
def program : Code .standard 100 := ram[
  res ← fr; cpG ← pG; cng ← ng; cdim ← dim; cfr ← fr;
  ⟪SocleChainW.program.rename (natBank (by norm_num))⟫; fr ← cfr; pB ← fr - dim;
  ipB ← pB; idim ← dim; ifr ← fr; ⟪SocleBasisInvW.program.rename (natBank (by norm_num))⟫;
  pI ← fr; fr ← ifr; gpD ← res; gpI ← pI; gpH ← pH; gnh ← nh; gdim ← dim; gfr ← fr;
  ⟪SocleGradedListW.program.rename (natBank (by norm_num))⟫; pR ← fr; fr ← gfr ]

/-- The instruction bound, for dimension `D`, `NG` generators and `NH` matrices. -/
def time (D NG NH : ℕ) : ℕ :=
  SocleChainW.time D NG + SocleBasisInvW.time D + SocleGradedListW.time D NH + 20

/-- The cells used at the frontier: the chain (`2D + 1`), `basisInv` (`D²`), the graded matrices
(`NH D²`) and the largest scratch, with the slack `3^D + 8`. -/
def alloc (D NH : ℕ) : ℕ := 7 * D + D * D + NH * (D * D) + 3 ^ D + 10

set_option maxHeartbeats 4000000 in
open Algorithm.Socle in
/-- **The socle filtration and the graded action** (Lemma 9). With the reductions modulo 3 of the
generators of `R` at `PG` and matrices `hs` (for instance the generators of `G`, reduced modulo 3)
at `PH` (both `Mat3ListAt`) below the frontier `F`, and `F + 7D + D² + |hs| D² + 3^D + 10` fitting a
word, `program` stores the socle chain of `gens` at `F` (`ChainAt`: the dimensions `n_i` and the
adapted basis), `basisInv gens` at `F + 2D + 1`, and the graded matrices `gradedMat gens h`
(`h ∈ hs`) at `F + 2D + 1 + D²`, within `time D |gens| |hs|` instructions
(`≤ 513 · 27^D (D+1)⁵ (|gens|+1) + 61 · 3^D (D+1)³ + |hs| (84 (D+1)³ + 10) + 29`). Memory below `F`
and the input registers are unchanged. -/
theorem exec {w : ℕ} (x : Data 100) {D : ℕ} {gens hs : List (Matrix (Fin D) (Fin D) (ZMod 3))}
    {PG PH F : ℕ} (hpG : x.regs pG = PG) (hng : x.regs ng = gens.length) (hpH : x.regs pH = PH)
    (hnh : x.regs nh = hs.length) (hdim : x.regs dim = D) (hfr : x.regs fr = F)
    (hG : Mat3ListAt x.mem PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hH : Mat3ListAt x.mem PH hs) (hHF : PH + hs.length * (D * D) ≤ F)
    (hnF : hs.length ≤ F) (hfit : Fits w (F + alloc D hs.length)) :
    ∃ y, ExecWithin w program x y (time D gens.length hs.length) ∧ y.regs res = F ∧
      ChainAt y.mem F gens ∧ y.regs pI = F + 2 * D + 1 ∧
      Mat3At y.mem (F + 2 * D + 1) (basisInv gens) ∧ y.regs pR = F + 2 * D + 1 + D * D ∧
      Mat3ListAt y.mem (F + 2 * D + 1 + D * D) (hs.map (gradedMat gens)) ∧
      y.regs fr = F + 2 * D + 1 + D * D + hs.length * (D * D) ∧ (∀ c < F, y.mem c = x.mem c) ∧
      y.regs pG = PG ∧ y.regs ng = gens.length ∧ y.regs pH = PH ∧ y.regs nh = hs.length ∧
      y.regs dim = D := by
  have h3D : 0 < 3 ^ D := by positivity
  unfold program time
  wram_exec [hfr, hpG, hng, hdim]
  refine WP.name fun y₁ hy₁ => ?_
  have a₁ : y₁.regs cpG = PG := by subst hy₁; wram_simp [hpG]
  have a₂ : y₁.regs cng = gens.length := by subst hy₁; wram_simp [hng]
  have a₃ : y₁.regs cdim = D := by subst hy₁; wram_simp [hdim]
  have a₄ : y₁.regs cfr = F := by subst hy₁; wram_simp [hfr]
  have a₅ : y₁.mem = x.mem := by subst hy₁; rfl
  have hG₁ : Mat3ListAt y₁.mem PG gens := by rw [a₅]; exact hG
  wram_call (SocleChainW.exec (y₁.comap (natBank (k := 90) (n := 100) (by norm_num)))
      (gens := gens) (PG := PG) (F := F) a₁ a₂ a₃ a₄ hG₁ hGF hngF
      (hfit.of_le (by unfold alloc SocleChainW.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hC₂, hfr₂, hm₂, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 100, 90 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have hne : ∀ q : Fin 100, 90 ≤ q.val → ∀ p : Fin 100, p.val < 90 → q ≠ p :=
    fun q hq p hp h => by rw [h] at hq; omega
  have b : ∀ q : Fin 100, 90 ≤ q.val → q ≠ res → y₂.regs q = x.regs q := by
    intro q hq hqr
    rw [k₂ q hq]
    subst hy₁
    rw [Data.set_regs_of_ne (hne q hq _ (by decide)), Data.set_regs_of_ne (hne q hq _ (by decide)),
      Data.set_regs_of_ne (hne q hq _ (by decide)), Data.set_regs_of_ne (hne q hq _ (by decide)),
      Data.set_regs_of_ne hqr]
  have bres : y₂.regs res = F := by rw [k₂ res (by decide)]; subst hy₁; wram_simp [hfr]
  have hfr₂' : y₂.regs cfr = F + D + 1 + D := hfr₂
  have bdim : y₂.regs dim = D := by rw [b dim (by decide) (by decide), hdim]
  have hm₂' : ∀ c < F, y₂.mem c = x.mem c := fun c hc => by rw [hm₂ c hc, a₅]
  have fsub : Fits w (F + D + 1 + D - D) := hfit.of_le (by unfold alloc; omega)
  wram_exec [hfr₂', bdim]
  refine WP.name fun y₃ hy₃ => ?_
  have c₁ : y₃.regs ipB = F + D + 1 := by subst hy₃; wram_simp [hfr₂', bdim]
  have c₂ : y₃.regs idim = D := by subst hy₃; wram_simp [bdim]
  have c₃ : y₃.regs ifr = F + D + 1 + D := by subst hy₃; wram_simp [hfr₂']
  have c₄ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hB₃ : VecNumsAt y₃.mem (F + D + 1) (adaptedBasis gens) := by rw [c₄]; exact hC₂.2
  wram_call (SocleBasisInvW.exec (y₃.comap (natBank (k := 30) (n := 100) (by norm_num)))
      (gens := gens) (PB := F + D + 1) (F := F + D + 1 + D) c₁ c₂ c₃ hB₃ le_rfl
      (hfit.of_le (by unfold alloc SocleBasisInvW.alloc; omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨-, hI₄, hfr₄, hm₄, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin 100, 30 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq => hout₄ q (natBank_ne _ hq)
  have d : ∀ q : Fin 100, 90 ≤ q.val → q ≠ res → q ≠ fr → q ≠ pB → y₄.regs q = x.regs q := by
    intro q hq hqr hqf hqb
    rw [k₄ q (by omega)]
    subst hy₃
    rw [Data.set_regs_of_ne (hne q hq _ (by decide)), Data.set_regs_of_ne (hne q hq _ (by decide)),
      Data.set_regs_of_ne (hne q hq _ (by decide)), Data.set_regs_of_ne hqb,
      Data.set_regs_of_ne hqf, b q hq hqr]
  have dres : y₄.regs res = F := by rw [k₄ res (by decide)]; subst hy₃; wram_simp [bres]
  have dfr : y₄.regs fr = F + D + 1 + D := by rw [k₄ fr (by decide)]; subst hy₃; wram_simp [hfr₂']
  have hfr₄' : y₄.regs ifr = F + D + 1 + D + D * D := hfr₄
  have hm₄' : ∀ c < F + D + 1 + D, y₄.mem c = y₂.mem c := fun c hc => by rw [hm₄ c hc, c₄]
  have hC₄ : ChainAt y₄.mem F gens := hC₂.frame fun e he => hm₄' _ (by omega)
  wram_exec [dfr, hfr₄', dres, d pH (by decide) (by decide) (by decide) (by decide),
    d nh (by decide) (by decide) (by decide) (by decide),
    d dim (by decide) (by decide) (by decide) (by decide), hpH, hnh, hdim]
  refine WP.name fun y₅ hy₅ => ?_
  have f₁ : y₅.regs gpD = F := by subst hy₅; wram_simp [dres]
  have f₂ : y₅.regs gpI = F + D + 1 + D := by subst hy₅; wram_simp [dfr]
  have f₃ : y₅.regs gpH = PH := by
    subst hy₅; wram_simp [d pH (by decide) (by decide) (by decide) (by decide), hpH]
  have f₄ : y₅.regs gnh = hs.length := by
    subst hy₅; wram_simp [d nh (by decide) (by decide) (by decide) (by decide), hnh]
  have f₅ : y₅.regs gdim = D := by
    subst hy₅; wram_simp [d dim (by decide) (by decide) (by decide) (by decide), hdim]
  have f₆ : y₅.regs gfr = F + D + 1 + D + D * D := by subst hy₅; wram_simp [hfr₄']
  have f₇ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hC₅ : ChainAt y₅.mem F gens := by rw [f₇]; exact hC₄
  have hI₅ : Mat3At y₅.mem (F + D + 1 + D) (basisInv gens) := by rw [f₇]; exact hI₄
  have hH₅ : Mat3ListAt y₅.mem PH hs := by
    rw [f₇]
    exact hH.frame fun e he => by rw [hm₄' _ (by omega), hm₂' _ (by omega)]
  wram_call (SocleGradedListW.exec (y₅.comap (natBank (k := 49) (n := 100) (by norm_num)))
      (gens := gens) (hs := hs) (PD := F) (PI := F + D + 1 + D) (PH := PH)
      (F := F + D + 1 + D + D * D) f₁ f₂ f₃ f₄ f₅ f₆ hC₅ (by omega) hI₅ le_rfl hH₅ (by omega)
      (by omega) (hfit.of_le (by unfold alloc SocleGradedListW.alloc; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨-, hL₆, hfr₆, hm₆, -, -, -, -, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin 100, 49 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq => hout₆ q (natBank_ne _ hq)
  have hfr₆' : y₆.regs gfr = F + D + 1 + D + D * D + hs.length * (D * D) := hfr₆
  have g₀ : ∀ q : Fin 100, 90 ≤ q.val → q ≠ res → q ≠ fr → q ≠ pB → q ≠ pI →
      y₆.regs q = x.regs q := by
    intro q hq hqr hqf hqb hqi
    rw [k₆ q (by omega)]
    subst hy₅
    rw [Data.set_regs_of_ne (hne q hq _ (by decide)), Data.set_regs_of_ne (hne q hq _ (by decide)),
      Data.set_regs_of_ne (hne q hq _ (by decide)), Data.set_regs_of_ne (hne q hq _ (by decide)),
      Data.set_regs_of_ne (hne q hq _ (by decide)), Data.set_regs_of_ne (hne q hq _ (by decide)),
      Data.set_regs_of_ne hqf, Data.set_regs_of_ne hqi, d q hq hqr hqf hqb]
  have gres : y₆.regs res = F := by rw [k₆ res (by decide)]; subst hy₅; wram_simp [dres]
  have gpI' : y₆.regs pI = F + D + 1 + D := by rw [k₆ pI (by decide)]; subst hy₅; wram_simp [dfr]
  have gfr' : y₆.regs fr = F + D + 1 + D + D * D := by
    rw [k₆ fr (by decide)]; subst hy₅; wram_simp [hfr₄']
  have hm₆' : ∀ c < F + D + 1 + D + D * D, y₆.mem c = y₄.mem c := fun c hc => by
    rw [hm₆ c hc, f₇]
  wram_exec [gfr', hfr₆']
  refine ⟨by wram_simp [gres], hC₄.frame fun e he => ?_, by wram_simp [gpI']; omega,
    ?_, by wram_simp [gfr']; omega, ?_, by wram_simp [hfr₆']; omega,
    fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hm₆' (F + e) (by omega)
  · rw [show F + 2 * D + 1 = F + D + 1 + D by omega]
    refine hI₄.frame fun e he => ?_
    wram_simp
    exact hm₆' (F + D + 1 + D + e) (Nat.add_lt_add_left he _)
  · rw [show F + 2 * D + 1 + D * D = F + D + 1 + D + D * D by omega]
    refine hL₆.frame fun e _ => ?_
    wram_simp
  · wram_simp
    rw [hm₆' c (by omega), hm₄' c (by omega), hm₂' c hc]
  · wram_simp [g₀ pG (by decide) (by decide) (by decide) (by decide) (by decide), hpG]
  · wram_simp [g₀ ng (by decide) (by decide) (by decide) (by decide) (by decide), hng]
  · wram_simp [g₀ pH (by decide) (by decide) (by decide) (by decide) (by decide), hpH]
  · wram_simp [g₀ nh (by decide) (by decide) (by decide) (by decide) (by decide), hnh]
  · wram_simp [g₀ dim (by decide) (by decide) (by decide) (by decide) (by decide), hdim]

/-- `SocleFiltrationW.exec` on renamed registers. -/
theorem exec_rename {rr w : ℕ} (g : Fin 100 → Fin rr) (hg : g.Injective) (x : Data rr) {D : ℕ}
    {gens hs : List (Matrix (Fin D) (Fin D) (ZMod 3))} {PG PH F : ℕ}
    (hpG : x.regs (g pG) = PG) (hng : x.regs (g ng) = gens.length) (hpH : x.regs (g pH) = PH)
    (hnh : x.regs (g nh) = hs.length) (hdim : x.regs (g dim) = D) (hfr : x.regs (g fr) = F)
    (hG : Mat3ListAt x.mem PG gens) (hGF : PG + gens.length * (D * D) ≤ F)
    (hngF : gens.length ≤ F) (hH : Mat3ListAt x.mem PH hs) (hHF : PH + hs.length * (D * D) ≤ F)
    (hnF : hs.length ≤ F) (hfit : Fits w (F + alloc D hs.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D gens.length hs.length) ∧
      y.regs (g res) = F ∧ ChainAt y.mem F gens ∧ y.regs (g pI) = F + 2 * D + 1 ∧
      Mat3At y.mem (F + 2 * D + 1) (Algorithm.Socle.basisInv gens) ∧
      y.regs (g pR) = F + 2 * D + 1 + D * D ∧
      Mat3ListAt y.mem (F + 2 * D + 1 + D * D) (hs.map (Algorithm.Socle.gradedMat gens)) ∧
      y.regs (g fr) = F + 2 * D + 1 + D * D + hs.length * (D * D) ∧
      (∀ c < F, y.mem c = x.mem c) ∧ y.regs (g pG) = PG ∧ y.regs (g ng) = gens.length ∧
      y.regs (g pH) = PH ∧ y.regs (g nh) = hs.length ∧ y.regs (g dim) = D ∧
      ∀ q, (∀ q', g q' ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpG hng hpH hnh hdim hfr hG hGF hngF hH hHF hnF
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, hframe⟩

end SocleFiltrationW

/-! ### Closed-form bounds -/

section Bounds

/-- `D (13 N + 14) + 7 ≤ 14 (D + 1)²` for `N ≤ D`. -/
theorem SocleCombW.time_le_poly {D N : ℕ} (h : N ≤ D) : SocleCombW.time D N ≤ 14 * (D + 1) ^ 2 := by
  unfold SocleCombW.time
  have : D * (13 * N + 14) ≤ D * (13 * D + 14) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- **Span membership costs `O(3^D D²)`.** -/
theorem SocleInSpanW.time_le_poly {D N : ℕ} (h : N ≤ D) :
    SocleInSpanW.time D N ≤ 24 * 3 ^ D * (D + 1) ^ 2 := by
  have h1 : 3 ^ N ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) h
  have h2 : SocleCombW.time D N + 6 ≤ 14 * (D + 1) ^ 2 := by
    unfold SocleCombW.time
    have : D * (13 * N + 14) ≤ D * (13 * D + 14) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hP : 1 ≤ 3 ^ D := Nat.one_le_pow _ _ (by norm_num)
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : 4 * N + 10 ≤ 10 * (3 ^ D * (D + 1) ^ 2) := by
    have : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : D + 1 ≤ (D + 1) ^ 2 := by nlinarith
    nlinarith
  unfold SocleInSpanW.time
  nlinarith

/-- `D (11 D + 12) + 8 ≤ 12 (D + 1)²`. -/
theorem SocleMatVecW.time_le_poly (D : ℕ) : SocleMatVecW.time D ≤ 12 * (D + 1) ^ 2 := by
  unfold SocleMatVecW.time
  nlinarith

/-- **Linear closure costs `O(3^D D⁴ (|gens| + 1))`** (for `|A| ≤ D`). -/
theorem SocleClosureW.time_le_poly {D NA NG : ℕ} (h : NA ≤ D) :
    SocleClosureW.time D NA NG ≤ 125 * 3 ^ D * (D + 1) ^ 4 * (NG + 1) := by
  have hP : 1 ≤ 3 ^ D := Nat.one_le_pow _ _ (by norm_num)
  have hE2 : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hext : SocleClosureW.extTime D ≤ 35 * 3 ^ D * (D + 1) ^ 2 := by
    unfold SocleClosureW.extTime SocleExtendW.time
    have := SocleInSpanW.time_le_poly (le_refl D)
    nlinarith
  have hk : SocleClosureW.kTime D + 2 ≤ 56 * 3 ^ D * (D + 1) ^ 2 := by
    unfold SocleClosureW.kTime
    have := SocleMatVecW.time_le_poly D
    nlinarith
  have ha : SocleClosureW.aTime D + 2 ≤ 63 * 3 ^ D * (D + 1) ^ 3 := by
    unfold SocleClosureW.aTime
    have h1 := Nat.mul_le_mul (show D ≤ D + 1 by omega) hk
    have : 3 ^ D * (D + 1) ^ 2 ≤ 3 ^ D * (D + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  have hr : SocleClosureW.rTime D NG + 2 ≤ 71 * 3 ^ D * (D + 1) ^ 3 * (NG + 1) := by
    unfold SocleClosureW.rTime
    have h1 := Nat.mul_le_mul (show NG ≤ NG + 1 by omega) ha
    have : 1 ≤ 3 ^ D * (D + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  unfold SocleClosureW.time
  have h1 := Nat.mul_le_mul (show NA ≤ D + 1 by omega) (show SocleClosureW.extTime D + 5 ≤
    40 * 3 ^ D * (D + 1) ^ 2 by nlinarith)
  have h2 := Nat.mul_le_mul (le_refl (D + 1)) hr
  have e3 : 3 ^ D * (D + 1) ^ 2 * (D + 1) ≤ 3 ^ D * (D + 1) ^ 4 * (NG + 1) := by
    have : (D + 1) ^ 2 * (D + 1) ≤ (D + 1) ^ 4 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 3 ^ D * (D + 1) ^ 2 * (D + 1) ≤ 3 ^ D * (D + 1) ^ 4 := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ this
      _ ≤ 3 ^ D * (D + 1) ^ 4 * (NG + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e4 : (D + 1) * (3 ^ D * (D + 1) ^ 3 * (NG + 1)) = 3 ^ D * (D + 1) ^ 4 * (NG + 1) := by ring
  have e5 : 1 ≤ 3 ^ D * (D + 1) ^ 4 * (NG + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

/-- **The simplicity test costs `O(9^D D⁴ (|gens| + 1))`** (for `|Wb| ≤ D`). -/
theorem SocleSimpleW.time_le_poly {D NW NG : ℕ} (h : NW ≤ D) :
    SocleSimpleW.time D NW NG ≤ 429 * (3 ^ D) ^ 2 * (D + 1) ^ 4 * (NG + 1) := by
  have hIS := SocleInSpanW.time_le_poly (le_refl D)
  have hCL := SocleClosureW.time_le_poly (NG := NG) h
  set P := 3 ^ D with hPdef
  set E := D + 1 with hEdef
  set G := NG + 1 with hGdef
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
  have hE : 1 ≤ E := by omega
  have hG : 1 ≤ G := by omega
  have hE2 : E ≤ E ^ 2 := by nlinarith
  have hE24 : E ^ 2 ≤ E ^ 4 := Nat.pow_le_pow_right hE (by norm_num)
  have hm : SocleSimpleW.memTime D ≤ 28 * P * E ^ 2 := by
    unfold SocleSimpleW.memTime
    nlinarith
  have hc : SocleSimpleW.closTime D NW NG ≤ 132 * P * E ^ 4 * G := by
    unfold SocleSimpleW.closTime
    have : 1 ≤ P * E ^ 4 * G := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hu : D * (SocleSimpleW.uTime D + 2) ≤ 38 * P * E ^ 4 * G := by
    unfold SocleSimpleW.uTime
    have h1 := Nat.mul_le_mul (show D ≤ E by omega) (show SocleSimpleW.memTime D + 8 + 2 ≤
      38 * P * E ^ 2 by nlinarith)
    have h2 : E * (38 * P * E ^ 2) = 38 * P * (E * E ^ 2) := by ring
    have h3 : E * E ^ 2 ≤ E ^ 4 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right hE (by norm_num)
    have h4 : P * E ^ 4 ≤ P * E ^ 4 * G := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have ht : SocleSimpleW.tTime D NW NG + 2 ≤ 243 * P * E ^ 4 * G := by
    unfold SocleSimpleW.tTime SocleSimpleW.innerTime SocleSimpleW.inner2Time
    have : P * E ^ 2 ≤ P * E ^ 4 * G := by
      calc P * E ^ 2 ≤ P * E ^ 4 := Nat.mul_le_mul_left _ hE24
        _ ≤ P * E ^ 4 * G := Nat.le_mul_of_pos_right _ (by omega)
    have : 1 ≤ P * E ^ 4 * G := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  unfold SocleSimpleW.time
  have h1 := Nat.mul_le_mul_left P ht
  have h2 : P * (243 * P * E ^ 4 * G) = 243 * (P ^ 2 * E ^ 4 * G) := by ring
  have h3 : P * E ^ 4 * G ≤ P ^ 2 * E ^ 4 * G := by
    have : P ≤ P ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have h4 : P * E ^ 2 ≤ P ^ 2 * E ^ 4 * G := by
    calc P * E ^ 2 ≤ P * E ^ 4 * G := by
          calc P * E ^ 2 ≤ P * E ^ 4 := Nat.mul_le_mul_left _ hE24
            _ ≤ P * E ^ 4 * G := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := h3
  have h5 : E ≤ P ^ 2 * E ^ 4 * G := by
    have : 1 ≤ P ^ 2 * G := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : E ≤ E ^ 4 := by nlinarith
    nlinarith
  have h6 : 4 * D + 22 ≤ 26 * E := by omega
  nlinarith

/-- **One socle step costs `O(27^D D⁴ (|gens| + 1))`** (for `|Wb| ≤ D`). -/
theorem SocleStepW.time_le_poly {D NW NG : ℕ} (h : NW ≤ D) :
    SocleStepW.time D NW NG ≤ 490 * (3 ^ D) ^ 3 * (D + 1) ^ 4 * (NG + 1) := by
  have hs := SocleSimpleW.time_le_poly (NG := NG) h
  have hIS := SocleInSpanW.time_le_poly (le_refl D)
  set P := 3 ^ D with hPdef
  set E := D + 1 with hEdef
  set G := NG + 1 with hGdef
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
  have hE : 1 ≤ E := by omega
  have hG : 1 ≤ G := by omega
  have he : SocleStepW.extTime D ≤ 35 * P * E ^ 2 := by
    unfold SocleStepW.extTime SocleExtendW.time
    nlinarith
  have h1 : P * E ^ 2 ≤ P ^ 2 * E ^ 4 * G := by
    have : P ≤ P ^ 2 := by nlinarith
    have : E ^ 2 ≤ E ^ 4 := Nat.pow_le_pow_right hE (by norm_num)
    calc P * E ^ 2 ≤ P ^ 2 * E ^ 4 := Nat.mul_le_mul ‹_› this
      _ ≤ P ^ 2 * E ^ 4 * G := Nat.le_mul_of_pos_right _ (by omega)
  have h0 : 1 ≤ P ^ 2 * E ^ 4 * G := Nat.one_le_iff_ne_zero.2 (by positivity)
  have ht : SocleStepW.tTime D NW NG + 2 ≤ 475 * P ^ 2 * E ^ 4 * G := by
    unfold SocleStepW.tTime SocleStepW.simpTime
    nlinarith
  unfold SocleStepW.time
  have h2 := Nat.mul_le_mul_left P ht
  have h3 : P * (475 * P ^ 2 * E ^ 4 * G) = 475 * (P ^ 3 * E ^ 4 * G) := by ring
  have h4 : E ≤ P ^ 3 * E ^ 4 * G := by
    have : 1 ≤ P ^ 3 * G := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : E ≤ E ^ 4 := by simpa using Nat.pow_le_pow_right hE (show 1 ≤ 4 by norm_num)
    nlinarith
  have h5 : 4 * D + 11 ≤ 15 * E := by omega
  nlinarith

/-- **The socle chain costs `O(27^D D⁵ (|gens| + 1))`**: explicitly at most
`513 · 27^D · (D + 1)^5 · (|gens| + 1)` instructions. -/
theorem SocleChainW.time_le_poly (D NG : ℕ) :
    SocleChainW.time D NG ≤ 513 * 27 ^ D * (D + 1) ^ 5 * (NG + 1) := by
  have h27 : 27 ^ D = (3 ^ D) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h27]
  have hs := SocleStepW.time_le_poly (NG := NG) (le_refl D)
  set P := 3 ^ D with hPdef
  set E := D + 1 with hEdef
  set G := NG + 1 with hGdef
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
  have hE : 1 ≤ E := by omega
  have hG : 1 ≤ G := by omega
  have h0 : 1 ≤ P ^ 3 * E ^ 4 * G := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hst : SocleChainW.stepTime D NG + 6 ≤ 502 * P ^ 3 * E ^ 4 * G := by
    unfold SocleChainW.stepTime
    nlinarith
  unfold SocleChainW.time
  have h1 := Nat.mul_le_mul (show D ≤ E by omega) hst
  have h2 : E * (502 * P ^ 3 * E ^ 4 * G) = 502 * (P ^ 3 * E ^ 5 * G) := by ring
  have h3 : 1 ≤ P ^ 3 * E ^ 5 * G := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

/-- **The inverse of the adapted basis costs `O(3^D D³)`.** -/
theorem SocleBasisInvW.time_le_poly (D : ℕ) : SocleBasisInvW.time D ≤ 61 * 3 ^ D * (D + 1) ^ 3 := by
  have hCB := SocleCombW.time_le_poly (le_refl D)
  set P := 3 ^ D with hPdef
  set E := D + 1 with hEdef
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
  have hE : 1 ≤ E := by omega
  have ht : SocleBasisInvW.tTime D + 2 ≤ 37 * E ^ 2 := by
    unfold SocleBasisInvW.tTime
    nlinarith
  unfold SocleBasisInvW.time
  have h1 := Nat.mul_le_mul_left P ht
  have h2 : P * (SocleBasisInvW.tTime D + 2) + 7 ≤ 44 * P * E ^ 2 := by nlinarith
  have h3 := Nat.mul_le_mul (show D ≤ E by omega) h2
  have h4 : E * (44 * P * E ^ 2) = 44 * (P * E ^ 3) := by ring
  have h5 : 1 ≤ P * E ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h6 : E ≤ P * E ^ 3 := by
    have : E ≤ E ^ 3 := by simpa using Nat.pow_le_pow_right hE (show 1 ≤ 3 by norm_num)
    nlinarith
  nlinarith

/-- **The graded matrix costs `O(D³)`** (given the stored chain and `basisInv`). -/
theorem SocleGradedW.time_le_poly (D : ℕ) : SocleGradedW.time D ≤ 84 * (D + 1) ^ 3 := by
  have hm : SocleGradedW.mvTime D ≤ 16 * (D + 1) ^ 2 := by
    unfold SocleGradedW.mvTime
    have := SocleMatVecW.time_le_poly D
    have : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  unfold SocleGradedW.time
  nlinarith

end Bounds

end SingleExponentialLIP.WordRAM
