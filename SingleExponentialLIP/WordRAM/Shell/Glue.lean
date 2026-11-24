import SingleExponentialLIP.WordRAM.Machine.ShellCo
import SingleExponentialLIP.Algorithm.GlueF

/-!
# Gluing compact cosets on the word RAM (Lemma 5)

Lemma 5 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
(*Gluing specified pieces*) is implemented at Level F in `Algorithm/GlueF.lean`: the external
orthogonal sum (`extInl`, `extInr`, `extGram`, `extProd`), the colored cross-product records
(`pairRecords`), the descent of a filtered external coset through the addition map (`descendF`),
two-piece gluing (`glue2F`) and the fold over `k` pieces (`glueF`). This file gives word-RAM
(Level W) programs refining these functions exactly (the same outputs, on all inputs meeting the
representation predicates), for a point filter given by a `PointFilterCode` (Corollary 1, a
parameter), a membership program `MembershipCode` (generator pruning, Lemma 8) and the cited
normal form `SquareHNFCode` ([KB79], through `SpanBasisW`, Lemma 1).

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial
frontier `f` is written, every cell read is written first, results lie in `[f, frontier)` and may
share data below `f`. The hazard of shared cited outputs is respected: no cell reserved before a
call of a cited program (the point filter, `SpanBasisW`, `MatPruneW`) or of `RatSolveW`/`RelGLW`
is written after that call (arrays filled after such calls grow by copying, as in `SolveAllW`).

## Programs

* `ExtVecW` (16 registers): the embedded vector `(x, 0)` or `(0, x)` (`extSide`), entries shared
  with `x` and with a shared rational `0`.
* `ExtListW` (32 registers; `ExtVecW` in the bank `0, …, 15`): a list of embedded vectors.
* `ExtGramW` (24 registers): the external metric `extGram G` (`MatAt`), entries shared with `G`.
* `CrossW` (130 registers): the cross values `⟨x, y⟩_G` of two point lists (`crossValues`).
* `IdxOfW` (40 registers): the index of a rational in a list of rationals (`List.idxOf`).
* `RecordsW` (64 registers): the colored cross-product records (`pairRecords`, `RecordListAt`).
* `HalvesW` (32 registers): the two halves of a list of vectors of length `2 m`.
* `CoordsDW` (150 registers): the doubled coordinates of the vectors of a basis `B` in the source
  basis of the external product (the systems of `coordsIn`, solved by `RatSolveW`; zero on
  failure).
* `DescW` (210 registers): the descent core, the representative images `a' ((f₁ ⊕ f₂) z)` of the
  vectors of `B` and the descended generators `relGL B (descSrcF …)` before pruning.
* `FrontW` (180 registers): the inputs of the point filter, `extGram G`, `extGram G'`,
  `extProd C₁ C₂` and the two record lists.
* `Glue2W` (`zone K + 40` registers for `K : GlueCodes PF MO HO`, the called programs in the bank
  `0, …, zone K - 1`): two-piece gluing `glue2F` (`Glue2W.exec`): `FrontW`, the point filter, and
  on a surviving coset the integral basis `spanBasis (P₁ ++ P₂)` (`VecCatW`, `SpanBasisW`), `DescW`,
  the pruning `MatPruneW` and the coset record (`OptCosetAt`).
* `GlueFoldW` (`zone K + 70` registers; `Glue2W` in the bank `0, …, zone K + 39`): Lemma 5,
  `glueF` (`GlueFoldW.exec`), for pieces given as `VecListListAt` of `List.ofFn P`, `List.ofFn P'`
  and `OptCosetListAt` of `List.ofFn C`: the zero map and the empty point lists, then for each
  piece the gluing step (`Glue2W`; skipped on an empty accumulated coset, the empty coset for an
  empty piece) and the concatenation of the point lists (`VecCatW`).

The time and cell bounds are stated at the actual sizes and heights of the inputs and of the
intermediate values (`bitsVecs`, `bitsPts`, `bitsGLs`, `listBits`; the output of the point filter
enters through `tailTime`/`tailAlloc`, the accumulated cosets of the fold through `stepTime`,
`stepAlloc`, `restTime`, `allocUpTo`). `descendF` is not a rebase (its rank and ambient dimension
differ from those of the external coset), so `RebaseListW` does not apply; `DescW` refines it
exactly from the same `ratSolve` systems as `coordsIn`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace GlueW

open Algorithm

/-! ### Level F: entries of the embeddings -/

section LevelF

variable {n : ℕ}

/-- The embedding of a summand of the external sum: `(x, 0)` for `false`, `(0, x)` for `true`. -/
def extSide (b : Bool) (x : Vec n) : Vec (n + n) := cond b (extInr x) (extInl x)

/-- The entries of `(x, 0)`. -/
theorem extInl_val (x : Vec n) (j : Fin (n + n)) :
    extInl x j = if h : (j : ℕ) < n then x ⟨j, h⟩ else 0 := by
  rw [extInl_apply]
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, dite_eq_left (by simp)]
    rfl
  | right i =>
    rw [Fin.append_right, dite_eq_right (by simp)]
    rfl

/-- The entries of `(0, y)`. -/
theorem extInr_val (y : Vec n) (j : Fin (n + n)) :
    extInr y j = if h : (j : ℕ) < n then 0 else y ⟨j - n, by omega⟩ := by
  rw [extInr_apply]
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left, dite_eq_left (by simp)]
    rfl
  | right i =>
    rw [Fin.append_right, dite_eq_right (by simp)]
    congr 1
    ext
    simp

/-- The entries of the external metric `diag(G, G)`. -/
theorem extGram_val (G : Matrix (Fin n) (Fin n) ℚ) (i j : Fin (n + n)) :
    extGram G i j = if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then G ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else (if hj : (j : ℕ) < n then 0 else G ⟨i - n, by omega⟩ ⟨j - n, by omega⟩) := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [dite_eq_left (by simp), dite_eq_left (by simp)]
      simp only [extGram, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₁₁]
      rfl
    | right j =>
      rw [dite_eq_left (by simp), dite_eq_right (by simp)]
      simp only [extGram, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [dite_eq_right (by simp), dite_eq_left (by simp)]
      simp only [extGram, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    | right j =>
      rw [dite_eq_right (by simp), dite_eq_right (by simp)]
      simp only [extGram, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₂]
      congr 1 <;> ext <;> simp

/-! ### Level F: pairs of indices, cross values and records -/

section Pairs

variable {α β γ : Type*}

/-- `t < d₁ d₂` gives `t / d₂ < d₁`. -/
theorem pair_div_lt {d₁ d₂ t : ℕ} (ht : t < d₁ * d₂) : t / d₂ < d₁ :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)

/-- `t < d₁ d₂` gives `t % d₂ < d₂`. -/
theorem pair_mod_lt {d₁ d₂ t : ℕ} (ht : t < d₁ * d₂) : t % d₂ < d₂ :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at ht; exact Nat.not_lt_zero _ ht)

/-- The length of the ordered pairs. -/
theorem length_flatMap_map (g : α → β → γ) (l₁ : List α) (l₂ : List β) :
    (l₁.flatMap fun x => l₂.map (g x)).length = l₁.length * l₂.length := by
  rw [List.length_flatMap]
  simp only [List.length_map]
  induction l₁ with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- **The ordered pairs, by index**: the entry `t` of `l₁.flatMap (fun x => l₂.map (g x))` is
`g l₁[t / |l₂|] l₂[t % |l₂|]`. -/
theorem getElem_flatMap_map (g : α → β → γ) (l₂ : List β) :
    ∀ (l₁ : List α) (t : ℕ) (ht : t < l₁.length * l₂.length),
      (l₁.flatMap fun x => l₂.map (g x))[t]'(by rw [length_flatMap_map]; exact ht) =
        g (l₁[t / l₂.length]'(pair_div_lt ht)) (l₂[t % l₂.length]'(pair_mod_lt ht))
  | [], t, ht => by simp at ht
  | a :: l, t, ht => by
    have hpos : 0 < l₂.length := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.mul_zero] at ht; exact Nat.not_lt_zero _ ht
    simp only [List.flatMap_cons]
    by_cases htl : t < l₂.length
    · rw [List.getElem_append_left (by rw [List.length_map]; exact htl), List.getElem_map]
      have h₁ : t / l₂.length = 0 := Nat.div_eq_of_lt htl
      have h₂ : t % l₂.length = t := Nat.mod_eq_of_lt htl
      simp only [h₁, h₂, List.getElem_cons_zero]
    · have hlen : (l₂.map (g a)).length = l₂.length := List.length_map _
      have ht' : t - l₂.length < l.length * l₂.length := by
        rw [List.length_cons, Nat.succ_mul] at ht; omega
      rw [List.getElem_append_right (by rw [hlen]; omega)]
      have e : t - (l₂.map (g a)).length = t - l₂.length := by rw [hlen]
      simp only [e]
      rw [getElem_flatMap_map g l₂ l (t - l₂.length) ht']
      have h₁ : t / l₂.length = (t - l₂.length) / l₂.length + 1 := by
        rw [Nat.div_eq_sub_div hpos (by omega)]
      have h₂ : t % l₂.length = (t - l₂.length) % l₂.length := by
        rw [Nat.mod_eq_sub_mod (by omega)]
      simp only [h₁, h₂, List.getElem_cons_succ]

/-- The entries of the cross values, by index. -/
theorem crossValues_getD {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (P₁ P₂ : List (Vec n)) {t : ℕ}
    (ht : t < P₁.length * P₂.length) :
    (crossValues G P₁ P₂).getD t 0 =
      form G (P₁[t / P₂.length]'(pair_div_lt ht)) (P₂[t % P₂.length]'(pair_mod_lt ht)) := by
  have ht' : t < (crossValues G P₁ P₂).length := by
    rw [crossValues, length_flatMap_map]; exact ht
  rw [List.getD_eq_getElem _ _ ht']
  exact getElem_flatMap_map (fun x y => form G x y) P₂ P₁ t ht

/-- The number of cross values. -/
theorem length_crossValues {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (P₁ P₂ : List (Vec n)) :
    (crossValues G P₁ P₂).length = P₁.length * P₂.length := by
  rw [crossValues, length_flatMap_map]

/-- The first index of the pair `t = i d₂ + j`. -/
def pairI {d₁ d₂ : ℕ} (t : Fin (d₁ * d₂)) : Fin d₁ := ⟨t / d₂, pair_div_lt t.2⟩

/-- The second index of the pair `t = i d₂ + j`. -/
def pairJ {d₁ d₂ : ℕ} (t : Fin (d₁ * d₂)) : Fin d₂ := ⟨t % d₂, pair_mod_lt t.2⟩

/-- **The records written by `RecordsW`**: record `t` has the color `vals.idxOf vals[o + t]` and
the vectors `E₁ (t / d₂)`, `E₂ (t % d₂)`. -/
def recF {k d₁ d₂ : ℕ} (E₁ : Fin d₁ → Vec k) (E₂ : Fin d₂ → Vec k) (vals : List ℚ) (o : ℕ)
    (t : Fin (d₁ * d₂)) : Record k :=
  (vals.idxOf (vals.getD (o + t) 0), [E₁ (pairI t), E₂ (pairJ t)])

/-- **The cross-product records by index** (`pairRecords` as `List.ofFn`): with the cross values
`form G x y` at the positions `o + t` of the value list, the records of `RecordsW` for the embedded
point lists are `pairRecords G vals P₁ P₂`. -/
theorem pairRecords_eq_ofFn {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (vals : List ℚ)
    (P₁ P₂ : List (Vec n)) (o : ℕ)
    (hv : ∀ t (ht : t < P₁.length * P₂.length), vals.getD (o + t) 0 =
      form G (P₁[t / P₂.length]'(pair_div_lt ht)) (P₂[t % P₂.length]'(pair_mod_lt ht))) :
    pairRecords G vals P₁ P₂ =
      List.ofFn (recF (fun i => extInl (P₁.get i)) (fun j => extInr (P₂.get j)) vals o) := by
  have hlen : (pairRecords G vals P₁ P₂).length = P₁.length * P₂.length :=
    length_pairRecords G vals P₁ P₂
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun t h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  have ht : t < P₁.length * P₂.length := by rw [← hlen]; exact h₁
  have e := getElem_flatMap_map (fun x y => (vals.idxOf (form G x y), [extInl x, extInr y])) P₂ P₁
    t ht
  simp only [pairRecords]
  rw [e, recF, hv t ht]
  rfl

end Pairs

/-- **One more element of the scanned prefix** for `List.idxOf`: the index in `l.take (k + 1)`
from the index in `l.take k` and the test of `l[k]`. -/
theorem idxOf_take_succ {l : List ℚ} {q : ℚ} {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).idxOf q =
      if (l.take k).idxOf q = k then (if l.getD k 0 = q then k else k + 1)
      else (l.take k).idxOf q := by
  have hlen : (l.take k).length = k := by rw [List.length_take]; omega
  rw [List.take_succ_eq_append_getElem hk, List.getD_eq_getElem _ _ hk]
  by_cases hmem : q ∈ l.take k
  · have hlt : (l.take k).idxOf q < k := by
      have := List.idxOf_lt_length_iff.2 hmem
      rw [hlen] at this
      exact this
    rw [List.idxOf_append_of_mem hmem, ite_eq_right (by omega)]
  · have heq : (l.take k).idxOf q = k := by rw [List.idxOf_eq_length hmem, hlen]
    rw [List.idxOf_append_of_notMem hmem, heq, hlen, ite_eq_left rfl, List.idxOf_cons]
    by_cases hq : l[k] = q
    · simp [hq]
    · simp [hq]

/-! ### Level F: the descent as column combinations -/

section Descent

open Cslib.LinearAlgebra

variable {n n' : ℕ}

/-- The halves `extFst (R k)`, then `extSnd (R k)`, of a family of vectors of the external sum. -/
def halves {D m : ℕ} (R : Fin D → Vec (m + m)) : Fin (D + D) → Vec m :=
  Fin.append (fun k => extFst (R k)) (fun k => extSnd (R k))

/-- **The descent as a column combination**: `glueApply C₁ C₂ (extAdd ∘ R) y` is the combination of
the halves of `R` with the doubled coordinates `(c, c)` of `y` in `src₁ ++ src₂`. -/
theorem glueApply_eq_halves (C₁ C₂ : CosetF n n') {m : ℕ} (R : Fin (C₁.d + C₂.d) → Vec (m + m))
    (y : Vec n) :
    glueApply C₁ C₂ (fun k => extAdd (R k)) y =
      ∑ t, Fin.append (glueCoords C₁ C₂ y) (glueCoords C₁ C₂ y) t • halves R t := by
  rw [glueApply]
  conv_rhs => rw [Fin.sum_univ_add]
  simp only [halves, Fin.append_left, Fin.append_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [extAdd_apply, smul_add]

/-- The coordinates used by the descent, from the solution of the coordinate system. -/
theorem glueCoords_eq (C₁ C₂ : CosetF n n') (y : Vec n) :
    glueCoords C₁ C₂ y = fun k =>
      ((ratSolve (coordSys (Fin.append C₁.src C₂.src) y)).solution.map
        fun s (k : Fin (C₁.d + C₂.d)) => s.getD k 0).getD 0 k := rfl

/-- The coordinates of `y` in a family `S`, `0` when `y` is outside the span. -/
def coordsOr {D m : ℕ} (S : Fin D → Vec m) (y : Vec m) : Fin D → ℚ := (coordsIn S y).getD 0

/-- `glueCoords` is `coordsOr` for the concatenated bases. -/
theorem glueCoords_eq_coordsOr (C₁ C₂ : CosetF n n') (y : Vec n) :
    glueCoords C₁ C₂ y = coordsOr (Fin.append C₁.src C₂.src) y := rfl

/-- `coordsOr` from a solution. -/
theorem coordsOr_of_some {D m : ℕ} {S : Fin D → Vec m} {y : Vec m} {s : List ℚ}
    (h : (ratSolve (coordSys S y)).solution = some s) :
    coordsOr S y = fun k : Fin D => s.getD k 0 := by
  rw [coordsOr, coordsIn_eq_map_solution, h]
  rfl

/-- `coordsOr` without a solution. -/
theorem coordsOr_of_none {D m : ℕ} {S : Fin D → Vec m} {y : Vec m}
    (h : (ratSolve (coordSys S y)).solution = none) : coordsOr S y = 0 := by
  rw [coordsOr, coordsIn_eq_map_solution, h]
  rfl

/-- The coset with the reference basis as representative images (on the source side): its images
are the source images `g (src i)`. -/
abbrev srcCoset (C : CosetF n n') : CosetF n n := ⟨C.d, C.src, C.src, C.gens⟩

/-- The source images of a coset are the images of `srcCoset`. -/
theorem srcImage_eq_image_srcCoset (C : CosetF n n') (g : GL (Fin C.d) ℤ) :
    C.srcImage g = (srcCoset C).image g := rfl

/-- The entries of the halves. -/
theorem halves_val {D m : ℕ} (R : Fin D → Vec (m + m)) (q : Fin (D + D)) (i : Fin m) :
    halves R q i = if h : (q : ℕ) < D then R ⟨q, h⟩ (Fin.castAdd m i)
      else R ⟨q - D, by omega⟩ (Fin.natAdd m i) := by
  induction q using Fin.addCases with
  | left q =>
    rw [dite_eq_left (by simp)]
    simp only [halves, Fin.append_left, extFst_apply]
    rfl
  | right q =>
    rw [dite_eq_right (by simp)]
    simp only [halves, Fin.append_right, extSnd_apply]
    congr 2
    ext
    simp

end Descent

end LevelF

/-! ### `ExtVecW`: one embedded vector -/

namespace ExtVecW

/-- The address of the vector `x` (`VecAt`; preserved). -/
abbrev px : Fin 16 := 0
/-- The address of the shared rational `0` (preserved). -/
abbrev zp : Fin 16 := 1
/-- The side: `0` for `(x, 0)`, `1` for `(0, x)` (preserved). -/
abbrev side : Fin 16 := 2
/-- The frontier. -/
abbrev frontier : Fin 16 := 3
/-- The result: the address of the embedded vector, the initial frontier. -/
abbrev res : Fin 16 := 4
/-- The length `n` of `x`. -/
abbrev nn : Fin 16 := 5
/-- `2 n`. -/
abbrev n2 : Fin 16 := 6
/-- The counter. -/
abbrev j : Fin 16 := 7
/-- Constant one. -/
abbrev one : Fin 16 := 8
/-- Constant zero. -/
abbrev zero : Fin 16 := 9
/-- `px + 1`: the pointer array of `x`. -/
abbrev pb : Fin 16 := 10
/-- `res + 1`: the pointer array of the result. -/
abbrev ob : Fin 16 := 11
/-- Scratch. -/
abbrev t : Fin 16 := 12
/-- Scratch address. -/
abbrev a : Fin 16 := 13

/-- One entry pointer: a pointer of `x` or the pointer to `0`. -/
def body : Code .standard 16 := ram[
  if side = zero then [
    if j < nn then [ t ← pb + j; t ← *t ] else [ t ← zp ]
  ] else [
    if j < nn then [ t ← zp ] else [ t ← j - nn; t ← pb + t; t ← *t ]
  ];
  a ← ob + j; *a ← t; j ← j + one ]

/-- **The embedded vector**: the length cell `2 n`, then the `2 n` entry pointers. -/
def program : Code .standard 16 := ram[
  one ← #1; zero ← #0; nn ← *px; n2 ← nn + nn; res ← frontier; *res ← n2;
  pb ← px + one; ob ← res + one; j ← #0;
  while j < n2 do [ ⟪body⟫ ];
  frontier ← ob + n2 ]

/-- The instruction bound for vectors of length `n`. -/
def time (n : ℕ) : ℕ := (n + n) * 12 + 14

/-- The cells allocated: the embedded vector. -/
def alloc (n : ℕ) : ℕ := n + n + 1

/-- The pointer in the cell `j` of the embedded vector of the vector at `p`, for the side `b` and
the shared `0` at `z`. -/
def ptr (m : ℕ → ℕ) (p z n : ℕ) (b : Bool) (j : ℕ) : ℕ :=
  cond b (if j < n then z else m (p + 1 + (j - n))) (if j < n then m (p + 1 + j) else z)

/-- `ptr` reads only the pointer array of the vector. -/
theorem ptr_congr {m m' : ℕ → ℕ} {p z n f : ℕ} {b : Bool} (hm : ∀ a < f, m' a = m a)
    (hp : p + n < f) {j : ℕ} (hj : j < n + n) : ptr m' p z n b j = ptr m p z n b j := by
  unfold ptr
  cases b with
  | false =>
    simp only [Bool.cond_false]
    split_ifs with h
    · exact hm _ (by omega)
    · rfl
  | true =>
    simp only [Bool.cond_true]
    split_ifs with h
    · rfl
    · exact hm _ (by omega)

/-- **The embedded vector in memory.** The cells written by `ExtVecW` for a vector `x` at `p`
(`VecAt`) and the shared `0` at `z` form the vector `extSide b x`. -/
theorem vecAt_extSide {w : ℕ} {m₀ m : ℕ → ℕ} {p z f F F' n : ℕ} {b : Bool} {x : Vec n}
    (hx : VecAt w m₀ p x f) (hz : RatAt w m₀ z 0 f) (hm : ∀ a < f, m a = m₀ a)
    (h0 : m F = n + n) (hc : ∀ j < n + n, m (F + 1 + j) = ptr m₀ p z n b j) (hF : F + n + n < F')
    (hfF : f ≤ F') : VecAt w m F (extSide b x) F' := by
  obtain ⟨hp, hn, hent⟩ := hx
  refine ⟨by omega, h0, fun j => ?_⟩
  rw [hc j j.2]
  have hz' : RatAt w m z 0 F' := (hz.mono_mem hm).mono hfF
  cases b with
  | false =>
    simp only [extSide, Bool.cond_false, extInl_val, ptr]
    split_ifs with h
    · exact ((hent ⟨j, h⟩).mono_mem hm).mono hfF
    · exact hz'
  | true =>
    simp only [extSide, Bool.cond_true, extInr_val, ptr]
    split_ifs with h
    · exact hz'
    · have e : p + 1 + ((j : ℕ) - n) = p + 1 + ((⟨(j : ℕ) - n, by omega⟩ : Fin n) : ℕ) := rfl
      rw [e]
      exact ((hent ⟨(j : ℕ) - n, by omega⟩).mono_mem hm).mono hfF

/-- The invariant of the loop after `j` entries. -/
def Inv (x : Data 16) (n f : ℕ) (b : Bool) (k : ℕ) (y : Data 16) : Prop :=
  y.regs px = x.regs px ∧ y.regs zp = x.regs zp ∧ y.regs side = x.regs side ∧
    y.regs side = cond b 1 0 ∧ y.regs res = f ∧ y.regs nn = n ∧ y.regs n2 = n + n ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs pb = x.regs px + 1 ∧ y.regs ob = f + 1 ∧
    y.regs frontier = f ∧ y.mem f = n + n ∧ (∀ a < f, y.mem a = x.mem a) ∧
    ∀ j' < k, y.mem (f + 1 + j') = ptr x.mem (x.regs px) (x.regs zp) n b j'

/-- **One entry.** -/
theorem body_step {w : ℕ} {x : Data 16} {n f : ℕ} {b : Bool} (hp : x.regs px + n < f)
    (hfit : Fits w (f + n + n + 1)) (y : Data 16) (hy : Inv x n f b (y.regs j) y)
    (hlt : y.regs j < n + n) :
    ∃ z, ExecWithin w body y z 10 ∧ Inv x n f b (y.regs j + 1) z ∧ z.regs j = y.regs j + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs j = k := ⟨_, rfl⟩
  rw [hk] at hlt ⊢
  rw [hk] at hy
  obtain ⟨g_px, g_zp, g_side, g_sideb, g_res, g_nn, g_n2, g_one, g_zero, g_pb, g_ob, g_fr, g_f,
    g_mem, g_cells⟩ := hy
  have f₁ : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f₂ : Fits w (k + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (x.regs px + 1 + k) := hfit.of_le (by omega)
  have f₄ : Fits w (x.regs px + 1 + (k - n)) := hfit.of_le (by omega)
  have f₅ : Fits w (k - n) := hfit.of_le (by omega)
  have hrd₁ : k < n → y.mem (x.regs px + 1 + k) = x.mem (x.regs px + 1 + k) :=
    fun h => g_mem _ (by omega)
  have hrd₂ : ¬k < n → y.mem (x.regs px + 1 + (k - n)) = x.mem (x.regs px + 1 + (k - n)) :=
    fun h => g_mem _ (by omega)
  cases b with
  | false =>
    by_cases hkn : k < n
    · unfold body
      wram_exec [g_sideb, g_zero, hk, g_nn, hkn, g_pb, hrd₁ hkn, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_px], by wram_simp [g_zp], by wram_simp [g_side],
        by wram_simp [g_sideb], by wram_simp [g_res], by wram_simp [g_nn], by wram_simp [g_n2],
        by wram_simp [g_one], by wram_simp [g_zero], by wram_simp [g_pb], by wram_simp [g_ob],
        by wram_simp [g_fr], ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
      · wram_simp; exact g_f
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
        · wram_simp; exact g_cells j' hj''
        · subst hj''; wram_simp; simp [ptr, hkn]
    · unfold body
      wram_exec [g_sideb, g_zero, hk, g_nn, hkn, g_zp, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_px], by wram_simp [g_zp], by wram_simp [g_side],
        by wram_simp [g_sideb], by wram_simp [g_res], by wram_simp [g_nn], by wram_simp [g_n2],
        by wram_simp [g_one], by wram_simp [g_zero], by wram_simp [g_pb], by wram_simp [g_ob],
        by wram_simp [g_fr], ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
      · wram_simp; exact g_f
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
        · wram_simp; exact g_cells j' hj''
        · subst hj''; wram_simp; simp [ptr, hkn]
  | true =>
    by_cases hkn : k < n
    · unfold body
      wram_exec [g_sideb, g_zero, hk, g_nn, hkn, g_zp, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_px], by wram_simp [g_zp], by wram_simp [g_side],
        by wram_simp [g_sideb], by wram_simp [g_res], by wram_simp [g_nn], by wram_simp [g_n2],
        by wram_simp [g_one], by wram_simp [g_zero], by wram_simp [g_pb], by wram_simp [g_ob],
        by wram_simp [g_fr], ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
      · wram_simp; exact g_f
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
        · wram_simp; exact g_cells j' hj''
        · subst hj''; wram_simp; simp [ptr, hkn]
    · unfold body
      wram_exec [g_sideb, g_zero, hk, g_nn, hkn, g_pb, hrd₂ hkn, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_px], by wram_simp [g_zp], by wram_simp [g_side],
        by wram_simp [g_sideb], by wram_simp [g_res], by wram_simp [g_nn], by wram_simp [g_n2],
        by wram_simp [g_one], by wram_simp [g_zero], by wram_simp [g_pb], by wram_simp [g_ob],
        by wram_simp [g_fr], ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
      · wram_simp; exact g_f
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
        · wram_simp; exact g_cells j' hj''
        · subst hj''; wram_simp; simp [ptr, hkn]

/-- **The embedded vector** (cells). For a vector of length `n` at `px` (its length cell holds
`n`, its pointer array lies below `f`), the side `b` in `side` and `f + 2 n + 1` fitting a word,
the program writes at `f` the length `2 n` and the `2 n` pointers `ptr` of `extSide b x` (pointers
of `x` and the pointer in `zp`), leaves `f` in `res` and sets the frontier to `f + 2 n + 1`. Memory
below `f` and the registers `px`, `zp`, `side` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {n f : ℕ} {b : Bool} (hf : x.regs frontier = f)
    (hn : x.mem (x.regs px) = n) (hp : x.regs px + n < f) (hside : x.regs side = cond b 1 0)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      y.regs frontier = f + alloc n ∧ y.mem f = n + n ∧
      (∀ j < n + n, y.mem (f + 1 + j) = ptr x.mem (x.regs px) (x.regs zp) n b j) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs px = x.regs px ∧ y.regs zp = x.regs zp ∧
      y.regs side = x.regs side := by
  have hal : alloc n = n + n + 1 := rfl
  rw [hal] at hfit
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hpx1 : Fits w (x.regs px + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hnn : Fits w (n + n) := hfit.of_le (by omega)
  have hfn : Fits w (f + 1 + (n + n)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hn, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have hj₀ : y₀.regs j = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv x n f b (y₀.regs j) y₀ := by
    rw [hj₀]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hside], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hf], by wram_simp, fun a ha => by wram_simp,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := j) (limit := n2) (N := n + n)
    (body := body) (Inv x n f b) (fun y hy => hy.2.2.2.2.2.2.1) (body_step hp (hfit.of_le (by omega)))
    (by rw [hj₀]; exact Nat.zero_le _) hI₀
  rw [hj₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_px, g_zp, g_side, -, g_res, -, g_n2, -, -, -, g_ob, -, g_f, g_mem, g_cells⟩ := hI₁
  wram_exec [g_ob, g_n2]
  refine ⟨by unfold time; omega, by wram_simp [g_res], by wram_simp; omega, by wram_simp [g_f],
    fun j' hj' => by wram_simp; exact g_cells j' hj', fun a ha => by wram_simp; exact g_mem a ha,
    by wram_simp [g_px], by wram_simp [g_zp], by wram_simp [g_side]⟩

/-- **The embedded vector on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {n f : ℕ}
    {b : Bool} (hf : x.regs (g frontier) = f) (hn : x.mem (x.regs (g px)) = n)
    (hp : x.regs (g px) + n < f) (hside : x.regs (g side) = cond b 1 0)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + alloc n ∧ y.mem f = n + n ∧
      (∀ j < n + n, y.mem (f + 1 + j) = ptr x.mem (x.regs (g px)) (x.regs (g zp)) n b j) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g zp) = x.regs (g zp) ∧ y.regs (g side) = x.regs (g side) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hp hside hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ExtVecW

/-! ### `ExtListW`: a list of embedded vectors -/

namespace ExtListW

/-- Bank register `ExtVecW.px`. -/
abbrev ePx : Fin 32 := 0
/-- Bank register `ExtVecW.zp`. -/
abbrev eZp : Fin 32 := 1
/-- Bank register `ExtVecW.side`. -/
abbrev eSide : Fin 32 := 2
/-- Bank register `ExtVecW.frontier`. -/
abbrev eFrontier : Fin 32 := 3
/-- Bank register `ExtVecW.res`. -/
abbrev eRes : Fin 32 := 4
/-- The address of the list `V` (`VecListAt`; preserved). -/
abbrev pv : Fin 32 := 16
/-- The address of the shared rational `0` (preserved). -/
abbrev zp : Fin 32 := 17
/-- The side (preserved). -/
abbrev side : Fin 32 := 18
/-- The frontier. -/
abbrev frontier : Fin 32 := 19
/-- The result: the address of the list of embedded vectors, the initial frontier. -/
abbrev res : Fin 32 := 20
/-- The number `d` of vectors. -/
abbrev dd : Fin 32 := 21
/-- Their length `n`. -/
abbrev nn : Fin 32 := 22
/-- The counter. -/
abbrev kk : Fin 32 := 23
/-- Constant one. -/
abbrev one : Fin 32 := 24
/-- Constant two. -/
abbrev two : Fin 32 := 25
/-- Scratch. -/
abbrev t : Fin 32 := 26
/-- Scratch address. -/
abbrev a : Fin 32 := 27

/-- The bank of `ExtVecW`. -/
abbrev bank : Fin 16 → Fin 32 := natBank (by norm_num)

/-- Vector `k`: `ExtVecW` at the frontier, and its address in the cell `res + 2 + k`. -/
def body : Code .standard 32 := ram[
  t ← pv + two; t ← t + kk; t ← *t; ePx ← t; eZp ← zp; eSide ← side; eFrontier ← frontier;
  ⟪ExtVecW.program.rename bank⟫;
  a ← res + two; a ← a + kk; t ← eRes; *a ← t; frontier ← eFrontier; kk ← kk + one ]

/-- **The list of embedded vectors**: the header `d, 2 n`, `d` pointer cells, then the vectors. -/
def program : Code .standard 32 := ram[
  one ← #1; two ← #2; dd ← *pv; t ← pv + one; nn ← *t; t ← nn + nn;
  res ← frontier; *res ← dd; a ← res + one; *a ← t; a ← res + two; frontier ← a + dd;
  kk ← #0; while kk < dd do [ ⟪body⟫ ] ]

/-- The instruction bound for `d` vectors of length `n`. -/
def time (d n : ℕ) : ℕ := d * (ExtVecW.time n + 18) + 30

/-- The cells allocated. -/
def alloc (d n : ℕ) : ℕ := 2 + d + d * ExtVecW.alloc n

/-- The invariant of the loop after `k` vectors. -/
def Inv (x : Data 32) (d n f : ℕ) (b : Bool) (k : ℕ) (y : Data 32) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs zp = x.regs zp ∧ y.regs side = x.regs side ∧
    y.regs side = cond b 1 0 ∧ y.regs res = f ∧ y.regs dd = d ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs frontier = f + 2 + d + k * ExtVecW.alloc n ∧
    (∀ a < f, y.mem a = x.mem a) ∧ y.mem f = d ∧ y.mem (f + 1) = n + n ∧
    ∀ k' < k, y.mem (f + 2 + k') = f + 2 + d + k' * ExtVecW.alloc n ∧
      y.mem (f + 2 + d + k' * ExtVecW.alloc n) = n + n ∧
      ∀ j < n + n, y.mem (f + 2 + d + k' * ExtVecW.alloc n + 1 + j) =
        ExtVecW.ptr x.mem (x.mem (x.regs pv + 2 + k')) (x.regs zp) n b j

/-- **One vector.** -/
theorem body_step {w : ℕ} {x : Data 32} {d n f : ℕ} {V : Fin d → Vec n} {b : Bool}
    (hV : VecListAt w x.mem (x.regs pv) V f) (hfit : Fits w (f + alloc d n)) (y : Data 32)
    (hy : Inv x d n f b (y.regs kk) y) (hlt : y.regs kk < d) :
    ∃ z, ExecWithin w body y z (ExtVecW.time n + 16) ∧ Inv x d n f b (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨g_pv, g_zp, g_side, g_sideb, g_res, g_dd, g_one, g_two, g_fr, g_mem, g_f0, g_f1,
    g_cells⟩ := hy
  obtain ⟨hpb, -, -, hVv⟩ := hV
  obtain ⟨S, hS⟩ : ∃ S, ExtVecW.alloc n = S := ⟨_, rfl⟩
  rw [hS] at g_fr g_cells
  have hal : alloc d n = 2 + d + d * S := by rw [alloc, hS]
  have hSn : S = n + n + 1 := by rw [← hS]; rfl
  have hkS : (k + 1) * S ≤ d * S := Nat.mul_le_mul_right _ hlt
  have hkS' : (k + 1) * S = k * S + S := Nat.succ_mul _ _
  have hVk := hVv ⟨k, hlt⟩
  obtain ⟨hVp, hVn, -⟩ := hVk
  obtain ⟨p, hp⟩ : ∃ p, x.mem (x.regs pv + 2 + k) = p := ⟨_, rfl⟩
  simp only [hp] at hVp hVn
  have f₁ : Fits w (x.regs pv + 2 + k) := hfit.of_le (by omega)
  have f₂ : Fits w (x.regs pv + 2) := hfit.of_le (by omega)
  have hrd : y.mem (x.regs pv + 2 + k) = p := by rw [g_mem _ (by omega), hp]
  obtain ⟨F, hF⟩ : ∃ F, f + 2 + d + k * S = F := ⟨_, rfl⟩
  rw [hF] at g_fr
  unfold body
  wram_exec [g_pv, g_two, hk, hrd, g_zp, g_side, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 32, 16 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr ht
    have n₁ : r ≠ ePx := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ eZp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ eSide := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ eFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have e₁ : x₁.regs ePx = p := by subst hx₁; wram_simp
  have e₂ : x₁.regs eZp = x.regs zp := by subst hx₁; wram_simp [g_zp]
  have e₃ : x₁.regs eSide = cond b 1 0 := by
    subst hx₁; wram_simp; rw [← g_side]; exact g_sideb
  have e₄ : x₁.regs eFrontier = F := by subst hx₁; wram_simp [g_fr]
  have hxm : x₁.mem p = n := by rw [em₁, g_mem _ (by omega), hVn]
  wram_call (ExtVecW.exec (x₁.comap bank) (n := n) (f := F) (b := b)
      (by show x₁.regs eFrontier = F; exact e₄)
      (by show x₁.mem (x₁.regs ePx) = n; rw [e₁]; exact hxm)
      (by show x₁.regs ePx + n < F; rw [e₁]; omega)
      (by show x₁.regs eSide = cond b 1 0; exact e₃)
      (hfit.of_le (by rw [hal, hS]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hfr₁, h0₁, hc₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs eRes = F := hres₁
  have hfr₁' : y₁.regs eFrontier = F + S := by rw [← hS]; exact hfr₁
  have h0₁' : y₁.mem F = n + n := h0₁
  have hc₁' : ∀ j < n + n, y₁.mem (F + 1 + j) =
      ExtVecW.ptr x.mem p (x.regs zp) n b j := by
    intro j hj
    have h' : y₁.mem (F + 1 + j) = ExtVecW.ptr x₁.mem p (x.regs zp) n b j := by
      rw [← e₁, ← e₂]; exact hc₁ j hj
    rw [h']
    exact ExtVecW.ptr_congr (f := f) (fun a ha => by rw [em₁, g_mem a ha]) hVp hj
  have hmem₁' : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ r : Fin 32, 16 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr ht => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr ht]
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide) (by decide), g_res]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), g_two]
  have y₁kk : y₁.regs kk = k := by rw [k₁ kk (by decide) (by decide), hk]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have f₃ : Fits w (f + 2 + k) := hfit.of_le (by omega)
  have f₄ : Fits w (f + 2) := hfit.of_le (by omega)
  have f₅ : Fits w (k + 1) := hfit.of_le (by omega)
  wram_exec [y₁res, y₁two, y₁kk, hres₁', hfr₁', y₁one]
  refine ⟨⟨?_, ?_, ?_, ?_, by wram_simp [y₁res], ?_, by wram_simp [y₁one], by wram_simp [y₁two],
    by wram_simp; rw [hS, hkS']; omega, fun a ha => ?_, ?_, ?_, fun k' hk' => ?_⟩,
    by wram_simp [y₁kk]⟩
  · wram_simp; rw [k₁ pv (by decide) (by decide), g_pv]
  · wram_simp; rw [k₁ zp (by decide) (by decide), g_zp]
  · wram_simp; rw [k₁ side (by decide) (by decide), g_side]
  · wram_simp; rw [k₁ side (by decide) (by decide), g_sideb]
  · wram_simp; rw [k₁ dd (by decide) (by decide), g_dd]
  · wram_simp; rw [hmem₁' a (by omega), g_mem a ha]
  · wram_simp; rw [hmem₁' f (by omega), g_f0]
  · wram_simp; rw [hmem₁' (f + 1) (by omega), g_f1]
  · rw [hS]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk'' | hk''
    · obtain ⟨c₁, c₂, c₃⟩ := g_cells k' hk''
      have hk'S : (k' + 1) * S ≤ k * S := Nat.mul_le_mul_right _ hk''
      have hk'S' : (k' + 1) * S = k' * S + S := Nat.succ_mul _ _
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · wram_simp; rw [hmem₁' _ (by omega), c₁]
      · wram_simp; rw [hmem₁' _ (by omega), c₂]
      · wram_simp; rw [hmem₁' _ (by omega), c₃ j hj]
    · subst hk''
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · wram_simp; omega
      · wram_simp; rw [hF]; exact h0₁'
      · wram_simp; rw [hF, hc₁' j hj, hp]

/-- **The list of embedded vectors** (refines `fun k => extSide b (V k)`). For a list `V` of `d`
vectors of length `n` at `pv` (`VecListAt`) and the rational `0` at `zp` below the frontier `f`,
the side `b` in `side` and `f + alloc d n` fitting a word, the program writes the list of the
embedded vectors `extSide b (V k)` (`VecListAt`, entries shared with `V` and `0`) at `f`, leaves `f`
in `res` and sets the frontier to `f + alloc d n`, within `time d n` instructions. Memory below `f`
and the registers `pv`, `zp`, `side` are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {d n f : ℕ} {V : Fin d → Vec n} {b : Bool}
    (hf : x.regs frontier = f) (hV : VecListAt w x.mem (x.regs pv) V f)
    (hz : RatAt w x.mem (x.regs zp) 0 f) (hside : x.regs side = cond b 1 0) (hn2 : n + n ≤ f)
    (hfit : Fits w (f + alloc d n)) :
    ∃ y, ExecWithin w program x y (time d n) ∧ y.regs res = f ∧
      VecListAt w y.mem f (fun k => extSide b (V k)) (y.regs frontier) ∧
      y.regs frontier = f + alloc d n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pv = x.regs pv ∧ y.regs zp = x.regs zp ∧ y.regs side = x.regs side := by
  obtain ⟨hpb, hpd, hpn, hVv⟩ := hV
  obtain ⟨S, hS⟩ : ∃ S, ExtVecW.alloc n = S := ⟨_, rfl⟩
  have hal : alloc d n = 2 + d + d * S := by rw [alloc, hS]
  rw [hal] at hfit
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hpv1 : Fits w (x.regs pv + 1) := hfit.of_le (by omega)
  have hnn : Fits w (n + n) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hfd : Fits w (f + 2 + d) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpd, hpn, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs kk = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv x d n f b (y₀.regs kk) y₀ := by
    rw [hk₀]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hside], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp; omega, fun a ha => by wram_simp,
      by wram_simp, by wram_simp, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  have hV' : VecListAt w x.mem (x.regs pv) V f := ⟨hpb, hpd, hpn, hVv⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := kk) (limit := dd) (N := d)
    (body := body) (Inv x d n f b) (fun y hy => hy.2.2.2.2.2.1)
    (body_step hV' (by rw [hal]; exact hfit)) (by rw [hk₀]; exact Nat.zero_le _) hI₀
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_pv, g_zp, g_side, -, g_res, -, -, -, g_fr, g_mem, g_f0, g_f1, g_cells⟩ := hI₁
  rw [hS] at g_fr g_cells
  have hSn : S = n + n + 1 := by rw [← hS]; rfl
  have hT : d * (ExtVecW.time n + 16 + 2) = d * (ExtVecW.time n + 18) := by ring
  refine ⟨by unfold time; omega, g_res, ⟨by omega, g_f0, g_f1, fun k' => ?_⟩,
    by rw [g_fr, hal]; omega,
    g_mem, g_pv, g_zp, g_side⟩
  obtain ⟨c₁, c₂, c₃⟩ := g_cells k' k'.2
  have hk'S : ((k' : ℕ) + 1) * S ≤ d * S := Nat.mul_le_mul_right _ k'.2
  have hk'S' : ((k' : ℕ) + 1) * S = k' * S + S := Nat.succ_mul _ _
  rw [c₁]
  exact ExtVecW.vecAt_extSide (hVv k') hz g_mem c₂ c₃ (by omega) (by omega)

/-- **The list of embedded vectors on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 32 → Fin r) (hg : g.Injective) (x : Data r) {d n f : ℕ}
    {V : Fin d → Vec n} {b : Bool} (hf : x.regs (g frontier) = f)
    (hV : VecListAt w x.mem (x.regs (g pv)) V f) (hz : RatAt w x.mem (x.regs (g zp)) 0 f)
    (hside : x.regs (g side) = cond b 1 0) (hn2 : n + n ≤ f) (hfit : Fits w (f + alloc d n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d n) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (fun k => extSide b (V k)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc d n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g zp) = x.regs (g zp) ∧
      y.regs (g side) = x.regs (g side) ∧ ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hV hz hside hn2 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ExtListW

/-! ### `ExtGramW`: the external metric `diag(G, G)` -/

namespace ExtGramW

/-- The address of `G` (`MatAt`; preserved). -/
abbrev pg : Fin 24 := 0
/-- The address of the shared rational `0` (preserved). -/
abbrev zp : Fin 24 := 1
/-- The frontier. -/
abbrev frontier : Fin 24 := 2
/-- The result: the address of `diag(G, G)`, the initial frontier. -/
abbrev res : Fin 24 := 3
/-- The dimension `n`. -/
abbrev nn : Fin 24 := 4
/-- `2 n`. -/
abbrev n2 : Fin 24 := 5
/-- `(2 n)²`. -/
abbrev nsq : Fin 24 := 6
/-- The counter (the cell). -/
abbrev e : Fin 24 := 7
/-- The row of the cell. -/
abbrev i : Fin 24 := 8
/-- The column of the cell. -/
abbrev j : Fin 24 := 9
/-- Scratch. -/
abbrev t : Fin 24 := 10
/-- Scratch. -/
abbrev u : Fin 24 := 11
/-- Scratch. -/
abbrev v : Fin 24 := 12
/-- Constant one. -/
abbrev one : Fin 24 := 13
/-- Constant two. -/
abbrev two : Fin 24 := 14
/-- `res + 2`: the entry pointers of the result. -/
abbrev ob : Fin 24 := 15
/-- `pg + 2`: the entry pointers of `G`. -/
abbrev gb : Fin 24 := 16
/-- Scratch address. -/
abbrev a : Fin 24 := 17

/-- The cell `e`: the pointer to the entry `(e / 2n, e % 2n)` of `diag(G, G)`. -/
def body : Code .standard 24 := ram[
  i ← e / n2; j ← e % n2;
  if i < nn then [
    if j < nn then [ t ← i * nn; t ← t + j; t ← gb + t; t ← *t ] else [ t ← zp ]
  ] else [
    if j < nn then [ t ← zp ] else [
      u ← i - nn; u ← u * nn; v ← j - nn; u ← u + v; t ← gb + u; t ← *t ]
  ];
  a ← ob + e; *a ← t; e ← e + one ]

/-- **The external metric**: the header `2 n, 2 n`, then the `(2 n)²` entry pointers. -/
def program : Code .standard 24 := ram[
  one ← #1; two ← #2; nn ← *pg; n2 ← nn + nn; nsq ← n2 * n2; res ← frontier; *res ← n2;
  a ← res + one; *a ← n2; ob ← res + two; gb ← pg + two; e ← #0;
  while e < nsq do [ ⟪body⟫ ];
  frontier ← ob + nsq ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := (n + n) * (n + n) * 18 + 30

/-- The cells allocated. -/
def alloc (n : ℕ) : ℕ := 2 + (n + n) * (n + n)

/-- Row-major indices: `(a D + b) / D = a` and `(a D + b) % D = b` for `b < D`. -/
theorem rowcol_div_mod {D a b : ℕ} (hb : b < D) : (a * D + b) / D = a ∧ (a * D + b) % D = b := by
  have hD : 0 < D := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The pointer in the cell `e` of `diag(G, G)`, for `G` at `p` and the shared `0` at `z`. -/
def gptr (m : ℕ → ℕ) (p z n e : ℕ) : ℕ :=
  if e / (n + n) < n then
    (if e % (n + n) < n then m (p + 2 + (e / (n + n) * n + e % (n + n))) else z)
  else (if e % (n + n) < n then z
    else m (p + 2 + ((e / (n + n) - n) * n + (e % (n + n) - n))))

/-- **`diag(G, G)` in memory.** The cells written by `ExtGramW` for `G` at `p` (`MatAt`) and the
shared `0` at `z` form the matrix `extGram G`. -/
theorem matAt_extGram {w : ℕ} {m₀ m : ℕ → ℕ} {p z f F F' n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    (hG : MatAt w m₀ p G f) (hz : RatAt w m₀ z 0 f) (hm : ∀ a < f, m a = m₀ a)
    (h0 : m F = n + n) (h1 : m (F + 1) = n + n)
    (hc : ∀ e < (n + n) * (n + n), m (F + 2 + e) = gptr m₀ p z n e)
    (hF : F + 1 + (n + n) * (n + n) < F') (hfF : f ≤ F') : MatAt w m F (extGram G) F' := by
  obtain ⟨hp, -, -, hent⟩ := hG
  refine ⟨hF, h0, h1, fun i j => ?_⟩
  have hi := i.2
  have hj := j.2
  have hij : (i : ℕ) * (n + n) + j < (n + n) * (n + n) := by
    have := Nat.mul_le_mul_right (n + n) (show (i : ℕ) + 1 ≤ n + n by omega)
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨hdiv, hmod⟩ := rowcol_div_mod (a := (i : ℕ)) (show (j : ℕ) < n + n by omega)
  rw [hc _ hij, extGram_val]
  have hz' : RatAt w m z 0 F' := (hz.mono_mem hm).mono hfF
  unfold gptr
  rw [hdiv, hmod]
  split_ifs with h₁ h₂ h₂
  · exact ((hent ⟨i, h₁⟩ ⟨j, h₂⟩).mono_mem hm).mono hfF
  · exact hz'
  · exact hz'
  · exact ((hent ⟨(i : ℕ) - n, by omega⟩ ⟨(j : ℕ) - n, by omega⟩).mono_mem hm).mono hfF

/-- The invariant of the loop after `k` cells. -/
def Inv (x : Data 24) (n f : ℕ) (k : ℕ) (y : Data 24) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs zp = x.regs zp ∧ y.regs res = f ∧ y.regs nn = n ∧
    y.regs n2 = n + n ∧ y.regs nsq = (n + n) * (n + n) ∧ y.regs one = 1 ∧
    y.regs ob = f + 2 ∧ y.regs gb = x.regs pg + 2 ∧ y.regs frontier = f ∧
    y.mem f = n + n ∧ y.mem (f + 1) = n + n ∧ (∀ a < f, y.mem a = x.mem a) ∧
    ∀ k' < k, y.mem (f + 2 + k') = gptr x.mem (x.regs pg) (x.regs zp) n k'

/-- Bounds on the row-major index of a cell in a block. -/
theorem rowcol_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  have := Nat.mul_le_mul_right n (show i + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  omega

/-- **One cell.** -/
theorem body_step {w : ℕ} {x : Data 24} {n f : ℕ} (hp : x.regs pg + 1 + n * n < f)
    (hfit : Fits w (f + alloc n)) (y : Data 24) (hy : Inv x n f (y.regs e) y)
    (hlt : y.regs e < (n + n) * (n + n)) :
    ∃ z, ExecWithin w body y z 16 ∧ Inv x n f (y.regs e + 1) z ∧ z.regs e = y.regs e + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs e = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨g_pg, g_zp, g_res, g_nn, g_n2, g_nsq, g_one, g_ob, g_gb, g_fr, g_f0, g_f1, g_mem,
    g_cells⟩ := hy
  have hal : alloc n = 2 + (n + n) * (n + n) := rfl
  have hpos : n + n ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hlt; omega
  have hI : k / (n + n) < n + n := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt
  have hJ : k % (n + n) < n + n := Nat.mod_lt _ (by omega)
  obtain ⟨I, hIdef⟩ : ∃ I, k / (n + n) = I := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J, k % (n + n) = J := ⟨_, rfl⟩
  rw [hIdef] at hI
  rw [hJdef] at hJ
  have hnn : n * n ≤ (n + n) * (n + n) := Nat.mul_le_mul (by omega) (by omega)
  have hnn2 : n + n ≤ (n + n) * (n + n) := Nat.le_mul_of_pos_left _ (by omega)
  have fk : Fits w k := hfit.of_le (by omega)
  have fk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have fI : Fits w I := hfit.of_le (by omega)
  have fJ : Fits w J := hfit.of_le (by omega)
  have ffk : Fits w (f + 2 + k) := hfit.of_le (by omega)
  have hcell : ∀ c < n * n, y.mem (x.regs pg + 2 + c) = x.mem (x.regs pg + 2 + c) :=
    fun c hc => g_mem _ (by omega)
  by_cases hIn : I < n
  · by_cases hJn : J < n
    · have hc := rowcol_lt hIn hJn
      have f₁ : Fits w (I * n) := hfit.of_le (by nlinarith)
      have f₂ : Fits w (I * n + J) := hfit.of_le (by omega)
      have f₃ : Fits w (x.regs pg + 2 + (I * n + J)) := hfit.of_le (by omega)
      unfold body
      wram_exec [hk, g_n2, hIdef, hJdef, g_nn, hIn, hJn, g_gb, hcell _ hc, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_pg], by wram_simp [g_zp], by wram_simp [g_res], by wram_simp [g_nn],
        by wram_simp [g_n2], by wram_simp [g_nsq], by wram_simp [g_one], by wram_simp [g_ob],
        by wram_simp [g_gb], by wram_simp [g_fr], ?_, ?_, fun a ha => ?_, fun k' hk' => ?_⟩,
        by wram_simp⟩
      · wram_simp; exact g_f0
      · wram_simp; exact g_f1
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk'' | hk''
        · wram_simp; exact g_cells k' hk''
        · subst hk''; wram_simp; simp [gptr, hIdef, hJdef, hIn, hJn]
    · unfold body
      wram_exec [hk, g_n2, hIdef, hJdef, g_nn, hIn, hJn, g_zp, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_pg], by wram_simp [g_zp], by wram_simp [g_res], by wram_simp [g_nn],
        by wram_simp [g_n2], by wram_simp [g_nsq], by wram_simp [g_one], by wram_simp [g_ob],
        by wram_simp [g_gb], by wram_simp [g_fr], ?_, ?_, fun a ha => ?_, fun k' hk' => ?_⟩,
        by wram_simp⟩
      · wram_simp; exact g_f0
      · wram_simp; exact g_f1
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk'' | hk''
        · wram_simp; exact g_cells k' hk''
        · subst hk''; wram_simp; simp [gptr, hIdef, hJdef, hIn, hJn]
  · by_cases hJn : J < n
    · unfold body
      wram_exec [hk, g_n2, hIdef, hJdef, g_nn, hIn, hJn, g_zp, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_pg], by wram_simp [g_zp], by wram_simp [g_res], by wram_simp [g_nn],
        by wram_simp [g_n2], by wram_simp [g_nsq], by wram_simp [g_one], by wram_simp [g_ob],
        by wram_simp [g_gb], by wram_simp [g_fr], ?_, ?_, fun a ha => ?_, fun k' hk' => ?_⟩,
        by wram_simp⟩
      · wram_simp; exact g_f0
      · wram_simp; exact g_f1
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk'' | hk''
        · wram_simp; exact g_cells k' hk''
        · subst hk''; wram_simp; simp [gptr, hIdef, hJdef, hIn, hJn]
    · have hc := rowcol_lt (show I - n < n by omega) (show J - n < n by omega)
      have f₁ : Fits w (I - n) := hfit.of_le (by omega)
      have hIn' : (I - n) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
      have f₂ : Fits w ((I - n) * n) := hfit.of_le (by omega)
      have f₃ : Fits w (J - n) := hfit.of_le (by omega)
      have f₄ : Fits w ((I - n) * n + (J - n)) := hfit.of_le (by omega)
      have f₅ : Fits w (x.regs pg + 2 + ((I - n) * n + (J - n))) := hfit.of_le (by omega)
      unfold body
      wram_exec [hk, g_n2, hIdef, hJdef, g_nn, hIn, hJn, g_gb, hcell _ hc, g_ob, g_one]
      refine ⟨⟨by wram_simp [g_pg], by wram_simp [g_zp], by wram_simp [g_res], by wram_simp [g_nn],
        by wram_simp [g_n2], by wram_simp [g_nsq], by wram_simp [g_one], by wram_simp [g_ob],
        by wram_simp [g_gb], by wram_simp [g_fr], ?_, ?_, fun a ha => ?_, fun k' hk' => ?_⟩,
        by wram_simp⟩
      · wram_simp; exact g_f0
      · wram_simp; exact g_f1
      · wram_simp; exact g_mem a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk'' | hk''
        · wram_simp; exact g_cells k' hk''
        · subst hk''; wram_simp; simp [gptr, hIdef, hJdef, hIn, hJn]

/-- **The external metric** (refines `extGram`). For an `n × n` matrix `G` at `pg` (`MatAt`) and
the rational `0` at `zp` below the frontier `f`, with `f + alloc n` fitting a word, the program
writes `extGram G = diag(G, G)` (`MatAt`, entries shared with `G` and `0`) at `f`, leaves `f` in
`res` and sets the frontier to `f + alloc n`, within `time n` instructions. Memory below `f` and
the registers `pg`, `zp` are unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {n f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    (hf : x.regs frontier = f) (hG : MatAt w x.mem (x.regs pg) G f)
    (hz : RatAt w x.mem (x.regs zp) 0 f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      MatAt w y.mem f (extGram G) (y.regs frontier) ∧ y.regs frontier = f + alloc n ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pg = x.regs pg ∧ y.regs zp = x.regs zp := by
  have hG' := hG
  obtain ⟨hpb, hpn, -, -⟩ := hG'
  have hal : alloc n = 2 + (n + n) * (n + n) := rfl
  rw [hal] at hfit
  have hnn : n + n ≤ (n + n) * (n + n) := by
    rcases Nat.eq_zero_or_pos (n + n) with h | h
    · omega
    · exact Nat.le_mul_of_pos_left _ h
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hpg2 : Fits w (x.regs pg + 2) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact hfit.of_le (by simp at hpb ⊢; omega)
    · have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact hfit.of_le (by omega)
  have hn2 : Fits w (n + n) := hfit.of_le (by omega)
  have hsq : Fits w ((n + n) * (n + n)) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hfs : Fits w (f + 2 + (n + n) * (n + n)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpn, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs e = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv x n f (y₀.regs e) y₀ := by
    rw [hk₀]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf], by wram_simp, by wram_simp,
      fun a ha => by wram_simp, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := e) (limit := nsq)
    (N := (n + n) * (n + n)) (body := body) (Inv x n f) (fun y hy => hy.2.2.2.2.2.1)
    (body_step hpb (by rw [hal]; exact hfit)) (by rw [hk₀]; exact Nat.zero_le _) hI₀
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_pg, g_zp, g_res, -, -, g_nsq, -, g_ob, -, -, g_f0, g_f1, g_mem, g_cells⟩ := hI₁
  wram_exec [g_ob, g_nsq]
  refine ⟨by unfold time; omega, by wram_simp [g_res], ?_, by wram_simp; omega,
    fun a ha => by wram_simp; exact g_mem a ha, by wram_simp [g_pg], by wram_simp [g_zp]⟩
  wram_simp
  exact matAt_extGram hG hz g_mem g_f0 g_f1 g_cells (by omega) (by omega)

/-- **The external metric on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (x : Data r) {n f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} (hf : x.regs (g frontier) = f)
    (hG : MatAt w x.mem (x.regs (g pg)) G f) (hz : RatAt w x.mem (x.regs (g zp)) 0 f)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧
      MatAt w y.mem f (extGram G) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + alloc n ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g zp) = x.regs (g zp) ∧ ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hG hz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ExtGramW

/-! ### `CrossW`: the cross values `⟨x, y⟩` -/

namespace CrossW

/-- Bank register `Form.pg`. -/
abbrev fPg : Fin 130 := 103
/-- Bank register `Form.px`. -/
abbrev fPx : Fin 130 := 104
/-- Bank register `Form.py`. -/
abbrev fPy : Fin 130 := 105
/-- Bank register `Form.beta`. -/
abbrev fBeta : Fin 130 := 106
/-- Bank register `Form.half`. -/
abbrev fHalf : Fin 130 := 107
/-- Bank register `Form.frontier`. -/
abbrev fFrontier : Fin 130 := 108
/-- Bank register `Form.res`. -/
abbrev fRes : Fin 130 := 109
/-- The address of `G` (`MatAt`; preserved). -/
abbrev pg : Fin 130 := 113
/-- The address of `P₁` (`VecListAt`; preserved). -/
abbrev p1 : Fin 130 := 114
/-- The address of `P₂` (`VecListAt`; preserved). -/
abbrev p2 : Fin 130 := 115
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 130 := 116
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 130 := 117
/-- The frontier. -/
abbrev frontier : Fin 130 := 118
/-- The result: the address of the pointer array of the values, the initial frontier. -/
abbrev res : Fin 130 := 119
/-- `|P₁|`. -/
abbrev d1 : Fin 130 := 120
/-- `|P₂|`. -/
abbrev d2 : Fin 130 := 121
/-- `|P₁| |P₂|`. -/
abbrev nt : Fin 130 := 122
/-- The counter. -/
abbrev tt : Fin 130 := 123
/-- Constant one. -/
abbrev one : Fin 130 := 124
/-- Constant two. -/
abbrev two : Fin 130 := 125
/-- Scratch. -/
abbrev t : Fin 130 := 126
/-- Scratch. -/
abbrev s : Fin 130 := 127
/-- Scratch address. -/
abbrev a : Fin 130 := 128

/-- The bank of `Form`. -/
abbrev bank : Fin 113 → Fin 130 := natBank (by norm_num)

/-- The pair `t`: `form G P₁[t / |P₂|] P₂[t % |P₂|]` (`Form`) at the frontier, and its address in
the cell `res + t`. -/
def body : Code .standard 130 := ram[
  t ← tt / d2; s ← tt % d2;
  a ← p1 + two; a ← a + t; a ← *a; fPx ← a;
  a ← p2 + two; a ← a + s; a ← *a; fPy ← a;
  fPg ← pg; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪Form.program.rename bank⟫;
  a ← res + tt; t ← fRes; *a ← t; frontier ← fFrontier; tt ← tt + one ]

/-- **The cross values**: the pointer array at the frontier, then the values. -/
def program : Code .standard 130 := ram[
  one ← #1; two ← #2; d1 ← *p1; d2 ← *p2; nt ← d1 * d2; res ← frontier; frontier ← res + nt;
  tt ← #0; while tt < nt do [ ⟪body⟫ ] ]

/-- The instruction bound for `N = |P₁| |P₂|` values in dimension `n` with entries of at most `β`
bits. -/
def time (n N β : ℕ) : ℕ := N * (Form.time n β β + 24) + 20

/-- The cells allocated. -/
def alloc (n N β : ℕ) : ℕ := N + N * Form.alloc n β β

/-- The invariant of the loop after `k` values. -/
def Inv (w : ℕ) (x : Data 130) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (P₁ P₂ : List (Vec n))
    (f A : ℕ) (k : ℕ) (y : Data 130) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs p1 = x.regs p1 ∧ y.regs p2 = x.regs p2 ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs d2 = P₂.length ∧
    y.regs nt = P₁.length * P₂.length ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    f + P₁.length * P₂.length ≤ y.regs frontier ∧
    y.regs frontier ≤ f + P₁.length * P₂.length + k * A ∧ (∀ a < f, y.mem a = x.mem a) ∧
    ∀ t' < k, RatAbove w y.mem (y.mem (f + t')) ((crossValues G P₁ P₂).getD t' 0)
      (f + P₁.length * P₂.length) (y.regs frontier)

set_option maxHeartbeats 1000000 in
/-- **One value.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 130} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {P₁ P₂ : List (Vec n)} {f β : ℕ} (hG : MatAt w x.mem (x.regs pg) G f)
    (h₁ : VecListAt w x.mem (x.regs p1) P₁.get f) (h₂ : VecListAt w x.mem (x.regs p2) P₂.get f)
    (hβG : ∀ i j, ratBits (G i j) ≤ β) (hβ₁ : ∀ v ∈ P₁, ∀ i, ratBits (v i) ≤ β)
    (hβ₂ : ∀ v ∈ P₂, ∀ i, ratBits (v i) ≤ β)
    (hfit : Fits w (f + alloc n (P₁.length * P₂.length) β)) (y : Data 130)
    (hy : Inv w x G P₁ P₂ f (Form.alloc n β β) (y.regs tt) y)
    (hlt : y.regs tt < P₁.length * P₂.length) :
    ∃ z, ExecWithin w body y z (Form.time n β β + 22) ∧
      Inv w x G P₁ P₂ f (Form.alloc n β β) (y.regs tt + 1) z ∧ z.regs tt = y.regs tt + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs tt = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨g_pg, g_p1, g_p2, g_beta, g_half, g_res, g_d2, g_nt, g_one, g_two, hF0, hF1, g_mem,
    g_vals⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF1 g_vals
  obtain ⟨N, hN⟩ : ∃ N, P₁.length * P₂.length = N := ⟨_, rfl⟩
  rw [hN] at hF0 hF1 g_vals hlt hfit
  obtain ⟨A, hA⟩ : ∃ A, Form.alloc n β β = A := ⟨_, rfl⟩
  rw [hA] at hF1
  have hal : alloc n N β = N + N * A := by rw [alloc, hA]
  rw [hal] at hfit
  have hkA : (k + 1) * A ≤ N * A := Nat.mul_le_mul_right _ hlt
  have hkA' : (k + 1) * A = k * A + A := Nat.succ_mul _ _
  have hlt' : k < P₁.length * P₂.length := by rw [hN]; exact hlt
  have hI := pair_div_lt hlt'
  have hJ := pair_mod_lt hlt'
  obtain ⟨I, hIdef⟩ : ∃ I, k / P₂.length = I := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J, k % P₂.length = J := ⟨_, rfl⟩
  have hI' : I < P₁.length := hIdef ▸ hI
  have hJ' : J < P₂.length := hJdef ▸ hJ
  have hpos : P₂.length ≠ 0 := by omega
  obtain ⟨hb₁, -, -, hV₁⟩ := h₁
  obtain ⟨hb₂, -, -, hV₂⟩ := h₂
  have hx₁ := hV₁ ⟨I, hI'⟩
  have hx₂ := hV₂ ⟨J, hJ'⟩
  simp only at hx₁ hx₂
  have fk : Fits w k := hfit.of_le (by omega)
  have fk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have fI : Fits w I := hfit.of_le (by omega)
  have fJ : Fits w J := hfit.of_le (by omega)
  have f₁ : Fits w (x.regs p1 + 2) := hfit.of_le (by omega)
  have f₂ : Fits w (x.regs p1 + 2 + I) := hfit.of_le (by omega)
  have f₃ : Fits w (x.regs p2 + 2) := hfit.of_le (by omega)
  have f₄ : Fits w (x.regs p2 + 2 + J) := hfit.of_le (by omega)
  have f₅ : Fits w (f + k) := hfit.of_le (by omega)
  have hr₁ : y.mem (x.regs p1 + 2 + I) = x.mem (x.regs p1 + 2 + I) := g_mem _ (by omega)
  have hr₂ : y.mem (x.regs p2 + 2 + J) = x.mem (x.regs p2 + 2 + J) := g_mem _ (by omega)
  unfold body
  wram_exec [hk, g_d2, hIdef, hJdef, g_p1, g_p2, g_two, hr₁, hr₂, g_pg, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁' => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁'; rfl
  have g₁ : ∀ r : Fin 130, 113 ≤ r.val → r ≠ t → r ≠ s → r ≠ a → x₁.regs r = y.regs r := by
    intro r hr ht hs ha
    have n₁ : r ≠ fPx := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ fPy := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ fPg := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ fBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ fHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ fFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁'; wram_simp
  have hmy : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by rw [em₁, g_mem a ha]
  have hu₁ : ∀ i, ratBits ((P₁.get ⟨I, hI'⟩) i) ≤ β := hβ₁ _ (List.get_mem _ _)
  have hu₂ : ∀ i, ratBits ((P₂.get ⟨J, hJ'⟩) i) ≤ β := hβ₂ _ (List.get_mem _ _)
  wram_call (Form.exec hw (x₁.comap bank) (G := G) (u := P₁.get ⟨I, hI'⟩) (v := P₂.get ⟨J, hJ'⟩)
      (f := F) (β := β) (ℓ := β)
      (by show x₁.regs fBeta = radix w; subst hx₁'; wram_simp [g_beta])
      (by show x₁.regs fHalf = w / 2; subst hx₁'; wram_simp [g_half])
      (by show x₁.regs fFrontier = F; subst hx₁'; wram_simp [hFr])
      (by show MatAt w x₁.mem (x₁.regs fPg) G F
          rw [show x₁.regs fPg = x.regs pg by subst hx₁'; wram_simp [g_pg]]
          exact RatVec.matAt_mono (hG.mono_mem hmy) (by omega))
      (by show VecAt w x₁.mem (x₁.regs fPx) _ F
          rw [show x₁.regs fPx = x.mem (x.regs p1 + 2 + I) by subst hx₁'; wram_simp]
          exact RatVec.vecAt_mono (hx₁.mono_mem hmy) (by omega))
      (by show VecAt w x₁.mem (x₁.regs fPy) _ F
          rw [show x₁.regs fPy = x.mem (x.regs p2 + 2 + J) by subst hx₁'; wram_simp]
          exact RatVec.vecAt_mono (hx₂.mono_mem hmy) (by omega))
      hβG (fun i j => (CosetOps.ratDigits_le_ratBits hw _).trans (hβG i j))
      hu₁ (fun i => (CosetOps.ratDigits_le_ratBits hw _).trans (hu₁ i))
      hu₂ (fun i => (CosetOps.ratDigits_le_ratBits hw _).trans (hu₂ i))
      (hfit.of_le (by rw [hA]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hq₁, hab₁, hab₂, hhi₁, hmem₁, -, -, -, -, -⟩,
      hout₁⟩
  have hres₁' : y₁.regs fRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs fFrontier = F' := ⟨_, rfl⟩
  have hhi₁' : F₁ ≤ F + A := by rw [← hF₁, ← hA]; exact hhi₁
  have hq₁' : RatAbove w y₁.mem F (form G (P₁.get ⟨I, hI'⟩) (P₂.get ⟨J, hJ'⟩)) (f + N) F₁ := by
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [← hF₁]; exact hq₁
  have hmem₁' : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ r : Fin 130, 113 ≤ r.val → r ≠ t → r ≠ s → r ≠ a → y₁.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁ h₂ h₃]
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide) (by decide) (by decide) (by decide), g_res]
  have y₁tt : y₁.regs tt = k := by rw [k₁ tt (by decide) (by decide) (by decide) (by decide), hk]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by decide) (by decide) (by decide) (by decide), g_one]
  wram_exec [y₁res, y₁tt, hres₁', hF₁, y₁one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, by wram_simp [y₁res], ?_, ?_, by wram_simp [y₁one], ?_,
    by wram_simp [hF₁]; rw [hN]; have := hq₁'.2.2.2.1; omega,
    by wram_simp [hF₁]; rw [hN, hA]; omega, fun a ha => ?_, fun t' ht' => ?_⟩, by wram_simp [y₁tt]⟩
  · wram_simp; rw [k₁ pg (by decide) (by decide) (by decide) (by decide), g_pg]
  · wram_simp; rw [k₁ p1 (by decide) (by decide) (by decide) (by decide), g_p1]
  · wram_simp; rw [k₁ p2 (by decide) (by decide) (by decide) (by decide), g_p2]
  · wram_simp; rw [k₁ beta (by decide) (by decide) (by decide) (by decide), g_beta]
  · wram_simp; rw [k₁ half (by decide) (by decide) (by decide) (by decide), g_half]
  · wram_simp; rw [k₁ d2 (by decide) (by decide) (by decide) (by decide), g_d2]
  · wram_simp; rw [k₁ nt (by decide) (by decide) (by decide) (by decide), g_nt]
  · wram_simp; rw [k₁ two (by decide) (by decide) (by decide) (by decide), g_two]
  · wram_simp; rw [hmem₁' a (by omega), g_mem a ha]
  · rw [hN]
    have hFF₁ : F + 1 < F₁ := hq₁'.2.2.2.1
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with ht'' | ht''
    · wram_simp [y₁res, y₁tt, hres₁', hF₁]
      rw [hmem₁' _ (by omega)]
      exact (((g_vals t' ht'').mono_mem hmem₁').mono (by omega)).update_of_lt (by omega)
    · rw [ht'']
      wram_simp [y₁res, y₁tt, hres₁', hF₁]
      have e : (crossValues G P₁ P₂).getD k 0 = form G (P₁.get ⟨I, hI'⟩) (P₂.get ⟨J, hJ'⟩) := by
        rw [crossValues_getD G P₁ P₂ hlt']
        simp only [hIdef, hJdef, List.get_eq_getElem]
      rw [e]
      exact hq₁'.update_of_lt (by omega)

/-- **The cross values** (refines `crossValues`). For `w ≥ 2`, an `n × n` matrix `G` at `pg`
(`MatAt`) and point lists `P₁`, `P₂` at `p1`, `p2` (`VecListAt`) below the frontier `f`, the radix
in `beta`, `w / 2` in `half`, entries of at most `β` bits and `f + alloc n (|P₁| |P₂|) β` fitting a
word, the program writes at `f` an array of `|P₁| |P₂|` pointers, the cell `f + t` pointing to the
value `t` of `crossValues G P₁ P₂` (`RatAt`, each above `f + |P₁| |P₂|`), leaves `f` in `res`, within
`time n (|P₁| |P₂|) β` instructions. Memory below `f` and the registers `pg`, `p1`, `p2`, `beta`,
`half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 130) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {P₁ P₂ : List (Vec n)} {f β : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hG : MatAt w x.mem (x.regs pg) G f)
    (h₁ : VecListAt w x.mem (x.regs p1) P₁.get f) (h₂ : VecListAt w x.mem (x.regs p2) P₂.get f)
    (hβG : ∀ i j, ratBits (G i j) ≤ β) (hβ₁ : ∀ v ∈ P₁, ∀ i, ratBits (v i) ≤ β)
    (hβ₂ : ∀ v ∈ P₂, ∀ i, ratBits (v i) ≤ β)
    (hfit : Fits w (f + alloc n (P₁.length * P₂.length) β)) :
    ∃ y, ExecWithin w program x y (time n (P₁.length * P₂.length) β) ∧ y.regs res = f ∧
      (∀ t < P₁.length * P₂.length, RatAbove w y.mem (y.mem (f + t))
        ((crossValues G P₁ P₂).getD t 0) (f + P₁.length * P₂.length) (y.regs frontier)) ∧
      f + P₁.length * P₂.length ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc n (P₁.length * P₂.length) β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pg = x.regs pg ∧ y.regs p1 = x.regs p1 ∧ y.regs p2 = x.regs p2 ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨hb₁, hn₁, -, -⟩ := h₁'
  obtain ⟨hb₂, hn₂, -, -⟩ := h₂'
  obtain ⟨N, hN⟩ : ∃ N, P₁.length * P₂.length = N := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, Form.alloc n β β = A := ⟨_, rfl⟩
  have hal : alloc n N β = N + N * A := by rw [alloc, hA]
  rw [hN, hal] at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hfN : Fits w (f + N) := hfit.of_le (by omega)
  have hN' : Fits w N := hfit.of_le (by omega)
  unfold program
  wram_exec [hn₁, hn₂, hN, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs tt = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv w x G P₁ P₂ f (Form.alloc n β β) (y₀.regs tt) y₀ := by
    rw [hk₀]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp, by wram_simp, by wram_simp [hN], by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := tt) (limit := nt)
    (N := P₁.length * P₂.length) (body := body) (Inv w x G P₁ P₂ f (Form.alloc n β β))
    (fun y hy => hy.2.2.2.2.2.2.2.1)
    (body_step hw hG h₁ h₂ hβG hβ₁ hβ₂ (by rw [hN, hal]; exact hfit))
    (by rw [hk₀]; exact Nat.zero_le _) hI₀
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_pg, g_p1, g_p2, g_beta, g_half, g_res, -, -, -, -, hF0, hF1, g_mem, g_vals⟩ := hI₁
  rw [hN, hA] at hF1
  rw [hN] at hF0 g_vals ⊢
  have hT : N * (Form.time n β β + 22 + 2) = N * (Form.time n β β + 24) := by ring
  refine ⟨by unfold time; omega, g_res, g_vals, hF0, by rw [hal]; omega, g_mem, g_pg, g_p1, g_p2,
    g_beta, g_half⟩

/-- **The cross values on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 130 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {P₁ P₂ : List (Vec n)} {f β : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hG : MatAt w x.mem (x.regs (g pg)) G f)
    (h₁ : VecListAt w x.mem (x.regs (g p1)) P₁.get f)
    (h₂ : VecListAt w x.mem (x.regs (g p2)) P₂.get f)
    (hβG : ∀ i j, ratBits (G i j) ≤ β) (hβ₁ : ∀ v ∈ P₁, ∀ i, ratBits (v i) ≤ β)
    (hβ₂ : ∀ v ∈ P₂, ∀ i, ratBits (v i) ≤ β)
    (hfit : Fits w (f + alloc n (P₁.length * P₂.length) β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n (P₁.length * P₂.length) β) ∧
      y.regs (g res) = f ∧
      (∀ t < P₁.length * P₂.length, RatAbove w y.mem (y.mem (f + t))
        ((crossValues G P₁ P₂).getD t 0) (f + P₁.length * P₂.length) (y.regs (g frontier))) ∧
      f + P₁.length * P₂.length ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc n (P₁.length * P₂.length) β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g p1) = x.regs (g p1) ∧ y.regs (g p2) = x.regs (g p2) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁', h₂', h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hG h₁ h₂ hβG hβ₁ hβ₂ hfit)
  exact ⟨y, hy, h₁', h₂', h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end CrossW

/-! ### `IdxOfW`: the index of a value in a list of values -/

namespace IdxOfW

/-- Bank register `RatEqW.pa`. -/
abbrev qPa : Fin 40 := 18
/-- Bank register `RatEqW.pb`. -/
abbrev qPb : Fin 40 := 19
/-- Bank register `RatEqW.flag`. -/
abbrev qFlag : Fin 40 := 20
/-- The pointer array of the values (preserved). -/
abbrev pv : Fin 40 := 24
/-- The number of values (preserved). -/
abbrev nl : Fin 40 := 25
/-- The address of the rational `q` (preserved). -/
abbrev pq : Fin 40 := 26
/-- Output: the index of `q`. -/
abbrev idx : Fin 40 := 27
/-- The counter. -/
abbrev ii : Fin 40 := 28
/-- Scratch. -/
abbrev t : Fin 40 := 29
/-- Constant one. -/
abbrev one : Fin 40 := 30
/-- Constant zero. -/
abbrev zero : Fin 40 := 31

/-- The bank of `RatEqW`. -/
abbrev bank : Fin 24 → Fin 40 := natBank (by norm_num)

/-- Position `i`: while `q` is not found (`idx = i`), compare `vals[i]` with `q` (`RatEqW`). -/
def body : Code .standard 40 := ram[
  if idx = ii then [
    t ← pv + ii; t ← *t; qPa ← t; qPb ← pq;
    ⟪RatEqW.program.rename bank⟫;
    if qFlag = zero then [ idx ← ii + one ] else [ t ← t ]
  ] else [ t ← t ];
  ii ← ii + one ]

/-- **The index of `q`** (`List.idxOf`): a scan of the values. -/
def program : Code .standard 40 := ram[
  one ← #1; zero ← #0; idx ← #0; ii ← #0; while ii < nl do [ ⟪body⟫ ] ]

/-- The instruction bound for `L` values and entries of at most `β` bits. -/
def time (L β : ℕ) : ℕ := L * (RatEqW.time β β + 14) + 10

/-- The invariant of the scan after `k` positions. -/
def Inv (x : Data 40) (vals : List ℚ) (q : ℚ) (k : ℕ) (y : Data 40) : Prop :=
  y.regs pv = x.regs pv ∧ y.regs nl = x.regs nl ∧ y.regs pq = x.regs pq ∧ y.regs one = 1 ∧
    y.regs zero = 0 ∧ y.mem = x.mem ∧ y.regs idx = (vals.take k).idxOf q

/-- **One position.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 40} {vals : List ℚ} {q : ℚ} {f β : ℕ}
    (hpv : x.regs pv + vals.length ≤ f)
    (hv : ∀ t < vals.length, RatAt w x.mem (x.mem (x.regs pv + t)) (vals.getD t 0) f)
    (hq : RatAt w x.mem (x.regs pq) q f) (hvb : ∀ v ∈ vals, ratBits v ≤ β) (hqb : ratBits q ≤ β)
    (hfit : Fits w f) (y : Data 40) (hy : Inv x vals q (y.regs ii) y)
    (hlt : y.regs ii < vals.length) :
    ∃ z, ExecWithin w body y z (RatEqW.time β β + 12) ∧ Inv x vals q (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs ii = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨g_pv, g_nl, g_pq, g_one, g_zero, g_mem, g_idx⟩ := hy
  have hstep := idxOf_take_succ (q := q) hlt
  have f₁ : Fits w (x.regs pv + k) := hfit.of_le (by omega)
  have f₂ : Fits w (k + 1) := hfit.of_le (by omega)
  by_cases hfound : (vals.take k).idxOf q = k
  · have hrd : y.mem (x.regs pv + k) = x.mem (x.regs pv + k) := by rw [g_mem]
    unfold body
    wram_exec [g_idx, hfound, hk, g_pv, hrd, g_pq]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; wram_simp [g_mem]
    have hgd : ratBits (vals.getD k 0) ≤ β :=
      hvb _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _)
    wram_call (RatEqW.exec hw (x₁.comap bank) (q₁ := vals.getD k 0) (q₂ := q) (f := f)
        (by show RatAt w x₁.mem (x₁.regs qPa) _ f
            rw [show x₁.regs qPa = x.mem (x.regs pv + k) by subst hx₁; wram_simp, em₁]
            exact hv k hlt)
        (by show RatAt w x₁.mem (x₁.regs qPb) _ f
            rw [show x₁.regs qPb = x.regs pq by subst hx₁; wram_simp [g_pq], em₁]
            exact hq) hfit)
      renamed (natBank_injective _) with y₁ ⟨⟨hflag, hmem₁, -, -⟩, hout₁⟩
    have hflag' : y₁.regs qFlag = if vals.getD k 0 = q then 1 else 0 := hflag
    have k₁ : ∀ r : Fin 40, 24 ≤ r.val → r ≠ t → y₁.regs r = y.regs r := by
      intro r hr ht
      rw [hout₁ r (natBank_ne _ hr)]
      have n₁ : r ≠ qPa := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ qPb := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁; wram_simp
    have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide) (by decide), g_zero]
    have y₁ii : y₁.regs ii = k := by rw [k₁ ii (by decide) (by decide), hk]
    have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
    have hT : RatEqW.time (ratDigits w (vals.getD k 0)) (ratDigits w q) ≤ RatEqW.time β β := by
      unfold RatEqW.time
      have := (CosetOps.ratDigits_le_ratBits hw (vals.getD k 0)).trans hgd
      have := (CosetOps.ratDigits_le_ratBits hw q).trans hqb
      omega
    by_cases heq : vals.getD k 0 = q
    · rw [ite_eq_left heq] at hflag'
      wram_exec [hflag', y₁zero, y₁ii, y₁one]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp [y₁ii]⟩
      · wram_simp; rw [k₁ pv (by decide) (by decide), g_pv]
      · wram_simp; rw [k₁ nl (by decide) (by decide), g_nl]
      · wram_simp; rw [k₁ pq (by decide) (by decide), g_pq]
      · wram_simp [y₁one]
      · wram_simp [y₁zero]
      · wram_simp; rw [hmem₁, em₁]
      · wram_simp
        rw [k₁ idx (by decide) (by decide), hstep, ite_eq_left hfound, ite_eq_left heq, g_idx,
          hfound]
    · rw [ite_eq_right heq] at hflag'
      wram_exec [hflag', y₁zero, y₁ii, y₁one]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp [y₁ii]⟩
      · wram_simp; rw [k₁ pv (by decide) (by decide), g_pv]
      · wram_simp; rw [k₁ nl (by decide) (by decide), g_nl]
      · wram_simp; rw [k₁ pq (by decide) (by decide), g_pq]
      · wram_simp [y₁one]
      · wram_simp [y₁zero]
      · wram_simp; rw [hmem₁, em₁]
      · wram_simp
        rw [hstep, ite_eq_left hfound, ite_eq_right heq]
  · unfold body
    wram_exec [g_idx, hfound, hk, g_one]
    refine ⟨⟨by wram_simp [g_pv], by wram_simp [g_nl], by wram_simp [g_pq],
      by wram_simp [g_one], by wram_simp [g_zero], by wram_simp [g_mem], ?_⟩, by wram_simp⟩
    wram_simp
    rw [g_idx, hstep, ite_eq_right hfound]

/-- **The index of a value** (refines `List.idxOf`). For `w ≥ 2`, values `vals` given by the
pointer array at `pv` (`RatAt`, the length in `nl`) and a rational `q` at `pq`, below an address
`f` that fits a word, entries of at most `β` bits, the program sets `idx` to `vals.idxOf q`, within
`time |vals| β` instructions. Memory and the registers `pv`, `nl`, `pq` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 40) {vals : List ℚ} {q : ℚ} {f β : ℕ}
    (hnl : x.regs nl = vals.length) (hpv : x.regs pv + vals.length ≤ f)
    (hv : ∀ t < vals.length, RatAt w x.mem (x.mem (x.regs pv + t)) (vals.getD t 0) f)
    (hq : RatAt w x.mem (x.regs pq) q f) (hvb : ∀ v ∈ vals, ratBits v ≤ β) (hqb : ratBits q ≤ β)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time vals.length β) ∧ y.regs idx = vals.idxOf q ∧
      y.mem = x.mem ∧ y.regs pv = x.regs pv ∧ y.regs nl = x.regs nl ∧ y.regs pq = x.regs pq := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv x vals q (y₀.regs ii) y₀ := by
    rw [hk₀]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_⟩
    wram_simp
    simp
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := ii) (limit := nl)
    (N := vals.length) (body := body) (Inv x vals q)
    (fun y hy => hy.2.1.trans hnl) (body_step hw hpv hv hq hvb hqb hfit)
    (by rw [hk₀]; exact Nat.zero_le _) hI₀
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_pv, g_nl, g_pq, -, -, g_mem, g_idx⟩ := hI₁
  rw [List.take_length] at g_idx
  have hT : vals.length * (RatEqW.time β β + 12 + 2) = vals.length * (RatEqW.time β β + 14) := by
    ring
  exact ⟨by unfold time; omega, g_idx, g_mem, g_pv, g_nl, g_pq⟩

/-- **The index of a value on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 40 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {vals : List ℚ} {q : ℚ} {f β : ℕ} (hnl : x.regs (g nl) = vals.length)
    (hpv : x.regs (g pv) + vals.length ≤ f)
    (hv : ∀ t < vals.length, RatAt w x.mem (x.mem (x.regs (g pv) + t)) (vals.getD t 0) f)
    (hq : RatAt w x.mem (x.regs (g pq)) q f) (hvb : ∀ v ∈ vals, ratBits v ≤ β)
    (hqb : ratBits q ≤ β) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time vals.length β) ∧
      y.regs (g idx) = vals.idxOf q ∧ y.mem = x.mem ∧ y.regs (g pv) = x.regs (g pv) ∧
      y.regs (g nl) = x.regs (g nl) ∧ y.regs (g pq) = x.regs (g pq) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hnl hpv hv hq hvb hqb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IdxOfW

/-! ### `RecordsW`: the colored cross-product records -/

namespace RecordsW

/-- Bank register `IdxOfW.pv`. -/
abbrev iPv : Fin 64 := 24
/-- Bank register `IdxOfW.nl`. -/
abbrev iNl : Fin 64 := 25
/-- Bank register `IdxOfW.pq`. -/
abbrev iPq : Fin 64 := 26
/-- Bank register `IdxOfW.idx`. -/
abbrev iIdx : Fin 64 := 27
/-- The address of the first list of vectors `E₁` (`VecListAt`; preserved). -/
abbrev pe1 : Fin 64 := 40
/-- The address of the second list of vectors `E₂` (`VecListAt`; preserved). -/
abbrev pe2 : Fin 64 := 41
/-- The pointer array of the values (preserved). -/
abbrev pv : Fin 64 := 42
/-- The number of values (preserved). -/
abbrev nl : Fin 64 := 43
/-- The offset `o` of the values of the records (preserved). -/
abbrev vo : Fin 64 := 44
/-- The frontier. -/
abbrev frontier : Fin 64 := 45
/-- The result: the address of the record list, the initial frontier. -/
abbrev res : Fin 64 := 46
/-- `|E₁|`. -/
abbrev d1 : Fin 64 := 47
/-- `|E₂|`. -/
abbrev d2 : Fin 64 := 48
/-- The number of records `|E₁| |E₂|`. -/
abbrev nr : Fin 64 := 49
/-- The counter. -/
abbrev tt : Fin 64 := 50
/-- Constant one. -/
abbrev one : Fin 64 := 51
/-- Constant two. -/
abbrev two : Fin 64 := 52
/-- Scratch. -/
abbrev t : Fin 64 := 54
/-- Scratch. -/
abbrev s : Fin 64 := 55
/-- Scratch address. -/
abbrev a : Fin 64 := 56
/-- The address of the current record. -/
abbrev rec : Fin 64 := 57
/-- The address of the first record. -/
abbrev base : Fin 64 := 58
/-- The length of the vectors. -/
abbrev k2 : Fin 64 := 59

/-- The bank of `IdxOfW`. -/
abbrev bank : Fin 40 → Fin 64 := natBank (by norm_num)

/-- Record `t`: the color `vals.idxOf vals[o + t]` (`IdxOfW`), then the six cells
`[color, →L, 2, k, →E₁ (t / d₂), →E₂ (t % d₂)]` (the record and its list `L` of two vectors) at
`base + 6 t`, and their address in the cell `res + 1 + t`. -/
def body : Code .standard 64 := ram[
  t ← vo + tt; t ← pv + t; t ← *t; iPv ← pv; iNl ← nl; iPq ← t;
  ⟪IdxOfW.program.rename bank⟫;
  rec ← tt + tt; rec ← rec + tt; rec ← rec + rec; rec ← base + rec; t ← iIdx; *rec ← t;
  a ← rec + two; s ← rec + one; *s ← a; *a ← two; a ← a + one; *a ← k2;
  t ← tt / d2; s ← pe1 + two; s ← s + t; s ← *s; a ← a + one; *a ← s;
  t ← tt % d2; s ← pe2 + two; s ← s + t; s ← *s; a ← a + one; *a ← s;
  a ← res + one; a ← a + tt; *a ← rec; tt ← tt + one ]

/-- **The records**: the length and the record pointers at the frontier, then the records. -/
def program : Code .standard 64 := ram[
  one ← #1; two ← #2; d1 ← *pe1; d2 ← *pe2; t ← pe1 + one; k2 ← *t; nr ← d1 * d2;
  res ← frontier; *res ← nr; base ← res + one; base ← base + nr; tt ← #0;
  while tt < nr do [ ⟪body⟫ ];
  t ← nr + nr; t ← t + nr; t ← t + t; frontier ← base + t ]

/-- The instruction bound for `N` records, `L` values and entries of at most `β` bits. -/
def time (N L β : ℕ) : ℕ := N * (IdxOfW.time L β + 40) + 30

/-- The cells allocated for `N` records. -/
def alloc (N : ℕ) : ℕ := 1 + N + 6 * N

/-- The invariant of the loop after `j` records. -/
def Inv (x : Data 64) (vals : List ℚ) (d₂ k o f N : ℕ) (j : ℕ) (y : Data 64) : Prop :=
  y.regs pe1 = x.regs pe1 ∧ y.regs pe2 = x.regs pe2 ∧ y.regs pv = x.regs pv ∧
    y.regs nl = x.regs nl ∧ y.regs vo = x.regs vo ∧ y.regs vo = o ∧ y.regs res = f ∧
    y.regs d2 = d₂ ∧ y.regs nr = N ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs base = f + 1 + N ∧ y.regs k2 = k ∧ y.regs frontier = f ∧
    (∀ a < f, y.mem a = x.mem a) ∧ y.mem f = N ∧
    ∀ j' < j, y.mem (f + 1 + j') = f + 1 + N + 6 * j' ∧
      y.mem (f + 1 + N + 6 * j') = vals.idxOf (vals.getD (o + j') 0) ∧
      y.mem (f + 1 + N + 6 * j' + 1) = f + 1 + N + 6 * j' + 2 ∧
      y.mem (f + 1 + N + 6 * j' + 2) = 2 ∧ y.mem (f + 1 + N + 6 * j' + 3) = k ∧
      y.mem (f + 1 + N + 6 * j' + 4) = x.mem (x.regs pe1 + 2 + j' / d₂) ∧
      y.mem (f + 1 + N + 6 * j' + 5) = x.mem (x.regs pe2 + 2 + j' % d₂)

set_option maxHeartbeats 1000000 in
/-- **One record.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 64} {k d₁ d₂ : ℕ} {E₁ : Fin d₁ → Vec k}
    {E₂ : Fin d₂ → Vec k} {vals : List ℚ} {o f β : ℕ}
    (hE₁ : VecListAt w x.mem (x.regs pe1) E₁ f) (hE₂ : VecListAt w x.mem (x.regs pe2) E₂ f)
    (hnl : x.regs nl = vals.length) (hpv : x.regs pv + vals.length ≤ f)
    (hv : ∀ t < vals.length, RatAt w x.mem (x.mem (x.regs pv + t)) (vals.getD t 0) f)
    (ho : o + d₁ * d₂ ≤ vals.length) (hvb : ∀ v ∈ vals, ratBits v ≤ β)
    (hfit : Fits w (f + alloc (d₁ * d₂))) (y : Data 64)
    (hy : Inv x vals d₂ k o f (d₁ * d₂) (y.regs tt) y) (hlt : y.regs tt < d₁ * d₂) :
    ∃ z, ExecWithin w body y z (IdxOfW.time vals.length β + 38) ∧
      Inv x vals d₂ k o f (d₁ * d₂) (y.regs tt + 1) z ∧ z.regs tt = y.regs tt + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs tt = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pe1, g_pe2, g_pv, g_nl, g_vo, g_voo, g_res, g_d2, g_nr, g_one, g_two, g_base,
    g_k2, g_fr, g_mem, g_f0, g_cells⟩ := hy
  obtain ⟨N, hN⟩ : ∃ N, d₁ * d₂ = N := ⟨_, rfl⟩
  rw [hN] at g_nr g_base g_f0 g_cells hlt hfit ⊢
  have hal : alloc N = 1 + N + 6 * N := rfl
  rw [hal] at hfit
  have hlt' : j < d₁ * d₂ := by rw [hN]; exact hlt
  have hI := pair_div_lt hlt'
  have hJ := pair_mod_lt hlt'
  have hpos : d₂ ≠ 0 := by omega
  obtain ⟨hb₁, -, -, -⟩ := hE₁
  obtain ⟨hb₂, -, -, -⟩ := hE₂
  have hff : Fits w f := hfit.of_le (by omega)
  have f₁ : Fits w (o + j) := hfit.of_le (by omega)
  have f₂ : Fits w (x.regs pv + (o + j)) := hfit.of_le (by omega)
  have hrd₁ : y.mem (x.regs pv + (o + j)) = x.mem (x.regs pv + (o + j)) := g_mem _ (by omega)
  unfold body
  wram_exec [g_voo, hj, g_pv, hrd₁, g_nl, hnl]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 64, 40 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr ht
    have n₁ : r ≠ iPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ iNl := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ iPq := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have hmy : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by rw [em₁, g_mem a ha]
  wram_call (IdxOfW.exec hw (x₁.comap bank) (vals := vals) (q := vals.getD (o + j) 0) (f := f)
      (β := β)
      (by show x₁.regs iNl = vals.length; subst hx₁; wram_simp [g_nl, hnl])
      (by show x₁.regs iPv + vals.length ≤ f
          rw [show x₁.regs iPv = x.regs pv by subst hx₁; wram_simp [g_pv]]; exact hpv)
      (fun t ht => by
        show RatAt w x₁.mem (x₁.mem (x₁.regs iPv + t)) _ f
        rw [show x₁.regs iPv = x.regs pv by subst hx₁; wram_simp [g_pv], hmy _ (by omega)]
        exact (hv t ht).mono_mem hmy)
      (by show RatAt w x₁.mem (x₁.regs iPq) _ f
          rw [show x₁.regs iPq = x.mem (x.regs pv + (o + j)) by subst hx₁; wram_simp]
          exact (hv (o + j) (by omega)).mono_mem hmy)
      hvb (hvb _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)) hff)
    renamed (natBank_injective _) with y₁ ⟨⟨hidx₁, hmem₁, -, -, -⟩, hout₁⟩
  have hidx₁' : y₁.regs iIdx = vals.idxOf (vals.getD (o + j) 0) := hidx₁
  have hmem₁' : y₁.mem = y.mem := by rw [hmem₁, em₁]
  have k₁ : ∀ r : Fin 64, 40 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr ht => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr ht]
  have y₁tt : y₁.regs tt = j := by rw [k₁ tt (by decide) (by decide), hj]
  have y₁base : y₁.regs base = f + 1 + N := by rw [k₁ base (by decide) (by decide), g_base]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), g_two]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁k2 : y₁.regs k2 = k := by rw [k₁ k2 (by decide) (by decide), g_k2]
  have y₁d2 : y₁.regs d2 = d₂ := by rw [k₁ d2 (by decide) (by decide), g_d2]
  have y₁pe1 : y₁.regs pe1 = x.regs pe1 := by rw [k₁ pe1 (by decide) (by decide), g_pe1]
  have y₁pe2 : y₁.regs pe2 = x.regs pe2 := by rw [k₁ pe2 (by decide) (by decide), g_pe2]
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide) (by decide), g_res]
  have hR : f + 1 + N + 6 * j + 5 < f + 1 + N + 6 * N := by omega
  have f₃ : Fits w (j + j + j + (j + j + j)) := hfit.of_le (by omega)
  have f₃' : Fits w (j + j + j) := hfit.of_le (by omega)
  have f₃'' : Fits w (j + j) := hfit.of_le (by omega)
  have f₄ : Fits w (f + 1 + N + 6 * j + 5) := hfit.of_le (by omega)
  have f₄' : Fits w (f + 1 + N + (j + j + j + (j + j + j))) := hfit.of_le (by omega)
  have e6 : f + 1 + N + (j + j + j + (j + j + j)) = f + 1 + N + 6 * j := by omega
  have f₅ : Fits w (x.regs pe1 + 2 + j / d₂) := hfit.of_le (by omega)
  have f₆ : Fits w (x.regs pe2 + 2 + j % d₂) := hfit.of_le (by omega)
  have f₇ : Fits w (x.regs pe1 + 2) := hfit.of_le (by omega)
  have f₈ : Fits w (x.regs pe2 + 2) := hfit.of_le (by omega)
  have f₉ : Fits w (f + 1 + j) := hfit.of_le (by omega)
  have f₁₀ : Fits w (j + 1) := hfit.of_le (by omega)
  have f₁₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have f₁₂ : Fits w (j / d₂) := hfit.of_le (by omega)
  have f₁₃ : Fits w (j % d₂) := hfit.of_le (by omega)
  have hr₁ : y₁.mem (x.regs pe1 + 2 + j / d₂) = x.mem (x.regs pe1 + 2 + j / d₂) := by
    rw [hmem₁', g_mem _ (by omega)]
  have hr₂ : y₁.mem (x.regs pe2 + 2 + j % d₂) = x.mem (x.regs pe2 + 2 + j % d₂) := by
    rw [hmem₁', g_mem _ (by omega)]
  wram_exec [y₁tt, y₁base, hidx₁', y₁two, y₁one, y₁k2, y₁d2, y₁pe1, y₁pe2, hr₁, hr₂, y₁res, e6]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_,
    fun j' hj' => ?_⟩, by wram_simp [y₁tt]⟩
  · wram_simp [y₁pe1]
  · wram_simp [y₁pe2]
  · wram_simp; rw [k₁ pv (by decide) (by decide), g_pv]
  · wram_simp; rw [k₁ nl (by decide) (by decide), g_nl]
  · wram_simp; rw [k₁ vo (by decide) (by decide), g_vo]
  · wram_simp; rw [k₁ vo (by decide) (by decide), g_voo]
  · wram_simp [y₁res]
  · wram_simp [y₁d2]
  · wram_simp; rw [k₁ nr (by decide) (by decide), g_nr]
  · wram_simp [y₁one]
  · wram_simp [y₁two]
  · wram_simp [y₁base]
  · wram_simp [y₁k2]
  · wram_simp; rw [k₁ frontier (by decide) (by decide), g_fr]
  · wram_simp; rw [hmem₁', g_mem c hc]
  · wram_simp; rw [hmem₁', g_f0]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
    · obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆⟩ := g_cells j' hj''
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp <;> rw [hmem₁'] <;> assumption
    · rw [hj'']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp

/-- **The colored records** (refines `List.ofFn (recF E₁ E₂ vals o)`, i.e. `pairRecords` through
`pairRecords_eq_ofFn`). For `w ≥ 2`, lists of vectors `E₁`, `E₂` at `pe1`, `pe2` (`VecListAt`),
values `vals` given by the pointer array at `pv` (`RatAt`, the length in `nl`), the offset `o` in
`vo` with `o + |E₁| |E₂| ≤ |vals|`, all below the frontier `f`, entries of the values of at most `β`
bits and `f + alloc (|E₁| |E₂|)` fitting a word, the program writes the list of the
`|E₁| |E₂|` records `(vals.idxOf vals[o + t], [E₁ (t / |E₂|), E₂ (t % |E₂|)])` (`RecordListAt`)
at `f`, leaves `f` in `res` and sets the frontier to `f + alloc (|E₁| |E₂|)`, within
`time (|E₁| |E₂|) |vals| β` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 64) {k d₁ d₂ : ℕ} {E₁ : Fin d₁ → Vec k}
    {E₂ : Fin d₂ → Vec k} {vals : List ℚ} {o f β : ℕ} (hf : x.regs frontier = f)
    (hE₁ : VecListAt w x.mem (x.regs pe1) E₁ f) (hE₂ : VecListAt w x.mem (x.regs pe2) E₂ f)
    (hnl : x.regs nl = vals.length) (hpv : x.regs pv + vals.length ≤ f)
    (hv : ∀ t < vals.length, RatAt w x.mem (x.mem (x.regs pv + t)) (vals.getD t 0) f)
    (hvo : x.regs vo = o) (ho : o + d₁ * d₂ ≤ vals.length) (hvb : ∀ v ∈ vals, ratBits v ≤ β)
    (hfit : Fits w (f + alloc (d₁ * d₂))) :
    ∃ y, ExecWithin w program x y (time (d₁ * d₂) vals.length β) ∧ y.regs res = f ∧
      ShellCoW.RecordListAt w y.mem f (List.ofFn (recF E₁ E₂ vals o)) (y.regs frontier) ∧
      y.regs frontier = f + alloc (d₁ * d₂) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pe1 = x.regs pe1 ∧ y.regs pe2 = x.regs pe2 ∧ y.regs pv = x.regs pv ∧
      y.regs nl = x.regs nl ∧ y.regs vo = x.regs vo := by
  have hE₁' := hE₁
  have hE₂' := hE₂
  obtain ⟨hb₁, hd₁, hk₁, hV₁⟩ := hE₁'
  obtain ⟨hb₂, hd₂, -, hV₂⟩ := hE₂'
  obtain ⟨N, hN⟩ : ∃ N, d₁ * d₂ = N := ⟨_, rfl⟩
  have hal : alloc N = 1 + N + 6 * N := rfl
  rw [hN, hal] at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hpe1 : Fits w (x.regs pe1 + 1) := hfit.of_le (by omega)
  have hNf : Fits w N := hfit.of_le (by omega)
  have hN2 : Fits w (N + N) := hfit.of_le (by omega)
  have hN3 : Fits w (N + N + N) := hfit.of_le (by omega)
  have hN6 : Fits w (N + N + N + (N + N + N)) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf1N : Fits w (f + 1 + N) := hfit.of_le (by omega)
  have hfe : Fits w (f + 1 + N + (N + N + N + (N + N + N))) := hfit.of_le (by omega)
  unfold program
  wram_exec [hd₁, hd₂, hk₁, hN, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs tt = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv x vals d₂ k o f (d₁ * d₂) (y₀.regs tt) y₀ := by
    rw [hk₀, hN]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hvo], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hf], fun a ha => by wram_simp,
      by wram_simp, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := tt) (limit := nr)
    (N := d₁ * d₂) (body := body) (Inv x vals d₂ k o f (d₁ * d₂))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_step hw hE₁ hE₂ hnl hpv hv ho hvb
      (by rw [hN, hal]; exact hfit))
    (by rw [hk₀]; exact Nat.zero_le _) hI₀
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_pe1, g_pe2, g_pv, g_nl, g_vo, -, g_res, -, g_nr, -, -, g_base, -, -, g_mem,
    g_f0, g_cells⟩ := hI₁
  rw [hN] at g_nr g_base g_f0 g_cells
  wram_exec [g_nr, g_base]
  have hT : N * (IdxOfW.time vals.length β + 38 + 2) = N * (IdxOfW.time vals.length β + 40) := by
    ring
  refine ⟨by unfold time; rw [hN]; omega, by wram_simp [g_res], ?_, by wram_simp; rw [hN, hal]; omega,
    fun a ha => by wram_simp; exact g_mem a ha, by wram_simp [g_pe1], by wram_simp [g_pe2],
    by wram_simp [g_pv], by wram_simp [g_nl], by wram_simp [g_vo]⟩
  wram_simp
  refine ⟨by rw [List.length_ofFn, hN]; omega, by rw [List.length_ofFn, hN]; exact g_f0,
    fun i hi => ?_⟩
  have hi' : i < N := by rw [List.length_ofFn, hN] at hi; exact hi
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆⟩ := g_cells i hi'
  rw [List.getElem_ofFn, c₀]
  have hiN : i < d₁ * d₂ := by rw [hN]; exact hi'
  refine ⟨by omega, by rw [c₁]; rfl, ?_⟩
  rw [c₂]
  refine ⟨by simp only [recF, List.length_cons, List.length_nil]; omega,
    by rw [c₃]; rfl, by rw [c₄, ← hk₁], fun q => ?_⟩
  match q with
  | ⟨0, _⟩ =>
    have e : f + 1 + N + 6 * i + 2 + 2 + 0 = f + 1 + N + 6 * i + 4 := by omega
    simp only [e, c₅]
    exact RatVec.vecAt_mono ((hV₁ (pairI ⟨i, hiN⟩)).mono_mem g_mem) (by omega)
  | ⟨1, _⟩ =>
    have e : f + 1 + N + 6 * i + 2 + 2 + 1 = f + 1 + N + 6 * i + 5 := by omega
    simp only [e, c₆]
    exact RatVec.vecAt_mono ((hV₂ (pairJ ⟨i, hiN⟩)).mono_mem g_mem) (by omega)

/-- **The colored records on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 64 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k d₁ d₂ : ℕ} {E₁ : Fin d₁ → Vec k} {E₂ : Fin d₂ → Vec k} {vals : List ℚ} {o f β : ℕ}
    (hf : x.regs (g frontier) = f) (hE₁ : VecListAt w x.mem (x.regs (g pe1)) E₁ f)
    (hE₂ : VecListAt w x.mem (x.regs (g pe2)) E₂ f) (hnl : x.regs (g nl) = vals.length)
    (hpv : x.regs (g pv) + vals.length ≤ f)
    (hv : ∀ t < vals.length, RatAt w x.mem (x.mem (x.regs (g pv) + t)) (vals.getD t 0) f)
    (hvo : x.regs (g vo) = o) (ho : o + d₁ * d₂ ≤ vals.length)
    (hvb : ∀ v ∈ vals, ratBits v ≤ β) (hfit : Fits w (f + alloc (d₁ * d₂))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (d₁ * d₂) vals.length β) ∧
      y.regs (g res) = f ∧
      ShellCoW.RecordListAt w y.mem f (List.ofFn (recF E₁ E₂ vals o)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc (d₁ * d₂) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pe1) = x.regs (g pe1) ∧ y.regs (g pe2) = x.regs (g pe2) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g nl) = x.regs (g nl) ∧
      y.regs (g vo) = x.regs (g vo) ∧ ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hE₁ hE₂ hnl hpv hv hvo ho hvb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end RecordsW

/-! ### `HalvesW`: the halves of a family of vectors of the external sum -/

namespace HalvesW

/-- Bank register `ArrayCopy.src`. -/
abbrev cSrc : Fin 32 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev cDst : Fin 32 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev cLen : Fin 32 := 2
/-- The address of the family `R` (`VecListAt`; preserved). -/
abbrev pr : Fin 32 := 8
/-- The frontier. -/
abbrev frontier : Fin 32 := 9
/-- The result: the address of the list of halves, the initial frontier. -/
abbrev res : Fin 32 := 10
/-- The number `D` of vectors. -/
abbrev dd : Fin 32 := 11
/-- `2 D`. -/
abbrev d2 : Fin 32 := 12
/-- The length `m` of the halves (an input; preserved). -/
abbrev mm : Fin 32 := 13
/-- The counter. -/
abbrev qq : Fin 32 := 15
/-- The vector of `R` of the current half. -/
abbrev kk : Fin 32 := 16
/-- The offset of the current half (`0` or `m`). -/
abbrev off : Fin 32 := 17
/-- The address of the first half. -/
abbrev base : Fin 32 := 18
/-- Scratch. -/
abbrev t : Fin 32 := 19
/-- The address of the current half. -/
abbrev v : Fin 32 := 20
/-- Scratch address. -/
abbrev a : Fin 32 := 21
/-- Constant one. -/
abbrev one : Fin 32 := 22
/-- Constant two. -/
abbrev two : Fin 32 := 23
/-- Constant zero. -/
abbrev zero : Fin 32 := 24

/-- The bank of `ArrayCopy`. -/
abbrev bank : Fin 7 → Fin 32 := natBank (by norm_num)

/-- The vector of `R` and the offset of half `q`. -/
def sel : Code .standard 32 := ram[
  if qq < dd then [ kk ← qq; off ← zero ] else [ kk ← qq - dd; off ← mm ] ]

/-- Half `q`: the length `m` and the `m` pointers of the half (`ArrayCopy`) at
`base + q (m + 1)`, and its address in the cell `res + 2 + q`. -/
def body : Code .standard 32 := ram[
  ⟪sel⟫;
  t ← pr + two; t ← t + kk; t ← *t;
  v ← qq * mm; v ← v + qq; v ← base + v; *v ← mm;
  cSrc ← t + one; cSrc ← cSrc + off; cDst ← v + one; cLen ← mm;
  ⟪ArrayCopy.program.rename bank⟫;
  a ← res + two; a ← a + qq; *a ← v; qq ← qq + one ]

/-- **The halves**: the header `2 D, m`, `2 D` pointer cells, then the halves. -/
def program : Code .standard 32 := ram[
  one ← #1; two ← #2; zero ← #0; dd ← *pr;
  d2 ← dd + dd; res ← frontier; *res ← d2; a ← res + one; *a ← mm; base ← res + two;
  base ← base + d2; qq ← #0;
  while qq < d2 do [ ⟪body⟫ ];
  t ← d2 * mm; t ← t + d2; frontier ← base + t ]

/-- The instruction bound for `D` vectors of length `2 m`. -/
def time (D m : ℕ) : ℕ := (D + D) * (7 * m + 32) + 40

/-- The cells allocated. -/
def alloc (D m : ℕ) : ℕ := 2 + (D + D) + (D + D) * (m + 1)

/-- The vector of `R` of half `q`. -/
def kq (D q : ℕ) : ℕ := if q < D then q else q - D

/-- The offset of half `q`. -/
def offq (D m q : ℕ) : ℕ := if q < D then 0 else m

/-- **The selection of the vector and the offset.** -/
theorem sel_exec {w : ℕ} (y : Data 32) {D m q : ℕ} (hq : y.regs qq = q) (hd : y.regs dd = D)
    (hz : y.regs zero = 0) (hm : y.regs mm = m) (hfit : Fits w q) :
    ∃ z, ExecWithin w sel y z 4 ∧ z.regs kk = kq D q ∧ z.regs off = offq D m q ∧
      z.mem = y.mem ∧ ∀ r : Fin 32, r ≠ kk → r ≠ off → z.regs r = y.regs r := by
  by_cases hqD : q < D
  · unfold sel
    wram_exec [hq, hd, hqD, hz]
    refine ⟨by wram_simp; simp [kq, hqD], by wram_simp; simp [offq, hqD], by wram_simp,
      fun r h₁ h₂ => by wram_simp⟩
  · have f₁ : Fits w (q - D) := hfit.of_le (by omega)
    unfold sel
    wram_exec [hq, hd, hqD, hm]
    refine ⟨by wram_simp; simp [kq, hqD], by wram_simp; simp [offq, hqD], by wram_simp,
      fun r h₁ h₂ => by wram_simp⟩

/-- The invariant of the loop after `q` halves. -/
def Inv (x : Data 32) (D m f : ℕ) (q : ℕ) (y : Data 32) : Prop :=
  y.regs pr = x.regs pr ∧ y.regs res = f ∧ y.regs dd = D ∧ y.regs d2 = D + D ∧
    y.regs mm = m ∧ y.regs base = f + 2 + (D + D) ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs frontier = f ∧
    (∀ a < f, y.mem a = x.mem a) ∧ y.mem f = D + D ∧ y.mem (f + 1) = m ∧
    ∀ q' < q, y.mem (f + 2 + q') = f + 2 + (D + D) + q' * (m + 1) ∧
      y.mem (f + 2 + (D + D) + q' * (m + 1)) = m ∧
      ∀ i < m, y.mem (f + 2 + (D + D) + q' * (m + 1) + 1 + i) =
        x.mem (x.mem (x.regs pr + 2 + kq D q') + 1 + offq D m q' + i)

set_option maxHeartbeats 1000000 in
/-- **One half.** -/
theorem body_step {w : ℕ} {x : Data 32} {D m f : ℕ} {R : Fin D → Vec (m + m)}
    (hR : VecListAt w x.mem (x.regs pr) R f) (hfit : Fits w (f + alloc D m)) (y : Data 32)
    (hy : Inv x D m f (y.regs qq) y) (hlt : y.regs qq < D + D) :
    ∃ z, ExecWithin w body y z (7 * m + 30) ∧ Inv x D m f (y.regs qq + 1) z ∧
      z.regs qq = y.regs qq + 1 := by
  obtain ⟨q, hq⟩ : ∃ q, y.regs qq = q := ⟨_, rfl⟩
  rw [hq] at hy hlt ⊢
  obtain ⟨g_pr, g_res, g_dd, g_d2, g_mm, g_base, g_one, g_two, g_zero, g_fr, g_mem, g_f0,
    g_f1, g_cells⟩ := hy
  have hal : alloc D m = 2 + (D + D) + (D + D) * (m + 1) := rfl
  rw [hal] at hfit
  have hqm : (q + 1) * (m + 1) ≤ (D + D) * (m + 1) := Nat.mul_le_mul_right _ hlt
  have hqm' : (q + 1) * (m + 1) = q * (m + 1) + (m + 1) := Nat.succ_mul _ _
  obtain ⟨hb, -, -, hV⟩ := hR
  have hk : kq D q < D := by unfold kq; split_ifs <;> omega
  have ho : offq D m q ≤ m := by unfold offq; split_ifs <;> omega
  have hVk := hV ⟨kq D q, hk⟩
  obtain ⟨hVp, hVn, -⟩ := hVk
  obtain ⟨p, hp⟩ : ∃ p, x.mem (x.regs pr + 2 + kq D q) = p := ⟨_, rfl⟩
  simp only [hp] at hVp hVn
  obtain ⟨V, hVdef⟩ : ∃ V, f + 2 + (D + D) + q * (m + 1) = V := ⟨_, rfl⟩
  have f₀ : Fits w q := hfit.of_le (by omega)
  have f₁ : Fits w (x.regs pr + 2 + kq D q) := hfit.of_le (by omega)
  have f₁' : Fits w (x.regs pr + 2) := hfit.of_le (by omega)
  have f₂ : Fits w (q * (m + 1)) := hfit.of_le (by omega)
  have hqm2 : q * (m + 1) = q * m + q := by ring
  have f₂' : Fits w (q * m) := hfit.of_le (by omega)
  have f₂'' : Fits w (q * m + q) := hfit.of_le (by omega)
  have f₃ : Fits w V := hfit.of_le (by omega)
  have f₄ : Fits w (V + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (p + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (p + 1 + offq D m q) := hfit.of_le (by omega)
  have f₇ : Fits w (f + 2 + q) := hfit.of_le (by omega)
  have f₈ : Fits w (f + 2) := hfit.of_le (by omega)
  have f₉ : Fits w (q + 1) := hfit.of_le (by omega)
  have hrd : y.mem (x.regs pr + 2 + kq D q) = p := by rw [g_mem _ (by omega), hp]
  unfold body
  wram_exec
  obtain ⟨z₀, hz₀, z₀kk, z₀off, z₀mem, z₀regs⟩ := sel_exec y (D := D) (m := m) hq g_dd g_zero g_mm f₀
  refine WP.of_execWithin hz₀ ?_
  have r₀ : ∀ r : Fin 32, r ≠ kk → r ≠ off → z₀.regs r = y.regs r := z₀regs
  have z₀pr : z₀.regs pr = x.regs pr := by rw [r₀ pr (by decide) (by decide), g_pr]
  have z₀two : z₀.regs two = 2 := by rw [r₀ two (by decide) (by decide), g_two]
  have z₀qq : z₀.regs qq = q := by rw [r₀ qq (by decide) (by decide), hq]
  have z₀base : z₀.regs base = f + 2 + (D + D) := by rw [r₀ base (by decide) (by decide), g_base]
  have z₀mm : z₀.regs mm = m := by rw [r₀ mm (by decide) (by decide), g_mm]
  have z₀one : z₀.regs one = 1 := by rw [r₀ one (by decide) (by decide), g_one]
  have hrd' : z₀.mem (x.regs pr + 2 + kq D q) = p := by rw [z₀mem, hrd]
  have eV : f + 2 + (D + D) + (q * m + q) = V := by rw [← hqm2]; exact hVdef
  wram_exec [z₀pr, z₀two, z₀kk, hrd', z₀qq, z₀base, eV, z₀mm, z₀one, z₀off]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update z₀.mem V m := by subst hx₁; wram_simp
  have e₁ : x₁.regs cSrc = p + 1 + offq D m q := by subst hx₁; wram_simp
  have e₂ : x₁.regs cDst = V + 1 := by subst hx₁; wram_simp
  have e₃ : x₁.regs cLen = m := by subst hx₁; wram_simp [z₀mm]
  have g₁ : ∀ r : Fin 32, 8 ≤ r.val → r ≠ t → r ≠ v → r ≠ kk → r ≠ off →
      x₁.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ cSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cDst := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ cLen := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp; exact r₀ r h₃ h₄
  wram_call (arrayCopy_exec_vals (x₁.comap bank) (hfit.of_le (by omega)) e₁ e₂ e₃
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₁ ⟨hm₁, hout₁⟩
  have k₁ : ∀ r : Fin 32, 8 ≤ r.val → r ≠ t → r ≠ v → r ≠ kk → r ≠ off →
      y₁.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ h₄ => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr h₁ h₂ h₃ h₄]
  have y₁res : y₁.regs res = f := by
    rw [k₁ res (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  have y₁two : y₁.regs two = 2 := by
    rw [k₁ two (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  have y₁qq : y₁.regs qq = q := by
    rw [k₁ qq (by decide) (by decide) (by decide) (by decide) (by decide), hq]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  have y₁v : y₁.regs v = V := by rw [hout₁ v (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  have hmem₁ : ∀ c, y₁.mem c = ArrayCopy.copyPrefix (Function.update z₀.mem V m)
      (p + 1 + offq D m q) (V + 1) m c := fun c => by rw [hm₁, em₁]
  have hlow : ∀ c, c < V → y₁.mem c = y.mem c := fun c hc => by
    rw [hmem₁, ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega), z₀mem]
  wram_exec [y₁res, y₁two, y₁qq, y₁v, y₁one]
  refine ⟨⟨?_, by wram_simp [y₁res], ?_, ?_, ?_, ?_, by wram_simp [y₁one], by wram_simp [y₁two],
    ?_, ?_, fun c hc => ?_, ?_, ?_, fun q' hq' => ?_⟩, by wram_simp [y₁qq]⟩
  · wram_simp; rw [k₁ pr (by decide) (by decide) (by decide) (by decide) (by decide), g_pr]
  · wram_simp; rw [k₁ dd (by decide) (by decide) (by decide) (by decide) (by decide), g_dd]
  · wram_simp; rw [k₁ d2 (by decide) (by decide) (by decide) (by decide) (by decide), g_d2]
  · wram_simp; rw [k₁ mm (by decide) (by decide) (by decide) (by decide) (by decide), g_mm]
  · wram_simp; rw [k₁ base (by decide) (by decide) (by decide) (by decide) (by decide), g_base]
  · wram_simp; rw [k₁ zero (by decide) (by decide) (by decide) (by decide) (by decide), g_zero]
  · wram_simp; rw [k₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide), g_fr]
  · wram_simp; rw [hlow c (by omega), g_mem c hc]
  · wram_simp; rw [hlow f (by omega), g_f0]
  · wram_simp; rw [hlow (f + 1) (by omega), g_f1]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with hq'' | hq''
    · obtain ⟨c₁, c₂, c₃⟩ := g_cells q' hq''
      have hq'm : (q' + 1) * (m + 1) ≤ q * (m + 1) := Nat.mul_le_mul_right _ hq''
      have hq'm' : (q' + 1) * (m + 1) = q' * (m + 1) + (m + 1) := Nat.succ_mul _ _
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · wram_simp; rw [hlow _ (by omega), c₁]
      · wram_simp; rw [hlow _ (by omega), c₂]
      · wram_simp; rw [hlow _ (by omega), c₃ i hi]
    · rw [hq'']
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · wram_simp; omega
      · wram_simp
        rw [hVdef, hmem₁, ArrayCopy.copyPrefix_outside (by omega), Function.update_self]
      · wram_simp
        rw [hVdef, hmem₁, show V + 1 + i = (V + 1) + i by omega, ArrayCopy.copyPrefix_read hi,
          Function.update_of_ne (by omega), z₀mem, g_mem _ (by omega), hp]

/-- **The halves** (refines `halves`). For a family `R` of `D` vectors of length `2 m` at `pr`
(`VecListAt`) below the frontier `f`, with `f + alloc D m` fitting a word, the program writes the
list `halves R` of the `2 D` halves (`VecListAt`, entries shared with `R`) at `f`, leaves `f` in
`res` and sets the frontier to `f + alloc D m`, within `time D m` instructions. Memory below `f` and
the register `pr` are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {D m f : ℕ} {R : Fin D → Vec (m + m)}
    (hf : x.regs frontier = f) (hR : VecListAt w x.mem (x.regs pr) R f) (hm : x.regs mm = m)
    (hfit : Fits w (f + alloc D m)) :
    ∃ y, ExecWithin w program x y (time D m) ∧ y.regs res = f ∧
      VecListAt w y.mem f (halves R) (y.regs frontier) ∧ y.regs frontier = f + alloc D m ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pr = x.regs pr ∧ y.regs mm = x.regs mm := by
  have hR' := hR
  obtain ⟨hb, hd, hk, hV⟩ := hR'
  have hal : alloc D m = 2 + (D + D) + (D + D) * (m + 1) := rfl
  rw [hal] at hfit
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hDD : Fits w (D + D) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hfD : Fits w (f + 2 + (D + D)) := hfit.of_le (by omega)
  have hDm2 : (D + D) * (m + 1) = (D + D) * m + (D + D) := by ring
  have hDm : Fits w ((D + D) * m) := hfit.of_le (by omega)
  have hDm' : Fits w ((D + D) * m + (D + D)) := hfit.of_le (by omega)
  have hfe : Fits w (f + 2 + (D + D) + ((D + D) * m + (D + D))) := hfit.of_le (by omega)
  unfold program
  wram_exec [hd, hf, hm]
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs qq = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv x D m f (y₀.regs qq) y₀ := by
    rw [hk₀]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hm],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf],
      fun a ha => by wram_simp, by wram_simp, by wram_simp, fun q' hq' => absurd hq' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := qq) (limit := d2)
    (N := D + D) (body := body) (Inv x D m f) (fun y hy => hy.2.2.2.1)
    (body_step hR (by rw [hal]; exact hfit)) (by rw [hk₀]; exact Nat.zero_le _) hI₀
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_pr, g_res, -, g_d2, g_mm, g_base, -, -, -, -, g_mem, g_f0, g_f1, g_cells⟩ := hI₁
  wram_exec [g_d2, g_mm, g_base]
  have hT : (D + D) * (7 * m + 30 + 2) = (D + D) * (7 * m + 32) := by ring
  refine ⟨by unfold time; omega, by wram_simp [g_res], ?_, by wram_simp; rw [hal]; omega,
    fun a ha => by wram_simp; exact g_mem a ha, by wram_simp [g_pr], by wram_simp [g_mm, hm]⟩
  wram_simp
  refine ⟨by omega, g_f0, g_f1, fun q => ?_⟩
  obtain ⟨c₁, c₂, c₃⟩ := g_cells q q.2
  have hqm : ((q : ℕ) + 1) * (m + 1) ≤ (D + D) * (m + 1) := Nat.mul_le_mul_right _ q.2
  have hqm' : ((q : ℕ) + 1) * (m + 1) = q * (m + 1) + (m + 1) := Nat.succ_mul _ _
  rw [c₁]
  refine ⟨by omega, c₂, fun i => ?_⟩
  rw [c₃ i i.2, halves_val]
  have hk : kq D q < D := by unfold kq; split_ifs <;> omega
  have hVk := hV ⟨kq D q, hk⟩
  obtain ⟨-, -, hent⟩ := hVk
  by_cases hqD : (q : ℕ) < D
  · rw [dite_eq_left hqD]
    have ek : kq D q = q := by simp [kq, hqD]
    have eo : offq D m q = 0 := by simp [offq, hqD]
    have := hent (Fin.castAdd m i)
    simp only [Fin.val_castAdd] at this
    simp only [ek] at this
    rw [ek, eo, Nat.add_zero]
    refine RatAt.mono (this.mono_mem g_mem) ?_
    omega
  · rw [dite_eq_right hqD]
    have ek : kq D q = q - D := by simp [kq, hqD]
    have eo : offq D m q = m := by simp [offq, hqD]
    have := hent (Fin.natAdd m i)
    simp only [Fin.val_natAdd] at this
    simp only [ek] at this
    rw [ek, eo, Nat.add_assoc]
    refine RatAt.mono (this.mono_mem g_mem) ?_
    omega

/-- **The halves on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 32 → Fin r) (hg : g.Injective) (x : Data r) {D m f : ℕ}
    {R : Fin D → Vec (m + m)} (hf : x.regs (g frontier) = f)
    (hR : VecListAt w x.mem (x.regs (g pr)) R f) (hm : x.regs (g mm) = m)
    (hfit : Fits w (f + alloc D m)) :
    ∃ y, ExecWithin w (program.rename g) x y (time D m) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (halves R) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc D m ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pr) = x.regs (g pr) ∧ y.regs (g mm) = x.regs (g mm) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hR hm hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HalvesW

/-! ### `CoordsDW`: the doubled coordinates of the descent -/

/-- **A doubled vector.** The cells `[2 D, p₀, …, p_{D-1}, p₀, …, p_{D-1}]` at `dv`, copied from the
pointer array of a vector `v` (`VecAt`), form the vector `Fin.append v v`. -/
theorem vecAt_doubled {w : ℕ} {m₀ m : ℕ → ℕ} {c F0 F dv F' D : ℕ} {v : Fin D → ℚ}
    (hv : VecAt w m₀ c v F0) (hm : ∀ a < F, m a = m₀ a) (hF0 : F0 ≤ F)
    (h0 : m dv = D + D) (h1 : ∀ i < D, m (dv + 1 + i) = m₀ (c + 1 + i))
    (h2 : ∀ i < D, m (dv + 1 + D + i) = m₀ (c + 1 + i)) (hdv : dv + (D + D) < F')
    (hFF : F ≤ F') : VecAt w m dv (Fin.append v v) F' := by
  obtain ⟨-, -, hent⟩ := hv
  refine ⟨hdv, h0, fun i => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.val_castAdd, h1 i i.2]
    exact (((hent i).mono hF0).mono_mem hm).mono hFF
  | right i =>
    rw [Fin.append_right, Fin.val_natAdd, show dv + 1 + (D + (i : ℕ)) = dv + 1 + D + i by omega,
      h2 i i.2]
    exact (((hent i).mono hF0).mono_mem hm).mono hFF

namespace CoordsDW

open Cslib.LinearAlgebra

/-- Bank register `RatSolveW.pa`. -/
abbrev sPa : Fin 150 := 111
/-- Bank register `RatSolveW.pb`. -/
abbrev sPb : Fin 150 := 112
/-- Bank register `RatSolveW.beta`. -/
abbrev sBeta : Fin 150 := 113
/-- Bank register `RatSolveW.half`. -/
abbrev sHalf : Fin 150 := 114
/-- Bank register `RatSolveW.frontier`. -/
abbrev sFrontier : Fin 150 := 115
/-- Bank register `RatSolveW.res`. -/
abbrev sRes : Fin 150 := 116
/-- Bank register `RatSolveW.flag`. -/
abbrev sFlag : Fin 150 := 117
/-- Bank register `ArrayCopy.src`. -/
abbrev cSrc : Fin 150 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev cDst : Fin 150 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev cLen : Fin 150 := 2
/-- The column table of `S` (`RatTableAt`; preserved). -/
abbrev pt : Fin 150 := 124
/-- The family `B` (`VecListAt`; preserved). -/
abbrev pB : Fin 150 := 125
/-- The zero vector of length `D` (`VecAt`; preserved). -/
abbrev zv : Fin 150 := 126
/-- The number `D` of columns (preserved). -/
abbrev dd : Fin 150 := 127
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 150 := 128
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 150 := 129
/-- The frontier. -/
abbrev frontier : Fin 150 := 130
/-- The result: the array of pointers to the doubled coordinate vectors. -/
abbrev res : Fin 150 := 131
/-- The number `e` of vectors of `B`. -/
abbrev ne : Fin 150 := 132
/-- The counter. -/
abbrev jj : Fin 150 := 133
/-- Constant one. -/
abbrev one : Fin 150 := 134
/-- Constant two. -/
abbrev two : Fin 150 := 135
/-- The current coordinate vector. -/
abbrev c : Fin 150 := 136
/-- The current doubled vector. -/
abbrev dv : Fin 150 := 137
/-- Scratch. -/
abbrev t : Fin 150 := 138
/-- Scratch address. -/
abbrev a : Fin 150 := 139
/-- `2 D`. -/
abbrev d2 : Fin 150 := 140

/-- The bank of `RatSolveW`. -/
abbrev sbank : Fin 124 → Fin 150 := natBank (by norm_num)
/-- The bank of `ArrayCopy`. -/
abbrev cbank : Fin 7 → Fin 150 := natBank (by norm_num)

/-- The solve of system `j` (`RatSolveW`), and the coordinate vector (the solution or `0`). -/
def solve : Code .standard 150 := ram[
  a ← pB + two; a ← a + jj; a ← *a;
  sPa ← pt; sPb ← a; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪RatSolveW.program.rename sbank⟫;
  frontier ← sFrontier;
  if sFlag = one then [ c ← sRes ] else [ c ← zv ] ]

/-- The doubled vector at the frontier and the copied array of pointers extended by it. -/
def dbl : Code .standard 150 := ram[
  dv ← frontier; *dv ← d2;
  cSrc ← c + one; cDst ← dv + one; cLen ← dd; ⟪ArrayCopy.program.rename cbank⟫;
  cSrc ← c + one; t ← dv + one; cDst ← t + dd; cLen ← dd; ⟪ArrayCopy.program.rename cbank⟫;
  t ← dv + one; frontier ← t + d2;
  cSrc ← res; cDst ← frontier; cLen ← jj; ⟪ArrayCopy.program.rename cbank⟫;
  t ← frontier + jj; *t ← dv; res ← frontier; frontier ← t + one; jj ← jj + one ]

/-- System `j`. -/
def body : Code .standard 150 := ram[ ⟪solve⟫; ⟪dbl⟫ ]

/-- **The doubled coordinates** of the vectors of `B` in `S`. -/
def program : Code .standard 150 := ram[
  one ← #1; two ← #2; ne ← *pB; d2 ← dd + dd; res ← frontier; jj ← #0;
  while jj < ne do [ ⟪body⟫ ] ]

/-- The cells allocated by one system. -/
def stepAlloc (m D e b : ℕ) : ℕ := RatSolveW.alloc m D b (relK m D b) + (D + D + 1) + e + 1

/-- The instruction bound of one system. -/
def bodyTime (m D e b : ℕ) : ℕ := RatSolveW.time m D b (relK m D b) + 7 * (D + D) + 7 * e + 60

/-- The instruction bound for `e` systems of `m` equations in `D` unknowns. -/
def time (m D e b : ℕ) : ℕ := e * (bodyTime m D e b + 2) + 20

/-- The cells allocated. -/
def alloc (m D e b : ℕ) : ℕ := e * stepAlloc m D e b

/-- The invariant of the loop after `j` systems. -/
def Inv (w : ℕ) (x : Data 150) {D m e : ℕ} (S : Fin D → Vec m) (B : Fin e → Vec m) (f A : ℕ)
    (j : ℕ) (y : Data 150) : Prop :=
  y.regs pt = x.regs pt ∧ y.regs pB = x.regs pB ∧ y.regs zv = x.regs zv ∧ y.regs dd = D ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs ne = e ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs d2 = D + D ∧ f ≤ y.regs res ∧ y.regs res + j ≤ y.regs frontier ∧
    y.regs frontier ≤ f + j * A ∧ (∀ a < f, y.mem a = x.mem a) ∧
    ∀ (j' : ℕ) (hj' : j' < e), j' < j →
      VecAt w y.mem (y.mem (y.regs res + j'))
        (Fin.append (coordsOr S (B ⟨j', hj'⟩)) (coordsOr S (B ⟨j', hj'⟩))) (y.regs frontier)


set_option maxHeartbeats 2000000 in
/-- **The doubled vector and the extended array.** -/
theorem dbl_exec {w : ℕ} (y : Data 150) {D : ℕ} {v : Fin D → ℚ} {P F C j : ℕ}
    (hres : y.regs res = P) (hfr : y.regs frontier = F) (hc : y.regs c = C) (hjj : y.regs jj = j)
    (hdd : y.regs dd = D) (hd2 : y.regs d2 = D + D) (hone : y.regs one = 1) (hP : P + j ≤ F)
    (hC : VecAt w y.mem C v F) (hfit : Fits w (F + (D + D + 1) + j + 1)) :
    ∃ z, ExecWithin w dbl y z (7 * (D + D) + 7 * j + 40) ∧
      z.regs res = F + 1 + (D + D) ∧ z.regs frontier = F + 1 + (D + D) + j + 1 ∧
      z.regs jj = j + 1 ∧ (∀ a < F, z.mem a = y.mem a) ∧
      (∀ i < j, z.mem (F + 1 + (D + D) + i) = y.mem (P + i)) ∧
      z.mem (F + 1 + (D + D) + j) = F ∧
      VecAt w z.mem F (Fin.append v v) (F + 1 + (D + D) + j + 1) ∧
      ∀ r : Fin 150, 124 ≤ r.val → r ≠ dv → r ≠ t → r ≠ res → r ≠ frontier → r ≠ jj →
        z.regs r = y.regs r := by
  have hCF : C + D < F := hC.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f₁ : Fits w (C + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (F + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (F + 1 + D) := hfit.of_le (by omega)
  have f₄ : Fits w (F + 1 + (D + D)) := hfit.of_le (by omega)
  have f₅ : Fits w (F + 1 + (D + D) + j) := hfit.of_le (by omega)
  have f₆ : Fits w (F + 1 + (D + D) + j + 1) := hfit.of_le (by omega)
  have f₇ : Fits w (j + 1) := hfit.of_le (by omega)
  unfold dbl
  wram_exec [hfr, hd2, hc, hone, hdd]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update y.mem F (D + D) := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ dv → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ cSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cDst := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ cLen := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (arrayCopy_exec_vals (x₁.comap cbank) h1
      (show x₁.regs cSrc = C + 1 by subst hx₁; wram_simp)
      (show x₁.regs cDst = F + 1 by subst hx₁; wram_simp)
      (show x₁.regs cLen = D by subst hx₁; wram_simp)
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₁ ⟨hm₁, hout₁⟩
  have k₁ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ dv → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr h₁]
  have y₁dv : y₁.regs dv = F := by rw [hout₁ dv (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  have y₁c : y₁.regs c = C := by rw [k₁ c (by decide) (by decide), hc]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), hone]
  have y₁dd : y₁.regs dd = D := by rw [k₁ dd (by decide) (by decide), hdd]
  have y₁d2 : y₁.regs d2 = D + D := by rw [k₁ d2 (by decide) (by decide), hd2]
  have y₁res : y₁.regs res = P := by rw [k₁ res (by decide) (by decide), hres]
  have y₁jj : y₁.regs jj = j := by rw [k₁ jj (by decide) (by decide), hjj]
  wram_exec [y₁c, y₁one, y₁dv, y₁dd]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → x₂.regs r = y₁.regs r := by
    intro r hr h₁
    have n₁ : r ≠ cSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cDst := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ cLen := Fin.ne_of_val_ne (by simp; omega)
    subst hx₂; wram_simp
  wram_call (arrayCopy_exec_vals (x₂.comap cbank) h1
      (show x₂.regs cSrc = C + 1 by subst hx₂; wram_simp)
      (show x₂.regs cDst = F + 1 + D by subst hx₂; wram_simp)
      (show x₂.regs cLen = D by subst hx₂; wram_simp)
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → y₂.regs r = y₁.regs r :=
    fun r hr h₁ => by rw [hout₂ r (natBank_ne _ (by omega)), g₂ r hr h₁]
  have y₂dv : y₂.regs dv = F := by rw [k₂ dv (by decide) (by decide), y₁dv]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide), y₁one]
  have y₂d2 : y₂.regs d2 = D + D := by rw [k₂ d2 (by decide) (by decide), y₁d2]
  have y₂res : y₂.regs res = P := by rw [k₂ res (by decide) (by decide), y₁res]
  have y₂jj : y₂.regs jj = j := by rw [k₂ jj (by decide) (by decide), y₁jj]
  wram_exec [y₂dv, y₂one, y₂d2, y₂res, y₂jj]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → r ≠ frontier → x₃.regs r = y₂.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ cSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cDst := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ cLen := Fin.ne_of_val_ne (by simp; omega)
    subst hx₃; wram_simp
  wram_call (arrayCopy_exec_vals (x₃.comap cbank) h1
      (show x₃.regs cSrc = P by subst hx₃; wram_simp)
      (show x₃.regs cDst = F + 1 + (D + D) by subst hx₃; wram_simp)
      (show x₃.regs cLen = j by subst hx₃; wram_simp)
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₃ ⟨hm₃, hout₃⟩
  have k₃ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ t → r ≠ frontier → y₃.regs r = y₂.regs r :=
    fun r hr h₁ h₂ => by rw [hout₃ r (natBank_ne _ (by omega)), g₃ r hr h₁ h₂]
  have y₃fr : y₃.regs frontier = F + 1 + (D + D) := by
    rw [hout₃ frontier (natBank_ne _ (by decide))]; subst hx₃; wram_simp
  have y₃jj : y₃.regs jj = j := by rw [k₃ jj (by decide) (by decide) (by decide), y₂jj]
  have y₃dv : y₃.regs dv = F := by rw [k₃ dv (by decide) (by decide) (by decide), y₂dv]
  have y₃one : y₃.regs one = 1 := by rw [k₃ one (by decide) (by decide) (by decide), y₂one]
  -- the memory after the three copies
  have M₃ : ∀ a', y₃.mem a' = ArrayCopy.copyPrefix (ArrayCopy.copyPrefix
      (ArrayCopy.copyPrefix (Function.update y.mem F (D + D)) (C + 1) (F + 1) D) (C + 1)
        (F + 1 + D) D) P (F + 1 + (D + D)) j a' := fun a' => by
    rw [hm₃, em₃, hm₂, em₂, hm₁, em₁]
  have lowF : ∀ a' < F, y₃.mem a' = y.mem a' := fun a' ha => by
    rw [M₃, ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
      ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega)]
  have cF : y₃.mem F = D + D := by
    rw [M₃, ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
      ArrayCopy.copyPrefix_outside (by omega), Function.update_self]
  have c₁ : ∀ i < D, y₃.mem (F + 1 + i) = y.mem (C + 1 + i) := fun i hi => by
    rw [M₃, ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega),
      ArrayCopy.copyPrefix_read hi, Function.update_of_ne (by omega)]
  have c₂ : ∀ i < D, y₃.mem (F + 1 + D + i) = y.mem (C + 1 + i) := fun i hi => by
    rw [M₃, ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_read hi,
      ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega)]
  have c₃ : ∀ i < j, y₃.mem (F + 1 + (D + D) + i) = y.mem (P + i) := fun i hi => by
    rw [M₃, ArrayCopy.copyPrefix_read hi, ArrayCopy.copyPrefix_outside (by omega),
      ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega)]
  wram_exec [y₃fr, y₃jj, y₃dv, y₃one]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, fun a' ha => ?_, fun i hi => ?_, by wram_simp,
    ?_, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp; exact lowF a' ha
  · wram_simp; exact c₃ i hi
  · wram_simp
    refine vecAt_doubled hC (fun a' ha => ?_) le_rfl ?_ (fun i hi => ?_) (fun i hi => ?_)
      (by omega) (by omega)
    · rw [Function.update_of_ne (by omega), lowF a' ha]
    · rw [Function.update_of_ne (by omega), cF]
    · rw [Function.update_of_ne (by omega), c₁ i hi]
    · rw [Function.update_of_ne (by omega), c₂ i hi]
  · wram_simp
    rw [k₃ r hr h₂ h₄, k₂ r hr h₂, k₁ r hr h₁]

set_option maxHeartbeats 2000000 in
/-- **One system.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 150} {D m e : ℕ} {S : Fin D → Vec m}
    {B : Fin e → Vec m} {f b : ℕ}
    (hT : RatTableAt w x.mem (x.regs pt) (cosetColTable S) f)
    (hB : VecListAt w x.mem (x.regs pB) B f)
    (hz : VecAt w x.mem (x.regs zv) (fun _ : Fin D => (0 : ℚ)) f)
    (hSb : ∀ k l, (S k l).num.natAbs ≤ 2 ^ b ∧ (S k l).den ≤ 2 ^ b)
    (hBb : ∀ j l, (B j l).num.natAbs ≤ 2 ^ b ∧ (B j l).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc m D e b)) (y : Data 150)
    (hy : Inv w x S B f (stepAlloc m D e b) (y.regs jj) y) (hlt : y.regs jj < e) :
    ∃ z, ExecWithin w body y z (bodyTime m D e b) ∧
      Inv w x S B f (stepAlloc m D e b) (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨g_pt, g_pB, g_zv, g_dd, g_beta, g_half, g_ne, g_one, g_two, g_d2, hR0, hR1, hF1, g_mem,
    g_vecs⟩ := hy
  obtain ⟨P, hP⟩ : ∃ P, y.regs res = P := ⟨_, rfl⟩
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hP, hFr] at hR1 g_vecs
  rw [hP] at hR0
  rw [hFr] at hF1
  obtain ⟨A, hA⟩ : ∃ A, stepAlloc m D e b = A := ⟨_, rfl⟩
  rw [hA] at hF1 ⊢
  have hal : alloc m D e b = e * A := by rw [alloc, hA]
  rw [hal] at hfit
  have hjA : (j + 1) * A ≤ e * A := Nat.mul_le_mul_right _ hlt
  have hjA' : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  obtain ⟨RA, hRA⟩ : ∃ RA, RatSolveW.alloc m D b (relK m D b) = RA := ⟨_, rfl⟩
  have hsa : A = RA + (D + D + 1) + e + 1 := by rw [← hA, ← hRA]; rfl
  obtain ⟨hBp, -, -, hBv⟩ := hB
  have hBj := hBv ⟨j, hlt⟩
  simp only at hBj
  have f₁ : Fits w (x.regs pB + 2 + j) := hfit.of_le (by omega)
  have f₂ : Fits w (x.regs pB + 2) := hfit.of_le (by omega)
  have hrd : y.mem (x.regs pB + 2 + j) = x.mem (x.regs pB + 2 + j) := g_mem _ (by omega)
  unfold body solve
  wram_exec [g_pB, g_two, hj, hrd, g_pt, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have hmy : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by rw [em₁, g_mem a ha]
  have g₁ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ a → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ sPa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ sPb := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ sBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ sHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ sFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ratSolveW_coords_exec hw (x₁.comap sbank) (B := S) (y := B ⟨j, hlt⟩) (b := b)
      (f := F)
      (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [g_beta])
      (by show x₁.regs sHalf = w / 2; subst hx₁; wram_simp [g_half])
      (by show x₁.regs sFrontier = F; subst hx₁; wram_simp [hFr])
      (by show RatTableAt w x₁.mem (x₁.regs sPa) _ F
          rw [show x₁.regs sPa = x.regs pt by subst hx₁; wram_simp [g_pt]]
          exact (hT.mono_mem hmy).mono (by omega))
      (by show VecAt w x₁.mem (x₁.regs sPb) _ F
          rw [show x₁.regs sPb = x.mem (x.regs pB + 2 + j) by subst hx₁; wram_simp]
          exact RatVec.vecAt_mono (hBj.mono_mem hmy) (by omega))
      hSb (hBb _) (hfit.of_le (by rw [hRA]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, hsol₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs sFrontier = F' := ⟨_, rfl⟩
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + RA := by rw [← hF₁, ← hRA]; exact hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ a → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁zv : y₁.regs zv = x.regs zv := by rw [k₁ zv (by decide) (by decide), g_zv]
  -- the coordinate vector, valid below `F₁`
  obtain ⟨C, hC, hCv⟩ : ∃ C, ((y₁.regs sFlag = 1 ∧ C = y₁.regs sRes) ∨
      (y₁.regs sFlag ≠ 1 ∧ C = x.regs zv)) ∧
      VecAt w y₁.mem C (coordsOr S (B ⟨j, hlt⟩)) F₁ := by
    cases hs : (ratSolve (coordSys S (B ⟨j, hlt⟩))).solution with
    | none =>
      refine ⟨x.regs zv, Or.inr ⟨?_, rfl⟩, ?_⟩
      · have : y₁.regs sFlag = 0 := by
          have h := hflag₁; rw [hs] at h; exact h
        omega
      · rw [coordsOr_of_none hs]
        exact RatVec.vecAt_mono (hz.mono_mem fun a ha => by rw [hm₁ a (by omega), g_mem a ha])
          (by omega)
    | some sol =>
      obtain ⟨-, hV⟩ := hsol₁ sol hs
      refine ⟨y₁.regs sRes, Or.inl ⟨?_, rfl⟩, ?_⟩
      · have h := hflag₁; rw [hs] at h; exact h
      · rw [coordsOr_of_some hs, ← hF₁]; exact hV
  have y₁res : y₁.regs res = P := by rw [k₁ res (by decide) (by decide), hP]
  have y₁jj : y₁.regs jj = j := by rw [k₁ jj (by decide) (by decide), hj]
  have y₁dd : y₁.regs dd = D := by rw [k₁ dd (by decide) (by decide), g_dd]
  have y₁d2 : y₁.regs d2 = D + D := by rw [k₁ d2 (by decide) (by decide), g_d2]
  have hfitd : Fits w (F₁ + (D + D + 1) + j + 1) := hfit.of_le (by omega)
  -- the rest of the step, once `c` holds `C`
  have rest : ∀ x₂ : Data 150, x₂.mem = y₁.mem → x₂.regs frontier = F₁ → x₂.regs c = C →
      (∀ r : Fin 150, 124 ≤ r.val → r ≠ c → r ≠ frontier → x₂.regs r = y₁.regs r) →
      WP w dbl x₂ fun z' t' => t' ≤ 7 * (D + D) + 7 * j + 40 ∧
        Inv w x S B f A (j + 1) z' ∧ z'.regs jj = j + 1 := by
    intro x₂ em₂ hfr₂ hc₂ g₂
    have r₂ : ∀ r : Fin 150, 124 ≤ r.val → r ≠ c → r ≠ frontier → r ≠ a →
        x₂.regs r = y.regs r := fun r hr h₁ h₂ h₃ => by rw [g₂ r hr h₁ h₂, k₁ r hr h₃]
    obtain ⟨z, hz, zres, zfr, zjj, zlow, zcells, zlast, zvec, zregs⟩ :=
      dbl_exec x₂ (v := coordsOr S (B ⟨j, hlt⟩)) (P := P) (F := F₁) (C := C) (j := j)
        (by rw [g₂ res (by decide) (by decide) (by decide), y₁res]) hfr₂ hc₂
        (by rw [g₂ jj (by decide) (by decide) (by decide), y₁jj])
        (by rw [g₂ dd (by decide) (by decide) (by decide), y₁dd])
        (by rw [g₂ d2 (by decide) (by decide) (by decide), y₁d2])
        (by rw [g₂ one (by decide) (by decide) (by decide), y₁one]) (by omega)
        (by rw [em₂]; exact hCv) hfitd
    refine WP.of_execWithin hz ⟨le_rfl, ?_, zjj⟩
    have zr : ∀ r : Fin 150, 124 ≤ r.val → r ≠ dv → r ≠ t → r ≠ res → r ≠ frontier → r ≠ jj →
        r ≠ c → r ≠ a → z.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
      rw [zregs r hr h₁ h₂ h₃ h₄ h₅, r₂ r hr h₆ h₄ h₇]
    have zmem : ∀ a' < F, z.mem a' = y.mem a' := fun a' ha => by
      rw [zlow a' (by omega), em₂, hm₁ a' ha]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [zres]; omega, by rw [zres, zfr]; omega,
      by rw [zfr]; omega, fun a' ha => by rw [zmem a' (by omega), g_mem a' ha],
      fun j' hj' hjj' => ?_⟩
    · rw [zr pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_pt]
    · rw [zr pB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_pB]
    · rw [zr zv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_zv]
    · rw [zr dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_dd]
    · rw [zr beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_beta]
    · rw [zr half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_half]
    · rw [zr ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_ne]
    · rw [zr one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_one]
    · rw [zr two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_two]
    · rw [zr d2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), g_d2]
    · rw [zres, zfr]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjj' with h' | h'
      · rw [zcells j' h', em₂, hm₁ _ (by omega)]
        exact RatVec.vecAt_mono ((g_vecs j' hj' h').mono_mem zmem) (by omega)
      · have e : (⟨j', hj'⟩ : Fin e) = ⟨j, hlt⟩ := Fin.ext h'
        rw [e, h', zlast]
        exact zvec
  rcases hC with ⟨hfl, rfl⟩ | ⟨hfl, rfl⟩
  · wram_exec [hF₁, hfl, y₁one]
    refine WP.name fun x₂ hx₂ => ?_
    refine (rest x₂ (by subst hx₂; rfl) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
      (fun r hr h₁ h₂ => by subst hx₂; wram_simp)).mono fun z' t' ⟨ht', hI, hjj⟩ =>
        ⟨by unfold bodyTime; omega, hI, hjj⟩
  · wram_exec [hF₁, hfl, y₁one, y₁zv]
    refine WP.name fun x₂ hx₂ => ?_
    refine (rest x₂ (by subst hx₂; rfl) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
      (fun r hr h₁ h₂ => by subst hx₂; wram_simp)).mono fun z' t' ⟨ht', hI, hjj⟩ =>
        ⟨by unfold bodyTime; omega, hI, hjj⟩

/-- **The doubled coordinates** (refines `coordsOr`, i.e. the coordinates `glueCoords` of the
descent, `glueCoords_eq_coordsOr`). For `w ≥ 2`, the column table of a family `S` of `D` vectors of
length `m` at `pt` (`RatTableAt`), a family `B` of `e` vectors at `pB` (`VecListAt`) and the zero
vector of length `D` at `zv` (`VecAt`), below the frontier `f`, with `D` in `dd`, numerators and
denominators of the entries of `S` and `B` at most `2 ^ b` and `f + alloc m D e b` fitting a word,
the program solves the `e` systems `coordSys S (B j)` (`RatSolveW`) and leaves in `res` an array of
`e` pointers, the cell `res + j` pointing to the vector `(c, c)` for the coordinates
`c = coordsOr S (B j)` (`VecAt`), within `time m D e b` instructions. Memory below `f` and the input
registers are unchanged. Every write is at the current frontier (append-only). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 150) {D m e : ℕ} {S : Fin D → Vec m}
    {B : Fin e → Vec m} {f b : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hT : RatTableAt w x.mem (x.regs pt) (cosetColTable S) f)
    (hB : VecListAt w x.mem (x.regs pB) B f)
    (hz : VecAt w x.mem (x.regs zv) (fun _ : Fin D => (0 : ℚ)) f) (hD : x.regs dd = D)
    (hSb : ∀ k l, (S k l).num.natAbs ≤ 2 ^ b ∧ (S k l).den ≤ 2 ^ b)
    (hBb : ∀ j l, (B j l).num.natAbs ≤ 2 ^ b ∧ (B j l).den ≤ 2 ^ b)
    (hD2 : D + D ≤ f) (hfit : Fits w (f + alloc m D e b)) :
    ∃ y, ExecWithin w program x y (time m D e b) ∧ f ≤ y.regs res ∧
      y.regs res + e ≤ y.regs frontier ∧
      (∀ j : Fin e, VecAt w y.mem (y.mem (y.regs res + j))
        (Fin.append (coordsOr S (B j)) (coordsOr S (B j))) (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m D e b ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pt = x.regs pt ∧ y.regs pB = x.regs pB ∧ y.regs zv = x.regs zv ∧
      y.regs dd = x.regs dd ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hB' := hB
  obtain ⟨hBp, hBn, -, -⟩ := hB'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hDD : Fits w (D + D) := hfit.of_le (by omega)
  unfold program
  wram_exec [hBn, hD, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have hk₀ : y₀.regs jj = 0 := by subst hy₀; wram_simp
  have hI₀ : Inv w x S B f (stepAlloc m D e b) (y₀.regs jj) y₀ := by
    rw [hk₀]
    subst hy₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp [hD], by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun a ha => by wram_simp, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := jj) (limit := ne) (N := e)
    (body := body) (Inv w x S B f (stepAlloc m D e b)) (fun y hy => hy.2.2.2.2.2.2.1)
    (body_step hw hT hB hz hSb hBb hfit) (by rw [hk₀]; exact Nat.zero_le _) hI₀
  rw [hk₀, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_pt, g_pB, g_zv, g_dd, g_beta, g_half, -, -, -, -, hR0, hR1, hF1, g_mem, g_vecs⟩ := hI₁
  refine ⟨by unfold time; omega, hR0, hR1, fun j => g_vecs j j.2 j.2, by omega,
    by unfold alloc; exact hF1, g_mem, g_pt, g_pB, g_zv, by rw [g_dd, hD], g_beta, g_half⟩

/-- **The doubled coordinates on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 150 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {D m e : ℕ} {S : Fin D → Vec m} {B : Fin e → Vec m} {f b : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hT : RatTableAt w x.mem (x.regs (g pt)) (cosetColTable S) f)
    (hB : VecListAt w x.mem (x.regs (g pB)) B f)
    (hz : VecAt w x.mem (x.regs (g zv)) (fun _ : Fin D => (0 : ℚ)) f) (hD : x.regs (g dd) = D)
    (hSb : ∀ k l, (S k l).num.natAbs ≤ 2 ^ b ∧ (S k l).den ≤ 2 ^ b)
    (hBb : ∀ j l, (B j l).num.natAbs ≤ 2 ^ b ∧ (B j l).den ≤ 2 ^ b)
    (hD2 : D + D ≤ f) (hfit : Fits w (f + alloc m D e b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m D e b) ∧ f ≤ y.regs (g res) ∧
      y.regs (g res) + e ≤ y.regs (g frontier) ∧
      (∀ j : Fin e, VecAt w y.mem (y.mem (y.regs (g res) + j))
        (Fin.append (coordsOr S (B j)) (coordsOr S (B j))) (y.regs (g frontier))) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m D e b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pt) = x.regs (g pt) ∧
      y.regs (g pB) = x.regs (g pB) ∧ y.regs (g zv) = x.regs (g zv) ∧
      y.regs (g dd) = x.regs (g dd) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hT hB hz hD hSb hBb hD2 hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end CoordsDW

/-! ### `DescW`: the descent of a filtered external coset (`descendF` without the pruning) -/

namespace DescW

/-! #### Registers -/

/-- Bank register `VecCatW.p1`. -/
abbrev vP1 : Fin 210 := 7
/-- Bank register `VecCatW.p2`. -/
abbrev vP2 : Fin 210 := 8
/-- Bank register `VecCatW.frontier`. -/
abbrev vFrontier : Fin 210 := 9
/-- Bank register `VecCatW.res`. -/
abbrev vRes : Fin 210 := 10
/-- Bank register `ColTableW.pv`. -/
abbrev tPv : Fin 210 := 0
/-- Bank register `ColTableW.frontier`. -/
abbrev tFrontier : Fin 210 := 1
/-- Bank register `ColTableW.res`. -/
abbrev tRes : Fin 210 := 2
/-- Bank register `ZeroVecW.len`. -/
abbrev zLen : Fin 210 := 0
/-- Bank register `ZeroVecW.frontier`. -/
abbrev zFrontier : Fin 210 := 1
/-- Bank register `ZeroVecW.res`. -/
abbrev zRes : Fin 210 := 2
/-- Bank register `CoordsDW.pt`. -/
abbrev kPt : Fin 210 := 124
/-- Bank register `CoordsDW.pB`. -/
abbrev kPB : Fin 210 := 125
/-- Bank register `CoordsDW.zv`. -/
abbrev kZv : Fin 210 := 126
/-- Bank register `CoordsDW.dd`. -/
abbrev kDd : Fin 210 := 127
/-- Bank register `CoordsDW.beta`. -/
abbrev kBeta : Fin 210 := 128
/-- Bank register `CoordsDW.half`. -/
abbrev kHalf : Fin 210 := 129
/-- Bank register `CoordsDW.frontier`. -/
abbrev kFrontier : Fin 210 := 130
/-- Bank register `CoordsDW.res`. -/
abbrev kRes : Fin 210 := 131
/-- Bank register `HalvesW.pr`. -/
abbrev hPr : Fin 210 := 8
/-- Bank register `HalvesW.frontier`. -/
abbrev hFrontier : Fin 210 := 9
/-- Bank register `HalvesW.res`. -/
abbrev hRes : Fin 210 := 10
/-- Bank register `HalvesW.mm`. -/
abbrev hMm : Fin 210 := 13
/-- Bank register `ColCombW.pv`. -/
abbrev mPv : Fin 210 := 106
/-- Bank register `ColCombW.pm`. -/
abbrev mPm : Fin 210 := 107
/-- Bank register `ColCombW.ne`. -/
abbrev mNe : Fin 210 := 108
/-- Bank register `ColCombW.beta`. -/
abbrev mBeta : Fin 210 := 109
/-- Bank register `ColCombW.half`. -/
abbrev mHalf : Fin 210 := 110
/-- Bank register `ColCombW.frontier`. -/
abbrev mFrontier : Fin 210 := 111
/-- Bank register `ColCombW.res`. -/
abbrev mRes : Fin 210 := 112
/-- Bank register `ImageW.pc`. -/
abbrev iPc : Fin 210 := 119
/-- Bank register `ImageW.pg`. -/
abbrev iPg : Fin 210 := 120
/-- Bank register `ImageW.beta`. -/
abbrev iBeta : Fin 210 := 121
/-- Bank register `ImageW.half`. -/
abbrev iHalf : Fin 210 := 122
/-- Bank register `ImageW.frontier`. -/
abbrev iFrontier : Fin 210 := 123
/-- Bank register `ImageW.res`. -/
abbrev iRes : Fin 210 := 124
/-- Bank register `RelGLW.pB`. -/
abbrev gPB : Fin 210 := 152
/-- Bank register `RelGLW.pY`. -/
abbrev gPY : Fin 210 := 153
/-- Bank register `RelGLW.beta`. -/
abbrev gBeta : Fin 210 := 154
/-- Bank register `RelGLW.half`. -/
abbrev gHalf : Fin 210 := 155
/-- Bank register `RelGLW.frontier`. -/
abbrev gFrontier : Fin 210 := 156
/-- Bank register `RelGLW.flag`. -/
abbrev gFlag : Fin 210 := 157
/-- Bank register `RelGLW.res`. -/
abbrev gRes : Fin 210 := 158
/-- Bank register `ArrayCopy.src`. -/
abbrev cSrc : Fin 210 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev cDst : Fin 210 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev cLen : Fin 210 := 2
/-- The basis `B` (`VecListAt`; preserved). -/
abbrev pB : Fin 210 := 171
/-- The basis `src₁` of the first coset (`VecListAt`; preserved). -/
abbrev ps1 : Fin 210 := 172
/-- The basis `src₂` of the second coset (`VecListAt`; preserved). -/
abbrev ps2 : Fin 210 := 173
/-- The filtered representative images `r` (`VecListAt`; preserved). -/
abbrev pr : Fin 210 := 174
/-- The filtered generators `gs` (`GLListAt`; preserved). -/
abbrev pgs : Fin 210 := 175
/-- The external product coset (`CosetAt`; preserved). -/
abbrev pcx : Fin 210 := 176
/-- The source dimension `n` (preserved). -/
abbrev nn : Fin 210 := 177
/-- The target dimension `n'` (preserved). -/
abbrev nn' : Fin 210 := 178
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 210 := 179
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 210 := 180
/-- The frontier. -/
abbrev frontier : Fin 210 := 181
/-- Output: the descended representative images. -/
abbrev rrep : Fin 210 := 182
/-- Output: the descended generators before pruning (the current list of the loop). -/
abbrev Lp : Fin 210 := 183
/-- The concatenated bases `src₁ ++ src₂`. -/
abbrev S : Fin 210 := 184
/-- Its column table. -/
abbrev T : Fin 210 := 185
/-- The zero vector of length `D`. -/
abbrev zv : Fin 210 := 186
/-- The array of the doubled coordinates. -/
abbrev cd : Fin 210 := 187
/-- The halves of `r`. -/
abbrev Hr : Fin 210 := 188
/-- The record of `srcCoset` of the external product. -/
abbrev src : Fin 210 := 189
/-- The rank `D = d₁ + d₂`. -/
abbrev D : Fin 210 := 190
/-- The number `e = |B|`. -/
abbrev ne : Fin 210 := 191
/-- The number of generators. -/
abbrev mg : Fin 210 := 192
/-- The counter. -/
abbrev kk : Fin 210 := 193
/-- The length of the current list. -/
abbrev Ln : Fin 210 := 194
/-- Constant one. -/
abbrev one : Fin 210 := 195
/-- Constant two. -/
abbrev two : Fin 210 := 196
/-- Constant three. -/
abbrev three : Fin 210 := 197
/-- Constant zero. -/
abbrev zero : Fin 210 := 198
/-- Scratch. -/
abbrev t : Fin 210 := 199
/-- Scratch address. -/
abbrev a : Fin 210 := 200
/-- The source images of the current generator. -/
abbrev Th : Fin 210 := 201
/-- Their halves. -/
abbrev Hh : Fin 210 := 202
/-- The descended source images of the current generator. -/
abbrev Dh : Fin 210 := 203
/-- The new list. -/
abbrev newP : Fin 210 := 204

/-- The bank of `VecCatW`. -/
abbrev b17 : Fin 17 → Fin 210 := natBank (by norm_num)
/-- The bank of `ColTableW`. -/
abbrev b16 : Fin 16 → Fin 210 := natBank (by norm_num)
/-- The bank of `ZeroVecW`. -/
abbrev b10 : Fin 10 → Fin 210 := natBank (by norm_num)
/-- The bank of `CoordsDW`. -/
abbrev b150 : Fin 150 → Fin 210 := natBank (by norm_num)
/-- The bank of `HalvesW`. -/
abbrev b32 : Fin 32 → Fin 210 := natBank (by norm_num)
/-- The bank of `ColCombW`. -/
abbrev b119 : Fin 119 → Fin 210 := natBank (by norm_num)
/-- The bank of `ImageW`. -/
abbrev b127 : Fin 127 → Fin 210 := natBank (by norm_num)
/-- The bank of `RelGLW`. -/
abbrev b171 : Fin 171 → Fin 210 := natBank (by norm_num)
/-- The bank of `ArrayCopy`. -/
abbrev b7 : Fin 7 → Fin 210 := natBank (by norm_num)

/-! #### Code -/

/-- `S = src₁ ++ src₂` (`VecCatW`). -/
def catS : Code .standard 210 := ram[
  vP1 ← ps1; vP2 ← ps2; vFrontier ← frontier; ⟪VecCatW.program.rename b17⟫; S ← vRes;
  frontier ← vFrontier ]

/-- The column table of `S` (`ColTableW`). -/
def colT : Code .standard 210 := ram[
  tPv ← S; tFrontier ← frontier; ⟪ColTableW.program.rename b16⟫; T ← tRes; frontier ← tFrontier ]

/-- The zero vector of length `D` (`ZeroVecW`). -/
def zvec : Code .standard 210 := ram[
  zLen ← D; zFrontier ← frontier; ⟪ZeroVecW.program.rename b10⟫; zv ← zRes; frontier ← zFrontier ]

/-- The doubled coordinates of `B` in `S` (`CoordsDW`). -/
def coords : Code .standard 210 := ram[
  kPt ← T; kPB ← pB; kZv ← zv; kDd ← D; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪CoordsDW.program.rename b150⟫; cd ← kRes; frontier ← kFrontier ]

/-- The halves of the family at `rin` with halves of length `rm` (`HalvesW`), into `rout`. -/
def halvesAt (rin rm rout : Fin 210) : Code .standard 210 := ram[
  hPr ← rin; hMm ← rm; hFrontier ← frontier; ⟪HalvesW.program.rename b32⟫; rout ← hRes;
  frontier ← hFrontier ]

/-- The combinations of the family at `rv` with the doubled coordinates (`ColCombW`), into
`rout`. -/
def combAt (rv rout : Fin 210) : Code .standard 210 := ram[
  mPv ← rv; mPm ← cd; mNe ← ne; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪ColCombW.program.rename b119⟫; rout ← mRes; frontier ← mFrontier ]

/-! #### Calls -/

/-- **`S = src₁ ++ src₂`.** -/
theorem catS_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 210) {d₁ d₂ k F : ℕ} {V₁ : Fin d₁ → Vec k}
    {V₂ : Fin d₂ → Vec k} (hF : y.regs frontier = F) (h₁ : VecListAt w y.mem (y.regs ps1) V₁ F)
    (h₂ : VecListAt w y.mem (y.regs ps2) V₂ F) (hfit : Fits w (F + VecCatW.alloc d₁ d₂)) :
    ∃ z, ExecWithin w catS y z (VecCatW.time d₁ d₂ + 5) ∧ z.regs S = F ∧
      VecListAt w z.mem F (Fin.append V₁ V₂) (z.regs frontier) ∧
      z.regs frontier = F + VecCatW.alloc d₁ d₂ ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ S → r ≠ frontier → z.regs r = y.regs r := by
  unfold catS
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ vP1 := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ vP2 := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ vFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (VecCatW.exec hw (x₁.comap b17) (V₁ := V₁) (V₂ := V₂) (f := F)
      (by show x₁.regs vFrontier = F; subst hx₁; wram_simp [hF])
      (by show VecListAt w x₁.mem (x₁.regs vP1) V₁ F
          rw [em₁, show x₁.regs vP1 = y.regs ps1 by subst hx₁; wram_simp]; exact h₁)
      (by show VecListAt w x₁.mem (x₁.regs vP2) V₂ F
          rw [em₁, show x₁.regs vP2 = y.regs ps2 by subst hx₁; wram_simp]; exact h₂) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs vRes = F := hres₁
  have hfr₁' : y₁.regs vFrontier = F + VecCatW.alloc d₁ d₂ := hfr₁
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The column table of `S`.** -/
theorem colT_exec {w : ℕ} (y : Data 210) {m d F : ℕ} {V : Fin d → Vec m}
    (hF : y.regs frontier = F) (hV : VecListAt w y.mem (y.regs S) V F)
    (hfit : Fits w (F + ColTableW.alloc m d)) :
    ∃ z, ExecWithin w colT y z (ColTableW.time m d + 4) ∧ z.regs T = F ∧
      RatTableAt w z.mem F (cosetColTable V) (z.regs frontier) ∧
      z.regs frontier = F + ColTableW.alloc m d ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ T → r ≠ frontier → z.regs r = y.regs r := by
  unfold colT
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ tPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ tFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ColTableW.exec (x₁.comap b16) (B := V) (f := F)
      (by show x₁.regs tFrontier = F; subst hx₁; wram_simp [hF])
      (by show VecListAt w x₁.mem (x₁.regs tPv) V F
          rw [em₁, show x₁.regs tPv = y.regs S by subst hx₁; wram_simp]; exact hV) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs tRes = F := hres₁
  have hfr₁' : y₁.regs tFrontier = F + ColTableW.alloc m d := hfr₁
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The zero vector of length `D`.** -/
theorem zvec_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 210) {k F : ℕ} (hF : y.regs frontier = F)
    (hk : y.regs D = k) (hfit : Fits w (F + ZeroVecW.alloc k)) :
    ∃ z, ExecWithin w zvec y z (ZeroVecW.time k + 4) ∧ z.regs zv = F ∧
      VecAt w z.mem F (fun _ : Fin k => (0 : ℚ)) (z.regs frontier) ∧
      z.regs frontier = F + ZeroVecW.alloc k ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ zv → r ≠ frontier → z.regs r = y.regs r := by
  unfold zvec
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ zLen := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ zFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ZeroVecW.exec hw (x₁.comap b10) (k := k) (f := F)
      (by show x₁.regs zLen = k; subst hx₁; wram_simp [hk])
      (by show x₁.regs zFrontier = F; subst hx₁; wram_simp [hF]) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs zRes = F := hres₁
  have hfr₁' : y₁.regs zFrontier = F + ZeroVecW.alloc k := hfr₁
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The doubled coordinates.** -/
theorem coords_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 210) {Dv m e : ℕ} {Sv : Fin Dv → Vec m}
    {Bv : Fin e → Vec m} {F b : ℕ} (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hT : RatTableAt w y.mem (y.regs T) (cosetColTable Sv) F)
    (hB : VecListAt w y.mem (y.regs pB) Bv F)
    (hz : VecAt w y.mem (y.regs zv) (fun _ : Fin Dv => (0 : ℚ)) F) (hD : y.regs D = Dv)
    (hSb : ∀ k l, (Sv k l).num.natAbs ≤ 2 ^ b ∧ (Sv k l).den ≤ 2 ^ b)
    (hBb : ∀ j l, (Bv j l).num.natAbs ≤ 2 ^ b ∧ (Bv j l).den ≤ 2 ^ b)
    (hD2 : Dv + Dv ≤ F) (hfit : Fits w (F + CoordsDW.alloc m Dv e b)) :
    ∃ z, ExecWithin w coords y z (CoordsDW.time m Dv e b + 9) ∧ F ≤ z.regs cd ∧
      z.regs cd + e ≤ z.regs frontier ∧
      (∀ j : Fin e, VecAt w z.mem (z.mem (z.regs cd + j))
        (Fin.append (coordsOr Sv (Bv j)) (coordsOr Sv (Bv j))) (z.regs frontier)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + CoordsDW.alloc m Dv e b ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ cd → r ≠ frontier → z.regs r = y.regs r := by
  unfold coords
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ kPt := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ kPB := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ kZv := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ kDd := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ kBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ kHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ kFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (CoordsDW.exec hw (x₁.comap b150) (S := Sv) (B := Bv) (f := F) (b := b)
      (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs kFrontier = F; subst hx₁; wram_simp [hF])
      (by show RatTableAt w x₁.mem (x₁.regs kPt) _ F
          rw [em₁, show x₁.regs kPt = y.regs T by subst hx₁; wram_simp]; exact hT)
      (by show VecListAt w x₁.mem (x₁.regs kPB) Bv F
          rw [em₁, show x₁.regs kPB = y.regs pB by subst hx₁; wram_simp]; exact hB)
      (by show VecAt w x₁.mem (x₁.regs kZv) _ F
          rw [em₁, show x₁.regs kZv = y.regs zv by subst hx₁; wram_simp]; exact hz)
      (by show x₁.regs kDd = Dv; subst hx₁; wram_simp [hD]) hSb hBb hD2 hfit)
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₀, hres₁, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ R, y₁.regs kRes = R := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs kFrontier = F' := ⟨_, rfl⟩
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  have hres₀' : F ≤ R := by rw [← hR]; exact hres₀
  have hres₁' : R + e ≤ F₁ := by rw [← hR, ← hF₁]; exact hres₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + CoordsDW.alloc m Dv e b := by rw [← hF₁]; exact hhi₁
  have hV₁' : ∀ j : Fin e, VecAt w y₁.mem (y₁.mem (R + j))
      (Fin.append (coordsOr Sv (Bv j)) (coordsOr Sv (Bv j))) F₁ := by
    rw [← hR, ← hF₁]; exact hV₁
  wram_exec [hR, hF₁]
  refine ⟨by wram_simp; omega, by wram_simp; omega, fun j => by wram_simp; exact hV₁' j,
    by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The halves of a family.** -/
theorem halvesAt_exec {w : ℕ} (y : Data 210) {rin rm rout : Fin 210} (_h₁ : 171 ≤ rin.val)
    (h₂ : 171 ≤ rm.val) (h₃ : 171 ≤ rout.val) (h₄ : rout ≠ frontier) {D' m F : ℕ}
    {R : Fin D' → Vec (m + m)} (hF : y.regs frontier = F)
    (hR : VecListAt w y.mem (y.regs rin) R F) (hm : y.regs rm = m)
    (hfit : Fits w (F + HalvesW.alloc D' m)) :
    ∃ z, ExecWithin w (halvesAt rin rm rout) y z (HalvesW.time D' m + 5) ∧ z.regs rout = F ∧
      VecListAt w z.mem F (halves R) (z.regs frontier) ∧
      z.regs frontier = F + HalvesW.alloc D' m ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ rout → r ≠ frontier → z.regs r = y.regs r := by
  have q₁ : rm ≠ hPr := Fin.ne_of_val_ne (by simp; omega)
  have q₂ : hFrontier ≠ rout := Fin.ne_of_val_ne (by simp; omega)
  unfold halvesAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ hPr := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ hMm := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ hFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (HalvesW.exec (x₁.comap b32) (D := D') (m := m) (f := F) (R := R)
      (by show x₁.regs hFrontier = F; subst hx₁; wram_simp [hF])
      (by show VecListAt w x₁.mem (x₁.regs hPr) R F
          rw [em₁, show x₁.regs hPr = y.regs rin by subst hx₁; wram_simp]; exact hR)
      (by show x₁.regs hMm = m; subst hx₁; wram_simp [hm]) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs hRes = F := hres₁
  have hfr₁' : y₁.regs hFrontier = F + HalvesW.alloc D' m := hfr₁
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The combinations with the doubled coordinates.** -/
theorem combAt_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 210) {rv rout : Fin 210} (_h₁ : 171 ≤ rv.val)
    (h₃ : 171 ≤ rout.val) (h₄ : rout ≠ frontier) {mv nv e F β : ℕ} {V : Fin nv → Fin mv → ℚ}
    {c : Fin e → Fin nv → ℚ} (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hne : y.regs ne = e)
    (hV : VecListAt w y.mem (y.regs rv) V F) (hcd : y.regs cd + e ≤ F)
    (hc : ∀ i : Fin e, VecAt w y.mem (y.mem (y.regs cd + i)) (c i) F)
    (hVb : ∀ k j, ratBits (V k j) ≤ β) (hcb : ∀ i k, ratBits (c i k) ≤ β)
    (hfit : Fits w (F + ColCombW.alloc e mv nv β)) :
    ∃ z, ExecWithin w (combAt rv rout) y z (ColCombW.time e mv nv β + 8) ∧ z.regs rout = F ∧
      VecListAt w z.mem F (fun i => ∑ k, c i k • V k) (z.regs frontier) ∧
      z.regs frontier ≤ F + ColCombW.alloc e mv nv β ∧ F ≤ z.regs frontier ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ rout → r ≠ frontier → z.regs r = y.regs r := by
  have q₂ : mFrontier ≠ rout := Fin.ne_of_val_ne (by simp; omega)
  unfold combAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ mPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ mPm := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ mNe := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ mHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ mFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have e₁ : x₁.regs mPm = y.regs cd := by subst hx₁; wram_simp
  wram_call (ColCombW.exec hw (x₁.comap b119) (V := V) (c := c) (f := F) (β := β)
      (by show x₁.regs mBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs mHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs mFrontier = F; subst hx₁; wram_simp [hF])
      (by show x₁.regs mNe = e; subst hx₁; wram_simp [hne])
      (by show VecListAt w x₁.mem (x₁.regs mPv) V F
          rw [em₁, show x₁.regs mPv = y.regs rv by subst hx₁; wram_simp]; exact hV)
      (by show x₁.regs mPm + e ≤ F; rw [e₁]; exact hcd)
      (fun i => by
        show VecAt w x₁.mem (x₁.mem (x₁.regs mPm + i)) (c i) F
        rw [e₁, em₁]; exact hc i) hVb hcb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, -, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFrontier = F' := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem F (fun i => ∑ k, c i k • V k) F₁ := by rw [← hF₁]; exact hV₁
  have hhi₁' : F₁ ≤ F + ColCombW.alloc e mv nv β := by rw [← hF₁]; exact hhi₁
  have hlo₁ : F < F₁ := by have := hV₁'.1; omega
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hV₁', by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr

/-- The source images of generator `kk` (`ImageW` on `srcCoset`), into `Th`. -/
def imageC : Code .standard 210 := ram[
  t ← pgs + one; t ← t + kk; t ← *t;
  iPc ← src; iPg ← t; iBeta ← beta; iHalf ← half; iFrontier ← frontier;
  ⟪ImageW.program.rename b127⟫; Th ← iRes; frontier ← iFrontier ]

/-- The relative map `relGL B D_h` (`RelGLW`): flag in `gFlag`, matrix at `gRes`. -/
def relglC : Code .standard 210 := ram[
  gPB ← pB; gPY ← Dh; gBeta ← beta; gHalf ← half; gFrontier ← frontier;
  ⟪RelGLW.program.rename b171⟫; frontier ← gFrontier ]

/-- Copy the list of generators to the frontier and append the matrix at `gRes`. -/
def appendStep : Code .standard 210 := ram[
  newP ← frontier; t ← Ln + one; *newP ← t; cSrc ← Lp + one; cDst ← newP + one; cLen ← Ln;
  ⟪ArrayCopy.program.rename b7⟫; a ← newP + one; a ← a + Ln; t ← gRes; *a ← t; Lp ← newP;
  Ln ← Ln + one; frontier ← a + one ]

/-- **The source images of a generator.** -/
theorem imageC_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 210) {n n' : ℕ} {C : CosetF n n'}
    {gs : List (GL (Fin C.d) ℤ)} {k F β : ℕ} (hk : k < gs.length) (hkk : y.regs kk = k)
    (hone : y.regs one = 1) (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hgs : GLListAt w y.mem (y.regs pgs) gs F)
    (hsrc : CosetAt w y.mem (y.regs src) (srcCoset C) F)
    (hrb : ∀ k j, ratBits (C.src k j) ≤ β) (hgb : ∀ h ∈ gs, ∀ k i, ratBits (h.1 k i : ℚ) ≤ β)
    (hfit : Fits w (F + ImageW.alloc C.d n β)) :
    ∃ z, ExecWithin w imageC y z (ImageW.time C.d n β + 13) ∧ F ≤ z.regs Th ∧
      VecListAt w z.mem (z.regs Th) (C.srcImage gs[k]) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + ImageW.alloc C.d n β ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ Th → r ≠ frontier → r ≠ t → z.regs r = y.regs r := by
  have hgb₁ := hgs.1
  have hgk := hgs.2.2 k hk
  have f₁ : Fits w (y.regs pgs + 1 + k) := hfit.of_le (by omega)
  have f₂ : Fits w (y.regs pgs + 1) := hfit.of_le (by omega)
  unfold imageC
  wram_exec [hone, hkk]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr ht
    have n₁ : r ≠ iPc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ iPg := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ iBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ iHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ iFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ImageW.exec hw (x₁.comap b127) (C := srcCoset C) (g := gs[k]) (f := F) (β := β)
      (by show x₁.regs iBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs iHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs iFrontier = F; subst hx₁; wram_simp [hF])
      (by show CosetAt w x₁.mem (x₁.regs iPc) _ F
          rw [em₁, show x₁.regs iPc = y.regs src by subst hx₁; wram_simp]; exact hsrc)
      (by show IntMatTableAt w x₁.mem (x₁.regs iPg) _ F
          rw [em₁, show x₁.regs iPg = y.mem (y.regs pgs + 1 + k) by subst hx₁; wram_simp]
          exact hgk)
      hrb (hgb _ (List.getElem_mem hk)) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ R, y₁.regs iRes = R := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs iFrontier = F' := ⟨_, rfl⟩
  have hres₁' : F ≤ R := by rw [← hR]; exact hres₁
  have hhi₁' : F₁ ≤ F + ImageW.alloc C.d n β := by rw [← hF₁]; exact hhi₁
  have hV₁' : VecListAt w y₁.mem R (C.srcImage gs[k]) F₁ := by rw [← hR, ← hF₁]; exact hV₁
  have hlo₁ : R < F₁ := by have := hV₁'.1; omega
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr ht => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr ht]
  wram_exec [hR, hF₁]
  refine ⟨by wram_simp; omega, by wram_simp; exact hV₁', by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun r hr hr₁ hr₂ hr₃ => ?_⟩
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr hr₃

/-- **The relative map of a generator.** -/
theorem relglC_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 210) {m e : ℕ} {Bv Y : Fin e → Vec m}
    {F b : ℕ} (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hB : VecListAt w y.mem (y.regs pB) Bv F)
    (hY : VecListAt w y.mem (y.regs Dh) Y F)
    (hBb : ∀ k l, (Bv k l).num.natAbs ≤ 2 ^ b ∧ (Bv k l).den ≤ 2 ^ b)
    (hYb : ∀ j l, (Y j l).num.natAbs ≤ 2 ^ b ∧ (Y j l).den ≤ 2 ^ b)
    (hfit : Fits w (F + RelGLW.alloc m e b)) :
    ∃ z, ExecWithin w relglC y z (RelGLW.time m e b + 6) ∧
      z.regs gFlag = (if (relGL Bv Y).isSome then 1 else 0) ∧
      (∀ g, relGL Bv Y = some g → IntMatTableAt w z.mem (z.regs gRes) g.1 (z.regs frontier)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + RelGLW.alloc m e b ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ frontier → z.regs r = y.regs r := by
  unfold relglC
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 210, 171 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ gPB := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ gPY := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ gBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ gHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ gFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (RelGLW.exec hw (x₁.comap b171) (B := Bv) (Y := Y) (f := F) (b := b)
      (by show x₁.regs gBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs gHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs gFrontier = F; subst hx₁; wram_simp [hF])
      (by show VecListAt w x₁.mem (x₁.regs gPB) Bv F
          rw [em₁, show x₁.regs gPB = y.regs pB by subst hx₁; wram_simp]; exact hB)
      (by show VecListAt w x₁.mem (x₁.regs gPY) Y F
          rw [em₁, show x₁.regs gPY = y.regs Dh by subst hx₁; wram_simp]; exact hY)
      hBb hYb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, hres₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs gFrontier = F' := ⟨_, rfl⟩
  have hflag₁' : y₁.regs gFlag = (if (relGL Bv Y).isSome then 1 else 0) := hflag₁
  have hres₁' : ∀ g, relGL Bv Y = some g → IntMatTableAt w y₁.mem (y₁.regs gRes) g.1 F₁ := by
    rw [← hF₁]; exact hres₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + RelGLW.alloc m e b := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin 210, 171 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hF₁]
  refine ⟨by wram_simp [hflag₁'], fun g hg => by wram_simp; exact hres₁' g hg, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, fun r hr hr₁ => ?_⟩
  · wram_simp; rw [hmem₁ a ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **Appending a matrix to the list of generators** (copied to the frontier). -/
theorem appendStep_exec {w : ℕ} (y : Data 210) {d : ℕ} {l : List (GL (Fin d) ℤ)}
    {A : GL (Fin d) ℤ} {Pv Av F : ℕ} (hP : y.regs Lp = Pv) (hL : y.regs Ln = l.length)
    (hA : y.regs gRes = Av) (hF : y.regs frontier = F) (hone : y.regs one = 1)
    (hl : GLListAt w y.mem Pv l F) (hgA : IntMatTableAt w y.mem Av A.1 F)
    (hfit : Fits w (F + 1 + (l.length + 1))) :
    ∃ z, ExecWithin w appendStep y z (7 * l.length + 20) ∧ z.regs Lp = F ∧
      z.regs Ln = (l ++ [A]).length ∧ GLListAt w z.mem F (l ++ [A]) (z.regs frontier) ∧
      z.regs frontier = F + 1 + (l.length + 1) ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ r : Fin 210, 171 ≤ r.val → r ≠ newP → r ≠ t → r ≠ a → r ≠ Lp → r ≠ Ln →
        r ≠ frontier → z.regs r = y.regs r := by
  have hlb := hl.1
  have h1 : Fits w 1 := (fits_self w).of_le (by
    by_contra h0
    have : w = 0 := by omega
    subst this
    have := hfit
    unfold Fits at this
    simp at this)
  have hfF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hfF2 : Fits w (F + 1 + l.length) := hfit.of_le (by omega)
  have hfP : Fits w (Pv + 1 + l.length) := hfit.of_le (by omega)
  have hfL : Fits w (l.length + 1) := hfit.of_le (by omega)
  unfold appendStep
  wram_exec [hF, hL, hone, hP]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs cSrc = Pv + 1 := by subst hy₁; wram_simp
  have e₂ : y₁.regs cDst = F + 1 := by subst hy₁; wram_simp
  have e₃ : y₁.regs cLen = l.length := by subst hy₁; wram_simp
  wram_call (arrayCopy_exec_vals (y₁.comap b7) h1 e₁ e₂ e₃ hfP (hfit.of_le (by omega))
      (by omega))
    renamed (natBank_injective _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ r : Fin 210, 7 ≤ r.val → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂newP : y₂.regs newP = F := by rw [k₂ newP (by decide)]; subst hy₁; wram_simp
  have y₂Ln : y₂.regs Ln = l.length := by rw [k₂ Ln (by decide)]; subst hy₁; wram_simp [hL]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hy₁; wram_simp [hone]
  have y₂gRes : y₂.regs gRes = Av := by rw [k₂ gRes (by decide)]; subst hy₁; wram_simp [hA]
  have hy₁m : y₁.mem = Function.update y.mem F (l.length + 1) := by subst hy₁; wram_simp
  have hfE : Fits w (F + 1 + l.length + 1) := hfit.of_le (by omega)
  wram_exec [y₂newP, y₂Ln, y₂one, y₂gRes]
  have mem_lt₀ : ∀ c < F, y₂.mem c = y.mem c := by
    intro c hc
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega)]
  have mem_lt : ∀ c < F, Function.update y₂.mem (F + 1 + l.length) Av c = y.mem c := by
    intro c hc
    rw [Function.update_of_ne (by omega), mem_lt₀ c hc]
  have cell₀ : Function.update y₂.mem (F + 1 + l.length) Av F = l.length + 1 := by
    rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m,
      Function.update_self]
  have cellL : ∀ k < l.length,
      Function.update y₂.mem (F + 1 + l.length) Av (F + 1 + k) = y.mem (Pv + 1 + k) := by
    intro k hk
    rw [Function.update_of_ne (show F + 1 + k ≠ F + 1 + l.length by omega), hm₂,
      ArrayCopy.copyPrefix_read hk, hy₁m, Function.update_of_ne (by omega)]
  have cellA : Function.update y₂.mem (F + 1 + l.length) Av (F + 1 + l.length) = Av :=
    Function.update_self _ _ _
  have hGL : GLListAt w (Function.update y₂.mem (F + 1 + l.length) Av) F (l ++ [A])
      (F + 1 + l.length + 1) := by
    refine ⟨by simp; omega, by rw [cell₀]; simp, fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
    · rw [List.getElem_append_left hk', cellL k hk']
      exact ((hl.2.2 k hk').mono_mem mem_lt).mono (by omega)
    · subst hk'
      rw [List.getElem_append_right (by omega), cellA]
      have e : [A][l.length - l.length]'(by simp) = A := by simp
      rw [e]
      exact (hgA.mono_mem mem_lt).mono (by omega)
  refine ⟨by wram_simp, by wram_simp; simp, by wram_simp; exact hGL, by wram_simp; omega,
    fun c hc => by wram_simp; exact mem_lt₀ c hc, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  wram_simp
  rw [k₂ r (by omega)]
  have n₁ : r ≠ cSrc := Fin.ne_of_val_ne (by simp; omega)
  have n₂ : r ≠ cDst := Fin.ne_of_val_ne (by simp; omega)
  have n₃ : r ≠ cLen := Fin.ne_of_val_ne (by simp; omega)
  subst hy₁; wram_simp

end DescW

/-! #### Level F: heights and the descended families as combinations -/

section Heights

open Cslib.LinearAlgebra

variable {n n' : ℕ}

/-- `ratBits 0 = 2`. -/
theorem ratBits_zero_glue : ratBits 0 = 2 := by simp [ratBits]

/-- The bit bound `2 relK m D b` of the coordinates. -/
def bitsC (m D b : ℕ) : ℕ := 2 * relK m D b

/-- The coordinates have at most `bitsC m D b` bits. -/
theorem ratBits_coordsOr_le {D m : ℕ} {S : Fin D → Vec m} {y : Vec m} {b : ℕ}
    (hSb : ∀ k l, (S k l).num.natAbs ≤ 2 ^ b ∧ (S k l).den ≤ 2 ^ b)
    (hyb : ∀ l, (y l).num.natAbs ≤ 2 ^ b ∧ (y l).den ≤ 2 ^ b) (k : Fin D) :
    ratBits (coordsOr S y k) ≤ bitsC m D b := by
  cases hs : (ratSolve (coordSys S y)).solution with
  | none =>
    rw [coordsOr_of_none hs, Pi.zero_apply, ratBits_zero_glue, bitsC]
    unfold relK; omega
  | some sol =>
    rw [coordsOr_of_some hs]
    exact CosetOps.ratBits_sol_le hSb hyb hs k

/-- The doubled vector has the bits of the vector. -/
theorem ratBits_append_le {D : ℕ} {c : Fin D → ℚ} {β : ℕ} (h : ∀ k, ratBits (c k) ≤ β)
    (t : Fin (D + D)) : ratBits (Fin.append c c t) ≤ β := by
  induction t using Fin.addCases with
  | left i => rw [Fin.append_left]; exact h i
  | right i => rw [Fin.append_right]; exact h i

/-- The halves have the bits of the family. -/
theorem ratBits_halves_le {D m : ℕ} {R : Fin D → Vec (m + m)} {β : ℕ}
    (h : ∀ k j, ratBits (R k j) ≤ β) (q : Fin (D + D)) (i : Fin m) :
    ratBits (halves R q i) ≤ β := by
  rw [halves_val]
  split_ifs <;> exact h _ _

/-- The source images of `g` have at most `4 β d + 3` bits. -/
theorem ratBits_srcImage_le {w : ℕ} (hw : 2 ≤ w) {C : CosetF n n'} {g : GL (Fin C.d) ℤ} {β : ℕ}
    (hs : ∀ k j, ratBits (C.src k j) ≤ β) (hg : ∀ k i, ratBits (g.1 k i : ℚ) ≤ β)
    (i : Fin C.d) (j : Fin n) : ratBits (C.srcImage g i j) ≤ 4 * β * C.d + 3 :=
  CosetOps.ratBits_sum_smul_le hw (V := C.src) (c := fun k => (g.1 k i : ℚ)) hs
    (fun k => hg k i) j

/-- **The descended source images as combinations** (`descSrcF`). -/
theorem descSrcF_eq_comb (C₁ C₂ : CosetF n n') (B : List (Vec n))
    (h : GL (Fin (C₁.d + C₂.d)) ℤ) :
    descSrcF C₁ C₂ B h = fun j => ∑ t, Fin.append (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
      (coordsOr (Fin.append C₁.src C₂.src) (B.get j)) t •
        halves ((extProd C₁ C₂).srcImage h) t := by
  funext j
  exact glueApply_eq_halves C₁ C₂ _ _

/-- **The descended representative images as combinations.** -/
theorem descRep_eq_comb (C₁ C₂ : CosetF n n') (B : List (Vec n))
    (r : Fin (C₁.d + C₂.d) → Vec (n' + n')) :
    (fun j => glueApply C₁ C₂ (fun k => extAdd (r k)) (B.get j)) = fun j =>
      ∑ t, Fin.append (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
        (coordsOr (Fin.append C₁.src C₂.src) (B.get j)) t • halves r t := by
  funext j
  exact glueApply_eq_halves C₁ C₂ _ _

end Heights

namespace DescW

/-! #### Costs -/

/-- The bit bound of the source images: `4 max(βs, βh) D + 3`. -/
def bitsT (D βs βh : ℕ) : ℕ := 4 * max βs βh * D + 3

/-- The bit bound of the descended source images. -/
def bitsD (n D bS βs βh : ℕ) : ℕ := 4 * max (bitsT D βs βh) (bitsC n D bS) * (D + D) + 3

/-- The bound of the relative maps: numerators and denominators at most `2 ^ bitsR`. -/
def bitsR (n D bS βs βh : ℕ) : ℕ := max bS (bitsD n D bS βs βh)

/-- The instruction bound of one generator, for `D = d₁ + d₂`, `e = |B|` and at most `m`
generators. -/
def genTime (n D e m bS βs βh : ℕ) : ℕ :=
  ImageW.time D (n + n) (max βs βh) + HalvesW.time D n +
    ColCombW.time e n (D + D) (max (bitsT D βs βh) (bitsC n D bS)) +
    RelGLW.time n e (bitsR n D bS βs βh) + 7 * m + 80

/-- The cells allocated by one generator. -/
def genAlloc (n D e m bS βs βh : ℕ) : ℕ :=
  ImageW.alloc D (n + n) (max βs βh) + HalvesW.alloc D n +
    ColCombW.alloc e n (D + D) (max (bitsT D βs βh) (bitsC n D bS)) +
    RelGLW.alloc n e (bitsR n D bS βs βh) + m + 2

/-- The instruction bound of the preparation. -/
def prepTime (n n' d₁ d₂ e bS βr : ℕ) : ℕ :=
  VecCatW.time d₁ d₂ + ColTableW.time n (d₁ + d₂) + ZeroVecW.time (d₁ + d₂) +
    CoordsDW.time n (d₁ + d₂) e bS + HalvesW.time (d₁ + d₂) n' +
    ColCombW.time e n' ((d₁ + d₂) + (d₁ + d₂)) (max βr (bitsC n (d₁ + d₂) bS)) + 80

/-- The cells allocated by the preparation. -/
def prepAlloc (n n' d₁ d₂ e bS βr : ℕ) : ℕ :=
  VecCatW.alloc d₁ d₂ + ColTableW.alloc n (d₁ + d₂) + ZeroVecW.alloc (d₁ + d₂) +
    CoordsDW.alloc n (d₁ + d₂) e bS + HalvesW.alloc (d₁ + d₂) n' +
    ColCombW.alloc e n' ((d₁ + d₂) + (d₁ + d₂)) (max βr (bitsC n (d₁ + d₂) bS)) + 5

/-- The instruction bound of the descent core. -/
def time (n n' d₁ d₂ e m bS βr βs βh : ℕ) : ℕ :=
  prepTime n n' d₁ d₂ e bS βr + m * (genTime n (d₁ + d₂) e m bS βs βh + 2) + 10

/-- The cells allocated by the descent core. -/
def alloc (n n' d₁ d₂ e m bS βr βs βh : ℕ) : ℕ :=
  prepAlloc n n' d₁ d₂ e bS βr + m * genAlloc n (d₁ + d₂) e m bS βs βh

/-! #### The generator loop -/

/-- Generator `kk`: its source images (`ImageW`), their halves, their descent (`ColCombW`), the
relative map (`RelGLW`), appended to the list when defined. -/
def genBody : Code .standard 210 := ram[
  ⟪imageC⟫; ⟪halvesAt Th nn Hh⟫; ⟪combAt Hh Dh⟫; ⟪relglC⟫;
  if gFlag = one then [ ⟪appendStep⟫ ] else [ t ← t ];
  kk ← kk + one ]

/-- The registers changed by the generator loop. -/
def Changed (r : Fin 210) : Prop :=
  r = frontier ∨ r = Lp ∨ r = Ln ∨ r = kk ∨ r = t ∨ r = a ∨ r = Th ∨ r = Hh ∨ r = Dh ∨ r = newP

/-- The invariant of the generator loop after `k` generators, relative to the state `y₀` reached
after the preparation (frontier `F₀`), for the list `f h = relGL B (descSrcF h)`. -/
def LoopInv (y₀ : Data 210) {d d' : ℕ} (gs : List (GL (Fin d) ℤ))
    (fh : GL (Fin d) ℤ → Option (GL (Fin d') ℤ)) (w F₀ A : ℕ) (k : ℕ) (y : Data 210) : Prop :=
  (∀ r : Fin 210, 171 ≤ r.val → ¬Changed r → y.regs r = y₀.regs r) ∧ y.regs kk = k ∧
    (∀ a' < F₀, y.mem a' = y₀.mem a') ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + k * A ∧ y.regs Ln = ((gs.take k).filterMap fh).length ∧
    GLListAt w y.mem (y.regs Lp) ((gs.take k).filterMap fh) (y.regs frontier)

set_option maxHeartbeats 4000000 in
/-- **One generator.** -/
theorem gen_step {w : ℕ} (hw : 2 ≤ w) {y₀ : Data 210} {n n' : ℕ} {C₁ C₂ : CosetF n n'}
    {B : List (Vec n)} {gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)} {F₀ bS βs βh : ℕ}
    (h_one : y₀.regs one = 1) (h_beta : y₀.regs beta = radix w) (h_half : y₀.regs half = w / 2)
    (h_nn : y₀.regs nn = n) (h_ne : y₀.regs ne = B.length)
    (h_B : VecListAt w y₀.mem (y₀.regs pB) B.get F₀)
    (h_gs : GLListAt w y₀.mem (y₀.regs pgs) gs F₀)
    (h_src : CosetAt w y₀.mem (y₀.regs src) (srcCoset (extProd C₁ C₂)) F₀)
    (h_cd : y₀.regs cd + B.length ≤ F₀)
    (h_cdv : ∀ j : Fin B.length, VecAt w y₀.mem (y₀.mem (y₀.regs cd + j))
      (Fin.append (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
        (coordsOr (Fin.append C₁.src C₂.src) (B.get j))) F₀)
    (hSb : ∀ k l, (Fin.append C₁.src C₂.src k l).num.natAbs ≤ 2 ^ bS ∧
      (Fin.append C₁.src C₂.src k l).den ≤ 2 ^ bS)
    (hBb : ∀ j l, (B.get j l).num.natAbs ≤ 2 ^ bS ∧ (B.get j l).den ≤ 2 ^ bS)
    (hsb : ∀ k j, ratBits ((extProd C₁ C₂).src k j) ≤ βs)
    (hhb : ∀ h ∈ gs, ∀ k i, ratBits (h.1 k i : ℚ) ≤ βh)
    (hfit : Fits w (F₀ + gs.length *
      genAlloc n (C₁.d + C₂.d) B.length gs.length bS βs βh)) (y : Data 210)
    (hy : LoopInv y₀ gs (fun h => relGL B.get (descSrcF C₁ C₂ B h)) w F₀
      (genAlloc n (C₁.d + C₂.d) B.length gs.length bS βs βh) (y.regs kk) y)
    (hlt : y.regs kk < gs.length) :
    ∃ z, ExecWithin w genBody y z (genTime n (C₁.d + C₂.d) B.length gs.length bS βs βh) ∧
      LoopInv y₀ gs (fun h => relGL B.get (descSrcF C₁ C₂ B h)) w F₀
        (genAlloc n (C₁.d + C₂.d) B.length gs.length bS βs βh) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨g_regs, g_kk, g_mem, hF0, hF1, g_Ln, g_Lp⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 g_Lp
  obtain ⟨A, hA⟩ : ∃ A, genAlloc n (C₁.d + C₂.d) B.length gs.length bS βs βh = A := ⟨_, rfl⟩
  rw [hA] at hF1 hfit
  have hkA : (k + 1) * A ≤ gs.length * A := Nat.mul_le_mul_right _ hlt
  have hkA' : (k + 1) * A = k * A + A := Nat.succ_mul _ _
  -- the registers of `y`
  have nc : ∀ r : Fin 210, ¬(r = frontier ∨ r = Lp ∨ r = Ln ∨ r = kk ∨ r = t ∨ r = a ∨ r = Th ∨
      r = Hh ∨ r = Dh ∨ r = newP) → 171 ≤ r.val → y.regs r = y₀.regs r :=
    fun r hr h => g_regs r h hr
  have y_one : y.regs one = 1 := by rw [nc one (by decide) (by decide), h_one]
  have y_beta : y.regs beta = radix w := by rw [nc beta (by decide) (by decide), h_beta]
  have y_half : y.regs half = w / 2 := by rw [nc half (by decide) (by decide), h_half]
  have y_nn : y.regs nn = n := by rw [nc nn (by decide) (by decide), h_nn]
  have y_ne : y.regs ne = B.length := by rw [nc ne (by decide) (by decide), h_ne]
  have y_pB : y.regs pB = y₀.regs pB := nc pB (by decide) (by decide)
  have y_pgs : y.regs pgs = y₀.regs pgs := nc pgs (by decide) (by decide)
  have y_src : y.regs src = y₀.regs src := nc src (by decide) (by decide)
  have y_cd : y.regs cd = y₀.regs cd := nc cd (by decide) (by decide)
  -- the heights
  obtain ⟨βT, hβT⟩ : ∃ b, bitsT (C₁.d + C₂.d) βs βh = b := ⟨_, rfl⟩
  obtain ⟨βC, hβC⟩ : ∃ b, bitsC n (C₁.d + C₂.d) bS = b := ⟨_, rfl⟩
  have hsb' : ∀ k j, ratBits ((extProd C₁ C₂).src k j) ≤ max βs βh :=
    fun k j => (hsb k j).trans (le_max_left _ _)
  have hhb' : ∀ h ∈ gs, ∀ k i, ratBits (h.1 k i : ℚ) ≤ max βs βh :=
    fun h hh k i => (hhb h hh k i).trans (le_max_right _ _)
  have hTb : ∀ q i, ratBits (halves ((extProd C₁ C₂).srcImage gs[k]) q i) ≤ max βT βC :=
    fun q i => (ratBits_halves_le (fun k' j =>
      (ratBits_srcImage_le hw hsb' (hhb' _ (List.getElem_mem hlt)) k' j).trans
        (by rw [← hβT]; exact le_rfl)) q i).trans (le_max_left _ _)
  have hcb : ∀ (j : Fin B.length) t', ratBits (Fin.append
      (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
      (coordsOr (Fin.append C₁.src C₂.src) (B.get j)) t') ≤ max βT βC :=
    fun j t' => (ratBits_append_le (fun k' => (ratBits_coordsOr_le hSb (hBb j) k').trans
      (by rw [← hβC])) t').trans (le_max_right _ _)
  -- 1. the source images
  have hmy : ∀ a' < F₀, y.mem a' = y₀.mem a' := g_mem
  have hal : A = ImageW.alloc (C₁.d + C₂.d) (n + n) (max βs βh) + HalvesW.alloc (C₁.d + C₂.d) n +
      ColCombW.alloc B.length n ((C₁.d + C₂.d) + (C₁.d + C₂.d)) (max βT βC) +
      RelGLW.alloc n B.length (bitsR n (C₁.d + C₂.d) bS βs βh) + gs.length + 2 := by
    rw [← hA, ← hβT, ← hβC]; rfl
  unfold genBody
  wram_exec
  obtain ⟨z₁, hz₁, hTh₁, hV₁, hlo₁, hhi₁, hm₁, hr₁⟩ := imageC_exec hw y (C := extProd C₁ C₂)
    (gs := gs) (k := k) (F := F) (β := max βs βh) hlt hk y_one hF y_beta y_half
    (by rw [y_pgs]; exact (h_gs.mono_mem hmy).mono hF0)
    (by rw [y_src]; exact (h_src.mono_mem hmy).mono hF0) hsb' hhb'
    (hfit.of_le (by
      change F + ImageW.alloc (C₁.d + C₂.d) (n + n) (max βs βh) ≤ _; omega))
  have hz₁' : ExecWithin w imageC y z₁ (ImageW.time (C₁.d + C₂.d) (n + n) (max βs βh) + 13) := hz₁
  have hhi₁' : z₁.regs frontier ≤ F + ImageW.alloc (C₁.d + C₂.d) (n + n) (max βs βh) := hhi₁
  clear hhi₁
  refine WP.of_execWithin hz₁' ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F', z₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hV₁ hlo₁ hhi₁'
  -- 2. their halves
  wram_exec
  obtain ⟨z₂, hz₂, hHh₂, hV₂, hfr₂, hm₂, hr₂⟩ := halvesAt_exec z₁ (rin := Th) (rm := nn) (rout := Hh)
    (by decide) (by decide) (by decide) (by decide) (D' := C₁.d + C₂.d) (m := n) (F := F₁)
    (R := (extProd C₁ C₂).srcImage gs[k]) hF₁ hV₁
    (by rw [hr₁ nn (by decide) (by decide) (by decide) (by decide), y_nn])
    (hfit.of_le (by omega))
  refine WP.of_execWithin hz₂ ?_
  -- 3. their descent
  have m₂₀ : ∀ a' < F₀, z₂.mem a' = y₀.mem a' := fun a' ha => by
    rw [hm₂ a' (by omega), hm₁ a' (by omega), hmy a' ha]
  have z₂cd : z₂.regs cd = y₀.regs cd := by
    rw [hr₂ cd (by decide) (by decide) (by decide), hr₁ cd (by decide) (by decide) (by decide)
      (by decide), y_cd]
  wram_exec
  obtain ⟨z₃, hz₃, hDh₃, hV₃, hhi₃, hlo₃, hm₃, hr₃⟩ := combAt_exec hw z₂ (rv := Hh) (rout := Dh)
    (by decide) (by decide) (by decide) (mv := n) (nv := (C₁.d + C₂.d) + (C₁.d + C₂.d))
    (e := B.length) (F := F₁ + HalvesW.alloc (C₁.d + C₂.d) n)
    (β := max βT βC) (V := halves ((extProd C₁ C₂).srcImage gs[k]))
    (c := fun j => Fin.append (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
      (coordsOr (Fin.append C₁.src C₂.src) (B.get j))) hfr₂
    (by rw [hr₂ beta (by decide) (by decide) (by decide), hr₁ beta (by decide) (by decide)
      (by decide) (by decide), y_beta])
    (by rw [hr₂ half (by decide) (by decide) (by decide), hr₁ half (by decide) (by decide)
      (by decide) (by decide), y_half])
    (by rw [hr₂ ne (by decide) (by decide) (by decide), hr₁ ne (by decide) (by decide)
      (by decide) (by decide), y_ne])
    (by rw [hHh₂, ← hfr₂]; exact hV₂) (by rw [z₂cd]; omega)
    (fun i => by rw [z₂cd, m₂₀ _ (by omega)]
                 exact RatVec.vecAt_mono ((h_cdv i).mono_mem m₂₀) (by omega))
    hTb (fun i t' => hcb i t') (hfit.of_le (by omega))
  refine WP.of_execWithin hz₃ ?_
  obtain ⟨F₃, hF₃⟩ : ∃ F', z₃.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₃] at hV₃ hhi₃ hlo₃
  rw [← descSrcF_eq_comb] at hV₃
  -- 4. the relative map
  have m₃₀ : ∀ a' < F₀, z₃.mem a' = y₀.mem a' := fun a' ha => by
    rw [hm₃ a' (by omega), m₂₀ a' ha]
  have z₃pB : z₃.regs pB = y₀.regs pB := by
    rw [hr₃ pB (by decide) (by decide) (by decide), hr₂ pB (by decide) (by decide) (by decide),
      hr₁ pB (by decide) (by decide) (by decide) (by decide), y_pB]
  have hYb : ∀ j l, (descSrcF C₁ C₂ B gs[k] j l).num.natAbs ≤
      2 ^ bitsR n (C₁.d + C₂.d) bS βs βh ∧
      (descSrcF C₁ C₂ B gs[k] j l).den ≤ 2 ^ bitsR n (C₁.d + C₂.d) bS βs βh := by
    intro j l
    rw [descSrcF_eq_comb]
    have hb := CosetOps.ratBits_sum_smul_le hw (V := halves ((extProd C₁ C₂).srcImage gs[k]))
      (c := Fin.append (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
        (coordsOr (Fin.append C₁.src C₂.src) (B.get j))) hTb (hcb j) l
    obtain ⟨h₁, h₂⟩ := CosetOps.num_den_le_of_ratBits hb
    have hp : 2 ^ (4 * max βT βC * ((C₁.d + C₂.d) + (C₁.d + C₂.d)) + 3) ≤
        2 ^ bitsR n (C₁.d + C₂.d) bS βs βh :=
      Nat.pow_le_pow_right (by norm_num) (by
        unfold bitsR bitsD; rw [hβT, hβC]; exact le_max_right _ _)
    exact ⟨h₁.trans hp, h₂.trans hp⟩
  have hBb' : ∀ j l, (B.get j l).num.natAbs ≤ 2 ^ bitsR n (C₁.d + C₂.d) bS βs βh ∧
      (B.get j l).den ≤ 2 ^ bitsR n (C₁.d + C₂.d) bS βs βh := by
    intro j l
    have hp : 2 ^ bS ≤ 2 ^ bitsR n (C₁.d + C₂.d) bS βs βh :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    exact ⟨(hBb j l).1.trans hp, (hBb j l).2.trans hp⟩
  wram_exec
  obtain ⟨z₄, hz₄, hfl₄, hres₄, hlo₄, hhi₄, hm₄, hr₄⟩ := relglC_exec hw z₃ (Bv := B.get)
    (Y := descSrcF C₁ C₂ B gs[k]) (F := F₃) (b := bitsR n (C₁.d + C₂.d) bS βs βh) hF₃
    (by rw [hr₃ beta (by decide) (by decide) (by decide), hr₂ beta (by decide) (by decide)
      (by decide), hr₁ beta (by decide) (by decide) (by decide) (by decide), y_beta])
    (by rw [hr₃ half (by decide) (by decide) (by decide), hr₂ half (by decide) (by decide)
      (by decide), hr₁ half (by decide) (by decide) (by decide) (by decide), y_half])
    (by rw [z₃pB]; exact Proj.vecListAt_mono (h_B.mono_mem m₃₀) (by omega))
    (by rw [hDh₃]; exact hV₃) hBb' hYb (hfit.of_le (by omega))
  refine WP.of_execWithin hz₄ ?_
  obtain ⟨F₄, hF₄⟩ : ∃ F', z₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄] at hres₄ hlo₄ hhi₄
  -- the registers of `z₄`
  have r₄ : ∀ r : Fin 210, 171 ≤ r.val → r ≠ frontier → r ≠ Th → r ≠ Hh → r ≠ Dh → r ≠ t →
      z₄.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ => by
    rw [hr₄ r hr h₁, hr₃ r hr h₄ h₁, hr₂ r hr h₃ h₁, hr₁ r hr h₂ h₁ h₅]
  have z₄one : z₄.regs one = 1 := by
    rw [r₄ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y_one]
  have z₄kk : z₄.regs kk = k := by
    rw [r₄ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have z₄Lp : z₄.regs Lp = y.regs Lp :=
    r₄ Lp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z₄Ln : z₄.regs Ln = y.regs Ln :=
    r₄ Ln (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m₄ : ∀ a' < F, z₄.mem a' = y.mem a' := fun a' ha => by
    rw [hm₄ a' (by omega), hm₃ a' (by omega), hm₂ a' (by omega), hm₁ a' ha]
  have hstep := RebaseW.take_succ_filterMap gs (fun h => relGL B.get (descSrcF C₁ C₂ B h)) hlt
  have hLv : GLListAt w z₄.mem (y.regs Lp)
      ((gs.take k).filterMap fun h => relGL B.get (descSrcF C₁ C₂ B h)) F₄ :=
    (g_Lp.mono_mem m₄).mono (by omega)
  have hlen_le : ((gs.take k).filterMap fun h => relGL B.get (descSrcF C₁ C₂ B h)).length ≤
      gs.length := by
    have h₁ := List.length_filterMap_le (fun h => relGL B.get (descSrcF C₁ C₂ B h)) (gs.take k)
    have h₂ := List.length_take_le k gs
    omega
  have hTime : ∀ L, L ≤ gs.length → ImageW.time (C₁.d + C₂.d) (n + n) (max βs βh) + 13 +
      (HalvesW.time (C₁.d + C₂.d) n + 5) +
      (ColCombW.time B.length n ((C₁.d + C₂.d) + (C₁.d + C₂.d)) (max βT βC) + 8) +
      (RelGLW.time n B.length (bitsR n (C₁.d + C₂.d) bS βs βh) + 6) + (7 * L + 20) + 3 ≤
      genTime n (C₁.d + C₂.d) B.length gs.length bS βs βh := by
    intro L hL
    unfold genTime
    rw [hβT, hβC]
    have : 7 * L ≤ 7 * gs.length := Nat.mul_le_mul_left _ hL
    omega
  cases hrel : relGL B.get (descSrcF C₁ C₂ B gs[k]) with
  | none =>
    have hfl : z₄.regs gFlag = 0 := by
      rw [hfl₄, hrel]; rfl
    have hz1 : z₄.regs gFlag ≠ z₄.regs one := by rw [hfl, z₄one]; omega
    have hk1 : Fits w (k + 1) := hfit.of_le (by omega)
    wram_exec [hz1, z₄kk, z₄one]
    refine ⟨by have := hTime 0 (Nat.zero_le _); omega, ⟨fun r hr hc => ?_, by wram_simp,
      fun a' ha => by wram_simp; rw [m₄ a' (by omega), hmy a' ha], by wram_simp; omega,
      by wram_simp [hF₄]; rw [hA]; omega, ?_, ?_⟩,
      by wram_simp⟩
    · have hc' := hc
      simp only [Changed, not_or] at hc'
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, -⟩ := hc'
      wram_simp
      rw [r₄ r hr c₁ c₇ c₈ c₉ c₅]
      exact g_regs r hr hc
    · wram_simp
      rw [z₄Ln, g_Ln, hstep, hrel]
      simp
    · wram_simp
      rw [z₄Lp, hstep, hrel, hF₄]
      simp only [Option.toList_none, List.append_nil]
      exact hLv
  | some g =>
    have hfl : z₄.regs gFlag = 1 := by
      rw [hfl₄, hrel]; rfl
    have hz1 : z₄.regs gFlag = z₄.regs one := by rw [hfl, z₄one]
    have hgA : IntMatTableAt w z₄.mem (z₄.regs gRes) g.1 F₄ := hres₄ g hrel
    wram_exec [hz1]
    obtain ⟨z₅, hz₅, hLp₅, hLn₅, hGL₅, hfr₅, hm₅, hr₅⟩ := appendStep_exec z₄
      (l := (gs.take k).filterMap fun h => relGL B.get (descSrcF C₁ C₂ B h)) (A := g)
      (Pv := y.regs Lp) (Av := z₄.regs gRes) (F := F₄)
      z₄Lp (by rw [z₄Ln, g_Ln]) rfl hF₄ z₄one hLv hgA
      (hfit.of_le (by omega))
    refine WP.of_execWithin hz₅ ?_
    have z₅kk : z₅.regs kk = k := by
      rw [hr₅ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), z₄kk]
    have z₅one : z₅.regs one = 1 := by
      rw [hr₅ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), z₄one]
    have hk1 : Fits w (k + 1) := hfit.of_le (by omega)
    wram_exec [z₅kk, z₅one]
    refine ⟨by have := hTime _ hlen_le; omega, ⟨fun r hr hc => ?_, by wram_simp,
      fun a' ha => by wram_simp; rw [hm₅ a' (by omega), m₄ a' (by omega), hmy a' ha],
      by wram_simp; omega, by wram_simp; rw [hfr₅, hA]; omega, ?_, ?_⟩, by wram_simp⟩
    · have hc' := hc
      simp only [Changed, not_or] at hc'
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀⟩ := hc'
      wram_simp
      rw [hr₅ r hr c₁₀ c₅ c₆ c₂ c₃ c₁, r₄ r hr c₁ c₇ c₈ c₉ c₅]
      exact g_regs r hr hc
    · wram_simp
      rw [hLn₅, hstep, hrel]
      rfl
    · wram_simp
      rw [hLp₅, hstep, hrel]
      exact hGL₅

/-! #### The preparation and the program -/

/-- The concatenated bases, the coordinate systems, the descended representative images, the record
of `srcCoset` and the empty list of generators. -/
def prep : Code .standard 210 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  ⟪catS⟫; ⟪colT⟫; D ← *pcx; ⟪zvec⟫; ⟪coords⟫; ne ← *pB;
  ⟪halvesAt pr nn' Hr⟫; ⟪combAt Hr rrep⟫;
  src ← frontier; *src ← D; t ← pcx + one; t ← *t; a ← src + one; *a ← t; a ← a + one; *a ← t;
  t ← pcx + three; t ← *t; a ← a + one; *a ← t; frontier ← a + one;
  Lp ← frontier; *Lp ← zero; frontier ← Lp + one; Ln ← #0; mg ← *pgs; kk ← #0 ]

/-- **The descent core**: the preparation, then the generator loop. -/
def program : Code .standard 210 := ram[ ⟪prep⟫; while kk < mg do [ ⟪genBody⟫ ] ]

set_option maxHeartbeats 4000000 in
/-- **The preparation.** -/
theorem prep_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 210) {n n' : ℕ} {C₁ C₂ : CosetF n n'}
    {B : List (Vec n)} {r : Fin (C₁.d + C₂.d) → Vec (n' + n')}
    {gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)} {f bS βr : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hB : VecListAt w x.mem (x.regs pB) B.get f)
    (hs1 : VecListAt w x.mem (x.regs ps1) C₁.src f) (hs2 : VecListAt w x.mem (x.regs ps2) C₂.src f)
    (hr : VecListAt w x.mem (x.regs pr) r f) (hgs : GLListAt w x.mem (x.regs pgs) gs f)
    (hcx : CosetAt w x.mem (x.regs pcx) (extProd C₁ C₂) f) (hn' : x.regs nn' = n')
    (hSb : ∀ k l, (Fin.append C₁.src C₂.src k l).num.natAbs ≤ 2 ^ bS ∧
      (Fin.append C₁.src C₂.src k l).den ≤ 2 ^ bS)
    (hBb : ∀ j l, (B.get j l).num.natAbs ≤ 2 ^ bS ∧ (B.get j l).den ≤ 2 ^ bS)
    (hrb : ∀ k l, ratBits (r k l) ≤ βr)
    (hfit : Fits w (f + prepAlloc n n' C₁.d C₂.d B.length bS βr)) :
    ∃ y, ExecWithin w prep x y (prepTime n n' C₁.d C₂.d B.length bS βr) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + prepAlloc n n' C₁.d C₂.d B.length bS βr ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧ y.regs ne = B.length ∧
      y.regs mg = gs.length ∧ y.regs kk = 0 ∧ y.regs Ln = 0 ∧
      y.regs cd + B.length ≤ y.regs frontier ∧
      (∀ j : Fin B.length, VecAt w y.mem (y.mem (y.regs cd + j))
        (Fin.append (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
          (coordsOr (Fin.append C₁.src C₂.src) (B.get j))) (y.regs frontier)) ∧
      VecListAt w y.mem (y.regs rrep) (fun j => glueApply C₁ C₂ (fun k => extAdd (r k)) (B.get j))
        (y.regs frontier) ∧
      CosetAt w y.mem (y.regs src) (srcCoset (extProd C₁ C₂)) (y.regs frontier) ∧
      y.regs Lp + 1 ≤ y.regs frontier ∧ f ≤ y.regs Lp ∧
      GLListAt w y.mem (y.regs Lp) ([] : List (GL (Fin B.length) ℤ)) (y.regs frontier) ∧
      ∀ q : Fin 210, 171 ≤ q.val → q.val ≤ 181 → q ≠ frontier → y.regs q = x.regs q := by
  -- the dimensions
  obtain ⟨hcx4, hcxd, hcxs, -, hcxg⟩ := hcx
  have hs1' := hs1
  have hs2' := hs2
  obtain ⟨hb1, hd1, hk1, -⟩ := hs1'
  obtain ⟨hb2, hd2, hk2, -⟩ := hs2'
  have hB' := hB
  obtain ⟨hBp, hBn, -, -⟩ := hB'
  have hgs' := hgs
  obtain ⟨hgp, hgn, -⟩ := hgs'
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, C₁.d + C₂.d = D₀ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, B.length = E := ⟨_, rfl⟩
  obtain ⟨βC, hβC⟩ : ∃ b, bitsC n (C₁.d + C₂.d) bS = b := ⟨_, rfl⟩
  have hal : prepAlloc n n' C₁.d C₂.d B.length bS βr = VecCatW.alloc C₁.d C₂.d +
      ColTableW.alloc n (C₁.d + C₂.d) + ZeroVecW.alloc (C₁.d + C₂.d) +
      CoordsDW.alloc n (C₁.d + C₂.d) B.length bS + HalvesW.alloc (C₁.d + C₂.d) n' +
      ColCombW.alloc B.length n' ((C₁.d + C₂.d) + (C₁.d + C₂.d)) (max βr βC) + 5 := by
    rw [← hβC]; rfl
  rw [hal] at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := by
    have : VecCatW.alloc C₁.d C₂.d = 2 + C₁.d + C₂.d := rfl
    have : ZeroVecW.alloc (C₁.d + C₂.d) = C₁.d + C₂.d + 7 := rfl
    exact hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold prep
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have g₀ : ∀ q : Fin 210, 171 ≤ q.val → q.val ≤ 194 → x₀.regs q = x.regs q := by
    intro q hq hq'
    have n₁ : q ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ two := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ three := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    subst hx₀; wram_simp
  -- 1. `S`
  obtain ⟨y₁, hy₁, hS₁, hV₁, hfr₁, hm₁, hr₁⟩ := catS_exec hw x₀ (V₁ := C₁.src) (V₂ := C₂.src)
    (F := f) (by rw [g₀ frontier (by decide) (by decide), hf])
    (by rw [g₀ ps1 (by decide) (by decide), em₀]; exact hs1)
    (by rw [g₀ ps2 (by decide) (by decide), em₀]; exact hs2) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F', f + VecCatW.alloc C₁.d C₂.d = F' := ⟨_, rfl⟩
  rw [hF₁] at hfr₁
  have hVc : VecCatW.alloc C₁.d C₂.d = 2 + C₁.d + C₂.d := rfl
  -- 2. its column table
  wram_exec
  obtain ⟨y₂, hy₂, hT₂, hTab₂, hfr₂, hm₂, hr₂⟩ := colT_exec y₁ (V := Fin.append C₁.src C₂.src)
    (F := F₁) hfr₁ (by rw [hS₁, ← hfr₁]; exact hV₁) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ F', F₁ + ColTableW.alloc n (C₁.d + C₂.d) = F' := ⟨_, rfl⟩
  rw [hF₂] at hfr₂
  have m₂ : ∀ a' < f, y₂.mem a' = x.mem a' := fun a' ha => by
    rw [hm₂ a' (by omega), hm₁ a' ha, em₀]
  have y₂pcx : y₂.regs pcx = x.regs pcx := by
    rw [hr₂ pcx (by decide) (by decide) (by decide), hr₁ pcx (by decide) (by decide) (by decide),
      g₀ pcx (by decide) (by decide)]
  have hrd : y₂.mem (x.regs pcx) = C₁.d + C₂.d := by rw [m₂ _ (by omega), hcxd]
  -- 3. the zero vector
  wram_exec [y₂pcx, hrd]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have g₃ : ∀ q : Fin 210, 171 ≤ q.val → q ≠ D → x₃.regs q = y₂.regs q := by
    intro q hq hqD; subst hx₃; wram_simp
  obtain ⟨y₃, hy₃, hzv₃, hZ₃, hfr₃, hm₃, hr₃⟩ := zvec_exec hw x₃ (k := C₁.d + C₂.d) (F := F₂)
    (by rw [g₃ frontier (by decide) (by decide), hfr₂]) (by subst hx₃; wram_simp)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨F₃, hF₃⟩ : ∃ F', F₂ + ZeroVecW.alloc (C₁.d + C₂.d) = F' := ⟨_, rfl⟩
  rw [hF₃] at hfr₃
  have hZv : ZeroVecW.alloc (C₁.d + C₂.d) = C₁.d + C₂.d + 7 := rfl
  -- 4. the doubled coordinates
  have m₃ : ∀ a' < f, y₃.mem a' = x.mem a' := fun a' ha => by
    rw [hm₃ a' (by omega), em₃, m₂ a' ha]
  -- inputs and constants so far
  have I₃ : ∀ q : Fin 210, 171 ≤ q.val → q.val ≤ 181 → q ≠ frontier → y₃.regs q = x.regs q := by
    intro q hq hq' hqf
    have c₁ : q ≠ zv := Fin.ne_of_val_ne (by simp; omega)
    have c₂ : q ≠ D := Fin.ne_of_val_ne (by simp; omega)
    have c₃ : q ≠ T := Fin.ne_of_val_ne (by simp; omega)
    have c₄ : q ≠ S := Fin.ne_of_val_ne (by simp; omega)
    rw [hr₃ q hq c₁ hqf, g₃ q hq c₂, hr₂ q hq c₃ hqf, hr₁ q hq c₄ hqf, g₀ q hq (by omega)]
  have K₃ : ∀ q : Fin 210, q = one ∨ q = two ∨ q = three ∨ q = zero → y₃.regs q = x₀.regs q := by
    intro q hq
    have hq171 : 171 ≤ q.val := by rcases hq with rfl | rfl | rfl | rfl <;> decide
    have c₁ : q ≠ zv := by rcases hq with rfl | rfl | rfl | rfl <;> decide
    have c₂ : q ≠ D := by rcases hq with rfl | rfl | rfl | rfl <;> decide
    have c₃ : q ≠ T := by rcases hq with rfl | rfl | rfl | rfl <;> decide
    have c₄ : q ≠ S := by rcases hq with rfl | rfl | rfl | rfl <;> decide
    have c₅ : q ≠ frontier := by rcases hq with rfl | rfl | rfl | rfl <;> decide
    rw [hr₃ q hq171 c₁ c₅, g₃ q hq171 c₂, hr₂ q hq171 c₃ c₅, hr₁ q hq171 c₄ c₅]
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have y₃one : y₃.regs one = 1 := by rw [K₃ one (by simp), x₀one]
  have y₃T : y₃.regs T = F₁ := by
    rw [hr₃ T (by decide) (by decide) (by decide), g₃ T (by decide) (by decide), hT₂]
  have y₃D : y₃.regs D = C₁.d + C₂.d := by
    rw [hr₃ D (by decide) (by decide) (by decide)]; subst hx₃; wram_simp
  have m₃₂ : ∀ a' < F₂, y₃.mem a' = y₂.mem a' := fun a' ha => by rw [hm₃ a' ha, em₃]
  have hTab₃ : RatTableAt w y₃.mem F₁ (cosetColTable (Fin.append C₁.src C₂.src)) F₃ :=
    (by rw [hfr₂] at hTab₂; exact (hTab₂.mono_mem m₃₂).mono (by omega))
  have hB₃ : VecListAt w y₃.mem (y₃.regs pB) B.get F₃ := by
    rw [I₃ pB (by decide) (by decide) (by decide)]
    exact Proj.vecListAt_mono (hB.mono_mem m₃) (by omega)
  -- 4. the doubled coordinates
  wram_exec
  obtain ⟨y₄, hy₄, hcd₄, hcd₄', hV₄, hlo₄, hhi₄, hm₄, hr₄⟩ := coords_exec hw y₃
    (Sv := Fin.append C₁.src C₂.src) (Bv := B.get) (F := F₃) (b := bS) hfr₃
    (by rw [I₃ beta (by decide) (by decide) (by decide), hbeta])
    (by rw [I₃ half (by decide) (by decide) (by decide), hhalf])
    (by rw [y₃T]; exact hTab₃) hB₃ (by rw [hzv₃, ← hfr₃]; exact hZ₃) y₃D hSb hBb (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄] at hcd₄' hV₄ hlo₄ hhi₄
  have I₄ : ∀ q : Fin 210, 171 ≤ q.val → q.val ≤ 181 → q ≠ frontier → y₄.regs q = x.regs q :=
    fun q hq hq' hqf => by
      rw [hr₄ q hq (Fin.ne_of_val_ne (by simp; omega)) hqf, I₃ q hq hq' hqf]
  have m₄ : ∀ a' < f, y₄.mem a' = x.mem a' := fun a' ha => by rw [hm₄ a' (by omega), m₃ a' ha]
  have hrd₄ : y₄.mem (x.regs pB) = B.length := by rw [m₄ _ (by omega), hBn]
  -- 5. the halves of `r`
  wram_exec [I₄ pB (by decide) (by decide) (by decide), hrd₄]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have g₅ : ∀ q : Fin 210, 171 ≤ q.val → q ≠ ne → x₅.regs q = y₄.regs q := by
    intro q hq hqn; subst hx₅; wram_simp
  obtain ⟨y₅, hy₅, hHr₅, hV₅, hfr₅, hm₅, hr₅⟩ := halvesAt_exec x₅ (rin := pr) (rm := nn')
    (rout := Hr) (by decide) (by decide) (by decide) (by decide) (D' := C₁.d + C₂.d) (m := n')
    (F := F₄) (R := r) (by rw [g₅ frontier (by decide) (by decide), hF₄])
    (by rw [g₅ pr (by decide) (by decide), I₄ pr (by decide) (by decide) (by decide), em₅]
        exact Proj.vecListAt_mono (hr.mono_mem m₄) (by omega))
    (by rw [g₅ nn' (by decide) (by decide), I₄ nn' (by decide) (by decide) (by decide), hn'])
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨F₅, hF₅⟩ : ∃ F', F₄ + HalvesW.alloc (C₁.d + C₂.d) n' = F' := ⟨_, rfl⟩
  rw [hF₅] at hfr₅
  -- 6. the descended representative images
  have y₅cd : y₅.regs cd = y₄.regs cd := by
    rw [hr₅ cd (by decide) (by decide) (by decide), g₅ cd (by decide) (by decide)]
  have y₅ne : y₅.regs ne = B.length := by
    rw [hr₅ ne (by decide) (by decide) (by decide)]; subst hx₅; wram_simp
  have m₅₄ : ∀ a' < F₄, y₅.mem a' = y₄.mem a' := fun a' ha => by rw [hm₅ a' ha, em₅]
  have hcb : ∀ (j : Fin B.length) t', ratBits (Fin.append
      (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
      (coordsOr (Fin.append C₁.src C₂.src) (B.get j)) t') ≤ max βr βC :=
    fun j t' => (ratBits_append_le (fun k' => (ratBits_coordsOr_le hSb (hBb j) k').trans
      (by rw [← hβC])) t').trans (le_max_right _ _)
  wram_exec
  obtain ⟨y₆, hy₆, hrep₆, hV₆, hhi₆, hlo₆, hm₆, hr₆⟩ := combAt_exec hw y₅ (rv := Hr) (rout := rrep)
    (by decide) (by decide) (by decide) (mv := n') (nv := (C₁.d + C₂.d) + (C₁.d + C₂.d))
    (e := B.length) (F := F₅) (β := max βr βC) (V := halves r)
    (c := fun j => Fin.append (coordsOr (Fin.append C₁.src C₂.src) (B.get j))
      (coordsOr (Fin.append C₁.src C₂.src) (B.get j))) hfr₅
    (by rw [hr₅ beta (by decide) (by decide) (by decide), g₅ beta (by decide) (by decide),
      I₄ beta (by decide) (by decide) (by decide), hbeta])
    (by rw [hr₅ half (by decide) (by decide) (by decide), g₅ half (by decide) (by decide),
      I₄ half (by decide) (by decide) (by decide), hhalf]) y₅ne
    (by rw [hHr₅, ← hfr₅]; exact hV₅) (by rw [y₅cd]; omega)
    (fun i => by rw [y₅cd, m₅₄ _ (by omega)]; exact RatVec.vecAt_mono ((hV₄ i).mono_mem m₅₄) (by omega))
    (fun q i => (ratBits_halves_le (fun k j => hrb k j) q i).trans (le_max_left _ _))
    hcb (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₆] at hV₆ hhi₆ hlo₆
  rw [← descRep_eq_comb] at hV₆
  -- 7. the record of `srcCoset` and the empty list
  have R₆ : ∀ q : Fin 210, 171 ≤ q.val → q ≠ rrep → q ≠ frontier → q ≠ Hr → q ≠ ne → q ≠ cd →
      y₆.regs q = y₃.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [hr₆ q hq h₁ h₂, hr₅ q hq h₃ h₂, g₅ q hq h₄, hr₄ q hq h₅ h₂]
  have I₆ : ∀ q : Fin 210, 171 ≤ q.val → q.val ≤ 181 → q ≠ frontier → y₆.regs q = x.regs q :=
    fun q hq hq' hqf => by
      rw [R₆ q hq (Fin.ne_of_val_ne (by simp; omega)) hqf (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)), I₃ q hq hq' hqf]
  have y₆D : y₆.regs D = C₁.d + C₂.d := by
    rw [R₆ D (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₃D]
  have y₆one : y₆.regs one = 1 := by
    rw [R₆ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₃one]
  have y₆three : y₆.regs three = 3 := by
    rw [R₆ three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      K₃ three (by simp)]
    subst hx₀; wram_simp
  have y₆zero : y₆.regs zero = 0 := by
    rw [R₆ zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      K₃ zero (by simp)]
    subst hx₀; wram_simp
  have y₆cd : y₆.regs cd = y₄.regs cd := by
    rw [hr₆ cd (by decide) (by decide) (by decide), y₅cd]
  have y₆ne : y₆.regs ne = B.length := by
    rw [hr₆ ne (by decide) (by decide) (by decide), y₅ne]
  have m₆ : ∀ a' < F₄, y₆.mem a' = y₄.mem a' := fun a' ha => by
    rw [hm₆ a' (by omega), m₅₄ a' ha]
  have m₆x : ∀ a' < f, y₆.mem a' = x.mem a' := fun a' ha => by
    rw [m₆ a' (by omega), m₄ a' ha]
  have hpcx := I₆ pcx (by decide) (by decide) (by decide)
  have hpgs := I₆ pgs (by decide) (by decide) (by decide)
  have rd₁ : y₆.mem (x.regs pcx + 1) = x.mem (x.regs pcx + 1) := m₆x _ (by omega)
  have rd₃ : y₆.mem (x.regs pcx + 3) = x.mem (x.regs pcx + 3) := m₆x _ (by omega)
  have rdg : y₆.mem (x.regs pgs) = gs.length := by rw [m₆x _ (by omega), hgn]
  have hfF6 : F₆ ≤ f + (VecCatW.alloc C₁.d C₂.d + ColTableW.alloc n (C₁.d + C₂.d) +
      ZeroVecW.alloc (C₁.d + C₂.d) + CoordsDW.alloc n (C₁.d + C₂.d) B.length bS +
      HalvesW.alloc (C₁.d + C₂.d) n' +
      ColCombW.alloc B.length n' ((C₁.d + C₂.d) + (C₁.d + C₂.d)) (max βr βC)) := by omega
  have f₁ : Fits w (x.regs pcx + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (x.regs pcx + 3) := hfit.of_le (by omega)
  have f₃ : Fits w (F₆ + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F₆ + 1 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (F₆ + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (F₆ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₇ : Fits w (F₆ + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hF₆, y₆D, hpcx, y₆one, rd₁, y₆three, rd₃, y₆zero, hpgs, rdg]
  have hlow : ∀ a' < F₆, ∀ {v₀ v₁ v₂ v₃ v₄ : ℕ},
      Function.update (Function.update (Function.update (Function.update (Function.update y₆.mem
        F₆ v₀) (F₆ + 1) v₁) (F₆ + 1 + 1) v₂) (F₆ + 1 + 1 + 1) v₃) (F₆ + 1 + 1 + 1 + 1) v₄ a' =
        y₆.mem a' := by
    intro a' ha v₀ v₁ v₂ v₃ v₄
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨by unfold prepTime; rw [hβC] at *; omega, by wram_simp; omega,
    by wram_simp; rw [hal]; omega, fun a' ha => by wram_simp; exact m₆x a' ha,
    by wram_simp [y₆one], by wram_simp [y₆ne], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [y₆cd]; omega, fun j => ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, ?_, fun q hq hq' hqf => ?_⟩
  · have hj := j.2
    wram_simp
    rw [y₆cd, m₆ _ (by omega)]
    refine RatVec.vecAt_mono ((hV₄ j).mono_mem fun a' ha => ?_) ?_
    · rw [hlow a' (by omega), m₆ a' ha]
    · omega
  · wram_simp
    rw [hrep₆]
    refine Proj.vecListAt_mono (hV₆.mono_mem fun a' ha => ?_) (by omega)
    rw [hlow a' ha]
  · wram_simp
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
      exact Proj.vecListAt_mono (hcxs.mono_mem fun a' ha => by
        rw [hlow a' (by omega), m₆x a' ha]) (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
      exact Proj.vecListAt_mono (hcxs.mono_mem fun a' ha => by
        rw [hlow a' (by omega), m₆x a' ha]) (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact (hcxg.mono_mem fun a' ha => by rw [hlow a' (by omega), m₆x a' ha]).mono (by omega)
  · wram_simp
    exact ⟨by simp, by simp, fun k hk => absurd hk (by simp)⟩
  · have n₁ : q ≠ src := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : q ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : q ≠ a := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : q ≠ Lp := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : q ≠ Ln := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : q ≠ mg := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : q ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
    exact I₆ q hq hq' hqf


set_option maxHeartbeats 2000000 in
/-- **The descent core** (refines the representative images and the unpruned generators of
`descendF`). For `w ≥ 2`, an integral basis `B` at `pB` (`VecListAt`), the bases of the cosets
`C₁`, `C₂` at `ps1`, `ps2`, filtered representative images `r` of the external product at `pr`
(`VecListAt`), generators `gs` at `pgs` (`GLListAt`) and the external product `extProd C₁ C₂` at
`pcx` (`CosetAt`), all below the frontier `f`, with `n`, `n'` in `nn`, `nn'`, the radix in `beta`,
`w / 2` in `half`, entry bounds `bS` (numerators and denominators of `src₁ ++ src₂` and `B`), `βr`
(bits of `r`), `βs` (bits of the external basis), `βh` (bits of the generators), and
`f + alloc …` fitting a word, the program leaves in `rrep` the list of the images
`glueApply C₁ C₂ (extAdd ∘ r) (B j)` and in `Lp` the list
`gs.filterMap (fun h => relGL B (descSrcF C₁ C₂ B h))`, within `time …` instructions. Memory below
`f` and the input registers are unchanged; every cell written after a call of `RatSolveW` or
`RelGLW` lies at or above that call's frontier. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 210) {n n' : ℕ} {C₁ C₂ : CosetF n n'}
    {B : List (Vec n)} {r : Fin (C₁.d + C₂.d) → Vec (n' + n')}
    {gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)} {f bS βr βs βh : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hB : VecListAt w x.mem (x.regs pB) B.get f)
    (hs1 : VecListAt w x.mem (x.regs ps1) C₁.src f) (hs2 : VecListAt w x.mem (x.regs ps2) C₂.src f)
    (hr : VecListAt w x.mem (x.regs pr) r f) (hgs : GLListAt w x.mem (x.regs pgs) gs f)
    (hcx : CosetAt w x.mem (x.regs pcx) (extProd C₁ C₂) f) (hn : x.regs nn = n)
    (hn' : x.regs nn' = n')
    (hSb : ∀ k l, (Fin.append C₁.src C₂.src k l).num.natAbs ≤ 2 ^ bS ∧
      (Fin.append C₁.src C₂.src k l).den ≤ 2 ^ bS)
    (hBb : ∀ j l, (B.get j l).num.natAbs ≤ 2 ^ bS ∧ (B.get j l).den ≤ 2 ^ bS)
    (hrb : ∀ k l, ratBits (r k l) ≤ βr)
    (hsb : ∀ k j, ratBits ((extProd C₁ C₂).src k j) ≤ βs)
    (hhb : ∀ h ∈ gs, ∀ k i, ratBits (h.1 k i : ℚ) ≤ βh)
    (hfit : Fits w (f + alloc n n' C₁.d C₂.d B.length gs.length bS βr βs βh)) :
    ∃ y, ExecWithin w program x y (time n n' C₁.d C₂.d B.length gs.length bS βr βs βh) ∧
      VecListAt w y.mem (y.regs rrep) (fun j => glueApply C₁ C₂ (fun k => extAdd (r k)) (B.get j))
        (y.regs frontier) ∧
      GLListAt w y.mem (y.regs Lp) (gs.filterMap fun h => relGL B.get (descSrcF C₁ C₂ B h))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc n n' C₁.d C₂.d B.length gs.length bS βr βs βh ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 210, 171 ≤ q.val → q.val ≤ 181 → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨A, hA⟩ : ∃ A, genAlloc n (C₁.d + C₂.d) B.length gs.length bS βs βh = A := ⟨_, rfl⟩
  have hal : alloc n n' C₁.d C₂.d B.length gs.length bS βr βs βh =
      prepAlloc n n' C₁.d C₂.d B.length bS βr + gs.length * A := by rw [← hA]; rfl
  unfold program
  wram_exec
  obtain ⟨y₀, hy₀, hF0, hF1, hm₀, h_one, h_ne, h_mg, h_kk, h_Ln, h_cd, h_cdv, h_rep, h_src, hLp1,
    hLp0, hLpL, hI₀⟩ := prep_exec hw x (gs := gs) hbeta hhalf hf hB hs1 hs2 hr hgs hcx hn' hSb hBb
      hrb (hfit.of_le (by rw [hal]; omega))
  refine WP.of_execWithin hy₀ ?_
  obtain ⟨F₀, hF₀⟩ : ∃ F, y₀.regs frontier = F := ⟨_, rfl⟩
  rw [hF₀] at hF0 hF1 h_cd h_cdv h_rep h_src hLp1 hLpL
  have h_beta : y₀.regs beta = radix w := by
    rw [hI₀ beta (by decide) (by decide) (by decide), hbeta]
  have h_half : y₀.regs half = w / 2 := by
    rw [hI₀ half (by decide) (by decide) (by decide), hhalf]
  have h_nn : y₀.regs nn = n := by rw [hI₀ nn (by decide) (by decide) (by decide), hn]
  have h_B : VecListAt w y₀.mem (y₀.regs pB) B.get F₀ := by
    rw [hI₀ pB (by decide) (by decide) (by decide)]
    exact Proj.vecListAt_mono (hB.mono_mem hm₀) hF0
  have h_gs : GLListAt w y₀.mem (y₀.regs pgs) gs F₀ := by
    rw [hI₀ pgs (by decide) (by decide) (by decide)]
    exact (hgs.mono_mem hm₀).mono hF0
  have hI : LoopInv y₀ gs (fun h => relGL B.get (descSrcF C₁ C₂ B h)) w F₀ A (y₀.regs kk) y₀ := by
    rw [h_kk]
    refine ⟨fun r _ _ => rfl, h_kk, fun a' _ => rfl, by omega, by omega, ?_, ?_⟩
    · rw [h_Ln]; rfl
    · rw [List.take_zero, List.filterMap_nil, hF₀]; exact hLpL
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := kk) (limit := mg) (N := gs.length)
    (body := genBody) (LoopInv y₀ gs (fun h => relGL B.get (descSrcF C₁ C₂ B h)) w F₀ A)
    (fun y hy => by
      rw [hy.1 mg (by decide) (by simp only [Changed]; decide)]; exact h_mg)
    (fun y hy hlt => by
      rw [← hA] at hy ⊢
      exact gen_step hw h_one h_beta h_half h_nn h_ne h_B h_gs h_src h_cd h_cdv hSb hBb hsb hhb
        (hfit.of_le (by rw [hal, ← hA]; omega)) y hy hlt)
    (by rw [h_kk]; exact Nat.zero_le _) hI
  rw [h_kk, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨g_regs, -, g_mem, hG0, hG1, -, g_Lp⟩ := hI₁
  rw [List.take_length] at g_Lp
  have hrep : y₁.regs rrep = y₀.regs rrep :=
    g_regs rrep (by decide) (by simp only [Changed]; decide)
  refine ⟨by unfold time; omega, ?_, g_Lp, by omega, by rw [hal]; omega,
    fun a ha => by rw [g_mem a (by omega), hm₀ a ha], fun q hq hq' hqf => ?_⟩
  · rw [hrep]
    exact Proj.vecListAt_mono (h_rep.mono_mem g_mem) hG0
  · have hnc : ¬Changed q := by
      simp only [Changed, not_or]
      refine ⟨hqf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact Fin.ne_of_val_ne (by simp; omega)
    rw [g_regs q hq hnc, hI₀ q hq hq' hqf]

/-- **The descent core on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 210 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {n n' : ℕ} {C₁ C₂ : CosetF n n'} {B : List (Vec n)}
    {r : Fin (C₁.d + C₂.d) → Vec (n' + n')} {gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)}
    {f bS βr βs βh : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hB : VecListAt w x.mem (x.regs (g pB)) B.get f)
    (hs1 : VecListAt w x.mem (x.regs (g ps1)) C₁.src f)
    (hs2 : VecListAt w x.mem (x.regs (g ps2)) C₂.src f)
    (hr : VecListAt w x.mem (x.regs (g pr)) r f) (hgs : GLListAt w x.mem (x.regs (g pgs)) gs f)
    (hcx : CosetAt w x.mem (x.regs (g pcx)) (extProd C₁ C₂) f) (hn : x.regs (g nn) = n)
    (hn' : x.regs (g nn') = n')
    (hSb : ∀ k l, (Fin.append C₁.src C₂.src k l).num.natAbs ≤ 2 ^ bS ∧
      (Fin.append C₁.src C₂.src k l).den ≤ 2 ^ bS)
    (hBb : ∀ j l, (B.get j l).num.natAbs ≤ 2 ^ bS ∧ (B.get j l).den ≤ 2 ^ bS)
    (hrb : ∀ k l, ratBits (r k l) ≤ βr)
    (hsb : ∀ k j, ratBits ((extProd C₁ C₂).src k j) ≤ βs)
    (hhb : ∀ h ∈ gs, ∀ k i, ratBits (h.1 k i : ℚ) ≤ βh)
    (hfit : Fits w (f + alloc n n' C₁.d C₂.d B.length gs.length bS βr βs βh)) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time n n' C₁.d C₂.d B.length gs.length bS βr βs βh) ∧
      VecListAt w y.mem (y.regs (g rrep))
        (fun j => glueApply C₁ C₂ (fun k => extAdd (r k)) (B.get j)) (y.regs (g frontier)) ∧
      GLListAt w y.mem (y.regs (g Lp)) (gs.filterMap fun h => relGL B.get (descSrcF C₁ C₂ B h))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc n n' C₁.d C₂.d B.length gs.length bS βr βs βh ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin 210, 171 ≤ q.val → q.val ≤ 181 → q ≠ frontier →
        y.regs (g q) = x.regs (g q)) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hB hs1 hs2 hr hgs hcx hn hn'
      hSb hBb hrb hsb hhb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end DescW

/-! ### `FrontW`: the inputs of the point filter for two pieces -/

namespace FrontW

/-! #### Registers -/

/-- Bank register `ExtGramW.pg`. -/
abbrev gPg : Fin 180 := 0
/-- Bank register `ExtGramW.zp`. -/
abbrev gZp : Fin 180 := 1
/-- Bank register `ExtGramW.frontier`. -/
abbrev gFrontier : Fin 180 := 2
/-- Bank register `ExtGramW.res`. -/
abbrev gRes : Fin 180 := 3
/-- Bank register `ExtListW.pv`. -/
abbrev lPv : Fin 180 := 16
/-- Bank register `ExtListW.zp`. -/
abbrev lZp : Fin 180 := 17
/-- Bank register `ExtListW.side`. -/
abbrev lSide : Fin 180 := 18
/-- Bank register `ExtListW.frontier`. -/
abbrev lFrontier : Fin 180 := 19
/-- Bank register `ExtListW.res`. -/
abbrev lRes : Fin 180 := 20
/-- Bank register `ProdW.pc1`. -/
abbrev pPc1 : Fin 180 := 33
/-- Bank register `ProdW.pc2`. -/
abbrev pPc2 : Fin 180 := 34
/-- Bank register `ProdW.frontier`. -/
abbrev pFrontier : Fin 180 := 35
/-- Bank register `ProdW.res`. -/
abbrev pRes : Fin 180 := 36
/-- Bank register `CrossW.pg`. -/
abbrev xPg : Fin 180 := 113
/-- Bank register `CrossW.p1`. -/
abbrev xP1 : Fin 180 := 114
/-- Bank register `CrossW.p2`. -/
abbrev xP2 : Fin 180 := 115
/-- Bank register `CrossW.beta`. -/
abbrev xBeta : Fin 180 := 116
/-- Bank register `CrossW.half`. -/
abbrev xHalf : Fin 180 := 117
/-- Bank register `CrossW.frontier`. -/
abbrev xFrontier : Fin 180 := 118
/-- Bank register `CrossW.res`. -/
abbrev xRes : Fin 180 := 119
/-- Bank register `RecordsW.pe1`. -/
abbrev rPe1 : Fin 180 := 40
/-- Bank register `RecordsW.pe2`. -/
abbrev rPe2 : Fin 180 := 41
/-- Bank register `RecordsW.pv`. -/
abbrev rPv : Fin 180 := 42
/-- Bank register `RecordsW.nl`. -/
abbrev rNl : Fin 180 := 43
/-- Bank register `RecordsW.vo`. -/
abbrev rVo : Fin 180 := 44
/-- Bank register `RecordsW.frontier`. -/
abbrev rFrontier : Fin 180 := 45
/-- Bank register `RecordsW.res`. -/
abbrev rRes : Fin 180 := 46
/-- Bank register `ArrayCopy.src`. -/
abbrev cSrc : Fin 180 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev cDst : Fin 180 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev cLen : Fin 180 := 2
/-- Input: `G` (`MatAt`). -/
abbrev pg : Fin 180 := 130
/-- Input: `G'` (`MatAt`). -/
abbrev pg' : Fin 180 := 131
/-- Input: `P₁` (`VecListAt`). -/
abbrev p1 : Fin 180 := 132
/-- Input: `P₂` (`VecListAt`). -/
abbrev p2 : Fin 180 := 133
/-- Input: `P₁'` (`VecListAt`). -/
abbrev p1' : Fin 180 := 134
/-- Input: `P₂'` (`VecListAt`). -/
abbrev p2' : Fin 180 := 135
/-- Input: the coset `C₁` (`CosetAt`). -/
abbrev pc1 : Fin 180 := 136
/-- Input: the coset `C₂` (`CosetAt`). -/
abbrev pc2 : Fin 180 := 137
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 180 := 138
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 180 := 139
/-- The frontier. -/
abbrev frontier : Fin 180 := 140
/-- Output: `extGram G`. -/
abbrev rG : Fin 180 := 141
/-- Output: `extGram G'`. -/
abbrev rG' : Fin 180 := 142
/-- Output: the external product `extProd C₁ C₂`. -/
abbrev rC : Fin 180 := 143
/-- Output: the source records. -/
abbrev rX : Fin 180 := 144
/-- Output: the target records. -/
abbrev rY : Fin 180 := 145
/-- The shared rational `0`. -/
abbrev zr : Fin 180 := 146
/-- `(x, 0)` for `x ∈ P₁`. -/
abbrev e1 : Fin 180 := 147
/-- `(0, y)` for `y ∈ P₂`. -/
abbrev e2 : Fin 180 := 148
/-- `(x', 0)` for `x' ∈ P₁'`. -/
abbrev e1' : Fin 180 := 149
/-- `(0, y')` for `y' ∈ P₂'`. -/
abbrev e2' : Fin 180 := 150
/-- The embedded basis of `C₁`. -/
abbrev es1 : Fin 180 := 151
/-- The embedded representative images of `C₁`. -/
abbrev er1 : Fin 180 := 152
/-- The embedded basis of `C₂`. -/
abbrev es2 : Fin 180 := 153
/-- The embedded representative images of `C₂`. -/
abbrev er2 : Fin 180 := 154
/-- The record of `C₁.extL`. -/
abbrev c1x : Fin 180 := 155
/-- The record of `C₂.extR`. -/
abbrev c2x : Fin 180 := 156
/-- The cross values of the source side. -/
abbrev A1 : Fin 180 := 157
/-- The cross values of the target side. -/
abbrev A2 : Fin 180 := 158
/-- The common value list. -/
abbrev V : Fin 180 := 159
/-- `|P₁| |P₂|`. -/
abbrev n1 : Fin 180 := 160
/-- `|P₁'| |P₂'|`. -/
abbrev n2 : Fin 180 := 161
/-- `|P₁| |P₂| + |P₁'| |P₂'|`. -/
abbrev nv : Fin 180 := 162
/-- Constant one. -/
abbrev one : Fin 180 := 163
/-- Constant two. -/
abbrev two : Fin 180 := 164
/-- Constant three. -/
abbrev three : Fin 180 := 165
/-- Constant zero. -/
abbrev zero : Fin 180 := 166
/-- Scratch. -/
abbrev t : Fin 180 := 167
/-- Scratch address. -/
abbrev a : Fin 180 := 168

/-- The bank of `ExtGramW`. -/
abbrev b24 : Fin 24 → Fin 180 := natBank (by norm_num)
/-- The bank of `ExtListW`. -/
abbrev b32 : Fin 32 → Fin 180 := natBank (by norm_num)
/-- The bank of `ProdW`. -/
abbrev b56 : Fin 56 → Fin 180 := natBank (by norm_num)
/-- The bank of `CrossW`. -/
abbrev b130 : Fin 130 → Fin 180 := natBank (by norm_num)
/-- The bank of `RecordsW`. -/
abbrev b64 : Fin 64 → Fin 180 := natBank (by norm_num)
/-- The bank of `ArrayCopy`. -/
abbrev b7 : Fin 7 → Fin 180 := natBank (by norm_num)

/-! #### Code -/

/-- The shared rational `0` (six cells at the frontier). -/
def zeroR : Code .standard 180 := ram[
  zr ← frontier; t ← zr + two; *zr ← t; a ← zr + one; t ← t + two; *a ← t;
  a ← a + one; *a ← zero; a ← a + one; *a ← zero; a ← a + one; *a ← one; a ← a + one; *a ← one;
  frontier ← a + one ]

/-- `diag(G, G)` for `G` at `rin` (`ExtGramW`), into `rout`. -/
def gramAt (rin rout : Fin 180) : Code .standard 180 := ram[
  gPg ← rin; gZp ← zr; gFrontier ← frontier; ⟪ExtGramW.program.rename b24⟫; rout ← gRes;
  frontier ← gFrontier ]

/-- The embedded list of the list at `rin` on the side in `rs` (`ExtListW`), into `rout`. -/
def extAt (rin rs rout : Fin 180) : Code .standard 180 := ram[
  lPv ← rin; lZp ← zr; lSide ← rs; lFrontier ← frontier; ⟪ExtListW.program.rename b32⟫;
  rout ← lRes; frontier ← lFrontier ]

/-- The records `[d, →src, →rep, →gens]` of the two embedded cosets. -/
def recs2 : Code .standard 180 := ram[
  c1x ← frontier; t ← *pc1; *c1x ← t; a ← c1x + one; *a ← es1; a ← a + one; *a ← er1;
  t ← pc1 + three; t ← *t; a ← a + one; *a ← t;
  c2x ← a + one; t ← *pc2; *c2x ← t; a ← c2x + one; *a ← es2; a ← a + one; *a ← er2;
  t ← pc2 + three; t ← *t; a ← a + one; *a ← t; frontier ← a + one ]

/-- The external product of the records at `c1x`, `c2x` (`ProdW`), into `rC`. -/
def prodC : Code .standard 180 := ram[
  pPc1 ← c1x; pPc2 ← c2x; pFrontier ← frontier; ⟪ProdW.program.rename b56⟫; rC ← pRes;
  frontier ← pFrontier ]

/-- The cross values of the matrix at `rg` and the lists at `rp1`, `rp2` (`CrossW`), into
`rout`. -/
def crossAt (rg rp1 rp2 rout : Fin 180) : Code .standard 180 := ram[
  xPg ← rg; xP1 ← rp1; xP2 ← rp2; xBeta ← beta; xHalf ← half; xFrontier ← frontier;
  ⟪CrossW.program.rename b130⟫; rout ← xRes; frontier ← xFrontier ]

/-- The common value list: the two arrays of cross values copied to the frontier. -/
def valsC : Code .standard 180 := ram[
  V ← frontier; cSrc ← A1; cDst ← V; cLen ← n1; ⟪ArrayCopy.program.rename b7⟫;
  cSrc ← A2; t ← V + n1; cDst ← t; cLen ← n2; ⟪ArrayCopy.program.rename b7⟫;
  frontier ← t + n2 ]

/-- The records of the lists at `re1`, `re2` with the value offset in `rvo` (`RecordsW`), into
`rout`. -/
def recsAt (re1 re2 rvo rout : Fin 180) : Code .standard 180 := ram[
  rPe1 ← re1; rPe2 ← re2; rPv ← V; rNl ← nv; rVo ← rvo; rFrontier ← frontier;
  ⟪RecordsW.program.rename b64⟫; rout ← rRes; frontier ← rFrontier ]

end FrontW

namespace FrontW

/-! #### Calls -/

/-- **The shared rational `0`.** -/
theorem zeroR_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 180) {F : ℕ} (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (htwo : y.regs two = 2) (hzero : y.regs zero = 0)
    (hfit : Fits w (F + 6)) :
    ∃ z, ExecWithin w zeroR y z 16 ∧ z.regs zr = F ∧ RatAt w z.mem F 0 (F + 6) ∧
      z.regs frontier = F + 6 ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ zr → r ≠ frontier → r ≠ t → r ≠ a →
        z.regs r = y.regs r := by
  have f₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (F + 2) := hfit.of_le (by omega)
  have f₃ : Fits w (F + 2 + 2) := hfit.of_le (by omega)
  have f₄ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₇ : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₈ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold zeroR
  wram_exec [hF, htwo, hone, hzero]
  refine ⟨by wram_simp, ?_, by wram_simp, fun a' ha => by wram_simp,
    fun r hr h₁ h₂ h₃ h₄ => by wram_simp⟩
  wram_simp
  refine (ratAbove_zero hw (Z := F) ?_ ?_ ?_ ?_ ?_ ?_ le_rfl).2.2.2 <;>
    (simp only [Function.update_apply]; split_ifs <;> omega)

/-- **The external metric of the matrix at `rin`.** -/
theorem gramAt_exec {w : ℕ} (y : Data 180) {rin rout : Fin 180} (h₃ : 130 ≤ rout.val)
    (h₄ : rout ≠ frontier) {n F : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hF : y.regs frontier = F)
    (hG : MatAt w y.mem (y.regs rin) G F) (hz : RatAt w y.mem (y.regs zr) 0 F)
    (hfit : Fits w (F + ExtGramW.alloc n)) :
    ∃ z, ExecWithin w (gramAt rin rout) y z (ExtGramW.time n + 5) ∧ z.regs rout = F ∧
      MatAt w z.mem F (extGram G) (z.regs frontier) ∧ z.regs frontier = F + ExtGramW.alloc n ∧
      (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ rout → r ≠ frontier → z.regs r = y.regs r := by
  have q₂ : gFrontier ≠ rout := Fin.ne_of_val_ne (by simp; omega)
  unfold gramAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 180, 130 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ gPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ gZp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ gFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ExtGramW.exec (x₁.comap b24) (G := G) (f := F)
      (by show x₁.regs gFrontier = F; subst hx₁; wram_simp [hF])
      (by show MatAt w x₁.mem (x₁.regs gPg) G F
          rw [em₁, show x₁.regs gPg = y.regs rin by subst hx₁; wram_simp]; exact hG)
      (by show RatAt w x₁.mem (x₁.regs gZp) 0 F
          rw [em₁, show x₁.regs gZp = y.regs zr by subst hx₁; wram_simp]; exact hz) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs gRes = F := hres₁
  have hfr₁' : y₁.regs gFrontier = F + ExtGramW.alloc n := hfr₁
  have k₁ : ∀ r : Fin 180, 130 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a' ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁
  · wram_simp; rw [hmem₁ a' ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The embedded list of the list at `rin`.** -/
theorem extAt_exec {w : ℕ} (y : Data 180) {rin rs rout : Fin 180} (h₂ : 130 ≤ rs.val)
    (h₃ : 130 ≤ rout.val) (h₄ : rout ≠ frontier) {d n F : ℕ} {Vv : Fin d → Vec n} {b : Bool}
    (hF : y.regs frontier = F) (hV : VecListAt w y.mem (y.regs rin) Vv F)
    (hz : RatAt w y.mem (y.regs zr) 0 F) (hs : y.regs rs = cond b 1 0) (hn2 : n + n ≤ F)
    (hfit : Fits w (F + ExtListW.alloc d n)) :
    ∃ z, ExecWithin w (extAt rin rs rout) y z (ExtListW.time d n + 6) ∧ z.regs rout = F ∧
      VecListAt w z.mem F (fun k => extSide b (Vv k)) (z.regs frontier) ∧
      z.regs frontier = F + ExtListW.alloc d n ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ rout → r ≠ frontier → z.regs r = y.regs r := by
  have q₁ : rs ≠ lPv := Fin.ne_of_val_ne (by simp; omega)
  have q₁' : rs ≠ lZp := Fin.ne_of_val_ne (by simp; omega)
  have q₂ : lFrontier ≠ rout := Fin.ne_of_val_ne (by simp; omega)
  unfold extAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 180, 130 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ lPv := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ lZp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ lSide := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ lFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ExtListW.exec (x₁.comap b32) (V := Vv) (f := F) (b := b)
      (by show x₁.regs lFrontier = F; subst hx₁; wram_simp [hF])
      (by show VecListAt w x₁.mem (x₁.regs lPv) Vv F
          rw [em₁, show x₁.regs lPv = y.regs rin by subst hx₁; wram_simp]; exact hV)
      (by show RatAt w x₁.mem (x₁.regs lZp) 0 F
          rw [em₁, show x₁.regs lZp = y.regs zr by subst hx₁; wram_simp]; exact hz)
      (by show x₁.regs lSide = cond b 1 0; subst hx₁; wram_simp [hs]) hn2 hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs lRes = F := hres₁
  have hfr₁' : y₁.regs lFrontier = F + ExtListW.alloc d n := hfr₁
  have k₁ : ∀ r : Fin 180, 130 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a' ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁
  · wram_simp; rw [hmem₁ a' ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The records of the two embedded cosets.** -/
theorem recs2_exec {w : ℕ} (y : Data 180) {n n' F : ℕ} {C₁ C₂ : CosetF n n'}
    {S₁ : Fin C₁.d → Vec (n + n)} {R₁ : Fin C₁.d → Vec (n' + n')}
    {S₂ : Fin C₂.d → Vec (n + n)} {R₂ : Fin C₂.d → Vec (n' + n')} (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hthree : y.regs three = 3)
    (hC₁ : CosetAt w y.mem (y.regs pc1) C₁ F) (hC₂ : CosetAt w y.mem (y.regs pc2) C₂ F)
    (hS₁ : VecListAt w y.mem (y.regs es1) S₁ F) (hR₁ : VecListAt w y.mem (y.regs er1) R₁ F)
    (hS₂ : VecListAt w y.mem (y.regs es2) S₂ F) (hR₂ : VecListAt w y.mem (y.regs er2) R₂ F)
    (hfit : Fits w (F + 8)) :
    ∃ z, ExecWithin w recs2 y z 30 ∧ z.regs c1x = F ∧ z.regs c2x = F + 4 ∧
      CosetAt w z.mem F (⟨C₁.d, S₁, R₁, C₁.gens⟩ : CosetF (n + n) (n' + n')) (z.regs frontier) ∧
      CosetAt w z.mem (F + 4) (⟨C₂.d, S₂, R₂, C₂.gens⟩ : CosetF (n + n) (n' + n'))
        (z.regs frontier) ∧
      z.regs frontier = F + 8 ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ c1x → r ≠ c2x → r ≠ frontier → r ≠ t → r ≠ a →
        z.regs r = y.regs r := by
  obtain ⟨hp4, hd, -, -, hg⟩ := hC₁
  obtain ⟨hp4', hd', -, -, hg'⟩ := hC₂
  have f₁ : Fits w (y.regs pc1 + 3) := hfit.of_le (by omega)
  have f₂ : Fits w (y.regs pc2 + 3) := hfit.of_le (by omega)
  have fs : ∀ k ≤ 8, Fits w (F + k) := fun k hk => hfit.of_le (by omega)
  have f₃ := fs 1 (by omega)
  have f₄ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₇ : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₈ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₉ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₁₀ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have r₁ : y.mem (y.regs pc1) = C₁.d := hd
  have r₂ : y.mem (y.regs pc2) = C₂.d := hd'
  unfold recs2
  wram_exec [hF, hone, hthree, r₁, r₂]
  have hlow : ∀ a' < F, ∀ {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : ℕ},
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update y.mem F v₀) (F + 1) v₁) (F + 1 + 1) v₂)
        (F + 1 + 1 + 1) v₃) (F + 1 + 1 + 1 + 1) v₄) (F + 1 + 1 + 1 + 1 + 1) v₅)
        (F + 1 + 1 + 1 + 1 + 1 + 1) v₆) (F + 1 + 1 + 1 + 1 + 1 + 1 + 1) v₇ a' = y.mem a' := by
    intro a' ha v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇
    simp only [Function.update_of_ne (show a' ≠ F + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega),
      Function.update_of_ne (show a' ≠ F + 1 + 1 + 1 + 1 + 1 + 1 by omega),
      Function.update_of_ne (show a' ≠ F + 1 + 1 + 1 + 1 + 1 by omega),
      Function.update_of_ne (show a' ≠ F + 1 + 1 + 1 + 1 by omega),
      Function.update_of_ne (show a' ≠ F + 1 + 1 + 1 by omega),
      Function.update_of_ne (show a' ≠ F + 1 + 1 by omega),
      Function.update_of_ne (show a' ≠ F + 1 by omega), Function.update_of_ne (show a' ≠ F by omega)]
  refine ⟨by wram_simp, by wram_simp, ?_, ?_, by wram_simp, fun a' ha => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ => by wram_simp⟩
  · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_, ?_⟩
    · wram_simp
      exact Proj.vecListAt_mono (hS₁.mono_mem fun a' ha => hlow a' ha) (by omega)
    · wram_simp
      exact Proj.vecListAt_mono (hR₁.mono_mem fun a' ha => hlow a' ha) (by omega)
    · wram_simp
      exact (hg.mono_mem fun a' ha => hlow a' ha).mono (by omega)
  · refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_, ?_⟩
    · wram_simp
      exact Proj.vecListAt_mono (hS₂.mono_mem fun a' ha => hlow a' ha) (by omega)
    · wram_simp
      exact Proj.vecListAt_mono (hR₂.mono_mem fun a' ha => hlow a' ha) (by omega)
    · wram_simp
      exact (hg'.mono_mem fun a' ha => hlow a' ha).mono (by omega)
  · wram_simp


/-- **The external product.** -/
theorem prodC_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 180) {n n' F : ℕ} {C₁ C₂ : CosetF n n'}
    (hF : y.regs frontier = F) (hC₁ : CosetAt w y.mem (y.regs c1x) C₁ F)
    (hC₂ : CosetAt w y.mem (y.regs c2x) C₂ F)
    (hfit : Fits w (F + ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length))) :
    ∃ z, ExecWithin w prodC y z (ProdW.time C₁.d C₂.d C₁.gens.length C₂.gens.length + 5) ∧
      F ≤ z.regs rC ∧ CosetAt w z.mem (z.regs rC) (C₁.prod C₂) (z.regs frontier) ∧
      z.regs frontier = F + ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) ∧
      (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ rC → r ≠ frontier → z.regs r = y.regs r := by
  unfold prodC
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 180, 130 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ pPc1 := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ pPc2 := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ pFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ProdW.exec hw (x₁.comap b56) (C₁ := C₁) (C₂ := C₂) (f := F)
      (by show x₁.regs pFrontier = F; subst hx₁; wram_simp [hF])
      (by show CosetAt w x₁.mem (x₁.regs pPc1) C₁ F
          rw [em₁, show x₁.regs pPc1 = y.regs c1x by subst hx₁; wram_simp]; exact hC₁)
      (by show CosetAt w x₁.mem (x₁.regs pPc2) C₂ F
          rw [em₁, show x₁.regs pPc2 = y.regs c2x by subst hx₁; wram_simp]; exact hC₂) hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ R, y₁.regs pRes = R := ⟨_, rfl⟩
  have hres₁' : F ≤ R := by rw [← hR]; exact hres₁
  have hfr₁' : y₁.regs pFrontier = F + ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) :=
    hfr₁
  have hV₁' : CosetAt w y₁.mem R (C₁.prod C₂) (y₁.regs pFrontier) := by rw [← hR]; exact hV₁
  have k₁ : ∀ r : Fin 180, 130 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hR, hfr₁']
  refine ⟨by wram_simp; omega, ?_, by wram_simp, fun a' ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁'
  · wram_simp; rw [hmem₁ a' ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The cross values of the matrix at `rg` and the lists at `rp1`, `rp2`.** -/
theorem crossAt_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 180) {rg rp1 rp2 rout : Fin 180}
    (h₁ : 130 ≤ rp1.val) (h₂ : 130 ≤ rp2.val) (h₃ : 130 ≤ rout.val) (h₄ : rout ≠ frontier)
    (_h₅ : 130 ≤ rg.val) {n F β : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {P₁ P₂ : List (Vec n)}
    (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hG : MatAt w y.mem (y.regs rg) G F) (hP₁ : VecListAt w y.mem (y.regs rp1) P₁.get F)
    (hP₂ : VecListAt w y.mem (y.regs rp2) P₂.get F)
    (hβG : ∀ i j, ratBits (G i j) ≤ β) (hβ₁ : ∀ v ∈ P₁, ∀ i, ratBits (v i) ≤ β)
    (hβ₂ : ∀ v ∈ P₂, ∀ i, ratBits (v i) ≤ β)
    (hfit : Fits w (F + CrossW.alloc n (P₁.length * P₂.length) β)) :
    ∃ z, ExecWithin w (crossAt rg rp1 rp2 rout) y z
        (CrossW.time n (P₁.length * P₂.length) β + 8) ∧ z.regs rout = F ∧
      (∀ t' < P₁.length * P₂.length, RatAbove w z.mem (z.mem (F + t'))
        ((crossValues G P₁ P₂).getD t' 0) (F + P₁.length * P₂.length) (z.regs frontier)) ∧
      F + P₁.length * P₂.length ≤ z.regs frontier ∧
      z.regs frontier ≤ F + CrossW.alloc n (P₁.length * P₂.length) β ∧
      (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ rout → r ≠ frontier → z.regs r = y.regs r := by
  have q₁ : rp1 ≠ xPg := Fin.ne_of_val_ne (by simp; omega)
  have q₂ : rp2 ≠ xPg := Fin.ne_of_val_ne (by simp; omega)
  have q₃ : rp2 ≠ xP1 := Fin.ne_of_val_ne (by simp; omega)
  have q₄ : xFrontier ≠ rout := Fin.ne_of_val_ne (by simp; omega)
  unfold crossAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 180, 130 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ xPg := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ xP1 := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ xP2 := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ xBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ xHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ xFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (CrossW.exec hw (x₁.comap b130) (G := G) (P₁ := P₁) (P₂ := P₂) (f := F) (β := β)
      (by show x₁.regs xBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs xHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs xFrontier = F; subst hx₁; wram_simp [hF])
      (by show MatAt w x₁.mem (x₁.regs xPg) G F
          rw [em₁, show x₁.regs xPg = y.regs rg by subst hx₁; wram_simp]; exact hG)
      (by show VecListAt w x₁.mem (x₁.regs xP1) P₁.get F
          rw [em₁, show x₁.regs xP1 = y.regs rp1 by subst hx₁; wram_simp]; exact hP₁)
      (by show VecListAt w x₁.mem (x₁.regs xP2) P₂.get F
          rw [em₁, show x₁.regs xP2 = y.regs rp2 by subst hx₁; wram_simp]; exact hP₂)
      hβG hβ₁ hβ₂ hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs xRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs xFrontier = F' := ⟨_, rfl⟩
  have hV₁' : ∀ t' < P₁.length * P₂.length, RatAbove w y₁.mem (y₁.mem (F + t'))
      ((crossValues G P₁ P₂).getD t' 0) (F + P₁.length * P₂.length) F₁ := by
    rw [← hF₁]; exact hV₁
  have hlo₁' : F + P₁.length * P₂.length ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + CrossW.alloc n (P₁.length * P₂.length) β := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ r : Fin 180, 130 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, fun t' ht' => by wram_simp; exact hV₁' t' ht', by wram_simp; omega,
    by wram_simp; omega, fun a' ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [hmem₁ a' ha, em₁]
  · wram_simp; exact k₁ r hr

/-- **The common value list.** -/
theorem valsC_exec {w : ℕ} (y : Data 180) {F P₁ P₂ N₁ N₂ : ℕ} (hF : y.regs frontier = F)
    (hA1 : y.regs A1 = P₁) (hA2 : y.regs A2 = P₂) (hn1 : y.regs n1 = N₁) (hn2 : y.regs n2 = N₂)
    (hP₁ : P₁ + N₁ ≤ F) (hP₂ : P₂ + N₂ ≤ F) (hfit : Fits w (F + N₁ + N₂ + 1)) :
    ∃ z, ExecWithin w valsC y z (7 * (N₁ + N₂) + 20) ∧ z.regs V = F ∧
      (∀ t' < N₁, z.mem (F + t') = y.mem (P₁ + t')) ∧
      (∀ t' < N₂, z.mem (F + N₁ + t') = y.mem (P₂ + t')) ∧
      z.regs frontier = F + N₁ + N₂ ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ V → r ≠ t → r ≠ frontier → z.regs r = y.regs r := by
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold valsC
  wram_exec [hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 180, 130 ≤ r.val → r ≠ V → x₁.regs r = y.regs r := by
    intro r hr hV
    have n₁ : r ≠ cSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cDst := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ cLen := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (arrayCopy_exec_vals (x₁.comap b7) h1
      (show x₁.regs cSrc = P₁ by subst hx₁; wram_simp [hA1])
      (show x₁.regs cDst = F by subst hx₁; wram_simp)
      (show x₁.regs cLen = N₁ by subst hx₁; wram_simp [hn1])
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₁ ⟨hm₁, hout₁⟩
  have k₁ : ∀ r : Fin 180, 130 ≤ r.val → r ≠ V → y₁.regs r = y.regs r :=
    fun r hr hV => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr hV]
  have y₁V : y₁.regs V = F := by rw [hout₁ V (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  have y₁A2 : y₁.regs A2 = P₂ := by rw [k₁ A2 (by decide) (by decide), hA2]
  have y₁n1 : y₁.regs n1 = N₁ := by rw [k₁ n1 (by decide) (by decide), hn1]
  have y₁n2 : y₁.regs n2 = N₂ := by rw [k₁ n2 (by decide) (by decide), hn2]
  have hfN : Fits w (F + N₁) := hfit.of_le (by omega)
  wram_exec [y₁V, y₁A2, y₁n1, y₁n2]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin 180, 130 ≤ r.val → r ≠ t → x₂.regs r = y₁.regs r := by
    intro r hr ht
    have n₁ : r ≠ cSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ cDst := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ cLen := Fin.ne_of_val_ne (by simp; omega)
    subst hx₂; wram_simp
  wram_call (arrayCopy_exec_vals (x₂.comap b7) h1
      (show x₂.regs cSrc = P₂ by subst hx₂; wram_simp)
      (show x₂.regs cDst = F + N₁ by subst hx₂; wram_simp)
      (show x₂.regs cLen = N₂ by subst hx₂; wram_simp)
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega))
    renamed (natBank_injective _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ r : Fin 180, 130 ≤ r.val → r ≠ t → y₂.regs r = y₁.regs r :=
    fun r hr ht => by rw [hout₂ r (natBank_ne _ (by omega)), g₂ r hr ht]
  have y₂t : y₂.regs t = F + N₁ := by rw [hout₂ t (natBank_ne _ (by decide))]; subst hx₂; wram_simp
  have y₂n2 : y₂.regs n2 = N₂ := by rw [k₂ n2 (by decide) (by decide), y₁n2]
  have M : ∀ a', y₂.mem a' = ArrayCopy.copyPrefix (ArrayCopy.copyPrefix y.mem P₁ F N₁) P₂
      (F + N₁) N₂ a' := fun a' => by rw [hm₂, em₂, hm₁, em₁]
  have hfe : Fits w (F + N₁ + N₂) := hfit.of_le (by omega)
  wram_exec [y₂t, y₂n2]
  refine ⟨?_, fun t' ht' => ?_, fun t' ht' => ?_, by wram_simp,
    fun a' ha => ?_, fun r hr h₁ h₂ h₃ => ?_⟩
  · wram_simp; rw [k₂ V (by decide) (by decide), y₁V]
  · wram_simp
    rw [M, ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_read ht']
  · wram_simp
    rw [M, ArrayCopy.copyPrefix_read ht', ArrayCopy.copyPrefix_outside (by omega)]
  · wram_simp
    rw [M, ArrayCopy.copyPrefix_outside (by omega), ArrayCopy.copyPrefix_outside (by omega)]
  · wram_simp; rw [k₂ r hr h₂, k₁ r hr h₁]

/-- **The records of the lists at `re1`, `re2`.** -/
theorem recsAt_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 180) {re1 re2 rvo rout : Fin 180}
    (_h₁ : 130 ≤ re1.val) (h₂ : 130 ≤ re2.val) (h₃ : 130 ≤ rvo.val) (h₄ : 130 ≤ rout.val)
    (h₅ : rout ≠ frontier) {k d₁ d₂ : ℕ} {E₁ : Fin d₁ → Vec k} {E₂ : Fin d₂ → Vec k}
    {vals : List ℚ} {o F β : ℕ} (hF : y.regs frontier = F)
    (hE₁ : VecListAt w y.mem (y.regs re1) E₁ F) (hE₂ : VecListAt w y.mem (y.regs re2) E₂ F)
    (hnl : y.regs nv = vals.length) (hpv : y.regs V + vals.length ≤ F)
    (hv : ∀ t' < vals.length, RatAt w y.mem (y.mem (y.regs V + t')) (vals.getD t' 0) F)
    (hvo : y.regs rvo = o) (ho : o + d₁ * d₂ ≤ vals.length) (hvb : ∀ v ∈ vals, ratBits v ≤ β)
    (hfit : Fits w (F + RecordsW.alloc (d₁ * d₂))) :
    ∃ z, ExecWithin w (recsAt re1 re2 rvo rout) y z (RecordsW.time (d₁ * d₂) vals.length β + 8) ∧
      z.regs rout = F ∧
      ShellCoW.RecordListAt w z.mem F (List.ofFn (recF E₁ E₂ vals o)) (z.regs frontier) ∧
      z.regs frontier = F + RecordsW.alloc (d₁ * d₂) ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ r : Fin 180, 130 ≤ r.val → r ≠ rout → r ≠ frontier → z.regs r = y.regs r := by
  have q₁ : re2 ≠ rPe1 := Fin.ne_of_val_ne (by simp; omega)
  have q₂ : rvo ≠ rPe1 := Fin.ne_of_val_ne (by simp; omega)
  have q₃ : rvo ≠ rPe2 := Fin.ne_of_val_ne (by simp; omega)
  have q₄ : rvo ≠ rPv := Fin.ne_of_val_ne (by simp; omega)
  have q₅ : rvo ≠ rNl := Fin.ne_of_val_ne (by simp; omega)
  have q₆ : rFrontier ≠ rout := Fin.ne_of_val_ne (by simp; omega)
  unfold recsAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 180, 130 ≤ r.val → x₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ rPe1 := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ rPe2 := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ rPv := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ rNl := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ rVo := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ rFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  have eV : x₁.regs rPv = y.regs V := by subst hx₁; wram_simp
  wram_call (RecordsW.exec hw (x₁.comap b64) (E₁ := E₁) (E₂ := E₂) (vals := vals) (o := o)
      (f := F) (β := β)
      (by show x₁.regs rFrontier = F; subst hx₁; wram_simp [hF])
      (by show VecListAt w x₁.mem (x₁.regs rPe1) E₁ F
          rw [em₁, show x₁.regs rPe1 = y.regs re1 by subst hx₁; wram_simp]; exact hE₁)
      (by show VecListAt w x₁.mem (x₁.regs rPe2) E₂ F
          rw [em₁, show x₁.regs rPe2 = y.regs re2 by subst hx₁; wram_simp]; exact hE₂)
      (by show x₁.regs rNl = vals.length; subst hx₁; wram_simp [hnl])
      (by show x₁.regs rPv + vals.length ≤ F; rw [eV]; exact hpv)
      (fun t' ht' => by
        show RatAt w x₁.mem (x₁.mem (x₁.regs rPv + t')) _ F
        rw [eV, em₁]; exact hv t' ht')
      (by show x₁.regs rVo = o; subst hx₁; wram_simp [hvo]) ho hvb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  have hfr₁' : y₁.regs rFrontier = F + RecordsW.alloc (d₁ * d₂) := hfr₁
  have k₁ : ∀ r : Fin 180, 130 ≤ r.val → y₁.regs r = y.regs r :=
    fun r hr => by rw [hout₁ r (natBank_ne _ (by omega)), g₁ r hr]
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp, ?_, by wram_simp, fun a' ha => ?_, fun r hr hr₁ hr₂ => ?_⟩
  · wram_simp; rw [← hfr₁']; exact hV₁
  · wram_simp; rw [hmem₁ a' ha, em₁]
  · wram_simp; exact k₁ r hr


/-- `n + n ≤ n² + 1`. -/
theorem add_self_le_sq_succ (n : ℕ) : n + n ≤ n * n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · nlinarith



/-- The constants, the shared `0`, the external metrics and the embedded point lists. -/
def frontA1 : Code .standard 180 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  ⟪zeroR⟫; ⟪gramAt pg rG⟫; ⟪gramAt pg' rG'⟫;
  ⟪extAt p1 zero e1⟫; ⟪extAt p2 one e2⟫; ⟪extAt p1' zero e1'⟫; ⟪extAt p2' one e2'⟫ ]

/-- The embedded bases and representative images of the cosets, their records and product. -/
def frontA2 : Code .standard 180 := ram[
  t ← pc1 + one; t ← *t; ⟪extAt t zero es1⟫; t ← pc1 + two; t ← *t; ⟪extAt t zero er1⟫;
  t ← pc2 + one; t ← *t; ⟪extAt t one es2⟫; t ← pc2 + two; t ← *t; ⟪extAt t one er2⟫;
  ⟪recs2⟫; ⟪prodC⟫ ]

set_option maxHeartbeats 8000000 in
/-- **Phase A, first part.** -/
theorem frontA1_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 180) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)}
    {P₁' P₂' : List (Vec n')} {f : ℕ} (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hG' : MatAt w x.mem (x.regs pg') G' f)
    (h₁ : VecListAt w x.mem (x.regs p1) P₁.get f) (h₂ : VecListAt w x.mem (x.regs p2) P₂.get f)
    (h₁' : VecListAt w x.mem (x.regs p1') P₁'.get f)
    (h₂' : VecListAt w x.mem (x.regs p2') P₂'.get f)
    (hfit : Fits w (f + (6 + ExtGramW.alloc n + ExtGramW.alloc n' + ExtListW.alloc P₁.length n +
      ExtListW.alloc P₂.length n + ExtListW.alloc P₁'.length n' + ExtListW.alloc P₂'.length n'))) :
    ∃ y, ExecWithin w frontA1 x y (ExtGramW.time n + ExtGramW.time n' + ExtListW.time P₁.length n +
        ExtListW.time P₂.length n + ExtListW.time P₁'.length n' + ExtListW.time P₂'.length n' +
        60) ∧
      y.regs frontier = f + (6 + ExtGramW.alloc n + ExtGramW.alloc n' +
        ExtListW.alloc P₁.length n + ExtListW.alloc P₂.length n + ExtListW.alloc P₁'.length n' +
        ExtListW.alloc P₂'.length n') ∧ (∀ a' < f, y.mem a' = x.mem a') ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧ y.regs zr = f ∧
      RatAt w y.mem f 0 (y.regs frontier) ∧
      MatAt w y.mem (y.regs rG) (extGram G) (y.regs frontier) ∧
      MatAt w y.mem (y.regs rG') (extGram G') (y.regs frontier) ∧
      VecListAt w y.mem (y.regs e1) (fun k => extInl (P₁.get k)) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs e2) (fun k => extInr (P₂.get k)) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs e1') (fun k => extInl (P₁'.get k)) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs e2') (fun k => extInr (P₂'.get k)) (y.regs frontier) ∧
      ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → q ≠ frontier → y.regs q = x.regs q := by
  -- sizes
  have hGn : n + n ≤ f := by
    have := hG.1; have := add_self_le_sq_succ n; omega
  have hGn' : n' + n' ≤ f := by
    have := hG'.1; have := add_self_le_sq_succ n'; omega
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  unfold frontA1
  wram_exec
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have g₀ : ∀ q : Fin 180, 130 ≤ q.val → q ≠ one → q ≠ two → q ≠ three → q ≠ zero →
      x₀.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄; subst hx₀; wram_simp
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have x₀three : x₀.regs three = 3 := by subst hx₀; wram_simp
  have x₀zero : x₀.regs zero = 0 := by subst hx₀; wram_simp
  have I₀ : ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → x₀.regs q = x.regs q := fun q hq hq' =>
    g₀ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  -- 1. the shared `0`
  obtain ⟨y₁, hy₁, hzr₁, hZ₁, hfr₁, hm₁, hr₁⟩ := zeroR_exec hw x₀ (F := f)
    (by rw [I₀ frontier (by decide) (by decide), hf]) x₀one x₀two x₀zero (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  -- a frame for all later steps: inputs and constants
  have K₁ : ∀ q : Fin 180, (130 ≤ q.val ∧ q.val ≤ 140 ∧ q ≠ frontier) ∨ q = one ∨ q = two ∨
      q = three ∨ q = zero → y₁.regs q = x₀.regs q := by
    intro q hq
    have hq₁ : 130 ≤ q.val := by rcases hq with ⟨h, -⟩ | rfl | rfl | rfl | rfl <;> first | omega | decide
    refine hr₁ q hq₁ ?_ ?_ ?_ ?_ <;>
      (rcases hq with ⟨-, h, hf'⟩ | rfl | rfl | rfl | rfl <;>
        first | exact hf' | exact Fin.ne_of_val_ne (by simp; omega) | decide)
  have y₁one : y₁.regs one = 1 := by rw [K₁ one (by simp), x₀one]
  have y₁two : y₁.regs two = 2 := by rw [K₁ two (by simp), x₀two]
  have y₁three : y₁.regs three = 3 := by rw [K₁ three (by simp), x₀three]
  have y₁zero : y₁.regs zero = 0 := by rw [K₁ zero (by simp), x₀zero]
  have I₁ : ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → q ≠ frontier → y₁.regs q = x.regs q :=
    fun q hq hq' hqf => by rw [K₁ q (Or.inl ⟨hq, hq', hqf⟩), I₀ q hq hq']
  have m₁ : ∀ a' < f, y₁.mem a' = x.mem a' := fun a' ha => by rw [hm₁ a' ha, em₀]
  -- a generic frame step for the calls below
  have step : ∀ (yy zz : Data 180) (o : Fin 180), o.val ≤ 160 → 141 ≤ o.val → o ≠ zr →
      (∀ r : Fin 180, 130 ≤ r.val → r ≠ o → r ≠ frontier → zz.regs r = yy.regs r) →
      (∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → q ≠ frontier → yy.regs q = x.regs q) →
      yy.regs one = 1 → yy.regs two = 2 → yy.regs three = 3 → yy.regs zero = 0 →
      yy.regs zr = f →
      (∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → q ≠ frontier → zz.regs q = x.regs q) ∧
      zz.regs one = 1 ∧ zz.regs two = 2 ∧ zz.regs three = 3 ∧ zz.regs zero = 0 ∧
      zz.regs zr = f := by
    intro yy zz o ho ho' hoz hr hI h1' h2' h3' h0' hz
    refine ⟨fun q hq hq' hqf => by
      rw [hr q hq (Fin.ne_of_val_ne (by omega)) hqf, hI q hq hq' hqf], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr one (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h1']
    · rw [hr two (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h2']
    · rw [hr three (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h3']
    · rw [hr zero (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h0']
    · rw [hr zr (by decide) (Ne.symm hoz) (by decide), hz]
  have hZf : ∀ (m : ℕ → ℕ) (F : ℕ), (∀ a' < f + 6, m a' = y₁.mem a') → f + 6 ≤ F →
      RatAt w m f 0 F := fun m F hm hF => (hZ₁.mono_mem hm).mono hF
  -- 2. `diag(G, G)`
  wram_exec
  obtain ⟨y₂, hy₂, hrG₂, hMG₂, hfr₂, hm₂, hr₂⟩ := gramAt_exec y₁ (rin := pg) (rout := rG)
    (by decide) (by decide) (G := G) (F := f + 6) hfr₁
    (by rw [I₁ pg (by decide) (by decide) (by decide)]
        exact RatVec.matAt_mono (hG.mono_mem m₁) (by omega))
    (by rw [hzr₁]; exact hZf _ _ (fun _ _ => rfl) le_rfl) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨I₂, c1₂, c2₂, c3₂, c0₂, z₂⟩ := step y₁ y₂ rG (by decide) (by decide) (by decide) hr₂ I₁
    y₁one y₁two y₁three y₁zero hzr₁
  -- 3. `diag(G', G')`
  wram_exec
  obtain ⟨y₃, hy₃, hrG₃, hMG₃, hfr₃, hm₃, hr₃⟩ := gramAt_exec y₂ (rin := pg') (rout := rG')
    (by decide) (by decide) (G := G') (F := f + 6 + ExtGramW.alloc n) hfr₂
    (by rw [I₂ pg' (by decide) (by decide) (by decide)]
        exact RatVec.matAt_mono (hG'.mono_mem fun a' ha => by
          rw [hm₂ a' (by omega), m₁ a' ha]) (by omega))
    (by rw [z₂]; exact hZf _ _ (fun a' ha => hm₂ a' ha) (by omega)) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  obtain ⟨I₃, c1₃, c2₃, c3₃, c0₃, z₃⟩ := step y₂ y₃ rG' (by decide) (by decide) (by decide) hr₃ I₂
    c1₂ c2₂ c3₂ c0₂ z₂
  have mx₂ : ∀ a' < f, y₂.mem a' = x.mem a' := fun a' ha => by rw [hm₂ a' (by omega), m₁ a' ha]
  have mz₂ : ∀ a' < f + 6, y₂.mem a' = y₁.mem a' := fun a' ha => hm₂ a' ha
  have mx₃ : ∀ a' < f, y₃.mem a' = x.mem a' := fun a' ha => by rw [hm₃ a' (by omega), mx₂ a' ha]
  have mz₃ : ∀ a' < f + 6, y₃.mem a' = y₁.mem a' := fun a' ha => by
    rw [hm₃ a' (by omega), mz₂ a' ha]
  -- 4. `(x, 0)` for `x ∈ P₁`
  obtain ⟨F₃, hF₃⟩ : ∃ F, f + 6 + ExtGramW.alloc n + ExtGramW.alloc n' = F := ⟨_, rfl⟩
  rw [hF₃] at hfr₃
  wram_exec
  obtain ⟨y₄, hy₄, he₄, hE₄, hfr₄, hm₄, hr₄⟩ := extAt_exec y₃ (rin := p1) (rs := zero) (rout := e1)
    (by decide) (by decide) (by decide) (Vv := P₁.get) (b := false) (F := F₃) hfr₃
    (by rw [I₃ p1 (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₁.mono_mem mx₃) (by omega))
    (by rw [z₃]; exact hZf _ _ mz₃ (by omega)) (by rw [c0₃]; rfl) (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨I₄, c1₄, c2₄, c3₄, c0₄, z₄⟩ := step y₃ y₄ e1 (by decide) (by decide) (by decide) hr₄ I₃
    c1₃ c2₃ c3₃ c0₃ z₃
  have mx₄ : ∀ a' < f, y₄.mem a' = x.mem a' := fun a' ha => by rw [hm₄ a' (by omega), mx₃ a' ha]
  have mz₄ : ∀ a' < f + 6, y₄.mem a' = y₁.mem a' := fun a' ha => by
    rw [hm₄ a' (by omega), mz₃ a' ha]
  -- 5. `(0, y)` for `y ∈ P₂`
  obtain ⟨F₄, hF₄⟩ : ∃ F, F₃ + ExtListW.alloc P₁.length n = F := ⟨_, rfl⟩
  rw [hF₄] at hfr₄
  wram_exec
  obtain ⟨y₅, hy₅, he₅, hE₅, hfr₅, hm₅, hr₅⟩ := extAt_exec y₄ (rin := p2) (rs := one) (rout := e2)
    (by decide) (by decide) (by decide) (Vv := P₂.get) (b := true) (F := F₄) hfr₄
    (by rw [I₄ p2 (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₂.mono_mem mx₄) (by omega))
    (by rw [z₄]; exact hZf _ _ mz₄ (by omega)) (by rw [c1₄]; rfl) (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨I₅, c1₅, c2₅, c3₅, c0₅, z₅⟩ := step y₄ y₅ e2 (by decide) (by decide) (by decide) hr₅ I₄
    c1₄ c2₄ c3₄ c0₄ z₄
  have mx₅ : ∀ a' < f, y₅.mem a' = x.mem a' := fun a' ha => by rw [hm₅ a' (by omega), mx₄ a' ha]
  have mz₅ : ∀ a' < f + 6, y₅.mem a' = y₁.mem a' := fun a' ha => by
    rw [hm₅ a' (by omega), mz₄ a' ha]
  -- 6. `(x', 0)` for `x' ∈ P₁'`
  obtain ⟨F₅, hF₅⟩ : ∃ F, F₄ + ExtListW.alloc P₂.length n = F := ⟨_, rfl⟩
  rw [hF₅] at hfr₅
  wram_exec
  obtain ⟨y₆, hy₆, he₆, hE₆, hfr₆, hm₆, hr₆⟩ := extAt_exec y₅ (rin := p1') (rs := zero)
    (rout := e1') (by decide) (by decide) (by decide) (Vv := P₁'.get) (b := false) (F := F₅) hfr₅
    (by rw [I₅ p1' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₁'.mono_mem mx₅) (by omega))
    (by rw [z₅]; exact hZf _ _ mz₅ (by omega)) (by rw [c0₅]; rfl) (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  obtain ⟨I₆, c1₆, c2₆, c3₆, c0₆, z₆⟩ := step y₅ y₆ e1' (by decide) (by decide) (by decide) hr₆
    I₅ c1₅ c2₅ c3₅ c0₅ z₅
  have mx₆ : ∀ a' < f, y₆.mem a' = x.mem a' := fun a' ha => by rw [hm₆ a' (by omega), mx₅ a' ha]
  have mz₆ : ∀ a' < f + 6, y₆.mem a' = y₁.mem a' := fun a' ha => by
    rw [hm₆ a' (by omega), mz₅ a' ha]
  -- 7. `(0, y')` for `y' ∈ P₂'`
  obtain ⟨F₆, hF₆⟩ : ∃ F, F₅ + ExtListW.alloc P₁'.length n' = F := ⟨_, rfl⟩
  rw [hF₆] at hfr₆
  obtain ⟨y₇, hy₇, he₇, hE₇, hfr₇, hm₇, hr₇⟩ := extAt_exec y₆ (rin := p2') (rs := one)
    (rout := e2') (by decide) (by decide) (by decide) (Vv := P₂'.get) (b := true) (F := F₆) hfr₆
    (by rw [I₆ p2' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₂'.mono_mem mx₆) (by omega))
    (by rw [z₆]; exact hZf _ _ mz₆ (by omega)) (by rw [c1₆]; rfl) (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₇ ?_
  obtain ⟨I₇, c1₇, c2₇, c3₇, c0₇, z₇⟩ := step y₆ y₇ e2' (by decide) (by decide) (by decide) hr₇
    I₆ c1₆ c2₆ c3₆ c0₆ z₆
  have mx₇ : ∀ a' < f, y₇.mem a' = x.mem a' := fun a' ha => by rw [hm₇ a' (by omega), mx₆ a' ha]
  have mz₇ : ∀ a' < f + 6, y₇.mem a' = y₁.mem a' := fun a' ha => by
    rw [hm₇ a' (by omega), mz₆ a' ha]
  obtain ⟨F₇, hF₇⟩ : ∃ F, F₆ + ExtListW.alloc P₂'.length n' = F := ⟨_, rfl⟩
  rw [hF₇] at hfr₇
  -- the final state of part 1
  have ag₆ : ∀ a' < F₆, y₇.mem a' = y₆.mem a' := hm₇
  have ag₅ : ∀ a' < F₅, y₇.mem a' = y₅.mem a' := fun a' ha => by rw [ag₆ a' (by omega), hm₆ a' ha]
  have ag₄ : ∀ a' < F₄, y₇.mem a' = y₄.mem a' := fun a' ha => by rw [ag₅ a' (by omega), hm₅ a' ha]
  have ag₃ : ∀ a' < F₃, y₇.mem a' = y₃.mem a' := fun a' ha => by rw [ag₄ a' (by omega), hm₄ a' ha]
  have ag₂ : ∀ a' < f + 6 + ExtGramW.alloc n, y₇.mem a' = y₂.mem a' := fun a' ha => by
    rw [ag₃ a' (by omega), hm₃ a' ha]
  have vG : y₇.regs rG = f + 6 := by
    rw [hr₇ rG (by decide) (by decide) (by decide), hr₆ rG (by decide) (by decide) (by decide),
      hr₅ rG (by decide) (by decide) (by decide), hr₄ rG (by decide) (by decide) (by decide),
      hr₃ rG (by decide) (by decide) (by decide), hrG₂]
  have vG' : y₇.regs rG' = f + 6 + ExtGramW.alloc n := by
    rw [hr₇ rG' (by decide) (by decide) (by decide), hr₆ rG' (by decide) (by decide) (by decide),
      hr₅ rG' (by decide) (by decide) (by decide), hr₄ rG' (by decide) (by decide) (by decide),
      hrG₃]
  have ve1 : y₇.regs e1 = F₃ := by
    rw [hr₇ e1 (by decide) (by decide) (by decide), hr₆ e1 (by decide) (by decide) (by decide),
      hr₅ e1 (by decide) (by decide) (by decide), he₄]
  have ve2 : y₇.regs e2 = F₄ := by
    rw [hr₇ e2 (by decide) (by decide) (by decide), hr₆ e2 (by decide) (by decide) (by decide), he₅]
  have ve1' : y₇.regs e1' = F₅ := by rw [hr₇ e1' (by decide) (by decide) (by decide), he₆]
  rw [hfr₂] at hMG₂
  rw [hfr₃] at hMG₃
  rw [hfr₄] at hE₄
  rw [hfr₅] at hE₅
  rw [hfr₆] at hE₆
  refine ⟨by omega, by rw [hfr₇]; omega, mx₇, c1₇, c2₇, c3₇, c0₇, z₇, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, I₇⟩
  · rw [hfr₇]; exact hZf _ _ mz₇ (by omega)
  · rw [vG, hfr₇]; exact RatVec.matAt_mono (hMG₂.mono_mem ag₂) (by omega)
  · rw [vG', hfr₇]; exact RatVec.matAt_mono (hMG₃.mono_mem ag₃) (by omega)
  · rw [ve1, hfr₇]; exact Proj.vecListAt_mono (hE₄.mono_mem ag₄) (by omega)
  · rw [ve2, hfr₇]; exact Proj.vecListAt_mono (hE₅.mono_mem ag₅) (by omega)
  · rw [ve1', hfr₇]; exact Proj.vecListAt_mono (hE₆.mono_mem ag₆) (by omega)
  · rw [he₇, hfr₇]; rw [hfr₇] at hE₇; exact hE₇

set_option maxHeartbeats 8000000 in
/-- **Phase A, second part.** -/
theorem frontA2_exec {w : ℕ} (y : Data 180) {n n' : ℕ} {C₁ C₂ : CosetF n n'} {F Z : ℕ}
    (hw : 2 ≤ w) (hF : y.regs frontier = F) (hone : y.regs one = 1) (htwo : y.regs two = 2)
    (hthree : y.regs three = 3) (hzero : y.regs zero = 0) (hzr : y.regs zr = Z)
    (hZ : RatAt w y.mem Z 0 F) (hC₁ : CosetAt w y.mem (y.regs pc1) C₁ F)
    (hC₂ : CosetAt w y.mem (y.regs pc2) C₂ F) (hn : n + n ≤ F) (hn' : n' + n' ≤ F)
    (hfit : Fits w (F + (ExtListW.alloc C₁.d n + ExtListW.alloc C₁.d n' + ExtListW.alloc C₂.d n +
      ExtListW.alloc C₂.d n' + 8 + ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length)))) :
    ∃ z, ExecWithin w frontA2 y z (ExtListW.time C₁.d n + ExtListW.time C₁.d n' +
        ExtListW.time C₂.d n + ExtListW.time C₂.d n' + ProdW.time C₁.d C₂.d C₁.gens.length
          C₂.gens.length + 80) ∧
      CosetAt w z.mem (z.regs rC) (extProd C₁ C₂) (z.regs frontier) ∧
      z.regs frontier = F + (ExtListW.alloc C₁.d n + ExtListW.alloc C₁.d n' +
        ExtListW.alloc C₂.d n + ExtListW.alloc C₂.d n' + 8 +
        ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length)) ∧
      (∀ a' < F, z.mem a' = y.mem a') ∧ z.regs zero = 0 ∧
      ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 150 → q ≠ frontier → q ≠ rC → z.regs q = y.regs q := by
  have hC₁' := hC₁
  have hC₂' := hC₂
  obtain ⟨hc4, hcd, hcs, hcr, hcg⟩ := hC₁'
  obtain ⟨hc4', hcd', hcs', hcr', hcg'⟩ := hC₂'
  -- the frame of one call: everything up to `150` except the frontier, and the constants
  have step : ∀ (yy zz : Data 180) (o : Fin 180), 151 ≤ o.val → o.val ≤ 160 →
      (∀ r : Fin 180, 130 ≤ r.val → r ≠ o → r ≠ frontier → zz.regs r = yy.regs r) →
      (∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 150 → q ≠ frontier → q ≠ rC →
        yy.regs q = y.regs q) →
      yy.regs one = 1 → yy.regs two = 2 → yy.regs three = 3 → yy.regs zero = 0 →
      (∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 150 → q ≠ frontier → q ≠ rC →
        zz.regs q = y.regs q) ∧
      zz.regs one = 1 ∧ zz.regs two = 2 ∧ zz.regs three = 3 ∧ zz.regs zero = 0 := by
    intro yy zz o ho ho' hr hI h1' h2' h3' h0'
    refine ⟨fun q hq hq' hqf hqc => by
      rw [hr q hq (Fin.ne_of_val_ne (by omega)) hqf, hI q hq hq' hqf hqc], ?_, ?_, ?_, ?_⟩
    · rw [hr one (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h1']
    · rw [hr two (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h2']
    · rw [hr three (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h3']
    · rw [hr zero (by decide) (Fin.ne_of_val_ne (by simp; omega)) (by decide), h0']
  have tstep : ∀ (yy zz : Data 180), (∀ q : Fin 180, q ≠ t → zz.regs q = yy.regs q) →
      (∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 150 → q ≠ frontier → q ≠ rC →
        yy.regs q = y.regs q) →
      yy.regs one = 1 → yy.regs two = 2 → yy.regs three = 3 → yy.regs zero = 0 →
      (∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 150 → q ≠ frontier → q ≠ rC →
        zz.regs q = y.regs q) ∧
      zz.regs one = 1 ∧ zz.regs two = 2 ∧ zz.regs three = 3 ∧ zz.regs zero = 0 := by
    intro yy zz hr hI h1' h2' h3' h0'
    exact ⟨fun q hq hq' hqf hqc => by
      rw [hr q (Fin.ne_of_val_ne (by simp; omega)), hI q hq hq' hqf hqc],
      by rw [hr one (by decide), h1'], by rw [hr two (by decide), h2'],
      by rw [hr three (by decide), h3'], by rw [hr zero (by decide), h0']⟩
  have I₀ : ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 150 → q ≠ frontier → q ≠ rC →
      y.regs q = y.regs q := fun _ _ _ _ _ => rfl
  have hZr : ∀ (m : ℕ → ℕ) (F' : ℕ), (∀ a' < F, m a' = y.mem a') → F ≤ F' → RatAt w m Z 0 F' :=
    fun m F' hm hF' => (hZ.mono_mem hm).mono hF'
  have fp1 : Fits w (y.regs pc1 + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (y.regs pc1 + 2) := hfit.of_le (by omega)
  have fp3 : Fits w (y.regs pc2 + 1) := hfit.of_le (by omega)
  have fp4 : Fits w (y.regs pc2 + 2) := hfit.of_le (by omega)
  unfold frontA2
  -- 8. the embedded basis of `C₁`
  wram_exec [hone]
  refine WP.name fun x₈ hx₈ => ?_
  have T₈ : ∀ q : Fin 180, q ≠ t → x₈.regs q = y.regs q := fun q hq => by subst hx₈; wram_simp
  obtain ⟨J₈, d1₈, d2₈, d3₈, d0₈⟩ := tstep y x₈ T₈ I₀ hone htwo hthree hzero
  have em₈ : x₈.mem = y.mem := by subst hx₈; rfl
  obtain ⟨y₈, hy₈, he₈, hE₈, hfr₈, hm₈, hr₈⟩ := extAt_exec x₈ (rin := t) (rs := zero)
    (rout := es1) (by decide) (by decide) (by decide) (Vv := C₁.src) (b := false) (F := F)
    (by rw [T₈ frontier (by decide), hF])
    (by rw [show x₈.regs t = y.mem (y.regs pc1 + 1) by subst hx₈; wram_simp, em₈]; exact hcs)
    (by rw [T₈ zr (by decide), hzr, em₈]; exact hZ) (by rw [d0₈]; rfl) hn (hfit.of_le (by omega))
  refine WP.of_execWithin hy₈ ?_
  obtain ⟨I₈, c1₈, c2₈, c3₈, c0₈⟩ := step x₈ y₈ es1 (by decide) (by decide) hr₈ J₈ d1₈ d2₈ d3₈
    d0₈
  have m₈ : ∀ a' < F, y₈.mem a' = y.mem a' := fun a' ha => by rw [hm₈ a' ha, em₈]
  obtain ⟨F₈, hF₈⟩ : ∃ F', F + ExtListW.alloc C₁.d n = F' := ⟨_, rfl⟩
  rw [hF₈] at hfr₈
  rw [hfr₈] at hE₈
  have z₈ : y₈.regs zr = Z := by rw [hr₈ zr (by decide) (by decide) (by decide), T₈ zr (by decide), hzr]
  -- 9. the embedded representative images of `C₁`
  have rd₉ : y₈.mem (y.regs pc1 + 2) = y.mem (y.regs pc1 + 2) := m₈ _ (by omega)
  wram_exec [I₈ pc1 (by decide) (by decide) (by decide) (by decide), c2₈, rd₉]
  refine WP.name fun x₉ hx₉ => ?_
  have T₉ : ∀ q : Fin 180, q ≠ t → x₉.regs q = y₈.regs q := fun q hq => by subst hx₉; wram_simp
  obtain ⟨J₉, d1₉, d2₉, d3₉, d0₉⟩ := tstep y₈ x₉ T₉ I₈ c1₈ c2₈ c3₈ c0₈
  have em₉ : x₉.mem = y₈.mem := by subst hx₉; rfl
  obtain ⟨y₉, hy₉, he₉, hE₉, hfr₉, hm₉, hr₉⟩ := extAt_exec x₉ (rin := t) (rs := zero)
    (rout := er1) (by decide) (by decide) (by decide) (Vv := C₁.rep) (b := false) (F := F₈)
    (by rw [T₉ frontier (by decide), hfr₈])
    (by rw [show x₉.regs t = y.mem (y.regs pc1 + 2) by subst hx₉; wram_simp, em₉]
        exact Proj.vecListAt_mono (hcr.mono_mem m₈) (by omega))
    (by rw [T₉ zr (by decide), z₈, em₉]; exact hZr _ _ m₈ (by omega)) (by rw [d0₉]; rfl)
    (by omega) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₉ ?_
  obtain ⟨I₉, c1₉, c2₉, c3₉, c0₉⟩ := step x₉ y₉ er1 (by decide) (by decide) hr₉ J₉ d1₉ d2₉ d3₉
    d0₉
  have m₉ : ∀ a' < F, y₉.mem a' = y.mem a' := fun a' ha => by
    rw [hm₉ a' (by omega), em₉, m₈ a' ha]
  obtain ⟨F₉, hF₉⟩ : ∃ F', F₈ + ExtListW.alloc C₁.d n' = F' := ⟨_, rfl⟩
  rw [hF₉] at hfr₉
  rw [hfr₉] at hE₉
  have z₉ : y₉.regs zr = Z := by rw [hr₉ zr (by decide) (by decide) (by decide), T₉ zr (by decide), z₈]
  -- 10. the embedded basis of `C₂`
  have rd₁₀ : y₉.mem (y.regs pc2 + 1) = y.mem (y.regs pc2 + 1) := m₉ _ (by omega)
  wram_exec [I₉ pc2 (by decide) (by decide) (by decide) (by decide), c1₉, rd₁₀]
  refine WP.name fun x₁₀ hx₁₀ => ?_
  have T₁₀ : ∀ q : Fin 180, q ≠ t → x₁₀.regs q = y₉.regs q := fun q hq => by
    subst hx₁₀; wram_simp
  obtain ⟨J₁₀, d1₁₀, d2₁₀, d3₁₀, d0₁₀⟩ := tstep y₉ x₁₀ T₁₀ I₉ c1₉ c2₉ c3₉ c0₉
  have em₁₀ : x₁₀.mem = y₉.mem := by subst hx₁₀; rfl
  obtain ⟨y₁₀, hy₁₀, he₁₀, hE₁₀, hfr₁₀, hm₁₀, hr₁₀⟩ := extAt_exec x₁₀ (rin := t) (rs := one)
    (rout := es2) (by decide) (by decide) (by decide) (Vv := C₂.src) (b := true) (F := F₉)
    (by rw [T₁₀ frontier (by decide), hfr₉])
    (by rw [show x₁₀.regs t = y.mem (y.regs pc2 + 1) by subst hx₁₀; wram_simp, em₁₀]
        exact Proj.vecListAt_mono (hcs'.mono_mem m₉) (by omega))
    (by rw [T₁₀ zr (by decide), z₉, em₁₀]; exact hZr _ _ m₉ (by omega)) (by rw [d1₁₀]; rfl)
    (by omega) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁₀ ?_
  obtain ⟨I₁₀, c1₁₀, c2₁₀, c3₁₀, c0₁₀⟩ := step x₁₀ y₁₀ es2 (by decide) (by decide) hr₁₀ J₁₀
    d1₁₀ d2₁₀ d3₁₀ d0₁₀
  have m₁₀ : ∀ a' < F, y₁₀.mem a' = y.mem a' := fun a' ha => by
    rw [hm₁₀ a' (by omega), em₁₀, m₉ a' ha]
  obtain ⟨F₁₀, hF₁₀⟩ : ∃ F', F₉ + ExtListW.alloc C₂.d n = F' := ⟨_, rfl⟩
  rw [hF₁₀] at hfr₁₀
  rw [hfr₁₀] at hE₁₀
  have z₁₀ : y₁₀.regs zr = Z := by
    rw [hr₁₀ zr (by decide) (by decide) (by decide), T₁₀ zr (by decide), z₉]
  -- 11. the embedded representative images of `C₂`
  have rd₁₁ : y₁₀.mem (y.regs pc2 + 2) = y.mem (y.regs pc2 + 2) := m₁₀ _ (by omega)
  wram_exec [I₁₀ pc2 (by decide) (by decide) (by decide) (by decide), c2₁₀, rd₁₁]
  refine WP.name fun x₁₁ hx₁₁ => ?_
  have T₁₁ : ∀ q : Fin 180, q ≠ t → x₁₁.regs q = y₁₀.regs q := fun q hq => by
    subst hx₁₁; wram_simp
  obtain ⟨J₁₁, d1₁₁, d2₁₁, d3₁₁, d0₁₁⟩ := tstep y₁₀ x₁₁ T₁₁ I₁₀ c1₁₀ c2₁₀ c3₁₀ c0₁₀
  have em₁₁ : x₁₁.mem = y₁₀.mem := by subst hx₁₁; rfl
  obtain ⟨y₁₁, hy₁₁, he₁₁, hE₁₁, hfr₁₁, hm₁₁, hr₁₁⟩ := extAt_exec x₁₁ (rin := t) (rs := one)
    (rout := er2) (by decide) (by decide) (by decide) (Vv := C₂.rep) (b := true) (F := F₁₀)
    (by rw [T₁₁ frontier (by decide), hfr₁₀])
    (by rw [show x₁₁.regs t = y.mem (y.regs pc2 + 2) by subst hx₁₁; wram_simp, em₁₁]
        exact Proj.vecListAt_mono (hcr'.mono_mem m₁₀) (by omega))
    (by rw [T₁₁ zr (by decide), z₁₀, em₁₁]; exact hZr _ _ m₁₀ (by omega)) (by rw [d1₁₁]; rfl)
    (by omega) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁₁ ?_
  obtain ⟨I₁₁, c1₁₁, c2₁₁, c3₁₁, c0₁₁⟩ := step x₁₁ y₁₁ er2 (by decide) (by decide) hr₁₁ J₁₁
    d1₁₁ d2₁₁ d3₁₁ d0₁₁
  have m₁₁ : ∀ a' < F, y₁₁.mem a' = y.mem a' := fun a' ha => by
    rw [hm₁₁ a' (by omega), em₁₁, m₁₀ a' ha]
  obtain ⟨F₁₁, hF₁₁⟩ : ∃ F', F₁₀ + ExtListW.alloc C₂.d n' = F' := ⟨_, rfl⟩
  rw [hF₁₁] at hfr₁₁
  rw [hfr₁₁] at hE₁₁
  have ag₁₀ : ∀ a' < F₁₀, y₁₁.mem a' = y₁₀.mem a' := fun a' ha => by rw [hm₁₁ a' ha, em₁₁]
  have ag₉ : ∀ a' < F₉, y₁₁.mem a' = y₉.mem a' := fun a' ha => by
    rw [ag₁₀ a' (by omega), hm₁₀ a' ha, em₁₀]
  have ag₈ : ∀ a' < F₈, y₁₁.mem a' = y₈.mem a' := fun a' ha => by
    rw [ag₉ a' (by omega), hm₉ a' ha, em₉]
  have es1v : y₁₁.regs es1 = F := by
    rw [hr₁₁ es1 (by decide) (by decide) (by decide), T₁₁ es1 (by decide),
      hr₁₀ es1 (by decide) (by decide) (by decide), T₁₀ es1 (by decide),
      hr₉ es1 (by decide) (by decide) (by decide), T₉ es1 (by decide), he₈]
  have er1v : y₁₁.regs er1 = F₈ := by
    rw [hr₁₁ er1 (by decide) (by decide) (by decide), T₁₁ er1 (by decide),
      hr₁₀ er1 (by decide) (by decide) (by decide), T₁₀ er1 (by decide), he₉]
  have es2v : y₁₁.regs es2 = F₉ := by
    rw [hr₁₁ es2 (by decide) (by decide) (by decide), T₁₁ es2 (by decide), he₁₀]
  -- 12. the records of the embedded cosets
  wram_exec
  obtain ⟨y₁₂, hy₁₂, hc1₁₂, hc2₁₂, hX₁₂, hY₁₂, hfr₁₂, hm₁₂, hr₁₂⟩ := recs2_exec y₁₁ (C₁ := C₁)
    (C₂ := C₂) (S₁ := fun k => extSide false (C₁.src k))
    (R₁ := fun k => extSide false (C₁.rep k)) (S₂ := fun k => extSide true (C₂.src k))
    (R₂ := fun k => extSide true (C₂.rep k)) (F := F₁₁) hfr₁₁ c1₁₁ c3₁₁
    (by rw [I₁₁ pc1 (by decide) (by decide) (by decide) (by decide)]
        exact (hC₁.mono_mem m₁₁).mono (by omega))
    (by rw [I₁₁ pc2 (by decide) (by decide) (by decide) (by decide)]
        exact (hC₂.mono_mem m₁₁).mono (by omega))
    (by rw [es1v]; exact Proj.vecListAt_mono (hE₈.mono_mem ag₈) (by omega))
    (by rw [er1v]; exact Proj.vecListAt_mono (hE₉.mono_mem ag₉) (by omega))
    (by rw [es2v]; exact Proj.vecListAt_mono (hE₁₀.mono_mem ag₁₀) (by omega))
    (by rw [he₁₁]; exact hE₁₁) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁₂ ?_
  -- 13. the external product
  obtain ⟨y₁₃, hy₁₃, hrC₁₃, hC₁₃, hfr₁₃, hm₁₃, hr₁₃⟩ := prodC_exec hw y₁₂
    (C₁ := ⟨C₁.d, fun k => extSide false (C₁.src k), fun k => extSide false (C₁.rep k), C₁.gens⟩)
    (C₂ := ⟨C₂.d, fun k => extSide true (C₂.src k), fun k => extSide true (C₂.rep k), C₂.gens⟩)
    (F := F₁₁ + 8) hfr₁₂
    (by rw [hc1₁₂]; exact hX₁₂.mono (by omega))
    (by rw [hc2₁₂]; exact hY₁₂.mono (by omega))
    (hfit.of_le (by
      change F₁₁ + 8 + ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) ≤ _; omega))
  have hy₁₃' : ExecWithin w prodC y₁₂ y₁₃
      (ProdW.time C₁.d C₂.d C₁.gens.length C₂.gens.length + 5) := hy₁₃
  have hfr₁₃' : y₁₃.regs frontier =
      F₁₁ + 8 + ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) := hfr₁₃
  refine WP.of_execWithin hy₁₃' ?_
  have ag₁₁ : ∀ a' < F₁₁, y₁₃.mem a' = y₁₁.mem a' := fun a' ha => by
    rw [hm₁₃ a' (by omega), hm₁₂ a' ha]
  refine ⟨by omega, hC₁₃, by rw [hfr₁₃']; omega, fun a' ha => by rw [ag₁₁ a' (by omega), m₁₁ a' ha],
    by rw [hr₁₃ zero (by decide) (by decide) (by decide), hr₁₂ zero (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), c0₁₁], fun q hq hq' hqf hqc => ?_⟩
  rw [hr₁₃ q hq hqc hqf, hr₁₂ q hq (Fin.ne_of_val_ne (by simp; omega))
    (Fin.ne_of_val_ne (by simp; omega)) hqf (Fin.ne_of_val_ne (by simp; omega))
    (Fin.ne_of_val_ne (by simp; omega)), I₁₁ q hq hq' hqf hqc]

/-! #### Phase B: the cross values and the records -/

/-- The cross values of both sides, the common value list and the two record lists. -/
def frontB : Code .standard 180 := ram[
  ⟪crossAt pg p1 p2 A1⟫; ⟪crossAt pg' p1' p2' A2⟫;
  t ← *p1; a ← *p2; n1 ← t * a; t ← *p1'; a ← *p2'; n2 ← t * a; nv ← n1 + n2;
  ⟪valsC⟫; ⟪recsAt e1 e2 zero rX⟫; ⟪recsAt e1' e2' n1 rY⟫ ]

/-- The instruction bound of phase B, for `N₁ = |P₁| |P₂|`, `N₂ = |P₁'| |P₂'|`. -/
def timeB (n n' N₁ N₂ β βv : ℕ) : ℕ :=
  CrossW.time n N₁ β + CrossW.time n' N₂ β + 7 * (N₁ + N₂) +
    RecordsW.time N₁ (N₁ + N₂) βv + RecordsW.time N₂ (N₁ + N₂) βv + 100

/-- The cells allocated by phase B. -/
def allocB (n n' N₁ N₂ β : ℕ) : ℕ :=
  CrossW.alloc n N₁ β + CrossW.alloc n' N₂ β + (N₁ + N₂) + RecordsW.alloc N₁ +
    RecordsW.alloc N₂ + 1

/-- The entries of the common value list. -/
theorem glueValues_getD {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n')) (t' : ℕ) :
    (glueValues G G' P₁ P₂ P₁' P₂').getD t' 0 =
      if t' < P₁.length * P₂.length then (crossValues G P₁ P₂).getD t' 0
      else (crossValues G' P₁' P₂').getD (t' - P₁.length * P₂.length) 0 := by
  rw [glueValues]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by rw [length_crossValues]; exact h)]
  · rw [List.getD_append_right _ _ _ _ (by rw [length_crossValues]; omega), length_crossValues]

/-- The number of values. -/
theorem length_glueValues {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n')) :
    (glueValues G G' P₁ P₂ P₁' P₂').length = P₁.length * P₂.length + P₁'.length * P₂'.length := by
  rw [glueValues, List.length_append, length_crossValues, length_crossValues]

set_option maxHeartbeats 8000000 in
/-- **Phase B.** -/
theorem frontB_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 180) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)}
    {P₁' P₂' : List (Vec n')} {F β βv : ℕ} (hF : y.regs frontier = F)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hzero : y.regs zero = 0)
    (hG : MatAt w y.mem (y.regs pg) G F) (hG' : MatAt w y.mem (y.regs pg') G' F)
    (h₁ : VecListAt w y.mem (y.regs p1) P₁.get F) (h₂ : VecListAt w y.mem (y.regs p2) P₂.get F)
    (h₁' : VecListAt w y.mem (y.regs p1') P₁'.get F)
    (h₂' : VecListAt w y.mem (y.regs p2') P₂'.get F)
    (hE₁ : VecListAt w y.mem (y.regs e1) (fun k => extInl (P₁.get k)) F)
    (hE₂ : VecListAt w y.mem (y.regs e2) (fun k => extInr (P₂.get k)) F)
    (hE₁' : VecListAt w y.mem (y.regs e1') (fun k => extInl (P₁'.get k)) F)
    (hE₂' : VecListAt w y.mem (y.regs e2') (fun k => extInr (P₂'.get k)) F)
    (hβG : ∀ i j, ratBits (G i j) ≤ β) (hβG' : ∀ i j, ratBits (G' i j) ≤ β)
    (hβ₁ : ∀ v ∈ P₁, ∀ i, ratBits (v i) ≤ β) (hβ₂ : ∀ v ∈ P₂, ∀ i, ratBits (v i) ≤ β)
    (hβ₁' : ∀ v ∈ P₁', ∀ i, ratBits (v i) ≤ β) (hβ₂' : ∀ v ∈ P₂', ∀ i, ratBits (v i) ≤ β)
    (hβv : ∀ q ∈ glueValues G G' P₁ P₂ P₁' P₂', ratBits q ≤ βv)
    (hfit : Fits w (F + allocB n n' (P₁.length * P₂.length) (P₁'.length * P₂'.length) β)) :
    ∃ z, ExecWithin w frontB y z
        (timeB n n' (P₁.length * P₂.length) (P₁'.length * P₂'.length) β βv) ∧
      ShellCoW.RecordListAt w z.mem (z.regs rX)
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂) (z.regs frontier) ∧
      ShellCoW.RecordListAt w z.mem (z.regs rY)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + allocB n n' (P₁.length * P₂.length) (P₁'.length * P₂'.length) β ∧
      (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 156 → q ≠ frontier → q ≠ rX → q ≠ rY →
        z.regs q = y.regs q := by
  obtain ⟨N₁, hN₁⟩ : ∃ N, P₁.length * P₂.length = N := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N, P₁'.length * P₂'.length = N := ⟨_, rfl⟩
  have hal : allocB n n' N₁ N₂ β = CrossW.alloc n N₁ β + CrossW.alloc n' N₂ β + (N₁ + N₂) +
      RecordsW.alloc N₁ + RecordsW.alloc N₂ + 1 := rfl
  rw [hN₁, hN₂, hal] at hfit
  have hca : ∀ m N, N ≤ CrossW.alloc m N β := fun m N => by unfold CrossW.alloc; omega
  have ca₁ := hca n N₁
  have ca₂ := hca n' N₂
  -- 1. the cross values of the source side
  unfold frontB
  wram_exec
  obtain ⟨z₁, hz₁, hA₁, hV₁, hlo₁, hhi₁, hm₁, hr₁⟩ := crossAt_exec hw y (rg := pg) (rp1 := p1)
    (rp2 := p2) (rout := A1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (G := G) (P₁ := P₁) (P₂ := P₂) (F := F) (β := β) hF hbeta hhalf hG h₁ h₂ hβG hβ₁ hβ₂
    (hfit.of_le (by rw [hN₁]; omega))
  refine WP.of_execWithin hz₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F', z₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁, hN₁] at hV₁ hlo₁ hhi₁
  -- 2. the cross values of the target side
  have r₁ : ∀ q : Fin 180, 130 ≤ q.val → q ≠ A1 → q ≠ frontier → z₁.regs q = y.regs q := hr₁
  have m₁ : ∀ a' < F, z₁.mem a' = y.mem a' := hm₁
  wram_exec
  obtain ⟨z₂, hz₂, hA₂, hV₂, hlo₂, hhi₂, hm₂, hr₂⟩ := crossAt_exec hw z₁ (rg := pg') (rp1 := p1')
    (rp2 := p2') (rout := A2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (G := G') (P₁ := P₁') (P₂ := P₂') (F := F₁) (β := β) hF₁
    (by rw [r₁ beta (by decide) (by decide) (by decide), hbeta])
    (by rw [r₁ half (by decide) (by decide) (by decide), hhalf])
    (by rw [r₁ pg' (by decide) (by decide) (by decide)]
        exact RatVec.matAt_mono (hG'.mono_mem m₁) (by omega))
    (by rw [r₁ p1' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₁'.mono_mem m₁) (by omega))
    (by rw [r₁ p2' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₂'.mono_mem m₁) (by omega))
    hβG' hβ₁' hβ₂' (hfit.of_le (by rw [hN₂]; omega))
  refine WP.of_execWithin hz₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ F', z₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂, hN₂] at hV₂ hlo₂ hhi₂
  have r₂ : ∀ q : Fin 180, 130 ≤ q.val → q ≠ A2 → q ≠ A1 → q ≠ frontier →
      z₂.regs q = y.regs q := fun q hq h₁ h₂ h₃ => by rw [hr₂ q hq h₁ h₃, r₁ q hq h₂ h₃]
  have m₂ : ∀ a' < F₁, z₂.mem a' = z₁.mem a' := hm₂
  -- 3. the counts
  have rd₁ : z₂.mem (y.regs p1) = P₁.length := by
    rw [m₂ _ (by have := h₁.1; omega), m₁ _ (by have := h₁.1; omega)]; exact h₁.2.1
  have rd₂ : z₂.mem (y.regs p2) = P₂.length := by
    rw [m₂ _ (by have := h₂.1; omega), m₁ _ (by have := h₂.1; omega)]; exact h₂.2.1
  have rd₃ : z₂.mem (y.regs p1') = P₁'.length := by
    rw [m₂ _ (by have := h₁'.1; omega), m₁ _ (by have := h₁'.1; omega)]; exact h₁'.2.1
  have rd₄ : z₂.mem (y.regs p2') = P₂'.length := by
    rw [m₂ _ (by have := h₂'.1; omega), m₁ _ (by have := h₂'.1; omega)]; exact h₂'.2.1
  have f₁ : Fits w N₁ := hfit.of_le (by omega)
  have f₂ : Fits w N₂ := hfit.of_le (by omega)
  have f₃ : Fits w (N₁ + N₂) := hfit.of_le (by omega)
  have fN₁ : Fits w (P₁.length * P₂.length) := by rw [hN₁]; exact f₁
  have fN₂ : Fits w (P₁'.length * P₂'.length) := by rw [hN₂]; exact f₂
  wram_exec [r₂ p1 (by decide) (by decide) (by decide) (by decide),
    r₂ p2 (by decide) (by decide) (by decide) (by decide),
    r₂ p1' (by decide) (by decide) (by decide) (by decide),
    r₂ p2' (by decide) (by decide) (by decide) (by decide), rd₁, rd₂, rd₃, rd₄, hN₁, hN₂]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = z₂.mem := by subst hx₃; rfl
  have g₃ : ∀ q : Fin 180, q ≠ t → q ≠ a → q ≠ n1 → q ≠ n2 → q ≠ nv → x₃.regs q = z₂.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hx₃; wram_simp
  -- 4. the common value list
  obtain ⟨z₄, hz₄, hV₄, hc₄, hc₄', hfr₄, hm₄, hr₄⟩ := valsC_exec x₃ (F := F₂) (P₁ := F)
    (P₂ := F₁) (N₁ := N₁) (N₂ := N₂)
    (by rw [g₃ frontier (by decide) (by decide) (by decide) (by decide) (by decide), hF₂])
    (by rw [g₃ A1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hr₂ A1 (by decide) (by decide) (by decide), hA₁])
    (by rw [g₃ A2 (by decide) (by decide) (by decide) (by decide) (by decide), hA₂])
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp) (by omega) (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hz₄ ?_
  have m₄ : ∀ a' < F₁, z₄.mem a' = z₁.mem a' := fun a' ha => by
    rw [hm₄ a' (by omega), em₃, m₂ a' ha]
  have m₄' : ∀ a' < F₂, z₄.mem a' = z₂.mem a' := fun a' ha => by rw [hm₄ a' ha, em₃]
  have m₄y : ∀ a' < F, z₄.mem a' = y.mem a' := fun a' ha => by
    rw [m₄ a' (by omega), m₁ a' ha]
  -- the common value list in memory
  have hvals : ∀ t' < (glueValues G G' P₁ P₂ P₁' P₂').length, RatAt w z₄.mem
      (z₄.mem (z₄.regs V + t')) ((glueValues G G' P₁ P₂ P₁' P₂').getD t' 0)
      (F₂ + N₁ + N₂) := by
    intro t' ht'
    rw [length_glueValues, hN₁, hN₂] at ht'
    rw [hV₄, glueValues_getD, hN₁]
    by_cases h : t' < N₁
    · rw [ite_eq_left h, hc₄ t' h, em₃, m₂ _ (by omega)]
      exact (((hV₁ t' h).mono_mem m₄).mono (by omega)).2.2.2
    · rw [ite_eq_right h, show F₂ + t' = F₂ + N₁ + (t' - N₁) by omega, hc₄' (t' - N₁) (by omega),
      em₃]
      exact (((hV₂ (t' - N₁) (by omega)).mono_mem m₄').mono (by omega)).2.2.2
  have r₄ : ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 156 → q ≠ frontier → z₄.regs q = y.regs q := by
    intro q hq hq' hqf
    rw [hr₄ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)) hqf,
      g₃ q (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)),
      r₂ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)) hqf]
  have z₄nv : z₄.regs nv = (glueValues G G' P₁ P₂ P₁' P₂').length := by
    rw [hr₄ nv (by decide) (by decide) (by decide) (by decide), length_glueValues, hN₁, hN₂]
    subst hx₃; wram_simp
  have z₄n1 : z₄.regs n1 = N₁ := by
    rw [hr₄ n1 (by decide) (by decide) (by decide) (by decide)]; subst hx₃; wram_simp
  have z₄zero : z₄.regs zero = 0 := by
    rw [hr₄ zero (by decide) (by decide) (by decide) (by decide),
      g₃ zero (by decide) (by decide) (by decide) (by decide) (by decide),
      r₂ zero (by decide) (by decide) (by decide) (by decide), hzero]
  -- 5. the source records
  have hv₁ : ∀ t' (ht : t' < P₁.length * P₂.length),
      (glueValues G G' P₁ P₂ P₁' P₂').getD (0 + t') 0 =
        form G (P₁[t' / P₂.length]'(pair_div_lt ht)) (P₂[t' % P₂.length]'(pair_mod_lt ht)) := by
    intro t' ht
    rw [Nat.zero_add, glueValues_getD, ite_eq_left ht, crossValues_getD G P₁ P₂ ht]
  have hv₂ : ∀ t' (ht : t' < P₁'.length * P₂'.length),
      (glueValues G G' P₁ P₂ P₁' P₂').getD (N₁ + t') 0 =
        form G' (P₁'[t' / P₂'.length]'(pair_div_lt ht)) (P₂'[t' % P₂'.length]'(pair_mod_lt ht)) := by
    intro t' ht
    rw [glueValues_getD, ite_eq_right (by omega), show N₁ + t' - P₁.length * P₂.length = t' by omega,
      crossValues_getD G' P₁' P₂' ht]
  wram_exec
  obtain ⟨z₅, hz₅, hX₅, hR₅, hfr₅, hm₅, hr₅⟩ := recsAt_exec hw z₄ (re1 := e1) (re2 := e2)
    (rvo := zero) (rout := rX) (by decide) (by decide) (by decide) (by decide) (by decide)
    (E₁ := fun k => extInl (P₁.get k)) (E₂ := fun k => extInr (P₂.get k))
    (vals := glueValues G G' P₁ P₂ P₁' P₂') (o := 0) (F := F₂ + N₁ + N₂) (β := βv) hfr₄
    (by rw [r₄ e1 (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₁.mono_mem m₄y) (by omega))
    (by rw [r₄ e2 (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₂.mono_mem m₄y) (by omega))
    z₄nv (by rw [hV₄, length_glueValues, hN₁, hN₂]; omega) hvals z₄zero
    (by rw [length_glueValues]; omega) hβv (hfit.of_le (by rw [hN₁]; omega))
  refine WP.of_execWithin hz₅ ?_
  rw [← pairRecords_eq_ofFn G _ P₁ P₂ 0 hv₁, hfr₅] at hR₅
  rw [hN₁] at hfr₅ hR₅
  have r₅ : ∀ q : Fin 180, 130 ≤ q.val → q ≠ rX → q ≠ frontier → z₅.regs q = z₄.regs q := hr₅
  have m₅ : ∀ a' < F₂ + N₁ + N₂, z₅.mem a' = z₄.mem a' := hm₅
  -- 6. the target records
  obtain ⟨z₆, hz₆, hY₆, hR₆, hfr₆, hm₆, hr₆⟩ := recsAt_exec hw z₅ (re1 := e1') (re2 := e2')
    (rvo := n1) (rout := rY) (by decide) (by decide) (by decide) (by decide) (by decide)
    (E₁ := fun k => extInl (P₁'.get k)) (E₂ := fun k => extInr (P₂'.get k))
    (vals := glueValues G G' P₁ P₂ P₁' P₂') (o := N₁) (F := F₂ + N₁ + N₂ + RecordsW.alloc N₁)
    (β := βv) hfr₅
    (by rw [r₅ e1' (by decide) (by decide) (by decide), r₄ e1' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₁'.mono_mem fun a' ha => by
          rw [m₅ a' (by omega), m₄y a' ha]) (by omega))
    (by rw [r₅ e2' (by decide) (by decide) (by decide), r₄ e2' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₂'.mono_mem fun a' ha => by
          rw [m₅ a' (by omega), m₄y a' ha]) (by omega))
    (by rw [r₅ nv (by decide) (by decide) (by decide), z₄nv])
    (by rw [r₅ V (by decide) (by decide) (by decide), hV₄, length_glueValues, hN₁, hN₂]; omega)
    (fun t' ht' => by
      have hlt' : t' < N₁ + N₂ := by rw [length_glueValues, hN₁, hN₂] at ht'; exact ht'
      rw [r₅ V (by decide) (by decide) (by decide), m₅ _ (by rw [hV₄]; omega)]
      exact ((hvals t' ht').mono_mem m₅).mono (by omega))
    (by rw [r₅ n1 (by decide) (by decide) (by decide), z₄n1])
    (by rw [length_glueValues]; omega) hβv (hfit.of_le (by rw [hN₂]; omega))
  refine WP.of_execWithin hz₆ ?_
  rw [← pairRecords_eq_ofFn G' _ P₁' P₂' N₁ hv₂, hfr₆] at hR₆
  rw [hN₂] at hfr₆ hR₆
  have r₆ : ∀ q : Fin 180, 130 ≤ q.val → q ≠ rY → q ≠ frontier → z₆.regs q = z₅.regs q := hr₆
  have m₆ : ∀ a' < F₂ + N₁ + N₂ + RecordsW.alloc N₁, z₆.mem a' = z₅.mem a' := hm₆
  have hT : timeB n n' N₁ N₂ β βv = CrossW.time n N₁ β + CrossW.time n' N₂ β + 7 * (N₁ + N₂) +
      RecordsW.time N₁ (N₁ + N₂) βv + RecordsW.time N₂ (N₁ + N₂) βv + 100 := rfl
  have hL : (glueValues G G' P₁ P₂ P₁' P₂').length = N₁ + N₂ := by
    rw [length_glueValues, hN₁, hN₂]
  refine ⟨by simp only [hL]; rw [hN₁, hN₂, hT]; omega, ?_, ?_, by omega,
    by rw [hN₁, hN₂, hal]; omega,
    fun a' ha => by rw [m₆ a' (by omega), m₅ a' (by omega), m₄y a' ha],
    fun q hq hq' h₁ h₂ h₃ => by rw [r₆ q hq h₃ h₁, r₅ q hq h₂ h₁, r₄ q hq hq' h₁]⟩
  · rw [r₆ rX (by decide) (by decide) (by decide), hX₅]
    exact (hR₅.mono_mem m₆).mono (by omega)
  · rw [hY₆, hfr₆]; exact hR₆

/-! #### The program -/

/-- **The front of two-piece gluing**: phase A (the external metrics, the embedded lists and the
external product) and phase B (the cross values and the records). -/
def program : Code .standard 180 := ram[ ⟪frontA1⟫; ⟪frontA2⟫; ⟪frontB⟫ ]

/-- The instruction bound, for `|P₁| = a₁`, `|P₂| = a₂`, `|P₁'| = a₁'`, `|P₂'| = a₂'`, ranks `d₁`,
`d₂` and `m₁`, `m₂` generators, entries of at most `β` bits and values of at most `βv` bits. -/
def time (n n' a₁ a₂ a₁' a₂' d₁ d₂ m₁ m₂ β βv : ℕ) : ℕ :=
  (ExtGramW.time n + ExtGramW.time n' + ExtListW.time a₁ n + ExtListW.time a₂ n +
    ExtListW.time a₁' n' + ExtListW.time a₂' n' + 60) +
  (ExtListW.time d₁ n + ExtListW.time d₁ n' + ExtListW.time d₂ n + ExtListW.time d₂ n' +
    ProdW.time d₁ d₂ m₁ m₂ + 80) + timeB n n' (a₁ * a₂) (a₁' * a₂') β βv + 10

/-- The cells allocated. -/
def alloc (n n' a₁ a₂ a₁' a₂' d₁ d₂ m₁ m₂ β : ℕ) : ℕ :=
  (6 + ExtGramW.alloc n + ExtGramW.alloc n' + ExtListW.alloc a₁ n + ExtListW.alloc a₂ n +
    ExtListW.alloc a₁' n' + ExtListW.alloc a₂' n') +
  (ExtListW.alloc d₁ n + ExtListW.alloc d₁ n' + ExtListW.alloc d₂ n + ExtListW.alloc d₂ n' + 8 +
    ProdW.alloc d₁ d₂ (m₁ + m₂)) + allocB n n' (a₁ * a₂) (a₁' * a₂') β

/-- **The front of two-piece gluing** (refines the inputs of the point filter in `glue2F`). For
`w ≥ 2`, Gram matrices `G`, `G'` at `pg`, `pg'` (`MatAt`), point lists `P₁`, `P₂` (source) and
`P₁'`, `P₂'` (target) at `p1`, `p2`, `p1'`, `p2'` (`VecListAt`) and cosets `C₁`, `C₂` at `pc1`,
`pc2` (`CosetAt`), all below the frontier `f`, the radix in `beta`, `w / 2` in `half`, entries of at
most `β` bits, values `glueValues G G' P₁ P₂ P₁' P₂'` of at most `βv` bits, and `f + alloc …`
fitting a word, the program leaves `extGram G`, `extGram G'` (`MatAt`) in `rG`, `rG'`, the external
product `extProd C₁ C₂` (`CosetAt`) in `rC` and the record lists
`pairRecords G (glueValues …) P₁ P₂`, `pairRecords G' (glueValues …) P₁' P₂'` (`RecordListAt`) in
`rX`, `rY`, within `time …` instructions. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 180) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
    {C₁ C₂ : CosetF n n'} {f β βv : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hG' : MatAt w x.mem (x.regs pg') G' f)
    (h₁ : VecListAt w x.mem (x.regs p1) P₁.get f) (h₂ : VecListAt w x.mem (x.regs p2) P₂.get f)
    (h₁' : VecListAt w x.mem (x.regs p1') P₁'.get f)
    (h₂' : VecListAt w x.mem (x.regs p2') P₂'.get f)
    (hC₁ : CosetAt w x.mem (x.regs pc1) C₁ f) (hC₂ : CosetAt w x.mem (x.regs pc2) C₂ f)
    (hβG : ∀ i j, ratBits (G i j) ≤ β) (hβG' : ∀ i j, ratBits (G' i j) ≤ β)
    (hβ₁ : ∀ v ∈ P₁, ∀ i, ratBits (v i) ≤ β) (hβ₂ : ∀ v ∈ P₂, ∀ i, ratBits (v i) ≤ β)
    (hβ₁' : ∀ v ∈ P₁', ∀ i, ratBits (v i) ≤ β) (hβ₂' : ∀ v ∈ P₂', ∀ i, ratBits (v i) ≤ β)
    (hβv : ∀ q ∈ glueValues G G' P₁ P₂ P₁' P₂', ratBits q ≤ βv)
    (hfit : Fits w (f + alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d
      C₁.gens.length C₂.gens.length β)) :
    ∃ y, ExecWithin w program x y (time n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d
        C₁.gens.length C₂.gens.length β βv) ∧
      MatAt w y.mem (y.regs rG) (extGram G) (y.regs frontier) ∧
      MatAt w y.mem (y.regs rG') (extGram G') (y.regs frontier) ∧
      CosetAt w y.mem (y.regs rC) (extProd C₁ C₂) (y.regs frontier) ∧
      ShellCoW.RecordListAt w y.mem (y.regs rX)
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂) (y.regs frontier) ∧
      ShellCoW.RecordListAt w y.mem (y.regs rY)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d
        C₁.gens.length C₂.gens.length β ∧
      (∀ a' < f, y.mem a' = x.mem a') ∧
      ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨A₁, hA₁⟩ : ∃ A, 6 + ExtGramW.alloc n + ExtGramW.alloc n' + ExtListW.alloc P₁.length n +
      ExtListW.alloc P₂.length n + ExtListW.alloc P₁'.length n' + ExtListW.alloc P₂'.length n' = A :=
    ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, ExtListW.alloc C₁.d n + ExtListW.alloc C₁.d n' + ExtListW.alloc C₂.d n +
      ExtListW.alloc C₂.d n' + 8 + ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) = A :=
    ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, allocB n n' (P₁.length * P₂.length) (P₁'.length * P₂'.length) β = A :=
    ⟨_, rfl⟩
  have hal : alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d C₁.gens.length
      C₂.gens.length β = A₁ + A₂ + A₃ := by rw [← hA₁, ← hA₂, ← hA₃]; rfl
  rw [hal] at hfit
  have hGn : n + n ≤ f := by
    have := hG.1; have := add_self_le_sq_succ n; omega
  have hGn' : n' + n' ≤ f := by
    have := hG'.1; have := add_self_le_sq_succ n'; omega
  unfold program
  wram_exec
  -- phase A, first part
  obtain ⟨y₁, hy₁, hfr₁, hm₁, c1₁, c2₁, c3₁, c0₁, z₁, hZ₁, hMG₁, hMG₁', hE₁, hE₂, hE₁', hE₂', I₁⟩ :=
    frontA1_exec hw x hf hG hG' h₁ h₂ h₁' h₂' (hfit.of_le (by rw [hA₁]; omega))
  refine WP.of_execWithin hy₁ ?_
  rw [hA₁] at hfr₁
  rw [hfr₁] at hZ₁ hMG₁ hMG₁' hE₁ hE₂ hE₁' hE₂'
  -- phase A, second part
  obtain ⟨y₂, hy₂, hC₂', hfr₂, hm₂, zero₂, I₂⟩ := frontA2_exec y₁ (C₁ := C₁) (C₂ := C₂) (F := f + A₁)
    (Z := f) hw hfr₁ c1₁ c2₁ c3₁ c0₁ z₁ hZ₁
    (by rw [I₁ pc1 (by decide) (by decide) (by decide)]
        exact (hC₁.mono_mem hm₁).mono (by omega))
    (by rw [I₁ pc2 (by decide) (by decide) (by decide)]
        exact (hC₂.mono_mem hm₁).mono (by omega)) (by omega) (by omega)
    (hfit.of_le (by rw [hA₂]; omega))
  wram_exec
  refine WP.of_execWithin hy₂ ?_
  rw [hA₂] at hfr₂
  rw [hfr₂] at hC₂'
  have m₂₁ : ∀ a' < f + A₁, y₂.mem a' = y₁.mem a' := hm₂
  have m₂x : ∀ a' < f, y₂.mem a' = x.mem a' := fun a' ha => by rw [m₂₁ a' (by omega), hm₁ a' ha]
  have r₂ : ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 150 → q ≠ frontier → q ≠ rC →
      y₂.regs q = y₁.regs q := I₂
  have J₂ : ∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → q ≠ frontier → y₂.regs q = x.regs q :=
    fun q hq hq' hqf => by
      rw [r₂ q hq (by omega) hqf (Fin.ne_of_val_ne (by simp; omega)), I₁ q hq hq' hqf]
  -- phase B
  have hmy : ∀ a' < f + A₁, y₂.mem a' = y₁.mem a' := m₂₁
  obtain ⟨y₃, hy₃, hX₃, hY₃, hlo₃, hhi₃, hm₃, I₃⟩ := frontB_exec hw y₂ (G := G) (G' := G')
    (P₁ := P₁) (P₂ := P₂) (P₁' := P₁') (P₂' := P₂') (F := f + A₁ + A₂) (β := β) (βv := βv) hfr₂
    (by rw [J₂ beta (by decide) (by decide) (by decide), hbeta])
    (by rw [J₂ half (by decide) (by decide) (by decide), hhalf]) zero₂
    (by rw [J₂ pg (by decide) (by decide) (by decide)]
        exact RatVec.matAt_mono (hG.mono_mem m₂x) (by omega))
    (by rw [J₂ pg' (by decide) (by decide) (by decide)]
        exact RatVec.matAt_mono (hG'.mono_mem m₂x) (by omega))
    (by rw [J₂ p1 (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₁.mono_mem m₂x) (by omega))
    (by rw [J₂ p2 (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₂.mono_mem m₂x) (by omega))
    (by rw [J₂ p1' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₁'.mono_mem m₂x) (by omega))
    (by rw [J₂ p2' (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (h₂'.mono_mem m₂x) (by omega))
    (by rw [r₂ e1 (by decide) (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₁.mono_mem hmy) (by omega))
    (by rw [r₂ e2 (by decide) (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₂.mono_mem hmy) (by omega))
    (by rw [r₂ e1' (by decide) (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₁'.mono_mem hmy) (by omega))
    (by rw [r₂ e2' (by decide) (by decide) (by decide) (by decide)]
        exact Proj.vecListAt_mono (hE₂'.mono_mem hmy) (by omega))
    hβG hβG' hβ₁ hβ₂ hβ₁' hβ₂' hβv (hfit.of_le (by rw [← hA₃]; omega))
  refine WP.of_execWithin hy₃ ?_
  have m₃ : ∀ a' < f + A₁ + A₂, y₃.mem a' = y₂.mem a' := hm₃
  have m₃₁ : ∀ a' < f + A₁, y₃.mem a' = y₁.mem a' := fun a' ha => by
    rw [m₃ a' (by omega), hmy a' ha]
  have k₃ : ∀ q : Fin 180, q = rG ∨ q = rG' → y₃.regs q = y₁.regs q := by
    intro q hq
    have h₁ : 130 ≤ q.val := by rcases hq with rfl | rfl <;> decide
    rw [I₃ q h₁ (by rcases hq with rfl | rfl <;> decide) (by rcases hq with rfl | rfl <;> decide)
      (by rcases hq with rfl | rfl <;> decide) (by rcases hq with rfl | rfl <;> decide),
      r₂ q h₁ (by rcases hq with rfl | rfl <;> decide) (by rcases hq with rfl | rfl <;> decide)
        (by rcases hq with rfl | rfl <;> decide)]
  refine ⟨by unfold time; rw [hA₃] at hhi₃; omega, ?_, ?_, ?_, hX₃, hY₃, by omega,
    by rw [hal, ← hA₃]; omega, fun a' ha => by rw [m₃ a' (by omega), m₂x a' ha],
    fun q hq hq' hqf => ?_⟩
  · rw [k₃ rG (by simp)]; exact RatVec.matAt_mono (hMG₁.mono_mem m₃₁) (by omega)
  · rw [k₃ rG' (by simp)]; exact RatVec.matAt_mono (hMG₁'.mono_mem m₃₁) (by omega)
  · rw [I₃ rC (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (hC₂'.mono_mem m₃).mono (by omega)
  · rw [I₃ q hq (by omega) hqf (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), J₂ q hq hq' hqf]

end FrontW

/-! ### Level F: positivity of the external metric, concatenated lists -/

section Glue2LevelF

open scoped Matrix

variable {n n' : ℕ}

/-- **The external metric of a positive definite metric is positive definite.** -/
theorem posDef_extGram {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) : (extGram G).PosDef := by
  have hsymm : ∀ i j, G j i = G i j := fun i j => by
    have h := congrFun (congrFun hG.isHermitian i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial, extGram_val, extGram_val]
    split_ifs <;> first | rfl | exact hsymm _ _
  · rw [star_trivial]
    have h := form_extGram G x x
    simp only [form] at h
    rw [h]
    have hpos : ∀ v : Vec n, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v) := fun v hv => by
      have := hG.dotProduct_mulVec_pos hv
      rwa [star_trivial] at this
    have hnn : ∀ v : Vec n, 0 ≤ v ⬝ᵥ (G *ᵥ v) := fun v => by
      have := hG.posSemidef.dotProduct_mulVec_nonneg v
      rwa [star_trivial] at this
    by_cases h₁ : extFst x = 0
    · have h₂ : extSnd x ≠ 0 := fun h₂ => hx (by
        rw [← extInl_add_extInr x, h₁, h₂, map_zero, map_zero, add_zero])
      exact add_pos_of_nonneg_of_pos (hnn _) (hpos _ h₂)
    · exact add_pos_of_pos_of_nonneg (hpos _ h₁) (hnn _)

/-- A concatenated list of vectors from the concatenated pointer arrays (`VecCatW`). -/
theorem vecListAt_append {w : ℕ} {m : ℕ → ℕ} {p F : ℕ} {P₁ P₂ : List (Vec n)}
    (h : VecListAt w m p (Fin.append P₁.get P₂.get) F) : VecListAt w m p (P₁ ++ P₂).get F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl : (P₁ ++ P₂).length = P₁.length + P₂.length := List.length_append
  refine ⟨by rw [hl]; exact h1, by rw [hl]; exact h2, h3, fun j => ?_⟩
  have e : (P₁ ++ P₂).get j = Fin.append P₁.get P₂.get (Fin.cast hl j) := by
    rw [List.get_eq_getElem]
    by_cases hj : (j : ℕ) < P₁.length
    · rw [List.getElem_append_left hj]
      have : Fin.cast hl j = Fin.castAdd P₂.length ⟨j, hj⟩ := Fin.ext rfl
      rw [this, Fin.append_left, List.get_eq_getElem]
    · rw [List.getElem_append_right (by omega)]
      have hj2 : (j : ℕ) < P₁.length + P₂.length := by
        have := j.2; simp only [List.length_append] at this; omega
      have : Fin.cast hl j = Fin.natAdd P₁.length ⟨(j : ℕ) - P₁.length, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this, Fin.append_right, List.get_eq_getElem]
  have := h4 (Fin.cast hl j)
  rw [e]
  exact this

end Glue2LevelF

/-! ### Heights at the actual sizes -/

section Bits

/-- The largest bit length of an entry of a family of vectors. -/
def bitsVecs {k m : ℕ} (V : Fin k → Vec m) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => ratBits (V i j)

theorem ratBits_le_bitsVecs {k m : ℕ} (V : Fin k → Vec m) (i : Fin k) (j : Fin m) :
    ratBits (V i j) ≤ bitsVecs V :=
  le_trans (Finset.le_sup (f := fun j => ratBits (V i j)) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => ratBits (V i j)) (Finset.mem_univ i))

/-- The largest bit length of an entry of a list of vectors. -/
def bitsPts {m : ℕ} (P : List (Vec m)) : ℕ := bitsVecs P.get

theorem ratBits_le_bitsPts {m : ℕ} {P : List (Vec m)} {v : Vec m} (hv : v ∈ P) (j : Fin m) :
    ratBits (v j) ≤ bitsPts P := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hv
  exact ratBits_le_bitsVecs _ i j

/-- The largest bit length of an entry (as a rational) of a list of integer matrices. -/
def bitsGLs {d : ℕ} (l : List (GL (Fin d) ℤ)) : ℕ :=
  (l.map fun g => bitsVecs fun i j => ((g.1 i j : ℤ) : ℚ)).foldr max 0

theorem ratBits_le_bitsGLs {d : ℕ} {l : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ} (hg : g ∈ l)
    (i j : Fin d) : ratBits ((g.1 i j : ℤ) : ℚ) ≤ bitsGLs l := by
  induction l with
  | nil => cases hg
  | cons g' l ih =>
    simp only [bitsGLs, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hg with rfl | hg'
    · exact (ratBits_le_bitsVecs (fun i j => ((g.1 i j : ℤ) : ℚ)) i j).trans (le_max_left _ _)
    · exact (ih hg').trans (le_max_right _ _)

/-- The largest bit length of a list of rationals. -/
def listBits (l : List ℚ) : ℕ := (l.map ratBits).foldr max 0

theorem ratBits_le_listBits {l : List ℚ} {q : ℚ} (hq : q ∈ l) : ratBits q ≤ listBits l := by
  induction l with
  | nil => cases hq
  | cons q' l ih =>
    simp only [listBits, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact le_max_left _ _
    · exact (ih hq').trans (le_max_right _ _)

/-- Digits of an integer entry are at most its bits as a rational. -/
theorem digitLen_le_ratBits_int {w : ℕ} (hw : 2 ≤ w) (z : ℤ) :
    digitLen w z.natAbs ≤ ratBits (z : ℚ) := by
  have h := digitLen_le_log hw z.natAbs
  unfold ratBits
  rw [Rat.num_intCast, Rat.den_intCast]
  simp
  omega

end Bits

/-! ### `Glue2W`: two-piece gluing (`glue2F`) -/

/-- **The programs used by gluing**: the point filter (Corollary 1, a parameter), the membership
test (generator pruning) and the cited normal form [KB79] (integral bases, Lemma 1). -/
structure GlueCodes (PF : PointFilter) (MO : MembershipOracle) (HO : SquareHNFOracle) where
  /-- The point filter. -/
  P : ShellCoW.PointFilterCode PF
  /-- The membership test. -/
  MC : MembershipCode MO
  /-- The normal form of square integer matrices. -/
  CH : SquareHNFCode HO

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- The bank of the called programs: registers `0, …, zone K - 1`. -/
def zone (K : GlueCodes PF MO HO) : ℕ := K.P.r + K.MC.r + K.CH.r + 220

/-! #### Registers (at `zone + i`) -/

/-- Input: `G` (`MatAt`). -/
abbrev pg {z : ℕ} : Fin (z + 40) := ⟨z, by omega⟩
/-- Input: `G'` (`MatAt`). -/
abbrev pg' {z : ℕ} : Fin (z + 40) := ⟨z + 1, by omega⟩
/-- Input: `P₁`. -/
abbrev p1 {z : ℕ} : Fin (z + 40) := ⟨z + 2, by omega⟩
/-- Input: `P₂`. -/
abbrev p2 {z : ℕ} : Fin (z + 40) := ⟨z + 3, by omega⟩
/-- Input: `P₁'`. -/
abbrev p1' {z : ℕ} : Fin (z + 40) := ⟨z + 4, by omega⟩
/-- Input: `P₂'`. -/
abbrev p2' {z : ℕ} : Fin (z + 40) := ⟨z + 5, by omega⟩
/-- Input: `C₁` (`CosetAt`). -/
abbrev pc1 {z : ℕ} : Fin (z + 40) := ⟨z + 6, by omega⟩
/-- Input: `C₂` (`CosetAt`). -/
abbrev pc2 {z : ℕ} : Fin (z + 40) := ⟨z + 7, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 40) := ⟨z + 8, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 40) := ⟨z + 9, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (z + 40) := ⟨z + 10, by omega⟩
/-- Output: the optional coset (`OptCosetAt`). -/
abbrev res {z : ℕ} : Fin (z + 40) := ⟨z + 11, by omega⟩
/-- `extGram G`. -/
abbrev rG {z : ℕ} : Fin (z + 40) := ⟨z + 12, by omega⟩
/-- `extGram G'`. -/
abbrev rG' {z : ℕ} : Fin (z + 40) := ⟨z + 13, by omega⟩
/-- The external product. -/
abbrev rC {z : ℕ} : Fin (z + 40) := ⟨z + 14, by omega⟩
/-- The source records. -/
abbrev rX {z : ℕ} : Fin (z + 40) := ⟨z + 15, by omega⟩
/-- The target records. -/
abbrev rY {z : ℕ} : Fin (z + 40) := ⟨z + 16, by omega⟩
/-- The output of the point filter. -/
abbrev pfo {z : ℕ} : Fin (z + 40) := ⟨z + 17, by omega⟩
/-- `P₁ ++ P₂`. -/
abbrev cat {z : ℕ} : Fin (z + 40) := ⟨z + 18, by omega⟩
/-- `spanBasis (P₁ ++ P₂)`. -/
abbrev sB {z : ℕ} : Fin (z + 40) := ⟨z + 19, by omega⟩
/-- The descended representative images. -/
abbrev rep {z : ℕ} : Fin (z + 40) := ⟨z + 20, by omega⟩
/-- The descended generators before pruning. -/
abbrev gl {z : ℕ} : Fin (z + 40) := ⟨z + 21, by omega⟩
/-- The pruned generators. -/
abbrev gp {z : ℕ} : Fin (z + 40) := ⟨z + 22, by omega⟩
/-- The record of the coset. -/
abbrev rcd {z : ℕ} : Fin (z + 40) := ⟨z + 23, by omega⟩
/-- `n`. -/
abbrev nn {z : ℕ} : Fin (z + 40) := ⟨z + 24, by omega⟩
/-- `n'`. -/
abbrev nn' {z : ℕ} : Fin (z + 40) := ⟨z + 25, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 40) := ⟨z + 26, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 40) := ⟨z + 27, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (z + 40) := ⟨z + 28, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (z + 40) := ⟨z + 29, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (z + 40) := ⟨z + 30, by omega⟩
/-- The basis of `C₁`. -/
abbrev ps1 {z : ℕ} : Fin (z + 40) := ⟨z + 31, by omega⟩
/-- The basis of `C₂`. -/
abbrev ps2 {z : ℕ} : Fin (z + 40) := ⟨z + 32, by omega⟩
/-- The filtered representative images. -/
abbrev rr {z : ℕ} : Fin (z + 40) := ⟨z + 33, by omega⟩
/-- The filtered generators. -/
abbrev gg {z : ℕ} : Fin (z + 40) := ⟨z + 34, by omega⟩

/-- A bank register below `zone` is not a register of this file. -/
theorem castLE_ne_glue {k N : ℕ} {h : k ≤ N + 40} (hk : k ≤ N) (i : Fin k) {q : Fin (N + 40)}
    (hq : N ≤ (q : ℕ)) : Fin.castLE h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of `FrontW`. -/
def bF (K : GlueCodes PF MO HO) : Fin 180 → Fin (zone K + 40) := Fin.castLE (by unfold zone; omega)
/-- The bank of the point filter. -/
def bP (K : GlueCodes PF MO HO) : Fin K.P.r → Fin (zone K + 40) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `VecCatW`. -/
def bV (K : GlueCodes PF MO HO) : Fin 17 → Fin (zone K + 40) := Fin.castLE (by unfold zone; omega)
/-- The bank of `SpanBasisW`. -/
def bSp (K : GlueCodes PF MO HO) : Fin (K.CH.r + 170) → Fin (zone K + 40) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `DescW`. -/
def bD (K : GlueCodes PF MO HO) : Fin 210 → Fin (zone K + 40) := Fin.castLE (by unfold zone; omega)
/-- The bank of `MatPruneW`. -/
def bM (K : GlueCodes PF MO HO) : Fin (K.MC.r + 72) → Fin (zone K + 40) :=
  Fin.castLE (by unfold zone; omega)

theorem bF_ne (K : GlueCodes PF MO HO) (i : Fin 180) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bF K i ≠ q := castLE_ne_glue (by unfold zone; omega) i hq
theorem bP_ne (K : GlueCodes PF MO HO) (i : Fin K.P.r) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bP K i ≠ q := castLE_ne_glue (by unfold zone; omega) i hq
theorem bV_ne (K : GlueCodes PF MO HO) (i : Fin 17) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bV K i ≠ q := castLE_ne_glue (by unfold zone; omega) i hq
theorem bSp_ne (K : GlueCodes PF MO HO) (i : Fin (K.CH.r + 170)) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bSp K i ≠ q := castLE_ne_glue (by unfold zone; omega) i hq
theorem bD_ne (K : GlueCodes PF MO HO) (i : Fin 210) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bD K i ≠ q := castLE_ne_glue (by unfold zone; omega) i hq
theorem bM_ne (K : GlueCodes PF MO HO) (i : Fin (K.MC.r + 72)) {q : Fin (zone K + 40)}
    (hq : zone K ≤ (q : ℕ)) : bM K i ≠ q := castLE_ne_glue (by unfold zone; omega) i hq

theorem bF_injective (K : GlueCodes PF MO HO) : (bF K).Injective := Fin.castLE_injective _
theorem bP_injective (K : GlueCodes PF MO HO) : (bP K).Injective := Fin.castLE_injective _
theorem bV_injective (K : GlueCodes PF MO HO) : (bV K).Injective := Fin.castLE_injective _
theorem bSp_injective (K : GlueCodes PF MO HO) : (bSp K).Injective := Fin.castLE_injective _
theorem bD_injective (K : GlueCodes PF MO HO) : (bD K).Injective := Fin.castLE_injective _
theorem bM_injective (K : GlueCodes PF MO HO) : (bM K).Injective := Fin.castLE_injective _

end Glue2W

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-! #### Costs at the actual sizes -/

/-- The bit bound of the inputs. -/
def inBits {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n')) : ℕ :=
  max (bitsVecs G) (max (bitsVecs G') (max (bitsPts P₁) (max (bitsPts P₂)
    (max (bitsPts P₁') (bitsPts P₂')))))

/-- The instruction bound of the front. -/
def frontTime {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n')) (C₁ C₂ : CosetF n n') : ℕ :=
  FrontW.time n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d C₁.gens.length
      C₂.gens.length (inBits G G' P₁ P₂ P₁' P₂') (listBits (glueValues G G' P₁ P₂ P₁' P₂')) + 30

/-- The cell bound of the front. -/
def frontAlloc {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n')) (C₁ C₂ : CosetF n n') : ℕ :=
  FrontW.alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d C₁.gens.length
    C₂.gens.length (inBits G G' P₁ P₂ P₁' P₂')

/-! #### Calls -/

/-- The front (`FrontW`). -/
def frontC (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bF K FrontW.pg) pg)) <| .seq (.op (.copy (bF K FrontW.pg') pg')) <|
  .seq (.op (.copy (bF K FrontW.p1) p1)) <| .seq (.op (.copy (bF K FrontW.p2) p2)) <|
  .seq (.op (.copy (bF K FrontW.p1') p1')) <| .seq (.op (.copy (bF K FrontW.p2') p2')) <|
  .seq (.op (.copy (bF K FrontW.pc1) pc1)) <| .seq (.op (.copy (bF K FrontW.pc2) pc2)) <|
  .seq (.op (.copy (bF K FrontW.beta) beta)) <| .seq (.op (.copy (bF K FrontW.half) half)) <|
  .seq (.op (.copy (bF K FrontW.frontier) frontier)) <|
  .seq (FrontW.program.rename (bF K)) <|
  .seq (.op (.copy rG (bF K FrontW.rG))) <| .seq (.op (.copy rG' (bF K FrontW.rG'))) <|
  .seq (.op (.copy rC (bF K FrontW.rC))) <| .seq (.op (.copy rX (bF K FrontW.rX))) <|
  .seq (.op (.copy rY (bF K FrontW.rY))) <|
  .op (.copy frontier (bF K FrontW.frontier))

set_option maxHeartbeats 4000000 in
/-- **The front on the word RAM**: the external Gram matrices, the external product and the two
record lists at the registers `rG`, `rG'`, `rC`, `rX`, `rY`. -/
theorem frontC_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40))
    {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')} {C₁ C₂ : CosetF n n'} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hG' : MatAt w x.mem (x.regs pg') G' f)
    (h₁ : VecListAt w x.mem (x.regs p1) P₁.get f) (h₂ : VecListAt w x.mem (x.regs p2) P₂.get f)
    (h₁' : VecListAt w x.mem (x.regs p1') P₁'.get f)
    (h₂' : VecListAt w x.mem (x.regs p2') P₂'.get f)
    (hC₁ : CosetAt w x.mem (x.regs pc1) C₁ f) (hC₂ : CosetAt w x.mem (x.regs pc2) C₂ f)
    (hfit : Fits w (f + frontAlloc G G' P₁ P₂ P₁' P₂' C₁ C₂)) :
    ∃ y, ExecWithin w (frontC K) x y (frontTime G G' P₁ P₂ P₁' P₂' C₁ C₂) ∧
      MatAt w y.mem (y.regs rG) (extGram G) (y.regs frontier) ∧
      MatAt w y.mem (y.regs rG') (extGram G') (y.regs frontier) ∧
      CosetAt w y.mem (y.regs rC) (extProd C₁ C₂) (y.regs frontier) ∧
      ShellCoW.RecordListAt w y.mem (y.regs rX)
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂) (y.regs frontier) ∧
      ShellCoW.RecordListAt w y.mem (y.regs rY)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + frontAlloc G G' P₁ P₂ P₁' P₂' C₁ C₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ rG → j ≠ rG' → j ≠ rC → j ≠ rX → j ≠ rY →
        j ≠ frontier → y.regs j = x.regs j := by
  have hT : frontTime G G' P₁ P₂ P₁' P₂' C₁ C₂ =
      FrontW.time n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d C₁.gens.length
        C₂.gens.length (inBits G G' P₁ P₂ P₁' P₂') (listBits (glueValues G G' P₁ P₂ P₁' P₂')) +
      30 := rfl
  have hA : frontAlloc G G' P₁ P₂ P₁' P₂' C₁ C₂ =
      FrontW.alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d C₁.gens.length
        C₂.gens.length (inBits G G' P₁ P₂ P₁' P₂') := rfl
  have hinj := bF_injective K
  have o₁ : ∀ i, bF K i ≠ pg := fun i => bF_ne K i (by simp)
  have o₂ : ∀ i, bF K i ≠ pg' := fun i => bF_ne K i (by simp)
  have o₃ : ∀ i, bF K i ≠ p1 := fun i => bF_ne K i (by simp)
  have o₄ : ∀ i, bF K i ≠ p2 := fun i => bF_ne K i (by simp)
  have o₅ : ∀ i, bF K i ≠ p1' := fun i => bF_ne K i (by simp)
  have o₆ : ∀ i, bF K i ≠ p2' := fun i => bF_ne K i (by simp)
  have o₇ : ∀ i, bF K i ≠ pc1 := fun i => bF_ne K i (by simp)
  have o₈ : ∀ i, bF K i ≠ pc2 := fun i => bF_ne K i (by simp)
  have o₉ : ∀ i, bF K i ≠ beta := fun i => bF_ne K i (by simp)
  have o₁₀ : ∀ i, bF K i ≠ half := fun i => bF_ne K i (by simp)
  have o₁₁ : ∀ i, bF K i ≠ frontier := fun i => bF_ne K i (by simp)
  have o₁₂ : ∀ i, bF K i ≠ rG := fun i => bF_ne K i (by simp)
  have o₁₃ : ∀ i, bF K i ≠ rG' := fun i => bF_ne K i (by simp)
  have o₁₄ : ∀ i, bF K i ≠ rC := fun i => bF_ne K i (by simp)
  have o₁₅ : ∀ i, bF K i ≠ rX := fun i => bF_ne K i (by simp)
  have o₁₆ : ∀ i, bF K i ≠ rY := fun i => bF_ne K i (by simp)
  unfold frontC
  wram_exec [hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bF_ne K FrontW.pg hq
    have n₂ := bF_ne K FrontW.pg' hq
    have n₃ := bF_ne K FrontW.p1 hq
    have n₄ := bF_ne K FrontW.p2 hq
    have n₅ := bF_ne K FrontW.p1' hq
    have n₆ := bF_ne K FrontW.p2' hq
    have n₇ := bF_ne K FrontW.pc1 hq
    have n₈ := bF_ne K FrontW.pc2 hq
    have n₉ := bF_ne K FrontW.beta hq
    have n₁₀ := bF_ne K FrontW.half hq
    have n₁₁ := bF_ne K FrontW.frontier hq
    subst hx₁; wram_simp
  have hβ : inBits G G' P₁ P₂ P₁' P₂' = inBits G G' P₁ P₂ P₁' P₂' := rfl
  wram_call (FrontW.exec hw (x₁.comap (bF K)) (G := G) (G' := G') (P₁ := P₁) (P₂ := P₂)
      (P₁' := P₁') (P₂' := P₂') (C₁ := C₁) (C₂ := C₂) (f := f) (β := inBits G G' P₁ P₂ P₁' P₂')
      (βv := listBits (glueValues G G' P₁ P₂ P₁' P₂'))
      (by show x₁.regs (bF K FrontW.beta) = radix w; subst hx₁; wram_simp)
      (by show x₁.regs (bF K FrontW.half) = w / 2; subst hx₁; wram_simp)
      (by show x₁.regs (bF K FrontW.frontier) = f; subst hx₁; wram_simp)
      (by show MatAt w x₁.mem (x₁.regs (bF K FrontW.pg)) G f
          rw [em₁, show x₁.regs (bF K FrontW.pg) = x.regs pg by subst hx₁; wram_simp]; exact hG)
      (by show MatAt w x₁.mem (x₁.regs (bF K FrontW.pg')) G' f
          rw [em₁, show x₁.regs (bF K FrontW.pg') = x.regs pg' by subst hx₁; wram_simp]; exact hG')
      (by show VecListAt w x₁.mem (x₁.regs (bF K FrontW.p1)) P₁.get f
          rw [em₁, show x₁.regs (bF K FrontW.p1) = x.regs p1 by subst hx₁; wram_simp]; exact h₁)
      (by show VecListAt w x₁.mem (x₁.regs (bF K FrontW.p2)) P₂.get f
          rw [em₁, show x₁.regs (bF K FrontW.p2) = x.regs p2 by subst hx₁; wram_simp]; exact h₂)
      (by show VecListAt w x₁.mem (x₁.regs (bF K FrontW.p1')) P₁'.get f
          rw [em₁, show x₁.regs (bF K FrontW.p1') = x.regs p1' by subst hx₁; wram_simp]; exact h₁')
      (by show VecListAt w x₁.mem (x₁.regs (bF K FrontW.p2')) P₂'.get f
          rw [em₁, show x₁.regs (bF K FrontW.p2') = x.regs p2' by subst hx₁; wram_simp]; exact h₂')
      (by show CosetAt w x₁.mem (x₁.regs (bF K FrontW.pc1)) C₁ f
          rw [em₁, show x₁.regs (bF K FrontW.pc1) = x.regs pc1 by subst hx₁; wram_simp]; exact hC₁)
      (by show CosetAt w x₁.mem (x₁.regs (bF K FrontW.pc2)) C₂ f
          rw [em₁, show x₁.regs (bF K FrontW.pc2) = x.regs pc2 by subst hx₁; wram_simp]; exact hC₂)
      (fun i j => (ratBits_le_bitsVecs G i j).trans (le_max_left _ _))
      (fun i j => (ratBits_le_bitsVecs G' i j).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      (fun v hv i => (ratBits_le_bitsPts hv i).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      (fun v hv i => (ratBits_le_bitsPts hv i).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
      (fun v hv i => (ratBits_le_bitsPts hv i).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))))))
      (fun v hv i => (ratBits_le_bitsPts hv i).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _))))))
      (fun q hq => ratBits_le_listBits hq)
      (hfit.of_le (by omega)))
    renamed (bF_injective K) with y₁ ⟨⟨hG₁, hG₁', hC₁', hX₁, hY₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bF K FrontW.frontier) = F := ⟨_, rfl⟩
  have hfr₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bF_ne K j hq).trans (g₁ q hq)
  obtain ⟨R1, hR1⟩ : ∃ p, y₁.regs (bF K FrontW.rG) = p := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ p, y₁.regs (bF K FrontW.rG') = p := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ p, y₁.regs (bF K FrontW.rC) = p := ⟨_, rfl⟩
  obtain ⟨R4, hR4⟩ : ∃ p, y₁.regs (bF K FrontW.rX) = p := ⟨_, rfl⟩
  obtain ⟨R5, hR5⟩ : ∃ p, y₁.regs (bF K FrontW.rY) = p := ⟨_, rfl⟩
  have hG₁₁ : MatAt w y₁.mem R1 (extGram G) F₁ := by rw [← hR1, ← hF₁]; exact hG₁
  have hG₁₂ : MatAt w y₁.mem R2 (extGram G') F₁ := by rw [← hR2, ← hF₁]; exact hG₁'
  have hC₁₃ : CosetAt w y₁.mem R3 (extProd C₁ C₂) F₁ := by rw [← hR3, ← hF₁]; exact hC₁'
  have hX₁₄ : ShellCoW.RecordListAt w y₁.mem R4
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂) F₁ := by rw [← hR4, ← hF₁]; exact hX₁
  have hY₁₅ : ShellCoW.RecordListAt w y₁.mem R5
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') F₁ := by
    rw [← hR5, ← hF₁]; exact hY₁
  have hF0₁' : f ≤ F₁ := by rw [← hF₁]; exact hF0₁
  have hF1₁' : F₁ ≤ f + FrontW.alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d
      C₁.gens.length C₂.gens.length (inBits G G' P₁ P₂ P₁' P₂') := by rw [← hF₁]; exact hF1₁
  wram_exec [hR1, hR2, hR3, hR4, hR5, hF₁]
  refine ⟨by wram_simp; exact hG₁₁, by wram_simp; exact hG₁₂,
    by wram_simp; exact hC₁₃, by wram_simp; exact hX₁₄, by wram_simp; exact hY₁₅,
    by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ e₄ e₅ e₆ => by wram_simp; exact hfr₁ j hj⟩

end Glue2W

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- The bound of the point filter on the external data (instructions and cells). -/
def pfAlloc (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n'))
    (C₁ C₂ : CosetF n n') : ℕ :=
  K.P.time w (extGram G) (extGram G') (extProd C₁ C₂)
    (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
    (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂')

/-- The instruction bound of the point filter call. -/
def pfTime (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n'))
    (C₁ C₂ : CosetF n n') : ℕ :=
  pfAlloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ + 20

/-- The point filter on the external data. -/
def pfC (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bP K K.P.pg) rG)) <| .seq (.op (.copy (bP K K.P.pg') rG')) <|
  .seq (.op (.copy (bP K K.P.pc) rC)) <| .seq (.op (.copy (bP K K.P.px) rX)) <|
  .seq (.op (.copy (bP K K.P.py) rY)) <| .seq (.op (.copy (bP K K.P.beta) beta)) <|
  .seq (.op (.copy (bP K K.P.half) half)) <| .seq (.op (.copy (bP K K.P.frontier) frontier)) <|
  .seq (K.P.code.rename (bP K)) <| .seq (.op (.copy pfo (bP K K.P.res))) <|
  .op (.copy frontier (bP K K.P.frontier))

set_option maxHeartbeats 4000000 in
/-- **The point filter on the word RAM** (Corollary 1, cited): the filtered external coset (or
`none`) at the register `pfo`. -/
theorem pfC_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40))
    {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')} {C₁ C₂ : CosetF n n'} {f : ℕ}
    (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs rG) (extGram G) f)
    (hG' : MatAt w x.mem (x.regs rG') (extGram G') f)
    (hC : CosetAt w x.mem (x.regs rC) (extProd C₁ C₂) f)
    (hX : ShellCoW.RecordListAt w x.mem (x.regs rX)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂) f)
    (hY : ShellCoW.RecordListAt w x.mem (x.regs rY)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') f)
    (hfit : Fits w (f + pfAlloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂)) :
    ∃ y, ExecWithin w (pfC K) x y (pfTime K w G G' P₁ P₂ P₁' P₂' C₁ C₂) ∧
      ShellCoW.OptRepGensAt w y.mem (y.regs pfo)
        (PF.run (extGram G) (extGram G') (extProd C₁ C₂)
          (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
          (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂')) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + pfAlloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ pfo → j ≠ frontier → y.regs j = x.regs j := by
  have hnd := K.P.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩, ⟨e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅⟩,
    ⟨e₁₆, e₁₇, e₁₈, e₁₉, e₂₀, e₂₁⟩, ⟨e₂₂, e₂₃, e₂₄, e₂₅, e₂₆⟩, ⟨e₂₇, e₂₈, e₂₉, e₃₀⟩,
    ⟨e₃₁, e₃₂, e₃₃⟩, ⟨e₃₄, e₃₅⟩, e₃₆⟩ := hnd
  have o₁ : ∀ i, bP K i ≠ rG := fun i => bP_ne K i (by simp)
  have o₂ : ∀ i, bP K i ≠ rG' := fun i => bP_ne K i (by simp)
  have o₃ : ∀ i, bP K i ≠ rC := fun i => bP_ne K i (by simp)
  have o₄ : ∀ i, bP K i ≠ rX := fun i => bP_ne K i (by simp)
  have o₅ : ∀ i, bP K i ≠ rY := fun i => bP_ne K i (by simp)
  have o₆ : ∀ i, bP K i ≠ beta := fun i => bP_ne K i (by simp)
  have o₇ : ∀ i, bP K i ≠ half := fun i => bP_ne K i (by simp)
  have o₈ : ∀ i, bP K i ≠ frontier := fun i => bP_ne K i (by simp)
  have o₉ : ∀ i, bP K i ≠ pfo := fun i => bP_ne K i (by simp)
  have hinj := bP_injective K
  have hT : pfTime K w G G' P₁ P₂ P₁' P₂' C₁ C₂ = K.P.time w (extGram G) (extGram G')
      (extProd C₁ C₂) (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') + 20 := rfl
  have hA : pfAlloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ = K.P.time w (extGram G) (extGram G')
      (extProd C₁ C₂) (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') := rfl
  obtain ⟨Q1, hQ1⟩ : ∃ p, x.regs rG = p := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ p, x.regs rG' = p := ⟨_, rfl⟩
  obtain ⟨Q3, hQ3⟩ : ∃ p, x.regs rC = p := ⟨_, rfl⟩
  obtain ⟨Q4, hQ4⟩ : ∃ p, x.regs rX = p := ⟨_, rfl⟩
  obtain ⟨Q5, hQ5⟩ : ∃ p, x.regs rY = p := ⟨_, rfl⟩
  rw [hQ1] at hG
  rw [hQ2] at hG'
  rw [hQ3] at hC
  rw [hQ4] at hX
  rw [hQ5] at hY
  unfold pfC
  wram_exec [hQ1, hQ2, hQ3, hQ4, hQ5, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bP_ne K K.P.pg hq
    have m₂ := bP_ne K K.P.pg' hq
    have m₃ := bP_ne K K.P.pc hq
    have m₄ := bP_ne K K.P.px hq
    have m₅ := bP_ne K K.P.py hq
    have m₆ := bP_ne K K.P.beta hq
    have m₇ := bP_ne K K.P.half hq
    have m₈ := bP_ne K K.P.frontier hq
    subst hx₁; wram_simp
  wram_call ((K.P.exec (x₁.comap (bP K)) (G := extGram G) (G' := extGram G')
    (C := extProd C₁ C₂) (X := pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
    (Y := pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') hw
    (by show x₁.regs (bP K K.P.beta) = radix w; subst hx₁; wram_simp)
    (by show x₁.regs (bP K K.P.half) = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs (bP K K.P.frontier) = f; subst hx₁; wram_simp)
    (posDef_extGram hGp) (posDef_extGram hGp')
    (by show MatAt w x₁.mem (x₁.regs (bP K K.P.pg)) _ f
        rw [show x₁.regs (bP K K.P.pg) = Q1 by subst hx₁; wram_simp, em₁]; exact hG)
    (by show MatAt w x₁.mem (x₁.regs (bP K K.P.pg')) _ f
        rw [show x₁.regs (bP K K.P.pg') = Q2 by subst hx₁; wram_simp, em₁]; exact hG')
    (by show CosetAt w x₁.mem (x₁.regs (bP K K.P.pc)) _ f
        rw [show x₁.regs (bP K K.P.pc) = Q3 by subst hx₁; wram_simp, em₁]; exact hC)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bP K K.P.px)) _ f
        rw [show x₁.regs (bP K K.P.px) = Q4 by subst hx₁; wram_simp, em₁]; exact hX)
    (by show ShellCoW.RecordListAt w x₁.mem (x₁.regs (bP K K.P.py)) _ f
        rw [show x₁.regs (bP K K.P.py) = Q5 by subst hx₁; wram_simp, em₁]; exact hY)
    (hfit.of_le (by omega))).rename (bP_injective K))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bP K K.P.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bP K K.P.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bP_ne K j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Glue2W

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- `P₁ ++ P₂` (`VecCatW`). -/
def catC (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bV K VecCatW.p1) p1)) <| .seq (.op (.copy (bV K VecCatW.p2) p2)) <|
  .seq (.op (.copy (bV K VecCatW.frontier) frontier)) <|
  .seq (VecCatW.program.rename (bV K)) <| .seq (.op (.copy cat (bV K VecCatW.res))) <|
  .op (.copy frontier (bV K VecCatW.frontier))

/-- **The concatenated point lists on the word RAM.** -/
theorem catC_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {n : ℕ}
    {P₁ P₂ : List (Vec n)} {f : ℕ} (hf : x.regs frontier = f)
    (h₁ : VecListAt w x.mem (x.regs p1) P₁.get f) (h₂ : VecListAt w x.mem (x.regs p2) P₂.get f)
    (hfit : Fits w (f + VecCatW.alloc P₁.length P₂.length)) :
    ∃ y, ExecWithin w (catC K) x y (VecCatW.time P₁.length P₂.length + 10) ∧
      VecListAt w y.mem (y.regs cat) (P₁ ++ P₂).get (y.regs frontier) ∧
      y.regs frontier = f + VecCatW.alloc P₁.length P₂.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ cat → j ≠ frontier → y.regs j = x.regs j := by
  have o₁ : ∀ i, bV K i ≠ p1 := fun i => bV_ne K i (by simp)
  have o₂ : ∀ i, bV K i ≠ p2 := fun i => bV_ne K i (by simp)
  have o₃ : ∀ i, bV K i ≠ frontier := fun i => bV_ne K i (by simp)
  have o₄ : ∀ i, bV K i ≠ cat := fun i => bV_ne K i (by simp)
  have hinj := bV_injective K
  unfold catC
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bV_ne K VecCatW.p1 hq
    have m₂ := bV_ne K VecCatW.p2 hq
    have m₃ := bV_ne K VecCatW.frontier hq
    subst hx₁; wram_simp
  wram_call (VecCatW.exec hw (x₁.comap (bV K)) (V₁ := P₁.get) (V₂ := P₂.get) (f := f)
    (by show x₁.regs (bV K VecCatW.frontier) = f; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs (bV K VecCatW.p1)) _ f
        rw [show x₁.regs (bV K VecCatW.p1) = x.regs p1 by subst hx₁; wram_simp, em₁]; exact h₁)
    (by show VecListAt w x₁.mem (x₁.regs (bV K VecCatW.p2)) _ f
        rw [show x₁.regs (bV K VecCatW.p2) = x.regs p2 by subst hx₁; wram_simp, em₁]; exact h₂)
    hfit)
    renamed (bV_injective K) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs (bV K VecCatW.res) = f := hres₁
  have hfr₁' : y₁.regs (bV K VecCatW.frontier) = f + VecCatW.alloc P₁.length P₂.length := hfr₁
  have hV₁' : VecListAt w y₁.mem f (Fin.append P₁.get P₂.get)
      (f + VecCatW.alloc P₁.length P₂.length) := by rw [← hfr₁']; exact hV₁
  have hfrx : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bV_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp; exact vecListAt_append hV₁', by wram_simp,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfrx j hj⟩

/-- `spanBasis (P₁ ++ P₂)` (`SpanBasisW`). -/
def spanC (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bSp K (SpanBasisW.pv K.CH)) cat)) <|
  .seq (.op (.copy (bSp K (SpanBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bSp K (SpanBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bSp K (SpanBasisW.frontier K.CH)) frontier)) <|
  .seq ((SpanBasisW.program K.CH).rename (bSp K)) <|
  .seq (.op (.copy sB (bSp K (SpanBasisW.res K.CH)))) <|
  .op (.copy frontier (bSp K (SpanBasisW.frontier K.CH)))

/-- **The integral basis of the concatenated point lists on the word RAM.** -/
theorem spanC_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {n : ℕ}
    {L : List (Vec n)} {f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hL : VecListAt w x.mem (x.regs cat) L.get f)
    (hfit : Fits w (f + SpanBasisW.alloc K.CH L)) :
    ∃ y, ExecWithin w (spanC K) x y (SpanBasisW.time K.CH L + 10) ∧
      VecListAt w y.mem (y.regs sB) (spanBasis (LatticeCoW.hermiteOf HO) L).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + SpanBasisW.alloc K.CH L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ sB → j ≠ frontier → y.regs j = x.regs j := by
  have o₁ : ∀ i, bSp K i ≠ beta := fun i => bSp_ne K i (by simp)
  have o₂ : ∀ i, bSp K i ≠ half := fun i => bSp_ne K i (by simp)
  have o₃ : ∀ i, bSp K i ≠ frontier := fun i => bSp_ne K i (by simp)
  have o₄ : ∀ i, bSp K i ≠ sB := fun i => bSp_ne K i (by simp)
  have o₅ : ∀ i, bSp K i ≠ cat := fun i => bSp_ne K i (by simp)
  have hinj := bSp_injective K
  have u₁ : ((SpanBasisW.pv K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 150 := rfl
  have u₂ : ((SpanBasisW.beta K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 151 := rfl
  have u₃ : ((SpanBasisW.half K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 152 := rfl
  have u₄ : ((SpanBasisW.frontier K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 153 := rfl
  have u₅ : ((SpanBasisW.res K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 154 := rfl
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs cat = p := ⟨_, rfl⟩
  rw [hPL] at hL
  unfold spanC
  wram_exec [hPL, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSp K (SpanBasisW.pv K.CH)) = PL := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSp K (SpanBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bSp K (SpanBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bSp K (SpanBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSp_ne K (SpanBasisW.pv K.CH) hq
    have n₂ := bSp_ne K (SpanBasisW.beta K.CH) hq
    have n₃ := bSp_ne K (SpanBasisW.half K.CH) hq
    have n₄ := bSp_ne K (SpanBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (SpanBasisW.exec K.CH hw (x₁.comap (bSp K)) a₂ a₃ a₄
    (by show VecListAt w x₁.mem (x₁.regs (bSp K (SpanBasisW.pv K.CH))) _ f
        rw [a₁, em₁]; exact hL)
    hfit)
    renamed (bSp_injective K) with y₁ ⟨⟨hSB₁, -, -, hF0₁, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (bSp K (SpanBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSp K (SpanBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hSB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSp_ne K j hq).trans (g₁ q hq)
  wram_exec [hPS, hF₁r]
  refine ⟨by wram_simp; exact hSB₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Glue2W

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- The descent core (`DescW`). -/
def descC (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bD K DescW.pB) sB)) <| .seq (.op (.copy (bD K DescW.ps1) ps1)) <|
  .seq (.op (.copy (bD K DescW.ps2) ps2)) <| .seq (.op (.copy (bD K DescW.pr) rr)) <|
  .seq (.op (.copy (bD K DescW.pgs) gg)) <| .seq (.op (.copy (bD K DescW.pcx) rC)) <|
  .seq (.op (.copy (bD K DescW.nn) nn)) <| .seq (.op (.copy (bD K DescW.nn') nn')) <|
  .seq (.op (.copy (bD K DescW.beta) beta)) <| .seq (.op (.copy (bD K DescW.half) half)) <|
  .seq (.op (.copy (bD K DescW.frontier) frontier)) <|
  .seq (DescW.program.rename (bD K)) <|
  .seq (.op (.copy rep (bD K DescW.rrep))) <| .seq (.op (.copy gl (bD K DescW.Lp))) <|
  .op (.copy frontier (bD K DescW.frontier))

set_option maxHeartbeats 4000000 in
/-- **The descent core on the word RAM** (`DescW`, on the registers of this file). -/
theorem descC_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40))
    {n n' : ℕ} {C₁ C₂ : CosetF n n'} {B : List (Vec n)} {r : Fin (C₁.d + C₂.d) → Vec (n' + n')}
    {gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)} {f bS βr βs βh : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hB : VecListAt w x.mem (x.regs sB) B.get f)
    (hs1 : VecListAt w x.mem (x.regs ps1) C₁.src f) (hs2 : VecListAt w x.mem (x.regs ps2) C₂.src f)
    (hr : VecListAt w x.mem (x.regs rr) r f) (hgs : GLListAt w x.mem (x.regs gg) gs f)
    (hcx : CosetAt w x.mem (x.regs rC) (extProd C₁ C₂) f) (hn : x.regs nn = n)
    (hn' : x.regs nn' = n')
    (hSb : ∀ k l, (Fin.append C₁.src C₂.src k l).num.natAbs ≤ 2 ^ bS ∧
      (Fin.append C₁.src C₂.src k l).den ≤ 2 ^ bS)
    (hBb : ∀ j l, (B.get j l).num.natAbs ≤ 2 ^ bS ∧ (B.get j l).den ≤ 2 ^ bS)
    (hrb : ∀ k l, ratBits (r k l) ≤ βr)
    (hsb : ∀ k j, ratBits ((extProd C₁ C₂).src k j) ≤ βs)
    (hhb : ∀ h ∈ gs, ∀ k i, ratBits (h.1 k i : ℚ) ≤ βh)
    (hfit : Fits w (f + DescW.alloc n n' C₁.d C₂.d B.length gs.length bS βr βs βh)) :
    ∃ y, ExecWithin w (descC K) x y
        (DescW.time n n' C₁.d C₂.d B.length gs.length bS βr βs βh + 20) ∧
      VecListAt w y.mem (y.regs rep) (fun j => glueApply C₁ C₂ (fun k => extAdd (r k)) (B.get j))
        (y.regs frontier) ∧
      GLListAt w y.mem (y.regs gl) (gs.filterMap fun h => relGL B.get (descSrcF C₁ C₂ B h))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + DescW.alloc n n' C₁.d C₂.d B.length gs.length bS βr βs βh ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ rep → j ≠ gl → j ≠ frontier →
        y.regs j = x.regs j := by
  have o₁ : ∀ i, bD K i ≠ sB := fun i => bD_ne K i (by simp)
  have o₂ : ∀ i, bD K i ≠ ps1 := fun i => bD_ne K i (by simp)
  have o₃ : ∀ i, bD K i ≠ ps2 := fun i => bD_ne K i (by simp)
  have o₄ : ∀ i, bD K i ≠ rr := fun i => bD_ne K i (by simp)
  have o₅ : ∀ i, bD K i ≠ gg := fun i => bD_ne K i (by simp)
  have o₆ : ∀ i, bD K i ≠ rC := fun i => bD_ne K i (by simp)
  have o₇ : ∀ i, bD K i ≠ nn := fun i => bD_ne K i (by simp)
  have o₈ : ∀ i, bD K i ≠ nn' := fun i => bD_ne K i (by simp)
  have o₉ : ∀ i, bD K i ≠ beta := fun i => bD_ne K i (by simp)
  have o₁₀ : ∀ i, bD K i ≠ half := fun i => bD_ne K i (by simp)
  have o₁₁ : ∀ i, bD K i ≠ frontier := fun i => bD_ne K i (by simp)
  have o₁₂ : ∀ i, bD K i ≠ rep := fun i => bD_ne K i (by simp)
  have o₁₃ : ∀ i, bD K i ≠ gl := fun i => bD_ne K i (by simp)
  have hinj := bD_injective K
  unfold descC
  wram_exec [hbeta, hhalf, hf, hn, hn']
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bD_ne K DescW.pB hq
    have m₂ := bD_ne K DescW.ps1 hq
    have m₃ := bD_ne K DescW.ps2 hq
    have m₄ := bD_ne K DescW.pr hq
    have m₅ := bD_ne K DescW.pgs hq
    have m₆ := bD_ne K DescW.pcx hq
    have m₇ := bD_ne K DescW.nn hq
    have m₈ := bD_ne K DescW.nn' hq
    have m₉ := bD_ne K DescW.beta hq
    have m₁₀ := bD_ne K DescW.half hq
    have m₁₁ := bD_ne K DescW.frontier hq
    subst hx₁; wram_simp
  wram_call (DescW.exec hw (x₁.comap (bD K)) (C₁ := C₁) (C₂ := C₂) (B := B) (r := r) (gs := gs)
      (f := f) (bS := bS) (βr := βr) (βs := βs) (βh := βh)
      (by show x₁.regs (bD K DescW.beta) = radix w; subst hx₁; wram_simp)
      (by show x₁.regs (bD K DescW.half) = w / 2; subst hx₁; wram_simp)
      (by show x₁.regs (bD K DescW.frontier) = f; subst hx₁; wram_simp)
      (by show VecListAt w x₁.mem (x₁.regs (bD K DescW.pB)) _ f
          rw [show x₁.regs (bD K DescW.pB) = x.regs sB by subst hx₁; wram_simp, em₁]; exact hB)
      (by show VecListAt w x₁.mem (x₁.regs (bD K DescW.ps1)) _ f
          rw [show x₁.regs (bD K DescW.ps1) = x.regs ps1 by subst hx₁; wram_simp, em₁]; exact hs1)
      (by show VecListAt w x₁.mem (x₁.regs (bD K DescW.ps2)) _ f
          rw [show x₁.regs (bD K DescW.ps2) = x.regs ps2 by subst hx₁; wram_simp, em₁]; exact hs2)
      (by show VecListAt w x₁.mem (x₁.regs (bD K DescW.pr)) _ f
          rw [show x₁.regs (bD K DescW.pr) = x.regs rr by subst hx₁; wram_simp, em₁]; exact hr)
      (by show GLListAt w x₁.mem (x₁.regs (bD K DescW.pgs)) _ f
          rw [show x₁.regs (bD K DescW.pgs) = x.regs gg by subst hx₁; wram_simp, em₁]; exact hgs)
      (by show CosetAt w x₁.mem (x₁.regs (bD K DescW.pcx)) _ f
          rw [show x₁.regs (bD K DescW.pcx) = x.regs rC by subst hx₁; wram_simp, em₁]; exact hcx)
      (by show x₁.regs (bD K DescW.nn) = n; subst hx₁; wram_simp)
      (by show x₁.regs (bD K DescW.nn') = n'; subst hx₁; wram_simp)
      hSb hBb hrb hsb hhb hfit)
    renamed (bD_injective K) with y₁ ⟨⟨hrep₁, hgl₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨R1, hR1⟩ : ∃ p, y₁.regs (bD K DescW.rrep) = p := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ p, y₁.regs (bD K DescW.Lp) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bD K DescW.frontier) = F := ⟨_, rfl⟩
  rw [hR1, hF₁] at hrep₁
  rw [hR2, hF₁] at hgl₁
  rw [hF₁] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bD_ne K j hq).trans (g₁ q hq)
  wram_exec [hR1, hR2, hF₁]
  refine ⟨by wram_simp; exact hrep₁, by wram_simp; exact hgl₁, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ => by wram_simp; exact hfr₁ j hj⟩

/-- The pruning of the descended generators (`MatPruneW`). -/
def pruneC (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) :=
  .seq (.op (.copy (bM K (MatPruneW.pl (C := K.MC))) gl)) <|
  .seq (.op (.copy (bM K (MatPruneW.beta (C := K.MC))) beta)) <|
  .seq (.op (.copy (bM K (MatPruneW.half (C := K.MC))) half)) <|
  .seq (.op (.copy (bM K (MatPruneW.frontier (C := K.MC))) frontier)) <|
  .seq ((MatPruneW.program K.MC).rename (bM K)) <|
  .seq (.op (.copy gp (bM K (MatPruneW.res (C := K.MC))))) <|
  .op (.copy frontier (bM K (MatPruneW.frontier (C := K.MC))))

/-- **The pruning on the word RAM** (`MatPruneW`, on the registers of this file). -/
theorem pruneC_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40))
    {d : ℕ} {S : List (GL (Fin d) ℤ)} {f L : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hS : GLListAt w x.mem (x.regs gl) S f)
    (hL : ∀ h ∈ S, ∀ i j, digitLen w (h.1 i j).natAbs ≤ L)
    (hfit : Fits w (f + MatPruneW.alloc K.MC S.length d)) :
    ∃ y, ExecWithin w (pruneC K) x y (MatPruneW.time K.MC S.length d L + 10) ∧
      GLListAt w y.mem (y.regs gp) (matPrune MO [] S) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + MatPruneW.alloc K.MC S.length d ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 40), zone K ≤ (j : ℕ) → j ≠ gp → j ≠ frontier → y.regs j = x.regs j := by
  have o₁ : ∀ i, bM K i ≠ gl := fun i => bM_ne K i (by simp)
  have o₂ : ∀ i, bM K i ≠ beta := fun i => bM_ne K i (by simp)
  have o₃ : ∀ i, bM K i ≠ half := fun i => bM_ne K i (by simp)
  have o₄ : ∀ i, bM K i ≠ frontier := fun i => bM_ne K i (by simp)
  have o₅ : ∀ i, bM K i ≠ gp := fun i => bM_ne K i (by simp)
  have hinj := bM_injective K
  have u₁ : ((MatPruneW.pl (C := K.MC) : Fin (K.MC.r + 72)) : ℕ) = K.MC.r + 58 := rfl
  have u₂ : ((MatPruneW.beta (C := K.MC) : Fin (K.MC.r + 72)) : ℕ) = K.MC.r + 59 := rfl
  have u₃ : ((MatPruneW.half (C := K.MC) : Fin (K.MC.r + 72)) : ℕ) = K.MC.r + 60 := rfl
  have u₄ : ((MatPruneW.frontier (C := K.MC) : Fin (K.MC.r + 72)) : ℕ) = K.MC.r + 61 := rfl
  have u₅ : ((MatPruneW.res (C := K.MC) : Fin (K.MC.r + 72)) : ℕ) = K.MC.r + 62 := rfl
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs gl = p := ⟨_, rfl⟩
  rw [hPL] at hS
  unfold pruneC
  wram_exec [hPL, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bM_ne K (MatPruneW.pl (C := K.MC)) hq
    have n₂ := bM_ne K (MatPruneW.beta (C := K.MC)) hq
    have n₃ := bM_ne K (MatPruneW.half (C := K.MC)) hq
    have n₄ := bM_ne K (MatPruneW.frontier (C := K.MC)) hq
    subst hx₁; wram_simp
  wram_call (MatPruneW.exec K.MC hw (x₁.comap (bM K)) (S := S) (f := f) (L := L)
    (by show x₁.regs (bM K (MatPruneW.beta (C := K.MC))) = radix w; subst hx₁; wram_simp)
    (by show x₁.regs (bM K (MatPruneW.half (C := K.MC))) = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs (bM K (MatPruneW.frontier (C := K.MC))) = f; subst hx₁; wram_simp)
    (by show GLListAt w x₁.mem (x₁.regs (bM K (MatPruneW.pl (C := K.MC)))) S f
        rw [show x₁.regs (bM K (MatPruneW.pl (C := K.MC))) = PL by subst hx₁; wram_simp, em₁]
        exact hS)
    hL hfit)
    renamed (bM_injective K) with y₁ ⟨⟨hres₁, hGL₁, hF0₁, hF1₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bM K (MatPruneW.frontier (C := K.MC))) = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs (bM K (MatPruneW.res (C := K.MC))) = f := hres₁
  have hGL₁' : GLListAt w y₁.mem f (matPrune MO [] S) F₁ := by rw [← hF₁]; exact hGL₁
  have hF0₁' : f + 1 + S.length ≤ F₁ := by rw [← hF₁]; exact hF0₁
  have hF1₁' : F₁ ≤ f + MatPruneW.alloc K.MC S.length d := by rw [← hF₁]; exact hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bM_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp; exact hGL₁', by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Glue2W

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-! #### The surviving coset: descent onto the integral basis of the glued points -/

/-- The integral basis `spanBasis (P₁ ++ P₂)` over which the glued coset is described. -/
abbrev gBasis (HO : SquareHNFOracle) {n : ℕ} (P₁ P₂ : List (Vec n)) : List (Vec n) :=
  spanBasis (LatticeCoW.hermiteOf HO) (P₁ ++ P₂)

/-- The descended generators before pruning. -/
abbrev descGens (HO : SquareHNFOracle) {n n' : ℕ} (P₁ P₂ : List (Vec n)) (C₁ C₂ : CosetF n n')
    (gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)) : List (GL (Fin (gBasis HO P₁ P₂).length) ℤ) :=
  gs.filterMap fun h => relGL (gBasis HO P₁ P₂).get (descSrcF C₁ C₂ (gBasis HO P₁ P₂) h)

/-- The bit bound of the source bases of both pieces and of the integral basis. -/
def baseBits (HO : SquareHNFOracle) {n n' : ℕ} (P₁ P₂ : List (Vec n)) (C₁ C₂ : CosetF n n') :
    ℕ :=
  max (bitsVecs (Fin.append C₁.src C₂.src)) (bitsPts (gBasis HO P₁ P₂))

/-- The instruction bound of the descent of a surviving coset `p = (r, gs)`. -/
def someTime (K : GlueCodes PF MO HO) {n n' : ℕ} (P₁ P₂ : List (Vec n)) (C₁ C₂ : CosetF n n')
    (p : (Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)) : ℕ :=
  VecCatW.time P₁.length P₂.length + SpanBasisW.time K.CH (P₁ ++ P₂) +
    DescW.time n n' C₁.d C₂.d (gBasis HO P₁ P₂).length p.2.length (baseBits HO P₁ P₂ C₁ C₂)
      (bitsVecs p.1) (bitsVecs (extProd C₁ C₂).src) (bitsGLs p.2) +
    MatPruneW.time K.MC (descGens HO P₁ P₂ C₁ C₂ p.2).length (gBasis HO P₁ P₂).length
      (bitsGLs (descGens HO P₁ P₂ C₁ C₂ p.2)) + 100

/-- The cell bound of the descent of a surviving coset `p = (r, gs)`. -/
def someAlloc (K : GlueCodes PF MO HO) {n n' : ℕ} (P₁ P₂ : List (Vec n)) (C₁ C₂ : CosetF n n')
    (p : (Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)) : ℕ :=
  VecCatW.alloc P₁.length P₂.length + SpanBasisW.alloc K.CH (P₁ ++ P₂) +
    DescW.alloc n n' C₁.d C₂.d (gBasis HO P₁ P₂).length p.2.length (baseBits HO P₁ P₂ C₁ C₂)
      (bitsVecs p.1) (bitsVecs (extProd C₁ C₂).src) (bitsGLs p.2) +
    MatPruneW.alloc K.MC (descGens HO P₁ P₂ C₁ C₂ p.2).length (gBasis HO P₁ P₂).length

/-- The descent of a surviving coset `(r, gs)` (pointers in the cells `pfo + 1`, `pfo + 2`): the
integral basis of `P₁ ++ P₂`, the descent core and the pruning. -/
def someB (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) := ram[
  ta ← pfo + one; rr ← *ta; ta ← pfo + two; gg ← *ta;
  ta ← pc1 + one; ps1 ← *ta; ta ← pc2 + one; ps2 ← *ta; nn ← *pg; nn' ← *pg';
  ⟪catC K⟫; ⟪spanC K⟫; ⟪descC K⟫; ⟪pruneC K⟫ ]

set_option maxHeartbeats 8000000 in
/-- **The descent of a surviving coset on the word RAM**: the integral basis `B` of `P₁ ++ P₂`,
the images `a' ((f₁ ⊕ f₂) z)` of its vectors and the pruned descended generators. -/
theorem someB_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (y : Data (zone K + 40))
    {n n' : ℕ} {P₁ P₂ : List (Vec n)} {C₁ C₂ : CosetF n n'}
    {p : (Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)} {F : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (htwo : y.regs two = 2)
    (hn : y.mem (y.regs pg) = n) (hn' : y.mem (y.regs pg') = n')
    (h₁ : VecListAt w y.mem (y.regs p1) P₁.get F) (h₂ : VecListAt w y.mem (y.regs p2) P₂.get F)
    (hC₁ : CosetAt w y.mem (y.regs pc1) C₁ F) (hC₂ : CosetAt w y.mem (y.regs pc2) C₂ F)
    (hcx : CosetAt w y.mem (y.regs rC) (extProd C₁ C₂) F) (hpf : y.regs pfo + 3 ≤ F)
    (hr : VecListAt w y.mem (y.mem (y.regs pfo + 1)) p.1 F)
    (hgs : GLListAt w y.mem (y.mem (y.regs pfo + 2)) p.2 F)
    (hfit : Fits w (F + someAlloc K P₁ P₂ C₁ C₂ p)) :
    ∃ z, ExecWithin w (someB K) y z (someTime K P₁ P₂ C₁ C₂ p) ∧
      VecListAt w z.mem (z.regs sB) (gBasis HO P₁ P₂).get (z.regs frontier) ∧
      VecListAt w z.mem (z.regs rep)
        (fun j => glueApply C₁ C₂ (fun k => extAdd (p.1 k)) ((gBasis HO P₁ P₂).get j))
        (z.regs frontier) ∧
      GLListAt w z.mem (z.regs gp) (matPrune MO [] (descGens HO P₁ P₂ C₁ C₂ p.2))
        (z.regs frontier) ∧
      z.regs one = 1 ∧ F ≤ z.regs frontier ∧ z.regs frontier ≤ F + someAlloc K P₁ P₂ C₁ C₂ p ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 10 → q ≠ frontier →
        z.regs q = y.regs q := by
  obtain ⟨Pf, hPf⟩ : ∃ a, y.regs pfo = a := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ a, y.regs pc1 = a := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ a, y.regs pc2 = a := ⟨_, rfl⟩
  obtain ⟨Qg, hQg⟩ : ∃ a, y.regs pg = a := ⟨_, rfl⟩
  obtain ⟨Qg', hQg'⟩ : ∃ a, y.regs pg' = a := ⟨_, rfl⟩
  rw [hPf] at hpf hr hgs
  rw [hQ1] at hC₁
  rw [hQ2] at hC₂
  rw [hQg] at hn
  rw [hQg'] at hn'
  have hc1 : Q1 + 4 ≤ F := hC₁.1
  have hc2 : Q2 + 4 ≤ F := hC₂.1
  have hs1 : VecListAt w y.mem (y.mem (Q1 + 1)) C₁.src F := hC₁.2.2.1
  have hs2 : VecListAt w y.mem (y.mem (Q2 + 1)) C₂.src F := hC₂.2.2.1
  obtain ⟨A₁, hA₁⟩ : ∃ A, VecCatW.alloc P₁.length P₂.length = A := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, SpanBasisW.alloc K.CH (P₁ ++ P₂) = A := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, DescW.alloc n n' C₁.d C₂.d (gBasis HO P₁ P₂).length p.2.length
      (baseBits HO P₁ P₂ C₁ C₂) (bitsVecs p.1) (bitsVecs (extProd C₁ C₂).src) (bitsGLs p.2) = A :=
    ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A, MatPruneW.alloc K.MC (descGens HO P₁ P₂ C₁ C₂ p.2).length
      (gBasis HO P₁ P₂).length = A := ⟨_, rfl⟩
  have hal : someAlloc K P₁ P₂ C₁ C₂ p = A₁ + A₂ + A₃ + A₄ := by
    rw [← hA₁, ← hA₂, ← hA₃, ← hA₄]; rfl
  obtain ⟨T₁, hT₁⟩ : ∃ T, VecCatW.time P₁.length P₂.length = T := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, SpanBasisW.time K.CH (P₁ ++ P₂) = T := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ T, DescW.time n n' C₁.d C₂.d (gBasis HO P₁ P₂).length p.2.length
      (baseBits HO P₁ P₂ C₁ C₂) (bitsVecs p.1) (bitsVecs (extProd C₁ C₂).src) (bitsGLs p.2) = T :=
    ⟨_, rfl⟩
  obtain ⟨T₄, hT₄⟩ : ∃ T, MatPruneW.time K.MC (descGens HO P₁ P₂ C₁ C₂ p.2).length
      (gBasis HO P₁ P₂).length (bitsGLs (descGens HO P₁ P₂ C₁ C₂ p.2)) = T := ⟨_, rfl⟩
  have hti : someTime K P₁ P₂ C₁ C₂ p = T₁ + T₂ + T₃ + T₄ + 100 := by
    rw [← hT₁, ← hT₂, ← hT₃, ← hT₄]; rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have f₁ : Fits w (Pf + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (Pf + 2) := hfit.of_le (by omega)
  have f₃ : Fits w (Q1 + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (Q2 + 1) := hfit.of_le (by omega)
  -- 1. the pointers
  unfold someB
  wram_exec [hPf, hone, htwo, hQ1, hQ2, hQg, hQg']
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have a₁ : x₁.regs rr = y.mem (Pf + 1) := by subst hx₁; wram_simp
  have a₂ : x₁.regs gg = y.mem (Pf + 2) := by subst hx₁; wram_simp
  have a₃ : x₁.regs ps1 = y.mem (Q1 + 1) := by subst hx₁; wram_simp
  have a₄ : x₁.regs ps2 = y.mem (Q2 + 1) := by subst hx₁; wram_simp
  have a₅ : x₁.regs nn = n := by subst hx₁; wram_simp; exact hn
  have a₆ : x₁.regs nn' = n' := by subst hx₁; wram_simp; exact hn'
  have a₇ : x₁.regs one = 1 := by subst hx₁; wram_simp; exact hone
  have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 23 →
      x₁.regs q = y.regs q := by
    intro q hq hq'
    have e₁ : q ≠ ta := Fin.ne_of_val_ne (by simp; omega)
    have e₂ : q ≠ rr := Fin.ne_of_val_ne (by simp; omega)
    have e₃ : q ≠ gg := Fin.ne_of_val_ne (by simp; omega)
    have e₄ : q ≠ ps1 := Fin.ne_of_val_ne (by simp; omega)
    have e₅ : q ≠ ps2 := Fin.ne_of_val_ne (by simp; omega)
    have e₆ : q ≠ nn := Fin.ne_of_val_ne (by simp; omega)
    have e₇ : q ≠ nn' := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  -- 2. `P₁ ++ P₂`
  obtain ⟨y₃, hy₃, hcat₃, hfr₃, hm₃, hr₃⟩ := catC_exec K hw x₁ (P₁ := P₁) (P₂ := P₂) (f := F)
    (by rw [g₁ frontier (by simp) (by simp), hF])
    (by rw [g₁ p1 (by simp) (by simp), em₁]; exact h₁)
    (by rw [g₁ p2 (by simp) (by simp), em₁]; exact h₂) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  rw [hA₁] at hfr₃
  -- 3. the integral basis
  wram_exec
  obtain ⟨y₄, hy₄, hsb₄, hF0₄, hF1₄, hm₄, hr₄⟩ := spanC_exec K hw y₃ (L := P₁ ++ P₂)
    (f := F + A₁)
    (by rw [hr₃ beta (by simp) (by simp) (by simp), g₁ beta (by simp) (by simp), hbeta])
    (by rw [hr₃ half (by simp) (by simp) (by simp), g₁ half (by simp) (by simp), hhalf])
    hfr₃ (by rw [← hfr₃]; exact hcat₃) (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄] at hsb₄ hF0₄ hF1₄
  have I₄ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → q ≠ cat → q ≠ sB → q ≠ frontier →
      y₄.regs q = x₁.regs q := fun q hq e₁ e₂ e₃ => by rw [hr₄ q hq e₂ e₃, hr₃ q hq e₁ e₃]
  have m₄ : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by
    rw [hm₄ a (by omega), hm₃ a ha, em₁]
  -- 4. the descent core
  have v₁ : VecListAt w y₄.mem (y₄.regs ps1) C₁.src F₄ := by
    rw [I₄ ps1 (by simp) (by simp) (by simp) (by simp), a₃]
    exact Proj.vecListAt_mono (hs1.mono_mem m₄) (by omega)
  have v₂ : VecListAt w y₄.mem (y₄.regs ps2) C₂.src F₄ := by
    rw [I₄ ps2 (by simp) (by simp) (by simp) (by simp), a₄]
    exact Proj.vecListAt_mono (hs2.mono_mem m₄) (by omega)
  have v₃ : VecListAt w y₄.mem (y₄.regs rr) p.1 F₄ := by
    rw [I₄ rr (by simp) (by simp) (by simp) (by simp), a₁]
    exact Proj.vecListAt_mono (hr.mono_mem m₄) (by omega)
  have v₄ : GLListAt w y₄.mem (y₄.regs gg) p.2 F₄ := by
    rw [I₄ gg (by simp) (by simp) (by simp) (by simp), a₂]
    exact (hgs.mono_mem m₄).mono (by omega)
  have v₅ : CosetAt w y₄.mem (y₄.regs rC) (extProd C₁ C₂) F₄ := by
    rw [I₄ rC (by simp) (by simp) (by simp) (by simp), g₁ rC (by simp) (by simp)]
    exact (hcx.mono_mem m₄).mono (by omega)
  have hβ₄ : y₄.regs beta = radix w := by
    rw [I₄ beta (by simp) (by simp) (by simp) (by simp), g₁ beta (by simp) (by simp), hbeta]
  have hh₄ : y₄.regs half = w / 2 := by
    rw [I₄ half (by simp) (by simp) (by simp) (by simp), g₁ half (by simp) (by simp), hhalf]
  wram_exec
  obtain ⟨y₅, hy₅, hrep₅, hgl₅, hF0₅, hF1₅, hm₅, hr₅⟩ := descC_exec K hw y₄ (C₁ := C₁)
    (C₂ := C₂) (B := gBasis HO P₁ P₂) (r := p.1) (gs := p.2) (f := F₄)
    (bS := baseBits HO P₁ P₂ C₁ C₂) (βr := bitsVecs p.1) (βs := bitsVecs (extProd C₁ C₂).src)
    (βh := bitsGLs p.2) hβ₄ hh₄ hF₄ hsb₄ v₁ v₂ v₃ v₄ v₅
    (by rw [I₄ nn (by simp) (by simp) (by simp) (by simp), a₅])
    (by rw [I₄ nn' (by simp) (by simp) (by simp) (by simp), a₆])
    (fun k l => CosetOps.num_den_le_of_ratBits
      ((ratBits_le_bitsVecs (Fin.append C₁.src C₂.src) k l).trans (le_max_left _ _)))
    (fun j l => CosetOps.num_den_le_of_ratBits
      ((ratBits_le_bitsVecs (gBasis HO P₁ P₂).get j l).trans (le_max_right _ _)))
    (fun k l => ratBits_le_bitsVecs p.1 k l)
    (fun k j => ratBits_le_bitsVecs (extProd C₁ C₂).src k j)
    (fun h hh k i => ratBits_le_bitsGLs hh k i)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨F₅, hF₅⟩ : ∃ F', y₅.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₅] at hrep₅ hgl₅ hF0₅ hF1₅
  -- 5. the pruning
  have hβ₅ : y₅.regs beta = radix w := by
    rw [hr₅ beta (by simp) (by simp) (by simp) (by simp), hβ₄]
  have hh₅ : y₅.regs half = w / 2 := by
    rw [hr₅ half (by simp) (by simp) (by simp) (by simp), hh₄]
  obtain ⟨y₆, hy₆, hgp₆, hF0₆, hF1₆, hm₆, hr₆⟩ := pruneC_exec K hw y₅
    (S := descGens HO P₁ P₂ C₁ C₂ p.2) (f := F₅) (L := bitsGLs (descGens HO P₁ P₂ C₁ C₂ p.2))
    hβ₅ hh₅ hF₅ hgl₅
    (fun h hh i j => (digitLen_le_ratBits_int hw _).trans (ratBits_le_bitsGLs hh i j))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₆ ?_
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₆] at hgp₆ hF0₆ hF1₆
  have m₆ : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a (by omega), hm₅ a ha]
  have R₆ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → q ≠ rep → q ≠ gl → q ≠ gp →
      q ≠ frontier → y₆.regs q = y₄.regs q := fun q hq e₁ e₂ e₃ e₄ => by
    rw [hr₆ q hq e₃ e₄, hr₅ q hq e₁ e₂ e₄]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [R₆ sB (by simp) (by simp) (by simp) (by simp) (by simp), hF₆]
    exact Proj.vecListAt_mono (hsb₄.mono_mem m₆) (by omega)
  · rw [hr₆ rep (by simp) (by simp) (by simp), hF₆]
    exact Proj.vecListAt_mono (hrep₅.mono_mem hm₆) (by omega)
  · rw [hF₆]; exact hgp₆
  · rw [R₆ one (by simp) (by simp) (by simp) (by simp) (by simp),
      I₄ one (by simp) (by simp) (by simp) (by simp), a₇]
  · rw [hF₆]; omega
  · rw [hF₆]; omega
  · intro a ha; rw [m₆ a (by omega), m₄ a ha]
  · intro q hq hq' hqf
    rw [R₆ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) hqf,
      I₄ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)) hqf,
      g₁ q hq (by omega)]

end Glue2W

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- A coset record written at the frontier `F`: the rank and the three pointers in the cells
`F, …, F + 3`, the `some` tag and the pointer to the record in the cells `F + 4`, `F + 5`. -/
theorem optCosetAt_of_cells {w : ℕ} {m m₀ : ℕ → ℕ} {F p f' : ℕ} {n n' : ℕ} {C : CosetF n n'}
    {Sv Rv Gv : ℕ} (hp : p = F + 4) (hf' : f' = F + 6) (hs : VecListAt w m₀ Sv C.src F)
    (hr : VecListAt w m₀ Rv C.rep F) (hg : GLListAt w m₀ Gv C.gens F)
    (hm : ∀ a < F, m a = m₀ a) (h0 : m F = C.d) (h1 : m (F + 1) = Sv) (h2 : m (F + 2) = Rv)
    (h3 : m (F + 3) = Gv) (h4 : m (F + 4) = 1) (h5 : m (F + 5) = F) :
    OptCosetAt w m p (some C) f' := by
  subst hp hf'
  refine ⟨by omega, h4, ?_⟩
  rw [show F + 4 + 1 = F + 5 from rfl, h5]
  refine ⟨by omega, h0, ?_, ?_, ?_⟩
  · rw [h1]; exact Proj.vecListAt_mono (hs.mono_mem hm) (by omega)
  · rw [h2]; exact Proj.vecListAt_mono (hr.mono_mem hm) (by omega)
  · rw [h3]; exact (hg.mono_mem hm).mono (by omega)

/-- The record of the glued coset (`CosetAt`) and its `some` cell (`OptCosetAt`). -/
def recordC (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) := ram[
  rcd ← frontier; ta ← *sB; *rcd ← ta; tb ← rcd + one; *tb ← sB; tb ← tb + one; *tb ← rep;
  tb ← tb + one; *tb ← gp; frontier ← tb + one;
  res ← frontier; *res ← one; tb ← res + one; *tb ← rcd; frontier ← tb + one ]

set_option maxHeartbeats 1000000 in
/-- **The record of a coset on the word RAM**: from its reference basis, representative images
and generators below the frontier `F`, the optional coset `some C` at `res`, within six cells. -/
theorem recordC_exec (K : GlueCodes PF MO HO) {w : ℕ} (y : Data (zone K + 40)) {n n' : ℕ}
    {C : CosetF n n'} {F : ℕ} (hF : y.regs frontier = F) (hone : y.regs one = 1)
    (hs : VecListAt w y.mem (y.regs sB) C.src F) (hr : VecListAt w y.mem (y.regs rep) C.rep F)
    (hg : GLListAt w y.mem (y.regs gp) C.gens F) (hfit : Fits w (F + 6)) :
    ∃ z, ExecWithin w (recordC K) y z 20 ∧
      OptCosetAt w z.mem (z.regs res) (some C) (z.regs frontier) ∧ z.regs frontier = F + 6 ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 10 → q ≠ frontier →
        z.regs q = y.regs q := by
  obtain ⟨Sv, hSv⟩ : ∃ a, y.regs sB = a := ⟨_, rfl⟩
  obtain ⟨Rv, hRv⟩ : ∃ a, y.regs rep = a := ⟨_, rfl⟩
  obtain ⟨Gv, hGv⟩ : ∃ a, y.regs gp = a := ⟨_, rfl⟩
  rw [hSv] at hs
  rw [hRv] at hr
  rw [hGv] at hg
  have hd : y.mem Sv = C.d := hs.2.1
  have f₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold recordC
  wram_exec [hF, hone, hSv, hRv, hGv, hd]
  refine ⟨optCosetAt_of_cells (F := F) (by wram_simp) (by wram_simp) hs hr hg
    (fun a ha => ?_) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp), by wram_simp, fun a ha => ?_, fun q hq hq' hqf => ?_⟩
  · have e₀ : a ≠ F := by omega
    have e₁ : a ≠ F + 1 := by omega
    have e₂ : a ≠ F + 1 + 1 := by omega
    have e₃ : a ≠ F + 1 + 1 + 1 := by omega
    have e₄ : a ≠ F + 1 + 1 + 1 + 1 := by omega
    have e₅ : a ≠ F + 1 + 1 + 1 + 1 + 1 := by omega
    wram_simp [e₀, e₁, e₂, e₃, e₄, e₅]
  · have e₀ : a ≠ F := by omega
    have e₁ : a ≠ F + 1 := by omega
    have e₂ : a ≠ F + 1 + 1 := by omega
    have e₃ : a ≠ F + 1 + 1 + 1 := by omega
    have e₄ : a ≠ F + 1 + 1 + 1 + 1 := by omega
    have e₅ : a ≠ F + 1 + 1 + 1 + 1 + 1 := by omega
    wram_simp [e₀, e₁, e₂, e₃, e₄, e₅]
  · have e₁ : q ≠ rcd := Fin.ne_of_val_ne (by simp; omega)
    have e₂ : q ≠ ta := Fin.ne_of_val_ne (by simp; omega)
    have e₃ : q ≠ tb := Fin.ne_of_val_ne (by simp; omega)
    have e₄ : q ≠ res := Fin.ne_of_val_ne (by simp; omega)
    wram_simp

/-- The `none` cell (`OptCosetAt`). -/
def noneB (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) := ram[
  res ← frontier; *res ← zero; frontier ← res + two ]

/-- **The empty coset on the word RAM**: the optional coset `none` at `res`, within two cells. -/
theorem noneB_exec (K : GlueCodes PF MO HO) {w : ℕ} (y : Data (zone K + 40)) {n n' F : ℕ}
    (hF : y.regs frontier = F) (hzero : y.regs zero = 0) (htwo : y.regs two = 2)
    (hfit : Fits w (F + 2)) :
    ∃ z, ExecWithin w (noneB K) y z 5 ∧
      OptCosetAt w z.mem (z.regs res) (none : Option (CosetF n n')) (z.regs frontier) ∧
      z.regs frontier = F + 2 ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 10 → q ≠ frontier →
        z.regs q = y.regs q := by
  unfold noneB
  wram_exec [hF, hzero, htwo]
  refine ⟨⟨by wram_simp; exact le_refl F, by wram_simp⟩, by wram_simp, fun a ha => ?_,
    fun q hq hq' hqf => ?_⟩
  · have e₀ : a ≠ F := by omega
    wram_simp [e₀]
  · have e₁ : q ≠ res := Fin.ne_of_val_ne (by simp; omega)
    wram_simp

end Glue2W

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- The instruction bound after the point filter, for its output `o`. -/
def tailTime (K : GlueCodes PF MO HO) {n n' : ℕ} (P₁ P₂ : List (Vec n)) (C₁ C₂ : CosetF n n') :
    Option ((Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)) → ℕ
  | none => 20
  | some p => someTime K P₁ P₂ C₁ C₂ p + 40

/-- The cell bound after the point filter, for its output `o`. -/
def tailAlloc (K : GlueCodes PF MO HO) {n n' : ℕ} (P₁ P₂ : List (Vec n)) (C₁ C₂ : CosetF n n') :
    Option ((Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)) → ℕ
  | none => 2
  | some p => someAlloc K P₁ P₂ C₁ C₂ p + 6

/-- After the point filter: the empty coset, or the descent of the surviving coset. -/
def tail (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) := ram[
  one ← #1; two ← #2; zero ← #0; ta ← *pfo;
  if zero < ta then [ ⟪someB K⟫; ⟪recordC K⟫ ] else [ ⟪noneB K⟫ ] ]

set_option maxHeartbeats 4000000 in
/-- **After the point filter on the word RAM**: from the output `o` of the point filter at `pfo`,
the optional coset `o.map (descendF …)` at `res`. -/
theorem tail_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (y : Data (zone K + 40))
    {n n' : ℕ} {P₁ P₂ : List (Vec n)} {C₁ C₂ : CosetF n n'}
    {o : Option ((Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ))} {F : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hn : y.mem (y.regs pg) = n) (hn' : y.mem (y.regs pg') = n')
    (h₁ : VecListAt w y.mem (y.regs p1) P₁.get F) (h₂ : VecListAt w y.mem (y.regs p2) P₂.get F)
    (hC₁ : CosetAt w y.mem (y.regs pc1) C₁ F) (hC₂ : CosetAt w y.mem (y.regs pc2) C₂ F)
    (hcx : CosetAt w y.mem (y.regs rC) (extProd C₁ C₂) F)
    (ho : ShellCoW.OptRepGensAt w y.mem (y.regs pfo) o F)
    (hfit : Fits w (F + tailAlloc K P₁ P₂ C₁ C₂ o)) :
    ∃ z, ExecWithin w (tail K) y z (tailTime K P₁ P₂ C₁ C₂ o) ∧
      OptCosetAt w z.mem (z.regs res)
        (o.map fun p => descendF MO C₁ C₂ (gBasis HO P₁ P₂) p.1 p.2) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + tailAlloc K P₁ P₂ C₁ C₂ o ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 10 → q ≠ frontier →
        z.regs q = y.regs q := by
  obtain ⟨Pf, hPf⟩ : ∃ a, y.regs pfo = a := ⟨_, rfl⟩
  rw [hPf] at ho
  have c₂ : Fits w 2 := (fits_self w).of_le hw
  have c₁ : Fits w 1 := fits_one (by omega)
  have c₀ : Fits w 0 := c₁.of_le (by omega)
  cases o with
  | none =>
    obtain ⟨-, h0m⟩ := ho
    have hta : tailAlloc K P₁ P₂ C₁ C₂ none = 2 := rfl
    have htt : tailTime K P₁ P₂ C₁ C₂ none = 20 := rfl
    rw [hta] at hfit ⊢
    rw [htt]
    unfold tail
    wram_exec [hPf, h0m]
    refine WP.name fun x₁ hx₁ => ?_
    have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 25 →
        x₁.regs q = y.regs q := by
      intro q hq hq'
      have e₁ : q ≠ one := Fin.ne_of_val_ne (by simp; omega)
      have e₂ : q ≠ two := Fin.ne_of_val_ne (by simp; omega)
      have e₃ : q ≠ zero := Fin.ne_of_val_ne (by simp; omega)
      have e₄ : q ≠ ta := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁; wram_simp
    obtain ⟨z, hz, hres, hfr, hm, hrg⟩ := noneB_exec K x₁ (n := n) (n' := n') (F := F)
      (by rw [g₁ frontier (by simp) (by simp), hF]) (by subst hx₁; wram_simp)
      (by subst hx₁; wram_simp) hfit
    refine WP.of_execWithin hz ?_
    refine ⟨by omega, hres, by omega, by omega, fun a ha => by rw [hm a ha]; subst hx₁; rfl,
      fun q hq hq' hqf => by rw [hrg q hq hq' hqf, g₁ q hq (by omega)]⟩
  | some p =>
    obtain ⟨hp, h1m, hr, hgs⟩ := ho
    have hta : tailAlloc K P₁ P₂ C₁ C₂ (some p) = someAlloc K P₁ P₂ C₁ C₂ p + 6 := rfl
    have htt : tailTime K P₁ P₂ C₁ C₂ (some p) = someTime K P₁ P₂ C₁ C₂ p + 40 := rfl
    rw [hta] at hfit ⊢
    rw [htt]
    unfold tail
    wram_exec [hPf, h1m]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
    have g₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 25 →
        x₁.regs q = y.regs q := by
      intro q hq hq'
      have e₁ : q ≠ one := Fin.ne_of_val_ne (by simp; omega)
      have e₂ : q ≠ two := Fin.ne_of_val_ne (by simp; omega)
      have e₃ : q ≠ zero := Fin.ne_of_val_ne (by simp; omega)
      have e₄ : q ≠ ta := Fin.ne_of_val_ne (by simp; omega)
      subst hx₁; wram_simp
    obtain ⟨y₂, hy₂, hsb₂, hrep₂, hgp₂, hone₂, hF0₂, hF1₂, hm₂, hr₂⟩ := someB_exec K hw x₁
      (P₁ := P₁) (P₂ := P₂) (C₁ := C₁) (C₂ := C₂) (p := p) (F := F)
      (by rw [g₁ beta (by simp) (by simp), hbeta]) (by rw [g₁ half (by simp) (by simp), hhalf])
      (by rw [g₁ frontier (by simp) (by simp), hF]) (by subst hx₁; wram_simp)
      (by subst hx₁; wram_simp)
      (by rw [g₁ pg (by simp) (by simp), em₁, hn])
      (by rw [g₁ pg' (by simp) (by simp), em₁, hn'])
      (by rw [g₁ p1 (by simp) (by simp), em₁]; exact h₁)
      (by rw [g₁ p2 (by simp) (by simp), em₁]; exact h₂)
      (by rw [g₁ pc1 (by simp) (by simp), em₁]; exact hC₁)
      (by rw [g₁ pc2 (by simp) (by simp), em₁]; exact hC₂)
      (by rw [g₁ rC (by simp) (by simp), em₁]; exact hcx)
      (by rw [g₁ pfo (by simp) (by simp), hPf]; exact hp)
      (by rw [g₁ pfo (by simp) (by simp), hPf, em₁]; exact hr)
      (by rw [g₁ pfo (by simp) (by simp), hPf, em₁]; exact hgs)
      (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ?_
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
    rw [hF₂] at hsb₂ hrep₂ hgp₂ hF0₂ hF1₂
    obtain ⟨z, hz, hres, hfr, hm, hrg⟩ := recordC_exec K y₂
      (C := descendF MO C₁ C₂ (gBasis HO P₁ P₂) p.1 p.2) (F := F₂) hF₂ hone₂ hsb₂ hrep₂ hgp₂
      (hfit.of_le (by omega))
    refine WP.of_execWithin hz ?_
    refine ⟨by omega, hres, by omega, by omega,
      fun a ha => by rw [hm a (by omega), hm₂ a ha, em₁],
      fun q hq hq' hqf => by rw [hrg q hq hq' hqf, hr₂ q hq hq' hqf, g₁ q hq (by omega)]⟩

/-- **Gluing two pieces** (`glue2F`, Lemma 5 for two pieces) on the word RAM: the external data
(`FrontW`), the point filter (Corollary 1, cited), and the descent of the surviving coset onto the
integral basis `spanBasis (P₁ ++ P₂)` (`DescW`, `MatPruneW`). -/
def program (K : GlueCodes PF MO HO) : Code .standard (zone K + 40) := ram[
  ⟪frontC K⟫; ⟪pfC K⟫; ⟪tail K⟫ ]

/-- The instruction bound of `glue2F` at the actual sizes and heights. -/
def time (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n'))
    (C₁ C₂ : CosetF n n') : ℕ :=
  frontTime G G' P₁ P₂ P₁' P₂' C₁ C₂ + pfTime K w G G' P₁ P₂ P₁' P₂' C₁ C₂ +
    tailTime K P₁ P₂ C₁ C₂ (PF.run (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂'))

/-- The cell bound of `glue2F` at the actual sizes and heights. -/
def alloc (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n'))
    (C₁ C₂ : CosetF n n') : ℕ :=
  frontAlloc G G' P₁ P₂ P₁' P₂' C₁ C₂ + pfAlloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ +
    tailAlloc K P₁ P₂ C₁ C₂ (PF.run (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂'))

set_option maxHeartbeats 4000000 in
/-- **Lemma 5 for two pieces on the word RAM** (refining `glue2F` exactly). For positive definite
`G`, `G'`, the inputs `G`, `G'`, `P₁`, `P₂`, `P₁'`, `P₂'`, `C₁`, `C₂` below the frontier `f`, the
program leaves `glue2F PF MO (hermiteOf HO) G G' P₁ P₂ P₁' P₂' C₁ C₂` at `res` (`OptCosetAt`),
within `time` instructions and `alloc` cells; memory below `f` and the input registers are
unchanged. -/
theorem exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 40)) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)}
    {P₁' P₂' : List (Vec n')} {C₁ C₂ : CosetF n n'} {f : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hG' : MatAt w x.mem (x.regs pg') G' f)
    (h₁ : VecListAt w x.mem (x.regs p1) P₁.get f) (h₂ : VecListAt w x.mem (x.regs p2) P₂.get f)
    (h₁' : VecListAt w x.mem (x.regs p1') P₁'.get f)
    (h₂' : VecListAt w x.mem (x.regs p2') P₂'.get f)
    (hC₁ : CosetAt w x.mem (x.regs pc1) C₁ f) (hC₂ : CosetAt w x.mem (x.regs pc2) C₂ f)
    (hfit : Fits w (f + alloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂)) :
    ∃ y, ExecWithin w (program K) x y (time K w G G' P₁ P₂ P₁' P₂' C₁ C₂) ∧
      OptCosetAt w y.mem (y.regs res)
        (glue2F PF MO (LatticeCoW.hermiteOf HO) G G' P₁ P₂ P₁' P₂' C₁ C₂) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 10 → q ≠ frontier →
        y.regs q = x.regs q := by
  obtain ⟨A₁, hA₁⟩ : ∃ A, frontAlloc G G' P₁ P₂ P₁' P₂' C₁ C₂ = A := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, pfAlloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ = A := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, tailAlloc K P₁ P₂ C₁ C₂ (PF.run (extGram G) (extGram G')
      (extProd C₁ C₂) (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂')) = A := ⟨_, rfl⟩
  have hal : alloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ = A₁ + A₂ + A₃ := by
    rw [← hA₁, ← hA₂, ← hA₃]; rfl
  obtain ⟨T₁, hT₁⟩ : ∃ T, frontTime G G' P₁ P₂ P₁' P₂' C₁ C₂ = T := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, pfTime K w G G' P₁ P₂ P₁' P₂' C₁ C₂ = T := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ T, tailTime K P₁ P₂ C₁ C₂ (PF.run (extGram G) (extGram G')
      (extProd C₁ C₂) (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂')) = T := ⟨_, rfl⟩
  have hti : time K w G G' P₁ P₂ P₁' P₂' C₁ C₂ = T₁ + T₂ + T₃ := by
    rw [← hT₁, ← hT₂, ← hT₃]; rfl
  rw [hal] at hfit ⊢
  rw [hti]
  unfold program
  wram_exec
  -- 1. the external data
  obtain ⟨y₁, hy₁, hG₁, hG₁', hC₁', hX₁, hY₁, hF0₁, hF1₁, hm₁, hr₁⟩ := frontC_exec K hw x hbeta
    hhalf hf hG hG' h₁ h₂ h₁' h₂' hC₁ hC₂ (hfit.of_le (by omega))
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hG₁ hG₁' hC₁' hX₁ hY₁ hF0₁ hF1₁
  have I₁ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 11 → q ≠ frontier →
      y₁.regs q = x.regs q := fun q hq hq' hqf =>
    hr₁ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) hqf
  have hβ₁ : y₁.regs beta = radix w := by rw [I₁ beta (by simp) (by simp) (by simp), hbeta]
  have hh₁ : y₁.regs half = w / 2 := by rw [I₁ half (by simp) (by simp) (by simp), hhalf]
  -- 2. the point filter
  wram_exec
  obtain ⟨y₂, hy₂, hO₂, hF0₂, hF1₂, hm₂, hr₂⟩ := pfC_exec K hw y₁ hGp hGp' hβ₁ hh₁ hF₁ hG₁ hG₁'
    hC₁' hX₁ hY₁ (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂] at hO₂ hF0₂ hF1₂
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]
  have I₂ : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 16 → q ≠ frontier →
      y₂.regs q = y₁.regs q := fun q hq hq' hqf =>
    hr₂ q hq (Fin.ne_of_val_ne (by simp; omega)) hqf
  have J : ∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 11 → q ≠ frontier →
      y₂.regs q = x.regs q := fun q hq hq' hqf => by
    rw [I₂ q hq (by omega) hqf, I₁ q hq hq' hqf]
  have hGlt : x.regs pg < f := by have := hG.1; omega
  have hGlt' : x.regs pg' < f := by have := hG'.1; omega
  -- 3. the descent of the surviving coset
  obtain ⟨z, hz, hres, hF0z, hF1z, hmz, hrz⟩ := tail_exec K hw y₂ (P₁ := P₁) (P₂ := P₂)
    (C₁ := C₁) (C₂ := C₂) (F := F₂)
    (by rw [J beta (by simp) (by simp) (by simp), hbeta])
    (by rw [J half (by simp) (by simp) (by simp), hhalf]) hF₂
    (by rw [J pg (by simp) (by simp) (by simp), m₂ _ hGlt]; exact hG.2.1)
    (by rw [J pg' (by simp) (by simp) (by simp), m₂ _ hGlt']; exact hG'.2.1)
    (by rw [J p1 (by simp) (by simp) (by simp)]
        exact Proj.vecListAt_mono (h₁.mono_mem m₂) (by omega))
    (by rw [J p2 (by simp) (by simp) (by simp)]
        exact Proj.vecListAt_mono (h₂.mono_mem m₂) (by omega))
    (by rw [J pc1 (by simp) (by simp) (by simp)]; exact (hC₁.mono_mem m₂).mono (by omega))
    (by rw [J pc2 (by simp) (by simp) (by simp)]; exact (hC₂.mono_mem m₂).mono (by omega))
    (by rw [I₂ rC (by simp) (by simp) (by simp)]; exact (hC₁'.mono_mem hm₂).mono (by omega))
    hO₂ (hfit.of_le (by omega))
  refine WP.of_execWithin hz ?_
  refine ⟨by omega, hres, by omega, by omega, fun a ha => by rw [hmz a (by omega), m₂ a ha],
    fun q hq hq' hqf => by rw [hrz q hq hq' hqf, J q hq (by omega) hqf]⟩

end Glue2W

namespace FrontW

/-- **The inputs of the point filter on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 180 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')} {C₁ C₂ : CosetF n n'} {f β βv : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hG : MatAt w x.mem (x.regs (g pg)) G f)
    (hG' : MatAt w x.mem (x.regs (g pg')) G' f)
    (h₁ : VecListAt w x.mem (x.regs (g p1)) P₁.get f)
    (h₂ : VecListAt w x.mem (x.regs (g p2)) P₂.get f)
    (h₁' : VecListAt w x.mem (x.regs (g p1')) P₁'.get f)
    (h₂' : VecListAt w x.mem (x.regs (g p2')) P₂'.get f)
    (hC₁ : CosetAt w x.mem (x.regs (g pc1)) C₁ f) (hC₂ : CosetAt w x.mem (x.regs (g pc2)) C₂ f)
    (hβG : ∀ i j, ratBits (G i j) ≤ β) (hβG' : ∀ i j, ratBits (G' i j) ≤ β)
    (hβ₁ : ∀ v ∈ P₁, ∀ i, ratBits (v i) ≤ β) (hβ₂ : ∀ v ∈ P₂, ∀ i, ratBits (v i) ≤ β)
    (hβ₁' : ∀ v ∈ P₁', ∀ i, ratBits (v i) ≤ β) (hβ₂' : ∀ v ∈ P₂', ∀ i, ratBits (v i) ≤ β)
    (hβv : ∀ q ∈ glueValues G G' P₁ P₂ P₁' P₂', ratBits q ≤ βv)
    (hfit : Fits w (f + alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d
      C₁.gens.length C₂.gens.length β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n n' P₁.length P₂.length P₁'.length
        P₂'.length C₁.d C₂.d C₁.gens.length C₂.gens.length β βv) ∧
      MatAt w y.mem (y.regs (g rG)) (extGram G) (y.regs (g frontier)) ∧
      MatAt w y.mem (y.regs (g rG')) (extGram G') (y.regs (g frontier)) ∧
      CosetAt w y.mem (y.regs (g rC)) (extProd C₁ C₂) (y.regs (g frontier)) ∧
      ShellCoW.RecordListAt w y.mem (y.regs (g rX))
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂) (y.regs (g frontier)) ∧
      ShellCoW.RecordListAt w y.mem (y.regs (g rY))
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc n n' P₁.length P₂.length P₁'.length P₂'.length C₁.d C₂.d
        C₁.gens.length C₂.gens.length β ∧
      (∀ a' < f, y.mem a' = x.mem a') ∧
      (∀ q : Fin 180, 130 ≤ q.val → q.val ≤ 140 → q ≠ frontier → y.regs (g q) = x.regs (g q)) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hG hG' h₁ h₂ h₁' h₂' hC₁ hC₂
      hβG hβG' hβ₁ hβ₂ hβ₁' hβ₂' hβv hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end FrontW

namespace Glue2W

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- **Lemma 5 for two pieces on renamed registers.** -/
theorem exec_rename (K : GlueCodes PF MO HO) {r' w : ℕ} (g : Fin (zone K + 40) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
    {C₁ C₂ : CosetF n n'} {f : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hG : MatAt w x.mem (x.regs (g pg)) G f)
    (hG' : MatAt w x.mem (x.regs (g pg')) G' f)
    (h₁ : VecListAt w x.mem (x.regs (g p1)) P₁.get f)
    (h₂ : VecListAt w x.mem (x.regs (g p2)) P₂.get f)
    (h₁' : VecListAt w x.mem (x.regs (g p1')) P₁'.get f)
    (h₂' : VecListAt w x.mem (x.regs (g p2')) P₂'.get f)
    (hC₁ : CosetAt w x.mem (x.regs (g pc1)) C₁ f) (hC₂ : CosetAt w x.mem (x.regs (g pc2)) C₂ f)
    (hfit : Fits w (f + alloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂)) :
    ∃ y, ExecWithin w ((program K).rename g) x y (time K w G G' P₁ P₂ P₁' P₂' C₁ C₂) ∧
      OptCosetAt w y.mem (y.regs (g res))
        (glue2F PF MO (LatticeCoW.hermiteOf HO) G G' P₁ P₂ P₁' P₂' C₁ C₂) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc K w G G' P₁ P₂ P₁' P₂' C₁ C₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin (zone K + 40), zone K ≤ (q : ℕ) → (q : ℕ) ≤ zone K + 10 → q ≠ frontier →
        y.regs (g q) = x.regs (g q)) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec K hw (x.comap g) hGp hGp' hbeta hhalf hf hG hG' h₁ h₂ h₁'
      h₂' hC₁ hC₂ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end Glue2W

/-! ### Level F: the fold `glueF` along prefixes -/

section FoldLevelF

variable {n n' : ℕ}

/-- The first `i` entries of a family indexed by `Fin k`. -/
def restrF {α : Type*} {k : ℕ} (P : Fin k → α) (i : ℕ) (hi : i ≤ k) : Fin i → α :=
  fun j => P (Fin.castLE hi j)

/-- The concatenated points of a prefix, one piece longer. -/
theorem piecePts_restrF_succ {α : Type*} {k : ℕ} (P : Fin k → List α) (i : ℕ) (hi : i + 1 ≤ k) :
    piecePts (restrF P (i + 1) hi) = piecePts (restrF P i (by omega)) ++ P ⟨i, by omega⟩ := by
  simp only [piecePts, restrF, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton]
  rfl

/-- The concatenated points of the empty prefix. -/
theorem piecePts_restrF_zero {α : Type*} {k : ℕ} (P : Fin k → List α) :
    piecePts (restrF P 0 (Nat.zero_le k)) = [] := rfl

/-- **The fold along prefixes**: gluing the first `i + 1` pieces glues the first `i` pieces, then
the piece `i`. -/
theorem glueF_restrF_succ (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ}
    (P : Fin k → List (Vec n)) (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n'))
    (i : ℕ) (hi : i + 1 ≤ k) :
    glueF F O H G G' (i + 1) (restrF P (i + 1) hi) (restrF P' (i + 1) hi) (restrF C (i + 1) hi) =
      (glueF F O H G G' i (restrF P i (by omega)) (restrF P' i (by omega))
          (restrF C i (by omega))).bind fun A =>
        (C ⟨i, by omega⟩).bind fun c =>
          glue2F F O H G G' (piecePts (restrF P i (by omega))) (P ⟨i, by omega⟩)
            (piecePts (restrF P' i (by omega))) (P' ⟨i, by omega⟩) A c := by
  rw [glueF_succ]
  rfl

/-- The full prefix is the family. -/
theorem glueF_restrF_self (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ}
    (P : Fin k → List (Vec n)) (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n')) :
    glueF F O H G G' k (restrF P k le_rfl) (restrF P' k le_rfl) (restrF C k le_rfl) =
      glueF F O H G G' k P P' C := rfl

end FoldLevelF

/-! ### `GlueFoldW`: gluing `k` pieces (`glueF`) -/

/-- A list of optional cosets at `q`: the cell `q` holds the length and the cell `q + 1 + k` a
pointer to the entry `k` (`OptCosetAt`), all below `f`. -/
def OptCosetListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {n n' : ℕ} (l : List (Option (CosetF n n')))
    (f : ℕ) : Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), OptCosetAt w m (m (q + 1 + k)) l[k] f

/-- A list of vectors along an equality of lists. -/
theorem vecListAt_congr {w : ℕ} {m : ℕ → ℕ} {p f n : ℕ} {L₁ L₂ : List (Vec n)} (e : L₁ = L₂)
    (h : VecListAt w m p L₁.get f) : VecListAt w m p L₂.get f := by
  subst e
  exact h

/-- The piece `i` of a list of point lists given as `List.ofFn P`. -/
theorem vecListAt_ofFn {w : ℕ} {m : ℕ → ℕ} {p f n k : ℕ} {P : Fin k → List (Vec n)}
    (h : DichotomyW.VecListListAt w m p (List.ofFn P) f) (i : ℕ) (hi : i < k) :
    VecListAt w m (m (p + 1 + i)) (P ⟨i, hi⟩).get f :=
  vecListAt_congr (by simp) (h.2.2 i (by simpa using hi))

/-- The entry `i` of a list of optional cosets given as `List.ofFn C`. -/
theorem optCosetAt_ofFn {w : ℕ} {m : ℕ → ℕ} {p f n n' k : ℕ} {C : Fin k → Option (CosetF n n')}
    (h : OptCosetListAt w m p (List.ofFn C) f) (i : ℕ) (hi : i < k) :
    OptCosetAt w m (m (p + 1 + i)) (C ⟨i, hi⟩) f := by
  have := h.2.2 i (by simpa using hi)
  simpa [List.getElem_ofFn] using this

namespace GlueFoldW

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-! #### Registers (at `zone + 40 + i`; `Glue2W` in the bank `0, …, zone + 39`) -/

/-- Input: `G` (`MatAt`, preserved). -/
abbrev pg {z : ℕ} : Fin (z + 70) := ⟨z + 40, by omega⟩
/-- Input: `G'` (`MatAt`, preserved). -/
abbrev pg' {z : ℕ} : Fin (z + 70) := ⟨z + 41, by omega⟩
/-- Input: the point lists `P i` (`VecListListAt` of `List.ofFn P`, preserved). -/
abbrev pP {z : ℕ} : Fin (z + 70) := ⟨z + 42, by omega⟩
/-- Input: the point lists `P' i` (preserved). -/
abbrev pP' {z : ℕ} : Fin (z + 70) := ⟨z + 43, by omega⟩
/-- Input: the cosets `C i` (`OptCosetListAt` of `List.ofFn C`, preserved). -/
abbrev pC {z : ℕ} : Fin (z + 70) := ⟨z + 44, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 70) := ⟨z + 45, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 70) := ⟨z + 46, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (z + 70) := ⟨z + 47, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (z + 70) := ⟨z + 48, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (z + 70) := ⟨z + 49, by omega⟩
/-- `n`. -/
abbrev nn {z : ℕ} : Fin (z + 70) := ⟨z + 50, by omega⟩
/-- `n'`. -/
abbrev nn' {z : ℕ} : Fin (z + 70) := ⟨z + 51, by omega⟩
/-- The number `k` of pieces. -/
abbrev kmax {z : ℕ} : Fin (z + 70) := ⟨z + 52, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (z + 70) := ⟨z + 53, by omega⟩
/-- Output: the optional coset (`OptCosetAt`). -/
abbrev res {z : ℕ} : Fin (z + 70) := ⟨z + 54, by omega⟩
/-- The number of pieces glued so far. -/
abbrev kk {z : ℕ} : Fin (z + 70) := ⟨z + 55, by omega⟩
/-- The accumulated optional coset (`OptCosetAt`). -/
abbrev Ac {z : ℕ} : Fin (z + 70) := ⟨z + 56, by omega⟩
/-- The concatenated point lists of the pieces glued so far. -/
abbrev Q {z : ℕ} : Fin (z + 70) := ⟨z + 57, by omega⟩
/-- The concatenated point lists `P'` of the pieces glued so far. -/
abbrev Q' {z : ℕ} : Fin (z + 70) := ⟨z + 58, by omega⟩
/-- The points of the current piece. -/
abbrev xI {z : ℕ} : Fin (z + 70) := ⟨z + 59, by omega⟩
/-- The points `P'` of the current piece. -/
abbrev yI {z : ℕ} : Fin (z + 70) := ⟨z + 60, by omega⟩
/-- The optional coset of the current piece. -/
abbrev cI {z : ℕ} : Fin (z + 70) := ⟨z + 61, by omega⟩
/-- The accumulated coset (a `CosetAt` pointer). -/
abbrev c1 {z : ℕ} : Fin (z + 70) := ⟨z + 62, by omega⟩
/-- The coset of the current piece (a `CosetAt` pointer). -/
abbrev c2 {z : ℕ} : Fin (z + 70) := ⟨z + 63, by omega⟩
/-- Scratch. -/
abbrev t {z : ℕ} : Fin (z + 70) := ⟨z + 64, by omega⟩
/-- The record of the zero map. -/
abbrev rz {z : ℕ} : Fin (z + 70) := ⟨z + 65, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 70) := ⟨z + 66, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 70) := ⟨z + 67, by omega⟩

/-- A bank register below `zone + 40` is not a register of this program. -/
theorem castLE_ne_fold {k N : ℕ} {h : k ≤ N + 70} (hk : k ≤ N + 40) (i : Fin k)
    {q : Fin (N + 70)} (hq : N + 40 ≤ (q : ℕ)) : Fin.castLE h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of `Glue2W`. -/
def bG (K : GlueCodes PF MO HO) : Fin (Glue2W.zone K + 40) → Fin (Glue2W.zone K + 70) :=
  Fin.castLE (by omega)
/-- The bank of `VecCatW`. -/
def bV (K : GlueCodes PF MO HO) : Fin 17 → Fin (Glue2W.zone K + 70) :=
  Fin.castLE (by unfold Glue2W.zone; omega)

theorem bG_ne (K : GlueCodes PF MO HO) (i : Fin (Glue2W.zone K + 40))
    {q : Fin (Glue2W.zone K + 70)} (hq : Glue2W.zone K + 40 ≤ (q : ℕ)) : bG K i ≠ q :=
  castLE_ne_fold le_rfl i hq
theorem bV_ne (K : GlueCodes PF MO HO) (i : Fin 17) {q : Fin (Glue2W.zone K + 70)}
    (hq : Glue2W.zone K + 40 ≤ (q : ℕ)) : bV K i ≠ q :=
  castLE_ne_fold (by unfold Glue2W.zone; omega) i hq
theorem bG_injective (K : GlueCodes PF MO HO) : (bG K).Injective := Fin.castLE_injective _
theorem bV_injective (K : GlueCodes PF MO HO) : (bV K).Injective := Fin.castLE_injective _

end GlueFoldW

namespace GlueFoldW

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-! #### The initial accumulators -/

/-- The cells of the initial accumulators written at `F`: the empty point lists `[0, n]`,
`[0, n']`, the zero map `[0, F, F + 2, F]` (sharing them) and its `some` cell `[1, F + 4]`. -/
theorem init_cells {w : ℕ} {m : ℕ → ℕ} {F n n' pQ pQ' pA f' : ℕ}
    (hQ : pQ = F) (hQ' : pQ' = F + 2) (hA : pA = F + 8) (hf' : f' = F + 10)
    (h0 : m F = 0) (h1 : m (F + 1) = n) (h2 : m (F + 2) = 0) (h3 : m (F + 3) = n')
    (h4 : m (F + 4) = 0) (h5 : m (F + 5) = F) (h6 : m (F + 6) = F + 2) (h7 : m (F + 7) = F)
    (h8 : m (F + 8) = 1) (h9 : m (F + 9) = F + 4) :
    OptCosetAt w m pA (some (zeroCosetF n n')) f' ∧
      VecListAt w m pQ ([] : List (Vec n)).get f' ∧
      VecListAt w m pQ' ([] : List (Vec n')).get f' := by
  rw [hQ, hQ', hA, hf']
  refine ⟨⟨by omega, h8, ?_⟩, ⟨by simp, by simpa using h0, h1, fun j => j.elim0⟩,
    ⟨by simp, by simpa using h2, h3, fun j => j.elim0⟩⟩
  rw [show F + 8 + 1 = F + 9 from rfl, h9]
  refine ⟨by omega, h4, ?_, ?_, ?_⟩
  · rw [show F + 4 + 1 = F + 5 from rfl, h5]
    exact ⟨by show F + 1 + 0 < F + 10; omega, h0, h1, fun j => j.elim0⟩
  · rw [show F + 4 + 2 = F + 6 from rfl, h6]
    exact ⟨by show F + 2 + 1 + 0 < F + 10; omega, h2, h3, fun j => j.elim0⟩
  · rw [show F + 4 + 3 = F + 7 from rfl, h7]
    exact ⟨by simp, by simpa using h0, fun k hk => absurd hk (by simp)⟩

/-- The initial accumulators. -/
def init (K : GlueCodes PF MO HO) : Code .standard (Glue2W.zone K + 70) := ram[
  one ← #1; two ← #2; zero ← #0; nn ← *pg; nn' ← *pg'; kmax ← *pP;
  Q ← frontier; *Q ← zero; t ← Q + one; *t ← nn;
  Q' ← t + one; *Q' ← zero; t ← Q' + one; *t ← nn';
  rz ← t + one; *rz ← zero; t ← rz + one; *t ← Q; t ← t + one; *t ← Q'; t ← t + one; *t ← Q;
  Ac ← t + one; *Ac ← one; t ← Ac + one; *t ← rz; frontier ← t + one; kk ← #0 ]

/-- The state after the initial accumulators, from its cells. -/
theorem init_post (K : GlueCodes PF MO HO) {w : ℕ} (x s : Data (Glue2W.zone K + 70))
    {n n' k F : ℕ} (hQ : s.regs Q = F) (hQ' : s.regs Q' = F + 2) (hA : s.regs Ac = F + 8)
    (hfr : s.regs frontier = F + 10) (h0 : s.mem F = 0) (h1 : s.mem (F + 1) = n)
    (h2 : s.mem (F + 2) = 0) (h3 : s.mem (F + 3) = n') (h4 : s.mem (F + 4) = 0)
    (h5 : s.mem (F + 5) = F) (h6 : s.mem (F + 6) = F + 2) (h7 : s.mem (F + 7) = F)
    (h8 : s.mem (F + 8) = 1) (h9 : s.mem (F + 9) = F + 4) (hkk : s.regs kk = 0)
    (hkm : s.regs kmax = k) (hone : s.regs one = 1) (hzero : s.regs zero = 0)
    (htwo : s.regs two = 2) (hmem : ∀ a < F, s.mem a = x.mem a)
    (hreg : ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
      (q : ℕ) ≤ Glue2W.zone K + 46 → s.regs q = x.regs q) :
    OptCosetAt w s.mem (s.regs Ac) (some (zeroCosetF n n')) (s.regs frontier) ∧
      VecListAt w s.mem (s.regs Q) ([] : List (Vec n)).get (s.regs frontier) ∧
      VecListAt w s.mem (s.regs Q') ([] : List (Vec n')).get (s.regs frontier) ∧
      s.regs frontier = F + 10 ∧ s.regs kk = 0 ∧ s.regs kmax = k ∧ s.regs one = 1 ∧
      s.regs zero = 0 ∧ s.regs two = 2 ∧ (∀ a < F, s.mem a = x.mem a) ∧
      ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
        (q : ℕ) ≤ Glue2W.zone K + 46 → s.regs q = x.regs q := by
  obtain ⟨i₁, i₂, i₃⟩ := init_cells (w := w) hQ hQ' hA hfr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨i₁, i₂, i₃, hfr, hkk, hkm, hone, hzero, htwo, hmem, hreg⟩

set_option maxHeartbeats 2000000 in
/-- **The initial accumulators on the word RAM**: the zero map (`glueF` of no pieces) and the
empty point lists, within ten cells. -/
theorem init_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (Glue2W.zone K + 70))
    {n n' k F : ℕ} (hF : x.regs frontier = F) (hn : x.mem (x.regs pg) = n)
    (hn' : x.mem (x.regs pg') = n') (hk : x.mem (x.regs pP) = k) (hfit : Fits w (F + 10)) :
    ∃ y, ExecWithin w (init K) x y 40 ∧
      OptCosetAt w y.mem (y.regs Ac) (some (zeroCosetF n n')) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs Q) ([] : List (Vec n)).get (y.regs frontier) ∧
      VecListAt w y.mem (y.regs Q') ([] : List (Vec n')).get (y.regs frontier) ∧
      y.regs frontier = F + 10 ∧ y.regs kk = 0 ∧ y.regs kmax = k ∧ y.regs one = 1 ∧
      y.regs zero = 0 ∧ y.regs two = 2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
        (q : ℕ) ≤ Glue2W.zone K + 46 → y.regs q = x.regs q := by
  obtain ⟨Pg, hPg⟩ : ∃ a, x.regs pg = a := ⟨_, rfl⟩
  obtain ⟨Pg', hPg'⟩ : ∃ a, x.regs pg' = a := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ a, x.regs pP = a := ⟨_, rfl⟩
  rw [hPg] at hn
  rw [hPg'] at hn'
  rw [hPp] at hk
  have c₂ : Fits w 2 := (fits_self w).of_le hw
  have c₁ : Fits w 1 := fits_one (by omega)
  have c₀ : Fits w 0 := c₁.of_le (by omega)
  have f₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (F + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (F + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (F + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₇ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₈ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₉ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₁₀ : Fits w (F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold init
  wram_exec [hF, hPg, hPg', hPp, hn, hn', hk]
  refine init_post K x _ (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp) (by wram_simp) (by wram_simp) (fun a ha => ?_) (fun q hq hq' => ?_)
  · have e₀ : a ≠ F := by omega
    have e₁ : a ≠ F + 1 := by omega
    have e₂ : a ≠ F + 1 + 1 := by omega
    have e₃ : a ≠ F + 1 + 1 + 1 := by omega
    have e₄ : a ≠ F + 1 + 1 + 1 + 1 := by omega
    have e₅ : a ≠ F + 1 + 1 + 1 + 1 + 1 := by omega
    have e₆ : a ≠ F + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have e₇ : a ≠ F + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have e₈ : a ≠ F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have e₉ : a ≠ F + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    wram_simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉]
  · have r₁ : q ≠ one := Fin.ne_of_val_ne (by simp; omega)
    have r₂ : q ≠ two := Fin.ne_of_val_ne (by simp; omega)
    have r₃ : q ≠ zero := Fin.ne_of_val_ne (by simp; omega)
    have r₄ : q ≠ nn := Fin.ne_of_val_ne (by simp; omega)
    have r₅ : q ≠ nn' := Fin.ne_of_val_ne (by simp; omega)
    have r₆ : q ≠ kmax := Fin.ne_of_val_ne (by simp; omega)
    have r₇ : q ≠ Q := Fin.ne_of_val_ne (by simp; omega)
    have r₈ : q ≠ t := Fin.ne_of_val_ne (by simp; omega)
    have r₉ : q ≠ Q' := Fin.ne_of_val_ne (by simp; omega)
    have r₁₀ : q ≠ rz := Fin.ne_of_val_ne (by simp; omega)
    have r₁₁ : q ≠ Ac := Fin.ne_of_val_ne (by simp; omega)
    have r₁₂ : q ≠ frontier := Fin.ne_of_val_ne (by simp; omega)
    have r₁₃ : q ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    wram_simp

end GlueFoldW

namespace GlueFoldW

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-! #### One gluing step -/

/-- `Glue2W` on the accumulated point lists `Q`, `Q'`, the current piece `xI`, `yI` and the
cosets at `c1`, `c2`; the result to `Ac`. -/
def glueCall (K : GlueCodes PF MO HO) : Code .standard (Glue2W.zone K + 70) :=
  .seq (.op (.copy (bG K Glue2W.pg) pg)) <| .seq (.op (.copy (bG K Glue2W.pg') pg')) <|
  .seq (.op (.copy (bG K Glue2W.p1) Q)) <| .seq (.op (.copy (bG K Glue2W.p2) xI)) <|
  .seq (.op (.copy (bG K Glue2W.p1') Q')) <| .seq (.op (.copy (bG K Glue2W.p2') yI)) <|
  .seq (.op (.copy (bG K Glue2W.pc1) c1)) <| .seq (.op (.copy (bG K Glue2W.pc2) c2)) <|
  .seq (.op (.copy (bG K Glue2W.beta) beta)) <| .seq (.op (.copy (bG K Glue2W.half) half)) <|
  .seq (.op (.copy (bG K Glue2W.frontier) frontier)) <|
  .seq ((Glue2W.program K).rename (bG K)) <|
  .seq (.op (.copy Ac (bG K Glue2W.res))) <|
  .op (.copy frontier (bG K Glue2W.frontier))

set_option maxHeartbeats 4000000 in
/-- **One gluing step on the word RAM** (`Glue2W`). -/
theorem glueCall_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (Glue2W.zone K + 70)) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {Qs Pi : List (Vec n)} {Qs' Pi' : List (Vec n')}
    {A c : CosetF n n'} {F : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hG : MatAt w x.mem (x.regs pg) G F) (hG' : MatAt w x.mem (x.regs pg') G' F)
    (hQ : VecListAt w x.mem (x.regs Q) Qs.get F) (hP : VecListAt w x.mem (x.regs xI) Pi.get F)
    (hQ' : VecListAt w x.mem (x.regs Q') Qs'.get F)
    (hP' : VecListAt w x.mem (x.regs yI) Pi'.get F)
    (hA : CosetAt w x.mem (x.regs c1) A F) (hc : CosetAt w x.mem (x.regs c2) c F)
    (hfit : Fits w (F + Glue2W.alloc K w G G' Qs Pi Qs' Pi' A c)) :
    ∃ y, ExecWithin w (glueCall K) x y (Glue2W.time K w G G' Qs Pi Qs' Pi' A c + 20) ∧
      OptCosetAt w y.mem (y.regs Ac)
        (glue2F PF MO (LatticeCoW.hermiteOf HO) G G' Qs Pi Qs' Pi' A c) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + Glue2W.alloc K w G G' Qs Pi Qs' Pi' A c ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) → q ≠ Ac → q ≠ frontier →
        y.regs q = x.regs q := by
  have o₁ : ∀ i, bG K i ≠ pg := fun i => bG_ne K i (by simp)
  have o₂ : ∀ i, bG K i ≠ pg' := fun i => bG_ne K i (by simp)
  have o₃ : ∀ i, bG K i ≠ Q := fun i => bG_ne K i (by simp)
  have o₄ : ∀ i, bG K i ≠ xI := fun i => bG_ne K i (by simp)
  have o₅ : ∀ i, bG K i ≠ Q' := fun i => bG_ne K i (by simp)
  have o₆ : ∀ i, bG K i ≠ yI := fun i => bG_ne K i (by simp)
  have o₇ : ∀ i, bG K i ≠ c1 := fun i => bG_ne K i (by simp)
  have o₈ : ∀ i, bG K i ≠ c2 := fun i => bG_ne K i (by simp)
  have o₉ : ∀ i, bG K i ≠ beta := fun i => bG_ne K i (by simp)
  have o₁₀ : ∀ i, bG K i ≠ half := fun i => bG_ne K i (by simp)
  have o₁₁ : ∀ i, bG K i ≠ frontier := fun i => bG_ne K i (by simp)
  have o₁₂ : ∀ i, bG K i ≠ Ac := fun i => bG_ne K i (by simp)
  have hinj := bG_injective K
  obtain ⟨T, hT⟩ : ∃ T, Glue2W.time K w G G' Qs Pi Qs' Pi' A c = T := ⟨_, rfl⟩
  obtain ⟨AA, hAA⟩ : ∃ T, Glue2W.alloc K w G G' Qs Pi Qs' Pi' A c = T := ⟨_, rfl⟩
  rw [hT]
  rw [hAA] at hfit ⊢
  unfold glueCall
  wram_exec [hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
      x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bG_ne K Glue2W.pg hq
    have n₂ := bG_ne K Glue2W.pg' hq
    have n₃ := bG_ne K Glue2W.p1 hq
    have n₄ := bG_ne K Glue2W.p2 hq
    have n₅ := bG_ne K Glue2W.p1' hq
    have n₆ := bG_ne K Glue2W.p2' hq
    have n₇ := bG_ne K Glue2W.pc1 hq
    have n₈ := bG_ne K Glue2W.pc2 hq
    have n₉ := bG_ne K Glue2W.beta hq
    have n₁₀ := bG_ne K Glue2W.half hq
    have n₁₁ := bG_ne K Glue2W.frontier hq
    subst hx₁; wram_simp
  wram_call (Glue2W.exec K hw (x₁.comap (bG K)) (G := G) (G' := G') (P₁ := Qs) (P₂ := Pi)
      (P₁' := Qs') (P₂' := Pi') (C₁ := A) (C₂ := c) (f := F) hGp hGp'
      (by show x₁.regs (bG K Glue2W.beta) = radix w; subst hx₁; wram_simp)
      (by show x₁.regs (bG K Glue2W.half) = w / 2; subst hx₁; wram_simp)
      (by show x₁.regs (bG K Glue2W.frontier) = F; subst hx₁; wram_simp)
      (by show MatAt w x₁.mem (x₁.regs (bG K Glue2W.pg)) G F
          rw [em₁, show x₁.regs (bG K Glue2W.pg) = x.regs pg by subst hx₁; wram_simp]; exact hG)
      (by show MatAt w x₁.mem (x₁.regs (bG K Glue2W.pg')) G' F
          rw [em₁, show x₁.regs (bG K Glue2W.pg') = x.regs pg' by subst hx₁; wram_simp]
          exact hG')
      (by show VecListAt w x₁.mem (x₁.regs (bG K Glue2W.p1)) Qs.get F
          rw [em₁, show x₁.regs (bG K Glue2W.p1) = x.regs Q by subst hx₁; wram_simp]; exact hQ)
      (by show VecListAt w x₁.mem (x₁.regs (bG K Glue2W.p2)) Pi.get F
          rw [em₁, show x₁.regs (bG K Glue2W.p2) = x.regs xI by subst hx₁; wram_simp]; exact hP)
      (by show VecListAt w x₁.mem (x₁.regs (bG K Glue2W.p1')) Qs'.get F
          rw [em₁, show x₁.regs (bG K Glue2W.p1') = x.regs Q' by subst hx₁; wram_simp]
          exact hQ')
      (by show VecListAt w x₁.mem (x₁.regs (bG K Glue2W.p2')) Pi'.get F
          rw [em₁, show x₁.regs (bG K Glue2W.p2') = x.regs yI by subst hx₁; wram_simp]
          exact hP')
      (by show CosetAt w x₁.mem (x₁.regs (bG K Glue2W.pc1)) A F
          rw [em₁, show x₁.regs (bG K Glue2W.pc1) = x.regs c1 by subst hx₁; wram_simp]; exact hA)
      (by show CosetAt w x₁.mem (x₁.regs (bG K Glue2W.pc2)) c F
          rw [em₁, show x₁.regs (bG K Glue2W.pc2) = x.regs c2 by subst hx₁; wram_simp]; exact hc)
      (hfit.of_le (by omega)))
    renamed (bG_injective K) with y₁ ⟨⟨hO₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨R, hR⟩ : ∃ p, y₁.regs (bG K Glue2W.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs (bG K Glue2W.frontier) = F' := ⟨_, rfl⟩
  rw [hR, hF₁] at hO₁
  rw [hF₁] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
      y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bG_ne K j hq).trans (g₁ q hq)
  wram_exec [hR, hF₁]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun q hq e₁ e₂ => by wram_simp; exact hfr₁ q hq⟩

/-- The instruction bound of a gluing step on the accumulated coset `A` and the piece coset. -/
def pickTime (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (Qs Pi : List (Vec n)) (Qs' Pi' : List (Vec n')) :
    Option (CosetF n n') → Option (CosetF n n') → ℕ
  | some A, some c => Glue2W.time K w G G' Qs Pi Qs' Pi' A c + 40
  | _, _ => 10

/-- The cell bound of a gluing step. -/
def pickAlloc (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (Qs Pi : List (Vec n)) (Qs' Pi' : List (Vec n')) :
    Option (CosetF n n') → Option (CosetF n n') → ℕ
  | some A, some c => Glue2W.alloc K w G G' Qs Pi Qs' Pi' A c
  | _, _ => 0

/-- The gluing step on a nonempty accumulated coset: the empty coset for an empty piece. -/
def pick (K : GlueCodes PF MO HO) : Code .standard (Glue2W.zone K + 70) := ram[
  tb ← *cI;
  if zero < tb then [ t ← Ac + one; c1 ← *t; t ← cI + one; c2 ← *t; ⟪glueCall K⟫ ]
  else [ Ac ← cI ] ]

set_option maxHeartbeats 4000000 in
/-- **The gluing step on a nonempty accumulated coset.** -/
theorem pick_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (y : Data (Glue2W.zone K + 70))
    {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {Qs Pi : List (Vec n)} {Qs' Pi' : List (Vec n')} {A : CosetF n n'}
    {c : Option (CosetF n n')} {F : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (hG : MatAt w y.mem (y.regs pg) G F) (hG' : MatAt w y.mem (y.regs pg') G' F)
    (hQ : VecListAt w y.mem (y.regs Q) Qs.get F) (hP : VecListAt w y.mem (y.regs xI) Pi.get F)
    (hQ' : VecListAt w y.mem (y.regs Q') Qs'.get F)
    (hP' : VecListAt w y.mem (y.regs yI) Pi'.get F)
    (hA : OptCosetAt w y.mem (y.regs Ac) (some A) F) (hc : OptCosetAt w y.mem (y.regs cI) c F)
    (hfit : Fits w (F + pickAlloc K w G G' Qs Pi Qs' Pi' (some A) c)) :
    ∃ z, ExecWithin w (pick K) y z (pickTime K w G G' Qs Pi Qs' Pi' (some A) c) ∧
      OptCosetAt w z.mem (z.regs Ac)
        (c.bind fun c => glue2F PF MO (LatticeCoW.hermiteOf HO) G G' Qs Pi Qs' Pi' A c)
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + pickAlloc K w G G' Qs Pi Qs' Pi' (some A) c ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
        (q : ℕ) ≤ Glue2W.zone K + 61 → q ≠ Ac → q ≠ frontier → z.regs q = y.regs q := by
  obtain ⟨Pa, hPa⟩ : ∃ a, y.regs Ac = a := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ a, y.regs cI = a := ⟨_, rfl⟩
  rw [hPa] at hA
  rw [hPc] at hc
  obtain ⟨hAp, hA1, hAC⟩ := hA
  cases c with
  | none =>
    obtain ⟨hcp, hc0⟩ := hc
    have hpt : pickTime K w G G' Qs Pi Qs' Pi' (some A) none = 10 := rfl
    have hpa : pickAlloc K w G G' Qs Pi Qs' Pi' (some A) none = 0 := rfl
    rw [hpt, hpa]
    unfold pick
    wram_exec [hPa, hPc, hc0, hzero]
    refine ⟨⟨by wram_simp; omega, by wram_simp; exact hc0⟩, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp, fun q hq hq' e₁ e₂ => ?_⟩
    have r₁ : q ≠ tb := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  | some c =>
    obtain ⟨hcp, hc1, hcC⟩ := hc
    have hpt : pickTime K w G G' Qs Pi Qs' Pi' (some A) (some c) =
        Glue2W.time K w G G' Qs Pi Qs' Pi' A c + 40 := rfl
    have hpa : pickAlloc K w G G' Qs Pi Qs' Pi' (some A) (some c) =
        Glue2W.alloc K w G G' Qs Pi Qs' Pi' A c := rfl
    rw [hpt]
    rw [hpa] at hfit ⊢
    have f₁ : Fits w (Pa + 1) := hfit.of_le (by omega)
    have f₂ : Fits w (Pc + 1) := hfit.of_le (by omega)
    unfold pick
    wram_exec [hPa, hPc, hc1, hzero, hone]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
    have g₁ : ∀ q : Fin (Glue2W.zone K + 70), q ≠ tb → q ≠ t → q ≠ c1 → q ≠ c2 →
        x₁.regs q = y.regs q := by
      intro q e₁ e₂ e₃ e₄; subst hx₁; wram_simp
    have a₁ : x₁.regs c1 = y.mem (Pa + 1) := by subst hx₁; wram_simp
    have a₂ : x₁.regs c2 = y.mem (Pc + 1) := by subst hx₁; wram_simp
    obtain ⟨z, hz, hO, hF0, hF1, hm, hr⟩ := glueCall_exec K hw x₁ (G := G) (G' := G')
      (Qs := Qs) (Pi := Pi) (Qs' := Qs') (Pi' := Pi') (A := A) (c := c) (F := F) hGp hGp'
      (by rw [g₁ beta (by simp) (by simp) (by simp) (by simp), hbeta])
      (by rw [g₁ half (by simp) (by simp) (by simp) (by simp), hhalf])
      (by rw [g₁ frontier (by simp) (by simp) (by simp) (by simp), hF])
      (by rw [g₁ pg (by simp) (by simp) (by simp) (by simp), em₁]; exact hG)
      (by rw [g₁ pg' (by simp) (by simp) (by simp) (by simp), em₁]; exact hG')
      (by rw [g₁ Q (by simp) (by simp) (by simp) (by simp), em₁]; exact hQ)
      (by rw [g₁ xI (by simp) (by simp) (by simp) (by simp), em₁]; exact hP)
      (by rw [g₁ Q' (by simp) (by simp) (by simp) (by simp), em₁]; exact hQ')
      (by rw [g₁ yI (by simp) (by simp) (by simp) (by simp), em₁]; exact hP')
      (by rw [a₁, em₁]; exact hAC) (by rw [a₂, em₁]; exact hcC) hfit
    refine WP.of_execWithin hz ?_
    refine ⟨by omega, hO, hF0, hF1, fun a ha => by rw [hm a ha, em₁],
      fun q hq hq' e₁ e₂ => ?_⟩
    rw [hr q hq e₁ e₂, g₁ q (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))]

/-- The gluing step: nothing on an empty accumulated coset. -/
def choose (K : GlueCodes PF MO HO) : Code .standard (Glue2W.zone K + 70) := ram[
  ta ← *Ac; if zero < ta then [ ⟪pick K⟫ ] else [ t ← zero ] ]

set_option maxHeartbeats 4000000 in
/-- **The gluing step on the word RAM**: the accumulated optional coset `Ao` becomes
`Ao.bind fun A => c.bind (glue2F … A)`. -/
theorem choose_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w)
    (y : Data (Glue2W.zone K + 70)) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {Qs Pi : List (Vec n)} {Qs' Pi' : List (Vec n')}
    {Ao c : Option (CosetF n n')} {F : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (hG : MatAt w y.mem (y.regs pg) G F) (hG' : MatAt w y.mem (y.regs pg') G' F)
    (hQ : VecListAt w y.mem (y.regs Q) Qs.get F) (hP : VecListAt w y.mem (y.regs xI) Pi.get F)
    (hQ' : VecListAt w y.mem (y.regs Q') Qs'.get F)
    (hP' : VecListAt w y.mem (y.regs yI) Pi'.get F)
    (hA : OptCosetAt w y.mem (y.regs Ac) Ao F) (hc : OptCosetAt w y.mem (y.regs cI) c F)
    (hfit : Fits w (F + pickAlloc K w G G' Qs Pi Qs' Pi' Ao c)) :
    ∃ z, ExecWithin w (choose K) y z (pickTime K w G G' Qs Pi Qs' Pi' Ao c + 5) ∧
      OptCosetAt w z.mem (z.regs Ac)
        (Ao.bind fun A => c.bind fun c =>
          glue2F PF MO (LatticeCoW.hermiteOf HO) G G' Qs Pi Qs' Pi' A c) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + pickAlloc K w G G' Qs Pi Qs' Pi' Ao c ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
        (q : ℕ) ≤ Glue2W.zone K + 61 → q ≠ Ac → q ≠ frontier → z.regs q = y.regs q := by
  obtain ⟨Pa, hPa⟩ : ∃ a, y.regs Ac = a := ⟨_, rfl⟩
  cases Ao with
  | none =>
    have hA' := hA
    rw [hPa] at hA'
    obtain ⟨hAp, hA0⟩ := hA'
    have hpt : pickTime K w G G' Qs Pi Qs' Pi' none c = 10 := by cases c <;> rfl
    have hpa : pickAlloc K w G G' Qs Pi Qs' Pi' none c = 0 := by cases c <;> rfl
    rw [hpt, hpa]
    unfold choose
    wram_exec [hPa, hA0, hzero]
    refine ⟨⟨by wram_simp; omega, by wram_simp; rw [hPa]; exact hA0⟩, by wram_simp; omega,
      by wram_simp; omega, fun a ha => by wram_simp, fun q hq hq' e₁ e₂ => ?_⟩
    have r₁ : q ≠ ta := Fin.ne_of_val_ne (by simp; omega)
    have r₂ : q ≠ t := Fin.ne_of_val_ne (by simp; omega)
    wram_simp
  | some A =>
    have hA' := hA
    rw [hPa] at hA'
    obtain ⟨hAp, hA1, -⟩ := hA'
    unfold choose
    wram_exec [hPa, hA1, hzero]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
    have g₁ : ∀ q : Fin (Glue2W.zone K + 70), q ≠ ta → x₁.regs q = y.regs q := by
      intro q e₁; subst hx₁; wram_simp
    obtain ⟨z, hz, hO, hF0, hF1, hm, hr⟩ := pick_exec K hw x₁ (G := G) (G' := G') (Qs := Qs)
      (Pi := Pi) (Qs' := Qs') (Pi' := Pi') (A := A) (c := c) (F := F) hGp hGp'
      (by rw [g₁ beta (by simp), hbeta]) (by rw [g₁ half (by simp), hhalf])
      (by rw [g₁ frontier (by simp), hF]) (by rw [g₁ zero (by simp), hzero])
      (by rw [g₁ one (by simp), hone])
      (by rw [g₁ pg (by simp), em₁]; exact hG) (by rw [g₁ pg' (by simp), em₁]; exact hG')
      (by rw [g₁ Q (by simp), em₁]; exact hQ) (by rw [g₁ xI (by simp), em₁]; exact hP)
      (by rw [g₁ Q' (by simp), em₁]; exact hQ') (by rw [g₁ yI (by simp), em₁]; exact hP')
      (by rw [g₁ Ac (by simp), em₁]; exact hA)
      (by rw [g₁ cI (by simp), em₁]; exact hc) hfit
    refine WP.of_execWithin hz ?_
    refine ⟨by omega, hO, hF0, hF1, fun a ha => by rw [hm a ha, em₁],
      fun q hq hq' e₁ e₂ => ?_⟩
    rw [hr q hq hq' e₁ e₂, g₁ q (Fin.ne_of_val_ne (by simp; omega))]

/-- `rl ← rl ++ ra` (`VecCatW`). -/
def catAt (K : GlueCodes PF MO HO) (rl ra : Fin (Glue2W.zone K + 70)) :
    Code .standard (Glue2W.zone K + 70) :=
  .seq (.op (.copy (bV K VecCatW.p1) rl)) <| .seq (.op (.copy (bV K VecCatW.p2) ra)) <|
  .seq (.op (.copy (bV K VecCatW.frontier) frontier)) <|
  .seq (VecCatW.program.rename (bV K)) <| .seq (.op (.copy rl (bV K VecCatW.res))) <|
  .op (.copy frontier (bV K VecCatW.frontier))

/-- **Appending a list of vectors on the word RAM** (`VecCatW`). -/
theorem catAt_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (Glue2W.zone K + 70)) (rl ra : Fin (Glue2W.zone K + 70))
    (hrl : Glue2W.zone K + 40 ≤ (rl : ℕ)) (hra : Glue2W.zone K + 40 ≤ (ra : ℕ))
    (hlf : rl ≠ frontier) {m : ℕ} {L₁ L₂ : List (Vec m)} {f : ℕ} (hf : x.regs frontier = f)
    (h₁ : VecListAt w x.mem (x.regs rl) L₁.get f) (h₂ : VecListAt w x.mem (x.regs ra) L₂.get f)
    (hfit : Fits w (f + VecCatW.alloc L₁.length L₂.length)) :
    ∃ y, ExecWithin w (catAt K rl ra) x y (VecCatW.time L₁.length L₂.length + 10) ∧
      VecListAt w y.mem (y.regs rl) (L₁ ++ L₂).get (y.regs frontier) ∧
      y.regs frontier = f + VecCatW.alloc L₁.length L₂.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (j : ℕ) → j ≠ rl → j ≠ frontier →
        y.regs j = x.regs j := by
  have o₁ : ∀ i, bV K i ≠ rl := fun i => bV_ne K i hrl
  have o₂ : ∀ i, bV K i ≠ ra := fun i => bV_ne K i hra
  have o₃ : ∀ i, bV K i ≠ frontier := fun i => bV_ne K i (by simp)
  have hinj := bV_injective K
  obtain ⟨R1, hR1⟩ : ∃ p, x.regs rl = p := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ p, x.regs ra = p := ⟨_, rfl⟩
  rw [hR1] at h₁
  rw [hR2] at h₂
  unfold catAt
  wram_exec [hR1, hR2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
      x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bV_ne K VecCatW.p1 hq
    have m₂ := bV_ne K VecCatW.p2 hq
    have m₃ := bV_ne K VecCatW.frontier hq
    subst hx₁; wram_simp
  wram_call (VecCatW.exec hw (x₁.comap (bV K)) (V₁ := L₁.get) (V₂ := L₂.get) (f := f)
    (by show x₁.regs (bV K VecCatW.frontier) = f; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs (bV K VecCatW.p1)) _ f
        rw [show x₁.regs (bV K VecCatW.p1) = R1 by subst hx₁; wram_simp, em₁]; exact h₁)
    (by show VecListAt w x₁.mem (x₁.regs (bV K VecCatW.p2)) _ f
        rw [show x₁.regs (bV K VecCatW.p2) = R2 by subst hx₁; wram_simp, em₁]; exact h₂)
    hfit)
    renamed (bV_injective K) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs (bV K VecCatW.res) = f := hres₁
  have hfr₁' : y₁.regs (bV K VecCatW.frontier) = f + VecCatW.alloc L₁.length L₂.length := hfr₁
  have hV₁' : VecListAt w y₁.mem f (Fin.append L₁.get L₂.get)
      (f + VecCatW.alloc L₁.length L₂.length) := by rw [← hfr₁']; exact hV₁
  have hfrx : ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
      y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bV_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁', hfr₁']
  refine ⟨by wram_simp; exact vecListAt_append hV₁', by wram_simp,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfrx j hj⟩

end GlueFoldW

/-- **Frame.** A list of optional cosets below `f` stays valid when memory below `f` is
unchanged. -/
theorem OptCosetListAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {q f n n' : ℕ}
    {l : List (Option (CosetF n n'))} (h : OptCosetListAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : OptCosetListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

namespace GlueFoldW

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-! #### The loop over the pieces -/

/-- The instruction bound of the iteration `i` (gluing the piece `i`), at the actual values. -/
def stepTime (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ} (P : Fin k → List (Vec n))
    (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n')) (i : ℕ) : ℕ :=
  if h : i < k then
    pickTime K w G G' (piecePts (restrF P i h.le)) (P ⟨i, h⟩) (piecePts (restrF P' i h.le))
        (P' ⟨i, h⟩)
        (glueF PF MO (LatticeCoW.hermiteOf HO) G G' i (restrF P i h.le) (restrF P' i h.le)
          (restrF C i h.le)) (C ⟨i, h⟩) +
      VecCatW.time (piecePts (restrF P i h.le)).length (P ⟨i, h⟩).length +
      VecCatW.time (piecePts (restrF P' i h.le)).length (P' ⟨i, h⟩).length + 60
  else 0

/-- The cell bound of the iteration `i`, at the actual values. -/
def stepAlloc (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ} (P : Fin k → List (Vec n))
    (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n')) (i : ℕ) : ℕ :=
  if h : i < k then
    pickAlloc K w G G' (piecePts (restrF P i h.le)) (P ⟨i, h⟩) (piecePts (restrF P' i h.le))
        (P' ⟨i, h⟩)
        (glueF PF MO (LatticeCoW.hermiteOf HO) G G' i (restrF P i h.le) (restrF P' i h.le)
          (restrF C i h.le)) (C ⟨i, h⟩) +
      VecCatW.alloc (piecePts (restrF P i h.le)).length (P ⟨i, h⟩).length +
      VecCatW.alloc (piecePts (restrF P' i h.le)).length (P' ⟨i, h⟩).length
  else 0

/-- The instruction bound of the iterations `i, …, i + j - 1` and of the loop exit. -/
def restTime (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ} (P : Fin k → List (Vec n))
    (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n')) : ℕ → ℕ → ℕ
  | 0, _ => 2
  | j + 1, i => stepTime K w G G' P P' C i + restTime K w G G' P P' C j (i + 1) + 2

/-- The cell bound of the iterations `0, …, i - 1`. -/
def allocUpTo (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ} (P : Fin k → List (Vec n))
    (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n')) : ℕ → ℕ
  | 0 => 0
  | i + 1 => allocUpTo K w G G' P P' C i + stepAlloc K w G G' P P' C i

/-- The cell bound of the iterations grows with their number. -/
theorem allocUpTo_mono (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ}
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ}
    (P : Fin k → List (Vec n)) (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n'))
    {i j : ℕ} (h : i ≤ j) : allocUpTo K w G G' P P' C i ≤ allocUpTo K w G G' P P' C j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- The iteration: the pointers of the piece `kk`, the gluing step and the concatenations. -/
def body (K : GlueCodes PF MO HO) : Code .standard (Glue2W.zone K + 70) := ram[
  xI ← pP + one; xI ← xI + kk; xI ← *xI;
  yI ← pP' + one; yI ← yI + kk; yI ← *yI;
  cI ← pC + one; cI ← cI + kk; cI ← *cI;
  ⟪choose K⟫; ⟪catAt K Q xI⟫; ⟪catAt K Q' yI⟫; kk ← kk + one ]

/-- The loop invariant after `i` pieces: the accumulated optional coset is `glueF` of the first
`i` pieces and `Q`, `Q'` hold their concatenated point lists. -/
def Inv (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ} (P : Fin k → List (Vec n))
    (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n'))
    (x₀ : Data (Glue2W.zone K + 70)) (F₀ i : ℕ) (y : Data (Glue2W.zone K + 70)) : Prop :=
  ∃ hik : i ≤ k, y.regs kk = i ∧
    OptCosetAt w y.mem (y.regs Ac) (glueF PF MO (LatticeCoW.hermiteOf HO) G G' i
      (restrF P i hik) (restrF P' i hik) (restrF C i hik)) (y.regs frontier) ∧
    VecListAt w y.mem (y.regs Q) (piecePts (restrF P i hik)).get (y.regs frontier) ∧
    VecListAt w y.mem (y.regs Q') (piecePts (restrF P' i hik)).get (y.regs frontier) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + allocUpTo K w G G' P P' C i ∧
    (∀ a < F₀, y.mem a = x₀.mem a) ∧
    ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
      (q : ℕ) ≤ Glue2W.zone K + 52 → y.regs q = x₀.regs q

set_option maxHeartbeats 8000000 in
/-- **One iteration on the word RAM**: from the invariant after `i < k` pieces, the invariant
after `i + 1` pieces, within `stepTime i` instructions. -/
theorem body_step (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {x₀ : Data (Glue2W.zone K + 70)} {f F₀ : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hfF : f ≤ F₀) (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0)
    (hG : MatAt w x₀.mem (x₀.regs pg) G f) (hG' : MatAt w x₀.mem (x₀.regs pg') G' f)
    (hPs : DichotomyW.VecListListAt w x₀.mem (x₀.regs pP) (List.ofFn P) f)
    (hPs' : DichotomyW.VecListListAt w x₀.mem (x₀.regs pP') (List.ofFn P') f)
    (hCs : OptCosetListAt w x₀.mem (x₀.regs pC) (List.ofFn C) f)
    (hfit : Fits w (F₀ + allocUpTo K w G G' P P' C k))
    (y : Data (Glue2W.zone K + 70)) (i : ℕ) (hy : Inv K w G G' P P' C x₀ F₀ i y) (hik : i < k) :
    ∃ z, ExecWithin w (body K) y z (stepTime K w G G' P P' C i) ∧
      Inv K w G G' P P' C x₀ F₀ (i + 1) z := by
  obtain ⟨hik₀, hkk, hAc, hQ, hQ', hF0, hF1, hmem, hregs⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hAc hQ hQ' hF0 hF1
  obtain ⟨Pp, hPp⟩ : ∃ a, x₀.regs pP = a := ⟨_, rfl⟩
  obtain ⟨Pp', hPp'⟩ : ∃ a, x₀.regs pP' = a := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ a, x₀.regs pC = a := ⟨_, rfl⟩
  have hPi := vecListAt_ofFn hPs i hik
  have hPi' := vecListAt_ofFn hPs' i hik
  have hCi := optCosetAt_ofFn hCs i hik
  rw [hPp] at hPs hPi
  rw [hPp'] at hPs' hPi'
  rw [hPc] at hCs hCi
  have lP : Pp + k < f := by have := hPs.1; simpa using this
  have lP' : Pp' + k < f := by have := hPs'.1; simpa using this
  have lC : Pc + 1 + k ≤ f := by have := hCs.1; simpa using this
  obtain ⟨Xi, hXi⟩ : ∃ a, x₀.mem (Pp + 1 + i) = a := ⟨_, rfl⟩
  obtain ⟨Yi, hYi⟩ : ∃ a, x₀.mem (Pp' + 1 + i) = a := ⟨_, rfl⟩
  obtain ⟨Ci, hCi'⟩ : ∃ a, x₀.mem (Pc + 1 + i) = a := ⟨_, rfl⟩
  rw [hXi] at hPi
  rw [hYi] at hPi'
  rw [hCi'] at hCi
  have yPp : y.regs pP = Pp := by rw [hregs pP (by simp) (by simp), hPp]
  have yPp' : y.regs pP' = Pp' := by rw [hregs pP' (by simp) (by simp), hPp']
  have yPc : y.regs pC = Pc := by rw [hregs pC (by simp) (by simp), hPc]
  have yone : y.regs one = 1 := by rw [hregs one (by simp) (by simp), hone]
  have mX : y.mem (Pp + 1 + i) = Xi := by rw [hmem _ (by omega), hXi]
  have mY : y.mem (Pp' + 1 + i) = Yi := by rw [hmem _ (by omega), hYi]
  have mC : y.mem (Pc + 1 + i) = Ci := by rw [hmem _ (by omega), hCi']
  have hmf : ∀ a < f, y.mem a = x₀.mem a := fun a ha => hmem a (by omega)
  -- the bounds of this iteration
  obtain ⟨TP, hTP⟩ : ∃ T, pickTime K w G G' (piecePts (restrF P i hik.le)) (P ⟨i, hik⟩)
      (piecePts (restrF P' i hik.le)) (P' ⟨i, hik⟩)
      (glueF PF MO (LatticeCoW.hermiteOf HO) G G' i (restrF P i hik.le) (restrF P' i hik.le)
        (restrF C i hik.le)) (C ⟨i, hik⟩) = T := ⟨_, rfl⟩
  obtain ⟨AP, hAP⟩ : ∃ T, pickAlloc K w G G' (piecePts (restrF P i hik.le)) (P ⟨i, hik⟩)
      (piecePts (restrF P' i hik.le)) (P' ⟨i, hik⟩)
      (glueF PF MO (LatticeCoW.hermiteOf HO) G G' i (restrF P i hik.le) (restrF P' i hik.le)
        (restrF C i hik.le)) (C ⟨i, hik⟩) = T := ⟨_, rfl⟩
  obtain ⟨TV, hTV⟩ : ∃ T, VecCatW.time (piecePts (restrF P i hik.le)).length
      (P ⟨i, hik⟩).length = T := ⟨_, rfl⟩
  obtain ⟨TV', hTV'⟩ : ∃ T, VecCatW.time (piecePts (restrF P' i hik.le)).length
      (P' ⟨i, hik⟩).length = T := ⟨_, rfl⟩
  obtain ⟨AV, hAV⟩ : ∃ T, VecCatW.alloc (piecePts (restrF P i hik.le)).length
      (P ⟨i, hik⟩).length = T := ⟨_, rfl⟩
  obtain ⟨AV', hAV'⟩ : ∃ T, VecCatW.alloc (piecePts (restrF P' i hik.le)).length
      (P' ⟨i, hik⟩).length = T := ⟨_, rfl⟩
  have hst : stepTime K w G G' P P' C i = TP + TV + TV' + 60 := by
    rw [stepTime, dite_eq_left_of_eq_true (eq_true hik), ← hTP, ← hTV, ← hTV']
  have hsa : stepAlloc K w G G' P P' C i = AP + AV + AV' := by
    rw [stepAlloc, dite_eq_left_of_eq_true (eq_true hik), ← hAP, ← hAV, ← hAV']
  have hup : allocUpTo K w G G' P P' C (i + 1) = allocUpTo K w G G' P P' C i + (AP + AV + AV') :=
    by rw [← hsa]; rfl
  have hle := allocUpTo_mono K w G G' P P' C (show i + 1 ≤ k from hik)
  rw [hst]
  have f₁ : Fits w (Pp + 1) := hfit.of_le (by omega)
  have f₂ : Fits w (Pp + 1 + i) := hfit.of_le (by omega)
  have f₃ : Fits w (Pp' + 1) := hfit.of_le (by omega)
  have f₄ : Fits w (Pp' + 1 + i) := hfit.of_le (by omega)
  have f₅ : Fits w (Pc + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (Pc + 1 + i) := hfit.of_le (by omega)
  have f₇ : Fits w (i + 1) := hfit.of_le (by omega)
  -- 1. the pointers of the piece
  unfold body
  wram_exec [yPp, yPp', yPc, yone, hkk, mX, mY, mC]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have a₁ : x₁.regs xI = Xi := by subst hx₁; wram_simp
  have a₂ : x₁.regs yI = Yi := by subst hx₁; wram_simp
  have a₃ : x₁.regs cI = Ci := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (Glue2W.zone K + 70), q ≠ xI → q ≠ yI → q ≠ cI → x₁.regs q = y.regs q := by
    intro q e₁ e₂ e₃; subst hx₁; wram_simp
  -- 2. the gluing step
  obtain ⟨y₂, hy₂, hO₂, hF0₂, hF1₂, hm₂, hr₂⟩ := choose_exec K hw x₁ (G := G) (G' := G')
    (Qs := piecePts (restrF P i hik.le)) (Pi := P ⟨i, hik⟩) (Qs' := piecePts (restrF P' i hik.le))
    (Pi' := P' ⟨i, hik⟩) (Ao := glueF PF MO (LatticeCoW.hermiteOf HO) G G' i (restrF P i hik.le)
      (restrF P' i hik.le) (restrF C i hik.le)) (c := C ⟨i, hik⟩) (F := F) hGp hGp'
    (by rw [g₁ beta (by simp) (by simp) (by simp), hregs beta (by simp) (by simp), hbeta])
    (by rw [g₁ half (by simp) (by simp) (by simp), hregs half (by simp) (by simp), hhalf])
    (by rw [g₁ frontier (by simp) (by simp) (by simp), hF])
    (by rw [g₁ zero (by simp) (by simp) (by simp), hregs zero (by simp) (by simp), hzero])
    (by rw [g₁ one (by simp) (by simp) (by simp), yone])
    (by rw [g₁ pg (by simp) (by simp) (by simp), em₁, hregs pg (by simp) (by simp)]
        exact RatVec.matAt_mono (hG.mono_mem hmf) (by omega))
    (by rw [g₁ pg' (by simp) (by simp) (by simp), em₁, hregs pg' (by simp) (by simp)]
        exact RatVec.matAt_mono (hG'.mono_mem hmf) (by omega))
    (by rw [g₁ Q (by simp) (by simp) (by simp), em₁]; exact hQ)
    (by rw [a₁, em₁]; exact Proj.vecListAt_mono (hPi.mono_mem hmf) (by omega))
    (by rw [g₁ Q' (by simp) (by simp) (by simp), em₁]; exact hQ')
    (by rw [a₂, em₁]; exact Proj.vecListAt_mono (hPi'.mono_mem hmf) (by omega))
    (by rw [g₁ Ac (by simp) (by simp) (by simp), em₁]; exact hAc)
    (by rw [a₃, em₁]; exact (hCi.mono_mem hmf).mono (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂] at hO₂ hF0₂ hF1₂
  rw [hAP] at hF1₂
  -- 3. `Q ← Q ++ P i`
  wram_exec
  obtain ⟨y₃, hy₃, hQ₃, hfr₃, hm₃, hr₃⟩ := catAt_exec K hw y₂ Q xI (by simp) (by simp) (by simp)
    (L₁ := piecePts (restrF P i hik.le)) (L₂ := P ⟨i, hik⟩) (f := F₂) hF₂
    (by rw [hr₂ Q (by simp) (by simp) (by simp) (by simp), g₁ Q (by simp) (by simp) (by simp)]
        exact Proj.vecListAt_mono (hQ.mono_mem fun a ha => by rw [hm₂ a ha, em₁]) (by omega))
    (by rw [hr₂ xI (by simp) (by simp) (by simp) (by simp), a₁]
        exact Proj.vecListAt_mono ((hPi.mono_mem hmf).mono_mem fun a ha => by
          rw [hm₂ a (by omega), em₁]) (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₃ ?_
  rw [hAV] at hfr₃
  -- 4. `Q' ← Q' ++ P' i`
  wram_exec
  obtain ⟨y₄, hy₄, hQ₄, hfr₄, hm₄, hr₄⟩ := catAt_exec K hw y₃ Q' yI (by simp) (by simp) (by simp)
    (L₁ := piecePts (restrF P' i hik.le)) (L₂ := P' ⟨i, hik⟩) (f := F₂ + AV) hfr₃
    (by rw [hr₃ Q' (by simp) (by simp) (by simp), hr₂ Q' (by simp) (by simp) (by simp) (by simp),
          g₁ Q' (by simp) (by simp) (by simp)]
        exact Proj.vecListAt_mono (hQ'.mono_mem fun a ha => by
          rw [hm₃ a (by omega), hm₂ a ha, em₁]) (by omega))
    (by rw [hr₃ yI (by simp) (by simp) (by simp), hr₂ yI (by simp) (by simp) (by simp) (by simp),
          a₂]
        exact Proj.vecListAt_mono ((hPi'.mono_mem hmf).mono_mem fun a ha => by
          rw [hm₃ a (by omega), hm₂ a (by omega), em₁]) (by omega))
    (hfit.of_le (by omega))
  refine WP.of_execWithin hy₄ ?_
  rw [hAV'] at hfr₄
  -- 5. the next piece
  have kk₄ : y₄.regs kk = i := by
    rw [hr₄ kk (by simp) (by simp) (by simp), hr₃ kk (by simp) (by simp) (by simp),
      hr₂ kk (by simp) (by simp) (by simp) (by simp), g₁ kk (by simp) (by simp) (by simp), hkk]
  have Ac₄ : y₄.regs Ac = y₂.regs Ac := by
    rw [hr₄ Ac (by simp) (by simp) (by simp), hr₃ Ac (by simp) (by simp) (by simp)]
  have Q₄ : y₄.regs Q = y₃.regs Q := hr₄ Q (by simp) (by simp) (by simp)
  have one₄ : y₄.regs one = 1 := by
    rw [hr₄ one (by simp) (by simp) (by simp), hr₃ one (by simp) (by simp) (by simp),
      hr₂ one (by simp) (by simp) (by simp) (by simp), g₁ one (by simp) (by simp) (by simp), yone]
  wram_exec [kk₄, one₄]
  refine ⟨hik, by wram_simp, ?_, ?_, ?_, by wram_simp; omega, ?_, fun a ha => ?_,
    fun q hq hq' => ?_⟩
  · wram_simp
    rw [glueF_restrF_succ, Ac₄, hfr₄]
    exact OptCosetAt.mono (hO₂.mono_mem fun a ha => by rw [hm₄ a (by omega), hm₃ a ha])
      (by omega)
  · wram_simp
    rw [piecePts_restrF_succ, Q₄, hfr₄]
    exact Proj.vecListAt_mono (hQ₃.mono_mem fun a ha => by rw [hm₄ a (by rw [hfr₃] at ha; omega)])
      (by rw [hfr₃]; omega)
  · wram_simp
    rw [piecePts_restrF_succ]
    exact hQ₄
  · wram_simp; rw [hfr₄, hup]; omega
  · wram_simp
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), em₁, hmem a ha]
  · wram_simp
    have r₁ : q ≠ kk := Fin.ne_of_val_ne (by simp; omega)
    rw [hr₄ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      hr₃ q hq (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      hr₂ q hq (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
      g₁ q (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)), hregs q hq hq']

end GlueFoldW

namespace GlueFoldW

variable {PF : PointFilter} {MO : MembershipOracle} {HO : SquareHNFOracle}

/-- The loop over the pieces. -/
def loopC (K : GlueCodes PF MO HO) : Code .standard (Glue2W.zone K + 70) :=
  .loop (.lt kk kmax) (body K)

/-- **The loop on the word RAM**: from the invariant after `i` pieces, with `i + j = k`, the
invariant after all `k` pieces, within `restTime j i` instructions. -/
theorem loop_exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {x₀ : Data (Glue2W.zone K + 70)} {f F₀ : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hfF : f ≤ F₀) (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0) (hkmax : x₀.regs kmax = k)
    (hG : MatAt w x₀.mem (x₀.regs pg) G f) (hG' : MatAt w x₀.mem (x₀.regs pg') G' f)
    (hPs : DichotomyW.VecListListAt w x₀.mem (x₀.regs pP) (List.ofFn P) f)
    (hPs' : DichotomyW.VecListListAt w x₀.mem (x₀.regs pP') (List.ofFn P') f)
    (hCs : OptCosetListAt w x₀.mem (x₀.regs pC) (List.ofFn C) f)
    (hfit : Fits w (F₀ + allocUpTo K w G G' P P' C k)) :
    ∀ (j i : ℕ) (y : Data (Glue2W.zone K + 70)), i + j = k →
      Inv K w G G' P P' C x₀ F₀ i y →
      ∃ z, ExecWithin w (loopC K) y z (restTime K w G G' P P' C j i) ∧
        Inv K w G G' P P' C x₀ F₀ k z := by
  intro j
  induction j with
  | zero =>
    intro i y hij hy
    have hik : i = k := by omega
    subst hik
    refine ⟨y, ?_, hy⟩
    have hc : ¬(Cond.lt kk kmax).Holds y := by
      rw [Cond.holds_lt, hy.2.1, hy.2.2.2.2.2.2.2.2 kmax (by simp) (by simp), hkmax]
      exact lt_irrefl _
    exact (ExecWithin.loop_exit hc).mono (by simp [restTime])
  | succ j ih =>
    intro i y hij hy
    have hik : i < k := by omega
    have hc : (Cond.lt kk kmax).Holds y := by
      rw [Cond.holds_lt, hy.2.1, hy.2.2.2.2.2.2.2.2 kmax (by simp) (by simp), hkmax]
      exact hik
    obtain ⟨z, hz, hz'⟩ := body_step K hw hGp hGp' hfF hbeta hhalf hone hzero hG hG' hPs hPs' hCs
      hfit y i hy hik
    obtain ⟨z', hz'', hinv⟩ := ih (i + 1) z (by omega) hz'
    exact ⟨z', (ExecWithin.loop_iter hc hz hz'').mono (by simp [restTime]), hinv⟩

/-- **Gluing `k` pieces** (`glueF`, Lemma 5) on the word RAM: the zero map and the empty point
lists, then for each piece the gluing step `Glue2W` (skipped on an empty accumulated coset; the
empty coset for an empty piece) and the concatenation of the point lists. -/
def program (K : GlueCodes PF MO HO) : Code .standard (Glue2W.zone K + 70) := ram[
  ⟪init K⟫; ⟪loopC K⟫; res ← Ac ]

/-- The instruction bound of `glueF` at the actual sizes and heights. -/
def time (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ} (P : Fin k → List (Vec n))
    (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n')) : ℕ :=
  restTime K w G G' P P' C k 0 + 45

/-- The cell bound of `glueF` at the actual sizes and heights. -/
def alloc (K : GlueCodes PF MO HO) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ} (P : Fin k → List (Vec n))
    (P' : Fin k → List (Vec n')) (C : Fin k → Option (CosetF n n')) : ℕ :=
  allocUpTo K w G G' P P' C k + 10

set_option maxHeartbeats 4000000 in
/-- **Lemma 5 on the word RAM** (refining `glueF` exactly). For positive definite `G`, `G'`, the
pieces `P`, `P'` (`VecListListAt` of `List.ofFn P`, `List.ofFn P'`) and `C`
(`OptCosetListAt` of `List.ofFn C`) below the frontier `f`, the program leaves
`glueF PF MO (hermiteOf HO) G G' k P P' C` at `res` (`OptCosetAt`), within `time` instructions and
`alloc` cells; memory below `f` and the input registers are unchanged. -/
theorem exec (K : GlueCodes PF MO HO) {w : ℕ} (hw : 2 ≤ w) (x : Data (Glue2W.zone K + 70))
    {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {f : ℕ} (hGp : G.PosDef) (hGp' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hG' : MatAt w x.mem (x.regs pg') G' f)
    (hPs : DichotomyW.VecListListAt w x.mem (x.regs pP) (List.ofFn P) f)
    (hPs' : DichotomyW.VecListListAt w x.mem (x.regs pP') (List.ofFn P') f)
    (hCs : OptCosetListAt w x.mem (x.regs pC) (List.ofFn C) f)
    (hfit : Fits w (f + alloc K w G G' P P' C)) :
    ∃ y, ExecWithin w (program K) x y (time K w G G' P P' C) ∧
      OptCosetAt w y.mem (y.regs res)
        (glueF PF MO (LatticeCoW.hermiteOf HO) G G' k P P' C) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc K w G G' P P' C ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
        (q : ℕ) ≤ Glue2W.zone K + 46 → y.regs q = x.regs q := by
  obtain ⟨A, hA⟩ : ∃ A, allocUpTo K w G G' P P' C k = A := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, restTime K w G G' P P' C k 0 = T := ⟨_, rfl⟩
  have hal : alloc K w G G' P P' C = A + 10 := by rw [← hA]; rfl
  have hti : time K w G G' P P' C = T + 45 := by rw [← hT]; rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hk : x.mem (x.regs pP) = k := by have := hPs.2.1; simpa using this
  unfold program
  wram_exec
  -- 1. the initial accumulators
  obtain ⟨y₀, hy₀, hA₀, hQ₀, hQ₀', hfr₀, hkk₀, hkm₀, hone₀, hzero₀, -, hm₀, hr₀⟩ :=
    init_exec K hw x (n := n) (n' := n') (k := k) (F := f) hf hG.2.1 hG'.2.1 hk
      (hfit.of_le (by omega))
  refine WP.of_execWithin hy₀ ?_
  -- 2. the loop
  have J₀ : ∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
      (q : ℕ) ≤ Glue2W.zone K + 46 → y₀.regs q = x.regs q := hr₀
  have hI₀ : Inv K w G G' P P' C y₀ (f + 10) 0 y₀ := by
    refine ⟨Nat.zero_le _, hkk₀, ?_, ?_, ?_, by omega, by rw [hfr₀]; exact le_of_eq rfl,
      fun a _ => rfl, fun q _ _ => rfl⟩
    · rw [hfr₀] at hA₀ ⊢; exact hA₀
    · rw [hfr₀] at hQ₀ ⊢; exact hQ₀
    · rw [hfr₀] at hQ₀' ⊢; exact hQ₀'
  wram_exec
  obtain ⟨y₁, hy₁, hI₁⟩ := loop_exec K hw (x₀ := y₀) (f := f) (F₀ := f + 10) hGp hGp'
    (by omega) (by rw [J₀ beta (by simp) (by simp), hbeta])
    (by rw [J₀ half (by simp) (by simp), hhalf]) hone₀ hzero₀ hkm₀
    (by rw [J₀ pg (by simp) (by simp)]; exact hG.mono_mem hm₀)
    (by rw [J₀ pg' (by simp) (by simp)]; exact hG'.mono_mem hm₀)
    (by rw [J₀ pP (by simp) (by simp)]; exact hPs.mono_mem hm₀)
    (by rw [J₀ pP' (by simp) (by simp)]; exact hPs'.mono_mem hm₀)
    (by rw [J₀ pC (by simp) (by simp)]; exact hCs.mono_mem hm₀)
    (hfit.of_le (by omega)) k 0 y₀ (by omega) hI₀
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hkk₁, -, hO₁, -, -, hF0₁, hF1₁, hm₁, hr₁⟩ := hI₁
  -- 3. the result
  wram_exec
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₁ a (by omega), hm₀ a ha],
    fun q hq hq' => by wram_simp; rw [hr₁ q hq (by omega), J₀ q hq hq']⟩

/-- **Lemma 5 on renamed registers.** -/
theorem exec_rename (K : GlueCodes PF MO HO) {r' w : ℕ} (g : Fin (Glue2W.zone K + 70) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')} {f : ℕ} (hGp : G.PosDef)
    (hGp' : G'.PosDef) (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hG : MatAt w x.mem (x.regs (g pg)) G f)
    (hG' : MatAt w x.mem (x.regs (g pg')) G' f)
    (hPs : DichotomyW.VecListListAt w x.mem (x.regs (g pP)) (List.ofFn P) f)
    (hPs' : DichotomyW.VecListListAt w x.mem (x.regs (g pP')) (List.ofFn P') f)
    (hCs : OptCosetListAt w x.mem (x.regs (g pC)) (List.ofFn C) f)
    (hfit : Fits w (f + alloc K w G G' P P' C)) :
    ∃ y, ExecWithin w ((program K).rename g) x y (time K w G G' P P' C) ∧
      OptCosetAt w y.mem (y.regs (g res))
        (glueF PF MO (LatticeCoW.hermiteOf HO) G G' k P P' C) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc K w G G' P P' C ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      (∀ q : Fin (Glue2W.zone K + 70), Glue2W.zone K + 40 ≤ (q : ℕ) →
        (q : ℕ) ≤ Glue2W.zone K + 46 → y.regs (g q) = x.regs (g q)) ∧
      ∀ i, (∀ k, g k ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec K hw (x.comap g) hGp hGp' hbeta hhalf hf hG hG' hPs hPs' hCs
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end GlueFoldW

end GlueW

end SingleExponentialLIP.WordRAM
