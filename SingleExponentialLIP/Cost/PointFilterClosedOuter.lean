import SingleExponentialLIP.Cost.PointFilterClosed
import SingleExponentialLIP.Cost.PointFilterClosedPolyB
import SingleExponentialLIP.WordRAM.CostMono2

/-!
# The point filter's time bound: the outer stages in closed form

The instruction bound of the total point filter of Corollary 1 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* is
`ttime = GuardW.time + GuardW.alloc + vtime + 30` (`WordRAM/Groups/PointFilter3.lean`), with
`vtime` the two coordinate stages (`CoordRecsW` for `X` in `C.src` and for `Y` in `C.rep`) plus
the tail `tailCost` (Lemma 10, the transversal loop and the union step) when both coordinate
record sets exist; the repaired bound `ttimeG` (`Cost/PointFilterClosed.lean`) charges `vtime` only
under the guard. This file puts everything except the tail in closed form, for **every** coset
(no validity, no guard): the guard (`GuardRankW`, `GramW`, `GensTestW`) and the coordinate stages
are polynomial in the dimensions, the rank `C.d`, the heights, the record counts and arities, and
the number of generators.

## Main definitions

* `tailT MC CLC L10 w G C X Y`: the tail charged by `vtime`, `tailCost` at the coordinate record
  sets when both exist, `0` otherwise.
* `outerCost G C X Y`: the guard (instructions and cells) and both coordinate stages (instructions
  and cells), so that `ttime = outerCost + tailT + 80` (`ttime_eq_outerCost_add`).
* `pfSize n n' d H R K k = n + n' + d + H + R + K + k + 1`: the size measure, for a bound `H` on
  the heights of `G`, `G'`, of the coset (`htCoset`) and of the entries of the records, `R` on the
  record counts, `K` on the arities (tuple lengths) and `k` on the number of generators.

## Main results

* Bits from heights: `famBits_le_of_ht`, `matBits_le_of_ht`, `gensB_le_of_htCoset`,
  `recBits_le_of_ht`, `tupMax_le_of`, and the Gram matrix `matBits_gram_le`
  (`≤ 2 (n² (3 H + 1) + 2)`, `ht_form_le`).
* **`outerCost_closedForm`**: there are absolute constants `A`, `e` with
  `outerCost G C X Y ≤ A · pfSize n n' C.d H R K k ^ e` under these bounds.
* **`ttime_le_closedForm_add_tail`**: `ttime MC CLC L10 w G G' C X Y ≤ A (2^{C.d} S)^e + tailT …`
  for every Lemma 10 code `L10` (so for `h.P`), `S = pfSize …`.
* **`ttimeG_le_closedForm_add_tail`**: the same for `ttimeG` with the tail charged only under the
  guard, and **`ttimeG_le_closedForm_of_not_guard`**: when the guard fails, the repaired bound is
  in closed form, `ttimeG … ≤ A (2^{C.d} S)^e`.

* Stages C and E of the tail (`stageCE`: the Gram matrix and its rows, the generators with
  inverses, the identity): `stageCE_closedForm`; with `tailCost_eq`, `tailT_le`, the three
  remaining terms `coreCost` (at the coordinate record sets: `coreT`) are isolated:
  **`ttime_le_closedForm_add_core`** (`ttime ≤ A (2^{C.d} S)^e + coreT …`, every coset) and
  **`ttimeG_le_closedForm_add_core`** (`ttimeG ≤ A (2^{C.d} S)^e + (coreT … if pfGuard G C)`),
  with absolute constants `A = outerConst + stageCEConst + 80`, `e = outerExp + stageCEExp`.

## What is not in closed form

The three terms of `coreCost`: Lemma 10's contract bound at `Q = C.gram G` (`ctime`, exponential in
the heights of `Q` as it stands, `Cost/PointFilterClosed.lean`; `ctimeBits` after the repair, whose
closed form needs bounds on the data-dependent counts of `Lemma10W.time`: `facL`, the generators of
`H`, the assignment's cost `AssignW.time`, the program lengths `progL`), the transversal loop
`HitsW.time` (+ `HitsW.alloc`) and the union step `AsmW.cost`. The sizes these need under the
guard (`|Ω|`, `|T|`, the generators of `J`, entries of isometries, coordinate records) are in
`Cost/PointFilterClosedSizes.lean`.
-/

namespace SingleExponentialLIP.WordRAM.PointFilterClosed

open Algorithm Algorithm.PointFilterF PointFilterW PointFilterW.Heights

/-! ### Bits from heights -/

section Bits

/-- A bound on the bits of the entries bounds `vecBits`. -/
theorem vecBits_le_of {k : ℕ} {v : Fin k → ℚ} {b : ℕ} (h : ∀ i, ratBits (v i) ≤ b) :
    vecBits v ≤ b :=
  Finset.sup_le fun i _ => h i

/-- A bound on the bits of the entries bounds `famBits`. -/
theorem famBits_le_of {m k : ℕ} {V : Fin m → Fin k → ℚ} {b : ℕ}
    (h : ∀ i j, ratBits (V i j) ≤ b) : famBits V ≤ b :=
  Finset.sup_le fun i _ => vecBits_le_of (h i)

/-- A bound on the bits of the entries bounds `matBits`. -/
theorem matBits_le_of {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ} {b : ℕ}
    (h : ∀ i j, ratBits (Q i j) ≤ b) : matBits Q ≤ b :=
  Finset.sup_le fun i _ => vecBits_le_of (h i)

/-- A bound on the bits of the entries bounds `intMatBits`. -/
theorem intMatBits_le_of {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} {b : ℕ}
    (h : ∀ i j, ratBits (A i j : ℚ) ≤ b) : intMatBits A ≤ b :=
  Finset.sup_le fun i _ => Finset.sup_le fun j _ => h i j

/-- A bound on the elements bounds `lmax`. -/
theorem lmax_le_of {l : List ℕ} {b : ℕ} (h : ∀ a ∈ l, a ≤ b) : lmax l ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    show max a (lmax l) ≤ b
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- A bound on the bits of the entries of the vectors bounds `recBits`. -/
theorem recBits_le_of {k : ℕ} {X : List (Record k)} {b : ℕ}
    (h : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ratBits (v i) ≤ b) : recBits X ≤ b :=
  lmax_le_of fun a ha => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact lmax_le_of fun c hc => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
      exact vecBits_le_of (h r hr v hv)

/-- A bound on the tuple lengths bounds `tupMax`. -/
theorem tupMax_le_of {k : ℕ} {X : List (Record k)} {K : ℕ} (h : ∀ r ∈ X, r.2.length ≤ K) :
    tupMax X ≤ K :=
  lmax_le_of fun a ha => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact h r hr

/-- Bits from heights for a family. -/
theorem famBits_le_of_ht {m k : ℕ} {V : Fin m → Fin k → ℚ} {H : ℕ} (h : ∀ i j, ht (V i j) ≤ H) :
    famBits V ≤ 2 * H :=
  famBits_le_of fun i j => (GramRealizeW.ratBits_le_two_mul_ht _).trans (by have := h i j; omega)

/-- Bits from heights for a matrix. -/
theorem matBits_le_of_ht {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ} {H : ℕ}
    (h : ∀ i j, ht (Q i j) ≤ H) : matBits Q ≤ 2 * H :=
  matBits_le_of fun i j => (GramRealizeW.ratBits_le_two_mul_ht _).trans (by have := h i j; omega)

/-- Bits from heights for the records. -/
theorem recBits_le_of_ht {k : ℕ} {X : List (Record k)} {H : ℕ}
    (h : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) : recBits X ≤ 2 * H :=
  recBits_le_of fun r hr v hv i =>
    (GramRealizeW.ratBits_le_two_mul_ht _).trans (by have := h r hr v hv i; omega)

variable {n n' : ℕ}

/-- The bits of the reference basis. -/
theorem famBits_src_le {C : CosetF n n'} {H : ℕ} (hC : htCoset C ≤ H) : famBits C.src ≤ 2 * H :=
  famBits_le_of_ht (htCoset_le_iff.1 hC).1

/-- The bits of the representative images. -/
theorem famBits_rep_le {C : CosetF n n'} {H : ℕ} (hC : htCoset C ≤ H) : famBits C.rep ≤ 2 * H :=
  famBits_le_of_ht (htCoset_le_iff.1 hC).2.1

/-- The bits of the generators. -/
theorem gensB_le_of_htCoset {C : CosetF n n'} {H : ℕ} (hC : htCoset C ≤ H) : gensB C ≤ 2 * H :=
  lmax_le_of fun a ha => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    exact intMatBits_le_of fun i j => (GramRealizeW.ratBits_le_two_mul_ht _).trans
      (by have := (htCoset_le_iff.1 hC).2.2 g hg i j; omega)

/-- **The bits of the Gram matrix `C.gram G`**: at most `2 (n² (3 H + 1) + 2)` (`ht_form_le`). -/
theorem matBits_gram_le {G : Matrix (Fin n) (Fin n) ℚ} {C : CosetF n n'} {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hC : htCoset C ≤ H) :
    matBits (C.gram G) ≤ 2 * (n * n * (3 * H + 1) + 2) :=
  matBits_le_of fun i j => (GramRealizeW.ratBits_le_two_mul_ht _).trans
    (Nat.mul_le_mul_left 2 (show ht (form G (C.src i) (C.src j)) ≤ n * n * (3 * H + 1) + 2 from
      ht_form_le hG (fun l => (htCoset_le_iff.1 hC).1 i l) (fun l => (htCoset_le_iff.1 hC).1 j l)))

end Bits

/-! ### The outer stages -/

section Outer

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- **The tail charged by `vtime`**: `tailCost` at the coordinate record sets of `X` in `C.src` and
of `Y` in `C.rep` when both exist, `0` otherwise. -/
def tailT (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (X : List (Record n)) (Y : List (Record n')) : ℕ :=
  ((coordRecords C.src X).bind fun X₀ => (coordRecords C.rep Y).map fun Y₀ =>
    tailCost MC CLC L10 w G C X₀ Y₀).getD 0

/-- **The outer stages**: the guard (instructions and cells) and the two coordinate stages
(instructions and cells). -/
def outerCost {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) : ℕ :=
  GuardW.time G C + GuardW.alloc G C +
    (CoordRecsW.time n C.d (bX C X) X.length (tupMax X) +
      CoordRecsW.alloc n C.d (bX C X) X.length (tupMax X) +
      CoordRecsW.time n' C.d (bY C Y) Y.length (tupMax Y) +
      CoordRecsW.alloc n' C.d (bY C Y) Y.length (tupMax Y))

/-- `ttime` is the outer stages, the tail and `80`. -/
theorem ttime_eq_outerCost_add (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) :
    ttime MC CLC L10 w G G' C X Y = outerCost G C X Y + tailT MC CLC L10 w G C X Y + 80 := by
  unfold ttime vtime outerCost tailT
  omega

/-- `ttimeG` is the outer stages, the tail under the guard, and `80`, or less. -/
theorem ttimeG_le_outerCost_add (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (C : CosetF n n') (X : List (Record n))
    (Y : List (Record n')) :
    ttimeG MC CLC L10 w G G' C X Y ≤
      outerCost G C X Y + (if pfGuard G C then tailT MC CLC L10 w G C X Y else 0) + 80 := by
  unfold ttimeG
  split_ifs with hg
  · have := ttime_eq_outerCost_add MC CLC L10 w G G' C X Y
    unfold ttime at this
    omega
  · unfold outerCost
    omega

/-- The size measure: dimensions, rank, height bound, record count bound, arity bound and
generator count bound, plus one. -/
def pfSize (n n' d H R K k : ℕ) : ℕ := n + n' + d + H + R + K + k + 1

/-- The size of the domain of the closed form. -/
def outerSz (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2

/-- The common bit bound of the outer stages, for dimension bound `a` and height bound `H`. -/
def outerBits (a H : ℕ) : ℕ := 2 * (a * a * (3 * H + 1) + 2) + 2 * H

/-- The outer stages at uniform arguments: dimension bound `a`, rank `d`, height bound `H`, record
count bound `R`, arity bound `K`, generator count bound `k`. -/
def outerBound (a d H R K k : ℕ) : ℕ :=
  GuardRankW.time a d (outerBits a H) + GramW.time a d (outerBits a H) +
    GensTestW.time k d (outerBits a H) + 40 +
    (GuardRankW.alloc a d (outerBits a H) + GramW.alloc a d (outerBits a H) +
      GensTestW.alloc k d (outerBits a H)) +
    2 * (CoordRecsW.time a d (outerBits a H) R K + CoordRecsW.alloc a d (outerBits a H) R K)

/-- **The outer stages at the uniform arguments are polynomial** in the size. -/
theorem outerBound_polyB :
    PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      outerBound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have h1 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h2 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h3 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h4 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h5 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h6 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  unfold outerBound outerBits
  fun_prop

/-- **The outer stages are at most the uniform bound** (`CostMono2`'s monotonicity lemmas through
`gcongr`), under bounds `H` on the heights of `G`, of the coset and of the records, `R` on the
record counts, `K` on the arities and `k` on the number of generators. -/
theorem outerCost_le_outerBound {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} {H R K k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H)
    (hC : htCoset C ≤ H) (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hXR : X.length ≤ R) (hYR : Y.length ≤ R)
    (hXK : ∀ r ∈ X, r.2.length ≤ K) (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    outerCost G C X Y ≤ outerBound (n + n') C.d H R K k := by
  have ha : n ≤ n + n' := Nat.le_add_right n n'
  have ha' : n' ≤ n + n' := Nat.le_add_left n' n
  have hB : 2 * H ≤ outerBits (n + n') H := by unfold outerBits; omega
  have hsrc : famBits C.src ≤ outerBits (n + n') H := (famBits_src_le hC).trans hB
  have hβG : βG G C ≤ outerBits (n + n') H :=
    max_le ((matBits_le_of_ht hG).trans hB) hsrc
  have hgram : matBits (C.gram G) ≤ outerBits (n + n') H := by
    have h1 := matBits_gram_le hG hC
    have h2 : n * n ≤ (n + n') * (n + n') := Nat.mul_le_mul ha ha
    have h3 : n * n * (3 * H + 1) ≤ (n + n') * (n + n') * (3 * H + 1) :=
      Nat.mul_le_mul_right _ h2
    unfold outerBits
    omega
  have hβI : GuardW.βI G C ≤ outerBits (n + n') H :=
    max_le hgram ((gensB_le_of_htCoset hC).trans hB)
  have hbX : bX C X ≤ outerBits (n + n') H := max_le hsrc ((recBits_le_of_ht hX).trans hB)
  have hbY : bY C Y ≤ outerBits (n + n') H :=
    max_le ((famBits_rep_le hC).trans hB) ((recBits_le_of_ht hY).trans hB)
  have hKX := tupMax_le_of hXK
  have hKY := tupMax_le_of hYK
  have g1 : GuardW.time G C ≤ GuardRankW.time (n + n') C.d (outerBits (n + n') H) +
      GramW.time (n + n') C.d (outerBits (n + n') H) +
      GensTestW.time k C.d (outerBits (n + n') H) + 40 := by
    unfold GuardW.time
    gcongr
  have g2 : GuardW.alloc G C ≤ GuardRankW.alloc (n + n') C.d (outerBits (n + n') H) +
      GramW.alloc (n + n') C.d (outerBits (n + n') H) +
      GensTestW.alloc k C.d (outerBits (n + n') H) := by
    unfold GuardW.alloc
    gcongr
  have c1 : CoordRecsW.time n C.d (bX C X) X.length (tupMax X) ≤
      CoordRecsW.time (n + n') C.d (outerBits (n + n') H) R K := by gcongr
  have c2 : CoordRecsW.alloc n C.d (bX C X) X.length (tupMax X) ≤
      CoordRecsW.alloc (n + n') C.d (outerBits (n + n') H) R K := by gcongr
  have c3 : CoordRecsW.time n' C.d (bY C Y) Y.length (tupMax Y) ≤
      CoordRecsW.time (n + n') C.d (outerBits (n + n') H) R K := by gcongr
  have c4 : CoordRecsW.alloc n' C.d (bY C Y) Y.length (tupMax Y) ≤
      CoordRecsW.alloc (n + n') C.d (outerBits (n + n') H) R K := by gcongr
  unfold outerCost outerBound
  omega

/-- **The outer stages in closed form**: there are absolute constants `A`, `e` such that for every
coset `C` (no validity hypothesis) and bounds `H` (heights of `G`, of the coset and of the record
entries), `R` (record counts), `K` (arities), `k` (generators),
`outerCost G C X Y ≤ A · pfSize n n' C.d H R K k ^ e`. -/
theorem outerCost_closedForm : ∃ A e : ℕ, ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (X : List (Record n)) (Y : List (Record n')) (H R K k : ℕ),
    (∀ i j, ht (G i j) ≤ H) → htCoset C ≤ H → (∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) →
    (∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) → X.length ≤ R → Y.length ≤ R →
    (∀ r ∈ X, r.2.length ≤ K) → (∀ r ∈ Y, r.2.length ≤ K) → C.gens.length ≤ k →
    outerCost G C X Y ≤ A * pfSize n n' C.d H R K k ^ e := by
  obtain ⟨A, e, hAe⟩ := outerBound_polyB
  refine ⟨A, e, fun {n n'} G C X Y H R K k hG hC hX hY hXR hYR hXK hYK hk => ?_⟩
  have h1 := outerCost_le_outerBound hG hC hX hY hXR hYR hXK hYK hk
  have h2 := hAe (n + n', C.d, H, R, K, k)
  have e₁ : outerSz (n + n', C.d, H, R, K, k) + 1 = pfSize n n' C.d H R K k := rfl
  calc outerCost G C X Y ≤ outerBound (n + n') C.d H R K k := h1
    _ ≤ A * (outerSz (n + n', C.d, H, R, K, k) + 1) ^ e := h2
    _ = A * pfSize n n' C.d H R K k ^ e := by rw [e₁]

/-- The constant `A` of `outerCost_closedForm`. -/
noncomputable def outerConst : ℕ := outerCost_closedForm.choose

/-- The exponent `e` of `outerCost_closedForm`. -/
noncomputable def outerExp : ℕ := outerCost_closedForm.choose_spec.choose

/-- **The outer stages in closed form, with named constants.** -/
theorem outerCost_le {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} {H R K k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H)
    (hC : htCoset C ≤ H) (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hXR : X.length ≤ R) (hYR : Y.length ≤ R)
    (hXK : ∀ r ∈ X, r.2.length ≤ K) (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    outerCost G C X Y ≤ outerConst * pfSize n n' C.d H R K k ^ outerExp :=
  outerCost_closedForm.choose_spec.choose_spec G C X Y H R K k hG hC hX hY hXR hYR hXK hYK hk

/-- `A x + 80 ≤ (A + 80) (2^d x)^e` for `x ≥ 1`. -/
theorem outer_arith {A e d x : ℕ} (hx : 1 ≤ x) :
    A * x ^ e + 80 ≤ (A + 80) * (2 ^ d * x) ^ e := by
  have h1 : x ^ e ≤ (2 ^ d * x) ^ e :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)) e
  have h2 : 1 ≤ (2 ^ d * x) ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.two_pow_pos d) hx)
  calc A * x ^ e + 80 ≤ A * (2 ^ d * x) ^ e + 80 * (2 ^ d * x) ^ e :=
        Nat.add_le_add (Nat.mul_le_mul_left A h1) (by omega)
    _ = (A + 80) * (2 ^ d * x) ^ e := (add_mul A 80 _).symm

/-- **The time of the point filter, all but the tail in closed form** (the unrepaired bound
`ttime`, hence `(oldP h).time` for `L10 = lemma10Code h.lemma10Codes`): with
`S = pfSize n n' C.d H R K k`,
`ttime MC CLC L10 w G G' C X Y ≤ (A + 80) (2^{C.d} S)^e + tailT MC CLC L10 w G C X Y`, for every
coset. -/
theorem ttime_le_closedForm_add_tail (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {H R K k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H) (hC : htCoset C ≤ H)
    (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hXR : X.length ≤ R) (hYR : Y.length ≤ R) (hXK : ∀ r ∈ X, r.2.length ≤ K)
    (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    ttime MC CLC L10 w G G' C X Y ≤
      (outerConst + 80) * (2 ^ C.d * pfSize n n' C.d H R K k) ^ outerExp +
        tailT MC CLC L10 w G C X Y := by
  rw [ttime_eq_outerCost_add]
  have h1 := outerCost_le hG hC hX hY hXR hYR hXK hYK hk
  have h2 := outer_arith (A := outerConst) (e := outerExp) (d := C.d)
    (x := pfSize n n' C.d H R K k) (by unfold pfSize; omega)
  omega

/-- **The repaired bound, all but the tail in closed form**: with `S = pfSize n n' C.d H R K k`,
`ttimeG MC CLC L10 w G G' C X Y ≤ (A + 80) (2^{C.d} S)^e + (tailT … if pfGuard G C, else 0)`. -/
theorem ttimeG_le_closedForm_add_tail (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {H R K k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H) (hC : htCoset C ≤ H)
    (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hXR : X.length ≤ R) (hYR : Y.length ≤ R) (hXK : ∀ r ∈ X, r.2.length ≤ K)
    (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    ttimeG MC CLC L10 w G G' C X Y ≤
      (outerConst + 80) * (2 ^ C.d * pfSize n n' C.d H R K k) ^ outerExp +
        (if pfGuard G C then tailT MC CLC L10 w G C X Y else 0) := by
  have h0 := ttimeG_le_outerCost_add MC CLC L10 w G G' C X Y
  have h1 := outerCost_le hG hC hX hY hXR hYR hXK hYK hk
  have h2 := outer_arith (A := outerConst) (e := outerExp) (d := C.d)
    (x := pfSize n n' C.d H R K k) (by unfold pfSize; omega)
  omega

/-- **The repaired bound in closed form when the guard fails**: for a coset failing `pfGuard`,
`ttimeG MC CLC L10 w G G' C X Y ≤ (A + 80) (2^{C.d} S)^e`, `S = pfSize n n' C.d H R K k`, with
absolute constants (no code constant enters). -/
theorem ttimeG_le_closedForm_of_not_guard (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {H R K k : ℕ} (hg : ¬ pfGuard G C) (hG : ∀ i j, ht (G i j) ≤ H)
    (hC : htCoset C ≤ H) (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hXR : X.length ≤ R) (hYR : Y.length ≤ R)
    (hXK : ∀ r ∈ X, r.2.length ≤ K) (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    ttimeG MC CLC L10 w G G' C X Y ≤
      (outerConst + 80) * (2 ^ C.d * pfSize n n' C.d H R K k) ^ outerExp := by
  have h := ttimeG_le_closedForm_add_tail MC CLC L10 w (G' := G') hG hC hX hY hXR hYR hXK hYK hk
  rwa [ite_eq_right hg, Nat.add_zero] at h

/-- **The point filter of the final theorem, all but the tail in closed form**: for
`h : CitedResults`, `h.P.time w G G' C X Y ≤ (A + 80) (2^{C.d} S)^e + (tailT … if pfGuard G C,
else 0)` with the codes `h.MC`, `h.CLC`, `lemma10CodeBits h.lemma10Codes` (`h.P` is the repaired
code `pointFilterCodeFixed`, whose time is `ttimeG`). -/
theorem time_P_le_closedForm_add_tail (h : CitedResults) (w : ℕ) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} {H R K k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H)
    (hC : htCoset C ≤ H) (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hXR : X.length ≤ R) (hYR : Y.length ≤ R)
    (hXK : ∀ r ∈ X, r.2.length ≤ K) (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    h.P.time w G G' C X Y ≤
      (outerConst + 80) * (2 ^ C.d * pfSize n n' C.d H R K k) ^ outerExp +
        (if pfGuard G C then tailT h.MC h.CLC (lemma10CodeBits h.lemma10Codes) w G C X Y
          else 0) :=
  ttimeG_le_closedForm_add_tail _ _ _ w hG hC hX hY hXR hYR hXK hYK hk

end Outer

/-! ### Stages C and E of the tail, and the three remaining terms -/

section Core

variable {M : MembershipOracle} {CL : CanonLabelingOracle} {P16 : QuotientSolvableRadicalOracle}
  {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle} {O6 : QuotientCentralizerOracle}
  {OL : SimpleQuotientRepOracle}

/-- **The three terms of the tail without a closed form**, at the coordinate record sets `X₀`,
`Y₀`: Lemma 10's contract bound at `Q = C.gram G` (stage D), the transversal loop (`HitsW`, stage F;
instructions and cells) and the union step (`AsmW`, stage G). -/
def coreCost (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (X₀ Y₀ : List (Record C.d)) : ℕ :=
  L10.time w (C.gram G) C.gens +
    (HitsW.time MC CLC (l10Out M P16 O15 O11 O6 OL C).m
        (l10Out M P16 O15 O11 O6 OL C).gens.length (l10Out M P16 O15 O11 O6 OL C).perms.length
        (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀ +
      HitsW.alloc MC CLC (l10Out M P16 O15 O11 O6 OL C).m
        (l10Out M P16 O15 O11 O6 OL C).gens.length (l10Out M P16 O15 O11 O6 OL C).perms.length
        (C.gram G) (l10Out M P16 O15 O11 O6 OL C).T X₀ Y₀) +
    AsmW.cost MC C (C.gram G) (hitsOf CL M P16 O15 O11 O6 OL G C X₀ Y₀)

/-- The three remaining terms at the coordinate record sets when both exist, `0` otherwise. -/
def coreT (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (X : List (Record n)) (Y : List (Record n')) : ℕ :=
  ((coordRecords C.src X).bind fun X₀ => (coordRecords C.rep Y).map fun Y₀ =>
    coreCost MC CLC L10 w G C X₀ Y₀).getD 0

/-- **Stages C and E**: the Gram matrix with its rows and the generators with inverses
(`timeC`, `allocC`), the identity (`GLOneW`), and the constants of `tailCost`. -/
def stageCE {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (C : CosetF n n') : ℕ :=
  timeC G C + allocC G C + (GLOneW.time C.d + 10 + GLOneW.alloc C.d) + 70

/-- `tailCost` is stages C and E plus the three remaining terms. -/
theorem tailCost_eq (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (X₀ Y₀ : List (Record C.d)) :
    tailCost MC CLC L10 w G C X₀ Y₀ = stageCE G C + coreCost MC CLC L10 w G C X₀ Y₀ := by
  unfold tailCost stageCE coreCost
  omega

/-- The tail is at most stages C and E plus the three remaining terms. -/
theorem tailT_le (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (X : List (Record n)) (Y : List (Record n')) :
    tailT MC CLC L10 w G C X Y ≤ stageCE G C + coreT MC CLC L10 w G C X Y := by
  unfold tailT coreT
  rcases coordRecords C.src X with _ | X₀
  · simp
  · rcases coordRecords C.rep Y with _ | Y₀
    · simp
    · simp only [Option.bind_some, Option.map_some, Option.getD_some]
      rw [tailCost_eq]

/-- Stages C and E at uniform arguments: dimension bound `a`, rank `d`, height bound `H`, generator
count bound `k`. -/
def stageCEBound (a d H k : ℕ) : ℕ :=
  GramW.time a d (outerBits a H) + PointFilterW.RowsW.time d d +
    RadicalRemovalW.GLPairsOfW.time k d (outerBits a H) + 30 +
    (GramW.alloc a d (outerBits a H) + PointFilterW.RowsW.alloc d d +
      RadicalRemovalW.GLPairsOfW.alloc k d (outerBits a H)) +
    (GLOneW.time d + 10 + GLOneW.alloc d) + 70

/-- **Stages C and E at the uniform arguments are polynomial.** -/
theorem stageCEBound_polyB :
    PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      stageCEBound x.1 x.2.1 x.2.2.1 x.2.2.2.2.2) := by
  have h1 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h2 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h3 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  have h6 : PolyB outerSz (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2) :=
    PolyB.of_le_size fun x => by unfold outerSz; omega
  unfold stageCEBound outerBits
  fun_prop

/-- Stages C and E are at most the uniform bound. -/
theorem stageCE_le_stageCEBound {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {C : CosetF n n'}
    {H k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H) (hC : htCoset C ≤ H) (hk : C.gens.length ≤ k) :
    stageCE G C ≤ stageCEBound (n + n') C.d H k := by
  have ha : n ≤ n + n' := Nat.le_add_right n n'
  have hB : 2 * H ≤ outerBits (n + n') H := by unfold outerBits; omega
  have hβG : βG G C ≤ outerBits (n + n') H :=
    max_le ((matBits_le_of_ht hG).trans hB) ((famBits_src_le hC).trans hB)
  have hgB : gensB C ≤ outerBits (n + n') H := (gensB_le_of_htCoset hC).trans hB
  have c1 : timeC G C ≤ GramW.time (n + n') C.d (outerBits (n + n') H) +
      PointFilterW.RowsW.time C.d C.d +
      RadicalRemovalW.GLPairsOfW.time k C.d (outerBits (n + n') H) + 30 := by
    unfold timeC
    gcongr
  have c2 : allocC G C ≤ GramW.alloc (n + n') C.d (outerBits (n + n') H) +
      PointFilterW.RowsW.alloc C.d C.d +
      RadicalRemovalW.GLPairsOfW.alloc k C.d (outerBits (n + n') H) := by
    unfold allocC
    gcongr
  unfold stageCE stageCEBound
  omega

/-- **Stages C and E in closed form**: absolute constants `A`, `e` with
`stageCE G C ≤ A · pfSize n n' C.d H 0 0 k ^ e`. -/
theorem stageCE_closedForm : ∃ A e : ℕ, ∀ {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (C : CosetF n n') (H k : ℕ), (∀ i j, ht (G i j) ≤ H) → htCoset C ≤ H →
    C.gens.length ≤ k → stageCE G C ≤ A * pfSize n n' C.d H 0 0 k ^ e := by
  obtain ⟨A, e, hAe⟩ := stageCEBound_polyB
  refine ⟨A, e, fun {n n'} G C H k hG hC hk => ?_⟩
  have h1 := stageCE_le_stageCEBound hG hC hk
  have h2 := hAe (n + n', C.d, H, 0, 0, k)
  have e₁ : outerSz (n + n', C.d, H, 0, 0, k) + 1 = pfSize n n' C.d H 0 0 k := rfl
  calc stageCE G C ≤ stageCEBound (n + n') C.d H k := h1
    _ ≤ A * (outerSz (n + n', C.d, H, 0, 0, k) + 1) ^ e := h2
    _ = A * pfSize n n' C.d H 0 0 k ^ e := by rw [e₁]

/-- The constant of `stageCE_closedForm`. -/
noncomputable def stageCEConst : ℕ := stageCE_closedForm.choose

/-- The exponent of `stageCE_closedForm`. -/
noncomputable def stageCEExp : ℕ := stageCE_closedForm.choose_spec.choose

/-- `A x^e + B y^f + 80 ≤ (A + B + 80) (2^d x)^{e + f}` for `1 ≤ y ≤ x`. -/
theorem core_arith {A B e f d x y : ℕ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    A * x ^ e + B * y ^ f + 80 ≤ (A + B + 80) * (2 ^ d * x) ^ (e + f) := by
  have hx : 1 ≤ x := hy.trans hyx
  have hX : x ≤ 2 ^ d * x := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
  have hX1 : 1 ≤ 2 ^ d * x := hx.trans hX
  have h1 : x ^ e ≤ (2 ^ d * x) ^ (e + f) :=
    (Nat.pow_le_pow_left hX e).trans (Nat.pow_le_pow_right hX1 (Nat.le_add_right e f))
  have h2 : y ^ f ≤ (2 ^ d * x) ^ (e + f) :=
    (Nat.pow_le_pow_left (hyx.trans hX) f).trans (Nat.pow_le_pow_right hX1 (Nat.le_add_left f e))
  have h3 : 1 ≤ (2 ^ d * x) ^ (e + f) := Nat.one_le_pow _ _ hX1
  calc A * x ^ e + B * y ^ f + 80 ≤
        A * (2 ^ d * x) ^ (e + f) + B * (2 ^ d * x) ^ (e + f) + 80 * (2 ^ d * x) ^ (e + f) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A h1) (Nat.mul_le_mul_left B h2))
          (by omega)
    _ = (A + B + 80) * (2 ^ d * x) ^ (e + f) := by ring

/-- **The time of the point filter with everything but the three remaining terms in closed form**
(unrepaired bound `ttime`, every coset): with `S = pfSize n n' C.d H R K k`,
`ttime MC CLC L10 w G G' C X Y ≤ A (2^{C.d} S)^e + coreT MC CLC L10 w G C X Y`, absolute `A`,
`e`. -/
theorem ttime_le_closedForm_add_core (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {H R K k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H) (hC : htCoset C ≤ H)
    (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hXR : X.length ≤ R) (hYR : Y.length ≤ R) (hXK : ∀ r ∈ X, r.2.length ≤ K)
    (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    ttime MC CLC L10 w G G' C X Y ≤
      (outerConst + stageCEConst + 80) *
          (2 ^ C.d * pfSize n n' C.d H R K k) ^ (outerExp + stageCEExp) +
        coreT MC CLC L10 w G C X Y := by
  rw [ttime_eq_outerCost_add]
  have h1 := outerCost_le hG hC hX hY hXR hYR hXK hYK hk
  have h2 := stageCE_closedForm.choose_spec.choose_spec G C H k hG hC hk
  change stageCE G C ≤ stageCEConst * pfSize n n' C.d H 0 0 k ^ stageCEExp at h2
  have h3 := tailT_le MC CLC L10 w G C X Y
  have h4 := core_arith (A := outerConst) (B := stageCEConst) (e := outerExp) (f := stageCEExp)
    (d := C.d) (x := pfSize n n' C.d H R K k) (y := pfSize n n' C.d H 0 0 k)
    (by unfold pfSize; omega) (by unfold pfSize; omega)
  omega

/-- **The repaired bound with everything but the three remaining terms in closed form**: with
`S = pfSize n n' C.d H R K k`, `ttimeG MC CLC L10 w G G' C X Y ≤ A (2^{C.d} S)^e +
(coreT MC CLC L10 w G C X Y if pfGuard G C, else 0)`. Under the guard, `coreT` is Lemma 10's bound
at `Q = C.gram G`, the transversal loop and the union step, at the coordinate record sets. -/
theorem ttimeG_le_closedForm_add_core (MC : MembershipCode M) (CLC : CanonLabelingCode CL)
    (L10 : Lemma10Code M P16 O15 O11 O6 OL) (w : ℕ) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} {H R K k : ℕ} (hG : ∀ i j, ht (G i j) ≤ H) (hC : htCoset C ≤ H)
    (hX : ∀ r ∈ X, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H) (hY : ∀ r ∈ Y, ∀ v ∈ r.2, ∀ i, ht (v i) ≤ H)
    (hXR : X.length ≤ R) (hYR : Y.length ≤ R) (hXK : ∀ r ∈ X, r.2.length ≤ K)
    (hYK : ∀ r ∈ Y, r.2.length ≤ K) (hk : C.gens.length ≤ k) :
    ttimeG MC CLC L10 w G G' C X Y ≤
      (outerConst + stageCEConst + 80) *
          (2 ^ C.d * pfSize n n' C.d H R K k) ^ (outerExp + stageCEExp) +
        (if pfGuard G C then coreT MC CLC L10 w G C X Y else 0) := by
  have h0 := ttimeG_le_outerCost_add MC CLC L10 w G G' C X Y
  have h1 := outerCost_le hG hC hX hY hXR hYR hXK hYK hk
  have h2 := stageCE_closedForm.choose_spec.choose_spec G C H k hG hC hk
  change stageCE G C ≤ stageCEConst * pfSize n n' C.d H 0 0 k ^ stageCEExp at h2
  have h3 := tailT_le MC CLC L10 w G C X Y
  have h4 := core_arith (A := outerConst) (B := stageCEConst) (e := outerExp) (f := stageCEExp)
    (d := C.d) (x := pfSize n n' C.d H R K k) (y := pfSize n n' C.d H 0 0 k)
    (by unfold pfSize; omega) (by unfold pfSize; omega)
  split_ifs at h0 ⊢ <;> omega

end Core

end SingleExponentialLIP.WordRAM.PointFilterClosed
