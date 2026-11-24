import SingleExponentialLIP.Algorithm.Step4Co

/-!
# Level F: a first-order assembly (Lemma 18)

`Algorithm/AssemblyF.lean` implements Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* (§5.2, assembly of indexed point sets) as `assemblyF` on an
instance `AsmInst` whose pieces `P`, `P'` and pair cosets `C` are functions of the labels. The word
RAM stores only first-order data, so this module restates the recursion on a first-order instance
`AsmTab` and proves that it computes exactly `assemblyF`, for every fuel and every instance, with no
hypothesis; every result about `assemblyF` therefore transfers.

## The first-order instance (`AsmTab`)

The label dimension `w`, the label basis, the generators of the label group and the label lists
`Y`, `Z` are as in `AsmInst`. The pieces and pair cosets are tables:

* `P`: the source pieces, an association list `(label, piece)` (`asmPieceGet`: `[]` for a missing
  key);
* `P'`: the target pieces (`AsmTgtTab`): an association list keyed by source coordinates (`src`),
  or one keyed by target coordinates and read through a linear map `z ↦ (linApplyF s r z).getD 0`
  (`tgt`; Step 4's pieces `F'_{γ z}` for the representative `γ` of the label coset);
* `C`: the pair cosets (`AsmPairTab`): a table keyed by label pairs read by `asmLookup` (`src`; the
  first-call answers), or Step 4's table of fiber comparisons read by `step4LookupF` with the
  second label mapped by `γ` (`tgt`);
* `keysY`, `keysZ`: pending maps of the source and target labels (`AsmKey`: a translation
  `z ↦ a + z`, or a label map `z ↦ g z` given by the label basis and the matrix of `g`), applied
  head first (`asmKeys`) before every lookup.

`AsmTab.toInst` reads the `AsmInst` (`P y = asmPieceGet P (asmKeys keysY y)`, and so on).

## The recursion (`assemblyTabF`)

`asmTabStep`, `asmTabLeaf`, `asmTabLeafCand`, `asmTabSplit`, `asmTabSecond`, `asmTabTable` and
`asmTabFirst` mirror `asmStep`, …, `asmFirst` with first-order intermediate data:

* relabeling by a transversal element `t` (`AsmTab.relabel`): the labels `t⁻¹ Z` are computed and
  the label map `t` is pushed onto `keysZ`;
* the first calls (`AsmTab.firstCall`): the slices `Y_a`, `Z_{a'}` are computed and the
  translations by `a`, `a'` are pushed onto `keysY`, `keysZ` (the tables are shared);
* the second call (`AsmTab.secondCall`): the pieces `X_a = ⨆_{c ∈ Y_a} P_{a + c}` are tabulated over
  the new labels `π₁ Y` (likewise on the target side), the pair cosets are the table of first-call
  answers (`asmTabTable`), and the pending maps are cleared;
* Lemma 16's output (`AsmTab.splitOut`), the child bases (`AsmTab.splitB₁`, `AsmTab.splitB₂`), the
  restricted generators (`AsmTab.restrictGens`) and the merges (`asmMerge`) read only first-order
  data, exactly as in `AssemblyF.lean`.

## Main results

* **`assemblyTabF_eq`**: `assemblyTabF Bs F O H fuel G G' T = assemblyF Bs F O H fuel G G' T.toInst`
  for every fuel and every `T`. It rests on the child identities `AsmTab.relabel_toInst` and
  `AsmTab.firstCall_toInst` (definitional), `AsmTab.secondCall_toInst` (the tabulated slices vanish
  off the new labels, `asmSlicePts_eq_nil`), and on `asmTabTable_eq`, `asmTabSecond_toInst`,
  `asmTabStep_eq`.
* `assemblyTabF_correct`: Lemma 18's sandwich (30) for `assemblyTabF` (from `assemblyF_correct`).
* The call count: `asmTabCalls` and `asmTabTree` (the invocations made by `assemblyTabF`;
  `asmTabStep_congr`: a node depends on the recursive answers only through them) map to `asmCalls`
  and `asmTree` (`map_toInst_asmTabCalls`, `asmTabTree_eq`), so `asmTabTree_size_le` bounds the
  recursion of `assemblyTabF` by `2^{3(c+2) w} M²` nodes under the hypotheses of
  `asmTree_size_le`.
* Step 4: `step4Tab` (the first-order instance of a table of fiber comparisons),
  **`step4CoInst_eq_toInst`** (`step4CoInst … tbl = (step4Tab … tbl).toInst`), `step4InstF_eq_toInst`;
  the last transition of the coroutine runs `assemblyTabF` (`step4CoFinish_eq_assemblyTabF`,
  `step4CoAdvance_nil_eq_assemblyTabF`, `run_step4CoAdvance_pairs_assemblyTabF` on the completed
  table); `step4WithF_eq_assemblyTabF`.

## Why pending maps (and not only tables aligned with the labels)

`assemblyF` evaluates the pieces at points that need not be labels: the first calls and the second
call read `P (π₁ y + π₂ y)` for `y ∈ Y`, and after relabeling `P' (act t z)`, where `act t z = 0` for
`z` outside the label span. These points are labels when the split decomposes the label space (`G`
positive definite, labels in the span of an independent basis, the oracle specifications), as under
the hypotheses of `assemblyF_correct`, but not for arbitrary data. A table holding the pieces only
at the labels answers `[]` (or another label's piece) at such a point, where `assemblyF` reads the
function, and these values enter the point counts and the merges; so it could agree with
`assemblyF` only under hypotheses, whereas the coroutine theorems (`Step4Co.lean`) hold for every
answering function. Moreover Step 4's target pieces `z ↦ F'_{γ z}` are not finitely supported in
general: `γ z = 0` for every `z` off the rational span of the label basis (`coordsIn_eq_none_iff`),
so if some `x' ∈ X'` has `π_{E'} x' = 0` and the label basis does not span `ℚⁿ`, then
`F'_{γ z} = F'_0 ≠ []` for infinitely many `z`, and no finite table keyed by source coordinates
equals `step4CoInst … tbl`. The pending maps make every lookup of `assemblyF` exact. They are
first-order (vectors, bases and integer matrices); along a chain of first calls `keysY` gains one
translation per level and `keysZ` a label map and a translation, and both are cleared at every
second call, whose pieces are tabulated (keyed by its labels).
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### Pending key maps and tables -/

section Tables

/-- **A pending map of labels** (first-order): a translation `z ↦ a + z`, or the label map
`z ↦ g z` of a matrix `g ∈ GL_d(ℤ)` in a label basis (`CosetF.applyF` of the label coset with the
identity representative; `0` outside the span of the basis). -/
inductive AsmKey (n : ℕ) where
  /-- The translation `z ↦ a + z`. -/
  | shift (a : Vec n)
  /-- The label map of `g` in the basis `basis`. -/
  | act (d : ℕ) (basis : Fin d → Vec n) (g : GL (Fin d) ℤ)

/-- The value of a pending map at a label. -/
def AsmKey.eval : AsmKey n → Vec n → Vec n
  | .shift a, z => a + z
  | .act d basis g, z => (⟨d, basis, basis, []⟩ : CosetF n n).applyF g z

/-- A list of pending maps applied to a label, head first. -/
def asmKeys : List (AsmKey n) → Vec n → Vec n
  | [], z => z
  | k :: ks, z => asmKeys ks (k.eval z)

/-- Looking up a piece in an association list keyed by labels (`[]` for a missing key). -/
def asmPieceGet {k m : ℕ} (t : List (Vec k × List (Vec m))) (y : Vec k) : List (Vec m) :=
  (t.lookup y).getD []

/-- **The target pieces** (first-order): an association list keyed by source coordinates (`src`),
or one keyed by target coordinates and read through the linear map sending `s i` to `r i`
(`tgt`; `0` outside the span of `s`). -/
inductive AsmTgtTab (n n' : ℕ) where
  /-- Keyed by source coordinates. -/
  | src (t : List (Vec n × List (Vec n')))
  /-- Keyed by target coordinates, read through the map `s i ↦ r i`. -/
  | tgt (d : ℕ) (s : Fin d → Vec n) (r : Fin d → Vec n') (t : List (Vec n' × List (Vec n')))

/-- Reading the target pieces at a (source-coordinate) label. -/
def AsmTgtTab.get : AsmTgtTab n n' → Vec n → List (Vec n')
  | .src t, z => asmPieceGet t z
  | .tgt _ s r t, z => asmPieceGet t ((linApplyF s r z).getD 0)

/-- **The pair cosets** (first-order): a table keyed by pairs of source-coordinate labels, read by
`asmLookup` (`src`), or a table keyed by a source and a target label, read by `step4LookupF` with
the second label mapped by `s i ↦ r i` (`tgt`). -/
inductive AsmPairTab (n n' : ℕ) where
  /-- Keyed by pairs of source-coordinate labels. -/
  | src (t : List ((Vec n × Vec n) × Option (CosetF n n')))
  /-- Keyed by a source and a target label; the second label is read through `s i ↦ r i`. -/
  | tgt (d : ℕ) (s : Fin d → Vec n) (r : Fin d → Vec n')
      (t : List ((Vec n × Vec n') × Option (CosetF n n')))

/-- Reading the pair cosets at a pair of (source-coordinate) labels. -/
def AsmPairTab.get : AsmPairTab n n' → Vec n → Vec n → Option (CosetF n n')
  | .src t, y, z => asmLookup t y z
  | .tgt _ s r t, y, z => step4LookupF t y ((linApplyF s r z).getD 0)

variable {α β : Type*} [DecidableEq α]

/-- Looking up a key of a tabulated function gives its value. -/
theorem asmTab_lookup_map_of_mem (f : α → β) :
    ∀ {keys : List α} {a : α}, a ∈ keys → (keys.map fun p => (p, f p)).lookup a = some (f a)
  | [], _, h => absurd h List.not_mem_nil
  | k :: keys, a, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases hak : a = k
    · subst hak
      simp
    · have ha : a ∈ keys := (List.mem_cons.1 h).resolve_left hak
      have hne : (a == k) = false := by simpa using hak
      rw [hne]
      exact asmTab_lookup_map_of_mem f ha

/-- Looking up a missing key of a tabulated function fails. -/
theorem asmTab_lookup_map_of_not_mem (f : α → β) {keys : List α} {a : α} (h : a ∉ keys) :
    (keys.map fun p => (p, f p)).lookup a = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
  have hak : a ≠ k := fun hak => h (hak ▸ hk)
  simpa using hak

/-- **A tabulated piece function** is read back exactly, provided it vanishes off its keys. -/
theorem asmPieceGet_map {k m : ℕ} (keys : List (Vec k)) (f : Vec k → List (Vec m))
    (hf : ∀ a, a ∉ keys → f a = []) (a : Vec k) :
    asmPieceGet (keys.map fun a => (a, f a)) a = f a := by
  by_cases ha : a ∈ keys
  · rw [asmPieceGet, asmTab_lookup_map_of_mem f ha]
    rfl
  · rw [asmPieceGet, asmTab_lookup_map_of_not_mem f ha, hf a ha]
    rfl

/-- Filtering by a value that the function never takes on the list gives `[]`. -/
theorem asmTab_filter_eq_nil_of_not_mem {γ δ : Type*} [DecidableEq δ] {f : γ → δ} {L : List γ}
    {v : δ} (h : v ∉ (L.map f).dedup) : (L.filter fun x => f x = v) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx hfx
  exact h (List.mem_dedup.2 (List.mem_map.2 ⟨x, hx, of_decide_eq_true hfx⟩))

/-- **The slices vanish off the projected labels**: `X_a = []` for `a ∉ π₁ Y`. -/
theorem asmSlicePts_eq_nil {m : ℕ} {π₁ π₂ : Vec n → Vec n} {Ys : List (Vec n)}
    {PF : Vec n → List (Vec m)} {a : Vec n} (ha : a ∉ (Ys.map π₁).dedup) :
    asmSlicePts π₁ π₂ Ys PF a = [] := by
  unfold asmSlicePts asmSlice
  rw [asmTab_filter_eq_nil_of_not_mem ha]
  rfl

end Tables

/-! ### The first-order instance -/

/-- **A first-order instance of Lemma 18.** Label dimension, basis and generators and the label
lists as in `AsmInst`; the source pieces `P` as an association list `(label, piece)`, the target
pieces `P'` and the pair cosets `C` as tables (`AsmTgtTab`, `AsmPairTab`), and pending maps of the
source and target labels (`keysY`, `keysZ`), applied before every lookup (`AsmTab.toInst`). -/
structure AsmTab (n n' : ℕ) where
  /-- The label dimension `w`. -/
  w : ℕ
  /-- A basis of the invariant label lattice `M`. -/
  basis : Fin w → Vec n
  /-- Generators of the label group, as matrices in `basis`. -/
  gens : List (GL (Fin w) ℤ)
  /-- The source labels `Y`. -/
  Y : List (Vec n)
  /-- The target labels `Z`. -/
  Z : List (Vec n)
  /-- The source pieces, keyed by (mapped) source labels. -/
  P : List (Vec n × List (Vec n))
  /-- The target pieces, keyed by (mapped) target labels. -/
  P' : AsmTgtTab n n'
  /-- The pair cosets, keyed by (mapped) label pairs. -/
  C : AsmPairTab n n'
  /-- The pending maps of the source labels. -/
  keysY : List (AsmKey n)
  /-- The pending maps of the target labels. -/
  keysZ : List (AsmKey n)

namespace AsmTab

variable (T : AsmTab n n')

/-- The source piece `P_y`. -/
def getP (y : Vec n) : List (Vec n) :=
  asmPieceGet T.P (asmKeys T.keysY y)

/-- The target piece `P'_z`. -/
def getP' (z : Vec n) : List (Vec n') :=
  T.P'.get (asmKeys T.keysZ z)

/-- The pair coset `C_{yz}`. -/
def getC (y z : Vec n) : Option (CosetF n n') :=
  T.C.get (asmKeys T.keysY y) (asmKeys T.keysZ z)

/-- **The `AsmInst` read from a first-order instance**: pieces and pair cosets by lookup. -/
def toInst : AsmInst n n' where
  w := T.w
  basis := T.basis
  gens := T.gens
  Y := T.Y
  Z := T.Z
  P := T.getP
  P' := T.getP'
  C := T.getC

/-- The label dimension of the reading. -/
@[simp] theorem toInst_w : T.toInst.w = T.w := rfl
/-- The label basis of the reading. -/
@[simp] theorem toInst_basis : T.toInst.basis = T.basis := rfl
/-- The generators of the reading. -/
@[simp] theorem toInst_gens : T.toInst.gens = T.gens := rfl
/-- The source labels of the reading. -/
@[simp] theorem toInst_Y : T.toInst.Y = T.Y := rfl
/-- The target labels of the reading. -/
@[simp] theorem toInst_Z : T.toInst.Z = T.Z := rfl
/-- The source pieces of the reading are looked up. -/
@[simp] theorem toInst_P : T.toInst.P = T.getP := rfl
/-- The target pieces of the reading are looked up. -/
@[simp] theorem toInst_P' : T.toInst.P' = T.getP' := rfl
/-- The pair cosets of the reading are looked up. -/
@[simp] theorem toInst_C : T.toInst.C = T.getC := rfl

/-- The label group as a compact coset with the identity representative (`AsmInst.labelCoset`). -/
abbrev labelCoset : CosetF n n :=
  ⟨T.w, T.basis, T.basis, T.gens⟩

/-- The Gram matrix of the label basis. -/
def labelGram (G : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin T.w) (Fin T.w) ℚ :=
  T.labelCoset.gram G

/-- A label map `g` applied to a label. -/
def act (g : GL (Fin T.w) ℤ) (y : Vec n) : Vec n :=
  T.labelCoset.applyF g y

/-- The source points `X = ⨆_{y ∈ Y} P_y`. -/
def pts : List (Vec n) :=
  T.Y.flatMap T.getP

/-- The target points `X' = ⨆_{z ∈ Z} P'_z`. -/
def pts' : List (Vec n') :=
  T.Z.flatMap T.getP'

/-- The source points of the reading. -/
theorem toInst_pts : T.toInst.pts = T.pts := rfl
/-- The target points of the reading. -/
theorem toInst_pts' : T.toInst.pts' = T.pts' := rfl
/-- The label coset of the reading. -/
theorem toInst_labelCoset : T.toInst.labelCoset = T.labelCoset := rfl
/-- The label maps of the reading. -/
theorem toInst_act (g : GL (Fin T.w) ℤ) (y : Vec n) : T.toInst.act g y = T.act g y := rfl

/-- **Relabeling the target** by a label map `t` (`AsmInst.relabel`): the labels `t⁻¹ Z` are
computed and the map `t` is pushed onto the pending maps of the target labels. -/
def relabel (t : GL (Fin T.w) ℤ) : AsmTab n n' where
  w := T.w
  basis := T.basis
  gens := T.gens
  Y := T.Y
  Z := T.Z.map (T.act t⁻¹)
  P := T.P
  P' := T.P'
  C := T.C
  keysY := T.keysY
  keysZ := .act T.w T.basis t :: T.keysZ

/-- **The first recursive call** at the `E₁`-labels `(a, a')` (`AsmInst.firstCall`): the slices are
computed, the translations by `a`, `a'` pushed onto the pending maps, the tables shared. -/
def firstCall (B₂ : List (Vec n)) (gens₂ : List (GL (Fin B₂.length) ℤ)) (π₁ π₂ : Vec n → Vec n)
    (a a' : Vec n) : AsmTab n n' where
  w := B₂.length
  basis := B₂.get
  gens := gens₂
  Y := asmSlice π₁ π₂ T.Y a
  Z := asmSlice π₁ π₂ T.Z a'
  P := T.P
  P' := T.P'
  C := T.C
  keysY := .shift a :: T.keysY
  keysZ := .shift a' :: T.keysZ

/-- **The second recursive call** (`AsmInst.secondCall`) with the table `tbl` of first-call
answers: the pieces `X_a`, `X'_{a'}` are tabulated over the new labels `π₁ Y`, `π₁ Z`, the pair
cosets are read from `tbl`, and the pending maps are cleared. -/
def secondCall (B₁ : List (Vec n)) (gens₁ : List (GL (Fin B₁.length) ℤ)) (π₁ π₂ : Vec n → Vec n)
    (tbl : List ((Vec n × Vec n) × Option (CosetF n n'))) : AsmTab n n' where
  w := B₁.length
  basis := B₁.get
  gens := gens₁
  Y := (T.Y.map π₁).dedup
  Z := (T.Z.map π₁).dedup
  P := (T.Y.map π₁).dedup.map fun a => (a, asmSlicePts π₁ π₂ T.Y T.getP a)
  P' := .src ((T.Z.map π₁).dedup.map fun a' => (a', asmSlicePts π₁ π₂ T.Z T.getP' a'))
  C := .src tbl
  keysY := []
  keysZ := []

/-- **Restriction of label maps** to a subspace with basis `B` (`AsmInst.restrictGens`). -/
def restrictGens (B : List (Vec n)) (gs : List (GL (Fin T.w) ℤ)) : List (GL (Fin B.length) ℤ) :=
  gs.filterMap fun h => relGL B.get fun j => T.act h (B.get j)

/-- The basis of Lemma 16's subspace `S` in source coordinates (`AsmInst.splitW₁`). -/
def splitW₁ (S : List (Vec T.w)) : List (Vec n) :=
  S.map fun s => ∑ i, s i • T.basis i

/-- **Lemma 16** on the label group (`AsmInst.splitOut`). -/
def splitOut (Bs : BalancedSplit) (G : Matrix (Fin n) (Fin n) ℚ) :
    List (GL (Fin T.w) ℤ) × List (GL (Fin T.w) ℤ) × List (Vec T.w) :=
  Bs.run (T.labelGram G) T.gens

/-- A basis of the child lattice `M ∩ E₁` (`AsmInst.splitB₁`). -/
def splitB₁ (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) :
    List (Vec n) :=
  sectionBasis H G (List.ofFn T.basis) (T.splitW₁ (T.splitOut Bs G).2.2)

/-- A basis of the child lattice `M ∩ E₂` (`AsmInst.splitB₂`). -/
def splitB₂ (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) :
    List (Vec n) :=
  sectionBasis H G (List.ofFn T.basis)
    (projBasis H G (List.ofFn T.basis) (T.splitW₁ (T.splitOut Bs G).2.2))

/-! #### The children read back -/

/-- Relabeling commutes with reading the instance (definitionally). -/
theorem relabel_toInst (t : GL (Fin T.w) ℤ) : (T.relabel t).toInst = T.toInst.relabel t :=
  rfl

/-- The first calls commute with reading the instance (definitionally). -/
theorem firstCall_toInst (B₂ : List (Vec n)) (gens₂ : List (GL (Fin B₂.length) ℤ))
    (π₁ π₂ : Vec n → Vec n) (a a' : Vec n) :
    (T.firstCall B₂ gens₂ π₁ π₂ a a').toInst = T.toInst.firstCall B₂ gens₂ π₁ π₂ a a' :=
  rfl

/-- **The second call commutes with reading the instance**: the tabulated slices are read back
exactly, since they vanish off the new labels (`asmSlicePts_eq_nil`). -/
theorem secondCall_toInst (B₁ : List (Vec n)) (gens₁ : List (GL (Fin B₁.length) ℤ))
    (π₁ π₂ : Vec n → Vec n) (tbl : List ((Vec n × Vec n) × Option (CosetF n n'))) :
    (T.secondCall B₁ gens₁ π₁ π₂ tbl).toInst =
      T.toInst.secondCall B₁ gens₁ π₁ π₂ (asmLookup tbl) := by
  have hP : (T.secondCall B₁ gens₁ π₁ π₂ tbl).getP = asmSlicePts π₁ π₂ T.Y T.getP := by
    funext a
    exact asmPieceGet_map _ _ (fun _ ha => asmSlicePts_eq_nil ha) a
  have hP' : (T.secondCall B₁ gens₁ π₁ π₂ tbl).getP' = asmSlicePts π₁ π₂ T.Z T.getP' := by
    funext a'
    exact asmPieceGet_map _ _ (fun _ ha => asmSlicePts_eq_nil ha) a'
  unfold toInst
  rw [hP, hP']
  rfl

/-- The restricted generators read only first-order data (definitionally). -/
theorem restrictGens_eq (B : List (Vec n)) (gs : List (GL (Fin T.w) ℤ)) :
    T.restrictGens B gs = T.toInst.restrictGens B gs :=
  rfl

/-- Lemma 16's output reads only first-order data (definitionally). -/
theorem splitOut_eq (Bs : BalancedSplit) (G : Matrix (Fin n) (Fin n) ℚ) :
    T.splitOut Bs G = T.toInst.splitOut Bs G :=
  rfl

/-- The basis of `M ∩ E₁` reads only first-order data (definitionally). -/
theorem splitB₁_eq (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) :
    T.splitB₁ Bs H G = T.toInst.splitB₁ Bs H G :=
  rfl

/-- The basis of `M ∩ E₂` reads only first-order data (definitionally). -/
theorem splitB₂_eq (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) :
    T.splitB₂ Bs H G = T.toInst.splitB₂ Bs H G :=
  rfl

end AsmTab

/-! ### The recursion on first-order instances -/

section Recursion

/-- The answer of a first call (`asmFirst`): `none` for unequal point counts, otherwise the
recursive call. -/
def asmTabFirst (rec : AsmTab n n' → Option (CosetF n n')) (J : AsmTab n n') :
    Option (CosetF n n') :=
  if J.pts.dedup.length = J.pts'.dedup.length then rec J else none

/-- **The table of first-call answers** (`asmTable`) for all `a ∈ π₁ Y`, `a' ∈ π₁ Z`. -/
def asmTabTable (rec : AsmTab n n' → Option (CosetF n n')) (T : AsmTab n n') (B₂ : List (Vec n))
    (gens₂ : List (GL (Fin B₂.length) ℤ)) (π₁ π₂ : Vec n → Vec n) :
    List ((Vec n × Vec n) × Option (CosetF n n')) :=
  (T.Y.map π₁).dedup.flatMap fun a =>
    (T.Z.map π₁).dedup.map fun a' => ((a, a'), asmTabFirst rec (T.firstCall B₂ gens₂ π₁ π₂ a a'))

/-- **The second call for the transversal element `t`** (`asmSecond`), built on the table of first
calls. -/
def asmTabSecond (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (rec : AsmTab n n' → Option (CosetF n n')) (T : AsmTab n n') (t : GL (Fin T.w) ℤ) :
    AsmTab n n' :=
  (T.relabel t).secondCall (T.splitB₁ Bs H G)
    (T.restrictGens (T.splitB₁ Bs H G) (T.splitOut Bs G).1)
    (projF G (T.splitB₁ Bs H G)) (projF G (T.splitB₂ Bs H G))
    (asmTabTable rec (T.relabel t) (T.splitB₂ Bs H G)
      (T.restrictGens (T.splitB₂ Bs H G) (T.splitOut Bs G).1)
      (projF G (T.splitB₁ Bs H G)) (projF G (T.splitB₂ Bs H G)))

/-- **A split step** (`asmSplit`): for each element of Lemma 16's transversal, the second call;
the answers are merged (Lemma 17). -/
def asmTabSplit (Bs : BalancedSplit) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (rec : AsmTab n n' → Option (CosetF n n'))
    (T : AsmTab n n') : Option (CosetF n n') :=
  asmMerge O H T.pts ((T.splitOut Bs G).2.1.map fun t => rec (asmTabSecond Bs H G rec T t))

/-- The leaf candidate for a label map `g` (`asmLeafCand`). -/
def asmTabLeafCand (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (T : AsmTab n n')
    (g : GL (Fin T.w) ℤ) : Option (CosetF n n') :=
  if (T.Y.map (T.act g)).toFinset = T.Z.toFinset then
    glueF F O H G G' T.Y.length (fun i => T.getP (T.Y.get i))
      (fun i => T.getP' (T.act g (T.Y.get i))) (fun i => T.getC (T.Y.get i) (T.act g (T.Y.get i)))
  else none

/-- **The leaf** (`asmLeaf`, `w ≤ 1`): glue for `1` and each generator, and merge. -/
def asmTabLeaf (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (T : AsmTab n n') :
    Option (CosetF n n') :=
  asmMerge O H T.pts ((1 :: T.gens).map (asmTabLeafCand F O H G G' T))

/-- **One node of the first-order recursion** (`asmStep`). -/
def asmTabStep (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (rec : AsmTab n n' → Option (CosetF n n')) (T : AsmTab n n') : Option (CosetF n n') :=
  if T.pts.dedup.length ≠ T.pts'.dedup.length then none
  else if T.pts.dedup.length = 0 then some (zeroCosetF n n')
  else if T.w ≤ 1 then asmTabLeaf F O H G G' T
  else asmTabSplit Bs O H G rec T

/-- **Lemma 18 on first-order instances**: the recursion of `assemblyF` with fuel `fuel`. -/
def assemblyTabF (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle) :
    ℕ → Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n') (Fin n') ℚ → AsmTab n n' →
      Option (CosetF n n')
  | 0, G, G' => asmTabStep Bs F O H G G' fun _ => none
  | k + 1, G, G' => asmTabStep Bs F O H G G' (assemblyTabF Bs F O H k G G')

/-- Fuel `0`: one node with no recursive answer. -/
theorem assemblyTabF_zero (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    assemblyTabF Bs F O H 0 G G' = asmTabStep Bs F O H G G' fun _ => none :=
  rfl

/-- Fuel `k + 1`: one node with the recursive answers at fuel `k`. -/
theorem assemblyTabF_succ (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (k : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    assemblyTabF Bs F O H (k + 1) G G' = asmTabStep Bs F O H G G' (assemblyTabF Bs F O H k G G') :=
  rfl

end Recursion

/-! ### The first-order recursion computes `assemblyF` -/

section Simulation

variable {recT : AsmTab n n' → Option (CosetF n n')} {recI : AsmInst n n' → Option (CosetF n n')}

/-- The first-call answers agree when the recursive answers do. -/
theorem asmTabFirst_eq (h : ∀ T, recT T = recI T.toInst) (J : AsmTab n n') :
    asmTabFirst recT J = asmFirst recI J.toInst := by
  unfold asmTabFirst asmFirst
  rw [h]
  rfl

/-- **The tables of first-call answers agree** when the recursive answers do. -/
theorem asmTabTable_eq (h : ∀ T, recT T = recI T.toInst) (T : AsmTab n n') (B₂ : List (Vec n))
    (gens₂ : List (GL (Fin B₂.length) ℤ)) (π₁ π₂ : Vec n → Vec n) :
    asmTabTable recT T B₂ gens₂ π₁ π₂ = asmTable recI T.toInst B₂ gens₂ π₁ π₂ := by
  unfold asmTabTable asmTable
  simp only [asmTabFirst_eq h]
  rfl

/-- **The second calls agree** when the recursive answers do. -/
theorem asmTabSecond_toInst (Bs : BalancedSplit) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (h : ∀ T, recT T = recI T.toInst) (T : AsmTab n n')
    (t : GL (Fin T.w) ℤ) :
    (asmTabSecond Bs H G recT T t).toInst = asmSecond Bs H G recI T.toInst t := by
  unfold asmTabSecond asmSecond
  rw [AsmTab.secondCall_toInst, asmTabTable_eq h]
  rfl

/-- **One node of the first-order recursion is one node of `assemblyF`**, when the recursive
answers agree. -/
theorem asmTabStep_eq (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (h : ∀ T, recT T = recI T.toInst) (T : AsmTab n n') :
    asmTabStep Bs F O H G G' recT T = asmStep Bs F O H G G' recI T.toInst := by
  have hsplit : asmTabSplit Bs O H G recT T = asmSplit Bs O H G recI T.toInst := by
    unfold asmTabSplit asmSplit
    congr 1
    exact List.map_congr_left fun t _ =>
      (h _).trans (congrArg recI (asmTabSecond_toInst Bs H G h T t))
  unfold asmTabStep asmStep
  rw [hsplit]
  rfl

/-- **The first-order recursion computes `assemblyF`**: for every fuel, Gram matrices and
first-order instance `T`, `assemblyTabF` on `T` equals `assemblyF` on `T.toInst`. No hypothesis. -/
theorem assemblyTabF_eq (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) :
    ∀ (fuel : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
      (T : AsmTab n n'), assemblyTabF Bs F O H fuel G G' T = assemblyF Bs F O H fuel G G' T.toInst
  | 0, G, G', T =>
    asmTabStep_eq (recT := fun _ => none) (recI := fun _ => none) Bs F O H G G' (fun _ => rfl) T
  | k + 1, G, G', T =>
    asmTabStep_eq (recT := assemblyTabF Bs F O H k G G') (recI := assemblyF Bs F O H k G G')
      Bs F O H G G' (fun T' => assemblyTabF_eq Bs F O H k G G' T') T

end Simulation

/-! ### Correctness transferred -/

section Correctness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E] {Qr : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {J : IndexedPoints E}

/-- **Lemma 18 (correctness) for the first-order recursion**: `assemblyF_correct` for
`assemblyTabF` on a first-order instance `T` whose reading `T.toInst` realizes `J` with valid label
data, for `fuel ≥ w`: `none` only if `A(I) = ∅`; `none` whenever `Iso(X, X') = ∅`; otherwise a valid
coset realizing a set `Tr` with `A(I) ⊆ Tr ⊆ Iso(X, X')` (Eq. (30)). -/
theorem assemblyTabF_correct (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Qr) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b') {fuel : ℕ} {T : AsmTab n n'}
    (hw : T.w ≤ fuel) (hM : T.toInst.Matches b b' G G' J) (hL : T.toInst.LabelsOK G) :
    (assemblyTabF Bs F O H fuel G G' T = none → J.assembled (T.labelCoset.realizedGroup b) = ∅) ∧
      (pointTransporter J.X J.X' = ∅ → assemblyTabF Bs F O H fuel G G' T = none) ∧
      ∀ D, assemblyTabF Bs F O H fuel G G' T = some D → D.Valid G G' ∧
        ∃ Tr, D.Realizes b b' (span ℝ (J.X : Set E)) (span ℝ (J.X' : Set E)) Tr ∧
          J.assembled (T.labelCoset.realizedGroup b) ⊆ Tr ∧ Tr ⊆ pointTransporter J.X J.X' := by
  rw [assemblyTabF_eq]
  exact assemblyF_correct Bs F O H hQ hb hbQ hb' hbli hb'li hw hM hL

end Correctness

/-! ### The call count -/

section CallCount

/-- The first calls actually invoked at a node (`asmFirstCalls`): the pairs `(a, a')` with equal
point counts. -/
def asmTabFirstCalls (T : AsmTab n n') (B₂ : List (Vec n)) (gens₂ : List (GL (Fin B₂.length) ℤ))
    (π₁ π₂ : Vec n → Vec n) : List (AsmTab n n') :=
  (T.Y.map π₁).dedup.flatMap fun a =>
    ((T.Z.map π₁).dedup.map fun a' => T.firstCall B₂ gens₂ π₁ π₂ a a').filter fun J =>
      J.pts.dedup.length = J.pts'.dedup.length

/-- **The recursive invocations of a node** of the first-order recursion (`asmCalls`): none for
unequal or vanishing point counts and for `w ≤ 1`; otherwise, for each `t ∈ R`, the first calls
with equal point counts and the second call. -/
def asmTabCalls (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (rec : AsmTab n n' → Option (CosetF n n')) (T : AsmTab n n') : List (AsmTab n n') :=
  if T.pts.dedup.length ≠ T.pts'.dedup.length ∨ T.pts.dedup.length = 0 ∨ T.w ≤ 1 then []
  else (T.splitOut Bs G).2.1.flatMap fun t =>
    asmTabFirstCalls (T.relabel t) (T.splitB₂ Bs H G)
        (T.restrictGens (T.splitB₂ Bs H G) (T.splitOut Bs G).1) (projF G (T.splitB₁ Bs H G))
        (projF G (T.splitB₂ Bs H G)) ++ [asmTabSecond Bs H G rec T t]

/-- **The recursion tree of `assemblyTabF`** (`asmTree`): each invocation records its label
dimension and its number of points; its children are the invocations it makes (`asmTabCalls`). -/
def asmTabTree (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle) :
    ℕ → Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n') (Fin n') ℚ → AsmTab n n' → AssemblyTree
  | 0, _, _, T => .node T.w T.pts.dedup.length []
  | k + 1, G, G', T => .node T.w T.pts.dedup.length
      ((asmTabCalls Bs H G (assemblyTabF Bs F O H k G G') T).map (asmTabTree Bs F O H k G G'))

/-- The first calls of a first-order node read as those of `asmFirstCalls`. -/
theorem map_toInst_asmTabFirstCalls (T : AsmTab n n') (B₂ : List (Vec n))
    (gens₂ : List (GL (Fin B₂.length) ℤ)) (π₁ π₂ : Vec n → Vec n) :
    (asmTabFirstCalls T B₂ gens₂ π₁ π₂).map AsmTab.toInst =
      asmFirstCalls T.toInst B₂ gens₂ π₁ π₂ := by
  unfold asmTabFirstCalls asmFirstCalls
  rw [List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  have hmap : ((T.toInst.Z.map π₁).dedup.map fun a' => T.toInst.firstCall B₂ gens₂ π₁ π₂ a a') =
      ((T.Z.map π₁).dedup.map fun a' => T.firstCall B₂ gens₂ π₁ π₂ a a').map AsmTab.toInst := by
    rw [List.map_map]
    rfl
  rw [hmap, List.filter_map (f := AsmTab.toInst)]
  rfl

variable {recT : AsmTab n n' → Option (CosetF n n')} {recI : AsmInst n n' → Option (CosetF n n')}

/-- **The invocations of a first-order node read as those of `asmCalls`**, when the recursive
answers agree. -/
theorem map_toInst_asmTabCalls (Bs : BalancedSplit) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (h : ∀ T, recT T = recI T.toInst) (T : AsmTab n n') :
    (asmTabCalls Bs H G recT T).map AsmTab.toInst = asmCalls Bs H G recI T.toInst := by
  unfold asmTabCalls asmCalls
  by_cases hc : T.pts.dedup.length ≠ T.pts'.dedup.length ∨ T.pts.dedup.length = 0 ∨ T.w ≤ 1
  · have hc' : T.toInst.pts.dedup.length ≠ T.toInst.pts'.dedup.length ∨
        T.toInst.pts.dedup.length = 0 ∨ T.toInst.w ≤ 1 := hc
    rw [ite_eq_left hc, ite_eq_left hc']
    rfl
  · have hc' : ¬(T.toInst.pts.dedup.length ≠ T.toInst.pts'.dedup.length ∨
        T.toInst.pts.dedup.length = 0 ∨ T.toInst.w ≤ 1) := hc
    rw [ite_eq_right hc, ite_eq_right hc', List.map_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    rw [List.map_append, map_toInst_asmTabFirstCalls, List.map_cons, List.map_nil,
      asmTabSecond_toInst Bs H G h]
    rfl

/-- **The matching of the first-order recursion tree with the recursion** (`asmStep_congr`): the
answer of a node depends on the recursive answers only through their values on the invocations
`asmTabCalls`, which are themselves determined by these values. -/
theorem asmTabStep_congr (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    {rec rec' : AsmTab n n' → Option (CosetF n n')} {T : AsmTab n n'}
    (h : ∀ J ∈ asmTabCalls Bs H G rec T, rec J = rec' J) :
    asmTabStep Bs F O H G G' rec T = asmTabStep Bs F O H G G' rec' T ∧
      asmTabCalls Bs H G rec T = asmTabCalls Bs H G rec' T := by
  by_cases hc : T.pts.dedup.length ≠ T.pts'.dedup.length ∨ T.pts.dedup.length = 0 ∨ T.w ≤ 1
  · refine ⟨?_, by rw [asmTabCalls, asmTabCalls, ite_eq_left hc, ite_eq_left hc]⟩
    unfold asmTabStep
    rcases hc with hc | hc | hc
    · rw [ite_eq_left hc, ite_eq_left hc]
    · by_cases h1 : T.pts.dedup.length ≠ T.pts'.dedup.length
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left hc, ite_eq_left hc]
    · by_cases h1 : T.pts.dedup.length ≠ T.pts'.dedup.length
      · rw [ite_eq_left h1, ite_eq_left h1]
      · by_cases h2 : T.pts.dedup.length = 0
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_left hc, ite_eq_left hc]
  · have hcalls : asmTabCalls Bs H G rec T = (T.splitOut Bs G).2.1.flatMap fun t =>
        asmTabFirstCalls (T.relabel t) (T.splitB₂ Bs H G)
          (T.restrictGens (T.splitB₂ Bs H G) (T.splitOut Bs G).1) (projF G (T.splitB₁ Bs H G))
          (projF G (T.splitB₂ Bs H G)) ++ [asmTabSecond Bs H G rec T t] := by
      rw [asmTabCalls, ite_eq_right hc]
    have hsec : ∀ t ∈ (T.splitOut Bs G).2.1,
        asmTabSecond Bs H G rec T t = asmTabSecond Bs H G rec' T t := by
      intro t ht
      have htab : asmTabTable rec (T.relabel t) (T.splitB₂ Bs H G)
          (T.restrictGens (T.splitB₂ Bs H G) (T.splitOut Bs G).1) (projF G (T.splitB₁ Bs H G))
          (projF G (T.splitB₂ Bs H G)) = asmTabTable rec' (T.relabel t) (T.splitB₂ Bs H G)
          (T.restrictGens (T.splitB₂ Bs H G) (T.splitOut Bs G).1) (projF G (T.splitB₁ Bs H G))
          (projF G (T.splitB₂ Bs H G)) := by
        unfold asmTabTable
        refine List.flatMap_congr fun a ha => List.map_congr_left fun a' ha' => ?_
        congr 1
        unfold asmTabFirst
        split_ifs with hcnt
        · refine h _ ?_
          rw [hcalls]
          refine List.mem_flatMap.2 ⟨t, ht, List.mem_append_left _ ?_⟩
          refine List.mem_flatMap.2 ⟨a, ha, List.mem_filter.2 ⟨List.mem_map_of_mem ha', ?_⟩⟩
          exact decide_eq_true hcnt
        · rfl
      unfold asmTabSecond
      rw [htab]
    have hrec2 : ∀ t ∈ (T.splitOut Bs G).2.1,
        rec (asmTabSecond Bs H G rec T t) = rec' (asmTabSecond Bs H G rec' T t) := by
      intro t ht
      rw [← hsec t ht]
      refine h _ ?_
      rw [hcalls]
      exact List.mem_flatMap.2 ⟨t, ht, List.mem_append_right _ (List.mem_singleton_self _)⟩
    obtain ⟨h1, h23⟩ := not_or.1 hc
    obtain ⟨h2, h3⟩ := not_or.1 h23
    refine ⟨?_, ?_⟩
    · unfold asmTabStep
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h3, ite_eq_right h3]
      unfold asmTabSplit
      rw [List.map_congr_left hrec2]
    · rw [hcalls, asmTabCalls, ite_eq_right hc]
      exact List.flatMap_congr fun t ht => by rw [hsec t ht]

/-- **The recursion tree of `assemblyTabF` is that of `assemblyF`** on the reading of the
instance. -/
theorem asmTabTree_eq (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) :
    ∀ (fuel : ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
      (T : AsmTab n n'), asmTabTree Bs F O H fuel G G' T = asmTree Bs F O H fuel G G' T.toInst
  | 0, _, _, _ => rfl
  | k + 1, G, G', T => by
    show AssemblyTree.node T.w T.pts.dedup.length
        ((asmTabCalls Bs H G (assemblyTabF Bs F O H k G G') T).map (asmTabTree Bs F O H k G G')) =
      AssemblyTree.node T.w T.pts.dedup.length
        ((asmCalls Bs H G (assemblyF Bs F O H k G G') T.toInst).map (asmTree Bs F O H k G G'))
    rw [← map_toInst_asmTabCalls Bs H G (fun T' => assemblyTabF_eq Bs F O H k G G' T') T,
      List.map_map]
    congr 1
    exact List.map_congr_left fun J _ => asmTabTree_eq Bs F O H k G G' J

section Size

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Qr : Submodule ℚ E} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

/-- **Lemma 18, call count, for the first-order recursion** (`asmTree_size_le`): for fuel at
least `w`, valid label data and nonempty pairwise disjoint pieces (of the reading `T.toInst`), with
`M = |X| ≥ 1` points, the recursion tree of `assemblyTabF` has at most `2^{3(c+2) w} M²` nodes. -/
theorem asmTabTree_size_le (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G' : Matrix (Fin n') (Fin n') ℚ) (hQ : IsRationalForm Qr)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr)
    (hbli : LinearIndependent ℝ b) {fuel : ℕ} {T : AsmTab n n'} (hw : T.w ≤ fuel)
    (hL : T.toInst.LabelsOK G) (hP : T.toInst.PiecesOK) (hM : 1 ≤ T.pts.dedup.length) :
    (asmTabTree Bs F O H fuel G G' T).size ≤
      2 ^ (3 * (Bs.c + 2) * T.w) * T.pts.dedup.length ^ 2 := by
  rw [asmTabTree_eq]
  exact asmTree_size_le Bs F O H G' hQ hb hbQ hbli hw hL hP hM

end Size

end CallCount

/-! ### Step 4: the first-order instance of a table of fiber comparisons -/

section Step4

/-- The fiber `F_y = {x ∈ X : π_E x = y}` is empty off the labels `Y = π_E X`. -/
theorem step4Tab_fiberF_eq_nil {k : ℕ} {G : Matrix (Fin k) (Fin k) ℚ} {Eb X : List (Vec k)}
    {y : Vec k} (hy : y ∉ labelsF G Eb X) : fiberF G Eb X y = [] :=
  asmTab_filter_eq_nil_of_not_mem hy

/-- **The first-order instance of Step 4** from the label coset `C = γG` and a table `tbl` of fiber
comparisons (the data of `step4CoInst`): label basis `C.src` and generators `C.gens`; labels `Y`
and `γ⁻¹ Y'`; the fibers `F_y` tabulated over `Y`; the fibers `F'_{y'}` tabulated over `Y'` and
read through `γ` (`C.src i ↦ C.rep i`); and `tbl`, read with the second label mapped by `γ`. -/
def step4Tab (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n')) (C : CosetF n n')
    (tbl : Step4CoTable n n') : AsmTab n n' where
  w := C.d
  basis := C.src
  gens := C.gens
  Y := labelsF G Eb X
  Z := (labelsF G' Eb' X').map (step4BwdF C)
  P := (labelsF G Eb X).map fun y => (y, fiberF G Eb X y)
  P' := .tgt C.d C.src C.rep ((labelsF G' Eb' X').map fun y' => (y', fiberF G' Eb' X' y'))
  C := .tgt C.d C.src C.rep tbl
  keysY := []
  keysZ := []

/-- **The bridge for Step 4**: the instance of Lemma 18 built from a table of fiber comparisons
(`step4CoInst`) is the reading of the first-order instance `step4Tab`. -/
theorem step4CoInst_eq_toInst (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n'))
    (C : CosetF n n') (tbl : Step4CoTable n n') :
    step4CoInst G G' X X' Eb Eb' C tbl = (step4Tab G G' X X' Eb Eb' C tbl).toInst := by
  have hP : (step4Tab G G' X X' Eb Eb' C tbl).getP = fiberF G Eb X := by
    funext y
    exact asmPieceGet_map _ _ (fun _ hy => step4Tab_fiberF_eq_nil hy) y
  have hP' : (step4Tab G G' X X' Eb Eb' C tbl).getP' =
      fun z => fiberF G' Eb' X' (step4FwdF C z) := by
    funext z
    exact asmPieceGet_map _ _ (fun _ hy => step4Tab_fiberF_eq_nil hy) _
  unfold AsmTab.toInst
  rw [hP, hP']
  rfl

/-- `step4InstF` is the reading of `step4Tab` on Step 4's table of fiber comparisons. -/
theorem step4InstF_eq_toInst (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n')) (C : CosetF n n') :
    step4InstF S G G' X X' Eb Eb' C =
      (step4Tab G G' X X' Eb Eb' C (step4TableF S G G' (labelsF G Eb X) (labelsF G' Eb' X')
        (fiberF G Eb X) (fiberF G' Eb' X'))).toInst := by
  rw [← step4CoInst_eq_toInst, step4CoInst_step4TableF]

/-- **Step 4 with given small sides runs the first-order assembly**: `step4WithF` with
`assemblyTabF` on `step4Tab` of the table of fiber comparisons in place of `assemblyF` on
`step4InstF`. -/
theorem step4WithF_eq_assemblyTabF (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (S L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n')) :
    step4WithF Bs F O H S L G G' X X' Eb Eb' =
      (step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X')).bind fun C =>
        (assemblyTabF Bs F O H C.d G G' (step4Tab G G' X X' Eb Eb' C
          (step4TableF S G G' (labelsF G Eb X) (labelsF G' Eb' X') (fiberF G Eb X)
            (fiberF G' Eb' X')))).bind fun D => D.rebaseList (spanBasis H X) := by
  unfold step4WithF
  congr 1
  funext C
  rw [assemblyTabF_eq, step4InstF_eq_toInst]

variable (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The last phase of the Step 4 coroutine runs the first-order assembly**: `step4CoFinish` on a
table `tbl` is `assemblyTabF` (fuel `C.d`) on `step4Tab … tbl`, then the rebase to
`spanBasis H X`. -/
theorem step4CoFinish_eq_assemblyTabF (fr : Step4CoFrame n n') (C : CosetF n n')
    (tbl : Step4CoTable n n') :
    step4CoFinish BS PF MO HO G G' fr C tbl =
      (assemblyTabF BS PF MO HO C.d G G' (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C tbl)).bind
        fun A => A.rebaseList (spanBasis HO fr.X) := by
  rw [assemblyTabF_eq, ← step4CoInst_eq_toInst]
  rfl

/-- **The last transition of the Step 4 coroutine** (the table loop with no pair left) finishes
with `assemblyTabF` on `step4Tab` of the completed table. -/
theorem step4CoAdvance_nil_eq_assemblyTabF (fr : Step4CoFrame n n') (C : CosetF n n')
    (tbl : Step4CoTable n n') :
    step4CoAdvance BS PF MO HO G G' fr C tbl [] =
      .done ((assemblyTabF BS PF MO HO C.d G G'
        (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C tbl.reverse)).bind
          fun A => A.rebaseList (spanBasis HO fr.X)) := by
  rw [step4CoAdvance_nil, step4CoFinish_eq_assemblyTabF]

/-- **The table loop of the Step 4 coroutine ends with the first-order assembly on the completed
table** (`run_step4CoAdvance_pairs`): started on all label pairs with at least `|Y| · |Y'|`
requests answered by `f`, it returns `assemblyTabF` on `step4Tab` of `step4TableF` for the solver
`centeredSolverF (shellOfAnswer f) G G' D`, then the rebase to `spanBasis H X`. -/
theorem run_step4CoAdvance_pairs_assemblyTabF (f : Req n n' → Ans n n') (fr : Step4CoFrame n n')
    (C : CosetF n n') {k : ℕ} (hk : (step4CoPairs G G' fr).length ≤ k) :
    Yield.run (step4CoResume BS PF MO HO G G') f k
        (step4CoAdvance BS PF MO HO G G' fr C [] (step4CoPairs G G' fr)) =
      some ((assemblyTabF BS PF MO HO C.d G G' (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C
        (step4TableF (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' (labelsF G fr.Eb fr.X)
          (labelsF G' fr.Eb' fr.X') (fiberF G fr.Eb fr.X) (fiberF G' fr.Eb' fr.X')))).bind
        fun A => A.rebaseList (spanBasis HO fr.X)) := by
  rw [run_step4CoAdvance_pairs BS PF MO HO G G' f fr C hk, step4CoFinish_eq_assemblyTabF]

end Step4

end SingleExponentialLIP.Algorithm
