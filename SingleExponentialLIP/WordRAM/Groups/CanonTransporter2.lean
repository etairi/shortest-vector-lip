import SingleExponentialLIP.WordRAM.Groups.CanonTransporter

/-!
# Corollary 1, inner step, on the word RAM: canonical forms, comparison, transporter

Word-RAM (Level W) counterpart of the second half of `Algorithm/CanonTransporter.lean`, completing
the inner step of the proof of **Corollary 1** (Section 4 of the paper) on the word RAM: the
transporter `J_{X→Y} = {h ∈ J : h X = Y}` by canonical labeling ([SW19]). Every routine refines the
Level-F function exactly, in the conventions of `docs/BIGNUM_BRIEF.md` (nothing written below the
initial frontier, new data in `[f, frontier)`, outputs may share input data below `f`), with
explicit `time` and `alloc`.

## Level F: the encoding shape (`CanonEncF`)

* `encNode cells ρ S = .tuple (cells.map cellNode ++ [.coset ρ S])`, each cell
  `cellNode c = .set (c.map cosetNode)` a set of coset nodes; the predicate `IsEncShape`.
* `encodeIn_eq_encNode` (the encoding has the shape, with cells `encCells`), `relabelObj_encNode`
  (relabeling acts coset by coset), `isEncShape_relabelObj`, `isEncShape_canonForm`,
  `canonForm_encNode`.
* Sizes: `length_encCells_le` (at most `|R|` cells), `length_le_of_mem_encCells` (at most `|X|`
  cosets per cell), `gens_le_of_mem_encCells` (at most `|gens| + 2 d²` generators per coset), and
  **`hfObjSize_encodeIn_le`**: `hfObjSize (encodeIn O Q gens perms R X) ≤
  |R| (|X| (|gens| + 2 d² + 2) + 1) + |perms| + 3` (the [SW19] contract term).
* Comparison: `objEqTest_encNode` (equal numbers of cells: the cells pairwise by `cellEqF` and the
  final cosets by `cosetEqTest`), `objEqTest_encNode_of_ne`, `objEqTest_cellNode` (inclusion both
  ways, `subsetF`; `memTest` turned into an inclusion by `cosetEqTest_comm`).
* `SymGensF.getElem_symGens`: the transposition at index `i m + j` of `symGens m` is `swap i j`.

## Programs (each with `exec`, and `exec_rename` for the standalone ones)

* `ConjGensW` (24 registers): `X.map (h * · * h⁻¹)`, the program and proof of `ConjListW`
  (`Groups/AltFactors.lean`, not imported here; reconcile when integrating).
* `SymGensW` (16 registers): `symGens m` as a `PermListAt` in the Level-F order;
  `time m = m² (11 m + 20) + 12`, `alloc m = 1 + m² + m² (m + 1)`.
* The comparison routines share the register file `Fin (64 + C.r)` (`ObjEqW`, the membership code
  in the bank `64 + j`, `PermInv`/`PermMul` at `48 + j`); none allocates (scratch above the
  frontier, which is restored):
  - `allMem`: `L.all (O.run S · |>.isSome)`, one membership call per entry;
  - `cosetEq` (**`CosetEqW`**): `cosetEqTest` (`ρ⁻¹ρ'` by `PermInv`, `PermMul`, then
    `1 + |S| + |S'|` membership calls); `cosetEqTime C N s = 16 N + (2 s + 1)
    (citedPolyBound C.c (N + s) + 16) + 80`;
  - `subset`: `subsetF` on two cells (`cosetEq` on every pair);
    `subsetTime C N s na = na (na (cosetEqTime C N s + 12) + 16) + 10`;
  - `objEq` (**`ObjEqEncW`**): `objEqTest` on two objects of the encoding shape (lengths, cells by
    `subset` both ways, final cosets); `objEqTime C N s nc na = nc (2 subsetTime C N s na + 40) +
    cosetEqTime C N s + 50`.
* **`RelabelEncW`** (96 registers; `PermInv`, `PermMul`, `ConjGensW` in the bank `64 + j`):
  `relabelObj φ` on objects of the encoding shape (hence `canonForm`); the tuple and set nodes are
  reserved before their entries and filled with the sentinel; `time`/`alloc` from `cosetTime`,
  `cellTime`, `cosetAlloc`, `cellAlloc`.
* **`JTransW`** (`128 + bk C CL` registers; small routines in the bank `96 + j`, codes in the bank
  `128 + j`): `jTransporterF CL O Q gens perms X Y` exactly. Phases `prep` (constants, the sentinel,
  `R = X ++ Y` as one record array), `encs` (`EncodeW` twice, `SymGensW`, the identity),
  `canon` (two calls of the [SW19] code with the structure argument, through `rename`, nothing
  reserved before them; `RelabelEncW` twice; `objEq`), `back` (for equal forms: `ℓ_Y⁻¹ ℓ_X` by
  `PermInv` and `PermMul`, `ToMatJW` on it and on each output generator, the output list
  sentinel-filled; otherwise the flag `0`). Output: the flag `ok`, the representative at `ra`
  (`GLPairAt`) and the generators at `rh` (`GLPairListAt`).
  `time = prepTime + encsTime + canonTime + backTime + 4` and `alloc` likewise, explicit
  compositions of `EncodeW.time`/`alloc`, the [SW19] bound `clBound CL d m s np nR =
  citedExpPolyBound CL.c m (m + encBound d s np nR + m²)` (`encBound` from
  `hfObjSize_encodeIn_le`), `RelabelEncW.time`/`alloc`, `ObjEqW.objEqTime`, `ToMatJW.time`/`alloc`
  at the digit bound `VecTransporterW.isoL d b`, and at most `clBound …` output generators
  (`CanonLabelingCode.run_size`).

## The hazard of cited outputs

The [SW19] calls come before any reservation. The outputs of the membership code are only read as
flags. The only reserved array written after cited calls is the output generator list of
`JTransW.back`, filled with the sentinel `2^w − 1` before the `ToMatJW` calls; the matrices built
survive the pointer writes by `GLPairAt.congr_sent`. The set and tuple nodes of `RelabelEncW`
(oracle-free) are sentinel-filled as well (`hfObjAt_congr_sent`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Level F: the encoding shape -/

namespace CanonEncF

open Algorithm Algorithm.CanonTransporter Equiv

variable {N : ℕ}

/-- A labeling coset given by its representative and generators. -/
abbrev Coset (N : ℕ) := Perm (Fin N) × List (Perm (Fin N))

/-- The coset node `ρ⟨S⟩` of a coset `(ρ, S)`. -/
def cosetNode (a : Coset N) : HFObj N := .coset a.1 a.2

/-- A cell of the encoding: the set of the coset nodes of a list of cosets. -/
def cellNode (c : List (Coset N)) : HFObj N := .set (c.map cosetNode)

/-- **The encoding shape** `.tuple (cells ++ [.coset ρ S])`, each cell a set of coset nodes. -/
def encNode (cells : List (List (Coset N))) (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    HFObj N :=
  .tuple (cells.map cellNode ++ [.coset ρ S])

/-- **The shape predicate**: an object of the encoding shape. -/
def IsEncShape (E : HFObj N) : Prop := ∃ cells ρ S, E = encNode cells ρ S

/-- Relabeling a coset by `φ`: `ρ⟨S⟩ ↦ (ρ φ⁻¹)⟨φ S φ⁻¹⟩`. -/
def relabelCoset (φ : Perm (Fin N)) (a : Coset N) : Coset N :=
  (a.1 * φ⁻¹, a.2.map fun s => φ * s * φ⁻¹)

theorem relabelObj_cosetNode (φ : Perm (Fin N)) (a : Coset N) :
    relabelObj φ (cosetNode a) = cosetNode (relabelCoset φ a) := by
  simp only [cosetNode, relabelCoset, relabelObj]

theorem relabelObj_cellNode (φ : Perm (Fin N)) (c : List (Coset N)) :
    relabelObj φ (cellNode c) = cellNode (c.map (relabelCoset φ)) := by
  simp only [cellNode, relabelObj, relabelList_eq_map, List.map_map]
  congr 1

/-- **Relabeling preserves the encoding shape**, cell by cell and coset by coset. -/
theorem relabelObj_encNode (φ : Perm (Fin N)) (cells : List (List (Coset N)))
    (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    relabelObj φ (encNode cells ρ S) =
      encNode (cells.map (List.map (relabelCoset φ))) (ρ * φ⁻¹)
        (S.map fun s => φ * s * φ⁻¹) := by
  simp only [encNode, relabelObj, relabelList_eq_map, List.map_append, List.map_map,
    List.map_cons, List.map_nil]
  congr 2
  exact List.map_congr_left fun c _ => relabelObj_cellNode φ c

/-- `relabelObj` preserves the shape. -/
theorem isEncShape_relabelObj {E : HFObj N} (h : IsEncShape E) (φ : Perm (Fin N)) :
    IsEncShape (relabelObj φ E) := by
  obtain ⟨cells, ρ, S, rfl⟩ := h
  exact ⟨_, _, _, relabelObj_encNode φ cells ρ S⟩

/-- Canonical forms preserve the shape. -/
theorem isEncShape_canonForm (CL : CanonLabelingOracle) {E : HFObj N} (h : IsEncShape E) :
    IsEncShape (canonForm CL E) :=
  isEncShape_relabelObj h _

/-- The canonical form of an object of the encoding shape, explicitly. -/
theorem canonForm_encNode (CL : CanonLabelingOracle) (cells : List (List (Coset N)))
    (ρ : Perm (Fin N)) (S : List (Perm (Fin N))) :
    canonForm CL (encNode cells ρ S) =
      encNode (cells.map (List.map (relabelCoset (CL.run (encNode cells ρ S) 1 (symGens N)).1)))
        (ρ * (CL.run (encNode cells ρ S) 1 (symGens N)).1⁻¹)
        (S.map fun s => (CL.run (encNode cells ρ S) 1 (symGens N)).1 * s *
          (CL.run (encNode cells ρ S) 1 (symGens N)).1⁻¹) :=
  relabelObj_encNode _ cells ρ S

/-! #### The encoding of Corollary 1 has the shape -/

variable {d m : ℕ}

/-- The cells of the encoding `encodeIn O Q gens perms R X`, as lists of cosets. -/
def encCells (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ))
    (perms : List (Perm (Fin m))) (R X : List (Record d)) : List (List (Coset m)) :=
  (positions O Q gens R).map fun k =>
    (X.filter fun r => decide (posOf O Q gens (R.map Prod.snd) r = k)).map fun r =>
      labelCosetOf O Q gens perms r.2 (classRep O Q gens (R.map Prod.snd) r.2)

/-- **The encoding has the shape**: `encodeIn O Q gens perms R X = encNode (encCells …) 1 perms`. -/
theorem encodeIn_eq_encNode (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (R X : List (Record d)) :
    encodeIn O Q gens perms R X = encNode (encCells O Q gens perms R X) 1 perms := by
  simp only [encodeIn, encNode, encCells, List.map_map]
  congr 2
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, cellOf, cellNode, List.map_map]
  rfl

/-- The encoding satisfies the shape predicate. -/
theorem isEncShape_encodeIn (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (R X : List (Record d)) :
    IsEncShape (encodeIn O Q gens perms R X) :=
  ⟨_, _, _, encodeIn_eq_encNode O Q gens perms R X⟩

/-- The number of cells is at most `|R|`. -/
theorem length_encCells_le (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (R X : List (Record d)) :
    (encCells O Q gens perms R X).length ≤ R.length := by
  unfold encCells positions
  rw [List.length_map]
  have := (List.dedup_sublist (R.map (posOf O Q gens (R.map Prod.snd)))).length_le
  rwa [List.length_map] at this

/-- Every cell has at most `|X|` cosets. -/
theorem length_le_of_mem_encCells (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (R X : List (Record d))
    {c : List (Coset m)} (hc : c ∈ encCells O Q gens perms R X) : c.length ≤ X.length := by
  unfold encCells at hc
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- A labeling coset has at most `|gens| + 2 d²` generators. -/
theorem length_labelCosetOf_le (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (z z₀ : List (Fin d → ℚ)) :
    (labelCosetOf O Q gens perms z z₀).2.length ≤ gens.length + 2 * (d * d) := by
  unfold labelCosetOf
  cases hp : tupleTransporter O Q 1 gens z z₀ with
  | none => simp
  | some p =>
    simp only [List.length_map]
    exact CanonTransW.length_le_of_tupleTransporter (a := p.1) (H := p.2) hp

/-- Every coset of a cell has at most `|gens| + 2 d²` generators. -/
theorem gens_le_of_mem_encCells (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (R X : List (Record d))
    {c : List (Coset m)} (hc : c ∈ encCells O Q gens perms R X) {a : Coset m} (ha : a ∈ c) :
    a.2.length ≤ gens.length + 2 * (d * d) := by
  unfold encCells at hc
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
  exact length_labelCosetOf_le O Q gens perms _ _

/-! #### Tree sizes ([SW19]'s input size) -/

theorem hfObjListSize_append (l l' : List (HFObj N)) :
    hfObjListSize (l ++ l') = hfObjListSize l + hfObjListSize l' := by
  induction l with
  | nil => simp [hfObjListSize]
  | cons x l ih => rw [List.cons_append, hfObjListSize, hfObjListSize, ih, Nat.add_assoc]

theorem hfObjListSize_map {α : Type*} (f : α → HFObj N) (l : List α) :
    hfObjListSize (l.map f) = (l.map fun a => hfObjSize (f a)).sum := by
  induction l with
  | nil => simp [hfObjListSize]
  | cons a l ih => rw [List.map_cons, hfObjListSize, ih, List.map_cons, List.sum_cons]

theorem hfObjSize_cellNode (c : List (Coset N)) :
    hfObjSize (cellNode c) = (c.map fun a => a.2.length + 2).sum + 1 := by
  rw [cellNode, hfObjSize, hfObjListSize_map]
  rfl

theorem hfObjSize_encNode (cells : List (List (Coset N))) (ρ : Perm (Fin N))
    (S : List (Perm (Fin N))) :
    hfObjSize (encNode cells ρ S) =
      (cells.map fun c => (c.map fun a => a.2.length + 2).sum + 1).sum + (S.length + 2) + 1 := by
  rw [encNode, hfObjSize, hfObjListSize_append, hfObjListSize_map]
  simp only [hfObjListSize, hfObjSize, hfObjSize_cellNode, Nat.add_zero]

/-- A sum of a mapped list is at most the length times a bound of the summands. -/
theorem sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) {B : ℕ}
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- **The tree size of an object of the encoding shape**, for at most `nc` cells of at most `na`
cosets with at most `s` generators each. -/
theorem hfObjSize_encNode_le {nc na s : ℕ} {cells : List (List (Coset N))} {ρ : Perm (Fin N)}
    {S : List (Perm (Fin N))} (hnc : cells.length ≤ nc) (hna : ∀ c ∈ cells, c.length ≤ na)
    (hs : ∀ c ∈ cells, ∀ a ∈ c, a.2.length ≤ s) :
    hfObjSize (encNode cells ρ S) ≤ nc * (na * (s + 2) + 1) + S.length + 3 := by
  rw [hfObjSize_encNode]
  have h1 : (cells.map fun c => (c.map fun a => a.2.length + 2).sum + 1).sum ≤
      cells.length * (na * (s + 2) + 1) := by
    refine sum_map_le_length_mul cells _ fun c hc => ?_
    have := sum_map_le_length_mul c (fun a => a.2.length + 2) (B := s + 2)
      fun a ha => by have := hs c hc a ha; omega
    have := Nat.mul_le_mul_right (s + 2) (hna c hc)
    omega
  have h2 := Nat.mul_le_mul_right (na * (s + 2) + 1) hnc
  omega

/-- **The [SW19] input size of the encoding of Corollary 1**: at most
`|R| (|X| (|gens| + 2 d² + 2) + 1) + |perms| + 3`. -/
theorem hfObjSize_encodeIn_le (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Perm (Fin m))) (R X : List (Record d)) :
    hfObjSize (encodeIn O Q gens perms R X) ≤
      R.length * (X.length * (gens.length + 2 * (d * d) + 2) + 1) + perms.length + 3 := by
  rw [encodeIn_eq_encNode]
  exact hfObjSize_encNode_le (length_encCells_le O Q gens perms R X)
    (fun c hc => length_le_of_mem_encCells O Q gens perms R X hc)
    (fun c hc a ha => gens_le_of_mem_encCells O Q gens perms R X hc ha)

/-! #### Equality of objects of the encoding shape -/

theorem objEqTest_cosetNode (M : MembershipOracle) (a b : Coset N) :
    objEqTest M (cosetNode a) (cosetNode b) = cosetEqTest M a.1 a.2 b.1 b.2 := by
  simp only [cosetNode, objEqTest]

/-- `cosetEqTest` is symmetric (it decides equality of the labeling cosets). -/
theorem cosetEqTest_comm (M : MembershipOracle) (ρ : Perm (Fin N)) (S : List (Perm (Fin N)))
    (ρ' : Perm (Fin N)) (S' : List (Perm (Fin N))) :
    cosetEqTest M ρ S ρ' S' = cosetEqTest M ρ' S' ρ S := by
  rw [Bool.eq_iff_iff, cosetEqTest_iff, cosetEqTest_iff]
  exact ⟨fun h ℓ => (h ℓ).symm, fun h ℓ => (h ℓ).symm⟩

/-- Every coset of `c` equals some coset of `c'` (by `cosetEqTest`). -/
def subsetF (M : MembershipOracle) (c c' : List (Coset N)) : Bool :=
  c.all fun a => c'.any fun b => cosetEqTest M a.1 a.2 b.1 b.2

/-- The comparison of two cells: inclusion both ways. -/
def cellEqF (M : MembershipOracle) (c c' : List (Coset N)) : Bool :=
  subsetF M c c' && subsetF M c' c

theorem subsetTest_map_cosetNode (M : MembershipOracle) (c c' : List (Coset N)) :
    subsetTest M (c.map cosetNode) (c'.map cosetNode) = subsetF M c c' := by
  induction c with
  | nil => simp [subsetTest, subsetF]
  | cons a c ih =>
    rw [List.map_cons, subsetTest, ih]
    simp only [subsetF, List.all_cons, List.any_map, Function.comp_def, objEqTest_cosetNode]

theorem memTest_map_cosetNode (M : MembershipOracle) (c : List (Coset N)) (b : Coset N) :
    memTest M (c.map cosetNode) (cosetNode b) = c.any fun a => cosetEqTest M a.1 a.2 b.1 b.2 := by
  induction c with
  | nil => simp [memTest]
  | cons a c ih =>
    rw [List.map_cons, memTest, ih, objEqTest_cosetNode, List.any_cons]

/-- **Comparing two cells**: `objEqTest` on cells is inclusion both ways. -/
theorem objEqTest_cellNode (M : MembershipOracle) (c c' : List (Coset N)) :
    objEqTest M (cellNode c) (cellNode c') = cellEqF M c c' := by
  rw [cellNode, cellNode, objEqTest, subsetTest_map_cosetNode]
  unfold cellEqF subsetF
  congr 1
  rw [List.all_map]
  congr 1
  funext b
  simp only [Function.comp_apply, memTest_map_cosetNode]
  congr 1
  funext a
  exact cosetEqTest_comm M _ _ _ _

theorem tupleEqTest_of_length_ne (M : MembershipOracle) {l l' : List (HFObj N)}
    (h : l.length ≠ l'.length) : tupleEqTest M l l' = false := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact absurd rfl h
    | cons y l' => simp [tupleEqTest]
  | cons x l ih =>
    cases l' with
    | nil => simp [tupleEqTest]
    | cons y l' =>
      rw [tupleEqTest, ih (by simpa using h), Bool.and_false]

theorem tupleEqTest_map_append (M : MembershipOracle) {cells cells' : List (List (Coset N))}
    (h : cells.length = cells'.length) (a b : HFObj N) :
    tupleEqTest M (cells.map cellNode ++ [a]) (cells'.map cellNode ++ [b]) =
      ((List.zipWith (cellEqF M) cells cells').all id && objEqTest M a b) := by
  induction cells generalizing cells' with
  | nil =>
    cases cells' with
    | nil => simp [tupleEqTest]
    | cons c' cells' => simp at h
  | cons c cells ih =>
    cases cells' with
    | nil => simp at h
    | cons c' cells' =>
      rw [List.map_cons, List.map_cons, List.cons_append, List.cons_append, tupleEqTest,
        ih (by simpa using h), objEqTest_cellNode, List.zipWith_cons_cons, List.all_cons]
      simp only [id, Bool.and_assoc]

/-- **Comparing two objects of the encoding shape** with the same number of cells: the cells
pairwise and the final cosets. -/
theorem objEqTest_encNode (M : MembershipOracle) {cells cells' : List (List (Coset N))}
    (h : cells.length = cells'.length) (ρ ρ' : Perm (Fin N)) (S S' : List (Perm (Fin N))) :
    objEqTest M (encNode cells ρ S) (encNode cells' ρ' S') =
      ((List.zipWith (cellEqF M) cells cells').all id && cosetEqTest M ρ S ρ' S') := by
  rw [encNode, encNode, objEqTest, tupleEqTest_map_append M h, objEqTest]

/-- Objects of the encoding shape with different numbers of cells differ. -/
theorem objEqTest_encNode_of_ne (M : MembershipOracle) {cells cells' : List (List (Coset N))}
    (h : cells.length ≠ cells'.length) (ρ ρ' : Perm (Fin N)) (S S' : List (Perm (Fin N))) :
    objEqTest M (encNode cells ρ S) (encNode cells' ρ' S') = false := by
  rw [encNode, encNode, objEqTest]
  exact tupleEqTest_of_length_ne M (by simpa using h)

/-! #### Prefixes, for loop invariants -/

theorem all_take_succ {α : Type*} (q : α → Bool) (l : List α) {r : ℕ} (hr : r < l.length) :
    (l.take (r + 1)).all q = ((l.take r).all q && q l[r]) := by
  rw [List.take_succ_eq_append_getElem hr, List.all_append]
  simp

theorem any_take_succ {α : Type*} (q : α → Bool) (l : List α) {r : ℕ} (hr : r < l.length) :
    (l.take (r + 1)).any q = ((l.take r).any q || q l[r]) := by
  rw [List.take_succ_eq_append_getElem hr, List.any_append]
  simp

end CanonEncF

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Conjugating a list of permutations (the generators of a relabeled coset) -/

namespace ConjGensW

/-- Input: the address of `h` (preserved). -/
abbrev ph : Fin 24 := 0
/-- Input: the address of `h⁻¹` (preserved). -/
abbrev phi : Fin 24 := 1
/-- Input: the address of the list `X` (preserved). -/
abbrev px : Fin 24 := 2
/-- The frontier. -/
abbrev frontier : Fin 24 := 3
/-- Output: the address of the list of conjugates, the initial frontier. -/
abbrev res : Fin 24 := 4
/-- Loop index. -/
abbrev r : Fin 24 := 5
/-- The length of `X`. -/
abbrev len : Fin 24 := 6
/-- Scratch. -/
abbrev t : Fin 24 := 7
/-- Scratch. -/
abbrev u : Fin 24 := 8
/-- Constant one. -/
abbrev one : Fin 24 := 9
/-- The address of the first pointer of the output. -/
abbrev dst : Fin 24 := 10

/-- The bank of `PermMul`: register `j` is register `12 + j`. -/
def mbank (j : Fin 12) : Fin 24 := ⟨12 + j.val, by have := j.2; omega⟩

/-- `PermMul`'s first operand. -/
abbrev mPa : Fin 24 := mbank PermMul.pa
/-- `PermMul`'s second operand. -/
abbrev mPb : Fin 24 := mbank PermMul.pb
/-- `PermMul`'s frontier. -/
abbrev mFr : Fin 24 := mbank PermMul.frontier
/-- `PermMul`'s result. -/
abbrev mRes : Fin 24 := mbank PermMul.res

/-- `PermMul` in its bank. -/
def mulCode : Code .standard 24 := PermMul.program.rename mbank

theorem mbank_injective : mbank.Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [mbank] at this
  exact Fin.ext (by omega)

theorem mbank_ne (j : Fin 12) (i : Fin 24) (hi : i.val < 12) : mbank j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [mbank] at this
  omega

/-- One element: `h * X[r]` and then `(h * X[r]) * h⁻¹` (`PermMul` twice), and the pointer to the
result. -/
def body : Code .standard 24 := ram[
  t ← px + one; t ← t + r; t ← *t;
  mPa ← ph; mPb ← t; mFr ← frontier; ⟪mulCode⟫; u ← mRes; frontier ← mFr;
  mPa ← u; mPb ← phi; mFr ← frontier; ⟪mulCode⟫; u ← mRes; frontier ← mFr;
  t ← dst + r; *t ← u; r ← r + one ]

/-- All elements. -/
def loop : Code .standard 24 := .loop (.lt r len) body

/-- Reserve the length and the pointers at the frontier, then conjugate every element. -/
def program : Code .standard 24 := ram[
  one ← #1; res ← frontier; len ← *px; *res ← len; dst ← res + one; t ← dst + len;
  frontier ← t; r ← #0; ⟪loop⟫ ]

/-- The instruction bound for `n` elements of degree `N`. -/
def time (N n : ℕ) : ℕ := n * (18 * N + 40) + 12

/-- The cells allocated for `n` elements of degree `N`. -/
def alloc (N n : ℕ) : ℕ := 1 + n + n * (2 * (N + 1))

/-- The loop invariant after `k` elements. -/
def Inv (w : ℕ) (x : Data 24) {N : ℕ} (X : List (Equiv.Perm (Fin N))) (h : Equiv.Perm (Fin N))
    (f : ℕ) (k : ℕ) (y : Data 24) : Prop :=
  y.regs ph = x.regs ph ∧ y.regs phi = x.regs phi ∧ y.regs px = x.regs px ∧ y.regs one = 1 ∧
    y.regs dst = f + 1 ∧ y.regs len = X.length ∧ y.regs res = f ∧
    y.regs frontier = f + 1 + X.length + k * (2 * (N + 1)) ∧ y.mem f = X.length ∧
    (∀ a < f, y.mem a = x.mem a) ∧
    ∀ k' (hk : k' < k) (hk' : k' < X.length),
      y.mem (f + 1 + k') = f + 1 + X.length + k' * (2 * (N + 1)) + (N + 1) ∧
      PermAt w y.mem (f + 1 + X.length + k' * (2 * (N + 1)) + (N + 1)) (h * X[k'] * h⁻¹)
        (y.regs frontier)

theorem body_step {w : ℕ} {x : Data 24} {N : ℕ} {X : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} {f : ℕ} (hh : PermAt w x.mem (x.regs ph) h f)
    (hhi : PermAt w x.mem (x.regs phi) h⁻¹ f) (hX : PermListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + alloc N X.length)) (y : Data 24) (hy : Inv w x X h f (y.regs r) y)
    (hlt : y.regs r < X.length) :
    ∃ z, ExecWithin w body y z (18 * N + 38) ∧ Inv w x X h f (y.regs r + 1) z ∧
      z.regs r = y.regs r + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs r = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨yph, yphi, ypx, yone, ydst, ylen, yres, yfr, ymf, ymem, ycells⟩ := hy
  obtain ⟨F, hFdef⟩ : ∃ F, f + 1 + X.length + k * (2 * (N + 1)) = F := ⟨_, rfl⟩
  rw [hFdef] at yfr
  rw [yfr] at ycells
  have hal : alloc N X.length = 1 + X.length + X.length * (2 * (N + 1)) := rfl
  have hPT : PermMul.time N = 9 * N + 11 := rfl
  have hPA : PermMul.alloc N = N + 1 := rfl
  have hkF : (k + 1) * (2 * (N + 1)) ≤ X.length * (2 * (N + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hk1 : (k + 1) * (2 * (N + 1)) = k * (2 * (N + 1)) + 2 * (N + 1) := Nat.succ_mul _ _
  have hFe : F + (N + 1) + (N + 1) = f + 1 + X.length + (k + 1) * (2 * (N + 1)) := by
    omega
  have hXf := hX.1
  have hXlen := hX.2.1
  have hpk : y.mem (x.regs px + 1 + k) = x.mem (x.regs px + 1 + k) := ymem _ (by omega)
  have hXk : PermAt w y.mem (x.mem (x.regs px + 1 + k)) X[k] F :=
    ((hX.2.2 k hlt).mono_mem ymem).mono (by omega)
  have hhF : PermAt w y.mem (x.regs ph) h F := (hh.mono_mem ymem).mono (by omega)
  have hhiF : PermAt w y.mem (x.regs phi) h⁻¹ F := (hhi.mono_mem ymem).mono (by omega)
  have f1 : Fits w (x.regs px + 1) := hfit.of_le (by omega)
  have f2 : Fits w (x.regs px + 1 + k) := hfit.of_le (by omega)
  have f3 : Fits w (F + PermMul.alloc N) := hfit.of_le (by omega)
  have f4 : Fits w (F + (N + 1) + PermMul.alloc N) := hfit.of_le (by omega)
  have f5 : Fits w (f + 1 + k) := hfit.of_le (by omega)
  have f6 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [ypx, yone, hk, hpk, yph, yfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermMul.exec (y₁.comap mbank) (σ := h) (τ := X[k]) (f := F)
      (by show y₁.regs mFr = F; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs mPa) h F; rw [em₁]; subst hy₁; wram_simp; exact hhF)
      (by show PermAt w y₁.mem (y₁.regs mPb) X[k] F; rw [em₁]; subst hy₁; wram_simp; exact hXk)
      f3)
    renamed mbank_injective with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have hres₁' : z₁.regs mRes = F := hres₁
  have hP₁r : PermAt w z₁.mem F (h * X[k]) (z₁.regs mFr) := hP₁
  have hfr₁' : z₁.regs mFr ≤ F + PermMul.alloc N := hfr₁
  have hfr₁e : z₁.regs mFr = F + (N + 1) := by
    have := hP₁r.1
    omega
  have hP₁' : PermAt w z₁.mem F (h * X[k]) (F + (N + 1)) := by
    rw [← hfr₁e]; exact hP₁r
  have k₁ : ∀ i : Fin 24, i.val < 12 → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i fun j => mbank_ne j i hi
  have z₁phi : z₁.regs phi = x.regs phi := by
    rw [k₁ phi (by decide)]; subst hy₁; wram_simp [yphi]
  have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hhiF₁ : PermAt w z₁.mem (x.regs phi) h⁻¹ (F + (N + 1)) :=
    (hhiF.mono_mem m₁).mono (by omega)
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁
  wram_exec [hres₁', hfr₁e, z₁phi]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (PermMul.exec (y₂.comap mbank) (σ := h * X[k]) (τ := h⁻¹) (f := F + (N + 1))
      (by show y₂.regs mFr = F + (N + 1); subst hy₂; wram_simp)
      (by show PermAt w y₂.mem (y₂.regs mPa) (h * X[k]) (F + (N + 1)); rw [em₂]; subst hy₂;
          wram_simp; exact hP₁')
      (by show PermAt w y₂.mem (y₂.regs mPb) h⁻¹ (F + (N + 1)); rw [em₂]; subst hy₂; wram_simp;
          exact hhiF₁)
      f4)
    renamed mbank_injective with z₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have hres₂' : z₂.regs mRes = F + (N + 1) := hres₂
  have hP₂r : PermAt w z₂.mem (F + (N + 1)) (h * X[k] * h⁻¹) (z₂.regs mFr) := hP₂
  have hfr₂' : z₂.regs mFr ≤ F + (N + 1) + PermMul.alloc N := hfr₂
  have hfr₂e : z₂.regs mFr = F + (N + 1) + (N + 1) := by
    have := hP₂r.1
    omega
  have hP₂' : PermAt w z₂.mem (F + (N + 1)) (h * X[k] * h⁻¹) (F + (N + 1) + (N + 1)) := by
    rw [← hfr₂e]; exact hP₂r
  have k₂ : ∀ i : Fin 24, i.val < 12 → z₂.regs i = y₂.regs i :=
    fun i hi => hframe₂ i fun j => mbank_ne j i hi
  have keep : ∀ i : Fin 24, i.val < 12 → i ≠ t → i ≠ u → i ≠ frontier →
      z₂.regs i = y.regs i := by
    intro i hi h₁ h₂ h₃
    rw [k₂ i hi]; subst hy₂; wram_simp; rw [k₁ i hi]; subst hy₁; wram_simp
  have z₂dst : z₂.regs dst = f + 1 := (keep dst (by decide) (by decide) (by decide)
    (by decide)).trans ydst
  have z₂one : z₂.regs one = 1 := (keep one (by decide) (by decide) (by decide)
    (by decide)).trans yone
  have z₂r : z₂.regs r = k := (keep r (by decide) (by decide) (by decide) (by decide)).trans hk
  have z₂ph : z₂.regs ph = x.regs ph := (keep ph (by decide) (by decide) (by decide)
    (by decide)).trans yph
  have z₂phi : z₂.regs phi = x.regs phi := (keep phi (by decide) (by decide) (by decide)
    (by decide)).trans yphi
  have z₂px : z₂.regs px = x.regs px := (keep px (by decide) (by decide) (by decide)
    (by decide)).trans ypx
  have z₂len : z₂.regs len = X.length := (keep len (by decide) (by decide) (by decide)
    (by decide)).trans ylen
  have z₂res : z₂.regs res = f := (keep res (by decide) (by decide) (by decide)
    (by decide)).trans yres
  have m₂ : ∀ a < F, z₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, m₁ a ha]
  clear hframe₂ hmem₂ hP₂ hfr₂ hres₂ k₁ k₂ keep hP₂r
  wram_exec [hres₂', hfr₂e, z₂dst, z₂one, z₂r]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [z₂ph], by wram_simp [z₂phi], by wram_simp [z₂px], by wram_simp [z₂one],
    by wram_simp [z₂dst], by wram_simp [z₂len], by wram_simp [z₂res], by wram_simp; exact hFe,
    by wram_simp; rw [m₂ f (by omega)]; exact ymf,
    fun a ha => by wram_simp; rw [m₂ a (by omega)]; exact ymem a ha, fun k' hk' hk'' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
  · obtain ⟨c1, c2⟩ := ycells k' hk' hk''
    have hA : f + 1 + X.length + k' * (2 * (N + 1)) + (N + 1) + 1 + N ≤ F := by
      have : (k' + 1) * (2 * (N + 1)) ≤ k * (2 * (N + 1)) := Nat.mul_le_mul_right _ hk'
      rw [Nat.succ_mul] at this
      omega
    refine ⟨?_, ?_⟩
    · wram_simp; rw [m₂ _ (by omega)]; exact c1
    · wram_simp
      refine (c2.frame fun a ha₁ ha₂ => ?_).mono (by omega)
      rw [Function.update_of_ne (by omega), m₂ a (by omega)]
  · refine ⟨by wram_simp; omega, ?_⟩
    wram_simp
    rw [hFdef]
    refine PermAt.mono (f := F + (N + 1) + (N + 1)) (hP₂'.frame fun a ha₁ ha₂ => ?_) ?_
    · rw [Function.update_of_ne (by omega)]
    · omega

/-- **Conjugation of a list.** With `h` at `ph`, `h⁻¹` at `phi` and a list `X` at `px`
(`PermListAt`), all of degree `N` below the frontier `f`, and `f + alloc N |X|` fitting a word,
the program writes the list `X.map (h * · * h⁻¹)` at `f` (`PermListAt`), leaves `f` in `res`, and
advances the frontier to `f + alloc N |X|`, within `time N |X|` instructions. Memory below `f` and
the registers `ph`, `phi`, `px` are unchanged. (The program and proof of `ConjListW` of
`Groups/AltFactors.lean`, which this module does not import.) -/
theorem exec {w : ℕ} (x : Data 24) {N f : ℕ} {X : List (Equiv.Perm (Fin N))}
    {h : Equiv.Perm (Fin N)} (hf : x.regs frontier = f) (hh : PermAt w x.mem (x.regs ph) h f)
    (hhi : PermAt w x.mem (x.regs phi) h⁻¹ f) (hX : PermListAt w x.mem (x.regs px) X f)
    (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w program x y (time N X.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (X.map fun s => h * s * h⁻¹) (y.regs frontier) ∧
      y.regs frontier = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs ph = x.regs ph ∧ y.regs phi = x.regs phi ∧ y.regs px = x.regs px := by
  have hal : alloc N X.length = 1 + X.length + X.length * (2 * (N + 1)) := rfl
  have hXf := hX.1
  have hXlen := hX.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hffn : Fits w (f + 1 + X.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hXlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁r : y₁.regs r = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv w x X h f (y₁.regs r) y₁ := by
    rw [hy₁r]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf],
      by wram_simp, by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf],
      fun a ha => by wram_simp, fun k' hk' => absurd hk' (by simp)⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := r) (limit := len) (body := body)
    (Inv w x X h f) (fun y hy => hy.2.2.2.2.2.1) (body_step hh hhi hX hfit) (by omega) hI₁
  rw [hy₁r, Nat.sub_zero] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨yph, yphi, ypx, -, -, -, yres, yfr, ymf, ymem, ycells⟩ := hI₂
  have e : X.length * (18 * N + 38 + 2) = X.length * (18 * N + 40) := by ring
  refine ⟨by unfold time; omega, yres, ⟨?_, ?_, fun k hk => ?_⟩, by rw [yfr, hal]; ring,
    ymem, yph, yphi, ypx⟩
  · rw [yfr, List.length_map]; omega
  · rw [List.length_map]; exact ymf
  · rw [List.length_map] at hk
    obtain ⟨c1, c2⟩ := ycells k hk hk
    rw [c1]
    simp only [List.getElem_map]
    exact c2

/-- **Conjugation of a list on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 24 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {X : List (Equiv.Perm (Fin N))} {h : Equiv.Perm (Fin N)} (hf : x.regs (g frontier) = f)
    (hh : PermAt w x.mem (x.regs (g ph)) h f) (hhi : PermAt w x.mem (x.regs (g phi)) h⁻¹ f)
    (hX : PermListAt w x.mem (x.regs (g px)) X f) (hfit : Fits w (f + alloc N X.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N X.length) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (X.map fun s => h * s * h⁻¹) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc N X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g ph) = x.regs (g ph) ∧ y.regs (g phi) = x.regs (g phi) ∧
      y.regs (g px) = x.regs (g px) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hh hhi hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ConjGensW

/-! ### The transpositions `symGens m` -/

namespace SymGensF

open Algorithm Algorithm.CanonTransporter Equiv

/-- Indexing a `flatMap` whose blocks all have length `m`. -/
theorem getElem_flatMap_const_length {α β : Type*} (f : α → List β) {m : ℕ}
    (hf : ∀ a, (f a).length = m) (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < m)
    (h : i * m + j < (l.flatMap f).length) :
    (l.flatMap f)[i * m + j] = (f l[i])[j]'(by rw [hf]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (f a).length = m := hf a
      rw [List.getElem_append_right (by rw [hlen, Nat.succ_mul]; omega)]
      have e : i.succ * m + j - (f a).length = i * m + j := by rw [hlen, Nat.succ_mul]; omega
      simp only [e]
      exact ih (by simpa using hi) _

theorem length_flatMap_const_length {α β : Type*} (f : α → List β) {m : ℕ}
    (hf : ∀ a, (f a).length = m) (l : List α) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons, Nat.succ_mul]; omega

/-- `symGens m` has `m²` entries. -/
theorem length_symGens (m : ℕ) : (symGens m).length = m * m := by
  unfold symGens
  rw [length_flatMap_const_length _ (m := m) (fun i => by simp) _, List.length_finRange]

theorem pos_of_lt_mul_self {k m : ℕ} (hk : k < m * m) : 0 < m :=
  Nat.pos_of_ne_zero (by rintro rfl; simp at hk)

/-- **The transposition at index `k = i m + j`** of `symGens m` is `swap i j`. -/
theorem getElem_symGens (m : ℕ) {k : ℕ} (hk : k < m * m) :
    (symGens m)[k]'(by rw [length_symGens]; exact hk) =
      swap (Fin.mk (k / m) (Nat.div_lt_of_lt_mul hk))
        (Fin.mk (k % m) (Nat.mod_lt _ (pos_of_lt_mul_self hk))) := by
  have hm := pos_of_lt_mul_self hk
  have hdiv : k / m < m := Nat.div_lt_of_lt_mul hk
  have hmod : k % m < m := Nat.mod_lt _ hm
  have e : k = k / m * m + k % m := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k m).symm
  have h1 := getElem_flatMap_const_length (fun i : Fin m => (List.finRange m).map fun j => swap i j)
    (m := m) (fun i => by simp) (List.finRange m) (i := k / m) (j := k % m)
    (by rw [List.length_finRange]; exact hdiv) hmod
    (by rw [← e, length_flatMap_const_length _ (m := m) (fun i => by simp), List.length_finRange]
        exact hk)
  unfold symGens
  simp only [← e] at h1
  rw [h1]
  simp [List.getElem_finRange]

/-- The value of `swap i j` at `t`, on naturals. -/
def swapVal (i j t : ℕ) : ℕ := if t = i then j else if t = j then i else t

theorem swap_apply_val {m : ℕ} (i j t : Fin m) : (swap i j t : ℕ) = swapVal i j t := by
  rw [swap_apply_def, swapVal]
  by_cases h₁ : t = i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true (congrArg Fin.val h₁))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => h₁ (Fin.ext h)))]
    by_cases h₂ : t = j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₂), ite_eq_left_of_eq_true _ _ (eq_true (congrArg Fin.val h₂))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₂),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => h₂ (Fin.ext h)))]

end SymGensF

namespace SymGensW

open Algorithm Algorithm.CanonTransporter Equiv SymGensF

/-- The degree `m` (preserved). -/
abbrev n : Fin 16 := 0
/-- The frontier. -/
abbrev frontier : Fin 16 := 1
/-- Output: the address of the list (the initial frontier). -/
abbrev res : Fin 16 := 2
/-- Constant one. -/
abbrev one : Fin 16 := 3
/-- The index `k` of the current transposition. -/
abbrev k : Fin 16 := 4
/-- `k / m`. -/
abbrev i : Fin 16 := 5
/-- `k % m`. -/
abbrev j : Fin 16 := 6
/-- The entry index. -/
abbrev t : Fin 16 := 7
/-- The address of the current transposition. -/
abbrev P : Fin 16 := 8
/-- The entry value. -/
abbrev v : Fin 16 := 9
/-- Address scratch. -/
abbrev a : Fin 16 := 10
/-- `m²`. -/
abbrev nn2 : Fin 16 := 11
/-- `m + 1`. -/
abbrev sz : Fin 16 := 12

/-- Entry `t` of `swap i j`. -/
def entryBody : Code .standard 16 := ram[
  if t = i then [ v ← j ] else [ if t = j then [ v ← i ] else [ v ← t ] ];
  a ← P + one; a ← a + t; *a ← v; t ← t + one ]

/-- All entries. -/
def entryLoop : Code .standard 16 := .loop (.lt t n) entryBody

/-- Transposition `k = i m + j`: its pointer at `res + 1 + k`, then `swap i j` at `P`. -/
def genBody : Code .standard 16 := ram[
  i ← k / n; j ← k % n;
  a ← res + one; a ← a + k; *a ← P;
  *P ← n; t ← #0; ⟪entryLoop⟫;
  P ← P + sz; k ← k + one ]

/-- All transpositions. -/
def genLoop : Code .standard 16 := .loop (.lt k nn2) genBody

/-- **`symGens m`**: the list node `[m², →σ₀, …]` at the frontier, then the transpositions
`σ_{im+j} = swap i j`, each of `m + 1` cells. -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; nn2 ← n * n; *res ← nn2; P ← res + one; P ← P + nn2;
  sz ← n + one; k ← #0; ⟪genLoop⟫; frontier ← P ]

/-- The instruction bound for degree `m`. -/
def time (m : ℕ) : ℕ := m * m * (11 * m + 20) + 12

/-- The cells allocated for degree `m`. -/
def alloc (m : ℕ) : ℕ := 1 + m * m + m * m * (m + 1)

/-- The invariant of the entry loop after `s` entries, from the memory `m₀` at its start. -/
def EInv (m I J Pa : ℕ) (m₀ : ℕ → ℕ) (s : ℕ) (y : Data 16) : Prop :=
  y.regs n = m ∧ y.regs i = I ∧ y.regs j = J ∧ y.regs P = Pa ∧ y.regs one = 1 ∧
    (∀ s' < s, y.mem (Pa + 1 + s') = swapVal I J s') ∧
    ∀ c, ¬(Pa + 1 ≤ c ∧ c < Pa + 1 + s) → y.mem c = m₀ c

theorem entry_step {w m I J Pa : ℕ} {m₀ : ℕ → ℕ} (hI : I < m) (hJ : J < m)
    (hfit : Fits w (Pa + 1 + m)) (y : Data 16) (hy : EInv m I J Pa m₀ (y.regs t) y)
    (hlt : y.regs t < m) :
    ∃ z, ExecWithin w entryBody y z 9 ∧ EInv m I J Pa m₀ (y.regs t + 1) z ∧
      z.regs t = y.regs t + 1 := by
  obtain ⟨s, hs⟩ : ∃ s, y.regs t = s := ⟨_, rfl⟩
  rw [hs] at hy hlt ⊢
  obtain ⟨yn, yi, yj, yP, yone, hdone, hrest⟩ := hy
  have f1 : Fits w (Pa + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Pa + 1 + s) := hfit.of_le (by omega)
  have f3 : Fits w (s + 1) := hfit.of_le (by omega)
  have fI : Fits w I := hfit.of_le (by omega)
  have fJ : Fits w J := hfit.of_le (by omega)
  have fs : Fits w s := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun s' => swapVal I J s') hdone hrest rfl
  unfold entryBody
  wram_exec [hs, yi, yj, yP, yone]
  · have hv : swapVal I J s = J := by simp [swapVal, hc]
    rw [hv] at hc' hr'
    refine ⟨⟨by wram_simp [yn], by wram_simp [yi], by wram_simp [yj], by wram_simp [yP],
      by wram_simp [yone], fun s' hs' => by wram_simp; exact hc' s' hs',
      fun c hc₂ => by wram_simp; exact hrest c (by omega)⟩,
      by wram_simp⟩
  · have hv : swapVal I J s = I := by simp [swapVal, *]
    rw [hv] at hc' hr'
    refine ⟨⟨by wram_simp [yn], by wram_simp [yi], by wram_simp [yj], by wram_simp [yP],
      by wram_simp [yone], fun s' hs' => by wram_simp; exact hc' s' hs',
      fun c hc₂ => by wram_simp; exact hrest c (by omega)⟩,
      by wram_simp⟩
  · have hv : swapVal I J s = s := by simp [swapVal, *]
    rw [hv] at hc' hr'
    refine ⟨⟨by wram_simp [yn], by wram_simp [yi], by wram_simp [yj], by wram_simp [yP],
      by wram_simp [yone], fun s' hs' => by wram_simp; exact hc' s' hs',
      fun c hc₂ => by wram_simp; exact hrest c (by omega)⟩,
      by wram_simp⟩

/-- The address of transposition `k'` (each takes `m + 1` cells after the list node). -/
def addr (f m k' : ℕ) : ℕ := f + 1 + m * m + k' * (m + 1)

/-- The invariant of the generator loop after `kk` transpositions, from the memory `x₀` at the
start. -/
def GInv (w m f : ℕ) (x₀ : ℕ → ℕ) (kk : ℕ) (y : Data 16) : Prop :=
  y.regs n = m ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs nn2 = m * m ∧ y.regs sz = m + 1 ∧
    y.regs P = addr f m kk ∧ y.mem f = m * m ∧ (∀ c < f, y.mem c = x₀ c) ∧
    ∀ k' (hk : k' < kk) (hk' : k' < (symGens m).length),
      y.mem (f + 1 + k') = addr f m k' ∧
      PermAt w y.mem (addr f m k') (symGens m)[k'] (addr f m kk)

theorem gen_step {w m f : ℕ} {x₀ : ℕ → ℕ} (hfit : Fits w (f + alloc m)) (y : Data 16)
    (hy : GInv w m f x₀ (y.regs k) y) (hlt : y.regs k < m * m) :
    ∃ z, ExecWithin w genBody y z (11 * m + 12) ∧ GInv w m f x₀ (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨kk, hkk⟩ : ∃ kk, y.regs k = kk := ⟨_, rfl⟩
  rw [hkk] at hy hlt ⊢
  obtain ⟨yn, yres, yone, ynn, ysz, yP, ymf, ymem, ycells⟩ := hy
  have hal : alloc m = 1 + m * m + m * m * (m + 1) := rfl
  have hm : 0 < m := pos_of_lt_mul_self hlt
  have hI : kk / m < m := Nat.div_lt_of_lt_mul hlt
  have hJ : kk % m < m := Nat.mod_lt _ hm
  have hIle : kk / m ≤ kk := Nat.div_le_self kk m
  have hJle : kk % m ≤ kk := Nat.mod_le kk m
  have hkm : (kk + 1) * (m + 1) ≤ m * m * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  have hk1 : (kk + 1) * (m + 1) = kk * (m + 1) + (m + 1) := Nat.succ_mul _ _
  have hA : addr f m kk + 1 + m ≤ f + alloc m := by unfold addr; omega
  have hA' : addr f m (kk + 1) = addr f m kk + 1 + m := by unfold addr; omega
  have hAlo : f + 1 + m * m ≤ addr f m kk := by unfold addr; omega
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + kk) := hfit.of_le (by omega)
  have f3 : Fits w (kk / m) := hfit.of_le (by omega)
  have f4 : Fits w (kk % m) := hfit.of_le (by omega)
  have f5 : Fits w (addr f m kk + (m + 1)) := hfit.of_le (by omega)
  have f6 : Fits w (kk + 1) := hfit.of_le (by omega)
  have fA : Fits w (addr f m kk + 1 + m) := hfit.of_le hA
  unfold genBody
  wram_exec [hkk, yn, yres, yone, yP]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁t : y₁.regs t = 0 := by subst hy₁; wram_simp
  have hE₁ : EInv m (kk / m) (kk % m) (addr f m kk) y₁.mem (y₁.regs t) y₁ := by
    rw [hy₁t]
    subst hy₁
    exact ⟨by wram_simp [yn], by wram_simp, by wram_simp, by wram_simp [yP], by wram_simp [yone],
      fun s' hs' => absurd hs' (Nat.not_lt_zero _), fun c _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂n, -, -, y₂P, y₂one, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := t) (limit := n) (body := entryBody) (N := m) (T := 9)
      (EInv m (kk / m) (kk % m) (addr f m kk) y₁.mem) (fun z hz => hz.1)
      (entry_step hI hJ fA) (by omega) hE₁
  rw [hy₁t, Nat.sub_zero] at hy₂
  have y₂sz : y₂.regs sz = m + 1 := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [ysz]
  have y₂k : y₂.regs k = kk := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [hkk]
  have y₂res : y₂.regs res = f := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [yres]
  have y₂nn : y₂.regs nn2 = m * m := by
    rw [hy₂.regs_eq (by decide)]; subst hy₁; wram_simp [ynn]
  -- the memory after the two writes before the loop
  have hm₁ : ∀ c, y₁.mem c = Function.update (Function.update y.mem (f + 1 + kk) (addr f m kk))
      (addr f m kk) m c := by
    intro c; subst hy₁; rfl
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂P, y₂sz, y₂k, y₂one]
  have hread : ∀ c, ¬(addr f m kk + 1 ≤ c ∧ c < addr f m kk + 1 + m) → y₂.mem c =
      Function.update (Function.update y.mem (f + 1 + kk) (addr f m kk)) (addr f m kk) m c := by
    intro c hc
    rw [hrest c hc, hm₁ c]
  refine ⟨⟨by wram_simp [y₂n], by wram_simp [y₂res], by wram_simp [y₂one],
    by wram_simp [y₂nn], by wram_simp [y₂sz], by wram_simp; omega, ?_, fun c hc => ?_,
    fun k' hk' hk'' => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [hread f (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ymf
  · wram_simp
    rw [hread c (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ymem c hc
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
    · obtain ⟨c1, c2⟩ := ycells k' hk' hk''
      have hk'le : addr f m k' + 1 + m ≤ addr f m kk := by
        have : (k' + 1) * (m + 1) ≤ kk * (m + 1) := Nat.mul_le_mul_right _ hk'
        rw [Nat.succ_mul] at this
        unfold addr; omega
      have hk'lo : f + 1 + m * m ≤ addr f m k' := by unfold addr; omega
      refine ⟨?_, ?_⟩
      · rw [hread _ (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact c1
      · refine (c2.frame fun c hc₁ hc₂ => ?_).mono (by rw [hA']; omega)
        rw [hread c (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · refine ⟨?_, ?_⟩
      · rw [hread _ (by omega), Function.update_of_ne (by omega), Function.update_self]
      · rw [getElem_symGens m hlt, hA']
        refine ⟨le_refl _, ?_, fun x => ?_⟩
        · rw [hread _ (by omega), Function.update_self]
        · rw [swap_apply_val]
          exact hdone x x.2

/-- **The transpositions `symGens m` on the word RAM.** With the degree `m` in `n` and
`f + alloc m` fitting a word, the program writes the list `symGens m` (`PermListAt`, the
transposition `swap i j` at index `i m + j`, as `Algorithm.CanonTransporter.symGens` orders them)
at the frontier `f`, leaves `f` in `res` and advances the frontier to `f + alloc m`, within
`time m` instructions. Memory below `f` and the register `n` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {m f : ℕ} (hf : x.regs frontier = f) (hn : x.regs n = m)
    (hfit : Fits w (f + alloc m)) :
    ∃ y, ExecWithin w program x y (time m) ∧ y.regs res = f ∧
      PermListAt w y.mem f (symGens m) (y.regs frontier) ∧
      y.regs frontier = f + alloc m ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs n = m := by
  have hal : alloc m = 1 + m * m + m * m * (m + 1) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (m * m) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + m * m) := hfit.of_le (by omega)
  have f4 : Fits w (m + 1) := by
    refine hfit.of_le ?_
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · have : m ≤ m * m := Nat.le_mul_of_pos_left m h0
      omega
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs k = 0 := by subst hy₁; wram_simp
  have hG₁ : GInv w m f x.mem (y₁.regs k) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp [hn], by wram_simp [hf], by wram_simp, by wram_simp [hn],
      by wram_simp [hn], by wram_simp [hf]; unfold addr; omega, by wram_simp [hf, hn],
      fun c hc => by wram_simp, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, ⟨y₂n, y₂res, -, -, -, y₂P, y₂mf, y₂mem, y₂cells⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := nn2) (body := genBody) (N := m * m)
      (T := 11 * m + 12) (GInv w m f x.mem) (fun z hz => hz.2.2.2.1) (gen_step hfit)
      (by omega) hG₁
  rw [hy₁k, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  wram_exec [y₂P]
  have hlen := length_symGens m
  refine ⟨?_, by wram_simp [y₂res], ⟨?_, ?_, fun k' hk' => ?_⟩, ?_, fun c hc => ?_,
    by wram_simp [y₂n]⟩
  · unfold time
    have : m * m * (11 * m + 12 + 2) ≤ m * m * (11 * m + 20) := Nat.mul_le_mul_left _ (by omega)
    omega
  · wram_simp; rw [hlen]; unfold addr; omega
  · wram_simp; rw [hlen]; exact y₂mf
  · wram_simp
    obtain ⟨c1, c2⟩ := y₂cells k' (by rw [← hlen]; exact hk') hk'
    rw [c1]
    exact c2
  · wram_simp; unfold addr; rw [hal]; ring
  · wram_simp; exact y₂mem c hc

/-- **The transpositions on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 16 → Fin r') (hg : g.Injective) (x : Data r') {m f : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g n) = m) (hfit : Fits w (f + alloc m)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (symGens m) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc m ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g n) = m ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end SymGensW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Encoded objects in memory: inversion -/

namespace CanonEncF

open Algorithm Equiv

variable {w : ℕ} {m : ℕ → ℕ} {N : ℕ}

theorem hfObjAt_coset_iff {p F : ℕ} {ρ : Perm (Fin N)} {S : List (Perm (Fin N))} :
    HFObjAt w m p (.coset ρ S) F ↔
      p + 2 < F ∧ m p = 1 ∧ PermAt w m (m (p + 1)) ρ F ∧ PermListAt w m (m (p + 2)) S F := by
  constructor
  · intro h
    cases h with
    | coset _ _ hp htag hρ hS => exact ⟨hp, htag, hρ, hS⟩
  · rintro ⟨hp, htag, hρ, hS⟩
    exact .coset ρ S hp htag hρ hS

theorem hfObjAt_tuple_iff {p F : ℕ} {l : List (HFObj N)} :
    HFObjAt w m p (.tuple l) F ↔
      p + 1 + l.length < F ∧ m p = 2 ∧ m (p + 1) = l.length ∧
        ∀ (i : ℕ) (hi : i < l.length), HFObjAt w m (m (p + 2 + i)) l[i] F := by
  constructor
  · intro h
    cases h with
    | tuple _ hp htag hlen hl => exact ⟨hp, htag, hlen, hl⟩
  · rintro ⟨hp, htag, hlen, hl⟩
    exact .tuple l hp htag hlen hl

theorem hfObjAt_set_iff {p F : ℕ} {l : List (HFObj N)} :
    HFObjAt w m p (.set l) F ↔
      p + 1 + l.length < F ∧ m p = 3 ∧ m (p + 1) = l.length ∧
        ∀ (i : ℕ) (hi : i < l.length), HFObjAt w m (m (p + 2 + i)) l[i] F := by
  constructor
  · intro h
    cases h with
    | set _ hp htag hlen hl => exact ⟨hp, htag, hlen, hl⟩
  · rintro ⟨hp, htag, hlen, hl⟩
    exact .set l hp htag hlen hl

/-- A coset node in memory. -/
theorem hfObjAt_cosetNode_iff {p F : ℕ} {a : Coset N} :
    HFObjAt w m p (cosetNode a) F ↔
      p + 2 < F ∧ m p = 1 ∧ PermAt w m (m (p + 1)) a.1 F ∧ PermListAt w m (m (p + 2)) a.2 F :=
  hfObjAt_coset_iff

/-- A cell in memory: the tag `3`, the number of cosets, and pointers to coset nodes. -/
theorem hfObjAt_cellNode_iff {q F : ℕ} {cs : List (Coset N)} :
    HFObjAt w m q (cellNode cs) F ↔
      q + 1 + cs.length < F ∧ m q = 3 ∧ m (q + 1) = cs.length ∧
        ∀ (j : ℕ) (hj : j < cs.length), HFObjAt w m (m (q + 2 + j)) (cosetNode cs[j]) F := by
  rw [cellNode, hfObjAt_set_iff]
  simp only [List.length_map, List.getElem_map]

/-- **An object of the encoding shape in memory**: the tag `2`, the length `|cells| + 1`, pointers
to the cells and, last, to the final coset node. -/
theorem hfObjAt_encNode_iff {p F : ℕ} {cells : List (List (Coset N))} {ρ : Perm (Fin N)}
    {S : List (Perm (Fin N))} :
    HFObjAt w m p (encNode cells ρ S) F ↔
      p + 2 + cells.length < F ∧ m p = 2 ∧ m (p + 1) = cells.length + 1 ∧
        (∀ (i : ℕ) (hi : i < cells.length), HFObjAt w m (m (p + 2 + i)) (cellNode cells[i]) F) ∧
        HFObjAt w m (m (p + 2 + cells.length)) (.coset ρ S) F := by
  rw [encNode, hfObjAt_tuple_iff]
  have hlen : (cells.map cellNode ++ [HFObj.coset ρ S]).length = cells.length + 1 := by simp
  constructor
  · rintro ⟨hp, htag, hlen', hl⟩
    refine ⟨by omega, htag, by rw [hlen', hlen], fun i hi => ?_, ?_⟩
    · have := hl i (by omega)
      simpa [List.getElem_append, hi] using this
    · have := hl cells.length (by omega)
      simpa [List.getElem_append] using this
  · rintro ⟨hp, htag, hlen', hl, hlast⟩
    refine ⟨by omega, htag, by rw [hlen', hlen], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < cells.length + 1 by omega) with hi' | rfl
    · simpa [List.getElem_append, hi'] using hl i hi'
    · simpa [List.getElem_append] using hlast

end CanonEncF

/-! ### The comparison routines: shared register file -/

namespace ObjEqW

open Algorithm Algorithm.CanonTransporter CanonEncF

variable {O : MembershipOracle} {C : MembershipCode O}

/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (64 + C.r) := ⟨0, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (64 + C.r) := ⟨1, by omega⟩
/-- The frontier (restored by every routine of this file). -/
abbrev frontier : Fin (64 + C.r) := ⟨2, by omega⟩
/-- Constant one. -/
abbrev one : Fin (64 + C.r) := ⟨3, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (64 + C.r) := ⟨4, by omega⟩
/-- `ObjEqEncW`: the address of the first object. -/
abbrev oa : Fin (64 + C.r) := ⟨5, by omega⟩
/-- `ObjEqEncW`: the address of the second object. -/
abbrev ob : Fin (64 + C.r) := ⟨6, by omega⟩
/-- `ObjEqEncW`: the result flag. -/
abbrev ofl : Fin (64 + C.r) := ⟨7, by omega⟩
/-- `ObjEqEncW`: the number of cells of the first object. -/
abbrev on1 : Fin (64 + C.r) := ⟨8, by omega⟩
/-- `ObjEqEncW`: the number of cells of the second object. -/
abbrev on2 : Fin (64 + C.r) := ⟨9, by omega⟩
/-- `ObjEqEncW`: the cell index. -/
abbrev oi : Fin (64 + C.r) := ⟨10, by omega⟩
/-- `ObjEqEncW`: scratch. -/
abbrev ot : Fin (64 + C.r) := ⟨11, by omega⟩
/-- `SubsetW`: the address of the first cell. -/
abbrev qa : Fin (64 + C.r) := ⟨12, by omega⟩
/-- `SubsetW`: the address of the second cell. -/
abbrev qb : Fin (64 + C.r) := ⟨13, by omega⟩
/-- `SubsetW`: the result flag. -/
abbrev sfl : Fin (64 + C.r) := ⟨14, by omega⟩
/-- `SubsetW`: the index in the first cell. -/
abbrev si : Fin (64 + C.r) := ⟨15, by omega⟩
/-- `SubsetW`: the index in the second cell. -/
abbrev sj : Fin (64 + C.r) := ⟨16, by omega⟩
/-- `SubsetW`: the size of the first cell. -/
abbrev sna : Fin (64 + C.r) := ⟨17, by omega⟩
/-- `SubsetW`: the size of the second cell. -/
abbrev snb : Fin (64 + C.r) := ⟨18, by omega⟩
/-- `SubsetW`: `1` once a match is found. -/
abbrev sfound : Fin (64 + C.r) := ⟨19, by omega⟩
/-- `SubsetW`: scratch. -/
abbrev st : Fin (64 + C.r) := ⟨20, by omega⟩
/-- `CosetEqW`: the address of the first coset node. -/
abbrev ca : Fin (64 + C.r) := ⟨21, by omega⟩
/-- `CosetEqW`: the address of the second coset node. -/
abbrev cb : Fin (64 + C.r) := ⟨22, by omega⟩
/-- `CosetEqW`: the result flag. -/
abbrev cfl : Fin (64 + C.r) := ⟨23, by omega⟩
/-- `CosetEqW`: the address of `ρ`. -/
abbrev rA : Fin (64 + C.r) := ⟨24, by omega⟩
/-- `CosetEqW`: the address of `S`. -/
abbrev sA : Fin (64 + C.r) := ⟨25, by omega⟩
/-- `CosetEqW`: the address of `ρ'`. -/
abbrev rB : Fin (64 + C.r) := ⟨26, by omega⟩
/-- `CosetEqW`: the address of `S'`. -/
abbrev sB : Fin (64 + C.r) := ⟨27, by omega⟩
/-- `CosetEqW`: the address of `ρ⁻¹`. -/
abbrev inv : Fin (64 + C.r) := ⟨28, by omega⟩
/-- `CosetEqW`: the address of `ρ⁻¹ ρ'`. -/
abbrev prod : Fin (64 + C.r) := ⟨29, by omega⟩
/-- `CosetEqW`: scratch. -/
abbrev ct : Fin (64 + C.r) := ⟨30, by omega⟩
/-- `CosetEqW`: the saved frontier. -/
abbrev cF0 : Fin (64 + C.r) := ⟨31, by omega⟩
/-- `allMem`: the address of the tested list. -/
abbrev mL : Fin (64 + C.r) := ⟨32, by omega⟩
/-- `allMem`: the address of the generators. -/
abbrev mS : Fin (64 + C.r) := ⟨33, by omega⟩
/-- `allMem`: the result flag. -/
abbrev mfl : Fin (64 + C.r) := ⟨34, by omega⟩
/-- `allMem`: the loop index. -/
abbrev mk : Fin (64 + C.r) := ⟨35, by omega⟩
/-- `allMem`: the length of the tested list. -/
abbrev mlen : Fin (64 + C.r) := ⟨36, by omega⟩
/-- `allMem`: scratch. -/
abbrev mt : Fin (64 + C.r) := ⟨37, by omega⟩

/-- The bank of the 12-register permutation routines: register `j` is register `48 + j`. -/
def fb (C : MembershipCode O) (j : Fin 12) : Fin (64 + C.r) := ⟨48 + j.val, by have := j.2; omega⟩

/-- The bank of the membership code: register `j` is register `64 + j`. -/
def mb (C : MembershipCode O) (j : Fin C.r) : Fin (64 + C.r) := ⟨64 + j.val, by have := j.2; omega⟩

theorem fb_injective (C : MembershipCode O) : (fb C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [fb] at this
  exact Fin.ext (by omega)

theorem fb_ne (C : MembershipCode O) (j : Fin 12) (i : Fin (64 + C.r))
    (hi : i.val < 48 ∨ 60 ≤ i.val) : fb C j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fb] at h₁
  omega

theorem mb_injective (C : MembershipCode O) : (mb C).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [mb] at this
  exact Fin.ext (by omega)

theorem mb_ne (C : MembershipCode O) (j : Fin C.r) (i : Fin (64 + C.r)) (hi : i.val < 64) :
    mb C j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [mb] at this
  omega

/-- `PermInv` in the fixed bank. -/
def invCode (C : MembershipCode O) : Code .standard (64 + C.r) := PermInv.program.rename (fb C)
/-- `PermMul` in the fixed bank. -/
def mulCode (C : MembershipCode O) : Code .standard (64 + C.r) := PermMul.program.rename (fb C)
/-- The membership code in its bank. -/
def memCode (C : MembershipCode O) : Code .standard (64 + C.r) := C.code.rename (mb C)

/-- Bank register `PermInv.pa`. -/
abbrev iPa : Fin (64 + C.r) := fb C PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr : Fin (64 + C.r) := fb C PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes : Fin (64 + C.r) := fb C PermInv.res
/-- Bank register `PermMul.pa`. -/
abbrev uPa : Fin (64 + C.r) := fb C PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev uPb : Fin (64 + C.r) := fb C PermMul.pb
/-- Bank register `PermMul.frontier`. -/
abbrev uFr : Fin (64 + C.r) := fb C PermMul.frontier
/-- Bank register `PermMul.res`. -/
abbrev uRes : Fin (64 + C.r) := fb C PermMul.res
/-- Bank register `C.pS`. -/
abbrev kS : Fin (64 + C.r) := mb C C.pS
/-- Bank register `C.pg`. -/
abbrev kG : Fin (64 + C.r) := mb C C.pg
/-- Bank register `C.beta`. -/
abbrev kBeta : Fin (64 + C.r) := mb C C.beta
/-- Bank register `C.half`. -/
abbrev kHalf : Fin (64 + C.r) := mb C C.half
/-- Bank register `C.frontier`. -/
abbrev kFr : Fin (64 + C.r) := mb C C.frontier
/-- Bank register `C.flag`. -/
abbrev kFlag : Fin (64 + C.r) := mb C C.flag
/-- Bank register `C.res`. -/
abbrev kRes : Fin (64 + C.r) := mb C C.res

/-- The membership roles are distinct registers. -/
theorem kroles (C : MembershipCode O) :
    (kS (C := C)) ≠ kG ∧ (kS (C := C)) ≠ kBeta ∧ (kS (C := C)) ≠ kHalf ∧ (kS (C := C)) ≠ kFr ∧
      (kG (C := C)) ≠ kBeta ∧ (kG (C := C)) ≠ kHalf ∧ (kG (C := C)) ≠ kFr ∧
      (kBeta (C := C)) ≠ kHalf ∧ (kBeta (C := C)) ≠ kFr ∧ (kHalf (C := C)) ≠ kFr := by
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -⟩ := hnd
  have inj := mb_injective C
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- The membership flag after a call. -/
theorem memFlag_eq {N : ℕ} {S : List (Equiv.Perm (Fin N))} {g : Equiv.Perm (Fin N)} {fl : ℕ}
    {mem : ℕ → ℕ} {p q : ℕ}
    (h : match O.run S g with
      | none => fl = 0
      | some P => fl = 1 ∧ SLPAt mem p P q) :
    fl = ((O.run S g).isSome).toNat := by
  cases hr : O.run S g with
  | none => rw [hr] at h; exact h
  | some P => rw [hr] at h; exact h.1

/-! #### `L.all (· ∈ ⟨S⟩)` by membership calls -/

/-- One entry: clear `mfl` unless the entry lies in the group generated by the list at `mS`. -/
def memBody (C : MembershipCode O) : Code .standard (64 + C.r) := ram[
  mt ← mL + one; mt ← mt + mk; mt ← *mt;
  kS ← mS; kG ← mt; kBeta ← beta; kHalf ← half; kFr ← frontier; ⟪memCode C⟫;
  mt ← kFlag; if mt = zero then [ mfl ← zero ] else [ mt ← mt ]; mk ← mk + one ]

/-- All entries. -/
def memLoop (C : MembershipCode O) : Code .standard (64 + C.r) := .loop (.lt mk mlen) (memBody C)

/-- **`L.all (fun g => (O.run S g).isSome)`** for the lists at `mL` and `mS`: one membership call
per entry, with the oracle's scratch above the frontier (not advanced). -/
def allMem (C : MembershipCode O) : Code .standard (64 + C.r) :=
  ram[ mfl ← one; mk ← #0; mlen ← *mL; ⟪memLoop C⟫ ]

/-- The instruction bound of `allMem` for `a` tested entries and `b` generators of degree `N`. -/
def allMemTime (C : MembershipCode O) (N a b : ℕ) : ℕ :=
  a * (citedPolyBound C.c (N + b) + 16) + 5

/-- The invariant of `allMem` after `r` entries, from the state `y₀` at its start. -/
def MInv (C : MembershipCode O) {N : ℕ} (y₀ : Data (64 + C.r)) (L S : List (Equiv.Perm (Fin N)))
    (F : ℕ) (r : ℕ) (y : Data (64 + C.r)) : Prop :=
  y.regs mfl = ((L.take r).all fun g => (O.run S g).isSome).toNat ∧ y.regs mlen = L.length ∧
    (∀ a < F, y.mem a = y₀.mem a) ∧
    ∀ i : Fin (64 + C.r), i.val < 48 → i ≠ mfl → i ≠ mk → i ≠ mlen → i ≠ mt →
      y.regs i = y₀.regs i

theorem memBody_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {y₀ : Data (64 + C.r)}
    {N F : ℕ} {L S : List (Equiv.Perm (Fin N))}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hF : y₀.regs frontier = F) (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hL : PermListAt w y₀.mem (y₀.regs mL) L F) (hS : PermListAt w y₀.mem (y₀.regs mS) S F)
    (hfit : Fits w (F + citedPolyBound C.c (N + S.length))) (y : Data (64 + C.r))
    (hy : MInv C y₀ L S F (y.regs mk) y) (hlt : y.regs mk < L.length) :
    ∃ z, ExecWithin w (memBody C) y z (citedPolyBound C.c (N + S.length) + 14) ∧
      MInv C y₀ L S F (y.regs mk + 1) z ∧ z.regs mk = y.regs mk + 1 := by
  obtain ⟨r, hr⟩ : ∃ r, y.regs mk = r := ⟨_, rfl⟩
  rw [hr] at hy hlt ⊢
  obtain ⟨yfl, ylen, ymem, ykeep⟩ := hy
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := kroles C
  have hLf := hL.1
  have hSf := hS.1
  have yL : y.regs mL = y₀.regs mL := ykeep mL (by simp) (by simp) (by simp) (by simp) (by simp)
  have yS : y.regs mS = y₀.regs mS := ykeep mS (by simp) (by simp) (by simp) (by simp) (by simp)
  have yone : y.regs one = 1 :=
    (ykeep one (by simp) (by simp) (by simp) (by simp) (by simp)).trans hone
  have yzero : y.regs zero = 0 :=
    (ykeep zero (by simp) (by simp) (by simp) (by simp) (by simp)).trans hzero
  have ybeta : y.regs beta = radix w :=
    (ykeep beta (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
  have yhalf : y.regs half = w / 2 :=
    (ykeep half (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
  have yF : y.regs frontier = F :=
    (ykeep frontier (by simp) (by simp) (by simp) (by simp) (by simp)).trans hF
  have hpr : y.mem (y₀.regs mL + 1 + r) = y₀.mem (y₀.regs mL + 1 + r) := ymem _ (by omega)
  have f1 : Fits w (y₀.regs mL + 1) := hfit.of_le (by omega)
  have f2 : Fits w (y₀.regs mL + 1 + r) := hfit.of_le (by omega)
  have f3 : Fits w (r + 1) := hfit.of_le (by omega)
  have hSy : PermListAt w y.mem (y₀.regs mS) S F := hS.mono_mem ymem
  have hLr : PermAt w y.mem (y₀.mem (y₀.regs mL + 1 + r)) L[r] F := (hL.2.2 r hlt).mono_mem ymem
  unfold memBody
  wram_exec [yL, yone, hr, hpr, yS, ybeta, yhalf, yF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (C.exec (y₁.comap (mb C)) (N := N) (f := F) (S := S) (g := L[r]) hw
      (by show y₁.regs kBeta = radix w; subst hy₁; wram_simp)
      (by show y₁.regs kHalf = w / 2; subst hy₁; wram_simp)
      (by show y₁.regs kFr = F; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs kS) S F; rw [em₁]; subst hy₁; wram_simp; exact hSy)
      (by show PermAt w y₁.mem (y₁.regs kG) L[r] F; rw [em₁]; subst hy₁; wram_simp; exact hLr)
      (by rw [PruneW.permListsSize_singleton]; exact hfit))
    renamed (mb_injective C) with z₁ ⟨⟨hout₁, -, -, hmem₁, -⟩, hframe₁⟩
  have hfl : z₁.regs kFlag = ((O.run S L[r]).isSome).toNat := memFlag_eq hout₁
  have k₁ : ∀ i : Fin (64 + C.r), i.val < 64 → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i fun j => mb_ne C j i hi
  have z₁mk : z₁.regs mk = r := by rw [k₁ mk (by simp)]; subst hy₁; wram_simp [hr]
  have z₁zero : z₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hy₁; wram_simp [yzero]
  have z₁one : z₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hy₁; wram_simp [yone]
  have z₁fl : z₁.regs mfl = ((L.take r).all fun g => (O.run S g).isSome).toNat := by
    rw [k₁ mfl (by simp)]; subst hy₁; wram_simp [yfl]
  have zkeep : ∀ i : Fin (64 + C.r), i.val < 48 → i ≠ mfl → i ≠ mk → i ≠ mlen → i ≠ mt →
      z₁.regs i = y₀.regs i := by
    intro i hi h₁ h₂ h₃ h₄
    rw [k₁ i (by omega)]; subst hy₁; wram_simp; exact ykeep i hi h₁ h₂ h₃ h₄
  have zlen : z₁.regs mlen = L.length := by rw [k₁ mlen (by simp)]; subst hy₁; wram_simp [ylen]
  have zmem : ∀ a < F, z₁.mem a = y₀.mem a := fun a ha => by rw [hmem₁ a ha, em₁, ymem a ha]
  have hsucc := all_take_succ (fun g => (O.run S g).isSome) L hlt
  have hps : permListsSize [S] = N + S.length := PruneW.permListsSize_singleton S
  clear hframe₁ hmem₁ hout₁
  wram_exec [hfl, z₁zero, z₁mk, z₁one]
  · have hq : (O.run S L[r]).isSome = false := by
      cases hq : (O.run S L[r]).isSome
      · rfl
      · rw [hq] at hc; simp at hc
    refine ⟨by rw [hps]; omega, ⟨by wram_simp; rw [hsucc, hq]; simp, by wram_simp [zlen],
      fun a ha => by wram_simp; exact zmem a ha,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep i hi h₁ h₂ h₃ h₄⟩, by wram_simp⟩
  · have hq : (O.run S L[r]).isSome = true := by
      cases hq : (O.run S L[r]).isSome
      · rw [hq] at hc; simp at hc
      · rfl
    refine ⟨by rw [hps]; omega, ⟨by wram_simp; rw [z₁fl, hsucc, hq]; simp, by wram_simp [zlen],
      fun a ha => by wram_simp; exact zmem a ha,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep i hi h₁ h₂ h₃ h₄⟩, by wram_simp⟩

/-- **`L.all (· ∈ ⟨S⟩)` by membership calls.** With the lists `L` at `mL` and `S` at `mS`
(`PermListAt`, degree `N`) below the frontier `F`, `radix w` in `beta`, `w / 2` in `half`, the
constants in `one` and `zero`, and `F + (C.c (N + |S| + 1))^C.c` fitting a word, `allMem` sets
`mfl` to `(L.all fun g => (O.run S g).isSome).toNat` within `allMemTime C N |L| |S|`
instructions. Memory below `F` and the own registers other than `mfl`, `mk`, `mlen`, `mt` are
unchanged. -/
theorem allMem_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + C.r))
    {N F : ℕ} {L S : List (Equiv.Perm (Fin N))}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hL : PermListAt w y.mem (y.regs mL) L F) (hS : PermListAt w y.mem (y.regs mS) S F)
    (hfit : Fits w (F + citedPolyBound C.c (N + S.length))) :
    ∃ z, ExecWithin w (allMem C) y z (allMemTime C N L.length S.length) ∧
      z.regs mfl = (L.all fun g => (O.run S g).isSome).toNat ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ i : Fin (64 + C.r), i.val < 48 → i ≠ mfl → i ≠ mk → i ≠ mlen → i ≠ mt →
        z.regs i = y.regs i := by
  have hLf := hL.1
  have hLlen := hL.2.1
  unfold allMem
  wram_exec [hone, hLlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁k : y₁.regs mk = 0 := by subst hy₁; wram_simp
  have hI₁ : MInv C y L S F (y₁.regs mk) y₁ := by
    rw [hy₁k]
    subst hy₁
    refine ⟨by wram_simp; simp, by wram_simp, fun a _ => by wram_simp,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp⟩
  obtain ⟨y₂, hy₂, ⟨yfl, -, ymem, ykeep⟩, -⟩ := ExecWithin.loop_count (index := mk)
    (limit := mlen) (body := memBody C) (MInv C y L S F) (fun z hz => hz.2.1)
    (memBody_step C hw hbeta hhalf hF hone hzero hL hS hfit) (by omega) hI₁
  rw [hy₁k, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  rw [List.take_length] at yfl
  have e : L.length * (citedPolyBound C.c (N + S.length) + 14 + 2) =
      L.length * (citedPolyBound C.c (N + S.length) + 16) := by ring
  refine ⟨by unfold allMemTime; omega, yfl, ymem, ykeep⟩

/-- `allMemTime` is monotone. -/
theorem allMemTime_mono (C : MembershipCode O) (N : ℕ) {a b s : ℕ} (ha : a ≤ s) (hb : b ≤ s) :
    allMemTime C N a b ≤ allMemTime C N s s := by
  unfold allMemTime
  have := membership_citedPolyBound_le C.c (show N + b ≤ N + s by omega)
  have := Nat.mul_le_mul ha (show citedPolyBound C.c (N + b) + 16 ≤
    citedPolyBound C.c (N + s) + 16 by omega)
  omega

/-! #### Equality of two labeling cosets: `cosetEqTest` -/

/-- **`cosetEqTest`** on the coset nodes at `ca` and `cb`: `ρ⁻¹ ρ'` (`PermInv`, `PermMul`), one
membership call for `ρ⁻¹ ρ' ∈ ⟨S⟩`, then `S ⊆ ⟨S'⟩` and `S' ⊆ ⟨S⟩` (`allMem`); the flags are
multiplied. All scratch lies above the frontier, which is restored. -/
def cosetEq (C : MembershipCode O) : Code .standard (64 + C.r) := ram[
  ct ← ca + one; rA ← *ct; ct ← ct + one; sA ← *ct;
  ct ← cb + one; rB ← *ct; ct ← ct + one; sB ← *ct;
  cF0 ← frontier;
  iPa ← rA; iFr ← frontier; ⟪invCode C⟫; inv ← iRes; frontier ← iFr;
  uPa ← inv; uPb ← rB; uFr ← frontier; ⟪mulCode C⟫; prod ← uRes; frontier ← uFr;
  kS ← sA; kG ← prod; kBeta ← beta; kHalf ← half; kFr ← frontier; ⟪memCode C⟫;
  cfl ← kFlag;
  mL ← sA; mS ← sB; ⟪allMem C⟫; cfl ← cfl * mfl;
  mL ← sB; mS ← sA; ⟪allMem C⟫; cfl ← cfl * mfl;
  frontier ← cF0 ]

/-- The instruction bound of `cosetEq`, for degree `N` and at most `s` generators on each side. -/
def cosetEqTime (C : MembershipCode O) (N s : ℕ) : ℕ :=
  16 * N + (2 * s + 1) * (citedPolyBound C.c (N + s) + 16) + 80

theorem toNat_mul_toNat (a b : Bool) : a.toNat * b.toNat = (a && b).toNat := by
  cases a <;> cases b <;> rfl

theorem toNat_le_one (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide

set_option maxHeartbeats 1000000 in
/-- **Equality of labeling cosets on the word RAM** (refines `cosetEqTest`). With coset nodes
`ρ⟨S⟩` at `ca` and `ρ'⟨S'⟩` at `cb` (`HFObjAt`, degree `N`) below the frontier `F`, at most `s`
generators on each side, `radix w` in `beta`, `w / 2` in `half`, the constants in `one`, `zero`,
and `F + 2 (N + 1) + (C.c (N + s + 1))^C.c` fitting a word, `cosetEq` sets `cfl` to
`(cosetEqTest O ρ S ρ' S').toNat` within `cosetEqTime C N s` instructions (`ρ⁻¹ ρ'` by `PermInv`
and `PermMul`, then `1 + |S| + |S'|` calls of the membership code, all scratch above `F`). Memory
below `F` and the registers below `23` (in particular the frontier) are unchanged. -/
theorem cosetEq_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + C.r))
    {N F s : ℕ} {ρ ρ' : Equiv.Perm (Fin N)} {S S' : List (Equiv.Perm (Fin N))}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (ha : HFObjAt w y.mem (y.regs ca) (.coset ρ S) F)
    (hb : HFObjAt w y.mem (y.regs cb) (.coset ρ' S') F)
    (hS : S.length ≤ s) (hS' : S'.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s))) :
    ∃ z, ExecWithin w (cosetEq C) y z (cosetEqTime C N s) ∧
      z.regs cfl = (cosetEqTest O ρ S ρ' S').toNat ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ i : Fin (64 + C.r), i.val < 23 → z.regs i = y.regs i := by
  obtain ⟨hA2, -, hρ, hSl⟩ := hfObjAt_coset_iff.1 ha
  obtain ⟨hB2, -, hρ', hSl'⟩ := hfObjAt_coset_iff.1 hb
  obtain ⟨A, hA⟩ : ∃ A, y.regs ca = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, y.regs cb = B := ⟨_, rfl⟩
  rw [hA] at hA2 hρ hSl
  rw [hB] at hB2 hρ' hSl'
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := kroles C
  have hTs := membership_citedPolyBound_le C.c (show N + S.length ≤ N + s by omega)
  have hTs' := membership_citedPolyBound_le C.c (show N + S'.length ≤ N + s by omega)
  have hPA : PermInv.alloc N = N + 1 := rfl
  have hMA : PermMul.alloc N = N + 1 := rfl
  have hPT : PermInv.time N = 7 * N + 10 := rfl
  have hMT : PermMul.time N = 9 * N + 11 := rfl
  have f1 : Fits w (A + 1) := hfit.of_le (by omega)
  have f2 : Fits w (A + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (B + 1) := hfit.of_le (by omega)
  have f4 : Fits w (B + 1 + 1) := hfit.of_le (by omega)
  unfold cosetEq
  wram_exec [hA, hB, hone, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ i : Fin (64 + C.r), i.val < 24 → x₁.regs i = y.regs i := by
    intro i hi
    have n₁ : i ≠ iPa := (fb_ne C _ i (Or.inl (by omega))).symm
    have n₂ : i ≠ iFr := (fb_ne C _ i (Or.inl (by omega))).symm
    have n₃ : i ≠ ct := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : i ≠ rA := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : i ≠ sA := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : i ≠ rB := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : i ≠ sB := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : i ≠ cF0 := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁
    wram_simp
  wram_call (PermInv.exec (x₁.comap (fb C)) (N := N) (σ := ρ) (f := F)
      (by show x₁.regs iFr = F; subst hx₁; wram_simp [hF])
      (by show PermAt w x₁.mem (x₁.regs iPa) ρ F; rw [em₁]; subst hx₁; wram_simp; exact hρ)
      (hfit.of_le (by rw [hPA]; omega)))
    renamed (fb_injective C) with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin (64 + C.r), i.val < 48 → z₁.regs i = x₁.regs i :=
    fun i hi => hframe₁ i fun j => fb_ne C j i (Or.inl hi)
  have hres₁' : z₁.regs iRes = F := hres₁
  have hP₁r : PermAt w z₁.mem F ρ⁻¹ (z₁.regs iFr) := hP₁
  have hfr₁' : z₁.regs iFr ≤ F + (N + 1) := by rw [← hPA]; exact hfr₁
  have hfr₁e : z₁.regs iFr = F + (N + 1) := by have := hP₁r.1; omega
  have hP₁' : PermAt w z₁.mem F ρ⁻¹ (F + (N + 1)) := by rw [← hfr₁e]; exact hP₁r
  have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have z₁rB : z₁.regs rB = y.mem (B + 1) := by rw [k₁ rB (by simp)]; subst hx₁; wram_simp
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁ hP₁r
  wram_exec [hres₁', hfr₁e, z₁rB]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = z₁.mem := by subst hx₂; rfl
  have hρ'₂ : PermAt w x₂.mem (y.mem (B + 1)) ρ' (F + (N + 1)) := by
    rw [em₂]; exact (hρ'.mono_mem m₁).mono (by omega)
  wram_call (PermMul.exec (x₂.comap (fb C)) (N := N) (σ := ρ⁻¹) (τ := ρ') (f := F + (N + 1))
      (by show x₂.regs uFr = F + (N + 1); subst hx₂; wram_simp)
      (by show PermAt w x₂.mem (x₂.regs uPa) ρ⁻¹ (F + (N + 1)); rw [em₂]; subst hx₂; wram_simp
          exact hP₁')
      (by show PermAt w x₂.mem (x₂.regs uPb) ρ' (F + (N + 1)); subst hx₂; wram_simp; exact hρ'₂)
      (hfit.of_le (by rw [hMA]; omega)))
    renamed (fb_injective C) with z₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
  have k₂ : ∀ i : Fin (64 + C.r), i.val < 48 → z₂.regs i = x₂.regs i :=
    fun i hi => hframe₂ i fun j => fb_ne C j i (Or.inl hi)
  obtain ⟨F₂, hF₂def⟩ : ∃ F₂, F + (N + 1) + (N + 1) = F₂ := ⟨_, rfl⟩
  have hres₂' : z₂.regs uRes = F + (N + 1) := hres₂
  have hP₂r : PermAt w z₂.mem (F + (N + 1)) (ρ⁻¹ * ρ') (z₂.regs uFr) := hP₂
  have hfr₂' : z₂.regs uFr ≤ F + (N + 1) + (N + 1) := by rw [← hMA]; exact hfr₂
  have hfr₂e : z₂.regs uFr = F₂ := by have := hP₂r.1; omega
  have hP₂' : PermAt w z₂.mem (F + (N + 1)) (ρ⁻¹ * ρ') F₂ := by rw [← hfr₂e]; exact hP₂r
  have m₂ : ∀ a < F, z₂.mem a = y.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, m₁ a ha]
  have hSl₂ : PermListAt w z₂.mem (y.mem (A + 2)) S F₂ := (hSl.mono_mem m₂).mono (by omega)
  have hSl'₂ : PermListAt w z₂.mem (y.mem (B + 2)) S' F₂ := (hSl'.mono_mem m₂).mono (by omega)
  have own₂ : ∀ i : Fin (64 + C.r), i.val < 24 → i ≠ frontier → z₂.regs i = y.regs i := by
    intro i hi hfr
    have n₁ : i ≠ uPa := (fb_ne C _ i (Or.inl (by omega))).symm
    have n₂ : i ≠ uPb := (fb_ne C _ i (Or.inl (by omega))).symm
    have n₃ : i ≠ uFr := (fb_ne C _ i (Or.inl (by omega))).symm
    have n₄ : i ≠ inv := Fin.ne_of_val_ne (by simp; omega)
    rw [k₂ i (by omega)]; subst hx₂; wram_simp; rw [k₁ i (by omega), g₁ i hi]
  have z₂sA : z₂.regs sA = y.mem (A + 2) := by
    rw [k₂ sA (by simp)]; subst hx₂; wram_simp; rw [k₁ sA (by simp)]; subst hx₁; wram_simp
  have z₂sB : z₂.regs sB = y.mem (B + 2) := by
    rw [k₂ sB (by simp)]; subst hx₂; wram_simp; rw [k₁ sB (by simp)]; subst hx₁; wram_simp
  have z₂F0 : z₂.regs cF0 = F := by
    rw [k₂ cF0 (by simp)]; subst hx₂; wram_simp; rw [k₁ cF0 (by simp)]; subst hx₁; wram_simp [hF]
  have z₂beta : z₂.regs beta = radix w := by
    rw [own₂ beta (by simp) (by simp), hbeta]
  have z₂half : z₂.regs half = w / 2 := by
    rw [own₂ half (by simp) (by simp), hhalf]
  clear hframe₂ hmem₂ hP₂ hfr₂ hres₂ hP₂r k₁ k₂
  wram_exec [hres₂', hfr₂e, z₂sA, z₂beta, z₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = z₂.mem := by subst hx₃; rfl
  wram_call (C.exec (x₃.comap (mb C)) (N := N) (f := F₂) (S := S) (g := ρ⁻¹ * ρ') hw
      (by show x₃.regs kBeta = radix w; subst hx₃; wram_simp)
      (by show x₃.regs kHalf = w / 2; subst hx₃; wram_simp)
      (by show x₃.regs kFr = F₂; subst hx₃; wram_simp)
      (by show PermListAt w x₃.mem (x₃.regs kS) S F₂; rw [em₃]; subst hx₃; wram_simp; exact hSl₂)
      (by show PermAt w x₃.mem (x₃.regs kG) (ρ⁻¹ * ρ') F₂; rw [em₃]; subst hx₃; wram_simp
          exact hP₂')
      (by rw [PruneW.permListsSize_singleton]; exact hfit.of_le (by omega)))
    renamed (mb_injective C) with z₃ ⟨⟨hout₃, -, -, hmem₃, -⟩, hframe₃⟩
  have hfl₃ : z₃.regs kFlag = ((O.run S (ρ⁻¹ * ρ')).isSome).toNat := memFlag_eq hout₃
  have k₃ : ∀ i : Fin (64 + C.r), i.val < 64 → z₃.regs i = x₃.regs i :=
    fun i hi => hframe₃ i fun j => mb_ne C j i hi
  have m₃ : ∀ a < F₂, z₃.mem a = z₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have own₃ : ∀ i : Fin (64 + C.r), i.val < 48 → i ≠ prod → i ≠ frontier →
      z₃.regs i = z₂.regs i := by
    intro i hi h₁ h₂
    have n₁ : i ≠ kS := (mb_ne C _ i (by omega)).symm
    have n₂ : i ≠ kG := (mb_ne C _ i (by omega)).symm
    have n₃ : i ≠ kBeta := (mb_ne C _ i (by omega)).symm
    have n₄ : i ≠ kHalf := (mb_ne C _ i (by omega)).symm
    have n₅ : i ≠ kFr := (mb_ne C _ i (by omega)).symm
    rw [k₃ i (by omega)]; subst hx₃; wram_simp
  have z₃fr : z₃.regs frontier = F₂ := by
    have n₁ : frontier ≠ kS := (mb_ne C _ _ (by simp)).symm
    have n₂ : frontier ≠ kG := (mb_ne C _ _ (by simp)).symm
    have n₃ : frontier ≠ kBeta := (mb_ne C _ _ (by simp)).symm
    have n₄ : frontier ≠ kHalf := (mb_ne C _ _ (by simp)).symm
    have n₅ : frontier ≠ kFr := (mb_ne C _ _ (by simp)).symm
    rw [k₃ frontier (by simp)]; subst hx₃; wram_simp [hfr₂e]
  clear hframe₃ hmem₃ hout₃ k₃
  have z₃sA : z₃.regs sA = y.mem (A + 2) := by rw [own₃ sA (by simp) (by simp) (by simp), z₂sA]
  have z₃sB : z₃.regs sB = y.mem (B + 2) := by rw [own₃ sB (by simp) (by simp) (by simp), z₂sB]
  have z₃F0 : z₃.regs cF0 = F := by rw [own₃ cF0 (by simp) (by simp) (by simp), z₂F0]
  have own₃' : ∀ i : Fin (64 + C.r), i.val < 23 → i ≠ frontier → z₃.regs i = y.regs i :=
    fun i hi hfr => by
      rw [own₃ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) hfr, own₂ i (by omega) hfr]
  wram_exec [hfl₃, z₃sA, z₃sB]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = z₃.mem := by subst hx₄; rfl
  have own₄ : ∀ i : Fin (64 + C.r), i.val < 23 → i ≠ frontier → x₄.regs i = y.regs i := by
    intro i hi hfr
    have n₁ : i ≠ cfl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ mL := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : i ≠ mS := Fin.ne_of_val_ne (by simp; omega)
    rw [← own₃' i hi hfr]; subst hx₄; wram_simp
  have x₄fr : x₄.regs frontier = F₂ := by subst hx₄; wram_simp [z₃fr]
  have x₄F0 : x₄.regs cF0 = F := by subst hx₄; wram_simp [z₃F0]
  wram_call (allMem_exec C hw x₄ (N := N) (F := F₂) (L := S) (S := S')
      (by rw [own₄ beta (by simp) (by simp), hbeta])
      (by rw [own₄ half (by simp) (by simp), hhalf])
      x₄fr
      (by rw [own₄ one (by simp) (by simp), hone])
      (by rw [own₄ zero (by simp) (by simp), hzero])
      (by rw [em₄]; subst hx₄; wram_simp; exact hSl₂.mono_mem m₃)
      (by rw [em₄]; subst hx₄; wram_simp; exact hSl'₂.mono_mem m₃)
      (hfit.of_le (by omega)))
    with z₄ ⟨hfl₄, hmem₄, hkeep₄⟩
  have keep₄ : ∀ i : Fin (64 + C.r), i.val < 34 → z₄.regs i = x₄.regs i := fun i hi =>
    hkeep₄ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have z₄cfl : z₄.regs cfl = ((O.run S (ρ⁻¹ * ρ')).isSome).toNat := by
    rw [keep₄ cfl (by simp)]; subst hx₄; wram_simp
  have fm₁ : Fits w (((O.run S (ρ⁻¹ * ρ')).isSome).toNat *
      (S.all fun g => (O.run S' g).isSome).toNat) := by
    rw [toNat_mul_toNat]; exact hfit.of_le (by have := toNat_le_one (((O.run S (ρ⁻¹ * ρ')).isSome
      && S.all fun g => (O.run S' g).isSome)); omega)
  have z₄sA : z₄.regs sA = y.mem (A + 2) := by
    rw [keep₄ sA (by simp)]; subst hx₄; wram_simp [z₃sA]
  have z₄sB : z₄.regs sB = y.mem (B + 2) := by
    rw [keep₄ sB (by simp)]; subst hx₄; wram_simp [z₃sB]
  wram_exec [z₄cfl, hfl₄, z₄sA, z₄sB]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = z₄.mem := by subst hx₅; rfl
  have m₄ : ∀ a < F₂, x₅.mem a = z₂.mem a := fun a ha => by
    rw [em₅, hmem₄ a ha, em₄, m₃ a ha]
  have own₅ : ∀ i : Fin (64 + C.r), i.val < 23 → i ≠ frontier → x₅.regs i = y.regs i := by
    intro i hi hfr
    have n₁ : i ≠ cfl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ mL := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : i ≠ mS := Fin.ne_of_val_ne (by simp; omega)
    rw [← own₄ i hi hfr, ← keep₄ i (by omega)]; subst hx₅; wram_simp
  have x₅fr : x₅.regs frontier = F₂ := by
    subst hx₅; wram_simp; rw [keep₄ frontier (by simp), x₄fr]
  have x₅F0 : x₅.regs cF0 = F := by
    subst hx₅; wram_simp; rw [keep₄ cF0 (by simp), x₄F0]
  have x₅cfl : x₅.regs cfl = ((O.run S (ρ⁻¹ * ρ')).isSome).toNat *
      (S.all fun g => (O.run S' g).isSome).toNat := by subst hx₅; wram_simp
  have hSl'₅ : PermListAt w x₅.mem (y.mem (B + 2)) S' F₂ := hSl'₂.mono_mem m₄
  have hSl₅ : PermListAt w x₅.mem (y.mem (A + 2)) S F₂ := hSl₂.mono_mem m₄
  have x₅mL : x₅.regs mL = y.mem (B + 2) := by subst hx₅; wram_simp
  have x₅mS : x₅.regs mS = y.mem (A + 2) := by subst hx₅; wram_simp
  wram_call (allMem_exec C hw x₅ (N := N) (F := F₂) (L := S') (S := S)
      (by rw [own₅ beta (by simp) (by simp), hbeta])
      (by rw [own₅ half (by simp) (by simp), hhalf])
      x₅fr
      (by rw [own₅ one (by simp) (by simp), hone])
      (by rw [own₅ zero (by simp) (by simp), hzero])
      (by rw [x₅mL]; exact hSl'₅)
      (by rw [x₅mS]; exact hSl₅)
      (hfit.of_le (by omega)))
    with z₅ ⟨hfl₅, hmem₅, hkeep₅⟩
  have keep₅ : ∀ i : Fin (64 + C.r), i.val < 34 → z₅.regs i = x₅.regs i := fun i hi =>
    hkeep₅ i (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have z₅cfl : z₅.regs cfl = ((O.run S (ρ⁻¹ * ρ')).isSome).toNat *
      (S.all fun g => (O.run S' g).isSome).toNat := by
    rw [keep₅ cfl (by simp), x₅cfl]
  have z₅F0 : z₅.regs cF0 = F := by rw [keep₅ cF0 (by simp), x₅F0]
  have fm₂ : Fits w (((O.run S (ρ⁻¹ * ρ')).isSome).toNat *
      (S.all fun g => (O.run S' g).isSome).toNat * (S'.all fun g => (O.run S g).isSome).toNat) := by
    rw [toNat_mul_toNat, toNat_mul_toNat]
    exact hfit.of_le (by have := toNat_le_one (((O.run S (ρ⁻¹ * ρ')).isSome &&
      S.all fun g => (O.run S' g).isSome) && S'.all fun g => (O.run S g).isSome); omega)
  wram_exec [z₅cfl, hfl₅, z₅F0]
  have hT := allMemTime_mono C N hS hS'
  have hT' := allMemTime_mono C N hS' hS
  refine ⟨?_, ?_, fun a ha => ?_, fun i hi => ?_⟩
  · unfold cosetEqTime
    have hTss : allMemTime C N s s = s * (citedPolyBound C.c (N + s) + 16) + 5 := rfl
    rw [PruneW.permListsSize_singleton]
    have e : (2 * s + 1) * (citedPolyBound C.c (N + s) + 16) =
        s * (citedPolyBound C.c (N + s) + 16) + s * (citedPolyBound C.c (N + s) + 16) +
          (citedPolyBound C.c (N + s) + 16) := by ring
    omega
  · wram_simp
    rw [toNat_mul_toNat, toNat_mul_toNat]
    rfl
  · wram_simp
    rw [hmem₅ a (by omega), em₅, hmem₄ a (by omega), em₄, m₃ a (by omega), m₂ a ha]
  · by_cases hfr : i = frontier
    · subst hfr; wram_simp; rw [hF]
    · have n₁ : i ≠ cfl := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [keep₅ i (by omega), own₅ i hi hfr]

/-- **Equality of labeling cosets on renamed registers.** -/
theorem cosetEq_exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (64 + C.r) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (y : Data r')
    {N F s : ℕ} {ρ ρ' : Equiv.Perm (Fin N)} {S S' : List (Equiv.Perm (Fin N))}
    (hbeta : y.regs (gr beta) = radix w) (hhalf : y.regs (gr half) = w / 2)
    (hF : y.regs (gr frontier) = F)
    (hone : y.regs (gr one) = 1) (hzero : y.regs (gr zero) = 0)
    (ha : HFObjAt w y.mem (y.regs (gr ca)) (.coset ρ S) F)
    (hb : HFObjAt w y.mem (y.regs (gr cb)) (.coset ρ' S') F)
    (hS : S.length ≤ s) (hS' : S'.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s))) :
    ∃ z, ExecWithin w ((cosetEq C).rename gr) y z (cosetEqTime C N s) ∧
      z.regs (gr cfl) = (cosetEqTest O ρ S ρ' S').toNat ∧ (∀ a < F, z.mem a = y.mem a) ∧
      (∀ i : Fin (64 + C.r), i.val < 23 → z.regs (gr i) = y.regs (gr i)) ∧
      ∀ q, (∀ k, gr k ≠ q) → z.regs q = y.regs q := by
  obtain ⟨z, hz, ⟨h₁, h₂, h₃⟩, hframe⟩ := ExecWithin.rename_post hgr
    (cosetEq_exec C hw (y.comap gr) hbeta hhalf hF hone hzero ha hb hS hS' hfit)
  exact ⟨z, hz, h₁, h₂, h₃, hframe⟩

end ObjEqW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace ObjEqW

open Algorithm Algorithm.CanonTransporter CanonEncF

variable {O : MembershipOracle} {C : MembershipCode O}

/-! #### Inclusion of cells: `subsetF` -/

/-- Coset `sj` of the second cell against the coset at `ca`: set `sfound` on a match. -/
def innerBody (C : MembershipCode O) : Code .standard (64 + C.r) := ram[
  st ← qb + one; st ← st + one; st ← st + sj; cb ← *st;
  ⟪cosetEq C⟫;
  if cfl = one then [ sfound ← one ] else [ st ← st ];
  sj ← sj + one ]

/-- All cosets of the second cell. -/
def innerLoop (C : MembershipCode O) : Code .standard (64 + C.r) :=
  .loop (.lt sj snb) (innerBody C)

/-- Coset `si` of the first cell: clear `sfl` unless it matches some coset of the second cell. -/
def outerBody (C : MembershipCode O) : Code .standard (64 + C.r) := ram[
  st ← qa + one; st ← st + one; st ← st + si; ca ← *st;
  sfound ← zero; sj ← zero; ⟪innerLoop C⟫;
  if sfound = zero then [ sfl ← zero ] else [ st ← st ];
  si ← si + one ]

/-- All cosets of the first cell. -/
def outerLoop (C : MembershipCode O) : Code .standard (64 + C.r) :=
  .loop (.lt si sna) (outerBody C)

/-- **`subsetF`** for the cells at `qa` and `qb`: every coset of the first equals some coset of the
second (`cosetEq`). -/
def subset (C : MembershipCode O) : Code .standard (64 + C.r) := ram[
  st ← qa + one; sna ← *st; st ← qb + one; snb ← *st;
  sfl ← one; si ← zero; ⟪outerLoop C⟫ ]

/-- The instruction bound of `subset`, for cells of at most `na` cosets with at most `s`
generators each, of degree `N`. -/
def subsetTime (C : MembershipCode O) (N s na : ℕ) : ℕ :=
  na * (na * (cosetEqTime C N s + 12) + 16) + 10

/-- The invariant of the inner loop after `j` cosets, from the state `y₀` at its start. -/
def IInv (C : MembershipCode O) {N : ℕ} (y₀ : Data (64 + C.r)) (a : Coset N)
    (cs' : List (Coset N)) (F : ℕ) (j : ℕ) (y : Data (64 + C.r)) : Prop :=
  y.regs sfound = ((cs'.take j).any fun b => cosetEqTest O a.1 a.2 b.1 b.2).toNat ∧
    (∀ c < F, y.mem c = y₀.mem c) ∧
    ∀ i : Fin (64 + C.r), i.val < 23 → i ≠ st → i ≠ cb → i ≠ sfound → i ≠ sj →
      y.regs i = y₀.regs i

set_option maxHeartbeats 1000000 in
theorem inner_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {y₀ : Data (64 + C.r)}
    {N F s : ℕ} {a : Coset N} {cs' : List (Coset N)}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hF : y₀.regs frontier = F) (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (ha : HFObjAt w y₀.mem (y₀.regs ca) (cosetNode a) F)
    (hq' : HFObjAt w y₀.mem (y₀.regs qb) (cellNode cs') F)
    (has : a.2.length ≤ s) (hs' : ∀ b ∈ cs', b.2.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s)))
    (y : Data (64 + C.r)) (hy : IInv C y₀ a cs' F (y.regs sj) y) (hlt : y.regs sj < cs'.length) :
    ∃ z, ExecWithin w (innerBody C) y z (cosetEqTime C N s + 10) ∧
      IInv C y₀ a cs' F (y.regs sj + 1) z ∧ z.regs sj = y.regs sj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs sj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨yfound, ymem, ykeep⟩ := hy
  obtain ⟨hq1, -, -, hq2⟩ := hfObjAt_cellNode_iff.1 hq'
  obtain ⟨Q', hQ'⟩ : ∃ Q', y₀.regs qb = Q' := ⟨_, rfl⟩
  rw [hQ'] at hq1 hq2
  have yQ' : y.regs qb = Q' := by
    rw [ykeep qb (by simp) (by simp) (by simp) (by simp) (by simp), hQ']
  have yone : y.regs one = 1 := by
    rw [ykeep one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have hpj : y.mem (Q' + 1 + 1 + j) = y₀.mem (Q' + 2 + j) := by
    rw [ymem _ (by omega)]
  have f1 : Fits w (Q' + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Q' + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (Q' + 1 + 1 + j) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold innerBody
  wram_exec [yQ', yone, hj, hpj]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ i : Fin (64 + C.r), i.val < 23 → i ≠ st → i ≠ cb → x₁.regs i = y.regs i := by
    intro i hi h₁ h₂
    subst hx₁; wram_simp
  have hmy : ∀ c < F, x₁.mem c = y₀.mem c := fun c hc => by rw [em₁, ymem c hc]
  wram_call (cosetEq_exec C hw x₁ (N := N) (F := F) (s := s) (ρ := a.1) (S := a.2)
      (ρ' := cs'[j].1) (S' := cs'[j].2)
      (by rw [g₁ beta (by simp) (by simp) (by simp),
          ykeep beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
      (by rw [g₁ half (by simp) (by simp) (by simp),
          ykeep half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
      (by rw [g₁ frontier (by simp) (by simp) (by simp),
          ykeep frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF])
      (by rw [g₁ one (by simp) (by simp) (by simp), yone])
      (by rw [g₁ zero (by simp) (by simp) (by simp),
          ykeep zero (by simp) (by simp) (by simp) (by simp) (by simp), hzero])
      (by rw [g₁ ca (by simp) (by simp) (by simp),
          ykeep ca (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact ha.mono_mem hmy)
      (by have e : x₁.regs cb = y₀.mem (Q' + 2 + j) := by subst hx₁; wram_simp
          rw [e]
          exact (hq2 j hlt).mono_mem hmy)
      has (hs' _ (List.getElem_mem hlt)) hfit)
    with z₁ ⟨hfl₁, hmem₁, hkeep₁⟩
  have z₁one : z₁.regs one = 1 := by rw [hkeep₁ one (by simp), g₁ one (by simp) (by simp) (by simp), yone]
  have z₁sj : z₁.regs sj = j := by rw [hkeep₁ sj (by simp), g₁ sj (by simp) (by simp) (by simp), hj]
  have z₁found : z₁.regs sfound = ((cs'.take j).any fun b =>
      cosetEqTest O a.1 a.2 b.1 b.2).toNat := by
    rw [hkeep₁ sfound (by simp), g₁ sfound (by simp) (by simp) (by simp), yfound]
  have hsucc := any_take_succ (fun b => cosetEqTest O a.1 a.2 b.1 b.2) cs' hlt
  have zmem : ∀ c < F, z₁.mem c = y₀.mem c := fun c hc => by rw [hmem₁ c hc, hmy c hc]
  have zkeep : ∀ i : Fin (64 + C.r), i.val < 23 → i ≠ st → i ≠ cb → i ≠ sfound → i ≠ sj →
      z₁.regs i = y₀.regs i := fun i hi h₁ h₂ h₃ h₄ => by
    rw [hkeep₁ i hi, g₁ i hi h₁ h₂, ykeep i hi h₁ h₂ h₃ h₄]
  clear hkeep₁ hmem₁
  wram_exec [hfl₁, z₁one, z₁sj]
  · have hq : cosetEqTest O a.1 a.2 cs'[j].1 cs'[j].2 = true := by
      cases hq : cosetEqTest O a.1 a.2 cs'[j].1 cs'[j].2
      · rw [hq] at hc; simp at hc
      · rfl
    refine ⟨⟨by wram_simp; rw [hsucc, hq]; simp, fun c hc => by wram_simp; exact zmem c hc,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep i hi h₁ h₂ h₃ h₄⟩, by wram_simp⟩
  · have hq : cosetEqTest O a.1 a.2 cs'[j].1 cs'[j].2 = false := by
      cases hq : cosetEqTest O a.1 a.2 cs'[j].1 cs'[j].2
      · rfl
      · rw [hq] at hc; simp at hc
    refine ⟨⟨by wram_simp; rw [z₁found, hsucc, hq]; simp, fun c hc => by wram_simp; exact zmem c hc,
      fun i hi h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep i hi h₁ h₂ h₃ h₄⟩, by wram_simp⟩

/-- The invariant of the outer loop after `i` cosets, from the state `y₀` at its start. -/
def OInv (C : MembershipCode O) {N : ℕ} (y₀ : Data (64 + C.r)) (cs cs' : List (Coset N))
    (F : ℕ) (i : ℕ) (y : Data (64 + C.r)) : Prop :=
  y.regs sfl = ((cs.take i).all fun a => cs'.any fun b => cosetEqTest O a.1 a.2 b.1 b.2).toNat ∧
    (∀ c < F, y.mem c = y₀.mem c) ∧
    ∀ r : Fin (64 + C.r), r.val < 23 → r ≠ st → r ≠ cb → r ≠ sfound → r ≠ sj → r ≠ ca →
      r ≠ sfl → r ≠ si → y.regs r = y₀.regs r

set_option maxHeartbeats 1000000 in
theorem outer_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {y₀ : Data (64 + C.r)}
    {N F s na : ℕ} {cs cs' : List (Coset N)}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hF : y₀.regs frontier = F) (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hsnb : y₀.regs snb = cs'.length)
    (hq : HFObjAt w y₀.mem (y₀.regs qa) (cellNode cs) F)
    (hq' : HFObjAt w y₀.mem (y₀.regs qb) (cellNode cs') F) (hna' : cs'.length ≤ na)
    (hs : ∀ a ∈ cs, a.2.length ≤ s) (hs' : ∀ b ∈ cs', b.2.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s)))
    (y : Data (64 + C.r)) (hy : OInv C y₀ cs cs' F (y.regs si) y) (hlt : y.regs si < cs.length) :
    ∃ z, ExecWithin w (outerBody C) y z (na * (cosetEqTime C N s + 12) + 14) ∧
      OInv C y₀ cs cs' F (y.regs si + 1) z ∧ z.regs si = y.regs si + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs si = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨yfl, ymem, ykeep⟩ := hy
  obtain ⟨hq1, -, -, hq2⟩ := hfObjAt_cellNode_iff.1 hq
  obtain ⟨QA, hQA⟩ : ∃ QA, y₀.regs qa = QA := ⟨_, rfl⟩
  rw [hQA] at hq1 hq2
  have yk : ∀ r : Fin (64 + C.r), r.val < 23 → r ≠ st → r ≠ cb → r ≠ sfound → r ≠ sj →
      r ≠ ca → r ≠ sfl → r ≠ si → y.regs r = y₀.regs r := ykeep
  have yQA : y.regs qa = QA := by
    rw [yk qa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hQA]
  have yone : y.regs one = 1 := by
    rw [yk one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have yzero : y.regs zero = 0 := by
    rw [yk zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hzero]
  have hpi : y.mem (QA + 1 + 1 + i) = y₀.mem (QA + 2 + i) := by rw [ymem _ (by omega)]
  have f1 : Fits w (QA + 1) := hfit.of_le (by omega)
  have f2 : Fits w (QA + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (QA + 1 + 1 + i) := hfit.of_le (by omega)
  have f4 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold outerBody
  wram_exec [yQA, yone, hi, hpi, yzero]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have hmy : ∀ c < F, x₁.mem c = y₀.mem c := fun c hc => by rw [em₁, ymem c hc]
  have g₁ : ∀ r : Fin (64 + C.r), r.val < 23 → r ≠ st → r ≠ cb → r ≠ sfound → r ≠ sj →
      r ≠ ca → r ≠ sfl → r ≠ si → x₁.regs r = y₀.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [← yk r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇]; subst hx₁; wram_simp
  have x₁found : x₁.regs sfound = 0 := by subst hx₁; wram_simp
  have x₁sj : x₁.regs sj = 0 := by subst hx₁; wram_simp
  have x₁ca : x₁.regs ca = y₀.mem (QA + 2 + i) := by subst hx₁; wram_simp
  have hI₁ : IInv C x₁ cs[i] cs' F (x₁.regs sj) x₁ := by
    rw [x₁sj]
    exact ⟨by rw [x₁found]; simp, fun c _ => rfl, fun r _ _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂found, y₂mem, y₂keep⟩, -⟩ :=
    ExecWithin.loop_count (index := sj) (limit := snb) (body := innerBody C) (N := cs'.length)
      (T := cosetEqTime C N s + 10) (IInv C x₁ cs[i] cs' F)
      (fun z hz => by
        rw [hz.2.2 snb (by simp) (by simp) (by simp) (by simp) (by simp),
          g₁ snb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          hsnb])
      (inner_step C hw (y₀ := x₁) (s := s)
        (by rw [g₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp), hbeta])
        (by rw [g₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp), hhalf])
        (by rw [g₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp), hF])
        (by rw [g₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp), hone])
        (by rw [g₁ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp), hzero])
        (by rw [x₁ca]; exact (hq2 i hlt).mono_mem hmy)
        (by rw [g₁ qb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]; exact hq'.mono_mem hmy)
        (hs _ (List.getElem_mem hlt)) hs' hfit)
      (by rw [x₁sj]; exact Nat.zero_le _) hI₁
  rw [x₁sj, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  rw [List.take_length] at y₂found
  have k₂ : ∀ r : Fin (64 + C.r), r.val < 23 → r ≠ st → r ≠ cb → r ≠ sfound → r ≠ sj →
      y₂.regs r = x₁.regs r := fun r hr h₁ h₂ h₃ h₄ => y₂keep r hr h₁ h₂ h₃ h₄
  have y₂zero : y₂.regs zero = 0 := by
    rw [k₂ zero (by simp) (by simp) (by simp) (by simp) (by simp), g₁ zero (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
  have y₂one : y₂.regs one = 1 := by
    rw [k₂ one (by simp) (by simp) (by simp) (by simp) (by simp), g₁ one (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have y₂si : y₂.regs si = i := by
    rw [k₂ si (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hi]
  have y₂fl : y₂.regs sfl = ((cs.take i).all fun a => cs'.any fun b =>
      cosetEqTest O a.1 a.2 b.1 b.2).toNat := by
    rw [k₂ sfl (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [yfl]
  have hsucc := all_take_succ (fun a => cs'.any fun b => cosetEqTest O a.1 a.2 b.1 b.2) cs hlt
  have zmem : ∀ c < F, y₂.mem c = y₀.mem c := fun c hc => by rw [y₂mem c hc, hmy c hc]
  have zkeep : ∀ r : Fin (64 + C.r), r.val < 23 → r ≠ st → r ≠ cb → r ≠ sfound → r ≠ sj →
      r ≠ ca → r ≠ sfl → r ≠ si → y₂.regs r = y₀.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
    rw [k₂ r hr h₁ h₂ h₃ h₄, g₁ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  have hT : cs'.length * (cosetEqTime C N s + 10 + 2) ≤ na * (cosetEqTime C N s + 12) :=
    Nat.mul_le_mul hna' le_rfl
  clear y₂keep y₂mem hy₂ k₂ g₁ hI₁
  wram_exec [y₂found, y₂zero, y₂si, y₂one]
  · have hq : (cs'.any fun b => cosetEqTest O cs[i].1 cs[i].2 b.1 b.2) = false := by
      cases hq : (cs'.any fun b => cosetEqTest O cs[i].1 cs[i].2 b.1 b.2)
      · rfl
      · rw [hq] at hc; simp at hc
    refine ⟨⟨by wram_simp; rw [hsucc, hq]; simp, fun c hc => by wram_simp; exact zmem c hc,
      fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp; exact zkeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇⟩,
      by wram_simp⟩
  · have hq : (cs'.any fun b => cosetEqTest O cs[i].1 cs[i].2 b.1 b.2) = true := by
      cases hq : (cs'.any fun b => cosetEqTest O cs[i].1 cs[i].2 b.1 b.2)
      · rw [hq] at hc; simp at hc
      · rfl
    refine ⟨⟨by wram_simp; rw [y₂fl, hsucc, hq]; simp,
      fun c hc => by wram_simp; exact zmem c hc,
      fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp; exact zkeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇⟩,
      by wram_simp⟩

set_option maxHeartbeats 1000000 in
/-- **Inclusion of cells on the word RAM** (refines `subsetF`). With cells `cs` at `qa` and `cs'`
at `qb` (`HFObjAt` of `cellNode`, degree `N`) below the frontier `F`, at most `na` cosets per cell
with at most `s` generators each, `radix w` in `beta`, `w / 2` in `half`, the constants in `one`,
`zero`, and `F + 2 (N + 1) + (C.c (N + s + 1))^C.c` fitting a word, `subset` sets `sfl` to
`(subsetF O cs cs').toNat` within `subsetTime C N s na` instructions (`cosetEq` on every pair).
Memory below `F` and the registers below `14` are unchanged. -/
theorem subset_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + C.r))
    {N F s na : ℕ} {cs cs' : List (Coset N)}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hq : HFObjAt w y.mem (y.regs qa) (cellNode cs) F)
    (hq' : HFObjAt w y.mem (y.regs qb) (cellNode cs') F)
    (hna : cs.length ≤ na) (hna' : cs'.length ≤ na)
    (hs : ∀ a ∈ cs, a.2.length ≤ s) (hs' : ∀ b ∈ cs', b.2.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s))) :
    ∃ z, ExecWithin w (subset C) y z (subsetTime C N s na) ∧
      z.regs sfl = (subsetF O cs cs').toNat ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ i : Fin (64 + C.r), i.val < 14 → z.regs i = y.regs i := by
  obtain ⟨hq1, -, hqlen, -⟩ := hfObjAt_cellNode_iff.1 hq
  obtain ⟨hq1', -, hqlen', -⟩ := hfObjAt_cellNode_iff.1 hq'
  have f1 : Fits w (y.regs qa + 1) := hfit.of_le (by omega)
  have f2 : Fits w (y.regs qb + 1) := hfit.of_le (by omega)
  unfold subset
  wram_exec [hqlen, hqlen', hone, hzero]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (64 + C.r), r.val < 14 → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ st := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ sna := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ snb := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ sfl := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ si := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁; wram_simp
  have y₁si : y₁.regs si = 0 := by subst hy₁; wram_simp
  have y₁sna : y₁.regs sna = cs.length := by subst hy₁; wram_simp
  have y₁snb : y₁.regs snb = cs'.length := by subst hy₁; wram_simp
  have hO₁ : OInv C y₁ cs cs' F (y₁.regs si) y₁ := by
    rw [y₁si]
    refine ⟨by subst hy₁; wram_simp; simp, fun c _ => rfl, fun r _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨y₂fl, y₂mem, y₂keep⟩, -⟩ :=
    ExecWithin.loop_count (index := si) (limit := sna) (body := outerBody C) (N := cs.length)
      (T := na * (cosetEqTime C N s + 12) + 14) (OInv C y₁ cs cs' F)
      (fun z hz => by
        rw [hz.2.2 sna (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), y₁sna])
      (outer_step C hw (y₀ := y₁) (na := na)
        (by rw [g₁ beta (by simp), hbeta]) (by rw [g₁ half (by simp), hhalf])
        (by rw [g₁ frontier (by simp), hF]) (by rw [g₁ one (by simp), hone])
        (by rw [g₁ zero (by simp), hzero]) y₁snb
        (by rw [g₁ qa (by simp), em₁]; exact hq) (by rw [g₁ qb (by simp), em₁]; exact hq')
        hna' hs hs' hfit)
      (by rw [y₁si]; exact Nat.zero_le _) hO₁
  rw [y₁si, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  rw [List.take_length] at y₂fl
  have hT : cs.length * (na * (cosetEqTime C N s + 12) + 14 + 2) ≤
      na * (na * (cosetEqTime C N s + 12) + 16) := Nat.mul_le_mul hna le_rfl
  refine ⟨by unfold subsetTime; omega, y₂fl, fun c hc => by rw [y₂mem c hc, em₁],
    fun r hr => ?_⟩
  rw [y₂keep r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
    (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
    (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
    (Fin.ne_of_val_ne (by simp; omega)), g₁ r hr]

/-! #### Objects of the encoding shape: `objEqTest` -/

/-- Cell `oi`: both inclusions (`subset`, the second with the cells swapped); clear `ofl` unless
both hold. -/
def cellsBody (C : MembershipCode O) : Code .standard (64 + C.r) := ram[
  ot ← oa + one; ot ← ot + one; ot ← ot + oi; qa ← *ot;
  ot ← ob + one; ot ← ot + one; ot ← ot + oi; qb ← *ot;
  ⟪subset C⟫; on2 ← sfl;
  ot ← oa + one; ot ← ot + one; ot ← ot + oi; qb ← *ot;
  ot ← ob + one; ot ← ot + one; ot ← ot + oi; qa ← *ot;
  ⟪subset C⟫;
  if sfl = zero then [ ofl ← zero ] else [ if on2 = zero then [ ofl ← zero ] else [ ot ← ot ] ];
  oi ← oi + one ]

/-- All cells. -/
def cellsLoop (C : MembershipCode O) : Code .standard (64 + C.r) :=
  .loop (.lt oi on1) (cellsBody C)

/-- **`objEqTest`** for objects of the encoding shape at `oa` and `ob`: compare the lengths, the
cells pairwise (`subset` both ways), and the final cosets (`cosetEq`). -/
def objEq (C : MembershipCode O) : Code .standard (64 + C.r) := ram[
  ot ← oa + one; on1 ← *ot; ot ← ob + one; on2 ← *ot;
  if on1 = on2 then [
    ofl ← one; on1 ← on1 - one; oi ← zero; ⟪cellsLoop C⟫;
    ot ← oa + one; ot ← ot + one; ot ← ot + on1; ca ← *ot;
    ot ← ob + one; ot ← ot + one; ot ← ot + on1; cb ← *ot;
    ⟪cosetEq C⟫;
    if cfl = zero then [ ofl ← zero ] else [ ot ← ot ] ]
  else [ ofl ← zero ] ]

/-- The instruction bound of `objEq`, for at most `nc` cells of at most `na` cosets with at most `s`
generators each (and at most `s` generators in the final coset), of degree `N`. -/
def objEqTime (C : MembershipCode O) (N s nc na : ℕ) : ℕ :=
  nc * (2 * subsetTime C N s na + 40) + cosetEqTime C N s + 50

/-- The invariant of the loop over the cells after `i` cells, from the state `y₀` at its start. -/
def CInv (C : MembershipCode O) {N : ℕ} (y₀ : Data (64 + C.r))
    (cells cells' : List (List (Coset N))) (F : ℕ) (i : ℕ) (y : Data (64 + C.r)) : Prop :=
  y.regs ofl = (((List.zipWith (cellEqF O) cells cells').take i).all id).toNat ∧
    (∀ c < F, y.mem c = y₀.mem c) ∧
    ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → r ≠ on2 → r ≠ ofl → r ≠ oi →
      y.regs r = y₀.regs r

set_option maxHeartbeats 2000000 in
theorem cells_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) {y₀ : Data (64 + C.r)}
    {N F s na : ℕ} {cells cells' : List (List (Coset N))} {OA OB : ℕ}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2)
    (hF : y₀.regs frontier = F) (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hoa : y₀.regs oa = OA) (hob : y₀.regs ob = OB) (hlen : cells.length = cells'.length)
    (hA : ∀ (i : ℕ) (hi : i < cells.length), HFObjAt w y₀.mem (y₀.mem (OA + 2 + i))
      (cellNode cells[i]) F)
    (hB : ∀ (i : ℕ) (hi : i < cells'.length), HFObjAt w y₀.mem (y₀.mem (OB + 2 + i))
      (cellNode cells'[i]) F)
    (hAlt : OA + 2 + cells.length < F) (hBlt : OB + 2 + cells'.length < F)
    (hna : ∀ c ∈ cells, c.length ≤ na) (hna' : ∀ c ∈ cells', c.length ≤ na)
    (hs : ∀ c ∈ cells, ∀ a ∈ c, a.2.length ≤ s) (hs' : ∀ c ∈ cells', ∀ a ∈ c, a.2.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s)))
    (y : Data (64 + C.r)) (hy : CInv C y₀ cells cells' F (y.regs oi) y)
    (hlt : y.regs oi < cells.length) :
    ∃ z, ExecWithin w (cellsBody C) y z (2 * subsetTime C N s na + 38) ∧
      CInv C y₀ cells cells' F (y.regs oi + 1) z ∧ z.regs oi = y.regs oi + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs oi = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨yfl, ymem, ykeep⟩ := hy
  have hlt' : i < cells'.length := hlen ▸ hlt
  have yoa : y.regs oa = OA := by rw [ykeep oa (by simp) (by simp) (by simp) (by simp) (by simp), hoa]
  have yob : y.regs ob = OB := by rw [ykeep ob (by simp) (by simp) (by simp) (by simp) (by simp), hob]
  have yone : y.regs one = 1 := by
    rw [ykeep one (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have yzero : y.regs zero = 0 := by
    rw [ykeep zero (by simp) (by simp) (by simp) (by simp) (by simp), hzero]
  have ybeta : y.regs beta = radix w := by
    rw [ykeep beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  have yhalf : y.regs half = w / 2 := by
    rw [ykeep half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  have yF : y.regs frontier = F := by
    rw [ykeep frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF]
  have hpa : y.mem (OA + 1 + 1 + i) = y₀.mem (OA + 2 + i) := by rw [ymem _ (by omega)]
  have hpb : y.mem (OB + 1 + 1 + i) = y₀.mem (OB + 2 + i) := by rw [ymem _ (by omega)]
  have fa1 : Fits w (OA + 1) := hfit.of_le (by omega)
  have fa2 : Fits w (OA + 1 + 1) := hfit.of_le (by omega)
  have fa3 : Fits w (OA + 1 + 1 + i) := hfit.of_le (by omega)
  have fb1 : Fits w (OB + 1) := hfit.of_le (by omega)
  have fb2 : Fits w (OB + 1 + 1) := hfit.of_le (by omega)
  have fb3 : Fits w (OB + 1 + 1 + i) := hfit.of_le (by omega)
  have fi : Fits w (i + 1) := hfit.of_le (by omega)
  have hci := hA i hlt
  have hci' := hB i hlt'
  have hnai := hna _ (List.getElem_mem hlt)
  have hnai' := hna' _ (List.getElem_mem hlt')
  have hsi := hs _ (List.getElem_mem hlt)
  have hsi' := hs' _ (List.getElem_mem hlt')
  unfold cellsBody
  wram_exec [yoa, yob, yone, hi, hpa, hpb]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have hmy : ∀ c < F, x₁.mem c = y₀.mem c := fun c hc => by rw [em₁, ymem c hc]
  have g₁ : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ qa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ qb := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (subset_exec C hw x₁ (N := N) (F := F) (s := s) (na := na) (cs := cells[i])
      (cs' := cells'[i])
      (by rw [g₁ beta (by simp) (by simp), ybeta]) (by rw [g₁ half (by simp) (by simp), yhalf])
      (by rw [g₁ frontier (by simp) (by simp), yF]) (by rw [g₁ one (by simp) (by simp), yone])
      (by rw [g₁ zero (by simp) (by simp), yzero])
      (by have e : x₁.regs qa = y₀.mem (OA + 2 + i) := by subst hx₁; wram_simp
          rw [e]; exact hci.mono_mem hmy)
      (by have e : x₁.regs qb = y₀.mem (OB + 2 + i) := by subst hx₁; wram_simp
          rw [e]; exact hci'.mono_mem hmy)
      hnai hnai' hsi hsi' hfit)
    with z₁ ⟨hfl₁, hmem₁, hkeep₁⟩
  have z₁k : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → z₁.regs r = y.regs r := fun r hr h₁ => by
    rw [hkeep₁ r (by omega), g₁ r hr h₁]
  have z₁oa : z₁.regs oa = OA := by rw [z₁k oa (by simp) (by simp), yoa]
  have z₁ob : z₁.regs ob = OB := by rw [z₁k ob (by simp) (by simp), yob]
  have z₁oi : z₁.regs oi = i := by rw [z₁k oi (by simp) (by simp), hi]
  have z₁one : z₁.regs one = 1 := by rw [z₁k one (by simp) (by simp), yone]
  have hmz : ∀ c < F, z₁.mem c = y₀.mem c := fun c hc => by rw [hmem₁ c hc, hmy c hc]
  have hpa' : z₁.mem (OA + 1 + 1 + i) = y₀.mem (OA + 2 + i) := by rw [hmz _ (by omega)]
  have hpb' : z₁.mem (OB + 1 + 1 + i) = y₀.mem (OB + 2 + i) := by rw [hmz _ (by omega)]
  clear hkeep₁ hmem₁
  wram_exec [hfl₁, z₁oa, z₁ob, z₁oi, z₁one, hpa', hpb']
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = z₁.mem := by subst hx₂; rfl
  have hmx : ∀ c < F, x₂.mem c = y₀.mem c := fun c hc => by rw [em₂, hmz c hc]
  have g₂ : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → r ≠ on2 → x₂.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ qa := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ qb := Fin.ne_of_val_ne (by simp; omega)
    rw [← z₁k r hr h₁]; subst hx₂; wram_simp
  have x₂on2 : x₂.regs on2 = (subsetF O cells[i] cells'[i]).toNat := by subst hx₂; wram_simp
  wram_call (subset_exec C hw x₂ (N := N) (F := F) (s := s) (na := na) (cs := cells'[i])
      (cs' := cells[i])
      (by rw [g₂ beta (by simp) (by simp) (by simp), ybeta])
      (by rw [g₂ half (by simp) (by simp) (by simp), yhalf])
      (by rw [g₂ frontier (by simp) (by simp) (by simp), yF])
      (by rw [g₂ one (by simp) (by simp) (by simp), yone])
      (by rw [g₂ zero (by simp) (by simp) (by simp), yzero])
      (by have e : x₂.regs qa = y₀.mem (OB + 2 + i) := by subst hx₂; wram_simp
          rw [e]; exact hci'.mono_mem hmx)
      (by have e : x₂.regs qb = y₀.mem (OA + 2 + i) := by subst hx₂; wram_simp
          rw [e]; exact hci.mono_mem hmx)
      hnai' hnai hsi' hsi hfit)
    with z₂ ⟨hfl₂, hmem₂, hkeep₂⟩
  have z₂k : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → r ≠ on2 → z₂.regs r = y.regs r :=
    fun r hr h₁ h₂ => by rw [hkeep₂ r (by omega), g₂ r hr h₁ h₂]
  have z₂on2 : z₂.regs on2 = (subsetF O cells[i] cells'[i]).toNat := by
    rw [hkeep₂ on2 (by simp), x₂on2]
  have z₂oi : z₂.regs oi = i := by rw [z₂k oi (by simp) (by simp) (by simp), hi]
  have z₂one : z₂.regs one = 1 := by rw [z₂k one (by simp) (by simp) (by simp), yone]
  have z₂zero : z₂.regs zero = 0 := by rw [z₂k zero (by simp) (by simp) (by simp), yzero]
  have z₂fl : z₂.regs ofl = (((List.zipWith (cellEqF O) cells cells').take i).all id).toNat := by
    rw [z₂k ofl (by simp) (by simp) (by simp), yfl]
  have hmz₂ : ∀ c < F, z₂.mem c = y₀.mem c := fun c hc => by rw [hmem₂ c hc, hmx c hc]
  have hzl : i < (List.zipWith (cellEqF O) cells cells').length := by
    rw [List.length_zipWith]; omega
  have hsucc := all_take_succ id (List.zipWith (cellEqF O) cells cells') hzl
  have hget : (List.zipWith (cellEqF O) cells cells')[i] = cellEqF O cells[i] cells'[i] :=
    List.getElem_zipWith ..
  have zkeep : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → r ≠ on2 → r ≠ ofl → r ≠ oi →
      z₂.regs r = y₀.regs r := fun r hr h₁ h₂ h₃ h₄ => by
    rw [z₂k r hr h₁ h₂, ykeep r hr h₁ h₂ h₃ h₄]
  clear hkeep₂ hmem₂
  wram_exec [hfl₂, z₂on2, z₂oi, z₂one, z₂zero]
  · have hq : subsetF O cells'[i] cells[i] = false := by
      cases hq : subsetF O cells'[i] cells[i]
      · rfl
      · rw [hq] at hc; simp at hc
    refine ⟨⟨by wram_simp; rw [hsucc, hget, cellEqF, hq]; simp,
      fun c hc => by wram_simp; exact hmz₂ c hc,
      fun r hr h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep r hr h₁ h₂ h₃ h₄⟩, by wram_simp⟩
  · rename_i hc0
    have hq : subsetF O cells'[i] cells[i] = true := by
      cases hq : subsetF O cells'[i] cells[i]
      · rw [hq] at hc0; simp at hc0
      · rfl
    have hq' : subsetF O cells[i] cells'[i] = false := by
      cases hq' : subsetF O cells[i] cells'[i]
      · rfl
      · rw [hq'] at hc; simp at hc
    refine ⟨⟨by wram_simp; rw [hsucc, hget, cellEqF, hq']; simp,
      fun c hc => by wram_simp; exact hmz₂ c hc,
      fun r hr h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep r hr h₁ h₂ h₃ h₄⟩, by wram_simp⟩
  · rename_i hc0
    have hq : subsetF O cells'[i] cells[i] = true := by
      cases hq : subsetF O cells'[i] cells[i]
      · rw [hq] at hc0; simp at hc0
      · rfl
    have hq' : subsetF O cells[i] cells'[i] = true := by
      cases hq' : subsetF O cells[i] cells'[i]
      · rw [hq'] at hc; simp at hc
      · rfl
    refine ⟨⟨by wram_simp; rw [z₂fl, hsucc, hget, cellEqF, hq, hq']; simp,
      fun c hc => by wram_simp; exact hmz₂ c hc,
      fun r hr h₁ h₂ h₃ h₄ => by wram_simp; exact zkeep r hr h₁ h₂ h₃ h₄⟩, by wram_simp⟩

set_option maxHeartbeats 2000000 in
/-- **Equality of objects of the encoding shape on the word RAM** (refines `objEqTest` on
`encNode cells ρ S` and `encNode cells' ρ' S'`). With the objects at `oa` and `ob` (`HFObjAt`,
degree `N`) below the frontier `F`, at most `nc` cells in the first, at most `na` cosets per cell
and at most `s` generators per coset (including the final cosets), `radix w` in `beta`, `w / 2` in
`half`, the constants in `one`, `zero`, and `F + 2 (N + 1) + (C.c (N + s + 1))^C.c` fitting a
word, `objEq` sets `ofl` to `(objEqTest O (encNode cells ρ S) (encNode cells' ρ' S')).toNat`
within `objEqTime C N s nc na` instructions: lengths, then cells (`subset` both ways, as
`subsetTest` and `memTest` compare them), then the final cosets (`cosetEq`). Memory below `F` and
the registers below `7` are unchanged; nothing is allocated. -/
theorem objEq_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (64 + C.r))
    {N F s nc na : ℕ} {cells cells' : List (List (Coset N))} {ρ ρ' : Equiv.Perm (Fin N)}
    {S S' : List (Equiv.Perm (Fin N))}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hE : HFObjAt w y.mem (y.regs oa) (encNode cells ρ S) F)
    (hE' : HFObjAt w y.mem (y.regs ob) (encNode cells' ρ' S') F)
    (hnc : cells.length ≤ nc)
    (hna : ∀ c ∈ cells, c.length ≤ na) (hna' : ∀ c ∈ cells', c.length ≤ na)
    (hs : ∀ c ∈ cells, ∀ a ∈ c, a.2.length ≤ s) (hs' : ∀ c ∈ cells', ∀ a ∈ c, a.2.length ≤ s)
    (hS : S.length ≤ s) (hS' : S'.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s))) :
    ∃ z, ExecWithin w (objEq C) y z (objEqTime C N s nc na) ∧
      z.regs ofl = (objEqTest O (encNode cells ρ S) (encNode cells' ρ' S')).toNat ∧
      (∀ c < F, z.mem c = y.mem c) ∧ ∀ i : Fin (64 + C.r), i.val < 7 → z.regs i = y.regs i := by
  obtain ⟨hp, -, hlenA, hcA, hlastA⟩ := hfObjAt_encNode_iff.1 hE
  obtain ⟨hp', -, hlenB, hcB, hlastB⟩ := hfObjAt_encNode_iff.1 hE'
  obtain ⟨OA, hOA⟩ : ∃ OA, y.regs oa = OA := ⟨_, rfl⟩
  obtain ⟨OB, hOB⟩ : ∃ OB, y.regs ob = OB := ⟨_, rfl⟩
  rw [hOA] at hp hlenA hcA hlastA
  rw [hOB] at hp' hlenB hcB hlastB
  have f1 : Fits w (OA + 1) := hfit.of_le (by omega)
  have f2 : Fits w (OB + 1) := hfit.of_le (by omega)
  unfold objEq
  wram_exec [hOA, hOB, hlenA, hlenB, hone, hzero]
  · have hlen : cells.length = cells'.length := by omega
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have g₁ : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → r ≠ on2 → r ≠ ofl → r ≠ oi →
        r ≠ on1 → y₁.regs r = y.regs r := by
      intro r hr h₁ h₂ h₃ h₄ h₅
      subst hy₁; wram_simp
    have y₁oi : y₁.regs oi = 0 := by subst hy₁; wram_simp
    have y₁on1 : y₁.regs on1 = cells.length := by subst hy₁; wram_simp
    have hC₁ : CInv C y₁ cells cells' F (y₁.regs oi) y₁ := by
      rw [y₁oi]
      exact ⟨by subst hy₁; wram_simp; simp, fun c _ => rfl, fun r _ _ _ _ _ => rfl⟩
    have hA : ∀ (i : ℕ) (hi : i < cells.length), HFObjAt w y₁.mem (y₁.mem (OA + 2 + i))
        (cellNode cells[i]) F := fun i hi => by rw [em₁]; exact hcA i hi
    have hB : ∀ (i : ℕ) (hi : i < cells'.length), HFObjAt w y₁.mem (y₁.mem (OB + 2 + i))
        (cellNode cells'[i]) F := fun i hi => by rw [em₁]; exact hcB i hi
    obtain ⟨y₂, hy₂, ⟨y₂fl, y₂mem, y₂keep⟩, -⟩ :=
      ExecWithin.loop_count (index := oi) (limit := on1) (body := cellsBody C) (N := cells.length)
        (T := 2 * subsetTime C N s na + 38) (CInv C y₁ cells cells' F)
        (fun z hz => by
          rw [hz.2.2 on1 (by simp) (by simp) (by simp) (by simp) (by simp), y₁on1])
        (cells_step C hw (y₀ := y₁) (OA := OA) (OB := OB)
          (by rw [g₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
          (by rw [g₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
          (by rw [g₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hF])
          (by rw [g₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
          (by rw [g₁ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hzero])
          (by rw [g₁ oa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hOA])
          (by rw [g₁ ob (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hOB])
          hlen hA hB (by omega) (by omega) hna hna' hs hs' hfit)
        (by rw [y₁oi]; exact Nat.zero_le _) hC₁
    rw [y₁oi, Nat.sub_zero] at hy₂
    refine WP.of_execWithin hy₂ ?_
    have hzl : (List.zipWith (cellEqF O) cells cells').length = cells.length := by
      rw [List.length_zipWith]; omega
    rw [← hzl, List.take_length] at y₂fl
    have k₂ : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → r ≠ on2 → r ≠ ofl → r ≠ oi →
        r ≠ on1 → y₂.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ => by
      rw [y₂keep r hr h₁ h₂ h₃ h₄, g₁ r hr h₁ h₂ h₃ h₄ h₅]
    have y₂on1 : y₂.regs on1 = cells.length := by
      rw [y₂keep on1 (by simp) (by simp) (by simp) (by simp) (by simp), y₁on1]
    have y₂oa : y₂.regs oa = OA := by
      rw [y₂keep oa (by simp) (by simp) (by simp) (by simp) (by simp),
        g₁ oa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hOA]
    have y₂ob : y₂.regs ob = OB := by
      rw [y₂keep ob (by simp) (by simp) (by simp) (by simp) (by simp),
        g₁ ob (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hOB]
    have y₂one : y₂.regs one = 1 := by
      rw [y₂keep one (by simp) (by simp) (by simp) (by simp) (by simp),
        g₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
    have hmy₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [y₂mem c hc, em₁]
    have hpa : y₂.mem (OA + 1 + 1 + cells.length) = y.mem (OA + 2 + cells.length) := by
      rw [hmy₂ _ (by omega)]
    have hpb : y₂.mem (OB + 1 + 1 + cells.length) = y.mem (OB + 2 + cells'.length) := by
      rw [hmy₂ _ (by omega), hlen]
    have fa2 : Fits w (OA + 1 + 1) := hfit.of_le (by omega)
    have fa3 : Fits w (OA + 1 + 1 + cells.length) := hfit.of_le (by omega)
    have fb2 : Fits w (OB + 1 + 1) := hfit.of_le (by omega)
    have fb3 : Fits w (OB + 1 + 1 + cells.length) := hfit.of_le (by omega)
    wram_exec [y₂on1, y₂oa, y₂ob, y₂one, hpa, hpb]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have hmx₃ : ∀ c < F, x₃.mem c = y.mem c := fun c hc => by rw [em₃, hmy₂ c hc]
    have g₃ : ∀ r : Fin (64 + C.r), r.val < 12 → r ≠ ot → r ≠ on2 → r ≠ ofl → r ≠ oi →
        r ≠ on1 → x₃.regs r = y.regs r := by
      intro r hr h₁ h₂ h₃ h₄ h₅
      have n₁ : r ≠ ca := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ cb := Fin.ne_of_val_ne (by simp; omega)
      rw [← k₂ r hr h₁ h₂ h₃ h₄ h₅]; subst hx₃; wram_simp
    have hcs : ∀ c ∈ cells, ∀ a ∈ c, a.2.length ≤ s := hs
    wram_call (cosetEq_exec C hw x₃ (N := N) (F := F) (s := s) (ρ := ρ) (S := S) (ρ' := ρ')
        (S' := S')
        (by rw [g₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta])
        (by rw [g₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf])
        (by rw [g₃ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hF])
        (by rw [g₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
        (by rw [g₃ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hzero])
        (by have e : x₃.regs ca = y.mem (OA + 2 + cells.length) := by subst hx₃; wram_simp
            rw [e]; exact hlastA.mono_mem hmx₃)
        (by have e : x₃.regs cb = y.mem (OB + 2 + cells'.length) := by subst hx₃; wram_simp
            rw [e]; exact hlastB.mono_mem hmx₃)
        hS hS' hfit)
      with z₃ ⟨hfl₃, hmem₃, hkeep₃⟩
    have z₃fl : z₃.regs ofl = ((List.zipWith (cellEqF O) cells cells').all id).toNat := by
      rw [hkeep₃ ofl (by simp)]; subst hx₃; wram_simp [y₂fl]
    have z₃zero : z₃.regs zero = 0 := by
      rw [hkeep₃ zero (by simp), g₃ zero (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp), hzero]
    have hfinal := objEqTest_encNode O hlen ρ ρ' S S'
    have hT : cells.length * (2 * subsetTime C N s na + 38 + 2) ≤
        nc * (2 * subsetTime C N s na + 40) := Nat.mul_le_mul hnc le_rfl
    have hmz₃ : ∀ c < F, z₃.mem c = y.mem c := fun c hc => by rw [hmem₃ c hc, hmx₃ c hc]
    have rk₃ : ∀ i : Fin (64 + C.r), i.val < 7 → z₃.regs i = y.regs i := fun i hi => by
      rw [hkeep₃ i (by omega), g₃ i (by omega) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]
    clear hkeep₃ hmem₃ g₃ k₂ y₂keep y₂mem hy₂ hC₁ g₁
    wram_exec [hfl₃, z₃zero]
    · have hq : cosetEqTest O ρ S ρ' S' = false := by
        cases hq : cosetEqTest O ρ S ρ' S'
        · rfl
        · rw [hq] at hc; simp at hc
      refine ⟨by unfold objEqTime; omega, by wram_simp; rw [hfinal, hq]; simp,
        fun c hc => by wram_simp; exact hmz₃ c hc, fun i hi => ?_⟩
      have n₁ : i ≠ ofl := Fin.ne_of_val_ne (by simp; omega)
      wram_simp; exact rk₃ i hi
    · have hq : cosetEqTest O ρ S ρ' S' = true := by
        cases hq : cosetEqTest O ρ S ρ' S'
        · rw [hq] at hc; simp at hc
        · rfl
      refine ⟨by unfold objEqTime; omega, by wram_simp; rw [z₃fl, hfinal, hq]; simp,
        fun c hc => by wram_simp; exact hmz₃ c hc, fun i hi => ?_⟩
      have n₁ : i ≠ ot := Fin.ne_of_val_ne (by simp; omega)
      wram_simp; exact rk₃ i hi
  · have hne : cells.length ≠ cells'.length := by omega
    refine ⟨by unfold objEqTime; omega, by wram_simp; rw [objEqTest_encNode_of_ne O hne]; rfl,
      fun c hc => by wram_simp, fun i hi => ?_⟩
    have n₁ : i ≠ ofl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : i ≠ ot := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : i ≠ on1 := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : i ≠ on2 := Fin.ne_of_val_ne (by simp; omega)
    wram_simp

/-- **Equality of objects of the encoding shape on renamed registers.** -/
theorem objEq_exec_rename (C : MembershipCode O) {r' w : ℕ} (gr : Fin (64 + C.r) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (y : Data r')
    {N F s nc na : ℕ} {cells cells' : List (List (Coset N))} {ρ ρ' : Equiv.Perm (Fin N)}
    {S S' : List (Equiv.Perm (Fin N))}
    (hbeta : y.regs (gr beta) = radix w) (hhalf : y.regs (gr half) = w / 2)
    (hF : y.regs (gr frontier) = F)
    (hone : y.regs (gr one) = 1) (hzero : y.regs (gr zero) = 0)
    (hE : HFObjAt w y.mem (y.regs (gr oa)) (encNode cells ρ S) F)
    (hE' : HFObjAt w y.mem (y.regs (gr ob)) (encNode cells' ρ' S') F)
    (hnc : cells.length ≤ nc)
    (hna : ∀ c ∈ cells, c.length ≤ na) (hna' : ∀ c ∈ cells', c.length ≤ na)
    (hs : ∀ c ∈ cells, ∀ a ∈ c, a.2.length ≤ s) (hs' : ∀ c ∈ cells', ∀ a ∈ c, a.2.length ≤ s)
    (hS : S.length ≤ s) (hS' : S'.length ≤ s)
    (hfit : Fits w (F + 2 * (N + 1) + citedPolyBound C.c (N + s))) :
    ∃ z, ExecWithin w ((objEq C).rename gr) y z (objEqTime C N s nc na) ∧
      z.regs (gr ofl) = (objEqTest O (encNode cells ρ S) (encNode cells' ρ' S')).toNat ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      (∀ i : Fin (64 + C.r), i.val < 7 → z.regs (gr i) = y.regs (gr i)) ∧
      ∀ q, (∀ k, gr k ≠ q) → z.regs q = y.regs q := by
  obtain ⟨z, hz, ⟨h₁, h₂, h₃⟩, hframe⟩ := ExecWithin.rename_post hgr
    (objEq_exec C hw (y.comap gr) hbeta hhalf hF hone hzero hE hE' hnc hna hna' hs hs' hS hS'
      hfit)
  exact ⟨z, hz, h₁, h₂, h₃, hframe⟩

end ObjEqW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Relabeling an object of the encoding shape: `relabelObj` -/

namespace RelabelEncW

open Algorithm Algorithm.CanonTransporter CanonEncF

/-- Input: the address of the object `E` (`HFObjAt`; preserved). -/
abbrev pE : Fin 96 := ⟨0, by omega⟩
/-- Input: the address of `φ` (`PermAt`; preserved). -/
abbrev pphi : Fin 96 := ⟨1, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin 96 := ⟨2, by omega⟩
/-- Output: the address of `relabelObj φ E` (the tuple node). -/
abbrev res : Fin 96 := ⟨3, by omega⟩
/-- Constant one. -/
abbrev one : Fin 96 := ⟨4, by omega⟩
/-- Input: the sentinel `2^w - 1` (preserved). -/
abbrev vv : Fin 96 := ⟨5, by omega⟩
/-- Constant two. -/
abbrev two : Fin 96 := ⟨6, by omega⟩
/-- Constant three. -/
abbrev three : Fin 96 := ⟨7, by omega⟩
/-- The address of `φ⁻¹`. -/
abbrev phii : Fin 96 := ⟨8, by omega⟩
/-- The new tuple node. -/
abbrev tn : Fin 96 := ⟨9, by omega⟩
/-- Its first pointer cell. -/
abbrev tb : Fin 96 := ⟨10, by omega⟩
/-- The length of the tuple (`|cells| + 1`). -/
abbrev len : Fin 96 := ⟨11, by omega⟩
/-- The number of cells. -/
abbrev ncl : Fin 96 := ⟨12, by omega⟩
/-- The cell index. -/
abbrev ci : Fin 96 := ⟨13, by omega⟩
/-- The input cell node. -/
abbrev q : Fin 96 := ⟨14, by omega⟩
/-- The new set node. -/
abbrev sn : Fin 96 := ⟨15, by omega⟩
/-- Its first pointer cell. -/
abbrev sb : Fin 96 := ⟨16, by omega⟩
/-- The number of cosets of the cell. -/
abbrev na : Fin 96 := ⟨17, by omega⟩
/-- The coset index. -/
abbrev aj : Fin 96 := ⟨18, by omega⟩
/-- The input coset node. -/
abbrev a : Fin 96 := ⟨19, by omega⟩
/-- The new coset node. -/
abbrev rr : Fin 96 := ⟨20, by omega⟩
/-- The new representative. -/
abbrev rho : Fin 96 := ⟨21, by omega⟩
/-- The new generator list. -/
abbrev lst : Fin 96 := ⟨22, by omega⟩
/-- The fill index. -/
abbrev k : Fin 96 := ⟨23, by omega⟩
/-- Scratch. -/
abbrev t : Fin 96 := ⟨24, by omega⟩

/-- The bank of `ConjGensW`: register `j` is register `64 + j`. -/
def bank (j : Fin 24) : Fin 96 := ⟨64 + j.val, by have := j.2; omega⟩
/-- The bank of the 12-register permutation routines: register `j` is register `64 + j`. -/
def bank12 (j : Fin 12) : Fin 96 := ⟨64 + j.val, by have := j.2; omega⟩

theorem bank_injective : bank.Injective := by
  intro x y e
  have := congrArg Fin.val e
  simp only [bank] at this
  exact Fin.ext (by omega)

theorem bank12_injective : bank12.Injective := by
  intro x y e
  have := congrArg Fin.val e
  simp only [bank12] at this
  exact Fin.ext (by omega)

theorem bank_ne (j : Fin 24) (i : Fin 96) (hi : i.val < 64) : bank j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank] at this
  omega

theorem bank12_ne (j : Fin 12) (i : Fin 96) (hi : i.val < 64) : bank12 j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [bank12] at this
  omega

/-- `PermMul` in the bank. -/
def mulCode : Code .standard 96 := PermMul.program.rename bank12
/-- `PermInv` in the bank. -/
def invCode : Code .standard 96 := PermInv.program.rename bank12
/-- `ConjGensW` in the bank. -/
def conjCode : Code .standard 96 := ConjGensW.program.rename bank

/-- Bank register `PermMul.pa`. -/
abbrev mPa : Fin 96 := bank12 PermMul.pa
/-- Bank register `PermMul.pb`. -/
abbrev mPb : Fin 96 := bank12 PermMul.pb
/-- Bank register `PermMul.frontier`. -/
abbrev mFr : Fin 96 := bank12 PermMul.frontier
/-- Bank register `PermMul.res`. -/
abbrev mRes : Fin 96 := bank12 PermMul.res
/-- Bank register `PermInv.pa`. -/
abbrev iPa : Fin 96 := bank12 PermInv.pa
/-- Bank register `PermInv.frontier`. -/
abbrev iFr : Fin 96 := bank12 PermInv.frontier
/-- Bank register `PermInv.res`. -/
abbrev iRes : Fin 96 := bank12 PermInv.res
/-- Bank register `ConjGensW.ph`. -/
abbrev gPh : Fin 96 := bank ConjGensW.ph
/-- Bank register `ConjGensW.phi`. -/
abbrev gPhi : Fin 96 := bank ConjGensW.phi
/-- Bank register `ConjGensW.px`. -/
abbrev gPx : Fin 96 := bank ConjGensW.px
/-- Bank register `ConjGensW.frontier`. -/
abbrev gFr : Fin 96 := bank ConjGensW.frontier
/-- Bank register `ConjGensW.res`. -/
abbrev gRes : Fin 96 := bank ConjGensW.res

/-! #### One coset -/

/-- **One coset node** `ρ⟨S⟩` at `a`: `ρ φ⁻¹` (`PermMul`), `φ S φ⁻¹` (`ConjGensW`), and the new
node `[1, →ρφ⁻¹, →φSφ⁻¹]` at the frontier (in `rr`). -/
def cosetCode : Code .standard 96 := ram[
  t ← a + one; t ← *t;
  mPa ← t; mPb ← phii; mFr ← frontier; ⟪mulCode⟫; rho ← mRes; frontier ← mFr;
  t ← a + two; t ← *t;
  gPh ← pphi; gPhi ← phii; gPx ← t; gFr ← frontier; ⟪conjCode⟫; lst ← gRes; frontier ← gFr;
  rr ← frontier; *rr ← one; t ← rr + one; *t ← rho; t ← rr + two; *t ← lst; t ← rr + three;
  frontier ← t ]

/-- The cells of one coset with at most `s` generators of degree `N`. -/
def cosetAlloc (N s : ℕ) : ℕ := (N + 1) + ConjGensW.alloc N s + 3

/-- The instructions of one coset. -/
def cosetTime (N s : ℕ) : ℕ := PermMul.time N + ConjGensW.time N s + 30

theorem conjAlloc_mono (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    ConjGensW.alloc N s ≤ ConjGensW.alloc N s' := by
  unfold ConjGensW.alloc
  have := Nat.mul_le_mul_right (2 * (N + 1)) h
  omega

theorem conjTime_mono (N : ℕ) {s s' : ℕ} (h : s ≤ s') :
    ConjGensW.time N s ≤ ConjGensW.time N s' := by
  unfold ConjGensW.time
  have := Nat.mul_le_mul_right (18 * N + 40) h
  omega

set_option maxHeartbeats 1000000 in
/-- **Relabeling one coset node.** -/
theorem coset_exec {w : ℕ} (x : Data 96) {N F s : ℕ} {φ : Equiv.Perm (Fin N)} {b : Coset N}
    (hF : x.regs frontier = F) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hthree : x.regs three = 3)
    (hφ : PermAt w x.mem (x.regs pphi) φ F) (hφi : PermAt w x.mem (x.regs phii) φ⁻¹ F)
    (ha : HFObjAt w x.mem (x.regs a) (cosetNode b) F) (hs : b.2.length ≤ s)
    (hfit : Fits w (F + cosetAlloc N s)) :
    ∃ y, ExecWithin w cosetCode x y (cosetTime N s) ∧
      HFObjAt w y.mem (y.regs rr) (cosetNode (relabelCoset φ b)) (y.regs frontier) ∧
      F ≤ y.regs rr ∧ y.regs frontier ≤ F + cosetAlloc N s ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ i : Fin 96, i.val < 64 → i ≠ t → i ≠ rho → i ≠ lst → i ≠ rr → i ≠ frontier →
        y.regs i = x.regs i := by
  obtain ⟨ha2, -, hρ, hS⟩ := hfObjAt_cosetNode_iff.1 ha
  obtain ⟨A, hA⟩ : ∃ A, x.regs a = A := ⟨_, rfl⟩
  rw [hA] at ha2 hρ hS
  have hal : cosetAlloc N s = (N + 1) + ConjGensW.alloc N s + 3 := rfl
  have hCA := conjAlloc_mono N hs
  have hMA : PermMul.alloc N = N + 1 := rfl
  have f1 : Fits w (A + 1) := hfit.of_le (by omega)
  have f2 : Fits w (A + 2) := hfit.of_le (by omega)
  unfold cosetCode
  wram_exec [hA, hone, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PermMul.exec (x₁.comap bank12) (N := N) (σ := b.1) (τ := φ⁻¹) (f := F)
      (by show x₁.regs mFr = F; subst hx₁; wram_simp)
      (by show PermAt w x₁.mem (x₁.regs mPa) b.1 F; rw [em₁]; subst hx₁; wram_simp; exact hρ)
      (by show PermAt w x₁.mem (x₁.regs mPb) φ⁻¹ F; rw [em₁]; subst hx₁; wram_simp; exact hφi)
      (hfit.of_le (by omega)))
    renamed bank12_injective with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin 96, i.val < 64 → z₁.regs i = x₁.regs i :=
    fun i hi => hframe₁ i fun j => bank12_ne j i hi
  have hres₁' : z₁.regs mRes = F := hres₁
  have hP₁r : PermAt w z₁.mem F (b.1 * φ⁻¹) (z₁.regs mFr) := hP₁
  have hfr₁e : z₁.regs mFr = F + (N + 1) := by
    have := hP₁r.1; have : z₁.regs mFr ≤ F + PermMul.alloc N := hfr₁; omega
  have hP₁' : PermAt w z₁.mem F (b.1 * φ⁻¹) (F + (N + 1)) := by rw [← hfr₁e]; exact hP₁r
  have m₁ : ∀ c < F, z₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have g₁ : ∀ i : Fin 96, i.val < 64 → i ≠ t → z₁.regs i = x.regs i := by
    intro i hi h₁
    have n₁ : i ≠ mPa := (bank12_ne _ i hi).symm
    have n₂ : i ≠ mPb := (bank12_ne _ i hi).symm
    have n₃ : i ≠ mFr := (bank12_ne _ i hi).symm
    rw [k₁ i hi]; subst hx₁; wram_simp
  have z₁a : z₁.regs a = A := by rw [g₁ a (by simp) (by simp), hA]
  have z₁two : z₁.regs two = 2 := by rw [g₁ two (by simp) (by simp), htwo]
  have hpS : z₁.mem (A + 2) = x.mem (A + 2) := m₁ _ (by omega)
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁ hP₁r
  wram_exec [hres₁', hfr₁e, z₁a, z₁two, hpS]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = z₁.mem := by subst hx₂; rfl
  have hmx₂ : ∀ c < F, x₂.mem c = x.mem c := fun c hc => by rw [em₂, m₁ c hc]
  wram_call (ConjGensW.exec (x₂.comap bank) (N := N) (f := F + (N + 1)) (X := b.2) (h := φ)
      (by show x₂.regs gFr = F + (N + 1); subst hx₂; wram_simp)
      (by show PermAt w x₂.mem (x₂.regs gPh) φ (F + (N + 1))
          have e : x₂.regs gPh = x.regs pphi := by
            subst hx₂; wram_simp; rw [g₁ pphi (by simp) (by simp)]
          rw [e]; exact (hφ.mono_mem hmx₂).mono (by omega))
      (by show PermAt w x₂.mem (x₂.regs gPhi) φ⁻¹ (F + (N + 1))
          have e : x₂.regs gPhi = x.regs phii := by
            subst hx₂; wram_simp; rw [g₁ phii (by simp) (by simp)]
          rw [e]; exact (hφi.mono_mem hmx₂).mono (by omega))
      (by show PermListAt w x₂.mem (x₂.regs gPx) b.2 (F + (N + 1))
          have e : x₂.regs gPx = x.mem (A + 2) := by subst hx₂; wram_simp
          rw [e]; exact (hS.mono_mem hmx₂).mono (by omega))
      (hfit.of_le (by omega)))
    renamed bank_injective with z₂ ⟨⟨hres₂, hL₂, hfr₂, hmem₂, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ i : Fin 96, i.val < 64 → z₂.regs i = x₂.regs i :=
    fun i hi => hframe₂ i fun j => bank_ne j i hi
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, F + (N + 1) + ConjGensW.alloc N b.2.length = F₂ := ⟨_, rfl⟩
  have hres₂' : z₂.regs gRes = F + (N + 1) := hres₂
  have hfr₂' : z₂.regs gFr = F₂ := by rw [← hF₂]; exact hfr₂
  have hL₂' : PermListAt w z₂.mem (F + (N + 1)) (b.2.map fun s => φ * s * φ⁻¹) F₂ := by
    rw [← hfr₂']; exact hL₂
  have m₂ : ∀ c < F + (N + 1), z₂.mem c = z₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hP₂ : PermAt w z₂.mem F (b.1 * φ⁻¹) F₂ := (hP₁'.mono_mem m₂).mono (by omega)
  have g₂ : ∀ i : Fin 96, i.val < 64 → i ≠ t → i ≠ rho → i ≠ frontier →
      z₂.regs i = x.regs i := by
    intro i hi h₁ h₂ h₃
    have n₁ : i ≠ gPh := (bank_ne _ i hi).symm
    have n₂ : i ≠ gPhi := (bank_ne _ i hi).symm
    have n₃ : i ≠ gPx := (bank_ne _ i hi).symm
    have n₄ : i ≠ gFr := (bank_ne _ i hi).symm
    rw [k₂ i hi]; subst hx₂; wram_simp; exact g₁ i hi h₁
  have z₂rho : z₂.regs rho = F := by rw [k₂ rho (by simp)]; subst hx₂; wram_simp
  have z₂one : z₂.regs one = 1 := by
    rw [g₂ one (by simp) (by simp) (by simp) (by simp), hone]
  have z₂two : z₂.regs two = 2 := by
    rw [g₂ two (by simp) (by simp) (by simp) (by simp), htwo]
  have z₂three : z₂.regs three = 3 := by
    rw [g₂ three (by simp) (by simp) (by simp) (by simp), hthree]
  have hT := conjTime_mono N hs
  have f3 : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have f4 : Fits w (F₂ + 2) := hfit.of_le (by omega)
  have f5 : Fits w (F₂ + 3) := hfit.of_le (by omega)
  have fF : Fits w F₂ := hfit.of_le (by omega)
  have fl : Fits w (F + (N + 1)) := hfit.of_le (by omega)
  clear hframe₂ hmem₂ hL₂ hfr₂ hres₂
  wram_exec [hres₂', hfr₂', z₂rho, z₂one, z₂two, z₂three]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun i hi h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · unfold cosetTime; omega
  · wram_simp
    rw [hfObjAt_cosetNode_iff]
    refine ⟨by omega, by simp, ?_, ?_⟩
    · simp only [relabelCoset]
      rw [Function.update_of_ne (show F₂ + 1 ≠ F₂ + 2 by omega), Function.update_self]
      refine (hP₂.mono_mem fun c hc => ?_).mono (by omega)
      simp only [Function.update_apply]
      split_ifs <;> omega
    · simp only [relabelCoset]
      rw [Function.update_self]
      refine (hL₂'.mono_mem fun c hc => ?_).mono (by omega)
      simp only [Function.update_apply]
      split_ifs <;> omega
  · wram_simp
    rw [m₂ c (by omega), m₁ c hc]
  · wram_simp
    exact g₂ i hi h₁ h₂ h₅

/-! #### One cell -/

/-- Coset `aj` of the input cell at `q`: relabel it and store the pointer in the reserved cell. -/
def cellBody : Code .standard 96 := ram[
  t ← q + two; t ← t + aj; a ← *t;
  ⟪cosetCode⟫;
  t ← sb + aj; *t ← rr;
  aj ← aj + one ]

/-- All cosets of the cell. -/
def cellLoop : Code .standard 96 := .loop (.lt aj na) cellBody

/-- **One cell** at `q`: the new set node `[3, n, →…]` at the frontier (in `sn`), its pointer cells
filled with the sentinel, then every coset relabeled. -/
def cellCode : Code .standard 96 := ram[
  t ← q + one; na ← *t;
  sn ← frontier; *sn ← three; t ← sn + one; *t ← na; sb ← sn + two; t ← sb + na; frontier ← t;
  k ← #0; ⟪CanonTransW.fill t sb k na vv one⟫;
  aj ← #0; ⟪cellLoop⟫ ]

/-- The cells of one cell of at most `na` cosets with at most `s` generators of degree `N`. -/
def cellAlloc (N s na : ℕ) : ℕ := na + 2 + na * cosetAlloc N s

/-- The instructions of one cell. -/
def cellTime (N s na : ℕ) : ℕ := na * (cosetTime N s + 12) + 5 * na + 24

/-- The invariant of the coset loop after `j` cosets, from the state `y₀` at its start. -/
def AInv (w : ℕ) (y₀ : Data 96) {N : ℕ} (φ : Equiv.Perm (Fin N)) (cs : List (Coset N))
    (SN A : ℕ) (j : ℕ) (y : Data 96) : Prop :=
  (∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier → r ≠ a →
      r ≠ aj → y.regs r = y₀.regs r) ∧
    SN + 2 + cs.length ≤ y.regs frontier ∧ y.regs frontier ≤ SN + 2 + cs.length + j * A ∧
    (∀ c < SN + 2, y.mem c = y₀.mem c) ∧
    (∀ j' (hj' : j' < cs.length), j' < j →
      HFObjAt w y.mem (y.mem (SN + 2 + j')) (cosetNode (relabelCoset φ cs[j'])) (y.regs frontier)) ∧
    (∀ j', j ≤ j' → j' < cs.length → y.mem (SN + 2 + j') = 2 ^ w - 1)

set_option maxHeartbeats 1000000 in
theorem cell_step {w : ℕ} {y₀ : Data 96} {N F₀ s SN Q : ℕ} {φ : Equiv.Perm (Fin N)}
    {cs : List (Coset N)}
    (hq : y₀.regs q = Q) (hcs : HFObjAt w y₀.mem Q (cellNode cs) F₀) (hF₀ : F₀ ≤ SN)
    (hφ : PermAt w y₀.mem (y₀.regs pphi) φ F₀) (hφi : PermAt w y₀.mem (y₀.regs phii) φ⁻¹ F₀)
    (hsb : y₀.regs sb = SN + 2) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hthree : y₀.regs three = 3) (hs : ∀ b ∈ cs, b.2.length ≤ s)
    (h3 : 3 < 2 ^ w - 1) (hN : N < 2 ^ w - 1)
    (hfit : Fits w (SN + 2 + cs.length + cs.length * cosetAlloc N s))
    (y : Data 96) (hy : AInv w y₀ φ cs SN (cosetAlloc N s) (y.regs aj) y)
    (hlt : y.regs aj < cs.length) :
    ∃ z, ExecWithin w cellBody y z (cosetTime N s + 10) ∧
      AInv w y₀ φ cs SN (cosetAlloc N s) (y.regs aj + 1) z ∧ z.regs aj = y.regs aj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs aj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ykeep, ylo, yhi, ymem, ydone, ysent⟩ := hy
  obtain ⟨Fc, hFc⟩ : ∃ Fc, y.regs frontier = Fc := ⟨_, rfl⟩
  rw [hFc] at ylo yhi ydone
  obtain ⟨hcs1, -, -, hcs2⟩ := hfObjAt_cellNode_iff.1 hcs
  set A := cosetAlloc N s with hA
  have hjA : (j + 1) * A ≤ cs.length * A := Nat.mul_le_mul_right A (by omega)
  have hjA' : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have yq : y.regs q = Q := by
    rw [ykeep q (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hq]
  have ysb : y.regs sb = SN + 2 := by
    rw [ykeep sb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hsb]
  have ytwo : y.regs two = 2 := by
    rw [ykeep two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      htwo]
  have hpa : y.mem (Q + 2 + j) = y₀.mem (Q + 2 + j) := ymem _ (by omega)
  have f1 : Fits w (Q + 2) := hfit.of_le (by omega)
  have f2 : Fits w (Q + 2 + j) := hfit.of_le (by omega)
  have f3 : Fits w (SN + 2 + j) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold cellBody
  wram_exec [yq, ytwo, hj, hpa]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ a → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂; subst hx₁; wram_simp
  have hm₀ : ∀ c < F₀, x₁.mem c = y₀.mem c := fun c hc => by rw [em₁, ymem c (by omega)]
  wram_call (coset_exec x₁ (N := N) (F := Fc) (s := s) (φ := φ) (b := cs[j])
      (by rw [g₁ frontier (by simp) (by simp) (by simp), hFc])
      (by rw [g₁ one (by simp) (by simp) (by simp),
          ykeep one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
          hone])
      (by rw [g₁ two (by simp) (by simp) (by simp), ytwo])
      (by rw [g₁ three (by simp) (by simp) (by simp),
          ykeep three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp), hthree])
      (by rw [g₁ pphi (by simp) (by simp) (by simp),
          ykeep pphi (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]
          exact (hφ.mono_mem hm₀).mono (by omega))
      (by rw [g₁ phii (by simp) (by simp) (by simp),
          ykeep phii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp)]
          exact (hφi.mono_mem hm₀).mono (by omega))
      (by have e : x₁.regs a = y₀.mem (Q + 2 + j) := by subst hx₁; wram_simp
          rw [e]; exact CanonTransW.hfObjAt_mono ((hcs2 j hlt).mono_mem hm₀) (by omega))
      (hs _ (List.getElem_mem hlt)) (hfit.of_le (by omega)))
    with z₁ ⟨hP₁, hrr₁, hfr₁, hmem₁, hkeep₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, z₁.regs frontier = F₁ := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, z₁.regs rr = R₁ := ⟨_, rfl⟩
  rw [hF₁, hR₁] at hP₁
  rw [hR₁] at hrr₁
  rw [hF₁] at hfr₁
  have hm₁ : ∀ c < Fc, z₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have k₁ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier →
      r ≠ a → z₁.regs r = y.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hkeep₁ r hr h₁ h₂ h₃ h₄ h₅, g₁ r hr h₁ h₆]
  have z₁sb : z₁.regs sb = SN + 2 := by
    rw [k₁ sb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ysb]
  have z₁aj : z₁.regs aj = j := by
    rw [k₁ aj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hj]
  have z₁one : z₁.regs one = 1 := by
    rw [k₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      ykeep one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      hone]
  have hsj : z₁.mem (SN + 2 + j) = 2 ^ w - 1 := by
    rw [hm₁ _ (by omega)]; exact ysent j le_rfl hlt
  have hFF : Fits w F₁ := hfit.of_le (by omega)
  have hR₁F₁ := CanonTransW.hfObjAt_addr_lt hP₁
  have hcg := CanonTransW.update_of_sent (v := R₁) hsj
  clear hkeep₁ hmem₁
  wram_exec [z₁sb, z₁aj, hR₁, z₁one]
  refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, by wram_simp [hF₁]; omega,
    by wram_simp [hF₁]; rw [hjA']; omega, fun c hc => ?_, fun j' hj' hjj => ?_, fun j' hjj hj' => ?_⟩,
    by wram_simp⟩
  · wram_simp
    rw [k₁ r hr h₁ h₂ h₃ h₄ h₅ h₆, ykeep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇]
  · wram_simp
    rw [hm₁ c (by omega), ymem c hc]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hjj with hjj | rfl
    · wram_simp
      rw [hm₁ _ (by omega), hF₁]
      exact CanonTransW.hfObjAt_congr_sent hFF h3 hN
        (CanonTransW.hfObjAt_mono ((ydone j' hj' hjj).mono_mem hm₁) (by omega)) hcg
    · wram_simp
      rw [hF₁]
      exact CanonTransW.hfObjAt_congr_sent hFF h3 hN hP₁ hcg
  · wram_simp
    rw [hm₁ _ (by omega)]
    exact ysent j' (by omega) hj'

set_option maxHeartbeats 2000000 in
/-- **Relabeling one cell.** The new set node is at the initial frontier `F`. -/
theorem cell_exec {w : ℕ} (x : Data 96) {N F₀ F s nA : ℕ} {φ : Equiv.Perm (Fin N)}
    {cs : List (Coset N)}
    (hF : x.regs frontier = F) (hF₀ : F₀ ≤ F)
    (hcs : HFObjAt w x.mem (x.regs q) (cellNode cs) F₀)
    (hφ : PermAt w x.mem (x.regs pphi) φ F₀) (hφi : PermAt w x.mem (x.regs phii) φ⁻¹ F₀)
    (hone : x.regs one = 1) (htwo : x.regs two = 2) (hthree : x.regs three = 3)
    (hvv : x.regs vv = 2 ^ w - 1) (hs : ∀ b ∈ cs, b.2.length ≤ s) (hna : cs.length ≤ nA)
    (h3 : 3 < 2 ^ w - 1) (hN : N < 2 ^ w - 1)
    (hfit : Fits w (F + cellAlloc N s nA)) :
    ∃ y, ExecWithin w cellCode x y (cellTime N s nA) ∧
      HFObjAt w y.mem F (cellNode (cs.map (relabelCoset φ))) (y.regs frontier) ∧
      y.regs sn = F ∧ F ≤ y.regs frontier ∧ y.regs frontier ≤ F + cellAlloc N s nA ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier → r ≠ a →
        r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → y.regs r = x.regs r := by
  obtain ⟨hcs1, -, hcslen, -⟩ := hfObjAt_cellNode_iff.1 hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, x.regs q = Q := ⟨_, rfl⟩
  rw [hQ] at hcs1 hcslen hcs
  have hal : cellAlloc N s nA = nA + 2 + nA * cosetAlloc N s := rfl
  have hLA : cs.length * cosetAlloc N s ≤ nA * cosetAlloc N s := Nat.mul_le_mul_right _ hna
  have f1 : Fits w (Q + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 2) := hfit.of_le (by omega)
  have f4 : Fits w (F + 2 + cs.length) := hfit.of_le (by omega)
  unfold cellCode
  wram_exec [hQ, hcslen, hF, hthree, hone, htwo]
  refine WP.name fun x₁ hx₁ => ?_
  have x₁sb : x₁.regs sb = F + 2 := by subst hx₁; wram_simp
  have x₁vv : x₁.regs vv = 2 ^ w - 1 := by subst hx₁; wram_simp [hvv]
  have x₁na : x₁.regs na = cs.length := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp [hone]
  have x₁k : x₁.regs k = 0 := by subst hx₁; wram_simp
  have em₁ : ∀ c, x₁.mem c = Function.update (Function.update x.mem F 3) (F + 1) cs.length c := by
    intro c; subst hx₁; rfl
  have g₁ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ na → r ≠ sn → r ≠ sb → r ≠ frontier →
      r ≠ k → x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆; subst hx₁; wram_simp
  obtain ⟨y₂, hy₂, hfill, hfout, hfregs, -⟩ :=
    CanonTransW.fill_exec (t := t) (base := sb) (k := k) (n := na) (v := vv) (one := one)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) x₁ x₁sb x₁vv x₁na x₁one x₁k f4
  refine WP.of_execWithin hy₂ ?_
  wram_exec
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have r₃ : ∀ r : Fin 96, r ≠ t → r ≠ k → r ≠ aj → x₃.regs r = x₁.regs r := by
    intro r h₁ h₂ h₃
    rw [← hfregs r h₁ h₂]; subst hx₃; wram_simp
  have x₃aj : x₃.regs aj = 0 := by subst hx₃; wram_simp
  have hm₃ : ∀ c < F, x₃.mem c = x.mem c := by
    intro c hc
    rw [em₃, hfout c (Or.inl (by omega)), em₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have x₃F : x₃.mem F = 3 := by
    rw [em₃, hfout F (Or.inl (by omega)), em₁, Function.update_of_ne (by omega),
      Function.update_self]
  have x₃F1 : x₃.mem (F + 1) = cs.length := by
    rw [em₃, hfout (F + 1) (Or.inl (by omega)), em₁, Function.update_self]
  have x₃fr : x₃.regs frontier = F + 2 + cs.length := by
    rw [r₃ frontier (by decide) (by decide) (by decide)]; subst hx₁; wram_simp
  have hA₀ : AInv w x₃ φ cs F (cosetAlloc N s) (x₃.regs aj) x₃ := by
    rw [x₃aj]
    refine ⟨fun r _ _ _ _ _ _ _ _ => rfl, by rw [x₃fr], by rw [x₃fr]; omega, fun c _ => rfl,
      fun j' _ hj' => absurd hj' (Nat.not_lt_zero _), fun j' _ hj' => ?_⟩
    rw [em₃, hfill j' hj']
  have x₃q : x₃.regs q = Q := by
    rw [r₃ q (by decide) (by decide) (by decide), g₁ q (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hQ]
  obtain ⟨y₄, hy₄, ⟨y₄keep, y₄lo, y₄hi, y₄mem, y₄done, -⟩, -⟩ :=
    ExecWithin.loop_count (index := aj) (limit := na) (body := cellBody) (N := cs.length)
      (T := cosetTime N s + 10) (AInv w x₃ φ cs F (cosetAlloc N s))
      (fun z hz => by
        rw [hz.1 na (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), r₃ na (by decide) (by decide) (by decide), x₁na])
      (cell_step (y₀ := x₃) (F₀ := F₀) (s := s) (SN := F) (Q := Q) x₃q
        (hcs.mono_mem fun c hc => hm₃ c (by omega)) hF₀
        (by rw [r₃ pphi (by decide) (by decide) (by decide), g₁ pphi (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp)]
            exact hφ.mono_mem fun c hc => hm₃ c (by omega))
        (by rw [r₃ phii (by decide) (by decide) (by decide), g₁ phii (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp)]
            exact hφi.mono_mem fun c hc => hm₃ c (by omega))
        (by rw [r₃ sb (by decide) (by decide) (by decide), x₁sb])
        (by rw [r₃ one (by decide) (by decide) (by decide), x₁one])
        (by rw [r₃ two (by decide) (by decide) (by decide), g₁ two (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp), htwo])
        (by rw [r₃ three (by decide) (by decide) (by decide), g₁ three (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp), hthree])
        hs h3 hN (hfit.of_le (by omega)))
      (by rw [x₃aj]; exact Nat.zero_le _) hA₀
  rw [x₃aj, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  have hT : cs.length * (cosetTime N s + 10 + 2) ≤ nA * (cosetTime N s + 12) :=
    Nat.mul_le_mul hna le_rfl
  refine ⟨by unfold cellTime; omega, ?_, ?_, by omega, by rw [hal]; omega, fun c hc => ?_,
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_⟩
  · rw [hfObjAt_cellNode_iff]
    refine ⟨by rw [List.length_map]; omega, by rw [y₄mem F (by omega), x₃F],
      by rw [y₄mem (F + 1) (by omega), x₃F1, List.length_map], fun j hj => ?_⟩
    have hj' : j < cs.length := by rwa [List.length_map] at hj
    rw [List.getElem_map]
    exact y₄done j hj' hj'
  · rw [y₄keep sn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₃ sn (by decide) (by decide) (by decide)]
    subst hx₁; wram_simp [hF]
  · rw [y₄mem c (by omega), hm₃ c hc]
  · rw [y₄keep r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇, r₃ r h₁ h₁₁ h₇, g₁ r hr h₁ h₈ h₉ h₁₀ h₅ h₁₁]

/-! #### The whole object -/

/-- Cell `ci` of the input object: relabel it and store the pointer in the reserved cell. -/
def tupleBody : Code .standard 96 := ram[
  t ← pE + two; t ← t + ci; q ← *t;
  ⟪cellCode⟫;
  t ← tb + ci; *t ← sn;
  ci ← ci + one ]

/-- All cells. -/
def tupleLoop : Code .standard 96 := .loop (.lt ci ncl) tupleBody

/-- **`relabelObj φ E`** for `E` of the encoding shape at `pE`: `φ⁻¹` (`PermInv`), the new tuple node
`[2, |cells| + 1, →…]` with sentinel-filled pointer cells, every cell (`cellCode`), and the final
coset (`cosetCode`). -/
def program : Code .standard 96 := ram[
  one ← #1; two ← #2; three ← #3;
  iPa ← pphi; iFr ← frontier; ⟪invCode⟫; phii ← iRes; frontier ← iFr;
  t ← pE + one; len ← *t; ncl ← len - one;
  tn ← frontier; *tn ← two; t ← tn + one; *t ← len; tb ← tn + two; t ← tb + len; frontier ← t;
  k ← #0; ⟪CanonTransW.fill t tb k len vv one⟫;
  ci ← #0; ⟪tupleLoop⟫;
  t ← pE + two; t ← t + ncl; a ← *t; ⟪cosetCode⟫;
  t ← tb + ncl; *t ← rr;
  res ← tn ]

/-- The cells allocated, for at most `nc` cells of at most `nA` cosets with at most `s` generators
each (and at most `s` in the final coset), of degree `N`. -/
def alloc (N s nc nA : ℕ) : ℕ := (N + 1) + (nc + 3) + nc * cellAlloc N s nA + cosetAlloc N s

/-- The instruction bound. -/
def time (N s nc nA : ℕ) : ℕ :=
  nc * (cellTime N s nA + 10) + cosetTime N s + 7 * N + 5 * nc + 60

/-- The invariant of the cell loop after `i` cells, from the state `y₀` at its start. -/
def TInv (w : ℕ) (y₀ : Data 96) {N : ℕ} (φ : Equiv.Perm (Fin N))
    (cells : List (List (Coset N))) (TN B : ℕ) (i : ℕ) (y : Data 96) : Prop :=
  (∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier → r ≠ a →
      r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → r ≠ q → r ≠ ci → y.regs r = y₀.regs r) ∧
    TN + 2 + (cells.length + 1) ≤ y.regs frontier ∧
    y.regs frontier ≤ TN + 2 + (cells.length + 1) + i * B ∧
    (∀ c < TN + 2, y.mem c = y₀.mem c) ∧
    (∀ i' (hi' : i' < cells.length), i' < i →
      HFObjAt w y.mem (y.mem (TN + 2 + i')) (cellNode (cells[i'].map (relabelCoset φ)))
        (y.regs frontier)) ∧
    (∀ i', i ≤ i' → i' < cells.length + 1 → y.mem (TN + 2 + i') = 2 ^ w - 1)

set_option maxHeartbeats 2000000 in
theorem tuple_step {w : ℕ} {y₀ : Data 96} {N F₀ s nA TN P : ℕ} {φ : Equiv.Perm (Fin N)}
    {cells : List (List (Coset N))}
    (hpE : y₀.regs pE = P)
    (hcells : ∀ (i : ℕ) (hi : i < cells.length), HFObjAt w y₀.mem (y₀.mem (P + 2 + i))
      (cellNode cells[i]) F₀)
    (hPlt : P + 2 + cells.length < F₀) (hF₀ : F₀ ≤ TN)
    (hφ : PermAt w y₀.mem (y₀.regs pphi) φ F₀) (hφi : PermAt w y₀.mem (y₀.regs phii) φ⁻¹ F₀)
    (htb : y₀.regs tb = TN + 2) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2)
    (hthree : y₀.regs three = 3) (hvv : y₀.regs vv = 2 ^ w - 1)
    (hna : ∀ c ∈ cells, c.length ≤ nA) (hs : ∀ c ∈ cells, ∀ b ∈ c, b.2.length ≤ s)
    (h3 : 3 < 2 ^ w - 1) (hN : N < 2 ^ w - 1)
    (hfit : Fits w (TN + 2 + (cells.length + 1) + cells.length * cellAlloc N s nA))
    (y : Data 96) (hy : TInv w y₀ φ cells TN (cellAlloc N s nA) (y.regs ci) y)
    (hlt : y.regs ci < cells.length) :
    ∃ z, ExecWithin w tupleBody y z (cellTime N s nA + 8) ∧
      TInv w y₀ φ cells TN (cellAlloc N s nA) (y.regs ci + 1) z ∧ z.regs ci = y.regs ci + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ci = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨ykeep, ylo, yhi, ymem, ydone, ysent⟩ := hy
  obtain ⟨Fc, hFc⟩ : ∃ Fc, y.regs frontier = Fc := ⟨_, rfl⟩
  rw [hFc] at ylo yhi ydone
  have hiB : (i + 1) * cellAlloc N s nA ≤ cells.length * cellAlloc N s nA :=
    Nat.mul_le_mul_right _ (by omega)
  have hiB' : (i + 1) * cellAlloc N s nA = i * cellAlloc N s nA + cellAlloc N s nA :=
    Nat.succ_mul _ _
  have yk : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier →
      r ≠ a → r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → r ≠ q → r ≠ ci →
      y.regs r = y₀.regs r := ykeep
  have ypE : y.regs pE = P := by
    rw [yk pE (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpE]
  have ytwo : y.regs two = 2 := by
    rw [yk two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htwo]
  have ytb : y.regs tb = TN + 2 := by
    rw [yk tb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htb]
  have hpc : y.mem (P + 2 + i) = y₀.mem (P + 2 + i) := ymem _ (by omega)
  have f1 : Fits w (P + 2) := hfit.of_le (by omega)
  have f2 : Fits w (P + 2 + i) := hfit.of_le (by omega)
  have f3 : Fits w (TN + 2 + i) := hfit.of_le (by omega)
  have f4 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold tupleBody
  wram_exec [ypE, ytwo, hi, hpc]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ q → x₁.regs r = y.regs r := by
    intro r hr h₁ h₂; subst hx₁; wram_simp
  have hm₀ : ∀ c < F₀, x₁.mem c = y₀.mem c := fun c hc => by rw [em₁, ymem c (by omega)]
  have gk : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier →
      r ≠ a → r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → r ≠ q → r ≠ ci →
      x₁.regs r = y₀.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => by
    rw [g₁ r hr h₁ h₁₂, yk r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃]
  wram_call (cell_exec x₁ (N := N) (F₀ := F₀) (F := Fc) (s := s) (nA := nA) (φ := φ)
      (cs := cells[i])
      (by rw [g₁ frontier (by simp) (by simp) (by simp), hFc]) (by omega)
      (by have e : x₁.regs q = y₀.mem (P + 2 + i) := by subst hx₁; wram_simp
          rw [e]; exact (hcells i hlt).mono_mem hm₀)
      (by rw [gk pphi (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact hφ.mono_mem hm₀)
      (by rw [gk phii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact hφi.mono_mem hm₀)
      (by rw [gk one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone])
      (by rw [gk two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htwo])
      (by rw [gk three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hthree])
      (by rw [gk vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hvv])
      (hs _ (List.getElem_mem hlt)) (hna _ (List.getElem_mem hlt)) h3 hN
      (hfit.of_le (by omega)))
    with z₁ ⟨hP₁, hsn₁, hlo₁, hfr₁, hmem₁, hkeep₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, z₁.regs frontier = F₁ := ⟨_, rfl⟩
  rw [hF₁] at hP₁ hlo₁ hfr₁
  have hm₁ : ∀ c < Fc, z₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have k₁ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier →
      r ≠ a → r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → r ≠ q → z₁.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
      rw [hkeep₁ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁, g₁ r hr h₁ h₁₂]
  have z₁tb : z₁.regs tb = TN + 2 := by
    rw [k₁ tb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), ytb]
  have z₁ci : z₁.regs ci = i := by
    rw [k₁ ci (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), hi]
  have z₁one : z₁.regs one = 1 := by
    rw [k₁ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp),
      yk one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hone]
  have hsi : z₁.mem (TN + 2 + i) = 2 ^ w - 1 := by
    rw [hm₁ _ (by omega)]; exact ysent i le_rfl (by omega)
  have hFF : Fits w F₁ := hfit.of_le (by omega)
  have hcg := CanonTransW.update_of_sent (v := Fc) hsi
  clear hkeep₁ hmem₁
  wram_exec [z₁tb, z₁ci, hsn₁, z₁one]
  refine ⟨⟨fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => ?_,
    by wram_simp [hF₁]; omega, by wram_simp [hF₁]; rw [hiB']; omega, fun c hc => ?_,
    fun i' hi' hii => ?_, fun i' hii hi' => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [k₁ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂,
      yk r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃]
  · wram_simp
    rw [hm₁ c (by omega), ymem c hc]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hii with hii | rfl
    · wram_simp
      rw [hm₁ _ (by omega), hF₁]
      exact CanonTransW.hfObjAt_congr_sent hFF h3 hN
        (CanonTransW.hfObjAt_mono ((ydone i' hi' hii).mono_mem hm₁) (by omega)) hcg
    · wram_simp
      rw [hF₁]
      exact CanonTransW.hfObjAt_congr_sent hFF h3 hN hP₁ hcg
  · wram_simp
    rw [hm₁ _ (by omega)]
    exact ysent i' (by omega) hi'

set_option maxHeartbeats 4000000 in
/-- **Relabeling an object of the encoding shape on the word RAM** (refines `relabelObj φ` on
`encNode cells ρ S`, hence `canonForm` when `φ` is the canonical labeling). With the object at `pE`
(`HFObjAt`) and `φ` at `pphi` (`PermAt`, degree `N`) below the frontier `F`, the sentinel
`2^w - 1` in `vv`, at most `nc` cells of at most `nA` cosets, at most `s` generators per coset
(including the final one), and `F + alloc N s nc nA` fitting a word, the program writes
`relabelObj φ (encNode cells ρ S)` (`HFObjAt`; all nodes fresh) and leaves its address in `res`,
within `time N s nc nA` instructions: `φ⁻¹` (`PermInv`), then per coset `ρ φ⁻¹` (`PermMul`) and
`φ S φ⁻¹` (`ConjGensW`). The tuple and set nodes are reserved before their entries and filled with
the sentinel (`hfObjAt_congr_sent`). New cells lie in `[F, frontier)`; memory below `F` and the
registers `pE`, `pphi`, `vv` are unchanged. -/
theorem exec {w : ℕ} (x : Data 96) {N F s nc nA : ℕ} {φ : Equiv.Perm (Fin N)}
    {cells : List (List (Coset N))} {ρ : Equiv.Perm (Fin N)} {S : List (Equiv.Perm (Fin N))}
    (hF : x.regs frontier = F) (hvv : x.regs vv = 2 ^ w - 1)
    (hE : HFObjAt w x.mem (x.regs pE) (encNode cells ρ S) F)
    (hφ : PermAt w x.mem (x.regs pphi) φ F)
    (hnc : cells.length ≤ nc) (hna : ∀ c ∈ cells, c.length ≤ nA)
    (hs : ∀ c ∈ cells, ∀ b ∈ c, b.2.length ≤ s) (hS : S.length ≤ s)
    (hfit : Fits w (F + alloc N s nc nA)) :
    ∃ y, ExecWithin w program x y (time N s nc nA) ∧
      HFObjAt w y.mem (y.regs res) (relabelObj φ (encNode cells ρ S)) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc N s nc nA ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      y.regs pE = x.regs pE ∧ y.regs pphi = x.regs pphi ∧ y.regs vv = x.regs vv := by
  obtain ⟨hPlt, -, hlen, hcl, hlast⟩ := hfObjAt_encNode_iff.1 hE
  obtain ⟨P, hP⟩ : ∃ P, x.regs pE = P := ⟨_, rfl⟩
  rw [hP] at hPlt hlen hcl hlast
  have hal : alloc N s nc nA = (N + 1) + (nc + 3) + nc * cellAlloc N s nA + cosetAlloc N s := rfl
  have hIA : PermInv.alloc N = N + 1 := rfl
  have hIT : PermInv.time N = 7 * N + 10 := rfl
  have hcB : cells.length * cellAlloc N s nA ≤ nc * cellAlloc N s nA :=
    Nat.mul_le_mul_right _ hnc
  have hFw : F + alloc N s nc nA < 2 ^ w := hfit
  have h3 : 3 < 2 ^ w - 1 := by omega
  have hN : N < 2 ^ w - 1 := by omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h3' : Fits w 3 := hfit.of_le (by omega)
  unfold program
  wram_exec [hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PermInv.exec (x₁.comap bank12) (N := N) (σ := φ) (f := F)
      (by show x₁.regs iFr = F; subst hx₁; wram_simp [hF])
      (by show PermAt w x₁.mem (x₁.regs iPa) φ F; rw [em₁]; subst hx₁; wram_simp; exact hφ)
      (hfit.of_le (by omega)))
    renamed bank12_injective with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ i : Fin 96, i.val < 64 → z₁.regs i = x₁.regs i :=
    fun i hi => hframe₁ i fun j => bank12_ne j i hi
  obtain ⟨TN, hTN⟩ : ∃ TN, F + (N + 1) = TN := ⟨_, rfl⟩
  have hres₁' : z₁.regs iRes = F := hres₁
  have hP₁r : PermAt w z₁.mem F φ⁻¹ (z₁.regs iFr) := hP₁
  have hfr₁e : z₁.regs iFr = TN := by
    have := hP₁r.1; have : z₁.regs iFr ≤ F + PermInv.alloc N := hfr₁; omega
  have hφi₁ : PermAt w z₁.mem F φ⁻¹ TN := by rw [← hfr₁e]; exact hP₁r
  have m₁ : ∀ c < F, z₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have g₁ : ∀ i : Fin 96, i.val < 64 → i ≠ one → i ≠ two → i ≠ three → z₁.regs i = x.regs i := by
    intro i hi h₁ h₂ h₃
    have n₁ : i ≠ iPa := (bank12_ne _ i hi).symm
    have n₂ : i ≠ iFr := (bank12_ne _ i hi).symm
    rw [k₁ i hi]; subst hx₁; wram_simp
  have z₁pE : z₁.regs pE = P := by rw [g₁ pE (by simp) (by simp) (by simp) (by simp), hP]
  have z₁one : z₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hx₁; wram_simp
  have z₁two : z₁.regs two = 2 := by rw [k₁ two (by simp)]; subst hx₁; wram_simp
  have z₁three : z₁.regs three = 3 := by rw [k₁ three (by simp)]; subst hx₁; wram_simp
  have hlen₁ : z₁.mem (P + 1) = cells.length + 1 := by rw [m₁ _ (by omega), hlen]
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have f2 : Fits w (TN + 1) := hfit.of_le (by omega)
  have f3 : Fits w (TN + 2) := hfit.of_le (by omega)
  have f4 : Fits w (TN + 2 + (cells.length + 1)) := hfit.of_le (by omega)
  have f5 : Fits w (cells.length + 1) := hfit.of_le (by omega)
  clear hframe₁ hmem₁ hP₁ hfr₁ hres₁ hP₁r
  wram_exec [hres₁', hfr₁e, z₁pE, z₁one, z₁two, hlen₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : ∀ c, x₂.mem c =
      Function.update (Function.update z₁.mem TN 2) (TN + 1) (cells.length + 1) c := by
    intro c; subst hx₂; rfl
  have x₂tb : x₂.regs tb = TN + 2 := by subst hx₂; wram_simp
  have x₂vv : x₂.regs vv = 2 ^ w - 1 := by
    have n₁ : vv ≠ iPa := (bank12_ne _ vv (by simp)).symm
    have n₂ : vv ≠ iFr := (bank12_ne _ vv (by simp)).symm
    subst hx₂; wram_simp; rw [k₁ vv (by simp)]; subst hx₁; wram_simp [hvv]
  have x₂len : x₂.regs len = cells.length + 1 := by subst hx₂; wram_simp
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp [z₁one]
  have x₂k : x₂.regs k = 0 := by subst hx₂; wram_simp
  have g₂ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ len → r ≠ ncl → r ≠ tn → r ≠ tb →
      r ≠ frontier → r ≠ k → r ≠ phii → x₂.regs r = z₁.regs r := by
    intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; subst hx₂; wram_simp
  obtain ⟨y₃, hy₃, hfill, hfout, hfregs, -⟩ :=
    CanonTransW.fill_exec (t := t) (base := tb) (k := k) (n := len) (v := vv) (one := one)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) x₂ x₂tb x₂vv x₂len x₂one x₂k f4
  refine WP.of_execWithin hy₃ ?_
  wram_exec
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have r₄ : ∀ r : Fin 96, r ≠ t → r ≠ k → r ≠ ci → x₄.regs r = x₂.regs r := by
    intro r h₁ h₂ h₃
    rw [← hfregs r h₁ h₂]; subst hx₄; wram_simp
  have x₄ci : x₄.regs ci = 0 := by subst hx₄; wram_simp
  have hm₄ : ∀ c < TN, x₄.mem c = z₁.mem c := by
    intro c hc
    rw [em₄, hfout c (Or.inl (by omega)), em₂, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hm₄F : ∀ c < F, x₄.mem c = x.mem c := fun c hc => by rw [hm₄ c (by omega), m₁ c hc]
  have x₄TN : x₄.mem TN = 2 := by
    rw [em₄, hfout TN (Or.inl (by omega)), em₂, Function.update_of_ne (by omega),
      Function.update_self]
  have x₄TN1 : x₄.mem (TN + 1) = cells.length + 1 := by
    rw [em₄, hfout (TN + 1) (Or.inl (by omega)), em₂, Function.update_self]
  have x₄fr : x₄.regs frontier = TN + 2 + (cells.length + 1) := by
    rw [r₄ frontier (by decide) (by decide) (by decide)]; subst hx₂; wram_simp
  have hT₀ : TInv w x₄ φ cells TN (cellAlloc N s nA) (x₄.regs ci) x₄ := by
    rw [x₄ci]
    refine ⟨fun r _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, by rw [x₄fr], by rw [x₄fr]; omega,
      fun c _ => rfl, fun i' _ hi' => absurd hi' (Nat.not_lt_zero _), fun i' _ hi' => ?_⟩
    rw [em₄, hfill i' hi']
  have x₄reg : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ len → r ≠ ncl → r ≠ tn → r ≠ tb →
      r ≠ frontier → r ≠ k → r ≠ phii → r ≠ ci → r ≠ one → r ≠ two → r ≠ three →
      x₄.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
    rw [r₄ r h₁ h₇ h₉, g₂ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈, g₁ r hr h₁₀ h₁₁ h₁₂]
  have x₄pE : x₄.regs pE = P := by
    rw [x₄reg pE (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp), hP]
  have x₄phii : x₄.regs phii = F := by
    rw [r₄ phii (by decide) (by decide) (by decide)]; subst hx₂; wram_simp
  have x₄ncl : x₄.regs ncl = cells.length := by
    rw [r₄ ncl (by decide) (by decide) (by decide)]; subst hx₂; wram_simp
  have x₄one : x₄.regs one = 1 := by rw [r₄ one (by decide) (by decide) (by decide), x₂one]
  have x₄two : x₄.regs two = 2 := by
    rw [r₄ two (by decide) (by decide) (by decide), g₂ two (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), z₁two]
  have x₄three : x₄.regs three = 3 := by
    rw [r₄ three (by decide) (by decide) (by decide), g₂ three (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), z₁three]
  have x₄tb : x₄.regs tb = TN + 2 := by rw [r₄ tb (by decide) (by decide) (by decide), x₂tb]
  have x₄vv : x₄.regs vv = 2 ^ w - 1 := by rw [r₄ vv (by decide) (by decide) (by decide), x₂vv]
  have x₄pphi : x₄.regs pphi = x.regs pphi := by
    rw [x₄reg pphi (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  have hφ₄ : PermAt w x₄.mem (x₄.regs pphi) φ TN := by
    rw [x₄pphi]; exact (hφ.mono_mem hm₄F).mono (by omega)
  have hφi₄ : PermAt w x₄.mem (x₄.regs phii) φ⁻¹ TN := by
    rw [x₄phii]; exact hφi₁.mono_mem hm₄
  obtain ⟨y₅, hy₅, ⟨y₅keep, y₅lo, y₅hi, y₅mem, y₅done, y₅sent⟩, -⟩ :=
    ExecWithin.loop_count (index := ci) (limit := ncl) (body := tupleBody) (N := cells.length)
      (T := cellTime N s nA + 8) (TInv w x₄ φ cells TN (cellAlloc N s nA))
      (fun z hz => by
        rw [hz.1 ncl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄ncl])
      (tuple_step (y₀ := x₄) (F₀ := TN) (s := s) (nA := nA) (TN := TN) (P := P) x₄pE
        (fun i hi => by
          rw [hm₄F _ (by omega)]
          exact CanonTransW.hfObjAt_mono ((hcl i hi).mono_mem hm₄F) (by omega)) (by omega) le_rfl
        hφ₄ hφi₄ x₄tb x₄one x₄two x₄three x₄vv hna hs h3 hN (hfit.of_le (by omega)))
      (by rw [x₄ci]; exact Nat.zero_le _) hT₀
  rw [x₄ci, Nat.sub_zero] at hy₅
  refine WP.of_execWithin hy₅ ?_
  obtain ⟨F₅, hF₅⟩ : ∃ F₅, y₅.regs frontier = F₅ := ⟨_, rfl⟩
  rw [hF₅] at y₅lo y₅hi y₅done
  have y₅k : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier →
      r ≠ a → r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → r ≠ q → r ≠ ci →
      y₅.regs r = x₄.regs r := y₅keep
  have y₅pE : y₅.regs pE = P := by
    rw [y₅k pE (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄pE]
  have y₅two : y₅.regs two = 2 := by
    rw [y₅k two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄two]
  have y₅ncl : y₅.regs ncl = cells.length := by
    rw [y₅k ncl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄ncl]
  have hpl : y₅.mem (P + 2 + cells.length) = x.mem (P + 2 + cells.length) := by
    rw [y₅mem _ (by omega), hm₄F _ (by omega)]
  have fp1 : Fits w (P + 2) := hfit.of_le (by omega)
  have fp2 : Fits w (P + 2 + cells.length) := hfit.of_le (by omega)
  wram_exec [y₅pE, y₅two, y₅ncl, hpl]
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  have g₆ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ a → x₆.regs r = y₅.regs r := by
    intro r hr h₁ h₂; subst hx₆; wram_simp
  have hm₆ : ∀ c < TN, x₆.mem c = x₄.mem c := fun c hc => by rw [em₆, y₅mem c (by omega)]
  have y₅x₄ : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier →
      r ≠ a → r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → r ≠ q → r ≠ ci →
      x₆.regs r = x₄.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => by
    rw [g₆ r hr h₁ h₆, y₅k r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃]
  wram_call (coset_exec x₆ (N := N) (F := F₅) (s := s) (φ := φ) (b := (ρ, S))
      (by rw [g₆ frontier (by simp) (by simp) (by simp), hF₅])
      (by rw [y₅x₄ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄one])
      (by rw [y₅x₄ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄two])
      (by rw [y₅x₄ three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄three])
      (by rw [y₅x₄ pphi (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact (hφ₄.mono_mem hm₆).mono (by omega))
      (by rw [y₅x₄ phii (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
          exact (hφi₄.mono_mem hm₆).mono (by omega))
      (by have e : x₆.regs a = x.mem (P + 2 + cells.length) := by subst hx₆; wram_simp
          rw [e]
          exact CanonTransW.hfObjAt_mono (hlast.mono_mem fun c hc => by
            rw [hm₆ c (by omega), hm₄F c hc]) (by omega))
      hS (hfit.of_le (by omega)))
    with z₆ ⟨hP₆, hrr₆, hfr₆, hmem₆, hkeep₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F₆, z₆.regs frontier = F₆ := ⟨_, rfl⟩
  obtain ⟨R₆, hR₆⟩ : ∃ R₆, z₆.regs rr = R₆ := ⟨_, rfl⟩
  rw [hF₆, hR₆] at hP₆
  rw [hR₆] at hrr₆
  rw [hF₆] at hfr₆
  have hR₆F₆ := CanonTransW.hfObjAt_addr_lt hP₆
  have hm₆' : ∀ c < F₅, z₆.mem c = y₅.mem c := fun c hc => by rw [hmem₆ c hc, em₆]
  have z₆k : ∀ r : Fin 96, r.val < 64 → r ≠ t → r ≠ rho → r ≠ lst → r ≠ rr → r ≠ frontier →
      r ≠ a → r ≠ aj → r ≠ na → r ≠ sn → r ≠ sb → r ≠ k → r ≠ q → r ≠ ci →
      z₆.regs r = x₄.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => by
    rw [hkeep₆ r hr h₁ h₂ h₃ h₄ h₅, y₅x₄ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃]
  have z₆tb : z₆.regs tb = TN + 2 := by
    rw [z₆k tb (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄tb]
  have z₆ncl : z₆.regs ncl = cells.length := by
    rw [z₆k ncl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄ncl]
  have z₆tn : z₆.regs tn = TN := by
    rw [z₆k tn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      r₄ tn (by decide) (by decide) (by decide)]
    subst hx₂; wram_simp
  have hsl : z₆.mem (TN + 2 + cells.length) = 2 ^ w - 1 := by
    rw [hm₆' _ (by omega)]; exact y₅sent cells.length (by omega) (by omega)
  have hFF : Fits w F₆ := hfit.of_le (by omega)
  have hcg := CanonTransW.update_of_sent (v := R₆) hsl
  have hTl : cells.length * (cellTime N s nA + 8 + 2) ≤ nc * (cellTime N s nA + 10) :=
    Nat.mul_le_mul hnc le_rfl
  have hCT : cosetTime N s = PermMul.time N + ConjGensW.time N s + 30 := rfl
  have fl : Fits w (TN + 2 + cells.length) := hfit.of_le (by omega)
  clear hkeep₆ hmem₆
  wram_exec [z₆tb, z₆ncl, hR₆, z₆tn]
  refine ⟨by unfold time; omega, ?_, by wram_simp [hF₆]; omega, by wram_simp [hF₆]; omega,
    fun c hc => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hF₆, relabelObj_encNode, hfObjAt_encNode_iff]
    refine ⟨by rw [List.length_map]; omega, ?_, ?_, fun i hi => ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), hm₆' _ (by omega), y₅mem _ (by omega), x₄TN]
    · rw [Function.update_of_ne (by omega), hm₆' _ (by omega), y₅mem _ (by omega), x₄TN1,
        List.length_map]
    · have hi' : i < cells.length := by rwa [List.length_map] at hi
      rw [Function.update_of_ne (by omega), hm₆' _ (by omega), List.getElem_map]
      exact CanonTransW.hfObjAt_congr_sent hFF h3 hN
        (CanonTransW.hfObjAt_mono ((y₅done i hi' hi').mono_mem hm₆') (by omega)) hcg
    · rw [List.length_map, Function.update_self]
      exact CanonTransW.hfObjAt_congr_sent hFF h3 hN hP₆ hcg
  · wram_simp
    rw [hm₆' c (by omega), y₅mem c (by omega), hm₄F c hc]
  · wram_simp
    rw [z₆k pE (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄pE, hP]
  · wram_simp
    rw [z₆k pphi (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄pphi]
  · wram_simp
    rw [z₆k vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), x₄vv, hvv]

/-- **Relabeling on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 96 → Fin r') (hg : g.Injective) (x : Data r')
    {N F s nc nA : ℕ} {φ : Equiv.Perm (Fin N)}
    {cells : List (List (Coset N))} {ρ : Equiv.Perm (Fin N)} {S : List (Equiv.Perm (Fin N))}
    (hF : x.regs (g frontier) = F) (hvv : x.regs (g vv) = 2 ^ w - 1)
    (hE : HFObjAt w x.mem (x.regs (g pE)) (encNode cells ρ S) F)
    (hφ : PermAt w x.mem (x.regs (g pphi)) φ F)
    (hnc : cells.length ≤ nc) (hna : ∀ c ∈ cells, c.length ≤ nA)
    (hs : ∀ c ∈ cells, ∀ b ∈ c, b.2.length ≤ s) (hS : S.length ≤ s)
    (hfit : Fits w (F + alloc N s nc nA)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N s nc nA) ∧
      HFObjAt w y.mem (y.regs (g res)) (relabelObj φ (encNode cells ρ S)) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc N s nc nA ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      y.regs (g pE) = x.regs (g pE) ∧ y.regs (g pphi) = x.regs (g pphi) ∧
      y.regs (g vv) = x.regs (g vv) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hF hvv hE hφ hnc hna hs hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RelabelEncW

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The transporter `jTransporterF` on the word RAM -/

namespace JTransW

open Algorithm Algorithm.CanonTransporter CanonEncF TupleTransporterW CanonTransW

variable {O : MembershipOracle} {OC : CanonLabelingOracle} {C : MembershipCode O}
  {CL : CanonLabelingCode OC}

/-- The size of the code bank: room for `CL`, `EncodeW`, `ToMatJW`, `ObjEqW` and `RelabelEncW`. -/
def bk (C : MembershipCode O) (CL : CanonLabelingCode OC) : ℕ := CL.r + (C.r + 402)

/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (128 + bk C CL) := ⟨0, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (128 + bk C CL) := ⟨1, by omega⟩
/-- The degree `m` of the permutations (preserved). -/
abbrev nn : Fin (128 + bk C CL) := ⟨2, by omega⟩
/-- The dimension `d` (preserved). -/
abbrev dd : Fin (128 + bk C CL) := ⟨3, by omega⟩
/-- The address of the rows of `Q` (`VecListAt`; preserved). -/
abbrev pq : Fin (128 + bk C CL) := ⟨4, by omega⟩
/-- The address of the identity with its inverse (`GLPairAt`; preserved). -/
abbrev pone : Fin (128 + bk C CL) := ⟨5, by omega⟩
/-- The address of the generators with inverses (`GLPairListAt`; preserved). -/
abbrev ph : Fin (128 + bk C CL) := ⟨6, by omega⟩
/-- The address of the generators (`GLListAt`; preserved). -/
abbrev pl : Fin (128 + bk C CL) := ⟨7, by omega⟩
/-- The address of the permutation generators `perms` (`PermListAt`; preserved). -/
abbrev pp : Fin (128 + bk C CL) := ⟨8, by omega⟩
/-- The address of the records `X` (`RecordListAt`; preserved). -/
abbrev pX : Fin (128 + bk C CL) := ⟨9, by omega⟩
/-- The address of the records `Y` (`RecordListAt`; preserved). -/
abbrev pY : Fin (128 + bk C CL) := ⟨10, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (128 + bk C CL) := ⟨11, by omega⟩
/-- Output: `1` if the transporter is nonempty, `0` otherwise. -/
abbrev ok : Fin (128 + bk C CL) := ⟨12, by omega⟩
/-- Output: the address of the representative (`GLPairAt`). -/
abbrev ra : Fin (128 + bk C CL) := ⟨13, by omega⟩
/-- Output: the address of the generators (`GLPairListAt`). -/
abbrev rh : Fin (128 + bk C CL) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one : Fin (128 + bk C CL) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (128 + bk C CL) := ⟨16, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv : Fin (128 + bk C CL) := ⟨17, by omega⟩
/-- The address of the records `R = X ++ Y`. -/
abbrev pR : Fin (128 + bk C CL) := ⟨18, by omega⟩
/-- `|X|`. -/
abbrev nX : Fin (128 + bk C CL) := ⟨19, by omega⟩
/-- `|Y|`. -/
abbrev nY : Fin (128 + bk C CL) := ⟨20, by omega⟩
/-- The address of `E(X)`. -/
abbrev eX : Fin (128 + bk C CL) := ⟨21, by omega⟩
/-- The address of `E(Y)`. -/
abbrev eY : Fin (128 + bk C CL) := ⟨22, by omega⟩
/-- The address of `symGens m`. -/
abbrev sg : Fin (128 + bk C CL) := ⟨23, by omega⟩
/-- The address of the identity of `Fin m`. -/
abbrev idp : Fin (128 + bk C CL) := ⟨24, by omega⟩
/-- The address of `ℓ_X`. -/
abbrev lX : Fin (128 + bk C CL) := ⟨25, by omega⟩
/-- The address of the generators of the canonical labeling coset of `E(X)`. -/
abbrev hX : Fin (128 + bk C CL) := ⟨26, by omega⟩
/-- The address of `ℓ_Y`. -/
abbrev lY : Fin (128 + bk C CL) := ⟨27, by omega⟩
/-- The address of the canonical form of `E(X)`. -/
abbrev cX : Fin (128 + bk C CL) := ⟨28, by omega⟩
/-- The address of the canonical form of `E(Y)`. -/
abbrev cY : Fin (128 + bk C CL) := ⟨29, by omega⟩
/-- The comparison flag. -/
abbrev fl : Fin (128 + bk C CL) := ⟨30, by omega⟩
/-- The address of `ℓ_Y⁻¹`. -/
abbrev lYi : Fin (128 + bk C CL) := ⟨31, by omega⟩
/-- The address of `ℓ_Y⁻¹ ℓ_X`. -/
abbrev pi : Fin (128 + bk C CL) := ⟨32, by omega⟩
/-- A loop index. -/
abbrev jt : Fin (128 + bk C CL) := ⟨33, by omega⟩
/-- A loop bound. -/
abbrev jn : Fin (128 + bk C CL) := ⟨34, by omega⟩
/-- Scratch. -/
abbrev tt : Fin (128 + bk C CL) := ⟨35, by omega⟩
/-- Scratch. -/
abbrev tmp : Fin (128 + bk C CL) := ⟨36, by omega⟩
/-- The first pointer cell of the output list. -/
abbrev rb : Fin (128 + bk C CL) := ⟨37, by omega⟩
/-- The source list of a copy. -/
abbrev src : Fin (128 + bk C CL) := ⟨38, by omega⟩
/-- The destination of a copy. -/
abbrev dst : Fin (128 + bk C CL) := ⟨39, by omega⟩

/-! #### Copying record pointers -/

/-- Pointer `jt` of the list at `src` to the cell `dst + jt`. -/
def copyBody (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    Code .standard (128 + bk C CL) := ram[
  tt ← src + one; tt ← tt + jt; tt ← *tt; tmp ← dst + jt; *tmp ← tt; jt ← jt + one ]

/-- All pointers. -/
def copyLoop (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    Code .standard (128 + bk C CL) := .loop (.lt jt jn) (copyBody C CL)

/-- The invariant of the copy loop after `j` pointers, from the state `y₀` at its start. -/
def CInv (C : MembershipCode O) (CL : CanonLabelingCode OC) (y₀ : Data (128 + bk C CL))
    (S D : ℕ) (j : ℕ) (y : Data (128 + bk C CL)) : Prop :=
  (∀ r : Fin (128 + bk C CL), r ≠ tt → r ≠ tmp → r ≠ jt → y.regs r = y₀.regs r) ∧
    (∀ i < j, y.mem (D + i) = y₀.mem (S + 1 + i)) ∧
    ∀ c, ¬(D ≤ c ∧ c < D + j) → y.mem c = y₀.mem c

theorem copy_step {w : ℕ} {y₀ : Data (128 + bk C CL)} {S D n : ℕ}
    (hsrc : y₀.regs src = S) (hdst : y₀.regs dst = D) (hone : y₀.regs one = 1)
    (hSD : S + 1 + n ≤ D) (hfit : Fits w (D + n))
    (y : Data (128 + bk C CL)) (hy : CInv C CL y₀ S D (y.regs jt) y) (hlt : y.regs jt < n) :
    ∃ z, ExecWithin w (copyBody C CL) y z 6 ∧ CInv C CL y₀ S D (y.regs jt + 1) z ∧
      z.regs jt = y.regs jt + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jt = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ykeep, ydone, yrest⟩ := hy
  have ysrc : y.regs src = S := by rw [ykeep src (by simp) (by simp) (by simp), hsrc]
  have ydst : y.regs dst = D := by rw [ykeep dst (by simp) (by simp) (by simp), hdst]
  have yone : y.regs one = 1 := by rw [ykeep one (by simp) (by simp) (by simp), hone]
  have hrd : y.mem (S + 1 + j) = y₀.mem (S + 1 + j) := yrest _ (by omega)
  have f1 : Fits w (S + 1) := hfit.of_le (by omega)
  have f2 : Fits w (S + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (D + j) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => y₀.mem (S + 1 + i)) ydone yrest rfl
  unfold copyBody
  wram_exec [ysrc, yone, hj, hrd, ydst]
  refine ⟨⟨fun r h₁ h₂ h₃ => by wram_simp; exact ykeep r h₁ h₂ h₃, fun i hi => ?_,
    fun c hc => ?_⟩, by wram_simp⟩
  · wram_simp; exact hc' i hi
  · wram_simp; exact yrest c (by omega)

/-- **Copying `n` pointers** from the list at `src` (cells `S + 1 + i`) to `dst + i`. -/
theorem copy_exec {w : ℕ} (y : Data (128 + bk C CL)) {S D n : ℕ}
    (hsrc : y.regs src = S) (hdst : y.regs dst = D) (hjn : y.regs jn = n)
    (hjt : y.regs jt = 0) (hone : y.regs one = 1) (hSD : S + 1 + n ≤ D)
    (hfit : Fits w (D + n)) :
    ∃ z, ExecWithin w (copyLoop C CL) y z (n * 8 + 2) ∧
      (∀ i < n, z.mem (D + i) = y.mem (S + 1 + i)) ∧
      (∀ c, ¬(D ≤ c ∧ c < D + n) → z.mem c = y.mem c) ∧
      ∀ r : Fin (128 + bk C CL), r ≠ tt → r ≠ tmp → r ≠ jt → z.regs r = y.regs r := by
  obtain ⟨z, hz, ⟨zkeep, zdone, zrest⟩, -⟩ :=
    ExecWithin.loop_count (index := jt) (limit := jn) (body := copyBody C CL) (N := n) (T := 6)
      (CInv C CL y S D) (fun z hz => by rw [hz.1 jn (by simp) (by simp) (by simp), hjn])
      (copy_step hsrc hdst hone hSD hfit) (by rw [hjt]; exact Nat.zero_le _)
      (by rw [hjt]; exact ⟨fun r _ _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun c _ => rfl⟩)
  rw [hjt, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), zdone, zrest, zkeep⟩

/-! #### Preparation: constants, the sentinel, `R = X ++ Y` -/

/-- **Preparation**: the constants, the sentinel `2^w - 1`, and the record array `R = X ++ Y`
(the length, then the pointers of `X` and of `Y`) at the frontier. -/
def prep (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  ram[
  one ← #1; zero ← #0; tmp ← width%; tmp ← tmp - one; vv ← one <<< tmp; vv ← vv - one;
  vv ← vv + vv; vv ← vv + one;
  nX ← *pX; nY ← *pY; pR ← frontier; tt ← nX + nY; *pR ← tt;
  tt ← pR + one; tt ← tt + nX; tt ← tt + nY; frontier ← tt;
  src ← pX; dst ← pR + one; jn ← nX; jt ← #0; ⟪copyLoop C CL⟫;
  src ← pY; dst ← dst + nX; jn ← nY; jt ← #0; ⟪copyLoop C CL⟫ ]

/-- The instructions of the preparation, for `|X| = nx` and `|Y| = ny`. -/
def prepTime (nx ny : ℕ) : ℕ := 8 * (nx + ny) + 40

set_option maxHeartbeats 1000000 in
theorem prep_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (128 + bk C CL)) {d f : ℕ}
    {X Y : List (Record d)} (hf : x.regs frontier = f)
    (hX : RecordListAt w x.mem (x.regs pX) X f) (hY : RecordListAt w x.mem (x.regs pY) Y f)
    (hfit : Fits w (f + (X.length + Y.length + 1))) :
    ∃ y, ExecWithin w (prep C CL) x y (prepTime X.length Y.length) ∧
      y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs vv = 2 ^ w - 1 ∧ y.regs pR = f ∧
      y.regs frontier = f + (X.length + Y.length + 1) ∧
      RecordListAt w y.mem f (X ++ Y) (f + (X.length + Y.length + 1)) ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (128 + bk C CL), r.val < 11 → y.regs r = x.regs r := by
  obtain ⟨hXf, hXlen, hXr⟩ := hX
  obtain ⟨hYf, hYlen, hYr⟩ := hY
  obtain ⟨PX, hPX⟩ : ∃ PX, x.regs pX = PX := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ PY, x.regs pY = PY := ⟨_, rfl⟩
  rw [hPX] at hXf hXlen hXr
  rw [hPY] at hYf hYlen hYr
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV2 : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have h1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  have f1 : Fits w (X.length + Y.length) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + X.length) := hfit.of_le (by omega)
  have f4 : Fits w (f + 1 + X.length + Y.length) := hfit.of_le (by omega)
  have hfw : w - 1 < w := by omega
  unfold prep
  wram_exec [hsh, hV2, hPX, hPY, hXlen, hYlen, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ c, x₁.mem c = Function.update x.mem f (X.length + Y.length) c := by
    intro c; subst hx₁; rfl
  obtain ⟨y₂, hy₂, hc₂, hr₂, hk₂⟩ := copy_exec (C := C) (CL := CL) (w := w) x₁ (S := PX)
    (D := f + 1) (n := X.length) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by omega) f3
  refine WP.of_execWithin hy₂ ?_
  have y₂dst : y₂.regs dst = f + 1 := by
    rw [hk₂ dst (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
  have y₂nX : y₂.regs nX = X.length := by
    rw [hk₂ nX (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
  have y₂nY : y₂.regs nY = Y.length := by
    rw [hk₂ nY (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
  have y₂pY : y₂.regs pY = PY := by
    rw [hk₂ pY (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hPY]
  wram_exec [y₂dst, y₂nX, y₂nY, y₂pY]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  obtain ⟨y₄, hy₄, hc₄, hr₄, hk₄⟩ := copy_exec (C := C) (CL := CL) (w := w) x₃ (S := PY)
    (D := f + 1 + X.length) (n := Y.length) (by subst hx₃; wram_simp)
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
    (by subst hx₃; wram_simp; rw [hk₂ one (by simp) (by simp) (by simp)]; subst hx₁; wram_simp)
    (by omega) f4
  refine WP.of_execWithin hy₄ ?_
  have hm : ∀ c, ¬(f + 1 ≤ c ∧ c < f + 1 + X.length + Y.length) → y₄.mem c = x.mem c ∨
      c = f := by
    intro c hc
    by_cases hcf : c = f
    · exact Or.inr hcf
    · left
      rw [hr₄ c (by omega), em₃, hr₂ c (by omega), em₁, Function.update_of_ne hcf]
  have hlow : ∀ c < f, y₄.mem c = x.mem c := fun c hc => by
    rcases hm c (by omega) with h | h
    · exact h
    · omega
  have hkeep : ∀ r : Fin (128 + bk C CL), r.val < 11 → y₄.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ tt := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ tmp := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ jt := Fin.ne_of_val_ne (by simp; omega)
    rw [hk₄ r n₁ n₂ n₃]; subst hx₃; wram_simp; rw [hk₂ r n₁ n₂ n₃]; subst hx₁; wram_simp
  have y₄reg : ∀ r : Fin (128 + bk C CL), r ≠ tt → r ≠ tmp → r ≠ jt → r ≠ src → r ≠ dst →
      r ≠ jn → y₄.regs r = x₁.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅ h₆
    rw [hk₄ r h₁ h₂ h₃]; subst hx₃; wram_simp; rw [hk₂ r h₁ h₂ h₃]
  refine ⟨by unfold prepTime; omega, ?_, ?_, ?_, ?_, ?_, ⟨by simp, ?_, fun i hi => ?_⟩,
    hlow, hkeep⟩
  · rw [y₄reg one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hx₁; wram_simp
  · rw [y₄reg zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hx₁; wram_simp
  · rw [y₄reg vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hx₁; wram_simp
  · rw [y₄reg pR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hx₁; wram_simp [hf]
  · rw [y₄reg frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hx₁; wram_simp [hf]; omega
  · rw [hr₄ f (by omega), em₃, hr₂ f (by omega), em₁, Function.update_self, List.length_append]
  · rw [List.length_append] at hi
    by_cases hiX : i < X.length
    · rw [List.getElem_append_left hiX, hr₄ _ (by omega), em₃, hc₂ i hiX, em₁,
        Function.update_of_ne (by omega)]
      exact ((hXr i hiX).mono_mem hlow).mono (by omega)
    · have hi' : i - X.length < Y.length := by omega
      rw [List.getElem_append_right (by omega)]
      have e : f + 1 + i = f + 1 + X.length + (i - X.length) := by omega
      rw [e, hc₄ _ hi', em₃, hr₂ _ (by omega), em₁, Function.update_of_ne (by omega)]
      exact ((hYr _ hi').mono_mem hlow).mono (by omega)

/-! #### Banks -/

/-- The fixed bank of the small routines: register `j` is register `96 + j`. -/
def fb {k : ℕ} (C : MembershipCode O) (CL : CanonLabelingCode OC) (hk : k ≤ 32) (j : Fin k) :
    Fin (128 + bk C CL) := ⟨96 + j.val, by have := j.2; omega⟩

/-- The code bank: register `j` is register `128 + j`. -/
def cb {k : ℕ} (C : MembershipCode O) (CL : CanonLabelingCode OC) (hk : k ≤ bk C CL) (j : Fin k) :
    Fin (128 + bk C CL) := ⟨128 + j.val, by have := j.2; omega⟩

theorem fb_injective {k : ℕ} (C : MembershipCode O) (CL : CanonLabelingCode OC) (hk : k ≤ 32) :
    (fb C CL hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [fb] at this
  exact Fin.ext (by omega)

theorem cb_injective {k : ℕ} (C : MembershipCode O) (CL : CanonLabelingCode OC)
    (hk : k ≤ bk C CL) : (cb C CL hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [cb] at this
  exact Fin.ext (by omega)

theorem fb_ne {k : ℕ} (C : MembershipCode O) (CL : CanonLabelingCode OC) (hk : k ≤ 32) (j : Fin k)
    (i : Fin (128 + bk C CL)) (hi : i.val < 96 ∨ 128 ≤ i.val) : fb C CL hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [fb] at h₁
  omega

theorem cb_ne {k : ℕ} (C : MembershipCode O) (CL : CanonLabelingCode OC) (hk : k ≤ bk C CL)
    (j : Fin k) (i : Fin (128 + bk C CL)) (hi : i.val < 128) : cb C CL hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [cb] at this
  omega

/-- The bank of `EncodeW`. -/
abbrev encBank (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    Fin (64 + (32 + (32 + (32 + (32 + (32 + (C.r + 178))))))) → Fin (128 + bk C CL) :=
  cb C CL (by unfold bk; omega)
/-- `EncodeW` in its bank. -/
def encCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  (EncodeW.program C).rename (encBank C CL)
/-- The bank of the 16-register `SymGensW`. -/
abbrev symBank (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    Fin 16 → Fin (128 + bk C CL) := fb C CL (by omega)
/-- `SymGensW` in its bank. -/
def symCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  SymGensW.program.rename (symBank C CL)
/-- The bank of the 12-register permutation routines. -/
abbrev pBank (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    Fin 12 → Fin (128 + bk C CL) := fb C CL (by omega)
/-- `PermOne` in its bank. -/
def oneCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  PermOne.program.rename (pBank C CL)

/-- Bank register `EncodeW.pq`. -/
abbrev ePq : Fin (128 + bk C CL) := ⟨128 + 0, by unfold bk; omega⟩
/-- Bank register `EncodeW.pone`. -/
abbrev ePone : Fin (128 + bk C CL) := ⟨128 + 1, by unfold bk; omega⟩
/-- Bank register `EncodeW.ph`. -/
abbrev ePh : Fin (128 + bk C CL) := ⟨128 + 2, by unfold bk; omega⟩
/-- Bank register `EncodeW.pl`. -/
abbrev ePl : Fin (128 + bk C CL) := ⟨128 + 3, by unfold bk; omega⟩
/-- Bank register `EncodeW.pp`. -/
abbrev ePp : Fin (128 + bk C CL) := ⟨128 + 4, by unfold bk; omega⟩
/-- Bank register `EncodeW.nn`. -/
abbrev eNn : Fin (128 + bk C CL) := ⟨128 + 5, by unfold bk; omega⟩
/-- Bank register `EncodeW.pR`. -/
abbrev ePR : Fin (128 + bk C CL) := ⟨128 + 6, by unfold bk; omega⟩
/-- Bank register `EncodeW.pX`. -/
abbrev ePX : Fin (128 + bk C CL) := ⟨128 + 7, by unfold bk; omega⟩
/-- Bank register `EncodeW.beta`. -/
abbrev eBeta : Fin (128 + bk C CL) := ⟨128 + 8, by unfold bk; omega⟩
/-- Bank register `EncodeW.half`. -/
abbrev eHalf : Fin (128 + bk C CL) := ⟨128 + 9, by unfold bk; omega⟩
/-- Bank register `EncodeW.frontier`. -/
abbrev eFr : Fin (128 + bk C CL) := ⟨128 + 10, by unfold bk; omega⟩
/-- Bank register `EncodeW.res`. -/
abbrev eRes : Fin (128 + bk C CL) := ⟨128 + 11, by unfold bk; omega⟩
/-- Bank register `SymGensW.n`. -/
abbrev gN : Fin (128 + bk C CL) := ⟨96 + 0, by omega⟩
/-- Bank register `SymGensW.frontier`. -/
abbrev gFr : Fin (128 + bk C CL) := ⟨96 + 1, by omega⟩
/-- Bank register `SymGensW.res`. -/
abbrev gRes : Fin (128 + bk C CL) := ⟨96 + 2, by omega⟩
/-- Bank register `PermOne.frontier`. -/
abbrev oFr : Fin (128 + bk C CL) := ⟨96 + 2, by omega⟩
/-- Bank register `PermOne.res`. -/
abbrev oRes : Fin (128 + bk C CL) := ⟨96 + 3, by omega⟩
/-- Bank register `PermOne.n`. -/
abbrev oN : Fin (128 + bk C CL) := ⟨96 + 4, by omega⟩

/-! #### The encodings, `symGens m` and the identity -/

/-- **The two encodings** `E(X)`, `E(Y)` relative to `R = X ++ Y` (`EncodeW`), then `symGens m`
(`SymGensW`) and the identity of `Fin m` (`PermOne`), the initial labeling coset `1 · Sym(Fin m)`
of the canonizations. -/
def encs (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  ram[
  ePq ← pq; ePone ← pone; ePh ← ph; ePl ← pl; ePp ← pp; eNn ← nn; ePR ← pR; ePX ← pX;
  eBeta ← beta; eHalf ← half; eFr ← frontier; ⟪encCode C CL⟫; eX ← eRes; frontier ← eFr;
  ePq ← pq; ePone ← pone; ePh ← ph; ePl ← pl; ePp ← pp; eNn ← nn; ePR ← pR; ePX ← pY;
  eBeta ← beta; eHalf ← half; eFr ← frontier; ⟪encCode C CL⟫; eY ← eRes; frontier ← eFr;
  gN ← nn; gFr ← frontier; ⟪symCode C CL⟫; sg ← gRes; frontier ← gFr;
  oFr ← frontier; oN ← nn; ⟪oneCode C CL⟫; idp ← oRes; frontier ← oFr ]

/-- The cells of the encodings phase. -/
def encsAlloc (C : MembershipCode O) (d b s K m nx ny : ℕ) : ℕ :=
  EncodeW.alloc C d b s K m (nx + ny) nx + EncodeW.alloc C d b s K m (nx + ny) ny +
    SymGensW.alloc m + PermOne.alloc m

/-- The instructions of the encodings phase. -/
def encsTime (C : MembershipCode O) (d b s K m nx ny : ℕ) : ℕ :=
  EncodeW.time C d b s K m (nx + ny) nx + EncodeW.time C d b s K m (nx + ny) ny +
    SymGensW.time m + PermOne.time m + 40

set_option maxHeartbeats 4000000 in
theorem encs_exec (C : MembershipCode O) (CL : CanonLabelingCode OC) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (128 + bk C CL)) {d b K m F : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {X Y : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hQ : VecListAt w x.mem (x.regs pq) Q F)
    (hone' : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) F)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens F) (hgl : GLListAt w x.mem (x.regs pl) gens F)
    (hperms : PermListAt w x.mem (x.regs pp) perms F) (hn : x.regs nn = m)
    (hR : RecordListAt w x.mem (x.regs pR) (X ++ Y) F)
    (hX : RecordListAt w x.mem (x.regs pX) X F) (hY : RecordListAt w x.mem (x.regs pY) Y F)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ X ++ Y, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ X ++ Y, r.2.length ≤ K)
    (hfit : Fits w (F + encsAlloc C d b gens.length K m X.length Y.length)) :
    ∃ y, ExecWithin w (encs C CL) x y (encsTime C d b gens.length K m X.length Y.length) ∧
      HFObjAt w y.mem (y.regs eX) (encodeIn O Q gens perms (X ++ Y) X) (y.regs frontier) ∧
      HFObjAt w y.mem (y.regs eY) (encodeIn O Q gens perms (X ++ Y) Y) (y.regs frontier) ∧
      PermListAt w y.mem (y.regs sg) (symGens m) (y.regs frontier) ∧
      PermAt w y.mem (y.regs idp) (1 : Equiv.Perm (Fin m)) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + encsAlloc C d b gens.length K m X.length Y.length ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ eX → r ≠ eY → r ≠ sg → r ≠ idp →
        r ≠ frontier → y.regs r = x.regs r := by
  have hal : encsAlloc C d b gens.length K m X.length Y.length =
      EncodeW.alloc C d b gens.length K m (X.length + Y.length) X.length +
        EncodeW.alloc C d b gens.length K m (X.length + Y.length) Y.length +
        SymGensW.alloc m + PermOne.alloc m := rfl
  have hlenR : (X ++ Y).length = X.length + Y.length := List.length_append
  have hXR : ∀ r ∈ X, r ∈ X ++ Y := fun r hr => List.mem_append_left Y hr
  have hYR : ∀ r ∈ Y, r ∈ X ++ Y := fun r hr => List.mem_append_right X hr
  unfold encs
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (128 + bk C CL), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ ePq := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ ePone := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ ePh := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ ePl := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ ePp := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ eNn := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ ePR := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : r ≠ ePX := Fin.ne_of_val_ne (by simp; omega)
    have n₉ : r ≠ eBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₁₀ : r ≠ eHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₁₁ : r ≠ eFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  obtain ⟨z₁, hz₁, ⟨hE₁, hlo₁, hhi₁, hmem₁, -⟩, hframe₁⟩ := ExecWithin.rename_post
    (cb_injective C CL _)
    (EncodeW.exec C hw (x₁.comap (encBank C CL)) (K := K) (perms := perms)
      (R := X ++ Y) (X := X)
      (by show x₁.regs eBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs eHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs eFr = F; subst hx₁; wram_simp [hF])
      (by show VecListAt w x₁.mem (x₁.regs ePq) Q F; rw [em₁]; subst hx₁; wram_simp; exact hQ)
      (by show GLPairAt w x₁.mem (x₁.regs ePone) (1 : GL (Fin d) ℤ) F; rw [em₁]; subst hx₁
          wram_simp; exact hone')
      (by show GLPairListAt w x₁.mem (x₁.regs ePh) gens F; rw [em₁]; subst hx₁; wram_simp
          exact hgp)
      (by show GLListAt w x₁.mem (x₁.regs ePl) gens F; rw [em₁]; subst hx₁; wram_simp; exact hgl)
      (by show PermListAt w x₁.mem (x₁.regs ePp) perms F; rw [em₁]; subst hx₁; wram_simp
          exact hperms)
      (by show x₁.regs eNn = m; subst hx₁; wram_simp [hn])
      (by show RecordListAt w x₁.mem (x₁.regs ePR) (X ++ Y) F; rw [em₁]; subst hx₁; wram_simp
          exact hR)
      (by show RecordListAt w x₁.mem (x₁.regs ePX) X F; rw [em₁]; subst hx₁; wram_simp; exact hX)
      hXR hQpd hgQ hbQ hbR hKR (hfit.of_le (by rw [hal, hlenR]; omega)))
  refine WP.of_execWithin hz₁ ?_
  simp only [Data.comap_regs, Data.comap_mem] at hE₁ hlo₁ hhi₁ hmem₁
  replace hE₁ : HFObjAt w z₁.mem (z₁.regs eRes) (encodeIn O Q gens perms (X ++ Y) X)
    (z₁.regs eFr) := hE₁
  replace hlo₁ : F ≤ z₁.regs eFr := hlo₁
  replace hhi₁ : z₁.regs eFr ≤
    F + EncodeW.alloc C d b gens.length K m (X ++ Y).length X.length := hhi₁
  have k₁ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun j => cb_ne C CL _ j r hr
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, z₁.regs eFr = F₁ := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁r⟩ : ∃ E₁, z₁.regs eRes = E₁ := ⟨_, rfl⟩
  rw [hF₁, hE₁r] at hE₁
  rw [hF₁] at hlo₁ hhi₁
  rw [hlenR] at hhi₁
  have m₁ : ∀ c < F, z₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have z₁own : ∀ r : Fin (128 + bk C CL), r.val < 96 → z₁.regs r = x.regs r := fun r hr => by
    rw [k₁ r (by omega), g₁ r hr]
  clear hframe₁ hmem₁
  wram_exec [hE₁r, hF₁, z₁own pq (by simp), z₁own pone (by simp), z₁own ph (by simp),
    z₁own pl (by simp), z₁own pp (by simp), z₁own nn (by simp), z₁own pR (by simp),
    z₁own pY (by simp), z₁own beta (by simp), z₁own half (by simp)]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = z₁.mem := by subst hx₂; rfl
  obtain ⟨z₂, hz₂, ⟨hE₂, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩ := ExecWithin.rename_post
    (cb_injective C CL _)
    (EncodeW.exec C hw (x₂.comap (encBank C CL)) (K := K) (perms := perms)
      (R := X ++ Y) (X := Y)
      (by show x₂.regs eBeta = radix w; subst hx₂; wram_simp [hbeta])
      (by show x₂.regs eHalf = w / 2; subst hx₂; wram_simp [hhalf])
      (by show x₂.regs eFr = F₁; subst hx₂; wram_simp)
      (by show VecListAt w x₂.mem (x₂.regs ePq) Q F₁; rw [em₂]; subst hx₂; wram_simp
          exact CanonTransW.vecListAt_mono (hQ.mono_mem m₁) hlo₁)
      (by show GLPairAt w x₂.mem (x₂.regs ePone) (1 : GL (Fin d) ℤ) F₁; rw [em₂]; subst hx₂
          wram_simp; exact (hone'.mono_mem m₁).mono hlo₁)
      (by show GLPairListAt w x₂.mem (x₂.regs ePh) gens F₁; rw [em₂]; subst hx₂; wram_simp
          exact (hgp.mono_mem m₁).mono hlo₁)
      (by show GLListAt w x₂.mem (x₂.regs ePl) gens F₁; rw [em₂]; subst hx₂; wram_simp
          exact (hgl.mono_mem m₁).mono hlo₁)
      (by show PermListAt w x₂.mem (x₂.regs ePp) perms F₁; rw [em₂]; subst hx₂; wram_simp
          exact (hperms.mono_mem m₁).mono hlo₁)
      (by show x₂.regs eNn = m; subst hx₂; wram_simp [hn])
      (by show RecordListAt w x₂.mem (x₂.regs ePR) (X ++ Y) F₁; rw [em₂]; subst hx₂; wram_simp
          exact (hR.mono_mem m₁).mono hlo₁)
      (by show RecordListAt w x₂.mem (x₂.regs ePX) Y F₁; rw [em₂]; subst hx₂; wram_simp
          exact (hY.mono_mem m₁).mono hlo₁)
      hYR hQpd hgQ hbQ hbR hKR (hfit.of_le (by rw [hal, hlenR]; omega)))
  refine WP.of_execWithin hz₂ ?_
  simp only [Data.comap_regs, Data.comap_mem] at hE₂ hlo₂ hhi₂ hmem₂
  replace hE₂ : HFObjAt w z₂.mem (z₂.regs eRes) (encodeIn O Q gens perms (X ++ Y) Y)
    (z₂.regs eFr) := hE₂
  replace hlo₂ : F₁ ≤ z₂.regs eFr := hlo₂
  replace hhi₂ : z₂.regs eFr ≤
    F₁ + EncodeW.alloc C d b gens.length K m (X ++ Y).length Y.length := hhi₂
  have k₂ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₂.regs r = x₂.regs r :=
    fun r hr => hframe₂ r fun j => cb_ne C CL _ j r hr
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, z₂.regs eFr = F₂ := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂r⟩ : ∃ E₂, z₂.regs eRes = E₂ := ⟨_, rfl⟩
  rw [hF₂, hE₂r] at hE₂
  rw [hF₂] at hlo₂ hhi₂
  rw [hlenR] at hhi₂
  have m₂ : ∀ c < F₁, z₂.mem c = z₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have hE₁' : HFObjAt w z₂.mem E₁ (encodeIn O Q gens perms (X ++ Y) X) F₂ :=
    CanonTransW.hfObjAt_mono (hE₁.mono_mem m₂) hlo₂
  have z₂own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ eX → r ≠ frontier →
      z₂.regs r = x.regs r := fun r hr h₁ h₂ => by
    rw [k₂ r (by omega)]; subst hx₂; wram_simp
    · exact z₁own r hr
  have z₂eX : z₂.regs eX = E₁ := by rw [k₂ eX (by simp)]; subst hx₂; wram_simp
  clear hframe₂ hmem₂
  wram_exec [hE₂r, hF₂, z₂own nn (by simp) (by simp) (by simp)]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = z₂.mem := by subst hx₃; rfl
  wram_call (SymGensW.exec (x₃.comap (symBank C CL)) (m := m) (f := F₂)
      (by show x₃.regs gFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs gN = m; subst hx₃; wram_simp [hn])
      (hfit.of_le (by rw [hal]; omega)))
    renamed (fb_injective C CL _) with z₃ ⟨⟨hres₃, hL₃, hfr₃, hmem₃, -⟩, hframe₃⟩
  have k₃ : ∀ r : Fin (128 + bk C CL), r.val < 96 → z₃.regs r = x₃.regs r :=
    fun r hr => hframe₃ r fun j => fb_ne C CL _ j r (Or.inl hr)
  have hres₃' : z₃.regs gRes = F₂ := hres₃
  have hfr₃' : z₃.regs gFr = F₂ + SymGensW.alloc m := hfr₃
  have hL₃' : PermListAt w z₃.mem F₂ (symGens m) (F₂ + SymGensW.alloc m) := by
    rw [← hfr₃']; exact hL₃
  have m₃ : ∀ c < F₂, z₃.mem c = z₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have z₃own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ eX → r ≠ eY → r ≠ frontier →
      z₃.regs r = x.regs r := fun r hr h₁ h₂ h₃ => by
    rw [k₃ r hr]; subst hx₃; wram_simp
    · exact z₂own r hr h₁ h₃
  have z₃eX : z₃.regs eX = E₁ := by rw [k₃ eX (by simp)]; subst hx₃; wram_simp [z₂eX]
  have z₃eY : z₃.regs eY = E₂ := by rw [k₃ eY (by simp)]; subst hx₃; wram_simp
  clear hframe₃ hmem₃ hres₃ hL₃ hfr₃
  wram_exec [hres₃', hfr₃', z₃own nn (by simp) (by simp) (by simp) (by simp)]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = z₃.mem := by subst hx₄; rfl
  wram_call (PermOne.exec (x₄.comap (pBank C CL)) (N := m) (f := F₂ + SymGensW.alloc m)
      (by show x₄.regs oFr = F₂ + SymGensW.alloc m; subst hx₄; wram_simp)
      (by show x₄.regs oN = m; subst hx₄; wram_simp [hn])
      (hfit.of_le (by rw [hal]; omega)))
    renamed (fb_injective C CL _) with z₄ ⟨⟨hres₄, hP₄, hfr₄, hmem₄, -⟩, hframe₄⟩
  have k₄ : ∀ r : Fin (128 + bk C CL), r.val < 96 → z₄.regs r = x₄.regs r :=
    fun r hr => hframe₄ r fun j => fb_ne C CL _ j r (Or.inl hr)
  obtain ⟨F₄, hF₄⟩ : ∃ F₄, z₄.regs oFr = F₄ := ⟨_, rfl⟩
  have hres₄' : z₄.regs oRes = F₂ + SymGensW.alloc m := hres₄
  have hP₄' : PermAt w z₄.mem (F₂ + SymGensW.alloc m) (1 : Equiv.Perm (Fin m)) F₄ := by
    rw [← hF₄]; exact hP₄
  have hfr₄' : F₄ ≤ F₂ + SymGensW.alloc m + PermOne.alloc m := by rw [← hF₄]; exact hfr₄
  have hlo₄ : F₂ + SymGensW.alloc m ≤ F₄ := by have := hP₄'.1; omega
  have m₄ : ∀ c < F₂ + SymGensW.alloc m, z₄.mem c = z₃.mem c := fun c hc => by
    rw [hmem₄ c hc, em₄]
  have z₄own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ eX → r ≠ eY → r ≠ sg →
      r ≠ frontier → z₄.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ => by
    rw [k₄ r hr]; subst hx₄; wram_simp
    · exact z₃own r hr h₁ h₂ h₄
  have z₄eX : z₄.regs eX = E₁ := by rw [k₄ eX (by simp)]; subst hx₄; wram_simp [z₃eX]
  have z₄eY : z₄.regs eY = E₂ := by rw [k₄ eY (by simp)]; subst hx₄; wram_simp [z₃eY]
  have z₄sg : z₄.regs sg = F₂ := by rw [k₄ sg (by simp)]; subst hx₄; wram_simp
  clear hframe₄ hmem₄ hres₄ hP₄ hfr₄
  wram_exec [hres₄', hF₄]
  have hT₁ : EncodeW.time C d b gens.length K m (X ++ Y).length X.length =
      EncodeW.time C d b gens.length K m (X.length + Y.length) X.length := by rw [hlenR]
  have hT₂ : EncodeW.time C d b gens.length K m (X ++ Y).length Y.length =
      EncodeW.time C d b gens.length K m (X.length + Y.length) Y.length := by rw [hlenR]
  refine ⟨by unfold encsTime; omega, ?_, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; rw [hal]; omega, fun c hc => ?_, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp [z₄eX]
    exact CanonTransW.hfObjAt_mono ((hE₁'.mono_mem m₃).mono_mem fun c hc => m₄ c (by omega))
      (by omega)
  · wram_simp [z₄eY]
    exact CanonTransW.hfObjAt_mono ((hE₂.mono_mem m₃).mono_mem fun c hc => m₄ c (by omega))
      (by omega)
  · wram_simp [z₄sg]
    exact (hL₃'.mono_mem m₄).mono hlo₄
  · wram_simp
    exact hP₄'
  · wram_simp
    rw [m₄ c (by omega), m₃ c (by omega), m₂ c (by omega), m₁ c hc]
  · wram_simp
    exact z₄own r hr h₁ h₂ h₃ h₅

/-! #### Canonical forms and their comparison -/

/-- The bank of the [SW19] code. -/
abbrev clBank (C : MembershipCode O) (CL : CanonLabelingCode OC) : Fin CL.r → Fin (128 + bk C CL) :=
  cb C CL (by unfold bk; omega)
/-- The [SW19] code in its bank. -/
def clCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  CL.code.rename (clBank C CL)
/-- The bank of `RelabelEncW`. -/
abbrev relBank (C : MembershipCode O) (CL : CanonLabelingCode OC) : Fin 96 → Fin (128 + bk C CL) :=
  cb C CL (by unfold bk; omega)
/-- `RelabelEncW` in its bank. -/
def relCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  RelabelEncW.program.rename (relBank C CL)
/-- The bank of `ObjEqW`. -/
abbrev eqBank (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    Fin (64 + C.r) → Fin (128 + bk C CL) := cb C CL (by unfold bk; omega)
/-- `ObjEqW.objEq` in its bank. -/
def eqCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  (ObjEqW.objEq C).rename (eqBank C CL)

/-- Bank register `CL.pX`. -/
abbrev kX : Fin (128 + bk C CL) := clBank C CL CL.pX
/-- Bank register `CL.pRho`. -/
abbrev kRho : Fin (128 + bk C CL) := clBank C CL CL.pRho
/-- Bank register `CL.pS`. -/
abbrev kS : Fin (128 + bk C CL) := clBank C CL CL.pS
/-- Bank register `CL.beta`. -/
abbrev kBeta : Fin (128 + bk C CL) := clBank C CL CL.beta
/-- Bank register `CL.half`. -/
abbrev kHalf : Fin (128 + bk C CL) := clBank C CL CL.half
/-- Bank register `CL.frontier`. -/
abbrev kFr : Fin (128 + bk C CL) := clBank C CL CL.frontier
/-- Bank register `CL.resRep`. -/
abbrev kRep : Fin (128 + bk C CL) := clBank C CL CL.resRep
/-- Bank register `CL.resGens`. -/
abbrev kGens : Fin (128 + bk C CL) := clBank C CL CL.resGens
/-- Bank register `RelabelEncW.pE`. -/
abbrev rE : Fin (128 + bk C CL) := ⟨128 + 0, by unfold bk; omega⟩
/-- Bank register `RelabelEncW.pphi`. -/
abbrev rPhi : Fin (128 + bk C CL) := ⟨128 + 1, by unfold bk; omega⟩
/-- Bank register `RelabelEncW.frontier`. -/
abbrev rFr : Fin (128 + bk C CL) := ⟨128 + 2, by unfold bk; omega⟩
/-- Bank register `RelabelEncW.res`. -/
abbrev rRes : Fin (128 + bk C CL) := ⟨128 + 3, by unfold bk; omega⟩
/-- Bank register `RelabelEncW.vv`. -/
abbrev rVv : Fin (128 + bk C CL) := ⟨128 + 5, by unfold bk; omega⟩
/-- Bank register `ObjEqW.beta`. -/
abbrev qBeta : Fin (128 + bk C CL) := ⟨128 + 0, by unfold bk; omega⟩
/-- Bank register `ObjEqW.half`. -/
abbrev qHalf : Fin (128 + bk C CL) := ⟨128 + 1, by unfold bk; omega⟩
/-- Bank register `ObjEqW.frontier`. -/
abbrev qFr : Fin (128 + bk C CL) := ⟨128 + 2, by unfold bk; omega⟩
/-- Bank register `ObjEqW.one`. -/
abbrev qOne : Fin (128 + bk C CL) := ⟨128 + 3, by unfold bk; omega⟩
/-- Bank register `ObjEqW.zero`. -/
abbrev qZero : Fin (128 + bk C CL) := ⟨128 + 4, by unfold bk; omega⟩
/-- Bank register `ObjEqW.oa`. -/
abbrev qA : Fin (128 + bk C CL) := ⟨128 + 5, by unfold bk; omega⟩
/-- Bank register `ObjEqW.ob`. -/
abbrev qB : Fin (128 + bk C CL) := ⟨128 + 6, by unfold bk; omega⟩
/-- Bank register `ObjEqW.ofl`. -/
abbrev qFl : Fin (128 + bk C CL) := ⟨128 + 7, by unfold bk; omega⟩

/-- The [SW19] roles are distinct registers. -/
theorem clroles (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    (kX (C := C) (CL := CL)) ≠ kRho ∧ (kX (C := C) (CL := CL)) ≠ kS ∧
      (kX (C := C) (CL := CL)) ≠ kBeta ∧ (kX (C := C) (CL := CL)) ≠ kHalf ∧
      (kX (C := C) (CL := CL)) ≠ kFr ∧ (kRho (C := C) (CL := CL)) ≠ kS ∧
      (kRho (C := C) (CL := CL)) ≠ kBeta ∧ (kRho (C := C) (CL := CL)) ≠ kHalf ∧
      (kRho (C := C) (CL := CL)) ≠ kFr ∧ (kS (C := C) (CL := CL)) ≠ kBeta ∧
      (kS (C := C) (CL := CL)) ≠ kHalf ∧ (kS (C := C) (CL := CL)) ≠ kFr ∧
      (kBeta (C := C) (CL := CL)) ≠ kHalf ∧ (kBeta (C := C) (CL := CL)) ≠ kFr ∧
      (kHalf (C := C) (CL := CL)) ≠ kFr ∧ (kFr (C := C) (CL := CL)) ≠ kRep ∧
      (kFr (C := C) (CL := CL)) ≠ kGens ∧ (kRep (C := C) (CL := CL)) ≠ kGens := by
  have hnd := CL.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, n18⟩, ⟨n23, n24, n25, n26, n27, n28⟩,
    ⟨n34, n35, n36, n37, n38⟩, ⟨n45, n46, n47, n48⟩, ⟨n56, n57, n58⟩, ⟨n67, n68⟩, n78, -⟩ := hnd
  have inj := cb_injective C CL (k := CL.r) (by unfold bk; omega)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n23, inj.ne n24,
    inj.ne n25, inj.ne n26, inj.ne n34, inj.ne n35, inj.ne n36, inj.ne n45, inj.ne n46, inj.ne n56,
    inj.ne n67, inj.ne n68, inj.ne n78⟩

/-- **The canonical forms and their comparison**: canonical labelings of `E(X)` and `E(Y)` with all
labelings allowed (two calls of the [SW19] code, nothing reserved before them), the canonical forms
`E^{ℓ}` (`RelabelEncW`), and their comparison (`ObjEqW.objEq`). -/
def canon (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  ram[
  kX ← eX; kRho ← idp; kS ← sg; kBeta ← beta; kHalf ← half; kFr ← frontier; ⟪clCode C CL⟫;
  lX ← kRep; hX ← kGens; frontier ← kFr;
  kX ← eY; kRho ← idp; kS ← sg; kBeta ← beta; kHalf ← half; kFr ← frontier; ⟪clCode C CL⟫;
  lY ← kRep; frontier ← kFr;
  rE ← eX; rPhi ← lX; rVv ← vv; rFr ← frontier; ⟪relCode C CL⟫; cX ← rRes; frontier ← rFr;
  rE ← eY; rPhi ← lY; rVv ← vv; rFr ← frontier; ⟪relCode C CL⟫; cY ← rRes; frontier ← rFr;
  qA ← cX; qB ← cY; qBeta ← beta; qHalf ← half; qFr ← frontier; qOne ← one; qZero ← zero;
  ⟪eqCode C CL⟫; fl ← qFl ]

/-- A bound on the [SW19] input sizes `hfObjSize (encodeIn …)` (`hfObjSize_encodeIn_le`), for `s`
generators of `J`, dimension `d`, `np` permutation generators and `nR = |X| + |Y|` records. -/
def encBound (d s np nR : ℕ) : ℕ := nR * (nR * (s + 2 * (d * d) + 2) + 1) + np + 3

/-- The [SW19] contract bound at the encodings, ground set `Fin m`, initial coset `Sym(Fin m)`. -/
def clBound (CL : CanonLabelingCode OC) (d m s np nR : ℕ) : ℕ :=
  citedExpPolyBound CL.c m (m + encBound d s np nR + m * m)

/-- The generator bound of the cosets of the encodings. -/
def gensB (d s np : ℕ) : ℕ := s + 2 * (d * d) + np

/-- The cells of the canonization phase (the comparison only uses scratch). -/
def canonAlloc (C : MembershipCode O) (CL : CanonLabelingCode OC) (d m s np nR : ℕ) : ℕ :=
  2 * clBound CL d m s np nR + 2 * RelabelEncW.alloc m (gensB d s np) nR nR +
    (2 * (m + 1) + citedPolyBound C.c (m + gensB d s np))

/-- The instructions of the canonization phase. -/
def canonTime (C : MembershipCode O) (CL : CanonLabelingCode OC) (d m s np nR : ℕ) : ℕ :=
  2 * clBound CL d m s np nR + 2 * RelabelEncW.time m (gensB d s np) nR nR +
    ObjEqW.objEqTime C m (gensB d s np) nR nR + 60

theorem citedExpPolyBound_mono (c k : ℕ) {s s' : ℕ} (h : s ≤ s') :
    citedExpPolyBound c k s ≤ citedExpPolyBound c k s' := by
  unfold citedExpPolyBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)

/-- The [SW19] cost at an encoding is within `clBound`. -/
theorem cl_le_clBound (CL : CanonLabelingCode OC) {d m : ℕ} (O : MembershipOracle)
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m)))
    {R X : List (Record d)} (hX : X.length ≤ R.length) :
    citedExpPolyBound CL.c m (m + hfObjSize (encodeIn O Q gens perms R X) + (symGens m).length) ≤
      clBound CL d m gens.length perms.length R.length := by
  unfold clBound
  refine citedExpPolyBound_mono _ _ ?_
  rw [SymGensF.length_symGens]
  have h := hfObjSize_encodeIn_le O Q gens perms R X
  have h2 : R.length * (X.length * (gens.length + 2 * (d * d) + 2) + 1) ≤
      R.length * (R.length * (gens.length + 2 * (d * d) + 2) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hX) 1)
  unfold encBound
  omega

/-- The canonical form of an encoding, as an object of the encoding shape. -/
theorem canonForm_encodeIn (CL : CanonLabelingOracle) {d m : ℕ} (O : MembershipOracle)
    (Q : Matrix (Fin d) (Fin d) ℚ) (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m)))
    (R X : List (Record d)) :
    canonForm CL (encodeIn O Q gens perms R X) =
      encNode ((encCells O Q gens perms R X).map
          (List.map (relabelCoset (CL.run (encodeIn O Q gens perms R X) 1 (symGens m)).1)))
        (1 * (CL.run (encodeIn O Q gens perms R X) 1 (symGens m)).1⁻¹)
        (perms.map fun s => (CL.run (encodeIn O Q gens perms R X) 1 (symGens m)).1 * s *
          (CL.run (encodeIn O Q gens perms R X) 1 (symGens m)).1⁻¹) := by
  unfold canonForm
  conv_lhs => arg 2; rw [encodeIn_eq_encNode]
  exact relabelObj_encNode _ _ _ _

/-- Size bounds of the cells of an encoding. -/
theorem bounds_encCells {d m : ℕ} (O : MembershipOracle) (Q : Matrix (Fin d) (Fin d) ℚ)
    (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m))) (R X : List (Record d))
    (hX : X.length ≤ R.length) :
    (encCells O Q gens perms R X).length ≤ R.length ∧
      (∀ c ∈ encCells O Q gens perms R X, c.length ≤ R.length) ∧
      (∀ c ∈ encCells O Q gens perms R X, ∀ a ∈ c, a.2.length ≤ gensB d gens.length perms.length) :=
  ⟨length_encCells_le O Q gens perms R X,
    fun c hc => (length_le_of_mem_encCells O Q gens perms R X hc).trans hX,
    fun c hc a ha => by
      have := gens_le_of_mem_encCells O Q gens perms R X hc ha
      unfold gensB; omega⟩

/-- Relabeling keeps the size bounds. -/
theorem bounds_relabel {N : ℕ} (φ : Equiv.Perm (Fin N)) {cells : List (List (Coset N))}
    {nc na s : ℕ} (h₁ : cells.length ≤ nc) (h₂ : ∀ c ∈ cells, c.length ≤ na)
    (h₃ : ∀ c ∈ cells, ∀ a ∈ c, a.2.length ≤ s) :
    (cells.map (List.map (relabelCoset φ))).length ≤ nc ∧
      (∀ c ∈ cells.map (List.map (relabelCoset φ)), c.length ≤ na) ∧
      (∀ c ∈ cells.map (List.map (relabelCoset φ)), ∀ a ∈ c, a.2.length ≤ s) := by
  refine ⟨by rw [List.length_map]; exact h₁, fun c hc => ?_, fun c hc a ha => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map]; exact h₂ c₀ hc₀
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    simp only [relabelCoset, List.length_map]
    exact h₃ c₀ hc₀ a₀ ha₀

set_option maxHeartbeats 8000000 in
theorem canon_exec (C : MembershipCode O) (CL : CanonLabelingCode OC) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (128 + bk C CL)) {d m F : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {X Y : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hvv : x.regs vv = 2 ^ w - 1)
    (hEX : HFObjAt w x.mem (x.regs eX) (encodeIn O Q gens perms (X ++ Y) X) F)
    (hEY : HFObjAt w x.mem (x.regs eY) (encodeIn O Q gens perms (X ++ Y) Y) F)
    (hsg : PermListAt w x.mem (x.regs sg) (symGens m) F)
    (hid : PermAt w x.mem (x.regs idp) (1 : Equiv.Perm (Fin m)) F)
    (hfit : Fits w (F + canonAlloc C CL d m gens.length perms.length (X.length + Y.length))) :
    ∃ y, ExecWithin w (canon C CL) x y
        (canonTime C CL d m gens.length perms.length (X.length + Y.length)) ∧
      y.regs fl = (objEqTest O (canonForm OC (encodeIn O Q gens perms (X ++ Y) X))
        (canonForm OC (encodeIn O Q gens perms (X ++ Y) Y))).toNat ∧
      PermAt w y.mem (y.regs lX) (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1
        (y.regs frontier) ∧
      PermListAt w y.mem (y.regs hX)
        (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).2 (y.regs frontier) ∧
      PermAt w y.mem (y.regs lY) (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + canonAlloc C CL d m gens.length perms.length (X.length + Y.length) ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lX → r ≠ hX → r ≠ lY → r ≠ cX → r ≠ cY →
        r ≠ fl → r ≠ frontier → y.regs r = x.regs r := by
  have hlenR : (X ++ Y).length = X.length + Y.length := List.length_append
  have hal : canonAlloc C CL d m gens.length perms.length (X.length + Y.length) =
      2 * clBound CL d m gens.length perms.length (X.length + Y.length) +
        2 * RelabelEncW.alloc m (gensB d gens.length perms.length) (X.length + Y.length)
          (X.length + Y.length) +
        (2 * (m + 1) + citedPolyBound C.c (m + gensB d gens.length perms.length)) := rfl
  have hT₁ := cl_le_clBound CL O Q gens perms (R := X ++ Y) (X := X) (by rw [hlenR]; omega)
  have hT₂ := cl_le_clBound CL O Q gens perms (R := X ++ Y) (X := Y) (by rw [hlenR]; omega)
  rw [hlenR] at hT₁ hT₂
  obtain ⟨cb₁, cb₂, cb₃⟩ := bounds_encCells O Q gens perms (X ++ Y) X (by rw [hlenR]; omega)
  obtain ⟨cy₁, cy₂, cy₃⟩ := bounds_encCells O Q gens perms (X ++ Y) Y (by rw [hlenR]; omega)
  rw [hlenR] at cb₁ cb₂ cy₁ cy₂
  have hpS : perms.length ≤ gensB d gens.length perms.length := by unfold gensB; omega
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18⟩ :=
    clroles C CL
  unfold canon
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (128 + bk C CL), r.val < 96 → x₁.regs r = x.regs r := by
    intro r hr
    have n₁ : r ≠ kX := (cb_ne C CL _ _ r (by omega)).symm
    have n₂ : r ≠ kRho := (cb_ne C CL _ _ r (by omega)).symm
    have n₃ : r ≠ kS := (cb_ne C CL _ _ r (by omega)).symm
    have n₄ : r ≠ kBeta := (cb_ne C CL _ _ r (by omega)).symm
    have n₅ : r ≠ kHalf := (cb_ne C CL _ _ r (by omega)).symm
    have n₆ : r ≠ kFr := (cb_ne C CL _ _ r (by omega)).symm
    subst hx₁; wram_simp
  wram_call (CL.exec (x₁.comap (clBank C CL)) (N := m) (f := F)
      (X := encodeIn O Q gens perms (X ++ Y) X) (ρ := 1) (S := symGens m) hw
      (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
      (by show x₁.regs kFr = F; subst hx₁; wram_simp [hF])
      (by show HFObjAt w x₁.mem (x₁.regs kX) (encodeIn O Q gens perms (X ++ Y) X) F
          rw [em₁]; subst hx₁; wram_simp; exact hEX)
      (by show PermAt w x₁.mem (x₁.regs kRho) (1 : Equiv.Perm (Fin m)) F
          rw [em₁]; subst hx₁; wram_simp; exact hid)
      (by show PermListAt w x₁.mem (x₁.regs kS) (symGens m) F
          rw [em₁]; subst hx₁; wram_simp; exact hsg)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (cb_injective C CL _) with z₁ ⟨⟨⟨hrep₁, hgens₁⟩, hlo₁, hhi₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun j => cb_ne C CL _ j r hr
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, z₁.regs kFr = F₁ := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, z₁.regs kRep = L₁ := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ H₁, z₁.regs kGens = H₁ := ⟨_, rfl⟩
  replace hrep₁ : PermAt w z₁.mem L₁ (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1
      (symGens m)).1 F₁ := by rw [← hL₁, ← hF₁]; exact hrep₁
  replace hgens₁ : PermListAt w z₁.mem H₁ (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1
      (symGens m)).2 F₁ := by rw [← hH₁, ← hF₁]; exact hgens₁
  replace hlo₁ : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  replace hhi₁ : F₁ ≤ F + citedExpPolyBound CL.c m
      (m + hfObjSize (encodeIn O Q gens perms (X ++ Y) X) + (symGens m).length) := by
    rw [← hF₁]; exact hhi₁
  have m₁ : ∀ c < F, z₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have z₁own : ∀ r : Fin (128 + bk C CL), r.val < 96 → z₁.regs r = x.regs r := fun r hr => by
    rw [k₁ r (by omega), g₁ r hr]
  clear hframe₁ hmem₁
  wram_exec [hL₁, hH₁, hF₁, z₁own eY (by simp), z₁own idp (by simp), z₁own sg (by simp),
    z₁own beta (by simp), z₁own half (by simp)]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = z₁.mem := by subst hx₂; rfl
  have g₂ : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lX → r ≠ hX → r ≠ frontier →
      x₂.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ kX := (cb_ne C CL _ _ r (by omega)).symm
    have n₂ : r ≠ kRho := (cb_ne C CL _ _ r (by omega)).symm
    have n₃ : r ≠ kS := (cb_ne C CL _ _ r (by omega)).symm
    have n₄ : r ≠ kBeta := (cb_ne C CL _ _ r (by omega)).symm
    have n₅ : r ≠ kHalf := (cb_ne C CL _ _ r (by omega)).symm
    have n₆ : r ≠ kFr := (cb_ne C CL _ _ r (by omega)).symm
    rw [← z₁own r hr]; subst hx₂; wram_simp
  wram_call (CL.exec (x₂.comap (clBank C CL)) (N := m) (f := F₁)
      (X := encodeIn O Q gens perms (X ++ Y) Y) (ρ := 1) (S := symGens m) hw
      (by show x₂.regs kBeta = radix w; subst hx₂; wram_simp [hbeta])
      (by show x₂.regs kHalf = w / 2; subst hx₂; wram_simp [hhalf])
      (by show x₂.regs kFr = F₁; subst hx₂; wram_simp)
      (by show HFObjAt w x₂.mem (x₂.regs kX) (encodeIn O Q gens perms (X ++ Y) Y) F₁
          rw [em₂]; subst hx₂; wram_simp
          exact CanonTransW.hfObjAt_mono (hEY.mono_mem m₁) hlo₁)
      (by show PermAt w x₂.mem (x₂.regs kRho) (1 : Equiv.Perm (Fin m)) F₁
          rw [em₂]; subst hx₂; wram_simp; exact (hid.mono_mem m₁).mono hlo₁)
      (by show PermListAt w x₂.mem (x₂.regs kS) (symGens m) F₁
          rw [em₂]; subst hx₂; wram_simp; exact (hsg.mono_mem m₁).mono hlo₁)
      (hfit.of_le (by rw [hal]; omega)))
    renamed (cb_injective C CL _) with z₂ ⟨⟨⟨hrep₂, -⟩, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₂.regs r = x₂.regs r :=
    fun r hr => hframe₂ r fun j => cb_ne C CL _ j r hr
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, z₂.regs kFr = F₂ := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, z₂.regs kRep = L₂ := ⟨_, rfl⟩
  replace hrep₂ : PermAt w z₂.mem L₂ (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1
      (symGens m)).1 F₂ := by rw [← hL₂, ← hF₂]; exact hrep₂
  replace hlo₂ : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  replace hhi₂ : F₂ ≤ F₁ + citedExpPolyBound CL.c m
      (m + hfObjSize (encodeIn O Q gens perms (X ++ Y) Y) + (symGens m).length) := by
    rw [← hF₂]; exact hhi₂
  have m₂ : ∀ c < F₁, z₂.mem c = z₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have z₂own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lX → r ≠ hX → r ≠ frontier →
      z₂.regs r = x.regs r := fun r hr h₁ h₂ h₃ => by rw [k₂ r (by omega), g₂ r hr h₁ h₂ h₃]
  have z₂lX : z₂.regs lX = L₁ := by
    rw [k₂ lX (by simp)]; subst hx₂; wram_simp
  clear hframe₂ hmem₂
  wram_exec [hL₂, hF₂, z₂own eX (by simp) (by simp) (by simp) (by simp), z₂lX,
    z₂own vv (by simp) (by simp) (by simp) (by simp)]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = z₂.mem := by subst hx₃; rfl
  have m₂₀ : ∀ c < F, x₃.mem c = x.mem c := fun c hc => by
    rw [em₃, m₂ c (by omega), m₁ c hc]
  have hEX₃ : HFObjAt w x₃.mem (x₃.regs rE)
      (encNode (encCells O Q gens perms (X ++ Y) X) 1 perms) F₂ := by
    have e : x₃.regs rE = x.regs eX := by subst hx₃; wram_simp
    rw [e, ← encodeIn_eq_encNode]
    exact CanonTransW.hfObjAt_mono (hEX.mono_mem m₂₀) (by omega)
  have hφ₃ : PermAt w x₃.mem (x₃.regs rPhi)
      (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1 F₂ := by
    have e : x₃.regs rPhi = L₁ := by subst hx₃; wram_simp
    rw [e, em₃]; exact (hrep₁.mono_mem m₂).mono hlo₂
  wram_call (RelabelEncW.exec (x₃.comap (relBank C CL)) (N := m) (F := F₂)
      (s := gensB d gens.length perms.length) (nc := X.length + Y.length)
      (nA := X.length + Y.length)
      (φ := (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1)
      (cells := encCells O Q gens perms (X ++ Y) X) (ρ := 1) (S := perms)
      (by show x₃.regs rFr = F₂; subst hx₃; wram_simp)
      (by show x₃.regs rVv = 2 ^ w - 1; subst hx₃; wram_simp [hvv])
      hEX₃ hφ₃ cb₁ cb₂ cb₃ hpS (hfit.of_le (by rw [hal]; omega)))
    renamed (cb_injective C CL _) with z₃ ⟨⟨hC₃, hlo₃, hhi₃, hmem₃, -, -, -⟩, hframe₃⟩
  have k₃ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₃.regs r = x₃.regs r :=
    fun r hr => hframe₃ r fun j => cb_ne C CL _ j r hr
  obtain ⟨F₃, hF₃⟩ : ∃ F₃, z₃.regs rFr = F₃ := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃r⟩ : ∃ C₃, z₃.regs rRes = C₃ := ⟨_, rfl⟩
  replace hC₃ : HFObjAt w z₃.mem C₃ (relabelObj (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1
      (symGens m)).1 (encNode (encCells O Q gens perms (X ++ Y) X) 1 perms)) F₃ := by
    rw [← hC₃r, ← hF₃]; exact hC₃
  replace hlo₃ : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  replace hhi₃ : F₃ ≤ F₂ + RelabelEncW.alloc m (gensB d gens.length perms.length)
      (X.length + Y.length) (X.length + Y.length) := by rw [← hF₃]; exact hhi₃
  have m₃ : ∀ c < F₂, z₃.mem c = z₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  have z₃own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lX → r ≠ hX → r ≠ lY →
      r ≠ frontier → z₃.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ => by
    rw [k₃ r (by omega)]; subst hx₃; wram_simp
    · exact z₂own r hr h₁ h₂ h₄
  have z₃lY : z₃.regs lY = L₂ := by rw [k₃ lY (by simp)]; subst hx₃; wram_simp
  clear hframe₃ hmem₃
  wram_exec [hC₃r, hF₃, z₃own eY (by simp) (by simp) (by simp) (by simp) (by simp), z₃lY,
    z₃own vv (by simp) (by simp) (by simp) (by simp) (by simp)]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = z₃.mem := by subst hx₄; rfl
  have m₃₀ : ∀ c < F, x₄.mem c = x.mem c := fun c hc => by
    rw [em₄, m₃ c (by omega), m₂ c (by omega), m₁ c hc]
  have hEY₄ : HFObjAt w x₄.mem (x₄.regs rE)
      (encNode (encCells O Q gens perms (X ++ Y) Y) 1 perms) F₃ := by
    have e : x₄.regs rE = x.regs eY := by subst hx₄; wram_simp
    rw [e, ← encodeIn_eq_encNode]
    exact CanonTransW.hfObjAt_mono (hEY.mono_mem m₃₀) (by omega)
  have hφ₄ : PermAt w x₄.mem (x₄.regs rPhi)
      (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1 F₃ := by
    have e : x₄.regs rPhi = L₂ := by subst hx₄; wram_simp
    rw [e, em₄]; exact (hrep₂.mono_mem m₃).mono hlo₃
  wram_call (RelabelEncW.exec (x₄.comap (relBank C CL)) (N := m) (F := F₃)
      (s := gensB d gens.length perms.length) (nc := X.length + Y.length)
      (nA := X.length + Y.length)
      (φ := (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1)
      (cells := encCells O Q gens perms (X ++ Y) Y) (ρ := 1) (S := perms)
      (by show x₄.regs rFr = F₃; subst hx₄; wram_simp)
      (by show x₄.regs rVv = 2 ^ w - 1; subst hx₄; wram_simp [hvv])
      hEY₄ hφ₄ cy₁ cy₂ cy₃ hpS (hfit.of_le (by rw [hal]; omega)))
    renamed (cb_injective C CL _) with z₄ ⟨⟨hC₄, hlo₄, hhi₄, hmem₄, -, -, -⟩, hframe₄⟩
  have k₄ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₄.regs r = x₄.regs r :=
    fun r hr => hframe₄ r fun j => cb_ne C CL _ j r hr
  obtain ⟨F₄, hF₄⟩ : ∃ F₄, z₄.regs rFr = F₄ := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄r⟩ : ∃ C₄, z₄.regs rRes = C₄ := ⟨_, rfl⟩
  replace hC₄ : HFObjAt w z₄.mem C₄ (relabelObj (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1
      (symGens m)).1 (encNode (encCells O Q gens perms (X ++ Y) Y) 1 perms)) F₄ := by
    rw [← hC₄r, ← hF₄]; exact hC₄
  replace hlo₄ : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  replace hhi₄ : F₄ ≤ F₃ + RelabelEncW.alloc m (gensB d gens.length perms.length)
      (X.length + Y.length) (X.length + Y.length) := by rw [← hF₄]; exact hhi₄
  have m₄ : ∀ c < F₃, z₄.mem c = z₃.mem c := fun c hc => by rw [hmem₄ c hc, em₄]
  have z₄own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lX → r ≠ hX → r ≠ lY → r ≠ cX →
      r ≠ frontier → z₄.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ => by
    rw [k₄ r (by omega)]; subst hx₄; wram_simp
    · exact z₃own r hr h₁ h₂ h₃ h₅
  have z₄cX : z₄.regs cX = C₃ := by rw [k₄ cX (by simp)]; subst hx₄; wram_simp
  clear hframe₄ hmem₄
  wram_exec [hC₄r, hF₄, z₄cX, z₄own beta (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp), z₄own half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    z₄own one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    z₄own zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta, hhalf, hone,
    hzero]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = z₄.mem := by subst hx₅; rfl
  obtain ⟨ax₁, ax₂, ax₃⟩ := bounds_relabel
    (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1 cb₁ cb₂ cb₃
  obtain ⟨ay₁, ay₂, ay₃⟩ := bounds_relabel
    (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1 cy₁ cy₂ cy₃
  have hcX₅ : HFObjAt w x₅.mem (x₅.regs qA)
      (encNode ((encCells O Q gens perms (X ++ Y) X).map
          (List.map (relabelCoset (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1)))
        (1 * (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1⁻¹)
        (perms.map fun s => (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1 * s *
          (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1⁻¹)) F₄ := by
    have e : x₅.regs qA = C₃ := by subst hx₅; wram_simp
    rw [e, em₅, ← relabelObj_encNode]
    exact CanonTransW.hfObjAt_mono (hC₃.mono_mem m₄) hlo₄
  have hcY₅ : HFObjAt w x₅.mem (x₅.regs qB)
      (encNode ((encCells O Q gens perms (X ++ Y) Y).map
          (List.map (relabelCoset (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1)))
        (1 * (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1⁻¹)
        (perms.map fun s => (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1 * s *
          (OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1⁻¹)) F₄ := by
    have e : x₅.regs qB = C₄ := by subst hx₅; wram_simp
    rw [e, em₅, ← relabelObj_encNode]
    exact hC₄
  wram_call (ObjEqW.objEq_exec C hw (x₅.comap (eqBank C CL)) (N := m) (F := F₄)
      (s := gensB d gens.length perms.length) (nc := X.length + Y.length)
      (na := X.length + Y.length)
      (by show x₅.regs qBeta = radix w; subst hx₅; wram_simp)
      (by show x₅.regs qHalf = w / 2; subst hx₅; wram_simp)
      (by show x₅.regs qFr = F₄; subst hx₅; wram_simp)
      (by show x₅.regs qOne = 1; subst hx₅; wram_simp)
      (by show x₅.regs qZero = 0; subst hx₅; wram_simp)
      hcX₅ hcY₅ ax₁ ax₂ ay₂ ax₃ ay₃ (by rw [List.length_map]; exact hpS)
      (by rw [List.length_map]; exact hpS) (hfit.of_le (by rw [hal]; omega)))
    renamed (cb_injective C CL _) with z₅ ⟨⟨hfl₅, hmem₅, -⟩, hframe₅⟩
  have k₅ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₅.regs r = x₅.regs r :=
    fun r hr => hframe₅ r fun j => cb_ne C CL _ j r hr
  have m₅ : ∀ c < F₄, z₅.mem c = z₄.mem c := fun c hc => by rw [hmem₅ c hc, em₅]
  replace hfl₅ : z₅.regs qFl = (objEqTest O (canonForm OC (encodeIn O Q gens perms (X ++ Y) X))
      (canonForm OC (encodeIn O Q gens perms (X ++ Y) Y))).toNat := by
    rw [canonForm_encodeIn, canonForm_encodeIn]; exact hfl₅
  have z₅own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lX → r ≠ hX → r ≠ lY → r ≠ cX →
      r ≠ cY → r ≠ frontier → z₅.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [k₅ r (by omega)]; subst hx₅; wram_simp
    · exact z₄own r hr h₁ h₂ h₃ h₄ h₆
  have z₅lX : z₅.regs lX = L₁ := by
    rw [k₅ lX (by simp)]; subst hx₅; wram_simp; rw [k₄ lX (by simp)]; subst hx₄; wram_simp
    rw [k₃ lX (by simp)]; subst hx₃; wram_simp [z₂lX]
  have z₅hX : z₅.regs hX = H₁ := by
    rw [k₅ hX (by simp)]; subst hx₅; wram_simp; rw [k₄ hX (by simp)]; subst hx₄; wram_simp
    rw [k₃ hX (by simp)]; subst hx₃; wram_simp; rw [k₂ hX (by simp)]; subst hx₂; wram_simp
  have z₅lY : z₅.regs lY = L₂ := by
    rw [k₅ lY (by simp)]; subst hx₅; wram_simp; rw [k₄ lY (by simp)]; subst hx₄; wram_simp [z₃lY]
  have z₅fr : z₅.regs frontier = F₄ := by
    rw [k₅ frontier (by simp)]; subst hx₅; wram_simp
  have hmF₁ : ∀ c < F₁, z₅.mem c = z₁.mem c := fun c hc => by
    rw [m₅ c (by omega), m₄ c (by omega), m₃ c (by omega), m₂ c hc]
  have hmF₂ : ∀ c < F₂, z₅.mem c = z₂.mem c := fun c hc => by
    rw [m₅ c (by omega), m₄ c (by omega), m₃ c hc]
  clear hframe₅ hmem₅
  wram_exec [hfl₅]
  refine ⟨by unfold canonTime; omega, by wram_simp, ?_, ?_, ?_, by wram_simp [z₅fr]; omega,
    by wram_simp [z₅fr]; rw [hal]; omega, fun c hc => ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · wram_simp [z₅lX, z₅fr]
    exact (hrep₁.mono_mem hmF₁).mono (by omega)
  · wram_simp [z₅hX, z₅fr]
    exact (hgens₁.mono_mem hmF₁).mono (by omega)
  · wram_simp [z₅lY, z₅fr]
    exact (hrep₂.mono_mem hmF₂).mono (by omega)
  · wram_simp
    rw [hmF₁ c (by omega), m₁ c hc]
  · wram_simp
    exact z₅own r hr h₁ h₂ h₃ h₄ h₅ h₇

/-! #### Back to matrices -/

/-- The bank of `ToMatJW`. -/
abbrev matBank (C : MembershipCode O) (CL : CanonLabelingCode OC) :
    Fin (32 + (C.r + 98)) → Fin (128 + bk C CL) := cb C CL (by unfold bk; omega)
/-- `ToMatJW` in its bank. -/
def matCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  (ToMatJW.program C).rename (matBank C CL)
/-- `PermInv` in the fixed bank. -/
def invCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  PermInv.program.rename (pBank C CL)
/-- `PermMul` in the fixed bank. -/
def mulCode (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  PermMul.program.rename (pBank C CL)

/-- Bank register `ToMatJW.pp`. -/
abbrev tPp : Fin (128 + bk C CL) := ⟨128 + 0, by unfold bk; omega⟩
/-- Bank register `ToMatJW.pg`. -/
abbrev tPg : Fin (128 + bk C CL) := ⟨128 + 1, by unfold bk; omega⟩
/-- Bank register `ToMatJW.ph`. -/
abbrev tPh : Fin (128 + bk C CL) := ⟨128 + 2, by unfold bk; omega⟩
/-- Bank register `ToMatJW.dd`. -/
abbrev tDd : Fin (128 + bk C CL) := ⟨128 + 3, by unfold bk; omega⟩
/-- Bank register `ToMatJW.beta`. -/
abbrev tBeta : Fin (128 + bk C CL) := ⟨128 + 4, by unfold bk; omega⟩
/-- Bank register `ToMatJW.half`. -/
abbrev tHalf : Fin (128 + bk C CL) := ⟨128 + 5, by unfold bk; omega⟩
/-- Bank register `ToMatJW.frontier`. -/
abbrev tFr : Fin (128 + bk C CL) := ⟨128 + 6, by unfold bk; omega⟩
/-- Bank register `ToMatJW.res`. -/
abbrev tRes : Fin (128 + bk C CL) := ⟨128 + 7, by unfold bk; omega⟩
/-- Bank register `PermInv.pa`. -/
abbrev iPa : Fin (128 + bk C CL) := ⟨96 + 0, by omega⟩
/-- Bank register `PermInv.frontier`. -/
abbrev iFr : Fin (128 + bk C CL) := ⟨96 + 2, by omega⟩
/-- Bank register `PermInv.res`. -/
abbrev iRes : Fin (128 + bk C CL) := ⟨96 + 3, by omega⟩
/-- Bank register `PermMul.pa`. -/
abbrev uPa : Fin (128 + bk C CL) := ⟨96 + 0, by omega⟩
/-- Bank register `PermMul.pb`. -/
abbrev uPb : Fin (128 + bk C CL) := ⟨96 + 1, by omega⟩
/-- Bank register `PermMul.frontier`. -/
abbrev uFr : Fin (128 + bk C CL) := ⟨96 + 2, by omega⟩
/-- Bank register `PermMul.res`. -/
abbrev uRes : Fin (128 + bk C CL) := ⟨96 + 3, by omega⟩

/-- Generator `jt` of the source output coset: `toMatJ` (`ToMatJW`), stored in the reserved cell. -/
def genBody (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  ram[
  tt ← hX + one; tt ← tt + jt; tt ← *tt;
  tPp ← pp; tPg ← tt; tPh ← ph; tDd ← dd; tBeta ← beta; tHalf ← half; tFr ← frontier;
  ⟪matCode C CL⟫; frontier ← tFr; tt ← rb + jt; *tt ← tRes; jt ← jt + one ]

/-- All generators. -/
def genLoop (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  .loop (.lt jt jn) (genBody C CL)

/-- The invariant of the generator loop after `j` generators, from the state `y₀` at its start;
`V` is the address of the output list. -/
def GInv (C : MembershipCode O) (CL : CanonLabelingCode OC) (w : ℕ) (y₀ : Data (128 + bk C CL))
    {d m : ℕ} (gens : List (GL (Fin d) ℤ)) (perms : List (Equiv.Perm (Fin m)))
    (H : List (Equiv.Perm (Fin m))) (V A j : ℕ) (y : Data (128 + bk C CL)) : Prop :=
  (∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ frontier → r ≠ jt → r ≠ tt →
      y.regs r = y₀.regs r) ∧
    V + 1 + H.length ≤ y.regs frontier ∧ y.regs frontier ≤ V + 1 + H.length + j * A ∧
    (∀ c < V + 1, y.mem c = y₀.mem c) ∧
    (∀ i (hi : i < H.length), i < j →
      GLPairAt w y.mem (y.mem (V + 1 + i)) (toMatJ O gens perms H[i]) (y.regs frontier)) ∧
    (∀ i, j ≤ i → i < H.length → y.mem (V + 1 + i) = 2 ^ w - 1)

set_option maxHeartbeats 2000000 in
theorem gen_step (C : MembershipCode O) (CL : CanonLabelingCode OC) {w : ℕ} (hw : 2 ≤ w)
    {y₀ : Data (128 + bk C CL)} {d m L F₀ V HP : ℕ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {H : List (Equiv.Perm (Fin m))}
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hone : y₀.regs one = 1)
    (hd : y₀.regs dd = d) (hrb : y₀.regs rb = V + 1) (hhX : y₀.regs hX = HP) (hF₀ : F₀ ≤ V)
    (hperms : PermListAt w y₀.mem (y₀.regs pp) perms F₀)
    (hgp : GLPairListAt w y₀.mem (y₀.regs ph) gens F₀)
    (hH : PermListAt w y₀.mem HP H F₀)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hfit : Fits w (V + 1 + H.length + H.length * ToMatJW.alloc C perms.length m d L))
    (y : Data (128 + bk C CL))
    (hy : GInv C CL w y₀ gens perms H V (ToMatJW.alloc C perms.length m d L) (y.regs jt) y)
    (hlt : y.regs jt < H.length) :
    ∃ y', ExecWithin w (genBody C CL) y y' (ToMatJW.time C perms.length m d L + 20) ∧
      GInv C CL w y₀ gens perms H V (ToMatJW.alloc C perms.length m d L) (y.regs jt + 1) y' ∧
      y'.regs jt = y.regs jt + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jt = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨ykeep, ylo, yhi, ymem, ydone, ysent⟩ := hy
  obtain ⟨Fc, hFc⟩ : ∃ Fc, y.regs frontier = Fc := ⟨_, rfl⟩
  rw [hFc] at ylo yhi ydone
  set A := ToMatJW.alloc C perms.length m d L with hA
  have hjA : (j + 1) * A ≤ H.length * A := Nat.mul_le_mul_right A (by omega)
  have hjA' : (j + 1) * A = j * A + A := Nat.succ_mul _ _
  have hHf := hH.1
  have yk : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ frontier → r ≠ jt → r ≠ tt →
      y.regs r = y₀.regs r := ykeep
  have yhX : y.regs hX = HP := by rw [yk hX (by simp) (by simp) (by simp) (by simp), hhX]
  have yone : y.regs one = 1 := by rw [yk one (by simp) (by simp) (by simp) (by simp), hone]
  have yrb : y.regs rb = V + 1 := by rw [yk rb (by simp) (by simp) (by simp) (by simp), hrb]
  have hrd : y.mem (HP + 1 + j) = y₀.mem (HP + 1 + j) := ymem _ (by omega)
  have hP : PermAt w y₀.mem (y₀.mem (HP + 1 + j)) H[j] F₀ := hH.2.2 j hlt
  have f1 : Fits w (HP + 1) := hfit.of_le (by omega)
  have f2 : Fits w (HP + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (V + 1 + j) := hfit.of_le (by omega)
  have f4 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold genBody
  wram_exec [yhX, yone, hj, hrd, hFc]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have hm₀ : ∀ c < F₀, x₁.mem c = y₀.mem c := fun c hc => by rw [em₁, ymem c (by omega)]
  have g₁ : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ tt → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ tPp := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : r ≠ tPg := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : r ≠ tPh := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : r ≠ tDd := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : r ≠ tBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : r ≠ tHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : r ≠ tFr := Fin.ne_of_val_ne (by simp; omega)
    subst hx₁; wram_simp
  wram_call (ToMatJW.exec C hw (x₁.comap (matBank C CL)) (d := d) (m := m) (gens := gens)
      (perms := perms) (π := H[j]) (f := Fc) (L := L)
      (by show x₁.regs tBeta = radix w; subst hx₁; wram_simp
          rw [yk beta (by simp) (by simp) (by simp) (by simp), hbeta])
      (by show x₁.regs tHalf = w / 2; subst hx₁; wram_simp
          rw [yk half (by simp) (by simp) (by simp) (by simp), hhalf])
      (by show x₁.regs tFr = Fc; subst hx₁; wram_simp)
      (by show PermListAt w x₁.mem (x₁.regs tPp) perms Fc
          have e : x₁.regs tPp = y₀.regs pp := by
            subst hx₁; wram_simp; rw [yk pp (by simp) (by simp) (by simp) (by simp)]
          rw [e]; exact (hperms.mono_mem hm₀).mono (by omega))
      (by show PermAt w x₁.mem (x₁.regs tPg) H[j] Fc
          have e : x₁.regs tPg = y₀.mem (HP + 1 + j) := by subst hx₁; wram_simp
          rw [e]; exact (hP.mono_mem hm₀).mono (by omega))
      (by show GLPairListAt w x₁.mem (x₁.regs tPh) gens Fc
          have e : x₁.regs tPh = y₀.regs ph := by
            subst hx₁; wram_simp; rw [yk ph (by simp) (by simp) (by simp) (by simp)]
          rw [e]; exact (hgp.mono_mem hm₀).mono (by omega))
      (by show x₁.regs tDd = d; subst hx₁; wram_simp
          rw [yk dd (by simp) (by simp) (by simp) (by simp), hd])
      hL (hfit.of_le (by omega)))
    renamed (cb_injective C CL _) with z₁ ⟨⟨hG₁, hlo₁, hhi₁, hmem₁, -⟩, hframe₁⟩
  have k₁ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₁.regs r = x₁.regs r :=
    fun r hr => hframe₁ r fun j => cb_ne C CL _ j r hr
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, z₁.regs tFr = F₁ := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, z₁.regs tRes = R₁ := ⟨_, rfl⟩
  replace hG₁ : GLPairAt w z₁.mem R₁ (toMatJ O gens perms H[j]) F₁ := by
    rw [← hR₁, ← hF₁]; exact hG₁
  replace hlo₁ : Fc ≤ F₁ := by rw [← hF₁]; exact hlo₁
  replace hhi₁ : F₁ ≤ Fc + A := by rw [← hF₁]; exact hhi₁
  have hm₁ : ∀ c < Fc, z₁.mem c = y.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have z₁k : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ tt → z₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [k₁ r (by omega), g₁ r hr h₁]
  have z₁rb : z₁.regs rb = V + 1 := by rw [z₁k rb (by simp) (by simp), yrb]
  have z₁jt : z₁.regs jt = j := by rw [z₁k jt (by simp) (by simp), hj]
  have z₁one : z₁.regs one = 1 := by rw [z₁k one (by simp) (by simp), yone]
  have hsj : z₁.mem (V + 1 + j) = 2 ^ w - 1 := by
    rw [hm₁ _ (by omega)]; exact ysent j le_rfl hlt
  have hFF : Fits w F₁ := hfit.of_le (by omega)
  have hcg := CanonTransW.update_of_sent (v := R₁) hsj
  clear hframe₁ hmem₁
  wram_exec [hF₁, z₁rb, z₁jt, hR₁, z₁one]
  refine ⟨⟨fun r hr h₁ h₂ h₃ => ?_, by wram_simp; omega, by wram_simp; rw [hjA']; omega,
    fun c hc => ?_, fun i hi hij => ?_, fun i hij hi => ?_⟩, by wram_simp⟩
  · wram_simp
    rw [z₁k r hr h₃, yk r hr h₁ h₂ h₃]
  · wram_simp
    rw [hm₁ c (by omega), ymem c hc]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · wram_simp
      rw [hm₁ _ (by omega)]
      exact GLPairAt.congr_sent hw hFF
        (((ydone i hi hij).mono_mem hm₁).mono hlo₁) hcg
    · wram_simp
      exact GLPairAt.congr_sent hw hFF hG₁ hcg
  · wram_simp
    rw [hm₁ _ (by omega)]
    exact ysent i (by omega) hi

/-- **Back to matrices**: for equal canonical forms, `ℓ_Y⁻¹ ℓ_X` (`PermInv`, `PermMul`) and its
matrix (`ToMatJW`), then the generators of the source output coset converted one by one into a
reserved, sentinel-filled list; otherwise the flag `0`. -/
def back (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  ram[
  if fl = one then [
    iPa ← lY; iFr ← frontier; ⟪invCode C CL⟫; lYi ← iRes; frontier ← iFr;
    uPa ← lYi; uPb ← lX; uFr ← frontier; ⟪mulCode C CL⟫; pi ← uRes; frontier ← uFr;
    tPp ← pp; tPg ← pi; tPh ← ph; tDd ← dd; tBeta ← beta; tHalf ← half; tFr ← frontier;
    ⟪matCode C CL⟫; ra ← tRes; frontier ← tFr;
    jn ← *hX; rh ← frontier; *rh ← jn; rb ← rh + one; tt ← rb + jn; frontier ← tt;
    jt ← #0; ⟪CanonTransW.fill tt rb jt jn vv one⟫;
    jt ← #0; ⟪genLoop C CL⟫; ok ← one ]
  else [ ok ← zero ] ]

/-- The cells of the last phase, for at most `HB` output generators. -/
def backAlloc (C : MembershipCode O) (m d np L HB : ℕ) : ℕ :=
  PermInv.alloc m + PermMul.alloc m + ToMatJW.alloc C np m d L + (HB + 1) +
    HB * ToMatJW.alloc C np m d L

/-- The instructions of the last phase. -/
def backTime (C : MembershipCode O) (m d np L HB : ℕ) : ℕ :=
  PermInv.time m + PermMul.time m + ToMatJW.time C np m d L + 5 * HB +
    HB * (ToMatJW.time C np m d L + 22) + 60

set_option maxHeartbeats 8000000 in
theorem back_exec (C : MembershipCode O) (CL : CanonLabelingCode OC) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (128 + bk C CL)) {d m F L HB : ℕ} {gens : List (GL (Fin d) ℤ)}
    {perms : List (Equiv.Perm (Fin m))} {ℓX ℓY : Equiv.Perm (Fin m)}
    {H : List (Equiv.Perm (Fin m))} {b : Bool}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0) (hvv : x.regs vv = 2 ^ w - 1)
    (hd : x.regs dd = d)
    (hperms : PermListAt w x.mem (x.regs pp) perms F)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens F)
    (hlX : PermAt w x.mem (x.regs lX) ℓX F) (hlY : PermAt w x.mem (x.regs lY) ℓY F)
    (hH : PermListAt w x.mem (x.regs hX) H F) (hfl : x.regs fl = b.toNat)
    (hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c, digitLen w (g.1 r c).natAbs ≤ L)
    (hHB : H.length ≤ HB)
    (hfit : Fits w (F + backAlloc C m d perms.length L HB)) :
    ∃ y, ExecWithin w (back C CL) x y (backTime C m d perms.length L HB) ∧
      (b = false → y.regs ok = 0) ∧
      (b = true → y.regs ok = 1 ∧
        GLPairAt w y.mem (y.regs ra) (toMatJ O gens perms (ℓY⁻¹ * ℓX)) (y.regs frontier) ∧
        GLPairListAt w y.mem (y.regs rh) (H.map (toMatJ O gens perms)) (y.regs frontier)) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + backAlloc C m d perms.length L HB ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ r : Fin (128 + bk C CL), r.val < 11 → y.regs r = x.regs r := by
  have hal : backAlloc C m d perms.length L HB = PermInv.alloc m + PermMul.alloc m +
      ToMatJW.alloc C perms.length m d L + (HB + 1) + HB * ToMatJW.alloc C perms.length m d L :=
    rfl
  have hIA : PermInv.alloc m = m + 1 := rfl
  have hMA : PermMul.alloc m = m + 1 := rfl
  have hHA : H.length * ToMatJW.alloc C perms.length m d L ≤
      HB * ToMatJW.alloc C perms.length m d L := Nat.mul_le_mul_right _ hHB
  have hHT : H.length * (ToMatJW.time C perms.length m d L + 20 + 2) ≤
      HB * (ToMatJW.time C perms.length m d L + 22) := Nat.mul_le_mul hHB le_rfl
  have h1 : Fits w 1 := CanonTransW.fits_one_of_two_le hw
  unfold back
  wram_exec [hfl, hone, hzero]
  · -- equal canonical forms
    have hb : b = true := by cases b <;> simp_all
    subst hb
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (PermInv.exec (x₁.comap (pBank C CL)) (N := m) (σ := ℓY) (f := F)
        (by show x₁.regs iFr = F; subst hx₁; wram_simp [hF])
        (by show PermAt w x₁.mem (x₁.regs iPa) ℓY F; rw [em₁]; subst hx₁; wram_simp; exact hlY)
        (hfit.of_le (by rw [hal]; omega)))
      renamed (fb_injective C CL _) with z₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -⟩, hframe₁⟩
    have k₁ : ∀ r : Fin (128 + bk C CL), r.val < 96 → z₁.regs r = x₁.regs r :=
      fun r hr => hframe₁ r fun j => fb_ne C CL _ j r (Or.inl hr)
    have hres₁' : z₁.regs iRes = F := hres₁
    have hP₁r : PermAt w z₁.mem F ℓY⁻¹ (z₁.regs iFr) := hP₁
    have hfr₁e : z₁.regs iFr = F + (m + 1) := by
      have := hP₁r.1; have : z₁.regs iFr ≤ F + PermInv.alloc m := hfr₁; omega
    have hP₁' : PermAt w z₁.mem F ℓY⁻¹ (F + (m + 1)) := by rw [← hfr₁e]; exact hP₁r
    have m₁ : ∀ c < F, z₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
    have z₁own : ∀ r : Fin (128 + bk C CL), r.val < 96 → z₁.regs r = x.regs r := by
      intro r hr
      have n₁ : r ≠ iPa := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ iFr := Fin.ne_of_val_ne (by simp; omega)
      rw [k₁ r hr]; subst hx₁; wram_simp
    clear hframe₁ hmem₁ hP₁ hfr₁ hres₁ hP₁r
    wram_exec [hres₁', hfr₁e, z₁own lX (by simp)]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = z₁.mem := by subst hx₂; rfl
    wram_call (PermMul.exec (x₂.comap (pBank C CL)) (N := m) (σ := ℓY⁻¹) (τ := ℓX)
        (f := F + (m + 1))
        (by show x₂.regs uFr = F + (m + 1); subst hx₂; wram_simp)
        (by show PermAt w x₂.mem (x₂.regs uPa) ℓY⁻¹ (F + (m + 1)); rw [em₂]; subst hx₂
            wram_simp; exact hP₁')
        (by show PermAt w x₂.mem (x₂.regs uPb) ℓX (F + (m + 1)); rw [em₂]; subst hx₂
            wram_simp; exact (hlX.mono_mem m₁).mono (by omega))
        (hfit.of_le (by rw [hal]; omega)))
      renamed (fb_injective C CL _) with z₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -, -⟩, hframe₂⟩
    have k₂ : ∀ r : Fin (128 + bk C CL), r.val < 96 → z₂.regs r = x₂.regs r :=
      fun r hr => hframe₂ r fun j => fb_ne C CL _ j r (Or.inl hr)
    obtain ⟨F₂, hF₂def⟩ : ∃ F₂, F + (m + 1) + (m + 1) = F₂ := ⟨_, rfl⟩
    have hres₂' : z₂.regs uRes = F + (m + 1) := hres₂
    have hP₂r : PermAt w z₂.mem (F + (m + 1)) (ℓY⁻¹ * ℓX) (z₂.regs uFr) := hP₂
    have hfr₂e : z₂.regs uFr = F₂ := by
      have := hP₂r.1; have : z₂.regs uFr ≤ F + (m + 1) + PermMul.alloc m := hfr₂; omega
    have hP₂' : PermAt w z₂.mem (F + (m + 1)) (ℓY⁻¹ * ℓX) F₂ := by rw [← hfr₂e]; exact hP₂r
    have m₂ : ∀ c < F + (m + 1), z₂.mem c = z₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
    have m₂₀ : ∀ c < F, z₂.mem c = x.mem c := fun c hc => by rw [m₂ c (by omega), m₁ c hc]
    have z₂own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lYi → r ≠ frontier →
        z₂.regs r = x.regs r := by
      intro r hr h₁ h₂
      have n₁ : r ≠ uPa := Fin.ne_of_val_ne (by simp; omega)
      have n₂ : r ≠ uPb := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : r ≠ uFr := Fin.ne_of_val_ne (by simp; omega)
      rw [k₂ r hr]; subst hx₂; wram_simp; exact z₁own r hr
    clear hframe₂ hmem₂ hP₂ hfr₂ hres₂ hP₂r
    wram_exec [hres₂', hfr₂e, z₂own pp (by simp) (by simp) (by simp),
      z₂own ph (by simp) (by simp) (by simp), z₂own dd (by simp) (by simp) (by simp),
      z₂own beta (by simp) (by simp) (by simp), z₂own half (by simp) (by simp) (by simp)]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = z₂.mem := by subst hx₃; rfl
    wram_call (ToMatJW.exec C hw (x₃.comap (matBank C CL)) (d := d) (m := m) (gens := gens)
        (perms := perms) (π := ℓY⁻¹ * ℓX) (f := F₂) (L := L)
        (by show x₃.regs tBeta = radix w; subst hx₃; wram_simp [hbeta])
        (by show x₃.regs tHalf = w / 2; subst hx₃; wram_simp [hhalf])
        (by show x₃.regs tFr = F₂; subst hx₃; wram_simp)
        (by show PermListAt w x₃.mem (x₃.regs tPp) perms F₂; rw [em₃]; subst hx₃; wram_simp
            exact (hperms.mono_mem m₂₀).mono (by omega))
        (by show PermAt w x₃.mem (x₃.regs tPg) (ℓY⁻¹ * ℓX) F₂; rw [em₃]; subst hx₃; wram_simp
            exact hP₂')
        (by show GLPairListAt w x₃.mem (x₃.regs tPh) gens F₂; rw [em₃]; subst hx₃; wram_simp
            exact (hgp.mono_mem m₂₀).mono (by omega))
        (by show x₃.regs tDd = d; subst hx₃; wram_simp [hd])
        hL (hfit.of_le (by rw [hal]; omega)))
      renamed (cb_injective C CL _) with z₃ ⟨⟨hG₃, hlo₃, hhi₃, hmem₃, -⟩, hframe₃⟩
    have k₃ : ∀ r : Fin (128 + bk C CL), r.val < 128 → z₃.regs r = x₃.regs r :=
      fun r hr => hframe₃ r fun j => cb_ne C CL _ j r hr
    obtain ⟨V, hV⟩ : ∃ V, z₃.regs tFr = V := ⟨_, rfl⟩
    obtain ⟨R₃, hR₃⟩ : ∃ R₃, z₃.regs tRes = R₃ := ⟨_, rfl⟩
    replace hG₃ : GLPairAt w z₃.mem R₃ (toMatJ O gens perms (ℓY⁻¹ * ℓX)) V := by
      rw [← hR₃, ← hV]; exact hG₃
    replace hlo₃ : F₂ ≤ V := by rw [← hV]; exact hlo₃
    replace hhi₃ : V ≤ F₂ + ToMatJW.alloc C perms.length m d L := by rw [← hV]; exact hhi₃
    have m₃ : ∀ c < F₂, z₃.mem c = z₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
    have m₃₀ : ∀ c < F, z₃.mem c = x.mem c := fun c hc => by rw [m₃ c (by omega), m₂₀ c hc]
    have z₃own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lYi → r ≠ pi → r ≠ frontier →
        z₃.regs r = x.regs r := by
      intro r hr h₁ h₂ h₃
      rw [k₃ r (by omega)]; subst hx₃; wram_simp; exact z₂own r hr h₁ h₃
    obtain ⟨hHf, hHlen, hHel⟩ := hH
    obtain ⟨HP, hHP⟩ : ∃ HP, x.regs hX = HP := ⟨_, rfl⟩
    rw [hHP] at hHf hHlen hHel
    have z₃hX : z₃.regs hX = HP := by
      rw [z₃own hX (by simp) (by simp) (by simp) (by simp), hHP]
    have hrdH : z₃.mem HP = H.length := by rw [m₃₀ _ (by omega), hHlen]
    have f1 : Fits w (V + 1) := hfit.of_le (by rw [hal]; omega)
    have f2 : Fits w (V + 1 + H.length) := hfit.of_le (by rw [hal]; omega)
    clear hframe₃ hmem₃
    wram_exec [hR₃, hV, z₃hX, hrdH, z₃own one (by simp) (by simp) (by simp) (by simp), hone]
    refine WP.name fun x₄ hx₄ => ?_
    have em₄ : ∀ c, x₄.mem c = Function.update z₃.mem V H.length c := by
      intro c; subst hx₄; rfl
    have g₄ : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lYi → r ≠ pi → r ≠ frontier →
        r ≠ ra → r ≠ jn → r ≠ rh → r ≠ rb → r ≠ tt → r ≠ jt → x₄.regs r = x.regs r := by
      intro r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      rw [← z₃own r hr h₁ h₂ h₃]; subst hx₄; wram_simp
    have x₄rb : x₄.regs rb = V + 1 := by subst hx₄; wram_simp
    have x₄vv : x₄.regs vv = 2 ^ w - 1 := by
      rw [g₄ vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), hvv]
    have x₄jn : x₄.regs jn = H.length := by subst hx₄; wram_simp
    have x₄one : x₄.regs one = 1 := by
      rw [g₄ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp), hone]
    have x₄jt : x₄.regs jt = 0 := by subst hx₄; wram_simp
    obtain ⟨y₅, hy₅, hfill, hfout, hfregs, -⟩ :=
      CanonTransW.fill_exec (t := tt) (base := rb) (k := jt) (n := jn) (v := vv) (one := one)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) x₄ x₄rb x₄vv x₄jn x₄one x₄jt f2
    refine WP.of_execWithin hy₅ ?_
    wram_exec
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have r₆ : ∀ r : Fin (128 + bk C CL), r ≠ tt → r ≠ jt → x₆.regs r = x₄.regs r := by
      intro r h₁ h₂
      rw [← hfregs r h₁ h₂]; subst hx₆; wram_simp
    have x₆jt : x₆.regs jt = 0 := by subst hx₆; wram_simp
    have hm₆ : ∀ c < V, x₆.mem c = z₃.mem c := by
      intro c hc
      rw [em₆, hfout c (Or.inl (by omega)), em₄, Function.update_of_ne (by omega)]
    have hm₆₀ : ∀ c < F, x₆.mem c = x.mem c := fun c hc => by rw [hm₆ c (by omega), m₃₀ c hc]
    have x₆V : x₆.mem V = H.length := by
      rw [em₆, hfout V (Or.inl (by omega)), em₄, Function.update_self]
    have x₆fr : x₆.regs frontier = V + 1 + H.length := by
      rw [r₆ frontier (by simp) (by simp)]; subst hx₄; wram_simp
    have hG₀ : GInv C CL w x₆ gens perms H V (ToMatJW.alloc C perms.length m d L)
        (x₆.regs jt) x₆ := by
      rw [x₆jt]
      refine ⟨fun r _ _ _ _ => rfl, by rw [x₆fr], by rw [x₆fr]; omega, fun c _ => rfl,
        fun i _ hi => absurd hi (Nat.not_lt_zero _), fun i _ hi => ?_⟩
      rw [em₆, hfill i hi]
    have x₆own : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lYi → r ≠ pi → r ≠ frontier →
        r ≠ ra → r ≠ jn → r ≠ rh → r ≠ rb → r ≠ tt → r ≠ jt → x₆.regs r = x.regs r :=
      fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => by rw [r₆ r h₈ h₉, g₄ r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉]
    obtain ⟨y₇, hy₇, ⟨y₇keep, y₇lo, y₇hi, y₇mem, y₇done, -⟩, -⟩ :=
      ExecWithin.loop_count (index := jt) (limit := jn) (body := genBody C CL) (N := H.length)
        (T := ToMatJW.time C perms.length m d L + 20)
        (GInv C CL w x₆ gens perms H V (ToMatJW.alloc C perms.length m d L))
        (fun z hz => by
          rw [hz.1 jn (by simp) (by simp) (by simp) (by simp), r₆ jn (by simp) (by simp), x₄jn])
        (gen_step C CL hw (y₀ := x₆) (L := L) (F₀ := F) (V := V) (HP := HP)
          (by rw [x₆own beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp), hbeta])
          (by rw [x₆own half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp), hhalf])
          (by rw [r₆ one (by simp) (by simp), x₄one])
          (by rw [x₆own dd (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp), hd])
          (by rw [r₆ rb (by simp) (by simp), x₄rb])
          (by rw [x₆own hX (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp), hHP]) (by omega)
          (by rw [x₆own pp (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp)]; exact hperms.mono_mem hm₆₀)
          (by rw [x₆own ph (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp)]; exact hgp.mono_mem hm₆₀)
          ⟨hHf, by rw [hm₆₀ _ (by omega), hHlen], fun k hk => by
            rw [hm₆₀ _ (by omega)]; exact (hHel k hk).mono_mem hm₆₀⟩
          hL (hfit.of_le (by rw [hal]; omega)))
        (by rw [x₆jt]; exact Nat.zero_le _) hG₀
    rw [x₆jt, Nat.sub_zero] at hy₇
    refine WP.of_execWithin hy₇ ?_
    have y₇ra : y₇.regs ra = R₃ := by
      rw [y₇keep ra (by simp) (by simp) (by simp) (by simp), r₆ ra (by simp) (by simp)]
      subst hx₄; wram_simp
    have y₇rh : y₇.regs rh = V := by
      rw [y₇keep rh (by simp) (by simp) (by simp) (by simp), r₆ rh (by simp) (by simp)]
      subst hx₄; wram_simp
    wram_exec
    have y₇one : y₇.regs one = 1 := by
      rw [y₇keep one (by simp) (by simp) (by simp) (by simp), r₆ one (by simp) (by simp), x₄one]
    refine ⟨by unfold backTime; omega, fun h => absurd h (by simp),
      fun _ => ⟨by wram_simp [y₇one], ?_, ?_⟩,
      by wram_simp; omega, by wram_simp; rw [hal]; omega, fun c hc => ?_, fun r hr => ?_⟩
    · wram_simp [y₇ra]
      exact ((hG₃.mono_mem fun c hc => by rw [y₇mem c (by omega), hm₆ c hc]).mono (by omega))
    · wram_simp [y₇rh]
      refine ⟨by rw [List.length_map]; omega, by rw [y₇mem V (by omega), x₆V, List.length_map],
        fun k hk => ?_⟩
      rw [List.length_map] at hk
      rw [List.getElem_map]
      exact y₇done k hk hk
    · wram_simp
      rw [y₇mem c (by omega), hm₆₀ c hc]
    · wram_simp
      rw [y₇keep r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)),
        x₆own r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]
  · -- different canonical forms
    have hb : b = false := by cases b <;> simp_all
    subst hb
    refine ⟨by unfold backTime; omega, fun _ => by wram_simp, fun h => absurd h (by simp),
      by wram_simp; omega, by wram_simp; omega, fun c _ => by wram_simp, fun r hr => ?_⟩
    have n₁ : r ≠ ok := Fin.ne_of_val_ne (by simp; omega)
    wram_simp

/-! #### The whole transporter -/

/-- **`jTransporterF CL O Q gens perms X Y` on the word RAM**: preparation (`R = X ++ Y`), the
encodings, the canonical forms and their comparison, and the conversion back to matrices. -/
def program (C : MembershipCode O) (CL : CanonLabelingCode OC) : Code .standard (128 + bk C CL) :=
  ram[ ⟪prep C CL⟫; ⟪encs C CL⟫; ⟪canon C CL⟫; ⟪back C CL⟫ ]

/-- **The cells allocated** by `JTransW`, for dimension `d`, height `b`, tuples of at most `K`
vectors, degree `m`, `s` generators of `J`, `np` permutation generators, `|X| = nx`, `|Y| = ny`. -/
def alloc (C : MembershipCode O) (CL : CanonLabelingCode OC) (d b K m s np nx ny : ℕ) : ℕ :=
  (nx + ny + 1) + encsAlloc C d b s K m nx ny + canonAlloc C CL d m s np (nx + ny) +
    backAlloc C m d np (VecTransporterW.isoL d b) (clBound CL d m s np (nx + ny))

/-- **The instruction bound** of `JTransW`. -/
def time (C : MembershipCode O) (CL : CanonLabelingCode OC) (d b K m s np nx ny : ℕ) : ℕ :=
  prepTime nx ny + encsTime C d b s K m nx ny + canonTime C CL d m s np (nx + ny) +
    backTime C m d np (VecTransporterW.isoL d b) (clBound CL d m s np (nx + ny)) + 4

set_option maxHeartbeats 4000000 in
/-- **Corollary 1, inner step, on the word RAM** (refines `jTransporterF OC O Q gens perms X Y`
exactly). For `w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, the rows of a positive definite `Q`
at `pq`, the identity with its inverse at `pone`, the generators `gens` of `J` (`Q`-isometries)
with inverses at `ph` and as matrices at `pl`, permutations `perms` of degree `m` (in `nn`) at
`pp`, the dimension `d` in `dd`, and record lists `X`, `Y` at `pX`, `pY` (`RecordListAt`), all below
the frontier `f`, numerators and denominators of the entries of `Q` and of the tuples at most `2^b`,
tuples of at most `K` vectors, and `f + alloc …` fitting a word, the program sets `ok` to `0` if
`jTransporterF` returns `none`, and otherwise to `1` with the representative at `ra` (`GLPairAt`)
and the generators at `rh` (`GLPairListAt`), within `time …` instructions: `R = X ++ Y` as one
record array, the encodings `E(X)`, `E(Y)` (`EncodeW`), two calls of the [SW19] code with all
labelings allowed (nothing reserved before them), the canonical forms (`RelabelEncW`) and their
comparison (`ObjEqW`), then `ℓ_Y⁻¹ ℓ_X` (`PermInv`, `PermMul`) and `toMatJ` (`ToMatJW`) on it and on
each output generator (the output list is sentinel-filled before these calls). New cells lie in
`[f, frontier)`; memory below `f` and the input registers (below `11`) are unchanged. -/
theorem exec (C : MembershipCode O) (CL : CanonLabelingCode OC) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (128 + bk C CL)) {d b K m f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {X Y : List (Record d)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hQ : VecListAt w x.mem (x.regs pq) Q f)
    (hone' : GLPairAt w x.mem (x.regs pone) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs ph) gens f) (hgl : GLListAt w x.mem (x.regs pl) gens f)
    (hperms : PermListAt w x.mem (x.regs pp) perms f) (hn : x.regs nn = m) (hd : x.regs dd = d)
    (hXl : RecordListAt w x.mem (x.regs pX) X f) (hYl : RecordListAt w x.mem (x.regs pY) Y f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ X ++ Y, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ X ++ Y, r.2.length ≤ K)
    (hfit : Fits w (f + alloc C CL d b K m gens.length perms.length X.length Y.length)) :
    ∃ y, ExecWithin w (program C CL) x y
        (time C CL d b K m gens.length perms.length X.length Y.length) ∧
      (match jTransporterF OC O Q gens perms X Y with
        | none => y.regs ok = 0
        | some p => y.regs ok = 1 ∧ GLPairAt w y.mem (y.regs ra) p.1 (y.regs frontier) ∧
            GLPairListAt w y.mem (y.regs rh) p.2 (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc C CL d b K m gens.length perms.length X.length Y.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (128 + bk C CL), r.val < 11 → y.regs r = x.regs r := by
  have hal : alloc C CL d b K m gens.length perms.length X.length Y.length =
      (X.length + Y.length + 1) + encsAlloc C d b gens.length K m X.length Y.length +
        canonAlloc C CL d m gens.length perms.length (X.length + Y.length) +
        backAlloc C m d perms.length (VecTransporterW.isoL d b)
          (clBound CL d m gens.length perms.length (X.length + Y.length)) := rfl
  have hlenR : (X ++ Y).length = X.length + Y.length := List.length_append
  obtain ⟨y₁, hy₁, y₁one, y₁zero, y₁vv, y₁pR, y₁fr, hR₁, hm₁, hk₁⟩ :=
    prep_exec (C := C) (CL := CL) hw x hf hXl hYl (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, f + (X.length + Y.length + 1) = F₁ := ⟨_, rfl⟩
  rw [hF₁] at y₁fr hR₁
  obtain ⟨y₂, hy₂, hEX₂, hEY₂, hsg₂, hid₂, hlo₂, hhi₂, hm₂, hk₂⟩ :=
    encs_exec C CL hw y₁ (K := K) (Q := Q) (gens := gens) (perms := perms) (X := X) (Y := Y)
      (by rw [hk₁ beta (by simp), hbeta]) (by rw [hk₁ half (by simp), hhalf]) y₁fr
      (by rw [hk₁ pq (by simp)]; exact CanonTransW.vecListAt_mono (hQ.mono_mem hm₁) (by omega))
      (by rw [hk₁ pone (by simp)]; exact (hone'.mono_mem hm₁).mono (by omega))
      (by rw [hk₁ ph (by simp)]; exact (hgp.mono_mem hm₁).mono (by omega))
      (by rw [hk₁ pl (by simp)]; exact (hgl.mono_mem hm₁).mono (by omega))
      (by rw [hk₁ pp (by simp)]; exact (hperms.mono_mem hm₁).mono (by omega))
      (by rw [hk₁ nn (by simp), hn])
      (by rw [y₁pR, ← hF₁]; exact hR₁.mono (by omega))
      (by rw [hk₁ pX (by simp)]; exact (hXl.mono_mem hm₁).mono (by omega))
      (by rw [hk₁ pY (by simp)]; exact (hYl.mono_mem hm₁).mono (by omega))
      hQpd hgQ hbQ hbR hKR (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, y₂.regs frontier = F₂ := ⟨_, rfl⟩
  rw [hF₂] at hEX₂ hEY₂ hsg₂ hid₂ hlo₂ hhi₂
  have k₂ : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ eX → r ≠ eY → r ≠ sg → r ≠ idp →
      r ≠ frontier → y₂.regs r = y₁.regs r := hk₂
  obtain ⟨y₃, hy₃, hfl₃, hlX₃, hhX₃, hlY₃, hlo₃, hhi₃, hm₃, hk₃⟩ :=
    canon_exec C CL hw y₂ (Q := Q) (gens := gens) (perms := perms) (X := X) (Y := Y)
      (by rw [k₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hk₁ beta (by simp), hbeta])
      (by rw [k₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hk₁ half (by simp), hhalf])
      hF₂
      (by rw [k₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁one])
      (by rw [k₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁zero])
      (by rw [k₂ vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁vv])
      hEX₂ hEY₂ hsg₂ hid₂ (hfit.of_le (by rw [hal]; omega))
  obtain ⟨F₃, hF₃⟩ : ∃ F₃, y₃.regs frontier = F₃ := ⟨_, rfl⟩
  rw [hF₃] at hlX₃ hhX₃ hlY₃ hlo₃ hhi₃
  have k₃ : ∀ r : Fin (128 + bk C CL), r.val < 96 → r ≠ lX → r ≠ hX → r ≠ lY → r ≠ cX →
      r ≠ cY → r ≠ fl → r ≠ frontier → y₃.regs r = y₂.regs r := hk₃
  have own₃ : ∀ r : Fin (128 + bk C CL), r.val < 11 → y₃.regs r = x.regs r := fun r hr => by
    rw [k₃ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)),
      k₂ r (by omega) (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), hk₁ r hr]
  have hm₃₀ : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hm₃ c (by omega), hm₂ c (by omega), hm₁ c hc]
  have hHB : (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).2.length ≤
      clBound CL d m gens.length perms.length (X.length + Y.length) := by
    have h1 := CL.run_size (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)
    have h2 := cl_le_clBound CL O Q gens perms (R := X ++ Y) (X := X) (by rw [hlenR]; omega)
    rw [hlenR] at h2
    omega
  have hL : ∀ g ∈ Subgroup.closure {u | u ∈ gens}, ∀ r c,
      digitLen w (g.1 r c).natAbs ≤ VecTransporterW.isoL d b :=
    fun g hg r c => CanonTransW.digitLen_le_of_mem_closure hw hQpd hbQ hgQ hg r c
  obtain ⟨y₄, hy₄, hno, hyes, hlo₄, hhi₄, hm₄, hk₄⟩ :=
    back_exec C CL hw y₃ (d := d) (m := m) (F := F₃) (L := VecTransporterW.isoL d b)
      (HB := clBound CL d m gens.length perms.length (X.length + Y.length)) (gens := gens)
      (perms := perms) (b := objEqTest O (canonForm OC (encodeIn O Q gens perms (X ++ Y) X))
        (canonForm OC (encodeIn O Q gens perms (X ++ Y) Y)))
      (by rw [own₃ beta (by simp), hbeta]) (by rw [own₃ half (by simp), hhalf]) hF₃
      (by rw [k₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), k₂ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁one])
      (by rw [k₃ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), k₂ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁zero])
      (by rw [k₃ vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp), k₂ vv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), y₁vv])
      (by rw [own₃ dd (by simp), hd])
      (by rw [own₃ pp (by simp)]; exact (hperms.mono_mem hm₃₀).mono (by omega))
      (by rw [own₃ ph (by simp)]; exact (hgp.mono_mem hm₃₀).mono (by omega))
      hlX₃ hlY₃ hhX₃ hfl₃ hL hHB (hfit.of_le (by rw [hal]; omega))
  unfold program
  wram_exec
  refine WP.of_execWithin hy₁ ?_
  refine WP.seq ?_
  refine WP.of_execWithin hy₂ ?_
  refine WP.seq ?_
  refine WP.of_execWithin hy₃ ?_
  refine WP.of_execWithin hy₄ ?_
  refine ⟨by unfold time; omega, ?_, by omega, by rw [hal]; omega,
    fun c hc => by rw [hm₄ c (by omega), hm₃₀ c hc], fun r hr => by rw [hk₄ r hr, own₃ r hr]⟩
  have hj : jTransporterF OC O Q gens perms X Y =
      if objEqTest O (canonForm OC (encodeIn O Q gens perms (X ++ Y) X))
          (canonForm OC (encodeIn O Q gens perms (X ++ Y) Y)) then
        some (toMatJ O gens perms
            ((OC.run (encodeIn O Q gens perms (X ++ Y) Y) 1 (symGens m)).1⁻¹ *
              (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).1),
          (OC.run (encodeIn O Q gens perms (X ++ Y) X) 1 (symGens m)).2.map
            (toMatJ O gens perms))
      else none := rfl
  rw [hj]
  cases hb : objEqTest O (canonForm OC (encodeIn O Q gens perms (X ++ Y) X))
      (canonForm OC (encodeIn O Q gens perms (X ++ Y) Y))
  · exact hno hb
  · exact hyes hb

/-- **Corollary 1, inner step, on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) (CL : CanonLabelingCode OC) {r' w : ℕ}
    (gr : Fin (128 + bk C CL) → Fin r') (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r')
    {d b K m f : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {gens : List (GL (Fin d) ℤ)} {perms : List (Equiv.Perm (Fin m))} {X Y : List (Record d)}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f)
    (hQ : VecListAt w x.mem (x.regs (gr pq)) Q f)
    (hone' : GLPairAt w x.mem (x.regs (gr pone)) (1 : GL (Fin d) ℤ) f)
    (hgp : GLPairListAt w x.mem (x.regs (gr ph)) gens f)
    (hgl : GLListAt w x.mem (x.regs (gr pl)) gens f)
    (hperms : PermListAt w x.mem (x.regs (gr pp)) perms f) (hn : x.regs (gr nn) = m)
    (hd : x.regs (gr dd) = d)
    (hXl : RecordListAt w x.mem (x.regs (gr pX)) X f)
    (hYl : RecordListAt w x.mem (x.regs (gr pY)) Y f)
    (hQpd : Q.PosDef) (hgQ : ∀ g ∈ gens, IsQIsometry Q g)
    (hbQ : ∀ i j, (Q i j).num.natAbs ≤ 2 ^ b ∧ (Q i j).den ≤ 2 ^ b)
    (hbR : ∀ r ∈ X ++ Y, ∀ v ∈ r.2, ∀ c, (v c).num.natAbs ≤ 2 ^ b ∧ (v c).den ≤ 2 ^ b)
    (hKR : ∀ r ∈ X ++ Y, r.2.length ≤ K)
    (hfit : Fits w (f + alloc C CL d b K m gens.length perms.length X.length Y.length)) :
    ∃ y, ExecWithin w ((program C CL).rename gr) x y
        (time C CL d b K m gens.length perms.length X.length Y.length) ∧
      (match jTransporterF OC O Q gens perms X Y with
        | none => y.regs (gr ok) = 0
        | some p => y.regs (gr ok) = 1 ∧ GLPairAt w y.mem (y.regs (gr ra)) p.1 (y.regs (gr frontier)) ∧
            GLPairListAt w y.mem (y.regs (gr rh)) p.2 (y.regs (gr frontier))) ∧
      f ≤ y.regs (gr frontier) ∧
      y.regs (gr frontier) ≤ f + alloc C CL d b K m gens.length perms.length X.length Y.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      (∀ r : Fin (128 + bk C CL), r.val < 11 → y.regs (gr r) = x.regs (gr r)) ∧
      ∀ q, (∀ k, gr k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ := ExecWithin.rename_post hgr
    (exec C CL hw (x.comap gr) hbeta hhalf hf hQ hone' hgp hgl hperms hn hd hXl hYl hQpd hgQ hbQ hbR
      hKR hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end JTransW

end SingleExponentialLIP.WordRAM
