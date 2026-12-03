import ShortestVectorLIP.WordRAM.KL90.ActionW2
import ShortestVectorLIP.Algorithm.KL90.Centralizer

/-!
# [KL90] toolkit on the word RAM (stage W1): representatives of all classes

Word-RAM (Level W) refinement of the multi-start enumerations `KL90.classPts T lab` (the classes of
a partition, `Algorithm/KL90/Action.lean`) and `KL90.classReps O S H` (the classes of
`H_α = H_β`, `Algorithm/KL90/Centralizer.lean`), both `orbitPts r S (List.finRange n) n` for an
equivalence `r` on `Fin n`. Every point of `Fin n` is a start point, so the first round of the
enumeration adds nothing: the enumeration is the start fold, the **first representatives** of the
classes of `r` in the order of `Fin n`. No result of the paper is proved here.

## Level F

* `firstRepsStep r acc a` (keep `a` unless a kept point is related to it, in the order of
  `orbitAdd`), `firstReps r l = l.foldl (firstRepsStep r) []`, `length_firstReps_le`.
* `map_fst_foldl_orbitAdd`, `foldl_orbitAdd_covers_of_equivalence` (with only `Equivalence`),
  **`actOrbit_finRange_eq`**: for `r` an equivalence,
  `KL90.actOrbit r S (List.finRange n) fuel = ((finRange n).map (·, 1)).foldl (orbitAdd r) []`;
  **`orbitPts_finRange_eq_firstReps`**: `KL90.orbitPts r S (List.finRange n) fuel =
  firstReps r (List.finRange n)`; the instances **`classPts_eq_firstReps`** and
  **`classReps_eq_firstReps`**.
* `keptAt r k` (the representatives among the first `k` points), `keptAt_succ`.

## Program

* `FirstRepsW` (`32 + Ce.r` registers: own registers below `32`, the test code `Ce` in a bank at
  `32`; inputs `pc 0` (the context of the test), `nn 1` (`N`), `beta 2`, `half 3`, `frontier 4`;
  output `res 5`), generic in a test code `Ce : EqvCode finRep RC rel`: writes the value cells
  `f + 1 + N + a` (holding `a`, for `a < N`), then for `a < N` scans the kept list with the test
  code (`rel c a kept[j]`) and appends `a` if none is related. Output: the list
  `firstReps (rel c) (List.finRange N)` as `PtsAt finRep` at `f` (`res = f`), final frontier
  `f + 2 N + 1`. `exec`, `exec_rename`; `time Ce N cs = N (pointTime + 2) + 5 N + 14` with
  `pointTime = N (Ce.time N cs 0 + 18) + 12`, `alloc Ce N cs = 2 N + 1 + Ce.time N cs 0`
  (`time_mono`, `alloc_mono` for a test time monotone in `N`; for `labEqCode` the closed forms
  `time_labEqCode`, `alloc_labEqCode`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Level F -/

section FirstRepsF

variable {X : Type*}

/-- One step of the first-representatives scan: keep `a` unless a kept point is related to it
(the test `r a q`, in the order of `KL90.orbitAdd`). -/
def firstRepsStep (r : X → X → Bool) (acc : List X) (a : X) : List X :=
  if acc.any (r a) then acc else acc ++ [a]

/-- **First representatives**: scanning `l`, keep a point unless a kept point is related to it. -/
def firstReps (r : X → X → Bool) (l : List X) : List X :=
  l.foldl (firstRepsStep r) []

/-- A step adds at most one point. -/
theorem length_firstRepsStep_le (r : X → X → Bool) (acc : List X) (a : X) :
    (firstRepsStep r acc a).length ≤ acc.length + 1 := by
  unfold firstRepsStep
  split <;> simp

/-- The fold adds at most one point per scanned point. -/
theorem length_foldl_firstRepsStep_le (r : X → X → Bool) :
    ∀ (l acc : List X), (l.foldl (firstRepsStep r) acc).length ≤ acc.length + l.length
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons]
    have h₁ := length_foldl_firstRepsStep_le r l (firstRepsStep r acc a)
    have h₂ := length_firstRepsStep_le r acc a
    simp only [List.length_cons]
    omega

/-- At most one representative per scanned point. -/
theorem length_firstReps_le (r : X → X → Bool) (l : List X) : (firstReps r l).length ≤ l.length := by
  have h := length_foldl_firstRepsStep_le r l []
  simp only [List.length_nil, Nat.zero_add] at h
  exact h

/-- Scanning one more point. -/
theorem firstReps_append_singleton (r : X → X → Bool) (l : List X) (a : X) :
    firstReps r (l ++ [a]) = firstRepsStep r (firstReps r l) a := by
  unfold firstReps
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The points of the fold of `orbitAdd` are the fold of `firstRepsStep` on the points. -/
theorem map_fst_foldl_orbitAdd {n : ℕ} (r : X → X → Bool) :
    ∀ (ys acc : List (X × Equiv.Perm (Fin n))),
      (ys.foldl (KL90.orbitAdd r) acc).map Prod.fst =
        (ys.map Prod.fst).foldl (firstRepsStep r) (acc.map Prod.fst)
  | [], _ => rfl
  | y :: ys, acc => by
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, map_fst_foldl_orbitAdd r ys]
    congr 1
    have e : (acc.map Prod.fst).any (r y.1) = acc.any fun e => r y.1 e.1 := by
      rw [List.any_map]; rfl
    unfold KL90.orbitAdd firstRepsStep
    rw [e]
    cases acc.any fun e => r y.1 e.1 <;> simp

/-- After folding `orbitAdd` for an equivalence `r` (no invariance needed), every new entry and
every old entry is represented. -/
theorem foldl_orbitAdd_covers_of_equivalence {n : ℕ} {r : X → X → Bool}
    (hr : Equivalence fun a b => r a b = true) (ys acc : List (X × Equiv.Perm (Fin n))) :
    ∀ y ∈ ys ++ acc, ∃ e ∈ ys.foldl (KL90.orbitAdd r) acc, r y.1 e.1 = true := by
  induction ys generalizing acc with
  | nil =>
    intro y hy
    exact ⟨y, by simpa using hy, hr.refl _⟩
  | cons z ys ih =>
    intro y hy
    rw [List.foldl_cons]
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · by_cases h : (acc.any fun e => r y.1 e.1) = true
        · rw [KL90.orbitAdd_of_any h]
          obtain ⟨e, he, hre⟩ := List.any_eq_true.1 h
          obtain ⟨e', he', hre'⟩ := ih acc e (List.mem_append_right _ he)
          exact ⟨e', he', hr.trans hre hre'⟩
        · rw [KL90.orbitAdd_of_not_any h]
          exact ih _ y (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
      · exact ih _ y (List.mem_append_left _ hy)
    · have hacc : y ∈ KL90.orbitAdd r acc z := by
        by_cases h : (acc.any fun e => r z.1 e.1) = true
        · rw [KL90.orbitAdd_of_any h]; exact hy
        · rw [KL90.orbitAdd_of_not_any h]; exact List.mem_append_left _ hy
      exact ih _ y (List.mem_append_right _ hacc)

/-- **The multi-start enumeration over all points is the start fold**: for an equivalence `r` on
`Fin n`, every image lies in `Fin n`, which the start fold covers, so no round adds anything. -/
theorem actOrbit_finRange_eq {n : ℕ} {r : Fin n → Fin n → Bool}
    (hr : Equivalence fun a b => r a b = true) (S : List (Equiv.Perm (Fin n))) (fuel : ℕ) :
    KL90.actOrbit r S (List.finRange n) fuel =
      ((List.finRange n).map fun x => (x, (1 : Equiv.Perm (Fin n)))).foldl
        (KL90.orbitAdd r) [] := by
  have hcov : ∀ x : Fin n, ∃ e ∈ ((List.finRange n).map fun x => (x, (1 : Equiv.Perm (Fin n)))).foldl
      (KL90.orbitAdd r) [], r x e.1 = true := fun x =>
    foldl_orbitAdd_covers_of_equivalence hr _ [] (x, 1) (by simp)
  have hfold : ∀ ys : List (Fin n × Equiv.Perm (Fin n)),
      ys.foldl (KL90.orbitAdd r) (((List.finRange n).map fun x => (x, (1 : Equiv.Perm (Fin n)))).foldl
        (KL90.orbitAdd r) []) =
        ((List.finRange n).map fun x => (x, (1 : Equiv.Perm (Fin n)))).foldl (KL90.orbitAdd r) [] := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.foldl_cons]
      obtain ⟨e, he, hre⟩ := hcov y.1
      rw [KL90.orbitAdd_of_any (List.any_eq_true.2 ⟨e, he, hre⟩), ih]
  unfold KL90.actOrbit
  cases fuel with
  | zero => rfl
  | succ k =>
    have hround := hfold (KL90.orbitImages S
      (((List.finRange n).map fun x => (x, (1 : Equiv.Perm (Fin n)))).foldl (KL90.orbitAdd r) []))
    simp only [KL90.orbitLoop, KL90.orbitRound, hround, ite_true]

/-- **The representatives of the multi-start enumeration over all points** are the first
representatives, for any equivalence `r`, generators `S` and fuel. -/
theorem orbitPts_finRange_eq_firstReps {n : ℕ} {r : Fin n → Fin n → Bool}
    (hr : Equivalence fun a b => r a b = true) (S : List (Equiv.Perm (Fin n))) (fuel : ℕ) :
    KL90.orbitPts r S (List.finRange n) fuel = firstReps r (List.finRange n) := by
  unfold KL90.orbitPts
  rw [actOrbit_finRange_eq hr, map_fst_foldl_orbitAdd]
  have e : ((List.finRange n).map fun x => (x, (1 : Equiv.Perm (Fin n)))).map Prod.fst =
      List.finRange n := by
    rw [List.map_map]; exact List.map_id' _
  rw [e]
  rfl

/-- Same class of labels is an equivalence. -/
theorem labRel_equivalence {m : ℕ} (lab : Fin m → Fin m) :
    Equivalence fun a b => KL90.labRel lab a b = true :=
  ⟨fun a => by simp [KL90.labRel], fun h => by simp_all [KL90.labRel],
    fun h h' => by simp_all [KL90.labRel]⟩

/-- Same stabilizer is an equivalence. -/
theorem stabRel_equivalence (O : MembershipOracle) {n : ℕ} (H : List (Equiv.Perm (Fin n))) :
    Equivalence fun a b => KL90.stabRel O H a b = true := by
  refine ⟨fun a => ?_, fun {a b} hab => ?_, fun {a b c} hab hbc => ?_⟩
  · rw [KL90.stabRel_iff]; exact fun _ _ => Iff.rfl
  · rw [KL90.stabRel_iff] at hab ⊢; exact fun h hh => (hab h hh).symm
  · rw [KL90.stabRel_iff] at hab hbc ⊢; exact fun h hh => (hab h hh).trans (hbc h hh)

/-- **`classPts` are the first representatives** of the classes of the labels. -/
theorem classPts_eq_firstReps {m : ℕ} (T : List (Equiv.Perm (Fin m))) (lab : Fin m → Fin m) :
    KL90.classPts T lab = firstReps (KL90.labRel lab) (List.finRange m) :=
  orbitPts_finRange_eq_firstReps (labRel_equivalence lab) T m

/-- **`classReps` are the first representatives** of the classes of `H_α = H_β`. -/
theorem classReps_eq_firstReps (O : MembershipOracle) {n : ℕ} (S H : List (Equiv.Perm (Fin n))) :
    KL90.classReps O S H = firstReps (KL90.stabRel O H) (List.finRange n) :=
  orbitPts_finRange_eq_firstReps (stabRel_equivalence O H) S n

/-- The representatives among the first `k` points of `Fin N`. -/
def keptAt {N : ℕ} (r : Fin N → Fin N → Bool) (k : ℕ) : List (Fin N) :=
  firstReps r ((List.finRange N).take k)

/-- No point scanned, no representative. -/
theorem keptAt_zero {N : ℕ} (r : Fin N → Fin N → Bool) : keptAt r 0 = [] := by
  simp [keptAt, firstReps]

/-- One more point. -/
theorem keptAt_succ {N : ℕ} (r : Fin N → Fin N → Bool) {k : ℕ} (hk : k < N) :
    keptAt r (k + 1) = firstRepsStep r (keptAt r k) ⟨k, hk⟩ := by
  unfold keptAt
  rw [List.take_succ_eq_append_getElem (by simpa using hk), firstReps_append_singleton]
  congr 1
  ext
  simp

/-- At most `k` representatives among the first `k` points. -/
theorem length_keptAt_le {N : ℕ} (r : Fin N → Fin N → Bool) (k : ℕ) : (keptAt r k).length ≤ k :=
  (length_firstReps_le r _).trans (by simp)

/-- All points scanned. -/
theorem keptAt_self {N : ℕ} (r : Fin N → Fin N → Bool) :
    keptAt r N = firstReps r (List.finRange N) := by
  unfold keptAt
  rw [List.take_of_length_le (by simp)]

/-- One more listed point in an `any`. -/
theorem firstReps_any_take_succ {α : Type*} (p : α → Bool) (l : List α) {k : ℕ}
    (hk : k < l.length) : (l.take (k + 1)).any p = ((l.take k).any p || p l[k]) := by
  rw [List.take_succ_eq_append_getElem hk, List.any_append]
  simp

end FirstRepsF

/-- A point of `Fin N` in the layout `finRep`. -/
theorem finRep_at_iff' {w : ℕ} {m : ℕ → ℕ} {p N : ℕ} {x : Fin N} {f : ℕ} :
    finRep.At w m p x f ↔ p < f ∧ m p = (x : ℕ) := Iff.rfl

/-! ### `FirstRepsW` -/

namespace FirstRepsW

variable {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → Fin N → Fin N → Bool}

section Regs

variable {M : ℕ}

/-- Input: the context of the test (preserved). -/
abbrev pc : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the number `N` of points (preserved). -/
abbrev nn : Fin (32 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (32 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (32 + M) := ⟨4, by omega⟩
/-- Output: the list of representatives (`PtsAt finRep`). -/
abbrev res : Fin (32 + M) := ⟨5, by omega⟩
/-- The address of the value cells. -/
abbrev vb : Fin (32 + M) := ⟨6, by omega⟩
/-- The point index. -/
abbrev aa : Fin (32 + M) := ⟨7, by omega⟩
/-- The number of kept points. -/
abbrev len : Fin (32 + M) := ⟨8, by omega⟩
/-- The scan index. -/
abbrev jj : Fin (32 + M) := ⟨9, by omega⟩
/-- `1` once a related kept point is found. -/
abbrev fnd : Fin (32 + M) := ⟨10, by omega⟩
/-- Scratch. -/
abbrev t : Fin (32 + M) := ⟨11, by omega⟩
/-- Address scratch. -/
abbrev ad : Fin (32 + M) := ⟨12, by omega⟩
/-- The compared kept point. -/
abbrev ptJ : Fin (32 + M) := ⟨13, by omega⟩
/-- The current point (its value cell). -/
abbrev pa : Fin (32 + M) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one : Fin (32 + M) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (32 + M) := ⟨16, by omega⟩

end Regs

/-- The bank of the test code: register `j` is register `32 + j`. -/
def ebank {M : ℕ} (j : Fin M) : Fin (32 + M) := ⟨32 + j.val, by have := j.2; omega⟩

theorem ebank_injective {M : ℕ} : (ebank (M := M)).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ebank] at this; exact Fin.ext (by omega)

theorem ebank_ne {M : ℕ} (j : Fin M) (i : Fin (32 + M)) (hi : i.val < 32) : ebank j ≠ i := by
  intro e; have h₁ := congrArg Fin.val e; simp only [ebank] at h₁; omega

section Roles

variable {Ce : EqvCode finRep RC rel}

/-- Bank register `Ce.pc`. -/
abbrev ePc : Fin (32 + Ce.r) := ebank Ce.pc
/-- Bank register `Ce.pa`. -/
abbrev ePa : Fin (32 + Ce.r) := ebank Ce.pa
/-- Bank register `Ce.pb`. -/
abbrev ePb : Fin (32 + Ce.r) := ebank Ce.pb
/-- Bank register `Ce.nn`. -/
abbrev eNn : Fin (32 + Ce.r) := ebank Ce.nn
/-- Bank register `Ce.beta`. -/
abbrev eBeta : Fin (32 + Ce.r) := ebank Ce.beta
/-- Bank register `Ce.half`. -/
abbrev eHalf : Fin (32 + Ce.r) := ebank Ce.half
/-- Bank register `Ce.frontier`. -/
abbrev eFr : Fin (32 + Ce.r) := ebank Ce.frontier
/-- Bank register `Ce.flag`. -/
abbrev eFlag : Fin (32 + Ce.r) := ebank Ce.flag

end Roles

/-- The roles of the test code are distinct registers. -/
theorem eroles (Ce : EqvCode finRep RC rel) :
    ePc (Ce := Ce) ≠ ePa ∧ ePc (Ce := Ce) ≠ ePb ∧ ePc (Ce := Ce) ≠ eNn ∧
      ePc (Ce := Ce) ≠ eBeta ∧ ePc (Ce := Ce) ≠ eHalf ∧ ePc (Ce := Ce) ≠ eFr ∧
      ePa (Ce := Ce) ≠ ePb ∧ ePa (Ce := Ce) ≠ eNn ∧ ePa (Ce := Ce) ≠ eBeta ∧
      ePa (Ce := Ce) ≠ eHalf ∧ ePa (Ce := Ce) ≠ eFr ∧ ePb (Ce := Ce) ≠ eNn ∧
      ePb (Ce := Ce) ≠ eBeta ∧ ePb (Ce := Ce) ≠ eHalf ∧ ePb (Ce := Ce) ≠ eFr ∧
      eNn (Ce := Ce) ≠ eBeta ∧ eNn (Ce := Ce) ≠ eHalf ∧ eNn (Ce := Ce) ≠ eFr ∧
      eBeta (Ce := Ce) ≠ eHalf ∧ eBeta (Ce := Ce) ≠ eFr ∧ eHalf (Ce := Ce) ≠ eFr := by
  have hnd := Ce.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, -⟩, ⟨n23, n24, n25, n26, n27, -⟩,
    ⟨n34, n35, n36, n37, -⟩, ⟨n45, n46, n47, -⟩, ⟨n56, n57, -⟩, ⟨n67, -⟩, -⟩ := hnd
  have inj := ebank_injective (M := Ce.r)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n17, inj.ne n23,
    inj.ne n24, inj.ne n25, inj.ne n26, inj.ne n27, inj.ne n34, inj.ne n35, inj.ne n36,
    inj.ne n37, inj.ne n45, inj.ne n46, inj.ne n47, inj.ne n56, inj.ne n57, inj.ne n67⟩

/-- The test code in the bank. -/
def eqvCode (Ce : EqvCode finRep RC rel) : Code .standard (32 + Ce.r) := Ce.code.rename ebank

/-- Write the value cell of point `aa`. -/
def valBody {M : ℕ} : Code .standard (32 + M) := ram[ ad ← vb + aa; *ad ← aa; aa ← aa + one ]

/-- All value cells. -/
def valLoop {M : ℕ} : Code .standard (32 + M) := .loop (.lt aa nn) valBody

/-- Compare the current point with the kept point `jj` (the test code, its scratch above the
frontier); `fnd` becomes `1` if they are related. -/
def scanBody (Ce : EqvCode finRep RC rel) : Code .standard (32 + Ce.r) := ram[
  ad ← res + one; ad ← ad + jj; ptJ ← *ad;
  ePc ← pc; ePa ← pa; ePb ← ptJ; eNn ← nn; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪eqvCode Ce⟫; t ← eFlag;
  if t = zero then [ t ← t ] else [ fnd ← one ];
  jj ← jj + one ]

/-- All kept points. -/
def scanLoop (Ce : EqvCode finRep RC rel) : Code .standard (32 + Ce.r) :=
  .loop (.lt jj len) (scanBody Ce)

/-- One point: scan the kept points; append the point if none is related. -/
def pointBody (Ce : EqvCode finRep RC rel) : Code .standard (32 + Ce.r) := ram[
  pa ← vb + aa; fnd ← zero; jj ← zero; ⟪scanLoop Ce⟫;
  if fnd = zero then [ ad ← res + one; ad ← ad + len; *ad ← pa; len ← len + one; *res ← len ]
  else [ t ← t ];
  aa ← aa + one ]

/-- All points. -/
def pointLoop (Ce : EqvCode finRep RC rel) : Code .standard (32 + Ce.r) :=
  .loop (.lt aa nn) (pointBody Ce)

/-- **The first representatives**: the header of the list at the frontier, the value cells, then
the points. -/
def program (Ce : EqvCode finRep RC rel) : Code .standard (32 + Ce.r) := ram[
  zero ← #0; one ← #1; res ← frontier; *res ← zero; vb ← res + one; vb ← vb + nn; aa ← zero;
  ⟪valLoop⟫; frontier ← vb + nn; len ← zero; aa ← zero; ⟪pointLoop Ce⟫ ]

/-- The instruction bound of one point, for `N` points and a context of size `cs`. -/
def pointTime (Ce : EqvCode finRep RC rel) (N cs : ℕ) : ℕ := N * (Ce.time N cs 0 + 18) + 12

/-- **The instruction bound**, for `N` points and a context of size `cs`. -/
def time (Ce : EqvCode finRep RC rel) (N cs : ℕ) : ℕ := N * (pointTime Ce N cs + 2) + N * 5 + 14

/-- **The cells used**: the list (`N + 1`), the value cells (`N`) and the scratch of one test. -/
def alloc (Ce : EqvCode finRep RC rel) (N cs : ℕ) : ℕ := 2 * N + 1 + Ce.time N cs 0

/-- **The value cells.** With `V` in `vb`, `N` in `nn`, `aa = 0`, the loop writes `a` to the cell
`V + a` for `a < N`; other memory and the registers other than `ad`, `aa` are unchanged. -/
theorem val_exec {M w : ℕ} (y : Data (32 + M)) {V N : ℕ} (hvb : y.regs vb = V)
    (hnn : y.regs nn = N) (hone : y.regs one = 1) (haa : y.regs aa = 0) (hfit : Fits w (V + N)) :
    ∃ z, ExecWithin w valLoop y z (N * (3 + 2) + 2) ∧ (∀ a < N, z.mem (V + a) = a) ∧
      (∀ b, ¬(V ≤ b ∧ b < V + N) → z.mem b = y.mem b) ∧
      ∀ j : Fin (32 + M), j ≠ ad → j ≠ aa → z.regs j = y.regs j := by
  let P : ℕ → Data (32 + M) → Prop := fun k z =>
    z.regs vb = V ∧ z.regs nn = N ∧ z.regs one = 1 ∧ (∀ a < k, z.mem (V + a) = a) ∧
      (∀ b, ¬(V ≤ b ∧ b < V + k) → z.mem b = y.mem b) ∧
      ∀ j : Fin (32 + M), j ≠ ad → j ≠ aa → z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs aa) z → z.regs aa < N →
      ∃ z', ExecWithin w valBody z z' 3 ∧ P (z.regs aa + 1) z' ∧ z'.regs aa = z.regs aa + 1 := by
    intro z ⟨hzv, hzn, hzo, hzd, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs aa = k := ⟨_, rfl⟩
    rw [hk] at hzd hzm hlt ⊢
    have g1 : Fits w (V + k) := hfit.of_le (by omega)
    have g2 : Fits w (k + 1) := hfit.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (m₀ := y.mem) (e := fun a => a) hzd hzm rfl
    unfold valBody
    wram_exec [hzv, hk, hzo]
    refine ⟨⟨by wram_simp [hzv], by wram_simp [hzn], by wram_simp [hzo], hc', hr',
      fun j h₁ h₂ => ?_⟩, by wram_simp⟩
    wram_simp
    exact hzr j h₁ h₂
  have hP0 : P (y.regs aa) y := by
    rw [haa]
    exact ⟨hvb, hnn, hone, fun a h => absurd h (Nat.not_lt_zero _), fun b _ => rfl,
      fun j _ _ => rfl⟩
  obtain ⟨z, hz, ⟨-, -, -, hzd, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := aa) (limit := nn) (body := valBody) (N := N) (T := 3) P
      (fun z hz => hz.2.1) hstep (by rw [haa]; exact Nat.zero_le _) hP0
  rw [haa, Nat.sub_zero] at hz
  exact ⟨z, hz, hzd, hzm, hzr⟩

set_option maxHeartbeats 2000000 in
/-- **The scan.** With the current point `a` at `pa` (its cell below the frontier `F`), the kept
points `kept` as pointers `V + kept[j]` in the cells `res + 1 + j` (the value cells `V + b` hold
`b`), the context `c` at `pc`, `jj = 0`, `fnd = 0`, the loop calls the test code on `a` and each kept
point and sets `fnd` to `1` iff some kept point is related to `a`. Memory below `F` and the
registers below `32` other than `ad`, `t`, `ptJ`, `fnd`, `jj` are unchanged. -/
theorem scan_exec (Ce : EqvCode finRep RC rel) {w : ℕ} (hw : 2 ≤ w) {N : ℕ} {c : Cx N}
    {kept : List (Fin N)} {a : Fin N} {V : ℕ} (y : Data (32 + Ce.r)) {F : ℕ}
    (hF : y.regs frontier = F) (hpc : RC.At w y.mem (y.regs pc) c F)
    (hpa : y.regs pa < F) (hpav : y.mem (y.regs pa) = a)
    (hK : ∀ j (hj : j < kept.length), y.mem (y.regs res + 1 + j) = V + kept[j])
    (hV : ∀ b < N, y.mem (V + b) = b) (hVF : V + N ≤ F) (hKF : y.regs res + 1 + kept.length ≤ F)
    (hlen : y.regs len = kept.length) (hnn : y.regs nn = N) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hjj : y.regs jj = 0) (hfnd : y.regs fnd = 0)
    (hfit : Fits w (F + Ce.time N (RC.size c) 0)) :
    ∃ z, ExecWithin w (scanLoop Ce) y z
        (kept.length * (Ce.time N (RC.size c) 0 + 16 + 2) + 2) ∧
      z.regs fnd = (kept.any (rel c a)).toNat ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (32 + Ce.r), j.val < 32 → j ≠ ad → j ≠ t → j ≠ ptJ → j ≠ fnd → j ≠ jj →
        z.regs j = y.regs j := by
  set T := Ce.time N (RC.size c) 0 with hT
  have hfq : Fits w F := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21⟩ := eroles Ce
  let P : ℕ → Data (32 + Ce.r) → Prop := fun k z =>
    z.regs fnd = ((kept.take k).any (rel c a)).toNat ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (32 + Ce.r), j.val < 32 → j ≠ ad → j ≠ t → j ≠ ptJ → j ≠ fnd → j ≠ jj →
        z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs jj) z → z.regs jj < kept.length →
      ∃ z', ExecWithin w (scanBody Ce) z z' (T + 16) ∧ P (z.regs jj + 1) z' ∧
        z'.regs jj = z.regs jj + 1 := by
    intro z ⟨hzf, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs jj = k := ⟨_, rfl⟩
    rw [hk] at hzf hlt ⊢
    have r_res : z.regs res = y.regs res :=
      hzr res (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have r_pc : z.regs pc = y.regs pc :=
      hzr pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have r_pa : z.regs pa = y.regs pa :=
      hzr pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have r_nn : z.regs nn = N :=
      (hzr nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hnn
    have r_beta : z.regs beta = radix w :=
      (hzr beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
    have r_half : z.regs half = w / 2 :=
      (hzr half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
    have r_fr : z.regs frontier = F :=
      (hzr frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hF
    have r_one : z.regs one = 1 :=
      (hzr one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hone
    have r_zero : z.regs zero = 0 :=
      (hzr zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hzero
    have hread : z.mem (y.regs res + 1 + k) = V + kept[k] := by
      rw [hzm _ (by omega)]; exact hK k hlt
    have hkN : (kept[k] : ℕ) < N := kept[k].2
    have hvread : z.mem (V + kept[k]) = kept[k] := by
      rw [hzm _ (by omega)]; exact hV _ hkN
    have f1 : Fits w (y.regs res + 1) := hfq.of_le (by omega)
    have f2 : Fits w (y.regs res + 1 + k) := hfq.of_le (by omega)
    have f3 : Fits w (k + 1) := hfq.of_le (by omega)
    unfold scanBody
    wram_exec [r_res, r_one, hk, hread]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
    have k₁ : ∀ j : Fin (32 + Ce.r), j.val < 32 → j ≠ ad → j ≠ ptJ → z₁.regs j = z.regs j := by
      intro j hj h₁ h₂
      have n₁ := ebank_ne Ce.pc j hj
      have n₂ := ebank_ne Ce.pa j hj
      have n₃ := ebank_ne Ce.pb j hj
      have n₄ := ebank_ne Ce.nn j hj
      have n₅ := ebank_ne Ce.beta j hj
      have n₆ := ebank_ne Ce.half j hj
      have n₇ := ebank_ne Ce.frontier j hj
      subst hz₁
      wram_simp
    obtain ⟨z₂, hz₂, hflag₂, -, -, hmem₂, -, hframe₂⟩ :=
      Ce.exec_rename ebank_injective z₁ (f := F) (c := c) (a := a) (b := kept[k]) hw
        (by subst hz₁; wram_simp [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
          d15, d16, d17, d18, d19, d20, d21, r_beta])
        (by subst hz₁; wram_simp [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
          d15, d16, d17, d18, d19, d20, d21, r_half])
        (by subst hz₁; wram_simp [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
          d15, d16, d17, d18, d19, d20, d21, r_nn])
        (by subst hz₁; wram_simp [r_fr])
        (by
          have e : z₁.regs ePc = y.regs pc := by
            subst hz₁; wram_simp [d1, d2, d3, d4, d5, d6, r_pc]
          rw [e, em₁]
          exact RC.mono_mem hpc hzm)
        (by
          have e : z₁.regs ePa = y.regs pa := by
            subst hz₁; wram_simp [d7, d8, d9, d10, d11, r_pa]
          rw [e, em₁]
          exact finRep_at_iff'.2 ⟨hpa, by rw [hzm _ hpa]; exact hpav⟩)
        (by
          have e : z₁.regs ePb = V + kept[k] := by
            subst hz₁; wram_simp [d12, d13, d14, d15, hk, hread]
          rw [e, em₁]
          exact finRep_at_iff'.2 ⟨by omega, hvread⟩)
        hfit
    have hz₂' : ExecWithin w (eqvCode Ce) z₁ z₂ T := hz₂
    refine WP.of_execWithin hz₂' ?_
    have k₂ : ∀ j : Fin (32 + Ce.r), j.val < 32 → z₂.regs j = z₁.regs j :=
      fun j hj => hframe₂ j fun l => ebank_ne l j hj
    have hflag : z₂.regs eFlag = (rel c a kept[k]).toNat := hflag₂
    have z₂zero : z₂.regs zero = 0 := by
      rw [k₂ zero (by simp), k₁ zero (by simp) (by simp) (by simp), r_zero]
    have z₂one : z₂.regs one = 1 := by
      rw [k₂ one (by simp), k₁ one (by simp) (by simp) (by simp), r_one]
    have z₂jj : z₂.regs jj = k := by
      rw [k₂ jj (by simp), k₁ jj (by simp) (by simp) (by simp), hk]
    have z₂fnd : z₂.regs fnd = ((kept.take k).any (rel c a)).toNat := by
      rw [k₂ fnd (by simp), k₁ fnd (by simp) (by simp) (by simp), hzf]
    have hm₂ : ∀ b < F, z₂.mem b = y.mem b := fun b hb => by
      rw [hmem₂ b hb, em₁, hzm b hb]
    have hr₂ : ∀ j : Fin (32 + Ce.r), j.val < 32 → j ≠ ad → j ≠ t → j ≠ ptJ → j ≠ fnd →
        j ≠ jj → z₂.regs j = y.regs j := fun j hj h₁ h₂ h₃ h₄ h₅ => by
      rw [k₂ j hj, k₁ j hj h₁ h₃]; exact hzr j hj h₁ h₂ h₃ h₄ h₅
    have hany := firstReps_any_take_succ (rel c a) kept hlt
    cases hb : rel c a kept[k] with
    | false =>
      rw [hb] at hflag
      simp only [Bool.toNat_false] at hflag
      wram_exec [hflag, z₂zero, z₂one, z₂jj]
      refine ⟨⟨?_, fun b hb' => by wram_simp; exact hm₂ b hb',
        fun j hj h₁ h₂ h₃ h₄ h₅ => ?_⟩, by wram_simp⟩
      · wram_simp [z₂fnd]; rw [hany, hb, Bool.or_false]
      · wram_simp; exact hr₂ j hj h₁ h₂ h₃ h₄ h₅
    | true =>
      rw [hb] at hflag
      simp only [Bool.toNat_true] at hflag
      wram_exec [hflag, z₂zero, z₂one, z₂jj]
      refine ⟨⟨?_, fun b hb' => by wram_simp; exact hm₂ b hb',
        fun j hj h₁ h₂ h₃ h₄ h₅ => ?_⟩, by wram_simp⟩
      · wram_simp; rw [hany, hb, Bool.or_true]; rfl
      · wram_simp; exact hr₂ j hj h₁ h₂ h₃ h₄ h₅
  have hP0 : P (y.regs jj) y := by
    rw [hjj]
    exact ⟨by rw [hfnd]; simp, fun b _ => rfl, fun j _ _ _ _ _ _ => rfl⟩
  obtain ⟨z, hz, ⟨hzf, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := jj) (limit := len) (body := scanBody Ce)
      (N := kept.length) (T := T + 16) P
      (fun z hz => (hz.2.2 len (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)).trans hlen)
      hstep (by rw [hjj]; exact Nat.zero_le _) hP0
  rw [hjj, Nat.sub_zero] at hz
  refine ⟨z, hz, ?_, hzm, hzr⟩
  rw [hzf, List.take_length]

/-- The scratch registers of a point, and the point index. -/
abbrev ptRegs {M : ℕ} : List (Fin (32 + M)) := [ad, t, ptJ, fnd, jj, pa, len, aa]

set_option maxHeartbeats 4000000 in
/-- **The points.** With the list header at `f` (holding `0`, `res = f`), the value cells at
`V = f + 1 + N` (in `vb`), the frontier at `V + N`, the context `c` at `pc` below `f`, `aa = 0` and
`len = 0`, the loop leaves at `f` the length of `firstReps (rel c) (List.finRange N)` and in the
cells `f + 1 + j` the pointers `V + kept[j]` (as `getD` of the values), keeping the value cells,
the memory below `f` and the registers below `32` outside `ptRegs`. -/
theorem point_exec (Ce : EqvCode finRep RC rel) {w : ℕ} (hw : 2 ≤ w) {N : ℕ} {c : Cx N} {f : ℕ}
    (z₀ : Data (32 + Ce.r)) (hF : z₀.regs frontier = f + 1 + N + N) (hres : z₀.regs res = f)
    (hvb : z₀.regs vb = f + 1 + N) (hpc : RC.At w z₀.mem (z₀.regs pc) c f)
    (hnn : z₀.regs nn = N) (hbeta : z₀.regs beta = radix w) (hhalf : z₀.regs half = w / 2)
    (hone : z₀.regs one = 1) (hzero : z₀.regs zero = 0) (haa : z₀.regs aa = 0)
    (hlen : z₀.regs len = 0) (hh : z₀.mem f = 0) (hV : ∀ b < N, z₀.mem (f + 1 + N + b) = b)
    (hfit : Fits w (f + 1 + N + N + Ce.time N (RC.size c) 0)) :
    ∃ z, ExecWithin w (pointLoop Ce) z₀ z (N * (pointTime Ce N (RC.size c) + 2) + 2) ∧
      z.mem f = (keptAt (rel c) N).length ∧
      (∀ j < (keptAt (rel c) N).length,
        z.mem (f + 1 + j) = f + 1 + N + ((keptAt (rel c) N).map Fin.val).getD j 0) ∧
      (∀ b < N, z.mem (f + 1 + N + b) = b) ∧ (∀ b < f, z.mem b = z₀.mem b) ∧
      ∀ j : Fin (32 + Ce.r), j.val < 32 → j ∉ ptRegs → z.regs j = z₀.regs j := by
  set T := Ce.time N (RC.size c) 0 with hT
  set V := f + 1 + N with hVdef
  set F := V + N with hFdef
  have hpcf := hpc
  let Q : ℕ → Data (32 + Ce.r) → Prop := fun k z =>
    z.regs len = (keptAt (rel c) k).length ∧ z.mem f = (keptAt (rel c) k).length ∧
      (∀ j < (keptAt (rel c) k).length,
        z.mem (f + 1 + j) = V + ((keptAt (rel c) k).map Fin.val).getD j 0) ∧
      (∀ b < N, z.mem (V + b) = b) ∧ (∀ b < f, z.mem b = z₀.mem b) ∧
      ∀ j : Fin (32 + Ce.r), j.val < 32 → j ∉ ptRegs → z.regs j = z₀.regs j
  have hstep : ∀ z, Q (z.regs aa) z → z.regs aa < N →
      ∃ z', ExecWithin w (pointBody Ce) z z' (N * (T + 18) + 12) ∧ Q (z.regs aa + 1) z' ∧
        z'.regs aa = z.regs aa + 1 := by
    intro z ⟨hzl, hzh, hzp, hzv, hzm, hzr⟩ hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs aa = k := ⟨_, rfl⟩
    rw [hk] at hzl hzh hzp hlt ⊢
    have hKk : (keptAt (rel c) k).length ≤ k := length_keptAt_le _ _
    have hr : ∀ j : Fin (32 + Ce.r), j.val < 32 → j ∉ ptRegs → z.regs j = z₀.regs j := hzr
    have r_res : z.regs res = f := (hr res (by simp) (by simp)).trans hres
    have r_vb : z.regs vb = V := (hr vb (by simp) (by simp)).trans hvb
    have r_pc : z.regs pc = z₀.regs pc := hr pc (by simp) (by simp)
    have r_nn : z.regs nn = N := (hr nn (by simp) (by simp)).trans hnn
    have r_beta : z.regs beta = radix w := (hr beta (by simp) (by simp)).trans hbeta
    have r_half : z.regs half = w / 2 := (hr half (by simp) (by simp)).trans hhalf
    have r_fr : z.regs frontier = F := (hr frontier (by simp) (by simp)).trans hF
    have r_one : z.regs one = 1 := (hr one (by simp) (by simp)).trans hone
    have r_zero : z.regs zero = 0 := (hr zero (by simp) (by simp)).trans hzero
    have f1 : Fits w (V + k) := hfit.of_le (by omega)
    have f2 : Fits w (f + 1) := hfit.of_le (by omega)
    have f3 : Fits w (f + 1 + (keptAt (rel c) k).length) := hfit.of_le (by omega)
    have f4 : Fits w ((keptAt (rel c) k).length + 1) := hfit.of_le (by omega)
    have f5 : Fits w (k + 1) := hfit.of_le (by omega)
    unfold pointBody
    wram_exec [r_vb, hk, r_zero]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
    have k₁ : ∀ j : Fin (32 + Ce.r), j ≠ pa → j ≠ fnd → j ≠ jj → z₁.regs j = z.regs j := by
      intro j h₁ h₂ h₃; subst hz₁; wram_simp
    obtain ⟨z₂, hz₂, hf₂, hm₂, hr₂⟩ :=
      scan_exec Ce hw (kept := keptAt (rel c) k) (a := ⟨k, hlt⟩) (V := V) z₁ (F := F)
        (by rw [k₁ frontier (by simp) (by simp) (by simp)]; exact r_fr)
        (by
          rw [k₁ pc (by simp) (by simp) (by simp), em₁, r_pc]
          exact RC.mono (RC.mono_mem hpcf fun b hb => hzm b hb) (by omega))
        (by subst hz₁; wram_simp; omega)
        (by subst hz₁; wram_simp; exact hzv k hlt)
        (by
          intro j hj
          rw [k₁ res (by simp) (by simp) (by simp), em₁, r_res, hzp j hj,
            List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map])
        (by rw [em₁]; exact hzv) (by omega)
        (by rw [k₁ res (by simp) (by simp) (by simp), r_res]; omega)
        (by rw [k₁ len (by simp) (by simp) (by simp)]; exact hzl)
        (by rw [k₁ nn (by simp) (by simp) (by simp)]; exact r_nn)
        (by rw [k₁ beta (by simp) (by simp) (by simp)]; exact r_beta)
        (by rw [k₁ half (by simp) (by simp) (by simp)]; exact r_half)
        (by rw [k₁ one (by simp) (by simp) (by simp)]; exact r_one)
        (by rw [k₁ zero (by simp) (by simp) (by simp)]; exact r_zero)
        (by subst hz₁; wram_simp)
        (by subst hz₁; wram_simp)
        hfit
    have hz₂' : ExecWithin w (scanLoop Ce) z₁ z₂
        ((keptAt (rel c) k).length * (T + 16 + 2) + 2) := hz₂
    have hscan : ExecWithin w (scanLoop Ce) z₁ z₂ (N * (T + 18) + 2) :=
      hz₂'.mono (by
        have : (keptAt (rel c) k).length * (T + 16 + 2) ≤ N * (T + 18) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega)
    refine WP.of_execWithin hscan ?_
    have z₂r : ∀ j : Fin (32 + Ce.r), j.val < 32 → j ≠ ad → j ≠ t → j ≠ ptJ → j ≠ fnd →
        j ≠ jj → j ≠ pa → z₂.regs j = z.regs j := fun j hj h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [hr₂ j hj h₁ h₂ h₃ h₄ h₅, k₁ j h₆ h₄ h₅]
    have z₂res : z₂.regs res = f := by
      rw [z₂r res (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), r_res]
    have z₂len : z₂.regs len = (keptAt (rel c) k).length := by
      rw [z₂r len (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hzl]
    have z₂one : z₂.regs one = 1 := by
      rw [z₂r one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), r_one]
    have z₂zero : z₂.regs zero = 0 := by
      rw [z₂r zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), r_zero]
    have z₂aa : z₂.regs aa = k := by
      rw [z₂r aa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hk]
    have z₂pa : z₂.regs pa = V + k := by
      rw [hr₂ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      subst hz₁; wram_simp [r_vb, hk]
    have hm₂' : ∀ b < F, z₂.mem b = z.mem b := fun b hb => by rw [hm₂ b hb, em₁]
    have hframe : ∀ j : Fin (32 + Ce.r), j.val < 32 → j ∉ ptRegs → z₂.regs j = z₀.regs j := by
      intro j hj hn
      have hn' := hn
      simp only [ptRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -, -⟩ := hn'
      rw [z₂r j hj h₁ h₂ h₃ h₄ h₅ h₆]
      exact hr j hj hn
    have hsucc := keptAt_succ (rel c) hlt
    cases hb : (keptAt (rel c) k).any (rel c ⟨k, hlt⟩) with
    | true =>
      have hK1 : keptAt (rel c) (k + 1) = keptAt (rel c) k := by
        rw [hsucc]; unfold firstRepsStep; rw [hb]; rfl
      rw [hb] at hf₂
      simp only [Bool.toNat_true] at hf₂
      wram_exec [hf₂, z₂zero, z₂aa, z₂one]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp; rw [hK1, z₂len]
      · wram_simp; rw [hK1, hm₂' f (by omega), hzh]
      · intro j hj
        rw [hK1] at hj ⊢
        wram_simp
        rw [hm₂' _ (by omega), hzp j hj]
      · intro b hb'
        wram_simp
        rw [hm₂' _ (by omega), hzv b hb']
      · intro b hb'
        wram_simp
        rw [hm₂' _ (by omega), hzm b hb']
      · intro j hj hn
        have hn' := hn
        simp only [ptRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
        obtain ⟨-, h₂, -, -, -, -, -, h₈⟩ := hn'
        wram_simp
        exact hframe j hj hn
    | false =>
      have hK1 : keptAt (rel c) (k + 1) = keptAt (rel c) k ++ [⟨k, hlt⟩] := by
        rw [hsucc]; unfold firstRepsStep; rw [hb]; rfl
      rw [hb] at hf₂
      simp only [Bool.toNat_false] at hf₂
      wram_exec [hf₂, z₂zero, z₂res, z₂one, z₂len, z₂pa, z₂aa]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp; rw [hK1, List.length_append, List.length_singleton]
      · wram_simp; rw [hK1, List.length_append, List.length_singleton]
      · intro j hj
        rw [hK1] at hj ⊢
        rw [List.length_append, List.length_singleton] at hj
        rw [List.map_append, List.map_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · wram_simp
          rw [hm₂' _ (by omega), hzp j hj', List.getD_append _ _ _ _ (by simpa using hj')]
        · wram_simp
          rw [List.getD_append_right _ _ _ _ (by simp)]
          simp
      · intro b hb'
        wram_simp
        rw [hm₂' _ (by omega), hzv b hb']
      · intro b hb'
        wram_simp
        rw [hm₂' _ (by omega), hzm b hb']
      · intro j hj hn
        have hn' := hn
        simp only [ptRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
        obtain ⟨h₁, -, -, -, -, -, h₇, h₈⟩ := hn'
        wram_simp
        exact hframe j hj hn
  have hQ0 : Q (z₀.regs aa) z₀ := by
    rw [haa]
    refine ⟨by rw [hlen, keptAt_zero]; rfl, by rw [hh, keptAt_zero]; rfl, fun j hj => ?_,
      hV, fun b _ => rfl, fun j _ _ => rfl⟩
    rw [keptAt_zero] at hj
    exact absurd hj (Nat.not_lt_zero _)
  obtain ⟨z, hz, ⟨-, hzh, hzp, hzv, hzm, hzr⟩, -⟩ :=
    ExecWithin.loop_count (index := aa) (limit := nn) (body := pointBody Ce)
      (N := N) (T := N * (T + 18) + 12) Q
      (fun z hz => (hz.2.2.2.2.2 nn (by simp) (by simp)).trans hnn) hstep
      (by rw [haa]; exact Nat.zero_le _) hQ0
  rw [haa, Nat.sub_zero] at hz
  exact ⟨z, hz, hzh, hzp, hzv, hzm, hzr⟩

set_option maxHeartbeats 4000000 in
/-- **The first representatives on the word RAM.** With the context `c` of the test at `pc`
below the frontier `f`, `N` in `nn`, `radix w` in `beta` and `w / 2` in `half`, the program writes
the list `firstReps (rel c) (List.finRange N)` (`PtsAt finRep`: the length at `f`, pointers at
`f + 1 + j` to value cells at `f + 1 + N + a` holding `a`) at `f`, leaves `f` in `res` and ends
with the frontier at `f + 2 N + 1`, within `time Ce N |c|` instructions. Memory below `f` and the
input registers are unchanged. By `classPts_eq_firstReps` (with `labEqCode`) and
`classReps_eq_firstReps` (with a test code of `stabRel O H`) this computes `KL90.classPts` and
`KL90.classReps`. -/
theorem exec (Ce : EqvCode finRep RC rel) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + Ce.r)) {N f : ℕ}
    {c : Cx N} (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfit : Fits w (f + alloc Ce N (RC.size c))) :
    ∃ y, ExecWithin w (program Ce) x y (time Ce N (RC.size c)) ∧ y.regs res = f ∧
      PtsAt finRep w y.mem f (firstReps (rel c) (List.finRange N)) (y.regs frontier) ∧
      y.regs frontier = f + 2 * N + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pc = x.regs pc ∧ y.regs nn = N ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  set T := Ce.time N (RC.size c) 0 with hT
  have hA : alloc Ce N (RC.size c) = 2 * N + 1 + T := rfl
  rw [hA] at hfit
  have f0 : Fits w 1 := hfit.of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + N) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + N + N) := hfit.of_le (by omega)
  have f4 : Fits w 0 := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem f 0 := by subst hx₁; rfl
  obtain ⟨x₂, hx₂, hV₂, hm₂, hr₂⟩ := val_exec x₁ (V := f + 1 + N) (N := N)
    (by subst hx₁; wram_simp [hf, hn]) (by subst hx₁; wram_simp [hn])
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) f3
  refine WP.of_execWithin hx₂ ?_
  have x₂vb : x₂.regs vb = f + 1 + N := by
    rw [hr₂ vb (by simp) (by simp)]; subst hx₁; wram_simp [hf, hn]
  have x₂nn : x₂.regs nn = N := by rw [hr₂ nn (by simp) (by simp)]; subst hx₁; wram_simp [hn]
  have x₂zero : x₂.regs zero = 0 := by rw [hr₂ zero (by simp) (by simp)]; subst hx₁; wram_simp
  wram_exec [x₂vb, x₂nn, x₂zero]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have k₃ : ∀ j : Fin (32 + Ce.r), j ≠ frontier → j ≠ len → j ≠ aa → j ≠ ad →
      x₃.regs j = x₁.regs j := by
    intro j h₁ h₂ h₃ h₄
    subst hx₃; wram_simp; exact hr₂ j h₄ h₃
  have hx₁r : ∀ j : Fin (32 + Ce.r), j ≠ zero → j ≠ one → j ≠ res → j ≠ vb → j ≠ aa →
      x₁.regs j = x.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅; subst hx₁; wram_simp
  have m₂f : ∀ b ≤ f, x₂.mem b = Function.update x.mem f 0 b := fun b hb => by
    rw [hm₂ b (by omega), em₁]
  obtain ⟨x₄, hx₄, hh₄, hp₄, hv₄, hm₄, hr₄⟩ := point_exec Ce hw (c := c) (f := f) x₃
    (by subst hx₃; wram_simp [x₂vb, x₂nn])
    (by rw [k₃ res (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hf])
    (by rw [k₃ vb (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hf, hn])
    (by
      rw [k₃ pc (by simp) (by simp) (by simp) (by simp),
        hx₁r pc (by simp) (by simp) (by simp) (by simp) (by simp), em₃]
      exact RC.mono_mem hc fun b hb => by
        rw [m₂f b (by omega), Function.update_of_ne (by omega)])
    (by rw [k₃ nn (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hn])
    (by rw [k₃ beta (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hbeta])
    (by rw [k₃ half (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hhalf])
    (by rw [k₃ one (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp)
    (by rw [k₃ zero (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp)
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
    (by rw [em₃, m₂f f le_rfl, Function.update_self])
    (by rw [em₃]; exact hV₂)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hx₄ ?_
  rw [keptAt_self] at hh₄ hp₄
  set K := firstReps (rel c) (List.finRange N) with hK
  have hKN : K.length ≤ N := by
    have := length_firstReps_le (rel c) (List.finRange N); simpa using this
  have hfr₄ : x₄.regs frontier = f + 1 + N + N := by
    rw [hr₄ frontier (by simp) (by simp)]; subst hx₃; wram_simp [x₂vb, x₂nn]
  have hkeep : ∀ j : Fin (32 + Ce.r), j.val < 32 → j ∉ ptRegs → j ≠ frontier → j ≠ zero →
      j ≠ one → j ≠ res → j ≠ vb → x₄.regs j = x.regs j := by
    intro j hj hn' h₀ h₁ h₂ h₃ h₄
    have hn'' := hn'
    simp only [ptRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn''
    obtain ⟨h₅, -, -, -, -, -, h₆, h₇⟩ := hn''
    rw [hr₄ j hj hn', k₃ j h₀ h₆ h₇ h₅, hx₁r j h₁ h₂ h₃ h₄ h₇]
  refine ⟨by unfold time pointTime; omega, ?_, ⟨by rw [hfr₄]; omega, hh₄, fun j hj => ?_⟩,
    by rw [hfr₄]; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr₄ res (by simp) (by simp), k₃ res (by simp) (by simp) (by simp) (by simp)]
    subst hx₁; wram_simp [hf]
  · have hp := hp₄ j hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map] at hp
    have hkN : (K[j] : ℕ) < N := K[j].2
    rw [finRep_at_iff', hp, hv₄ _ hkN, hfr₄]
    exact ⟨by omega, rfl⟩
  · rw [hm₄ a ha, em₃, m₂f a (by omega), Function.update_of_ne (by omega)]
  · exact hkeep pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact (hkeep nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hn
  · exact (hkeep beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hbeta
  · exact (hkeep half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hhalf

/-- `FirstRepsW.exec` on injectively renamed registers; the registers outside the image keep their
contents. -/
theorem exec_rename (Ce : EqvCode finRep RC rel) {r' w : ℕ} (g : Fin (32 + Ce.r) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {c : Cx N}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hc : RC.At w x.mem (x.regs (g pc)) c f) (hfit : Fits w (f + alloc Ce N (RC.size c))) :
    ∃ y, ExecWithin w ((program Ce).rename g) x y (time Ce N (RC.size c)) ∧ y.regs (g res) = f ∧
      PtsAt finRep w y.mem f (firstReps (rel c) (List.finRange N)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 * N + 1 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec Ce hw (x.comap g) hf hn hbeta hhalf hc hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

/-- `time` is monotone in `N` and the size of the context, for a test time monotone in both. -/
theorem time_mono (Ce : EqvCode finRep RC rel)
    (hCe : ∀ {N N' cs cs' : ℕ}, N ≤ N' → cs ≤ cs' → Ce.time N cs 0 ≤ Ce.time N' cs' 0)
    {N N' cs cs' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') : time Ce N cs ≤ time Ce N' cs' := by
  have h := hCe hN hcs
  unfold time pointTime
  gcongr

/-- `alloc` is monotone in `N` and the size of the context, for a test time monotone in both. -/
theorem alloc_mono (Ce : EqvCode finRep RC rel)
    (hCe : ∀ {N N' cs cs' : ℕ}, N ≤ N' → cs ≤ cs' → Ce.time N cs 0 ≤ Ce.time N' cs' 0)
    {N N' cs cs' : ℕ} (hN : N ≤ N') (hcs : cs ≤ cs') : alloc Ce N cs ≤ alloc Ce N' cs' := by
  have h := hCe hN hcs
  unfold alloc
  omega

/-- The cells are within the instruction bound. -/
theorem alloc_le_time (Ce : EqvCode finRep RC rel) (N cs : ℕ) :
    alloc Ce N cs ≤ time Ce N cs + Ce.time N cs 0 := by
  unfold alloc time pointTime
  omega

/-- **The closed form for `labEqCode`** (`classPts`): `time = N (N 30 + 14) + 5 N + 14`. -/
theorem time_labEqCode (N cs : ℕ) :
    time labEqCode N cs = N * (N * 30 + 12 + 2) + N * 5 + 14 := by
  simp only [time, pointTime, labEqCode]

/-- The cells for `labEqCode`: `2 N + 13`. -/
theorem alloc_labEqCode (N cs : ℕ) : alloc labEqCode N cs = 2 * N + 1 + 12 := by
  simp only [alloc, labEqCode]

/-- `time` for `labEqCode` is monotone in `N`. -/
theorem time_labEqCode_mono {N N' : ℕ} (cs cs' : ℕ) (hN : N ≤ N') :
    time labEqCode N cs ≤ time labEqCode N' cs' := by
  rw [time_labEqCode, time_labEqCode]
  gcongr

/-- The program does not depend on instance data: it is a fixed term in the test code. -/
theorem program_eq (Ce : EqvCode finRep RC rel) :
    program Ce = ram[
      zero ← #0; one ← #1; res ← frontier; *res ← zero; vb ← res + one; vb ← vb + nn; aa ← zero;
      ⟪valLoop⟫; frontier ← vb + nn; len ← zero; aa ← zero; ⟪pointLoop Ce⟫ ] := rfl

end FirstRepsW

end ShortestVectorLIP.WordRAM.KL90W
