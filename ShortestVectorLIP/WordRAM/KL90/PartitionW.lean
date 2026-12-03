import ShortestVectorLIP.WordRAM.KL90.LastDerivedW
import ShortestVectorLIP.Algorithm.KL90.Partition

/-!
# [KL90] toolkit on the word RAM (stage W1): label partitions

Word-RAM (Level W) refinements of the label operations of `Algorithm/KL90/Partition.lean`
(Luk93, (3.2)): partitions of `Fin M` are stored as label functions `lab : Fin M → Fin M` in the
layout of a permutation (`FunAt`: cell `p` holds `M`, cell `p + 1 + i` holds `lab i`). Every program
computes its Level-F value exactly. No result of the paper is proved here.

## Programs

* `MergeLW` (16 registers): `mergeL lab a b`, in place (the label cells are overwritten, all
  other memory is unchanged); `time M = 8 M + 12`.
* `FindViolationW` (32 registers): `findViolation S lab` (the first generator `s` and point `a`,
  in the order of the flattened table, with `s a ≁ s (lab a)`), returned as a flag and the two
  points `s a`, `s (lab a)` to be merged; memory unchanged; `time M |S| = 26 |S| M + 14`.
* `BlockLoopW` (48 registers; `FindViolationW` and `MergeLW` in a bank at `16`):
  `blockLoop S M lab`,
  in place, as `M` iterations with a stop flag (`blockLoop_eq_stopIter`).
* `PairLabelsW` (32 registers): `ps.foldl (fun lab p => mergeL lab p.1 p.2) lab`, in place; the
  pairs are given as two word arrays (first and second points).
* `BlockLabelsW` (64 registers): the discrete labels (`PermOne`), `PairLabelsW`, `BlockLoopW`:
  **`blockLabels S ps`** at the frontier (`M + 1` cells).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-- Labels at `p`: the cell `p` holds `M` and the cell `p + 1 + i` holds `lab i`, all below `F` (the
layout of `PermAt`). -/
def FunAt (m : ℕ → ℕ) (p : ℕ) {M : ℕ} (lab : Fin M → Fin M) (F : ℕ) : Prop :=
  p + 1 + M ≤ F ∧ m p = M ∧ ∀ i : Fin M, m (p + 1 + i) = lab i

/-- **Frame.** Labels below `F` stay valid when memory below `F` is unchanged. -/
theorem FunAt.mono_mem {m m' : ℕ → ℕ} {p F M : ℕ} {lab : Fin M → Fin M} (h : FunAt m p lab F)
    (hm : ∀ a < F, m' a = m a) : FunAt m' p lab F :=
  ⟨h.1, by rw [hm p (by have := h.1; omega), h.2.1], fun i => by
    rw [hm _ (by have := i.2; have := h.1; omega), h.2.2 i]⟩

/-- Raising the bound keeps labels valid. -/
theorem FunAt.mono {m : ℕ → ℕ} {p F F' M : ℕ} {lab : Fin M → Fin M} (h : FunAt m p lab F)
    (hF : F ≤ F') : FunAt m p lab F' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-- A permutation is stored as its labels. -/
theorem funAt_of_permAt {w : ℕ} {m : ℕ → ℕ} {p F M : ℕ} {σ : Equiv.Perm (Fin M)}
    (h : PermAt w m p σ F) : FunAt m p (⇑σ) F := h

/-! ### `MergeLW`: merging two classes in place -/

namespace MergeLW

/-- Input: the address of the labels (`FunAt`; preserved). -/
abbrev pL : Fin 16 := 0
/-- Input: the point `a` (preserved). -/
abbrev ra : Fin 16 := 1
/-- Input: the point `b` (preserved). -/
abbrev rb : Fin 16 := 2
/-- The label of `a`. -/
abbrev la : Fin 16 := 3
/-- The label of `b`. -/
abbrev lb : Fin 16 := 4
/-- Loop index. -/
abbrev kk : Fin 16 := 5
/-- Address scratch. -/
abbrev t : Fin 16 := 6
/-- The address of the first label cell. -/
abbrev p : Fin 16 := 7
/-- Constant one. -/
abbrev one : Fin 16 := 8
/-- Value scratch. -/
abbrev v : Fin 16 := 9
/-- The number `M` of points. -/
abbrev nn : Fin 16 := 10

/-- One cell: relabel it if it carries the label of `b`. -/
def body : Code .standard 16 := ram[
  t ← p + kk; v ← *t; if v = lb then [ *t ← la ] else [ v ← v ]; kk ← kk + one ]

/-- All cells. -/
def loop : Code .standard 16 := .loop (.lt kk nn) body

/-- **Merging two classes** (`mergeL lab a b`), in place. -/
def program : Code .standard 16 := ram[
  one ← #1; nn ← *pL; p ← pL + one; la ← p + ra; la ← *la; lb ← p + rb; lb ← *lb; kk ← #0;
  ⟪loop⟫ ]

/-- The instruction bound for `M` points. -/
def time (M : ℕ) : ℕ := M * 8 + 12

private def Inv (q M A B a₀ b₀ : ℕ) (m₀ g : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  y.regs pL = q ∧ y.regs ra = a₀ ∧ y.regs rb = b₀ ∧ y.regs p = q + 1 ∧ y.regs nn = M ∧
    y.regs la = A ∧ y.regs lb = B ∧ y.regs one = 1 ∧
    (∀ i < j, y.mem (q + 1 + i) = g i) ∧ ∀ c, ¬(q + 1 ≤ c ∧ c < q + 1 + j) → y.mem c = m₀ c

private theorem body_step {w q M A B a₀ b₀ : ℕ} {m₀ g : ℕ → ℕ}
    (hg : ∀ i, g i = if m₀ (q + 1 + i) = B then A else m₀ (q + 1 + i))
    (hfit : Fits w (q + 1 + M)) (y : Data 16) (hy : Inv q M A B a₀ b₀ m₀ g (y.regs kk) y)
    (hlt : y.regs kk < M) :
    ∃ z, ExecWithin w body y z 6 ∧ Inv q M A B a₀ b₀ m₀ g (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨hpL, hra, hrb, hp, hnn, hla, hlb, hone, hdone, hrest⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hdone hrest hlt ⊢
  have hcur : y.mem (q + 1 + j) = m₀ (q + 1 + j) := hrest _ (by omega)
  have f1 : Fits w (q + 1 + j) := hfit.of_le (by omega)
  have f2 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hp, hj, hcur, hlb, hla, hone]
  · refine ⟨⟨by wram_simp [hpL], by wram_simp [hra], by wram_simp [hrb], by wram_simp [hp],
      by wram_simp [hnn], by wram_simp [hla], by wram_simp [hlb], by wram_simp [hone],
      fun i hi => ?_, fun c hc' => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have hne : q + 1 + i ≠ q + 1 + j := by omega
        wram_simp [hne]
        exact hdone i hi
      · wram_simp
        rw [hg, ite_eq_left hc]
    · have hne : c ≠ q + 1 + j := by omega
      wram_simp [hne]
      exact hrest c (by omega)
  · refine ⟨⟨by wram_simp [hpL], by wram_simp [hra], by wram_simp [hrb], by wram_simp [hp],
      by wram_simp [hnn], by wram_simp [hla], by wram_simp [hlb], by wram_simp [hone],
      fun i hi => ?_, fun c hc' => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp
        exact hdone i hi
      · wram_simp
        rw [hg, ite_eq_right hc, hcur]
    · wram_simp
      exact hrest c (by omega)

/-- **Merging two classes.** With labels `lab` (`FunAt`, `M` points) at `pL` below `F`, points
`a`, `b` in `ra`, `rb`, and `F` fitting a word, the program overwrites the labels by
`mergeL lab a b` within `8 M + 12` instructions. Memory outside the label cells and the inputs are
unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {M F : ℕ} {lab : Fin M → Fin M} {a b : Fin M}
    (hL : FunAt x.mem (x.regs pL) lab F) (ha : x.regs ra = a) (hb : x.regs rb = b)
    (hfit : Fits w F) :
    ∃ y, ExecWithin w program x y (time M) ∧ FunAt y.mem (x.regs pL) (mergeL lab a b) F ∧
      (∀ c, ¬(x.regs pL + 1 ≤ c ∧ c < x.regs pL + 1 + M) → y.mem c = x.mem c) ∧
      y.regs pL = x.regs pL ∧ y.regs ra = a ∧ y.regs rb = b := by
  obtain ⟨hF, hM, hcell⟩ := hL
  have ea : x.mem (x.regs pL + 1 + a) = lab a := hcell a
  have eb : x.mem (x.regs pL + 1 + b) = lab b := hcell b
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (x.regs pL + 1) := hfit.of_le (by omega)
  have f3 : Fits w (x.regs pL + 1 + a) := hfit.of_le (by have := a.2; omega)
  have f4 : Fits w (x.regs pL + 1 + b) := hfit.of_le (by have := b.2; omega)
  unfold program time
  wram_exec [hM, ha, hb, ea, eb]
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hI : Inv (x.regs pL) M (lab a) (lab b) a b x.mem
      (fun i => if x.mem (x.regs pL + 1 + i) = lab b then lab a else x.mem (x.regs pL + 1 + i))
      (y.regs kk) y := by
    rw [hyk]
    subst hy
    exact ⟨by wram_simp, by wram_simp [ha], by wram_simp [hb], by wram_simp, by wram_simp [hM],
      by wram_simp [ea], by wram_simp [eb], by wram_simp, fun i hi => absurd hi (by omega),
      fun c _ => by wram_simp⟩
  obtain ⟨z, hz, ⟨hzpL, hzra, hzrb, -, -, -, -, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := nn) (body := body)
      (Inv (x.regs pL) M (lab a) (lab b) a b x.mem
        (fun i => if x.mem (x.regs pL + 1 + i) = lab b then lab a else x.mem (x.regs pL + 1 + i)))
      (fun y hy => hy.2.2.2.2.1)
      (body_step (fun _ => rfl) (hfit.of_le (by omega))) (by omega) hI
  rw [hyk, Nat.sub_zero] at hz
  subst hy
  refine WP.of_execWithin hz ⟨by omega, ⟨hF, ?_, fun i => ?_⟩, fun c hc => hrest c hc, hzpL,
    hzra, hzrb⟩
  · rw [hrest _ (by omega), hM]
  · rw [hdone i i.2]
    dsimp only
    rw [hcell i]
    unfold mergeL
    by_cases h : lab i = lab b
    · rw [ite_eq_left (congrArg Fin.val h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h]

end MergeLW

/-! ### Level F: the table scanned by `findViolation` -/

section ViolF

variable {M : ℕ}

/-- The table of pairs (generator, point) scanned by `findViolation`. -/
def violTable (S : List (Equiv.Perm (Fin M))) : List (Equiv.Perm (Fin M) × Fin M) :=
  S.flatMap fun s => (List.finRange M).map fun a => (s, a)

/-- The violation test of `findViolation`. -/
def violPred (lab : Fin M → Fin M) (p : Equiv.Perm (Fin M) × Fin M) : Bool :=
  decide (lab (p.1 p.2) ≠ lab (p.1 (lab p.2)))

/-- `findViolation` searches the table. -/
theorem findViolation_eq_find (S : List (Equiv.Perm (Fin M))) (lab : Fin M → Fin M) :
    findViolation S lab = (violTable S).find? (violPred lab) := rfl

/-- The length of the table. -/
theorem length_violTable (S : List (Equiv.Perm (Fin M))) :
    (violTable S).length = S.length * M := by
  rw [violTable, length_flatMap_map, List.length_finRange]

/-- The entries of the table. -/
theorem getElem_violTable (S : List (Equiv.Perm (Fin M))) {j : ℕ}
    (hj : j < (violTable S).length) (hM : 0 < M) (hs : j / M < S.length) :
    (violTable S)[j] = (S[j / M], ⟨j % M, Nat.mod_lt _ hM⟩) := by
  have hl : 0 < (List.finRange M).length := by rw [List.length_finRange]; exact hM
  have hs' : j / (List.finRange M).length < S.length := by rw [List.length_finRange]; exact hs
  refine (getElem_flatMap_map S (List.finRange M) (fun s a => (s, a)) j hj hl hs').trans ?_
  exact Prod.ext (by simp) (Fin.ext (by simp))

/-- One more entry of a search. -/
theorem find?_take_succ {β : Type*} (L : List β) (q : β → Bool) {j : ℕ} (hj : j < L.length) :
    (L.take (j + 1)).find? q = ((L.take j).find? q).or (if q L[j] then some L[j] else none) := by
  rw [List.take_succ_eq_append_getElem hj, List.find?_append]
  by_cases h : q L[j] = true
  · rw [ite_eq_left h, List.find?_singleton, ite_eq_left h]
  · rw [ite_eq_right h, List.find?_singleton, ite_eq_right h]

end ViolF

/-! ### `FindViolationW`: the first violation of invariance -/

namespace FindViolationW

/-- Input: the generators `S` (`PermListAt`, degree `M`; preserved). -/
abbrev pS : Fin 32 := 0
/-- Input: the labels (`FunAt`; preserved). -/
abbrev pL : Fin 32 := 1
/-- Input: the number `M` of points (preserved). -/
abbrev nn : Fin 32 := 2
/-- Output: `1` iff a violation was found. -/
abbrev fd : Fin 32 := 3
/-- Output: the point `s a` of the first violation. -/
abbrev ru : Fin 32 := 4
/-- Output: the point `s (lab a)` of the first violation. -/
abbrev rv : Fin 32 := 5
/-- The table length `|S| M`. -/
abbrev len : Fin 32 := 6
/-- Loop index. -/
abbrev kk : Fin 32 := 7
/-- The generator index `kk / M`. -/
abbrev s : Fin 32 := 8
/-- The point `a = kk % M`. -/
abbrev a : Fin 32 := 9
/-- The address of the cells of the generator. -/
abbrev sp : Fin 32 := 10
/-- The point `s a`. -/
abbrev u : Fin 32 := 11
/-- The label of `a`. -/
abbrev la : Fin 32 := 12
/-- The point `s (lab a)`. -/
abbrev v : Fin 32 := 13
/-- The label of `s a`. -/
abbrev lu : Fin 32 := 14
/-- The label of `s (lab a)`. -/
abbrev lv : Fin 32 := 15
/-- Scratch. -/
abbrev t : Fin 32 := 16
/-- Constant one. -/
abbrev one : Fin 32 := 17
/-- Constant zero. -/
abbrev zero : Fin 32 := 18
/-- The address of the first pointer of `S`. -/
abbrev q1 : Fin 32 := 19
/-- The address of the first label cell. -/
abbrev p1 : Fin 32 := 20

/-- One table entry: compute `s a`, `s (lab a)` and their labels; record the entry if it is the
first violation. -/
def body : Code .standard 32 := ram[
  s ← kk / nn; a ← kk % nn; sp ← q1 + s; sp ← *sp; sp ← sp + one;
  u ← sp + a; u ← *u; la ← p1 + a; la ← *la; v ← sp + la; v ← *v;
  lu ← p1 + u; lu ← *lu; lv ← p1 + v; lv ← *lv;
  if fd = zero then [ if lu = lv then [ t ← t ] else [ fd ← one; ru ← u; rv ← v ] ]
    else [ t ← t ];
  kk ← kk + one ]

/-- All entries. -/
def loop : Code .standard 32 := .loop (.lt kk len) body

/-- **The first violation of invariance** (`findViolation S lab`). -/
def program : Code .standard 32 := ram[
  one ← #1; zero ← #0; fd ← #0; ru ← #0; rv ← #0; len ← *pS; len ← len * nn; q1 ← pS + one;
  p1 ← pL + one; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `M` points and `l` generators. -/
def time (M l : ℕ) : ℕ := l * M * 26 + 14

/-- The search state after `j` entries. -/
def Found {M : ℕ} (S : List (Equiv.Perm (Fin M))) (lab : Fin M → Fin M) (j : ℕ) (y : Data 32) :
    Prop :=
  match ((violTable S).take j).find? (violPred lab) with
  | none => y.regs fd = 0
  | some p => y.regs fd = 1 ∧ y.regs ru = p.1 p.2 ∧ y.regs rv = p.1 (lab p.2)

private structure FInv (q₀ l₀ M : ℕ) (m₀ : ℕ → ℕ) (S : List (Equiv.Perm (Fin M)))
    (lab : Fin M → Fin M) (j : ℕ) (y : Data 32) : Prop where
  pS_eq : y.regs pS = q₀
  pL_eq : y.regs pL = l₀
  nn_eq : y.regs nn = M
  len_eq : y.regs len = S.length * M
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  q1_eq : y.regs q1 = q₀ + 1
  p1_eq : y.regs p1 = l₀ + 1
  mem_eq : y.mem = m₀
  out : Found S lab j y

private theorem finv_succ {q₀ l₀ M : ℕ} {m₀ : ℕ → ℕ} {S : List (Equiv.Perm (Fin M))}
    {lab : Fin M → Fin M} {j : ℕ} {y z : Data 32} (hy : FInv q₀ l₀ M m₀ S lab j y)
    (hr : ∀ r : Fin 32, r.val < 3 ∨ r = len ∨ r = one ∨ r = zero ∨ r = q1 ∨ r = p1 →
      z.regs r = y.regs r)
    (hm : z.mem = y.mem) (ho : Found S lab (j + 1) z) : FInv q₀ l₀ M m₀ S lab (j + 1) z :=
  ⟨(hr pS (Or.inl (by decide))).trans hy.pS_eq, (hr pL (Or.inl (by decide))).trans hy.pL_eq,
    (hr nn (Or.inl (by decide))).trans hy.nn_eq, (hr len (Or.inr (Or.inl rfl))).trans hy.len_eq,
    (hr one (Or.inr (Or.inr (Or.inl rfl)))).trans hy.one_eq,
    (hr zero (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hy.zero_eq,
    (hr q1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hy.q1_eq,
    (hr p1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hy.p1_eq,
    hm.trans hy.mem_eq, ho⟩

private theorem keepRegs (r : Fin 32)
    (hr : r.val < 3 ∨ r = len ∨ r = one ∨ r = zero ∨ r = q1 ∨ r = p1) :
    r ≠ fd ∧ r ≠ ru ∧ r ≠ rv ∧ r ≠ kk ∧ r ≠ s ∧ r ≠ a ∧ r ≠ sp ∧ r ≠ u ∧ r ≠ la ∧ r ≠ v ∧
      r ≠ lu ∧ r ≠ lv ∧ r ≠ t := by
  rcases hr with h | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro e; subst e; revert h; decide)
  all_goals decide

private theorem body_step {w q₀ l₀ M F : ℕ} {m₀ : ℕ → ℕ} {S : List (Equiv.Perm (Fin M))}
    {lab : Fin M → Fin M} (hS : PermListAt w m₀ q₀ S F) (hL : FunAt m₀ l₀ lab F)
    (hfit : Fits w (F + S.length * M)) (y : Data 32) (hy : FInv q₀ l₀ M m₀ S lab (y.regs kk) y)
    (hlt : y.regs kk < S.length * M) :
    ∃ z, ExecWithin w body y z 24 ∧ FInv q₀ l₀ M m₀ S lab (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h => by subst h; simp at hlt
  have hs : j / M < S.length := (Nat.div_lt_iff_lt_mul hMpos).2 hlt
  have ham : j % M < M := Nat.mod_lt _ hMpos
  obtain ⟨hSf, -, hSe⟩ := hS
  obtain ⟨hPf, -, hPe⟩ := hSe (j / M) hs
  obtain ⟨hLf, -, hLe⟩ := hL
  obtain ⟨P, hP⟩ : ∃ P, m₀ (q₀ + 1 + j / M) = P := ⟨_, rfl⟩
  rw [hP] at hPf hPe
  have eu : m₀ (P + 1 + j % M) = S[j / M] ⟨j % M, ham⟩ := hPe ⟨j % M, ham⟩
  have ela : m₀ (l₀ + 1 + j % M) = lab ⟨j % M, ham⟩ := hLe ⟨j % M, ham⟩
  have ev : m₀ (P + 1 + lab ⟨j % M, ham⟩) = S[j / M] (lab ⟨j % M, ham⟩) := hPe _
  have elu : m₀ (l₀ + 1 + S[j / M] ⟨j % M, ham⟩) = lab (S[j / M] ⟨j % M, ham⟩) := hLe _
  have elv : m₀ (l₀ + 1 + S[j / M] (lab ⟨j % M, ham⟩)) =
      lab (S[j / M] (lab ⟨j % M, ham⟩)) := hLe _
  have hjl : j < (violTable S).length := by rw [length_violTable]; exact hlt
  have htab := getElem_violTable S hjl hMpos hs
  have htake := find?_take_succ (violTable S) (violPred lab) hjl
  rw [htab] at htake
  have hdj : j / M ≤ j := Nat.div_le_self _ _
  have hmj : j % M ≤ j := Nat.mod_le _ _
  have f1 : Fits w (q₀ + 1 + j / M) := hfit.of_le (by omega)
  have f2 : Fits w (P + 1) := hfit.of_le (by omega)
  have f3 : Fits w (P + 1 + j % M) := hfit.of_le (by omega)
  have f4 : Fits w (l₀ + 1 + j % M) := hfit.of_le (by omega)
  have f5 : Fits w (P + 1 + (lab ⟨j % M, ham⟩ : ℕ)) :=
    hfit.of_le (by have := (lab ⟨j % M, ham⟩).2; omega)
  have f6 : Fits w (l₀ + 1 + (S[j / M] ⟨j % M, ham⟩ : ℕ)) :=
    hfit.of_le (by have := (S[j / M] ⟨j % M, ham⟩).2; omega)
  have f7 : Fits w (l₀ + 1 + (S[j / M] (lab ⟨j % M, ham⟩) : ℕ)) :=
    hfit.of_le (by have := (S[j / M] (lab ⟨j % M, ham⟩)).2; omega)
  have f8 : Fits w (j + 1) := hfit.of_le (by omega)
  have f9 : Fits w (j / M) := hfit.of_le (by omega)
  have f10 : Fits w (j % M) := hfit.of_le (by omega)
  have hout := hy.out
  unfold Found at hout
  unfold body
  refine WP.exists_execWithin ?_
  cases hfind : ((violTable S).take j).find? (violPred lab) with
  | none =>
    rw [hfind] at hout
    rw [hfind, Option.none_or] at htake
    wram_exec [hj, hy.nn_eq, hy.q1_eq, hy.p1_eq, hy.one_eq, hy.zero_eq, hy.mem_eq, hP, eu, ela,
      ev, elu, elv, hout]
    · refine ⟨finv_succ hy (fun r hr => ?_) (by wram_simp) ?_, by wram_simp⟩
      · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := keepRegs r hr
        wram_simp
      · unfold Found
        rw [htake, ite_eq_right (by simp [violPred]; exact Fin.ext hc)]
        wram_simp [hout]
    · refine ⟨finv_succ hy (fun r hr => ?_) (by wram_simp) ?_, by wram_simp⟩
      · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := keepRegs r hr
        wram_simp
      · unfold Found
        rw [htake, ite_eq_left (by simp [violPred]; exact fun h => hc (congrArg Fin.val h))]
        exact ⟨by wram_simp, by wram_simp, by wram_simp⟩
  | some p =>
    rw [hfind] at hout
    rw [hfind, Option.some_or] at htake
    obtain ⟨hfd, hru, hrv⟩ := hout
    wram_exec [hj, hy.nn_eq, hy.q1_eq, hy.p1_eq, hy.one_eq, hy.zero_eq, hy.mem_eq, hP, eu, ela,
      ev, elu, elv, hfd]
    refine ⟨finv_succ hy (fun r hr => ?_) (by wram_simp) ?_, by wram_simp⟩
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := keepRegs r hr
      wram_simp
    · unfold Found
      rw [htake]
      exact ⟨by wram_simp [hfd], by wram_simp [hru], by wram_simp [hrv]⟩

/-- **The first violation of invariance.** With generators `S` (degree `M`, `PermListAt`) at `pS`
and labels `lab` (`FunAt`) at `pL`, both below `F`, `M` in `nn`, and `F + |S| M` fitting a word,
the program sets `fd` to `0` if `findViolation S lab = none` and otherwise to `1`, with the points
`s a` and `s (lab a)` of the violation `(s, a)` in `ru`, `rv`, within `time M |S|` instructions.
Memory and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {M F : ℕ} {S : List (Equiv.Perm (Fin M))}
    {lab : Fin M → Fin M} (hS : PermListAt w x.mem (x.regs pS) S F)
    (hL : FunAt x.mem (x.regs pL) lab F) (hn : x.regs nn = M)
    (hfit : Fits w (F + S.length * M)) :
    ∃ y, ExecWithin w program x y (time M S.length) ∧
      (match findViolation S lab with
        | none => y.regs fd = 0
        | some p => y.regs fd = 1 ∧ y.regs ru = p.1 p.2 ∧ y.regs rv = p.1 (lab p.2)) ∧
      y.mem = x.mem ∧ y.regs pS = x.regs pS ∧ y.regs pL = x.regs pL ∧ y.regs nn = M := by
  have hSf := hS.1
  have hSl := hS.2.1
  have hLf := hL.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w (S.length * M) := hfit.of_le (by omega)
  have f3 : Fits w (x.regs pS + 1) := hfit.of_le (by omega)
  have f4 : Fits w (x.regs pL + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hSl, hn]
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hI : FInv (x.regs pS) (x.regs pL) M x.mem S lab (y.regs kk) y := by
    rw [hyk]
    subst hy
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hn], by wram_simp [hSl, hn], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, rfl, ?_⟩
    unfold Found
    rw [List.take_zero, List.find?_nil]
    wram_simp
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := kk) (limit := len) (body := body)
    (FInv (x.regs pS) (x.regs pL) M x.mem S lab) (fun y hy => hy.len_eq)
    (body_step hS hL hfit) (by omega) hI
  rw [hyk, Nat.sub_zero] at hz
  subst hy
  refine WP.of_execWithin hz ⟨by omega, ?_, hIz.mem_eq, hIz.pS_eq, hIz.pL_eq, hIz.nn_eq⟩
  have ho := hIz.out
  unfold Found at ho
  rw [← length_violTable, List.take_length, ← findViolation_eq_find] at ho
  exact ho

end FindViolationW

/-! ### Level F: the merging loop with a stop flag -/

section BlockF

variable {M : ℕ}

/-- The stop test of `blockLoop`: no violation. -/
def blockTest (S : List (Equiv.Perm (Fin M))) (lab : Fin M → Fin M) : Bool :=
  (findViolation S lab).isNone

/-- One merge of `blockLoop`. -/
def blockStep (S : List (Equiv.Perm (Fin M))) (lab : Fin M → Fin M) : Fin M → Fin M :=
  match findViolation S lab with
  | none => lab
  | some q => mergeL lab (q.1 q.2) (q.1 (lab q.2))

/-- `blockLoop` is read off the iterations with a stop flag. -/
theorem blockLoop_eq_stopIter (S : List (Equiv.Perm (Fin M))) (K : ℕ) (lab : Fin M → Fin M) :
    blockLoop S K lab = (stopIter (blockTest S) (blockStep S) lab K).2 :=
  loop_eq_stopIter (blockTest S) (blockStep S) (blockLoop S) (fun _ => rfl)
    (fun k lab => by
      cases h : findViolation S lab with
      | none => rw [blockLoop_succ_none S h, blockTest, h]; rfl
      | some q => rw [blockLoop_succ_some S h, blockTest, blockStep, h]; rfl)
    lab K

end BlockF

/-! ### `BlockLoopW`: the merging loop -/

namespace BlockLoopW

/-- The bank of `FindViolationW`: register `j` is register `16 + j`. -/
def fbank (j : Fin 32) : Fin 48 := ⟨16 + j.val, by omega⟩

/-- The bank of `MergeLW`: register `j` is register `16 + j`. -/
def mbank (j : Fin 16) : Fin 48 := ⟨16 + j.val, by omega⟩

theorem fbank_injective : fbank.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [fbank] at this; exact Fin.ext (by omega)

theorem mbank_injective : mbank.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [mbank] at this; exact Fin.ext (by omega)

theorem fbank_ne (j : Fin 32) (i : Fin 48) (hi : i.val < 16) : fbank j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [fbank] at this; omega

theorem mbank_ne (j : Fin 16) (i : Fin 48) (hi : i.val < 16) : mbank j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [mbank] at this; omega

/-- Input: the generators `S` (`PermListAt`, degree `M`; preserved). -/
abbrev pS : Fin 48 := 0
/-- Input: the address of the labels (`FunAt`; overwritten in place). -/
abbrev pL : Fin 48 := 1
/-- Input: the number `M` of points (preserved). -/
abbrev nn : Fin 48 := 2
/-- The fuel `M`. -/
abbrev kk : Fin 48 := 3
/-- Loop index. -/
abbrev cc : Fin 48 := 4
/-- The stop flag. -/
abbrev dn : Fin 48 := 5
/-- Constant one. -/
abbrev one : Fin 48 := 6
/-- Constant zero. -/
abbrev zero : Fin 48 := 7
/-- Scratch. -/
abbrev t : Fin 48 := 8
/-- Bank register `FindViolationW.pS`, `MergeLW.pL`. -/
abbrev b0 : Fin 48 := 16
/-- Bank register `FindViolationW.pL`, `MergeLW.ra`. -/
abbrev b1 : Fin 48 := 17
/-- Bank register `FindViolationW.nn`, `MergeLW.rb`. -/
abbrev b2 : Fin 48 := 18
/-- Bank register `FindViolationW.fd`. -/
abbrev b3 : Fin 48 := 19
/-- Bank register `FindViolationW.ru`. -/
abbrev b4 : Fin 48 := 20
/-- Bank register `FindViolationW.rv`. -/
abbrev b5 : Fin 48 := 21

/-- One iteration: unless stopped, find the first violation; stop if there is none, otherwise
merge. -/
def body : Code .standard 48 := ram[
  if dn = zero then [
    b0 ← pS; b1 ← pL; b2 ← nn; ⟪FindViolationW.program.rename fbank⟫; t ← b3;
    if t = zero then [ dn ← one ] else [
      b1 ← b4; b2 ← b5; b0 ← pL; ⟪MergeLW.program.rename mbank⟫ ] ]
  else [ t ← t ];
  cc ← cc + one ]

/-- All iterations. -/
def loop : Code .standard 48 := .loop (.lt cc kk) body

/-- **The merging loop** (`blockLoop S M lab`), in place, with fuel `M`. -/
def program : Code .standard 48 := ram[
  one ← #1; zero ← #0; kk ← nn; dn ← #0; cc ← #0; ⟪loop⟫ ]

/-- The instruction bound of one iteration. -/
def iterTime (M l : ℕ) : ℕ := FindViolationW.time M l + MergeLW.time M + 20

/-- The instruction bound for `M` points and `l` generators. -/
def time (M l : ℕ) : ℕ := M * (iterTime M l + 2) + 10

private structure BInv (q₀ l₀ M : ℕ) (m₀ : ℕ → ℕ) (S : List (Equiv.Perm (Fin M)))
    (lab : Fin M → Fin M) (F : ℕ) (j : ℕ) (y : Data 48) : Prop where
  pS_eq : y.regs pS = q₀
  pL_eq : y.regs pL = l₀
  nn_eq : y.regs nn = M
  kk_eq : y.regs kk = M
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  dn_eq : y.regs dn = if (stopIter (blockTest S) (blockStep S) lab j).1 then 1 else 0
  lab_eq : FunAt y.mem l₀ (stopIter (blockTest S) (blockStep S) lab j).2 F
  mem_eq : ∀ c, ¬(l₀ + 1 ≤ c ∧ c < l₀ + 1 + M) → y.mem c = m₀ c

set_option maxHeartbeats 2000000 in
private theorem body_step {w q₀ l₀ M F : ℕ} {m₀ : ℕ → ℕ} {S : List (Equiv.Perm (Fin M))}
    {lab : Fin M → Fin M} (hS : PermListAt w m₀ q₀ S l₀) (hF : l₀ + 1 + M ≤ F)
    (hfit : Fits w (F + S.length * M)) (y : Data 48) (hy : BInv q₀ l₀ M m₀ S lab F (y.regs cc) y)
    (hlt : y.regs cc < M) :
    ∃ z, ExecWithin w body y z (iterTime M S.length) ∧ BInv q₀ l₀ M m₀ S lab F (y.regs cc + 1) z ∧
      z.regs cc = y.regs cc + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs cc = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have f1 : Fits w (j + 1) := hfit.of_le (by omega)
  have hSy : PermListAt w y.mem q₀ S F :=
    (hS.mono_mem fun c hc => hy.mem_eq c (by omega)).mono (by omega)
  by_cases hd : (stopIter (blockTest S) (blockStep S) lab j).1 = true
  · have hdn : y.regs dn = 1 := by rw [hy.dn_eq, ite_eq_left hd]
    have e := stopIter_succ_of_stopped (p := blockTest S) (g := blockStep S) (a₀ := lab) hd
    unfold body
    refine WP.exists_execWithin ?_
    wram_exec [hdn, hy.zero_eq, hy.one_eq, hj]
    refine ⟨by unfold iterTime; omega, ⟨by wram_simp [hy.pS_eq], by wram_simp [hy.pL_eq],
      by wram_simp [hy.nn_eq], by wram_simp [hy.kk_eq], by wram_simp [hy.one_eq],
      by wram_simp [hy.zero_eq], by wram_simp [e, hy.dn_eq], ?_, fun c hc => ?_⟩, by wram_simp⟩
    · wram_simp
      rw [e]
      exact hy.lab_eq
    · wram_simp
      exact hy.mem_eq c hc
  · have hd' : (stopIter (blockTest S) (blockStep S) lab j).1 = false := by simpa using hd
    have hdn : y.regs dn = 0 := by rw [hy.dn_eq, ite_eq_right hd]
    obtain ⟨L, hLdef⟩ : ∃ L, (stopIter (blockTest S) (blockStep S) lab j).2 = L := ⟨_, rfl⟩
    have hL : FunAt y.mem l₀ L F := hLdef ▸ hy.lab_eq
    unfold body
    refine WP.exists_execWithin ?_
    wram_exec [hdn, hy.zero_eq, hy.pS_eq, hy.pL_eq, hy.nn_eq]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (FindViolationW.exec (y₁.comap fbank) (M := M) (F := F) (S := S) (lab := L)
        (by show PermListAt w y₁.mem (y₁.regs b0) S F; subst hy₁; wram_simp; exact hSy)
        (by show FunAt y₁.mem (y₁.regs b1) L F; subst hy₁; wram_simp; exact hL)
        (by show y₁.regs b2 = M; subst hy₁; wram_simp)
        hfit)
      renamed fbank_injective with y₂ ⟨⟨hout₂, hmem₂, -, -, -⟩, hframe₂⟩
    have k₂ : ∀ q : Fin 48, q.val < 16 → y₂.regs q = y₁.regs q :=
      fun q hq => hframe₂ q fun k => fbank_ne k q hq
    have em₂ : y₂.mem = y.mem := by rw [← em₁]; exact hmem₂
    have back₂ : ∀ q : Fin 48, q.val < 16 → y₂.regs q = y.regs q := by
      intro q hq
      rw [k₂ q hq]
      have n0 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
      have n1 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      have n2 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
      subst hy₁; wram_simp
    have z₂ : y₂.regs zero = 0 := (back₂ zero (by decide)).trans hy.zero_eq
    have o₂ : y₂.regs one = 1 := (back₂ one (by decide)).trans hy.one_eq
    have c₂ : y₂.regs cc = j := (back₂ cc (by decide)).trans hj
    have l₂ : y₂.regs pL = l₀ := (back₂ pL (by decide)).trans hy.pL_eq
    have hTF := (FindViolationW.time M S.length)
    cases hfv : findViolation S L with
    | none =>
      rw [hfv] at hout₂
      have hfd : y₂.regs b3 = 0 := hout₂
      have e : stopIter (blockTest S) (blockStep S) lab (j + 1) = (true, L) := by
        rw [stopIter_succ_of_test hd' (by rw [hLdef, blockTest, hfv]; rfl), hLdef]
      wram_exec [hfd, z₂, o₂, c₂]
      refine ⟨by unfold iterTime; omega, ⟨?_, ?_, ?_, ?_, by wram_simp [o₂], by wram_simp [z₂],
        by wram_simp [e], ?_, fun c hc => ?_⟩, by wram_simp [c₂]⟩
      · wram_simp; exact (back₂ pS (by decide)).trans hy.pS_eq
      · wram_simp [l₂]
      · wram_simp; exact (back₂ nn (by decide)).trans hy.nn_eq
      · wram_simp; exact (back₂ kk (by decide)).trans hy.kk_eq
      · wram_simp
        rw [e, em₂]
        exact hL
      · wram_simp
        rw [em₂]
        exact hy.mem_eq c hc
    | some q =>
      rw [hfv] at hout₂
      obtain ⟨hfd, hru, hrv⟩ := hout₂
      have hfd' : y₂.regs b3 = 1 := hfd
      have hru' : y₂.regs b4 = q.1 q.2 := hru
      have hrv' : y₂.regs b5 = q.1 (L q.2) := hrv
      have e : stopIter (blockTest S) (blockStep S) lab (j + 1) =
          (false, mergeL L (q.1 q.2) (q.1 (L q.2))) := by
        rw [stopIter_succ_of_not_test hd' (by rw [hLdef, blockTest, hfv]; rfl), hLdef,
          blockStep, hfv]
      wram_exec [hfd', z₂, hru', hrv', l₂]
      refine WP.name fun y₃ hy₃ => ?_
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      wram_call (MergeLW.exec (y₃.comap mbank) (M := M) (F := F) (lab := L) (a := q.1 q.2)
          (b := q.1 (L q.2))
          (by show FunAt y₃.mem (y₃.regs b0) L F; subst hy₃; wram_simp; rw [em₂]; exact hL)
          (by show y₃.regs b1 = _; subst hy₃; wram_simp)
          (by show y₃.regs b2 = _; subst hy₃; wram_simp)
          (hfit.of_le (by omega)))
        renamed mbank_injective with y₄ ⟨⟨hL₄, hmem₄, -, -, -⟩, hframe₄⟩
      have k₄ : ∀ r : Fin 48, r.val < 16 → y₄.regs r = y₃.regs r :=
        fun r hr => hframe₄ r fun k => mbank_ne k r hr
      have back₄ : ∀ r : Fin 48, r.val < 16 → r ≠ t → y₄.regs r = y.regs r := by
        intro r hr n3
        rw [k₄ r hr]
        have n0 : r ≠ b0 := Fin.ne_of_val_ne (by show r.val ≠ 16; omega)
        have n1 : r ≠ b1 := Fin.ne_of_val_ne (by show r.val ≠ 17; omega)
        have n2 : r ≠ b2 := Fin.ne_of_val_ne (by show r.val ≠ 18; omega)
        subst hy₃; wram_simp
        exact back₂ r hr
      have hl₃ : y₃.regs b0 = l₀ := by subst hy₃; wram_simp [l₂]
      wram_exec [(back₄ cc (by decide) (by decide)).trans hj,
        (back₄ one (by decide) (by decide)).trans hy.one_eq]
      refine ⟨by unfold iterTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩,
        by wram_simp [(back₄ cc (by decide) (by decide)).trans hj]⟩
      · wram_simp; exact (back₄ pS (by decide) (by decide)).trans hy.pS_eq
      · wram_simp; exact (back₄ pL (by decide) (by decide)).trans hy.pL_eq
      · wram_simp; exact (back₄ nn (by decide) (by decide)).trans hy.nn_eq
      · wram_simp; exact (back₄ kk (by decide) (by decide)).trans hy.kk_eq
      · wram_simp; exact (back₄ one (by decide) (by decide)).trans hy.one_eq
      · wram_simp; exact (back₄ zero (by decide) (by decide)).trans hy.zero_eq
      · wram_simp [e]; exact (back₄ dn (by decide) (by decide)).trans hdn
      · wram_simp
        rw [e]
        have h4 : FunAt y₄.mem (y₃.regs b0) (mergeL L (q.1 q.2) (q.1 (L q.2))) F := hL₄
        rw [hl₃] at h4
        exact h4
      · wram_simp
        have h4 : y₄.mem c = y₃.mem c := hmem₄ c (by
          show ¬(y₃.regs b0 + 1 ≤ c ∧ c < y₃.regs b0 + 1 + M); rw [hl₃]; exact hc)
        rw [h4, em₃, em₂]
        exact hy.mem_eq c hc

set_option maxHeartbeats 2000000 in
/-- **The merging loop.** With generators `S` (degree `M`, `PermListAt`) at `pS` below the label
address `l₀`, labels `lab` (`FunAt`) at `l₀` in `pL`, `M` in `nn`, and `l₀ + 1 + M + |S| M` fitting
a word, the program overwrites the labels by `blockLoop S M lab` within `time M |S|` instructions.
Memory outside the label cells and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 48) {M : ℕ} {S : List (Equiv.Perm (Fin M))}
    {lab : Fin M → Fin M} (hS : PermListAt w x.mem (x.regs pS) S (x.regs pL))
    (hL : FunAt x.mem (x.regs pL) lab (x.regs pL + 1 + M)) (hn : x.regs nn = M)
    (hfit : Fits w (x.regs pL + 1 + M + S.length * M)) :
    ∃ y, ExecWithin w program x y (time M S.length) ∧
      FunAt y.mem (x.regs pL) (blockLoop S M lab) (x.regs pL + 1 + M) ∧
      (∀ c, ¬(x.regs pL + 1 ≤ c ∧ c < x.regs pL + 1 + M) → y.mem c = x.mem c) ∧
      y.regs pS = x.regs pS ∧ y.regs pL = x.regs pL ∧ y.regs nn = M := by
  unfold program time
  wram_exec [hn]
  refine WP.name fun y hy => ?_
  have hyc : y.regs cc = 0 := by subst hy; wram_simp
  have hI : BInv (x.regs pS) (x.regs pL) M x.mem S lab (x.regs pL + 1 + M) (y.regs cc) y := by
    rw [hyc]
    subst hy
    exact ⟨by wram_simp, by wram_simp, by wram_simp [hn], by wram_simp [hn], by wram_simp,
      by wram_simp, by wram_simp; rfl, by wram_simp; exact hL, fun c _ => by wram_simp⟩
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := cc) (limit := kk) (body := body)
    (BInv (x.regs pS) (x.regs pL) M x.mem S lab (x.regs pL + 1 + M)) (fun y hy => hy.kk_eq)
    (body_step hS le_rfl hfit) (by omega) hI
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ⟨by omega, ?_, hIz.mem_eq, hIz.pS_eq, hIz.pL_eq, hIz.nn_eq⟩
  rw [blockLoop_eq_stopIter]
  exact hIz.lab_eq

end BlockLoopW

/-! ### `PairLabelsW`: merging along a list of pairs -/

namespace PairLabelsW

/-- The bank of `MergeLW`: register `j` is register `16 + j`. -/
def mbank (j : Fin 16) : Fin 32 := ⟨16 + j.val, by omega⟩

theorem mbank_injective : mbank.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [mbank] at this; exact Fin.ext (by omega)

theorem mbank_ne (j : Fin 16) (i : Fin 32) (hi : i.val < 16) : mbank j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [mbank] at this; omega

/-- Input: the first points of the pairs (a word array; preserved). -/
abbrev pA : Fin 32 := 0
/-- Input: the second points of the pairs (a word array; preserved). -/
abbrev pB : Fin 32 := 1
/-- Input: the number of pairs (preserved). -/
abbrev np : Fin 32 := 2
/-- Input: the address of the labels (`FunAt`; overwritten in place). -/
abbrev pL : Fin 32 := 3
/-- Loop index. -/
abbrev kk : Fin 32 := 4
/-- Scratch. -/
abbrev t : Fin 32 := 5
/-- Constant one. -/
abbrev one : Fin 32 := 6
/-- Bank register `MergeLW.pL`. -/
abbrev m0 : Fin 32 := 16
/-- Bank register `MergeLW.ra`. -/
abbrev m1 : Fin 32 := 17
/-- Bank register `MergeLW.rb`. -/
abbrev m2 : Fin 32 := 18

/-- One pair: merge the classes of its points. -/
def body : Code .standard 32 := ram[
  t ← pA + kk; t ← *t; m1 ← t; t ← pB + kk; t ← *t; m2 ← t; m0 ← pL;
  ⟪MergeLW.program.rename mbank⟫; kk ← kk + one ]

/-- All pairs. -/
def loop : Code .standard 32 := .loop (.lt kk np) body

/-- **Merging along pairs** (`ps.foldl (fun lab p => mergeL lab p.1 p.2) lab`), in place. -/
def program : Code .standard 32 := ram[ one ← #1; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for `M` points and `l` pairs. -/
def time (M l : ℕ) : ℕ := l * (MergeLW.time M + 10 + 2) + 4

private structure PInv (a₀ b₀ l₀ M : ℕ) (m₀ : ℕ → ℕ) (ps : List (Fin M × Fin M))
    (lab : Fin M → Fin M) (F : ℕ) (k : ℕ) (y : Data 32) : Prop where
  pA_eq : y.regs pA = a₀
  pB_eq : y.regs pB = b₀
  np_eq : y.regs np = ps.length
  pL_eq : y.regs pL = l₀
  one_eq : y.regs one = 1
  lab_eq : FunAt y.mem l₀ ((ps.take k).foldl (fun lab p => mergeL lab p.1 p.2) lab) F
  mem_eq : ∀ c, ¬(l₀ + 1 ≤ c ∧ c < l₀ + 1 + M) → y.mem c = m₀ c

private theorem body_step {w a₀ b₀ l₀ M F : ℕ} {m₀ : ℕ → ℕ} {ps : List (Fin M × Fin M)}
    {lab : Fin M → Fin M} (hA : WordsAt m₀ a₀ (ps.map fun p => (p.1 : ℕ)) l₀)
    (hB : WordsAt m₀ b₀ (ps.map fun p => (p.2 : ℕ)) l₀) (hfit : Fits w F)
    (y : Data 32) (hy : PInv a₀ b₀ l₀ M m₀ ps lab F (y.regs kk) y) (hlt : y.regs kk < ps.length) :
    ∃ z, ExecWithin w body y z (MergeLW.time M + 10) ∧
      PInv a₀ b₀ l₀ M m₀ ps lab F (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hAf := hA.1
  have hBf := hB.1
  rw [List.length_map] at hAf hBf
  have hLf := hy.lab_eq.1
  have ea : y.mem (a₀ + k) = ps[k].1 := by
    rw [hy.mem_eq _ (by omega), hA.2 k (by rw [List.length_map]; exact hlt),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
  have eb : y.mem (b₀ + k) = ps[k].2 := by
    rw [hy.mem_eq _ (by omega), hB.2 k (by rw [List.length_map]; exact hlt),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map]
  have f1 : Fits w (a₀ + k) := hfit.of_le (by omega)
  have f2 : Fits w (b₀ + k) := hfit.of_le (by omega)
  have f3 : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  refine WP.exists_execWithin ?_
  wram_exec [hy.pA_eq, hy.pB_eq, hy.pL_eq, hk, ea, eb]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (MergeLW.exec (y₁.comap mbank) (M := M) (F := F)
      (lab := (ps.take k).foldl (fun lab p => mergeL lab p.1 p.2) lab) (a := ps[k].1)
      (b := ps[k].2)
      (by show FunAt y₁.mem (y₁.regs m0) _ F; subst hy₁; wram_simp; exact hy.lab_eq)
      (by show y₁.regs m1 = _; subst hy₁; wram_simp)
      (by show y₁.regs m2 = _; subst hy₁; wram_simp)
      hfit)
    renamed mbank_injective with y₂ ⟨⟨hL₂, hmem₂, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ r : Fin 32, r.val < 16 → y₂.regs r = y₁.regs r :=
    fun r hr => hframe₂ r fun j => mbank_ne j r hr
  have hl₁ : y₁.regs m0 = l₀ := by subst hy₁; wram_simp [hy.pL_eq]
  have back : ∀ r : Fin 32, r.val < 16 → r ≠ t → y₂.regs r = y.regs r := by
    intro r hr hrt
    rw [k₂ r hr]
    have n0 : r ≠ m0 := Fin.ne_of_val_ne (by show r.val ≠ 16; omega)
    have n1 : r ≠ m1 := Fin.ne_of_val_ne (by show r.val ≠ 17; omega)
    have n2 : r ≠ m2 := Fin.ne_of_val_ne (by show r.val ≠ 18; omega)
    subst hy₁; wram_simp
  have hfold : (ps.take (k + 1)).foldl (fun lab p => mergeL lab p.1 p.2) lab =
      mergeL ((ps.take k).foldl (fun lab p => mergeL lab p.1 p.2) lab) ps[k].1 ps[k].2 := by
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
  wram_exec [(back kk (by decide) (by decide)).trans hk, (back one (by decide) (by decide)).trans
    hy.one_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩,
    by wram_simp [(back kk (by decide) (by decide)).trans hk]⟩
  · wram_simp; exact (back pA (by decide) (by decide)).trans hy.pA_eq
  · wram_simp; exact (back pB (by decide) (by decide)).trans hy.pB_eq
  · wram_simp; exact (back np (by decide) (by decide)).trans hy.np_eq
  · wram_simp; exact (back pL (by decide) (by decide)).trans hy.pL_eq
  · wram_simp; exact (back one (by decide) (by decide)).trans hy.one_eq
  · wram_simp
    rw [hfold]
    have h2 : FunAt y₂.mem (y₁.regs m0) _ F := hL₂
    rw [hl₁] at h2
    exact h2
  · wram_simp
    have h2 : y₂.mem c = y₁.mem c := hmem₂ c (by
      show ¬(y₁.regs m0 + 1 ≤ c ∧ c < y₁.regs m0 + 1 + M); rw [hl₁]; exact hc)
    rw [h2, em₁]
    exact hy.mem_eq c hc

/-- **Merging along pairs.** With the first and second points of the pairs `ps` as word arrays at
`pA`, `pB` below the label address `l₀`, `|ps|` in `np`, labels `lab` (`FunAt`) at `l₀` in `pL`
below `F`, and `F` fitting a word, the program overwrites the labels by
`ps.foldl (fun lab p => mergeL lab p.1 p.2) lab` within `time M |ps|` instructions. Memory outside
the label cells and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {M F : ℕ} {ps : List (Fin M × Fin M)} {lab : Fin M → Fin M}
    (hA : WordsAt x.mem (x.regs pA) (ps.map fun p => (p.1 : ℕ)) (x.regs pL))
    (hB : WordsAt x.mem (x.regs pB) (ps.map fun p => (p.2 : ℕ)) (x.regs pL))
    (hnp : x.regs np = ps.length) (hL : FunAt x.mem (x.regs pL) lab F) (hfit : Fits w F) :
    ∃ y, ExecWithin w program x y (time M ps.length) ∧
      FunAt y.mem (x.regs pL) (ps.foldl (fun lab p => mergeL lab p.1 p.2) lab) F ∧
      (∀ c, ¬(x.regs pL + 1 ≤ c ∧ c < x.regs pL + 1 + M) → y.mem c = x.mem c) ∧
      y.regs pA = x.regs pA ∧ y.regs pB = x.regs pB ∧ y.regs np = ps.length ∧
      y.regs pL = x.regs pL := by
  have f1 : Fits w 1 := hfit.of_le (by have := hL.1; omega)
  unfold program time
  wram_exec
  refine WP.name fun y hy => ?_
  have hyk : y.regs kk = 0 := by subst hy; wram_simp
  have hI : PInv (x.regs pA) (x.regs pB) (x.regs pL) M x.mem ps lab F (y.regs kk) y := by
    rw [hyk]
    subst hy
    exact ⟨by wram_simp, by wram_simp, by wram_simp [hnp], by wram_simp, by wram_simp,
      by wram_simp; exact hL, fun c _ => by wram_simp⟩
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := kk) (limit := np) (body := body)
    (PInv (x.regs pA) (x.regs pB) (x.regs pL) M x.mem ps lab F) (fun y hy => hy.np_eq)
    (body_step hA hB hfit) (by omega) hI
  rw [hyk, Nat.sub_zero] at hz
  subst hy
  refine WP.of_execWithin hz ⟨by omega, ?_, hIz.mem_eq, hIz.pA_eq, hIz.pB_eq, hIz.np_eq,
    hIz.pL_eq⟩
  have h := hIz.lab_eq
  rw [List.take_length] at h
  exact h

end PairLabelsW

/-! ### `BlockLabelsW`: the finest invariant partition relating given pairs -/

namespace BlockLabelsW

/-- The shared bank: register `j` is register `16 + j`. -/
def bank {k : ℕ} (hk : k ≤ 48) (j : Fin k) : Fin 64 := ⟨16 + j.val, by have := j.2; omega⟩

theorem bank_injective {k : ℕ} (hk : k ≤ 48) : (bank hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [bank] at this; exact Fin.ext (by omega)

theorem bank_ne {k : ℕ} (hk : k ≤ 48) (j : Fin k) (i : Fin 64) (hi : i.val < 16) :
    bank hk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [bank] at this; omega

/-- Input: the generators `S` (`PermListAt`, degree `M`; preserved). -/
abbrev pS : Fin 64 := 0
/-- Input: the first points of the pairs (a word array; preserved). -/
abbrev pA : Fin 64 := 1
/-- Input: the second points of the pairs (a word array; preserved). -/
abbrev pB : Fin 64 := 2
/-- Input: the number of pairs (preserved). -/
abbrev np : Fin 64 := 3
/-- Input: the number `M` of points (preserved). -/
abbrev nn : Fin 64 := 4
/-- The frontier. -/
abbrev frontier : Fin 64 := 5
/-- Output: the address of the labels, the initial frontier. -/
abbrev res : Fin 64 := 6
/-- Bank register 0. -/
abbrev c0 : Fin 64 := 16
/-- Bank register 1. -/
abbrev c1 : Fin 64 := 17
/-- Bank register 2. -/
abbrev c2 : Fin 64 := 18
/-- Bank register 3. -/
abbrev c3 : Fin 64 := 19
/-- Bank register 4. -/
abbrev c4 : Fin 64 := 20

/-- **The finest invariant partition relating the pairs** (`blockLabels S ps`): the discrete
labels (`PermOne`), the merges along the pairs (`PairLabelsW`), the merging loop (`BlockLoopW`). -/
def program : Code .standard 64 := ram[
  res ← frontier; c4 ← nn; c2 ← frontier; ⟪PermOne.program.rename (bank (k := 12) (by omega))⟫;
  frontier ← c2;
  c0 ← pA; c1 ← pB; c2 ← np; c3 ← res; ⟪PairLabelsW.program.rename (bank (k := 32) (by omega))⟫;
  c0 ← pS; c1 ← res; c2 ← nn; ⟪BlockLoopW.program.rename (bank (k := 48) le_rfl)⟫ ]

/-- The instruction bound for `M` points, `l` generators and `q` pairs. -/
def time (M l q : ℕ) : ℕ := PermOne.time M + PairLabelsW.time M q + BlockLoopW.time M l + 20

set_option maxHeartbeats 2000000 in
/-- **The finest invariant partition relating the pairs.** With generators `S` (degree `M`) at
`pS` and the pairs `ps` as two word arrays at `pA`, `pB` (`|ps|` in `np`), all below the frontier
`f`, `M` in `nn`, and `f + 1 + M + |S| M` fitting a word, the program writes `blockLabels S ps`
(`FunAt`) at `f` (in `res`), advances the frontier to at most `f + 1 + M`, within
`time M |S| |ps|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 64) {M f : ℕ} {S : List (Equiv.Perm (Fin M))}
    {ps : List (Fin M × Fin M)} (hf : x.regs frontier = f) (hn : x.regs nn = M)
    (hS : PermListAt w x.mem (x.regs pS) S f)
    (hA : WordsAt x.mem (x.regs pA) (ps.map fun p => (p.1 : ℕ)) f)
    (hB : WordsAt x.mem (x.regs pB) (ps.map fun p => (p.2 : ℕ)) f)
    (hnp : x.regs np = ps.length) (hfit : Fits w (f + 1 + M + S.length * M)) :
    ∃ y, ExecWithin w program x y (time M S.length ps.length) ∧ y.regs res = f ∧
      FunAt y.mem f (blockLabels S ps) (f + 1 + M) ∧ y.regs frontier ≤ f + 1 + M ∧
      f + 1 + M ≤ y.regs frontier ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pS = x.regs pS ∧ y.regs pA = x.regs pA ∧ y.regs pB = x.regs pB ∧
      y.regs np = ps.length ∧ y.regs nn = M := by
  unfold program time
  wram_exec [hf, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermOne.exec (y₁.comap (bank (k := 12) (by omega))) (N := M) (f := f)
      (by show y₁.regs c2 = f; subst hy₁; wram_simp)
      (by show y₁.regs c4 = M; subst hy₁; wram_simp)
      (by unfold PermOne.alloc; exact hfit.of_le (by omega)))
    renamed (bank_injective (k := 12) (by omega)) with y₂ ⟨⟨hres₂, hP₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ r : Fin 64, r.val < 16 → y₂.regs r = y₁.regs r :=
    fun r hr => hout₂ r fun j => bank_ne _ j r hr
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs c2 = v := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem f (1 : Equiv.Perm (Fin M)) F₁ := by rw [← hF₁]; exact hP₂
  have hF₁hi : F₁ ≤ f + PermOne.alloc M := by rw [← hF₁]; exact hfr₂
  have hF₁lo : f + 1 + M ≤ F₁ := hP₂'.1
  unfold PermOne.alloc at hF₁hi
  have hid : FunAt y₂.mem f (id : Fin M → Fin M) (f + 1 + M) := by
    have h := funAt_of_permAt hP₂'
    rw [Equiv.Perm.coe_one] at h
    exact ⟨le_rfl, h.2.1, h.2.2⟩
  have back₂ : ∀ r : Fin 64, r.val < 5 → y₂.regs r = x.regs r := by
    intro r hr
    rw [k₂ r (by omega)]
    have n1 : r ≠ res := Fin.ne_of_val_ne (by show r.val ≠ 6; omega)
    have n2 : r ≠ c4 := Fin.ne_of_val_ne (by show r.val ≠ 20; omega)
    have n3 : r ≠ c2 := Fin.ne_of_val_ne (by show r.val ≠ 18; omega)
    subst hy₁; wram_simp
  have y₂res : y₂.regs res = f := by rw [k₂ res (by decide)]; subst hy₁; wram_simp [hf]
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  wram_exec [hF₁, back₂ pA (by decide), back₂ pB (by decide), back₂ np (by decide), y₂res, hnp]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (PairLabelsW.exec (y₃.comap (bank (k := 32) (by omega))) (M := M) (F := f + 1 + M)
      (ps := ps) (lab := id)
      (by show WordsAt y₃.mem (y₃.regs c0) _ (y₃.regs c3); subst hy₃; wram_simp
          exact hA.mono_mem m₂)
      (by show WordsAt y₃.mem (y₃.regs c1) _ (y₃.regs c3); subst hy₃; wram_simp
          exact hB.mono_mem m₂)
      (by show y₃.regs c2 = ps.length; subst hy₃; wram_simp)
      (by show FunAt y₃.mem (y₃.regs c3) id (f + 1 + M); subst hy₃; wram_simp; exact hid)
      (hfit.of_le (by omega)))
    renamed (bank_injective (k := 32) (by omega)) with y₄ ⟨⟨hL₄, hmem₄, -, -, -, hc3₄⟩, hout₄⟩
  have k₄ : ∀ r : Fin 64, r.val < 16 → y₄.regs r = y₃.regs r :=
    fun r hr => hout₄ r fun j => bank_ne _ j r hr
  have hc3₃ : y₃.regs c3 = f := by subst hy₃; wram_simp [y₂res]
  have hL₄' : FunAt y₄.mem f (pairLabels ps) (f + 1 + M) := by
    have h : FunAt y₄.mem (y₃.regs c3) _ (f + 1 + M) := hL₄
    rw [hc3₃] at h
    exact h
  have hmem₄' : ∀ c, ¬(f + 1 ≤ c ∧ c < f + 1 + M) → y₄.mem c = y₂.mem c := fun c hc => by
    have h : y₄.mem c = y₃.mem c := hmem₄ c (by
      show ¬(y₃.regs c3 + 1 ≤ c ∧ c < y₃.regs c3 + 1 + M); rw [hc3₃]; exact hc)
    rw [h, em₃]
  have back₄ : ∀ r : Fin 64, r.val < 7 → r ≠ frontier → y₄.regs r = y₂.regs r := by
    intro r hr n4
    rw [k₄ r (by omega)]
    have n0 : r ≠ c0 := Fin.ne_of_val_ne (by show r.val ≠ 16; omega)
    have n1 : r ≠ c1 := Fin.ne_of_val_ne (by show r.val ≠ 17; omega)
    have n2 : r ≠ c2 := Fin.ne_of_val_ne (by show r.val ≠ 18; omega)
    have n3 : r ≠ c3 := Fin.ne_of_val_ne (by show r.val ≠ 19; omega)
    subst hy₃; wram_simp
  wram_exec [back₄ pS (by decide) (by decide), back₂ pS (by decide),
    back₄ res (by decide) (by decide), y₂res,
    back₄ nn (by decide) (by decide), back₂ nn (by decide), hn]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (BlockLoopW.exec (y₅.comap (bank (k := 48) le_rfl)) (M := M) (S := S)
      (lab := pairLabels ps)
      (by show PermListAt w y₅.mem (y₅.regs c0) S (y₅.regs c1); subst hy₅; wram_simp
          exact hS.mono_mem fun a ha => (hmem₄' a (by omega)).trans (m₂ a ha))
      (by show FunAt y₅.mem (y₅.regs c1) _ (y₅.regs c1 + 1 + M); subst hy₅; wram_simp
          exact hL₄')
      (by show y₅.regs c2 = M; subst hy₅; wram_simp)
      (by show Fits w (y₅.regs c1 + 1 + M + S.length * M); subst hy₅; wram_simp; exact hfit))
    renamed (bank_injective (k := 48) le_rfl) with y₆ ⟨⟨hL₆, hmem₆, -, -, -⟩, hout₆⟩
  have k₆ : ∀ r : Fin 64, r.val < 16 → y₆.regs r = y₅.regs r :=
    fun r hr => hout₆ r fun j => bank_ne _ j r hr
  have hc1₅ : y₅.regs c1 = f := by subst hy₅; wram_simp [back₄ res (by decide) (by decide), y₂res]
  have r₆ : y₆.regs res = f := by
    rw [k₆ res (by decide)]; subst hy₅; wram_simp [back₄ res (by decide) (by decide), y₂res]
  have fr₆ : y₆.regs frontier = F₁ := by
    rw [k₆ frontier (by decide)]; subst hy₅; wram_simp
    rw [k₄ frontier (by decide)]
    subst hy₃; wram_simp [hF₁]
  have hL₆' : FunAt y₆.mem f (blockLabels S ps) (f + 1 + M) := by
    have h : FunAt y₆.mem (y₅.regs c1) (blockLoop S M (pairLabels ps)) (y₅.regs c1 + 1 + M) :=
      hL₆
    rw [hc1₅] at h
    exact h
  have m₆ : ∀ a < f, y₆.mem a = x.mem a := fun a ha => by
    have h : y₆.mem a = y₅.mem a := hmem₆ a (by
      show ¬(y₅.regs c1 + 1 ≤ a ∧ a < y₅.regs c1 + 1 + M); rw [hc1₅]; omega)
    rw [h, em₅, hmem₄' a (by omega), m₂ a ha]
  have keep₆ : ∀ r : Fin 64, r.val < 5 → y₆.regs r = x.regs r := by
    intro r hr
    rw [k₆ r (by omega)]
    have n0 : r ≠ c0 := Fin.ne_of_val_ne (by show r.val ≠ 16; omega)
    have n1 : r ≠ c1 := Fin.ne_of_val_ne (by show r.val ≠ 17; omega)
    have n2 : r ≠ c2 := Fin.ne_of_val_ne (by show r.val ≠ 18; omega)
    subst hy₅; wram_simp
    rw [back₄ r (by omega) (Fin.ne_of_val_ne (by show r.val ≠ 5; omega)), back₂ r hr]
  refine ⟨by omega, r₆, hL₆', by rw [fr₆]; omega, by rw [fr₆]; omega, m₆, keep₆ pS (by decide),
    keep₆ pA (by decide), keep₆ pB (by decide), (keep₆ np (by decide)).trans hnp,
    (keep₆ nn (by decide)).trans hn⟩

/-- **The finest invariant partition relating the pairs, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 64 → Fin r) (hgr : gr.Injective) (x : Data r) {M f : ℕ}
    {S : List (Equiv.Perm (Fin M))} {ps : List (Fin M × Fin M)} (hf : x.regs (gr frontier) = f)
    (hn : x.regs (gr nn) = M) (hS : PermListAt w x.mem (x.regs (gr pS)) S f)
    (hA : WordsAt x.mem (x.regs (gr pA)) (ps.map fun p => (p.1 : ℕ)) f)
    (hB : WordsAt x.mem (x.regs (gr pB)) (ps.map fun p => (p.2 : ℕ)) f)
    (hnp : x.regs (gr np) = ps.length) (hfit : Fits w (f + 1 + M + S.length * M)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time M S.length ps.length) ∧
      y.regs (gr res) = f ∧ FunAt y.mem f (blockLabels S ps) (f + 1 + M) ∧
      y.regs (gr frontier) ≤ f + 1 + M ∧ f + 1 + M ≤ y.regs (gr frontier) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (gr pS) = x.regs (gr pS) ∧
      y.regs (gr pA) = x.regs (gr pA) ∧ y.regs (gr pB) = x.regs (gr pB) ∧
      y.regs (gr np) = ps.length ∧ y.regs (gr nn) = M ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hn hS hA hB hnp hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end BlockLabelsW

end ShortestVectorLIP.WordRAM.KL90W
