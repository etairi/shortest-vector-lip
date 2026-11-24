import SingleExponentialLIP.WordRAM.Groups.CosetRelGL

/-!
# Merging compact cosets on the word RAM (Lemma 17)

Lemma 17 of the paper merges compact cosets with a common reference lattice `M` into the smallest
coset containing their union: the representative of the first coset, and the generators of all
groups together with the relative maps `a₁⁻¹ aᵢ ∈ GL(M)`, pruned by strict enlargement. At
Level F this is `CosetF.merge` (`Algorithm/Cosets.lean`; correctness `isSmallestCoset_mergeWith`).
This file implements it on the word RAM, refining `CosetF.merge` exactly on all inputs, with the
relative maps computed by `RelGLW` (`Groups/CosetRelGL.lean`) and the pruning by `MatPruneW`
(`Groups/Cosets.lean`). It proves no numbered lemma of the paper.

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`. Since the outputs of
`RelGLW` (through `RatSolveW`) are only known to be valid while memory below their final frontier
is unchanged, the list of candidate generators grows "append-only": after each relative map it is
copied to the frontier (`ArrayCopy`) and extended there.

## Programs

* `MergeW` (`MC.r + 271` registers: `MatPruneW` in the bank `0, …, MC.r + 71` through
  `Fin.castLE`, `RelGLW` in the bank `MC.r + 72, …, MC.r + 242`, `ArrayCopy` in
  `MC.r + 72, …, MC.r + 78`): from a list of cosets at `pcs` (`CosetListAt`), the coset
  `CosetF.merge O Cs` (`OptCosetAt` at the address in `res`). For `Cs = C :: Ds`: the candidate list
  starts as the generators of `C`; for each `D ∈ Ds` of the rank of `C`, `RelGLW` computes
  `relGL C.rep D.rep` and, when it is defined, the list is copied with this matrix and the
  generators of `D` appended (`mergeCands`); then `MatPruneW` prunes it, and the record of the
  merged coset shares the basis and the representative images of `C`.

## Main results

* Level F: `mergeCands` (the candidates after `k` cosets), `mergeCands_succ`, `merge_cons_eq`,
  `length_mergeCands_le`, `digitLen_mergeCands_le`.
* `MergeW.exec` and `MergeW.exec_rename`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-! ### Level F: the candidate generators of the merge -/

section MergeLevelF

open Algorithm

variable {n n' : ℕ}

/-- The candidate generators of the merge of `C :: Ds` after the first `k` cosets of `Ds`. -/
def mergeCands (C : CosetF n n') (Ds : List (CosetF n n')) (k : ℕ) : List (GL (Fin C.d) ℤ) :=
  C.gens ++ ((Ds.take k).filterMap C.dataOver).flatMap C.relGens

/-- Before any coset of `Ds`, the candidates are the generators of `C`. -/
theorem mergeCands_zero (C : CosetF n n') (Ds : List (CosetF n n')) :
    mergeCands C Ds 0 = C.gens := by
  simp [mergeCands]

/-- One more coset of `Ds`. -/
theorem mergeCands_succ (C : CosetF n n') (Ds : List (CosetF n n')) {k : ℕ} (hk : k < Ds.length) :
    mergeCands C Ds (k + 1) =
      mergeCands C Ds k ++ (C.dataOver Ds[k]).toList.flatMap C.relGens := by
  unfold mergeCands
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.filterMap_append, List.flatMap_append,
    List.append_assoc]
  congr 2

/-- **The merge in terms of the candidates.** -/
theorem merge_cons_eq (O : MembershipOracle) (C : CosetF n n') (Ds : List (CosetF n n')) :
    CosetF.merge O (C :: Ds) =
      some ⟨C.d, C.src, C.rep, matPrune O [] (mergeCands C Ds Ds.length)⟩ := by
  rw [CosetF.merge_cons]
  unfold mergeCands
  rw [List.take_length]

/-- A coset of another rank contributes nothing. -/
theorem dataOver_eq_none_cosets {C D : CosetF n n'} (h : D.d ≠ C.d) : C.dataOver D = none := by
  unfold CosetF.dataOver
  exact dite_eq_right h

/-- A coset of the same rank contributes its data over the basis of `C`. -/
theorem dataOver_eq_some_cosets {C D : CosetF n n'} (h : D.d = C.d) :
    C.dataOver D = some (fun i => D.rep (Fin.cast h.symm i), h ▸ D.gens) := by
  unfold CosetF.dataOver
  exact dite_eq_left h

/-- A defined relative map contributes itself and the generators. -/
theorem relGens_eq_cons_cosets {C : CosetF n n'} {p : (Fin C.d → Vec n') × List (GL (Fin C.d) ℤ)}
    {g : GL (Fin C.d) ℤ} (h : relGL C.rep p.1 = some g) : C.relGens p = g :: p.2 := by
  unfold CosetF.relGens
  rw [h]

/-- An undefined relative map contributes nothing. -/
theorem relGens_eq_nil_cosets {C : CosetF n n'} {p : (Fin C.d → Vec n') × List (GL (Fin C.d) ℤ)}
    (h : relGL C.rep p.1 = none) : C.relGens p = [] := by
  unfold CosetF.relGens
  rw [h]

/-- Transporting a list along an equality of dimensions keeps its length. -/
theorem length_cast_cosets {a b : ℕ} (h : a = b) (l : List (GL (Fin a) ℤ)) :
    (h ▸ l).length = l.length := by
  subst h
  rfl

/-- The contribution of one coset has at most `1 + |D.gens|` candidates. -/
theorem length_contrib_le (C D : CosetF n n') :
    ((C.dataOver D).toList.flatMap C.relGens).length ≤ 1 + D.gens.length := by
  by_cases h : D.d = C.d
  · rw [dataOver_eq_some_cosets h]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold CosetF.relGens
    split
    · simp only [List.length_cons]
      rw [length_cast_cosets]
      omega
    · simp
  · rw [dataOver_eq_none_cosets h]
    simp

/-- **The number of candidates**: at most the generators of `C` and one more than the generators of
each coset of `Ds` considered. -/
theorem length_mergeCands_le (C : CosetF n n') (Ds : List (CosetF n n')) (k : ℕ) :
    (mergeCands C Ds k).length ≤ C.gens.length + k + ((Ds.take k).map fun D => D.gens.length).sum := by
  induction k with
  | zero => simp [mergeCands_zero]
  | succ k ih =>
    by_cases hk : k < Ds.length
    · rw [mergeCands_succ C Ds hk, List.length_append, List.take_add_one,
        List.getElem?_eq_getElem hk]
      have := length_contrib_le C Ds[k]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil]
      omega
    · have e : Ds.take (k + 1) = Ds.take k := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have e' : mergeCands C Ds (k + 1) = mergeCands C Ds k := by
        unfold mergeCands; rw [e]
      rw [e', e]
      omega

end MergeLevelF

/-! ### Representations -/

section MergeRep

/-- A list of vectors transported along an equality of their number. -/
theorem VecListAt.cast_cosets {w : ℕ} {m : ℕ → ℕ} {p f d₁ d₂ k : ℕ} {V : Fin d₁ → Fin k → ℚ}
    (h : VecListAt w m p V f) (hd : d₁ = d₂) :
    VecListAt w m p (fun i : Fin d₂ => V (Fin.cast hd.symm i)) f := by
  subst hd
  simpa using h

/-- **Appending to a copied list of matrices.** If the memory `mem'` holds at `Q` the length
`|l| + 1 + |l'|`, then the pointers of `l` (copied from `P`), the pointer `A` of `g`, and the
pointers of `l'` (copied from `DG`), it holds the list `l ++ g :: l'`. -/
theorem glListAt_append_cosets {w : ℕ} {mem mem' : ℕ → ℕ} {d P Q DG F F' A : ℕ}
    {l l' : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ}
    (hl : GLListAt w mem P l F) (hl' : GLListAt w mem DG l' F) (hA : IntMatTableAt w mem A g.1 F)
    (hQF : Q + 1 + (l.length + 1 + l'.length) ≤ F') (hFF : F ≤ F') (hm : ∀ c < F, mem' c = mem c)
    (h0 : mem' Q = l.length + 1 + l'.length)
    (h1 : ∀ k < l.length, mem' (Q + 1 + k) = mem (P + 1 + k))
    (h2 : mem' (Q + 1 + l.length) = A)
    (h3 : ∀ j < l'.length, mem' (Q + 1 + l.length + 1 + j) = mem (DG + 1 + j)) :
    GLListAt w mem' Q (l ++ g :: l') F' := by
  refine ⟨by simp; omega, by simp; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_cons] at hk
  rcases lt_trichotomy k l.length with hk' | hk' | hk'
  · rw [List.getElem_append_left hk', h1 k hk']
    exact ((hl.2.2 k hk').mono_mem hm).mono hFF
  · subst hk'
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rw [h2]
    exact (hA.mono_mem hm).mono hFF
  · obtain ⟨j, rfl⟩ : ∃ j, k = l.length + 1 + j := ⟨k - l.length - 1, by omega⟩
    have hj : j < l'.length := by omega
    have e : (l ++ g :: l')[l.length + 1 + j]'(by simp; omega) = l'[j] := by
      rw [List.getElem_append_right (by omega)]
      simp only [show l.length + 1 + j - l.length = j + 1 by omega, List.getElem_cons_succ]
    rw [e, show Q + 1 + (l.length + 1 + j) = Q + 1 + l.length + 1 + j by omega, h3 j hj]
    exact ((hl'.2.2 j hj).mono_mem hm).mono hFF

end MergeRep

/-! ### The program -/

namespace MergeW

open Algorithm

variable {O : MembershipOracle} {MC : MembershipCode O}

/-- Bank register `MatPruneW.pl`. -/
abbrev mPl : Fin (MC.r + 271) := ⟨MC.r + 58, by omega⟩
/-- Bank register `MatPruneW.beta`. -/
abbrev mBeta : Fin (MC.r + 271) := ⟨MC.r + 59, by omega⟩
/-- Bank register `MatPruneW.half`. -/
abbrev mHalf : Fin (MC.r + 271) := ⟨MC.r + 60, by omega⟩
/-- Bank register `MatPruneW.frontier`. -/
abbrev mFrontier : Fin (MC.r + 271) := ⟨MC.r + 61, by omega⟩
/-- Bank register `MatPruneW.res`. -/
abbrev mRes : Fin (MC.r + 271) := ⟨MC.r + 62, by omega⟩
/-- Bank register `ArrayCopy.src`. -/
abbrev xSrc : Fin (MC.r + 271) := ⟨MC.r + 72, by omega⟩
/-- Bank register `ArrayCopy.dst`. -/
abbrev xDst : Fin (MC.r + 271) := ⟨MC.r + 73, by omega⟩
/-- Bank register `ArrayCopy.len`. -/
abbrev xLen : Fin (MC.r + 271) := ⟨MC.r + 74, by omega⟩
/-- Bank register `RelGLW.pB`. -/
abbrev gPB : Fin (MC.r + 271) := ⟨MC.r + 224, by omega⟩
/-- Bank register `RelGLW.pY`. -/
abbrev gPY : Fin (MC.r + 271) := ⟨MC.r + 225, by omega⟩
/-- Bank register `RelGLW.beta`. -/
abbrev gBeta : Fin (MC.r + 271) := ⟨MC.r + 226, by omega⟩
/-- Bank register `RelGLW.half`. -/
abbrev gHalf : Fin (MC.r + 271) := ⟨MC.r + 227, by omega⟩
/-- Bank register `RelGLW.frontier`. -/
abbrev gFrontier : Fin (MC.r + 271) := ⟨MC.r + 228, by omega⟩
/-- Bank register `RelGLW.flag`. -/
abbrev gFlag : Fin (MC.r + 271) := ⟨MC.r + 229, by omega⟩
/-- Bank register `RelGLW.res`. -/
abbrev gRes : Fin (MC.r + 271) := ⟨MC.r + 230, by omega⟩
/-- The list of cosets (`CosetListAt`; preserved). -/
abbrev pcs : Fin (MC.r + 271) := ⟨MC.r + 243, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (MC.r + 271) := ⟨MC.r + 244, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (MC.r + 271) := ⟨MC.r + 245, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (MC.r + 271) := ⟨MC.r + 246, by omega⟩
/-- The result: the address of the optional merged coset (`OptCosetAt`). -/
abbrev res : Fin (MC.r + 271) := ⟨MC.r + 247, by omega⟩
/-- The number of cosets. -/
abbrev nc : Fin (MC.r + 271) := ⟨MC.r + 248, by omega⟩
/-- The first coset `C`. -/
abbrev cp : Fin (MC.r + 271) := ⟨MC.r + 249, by omega⟩
/-- Its rank. -/
abbrev cd : Fin (MC.r + 271) := ⟨MC.r + 250, by omega⟩
/-- Its reference basis. -/
abbrev csrc : Fin (MC.r + 271) := ⟨MC.r + 251, by omega⟩
/-- Its representative images. -/
abbrev crep : Fin (MC.r + 271) := ⟨MC.r + 252, by omega⟩
/-- Its generators. -/
abbrev cg : Fin (MC.r + 271) := ⟨MC.r + 253, by omega⟩
/-- The current list of candidates (`GLListAt`). -/
abbrev P : Fin (MC.r + 271) := ⟨MC.r + 254, by omega⟩
/-- Its length. -/
abbrev L : Fin (MC.r + 271) := ⟨MC.r + 255, by omega⟩
/-- Loop index over the cosets. -/
abbrev kk : Fin (MC.r + 271) := ⟨MC.r + 256, by omega⟩
/-- The current coset `D`. -/
abbrev dp : Fin (MC.r + 271) := ⟨MC.r + 257, by omega⟩
/-- Its rank. -/
abbrev ddv : Fin (MC.r + 271) := ⟨MC.r + 258, by omega⟩
/-- Its representative images. -/
abbrev drep : Fin (MC.r + 271) := ⟨MC.r + 259, by omega⟩
/-- Its generators. -/
abbrev dg : Fin (MC.r + 271) := ⟨MC.r + 260, by omega⟩
/-- Their number. -/
abbrev lg : Fin (MC.r + 271) := ⟨MC.r + 261, by omega⟩
/-- The new list of candidates. -/
abbrev newP : Fin (MC.r + 271) := ⟨MC.r + 262, by omega⟩
/-- Its length. -/
abbrev Lnew : Fin (MC.r + 271) := ⟨MC.r + 263, by omega⟩
/-- Scratch address. -/
abbrev a : Fin (MC.r + 271) := ⟨MC.r + 264, by omega⟩
/-- Constant one. -/
abbrev one : Fin (MC.r + 271) := ⟨MC.r + 265, by omega⟩
/-- Constant two. -/
abbrev two : Fin (MC.r + 271) := ⟨MC.r + 266, by omega⟩
/-- Constant three. -/
abbrev three : Fin (MC.r + 271) := ⟨MC.r + 267, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (MC.r + 271) := ⟨MC.r + 268, by omega⟩
/-- The record of the merged coset. -/
abbrev rec : Fin (MC.r + 271) := ⟨MC.r + 269, by omega⟩
/-- `pcs + 1`: the address of the first coset pointer. -/
abbrev pcs1 : Fin (MC.r + 271) := ⟨MC.r + 270, by omega⟩

/-- The bank of `MatPruneW`. -/
abbrev mbank (MC : MembershipCode O) : Fin (MC.r + 72) → Fin (MC.r + 271) := Fin.castLE (by omega)

/-- The bank of `RelGLW`. -/
abbrev gbank (MC : MembershipCode O) : Fin 171 → Fin (MC.r + 271) :=
  shiftBank MC.r 72 (by norm_num)

/-- The bank of `ArrayCopy` (inside that of `RelGLW`). -/
abbrev xbank (MC : MembershipCode O) : Fin 7 → Fin (MC.r + 271) := shiftBank MC.r 72 (by norm_num)

/-- Copy the candidates to the frontier and append the relative map (`gRes`) and the generators
of the current coset. -/
def appendStep (MC : MembershipCode O) : Code .standard (MC.r + 271) := ram[
  a ← dp + three; dg ← *a; lg ← *dg; newP ← frontier; Lnew ← L + one; Lnew ← Lnew + lg;
  *newP ← Lnew; xSrc ← P + one; xDst ← newP + one; xLen ← L;
  ⟪ArrayCopy.program.rename (xbank MC)⟫;
  a ← newP + one; a ← a + L; *a ← gRes; xSrc ← dg + one; xDst ← a + one; xLen ← lg;
  ⟪ArrayCopy.program.rename (xbank MC)⟫;
  P ← newP; L ← Lnew; frontier ← newP + one; frontier ← frontier + Lnew ]

/-- The relative map of the current coset (`RelGLW`), appended with its generators when it is
defined. -/
def relStep (MC : MembershipCode O) : Code .standard (MC.r + 271) := ram[
  a ← dp + two; drep ← *a; gPB ← crep; gPY ← drep; gBeta ← beta; gHalf ← half;
  gFrontier ← frontier; ⟪RelGLW.program.rename (gbank MC)⟫; frontier ← gFrontier;
  if gFlag = one then [ ⟪appendStep MC⟫ ] else [ frontier ← frontier ] ]

/-- One coset `D`: its relative map if it has the rank of `C`. -/
def body (MC : MembershipCode O) : Code .standard (MC.r + 271) := ram[
  dp ← pcs1 + kk; dp ← *dp; ddv ← *dp;
  if ddv = cd then [ ⟪relStep MC⟫ ] else [ dp ← dp ]; kk ← kk + one ]

/-- All cosets after the first. -/
def loop (MC : MembershipCode O) : Code .standard (MC.r + 271) := .loop (.lt kk nc) (body MC)

/-- A nonempty list `C :: Ds`: the candidates, pruned (`MatPruneW`), and the records of the merged
coset (sharing the basis and the representative images of `C`) and of `some` of it. -/
def mainC (MC : MembershipCode O) : Code .standard (MC.r + 271) := ram[
  cp ← *pcs1; cd ← *cp; a ← cp + one; csrc ← *a; a ← cp + two; crep ← *a; a ← cp + three;
  cg ← *a; L ← *cg; P ← frontier; *P ← L; xSrc ← cg + one; xDst ← P + one; xLen ← L;
  ⟪ArrayCopy.program.rename (xbank MC)⟫;
  frontier ← P + one; frontier ← frontier + L; kk ← #1; ⟪loop MC⟫;
  mPl ← P; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪(MatPruneW.program MC).rename (mbank MC)⟫;
  frontier ← mFrontier; rec ← frontier; *rec ← cd; a ← rec + one; *a ← csrc; a ← rec + two;
  *a ← crep; a ← rec + three; *a ← mRes; res ← rec + one; res ← res + three; *res ← one;
  a ← res + one; *a ← rec; frontier ← res + two ]

/-- The empty list gives the empty coset; otherwise `mainC`. -/
def program (MC : MembershipCode O) : Code .standard (MC.r + 271) := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0; nc ← *pcs; pcs1 ← pcs + one;
  if nc = zero then [ res ← frontier; *res ← zero; a ← res + one; *a ← zero; frontier ← res + two ]
  else [ ⟪mainC MC⟫ ] ]

/-- Registers outside the bank of `RelGLW` (offset `72`, `171` registers). -/
theorem gbank_ne (MC : MembershipCode O) {c : ℕ} (hc : MC.r + c < MC.r + 271) (hc' : 243 ≤ c)
    (j : Fin 171) : gbank MC j ≠ (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) :=
  shiftBank_ne_of_le _ _ _ j hc (Or.inr (by omega))

/-- Registers outside the bank of `ArrayCopy` (offset `72`, `7` registers). -/
theorem xbank_ne (MC : MembershipCode O) {c : ℕ} (hc : MC.r + c < MC.r + 271)
    (hc' : c < 72 ∨ 79 ≤ c) (j : Fin 7) : xbank MC j ≠ (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) :=
  shiftBank_ne_of_le _ _ _ j hc hc'

/-- Registers outside the bank of `MatPruneW` (the low `MC.r + 72` registers). -/
theorem mbank_ne (MC : MembershipCode O) {c : ℕ} (hc : MC.r + c < MC.r + 271) (hc' : 72 ≤ c)
    (j : Fin (MC.r + 72)) : mbank MC j ≠ (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) := by
  intro hij
  have := congrArg Fin.val hij
  simp only [Fin.val_castLE] at this
  have := j.2
  omega

/-- The instruction bound of `appendStep` for `l` candidates and `l'` generators. -/
def appendTime (l l' : ℕ) : ℕ := 7 * (l + l') + 30

/-- **Appending.** -/
theorem appendStep_exec {w : ℕ} (y : Data (MC.r + 271)) {d : ℕ} {l l' : List (GL (Fin d) ℤ)}
    {g : GL (Fin d) ℤ} {Dp DG Pv Av F : ℕ} (hdp : y.regs dp = Dp) (hDG : y.mem (Dp + 3) = DG)
    (hP : y.regs P = Pv) (hL : y.regs L = l.length) (hA : y.regs gRes = Av)
    (hF : y.regs frontier = F) (hone : y.regs one = 1) (hthree : y.regs three = 3)
    (hdpF : Dp + 3 < F) (hl : GLListAt w y.mem Pv l F) (hl' : GLListAt w y.mem DG l' F)
    (hgA : IntMatTableAt w y.mem Av g.1 F)
    (hfit : Fits w (F + 1 + (l.length + 1 + l'.length))) :
    ∃ z, ExecWithin w (appendStep MC) y z (appendTime l.length l'.length) ∧
      z.regs P = F ∧ z.regs L = (l ++ g :: l').length ∧
      GLListAt w z.mem F (l ++ g :: l') (z.regs frontier) ∧
      z.regs frontier = F + 1 + (l.length + 1 + l'.length) ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 246 → c ≠ 254 → c ≠ 255 → c ≠ 260 →
        c ≠ 261 → c ≠ 262 → c ≠ 263 → c ≠ 264 → z.regs ⟨MC.r + c, hc⟩ = y.regs ⟨MC.r + c, hc⟩ := by
  have hlb := hl.1
  have hl'b := hl'.1
  have hl'n : y.mem DG = l'.length := hl'.2.1
  have h1 : Fits w 1 := (fits_self w).of_le (by
    by_contra h0
    have : w = 0 := by omega
    subst this
    have := hfit
    unfold Fits at this
    simp at this)
  have hfF1 : Fits w (F + 1 + l.length) := hfit.of_le (by omega)
  have hfF2 : Fits w (F + 1 + l.length + 1 + l'.length) := hfit.of_le (by omega)
  have hfD : Fits w (Dp + 3) := hfit.of_le (by omega)
  have hfG : Fits w (DG + 1 + l'.length) := hfit.of_le (by omega)
  have hfP : Fits w (Pv + 1 + l.length) := hfit.of_le (by omega)
  have hfL : Fits w (l.length + 1 + l'.length) := hfit.of_le (by omega)
  unfold appendStep
  wram_exec [hdp, hthree, hDG, hl'n, hF, hL, hone, hP]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs xSrc = Pv + 1 := by subst hy₁; wram_simp
  have e₂ : y₁.regs xDst = F + 1 := by subst hy₁; wram_simp
  have e₃ : y₁.regs xLen = l.length := by subst hy₁; wram_simp
  wram_call (arrayCopy_exec_vals (y₁.comap (xbank MC)) h1 e₁ e₂ e₃ hfP (hfit.of_le (by omega))
      (by omega))
    renamed (shiftBank_injective _ _ _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ c (hc : MC.r + c < MC.r + 271), (c < 72 ∨ 79 ≤ c) →
      y₂.regs ⟨MC.r + c, hc⟩ = y₁.regs ⟨MC.r + c, hc⟩ :=
    fun c hc hc' => hout₂ _ fun j => xbank_ne MC hc hc' j
  have y₂newP : y₂.regs newP = F := by rw [k₂ 262 _ (by omega)]; subst hy₁; wram_simp [hF]
  have y₂L : y₂.regs L = l.length := by rw [k₂ 255 _ (by omega)]; subst hy₁; wram_simp [hL]
  have y₂one : y₂.regs one = 1 := by rw [k₂ 265 _ (by omega)]; subst hy₁; wram_simp [hone]
  have y₂gRes : y₂.regs gRes = Av := by rw [k₂ 230 _ (by omega)]; subst hy₁; wram_simp [hA]
  have y₂dg : y₂.regs dg = DG := by rw [k₂ 260 _ (by omega)]; subst hy₁; wram_simp [hDG]
  have y₂lg : y₂.regs lg = l'.length := by rw [k₂ 261 _ (by omega)]; subst hy₁; wram_simp [hl'n]
  have y₂Lnew : y₂.regs Lnew = l.length + 1 + l'.length := by
    rw [k₂ 263 _ (by omega)]; subst hy₁; wram_simp
  have hy₁m : y₁.mem = Function.update y.mem F (l.length + 1 + l'.length) := by
    subst hy₁; wram_simp
  wram_exec [y₂newP, y₂L, y₂one, y₂gRes, y₂dg, y₂lg]
  refine WP.name fun y₃ hy₃ => ?_
  have e₄ : y₃.regs xSrc = DG + 1 := by subst hy₃; wram_simp
  have e₅ : y₃.regs xDst = F + 1 + l.length + 1 := by subst hy₃; wram_simp
  have e₆ : y₃.regs xLen = l'.length := by subst hy₃; wram_simp
  wram_call (arrayCopy_exec_vals (y₃.comap (xbank MC)) h1 e₄ e₅ e₆ hfG hfF2 (by omega))
    renamed (shiftBank_injective _ _ _) with y₄ ⟨hm₄, hout₄⟩
  have k₄ : ∀ c (hc : MC.r + c < MC.r + 271), (c < 72 ∨ 79 ≤ c) →
      y₄.regs ⟨MC.r + c, hc⟩ = y₃.regs ⟨MC.r + c, hc⟩ :=
    fun c hc hc' => hout₄ _ fun j => xbank_ne MC hc hc' j
  have y₄newP : y₄.regs newP = F := by rw [k₄ 262 _ (by omega)]; subst hy₃; wram_simp [y₂newP]
  have y₄Lnew : y₄.regs Lnew = l.length + 1 + l'.length := by
    rw [k₄ 263 _ (by omega)]; subst hy₃; wram_simp [y₂Lnew]
  have y₄one : y₄.regs one = 1 := by rw [k₄ 265 _ (by omega)]; subst hy₃; wram_simp [y₂one]
  have hy₃m : y₃.mem = Function.update y₂.mem (F + 1 + l.length) Av := by
    subst hy₃; wram_simp
  wram_exec [y₄newP, y₄Lnew, y₄one]
  -- the memory after both copies
  have hm₂' : y₂.mem = ArrayCopy.copyPrefix y₁.mem (Pv + 1) (F + 1) l.length := by
    rw [hm₂]
  have hm₄' : y₄.mem = ArrayCopy.copyPrefix y₃.mem (DG + 1) (F + 1 + l.length + 1) l'.length := by
    rw [hm₄]
  have mem_lt : ∀ c < F, y₄.mem c = y.mem c := by
    intro c hc
    rw [hm₄', ArrayCopy.copyPrefix_outside (by omega), hy₃m, Function.update_of_ne (by omega),
      hm₂', ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega)]
  have hreg : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 246 → c ≠ 254 → c ≠ 255 →
      c ≠ 260 → c ≠ 261 → c ≠ 262 → c ≠ 263 → c ≠ 264 →
      y₄.regs ⟨MC.r + c, hc⟩ = y.regs ⟨MC.r + c, hc⟩ := by
    intro c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have n₁ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ a := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ dg := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ lg := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ newP := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ Lnew := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ xSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ xDst := Fin.ne_of_val_ne (by simp; omega)
    have n₈ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ xLen := Fin.ne_of_val_ne (by simp; omega)
    rw [k₄ c hc (Or.inr (by omega))]
    subst hy₃
    wram_simp
    rw [k₂ c hc (Or.inr (by omega))]
    subst hy₁
    wram_simp
  refine ⟨by unfold appendTime; omega, by wram_simp [y₄newP], ?_, ?_, by wram_simp,
    fun c hc => ?_, fun c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_⟩
  · wram_simp [y₄Lnew]
    simp
    omega
  · wram_simp
    refine glListAt_append_cosets hl hl' hgA (by omega) (by omega) mem_lt ?_ ?_ ?_ ?_
    · rw [hm₄', ArrayCopy.copyPrefix_outside (by omega), hy₃m, Function.update_of_ne (by omega),
        hm₂', ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_self]
    · intro k hk
      rw [hm₄', ArrayCopy.copyPrefix_outside (by omega), hy₃m, Function.update_of_ne (by omega),
        hm₂', ArrayCopy.copyPrefix_read hk, hy₁m, Function.update_of_ne (by omega)]
    · rw [hm₄', ArrayCopy.copyPrefix_outside (by omega), hy₃m, Function.update_self]
    · intro j hj
      rw [hm₄', ArrayCopy.copyPrefix_read hj, hy₃m, Function.update_of_ne (by omega), hm₂',
        ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega)]
  · wram_simp
    exact mem_lt c hc
  · wram_simp
    exact hreg c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

/-- The candidates contributed by a coset `D` of the rank of `C` (`h`). -/
abbrev contrib {n n' : ℕ} (C D : CosetF n n') (h : D.d = C.d) : List (GL (Fin C.d) ℤ) :=
  C.relGens (fun i => D.rep (Fin.cast h.symm i), h ▸ D.gens)

/-- **One coset of the rank of `C`.** -/
theorem relStep_exec {w : ℕ} (hw : 2 ≤ w) (y : Data (MC.r + 271)) {n n' : ℕ} {C D : CosetF n n'}
    (h : D.d = C.d) {l : List (GL (Fin C.d) ℤ)} {Dp CR Pv F b : ℕ}
    (hdp : y.regs dp = Dp) (hcrep : y.regs crep = CR) (hP : y.regs P = Pv)
    (hL : y.regs L = l.length) (hF : y.regs frontier = F) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hone : y.regs one = 1) (htwo : y.regs two = 2)
    (hthree : y.regs three = 3) (hD : CosetAt w y.mem Dp D F) (hCR : VecListAt w y.mem CR C.rep F)
    (hl : GLListAt w y.mem Pv l F)
    (hCb : ∀ i k, (C.rep i k).num.natAbs ≤ 2 ^ b ∧ (C.rep i k).den ≤ 2 ^ b)
    (hDb : ∀ i k, (D.rep i k).num.natAbs ≤ 2 ^ b ∧ (D.rep i k).den ≤ 2 ^ b)
    (hfit : Fits w (F + RelGLW.alloc n' C.d b + 1 + (l.length + 1 + D.gens.length))) :
    ∃ z, ExecWithin w (relStep MC) y z
        (RelGLW.time n' C.d b + appendTime l.length D.gens.length + 12) ∧
      z.regs L = (l ++ contrib C D h).length ∧
      GLListAt w z.mem (z.regs P) (l ++ contrib C D h) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + RelGLW.alloc n' C.d b + 1 + (l.length + 1 + D.gens.length) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 246 → c ≠ 254 → c ≠ 255 → c ≠ 259 →
        c ≠ 260 → c ≠ 261 → c ≠ 262 → c ≠ 263 → c ≠ 264 →
          z.regs ⟨MC.r + c, hc⟩ = y.regs ⟨MC.r + c, hc⟩ := by
  obtain ⟨hDp, hDd, hDsrc, hDrep, hDgens⟩ := hD
  obtain ⟨DR, hDR⟩ : ∃ v, y.mem (Dp + 2) = v := ⟨_, rfl⟩
  rw [hDR] at hDrep
  have hfD : Fits w (Dp + 2) := hfit.of_le (by omega)
  have hY : VecListAt w y.mem DR (fun i => D.rep (Fin.cast h.symm i)) F := hDrep.cast_cosets h
  unfold relStep
  wram_exec [hdp, htwo, hDR, hcrep, hbeta, hhalf, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hDb' : ∀ (j : Fin C.d) k, ((fun i => D.rep (Fin.cast h.symm i)) j k).num.natAbs ≤ 2 ^ b ∧
      ((fun i => D.rep (Fin.cast h.symm i)) j k).den ≤ 2 ^ b := fun j k => hDb _ k
  wram_call (RelGLW.exec hw (y₁.comap (gbank MC)) (B := C.rep)
      (Y := fun i => D.rep (Fin.cast h.symm i)) (f := F) (b := b)
      (by show y₁.regs gBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs gHalf = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs gFrontier = F; subst hy₁; wram_simp [hF])
      (by show VecListAt w y₁.mem (y₁.regs gPB) _ F; rw [em₁]; subst hy₁; wram_simp [hcrep]
          exact hCR)
      (by show VecListAt w y₁.mem (y₁.regs gPY) _ F; rw [em₁]; subst hy₁; wram_simp [hDR]
          exact hY)
      hCb hDb' (hfit.of_le (by omega)))
    renamed (shiftBank_injective _ _ _) with y₂ ⟨⟨hfl₂, hres₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  have k₂ : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c →
      y₂.regs ⟨MC.r + c, hc⟩ = y₁.regs ⟨MC.r + c, hc⟩ :=
    fun c hc hc' => hout₂ _ fun j => gbank_ne MC hc hc' j
  have g₁ : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 259 → c ≠ 264 →
      y₁.regs ⟨MC.r + c, hc⟩ = y.regs ⟨MC.r + c, hc⟩ := by
    intro c hc h₀ h₁ h₂
    have n₁ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ gPB := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ gPY := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ gBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ gHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₅ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ gFrontier := Fin.ne_of_val_ne (by simp; omega)
    have n₆ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ a := Fin.ne_of_val_ne (by simp; omega)
    have n₇ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ drep := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs gFrontier = v := ⟨_, rfl⟩
  have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ F + RelGLW.alloc n' C.d b := by rw [← hF₁]; exact hhi₂
  have hfl₂' : y₂.regs gFlag =
      (if (relGL C.rep (fun i => D.rep (Fin.cast h.symm i))).isSome then 1 else 0) := hfl₂
  have hres₂' : ∀ g, relGL C.rep (fun i => D.rep (Fin.cast h.symm i)) = some g →
      IntMatTableAt w y₂.mem (y₂.regs gRes) g.1 F₁ := by rw [← hF₁]; exact hres₂
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have y₂one : y₂.regs one = 1 := by rw [k₂ 265 _ (by omega), g₁ 265 _ (by omega) (by omega)
    (by omega), hone]
  have hlen : (h ▸ D.gens).length = D.gens.length := length_cast_cosets h D.gens
  cases hg : relGL C.rep (fun i => D.rep (Fin.cast h.symm i)) with
  | none =>
    rw [hg] at hfl₂'
    have hfl0 : y₂.regs gFlag = 0 := hfl₂'
    wram_exec [hF₁, hfl0, y₂one]
    have hc0 : contrib C D h = [] := relGens_eq_nil_cosets hg
    refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
      fun c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_⟩
    · rw [hc0, List.append_nil]
      wram_simp
      rw [k₂ 255 _ (by omega), g₁ 255 _ (by omega) (by omega) (by omega), hL]
    · rw [hc0, List.append_nil]
      wram_simp
      rw [k₂ 254 _ (by omega), g₁ 254 _ (by omega) (by omega) (by omega), hP]
      exact (hl.mono_mem m₂).mono (by omega)
    · wram_simp
      exact m₂ c hc
    · wram_simp
      rw [k₂ c hc h₀, g₁ c hc h₀ h₄ h₉]
  | some g =>
    rw [hg] at hfl₂'
    have hfl1 : y₂.regs gFlag = 1 := hfl₂'
    have hgA := hres₂' g hg
    have hc1 : contrib C D h = g :: (h ▸ D.gens) := relGens_eq_cons_cosets hg
    wram_exec [hF₁, hfl1, y₂one]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have hDG : y₃.mem (Dp + 3) = y.mem (Dp + 3) := by rw [em₃, m₂ _ (by omega)]
    obtain ⟨z, hz, hzP, hzL, hzl, hzfr, hzm, hzr⟩ := appendStep_exec (MC := MC) y₃ (l := l)
      (l' := h ▸ D.gens) (g := g) (Dp := Dp) (DG := y.mem (Dp + 3)) (Pv := Pv)
      (Av := y₂.regs gRes) (F := F₁)
      (by subst hy₃; wram_simp; rw [k₂ 257 _ (by omega), g₁ 257 _ (by omega) (by omega)
        (by omega), hdp])
      hDG
      (by subst hy₃; wram_simp; rw [k₂ 254 _ (by omega), g₁ 254 _ (by omega) (by omega)
        (by omega), hP])
      (by subst hy₃; wram_simp; rw [k₂ 255 _ (by omega), g₁ 255 _ (by omega) (by omega)
        (by omega), hL])
      (by subst hy₃; wram_simp)
      (by subst hy₃; wram_simp [hF₁])
      (by subst hy₃; wram_simp [y₂one])
      (by subst hy₃; wram_simp; rw [k₂ 267 _ (by omega), g₁ 267 _ (by omega) (by omega)
        (by omega), hthree])
      (by omega)
      (by rw [em₃]; exact (hl.mono_mem m₂).mono (by omega))
      (by rw [em₃]; exact ((hDgens.cast h).mono_mem m₂).mono (by omega))
      (by rw [em₃]; exact hgA)
      (hfit.of_le (by rw [hlen]; omega))
    refine WP.of_execWithin hz ?_
    refine ⟨by rw [hlen]; omega, ?_, ?_, by omega, by rw [hzfr, hlen]; omega, fun c hc => ?_,
      fun c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_⟩
    · rw [hc1]; exact hzL
    · rw [hc1, hzP]; exact hzl
    · rw [hzm c (by omega), em₃, m₂ c hc]
    · rw [hzr c hc h₀ h₁ h₂ h₃ h₅ h₆ h₇ h₈ h₉]
      subst hy₃
      wram_simp
      rw [k₂ c hc h₀, g₁ c hc h₀ h₄ h₉]

/-- One more coset of the rank of `C`. -/
theorem mergeCands_succ_eq {n n' : ℕ} (C : CosetF n n') (Ds : List (CosetF n n')) {k : ℕ}
    (hk : k < Ds.length) (h : Ds[k].d = C.d) :
    mergeCands C Ds (k + 1) = mergeCands C Ds k ++ contrib C Ds[k] h := by
  rw [mergeCands_succ C Ds hk, dataOver_eq_some_cosets h]
  simp

/-- One more coset of another rank. -/
theorem mergeCands_succ_ne {n n' : ℕ} (C : CosetF n n') (Ds : List (CosetF n n')) {k : ℕ}
    (hk : k < Ds.length) (h : Ds[k].d ≠ C.d) : mergeCands C Ds (k + 1) = mergeCands C Ds k := by
  rw [mergeCands_succ C Ds hk, dataOver_eq_none_cosets h]
  simp

/-- A copied list of matrices. -/
theorem glListAt_copy_cosets {w : ℕ} {mem mem' : ℕ → ℕ} {d P Q F F' : ℕ}
    {l : List (GL (Fin d) ℤ)} (hl : GLListAt w mem P l F) (hQF : Q + 1 + l.length ≤ F')
    (hFF : F ≤ F') (hm : ∀ c < F, mem' c = mem c) (h0 : mem' Q = l.length)
    (h1 : ∀ k < l.length, mem' (Q + 1 + k) = mem (P + 1 + k)) : GLListAt w mem' Q l F' := by
  refine ⟨hQF, h0, fun k hk => ?_⟩
  rw [h1 k hk]
  exact ((hl.2.2 k hk).mono_mem hm).mono hFF

/-- The digit bound survives the transport along an equality of dimensions. -/
theorem digitLen_cast_cosets {w L₀ e e' : ℕ} (h : e = e') {l : List (GL (Fin e) ℤ)}
    (hl : ∀ g ∈ l, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀) :
    ∀ g ∈ h ▸ l, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀ := by
  subst h
  exact hl

/-- **The digits of the candidates**: those of the generators, or of the relative maps (bounded by
`relK`, `natAbs_relGL_le`). -/
theorem digitLen_mergeCands_le {w : ℕ} (hw : 2 ≤ w) {n n' : ℕ} {C : CosetF n n'}
    {Ds : List (CosetF n n')} {b L₀ : ℕ}
    (hCb : ∀ i k, (C.rep i k).num.natAbs ≤ 2 ^ b ∧ (C.rep i k).den ≤ 2 ^ b)
    (hDb : ∀ D ∈ Ds, ∀ i k, (D.rep i k).num.natAbs ≤ 2 ^ b ∧ (D.rep i k).den ≤ 2 ^ b)
    (hCL : ∀ g ∈ C.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀)
    (hDL : ∀ D ∈ Ds, ∀ g ∈ D.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀) (k : ℕ) :
    ∀ g ∈ mergeCands C Ds k, ∀ i j, digitLen w (g.1 i j).natAbs ≤ max L₀ (relK n' C.d b) := by
  intro g hg i j
  rcases List.mem_append.1 hg with hg | hg
  · exact (hCL g hg i j).trans (le_max_left _ _)
  · obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.1 hg
    obtain ⟨D, hD, hDp⟩ := List.mem_filterMap.1 hp
    have hDs : D ∈ Ds := List.mem_of_mem_take hD
    by_cases h : D.d = C.d
    · rw [dataOver_eq_some_cosets h] at hDp
      cases hDp
      unfold CosetF.relGens at hgp
      split at hgp
      · rename_i m hm
        rcases List.mem_cons.1 hgp with rfl | hgp
        · have hbd := natAbs_relGL_le hCb (fun j k => hDb D hDs _ k) hm i j
          have e1 := digitLen_le_log hw (g.1 i j).natAbs
          have e2 := Nat.log_mono_right (b := 2) hbd
          refine le_trans ?_ (le_max_right _ _)
          unfold relK
          omega
        · exact (digitLen_cast_cosets h (hDL D hDs) g hgp i j).trans (le_max_left _ _)
      · simp at hgp
    · rw [dataOver_eq_none_cosets h] at hDp
      cases hDp

/-- The instruction bound of one coset, for at most `G` generators in all and `N` cosets. -/
def bodyTime (m d b G N : ℕ) : ℕ := RelGLW.time m d b + appendTime (G + N) G + 20

/-- The cells allocated by one coset. -/
def stepAlloc (m d b G N : ℕ) : ℕ := RelGLW.alloc m d b + 2 + (G + N) + G

/-- The invariant of the loop over the cosets after the first, at the index `k ≥ 1`. -/
def Inv (MC : MembershipCode O) (w : ℕ) (x : Data (MC.r + 271)) {n n' : ℕ} (C : CosetF n n')
    (Ds : List (CosetF n n')) (f Cp F₀ A : ℕ) (k : ℕ) (y : Data (MC.r + 271)) : Prop :=
  y.regs pcs = x.regs pcs ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs pcs1 = x.regs pcs + 1 ∧ y.regs nc = Ds.length + 1 ∧ y.regs cd = C.d ∧
    y.regs cp = Cp ∧ y.regs csrc = x.mem (Cp + 1) ∧ y.regs crep = x.mem (Cp + 2) ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧ 1 ≤ k ∧
    y.regs L = (mergeCands C Ds (k - 1)).length ∧
    GLListAt w y.mem (y.regs P) (mergeCands C Ds (k - 1)) (y.regs frontier) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + (k - 1) * A ∧ (∀ c < f, y.mem c = x.mem c)

/-- A prefix sum is at most the sum. -/
theorem sum_take_le_cosets {α : Type*} (l : List α) (g : α → ℕ) (k : ℕ) :
    ((l.take k).map g).sum ≤ (l.map g).sum := by
  conv_rhs => rw [← List.take_append_drop k l, List.map_append, List.sum_append]
  omega

/-- An entry is at most the sum. -/
theorem le_sum_map_cosets {α : Type*} {l : List α} (g : α → ℕ) {a : α} (ha : a ∈ l) :
    g a ≤ (l.map g).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem ha)

/-- **One coset.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data (MC.r + 271)} {n n' : ℕ} {C : CosetF n n'}
    {Ds : List (CosetF n n')} {f Cp F₀ b G N : ℕ}
    (hCs : CosetListAt w x.mem (x.regs pcs) (C :: Ds) f) (hCp : x.mem (x.regs pcs + 1) = Cp)
    (hb : ∀ D ∈ C :: Ds, ∀ i k, (D.rep i k).num.natAbs ≤ 2 ^ b ∧ (D.rep i k).den ≤ 2 ^ b)
    (hG : C.gens.length + (Ds.map fun D => D.gens.length).sum ≤ G) (hN : Ds.length + 1 ≤ N)
    (hF₀ : f ≤ F₀) (hfit : Fits w (F₀ + Ds.length * stepAlloc n' C.d b G N))
    (y : Data (MC.r + 271)) (hy : Inv MC w x C Ds f Cp F₀ (stepAlloc n' C.d b G N) (y.regs kk) y)
    (hlt : y.regs kk < Ds.length + 1) :
    ∃ z, ExecWithin w (body MC) y z (bodyTime n' C.d b G N) ∧
      Inv MC w x C Ds f Cp F₀ (stepAlloc n' C.d b G N) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ v, y.regs kk = v := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpcs, hbeta, hhalf, hpcs1, hnc, hcd, hcp, hcsrc, hcrep, hone, htwo, hthree, hzero, hk1,
    hL, hl, hlo, hhi, hmem⟩ := hy
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hL hl hhi
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  obtain ⟨Pv, hPv⟩ : ∃ v, y.regs P = v := ⟨_, rfl⟩
  rw [hF] at hl hlo hhi
  rw [hPv] at hl
  have hj : j < Ds.length := by omega
  have hsa : stepAlloc n' C.d b G N = RelGLW.alloc n' C.d b + 2 + (G + N) + G := rfl
  have hkA : j * stepAlloc n' C.d b G N + stepAlloc n' C.d b G N ≤
      Ds.length * stepAlloc n' C.d b G N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  -- the current coset
  obtain ⟨hCsb, hCsn, hCsc⟩ := hCs
  have hDcell := hCsc (j + 1) (by simp; omega)
  simp only [List.getElem_cons_succ] at hDcell
  obtain ⟨Dp, hDp⟩ : ∃ v, x.mem (x.regs pcs + 1 + (j + 1)) = v := ⟨_, rfl⟩
  rw [hDp] at hDcell
  have hDb := hDcell.1
  have hDd : x.mem Dp = Ds[j].d := hDcell.2.1
  simp only [List.length_cons] at hCsb
  have hfk : Fits w (x.regs pcs + 1 + (j + 1)) := hfit.of_le (by omega)
  have r₁ : y.mem (x.regs pcs + 1 + (j + 1)) = Dp := by rw [hmem _ (by omega), hDp]
  have r₂ : y.mem Dp = Ds[j].d := by rw [hmem _ (by omega), hDd]
  have hfk1 : Fits w (j + 1 + 1) := hfit.of_le (by omega)
  -- the length bounds
  have hlen := length_mergeCands_le C Ds j
  have hsum := sum_take_le_cosets Ds (fun D => D.gens.length) j
  have hDg : Ds[j].gens.length ≤ (Ds.map fun D => D.gens.length).sum :=
    le_sum_map_cosets (fun D => D.gens.length) (List.getElem_mem hj)
  unfold body
  wram_exec [hpcs1, hk, r₁, r₂, hcd]
  · -- the same rank: the relative map
    have h : Ds[j].d = C.d := hc
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have hCcell := hCsc 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hCcell
    rw [hCp] at hCcell
    obtain ⟨-, -, -, hCrep, -⟩ := hCcell
    have hbC := hb C List.mem_cons_self
    have hbD := hb Ds[j] (List.mem_cons_of_mem _ (List.getElem_mem hj))
    obtain ⟨z, hz, hzL, hzl, hzlo, hzhi, hzm, hzr⟩ := relStep_exec (MC := MC) hw y₁ h
      (l := mergeCands C Ds j) (Dp := Dp) (CR := x.mem (Cp + 2)) (Pv := Pv) (F := F) (b := b)
      (by subst hy₁; wram_simp [r₁])
      (by subst hy₁; wram_simp [hcrep])
      (by subst hy₁; wram_simp [hPv])
      (by subst hy₁; wram_simp [hL])
      (by subst hy₁; wram_simp [hF])
      (by subst hy₁; wram_simp [hbeta])
      (by subst hy₁; wram_simp [hhalf])
      (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [htwo])
      (by subst hy₁; wram_simp [hthree])
      (by rw [em₁]; exact (hDcell.mono_mem hmem).mono (by omega))
      (by rw [em₁]; exact (hCrep.mono_mem hmem).mono_cosets (by omega))
      (by rw [em₁]; exact hl)
      hbC hbD (hfit.of_le (by omega))
    refine WP.of_execWithin hz ?_
    have hzk : z.regs kk = j + 1 := by
      rw [hzr 256 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      subst hy₁; wram_simp [hk]
    have hzone : z.regs one = 1 := by
      rw [hzr 265 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
      subst hy₁; wram_simp [hone]
    wram_exec [hzk, hzone]
    have hreg : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 246 → c ≠ 254 → c ≠ 255 →
        c ≠ 256 → c ≠ 257 → c ≠ 258 → c ≠ 259 → c ≠ 260 → c ≠ 261 → c ≠ 262 → c ≠ 263 →
        c ≠ 264 → ((z.set kk (j + 1 + 1)).regs ⟨MC.r + c, hc⟩) = y.regs ⟨MC.r + c, hc⟩ := by
      intro c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
      have n₁ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ kk := Fin.ne_of_val_ne (by simp; omega)
      wram_simp
      rw [hzr c hc h₀ h₁ h₂ h₃ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂]
      have n₂ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ dp := Fin.ne_of_val_ne (by simp; omega)
      have n₃ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ ddv := Fin.ne_of_val_ne (by simp; omega)
      subst hy₁
      wram_simp
    have hmc := mergeCands_succ_eq C Ds hj h
    have hA1 : (j + 1) * stepAlloc n' C.d b G N =
        j * stepAlloc n' C.d b G N + stepAlloc n' C.d b G N := by ring
    refine ⟨by unfold bodyTime appendTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, by omega, ?_, ?_, ?_, ?_, fun c hc => ?_⟩, by wram_simp⟩
    · exact (hreg 243 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hpcs
    · exact (hreg 244 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hbeta
    · exact (hreg 245 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hhalf
    · exact (hreg 270 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hpcs1
    · exact (hreg 248 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hnc
    · exact (hreg 250 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hcd
    · exact (hreg 249 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hcp
    · exact (hreg 251 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hcsrc
    · exact (hreg 252 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hcrep
    · exact (hreg 265 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hone
    · exact (hreg 266 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans htwo
    · exact (hreg 267 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hthree
    · exact (hreg 268 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hzero
    · wram_simp
      rw [hmc]
      exact hzL
    · wram_simp
      rw [hmc]
      exact hzl
    · wram_simp; omega
    · wram_simp
      omega
    · wram_simp
      rw [hzm c (by omega), em₁]
      exact hmem c hc
  · -- another rank: nothing
    have h : Ds[j].d ≠ C.d := hc
    have hmc := mergeCands_succ_ne C Ds hj h
    have hA1 : j * stepAlloc n' C.d b G N ≤ (j + 1) * stepAlloc n' C.d b G N :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨by unfold bodyTime appendTime; omega, ⟨by wram_simp [hpcs], by wram_simp [hbeta],
      by wram_simp [hhalf], by wram_simp [hpcs1], by wram_simp [hnc], by wram_simp [hcd],
      by wram_simp [hcp], by wram_simp [hcsrc], by wram_simp [hcrep], by wram_simp [hone],
      by wram_simp [htwo], by wram_simp [hthree], by wram_simp [hzero], by omega, ?_, ?_, ?_, ?_,
      fun c hc => ?_⟩, by wram_simp [hone]⟩
    · wram_simp
      rw [hmc]
      exact hL
    · wram_simp
      rw [hmc, hPv, hF]
      exact hl
    · wram_simp [hF]; exact hlo
    · wram_simp [hF]
      omega
    · wram_simp
      exact hmem c hc

/-- `MatPruneW.time` is monotone in the number of matrices. -/
theorem matPruneW_time_mono (MC : MembershipCode O) {m m' d L : ℕ} (h : m ≤ m') :
    MatPruneW.time MC m d L ≤ MatPruneW.time MC m' d L := by
  unfold MatPruneW.time PermOf3ListW.time PruneW.time PruneW.bodyTime
  have h1 := membership_citedPolyBound_le MC.c (s := 3 ^ d + m) (s' := 3 ^ d + m') (by omega)
  have h2 : m * (PermOf3W.time d L + 11) ≤ m' * (PermOf3W.time d L + 11) :=
    Nat.mul_le_mul_right _ h
  have h3 : m * (citedPolyBound MC.c (3 ^ d + m) + 18 + 2) ≤
      m' * (citedPolyBound MC.c (3 ^ d + m') + 18 + 2) := Nat.mul_le_mul h (by omega)
  omega

/-- `MatPruneW.alloc` is monotone in the number of matrices. -/
theorem matPruneW_alloc_mono (MC : MembershipCode O) {m m' d : ℕ} (h : m ≤ m') :
    MatPruneW.alloc MC m d ≤ MatPruneW.alloc MC m' d := by
  unfold MatPruneW.alloc PermOf3ListW.alloc PruneW.alloc
  have h1 := membership_citedPolyBound_le MC.c (s := 3 ^ d + m) (s' := 3 ^ d + m') (by omega)
  have h2 : m * PermOf3W.alloc d ≤ m' * PermOf3W.alloc d := Nat.mul_le_mul_right _ h
  omega

/-- The instruction bound of `mainC`. -/
def mainTime (MC : MembershipCode O) (m d b G N L : ℕ) : ℕ :=
  N * (bodyTime m d b G N + 2) + 7 * G + MatPruneW.time MC (G + N) d (max L (relK m d b)) + 50

/-- The cells allocated. -/
def alloc (MC : MembershipCode O) (m d b G N : ℕ) : ℕ :=
  1 + G + N * stepAlloc m d b G N + MatPruneW.alloc MC (G + N) d + 6

/-- **A nonempty list of cosets.** -/
theorem mainC_exec (MC : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 271)) {n n' : ℕ}
    {C : CosetF n n'} {Ds : List (CosetF n n')} {f b G N L₀ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hCs : CosetListAt w x.mem (x.regs pcs) (C :: Ds) f) (hpcs1 : x.regs pcs1 = x.regs pcs + 1)
    (hnc : x.regs nc = Ds.length + 1) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hthree : x.regs three = 3) (hzero : x.regs zero = 0)
    (hG : C.gens.length + (Ds.map fun D => D.gens.length).sum ≤ G) (hN : Ds.length + 1 ≤ N)
    (hb : ∀ D ∈ C :: Ds, ∀ i k, (D.rep i k).num.natAbs ≤ 2 ^ b ∧ (D.rep i k).den ≤ 2 ^ b)
    (hL : ∀ D ∈ C :: Ds, ∀ g ∈ D.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀)
    (hfit : Fits w (f + alloc MC n' C.d b G N)) :
    ∃ y, ExecWithin w (mainC MC) x y (mainTime MC n' C.d b G N L₀) ∧
      OptCosetAt w y.mem (y.regs res) (CosetF.merge O (C :: Ds)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc MC n' C.d b G N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pcs = x.regs pcs ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hal : alloc MC n' C.d b G N =
      1 + G + N * stepAlloc n' C.d b G N + MatPruneW.alloc MC (G + N) C.d + 6 := rfl
  have hsaN : Ds.length * stepAlloc n' C.d b G N ≤ N * stepAlloc n' C.d b G N :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hCsb, hCsn, hCsc⟩ := hCs
  simp only [List.length_cons] at hCsb hCsn
  have hCcell := hCsc 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at hCcell
  obtain ⟨Cp, hCp⟩ : ∃ v, x.mem (x.regs pcs + 1) = v := ⟨_, rfl⟩
  rw [hCp] at hCcell
  obtain ⟨hCpb, hCd, hCsrc, hCrep, hCgens⟩ := hCcell
  obtain ⟨CG, hCG⟩ : ∃ v, x.mem (Cp + 3) = v := ⟨_, rfl⟩
  rw [hCG] at hCgens
  have hCGb := hCgens.1
  have hCGn : x.mem CG = C.gens.length := hCgens.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1 + C.gens.length) := hfit.of_le (by rw [hal]; omega)
  have hfCp : Fits w (Cp + 3) := hfit.of_le (by omega)
  have hfCG : Fits w (CG + 1 + C.gens.length) := hfit.of_le (by omega)
  unfold mainC
  wram_exec [hpcs1, hCp, hCd, hone, htwo, hthree, hCG, hCGn, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs xSrc = CG + 1 := by subst hy₁; wram_simp
  have e₂ : y₁.regs xDst = f + 1 := by subst hy₁; wram_simp
  have e₃ : y₁.regs xLen = C.gens.length := by subst hy₁; wram_simp
  wram_call (arrayCopy_exec_vals (y₁.comap (xbank MC)) h1 e₁ e₂ e₃ hfCG hf1 (by omega))
    renamed (shiftBank_injective _ _ _) with y₂ ⟨hm₂, hout₂⟩
  have k₂ : ∀ c (hc : MC.r + c < MC.r + 271), (c < 72 ∨ 79 ≤ c) →
      y₂.regs ⟨MC.r + c, hc⟩ = y₁.regs ⟨MC.r + c, hc⟩ :=
    fun c hc hc' => hout₂ _ fun j => xbank_ne MC hc hc' j
  have hy₁m : y₁.mem = Function.update x.mem f C.gens.length := by subst hy₁; wram_simp
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_of_ne (by omega)]
  have y₂P : y₂.regs P = f := by rw [k₂ 254 _ (by omega)]; subst hy₁; wram_simp [hf]
  have y₂L : y₂.regs L = C.gens.length := by rw [k₂ 255 _ (by omega)]; subst hy₁; wram_simp
  have y₂one : y₂.regs one = 1 := by rw [k₂ 265 _ (by omega)]; subst hy₁; wram_simp [hone]
  wram_exec [y₂P, y₂L, y₂one]
  refine WP.name fun y₃ hy₃ => ?_
  have hk₃ : y₃.regs kk = 1 := by subst hy₃; wram_simp
  have g₃ : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 246 → c ≠ 256 →
      y₃.regs ⟨MC.r + c, hc⟩ = y₂.regs ⟨MC.r + c, hc⟩ := by
    intro c hc h₀ h₁ h₂
    subst hy₃
    wram_simp
  have g₁ : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 249 → c ≠ 250 → c ≠ 251 →
      c ≠ 252 → c ≠ 253 → c ≠ 254 → c ≠ 255 → c ≠ 264 →
      y₁.regs ⟨MC.r + c, hc⟩ = x.regs ⟨MC.r + c, hc⟩ := by
    intro c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    have n₁ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ xSrc := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ xDst := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ xLen := Fin.ne_of_val_ne (by simp; omega)
    subst hy₁
    wram_simp
  have keep : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c → c ≠ 246 → c ≠ 249 → c ≠ 250 →
      c ≠ 251 → c ≠ 252 → c ≠ 253 → c ≠ 254 → c ≠ 255 → c ≠ 256 → c ≠ 264 →
      y₃.regs ⟨MC.r + c, hc⟩ = x.regs ⟨MC.r + c, hc⟩ := fun c hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
    (g₃ c hc h₀ h₁ h₉).trans ((k₂ c hc (Or.inr (by omega))).trans
      (g₁ c hc h₀ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁₀))
  have hF₀ : f + 1 + C.gens.length ≤ f + 1 + C.gens.length := le_rfl
  have hI₃ : Inv MC w x C Ds f Cp (f + 1 + C.gens.length) (stepAlloc n' C.d b G N)
      (y₃.regs kk) y₃ := by
    rw [hk₃]
    refine ⟨keep 243 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega),
      (keep 244 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hbeta,
      (keep 245 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hhalf,
      (keep 270 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hpcs1,
      (keep 248 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hnc, ?_, ?_, ?_, ?_,
      (keep 265 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hone,
      (keep 266 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans htwo,
      (keep 267 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hthree,
      (keep 268 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)).trans hzero,
      le_rfl, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
    · rw [g₃ 250 _ (by omega) (by omega) (by omega), k₂ 250 _ (by omega)]
      subst hy₁; wram_simp [hCd]
    · rw [g₃ 249 _ (by omega) (by omega) (by omega), k₂ 249 _ (by omega)]
      subst hy₁; wram_simp [hCp]
    · rw [g₃ 251 _ (by omega) (by omega) (by omega), k₂ 251 _ (by omega)]
      subst hy₁; wram_simp
    · rw [g₃ 252 _ (by omega) (by omega) (by omega), k₂ 252 _ (by omega)]
      subst hy₁; wram_simp
    · simp only [Nat.sub_self, mergeCands_zero]
      rw [g₃ 255 _ (by omega) (by omega) (by omega), y₂L]
    · simp only [Nat.sub_self, mergeCands_zero]
      rw [g₃ 254 _ (by omega) (by omega) (by omega), y₂P,
        show y₃.regs frontier = f + 1 + C.gens.length by subst hy₃; wram_simp]
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      rw [em₃]
      refine glListAt_copy_cosets hCgens (by omega) (by omega) m₂ ?_ ?_
      · rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), hy₁m, Function.update_self]
      · intro k hk
        rw [hm₂, ArrayCopy.copyPrefix_read hk, hy₁m, Function.update_of_ne (by omega)]
    · subst hy₃; wram_simp; omega
    · subst hy₃; wram_simp; omega
    · have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      rw [em₃]
      exact m₂ c hc
  obtain ⟨y₄, hy₄, hI₄, -⟩ := ExecWithin.loop_count (index := kk) (limit := nc) (body := body MC)
    (Inv MC w x C Ds f Cp (f + 1 + C.gens.length) (stepAlloc n' C.d b G N))
    (fun y hy => hy.2.2.2.2.1)
    (body_step hw ⟨by simpa using hCsb, by simpa using hCsn, hCsc⟩ hCp hb hG hN (by omega)
      (hfit.of_le (by rw [hal]; omega)))
    (by rw [hk₃]; omega) hI₃
  rw [hk₃] at hy₄
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨i_pcs, i_beta, i_half, -, -, i_cd, -, i_csrc, i_crep, i_one, i_two, i_three, -, -, i_L,
    i_l, i_lo, i_hi, i_mem⟩ := hI₄
  simp only [Nat.add_sub_cancel] at i_L i_l i_hi
  obtain ⟨Pv, hPv⟩ : ∃ v, y₄.regs P = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs frontier = v := ⟨_, rfl⟩
  rw [hPv, hF₄] at i_l
  rw [hF₄] at i_lo i_hi
  have hSlen : (mergeCands C Ds Ds.length).length ≤ G + N := by
    have h1 := length_mergeCands_le C Ds Ds.length
    have h2 := sum_take_le_cosets Ds (fun D => D.gens.length) Ds.length
    omega
  have hLm : ∀ g ∈ mergeCands C Ds Ds.length, ∀ i j,
      digitLen w (g.1 i j).natAbs ≤ max L₀ (relK n' C.d b) :=
    digitLen_mergeCands_le hw (hb C List.mem_cons_self)
      (fun D hD => hb D (List.mem_cons_of_mem _ hD)) (hL C List.mem_cons_self)
      (fun D hD => hL D (List.mem_cons_of_mem _ hD)) Ds.length
  have hmpA := matPruneW_alloc_mono MC (d := C.d) hSlen
  have hmpT := matPruneW_time_mono MC (d := C.d) (L := max L₀ (relK n' C.d b)) hSlen
  wram_exec [hPv, i_beta, i_half, hF₄]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (MatPruneW.exec MC hw (y₅.comap (mbank MC)) (S := mergeCands C Ds Ds.length) (f := F₄)
      (L := max L₀ (relK n' C.d b))
      (by show y₅.regs mBeta = radix w; subst hy₅; wram_simp [i_beta])
      (by show y₅.regs mHalf = w / 2; subst hy₅; wram_simp [i_half])
      (by show y₅.regs mFrontier = F₄; subst hy₅; wram_simp [hF₄])
      (by show GLListAt w y₅.mem (y₅.regs mPl) (mergeCands C Ds Ds.length) F₄
          rw [em₅]; subst hy₅; wram_simp [hPv]
          exact i_l)
      hLm (hfit.of_le (by rw [hal]; omega)))
    renamed (Fin.castLE_injective _) with y₆ ⟨⟨hres₆, hG₆, hlo₆, hhi₆, hmem₆, -, -, -⟩, hout₆⟩
  have hres₆' : y₆.regs mRes = F₄ := hres₆
  obtain ⟨Fm, hFm⟩ : ∃ v, y₆.regs mFrontier = v := ⟨_, rfl⟩
  have hG₆' : GLListAt w y₆.mem F₄ (matPrune O [] (mergeCands C Ds Ds.length)) Fm := by
    rw [← hFm]; exact hG₆
  have hlo₆' : F₄ + 1 + (mergeCands C Ds Ds.length).length ≤ Fm := by rw [← hFm]; exact hlo₆
  have hhi₆' : Fm ≤ F₄ + MatPruneW.alloc MC (mergeCands C Ds Ds.length).length C.d := by
    rw [← hFm]; exact hhi₆
  have k₆ : ∀ c (hc : MC.r + c < MC.r + 271), 72 ≤ c →
      y₆.regs ⟨MC.r + c, hc⟩ = y₅.regs ⟨MC.r + c, hc⟩ :=
    fun c hc hc' => hout₆ _ fun j => mbank_ne MC hc hc' j
  have g₅ : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c →
      y₅.regs ⟨MC.r + c, hc⟩ = y₄.regs ⟨MC.r + c, hc⟩ := by
    intro c hc h₀
    have n₁ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ mPl := Fin.ne_of_val_ne (by simp; omega)
    have n₂ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ mBeta := Fin.ne_of_val_ne (by simp; omega)
    have n₃ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ mHalf := Fin.ne_of_val_ne (by simp; omega)
    have n₄ : (⟨MC.r + c, hc⟩ : Fin (MC.r + 271)) ≠ mFrontier := Fin.ne_of_val_ne (by simp; omega)
    subst hy₅
    wram_simp
  have r6 : ∀ c (hc : MC.r + c < MC.r + 271), 243 ≤ c →
      y₆.regs ⟨MC.r + c, hc⟩ = y₄.regs ⟨MC.r + c, hc⟩ :=
    fun c hc h₀ => (k₆ c hc (by omega)).trans (g₅ c hc h₀)
  have y₆cd : y₆.regs cd = C.d := (r6 250 _ (by omega)).trans i_cd
  have y₆csrc : y₆.regs csrc = x.mem (Cp + 1) := (r6 251 _ (by omega)).trans i_csrc
  have y₆crep : y₆.regs crep = x.mem (Cp + 2) := (r6 252 _ (by omega)).trans i_crep
  have y₆one : y₆.regs one = 1 := (r6 265 _ (by omega)).trans i_one
  have y₆three : y₆.regs three = 3 := (r6 267 _ (by omega)).trans i_three
  have y₆two : y₆.regs two = 2 := (r6 266 _ (by omega)).trans i_two
  have hfm : Fits w (Fm + 6) := hfit.of_le (by rw [hal]; omega)
  wram_exec [hFm, y₆cd, y₆csrc, y₆crep, y₆one, y₆two, y₆three, hres₆']
  have m₆ : ∀ c < F₄, y₆.mem c = y₄.mem c := fun c hc => by rw [hmem₆ c hc, em₅]
  have hDsX : (Ds.length + 1 - 1) * (bodyTime n' C.d b G N + 2) ≤
      N * (bodyTime n' C.d b G N + 2) := Nat.mul_le_mul_right _ (by omega)
  have hmpA' := matPruneW_alloc_mono MC (d := C.d) hSlen
  rw [merge_cons_eq O C Ds]
  refine ⟨by unfold mainTime; omega, ?_, by wram_simp; omega, by wram_simp; rw [hal]; omega,
    fun c hc => ?_, ?_, ?_, ?_⟩
  · have hfr : f ≤ F₄ := by omega
    refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    wram_simp
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      exact ((hCsrc.mono_mem fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]
        rw [m₆ c (by omega), i_mem c hc]).mono_cosets (by omega))
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      exact ((hCrep.mono_mem fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]
        rw [m₆ c (by omega), i_mem c hc]).mono_cosets (by omega))
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self]
      exact (hG₆'.mono_mem fun c hc => by
        simp (disch := omega) only [Function.update_of_ne]).mono (by omega)
  · wram_simp
    rw [m₆ c (by omega)]
    exact i_mem c hc
  · wram_simp; rw [r6 243 _ (by omega)]; exact i_pcs
  · wram_simp; rw [r6 244 _ (by omega)]; exact i_beta
  · wram_simp; rw [r6 245 _ (by omega)]; exact i_half

/-- The instruction bound for `N` cosets with `G` generators in all, the first of rank `d`,
vectors of length `m`, representative images of `b` bits and generator entries of at most `L`
digits. -/
def time (MC : MembershipCode O) (m d b G N L : ℕ) : ℕ := mainTime MC m d b G N L + 10

/-- **Lemma 17 on the word RAM** (refines `CosetF.merge` exactly). With the word size `w ≥ 2`,
`radix w` in `beta`, `w / 2` in `half`, a list `Cs` of compact cosets at `pcs` (`CosetListAt`)
below the frontier `f`, the first of rank `d`, with at most `G` generators in all and at most `N`
cosets, representative images with numerators and denominators at most `2 ^ b`, generator entries
of at most `L₀` digits, and `f + alloc MC n' d b G N` fitting a word, the program writes the coset
`CosetF.merge O Cs` (`OptCosetAt` at the address in `res`; for `Cs = C :: Ds` its record shares the
basis and the representative images of `C`, its generators are `matPrune O [] (mergeCands C Ds
|Ds|)`, written by `MatPruneW`), within `time MC n' d b G N L₀` instructions: for each coset of the
rank of `C`, the relative map `relGL C.rep D.rep` (`RelGLW`), and one pruning of at most `G + N`
candidates (`MatPruneW`, one oracle call each). Memory below `f` and the registers `pcs`, `beta`,
`half` are unchanged. -/
theorem exec (MC : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (MC.r + 271)) {n n' : ℕ}
    {Cs : List (CosetF n n')} {f d b G N L₀ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hCs : CosetListAt w x.mem (x.regs pcs) Cs f) (hd : ∀ C ∈ Cs.head?, C.d = d)
    (hG : (Cs.map fun C => C.gens.length).sum ≤ G) (hN : Cs.length ≤ N)
    (hb : ∀ C ∈ Cs, ∀ i k, (C.rep i k).num.natAbs ≤ 2 ^ b ∧ (C.rep i k).den ≤ 2 ^ b)
    (hL : ∀ C ∈ Cs, ∀ g ∈ C.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀)
    (hfit : Fits w (f + alloc MC n' d b G N)) :
    ∃ y, ExecWithin w (program MC) x y (time MC n' d b G N L₀) ∧
      OptCosetAt w y.mem (y.regs res) (CosetF.merge O Cs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc MC n' d b G N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pcs = x.regs pcs ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hal : alloc MC n' d b G N =
      1 + G + N * stepAlloc n' d b G N + MatPruneW.alloc MC (G + N) d + 6 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h3 : Fits w 3 := (fits_self w).of_le (by
    by_contra h
    have hw2 : w = 2 := by omega
    subst hw2
    have := hfit
    unfold Fits at this
    rw [hal] at this
    norm_num at this
    omega)
  have hpcs1 : Fits w (x.regs pcs + 1) := hfit.of_le (by have := hCs.1; rw [hal]; omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by rw [hal]; omega)
  cases Cs with
  | nil =>
    have hn0 : x.mem (x.regs pcs) = 0 := hCs.2.1
    unfold program
    wram_exec [hn0, hf]
    refine ⟨by unfold time mainTime; omega, ⟨by wram_simp; omega, by wram_simp⟩,
      by wram_simp; omega, by wram_simp; rw [hal]; omega, fun c hc => by wram_simp, by wram_simp,
      by wram_simp [hbeta], by wram_simp [hhalf]⟩
  | cons C Ds =>
    have hnc : x.mem (x.regs pcs) = Ds.length + 1 := hCs.2.1
    have hdC : C.d = d := hd C rfl
    subst hdC
    unfold program
    wram_exec [hnc]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hG hN
    obtain ⟨z, hz, hzo, hzlo, hzhi, hzm, hzpcs, hzbeta, hzhalf⟩ := mainC_exec MC hw y₁
      (C := C) (Ds := Ds) (f := f) (b := b) (G := G) (N := N) (L₀ := L₀)
      (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp [hhalf])
      (by subst hy₁; wram_simp [hf])
      (by rw [em₁, show y₁.regs pcs = x.regs pcs by subst hy₁; wram_simp]; exact hCs)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hnc]) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      hG hN hb hL hfit
    refine WP.of_execWithin hz ⟨by unfold time; omega, hzo, hzlo, hzhi,
      fun c hc => by rw [hzm c hc, em₁], ?_, hzbeta, hzhalf⟩
    rw [hzpcs]
    subst hy₁
    wram_simp

/-- **Lemma 17 on renamed registers.** `MergeW.exec` for the program run on the registers chosen
by an injective `gr`; the registers outside the image of `gr` keep their contents. -/
theorem exec_rename (MC : MembershipCode O) {r' w : ℕ} (gr : Fin (MC.r + 271) → Fin r')
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r') {n n' : ℕ} {Cs : List (CosetF n n')}
    {f d b G N L₀ : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hf : x.regs (gr frontier) = f) (hCs : CosetListAt w x.mem (x.regs (gr pcs)) Cs f)
    (hd : ∀ C ∈ Cs.head?, C.d = d) (hG : (Cs.map fun C => C.gens.length).sum ≤ G)
    (hN : Cs.length ≤ N)
    (hb : ∀ C ∈ Cs, ∀ i k, (C.rep i k).num.natAbs ≤ 2 ^ b ∧ (C.rep i k).den ≤ 2 ^ b)
    (hL : ∀ C ∈ Cs, ∀ g ∈ C.gens, ∀ i j, digitLen w (g.1 i j).natAbs ≤ L₀)
    (hfit : Fits w (f + alloc MC n' d b G N)) :
    ∃ y, ExecWithin w ((program MC).rename gr) x y (time MC n' d b G N L₀) ∧
      OptCosetAt w y.mem (y.regs (gr res)) (CosetF.merge O Cs) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc MC n' d b G N ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (gr pcs) = x.regs (gr pcs) ∧
      y.regs (gr beta) = radix w ∧ y.regs (gr half) = w / 2 ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec MC hw (x.comap gr) hbeta hhalf hf hCs hd hG hN hb hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end MergeW

end SingleExponentialLIP.WordRAM
