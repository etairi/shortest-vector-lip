import ShortestVectorLIP.WordRAM.IQS.FinderW
import ShortestVectorLIP.WordRAM.IQS.CanonLinAlg

/-!
# [IQS18] on the word RAM: pointer gathers for the finder-derived linear algebra

The derived operations of the Bareiss finder (`pre`, `inRange`, `kerList`, `basisList` of `ShrunkSubspace/IQS/LinAlgF`)
read vectors through the rows `I` and place vectors on the columns `J` of the maximal minor found by
`MaxMinorFinder.bareiss` (`WordRAM/IQS/CanonLinAlg.lean`, CV4: `M♯ w = E_J (adj S (w ∘ I))`). On the word RAM the
rows and columns are the pivot arrays of the final Bareiss state, and both operations only copy pointers. This module
provides the four small word-level programs that do so, and the facts relating their outputs to the Level-F values. It
proves no numbered lemma of the paper.

## Programs

* `ColPosW` (12 registers): the column positions `iqsColPos cols i` (`k + 1` if `i` is the `k`-th entry of the
  duplicate-free list `cols`, `0` if `i ∉ cols`) for `i < n`, as a word array at the frontier: zero fill
  (cslib-frontier's `zeroFill`), then one store per entry of `cols`. `time n r = 4 n + 8 r + 12`, `alloc n = n`.
* `GatherW` (12 registers): a header word and the pointers `mem (src + 1 + idx[l] · stride)`, `l < len`, at the frontier.
  With `stride = 1` it gathers `v ∘ I` from a vector, with `stride = n` a column of a matrix restricted to rows `I`.
  `time len = 11 len + 8`, `alloc len = len + 1`.
* `PlaceW` (12 registers): the vector `E_J v` of length `n` (`placeFn cols v`: `v k` at the `k`-th entry of `cols`, the
  shared rational `0` elsewhere), read through the column positions. `time n = 11 n + 9`, `alloc n = n + 1`.
* `UnitW` (10 registers): the vector of length `n` with the rational `a` at `t` and the shared `0` elsewhere.
  `time n = 7 n + 8`, `alloc n = n + 1`.

## Main results

* `iqsColPos_take_succ`, `iqsColPos_of_mem`, `iqsColPos_of_not_mem`: the column positions.
* `iqsPlace_bareiss_apply`: `E_J v` through the enumeration is `placeFn (pivotCols) v` for the Bareiss finder.
* `ColPosW.exec`, `GatherW.exec`, `PlaceW.exec`, `UnitW.exec`, with `exec_rename` forms.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Column positions -/

/-- The position code of `i` in a list `l`: `idxOf i l + 1` if `i ∈ l`, `0` otherwise. -/
def iqsColPos (l : List ℕ) (i : ℕ) : ℕ := if i ∈ l then l.idxOf i + 1 else 0

/-- No position in the empty list. -/
theorem iqsColPos_nil (i : ℕ) : iqsColPos [] i = 0 := by
  simp [iqsColPos]

/-- The position code of a member. -/
theorem iqsColPos_of_mem {l : List ℕ} {i : ℕ} (h : i ∈ l) : iqsColPos l i = l.idxOf i + 1 := by
  rw [iqsColPos, ite_eq_left h]

/-- The position code of a non-member. -/
theorem iqsColPos_of_not_mem {l : List ℕ} {i : ℕ} (h : i ∉ l) : iqsColPos l i = 0 := by
  rw [iqsColPos, ite_eq_right h]

/-- **One more entry**: for a duplicate-free list, the position codes of its first `k + 1` entries are those of its
first `k` entries, except at `l[k]`, whose code is `k + 1`. -/
theorem iqsColPos_take_succ {l : List ℕ} (hl : l.Nodup) {k : ℕ} (hk : k < l.length) (i : ℕ) :
    iqsColPos (l.take (k + 1)) i = if i = l[k] then k + 1 else iqsColPos (l.take k) i := by
  have ht : l.take (k + 1) = l.take k ++ [l[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  have hnot : l[k] ∉ l.take k := by
    intro hm
    obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hm
    rw [List.getElem_take] at hjk
    have hjk' : j < k := by rw [List.length_take] at hj; omega
    have := (List.Nodup.getElem_inj_iff hl).1 hjk
    omega
  have hlen : (l.take k).length = k := by rw [List.length_take]; omega
  rw [ht]
  by_cases hi : i = l[k]
  · subst hi
    rw [ite_eq_left rfl, iqsColPos_of_mem (List.mem_append_right _ (List.mem_singleton_self _)),
      List.idxOf_append_of_notMem hnot, hlen]
    simp
  · rw [ite_eq_right hi]
    by_cases hm : i ∈ l.take k
    · rw [iqsColPos_of_mem (List.mem_append_left _ hm), iqsColPos_of_mem hm, List.idxOf_append_of_mem hm]
    · have hm' : i ∉ l.take k ++ [l[k]] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hm, hi⟩
      rw [iqsColPos_of_not_mem hm', iqsColPos_of_not_mem hm]

/-- The position code is at most the length. -/
theorem iqsColPos_le (l : List ℕ) (i : ℕ) : iqsColPos l i ≤ l.length := by
  unfold iqsColPos
  split_ifs with h
  · have := List.idxOf_lt_length_of_mem h
    omega
  · omega

/-- `E_J v` for the columns `cols`: `v k` at the `k`-th entry of `cols`, `0` elsewhere. -/
def placeFn {r : ℕ} (cols : List ℕ) (v : Fin r → ℚ) (i : ℕ) : ℚ :=
  if i ∈ cols then RatVec.vget v (cols.idxOf i) else 0

section Place

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
/-- **`E_J v` for the Bareiss finder**: through the enumeration of `β`, `iqsPlace J v` is `placeFn` of the pivot
columns of the final state. -/
theorem iqsPlace_bareiss_apply (M : Matrix α β ℚ) (v : Fin (MaxMinorFinder.bareissMinor M).size → ℚ)
    (i : Fin (FinEnum.card β)) :
    iqsPlace (MaxMinorFinder.bareissMinor M).cols v (FinEnum.equiv.symm i) =
      placeFn (MaxMinorFinder.bareissState M).pivotCols v i := by
  have hinv := MaxMinorFinder.bareissState_inv M
  have hJ : Function.Injective (MaxMinorFinder.bareissMinor M).cols :=
    find_cols_injective MaxMinorFinder.bareiss M
  unfold placeFn
  by_cases hm : (i : ℕ) ∈ (MaxMinorFinder.bareissState M).pivotCols
  · rw [ite_eq_left hm]
    have hlt := List.idxOf_lt_length_of_mem hm
    have hk : (MaxMinorFinder.bareissState M).pivotCols.idxOf (i : ℕ) < (MaxMinorFinder.bareissMinor M).size := by
      have := hinv.len_eq
      change _ < (MaxMinorFinder.bareissState M).pivotRows.length
      omega
    have he : (MaxMinorFinder.bareissMinor M).cols ⟨_, hk⟩ = FinEnum.equiv.symm i := by
      rw [Equiv.eq_symm_apply]
      apply Fin.ext
      rw [MaxMinorFinder.val_equiv_bareissMinor_cols]
      exact List.getElem_idxOf hlt
    rw [← he, iqsPlace_apply_of_injective hJ, RatVec.vget, dite_eq_left hk]
  · rw [ite_eq_right hm]
    refine iqsPlace_apply_of_forall_ne v fun k hk => hm ?_
    have e := MaxMinorFinder.val_equiv_bareissMinor_cols M k
    rw [hk, Equiv.apply_symm_apply] at e
    rw [e]
    exact List.getElem_mem _

end Place

/-! ### `ColPosW`: the column positions -/

namespace ColPosW

/-- Input: the address of the word array `cols` (preserved). -/
abbrev pcol : Fin 12 := 0
/-- Input: the number `r` of entries of `cols` (preserved). -/
abbrev rr : Fin 12 := 1
/-- Input: the number `n` of positions (preserved). -/
abbrev nn : Fin 12 := 2
/-- The frontier. -/
abbrev frontier : Fin 12 := 3
/-- Output: the address of the array of positions, the initial frontier. -/
abbrev res : Fin 12 := 4
/-- Constant one. -/
abbrev one : Fin 12 := 5
/-- Constant zero. -/
abbrev zero : Fin 12 := 6
/-- The cursor of `zeroFill`. -/
abbrev cur : Fin 12 := 7
/-- The end of the array. -/
abbrev stop : Fin 12 := 8
/-- The entry index `k`. -/
abbrev kk : Fin 12 := 9
/-- Scratch. -/
abbrev t : Fin 12 := 10
/-- Scratch. -/
abbrev s : Fin 12 := 11

/-- One entry: the code `k + 1` at the position `cols[k]`. -/
def body : Code .standard 12 := ram[ t ← pcol + kk; t ← *t; t ← res + t; s ← kk + one; *t ← s; kk ← kk + one ]

/-- **The column positions** of `cols` at the frontier: `n` zeros, then `body` for `k = 0, …, r - 1`. -/
def program : Code .standard 12 := ram[
  zero ← #0; one ← #1; res ← frontier; cur ← frontier; stop ← frontier + nn;
  ⟪zeroFill cur stop zero one⟫;
  frontier ← stop; kk ← #0;
  while kk < rr do [ ⟪body⟫ ] ]

/-- The instruction bound, for `n` positions and `r` entries. -/
def time (n r : ℕ) : ℕ := 4 * n + 8 * r + 12

/-- The cells allocated at the frontier. -/
def alloc (n : ℕ) : ℕ := n

/-- `time` is monotone. -/
theorem time_mono {n n' r r' : ℕ} (hn : n ≤ n') (hr : r ≤ r') : time n r ≤ time n' r' := by
  unfold time; omega

/-- The invariant of the loop after `k` entries, from the data `y₀` at its start: the registers other than `t`, `s` and
`kk`, the codes of the first `k` entries in `[f, f + n)`, and the other cells. -/
def Inv (y₀ : Data 12) (cols : List ℕ) (f n : ℕ) (k : ℕ) (y : Data 12) : Prop :=
  (∀ q : Fin 12, q ≠ t → q ≠ s → q ≠ kk → y.regs q = y₀.regs q) ∧
    (∀ i < n, y.mem (f + i) = iqsColPos (cols.take k) i) ∧
    (∀ a, ¬(f ≤ a ∧ a < f + n) → y.mem a = y₀.mem a)

/-- **One entry.** -/
theorem body_exec {w : ℕ} (y₀ : Data 12) {cols : List ℕ} {f n P : ℕ} (hnd : cols.Nodup)
    (hlt : ∀ c ∈ cols, c < n) (hcols : WordsAt y₀.mem P cols f) (hpcol : y₀.regs pcol = P)
    (hres : y₀.regs res = f) (hone : y₀.regs one = 1) (hPf : P + cols.length ≤ f)
    (hfit : Fits w (f + n)) (y : Data 12) (hy : Inv y₀ cols f n (y.regs kk) y) (hk : y.regs kk < cols.length) :
    ∃ z, ExecWithin w body y z 6 ∧ Inv y₀ cols f n (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hkv⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hkv] at hy hk ⊢
  obtain ⟨hregs, hcells, hrest⟩ := hy
  have r_pcol : y.regs pcol = P := by rw [hregs pcol (by decide) (by decide) (by decide), hpcol]
  have r_res : y.regs res = f := by rw [hregs res (by decide) (by decide) (by decide), hres]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have hck : cols[k] < n := hlt _ (List.getElem_mem hk)
  have hread : y.mem (P + k) = cols[k] := by
    rw [hrest _ (by omega), hcols.2 k hk, List.getD_eq_getElem _ _ hk]
  have hf₁ : Fits w (P + k) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + cols[k]) := hfit.of_le (by omega)
  have hf₃ : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [r_pcol, hkv, hread, r_res, r_one]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, fun i hi => ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hregs q h₁ h₂ h₃
  · rw [iqsColPos_take_succ hnd hk]
    by_cases hik : i = cols[k]
    · subst hik
      rw [ite_eq_left rfl]
      wram_simp
    · rw [ite_eq_right hik]
      have hne : f + i ≠ f + cols[k] := by omega
      wram_simp
      exact hcells i hi
  · have hne : a ≠ f + cols[k] := by omega
    wram_simp
    exact hrest a ha

/-- **The column positions on the word RAM.** For a duplicate-free word array `cols` of `r` entries below `n` at `pcol`,
below the frontier `f`, `r` in `rr` and `n` in `nn`, the program writes the codes `iqsColPos cols i` (`i < n`) as a
word array at `f`, leaves `f` in `res` and advances the frontier to `f + n`, within `time n r` instructions. Memory
below `f`, `pcol`, `rr` and `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {cols : List ℕ} {n f : ℕ} (hf : x.regs frontier = f)
    (hcols : WordsAt x.mem (x.regs pcol) cols f) (hr : x.regs rr = cols.length) (hn : x.regs nn = n)
    (hnd : cols.Nodup) (hlt : ∀ c ∈ cols, c < n) (hfit : Fits w (f + n)) :
    ∃ y, ExecWithin w program x y (time n cols.length) ∧ y.regs res = f ∧
      WordsAt y.mem f ((List.range n).map (iqsColPos cols)) (y.regs frontier) ∧ y.regs frontier = f + n ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pcol = x.regs pcol ∧ y.regs rr = cols.length ∧ y.regs nn = n := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pcol = p := ⟨_, rfl⟩
  rw [hP] at hcols ⊢
  have hPf : P + cols.length ≤ f := hcols.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (f + n) := hfit
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cur = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs stop = f + n := by subst hx₁; wram_simp [hf, hn]
  have e₃ : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have e₄ : x₁.regs one = 1 := by subst hx₁; wram_simp
  have e₅ : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have hmem₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hregs₁ : ∀ q : Fin 12, q ≠ zero → q ≠ one → q ≠ res → q ≠ cur → q ≠ stop → x₁.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅
    subst hx₁; wram_simp
  refine WP.of_execWithin (zeroFill_exec (w := w) (x := x₁) (cur := cur) (stop := stop) (zero := zero) (one := one)
    (by decide) (by decide) (by decide) e₃ e₄ (by rw [e₁, e₂]; omega) (by rw [e₂]; exact hfit)).within ?_
  rw [e₁, e₂, show f + n - f = n by omega]
  refine WP.name fun x₂ hx₂ => ?_
  have g₁ : x₂.regs stop = f + n := by
    subst hx₂; show Function.update x₁.regs cur (f + n) stop = _
    rw [Function.update_of_ne (by decide), e₂]
  have g₂ : ∀ q : Fin 12, q ≠ cur → x₂.regs q = x₁.regs q := fun q hq => by
    subst hx₂; show Function.update x₁.regs cur (f + n) q = _
    rw [Function.update_of_ne hq]
  have g₃ : x₂.mem = clear x₁.mem f n := by subst hx₂; rfl
  wram_exec [g₁]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀kk : y₀.regs kk = 0 := by subst hy₀; wram_simp
  have y₀fr : y₀.regs frontier = f + n := by subst hy₀; wram_simp [g₁]
  have y₀m : y₀.mem = x₂.mem := by subst hy₀; rfl
  have y₀r : ∀ q : Fin 12, q ≠ frontier → q ≠ kk → y₀.regs q = x₂.regs q := by
    intro q h₁ h₂; subst hy₀; wram_simp
  have y₀pcol : y₀.regs pcol = P := by
    rw [y₀r pcol (by decide) (by decide), g₂ pcol (by decide),
      hregs₁ pcol (by decide) (by decide) (by decide) (by decide) (by decide), hP]
  have y₀rr : y₀.regs rr = cols.length := by
    rw [y₀r rr (by decide) (by decide), g₂ rr (by decide),
      hregs₁ rr (by decide) (by decide) (by decide) (by decide) (by decide), hr]
  have y₀nn : y₀.regs nn = n := by
    rw [y₀r nn (by decide) (by decide), g₂ nn (by decide),
      hregs₁ nn (by decide) (by decide) (by decide) (by decide) (by decide), hn]
  have y₀res : y₀.regs res = f := by rw [y₀r res (by decide) (by decide), g₂ res (by decide), e₅]
  have y₀one : y₀.regs one = 1 := by rw [y₀r one (by decide) (by decide), g₂ one (by decide), e₄]
  have hcl : ∀ a, y₀.mem a = if f ≤ a ∧ a < f + n then 0 else x.mem a := by
    intro a
    rw [y₀m, g₃, hmem₁]
    by_cases ha : f ≤ a ∧ a < f + n
    · rw [ite_eq_left ha]; exact clear_of_owns ha
    · rw [ite_eq_right ha]; exact clear_of_not_owns ha
  have hcols₀ : WordsAt y₀.mem P cols f := by
    refine ⟨hPf, fun a ha => ?_⟩
    rw [hcl, ite_eq_right (by omega)]
    exact hcols.2 a ha
  have hI₀ : Inv y₀ cols f n (y₀.regs kk) y₀ := by
    rw [y₀kk]
    refine ⟨fun _ _ _ _ => rfl, fun i hi => ?_, fun a _ => rfl⟩
    rw [hcl, ite_eq_left (by omega), List.take_zero, iqsColPos_nil]
  obtain ⟨y, hrun, ⟨hregs, hcells, hrest⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := rr)
    (N := cols.length) (T := 6) (body := body) (Inv y₀ cols f n)
    (fun z hz => by rw [hz.1 rr (by decide) (by decide) (by decide), y₀rr])
    (body_exec y₀ hnd hlt hcols₀ y₀pcol y₀res y₀one hPf hfit) (by omega) hI₀
  rw [y₀kk, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hfr : y.regs frontier = f + n := by
    rw [hregs frontier (by decide) (by decide) (by decide), y₀fr]
  refine ⟨by unfold time; omega, by rw [hregs res (by decide) (by decide) (by decide), y₀res], ?_, hfr,
    fun a ha => ?_, by rw [hregs pcol (by decide) (by decide) (by decide), y₀pcol],
    by rw [hregs rr (by decide) (by decide) (by decide), y₀rr],
    by rw [hregs nn (by decide) (by decide) (by decide), y₀nn]⟩
  · rw [hfr]
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.length_map, List.length_range] at hi
    rw [hcells i hi, List.take_length, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getElem_range]
  · rw [hrest a (by omega), hcl, ite_eq_right (by omega)]

/-- **The column positions on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {cols : List ℕ}
    {n f : ℕ} (hf : x.regs (g frontier) = f) (hcols : WordsAt x.mem (x.regs (g pcol)) cols f)
    (hr : x.regs (g rr) = cols.length) (hn : x.regs (g nn) = n) (hnd : cols.Nodup) (hlt : ∀ c ∈ cols, c < n)
    (hfit : Fits w (f + n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n cols.length) ∧ y.regs (g res) = f ∧
      WordsAt y.mem f ((List.range n).map (iqsColPos cols)) (y.regs (g frontier)) ∧ y.regs (g frontier) = f + n ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pcol) = x.regs (g pcol) ∧ y.regs (g rr) = cols.length ∧
      y.regs (g nn) = n ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hcols hr hn hnd hlt hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ColPosW

/-! ### `GatherW`: a strided gather of pointers -/

namespace GatherW

/-- Input: the base `src` of the source pointers (preserved). -/
abbrev src : Fin 12 := 0
/-- Input: the address of the index array `idx` (preserved). -/
abbrev pidx : Fin 12 := 1
/-- Input: the stride (preserved). -/
abbrev stride : Fin 12 := 2
/-- Input: the number `len` of pointers (preserved). -/
abbrev len : Fin 12 := 3
/-- Input: the header word (preserved). -/
abbrev hdr : Fin 12 := 4
/-- The frontier. -/
abbrev frontier : Fin 12 := 5
/-- Output: the address of the header cell, the initial frontier. -/
abbrev res : Fin 12 := 6
/-- Constant one. -/
abbrev one : Fin 12 := 7
/-- The address `f + 1` of the gathered cells. -/
abbrev vb : Fin 12 := 8
/-- The loop index `l`. -/
abbrev ll : Fin 12 := 9
/-- Scratch. -/
abbrev t : Fin 12 := 10
/-- Scratch. -/
abbrev s : Fin 12 := 11

/-- One pointer: the cell `src + idx[l] · stride + 1` copied into the cell `f + 1 + l`. -/
def body : Code .standard 12 := ram[
  t ← pidx + ll; t ← *t; t ← t * stride; t ← src + t; t ← t + one; t ← *t; s ← vb + ll; *s ← t; ll ← ll + one ]

/-- **The gather**: the header at the frontier `f`, then `body` for `l = 0, …, len - 1`. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; *res ← hdr; vb ← res + one; frontier ← vb + len; ll ← #0;
  while ll < len do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (len : ℕ) : ℕ := 11 * len + 8

/-- The cells allocated at the frontier. -/
def alloc (len : ℕ) : ℕ := len + 1

/-- `time` is monotone. -/
theorem time_mono {n n' : ℕ} (h : n ≤ n') : time n ≤ time n' := by unfold time; omega

/-- `alloc` is monotone. -/
theorem alloc_mono {n n' : ℕ} (h : n ≤ n') : alloc n ≤ alloc n' := by unfold alloc; omega

/-- The invariant of the loop after `j` rounds, from the data `y₀` at its start: the registers other than `t`, `s` and
`ll`, the cells `D + i` (`i < j`) holding `e i`, and the other cells. -/
def Inv (y₀ : Data 12) (D : ℕ) (e : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  (∀ q : Fin 12, q ≠ t → q ≠ s → q ≠ ll → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (D + i) = e i) ∧ (∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = y₀.mem a)

/-- **One pointer.** -/
theorem body_exec {w : ℕ} (y₀ : Data 12) {idx : List ℕ} {S St P D n : ℕ} (hsrc : y₀.regs src = S)
    (hst : y₀.regs stride = St) (hpidx : y₀.regs pidx = P) (hvb : y₀.regs vb = D) (hone : y₀.regs one = 1)
    (hidx : ∀ l < n, y₀.mem (P + l) = idx.getD l 0) (hP : P + n ≤ D)
    (haddr : ∀ l < n, S + idx.getD l 0 * St + 1 < D) (hfit : Fits w (D + n)) (y : Data 12)
    (hy : Inv y₀ D (fun l => y₀.mem (S + idx.getD l 0 * St + 1)) (y.regs ll) y) (hlt : y.regs ll < n) :
    ∃ z, ExecWithin w body y z 9 ∧
      Inv y₀ D (fun l => y₀.mem (S + idx.getD l 0 * St + 1)) (y.regs ll + 1) z ∧ z.regs ll = y.regs ll + 1 := by
  obtain ⟨l, hl⟩ : ∃ l, y.regs ll = l := ⟨_, rfl⟩
  rw [hl] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_src : y.regs src = S := by rw [hregs src (by decide) (by decide) (by decide), hsrc]
  have r_st : y.regs stride = St := by rw [hregs stride (by decide) (by decide) (by decide), hst]
  have r_pidx : y.regs pidx = P := by rw [hregs pidx (by decide) (by decide) (by decide), hpidx]
  have r_vb : y.regs vb = D := by rw [hregs vb (by decide) (by decide) (by decide), hvb]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have ha := haddr l hlt
  have c₁ : y.mem (P + l) = idx.getD l 0 := by rw [hrest _ (by omega), hidx l hlt]
  have c₂ : y.mem (S + idx.getD l 0 * St + 1) = y₀.mem (S + idx.getD l 0 * St + 1) := hrest _ (by omega)
  have hf₁ : Fits w (P + l) := hfit.of_le (by omega)
  have hf₂ : Fits w (idx.getD l 0 * St) := hfit.of_le (by omega)
  have hf₃ : Fits w (S + idx.getD l 0 * St) := hfit.of_le (by omega)
  have hf₄ : Fits w (S + idx.getD l 0 * St + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (D + l) := hfit.of_le (by omega)
  have hf₆ : Fits w (l + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun l => y₀.mem (S + idx.getD l 0 * St + 1)) hpre hrest rfl
  unfold body
  wram_exec [r_pidx, hl, c₁, r_st, r_src, r_one, c₂, r_vb]
  refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂ h₃

/-- **The gather on the word RAM.** For an index array `idx` with at least `len` entries at `pidx`, below the frontier
`f`, the base `S` in `src`, the stride `St` in `stride`, `len` in `len` and a header word `H` in `hdr`, with every source
cell `S + idx[l] · St + 1` (`l < len`) below `f`, the program writes `H` at `f` and the source cells into the cells
`f + 1 + l`, leaves `f` in `res` and advances the frontier to `f + alloc len`, within `time len` instructions. Memory
below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {idx : List ℕ} {S St n H f : ℕ} (hf : x.regs frontier = f)
    (hsrc : x.regs src = S) (hst : x.regs stride = St) (hlen : x.regs len = n) (hhdr : x.regs hdr = H)
    (hidx : WordsAt x.mem (x.regs pidx) idx f) (hn : n ≤ idx.length)
    (haddr : ∀ l < n, S + idx.getD l 0 * St + 1 < f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧ y.mem f = H ∧
      (∀ l < n, y.mem (f + 1 + l) = x.mem (S + idx.getD l 0 * St + 1)) ∧
      y.regs frontier = f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs src = S ∧ y.regs pidx = x.regs pidx ∧ y.regs stride = St ∧ y.regs len = n ∧ y.regs hdr = H := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pidx = p := ⟨_, rfl⟩
  rw [hP] at hidx ⊢
  have hPf : P + idx.length ≤ f := hidx.1
  have hal : alloc n = n + 1 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hhdr, hlen]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀ll : y₀.regs ll = 0 := by subst hy₀; wram_simp
  have y₀r : ∀ q : Fin 12, q ≠ one → q ≠ res → q ≠ vb → q ≠ frontier → q ≠ ll → y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀res : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have y₀vb : y₀.regs vb = f + 1 := by subst hy₀; wram_simp [hf]
  have y₀fr : y₀.regs frontier = f + 1 + n := by subst hy₀; wram_simp [hf, hlen]
  have y₀hdr : y₀.mem f = H := by subst hy₀; wram_simp [hf, hhdr]
  have y₀m : ∀ a, a ≠ f → y₀.mem a = x.mem a := by intro a ha; subst hy₀; wram_simp
  have y₀src : y₀.regs src = S := by
    rw [y₀r src (by decide) (by decide) (by decide) (by decide) (by decide), hsrc]
  have y₀st : y₀.regs stride = St := by
    rw [y₀r stride (by decide) (by decide) (by decide) (by decide) (by decide), hst]
  have y₀pidx : y₀.regs pidx = P := by
    rw [y₀r pidx (by decide) (by decide) (by decide) (by decide) (by decide), hP]
  have y₀len : y₀.regs len = n := by
    rw [y₀r len (by decide) (by decide) (by decide) (by decide) (by decide), hlen]
  have y₀h : y₀.regs hdr = H := by
    rw [y₀r hdr (by decide) (by decide) (by decide) (by decide) (by decide), hhdr]
  have hidx₀ : ∀ l < n, y₀.mem (P + l) = idx.getD l 0 := fun l hl => by
    rw [y₀m _ (by omega)]; exact hidx.2 l (by omega)
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ll) (limit := len) (N := n)
    (T := 9) (body := body) (Inv y₀ (f + 1) (fun l => y₀.mem (S + idx.getD l 0 * St + 1)))
    (fun z hz => by rw [hz.1 len (by decide) (by decide) (by decide), y₀len])
    (body_exec y₀ y₀src y₀st y₀pidx y₀vb y₀one hidx₀ (by omega) (fun l hl => by have := haddr l hl; omega)
      hf₂)
    (by omega) ⟨fun _ _ _ _ => rfl, fun i hi => by rw [y₀ll] at hi; omega, fun a _ => rfl⟩
  rw [y₀ll, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hfr : y.regs frontier = f + 1 + n := by rw [hregs frontier (by decide) (by decide) (by decide), y₀fr]
  have hcells : ∀ l < n, y.mem (f + 1 + l) = x.mem (S + idx.getD l 0 * St + 1) := fun l hl =>
    (hpre l hl).trans (y₀m _ (by have := haddr l hl; omega))
  refine ⟨by unfold time; omega, by rw [hregs res (by decide) (by decide) (by decide), y₀res],
    by rw [hrest f (by omega), y₀hdr], hcells, by rw [hfr]; omega,
    fun a ha => by rw [hrest a (by omega), y₀m a (by omega)],
    by rw [hregs src (by decide) (by decide) (by decide), y₀src],
    by rw [hregs pidx (by decide) (by decide) (by decide), y₀pidx],
    by rw [hregs stride (by decide) (by decide) (by decide), y₀st],
    by rw [hregs len (by decide) (by decide) (by decide), y₀len],
    by rw [hregs hdr (by decide) (by decide) (by decide), y₀h]⟩

/-- **The gather on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {idx : List ℕ}
    {S St n H f : ℕ} (hf : x.regs (g frontier) = f) (hsrc : x.regs (g src) = S) (hst : x.regs (g stride) = St)
    (hlen : x.regs (g len) = n) (hhdr : x.regs (g hdr) = H) (hidx : WordsAt x.mem (x.regs (g pidx)) idx f)
    (hn : n ≤ idx.length) (haddr : ∀ l < n, S + idx.getD l 0 * St + 1 < f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧ y.mem f = H ∧
      (∀ l < n, y.mem (f + 1 + l) = x.mem (S + idx.getD l 0 * St + 1)) ∧
      y.regs (g frontier) = f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g src) = S ∧ y.regs (g pidx) = x.regs (g pidx) ∧ y.regs (g stride) = St ∧ y.regs (g len) = n ∧
      y.regs (g hdr) = H ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hsrc hst hlen hhdr hidx hn haddr hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end GatherW

/-! ### `PlaceW`: a vector placed on the columns `J` -/

namespace PlaceW

/-- Input: the address of the array of column positions (preserved). -/
abbrev pcp : Fin 12 := 0
/-- Input: the address of the vector `v` (`VecAt`; preserved). -/
abbrev src : Fin 12 := 1
/-- Input: the address of the rational `0` (preserved). -/
abbrev pz : Fin 12 := 2
/-- Input: the length `n` (preserved). -/
abbrev nn : Fin 12 := 3
/-- The frontier. -/
abbrev frontier : Fin 12 := 4
/-- Output: the address of the vector, the initial frontier. -/
abbrev res : Fin 12 := 5
/-- Constant one. -/
abbrev one : Fin 12 := 6
/-- Constant zero. -/
abbrev zero : Fin 12 := 7
/-- The address `f + 1` of the pointer cells. -/
abbrev vb : Fin 12 := 8
/-- The loop index `i`. -/
abbrev ii : Fin 12 := 9
/-- Scratch. -/
abbrev t : Fin 12 := 10
/-- Scratch. -/
abbrev s : Fin 12 := 11

/-- One entry: the pointer of `v[c - 1]` for the position code `c ≠ 0`, the pointer of `0` for `c = 0`. -/
def body : Code .standard 12 := ram[
  t ← pcp + ii; t ← *t; s ← vb + ii;
  if t = zero then [ *s ← pz ] else [ t ← src + t; t ← *t; *s ← t ];
  ii ← ii + one ]

/-- **`E_J v` at the frontier**: the length cell, then `body` for `i = 0, …, n - 1`. -/
def program : Code .standard 12 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← nn; vb ← res + one; frontier ← vb + nn; ii ← #0;
  while ii < nn do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 11 * n + 9

/-- The cells allocated at the frontier. -/
def alloc (n : ℕ) : ℕ := n + 1

/-- `time` is monotone. -/
theorem time_mono {n n' : ℕ} (h : n ≤ n') : time n ≤ time n' := by unfold time; omega

/-- `alloc` is monotone. -/
theorem alloc_mono {n n' : ℕ} (h : n ≤ n') : alloc n ≤ alloc n' := by unfold alloc; omega

/-- The pointer of entry `i`. -/
def cellVal (cp : List ℕ) (V Z : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  if cp.getD i 0 = 0 then Z else m (V + cp.getD i 0)

/-- The invariant of the loop after `j` rounds. -/
def Inv (y₀ : Data 12) (D : ℕ) (e : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  (∀ q : Fin 12, q ≠ t → q ≠ s → q ≠ ii → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (D + i) = e i) ∧ (∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = y₀.mem a)

/-- **One entry.** -/
theorem body_exec {w : ℕ} (y₀ : Data 12) {cp : List ℕ} {C V Z D n : ℕ} (hpcp : y₀.regs pcp = C)
    (hsrc : y₀.regs src = V) (hpz : y₀.regs pz = Z) (hvb : y₀.regs vb = D) (hone : y₀.regs one = 1)
    (hzero : y₀.regs zero = 0) (hcp : ∀ i < n, y₀.mem (C + i) = cp.getD i 0) (hC : C + n ≤ D)
    (haddr : ∀ i < n, V + cp.getD i 0 < D) (hfit : Fits w (D + n)) (y : Data 12)
    (hy : Inv y₀ D (cellVal cp V Z y₀.mem) (y.regs ii) y) (hlt : y.regs ii < n) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv y₀ D (cellVal cp V Z y₀.mem) (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pcp : y.regs pcp = C := by rw [hregs pcp (by decide) (by decide) (by decide), hpcp]
  have r_src : y.regs src = V := by rw [hregs src (by decide) (by decide) (by decide), hsrc]
  have r_pz : y.regs pz = Z := by rw [hregs pz (by decide) (by decide) (by decide), hpz]
  have r_vb : y.regs vb = D := by rw [hregs vb (by decide) (by decide) (by decide), hvb]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide), hone]
  have r_zero : y.regs zero = 0 := by rw [hregs zero (by decide) (by decide) (by decide), hzero]
  have ha := haddr i hlt
  have c₁ : y.mem (C + i) = cp.getD i 0 := by rw [hrest _ (by omega), hcp i hlt]
  have c₂ : y.mem (V + cp.getD i 0) = y₀.mem (V + cp.getD i 0) := hrest _ (by omega)
  have hf₁ : Fits w (C + i) := hfit.of_le (by omega)
  have hf₂ : Fits w (V + cp.getD i 0) := hfit.of_le (by omega)
  have hf₃ : Fits w (D + i) := hfit.of_le (by omega)
  have hf₄ : Fits w (i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := cellVal cp V Z y₀.mem) hpre hrest rfl
  unfold body
  by_cases hz : cp.getD i 0 = 0
  · have hv : cellVal cp V Z y₀.mem i = Z := by rw [cellVal, ite_eq_left hz]
    rw [hv] at hc' hr'
    wram_exec [r_pcp, hi, c₁, r_vb, r_zero, hz, r_pz, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
    wram_simp
    exact hregs q h₁ h₂ h₃
  · have hv : cellVal cp V Z y₀.mem i = y₀.mem (V + cp.getD i 0) := by rw [cellVal, ite_eq_right hz]
    rw [hv] at hc' hr'
    wram_exec [r_pcp, hi, c₁, r_vb, r_zero, hz, r_src, c₂, r_one]
    refine ⟨⟨fun q h₁ h₂ h₃ => ?_, hc', hr'⟩, by wram_simp⟩
    wram_simp
    exact hregs q h₁ h₂ h₃

/-- **`E_J v` on the word RAM.** For the column positions `iqsColPos cols i` (`i < n`) of a list `cols` of `r` entries
at `pcp`, a vector `v : Fin r → ℚ` at `src` (`VecAt`) and the rational `0` at `pz`, all below the frontier `f`, and `n`
in `nn`, the program writes the vector `placeFn cols v` of length `n` at `f` (`VecAt`; every pointer is a pointer of `v`
or the pointer of `0`), leaves `f` in `res` and advances the frontier to `f + alloc n`, within `time n` instructions.
Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {cols : List ℕ} {r n f : ℕ} {v : Fin r → ℚ}
    (hf : x.regs frontier = f) (hn : x.regs nn = n)
    (hcp : WordsAt x.mem (x.regs pcp) ((List.range n).map (iqsColPos cols)) f)
    (hv : VecAt w x.mem (x.regs src) v f) (hr : cols.length = r) (hz : RatAt w x.mem (x.regs pz) 0 f)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      VecAt w y.mem f (fun i : Fin n => placeFn cols v i) (y.regs frontier) ∧
      y.regs frontier = f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pcp = x.regs pcp ∧ y.regs src = x.regs src ∧ y.regs pz = x.regs pz ∧ y.regs nn = n := by
  obtain ⟨C, hC⟩ : ∃ p, x.regs pcp = p := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ p, x.regs src = p := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hC] at hcp ⊢
  rw [hV] at hv ⊢
  rw [hZ] at hz ⊢
  have hCf : C + n ≤ f := by have := hcp.1; simpa using this
  have hVf : V + r < f := hv.1
  have hal : alloc n = n + 1 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + n) := hfit.of_le (by omega)
  have hcpv : ∀ i < n, ((List.range n).map (iqsColPos cols)).getD i 0 = iqsColPos cols i := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀ii : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have y₀r : ∀ q : Fin 12, q ≠ one → q ≠ zero → q ≠ res → q ≠ vb → q ≠ frontier → q ≠ ii →
      y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆; subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀zero : y₀.regs zero = 0 := by subst hy₀; wram_simp
  have y₀res : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have y₀vb : y₀.regs vb = f + 1 := by subst hy₀; wram_simp [hf]
  have y₀fr : y₀.regs frontier = f + 1 + n := by subst hy₀; wram_simp [hf, hn]
  have y₀len : y₀.mem f = n := by subst hy₀; wram_simp [hf, hn]
  have y₀m : ∀ a, a ≠ f → y₀.mem a = x.mem a := by intro a ha; subst hy₀; wram_simp
  have y₀pcp : y₀.regs pcp = C := by
    rw [y₀r pcp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hC]
  have y₀src : y₀.regs src = V := by
    rw [y₀r src (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hV]
  have y₀pz : y₀.regs pz = Z := by
    rw [y₀r pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
  have y₀nn : y₀.regs nn = n := by
    rw [y₀r nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hn]
  have hcp₀ : ∀ i < n, y₀.mem (C + i) = ((List.range n).map (iqsColPos cols)).getD i 0 := fun i hi => by
    rw [y₀m _ (by omega)]; exact hcp.2 i (by simpa using hi)
  have haddr : ∀ i < n, V + ((List.range n).map (iqsColPos cols)).getD i 0 < f + 1 := fun i hi => by
    rw [hcpv i hi]; have := iqsColPos_le cols i; omega
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := 9) (body := body) (Inv y₀ (f + 1) (cellVal ((List.range n).map (iqsColPos cols)) V Z y₀.mem))
    (fun z hz => by rw [hz.1 nn (by decide) (by decide) (by decide), y₀nn])
    (body_exec y₀ y₀pcp y₀src y₀pz y₀vb y₀one y₀zero hcp₀ (by omega) haddr hf₂)
    (by omega) ⟨fun _ _ _ _ => rfl, fun i hi => by rw [y₀ii] at hi; omega, fun a _ => rfl⟩
  rw [y₀ii, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hfr : y.regs frontier = f + 1 + n := by rw [hregs frontier (by decide) (by decide) (by decide), y₀fr]
  have hmy : ∀ a < f, y.mem a = x.mem a := fun a ha => by rw [hrest a (by omega), y₀m a (by omega)]
  refine ⟨by unfold time; omega, by rw [hregs res (by decide) (by decide) (by decide), y₀res], ?_,
    by rw [hfr]; omega, hmy, by rw [hregs pcp (by decide) (by decide) (by decide), y₀pcp],
    by rw [hregs src (by decide) (by decide) (by decide), y₀src],
    by rw [hregs pz (by decide) (by decide) (by decide), y₀pz],
    by rw [hregs nn (by decide) (by decide) (by decide), y₀nn]⟩
  rw [hfr]
  refine ⟨by omega, by rw [hrest f (by omega), y₀len], fun i => ?_⟩
  rw [hpre i i.2, cellVal, hcpv i i.2]
  show RatAt w y.mem _ (placeFn cols v i) _
  unfold placeFn
  by_cases hm : (i : ℕ) ∈ cols
  · have hk : cols.idxOf (i : ℕ) < r := by rw [← hr]; exact List.idxOf_lt_length_of_mem hm
    rw [iqsColPos_of_mem hm, ite_eq_right (by omega), ite_eq_left hm, RatVec.vget, dite_eq_left hk,
      y₀m _ (by omega), show V + (cols.idxOf (i : ℕ) + 1) = V + 1 + (⟨_, hk⟩ : Fin r) from by simp; omega]
    exact ((hv.2.2 ⟨_, hk⟩).mono_mem hmy).mono (by omega)
  · rw [iqsColPos_of_not_mem hm, ite_eq_left rfl, ite_eq_right hm]
    exact (hz.mono_mem hmy).mono (by omega)

/-- **`E_J v` on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 12 → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {cols : List ℕ} {r n f : ℕ} {v : Fin r → ℚ} (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = n)
    (hcp : WordsAt x.mem (x.regs (g pcp)) ((List.range n).map (iqsColPos cols)) f)
    (hv : VecAt w x.mem (x.regs (g src)) v f) (hr : cols.length = r) (hz : RatAt w x.mem (x.regs (g pz)) 0 f)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧
      VecAt w y.mem f (fun i : Fin n => placeFn cols v i) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pcp) = x.regs (g pcp) ∧ y.regs (g src) = x.regs (g src) ∧ y.regs (g pz) = x.regs (g pz) ∧
      y.regs (g nn) = n ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hn hcp hv hr hz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end PlaceW

/-! ### `UnitW`: a vector with one given entry -/

namespace UnitW

/-- Input: the address of the rational `a` (preserved). -/
abbrev pa : Fin 10 := 0
/-- Input: the address of the rational `0` (preserved). -/
abbrev pz : Fin 10 := 1
/-- Input: the position `t` of `a` (preserved). -/
abbrev tt : Fin 10 := 2
/-- Input: the length `n` (preserved). -/
abbrev nn : Fin 10 := 3
/-- The frontier. -/
abbrev frontier : Fin 10 := 4
/-- Output: the address of the vector, the initial frontier. -/
abbrev res : Fin 10 := 5
/-- Constant one. -/
abbrev one : Fin 10 := 6
/-- The address `f + 1` of the pointer cells. -/
abbrev vb : Fin 10 := 7
/-- The loop index `i`. -/
abbrev ii : Fin 10 := 8
/-- Scratch. -/
abbrev s : Fin 10 := 9

/-- One entry: the pointer of `a` at `t`, the pointer of `0` elsewhere. -/
def body : Code .standard 10 := ram[ s ← vb + ii; if ii = tt then [ *s ← pa ] else [ *s ← pz ]; ii ← ii + one ]

/-- **The vector `a eₜ`** at the frontier: the length cell, then `body` for `i = 0, …, n - 1`. -/
def program : Code .standard 10 := ram[
  one ← #1; res ← frontier; *res ← nn; vb ← res + one; frontier ← vb + nn; ii ← #0;
  while ii < nn do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 7 * n + 8

/-- The cells allocated at the frontier. -/
def alloc (n : ℕ) : ℕ := n + 1

/-- `time` is monotone. -/
theorem time_mono {n n' : ℕ} (h : n ≤ n') : time n ≤ time n' := by unfold time; omega

/-- `alloc` is monotone. -/
theorem alloc_mono {n n' : ℕ} (h : n ≤ n') : alloc n ≤ alloc n' := by unfold alloc; omega

/-- The invariant of the loop after `j` rounds. -/
def Inv (y₀ : Data 10) (D A Z T : ℕ) (j : ℕ) (y : Data 10) : Prop :=
  (∀ q : Fin 10, q ≠ s → q ≠ ii → y.regs q = y₀.regs q) ∧
    (∀ i < j, y.mem (D + i) = if i = T then A else Z) ∧ (∀ a, ¬(D ≤ a ∧ a < D + j) → y.mem a = y₀.mem a)

/-- **One entry.** -/
theorem body_exec {w : ℕ} (y₀ : Data 10) {A Z T D n : ℕ} (hpa : y₀.regs pa = A) (hpz : y₀.regs pz = Z)
    (htt : y₀.regs tt = T) (hvb : y₀.regs vb = D) (hone : y₀.regs one = 1) (hfit : Fits w (D + n)) (y : Data 10)
    (hy : Inv y₀ D A Z T (y.regs ii) y) (hlt : y.regs ii < n) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv y₀ D A Z T (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pa : y.regs pa = A := by rw [hregs pa (by decide) (by decide), hpa]
  have r_pz : y.regs pz = Z := by rw [hregs pz (by decide) (by decide), hpz]
  have r_tt : y.regs tt = T := by rw [hregs tt (by decide) (by decide), htt]
  have r_vb : y.regs vb = D := by rw [hregs vb (by decide) (by decide), hvb]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide), hone]
  have hf₁ : Fits w (D + i) := hfit.of_le (by omega)
  have hf₂ : Fits w (i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => if i = T then A else Z) hpre hrest rfl
  unfold body
  by_cases hT : i = T
  · subst hT
    rw [ite_eq_left rfl] at hc' hr'
    wram_exec [r_vb, hi, r_tt, r_pa, r_one]
    refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
    wram_simp
    exact hregs q h₁ h₂
  · rw [ite_eq_right hT] at hc' hr'
    wram_exec [r_vb, hi, r_tt, hT, r_pz, r_one]
    refine ⟨⟨fun q h₁ h₂ => ?_, hc', hr'⟩, by wram_simp⟩
    wram_simp
    exact hregs q h₁ h₂

/-- **The vector `a eₜ` on the word RAM.** For rationals `a` at `pa` and `0` at `pz` below the frontier `f`, `t` in
`tt` and `n` in `nn`, the program writes the vector of length `n` with entry `a` at `t` and `0` elsewhere at `f`
(`VecAt`; the pointers are those of `a` and `0`), leaves `f` in `res` and advances the frontier to `f + alloc n`,
within `time n` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 10) {a : ℚ} {T n f : ℕ} (hf : x.regs frontier = f)
    (htt : x.regs tt = T) (hn : x.regs nn = n) (ha : RatAt w x.mem (x.regs pa) a f)
    (hz : RatAt w x.mem (x.regs pz) 0 f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      VecAt w y.mem f (fun i : Fin n => if (i : ℕ) = T then a else 0) (y.regs frontier) ∧
      y.regs frontier = f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs pz = x.regs pz ∧ y.regs tt = T ∧ y.regs nn = n := by
  obtain ⟨A, hA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hA] at ha ⊢
  rw [hZ] at hz ⊢
  have hal : alloc n = n + 1 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀ii : y₀.regs ii = 0 := by subst hy₀; wram_simp
  have y₀r : ∀ q : Fin 10, q ≠ one → q ≠ res → q ≠ vb → q ≠ frontier → q ≠ ii → y₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀res : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have y₀vb : y₀.regs vb = f + 1 := by subst hy₀; wram_simp [hf]
  have y₀fr : y₀.regs frontier = f + 1 + n := by subst hy₀; wram_simp [hf, hn]
  have y₀len : y₀.mem f = n := by subst hy₀; wram_simp [hf, hn]
  have y₀m : ∀ a, a ≠ f → y₀.mem a = x.mem a := by intro a ha; subst hy₀; wram_simp
  have y₀pa : y₀.regs pa = A := by rw [y₀r pa (by decide) (by decide) (by decide) (by decide) (by decide), hA]
  have y₀pz : y₀.regs pz = Z := by rw [y₀r pz (by decide) (by decide) (by decide) (by decide) (by decide), hZ]
  have y₀tt : y₀.regs tt = T := by rw [y₀r tt (by decide) (by decide) (by decide) (by decide) (by decide), htt]
  have y₀nn : y₀.regs nn = n := by rw [y₀r nn (by decide) (by decide) (by decide) (by decide) (by decide), hn]
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := 5) (body := body) (Inv y₀ (f + 1) A Z T)
    (fun z hz => by rw [hz.1 nn (by decide) (by decide), y₀nn])
    (body_exec y₀ y₀pa y₀pz y₀tt y₀vb y₀one hf₂)
    (by omega) ⟨fun _ _ _ => rfl, fun i hi => by rw [y₀ii] at hi; omega, fun a _ => rfl⟩
  rw [y₀ii, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hfr : y.regs frontier = f + 1 + n := by rw [hregs frontier (by decide) (by decide), y₀fr]
  have hmy : ∀ a < f, y.mem a = x.mem a := fun a ha => by rw [hrest a (by omega), y₀m a (by omega)]
  refine ⟨by unfold time; omega, by rw [hregs res (by decide) (by decide), y₀res], ?_,
    by rw [hfr]; omega, hmy, by rw [hregs pa (by decide) (by decide), y₀pa],
    by rw [hregs pz (by decide) (by decide), y₀pz], by rw [hregs tt (by decide) (by decide), y₀tt],
    by rw [hregs nn (by decide) (by decide), y₀nn]⟩
  rw [hfr]
  refine ⟨by omega, by rw [hrest f (by omega), y₀len], fun i => ?_⟩
  rw [hpre i i.2]
  show RatAt w y.mem _ (if (i : ℕ) = T then a else 0) _
  by_cases hT : (i : ℕ) = T
  · rw [ite_eq_left hT, ite_eq_left hT]
    exact (ha.mono_mem hmy).mono (by omega)
  · rw [ite_eq_right hT, ite_eq_right hT]
    exact (hz.mono_mem hmy).mono (by omega)

/-- **The vector `a eₜ` on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {a : ℚ}
    {T n f : ℕ} (hf : x.regs (g frontier) = f) (htt : x.regs (g tt) = T) (hn : x.regs (g nn) = n)
    (ha : RatAt w x.mem (x.regs (g pa)) a f) (hz : RatAt w x.mem (x.regs (g pz)) 0 f)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧
      VecAt w y.mem f (fun i : Fin n => if (i : ℕ) = T then a else 0) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pz) = x.regs (g pz) ∧ y.regs (g tt) = T ∧
      y.regs (g nn) = n ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf htt hn ha hz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end UnitW

end ShortestVectorLIP.WordRAM.IqsW
