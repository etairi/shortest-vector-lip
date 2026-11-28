import SingleExponentialLIP.WordRAM.Machine.AsmPhase2

/-!
# Lemma 18 on the word RAM: concatenation and duplicates of lists of vectors

Continuation of `AsmPhase2.lean` (the phases of the assembly of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the
paper is proved here.

* **`ConcatW cO`** (`ConcatW.exec`): the concatenation `ls.flatten` of a list of lists of vectors
  (`ArrAt (arrRep (vecRep k) 2) 1`: pieces as arrays after two header cells, so that pieces of
  unknown dimension are allowed) as `ArrAt (vecRep k) cO`, the second header cell holding `dimv`
  for `cO = 2`; the vectors are shared with the input (pointers copied, append-only chain).
  Used for the point sets `T.pts = ⨆_{y ∈ Y} P_y`, `T.pts'` and the pieces of the second call.
* **`DedupW`** (`DedupW.exec`): the list `L.dedup` of a list of vectors (`VecListAt`), by the
  duplicate flags of `Step4CoW.KeyFilterW` (`Step4CoW.dedupUpTo_length`), sharing the vectors.
  Used for the counts `|T.pts.dedup|`, `|T.pts'.dedup|` of the tests and for the new labels
  `(Y.map π₁).dedup`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-! ### Concatenation -/

namespace ConcatW

/-- Input: the list of pieces (preserved). -/
abbrev pa : Fin 30 := 10
/-- The first free address. -/
abbrev frontier : Fin 30 := 11
/-- Output: the address of the concatenation. -/
abbrev res : Fin 30 := 12
/-- Input: the value of the second header cell of the result (preserved). -/
abbrev dimv : Fin 30 := 13
/-- The header size of the output. -/
abbrev oo : Fin 30 := 14
/-- Constant one. -/
abbrev one : Fin 30 := 15
/-- Constant two. -/
abbrev two : Fin 30 := 16
/-- The number of pieces. -/
abbrev len : Fin 30 := 17
/-- The index of the piece. -/
abbrev ii : Fin 30 := 18
/-- The head of the chain. -/
abbrev hd : Fin 30 := 19
/-- The number of vectors so far. -/
abbrev cnt : Fin 30 := 20
/-- Scratch. -/
abbrev t : Fin 30 := 21
/-- Scratch. -/
abbrev s : Fin 30 := 22
/-- Scratch. -/
abbrev u : Fin 30 := 23
/-- The current piece. -/
abbrev pc : Fin 30 := 24
/-- Its length. -/
abbrev plen : Fin 30 := 25
/-- The index of the vector in the piece. -/
abbrev jj : Fin 30 := 26

/-- Bank register `ChainToArray.hd`. -/
abbrev aHd : Fin 30 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev aCnt : Fin 30 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev aFrontier : Fin 30 := 2

/-- The bank of `ChainToArray`. -/
abbrev bZ : Fin 10 → Fin 30 := natBank (by norm_num)

/-- One vector: its pointer pushed on the chain. -/
def inner : Code .standard 30 := ram[
  t ← pc + two; t ← t + jj; s ← *t;
  t ← frontier; *t ← s; u ← t + one; *u ← hd; hd ← t; frontier ← u + one; cnt ← cnt + one;
  jj ← jj + one ]

/-- One piece: its vectors. -/
def outer : Code .standard 30 := ram[
  t ← pa + one; t ← t + ii; pc ← *t; plen ← *pc; jj ← #0;
  while jj < plen do [ ⟪inner⟫ ];
  ii ← ii + one ]

/-- **The concatenation**: the vectors of all pieces on a chain, the header `[cnt, dimv]`, and
the array from the chain. -/
def program (cO : ℕ) : Code .standard 30 := ram[
  one ← #1; two ← #2; oo ← #cO; len ← *pa; hd ← #0; cnt ← #0; ii ← #0;
  while ii < len do [ ⟪outer⟫ ];
  res ← frontier; *res ← cnt; t ← res + one; *t ← dimv; frontier ← res + oo;
  aHd ← hd; aCnt ← cnt; aFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename bZ⟫;
  frontier ← aFrontier ]

/-- **The instruction bound** for `N` pieces with `M` vectors in all (also a bound on the cells
allocated). -/
def time (N M : ℕ) : ℕ := N * (13 * M + 10) + 10 * M + 30

/-- A piece has at most as many vectors as the concatenation. -/
theorem length_le_length_flatten {γ : Type*} {ls : List (List γ)} {i : ℕ} (hi : i < ls.length) :
    ls[i].length ≤ ls.flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨ls[i], List.getElem_mem hi, rfl⟩)

/-- The concatenation of the first `i + 1` pieces. -/
theorem flatten_take_succ {γ : Type*} {ls : List (List γ)} {i : ℕ} (hi : i < ls.length) :
    (ls.take (i + 1)).flatten = (ls.take i).flatten ++ ls[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatten_append,
    List.flatten_singleton]

/-- The concatenation of the first `i` pieces has at most as many vectors as all of them. -/
theorem length_flatten_take_le {γ : Type*} (ls : List (List γ)) (i : ℕ) :
    (ls.take i).flatten.length ≤ ls.flatten.length := by
  conv_rhs => rw [← List.take_append_drop i ls]
  rw [List.flatten_append, List.length_append]
  omega

/-- The vectors of the first `i` pieces and of the first `j` vectors of piece `i`. -/
def pre {k : ℕ} (ls : List (List (Vec k))) (i j : ℕ) (hi : i < ls.length) : List (Vec k) :=
  (ls.take i).flatten ++ ls[i].take j

/-- One more vector of the piece `i`. -/
theorem pre_succ {k : ℕ} {ls : List (List (Vec k))} {i j : ℕ} (hi : i < ls.length)
    (hj : j < ls[i].length) : pre ls i (j + 1) hi = pre ls i j hi ++ [ls[i][j]] := by
  unfold pre
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.append_assoc]

/-- No vector of the piece `i`. -/
theorem pre_zero {k : ℕ} {ls : List (List (Vec k))} {i : ℕ} (hi : i < ls.length) :
    pre ls i 0 hi = (ls.take i).flatten := by
  unfold pre
  rw [List.take_zero, List.append_nil]

/-- All vectors of the piece `i`. -/
theorem pre_length {k : ℕ} {ls : List (List (Vec k))} {i : ℕ} (hi : i < ls.length) :
    pre ls i ls[i].length hi = (ls.take (i + 1)).flatten := by
  unfold pre
  rw [List.take_length, flatten_take_succ hi]

/-- **The invariant of the inner loop** at the piece `i` after `j` vectors. -/
def IInv {k : ℕ} (w : ℕ) (x : Data 30) (cO : ℕ) (ls : List (List (Vec k))) (f P i : ℕ)
    (hi : i < ls.length) (j : ℕ) (y : Data 30) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs dimv = x.regs dimv ∧ y.regs oo = cO ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs len = ls.length ∧ y.regs ii = i ∧ y.regs pc = P ∧
    y.regs plen = ls[i].length ∧ y.regs cnt = (pre ls i j hi).length ∧
    y.regs frontier = f + 2 * (pre ls i j hi).length ∧ (∀ a < f, y.mem a = x.mem a) ∧
    ∃ v : ℕ → ℕ, DichotomyW.ChainAt y.mem (y.regs cnt) (y.regs hd) v (y.regs frontier) ∧
      ∀ (e : ℕ) (he : e < (pre ls i j hi).length), VecAt w x.mem (v e) (pre ls i j hi)[e] f

/-- **The invariant of the outer loop** after `i` pieces. -/
def OInv {k : ℕ} (w : ℕ) (x : Data 30) (cO : ℕ) (ls : List (List (Vec k))) (f i : ℕ)
    (y : Data 30) : Prop :=
  y.regs pa = x.regs pa ∧ y.regs dimv = x.regs dimv ∧ y.regs oo = cO ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs len = ls.length ∧ y.regs cnt = (ls.take i).flatten.length ∧
    y.regs frontier = f + 2 * (ls.take i).flatten.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
    ∃ v : ℕ → ℕ, DichotomyW.ChainAt y.mem (y.regs cnt) (y.regs hd) v (y.regs frontier) ∧
      ∀ (e : ℕ) (he : e < (ls.take i).flatten.length),
        VecAt w x.mem (v e) (ls.take i).flatten[e] f

/-- A pushed vector keeps the inner invariant. -/
theorem iinv_push {w k : ℕ} {x : Data 30} {cO : ℕ} {ls : List (List (Vec k))} {f P i : ℕ}
    (hi : i < ls.length) {j : ℕ} (hj : j < ls[i].length) {y y' : Data 30}
    (hy : IInv w x cO ls f P i hi j y) (hPv : VecAt w x.mem (x.mem (P + 2 + j)) ls[i][j] f)
    (r_pa : y'.regs pa = y.regs pa) (r_dimv : y'.regs dimv = y.regs dimv)
    (r_oo : y'.regs oo = y.regs oo) (r_one : y'.regs one = y.regs one)
    (r_two : y'.regs two = y.regs two) (r_len : y'.regs len = y.regs len)
    (r_ii : y'.regs ii = y.regs ii) (r_pc : y'.regs pc = y.regs pc)
    (r_plen : y'.regs plen = y.regs plen) (r_cnt : y'.regs cnt = y.regs cnt + 1)
    (r_fr : y'.regs frontier = y.regs frontier + 1 + 1) (r_hd : y'.regs hd = y.regs frontier)
    (c₀ : y'.mem (y.regs frontier) = x.mem (P + 2 + j))
    (c₁ : y'.mem (y.regs frontier + 1) = y.regs hd)
    (hmem : ∀ a < y.regs frontier, y'.mem a = y.mem a) :
    IInv w x cO ls f P i hi (j + 1) y' := by
  obtain ⟨g_pa, g_dimv, g_oo, g_one, g_two, g_len, g_ii, g_pc, g_plen, g_cnt, g_fr, g_mem, v,
    hcv, hent⟩ := hy
  have hL := pre_succ hi hj
  have hlenp : (pre ls i (j + 1) hi).length = (pre ls i j hi).length + 1 := by
    rw [hL, List.length_append, List.length_singleton]
  refine ⟨r_pa.trans g_pa, r_dimv.trans g_dimv, r_oo.trans g_oo, r_one.trans g_one,
    r_two.trans g_two, r_len.trans g_len, r_ii.trans g_ii, r_pc.trans g_pc, r_plen.trans g_plen,
    by rw [r_cnt, g_cnt, hlenp], by rw [r_fr, g_fr, hlenp]; ring,
    fun a ha => by rw [hmem a (by omega), g_mem a ha],
    Function.update v (pre ls i j hi).length (x.mem (P + 2 + j)), ?_, fun e he => ?_⟩
  · rw [r_cnt, r_hd, r_fr, g_cnt]
    exact DichotomyW.ChainAt.push (by rw [← g_cnt]; exact hcv) (le_refl _) hmem c₀ c₁ (by omega)
  · rw [hlenp] at he
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he' | he'
    · rw [Function.update_of_ne (Nat.ne_of_lt he')]
      have h₁ : (pre ls i (j + 1) hi)[e]'(by rw [hlenp]; omega) = (pre ls i j hi)[e] := by
        simp only [hL]
        exact List.getElem_append_left he'
      rw [h₁]; exact hent e he'
    · subst he'
      rw [Function.update_self]
      have h₁ : (pre ls i (j + 1) hi)[(pre ls i j hi).length]'(by rw [hlenp]; omega) =
          ls[i][j] := by
        simp only [hL]
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
      rw [h₁]
      exact hPv

set_option maxHeartbeats 2000000 in
/-- **One vector** of the piece `i`. -/
theorem inner_exec {w : ℕ} {k : ℕ} (x : Data 30) {cO : ℕ} {ls : List (List (Vec k))} {f P i : ℕ}
    (hi : i < ls.length) (hP : ArrAt (vecRep k) 2 w x.mem P ls[i] f)
    (hfit : Fits w (f + 3 * ls.flatten.length + 3)) (y : Data 30)
    (hy : IInv w x cO ls f P i hi (y.regs jj) y) (hlt : y.regs jj < ls[i].length) :
    ∃ y', ExecWithin w inner y y' 11 ∧ IInv w x cO ls f P i hi (y.regs jj + 1) y' ∧
      y'.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hInv := hy
  obtain ⟨g_pa, g_dimv, g_oo, g_one, g_two, g_len, g_ii, g_pc, g_plen, g_cnt, g_fr, g_mem, v,
    hcv, hent⟩ := hy
  obtain ⟨hP0, hP1, hP2, hP3⟩ := hP
  have hpreM : (pre ls i (j + 1) hi).length ≤ ls.flatten.length := by
    have h₁ : (pre ls i (j + 1) hi).length ≤ (ls.take (i + 1)).flatten.length := by
      rw [flatten_take_succ hi]
      unfold pre
      simp only [List.length_append, List.length_take]
      omega
    exact h₁.trans (length_flatten_take_le ls (i + 1))
  have hlenp : (pre ls i (j + 1) hi).length = (pre ls i j hi).length + 1 := by
    rw [pre_succ hi hlt, List.length_append, List.length_singleton]
  have hyv : y.mem (P + 2 + j) = x.mem (P + 2 + j) := g_mem _ (by omega)
  have f1 : Fits w (P + 2) := hfit.of_le (by omega)
  have f2 : Fits w (P + 2 + j) := hfit.of_le (by omega)
  have f3 : Fits w (f + 2 * (pre ls i j hi).length + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + 2 * (pre ls i j hi).length + 1 + 1) := hfit.of_le (by omega)
  have f5 : Fits w ((pre ls i j hi).length + 1) := hfit.of_le (by omega)
  have f6 : Fits w (j + 1) := hfit.of_le (by have := length_le_length_flatten hi; omega)
  unfold inner
  wram_exec [g_pc, g_two, hj, hyv, g_fr, g_one, g_cnt]
  refine ⟨iinv_push hi hlt hInv (hP3 j hlt) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun a ha => ?_), by wram_simp⟩
  all_goals wram_simp [g_fr, g_cnt]

set_option maxHeartbeats 2000000 in
/-- **One piece.** -/
theorem outer_exec {w : ℕ} {k : ℕ} (x : Data 30) {cO : ℕ} {ls : List (List (Vec k))} {f : ℕ}
    (hl : ArrAt (arrRep (vecRep k) 2) 1 w x.mem (x.regs pa) ls f)
    (hfit : Fits w (f + 3 * ls.flatten.length + 3)) (y : Data 30)
    (hy : OInv w x cO ls f (y.regs ii) y) (hlt : y.regs ii < ls.length) :
    ∃ y', ExecWithin w outer y y' (13 * ls.flatten.length + 8) ∧
      OInv w x cO ls f (y.regs ii + 1) y' ∧ y'.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pa, g_dimv, g_oo, g_one, g_two, g_len, g_cnt, g_fr, g_mem, v, hcv, hent⟩ := hy
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at hl g_pa
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hl
  obtain ⟨P, hPdef⟩ : ∃ p, x.mem (PA + 1 + i) = p := ⟨_, rfl⟩
  have hPi : ArrAt (vecRep k) 2 w x.mem P ls[i] f := by rw [← hPdef]; exact hl3 i hlt
  have hyP : y.mem (PA + 1 + i) = P := by rw [g_mem _ (by omega), hPdef]
  have hyPl : y.mem P = ls[i].length := by rw [g_mem _ hPi.1, hPi.2.2.1]
  have hlM := length_le_length_flatten hlt
  have f1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PA + 1 + i) := hfit.of_le (by omega)
  have f3 : Fits w (i + 1) := hfit.of_le (by
    have : i < ls.length := hlt
    have h₁ : PA + 1 + ls.length ≤ f := hl1
    omega)
  unfold outer
  wram_exec [g_pa, g_one, hi, hyP, hyPl]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁j : x₁.regs jj = 0 := by subst hx₁; wram_simp
  have hI₀ : IInv w x cO ls f P i hlt (x₁.regs jj) x₁ := by
    rw [hx₁j]
    have hp0 : pre ls i 0 hlt = (ls.take i).flatten := pre_zero hlt
    unfold IInv
    rw [hp0]
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, v, ?_, hent⟩
    · wram_simp; rw [g_pa, hPA]
    · wram_simp; exact g_dimv
    · wram_simp; exact g_oo
    · wram_simp; exact g_one
    · wram_simp; exact g_two
    · wram_simp; exact g_len
    · wram_simp; exact hi
    · wram_simp
    · wram_simp
    · wram_simp; exact g_cnt
    · wram_simp; exact g_fr
    · wram_simp; exact g_mem a ha
    · wram_simp; exact hcv
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := jj) (limit := plen)
    (N := ls[i].length) (body := inner) (IInv w x cO ls f P i hlt)
    (fun y hy => hy.2.2.2.2.2.2.2.2.1) (inner_exec x hlt hPi hfit) (by omega) hI₀
  rw [hx₁j, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g₂pa, g₂dimv, g₂oo, g₂one, g₂two, g₂len, g₂ii, -, -, g₂cnt, g₂fr, g₂mem, v₂, hcv₂,
    hent₂⟩ := hPy
  have hpf : pre ls i ls[i].length hlt = (ls.take (i + 1)).flatten := pre_length hlt
  rw [hpf] at g₂cnt g₂fr hent₂
  have fi : Fits w (i + 1) := f3
  wram_exec [g₂ii, g₂one]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, v₂, ?_, hent₂⟩,
    by wram_simp [g₂ii]⟩
  · wram_simp; exact g₂pa
  · wram_simp; exact g₂dimv
  · wram_simp; exact g₂oo
  · wram_simp; exact g₂one
  · wram_simp; exact g₂two
  · wram_simp; exact g₂len
  · wram_simp; exact g₂cnt
  · wram_simp; exact g₂fr
  · wram_simp; exact g₂mem a ha
  · wram_simp; exact hcv₂

end ConcatW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
