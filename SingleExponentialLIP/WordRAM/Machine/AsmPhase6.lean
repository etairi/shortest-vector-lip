import SingleExponentialLIP.WordRAM.Machine.AsmPhase

/-!
# Lemma 18 on the word RAM: prepending and pairing arrays

Continuation of `AsmPhase.lean` (the phases of the assembly of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the
paper is proved here.

* **`ConsW`** (`ConsW.exec`): `a :: l` from an array `l` (`ArrAt R 1`) and a pointer to `a`, as a
  fresh array (the pending maps `keysY`, `keysZ` gain a map at the relabeling and at the first
  calls).
* **`ZipW oA oB`** (`ZipW.exec`): `la.zip lb` for two arrays of equal length (`ArrAt RA oA`,
  `ArrAt RB oB`), as an array of two-cell records (`pairRep RA RB`) (the slices of the first calls
  as key filters, the label pairs `(y, g y)` of the leaf).

Both copy pointers only (no call), within `O(|l|)` instructions.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-! ### Prepending an entry -/

namespace ConsW

/-- Input: the array (preserved). -/
abbrev pl : Fin 12 := 0
/-- Input: the pointer of the new entry (preserved). -/
abbrev pq : Fin 12 := 1
/-- The first free address. -/
abbrev frontier : Fin 12 := 2
/-- Output: the address of the new array. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- Constant two. -/
abbrev two : Fin 12 := 5
/-- The length of the array. -/
abbrev len : Fin 12 := 6
/-- The loop index. -/
abbrev ii : Fin 12 := 7
/-- Scratch. -/
abbrev t : Fin 12 := 8
/-- Scratch. -/
abbrev s : Fin 12 := 9

/-- One entry copied. -/
def body : Code .standard 12 := ram[
  t ← pl + one; t ← t + ii; s ← *t; t ← res + two; t ← t + ii; *t ← s; ii ← ii + one ]

/-- **Prepending**: the header `[|l| + 1, →a]` at the frontier, then the pointers of `l`. -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; len ← *pl; res ← frontier; t ← len + one; *res ← t; t ← res + one;
  *t ← pq; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  t ← res + two; frontier ← t + len ]

/-- The instruction bound (also a bound on the cells). -/
def time (N : ℕ) : ℕ := 10 * N + 20

/-- The invariant of the loop after `i` entries. -/
def Inv {α : Type*} (x : Data 12) (l : List α) (f PL : ℕ) (i : ℕ) (y : Data 12) : Prop :=
  y.regs pl = x.regs pl ∧ y.regs pq = x.regs pq ∧ y.regs frontier = f ∧ y.regs res = f ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs len = l.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
    y.mem f = l.length + 1 ∧ y.mem (f + 1) = x.regs pq ∧
    ∀ j < i, y.mem (f + 2 + j) = x.mem (PL + 1 + j)

set_option maxHeartbeats 1000000 in
/-- **One entry.** -/
theorem body_exec {α : Type*} {w : ℕ} (x : Data 12) {l : List α} {f PL : ℕ}
    (hPLx : x.regs pl = PL) (hPL : PL + 1 + l.length ≤ f) (hfit : Fits w (f + time l.length))
    (y : Data 12) (hy : Inv x l f PL (y.regs ii) y) (hlt : y.regs ii < l.length) :
    ∃ y', ExecWithin w body y y' 7 ∧ Inv x l f PL (y.regs ii + 1) y' ∧
      y'.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pl, g_pq, g_fr, g_res, g_one, g_two, g_len, g_mem, c₀, c₁, hcp⟩ := hy
  have htm : time l.length = 10 * l.length + 20 := rfl
  have hyv : y.mem (PL + 1 + i) = x.mem (PL + 1 + i) := g_mem _ (by omega)
  have f1 : Fits w (PL + 1) := hfit.of_le (by omega)
  have f2 : Fits w (PL + 1 + i) := hfit.of_le (by omega)
  have f3 : Fits w (f + 2) := hfit.of_le (by omega)
  have f4 : Fits w (f + 2 + i) := hfit.of_le (by omega)
  have f5 : Fits w (i + 1) := hfit.of_le (by omega)
  have g_pl' : y.regs pl = PL := g_pl.trans hPLx
  unfold body
  wram_exec [g_pl', g_one, hi, hyv, g_res, g_two]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, fun j hj => ?_⟩, by wram_simp⟩
  · wram_simp; exact g_pl
  · wram_simp; exact g_pq
  · wram_simp; exact g_fr
  · wram_simp; exact g_res
  · wram_simp; exact g_one
  · wram_simp; exact g_two
  · wram_simp; exact g_len
  · wram_simp; exact g_mem a ha
  · wram_simp; exact c₀
  · wram_simp; exact c₁
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · wram_simp; exact hcp j hj'
    · wram_simp

set_option maxHeartbeats 1000000 in
/-- **Prepending on the word RAM.** For an array `l` at `pl` (`ArrAt R 1`) and `a` at `pq`
(`R.At`), below the frontier `f`, with `f + time |l|` fitting a word, the program writes
`a :: l` (`ArrAt R 1`) at `res = f`, within `time |l|` instructions; in the shape `CitedRun`
(`pl`, `pq` preserved). -/
theorem exec {α : Type*} {R : MemRep α} {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {l : List α} {a : α}
    {f : ℕ} (hf : x.regs frontier = f) (hl : ArrAt R 1 w x.mem (x.regs pl) l f)
    (hq : R.At w x.mem (x.regs pq) a f) (hfit : Fits w (f + time l.length)) :
    CitedRun w program x frontier [pl, pq] f (time l.length) fun y =>
      ArrAt R 1 w y.mem (y.regs res) (a :: l) (y.regs frontier) ∧ y.regs res = f := by
  obtain ⟨PL, hPLx⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  have hl' := hl
  rw [hPLx] at hl'
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hl'
  have htm : time l.length = 10 * l.length + 20 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have f1 : Fits w (l.length + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 2) := hfit.of_le (by omega)
  have f4 : Fits w (f + 2 + l.length) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPLx, hl2, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : Inv x l f PL (x₀.regs ii) x₀ := by
    rw [hx₀i]
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, fun j hj => absurd hj (by omega)⟩
    all_goals wram_simp [hf]
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := l.length) (body := body) (Inv x l f PL) (fun y hy => hy.2.2.2.2.2.2.1)
    (body_exec x hPLx hl1 hfit) (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pl, g_pq, g_fr, g_res, g_one, g_two, g_len, g_mem, c₀, c₁, hcp⟩ := hPy
  wram_exec [g_res, g_two, g_len]
  have hArr : ArrAt R 1 w y₂.mem f (a :: l) (f + 2 + l.length) := by
    refine ⟨by omega, by simp only [List.length_cons]; omega, by rw [c₀, List.length_cons],
      fun i hi => ?_⟩
    rcases i with _ | j
    · rw [show f + 1 + 0 = f + 1 by omega, c₁]
      exact R.mono (R.mono_mem hq g_mem) (by omega)
    · have hj : j < l.length := by simp only [List.length_cons] at hi; omega
      rw [show f + 1 + (j + 1) = f + 2 + j by omega, hcp j hj, List.getElem_cons_succ]
      exact R.mono (R.mono_mem (hl3 j hj) g_mem) (by omega)
  refine ⟨⟨?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact g_mem a ha, fun q hq => ?_⟩
  · wram_simp; rw [g_res]; exact hArr
  · wram_simp; exact g_res
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp; exact g_pl
    · wram_simp; exact g_pq

end ConsW

/-! ### Pairing two arrays -/

namespace ZipW

/-- Input: the first array (preserved). -/
abbrev pa : Fin 16 := 0
/-- Input: the second array (preserved). -/
abbrev pb : Fin 16 := 1
/-- The first free address. -/
abbrev frontier : Fin 16 := 2
/-- Output: the address of the array of pairs. -/
abbrev res : Fin 16 := 3
/-- Constant one. -/
abbrev one : Fin 16 := 4
/-- Constant two. -/
abbrev two : Fin 16 := 5
/-- The header size of the first array. -/
abbrev oa : Fin 16 := 6
/-- The header size of the second array. -/
abbrev ob : Fin 16 := 7
/-- The length. -/
abbrev len : Fin 16 := 8
/-- The loop index. -/
abbrev ii : Fin 16 := 9
/-- The address of the next record. -/
abbrev rec : Fin 16 := 10
/-- Scratch. -/
abbrev t : Fin 16 := 11
/-- Scratch. -/
abbrev s : Fin 16 := 12
/-- Scratch. -/
abbrev u : Fin 16 := 13

/-- One pair: the record `[→a_i, →b_i]` and its pointer in the array. -/
def body : Code .standard 16 := ram[
  t ← pa + oa; t ← t + ii; s ← *t; *rec ← s;
  t ← pb + ob; t ← t + ii; s ← *t; u ← rec + one; *u ← s;
  t ← res + one; t ← t + ii; *t ← rec;
  rec ← rec + two; ii ← ii + one ]

/-- **Pairing**: the array `[N, …]` at the frontier, the records after it. -/
def program (cA cB : ℕ) : Code .standard 16 := ram[
  one ← #1; two ← #2; oa ← #cA; ob ← #cB; len ← *pa; res ← frontier; *res ← len;
  rec ← res + one; rec ← rec + len; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  frontier ← rec ]

/-- The instruction bound (also a bound on the cells). -/
def time (N : ℕ) : ℕ := 16 * N + 20

/-- The invariant of the loop after `i` pairs. -/
def Inv (x : Data 16) (cA cB N f PA PB : ℕ) (i : ℕ) (y : Data 16) : Prop :=
  y.regs pa = PA ∧ y.regs pb = PB ∧ y.regs frontier = f ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs oa = cA ∧ y.regs ob = cB ∧ y.regs len = N ∧
    y.regs rec = f + 1 + N + 2 * i ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.mem f = N ∧
    ∀ j < i, y.mem (f + 1 + j) = f + 1 + N + 2 * j ∧
      y.mem (f + 1 + N + 2 * j) = x.mem (PA + cA + j) ∧
      y.mem (f + 1 + N + 2 * j + 1) = x.mem (PB + cB + j)

set_option maxHeartbeats 2000000 in
/-- **One pair.** -/
theorem body_exec {w : ℕ} (x : Data 16) {cA cB N f PA PB : ℕ}
    (hPA : PA + cA + N ≤ f) (hPB : PB + cB + N ≤ f) (hfit : Fits w (f + time N)) (y : Data 16)
    (hy : Inv x cA cB N f PA PB (y.regs ii) y) (hlt : y.regs ii < N) :
    ∃ y', ExecWithin w body y y' 14 ∧ Inv x cA cB N f PA PB (y.regs ii + 1) y' ∧
      y'.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_pa, g_pb, g_fr, g_res, g_one, g_two, g_oa, g_ob, g_len, g_rec, g_mem, c₀, hcp⟩ := hy
  have htm : time N = 16 * N + 20 := rfl
  have hya : y.mem (PA + cA + i) = x.mem (PA + cA + i) := g_mem _ (by omega)
  have hyb : y.mem (PB + cB + i) = x.mem (PB + cB + i) := g_mem _ (by omega)
  have f1 : Fits w (PA + cA) := hfit.of_le (by omega)
  have f2 : Fits w (PA + cA + i) := hfit.of_le (by omega)
  have f3 : Fits w (PB + cB) := hfit.of_le (by omega)
  have f4 : Fits w (PB + cB + i) := hfit.of_le (by omega)
  have f5 : Fits w (f + 1 + N + 2 * i + 1) := hfit.of_le (by omega)
  have f6 : Fits w (f + 1) := hfit.of_le (by omega)
  have f7 : Fits w (f + 1 + i) := hfit.of_le (by omega)
  have f8 : Fits w (f + 1 + N + 2 * i + 2) := hfit.of_le (by omega)
  have f9 : Fits w (i + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pa, g_oa, hi, hya, g_rec, g_pb, g_ob, hyb, g_one, g_res, g_two]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, fun j hj => ?_⟩,
    by wram_simp⟩
  · wram_simp; exact g_pa
  · wram_simp; exact g_pb
  · wram_simp; exact g_fr
  · wram_simp; exact g_res
  · wram_simp; exact g_one
  · wram_simp; exact g_two
  · wram_simp; exact g_oa
  · wram_simp; exact g_ob
  · wram_simp; exact g_len
  · wram_simp; omega
  · wram_simp; exact g_mem a ha
  · wram_simp; exact c₀
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · obtain ⟨e₁, e₂, e₃⟩ := hcp j hj'
      refine ⟨?_, ?_, ?_⟩
      · wram_simp; exact e₁
      · wram_simp; exact e₂
      · wram_simp; exact e₃
    · refine ⟨?_, ?_, ?_⟩
      all_goals wram_simp

set_option maxHeartbeats 2000000 in
/-- **Pairing on the word RAM.** For arrays `la` at `pa` (`ArrAt RA cA`) and `lb` at `pb`
(`ArrAt RB cB`) of equal length, below the frontier `f`, with `f + time |la|` fitting a word and
`cA, cB ≤ 2`, the program writes `la.zip lb` (`ArrAt (pairRep RA RB) 1`) at `res = f`, within
`time |la|` instructions; in the shape `CitedRun` (`pa`, `pb` preserved). -/
theorem exec {α β : Type*} {RA : MemRep α} {RB : MemRep β} {w : ℕ} (hw : 2 ≤ w) (x : Data 16)
    (cA cB : ℕ) (hcA : cA ≤ 2) (hcB : cB ≤ 2) {la : List α} {lb : List β} {f : ℕ}
    (hlen : la.length = lb.length) (hf : x.regs frontier = f)
    (ha : ArrAt RA cA w x.mem (x.regs pa) la f) (hb : ArrAt RB cB w x.mem (x.regs pb) lb f)
    (hfit : Fits w (f + time la.length)) :
    CitedRun w (program cA cB) x frontier [pa, pb] f (time la.length) fun y =>
      ArrAt (pairRep RA RB) 1 w y.mem (y.regs res) (la.zip lb) (y.regs frontier) ∧
        y.regs res = f := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  have ha' := ha
  have hb' := hb
  rw [hPA] at ha'
  rw [hPB] at hb'
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha'
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb'
  have htm : time la.length = 16 * la.length + 20 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hcAf : Fits w cA := (fits_self w).of_le (by omega)
  have hcBf : Fits w cB := (fits_self w).of_le (by omega)
  have f1 : Fits w (f + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1 + la.length) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPA, ha2, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI₀ : Inv x cA cB la.length f PA PB (x₀.regs ii) x₀ := by
    rw [hx₀i]
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_,
      fun j hj => absurd hj (by omega)⟩
    all_goals wram_simp [hPA, hPB, hf]
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := la.length) (body := body) (Inv x cA cB la.length f PA PB)
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec x (by omega) (by rw [hlen]; omega) hfit) (by omega) hI₀
  rw [hx₀i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pa, g_pb, g_fr, g_res, g_one, g_two, g_oa, g_ob, g_len, g_rec, g_mem, c₀, hcp⟩ := hPy
  wram_exec [g_rec]
  have hzl : (la.zip lb).length = la.length := by rw [List.length_zip, hlen, Nat.min_self]
  have hArr : ArrAt (pairRep RA RB) 1 w y₂.mem f (la.zip lb) (f + 1 + la.length + 2 * la.length) := by
    refine ⟨by omega, by rw [hzl]; omega, by rw [c₀, hzl], fun j hj => ?_⟩
    have hj' : j < la.length := by rw [← hzl]; exact hj
    have hjb : j < lb.length := by rw [← hlen]; exact hj'
    obtain ⟨e₁, e₂, e₃⟩ := hcp j hj'
    rw [e₁]
    refine ⟨by omega, ?_, ?_⟩
    · rw [e₂, List.getElem_zip]
      exact RA.mono (RA.mono_mem (ha3 j hj') g_mem) (by omega)
    · rw [e₃, List.getElem_zip]
      exact RB.mono (RB.mono_mem (hb3 j hjb) g_mem) (by omega)
  refine ⟨⟨?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact g_mem a ha, fun q hq => ?_⟩
  · wram_simp; rw [g_res]; exact hArr
  · wram_simp; exact g_res
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · wram_simp; rw [g_pa, hPA]
    · wram_simp; rw [g_pb, hPB]

end ZipW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
