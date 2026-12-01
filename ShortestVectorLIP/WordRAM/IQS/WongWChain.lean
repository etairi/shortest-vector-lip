import ShortestVectorLIP.WordRAM.IQS.Data

/-!
# [IQS18] on the word RAM: chains of records and lists of vectors

The rank increment of [IQS18] Thm. 5.1 ([IQS17] Algorithm 2, `incrementRank`) builds lists of vectors one vector at a
time, each vector the output of a subroutine (a preimage `pre A₀ w`, a product `Aᵢ v`), and keeps the members of the
second Wong sequence for the backward selection. A subroutine writes its output at the frontier and may read any cell
below its own frontier, so a pointer to an output may not be stored in a cell allocated before the call (the output
could read that cell). This module provides the storage that respects this rule: **chains**. Each new pointer is stored
in a fresh record of two cells at the frontier, together with the address of the previous record. It proves no
numbered lemma of the paper.

* `ChainOf P mem q xs f`: a chain of records at `q`, newest first: the record at `q` holds a pointer to a
  representation (`P`) of the first element of `xs` and the address of the record of the rest. `ChainOf.push` adds a
  record at the frontier; `ChainOf.mono_mem`, `ChainOf.mono` are the frame lemmas. `FVecP` and `FListP` are the
  predicates of vectors (`FVecAt`) and of lists of vectors (`FVecListAt`) over enumerated types.
* `ChainListW` (12 registers): the list of vectors `L` (`FVecListAt`) from a chain of the pointers of its vectors (newest
  first, so the chain holds `L.reverse`): the header `|L|, card α` at the frontier and the pointers in order. Only
  pointers are copied; `time l = 8 l + 12`, `alloc l = l + 2`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Chains of records -/

section Chain

variable {σ : Type*}

/-- **A chain of records** at `q`, newest first: for `xs = x :: xs'`, the cell `q` holds a pointer to a representation
`P` of `x`, and the cell `q + 1` the address of the chain of `xs'`; all cells below `f`. -/
def ChainOf (P : (ℕ → ℕ) → ℕ → σ → ℕ → Prop) (mem : ℕ → ℕ) : ℕ → List σ → ℕ → Prop
  | _, [], _ => True
  | q, x :: xs, f => q + 1 < f ∧ P mem (mem q) x f ∧ ChainOf P mem (mem (q + 1)) xs f

variable {P : (ℕ → ℕ) → ℕ → σ → ℕ → Prop}

/-- The empty chain. -/
theorem ChainOf.nil {mem : ℕ → ℕ} {q f : ℕ} : ChainOf P mem q [] f := trivial

/-- The record of the first element of a chain. -/
theorem ChainOf.cons_iff {mem : ℕ → ℕ} {q f : ℕ} {x : σ} {xs : List σ} :
    ChainOf P mem q (x :: xs) f ↔ q + 1 < f ∧ P mem (mem q) x f ∧ ChainOf P mem (mem (q + 1)) xs f :=
  Iff.rfl

/-- **Frame.** A chain stays valid when memory below its bound is unchanged, if its elements do. -/
theorem ChainOf.mono_mem (hP : ∀ (m m' : ℕ → ℕ) (p : ℕ) (x : σ) (f : ℕ), P m p x f → (∀ a < f, m' a = m a) →
      P m' p x f) {mem mem' : ℕ → ℕ} :
    ∀ {q : ℕ} {xs : List σ} {f : ℕ}, ChainOf P mem q xs f → (∀ a < f, mem' a = mem a) → ChainOf P mem' q xs f
  | _, [], _, _, _ => trivial
  | q, x :: xs, f, ⟨hq, hx, hr⟩, hm =>
    ⟨hq, by rw [hm q (show q < f by omega)]; exact hP _ _ _ _ _ hx hm,
      by rw [hm (q + 1) hq]; exact ChainOf.mono_mem hP hr hm⟩

/-- Raising the bound keeps a chain valid, if it keeps its elements valid. -/
theorem ChainOf.mono (hP : ∀ (m : ℕ → ℕ) (p : ℕ) (x : σ) (f f' : ℕ), P m p x f → f ≤ f' → P m p x f')
    {mem : ℕ → ℕ} : ∀ {q : ℕ} {xs : List σ} {f f' : ℕ}, ChainOf P mem q xs f → f ≤ f' → ChainOf P mem q xs f'
  | _, [], _, _, _, _ => trivial
  | q, x :: xs, f, f', ⟨hq, hx, hr⟩, hf =>
    ⟨show q + 1 < f' by omega, hP _ _ _ _ _ hx hf, ChainOf.mono hP hr hf⟩

/-- **A new record at the frontier**: writing the pointer `r` of a representation of `x` at `F` and the address `q` of
a chain below `F` at `F + 1` gives the chain of `x :: xs` at `F`. -/
theorem ChainOf.push (hPm : ∀ (m m' : ℕ → ℕ) (p : ℕ) (x : σ) (f : ℕ), P m p x f → (∀ a < f, m' a = m a) →
      P m' p x f) (hPf : ∀ (m : ℕ → ℕ) (p : ℕ) (x : σ) (f f' : ℕ), P m p x f → f ≤ f' → P m p x f')
    {mem : ℕ → ℕ} {q F r : ℕ} {x : σ} {xs : List σ} (h : ChainOf P mem q xs F) (hx : P mem r x F) :
    ChainOf P (Function.update (Function.update mem F r) (F + 1) q) F (x :: xs) (F + 2) := by
  have hm : ∀ a < F, Function.update (Function.update mem F r) (F + 1) q a = mem a := fun a ha => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨by omega, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_self]
    exact hPf _ _ _ _ _ (hPm _ _ _ _ _ hx hm) (by omega)
  · rw [Function.update_self]
    exact ChainOf.mono hPf (ChainOf.mono_mem hPm h hm) (by omega)

/-- The record of the element `e` of a chain: its address `q'`, with `q' + 1` below the bound, the representation of
`xs[e]` at the pointer in `q'`, and the chain of the rest at the address in `q' + 1`. -/
theorem ChainOf.drop_succ {mem : ℕ → ℕ} {f : ℕ} :
    ∀ {q : ℕ} {xs : List σ} {e : ℕ}, ChainOf P mem q (xs.drop e) f → (he : e < xs.length) →
      q + 1 < f ∧ P mem (mem q) xs[e] f ∧ ChainOf P mem (mem (q + 1)) (xs.drop (e + 1)) f := by
  intro q xs e h he
  rw [List.drop_eq_getElem_cons he] at h
  exact h

end Chain

section Preds

variable {w : ℕ} {α : Type*} [FinEnum α]

/-- `FVecAt` as a predicate of the memory, the address, the vector and the bound (the elements of a chain of vectors). -/
abbrev FVecP (w : ℕ) {α : Type*} [FinEnum α] (mem : ℕ → ℕ) (p : ℕ) (v : α → ℚ) (f : ℕ) : Prop :=
  FVecAt w mem p v f

/-- `FVecListAt` as a predicate of the memory, the address, the list and the bound (the elements of a chain of lists). -/
abbrev FListP (w : ℕ) {α : Type*} [FinEnum α] (mem : ℕ → ℕ) (p : ℕ) (L : List (α → ℚ)) (f : ℕ) : Prop :=
  FVecListAt w mem p L f

/-- Frame for `FVecP`. -/
theorem fVecP_mono_mem {m m' : ℕ → ℕ} {p : ℕ} {v : α → ℚ} {f : ℕ} (h : FVecP w m p v f)
    (hm : ∀ a < f, m' a = m a) : FVecP w m' p v f :=
  FVecAt.mono_mem h hm

/-- Raising the bound for `FVecP`. -/
theorem fVecP_mono {m : ℕ → ℕ} {p : ℕ} {v : α → ℚ} {f f' : ℕ} (h : FVecP w m p v f) (hf : f ≤ f') :
    FVecP w m p v f' :=
  FVecAt.mono h hf

/-- Frame for `FListP`. -/
theorem fListP_mono_mem {m m' : ℕ → ℕ} {p : ℕ} {L : List (α → ℚ)} {f : ℕ} (h : FListP w m p L f)
    (hm : ∀ a < f, m' a = m a) : FListP w m' p L f :=
  FVecListAt.mono_mem h hm

/-- Raising the bound for `FListP`. -/
theorem fListP_mono {m : ℕ → ℕ} {p : ℕ} {L : List (α → ℚ)} {f f' : ℕ} (h : FListP w m p L f) (hf : f ≤ f') :
    FListP w m p L f' :=
  FVecListAt.mono h hf

/-- **Frame for chains of vectors.** -/
theorem ChainOf.mono_mem_vec {m m' : ℕ → ℕ} {q f : ℕ} {xs : List (α → ℚ)} (h : ChainOf (FVecP w) m q xs f)
    (hm : ∀ a < f, m' a = m a) : ChainOf (FVecP w) m' q xs f :=
  ChainOf.mono_mem (P := FVecP w) (fun _ _ _ _ _ h hm => fVecP_mono_mem h hm) h hm

/-- Raising the bound of a chain of vectors. -/
theorem ChainOf.mono_vec {m : ℕ → ℕ} {q f f' : ℕ} {xs : List (α → ℚ)} (h : ChainOf (FVecP w) m q xs f)
    (hf : f ≤ f') : ChainOf (FVecP w) m q xs f' :=
  ChainOf.mono (P := FVecP w) (fun _ _ _ _ _ h hf => fVecP_mono h hf) h hf

/-- **A new record in a chain of vectors.** -/
theorem ChainOf.push_vec {m : ℕ → ℕ} {q F r : ℕ} {v : α → ℚ} {xs : List (α → ℚ)}
    (h : ChainOf (FVecP w) m q xs F) (hv : FVecAt w m r v F) :
    ChainOf (FVecP w) (Function.update (Function.update m F r) (F + 1) q) F (v :: xs) (F + 2) :=
  ChainOf.push (P := FVecP w) (fun _ _ _ _ _ h hm => fVecP_mono_mem h hm) (fun _ _ _ _ _ h hf => fVecP_mono h hf) h hv

/-- **Frame for chains of lists.** -/
theorem ChainOf.mono_mem_list {m m' : ℕ → ℕ} {q f : ℕ} {xs : List (List (α → ℚ))}
    (h : ChainOf (FListP w) m q xs f) (hm : ∀ a < f, m' a = m a) : ChainOf (FListP w) m' q xs f :=
  ChainOf.mono_mem (P := FListP w) (fun _ _ _ _ _ h hm => fListP_mono_mem h hm) h hm

/-- Raising the bound of a chain of lists. -/
theorem ChainOf.mono_list {m : ℕ → ℕ} {q f f' : ℕ} {xs : List (List (α → ℚ))} (h : ChainOf (FListP w) m q xs f)
    (hf : f ≤ f') : ChainOf (FListP w) m q xs f' :=
  ChainOf.mono (P := FListP w) (fun _ _ _ _ _ h hf => fListP_mono h hf) h hf

/-- **A new record in a chain of lists.** -/
theorem ChainOf.push_list {m : ℕ → ℕ} {q F r : ℕ} {L : List (α → ℚ)} {xs : List (List (α → ℚ))}
    (h : ChainOf (FListP w) m q xs F) (hL : FVecListAt w m r L F) :
    ChainOf (FListP w) (Function.update (Function.update m F r) (F + 1) q) F (L :: xs) (F + 2) :=
  ChainOf.push (P := FListP w) (fun _ _ _ _ _ h hm => fListP_mono_mem h hm) (fun _ _ _ _ _ h hf => fListP_mono h hf) h hL

end Preds

/-! ### `ChainListW`: the list of the vectors of a chain -/

namespace ChainListW

/-- Input: the address of the chain (preserved). -/
abbrev hd : Fin 12 := 0
/-- Input: the number `n` of vectors (preserved). -/
abbrev nn : Fin 12 := 1
/-- Input: the length `card α` of the vectors, for the header (preserved). -/
abbrev kk : Fin 12 := 2
/-- The frontier. -/
abbrev frontier : Fin 12 := 3
/-- Output: the address of the list, the initial frontier. -/
abbrev res : Fin 12 := 4
/-- Constant one. -/
abbrev one : Fin 12 := 5
/-- Constant two. -/
abbrev two : Fin 12 := 6
/-- The current record. -/
abbrev cur : Fin 12 := 7
/-- The cell written next, plus one. -/
abbrev pos : Fin 12 := 8
/-- The loop index. -/
abbrev ee : Fin 12 := 9
/-- Scratch. -/
abbrev t : Fin 12 := 10
/-- Scratch. -/
abbrev s : Fin 12 := 11

/-- One record: its pointer into the cell before `pos`, then the previous record. -/
def body : Code .standard 12 := ram[
  pos ← pos - one; s ← *cur; *pos ← s; t ← cur + one; cur ← *t; ee ← ee + one ]

/-- **The list of a chain**: the header `n, card α` at the frontier `f`, the frontier moved to `f + 2 + n`, then the
records from the newest, their pointers written from the cell `f + 1 + n` down to `f + 2`. -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← nn; t ← res + one; *t ← kk;
  pos ← res + two; frontier ← pos + nn; pos ← frontier; cur ← hd; ee ← #0;
  while ee < nn do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := 8 * n + 13

/-- The cells allocated at the frontier. -/
def alloc (n : ℕ) : ℕ := n + 2

/-- `time` is monotone. -/
theorem time_mono {n n' : ℕ} (h : n ≤ n') : time n ≤ time n' := by unfold time; omega

/-- `alloc` is monotone. -/
theorem alloc_mono {n n' : ℕ} (h : n ≤ n') : alloc n ≤ alloc n' := by unfold alloc; omega

variable {α : Type*} [FinEnum α]

/-- The invariant of the loop after `e` records, from the data `y₀` at its start (input frontier `f`, list base
`B = f + 2`): the registers other than the scratch, the position `B + n - e`, the cells `B + (n - 1 - e')` (`e' < e`)
holding pointers to the vectors `xs[e']`, the chain of the rest at `cur`, and the memory below `B`. -/
def Inv (w : ℕ) (y₀ : Data 12) (xs : List (α → ℚ)) (f : ℕ) (e : ℕ) (y : Data 12) : Prop :=
  (∀ q : Fin 12, q ≠ pos → q ≠ s → q ≠ t → q ≠ cur → q ≠ ee → y.regs q = y₀.regs q) ∧
    y.regs pos = f + 2 + xs.length - e ∧
    (∀ (e' : ℕ) (he : e' < e) (he' : e' < xs.length),
      FVecAt w y.mem (y.mem (f + 2 + (xs.length - 1 - e'))) xs[e'] f) ∧
    ChainOf (FVecP w) y.mem (y.regs cur) (xs.drop e) f ∧
    (∀ a < f + 2, y.mem a = y₀.mem a)

/-- **One record.** -/
theorem body_exec {w : ℕ} (y₀ : Data 12) {xs : List (α → ℚ)} {f : ℕ} (hone : y₀.regs one = 1)
    (hfit : Fits w (f + 2 + xs.length)) (y : Data 12) (hy : Inv w y₀ xs f (y.regs ee) y)
    (hlt : y.regs ee < xs.length) :
    ∃ z, ExecWithin w body y z 6 ∧ Inv w y₀ xs f (y.regs ee + 1) z ∧ z.regs ee = y.regs ee + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hpos, hcells, hch, hlow⟩ := hy
  obtain ⟨C, hC⟩ : ∃ c, y.regs cur = c := ⟨_, rfl⟩
  rw [hC] at hch
  obtain ⟨hCf, hx, hrest⟩ := ChainOf.drop_succ hch hlt
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have hf₁ : Fits w (f + 2 + xs.length - e - 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (C + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (e + 1) := hfit.of_le (by omega)
  have hpos' : f + 2 + xs.length - e - 1 = f + 2 + (xs.length - 1 - e) := by omega
  unfold body
  wram_exec [hpos, r_one, hC, he]
  have hm : ∀ a < f, Function.update y.mem (f + 2 + xs.length - e - 1) (y.mem C) a = y.mem a := fun a ha =>
    Function.update_of_ne (by omega) _ _
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, ?_, fun e' he₁ he₂ => ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp
    exact hregs q h₁ h₂ h₃ h₄ h₅
  · wram_simp
    omega
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 he₁ with h | h
    · rw [Data.write_mem_of_ne (show f + 2 + (xs.length - 1 - e') ≠ f + 2 + xs.length - e - 1 by omega),
        Data.set_mem_apply, Data.set_mem_apply]
      exact (hcells e' h he₂).mono_mem hm
    · subst h
      rw [← hpos', Data.write_mem_self]
      exact hx.mono_mem hm
  · wram_simp
    exact hrest.mono_mem_vec hm
  · wram_simp
    exact hlow a ha

/-- **The list of the vectors of a chain on the word RAM.** For a chain at `hd` (below the frontier `f`) of the pointers
of the vectors of `L`, newest first (`ChainOf (FVecP w) _ _ L.reverse f`), `|L|` in `nn` and `card α` in `kk`, the
program writes `L` (`FVecListAt`: the header and the pointers, in order) at `f`, leaves `f` in `res` and moves the
frontier to `f + alloc |L|`, within `time |L|` instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {L : List (α → ℚ)} {f : ℕ} (hf : x.regs frontier = f)
    (hnn : x.regs nn = L.length) (hkk : x.regs kk = FinEnum.card α)
    (hch : ChainOf (FVecP w) x.mem (x.regs hd) L.reverse f) (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w program x y (time L.length) ∧ FVecListAt w y.mem (y.regs res) L (y.regs frontier) ∧
      y.regs res = f ∧ y.regs frontier = f + alloc L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs hd = x.regs hd ∧ y.regs nn = L.length ∧ y.regs kk = FinEnum.card α := by
  obtain ⟨H, hH⟩ : ∃ h, x.regs hd = h := ⟨_, rfl⟩
  rw [hH] at hch ⊢
  set n := L.length with hn
  have hal : alloc n = n + 2 := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hnn, hkk, hH]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀ee : y₀.regs ee = 0 := by subst hy₀; wram_simp
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀res : y₀.regs res = f := by subst hy₀; wram_simp [hf]
  have y₀fr : y₀.regs frontier = f + 2 + n := by subst hy₀; wram_simp [hf, hnn]
  have y₀pos : y₀.regs pos = f + 2 + n := by subst hy₀; wram_simp [hf, hnn]
  have y₀cur : y₀.regs cur = H := by subst hy₀; wram_simp [hH]
  have y₀nn : y₀.regs nn = n := by subst hy₀; wram_simp [hnn]
  have y₀kk : y₀.regs kk = FinEnum.card α := by subst hy₀; wram_simp [hkk]
  have y₀hd : y₀.regs hd = H := by subst hy₀; wram_simp [hH]
  have y₀m0 : y₀.mem f = n := by subst hy₀; wram_simp [hf, hnn]
  have y₀m1 : y₀.mem (f + 1) = FinEnum.card α := by subst hy₀; wram_simp [hf, hkk]
  have y₀m : ∀ a < f, y₀.mem a = x.mem a := by
    intro a ha; subst hy₀; wram_simp
  have hch₀ : ChainOf (FVecP w) y₀.mem H L.reverse f := hch.mono_mem_vec y₀m
  have hlen : L.reverse.length = n := List.length_reverse
  obtain ⟨y, hrun, ⟨hregs, hpos, hcells, -, hlow⟩, -⟩ := ExecWithin.loop_count (index := ee) (limit := nn) (N := n)
    (T := 6) (body := body) (Inv w y₀ L.reverse f)
    (fun z hz => by rw [hz.1 nn (by decide) (by decide) (by decide) (by decide) (by decide), y₀nn])
    (fun z hz hlt => body_exec y₀ y₀one (by rw [hlen]; exact hf₃) z hz (by rw [hlen]; exact hlt))
    (by omega) ⟨fun _ _ _ _ _ _ => rfl, by rw [y₀pos, y₀ee, hlen]; rfl,
      fun e' he _ => by rw [y₀ee] at he; omega, by rw [y₀cur, y₀ee]; exact hch₀, fun _ _ => rfl⟩
  rw [y₀ee, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hfr : y.regs frontier = f + 2 + n := by
    rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide), y₀fr]
  have hres : y.regs res = f := by
    rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide), y₀res]
  refine ⟨by unfold time; omega, ?_, hres, by rw [hfr]; omega, fun a ha => by rw [hlow a (by omega), y₀m a ha],
    by rw [hregs hd (by decide) (by decide) (by decide) (by decide) (by decide), y₀hd],
    by rw [hregs nn (by decide) (by decide) (by decide) (by decide) (by decide), y₀nn],
    by rw [hregs kk (by decide) (by decide) (by decide) (by decide) (by decide), y₀kk]⟩
  rw [hres, hfr]
  refine ⟨by omega, by rw [hlow f (by omega), y₀m0], by rw [hlow (f + 1) (by omega), y₀m1], fun j => ?_⟩
  have hj := j.2
  have he' : n - 1 - (j : ℕ) < L.reverse.length := by omega
  have hc := hcells (n - 1 - j) (by omega) he'
  rw [hlen, show n - 1 - (n - 1 - (j : ℕ)) = j by omega, List.getElem_reverse] at hc
  rw [show f + 2 + (j : ℕ) = f + 2 + j from rfl]
  have e₂ : L[L.length - 1 - (n - 1 - (j : ℕ))]'(by omega) = L.get j := by
    rw [List.get_eq_getElem]
    congr 1
    omega
  rw [e₂] at hc
  exact RatVec.vecAt_mono hc (by omega)

/-- **The list of a chain on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {L : List (α → ℚ)} {f : ℕ} (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = L.length)
    (hkk : x.regs (g kk) = FinEnum.card α) (hch : ChainOf (FVecP w) x.mem (x.regs (g hd)) L.reverse f)
    (hfit : Fits w (f + alloc L.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length) ∧
      FVecListAt w y.mem (y.regs (g res)) L (y.regs (g frontier)) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + alloc L.length ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g hd) = x.regs (g hd) ∧
      y.regs (g nn) = L.length ∧ y.regs (g kk) = FinEnum.card α ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hnn hkk hch hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ChainListW

end ShortestVectorLIP.WordRAM.IqsW
