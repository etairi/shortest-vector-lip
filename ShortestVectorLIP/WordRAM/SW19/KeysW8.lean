import ShortestVectorLIP.WordRAM.SW19.KeysW7

/-!
# [SW19] on the word RAM: the transitions of the serialization (M9, W2, part 8)

Word-RAM code for the two transitions of the coroutine `SerCo.co O N` (`WordRAM/SW19/KeysW7.lean`)
of the serialization `ser O`, as a `GTransitionCode` for the generic driver
(`WordRAM/Machine/GDriver.lean`). It proves no numbered statement of [SW19] or of the paper.

## Representations (`serRep N`, `stateRep N`)

* requests and arguments: stored objects (`HFObjAt`); answers: word lists (`WordListAt`); the
  environment is trivial;
* a suspended state `(X, j, acc)` at `p`: the cells `[→X, j, →acc]` (`SerStateAt`), with `acc` a
  list of word lists (`WordListListAt`).

## The transitions (`32 + CosetKeyW.rC C` registers; `CosetKeyW C`, `ConcatW`, `SortDedupW` and
`ArrayCopy` in the bank `32 + j`; interface `pa 0, pb 1, env 2, beta 3, half 4, frontier 5,
res 6`)

* `startCode C` (`SerCo.start`): a vertex `v` gives the word list `[0, 1, v]`; a coset gives the
  framed key (`CosetKeyW`, then `ConcatW` with the tag `1`); an empty tuple or set gives `[t, 0]`;
  otherwise the first entry is requested, with the empty list of answers.
* `resumeCode C` (`SerCo.resume`): the answers are extended by the new answer (a fresh array);
  the next entry is requested, or the node is finished: `ConcatW` with the tag `2` for a tuple,
  `SortDedupW` then `ConcatW` with the tag `3` for a set.

Every record and array is written at the frontier; the only oracle calls are inside `CosetKeyW`,
before anything is written by the transition.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

/-! ### Representations -/

section Reps

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- Raising the bound keeps a stored object valid. -/
theorem hfObjAt_mono_bound {p f f' : ℕ} {X : HFObj N} (h : HFObjAt w m p X f) (hf : f ≤ f') :
    HFObjAt w m p X f' := by
  induction h with
  | vertex v hp htag hv => exact .vertex v (by omega) htag hv
  | coset ρ S hp htag hρ hS => exact .coset ρ S (by omega) htag (hρ.mono hf) (hS.mono hf)
  | tuple l hp htag hlen _ ih => exact .tuple l (by omega) htag hlen fun i hi => ih i hi hf
  | set l hp htag hlen _ ih => exact .set l (by omega) htag hlen fun i hi => ih i hi hf

/-- Word lists as a memory representation. -/
def wordListRep : MemRep (List ℕ) :=
  ⟨WordListAt, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- Stored objects as a memory representation. -/
def hfObjRep (N : ℕ) : MemRep (HFObj N) :=
  ⟨fun w m p X f => HFObjAt w m p X f, fun h hm => h.mono_mem hm,
    fun h hf => hfObjAt_mono_bound h hf⟩

/-- The trivial environment. -/
def unitRep : MemRep Unit :=
  ⟨fun _ _ _ _ _ => True, fun h _ => h, fun h _ => h⟩

/-- **The representations of the serialization**: objects, word lists, no environment. -/
def serRep (N : ℕ) : GCoRep (HFObj N) (List ℕ) :=
  ⟨hfObjRep N, wordListRep, unitRep⟩

/-- **A suspended state** `(X, j, acc)` at `p`: the cells `[→X, j, →acc]`, below `f` (and the
index `j` below `f`, so that `j + 1` fits a word). -/
def SerStateAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (s : SerCo.St N) (f : ℕ) : Prop :=
  p + 2 < f ∧ HFObjAt w m (m p) s.1 f ∧ m (p + 1) = s.2.1 ∧
    WordListListAt w m (m (p + 2)) s.2.2 f ∧ s.2.1 < f

/-- **Frame.** A state stays valid when memory below `f` is unchanged. -/
theorem SerStateAt.mono_mem {p f : ℕ} {s : SerCo.St N} (h : SerStateAt w m p s f)
    (hm : ∀ a < f, m' a = m a) : SerStateAt w m' p s f := by
  obtain ⟨hp, hX, hj, hacc, hjf⟩ := h
  refine ⟨hp, ?_, by rw [hm _ (by omega), hj], ?_, hjf⟩
  · rw [hm p (by omega)]; exact hX.mono_mem hm
  · rw [hm (p + 2) hp]; exact hacc.mono_mem hm

/-- Raising the bound keeps a state valid. -/
theorem SerStateAt.mono {p f f' : ℕ} {s : SerCo.St N} (h : SerStateAt w m p s f) (hf : f ≤ f') :
    SerStateAt w m p s f' :=
  ⟨by have := h.1; omega, hfObjAt_mono_bound h.2.1 hf, h.2.2.1, h.2.2.2.1.mono hf,
    by have := h.2.2.2.2; omega⟩

/-- States as a memory representation. -/
def stateRep (N : ℕ) : MemRep (SerCo.St N) :=
  ⟨SerStateAt, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

end Reps

/-! ### The registers of the transitions -/

namespace SerTrans

variable {O : MembershipOracle}

/-- The number of registers. -/
abbrev rT (C : MembershipCode O) : ℕ := 32 + CosetKeyW.rC C

/-- The bank of `CosetKeyW C`: register `j` is register `32 + j`. -/
def kbank (C : MembershipCode O) : Fin (CosetKeyW.rC C) → Fin (rT C) := Fin.natAdd 32

/-- The bank of `CosetKeyW C` is injective. -/
theorem kbank_injective (C : MembershipCode O) : (kbank C).Injective :=
  Fin.natAdd_injective _ 32

/-- The bank of a routine with at most `48` registers: register `j` is register `32 + j`. -/
def sbank (C : MembershipCode O) {k : ℕ} (hk : k ≤ 48) (j : Fin k) : Fin (rT C) :=
  ⟨32 + j.val, by have := j.2; unfold rT CosetKeyW.rC LevelsW.rL; omega⟩

/-- The small banks are injective. -/
theorem sbank_injective (C : MembershipCode O) {k : ℕ} (hk : k ≤ 48) : (sbank C hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [sbank] at this
  exact Fin.ext (by omega)

/-- The bank of `CosetKeyW C` avoids the own registers. -/
theorem kbank_ne (C : MembershipCode O) (j : Fin (CosetKeyW.rC C)) (q : Fin (rT C))
    (hq : q.val < 32) : kbank C j ≠ q := by
  intro e
  have := congrArg Fin.val e
  simp only [kbank, Fin.natAdd] at this
  omega

/-- The small banks avoid the own registers. -/
theorem sbank_ne (C : MembershipCode O) {k : ℕ} (hk : k ≤ 48) (j : Fin k) (q : Fin (rT C))
    (hq : q.val < 32) : sbank C hk j ≠ q := by
  intro e
  have := congrArg Fin.val e
  simp only [sbank] at this
  omega

section Regs

variable {C : MembershipCode O}

/-- Input: the request (start) or the state (resume). -/
abbrev pa : Fin (rT C) := ⟨0, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Input (resume): the answer. -/
abbrev pb : Fin (rT C) := ⟨1, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The environment (unused; preserved). -/
abbrev env : Fin (rT C) := ⟨2, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (rT C) := ⟨3, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (rT C) := ⟨4, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The frontier. -/
abbrev frontier : Fin (rT C) := ⟨5, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Output: the outcome record. -/
abbrev res : Fin (rT C) := ⟨6, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The tag of the node. -/
abbrev tg : Fin (rT C) := ⟨7, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- A length. -/
abbrev n : Fin (rT C) := ⟨8, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The node of a state. -/
abbrev xx : Fin (rT C) := ⟨9, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The index of a state. -/
abbrev jj : Fin (rT C) := ⟨10, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The answers of a state. -/
abbrev acc : Fin (rT C) := ⟨11, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The new answers. -/
abbrev nacc : Fin (rT C) := ⟨12, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The entry requested. -/
abbrev ch : Fin (rT C) := ⟨13, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The word list of the answer. -/
abbrev wl : Fin (rT C) := ⟨14, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The outcome record. -/
abbrev rec : Fin (rT C) := ⟨15, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The new state. -/
abbrev st : Fin (rT C) := ⟨16, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Address scratch. -/
abbrev a : Fin (rT C) := ⟨17, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Value scratch. -/
abbrev v : Fin (rT C) := ⟨18, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Constant one. -/
abbrev one : Fin (rT C) := ⟨19, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Constant two. -/
abbrev two : Fin (rT C) := ⟨20, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Constant three. -/
abbrev three : Fin (rT C) := ⟨21, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Constant zero. -/
abbrev zero : Fin (rT C) := ⟨22, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The index of the next entry. -/
abbrev j1 : Fin (rT C) := ⟨23, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Pointer scratch. -/
abbrev t : Fin (rT C) := ⟨24, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- The one-entry list of the key. -/
abbrev arr : Fin (rT C) := ⟨25, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `CosetKeyW.pc`. -/
abbrev kpc : Fin (rT C) := ⟨32, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `CosetKeyW.beta`. -/
abbrev kbeta : Fin (rT C) := ⟨33, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `CosetKeyW.half`. -/
abbrev khalf : Fin (rT C) := ⟨34, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `CosetKeyW.frontier`. -/
abbrev kfr : Fin (rT C) := ⟨35, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `CosetKeyW.res`. -/
abbrev kres : Fin (rT C) := ⟨36, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `ConcatW.pq`. -/
abbrev cpq : Fin (rT C) := ⟨40, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `ConcatW.tg`. -/
abbrev ctg : Fin (rT C) := ⟨41, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `ConcatW.frontier`. -/
abbrev cfr : Fin (rT C) := ⟨42, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `ConcatW.res`. -/
abbrev cres : Fin (rT C) := ⟨43, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `SortDedupW.pq`. -/
abbrev spq : Fin (rT C) := ⟨64, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `SortDedupW.frontier`. -/
abbrev sfr : Fin (rT C) := ⟨65, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register `SortDedupW.res`. -/
abbrev sres : Fin (rT C) := ⟨66, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register: the source of `ArrayCopy`. -/
abbrev asrc : Fin (rT C) := ⟨32, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register: the destination of `ArrayCopy`. -/
abbrev adst : Fin (rT C) := ⟨33, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩
/-- Bank register: the length of `ArrayCopy`. -/
abbrev alen : Fin (rT C) := ⟨34, by unfold rT CosetKeyW.rC LevelsW.rL; omega⟩

end Regs

/-! ### The start transition -/

/-- **The start transition** (`SerCo.start`). -/
def startCode (C : MembershipCode O) : Code .standard (rT C) := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0; tg ← *pa;
  if tg < two then [
    if tg = zero then [
      a ← pa + one; v ← *a;
      wl ← frontier; *wl ← three; a ← wl + one; *a ← zero; a ← a + one; *a ← one; a ← a + one;
      *a ← v; frontier ← a + one ]
    else [
      kpc ← pa; kbeta ← beta; khalf ← half; kfr ← frontier;
      ⟪(CosetKeyW.program C).rename (kbank C)⟫;
      t ← kres; frontier ← kfr;
      arr ← frontier; *arr ← one; a ← arr + one; *a ← t;
      cpq ← arr; ctg ← one; cfr ← a + one;
      ⟪ConcatW.program.rename (sbank C (by norm_num))⟫;
      wl ← cres; frontier ← cfr ];
    rec ← frontier; *rec ← one; a ← rec + one; *a ← wl; frontier ← a + one ]
  else [
    a ← pa + one; n ← *a;
    if zero < n then [
      a ← a + one; ch ← *a;
      nacc ← frontier; *nacc ← zero;
      st ← nacc + one; *st ← pa; a ← st + one; *a ← zero; a ← a + one; *a ← nacc;
      rec ← a + one; *rec ← zero; a ← rec + one; *a ← ch; a ← a + one; *a ← st;
      frontier ← a + one ]
    else [
      wl ← frontier; *wl ← two; a ← wl + one; *a ← tg; a ← a + one; *a ← zero;
      rec ← a + one; *rec ← one; a ← rec + one; *a ← wl; frontier ← a + one ] ];
  res ← rec ]

/-- The bound on the length of a key (`length_cosetKey_le`). -/
def keyBound (N : ℕ) : ℕ := N * N * N + N + 1

/-- **The instruction bound of the start transition** (it also bounds the cells allocated). -/
def startTime (C : MembershipCode O) {N : ℕ} : HFObj N → ℕ
  | .coset _ S => CosetKeyW.time C N S.length + CosetKeyW.alloc C N S.length +
      ConcatW.time 1 (keyBound N) + ConcatW.alloc (keyBound N) + 40
  | _ => 30

/-- Moving a word list to an equal address in a memory agreeing below its bound. -/
theorem wordListAt_transfer {w : ℕ} {m m' : ℕ → ℕ} {p p' f f' : ℕ} {l : List ℕ}
    (h : WordListAt w m p l f) (hp : p' = p) (hm : ∀ c < f, m' c = m c) (hf : f ≤ f') :
    WordListAt w m' p' l f' := by
  subst hp; exact (h.mono_mem hm).mono hf

/-- Moving a list of word lists to an equal address in a memory agreeing below its bound. -/
theorem wordListListAt_transfer {w : ℕ} {m m' : ℕ → ℕ} {p p' f f' : ℕ} {L : List (List ℕ)}
    (h : WordListListAt w m p L f) (hp : p' = p) (hm : ∀ c < f, m' c = m c) (hf : f ≤ f') :
    WordListListAt w m' p' L f' := by
  subst hp; exact (h.mono_mem hm).mono hf

/-- Moving a stored object to an equal address in a memory agreeing below its bound. -/
theorem hfObjAt_transfer {w : ℕ} {m m' : ℕ → ℕ} {N p p' f f' : ℕ} {X : HFObj N}
    (h : HFObjAt w m p X f) (hp : p' = p) (hm : ∀ c < f, m' c = m c) (hf : f ≤ f') :
    HFObjAt w m' p' X f' := by
  subst hp; exact hfObjAt_mono_bound (h.mono_mem hm) hf

/-- Finish a small goal about the data reached: simplify the reads of registers and memory, then
close it by `simp` or `omega`. -/
macro "keysw_fin" : tactic => `(tactic| first
  | (wram_simp <;> simp [Function.update_apply, Keys.frame] <;> omega)
  | ((wram_simp <;> simp [Function.update_apply, Keys.frame]); done)
  | (wram_simp <;> omega)
  | (wram_simp; done)
  | (simp [Function.update_apply, Keys.frame] <;> omega)
  | (simp [Function.update_apply, Keys.frame]; done)
  | omega)

/-- Read memory below every cell written since some data: resolve the registers, then drop the
writes one at a time (each address shown to differ by `omega`). -/
macro "keysw_below" : tactic => `(tactic| ((try wram_simp) <;>
  (try simp only [Data.set_mem, Data.write_mem]) <;>
  (repeat rw [Function.update_of_ne (by omega)])))

/-! #### The start transition, case by case -/

section StartFacts

variable (O) {N : ℕ}

/-- The start transition at a vertex. -/
theorem start_vertex (v : Fin N) : SerCo.start O (.vertex v) = .done (Keys.frame 0 [(v : ℕ)]) :=
  rfl

/-- The start transition at a coset. -/
theorem start_coset (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) :
    SerCo.start O (.coset ρ S) = .done (Keys.frame 1 (cosetKey O (ρ, S))) :=
  rfl

/-- The start transition at an empty tuple. -/
theorem start_tuple_nil : SerCo.start O (.tuple ([] : List (HFObj N))) = .done (Keys.frame 2 []) :=
  rfl

/-- The start transition at an empty set. -/
theorem start_set_nil : SerCo.start O (.set ([] : List (HFObj N))) = .done (Keys.frame 3 []) :=
  rfl

/-- The start transition at a nonempty tuple. -/
theorem start_tuple_cons (Y : HFObj N) (l : List (HFObj N)) :
    SerCo.start O (.tuple (Y :: l)) = .call Y (.tuple (Y :: l), 0, []) :=
  rfl

/-- The start transition at a nonempty set. -/
theorem start_set_cons (Y : HFObj N) (l : List (HFObj N)) :
    SerCo.start O (.set (Y :: l)) = .call Y (.set (Y :: l), 0, []) :=
  rfl

end StartFacts

set_option maxHeartbeats 1600000 in
/-- **The start transition on the word RAM** (the contract `GTransitionCode.exec_start`). -/
theorem start_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (rT C)) {N f : ℕ}
    {X : HFObj N} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hX : HFObjAt w x.mem (x.regs pa) X f)
    (hfit : Fits w (f + startTime C X)) :
    CitedRun w (startCode C) x frontier [env, beta, half] f (startTime C X)
      fun y => GYieldAt (serRep N) (stateRep N) w y.mem (y.regs res) (SerCo.start O X)
        (y.regs frontier) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  rw [hP] at hX
  have hPf := hfObjAt_lt hX
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have f3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have f1 : Fits w 1 := f2.of_le (by omega)
  unfold CitedRun startCode
  apply WP.exists_execWithin
  cases hX with
  | vertex v hp htag hv =>
    have hst : startTime C (.vertex v) = 30 := rfl
    rw [hst] at hfit ⊢
    have hvN := v.2
    have f4 : Fits w (P + 1) := hfit.of_le (by omega)
    have f5 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
    have h02 : (0 : ℕ) < 2 := by norm_num
    wram_exec [hP, htag, hv, hf, h02]
    rw [start_vertex]
    refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, by keysw_fin,
      fun c hc => by keysw_fin, ?_⟩
    · show WordListAt w _ _ _ _
      refine ⟨by keysw_fin, by keysw_fin, fun i hi => ?_⟩
      simp only [Keys.frame, List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ | i
      · keysw_fin
      · keysw_fin
      · keysw_fin
      · omega
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> keysw_fin
  | coset ρ S hp htag hρ hS =>
    have hst : startTime C (.coset ρ S) = CosetKeyW.time C N S.length +
        CosetKeyW.alloc C N S.length + ConcatW.time 1 (keyBound N) +
        ConcatW.alloc (keyBound N) + 40 := rfl
    rw [hst] at hfit ⊢
    have h12 : (1 : ℕ) < 2 := by norm_num
    have h10 : ¬(1 : ℕ) = 0 := by norm_num
    wram_exec [hP, htag, h12, h10, hf, hbeta, hhalf]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have g₁ : ∀ q : Fin (rT C), q.val < 32 → x₁.regs q = x.regs q ∨ q = one ∨ q = two ∨
        q = three ∨ q = zero ∨ q = tg := by
      intro q hq
      by_cases h₁ : q = one; · exact Or.inr (Or.inl h₁)
      by_cases h₂ : q = two; · exact Or.inr (Or.inr (Or.inl h₂))
      by_cases h₃ : q = three; · exact Or.inr (Or.inr (Or.inr (Or.inl h₃)))
      by_cases h₄ : q = zero; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₄))))
      by_cases h₅ : q = tg; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₅))))
      left
      have n₁ : q ≠ kpc := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
      have n₂ : q ≠ kbeta := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
      have n₃ : q ≠ khalf := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
      have n₄ : q ≠ kfr := Fin.ne_of_val_ne (by show q.val ≠ 35; omega)
      subst hx₁; wram_simp
    have hc : SW19W.LCosetAt w x₁.mem (x₁.regs kpc) (ρ, S) f := by
      rw [em₁]
      have : x₁.regs kpc = P := by subst hx₁; wram_simp [hP]
      rw [this]
      exact ⟨hp, htag, hρ, hS⟩
    have hfitK : Fits w (f + CosetKeyW.alloc C N S.length) := hfit.of_le (by omega)
    wram_call (CosetKeyW.exec C hw (x₁.comap (kbank C)) (N := N) (f := f) (Cs := (ρ, S))
        (by show x₁.regs kfr = f; subst hx₁; wram_simp [hf])
        (by show x₁.regs kbeta = radix w; subst hx₁; wram_simp [hbeta])
        (by show x₁.regs khalf = w / 2; subst hx₁; wram_simp [hhalf]) hc hfitK)
      renamed (kbank_injective C) with y₂ ⟨⟨hK₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
    obtain ⟨K, hKv⟩ : ∃ v, y₂.regs kres = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs kfr = v := ⟨_, rfl⟩
    have hK₂' : WordListAt w y₂.mem K (cosetKey O (ρ, S)) F₂ := by rw [← hKv, ← hF₂]; exact hK₂
    have hfK : f ≤ K := by rw [← hKv]; exact hlo₂
    have hhi₂' : F₂ ≤ f + CosetKeyW.alloc C N S.length := by rw [← hF₂]; exact hhi₂
    have k₂ : ∀ q : Fin (rT C), q.val < 32 → y₂.regs q = x₁.regs q :=
      fun q hq => hout₂ q fun r => kbank_ne C r q hq
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hx₁; wram_simp
    have hKlen : (cosetKey O (ρ, S)).length ≤ keyBound N := length_cosetKey_le O (ρ, S)
    have hKF := hK₂'.1
    have f6 : Fits w (F₂ + 1) := hfit.of_le (by omega)
    have f7 : Fits w (F₂ + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hKv, hF₂, y₂one]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = Function.update (Function.update y₂.mem F₂ 1) (F₂ + 1) K := by
      subst hx₃; wram_simp
    have g₃ : ∀ q : Fin (rT C), q.val < 32 → q ≠ t → q ≠ frontier → q ≠ arr → q ≠ a →
        x₃.regs q = y₂.regs q := by
      intro q hq h₁ h₂ h₃ h₄
      have n₁ : q ≠ cpq := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
      have n₂ : q ≠ ctg := Fin.ne_of_val_ne (by show q.val ≠ 41; omega)
      have n₃ : q ≠ cfr := Fin.ne_of_val_ne (by show q.val ≠ 42; omega)
      subst hx₃; wram_simp
    have hlow₃ : ∀ c < F₂, x₃.mem c = y₂.mem c := fun c hc => by
      rw [em₃, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hL : WordListListAt w x₃.mem F₂ [cosetKey O (ρ, S)] (F₂ + 1 + 1) := by
      refine ⟨by simp, by rw [em₃]; simp, fun k hk => ?_⟩
      simp only [List.length_singleton] at hk
      obtain rfl : k = 0 := by omega
      have hptr : x₃.mem (F₂ + 1 + 0) = K := by
        rw [em₃, show F₂ + 1 + 0 = F₂ + 1 by omega, Function.update_self]
      rw [hptr]
      exact ((hK₂'.mono_mem hlow₃).mono (by omega))
    have hfitC : Fits w (F₂ + 1 + 1 + ConcatW.alloc (([cosetKey O (ρ, S)]).map List.length).sum) :=
      hfit.of_le (by simp [ConcatW.alloc]; omega)
    wram_call (ConcatW.exec_rename (sbank C (k := 32) (by norm_num)) (sbank_injective C _) x₃
        (L := [cosetKey O (ρ, S)]) (t := 1) (f := F₂ + 1 + 1)
        (by show x₃.regs cfr = F₂ + 1 + 1; subst hx₃; wram_simp)
        (by show x₃.regs ctg = 1; subst hx₃; wram_simp [y₂one])
        (by show WordListListAt w x₃.mem (x₃.regs cpq) _ _; subst hx₃; wram_simp
            rw [← em₃]; exact hL) hfitC)
      with y₄ ⟨hres₄, hW₄, hfr₄, hmem₄, -, -, hout₄⟩
    have hres₄' : y₄.regs cres = F₂ + 1 + 1 := hres₄
    rw [List.flatten_singleton] at hW₄
    have hW₄' : WordListAt w y₄.mem (F₂ + 1 + 1) (Keys.frame 1 (cosetKey O (ρ, S)))
        (y₄.regs cfr) := hW₄
    have hfr₄' : y₄.regs cfr = F₂ + 1 + 1 + ConcatW.alloc (([cosetKey O (ρ, S)]).map
        List.length).sum := hfr₄
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hfr₄'
    have k₄ : ∀ q : Fin (rT C), q.val < 32 → y₄.regs q = x₃.regs q :=
      fun q hq => hout₄ q fun r => sbank_ne C _ r q hq
    have y₄one : y₄.regs one = 1 := by
      rw [k₄ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp) (by simp), y₂one]
    have hCA : ConcatW.alloc (cosetKey O (ρ, S)).length ≤ ConcatW.alloc (keyBound N) := by
      unfold ConcatW.alloc; omega
    have f8 : Fits w (y₄.regs cfr + 1) := hfit.of_le (by omega)
    have f9 : Fits w (y₄.regs cfr + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hres₄', y₄one]
    rw [start_coset]
    have hCT : ConcatW.time [cosetKey O (ρ, S)].length (([cosetKey O (ρ, S)]).map
        List.length).sum ≤ ConcatW.time 1 (keyBound N) := by
      simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      exact ConcatW.time_mono le_rfl hKlen
    refine ⟨?_, ⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, ?_, fun c hc => ?_, ?_⟩
    · omega
    · show WordListAt w _ _ _ _
      exact wordListAt_transfer hW₄' (by keysw_fin) (fun c hc => by keysw_below) (by keysw_fin)
    · wram_simp; omega
    · keysw_below
      rw [hmem₄ c (by omega), hlow₃ c (by omega), hmem₂ c hc, em₁]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · wram_simp
        rw [k₄ env (by simp), g₃ env (by simp) (by simp) (by simp) (by simp) (by simp),
          k₂ env (by simp)]
        subst hx₁; wram_simp
      · wram_simp
        rw [k₄ beta (by simp), g₃ beta (by simp) (by simp) (by simp) (by simp) (by simp),
          k₂ beta (by simp)]
        subst hx₁; wram_simp
      · wram_simp
        rw [k₄ half (by simp), g₃ half (by simp) (by simp) (by simp) (by simp) (by simp),
          k₂ half (by simp)]
        subst hx₁; wram_simp
  | tuple l hp htag hlen hl =>
    have hst : startTime C (.tuple l) = 30 := rfl
    rw [hst] at hfit ⊢
    have hn2 : ¬(2 : ℕ) < 2 := by norm_num
    have f4 : Fits w (P + 1) := hfit.of_le (by omega)
    have f5 : Fits w (P + 1 + 1) := hfit.of_le (by omega)
    have f6 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
    cases l with
    | nil =>
      have h00 : ¬(0 : ℕ) < 0 := by norm_num
      wram_exec [hP, htag, hn2, hlen, hf, h00]
      rw [start_tuple_nil]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, by keysw_fin,
        fun c hc => by keysw_fin, ?_⟩
      · show WordListAt w _ _ _ _
        refine ⟨by keysw_fin, by keysw_fin, fun i hi => ?_⟩
        simp only [Keys.frame, List.length_cons, List.length_nil] at hi
        rcases i with _ | _ | i
        · keysw_fin
        · keysw_fin
        · omega
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> keysw_fin
    | cons Y l' =>
      have hpos : (0 : ℕ) < (Y :: l').length := by simp
      have hY := hl 0 hpos
      simp only [List.getElem_cons_zero, Nat.add_zero] at hY
      wram_exec [hP, htag, hn2, hlen, hf, hpos]
      rw [start_tuple_cons]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_, ?_⟩, by keysw_fin, by keysw_fin,
        fun c hc => by keysw_fin, ?_⟩
      · show HFObjAt w _ _ _ _
        exact hfObjAt_transfer hY (by keysw_fin) (fun c hc => by keysw_fin) (by keysw_fin)
      · show SerStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact hfObjAt_transfer (HFObjAt.tuple (Y :: l') hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_fin) (by keysw_fin)
        · exact ⟨by keysw_fin, by keysw_fin, fun k hk => absurd hk (by simp)⟩
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> keysw_fin
  | set l hp htag hlen hl =>
    have hst : startTime C (.set l) = 30 := rfl
    rw [hst] at hfit ⊢
    have hn2 : ¬(3 : ℕ) < 2 := by norm_num
    have f4 : Fits w (P + 1) := hfit.of_le (by omega)
    have f5 : Fits w (P + 1 + 1) := hfit.of_le (by omega)
    have f6 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
    cases l with
    | nil =>
      have h00 : ¬(0 : ℕ) < 0 := by norm_num
      wram_exec [hP, htag, hn2, hlen, hf, h00]
      rw [start_set_nil]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, by keysw_fin,
        fun c hc => by keysw_fin, ?_⟩
      · show WordListAt w _ _ _ _
        refine ⟨by keysw_fin, by keysw_fin, fun i hi => ?_⟩
        simp only [Keys.frame, List.length_cons, List.length_nil] at hi
        rcases i with _ | _ | i
        · keysw_fin
        · keysw_fin
        · omega
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> keysw_fin
    | cons Y l' =>
      have hpos : (0 : ℕ) < (Y :: l').length := by simp
      have hY := hl 0 hpos
      simp only [List.getElem_cons_zero, Nat.add_zero] at hY
      wram_exec [hP, htag, hn2, hlen, hf, hpos]
      rw [start_set_cons]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_, ?_⟩, by keysw_fin, by keysw_fin,
        fun c hc => by keysw_fin, ?_⟩
      · show HFObjAt w _ _ _ _
        exact hfObjAt_transfer hY (by keysw_fin) (fun c hc => by keysw_fin) (by keysw_fin)
      · show SerStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact hfObjAt_transfer (HFObjAt.set (Y :: l') hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_fin) (by keysw_fin)
        · exact ⟨by keysw_fin, by keysw_fin, fun k hk => absurd hk (by simp)⟩
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> keysw_fin

/-! ### The resume transition -/

/-- The first part of the resume transition: the answers extended by the new answer (a fresh
array), and the tag of the node. -/
def resumePre (C : MembershipCode O) : Code .standard (rT C) := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  xx ← *pa; a ← pa + one; jj ← *a; a ← a + one; acc ← *a; n ← *acc;
  nacc ← frontier; t ← n + one; *nacc ← t;
  asrc ← acc + one; adst ← nacc + one; alen ← n;
  ⟪ArrayCopy.program.rename (sbank C (by norm_num))⟫;
  a ← nacc + one; a ← a + n; *a ← pb; frontier ← a + one;
  tg ← *xx ]

/-- The second part of the resume transition: request the next entry, or finish the node. -/
def resumePost (C : MembershipCode O) : Code .standard (rT C) := ram[
  if tg < two then [
    wl ← frontier; *wl ← zero; rec ← wl + one; *rec ← one; a ← rec + one; *a ← wl;
    frontier ← a + one ]
  else [
    a ← xx + one; n ← *a; j1 ← jj + one;
    if j1 < n then [
      a ← xx + two; a ← a + j1; ch ← *a;
      st ← frontier; *st ← xx; a ← st + one; *a ← j1; a ← a + one; *a ← nacc;
      rec ← a + one; *rec ← zero; a ← rec + one; *a ← ch; a ← a + one; *a ← st;
      frontier ← a + one ]
    else [
      if tg = two then [
        cpq ← nacc; ctg ← two; cfr ← frontier;
        ⟪ConcatW.program.rename (sbank C (by norm_num))⟫;
        wl ← cres; frontier ← cfr ]
      else [
        spq ← nacc; sfr ← frontier;
        ⟪SortDedupW.program.rename (sbank C (by norm_num))⟫;
        t ← sres; frontier ← sfr;
        cpq ← t; ctg ← three; cfr ← frontier;
        ⟪ConcatW.program.rename (sbank C (by norm_num))⟫;
        wl ← cres; frontier ← cfr ];
      rec ← frontier; *rec ← one; a ← rec + one; *a ← wl; frontier ← a + one ] ];
  res ← rec ]

/-- **The resume transition** (`SerCo.resume`). -/
def resumeCode (C : MembershipCode O) : Code .standard (rT C) := ram[
  ⟪resumePre C⟫; ⟪resumePost C⟫ ]

/-- The total length of the answers after a resumption. -/
def ansWords (acc : List (List ℕ)) (ans : List ℕ) : ℕ := ((acc ++ [ans]).map List.length).sum

/-- **The instruction bound of the resume transition** (it also bounds the cells allocated). -/
def resumeTime {N : ℕ} (s : SerCo.St N) (ans : List ℕ) : ℕ :=
  8 * s.2.2.length + ConcatW.time (s.2.2.length + 1) (ansWords s.2.2 ans) +
    SortDedupW.time (s.2.2.length + 1) (ansWords s.2.2 ans) +
    SortDedupW.alloc (s.2.2.length + 1) + ConcatW.alloc (ansWords s.2.2 ans) + 60

/-- The cells of the extended answers: the pointers of `acc`, then the pointer to `ans`. -/
theorem append_rep {w : ℕ} {m m' : ℕ → ℕ} {PA Pb F : ℕ} {acc : List (List ℕ)} {ans : List ℕ}
    (hacc : WordListListAt w m PA acc F) (hans : WordListAt w m Pb ans F)
    (hlen : m' F = acc.length + 1)
    (hcp : ∀ k < acc.length, m' (F + 1 + k) = m (PA + 1 + k)) (hlast : m' (F + 1 + acc.length) = Pb)
    (hm : ∀ c < F, m' c = m c) :
    WordListListAt w m' F (acc ++ [ans]) (F + 1 + (acc.length + 1)) := by
  refine ⟨by simp, by simp [hlen], fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rw [List.getElem_append_left hk, hcp k hk]
    exact ((hacc.2.2 k hk).mono_mem hm).mono (by omega)
  · rw [List.getElem_append_right (le_refl _), hlast]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact (hans.mono_mem hm).mono (by omega)

/-- The answers have at most `ansWords` words each. -/
theorem length_le_ansWords {acc : List (List ℕ)} {ans : List ℕ} :
    ∀ s ∈ acc ++ [ans], s.length ≤ ansWords acc ans := fun _ hs =>
  List.le_sum_of_mem (List.mem_map_of_mem hs)

/-- The resume transition at a vertex state (never reached). -/
theorem resume_vertex {N : ℕ} (v : Fin N) (j : ℕ) (acc : List (List ℕ)) (ans : List ℕ) :
    SerCo.resume (.vertex v, j, acc) ans = .done [] := by
  unfold SerCo.resume
  simp [SerCo.children, SerCo.finishNode]

/-- The resume transition at a coset state (never reached). -/
theorem resume_coset {N : ℕ} (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) (j : ℕ)
    (acc : List (List ℕ)) (ans : List ℕ) :
    SerCo.resume (.coset ρ S, j, acc) ans = .done [] := by
  unfold SerCo.resume
  simp [SerCo.children, SerCo.finishNode]

/-- The resume transition at a node whose next entry exists. -/
theorem resume_call {N : ℕ} {X : HFObj N} {j : ℕ} (h : j + 1 < (SerCo.children X).length)
    (L : List (List ℕ)) (ans : List ℕ) :
    SerCo.resume (X, j, L) ans = .call (SerCo.children X)[j + 1] (X, j + 1, L ++ [ans]) := by
  unfold SerCo.resume
  simp only [h, dite_true]

/-- The resume transition at the last entry of a node. -/
theorem resume_last {N : ℕ} {X : HFObj N} {j : ℕ} (h : ¬j + 1 < (SerCo.children X).length)
    (L : List (List ℕ)) (ans : List ℕ) :
    SerCo.resume (X, j, L) ans = .done (SerCo.finishNode X (L ++ [ans])) := by
  unfold SerCo.resume
  simp only [h, dite_false]

set_option maxHeartbeats 1600000 in
/-- The first part of the resume transition: the extended answers at the frontier `f`, the tag
of the node in `tg`. -/
private theorem resumePre_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (rT C))
    {N f : ℕ} {X : HFObj N} {j : ℕ} {L : List (List ℕ)} {ans : List ℕ} {Ps Pb PX : ℕ}
    (hf : x.regs frontier = f) (hPs : x.regs pa = Ps) (hPb : x.regs pb = Pb)
    (hst : SerStateAt w x.mem Ps (X, j, L) f) (hPX : x.mem Ps = PX)
    (hans : WordListAt w x.mem Pb ans f) (hfit : Fits w (f + L.length + 2)) :
    ∃ y, ExecWithin w (resumePre C) x y (7 * L.length + 25) ∧
      (∀ q : Fin (rT C), q.val < 32 → q.val < 7 → y.regs q = x.regs q ∨ q = frontier) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧
      y.regs xx = PX ∧ y.regs jj = j ∧ y.regs nacc = f ∧ y.regs tg = x.mem PX ∧
      y.regs frontier = f + L.length + 2 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      WordListListAt w y.mem f (L ++ [ans]) (f + L.length + 2) ∧
      (∀ q : Fin (rT C), q.val < 7 → q ≠ frontier → y.regs q = x.regs q) := by
  obtain ⟨hpf, hX, hj, hacc, -⟩ : Ps + 2 < f ∧ HFObjAt w x.mem (x.mem Ps) X f ∧
      x.mem (Ps + 1) = j ∧ WordListListAt w x.mem (x.mem (Ps + 2)) L f ∧ j < f := hst
  rw [hPX] at hX
  obtain ⟨PA, hPA⟩ : ∃ v, x.mem (Ps + 2) = v := ⟨_, rfl⟩
  rw [hPA] at hacc
  have hAf := hacc.1
  have hAlen := hacc.2.1
  have hPXf := hfObjAt_lt hX
  have f2 : Fits w 2 := by
    show 2 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have f3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have f1 : Fits w 1 := f2.of_le (by omega)
  have f4 : Fits w (Ps + 1) := hfit.of_le (by omega)
  have f5 : Fits w (Ps + 1 + 1) := hfit.of_le (by omega)
  have f6 : Fits w (L.length + 1) := hfit.of_le (by omega)
  have f7 : Fits w (PA + 1) := hfit.of_le (by omega)
  have f8 : Fits w (f + 1) := hfit.of_le (by omega)
  have hPs2 : Ps + 1 + 1 = Ps + 2 := by omega
  unfold resumePre
  wram_exec [hPs, hPX, hj, hPs2, hPA, hAlen, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update x.mem f (L.length + 1) := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (rT C), q.val < 32 → q ≠ one → q ≠ two → q ≠ three → q ≠ zero →
      q ≠ xx → q ≠ a → q ≠ jj → q ≠ acc → q ≠ n → q ≠ nacc → q ≠ t → x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
    have n₁ : q ≠ asrc := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have n₂ : q ≠ adst := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have n₃ : q ≠ alen := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    subst hx₁; wram_simp
  have f9 : Fits w (PA + 1 + L.length) := hfit.of_le (by omega)
  have f10 : Fits w (f + 1 + L.length) := hfit.of_le (by omega)
  wram_call (wordCopy_exec_rename (sbank C (k := 7) (by norm_num)) (sbank_injective C _) x₁
      (s := PA + 1) (d := f + 1) (k := L.length)
      (by show x₁.regs asrc = PA + 1; subst hx₁; wram_simp)
      (by show x₁.regs adst = f + 1; subst hx₁; wram_simp)
      (by show x₁.regs alen = L.length; subst hx₁; wram_simp) f1 f9 f10 (Or.inl (by omega)))
    with y₂ ⟨hm₂, hk₂⟩
  have k₂ : ∀ q : Fin (rT C), q.val < 32 → y₂.regs q = x₁.regs q :=
    fun q hq => hk₂ q fun r => sbank_ne C _ r q hq
  have y₂nacc : y₂.regs nacc = f := by rw [k₂ nacc (by simp)]; subst hx₁; wram_simp [hf]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hx₁; wram_simp
  have y₂n : y₂.regs n = L.length := by rw [k₂ n (by simp)]; subst hx₁; wram_simp [hPA, hAlen]
  have y₂pb : y₂.regs pb = Pb := by rw [k₂ pb (by simp)]; subst hx₁; wram_simp [hPb]
  have y₂xx : y₂.regs xx = PX := by rw [k₂ xx (by simp)]; subst hx₁; wram_simp [hPs, hPX]
  have hm₂PX : y₂.mem PX = x.mem PX := by
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega)]
  have f11 : Fits w (f + 1 + L.length + 1) := hfit.of_le (by omega)
  wram_exec [y₂nacc, y₂one, y₂n, y₂pb, y₂xx, hm₂PX]
  refine ⟨fun q hq hq7 => ?_, by wram_simp [y₂one], ?_, ?_, ?_, by wram_simp [y₂xx], ?_,
    by wram_simp [y₂nacc], by wram_simp [y₂xx, hm₂PX], by wram_simp [y₂nacc, y₂n]; omega,
    fun c hc => ?_, ?_, fun q hq hq' => ?_⟩
  · by_cases hqf : q = frontier
    · exact Or.inr hqf
    · left
      have h₁ : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
      have h₂ : q ≠ two := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
      have h₃ : q ≠ three := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
      have h₄ : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
      have h₅ : q ≠ xx := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
      have h₆ : q ≠ a := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      have h₇ : q ≠ jj := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
      have h₈ : q ≠ acc := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
      have h₉ : q ≠ n := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
      have h₁₀ : q ≠ nacc := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
      have h₁₁ : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 24; omega)
      have h₁₂ : q ≠ tg := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
      wram_simp
      rw [k₂ q hq, g₁ q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁]
  · wram_simp; rw [k₂ two (by simp)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ three (by simp)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ zero (by simp)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ jj (by simp)]; subst hx₁; wram_simp [hPs, hj]
  · wram_simp
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega)]
  · wram_simp
    have hrep := append_rep (m' := Function.update y₂.mem (f + 1 + L.length) Pb) hacc hans
      (by rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁,
          Function.update_self])
      (fun k hk => by
        rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_read hk, em₁,
          Function.update_of_ne (by omega)])
      (Function.update_self _ _ _)
      (fun c hc => by
        rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁,
          Function.update_of_ne (by omega)])
    rw [show f + 1 + (L.length + 1) = f + L.length + 2 by omega] at hrep
    exact hrep
  · have h₁ : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have h₂ : q ≠ two := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have h₃ : q ≠ three := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    have h₄ : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    have h₅ : q ≠ xx := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have h₆ : q ≠ a := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have h₇ : q ≠ jj := Fin.ne_of_val_ne (by show q.val ≠ 10; omega)
    have h₈ : q ≠ acc := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have h₉ : q ≠ n := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have h₁₀ : q ≠ nacc := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    have h₁₁ : q ≠ t := Fin.ne_of_val_ne (by show q.val ≠ 24; omega)
    have h₁₂ : q ≠ tg := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    wram_simp
    rw [k₂ q (by omega), g₁ q (by omega) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁]

/-- `resumeTime` bounds the prefix and the cells of the extended answers. -/
theorem le_resumeTime {N : ℕ} (s : SerCo.St N) (ans : List ℕ) :
    8 * s.2.2.length + 60 ≤ resumeTime s ans := by
  unfold resumeTime; omega

set_option maxHeartbeats 6400000 in
/-- **The resume transition on the word RAM** (the contract `GTransitionCode.exec_resume`). -/
theorem resume_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (rT C)) {N f : ℕ}
    {s : SerCo.St N} {ans : List ℕ} (_hbeta : x.regs beta = radix w)
    (_hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hst : SerStateAt w x.mem (x.regs pa) s f) (hans : WordListAt w x.mem (x.regs pb) ans f)
    (hfit : Fits w (f + resumeTime s ans)) :
    CitedRun w (resumeCode C) x frontier [env, beta, half] f (resumeTime s ans)
      fun y => GYieldAt (serRep N) (stateRep N) w y.mem (y.regs res) (SerCo.resume s ans)
        (y.regs frontier) := by
  obtain ⟨X, j, L⟩ := s
  obtain ⟨Ps, hPs⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs pb = v := ⟨_, rfl⟩
  rw [hPs] at hst
  rw [hPb] at hans
  obtain ⟨PX, hPX⟩ : ∃ v, x.mem Ps = v := ⟨_, rfl⟩
  have hX : HFObjAt w x.mem PX X f := by rw [← hPX]; exact hst.2.1
  have hjf : j < f := hst.2.2.2.2
  have hPXf := hfObjAt_lt hX
  have hRT := le_resumeTime (X, j, L) ans
  simp only at hRT
  obtain ⟨y₁, hy₁, -, y₁one, y₁two, y₁three, y₁zero, y₁xx, y₁jj, y₁nacc, y₁tg, y₁fr, hm₁, hacc₁,
    hk₁⟩ := resumePre_exec C hw x hf hPs hPb hst hPX hans (hfit.of_le (by omega))
  obtain ⟨F1, hF1⟩ : ∃ v, f + L.length + 2 = v := ⟨_, rfl⟩
  rw [hF1] at y₁fr hacc₁
  have y₁env : y₁.regs env = x.regs env := hk₁ env (by simp) (by simp)
  have y₁beta : y₁.regs beta = x.regs beta := hk₁ beta (by simp) (by simp)
  have y₁half : y₁.regs half = x.regs half := hk₁ half (by simp) (by simp)
  have hmF : ∀ c < f, y₁.mem c = x.mem c := hm₁
  have f1 : Fits w 1 := by
    show 1 < 2 ^ w
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold CitedRun resumeCode
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  unfold resumePost
  cases hX with
  | vertex v hp htag hv =>
    rw [resume_vertex]
    have htg0 : y₁.regs tg = 0 := by rw [y₁tg, htag]
    have h02 : (0 : ℕ) < 2 := by norm_num
    have f2 : Fits w (F1 + 1 + 1 + 1) := hfit.of_le (by omega)
    wram_exec [htg0, y₁two, h02, y₁fr, y₁zero, y₁one]
    refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, by keysw_fin,
      fun c hc => by wram_simp; exact hmF c hc, ?_⟩
    · show WordListAt w _ _ _ _
      exact ⟨by keysw_fin, by keysw_fin, fun k hk => absurd hk (by simp)⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · wram_simp [y₁env]
      · wram_simp [y₁beta]
      · wram_simp [y₁half]
  | coset ρ S hp htag hρ hS =>
    rw [resume_coset]
    have htg0 : y₁.regs tg = 1 := by rw [y₁tg, htag]
    have h12 : (1 : ℕ) < 2 := by norm_num
    have f2 : Fits w (F1 + 1 + 1 + 1) := hfit.of_le (by omega)
    wram_exec [htg0, y₁two, h12, y₁fr, y₁zero, y₁one]
    refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, by keysw_fin,
      fun c hc => by wram_simp; exact hmF c hc, ?_⟩
    · show WordListAt w _ _ _ _
      exact ⟨by keysw_fin, by keysw_fin, fun k hk => absurd hk (by simp)⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · wram_simp [y₁env]
      · wram_simp [y₁beta]
      · wram_simp [y₁half]
  | tuple l hp htag hlen hl =>
    have htg2 : y₁.regs tg = 2 := by rw [y₁tg, htag]
    have hn2 : ¬(2 : ℕ) < 2 := by norm_num
    have hlen₁ : y₁.mem (PX + 1) = l.length := by rw [hmF (PX + 1) (by omega), hlen]
    have f2 : Fits w (PX + 1) := hfit.of_le (by omega)
    have f3 : Fits w (j + 1) := hfit.of_le (by omega)
    by_cases hj : j + 1 < l.length
    · rw [resume_call (X := .tuple l) hj]
      have hch : y₁.mem (PX + 2 + (j + 1)) = x.mem (PX + 2 + (j + 1)) := hmF _ (by omega)
      have hchl := hl (j + 1) hj
      have f4 : Fits w (PX + 2) := hfit.of_le (by omega)
      have f5 : Fits w (PX + 2 + (j + 1)) := hfit.of_le (by omega)
      have f6 : Fits w (F1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
      wram_exec [htg2, y₁two, hn2, y₁xx, hlen₁, y₁jj, y₁one, hj, hch, y₁fr, y₁nacc, y₁zero]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_, ?_⟩, by keysw_fin,
        by keysw_fin, fun c hc => by wram_simp; exact hmF c hc, ?_⟩
      · show HFObjAt w _ _ _ _
        exact hfObjAt_transfer hchl (by keysw_fin) (fun c hc => by keysw_below; exact hmF c hc)
          (by keysw_fin)
      · show SerStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact hfObjAt_transfer (HFObjAt.tuple l hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_below; exact hmF c hc) (by keysw_fin)
        · exact wordListListAt_transfer hacc₁ (by keysw_fin) (fun c hc => by keysw_below)
            (by keysw_fin)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp [y₁env]
        · wram_simp [y₁beta]
        · wram_simp [y₁half]
    · rw [resume_last (X := .tuple l) hj]
      have hfin : SerCo.finishNode (.tuple l) (L ++ [ans]) = Keys.frame 2 (L ++ [ans]).flatten :=
        rfl
      rw [hfin]
      have hW : ((L ++ [ans]).map List.length).sum = ansWords L ans := rfl
      have hRT' : ConcatW.alloc (ansWords L ans) + 8 * L.length + 60 ≤ resumeTime 
          (.tuple l, j, L) ans := by unfold resumeTime; simp only; omega
      have f4 : Fits w (F1 + ConcatW.alloc ((L ++ [ans]).map List.length).sum) := by
        rw [hW]; exact hfit.of_le (by omega)
      wram_exec [htg2, y₁two, hn2, y₁xx, hlen₁, y₁jj, y₁one, hj, y₁nacc, y₁fr]
      refine WP.name fun x₃ hx₃ => ?_
      have em₃ : x₃.mem = y₁.mem := by subst hx₃; rfl
      have g₃ : ∀ q : Fin (rT C), q.val < 32 → q ≠ a → q ≠ n → q ≠ j1 → x₃.regs q = y₁.regs q := by
        intro q hq h₁ h₂ h₃
        have n₁ : q ≠ cpq := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
        have n₂ : q ≠ ctg := Fin.ne_of_val_ne (by show q.val ≠ 41; omega)
        have n₃ : q ≠ cfr := Fin.ne_of_val_ne (by show q.val ≠ 42; omega)
        subst hx₃; wram_simp
      wram_call (ConcatW.exec_rename (sbank C (k := 32) (by norm_num)) (sbank_injective C _) x₃
          (L := L ++ [ans]) (t := 2) (f := F1)
          (by show x₃.regs cfr = F1; subst hx₃; wram_simp [y₁fr])
          (by show x₃.regs ctg = 2; subst hx₃; wram_simp [y₁two])
          (by show WordListListAt w x₃.mem (x₃.regs cpq) _ _; rw [em₃]; subst hx₃
              wram_simp [y₁nacc]; exact hacc₁) f4)
        with y₄ ⟨hres₄, hW₄, hfr₄, hmem₄, -, -, hout₄⟩
      have hres₄' : y₄.regs cres = F1 := hres₄
      have hW₄' : WordListAt w y₄.mem F1 (Keys.frame 2 (L ++ [ans]).flatten) (y₄.regs cfr) := hW₄
      have hfr₄' : y₄.regs cfr = F1 + ConcatW.alloc (ansWords L ans) := by
        rw [← hW]; exact hfr₄
      have k₄ : ∀ q : Fin (rT C), q.val < 32 → y₄.regs q = x₃.regs q :=
        fun q hq => hout₄ q fun r => sbank_ne C _ r q hq
      have y₄one : y₄.regs one = 1 := by
        rw [k₄ one (by simp), g₃ one (by simp) (by simp) (by simp) (by simp), y₁one]
      have f5 : Fits w (y₄.regs cfr + 1 + 1) := hfit.of_le (by rw [hfr₄']; omega)
      have hCT : ConcatW.time (L ++ [ans]).length ((L ++ [ans]).map List.length).sum ≤
          ConcatW.time (L.length + 1) (ansWords L ans) := by
        rw [hW]; simp
      wram_exec [hres₄', y₄one]
      refine ⟨?_, ⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, ?_, fun c hc => ?_, ?_⟩
      · unfold resumeTime; simp only; omega
      · show WordListAt w _ _ _ _
        exact wordListAt_transfer hW₄' (by keysw_fin) (fun c hc => by keysw_below) (by keysw_fin)
      · wram_simp; rw [hfr₄']; unfold resumeTime; simp only; omega
      · keysw_below
        rw [hmem₄ c (by omega), em₃, hmF c hc]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp
          rw [k₄ env (by simp), g₃ env (by simp) (by simp) (by simp) (by simp), y₁env]
        · wram_simp
          rw [k₄ beta (by simp), g₃ beta (by simp) (by simp) (by simp) (by simp), y₁beta]
        · wram_simp
          rw [k₄ half (by simp), g₃ half (by simp) (by simp) (by simp) (by simp), y₁half]
  | set l hp htag hlen hl =>
    have htg3 : y₁.regs tg = 3 := by rw [y₁tg, htag]
    have hn3 : ¬(3 : ℕ) < 2 := by norm_num
    have h32 : ¬(3 : ℕ) = 2 := by norm_num
    have hlen₁ : y₁.mem (PX + 1) = l.length := by rw [hmF (PX + 1) (by omega), hlen]
    have f2 : Fits w (PX + 1) := hfit.of_le (by omega)
    have f3 : Fits w (j + 1) := hfit.of_le (by omega)
    by_cases hj : j + 1 < l.length
    · rw [resume_call (X := .set l) hj]
      have hch : y₁.mem (PX + 2 + (j + 1)) = x.mem (PX + 2 + (j + 1)) := hmF _ (by omega)
      have hchl := hl (j + 1) hj
      have f4 : Fits w (PX + 2) := hfit.of_le (by omega)
      have f5 : Fits w (PX + 2 + (j + 1)) := hfit.of_le (by omega)
      have f6 : Fits w (F1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
      wram_exec [htg3, y₁two, hn3, y₁xx, hlen₁, y₁jj, y₁one, hj, hch, y₁fr, y₁nacc, y₁zero]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_, ?_⟩, by keysw_fin,
        by keysw_fin, fun c hc => by wram_simp; exact hmF c hc, ?_⟩
      · show HFObjAt w _ _ _ _
        exact hfObjAt_transfer hchl (by keysw_fin) (fun c hc => by keysw_below; exact hmF c hc)
          (by keysw_fin)
      · show SerStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact hfObjAt_transfer (HFObjAt.set l hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_below; exact hmF c hc) (by keysw_fin)
        · exact wordListListAt_transfer hacc₁ (by keysw_fin) (fun c hc => by keysw_below)
            (by keysw_fin)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp [y₁env]
        · wram_simp [y₁beta]
        · wram_simp [y₁half]
    · rw [resume_last (X := .set l) hj]
      have hfin : SerCo.finishNode (.set l) (L ++ [ans]) =
          Keys.frame 3 (Keys.sortDedup (L ++ [ans])).flatten := rfl
      rw [hfin]
      have hW : ((L ++ [ans]).map List.length).sum = ansWords L ans := rfl
      have hlenS : (L ++ [ans]).length = L.length + 1 := by simp
      have hSl := Keys.length_sortDedupBy_le id (L ++ [ans])
      have hSw := Keys.sum_length_sortDedup_le (L ++ [ans])
      rw [hW] at hSw
      have hRT' : SortDedupW.alloc (L.length + 1) + ConcatW.alloc (ansWords L ans) +
          8 * L.length + 60 ≤ resumeTime (.set l, j, L) ans := by
        unfold resumeTime; simp only; omega
      have f4 : Fits w (F1 + SortDedupW.alloc (L ++ [ans]).length) := by
        rw [hlenS]; exact hfit.of_le (by omega)
      wram_exec [htg3, y₁two, hn3, y₁xx, hlen₁, y₁jj, y₁one, hj, h32, y₁nacc, y₁fr]
      refine WP.name fun x₃ hx₃ => ?_
      have em₃ : x₃.mem = y₁.mem := by subst hx₃; rfl
      have g₃ : ∀ q : Fin (rT C), q.val < 32 → q ≠ a → q ≠ n → q ≠ j1 → x₃.regs q = y₁.regs q := by
        intro q hq h₁ h₂ h₃
        have n₁ : q ≠ spq := Fin.ne_of_val_ne (by show q.val ≠ 64; omega)
        have n₂ : q ≠ sfr := Fin.ne_of_val_ne (by show q.val ≠ 65; omega)
        subst hx₃; wram_simp
      wram_call (SortDedupW.exec_rename hw (sbank C (k := 48) (by norm_num)) (sbank_injective C _)
          x₃ (L := L ++ [ans]) (f := F1) (ℓ := ansWords L ans)
          (by show x₃.regs sfr = F1; subst hx₃; wram_simp [y₁fr])
          (by show WordListListAt w x₃.mem (x₃.regs spq) _ _; rw [em₃]; subst hx₃
              wram_simp [y₁nacc]; exact hacc₁)
          length_le_ansWords f4)
        with y₄ ⟨hlo₄, hS₄, hhi₄, hmem₄, -, hout₄⟩
      obtain ⟨R', hR'⟩ : ∃ v, y₄.regs sres = v := ⟨_, rfl⟩
      obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs sfr = v := ⟨_, rfl⟩
      have hS₄' : WordListListAt w y₄.mem R' (Keys.sortDedup (L ++ [ans])) F₂ := by
        rw [← hR', ← hF₂]; exact hS₄
      have hlo₄' : F1 ≤ R' := by rw [← hR']; exact hlo₄
      have hhi₄' : F₂ ≤ F1 + SortDedupW.alloc (L ++ [ans]).length := by rw [← hF₂]; exact hhi₄
      rw [hlenS] at hhi₄'
      have hF₂lo : F1 ≤ F₂ := by have := hS₄'.1; omega
      have k₄ : ∀ q : Fin (rT C), q.val < 32 → y₄.regs q = x₃.regs q :=
        fun q hq => hout₄ q fun r => sbank_ne C _ r q hq
      have y₄three : y₄.regs three = 3 := by
        rw [k₄ three (by simp), g₃ three (by simp) (by simp) (by simp) (by simp), y₁three]
      have f5 : Fits w (F₂ + ConcatW.alloc ((Keys.sortDedup (L ++ [ans])).map List.length).sum) :=
        hfit.of_le (by unfold ConcatW.alloc at hRT' ⊢; omega)
      wram_exec [hR', hF₂, y₄three]
      refine WP.name fun x₅ hx₅ => ?_
      have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
      have g₅ : ∀ q : Fin (rT C), q.val < 32 → q ≠ t → q ≠ frontier → x₅.regs q = y₄.regs q := by
        intro q hq h₁ h₂
        have n₁ : q ≠ cpq := Fin.ne_of_val_ne (by show q.val ≠ 40; omega)
        have n₂ : q ≠ ctg := Fin.ne_of_val_ne (by show q.val ≠ 41; omega)
        have n₃ : q ≠ cfr := Fin.ne_of_val_ne (by show q.val ≠ 42; omega)
        subst hx₅; wram_simp
      wram_call (ConcatW.exec_rename (sbank C (k := 32) (by norm_num)) (sbank_injective C _) x₅
          (L := Keys.sortDedup (L ++ [ans])) (t := 3) (f := F₂)
          (by show x₅.regs cfr = F₂; subst hx₅; wram_simp)
          (by show x₅.regs ctg = 3; subst hx₅; wram_simp [y₄three])
          (by show WordListListAt w x₅.mem (x₅.regs cpq) _ _; rw [em₅]; subst hx₅
              wram_simp; exact hS₄') f5)
        with y₆ ⟨hres₆, hW₆, hfr₆, hmem₆, -, -, hout₆⟩
      have hres₆' : y₆.regs cres = F₂ := hres₆
      have hW₆' : WordListAt w y₆.mem F₂ (Keys.frame 3 (Keys.sortDedup (L ++ [ans])).flatten)
          (y₆.regs cfr) := hW₆
      have hfr₆' : y₆.regs cfr = F₂ + ConcatW.alloc
          ((Keys.sortDedup (L ++ [ans])).map List.length).sum := hfr₆
      have k₆ : ∀ q : Fin (rT C), q.val < 32 → y₆.regs q = x₅.regs q :=
        fun q hq => hout₆ q fun r => sbank_ne C _ r q hq
      have y₆one : y₆.regs one = 1 := by
        rw [k₆ one (by simp), g₅ one (by simp) (by simp) (by simp), k₄ one (by simp),
          g₃ one (by simp) (by simp) (by simp) (by simp), y₁one]
      have f6 : Fits w (y₆.regs cfr + 1 + 1) := hfit.of_le (by
        rw [hfr₆']; unfold ConcatW.alloc at hRT' ⊢; omega)
      have hCT : ConcatW.time (Keys.sortDedup (L ++ [ans])).length
          ((Keys.sortDedup (L ++ [ans])).map List.length).sum ≤
          ConcatW.time (L.length + 1) (ansWords L ans) :=
        ConcatW.time_mono (by rw [Keys.sortDedup]; omega) hSw
      have hST : SortDedupW.time (L ++ [ans]).length (ansWords L ans) =
          SortDedupW.time (L.length + 1) (ansWords L ans) := by rw [hlenS]
      wram_exec [hres₆', y₆one]
      refine ⟨?_, ⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, ?_, fun c hc => ?_, ?_⟩
      · unfold resumeTime; simp only; omega
      · show WordListAt w _ _ _ _
        exact wordListAt_transfer hW₆' (by keysw_fin) (fun c hc => by keysw_below) (by keysw_fin)
      · wram_simp; rw [hfr₆']; unfold ConcatW.alloc at hRT' ⊢; omega
      · keysw_below
        rw [hmem₆ c (by omega), em₅, hmem₄ c (by omega), em₃, hmF c hc]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp
          rw [k₆ env (by simp), g₅ env (by simp) (by simp) (by simp), k₄ env (by simp),
            g₃ env (by simp) (by simp) (by simp) (by simp), y₁env]
        · wram_simp
          rw [k₆ beta (by simp), g₅ beta (by simp) (by simp) (by simp), k₄ beta (by simp),
            g₃ beta (by simp) (by simp) (by simp) (by simp), y₁beta]
        · wram_simp
          rw [k₆ half (by simp), g₅ half (by simp) (by simp) (by simp), k₄ half (by simp),
            g₃ half (by simp) (by simp) (by simp) (by simp), y₁half]

end SerTrans

end ShortestVectorLIP.WordRAM.SW19W
