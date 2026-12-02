import ShortestVectorLIP.WordRAM.SW19.CoRelabel

/-!
# [SW19] on the word RAM: the transitions of the relabeling (M9, W6)

Word-RAM code for the two transitions of the coroutine `RelabelCo.co π` (`WordRAM/SW19/CoRelabel.lean`)
of the relabeling `relabelObj π`, as a `GTransitionCode` for the generic driver
(`WordRAM/Machine/GDriver.lean`). It proves no numbered statement of [SW19] or of the paper.

## Representations (`relabelRep π`, `relabelStateRep N`)

* requests, arguments and answers: stored objects (`HFObjAt`); the environment is the permutation
  `π` (`PermAt`; the representations depend on `π`, the programs do not);
* a list of objects at `q` (`RelListAt`): the length, then pointers to the objects; with the tag `2`
  or `3` in the cell before it, it is the node of the tuple or set of these objects
  (`hfObjAt_tuple_of_relListAt`, `hfObjAt_set_of_relListAt`);
* a suspended state `(X, j, acc)` at `p`: the cells `[→X, j, →acc]` (`RelabelStateAt`), `acc` a
  `RelListAt`.

## The transitions (`68` registers; `HyperRelCosetW` and `ArrayCopy` in the bank `32 + j`;
interface `pa 0, pb 1, env 2, beta 3, half 4, frontier 5, res 6`)

* `startCode` (`RelabelCo.start`): a vertex `v` gives the node `[0, π v]` (read from the
  environment); a coset node gives the node of `hyperRelCoset π` (`HyperRelCosetW`, with `π` from
  the environment); an empty tuple or set gives `[t, 0]`; otherwise the first entry is requested,
  with the empty list of answers.
* `resumeCode` (`RelabelCo.resume`): the cells `[t, j + 2, →acc₀, …, →acc_j, →a]` at the frontier
  (the tag `t` of the node, then the extended answers, a fresh copy); the next entry is requested
  (the new state points to the list after the tag), or the node is finished: the cells written are
  the relabeled node itself.

Every record and array is written at the frontier.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

/-! ### Representations -/

section Reps

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **A list of stored objects** at `q`: the length at `q`, then a pointer to the object `l[k]`
(`HFObjAt`) at `q + 1 + k`, all below `f`. -/
def RelListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (l : List (HFObj N)) (f : ℕ) : Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧ ∀ k (hk : k < l.length), HFObjAt w m (m (q + 1 + k)) l[k] f

/-- **Frame.** A list of objects below `f` stays valid when memory below `f` is unchanged. -/
theorem RelListAt.mono_mem {q f : ℕ} {l : List (HFObj N)} (h : RelListAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : RelListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

/-- Raising the bound keeps a list of objects valid. -/
theorem RelListAt.mono {q f f' : ℕ} {l : List (HFObj N)} (h : RelListAt w m q l f) (hf : f ≤ f') :
    RelListAt w m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => hfObjAt_mono_bound (h.2.2 k hk) hf⟩

/-- **The node of a tuple** is the tag `2` before the list of its entries. -/
theorem hfObjAt_tuple_of_relListAt {q f : ℕ} {l : List (HFObj N)} (h : RelListAt w m (q + 1) l f)
    (htag : m q = 2) : HFObjAt w m q (.tuple l) f :=
  .tuple l (by have := h.1; omega) htag h.2.1 fun i hi => by
    have := h.2.2 i hi
    rwa [show q + 1 + 1 + i = q + 2 + i by omega] at this

/-- **The node of a set** is the tag `3` before the list of its entries. -/
theorem hfObjAt_set_of_relListAt {q f : ℕ} {l : List (HFObj N)} (h : RelListAt w m (q + 1) l f)
    (htag : m q = 3) : HFObjAt w m q (.set l) f :=
  .set l (by have := h.1; omega) htag h.2.1 fun i hi => by
    have := h.2.2 i hi
    rwa [show q + 1 + 1 + i = q + 2 + i by omega] at this

/-- The environment of the relabeling: the permutation `π`. -/
def relabelEnvRep (π : Equiv.Perm (Fin N)) : MemRep Unit :=
  ⟨fun w m p _ f => PermAt w m p π f, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- **The representations of the relabeling**: objects, objects, and `π` as the environment. -/
def relabelRep (π : Equiv.Perm (Fin N)) : GCoRep (HFObj N) (HFObj N) :=
  ⟨hfObjRep N, hfObjRep N, relabelEnvRep π⟩

/-- **A suspended state** `(X, j, acc)` at `p`: the cells `[→X, j, →acc]`, below `f` (and the index
`j` below `f`, so that `j + 1` fits a word). -/
def RelabelStateAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (s : RelabelCo.St N) (f : ℕ) : Prop :=
  p + 2 < f ∧ HFObjAt w m (m p) s.1 f ∧ m (p + 1) = s.2.1 ∧ RelListAt w m (m (p + 2)) s.2.2 f ∧
    s.2.1 < f

/-- **Frame.** A state stays valid when memory below `f` is unchanged. -/
theorem RelabelStateAt.mono_mem {p f : ℕ} {s : RelabelCo.St N} (h : RelabelStateAt w m p s f)
    (hm : ∀ a < f, m' a = m a) : RelabelStateAt w m' p s f := by
  obtain ⟨hp, hX, hj, hacc, hjf⟩ := h
  refine ⟨hp, ?_, by rw [hm _ (by omega), hj], ?_, hjf⟩
  · rw [hm p (by omega)]; exact hX.mono_mem hm
  · rw [hm (p + 2) hp]; exact hacc.mono_mem hm

/-- Raising the bound keeps a state valid. -/
theorem RelabelStateAt.mono {p f f' : ℕ} {s : RelabelCo.St N} (h : RelabelStateAt w m p s f)
    (hf : f ≤ f') : RelabelStateAt w m p s f' :=
  ⟨by have := h.1; omega, hfObjAt_mono_bound h.2.1 hf, h.2.2.1, h.2.2.2.1.mono hf,
    by have := h.2.2.2.2; omega⟩

/-- States as a memory representation. -/
def relabelStateRep (N : ℕ) : MemRep (RelabelCo.St N) :=
  ⟨RelabelStateAt, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- Moving a list of objects to an equal address in a memory agreeing below its bound. -/
theorem relListAt_transfer {p p' f f' : ℕ} {L : List (HFObj N)} (h : RelListAt w m p L f)
    (hp : p' = p) (hm : ∀ c < f, m' c = m c) (hf : f ≤ f') : RelListAt w m' p' L f' := by
  subst hp; exact (h.mono_mem hm).mono hf

end Reps

/-! ### The registers of the transitions -/

namespace RelabelTrans

/-- The bank of the routines with at most `36` registers: register `j` is register `32 + j`. -/
def rbank {k : ℕ} (hk : k ≤ 36) (j : Fin k) : Fin 68 :=
  ⟨32 + j.val, by have := j.2; omega⟩

/-- The banks are injective. -/
theorem rbank_injective {k : ℕ} (hk : k ≤ 36) : (rbank hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [rbank] at this
  exact Fin.ext (by omega)

/-- The banks avoid the own registers. -/
theorem rbank_ne {k : ℕ} (hk : k ≤ 36) (j : Fin k) (q : Fin 68) (hq : q.val < 32) :
    rbank hk j ≠ q := by
  intro e
  have := congrArg Fin.val e
  simp only [rbank] at this
  omega

/-- Input: the request (start) or the state (resume). -/
abbrev pa : Fin 68 := 0
/-- Input (resume): the answer. -/
abbrev pb : Fin 68 := 1
/-- The environment: a pointer to `π` (preserved). -/
abbrev env : Fin 68 := 2
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 68 := 3
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 68 := 4
/-- The frontier. -/
abbrev frontier : Fin 68 := 5
/-- Output: the outcome record. -/
abbrev res : Fin 68 := 6
/-- The tag of the node. -/
abbrev tg : Fin 68 := 7
/-- A length. -/
abbrev n : Fin 68 := 8
/-- The node of a state. -/
abbrev xx : Fin 68 := 9
/-- The index of a state. -/
abbrev jj : Fin 68 := 10
/-- The answers of a state. -/
abbrev acc : Fin 68 := 11
/-- The new answers. -/
abbrev nacc : Fin 68 := 12
/-- The entry requested. -/
abbrev ch : Fin 68 := 13
/-- The answer node. -/
abbrev wl : Fin 68 := 14
/-- The outcome record. -/
abbrev rec : Fin 68 := 15
/-- The new state. -/
abbrev st : Fin 68 := 16
/-- Address scratch. -/
abbrev a : Fin 68 := 17
/-- Value scratch. -/
abbrev v : Fin 68 := 18
/-- Constant one. -/
abbrev one : Fin 68 := 19
/-- Constant two. -/
abbrev two : Fin 68 := 20
/-- Constant three. -/
abbrev three : Fin 68 := 21
/-- Constant zero. -/
abbrev zero : Fin 68 := 22
/-- The index of the next entry. -/
abbrev j1 : Fin 68 := 23
/-- Pointer scratch. -/
abbrev t : Fin 68 := 24
/-- The new node (the tag before the new answers). -/
abbrev nd : Fin 68 := 25
/-- Bank register `HyperRelCosetW.pc`. -/
abbrev hpc : Fin 68 := 32
/-- Bank register `HyperRelCosetW.pp`. -/
abbrev hpp : Fin 68 := 33
/-- Bank register `HyperRelCosetW.frontier`. -/
abbrev hfr : Fin 68 := 34
/-- Bank register `HyperRelCosetW.res`. -/
abbrev hres : Fin 68 := 35
/-- Bank register: the source of `ArrayCopy`. -/
abbrev asrc : Fin 68 := 32
/-- Bank register: the destination of `ArrayCopy`. -/
abbrev adst : Fin 68 := 33
/-- Bank register: the length of `ArrayCopy`. -/
abbrev alen : Fin 68 := 34

/-- `HyperRelCosetW` in its bank. -/
def relCode : Code .standard 68 := HyperRelCosetW.program.rename (rbank le_rfl)

/-- `ArrayCopy` in its bank. -/
def copyCode : Code .standard 68 := ArrayCopy.program.rename (rbank (k := 7) (by norm_num))

/-! ### The start transition -/

/-- **The start transition** (`RelabelCo.start`). -/
def startCode : Code .standard 68 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0; tg ← *pa;
  if tg < two then [
    if tg = zero then [
      a ← pa + one; v ← *a; a ← env + one; a ← a + v; v ← *a;
      wl ← frontier; *wl ← zero; a ← wl + one; *a ← v; frontier ← a + one ]
    else [
      hpc ← pa; hpp ← env; hfr ← frontier; ⟪relCode⟫; wl ← hres; frontier ← hfr ];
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
      wl ← frontier; *wl ← tg; a ← wl + one; *a ← zero;
      rec ← a + one; *rec ← one; a ← rec + one; *a ← wl; frontier ← a + one ] ];
  res ← rec ]

/-- **The instruction bound of the start transition** (it also bounds the cells allocated). -/
def startTime {N : ℕ} : HFObj N → ℕ
  | .coset _ S => HyperRelCosetW.time N S.length + HyperRelCosetW.alloc N S.length + 40
  | _ => 30

/-! #### The start transition, case by case -/

section StartFacts

variable {N : ℕ} (π : Equiv.Perm (Fin N))

theorem start_vertex (v : Fin N) : RelabelCo.start π (.vertex v) = .done (.vertex (π v)) :=
  rfl

theorem start_coset (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) :
    RelabelCo.start π (.coset ρ S) = .done (hyperRelCoset π (ρ, S)).obj :=
  rfl

theorem start_tuple_nil : RelabelCo.start π (.tuple ([] : List (HFObj N))) = .done (.tuple []) :=
  rfl

theorem start_set_nil : RelabelCo.start π (.set ([] : List (HFObj N))) = .done (.set []) :=
  rfl

theorem start_tuple_cons (Y : HFObj N) (l : List (HFObj N)) :
    RelabelCo.start π (.tuple (Y :: l)) = .call Y (.tuple (Y :: l), 0, []) :=
  rfl

theorem start_set_cons (Y : HFObj N) (l : List (HFObj N)) :
    RelabelCo.start π (.set (Y :: l)) = .call Y (.set (Y :: l), 0, []) :=
  rfl

end StartFacts

set_option maxHeartbeats 1600000 in
/-- **The start transition on the word RAM** (the contract `GTransitionCode.exec_start`). -/
theorem start_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 68) {N f : ℕ} {π : Equiv.Perm (Fin N)}
    {X : HFObj N} (hf : x.regs frontier = f) (henv : PermAt w x.mem (x.regs env) π f)
    (hX : HFObjAt w x.mem (x.regs pa) X f) (hfit : Fits w (f + startTime X)) :
    CitedRun w startCode x frontier [env, beta, half] f (startTime X)
      fun y => GYieldAt (relabelRep π) (relabelStateRep N) w y.mem (y.regs res)
        (RelabelCo.start π X) (y.regs frontier) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ v, x.regs env = v := ⟨_, rfl⟩
  rw [hP] at hX
  rw [hE] at henv
  have hPf := hfObjAt_lt hX
  have hEf := henv.1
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
    have hst : startTime (.vertex v) = 30 := rfl
    rw [hst] at hfit ⊢
    have hvN := v.2
    have hπv : x.mem (E + 1 + (v : ℕ)) = (π v : ℕ) := henv.2.2 v
    have f4 : Fits w (P + 1) := hfit.of_le (by omega)
    have f4' : Fits w (E + 1) := hfit.of_le (by omega)
    have f4'' : Fits w (E + 1 + (v : ℕ)) := hfit.of_le (by omega)
    have f5 : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
    have h02 : (0 : ℕ) < 2 := by norm_num
    wram_exec [hP, hE, htag, hv, hπv, hf, h02]
    rw [start_vertex]
    refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, by keysw_fin,
      fun c hc => by keysw_fin, ?_⟩
    · show HFObjAt w _ _ _ _
      exact HFObjAt.vertex _ (by keysw_fin) (by keysw_fin) (by keysw_fin)
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> keysw_fin
  | coset ρ S hp htag hρ hS =>
    have hst : startTime (.coset ρ S) = HyperRelCosetW.time N S.length +
        HyperRelCosetW.alloc N S.length + 40 := rfl
    rw [hst] at hfit ⊢
    have h12 : (1 : ℕ) < 2 := by norm_num
    have h10 : ¬(1 : ℕ) = 0 := by norm_num
    wram_exec [hP, hE, htag, h12, h10, hf]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have g₁ : ∀ q : Fin 68, q.val < 32 → x₁.regs q = x.regs q ∨ q = one ∨ q = two ∨
        q = three ∨ q = zero ∨ q = tg := by
      intro q hq
      by_cases h₁ : q = one; · exact Or.inr (Or.inl h₁)
      by_cases h₂ : q = two; · exact Or.inr (Or.inr (Or.inl h₂))
      by_cases h₃ : q = three; · exact Or.inr (Or.inr (Or.inr (Or.inl h₃)))
      by_cases h₄ : q = zero; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₄))))
      by_cases h₅ : q = tg; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₅))))
      left
      have n₁ : q ≠ hpc := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
      have n₂ : q ≠ hpp := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
      have n₃ : q ≠ hfr := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
      subst hx₁; wram_simp
    have hC : SW19W.LCosetAt w x₁.mem (x₁.regs hpc) (ρ, S) f := by
      rw [em₁]
      have : x₁.regs hpc = P := by subst hx₁; wram_simp [hP]
      rw [this]
      exact ⟨hp, htag, hρ, hS⟩
    have hπ : PermAt w x₁.mem (x₁.regs hpp) π f := by
      rw [em₁]
      have : x₁.regs hpp = E := by subst hx₁; wram_simp [hE]
      rw [this]
      exact henv
    have hfitK : Fits w (f + HyperRelCosetW.alloc N (ρ, S).2.length) := hfit.of_le (by simp; omega)
    wram_call (HyperRelCosetW.exec_rename (rbank le_rfl) (rbank_injective le_rfl) x₁ (N := N)
        (f := f) (C := (ρ, S)) (π := π) (by show x₁.regs hfr = f; subst hx₁; wram_simp [hf])
        hC hπ hfitK)
      with y₂ ⟨hR₂, hlo₂, hhi₂, hmem₂, -, -, hout₂⟩
    obtain ⟨K, hKv⟩ : ∃ v, y₂.regs hres = v := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs hfr = v := ⟨_, rfl⟩
    have hR₂' : SW19W.LCosetAt w y₂.mem K (hyperRelCoset π (ρ, S)) F₂ := by
      rw [← hKv, ← hF₂]; exact hR₂
    have hfK : f ≤ K := by rw [← hKv]; exact hlo₂
    have hhi₂' : F₂ ≤ f + HyperRelCosetW.alloc N S.length := by rw [← hF₂]; exact hhi₂
    have hKF := hR₂'.1
    have k₂ : ∀ q : Fin 68, q.val < 32 → y₂.regs q = x₁.regs q :=
      fun q hq => hout₂ q fun r => rbank_ne le_rfl r q hq
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hx₁; wram_simp
    have f6 : Fits w (F₂ + 1) := hfit.of_le (by omega)
    have f7 : Fits w (F₂ + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hKv, hF₂, y₂one]
    rw [start_coset]
    refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin, ?_, fun c hc => ?_, ?_⟩
    · show HFObjAt w _ _ _ _
      have hobj := lcosetAt_iff_hfObjAt.1 hR₂'
      exact SerTrans.hfObjAt_transfer hobj (by keysw_fin) (fun c hc => by keysw_below)
        (by keysw_fin)
    · wram_simp; omega
    · keysw_below
      rw [hmem₂ c hc, em₁]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · wram_simp
        rw [k₂ env (by simp)]
        subst hx₁; wram_simp
      · wram_simp
        rw [k₂ beta (by simp)]
        subst hx₁; wram_simp
      · wram_simp
        rw [k₂ half (by simp)]
        subst hx₁; wram_simp
  | tuple l hp htag hlen hl =>
    have hst : startTime (.tuple l) = 30 := rfl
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
      · show HFObjAt w _ _ _ _
        exact HFObjAt.tuple [] (by keysw_fin) (by keysw_fin) (by keysw_fin)
          (fun i hi => absurd hi (by simp))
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
        exact SerTrans.hfObjAt_transfer hY (by keysw_fin) (fun c hc => by keysw_fin) (by keysw_fin)
      · show RelabelStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact SerTrans.hfObjAt_transfer (HFObjAt.tuple (Y :: l') hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_fin) (by keysw_fin)
        · exact ⟨by keysw_fin, by keysw_fin, fun k hk => absurd hk (by simp)⟩
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> keysw_fin
  | set l hp htag hlen hl =>
    have hst : startTime (.set l) = 30 := rfl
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
      · show HFObjAt w _ _ _ _
        exact HFObjAt.set [] (by keysw_fin) (by keysw_fin) (by keysw_fin)
          (fun i hi => absurd hi (by simp))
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
        exact SerTrans.hfObjAt_transfer hY (by keysw_fin) (fun c hc => by keysw_fin) (by keysw_fin)
      · show RelabelStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact SerTrans.hfObjAt_transfer (HFObjAt.set (Y :: l') hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_fin) (by keysw_fin)
        · exact ⟨by keysw_fin, by keysw_fin, fun k hk => absurd hk (by simp)⟩
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> keysw_fin

/-! ### The resume transition -/

/-- The first part of the resume transition: the tag of the node and the answers extended by the
new answer (a fresh array after the tag). -/
def resumePre : Code .standard 68 := ram[
  one ← #1; two ← #2; three ← #3; zero ← #0;
  xx ← *pa; a ← pa + one; jj ← *a; a ← a + one; acc ← *a; n ← *acc; tg ← *xx;
  nd ← frontier; *nd ← tg; nacc ← nd + one; t ← n + one; *nacc ← t;
  asrc ← acc + one; adst ← nacc + one; alen ← n;
  ⟪copyCode⟫;
  a ← nacc + one; a ← a + n; *a ← pb; frontier ← a + one ]

/-- The second part of the resume transition: request the next entry, or finish the node. -/
def resumePost : Code .standard 68 := ram[
  if tg < two then [
    wl ← frontier; *wl ← two; a ← wl + one; *a ← zero;
    rec ← a + one; *rec ← one; a ← rec + one; *a ← wl; frontier ← a + one ]
  else [
    a ← xx + one; n ← *a; j1 ← jj + one;
    if j1 < n then [
      a ← xx + two; a ← a + j1; ch ← *a;
      st ← frontier; *st ← xx; a ← st + one; *a ← j1; a ← a + one; *a ← nacc;
      rec ← a + one; *rec ← zero; a ← rec + one; *a ← ch; a ← a + one; *a ← st;
      frontier ← a + one ]
    else [
      rec ← frontier; *rec ← one; a ← rec + one; *a ← nd; frontier ← a + one ] ];
  res ← rec ]

/-- **The resume transition** (`RelabelCo.resume`). -/
def resumeCode : Code .standard 68 := ram[ ⟪resumePre⟫; ⟪resumePost⟫ ]

/-- **The instruction bound of the resume transition** (it also bounds the cells allocated). -/
def resumeTime {N : ℕ} (s : RelabelCo.St N) (_ans : HFObj N) : ℕ := 8 * s.2.2.length + 60

/-- The cells of the extended answers: the pointers of `acc`, then the pointer to `ans`. -/
theorem relList_append_rep {w : ℕ} {m m' : ℕ → ℕ} {N PA Pb F₀ F : ℕ} {acc : List (HFObj N)}
    {ans : HFObj N} (hacc : RelListAt w m PA acc F₀) (hans : HFObjAt w m Pb ans F₀)
    (hF : F₀ ≤ F) (hlen : m' F = acc.length + 1)
    (hcp : ∀ k < acc.length, m' (F + 1 + k) = m (PA + 1 + k))
    (hlast : m' (F + 1 + acc.length) = Pb) (hm : ∀ c < F₀, m' c = m c) :
    RelListAt w m' F (acc ++ [ans]) (F + 1 + (acc.length + 1)) := by
  refine ⟨by simp, by simp [hlen], fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rw [List.getElem_append_left hk, hcp k hk]
    exact hfObjAt_mono_bound ((hacc.2.2 k hk).mono_mem hm) (by omega)
  · rw [List.getElem_append_right (le_refl _), hlast]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact hfObjAt_mono_bound (hans.mono_mem hm) (by omega)

/-- The resume transition at a vertex state (never reached). -/
theorem resume_vertex {N : ℕ} (v : Fin N) (j : ℕ) (acc : List (HFObj N)) (ans : HFObj N) :
    RelabelCo.resume (.vertex v, j, acc) ans = .done (.tuple []) := by
  unfold RelabelCo.resume
  simp [SerCo.children, RelabelCo.finishNode]

/-- The resume transition at a coset state (never reached). -/
theorem resume_coset {N : ℕ} (ρ : Equiv.Perm (Fin N)) (S : List (Equiv.Perm (Fin N))) (j : ℕ)
    (acc : List (HFObj N)) (ans : HFObj N) :
    RelabelCo.resume (.coset ρ S, j, acc) ans = .done (.tuple []) := by
  unfold RelabelCo.resume
  simp [SerCo.children, RelabelCo.finishNode]

/-- The resume transition at a node whose next entry exists. -/
theorem resume_call {N : ℕ} {X : HFObj N} {j : ℕ} (h : j + 1 < (SerCo.children X).length)
    (L : List (HFObj N)) (ans : HFObj N) :
    RelabelCo.resume (X, j, L) ans = .call (SerCo.children X)[j + 1] (X, j + 1, L ++ [ans]) := by
  unfold RelabelCo.resume
  simp only [h, dite_true]

/-- The resume transition at the last entry of a node. -/
theorem resume_last {N : ℕ} {X : HFObj N} {j : ℕ} (h : ¬j + 1 < (SerCo.children X).length)
    (L : List (HFObj N)) (ans : HFObj N) :
    RelabelCo.resume (X, j, L) ans = .done (RelabelCo.finishNode X (L ++ [ans])) := by
  unfold RelabelCo.resume
  simp only [h, dite_false]

set_option maxHeartbeats 1600000 in
/-- The first part of the resume transition: the tag of the node at the frontier `f`, the
extended answers after it, the tag in `tg`. -/
private theorem resumePre_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 68) {N f : ℕ} {X : HFObj N}
    {j : ℕ} {L : List (HFObj N)} {ans : HFObj N} {Ps Pb PX : ℕ}
    (hf : x.regs frontier = f) (hPs : x.regs pa = Ps) (hPb : x.regs pb = Pb)
    (hst : RelabelStateAt w x.mem Ps (X, j, L) f) (hPX : x.mem Ps = PX)
    (hans : HFObjAt w x.mem Pb ans f) (hfit : Fits w (f + L.length + 3)) :
    ∃ y, ExecWithin w resumePre x y (7 * L.length + 30) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧ y.regs zero = 0 ∧
      y.regs xx = PX ∧ y.regs jj = j ∧ y.regs nd = f ∧ y.regs nacc = f + 1 ∧
      y.regs tg = x.mem PX ∧ y.regs frontier = f + L.length + 3 ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = x.mem PX ∧
      RelListAt w y.mem (f + 1) (L ++ [ans]) (f + L.length + 3) ∧
      (∀ q : Fin 68, q.val < 7 → q ≠ frontier → y.regs q = x.regs q) := by
  obtain ⟨hpf, hX, hj, hacc, -⟩ : Ps + 2 < f ∧ HFObjAt w x.mem (x.mem Ps) X f ∧
      x.mem (Ps + 1) = j ∧ RelListAt w x.mem (x.mem (Ps + 2)) L f ∧ j < f := hst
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
  have f8' : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hPs2 : Ps + 1 + 1 = Ps + 2 := by omega
  unfold resumePre
  wram_exec [hPs, hPX, hj, hPs2, hPA, hAlen, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update (Function.update x.mem f (x.mem PX)) (f + 1)
      (L.length + 1) := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin 68, q.val < 32 → q ≠ one → q ≠ two → q ≠ three → q ≠ zero →
      q ≠ xx → q ≠ a → q ≠ jj → q ≠ acc → q ≠ n → q ≠ nacc → q ≠ t → q ≠ tg → q ≠ nd →
      x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    have n₁ : q ≠ asrc := Fin.ne_of_val_ne (by show q.val ≠ 32; omega)
    have n₂ : q ≠ adst := Fin.ne_of_val_ne (by show q.val ≠ 33; omega)
    have n₃ : q ≠ alen := Fin.ne_of_val_ne (by show q.val ≠ 34; omega)
    subst hx₁; wram_simp
  have f9 : Fits w (PA + 1 + L.length) := hfit.of_le (by omega)
  have f10 : Fits w (f + 1 + 1 + L.length) := hfit.of_le (by omega)
  wram_call (wordCopy_exec_rename (rbank (k := 7) (by norm_num)) (rbank_injective _) x₁
      (s := PA + 1) (d := f + 1 + 1) (k := L.length)
      (by show x₁.regs asrc = PA + 1; subst hx₁; wram_simp)
      (by show x₁.regs adst = f + 1 + 1; subst hx₁; wram_simp)
      (by show x₁.regs alen = L.length; subst hx₁; wram_simp) f1 f9 f10 (Or.inl (by omega)))
    with y₂ ⟨hm₂, hk₂⟩
  have k₂ : ∀ q : Fin 68, q.val < 32 → y₂.regs q = x₁.regs q :=
    fun q hq => hk₂ q fun r => rbank_ne _ r q hq
  have y₂nacc : y₂.regs nacc = f + 1 := by rw [k₂ nacc (by simp)]; subst hx₁; wram_simp [hf]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hx₁; wram_simp
  have y₂n : y₂.regs n = L.length := by rw [k₂ n (by simp)]; subst hx₁; wram_simp [hPA, hAlen]
  have y₂pb : y₂.regs pb = Pb := by rw [k₂ pb (by simp)]; subst hx₁; wram_simp [hPb]
  have f11 : Fits w (f + 1 + 1 + L.length + 1) := hfit.of_le (by omega)
  wram_exec [y₂nacc, y₂one, y₂n, y₂pb]
  refine ⟨by wram_simp [y₂one], ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp [y₂nacc], ?_,
    by wram_simp [y₂nacc, y₂n]; omega, fun c hc => ?_, ?_, ?_, fun q hq hq' => ?_⟩
  · wram_simp; rw [k₂ two (by simp)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ three (by simp)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ zero (by simp)]; subst hx₁; wram_simp
  · wram_simp; rw [k₂ xx (by simp)]; subst hx₁; wram_simp [hPs, hPX]
  · wram_simp; rw [k₂ jj (by simp)]; subst hx₁; wram_simp [hPs, hj]
  · wram_simp; rw [k₂ nd (by simp)]; subst hx₁; wram_simp [hf]
  · wram_simp; rw [k₂ tg (by simp)]; subst hx₁; wram_simp [hPs, hPX]
  · wram_simp
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  · wram_simp
    rw [hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁, Function.update_of_ne (by omega),
      Function.update_self]
  · wram_simp
    have hrep := relList_append_rep (m' := Function.update y₂.mem (f + 1 + 1 + L.length) Pb)
      (F := f + 1) hacc hans (by omega)
      (by rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁,
          Function.update_self])
      (fun k hk => by
        rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_read hk, em₁,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
      (Function.update_self _ _ _)
      (fun c hc => by
        rw [Function.update_of_ne (by omega), hm₂, ArrayCopy.copyPrefix_outside (by omega), em₁,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    rw [show f + 1 + 1 + (L.length + 1) = f + L.length + 3 by omega] at hrep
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
    have h₁₃ : q ≠ nd := Fin.ne_of_val_ne (by show q.val ≠ 25; omega)
    wram_simp
    rw [k₂ q (by omega), g₁ q (by omega) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃]

set_option maxHeartbeats 6400000 in
/-- **The resume transition on the word RAM** (the contract `GTransitionCode.exec_resume`). -/
theorem resume_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 68) {N f : ℕ} {π : Equiv.Perm (Fin N)}
    {s : RelabelCo.St N}
    {ans : HFObj N} (hf : x.regs frontier = f) (hst : RelabelStateAt w x.mem (x.regs pa) s f)
    (hans : HFObjAt w x.mem (x.regs pb) ans f) (hfit : Fits w (f + resumeTime s ans)) :
    CitedRun w resumeCode x frontier [env, beta, half] f (resumeTime s ans)
      fun y => GYieldAt (relabelRep π) (relabelStateRep N) w y.mem (y.regs res)
        (RelabelCo.resume s ans) (y.regs frontier) := by
  obtain ⟨X, j, L⟩ := s
  obtain ⟨Ps, hPs⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs pb = v := ⟨_, rfl⟩
  rw [hPs] at hst
  rw [hPb] at hans
  obtain ⟨PX, hPX⟩ : ∃ v, x.mem Ps = v := ⟨_, rfl⟩
  have hX : HFObjAt w x.mem PX X f := by rw [← hPX]; exact hst.2.1
  have hjf : j < f := hst.2.2.2.2
  have hPXf := hfObjAt_lt hX
  have hRT : resumeTime (X, j, L) ans = 8 * L.length + 60 := rfl
  rw [hRT] at hfit ⊢
  obtain ⟨y₁, hy₁, y₁one, y₁two, y₁three, y₁zero, y₁xx, y₁jj, y₁nd, y₁nacc, y₁tg, y₁fr, hm₁,
    hnd₁, hacc₁, hk₁⟩ := resumePre_exec hw x hf hPs hPb hst hPX hans (hfit.of_le (by omega))
  obtain ⟨F1, hF1⟩ : ∃ v, f + L.length + 3 = v := ⟨_, rfl⟩
  rw [hF1] at y₁fr hacc₁
  have y₁env : y₁.regs env = x.regs env := hk₁ env (by decide) (by decide)
  have y₁beta : y₁.regs beta = x.regs beta := hk₁ beta (by decide) (by decide)
  have y₁half : y₁.regs half = x.regs half := hk₁ half (by decide) (by decide)
  have hmF : ∀ c < f, y₁.mem c = x.mem c := hm₁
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
    · show HFObjAt w _ _ _ _
      exact HFObjAt.tuple [] (by keysw_fin) (by keysw_fin) (by keysw_fin)
        (fun i hi => absurd hi (by simp))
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
    · show HFObjAt w _ _ _ _
      exact HFObjAt.tuple [] (by keysw_fin) (by keysw_fin) (by keysw_fin)
        (fun i hi => absurd hi (by simp))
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
        exact SerTrans.hfObjAt_transfer hchl (by keysw_fin)
          (fun c hc => by keysw_below; exact hmF c hc) (by keysw_fin)
      · show RelabelStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact SerTrans.hfObjAt_transfer (HFObjAt.tuple l hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_below; exact hmF c hc) (by keysw_fin)
        · exact relListAt_transfer hacc₁ (by keysw_fin) (fun c hc => by keysw_below)
            (by keysw_fin)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp [y₁env]
        · wram_simp [y₁beta]
        · wram_simp [y₁half]
    · rw [resume_last (X := .tuple l) hj]
      have hfin : RelabelCo.finishNode (.tuple l) (L ++ [ans]) = .tuple (L ++ [ans]) := rfl
      rw [hfin]
      have hnode : HFObjAt w y₁.mem f (.tuple (L ++ [ans])) F1 :=
        hfObjAt_tuple_of_relListAt hacc₁ (by rw [hnd₁, htag])
      have f4 : Fits w (F1 + 1 + 1) := hfit.of_le (by omega)
      wram_exec [htg2, y₁two, hn2, y₁xx, hlen₁, y₁jj, y₁one, hj, y₁fr, y₁nd]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin,
        by keysw_fin, fun c hc => by wram_simp; exact hmF c hc, ?_⟩
      · show HFObjAt w _ _ _ _
        exact SerTrans.hfObjAt_transfer hnode (by keysw_fin) (fun c hc => by keysw_below)
          (by keysw_fin)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp [y₁env]
        · wram_simp [y₁beta]
        · wram_simp [y₁half]
  | set l hp htag hlen hl =>
    have htg3 : y₁.regs tg = 3 := by rw [y₁tg, htag]
    have hn3 : ¬(3 : ℕ) < 2 := by norm_num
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
        exact SerTrans.hfObjAt_transfer hchl (by keysw_fin)
          (fun c hc => by keysw_below; exact hmF c hc) (by keysw_fin)
      · show RelabelStateAt w _ _ _ _
        refine ⟨by keysw_fin, ?_, by keysw_fin, ?_, by keysw_fin⟩
        · exact SerTrans.hfObjAt_transfer (HFObjAt.set l hp htag hlen hl) (by keysw_fin)
            (fun c hc => by keysw_below; exact hmF c hc) (by keysw_fin)
        · exact relListAt_transfer hacc₁ (by keysw_fin) (fun c hc => by keysw_below)
            (by keysw_fin)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp [y₁env]
        · wram_simp [y₁beta]
        · wram_simp [y₁half]
    · rw [resume_last (X := .set l) hj]
      have hfin : RelabelCo.finishNode (.set l) (L ++ [ans]) = .set (L ++ [ans]) := rfl
      rw [hfin]
      have hnode : HFObjAt w y₁.mem f (.set (L ++ [ans])) F1 :=
        hfObjAt_set_of_relListAt hacc₁ (by rw [hnd₁, htag])
      have f4 : Fits w (F1 + 1 + 1) := hfit.of_le (by omega)
      wram_exec [htg3, y₁two, hn3, y₁xx, hlen₁, y₁jj, y₁one, hj, y₁fr, y₁nd]
      refine ⟨⟨by keysw_fin, by keysw_fin, ?_⟩, by keysw_fin,
        by keysw_fin, fun c hc => by wram_simp; exact hmF c hc, ?_⟩
      · show HFObjAt w _ _ _ _
        exact SerTrans.hfObjAt_transfer hnode (by keysw_fin) (fun c hc => by keysw_below)
          (by keysw_fin)
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · wram_simp [y₁env]
        · wram_simp [y₁beta]
        · wram_simp [y₁half]

end RelabelTrans

end ShortestVectorLIP.WordRAM.SW19W
