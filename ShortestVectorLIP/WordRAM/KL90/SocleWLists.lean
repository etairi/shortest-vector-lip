import ShortestVectorLIP.WordRAM.KL90.SocleWCodes
import ShortestVectorLIP.WordRAM.Groups.SocleFactors

/-!
# [KL90] stage W5 on the word RAM: lists of generator lists

The socle factors and the chief series are lists of generator lists (`PermListListAt`: a length
cell, then pointers to `PermListAt` lists). This file gives the two list operations the loops of
stage W5 use. No result of the paper is proved here.

## Programs

* `PermListAppendW.program` (`WordRAM/Groups/SocleFactors.lean`, 12 registers `pa 0, pb 1,
  frontier 2, res 3, …`) copies the pointer arrays of its two inputs; `llAppend_exec`: on lists of
  lists it writes `L₁ ++ L₂` (`PermListListAt`, pointers shared) at the frontier `f`, within
  `7 (|L₁| + |L₂|) + 18` instructions, the frontier ending at `f + 1 + |L₁| + |L₂|`
  (`llAppend_exec_rename` on renamed registers).
* `FlattenW` (`16 + 12` registers: `pL 0, frontier 1, res 2, …`; `PermListAppendW` in the bank at
  `16`): from a list of lists `L` (`PermListListAt`), the flat list `L.flatten` (`PermListAt`,
  pointers shared), by appending the entries one by one; `time l a`, `alloc l a` for `l` entries of
  at most `a` generators.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

section LLAppend

open PermListAppendW

/-- A list of lists below `f` is below every larger frontier. -/
theorem permListListAt_le {w : ℕ} {m : ℕ → ℕ} {p N f f' : ℕ}
    {L : List (List (Equiv.Perm (Fin N)))} (h : PermListListAt w m p L f) (hf : f ≤ f') :
    PermListListAt w m p L f' :=
  ⟨by have := h.1; omega, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **Concatenation of two lists of lists** (`L₁ ++ L₂`) by `PermListAppendW.program`: with `L₁`,
`L₂` at `pa`, `pb` (`PermListListAt`) below the frontier `f` and `f + 1 + |L₁| + |L₂|` fitting a
word, the program writes `L₁ ++ L₂` at `f` (pointers shared) within `7 (|L₁| + |L₂|) + 18`
instructions; the frontier ends at `f + 1 + |L₁| + |L₂|`, memory below `f` and the registers `pa`,
`pb` are unchanged. -/
theorem llAppend_exec {w : ℕ} (x : Data 12) {N f : ℕ} {l₁ l₂ : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs frontier = f) (h₁ : PermListListAt w x.mem (x.regs pa) l₁ f)
    (h₂ : PermListListAt w x.mem (x.regs pb) l₂ f)
    (hfit : Fits w (f + 1 + l₁.length + l₂.length)) :
    ∃ y, ExecWithin w program x y (time l₁.length l₂.length) ∧ y.regs res = f ∧
      PermListListAt w y.mem f (l₁ ++ l₂) (y.regs frontier) ∧
      y.regs frontier = f + 1 + l₁.length + l₂.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  have hA := h₁.1
  have hlA := h₁.2.1
  have hB := h₂.1
  have hlB := h₂.2.1
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fAB : Fits w (l₁.length + l₂.length) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fpa : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have fpb : Fits w (x.regs pb + 1) := hfit.of_le (by omega)
  have fd : Fits w (f + 1 + l₁.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hlA, hlB]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁m : ∀ a, a ≠ f → y₁.mem a = x.mem a := fun a ha => by subst hy₁; wram_simp
  have hy₁f : y₁.mem f = l₁.length + l₂.length := by subst hy₁; wram_simp
  obtain ⟨z₁, hz₁, hcp₁, hout₁, hreg₁⟩ := copy_exec na (by decide) (by decide) (by decide) y₁
    (s := x.regs pa + 1) (d := f + 1) (n := l₁.length)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by omega) fd
  refine WP.of_execWithin hz₁ ?_
  have z₁dst : z₁.regs dst = f + 1 := by
    rw [hreg₁ dst (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  have z₁na : z₁.regs na = l₁.length := by
    rw [hreg₁ na (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁nb : z₁.regs nb = l₂.length := by
    rw [hreg₁ nb (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁pb : z₁.regs pb = x.regs pb := by
    rw [hreg₁ pb (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁pa : z₁.regs pa = x.regs pa := by
    rw [hreg₁ pa (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁one : z₁.regs one = 1 := by
    rw [hreg₁ one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁res : z₁.regs res = f := by
    rw [hreg₁ res (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  wram_exec [z₁dst, z₁na, z₁pb, z₁one]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  have hfn : Fits w (f + 1 + l₁.length + l₂.length) := hfit
  obtain ⟨z₂, hz₂, hcp₂, hout₂, hreg₂⟩ := copy_exec nb (by decide) (by decide) (by decide) y₂
    (s := x.regs pb + 1) (d := f + 1 + l₁.length) (n := l₂.length)
    (by subst hy₂; wram_simp) (by subst hy₂; wram_simp) (by subst hy₂; wram_simp [z₁nb])
    (by subst hy₂; wram_simp [z₁one]) (by subst hy₂; wram_simp) (by omega) hfn
  refine WP.of_execWithin hz₂ ?_
  have z₂dst : z₂.regs dst = f + 1 + l₁.length := by
    rw [hreg₂ dst (by decide) (by decide) (by decide)]; subst hy₂; wram_simp
  have z₂nb : z₂.regs nb = l₂.length := by
    rw [hreg₂ nb (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [z₁nb]
  have z₂res : z₂.regs res = f := by
    rw [hreg₂ res (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [z₁res]
  have z₂pa : z₂.regs pa = x.regs pa := by
    rw [hreg₂ pa (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [z₁pa]
  have z₂pb : z₂.regs pb = x.regs pb := by
    rw [hreg₂ pb (by decide) (by decide) (by decide)]; subst hy₂; wram_simp [z₁pb]
  have hlow : ∀ a < f, z₂.mem a = x.mem a := fun a ha => by
    rw [hout₂ a (Or.inl (by omega)), em₂, hout₁ a (Or.inl (by omega)), hy₁m a (by omega)]
  have hcellf : z₂.mem f = l₁.length + l₂.length := by
    rw [hout₂ f (Or.inl (by omega)), em₂, hout₁ f (Or.inl (by omega)), hy₁f]
  have hcellA : ∀ i < l₁.length, z₂.mem (f + 1 + i) = x.mem (x.regs pa + 1 + i) := by
    intro i hi
    rw [hout₂ _ (Or.inl (by omega)), em₂, hcp₁ i hi, hy₁m _ (by omega)]
  have hcellB : ∀ i < l₂.length, z₂.mem (f + 1 + l₁.length + i) = x.mem (x.regs pb + 1 + i) := by
    intro i hi
    rw [hcp₂ i hi, em₂, hout₁ _ (Or.inl (by omega)), hy₁m _ (by omega)]
  wram_exec [z₂dst, z₂nb]
  refine ⟨by unfold time; omega, by wram_simp [z₂res], ⟨?_, ?_, fun k hk => ?_⟩, by wram_simp,
    fun a ha => by wram_simp; exact hlow a ha, by wram_simp [z₂pa], by wram_simp [z₂pb]⟩
  · wram_simp
    rw [List.length_append]
    omega
  · wram_simp
    rw [List.length_append]
    exact hcellf
  · wram_simp
    rw [List.length_append] at hk
    by_cases hkA : k < l₁.length
    · rw [List.getElem_append_left hkA, hcellA k hkA]
      exact ((h₁.2.2 k hkA).mono_mem hlow).mono (by omega)
    · have hkB : k - l₁.length < l₂.length := by omega
      have e : f + 1 + k = f + 1 + l₁.length + (k - l₁.length) := by omega
      rw [List.getElem_append_right (by omega), e, hcellB _ hkB]
      exact ((h₂.2.2 _ hkB).mono_mem hlow).mono (by omega)

/-- `llAppend_exec` for the program run on the registers chosen by an injective `g`. -/
theorem llAppend_exec_rename {r' w : ℕ} (g : Fin 12 → Fin r') (hg : g.Injective) (x : Data r')
    {N f : ℕ} {l₁ l₂ : List (List (Equiv.Perm (Fin N)))} (hf : x.regs (g frontier) = f)
    (h₁ : PermListListAt w x.mem (x.regs (g pa)) l₁ f)
    (h₂ : PermListListAt w x.mem (x.regs (g pb)) l₂ f)
    (hfit : Fits w (f + 1 + l₁.length + l₂.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l₁.length l₂.length) ∧ y.regs (g res) = f ∧
      PermListListAt w y.mem f (l₁ ++ l₂) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 1 + l₁.length + l₂.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (llAppend_exec (x.comap g) hf h₁ h₂ hfit)
  exact ⟨y, hy, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end LLAppend

/-! ### `FlattenW` -/

namespace FlattenW

/-- The bank of `PermListAppendW`: register `j` is register `16 + j`. -/
def abk (j : Fin 12) : Fin (16 + 12) := ⟨16 + j.val, by omega⟩

theorem abk_injective : abk.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abk] at this; exact Fin.ext (by omega)
theorem abk_ne (j : Fin 12) (i : Fin (16 + 12)) (hi : i.val < 16) : abk j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [abk] at this; omega

/-- Input: the list of lists `L` (kept). -/
abbrev pL : Fin (16 + 12) := ⟨0, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + 12) := ⟨1, by omega⟩
/-- Output: the address of `L.flatten`. -/
abbrev res : Fin (16 + 12) := ⟨2, by omega⟩
/-- Loop index. -/
abbrev kk : Fin (16 + 12) := ⟨3, by omega⟩
/-- `|L|`. -/
abbrev ln : Fin (16 + 12) := ⟨4, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + 12) := ⟨5, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + 12) := ⟨6, by omega⟩
/-- The accumulated list. -/
abbrev acc : Fin (16 + 12) := ⟨7, by omega⟩
/-- The current entry. -/
abbrev pe : Fin (16 + 12) := ⟨8, by omega⟩
/-- Scratch. -/
abbrev t : Fin (16 + 12) := ⟨9, by omega⟩
/-- Bank register `PermListAppendW.pa`. -/
abbrev aPa : Fin (16 + 12) := abk PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aPb : Fin (16 + 12) := abk PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aFr : Fin (16 + 12) := abk PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aRes : Fin (16 + 12) := abk PermListAppendW.res

/-- One entry: append it to the accumulated list. -/
def body : Code .standard (16 + 12) := ram[
  pe ← pL + one; pe ← pe + kk; pe ← *pe;
  aPa ← acc; aPb ← pe; aFr ← frontier; ⟪PermListAppendW.program.rename abk⟫;
  acc ← aRes; frontier ← aFr; kk ← kk + one ]

/-- All entries. -/
def loop : Code .standard (16 + 12) := .loop (.lt kk ln) body

/-- **Flattening** a list of lists. -/
def program : Code .standard (16 + 12) := ram[
  one ← #1; zero ← #0; acc ← frontier; *acc ← zero; t ← frontier + one; frontier ← t;
  ln ← *pL; kk ← #0; ⟪loop⟫; res ← acc ]

/-- The cells of one entry, for `l` entries of at most `a` generators. -/
def stepB (l a : ℕ) : ℕ := 1 + l * a + a

/-- **The instruction bound** for `l` entries of at most `a` generators. -/
def time (l a : ℕ) : ℕ := l * (7 * (l * a + a) + 18 + 12 + 2) + 20

/-- **The cells allocated** for `l` entries of at most `a` generators. -/
def alloc (l a : ℕ) : ℕ := 1 + l * stepB l a

theorem time_mono {l l' a a' : ℕ} (hl : l ≤ l') (ha : a ≤ a') : time l a ≤ time l' a' := by
  unfold time
  have h1 : l * a ≤ l' * a' := Nat.mul_le_mul hl ha
  have h2 : l * (7 * (l * a + a) + 18 + 12 + 2) ≤ l' * (7 * (l' * a' + a') + 18 + 12 + 2) :=
    Nat.mul_le_mul hl (by omega)
  omega

theorem alloc_mono {l l' a a' : ℕ} (hl : l ≤ l') (ha : a ≤ a') : alloc l a ≤ alloc l' a' := by
  unfold alloc stepB
  have h1 : l * a ≤ l' * a' := Nat.mul_le_mul hl ha
  have h2 : l * (1 + l * a + a) ≤ l' * (1 + l' * a' + a') := Nat.mul_le_mul hl (by omega)
  omega

/-- The flattened prefix has at most `k a` generators. -/
theorem length_flatten_take_le {N : ℕ} {L : List (List (Equiv.Perm (Fin N)))} {a : ℕ}
    (hLa : ∀ e ∈ L, e.length ≤ a) (k : ℕ) : (L.take k).flatten.length ≤ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < L.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append,
        List.length_append, List.flatten_singleton]
      have := hLa _ (List.getElem_mem hk)
      rw [Nat.succ_mul]
      omega
    · rw [List.take_of_length_le (by omega)] at ih ⊢
      rw [Nat.succ_mul]
      omega

/-- The loop invariant after `k` entries. -/
structure Inv (w : ℕ) (x : Data (16 + 12)) {N : ℕ} (L : List (List (Equiv.Perm (Fin N))))
    (f a : ℕ) (k : ℕ) (y : Data (16 + 12)) : Prop where
  pL_eq : y.regs pL = x.regs pL
  ln_eq : y.regs ln = L.length
  one_eq : y.regs one = 1
  acc_at : PermListAt w y.mem (y.regs acc) (L.take k).flatten (y.regs frontier)
  fr_lo : f ≤ y.regs frontier
  fr_hi : y.regs frontier ≤ f + 1 + k * stepB L.length a
  mem_lt : ∀ b < f, y.mem b = x.mem b

set_option maxHeartbeats 4000000 in
/-- **One entry.** -/
theorem body_step {w : ℕ} (x : Data (16 + 12)) {N f a : ℕ} {L : List (List (Equiv.Perm (Fin N)))}
    (hL : PermListListAt w x.mem (x.regs pL) L f) (hLa : ∀ e ∈ L, e.length ≤ a)
    (hfit : Fits w (f + alloc L.length a)) (y : Data (16 + 12))
    (hy : Inv w x L f a (y.regs kk) y) (hlt : y.regs kk < L.length) :
    ∃ z, ExecWithin w body y z (7 * (L.length * a + a) + 18 + 12) ∧
      Inv w x L f a (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hpL, hln, h1, hacc, hflo, hfhi, hmlo⟩ := hy
  obtain ⟨F, hF⟩ : ∃ v, y.regs frontier = v := ⟨_, rfl⟩
  rw [hF] at hacc hflo hfhi
  have hal : alloc L.length a = 1 + L.length * stepB L.length a := rfl
  have hkB : (k + 1) * stepB L.length a ≤ L.length * stepB L.length a :=
    Nat.mul_le_mul_right _ hlt
  have hexp : (k + 1) * stepB L.length a = k * stepB L.length a + stepB L.length a := by ring
  have hLy : PermListListAt w y.mem (x.regs pL) L F :=
    permListListAt_le (hL.mono_mem hmlo) hflo
  have he : PermListAt w y.mem (y.mem (x.regs pL + 1 + k)) L[k] F := hLy.2.2 k hlt
  have hpk : x.regs pL + 1 + k < F := by have := hLy.1; omega
  have fpk : Fits w (x.regs pL + 1 + k) := hfit.of_le (by omega)
  have fp1 : Fits w (x.regs pL + 1) := fpk.of_le (Nat.le_add_right _ _)
  have hacclen : (L.take k).flatten.length ≤ k * a := length_flatten_take_le hLa k
  have hka : k * a ≤ L.length * a := Nat.mul_le_mul_right _ hlt.le
  have hek : L[k].length ≤ a := hLa _ (List.getElem_mem hlt)
  have hstep : stepB L.length a = 1 + L.length * a + a := rfl
  have b1 : aPa ≠ aPb := by decide
  have b2 : aPa ≠ aFr := by decide
  have b3 : aPb ≠ aFr := by decide
  unfold body
  wram_exec [hpL, h1, hk]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermListAppendW.exec_rename abk abk_injective y₁ (l₁ := (L.take k).flatten)
      (l₂ := L[k]) (f := F)
      (by show y₁.regs aFr = F; subst hy₁; wram_simp [hF])
      (by show PermListAt w y₁.mem (y₁.regs aPa) _ F; rw [em₁]; subst hy₁; wram_simp; exact hacc)
      (by show PermListAt w y₁.mem (y₁.regs aPb) L[k] F; rw [em₁]; subst hy₁; wram_simp [hpL, hk]
          exact he)
      (hfit.of_le (by omega)))
    with y₂ ⟨hres₂, hl₂, hfr₂, hmem₂, -, -, hout₂⟩
  have k₂ : ∀ q : Fin (16 + 12), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun j => abk_ne j q hq
  have hnext : (L.take (k + 1)).flatten = (L.take k).flatten ++ L[k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.flatten_append,
      List.flatten_singleton]
  have v : ∀ q : Fin (16 + 12), q.val < 16 → q ≠ pe → y₂.regs q = y.regs q := by
    intro q hq e
    rw [k₂ q hq]
    have e1 : ∀ j, abk j ≠ q := fun j => abk_ne j q hq
    subst hy₁; wram_simp
  wram_exec [hres₂, hfr₂, v kk (by simp) (by simp), hk, v one (by simp) (by simp), h1]
  refine ⟨by unfold PermListAppendW.time; omega, ⟨by wram_simp [v pL (by simp) (by simp), hpL], by wram_simp [v ln (by simp) (by simp), hln],
    by wram_simp [v one (by simp) (by simp), h1], ?_, by wram_simp; omega, ?_,
    fun b hb => by wram_simp; rw [hmem₂ b (by omega), em₁, hmlo b hb]⟩, by wram_simp⟩
  · wram_simp
    rw [hnext]
    rw [hfr₂] at hl₂
    exact hl₂
  · wram_simp
    rw [Nat.add_mul, Nat.one_mul]
    omega

set_option maxHeartbeats 4000000 in
/-- **Flattening.** With a list of lists `L` at `pL` (`PermListListAt`, entries of at most `a`
generators) below the frontier `f`, and `f + alloc |L| a` fitting a word, the program writes
`L.flatten` (`PermListAt`, pointers shared) at the address in `res`, within `time |L| a`
instructions and `alloc |L| a` cells. -/
theorem exec {w : ℕ} (x : Data (16 + 12)) {N f a : ℕ} {L : List (List (Equiv.Perm (Fin N)))}
    (hf : x.regs frontier = f) (hL : PermListListAt w x.mem (x.regs pL) L f)
    (hLa : ∀ e ∈ L, e.length ≤ a) (hfit : Fits w (f + alloc L.length a)) :
    ∃ y, ExecWithin w program x y (time L.length a) ∧
      PermListAt w y.mem (y.regs res) L.flatten (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc L.length a ∧ (∀ b < f, y.mem b = x.mem b) ∧
      y.regs pL = x.regs pL := by
  have hal : alloc L.length a = 1 + L.length * stepB L.length a := rfl
  have hpL : x.regs pL < f := by have := hL.1; omega
  have fpL : Fits w (x.regs pL) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hlen : x.mem (x.regs pL) = L.length := hL.2.1
  unfold program time
  wram_exec [hf, hlen]
  refine WP.name fun y hy => ?_
  have hyc : y.regs kk = 0 := by subst hy; wram_simp
  have hI₀ : Inv w x L f a (y.regs kk) y := by
    rw [hyc]
    subst hy
    refine ⟨by wram_simp, by wram_simp [hlen], by wram_simp, ?_, by wram_simp [hf]; omega,
      by wram_simp [hf]; omega, fun b hb => by wram_simp⟩
    wram_simp [hf]
    exact ⟨by simp, by simp, fun k hk => by simp at hk⟩
  obtain ⟨z, hz, hIz, -⟩ := ExecWithin.loop_count (index := kk) (limit := ln) (body := body)
    (Inv w x L f a) (fun y hy => hy.ln_eq)
    (fun y hy hlt => body_step x hL hLa hfit y hy hlt) (by omega) hI₀
  rw [hyc, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hacc := hIz.acc_at
  rw [List.take_of_length_le (le_refl _)] at hacc
  wram_exec
  refine ⟨by wram_simp; exact hacc, by wram_simp; exact hIz.fr_lo,
    by wram_simp; have := hIz.fr_hi; omega, fun b hb => by wram_simp; exact hIz.mem_lt b hb,
    by wram_simp; exact hIz.pL_eq⟩

/-- `FlattenW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename {r' w : ℕ} (g : Fin (16 + 12) → Fin r') (hg : g.Injective) (x : Data r')
    {N f a : ℕ} {L : List (List (Equiv.Perm (Fin N)))} (hf : x.regs (g frontier) = f)
    (hL : PermListListAt w x.mem (x.regs (g pL)) L f) (hLa : ∀ e ∈ L, e.length ≤ a)
    (hfit : Fits w (f + alloc L.length a)) :
    ∃ y, ExecWithin w (program.rename g) x y (time L.length a) ∧
      PermListAt w y.mem (y.regs (g res)) L.flatten (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc L.length a ∧
      (∀ b < f, y.mem b = x.mem b) ∧ y.regs (g pL) = x.regs (g pL) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hL hLa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end FlattenW

end ShortestVectorLIP.WordRAM.KL90W
