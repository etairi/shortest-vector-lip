import SingleExponentialLIP.WordRAM.OracleContracts
import SingleExponentialLIP.Algorithm.SocleFactors
import CslibFrontier.Computability.WordRAM.CountingLoop

/-!
# The simple factors of the socle on the word RAM (Lemma 10, first paragraph)

The proof of Lemma 10 computes the socle of `Ḡ = G/R` by problem P15(i) of [KL90] and recovers
its simple factors by repeatedly taking a minimal normal subgroup of the remaining direct product
(P11(iii), the first term of a chief series) and replacing that product by its centralizer of the
chosen factor (P6(i)). The Level-F function is `Algorithm.socleFactorsF`
(`Algorithm/SocleFactors.lean`, fuel `N²` for degree `N`). This file is its word-RAM (Level W)
counterpart: a program that calls the three cited programs, given as the contracts
`QuotientSocleCode O15`, `QuotientChiefSeriesCode O11` and `QuotientCentralizerCode O6` of
`WordRAM/OracleContracts.lean` (structure arguments, run in a register bank through `rename`), and
computes `socleFactorsF O15 O11 O6 gG gR` exactly: the same factors in the same order, with the
same oracle calls. It proves no new mathematics; correctness of the output is
`socleFactorsF_spec`.

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the initial
frontier `f` is written, new data lie in `[f, frontier)`, and every cell read is written first.
Each program has a main theorem `exec` and a form `exec_rename` on injectively renamed registers.

## Representation

Inputs are generator lists (`PermListAt`) below `f` and the degree `N` in a register (the lists may
be empty, so `N` cannot be read from memory). The output is a list of lists (`PermListListAt`) at
`f`: the cell `f` holds the number of factors, the cell `f + 1 + j` a pointer to the generators of
the `j`-th factor, which are the first terms of the chief series returned by P11(iii) and lie in
the oracles' output (shared, not copied).

The contracts allow an oracle output to use any cells below the frontier of its call, including
reserved cells not yet written. The `N² + 1` output cells are therefore reserved and filled with the
sentinel `2^w - 1` before any call: every cell of a list of permutations below a frontier `F` holds
a value below `F` (a length, a pointer, the degree or an entry; `PermAt.congr_lt`,
`PermListAt.congr_lt`, `PermListListAt.congr_lt`), and every frontier fits a word, so no output can
use a cell holding the sentinel, and overwriting it later keeps all outputs valid. The program
reads the word size once (`width%`) to compute the sentinel.

## Programs

* `PermListAppendW` (12 registers `pa 0, pb 1, frontier 2, res 3, …`): the list `l₁ ++ l₂` at `f`
  (`PermListAt`, pointers shared with the inputs); `time la lb = 7 (la + lb) + 18`, frontier
  `f + 1 + la + lb`.
* `SocleFactorsW` (`32 + bk C15 C11 C6` registers: own registers `pG 0, pR 1, nn 2, beta 3, half 4,
  frontier 5, res 6, …, 19`, `PermListAppendW` in the bank `20, …, 31`, and the three oracle programs
  in the shared bank `32, …` (`obank`)): reserve and fill the output cells, call P15(i) on `(gG, gR)`,
  then, while fuel remains (`N²`, as `socleFactorsLoop`): concatenate `gP ++ gR`, call P11(iii) on
  `(gP ++ gR, gR)`; if the chief series is trivial, stop; otherwise record its first term `gT` and
  call P6(i) on `(gG, gR, gP, gT)` for the next `gP`. Finally write the number of factors at `f`.

## Costs

The costs follow the Level-F recursion: `loopTime` and `loopAlloc` charge each iteration the
concatenation (`7 (|gP| + |gR|) + 18`), the cited bound of P11(iii) at its actual input
`permListsSize [gP ++ gR, gR]`, and, unless the loop stops there, the cited bound of P6(i) at its
actual input `permListsSize [gG, gR, gP, gT]`, plus constants;
`time = (c₁₅ (N + |gG| + |gR| + 1))^c₁₅ + loopTime (N²) + 5 N² + 40` and
`alloc = 1 + N² + (c₁₅ (N + |gG| + |gR| + 1))^c₁₅ + loopAlloc (N²)`, with `alloc ≤ time`
(`alloc_le_time`). At most `N²` iterations run, each with at most two oracle calls.

Closed forms (`time_le_of_traceLe`): if every product `gP` along the run has at most `B`
generators, then `time ≤ (c₁₅ (N + |gG| + |gR| + 1))^c₁₅ + N² · iterTimeBound B + 5 N² + 42`, where
`iterTimeBound` bounds the first term `gT` through `run_size` of P11(iii)
(`length_le_of_head?_eq_some`). The sizes of the products are only controlled by the contracts'
`run_size`: P15(i) bounds the socle, but `run_size` of `QuotientCentralizerCode` bounds the next
product by a polynomial in `|gA| + |gB|`, i.e. in the current product. Iterated `N²` times this gives
`prodBound … (N²)` (`time_le_prodBound`), in general doubly exponential in `N²`. A polynomial bound
follows from a uniform bound on the outputs of P6(i) (`time_le_of_run_length_le`), for instance from
`run_size` of `QuotientCentralizerCode` stated with `permListsSize [gG, gK]` instead of
`permListsSize [gG, gK, gA, gB]` (an implementation can prune its output modulo `K` to at most
`log₂ N! ≤ N²` generators in polynomial time).

## Main results

* `PermListAppendW.exec`, `PermListAppendW.exec_rename`.
* `SocleFactorsW.exec`: the program writes `socleFactorsF O15 O11 O6 gG gR` at `f` within
  `time C15 C11 C6 gG gR` instructions, allocating at most `alloc C15 C11 C6 gG gR` cells;
  `SocleFactorsW.exec_rename`, and `SocleFactorsW.exec_citedRun` (the `CitedRun` shape).
* `SocleFactorsW.time_le_of_traceLe`, `time_le_of_run_length_le`, `time_le_prodBound`,
  `alloc_le_time`, and the footprint lemmas `PermAt.congr_lt`, `PermListAt.congr_lt`,
  `PermListListAt.congr_lt`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Footprints of permutation lists -/

section Footprint

variable {w : ℕ} {m m' : ℕ → ℕ} {F : ℕ}

/-- **Footprint.** Every cell of a permutation below `F` holds a value below `F` (the degree or an
entry), so changing only cells whose value is at least `F` keeps the permutation. -/
theorem PermAt.congr_lt {p N : ℕ} {σ : Equiv.Perm (Fin N)} (h : PermAt w m p σ F)
    (hm : ∀ a, m a < F → m' a = m a) : PermAt w m' p σ F := by
  obtain ⟨hp, hN, hσ⟩ := h
  refine ⟨hp, ?_, fun i => ?_⟩
  · rw [hm p (by omega), hN]
  · have hi : m (p + 1 + (i : ℕ)) < F := by
      rw [hσ i]
      have := (σ i).2
      omega
    rw [hm _ hi, hσ i]

/-- **Footprint.** Every cell of a list of permutations below `F` holds a value below `F` (the
length, a pointer, or a cell of a permutation), so changing only cells whose value is at least `F`
keeps the list. -/
theorem PermListAt.congr_lt {q N : ℕ} {l : List (Equiv.Perm (Fin N))}
    (h : PermListAt w m q l F) (hm : ∀ a, m a < F → m' a = m a) : PermListAt w m' q l F := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  have hP := hl k hk
  have hlt : m (q + 1 + k) < F := by
    have := hP.1
    omega
  rw [hm _ hlt]
  exact hP.congr_lt hm

/-- **Footprint.** The same for a list of lists of permutations. -/
theorem PermListListAt.congr_lt {q N : ℕ} {L : List (List (Equiv.Perm (Fin N)))}
    (h : PermListListAt w m q L F) (hm : ∀ a, m a < F → m' a = m a) :
    PermListListAt w m' q L F := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  have hP := hL k hk
  have hlt : m (q + 1 + k) < F := by
    have := hP.1
    omega
  rw [hm _ hlt]
  exact hP.congr_lt hm

end Footprint

/-! ### Concatenating two lists of permutations -/

namespace PermListAppendW

/-- Input: the address of the first list (`PermListAt`; preserved). -/
abbrev pa : Fin 12 := 0
/-- Input: the address of the second list (`PermListAt`; preserved). -/
abbrev pb : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- Output: the address of the concatenation, the initial frontier. -/
abbrev res : Fin 12 := 3
/-- The length of the first list. -/
abbrev na : Fin 12 := 4
/-- The length of the second list. -/
abbrev nb : Fin 12 := 5
/-- Loop index. -/
abbrev kk : Fin 12 := 6
/-- Scratch. -/
abbrev t : Fin 12 := 7
/-- Scratch. -/
abbrev u : Fin 12 := 8
/-- Constant one. -/
abbrev one : Fin 12 := 9
/-- The address of the first copied pointer. -/
abbrev src : Fin 12 := 10
/-- The address of the first written pointer. -/
abbrev dst : Fin 12 := 11

/-- Copy one pointer. -/
def body : Code .standard 12 := ram[ t ← src + kk; t ← *t; u ← dst + kk; *u ← t; kk ← kk + one ]

/-- Copy the pointers of the first list. -/
def loopA : Code .standard 12 := .loop (.lt kk na) body

/-- Copy the pointers of the second list. -/
def loopB : Code .standard 12 := .loop (.lt kk nb) body

/-- Write the length `|l₁| + |l₂|` at the frontier, then the pointers of `l₁` and of `l₂`. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; na ← *pa; nb ← *pb; t ← na + nb; *res ← t;
  dst ← res + one; src ← pa + one; kk ← #0; ⟪loopA⟫;
  dst ← dst + na; src ← pb + one; kk ← #0; ⟪loopB⟫;
  t ← dst + nb; frontier ← t ]

/-- The instruction bound for lists of lengths `la` and `lb`. -/
def time (la lb : ℕ) : ℕ := 7 * (la + lb) + 18

/-- **The copying loop.** With `s` in `src`, `d` in `dst`, `n` in the limit register, `1` in `one`
and `0` in `kk`, and the source block `[s, s + n)` below the destination, the loop copies the `n`
words within `7 n + 2` instructions; it changes no other cell and only the registers `t`, `u`,
`kk`. -/
theorem copy_exec {w : ℕ} (lim : Fin 12) (hl₁ : lim ≠ t) (hl₂ : lim ≠ u) (hl₃ : lim ≠ kk)
    (y : Data 12) {s d n : ℕ} (hs : y.regs src = s) (hd : y.regs dst = d)
    (hn : y.regs lim = n) (h1 : y.regs one = 1) (hk : y.regs kk = 0) (hsd : s + n ≤ d)
    (hfit : Fits w (d + n)) :
    ∃ z, ExecWithin w (.loop (.lt kk lim) body) y z (7 * n + 2) ∧
      (∀ i < n, z.mem (d + i) = y.mem (s + i)) ∧
      (∀ a, (a < d ∨ d + n ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ t → i ≠ u → i ≠ kk → z.regs i = y.regs i := by
  have hbody : ∀ z : Data 12, ((∀ i < z.regs kk, z.mem (d + i) = y.mem (s + i)) ∧
      (∀ a, (a < d ∨ d + z.regs kk ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ t → i ≠ u → i ≠ kk → z.regs i = y.regs i) → z.regs kk < n →
      ∃ z', ExecWithin w body z z' 5 ∧
        ((∀ i < z.regs kk + 1, z'.mem (d + i) = y.mem (s + i)) ∧
          (∀ a, (a < d ∨ d + (z.regs kk + 1) ≤ a) → z'.mem a = y.mem a) ∧
          ∀ i, i ≠ t → i ≠ u → i ≠ kk → z'.regs i = y.regs i) ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨hcp, hout, hregs⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
    rw [hj] at hcp hout hlt ⊢
    have zs : z.regs src = s := (hregs src (by decide) (by decide) (by decide)).trans hs
    have zd : z.regs dst = d := (hregs dst (by decide) (by decide) (by decide)).trans hd
    have z1 : z.regs one = 1 := (hregs one (by decide) (by decide) (by decide)).trans h1
    have zsj : z.mem (s + j) = y.mem (s + j) := hout _ (Or.inl (by omega))
    have f1 : Fits w (s + j) := hfit.of_le (by omega)
    have f2 : Fits w (d + j) := hfit.of_le (by omega)
    have f3 : Fits w (j + 1) := hfit.of_le (by omega)
    unfold body
    wram_exec [zs, hj, zsj, zd, z1]
    refine ⟨⟨fun i hi => ?_, fun a ha => ?_, fun i h₁ h₂ h₃ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp
        exact hcp i hi
      · wram_simp
    · wram_simp
      exact hout a (by omega)
    · wram_simp
      exact hregs i h₁ h₂ h₃
  obtain ⟨z, hz, ⟨hcp, hout, hregs⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := lim)
    (body := body) (N := n) (T := 5)
    (fun j z => (∀ i < j, z.mem (d + i) = y.mem (s + i)) ∧
      (∀ a, (a < d ∨ d + j ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ t → i ≠ u → i ≠ kk → z.regs i = y.regs i)
    (fun z hz => (hz.2.2 lim hl₁ hl₂ hl₃).trans hn) hbody (by rw [hk]; exact Nat.zero_le _)
    ⟨fun i hi => absurd hi (by rw [hk]; omega), fun a _ => rfl, fun i _ _ _ => rfl⟩
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), hcp, fun a ha => hout a ha, hregs⟩

/-- **Concatenation of two lists of permutations** (`l₁ ++ l₂`). With lists `l₁`, `l₂` at `pa`,
`pb` (`PermListAt`) below the frontier `f` and `f + 1 + |l₁| + |l₂|` fitting a word, the program
writes the list `l₁ ++ l₂` at `f` (its pointers are those of the inputs) within
`7 (|l₁| + |l₂|) + 18` instructions; the frontier ends at `f + 1 + |l₁| + |l₂|`, and memory below
`f` and the registers `pa`, `pb` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} {l₁ l₂ : List (Equiv.Perm (Fin N))}
    (hf : x.regs frontier = f) (h₁ : PermListAt w x.mem (x.regs pa) l₁ f)
    (h₂ : PermListAt w x.mem (x.regs pb) l₂ f) (hfit : Fits w (f + 1 + l₁.length + l₂.length)) :
    ∃ y, ExecWithin w program x y (time l₁.length l₂.length) ∧ y.regs res = f ∧
      PermListAt w y.mem f (l₁ ++ l₂) (y.regs frontier) ∧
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
  -- the memory after both copies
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

/-- `PermListAppendW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename {r' w : ℕ} (g : Fin 12 → Fin r') (hg : g.Injective) (x : Data r') {N f : ℕ}
    {l₁ l₂ : List (Equiv.Perm (Fin N))} (hf : x.regs (g frontier) = f)
    (h₁ : PermListAt w x.mem (x.regs (g pa)) l₁ f) (h₂ : PermListAt w x.mem (x.regs (g pb)) l₂ f)
    (hfit : Fits w (f + 1 + l₁.length + l₂.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l₁.length l₂.length) ∧ y.regs (g res) = f ∧
      PermListAt w y.mem f (l₁ ++ l₂) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 1 + l₁.length + l₂.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf h₁ h₂ hfit)
  exact ⟨y, hy, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end PermListAppendW

/-! ### The socle factors -/

namespace SocleFactorsW

open Algorithm

variable {O15 : QuotientSocleOracle} {O11 : QuotientChiefSeriesOracle}
  {O6 : QuotientCentralizerOracle}

/-- The size of the register bank shared by the three oracle programs (the sum of their register
counts; the maximum would do). -/
def bk (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : ℕ :=
  C15.r + C11.r + C6.r

/-- Input: the address of the generators `gG` of `G` (`PermListAt`; preserved). -/
abbrev pG {M : ℕ} : Fin (32 + M) := ⟨0, by omega⟩
/-- Input: the address of the generators `gR` of `R` (`PermListAt`; preserved). -/
abbrev pR {M : ℕ} : Fin (32 + M) := ⟨1, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn {M : ℕ} : Fin (32 + M) := ⟨2, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (32 + M) := ⟨3, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (32 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (32 + M) := ⟨5, by omega⟩
/-- Output: the address of the list of factors, the initial frontier. -/
abbrev res {M : ℕ} : Fin (32 + M) := ⟨6, by omega⟩
/-- The fuel `N²`. -/
abbrev fuel {M : ℕ} : Fin (32 + M) := ⟨7, by omega⟩
/-- Loop index (the fuel used). -/
abbrev kk {M : ℕ} : Fin (32 + M) := ⟨8, by omega⟩
/-- The number of factors found. -/
abbrev cnt {M : ℕ} : Fin (32 + M) := ⟨9, by omega⟩
/-- The address of the generators of the current product `P` (modulo `R`). -/
abbrev pP {M : ℕ} : Fin (32 + M) := ⟨10, by omega⟩
/-- The address of the concatenation `gP ++ gR`. -/
abbrev pQ {M : ℕ} : Fin (32 + M) := ⟨11, by omega⟩
/-- The address of the chief series of `P/R`. -/
abbrev pL {M : ℕ} : Fin (32 + M) := ⟨12, by omega⟩
/-- The address of the generators of its first term. -/
abbrev pT {M : ℕ} : Fin (32 + M) := ⟨13, by omega⟩
/-- Scratch. -/
abbrev tmp {M : ℕ} : Fin (32 + M) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (32 + M) := ⟨15, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (32 + M) := ⟨16, by omega⟩
/-- The length of the chief series. -/
abbrev lenL {M : ℕ} : Fin (32 + M) := ⟨17, by omega⟩
/-- The sentinel `2^w - 1`. -/
abbrev vv {M : ℕ} : Fin (32 + M) := ⟨18, by omega⟩
/-- The number of reserved cells `N² + 1`. -/
abbrev lim {M : ℕ} : Fin (32 + M) := ⟨19, by omega⟩

/-- The bank of `PermListAppendW`: its register `j` is register `20 + j`. -/
def abank {M : ℕ} (j : Fin 12) : Fin (32 + M) := ⟨20 + j.val, by have := j.2; omega⟩

/-- Bank register `PermListAppendW.pa`. -/
abbrev aA {M : ℕ} : Fin (32 + M) := abank PermListAppendW.pa
/-- Bank register `PermListAppendW.pb`. -/
abbrev aB {M : ℕ} : Fin (32 + M) := abank PermListAppendW.pb
/-- Bank register `PermListAppendW.frontier`. -/
abbrev aF {M : ℕ} : Fin (32 + M) := abank PermListAppendW.frontier
/-- Bank register `PermListAppendW.res`. -/
abbrev aR {M : ℕ} : Fin (32 + M) := abank PermListAppendW.res

/-- The oracle bank: register `i` of an oracle program is register `32 + i`. -/
def obank {k M : ℕ} (h : k ≤ M) (i : Fin k) : Fin (32 + M) :=
  ⟨32 + i.val, by have := i.2; omega⟩

/-- The registers of P15(i) fit the bank. -/
theorem le15 (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : C15.r ≤ bk C15 C11 C6 := by
  unfold bk; omega

/-- The registers of P11(iii) fit the bank. -/
theorem le11 (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : C11.r ≤ bk C15 C11 C6 := by
  unfold bk; omega

/-- The registers of P6(i) fit the bank. -/
theorem le6 (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : C6.r ≤ bk C15 C11 C6 := by
  unfold bk; omega

section Roles

variable {C15 : QuotientSocleCode O15} {C11 : QuotientChiefSeriesCode O11}
  {C6 : QuotientCentralizerCode O6}

/-- Bank register `C15.pG`. -/
abbrev sG : Fin (32 + bk C15 C11 C6) := obank (le15 C15 C11 C6) C15.pG
/-- Bank register `C15.pK`. -/
abbrev sK : Fin (32 + bk C15 C11 C6) := obank (le15 C15 C11 C6) C15.pK
/-- Bank register `C15.beta`. -/
abbrev sB : Fin (32 + bk C15 C11 C6) := obank (le15 C15 C11 C6) C15.beta
/-- Bank register `C15.half`. -/
abbrev sH : Fin (32 + bk C15 C11 C6) := obank (le15 C15 C11 C6) C15.half
/-- Bank register `C15.frontier`. -/
abbrev sF : Fin (32 + bk C15 C11 C6) := obank (le15 C15 C11 C6) C15.frontier
/-- Bank register `C15.res`. -/
abbrev sR : Fin (32 + bk C15 C11 C6) := obank (le15 C15 C11 C6) C15.res
/-- Bank register `C11.pG`. -/
abbrev cG : Fin (32 + bk C15 C11 C6) := obank (le11 C15 C11 C6) C11.pG
/-- Bank register `C11.pK`. -/
abbrev cK : Fin (32 + bk C15 C11 C6) := obank (le11 C15 C11 C6) C11.pK
/-- Bank register `C11.beta`. -/
abbrev cB : Fin (32 + bk C15 C11 C6) := obank (le11 C15 C11 C6) C11.beta
/-- Bank register `C11.half`. -/
abbrev cH : Fin (32 + bk C15 C11 C6) := obank (le11 C15 C11 C6) C11.half
/-- Bank register `C11.frontier`. -/
abbrev cF : Fin (32 + bk C15 C11 C6) := obank (le11 C15 C11 C6) C11.frontier
/-- Bank register `C11.res`. -/
abbrev cR : Fin (32 + bk C15 C11 C6) := obank (le11 C15 C11 C6) C11.res
/-- Bank register `C6.pG`. -/
abbrev zG : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.pG
/-- Bank register `C6.pK`. -/
abbrev zK : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.pK
/-- Bank register `C6.pA`. -/
abbrev zA : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.pA
/-- Bank register `C6.pB`. -/
abbrev zB : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.pB
/-- Bank register `C6.beta`. -/
abbrev zBe : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.beta
/-- Bank register `C6.half`. -/
abbrev zH : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.half
/-- Bank register `C6.frontier`. -/
abbrev zF : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.frontier
/-- Bank register `C6.res`. -/
abbrev zR : Fin (32 + bk C15 C11 C6) := obank (le6 C15 C11 C6) C6.res

end Roles

/-- `PermListAppendW` in its bank. -/
def appendCode {M : ℕ} : Code .standard (32 + M) := PermListAppendW.program.rename abank

/-- [KL90, P15(i)] in the oracle bank. -/
def c15Code (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) :=
  C15.code.rename (obank (le15 C15 C11 C6))

/-- [KL90, P11(iii)] in the oracle bank. -/
def c11Code (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) :=
  C11.code.rename (obank (le11 C15 C11 C6))

/-- [KL90, P6(i)] in the oracle bank. -/
def c6Code (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) :=
  C6.code.rename (obank (le6 C15 C11 C6))

/-- Write the sentinel at the next reserved cell. -/
def fillBody {M : ℕ} : Code .standard (32 + M) := ram[ tmp ← res + kk; *tmp ← vv; kk ← kk + one ]

/-- Write the sentinel at all `N² + 1` reserved cells. -/
def fill {M : ℕ} : Code .standard (32 + M) := .loop (.lt kk lim) fillBody

/-- The first part of an iteration: `gP ++ gR` (`PermListAppendW`), then the chief series of
`P/R` by [KL90, P11(iii)] and its length. -/
def front (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) := ram[
  aA ← pP; aB ← pR; aF ← frontier; ⟪appendCode⟫; pQ ← aR; frontier ← aF;
  cG ← pQ; cK ← pR; cB ← beta; cH ← half; cF ← frontier; ⟪c11Code C15 C11 C6⟫;
  pL ← cR; frontier ← cF; lenL ← *pL ]

/-- The second part of an iteration, for a nontrivial chief series: record its first term `T`
in the output, and replace `P` by its centralizer of `T` modulo `R` by [KL90, P6(i)]. -/
def step (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) := ram[
  pT ← pL + one; pT ← *pT; tmp ← res + one; tmp ← tmp + cnt; *tmp ← pT; cnt ← cnt + one;
  zG ← pG; zK ← pR; zA ← pP; zB ← pT; zBe ← beta; zH ← half; zF ← frontier;
  ⟪c6Code C15 C11 C6⟫; pP ← zR; frontier ← zF; kk ← kk + one ]

/-- One iteration; a trivial chief series stops the loop by using up the fuel. -/
def body (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) := ram[
  ⟪front C15 C11 C6⟫; if lenL = zero then [ kk ← fuel ] else [ ⟪step C15 C11 C6⟫ ] ]

/-- The iterations, with fuel `N²`. -/
def loop (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) :=
  .loop (.lt kk fuel) (body C15 C11 C6)

/-- **The socle factors.** Reserve `N² + 1` cells at the frontier for the output and fill them with
the sentinel `2^w - 1`, compute the socle by [KL90, P15(i)], run the iterations, and write the
number of factors. -/
def program (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) : Code .standard (32 + bk C15 C11 C6) := ram[
  one ← #1; zero ← #0; fuel ← nn * nn; res ← frontier;
  tmp ← width%; tmp ← tmp - one; vv ← one <<< tmp; vv ← vv - one; vv ← vv + vv; vv ← vv + one;
  lim ← fuel + one; kk ← #0; ⟪fill⟫; tmp ← res + lim; frontier ← tmp; cnt ← #0; kk ← #0;
  sG ← pG; sK ← pR; sB ← beta; sH ← half; sF ← frontier; ⟪c15Code C15 C11 C6⟫;
  pP ← sR; frontier ← sF; ⟪loop C15 C11 C6⟫; *res ← cnt ]

/-! #### Costs along the run -/

section Costs

variable {N : ℕ}

/-- **The instruction bound of the remaining iterations**, along the Level-F recursion of
`socleFactorsLoop` (fuel `k`, current product `gP`): per iteration, the concatenation
`gP ++ gR`, the bound of [KL90, P11(iii)] at its actual arguments, and, when the chief series is
nontrivial with first term `gT`, the bound of [KL90, P6(i)] at its actual arguments; `2` for the
final test. -/
def loopTime (C11 : QuotientChiefSeriesCode O11) (C6 : QuotientCentralizerCode O6)
    (gG gR : List (Equiv.Perm (Fin N))) : ℕ → List (Equiv.Perm (Fin N)) → ℕ
  | 0, _ => 2
  | k + 1, gP => PermListAppendW.time gP.length gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) + 20 +
      match (O11.run (gP ++ gR) gR).head? with
      | none => 0
      | some gT => citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) + 20 +
          loopTime C11 C6 gG gR k (O6.run gG gR gP gT)

/-- **The cells allocated by the remaining iterations**: per iteration, the concatenation and
the bounds of the two oracle calls (each call advances the frontier by at most its bound). -/
def loopAlloc (C11 : QuotientChiefSeriesCode O11) (C6 : QuotientCentralizerCode O6)
    (gG gR : List (Equiv.Perm (Fin N))) : ℕ → List (Equiv.Perm (Fin N)) → ℕ
  | 0, _ => 0
  | k + 1, gP => 1 + gP.length + gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) +
      match (O11.run (gP ++ gR) gR).head? with
      | none => 0
      | some gT => citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) +
          loopAlloc C11 C6 gG gR k (O6.run gG gR gP gT)

/-- **The instruction bound of the program**: the socle by [KL90, P15(i)], the iterations with
fuel `N²` from its output, and `5 N² + 40` for the reservation and the glue. -/
def time (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) (gG gR : List (Equiv.Perm (Fin N))) : ℕ :=
  citedPolyBound C15.c (permListsSize [gG, gR]) +
    loopTime C11 C6 gG gR (N * N) (O15.run gG gR) + 5 * (N * N) + 40

/-- **The cells allocated by the program**: the `N² + 1` reserved output cells, the socle call,
and the iterations. -/
def alloc (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) (gG gR : List (Equiv.Perm (Fin N))) : ℕ :=
  1 + N * N + citedPolyBound C15.c (permListsSize [gG, gR]) +
    loopAlloc C11 C6 gG gR (N * N) (O15.run gG gR)

/-- The instruction bound of the first part of an iteration. -/
def frontTime (C11 : QuotientChiefSeriesCode O11) (gR gP : List (Equiv.Perm (Fin N))) : ℕ :=
  PermListAppendW.time gP.length gR.length +
    citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) + 13

variable {C11 : QuotientChiefSeriesCode O11} {C6 : QuotientCentralizerCode O6}
  {gG gR : List (Equiv.Perm (Fin N))}

/-- An iteration with a trivial chief series. -/
theorem loopTime_succ_none {k : ℕ} {gP : List (Equiv.Perm (Fin N))}
    (h : (O11.run (gP ++ gR) gR).head? = none) :
    loopTime C11 C6 gG gR (k + 1) gP = PermListAppendW.time gP.length gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) + 20 := by
  simp only [loopTime, h, Nat.add_zero]

/-- An iteration with a nontrivial chief series. -/
theorem loopTime_succ_some {k : ℕ} {gP gT : List (Equiv.Perm (Fin N))}
    (h : (O11.run (gP ++ gR) gR).head? = some gT) :
    loopTime C11 C6 gG gR (k + 1) gP = PermListAppendW.time gP.length gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) + 20 +
      (citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) + 20 +
        loopTime C11 C6 gG gR k (O6.run gG gR gP gT)) := by
  simp only [loopTime, h]

/-- Allocation of an iteration with a trivial chief series. -/
theorem loopAlloc_succ_none {k : ℕ} {gP : List (Equiv.Perm (Fin N))}
    (h : (O11.run (gP ++ gR) gR).head? = none) :
    loopAlloc C11 C6 gG gR (k + 1) gP = 1 + gP.length + gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) := by
  simp only [loopAlloc, h, Nat.add_zero]

/-- Allocation of an iteration with a nontrivial chief series. -/
theorem loopAlloc_succ_some {k : ℕ} {gP gT : List (Equiv.Perm (Fin N))}
    (h : (O11.run (gP ++ gR) gR).head? = some gT) :
    loopAlloc C11 C6 gG gR (k + 1) gP = 1 + gP.length + gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) +
      (citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) +
        loopAlloc C11 C6 gG gR k (O6.run gG gR gP gT)) := by
  simp only [loopAlloc, h]

/-- The allocation of an iteration covers its concatenation and its chief series call. -/
theorem le_loopAlloc_succ (k : ℕ) (gP : List (Equiv.Perm (Fin N))) :
    1 + gP.length + gR.length + citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) ≤
      loopAlloc C11 C6 gG gR (k + 1) gP := by
  cases h : (O11.run (gP ++ gR) gR).head? with
  | none => rw [loopAlloc_succ_none h]
  | some gT => rw [loopAlloc_succ_some h]; omega

end Costs

/-! #### Registers -/

/-- Oracle bank registers are not among the low registers. -/
theorem obank_ne {k M : ℕ} (h : k ≤ M) (i : Fin k) (j : Fin (32 + M)) (hj : j.val < 32) :
    obank h i ≠ j := by
  intro e
  have := congrArg Fin.val e
  simp only [obank] at this
  omega

/-- The bank of `PermListAppendW` is not among the first `20` registers. -/
theorem abank_ne {M : ℕ} (i : Fin 12) (j : Fin (32 + M)) (hj : j.val < 20) : abank i ≠ j := by
  intro e
  have := congrArg Fin.val e
  simp only [abank] at this
  omega

/-- The oracle bank is injective. -/
theorem obank_injective {k M : ℕ} (h : k ≤ M) : (obank h).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [obank] at this
  exact Fin.ext (by omega)

/-- The bank of `PermListAppendW` is injective. -/
theorem abank_injective {M : ℕ} : (abank (M := M)).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [abank] at this
  exact Fin.ext (by omega)

section Roles

variable {C15 : QuotientSocleCode O15} {C11 : QuotientChiefSeriesCode O11}
  {C6 : QuotientCentralizerCode O6}

/-- The input roles of P15(i) are distinct registers. -/
theorem roles15 :
    (sG : Fin (32 + bk C15 C11 C6)) ≠ sK ∧ (sG : Fin (32 + bk C15 C11 C6)) ≠ sB ∧
    (sG : Fin (32 + bk C15 C11 C6)) ≠ sH ∧ (sG : Fin (32 + bk C15 C11 C6)) ≠ sF ∧
    (sK : Fin (32 + bk C15 C11 C6)) ≠ sB ∧ (sK : Fin (32 + bk C15 C11 C6)) ≠ sH ∧
    (sK : Fin (32 + bk C15 C11 C6)) ≠ sF ∧ (sB : Fin (32 + bk C15 C11 C6)) ≠ sH ∧
    (sB : Fin (32 + bk C15 C11 C6)) ≠ sF ∧ (sH : Fin (32 + bk C15 C11 C6)) ≠ sF := by
  have hnd := C15.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -⟩ := hnd
  have inj := obank_injective (le15 C15 C11 C6)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- The input roles of P11(iii) are distinct registers. -/
theorem roles11 :
    (cG : Fin (32 + bk C15 C11 C6)) ≠ cK ∧ (cG : Fin (32 + bk C15 C11 C6)) ≠ cB ∧
    (cG : Fin (32 + bk C15 C11 C6)) ≠ cH ∧ (cG : Fin (32 + bk C15 C11 C6)) ≠ cF ∧
    (cK : Fin (32 + bk C15 C11 C6)) ≠ cB ∧ (cK : Fin (32 + bk C15 C11 C6)) ≠ cH ∧
    (cK : Fin (32 + bk C15 C11 C6)) ≠ cF ∧ (cB : Fin (32 + bk C15 C11 C6)) ≠ cH ∧
    (cB : Fin (32 + bk C15 C11 C6)) ≠ cF ∧ (cH : Fin (32 + bk C15 C11 C6)) ≠ cF := by
  have hnd := C11.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -⟩, ⟨n23, n24, n25, -⟩, ⟨n34, n35, -⟩, ⟨n45, -⟩, -⟩ := hnd
  have inj := obank_injective (le11 C15 C11 C6)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- The input roles of P6(i) are distinct registers. -/
theorem roles6 :
    (zG : Fin (32 + bk C15 C11 C6)) ≠ zK ∧ (zG : Fin (32 + bk C15 C11 C6)) ≠ zA ∧
    (zG : Fin (32 + bk C15 C11 C6)) ≠ zB ∧ (zG : Fin (32 + bk C15 C11 C6)) ≠ zBe ∧
    (zG : Fin (32 + bk C15 C11 C6)) ≠ zH ∧ (zG : Fin (32 + bk C15 C11 C6)) ≠ zF ∧
    (zK : Fin (32 + bk C15 C11 C6)) ≠ zA ∧ (zK : Fin (32 + bk C15 C11 C6)) ≠ zB ∧
    (zK : Fin (32 + bk C15 C11 C6)) ≠ zBe ∧ (zK : Fin (32 + bk C15 C11 C6)) ≠ zH ∧
    (zK : Fin (32 + bk C15 C11 C6)) ≠ zF ∧ (zA : Fin (32 + bk C15 C11 C6)) ≠ zB ∧
    (zA : Fin (32 + bk C15 C11 C6)) ≠ zBe ∧ (zA : Fin (32 + bk C15 C11 C6)) ≠ zH ∧
    (zA : Fin (32 + bk C15 C11 C6)) ≠ zF ∧ (zB : Fin (32 + bk C15 C11 C6)) ≠ zBe ∧
    (zB : Fin (32 + bk C15 C11 C6)) ≠ zH ∧ (zB : Fin (32 + bk C15 C11 C6)) ≠ zF ∧
    (zBe : Fin (32 + bk C15 C11 C6)) ≠ zH ∧ (zBe : Fin (32 + bk C15 C11 C6)) ≠ zF ∧
    (zH : Fin (32 + bk C15 C11 C6)) ≠ zF := by
  have hnd := C6.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, -⟩, ⟨n23, n24, n25, n26, n27, -⟩,
    ⟨n34, n35, n36, n37, -⟩, ⟨n45, n46, n47, -⟩, ⟨n56, n57, -⟩, ⟨n67, -⟩, -⟩ := hnd
  have inj := obank_injective (le6 C15 C11 C6)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n17, inj.ne n23,
    inj.ne n24, inj.ne n25, inj.ne n26, inj.ne n27, inj.ne n34, inj.ne n35, inj.ne n36,
    inj.ne n37, inj.ne n45, inj.ne n46, inj.ne n47, inj.ne n56, inj.ne n57, inj.ne n67⟩

end Roles

/-! #### The loop invariant -/

/-- **The invariant of the iterations**, with `k` the remaining fuel, `gP` the current product
(modulo `R`) and `acc` the factors found so far: the preserved registers; the fuel used plus the
fuel left is `N²`; `acc` followed by the output of the remaining Level-F iterations is the output
of `socleFactorsF`; the reserved cells `f + 1 + j` hold pointers to the factors found and the
sentinel `2^w - 1` otherwise (the cell `f` holds it too); the current product is at `pP`; memory
below `f` is unchanged; and the frontier leaves room for the remaining iterations within the
total allocation `A`. -/
structure LoopInv (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) (w : ℕ) (x : Data (32 + bk C15 C11 C6)) {N : ℕ}
    (gG gR : List (Equiv.Perm (Fin N))) (f A k : ℕ) (gP : List (Equiv.Perm (Fin N)))
    (acc : List (List (Equiv.Perm (Fin N)))) (y : Data (32 + bk C15 C11 C6)) : Prop where
  pG_eq : y.regs pG = x.regs pG
  pR_eq : y.regs pR = x.regs pR
  nn_eq : y.regs nn = N
  beta_eq : y.regs beta = radix w
  half_eq : y.regs half = w / 2
  res_eq : y.regs res = f
  fuel_eq : y.regs fuel = N * N
  one_eq : y.regs one = 1
  zero_eq : y.regs zero = 0
  kk_eq : y.regs kk + k = N * N
  cnt_eq : y.regs cnt = acc.length
  out_eq : acc ++ socleFactorsLoop O11 O6 gG gR k gP = socleFactorsF O15 O11 O6 gG gR
  len_le : acc.length + k ≤ N * N
  mem_lt : ∀ a < f, y.mem a = x.mem a
  sent_res : y.mem f = 2 ^ w - 1
  sent : ∀ j, acc.length ≤ j → j < N * N → y.mem (f + 1 + j) = 2 ^ w - 1
  cells : ∀ j (hj : j < acc.length),
    PermListAt w y.mem (y.mem (f + 1 + j)) acc[j] (y.regs frontier)
  cur : PermListAt w y.mem (y.regs pP) gP (y.regs frontier)
  lo : f + 1 + N * N ≤ y.regs frontier
  hi : y.regs frontier + loopAlloc C11 C6 gG gR k gP ≤ f + A

/-- **The state after the first part of an iteration** from `y`: the low registers other than
`pQ`, `frontier`, `pL`, `lenL` are unchanged; the chief series of `P/R` from [KL90, P11(iii)] is at
`pL` (`PermListListAt`) and its length in `lenL`; the frontier advanced by the concatenation and at
most the bound of the call; memory below the old frontier is unchanged. -/
structure FrontPost (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) (w : ℕ) {N : ℕ} (gR gP : List (Equiv.Perm (Fin N)))
    (y z : Data (32 + bk C15 C11 C6)) : Prop where
  keep : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → i ≠ pQ → i ≠ frontier → i ≠ pL →
    i ≠ lenL → z.regs i = y.regs i
  chief : PermListListAt w z.mem (z.regs pL) (O11.run (gP ++ gR) gR) (z.regs frontier)
  len_eq : z.regs lenL = (O11.run (gP ++ gR) gR).length
  lo : y.regs frontier + 1 + gP.length + gR.length ≤ z.regs frontier
  hi : z.regs frontier ≤ y.regs frontier + 1 + gP.length + gR.length +
    citedPolyBound C11.c (permListsSize [gP ++ gR, gR])
  mem_eq : ∀ a < y.regs frontier, z.mem a = y.mem a

section Iteration

variable {C15 : QuotientSocleCode O15} {C11 : QuotientChiefSeriesCode O11}
  {C6 : QuotientCentralizerCode O6} {w : ℕ}

/-- **The first part of an iteration**: the concatenation `gP ++ gR` and the chief series of
`P/R` by [KL90, P11(iii)]. -/
theorem front_exec (hw : 2 ≤ w) {x : Data (32 + bk C15 C11 C6)} {N f A : ℕ}
    {gG gR : List (Equiv.Perm (Fin N))} (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + A)) {k : ℕ} {gP : List (Equiv.Perm (Fin N))}
    {acc : List (List (Equiv.Perm (Fin N)))} {y : Data (32 + bk C15 C11 C6)}
    (hy : LoopInv C15 C11 C6 w x gG gR f A (k + 1) gP acc y) :
    ∃ z, ExecWithin w (front C15 C11 C6) y z (frontTime C11 gR gP) ∧
      FrontPost C15 C11 C6 w gR gP y z := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  rw [hF] at hlo hhi
  have hla := le_loopAlloc_succ (C11 := C11) (C6 := C6) (gG := gG) (gR := gR) k gP
  have hRF : PermListAt w y.mem (y.regs pR) gR F := by
    rw [hy.pR_eq]
    exact (hR.mono_mem hy.mem_lt).mono (by omega)
  have hPF : PermListAt w y.mem (y.regs pP) gP F := by
    rw [← hF]
    exact hy.cur
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := roles11 (C15 := C15) (C11 := C11) (C6 := C6)
  have hF1 : Fits w (F + 1 + gP.length + gR.length) := hfit.of_le (by omega)
  have hF11 : Fits w (F + 1 + gP.length + gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR])) := hfit.of_le (by omega)
  unfold front
  wram_exec [hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (PermListAppendW.exec (y₁.comap abank) (f := F) (l₁ := gP) (l₂ := gR)
      (by show y₁.regs aF = F; subst hy₁; wram_simp)
      (by show PermListAt w y₁.mem (y₁.regs aA) gP F; rw [em₁]; subst hy₁; wram_simp; exact hPF)
      (by show PermListAt w y₁.mem (y₁.regs aB) gR F; rw [em₁]; subst hy₁; wram_simp; exact hRF)
      hF1)
    renamed abank_injective with z₁ ⟨⟨hres₁, hcat₁, hfr₁, hmem₁, -, -⟩, hframe₁⟩
  have hres₁' : z₁.regs aR = F := hres₁
  have hfr₁' : z₁.regs aF = F + 1 + gP.length + gR.length := hfr₁
  have hcat₁' : PermListAt w z₁.mem F (gP ++ gR) (F + 1 + gP.length + gR.length) := by
    rw [← hfr₁']
    exact hcat₁
  have k₁ : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → z₁.regs i = y₁.regs i :=
    fun i hi => hframe₁ i fun j => abank_ne j i hi
  have z₁pR : z₁.regs pR = x.regs pR := by
    rw [k₁ pR (by simp)]; subst hy₁; wram_simp [hy.pR_eq]
  have z₁beta : z₁.regs beta = radix w := by
    rw [k₁ beta (by simp)]; subst hy₁; wram_simp [hy.beta_eq]
  have z₁half : z₁.regs half = w / 2 := by
    rw [k₁ half (by simp)]; subst hy₁; wram_simp [hy.half_eq]
  have m₁ : ∀ a < F, z₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hRF₁ : PermListAt w z₁.mem (x.regs pR) gR (F + 1 + gP.length + gR.length) := by
    refine (hR.mono_mem fun a ha => ?_).mono (by omega)
    rw [m₁ a (by omega), hy.mem_lt a ha]
  wram_exec [hres₁', hfr₁', z₁pR, z₁beta, z₁half]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (C11.exec (y₂.comap (obank (le11 C15 C11 C6))) (N := N)
      (f := F + 1 + gP.length + gR.length) (gG := gP ++ gR) (gK := gR) hw
      (by show y₂.regs cB = radix w; subst hy₂; wram_simp)
      (by show y₂.regs cH = w / 2; subst hy₂; wram_simp)
      (by show y₂.regs cF = F + 1 + gP.length + gR.length; subst hy₂; wram_simp)
      (by
        show PermListAt w y₂.mem (y₂.regs cG) (gP ++ gR) (F + 1 + gP.length + gR.length)
        rw [em₂]; subst hy₂; wram_simp; exact hcat₁')
      (by
        show PermListAt w y₂.mem (y₂.regs cK) gR (F + 1 + gP.length + gR.length)
        rw [em₂]; subst hy₂; wram_simp; exact hRF₁)
      hF11)
    renamed (obank_injective _) with z₂ ⟨⟨hout₂, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, z₂.regs cR = L := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', z₂.regs cF = F' := ⟨_, rfl⟩
  have hout₂' : PermListListAt w z₂.mem L₂ (O11.run (gP ++ gR) gR) F₂ := by
    rw [← hL₂, ← hF₂]
    exact hout₂
  have hlo₂' : F + 1 + gP.length + gR.length ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + 1 + gP.length + gR.length +
      citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) := by rw [← hF₂]; exact hhi₂
  have hlen₂ : z₂.mem L₂ = (O11.run (gP ++ gR) gR).length := hout₂'.2.1
  have k₂ : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → z₂.regs i = y₂.regs i :=
    fun i hi => hframe₂ i fun j => obank_ne _ j i (by omega)
  wram_exec [hL₂, hF₂, hlen₂]
  refine ⟨by unfold frontTime; omega, ⟨fun i hi h₁ h₂ h₃ h₄ => ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩⟩
  · wram_simp
    rw [k₂ i hi]
    subst hy₂
    wram_simp
    rw [k₁ i hi]
    subst hy₁
    wram_simp
  · wram_simp
    exact hout₂'
  · wram_simp
  · wram_simp
    rw [hF]
    exact hlo₂'
  · wram_simp
    rw [hF]
    exact hhi₂'
  · rw [hF] at ha
    wram_simp
    rw [hmem₂ a (by omega), em₂, m₁ a ha]


/-- The sentinel `2^w - 1` is at least every value that fits a word. -/
theorem le_sentinel {w F : ℕ} (h : Fits w F) : F ≤ 2 ^ w - 1 := by
  have : F < 2 ^ w := h
  omega

/-- **The second part of an iteration**, for a nontrivial chief series with first term `gT`:
the pointer to `gT` replaces the sentinel at the next reserved cell, and the centralizer of `T` in
`P` modulo `R` by [KL90, P6(i)] becomes the current product. -/
theorem step_exec (hw : 2 ≤ w) {x : Data (32 + bk C15 C11 C6)} {N f A : ℕ}
    {gG gR : List (Equiv.Perm (Fin N))} (hG : PermListAt w x.mem (x.regs pG) gG f)
    (hR : PermListAt w x.mem (x.regs pR) gR f) (hfit : Fits w (f + A)) {k : ℕ}
    {gP gT : List (Equiv.Perm (Fin N))} {acc : List (List (Equiv.Perm (Fin N)))}
    {y z : Data (32 + bk C15 C11 C6)}
    (hy : LoopInv C15 C11 C6 w x gG gR f A (k + 1) gP acc y)
    (hz : FrontPost C15 C11 C6 w gR gP y z)
    (hhead : (O11.run (gP ++ gR) gR).head? = some gT) :
    ∃ z', ExecWithin w (step C15 C11 C6) z z'
        (citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) + 16) ∧
      LoopInv C15 C11 C6 w x gG gR f A k (O6.run gG gR gP gT) (acc ++ [gT]) z' := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', z.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, z.regs pL = L := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ p, y.regs pP = p := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K, y.regs kk = K := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  have hlen := hy.len_le
  have hkk := hy.kk_eq
  rw [hF] at hlo hhi
  rw [hK0] at hkk
  rw [loopAlloc_succ_some hhead] at hhi
  have hzlo := hz.lo
  have hzhi := hz.hi
  rw [hF, hF₂] at hzlo hzhi
  have zmem : ∀ a < F, z.mem a = y.mem a := fun a ha => hz.mem_eq a (by rw [hF]; exact ha)
  -- registers kept by the first part
  have zpG : z.regs pG = x.regs pG :=
    (hz.keep pG (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.pG_eq
  have zpR : z.regs pR = x.regs pR :=
    (hz.keep pR (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.pR_eq
  have zbeta : z.regs beta = radix w :=
    (hz.keep beta (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.beta_eq
  have zhalf : z.regs half = w / 2 :=
    (hz.keep half (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.half_eq
  have zres : z.regs res = f :=
    (hz.keep res (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.res_eq
  have zone : z.regs one = 1 :=
    (hz.keep one (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.one_eq
  have zcnt : z.regs cnt = acc.length :=
    (hz.keep cnt (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.cnt_eq
  have zpP : z.regs pP = P0 :=
    (hz.keep pP (by simp) (by simp) (by simp) (by simp) (by simp)).trans hP0
  have zkk : z.regs kk = K0 :=
    (hz.keep kk (by simp) (by simp) (by simp) (by simp) (by simp)).trans hK0
  -- the first term of the chief series
  obtain ⟨rest, hrun⟩ : ∃ rest, O11.run (gP ++ gR) gR = gT :: rest := by
    cases h : O11.run (gP ++ gR) gR with
    | nil => rw [h] at hhead; simp at hhead
    | cons a rest =>
      rw [h] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨rest, by rw [hhead]⟩
  have hch : PermListListAt w z.mem L (O11.run (gP ++ gR) gR) F₂ := by
    rw [← hL, ← hF₂]
    exact hz.chief
  rw [hrun] at hch
  have hLF : L + 1 + (gT :: rest).length ≤ F₂ := hch.1
  have hT : PermListAt w z.mem (z.mem (L + 1 + 0)) (gT :: rest)[0] F₂ := hch.2.2 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at hT
  obtain ⟨pt, hpt⟩ : ∃ p, z.mem (L + 1) = p := ⟨_, rfl⟩
  rw [hpt] at hT
  -- the next reserved cell holds the sentinel, which is above the frontier
  have hcF : f + 1 + acc.length < F := by omega
  have hsent : z.mem (f + 1 + acc.length) = 2 ^ w - 1 := by
    rw [zmem _ hcF]
    exact hy.sent _ le_rfl (by omega)
  have hF₂fit : Fits w F₂ := hfit.of_le (by omega)
  have hF₂V : F₂ ≤ 2 ^ w - 1 := le_sentinel hF₂fit
  have hT6fit : Fits w (F₂ + citedPolyBound C6.c (permListsSize [gG, gR, gP, gT])) :=
    hfit.of_le (by omega)
  have f1 : Fits w (L + 1) := hfit.of_le (by omega)
  have f2 : Fits w (f + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + 1 + acc.length) := hfit.of_le (by omega)
  have f4 : Fits w (acc.length + 1) := hfit.of_le (by omega)
  have f5 : Fits w (K0 + 1) := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21⟩ := roles6 (C15 := C15) (C11 := C11) (C6 := C6)
  unfold step
  wram_exec [hL, zone, hpt, zres, zcnt, zpG, zpR, zpP, zbeta, zhalf, hF₂]
  refine WP.name fun y₃ hy₃ => ?_
  -- the memory after recording the pointer
  have m₃ : ∀ a, a ≠ f + 1 + acc.length → y₃.mem a = z.mem a := fun a ha => by
    subst hy₃; wram_simp
  have m₃c : y₃.mem (f + 1 + acc.length) = pt := by subst hy₃; wram_simp
  have hcong : ∀ a, z.mem a < F₂ → y₃.mem a = z.mem a := fun a ha =>
    m₃ a fun e => by rw [e, hsent] at ha; omega
  have down : ∀ (p : ℕ) (l : List (Equiv.Perm (Fin N))), PermListAt w y.mem p l F →
      PermListAt w y₃.mem p l F₂ := fun p l h =>
    ((h.mono_mem zmem).mono (by omega)).congr_lt hcong
  have m₃f : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [m₃ a (by omega), zmem a (by omega), hy.mem_lt a ha]
  have hG₃ : PermListAt w y₃.mem (x.regs pG) gG F₂ := (hG.mono_mem m₃f).mono (by omega)
  have hR₃ : PermListAt w y₃.mem (x.regs pR) gR F₂ := (hR.mono_mem m₃f).mono (by omega)
  have hP₃ : PermListAt w y₃.mem P0 gP F₂ := down P0 gP (by rw [← hP0, ← hF]; exact hy.cur)
  have hT₃ : PermListAt w y₃.mem pt gT F₂ := hT.congr_lt hcong
  wram_call (C6.exec (y₃.comap (obank (le6 C15 C11 C6))) (N := N) (f := F₂) (gG := gG)
      (gK := gR) (gA := gP) (gB := gT) hw
      (by show y₃.regs zBe = radix w; subst hy₃; wram_simp)
      (by show y₃.regs zH = w / 2; subst hy₃; wram_simp)
      (by show y₃.regs zF = F₂; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs zG) gG F₂; rw [show y₃.regs zG = x.regs pG by
        subst hy₃; wram_simp]; exact hG₃)
      (by show PermListAt w y₃.mem (y₃.regs zK) gR F₂; rw [show y₃.regs zK = x.regs pR by
        subst hy₃; wram_simp]; exact hR₃)
      (by show PermListAt w y₃.mem (y₃.regs zA) gP F₂; rw [show y₃.regs zA = P0 by
        subst hy₃; wram_simp]; exact hP₃)
      (by show PermListAt w y₃.mem (y₃.regs zB) gT F₂; rw [show y₃.regs zB = pt by
        subst hy₃; wram_simp]; exact hT₃)
      hT6fit)
    renamed (obank_injective _) with z₄ ⟨⟨hout₄, hlo₄, hhi₄, hmem₄, -⟩, hframe₄⟩
  obtain ⟨R₄, hR₄⟩ : ∃ p, z₄.regs zR = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', z₄.regs zF = F' := ⟨_, rfl⟩
  have hout₄' : PermListAt w z₄.mem R₄ (O6.run gG gR gP gT) F₃ := by
    rw [← hR₄, ← hF₃]
    exact hout₄
  have hlo₄' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₄
  have hhi₄' : F₃ ≤ F₂ + citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) := by
    rw [← hF₃]; exact hhi₄
  have k₄ : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → z₄.regs i = y₃.regs i :=
    fun i hi => hframe₄ i fun j => obank_ne _ j i (by omega)
  have r₃ : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → i ≠ pT → i ≠ tmp → i ≠ cnt →
      y₃.regs i = z.regs i := fun i hi h₁ h₂ h₃ => by subst hy₃; wram_simp
  have z₄kk : z₄.regs kk = K0 := by
    rw [k₄ kk (by simp), r₃ kk (by simp) (by simp) (by simp) (by simp), zkk]
  have z₄one : z₄.regs one = 1 := by
    rw [k₄ one (by simp), r₃ one (by simp) (by simp) (by simp) (by simp), zone]
  have lift : ∀ (p : ℕ) (l : List (Equiv.Perm (Fin N))), PermListAt w y₃.mem p l F₂ →
      PermListAt w z₄.mem p l F₃ := fun p l h => (h.mono_mem hmem₄).mono hlo₄'
  have m₄ : ∀ a < F, a ≠ f + 1 + acc.length → z₄.mem a = y.mem a := fun a ha hc => by
    rw [hmem₄ a (by omega), m₃ a hc, zmem a ha]
  have hreg : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → i ≠ pT → i ≠ tmp → i ≠ cnt →
      i ≠ pQ → i ≠ frontier → i ≠ pL → i ≠ lenL → z₄.regs i = y.regs i :=
    fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by
      rw [k₄ i hi, r₃ i hi h₁ h₂ h₃, hz.keep i hi h₄ h₅ h₆ h₇]
  have hstep : socleFactorsLoop O11 O6 gG gR (k + 1) gP =
      gT :: socleFactorsLoop O11 O6 gG gR k (O6.run gG gR gP gT) := by
    simp only [socleFactorsLoop, hhead]
  wram_exec [hR₄, hF₃, z₄kk, z₄one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_,
    fun j hj₁ hj₂ => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hreg pG (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.pG_eq
  · wram_simp
    rw [hreg pR (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.pR_eq
  · wram_simp
    rw [hreg nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.nn_eq
  · wram_simp
    rw [hreg beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    exact hy.beta_eq
  · wram_simp
    rw [hreg half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    exact hy.half_eq
  · wram_simp
    rw [hreg res (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    exact hy.res_eq
  · wram_simp
    rw [hreg fuel (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    exact hy.fuel_eq
  · wram_simp
    exact z₄one
  · wram_simp
    rw [hreg zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]
    exact hy.zero_eq
  · wram_simp
    omega
  · wram_simp
    rw [k₄ cnt (by simp)]
    subst hy₃
    wram_simp
    rw [List.length_append, List.length_singleton]
  · rw [List.append_assoc, List.singleton_append, ← hstep]
    exact hy.out_eq
  · rw [List.length_append, List.length_singleton]
    omega
  · wram_simp
    rw [m₄ a (by omega) (by omega)]
    exact hy.mem_lt a ha
  · wram_simp
    rw [m₄ f (by omega) (by omega)]
    exact hy.sent_res
  · rw [List.length_append, List.length_singleton] at hj₁
    wram_simp
    rw [m₄ _ (by omega) (by omega)]
    exact hy.sent j (by omega) hj₂
  · rw [List.length_append, List.length_singleton] at hj
    wram_simp
    rw [hmem₄ _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
    · rw [List.getElem_append_left hj', m₃ _ (by omega), zmem _ (by omega)]
      exact lift _ _ (down _ _ (by rw [← hF]; exact hy.cells j hj'))
    · subst hj'
      rw [List.getElem_append_right (le_refl _), List.getElem_singleton, m₃c]
      exact lift _ _ hT₃
  · wram_simp
    exact hout₄'
  · wram_simp
    omega
  · wram_simp
    omega

/-- **One iteration with a trivial chief series**: the loop stops (the fuel is used up). -/
theorem body_exec_none (hw : 2 ≤ w) {x : Data (32 + bk C15 C11 C6)} {N f A : ℕ}
    {gG gR : List (Equiv.Perm (Fin N))} (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + A)) {k : ℕ} {gP : List (Equiv.Perm (Fin N))}
    {acc : List (List (Equiv.Perm (Fin N)))} {y : Data (32 + bk C15 C11 C6)}
    (hy : LoopInv C15 C11 C6 w x gG gR f A (k + 1) gP acc y)
    (hhead : (O11.run (gP ++ gR) gR).head? = none) :
    ∃ z', ExecWithin w (body C15 C11 C6) y z' (frontTime C11 gR gP + 2) ∧
      LoopInv C15 C11 C6 w x gG gR f A 0 gP acc z' := by
  obtain ⟨z, hz, hpost⟩ := front_exec hw hR hfit hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', z.regs frontier = F' := ⟨_, rfl⟩
  have hlo := hy.lo
  have hhi := hy.hi
  have hlen := hy.len_le
  rw [hF] at hlo hhi
  rw [loopAlloc_succ_none hhead] at hhi
  have hzlo := hpost.lo
  have hzhi := hpost.hi
  rw [hF, hF₂] at hzlo hzhi
  have zmem : ∀ a < F, z.mem a = y.mem a := fun a ha => hpost.mem_eq a (by rw [hF]; exact ha)
  have hnil : O11.run (gP ++ gR) gR = [] := List.head?_eq_none_iff.1 hhead
  have hlen0 : z.regs lenL = 0 := by rw [hpost.len_eq, hnil, List.length_nil]
  have hzero : z.regs zero = 0 :=
    (hpost.keep zero (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.zero_eq
  have hfuel : z.regs fuel = N * N :=
    (hpost.keep fuel (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.fuel_eq
  have hkeep : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → i ≠ pQ → i ≠ frontier → i ≠ pL →
      i ≠ lenL → z.regs i = y.regs i := hpost.keep
  have hstop : socleFactorsLoop O11 O6 gG gR (k + 1) gP = [] := by
    simp only [socleFactorsLoop, hhead]
  unfold body
  wram_exec
  refine WP.of_execWithin hz ?_
  wram_exec [hlen0, hzero, hfuel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_,
    fun j hj₁ hj₂ => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hkeep pG (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.pG_eq
  · wram_simp
    rw [hkeep pR (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.pR_eq
  · wram_simp
    rw [hkeep nn (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.nn_eq
  · wram_simp
    rw [hkeep beta (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.beta_eq
  · wram_simp
    rw [hkeep half (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.half_eq
  · wram_simp
    rw [hkeep res (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.res_eq
  · wram_simp
    exact hfuel
  · wram_simp
    rw [hkeep one (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.one_eq
  · wram_simp
    exact hzero
  · wram_simp
  · wram_simp
    rw [hkeep cnt (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hy.cnt_eq
  · have h := hy.out_eq
    rw [hstop] at h
    simpa only [socleFactorsLoop] using h
  · have := hy.len_le
    omega
  · wram_simp
    rw [zmem a (by omega)]
    exact hy.mem_lt a ha
  · wram_simp
    rw [zmem f (by omega)]
    exact hy.sent_res
  · wram_simp
    rw [zmem _ (by omega)]
    exact hy.sent j hj₁ hj₂
  · wram_simp
    rw [zmem _ (by omega)]
    rw [hF₂]
    exact ((by rw [← hF]; exact hy.cells j hj : PermListAt w y.mem (y.mem (f + 1 + j)) acc[j]
      F).mono_mem zmem).mono (by omega)
  · wram_simp
    rw [hkeep pP (by simp) (by simp) (by simp) (by simp) (by simp), hF₂]
    exact ((by rw [← hF]; exact hy.cur : PermListAt w y.mem (y.regs pP) gP F).mono_mem
      zmem).mono (by omega)
  · wram_simp
    omega
  · wram_simp
    rw [hF₂]
    simp only [loopAlloc]
    omega

/-- **One iteration with a nontrivial chief series** with first term `gT`. -/
theorem body_exec_some (hw : 2 ≤ w) {x : Data (32 + bk C15 C11 C6)} {N f A : ℕ}
    {gG gR : List (Equiv.Perm (Fin N))} (hG : PermListAt w x.mem (x.regs pG) gG f)
    (hR : PermListAt w x.mem (x.regs pR) gR f) (hfit : Fits w (f + A)) {k : ℕ}
    {gP gT : List (Equiv.Perm (Fin N))} {acc : List (List (Equiv.Perm (Fin N)))}
    {y : Data (32 + bk C15 C11 C6)}
    (hy : LoopInv C15 C11 C6 w x gG gR f A (k + 1) gP acc y)
    (hhead : (O11.run (gP ++ gR) gR).head? = some gT) :
    ∃ z', ExecWithin w (body C15 C11 C6) y z'
        (frontTime C11 gR gP + 2 + (citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) + 16)) ∧
      LoopInv C15 C11 C6 w x gG gR f A k (O6.run gG gR gP gT) (acc ++ [gT]) z' := by
  obtain ⟨z, hz, hpost⟩ := front_exec hw hR hfit hy
  obtain ⟨z', hz', hinv⟩ := step_exec hw hG hR hfit hy hpost hhead
  obtain ⟨rest, hrun⟩ : ∃ rest, O11.run (gP ++ gR) gR = gT :: rest := by
    cases h : O11.run (gP ++ gR) gR with
    | nil => rw [h] at hhead; simp at hhead
    | cons a rest =>
      rw [h] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨rest, by rw [hhead]⟩
  have hlen : z.regs lenL = rest.length + 1 := by rw [hpost.len_eq, hrun, List.length_cons]
  have hzero : z.regs zero = 0 :=
    (hpost.keep zero (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.zero_eq
  unfold body
  wram_exec
  refine WP.of_execWithin hz ?_
  wram_exec [hlen, hzero]
  refine WP.of_execWithin hz' ?_
  exact ⟨by omega, hinv⟩

/-- **The iterations.** From a state satisfying the invariant with fuel `k`, the loop ends within
`loopTime C11 C6 gG gR k gP` instructions in a state satisfying the invariant with fuel `0`. -/
theorem loop_exec (hw : 2 ≤ w) {x : Data (32 + bk C15 C11 C6)} {N f A : ℕ}
    {gG gR : List (Equiv.Perm (Fin N))} (hG : PermListAt w x.mem (x.regs pG) gG f)
    (hR : PermListAt w x.mem (x.regs pR) gR f) (hfit : Fits w (f + A)) :
    ∀ (k : ℕ) (gP : List (Equiv.Perm (Fin N))) (acc : List (List (Equiv.Perm (Fin N))))
      (y : Data (32 + bk C15 C11 C6)), LoopInv C15 C11 C6 w x gG gR f A k gP acc y →
      ∃ z, ∃ gP' : List (Equiv.Perm (Fin N)), ∃ acc' : List (List (Equiv.Perm (Fin N))),
        ExecWithin w (loop C15 C11 C6) y z (loopTime C11 C6 gG gR k gP) ∧
        LoopInv C15 C11 C6 w x gG gR f A 0 gP' acc' z := by
  intro k
  induction k with
  | zero =>
    intro gP acc y hy
    refine ⟨y, gP, acc, ?_, hy⟩
    have hk : y.regs kk = N * N := by have := hy.kk_eq; omega
    have hc : ¬(Cond.lt kk fuel).Holds y := by
      rw [Cond.holds_lt, hk, hy.fuel_eq]
      exact lt_irrefl _
    exact (ExecWithin.loop_exit hc).mono (by simp [loopTime])
  | succ k ih =>
    intro gP acc y hy
    have hc : (Cond.lt kk fuel).Holds y := by
      rw [Cond.holds_lt, hy.fuel_eq]
      have := hy.kk_eq
      omega
    cases hh : (O11.run (gP ++ gR) gR).head? with
    | none =>
      obtain ⟨z, hz, hinv⟩ := body_exec_none hw hR hfit hy hh
      have hz0 : ¬(Cond.lt kk fuel).Holds z := by
        rw [Cond.holds_lt, hinv.fuel_eq]
        have := hinv.kk_eq
        omega
      refine ⟨z, gP, acc, (ExecWithin.loop_iter hc hz (ExecWithin.loop_exit hz0)).mono ?_, hinv⟩
      rw [loopTime_succ_none hh]
      unfold frontTime
      omega
    | some gT =>
      obtain ⟨z, hz, hinv⟩ := body_exec_some hw hG hR hfit hy hh
      obtain ⟨z', gP', acc', hz', hinv'⟩ := ih _ _ z hinv
      refine ⟨z', gP', acc', (ExecWithin.loop_iter hc hz hz').mono ?_, hinv'⟩
      rw [loopTime_succ_some hh]
      unfold frontTime
      omega

end Iteration

/-- **Filling the reserved cells.** With `f` in `res`, `V` in `vv`, `n` in `lim`, `1` in `one` and
`0` in `kk`, the loop writes `V` at `f, …, f + n - 1` within `5 n + 2` instructions; it changes no
other cell and only the registers `tmp` and `kk`. -/
theorem fill_exec {M w : ℕ} (y : Data (32 + M)) {f n V : ℕ} (hres : y.regs res = f)
    (hv : y.regs vv = V) (hlim : y.regs lim = n) (h1 : y.regs one = 1) (hk : y.regs kk = 0)
    (hfit : Fits w (f + n)) :
    ∃ z, ExecWithin w fill y z (5 * n + 2) ∧ (∀ i < n, z.mem (f + i) = V) ∧
      (∀ a, (a < f ∨ f + n ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ tmp → i ≠ kk → z.regs i = y.regs i := by
  have hbody : ∀ z : Data (32 + M), ((∀ i < z.regs kk, z.mem (f + i) = V) ∧
      (∀ a, (a < f ∨ f + z.regs kk ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ tmp → i ≠ kk → z.regs i = y.regs i) → z.regs kk < n →
      ∃ z', ExecWithin w fillBody z z' 3 ∧
        ((∀ i < z.regs kk + 1, z'.mem (f + i) = V) ∧
          (∀ a, (a < f ∨ f + (z.regs kk + 1) ≤ a) → z'.mem a = y.mem a) ∧
          ∀ i, i ≠ tmp → i ≠ kk → z'.regs i = y.regs i) ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨hcp, hout, hregs⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
    rw [hj] at hcp hout hlt ⊢
    have zr : z.regs res = f := (hregs res (by simp) (by simp)).trans hres
    have zv : z.regs vv = V := (hregs vv (by simp) (by simp)).trans hv
    have z1 : z.regs one = 1 := (hregs one (by simp) (by simp)).trans h1
    have f1 : Fits w (f + j) := hfit.of_le (by omega)
    have f2 : Fits w (j + 1) := hfit.of_le (by omega)
    unfold fillBody
    wram_exec [zr, hj, zv, z1]
    refine ⟨⟨fun i hi => ?_, fun a ha => ?_, fun i h₁ h₂ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp
        exact hcp i hi
      · wram_simp
    · wram_simp
      exact hout a (by omega)
    · wram_simp
      exact hregs i h₁ h₂
  obtain ⟨z, hz, ⟨hcp, hout, hregs⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := lim)
    (body := fillBody) (N := n) (T := 3)
    (fun j z => (∀ i < j, z.mem (f + i) = V) ∧
      (∀ a, (a < f ∨ f + j ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ tmp → i ≠ kk → z.regs i = y.regs i)
    (fun z hz => (hz.2.2 lim (by simp) (by simp)).trans hlim) hbody
    (by rw [hk]; exact Nat.zero_le _)
    ⟨fun i hi => absurd hi (by rw [hk]; omega), fun a _ => rfl, fun i _ _ => rfl⟩
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), hcp, hout, hregs⟩

/-! #### The main theorem -/

/-- **The simple factors of the socle on the word RAM** (Lemma 10, first paragraph; refines
`socleFactorsF` exactly: the same factors in the same order). Let `C15`, `C11`, `C6` be programs
for [KL90, P15(i)], P11(iii), P6(i) (the contracts `QuotientSocleCode O15`,
`QuotientChiefSeriesCode O11`, `QuotientCentralizerCode O6`), run in the oracle bank. With the word
size `w ≥ 2`, `radix w` in `beta`, `w / 2` in `half`, the degree `N` in `nn`, generators `gG`, `gR`
at `pG`, `pR` (`PermListAt`) below the frontier `f`, and `f + alloc C15 C11 C6 gG gR` fitting a
word, the program writes at `f` the list `socleFactorsF O15 O11 O6 gG gR` (`PermListListAt`; the
lists of generators of the factors are outputs of the chief series calls, above `f + 1 + N²`)
within `time C15 C11 C6 gG gR` instructions: the socle call, then at most `N²` iterations each
with one call of P11(iii) and, unless it stops, one of P6(i), each charged its cited bound at its
actual arguments (`loopTime`), plus `O(N²)` and the concatenations. The frontier ends in
`[f + 1 + N², f + alloc]`; memory below `f` and the registers `pG`, `pR`, `nn`, `beta`, `half` are
unchanged.

The reserved cells `f, …, f + N²` are first filled with the sentinel `2^w - 1`, which is not in
the footprint of any list below a frontier that fits a word (`PermListAt.congr_lt`): the oracle
outputs may share any data below their frontier, so the later writes of the output pointers must
not touch cells they might use. -/
theorem exec (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C15 C11 C6))
    {N f : ℕ} {gG gR : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hN : x.regs nn = N) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + alloc C15 C11 C6 gG gR)) :
    ∃ y, ExecWithin w (program C15 C11 C6) x y (time C15 C11 C6 gG gR) ∧ y.regs res = f ∧
      PermListListAt w y.mem f (socleFactorsF O15 O11 O6 gG gR) (y.regs frontier) ∧
      f + 1 + N * N ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C15 C11 C6 gG gR ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pG = x.regs pG ∧ y.regs pR = x.regs pR ∧
      y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, alloc C15 C11 C6 gG gR = A := ⟨_, rfl⟩
  rw [hA] at hfit ⊢
  have hal : A = 1 + N * N + citedPolyBound C15.c (permListsSize [gG, gR]) +
      loopAlloc C11 C6 gG gR (N * N) (O15.run gG gR) := hA.symm
  have hGf := hG.1
  have hRf := hR.1
  -- word facts
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  have hsh : (1 : ℕ) <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hfA : f + A < 2 ^ w := hfit
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fNN : Fits w (N * N) := hfit.of_le (by omega)
  have fNN1 : Fits w (N * N + 1) := hfit.of_le (by omega)
  have fw1 : Fits w (w - 1) := by
    show w - 1 < 2 ^ w
    have := @Nat.lt_two_pow_self w
    omega
  have fp : Fits w (2 ^ (w - 1)) := by show 2 ^ (w - 1) < 2 ^ w; omega
  have fp1 : Fits w (2 ^ (w - 1) - 1) := by show 2 ^ (w - 1) - 1 < 2 ^ w; omega
  have fp2 : Fits w (2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1)) := by
    show 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) < 2 ^ w; omega
  have fV : Fits w (2 ^ w - 1) := by show 2 ^ w - 1 < 2 ^ w; omega
  have hV : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) + 1 = 2 ^ w - 1 := by omega
  have ffN : Fits w (f + (N * N + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hN, hsh, hV]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  obtain ⟨z₁, hz₁, hcp₁, hout₁, hreg₁⟩ := fill_exec y₁ (w := w) (f := f) (n := N * N + 1)
    (V := 2 ^ w - 1) (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) ffN
  refine WP.of_execWithin hz₁ ?_
  have z₁res : z₁.regs res = f := by
    rw [hreg₁ res (by simp) (by simp)]; subst hy₁; wram_simp [hf]
  have z₁lim : z₁.regs lim = N * N + 1 := by
    rw [hreg₁ lim (by simp) (by simp)]; subst hy₁; wram_simp
  have z₁pG : z₁.regs pG = x.regs pG := by
    rw [hreg₁ pG (by simp) (by simp)]; subst hy₁; wram_simp
  have z₁pR : z₁.regs pR = x.regs pR := by
    rw [hreg₁ pR (by simp) (by simp)]; subst hy₁; wram_simp
  have z₁nn : z₁.regs nn = N := by
    rw [hreg₁ nn (by simp) (by simp)]; subst hy₁; wram_simp [hN]
  have z₁beta : z₁.regs beta = radix w := by
    rw [hreg₁ beta (by simp) (by simp)]; subst hy₁; wram_simp [hbeta]
  have z₁half : z₁.regs half = w / 2 := by
    rw [hreg₁ half (by simp) (by simp)]; subst hy₁; wram_simp [hhalf]
  have z₁fuel : z₁.regs fuel = N * N := by
    rw [hreg₁ fuel (by simp) (by simp)]; subst hy₁; wram_simp [hN]
  have z₁one : z₁.regs one = 1 := by
    rw [hreg₁ one (by simp) (by simp)]; subst hy₁; wram_simp
  have z₁zero : z₁.regs zero = 0 := by
    rw [hreg₁ zero (by simp) (by simp)]; subst hy₁; wram_simp
  have m₁ : ∀ a < f, z₁.mem a = x.mem a := fun a ha => by rw [hout₁ a (Or.inl ha), em₁]
  have hG₁ : PermListAt w z₁.mem (x.regs pG) gG (f + (N * N + 1)) :=
    (hG.mono_mem m₁).mono (by omega)
  have hR₁ : PermListAt w z₁.mem (x.regs pR) gR (f + (N * N + 1)) :=
    (hR.mono_mem m₁).mono (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := roles15 (C15 := C15) (C11 := C11) (C6 := C6)
  wram_exec [z₁res, z₁lim, z₁pG, z₁pR, z₁beta, z₁half]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = z₁.mem := by subst hy₂; rfl
  wram_call (C15.exec (y₂.comap (obank (le15 C15 C11 C6))) (N := N) (f := f + (N * N + 1))
      (gG := gG) (gK := gR) hw
      (by show y₂.regs sB = radix w; subst hy₂; wram_simp)
      (by show y₂.regs sH = w / 2; subst hy₂; wram_simp)
      (by show y₂.regs sF = f + (N * N + 1); subst hy₂; wram_simp)
      (by
        show PermListAt w y₂.mem (y₂.regs sG) gG (f + (N * N + 1))
        rw [em₂, show y₂.regs sG = x.regs pG by subst hy₂; wram_simp]
        exact hG₁)
      (by
        show PermListAt w y₂.mem (y₂.regs sK) gR (f + (N * N + 1))
        rw [em₂, show y₂.regs sK = x.regs pR by subst hy₂; wram_simp]
        exact hR₁)
      (hfit.of_le (by omega)))
    renamed (obank_injective _) with z₂ ⟨⟨hout₂, hlo₂, hhi₂, hmem₂, -⟩, hframe₂⟩
  obtain ⟨P₀, hP₀⟩ : ∃ p, z₂.regs sR = p := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F', z₂.regs sF = F' := ⟨_, rfl⟩
  have hout₂' : PermListAt w z₂.mem P₀ (O15.run gG gR) F₀ := by
    rw [← hP₀, ← hF₀]
    exact hout₂
  have hlo₂' : f + (N * N + 1) ≤ F₀ := by rw [← hF₀]; exact hlo₂
  have hhi₂' : F₀ ≤ f + (N * N + 1) + citedPolyBound C15.c (permListsSize [gG, gR]) := by
    rw [← hF₀]; exact hhi₂
  have k₂ : ∀ i : Fin (32 + bk C15 C11 C6), i.val < 20 → z₂.regs i = y₂.regs i :=
    fun i hi => hframe₂ i fun j => obank_ne _ j i (by omega)
  have m₂ : ∀ a < f + (N * N + 1), z₂.mem a = z₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  wram_exec [hP₀, hF₀]
  refine WP.name fun y₃ hy₃ => ?_
  have hinv : LoopInv C15 C11 C6 w x gG gR f A (N * N) (O15.run gG gR) [] y₃ := by
    subst hy₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_,
      fun j _ hj => ?_, fun j hj => absurd hj (by simp), ?_, ?_, ?_⟩
    · wram_simp; rw [k₂ pG (by simp)]; subst hy₂; wram_simp [z₁pG]
    · wram_simp; rw [k₂ pR (by simp)]; subst hy₂; wram_simp [z₁pR]
    · wram_simp; rw [k₂ nn (by simp)]; subst hy₂; wram_simp [z₁nn]
    · wram_simp; rw [k₂ beta (by simp)]; subst hy₂; wram_simp [z₁beta]
    · wram_simp; rw [k₂ half (by simp)]; subst hy₂; wram_simp [z₁half]
    · wram_simp; rw [k₂ res (by simp)]; subst hy₂; wram_simp [z₁res]
    · wram_simp; rw [k₂ fuel (by simp)]; subst hy₂; wram_simp [z₁fuel]
    · wram_simp; rw [k₂ one (by simp)]; subst hy₂; wram_simp [z₁one]
    · wram_simp; rw [k₂ zero (by simp)]; subst hy₂; wram_simp [z₁zero]
    · wram_simp; rw [k₂ kk (by simp)]; subst hy₂; wram_simp
    · wram_simp; rw [k₂ cnt (by simp)]; subst hy₂; wram_simp; rfl
    · simp only [List.nil_append]
      rfl
    · simp
    · wram_simp
      rw [m₂ a (by omega)]
      exact m₁ a ha
    · wram_simp
      rw [m₂ f (by omega)]
      have := hcp₁ 0 (by omega)
      rwa [Nat.add_zero] at this
    · wram_simp
      rw [m₂ _ (by omega)]
      have := hcp₁ (1 + j) (by omega)
      rwa [← Nat.add_assoc] at this
    · wram_simp
      exact hout₂'
    · wram_simp
      omega
    · wram_simp
      omega
  obtain ⟨z₃, gP', acc', hz₃, hinv'⟩ := loop_exec hw hG hR hfit (N * N) _ [] y₃ hinv
  refine WP.of_execWithin hz₃ ?_
  have hacc : acc' = socleFactorsF O15 O11 O6 gG gR := by
    have h := hinv'.out_eq
    simpa only [socleFactorsLoop, List.append_nil] using h
  have hlo₃ := hinv'.lo
  have hhi₃ := hinv'.hi
  have hlen₃ := hinv'.len_le
  simp only [loopAlloc, Nat.add_zero] at hhi₃
  have hV₃ : z₃.regs frontier ≤ 2 ^ w - 1 := le_sentinel (hfit.of_le (by omega))
  have hcong : ∀ a, z₃.mem a < z₃.regs frontier →
      (z₃.write f acc'.length).mem a = z₃.mem a := by
    intro a ha
    have hne : a ≠ f := by
      rintro rfl
      rw [hinv'.sent_res] at ha
      omega
    rw [Data.write_mem, Function.update_of_ne hne]
  have hfinal : PermListListAt w (z₃.write f acc'.length).mem f acc' (z₃.regs frontier) := by
    refine ⟨by omega, by rw [Data.write_mem, Function.update_self], fun j hj => ?_⟩
    rw [Data.write_mem, Function.update_of_ne (by omega), ← Data.write_mem]
    exact (hinv'.cells j hj).congr_lt hcong
  rw [hacc] at hfinal hlen₃
  wram_exec [hinv'.res_eq, hinv'.cnt_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold time
    omega
  · wram_simp
    exact hinv'.res_eq
  · rw [← hacc]
    wram_simp
    rw [hacc]
    exact hfinal
  · wram_simp
    exact hlo₃
  · wram_simp
    omega
  · wram_simp
    exact hinv'.mem_lt a ha
  · wram_simp
    exact hinv'.pG_eq
  · wram_simp
    exact hinv'.pR_eq
  · wram_simp
    exact hinv'.nn_eq
  · wram_simp
    exact hinv'.beta_eq
  · wram_simp
    exact hinv'.half_eq

/-- `SocleFactorsW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) {r' w : ℕ} (g : Fin (32 + bk C15 C11 C6) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ}
    {gG gR : List (Equiv.Perm (Fin N))} (hf : x.regs (g frontier) = f)
    (hN : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hG : PermListAt w x.mem (x.regs (g pG)) gG f)
    (hR : PermListAt w x.mem (x.regs (g pR)) gR f) (hfit : Fits w (f + alloc C15 C11 C6 gG gR)) :
    ∃ y, ExecWithin w ((program C15 C11 C6).rename g) x y (time C15 C11 C6 gG gR) ∧
      y.regs (g res) = f ∧
      PermListListAt w y.mem f (socleFactorsF O15 O11 O6 gG gR) (y.regs (g frontier)) ∧
      f + 1 + N * N ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc C15 C11 C6 gG gR ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pG) = x.regs (g pG) ∧
      y.regs (g pR) = x.regs (g pR) ∧ y.regs (g nn) = N ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec C15 C11 C6 hw (x.comap g) hf hN hbeta hhalf hG hR hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-! #### Closed-form bounds from the contracts' size bounds -/

section Bounds

variable {N : ℕ}

/-- The polynomial bound is monotone in the size. -/
theorem citedPolyBound_mono (c : ℕ) {s s' : ℕ} (h : s ≤ s') :
    citedPolyBound c s ≤ citedPolyBound c s' :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

/-- The size of the input of [KL90, P15(i)]. -/
theorem permListsSize_pair (gG gR : List (Equiv.Perm (Fin N))) :
    permListsSize [gG, gR] = N + gG.length + gR.length := by
  simp only [permListsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The size of the input of [KL90, P11(iii)] in an iteration. -/
theorem permListsSize_append_pair (gP gR : List (Equiv.Perm (Fin N))) :
    permListsSize [gP ++ gR, gR] = N + gP.length + 2 * gR.length := by
  simp only [permListsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_append]
  omega

/-- The size of the input of [KL90, P6(i)] in an iteration. -/
theorem permListsSize_four (gG gR gP gT : List (Equiv.Perm (Fin N))) :
    permListsSize [gG, gR, gP, gT] = N + gG.length + gR.length + gP.length + gT.length := by
  simp only [permListsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **The first term of the chief series** has at most as many generators as the bound of
[KL90, P11(iii)] (`run_size`). -/
theorem length_le_of_head?_eq_some (C11 : QuotientChiefSeriesCode O11)
    {gP gR gT : List (Equiv.Perm (Fin N))} (h : (O11.run (gP ++ gR) gR).head? = some gT) :
    gT.length ≤ citedPolyBound C11.c (N + gP.length + 2 * gR.length) := by
  have hs := C11.run_size (gP ++ gR) gR
  rw [permListsSize_append_pair] at hs
  cases hrun : O11.run (gP ++ gR) gR with
  | nil => rw [hrun] at h; simp at h
  | cons a rest =>
    rw [hrun] at h hs
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [permListListSize, List.length_cons, List.map_cons, List.sum_cons] at hs
    omega

/-- Every current product reached by the remaining `k` iterations from `gP` has at most `B`
generators. -/
def TraceLe (O11 : QuotientChiefSeriesOracle) (O6 : QuotientCentralizerOracle)
    (gG gR : List (Equiv.Perm (Fin N))) (B : ℕ) : ℕ → List (Equiv.Perm (Fin N)) → Prop
  | 0, _ => True
  | k + 1, gP => gP.length ≤ B ∧ ∀ gT, (O11.run (gP ++ gR) gR).head? = some gT →
      TraceLe O11 O6 gG gR B k (O6.run gG gR gP gT)

/-- **The cost of one iteration** whose current product has at most `B` generators, for `N`
points, `g = |gG|` and `r = |gR|`: the concatenation, the bound of [KL90, P11(iii)], and the bound
of [KL90, P6(i)] with the first term bounded through `run_size` of P11(iii). -/
def iterTimeBound (C11 : QuotientChiefSeriesCode O11) (C6 : QuotientCentralizerCode O6)
    (N g r B : ℕ) : ℕ :=
  7 * (B + r) + citedPolyBound C11.c (N + B + 2 * r) +
    citedPolyBound C6.c (N + g + r + B + citedPolyBound C11.c (N + B + 2 * r)) + 78

variable {C15 : QuotientSocleCode O15} {C11 : QuotientChiefSeriesCode O11}
  {C6 : QuotientCentralizerCode O6} {gG gR : List (Equiv.Perm (Fin N))}

/-- **The iterations, bounded per iteration**: if every product along the run has at most `B`
generators, then `loopTime ≤ k · iterTimeBound + 2`. -/
theorem loopTime_le {B : ℕ} : ∀ (k : ℕ) (gP : List (Equiv.Perm (Fin N))),
    TraceLe O11 O6 gG gR B k gP →
    loopTime C11 C6 gG gR k gP ≤ k * iterTimeBound C11 C6 N gG.length gR.length B + 2
  | 0, _, _ => by simp [loopTime]
  | k + 1, gP, ⟨hP, hnext⟩ => by
    have h11 : citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) ≤
        citedPolyBound C11.c (N + B + 2 * gR.length) := by
      rw [permListsSize_append_pair]
      exact citedPolyBound_mono _ (by omega)
    cases hh : (O11.run (gP ++ gR) gR).head? with
    | none =>
      have hX : PermListAppendW.time gP.length gR.length +
          citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) + 20 ≤
          iterTimeBound C11 C6 N gG.length gR.length B := by
        unfold PermListAppendW.time iterTimeBound
        omega
      rw [loopTime_succ_none hh, Nat.succ_mul]
      omega
    | some gT =>
      have hT := length_le_of_head?_eq_some C11 hh
      have hT' : citedPolyBound C11.c (N + gP.length + 2 * gR.length) ≤
          citedPolyBound C11.c (N + B + 2 * gR.length) := citedPolyBound_mono _ (by omega)
      have h6 : citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) ≤
          citedPolyBound C6.c (N + gG.length + gR.length + B +
            citedPolyBound C11.c (N + B + 2 * gR.length)) := by
        rw [permListsSize_four]
        exact citedPolyBound_mono _ (by omega)
      have ih := loopTime_le k _ (hnext gT hh)
      have hX : PermListAppendW.time gP.length gR.length +
          citedPolyBound C11.c (permListsSize [gP ++ gR, gR]) + 20 +
          (citedPolyBound C6.c (permListsSize [gG, gR, gP, gT]) + 20) ≤
          iterTimeBound C11 C6 N gG.length gR.length B := by
        unfold PermListAppendW.time iterTimeBound
        omega
      rw [loopTime_succ_some hh, Nat.succ_mul]
      omega

/-- The allocation of the iterations is at most their instruction bound. -/
theorem loopAlloc_le_loopTime : ∀ (k : ℕ) (gP : List (Equiv.Perm (Fin N))),
    loopAlloc C11 C6 gG gR k gP ≤ loopTime C11 C6 gG gR k gP
  | 0, _ => by simp [loopAlloc, loopTime]
  | k + 1, gP => by
    cases hh : (O11.run (gP ++ gR) gR).head? with
    | none =>
      rw [loopAlloc_succ_none hh, loopTime_succ_none hh]
      unfold PermListAppendW.time
      omega
    | some gT =>
      have ih := loopAlloc_le_loopTime k (O6.run gG gR gP gT)
      rw [loopAlloc_succ_some hh, loopTime_succ_some hh]
      unfold PermListAppendW.time
      omega

/-- **The allocation is at most the instruction bound.** -/
theorem alloc_le_time : alloc C15 C11 C6 gG gR ≤ time C15 C11 C6 gG gR := by
  have := loopAlloc_le_loopTime (C11 := C11) (C6 := C6) (gG := gG) (gR := gR) (N * N)
    (O15.run gG gR)
  unfold alloc time
  omega

/-- **The instruction bound, per iteration**: if every product along the run has at most `B`
generators, the program runs within `(c₁₅ (N + |gG| + |gR| + 1))^c₁₅ + N² · iterTimeBound B +
5 N² + 42` instructions: at most `N²` iterations, each charged the bounds of P11(iii) and P6(i) at
sizes bounded through `B` and `run_size`. -/
theorem time_le_of_traceLe {B : ℕ}
    (h : TraceLe O11 O6 gG gR B (N * N) (O15.run gG gR)) :
    time C15 C11 C6 gG gR ≤ citedPolyBound C15.c (N + gG.length + gR.length) +
      N * N * iterTimeBound C11 C6 N gG.length gR.length B + 5 * (N * N) + 42 := by
  have := loopTime_le (C11 := C11) (C6 := C6) (N * N) _ h
  unfold time
  rw [permListsSize_pair]
  omega

/-- A uniform bound `B` on the number of generators returned by [KL90, P6(i)] (for the given
`gG`, `gR`) and returned by [KL90, P15(i)] bounds every product along the run. -/
theorem traceLe_of_uniform {B : ℕ}
    (hB : ∀ gA gB : List (Equiv.Perm (Fin N)), (O6.run gG gR gA gB).length ≤ B) :
    ∀ (k : ℕ) (gP : List (Equiv.Perm (Fin N))), gP.length ≤ B → TraceLe O11 O6 gG gR B k gP
  | 0, _, _ => trivial
  | k + 1, gP, hP => ⟨hP, fun gT _ => traceLe_of_uniform hB k _ (hB gP gT)⟩

/-- **The polynomial instruction bound under a uniform size bound** `B` on the outputs of
[KL90, P15(i)] and [KL90, P6(i)]: `N² · iterTimeBound B` plus the socle call and `5 N² + 42`.
Such a `B`, polynomial in `N + |gG| + |gR|`, follows from a `run_size` of
`QuotientCentralizerCode` that does not depend on `|gA|, |gB|` (see the module docstring). -/
theorem time_le_of_run_length_le {B : ℕ} (h0 : (O15.run gG gR).length ≤ B)
    (hB : ∀ gA gB : List (Equiv.Perm (Fin N)), (O6.run gG gR gA gB).length ≤ B) :
    time C15 C11 C6 gG gR ≤ citedPolyBound C15.c (N + gG.length + gR.length) +
      N * N * iterTimeBound C11 C6 N gG.length gR.length B + 5 * (N * N) + 42 :=
  time_le_of_traceLe (traceLe_of_uniform hB _ _ h0)

/-- **The polynomial instruction bound.** With the contracts' `run_size` (P15(i) and P6(i) both
bounded in terms of `gG`, `gR` only), every product along the run has at most
`B = max (bound of P15(i)) (bound of P6(i))` generators, a polynomial in `N + |gG| + |gR|`. -/
theorem time_le_poly :
    time C15 C11 C6 gG gR ≤ citedPolyBound C15.c (N + gG.length + gR.length) +
      N * N * iterTimeBound C11 C6 N gG.length gR.length
        (max (citedPolyBound C15.c (permListsSize [gG, gR]))
          (citedPolyBound C6.c (permListsSize [gG, gR]))) + 5 * (N * N) + 42 :=
  time_le_of_run_length_le (le_max_of_le_left (C15.run_size gG gR))
    (fun gA gB => le_max_of_le_right (C6.run_size gG gR gA gB))

/-- **The iterated size bound** given by the contracts as stated: `run_size` of P15(i) bounds the
socle, and `run_size` of P6(i) and P11(iii) bound the next product by a polynomial in the current
one (cumulative maximum, so that it is monotone). Iterated `N²` times, this is in general
doubly exponential in `N²`. -/
def prodBound (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) (N g r : ℕ) : ℕ → ℕ
  | 0 => citedPolyBound C15.c (N + g + r)
  | i + 1 => max (prodBound C15 C11 C6 N g r i)
      (citedPolyBound C6.c (N + g + r + prodBound C15 C11 C6 N g r i +
        citedPolyBound C11.c (N + prodBound C15 C11 C6 N g r i + 2 * r)))

/-- `prodBound` is monotone. -/
theorem prodBound_mono (N g r : ℕ) {i j : ℕ} (h : i ≤ j) :
    prodBound C15 C11 C6 N g r i ≤ prodBound C15 C11 C6 N g r j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

/-- The products along the run are bounded by `prodBound` (from the contracts' `run_size`). -/
theorem traceLe_prodBound : ∀ (k i : ℕ) (gP : List (Equiv.Perm (Fin N))),
    gP.length ≤ prodBound C15 C11 C6 N gG.length gR.length i →
    TraceLe O11 O6 gG gR (prodBound C15 C11 C6 N gG.length gR.length (i + k)) k gP
  | 0, _, _, _ => trivial
  | k + 1, i, gP, hP => by
    refine ⟨hP.trans (prodBound_mono _ _ _ (by omega)), fun gT hh => ?_⟩
    have hT := length_le_of_head?_eq_some C11 hh
    have hT' : citedPolyBound C11.c (N + gP.length + 2 * gR.length) ≤
        citedPolyBound C11.c (N + prodBound C15 C11 C6 N gG.length gR.length i +
          2 * gR.length) := citedPolyBound_mono _ (by omega)
    have h6 := C6.run_size_four gG gR gP gT
    rw [permListsSize_four] at h6
    have hnext : (O6.run gG gR gP gT).length ≤
        prodBound C15 C11 C6 N gG.length gR.length (i + 1) := by
      refine le_max_of_le_right (h6.trans (citedPolyBound_mono _ ?_))
      omega
    have := traceLe_prodBound k (i + 1) _ hnext
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- **The instruction bound from the contracts as stated**: as `time_le_of_traceLe` with
`B = prodBound … (N²)` (iterated `run_size`). -/
theorem time_le_prodBound :
    time C15 C11 C6 gG gR ≤ citedPolyBound C15.c (N + gG.length + gR.length) +
      N * N * iterTimeBound C11 C6 N gG.length gR.length
        (prodBound C15 C11 C6 N gG.length gR.length (N * N)) + 5 * (N * N) + 42 := by
  apply time_le_of_traceLe
  have h0 : (O15.run gG gR).length ≤ prodBound C15 C11 C6 N gG.length gR.length 0 := by
    have := C15.run_size gG gR
    rw [permListsSize_pair] at this
    exact this
  have := traceLe_prodBound (C15 := C15) (C11 := C11) (C6 := C6) (N * N) 0 _ h0
  rwa [Nat.zero_add] at this

/-- **The socle factors as a contract**, in the shape `CitedRun` of `WordRAM/OracleContracts.lean`:
within `time C15 C11 C6 gG gR` instructions the program writes `socleFactorsF O15 O11 O6 gG gR` at
`f = res`, the final frontier lies in `[f, f + time]` (in fact below `f + alloc`), memory below
`f` is unchanged, and `pG`, `pR`, `nn`, `beta`, `half` are preserved. -/
theorem exec_citedRun (C15 : QuotientSocleCode O15) (C11 : QuotientChiefSeriesCode O11)
    (C6 : QuotientCentralizerCode O6) {w : ℕ} (hw : 2 ≤ w) (x : Data (32 + bk C15 C11 C6))
    {f : ℕ} {gG gR : List (Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hN : x.regs nn = N) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : PermListAt w x.mem (x.regs pG) gG f) (hR : PermListAt w x.mem (x.regs pR) gR f)
    (hfit : Fits w (f + alloc C15 C11 C6 gG gR)) :
    CitedRun w (program C15 C11 C6) x frontier [pG, pR, nn, beta, half] f
      (time C15 C11 C6 gG gR) fun y => y.regs res = f ∧
        PermListListAt w y.mem f (socleFactorsF O15 O11 O6 gG gR) (y.regs frontier) ∧
        y.regs frontier ≤ f + alloc C15 C11 C6 gG gR := by
  obtain ⟨y, hy, hres, hout, hlo, hhi, hmem, hpG, hpR, hnn, hb, hh⟩ :=
    exec C15 C11 C6 hw x hf hN hbeta hhalf hG hR hfit
  have hat := alloc_le_time (C15 := C15) (C11 := C11) (C6 := C6) (gG := gG) (gR := gR)
  refine ⟨y, hy, ⟨hres, hout, hhi⟩, by omega, by omega, hmem, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hpG
  · exact hpR
  · rw [hnn, hN]
  · rw [hb, hbeta]
  · rw [hh, hhalf]

end Bounds

end SocleFactorsW

end SingleExponentialLIP.WordRAM
