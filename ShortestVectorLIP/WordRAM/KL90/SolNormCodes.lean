import ShortestVectorLIP.WordRAM.KL90.LastDerivedW
import ShortestVectorLIP.WordRAM.KL90.PermFnW
import ShortestVectorLIP.Algorithm.KL90.RadicalChain
import ShortestVectorLIP.WordRAM.Machine.GDriver

/-!
# [KL90] stage W3 on the word RAM: interfaces and records of SOL-NORM

SOL-NORM (`Algorithm/KL90/SolNorm.lean`: Luks's p-NORM of Luk93, Lemma 9.4, with "normal
p-subgroup" replaced by "solvable normal subgroup") runs on the generic word-RAM driver
`WordRAM/Machine/GDriver.lean` as the coroutine `solCo O`. This file fixes the interfaces the
transitions use and the memory representations of its requests, answers and states. No result of
the paper is proved here.

## Code structures

The transitions call Lemma 9.3′ (`lemma93 O S`) and the centralizer of a normalized subgroup
(`centralizerGens O S H`, Luk93, Prop. 7.3). They enter as word-RAM codes with a contract in the
shape `CitedRun` of `WordRAM/OracleContracts.lean` and a monotone instruction bound:

* `Lemma93Code O`: from generators `S` (degree `n` in `nn`), `flag = 0` if `lemma93 O S = none`,
  and `flag = 1` with `lemma93 O S = some N` at `res` otherwise;
* `CentralizerCodeW O`: from `S` and `H`, `centralizerGens O S H` at `res`.

The concrete programs (Lemma93W, CentralizerW) instantiate them; programs built on these structures
read only their `code` fields, so after instantiation there is one fixed program.

## Representations (for the generic driver)

* requests: `PermListAt` (degree `n`);
* answers `OptListAt`: `none` is `[0]`, `some L` is `[1, →L]`;
* states `SolStateAt`: `afterN S N` is `[0, →S, →N]`, `afterC S` is `[1, →S]`;
* the environment: one cell holding the degree `n`;
* `solRep n : GCoRep (List (Perm (Fin n))) (Option (List (Perm (Fin n))))`.

## Record writers

Straight-line programs on named registers of any register file, writing at the frontier `F`
(`RecW`): `doneNone` (`[0]` and the outcome `done none`), `doneSome` (`[1, →L]` and `done (some L)`),
`callN` (state `afterN` and `call N`), `callC` (state `afterC` and `call C`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Code structures -/

/-- **Lemma 9.3′ on the word RAM**: a program computing `lemma93 O S` (`Algorithm/KL90/Lemma93.lean`)
as a flag and a list, within `time n |S|` instructions (which also bound the allocation). -/
structure Lemma93Code (O : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `S` (`PermListAt`). -/
  pS : Fin r
  /-- Input: the degree `n`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: `1` iff `lemma93 O S` is `some _`. -/
  flag : Fin r
  /-- Output: a pointer to the list `N` when `lemma93 O S = some N`. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pS, nn, beta, half, frontier, flag, res].Nodup
  /-- The instruction bound (degree, number of generators). -/
  time : ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {n n' s s' : ℕ}, n ≤ n' → s ≤ s' → time n s ≤ time n' s'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n f : ℕ} {S : List (Equiv.Perm (Fin n))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = n →
    PermListAt w x.mem (x.regs pS) S f → Fits w (f + time n S.length) →
    CitedRun w code x frontier [pS, nn, beta, half] f (time n S.length) fun y =>
      match lemma93 O S with
      | none => y.regs flag = 0
      | some N => y.regs flag = 1 ∧ PermListAt w y.mem (y.regs res) N (y.regs frontier)

/-- `Lemma93Code.exec` for the program run on the registers chosen by an injective `g`. -/
theorem Lemma93Code.exec_rename {O : MembershipOracle} (L : Lemma93Code O) {r' : ℕ}
    {g : Fin L.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs (g L.beta) = radix w)
    (hhalf : x.regs (g L.half) = w / 2) (hf : x.regs (g L.frontier) = f)
    (hnn : x.regs (g L.nn) = n) (hS : PermListAt w x.mem (x.regs (g L.pS)) S f)
    (hfit : Fits w (f + L.time n S.length)) :
    CitedRunIn g w L.code x L.frontier [L.pS, L.nn, L.beta, L.half] f (L.time n S.length)
      fun y => match lemma93 O S with
        | none => y.regs L.flag = 0
        | some N => y.regs L.flag = 1 ∧ PermListAt w y.mem (y.regs L.res) N (y.regs L.frontier) :=
  (L.exec (x.comap g) hw hbeta hhalf hf hnn hS hfit).rename hg

/-- **The centralizer of a normalized subgroup on the word RAM**: a program computing
`centralizerGens O S H` (`Algorithm/KL90/Centralizer.lean`, Luk93, Prop. 7.3) within
`time n |S| |H|` instructions (which also bound the allocation). -/
structure CentralizerCodeW (O : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the generators `S` (`PermListAt`). -/
  pS : Fin r
  /-- Input: a pointer to the generators `H` (`PermListAt`). -/
  pH : Fin r
  /-- Input: the degree `n`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to `centralizerGens O S H`. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pS, pH, nn, beta, half, frontier, res].Nodup
  /-- The instruction bound (degree, `|S|`, `|H|`). -/
  time : ℕ → ℕ → ℕ → ℕ
  /-- The bound is monotone. -/
  time_mono : ∀ {n n' s s' h h' : ℕ}, n ≤ n' → s ≤ s' → h ≤ h' → time n s h ≤ time n' s' h'
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n f : ℕ} {S H : List (Equiv.Perm (Fin n))}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → x.regs nn = n →
    PermListAt w x.mem (x.regs pS) S f → PermListAt w x.mem (x.regs pH) H f →
    Fits w (f + time n S.length H.length) →
    CitedRun w code x frontier [pS, pH, nn, beta, half] f (time n S.length H.length) fun y =>
      PermListAt w y.mem (y.regs res) (centralizerGens O S H) (y.regs frontier)

/-- `CentralizerCodeW.exec` for the program run on the registers chosen by an injective `g`. -/
theorem CentralizerCodeW.exec_rename {O : MembershipOracle} (Z : CentralizerCodeW O) {r' : ℕ}
    {g : Fin Z.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {n f : ℕ}
    {S H : List (Equiv.Perm (Fin n))} (hw : 2 ≤ w) (hbeta : x.regs (g Z.beta) = radix w)
    (hhalf : x.regs (g Z.half) = w / 2) (hf : x.regs (g Z.frontier) = f)
    (hnn : x.regs (g Z.nn) = n) (hS : PermListAt w x.mem (x.regs (g Z.pS)) S f)
    (hH : PermListAt w x.mem (x.regs (g Z.pH)) H f)
    (hfit : Fits w (f + Z.time n S.length H.length)) :
    CitedRunIn g w Z.code x Z.frontier [Z.pS, Z.pH, Z.nn, Z.beta, Z.half] f
      (Z.time n S.length H.length)
      fun y => PermListAt w y.mem (y.regs Z.res) (centralizerGens O S H) (y.regs Z.frontier) :=
  (Z.exec (x.comap g) hw hbeta hhalf hf hnn hS hH hfit).rename hg

/-! ### Representations -/

section Reps

variable {n : ℕ}

/-- **An optional list of permutations** at `p`: `none` is the cell `[0]`, `some L` the record
`[1, →L]` with `L` a `PermListAt`, all below `f`. -/
def OptListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : Option (List (Equiv.Perm (Fin n))) → ℕ → Prop
  | none, f => p < f ∧ m p = 0
  | some L, f => p + 1 < f ∧ m p = 1 ∧ PermListAt w m (m (p + 1)) L f

theorem OptListAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {o : Option (List (Equiv.Perm (Fin n)))}
    {f : ℕ} (h : OptListAt w m p o f) (hm : ∀ a < f, m' a = m a) : OptListAt w m' p o f := by
  cases o with
  | none => exact ⟨h.1, by rw [hm p h.1, h.2]⟩
  | some L =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, by rw [hm p (by omega), h2], ?_⟩
    rw [hm (p + 1) h1]
    exact h3.mono_mem hm

theorem OptListAt.mono {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {o : Option (List (Equiv.Perm (Fin n)))}
    {f f' : ℕ} (h : OptListAt w m p o f) (hf : f ≤ f') : OptListAt w m p o f' := by
  cases o with
  | none => exact ⟨by have := h.1; omega, h.2⟩
  | some L => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩

/-- **A suspended state of SOL-NORM** at `p`: `afterN S N` is `[0, →S, →N]`, `afterC S` is
`[1, →S]`. -/
def SolStateAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : SolState n → ℕ → Prop
  | .afterN S N, f => p + 2 < f ∧ m p = 0 ∧ PermListAt w m (m (p + 1)) S f ∧
      PermListAt w m (m (p + 2)) N f
  | .afterC S, f => p + 1 < f ∧ m p = 1 ∧ PermListAt w m (m (p + 1)) S f

theorem SolStateAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {st : SolState n} {f : ℕ}
    (h : SolStateAt w m p st f) (hm : ∀ a < f, m' a = m a) : SolStateAt w m' p st f := by
  cases st with
  | afterN S N =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, by rw [hm p (by omega), h2], ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]; exact h3.mono_mem hm
    · rw [hm (p + 2) h1]; exact h4.mono_mem hm
  | afterC S =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, by rw [hm p (by omega), h2], ?_⟩
    rw [hm (p + 1) h1]
    exact h3.mono_mem hm

theorem SolStateAt.mono {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {st : SolState n} {f f' : ℕ}
    (h : SolStateAt w m p st f) (hf : f ≤ f') : SolStateAt w m p st f' := by
  cases st with
  | afterN S N => exact ⟨by have := h.1; omega, h.2.1, h.2.2.1.mono hf, h.2.2.2.mono hf⟩
  | afterC S => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩

variable (n)

/-- Requests: generator lists of degree `n`. -/
def solReqRep : MemRep (List (Equiv.Perm (Fin n))) where
  At w m p S f := PermListAt w m p S f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf

/-- Answers: optional generator lists. -/
def solAnsRep : MemRep (Option (List (Equiv.Perm (Fin n)))) where
  At w m p o f := OptListAt w m p o f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf

/-- The environment: one cell holding the degree `n`. -/
def solEnvRep : MemRep Unit where
  At _ m p _ f := p < f ∧ m p = n
  mono_mem h hm := ⟨h.1, by rw [hm _ h.1, h.2]⟩
  mono h hf := ⟨by have := h.1; omega, h.2⟩

/-- The suspended states. -/
def solStateRep : MemRep (SolState n) where
  At w m p st f := SolStateAt w m p st f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf

/-- **The representations of SOL-NORM** for the generic driver. -/
def solRep : GCoRep (List (Equiv.Perm (Fin n))) (Option (List (Equiv.Perm (Fin n)))) :=
  ⟨solReqRep n, solAnsRep n, solEnvRep n⟩

end Reps

/-! ### Record writers -/

namespace RecW

variable {r : ℕ}

/-- `[0]` at `F` and the outcome `done none` (`[1, →F]`) at `F + 1`; frontier `F + 3`. -/
def doneNone (frontier res t one zero : Fin r) : Code .standard r := ram[
  res ← frontier + one; *frontier ← zero; *res ← one; t ← res + one; *t ← frontier;
  frontier ← t + one ]

/-- `[1, →a]` at `F` and the outcome `done` (`[1, →F]`) at `F + 2`; frontier `F + 4`. -/
def doneSome (frontier res t one a : Fin r) : Code .standard r := ram[
  *frontier ← one; t ← frontier + one; *t ← a; res ← t + one; *res ← one; t ← res + one;
  *t ← frontier; frontier ← t + one ]

/-- The state `[0, →a, →b]` at `F` and the outcome `call` (`[0, →b, →F]`) at `F + 3`; frontier
`F + 6`. -/
def callN (frontier res t one zero a b : Fin r) : Code .standard r := ram[
  *frontier ← zero; t ← frontier + one; *t ← a; t ← t + one; *t ← b; res ← t + one;
  *res ← zero; t ← res + one; *t ← b; t ← t + one; *t ← frontier; frontier ← t + one ]

/-- The state `[1, →a]` at `F` and the outcome `call` (`[0, →b, →F]`) at `F + 2`; frontier
`F + 5`. -/
def callC (frontier res t one zero a b : Fin r) : Code .standard r := ram[
  *frontier ← one; t ← frontier + one; *t ← a; res ← t + one; *res ← zero; t ← res + one;
  *t ← b; t ← t + one; *t ← frontier; frontier ← t + one ]

theorem doneNone_exec {frontier res t one zero : Fin r}
    (hd : [frontier, res, t, one, zero].Nodup) {w : ℕ} (x : Data r) {F : ℕ}
    (hF : x.regs frontier = F) (h1 : x.regs one = 1) (h0 : x.regs zero = 0)
    (hfit : Fits w (F + 3)) :
    ∃ y, ExecWithin w (doneNone frontier res t one zero) x y 6 ∧ y.regs res = F + 1 ∧
      y.regs frontier = F + 3 ∧ y.mem F = 0 ∧ y.mem (F + 1) = 1 ∧ y.mem (F + 2) = F ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q, q ≠ res → q ≠ t → q ≠ frontier → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7⟩, ⟨d8, d9⟩, d10⟩ := hd
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  unfold doneNone
  wram_exec [hF, h1, h0]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun c hc => by wram_simp, fun q hq1 hq2 hq3 => by wram_simp⟩

theorem doneSome_exec {frontier res t one a : Fin r}
    (hd : [frontier, res, t, one, a].Nodup) {w : ℕ} (x : Data r) {F : ℕ}
    (hF : x.regs frontier = F) (h1 : x.regs one = 1) (hfit : Fits w (F + 4)) :
    ∃ y, ExecWithin w (doneSome frontier res t one a) x y 8 ∧ y.regs res = F + 2 ∧
      y.regs frontier = F + 4 ∧ y.mem F = 1 ∧ y.mem (F + 1) = x.regs a ∧ y.mem (F + 2) = 1 ∧
      y.mem (F + 3) = F ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q, q ≠ res → q ≠ t → q ≠ frontier → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7⟩, ⟨d8, d9⟩, d10⟩ := hd
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  unfold doneSome
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun c hc => by wram_simp, fun q hq1 hq2 hq3 => by wram_simp⟩

theorem callN_exec {frontier res t one zero a b : Fin r}
    (hd : [frontier, res, t, one, zero, a, b].Nodup) {w : ℕ} (x : Data r) {F : ℕ}
    (hF : x.regs frontier = F) (h1 : x.regs one = 1) (h0 : x.regs zero = 0)
    (hfit : Fits w (F + 6)) :
    ∃ y, ExecWithin w (callN frontier res t one zero a b) x y 12 ∧ y.regs res = F + 3 ∧
      y.regs frontier = F + 6 ∧ y.mem F = 0 ∧ y.mem (F + 1) = x.regs a ∧
      y.mem (F + 2) = x.regs b ∧ y.mem (F + 3) = 0 ∧ y.mem (F + 4) = x.regs b ∧
      y.mem (F + 5) = F ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q, q ≠ res → q ≠ t → q ≠ frontier → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, ⟨d7, d8, d9, d10, d11⟩, ⟨d12, d13, d14, d15⟩,
    ⟨d16, d17, d18⟩, ⟨d19, d20⟩, d21⟩ := hd
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  have f5 : Fits w (F + 5) := hfit.of_le (by omega)
  unfold callN
  wram_exec [hF, h1, h0]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, fun c hc => by wram_simp, fun q hq1 hq2 hq3 => by wram_simp⟩

theorem callC_exec {frontier res t one zero a b : Fin r}
    (hd : [frontier, res, t, one, zero, a, b].Nodup) {w : ℕ} (x : Data r) {F : ℕ}
    (hF : x.regs frontier = F) (h1 : x.regs one = 1) (h0 : x.regs zero = 0)
    (hfit : Fits w (F + 5)) :
    ∃ y, ExecWithin w (callC frontier res t one zero a b) x y 10 ∧ y.regs res = F + 2 ∧
      y.regs frontier = F + 5 ∧ y.mem F = 1 ∧ y.mem (F + 1) = x.regs a ∧ y.mem (F + 2) = 0 ∧
      y.mem (F + 3) = x.regs b ∧ y.mem (F + 4) = F ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ q, q ≠ res → q ≠ t → q ≠ frontier → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, ⟨d7, d8, d9, d10, d11⟩, ⟨d12, d13, d14, d15⟩,
    ⟨d16, d17, d18⟩, ⟨d19, d20⟩, d21⟩ := hd
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  unfold callC
  wram_exec [hF, h1, h0]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun c hc => by wram_simp, fun q hq1 hq2 hq3 => by wram_simp⟩

end RecW

/-! ### The written records as outcomes of transitions -/

section Outcomes

variable {n : ℕ} {w F : ℕ} {m : ℕ → ℕ}

/-- The cells of `doneNone` form the outcome `done none`. -/
theorem gYieldAt_doneNone (h0 : m F = 0) (h1 : m (F + 1) = 1) (h2 : m (F + 2) = F) :
    GYieldAt (solRep n) (solStateRep n) w m (F + 1) (.done none) (F + 3) := by
  refine ⟨by omega, h1, ?_⟩
  show OptListAt w m (m (F + 1 + 1)) (none : Option (List (Equiv.Perm (Fin n)))) (F + 3)
  rw [show F + 1 + 1 = F + 2 by omega, h2]
  exact ⟨by omega, h0⟩

/-- The cells of `doneSome` form the outcome `done (some L)`. -/
theorem gYieldAt_doneSome {L : List (Equiv.Perm (Fin n))} {q : ℕ} (h0 : m F = 1)
    (h1 : m (F + 1) = q) (h2 : m (F + 2) = 1) (h3 : m (F + 3) = F)
    (hL : PermListAt w m q L (F + 4)) :
    GYieldAt (solRep n) (solStateRep n) w m (F + 2) (.done (some L)) (F + 4) := by
  refine ⟨by omega, h2, ?_⟩
  show OptListAt w m (m (F + 2 + 1)) (some L) (F + 4)
  rw [show F + 2 + 1 = F + 3 by omega, h3]
  exact ⟨by omega, h0, by rw [h1]; exact hL⟩

/-- The cells of `callN` form the outcome `call N (afterN S N)`. -/
theorem gYieldAt_callN {S N : List (Equiv.Perm (Fin n))} {a b : ℕ} (h0 : m F = 0)
    (h1 : m (F + 1) = a) (h2 : m (F + 2) = b) (h3 : m (F + 3) = 0) (h4 : m (F + 4) = b)
    (h5 : m (F + 5) = F) (hS : PermListAt w m a S (F + 6)) (hN : PermListAt w m b N (F + 6)) :
    GYieldAt (solRep n) (solStateRep n) w m (F + 3) (.call N (.afterN S N)) (F + 6) := by
  refine ⟨by omega, h3, ?_, ?_⟩
  · show PermListAt w m (m (F + 3 + 1)) N (F + 6)
    rw [show F + 3 + 1 = F + 4 by omega, h4]
    exact hN
  · show SolStateAt w m (m (F + 3 + 2)) (.afterN S N) (F + 6)
    rw [show F + 3 + 2 = F + 5 by omega, h5]
    exact ⟨by omega, h0, by rw [h1]; exact hS, by rw [h2]; exact hN⟩

/-- The cells of `callC` form the outcome `call C (afterC S)`. -/
theorem gYieldAt_callC {S Cz : List (Equiv.Perm (Fin n))} {a b : ℕ} (h0 : m F = 1)
    (h1 : m (F + 1) = a) (h2 : m (F + 2) = 0) (h3 : m (F + 3) = b) (h4 : m (F + 4) = F)
    (hS : PermListAt w m a S (F + 5)) (hC : PermListAt w m b Cz (F + 5)) :
    GYieldAt (solRep n) (solStateRep n) w m (F + 2) (.call Cz (.afterC S)) (F + 5) := by
  refine ⟨by omega, h2, ?_, ?_⟩
  · show PermListAt w m (m (F + 2 + 1)) Cz (F + 5)
    rw [show F + 2 + 1 = F + 3 by omega, h3]
    exact hC
  · show SolStateAt w m (m (F + 2 + 2)) (.afterC S) (F + 5)
    rw [show F + 2 + 2 = F + 4 by omega, h4]
    exact ⟨by omega, h0, by rw [h1]; exact hS⟩

end Outcomes

end ShortestVectorLIP.WordRAM.KL90W
