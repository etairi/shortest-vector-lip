import SingleExponentialLIP.WordRAM.LinAlg.Bareiss
import SingleExponentialLIP.Algorithm.SLP
import SingleExponentialLIP.Algorithm.MatrixGroups
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Permutations on the word RAM

In Section 4 of the paper, permutation-group operations are performed on the `3^d` residue
vectors of `M/3M`, on which the given matrix group acts faithfully (Lemma 8), and group elements
are handled as straight-line programs over the generators [KL90, Secs. 3–4, 9]. This file is the
word-RAM (Level W) counterpart of the Level-F definitions used there: permutation arithmetic,
the evaluation of straight-line programs on permutations (refining `Algorithm.SLP.eval`,
`Algorithm/SLP.lean`), and the permutation of an integer matrix modulo `3` (refining
`Algorithm.permOf3`, `Algorithm/MatrixGroups.lean`). It proves no numbered lemma of the paper.

Permutation entries are below `N`, which is below an address, so they are single words; only the
reduction of the integer entries of a matrix modulo `3` reads multi-word numbers.

## Representation

* `PermAt w m p σ f`: a permutation `σ` of `Fin N` as a word array: the cell `p` holds `N` and the
  cell `p + 1 + i` holds `σ i`, below `f`. Frame lemmas `PermAt.frame`, `PermAt.mono_mem`,
  `PermAt.mono`; uniqueness `PermAt.unique`, `PermAt.card_eq`; `PermAt.wordsAt` (as `WordsAt`).
* `PermListAt w m q l f`: a list of permutations as an array of pointers: the cell `q` holds the
  length and the cell `q + 1 + k` a pointer to `l[k]`. Frames and `PermListAt.unique`.
* `SLPAt m p P f`: a straight-line program: the cell `p` holds the number of instructions, then
  for each instruction a tag word (`0` for `gen`, `1` for `mul`, `2` for `inv`) and its one or two
  arguments (`slpInstrWords`, `slpWords`). Frames and `SLPAt.word` (the words of instruction `k`).

## Programs

All programs follow the allocation discipline of `Bignum/Basic.lean`: nothing below the initial
frontier `f` is written, new data lie in `[f, frontier)`, and every cell read is written first.

* `PermMul` (12 registers): `σ * τ` (`i ↦ σ (τ i)`) at `f`; `time N = 9 N + 11`,
  `alloc N = N + 1`.
* `PermInv` (12 registers): `σ⁻¹` at `f`, by scattering `i` to the position `σ i`;
  `time N = 7 N + 10`, `alloc N = N + 1`.
* `PermOne` (12 registers): the identity of `Fin N` at `f`; `time N = 5 N + 8`,
  `alloc N = N + 1`.
* `PermEq` (12 registers): a flag, `1` iff `σ = τ`; `time N = 10 N + 8`; memory unchanged.
* `PermApply` (4 registers): the point `σ k`; `time = 4`; memory unchanged.
* `SLPEvalPerm` (34 registers; `PermMul`, `PermInv`, `PermOne` in the bank `0, …, 11`): from
  generators `S` (`PermListAt`) and a program `P` (`SLPAt`), the identity at `f`, an array of
  pointers to all values `SLP.values S P` (`PermListAt`, register `resv`), and in `res` the address
  of `SLP.eval S P`. References to later instructions and to missing generators give the identity,
  as in `SLP.step`; a `gen` value shares the generator. `time N L = L (9 N + 37) + 5 N + 30` and
  `alloc N L = (L + 1) (N + 2)` for `L = |P|`.
* `PermOf3W` (32 registers): from an integer table (`IntTableAt`) whose `d × d` entries are those of
  `g ∈ GL_d(ℤ)`, the permutation `permOf3 g` of `Fin (3^d)` at `f`. Each entry is reduced modulo `3`
  directly on its digits (Horner's rule from the most significant digit, `horner_mod_three`, then
  the sign, `toNat_emod_three`) into a `d²`-cell scratch matrix; then for each `k < 3^d` the base-`3`
  digits of `k` are decoded into `d` scratch cells, multiplied by the reduced matrix modulo `3`, and
  re-encoded (`permOf3_val_eq`). For entries of at most `L` digits,
  `time d L = 3^d (10 d² + 18 d + 15) + d² (8 L + 18) + 4 d + 22` and `alloc d = 3^d + d² + d + 8`
  (the slack makes the width hypothesis imply `w ≥ 4`).

Each program has a main theorem `exec` and a form `exec_rename` on injectively renamed registers.

## Main results

* `PermMul.exec`, `PermInv.exec`, `PermOne.exec`, `PermEq.exec`, `PermApply.exec`.
* `SLPEvalPerm.exec`: the evaluation refines `SLP.eval` (and `SLP.values`).
* `PermOf3W.exec`: the computed permutation is `permOf3 g`.
* `permOf3_val_eq`: `permOf3` in coordinates, `Σᵢ ((Σⱼ (gᵢⱼ mod 3) kⱼ) mod 3) 3^i` for the base-`3`
  digits `kⱼ` of `k`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Representation -/

/-- A permutation `σ` of `Fin N` at `p`: the cell `p` holds `N` and the cell `p + 1 + i` holds
`σ i`, all below `f`. The entries are single words, so the width plays no role; it is an argument
for uniformity with the multi-word representations such as `IntAt w m p z f`. -/
def PermAt (_w : ℕ) (m : ℕ → ℕ) (p : ℕ) {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : ℕ) : Prop :=
  p + 1 + N ≤ f ∧ m p = N ∧ ∀ i : Fin N, m (p + 1 + (i : ℕ)) = (σ i : ℕ)

/-- A list of permutations at `q`: the cell `q` holds the length of `l` and the cell `q + 1 + k`
a pointer to the permutation `l[k]` (`PermAt`), all below `f`. -/
def PermListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (l : List (Equiv.Perm (Fin N))) (f : ℕ) :
    Prop :=
  q + 1 + l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), PermAt w m (m (q + 1 + k)) l[k] f

section PermFrame

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {N : ℕ} {σ : Equiv.Perm (Fin N)}

/-- A permutation at `p` depends only on the cells in `[p, p + 1 + N)`. -/
theorem PermAt.frame (h : PermAt w m p σ f) (hm : ∀ a, p ≤ a → a < p + 1 + N → m' a = m a) :
    PermAt w m' p σ f :=
  ⟨h.1, by rw [hm p le_rfl (by omega), h.2.1], fun i => by
    rw [hm _ (by omega) (by have := i.2; omega), h.2.2 i]⟩

/-- **Frame.** A permutation below `f` stays valid when memory below `f` is unchanged. -/
theorem PermAt.mono_mem (h : PermAt w m p σ f) (hm : ∀ a < f, m' a = m a) :
    PermAt w m' p σ f :=
  h.frame fun a _ ha => hm a (lt_of_lt_of_le ha h.1)

/-- Raising the bound keeps a permutation valid. -/
theorem PermAt.mono (h : PermAt w m p σ f) {f' : ℕ} (hf : f ≤ f') : PermAt w m p σ f' :=
  ⟨h.1.trans hf, h.2⟩

/-- The length cell of a permutation lies below `f`. -/
theorem PermAt.lt (h : PermAt w m p σ f) : p < f := by
  have := h.1
  omega

/-- The entries of a permutation of `Fin N` are below `N`. -/
theorem PermAt.apply_lt (h : PermAt w m p σ f) {j : ℕ} (hj : j < N) : m (p + 1 + j) < N := by
  have e := h.2.2 ⟨j, hj⟩
  rw [e]
  exact (σ _).2

/-- A permutation as a word array: the entries `σ 0, …, σ (N - 1)` at `p + 1`. -/
theorem PermAt.wordsAt (h : PermAt w m p σ f) :
    WordsAt m (p + 1) (List.ofFn fun i => (σ i : ℕ)) f := by
  refine ⟨by rw [List.length_ofFn]; exact h.1, fun a ha => ?_⟩
  rw [List.length_ofFn] at ha
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ha), List.getElem_ofFn]
  exact h.2.2 ⟨a, ha⟩

/-- The length cell determines the degree. -/
theorem PermAt.card_eq {N' f' : ℕ} {τ : Equiv.Perm (Fin N')} (h : PermAt w m p σ f)
    (h' : PermAt w m p τ f') : N = N' :=
  h.2.1.symm.trans h'.2.1

/-- **The representation determines the permutation.** -/
theorem PermAt.unique {f' : ℕ} {τ : Equiv.Perm (Fin N)} (h : PermAt w m p σ f)
    (h' : PermAt w m p τ f') : σ = τ :=
  Equiv.ext fun i => Fin.ext ((h.2.2 i).symm.trans (h'.2.2 i))

variable {q : ℕ} {l : List (Equiv.Perm (Fin N))}

/-- **Frame.** A list of permutations below `f` stays valid when memory below `f` is unchanged. -/
theorem PermListAt.mono_mem (h : PermListAt w m q l f) (hm : ∀ a < f, m' a = m a) :
    PermListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact (hl k hk).mono_mem hm

/-- Raising the bound keeps a list of permutations valid. -/
theorem PermListAt.mono (h : PermListAt w m q l f) {f' : ℕ} (hf : f ≤ f') :
    PermListAt w m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => (h.2.2 k hk).mono hf⟩

/-- **The representation determines the list.** -/
theorem PermListAt.unique {f' : ℕ} {l' : List (Equiv.Perm (Fin N))} (h : PermListAt w m q l f)
    (h' : PermListAt w m q l' f') : l = l' := by
  have hlen : l.length = l'.length := h.2.1.symm.trans h'.2.1
  exact List.ext_getElem hlen fun k hk hk' => (h.2.2 k hk).unique (h'.2.2 k hk')

end PermFrame

/-! ### Products -/

namespace PermMul

/-- The address of `σ` (preserved). -/
abbrev pa : Fin 12 := 0
/-- The address of `τ` (preserved). -/
abbrev pb : Fin 12 := 1
/-- The frontier: the first free address, advanced past the result. -/
abbrev frontier : Fin 12 := 2
/-- The result: the address of `σ * τ`, the initial frontier. -/
abbrev res : Fin 12 := 3
/-- The degree `N`. -/
abbrev n : Fin 12 := 4
/-- Loop index. -/
abbrev i : Fin 12 := 5
/-- The address of the first entry of `σ`. -/
abbrev sa : Fin 12 := 6
/-- The address of the first entry of `τ`. -/
abbrev sb : Fin 12 := 7
/-- The address of the first entry of the result. -/
abbrev dst : Fin 12 := 8
/-- Address scratch. -/
abbrev addr : Fin 12 := 9
/-- Value scratch. -/
abbrev t : Fin 12 := 10
/-- Constant one. -/
abbrev one : Fin 12 := 11

/-- Write `σ (τ i)` at `dst + i`. -/
def body : Code .standard 12 := ram[
  addr ← sb + i; t ← *addr; addr ← sa + t; t ← *addr; addr ← dst + i; *addr ← t; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt i n) body

/-- Write `N` at the frontier, then the entries `σ (τ i)`, and advance the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; n ← *pa; *res ← n; sa ← pa + one; sb ← pb + one; dst ← res + one;
  i ← #0; ⟪loop⟫; frontier ← dst + n ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 9 * N + 11

/-- The cells allocated at the frontier for degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The loop invariant after `j` entries. -/
private def Inv (pA pB f N : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs sa = pA + 1 ∧ y.regs sb = pB + 1 ∧ y.regs dst = f + 1 ∧ y.regs n = N ∧
    y.regs one = 1 ∧ (∀ k < j, y.mem (f + 1 + k) = m (pA + 1 + m (pB + 1 + k))) ∧
    ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = Function.update m f N a

private theorem body_step {w pA pB f N : ℕ} {m : ℕ → ℕ} (hA : pA + 1 + N ≤ f)
    (hB : pB + 1 + N ≤ f) (hτ : ∀ k < N, m (pB + 1 + k) < N) (hfit : Fits w (f + (N + 1)))
    (y : Data 12) (hy : Inv pA pB f N m (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 7 ∧ Inv pA pB f N m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hys, hyb, hyd, hyn, hyo, hdone, hrest⟩ := hy
  have htl := hτ _ hlt
  have hreadB : y.mem (pB + 1 + y.regs i) = m (pB + 1 + y.regs i) := by
    rw [hrest _ (by omega), Function.update_of_ne (by omega)]
  have hreadA : y.mem (pA + 1 + m (pB + 1 + y.regs i)) =
      m (pA + 1 + m (pB + 1 + y.regs i)) := by
    rw [hrest _ (by omega), Function.update_of_ne (by omega)]
  have h1 : Fits w (pB + 1 + y.regs i) := hfit.of_le (by omega)
  have h2 : Fits w (pA + 1 + m (pB + 1 + y.regs i)) := hfit.of_le (by omega)
  have h3 : Fits w (f + 1 + y.regs i) := hfit.of_le (by omega)
  have h4 : Fits w (y.regs i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ :=
    prefix_write_step (e := fun k => m (pA + 1 + m (pB + 1 + k))) hdone hrest rfl
  unfold body
  wram_exec [hys, hyb, hyd, hyo, hreadB, hreadA]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  exact ⟨by wram_simp [hys], by wram_simp [hyb], by wram_simp [hyd], by wram_simp [hyn],
    by wram_simp [hyo], hc', hr'⟩

/-- **Product.** With `σ` at `pa` and `τ` at `pb` below the frontier `f` and `f + N + 1` fitting a
word, the program writes `σ * τ` (`i ↦ σ (τ i)`) at `f`, leaves `f` in `res` and advances the
frontier to `f + N + 1`, within `9 N + 11` instructions. Memory below `f` and the registers `pa`,
`pb` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N : ℕ} {σ τ : Equiv.Perm (Fin N)} {f : ℕ}
    (hf : x.regs frontier = f)
    (hpa : PermAt w x.mem (x.regs pa) σ f) (hpb : PermAt w x.mem (x.regs pb) τ f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧
      y.regs res = f ∧ PermAt w y.mem f (σ * τ) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  unfold alloc at hfit ⊢
  obtain ⟨hA, hAN, hAσ⟩ := hpa
  obtain ⟨hB, hBN, hBτ⟩ := hpb
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfa1 : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hfb1 : Fits w (x.regs pb + 1) := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hτ : ∀ k < N, x.mem (x.regs pb + 1 + k) < N := fun k hk => by
    rw [hBτ ⟨k, hk⟩]
    exact (τ _).2
  unfold program time
  wram_exec [hf, hAN]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv (x.regs pa) (x.regs pb) f N x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    unfold Inv
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨-, -, hzd, hzn, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body)
      (Inv (x.regs pa) (x.regs pb) f N x.mem) (fun y hy => hy.2.2.2.1)
      (body_step hA hB hτ hfit) (by omega) hP
  have hzr : z.regs res = y.regs res := hz.regs_eq (by decide)
  have hza : z.regs pa = y.regs pa := hz.regs_eq (by decide)
  have hzb : z.regs pb = y.regs pb := hz.regs_eq (by decide)
  rw [hyi] at hz
  subst hy
  refine WP.of_execWithin hz ?_
  wram_exec [hzd, hzn]
  refine ⟨by wram_simp [hzr], ?_, by wram_simp; omega, fun a ha => ?_, by wram_simp [hza],
    by wram_simp [hzb]⟩
  · wram_simp
    refine ⟨by omega, ?_, fun k => ?_⟩
    · rw [hrest f (by omega), Function.update_self]
    · rw [hdone k k.2, Equiv.Perm.mul_apply, hBτ k, hAσ (τ k)]
  · show z.mem a = x.mem a
    rw [hrest a (by omega), Function.update_of_ne (by omega)]

/-- **Product on renamed registers.** `PermMul.exec` for the program run on the registers chosen by
an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {σ τ : Equiv.Perm (Fin N)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpa : PermAt w x.mem (x.regs (g pa)) σ f) (hpb : PermAt w x.mem (x.regs (g pb)) τ f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      y.regs (g res) = f ∧ PermAt w y.mem f (σ * τ) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end PermMul

/-! ### Inverses -/

namespace PermInv

/-- The address of `σ` (preserved). -/
abbrev pa : Fin 12 := 0
/-- The frontier: the first free address, advanced past the result. -/
abbrev frontier : Fin 12 := 2
/-- The result: the address of `σ⁻¹`, the initial frontier. -/
abbrev res : Fin 12 := 3
/-- The degree `N`. -/
abbrev n : Fin 12 := 4
/-- Loop index. -/
abbrev i : Fin 12 := 5
/-- The address of the first entry of `σ`. -/
abbrev sa : Fin 12 := 6
/-- The address of the first entry of the result. -/
abbrev dst : Fin 12 := 8
/-- Address scratch. -/
abbrev addr : Fin 12 := 9
/-- Value scratch. -/
abbrev t : Fin 12 := 10
/-- Constant one. -/
abbrev one : Fin 12 := 11

/-- Write `i` at `dst + σ i`. -/
def body : Code .standard 12 := ram[
  addr ← sa + i; t ← *addr; addr ← dst + t; *addr ← i; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt i n) body

/-- Write `N` at the frontier, then `i` at the position `σ i` of the result for every `i`, and
advance the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; n ← *pa; *res ← n; sa ← pa + one; dst ← res + one; i ← #0;
  ⟪loop⟫; frontier ← dst + n ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 7 * N + 10

/-- The cells allocated at the frontier for degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The loop invariant after `j` entries, with `e k` the entry `σ k`. -/
private def Inv (pA f N : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs sa = pA + 1 ∧ y.regs dst = f + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧
    (∀ k < j, y.mem (f + 1 + m (pA + 1 + k)) = k) ∧
    ∀ a, (∀ k < j, a ≠ f + 1 + m (pA + 1 + k)) → y.mem a = Function.update m f N a

/-- Writing `j` at `f + 1 + e j` extends the invariant, for `e` injective on `[0, j]`. -/
private theorem scatter_step {m₀ m : ℕ → ℕ} {e : ℕ → ℕ} {f j : ℕ}
    (hinj : ∀ k < j, e k ≠ e j) (hdone : ∀ k < j, m (f + 1 + e k) = k)
    (hrest : ∀ a, (∀ k < j, a ≠ f + 1 + e k) → m a = m₀ a) :
    (∀ k < j + 1, Function.update m (f + 1 + e j) j (f + 1 + e k) = k) ∧
      ∀ a, (∀ k < j + 1, a ≠ f + 1 + e k) → Function.update m (f + 1 + e j) j a = m₀ a := by
  refine ⟨fun k hk => ?_, fun a ha => ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      exact Function.update_self _ _ _
    · have hne : f + 1 + e k ≠ f + 1 + e j := by
        have := hinj k (by omega)
        omega
      rw [Function.update_of_ne hne]
      exact hdone k (by omega)
  · rw [Function.update_of_ne (ha j (by omega))]
    exact hrest a fun k hk => ha k (by omega)

private theorem body_step {w pA f N : ℕ} {m : ℕ → ℕ} (hA : pA + 1 + N ≤ f)
    (hσ : ∀ k < N, m (pA + 1 + k) < N)
    (hinj : ∀ k₁ < N, ∀ k₂ < N, m (pA + 1 + k₁) = m (pA + 1 + k₂) → k₁ = k₂)
    (hfit : Fits w (f + (N + 1))) (y : Data 12) (hy : Inv pA f N m (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv pA f N m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hys, hyd, hyn, hyo, hdone, hrest⟩ := hy
  have hsl := hσ _ hlt
  have hread : y.mem (pA + 1 + y.regs i) = m (pA + 1 + y.regs i) := by
    rw [hrest _ (fun k _ => by omega), Function.update_of_ne (by omega)]
  have h1 : Fits w (pA + 1 + y.regs i) := hfit.of_le (by omega)
  have h2 : Fits w (f + 1 + m (pA + 1 + y.regs i)) := hfit.of_le (by omega)
  have h4 : Fits w (y.regs i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := scatter_step (e := fun k => m (pA + 1 + k))
    (fun k hk e => absurd (hinj k (by omega) (y.regs i) hlt e) (by omega)) hdone hrest
  unfold body
  wram_exec [hys, hyd, hyo, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  exact ⟨by wram_simp [hys], by wram_simp [hyd], by wram_simp [hyn], by wram_simp [hyo], hc', hr'⟩

/-- **Inverse.** With `σ` at `pa` below the frontier `f` and `f + N + 1` fitting a word, the program
writes `σ⁻¹` at `f`, leaves `f` in `res` and advances the frontier to `f + N + 1`, within
`7 N + 10` instructions. Memory below `f` and the register `pa` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N : ℕ} {σ : Equiv.Perm (Fin N)} {f : ℕ}
    (hf : x.regs frontier = f) (hpa : PermAt w x.mem (x.regs pa) σ f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧
      y.regs res = f ∧ PermAt w y.mem f σ⁻¹ (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa := by
  unfold alloc at hfit ⊢
  obtain ⟨hA, hAN, hAσ⟩ := hpa
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfa1 : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hσ : ∀ k < N, x.mem (x.regs pa + 1 + k) < N := fun k hk => by
    rw [hAσ ⟨k, hk⟩]
    exact (σ _).2
  have hinj : ∀ k₁ < N, ∀ k₂ < N,
      x.mem (x.regs pa + 1 + k₁) = x.mem (x.regs pa + 1 + k₂) → k₁ = k₂ := by
    intro k₁ h₁ k₂ h₂ e
    rw [hAσ ⟨k₁, h₁⟩, hAσ ⟨k₂, h₂⟩] at e
    exact congrArg Fin.val (σ.injective (Fin.ext e))
  unfold program time
  wram_exec [hf, hAN]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv (x.regs pa) f N x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    unfold Inv
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨-, hzd, hzn, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body)
      (Inv (x.regs pa) f N x.mem) (fun y hy => hy.2.2.1)
      (body_step hA hσ hinj hfit) (by omega) hP
  have hzr : z.regs res = y.regs res := hz.regs_eq (by decide)
  have hza : z.regs pa = y.regs pa := hz.regs_eq (by decide)
  rw [hyi] at hz
  subst hy
  refine WP.of_execWithin hz ?_
  wram_exec [hzd, hzn]
  refine ⟨by wram_simp [hzr], ?_, by wram_simp; omega, fun a ha => ?_, by wram_simp [hza]⟩
  · wram_simp
    refine ⟨by omega, ?_, fun k => ?_⟩
    · rw [hrest f (fun k _ => by omega), Function.update_self]
    · have hk : x.mem (x.regs pa + 1 + (σ⁻¹ k : ℕ)) = k := by
        rw [hAσ (σ⁻¹ k), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      calc z.mem (f + 1 + (k : ℕ)) = z.mem (f + 1 + x.mem (x.regs pa + 1 + (σ⁻¹ k : ℕ))) := by
            rw [hk]
        _ = (σ⁻¹ k : ℕ) := hdone _ (σ⁻¹ k).2
  · show z.mem a = x.mem a
    rw [hrest a (fun k _ => by omega), Function.update_of_ne (by omega)]

/-- **Inverse on renamed registers.** `PermInv.exec` for the program run on the registers chosen by
an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {σ : Equiv.Perm (Fin N)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hpa : PermAt w x.mem (x.regs (g pa)) σ f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      y.regs (g res) = f ∧ PermAt w y.mem f σ⁻¹ (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pa) = x.regs (g pa) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hpa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PermInv

/-! ### The identity -/

namespace PermOne

/-- The frontier: the first free address, advanced past the result. -/
abbrev frontier : Fin 12 := 2
/-- The result: the address of the identity, the initial frontier. -/
abbrev res : Fin 12 := 3
/-- The degree `N` (preserved). -/
abbrev n : Fin 12 := 4
/-- Loop index. -/
abbrev i : Fin 12 := 5
/-- The address of the first entry of the result. -/
abbrev dst : Fin 12 := 8
/-- Address scratch. -/
abbrev addr : Fin 12 := 9
/-- Constant one. -/
abbrev one : Fin 12 := 11

/-- Write `i` at `dst + i`. -/
def body : Code .standard 12 := ram[ addr ← dst + i; *addr ← i; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt i n) body

/-- Write `N` at the frontier, then the entries `0, …, N - 1`, and advance the frontier. -/
def program : Code .standard 12 := ram[
  one ← #1; res ← frontier; *res ← n; dst ← res + one; i ← #0; ⟪loop⟫; frontier ← dst + n ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 5 * N + 8

/-- The cells allocated at the frontier for degree `N`. -/
def alloc (N : ℕ) : ℕ := N + 1

/-- The loop invariant after `j` entries. -/
private def Inv (f N : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs dst = f + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ (∀ k < j, y.mem (f + 1 + k) = k) ∧
    ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = Function.update m f N a

private theorem body_step {w f N : ℕ} {m : ℕ → ℕ} (hfit : Fits w (f + (N + 1))) (y : Data 12)
    (hy : Inv f N m (y.regs i) y) (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 3 ∧ Inv f N m (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hyd, hyn, hyo, hdone, hrest⟩ := hy
  have h3 : Fits w (f + 1 + y.regs i) := hfit.of_le (by omega)
  have h4 : Fits w (y.regs i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => k) hdone hrest rfl
  unfold body
  wram_exec [hyd, hyo]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  exact ⟨by wram_simp [hyd], by wram_simp [hyn], by wram_simp [hyo], hc', hr'⟩

/-- **Identity.** With `N` in `n` and `f + N + 1` fitting a word, the program writes the identity
of `Fin N` at the frontier `f`, leaves `f` in `res` and advances the frontier to `f + N + 1`,
within `5 N + 8` instructions. Memory below `f` and the register `n` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N f : ℕ} (hf : x.regs frontier = f) (hn : x.regs n = N)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧
      y.regs res = f ∧ PermAt w y.mem f (1 : Equiv.Perm (Fin N)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs n = N := by
  unfold alloc at hfit ⊢
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hn]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv f N x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    unfold Inv
    exact ⟨by wram_simp, by wram_simp [hn], by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨hzd, hzn, -, hdone, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body)
      (Inv f N x.mem) (fun y hy => hy.2.1) (body_step hfit) (by omega) hP
  have hzr : z.regs res = y.regs res := hz.regs_eq (by decide)
  rw [hyi] at hz
  subst hy
  refine WP.of_execWithin hz ?_
  wram_exec [hzd, hzn]
  refine ⟨by wram_simp [hzr], ?_, by wram_simp; omega, fun a ha => ?_, by wram_simp [hzn]⟩
  · wram_simp
    refine ⟨by omega, ?_, fun k => ?_⟩
    · rw [hrest f (by omega), Function.update_self]
    · rw [hdone k k.2, Equiv.Perm.one_apply]
  · show z.mem a = x.mem a
    rw [hrest a (by omega), Function.update_of_ne (by omega)]

/-- **Identity on renamed registers.** `PermOne.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {N f : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g n) = N) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      y.regs (g res) = f ∧ PermAt w y.mem f (1 : Equiv.Perm (Fin N)) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc N ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g n) = N ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end PermOne

/-! ### Equality test -/

namespace PermEq

/-- The address of `σ` (preserved). -/
abbrev pa : Fin 12 := 0
/-- The address of `τ` (preserved). -/
abbrev pb : Fin 12 := 1
/-- The result flag: `1` if `σ = τ` and `0` otherwise. -/
abbrev flag : Fin 12 := 3
/-- The degree `N`. -/
abbrev n : Fin 12 := 4
/-- Loop index. -/
abbrev i : Fin 12 := 5
/-- The address of the first entry of `σ`. -/
abbrev sa : Fin 12 := 6
/-- The address of the first entry of `τ`. -/
abbrev sb : Fin 12 := 7
/-- The entry of `τ`. -/
abbrev u : Fin 12 := 8
/-- Address scratch. -/
abbrev addr : Fin 12 := 9
/-- The entry of `σ`. -/
abbrev t : Fin 12 := 10
/-- Constant one. -/
abbrev one : Fin 12 := 11

/-- Compare the entries at `i`, clearing the flag on a difference. -/
def body : Code .standard 12 := ram[
  addr ← sa + i; t ← *addr; addr ← sb + i; u ← *addr;
  if t = u then [ t ← u ] else [ flag ← #0 ]; i ← i + one ]

/-- All entries. -/
def loop : Code .standard 12 := .loop (.lt i n) body

/-- Set the flag, then compare all entries. -/
def program : Code .standard 12 := ram[
  one ← #1; flag ← #1; n ← *pa; sa ← pa + one; sb ← pb + one; i ← #0; ⟪loop⟫ ]

/-- The instruction bound for degree `N`. -/
def time (N : ℕ) : ℕ := 10 * N + 8

/-- The loop invariant after `j` entries. -/
private def Inv (pA pB N : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 12) : Prop :=
  y.regs sa = pA + 1 ∧ y.regs sb = pB + 1 ∧ y.regs n = N ∧ y.regs one = 1 ∧ y.mem = m ∧
    y.regs flag = if ∀ k < j, m (pA + 1 + k) = m (pB + 1 + k) then 1 else 0

private theorem body_step {w pA pB N : ℕ} {m : ℕ → ℕ} {f : ℕ} (hA : pA + 1 + N ≤ f)
    (hB : pB + 1 + N ≤ f) (hfit : Fits w f) (y : Data 12) (hy : Inv pA pB N m (y.regs i) y)
    (hlt : y.regs i < N) :
    ∃ z, ExecWithin w body y z 8 ∧ Inv pA pB N m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hys, hyb, hyn, hyo, hym, hfl⟩ := hy
  have h1 : Fits w (pA + 1 + y.regs i) := hfit.of_le (by omega)
  have h2 : Fits w (pB + 1 + y.regs i) := hfit.of_le (by omega)
  have h4 : Fits w (y.regs i + 1) := hfit.of_le (by omega)
  have hiff : (∀ k < y.regs i + 1, m (pA + 1 + k) = m (pB + 1 + k)) ↔
      (∀ k < y.regs i, m (pA + 1 + k) = m (pB + 1 + k)) ∧
        m (pA + 1 + y.regs i) = m (pB + 1 + y.regs i) := Nat.forall_lt_succ_right
  unfold body
  wram_exec [hys, hyb, hyo, hym]
  · refine ⟨?_, by wram_simp⟩
    unfold Inv
    refine ⟨by wram_simp [hys], by wram_simp [hyb], by wram_simp [hyn], by wram_simp [hyo],
      by wram_simp [hym], ?_⟩
    wram_simp [hfl]
    by_cases hall : ∀ k < y.regs i, m (pA + 1 + k) = m (pB + 1 + k)
    · rw [ite_eq_left hall, ite_eq_left (hiff.2 ⟨hall, hc⟩)]
    · rw [ite_eq_right hall, ite_eq_right fun h => hall (hiff.1 h).1]
  · refine ⟨?_, by wram_simp⟩
    unfold Inv
    refine ⟨by wram_simp [hys], by wram_simp [hyb], by wram_simp [hyn], by wram_simp [hyo],
      by wram_simp [hym], ?_⟩
    wram_simp
    rw [ite_eq_right fun h => hc (hiff.1 h).2]

/-- **Equality test.** With `σ` at `pa` and `τ` at `pb` below `f` and `f` fitting a word, the
program sets `flag` to `1` if `σ = τ` and to `0` otherwise, within `10 N + 8` instructions.
Memory and the registers `pa`, `pb` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {N : ℕ} {σ τ : Equiv.Perm (Fin N)} {f : ℕ}
    (hpa : PermAt w x.mem (x.regs pa) σ f) (hpb : PermAt w x.mem (x.regs pb) τ f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs flag = (if σ = τ then 1 else 0) ∧
      y.mem = x.mem ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨hA, hAN, hAσ⟩ := hpa
  obtain ⟨hB, hBN, hBτ⟩ := hpb
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfa1 : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hfb1 : Fits w (x.regs pb + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hAN]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv (x.regs pa) (x.regs pb) N x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    unfold Inv
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl, ?_⟩
    wram_simp
    rw [ite_eq_left fun k hk => absurd hk (Nat.not_lt_zero k)]
  obtain ⟨z, hz, ⟨-, -, -, -, hzm, hzfl⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body)
      (Inv (x.regs pa) (x.regs pb) N x.mem) (fun y hy => hy.2.2.1)
      (body_step hA hB hfit) (by omega) hP
  have hza : z.regs pa = y.regs pa := hz.regs_eq (by decide)
  have hzb : z.regs pb = y.regs pb := hz.regs_eq (by decide)
  rw [hyi] at hz
  subst hy
  refine WP.of_execWithin hz ⟨by omega, ?_, by rw [hzm], by rw [hza]; wram_simp,
    by rw [hzb]; wram_simp⟩
  have hiff : (∀ k < N, x.mem (x.regs pa + 1 + k) = x.mem (x.regs pb + 1 + k)) ↔ σ = τ := by
    constructor
    · intro h
      exact Equiv.ext fun k => Fin.ext (by rw [← hAσ k, ← hBτ k]; exact h k k.2)
    · rintro rfl k hk
      rw [hAσ ⟨k, hk⟩, hBτ ⟨k, hk⟩]
  rw [hzfl]
  by_cases h : σ = τ
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

/-- **Equality test on renamed registers.** `PermEq.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {σ τ : Equiv.Perm (Fin N)} {f : ℕ} (hpa : PermAt w x.mem (x.regs (g pa)) σ f)
    (hpb : PermAt w x.mem (x.regs (g pb)) τ f) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧
      y.regs (g flag) = (if σ = τ then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end PermEq

/-! ### Applying a permutation to a point -/

namespace PermApply

/-- The address of `σ` (preserved). -/
abbrev pa : Fin 4 := 0
/-- The point `k` (preserved). -/
abbrev pt : Fin 4 := 1
/-- The result `σ k`. -/
abbrev res : Fin 4 := 2
/-- Constant one. -/
abbrev one : Fin 4 := 3

/-- Load the entry at `pa + 1 + k`. -/
def program : Code .standard 4 := ram[ one ← #1; res ← pa + one; res ← res + pt; res ← *res ]

/-- The instruction bound. -/
def time : ℕ := 4

/-- **Application.** With `σ` at `pa` below `f`, a point `k` in `pt` and `f` fitting a word, the
program puts `σ k` in `res` within `4` instructions. Memory and the registers `pa`, `pt` are
unchanged. -/
theorem exec {w : ℕ} (x : Data 4) {N : ℕ} {σ : Equiv.Perm (Fin N)} {f : ℕ} (k : Fin N)
    (hpa : PermAt w x.mem (x.regs pa) σ f) (hpt : x.regs pt = k) (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y time ∧ y.regs res = σ k ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs pt = x.regs pt := by
  obtain ⟨hA, -, hAσ⟩ := hpa
  have hk := k.2
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfa1 : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hfa2 : Fits w (x.regs pa + 1 + k) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hpt, hAσ k]
  exact ⟨by wram_simp, rfl, by wram_simp, by wram_simp⟩

/-- **Application on renamed registers.** `PermApply.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 4 → Fin r) (hg : g.Injective) (x : Data r) {N : ℕ}
    {σ : Equiv.Perm (Fin N)} {f : ℕ} (k : Fin N) (hpa : PermAt w x.mem (x.regs (g pa)) σ f)
    (hpt : x.regs (g pt) = k) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧ y.regs (g res) = σ k ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pt) = x.regs (g pt) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) k hpa hpt hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end PermApply

/-! ### Straight-line programs -/

section SLPFacts

open Algorithm

variable {G : Type*} [Group G]

/-- The values of a program extended by one instruction. -/
theorem slpValues_concat (S : List G) (P : SLP) (ins : SLPInstr) :
    SLP.values S (P ++ [ins]) = SLP.values S P ++ [SLP.step S (SLP.values S P) ins] := by
  simp only [SLP.values, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A program has one value per instruction. -/
theorem slpValues_length (S : List G) (P : SLP) : (SLP.values S P).length = P.length := by
  have key : ∀ (Q : SLP) (acc : List G),
      (Q.foldl (fun acc ins => acc ++ [SLP.step S acc ins]) acc).length =
        acc.length + Q.length := by
    intro Q
    induction Q with
    | nil => intro acc; simp
    | cons ins Q ih =>
      intro acc
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega
  simpa [SLP.values] using key P []

/-- The values of the first `k + 1` instructions. -/
theorem slpValues_take_succ (S : List G) (P : SLP) {k : ℕ} (hk : k < P.length) :
    SLP.values S (P.take (k + 1)) =
      SLP.values S (P.take k) ++ [SLP.step S (SLP.values S (P.take k)) P[k]] := by
  rw [List.take_succ_eq_append_getElem hk, slpValues_concat]

/-- The first `k ≤ |P|` instructions have `k` values. -/
theorem slpValues_take_length (S : List G) (P : SLP) {k : ℕ} (hk : k ≤ P.length) :
    (SLP.values S (P.take k)).length = k := by
  rw [slpValues_length, List.length_take]
  omega

end SLPFacts

/-- The words of an instruction: the tag `0` (`gen`), `1` (`mul`) or `2` (`inv`), followed by its
one or two arguments. -/
def slpInstrWords : Algorithm.SLPInstr → List ℕ
  | .gen i => [0, i]
  | .mul j k => [1, j, k]
  | .inv j => [2, j]

/-- The words of a program: those of its instructions, in order. -/
def slpWords (P : Algorithm.SLP) : List ℕ := P.flatMap slpInstrWords

/-- The words of a concatenation. -/
theorem slpWords_append (P Q : Algorithm.SLP) : slpWords (P ++ Q) = slpWords P ++ slpWords Q := by
  simp only [slpWords, List.flatMap_append]

/-- The empty program has no words. -/
theorem slpWords_nil : slpWords [] = [] := rfl

/-- The words of the first `k + 1` instructions. -/
theorem slpWords_take_succ {P : Algorithm.SLP} {k : ℕ} (hk : k < P.length) :
    slpWords (P.take (k + 1)) = slpWords (P.take k) ++ slpInstrWords P[k] := by
  rw [List.take_succ_eq_append_getElem hk, slpWords_append]
  simp only [slpWords, List.flatMap_singleton]

/-- The words of a prefix are a prefix of the words. -/
theorem slpWords_take_le (P : Algorithm.SLP) (k : ℕ) :
    (slpWords (P.take k)).length ≤ (slpWords P).length := by
  conv_rhs => rw [← List.take_append_drop k P]
  rw [slpWords_append, List.length_append]
  omega

/-- A straight-line program at `p`: the cell `p` holds the number of instructions, and the words
of the instructions (`slpWords`) follow from `p + 1` on, all below `f`. -/
def SLPAt (m : ℕ → ℕ) (p : ℕ) (P : Algorithm.SLP) (f : ℕ) : Prop :=
  m p = P.length ∧ WordsAt m (p + 1) (slpWords P) f

/-- **Frame.** A program below `f` stays valid when memory below `f` is unchanged. -/
theorem SLPAt.mono_mem {m m' : ℕ → ℕ} {p f : ℕ} {P : Algorithm.SLP} (h : SLPAt m p P f)
    (hm : ∀ a < f, m' a = m a) : SLPAt m' p P f :=
  ⟨by rw [hm p (by have := h.2.1; omega), h.1], h.2.mono_mem hm⟩

/-- Raising the bound keeps a program valid. -/
theorem SLPAt.mono {m : ℕ → ℕ} {p f f' : ℕ} {P : Algorithm.SLP} (h : SLPAt m p P f)
    (hf : f ≤ f') : SLPAt m p P f' :=
  ⟨h.1, h.2.mono hf⟩

/-- The words of instruction `k` of a program at `p` follow the words of the instructions before
it. -/
theorem SLPAt.word {m : ℕ → ℕ} {p f : ℕ} {P : Algorithm.SLP} (h : SLPAt m p P f) {k : ℕ}
    (hk : k < P.length) {ℓ : ℕ} (hℓ : ℓ < (slpInstrWords P[k]).length) :
    m (p + 1 + (slpWords (P.take k)).length + ℓ) = (slpInstrWords P[k]).getD ℓ 0 := by
  have hsplit : slpWords P =
      slpWords (P.take k) ++ slpInstrWords P[k] ++ slpWords (P.drop (k + 1)) := by
    rw [← slpWords_take_succ hk, ← slpWords_append, List.take_append_drop]
  have hlt : (slpWords (P.take k)).length + ℓ < (slpWords P).length := by
    rw [hsplit, List.length_append, List.length_append]
    omega
  have e := h.2.2 _ hlt
  rw [show p + 1 + (slpWords (P.take k)).length + ℓ =
      p + 1 + ((slpWords (P.take k)).length + ℓ) by omega, e, hsplit, List.append_assoc,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hℓ]

/-- The words of instruction `k` end within the words of the program. -/
theorem slpWords_take_add_le (P : Algorithm.SLP) {k : ℕ} (hk : k < P.length) :
    (slpWords (P.take k)).length + (slpInstrWords P[k]).length ≤ (slpWords P).length := by
  have := slpWords_take_le P (k + 1)
  rw [slpWords_take_succ hk, List.length_append] at this
  exact this

private theorem ne_of_le_val {n c : ℕ} {r s : Fin n} (hr : c ≤ r.val) (hs : s.val < c) : r ≠ s :=
  fun h => by rw [h] at hr; omega

/-! ### Evaluating straight-line programs on permutations -/

namespace SLPEvalPerm

open Algorithm

/-- Bank register: first operand of `PermMul` and `PermInv`. -/
abbrev bPa : Fin 34 := 0
/-- Bank register: second operand of `PermMul`. -/
abbrev bPb : Fin 34 := 1
/-- Bank register: frontier of the routines. -/
abbrev bFrontier : Fin 34 := 2
/-- Bank register: result of the routines. -/
abbrev bRes : Fin 34 := 3
/-- Bank register: degree for `PermOne`. -/
abbrev bN : Fin 34 := 4
/-- The address of the generators (`PermListAt`; preserved). -/
abbrev pg : Fin 34 := 12
/-- The address of the program (`SLPAt`; preserved). -/
abbrev pp : Fin 34 := 13
/-- The degree `N` (preserved). -/
abbrev nn : Fin 34 := 14
/-- The frontier. -/
abbrev frontier : Fin 34 := 15
/-- The result: the address of the value of the program. -/
abbrev res : Fin 34 := 16
/-- The address of the values array (`PermListAt` of all values). -/
abbrev resv : Fin 34 := 17
/-- The number of generators. -/
abbrev ns : Fin 34 := 18
/-- The number of instructions. -/
abbrev len : Fin 34 := 19
/-- The address of the words of the current instruction. -/
abbrev q : Fin 34 := 20
/-- The index of the current instruction (loop index). -/
abbrev kk : Fin 34 := 21
/-- The address of the identity. -/
abbrev idp : Fin 34 := 22
/-- The address of the first pointer of the values array. -/
abbrev vals1 : Fin 34 := 23
/-- The address of the first pointer of the generators. -/
abbrev pg1 : Fin 34 := 24
/-- The tag of the current instruction. -/
abbrev tag : Fin 34 := 25
/-- First argument, then operand pointer. -/
abbrev a : Fin 34 := 26
/-- Second argument, then operand pointer. -/
abbrev b : Fin 34 := 27
/-- The address of the value of the current instruction. -/
abbrev v : Fin 34 := 28
/-- Constant zero. -/
abbrev zero : Fin 34 := 29
/-- Constant one. -/
abbrev one : Fin 34 := 30
/-- Constant two. -/
abbrev two : Fin 34 := 31
/-- Constant three. -/
abbrev three : Fin 34 := 32
/-- The address of the last value computed (the identity before the first instruction). -/
abbrev last : Fin 34 := 33

/-- The address of the value `j` held in `r`: the pointer at `vals1 + j` for `j < kk`, and the
identity otherwise (out-of-range references, as in `SLP.step`). -/
def fetch (r : Fin 34) : Code .standard 34 := ram[
  if r < kk then [ r ← vals1 + r; r ← *r ] else [ r ← idp ] ]

/-- `gen i`: the address of the generator `i` for `i < ns`, and the identity otherwise. -/
def genCase : Code .standard 34 := ram[
  a ← q + one; a ← *a; if a < ns then [ a ← pg1 + a; v ← *a ] else [ v ← idp ]; q ← q + two ]

/-- `mul j k`: the product of the values `j` and `k`, written by `PermMul` at the frontier. -/
def mulCase : Code .standard 34 := ram[
  a ← q + one; a ← *a; b ← q + two; b ← *b; ⟪fetch a⟫; bPa ← a; ⟪fetch b⟫; bPb ← b;
  bFrontier ← frontier; ⟪PermMul.program.rename (natBank (by norm_num))⟫;
  v ← bRes; frontier ← bFrontier; q ← q + three ]

/-- `inv j`: the inverse of the value `j`, written by `PermInv` at the frontier. -/
def invCase : Code .standard 34 := ram[
  a ← q + one; a ← *a; ⟪fetch a⟫; bPa ← a; bFrontier ← frontier;
  ⟪PermInv.program.rename (natBank (by norm_num))⟫;
  v ← bRes; frontier ← bFrontier; q ← q + two ]

/-- Run the case of the tag of the current instruction. -/
def dispatch : Code .standard 34 := ram[
  tag ← *q;
  if tag = zero then [ ⟪genCase⟫ ] else [ if tag = one then [ ⟪mulCase⟫ ] else [ ⟪invCase⟫ ] ] ]

/-- One instruction: its value, whose address is stored in the values array and in `last`. -/
def body : Code .standard 34 := ram[ ⟪dispatch⟫; a ← vals1 + kk; *a ← v; last ← v; kk ← kk + one ]

/-- All instructions. -/
def loop : Code .standard 34 := .loop (.lt kk len) body

/-- Write the identity at the frontier (`PermOne`) and the length cell of the values array after
it, run the instructions, and return the last value. -/
def program : Code .standard 34 := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; bN ← nn; bFrontier ← frontier;
  ⟪PermOne.program.rename (natBank (by norm_num))⟫;
  idp ← bRes; frontier ← bFrontier; ns ← *pg; pg1 ← pg + one; len ← *pp; q ← pp + one;
  resv ← frontier; *resv ← len; vals1 ← resv + one; frontier ← vals1 + len; kk ← #0;
  last ← idp; ⟪loop⟫; res ← last ]

/-- The instruction bound of one case dispatch, for degree `N`. -/
def dispatchTime (N : ℕ) : ℕ := 9 * N + 31

/-- The instruction bound of one instruction, for degree `N`. -/
def bodyTime (N : ℕ) : ℕ := dispatchTime N + 4

/-- The instruction bound of the evaluation of `L` instructions, for degree `N`. -/
def time (N L : ℕ) : ℕ := L * (bodyTime N + 2) + 5 * N + 30

/-- The cells allocated at the frontier: the identity, the values array and one permutation per
instruction, `(L + 1) (N + 2)` in all. -/
def alloc (N L : ℕ) : ℕ := N + 2 + L + L * (N + 1)

/-- **Operand.** With `j` in `r` and the `kk` values `acc` computed so far, `fetch r` replaces `j`
by the address of `acc.getD j 1` (the identity for `j ≥ kk`) within `3` instructions. -/
theorem fetch_exec {w : ℕ} (r : Fin 34) (_h₁ : kk ≠ r) (_h₂ : vals1 ≠ r) (_h₃ : idp ≠ r)
    (y : Data 34) {N : ℕ} {acc : List (Equiv.Perm (Fin N))} {F V I j : ℕ} (A : ℕ → Prop)
    (hkk : y.regs kk = acc.length) (hV : y.regs vals1 = V + 1) (hI : y.regs idp = I)
    (hj : y.regs r = j)
    (hacc : ∀ i (hi : i < acc.length),
      PermAt w y.mem (y.mem (V + 1 + i)) acc[i] F ∧ A (y.mem (V + 1 + i)))
    (hid : PermAt w y.mem I (1 : Equiv.Perm (Fin N)) F ∧ A I) (hfit : Fits w (V + 1 + acc.length)) :
    ∃ p, (PermAt w y.mem p (acc.getD j 1) F ∧ A p) ∧
      ExecWithin w (fetch r) y (y.set r p) 3 := by
  by_cases hjl : j < acc.length
  · refine ⟨y.mem (V + 1 + j), by rw [List.getD_eq_getElem _ _ hjl]; exact hacc j hjl, ?_⟩
    have hf : Fits w (V + 1 + j) := hfit.of_le (by omega)
    unfold fetch
    wram_exec [hkk, hV, hj]
    exact Data.set_set _ _ _ _
  · refine ⟨I, by rw [List.getD_eq_default _ _ (by omega)]; exact hid, ?_⟩
    unfold fetch
    wram_exec [hkk, hj, hI]

/-- **`gen i`.** `genCase` puts the address of `S.getD i 1` (a generator or the identity, shared,
not copied) in `v` and advances `q` by `2`, within `6` instructions; memory is unchanged. -/
theorem genCase_exec {w : ℕ} (y : Data 34) {N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {F I Q G i : ℕ} (A : ℕ → Prop) (hq : y.regs q = Q) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hns : y.regs ns = S.length) (hpg1 : y.regs pg1 = G + 1)
    (hI : y.regs idp = I) (harg : y.mem (Q + 1) = i)
    (hS : ∀ k (hk : k < S.length),
      PermAt w y.mem (y.mem (G + 1 + k)) S[k] F ∧ A (y.mem (G + 1 + k)))
    (hid : PermAt w y.mem I (1 : Equiv.Perm (Fin N)) F ∧ A I) (hfQ : Fits w (Q + 2))
    (hfG : Fits w (G + 1 + S.length)) :
    ∃ z, ExecWithin w genCase y z 6 ∧ z.mem = y.mem ∧ z.regs q = Q + 2 ∧
      (PermAt w y.mem (z.regs v) (S.getD i 1) F ∧ A (z.regs v)) ∧
      ∀ r : Fin 34, r ≠ a → r ≠ v → r ≠ q → z.regs r = y.regs r := by
  have hf1 : Fits w (Q + 1) := hfQ.of_le (by omega)
  have hfi : i < S.length → Fits w (G + 1 + i) := fun h => hfG.of_le (by omega)
  unfold genCase
  wram_exec [hq, hone, harg, hns, hpg1, hI, htwo]
  · refine ⟨rfl, by wram_simp, ⟨?_, ?_⟩, fun r h₁ h₂ h₃ => by wram_simp⟩
    · wram_simp
      rw [List.getD_eq_getElem _ _ hc]
      exact (hS i hc).1
    · wram_simp
      exact (hS i hc).2
  · refine ⟨rfl, by wram_simp, ⟨?_, ?_⟩, fun r h₁ h₂ h₃ => by wram_simp⟩
    · wram_simp
      rw [List.getD_eq_default _ _ (by omega)]
      exact hid.1
    · wram_simp
      exact hid.2

/-- **`mul j k`.** `mulCase` writes the product of the values `j` and `k` (`PermMul`) at the
frontier `F`, puts `F` in `v`, advances the frontier by `N + 1` and `q` by `3`. -/
theorem mulCase_exec {w : ℕ} (y : Data 34) {N : ℕ} {acc : List (Equiv.Perm (Fin N))}
    {F V I Q j l : ℕ} (A : ℕ → Prop) (hq : y.regs q = Q) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hthree : y.regs three = 3) (hkk : y.regs kk = acc.length)
    (hV : y.regs vals1 = V + 1) (hI : y.regs idp = I) (hF : y.regs frontier = F)
    (harg₁ : y.mem (Q + 1) = j) (harg₂ : y.mem (Q + 2) = l)
    (hacc : ∀ i (hi : i < acc.length),
      PermAt w y.mem (y.mem (V + 1 + i)) acc[i] F ∧ A (y.mem (V + 1 + i)))
    (hid : PermAt w y.mem I (1 : Equiv.Perm (Fin N)) F ∧ A I) (hfQ : Fits w (Q + 3))
    (hfV : Fits w (V + 1 + acc.length)) (hfF : Fits w (F + (N + 1))) :
    ∃ z, ExecWithin w mulCase y z (PermMul.time N + 16) ∧ z.regs q = Q + 3 ∧ z.regs v = F ∧
      F + 1 + N ≤ z.regs frontier ∧ z.regs frontier ≤ F + (N + 1) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      PermAt w z.mem F (acc.getD j 1 * acc.getD l 1) (z.regs frontier) ∧
      ∀ r : Fin 34, 12 ≤ r.val → r ≠ a → r ≠ b → r ≠ v → r ≠ q → r ≠ frontier →
        z.regs r = y.regs r := by
  have hf1 : Fits w (Q + 1) := hfQ.of_le (by omega)
  have hf2 : Fits w (Q + 2) := hfQ.of_le (by omega)
  unfold mulCase
  wram_exec [hq, hone, htwo, harg₁, harg₂]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs kk = acc.length := by subst hy₁; wram_simp [hkk]
  have e₂ : y₁.regs vals1 = V + 1 := by subst hy₁; wram_simp [hV]
  have e₃ : y₁.regs idp = I := by subst hy₁; wram_simp [hI]
  have e₄ : y₁.regs a = j := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨p₁, hp₁, hrun₁⟩ := fetch_exec a (by decide) (by decide) (by decide) y₁ A e₁ e₂ e₃ e₄
    (by rw [em₁]; exact hacc) (by rw [em₁]; exact hid) hfV
  rw [em₁] at hp₁
  subst hy₁
  refine WP.of_execWithin hrun₁ ?_
  wram_exec
  refine WP.name fun y₂ hy₂ => ?_
  have e₅ : y₂.regs kk = acc.length := by subst hy₂; wram_simp [hkk]
  have e₆ : y₂.regs vals1 = V + 1 := by subst hy₂; wram_simp [hV]
  have e₇ : y₂.regs idp = I := by subst hy₂; wram_simp [hI]
  have e₈ : y₂.regs b = l := by subst hy₂; wram_simp
  have em₂ : y₂.mem = y.mem := by subst hy₂; rfl
  obtain ⟨p₂, hp₂, hrun₂⟩ := fetch_exec b (by decide) (by decide) (by decide) y₂ A e₅ e₆ e₇ e₈
    (by rw [em₂]; exact hacc) (by rw [em₂]; exact hid) hfV
  rw [em₂] at hp₂
  subst hy₂
  refine WP.of_execWithin hrun₂ ?_
  wram_exec [hF]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y.mem := by subst hx₃; rfl
  have e₉ : x₃.regs bPa = p₁ := by subst hx₃; wram_simp
  have e₁₀ : x₃.regs bPb = p₂ := by subst hx₃; wram_simp
  have e₁₁ : x₃.regs bFrontier = F := by subst hx₃; wram_simp [hF]
  have g₃ : ∀ r : Fin 34, 12 ≤ r.val → r ≠ a → r ≠ b → x₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := ne_of_le_val hr (by decide)
    have n₂ : r ≠ bPb := ne_of_le_val hr (by decide)
    have n₃ : r ≠ bFrontier := ne_of_le_val hr (by decide)
    subst hx₃
    wram_simp
  wram_call (PermMul.exec (x₃.comap (natBank (k := 12) (n := 34) (by norm_num))) (f := F)
      (σ := acc.getD j 1) (τ := acc.getD l 1) e₁₁
      (by show PermAt w x₃.mem (x₃.regs bPa) _ F; rw [e₉, em₃]; exact hp₁.1)
      (by show PermAt w x₃.mem (x₃.regs bPb) _ F; rw [e₁₀, em₃]; exact hp₂.1) hfF)
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hP₃, hhi₃, hmem₃, -, -⟩, hout₃⟩
  have hres₃' : y₃.regs bRes = F := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₃' : PermAt w y₃.mem F (acc.getD j 1 * acc.getD l 1) F₃ := by
    rw [← hF₃]
    exact hP₃
  have hhi₃' : F₃ ≤ F + (N + 1) := by
    rw [← hF₃]
    exact hhi₃
  have k₃ : ∀ r : Fin 34, 12 ≤ r.val → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r (natBank_ne _ hr)
  have y₃q : y₃.regs q = Q := by
    rw [k₃ q (by decide), g₃ q (by decide) (by decide) (by decide), hq]
  have y₃three : y₃.regs three = 3 := by
    rw [k₃ three (by decide), g₃ three (by decide) (by decide) (by decide), hthree]
  wram_exec [hres₃', hF₃, y₃q, y₃three]
  refine ⟨by wram_simp, by wram_simp, ?_, ?_, fun c hc => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
    exact hP₃'.1
  · wram_simp
    exact hhi₃'
  · show y₃.mem c = y.mem c
    rw [hmem₃ c hc, em₃]
  · wram_simp
    exact hP₃'
  · wram_simp
    rw [k₃ r hr, g₃ r hr h₁ h₂]

/-- **`inv j`.** `invCase` writes the inverse of the value `j` (`PermInv`) at the frontier `F`,
puts `F` in `v`, advances the frontier by `N + 1` and `q` by `2`. -/
theorem invCase_exec {w : ℕ} (y : Data 34) {N : ℕ} {acc : List (Equiv.Perm (Fin N))}
    {F V I Q j : ℕ} (A : ℕ → Prop) (hq : y.regs q = Q) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hkk : y.regs kk = acc.length)
    (hV : y.regs vals1 = V + 1) (hI : y.regs idp = I) (hF : y.regs frontier = F)
    (harg : y.mem (Q + 1) = j)
    (hacc : ∀ i (hi : i < acc.length),
      PermAt w y.mem (y.mem (V + 1 + i)) acc[i] F ∧ A (y.mem (V + 1 + i)))
    (hid : PermAt w y.mem I (1 : Equiv.Perm (Fin N)) F ∧ A I) (hfQ : Fits w (Q + 2))
    (hfV : Fits w (V + 1 + acc.length)) (hfF : Fits w (F + (N + 1))) :
    ∃ z, ExecWithin w invCase y z (PermInv.time N + 10) ∧ z.regs q = Q + 2 ∧ z.regs v = F ∧
      F + 1 + N ≤ z.regs frontier ∧ z.regs frontier ≤ F + (N + 1) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      PermAt w z.mem F (acc.getD j 1)⁻¹ (z.regs frontier) ∧
      ∀ r : Fin 34, 12 ≤ r.val → r ≠ a → r ≠ b → r ≠ v → r ≠ q → r ≠ frontier →
        z.regs r = y.regs r := by
  have hf1 : Fits w (Q + 1) := hfQ.of_le (by omega)
  unfold invCase
  wram_exec [hq, hone, harg]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs kk = acc.length := by subst hy₁; wram_simp [hkk]
  have e₂ : y₁.regs vals1 = V + 1 := by subst hy₁; wram_simp [hV]
  have e₃ : y₁.regs idp = I := by subst hy₁; wram_simp [hI]
  have e₄ : y₁.regs a = j := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨p₁, hp₁, hrun₁⟩ := fetch_exec a (by decide) (by decide) (by decide) y₁ A e₁ e₂ e₃ e₄
    (by rw [em₁]; exact hacc) (by rw [em₁]; exact hid) hfV
  rw [em₁] at hp₁
  subst hy₁
  refine WP.of_execWithin hrun₁ ?_
  wram_exec [hF]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y.mem := by subst hx₃; rfl
  have e₉ : x₃.regs bPa = p₁ := by subst hx₃; wram_simp
  have e₁₁ : x₃.regs bFrontier = F := by subst hx₃; wram_simp [hF]
  have g₃ : ∀ r : Fin 34, 12 ≤ r.val → r ≠ a → x₃.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ bPa := ne_of_le_val hr (by decide)
    have n₃ : r ≠ bFrontier := ne_of_le_val hr (by decide)
    subst hx₃
    wram_simp
  wram_call (PermInv.exec (x₃.comap (natBank (k := 12) (n := 34) (by norm_num))) (f := F)
      (σ := acc.getD j 1) e₁₁
      (by show PermAt w x₃.mem (x₃.regs bPa) _ F; rw [e₉, em₃]; exact hp₁.1) hfF)
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hP₃, hhi₃, hmem₃, -⟩, hout₃⟩
  have hres₃' : y₃.regs bRes = F := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₃' : PermAt w y₃.mem F (acc.getD j 1)⁻¹ F₃ := by
    rw [← hF₃]
    exact hP₃
  have hhi₃' : F₃ ≤ F + (N + 1) := by
    rw [← hF₃]
    exact hhi₃
  have k₃ : ∀ r : Fin 34, 12 ≤ r.val → y₃.regs r = x₃.regs r :=
    fun r hr => hout₃ r (natBank_ne _ hr)
  have y₃q : y₃.regs q = Q := by
    rw [k₃ q (by decide), g₃ q (by decide) (by decide), hq]
  have y₃two : y₃.regs two = 2 := by
    rw [k₃ two (by decide), g₃ two (by decide) (by decide), htwo]
  wram_exec [hres₃', hF₃, y₃q, y₃two]
  refine ⟨by wram_simp, by wram_simp, ?_, ?_, fun c hc => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
    exact hP₃'.1
  · wram_simp
    exact hhi₃'
  · show y₃.mem c = y.mem c
    rw [hmem₃ c hc, em₃]
  · wram_simp
    exact hP₃'
  · wram_simp
    rw [k₃ r hr, g₃ r hr h₁]

/-- **One instruction.** With the words of an instruction `ins` at `q`, `dispatch` puts in `v`
the address of `SLP.step S acc ins` below the new frontier, advances `q` past the words of
`ins`, and allocates at most `N + 1` cells, within `dispatchTime N` instructions. -/
theorem dispatch_exec {w : ℕ} (y : Data 34) {N : ℕ} {S acc : List (Equiv.Perm (Fin N))}
    {F V I Q G : ℕ} (ins : SLPInstr) (A : ℕ → Prop) (hAF : ∀ p, F ≤ p → A p)
    (hq : y.regs q = Q) (hzero : y.regs zero = 0) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hthree : y.regs three = 3) (hns : y.regs ns = S.length)
    (hpg1 : y.regs pg1 = G + 1) (hkk : y.regs kk = acc.length) (hV : y.regs vals1 = V + 1)
    (hI : y.regs idp = I) (hF : y.regs frontier = F)
    (hwords : ∀ ℓ < (slpInstrWords ins).length, y.mem (Q + ℓ) = (slpInstrWords ins).getD ℓ 0)
    (hS : ∀ k (hk : k < S.length),
      PermAt w y.mem (y.mem (G + 1 + k)) S[k] F ∧ A (y.mem (G + 1 + k)))
    (hacc : ∀ i (hi : i < acc.length),
      PermAt w y.mem (y.mem (V + 1 + i)) acc[i] F ∧ A (y.mem (V + 1 + i)))
    (hid : PermAt w y.mem I (1 : Equiv.Perm (Fin N)) F ∧ A I)
    (hfQ : Fits w (Q + (slpInstrWords ins).length)) (hfG : Fits w (G + 1 + S.length))
    (hfV : Fits w (V + 1 + acc.length)) (hfF : Fits w (F + (N + 1))) :
    ∃ z, ExecWithin w dispatch y z (dispatchTime N) ∧
      z.regs q = Q + (slpInstrWords ins).length ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + (N + 1) ∧ (∀ c < F, z.mem c = y.mem c) ∧
      (PermAt w z.mem (z.regs v) (SLP.step S acc ins) (z.regs frontier) ∧ A (z.regs v)) ∧
      ∀ r : Fin 34, 12 ≤ r.val → r ≠ tag → r ≠ a → r ≠ b → r ≠ v → r ≠ q → r ≠ frontier →
        z.regs r = y.regs r := by
  cases ins with
  | gen i =>
    have htag : y.mem Q = 0 := by simpa [slpInstrWords] using hwords 0 (by simp [slpInstrWords])
    have harg : y.mem (Q + 1) = i := by
      simpa [slpInstrWords] using hwords 1 (by simp [slpInstrWords])
    have hfQ' : Fits w (Q + 2) := hfQ
    unfold dispatch
    wram_exec [hq, htag, hzero]
    refine WP.name fun y₁ hy₁ => ?_
    obtain ⟨z, hz, hzm, hzq, hzv, hzr⟩ := genCase_exec (F := F) (I := I) (Q := Q) (G := G) (i := i)
      y₁ A
      (by subst hy₁; wram_simp [hq]) (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [htwo]) (by subst hy₁; wram_simp [hns])
      (by subst hy₁; wram_simp [hpg1]) (by subst hy₁; wram_simp [hI])
      (by subst hy₁; exact harg) (by subst hy₁; exact hS) (by subst hy₁; exact hid) hfQ' hfG
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have hzF : z.regs frontier = F := by
      rw [hzr frontier (by decide) (by decide) (by decide)]
      subst hy₁
      wram_simp [hF]
    refine WP.of_execWithin hz ⟨by unfold dispatchTime; omega, ?_, ?_, ?_, fun c _ => ?_, ?_,
      fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    · rw [hzq]
      rfl
    · omega
    · omega
    · rw [hzm, em₁]
    · rw [hzm, em₁, hzF]
      rw [em₁] at hzv
      exact hzv
    · rw [hzr r h₂ h₄ h₅]
      subst hy₁
      wram_simp
  | mul j l =>
    have htag : y.mem Q = 1 := by simpa [slpInstrWords] using hwords 0 (by simp [slpInstrWords])
    have harg₁ : y.mem (Q + 1) = j := by
      simpa [slpInstrWords] using hwords 1 (by simp [slpInstrWords])
    have harg₂ : y.mem (Q + 2) = l := by
      simpa [slpInstrWords] using hwords 2 (by simp [slpInstrWords])
    have hfQ' : Fits w (Q + 3) := hfQ
    unfold dispatch
    wram_exec [hq, htag, hzero, hone]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    obtain ⟨z, hz, hzq, hzv, hzF₁, hzF₂, hzm, hzP, hzr⟩ := mulCase_exec (acc := acc) (F := F)
      (V := V) (I := I) (Q := Q) (j := j) (l := l) y₁ A
      (by subst hy₁; wram_simp [hq]) (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [htwo]) (by subst hy₁; wram_simp [hthree])
      (by subst hy₁; wram_simp [hkk]) (by subst hy₁; wram_simp [hV])
      (by subst hy₁; wram_simp [hI]) (by subst hy₁; wram_simp [hF])
      (by rw [em₁]; exact harg₁) (by rw [em₁]; exact harg₂) (by rw [em₁]; exact hacc)
      (by rw [em₁]; exact hid) hfQ' hfV hfF
    refine WP.of_execWithin hz ⟨by unfold dispatchTime PermMul.time; omega, ?_, by omega,
      hzF₂, fun c hc => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    · rw [hzq]
      rfl
    · rw [hzm c hc, em₁]
    · rw [hzv]
      exact ⟨hzP, hAF F le_rfl⟩
    · rw [hzr r hr h₂ h₃ h₄ h₅ h₆]
      subst hy₁
      wram_simp
  | inv j =>
    have htag : y.mem Q = 2 := by simpa [slpInstrWords] using hwords 0 (by simp [slpInstrWords])
    have harg : y.mem (Q + 1) = j := by
      simpa [slpInstrWords] using hwords 1 (by simp [slpInstrWords])
    have hfQ' : Fits w (Q + 2) := hfQ
    unfold dispatch
    wram_exec [hq, htag, hzero, hone]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    obtain ⟨z, hz, hzq, hzv, hzF₁, hzF₂, hzm, hzP, hzr⟩ := invCase_exec (acc := acc) (F := F)
      (V := V) (I := I) (Q := Q) (j := j) y₁ A
      (by subst hy₁; wram_simp [hq]) (by subst hy₁; wram_simp [hone])
      (by subst hy₁; wram_simp [htwo]) (by subst hy₁; wram_simp [hkk])
      (by subst hy₁; wram_simp [hV]) (by subst hy₁; wram_simp [hI])
      (by subst hy₁; wram_simp [hF]) (by rw [em₁]; exact harg) (by rw [em₁]; exact hacc)
      (by rw [em₁]; exact hid) hfQ' hfV hfF
    refine WP.of_execWithin hz ⟨by unfold dispatchTime PermInv.time; omega, ?_, by omega,
      hzF₂, fun c hc => ?_, ?_, fun r hr h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    · rw [hzq]
      rfl
    · rw [hzm c hc, em₁]
    · rw [hzv]
      exact ⟨hzP, hAF F le_rfl⟩
    · rw [hzr r hr h₂ h₃ h₄ h₅ h₆]
      subst hy₁
      wram_simp

/-- The block of a permutation of degree `N` at `p` avoids the values array `[V, V + 1 + L)`. -/
def Avoids (N V L p : ℕ) : Prop := p + 1 + N ≤ V ∨ V + 1 + L ≤ p

/-- A store into the values array leaves a permutation whose block avoids it valid. -/
theorem permAt_update_of_avoids {w : ℕ} {m : ℕ → ℕ} {N V L p F k val : ℕ}
    {σ : Equiv.Perm (Fin N)} (h : PermAt w m p σ F) (hA : Avoids N V L p) (hk : k < L) :
    PermAt w (Function.update m (V + 1 + k) val) p σ F :=
  h.frame fun c hc₁ hc₂ => Function.update_of_ne (by unfold Avoids at hA; omega) _ _

/-- The invariant of the main loop after `k` instructions, for the initial data `x` and the
initial frontier `f`: the identity at `f`, the length cell of the values array at `f + N + 1`, the
addresses of the values of the first `k` instructions after it and the address of the last value
in `last`, each a permutation whose block avoids the values array; the registers; the frontier;
and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 34) {N : ℕ} (S : List (Equiv.Perm (Fin N))) (P : SLP) (f k : ℕ)
    (y : Data 34) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pp = x.regs pp ∧ y.regs nn = N ∧ y.regs ns = S.length ∧
    y.regs len = P.length ∧ y.regs idp = f ∧ y.regs resv = f + N + 1 ∧
    y.regs vals1 = f + N + 1 + 1 ∧ y.regs pg1 = x.regs pg + 1 ∧ y.regs zero = 0 ∧
    y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs three = 3 ∧
    y.regs q = x.regs pp + 1 + (slpWords (P.take k)).length ∧
    f + N + 1 + 1 + P.length ≤ y.regs frontier ∧
    y.regs frontier ≤ f + N + 1 + 1 + P.length + k * (N + 1) ∧
    (∀ c < f, y.mem c = x.mem c) ∧
    PermAt w y.mem f (1 : Equiv.Perm (Fin N)) (y.regs frontier) ∧
    y.mem (f + N + 1) = P.length ∧
    (∀ i (hi : i < (SLP.values S (P.take k)).length),
      PermAt w y.mem (y.mem (f + N + 1 + 1 + i)) (SLP.values S (P.take k))[i]
          (y.regs frontier) ∧
        Avoids N (f + N + 1) P.length (y.mem (f + N + 1 + 1 + i))) ∧
    PermAt w y.mem (y.regs last) ((SLP.values S (P.take k)).getLastD 1) (y.regs frontier) ∧
    Avoids N (f + N + 1) P.length (y.regs last)

/-- The invariant after `k + 1` instructions, from the invariant after `k` instructions and the
effect of one instruction: a value `pv` of the instruction below the new frontier `F₁`, stored at
`f + N + 2 + k` and in `last`. -/
theorem inv_succ {w : ℕ} {x : Data 34} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {P : SLP}
    {f k F F₁ pv : ℕ} {y z₁ z : Data 34} (hlt : k < P.length) (hy : Inv w x S P f k y)
    (hF : y.regs frontier = F) (fr₁ : F ≤ F₁) (fr₂ : F₁ ≤ F + (N + 1))
    (mem₁ : ∀ c < F, z₁.mem c = y.mem c)
    (hv₁ : PermAt w z₁.mem pv (SLP.step S (SLP.values S (P.take k)) P[k]) F₁)
    (hvA₁ : Avoids N (f + N + 1) P.length pv)
    (zmem : z.mem = Function.update z₁.mem (f + N + 1 + 1 + k) pv)
    (zlast : z.regs last = pv) (zfr : z.regs frontier = F₁)
    (zq : z.regs q = x.regs pp + 1 + (slpWords (P.take k)).length + (slpInstrWords P[k]).length)
    (zkeep : ∀ r : Fin 34, 12 ≤ r.val → r ≠ tag → r ≠ a → r ≠ b → r ≠ v → r ≠ q →
      r ≠ frontier → r ≠ last → r ≠ kk → z.regs r = y.regs r) :
    Inv w x S P f (k + 1) z := by
  obtain ⟨g_pg, g_pp, g_nn, g_ns, g_len, g_idp, g_resv, g_vals1, g_pg1, g_zero, g_one, g_two,
    g_three, g_q, hF₁, hF₂, hmem, hid, hcell, hvals, hlast, hlastA⟩ := hy
  rw [hF] at hF₁ hF₂ hid hvals hlast
  have hacclen : (SLP.values S (P.take k)).length = k :=
    slpValues_take_length S P (Nat.le_of_lt hlt)
  have hsN : (k + 1) * (N + 1) = k * (N + 1) + (N + 1) := Nat.succ_mul _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [zkeep pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_pg]
  · rw [zkeep pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_pp]
  · rw [zkeep nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_nn]
  · rw [zkeep ns (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_ns]
  · rw [zkeep len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_len]
  · rw [zkeep idp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_idp]
  · rw [zkeep resv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_resv]
  · rw [zkeep vals1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_vals1]
  · rw [zkeep pg1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_pg1]
  · rw [zkeep zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_zero]
  · rw [zkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_one]
  · rw [zkeep two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_two]
  · rw [zkeep three (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), g_three]
  · rw [zq, slpWords_take_succ hlt, List.length_append]
    omega
  · rw [zfr]
    omega
  · rw [zfr]
    omega
  · rw [zmem, Function.update_of_ne (by omega), mem₁ c (by omega), hmem c hc]
  · rw [zmem, zfr]
    exact permAt_update_of_avoids ((hid.mono_mem mem₁).mono fr₁) (Or.inl (by omega)) hlt
  · rw [zmem, Function.update_of_ne (by omega), mem₁ _ (by omega), hcell]
  · rw [slpValues_take_succ S P hlt]
    intro i hi
    rw [List.length_append, List.length_singleton, hacclen] at hi
    rw [zmem, zfr]
    by_cases hik : i < k
    · have hi' : i < (SLP.values S (P.take k)).length := by rw [hacclen]; exact hik
      obtain ⟨hPi, hAi⟩ := hvals i hi'
      rw [List.getElem_append_left hi', Function.update_of_ne (by omega), mem₁ _ (by omega)]
      exact ⟨permAt_update_of_avoids ((hPi.mono_mem mem₁).mono fr₁) hAi hlt, hAi⟩
    · have hik' : i = k := by omega
      subst hik'
      rw [List.getElem_concat_length (by rw [hacclen]), Function.update_self]
      exact ⟨permAt_update_of_avoids hv₁ hvA₁ hlt, hvA₁⟩
  · rw [zmem, zlast, zfr, slpValues_take_succ S P hlt, List.getLastD_concat]
    exact permAt_update_of_avoids hv₁ hvA₁ hlt
  · rw [zlast]
    exact hvA₁

/-- **One instruction.** From the invariant after `k < |P|` instructions, `body` reaches the
invariant after `k + 1` instructions within `bodyTime N` instructions. -/
theorem body_step {w : ℕ} (x : Data 34) {N : ℕ} {S : List (Equiv.Perm (Fin N))} {P : SLP}
    {f : ℕ} (hS : PermListAt w x.mem (x.regs pg) S f) (hP : SLPAt x.mem (x.regs pp) P f)
    (hfit : Fits w (f + alloc N P.length)) (y : Data 34) (hy : Inv w x S P f (y.regs kk) y)
    (hlt : y.regs kk < P.length) :
    ∃ z, ExecWithin w body y z (bodyTime N) ∧ Inv w x S P f (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  have hy₀ := hy
  obtain ⟨-, -, -, g_ns, -, g_idp, -, g_vals1, g_pg1, g_zero, g_one, g_two,
    g_three, g_q, hF₁, hF₂, hmem, hid, -, hvals, -, -⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₁ hF₂ hid hvals
  have hacclen : (SLP.values S (P.take k)).length = k :=
    slpValues_take_length S P (Nat.le_of_lt hlt)
  have hal : alloc N P.length = N + 2 + P.length + P.length * (N + 1) := rfl
  have hkN : (k + 1) * (N + 1) ≤ P.length * (N + 1) := Nat.mul_le_mul_right _ hlt
  have hsN : (k + 1) * (N + 1) = k * (N + 1) + (N + 1) := Nat.succ_mul _ _
  obtain ⟨hSf, -, hSp⟩ := hS
  have hPf := hP.2.1
  have hwl := slpWords_take_add_le P hlt
  -- the generators and the words of instruction `k` in `y.mem`
  have hSy : ∀ i (hi : i < S.length),
      PermAt w y.mem (y.mem (x.regs pg + 1 + i)) S[i] F ∧
        Avoids N (f + N + 1) P.length (y.mem (x.regs pg + 1 + i)) := by
    intro i hi
    have hpi := hSp i hi
    rw [hmem _ (by omega)]
    exact ⟨(hpi.mono_mem hmem).mono (by have := hpi.1; omega), Or.inl (by have := hpi.1; omega)⟩
  have hwords : ∀ ℓ < (slpInstrWords P[k]).length,
      y.mem (x.regs pp + 1 + (slpWords (P.take k)).length + ℓ) =
        (slpInstrWords P[k]).getD ℓ 0 := by
    intro ℓ hℓ
    rw [hmem _ (by omega)]
    exact hP.word hlt hℓ
  have hAF : ∀ p, F ≤ p → Avoids N (f + N + 1) P.length p := fun p hp => Or.inr (by omega)
  obtain ⟨z₁, hz₁, q₁, fr₁, fr₂, mem₁, ⟨hv₁, hvA₁⟩, keep₁⟩ :=
    dispatch_exec (S := S) (acc := SLP.values S (P.take k)) y P[k]
      (Avoids N (f + N + 1) P.length) hAF g_q g_zero g_one g_two g_three g_ns g_pg1
      (hk.trans hacclen.symm) g_vals1 g_idp hF hwords hSy hvals ⟨hid, Or.inl (by omega)⟩
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by rw [hacclen]; omega))
      (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁'⟩ : ∃ F', z₁.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨pv, hpv⟩ : ∃ p, z₁.regs v = p := ⟨_, rfl⟩
  rw [hF₁'] at fr₁ fr₂ hv₁
  rw [hpv] at hv₁ hvA₁
  have z₁vals1 : z₁.regs vals1 = f + N + 1 + 1 := by
    rw [keep₁ vals1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_vals1]
  have z₁kk : z₁.regs kk = k := by
    rw [keep₁ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hk]
  have z₁one : z₁.regs one = 1 := by
    rw [keep₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), g_one]
  have hfa : Fits w (f + N + 1 + 1 + k) := hfit.of_le (by omega)
  have hfk : Fits w (k + 1) := hfit.of_le (by omega)
  unfold body
  apply WP.exists_execWithin
  refine WP.seq (WP.of_execWithin hz₁ ?_)
  wram_exec [z₁vals1, z₁kk, hpv, z₁one]
  refine ⟨by unfold bodyTime; omega, ?_, by wram_simp⟩
  refine inv_succ hlt hy₀ hF fr₁ fr₂ mem₁ hv₁ hvA₁ rfl (by wram_simp) (by wram_simp [hF₁'])
    (by wram_simp [q₁]) fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_
  wram_simp
  exact keep₁ r hr h₁ h₂ h₃ h₄ h₅ h₆

/-- **Evaluation of a straight-line program on permutations** (refines `SLP.eval`). For `w ≥ 2`,
generators `S` of degree `N` at `pg` (`PermListAt`) and a program `P` at `pp` (`SLPAt`), both below
the frontier `f`, `N` in `nn`, and `f + alloc N |P|` fitting a word, the program computes the
values of all instructions of `P` as in `SLP.values` (references to later instructions and to
missing generators give the identity, as in `SLP.step`), leaves in `res` the address of the value
`SLP.eval S P` of the program and in `resv` the address of the list of all values, within
`time N |P| = |P| (9 N + 37) + 5 N + 30` instructions. All new cells lie in
`[f, f + alloc N |P|)`; a value given by a generator is shared with the input. Memory below `f`
and the registers `pg`, `pp`, `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 34) {N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {P : SLP} {f : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hS : PermListAt w x.mem (x.regs pg) S f) (hP : SLPAt x.mem (x.regs pp) P f)
    (hfit : Fits w (f + alloc N P.length)) :
    ∃ y, ExecWithin w program x y (time N P.length) ∧
      PermAt w y.mem (y.regs res) (SLP.eval S P) (y.regs frontier) ∧
      PermListAt w y.mem (y.regs resv) (SLP.values S P) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N P.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pg = x.regs pg ∧ y.regs pp = x.regs pp ∧ y.regs nn = N := by
  have hal : alloc N P.length = N + 2 + P.length + P.length * (N + 1) := rfl
  have hPT : PermOne.time N = 5 * N + 8 := rfl
  have h3 : Fits w 3 := by
    unfold Fits
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h1 : Fits w 1 := h3.of_le (by omega)
  have h2 : Fits w 2 := h3.of_le (by omega)
  have hSf := hS.1
  have hSlen := hS.2.1
  have hPlen := hP.1
  have hPf := hP.2.1
  have hfg1 : Fits w (x.regs pg + 1) := hfit.of_le (by omega)
  have hfp1 : Fits w (x.regs pp + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hn, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs bFrontier = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs bN = N := by subst hx₁; wram_simp [hn]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin 34, 12 ≤ r.val → r ≠ zero → r ≠ one → r ≠ two → r ≠ three →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ bN := ne_of_le_val hr (by decide)
    have n₂ : r ≠ bFrontier := ne_of_le_val hr (by decide)
    subst hx₁
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  wram_call (PermOne.exec (x₁.comap (natBank (k := 12) (n := 34) (by norm_num))) (N := N)
      (f := f) e₁ e₂ (hfit.of_le (by unfold PermOne.alloc; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hP₁, hhi₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs bRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs bFrontier = F' := ⟨_, rfl⟩
  have hP₁' : PermAt w y₁.mem f (1 : Equiv.Perm (Fin N)) F₁ := by
    rw [← hF₁]
    exact hP₁
  have hhi₁' : F₁ ≤ f + (N + 1) := by
    rw [← hF₁]
    exact hhi₁
  have hF₁e : F₁ = f + N + 1 := by
    have := hP₁'.1
    omega
  rw [hF₁e] at hF₁ hP₁'
  have k₁ : ∀ r : Fin 34, 12 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁pg : y₁.regs pg = x.regs pg := by
    rw [k₁ pg (by decide), g₁ pg (by decide) (by decide) (by decide) (by decide) (by decide)]
  have y₁pp : y₁.regs pp = x.regs pp := by
    rw [k₁ pp (by decide), g₁ pp (by decide) (by decide) (by decide) (by decide) (by decide)]
  have y₁nn : y₁.regs nn = N := by
    rw [k₁ nn (by decide), g₁ nn (by decide) (by decide) (by decide) (by decide) (by decide), hn]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁three : y₁.regs three = 3 := by rw [k₁ three (by decide), x₁three]
  have y₁mpg : y₁.mem (x.regs pg) = S.length := by rw [hmem₁ _ (by omega), em₁, hSlen]
  have y₁mpp : y₁.mem (x.regs pp) = P.length := by rw [hmem₁ _ (by omega), em₁, hPlen]
  have hfV : Fits w (f + N + 1 + 1) := hfit.of_le (by omega)
  have hfV2 : Fits w (f + N + 1 + 1 + P.length) := hfit.of_le (by omega)
  wram_exec [hres₁', hF₁, y₁pg, y₁pp, y₁one, y₁mpg, y₁mpp]
  refine WP.name fun y₂ hy₂ => ?_
  have hy₂kk : y₂.regs kk = 0 := by subst hy₂; wram_simp
  have hP0 : Inv w x S P f (y₂.regs kk) y₂ := by
    rw [hy₂kk]
    have hv0 : SLP.values S (P.take 0) = [] := rfl
    unfold Inv
    rw [hv0]
    subst hy₂
    refine ⟨by wram_simp [y₁pg], by wram_simp [y₁pp], by wram_simp [y₁nn], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [y₁zero], by wram_simp [y₁one], by wram_simp [y₁two], by wram_simp [y₁three],
      ?_, by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, ?_, by wram_simp,
      fun i hi => absurd hi (by simp), ?_, ?_⟩
    · wram_simp
      simp [slpWords_nil]
    · wram_simp
      rw [hmem₁ c (by omega), em₁]
    · wram_simp
      exact (hP₁'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _).mono (by omega)
    · wram_simp
      exact (hP₁'.frame fun c hc₁ hc₂ => Function.update_of_ne (by omega) _ _).mono (by omega)
    · wram_simp
      exact Or.inl (by omega)
  obtain ⟨y₃, hrun, hI₃, -⟩ := ExecWithin.loop_count (index := kk) (limit := len)
    (N := P.length) (body := body) (Inv w x S P f) (fun y hy => hy.2.2.2.2.1)
    (body_step x hS hP hfit) (by omega) hP0
  rw [hy₂kk, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pg, g_pp, g_nn, -, -, -, g_resv, -, -, -, -, -, -, -, hF₁₃, hF₂₃, hmem₃, -, hcell₃,
    hvals₃, hlast₃, -⟩ := hI₃
  rw [List.take_length] at hvals₃ hlast₃
  have hvl := slpValues_length S P
  wram_exec
  refine ⟨?_, ⟨?_, ?_, fun k hk => ?_⟩, ?_, ?_, fun c hc => ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hlast₃
  · wram_simp
    rw [g_resv, hvl]
    omega
  · wram_simp
    rw [g_resv, hvl]
    exact hcell₃
  · wram_simp
    rw [g_resv]
    exact (hvals₃ k hk).1
  · wram_simp
    omega
  · wram_simp
    rw [hal]
    omega
  · wram_simp
    exact hmem₃ c hc
  · wram_simp
    exact g_pg
  · wram_simp
    exact g_pp
  · wram_simp
    exact g_nn

/-- **Evaluation on renamed registers.** `SLPEvalPerm.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 34 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {N : ℕ} {S : List (Equiv.Perm (Fin N))} {P : SLP} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hn : x.regs (g nn) = N) (hS : PermListAt w x.mem (x.regs (g pg)) S f)
    (hP : SLPAt x.mem (x.regs (g pp)) P f) (hfit : Fits w (f + alloc N P.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N P.length) ∧
      PermAt w y.mem (y.regs (g res)) (SLP.eval S P) (y.regs (g frontier)) ∧
      PermListAt w y.mem (y.regs (g resv)) (SLP.values S P) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc N P.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pg) = x.regs (g pg) ∧ y.regs (g pp) = x.regs (g pp) ∧ y.regs (g nn) = N ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hn hS hP hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end SLPEvalPerm

/-! ### The action of an integer matrix on `(ℤ/3)^d` -/

section Mod3Facts

/-- One Horner step modulo `3` on the base-`β` digits of `N`, from the most significant digit:
`⌊N / β^u⌋ = ⌊N / β^(u+1)⌋ β + (digit u)`. -/
theorem horner_mod_three (N β u : ℕ) :
    (N / β ^ (u + 1) % 3 * β + N / β ^ u % β) % 3 = N / β ^ u % 3 := by
  have hsplit : N / β ^ u = N / β ^ (u + 1) * β + N / β ^ u % β := by
    have h := Nat.div_add_mod (N / β ^ u) β
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h
    rw [Nat.mul_comm (N / β ^ (u + 1)) β]
    exact h.symm
  have key : N / β ^ (u + 1) * β + N / β ^ u % β =
      (N / β ^ (u + 1) % 3 * β + N / β ^ u % β) + 3 * (N / β ^ (u + 1) / 3 * β) := by
    have h := Nat.mod_add_div (N / β ^ (u + 1)) 3
    calc N / β ^ (u + 1) * β + N / β ^ u % β
        = (N / β ^ (u + 1) % 3 + 3 * (N / β ^ (u + 1) / 3)) * β + N / β ^ u % β := by rw [h]
      _ = _ := by ring
  symm
  conv_lhs => rw [hsplit]
  rw [key, Nat.add_mul_mod_self_left]

/-- The residue of an integer modulo `3`, from its sign and its magnitude. -/
theorem toNat_emod_three (z : ℤ) :
    (z % 3).toNat = if z < 0 then (3 - z.natAbs % 3) % 3 else z.natAbs % 3 := by
  split_ifs with h <;> omega

/-- A number with base-`3` digits `u e < 3` below position `n` is below `3^n`. -/
theorem sum_digits_three_lt (u : ℕ → ℕ) (hu : ∀ e, u e < 3) (n : ℕ) :
    ∑ e ∈ Finset.range n, u e * 3 ^ e < 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hu n
    have h3 : u n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

/-- The value of a residue in `ZMod 3` of an integer. -/
theorem zmod3_val_intCast (a : ℤ) : ((a : ZMod 3)).val = (a % 3).toNat := by
  have h := ZMod.val_intCast (n := 3) a
  omega

/-- The value of a sum of products in `ZMod 3`. -/
theorem zmod3_val_sum_mul {d : ℕ} (x y : Fin d → ZMod 3) :
    (∑ j, x j * y j).val = (∑ j, (x j).val * (y j).val) % 3 := by
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]

/-- **The action on `(ℤ/3)^d` in coordinates.** For an integer table `T` whose `d × d` block is
the matrix of `g`, the number of the image of the residue vector with number `k` under `permOf3 g`
is `Σᵢ uᵢ 3^i` with `uᵢ = (Σⱼ (Tᵢⱼ mod 3) (digit j of k)) mod 3`. -/
theorem permOf3_val_eq {d : ℕ} (g : GL (Fin d) ℤ) {T : Cslib.LinearAlgebra.IntTable}
    (hg : ∀ i j : Fin d, T.entry i j = g.1 i j) (k : ℕ) (hk : k < 3 ^ d) :
    ((Algorithm.permOf3 g ⟨k, hk⟩ : Fin (3 ^ d)) : ℕ) =
      ∑ i ∈ Finset.range d,
        ((∑ j ∈ Finset.range d, (T.entry i j % 3).toNat * (k / 3 ^ j % 3)) % 3) * 3 ^ i := by
  rw [Algorithm.permOf3_apply, Algorithm.res3Equiv_apply_val, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_range]
  simp only [Matrix.mulVec, dotProduct]
  rw [zmod3_val_sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algorithm.res3Equiv_symm_apply_val, hg i j]
  congr 1
  simp only [Algorithm.mod3Mat, Matrix.map_apply, eq_intCast]
  exact zmod3_val_intCast _

end Mod3Facts

namespace PermOf3W

/-- The address of the integer table `g` (`IntTableAt`; preserved). -/
abbrev pt : Fin 32 := 0
/-- The radix (preserved). -/
abbrev beta : Fin 32 := 1
/-- The frontier. -/
abbrev frontier : Fin 32 := 2
/-- The result: the address of the permutation, the initial frontier. -/
abbrev res : Fin 32 := 3
/-- The dimension `d`. -/
abbrev d : Fin 32 := 4
/-- `d * d`. -/
abbrev dd : Fin 32 := 5
/-- `3^d`. -/
abbrev p3 : Fin 32 := 6
/-- The address of the reduced matrix (`d²` residues, row-major). -/
abbrev red : Fin 32 := 7
/-- The address of the digits of the current residue vector (`d` cells). -/
abbrev dig : Fin 32 := 8
/-- Index of the current entry in the reduction. -/
abbrev idx : Fin 32 := 9
/-- The address of the current entry. -/
abbrev ptr : Fin 32 := 10
/-- Its sign. -/
abbrev s : Fin 32 := 11
/-- Its digit count. -/
abbrev len : Fin 32 := 12
/-- The address of its most significant digit. -/
abbrev top : Fin 32 := 13
/-- Inner loop index. -/
abbrev j : Fin 32 := 14
/-- Address scratch. -/
abbrev addr : Fin 32 := 15
/-- Value scratch. -/
abbrev dgt : Fin 32 := 16
/-- The residue being computed. -/
abbrev r : Fin 32 := 17
/-- The number of the current residue vector (main loop index). -/
abbrev k : Fin 32 := 18
/-- The quotient in the digit decoding. -/
abbrev t : Fin 32 := 19
/-- The row index. -/
abbrev i : Fin 32 := 20
/-- The coordinate being computed. -/
abbrev acc : Fin 32 := 21
/-- `3^i`. -/
abbrev pw : Fin 32 := 22
/-- The number of the image. -/
abbrev K : Fin 32 := 23
/-- The address of the current row of the reduced matrix. -/
abbrev rowp : Fin 32 := 24
/-- Scratch. -/
abbrev a : Fin 32 := 25
/-- Scratch. -/
abbrev b : Fin 32 := 26
/-- Constant one. -/
abbrev one : Fin 32 := 27
/-- Constant three. -/
abbrev three : Fin 32 := 28
/-- The address of the first entry pointer of the table. -/
abbrev pt2 : Fin 32 := 29
/-- The address of the first entry of the result. -/
abbrev f1 : Fin 32 := 30
/-- Constant two. -/
abbrev two : Fin 32 := 31

/-- `p3 ← 3 p3`. -/
def pow3Body : Code .standard 32 := ram[ p3 ← p3 * three; i ← i + one ]

/-- `3^d`, from `p3 = 1`. -/
def pow3Loop : Code .standard 32 := .loop (.lt i d) pow3Body

/-- One Horner step modulo `3`, with the next most significant digit. -/
def resBody : Code .standard 32 := ram[
  addr ← top - j; dgt ← *addr; r ← r * beta; r ← r + dgt; r ← r % three; j ← j + one ]

/-- `|z| mod 3` from the digits of `|z|`. -/
def resLoop : Code .standard 32 := .loop (.lt j len) resBody

/-- The residue `z mod 3 ∈ {0, 1, 2}` of the integer at `ptr`. -/
def resCode : Code .standard 32 := ram[
  s ← *ptr; top ← ptr + one; len ← *top; top ← top + len; r ← #0; j ← #0; ⟪resLoop⟫;
  if s = one then [ r ← three - r; r ← r % three ] else [ r ← r ] ]

/-- Reduce the entry `idx` of the table and store it in the reduced matrix. -/
def redBody : Code .standard 32 := ram[
  ptr ← pt2 + idx; ptr ← *ptr; ⟪resCode⟫; addr ← red + idx; *addr ← r; idx ← idx + one ]

/-- Reduce all `d²` entries. -/
def redLoop : Code .standard 32 := .loop (.lt idx dd) redBody

/-- Store the digit `j` of `k` and divide by `3`. -/
def decBody : Code .standard 32 := ram[
  addr ← dig + j; dgt ← t % three; *addr ← dgt; t ← t / three; j ← j + one ]

/-- The `d` base-`3` digits of `k`, from `t = k`. -/
def decLoop : Code .standard 32 := .loop (.lt j d) decBody

/-- Add the product of the entry `j` of the current row and the digit `j`, modulo `3`. -/
def dotBody : Code .standard 32 := ram[
  a ← rowp + j; a ← *a; b ← dig + j; b ← *b; a ← a * b; acc ← acc + a; acc ← acc % three;
  j ← j + one ]

/-- The coordinate of the current row, modulo `3`. -/
def dotLoop : Code .standard 32 := .loop (.lt j d) dotBody

/-- Add the coordinate `i` times `3^i` to the number of the image, and go to the next row. -/
def rowBody : Code .standard 32 := ram[
  acc ← #0; j ← #0; ⟪dotLoop⟫; acc ← acc * pw; K ← K + acc; pw ← pw * three; rowp ← rowp + d;
  i ← i + one ]

/-- The number of the image of the current residue vector. -/
def rowLoop : Code .standard 32 := .loop (.lt i d) rowBody

/-- The image of the residue vector `k`, stored at `f1 + k`. -/
def mainBody : Code .standard 32 := ram[
  t ← k; j ← #0; ⟪decLoop⟫; K ← #0; pw ← #1; rowp ← red; i ← #0; ⟪rowLoop⟫; addr ← f1 + k;
  *addr ← K; k ← k + one ]

/-- The images of all `3^d` residue vectors. -/
def mainLoop : Code .standard 32 := .loop (.lt k p3) mainBody

/-- Write `3^d` at the frontier, reduce the matrix modulo `3` into scratch cells after the
permutation, write the images of all residue vectors, and advance the frontier past the scratch
cells. -/
def program : Code .standard 32 := ram[
  one ← #1; two ← #2; three ← #3; res ← frontier; d ← *pt; dd ← d * d; p3 ← #1; i ← #0;
  ⟪pow3Loop⟫; *res ← p3; f1 ← res + one; red ← f1 + p3; dig ← red + dd; pt2 ← pt + two;
  idx ← #0; ⟪redLoop⟫; k ← #0; ⟪mainLoop⟫; frontier ← dig + d ]

/-- The instruction bound of `resCode` for entries of at most `L` digits. -/
def resTime (L : ℕ) : ℕ := 8 * L + 11

/-- The instruction bound of `redBody`. -/
def redBodyTime (L : ℕ) : ℕ := resTime L + 5

/-- The instruction bound of `rowBody`. -/
def rowBodyTime (dim : ℕ) : ℕ := 10 * dim + 9

/-- The instruction bound of `mainBody`. -/
def mainBodyTime (dim : ℕ) : ℕ := dim * (rowBodyTime dim + 2) + 7 * dim + 13

/-- The instruction bound of the program, for dimension `dim` and entries of at most `L` digits:
`3^d (10 d² + 18 d + 15) + d² (8 L + 18) + 4 d + 22`. -/
def time (dim L : ℕ) : ℕ :=
  3 ^ dim * (mainBodyTime dim + 2) + dim * dim * (redBodyTime L + 2) + 4 * dim + 22

/-- The cells allocated at the frontier: `3^d + 1` for the permutation and `d² + d` scratch cells,
with a slack of `7` that makes the width hypothesis imply `w ≥ 4` (so that a Horner step
`r β + digit` with `r < 3` fits a word). -/
def alloc (dim : ℕ) : ℕ := 3 ^ dim + dim * dim + dim + 8

/-- The invariant of `pow3Loop` after `n` steps. -/
private def Pow3Inv (D : ℕ) (m : ℕ → ℕ) (n : ℕ) (y : Data 32) : Prop :=
  y.regs d = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧ y.mem = m ∧ y.regs p3 = 3 ^ n

private theorem pow3_step {w D : ℕ} {m : ℕ → ℕ} (hfit : Fits w (3 ^ D)) (y : Data 32)
    (hy : Pow3Inv D m (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w pow3Body y z 2 ∧ Pow3Inv D m (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hyd, hy3, hyo, hym, hyp⟩ := hy
  have hpow : 3 ^ (y.regs i + 1) ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) hlt
  have h1 : Fits w (3 ^ y.regs i * 3) := hfit.of_le (by rw [← pow_succ]; exact hpow)
  have h2 : Fits w (y.regs i + 1) :=
    hfit.of_le (le_trans (Nat.lt_pow_self (by norm_num)).le hpow)
  unfold pow3Body
  wram_exec [hyp, hy3, hyo]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hyd], by wram_simp [hy3], by wram_simp [hyo], by wram_simp [hym],
    by wram_simp; rw [pow_succ]⟩

/-- The invariant of `resLoop` after `n` digits: the residue of `⌊N / β^(ℓ - n)⌋`. -/
private def ResInv (m : ℕ → ℕ) (β TOP ℓ N : ℕ) (n : ℕ) (y : Data 32) : Prop :=
  y.regs top = TOP ∧ y.regs len = ℓ ∧ y.regs beta = β ∧ y.regs three = 3 ∧ y.regs one = 1 ∧
    y.mem = m ∧ y.regs r = N / β ^ (ℓ - n) % 3

private theorem res_step {w : ℕ} (hw4 : 4 ≤ w) {m : ℕ → ℕ} {p N F : ℕ}
    (hN : NatAt w m (p + 1) N F) (hfit : Fits w F) (y : Data 32)
    (hy : ResInv m (radix w) (p + 1 + digitLen w N) (digitLen w N) N (y.regs j) y)
    (hlt : y.regs j < digitLen w N) :
    ∃ z, ExecWithin w resBody y z 6 ∧
      ResInv m (radix w) (p + 1 + digitLen w N) (digitLen w N) N (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hyt, hyl, hyb, hy3, hyo, hym, hyr⟩ := hy
  obtain ⟨⟨-, hdig⟩, hend⟩ := hN
  unfold blockEnd at hend
  have hβ2 : 2 ≤ radix w := one_lt_radix (by omega)
  have hβ4 : 4 ≤ radix w := by
    unfold radix
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (w / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq : radix w ^ 2 ≤ 2 ^ w := radix_sq_le w
  set ℓ := digitLen w N with hℓ
  set u := ℓ - 1 - y.regs j with hu
  have haddr : p + 1 + ℓ - y.regs j = p + 1 + 1 + u := by omega
  have hread : m (p + 1 + ℓ - y.regs j) = N / radix w ^ u % radix w := by
    rw [haddr, hdig u (by omega)]
    exact Nat.getD_digits N u hβ2
  have hexp : ℓ - y.regs j = u + 1 := by omega
  have hexp' : ℓ - (y.regs j + 1) = u := by omega
  have hr3 : N / radix w ^ (u + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hdl : N / radix w ^ u % radix w < radix w := Nat.mod_lt _ (by omega)
  have hmul : N / radix w ^ (u + 1) % 3 * radix w ≤ 2 * radix w :=
    Nat.mul_le_mul_right _ (by omega)
  have h3β : 3 * radix w ≤ 2 ^ w := by
    have : 3 * radix w ≤ radix w * radix w := Nat.mul_le_mul_right _ (by omega)
    rw [sq] at hsq
    omega
  have f₁ : Fits w (p + 1 + ℓ - y.regs j) := hfit.of_le (by omega)
  have f₂ : Fits w (N / radix w ^ (u + 1) % 3 * radix w) := by
    unfold Fits
    omega
  have f₃ : Fits w (N / radix w ^ (u + 1) % 3 * radix w + N / radix w ^ u % radix w) := by
    unfold Fits
    omega
  have f₄ : Fits w (y.regs j + 1) := hfit.of_le (by omega)
  rw [hexp] at hyr
  unfold resBody
  wram_exec [hyt, hyr, hyb, hy3, hyo, hym, hread]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [hyt], by wram_simp [hyl], by wram_simp [hyb], by wram_simp [hy3],
    by wram_simp [hyo], by wram_simp [hym], ?_⟩
  wram_simp
  rw [hexp', horner_mod_three]

/-- **Residue of an integer modulo `3`.** For `w ≥ 4`, the radix in `beta`, the constants `1` and
`3` in `one` and `three`, and an integer `z` at `ptr` below `F` with `F` fitting a word, `resCode`
puts `(z mod 3).toNat` in `r` within `8 ℓ + 11` instructions, for the digit count `ℓ ≤ L` of
`|z|`. Memory is unchanged. -/
theorem resCode_exec {w : ℕ} (hw4 : 4 ≤ w) (y : Data 32) {z : ℤ} {p F L : ℕ}
    (hbeta : y.regs beta = radix w) (hone : y.regs one = 1) (hthree : y.regs three = 3)
    (hptr : y.regs ptr = p) (hz : IntAt w y.mem p z F) (hL : digitLen w z.natAbs ≤ L)
    (hfit : Fits w F) :
    ∃ y', ExecWithin w resCode y y' (resTime L) ∧ y'.regs r = (z % 3).toNat ∧
      y'.mem = y.mem := by
  obtain ⟨hsign, hN⟩ := hz
  have hN' := hN
  obtain ⟨⟨hlen, -⟩, hend⟩ := hN
  unfold blockEnd at hend
  set ℓ := digitLen w z.natAbs with hℓ
  have h1 : Fits w (p + 1) := hfit.of_le (by omega)
  have h2 : Fits w (p + 1 + ℓ) := hfit.of_le (by omega)
  unfold resCode
  wram_exec [hptr, hone, hlen]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hP : ResInv y.mem (radix w) (p + 1 + ℓ) ℓ z.natAbs (y₁.regs j) y₁ := by
    rw [hy₁j]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp [hbeta], by wram_simp [hthree],
      by wram_simp [hone], by wram_simp, ?_⟩
    wram_simp
    rw [Nat.div_eq_of_lt (by
      rw [hℓ, digitLen, digitsOf]
      exact Nat.lt_base_pow_length_digits (one_lt_radix (by omega))), Nat.zero_mod]
  obtain ⟨y₂, hy₂, ⟨-, -, -, hy₂3, hy₂1, hy₂m, hy₂r⟩, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := len) (body := resBody)
      (ResInv y.mem (radix w) (p + 1 + ℓ) ℓ z.natAbs) (fun y hy => hy.2.1)
      (res_step hw4 hN' hfit) (by omega) hP
  have hy₂s : y₂.regs s = y₁.regs s := hy₂.regs_eq (by decide)
  rw [hy₁j] at hy₂
  rw [Nat.sub_self, pow_zero, Nat.div_one] at hy₂r
  have h3 : Fits w 3 := (fits_self w).of_le (by omega)
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  have hr3 : z.natAbs % 3 ≤ 3 := (Nat.mod_lt _ (by norm_num)).le
  by_cases hz0 : z < 0
  · have hs1 : y.mem p = 1 := by rw [hsign, ite_eq_left hz0]
    wram_exec [hy₂s, hs1, hy₂1, hy₂3, hy₂r]
    refine ⟨by unfold resTime; omega, ?_, ?_⟩
    · wram_simp
      rw [toNat_emod_three, ite_eq_left hz0]
    · wram_simp [hy₂m]
  · have hs0 : y.mem p = 0 := by rw [hsign, ite_eq_right hz0]
    wram_exec [hy₂s, hs0, hy₂1, hy₂r]
    refine ⟨by unfold resTime; omega, ?_, ?_⟩
    · wram_simp
      rw [toNat_emod_three, ite_eq_right hz0]
    · wram_simp [hy₂m]

/-- `8` fits a word for `w ≥ 4` (`8 < 16 ≤ 2^w`): small constants fit. -/
private theorem fits_eight {w : ℕ} (hw4 : 4 ≤ w) : Fits w 8 := by
  unfold Fits
  calc 8 < 2 ^ 4 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw4

/-- The invariant of `redLoop` after `n` entries, for the memory `m₀` at its start. -/
private def RedInv (w : ℕ) (m₀ : ℕ → ℕ) (T : Cslib.LinearAlgebra.IntTable) (D PT RED : ℕ) (n : ℕ)
    (y : Data 32) : Prop :=
  y.regs pt2 = PT + 2 ∧ y.regs red = RED ∧ y.regs dd = D * D ∧ y.regs beta = radix w ∧
    y.regs one = 1 ∧ y.regs three = 3 ∧
    (∀ e < n, y.mem (RED + e) = (T.entry (e / D) (e % D) % 3).toNat) ∧
    ∀ c, ¬(RED ≤ c ∧ c < RED + n) → y.mem c = m₀ c

private theorem red_step {w : ℕ} (hw4 : 4 ≤ w) {m₀ : ℕ → ℕ} {T : Cslib.LinearAlgebra.IntTable}
    {D PT RED f L : ℕ}
    (hT : ∀ e < D * D, IntAt w m₀ (m₀ (PT + 2 + e)) (T.entry (e / D) (e % D)) f)
    (hL : ∀ e < D * D, digitLen w (T.entry (e / D) (e % D)).natAbs ≤ L)
    (hPT : PT + 2 + D * D ≤ f) (hf : f ≤ RED) (hfit : Fits w (RED + D * D))
    (y : Data 32) (hy : RedInv w m₀ T D PT RED (y.regs idx) y) (hlt : y.regs idx < D * D) :
    ∃ z, ExecWithin w redBody y z (redBodyTime L) ∧
      RedInv w m₀ T D PT RED (y.regs idx + 1) z ∧ z.regs idx = y.regs idx + 1 := by
  obtain ⟨hy2, hyr, hydd, hyb, hyo, hy3, hdone, hrest⟩ := hy
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hdone hrest hlt ⊢
  have hread : y.mem (PT + 2 + e) = m₀ (PT + 2 + e) := hrest _ (by omega)
  have hIA : IntAt w y.mem (m₀ (PT + 2 + e)) (T.entry (e / D) (e % D)) f :=
    (hT e hlt).mono_mem fun c hc => hrest c (by omega)
  have f₁ : Fits w (PT + 2 + e) := hfit.of_le (by omega)
  have f₂ : Fits w (RED + e) := hfit.of_le (by omega)
  have f₃ : Fits w (e + 1) := hfit.of_le (by omega)
  have hFf : Fits w f := hfit.of_le (by omega)
  unfold redBody
  wram_exec [hy2, he, hread]
  refine WP.name fun y₁ hy₁ => ?_
  obtain ⟨y₂, hres, hr, hm⟩ := resCode_exec hw4 y₁ (z := T.entry (e / D) (e % D))
    (p := m₀ (PT + 2 + e)) (F := f) (L := L) (by subst hy₁; wram_simp [hyb])
    (by subst hy₁; wram_simp [hyo]) (by subst hy₁; wram_simp [hy3]) (by subst hy₁; wram_simp)
    (by subst hy₁; exact hIA) (hL e hlt) hFf
  have y₂red : y₂.regs red = RED := by
    rw [hres.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyr]
  have y₂idx : y₂.regs idx = e := by
    rw [hres.regs_eq (by decide)]
    subst hy₁
    wram_simp [he]
  have y₂one : y₂.regs one = 1 := by
    rw [hres.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyo]
  have y₂pt2 : y₂.regs pt2 = PT + 2 := by
    rw [hres.regs_eq (by decide)]
    subst hy₁
    wram_simp [hy2]
  have y₂dd : y₂.regs dd = D * D := by
    rw [hres.regs_eq (by decide)]
    subst hy₁
    wram_simp [hydd]
  have y₂beta : y₂.regs beta = radix w := by
    rw [hres.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyb]
  have y₂three : y₂.regs three = 3 := by
    rw [hres.regs_eq (by decide)]
    subst hy₁
    wram_simp [hy3]
  have hm₂ : y₂.mem = y.mem := by
    rw [hm]
    subst hy₁
    rfl
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun e' => (T.entry (e' / D) (e' % D) % 3).toNat)
    hdone hrest rfl
  subst hy₁
  refine WP.of_execWithin hres ?_
  wram_exec [y₂red, y₂idx, hr, y₂one]
  refine ⟨by unfold redBodyTime; omega, ?_, by wram_simp⟩
  refine ⟨by wram_simp [y₂pt2], by wram_simp [y₂red], by wram_simp [y₂dd], by wram_simp [y₂beta],
    by wram_simp [y₂one], by wram_simp [y₂three], ?_, ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
    rw [hm₂]
    exact hc'
  · simp only [Data.write_mem, Data.set_mem]
    rw [hm₂]
    exact hr'

/-- The invariant of `decLoop` after `n` digits of `kv`, for the memory `m₀` at its start. -/
private def DecInv (m₀ : ℕ → ℕ) (D DIG kv : ℕ) (n : ℕ) (y : Data 32) : Prop :=
  y.regs dig = DIG ∧ y.regs d = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧ y.regs t = kv / 3 ^ n ∧
    (∀ e < n, y.mem (DIG + e) = kv / 3 ^ e % 3) ∧
    ∀ c, ¬(DIG ≤ c ∧ c < DIG + n) → y.mem c = m₀ c

private theorem dec_step {w : ℕ} (hw4 : 4 ≤ w) {m₀ : ℕ → ℕ} {D DIG kv : ℕ}
    (hfit : Fits w (DIG + D)) (hkv : Fits w kv) (y : Data 32) (hy : DecInv m₀ D DIG kv (y.regs j) y)
    (hlt : y.regs j < D) :
    ∃ z, ExecWithin w decBody y z 5 ∧ DecInv m₀ D DIG kv (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hyd, hyD, hy3, hyo, hyt, hdone, hrest⟩ := hy
  have h8 := fits_eight hw4
  have f₁ : Fits w (DIG + y.regs j) := hfit.of_le (by omega)
  have f₂ : Fits w (kv / 3 ^ y.regs j % 3) :=
    h8.of_le (by have := Nat.mod_lt (kv / 3 ^ y.regs j) (show 3 > 0 by norm_num); omega)
  have f₃ : Fits w (kv / 3 ^ y.regs j / 3) :=
    hkv.of_le (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  have f₄ : Fits w (y.regs j + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun e => kv / 3 ^ e % 3) hdone hrest rfl
  unfold decBody
  wram_exec [hyd, hyt, hy3, hyo]
  refine ⟨?_, by wram_simp⟩
  exact ⟨by wram_simp [hyd], by wram_simp [hyD], by wram_simp [hy3], by wram_simp [hyo],
    by wram_simp; rw [Nat.div_div_eq_div_mul, ← pow_succ], hc', hr'⟩

/-- The invariant of `dotLoop` after `n` terms, for the row at `ROWP`. -/
private def DotInv (m : ℕ → ℕ) (D ROWP DIG : ℕ) (n : ℕ) (y : Data 32) : Prop :=
  y.regs rowp = ROWP ∧ y.regs dig = DIG ∧ y.regs d = D ∧ y.regs three = 3 ∧ y.regs one = 1 ∧
    y.mem = m ∧ y.regs acc = (∑ e ∈ Finset.range n, m (ROWP + e) * m (DIG + e)) % 3

private theorem dot_step {w : ℕ} (hw4 : 4 ≤ w) {m : ℕ → ℕ} {D ROWP DIG : ℕ}
    (hA : ∀ e < D, m (ROWP + e) < 3) (hV : ∀ e < D, m (DIG + e) < 3)
    (hfR : Fits w (ROWP + D)) (hfD : Fits w (DIG + D))
    (y : Data 32) (hy : DotInv m D ROWP DIG (y.regs j) y) (hlt : y.regs j < D) :
    ∃ z, ExecWithin w dotBody y z 8 ∧ DotInv m D ROWP DIG (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨hyr, hyd, hyD, hy3, hyo, hym, hyacc⟩ := hy
  obtain ⟨n, hn⟩ : ∃ n, y.regs j = n := ⟨_, rfl⟩
  rw [hn] at hyacc hlt ⊢
  set S := ∑ e ∈ Finset.range n, m (ROWP + e) * m (DIG + e) with hS
  have ha := hA _ hlt
  have hv := hV _ hlt
  have hab : m (ROWP + n) * m (DIG + n) ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
  have hS3 := Nat.mod_lt S (show 3 > 0 by norm_num)
  have h8 := fits_eight hw4
  have f₁ : Fits w (ROWP + n) := hfR.of_le (by omega)
  have f₂ : Fits w (DIG + n) := hfD.of_le (by omega)
  have f₃ : Fits w (m (ROWP + n) * m (DIG + n)) := h8.of_le (by omega)
  have f₄ : Fits w (S % 3 + m (ROWP + n) * m (DIG + n)) := h8.of_le (by omega)
  have f₅ : Fits w (n + 1) := hfR.of_le (by omega)
  unfold dotBody
  wram_exec [hyr, hyd, hym, hyacc, hy3, hyo, hn]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [hyr], by wram_simp [hyd], by wram_simp [hyD], by wram_simp [hy3],
    by wram_simp [hyo], by wram_simp [hym], ?_⟩
  wram_simp
  rw [Finset.sum_range_succ, ← hS]
  omega

/-- The number of the image of the residue vector with number `kv`: `Σᵢ uᵢ 3^i` with
`uᵢ = (Σⱼ a_{ij} (digit j of kv)) mod 3`, where `a_{ij}` is the cell `RED + i D + j` of `m`. -/
def imageNum (m : ℕ → ℕ) (D RED kv : ℕ) : ℕ :=
  ∑ e ∈ Finset.range D,
    ((∑ jj ∈ Finset.range D, m (RED + e * D + jj) * (kv / 3 ^ jj % 3)) % 3) * 3 ^ e

/-- The invariant of `rowLoop` after `n` rows. -/
private def RowInv (m : ℕ → ℕ) (D RED DIG : ℕ) (n : ℕ) (y : Data 32) : Prop :=
  y.regs rowp = RED + n * D ∧ y.regs dig = DIG ∧ y.regs d = D ∧ y.regs three = 3 ∧
    y.regs one = 1 ∧ y.mem = m ∧ y.regs pw = 3 ^ n ∧
    y.regs K = ∑ e ∈ Finset.range n,
      ((∑ jj ∈ Finset.range D, m (RED + e * D + jj) * m (DIG + jj)) % 3) * 3 ^ e

private theorem row_step {w : ℕ} (hw4 : 4 ≤ w) {m : ℕ → ℕ} {D RED DIG : ℕ}
    (hA : ∀ e < D * D, m (RED + e) < 3) (hV : ∀ e < D, m (DIG + e) < 3)
    (hfR : Fits w (RED + D * D)) (hfD : Fits w (DIG + D)) (hf3 : Fits w (3 ^ D))
    (y : Data 32) (hy : RowInv m D RED DIG (y.regs i) y) (hlt : y.regs i < D) :
    ∃ z, ExecWithin w rowBody y z (rowBodyTime D) ∧ RowInv m D RED DIG (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hyr, hyd, hyD, hy3, hyo, hym, hypw, hyK⟩ := hy
  obtain ⟨n, hn⟩ : ∃ n, y.regs i = n := ⟨_, rfl⟩
  rw [hn] at hyr hypw hyK hlt ⊢
  have hnD : (n + 1) * D ≤ D * D := Nat.mul_le_mul_right _ hlt
  have hsD : (n + 1) * D = n * D + D := Nat.succ_mul _ _
  have hA' : ∀ e < D, m (RED + n * D + e) < 3 := fun e he => by
    rw [Nat.add_assoc]
    exact hA _ (by omega)
  have hfR' : Fits w (RED + n * D + D) := hfR.of_le (by omega)
  unfold rowBody
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hP : DotInv m D (RED + n * D) DIG (y₁.regs j) y₁ := by
    rw [hy₁j]
    subst hy₁
    exact ⟨by wram_simp [hyr], by wram_simp [hyd], by wram_simp [hyD], by wram_simp [hy3],
      by wram_simp [hyo], by wram_simp [hym], by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨-, -, -, -, -, hy₂m, hy₂acc⟩, -⟩ := ExecWithin.loop_count (index := j)
    (limit := d) (body := dotBody) (DotInv m D (RED + n * D) DIG) (fun y hy => hy.2.2.1)
    (dot_step hw4 hA' hV hfR' hfD) (by omega) hP
  have e₁ : y₂.regs rowp = RED + n * D := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyr]
  have e₂ : y₂.regs pw = 3 ^ n := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hypw]
  have e₃ : y₂.regs K = ∑ e ∈ Finset.range n,
      ((∑ jj ∈ Finset.range D, m (RED + e * D + jj) * m (DIG + jj)) % 3) * 3 ^ e := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyK]
  have e₄ : y₂.regs d = D := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyD]
  have e₅ : y₂.regs i = n := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hn]
  have e₆ : y₂.regs three = 3 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hy3]
  have e₇ : y₂.regs one = 1 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyo]
  have e₈ : y₂.regs dig = DIG := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyd]
  rw [hy₁j] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  set u := (∑ e ∈ Finset.range D, m (RED + n * D + e) * m (DIG + e)) % 3 with hu
  set S := ∑ e ∈ Finset.range n,
      ((∑ jj ∈ Finset.range D, m (RED + e * D + jj) * m (DIG + jj)) % 3) * 3 ^ e with hS
  have hu3 : u < 3 := Nat.mod_lt _ (by norm_num)
  have hSlt : S < 3 ^ n := sum_digits_three_lt _ (fun e => Nat.mod_lt _ (by norm_num)) n
  have hpn : 3 ^ (n + 1) ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) hlt
  have hp1 : 3 ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have hun : u * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
  have f₁ : Fits w (u * 3 ^ n) := hf3.of_le (by omega)
  have f₂ : Fits w (S + u * 3 ^ n) := hf3.of_le (by omega)
  have f₃ : Fits w (3 ^ n * 3) := hf3.of_le (by omega)
  have f₄ : Fits w (RED + n * D + D) := hfR'
  have f₅ : Fits w (n + 1) := hf3.of_le (le_trans (Nat.lt_pow_self (by norm_num)).le hpn)
  wram_exec [hy₂acc, e₁, e₂, e₃, e₄, e₅, e₇, e₆]
  refine ⟨by unfold rowBodyTime; omega, ?_, by wram_simp⟩
  refine ⟨?_, by wram_simp [e₈], by wram_simp [e₄], by wram_simp [e₆], by wram_simp [e₇],
    by wram_simp [hy₂m], ?_, ?_⟩
  · wram_simp
    rw [hsD]
    omega
  · wram_simp
    rw [pow_succ]
  · wram_simp
    rw [Finset.sum_range_succ]

/-- The invariant of `mainLoop` after `n` residue vectors, for the memory `m₁` at its start: the
images of the first `n` residue vectors at `F1`, and the cells below `F1` and the reduced matrix
unchanged. -/
private def MainInv (m₁ : ℕ → ℕ) (D F1 RED DIG P3 : ℕ) (n : ℕ) (y : Data 32) : Prop :=
  y.regs f1 = F1 ∧ y.regs red = RED ∧ y.regs dig = DIG ∧ y.regs d = D ∧ y.regs three = 3 ∧
    y.regs one = 1 ∧ y.regs p3 = P3 ∧ (∀ e < n, y.mem (F1 + e) = imageNum m₁ D RED e) ∧
    ∀ c, c < F1 ∨ (RED ≤ c ∧ c < RED + D * D) → y.mem c = m₁ c

private theorem main_step {w : ℕ} (hw4 : 4 ≤ w) {m₁ : ℕ → ℕ} {D F1 RED DIG : ℕ}
    (hRED : RED = F1 + 3 ^ D) (hDIG : DIG = RED + D * D)
    (hA : ∀ e < D * D, m₁ (RED + e) < 3) (hfit : Fits w (DIG + D))
    (y : Data 32) (hy : MainInv m₁ D F1 RED DIG (3 ^ D) (y.regs k) y) (hlt : y.regs k < 3 ^ D) :
    ∃ z, ExecWithin w mainBody y z (mainBodyTime D) ∧
      MainInv m₁ D F1 RED DIG (3 ^ D) (y.regs k + 1) z ∧ z.regs k = y.regs k + 1 := by
  obtain ⟨hyf1, hyr, hyd, hyD, hy3, hyo, hyp3, hdone, hkeep⟩ := hy
  obtain ⟨n, hn⟩ : ∃ n, y.regs k = n := ⟨_, rfl⟩
  rw [hn] at hdone hlt ⊢
  have hf3 : Fits w (3 ^ D) := hfit.of_le (by omega)
  have hfn : Fits w n := hf3.of_le hlt.le
  have hfR : Fits w (RED + D * D) := hfit.of_le (by omega)
  have hfD : Fits w (DIG + D) := hfit
  unfold mainBody
  wram_exec [hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁j : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hP : DecInv y.mem D DIG n (y₁.regs j) y₁ := by
    rw [hy₁j]
    subst hy₁
    exact ⟨by wram_simp [hyd], by wram_simp [hyD], by wram_simp [hy3], by wram_simp [hyo],
      by wram_simp [hn]; simp, fun e he => absurd he (Nat.not_lt_zero e), fun c _ => rfl⟩
  obtain ⟨y₂, hy₂, ⟨-, -, -, -, -, hdig, hrest₂⟩, -⟩ := ExecWithin.loop_count (index := j)
    (limit := d) (body := decBody) (DecInv y.mem D DIG n) (fun y hy => hy.2.1)
    (dec_step hw4 hfD hfn) (by omega) hP
  have e₁ : y₂.regs red = RED := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyr]
  have e₂ : y₂.regs dig = DIG := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyd]
  have e₃ : y₂.regs d = D := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyD]
  have e₄ : y₂.regs three = 3 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hy3]
  have e₅ : y₂.regs one = 1 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyo]
  have e₆ : y₂.regs f1 = F1 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyf1]
  have e₇ : y₂.regs k = n := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hn]
  have e₈ : y₂.regs p3 = 3 ^ D := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hyp3]
  rw [hy₁j] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [e₁]
  refine WP.name fun y₃ hy₃ => ?_
  have hy₃i : y₃.regs i = 0 := by subst hy₃; wram_simp
  have hQ : RowInv y₂.mem D RED DIG (y₃.regs i) y₃ := by
    rw [hy₃i]
    subst hy₃
    refine ⟨?_, by wram_simp [e₂], by wram_simp [e₃], by wram_simp [e₄], by wram_simp [e₅],
      by wram_simp, by wram_simp; simp, by wram_simp; simp⟩
    wram_simp [e₁]
    omega
  have hA₂ : ∀ e < D * D, y₂.mem (RED + e) < 3 := fun e he => by
    rw [hrest₂ _ (by omega), hkeep _ (Or.inr ⟨by omega, by omega⟩)]
    exact hA e he
  have hV₂ : ∀ e < D, y₂.mem (DIG + e) < 3 := fun e he => by
    rw [hdig e he]
    exact Nat.mod_lt _ (by norm_num)
  obtain ⟨y₄, hy₄, ⟨-, -, -, -, -, hy₄m, -, hy₄K⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := d) (body := rowBody) (RowInv y₂.mem D RED DIG) (fun y hy => hy.2.2.1)
    (row_step hw4 hA₂ hV₂ hfR hfD hf3) (by omega) hQ
  have g₁ : y₄.regs f1 = F1 := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₆]
  have g₂ : y₄.regs k = n := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₇]
  have g₃ : y₄.regs one = 1 := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₅]
  have g₄ : y₄.regs red = RED := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₁]
  have g₅ : y₄.regs dig = DIG := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₂]
  have g₆ : y₄.regs d = D := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₃]
  have g₇ : y₄.regs three = 3 := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₄]
  have g₈ : y₄.regs p3 = 3 ^ D := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [e₈]
  have hK : y₄.regs K = imageNum m₁ D RED n := by
    rw [hy₄K]
    unfold imageNum
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have hrow : ∑ jj ∈ Finset.range D, y₂.mem (RED + a * D + jj) * y₂.mem (DIG + jj) =
        ∑ jj ∈ Finset.range D, m₁ (RED + a * D + jj) * (n / 3 ^ jj % 3) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      have hab : (a + 1) * D ≤ D * D := Nat.mul_le_mul_right _ ha
      have hs : (a + 1) * D = a * D + D := Nat.succ_mul _ _
      rw [hdig b hb, hrest₂ _ (by omega), hkeep _ (Or.inr ⟨by omega, by omega⟩)]
    rw [hrow]
  rw [hy₃i, Nat.sub_zero] at hy₄
  subst hy₃
  refine WP.of_execWithin hy₄ ?_
  have hfa : Fits w (F1 + n) := hfit.of_le (by omega)
  have hf1 : Fits w (n + 1) := hf3.of_le (by omega)
  wram_exec [g₁, g₂, hK, g₃]
  refine ⟨by unfold mainBodyTime; omega, ?_, by wram_simp⟩
  refine ⟨by wram_simp [g₁], by wram_simp [g₄], by wram_simp [g₅], by wram_simp [g₆],
    by wram_simp [g₇], by wram_simp [g₃], by wram_simp [g₈], fun e he => ?_, fun c hc => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
    rw [hy₄m]
    by_cases hen : e = n
    · subst hen
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega), hrest₂ _ (by omega)]
      exact hdone e (by omega)
  · simp only [Data.write_mem, Data.set_mem]
    rw [hy₄m, Function.update_of_ne (by omega), hrest₂ _ (by omega)]
    exact hkeep c hc

/-- Row-major indices: `(a D + b) / D = a` and `(a D + b) % D = b` for `b < D`. -/
private theorem rowcol_div_mod {D a b : ℕ} (hb : b < D) :
    (a * D + b) / D = a ∧ (a * D + b) % D = b := by
  have hD : 0 < D := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The number of the image in terms of the entries of the table. -/
theorem imageNum_eq {D RED : ℕ} {m₁ : ℕ → ℕ} {T : Cslib.LinearAlgebra.IntTable}
    (hm : ∀ e < D * D, m₁ (RED + e) = (T.entry (e / D) (e % D) % 3).toNat) (kv : ℕ) :
    imageNum m₁ D RED kv = ∑ a ∈ Finset.range D,
      ((∑ b ∈ Finset.range D, (T.entry a b % 3).toNat * (kv / 3 ^ b % 3)) % 3) * 3 ^ a := by
  unfold imageNum
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have hrow : ∑ b ∈ Finset.range D, m₁ (RED + a * D + b) * (kv / 3 ^ b % 3) =
      ∑ b ∈ Finset.range D, (T.entry a b % 3).toNat * (kv / 3 ^ b % 3) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    have hab : (a + 1) * D ≤ D * D := Nat.mul_le_mul_right _ ha
    have hs : (a + 1) * D = a * D + D := Nat.succ_mul _ _
    obtain ⟨h₁, h₂⟩ := rowcol_div_mod (a := a) hb
    rw [Nat.add_assoc, hm _ (by omega), h₁, h₂]
  rw [hrow]

/-- **The permutation of a matrix modulo 3** (refines `permOf3`). With an integer table at `pt`
below the frontier `f` (`IntTableAt`) whose `d × d` entries are those of `g ∈ GL_d(ℤ)` and have
at most `L` digits, the radix in `beta`, and `f + alloc d` fitting a word, the program writes
`permOf3 g`, the permutation of `Fin (3^d)` by which `g` acts on the residue vectors modulo `3`
(numbered by `res3Equiv`), at `f`, leaves `f` in `res` and advances the frontier past `d² + d`
scratch cells after it, within `time d L = 3^d (10 d² + 18 d + 15) + d² (8 L + 18) + 4 d + 22`
instructions. Memory below `f` and the registers `pt`, `beta` are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {dim : ℕ} {T : Cslib.LinearAlgebra.IntTable}
    {g : GL (Fin dim) ℤ} {f L : ℕ} (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hT : IntTableAt w x.mem (x.regs pt) T f) (hrows : T.numRows = dim)
    (hcols : T.numCols = dim) (hg : ∀ i j : Fin dim, T.entry i j = g.1 i j)
    (hL : ∀ i < dim, ∀ j < dim, digitLen w (T.entry i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim)) :
    ∃ y, ExecWithin w program x y (time dim L) ∧ y.regs res = f ∧
      PermAt w y.mem f (Algorithm.permOf3 g) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc dim ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pt = x.regs pt ∧ y.regs beta = radix w := by
  have hal : alloc dim = 3 ^ dim + dim * dim + dim + 8 := rfl
  have hp3 : 0 < 3 ^ dim := by positivity
  have hfit' : Fits w (f + (3 ^ dim + dim * dim + dim + 8)) := by rw [← hal]; exact hfit
  have hw4 : 4 ≤ w := by
    by_contra h
    have h8 : 2 ^ w ≤ 8 :=
      calc 2 ^ w ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 8 := by norm_num
    have h8' := hfit'
    unfold Fits at h8'
    omega
  obtain ⟨-, hTf, hTr, -, hTe⟩ := hT
  rw [hrows] at hTf hTr hTe
  rw [hcols] at hTf hTe
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hPT] at hTf hTr hTe
  have h8 := fits_eight hw4
  have h1 : Fits w 1 := h8.of_le (by norm_num)
  have h2 : Fits w 2 := h8.of_le (by norm_num)
  have h3 : Fits w 3 := h8.of_le (by norm_num)
  have hdd : Fits w (dim * dim) := hfit'.of_le (by omega)
  have hf3 : Fits w (3 ^ dim) := hfit'.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit'.of_le (by omega)
  have hfred : Fits w (f + 1 + 3 ^ dim) := hfit'.of_le (by omega)
  have hfdig : Fits w (f + 1 + 3 ^ dim + dim * dim) := hfit'.of_le (by omega)
  have hfend : Fits w (f + 1 + 3 ^ dim + dim * dim + dim) := hfit'.of_le (by omega)
  have hfpt : Fits w (PT + 2) := hfit'.of_le (by omega)
  unfold program time
  wram_exec [hf, hPT, hTr]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁i : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hP1 : Pow3Inv dim x.mem (y₁.regs i) y₁ := by
    rw [hy₁i]
    subst hy₁
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp; simp⟩
  obtain ⟨y₂, hy₂, ⟨-, -, -, hy₂m, hy₂p⟩, -⟩ := ExecWithin.loop_count (index := i) (limit := d)
    (body := pow3Body) (Pow3Inv dim x.mem) (fun y hy => hy.1) (pow3_step hf3) (by omega) hP1
  have a₁ : y₂.regs res = f := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp
  have a₂ : y₂.regs one = 1 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp
  have a₃ : y₂.regs dd = dim * dim := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp
  have a₄ : y₂.regs pt = PT := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hPT]
  have a₅ : y₂.regs two = 2 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp
  have a₆ : y₂.regs beta = radix w := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hbeta]
  have a₇ : y₂.regs three = 3 := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp
  have a₈ : y₂.regs d = dim := by
    rw [hy₂.regs_eq (by decide)]
    subst hy₁
    wram_simp [hPT, hTr]
  rw [hy₁i] at hy₂
  subst hy₁
  refine WP.of_execWithin hy₂ ?_
  wram_exec [a₁, hy₂p, a₂, a₃, a₄, a₅]
  refine WP.name fun y₃ hy₃ => ?_
  -- the reduction
  set RED := f + 1 + 3 ^ dim with hRED
  have hy₃idx : y₃.regs idx = 0 := by subst hy₃; wram_simp
  have hm₀ : y₃.mem = Function.update y₂.mem f (3 ^ dim) := by subst hy₃; rfl
  have hm₀x : ∀ c < f, y₃.mem c = x.mem c := fun c hc => by
    rw [hm₀, Function.update_of_ne (by omega), hy₂m]
  have hTe' : ∀ e < dim * dim, IntAt w y₃.mem (y₃.mem (PT + 2 + e)) (T.entry (e / dim) (e % dim)) f := by
    intro e he
    have hD : 0 < dim := by
      rcases Nat.eq_zero_or_pos dim with h0 | h0
      · subst h0
        simp at he
      · exact h0
    have hidx : e / dim * dim + e % dim = e := Nat.div_add_mod' e dim
    have hi : e / dim < dim := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)
    have hj : e % dim < dim := Nat.mod_lt _ hD
    have hIA := hTe (e / dim) hi (e % dim) hj
    rw [hidx] at hIA
    rw [hm₀x _ (by omega)]
    exact hIA.mono_mem hm₀x
  have hL' : ∀ e < dim * dim, digitLen w (T.entry (e / dim) (e % dim)).natAbs ≤ L := by
    intro e he
    have hD : 0 < dim := by
      rcases Nat.eq_zero_or_pos dim with h0 | h0
      · subst h0
        simp at he
      · exact h0
    exact hL _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)) _ (Nat.mod_lt _ hD)
  have hR0 : RedInv w y₃.mem T dim PT RED (y₃.regs idx) y₃ := by
    rw [hy₃idx]
    subst hy₃
    exact ⟨by wram_simp, by wram_simp, by wram_simp [a₃], by wram_simp [a₆], by wram_simp [a₂],
      by wram_simp [a₇], fun e he => absurd he (Nat.not_lt_zero e), fun c _ => rfl⟩
  obtain ⟨y₄, hy₄, ⟨-, -, -, -, -, -, hred₄, hrest₄⟩, -⟩ := ExecWithin.loop_count (index := idx)
    (limit := dd) (body := redBody) (RedInv w y₃.mem T dim PT RED) (fun y hy => hy.2.2.1)
    (red_step hw4 hTe' hL' (by omega) (by omega) (hfit.of_le (by omega))) (by omega) hR0
  have b₁ : y₄.regs res = f := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₁]
  have b₂ : y₄.regs pt = PT := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₄]
  have b₃ : y₄.regs beta = radix w := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₆]
  have b₄ : y₄.regs f1 = f + 1 := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₁]
  have b₅ : y₄.regs red = RED := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₁, hy₂p]
  have b₆ : y₄.regs dig = RED + dim * dim := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₁, hy₂p, a₃]
  have b₇ : y₄.regs d = dim := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₈]
  have b₈ : y₄.regs three = 3 := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₇]
  have b₉ : y₄.regs one = 1 := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [a₂]
  have b₁₀ : y₄.regs p3 = 3 ^ dim := by
    rw [hy₄.regs_eq (by decide)]
    subst hy₃
    wram_simp [hy₂p]
  rw [hy₃idx, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  wram_exec
  refine WP.name fun y₅ hy₅ => ?_
  -- the images
  have hy₅k : y₅.regs k = 0 := by subst hy₅; wram_simp
  have hM0 : MainInv y₄.mem dim (f + 1) RED (RED + dim * dim) (3 ^ dim) (y₅.regs k) y₅ := by
    rw [hy₅k]
    subst hy₅
    exact ⟨by wram_simp [b₄], by wram_simp [b₅], by wram_simp [b₆], by wram_simp [b₇],
      by wram_simp [b₈], by wram_simp [b₉], by wram_simp [b₁₀],
      fun e he => absurd he (Nat.not_lt_zero e), fun c _ => rfl⟩
  have hA : ∀ e < dim * dim, y₄.mem (RED + e) < 3 := fun e he => by
    rw [hred₄ e he]
    omega
  obtain ⟨y₆, hy₆, ⟨-, -, -, -, -, -, -, himg, hkeep₆⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := p3) (body := mainBody) (MainInv y₄.mem dim (f + 1) RED (RED + dim * dim) (3 ^ dim))
    (fun y hy => hy.2.2.2.2.2.2.1) (main_step hw4 rfl rfl hA (hfit.of_le (by omega)))
    (by omega) hM0
  have c₁ : y₆.regs res = f := by
    rw [hy₆.regs_eq (by decide)]
    subst hy₅
    wram_simp [b₁]
  have c₂ : y₆.regs pt = PT := by
    rw [hy₆.regs_eq (by decide)]
    subst hy₅
    wram_simp [b₂]
  have c₃ : y₆.regs beta = radix w := by
    rw [hy₆.regs_eq (by decide)]
    subst hy₅
    wram_simp [b₃]
  have c₄ : y₆.regs dig = RED + dim * dim := by
    rw [hy₆.regs_eq (by decide)]
    subst hy₅
    wram_simp [b₆]
  have c₅ : y₆.regs d = dim := by
    rw [hy₆.regs_eq (by decide)]
    subst hy₅
    wram_simp [b₇]
  have hm₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  rw [hy₅k, Nat.sub_zero] at hy₆
  subst hy₅
  refine WP.of_execWithin hy₆ ?_
  wram_exec [c₄, c₅]
  refine ⟨by wram_simp [c₁], ?_, by wram_simp; omega, fun c hc => ?_, by wram_simp [c₂, hPT],
    by wram_simp [c₃]⟩
  · wram_simp
    refine ⟨by omega, ?_, fun e => ?_⟩
    · rw [hkeep₆ f (Or.inl (by omega)), hrest₄ f (by omega), hm₀, Function.update_self]
    · rw [himg e e.2, imageNum_eq hred₄, ← permOf3_val_eq g hg e e.2]
  · wram_simp
    rw [hkeep₆ c (Or.inl (by omega)), hrest₄ c (by omega), hm₀x c hc]

/-- **The permutation of a matrix modulo 3 on renamed registers.** `PermOf3W.exec` for the program
run on the registers chosen by an injective `gr`; the registers outside the image of `gr` keep
their contents. -/
theorem exec_rename {r w : ℕ} (gr : Fin 32 → Fin r) (hgr : gr.Injective) (x : Data r) {dim : ℕ}
    {T : Cslib.LinearAlgebra.IntTable} {g : GL (Fin dim) ℤ} {f L : ℕ}
    (hbeta : x.regs (gr beta) = radix w) (hf : x.regs (gr frontier) = f)
    (hT : IntTableAt w x.mem (x.regs (gr pt)) T f) (hrows : T.numRows = dim)
    (hcols : T.numCols = dim) (hg : ∀ i j : Fin dim, T.entry i j = g.1 i j)
    (hL : ∀ i < dim, ∀ j < dim, digitLen w (T.entry i j).natAbs ≤ L)
    (hfit : Fits w (f + alloc dim)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time dim L) ∧ y.regs (gr res) = f ∧
      PermAt w y.mem f (Algorithm.permOf3 g) (y.regs (gr frontier)) ∧
      y.regs (gr frontier) ≤ f + alloc dim ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (gr pt) = x.regs (gr pt) ∧ y.regs (gr beta) = radix w ∧
      ∀ u, (∀ u', gr u' ≠ u) → y.regs u = x.regs u := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hbeta hf hT hrows hcols hg hL hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end PermOf3W

end SingleExponentialLIP.WordRAM
