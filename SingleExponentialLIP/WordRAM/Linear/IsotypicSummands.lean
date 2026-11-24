import SingleExponentialLIP.WordRAM.Linear.Isotypic
import SingleExponentialLIP.WordRAM.Shell.Dichotomy

/-!
# The isotypic summands of Lemma 15 on the word RAM: kernels, evaluation and summands

Lemma 15 of the paper (*isotypic summands*) computes the rational isotypic summands of `ℚ^d` for
`ℚ[gens]` as the kernels `ker fᵢ(z)` of the irreducible factors `fᵢ` of the minimal polynomial of a
generator `z` of the center, and the sum of the summands indexed by `I` as the kernel of
`Π_{i ∈ I} fᵢ(z)` (Level F: `Algorithm/Isotypic.lean`). This file implements on the word RAM the
Level-F functions acting on a matrix `z` and a list `L` of integer coefficient lists (for
`L = minpolyFactors F z`, the factors returned by the cited oracle): `kerBasis`, `evalZ`,
`summandBasesAt` and `summandSumBasisAt`, refining them exactly (same outputs, same orders). The
generator of the center, the integer minimal polynomial, the factoring call and the assembly of
`isotypicBases`/`isotypicSumBasis` are in `Linear/IsotypicSummands2.lean`. No numbered statement of
the paper is proved here beyond these refinements.

## Level F

* `IsoSum.tabOf`, `IsoSum.kerBasis_eq`: `kerBasis A` is `IsoKer.vecs` of the table of `A` (by
  definition).
* `IsoSum.flat_evalZ`: `flatEquiv d (evalZ f z) = Σⱼ fⱼ • flatEquiv d (zʲ)`.
* `IsoSum.flagList`, `sumMat`, `summandSumBasisAt_eq`, `partProd`, `partProd_succ`,
  `partProd_length`, `isWord_partProd`: the product of `summandSumBasisAt` as a left fold over the
  selected indices; its partial products are words in the matrices `fᵢ(z)`.
* `IsoSum.chainAt_congr`, `intListAt_mono`, `intListListAt_mono`: congruence and frame helpers.

## Programs

* `IsoMatTabW` (12 registers): the table `tabOf A` of a flattened matrix (a pointer copy).
* `IsoKerBasisW` (134 registers): `kerBasis A` (`IsoMatTabW`, then `IsoKerW`).
* `IsoPowListW` (121 registers): the list `z^0, …, z^{n-1}` (`IsoIdW`, `IsoAppendW`,
  `IsoMatMulW`).
* `IsoIntsToRatsW` (12 registers): an integer list (`IntListAt`) as a vector of rationals, without
  arithmetic (the numerators are the integers of the list, the denominators one block `1`).
* `IsoEvalZW` (131 registers): `evalZ l z` (`IsoPowListW`, `IsoIntsToRatsW`, `LinComb`).
* `IsoSummandsW` (148 registers): `L.map fun f => kerBasis (evalZ f z)` (`summandBasesAt` for
  `L = minpolyFactors F z`) as a `DichotomyW.VecListListAt`, built append-only: a chain of nodes,
  then the array (`DichotomyW.ChainToArray`); no cell is reserved before a sub-call.
* `IsoSumBasisW` (149 registers): `kerBasis (sumMat L z I)` (`summandSumBasisAt`), the selection
  `I` given as word flags (`WordsAt` of `flagList L I`).

All routines follow the allocation discipline of `docs/BIGNUM_BRIEF.md` (no write below the initial
frontier, every read cell written) and come with `exec` and `exec_rename`.

## Costs

With `β = 2 (b + 1)` for numerators and denominators at most `2 ^ b`:
`IsoMatTabW.time d = 7 d² + 20`, `alloc d = d² + 2`;
`IsoKerBasisW.time d b = IsoMatTabW.time d + IsoKerW.time d d b + 20`, `alloc` the sum;
`IsoPowListW.time d n b = IsoIdW.time d + n (growTime d n b + 2) + 30` with
`growTime d n b = IsoAppendW.time n + IsoMatMulW.time d β β + 16`, `IsoPowListW.alloc d n b =
IsoIdW.alloc d + 2 + n (IsoAppendW.alloc n + IsoMatMulW.alloc d β β)`;
`IsoIntsToRatsW.time n = 14 n + 20`, `alloc n = 3 n + 3`;
`IsoEvalZW.time d n b = IsoPowListW.time d n b + IsoIntsToRatsW.time n + LinComb.time (d²) n β β +
30` (`alloc` the sum of the three allocations);
`IsoSummandsW.time d m n b bE = m (bodyTime d n b bE + 2) + ChainToArray.time m + 20` with
`bodyTime d n b bE = IsoEvalZW.time d n b + IsoKerBasisW.time d bE + 30`, `alloc d m n b bE =
m (IsoEvalZW.alloc d n b + IsoKerBasisW.alloc d bE + 2) + m + 2` (`m` factors of at most `n`
coefficients, matrices `fᵢ(z)` bounded by `2 ^ bE`);
`IsoSumBasisW.time d m n b bP = IsoIdW.time d + m (mulTime d n b bP + 8) + IsoKerBasisW.time d bP +
30` with `mulTime d n b bP = IsoEvalZW.time d n b + IsoMatMulW.time d βP βP + 20`,
`βP = 2 (bP + 1)`, `bP = wordBits d DE NE m` for matrices `fᵢ(z)` scaled by `DE` with numerators at
most `NE` (`IsoAlg.Scaled`). The monotonicity lemmas used for factors of different lengths are in
`IsoSumMono`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open Algorithm.Isotypic

/-! ### Level F: kernels and polynomial evaluation -/

namespace IsoSum

variable {d : ℕ}

/-- The rational table of a square matrix (`IsoMat.tab` of its rows). -/
abbrev tabOf (A : Mat d) : RatTable := IsoMat.tab (fun i j => A i j)

/-- The entries of `tabOf A`. -/
theorem tabOf_entry (A : Mat d) {i j : ℕ} (hi : i < d) (hj : j < d) :
    (tabOf A).entry i j = A ⟨i, hi⟩ ⟨j, hj⟩ :=
  IsoMat.tab_entry (fun i j => A i j) hi hj

/-- **`kerBasis` through the table of the matrix** (by definition). -/
theorem kerBasis_eq (A : Mat d) : kerBasis A = IsoKer.vecs (tabOf A) := rfl

/-- **`evalZ` as a linear combination of the flattened powers.** -/
theorem flat_evalZ (f : List ℤ) (z : Mat d) :
    flatEquiv d (evalZ f z) =
      ∑ j : Fin f.length, ((f[j] : ℤ) : ℚ) • IsoMinpoly.pows z f.length j := by
  rw [evalZ, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

/-- Raising the bound keeps a list of integers valid. -/
theorem intListAt_mono {w : ℕ} {m : ℕ → ℕ} {p f f' : ℕ} {l : List ℤ}
    (h : IntListAt w m p l f) (hf : f ≤ f') : IntListAt w m p l f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- Raising the bound keeps a list of integer lists valid. -/
theorem intListListAt_mono {w : ℕ} {m : ℕ → ℕ} {p f f' : ℕ} {L : List (List ℤ)}
    (h : IntListListAt w m p L f) (hf : f ≤ f') : IntListListAt w m p L f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => intListAt_mono (h.2.2 i hi) hf⟩

end IsoSum

/-! ### The table of a flattened matrix -/

namespace IsoMatTabW

/-- The address of the flattened matrix (`VecAt`; preserved). -/
abbrev pa : Fin 12 := 0
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- The result: the address of the table, the initial frontier. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- Constant two. -/
abbrev two : Fin 12 := 5
/-- The number `d * d` of entries. -/
abbrev len : Fin 12 := 6
/-- The entry `e`. -/
abbrev e : Fin 12 := 7
/-- Scratch. -/
abbrev s : Fin 12 := 8
/-- Scratch. -/
abbrev t : Fin 12 := 9
/-- `pa + 1`: the first pointer cell of the matrix. -/
abbrev src : Fin 12 := 10
/-- `res + 2`: the first pointer cell of the table. -/
abbrev dst : Fin 12 := 11

/-- Copy the pointer of the entry `e`. -/
def body : Code .standard 12 := ram[ s ← src + e; s ← *s; t ← dst + e; *t ← s; e ← e + one ]

/-- **The table of a flattened matrix**: the header `d, d` at the frontier, then a copy of the
`d * d` entry pointers (row-major, as in the flattened vector). -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; res ← frontier; *res ← dd; t ← res + one; *t ← dd; len ← dd * dd;
  src ← pa + one; dst ← res + two; frontier ← dst + len; e ← #0;
  while e < len do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (d : ℕ) : ℕ := 7 * (d * d) + 20

/-- The cells allocated: the header and the entry pointers. -/
def alloc (d : ℕ) : ℕ := d * d + 2

/-- The invariant after `e₀` entries. -/
def Inv (x : Data 12) (pA d f : ℕ) (e₀ : ℕ) (y : Data 12) : Prop :=
  y.regs pa = pA ∧ y.regs dd = d ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs len = d * d ∧
    y.regs src = pA + 1 ∧ y.regs dst = f + 2 ∧ y.regs frontier = f + 2 + d * d ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = d ∧ y.mem (f + 1) = d ∧
    ∀ e' < e₀, y.mem (f + 2 + e') = x.mem (pA + 1 + e')

/-- **One entry.** -/
theorem body_step {w : ℕ} {x : Data 12} {pA d f : ℕ} (hpA : pA + d * d < f)
    (hfit : Fits w (f + alloc d)) (y : Data 12)
    (hy : Inv x pA d f (y.regs e) y) (hlt : y.regs e < d * d) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv x pA d f (y.regs e + 1) z ∧
      z.regs e = y.regs e + 1 := by
  obtain ⟨e₀, he⟩ : ∃ v, y.regs e = v := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hpa, hdd, hres, hone, hlen, hsrc, hdst, hfr, hmem, hm0, hm1, hcells⟩ := hy
  have hal : alloc d = d * d + 2 := rfl
  have hf1 : Fits w (pA + 1 + e₀) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2 + e₀) := hfit.of_le (by omega)
  have hf3 : Fits w (e₀ + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pA + 1 + e₀) = x.mem (pA + 1 + e₀) := hmem _ (by omega)
  unfold body
  wram_exec [he, hsrc, hrd, hdst, hone]
  refine ⟨⟨by wram_simp [hpa], by wram_simp [hdd], by wram_simp [hres], by wram_simp [hone],
    by wram_simp [hlen], by wram_simp [hsrc], by wram_simp [hdst], by wram_simp [hfr],
    fun c hc => ?_, ?_, ?_, fun e' he' => ?_⟩, by wram_simp⟩
  · wram_simp; exact hmem c hc
  · wram_simp; exact hm0
  · wram_simp; exact hm1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he'' | he''
    · wram_simp; exact hcells e' he''
    · subst he''; wram_simp

/-- **The table of a flattened matrix.** For a `d × d` matrix `A` flattened (`VecAt` of
`flatEquiv d A`) at `pa` below the frontier `f`, `d` in `dd` and `f + alloc d` fitting a word, the
program writes the table `IsoMat.tab A` (`RatTableAt`; the entries are shared with `A`) at `f`,
leaves `f` in `res` and sets the frontier to `f + alloc d`, within `time d` instructions. Memory
below `f`, `pa` and `dd` are unchanged. -/
theorem exec {w : ℕ} (x : Data 12) {d : ℕ} {A : Mat d} {f : ℕ}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d)
    (hA : VecAt w x.mem (x.regs pa) (flatEquiv d A) f) (hfit : Fits w (f + alloc d)) :
    ∃ y, ExecWithin w program x y (time d) ∧ y.regs res = f ∧
      RatTableAt w y.mem f (IsoSum.tabOf A) (y.regs frontier) ∧
      y.regs frontier = f + alloc d ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs dd = d := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hpA] at hA ⊢
  obtain ⟨hp1, hpn, hpV⟩ := hA
  have hal : alloc d = d * d + 2 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfd : Fits w (f + 2 + d * d) := hfit.of_le (by omega)
  have hpa1 : Fits w (pA + 1) := hfit.of_le (by omega)
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hdd, hpA]
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x pA d f (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    refine ⟨by wram_simp [hpA], by wram_simp [hdd], by wram_simp [hf], by wram_simp,
      by wram_simp [hdd], by wram_simp [hpA], by wram_simp [hf], by wram_simp [hf, hdd],
      fun c hc => ?_, ?_, ?_, fun e' he' => absurd he' (by omega)⟩
    · wram_simp [hf]
    · wram_simp [hf, hdd]
    · wram_simp [hf, hdd]
  obtain ⟨y₂, hy₂, ⟨hpa₂, hdd₂, hres₂, -, -, -, -, hfr₂, hmem₂, hm₂, hk₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := e) (limit := len) (body := body) (Inv x pA d f)
      (fun y hy => hy.2.2.2.2.1) (body_step (by omega) hfit)
      (by rw [he₁]; exact Nat.zero_le _) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ?_, by rw [hfr₂, hal]; omega,
    hmem₂, by rw [hpa₂], hdd₂⟩
  rw [hfr₂]
  refine ⟨IsoMat.wellFormed_tab _, by simp [IsoMat.tab], by simpa [IsoMat.tab] using hm₂,
    by simpa [IsoMat.tab] using hk₂, fun i' hi j' hj => ?_⟩
  simp only [IsoMat.tab] at hi hj
  have hij : i' * d + j' < d * d := IsoMat.idx_lt_sq (d := d) ⟨i', hi⟩ ⟨j', hj⟩
  rw [show (IsoSum.tabOf A).numCols = d from rfl, hcells₂ _ hij, IsoSum.tabOf_entry A hi hj]
  have hV := hpV ⟨i' * d + j', hij⟩
  rw [IsoMat.flat_apply A ⟨i', hi⟩ ⟨j', hj⟩] at hV
  exact (hV.mono_mem fun c hc => (hmem₂ c hc).symm ▸ rfl).mono (by omega)

/-- **The table of a flattened matrix on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (x : Data r) {d : ℕ}
    {A : Mat d} {f : ℕ} (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hA : VecAt w x.mem (x.regs (g pa)) (flatEquiv d A) f) (hfit : Fits w (f + alloc d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d) ∧ y.regs (g res) = f ∧
      RatTableAt w y.mem f (IsoSum.tabOf A) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc d ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hdd hA hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end IsoMatTabW

/-! ### The kernel basis of a flattened matrix -/

namespace IsoKerBasisW

/-- The matrix of `IsoMatTabW` (bank register `IsoMatTabW.pa`). -/
abbrev mtPa : Fin 134 := 0
/-- The dimension of `IsoMatTabW` (bank register `IsoMatTabW.dd`). -/
abbrev mtDd : Fin 134 := 1
/-- The frontier of `IsoMatTabW` (bank register `IsoMatTabW.frontier`). -/
abbrev mtFrontier : Fin 134 := 2
/-- The result of `IsoMatTabW` (bank register `IsoMatTabW.res`). -/
abbrev mtRes : Fin 134 := 3
/-- The table of `IsoKerW` (bank register `IsoKerW.pm`). -/
abbrev kwPm : Fin 134 := 120
/-- The radix of `IsoKerW` (bank register `IsoKerW.beta`). -/
abbrev kwBeta : Fin 134 := 121
/-- The half width of `IsoKerW` (bank register `IsoKerW.half`). -/
abbrev kwHalf : Fin 134 := 122
/-- The frontier of `IsoKerW` (bank register `IsoKerW.frontier`). -/
abbrev kwFrontier : Fin 134 := 123
/-- The result of `IsoKerW` (bank register `IsoKerW.res`). -/
abbrev kwRes : Fin 134 := 124
/-- The address of the flattened matrix (preserved). -/
abbrev pa : Fin 134 := 126
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 134 := 127
/-- The radix (preserved). -/
abbrev beta : Fin 134 := 128
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 134 := 129
/-- The frontier. -/
abbrev frontier : Fin 134 := 130
/-- The result: the address of the list of kernel vectors. -/
abbrev res : Fin 134 := 131
/-- The address of the table. -/
abbrev ptab : Fin 134 := 132

/-- **The kernel basis** `kerBasis A` of a flattened matrix: its table (`IsoMatTabW`), then the
kernel basis of the table (`IsoKerW`), both in the bank `0, …, 125`. -/
def program : Code .standard 134 := ram[
  mtPa ← pa; mtDd ← dd; mtFrontier ← frontier;
  ⟪IsoMatTabW.program.rename (natBank (by norm_num))⟫;
  ptab ← mtRes; frontier ← mtFrontier;
  kwPm ← ptab; kwBeta ← beta; kwHalf ← half; kwFrontier ← frontier;
  ⟪IsoKerW.program.rename (natBank (by norm_num))⟫;
  res ← kwRes; frontier ← kwFrontier ]

/-- The instruction bound, for numerators and denominators at most `2 ^ b`. -/
def time (d b : ℕ) : ℕ := IsoMatTabW.time d + IsoKerW.time d d b + 20

/-- The cells allocated at the frontier. -/
def alloc (d b : ℕ) : ℕ := IsoMatTabW.alloc d + IsoKerW.alloc d d b

/-- **The kernel basis of a matrix on the word RAM (Lemma 15, `kerBasis`).** For a `d × d`
matrix `A` flattened at `pa` below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in
`half`, numerators and denominators of the entries at most `2 ^ b`, and `f + alloc d b` fitting a
word, the program writes the list `kerBasis A` (`VecListAt`, the same vectors in the same order)
at the address in `res`, at or above `f`, within `time d b` instructions. Memory below `f`, the
radix, `half`, `pa` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 134) {d : ℕ} {A : Mat d} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hA : VecAt w x.mem (x.regs pa) (flatEquiv d A) f)
    (hb : ∀ i j, (A i j).num.natAbs ≤ 2 ^ b ∧ (A i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w program x y (time d b) ∧ f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (kerBasis A).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d b ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs dd = d := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hpA] at hA ⊢
  have hal : alloc d b = IsoMatTabW.alloc d + IsoKerW.alloc d d b := rfl
  rw [hal] at hfit ⊢
  unfold time
  have htb : ∀ i < (IsoSum.tabOf A).numRows, ∀ j < (IsoSum.tabOf A).numCols,
      ((IsoSum.tabOf A).entry i j).num.natAbs ≤ 2 ^ b ∧
        ((IsoSum.tabOf A).entry i j).den ≤ 2 ^ b := by
    intro i hi j hj
    rw [IsoSum.tabOf_entry A hi hj]
    exact hb _ _
  have hfK : Fits w (f + IsoMatTabW.alloc d +
      IsoKerW.alloc (IsoSum.tabOf A).numRows (IsoSum.tabOf A).numCols b) := by
    have : f + IsoMatTabW.alloc d +
        IsoKerW.alloc (IsoSum.tabOf A).numRows (IsoSum.tabOf A).numCols b =
        f + (IsoMatTabW.alloc d + IsoKerW.alloc d d b) := by
      rw [show (IsoSum.tabOf A).numRows = d from rfl, show (IsoSum.tabOf A).numCols = d from rfl]
      ring
    rw [this]; exact hfit
  unfold program
  wram_exec [hpA, hdd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoMatTabW.exec (x₁.comap (natBank (k := 12) (n := 134) (by norm_num)))
    (A := A) (f := f)
    (by show x₁.regs mtFrontier = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs mtDd = d; subst hx₁; wram_simp [hdd])
    (by show VecAt w x₁.mem (x₁.regs mtPa) _ f; rw [em₁]; subst hx₁; wram_simp [hpA]
        exact hA)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs mtRes = f := hres₁
  have hF₁ : y₁.regs mtFrontier = f + IsoMatTabW.alloc d := hfr₁
  have hT₁' : RatTableAt w y₁.mem f (IsoSum.tabOf A) (f + IsoMatTabW.alloc d) := hF₁ ▸ hT₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 134, 126 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁β : y₁.regs beta = radix w := by rw [g₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by rw [g₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have k₁a : y₁.regs pa = pA := by rw [g₁ pa (by decide)]; subst hx₁; wram_simp [hpA]
  have k₁d : y₁.regs dd = d := by rw [g₁ dd (by decide)]; subst hx₁; wram_simp [hdd]
  wram_exec [hr₁, hF₁, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoKerW.exec hw (x₂.comap (natBank (k := 126) (n := 134) (by norm_num)))
    (M := IsoSum.tabOf A) (b := b) (f := f + IsoMatTabW.alloc d)
    (by show x₂.regs kwBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs kwHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs kwFrontier = f + IsoMatTabW.alloc d; subst hx₂; wram_simp [hF₁])
    (by show RatTableAt w x₂.mem (x₂.regs kwPm) _ _; rw [em₂]; subst hx₂; wram_simp [hr₁]
        exact hT₁')
    htb hfK)
    renamed (natBank_injective _) with y₂ ⟨⟨hlo₂R, hK₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ r, y₂.regs kwRes = r := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs kwFrontier = F := ⟨_, rfl⟩
  have hK₂' : VecListAt w y₂.mem R₂ (kerBasis A).get F₂ := hR₂ ▸ hF₂ ▸ hK₂
  have hlo₂R' : f + IsoMatTabW.alloc d ≤ R₂ := hR₂ ▸ hlo₂R
  have hlo₂' : f + IsoMatTabW.alloc d ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ f + IsoMatTabW.alloc d + IsoKerW.alloc d d b := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < f + IsoMatTabW.alloc d, y₂.mem a = y₁.mem a := fun a ha => by
    rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 134, 126 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hx₂; wram_simp [k₁h]
  have k₂a : y₂.regs pa = pA := by rw [g₂ pa (by decide)]; subst hx₂; wram_simp [k₁a]
  have k₂d : y₂.regs dd = d := by rw [g₂ dd (by decide)]; subst hx₂; wram_simp [k₁d]
  have htT : IsoKerW.time (IsoSum.tabOf A).numRows (IsoSum.tabOf A).numCols b =
      IsoKerW.time d d b := rfl
  have haT : IsoKerW.alloc (IsoSum.tabOf A).numRows (IsoSum.tabOf A).numCols b =
      IsoKerW.alloc d d b := rfl
  wram_exec [hR₂, hF₂]
  refine ⟨by wram_simp; omega, by wram_simp; exact hK₂', by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, by wram_simp [k₂β], by wram_simp [k₂h],
    by wram_simp [k₂a], by wram_simp [k₂d]⟩
  wram_simp
  rw [hm₂ a (by omega), hm₁ a ha]

/-- **The kernel basis on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 134 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {A : Mat d} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hA : VecAt w x.mem (x.regs (g pa)) (flatEquiv d A) f)
    (hb : ∀ i j, (A i j).num.natAbs ≤ 2 ^ b ∧ (A i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d b) ∧ f ≤ y.regs (g res) ∧
      VecListAt w y.mem (y.regs (g res)) (kerBasis A).get (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g dd) = d ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hA hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end IsoKerBasisW

/-! ### The list of the powers of a matrix -/

namespace IsoPowListW

/-- The dimension of `IsoIdW` (bank register `IsoIdW.dd`). -/
abbrev idDd : Fin 121 := 0
/-- The frontier of `IsoIdW` (bank register `IsoIdW.frontier`). -/
abbrev idFrontier : Fin 121 := 1
/-- The result of `IsoIdW` (bank register `IsoIdW.res`). -/
abbrev idRes : Fin 121 := 2
/-- The list of `IsoAppendW` (bank register `IsoAppendW.pl`). -/
abbrev apPl : Fin 121 := 0
/-- The vector of `IsoAppendW` (bank register `IsoAppendW.pv`). -/
abbrev apPv : Fin 121 := 1
/-- The frontier of `IsoAppendW` (bank register `IsoAppendW.frontier`). -/
abbrev apFrontier : Fin 121 := 2
/-- The result of `IsoAppendW` (bank register `IsoAppendW.res`). -/
abbrev apRes : Fin 121 := 3
/-- The first factor of `IsoMatMulW` (bank register `IsoMatMulW.pa`). -/
abbrev mmPa : Fin 121 := 90
/-- The second factor of `IsoMatMulW` (bank register `IsoMatMulW.pb`). -/
abbrev mmPb : Fin 121 := 91
/-- The dimension of `IsoMatMulW` (bank register `IsoMatMulW.dd`). -/
abbrev mmDd : Fin 121 := 92
/-- The radix of `IsoMatMulW` (bank register `IsoMatMulW.beta`). -/
abbrev mmBeta : Fin 121 := 93
/-- The half width of `IsoMatMulW` (bank register `IsoMatMulW.half`). -/
abbrev mmHalf : Fin 121 := 94
/-- The frontier of `IsoMatMulW` (bank register `IsoMatMulW.frontier`). -/
abbrev mmFrontier : Fin 121 := 95
/-- The result of `IsoMatMulW` (bank register `IsoMatMulW.res`). -/
abbrev mmRes : Fin 121 := 96
/-- The address of the flattened matrix `z` (preserved). -/
abbrev pz : Fin 121 := 107
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 121 := 108
/-- The number `n` of powers (preserved). -/
abbrev nn : Fin 121 := 109
/-- The radix (preserved). -/
abbrev beta : Fin 121 := 110
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 121 := 111
/-- The frontier. -/
abbrev frontier : Fin 121 := 112
/-- The result: the address of the list of powers. -/
abbrev res : Fin 121 := 113
/-- The number `k` of powers listed so far. -/
abbrev kk : Fin 121 := 114
/-- The address of the list of the powers below `k`. -/
abbrev plist : Fin 121 := 115
/-- The address of `z^k`. -/
abbrev pcur : Fin 121 := 116
/-- Constant one. -/
abbrev one : Fin 121 := 117
/-- Constant zero. -/
abbrev zero : Fin 121 := 118
/-- Scratch. -/
abbrev t : Fin 121 := 119
/-- Scratch. -/
abbrev s : Fin 121 := 120

/-- The identity `z^0` (`IsoIdW`), the empty list of powers, and the counter. -/
def init : Code .standard 121 := ram[
  one ← #1; zero ← #0;
  idDd ← dd; idFrontier ← frontier;
  ⟪IsoIdW.program.rename (natBank (by norm_num))⟫;
  pcur ← idRes; frontier ← idFrontier;
  plist ← frontier; *plist ← zero; t ← plist + one; s ← dd * dd; *t ← s; t ← t + one;
  frontier ← t; kk ← #0 ]

/-- Append `z^k` to the powers (`IsoAppendW`) and compute `z^{k+1}` (`IsoMatMulW`). -/
def grow : Code .standard 121 := ram[
  apPl ← plist; apPv ← pcur; apFrontier ← frontier;
  ⟪IsoAppendW.program.rename (natBank (by norm_num))⟫;
  plist ← apRes; frontier ← apFrontier;
  mmPa ← pcur; mmPb ← pz; mmDd ← dd; mmBeta ← beta; mmHalf ← half; mmFrontier ← frontier;
  ⟪IsoMatMulW.program.rename (natBank (by norm_num))⟫;
  pcur ← mmRes; frontier ← mmFrontier; kk ← kk + one ]

/-- **The list of the powers** `z^0, …, z^{n-1}` of a flattened matrix. -/
def program : Code .standard 121 := ram[ ⟪init⟫; while kk < nn do [ ⟪grow⟫ ]; res ← plist ]

/-- The instruction bound of one round, for powers with numerators and denominators at most
`2 ^ b`. -/
def growTime (d n b : ℕ) : ℕ :=
  IsoAppendW.time n + IsoMatMulW.time d (2 * (b + 1)) (2 * (b + 1)) + 16

/-- The cells allocated by one round. -/
def growAlloc (d n b : ℕ) : ℕ := IsoAppendW.alloc n + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1))

/-- The instruction bound. -/
def time (d n b : ℕ) : ℕ := IsoIdW.time d + n * (growTime d n b + 2) + 30

/-- The cells allocated at the frontier. -/
def alloc (d n b : ℕ) : ℕ := IsoIdW.alloc d + 2 + n * growAlloc d n b

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 121} (hq : 107 ≤ q.val) :
    q ≠ idDd ∧ q ≠ idFrontier ∧ q ≠ apPl ∧ q ≠ apPv ∧ q ≠ apFrontier ∧ q ≠ mmPa ∧ q ≠ mmPb ∧
      q ≠ mmDd ∧ q ≠ mmBeta ∧ q ≠ mmHalf ∧ q ≠ mmFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by `init`. -/
def initRegs : List (Fin 121) := [one, zero, pcur, frontier, plist, t, s, kk]

set_option maxHeartbeats 1000000 in
/-- **The start**: `z^0 = 1` (`IsoIdW`), the empty list of powers, and the counter. -/
theorem init_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 121) {d f : ℕ} {z : Mat d}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hfit : Fits w (f + (IsoIdW.alloc d + 2))) :
    ∃ y, ExecWithin w init x y (IsoIdW.time d + 20) ∧
      VecListAt w y.mem (y.regs plist) (IsoMinpoly.pows z 0) (y.regs frontier) ∧
      VecAt w y.mem (y.regs pcur) (flatEquiv d (z ^ 0)) (y.regs frontier) ∧
      y.regs frontier = f + (IsoIdW.alloc d + 2) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs kk = 0 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs plist = f + IsoIdW.alloc d ∧
      ∀ q : Fin 121, 107 ≤ q.val → q ∉ initRegs → y.regs q = x.regs q := by
  have hal : IsoIdW.alloc d = d * d + 12 := rfl
  have hdsq := Nat.le_mul_self d
  have h1f : Fits w 1 := hfit.of_le (by omega)
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  unfold init
  wram_exec [hdd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoIdW.exec hw (x₁.comap (natBank (k := 14) (n := 121) (by norm_num))) (d := d)
    (F := f) (by show x₁.regs idDd = d; subst hx₁; wram_simp [hdd])
    (by show x₁.regs idFrontier = f; subst hx₁; wram_simp [hf]) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hr₁ : y₁.regs idRes = f + 11 := hres₁
  have hF₁ : y₁.regs idFrontier = f + (d * d + 12) := by rw [← hal]; exact hfr₁
  have hV₁' : VecAbove w y₁.mem (f + 11) (flatEquiv d (1 : Mat d)) f (f + (d * d + 12)) :=
    hF₁ ▸ hV₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 121, 14 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 121, 107 ≤ q.val → q ≠ one → q ≠ zero → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨c₁, c₂, -⟩ := bank_ne hq
      rw [g₁ q (by omega)]; subst hx₁; wram_simp
  have k₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp
  have k₁zero : y₁.regs zero = 0 := by rw [g₁ zero (by decide)]; subst hx₁; wram_simp
  have k₁dd : y₁.regs dd = d := by
    rw [k₁ dd (by decide) (by decide) (by decide), hdd]
  set E₀ := f + (d * d + 12) with hE₀
  have hfE₁ : Fits w (E₀ + 1) := hfit.of_le (by omega)
  have hfE₂ : Fits w (E₀ + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hr₁, hF₁, k₁one, k₁zero, k₁dd]
  refine ⟨?_, ?_, by wram_simp; omega, fun a ha => by wram_simp; exact hm₁ a ha, by wram_simp,
    by wram_simp [k₁one], by wram_simp [k₁zero], by wram_simp; omega, fun q hq hS => ?_⟩
  · wram_simp
    exact IsoMinpoly.vecListAt_nil
      (by rw [Function.update_of_ne (by omega), Function.update_self])
      (by rw [Function.update_self]) (by omega)
  · wram_simp
    rw [pow_zero]
    exact (hV₁'.2.1.mono_mem fun a ha => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]).mono (by omega)
  · have hS' := hS
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := hS'
    wram_simp; exact k₁ q hq b₁ b₂

set_option maxHeartbeats 2000000 in
/-- **One round**: append `z^k` to the powers (`IsoAppendW`) and compute `z^{k+1}`
(`IsoMatMulW`). -/
theorem grow_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 121) {d : ℕ} {z : Mat d} {k n b F : ℕ}
    (hk : k < n) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hdd : y.regs dd = d) (hF : y.regs frontier = F) (hone : y.regs one = 1)
    (hkk : y.regs kk = k)
    (hL : VecListAt w y.mem (y.regs plist) (IsoMinpoly.pows z k) F)
    (hc : VecAt w y.mem (y.regs pcur) (flatEquiv d (z ^ k)) F)
    (hz : VecAt w y.mem (y.regs pz) (flatEquiv d z) F)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (F + (IsoAppendW.alloc k + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)))))
    (hkfit : Fits w (k + 1)) :
    ∃ y', ExecWithin w grow y y'
        (IsoAppendW.time k + IsoMatMulW.time d (2 * (b + 1)) (2 * (b + 1)) + 16) ∧
      VecListAt w y'.mem (y'.regs plist) (IsoMinpoly.pows z (k + 1)) (y'.regs frontier) ∧
      VecAt w y'.mem (y'.regs pcur) (flatEquiv d (z ^ (k + 1))) (y'.regs frontier) ∧
      y'.regs kk = k + 1 ∧ y'.regs plist = F ∧ F ≤ y'.regs frontier ∧
      y'.regs frontier ≤ F + (IsoAppendW.alloc k +
        IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1))) ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin 121, 107 ≤ q.val → q ≠ frontier → q ≠ plist → q ≠ pcur → q ≠ kk →
        y'.regs q = y.regs q := by
  obtain ⟨PL, hPL⟩ : ∃ p, y.regs plist = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y.regs pcur = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, y.regs pz = p := ⟨_, rfl⟩
  rw [hPL] at hL
  rw [hPC] at hc
  rw [hPZ] at hz
  unfold grow
  wram_exec [hPL, hPC, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IsoAppendW.exec_snoc (x₁.comap (natBank (k := 14) (n := 121) (by norm_num)))
    (V := IsoMinpoly.pows z k) (v := flatEquiv d (z ^ k)) (f := F)
    (by show x₁.regs apFrontier = F; subst hx₁; wram_simp [hF])
    (by show VecListAt w x₁.mem (x₁.regs apPl) _ F; rw [em₁]; subst hx₁; wram_simp [hPL]
        exact hL)
    (by show VecAt w x₁.mem (x₁.regs apPv) _ F; rw [em₁]; subst hx₁; wram_simp [hPC]
        exact hc)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs apRes = F := hres₁
  have hF₁ : y₁.regs apFrontier = F + IsoAppendW.alloc k := hfr₁
  have hL₁' : VecListAt w y₁.mem F (IsoMinpoly.pows z (k + 1)) (F + IsoAppendW.alloc k) := by
    have := hF₁ ▸ hL₁
    rw [IsoMinpoly.snoc_pows'] at this
    exact this
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 121, 14 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 121, 107 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    obtain ⟨-, -, c₃, c₄, c₅, -⟩ := bank_ne hq
    rw [g₁ q (by omega)]; subst hx₁; wram_simp
  set F₁ := F + IsoAppendW.alloc k with hF₁def
  wram_exec [hr₁, hF₁, k₁ pcur (by decide), hPC, k₁ pz (by decide), hPZ, k₁ dd (by decide), hdd,
    k₁ beta (by decide), hbeta, k₁ half (by decide), hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hAb := fun r s => IsoAlg.ratBits_le_of_two_pow hw (hbits k hk.le r s)
  have hBb : ∀ r s, ratBits (z r s) ≤ 2 * (b + 1) ∧ ratDigits w (z r s) ≤ 2 * (b + 1) :=
    fun r s => IsoAlg.ratBits_le_of_two_pow hw (by simpa using hbits 1 (by omega) r s)
  wram_call (IsoMatMulW.exec hw (x₂.comap (natBank (k := 107) (n := 121) (by norm_num)))
    (A := z ^ k) (B := z) (f := F₁) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₂.regs mmBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mmHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs mmFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs mmDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs mmPa) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hc.mono_mem fun a ha => hm₁ a ha).mono (by omega))
    (by show VecAt w x₂.mem (x₂.regs mmPb) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hz.mono_mem fun a ha => hm₁ a ha).mono (by omega))
    (fun r s => (hAb r s).1) (fun r s => (hAb r s).2) (fun r s => (hBb r s).1)
    (fun r s => (hBb r s).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mmRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mmFrontier = F' := ⟨_, rfl⟩
  have hV₂' : VecAbove w y₂.mem F₁ (flatEquiv d (z ^ (k + 1))) F₁ F₂ := by
    rw [pow_succ]; exact hF₂ ▸ hV₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 121, 107 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 121, 107 ≤ q.val → q ≠ plist → q ≠ frontier → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, c₆, c₇, c₈, c₉, c₁₀, c₁₁⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq
  have k₂pl : y₂.regs plist = F := by rw [g₂ plist (by decide)]; subst hx₂; wram_simp [hr₁]
  have k₂kk : y₂.regs kk = k := (k₂ kk (by decide) (by decide) (by decide)).trans hkk
  have k₂one : y₂.regs one = 1 := (k₂ one (by decide) (by decide) (by decide)).trans hone
  wram_exec [hr₂, hF₂, k₂kk, k₂one]
  refine ⟨?_, ?_, by wram_simp, by wram_simp [k₂pl], by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha], fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  · wram_simp [k₂pl]
    exact Proj.vecListAt_mono (hL₁'.mono_mem fun a ha => hm₂ a ha) (by omega)
  · wram_simp; exact hV₂'.2.1
  · wram_simp; exact k₂ q hq h₂ h₁

/-- The registers written by the loop. -/
def loopRegs : List (Fin 121) := [frontier, kk, plist, pcur]

/-- The invariant of the loop after `k` rounds. -/
def Inv (w : ℕ) {d : ℕ} (z : Mat d) (f F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 121) (k : ℕ)
    (y : Data 121) : Prop :=
  (∀ q : Fin 121, 107 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧ f ≤ y.regs plist ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + k * E ∧ (∀ a < F₀, y.mem a = M₀ a) ∧
    VecListAt w y.mem (y.regs plist) (IsoMinpoly.pows z k) (y.regs frontier) ∧
    VecAt w y.mem (y.regs pcur) (flatEquiv d (z ^ k)) (y.regs frontier)

set_option maxHeartbeats 1000000 in
/-- **One round of the loop.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {z : Mat d} {n b f F₀ pZ : ℕ} {M₀ : ℕ → ℕ}
    {x₀ : Data 121} (hfF₀ : f ≤ F₀) (hz₀ : VecAt w M₀ pZ (flatEquiv d z) F₀)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hpz : x₀.regs pz = pZ) (hdd : x₀.regs dd = d) (hbeta : x₀.regs beta = radix w)
    (hhalf : x₀.regs half = w / 2) (hone : x₀.regs one = 1)
    (hfit : Fits w (F₀ + n * growAlloc d n b)) (hnfit : Fits w n) (y : Data 121)
    (hy : Inv w z f F₀ (growAlloc d n b) M₀ x₀ (y.regs kk) y) (hlt : y.regs kk < n) :
    ∃ y', ExecWithin w grow y y' (growTime d n b) ∧
      Inv w z f F₀ (growAlloc d n b) M₀ x₀ (y.regs kk + 1) y' ∧ y'.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hfz, -, hF₀, hFE, hM, hL, hc⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hFE hL hc
  have r : ∀ q : Fin 121, 107 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfz
  have hy_pz : y.regs pz = pZ := by rw [r pz (by decide) (by decide), hpz]
  have hy_dd : y.regs dd = d := by rw [r dd (by decide) (by decide), hdd]
  have hy_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide), hbeta]
  have hy_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide), hhalf]
  have hy_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have hkn : (k + 1) * growAlloc d n b ≤ n * growAlloc d n b := Nat.mul_le_mul_right _ hlt
  have hsk : (k + 1) * growAlloc d n b = k * growAlloc d n b + growAlloc d n b := Nat.succ_mul _ _
  have hAk : IsoAppendW.alloc k ≤ IsoAppendW.alloc n := by unfold IsoAppendW.alloc; omega
  have hTk : IsoAppendW.time k ≤ IsoAppendW.time n := by unfold IsoAppendW.time; omega
  have hga : growAlloc d n b = IsoAppendW.alloc n + IsoMatMulW.alloc d (2 * (b + 1)) (2 * (b + 1)) :=
    rfl
  have hz : VecAt w y.mem (y.regs pz) (flatEquiv d z) F := by
    rw [hy_pz]; exact (hz₀.mono_mem fun a ha => hM a ha).mono hF₀
  obtain ⟨y', hy', hL', hc', hkk', hpl', hlo', hhi', hm', hk'⟩ := grow_exec hw y (k := k)
    (n := n) (b := b) hlt hy_beta hy_half hy_dd hF hy_one hk hL hc hz hbits
    (hfit.of_le (by omega)) (hnfit.of_le (by omega))
  refine ⟨y', hy'.mono (by unfold growTime; omega),
    ⟨fun q hq hS => ?_, by omega, by omega, by omega,
      fun a ha => by rw [hm' a (by omega), hM a ha], hL', hc'⟩, hkk'⟩
  have hS' := hS
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hS'
  rw [hk' q hq b₁ b₃ b₄ b₂, r q hq hS]

set_option maxHeartbeats 2000000 in
/-- **The powers of a matrix on the word RAM.** For a `d × d` matrix `z` flattened at `pz` below
the frontier `f`, `d` in `dd`, `n` in `nn`, the radix in `beta`, `w / 2` in `half`, numerators and
denominators of the entries of `z^0, …, z^n` at most `2 ^ b`, and `f + alloc d n b` fitting a word,
the program writes the list `z^0, …, z^{n-1}` of flattened matrices (`VecListAt` of
`IsoMinpoly.pows z n`) at the address in `res`, at or above `f`, within `time d n b`
instructions. Memory below `f`, the radix, `half`, `pz`, `dd` and `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 121) {d : ℕ} {z : Mat d} {n b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hnn : x.regs nn = n)
    (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d n b)) (hnfit : Fits w n) :
    ∃ y, ExecWithin w program x y (time d n b) ∧ f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (IsoMinpoly.pows z n) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pz = x.regs pz ∧ y.regs dd = d ∧ y.regs nn = n := by
  obtain ⟨pZ, hpZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hpZ] at hz ⊢
  have hal : alloc d n b = IsoIdW.alloc d + 2 + n * growAlloc d n b := rfl
  have hti : time d n b = IsoIdW.time d + n * (growTime d n b + 2) + 30 := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (init_exec hw x (z := z) hf hdd (hfit.of_le (by omega)))
    with x₀ ⟨hL₀, hc₀, hF₀, hm₀, hkk₀, hone₀, hzero₀, hpl₀', hr₀⟩
  set F₀ := f + (IsoIdW.alloc d + 2) with hF₀def
  have r : ∀ q : Fin 121, 107 ≤ q.val → q ∉ initRegs → x₀.regs q = x.regs q := hr₀
  have hpl₀ : f ≤ x₀.regs plist := by rw [hpl₀']; omega
  have hI : Inv w z f F₀ (growAlloc d n b) x₀.mem x₀ (x₀.regs kk) x₀ := by
    rw [hkk₀]
    exact ⟨fun _ _ _ => rfl, hpl₀, by rw [hF₀], by rw [hF₀]; omega, fun _ _ => rfl, hL₀, hc₀⟩
  have hfit' : Fits w (F₀ + n * growAlloc d n b) := hfit.of_le (by omega)
  obtain ⟨y, hy, hIy, hkky⟩ := ExecWithin.loop_count (index := kk) (limit := nn) (N := n)
    (body := ram[ ⟪grow⟫ ]) (Inv w z f F₀ (growAlloc d n b) x₀.mem x₀)
    (fun y hy => by rw [hy.1 nn (by decide) (by decide), r nn (by decide) (by decide), hnn])
    (body_step hw (pZ := pZ) (M₀ := x₀.mem) (x₀ := x₀) (by omega)
      ((hz.mono_mem fun a ha => hm₀ a ha).mono (by omega)) hbits
      (by rw [r pz (by decide) (by decide), hpZ]) (by rw [r dd (by decide) (by decide), hdd])
      (by rw [r beta (by decide) (by decide), hbeta])
      (by rw [r half (by decide) (by decide), hhalf]) hone₀ hfit' hnfit)
    (by rw [hkk₀]; exact Nat.zero_le _) hI
  rw [hkk₀, Nat.sub_zero] at hy
  refine WP.seq (WP.of_execWithin hy ?_)
  obtain ⟨hfz, hPLf, hFy₀, hFy, hMy, hLy, -⟩ := hIy
  obtain ⟨R, hR⟩ : ∃ R, y.regs frontier = R := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, y.regs plist = p := ⟨_, rfl⟩
  rw [hR] at hFy₀ hFy hLy
  rw [hPL] at hLy hPLf
  have ry : ∀ q : Fin 121, 107 ≤ q.val → q ∉ loopRegs → q ∉ initRegs → y.regs q = x.regs q :=
    fun q hq h₁ h₂ => (hfz q hq h₁).trans (r q hq h₂)
  wram_exec [hPL]
  refine ⟨by wram_simp; omega, by wram_simp [hR]; exact hLy,
    by wram_simp [hR]; omega, by wram_simp [hR]; omega,
    fun a ha => by wram_simp; rw [hMy a (by omega), hm₀ a ha], ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [ry beta (by decide) (by decide) (by decide), hbeta]
  · wram_simp; rw [ry half (by decide) (by decide) (by decide), hhalf]
  · wram_simp; rw [ry pz (by decide) (by decide) (by decide), hpZ]
  · wram_simp; rw [ry dd (by decide) (by decide) (by decide), hdd]
  · wram_simp; rw [ry nn (by decide) (by decide) (by decide), hnn]

/-- **The powers of a matrix on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 121 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {z : Mat d} {n b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d) (hnn : x.regs (g nn) = n)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d z) f)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d n b)) (hnfit : Fits w n) :
    ∃ y, ExecWithin w (program.rename g) x y (time d n b) ∧ f ≤ y.regs (g res) ∧
      VecListAt w y.mem (y.regs (g res)) (IsoMinpoly.pows z n) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d n b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pz) = x.regs (g pz) ∧ y.regs (g dd) = d ∧ y.regs (g nn) = n ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hnn hz hbits hfit hnfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IsoPowListW

/-! ### Monotonicity of the costs -/

namespace IsoSumMono

/-- `LinComb.time` is monotone in the number of vectors. -/
theorem linComb_time_le {k n n' β ℓ : ℕ} (hn : n ≤ n') :
    LinComb.time k n β ℓ ≤ LinComb.time k n' β ℓ := by
  unfold LinComb.time LinComb.bodyTime RatDot.time RatDot.coreTime RatDot.bodyTime RatAdd.time
  gcongr

/-- `LinComb.alloc` is monotone in the number of vectors. -/
theorem linComb_alloc_le {k n n' β ℓ : ℕ} (hn : n ≤ n') :
    LinComb.alloc k n β ℓ ≤ LinComb.alloc k n' β ℓ := by
  unfold LinComb.alloc LinComb.bodyAlloc RatDot.alloc RatDot.bodyAlloc RatAdd.alloc
  gcongr

/-- `IsoPowListW.time` is monotone in the number of powers. -/
theorem powList_time_le {d n n' b : ℕ} (hn : n ≤ n') :
    IsoPowListW.time d n b ≤ IsoPowListW.time d n' b := by
  unfold IsoPowListW.time IsoPowListW.growTime IsoAppendW.time
  gcongr

/-- `IsoPowListW.alloc` is monotone in the number of powers. -/
theorem powList_alloc_le {d n n' b : ℕ} (hn : n ≤ n') :
    IsoPowListW.alloc d n b ≤ IsoPowListW.alloc d n' b := by
  unfold IsoPowListW.alloc IsoPowListW.growAlloc IsoAppendW.alloc
  gcongr

end IsoSumMono

/-! ### Integers as rationals -/

namespace IsoIntsToRatsW

/-- The address of the integer list (`IntListAt`; preserved). -/
abbrev pl : Fin 12 := 0
/-- The frontier. -/
abbrev frontier : Fin 12 := 1
/-- The result: the address of the vector of rationals. -/
abbrev res : Fin 12 := 2
/-- Constant one. -/
abbrev one : Fin 12 := 3
/-- Constant two. -/
abbrev two : Fin 12 := 4
/-- The length `n` of the list. -/
abbrev nn : Fin 12 := 5
/-- The address of the shared block of the denominator `1`. -/
abbrev o : Fin 12 := 6
/-- The address of the first rational (two cells each). -/
abbrev base : Fin 12 := 7
/-- The index `j`. -/
abbrev j : Fin 12 := 8
/-- The address of the rational `j`. -/
abbrev q : Fin 12 := 9
/-- Scratch. -/
abbrev s : Fin 12 := 10
/-- Scratch. -/
abbrev t : Fin 12 := 11

/-- Entry `j`: the rational `l[j]` as two pointers (to the integer `l[j]` of the list and to the
shared block of `1`), and its pointer in the vector. -/
def body : Code .standard 12 := ram[
  q ← j + j; q ← base + q; s ← pl + one; s ← s + j; s ← *s; *q ← s; t ← q + one; *t ← o;
  t ← res + one; t ← t + j; *t ← q; j ← j + one ]

/-- **An integer list as a vector of rationals**: the block `[1, 1]` of the denominator `1` at
the frontier `f`, the vector (its length cell at `f + 2` and its pointer cells), and the rationals
(two cells each). No arithmetic: the numerators are the integers of the list. -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; o ← frontier; *o ← one; t ← o + one; *t ← one;
  nn ← *pl; res ← o + two; *res ← nn; t ← nn + one; base ← res + t;
  t ← nn + nn; frontier ← base + t; j ← #0;
  while j < nn do [ ⟪body⟫ ] ]

/-- The instruction bound, for a list of `n` integers. -/
def time (n : ℕ) : ℕ := 14 * n + 20

/-- The cells allocated at the frontier. -/
def alloc (n : ℕ) : ℕ := 3 * n + 3

/-- The invariant after `j₀` entries. -/
def Inv (x : Data 12) (pL n f : ℕ) (j₀ : ℕ) (y : Data 12) : Prop :=
  y.regs pl = pL ∧ y.regs res = f + 2 ∧ y.regs one = 1 ∧ y.regs nn = n ∧ y.regs o = f ∧
    y.regs base = f + 3 + n ∧ y.regs frontier = f + 3 + 3 * n ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = 1 ∧ y.mem (f + 1) = 1 ∧ y.mem (f + 2) = n ∧
    ∀ j' < j₀, y.mem (f + 3 + n + 2 * j') = x.mem (pL + 1 + j') ∧
      y.mem (f + 3 + n + 2 * j' + 1) = f ∧ y.mem (f + 3 + j') = f + 3 + n + 2 * j'

/-- **One entry.** -/
theorem body_step {w : ℕ} {x : Data 12} {pL n f : ℕ} (hpl : pL + n < f)
    (hfit : Fits w (f + alloc n)) (y : Data 12)
    (hy : Inv x pL n f (y.regs j) y) (hlt : y.regs j < n) :
    ∃ z, ExecWithin w body y z 12 ∧ Inv x pL n f (y.regs j + 1) z ∧
      z.regs j = y.regs j + 1 := by
  obtain ⟨j₀, hj⟩ : ∃ v, y.regs j = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hpl', hres, hone, hn, ho, hbase, hfr, hmem, hm0, hm1, hm2, hcells⟩ := hy
  have hal : alloc n = 3 * n + 3 := rfl
  have hf1 : Fits w (j₀ + j₀) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 3 + n + (j₀ + j₀)) := hfit.of_le (by omega)
  have hf3 : Fits w (pL + 1) := hfit.of_le (by omega)
  have hf4 : Fits w (pL + 1 + j₀) := hfit.of_le (by omega)
  have hf5 : Fits w (f + 3 + n + (j₀ + j₀) + 1) := hfit.of_le (by omega)
  have hf6 : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf7 : Fits w (f + 2 + 1 + j₀) := hfit.of_le (by omega)
  have hf8 : Fits w (j₀ + 1) := hfit.of_le (by omega)
  have hrd : y.mem (pL + 1 + j₀) = x.mem (pL + 1 + j₀) := hmem _ (by omega)
  unfold body
  wram_exec [hj, hbase, hpl', hone, hrd, ho, hres]
  refine ⟨⟨by wram_simp [hpl'], by wram_simp [hres], by wram_simp [hone], by wram_simp [hn],
    by wram_simp [ho], by wram_simp [hbase], by wram_simp [hfr], fun c hc => ?_, ?_, ?_, ?_,
    fun j' hj' => ?_⟩, by wram_simp⟩
  · wram_simp; exact hmem c hc
  · wram_simp; exact hm0
  · wram_simp; exact hm1
  · wram_simp; exact hm2
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | hj''
    · obtain ⟨c₁, c₂, c₃⟩ := hcells j' hj''
      refine ⟨?_, ?_, ?_⟩
      · wram_simp; exact c₁
      · wram_simp; exact c₂
      · wram_simp; exact c₃
    · subst hj''
      refine ⟨?_, ?_, ?_⟩
      · wram_simp
      · wram_simp
      · wram_simp; omega

/-- **An integer list as a vector of rationals.** For a list `l` of integers at `pl`
(`IntListAt`) below the frontier `f` and `f + alloc l.length` fitting a word, the program writes
the vector of the rationals `(l[j] : ℚ)` at `f + 2` (`VecAt`; the numerators are the integers of
`l`, the denominators one shared block `1` at `f`), leaves `f + 2` in `res` and sets the frontier
to `f + alloc l.length`, within `time l.length` instructions. Memory below `f` and `pl` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {l : List ℤ} {f : ℕ}
    (hf : x.regs frontier = f) (hl : IntListAt w x.mem (x.regs pl) l f)
    (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w program x y (time l.length) ∧ y.regs res = f + 2 ∧
      VecAt w y.mem (f + 2) (fun j : Fin l.length => ((l[j] : ℤ) : ℚ)) (y.regs frontier) ∧
      y.regs frontier = f + alloc l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pl = x.regs pl := by
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hpL] at hl ⊢
  obtain ⟨hp1, hpn, hpI⟩ := hl
  set n := l.length with hn
  have hal : alloc n = 3 * n + 3 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfa : Fits w (f + 1) := hfit.of_le (by omega)
  have hfb : Fits w (f + 2) := hfit.of_le (by omega)
  have hfc : Fits w (n + 1) := hfit.of_le (by omega)
  have hfd : Fits w (f + 2 + (n + 1)) := hfit.of_le (by omega)
  have hfe : Fits w (n + n) := hfit.of_le (by omega)
  have hff : Fits w (f + 2 + (n + 1) + (n + n)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpL, hpn]
  refine WP.name fun y₁ hy₁ => ?_
  have hj₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x pL n f (y₁.regs j) y₁ := by
    rw [hj₁]
    subst hy₁
    refine ⟨by wram_simp [hpL], by wram_simp [hf], by wram_simp, by wram_simp [hpn],
      by wram_simp [hf], by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun c hc => ?_, ?_, ?_, ?_, fun j' hj' => absurd hj' (by omega)⟩
    · wram_simp [hf]
    · wram_simp [hf]
    · wram_simp [hf]
    · wram_simp [hf, hpn]
  obtain ⟨y₂, hy₂, ⟨hpl₂, hres₂, -, -, -, -, hfr₂, hmem₂, hm0₂, hm1₂, hm2₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := j) (limit := nn) (body := body) (Inv x pL n f)
      (fun y hy => hy.2.2.2.1) (body_step (by omega) hfit)
      (by rw [hj₁]; exact Nat.zero_le _) hI₁
  rw [hj₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ?_, by rw [hfr₂, hal]; omega,
    hmem₂, by rw [hpl₂]⟩
  rw [hfr₂]
  have hone : NatAt w y₂.mem f 1 (f + 3 + 3 * n) := by
    refine ⟨NatAddBit.holds_one hw hm0₂ hm1₂, ?_⟩
    unfold blockEnd
    rw [NatAddBit.digitLen_one hw]
    omega
  refine ⟨by omega, hm2₂, fun i => ?_⟩
  obtain ⟨c₁, c₂, c₃⟩ := hcells₂ i i.2
  rw [show f + 2 + 1 + (i : ℕ) = f + 3 + i by omega, c₃]
  refine ⟨by omega, ?_, ?_⟩
  · rw [c₁, Rat.num_intCast]
    exact ((hpI i i.2).mono_mem fun c hc => hmem₂ c hc).mono (by omega)
  · rw [c₂, Rat.den_intCast]
    exact hone

/-- **Integers as rationals on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {l : List ℤ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hl : IntListAt w x.mem (x.regs (g pl)) l f) (hfit : Fits w (f + alloc l.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time l.length) ∧ y.regs (g res) = f + 2 ∧
      VecAt w y.mem (f + 2) (fun j : Fin l.length => ((l[j] : ℤ) : ℚ)) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc l.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end IsoIntsToRatsW

/-! ### Evaluating an integer polynomial at a matrix -/

namespace IsoEvalZW

/-- The matrix of `IsoPowListW` (bank register `IsoPowListW.pz`). -/
abbrev plPz : Fin 131 := 107
/-- The dimension of `IsoPowListW` (bank register `IsoPowListW.dd`). -/
abbrev plDd : Fin 131 := 108
/-- The number of powers of `IsoPowListW` (bank register `IsoPowListW.nn`). -/
abbrev plNn : Fin 131 := 109
/-- The radix of `IsoPowListW` (bank register `IsoPowListW.beta`). -/
abbrev plBeta : Fin 131 := 110
/-- The half width of `IsoPowListW` (bank register `IsoPowListW.half`). -/
abbrev plHalf : Fin 131 := 111
/-- The frontier of `IsoPowListW` (bank register `IsoPowListW.frontier`). -/
abbrev plFrontier : Fin 131 := 112
/-- The result of `IsoPowListW` (bank register `IsoPowListW.res`). -/
abbrev plRes : Fin 131 := 113
/-- The list of `IsoIntsToRatsW` (bank register `IsoIntsToRatsW.pl`). -/
abbrev irPl : Fin 131 := 0
/-- The frontier of `IsoIntsToRatsW` (bank register `IsoIntsToRatsW.frontier`). -/
abbrev irFrontier : Fin 131 := 1
/-- The result of `IsoIntsToRatsW` (bank register `IsoIntsToRatsW.res`). -/
abbrev irRes : Fin 131 := 2
/-- The vectors of `LinComb` (bank register `LinComb.pv`). -/
abbrev lcPv : Fin 131 := 90
/-- The coefficients of `LinComb` (bank register `LinComb.pc`). -/
abbrev lcPc : Fin 131 := 91
/-- The radix of `LinComb` (bank register `LinComb.beta`). -/
abbrev lcBeta : Fin 131 := 92
/-- The half width of `LinComb` (bank register `LinComb.half`). -/
abbrev lcHalf : Fin 131 := 93
/-- The frontier of `LinComb` (bank register `LinComb.frontier`). -/
abbrev lcFrontier : Fin 131 := 94
/-- The result of `LinComb` (bank register `LinComb.res`). -/
abbrev lcRes : Fin 131 := 95
/-- The address of the coefficient list `f` (`IntListAt`; preserved). -/
abbrev pf : Fin 131 := 121
/-- The address of the flattened matrix `z` (preserved). -/
abbrev pz : Fin 131 := 122
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 131 := 123
/-- The radix (preserved). -/
abbrev beta : Fin 131 := 124
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 131 := 125
/-- The frontier. -/
abbrev frontier : Fin 131 := 126
/-- The result: the address of the flattened matrix `f(z)`. -/
abbrev res : Fin 131 := 127
/-- The length `n` of `f`. -/
abbrev nn : Fin 131 := 128
/-- The address of the list of powers. -/
abbrev pV : Fin 131 := 129
/-- The address of the vector of coefficients. -/
abbrev pc : Fin 131 := 130

/-- **The matrix `f(z)`** (`evalZ`): the powers `z^0, …, z^{n-1}` (`IsoPowListW`), the
coefficients as rationals (`IsoIntsToRatsW`), and their combination (`LinComb`), in the bank
`0, …, 120`. -/
def program : Code .standard 131 := ram[
  nn ← *pf;
  plPz ← pz; plDd ← dd; plNn ← nn; plBeta ← beta; plHalf ← half; plFrontier ← frontier;
  ⟪IsoPowListW.program.rename (natBank (by norm_num))⟫;
  pV ← plRes; frontier ← plFrontier;
  irPl ← pf; irFrontier ← frontier;
  ⟪IsoIntsToRatsW.program.rename (natBank (by norm_num))⟫;
  pc ← irRes; frontier ← irFrontier;
  lcPv ← pV; lcPc ← pc; lcBeta ← beta; lcHalf ← half; lcFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  res ← lcRes; frontier ← lcFrontier ]

/-- The instruction bound, for `n` coefficients and numerators and denominators at most
`2 ^ b`. -/
def time (d n b : ℕ) : ℕ :=
  IsoPowListW.time d n b + IsoIntsToRatsW.time n +
    LinComb.time (d * d) n (2 * (b + 1)) (2 * (b + 1)) + 30

/-- The cells allocated at the frontier. -/
def alloc (d n b : ℕ) : ℕ :=
  IsoPowListW.alloc d n b + IsoIntsToRatsW.alloc n +
    LinComb.alloc (d * d) n (2 * (b + 1)) (2 * (b + 1))

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 131} (hq : 121 ≤ q.val) :
    q ≠ plPz ∧ q ≠ plDd ∧ q ≠ plNn ∧ q ≠ plBeta ∧ q ≠ plHalf ∧ q ≠ plFrontier ∧ q ≠ irPl ∧
      q ≠ irFrontier ∧ q ≠ lcPv ∧ q ≠ lcPc ∧ q ≠ lcBeta ∧ q ≠ lcHalf ∧ q ≠ lcFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

set_option maxHeartbeats 2000000 in
/-- **Evaluating an integer polynomial at a matrix on the word RAM (Lemma 15, `evalZ`).** For a
`d × d` matrix `z` flattened at `pz` and a list `l` of integer coefficients at `pf` (`IntListAt`),
both below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in `half`, numerators and
denominators of the entries of `z^0, …, z^n` and the coefficients at most `2 ^ b`
(`n = l.length`), and `f + alloc d n b` fitting a word, the program writes the flattened matrix
`evalZ l z` at the address in `res`, at or above `f`, within `time d n b` instructions. Memory below
`f`, the radix, `half`, `pf`, `pz` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 131) {d : ℕ} {z : Mat d} {l : List ℤ} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hl : IntListAt w x.mem (x.regs pf) l f)
    (hbits : ∀ i ≤ l.length, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d l.length b)) :
    ∃ y, ExecWithin w program x y (time d l.length b) ∧ f ≤ y.regs res ∧
      VecAt w y.mem (y.regs res) (flatEquiv d (evalZ l z)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d l.length b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pf = x.regs pf ∧ y.regs pz = x.regs pz ∧ y.regs dd = d := by
  obtain ⟨pF, hpF⟩ : ∃ p, x.regs pf = p := ⟨_, rfl⟩
  obtain ⟨pZ, hpZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hpF] at hl ⊢
  rw [hpZ] at hz ⊢
  set n := l.length with hn
  have hlen : x.mem pF = n := hl.2.1
  have hpFn : pF + n < f := hl.1
  have hal : alloc d n b = IsoPowListW.alloc d n b + IsoIntsToRatsW.alloc n +
      LinComb.alloc (d * d) n (2 * (b + 1)) (2 * (b + 1)) := rfl
  rw [hal] at hfit ⊢
  unfold time
  have hnfit : Fits w n := hfit.of_le (by omega)
  unfold program
  wram_exec [hpF, hlen, hpZ, hdd, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoPowListW.exec hw (x₁.comap (natBank (k := 121) (n := 131) (by norm_num)))
    (z := z) (n := n) (b := b) (f := f)
    (by show x₁.regs plBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs plHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs plFrontier = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs plDd = d; subst hx₁; wram_simp [hdd])
    (by show x₁.regs plNn = n; subst hx₁; wram_simp [hlen])
    (by show VecAt w x₁.mem (x₁.regs plPz) _ f; rw [em₁]; subst hx₁; wram_simp [hpZ]
        exact hz)
    hbits (hfit.of_le (by omega)) hnfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hlo₁R, hV₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PV, hPV⟩ : ∃ p, y₁.regs plRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs plFrontier = F := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem PV (IsoMinpoly.pows z n) F₁ := hPV ▸ hF₁ ▸ hV₁
  have hlo₁R' : f ≤ PV := hPV ▸ hlo₁R
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + IsoPowListW.alloc d n b := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 131, 121 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : ∀ q : Fin 131, 121 ≤ q.val → q ≠ nn → y₁.regs q = x.regs q := fun q hq h₁ => by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -⟩ := bank_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  -- the coefficients
  have hfI : Fits w (F₁ + IsoIntsToRatsW.alloc n) := hfit.of_le (by omega)
  wram_exec [hPV, hF₁, k₁ pf (by decide) (by decide), hpF]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoIntsToRatsW.exec hw (x₂.comap (natBank (k := 12) (n := 131) (by norm_num)))
    (l := l) (f := F₁)
    (by show x₂.regs irFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show IntListAt w x₂.mem (x₂.regs irPl) l F₁; rw [em₂]; subst hx₂; wram_simp
        exact IsoSum.intListAt_mono
          (IntListAt.mono_mem ⟨hpFn, hlen, hl.2.2⟩ fun a ha => hm₁ a ha) hlo₁')
    hfI)
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hc₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hr₂ : y₂.regs irRes = F₁ + 2 := hres₂
  have hF₂ : y₂.regs irFrontier = F₁ + IsoIntsToRatsW.alloc n := hfr₂
  have hc₂' : VecAt w y₂.mem (F₁ + 2) (fun j : Fin n => ((l[j] : ℤ) : ℚ))
      (F₁ + IsoIntsToRatsW.alloc n) := hF₂ ▸ hc₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 131, 121 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂ : ∀ q : Fin 131, 121 ≤ q.val → q ≠ nn → q ≠ pV → q ≠ frontier →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    obtain ⟨-, -, -, -, -, -, c₇, c₈, -⟩ := bank_ne hq
    rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq h₁
  have k₂pV : y₂.regs pV = PV := by rw [g₂ pV (by decide)]; subst hx₂; wram_simp [hPV]
  set F₂ := F₁ + IsoIntsToRatsW.alloc n with hF₂def
  -- the combination
  have hVb : ∀ j i, ratBits (IsoMinpoly.pows z n j i) ≤ 2 * (b + 1) ∧
      ratDigits w (IsoMinpoly.pows z n j i) ≤ 2 * (b + 1) := fun j i => by
    rw [IsoMinpoly.pows, IsoMat.flat_apply']
    exact IsoAlg.ratBits_le_of_two_pow hw (hbits j j.2.le _ _)
  have hcb : ∀ j : Fin n, ratBits ((l[j] : ℤ) : ℚ) ≤ 2 * (b + 1) ∧
      ratDigits w ((l[j] : ℤ) : ℚ) ≤ 2 * (b + 1) := fun j => by
    refine IsoAlg.ratBits_le_of_two_pow hw ⟨?_, ?_⟩
    · rw [Rat.num_intCast]; exact hcoef _ (List.getElem_mem _)
    · rw [Rat.den_intCast]; exact Nat.one_le_two_pow
  wram_exec [hr₂, hF₂, k₂pV, k₂ beta (by decide) (by decide) (by decide) (by decide), hbeta,
    k₂ half (by decide) (by decide) (by decide) (by decide), hhalf]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (LinComb.exec hw (x₃.comap (natBank (k := 106) (n := 131) (by norm_num)))
    (V := IsoMinpoly.pows z n) (c := fun j : Fin n => ((l[j] : ℤ) : ℚ)) (f := F₂)
    (β := 2 * (b + 1)) (ℓ := 2 * (b + 1))
    (by show x₃.regs lcBeta = radix w; subst hx₃; wram_simp)
    (by show x₃.regs lcHalf = w / 2; subst hx₃; wram_simp)
    (by show x₃.regs lcFrontier = F₂; subst hx₃; wram_simp)
    (by show VecListAt w x₃.mem (x₃.regs lcPv) _ F₂; rw [em₃]; subst hx₃; wram_simp
        exact Proj.vecListAt_mono (hV₁'.mono_mem fun a ha => hm₂ a ha) (by omega))
    (by show VecAt w x₃.mem (x₃.regs lcPc) _ F₂; rw [em₃]; subst hx₃; wram_simp
        exact hc₂')
    (fun j i => (hVb j i).1) (fun j i => (hVb j i).2) (fun j => (hcb j).1) (fun j => (hcb j).2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hE₃, -, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  have hr₃ : y₃.regs lcRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs lcFrontier = F := ⟨_, rfl⟩
  have hE₃' : VecAt w y₃.mem F₂ (flatEquiv d (evalZ l z)) F₃ := by
    rw [IsoSum.flat_evalZ]; exact hF₃ ▸ hE₃
  have hlo₃ : F₂ < F₃ := by have := hE₃'.1; omega
  have hhi₃' : F₃ ≤ F₂ + LinComb.alloc (d * d) n (2 * (b + 1)) (2 * (b + 1)) := hF₃ ▸ hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 131, 121 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ (by omega))
  have k₃ : ∀ q : Fin 131, 121 ≤ q.val → q ≠ nn → q ≠ pV → q ≠ pc → q ≠ frontier →
      y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    obtain ⟨-, -, -, -, -, -, -, -, c₉, c₁₀, c₁₁, c₁₂, c₁₃⟩ := bank_ne hq
    rw [g₃ q hq]; subst hx₃; wram_simp; exact k₂ q hq h₁ h₂ h₄
  have htI : IsoIntsToRatsW.time l.length = IsoIntsToRatsW.time n := rfl
  wram_exec [hr₃, hF₃]
  refine ⟨by wram_simp; omega, by wram_simp; exact hE₃', by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  · wram_simp
    rw [k₃ beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [k₃ half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp
    rw [k₃ pf (by decide) (by decide) (by decide) (by decide) (by decide), hpF]
  · wram_simp
    rw [k₃ pz (by decide) (by decide) (by decide) (by decide) (by decide), hpZ]
  · wram_simp
    rw [k₃ dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd]

/-- **Evaluating an integer polynomial at a matrix on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 131 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {z : Mat d} {l : List ℤ} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d z) f)
    (hl : IntListAt w x.mem (x.regs (g pf)) l f)
    (hbits : ∀ i ≤ l.length, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧
      ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hfit : Fits w (f + alloc d l.length b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d l.length b) ∧ f ≤ y.regs (g res) ∧
      VecAt w y.mem (y.regs (g res)) (flatEquiv d (evalZ l z)) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc d l.length b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pf) = x.regs (g pf) ∧ y.regs (g pz) = x.regs (g pz) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hz hl hbits hcoef hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end IsoEvalZW

namespace IsoSumMono

/-- `IsoIntsToRatsW.time` is monotone. -/
theorem intsToRats_time_le {n n' : ℕ} (hn : n ≤ n') :
    IsoIntsToRatsW.time n ≤ IsoIntsToRatsW.time n' := by
  unfold IsoIntsToRatsW.time; omega

/-- `IsoIntsToRatsW.alloc` is monotone. -/
theorem intsToRats_alloc_le {n n' : ℕ} (hn : n ≤ n') :
    IsoIntsToRatsW.alloc n ≤ IsoIntsToRatsW.alloc n' := by
  unfold IsoIntsToRatsW.alloc; omega

/-- `IsoEvalZW.time` is monotone in the number of coefficients. -/
theorem evalZ_time_le {d n n' b : ℕ} (hn : n ≤ n') :
    IsoEvalZW.time d n b ≤ IsoEvalZW.time d n' b := by
  unfold IsoEvalZW.time
  have h₁ := powList_time_le (d := d) (b := b) hn
  have h₂ := intsToRats_time_le hn
  have h₃ := linComb_time_le (k := d * d) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1)) hn
  omega

/-- `IsoEvalZW.alloc` is monotone in the number of coefficients. -/
theorem evalZ_alloc_le {d n n' b : ℕ} (hn : n ≤ n') :
    IsoEvalZW.alloc d n b ≤ IsoEvalZW.alloc d n' b := by
  unfold IsoEvalZW.alloc
  have h₁ := powList_alloc_le (d := d) (b := b) hn
  have h₂ := intsToRats_alloc_le hn
  have h₃ := linComb_alloc_le (k := d * d) (β := 2 * (b + 1)) (ℓ := 2 * (b + 1)) hn
  omega

end IsoSumMono

/-! ### Chains -/

namespace IsoSum

/-- A chain depends only on the values of its nodes. -/
theorem chainAt_congr {m : ℕ → ℕ} {k h F : ℕ} {v v' : ℕ → ℕ}
    (hc : DichotomyW.ChainAt m k h v F) (hv : ∀ i < k, v' i = v i) :
    DichotomyW.ChainAt m k h v' F := by
  induction k generalizing h with
  | zero => trivial
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hc
    exact ⟨h₁, by rw [h₂, hv k (by omega)], ih h₃ fun i hi => hv i (by omega)⟩

end IsoSum

/-! ### The bases of the summands -/

namespace IsoSummandsW

/-- The coefficients of `IsoEvalZW` (bank register `IsoEvalZW.pf`). -/
abbrev ezPf : Fin 148 := 121
/-- The matrix of `IsoEvalZW` (bank register `IsoEvalZW.pz`). -/
abbrev ezPz : Fin 148 := 122
/-- The dimension of `IsoEvalZW` (bank register `IsoEvalZW.dd`). -/
abbrev ezDd : Fin 148 := 123
/-- The radix of `IsoEvalZW` (bank register `IsoEvalZW.beta`). -/
abbrev ezBeta : Fin 148 := 124
/-- The half width of `IsoEvalZW` (bank register `IsoEvalZW.half`). -/
abbrev ezHalf : Fin 148 := 125
/-- The frontier of `IsoEvalZW` (bank register `IsoEvalZW.frontier`). -/
abbrev ezFrontier : Fin 148 := 126
/-- The result of `IsoEvalZW` (bank register `IsoEvalZW.res`). -/
abbrev ezRes : Fin 148 := 127
/-- The matrix of `IsoKerBasisW` (bank register `IsoKerBasisW.pa`). -/
abbrev kbPa : Fin 148 := 126
/-- The dimension of `IsoKerBasisW` (bank register `IsoKerBasisW.dd`). -/
abbrev kbDd : Fin 148 := 127
/-- The radix of `IsoKerBasisW` (bank register `IsoKerBasisW.beta`). -/
abbrev kbBeta : Fin 148 := 128
/-- The half width of `IsoKerBasisW` (bank register `IsoKerBasisW.half`). -/
abbrev kbHalf : Fin 148 := 129
/-- The frontier of `IsoKerBasisW` (bank register `IsoKerBasisW.frontier`). -/
abbrev kbFrontier : Fin 148 := 130
/-- The result of `IsoKerBasisW` (bank register `IsoKerBasisW.res`). -/
abbrev kbRes : Fin 148 := 131
/-- The chain head of `ChainToArray` (bank register `ChainToArray.hd`). -/
abbrev caHd : Fin 148 := 0
/-- The node count of `ChainToArray` (bank register `ChainToArray.cnt`). -/
abbrev caCnt : Fin 148 := 1
/-- The frontier of `ChainToArray` (bank register `ChainToArray.frontier`). -/
abbrev caFrontier : Fin 148 := 2
/-- The address of the factor list (`IntListListAt`; preserved). -/
abbrev pL : Fin 148 := 134
/-- The address of the flattened matrix `z` (preserved). -/
abbrev pz : Fin 148 := 135
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 148 := 136
/-- The radix (preserved). -/
abbrev beta : Fin 148 := 137
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 148 := 138
/-- The frontier. -/
abbrev frontier : Fin 148 := 139
/-- The result: the address of the list of bases. -/
abbrev res : Fin 148 := 140
/-- The number of factors. -/
abbrev nf : Fin 148 := 141
/-- The index of the factor. -/
abbrev ii : Fin 148 := 142
/-- The newest node of the chain of the bases. -/
abbrev hd : Fin 148 := 143
/-- Constant one. -/
abbrev one : Fin 148 := 144
/-- Constant two. -/
abbrev two : Fin 148 := 145
/-- Scratch. -/
abbrev t : Fin 148 := 146
/-- The address of the matrix `fᵢ(z)`. -/
abbrev pA : Fin 148 := 147

/-- Factor `i`: the matrix `fᵢ(z)` (`IsoEvalZW`), its kernel basis (`IsoKerBasisW`), and a new
node of the chain holding the address of the basis. -/
def body : Code .standard 148 := ram[
  t ← pL + one; t ← t + ii; t ← *t;
  ezPf ← t; ezPz ← pz; ezDd ← dd; ezBeta ← beta; ezHalf ← half; ezFrontier ← frontier;
  ⟪IsoEvalZW.program.rename (natBank (by norm_num))⟫;
  pA ← ezRes; frontier ← ezFrontier;
  kbPa ← pA; kbDd ← dd; kbBeta ← beta; kbHalf ← half; kbFrontier ← frontier;
  ⟪IsoKerBasisW.program.rename (natBank (by norm_num))⟫;
  t ← kbRes; frontier ← kbFrontier;
  *frontier ← t; t ← frontier + one; *t ← hd; hd ← frontier; frontier ← frontier + two;
  ii ← ii + one ]

/-- **The bases of the summands** `L.map fun f => kerBasis (evalZ f z)`: a chain of the kernel
bases (append-only), then the list at the frontier (its length cell, then the array of the chain,
`ChainToArray`). -/
def program : Code .standard 148 := ram[
  one ← #1; two ← #2; nf ← *pL; ii ← #0; hd ← #0;
  while ii < nf do [ ⟪body⟫ ];
  res ← frontier; *res ← nf; t ← res + one;
  caHd ← hd; caCnt ← nf; caFrontier ← t;
  ⟪DichotomyW.ChainToArray.program.rename (natBank (by norm_num))⟫;
  frontier ← caFrontier ]

/-- The instruction bound of one factor, for factors of at most `n` coefficients. -/
def bodyTime (d n b bE : ℕ) : ℕ := IsoEvalZW.time d n b + IsoKerBasisW.time d bE + 30

/-- The cells allocated by one factor. -/
def bodyAlloc (d n b bE : ℕ) : ℕ := IsoEvalZW.alloc d n b + IsoKerBasisW.alloc d bE + 2

/-- The instruction bound, for `m` factors of at most `n` coefficients, powers and coefficients
of numerators and denominators at most `2 ^ b`, and matrices `fᵢ(z)` of numerators and
denominators at most `2 ^ bE`. -/
def time (d m n b bE : ℕ) : ℕ := m * (bodyTime d n b bE + 2) + DichotomyW.ChainToArray.time m + 20

/-- The cells allocated at the frontier. -/
def alloc (d m n b bE : ℕ) : ℕ := m * bodyAlloc d n b bE + m + 2

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 148} (hq : 134 ≤ q.val) :
    q ≠ ezPf ∧ q ≠ ezPz ∧ q ≠ ezDd ∧ q ≠ ezBeta ∧ q ≠ ezHalf ∧ q ≠ ezFrontier ∧ q ≠ kbPa ∧
      q ≠ kbDd ∧ q ≠ kbBeta ∧ q ≠ kbHalf ∧ q ≠ kbFrontier ∧ q ≠ caHd ∧ q ≠ caCnt ∧
      q ≠ caFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 148) := [frontier, ii, hd, t, pA]

/-- The invariant of the loop after `k` factors: the chain of the first `k` bases. -/
def Inv (w : ℕ) {d : ℕ} (z : Mat d) (L : List (List ℤ)) (F₀ E : ℕ) (M₀ : ℕ → ℕ)
    (x₀ : Data 148) (k : ℕ) (y : Data 148) : Prop :=
  (∀ q : Fin 148, 134 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + k * E ∧ (∀ a < F₀, y.mem a = M₀ a) ∧
    ∃ v : ℕ → ℕ, DichotomyW.ChainAt y.mem k (y.regs hd) v (y.regs frontier) ∧
      ∀ (i : ℕ) (hi : i < L.length), i < k →
        VecListAt w y.mem (v i) (kerBasis (evalZ L[i] z)).get (y.regs frontier)

set_option maxHeartbeats 4000000 in
/-- **One factor.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {z : Mat d} {L : List (List ℤ)}
    {n b bE F₀ pL₀ pZ : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 148}
    (hz₀ : VecAt w M₀ pZ (flatEquiv d z) F₀) (hL₀ : IntListListAt w M₀ pL₀ L F₀)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hE : ∀ l ∈ L, ∀ r s, ((evalZ l z) r s).num.natAbs ≤ 2 ^ bE ∧
      ((evalZ l z) r s).den ≤ 2 ^ bE)
    (hpL : x₀.regs pL = pL₀) (hpz : x₀.regs pz = pZ) (hdd : x₀.regs dd = d)
    (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2) (hone : x₀.regs one = 1)
    (htwo : x₀.regs two = 2)
    (hfit : Fits w (F₀ + L.length * bodyAlloc d n b bE)) (y : Data 148)
    (hy : Inv w z L F₀ (bodyAlloc d n b bE) M₀ x₀ (y.regs ii) y) (hlt : y.regs ii < L.length) :
    ∃ y', ExecWithin w body y y' (bodyTime d n b bE) ∧
      Inv w z L F₀ (bodyAlloc d n b bE) M₀ x₀ (y.regs ii + 1) y' ∧
      y'.regs ii = y.regs ii + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs ii = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hfz, hF₀, hFE, hM, v, hch, hV⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ h, y.regs hd = h := ⟨_, rfl⟩
  rw [hF] at hF₀ hFE hch hV
  rw [hH] at hch
  have r : ∀ q : Fin 148, 134 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfz
  have y_pL : y.regs pL = pL₀ := by rw [r pL (by decide) (by decide), hpL]
  have y_pz : y.regs pz = pZ := by rw [r pz (by decide) (by decide), hpz]
  have y_dd : y.regs dd = d := by rw [r dd (by decide) (by decide), hdd]
  have y_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide), hbeta]
  have y_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide), hhalf]
  have y_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have y_two : y.regs two = 2 := by rw [r two (by decide) (by decide), htwo]
  have hkE : (k + 1) * bodyAlloc d n b bE ≤ L.length * bodyAlloc d n b bE :=
    Nat.mul_le_mul_right _ hlt
  have hsk : (k + 1) * bodyAlloc d n b bE = k * bodyAlloc d n b bE + bodyAlloc d n b bE :=
    Nat.succ_mul _ _
  have hba : bodyAlloc d n b bE = IsoEvalZW.alloc d n b + IsoKerBasisW.alloc d bE + 2 := rfl
  -- the factor
  set l := L[k] with hl_def
  have hlL : l ∈ L := List.getElem_mem _
  have hln : l.length ≤ n := hlen l hlL
  have hAl : IsoEvalZW.alloc d l.length b ≤ IsoEvalZW.alloc d n b := IsoSumMono.evalZ_alloc_le hln
  have hTl : IsoEvalZW.time d l.length b ≤ IsoEvalZW.time d n b := IsoSumMono.evalZ_time_le hln
  have hpLk : pL₀ + 1 + k < F₀ := by have := hL₀.1; omega
  have hPF : y.mem (pL₀ + 1 + k) = M₀ (pL₀ + 1 + k) := hM _ hpLk
  have hlAt : IntListAt w y.mem (M₀ (pL₀ + 1 + k)) l F := by
    have := hL₀.2.2 k hlt
    exact IsoSum.intListAt_mono (this.mono_mem fun a ha => hM a ha) hF₀
  have hzF : VecAt w y.mem pZ (flatEquiv d z) F := (hz₀.mono_mem fun a ha => hM a ha).mono hF₀
  have hf₁ : Fits w (pL₀ + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (pL₀ + 1 + k) := hfit.of_le (by omega)
  unfold body
  wram_exec [y_pL, y_one, hk, hPF, y_pz, y_dd, y_beta, y_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IsoEvalZW.exec hw (x₁.comap (natBank (k := 131) (n := 148) (by norm_num)))
    (z := z) (l := l) (b := b) (f := F)
    (by show x₁.regs ezBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs ezHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs ezFrontier = F; subst hx₁; wram_simp)
    (by show x₁.regs ezDd = d; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs ezPz) _ F; rw [em₁]; subst hx₁; wram_simp; exact hzF)
    (by show IntListAt w x₁.mem (x₁.regs ezPf) l F; rw [em₁]; subst hx₁; wram_simp
        exact hlAt)
    (fun i hi => hbits i (hi.trans hln)) (hcoef l hlL) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hlo₁R, hA₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs ezRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs ezFrontier = F' := ⟨_, rfl⟩
  have hA₁' : VecAt w y₁.mem PA (flatEquiv d (evalZ l z)) F₁ := hPA ▸ hF₁ ▸ hA₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + IsoEvalZW.alloc d l.length b := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 148, 134 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin 148, 134 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h₁ => by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, -⟩ := bank_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  -- the kernel basis
  wram_exec [hPA, hF₁, k₁ dd (by decide) (by decide), y_dd, k₁ beta (by decide) (by decide),
    y_beta, k₁ half (by decide) (by decide), y_half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoKerBasisW.exec hw (x₂.comap (natBank (k := 134) (n := 148) (by norm_num)))
    (A := evalZ l z) (b := bE) (f := F₁)
    (by show x₂.regs kbBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs kbHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs kbFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs kbDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs kbPa) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hA₁')
    (hE l hlL) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hlo₂R, hK₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨PK, hPK⟩ : ∃ p, y₂.regs kbRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs kbFrontier = F' := ⟨_, rfl⟩
  have hK₂' : VecListAt w y₂.mem PK (kerBasis (evalZ l z)).get F₂ := hPK ▸ hF₂ ▸ hK₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoKerBasisW.alloc d bE := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 148, 134 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 148, 134 ≤ q.val → q ≠ t → q ≠ pA → q ≠ frontier →
      y₂.regs q = y.regs q := fun q hq h₁ h₂ h₃ => by
    obtain ⟨-, -, -, -, -, -, c₇, c₈, c₉, c₁₀, c₁₁, -⟩ := bank_ne hq
    rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq h₁
  have k₂hd : y₂.regs hd = H := by
    rw [k₂ hd (by decide) (by decide) (by decide) (by decide), hH]
  have k₂one : y₂.regs one = 1 := by
    rw [k₂ one (by decide) (by decide) (by decide) (by decide), y_one]
  have k₂two : y₂.regs two = 2 := by
    rw [k₂ two (by decide) (by decide) (by decide) (by decide), y_two]
  have k₂ii : y₂.regs ii = k := by
    rw [k₂ ii (by decide) (by decide) (by decide) (by decide), hk]
  have hf₃ : Fits w (F₂ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₂ + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (k + 1) := hfit.of_le (by omega)
  wram_exec [hPK, hF₂, k₂one, k₂hd, k₂two, k₂ii]
  have hmF : ∀ a < F, ((Function.update (Function.update y₂.mem F₂ PK) (F₂ + 1) H) a) =
      y.mem a := fun a ha => by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm₂ a (by omega),
      hm₁ a ha]
  refine ⟨by unfold bodyTime; omega, ⟨fun q hq hS => ?_, ?_, ?_, fun a ha => ?_, ?_⟩, ?_⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    wram_simp; rw [k₂ q hq b₄ b₅ b₁, r q hq hS]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hm₂ a (by omega), hm₁ a (by omega), hM a ha]
  · refine ⟨Function.update v k PK, ?_, fun i hi hik => ?_⟩
    · wram_simp
      refine ⟨by omega, by rw [Function.update_of_ne (by omega), Function.update_self,
        Function.update_self], ?_⟩
      rw [Function.update_self]
      refine IsoSum.chainAt_congr ?_ fun i hi => Function.update_of_ne (by omega) _ _
      exact (hch.mono_mem fun a ha => hmF a ha).mono (by omega)
    · wram_simp
      rcases Nat.lt_succ_iff_lt_or_eq.1 hik with hik' | hik'
      · rw [Function.update_of_ne (by omega)]
        exact Proj.vecListAt_mono ((hV i hi hik').mono_mem fun a ha => hmF a ha) (by omega)
      · subst hik'
        rw [Function.update_self]
        refine Proj.vecListAt_mono (hK₂'.mono_mem fun a ha => ?_) (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · wram_simp

set_option maxHeartbeats 4000000 in
/-- **The bases of the summands on the word RAM (Lemma 15, `summandBasesAt`).** For a list `L`
of integer coefficient lists at `pL` (`IntListListAt`) and a `d × d` matrix `z` flattened at `pz`,
both below the frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in `half`, every member of
`L` of length at most `n`, numerators and denominators of the entries of `z^0, …, z^n` and of the
coefficients at most `2 ^ b`, and of the entries of the matrices `fᵢ(z)` at most `2 ^ bE`, and
`f + alloc d |L| n b bE` fitting a word, the program writes the list of the kernel bases
`L.map fun f => kerBasis (evalZ f z)` (`VecListListAt`; for `L = minpolyFactors F z` this is
`summandBasesAt F z`) at the address in `res`, at or above `f`, within `time d |L| n b bE`
instructions. Memory below `f`, the radix, `half`, `pL`, `pz` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 148) {d : ℕ} {z : Mat d} {L : List (List ℤ)}
    {n b bE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hL : IntListListAt w x.mem (x.regs pL) L f)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hE : ∀ l ∈ L, ∀ r s, ((evalZ l z) r s).num.natAbs ≤ 2 ^ bE ∧
      ((evalZ l z) r s).den ≤ 2 ^ bE)
    (hfit : Fits w (f + alloc d L.length n b bE)) :
    ∃ y, ExecWithin w program x y (time d L.length n b bE) ∧ f ≤ y.regs res ∧
      DichotomyW.VecListListAt w y.mem (y.regs res) (L.map fun l => kerBasis (evalZ l z))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc d L.length n b bE ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pL = x.regs pL ∧ y.regs pz = x.regs pz ∧ y.regs dd = d := by
  obtain ⟨pL₀, hpL₀⟩ : ∃ p, x.regs pL = p := ⟨_, rfl⟩
  obtain ⟨pZ, hpZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  rw [hpL₀] at hL ⊢
  rw [hpZ] at hz ⊢
  have hal : alloc d L.length n b bE = L.length * bodyAlloc d n b bE + L.length + 2 := rfl
  have hlen₀ : x.mem pL₀ = L.length := hL.2.1
  have hpLm : pL₀ + L.length < f := hL.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  unfold program
  wram_exec [hpL₀, hlen₀]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have x₀ii : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have x₀r : ∀ q : Fin 148, q ≠ one → q ≠ two → q ≠ nf → q ≠ ii → q ≠ hd →
      x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅; subst hx₀; wram_simp
  have x₀one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have x₀two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have x₀nf : x₀.regs nf = L.length := by subst hx₀; wram_simp
  have x₀fr : x₀.regs frontier = f := by
    rw [x₀r frontier (by decide) (by decide) (by decide) (by decide) (by decide), hf]
  have hI : Inv w z L f (bodyAlloc d n b bE) x.mem x₀ (x₀.regs ii) x₀ := by
    rw [x₀ii]
    refine ⟨fun _ _ _ => rfl, by rw [x₀fr], by rw [x₀fr]; omega, fun a _ => by rw [em₀],
      fun _ => 0, trivial, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨y, hy, hIy, hiiy⟩ := ExecWithin.loop_count (index := ii) (limit := nf) (N := L.length)
    (body := ram[ ⟪body⟫ ]) (Inv w z L f (bodyAlloc d n b bE) x.mem x₀)
    (fun y hy => by rw [hy.1 nf (by decide) (by decide), x₀nf])
    (body_step hw (pL₀ := pL₀) (pZ := pZ) (M₀ := x.mem) (x₀ := x₀) hz hL hlen hbits hcoef hE
      (by rw [x₀r pL (by decide) (by decide) (by decide) (by decide) (by decide), hpL₀])
      (by rw [x₀r pz (by decide) (by decide) (by decide) (by decide) (by decide), hpZ])
      (by rw [x₀r dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd])
      (by rw [x₀r beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta])
      (by rw [x₀r half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf])
      x₀one x₀two (hfit.of_le (by omega)))
    (by rw [x₀ii]; exact Nat.zero_le _) hI
  rw [x₀ii, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfz, hFy₀, hFy, hMy, v, hch, hV⟩ := hIy
  obtain ⟨R, hR⟩ : ∃ R, y.regs frontier = R := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ h, y.regs hd = h := ⟨_, rfl⟩
  rw [hR] at hFy₀ hFy hch hV
  rw [hH] at hch
  have ry : ∀ q : Fin 148, 134 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfz
  have y_one : y.regs one = 1 := by rw [ry one (by decide) (by decide), x₀one]
  have y_nf : y.regs nf = L.length := by rw [ry nf (by decide) (by decide), x₀nf]
  have hRf : Fits w (R + 1) := hfit.of_le (by omega)
  wram_exec [hR, y_nf, y_one, hH]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = Function.update y.mem R L.length := by subst hx₁; rfl
  have hch₁ : DichotomyW.ChainAt x₁.mem L.length H v (R + 1) := by
    rw [em₁]
    exact (hch.mono_mem fun a ha => Function.update_of_ne (by omega) _ _).mono (by omega)
  wram_call (DichotomyW.ChainToArray.exec (x₁.comap (natBank (k := 10) (n := 148) (by norm_num)))
    (v := v) (h := H) (N := L.length) (f := R + 1)
    (by show x₁.regs caHd = H; subst hx₁; wram_simp)
    (by show x₁.regs caCnt = L.length; subst hx₁; wram_simp)
    (by show x₁.regs caFrontier = R + 1; subst hx₁; wram_simp)
    hch₁ (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hfr₂, hcells₂, hmem₂⟩, hout₂⟩
  have hF₂ : y₂.regs caFrontier = R + 1 + L.length := hfr₂
  have g₂ : ∀ q : Fin 148, 134 ≤ q.val → y₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have hm₂ : ∀ a < R + 1, y₂.mem a = Function.update y.mem R L.length a := fun a ha => by
    rw [hmem₂ a ha, em₁]
  have k₂ : ∀ q : Fin 148, 134 ≤ q.val → q ≠ res → q ≠ t → y₂.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, c₁₂, c₁₃, c₁₄⟩ := bank_ne hq
      rw [g₂ q hq]; subst hx₁; wram_simp
  have k₂res : y₂.regs res = R := by rw [g₂ res (by decide)]; subst hx₁; wram_simp
  have hti : time d L.length n b bE = L.length * (bodyTime d n b bE + 2) +
      DichotomyW.ChainToArray.time L.length + 20 := rfl
  wram_exec [hF₂]
  refine ⟨by wram_simp [k₂res]; omega, ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [k₂res]
    refine ⟨by simp only [List.length_map]; omega,
      by rw [hm₂ R (by omega), Function.update_self, List.length_map], fun i hi => ?_⟩
    have hi' : i < L.length := by simpa using hi
    rw [show R + 1 + i = R + 1 + i from rfl, hcells₂ i hi']
    have hget : ((L.map fun l => kerBasis (evalZ l z)).get ⟨i, hi⟩) = kerBasis (evalZ L[i] z) := by
      simp [List.get_eq_getElem]
    rw [hget]
    exact Proj.vecListAt_mono ((hV i hi' hi').mono_mem fun a ha => by
      rw [hm₂ a (by omega), Function.update_of_ne (by omega)]) (by omega)
  · wram_simp; rw [hm₂ a (by omega), Function.update_of_ne (by omega), hMy a ha]
  · wram_simp
    rw [k₂ beta (by decide) (by decide) (by decide), ry beta (by decide) (by decide),
      x₀r beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [k₂ half (by decide) (by decide) (by decide), ry half (by decide) (by decide),
      x₀r half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp
    rw [k₂ pL (by decide) (by decide) (by decide), ry pL (by decide) (by decide),
      x₀r pL (by decide) (by decide) (by decide) (by decide) (by decide), hpL₀]
  · wram_simp
    rw [k₂ pz (by decide) (by decide) (by decide), ry pz (by decide) (by decide),
      x₀r pz (by decide) (by decide) (by decide) (by decide) (by decide), hpZ]
  · wram_simp
    rw [k₂ dd (by decide) (by decide) (by decide), ry dd (by decide) (by decide),
      x₀r dd (by decide) (by decide) (by decide) (by decide) (by decide), hdd]

end IsoSummandsW

/-! ### Level F: products of the selected summand equations -/

namespace IsoSum

variable {d : ℕ}

/-- Whether the index `i` is selected by `I`. -/
def flagAt (L : List (List ℤ)) (I : Finset (Fin L.length)) (i : ℕ) : Bool :=
  if h : i < L.length then decide ((⟨i, h⟩ : Fin L.length) ∈ I) else false

/-- The selection `I` as a word array of flags (`1` for a selected index, `0` otherwise). -/
def flagList (L : List (List ℤ)) (I : Finset (Fin L.length)) : List ℕ :=
  (List.range L.length).map fun i => if flagAt L I i then 1 else 0

/-- The flags of `flagList`. -/
theorem flagList_getD (L : List (List ℤ)) (I : Finset (Fin L.length)) {i : ℕ}
    (hi : i < L.length) : (flagList L I).getD i 0 = if flagAt L I i then 1 else 0 := by
  unfold flagList
  rw [List.getD_map_range _ _ hi]

/-- The product `Π_{i ∈ I} fᵢ(z)` of `summandSumBasisAt`, in increasing order of `i`. -/
def sumMat (L : List (List ℤ)) (z : Mat d) (I : Finset (Fin L.length)) : Mat d :=
  (((List.finRange L.length).filter fun i => decide (i ∈ I)).map fun i => evalZ L[i] z).prod

/-- **`summandSumBasisAt` through `sumMat`** (by definition). -/
theorem summandSumBasisAt_eq (F : Algorithm.FactorOracle) (z : Mat d)
    (I : Finset (Fin (minpolyFactors F z).length)) :
    summandSumBasisAt F z I = kerBasis (sumMat (minpolyFactors F z) z I) := rfl

/-- The product over the selected indices below `k`. -/
def partProd (L : List (List ℤ)) (z : Mat d) (I : Finset (Fin L.length)) (k : ℕ) : Mat d :=
  (((List.range k).filter (flagAt L I)).map fun i => evalZ (L.getD i []) z).prod

/-- The empty product. -/
theorem partProd_zero (L : List (List ℤ)) (z : Mat d) (I : Finset (Fin L.length)) :
    partProd L z I 0 = 1 := rfl

/-- **One more index.** -/
theorem partProd_succ (L : List (List ℤ)) (z : Mat d) (I : Finset (Fin L.length)) (k : ℕ) :
    partProd L z I (k + 1) =
      partProd L z I k * (if flagAt L I k then evalZ (L.getD k []) z else 1) := by
  unfold partProd
  rw [List.range_succ, List.filter_append, List.map_append, List.prod_append]
  congr 1
  by_cases h : flagAt L I k
  · simp [h]
  · simp [h]

/-- **The full product is `sumMat`.** -/
theorem partProd_length (L : List (List ℤ)) (z : Mat d) (I : Finset (Fin L.length)) :
    partProd L z I L.length = sumMat L z I := by
  unfold partProd sumMat
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  congr 1
  have hf : (flagAt L I ∘ Fin.val) = fun i : Fin L.length => decide (i ∈ I) := by
    funext i
    simp [flagAt, i.2]
  rw [hf]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

/-- **The partial products are words** of length at most `k` in the matrices `fᵢ(z)`. -/
theorem isWord_partProd (L : List (List ℤ)) (z : Mat d) (I : Finset (Fin L.length)) (k : ℕ) :
    IsoAlg.IsWord (L.map fun l => evalZ l z) k (partProd L z I k) := by
  refine ⟨((List.range k).filter (flagAt L I)).map fun i => evalZ (L.getD i []) z, ?_, ?_, rfl⟩
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    obtain ⟨-, hfl⟩ := List.mem_filter.1 hi
    have hiL : i < L.length := by
      by_contra h
      simp [flagAt, h] at hfl
    rw [List.getD_eq_getElem _ _ hiL]
    exact List.mem_map.2 ⟨L[i], List.getElem_mem _, rfl⟩

end IsoSum

/-! ### The basis of a sum of summands -/

namespace IsoSumBasisW

/-- The dimension of `IsoIdW` (bank register `IsoIdW.dd`). -/
abbrev idDd : Fin 149 := 0
/-- The frontier of `IsoIdW` (bank register `IsoIdW.frontier`). -/
abbrev idFrontier : Fin 149 := 1
/-- The result of `IsoIdW` (bank register `IsoIdW.res`). -/
abbrev idRes : Fin 149 := 2
/-- The coefficients of `IsoEvalZW` (bank register `IsoEvalZW.pf`). -/
abbrev ezPf : Fin 149 := 121
/-- The matrix of `IsoEvalZW` (bank register `IsoEvalZW.pz`). -/
abbrev ezPz : Fin 149 := 122
/-- The dimension of `IsoEvalZW` (bank register `IsoEvalZW.dd`). -/
abbrev ezDd : Fin 149 := 123
/-- The radix of `IsoEvalZW` (bank register `IsoEvalZW.beta`). -/
abbrev ezBeta : Fin 149 := 124
/-- The half width of `IsoEvalZW` (bank register `IsoEvalZW.half`). -/
abbrev ezHalf : Fin 149 := 125
/-- The frontier of `IsoEvalZW` (bank register `IsoEvalZW.frontier`). -/
abbrev ezFrontier : Fin 149 := 126
/-- The result of `IsoEvalZW` (bank register `IsoEvalZW.res`). -/
abbrev ezRes : Fin 149 := 127
/-- The first factor of `IsoMatMulW` (bank register `IsoMatMulW.pa`). -/
abbrev mmPa : Fin 149 := 90
/-- The second factor of `IsoMatMulW` (bank register `IsoMatMulW.pb`). -/
abbrev mmPb : Fin 149 := 91
/-- The dimension of `IsoMatMulW` (bank register `IsoMatMulW.dd`). -/
abbrev mmDd : Fin 149 := 92
/-- The radix of `IsoMatMulW` (bank register `IsoMatMulW.beta`). -/
abbrev mmBeta : Fin 149 := 93
/-- The half width of `IsoMatMulW` (bank register `IsoMatMulW.half`). -/
abbrev mmHalf : Fin 149 := 94
/-- The frontier of `IsoMatMulW` (bank register `IsoMatMulW.frontier`). -/
abbrev mmFrontier : Fin 149 := 95
/-- The result of `IsoMatMulW` (bank register `IsoMatMulW.res`). -/
abbrev mmRes : Fin 149 := 96
/-- The matrix of `IsoKerBasisW` (bank register `IsoKerBasisW.pa`). -/
abbrev kbPa : Fin 149 := 126
/-- The dimension of `IsoKerBasisW` (bank register `IsoKerBasisW.dd`). -/
abbrev kbDd : Fin 149 := 127
/-- The radix of `IsoKerBasisW` (bank register `IsoKerBasisW.beta`). -/
abbrev kbBeta : Fin 149 := 128
/-- The half width of `IsoKerBasisW` (bank register `IsoKerBasisW.half`). -/
abbrev kbHalf : Fin 149 := 129
/-- The frontier of `IsoKerBasisW` (bank register `IsoKerBasisW.frontier`). -/
abbrev kbFrontier : Fin 149 := 130
/-- The result of `IsoKerBasisW` (bank register `IsoKerBasisW.res`). -/
abbrev kbRes : Fin 149 := 131
/-- The address of the factor list (`IntListListAt`; preserved). -/
abbrev pL : Fin 149 := 134
/-- The address of the flattened matrix `z` (preserved). -/
abbrev pz : Fin 149 := 135
/-- The dimension `d` (preserved). -/
abbrev dd : Fin 149 := 136
/-- The radix (preserved). -/
abbrev beta : Fin 149 := 137
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 149 := 138
/-- The frontier. -/
abbrev frontier : Fin 149 := 139
/-- The result: the address of the kernel basis. -/
abbrev res : Fin 149 := 140
/-- The address of the flags of the selection (`WordsAt`; preserved). -/
abbrev pI : Fin 149 := 141
/-- The number of factors. -/
abbrev nf : Fin 149 := 142
/-- The index of the factor. -/
abbrev kk : Fin 149 := 143
/-- The address of the partial product. -/
abbrev pP : Fin 149 := 144
/-- The address of the matrix `fₖ(z)`. -/
abbrev pE : Fin 149 := 145
/-- Constant one. -/
abbrev one : Fin 149 := 146
/-- Scratch. -/
abbrev t : Fin 149 := 147
/-- The flag of the factor. -/
abbrev fl : Fin 149 := 148

/-- Multiply the partial product by `fₖ(z)` (`IsoEvalZW`, `IsoMatMulW`). -/
def mul : Code .standard 149 := ram[
  t ← pL + one; t ← t + kk; t ← *t;
  ezPf ← t; ezPz ← pz; ezDd ← dd; ezBeta ← beta; ezHalf ← half; ezFrontier ← frontier;
  ⟪IsoEvalZW.program.rename (natBank (by norm_num))⟫;
  pE ← ezRes; frontier ← ezFrontier;
  mmPa ← pP; mmPb ← pE; mmDd ← dd; mmBeta ← beta; mmHalf ← half; mmFrontier ← frontier;
  ⟪IsoMatMulW.program.rename (natBank (by norm_num))⟫;
  pP ← mmRes; frontier ← mmFrontier ]

/-- Factor `k`: multiply when it is selected. -/
def body : Code .standard 149 := ram[
  fl ← pI + kk; fl ← *fl; if fl = one then [ ⟪mul⟫ ] else [ fl ← fl ]; kk ← kk + one ]

/-- **The basis of the sum of the selected summands** (`summandSumBasisAt`): the product of the
selected `fᵢ(z)` in increasing order of `i`, starting from the identity (`IsoIdW`), then its
kernel basis (`IsoKerBasisW`). -/
def program : Code .standard 149 := ram[
  one ← #1; nf ← *pL; idDd ← dd; idFrontier ← frontier;
  ⟪IsoIdW.program.rename (natBank (by norm_num))⟫;
  pP ← idRes; frontier ← idFrontier; kk ← #0;
  while kk < nf do [ ⟪body⟫ ];
  kbPa ← pP; kbDd ← dd; kbBeta ← beta; kbHalf ← half; kbFrontier ← frontier;
  ⟪IsoKerBasisW.program.rename (natBank (by norm_num))⟫;
  res ← kbRes; frontier ← kbFrontier ]

/-- The instruction bound of a multiplication, for factors of at most `n` coefficients, powers
and coefficients at most `2 ^ b`, and partial products at most `2 ^ bP`. -/
def mulTime (d n b bP : ℕ) : ℕ :=
  IsoEvalZW.time d n b + IsoMatMulW.time d (2 * (bP + 1)) (2 * (bP + 1)) + 20

/-- The cells allocated by a multiplication. -/
def mulAlloc (d n b bP : ℕ) : ℕ :=
  IsoEvalZW.alloc d n b + IsoMatMulW.alloc d (2 * (bP + 1)) (2 * (bP + 1))

/-- The instruction bound, for `m` factors. -/
def time (d m n b bP : ℕ) : ℕ :=
  IsoIdW.time d + m * (mulTime d n b bP + 8) + IsoKerBasisW.time d bP + 30

/-- The cells allocated at the frontier. -/
def alloc (d m n b bP : ℕ) : ℕ :=
  IsoIdW.alloc d + m * mulAlloc d n b bP + IsoKerBasisW.alloc d bP

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 149} (hq : 134 ≤ q.val) :
    q ≠ idDd ∧ q ≠ idFrontier ∧ q ≠ ezPf ∧ q ≠ ezPz ∧ q ≠ ezDd ∧ q ≠ ezBeta ∧ q ≠ ezHalf ∧
      q ≠ ezFrontier ∧ q ≠ mmPa ∧ q ≠ mmPb ∧ q ≠ mmDd ∧ q ≠ mmBeta ∧ q ≠ mmHalf ∧
      q ≠ mmFrontier ∧ q ≠ kbPa ∧ q ≠ kbDd ∧ q ≠ kbBeta ∧ q ≠ kbHalf ∧ q ≠ kbFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

set_option maxHeartbeats 4000000 in
/-- **One multiplication**: `P · fₖ(z)`. -/
theorem mul_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 149) {d : ℕ} {z P : Mat d} {l : List ℤ}
    {n b bP F pL₀ k : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hdd : y.regs dd = d)
    (hF : y.regs frontier = F) (hone : y.regs one = 1) (hkk : y.regs kk = k)
    (hpL : y.regs pL = pL₀) (hl : IntListAt w y.mem (y.mem (pL₀ + 1 + k)) l F)
    (hz : VecAt w y.mem (y.regs pz) (flatEquiv d z) F)
    (hP : VecAt w y.mem (y.regs pP) (flatEquiv d P) F)
    (hln : l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hPb : ∀ r s, (P r s).num.natAbs ≤ 2 ^ bP ∧ (P r s).den ≤ 2 ^ bP)
    (hEb : ∀ r s, ((evalZ l z) r s).num.natAbs ≤ 2 ^ bP ∧ ((evalZ l z) r s).den ≤ 2 ^ bP)
    (hfit : Fits w (F + mulAlloc d n b bP)) (hf1 : Fits w (pL₀ + 1 + k)) :
    ∃ y', ExecWithin w mul y y' (mulTime d n b bP) ∧
      VecAt w y'.mem (y'.regs pP) (flatEquiv d (P * evalZ l z)) (y'.regs frontier) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + mulAlloc d n b bP ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin 149, 134 ≤ q.val → q ≠ frontier → q ≠ pP → q ≠ pE → q ≠ t →
        y'.regs q = y.regs q := by
  obtain ⟨PZ, hPZ⟩ : ∃ p, y.regs pz = p := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y.regs pP = p := ⟨_, rfl⟩
  obtain ⟨PF, hPF⟩ : ∃ p, y.mem (pL₀ + 1 + k) = p := ⟨_, rfl⟩
  rw [hPZ] at hz
  rw [hPP] at hP
  rw [hPF] at hl
  have hma : mulAlloc d n b bP = IsoEvalZW.alloc d n b +
      IsoMatMulW.alloc d (2 * (bP + 1)) (2 * (bP + 1)) := rfl
  have hAl : IsoEvalZW.alloc d l.length b ≤ IsoEvalZW.alloc d n b := IsoSumMono.evalZ_alloc_le hln
  have hTl : IsoEvalZW.time d l.length b ≤ IsoEvalZW.time d n b := IsoSumMono.evalZ_time_le hln
  have hf0 : Fits w (pL₀ + 1) := hf1.of_le (by omega)
  unfold mul
  wram_exec [hpL, hone, hkk, hPF, hPZ, hdd, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (IsoEvalZW.exec hw (x₁.comap (natBank (k := 131) (n := 149) (by norm_num)))
    (z := z) (l := l) (b := b) (f := F)
    (by show x₁.regs ezBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs ezHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs ezFrontier = F; subst hx₁; wram_simp)
    (by show x₁.regs ezDd = d; subst hx₁; wram_simp)
    (by show VecAt w x₁.mem (x₁.regs ezPz) _ F; rw [em₁]; subst hx₁; wram_simp; exact hz)
    (by show IntListAt w x₁.mem (x₁.regs ezPf) l F; rw [em₁]; subst hx₁; wram_simp; exact hl)
    (fun i hi => hbits i (hi.trans hln)) hcoef (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hlo₁R, hA₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PE, hPE⟩ : ∃ p, y₁.regs ezRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs ezFrontier = F' := ⟨_, rfl⟩
  have hA₁' : VecAt w y₁.mem PE (flatEquiv d (evalZ l z)) F₁ := hPE ▸ hF₁ ▸ hA₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + IsoEvalZW.alloc d l.length b := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 149, 134 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin 149, 134 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := fun q hq h₁ => by
    obtain ⟨-, -, c₃, c₄, c₅, c₆, c₇, c₈, -⟩ := bank_ne hq
    rw [g₁ q hq]; subst hx₁; wram_simp
  have hPb' := fun r s => IsoAlg.ratBits_le_of_two_pow hw (hPb r s)
  have hEb' := fun r s => IsoAlg.ratBits_le_of_two_pow hw (hEb r s)
  wram_exec [hPE, hF₁, k₁ pP (by decide) (by decide), hPP, k₁ dd (by decide) (by decide), hdd,
    k₁ beta (by decide) (by decide), hbeta, k₁ half (by decide) (by decide), hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IsoMatMulW.exec hw (x₂.comap (natBank (k := 107) (n := 149) (by norm_num)))
    (A := P) (B := evalZ l z) (f := F₁) (β := 2 * (bP + 1)) (ℓ := 2 * (bP + 1))
    (by show x₂.regs mmBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mmHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs mmFrontier = F₁; subst hx₂; wram_simp)
    (by show x₂.regs mmDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs mmPa) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hP.mono_mem fun a ha => hm₁ a ha).mono hlo₁')
    (by show VecAt w x₂.mem (x₂.regs mmPb) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hA₁')
    (fun r s => (hPb' r s).1) (fun r s => (hPb' r s).2) (fun r s => (hEb' r s).1)
    (fun r s => (hEb' r s).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mmRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mmFrontier = F' := ⟨_, rfl⟩
  have hV₂' : VecAt w y₂.mem F₁ (flatEquiv d (P * evalZ l z)) F₂ := (hF₂ ▸ hV₂).2.1
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + IsoMatMulW.alloc d (2 * (bP + 1)) (2 * (bP + 1)) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 149, 134 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂ : ∀ q : Fin 149, 134 ≤ q.val → q ≠ t → q ≠ pE → q ≠ frontier →
      y₂.regs q = y.regs q := fun q hq h₁ h₂ h₃ => by
    obtain ⟨-, -, -, -, -, -, -, -, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, -⟩ := bank_ne hq
    rw [g₂ q hq]; subst hx₂; wram_simp; exact k₁ q hq h₁
  wram_exec [hr₂, hF₂]
  refine ⟨by unfold mulTime; omega, by wram_simp; exact hV₂', by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha],
    fun q hq h₁ h₂ h₃ h₄ => ?_⟩
  wram_simp; exact k₂ q hq h₄ h₃ h₁

/-- The registers written by the loop. -/
def loopRegs : List (Fin 149) := [frontier, kk, pP, pE, t, fl]

/-- The invariant of the loop after `k` factors: the product of the selected factors below `k`. -/
def Inv (w : ℕ) {d : ℕ} (z : Mat d) (L : List (List ℤ)) (I : Finset (Fin L.length))
    (F₀ E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 149) (k : ℕ) (y : Data 149) : Prop :=
  (∀ q : Fin 149, 134 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + k * E ∧ (∀ a < F₀, y.mem a = M₀ a) ∧
    VecAt w y.mem (y.regs pP) (flatEquiv d (IsoSum.partProd L z I k)) (y.regs frontier)

/-- The heights of the partial products and of the factors `fᵢ(z)`. -/
theorem word_bounds {d : ℕ} {z : Mat d} {L : List (List ℤ)} {DE NE : ℕ} (hDE : 0 < DE)
    (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE) {A : Mat d} {k : ℕ}
    (hA : IsoAlg.IsWord (L.map fun l => evalZ l z) k A) (hk : k ≤ L.length) (r s : Fin d) :
    (A r s).num.natAbs ≤ 2 ^ IsoAlg.wordBits d DE NE L.length ∧
      (A r s).den ≤ 2 ^ IsoAlg.wordBits d DE NE L.length := by
  have hgen : ∀ g ∈ L.map (fun l => evalZ l z), IsoAlg.Scaled g DE NE := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    exact hE l hl
  exact (hA.mono hk).num_den_le_two_pow hDE hgen r s

set_option maxHeartbeats 4000000 in
/-- **One factor.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {d : ℕ} {z : Mat d} {L : List (List ℤ)}
    {I : Finset (Fin L.length)} {n b DE NE bP F₀ pL₀ pZ pI₀ : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 149}
    (hbP : IsoAlg.wordBits d DE NE L.length = bP) (hz₀ : VecAt w M₀ pZ (flatEquiv d z) F₀) (hL₀ : IntListListAt w M₀ pL₀ L F₀)
    (hI₀ : WordsAt M₀ pI₀ (IsoSum.flagList L I) F₀)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE)
    (hpL : x₀.regs pL = pL₀) (hpz : x₀.regs pz = pZ) (hpI : x₀.regs pI = pI₀)
    (hdd : x₀.regs dd = d) (hbeta : x₀.regs beta = radix w) (hhalf : x₀.regs half = w / 2)
    (hone : x₀.regs one = 1)
    (hfit : Fits w (F₀ + L.length * mulAlloc d n b bP)) (y : Data 149)
    (hy : Inv w z L I F₀ (mulAlloc d n b bP) M₀ x₀ (y.regs kk) y)
    (hlt : y.regs kk < L.length) :
    ∃ y', ExecWithin w body y y' (mulTime d n b bP + 6) ∧
      Inv w z L I F₀ (mulAlloc d n b bP) M₀ x₀ (y.regs kk + 1) y' ∧
      y'.regs kk = y.regs kk + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, y.regs kk = k := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  obtain ⟨hfz, hF₀, hFE, hM, hP⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hFE hP
  have r : ∀ q : Fin 149, 134 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hfz
  have y_pL : y.regs pL = pL₀ := by rw [r pL (by decide) (by decide), hpL]
  have y_pz : y.regs pz = pZ := by rw [r pz (by decide) (by decide), hpz]
  have y_pI : y.regs pI = pI₀ := by rw [r pI (by decide) (by decide), hpI]
  have y_dd : y.regs dd = d := by rw [r dd (by decide) (by decide), hdd]
  have y_beta : y.regs beta = radix w := by rw [r beta (by decide) (by decide), hbeta]
  have y_half : y.regs half = w / 2 := by rw [r half (by decide) (by decide), hhalf]
  have y_one : y.regs one = 1 := by rw [r one (by decide) (by decide), hone]
  have hkE : (k + 1) * mulAlloc d n b bP ≤ L.length * mulAlloc d n b bP :=
    Nat.mul_le_mul_right _ hlt
  have hsk : (k + 1) * mulAlloc d n b bP = k * mulAlloc d n b bP + mulAlloc d n b bP :=
    Nat.succ_mul _ _
  have hpIk : pI₀ + k < F₀ := by
    have := hI₀.1
    have hl : (IsoSum.flagList L I).length = L.length := by simp [IsoSum.flagList]
    omega
  have hflag : y.mem (pI₀ + k) = if IsoSum.flagAt L I k then 1 else 0 := by
    rw [hM _ hpIk, hI₀.2 k (by simp [IsoSum.flagList]; omega), IsoSum.flagList_getD L I hlt]
  have hf₁ : Fits w (pI₀ + k) := hfit.of_le (by omega)
  have hf₂ : Fits w (k + 1) := hfit.of_le (by omega)
  have hpLk : pL₀ + 1 + k < F₀ := by have := hL₀.1; omega
  have hf₃ : Fits w (pL₀ + 1 + k) := hfit.of_le (by omega)
  by_cases hsel : IsoSum.flagAt L I k = true
  · -- selected: multiply
    rw [ite_eq_left hsel] at hflag
    have hl : IntListAt w y.mem (y.mem (pL₀ + 1 + k)) L[k] F := by
      rw [hM _ hpLk]
      exact IsoSum.intListAt_mono ((hL₀.2.2 k hlt).mono_mem fun a ha => hM a ha) hF₀
    have hzF : VecAt w y.mem (y.regs pz) (flatEquiv d z) F := by
      rw [y_pz]; exact (hz₀.mono_mem fun a ha => hM a ha).mono hF₀
    have hPb := word_bounds hDE hE (IsoSum.isWord_partProd L z I k) hlt.le
    have hEb := word_bounds hDE hE (IsoAlg.IsWord.of_mem (List.mem_map.2 ⟨L[k], List.getElem_mem _,
      rfl⟩)) (by omega)
    rw [hbP] at hPb hEb
    unfold body
    wram_exec [y_pI, hk, hflag, y_one]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have r₁ : ∀ q : Fin 149, q ≠ fl → y₁.regs q = y.regs q := by
      intro q hq; subst hy₁; wram_simp
    wram_call (mul_exec hw y₁ (z := z) (P := IsoSum.partProd L z I k) (l := L[k]) (n := n)
      (b := b) (bP := bP) (F := F) (pL₀ := pL₀) (k := k)
      (by rw [r₁ beta (by decide), y_beta]) (by rw [r₁ half (by decide), y_half])
      (by rw [r₁ dd (by decide), y_dd]) (by rw [r₁ frontier (by decide), hF])
      (by rw [r₁ one (by decide), y_one]) (by rw [r₁ kk (by decide), hk])
      (by rw [r₁ pL (by decide), y_pL]) (by rw [em₁]; exact hl)
      (by rw [em₁, r₁ pz (by decide)]; exact hzF)
      (by rw [em₁, r₁ pP (by decide)]; exact hP)
      (hlen _ (List.getElem_mem _)) hbits (hcoef _ (List.getElem_mem _)) hPb hEb
      (hfit.of_le (by omega)) hf₃)
      with y₂ ⟨hP₂, hlo₂, hhi₂, hm₂, hk₂⟩
    have y₂kk : y₂.regs kk = k := by
      rw [hk₂ kk (by decide) (by decide) (by decide) (by decide) (by decide), r₁ kk (by decide),
        hk]
    have y₂one : y₂.regs one = 1 := by
      rw [hk₂ one (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ one (by decide), y_one]
    wram_exec [y₂kk, y₂one]
    have hprod : IsoSum.partProd L z I (k + 1) = IsoSum.partProd L z I k * evalZ L[k] z := by
      rw [IsoSum.partProd_succ, ite_eq_left hsel, List.getD_eq_getElem _ _ hlt]
    refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; rw [hm₂ a (by omega), em₁, hM a ha], ?_⟩, by wram_simp⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
      wram_simp
      rw [hk₂ q hq b₁ b₃ b₄ b₅, r₁ q b₆, r q hq hS]
    · wram_simp; rw [hprod]; exact hP₂
  · -- not selected
    rw [ite_eq_right hsel] at hflag
    unfold body
    wram_exec [y_pI, hk, hflag, y_one]
    have hprod : IsoSum.partProd L z I (k + 1) = IsoSum.partProd L z I k := by
      rw [IsoSum.partProd_succ, ite_eq_right hsel, mul_one]
    refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hM a ha, ?_⟩, by wram_simp⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
      wram_simp
      exact r q hq hS
    · wram_simp; rw [hprod, hF]; exact hP

set_option maxHeartbeats 4000000 in
/-- **The basis of a sum of summands on the word RAM (Lemma 15, `summandSumBasisAt`).** For a
list `L` of integer coefficient lists at `pL` (`IntListListAt`), a `d × d` matrix `z` flattened at
`pz` and the flags of a selection `I` at `pI` (`WordsAt` of `IsoSum.flagList L I`), all below the
frontier `f`, `d` in `dd`, the radix in `beta`, `w / 2` in `half`, every member of `L` of length at
most `n`, numerators and denominators of the entries of `z^0, …, z^n` and of the coefficients at
most `2 ^ b`, every matrix `fᵢ(z)` scaled by `DE ≥ 1` to integers of absolute value at most `NE`
(`IsoAlg.Scaled`), and `f + alloc d |L| n b bP` fitting a word (`bP = wordBits d DE NE |L|`),
the program writes the kernel basis of `Π_{i ∈ I} fᵢ(z)` (`kerBasis (IsoSum.sumMat L z I)`; for
`L = minpolyFactors F z` this is `summandSumBasisAt F z I`) at the address in `res`, at or above
`f`, within `time d |L| n b bP` instructions. Memory below `f`, the radix, `half`, `pL`, `pz`,
`pI` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 149) {d : ℕ} {z : Mat d} {L : List (List ℤ)}
    {I : Finset (Fin L.length)} {n b DE NE f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hz : VecAt w x.mem (x.regs pz) (flatEquiv d z) f)
    (hL : IntListListAt w x.mem (x.regs pL) L f)
    (hI : WordsAt x.mem (x.regs pI) (IsoSum.flagList L I) f)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE)
    (hfit : Fits w (f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length))) :
    ∃ y, ExecWithin w program x y (time d L.length n b (IsoAlg.wordBits d DE NE L.length)) ∧
      f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (kerBasis (IsoSum.sumMat L z I)).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pL = x.regs pL ∧ y.regs pz = x.regs pz ∧ y.regs pI = x.regs pI ∧
      y.regs dd = d := by
  obtain ⟨pL₀, hpL₀⟩ : ∃ p, x.regs pL = p := ⟨_, rfl⟩
  obtain ⟨pZ, hpZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  obtain ⟨pI₀, hpI₀⟩ : ∃ p, x.regs pI = p := ⟨_, rfl⟩
  rw [hpL₀] at hL ⊢
  rw [hpZ] at hz ⊢
  rw [hpI₀] at hI ⊢
  obtain ⟨bP, hbP⟩ : ∃ v, IsoAlg.wordBits d DE NE L.length = v := ⟨_, rfl⟩
  rw [hbP] at hfit ⊢
  have hal : alloc d L.length n b bP =
      IsoIdW.alloc d + L.length * mulAlloc d n b bP + IsoKerBasisW.alloc d bP := rfl
  have hti : time d L.length n b bP =
      IsoIdW.time d + L.length * (mulTime d n b bP + 8) + IsoKerBasisW.time d bP + 30 := rfl
  rw [hal] at hfit ⊢
  rw [hti]
  have hlen₀ : x.mem pL₀ = L.length := hL.2.1
  have h1 : Fits w 1 := hfit.of_le (by unfold IsoIdW.alloc; omega)
  unfold program
  wram_exec [hpL₀, hlen₀, hdd, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IsoIdW.exec hw (x₁.comap (natBank (k := 14) (n := 149) (by norm_num))) (d := d)
    (F := f) (by show x₁.regs idDd = d; subst hx₁; wram_simp [hdd])
    (by show x₁.regs idFrontier = f; subst hx₁; wram_simp [hf]) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hr₁ : y₁.regs idRes = f + 11 := hres₁
  have hF₁ : y₁.regs idFrontier = f + IsoIdW.alloc d := hfr₁
  have hV₁' : VecAt w y₁.mem (f + 11) (flatEquiv d (1 : Mat d)) (f + IsoIdW.alloc d) :=
    (hF₁ ▸ hV₁).2.1
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 149, 134 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁ : ∀ q : Fin 149, 134 ≤ q.val → q ≠ one → q ≠ nf → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      obtain ⟨c₁, c₂, -⟩ := bank_ne hq
      rw [g₁ q hq]; subst hx₁; wram_simp
  have k₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp
  have k₁nf : y₁.regs nf = L.length := by rw [g₁ nf (by decide)]; subst hx₁; wram_simp
  set F₀ := f + IsoIdW.alloc d with hF₀def
  wram_exec [hr₁, hF₁]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = y₁.mem := by subst hx₀; rfl
  have x₀kk : x₀.regs kk = 0 := by subst hx₀; wram_simp
  have x₀r : ∀ q : Fin 149, 134 ≤ q.val → q ≠ pP → q ≠ frontier → q ≠ kk →
      x₀.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃; subst hx₀; wram_simp
  have x₀fr : x₀.regs frontier = F₀ := by subst hx₀; wram_simp
  have x₀pP : x₀.regs pP = f + 11 := by subst hx₀; wram_simp
  have hx₀ : ∀ q : Fin 149, 134 ≤ q.val → q ≠ pP → q ≠ frontier → q ≠ kk → q ≠ one →
      q ≠ nf → x₀.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [x₀r q hq h₁ h₂ h₃, k₁ q hq h₄ h₅]
  have hM₀ : ∀ a < F₀, x₀.mem a = y₁.mem a := fun a _ => by rw [em₀]
  have hI₀ : Inv w z L I F₀ (mulAlloc d n b bP) y₁.mem x₀ (x₀.regs kk) x₀ := by
    rw [x₀kk]
    refine ⟨fun _ _ _ => rfl, by rw [x₀fr], by rw [x₀fr]; omega, hM₀, ?_⟩
    rw [x₀pP, x₀fr, IsoSum.partProd_zero, em₀]
    exact hV₁'
  have hz₀ : VecAt w y₁.mem pZ (flatEquiv d z) F₀ := (hz.mono_mem fun a ha => hm₁ a ha).mono
    (by omega)
  have hL₀ : IntListListAt w y₁.mem pL₀ L F₀ :=
    IsoSum.intListListAt_mono (hL.mono_mem fun a ha => hm₁ a ha) (by omega)
  have hW₀ : WordsAt y₁.mem pI₀ (IsoSum.flagList L I) F₀ :=
    ⟨by have := hI.1; omega, fun a ha => by rw [hm₁ _ (by have := hI.1; omega)]; exact hI.2 a ha⟩
  obtain ⟨y, hy, hIy, hkky⟩ := ExecWithin.loop_count (index := kk) (limit := nf) (N := L.length)
    (body := ram[ ⟪body⟫ ]) (Inv w z L I F₀ (mulAlloc d n b bP) y₁.mem x₀)
    (fun y hy => by
      rw [hy.1 nf (by decide) (by decide), x₀r nf (by decide) (by decide) (by decide)
        (by decide), k₁nf])
    (body_step hw (pL₀ := pL₀) (pZ := pZ) (pI₀ := pI₀) (M₀ := y₁.mem) (x₀ := x₀) hbP hz₀ hL₀ hW₀
      hlen hbits hcoef hDE hE
      (by rw [hx₀ pL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpL₀])
      (by rw [hx₀ pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpZ])
      (by rw [hx₀ pI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpI₀])
      (by rw [hx₀ dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hdd])
      (by rw [hx₀ beta (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hbeta])
      (by rw [hx₀ half (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hhalf])
      (by rw [x₀r one (by decide) (by decide) (by decide) (by decide), k₁one])
      (hfit.of_le (by omega)))
    (by rw [x₀kk]; exact Nat.zero_le _) hI₀
  rw [x₀kk, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfz, hFy₀, hFy, hMy, hPy⟩ := hIy
  obtain ⟨R, hR⟩ : ∃ R, y.regs frontier = R := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y.regs pP = p := ⟨_, rfl⟩
  rw [hR] at hFy₀ hFy hPy
  rw [hPP, IsoSum.partProd_length] at hPy
  have ry : ∀ q : Fin 149, 134 ≤ q.val → q ∉ loopRegs → q ≠ one → q ≠ nf →
      y.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    have h₁' := h₁
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h₁'
    obtain ⟨b₁, b₂, b₃, -⟩ := h₁'
    rw [hfz q hq h₁, hx₀ q hq b₃ b₁ b₂ h₂ h₃]
  have hPb : ∀ r s, ((IsoSum.sumMat L z I) r s).num.natAbs ≤ 2 ^ bP ∧
      ((IsoSum.sumMat L z I) r s).den ≤ 2 ^ bP := by
    rw [← IsoSum.partProd_length, ← hbP]
    exact word_bounds hDE hE (IsoSum.isWord_partProd L z I L.length) le_rfl
  wram_exec [hPP, ry dd (by decide) (by decide) (by decide) (by decide), hdd,
    ry beta (by decide) (by decide) (by decide) (by decide), hbeta,
    ry half (by decide) (by decide) (by decide) (by decide), hhalf, hR]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  wram_call (IsoKerBasisW.exec hw (x₂.comap (natBank (k := 134) (n := 149) (by norm_num)))
    (A := IsoSum.sumMat L z I) (b := bP) (f := R)
    (by show x₂.regs kbBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs kbHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs kbFrontier = R; subst hx₂; wram_simp)
    (by show x₂.regs kbDd = d; subst hx₂; wram_simp)
    (by show VecAt w x₂.mem (x₂.regs kbPa) _ R; rw [em₂]; subst hx₂; wram_simp; exact hPy)
    hPb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hlo₃R, hK₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨RK, hRK⟩ : ∃ p, y₃.regs kbRes = p := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs kbFrontier = F' := ⟨_, rfl⟩
  have hK₃' : VecListAt w y₃.mem RK (kerBasis (IsoSum.sumMat L z I)).get F₃ := hRK ▸ hF₃ ▸ hK₃
  have hlo₃R' : R ≤ RK := hRK ▸ hlo₃R
  have hlo₃' : R ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ R + IsoKerBasisW.alloc d bP := hF₃ ▸ hhi₃
  have hm₃ : ∀ a < R, y₃.mem a = y.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
  have g₃ : ∀ q : Fin 149, 134 ≤ q.val → y₃.regs q = x₂.regs q := fun q hq =>
    hout₃ q (natBank_ne _ hq)
  have k₃ : ∀ q : Fin 149, 134 ≤ q.val → q ∉ loopRegs → q ≠ one → q ≠ nf →
      y₃.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, c₁₅, c₁₆, c₁₇, c₁₈, c₁₉⟩ := bank_ne hq
    rw [g₃ q hq]; subst hx₂; wram_simp; exact ry q hq h₁ h₂ h₃
  have hT8 : L.length * (mulTime d n b bP + 6 + 2) = L.length * (mulTime d n b bP + 8) := by
    ring
  wram_exec [hRK, hF₃]
  refine ⟨by wram_simp; omega, by wram_simp; exact hK₃', by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [hm₃ a (by omega), hMy a (by omega), hm₁ a ha]
  · wram_simp
    rw [k₃ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  · wram_simp
    rw [k₃ half (by decide) (by decide) (by decide) (by decide), hhalf]
  · wram_simp
    rw [k₃ pL (by decide) (by decide) (by decide) (by decide), hpL₀]
  · wram_simp
    rw [k₃ pz (by decide) (by decide) (by decide) (by decide), hpZ]
  · wram_simp
    rw [k₃ pI (by decide) (by decide) (by decide) (by decide), hpI₀]
  · wram_simp
    rw [k₃ dd (by decide) (by decide) (by decide) (by decide), hdd]

/-- **The basis of a sum of summands on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 149 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d : ℕ} {z : Mat d} {L : List (List ℤ)} {I : Finset (Fin L.length)}
    {n b DE NE f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d)
    (hz : VecAt w x.mem (x.regs (g pz)) (flatEquiv d z) f)
    (hL : IntListListAt w x.mem (x.regs (g pL)) L f)
    (hI : WordsAt x.mem (x.regs (g pI)) (IsoSum.flagList L I) f)
    (hlen : ∀ l ∈ L, l.length ≤ n)
    (hbits : ∀ i ≤ n, ∀ r s, ((z ^ i) r s).num.natAbs ≤ 2 ^ b ∧ ((z ^ i) r s).den ≤ 2 ^ b)
    (hcoef : ∀ l ∈ L, ∀ c ∈ l, c.natAbs ≤ 2 ^ b)
    (hDE : 0 < DE) (hE : ∀ l ∈ L, IsoAlg.Scaled (evalZ l z) DE NE)
    (hfit : Fits w (f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time d L.length n b (IsoAlg.wordBits d DE NE L.length)) ∧
      f ≤ y.regs (g res) ∧
      VecListAt w y.mem (y.regs (g res)) (kerBasis (IsoSum.sumMat L z I)).get
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc d L.length n b (IsoAlg.wordBits d DE NE L.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pL) = x.regs (g pL) ∧ y.regs (g pz) = x.regs (g pz) ∧
      y.regs (g pI) = x.regs (g pI) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hdd hz hL hI hlen hbits hcoef hDE hE hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end IsoSumBasisW

end SingleExponentialLIP.WordRAM
