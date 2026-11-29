import ShortestVectorLIP.WordRAM.Lattice.HNFModW2

/-!
# The Hermite normal form modulo the determinant on the word RAM, III: the Euclid pass

The third part of the word-RAM implementation of `Algorithm.hnfModOracle` (the cited oracle
[KB79] of Lemma 1 of the paper): lists of columns in memory, and the Euclid pass
`Algorithm.hnfModCombine d i acc C` of a level of phase 1, in which the accumulator meets the
explicit columns in list order. It proves no numbered lemma of the paper.

## Representation

* `HnfModColListAt w m p C f`: a list `C` of columns at `p`: the cells `p, …, p + |C| − 1` hold
  pointers to the columns (`HnfModColAt`).
* `HnfModColPrefixAt w m p H s f`: the first `s` columns of `H : Vector (Vector ℤ k) k` at `p`.

Lists grow by copying: `HNFModAppendW` writes at the frontier a copy of an array of `n` words
followed by one more word (cslib-frontier's `ArrayCopy`). Nothing is written below the frontier,
so every structure below it stays valid (`HnfModColListAt.append`, `HnfModColPrefixAt.append`).
Since a column produced by Euclid's loop may be one of its inputs, writing pointers into an array
allocated before the loop would need an argument for every such column; copying avoids it, at a
cost of `O(k)` instructions per column, `O(k²)` per pass.

## Programs

* `HNFModAppendW.program` (14 registers; `ArrayCopy` in the bank `0, …, 6`).
* `HNFModCombineW.program` (105 registers; `HNFModEuclidW` in the bank `0, …, 91`,
  `HNFModAppendW` in the bank `0, …, 13`): for `j = 0, …, k − 1`, Euclid's loop on the
  accumulator and the explicit column `j`; the first result is the new accumulator and the second
  is appended to the list of outputs. This is `Algorithm.hnfModCombine_take_succ`.

## Costs

`HNFModCombineW.time k K = k (HNFModEuclidW.time k K + 7 k + 40) + 10` instructions and
`HNFModCombineW.alloc k K = k (HNFModEuclidW.alloc k K + k + 1)` cells, for `K = ⌊log₂ d⌋ + 1`.

## Main results

* `HNFModAppendW.exec`, `HnfModColListAt.append`, `HnfModColPrefixAt.append`.
* `HNFModCombineW.exec`, `HNFModCombineW.exec_rename`: the Euclid pass on the word RAM.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

variable {k : ℕ}

/-! ### Lists of columns -/

/-- A list `C` of columns at `p`: the cells `p, …, p + |C| − 1` hold pointers to the columns
(`HnfModColAt`), all below `f`. -/
def HnfModColListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (C : List (Vector ℤ k)) (f : ℕ) : Prop :=
  p + C.length ≤ f ∧ ∀ (j : ℕ) (hj : j < C.length), HnfModColAt w m (m (p + j)) C[j] f

/-- The first `s` columns of `H` at `p`: the cells `p, …, p + s − 1` hold pointers to them, all
below `f`. -/
def HnfModColPrefixAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (H : Vector (Vector ℤ k) k) (s f : ℕ) :
    Prop :=
  p + s ≤ f ∧ ∀ (j : ℕ) (hj : j < k), j < s → HnfModColAt w m (m (p + j)) H[j] f

section Lists

variable {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ}

/-- **Frame.** -/
theorem HnfModColListAt.mono_mem {C : List (Vector ℤ k)} (h : HnfModColListAt w m p C f)
    (hm : ∀ a < f, m' a = m a) : HnfModColListAt w m' p C f :=
  ⟨h.1, fun j hj => by
    rw [hm (p + j) (by have := h.1; omega)]
    exact (h.2 j hj).mono_mem hm⟩

/-- Raising the bound. -/
theorem HnfModColListAt.mono {C : List (Vector ℤ k)} {f' : ℕ} (h : HnfModColListAt w m p C f)
    (hf : f ≤ f') : HnfModColListAt w m p C f' :=
  ⟨h.1.trans hf, fun j hj => (h.2 j hj).mono hf⟩

/-- **Frame.** -/
theorem HnfModColPrefixAt.mono_mem {H : Vector (Vector ℤ k) k} {s : ℕ}
    (h : HnfModColPrefixAt w m p H s f) (hm : ∀ a < f, m' a = m a) :
    HnfModColPrefixAt w m' p H s f :=
  ⟨h.1, fun j hj hjs => by
    rw [hm (p + j) (by have := h.1; omega)]
    exact (h.2 j hj hjs).mono_mem hm⟩

/-- Raising the bound. -/
theorem HnfModColPrefixAt.mono {H : Vector (Vector ℤ k) k} {s f' : ℕ}
    (h : HnfModColPrefixAt w m p H s f) (hf : f ≤ f') : HnfModColPrefixAt w m p H s f' :=
  ⟨h.1.trans hf, fun j hj hjs => (h.2 j hj hjs).mono hf⟩

/-- The empty list. -/
theorem HnfModColListAt.nil (hp : p ≤ f) : HnfModColListAt w m p ([] : List (Vector ℤ k)) f :=
  ⟨by simpa using hp, fun j hj => absurd hj (by simp)⟩

/-- The empty prefix. -/
theorem HnfModColPrefixAt.zero {H : Vector (Vector ℤ k) k} (hp : p ≤ f) :
    HnfModColPrefixAt w m p H 0 f :=
  ⟨by simpa using hp, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- **Appending a column to a list**: the copy of the pointer cells of `C` at `F`, followed by a
pointer to a column `c`, all below `F`. -/
theorem HnfModColListAt.append {s F P : ℕ} {C : List (Vector ℤ k)} {c : Vector ℤ k}
    (hC : HnfModColListAt w m s C F) (hc : HnfModColAt w m P c F) :
    HnfModColListAt w (Function.update (ArrayCopy.copyPrefix m s F C.length) (F + C.length) P)
      F (C ++ [c]) (F + C.length + 1) := by
  have hm : ∀ a < F, Function.update (ArrayCopy.copyPrefix m s F C.length) (F + C.length) P a =
      m a := fun a ha => by
    rw [Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega)]
  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
  · rw [Function.update_of_ne (by omega), ArrayCopy.copyPrefix_read hj', List.getElem_append_left hj']
    exact ((hC.2 j hj').mono_mem hm).mono (by omega)
  · rw [Function.update_self]
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    exact (hc.mono_mem hm).mono (by omega)

/-- **Appending a column to a prefix**: the copy of the first `s` pointer cells at `F`, followed
by a pointer to the column `s` of `H'`, which agrees with `H` before `s`. -/
theorem HnfModColPrefixAt.append {q F P s : ℕ} {H H' : Vector (Vector ℤ k) k}
    (hH : HnfModColPrefixAt w m q H s F) (hs : s < k) (hc : HnfModColAt w m P H'[s] F)
    (hHH : ∀ (j : ℕ) (hj : j < k), j < s → H'[j] = H[j]) :
    HnfModColPrefixAt w (Function.update (ArrayCopy.copyPrefix m q F s) (F + s) P) F H' (s + 1)
      (F + s + 1) := by
  have hm : ∀ a < F, Function.update (ArrayCopy.copyPrefix m q F s) (F + s) P a = m a :=
    fun a ha => by rw [Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega)]
  refine ⟨by omega, fun j hj hjs => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hjs with hj' | rfl
  · rw [Function.update_of_ne (by omega), ArrayCopy.copyPrefix_read hj', hHH j hj hj']
    exact ((hH.2 j hj hj').mono_mem hm).mono (by omega)
  · rw [Function.update_self]
    exact (hc.mono_mem hm).mono (by omega)

end Lists

/-! ### Appending a word to an array -/

namespace HNFModAppendW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 14 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 14 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 14 := 2
/-- Input: the array (preserved). -/
abbrev src : Fin 14 := 7
/-- Input: its length `n` (preserved). -/
abbrev len : Fin 14 := 8
/-- Input: the word to append (preserved). -/
abbrev val : Fin 14 := 9
/-- The frontier. -/
abbrev frontier : Fin 14 := 10
/-- Output: the new array, at the initial frontier. -/
abbrev res : Fin 14 := 11
/-- Constant one. -/
abbrev one : Fin 14 := 12
/-- Address scratch. -/
abbrev addr : Fin 14 := 13

/-- Copy the array to the frontier and write the word after it. -/
def program : Code .standard 14 := ram[
  one ← #1; res ← frontier; cSrc ← src; cDst ← res; cLen ← len;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  addr ← res + len; *addr ← val; frontier ← addr + one ]

/-- **Appending a word.** For an array of `n` words at `s` with `s + n ≤ F` for the frontier `F`,
the program writes at `F` a copy of it followed by the word in `val`, within `7 n + 12`
instructions; the memory is `copyPrefix` updated at `F + n`, and the frontier is `F + n + 1`. -/
theorem exec {w : ℕ} (x : Data 14) {s n v F : ℕ} (hw : 2 ≤ w) (hs : x.regs src = s)
    (hn : x.regs len = n) (hv : x.regs val = v) (hF : x.regs frontier = F) (hsF : s + n ≤ F)
    (hfit : Fits w (F + n + 1)) :
    ∃ y, ExecWithin w program x y (7 * n + 12) ∧ y.regs res = F ∧ y.regs frontier = F + n + 1 ∧
      y.mem = Function.update (ArrayCopy.copyPrefix x.mem s F n) (F + n) v ∧
      y.regs src = s ∧ y.regs len = n ∧ y.regs val = v := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hfn : Fits w (F + n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hs, hn, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : (x₁.comap (natBank (k := 7) (n := 14) (by norm_num))).regs ArrayCopy.src = s := by
    show x₁.regs cSrc = s; subst hx₁; wram_simp [hs]
  have e₂ : (x₁.comap (natBank (k := 7) (n := 14) (by norm_num))).regs ArrayCopy.dst = F := by
    show x₁.regs cDst = F; subst hx₁; wram_simp [hF]
  have e₃ : (x₁.comap (natBank (k := 7) (n := 14) (by norm_num))).regs ArrayCopy.len = n := by
    show x₁.regs cLen = n; subst hx₁; wram_simp [hn]
  have hc := ArrayCopy.exec (w := w) (x₁.comap (natBank (k := 7) (n := 14) (by norm_num))) h1
    (by rw [e₁, e₃]; exact hfit.of_le (by omega)) (by rw [e₂, e₃]; exact hfn)
    (by rw [e₁, e₂, e₃]; exact hsF)
  rw [e₁, e₂, e₃] at hc
  wram_call hc renamed (natBank_injective _) with y₁ ⟨⟨hm₁, -, -, -⟩, hout₁⟩
  have g₁ : ∀ q : Fin 14, 7 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have k₁ : y₁.regs res = F ∧ y₁.regs len = n ∧ y₁.regs val = v ∧ y₁.regs one = 1 ∧
      y₁.regs src = s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [g₁ _ (by decide)]; subst hx₁; wram_simp [hF, hn, hv, hs])
  obtain ⟨k₁res, k₁len, k₁val, k₁one, k₁src⟩ := k₁
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  wram_exec [k₁res, k₁len, k₁val, k₁one]
  refine ⟨by wram_simp [k₁res], by wram_simp, ?_, by wram_simp [k₁src],
    by wram_simp [k₁len], by wram_simp [k₁val]⟩
  wram_simp
  rw [hm₁, em]

/-- `HNFModAppendW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (x : Data r)
    {s n v F : ℕ} (hw : 2 ≤ w) (hs : x.regs (g src) = s) (hn : x.regs (g len) = n)
    (hv : x.regs (g val) = v) (hF : x.regs (g frontier) = F) (hsF : s + n ≤ F)
    (hfit : Fits w (F + n + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (7 * n + 12) ∧ y.regs (g res) = F ∧
      y.regs (g frontier) = F + n + 1 ∧
      y.mem = Function.update (ArrayCopy.copyPrefix x.mem s F n) (F + n) v ∧
      y.regs (g src) = s ∧ y.regs (g len) = n ∧ y.regs (g val) = v ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hw hs hn hv hF hsF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HNFModAppendW

/-! ### The Euclid pass on the word RAM -/

namespace HNFModCombineW

/-- The first column of `HNFModEuclidW` (bank register `HNFModEuclidW.pu`). -/
abbrev ePu : Fin 105 := 78
/-- The second column of `HNFModEuclidW` (bank register `HNFModEuclidW.px`). -/
abbrev ePx : Fin 105 := 79
/-- The row of `HNFModEuclidW` (bank register `HNFModEuclidW.ii`). -/
abbrev eIi : Fin 105 := 80
/-- The number of rows of `HNFModEuclidW` (bank register `HNFModEuclidW.kk`). -/
abbrev eKk : Fin 105 := 81
/-- The modulus of `HNFModEuclidW` (bank register `HNFModEuclidW.pd`). -/
abbrev ePd : Fin 105 := 82
/-- The radix of `HNFModEuclidW` (bank register `HNFModEuclidW.beta`). -/
abbrev eBeta : Fin 105 := 83
/-- The half width of `HNFModEuclidW` (bank register `HNFModEuclidW.half`). -/
abbrev eHalf : Fin 105 := 84
/-- The frontier of `HNFModEuclidW` (bank register `HNFModEuclidW.frontier`). -/
abbrev eFrontier : Fin 105 := 85
/-- The array of `HNFModAppendW` (bank register `HNFModAppendW.src`). -/
abbrev aSrc : Fin 105 := 7
/-- The length of `HNFModAppendW` (bank register `HNFModAppendW.len`). -/
abbrev aLen : Fin 105 := 8
/-- The word of `HNFModAppendW` (bank register `HNFModAppendW.val`). -/
abbrev aVal : Fin 105 := 9
/-- The frontier of `HNFModAppendW` (bank register `HNFModAppendW.frontier`). -/
abbrev aFrontier : Fin 105 := 10
/-- The new array of `HNFModAppendW` (bank register `HNFModAppendW.res`). -/
abbrev aRes : Fin 105 := 11
/-- Input and output: the accumulator. -/
abbrev pacc : Fin 105 := 92
/-- Input: the list of explicit columns (preserved). -/
abbrev pC : Fin 105 := 93
/-- Input: the row `i` (preserved). -/
abbrev ii : Fin 105 := 94
/-- Input: the number `k` of rows and of explicit columns (preserved). -/
abbrev kk : Fin 105 := 95
/-- Input: the modulus `d` (preserved). -/
abbrev pd : Fin 105 := 96
/-- The radix (preserved). -/
abbrev beta : Fin 105 := 97
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 105 := 98
/-- The frontier. -/
abbrev frontier : Fin 105 := 99
/-- Output: the list of the other outputs. -/
abbrev pout : Fin 105 := 100
/-- The column counter `j`. -/
abbrev jj : Fin 105 := 101
/-- Constant one. -/
abbrev one : Fin 105 := 102
/-- Address scratch. -/
abbrev addr : Fin 105 := 103
/-- The explicit column `j`, then the second result of Euclid's loop. -/
abbrev px : Fin 105 := 104

/-- Column `j`: Euclid's loop on the accumulator and the explicit column `j`, the first result as
the new accumulator, the second appended to the outputs. -/
def body : Code .standard 105 := ram[
  addr ← pC + jj; px ← *addr;
  ePu ← pacc; ePx ← px; eIi ← ii; eKk ← kk; ePd ← pd; eBeta ← beta; eHalf ← half;
  eFrontier ← frontier;
  ⟪HNFModEuclidW.program.rename (natBank (by norm_num))⟫;
  pacc ← ePu; px ← ePx; frontier ← eFrontier;
  aSrc ← pout; aLen ← jj; aVal ← px; aFrontier ← frontier;
  ⟪HNFModAppendW.program.rename (natBank (by norm_num))⟫;
  pout ← aRes; frontier ← aFrontier; jj ← jj + one ]

/-- The loop over the explicit columns. -/
def loop : Code .standard 105 := .loop (.lt jj kk) body

/-- **The Euclid pass** `Algorithm.hnfModCombine d i acc C`: the outputs start as the empty list
at the frontier. -/
def program : Code .standard 105 := ram[ one ← #1; pout ← frontier; jj ← #0; ⟪loop⟫ ]

/-- The instruction bound of the Euclid pass over `k` columns of `k` rows. -/
def time (k K : ℕ) : ℕ := k * (HNFModEuclidW.time k K + 7 * k + 40) + 10

/-- The cells allocated by the Euclid pass. -/
def alloc (k K : ℕ) : ℕ := k * (HNFModEuclidW.alloc k K + k + 1)

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 105} (hq : 92 ≤ q.val) :
    q ≠ aSrc ∧ q ≠ aLen ∧ q ≠ aVal ∧ q ≠ aFrontier ∧ q ≠ ePu ∧ q ≠ ePx ∧ q ≠ eIi ∧ q ≠ eKk ∧
      q ≠ ePd ∧ q ≠ eBeta ∧ q ≠ eHalf ∧ q ≠ eFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers written by the loop. -/
def loopRegs : List (Fin 105) := [pacc, frontier, pout, jj, addr, px]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 105) : Prop :=
  ∀ q : Fin 105, 92 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant of the loop: after `n` columns, the accumulator and the outputs of the Euclid
pass over the first `n` explicit columns. -/
def LoopInv (w d : ℕ) (i : Fin k) (acc : Vector ℤ k) (C : List (Vector ℤ k)) (f E : ℕ)
    (M₀ : ℕ → ℕ) (x₀ : Data 105) (n : ℕ) (y : Data 105) : Prop :=
  Frozen x₀ y ∧
    HnfModColAt w y.mem (y.regs pacc) (Algorithm.hnfModCombine d i acc (C.take n)).1
      (y.regs frontier) ∧
    HnfModColListAt w y.mem (y.regs pout) (Algorithm.hnfModCombine d i acc (C.take n)).2
      (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + n * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One column of the Euclid pass.** -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {d f K : ℕ} (hK : Nat.log 2 d + 1 = K)
    {i : Fin k} {acc : Vector ℤ k} {C : List (Vector ℤ k)} {M₀ : ℕ → ℕ} {x₀ : Data 105}
    (hd0 : 0 < d) (hacc : Algorithm.HnfModRed d i acc) (hpos : 0 < acc[i])
    (hC : ∀ c ∈ C, Algorithm.HnfModRed d i c) (hCk : C.length = k)
    (hx₀ii : x₀.regs ii = i) (hx₀kk : x₀.regs kk = k) (hx₀one : x₀.regs one = 1)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hCf : HnfModColListAt w M₀ (x₀.regs pC) C f) (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + k * (HNFModEuclidW.alloc k K + k + 1))) (y : Data 105)
    (hy : LoopInv w d i acc C f (HNFModEuclidW.alloc k K + k + 1) M₀ x₀ (y.regs jj) y)
    (hn : y.regs jj < k) :
    ∃ z, ExecWithin w body y z (HNFModEuclidW.time k K + 7 * k + 38) ∧
      LoopInv w d i acc C f (HNFModEuclidW.alloc k K + k + 1) M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hpacc, hpout, hfF, hFf, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs jj = n := ⟨_, rfl⟩
  rw [hnv] at hn hpacc hpout hFf ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hpacc hpout hfF hFf
  obtain ⟨Pa, hPa⟩ : ∃ p, y.regs pacc = p := ⟨_, rfl⟩
  obtain ⟨Po, hPo⟩ : ∃ p, y.regs pout = p := ⟨_, rfl⟩
  rw [hPa] at hpacc
  rw [hPo] at hpout
  have hyii : y.regs ii = i := (hfz ii (by decide) (by decide)).trans hx₀ii
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypC : y.regs pC = x₀.regs pC := hfz pC (by decide) (by decide)
  have hypd : y.regs pd = x₀.regs pd := hfz pd (by decide) (by decide)
  have hnC : n < C.length := by omega
  -- the accumulator and the explicit column `n`
  have hred := Algorithm.hnfModCombine_red hd0 (C.take n) hacc hpos
    (fun c hc => hC c (List.mem_of_mem_take hc))
  have hCn : Algorithm.HnfModRed d i C[n] := hC _ (List.getElem_mem hnC)
  have hlen : (Algorithm.hnfModCombine d i acc (C.take n)).2.length = n := by
    rw [Algorithm.hnfModCombine_length, List.length_take]; omega
  have hcol := hCf.2 n hnC
  have hcellC : x₀.regs pC + n < f := by have := hCf.1; omega
  obtain ⟨Pc, hPc⟩ : ∃ p, M₀ (x₀.regs pC + n) = p := ⟨_, rfl⟩
  rw [hPc] at hcol
  have hrdC : y.mem (x₀.regs pC + n) = Pc := by rw [hM _ hcellC, hPc]
  have hfC : Fits w (x₀.regs pC + n) := hfit.of_le (by omega)
  have hnext : (n + 1) * (HNFModEuclidW.alloc k K + k + 1) ≤
      k * (HNFModEuclidW.alloc k K + k + 1) := Nat.mul_le_mul_right _ hn
  have hstepE : (n + 1) * (HNFModEuclidW.alloc k K + k + 1) =
      n * (HNFModEuclidW.alloc k K + k + 1) + (HNFModEuclidW.alloc k K + k + 1) := by ring
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hypC, hnv, hrdC, hPa, hyii, hykk, hypd, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have heu := HNFModEuclidW.exec hw (y₁.comap (natBank (k := 92) (n := 105) (by norm_num)))
    (d := d) (f := Fy) (i := i) (u := (Algorithm.hnfModCombine d i acc (C.take n)).1)
    (v := C[n]) hd0 hred.1 hCn hred.2.1
    (by show y₁.regs eBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs eHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs eFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show y₁.regs eKk = k; subst hy₁; wram_simp [hykk])
    (by show y₁.regs eIi = i; subst hy₁; wram_simp [hyii])
    (by show HnfModColAt w y₁.mem (y₁.regs ePu) _ Fy; rw [em₁]; subst hy₁; wram_simp [hPa]
        exact hpacc)
    (by show HnfModColAt w y₁.mem (y₁.regs ePx) _ Fy; rw [em₁]; subst hy₁; wram_simp
        exact (hcol.mono_mem hM).mono hfF)
    (by show IntAt w y₁.mem (y₁.regs ePd) _ Fy; rw [em₁]; subst hy₁; wram_simp [hypd]
        exact (hdd.mono_mem hM).mono hfF)
    (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at heu
  wram_call heu renamed (natBank_injective _) with y₂
    ⟨⟨hcu₂, hcx₂, hF₂, hF₂', hm₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨U₂, hU₂⟩ : ∃ p, y₂.regs ePu = p := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ p, y₂.regs ePx = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs eFrontier = F' := ⟨_, rfl⟩
  replace hcu₂ : HnfModColAt w y₂.mem U₂
      (Algorithm.hnfModEuclid d i (Algorithm.hnfModCombine d i acc (C.take n)).1 C[n]).1 F₂ := by
    rw [← hU₂, ← hF₂e]; exact hcu₂
  replace hcx₂ : HnfModColAt w y₂.mem X₂
      (Algorithm.hnfModEuclid d i (Algorithm.hnfModCombine d i acc (C.take n)).1 C[n]).2 F₂ := by
    rw [← hX₂, ← hF₂e]; exact hcx₂
  replace hF₂ : Fy ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ Fy + HNFModEuclidW.alloc k K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 105, 92 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 105, 92 ≤ q.val → q ≠ addr → q ≠ px → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂
    have c₁ : q ≠ ePu := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ ePx := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ eIi := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₄ : q ≠ eKk := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₅ : q ≠ ePd := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₆ : q ≠ eBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₇ : q ≠ eHalf := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₈ : q ≠ eFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂pout : y₂.regs pout = Po := by rw [k₂ pout (by decide) (by decide) (by decide), hPo]
  have k₂jj : y₂.regs jj = n := by rw [k₂ jj (by decide) (by decide) (by decide), hnv]
  have hpout₂ : HnfModColListAt w y₂.mem Po (Algorithm.hnfModCombine d i acc (C.take n)).2 F₂ :=
    (hpout.mono_mem hm₂').mono hF₂
  have hPoF : Po + n ≤ F₂ := by have := hpout₂.1; rw [hlen] at this; exact this
  wram_exec [hU₂, hX₂, hF₂e, k₂pout, k₂jj]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hap := HNFModAppendW.exec (w := w) (y₃.comap (natBank (k := 14) (n := 105) (by norm_num)))
    (s := Po) (n := n) (v := X₂) (F := F₂) hw
    (by show y₃.regs aSrc = Po; subst hy₃; wram_simp [k₂pout])
    (by show y₃.regs aLen = n; subst hy₃; wram_simp [k₂jj])
    (by show y₃.regs aVal = X₂; subst hy₃; wram_simp)
    (by show y₃.regs aFrontier = F₂; subst hy₃; wram_simp) hPoF (hfit.of_le (by omega))
  wram_call hap renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hF₄, hm₄, -, -, -⟩, hout₄⟩
  have g₄ : ∀ q : Fin 105, 92 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  replace hres₄ : y₄.regs aRes = F₂ := hres₄
  replace hF₄ : y₄.regs aFrontier = F₂ + n + 1 := hF₄
  have hm₄' : y₄.mem = Function.update (ArrayCopy.copyPrefix y₂.mem Po F₂ n) (F₂ + n) X₂ := by
    rw [hm₄, em₃]
  have k₄one : y₄.regs one = 1 := by
    rw [g₄ _ (by decide)]; subst hy₃; wram_simp
    rw [k₂ one (by decide) (by decide) (by decide), hyone]
  have k₄jj : y₄.regs jj = n := by
    rw [g₄ _ (by decide)]; subst hy₃; wram_simp [k₂jj]
  have hsucc := Algorithm.hnfModCombine_take_succ d i acc C hnC
  have hnew : HnfModColListAt w y₄.mem F₂
      (Algorithm.hnfModCombine d i acc (C.take (n + 1))).2 (F₂ + n + 1) := by
    rw [hsucc, hm₄']
    have h := hpout₂.append hcx₂
    rw [hlen] at h
    exact h
  have hm₄F : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by
    rw [hm₄', Function.update_of_ne (by omega), ArrayCopy.copyPrefix_outside (by omega)]
  have hacc₄ : HnfModColAt w y₄.mem U₂ (Algorithm.hnfModCombine d i acc (C.take (n + 1))).1
      (F₂ + n + 1) := by
    rw [hsucc]
    exact (hcu₂.mono_mem hm₄F).mono (by omega)
  wram_exec [hres₄, hF₄, k₄jj, k₄one]
  refine ⟨⟨fun q hq hS => ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hS'
    obtain ⟨c₁, c₂, c₃, c₄, -⟩ := bank_ne hq
    wram_simp
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    rw [k₂ q hq b₅ b₆, hfz q hq hS]
  · wram_simp
    have hpa₄ : y₄.regs pacc = U₂ := by
      rw [g₄ _ (by decide)]; subst hy₃; wram_simp
    rw [hpa₄]
    exact hacc₄
  · wram_simp
    exact hnew
  · wram_simp
    rw [hm₄F a (by omega), hm₂' a (by omega), hM a ha]

/-- **The Euclid pass on the word RAM.** For an accumulator `acc` at `pacc`, reduced at level `i`
with `0 < acc_i`, and a list `C` of `k` columns reduced at level `i` at `pC`, with the modulus
`d > 0` at `pd`, all below the frontier `f`, the program leaves in `pacc` the final accumulator and
in `pout` the list of the other outputs of `Algorithm.hnfModCombine d i acc C`, within
`time k K` instructions and `alloc k K` cells, `K = ⌊log₂ d⌋ + 1`. Memory below `f` and the input
registers `pC`, `ii`, `kk`, `pd`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 105) {d f : ℕ} {i : Fin k} {acc : Vector ℤ k}
    {C : List (Vector ℤ k)} (hd0 : 0 < d) (hacc : Algorithm.HnfModRed d i acc)
    (hpos : 0 < acc[i]) (hC : ∀ c ∈ C, Algorithm.HnfModRed d i c) (hCk : C.length = k)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hk : x.regs kk = k) (hi : x.regs ii = i)
    (hpacc : HnfModColAt w x.mem (x.regs pacc) acc f)
    (hpC : HnfModColListAt w x.mem (x.regs pC) C f)
    (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs pacc) (Algorithm.hnfModCombine d i acc C).1
        (y.regs frontier) ∧
      HnfModColListAt w y.mem (y.regs pout) (Algorithm.hnfModCombine d i acc C).2
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs ii = i ∧ y.regs pC = x.regs pC ∧ y.regs pd = x.regs pd := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have hff : Fits w f := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e : x₀.regs one = 1 ∧ x₀.regs pout = f ∧ x₀.regs jj = 0 ∧ x₀.regs frontier = f ∧
      x₀.regs pacc = x.regs pacc ∧ x₀.regs ii = i ∧ x₀.regs kk = k ∧ x₀.regs beta = radix w ∧
      x₀.regs half = w / 2 ∧ x₀.regs pC = x.regs pC ∧ x₀.regs pd = x.regs pd := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hf, hi, hk, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁⟩ := e
  have hI : LoopInv w d i acc C f (HNFModEuclidW.alloc k K + k + 1) x.mem x₀ (x₀.regs jj) x₀ := by
    rw [e₃]
    refine ⟨fun _ _ _ => rfl, ?_, ?_, by rw [e₄], by rw [e₄]; omega, fun a _ => by rw [em₀]⟩
    · rw [e₄, e₅, em₀]
      simpa [Algorithm.hnfModCombine] using hpacc
    · rw [e₄, e₂]
      simpa [Algorithm.hnfModCombine] using (HnfModColListAt.nil (w := w) (m := x₀.mem)
        (k := k) (le_refl f))
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := kk) (N := k)
    (T := HNFModEuclidW.time k K + 7 * k + 38) (body := body)
    (fun n y => LoopInv w d i acc C f (HNFModEuclidW.alloc k K + k + 1) x.mem x₀ n y)
    (fun y hy => (hy.1 kk (by decide) (by decide)).trans e₇)
    (fun y hy hn => body_step hw hK hd0 hacc hpos hC hCk e₆ e₇ e₁ e₈ e₉
      (by rw [e₁₀]; exact hpC) (by rw [e₁₁]; exact hdd) hfit y hy hn)
    (by omega) hI
  rw [e₃, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyacc, hyout, hyf, hyF, hyM⟩ := hyI
  rw [List.take_of_length_le (le_of_eq hCk)] at hyacc hyout
  have ht : k * (HNFModEuclidW.time k K + 7 * k + 38 + 2) =
      k * (HNFModEuclidW.time k K + 7 * k + 40) := by ring
  refine ⟨by omega, hyacc, hyout, hyf, by omega, hyM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyfz beta (by decide) (by decide), e₈]
  · rw [hyfz half (by decide) (by decide), e₉]
  · rw [hyfz kk (by decide) (by decide), e₇]
  · rw [hyfz ii (by decide) (by decide), e₆]
  · rw [hyfz pC (by decide) (by decide), e₁₀]
  · rw [hyfz pd (by decide) (by decide), e₁₁]

/-- `HNFModCombineW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 105 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f : ℕ} {i : Fin k} {acc : Vector ℤ k} {C : List (Vector ℤ k)}
    (hd0 : 0 < d) (hacc : Algorithm.HnfModRed d i acc) (hpos : 0 < acc[i])
    (hC : ∀ c ∈ C, Algorithm.HnfModRed d i c) (hCk : C.length = k)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k) (hi : x.regs (g ii) = i)
    (hpacc : HnfModColAt w x.mem (x.regs (g pacc)) acc f)
    (hpC : HnfModColListAt w x.mem (x.regs (g pC)) C f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs (g pacc)) (Algorithm.hnfModCombine d i acc C).1
        (y.regs (g frontier)) ∧
      HnfModColListAt w y.mem (y.regs (g pout)) (Algorithm.hnfModCombine d i acc C).2
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g ii) = i ∧ y.regs (g pC) = x.regs (g pC) ∧
      y.regs (g pd) = x.regs (g pd) ∧ ∀ j, (∀ i', g i' ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd0 hacc hpos hC hCk hbeta hhalf hf hk hi
      hpacc hpC hdd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end HNFModCombineW

end ShortestVectorLIP.WordRAM
