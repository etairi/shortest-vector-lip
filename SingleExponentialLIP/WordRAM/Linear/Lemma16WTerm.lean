import SingleExponentialLIP.WordRAM.Linear.Lemma16WLoop
import SingleExponentialLIP.WordRAM.Linear.HalvingTools7
import SingleExponentialLIP.WordRAM.Groups.PointFilter2

/-!
# Lemma 16 on the word RAM: small routines and the terminal case

Pieces of Lemma 16 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* (*A balanced subspace with a small orbit*, Section 5.1; Level F in
`Algorithm/BalancedSplitF.lean`, first-order form in `WordRAM/Linear/Lemma16WF.lean`) on the word
RAM, refining the Level-F values exactly and following the allocation discipline of
`docs/BIGNUM_BRIEF.md`. No numbered statement of the paper is proved here.

## Programs

* `FinsetLowW` (11 registers): the set of symbols `Ω₁ = (lowList m).toFinset` (`FinsetAt`: the
  cell `m`, then the flag `1` for `i < m / 2` and `0` otherwise); `time m = 8 m + 16`,
  `alloc m = m + 1`.
* `TakeVecsW` (12 registers): the first `c` vectors `l.take c` of a list of vectors (`VecListAt`,
  a new header and the pointers copied); `time c = 7 c + 30`, `alloc c = c + 2`.
* `RmListW` (30 registers; `HalvingToolsW.IntFlatW` in the bank `0, …, 13`): the rational matrices
  `gens.map rm` of a list of elements of `GL_d(ℤ)` (`IsoMat.MatListAt`, flattened). The matrices are
  flattened one after the other (each block has exactly `IntFlatW.alloc d` cells), then the list
  of their addresses is written above them, so no reserved cell is written later;
  `time n d = n (IntFlatW.time d + 6 + 2) + n (4 + 2) + 40`,
  `alloc n d = (n + 1) IntFlatW.alloc d + n + 2`.

The terminal case of Lemma 16 (`termCode`) is in `WordRAM/Linear/Lemma16WTerm2.lean`.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.Isotypic Algorithm.BalancedSplitF

/-! ### The first half of the symbols as a set -/

namespace FinsetLowW

/-- Input: the number `m` of symbols (preserved). -/
abbrev mm : Fin 11 := 0
/-- The frontier. -/
abbrev frontier : Fin 11 := 1
/-- Output: the address of the set, the initial frontier. -/
abbrev res : Fin 11 := 2
/-- Constant one. -/
abbrev one : Fin 11 := 3
/-- Constant two. -/
abbrev two : Fin 11 := 4
/-- Constant zero. -/
abbrev zero : Fin 11 := 5
/-- `m / 2`. -/
abbrev hh : Fin 11 := 6
/-- The symbol index. -/
abbrev i : Fin 11 := 7
/-- `res + 1`. -/
abbrev base : Fin 11 := 8
/-- Address scratch. -/
abbrev a : Fin 11 := 9
/-- Scratch. -/
abbrev t : Fin 11 := 10

/-- Symbol `i`: the flag `1` if `i < m / 2`, `0` otherwise. -/
def body : Code .standard 11 := ram[
  a ← base + i; if i < hh then [ *a ← one ] else [ *a ← zero ]; i ← i + one ]

/-- **The set `Ω₁ = (lowList m).toFinset`**: the length cell at the frontier, then the flags. -/
def program : Code .standard 11 := ram[
  one ← #1; two ← #2; zero ← #0; res ← frontier; *res ← mm; hh ← mm / two;
  base ← res + one; t ← base + mm; frontier ← t; i ← #0;
  while i < mm do [ ⟪body⟫ ] ]

/-- The instruction bound for `m` symbols. -/
def time (m : ℕ) : ℕ := 8 * m + 16

/-- The cells allocated. -/
def alloc (m : ℕ) : ℕ := m + 1

/-- The invariant after `i₀` symbols. -/
def Inv (x : Data 11) (M f : ℕ) (i₀ : ℕ) (y : Data 11) : Prop :=
  y.regs mm = M ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs hh = M / 2 ∧
    y.regs base = f + 1 ∧ y.regs frontier = f + 1 + M ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = M ∧ ∀ k < i₀, y.mem (f + 1 + k) = if k < M / 2 then 1 else 0

/-- **One symbol.** -/
theorem body_step {w : ℕ} {x : Data 11} {M f : ℕ} (hfit : Fits w (f + alloc M)) (y : Data 11)
    (hy : Inv x M f (y.regs i) y) (hlt : y.regs i < M) :
    ∃ z, ExecWithin w body y z 6 ∧ Inv x M f (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨i₀, hi⟩ : ∃ v, y.regs i = v := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hmm, hres, hone, hzero, hhh, hbase, hfr, hmem, hm0, hcells⟩ := hy
  have hal : alloc M = M + 1 := rfl
  have hf1 : Fits w (f + 1 + i₀) := hfit.of_le (by omega)
  have hf2 : Fits w (i₀ + 1) := hfit.of_le (by omega)
  unfold body
  by_cases hc : i₀ < M / 2
  · wram_exec [hbase, hi, hhh, hone, hc]
    refine ⟨⟨by wram_simp [hmm], by wram_simp [hres], by wram_simp [hone], by wram_simp [hzero],
      by wram_simp [hhh], by wram_simp [hbase], by wram_simp [hfr], fun c hc' => ?_, ?_,
      fun k hk => ?_⟩, by wram_simp⟩
    · have hne : c ≠ f + 1 + i₀ := by omega
      wram_simp [hne]; exact hmem c hc'
    · have hne : f ≠ f + 1 + i₀ := by omega
      wram_simp [hne]; exact hm0
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · have hne : f + 1 + k ≠ f + 1 + i₀ := by omega
        wram_simp [hne]; exact hcells k hk'
      · wram_simp
        rw [ite_eq_left hc]
  · wram_exec [hbase, hi, hhh, hzero, hone, hc]
    refine ⟨⟨by wram_simp [hmm], by wram_simp [hres], by wram_simp [hone], by wram_simp [hzero],
      by wram_simp [hhh], by wram_simp [hbase], by wram_simp [hfr], fun c hc' => ?_, ?_,
      fun k hk => ?_⟩, by wram_simp⟩
    · have hne : c ≠ f + 1 + i₀ := by omega
      wram_simp [hne]; exact hmem c hc'
    · have hne : f ≠ f + 1 + i₀ := by omega
      wram_simp [hne]; exact hm0
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · have hne : f + 1 + k ≠ f + 1 + i₀ := by omega
        wram_simp [hne]; exact hcells k hk'
      · wram_simp
        rw [ite_eq_right hc]

/-- **The first half of the symbols on the word RAM** (`(lowList m).toFinset`, the set `Ω₁` of
`halvingStepF`). With `m` in `mm`, the frontier `f` in `frontier` and `f + alloc m` fitting a word,
the program writes the set at `f` (`FinsetAt`), leaves `f` in `res` and `f + alloc m` in
`frontier`, within `time m` instructions. Memory below `f` and `mm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 11) {M f : ℕ} (hf : x.regs frontier = f)
    (hm : x.regs mm = M) (hfit : Fits w (f + alloc M)) :
    ∃ y, ExecWithin w program x y (time M) ∧ y.regs res = f ∧
      HalvingToolsW.FinsetAt y.mem f (lowList M).toFinset (y.regs frontier) ∧
      y.regs frontier = f + alloc M ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs mm = M := by
  have hal : alloc M = M + 1 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := fits_zero w
  have hfh : Fits w (M / 2) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfM : Fits w (f + 1 + M) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hm]
  refine WP.name fun y₁ hy₁ => ?_
  have hi₁ : y₁.regs i = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x M f (y₁.regs i) y₁ := by
    rw [hi₁]
    subst hy₁
    refine ⟨by wram_simp [hm], by wram_simp, by wram_simp, by wram_simp, by wram_simp [hm],
      by wram_simp, by wram_simp [hm], fun c hc => ?_, by wram_simp [hm],
      fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    have hne : c ≠ f := by omega
    wram_simp [hne]
  obtain ⟨y₂, hy₂, ⟨hmm₂, hres₂, -, -, -, -, hfr₂, hmem₂, hm₂, hcells₂⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := mm) (body := body) (Inv x M f)
      (fun y hy => hy.1) (body_step hfit) (by rw [hi₁]; exact Nat.zero_le _) hI₁
  rw [hi₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ?_, by rw [hfr₂, hal]; omega,
    hmem₂, hmm₂⟩
  rw [hfr₂]
  refine ⟨by omega, hm₂, fun j => ?_⟩
  rw [hcells₂ j j.2]
  have hj := mem_lowList j
  by_cases hc : (j : ℕ) < M / 2
  · rw [ite_eq_left hc, ite_eq_left (List.mem_toFinset.2 (hj.2 hc))]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hj.1 (List.mem_toFinset.1 h)))]

/-- **The first half of the symbols on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 11 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {M f : ℕ} (hf : x.regs (g frontier) = f) (hm : x.regs (g mm) = M)
    (hfit : Fits w (f + alloc M)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M) ∧ y.regs (g res) = f ∧
      HalvingToolsW.FinsetAt y.mem f (lowList M).toFinset (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc M ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g mm) = M ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hm hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end FinsetLowW

/-! ### The first vectors of a list -/

namespace TakeVecsW

/-- Input: the list of vectors (`VecListAt`; preserved). -/
abbrev pv : Fin 12 := 0
/-- Input: the number `c` of vectors to keep (preserved). -/
abbrev cnt : Fin 12 := 1
/-- The frontier. -/
abbrev frontier : Fin 12 := 2
/-- Output: the address of the new list, the initial frontier. -/
abbrev res : Fin 12 := 3
/-- Constant one. -/
abbrev one : Fin 12 := 4
/-- Constant two. -/
abbrev two : Fin 12 := 5
/-- The length `min c |l|` of the new list. -/
abbrev n : Fin 12 := 6
/-- Loop index. -/
abbrev kk : Fin 12 := 7
/-- Scratch. -/
abbrev t : Fin 12 := 8
/-- Address scratch. -/
abbrev a : Fin 12 := 9
/-- The first pointer cell of the input, `pv + 2`. -/
abbrev src : Fin 12 := 10
/-- The first pointer cell of the output, `res + 2`. -/
abbrev dst : Fin 12 := 11

/-- One pointer copied. -/
def body : Code .standard 12 := ram[ t ← src + kk; t ← *t; a ← dst + kk; *a ← t; kk ← kk + one ]

/-- **The first `c` vectors of a list** (`l.take c`): a new header (`min c |l|` and the vector
length), then the first pointers copied. -/
def program : Code .standard 12 := ram[
  one ← #1; two ← #2; n ← *pv; if cnt < n then [ n ← cnt ] else [ n ← n ];
  res ← frontier; *res ← n; a ← res + one; t ← pv + one; t ← *t; *a ← t;
  src ← pv + two; dst ← res + two; t ← dst + n; frontier ← t; kk ← #0;
  while kk < n do [ ⟪body⟫ ] ]

/-- The instruction bound, for at most `c` vectors kept. -/
def time (c : ℕ) : ℕ := 7 * c + 30

/-- The cells allocated. -/
def alloc (c : ℕ) : ℕ := c + 2

/-- The invariant after `j₀` pointers. -/
def Inv (x : Data 12) (P f N' k : ℕ) (j₀ : ℕ) (y : Data 12) : Prop :=
  y.regs pv = P ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs n = N' ∧ y.regs src = P + 2 ∧
    y.regs dst = f + 2 ∧ y.regs frontier = f + 2 + N' ∧ (∀ c < f, y.mem c = x.mem c) ∧
    y.mem f = N' ∧ y.mem (f + 1) = k ∧ ∀ j < j₀, y.mem (f + 2 + j) = x.mem (P + 2 + j)

/-- **One pointer.** -/
theorem body_step {w : ℕ} {x : Data 12} {P f N N' k : ℕ} (hP : P + 1 + N < f) (hN' : N' ≤ N)
    (hfit : Fits w (f + 2 + N')) (y : Data 12) (hy : Inv x P f N' k (y.regs kk) y)
    (hlt : y.regs kk < N') :
    ∃ z, ExecWithin w body y z 5 ∧ Inv x P f N' k (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j₀, hj⟩ : ∃ v, y.regs kk = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hpv, hres, hone, hn, hsrc, hdst, hfr, hmem, hm0, hm1, hcells⟩ := hy
  have hf1 : Fits w (P + 2 + j₀) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2 + j₀) := hfit.of_le (by omega)
  have hf3 : Fits w (j₀ + 1) := hfit.of_le (by omega)
  have hrd : y.mem (P + 2 + j₀) = x.mem (P + 2 + j₀) := hmem _ (by omega)
  unfold body
  wram_exec [hsrc, hj, hrd, hdst, hone]
  refine ⟨⟨by wram_simp [hpv], by wram_simp [hres], by wram_simp [hone], by wram_simp [hn],
    by wram_simp [hsrc], by wram_simp [hdst], by wram_simp [hfr], fun c hc => ?_, ?_, ?_,
    fun j hj' => ?_⟩, by wram_simp⟩
  · have hne : c ≠ f + 2 + j₀ := by omega
    wram_simp [hne]; exact hmem c hc
  · have hne : f ≠ f + 2 + j₀ := by omega
    wram_simp [hne]; exact hm0
  · have hne : f + 1 ≠ f + 2 + j₀ := by omega
    wram_simp [hne]; exact hm1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
    · have hne : f + 2 + j ≠ f + 2 + j₀ := by omega
      wram_simp [hne]; exact hcells j hj''
    · wram_simp

set_option maxHeartbeats 1000000 in
/-- **The first `c` vectors of a list on the word RAM** (`l.take c`). With a list `l` of vectors
of length `k` at `pv` (`VecListAt`) below the frontier `f`, `c` in `cnt`, `w ≥ 2` and
`f + alloc c` fitting a word, the program writes `l.take c` at `f` (`VecListAt`; the vectors are
shared with `l`), leaves `f` in `res` and advances the frontier to at most `f + alloc c`, within
`time c` instructions. Memory below `f`, `pv` and `cnt` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {k c f : ℕ} {l : List (Fin k → ℚ)}
    (hf : x.regs frontier = f) (hc : x.regs cnt = c)
    (hl : VecListAt w x.mem (x.regs pv) l.get f) (hfit : Fits w (f + alloc c)) :
    ∃ y, ExecWithin w program x y (time c) ∧ y.regs res = f ∧
      VecListAt w y.mem f (l.take c).get (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc c ∧ (∀ a < f, y.mem a = x.mem a) ∧ y.regs pv = x.regs pv ∧
      y.regs cnt = c := by
  obtain ⟨P, hPv⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  rw [hPv] at hl ⊢
  obtain ⟨hPf, hPn, hPk, hPV⟩ := hl
  have hal : alloc c = c + 2 := rfl
  have hN'def : (l.take c).length = min c l.length := List.length_take
  obtain ⟨N', hN'⟩ : ∃ v, min c l.length = v := ⟨_, rfl⟩
  have hN'c : N' ≤ c := by rw [← hN']; exact Nat.min_le_left _ _
  have hN'N : N' ≤ l.length := by rw [← hN']; exact Nat.min_le_right _ _
  have h1 : Fits w 1 := (fits_self w).of_le (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := fits_zero w
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hP2 : Fits w (P + 2) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hfN : Fits w (f + 2 + N') := hfit.of_le (by omega)
  have hmP1 : x.mem (P + 1) = k := hPk
  have hmP : x.mem P = l.length := hPn
  have hcells : ∀ (y : Data 12), Inv x P f N' k N' y →
      ∀ j : Fin (l.take c).length, VecAt w y.mem (y.mem (f + 2 + j)) ((l.take c).get j)
        (f + 2 + N') := by
    intro y hy j
    obtain ⟨-, -, -, -, -, -, -, hmem, -, -, hc'⟩ := hy
    have hj : (j : ℕ) < N' := by have := j.2; omega
    have hjN : (j : ℕ) < l.length := by omega
    have e : (l.take c).get j = l.get ⟨j, hjN⟩ := by
      simp [List.get_eq_getElem, List.getElem_take]
    rw [hc' j hj, e]
    exact ((hPV ⟨j, hjN⟩).mono_mem hmem).mono (by omega)
  have hfinal : ∀ (y : Data 12), Inv x P f N' k N' y → y.regs pv = P →
      VecListAt w y.mem f (l.take c).get (f + 2 + N') := by
    intro y hy _
    refine ⟨by rw [hN'def, hN']; omega, by rw [hy.2.2.2.2.2.2.2.2.1, hN'def, hN'], ?_,
      hcells y hy⟩
    exact hy.2.2.2.2.2.2.2.2.2.1
  unfold program
  by_cases hcN : c < l.length
  · have hN'e : c = N' := by rw [← hN']; exact (Nat.min_eq_left hcN.le).symm
    subst hN'e
    wram_exec [hmP, hc, hcN, hf, hmP1, hPv]
    refine WP.name fun y₁ hy₁ => ?_
    have hk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
    have hI₁ : Inv x P f c k (y₁.regs kk) y₁ := by
      rw [hk₁]
      subst hy₁
      refine ⟨by wram_simp [hPv], by wram_simp, by wram_simp, by wram_simp [hPv, hmP],
        by wram_simp [hPv], by wram_simp, by wram_simp [hPv, hmP], fun c' hc' => ?_, ?_, ?_,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · have h₁ : c' ≠ f + 1 := by omega
        have h₂ : c' ≠ f := by omega
        wram_simp [h₁, h₂]
      · have h₁ : f ≠ f + 1 := by omega
        wram_simp [h₁]
      · have h₂ : P + 1 ≠ f := by omega
        wram_simp [h₂, hmP1]
    obtain ⟨y₂, hy₂, hI₂, -⟩ :=
      ExecWithin.loop_count (index := kk) (limit := n) (body := body) (Inv x P f c k)
        (fun y hy => hy.2.2.2.1) (body_step hPf hN'N hfN) (by rw [hk₁]; exact Nat.zero_le _) hI₁
    rw [hk₁, Nat.sub_zero] at hy₂
    obtain ⟨hpv₂, hres₂, -, -, -, -, hfr₂, hmem₂, -, -, -⟩ := id hI₂
    have hcnt₂ : y₂.regs cnt = c := by
      rw [ExecWithin.regs_eq hy₂ (by decide)]
      subst hy₁; wram_simp [hc]
    refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ?_, by rw [hfr₂]; omega,
      by rw [hfr₂, hal]; omega, hmem₂, by rw [hpv₂], hcnt₂⟩
    rw [hfr₂]
    exact hfinal y₂ hI₂ hpv₂
  · have hN'e : N' = l.length := by rw [← hN']; exact Nat.min_eq_right (by omega)
    subst hN'e
    wram_exec [hmP, hc, hcN, hf, hmP1, hPv]
    refine WP.name fun y₁ hy₁ => ?_
    have hk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
    have hI₁ : Inv x P f l.length k (y₁.regs kk) y₁ := by
      rw [hk₁]
      subst hy₁
      refine ⟨by wram_simp [hPv], by wram_simp, by wram_simp, by wram_simp [hPv, hmP],
        by wram_simp [hPv], by wram_simp, by wram_simp [hPv, hmP], fun c' hc' => ?_, ?_, ?_,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · have h₁ : c' ≠ f + 1 := by omega
        have h₂ : c' ≠ f := by omega
        wram_simp [h₁, h₂]
      · have h₁ : f ≠ f + 1 := by omega
        wram_simp [h₁]
      · have h₂ : P + 1 ≠ f := by omega
        wram_simp [h₂, hmP1]
    obtain ⟨y₂, hy₂, hI₂, -⟩ :=
      ExecWithin.loop_count (index := kk) (limit := n) (body := body) (Inv x P f l.length k)
        (fun y hy => hy.2.2.2.1) (body_step hPf le_rfl hfN) (by rw [hk₁]; exact Nat.zero_le _)
        hI₁
    rw [hk₁, Nat.sub_zero] at hy₂
    obtain ⟨hpv₂, hres₂, -, -, -, -, hfr₂, hmem₂, -, -, -⟩ := id hI₂
    have hcnt₂ : y₂.regs cnt = c := by
      rw [ExecWithin.regs_eq hy₂ (by decide)]
      subst hy₁; wram_simp [hc]
    refine WP.of_execWithin hy₂ ⟨by unfold time; omega, hres₂, ?_, by rw [hfr₂]; omega,
      by rw [hfr₂, hal]; omega, hmem₂, by rw [hpv₂], hcnt₂⟩
    rw [hfr₂]
    exact hfinal y₂ hI₂ hpv₂

/-- **The first `c` vectors of a list on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {k c f : ℕ} {l : List (Fin k → ℚ)} (hf : x.regs (g frontier) = f)
    (hc : x.regs (g cnt) = c) (hl : VecListAt w x.mem (x.regs (g pv)) l.get f)
    (hfit : Fits w (f + alloc c)) :
    ∃ y, ExecWithin w (program.rename g) x y (time c) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (l.take c).get (y.regs (g frontier)) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc c ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g cnt) = c ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hc hl hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end TakeVecsW

/-! ### The rational matrices of a list of elements of `GL_d(ℤ)` -/

namespace RmListW

/-- The bank of `IntFlatW` (registers `0, …, 13`). -/
def gF : Fin 14 → Fin 30 := Fin.castLE (by norm_num)

/-- The bank of `IntFlatW` is injective. -/
theorem gF_injective : gF.Injective := Fin.castLE_injective _

/-- Bank register `IntFlatW.pu`. -/
abbrev fPu : Fin 30 := 0
/-- Bank register `IntFlatW.frontier`. -/
abbrev fFr : Fin 30 := 1
/-- Input: the elements (`GLListAt`; preserved). -/
abbrev pl : Fin 30 := 14
/-- Input: the dimension `d` (preserved). -/
abbrev dd : Fin 30 := 15
/-- The frontier. -/
abbrev frontier : Fin 30 := 16
/-- Output: the address of the list of flattened matrices. -/
abbrev res : Fin 30 := 17
/-- Constant one. -/
abbrev one : Fin 30 := 18
/-- Constant two. -/
abbrev two : Fin 30 := 19
/-- Constant three. -/
abbrev three : Fin 30 := 20
/-- The number of elements. -/
abbrev n : Fin 30 := 21
/-- Loop index. -/
abbrev kk : Fin 30 := 22
/-- Scratch. -/
abbrev t : Fin 30 := 23
/-- Address scratch. -/
abbrev a : Fin 30 := 24
/-- `pl + 1`. -/
abbrev pl1 : Fin 30 := 25
/-- The size `IntFlatW.alloc d = 3 d² + 3` of one flattened matrix. -/
abbrev blk : Fin 30 := 26
/-- The initial frontier (the first flattened matrix). -/
abbrev f0 : Fin 30 := 27
/-- `res + 2`. -/
abbrev dst : Fin 30 := 28
/-- The address of the current flattened matrix. -/
abbrev p : Fin 30 := 29

/-- One element flattened at the frontier (`IntFlatW`). -/
def body₁ : Code .standard 30 := ram[
  t ← pl1 + kk; t ← *t; fPu ← t; fFr ← frontier;
  ⟪HalvingToolsW.IntFlatW.program.rename gF⟫; frontier ← fFr; kk ← kk + one ]

/-- One pointer: the address of the `kk`-th block. -/
def body₂ : Code .standard 30 := ram[ a ← dst + kk; *a ← p; p ← p + blk; kk ← kk + one ]

/-- **The rational matrices `gens.map rm`**, flattened (`IsoMat.MatListAt`): the matrices one
after the other at the frontier, then the list of their addresses above them. -/
def program : Code .standard 30 := ram[
  one ← #1; two ← #2; three ← #3; n ← *pl; pl1 ← pl + one; t ← dd * dd; blk ← t * three;
  blk ← blk + three; f0 ← frontier; kk ← #0;
  while kk < n do [ ⟪body₁⟫ ];
  res ← frontier; *res ← n; a ← res + one; t ← dd * dd; *a ← t; dst ← res + two;
  t ← dst + n; frontier ← t; p ← f0; kk ← #0;
  while kk < n do [ ⟪body₂⟫ ] ]

/-- The instruction bound, for `n` elements of size `d`. -/
def time (n d : ℕ) : ℕ := n * (HalvingToolsW.IntFlatW.time d + 6 + 2) + n * (4 + 2) + 40

/-- The cells allocated (one extra block for the arithmetic of the block size). -/
def alloc (n d : ℕ) : ℕ := (n + 1) * HalvingToolsW.IntFlatW.alloc d + n + 2

/-- The invariant of the first loop after `k₀` elements. -/
def Inv₁ (w : ℕ) (x : Data 30) {d : ℕ} (gens : List (GL (Fin d) ℤ)) (P f A : ℕ) (k₀ : ℕ)
    (y : Data 30) : Prop :=
  y.regs pl = P ∧ y.regs dd = d ∧ y.regs one = 1 ∧ y.regs n = gens.length ∧
    y.regs pl1 = P + 1 ∧ y.regs blk = A ∧ y.regs f0 = f ∧ y.regs frontier = f + k₀ * A ∧
    y.regs two = 2 ∧ (∀ c < f, y.mem c = x.mem c) ∧
    ∀ j (hj : j < gens.length), j < k₀ →
      VecAt w y.mem (f + j * A) (flatEquiv d (ratMat (gens[j]).1)) (f + k₀ * A)

/-- **One element flattened.** -/
theorem body₁_step {w : ℕ} (hw : 2 ≤ w) {x : Data 30} {d P f : ℕ}
    {gens : List (GL (Fin d) ℤ)} (hS : GLListAt w x.mem P gens f)
    (hfit : Fits w (f + gens.length * HalvingToolsW.IntFlatW.alloc d)) (y : Data 30)
    (hy : Inv₁ w x gens P f (HalvingToolsW.IntFlatW.alloc d) (y.regs kk) y)
    (hlt : y.regs kk < gens.length) :
    ∃ z, ExecWithin w body₁ y z (HalvingToolsW.IntFlatW.time d + 6) ∧
      Inv₁ w x gens P f (HalvingToolsW.IntFlatW.alloc d) (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨k₀, hk⟩ : ∃ v, y.regs kk = v := ⟨_, rfl⟩
  rw [hk] at hy hlt ⊢
  set A := HalvingToolsW.IntFlatW.alloc d with hA
  obtain ⟨hpl, hdd, hone, hn, hpl1, hblk, hf0, hfr, htwo, hmem, hV⟩ := hy
  have hP := hS.1
  have hkA : (k₀ + 1) * A ≤ gens.length * A := Nat.mul_le_mul_right _ (by omega)
  have hkA' : k₀ * A + A = (k₀ + 1) * A := by rw [Nat.succ_mul]
  have hf1 : Fits w (P + 1 + k₀) := hfit.of_le (by omega)
  have hf2 : Fits w (k₀ + 1) := hfit.of_le (by nlinarith)
  have hptr : y.mem (P + 1 + k₀) = x.mem (P + 1 + k₀) := hmem _ (by omega)
  have hM : IntMatTableAt w y.mem (x.mem (P + 1 + k₀)) (gens[k₀]).1 (f + k₀ * A) :=
    ((hS.2.2 k₀ hlt).mono_mem hmem).mono (by omega)
  unfold body₁
  wram_exec [hpl1, hk, hptr, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ q : Fin 30, 14 ≤ q.val → q ≠ t → y₁.regs q = y.regs q := by
    intro q hq hqt
    have n₁ : q ≠ fPu := Fin.ne_of_val_ne (by show q.val ≠ 0; omega)
    have n₂ : q ≠ fFr := Fin.ne_of_val_ne (by show q.val ≠ 1; omega)
    subst hy₁
    wram_simp
  have ht₁ : y₁.regs t = x.mem (P + 1 + k₀) := by subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, hres₂, hV₂, hfr₂, hm₂, -, hframe₂⟩ :=
    HalvingToolsW.IntFlatW.exec_rename gF gF_injective hw y₁ (M := (gens[k₀]).1)
      (f := f + k₀ * A)
      (show y₁.regs fFr = f + k₀ * A by subst hy₁; wram_simp)
      (show IntMatTableAt w y₁.mem (y₁.regs fPu) (gens[k₀]).1 (f + k₀ * A) by
        rw [em₁, show y₁.regs fPu = x.mem (P + 1 + k₀) by subst hy₁; wram_simp]; exact hM)
      (hfit.of_le (by omega))
  have k₂ : ∀ q : Fin 30, 14 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hframe₂ q fun k e => by
      have := congrArg Fin.val e
      simp only [gF, Fin.val_castLE] at this
      omega
  have hfr₂' : y₂.regs fFr = f + k₀ * A + A := hfr₂
  refine WP.of_execWithin hy₂ ?_
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), g₁ one (by simp) (by decide), hone]
  have y₂kk : y₂.regs kk = k₀ := by rw [k₂ kk (by simp), g₁ kk (by simp) (by decide), hk]
  wram_exec [hfr₂', y₂one, y₂kk]
  refine ⟨⟨by wram_simp; rw [k₂ pl (by simp), g₁ pl (by simp) (by decide), hpl],
    by wram_simp; rw [k₂ dd (by simp), g₁ dd (by simp) (by decide), hdd],
    by wram_simp; exact y₂one,
    by wram_simp; rw [k₂ n (by simp), g₁ n (by simp) (by decide), hn],
    by wram_simp; rw [k₂ pl1 (by simp), g₁ pl1 (by simp) (by decide), hpl1],
    by wram_simp; rw [k₂ blk (by simp), g₁ blk (by simp) (by decide), hblk],
    by wram_simp; rw [k₂ f0 (by simp), g₁ f0 (by simp) (by decide), hf0],
    by wram_simp; omega,
    by wram_simp; rw [k₂ two (by simp), g₁ two (by simp) (by decide), htwo],
    fun c hc => ?_, fun j hj hjk => ?_⟩, by wram_simp⟩
  · wram_simp
    exact ((hm₂ c (by omega)).trans (congrFun em₁ c)).trans (hmem c hc)
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hj' | rfl
    · have h₁ := (hV j hj hj').mono_mem fun c hc => (hm₂ c hc).trans (congrFun em₁ c)
      exact h₁.mono (by omega)
    · have hV₂' : VecAt w y₂.mem (f + j * A) (flatEquiv d (ratMat (gens[j]).1))
          (f + j * A + A) := by rw [← hfr₂']; exact hV₂
      have e : f + j * A + A = f + (j + 1) * A := by rw [Nat.succ_mul]; omega
      rw [← e]
      exact hV₂'

/-- The invariant of the second loop after `j₀` pointers (`m₁` the memory after the first loop,
`R = f + n A` the address of the list). -/
def Inv₂ (m₁ : ℕ → ℕ) (P d R f A N : ℕ) (j₀ : ℕ) (y : Data 30) : Prop :=
  y.regs pl = P ∧ y.regs dd = d ∧ y.regs dst = R + 2 ∧ y.regs p = f + j₀ * A ∧
    y.regs blk = A ∧ y.regs one = 1 ∧ y.regs n = N ∧ y.regs res = R ∧
    y.regs frontier = R + 2 + N ∧ (∀ c < R, y.mem c = m₁ c) ∧ y.mem R = N ∧
    y.mem (R + 1) = d * d ∧ ∀ j < j₀, y.mem (R + 2 + j) = f + j * A

/-- **One pointer.** -/
theorem body₂_step {w : ℕ} {m₁ : ℕ → ℕ} {P d R f A N : ℕ} (hR : R = f + N * A)
    (hfit : Fits w (R + 2 + N)) (y : Data 30) (hy : Inv₂ m₁ P d R f A N (y.regs kk) y)
    (hlt : y.regs kk < N) :
    ∃ z, ExecWithin w body₂ y z 4 ∧ Inv₂ m₁ P d R f A N (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨j₀, hj⟩ : ∃ v, y.regs kk = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hpl, hdd, hdst, hp, hblk, hone, hn, hres, hfr, hmem, hm0, hm1, hcells⟩ := hy
  have hjA : (j₀ + 1) * A ≤ N * A := Nat.mul_le_mul_right _ (by omega)
  have hjA' : j₀ * A + A = (j₀ + 1) * A := by rw [Nat.succ_mul]
  have hf1 : Fits w (R + 2 + j₀) := hfit.of_le (by omega)
  have hf2 : Fits w (f + j₀ * A + A) := hfit.of_le (by omega)
  have hf3 : Fits w (j₀ + 1) := hfit.of_le (by omega)
  unfold body₂
  wram_exec [hdst, hj, hp, hblk, hone]
  refine ⟨⟨by wram_simp [hpl], by wram_simp [hdd], by wram_simp [hdst], by wram_simp; omega,
    by wram_simp [hblk], by wram_simp [hone], by wram_simp [hn], by wram_simp [hres],
    by wram_simp [hfr], fun c hc => ?_, ?_, ?_, fun j hj' => ?_⟩, by wram_simp⟩
  · have hne : c ≠ R + 2 + j₀ := by omega
    wram_simp [hne]; exact hmem c hc
  · have hne : R ≠ R + 2 + j₀ := by omega
    wram_simp [hne]; exact hm0
  · have hne : R + 1 ≠ R + 2 + j₀ := by omega
    wram_simp [hne]; exact hm1
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
    · have hne : R + 2 + j ≠ R + 2 + j₀ := by omega
      wram_simp [hne]; exact hcells j hj''
    · wram_simp

set_option maxHeartbeats 4000000 in
/-- **The rational matrices of a list of elements on the word RAM** (`gens.map rm`, flattened:
`IsoMat.MatListAt`, the header `[|gens|, d²]` even for no elements). With the elements at `pl`
(`GLListAt`) below the frontier `f`, `d` in `dd`, `w ≥ 2` and `f + alloc |gens| d` fitting a word,
the program flattens every matrix (`IntFlatW`) one after the other from `f`, then writes the list
of their addresses above them; the address of the list is left in `res`, within
`time |gens| d` instructions. Memory below `f`, `pl` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 30) {d f : ℕ} {gens : List (GL (Fin d) ℤ)}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hS : GLListAt w x.mem (x.regs pl) gens f)
    (hfit : Fits w (f + alloc gens.length d)) :
    ∃ y, ExecWithin w program x y (time gens.length d) ∧ f ≤ y.regs res ∧
      IsoMat.MatListAt w y.mem (y.regs res) (gens.map rm) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc gens.length d ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pl = x.regs pl ∧ y.regs dd = d := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs pl = v := ⟨_, rfl⟩
  rw [hP] at hS ⊢
  have hAd : HalvingToolsW.IntFlatW.alloc d = 3 * (d * d) + 3 := rfl
  have hal : alloc gens.length d =
      (gens.length + 1) * HalvingToolsW.IntFlatW.alloc d + gens.length + 2 := rfl
  have hNA : (gens.length + 1) * HalvingToolsW.IntFlatW.alloc d =
      gens.length * HalvingToolsW.IntFlatW.alloc d + HalvingToolsW.IntFlatW.alloc d :=
    Nat.succ_mul _ _
  have hlen := hS.2.1
  have hPf := hS.1
  have h1 : Fits w 1 := (fits_self w).of_le (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h0 : Fits w 0 := fits_zero w
  have hdd2 : Fits w (d * d) := hfit.of_le (by omega)
  have hd3 : Fits w (d * d * 3) := hfit.of_le (by omega)
  have hA3 : Fits w (d * d * 3 + 3) := hfit.of_le (by omega)
  have hP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hNf : Fits w gens.length := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hlen, hdd, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv₁ w x gens P f (HalvingToolsW.IntFlatW.alloc d) (y₁.regs kk) y₁ := by
    rw [hk₁]
    subst hy₁
    refine ⟨by wram_simp [hP], by wram_simp [hdd], by wram_simp, by wram_simp [hP, hlen],
      by wram_simp [hP], by wram_simp [hdd]; omega, by wram_simp [hf], by wram_simp [hf]; omega,
      by wram_simp, fun c _ => by wram_simp, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, hI₂, hkk₂⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body₁)
      (Inv₁ w x gens P f (HalvingToolsW.IntFlatW.alloc d))
      (fun y hy => hy.2.2.2.1) (body₁_step hw hS (hfit.of_le (by omega)))
      (by rw [hk₁]; exact Nat.zero_le _) hI₁
  rw [hk₁, Nat.sub_zero] at hy₂
  obtain ⟨hpl₂, hdd₂, hone₂, hn₂, -, hblk₂, hf0₂, hfr₂, htwo₂, hmem₂, hV₂⟩ := hI₂
  refine WP.of_execWithin hy₂ ?_
  have hR2 : Fits w (f + gens.length * HalvingToolsW.IntFlatW.alloc d + 2 + gens.length) :=
    hfit.of_le (by omega)
  have hR1 : Fits w (f + gens.length * HalvingToolsW.IntFlatW.alloc d + 1) :=
    hfit.of_le (by omega)
  have hR2' : Fits w (f + gens.length * HalvingToolsW.IntFlatW.alloc d + 2) :=
    hfit.of_le (by omega)
  wram_exec [hfr₂, hn₂, hone₂, hdd₂, htwo₂, hf0₂]
  refine WP.name fun y₃ hy₃ => ?_
  have hk₃ : y₃.regs kk = 0 := by subst hy₃; wram_simp
  have hI₃ : Inv₂ y₂.mem P d (f + gens.length * HalvingToolsW.IntFlatW.alloc d) f
      (HalvingToolsW.IntFlatW.alloc d) gens.length (y₃.regs kk) y₃ := by
    rw [hk₃]
    subst hy₃
    refine ⟨by wram_simp [hpl₂], by wram_simp [hdd₂], by wram_simp, by wram_simp [hf0₂]; omega,
      by wram_simp [hblk₂], by wram_simp [hone₂], by wram_simp [hn₂], by wram_simp,
      by wram_simp, fun c hc => ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have h₁ : c ≠ f + gens.length * HalvingToolsW.IntFlatW.alloc d + 1 := by omega
      have h₂ : c ≠ f + gens.length * HalvingToolsW.IntFlatW.alloc d := by omega
      wram_simp [h₁, h₂]
    · have h₁ : f + gens.length * HalvingToolsW.IntFlatW.alloc d ≠
          f + gens.length * HalvingToolsW.IntFlatW.alloc d + 1 := by omega
      wram_simp [h₁, hn₂]
    · wram_simp
  obtain ⟨y₄, hy₄, hI₄, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := n) (body := body₂)
      (Inv₂ y₂.mem P d (f + gens.length * HalvingToolsW.IntFlatW.alloc d) f
        (HalvingToolsW.IntFlatW.alloc d) gens.length) (fun y hy => hy.2.2.2.2.2.2.1)
      (body₂_step rfl hR2) (by rw [hk₃]; exact Nat.zero_le _) hI₃
  rw [hk₃, Nat.sub_zero] at hy₄
  obtain ⟨hpl₄, hdd₄, -, -, -, -, -, hres₄, hfr₄, hmem₄, hm0₄, hm1₄, hc₄⟩ := hI₄
  have hfinal : IsoMat.MatListAt w y₄.mem (f + gens.length * HalvingToolsW.IntFlatW.alloc d)
      (gens.map rm) (f + gens.length * HalvingToolsW.IntFlatW.alloc d + 2 + gens.length) := by
    have hl : ((gens.map rm).map (flatEquiv d)).length = gens.length := by simp
    refine ⟨by rw [hl]; omega, by rw [hm0₄, hl], hm1₄, fun j => ?_⟩
    have hj : (j : ℕ) < gens.length := lt_of_lt_of_eq j.2 hl
    rw [hc₄ j hj]
    have e : ((gens.map rm).map (flatEquiv d)).get j =
        flatEquiv d (ratMat (gens[(j : ℕ)]).1) := by
      simp [List.get_eq_getElem, rm]
    rw [e]
    have hV := hV₂ j hj hj
    exact (hV.mono_mem fun c hc => hmem₄ c (by omega)).mono (by omega)
  refine WP.of_execWithin hy₄ ⟨by unfold time; omega, by rw [hres₄]; omega, ?_,
    by rw [hfr₄]; omega, by rw [hfr₄, hal]; omega, fun c hc => ?_, hpl₄, hdd₄⟩
  · rw [hres₄, hfr₄]
    exact hfinal
  · rw [hmem₄ c (by omega), hmem₂ c hc]

/-- **The rational matrices of a list of elements on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 30 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {d f : ℕ} {gens : List (GL (Fin d) ℤ)} (hf : x.regs (g frontier) = f)
    (hdd : x.regs (g dd) = d) (hS : GLListAt w x.mem (x.regs (g pl)) gens f)
    (hfit : Fits w (f + alloc gens.length d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time gens.length d) ∧ f ≤ y.regs (g res) ∧
      IsoMat.MatListAt w y.mem (y.regs (g res)) (gens.map rm) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc gens.length d ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pl) = x.regs (g pl) ∧ y.regs (g dd) = d ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hdd hS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RmListW

end SingleExponentialLIP.WordRAM.Lemma16W
