import SingleExponentialLIP.WordRAM.Linear.Lemma16W

/-!
# Lemma 16 on the word RAM: extending the chain of halvings

The new states of the halving step (Lemma 14 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, Section 5.1; `halvingStepD`, `homStepD` of
`WordRAM/Linear/Lemma16WF.lean`) extend the chain of halvings of the symbols by one bit (`true` for
`Ω₁`, `false` for `Ω₂`). `ChainExtW` writes the word array `chainWords (bs ++ [b])` fresh at the
frontier from the array of `chainWords bs` and the word of `b`. No numbered statement of the paper
is proved here.

* `ChainExtW` (10 registers: `pb 0` the chain, `nb 1` its length, `bit 2` the new word, `frontier 3`,
  `res 4`): `time n = 7 n + 12`, the cells `[f, f + n + 1)`; `exec`, `exec_rename`.
* `getD_chainWords_append_lt`, `getD_chainWords_append_self`: the words of the extended chain.
-/

namespace SingleExponentialLIP.WordRAM.Lemma16W

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-- The words of the extended chain below the old length. -/
theorem getD_chainWords_append_lt (bs : List Bool) (b : Bool) {j : ℕ} (hj : j < bs.length) :
    (chainWords (bs ++ [b])).getD j 0 = (chainWords bs).getD j 0 := by
  rw [chainWords_append, List.getD_append _ _ _ _ (by rw [length_chainWords]; exact hj)]

/-- The word of the new bit. -/
theorem getD_chainWords_append_self (bs : List Bool) (b : Bool) :
    (chainWords (bs ++ [b])).getD bs.length 0 = if b then 1 else 0 := by
  rw [chainWords_append, List.getD_append_right _ _ _ _ (by rw [length_chainWords]),
    length_chainWords, Nat.sub_self]
  rfl

namespace ChainExtW

/-- Input: the words of the chain (`WordsAt`; preserved). -/
abbrev pb : Fin 10 := 0
/-- Input: the length of the chain (preserved). -/
abbrev nb : Fin 10 := 1
/-- Input: the word of the new bit (preserved). -/
abbrev bit : Fin 10 := 2
/-- The frontier. -/
abbrev frontier : Fin 10 := 3
/-- Output: the address of the extended chain, the initial frontier. -/
abbrev res : Fin 10 := 4
/-- Constant one. -/
abbrev one : Fin 10 := 5
/-- Loop index. -/
abbrev kk : Fin 10 := 6
/-- Scratch. -/
abbrev t : Fin 10 := 7
/-- Address scratch. -/
abbrev a : Fin 10 := 8

/-- One word copied. -/
def body : Code .standard 10 := ram[ t ← pb + kk; t ← *t; a ← res + kk; *a ← t; kk ← kk + one ]

/-- **The extended chain**: the words of the chain copied to the frontier, then the new word. -/
def program : Code .standard 10 := ram[
  one ← #1; res ← frontier; kk ← #0; while kk < nb do [ ⟪body⟫ ];
  a ← res + nb; *a ← bit; t ← a + one; frontier ← t ]

/-- The instruction bound for a chain of `n` bits. -/
def time (n : ℕ) : ℕ := 7 * n + 12

/-- The invariant after `j₀` words. -/
def Inv (x : Data 10) (P f N : ℕ) (j₀ : ℕ) (y : Data 10) : Prop :=
  y.regs pb = P ∧ y.regs nb = N ∧ y.regs bit = x.regs bit ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs frontier = f ∧ (∀ c < f, y.mem c = x.mem c) ∧ ∀ j < j₀, y.mem (f + j) = x.mem (P + j)

/-- **One word.** -/
theorem body_step {w : ℕ} {x : Data 10} {P f N : ℕ} (hP : P + N ≤ f) (hfit : Fits w (f + N + 1))
    (y : Data 10) (hy : Inv x P f N (y.regs kk) y) (hlt : y.regs kk < N) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv x P f N (y.regs kk + 1) z ∧ z.regs kk = y.regs kk + 1 := by
  obtain ⟨j₀, hj⟩ : ∃ v, y.regs kk = v := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hpb, hnb, hbit, hres, hone, hfr, hmem, hcells⟩ := hy
  have hf1 : Fits w (P + j₀) := hfit.of_le (by omega)
  have hf2 : Fits w (f + j₀) := hfit.of_le (by omega)
  have hf3 : Fits w (j₀ + 1) := hfit.of_le (by omega)
  have hrd : y.mem (P + j₀) = x.mem (P + j₀) := hmem _ (by omega)
  unfold body
  wram_exec [hpb, hj, hrd, hres, hone]
  refine ⟨⟨by wram_simp [hpb], by wram_simp [hnb], by wram_simp [hbit], by wram_simp [hres],
    by wram_simp [hone], by wram_simp [hfr], fun c hc => ?_, fun j hj' => ?_⟩, by wram_simp⟩
  · have hne : c ≠ f + j₀ := by omega
    wram_simp [hne]; exact hmem c hc
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj'' | rfl
    · have hne : f + j ≠ f + j₀ := by omega
      wram_simp [hne]; exact hcells j hj''
    · wram_simp

set_option maxHeartbeats 2000000 in
/-- **The extended chain on the word RAM.** With the words of a chain `bs` at `pb` (`WordsAt` of
`chainWords bs`) below the frontier `f`, `|bs|` in `nb`, the word of `b` in `bit`, and
`f + |bs| + 1` fitting a word, the program writes `chainWords (bs ++ [b])` at `f` (`WordsAt`),
leaves `f` in `res` and sets the frontier to `f + |bs| + 1`, within `time |bs|` instructions.
Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 10) {bs : List Bool} {b : Bool} {f : ℕ}
    (hf : x.regs frontier = f) (hn : x.regs nb = bs.length)
    (hbit : x.regs bit = if b then 1 else 0) (hP : WordsAt x.mem (x.regs pb) (chainWords bs) f)
    (hfit : Fits w (f + bs.length + 1)) :
    ∃ y, ExecWithin w program x y (time bs.length) ∧ y.regs res = f ∧
      WordsAt y.mem f (chainWords (bs ++ [b])) (y.regs frontier) ∧
      y.regs frontier = f + bs.length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pb = x.regs pb ∧ y.regs nb = x.regs nb ∧ y.regs bit = x.regs bit := by
  obtain ⟨P, hPb⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPb] at hP ⊢
  have hPf : P + bs.length ≤ f := by have := hP.1; rw [length_chainWords] at this; exact this
  have hPw : ∀ j < bs.length, x.mem (P + j) = (chainWords bs).getD j 0 := fun j hj =>
    hP.2 j (by rw [length_chainWords]; exact hj)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h0 : Fits w 0 := hfit.of_le (by omega)
  have hff : Fits w f := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have hk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x P f bs.length (y₁.regs kk) y₁ := by
    rw [hk₁]
    subst hy₁
    refine ⟨by wram_simp [hPb], by wram_simp [hn], by wram_simp, by wram_simp [hf], by wram_simp,
      by wram_simp [hf], fun c _ => by wram_simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨y₂, hy₂, ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := nb) (body := body) (Inv x P f bs.length)
      (fun y hy => hy.2.1) (body_step hPf (by omega)) (by rw [hk₁]; exact Nat.zero_le _) hI₁
  rw [hk₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  have hfn : Fits w (f + bs.length) := hfit.of_le (by omega)
  have hbit' : y₂.regs bit = if b then 1 else 0 := by rw [c₃, hbit]
  wram_exec [c₄, c₂, hbit', c₅]
  refine ⟨by unfold time; omega, by wram_simp [c₄], ⟨?_, fun j hj => ?_⟩, by wram_simp [c₄, c₂],
    fun c hc => ?_, by wram_simp [c₁, hPb], by wram_simp [c₂, hn], by wram_simp [c₃]⟩
  · wram_simp [c₄, c₂]
    simp [chainWords]
    omega
  · simp only [chainWords_append, length_chainWords, List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · have hne : f + j ≠ f + bs.length := by omega
      wram_simp [hne]
      rw [c₈ j hj', hPw j hj', getD_chainWords_append_lt bs b hj']
    · wram_simp
      rw [getD_chainWords_append_self]
  · have hne : c ≠ f + bs.length := by omega
    wram_simp [hne]
    exact c₇ c hc

/-- `ChainExtW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (x : Data r)
    {bs : List Bool} {b : Bool} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hn : x.regs (g nb) = bs.length) (hbit : x.regs (g bit) = if b then 1 else 0)
    (hP : WordsAt x.mem (x.regs (g pb)) (chainWords bs) f) (hfit : Fits w (f + bs.length + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time bs.length) ∧ y.regs (g res) = f ∧
      WordsAt y.mem f (chainWords (bs ++ [b])) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + bs.length + 1 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g nb) = x.regs (g nb) ∧
      y.regs (g bit) = x.regs (g bit) ∧ ∀ q, (∀ k, g k ≠ q) → y.regs q = x.regs q := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hbit hP hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end ChainExtW

end SingleExponentialLIP.WordRAM.Lemma16W
