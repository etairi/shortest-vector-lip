import ShortestVectorLIP.WordRAM.KL90.TransversalW
import ShortestVectorLIP.Algorithm.KL90.AbelianAction

/-!
# [KL90] stages W2–W3 on the word RAM: the conjugation actions `χ` and Lemma 9.5

Word-RAM (Level W) refinement of the two induced actions defined through transversal elements:

* `chi H k = permOfFn (chiFun H k)`, `chiFun H k ω = (k · htr H ω · k⁻¹)(hrep H ω)` (Luk93, Prop.
  7.3: `(δ^h)^{χ(k)} = δ^{h^k}`, `Algorithm/KL90/Centralizer.lean`);
* `abAct A g = permOfFn (abFun A g)`, `abFun A g ω = (g · htr A ω · g⁻¹)(hrep A (g ω))` (Luk93,
  Lemma 9.5, `Algorithm/KL90/AbelianAction.lean`).

Both are `permOfFn (conjFun md lab hs g)` with `conjFun md lab hs g ω = g (hs ω (g⁻¹ (lab ω')))`,
`ω' = ω` (`md = 0`) or `g ω` (`md ≠ 0`), the labels `lab = orbitLabels _` and the transversal
elements `hs = htr _` (`chiFun_eq_conjFun`, `abFun_eq_conjFun`). No result of the paper is proved here.

## The program `ConjTableW` (32 registers: `pg 0, pl 1, ph 2, nn 3, md 4, frontier 5, res 6, …`;
`PermInv` and `PermFnW` share the bank `16, …`)

From `g` (`PermAt`), the labels (`FunAt`), the transversal elements `(List.finRange n).map hs`
(`PermListAt`) and the mode, it writes `g⁻¹` (`PermInv`), the table of `conjFun md lab hs g` (a
`FunAt` array, one pass), and `permOfFn` of it (`PermFnW`) at `res`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

/-! ### Level F -/

section LevelF

variable {n : ℕ}

/-- The pointwise conjugation function: `ω ↦ g (hs ω (g⁻¹ (lab ω')))`, `ω' = ω` for `md = 0` and
`ω' = g ω` otherwise. -/
def conjFun (md : ℕ) (lab : Fin n → Fin n) (hs : Fin n → Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n)) (ω : Fin n) : Fin n :=
  g (hs ω (g⁻¹ (lab (if md = 0 then ω else g ω))))

/-- `χ` is the conjugation function of mode `0`. -/
theorem chiFun_eq_conjFun (H : List (Equiv.Perm (Fin n))) (k : Equiv.Perm (Fin n)) :
    chiFun H k = conjFun 0 (orbitLabels H) (htr H) k := by
  funext ω
  simp only [chiFun, conjFun, Equiv.Perm.mul_apply, ite_true, hrep]

/-- Lemma 9.5's action is the conjugation function of mode `1`. -/
theorem abFun_eq_conjFun (A : List (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) :
    abFun A g = conjFun 1 (orbitLabels A) (htr A) g := by
  funext ω
  simp only [abFun, conjFun, Equiv.Perm.mul_apply, one_ne_zero, ite_false, hrep]

end LevelF

namespace ConjTableW

/-- The bank of `PermInv`: register `j` is register `16 + j`. -/
def ib (j : Fin 12) : Fin 32 := ⟨16 + j.val, by omega⟩
/-- The bank of `PermFnW` (the same cells). -/
def fb (j : Fin 16) : Fin 32 := ⟨16 + j.val, by omega⟩

theorem ib_injective : ib.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ib] at this; exact Fin.ext (by omega)
theorem fb_injective : fb.Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [fb] at this; exact Fin.ext (by omega)
theorem ib_ne (j : Fin 12) (i : Fin 32) (hi : i.val < 16) : ib j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ib] at this; omega
theorem fb_ne (j : Fin 16) (i : Fin 32) (hi : i.val < 16) : fb j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [fb] at this; omega

/-- Input: the permutation `g` (kept). -/
abbrev pg : Fin 32 := 0
/-- Input: the labels (kept). -/
abbrev pl : Fin 32 := 1
/-- Input: the transversal elements (kept). -/
abbrev ph : Fin 32 := 2
/-- Input: the degree `n` (kept). -/
abbrev nn : Fin 32 := 3
/-- Input: the mode (kept). -/
abbrev md : Fin 32 := 4
/-- The frontier. -/
abbrev frontier : Fin 32 := 5
/-- Output: the address of the permutation. -/
abbrev res : Fin 32 := 6
/-- The address of `g⁻¹`. -/
abbrev gi : Fin 32 := 7
/-- The address of the table. -/
abbrev tb : Fin 32 := 8
/-- Loop index (the point `ω`). -/
abbrev kk : Fin 32 := 9
/-- Scratch. -/
abbrev a : Fin 32 := 10
/-- Scratch. -/
abbrev b : Fin 32 := 11
/-- Constant one. -/
abbrev one : Fin 32 := 12
/-- Constant zero. -/
abbrev zero : Fin 32 := 13
/-- Scratch. -/
abbrev c : Fin 32 := 14
/-- Scratch. -/
abbrev d : Fin 32 := 15
/-- Bank register `PermInv.pa`, `PermFnW.pg`. -/
abbrev b0 : Fin 32 := 16
/-- Bank register `PermInv.frontier`, `PermFnW.frontier`. -/
abbrev b2 : Fin 32 := 18
/-- Bank register `PermInv.res`, `PermFnW.res`. -/
abbrev b3 : Fin 32 := 19

/-- One table entry: `g (hs ω (g⁻¹ (lab ω')))` at `tb + 1 + ω`. -/
def tbody : Code .standard 32 := ram[
  a ← kk; if md = zero then [ a ← a ] else [ a ← pg + one; a ← a + kk; a ← *a ];
  b ← pl + one; b ← b + a; b ← *b;
  c ← gi + one; c ← c + b; c ← *c;
  d ← ph + one; d ← d + kk; d ← *d;
  d ← d + one; d ← d + c; d ← *d;
  c ← pg + one; c ← c + d; c ← *c;
  d ← tb + one; d ← d + kk; *d ← c; kk ← kk + one ]

/-- All entries. -/
def tloop : Code .standard 32 := .loop (.lt kk nn) tbody

/-- **The conjugation action** `permOfFn (conjFun md lab hs g)`. -/
def program : Code .standard 32 := ram[
  one ← #1; zero ← #0;
  b0 ← pg; b2 ← frontier; ⟪PermInv.program.rename ib⟫; gi ← b3; frontier ← b2;
  tb ← frontier; *tb ← nn; a ← tb + one; frontier ← a + nn; kk ← #0; ⟪tloop⟫;
  b0 ← tb; b2 ← frontier; ⟪PermFnW.program.rename fb⟫; res ← b3; frontier ← b2 ]

/-- The instruction bound for degree `n`. -/
def time (n : ℕ) : ℕ := PermInv.time n + PermFnW.time n + n * (30 + 2) + 40

/-- The cells allocated for degree `n`. -/
def alloc (n : ℕ) : ℕ := PermInv.alloc n + (n + 1) + PermFnW.alloc n

/-- The table entries by index. -/
def vals {n : ℕ} (M₀ : ℕ) (lab : Fin n → Fin n) (hs : Fin n → Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  if h : k < n then (conjFun M₀ lab hs g ⟨k, h⟩ : ℕ) else 0

/-- The table invariant after `j` entries (memory `M` below the entries, table at `T`). -/
def TInv (P Pl Ph G T N M₀ : ℕ) (V : ℕ → ℕ) (M : ℕ → ℕ) (j : ℕ) (y : Data 32) : Prop :=
  y.regs pg = P ∧ y.regs pl = Pl ∧ y.regs ph = Ph ∧ y.regs gi = G ∧ y.regs tb = T ∧
    y.regs nn = N ∧ y.regs md = M₀ ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    (∀ x < T + 1, y.mem x = M x) ∧ ∀ k < j, y.mem (T + 1 + k) = V k

set_option maxHeartbeats 4000000 in
theorem tbody_step {w n P Pl Ph G T M₀ : ℕ} {M : ℕ → ℕ} {g : Equiv.Perm (Fin n)}
    {lab : Fin n → Fin n} {hs : Fin n → Equiv.Perm (Fin n)}
    (hP : P + 1 + n ≤ T) (hgv : ∀ i : Fin n, M (P + 1 + i) = g i)
    (hPl : Pl + 1 + n ≤ T) (hlv : ∀ i : Fin n, M (Pl + 1 + i) = lab i)
    (hG : G + 1 + n ≤ T) (hgi : ∀ i : Fin n, M (G + 1 + i) = g⁻¹ i)
    (hPh : Ph + 1 + n ≤ T) (hhs : ∀ i : Fin n, PermAt w M (M (Ph + 1 + i)) (hs i) T)
    (hfit : Fits w (T + 1 + n)) (y : Data 32)
    (hy : TInv P Pl Ph G T n M₀ (vals M₀ lab hs g) M (y.regs kk) y) (hlt : y.regs kk < n) :
    ∃ z, ExecWithin w tbody y z 30 ∧ TInv P Pl Ph G T n M₀ (vals M₀ lab hs g) M (y.regs kk + 1) z ∧
      z.regs kk = y.regs kk + 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hlo, hv⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs kk = j := ⟨_, rfl⟩
  rw [hj] at hlt hv ⊢
  set ω : Fin n := ⟨j, hlt⟩ with hω
  set ω' : Fin n := if M₀ = 0 then ω else g ω with hω'
  set e₁ : Fin n := lab ω' with he₁
  set e₂ : Fin n := g⁻¹ e₁ with he₂
  set pt : ℕ := M (Ph + 1 + j) with hpt
  have hpt' : PermAt w M pt (hs ω) T := hhs ω
  set e₃ : Fin n := hs ω e₂ with he₃
  set e₄ : Fin n := g e₃ with he₄
  have hval : vals M₀ lab hs g j = (e₄ : ℕ) := by
    unfold vals; rw [dite_eq_left hlt]; rfl
  have r1 : y.mem (P + 1 + j) = (g ω : ℕ) := by rw [hlo _ (by omega)]; exact hgv ω
  have r2 : y.mem (Pl + 1 + (ω' : ℕ)) = (e₁ : ℕ) := by rw [hlo _ (by omega)]; exact hlv ω'
  have r3 : y.mem (G + 1 + (e₁ : ℕ)) = (e₂ : ℕ) := by rw [hlo _ (by omega)]; exact hgi e₁
  have r4 : y.mem (Ph + 1 + j) = pt := hlo _ (by omega)
  have hptT := hpt'.1
  have r5 : y.mem (pt + 1 + (e₂ : ℕ)) = (e₃ : ℕ) := by
    rw [hlo _ (by omega)]; exact hpt'.2.2 e₂
  have r6 : y.mem (P + 1 + (e₃ : ℕ)) = (e₄ : ℕ) := by rw [hlo _ (by omega)]; exact hgv e₃
  have hω'v : ((ω' : Fin n) : ℕ) = if M₀ = 0 then j else (g ω : ℕ) := by
    rw [hω']; split_ifs <;> rfl
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have f2 : Fits w (P + 1 + j) := hfit.of_le (by omega)
  have f3 : Fits w (Pl + 1) := hfit.of_le (by omega)
  have f4 : Fits w (Pl + 1 + (ω' : ℕ)) := hfit.of_le (by omega)
  have f5 : Fits w (G + 1) := hfit.of_le (by omega)
  have f6 : Fits w (G + 1 + (e₁ : ℕ)) := hfit.of_le (by omega)
  have f7 : Fits w (Ph + 1) := hfit.of_le (by omega)
  have f8 : Fits w (Ph + 1 + j) := hfit.of_le (by omega)
  have f9 : Fits w (pt + 1) := hfit.of_le (by omega)
  have f10 : Fits w (pt + 1 + (e₂ : ℕ)) := hfit.of_le (by omega)
  have f11 : Fits w (P + 1 + (e₃ : ℕ)) := hfit.of_le (by omega)
  have f12 : Fits w (T + 1) := hfit.of_le (by omega)
  have f13 : Fits w (T + 1 + j) := hfit.of_le (by omega)
  have f14 : Fits w (j + 1) := hfit.of_le (by omega)
  by_cases hm : M₀ = 0
  · have hω'j : ((ω' : Fin n) : ℕ) = j := by rw [hω'v, ite_eq_left hm]
    rw [hω'j] at r2 f4
    unfold tbody
    wram_exec [h0, h1, h2, h3, h4, h6, h7, h8, hj, hm, r1, r2, r3, r4, r5, r6]
    refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5], by wram_simp [h6], by wram_simp [h7],
      by wram_simp [h8], fun x hx => ?_, fun k hk => ?_⟩, by wram_simp⟩
    · wram_simp; exact hlo x hx
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · wram_simp; exact hv k hk
      · wram_simp; exact hval.symm
  · have hω'j : ((ω' : Fin n) : ℕ) = (g ω : ℕ) := by rw [hω'v, ite_eq_right hm]
    rw [hω'j] at r2 f4
    unfold tbody
    wram_exec [h0, h1, h2, h3, h4, h6, h7, h8, hj, hm, r1, r2, r3, r4, r5, r6]
    refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [h4], by wram_simp [h5], by wram_simp [h6], by wram_simp [h7],
      by wram_simp [h8], fun x hx => ?_, fun k hk => ?_⟩, by wram_simp⟩
    · wram_simp; exact hlo x hx
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · wram_simp; exact hv k hk
      · wram_simp; exact hval.symm

set_option maxHeartbeats 4000000 in
/-- **The conjugation action.** With `g` (`PermAt`, degree `n` in `nn`) at `pg`, labels
`lab` (`FunAt`) at `pl`, the transversal elements `(List.finRange n).map hs` (`PermListAt`) at
`ph`, all below the frontier `f`, the mode `M₀` in `md`, and `f + alloc n` fitting a word, the
program writes `permOfFn (conjFun M₀ lab hs g)` (`PermAt`) at `res`, within `time n`
instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec {w : ℕ} (x : Data 32) {n f M₀ : ℕ} {g : Equiv.Perm (Fin n)} {lab : Fin n → Fin n}
    {hs : Fin n → Equiv.Perm (Fin n)} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hmd : x.regs md = M₀) (hg : PermAt w x.mem (x.regs pg) g f)
    (hl : FunAt x.mem (x.regs pl) lab f)
    (hh : PermListAt w x.mem (x.regs ph) ((List.finRange n).map hs) f)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧
      PermAt w y.mem (y.regs res) (permOfFn (conjFun M₀ lab hs g)) (y.regs frontier) ∧
      f ≤ y.regs res ∧ y.regs frontier ≤ f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pg = x.regs pg ∧ y.regs pl = x.regs pl ∧ y.regs ph = x.regs ph ∧
      y.regs nn = n ∧ y.regs md = M₀ := by
  have hal : alloc n = n + 1 + (n + 1) + (2 * n + 1) := rfl
  obtain ⟨P, hP⟩ : ∃ v, x.regs pg = v := ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ v, x.regs pl = v := ⟨_, rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ v, x.regs ph = v := ⟨_, rfl⟩
  rw [hP] at hg; rw [hPl] at hl; rw [hPh] at hh
  have hgf := hg.1
  have hlf := hl.1
  have hhf := hh.1
  have hhl : ((List.finRange n).map hs).length = n := by simp
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hP]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (PermInv.exec (w := w) (y₁.comap ib) (N := n) (σ := g) (f := f)
      (by show y₁.regs b2 = f; subst hy₁; wram_simp [hf])
      (by show PermAt w y₁.mem (y₁.regs b0) g f; subst hy₁; wram_simp [hP]; exact hg)
      (hfit.of_le (by unfold PermInv.alloc; omega)))
    renamed ib_injective with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin 32, q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => ib_ne k q hq
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b2 = v := ⟨_, rfl⟩
  have hres₂' : y₂.regs b3 = f := hres₂
  have hP₂' : PermAt w y₂.mem f g⁻¹ F₁ := by rw [← hF₁]; exact hP₂
  have hhi₂' : F₁ ≤ f + PermInv.alloc n := by rw [← hF₁]; exact hhi₂
  have hlo₂ : f + 1 + n ≤ F₁ := hP₂'.1
  have hPA : PermInv.alloc n = n + 1 := rfl
  have fF : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have fn : Fits w n := hfit.of_le (by omega)
  have y₂nn : y₂.regs nn = n := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [hnn]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp)]; subst hy₁; wram_simp
  wram_exec [hres₂', hF₁, y₂nn, y₂one]
  refine WP.name fun y₃ hy₃ => ?_
  have r₃ : ∀ q : Fin 32, q.val < 16 → q ≠ gi → q ≠ frontier → q ≠ tb → q ≠ a → q ≠ kk →
      y₃.regs q = y₁.regs q := by
    intro q hq e1 e2 e3 e4 e5; rw [← k₂ q hq]; subst hy₃; wram_simp
  have r₁ : ∀ q : Fin 32, q.val < 16 → q ≠ one → q ≠ zero → y₁.regs q = x.regs q := by
    intro q hq e1 e2
    have e3 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e4 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    subst hy₁; wram_simp
  have m₃ : ∀ c < F₁, y₃.mem c = y₂.mem c := fun c hc => by subst hy₃; wram_simp
  have m₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have hTI : TInv P Pl Ph f F₁ n M₀ (vals M₀ lab hs g) y₃.mem (y₃.regs kk) y₃ := by
    have hk : y₃.regs kk = 0 := by subst hy₃; wram_simp
    rw [hk]
    refine ⟨?_, ?_, ?_, by subst hy₃; wram_simp, by subst hy₃; wram_simp,
      by subst hy₃; wram_simp [y₂nn], ?_, by subst hy₃; wram_simp [y₂one], ?_,
      fun x _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rw [r₃ pg (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ pg (by simp) (by decide) (by decide), hP]
    · rw [r₃ pl (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ pl (by simp) (by decide) (by decide), hPl]
    · rw [r₃ ph (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ ph (by simp) (by decide) (by decide), hPh]
    · rw [r₃ md (by simp) (by decide) (by decide) (by decide) (by decide) (by decide),
        r₁ md (by simp) (by decide) (by decide), hmd]
    · rw [r₃ zero (by simp) (by decide) (by decide) (by decide) (by decide) (by decide)]
      subst hy₁; wram_simp
  have hk₃ : y₃.regs kk = 0 := by subst hy₃; wram_simp
  have hgv : ∀ i : Fin n, y₃.mem (P + 1 + i) = g i := fun i => by
    rw [m₃ _ (by omega), m₂ _ (by omega)]; exact hg.2.2 i
  have hlv : ∀ i : Fin n, y₃.mem (Pl + 1 + i) = lab i := fun i => by
    rw [m₃ _ (by omega), m₂ _ (by omega)]; exact hl.2.2 i
  have hgi : ∀ i : Fin n, y₃.mem (f + 1 + i) = g⁻¹ i := fun i => by
    rw [m₃ _ (by omega)]; exact hP₂'.2.2 i
  have hhs : ∀ i : Fin n, PermAt w y₃.mem (y₃.mem (Ph + 1 + i)) (hs i) F₁ := by
    intro i
    have hpi := hh.2.2 i (by rw [hhl]; exact i.2)
    simp only [List.getElem_map, List.getElem_finRange] at hpi
    rw [m₃ _ (by omega), m₂ _ (by omega)]
    refine ((hpi.mono_mem fun c hc => ?_).mono (by omega))
    rw [m₃ c (by omega), m₂ c hc]
  obtain ⟨y₄, hz₄, hI₄, -⟩ :=
    ExecWithin.loop_count (index := kk) (limit := nn) (body := tbody) (w := w)
      (TInv P Pl Ph f F₁ n M₀ (vals M₀ lab hs g) y₃.mem) (fun y hy => hy.2.2.2.2.2.1)
      (tbody_step (by omega) hgv (by omega) hlv (by omega) hgi (by omega) hhs
        (hfit.of_le (by omega))) (by omega) hTI
  rw [hk₃, Nat.sub_zero] at hz₄
  refine WP.of_execWithin hz₄ ?_
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, glo, gv⟩ := hI₄
  have fr₄ : y₄.regs frontier = F₁ + 1 + n := by
    rw [hz₄.regs_eq (by decide)]; subst hy₃; wram_simp
  wram_exec [g4, fr₄]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hhdr : y₄.mem F₁ = n := by
    rw [glo F₁ (by omega)]; subst hy₃; wram_simp [y₂nn]
  wram_call (PermFnW.exec (w := w) (y₅.comap fb) (m := n) (f := F₁ + 1 + n)
      (g := conjFun M₀ lab hs g)
      (by show y₅.regs b2 = F₁ + 1 + n; subst hy₅; wram_simp [fr₄])
      (by
        show y₅.regs b0 + 1 + n ≤ F₁ + 1 + n ∧ y₅.mem (y₅.regs b0) = n ∧
          ∀ i : Fin n, y₅.mem (y₅.regs b0 + 1 + i) = _
        have e : y₅.regs b0 = F₁ := by subst hy₅; wram_simp [g4]
        rw [e, em₅]
        refine ⟨le_rfl, hhdr, fun i => ?_⟩
        rw [gv i i.2]
        unfold vals
        rw [dite_eq_left i.2])
      (hfit.of_le (by unfold PermFnW.alloc; omega)))
    renamed fb_injective with y₆ ⟨⟨hres₆, hP₆, hfr₆, hmem₆, -⟩, hout₆⟩
  have k₆ : ∀ q : Fin 32, q.val < 16 → y₆.regs q = y₅.regs q :=
    fun q hq => hout₆ q fun k => fb_ne k q hq
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₆.regs b2 = v := ⟨_, rfl⟩
  have hres₆' : y₆.regs b3 = F₁ + 1 + n := hres₆
  have hP₆' : PermAt w y₆.mem (F₁ + 1 + n) (permOfFn (conjFun M₀ lab hs g)) F₂ := by
    rw [← hF₂]; exact hP₆
  have hfr₆' : F₂ = F₁ + 1 + n + PermFnW.alloc n := by rw [← hF₂]; exact hfr₆
  have hPFA : PermFnW.alloc n = 2 * n + 1 := rfl
  wram_exec [hres₆', hF₂]
  have back : ∀ q : Fin 32, q.val < 16 → q ≠ b0 → q ≠ b2 → q ≠ res → q ≠ frontier →
      y₆.regs q = y₄.regs q := by
    intro q hq e1 e2 e3 e4
    rw [k₆ q hq]
    have e12 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e13 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    subst hy₅; wram_simp
  refine ⟨by wram_simp; exact hP₆', by wram_simp; omega, by wram_simp; omega, fun c hc => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hmem₆ c (by omega), em₅, glo c (by omega), m₃ c (by omega), m₂ c hc]
  · wram_simp
    rw [back pg (by simp) (by decide) (by decide) (by decide) (by decide), g0, hP]
  · wram_simp
    rw [back pl (by simp) (by decide) (by decide) (by decide) (by decide), g1, hPl]
  · wram_simp
    rw [back ph (by simp) (by decide) (by decide) (by decide) (by decide), g2, hPh]
  · wram_simp
    rw [back nn (by simp) (by decide) (by decide) (by decide) (by decide), g5]
  · wram_simp
    rw [back md (by simp) (by decide) (by decide) (by decide) (by decide), g6]

/-- **The conjugation action on renamed registers.** -/
theorem exec_rename {r w : ℕ} (gr : Fin 32 → Fin r) (hgr : gr.Injective) (x : Data r)
    {n f M₀ : ℕ} {g : Equiv.Perm (Fin n)} {lab : Fin n → Fin n}
    {hs : Fin n → Equiv.Perm (Fin n)} (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n)
    (hmd : x.regs (gr md) = M₀) (hg : PermAt w x.mem (x.regs (gr pg)) g f)
    (hl : FunAt x.mem (x.regs (gr pl)) lab f)
    (hh : PermListAt w x.mem (x.regs (gr ph)) ((List.finRange n).map hs) f)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename gr) x y (time n) ∧
      PermAt w y.mem (y.regs (gr res)) (permOfFn (conjFun M₀ lab hs g)) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr res) ∧ y.regs (gr frontier) ≤ f + alloc n ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr pg) = x.regs (gr pg) ∧ y.regs (gr pl) = x.regs (gr pl) ∧
      y.regs (gr ph) = x.regs (gr ph) ∧ y.regs (gr nn) = n ∧ y.regs (gr md) = M₀ ∧
      ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec (x.comap gr) hf hnn hmd hg hl hh hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ConjTableW

end ShortestVectorLIP.WordRAM.KL90W
